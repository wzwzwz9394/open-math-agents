import OMAStatements.S_arxiv_1908_11300

noncomputable section
open Function

/- Whole-root construction for Hertz and Picouleau, On graceful difference
labelings of disjoint unions of circuits, OJDAM 2 (3)(2019)38-55,
DOI 10.30538/psrp-odam2019.0021 (refereed).
Uses: #46084, @EmircanEsen, the merged reduction and its known-case ingredients,
https://github.com/lefttosolve2/open-math-agents/pull/46084 (Apache-2.0).
The index permutation lemma is also from that PR. Definitions: @pyaf #14165.
The new source, growth, dual-budget, finite-certificate and universal coverage
argument here proves both remaining hypotheses and hence the entire root.
Packed numerical arrays are discovery data: all their required properties
are checked by ordinary decide, through explicit soundness theorems.
No theorem about compression correctness is assumed. -/

namespace C3.Packed
def get (bits:ℕ)(blocks:ℕ→ℕ)(n:ℕ):ℕ:=
 ((blocks (n/8)) >>> (bits*(n%8))) % 2^bits
def readByte (w n:ℕ):ℕ:=(w >>> (8*n))%256
end C3.Packed
open C3.Packed
namespace C3.B
abbrev Arcs (α:Type*) (r:ℕ):=α ⊕ (Fin 3 × Fin r)
def afterA {α:Type*} (N r:ℕ) (d:α→ℤ):Arcs α r→ℤ
 | .inl x=> d x
 | .inr (t,i)=>
  if t.val=0 then (N:ℤ)+r - 2 - 2*i.val
  else if t.val=1 then -((N:ℤ)+2*r - 1 - 2*i.val)
  else (N:ℤ)+r - 1 - 2*i.val
def z0 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hd:Injective d)
  (hb:∀ x,-(N:ℤ) < d x∧d x < (N:ℤ) - r):
  Injective (afterA N r d):=by
 have sep (x:α) (t:Fin 3) (i:Fin r):d x ≠ afterA N r d (.inr (t,i)):=by
   have ha:=hb x
   have hi:=i.isLt
   have ht:=t.isLt
   simp only [afterA,Prod.fst,Prod.snd]
   split_ifs <;> omega
 intro x y h
 rcases x with x|⟨t,i⟩ <;> rcases y with y|⟨s,j⟩
 · exact congrArg Sum.inl (hd h)
 · exact (sep x s j h).elim
 · exact (sep y t i h.symm).elim
 · have hi:=i.isLt
   have hj:=j.isLt
   have ht:=t.isLt
   have hs:=s.isLt
   simp only [afterA,Prod.fst,Prod.snd] at h
   apply congrArg Sum.inr
   refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
   · change t.val=s.val
     split_ifs at h <;> omega
   · change i.val=j.val
     split_ifs at h <;> omega
def z1 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hb:∀ x,-(N:ℤ) < d x∧d x < (N:ℤ) - r)
  (x:Arcs α r) (hn:∀ i,x ≠ .inr ((1:Fin 3),i)):
  -((N:ℤ)+r) < afterA N r d x∧afterA N r d x < (N:ℤ)+r:=by
 cases x with
 | inl a=> have ha:=hb a; simp only [afterA]; omega
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t
  ·norm_num [afterA]; omega
  ·exact False.elim (hn i rfl)
  ·norm_num [afterA]; omega
def z2 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hb:∀ x,-(N:ℤ) < d x∧d x < (N:ℤ) - r)
  (x:Arcs α r) (hne:x ≠ .inr ((2:Fin 3),⟨0,hr⟩)):
  afterA N r d x < (N:ℤ)+r - 1:=by
 cases x with
 | inl a=> have ha:=hb a; simp only [afterA]; omega
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t
  ·norm_num [afterA]; omega
  ·norm_num [afterA]; omega
  ·have hi0:i.val ≠ 0:=by
    intro hi0
    have he:i=⟨0,hr⟩:=Fin.ext hi0
    exact hne (congrArg Sum.inr (Prod.ext rfl he))
   norm_num [afterA]
   omega
def raiseMax {α:Type*} [DecidableEq α] (r:ℕ) (d:α→ℤ) (x0:α) (x:α):ℤ:=
 if x=x0 then d x+r else d x
def z3 {α:Type*} [DecidableEq α] {r:ℕ}
  (hr:0 < r) (d:α→ℤ) (hd:Injective d) (x0:α)
  (hm:∀ x,x ≠ x0→ d x < d x0):
  Injective (raiseMax r d x0):=by
 intro x y h
 by_cases hx:x=x0
 ·by_cases hy:y=x0
  ·exact hx.trans hy.symm
  ·have hh:=hm y hy
   simp only [raiseMax,if_pos hx,if_neg hy] at h
   rw [hx] at h
   omega
 ·by_cases hy:y=x0
  ·have hh:=hm x hx
   simp only [raiseMax,if_neg hx,if_pos hy] at h
   rw [hy] at h
   omega
  ·simp only [raiseMax,if_neg hx,if_neg hy] at h
   exact hd h
def z4 {α:Type*} [DecidableEq α] {N r:ℕ}
  (hr:0 < r) (d:α→ℤ) (x0:α)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < (N:ℤ) - r) (x:α):
  -(N:ℤ)+r < raiseMax r d x0 x∧raiseMax r d x0 x < N:=by
 have h:=hb x
 by_cases hx:x=x0
 ·simp only [raiseMax,if_pos hx]; omega
 ·simp only [raiseMax,if_neg hx]; omega
def afterB {α:Type*} (N r:ℕ) (d:α→ℤ):Arcs α r→ℤ
 | .inl x=> d x
 | .inr (t,i)=>
  if t.val=0 then -((N:ℤ)+r - 2 - 2*i.val)
  else if t.val=1 then (N:ℤ)+2*r - 2 - 2*i.val
  else if i.val=0 then -((N:ℤ)+2*r - 1)
  else -((N:ℤ)+r - 1 - 2*i.val)
def z5 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hd:Injective d)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < N):
  Injective (afterB N r d):=by
 have sep (x:α) (t:Fin 3) (i:Fin r):d x ≠ afterB N r d (.inr (t,i)):=by
   have ha:=hb x
   have hi:=i.isLt
   have ht:=t.isLt
   simp only [afterB,Prod.fst,Prod.snd]
   split_ifs <;> omega
 intro x y h
 rcases x with x|⟨t,i⟩ <;> rcases y with y|⟨s,j⟩
 · exact congrArg Sum.inl (hd h)
 · exact (sep x s j h).elim
 · exact (sep y t i h.symm).elim
 · have hi:=i.isLt
   have hj:=j.isLt
   have ht:=t.isLt
   have hs:=s.isLt
   simp only [afterB,Prod.fst,Prod.snd] at h
   apply congrArg Sum.inr
   refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
   · change t.val=s.val
     split_ifs at h <;> omega
   · change i.val=j.val
     split_ifs at h <;> omega
def z6 {α:Type*} {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < N)
  (x:Arcs α r) (hn:∀ i,x ≠ .inr ((1:Fin 3),i)):
  -((N:ℤ)+2*r) < afterB N r d x∧afterB N r d x < N:=by
 cases x with
 | inl a=> have ha:=hb a; simp only [afterB]; omega
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t
  ·norm_num [afterB]; omega
  ·exact False.elim (hn i rfl)
  ·by_cases hi0:i.val=0 <;> norm_num [afterB,hi0] <;> omega
def z7 {α:Type*} [DecidableEq α] {N r:ℕ}
  (hr:0 < r) (hN:2*r+2≤ N) (d:α→ℤ)
  (hd:Injective d) (x0:α)
  (hm:∀ x,x ≠ x0→ d x < d x0)
  (hb:∀ x,-(N:ℤ)+r < d x∧d x < (N:ℤ) - r):
  Injective (afterB N r (raiseMax r d x0)):=by
 exact z5 hr hN _ (z3 hr d hd x0 hm)
  (z4 hr d x0 hb)
end C3.B
namespace C3.PA
open C3.B
abbrev V (N r:ℕ):=Fin N ⊕ (Fin r ⊕ Fin r)
def marked {N:ℕ} (r:ℕ) (x:Fin N):Prop:=1≤ x.val∧x.val≤ r
instance {N r:ℕ} (x:Fin N):Decidable (marked r x):=inferInstanceAs (Decidable (1≤ x.val∧x.val≤ r))
def index {N r:ℕ} (x:Fin N) (hx:marked r x):Fin r:=
 ⟨x.val-1,by have h:=hx; dsimp [marked] at h; omega⟩
def low {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨i.val+1,by have hi:=i.isLt; omega⟩
def high {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨N-1-i.val,by have hi:=i.isLt; omega⟩
def label {N r:ℕ}:V N r→ℕ
 | .inl x=> x.val+r
 | .inr (.inl i)=> N+2*r-1-i.val
 | .inr (.inr i)=> i.val
def next {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N):V N r→ V N r
 | .inl x=> if hx:marked r x then .inr (.inl (index x hx)) else .inl (s x)
 | .inr (.inl i)=> .inr (.inr i)
 | .inr (.inr i)=> .inl (s (low hN i))
def arc {N r:ℕ}:V N r→ Arcs {x:Fin N // ¬marked r x} r
 | .inl x=> if hx:marked r x then .inr ((0:Fin 3),index x hx) else .inl ⟨x,hx⟩
 | .inr (.inl i)=> .inr ((1:Fin 3),i)
 | .inr (.inr i)=> .inr ((2:Fin 3),i)
def z8 {N r:ℕ} (hr:0 < r) (x:V N r):label x < N+2*r:=by
 rcases x with x | x
 ·have hx:=x.isLt; dsimp [label]; omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> dsimp [label] <;> omega
def z9 {N r:ℕ} (hr:0 < r):Injective (@label N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·apply congrArg Sum.inl; apply Fin.ext; dsimp [label] at h; omega
 ·rcases y with i | i <;> have hi:=i.isLt <;> have hx:=x.isLt <;>
   dsimp [label] at h <;> omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> have hy:=y.isLt <;>
   dsimp [label] at h <;> omega
 ·rcases x with i | i <;> rcases y with j | j
  ·have hi:=i.isLt; have hj:=j.isLt
   have hij:i=j:=Fin.ext (by dsimp [label] at h; omega)
   subst j; rfl
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hij:i=j:=Fin.ext h
   subst j; rfl
def index_low {N r:ℕ} {x:Fin N} (hx:marked r x)
  (hN:2*r+2≤ N):low hN (index x hx)=x:=by
 apply Fin.ext
 have h:=hx
 dsimp [low,index,marked] at*
 omega
def z10 {N r:ℕ}:Injective (@arc N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [arc,dif_pos hx,dif_pos hy,Sum.inr.injEq,Prod.mk.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h.2
   have hxx:=hx; have hyy:=hy
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [arc,hx,hy] at h
  ·simp [arc,hx,hy] at h
  ·simp only [arc,dif_neg hx,dif_neg hy,Sum.inl.injEq,Subtype.mk.injEq] at h
   exact congrArg Sum.inl h
 ·rcases y with i | i <;> by_cases hx:marked r x <;> simp [arc,hx] at h
 ·rcases x with i | i <;> by_cases hy:marked r y <;> simp [arc,hy] at h
 ·rcases x with i | i <;> rcases y with j | j <;> simp only [arc,Sum.inr.injEq,Prod.mk.injEq] at h
  ·exact congrArg (fun z=> Sum.inr (Sum.inl z)) h.2
  ·exact (by cases h.1:False).elim
  ·exact (by cases h.1:False).elim
  ·exact congrArg (fun z=> Sum.inr (Sum.inr z)) h.2
def z11 {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):
  marked r (low hN i):=by
 have hi:=i.isLt
 dsimp [marked,low]
 omega
def z12 {N r:ℕ} (hN:2*r+2≤ N):
  Injective (@low N r hN):=by
 intro i j h
 have hv:=congrArg Fin.val h
 apply Fin.ext
 dsimp [low] at hv
 omega
def z13 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Injective (next hN s):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [next,dif_pos hx,dif_pos hy,Sum.inr.injEq,Sum.inl.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h
   have hxx:=hx; have hyy:=hy
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [next,hx,hy] at h
  ·simp [next,hx,hy] at h
  ·simp only [next,dif_neg hx,dif_neg hy,Sum.inl.injEq] at h
   exact congrArg Sum.inl (hs h)
 ·rcases y with i | i
  ·by_cases hx:marked r x <;> simp [next,hx] at h
  ·by_cases hx:marked r x
   ·simp [next,hx] at h
   ·simp only [next,dif_neg hx,Sum.inl.injEq] at h
    have he:=hs h
    exact (hx (he ▸ z11 hN i)).elim
 ·rcases x with i | i
  ·by_cases hy:marked r y <;> simp [next,hy] at h
  ·by_cases hy:marked r y
   ·simp [next,hy] at h
   ·simp only [next,dif_neg hy,Sum.inl.injEq] at h
    have he:=hs h
    exact (hy (he.symm ▸ z11 hN i)).elim
 ·rcases x with i | i <;> rcases y with j | j
  ·simp only [next,Sum.inr.injEq,Sum.inr.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inl z)) h
  ·simp [next] at h
  ·simp [next] at h
  ·simp only [next,Sum.inl.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inr z)) (z12 hN (hs h))
def toFin {N r:ℕ} (hr:0 < r) (x:V N r):Fin (N+2*r):=
 ⟨label x,z8 hr x⟩
def z14 {N r:ℕ} (hr:0 < r):Bijective (toFin (N:=N) hr):=by
 apply (Fintype.bijective_iff_injective_and_card _).2
 constructor
 ·intro x y h
  exact z9 hr (congrArg Fin.val h)
 ·simp only [V,Fintype.card_sum,Fintype.card_fin]
  omega
def delta {N:ℕ} (s:Fin N→ Fin N) (x:Fin N):ℤ:=(s x).val-x.val
def Y27 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (x:V N r):ℤ:=
 (label (next hN s x):ℤ)-label x
def z15 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hp:∀ i,s (low hN i)=high hN i) (x:V N r):
  Y27 hN s x=afterA N r (fun a:{x:Fin N // ¬marked r x}=> delta s a.val) (arc x):=by
 rcases x with x | x
 ·by_cases hx:marked r x
  ·have hi:=(index x hx).isLt
   have hxx:=hx
   simp only [Y27,next,dif_pos hx,label,arc,afterA]
   dsimp [marked,index] at hxx ⊢
   omega
  ·simp only [Y27,next,dif_neg hx,label,arc,afterA,delta,Nat.cast_add]
   omega
 ·rcases x with i | i
  ·have hi:=i.isLt
   simp only [Y27,next,label,arc,afterA]
   norm_num
   omega
  ·have hi:=i.isLt
   have hpv:=congrArg Fin.val (hp i)
   dsimp [high] at hpv
   simp only [Y27,next,label,arc,afterA]
   norm_num
   omega
def z16 {N r:ℕ} (s:Fin N→ Fin N)
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r)
  (x:{x:Fin N // ¬marked r x}):
  -(N:ℤ) < delta s x.val∧delta s x.val < (N:ℤ)-r:=by
 refine ⟨?_,hb x.val x.property⟩
 have hx:=x.val.isLt
 have hsx:=(s x.val).isLt
 dsimp [delta]
 omega
def z17 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hp:∀ i,s (low hN i)=high hN i)
  (hd:Injective (delta s))
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r):
  Injective (Y27 hN s):=by
 have hi:Injective (fun a:{x:Fin N // ¬marked r x}=> delta s a.val):=
  fun a b h=> Subtype.ext (hd h)
 have hn:=z0 hr hN _ hi (z16 s hb)
 intro x y h
 apply z10
 apply hn
 rw [←z15 hN s hp x,←z15 hN s hp y]
 exact h
def z18 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Bijective (next hN s):=by
 exact (Fintype.bijective_iff_injective_and_card _).2 ⟨z13 hN s hs,rfl⟩
def z19 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hp:∀ i,s (low hN i)=high hN i)
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r)
  (x:V N r) (hx:∀ i,x ≠ .inr (.inl i)):
  -((N:ℤ)+r) < Y27 hN s x∧Y27 hN s x < (N:ℤ)+r:=by
 rw [z15 hN s hp]
 apply z1 hr hN _ (z16 s hb)
 intro i he
 apply hx i
 exact z10 he
def z20 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hp:∀ i,s (low hN i)=high hN i)
  (hb:∀ x,¬marked r x→ delta s x < (N:ℤ)-r)
  (x:V N r) (hx:x ≠ .inr (.inr ⟨0,hr⟩)):
  Y27 hN s x < (N:ℤ)+r-1:=by
 rw [z15 hN s hp]
 apply z2 hr hN _ (z16 s hb)
 intro he
 exact hx (z10 he)
def next_low {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  next hN s (.inl (low hN i))=.inr (.inl i):=by
 have he:index (low hN i) (z11 hN i)=i:=by
  apply Fin.ext
  dsimp [index,low]
 simp only [next,dif_pos (z11 hN i),he]
def z21 {N r:ℕ} (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (i:Fin r):
  next hN s (next hN s (next hN s (.inl (low hN i))))=.inl (s (low hN i)):=by
 rw [next_low]
 rfl
def z22 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (x:Fin N) (hx:¬marked r x):next hN s (.inl x)=.inl (s x):=by
 exact dif_neg hx
def z23 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  label (.inr (.inl i):V N r)=N+2*r-1-i.val∧
   label (next hN s (.inr (.inl i)))=i.val:=by
 exact ⟨rfl,rfl⟩
def zero_out {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hp:∀ i,s (low hN i)=high hN i):
  label (.inr (.inr ⟨0,hr⟩):V N r)=0∧
  Y27 hN s (.inr (.inr ⟨0,hr⟩))=(N:ℤ)+r-1:=by
 constructor
 ·rfl
 ·have hf:=z15 hN s hp (.inr (.inr ⟨0,hr⟩))
  simp only [arc,afterA] at hf
  norm_num at hf
  exact hf
end C3.PA
namespace C3.PB
open C3.B
abbrev V (N r:ℕ):=Fin N ⊕ (Fin r ⊕ Fin r)
def marked {N:ℕ} (r:ℕ) (x:Fin N):Prop:=N-r≤ x.val
instance {N r:ℕ} (x:Fin N):Decidable (marked r x):=inferInstanceAs (Decidable (N-r≤ x.val))
def index {N r:ℕ} (x:Fin N) (hx:marked r x):Fin r:=
 ⟨N-1-x.val,by have hi:=x.isLt; dsimp [marked] at hx; omega⟩
def tail {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨N-1-i.val,by have hi:=i.isLt; omega⟩
def head {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):Fin N:=
 ⟨i.val,by have hi:=i.isLt; omega⟩
def label {N r:ℕ}:V N r→ℕ
 | .inl x=> if x.val=0 then 0 else x.val+r
 | .inr (.inl i)=> i.val+1
 | .inr (.inr i)=> N+2*r-1-i.val
def next {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N):V N r→ V N r
 | .inl x=> if hx:marked r x then .inr (.inl (index x hx)) else .inl (s x)
 | .inr (.inl i)=> .inr (.inr i)
 | .inr (.inr i)=> .inl (s (tail hN i))
def arc {N r:ℕ}:V N r→ Arcs {x:Fin N // ¬marked r x} r
 | .inl x=> if hx:marked r x then .inr ((0:Fin 3),index x hx) else .inl ⟨x,hx⟩
 | .inr (.inl i)=> .inr ((1:Fin 3),i)
 | .inr (.inr i)=> .inr ((2:Fin 3),i)
def z8 {N r:ℕ} (hr:0 < r) (x:V N r):label x < N+2*r:=by
 rcases x with x | x
 ·have hx:=x.isLt
  dsimp [label]
  split_ifs <;> omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> dsimp [label] <;> omega
def z9 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N):
  Injective (@label N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·apply congrArg Sum.inl
  apply Fin.ext
  dsimp [label] at h
  split_ifs at h <;> omega
 ·rcases y with i | i <;> have hi:=i.isLt <;> have hx:=x.isLt <;>
   dsimp [label] at h <;> split_ifs at h <;> omega
 ·rcases x with i | i <;> have hi:=i.isLt <;> have hy:=y.isLt <;>
   dsimp [label] at h <;> split_ifs at h <;> omega
 ·rcases x with i | i <;> rcases y with j | j
  ·have hij:i=j:=Fin.ext (by dsimp [label] at h; omega)
   subst j; rfl
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hi:=i.isLt; have hj:=j.isLt; dsimp [label] at h; omega
  ·have hi:=i.isLt; have hj:=j.isLt
   have hij:i=j:=Fin.ext (by dsimp [label] at h; omega)
   subst j; rfl
def z10 {N r:ℕ}:Injective (@arc N r):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [arc,dif_pos hx,dif_pos hy,Sum.inr.injEq,Prod.mk.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h.2
   have hxx:=hx; have hyy:=hy
   have hxi:=x.isLt; have hyi:=y.isLt
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [arc,hx,hy] at h
  ·simp [arc,hx,hy] at h
  ·simp only [arc,dif_neg hx,dif_neg hy,Sum.inl.injEq,Subtype.mk.injEq] at h
   exact congrArg Sum.inl h
 ·rcases y with i | i <;> by_cases hx:marked r x <;> simp [arc,hx] at h
 ·rcases x with i | i <;> by_cases hy:marked r y <;> simp [arc,hy] at h
 ·rcases x with i | i <;> rcases y with j | j <;> simp only [arc,Sum.inr.injEq,Prod.mk.injEq] at h
  ·exact congrArg (fun z=> Sum.inr (Sum.inl z)) h.2
  ·exact (by cases h.1:False).elim
  ·exact (by cases h.1:False).elim
  ·exact congrArg (fun z=> Sum.inr (Sum.inr z)) h.2
def z24 {N r:ℕ} (hN:2*r+2≤ N) (i:Fin r):
  marked r (tail hN i):=by
 have hi:=i.isLt
 dsimp [marked,tail]
 omega
def z25 {N r:ℕ} (hN:2*r+2≤ N):
  Injective (@tail N r hN):=by
 intro i j h
 have hv:=congrArg Fin.val h
 apply Fin.ext
 dsimp [tail] at hv
 omega
def z13 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Injective (next hN s):=by
 intro x y h
 rcases x with x | x <;> rcases y with y | y
 ·by_cases hx:marked r x <;> by_cases hy:marked r y
  ·simp only [next,dif_pos hx,dif_pos hy,Sum.inr.injEq,Sum.inl.injEq] at h
   apply congrArg Sum.inl
   apply Fin.ext
   have he:=congrArg Fin.val h
   have hxx:=hx; have hyy:=hy
   have hxi:=x.isLt; have hyi:=y.isLt
   dsimp [index,marked] at he hxx hyy
   omega
  ·simp [next,hx,hy] at h
  ·simp [next,hx,hy] at h
  ·simp only [next,dif_neg hx,dif_neg hy,Sum.inl.injEq] at h
   exact congrArg Sum.inl (hs h)
 ·rcases y with i | i
  ·by_cases hx:marked r x <;> simp [next,hx] at h
  ·by_cases hx:marked r x
   ·simp [next,hx] at h
   ·simp only [next,dif_neg hx,Sum.inl.injEq] at h
    have he:=hs h
    exact (hx (he ▸ z24 hN i)).elim
 ·rcases x with i | i
  ·by_cases hy:marked r y <;> simp [next,hy] at h
  ·by_cases hy:marked r y
   ·simp [next,hy] at h
   ·simp only [next,dif_neg hy,Sum.inl.injEq] at h
    have he:=hs h
    exact (hy (he.symm ▸ z24 hN i)).elim
 ·rcases x with i | i <;> rcases y with j | j
  ·simp only [next,Sum.inr.injEq,Sum.inr.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inl z)) h
  ·simp [next] at h
  ·simp [next] at h
  ·simp only [next,Sum.inl.injEq] at h
   exact congrArg (fun z=> Sum.inr (Sum.inr z)) (z25 hN (hs h))
def toFin {N r:ℕ} (hr:0 < r) (x:V N r):Fin (N+2*r):=
 ⟨label x,z8 hr x⟩
def z14 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N):
  Bijective (toFin (N:=N) hr):=by
 apply (Fintype.bijective_iff_injective_and_card _).2
 constructor
 ·intro x y h
  exact z9 hr hN (congrArg Fin.val h)
 ·simp only [V,Fintype.card_sum,Fintype.card_fin]
  omega
def delta {N:ℕ} (s:Fin N→ Fin N) (x:Fin N):ℤ:=(s x).val-x.val
def Y27 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (x:V N r):ℤ:=
 (label (next hN s x):ℤ)-label x
def zero {N r:ℕ} (hN:2*r+2≤ N):{x:Fin N // ¬marked r x}:=
 ⟨⟨0,by omega⟩,by dsimp [marked]; omega⟩
def z26 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i) (x:Fin N) (hx:¬marked r x):
  (s x).val ≠ 0:=by
 intro h
 have he:s x=s (tail hN ⟨0,hr⟩):=by
  rw [hp]
  exact Fin.ext h
 exact hx ((hs he) ▸ z24 hN ⟨0,hr⟩)
def z15 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i) (x:V N r):
  Y27 hN s x=afterB N r
   (raiseMax r (fun a:{x:Fin N // ¬marked r x}=> delta s a.val) (zero hN)) (arc x):=by
 rcases x with x | x
 ·by_cases hx:marked r x
  ·have hi:=(index x hx).isLt
   have hxi:=x.isLt
   have hx0:x.val ≠ 0:=by dsimp [marked] at hx; omega
   simp only [Y27,next,dif_pos hx,label,if_neg hx0,arc,afterB]
   norm_num
   dsimp [index] at*
   omega
  ·have hs0:=z26 hr hN s hs hp x hx
   by_cases hz:x.val=0
   ·have he:(⟨x,hx⟩:{x:Fin N // ¬marked r x})=zero hN:=
     Subtype.ext (Fin.ext hz)
    have hsval:=congrArg (fun a:{x:Fin N // ¬marked r x}=> (s a.val).val) he
    have hzero:(zero hN).val.val=0:=rfl
    change (s x).val=(s (zero hN).val).val at hsval
    simp [Y27,next,hx,arc,afterB,raiseMax,he,label,hs0,hz,delta] <;> omega
   ·have he:(⟨x,hx⟩:{x:Fin N // ¬marked r x}) ≠ zero hN:=by
     intro h
     apply hz
     have hh:=congrArg (fun a:{x:Fin N // ¬marked r x}=> a.val.val) h
     exact hh
    simp [Y27,next,hx,arc,afterB,raiseMax,he,label,hs0,hz,delta] <;> omega
 ·rcases x with i | i
  ·have hi:=i.isLt
   simp only [Y27,next,label,arc,afterB]
   norm_num
   omega
  ·have hi:=i.isLt
   by_cases hi0:i.val=0 <;>
    simp [Y27,next,hp,label,head,arc,afterB,hi0] <;> omega
def z17 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i) (hd:Injective (delta s))
  (hb:∀ x,¬marked r x→-(N:ℤ)+r < delta s x∧delta s x < (N:ℤ)-r)
  (hm:∀ x,x.val ≠ 0→ delta s x < delta s (zero hN).val):
  Injective (Y27 hN s):=by
 have hi:Injective (fun a:{x:Fin N // ¬marked r x}=> delta s a.val):=
  fun a b h=> Subtype.ext (hd h)
 have hm':∀ a:{x:Fin N // ¬marked r x},a ≠ zero hN→
   delta s a.val < delta s (zero hN).val:=by
  intro a ha
  apply hm a.val
  intro hv
  exact ha (Subtype.ext (Fin.ext hv))
 have hn:=z7 hr hN _ hi (zero hN) hm' (fun a=> hb a.val a.property)
 intro x y h
 apply z10
 apply hn
 rw [←z15 hr hN s hs hp x,←z15 hr hN s hs hp y]
 exact h
def z18 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (hs:Injective s):Bijective (next hN s):=by
 exact (Fintype.bijective_iff_injective_and_card _).2 ⟨z13 hN s hs,rfl⟩
def z19 {N r:ℕ} (hr:0 < r) (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (hs:Injective s)
  (hp:∀ i,s (tail hN i)=head hN i)
  (hb:∀ x,¬marked r x→-(N:ℤ)+r < delta s x∧delta s x < (N:ℤ)-r)
  (x:V N r) (hx:∀ i,x ≠ .inr (.inl i)):
  -((N:ℤ)+2*r) < Y27 hN s x∧Y27 hN s x < N:=by
 rw [z15 hr hN s hs hp]
 apply z6 hr hN _
  (z4 hr _ (zero hN) (fun a=> hb a.val a.property))
 intro i he
 exact hx i (z10 he)
def next_tail {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  next hN s (.inl (tail hN i))=.inr (.inl i):=by
 have he:index (tail hN i) (z24 hN i)=i:=by
  apply Fin.ext
  have hi:=i.isLt
  dsimp [index,tail] <;> omega
 simp only [next,dif_pos (z24 hN i),he]
def z21 {N r:ℕ} (hN:2*r+2≤ N)
  (s:Fin N→ Fin N) (i:Fin r):
  next hN s (next hN s (next hN s (.inl (tail hN i))))=.inl (s (tail hN i)):=by
 rw [next_tail]
 rfl
def z22 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N)
  (x:Fin N) (hx:¬marked r x):next hN s (.inl x)=.inl (s x):=by
 exact dif_neg hx
def z23 {N r:ℕ} (hN:2*r+2≤ N) (s:Fin N→ Fin N) (i:Fin r):
  label (.inr (.inl i):V N r)=i.val+1∧
   label (next hN s (.inr (.inl i)))=N+2*r-1-i.val:=by
 exact ⟨rfl,rfl⟩
end C3.PB
namespace C3.G
abbrev Vert {q:ℕ} (L:Fin q→ℕ):=Σ i:Fin q,Fin (L i)
def Y6 {q:ℕ} (L:Fin q→ℕ) (r:ℕ) (i:Fin q):ℕ:=
 L i+if i.val< r then 2 else 0
abbrev Space {q:ℕ} (L:Fin q→ℕ) (r:ℕ):=Vert L ⊕ (Fin r ⊕ Fin r)
def owner {q r:ℕ} (hr:r≤ q) (i:Fin r):Fin q:=
 ⟨i.val,by have hi:=i.isLt;omega⟩
def vert_ext {q:ℕ} {L:Fin q→ℕ} (v w:Vert L)
  (hi:v.1=w.1) (hj:v.2.val=w.2.val):v=w:=by
 rcases v with ⟨i,j⟩
 rcases w with ⟨a,b⟩
 dsimp only at hi hj
 subst a
 have h:j=b:=Fin.ext hj
 subst b
 rfl
def forward {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q)
  (v:Vert (Y6 L r)):Space L r:=
 if hi:v.1.val< r then
  if h0:v.2.val=0 then .inr (.inl ⟨v.1.val,hi⟩)
  else if h1:v.2.val=1 then .inr (.inr ⟨v.1.val,hi⟩)
  else .inl ⟨v.1,⟨if v.2.val=L v.1+1 then 0 else v.2.val-1,by
   have hv:=v.2.isLt
   change v.2.val< L v.1+(if v.1.val< r then 2 else 0) at hv
   rw [if_pos hi] at hv
   split_ifs <;> omega⟩⟩
 else .inl ⟨v.1,⟨v.2.val,by
  have hv:=v.2.isLt
  change v.2.val< L v.1+(if v.1.val< r then 2 else 0) at hv
  rw [if_neg hi] at hv
  omega⟩⟩
def backward {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q):
  Space L r→ Vert (Y6 L r)
 | .inl v=>
   if hi:v.1.val< r then
    ⟨v.1,⟨if v.2.val=0 then L v.1+1 else v.2.val+1,by
     have hv:=v.2.isLt
     dsimp [Y6]
     rw [if_pos hi]
     split_ifs <;> omega⟩⟩
   else ⟨v.1,⟨v.2.val,by
    have hv:=v.2.isLt
    dsimp [Y6]
    rw [if_neg hi]
    omega⟩⟩
 | .inr (.inl i)=> ⟨owner hr i,⟨0,by
   have hi:=i.isLt
   dsimp [Y6,owner]
   rw [if_pos hi]
   omega⟩⟩
 | .inr (.inr i)=> ⟨owner hr i,⟨1,by
   have hi:=i.isLt
   dsimp [Y6,owner]
   rw [if_pos hi]
   omega⟩⟩
def z27 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q)
  (v:Vert (Y6 L r)):backward L hr (forward L hr v)=v:=by
 rcases v with ⟨i,j⟩
 have hj:=j.isLt
 change j.val< L i+(if i.val< r then 2 else 0) at hj
 by_cases hi:i.val< r
 ·rw [if_pos hi] at hj
  by_cases h0:j.val=0
  ·simp only [forward,dif_pos hi,dif_pos h0,backward]
   apply vert_ext
   ·rfl
   ·dsimp
    omega
  ·by_cases h1:j.val=1
   ·simp only [forward,dif_pos hi,dif_neg h0,dif_pos h1,backward]
    apply vert_ext
    ·rfl
    ·dsimp
     omega
   ·by_cases hl:j.val=L i+1
    ·simp only [forward,dif_pos hi,dif_neg h0,dif_neg h1,if_pos hl,backward]
     simp only [dif_pos hi,ite_true]
     apply vert_ext
     ·rfl
     ·dsimp
      omega
    ·have hsub:j.val-1≠0:=by omega
     simp only [forward,dif_pos hi,dif_neg h0,dif_neg h1,if_neg hl,backward]
     simp only [dif_pos hi,if_neg hsub]
     apply vert_ext
     ·rfl
     ·dsimp
      omega
 ·simp only [forward,dif_neg hi,backward,dif_neg hi]
def z28 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q)
  (v:Space L r):forward L hr (backward L hr v)=v:=by
 cases v with
 | inl v=>
  rcases v with ⟨i,j⟩
  have hj:=j.isLt
  by_cases hi:i.val< r
  ·by_cases h0:j.val=0
   ·have hL:0< L i:=by omega
    simp only [backward,dif_pos hi,if_pos h0]
    have ha:L i+1≠0:=by omega
    have hb:L i+1≠1:=by omega
    simp only [forward,dif_pos hi,dif_neg ha,dif_neg hb,ite_true]
    apply congrArg Sum.inl
    apply vert_ext
    ·rfl
    ·dsimp
     omega
   ·have ha:j.val+1≠0:=by omega
    have hb:j.val+1≠1:=by omega
    have hc:j.val+1≠L i+1:=by omega
    simp only [backward,dif_pos hi,if_neg h0]
    simp only [forward,dif_pos hi,dif_neg ha,dif_neg hb,if_neg hc]
    apply congrArg Sum.inl
    apply vert_ext
    ·rfl
    ·dsimp
  ·simp only [backward,dif_neg hi]
   simp only [forward,dif_neg hi]
 | inr v=>
  cases v with
  | inl i=>
   have hi:=i.isLt
   simp only [backward]
   simp only [forward,owner,dif_pos hi,dif_pos rfl]
  | inr i=>
   have hi:=i.isLt
   simp only [backward]
   simp only [forward,owner,dif_pos hi,dif_neg (by omega:(1:ℕ)≠0),dif_pos rfl]
def equivalence {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q):
  Vert (Y6 L r)≃ Space L r where
 toFun:=forward L hr
 invFun:=backward L hr
 left_inv:=z27 L hr
 right_inv:=z28 L hr
def rot {n:ℕ} (j:Fin n):Fin n:=
 ⟨if j.val+1< n then j.val+1 else 0,by
  have hj:=j.isLt
  split_ifs <;> omega⟩
def z29 {n:ℕ} (j:Fin n):rot j=finRotate n j:=by
 cases n with
 | zero=> exact Fin.elim0 j
 | succ n=>
  by_cases h:j.val< n
  ·have he:=finRotate_of_lt h
   have hj:j=⟨j.val,h.trans_le n.le_succ⟩:=rfl
   rw [hj,he]
   apply Fin.ext
   dsimp [rot]
   rw [if_pos (by omega)]
  ·have hj:j=Fin.last n:=Fin.ext (by have hb:=j.isLt; change j.val=n;omega)
   rw [hj,finRotate_last]
   apply Fin.ext
   dsimp [rot]
   rw [if_neg (by omega)]
def step {q:ℕ} {L:Fin q→ℕ} (v:Vert L):Vert L:=
 ⟨v.1,rot v.2⟩
def z30 {q:ℕ} (L:Fin q→ℕ):Injective (@step q L):=by
 intro v w he
 have hi:=congrArg (fun x:Vert L=>x.1) he
 change v.1=w.1 at hi
 rcases v with ⟨i,j⟩
 rcases w with ⟨a,b⟩
 dsimp only at hi
 subst a
 have hj:rot j=rot b:=by
  apply Fin.ext
  exact congrArg (fun x:Vert L=>x.2.val) he
 rw [z29,z29] at hj
 have hj':j=b:=(finRotate (L i)).injective hj
 subst b
 rfl
def topNext {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i):
  Space L r→ Space L r
 | .inl v=> if hi:v.1.val< r then
   if h0:v.2.val=0 then .inr (.inl ⟨v.1.val,hi⟩) else .inl (step v)
   else .inl (step v)
 | .inr (.inl i)=> .inr (.inr i)
 | .inr (.inr i)=> .inl ⟨owner hr i,⟨1,by have h:=hL (owner hr i);omega⟩⟩
def z31 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i)
  (v:Space L r):backward L hr (topNext L hr hL v)=step (backward L hr v):=by
 cases v with
 | inl v=>
  rcases v with ⟨i,j⟩
  have hj:=j.isLt
  have hLi:=hL i
  by_cases hi:i.val< r
  ·by_cases h0:j.val=0
   ·simp only [topNext,dif_pos hi,dif_pos h0]
    simp only [backward,dif_pos hi,if_pos h0]
    apply vert_ext
    ·rfl
    ·dsimp [step,rot,owner,Y6]
     split_ifs <;> omega
   ·simp only [topNext,dif_pos hi,dif_neg h0]
    change backward L hr (.inl ⟨i,rot j⟩)=step (backward L hr (.inl ⟨i,j⟩))
    simp only [backward,dif_pos hi,if_neg h0]
    apply vert_ext
    ·rfl
    ·dsimp [step,rot,Y6]
     split_ifs <;> first | contradiction | omega
  ·simp only [topNext,dif_neg hi]
   change backward L hr (.inl ⟨i,rot j⟩)=step (backward L hr (.inl ⟨i,j⟩))
   simp only [backward,dif_neg hi]
   apply vert_ext
   ·rfl
   ·dsimp [step,rot,Y6]
    split_ifs <;> omega
 | inr v=>
  cases v with
  | inl i=>
   have hi:=i.isLt
   simp only [topNext,backward]
   apply vert_ext
   ·rfl
   ·dsimp [step,rot,owner,Y6]
    split_ifs <;> omega
  | inr i=>
   have hi:=i.isLt
   have hLi:=hL (owner hr i)
   have ho:(owner hr i).val< r:=i.isLt
   simp only [topNext]
   simp only [backward,dif_pos ho]
   apply vert_ext
   ·rfl
   ·dsimp [step,rot,Y6,owner]
    dsimp [owner] at hLi
    split_ifs <;> omega
def z32 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i)
  (v:Vert (Y6 L r)):
  forward L hr (step v)=topNext L hr hL (forward L hr v):=by
 apply (equivalence L hr).symm.injective
 change backward L hr (forward L hr (step v))=
  backward L hr (topNext L hr hL (forward L hr v))
 rw [z27,z31,z27]
end C3.G
namespace C3.G
def Y3 {q:ℕ} (L:Fin q→ℕ) (hL:∀i,2≤ L i) (i:Fin q):Vert L:=
 ⟨i,⟨0,by have h:=hL i;omega⟩⟩
def Y18 {q:ℕ} (L:Fin q→ℕ) (hL:∀i,2≤ L i) (i:Fin q):Vert L:=
 ⟨i,⟨1,by have h:=hL i;omega⟩⟩
def isPort {q:ℕ} {L:Fin q→ℕ} (r:ℕ) (v:Vert L):Prop:=
 v.1.val< r∧v.2.val=0
def embed {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N):
  Space L r≃ PA.V N r:=
 Equiv.sumCongr f (Equiv.refl (Fin r⊕Fin r))
def Y2 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (x:Fin N):Fin N:=
 f (step (f.symm x))
def diff {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (v:Vert L):ℤ:=
 ((f (step v)).val:ℤ)-(f v).val
def z33 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N):
  Injective (Y2 f):=
 f.injective.comp ((z30 L).comp f.symm.injective)
def z34 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hd:Injective (diff f)):
  Injective (PA.delta (Y2 f)):=by
 intro x y he
 apply f.symm.injective
 apply hd
 simpa only [diff,PA.delta,Y2,Equiv.apply_symm_apply] using he
def step_zero {q:ℕ} (L:Fin q→ℕ) (hL:∀i,2≤ L i) (i:Fin q):
  step (Y3 L hL i)=Y18 L hL i:=by
 apply vert_ext
 ·rfl
 ·dsimp [step,rot,Y3,Y18]
  rw [if_pos (by have h:=hL i;omega)]
def z35 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (v:Vert L):PA.marked r (f v)↔isPort r v:=by
 constructor
 ·intro hm
  let i:=PA.index (f v) hm
  have hfe:f (Y3 L hL (owner hr i))=f v:=
   (hp i).trans (PA.index_low hm hN)
  have hv:=f.injective hfe
  rw [←hv]
  exact ⟨i.isLt,rfl⟩
 ·rintro ⟨hi,h0⟩
  let i:Fin r:=⟨v.1.val,hi⟩
  have hv:v=Y3 L hL (owner hr i):=vert_ext v _ rfl h0
  rw [hv,hp]
  exact PA.z11 hN i
def map_nextA {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (v:Space L r):
  embed f (topNext L hr hL v)=PA.next hN (Y2 f) (embed f v):=by
 cases v with
 | inl v=>
  by_cases hv:isPort r v
  ·let i:Fin r:=⟨v.1.val,hv.1⟩
   have he:v=Y3 L hL (owner hr i):=vert_ext v _ rfl hv.2
   rw [he]
   have hi:(owner hr i).val< r:=i.isLt
   dsimp only [Y3]
   simp only [topNext,dif_pos hi,dif_pos rfl]
   change Sum.inr (Sum.inl i)=PA.next hN (Y2 f)
    (.inl (f (Y3 L hL (owner hr i))))
   rw [hp,PA.next_low]
  ·have hm:¬PA.marked r (f v):=fun h=>hv ((z35 f hr hN hL hp v).1 h)
   have he:topNext L hr hL (.inl v)=.inl (step v):=by
    by_cases hi:v.1.val< r
    ·have h0:v.2.val≠0:=fun h=>hv ⟨hi,h⟩
     simp only [topNext,dif_pos hi,dif_neg h0]
    ·simp only [topNext,dif_neg hi]
   rw [he]
   change Sum.inl (f (step v))=PA.next hN (Y2 f) (.inl (f v))
   rw [PA.z22 hN _ _ hm]
   simp only [Y2,Equiv.symm_apply_apply]
 | inr v=>
  cases v with
  | inl i=> rfl
  | inr i=>
   change Sum.inl (f (Y18 L hL (owner hr i)))=
    Sum.inl (Y2 f (PA.low hN i))
   rw [←hp i]
   simp only [Y2,Equiv.symm_apply_apply,step_zero]
def Y15 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r):Vert (Y6 L r)≃ Fin (N+2*r):=
 ((equivalence L hr).trans (embed f)).trans
  (Equiv.ofBijective (PA.toFin hrp) (PA.z14 hrp))
def z36 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (v:Vert (Y6 L r)):
  diff (Y15 f hr hrp) v=
   PA.Y27 hN (Y2 f) (embed f (forward L hr v)):=by
 have he:embed f (forward L hr (step v))=
   PA.next hN (Y2 f) (embed f (forward L hr v)):=by
  rw [z32 L hr hL,map_nextA f hr hN hL hp]
 change (PA.label (embed f (forward L hr (step v))):ℤ)-
  PA.label (embed f (forward L hr v))=_
 rw [he]
 rfl
def z37 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i)
  (hd:Injective (diff f))
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r):
  Injective (diff (Y15 f hr hrp)):=by
 have hpn:∀i,(Y2 f) (PA.low hN i)=PA.high hN i:=by
  intro i
  rw [←(hp i).1]
  simp only [Y2,Equiv.symm_apply_apply,step_zero,(hp i).2]
 have hbn:∀x,¬PA.marked r x→
   PA.delta (Y2 f) x<(N:ℤ)-r:=by
  intro x hx
  have hv:¬isPort r (f.symm x):=by
   intro hv
   have hm:PA.marked r (f (f.symm x)):=
    (z35 f hr hN hL (fun i=>(hp i).1) _).2 hv
   exact hx (by simpa only [Equiv.apply_symm_apply] using hm)
  simpa only [diff,PA.delta,Y2,Equiv.apply_symm_apply] using hb _ hv
 have hinj:=PA.z17 hrp hN (Y2 f) hpn
  (z34 f hd) hbn
 intro v w he
 rw [z36 f hr hrp hN hL (fun i=>(hp i).1),
  z36 f hr hrp hN hL (fun i=>(hp i).1)] at he
 have hh:=hinj he
 apply (equivalence L hr).injective
 exact (embed f).injective hh
end C3.G
namespace C3.G
def z38 {q r:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i):
  ∀i,2≤ Y6 L r i:=by
 intro i
 have h:=hL i
 dsimp [Y6]
 split_ifs <;> omega
def z39 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i) (i:Fin r):
  forward L hr (Y3 (Y6 L r) (z38 hL) (owner hr i))=
   .inr (.inl i):=by
 have hi:(owner hr i).val< r:=i.isLt
 dsimp only [Y3]
 simp only [forward,dif_pos hi,dif_pos rfl,dite_true]
 apply congrArg Sum.inr
 apply congrArg Sum.inl
 exact Fin.ext rfl
def z40 {q r:ℕ} (L:Fin q→ℕ) (hr:r≤ q) (hL:∀i,2≤ L i) (i:Fin r):
  forward L hr (Y18 (Y6 L r) (z38 hL) (owner hr i))=
   .inr (.inr i):=by
 have hi:(owner hr i).val< r:=i.isLt
 dsimp only [Y18]
 simp only [forward,dif_pos hi,dif_neg (by omega:(1:ℕ)≠0),dif_pos rfl,dite_true]
 apply congrArg Sum.inr
 apply congrArg Sum.inr
 exact Fin.ext rfl
def z41 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (hr:r≤ q)
  (v:Vert (Y6 L r)) (hv:¬isPort r v):
  ∀i:Fin r,embed f (forward L hr v)≠.inr (.inl i):=by
 intro i he
 have he':forward L hr v=.inr (.inl i):=(embed f).injective he
 have hb:=congrArg (backward L hr) he'
 rw [z27] at hb
 rw [hb] at hv
 exact hv ⟨i.isLt,rfl⟩
def z42 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
 (hr:r≤ q) (hrp:0< r) (v:Vert (Y6 L r)):
 (Y15 f hr hrp v).val=PA.label (embed f (forward L hr v)):=rfl
def z43 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hL:∀i,2≤ L i) (i:Fin r):
  (Y15 f hr hrp (Y3 (Y6 L r) (z38 hL) (owner hr i))).val=
   N+2*r-1-i.val∧
  (Y15 f hr hrp (Y18 (Y6 L r) (z38 hL) (owner hr i))).val=i.val:=by
 rw [z42,z42,z39 L hr hL i,z40 L hr hL i]
 exact ⟨rfl,rfl⟩
def z44 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i):
  ∀i,(Y2 f) (PA.low hN i)=PA.high hN i:=by
 intro i
 rw [←(hp i).1]
 simp only [Y2,Equiv.symm_apply_apply,step_zero,(hp i).2]
def z45 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i)
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r):
  ∀x,¬PA.marked r x→ PA.delta (Y2 f) x<(N:ℤ)-r:=by
 intro x hx
 have hv:¬isPort r (f.symm x):=by
  intro hv
  have hm:PA.marked r (f (f.symm x)):=
   (z35 f hr hN hL hp _).2 hv
  exact hx (by simpa only [Equiv.apply_symm_apply] using hm)
 simpa only [diff,PA.delta,Y2,Equiv.apply_symm_apply] using hb _ hv
def z46 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i)
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r)
  (v:Vert (Y6 L r)) (hv:¬isPort r v):
  -((N:ℤ)+r)< diff (Y15 f hr hrp) v∧
   diff (Y15 f hr hrp) v<(N:ℤ)+r:=by
 rw [z36 f hr hrp hN hL (fun i=>(hp i).1)]
 exact PA.z19 hrp hN _
  (z44 f hr hN hL hp) (z45 f hr hN hL (fun i=>(hp i).1) hb)
  _ (z41 f hr v hv)
def z47 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PA.low hN i∧
   f (Y18 L hL (owner hr i))=PA.high hN i)
  (hb:∀v,¬isPort r v→ diff f v<(N:ℤ)-r):
  ∀v w,(Y15 f hr hrp w).val=0→(Y15 f hr hrp v).val≠0→
   diff (Y15 f hr hrp) v< diff (Y15 f hr hrp) w:=by
 let i0:Fin r:=⟨0,hrp⟩
 let z:=Y18 (Y6 L r) (z38 hL) (owner hr i0)
 have hz:embed f (forward L hr z)=.inr (.inr i0):=by
  rw [z40 L hr hL i0]
  rfl
 have hzero:(Y15 f hr hrp z).val=0:=by
  rw [z42,hz]
  rfl
 intro v w hw hv
 have hwz:w=z:=(Y15 f hr hrp).injective (Fin.ext (hw.trans hzero.symm))
 rw [hwz]
 rw [z36 f hr hrp hN hL (fun i=>(hp i).1),
  z36 f hr hrp hN hL (fun i=>(hp i).1),hz]
 have hne:embed f (forward L hr v)≠.inr (.inr i0):=by
  intro he
  apply hv
  rw [z42,he]
  rfl
 have hmax:=PA.z20 hrp hN _
  (z44 f hr hN hL hp) (z45 f hr hN hL (fun i=>(hp i).1) hb) _ hne
 rw [(PA.zero_out hrp hN _ (z44 f hr hN hL hp)).2]
 exact hmax
end C3.G
namespace C3.G
def z48 {N r:ℕ} (hN:2*r+2≤ N) (x:Fin N) (hx:PB.marked r x):
  PB.tail hN (PB.index x hx)=x:=by
 apply Fin.ext
 have hb:=x.isLt
 dsimp [PB.tail,PB.index]
 omega
def z49 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (v:Vert L):PB.marked r (f v)↔isPort r v:=by
 constructor
 ·intro hm
  let i:=PB.index (f v) hm
  have hfe:f (Y3 L hL (owner hr i))=f v:=
   (hp i).trans (z48 hN (f v) hm)
  have hv:=f.injective hfe
  rw [←hv]
  exact ⟨i.isLt,rfl⟩
 ·rintro ⟨hi,h0⟩
  let i:Fin r:=⟨v.1.val,hi⟩
  have hv:v=Y3 L hL (owner hr i):=vert_ext v _ rfl h0
  rw [hv,hp]
  exact PB.z24 hN i
def map_nextB {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (v:Space L r):
  embed f (topNext L hr hL v)=PB.next hN (Y2 f) (embed f v):=by
 cases v with
 | inl v=>
  by_cases hv:isPort r v
  ·let i:Fin r:=⟨v.1.val,hv.1⟩
   have he:v=Y3 L hL (owner hr i):=vert_ext v _ rfl hv.2
   rw [he]
   have hi:(owner hr i).val< r:=i.isLt
   dsimp only [Y3]
   simp only [topNext,dif_pos hi,dif_pos rfl]
   change Sum.inr (Sum.inl i)=PB.next hN (Y2 f)
    (.inl (f (Y3 L hL (owner hr i))))
   rw [hp,PB.next_tail]
  ·have hm:¬PB.marked r (f v):=fun h=>hv ((z49 f hr hN hL hp v).1 h)
   have he:topNext L hr hL (.inl v)=.inl (step v):=by
    by_cases hi:v.1.val< r
    ·have h0:v.2.val≠0:=fun h=>hv ⟨hi,h⟩
     simp only [topNext,dif_pos hi,dif_neg h0]
    ·simp only [topNext,dif_neg hi]
   rw [he]
   change Sum.inl (f (step v))=PB.next hN (Y2 f) (.inl (f v))
   rw [PB.z22 hN _ _ hm]
   simp only [Y2,Equiv.symm_apply_apply]
 | inr v=>
  cases v with
  | inl i=> rfl
  | inr i=>
   change Sum.inl (f (Y18 L hL (owner hr i)))=
    Sum.inl (Y2 f (PB.tail hN i))
   rw [←hp i]
   simp only [Y2,Equiv.symm_apply_apply,step_zero]
def grownLabelB {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N):Vert (Y6 L r)≃ Fin (N+2*r):=
 ((equivalence L hr).trans (embed f)).trans
  (Equiv.ofBijective (PB.toFin hrp) (PB.z14 hrp hN))
def z50 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
 (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (v:Vert (Y6 L r)):
 (grownLabelB f hr hrp hN v).val=PB.label (embed f (forward L hr v)):=rfl
def z51 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (v:Vert (Y6 L r)):
  diff (grownLabelB f hr hrp hN) v=
   PB.Y27 hN (Y2 f) (embed f (forward L hr v)):=by
 have he:embed f (forward L hr (step v))=
   PB.next hN (Y2 f) (embed f (forward L hr v)):=by
  rw [z32 L hr hL,map_nextB f hr hN hL hp]
 change (PB.label (embed f (forward L hr (step v))):ℤ)-
  PB.label (embed f (forward L hr v))=_
 rw [he]
 rfl
def z52 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i∧
   f (Y18 L hL (owner hr i))=PB.head hN i):
  ∀i,(Y2 f) (PB.tail hN i)=PB.head hN i:=by
 intro i
 rw [←(hp i).1]
 simp only [Y2,Equiv.symm_apply_apply,step_zero,(hp i).2]
def z53 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i)
  (hb:∀v,¬isPort r v→-(N:ℤ)+r< diff f v∧diff f v<(N:ℤ)-r):
  ∀x,¬PB.marked r x→
   -(N:ℤ)+r< PB.delta (Y2 f) x∧
    PB.delta (Y2 f) x<(N:ℤ)-r:=by
 intro x hx
 have hv:¬isPort r (f.symm x):=by
  intro hv
  have hm:PB.marked r (f (f.symm x)):=
   (z49 f hr hN hL hp _).2 hv
  exact hx (by simpa only [Equiv.apply_symm_apply] using hm)
 simpa only [diff,PB.delta,Y2,Equiv.apply_symm_apply] using hb _ hv
def z54 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hN:2*r+2≤ N)
  (hm:∀v w,(f w).val=0→(f v).val≠0→ diff f v< diff f w):
  ∀x,x.val≠0→ PB.delta (Y2 f) x<
   PB.delta (Y2 f) (PB.zero hN).val:=by
 intro x hx
 have h0:(f (f.symm (PB.zero hN).val)).val=0:=by
  rw [Equiv.apply_symm_apply]
  rfl
 have hv:(f (f.symm x)).val≠0:=by simpa only [Equiv.apply_symm_apply] using hx
 simpa only [diff,PB.delta,Y2,Equiv.apply_symm_apply] using hm _ _ h0 hv
def z55 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i∧
   f (Y18 L hL (owner hr i))=PB.head hN i)
  (hd:Injective (diff f))
  (hb:∀v,¬isPort r v→-(N:ℤ)+r< diff f v∧diff f v<(N:ℤ)-r)
  (hm:∀v w,(f w).val=0→(f v).val≠0→ diff f v< diff f w):
  Injective (diff (grownLabelB f hr hrp hN)):=by
 have hinj:=PB.z17 hrp hN (Y2 f)
  (z33 f) (z52 f hr hN hL hp)
  (z34 f hd) (z53 f hr hN hL (fun i=>(hp i).1) hb)
  (z54 f hN hm)
 intro v w he
 rw [z51 f hr hrp hN hL (fun i=>(hp i).1),
  z51 f hr hrp hN hL (fun i=>(hp i).1)] at he
 have hh:=hinj he
 apply (equivalence L hr).injective
 exact (embed f).injective hh
def z56 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i) (i:Fin r):
  (grownLabelB f hr hrp hN (Y3 (Y6 L r) (z38 hL) (owner hr i))).val=
   i.val+1∧
  (grownLabelB f hr hrp hN (Y18 (Y6 L r) (z38 hL) (owner hr i))).val=
   N+2*r-1-i.val:=by
 rw [z50,z50,z39 L hr hL i,z40 L hr hL i]
 exact ⟨rfl,rfl⟩
def z57 {q N r:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hr:r≤ q) (hrp:0< r) (hN:2*r+2≤ N) (hL:∀i,2≤ L i)
  (hp:∀i:Fin r,f (Y3 L hL (owner hr i))=PB.tail hN i∧
   f (Y18 L hL (owner hr i))=PB.head hN i)
  (hb:∀v,¬isPort r v→-(N:ℤ)+r< diff f v∧diff f v<(N:ℤ)-r)
  (v:Vert (Y6 L r)) (hv:¬isPort r v):
  diff (grownLabelB f hr hrp hN) v<(N:ℤ)+r:=by
 rw [z51 f hr hrp hN hL (fun i=>(hp i).1)]
 have hb':=PB.z19 hrp hN _
  (z33 f) (z52 f hr hN hL hp)
  (z53 f hr hN hL (fun i=>(hp i).1) hb) _ (z41 f hr v hv)
 omega
end C3.G
namespace C3.G
structure Y37 {q:ℕ} (L:Fin q→ℕ) (N R:ℕ) where
 hL:∀i,2≤ L i
 active:R≤ q
 room:2*R+2≤ N
 f:Vert L≃ Fin N
 inj:Injective (diff f)
 ports:∀i:Fin R,
  (f (Y3 L hL (owner active i))).val=i.val+1∧
  (f (Y18 L hL (owner active i))).val=N-1-i.val
 bound:∀v,¬isPort R v→ diff f v<(N:ℤ)-R
structure Y38 {q:ℕ} (L:Fin q→ℕ) (N R:ℕ) where
 hL:∀i,2≤ L i
 active:R≤ q
 room:2*R+2≤ N
 f:Vert L≃ Fin N
 inj:Injective (diff f)
 ports:∀i:Fin R,
  (f (Y3 L hL (owner active i))).val=N-1-i.val∧
  (f (Y18 L hL (owner active i))).val=i.val
 bound:∀v,¬isPort R v→-(N:ℤ)+R< diff f v∧diff f v<(N:ℤ)-R
 maximum:∀v w,(f w).val=0→(f v).val≠0→ diff f v< diff f w
def Y37.port_eq {q N R:ℕ} {L:Fin q→ℕ} (st:Y37 L N R):
  ∀i:Fin R,st.f (Y3 L st.hL (owner st.active i))=PA.low st.room i∧
   st.f (Y18 L st.hL (owner st.active i))=PA.high st.room i:=by
 intro i
 exact ⟨Fin.ext (st.ports i).1,Fin.ext (st.ports i).2⟩
def Y38.port_eq {q N R:ℕ} {L:Fin q→ℕ} (st:Y38 L N R):
  ∀i:Fin R,st.f (Y3 L st.hL (owner st.active i))=PB.tail st.room i∧
   st.f (Y18 L st.hL (owner st.active i))=PB.head st.room i:=by
 intro i
 exact ⟨Fin.ext (st.ports i).1,Fin.ext (st.ports i).2⟩
def Y37.shrink {q N R r:ℕ} {L:Fin q→ℕ} (st:Y37 L N R) (hr:r≤ R):
  Y37 L N r where
 hL:=st.hL
 active:=Nat.le_trans hr st.active
 room:=by have h:=st.room;omega
 f:=st.f
 inj:=st.inj
 ports:=by
  intro i
  have hi:=i.isLt
  let j:Fin R:=⟨i.val,by omega⟩
  exact st.ports j
 bound:=by
  intro v hv
  by_cases hR:isPort R v
  ·let i:Fin R:=⟨v.1.val,hR.1⟩
   have he:v=Y3 L st.hL (owner st.active i):=vert_ext v _ rfl hR.2
   have hi:=i.isLt
   have his:r≤ i.val:=by
    dsimp [i]
    dsimp [isPort] at hv hR
    omega
   rw [he]
   have hp:=st.ports i
   change ((st.f (step (Y3 L st.hL (owner st.active i)))).val:ℤ)-
    (st.f (Y3 L st.hL (owner st.active i))).val<(N:ℤ)-r
   rw [step_zero,hp.1,hp.2]
   have hroom:=st.room
   omega
  ·have hb:=st.bound v hR
   omega
def Y38.shrink {q N R r:ℕ} {L:Fin q→ℕ} (st:Y38 L N R) (hr:r≤ R):
  Y38 L N r where
 hL:=st.hL
 active:=Nat.le_trans hr st.active
 room:=by have h:=st.room;omega
 f:=st.f
 inj:=st.inj
 ports:=by
  intro i
  have hi:=i.isLt
  let j:Fin R:=⟨i.val,by omega⟩
  exact st.ports j
 bound:=by
  intro v hv
  by_cases hR:isPort R v
  ·let i:Fin R:=⟨v.1.val,hR.1⟩
   have he:v=Y3 L st.hL (owner st.active i):=vert_ext v _ rfl hR.2
   have hi:=i.isLt
   have his:r≤ i.val:=by
    dsimp [i]
    dsimp [isPort] at hv hR
    omega
   rw [he]
   have hp:=st.ports i
   change -(N:ℤ)+r<((st.f (step (Y3 L st.hL (owner st.active i)))).val:ℤ)-
    (st.f (Y3 L st.hL (owner st.active i))).val∧
    ((st.f (step (Y3 L st.hL (owner st.active i)))).val:ℤ)-
    (st.f (Y3 L st.hL (owner st.active i))).val<(N:ℤ)-r
   rw [step_zero,hp.1,hp.2]
   have hroom:=st.room
   omega
  ·have hb:=st.bound v hR
   omega
 maximum:=st.maximum
def Y37.grow {q N R:ℕ} {L:Fin q→ℕ} (st:Y37 L N R) (hrp:0< R):
  Y38 (Y6 L R) (N+2*R) R where
 hL:=z38 st.hL
 active:=st.active
 room:=by have h:=st.room;omega
 f:=Y15 st.f st.active hrp
 inj:=z37 st.f st.active hrp st.room st.hL st.port_eq st.inj st.bound
 ports:=z43 st.f st.active hrp st.hL
 bound:=by
  intro v hv
  have hb:=z46 st.f st.active hrp st.room st.hL st.port_eq st.bound v hv
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 maximum:=z47 st.f st.active hrp st.room st.hL st.port_eq st.bound
def Y38.grow {q N R:ℕ} {L:Fin q→ℕ} (st:Y38 L N R) (hrp:0< R):
  Y37 (Y6 L R) (N+2*R) R where
 hL:=z38 st.hL
 active:=st.active
 room:=by have h:=st.room;omega
 f:=grownLabelB st.f st.active hrp st.room
 inj:=z55 st.f st.active hrp st.room st.hL st.port_eq st.inj st.bound st.maximum
 ports:=z56 st.f st.active hrp st.room st.hL
 bound:=by
  intro v hv
  have hb:=z57 st.f st.active hrp st.room st.hL st.port_eq st.bound v hv
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
def EitherState {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 Nonempty (Y37 L N R)∨Nonempty (Y38 L N R)
def EitherState.grow {q N R r:ℕ} {L:Fin q→ℕ} (hs:EitherState L N R)
  (hr:r≤ R) (hrp:0< r):EitherState (Y6 L r) (N+2*r) r:=by
 change Nonempty (Y37 L N R)∨Nonempty (Y38 L N R) at hs
 rcases hs with hA|hB
 ·rcases hA with ⟨st⟩
  exact Or.inr ⟨(st.shrink hr).grow hrp⟩
 ·rcases hB with ⟨st⟩
  exact Or.inl ⟨(st.shrink hr).grow hrp⟩
def EitherState.label {q N R:ℕ} {L:Fin q→ℕ} (hs:EitherState L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f):=by
 change Nonempty (Y37 L N R)∨Nonempty (Y38 L N R) at hs
 rcases hs with hA|hB
 ·rcases hA with ⟨st⟩
  exact ⟨st.f,st.inj⟩
 ·rcases hB with ⟨st⟩
  exact ⟨st.f,st.inj⟩
end C3.G
namespace C3.G
def Terminal {q:ℕ} (H:Fin q→ℕ) (n:ℕ):Prop:=
 ∀i,n≤ i.val→ H i=0
def z58 {q:ℕ} (H:Fin q→ℕ):∃n,Terminal H n:=by
 refine ⟨q,?_⟩
 intro i hi
 have hb:=i.isLt
 omega
def activeLength {q:ℕ} (H:Fin q→ℕ):ℕ:=by
 classical
 exact Nat.find (z58 H)
def z59 {q:ℕ} (H:Fin q→ℕ) (n:ℕ) (hn:Terminal H n):
  activeLength H≤ n:=by
 classical
 exact Nat.find_min' (z58 H) hn
def z60 {q:ℕ} (H:Fin q→ℕ):Terminal H (activeLength H):=by
 classical
 exact Nat.find_spec (z58 H)
def z61 {q:ℕ} (H:Fin q→ℕ)
  (hmono:∀i j,i.val≤ j.val→ H j≤ H i) (i:Fin q) (hi:i.val< activeLength H):
  0< H i:=by
 by_contra hn
 have h0:H i=0:=by omega
 have ht:Terminal H i.val:=by
  intro j hj
  have hm:=hmono i j hj
  omega
 have hle:=z59 H i.val ht
 omega
def z62 (m:ℕ):∀ {q N R:ℕ} {L:Fin q→ℕ} (H:Fin q→ℕ),
  (∀i j,i.val≤ j.val→ H j≤ H i)→(∀i,H i≤ m)→
  EitherState L N R→ Terminal H R→
  ∃K,∃f:Vert (fun i=>L i+2*H i)≃ Fin K,Injective (diff f):=by
 induction m with
 | zero=>
  intro q N R L H hmono hM hs hR
  have hfun:(fun i=>L i+2*H i)=L:=by
   funext i
   have h:=hM i
   have h0:H i=0:=by omega
   simp only [h0,Nat.mul_zero,Nat.add_zero]
  rw [hfun]
  rcases hs.label with ⟨f,hf⟩
  exact ⟨N,f,hf⟩
 | succ m ih=>
  intro q N R L H hmono hM hs hR
  let r:=activeLength H
  have hrr:r≤ R:=z59 H R hR
  by_cases hr0:r=0
  ·have hfun:(fun i=>L i+2*H i)=L:=by
    funext i
    have h0:H i=0:=(z60 H) i (by change r≤ i.val;omega)
    simp only [h0,Nat.mul_zero,Nat.add_zero]
   rw [hfun]
   rcases hs.label with ⟨f,hf⟩
   exact ⟨N,f,hf⟩
  ·have hrp:0< r:=by omega
   let H':Fin q→ℕ:=fun i=>H i-1
   have hmono':∀i j,i.val≤ j.val→ H' j≤ H' i:=by
    intro i j hij
    exact Nat.sub_le_sub_right (hmono i j hij) 1
   have hM':∀i,H' i≤ m:=by
    intro i
    have h:=hM i
    dsimp [H']
    omega
   have ht:Terminal H' r:=by
    intro i hi
    have h0:H i=0:=(z60 H) i hi
    simp only [H',h0,Nat.zero_sub]
   have result:=ih H' hmono' hM' (hs.grow hrr hrp) ht
   have hfun:(fun i=>Y6 L r i+2*H' i)=(fun i=>L i+2*H i):=by
    funext i
    by_cases hi:i.val< r
    ·have hp:0< H i:=z61 H hmono i hi
     dsimp [Y6,H']
     rw [if_pos hi]
     omega
    ·have h0:H i=0:=(z60 H) i (by omega)
     dsimp [Y6,H']
     rw [if_neg hi]
     omega
   rw [hfun] at result
   exact result
end C3.G
namespace C3.B
def Y0 {α:Type*} (G:ℕ) (d:α→ℤ):Prop:=
 ∀x,0≤ d x∨d x≤-(G:ℤ)
def z63 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G≤ N) (d:α→ℤ) (hg:Y0 G d):
  Y0 G (afterA N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t <;> norm_num [afterA] <;> omega
def z64 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G+r≤ N) (d:α→ℤ) (hg:Y0 G d):
  Y0 G (afterB N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  by_cases hz:i.val=0 <;> fin_cases t <;> norm_num [afterB,hz] <;> omega
def z65 {α:Type*} [DecidableEq α] {r G:ℕ}
  (d:α→ℤ) (a:α) (hg:Y0 G d) (ha:0≤ d a):
  Y0 G (raiseMax r d a):=by
 intro x
 by_cases hx:x=a
 ·left
  simp only [raiseMax,if_pos hx]
  subst x
  omega
 ·simpa only [raiseMax,if_neg hx] using hg x
end C3.B
namespace C3.G
open C3.B
def Y37.z66 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y37 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y0 G (diff st.f)):
  Y0 G (diff (st.grow hrp).f):=by
 intro v
 change 0≤ diff (Y15 st.f st.active hrp) v∨
  diff (Y15 st.f st.active hrp) v≤-(G:ℤ)
 rw [z36 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PA.z15 st.room (Y2 st.f)
  (z44 st.f st.active st.room st.hL st.port_eq)]
 apply z63 st.room (by omega)
 intro x
 simpa only [PA.delta,Y2,diff,Equiv.apply_symm_apply] using
  hg (st.f.symm x.val)
def Y38.z66 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y38 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y0 G (diff st.f)):
  Y0 G (diff (st.grow hrp).f):=by
 intro v
 change 0≤ diff (grownLabelB st.f st.active hrp st.room) v∨
  diff (grownLabelB st.f st.active hrp st.room) v≤-(G:ℤ)
 rw [z51 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PB.z15 hrp st.room (Y2 st.f)
  (z33 st.f) (z52 st.f st.active st.room st.hL st.port_eq)]
 apply z64 st.room hG
 apply z65
 ·intro x
  simpa only [PB.delta,Y2,diff,Equiv.apply_symm_apply] using
   hg (st.f.symm x.val)
 ·change 0≤((Y2 st.f (PB.zero st.room).val).val:ℤ)-0
  omega
def GapEither (G:ℕ) {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 G+R≤ N∧((∃st:Y37 L N R,Y0 G (diff st.f))∨
  (∃st:Y38 L N R,Y0 G (diff st.f)))
def GapEither.grow {q N R r G:ℕ} {L:Fin q→ℕ}
  (hs:GapEither G L N R) (hr:r≤ R) (hrp:0< r):
  GapEither G (Y6 L r) (N+2*r) r:=by
 obtain ⟨hG,hst⟩:=hs
 refine ⟨by omega,?_⟩
 rcases hst with ⟨st,hg⟩|⟨st,hg⟩
 ·right
  exact ⟨(st.shrink hr).grow hrp,
   Y37.z66 (st.shrink hr) hrp (by omega) hg⟩
 ·left
  exact ⟨(st.shrink hr).grow hrp,
   Y38.z66 (st.shrink hr) hrp (by omega) hg⟩
def GapEither.label {q N R G:ℕ} {L:Fin q→ℕ}
  (hs:GapEither G L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f)∧Y0 G (diff f):=by
 rcases hs.2 with ⟨st,hg⟩|⟨st,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
end C3.G
namespace C3.B
def SignedGap {α:Type*}(G:ℕ)(d:α→ℤ):Prop:=∀x,d x≤-(G:ℤ)∨(G:ℤ)≤ d x
end C3.B
namespace C3.B
def Y1 {α:Type*} (G:ℕ) (d:α→ℤ):Prop:=
 ∀x,d x≤0∨(G:ℤ)≤ d x
def z68 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G+r≤ N) (d:α→ℤ) (hg:Y1 G d):
  Y1 G (afterA N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  fin_cases t <;> norm_num [afterA] <;> omega
def z69 {α:Type*} {N r G:ℕ}
  (hN:2*r+2≤ N) (hG:G+r≤ N) (d:α→ℤ) (hg:Y1 G d):
  Y1 G (afterB N r d):=by
 intro x
 cases x with
 | inl a=> exact hg a
 | inr p=>
  rcases p with ⟨t,i⟩
  have hi:=i.isLt
  by_cases hz:i.val=0 <;> fin_cases t <;> norm_num [afterB,hz] <;> omega
def z70 {α:Type*} [DecidableEq α] {r G:ℕ}
  (d:α→ℤ) (a:α) (hg:Y1 G d) (ha:0< d a):
  Y1 G (raiseMax r d a):=by
 intro x
 by_cases hx:x=a
 ·subst x
  have h:=hg a
  right
  simp only [raiseMax,if_pos rfl]
  omega
 ·simpa only [raiseMax,if_neg hx] using hg x
end C3.B
namespace C3.G
open C3.B
def z71 {q:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i) (v:Vert L):step v≠v:=by
 intro he
 have hv:=congrArg (fun w:Vert L=>w.2.val) he
 change (rot v.2).val=v.2.val at hv
 have hi:=v.2.isLt
 have hl:=hL v.1
 dsimp [rot] at hv
 split_ifs at hv <;> omega
def z72 {q N:ℕ} {L:Fin q→ℕ}
  (e:Vert L≃ Fin N) (hL:∀i,2≤ L i) (z:Fin N) (hz:z.val=0):
  0<((Y2 e z).val:ℤ)-z.val:=by
 have hn:(Y2 e z).val≠0:=by
  intro h0
  have he:Y2 e z=z:=Fin.ext (by omega)
  have hv:step (e.symm z)=e.symm z:=by
   apply e.injective
   simpa only [Y2,Equiv.apply_symm_apply] using he
  exact z71 hL (e.symm z) hv
 omega
def Y37.z73 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y37 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y1 G (diff st.f)):
  Y1 G (diff (st.grow hrp).f):=by
 intro v
 change diff (Y15 st.f st.active hrp) v≤0∨
  (G:ℤ)≤ diff (Y15 st.f st.active hrp) v
 rw [z36 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PA.z15 st.room (Y2 st.f)
  (z44 st.f st.active st.room st.hL st.port_eq)]
 apply z68 st.room hG
 intro x
 simpa only [PA.delta,Y2,diff,Equiv.apply_symm_apply] using
  hg (st.f.symm x.val)
def Y38.z73 {q N R G:ℕ} {L:Fin q→ℕ}
  (st:Y38 L N R) (hrp:0< R) (hG:G+R≤ N)
  (hg:Y1 G (diff st.f)):
  Y1 G (diff (st.grow hrp).f):=by
 intro v
 change diff (grownLabelB st.f st.active hrp st.room) v≤0∨
  (G:ℤ)≤ diff (grownLabelB st.f st.active hrp st.room) v
 rw [z51 st.f st.active hrp st.room st.hL (fun i=>(st.port_eq i).1)]
 rw [PB.z15 hrp st.room (Y2 st.f)
  (z33 st.f) (z52 st.f st.active st.room st.hL st.port_eq)]
 apply z69 st.room hG
 apply z70
 ·intro x
  simpa only [PB.delta,Y2,diff,Equiv.apply_symm_apply] using
   hg (st.f.symm x.val)
 ·change 0<((Y2 st.f (PB.zero st.room).val).val:ℤ)-0
  exact z72 st.f st.hL (PB.zero st.room) rfl
def PositiveEither (G:ℕ) {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 G+R≤ N∧((∃st:Y37 L N R,Y1 G (diff st.f))∨
  (∃st:Y38 L N R,Y1 G (diff st.f)))
def PositiveEither.grow {q N R r G:ℕ} {L:Fin q→ℕ}
  (hs:PositiveEither G L N R) (hr:r≤ R) (hrp:0< r):
  PositiveEither G (Y6 L r) (N+2*r) r:=by
 obtain ⟨hG,hst⟩:=hs
 refine ⟨by omega,?_⟩
 rcases hst with ⟨st,hg⟩|⟨st,hg⟩
 ·right
  exact ⟨(st.shrink hr).grow hrp,
   Y37.z73 (st.shrink hr) hrp (by omega) hg⟩
 ·left
  exact ⟨(st.shrink hr).grow hrp,
   Y38.z73 (st.shrink hr) hrp (by omega) hg⟩
def PositiveEither.label {q N R G:ℕ} {L:Fin q→ℕ}
  (hs:PositiveEither G L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f)∧Y1 G (diff f):=by
 rcases hs.2 with ⟨st,hg⟩|⟨st,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
 ·exact ⟨st.f,st.inj,hg⟩
end C3.G
namespace C3.G
open C3.B
def reflectedLabel {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N):Vert L≃ Fin N:=
 f.trans Fin.revPerm
def z75 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N) (v:Vert L):
  diff (reflectedLabel f) v=-diff f v:=by
 have hi:=(f v).isLt
 have hj:=(f (step v)).isLt
 change (((f (step v)).rev).val:ℤ)-((f v).rev).val=-diff f v
 rw [Fin.val_rev,Fin.val_rev]
 dsimp [diff]
 omega
def z76 {q N:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hd:Injective (diff f)):
  Injective (diff (reflectedLabel f)):=by
 intro v w he
 apply hd
 rw [z75,z75] at he
 omega
def z77 {q N G:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hg:Y1 G (diff f)):
  Y0 G (diff (reflectedLabel f)):=by
 intro v
 rw [z75]
 have hx:=hg v
 omega
def z78 {q N G:ℕ} {L:Fin q→ℕ} (f:Vert L≃ Fin N)
  (hg:Y0 G (diff f)):
  Y1 G (diff (reflectedLabel f)):=by
 intro v
 rw [z75]
 have hx:=hg v
 omega
end C3.G
namespace C3.BalancedShell
abbrev T (h:ℕ):=2*h+1
def perm (h:ℕ) (i:Fin (T h)):Fin (T h):=
 ⟨if i.val%2=0 then 2*h-i.val/2 else h-1-i.val/2,by
  have hi:=i.isLt
  dsimp [T] at hi ⊢
  split_ifs <;> omega⟩
def z79 (h:ℕ):Injective (perm h):=by
 intro i j he
 have hi:=i.isLt
 have hj:=j.isLt
 have hv:=congrArg Fin.val he
 apply Fin.ext
 dsimp [perm,T] at hv hi hj
 split_ifs at hv <;> omega
def diag (h:ℕ) (i:Fin (T h)):ℤ:=(perm h i).val-(i.val:ℤ)
def sum (h:ℕ) (i:Fin (T h)):ℤ:=(perm h i).val+(i.val:ℤ)
def z80 (h:ℕ) (i:Fin (T h)):
  -2*(h:ℤ)≤ diag h i∧diag h i≤2*h:=by
 have hi:=i.isLt
 dsimp [diag,perm,T] at*
 split_ifs <;> omega
def z81 (h:ℕ) (i:Fin (T h)):
  (h:ℤ)≤ sum h i∧sum h i≤3*h:=by
 have hi:=i.isLt
 dsimp [sum,perm,T] at*
 split_ifs <;> omega
def z82 (h:ℕ) (h3:T h%3≠0):Injective (diag h):=by
 intro i j he
 have hi:=i.isLt
 have hj:=j.isLt
 apply Fin.ext
 dsimp [diag,perm,T] at he hi hj h3
 split_ifs at he <;> omega
def z83 (h:ℕ) (h3:T h%3≠0) (i j:Fin (T h)):
  diag h i≠(T h:ℤ)+diag h j:=by
 intro he
 have hi:=i.isLt
 have hj:=j.isLt
 dsimp [diag,perm,T] at he hi hj h3
 split_ifs at he <;> omega
def z84 (h:ℕ) (i:Fin (T h)) (hi0:i.val≠0):
  diag h i<2*h:=by
 have hi:=i.isLt
 dsimp [diag,perm,T] at*
 split_ifs <;> omega
def z85 (h:ℕ) (h3:T h%3≠0):Injective (sum h):=by
 intro i j he
 have hi:=i.isLt
 have hj:=j.isLt
 apply Fin.ext
 dsimp [sum,perm,T] at he hi hj
 split_ifs at he <;> omega
def z86 (h:ℕ) (h3:T h%3≠0) (i j:Fin (T h)):
  sum h i≠(T h:ℤ)+sum h j:=by
 have hi:=z81 h i
 have hj:=z81 h j
 dsimp [T]
 omega
end C3.BalancedShell

namespace C3.BalancedShell
abbrev V (h:ℕ):=Fin 6×Fin (T h)
def label (h N:ℕ) (v:V h):ℤ:=
 let t:ℤ:=T h
 let i:ℤ:=v.2.val
 let g:ℤ:=(perm h v.2).val
 match v.1.val with
 | 0=> i
 | 1=> t+i
 | 2=> 3*t-1-g
 | 3=> (N:ℤ)+3*t+g
 | 4=> (N:ℤ)+5*t-1-i
 | _=> (N:ℤ)+6*t-1-i
def delta (h N:ℕ) (v:V h):ℤ:=
 let t:ℤ:=T h
 let i:ℤ:=v.2.val
 let g:ℤ:=(perm h v.2).val
 match v.1.val with
 | 0=> (N:ℤ)+6*t-1-2*i
 | 1=> (N:ℤ)+4*t-1-2*i
 | 2=> -3*t+1+i+g
 | 3=> -(N:ℤ)-2*t+i-g
 | 4=> -2*t+1+i+g
 | _=> -(N:ℤ)-3*t+i-g
def nextBand:Fin 6→ Fin 6:=![5,4,0,1,3,2]
def next {h:ℕ} (v:V h):V h:=(nextBand v.1,v.2)
def z87 (h N:ℕ) (v:V h):
  label h N (next v)-label h N v=delta h N v:=by
 rcases v with ⟨b,i⟩
 fin_cases b
 ·change ((N:ℤ)+6*(T h:ℤ)-1-(i.val:ℤ))-((i.val:ℤ))=((N:ℤ)+6*(T h:ℤ)-1-2*(i.val:ℤ))
  ring
 ·change ((N:ℤ)+5*(T h:ℤ)-1-(i.val:ℤ))-((T h:ℤ)+(i.val:ℤ))=((N:ℤ)+4*(T h:ℤ)-1-2*(i.val:ℤ))
  ring
 ·change ((i.val:ℤ))-(3*(T h:ℤ)-1-((perm h i).val:ℤ))=(-3*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))
  ring
 ·change ((T h:ℤ)+(i.val:ℤ))-((N:ℤ)+3*(T h:ℤ)+((perm h i).val:ℤ))=(-(N:ℤ)-2*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))
  ring
 ·change ((N:ℤ)+3*(T h:ℤ)+((perm h i).val:ℤ))-((N:ℤ)+5*(T h:ℤ)-1-(i.val:ℤ))=(-2*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))
  ring
 ·change (3*(T h:ℤ)-1-((perm h i).val:ℤ))-((N:ℤ)+6*(T h:ℤ)-1-(i.val:ℤ))=(-(N:ℤ)-3*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))
  ring

def z88 (h N:ℕ) (v:V h):0≤ label h N v∧label h N v< N+6*(T h:ℤ):=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hg:=(perm h i).isLt
 have hs:=z81 h i
 have hd:=z80 h i
 dsimp [sum,diag,T] at hs hd hi hg
 fin_cases b
 ·change 0≤((i.val:ℤ))∧((i.val:ℤ))<(N:ℤ)+6*(T h:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change 0≤((T h:ℤ)+(i.val:ℤ))∧((T h:ℤ)+(i.val:ℤ))<(N:ℤ)+6*(T h:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change 0≤(3*(T h:ℤ)-1-((perm h i).val:ℤ))∧(3*(T h:ℤ)-1-((perm h i).val:ℤ))<(N:ℤ)+6*(T h:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change 0≤((N:ℤ)+3*(T h:ℤ)+((perm h i).val:ℤ))∧((N:ℤ)+3*(T h:ℤ)+((perm h i).val:ℤ))<(N:ℤ)+6*(T h:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change 0≤((N:ℤ)+5*(T h:ℤ)-1-(i.val:ℤ))∧((N:ℤ)+5*(T h:ℤ)-1-(i.val:ℤ))<(N:ℤ)+6*(T h:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change 0≤((N:ℤ)+6*(T h:ℤ)-1-(i.val:ℤ))∧((N:ℤ)+6*(T h:ℤ)-1-(i.val:ℤ))<(N:ℤ)+6*(T h:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

def block (h N:ℕ) (b:Fin 6):ℤ:=
 if b.val<3 then (b.val:ℤ)*T h else (N:ℤ)+(b.val:ℤ)*T h
def inner (h:ℕ) (b:Fin 6) (i:Fin (T h)):ℤ:=
 if b.val=2 then (T h:ℤ)-1-(perm h i).val
 else if b.val=3 then (perm h i).val
 else if b.val<2 then i.val else (T h:ℤ)-1-i.val
def splitLabel (h N:ℕ) (b:Fin 6) (i:Fin (T h)):
 label h N (b,i)=block h N b+inner h b i:=by
 fin_cases b <;> norm_num [label,block,inner] <;> ring
def innerBound (h:ℕ) (b:Fin 6) (i:Fin (T h)):
 0 ≤ inner h b i ∧ inner h b i < T h:=by
 have hi:=i.isLt
 have hj:=(perm h i).isLt
 unfold inner
 split_ifs <;> omega
def z9 (h N:ℕ):Injective (label h N):=by
 rintro ⟨b,i⟩ ⟨c,j⟩ he
 rw [splitLabel,splitLabel] at he
 have hi:=innerBound h b i
 have hj:=innerBound h c j
 have hbc:b.val=c.val:=by
  by_contra hn
  have hsep (u v:Fin 6) (hlt:u.val<v.val):block h N u+T h ≤ block h N v:=by
   have ht:=mul_le_mul_of_nonneg_right (show (u.val:ℤ)+1≤(v.val:ℤ) by omega)
     (Int.natCast_nonneg (T h))
   rw [add_mul,one_mul] at ht
   unfold block
   split_ifs <;> omega
  rcases lt_or_gt_of_ne hn with hl|hl
  · have:=hsep b c hl
    omega
  · have:=hsep c b hl
    omega
 have hb:=Fin.ext hbc
 subst c
 have hh:inner h b i=inner h b j:=by omega
 unfold inner at hh
 have hij:i=j:=by
  split_ifs at hh
  · apply z79 h
    apply Fin.ext
    omega
  · apply z79 h
    apply Fin.ext
    omega
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
 subst j
 rfl
def zone (h N:ℕ) (x:ℤ):ℕ:=
 if (N:ℤ)+4*(T h:ℤ)<x then 0 else if 0<x then 1 else if -3*(T h:ℤ)<x then 2 else 3
def group (b:Fin 6):ℕ:=if b.val<2 then b.val else if b.val%2=0 then 2 else 3
def region (h N:ℕ) (hN:3*T h≤N) (v:V h):
 zone h N (delta h N v)=group v.1:=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hd:=z80 h i
 have hs:=z81 h i
 have ht:=(perm h i).isLt
 fin_cases b <;> norm_num [zone,group,delta] <;>
   dsimp [diag,sum,T] at * <;> split_ifs <;> omega
def z90 (h N:ℕ) (h3:T h%3≠0) (hN:3*T h≤ N):
  Injective (delta h N):=by
 rintro ⟨b,i⟩ ⟨c,j⟩ he
 have hg:group b=group c:=(region h N hN (b,i)).symm.trans ((congrArg (zone h N) he).trans (region h N hN (c,j)))
 have hi:=i.isLt
 have hj:=j.isLt
 have hc: b=c ∨ (b=2∧c=4) ∨ (b=4∧c=2) ∨ (b=3∧c=5) ∨ (b=5∧c=3):=
   (show ∀ b c:Fin 6,group b=group c→ b=c ∨ (b=2∧c=4) ∨ (b=4∧c=2) ∨
    (b=3∧c=5) ∨ (b=5∧c=3) by decide +kernel) _ _ hg
 rcases hc with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · refine Prod.ext rfl ?_
   change i=j
   fin_cases b
   · change (N:ℤ)+6*(T h:ℤ)-1-2*i.val=(N:ℤ)+6*(T h:ℤ)-1-2*j.val at he
     exact Fin.ext (by omega)
   · change (N:ℤ)+4*(T h:ℤ)-1-2*i.val=(N:ℤ)+4*(T h:ℤ)-1-2*j.val at he
     exact Fin.ext (by omega)
   · change -3*(T h:ℤ)+1+(i.val:ℤ)+(perm h i).val=-3*(T h:ℤ)+1+(j.val:ℤ)+(perm h j).val at he
     exact z85 h h3 (by unfold sum;omega)
   · change -(N:ℤ)-2*(T h:ℤ)+(i.val:ℤ)-(perm h i).val=-(N:ℤ)-2*(T h:ℤ)+(j.val:ℤ)-(perm h j).val at he
     exact z82 h h3 (by unfold diag;omega)
   · change -2*(T h:ℤ)+1+(i.val:ℤ)+(perm h i).val=-2*(T h:ℤ)+1+(j.val:ℤ)+(perm h j).val at he
     exact z85 h h3 (by unfold sum;omega)
   · change -(N:ℤ)-3*(T h:ℤ)+(i.val:ℤ)-(perm h i).val=-(N:ℤ)-3*(T h:ℤ)+(j.val:ℤ)-(perm h j).val at he
     exact z82 h h3 (by unfold diag;omega)
 · exfalso; apply z86 h h3 i j
   change -3*(T h:ℤ)+1+(i.val:ℤ)+(perm h i).val=-2*(T h:ℤ)+1+(j.val:ℤ)+(perm h j).val at he
   unfold sum;omega
 · exfalso; apply z86 h h3 j i
   change -2*(T h:ℤ)+1+(i.val:ℤ)+(perm h i).val=-3*(T h:ℤ)+1+(j.val:ℤ)+(perm h j).val at he
   unfold sum;omega
 · exfalso; apply z83 h h3 i j
   change -(N:ℤ)-2*(T h:ℤ)+(i.val:ℤ)-(perm h i).val=-(N:ℤ)-3*(T h:ℤ)+(j.val:ℤ)-(perm h j).val at he
   unfold diag;omega
 · exfalso; apply z83 h h3 j i
   change -(N:ℤ)-3*(T h:ℤ)+(i.val:ℤ)-(perm h i).val=-(N:ℤ)-2*(T h:ℤ)+(j.val:ℤ)-(perm h j).val at he
   unfold diag;omega
def z91 (h N:ℕ) (v:V h):
  (-((5*h+2:ℕ):ℤ)≤ delta h N v∧delta h N v≤-((h+1:ℕ):ℤ))∨
  (N:ℤ)< delta h N v∨delta h N v< -(N:ℤ):=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hg:=(perm h i).isLt
 have hs:=z81 h i
 have hd:=z80 h i
 dsimp [sum,diag,T] at hs hd hi hg
 fin_cases b
 ·change (-((5*h+2:ℕ):ℤ)≤((N:ℤ)+6*(T h:ℤ)-1-2*(i.val:ℤ))∧((N:ℤ)+6*(T h:ℤ)-1-2*(i.val:ℤ))≤-((h+1:ℕ):ℤ))∨(N:ℤ)<((N:ℤ)+6*(T h:ℤ)-1-2*(i.val:ℤ))∨((N:ℤ)+6*(T h:ℤ)-1-2*(i.val:ℤ))< -(N:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change (-((5*h+2:ℕ):ℤ)≤((N:ℤ)+4*(T h:ℤ)-1-2*(i.val:ℤ))∧((N:ℤ)+4*(T h:ℤ)-1-2*(i.val:ℤ))≤-((h+1:ℕ):ℤ))∨(N:ℤ)<((N:ℤ)+4*(T h:ℤ)-1-2*(i.val:ℤ))∨((N:ℤ)+4*(T h:ℤ)-1-2*(i.val:ℤ))< -(N:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change (-((5*h+2:ℕ):ℤ)≤(-3*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))∧(-3*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))≤-((h+1:ℕ):ℤ))∨(N:ℤ)<(-3*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))∨(-3*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))< -(N:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change (-((5*h+2:ℕ):ℤ)≤(-(N:ℤ)-2*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))∧(-(N:ℤ)-2*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))≤-((h+1:ℕ):ℤ))∨(N:ℤ)<(-(N:ℤ)-2*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))∨(-(N:ℤ)-2*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))< -(N:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change (-((5*h+2:ℕ):ℤ)≤(-2*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))∧(-2*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))≤-((h+1:ℕ):ℤ))∨(N:ℤ)<(-2*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))∨(-2*(T h:ℤ)+1+(i.val:ℤ)+((perm h i).val:ℤ))< -(N:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 ·change (-((5*h+2:ℕ):ℤ)≤(-(N:ℤ)-3*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))∧(-(N:ℤ)-3*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))≤-((h+1:ℕ):ℤ))∨(N:ℤ)<(-(N:ℤ)-3*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))∨(-(N:ℤ)-3*(T h:ℤ)+(i.val:ℤ)-((perm h i).val:ℤ))< -(N:ℤ)
  simp only [T,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

end C3.BalancedShell

namespace C3.BalancedShell
def z93 (h N:ℕ) (v:V h):
  label h N v<3*(T h:ℤ)∨(N:ℤ)+3*(T h:ℤ)≤ label h N v:=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hg:=(perm h i).isLt
 dsimp [T] at hi hg
 fin_cases b <;> norm_num [label,T] <;> omega
abbrev Y11 (h N:ℕ):=Fin N ⊕ V h
def Y8 (h N:ℕ):Y11 h N→ℤ
 | .inl i=> 3*(T h:ℤ)+i.val
 | .inr v=> label h N v
def z94 (h N:ℕ) (v:Y11 h N):
  0≤ Y8 h N v∧Y8 h N v<(N+6*T h:ℕ):=by
 cases v with
 | inl i=>
  have hi:=i.isLt
  dsimp [Y8,T]
  omega
 | inr v=>
  have hv:=z88 h N v
  dsimp [Y8]
  exact_mod_cast hv
def z95 (h N:ℕ):Injective (Y8 h N):=by
 intro x y he
 cases x with
 | inl i=>
  cases y with
  | inl j=>
   have hij:i=j:=Fin.ext (by dsimp [Y8] at he;omega)
   subst j
   rfl
  | inr v=>
   have hi:=i.isLt
   have hv:=z93 h N v
   dsimp [T] at hv
   dsimp [Y8] at he
   rcases hv with hv|hv <;> omega
 | inr v=>
  cases y with
  | inl i=>
   have hi:=i.isLt
   have hv:=z93 h N v
   dsimp [T] at hv
   dsimp [Y8] at he
   rcases hv with hv|hv <;> omega
  | inr w=>
   have hvw:=z9 h N he
   subst w
   rfl
def combinedLabel (h N:ℕ) (v:Y11 h N):Fin (N+6*T h):=
 ⟨(Y8 h N v).toNat,by have hv:=z94 h N v;omega⟩
def z96 (h N:ℕ) (v:Y11 h N):
  ((combinedLabel h N v).val:ℤ)=Y8 h N v:=by
 have hv:=z94 h N v
 dsimp [combinedLabel]
 omega
def combinedEquiv (h N:ℕ):Y11 h N≃ Fin (N+6*T h):=
 Equiv.ofBijective (combinedLabel h N)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
   intro x y he
   apply z95 h N
   have hz:=congrArg (fun z:Fin (N+6*T h)=>(z.val:ℤ)) he
   simpa only [z96] using hz,
   by simp only [Y11,V,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]⟩)
def z97 (h N:ℕ) (v:Y11 h N):
  ((combinedEquiv h N v).val:ℤ)=Y8 h N v:=
 z96 h N v
def oldDelta {N:ℕ} (s:Fin N→ Fin N) (i:Fin N):ℤ:=(s i).val-(i.val:ℤ)
def Y25 {h N:ℕ} (s:Fin N→ Fin N):Y11 h N→ Y11 h N
 | .inl i=> .inl (s i)
 | .inr v=> .inr (next v)
def Y21 {h N:ℕ} (s:Fin N→ Fin N):Y11 h N→ℤ
 | .inl i=> oldDelta s i
 | .inr v=> delta h N v
def z98 {h N:ℕ} (s:Fin N→ Fin N) (v:Y11 h N):
  Y8 h N (Y25 s v)-Y8 h N v=Y21 s v:=by
 cases v with
 | inl i=> dsimp [Y8,Y25,Y21,oldDelta];ring
 | inr v=> exact z87 h N v
def z99 (h N:ℕ) (s:Fin N→ Fin N)
  (hgap:∀i,0≤ oldDelta s i∨oldDelta s i≤-((5*h+3:ℕ):ℤ)) (i:Fin N) (v:V h):
  oldDelta s i≠delta h N v:=by
 intro he
 have hi:=i.isLt
 have hs:=(s i).isLt
 have hr:=z91 h N v
 have hg:=hgap i
 dsimp [T] at hr hg
 dsimp [oldDelta] at he hg
 rcases hr with hr|hr|hr
 ·rcases hg with hg|hg <;> omega
 ·omega
 ·omega
def z100 (h N:ℕ) (h3:T h%3≠0) (hN:3*T h≤ N)
  (s:Fin N→ Fin N) (hd:Injective (oldDelta s))
  (hgap:∀i,0≤ oldDelta s i∨oldDelta s i≤-((5*h+3:ℕ):ℤ)):
  Injective (Y21 (h:=h) s):=by
 intro x y he
 cases x with
 | inl i=>
  cases y with
  | inl j=>
   have hij:=hd he
   subst j
   rfl
  | inr v=> exact False.elim (z99 h N s hgap i v he)
 | inr v=>
  cases y with
  | inl i=> exact False.elim (z99 h N s hgap i v he.symm)
  | inr w=>
   have hvw:=z90 h N h3 hN he
   subst w
   rfl
end C3.BalancedShell
namespace C3.BalancedShell
def critical (h:ℕ):V h:=((5:Fin 6),⟨0,by dsimp [T];omega⟩)
def z102 (h N:ℕ):label h N (critical h)=(N:ℤ)+6*(T h:ℤ)-1:=by
 norm_num [label,critical]
def z103 (h N:ℕ):delta h N (critical h)=-(N:ℤ)-3*(T h:ℤ)-2*h:=by
 norm_num [delta,critical,perm]
def z104 (h N:ℕ) (hN:3*T h≤ N) (v:V h) (hv:v≠critical h):
  delta h N (critical h)< delta h N v:=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hp:=(perm h i).isLt
 have hd:=z80 h i
 have hv0:b.val=5→ i.val≠0:=by
  intro hb hi0
  apply hv
  apply Prod.ext
  ·exact Fin.ext hb
  ·exact Fin.ext hi0
 dsimp [diag,T] at hd hi hp hN
 rw [z103]
 fin_cases b
 all_goals norm_num [delta,T]
 all_goals try omega
 have hs:=z84 h i (hv0 rfl)
 dsimp [diag] at hs
 omega
def isPort (h r:ℕ) (v:V h):Prop:=
 (v.1.val=0∧v.2.val< r)∨(v.1.val=1∧T h+v.2.val< r)
def z105 (h N r:ℕ) (hN:3*T h≤ N) (hr:r≤2*T h)
  (v:V h) (hv:¬isPort h r v):
  -((N:ℤ)+6*T h)+r< delta h N v∧delta h N v<(N:ℤ)+6*T h-r:=by
 rcases v with ⟨b,i⟩
 have hi:=i.isLt
 have hp:=(perm h i).isLt
 have hd:=z80 h i
 dsimp [diag,T] at hd hi hp hN hr
 fin_cases b <;> norm_num [delta,isPort,T] at hv ⊢ <;> omega
end C3.BalancedShell
namespace C3.BalancedShell
def band (a:Fin 2) (p:Fin 3):Fin 6:=if a.val=0 then ![0,5,2] p else ![1,4,3] p
def z106:∀a b p q,band a p=band b q→ a=b∧p=q:=by decide
def band_next:∀a p,band a (p+1)=nextBand (band a p):=by decide
abbrev Tri (h:ℕ):=(Fin 2×Fin (T h))×Fin 3
def triNext {h:ℕ} (v:Tri h):Tri h:=(v.1,v.2+1)
def toOuter {h:ℕ} (v:Tri h):V h:=(band v.1.1 v.2,v.1.2)
def z107 (h:ℕ):Injective (@toOuter h):=by
 rintro ⟨⟨a,i⟩,p⟩ ⟨⟨b,j⟩,q⟩ he
 have hb:band a p=band b q:=congrArg Prod.fst he
 have hi:i=j:=congrArg Prod.snd he
 obtain ⟨ha,hp⟩:=z106 a b p q hb
 subst b;subst j;subst q
 rfl
def triEquiv (h:ℕ):Tri h≃ V h:=
 Equiv.ofBijective toOuter ((Fintype.bijective_iff_injective_and_card _).2
  ⟨z107 h,by simp only [Tri,V,Fintype.card_prod,Fintype.card_fin];omega⟩)
def z108 (h:ℕ) (v:Tri h):triEquiv h (triNext v)=next (triEquiv h v):=by
 rcases v with ⟨⟨a,i⟩,p⟩
 change (band a (p+1),i)=(nextBand (band a p),i)
 rw [band_next]
abbrev OrderedTri (h:ℕ):=Fin (2*T h)×Fin 3
def Y13 (h:ℕ):OrderedTri h≃ V h:=
 (Equiv.prodCongr (finProdFinEquiv.symm:Fin (2*T h)≃ Fin 2×Fin (T h))
  (Equiv.refl (Fin 3))).trans (triEquiv h)
def Y14 {h:ℕ} (v:OrderedTri h):OrderedTri h:=(v.1,v.2+1)
def z109 (h:ℕ) (v:OrderedTri h):
  Y13 h (Y14 v)=next (Y13 h v):=by
 exact z108 h ((finProdFinEquiv.symm v.1),v.2)
def z110 (h N:ℕ) (u:Fin 2×Fin (T h)):
  label h N (triEquiv h (u,0))=(u.2.val:ℤ)+T h*u.1.val:=by
 rcases u with ⟨a,i⟩
 fin_cases a <;> norm_num [triEquiv,toOuter,band,label,T] <;> omega
def z111 (h N:ℕ) (u:Fin 2×Fin (T h)):
  label h N (triEquiv h (u,1))=(N:ℤ)+6*T h-1-((u.2.val:ℤ)+T h*u.1.val):=by
 rcases u with ⟨a,i⟩
 fin_cases a <;> norm_num [triEquiv,toOuter,band,label,T] <;> omega
def z112 (h N:ℕ) (j:Fin (2*T h)):
  label h N (Y13 h (j,0))=j.val:=by
 change label h N (triEquiv h (finProdFinEquiv.symm j,0))=(j.val:ℤ)
 rw [z110]
 have hv:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
 change (finProdFinEquiv.symm j).2.val+T h*(finProdFinEquiv.symm j).1.val=j.val at hv
 exact_mod_cast hv
def z113 (h N:ℕ) (j:Fin (2*T h)):
  label h N (Y13 h (j,1))=(N:ℤ)+6*T h-1-j.val:=by
 change label h N (triEquiv h (finProdFinEquiv.symm j,1))=_
 rw [z111]
 have hv:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply j)
 change (finProdFinEquiv.symm j).2.val+T h*(finProdFinEquiv.symm j).1.val=j.val at hv
 omega
def z114 (h r:ℕ) (u:Fin 2×Fin (T h)) (p:Fin 3):
  isPort h r (triEquiv h (u,p))↔u.2.val+T h*u.1.val< r∧p=0:=by
 rcases u with ⟨a,i⟩
 fin_cases a <;> fin_cases p <;> norm_num [isPort,triEquiv,toOuter,band,T] <;> omega
def z115 (h r:ℕ) (v:OrderedTri h):
  isPort h r (Y13 h v)↔v.1.val< r∧v.2=0:=by
 change isPort h r (triEquiv h (finProdFinEquiv.symm v.1,v.2))↔_
 rw [z114]
 have hv:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply v.1)
 change (finProdFinEquiv.symm v.1).2.val+T h*(finProdFinEquiv.symm v.1).1.val=v.1.val at hv
 rw [hv]
def Y10 (h N:ℕ):Y11 h N≃ Fin (N+6*T h):=
 (combinedEquiv h N).trans Fin.revPerm
def z116 (h N:ℕ) (v:Y11 h N):
  ((Y10 h N v).val:ℤ)=(N:ℤ)+6*T h-1-Y8 h N v:=by
 have hb:=z94 h N v
 have he:=z97 h N v
 change (((combinedEquiv h N v).rev).val:ℤ)=_
 rw [Fin.val_rev]
 omega
def z117 (h N:ℕ) (s:Fin N→ Fin N) (v:Y11 h N):
  ((Y10 h N (Y25 s v)).val:ℤ)-(Y10 h N v).val=
   -Y21 s v:=by
 rw [z116,z116,←z98]
 ring
def combinedPort (h N r:ℕ):Y11 h N→ Prop
 | .inl _=> False
 | .inr v=> isPort h r v
def z118 (h N r:ℕ) (hN:3*T h≤ N) (hr:r≤2*T h)
  (s:Fin N→ Fin N) (v:Y11 h N) (hv:¬combinedPort h N r v):
  -((N:ℤ)+6*T h)+r< -Y21 s v∧-Y21 s v<(N:ℤ)+6*T h-r:=by
 cases v with
 | inl i=>
  have hi:=i.isLt
  have hs:=(s i).isLt
  dsimp [Y21,oldDelta,T]
  dsimp [T] at hN hr
  omega
 | inr v=>
  have hb:=z105 h N r hN hr v hv
  dsimp [Y21]
  dsimp [T] at hb ⊢
  omega
def z119 (h N:ℕ) (hN:3*T h≤ N) (s:Fin N→ Fin N)
  (v w:Y11 h N) (hw:(Y10 h N w).val=0)
  (hv:(Y10 h N v).val≠0):
  -Y21 s v< -Y21 s w:=by
 have hcw:Y8 h N w=Y8 h N (.inr (critical h)):=by
  have hr:=z116 h N w
  change Y8 h N w=label h N (critical h)
  rw [z102]
  omega
 have hew:w=Sum.inr (critical h):=z95 h N hcw
 subst w
 have hcv:v≠Sum.inr (critical h):=by
  intro he
  subst v
  apply hv
  have hr:=z116 h N (Sum.inr (critical h))
  change ((Y10 h N (Sum.inr (critical h))).val:ℤ)=
   (N:ℤ)+6*T h-1-label h N (critical h) at hr
  rw [z102] at hr
  omega
 cases v with
 | inl i=>
  have hi:=i.isLt
  have hs:=(s i).isLt
  have hc:=z103 h N
  dsimp [Y21,oldDelta]
  dsimp [T] at hN hc
  omega
 | inr v=>
  have hb:=z104 h N hN v (by intro he;exact hcv (congrArg Sum.inr he))
  exact neg_lt_neg hb
end C3.BalancedShell
namespace C3.G
namespace Balanced
open C3.BalancedShell
def Y7 {q:ℕ} (h:ℕ) (L:Fin q→ℕ):Fin (2*T h)⊕Fin q→ℕ:=
 Sum.elim (fun _=>3) L
def padded {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (i:Fin (2*T h+q)):ℕ:=
 Y7 h L (finSumFinEquiv.symm i)
def leftEquiv {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
  Vert (padded h L)≃Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i):=
 Equiv.sigmaCongrLeft (β:=fun i=>Fin (Y7 h L i)) finSumFinEquiv.symm
def Y17 {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
  (Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i))≃ OrderedTri h⊕Vert L:=
 (Equiv.sumSigmaDistrib (fun i=>Fin (Y7 h L i))).trans
  (Equiv.sumCongr (Equiv.sigmaEquivProd (Fin (2*T h)) (Fin 3)) (Equiv.refl (Vert L)))
def components {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
 Vert (padded h L)≃ OrderedTri h⊕Vert L:=(leftEquiv h L).trans (Y17 h L)
def sumStep {q:ℕ} {h:ℕ} {L:Fin q→ℕ}
 (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
 Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i):=⟨v.1,rot v.2⟩
def Y30 {q:ℕ} {h:ℕ} {L:Fin q→ℕ}:OrderedTri h⊕Vert L→ OrderedTri h⊕Vert L
 | .inl v=> .inl (Y14 v)
 | .inr v=> .inr (step v)
def left_step {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
 leftEquiv h L (step v)=sumStep (leftEquiv h L v):=rfl
def z120 {q:ℕ} (h:ℕ) (L:Fin q→ℕ)
  (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
  Y17 h L (sumStep v)=Y30 (Y17 h L v):=by
 rcases v with ⟨i,p⟩
 cases i with
 | inl j=>
  change Fin 3 at p
  change Sum.inl (j,rot p)=Sum.inl (j,p+(1:Fin 3))
  rw [z29,finRotate_apply]
 | inr j=> rfl
def z121 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
  components h L (step v)=Y30 (components h L v):=by
 change Y17 h L (leftEquiv h L (step v))=_
 rw [left_step]
 exact z120 h L (leftEquiv h L v)
def z122 {q:ℕ} (h:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i):
  ∀i,2≤ padded h L i:=by
 intro i
 dsimp [padded]
 cases finSumFinEquiv.symm i with
 | inl j=> change 2≤3;decide
 | inr j=> exact hL j
def z123 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (j:Fin (2*T h)):
  padded h L (Fin.castAdd q j)=3:=by
 simp only [padded,finSumFinEquiv_symm_apply_castAdd,Y7,Sum.elim_inl]
def z124 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (j:Fin (2*T h))
  (p:Fin (padded h L (Fin.castAdd q j))):
  components h L ⟨Fin.castAdd q j,p⟩=
   Sum.inl (j,⟨p.val,by simpa only [z123] using p.isLt⟩):=by
 rcases p with ⟨p,hp⟩
 change Y17 h L ⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩=_
 have hi:finSumFinEquiv.symm (Fin.castAdd q j)=Sum.inl j:=
  finSumFinEquiv_symm_apply_castAdd j
 have hs:(⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩:
   Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i))=
   ⟨Sum.inl j,⟨p,by simpa only [z123,Y7,Sum.elim_inl] using hp⟩⟩:=by
  apply Sigma.ext hi
  exact (Fin.heq_ext_iff (congrArg (Y7 h L) hi)).2 rfl
 rw [hs]
 rfl
def Y5 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N):
  Vert (padded h L)≃ Y11 h N:=
 (components h L).trans ((Equiv.sumCongr (Y13 h) e).trans (Equiv.sumComm _ _))
def z125 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (v:Vert (padded h L)):
  Y5 h e (step v)=Y25 (Y2 e) (Y5 h e v):=by
 change (Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e)
  (components h L (step v)))=Y25 (Y2 e)
  ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e) (components h L v)))
 rw [z121]
 generalize components h L v=w
 cases w with
 | inl v=>
  change Sum.inr (Y13 h (Y14 v))=Sum.inr (next (Y13 h v))
  rw [z109]
 | inr v=>
  change Sum.inl (e (step v))=Sum.inl (e (step (e.symm (e v))))
  rw [Equiv.symm_apply_apply]
end Balanced
end C3.G
namespace C3.G.Balanced
open C3.BalancedShell
def Y19 {q:ℕ} {h:ℕ} {L:Fin q→ℕ}:OrderedTri h⊕Vert L→ Fin (2*T h+q)
 | .inl v=> Fin.castAdd q v.1
 | .inr v=> Fin.natAdd (2*T h) v.1
def Y16 {q:ℕ} {h:ℕ} {L:Fin q→ℕ}:OrderedTri h⊕Vert L→ℕ
 | .inl v=> v.2.val
 | .inr v=> v.2.val
def componentPort {q:ℕ} {h:ℕ} {L:Fin q→ℕ} (r:ℕ):OrderedTri h⊕Vert L→ Prop
 | .inl v=> v.1.val< r∧v.2.val=0
 | .inr _=> False
def z126 {q:ℕ} (h:ℕ) (L:Fin q→ℕ)
  (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
  Y19 (Y17 h L v)=finSumFinEquiv v.1:=by
 rcases v with ⟨i,p⟩
 cases i <;> rfl
def z127 {q:ℕ} (h:ℕ) (L:Fin q→ℕ)
  (v:Σi:Fin (2*T h)⊕Fin q,Fin (Y7 h L i)):
  Y16 (Y17 h L v)=v.2.val:=by
 rcases v with ⟨i,p⟩
 cases i <;> rfl
def z128 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
  Y19 (components h L v)=v.1:=by
 change Y19 (Y17 h L (leftEquiv h L v))=v.1
 rw [z126]
 exact finSumFinEquiv.apply_symm_apply v.1
def z129 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (v:Vert (padded h L)):
  Y16 (components h L v)=v.2.val:=by
 change Y16 (Y17 h L (leftEquiv h L v))=v.2.val
 rw [z127]
 rfl
def z130 {q:ℕ} (h r:ℕ) (L:Fin q→ℕ) (hr:r≤2*T h)
  (v:Vert (padded h L)):
  componentPort r (components h L v)↔C3.G.isPort r v:=by
 have hi:=congrArg Fin.val (z128 h L v)
 have hp:=z129 h L v
 cases he:components h L v with
 | inl w=>
  simp only [he,Y19,Fin.val_castAdd] at hi
  simp only [he,Y16] at hp
  change (w.1.val< r∧w.2.val=0)↔v.1.val< r∧v.2.val=0
  omega
 | inr w=>
  simp only [he,Y19,Fin.val_natAdd] at hi
  change False↔v.1.val< r∧v.2.val=0
  constructor
  ·intro hf;exact hf.elim
  ·rintro ⟨hvr,hvp⟩
   change 2*T h+w.1.val=v.1.val at hi
   omega
def z131 {q N:ℕ} (h r:ℕ) {L:Fin q→ℕ} (hr:r≤2*T h)
  (e:Vert L≃ Fin N) (v:Vert (padded h L)):
  combinedPort h N r (Y5 h e v)↔C3.G.isPort r v:=by
 have hm:∀w:OrderedTri h⊕Vert L,
   combinedPort h N r ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e) w))↔
    componentPort r w:=by
  intro w
  cases w with
  | inl w=>
   change C3.BalancedShell.isPort h r (Y13 h w)↔w.1.val< r∧w.2.val=0
   rw [z115]
   have hz:∀p:Fin 3,p=0↔p.val=0:=by decide
   rw [hz]
  | inr w=> rfl
 exact (hm (components h L v)).trans (z130 h r L hr v)
def Y23 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N):
 Vert (padded h L)≃ Fin (N+6*T h):=(Y5 h e).trans (Y10 h N)
def seed_diff {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (v:Vert (padded h L)):
  diff (Y23 h e) v=-Y21 (Y2 e) (Y5 h e v):=by
 change ((Y10 h N (Y5 h e (step v))).val:ℤ)-
  (Y10 h N (Y5 h e v)).val=_
 rw [z125,z117]
def seed_zero {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i)
  (e:Vert L≃ Fin N) (j:Fin (2*T h)):
  (Y23 h e (Y3 (padded h L) (z122 h hL) (Fin.castAdd q j))).val=
   N+6*T h-1-j.val:=by
 have hc:=z124 h L j ⟨0,by rw [z123];decide⟩
 change (Y10 h N ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e)
  (components h L ⟨Fin.castAdd q j,⟨0,_⟩⟩)))).val=_
 rw [hc]
 change (Y10 h N (Sum.inr (Y13 h (j,0)))).val=_
 have hv:=z116 h N (Sum.inr (Y13 h (j,0)))
 change ((Y10 h N (Sum.inr (Y13 h (j,0)))).val:ℤ)=
  (N:ℤ)+6*T h-1-label h N (Y13 h (j,0)) at hv
 rw [z112] at hv
 have hj:=j.isLt
 dsimp [T] at hv hj ⊢
 omega
def seed_one {q N:ℕ} (h:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i)
  (e:Vert L≃ Fin N) (j:Fin (2*T h)):
  (Y23 h e (Y18 (padded h L) (z122 h hL) (Fin.castAdd q j))).val=j.val:=by
 have hc:=z124 h L j ⟨1,by rw [z123];decide⟩
 change (Y10 h N ((Equiv.sumComm _ _) ((Equiv.sumCongr (Y13 h) e)
  (components h L ⟨Fin.castAdd q j,⟨1,_⟩⟩)))).val=_
 rw [hc]
 change (Y10 h N (Sum.inr (Y13 h (j,1)))).val=_
 have hv:=z116 h N (Sum.inr (Y13 h (j,1)))
 change ((Y10 h N (Sum.inr (Y13 h (j,1)))).val:ℤ)=
  (N:ℤ)+6*T h-1-label h N (Y13 h (j,1)) at hv
 rw [z113] at hv
 omega
def canonicalState {q N:ℕ} (h r:ℕ) {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (hr:r≤2*T h) (h3:T h%3≠0) (hN:3*T h≤ N)
  (e:Vert L≃ Fin N) (hd:Injective (diff e))
  (hg:∀v,0≤ diff e v∨diff e v≤-((5*h+3:ℕ):ℤ)):
  Y38 (padded h L) (N+6*T h) r:=by
 have he:∀x:Fin N,oldDelta (Y2 e) x=diff e (e.symm x):=by
  intro x
  simp only [oldDelta,Y2,diff,Equiv.apply_symm_apply]
 have hi:Injective (oldDelta (Y2 e)):=by
  intro x y hxy
  apply e.symm.injective
  apply hd
  simpa only [he] using hxy
 have hgap:∀x,0≤ oldDelta (Y2 e) x∨
   oldDelta (Y2 e) x≤-((5*h+3:ℕ):ℤ):=by
  intro x
  simpa only [he] using hg (e.symm x)
 have hinj:=z100 h N h3 hN (Y2 e) hi hgap
 have hroom:2*r+2≤ N+6*T h:=by dsimp [T] at hr hN ⊢;omega
 refine {
  hL:=z122 h hL
  active:=by omega
  room:=hroom
  f:=Y23 h e
  inj:=?_
  ports:=?_
  bound:=?_
  maximum:=?_
 }
 ·intro v w hvw
  apply (Y5 h e).injective
  apply hinj
  rw [seed_diff,seed_diff] at hvw
  omega
 ·intro i
  let j:Fin (2*T h):=⟨i.val,by have hi:=i.isLt;omega⟩
  have hj:owner (show r≤2*T h+q by omega) i=Fin.castAdd q j:=Fin.ext rfl
  rw [hj]
  exact ⟨seed_zero h hL e j,seed_one h hL e j⟩
 ·intro v hv
  rw [seed_diff]
  have hb:=z118 h N r hN hr (Y2 e) (Y5 h e v)
   (by intro hp;exact hv ((z131 h r hr e v).1 hp))
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hb
 ·intro v w hw hv
  rw [seed_diff,seed_diff]
  exact z119 h N hN (Y2 e) (Y5 h e v) (Y5 h e w) hw hv
end C3.G.Balanced
namespace C3.G.Balanced
open C3.BalancedShell C3.B
def z132 {q N:ℕ} (h:ℕ) {L:Fin q→ℕ}
  (e:Vert L≃ Fin N) (hN:3*T h≤ N)
  (hgap:Y0 (5*h+3) (diff e)):
  Y1 (h+1) (diff (Y23 h e)):=by
 intro v
 rw [seed_diff]
 generalize hw:Y5 h e v=w
 cases w with
 | inl i=>
  have he:oldDelta (Y2 e) i=diff e (e.symm i):=by
   simp only [oldDelta,Y2,diff,Equiv.apply_symm_apply]
  change -oldDelta (Y2 e) i≤0∨((h+1:ℕ):ℤ)≤-oldDelta (Y2 e) i
  rw [he]
  have hx:=hgap (e.symm i)
  omega
 | inr w=>
  have hx:=z91 h N w
  change -C3.BalancedShell.delta h N w≤0∨
   ((h+1:ℕ):ℤ)≤-C3.BalancedShell.delta h N w
  dsimp [T] at hN
  rcases hx with hx|hx|hx <;> omega
end C3.G.Balanced
namespace C3.G
open C3.B
def Y32 (P Q:ℕ) {q:ℕ} (L:Fin q→ℕ) (N R:ℕ):Prop:=
 P+R≤ N∧Q+R≤ N∧
  ((∃st:Y37 L N R,Y1 P (diff st.f)∧Y0 Q (diff st.f))∨
   (∃st:Y38 L N R,Y1 P (diff st.f)∧Y0 Q (diff st.f)))
def Y32.grow {q N R r P Q:ℕ} {L:Fin q→ℕ}
  (hs:Y32 P Q L N R) (hr:r≤ R) (hrp:0< r):
  Y32 P Q (Y6 L r) (N+2*r) r:=by
 obtain ⟨hP,hQ,hst⟩:=hs
 refine ⟨by omega,by omega,?_⟩
 rcases hst with ⟨st,hp,hq⟩|⟨st,hp,hq⟩
 ·right
  exact ⟨(st.shrink hr).grow hrp,
   Y37.z73 (st.shrink hr) hrp (by omega) hp,
   Y37.z66 (st.shrink hr) hrp (by omega) hq⟩
 ·left
  exact ⟨(st.shrink hr).grow hrp,
   Y38.z73 (st.shrink hr) hrp (by omega) hp,
   Y38.z66 (st.shrink hr) hrp (by omega) hq⟩
def Y32.label {q N R P Q:ℕ} {L:Fin q→ℕ}
  (hs:Y32 P Q L N R):
  ∃f:Vert L≃ Fin N,Injective (diff f)∧
   Y1 P (diff f)∧Y0 Q (diff f):=by
 rcases hs.2.2 with ⟨st,hp,hq⟩|⟨st,hp,hq⟩
 ·exact ⟨st.f,st.inj,hp,hq⟩
 ·exact ⟨st.f,st.inj,hp,hq⟩
end C3.G
namespace C3.G
open C3.B
def z134 (m:ℕ):∀ {q N R P Q:ℕ} {L:Fin q→ℕ}
  (H:Fin q→ℕ),(∀i j,i.val≤ j.val→ H j≤ H i)→(∀i,H i≤ m)→
  Y32 P Q L N R→ Terminal H R→
  ∃K,∃f:Vert (fun i=>L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 P (diff f)∧Y0 Q (diff f):=by
 induction m with
 | zero=>
  intro q N R P Q L H hmono hM hs hR
  have hfun:(fun i=>L i+2*H i)=L:=by
   funext i
   have h:=hM i
   have h0:H i=0:=by omega
   simp only [h0,Nat.mul_zero,Nat.add_zero]
  rw [hfun]
  rcases hs.label with ⟨f,hf⟩
  exact ⟨N,f,hf⟩
 | succ m ih=>
  intro q N R P Q L H hmono hM hs hR
  let r:=activeLength H
  have hrr:r≤ R:=z59 H R hR
  by_cases hr0:r=0
  ·have hfun:(fun i=>L i+2*H i)=L:=by
    funext i
    have h0:H i=0:=(z60 H) i (by change r≤ i.val;omega)
    simp only [h0,Nat.mul_zero,Nat.add_zero]
   rw [hfun]
   rcases hs.label with ⟨f,hf⟩
   exact ⟨N,f,hf⟩
  ·have hrp:0< r:=by omega
   let H':Fin q→ℕ:=fun i=>H i-1
   have hmono':∀i j,i.val≤ j.val→ H' j≤ H' i:=by
    intro i j hij
    exact Nat.sub_le_sub_right (hmono i j hij) 1
   have hM':∀i,H' i≤ m:=by
    intro i
    have h:=hM i
    dsimp [H']
    omega
   have ht:Terminal H' r:=by
    intro i hi
    have h0:H i=0:=(z60 H) i hi
    simp only [H',h0,Nat.zero_sub]
   have result:=ih H' hmono' hM' (hs.grow hrr hrp) ht
   have hfun:(fun i=>Y6 L r i+2*H' i)=(fun i=>L i+2*H i):=by
    funext i
    by_cases hi:i.val< r
    ·have hp:0< H i:=z61 H hmono i hi
     dsimp [Y6,H']
     rw [if_pos hi]
     omega
    ·have h0:H i=0:=(z60 H) i (by omega)
     dsimp [Y6,H']
     rw [if_neg hi]
     omega
   rw [hfun] at result
   exact result
end C3.G
namespace C3.G.Balanced
open C3.B C3.BalancedShell
def z135 {q N P:ℕ} (h:ℕ) {L:Fin q→ℕ}
  (hPN:P≤ N) (e:Vert L≃ Fin N) (hp:Y1 P (diff e)):
  Y0 P (diff (Y23 h e)):=by
 intro v
 rw [seed_diff]
 generalize hw:Y5 h e v=w
 cases w with
 | inl x=>
  have he:oldDelta (Y2 e) x=diff e (e.symm x):=by
   simp only [oldDelta,Y2,diff,Equiv.apply_symm_apply]
  change 0≤-oldDelta (Y2 e) x∨-oldDelta (Y2 e) x≤-(P:ℤ)
  rw [he]
  have hx:=hp (e.symm x)
  omega
 | inr w=>
  have hx:=z91 h N w
  change 0≤-C3.BalancedShell.delta h N w∨-C3.BalancedShell.delta h N w≤-(P:ℤ)
  rcases hx with hx|hx|hx <;> omega
def z136 {q N P Q:ℕ} (h r:ℕ) {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (hr:r≤2*T h) (h3:T h%3≠0) (hN:3*T h≤ N)
  (hQ:5*h+3≤ Q) (hPN:P≤ N) (e:Vert L≃ Fin N)
  (hd:Injective (diff e)) (hp:Y1 P (diff e))
  (hq:Y0 Q (diff e))
  (H:Fin (2*T h+q)→ℕ) (hmono:∀i j,i.val≤ j.val→ H j≤ H i)
  (hterm:Terminal H r):
  ∃K,∃f:Vert (fun i=>padded h L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 (h+1) (diff f)∧Y0 P (diff f):=by
 have hgap:Y0 (5*h+3) (diff e):=by
  intro v
  have hx:=hq v
  omega
 let st:=canonicalState h r hL hr h3 hN e hd hgap
 have hs:Y32 (h+1) P (padded h L) (N+6*T h) r:=by
  refine ⟨by dsimp [T] at hr hN ⊢;omega,by dsimp [T] at hr ⊢;omega,
   Or.inr ⟨st,?_,?_⟩⟩
  ·change Y1 (h+1) (diff (Y23 h e))
   exact z132 h e hN hgap
  ·change Y0 P (diff (Y23 h e))
   exact z135 h hPN e hp
 let m:=∑i:Fin (2*T h+q),H i
 have hM:∀i,H i≤ m:=by
  intro i
  exact Finset.single_le_sum (fun j hj=>Nat.zero_le (H j)) (Finset.mem_univ i)
 exact z134 m H hmono hM hs hterm
def z137 {q N P Q:ℕ} (h r:ℕ) {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (hr:r≤2*T h) (h3:T h%3≠0) (hN:3*T h≤ N)
  (hQ:5*h+3≤ Q) (hPN:P≤ N) (e:Vert L≃ Fin N)
  (hd:Injective (diff e)) (hp:Y1 P (diff e))
  (hq:Y0 Q (diff e))
  (H:Fin (2*T h+q)→ℕ) (hmono:∀i j,i.val≤ j.val→ H j≤ H i)
  (hterm:Terminal H r):
  ∃K,∃f:Vert (fun i=>padded h L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 P (diff f)∧Y0 (h+1) (diff f):=by
 obtain ⟨K,f,hi,hp',hq'⟩:=z136 h r hL hr h3 hN hQ hPN e hd hp hq H hmono hterm
 exact ⟨K,reflectedLabel f,z76 f hi,
  z78 f hq',z77 f hp'⟩
end C3.G.Balanced
namespace C3.G
def Y28 {q p:ℕ} (L:Fin q→ℕ) (M:Fin p→ℕ)
  (a:Fin q≃ Fin p) (ha:∀i,L i=M (a i)):Vert L≃ Vert M:=
 (Equiv.sigmaCongrRight (fun i=>finCongr (ha i))).trans
  (Equiv.sigmaCongrLeft (β:=fun j=>Fin (M j)) a)
def rot_cast {m n:ℕ} (h:m=n) (j:Fin m):
  (rot j).cast h=rot (j.cast h):=by
 subst n
 rfl
def z138 {q p:ℕ} (L:Fin q→ℕ) (M:Fin p→ℕ)
  (a:Fin q≃ Fin p) (ha:∀i,L i=M (a i)) (v:Vert L):
  Y28 L M a ha (step v)=step (Y28 L M a ha v):=by
 rcases v with ⟨i,j⟩
 change (⟨a i,(rot j).cast (ha i)⟩:Vert M)=⟨a i,rot (j.cast (ha i))⟩
 rw [rot_cast]
def z139 {q p:ℕ} (L:Fin q→ℕ) (M:Fin p→ℕ)
  (a:Fin q≃ Fin p) (ha:∀i,L i=M (a i)) (v:Vert M):
  (Y28 L M a ha).symm (step v)=step ((Y28 L M a ha).symm v):=by
 apply (Y28 L M a ha).injective
 rw [Equiv.apply_symm_apply,z138,Equiv.apply_symm_apply]
abbrev Y22 (ks:List ℕ):Fin ks.length→ℕ:=fun i=>ks[i]
def Y29 {q:ℕ} (L:Fin q→ℕ):
  Vert (Y22 (List.ofFn L))≃ Vert L:=
 Y28 _ L (finCongr (List.length_ofFn (f:=L))) (by
  intro i
  simpa only [Y22,Fin.getElem_fin,finCongr_apply,List.get_eq_getElem] using (List.get_ofFn L i))
def z140 {q:ℕ} (L:Fin q→ℕ)
  (v:Vert (Y22 (List.ofFn L))):
  Y29 L (step v)=step (Y29 L v):=
 z138 _ _ _ _ v
end C3.G
namespace C3.G
open C3.B C3.BalancedShell
def z141 {q:ℕ} (h:ℕ) (L:Fin q→ℕ):
  Balanced.padded h L=Fin.append (fun _:Fin (2*T h)=>3) L:=by
 funext i
 refine Fin.addCases ?_ ?_ i
 ·intro j
  rw [Balanced.z123,Fin.append_left]
 ·intro j
  simp only [Balanced.padded,finSumFinEquiv_symm_apply_natAdd,
   Balanced.Y7,Sum.elim_inr,Fin.append_right]
def z142 {q:ℕ} (h:ℕ) (L:Fin q→ℕ) (H:Fin (2*T h)→ℕ):
  (fun i=>Balanced.padded h L i+2*Fin.append H (fun _:Fin q=>0) i)=
   Fin.append (fun j=>3+2*H j) L:=by
 funext i
 rw [z141]
 refine Fin.addCases ?_ ?_ i
 ·intro j
  simp only [Fin.append_left]
 ·intro j
  simp only [Fin.append_right,Nat.mul_zero,Nat.add_zero]
def z143 {p q:ℕ} (H:Fin p→ℕ)
  (hH:∀i j,i.val≤ j.val→ H j≤ H i):
  ∀i j,i.val≤ j.val→ Fin.append H (fun _:Fin q=>0) j≤
   Fin.append H (fun _:Fin q=>0) i:=by
 intro i j
 refine Fin.addCases ?_ ?_ i
 ·intro a hja
  refine Fin.addCases ?_ ?_ j hja
  ·intro b hab
   simpa only [Fin.append_left] using hH a b hab
  ·intro b hab
   simp only [Fin.append_left,Fin.append_right]
   exact Nat.zero_le _
 ·intro a hja
  refine Fin.addCases ?_ ?_ j hja
  ·intro b hab
   have ha:=a.isLt
   have hb:=b.isLt
   simp only [Fin.val_natAdd,Fin.val_castAdd] at hab
   omega
  ·intro b hab
   simp only [Fin.append_right,le_refl]
def z144 {p q:ℕ} (H:Fin p→ℕ):
  Terminal (Fin.append H (fun _:Fin q=>0)) p:=by
 intro i
 refine Fin.addCases ?_ ?_ i
 ·intro j hj
  have hb:=j.isLt
  simp only [Fin.val_castAdd] at hj
  omega
 ·intro j hj
  simp only [Fin.append_right]
end C3.G
namespace C3.G
open C3.B
def Y36 (ks:List ℕ) (P Q:ℕ):Prop:=
 ∃N,∃e:Vert (Y22 ks)≃ Fin N,
  Injective (diff e)∧Y1 P (diff e)∧Y0 Q (diff e)
def Y36.z145 {ks:List ℕ} {P Q Q':ℕ}
  (hs:Y36 ks P Q) (hQ:Q'≤ Q):Y36 ks P Q':=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 refine ⟨N,e,hi,hp,?_⟩
 intro v
 have hv:=hq v
 omega
def Y36.reflect {ks:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q):Y36 ks Q P:=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 exact ⟨N,reflectedLabel e,z76 e hi,
  z78 e hq,z77 e hp⟩
def Y36.ofFn {q N P Q:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hp:Y1 P (diff e))
  (hq:Y0 Q (diff e)):Y36 (List.ofFn L) P Q:=by
 let f:=(Y29 L).trans e
 have hf:∀v,diff f v=diff e (Y29 L v):=by
  intro v
  simp only [diff,f,Equiv.trans_apply,z140]
 refine ⟨N,f,?_,?_,?_⟩
 ·intro v w he
  apply (Y29 L).injective
  apply hi
  simpa only [hf] using he
 ·intro v
  simpa only [hf] using hp (Y29 L v)
 ·intro v
  simpa only [hf] using hq (Y29 L v)
def Y36.card {ks:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q):
  ∃N,∃e:Vert (Y22 ks)≃ Fin N,
   Injective (diff e)∧Y1 P (diff e)∧Y0 Q (diff e)∧N=ks.sum:=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 refine ⟨N,e,hi,hp,hq,?_⟩
 have hc:=Fintype.card_congr e
 simp only [Fintype.card_sigma,Fintype.card_fin] at hc
 rw [←hc]
 change (∑i:Fin ks.length,ks[i])=ks.sum
 have he:List.ofFn (fun i:Fin ks.length=>ks[i])=ks:=List.ofFn_getElem
 simpa only [he] using (List.sum_ofFn (f:=fun i:Fin ks.length=>ks[i])).symm
end C3.G
namespace C3.G
structure Y33 (cost count gain:ℕ):Prop where
 count_pos:0< count
 gain_count:gain≤ count
 charged:count+gain≤ cost
 act:∀(ks Hs:List ℕ)(P:ℕ),
  (∀k∈ks,2≤ k)→ Y36 ks P cost→2*P≤ ks.sum→2*cost≤ ks.sum→
  Hs.length=count→ Hs.Pairwise (·≥·)→
  Y36 (Hs.map (fun n=>3+2*n)++ks) P gain
inductive Y34 (B:ℕ):ℕ→ℕ→ Prop
 | nil (G:ℕ) (hB:B≤ G):Y34 B G 0
 | step {G cost count gain R:ℕ} (rule:Y33 cost count gain)
  (hc:cost≤ G) (tail:Y34 B gain R):Y34 B G (count+R)
def Y34.charged {B G R:ℕ} (st:Y34 B G R):R+B≤ G:=by
 induction st with
 | nil G hB=>omega
 | step rule hc tail ih=>have hh:=rule.charged;omega
def z147 (ks:List ℕ) (hks:∀k∈ks,2≤ k):2*ks.length≤ ks.sum:=by
 induction ks with
 | nil=>simp
 | cons k ks ih=>
  have hk:=hks k (by simp)
  have ht:∀j∈ks,2≤ j:=by intro j hj;exact hks j (by simp [hj])
  have hh:=ih ht
  simp only [List.length_cons,List.sum_cons]
  omega
def z148 (Hs ks:List ℕ) (hks:∀k∈ks,2≤ k):
  ∀k∈Hs.map (fun n=>3+2*n)++ks,2≤ k:=by
 intro k hk
 rcases List.mem_append.mp hk with hk|hk
 ·obtain ⟨n,hn,rfl⟩:=List.mem_map.mp hk
  omega
 ·exact hks k hk
def Y34.sound {B G R:ℕ} (st:Y34 B G R):
  ∀(ks Hs:List ℕ)(P:ℕ),(∀k∈ks,2≤ k)→ Y36 ks P G→
   2*P≤ ks.sum→2*G≤ ks.sum→ Hs.length=R→ Hs.Pairwise (·≥·)→
   ∃g,B≤ g∧Y36 (Hs.map (fun n=>3+2*n)++ks) P g∧
    2*P≤(Hs.map (fun n=>3+2*n)++ks).sum∧
    2*g≤(Hs.map (fun n=>3+2*n)++ks).sum:=by
 induction st with
 | nil G hB=>
  intro ks Hs P hks hs hP hG hlen hsort
  have he:Hs=[]:=by cases Hs with
   | nil=>rfl
   | cons a as=>simp at hlen
  subst Hs
  exact ⟨G,hB,by simpa using hs,by simpa using hP,by simpa using hG⟩
 | @step G cost count gain R rule hc tail ih=>
  intro ks Hs P hks hs hP hG hlen hsort
  let front:=Hs.take R
  let back:=Hs.drop R
  have hback:back.length=count:=by simp only [back,List.length_drop];omega
  have hfront:front.length=R:=by simp only [front,List.length_take];omega
  have hbs:back.Pairwise (·≥·):=hsort.drop
  have hfs:front.Pairwise (·≥·):=hsort.take
  have hout:=rule.act ks back P hks (hs.z145 hc) hP (by omega) hback hbs
  let ks':=back.map (fun n=>3+2*n)++ks
  have hk':∀k∈ks',2≤ k:=z148 back ks hks
  have hOld:ks.sum≤ ks'.sum:=by dsimp [ks'];rw [List.sum_append];omega
  have hQ':2*gain≤ ks'.sum:=by
   have hb:=z147 ks' hk'
   have hl:ks'.length=count+ks.length:=by simp only [ks',List.length_append,List.length_map,hback]
   have hg:=rule.gain_count
   omega
  obtain ⟨g,hgB,hout',hP',hG'⟩:=ih ks' front P hk' hout (by omega) hQ' hfront hfs
  have he:front.map (fun n=>3+2*n)++ks'=Hs.map (fun n=>3+2*n)++ks:=by
   dsimp [ks',front,back]
   rw [←List.append_assoc,←List.map_append,List.take_append_drop]
  exact ⟨g,hgB,by simpa only [he] using hout',
   by simpa only [he] using hP',by simpa only [he] using hG'⟩
end C3.G
namespace C3.G
open C3.B C3.BalancedShell
def z149 (h:ℕ) (h3:T h%3≠0):Y33 (5*h+3) (4*h+2) (h+1) where
 count_pos:=by omega
 gain_count:=by omega
 charged:=by omega
 act:=by
  intro ks Hs P hks hs hP hQ hlen hsort
  obtain ⟨N,e,hi,hp,hq,hcard⟩:=hs.card
  have hL:∀i,2≤ Y22 ks i:=by
   intro i
   exact hks _ (List.getElem_mem i.isLt)
  have hN:3*T h≤ N:=by dsimp [T];omega
  have hlen':Hs.length=2*T h:=by dsimp [T];omega
  let H:Fin (2*T h)→ℕ:=fun i=>Hs[i.val]'(by omega)
  have he:List.ofFn H=Hs:=by
   apply List.ext_getElem
   ·simpa only [List.length_ofFn] using hlen'.symm
   ·intro i h1 h2
    simp only [List.getElem_ofFn,H]
  have hH:∀i j,i.val≤ j.val→ H j≤ H i:=by
   intro i j hij
   by_cases heq:i.val=j.val
   ·have heq':i=j:=Fin.ext heq
    subst j
    exact le_refl _
   ·have hij':i.val< j.val:=by omega
    have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
    simpa only [H,List.get_eq_getElem] using hh
  have res:=Balanced.z137 h (2*T h) hL (le_refl _) h3 hN
   (le_refl _) (by omega) e hi hp hq
   (Fin.append H (fun _:Fin ks.length=>0))
   (z143 H hH) (z144 H)
  rw [z142] at res
  obtain ⟨K,f,hf,hp',hq'⟩:=res
  have out:=Y36.ofFn f hf hp' hq'
  rw [List.ofFn_fin_append] at out
  have ho:List.ofFn (Y22 ks)=ks:=List.ofFn_getElem
  rw [ho] at out
  have hmap:=List.ofFn_comp' H (fun n=>3+2*n)
  rw [he] at hmap
  rw [hmap] at out
  exact out
end C3.G
namespace C3.O
open C3.B
structure Data (T cost gain:ℕ) where
 pos:0< T
 gain_pos:0< gain
 gain_le:gain≤ T
 charged:T+gain≤ cost
 p:Fin T≃ Fin T
 sums:Injective (fun i:Fin T=>i.val+(p i).val)
 diags:Injective (fun i:Fin T=>((p i).val:ℤ)-i.val)
 first:∀i:Fin T,i.val≠0→((p i).val:ℤ)-i.val<((p ⟨0,pos⟩).val:ℤ)
 lower:∀i:Fin T,(gain:ℤ)≤(2*T:ℤ)-1-i.val-(p i).val
 upper:∀i:Fin T,(2*T:ℤ)-1-i.val-(p i).val<(cost:ℤ)
abbrev Outer (T:ℕ):=Fin T×Fin 3
abbrev Y11 (T N:ℕ):=Outer T⊕Fin N
def label {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ):Y11 T N→ℕ
 | .inl (i,j)=>if j.val=0 then i.val else if j.val=1 then N+3*T-1-i.val else 2*T-1-(d.p i).val
 | .inr x=>x.val+2*T
def delta {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ) (old:Fin N→ℤ):Y11 T N→ℤ
 | .inl (i,j)=>if j.val=0 then (N:ℤ)+3*T-1-2*i.val else
  if j.val=1 then -((N:ℤ)+T+(d.p i).val-i.val) else -((2*T:ℤ)-1-i.val-(d.p i).val)
 | .inr x=>old x
def z8 {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ) (v:Y11 T N):
  label d N v< N+3*T:=by
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have ht:=d.pos
  dsimp [label]
  split_ifs <;> omega
 | inr x=>have hx:=x.isLt;dsimp [label];omega
def z9 {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ):
  Injective (label d N):=by
 intro v w he
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hq:=(d.p k).isLt
   have hj:=j.isLt
   have hl:=l.isLt
   have ht:=d.pos
   dsimp [label] at he
   apply congrArg Sum.inl
   apply Prod.ext
   ·change i=k
    apply Fin.ext
    fin_cases j <;> fin_cases l <;> norm_num [label] at he <;> try omega
    have hh:d.p i=d.p k:=Fin.ext (by omega)
    exact congrArg Fin.val (d.p.injective hh)
   ·change j=l
    fin_cases j <;> fin_cases l <;> norm_num [label] at he ⊢ <;> omega
  | inr x=>have hx:=x.isLt;dsimp [label] at he;split_ifs at he <;> omega
 | inr x=>
  have hx:=x.isLt
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hp:=(d.p k).isLt
   dsimp [label] at he
   split_ifs at he <;> omega
  | inr y=>exact congrArg Sum.inr (Fin.ext (by dsimp [label] at he;omega))
def labelEquiv {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ):Y11 T N≃ Fin (N+3*T):=by
 let f:Y11 T N→ Fin (N+3*T):=fun v=>⟨label d N v,z8 d N v⟩
 have hi:Injective f:=fun v w h=>z9 d N (congrArg Fin.val h)
 exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
  ⟨hi,by simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin];omega⟩)
def z150 {T cost gain:ℕ} (d:Data T cost gain) (N:ℕ) (v:Y11 T N):
 (labelEquiv d N v).val=label d N v:=rfl
def Y25 {T N:ℕ} (old:Fin N→ Fin N):Y11 T N→ Y11 T N
 | .inl (i,j)=>.inl (i,C3.G.rot j)
 | .inr x=>.inr (old x)
def z151 {T cost gain N:ℕ} (d:Data T cost gain) (old:Fin N→ Fin N)
  (v:Y11 T N):
  ((label d N (Y25 old v):ℕ):ℤ)-label d N v=
   delta d N (fun x=>((old x).val:ℤ)-x.val) v:=by
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have ht:=d.pos
  fin_cases j <;> simp [label,Y25,C3.G.rot,delta] <;> omega
 | inr x=>simp only [label,Y25,delta,Nat.cast_add];omega
def z90 {T cost gain N:ℕ} (d:Data T cost gain) (hN:cost≤ N)
  (old:Fin N→ℤ) (hi:Injective old)
  (hb:∀x,-(N:ℤ)< old x∧old x<(N:ℤ)) (hg:Y0 cost old):
  Injective (delta d N old):=by
 intro v w he
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi':=i.isLt
  have hp:=(d.p i).isLt
  have low:=d.lower i
  have up:=d.upper i
  have ht:=d.pos
  have hgp:=d.gain_pos
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hq:=(d.p k).isLt
   have low':=d.lower k
   have up':=d.upper k
   have hj:=j.isLt
   have hl:=l.isLt
   dsimp [delta] at he
   apply congrArg Sum.inl
   apply Prod.ext
   ·change i=k
    have heq:i=k:=by
     split_ifs at he
     ·exact Fin.ext (by omega)
     ·omega
     ·omega
     ·omega
     ·apply d.diags
      change ((d.p i).val:ℤ)-i.val=((d.p k).val:ℤ)-k.val
      omega
     ·omega
     ·omega
     ·omega
     ·apply d.sums
      change i.val+(d.p i).val=k.val+(d.p k).val
      omega
    exact heq
   ·change j=l
    apply Fin.ext
    change j.val=l.val
    split_ifs at he <;> omega
  | inr x=>
   have hb':=hb x
   have hg':=hg x
   dsimp [delta] at he
   split_ifs at he <;> omega
 | inr x=>
  have hb':=hb x
  have hg':=hg x
  cases w with
  | inl w=>
   obtain ⟨k,l⟩:=w
   have hk:=k.isLt
   have hp:=(d.p k).isLt
   have low:=d.lower k
   have up:=d.upper k
   have ht:=d.pos
   have hgp:=d.gain_pos
   dsimp [delta] at he
   split_ifs at he <;> omega
  | inr y=>exact congrArg Sum.inr (hi he)
def z152 {T cost gain N P:ℕ} (d:Data T cost gain) (hPN:P≤ N)
  (old:Fin N→ℤ) (hp:Y1 P old):Y1 P (delta d N old):=by
 intro v
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have lo:=d.lower i
  have ht:=d.pos
  have hg:=d.gain_pos
  dsimp [delta]
  split_ifs <;> omega
 | inr x=>exact hp x
def z153 {T cost gain N:ℕ} (d:Data T cost gain) (hGN:gain≤ N)
  (old:Fin N→ℤ) (hq:Y0 cost old):Y0 gain (delta d N old):=by
 intro v
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have lo:=d.lower i
  have ht:=d.pos
  have hg:=d.gain_pos
  dsimp [delta]
  split_ifs <;> omega
 | inr x=>have hx:=hq x;have hh:=d.charged;change 0≤ old x∨old x≤-(gain:ℤ);omega
end C3.O
namespace C3.O
open C3.B
def port {T N:ℕ}:Y11 T N→ Prop
 | .inl v=>v.2.val=0
 | .inr _=>False
def z154 {T cost gain N:ℕ} (d:Data T cost gain)
  (old:Fin N→ℤ) (hb:∀x,-(N:ℤ)< old x∧old x<(N:ℤ))
  (v:Y11 T N) (hv:¬port v):
  -((N:ℤ)+2*T)< -delta d N old v∧-delta d N old v<(N:ℤ)+2*T:=by
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have hj:=j.isLt
  have ht:=d.pos
  have lo:=d.lower i
  have hgp:=d.gain_pos
  change ¬j.val=0 at hv
  dsimp [delta]
  split_ifs <;> omega
 | inr x=>have hx:=hb x;have ht:=d.pos;change -((N:ℤ)+2*T)< -old x∧-old x<(N:ℤ)+2*T;omega
def z155 {T cost gain N:ℕ} (d:Data T cost gain)
  (v:Y11 T N):
  label d N v=N+3*T-1↔v=Sum.inl (⟨0,d.pos⟩,(1:Fin 3)):=by
 constructor
 ·intro hv
  apply z9 d N
  simpa [label] using hv
 ·intro hv
  subst v
  simp [label]
def z156 {T cost gain N:ℕ} (d:Data T cost gain) (hN:cost≤ N)
  (old:Fin N→ℤ) (hb:∀x,-(N:ℤ)< old x∧old x<(N:ℤ))
  (v w:Y11 T N) (hw:label d N w=N+3*T-1)
  (hv:label d N v≠N+3*T-1):
  delta d N old w< delta d N old v:=by
 have hw':w=Sum.inl (⟨0,d.pos⟩,(1:Fin 3)):=(z155 d w).mp hw
 subst w
 change -((N:ℤ)+T+(d.p ⟨0,d.pos⟩).val-0)< delta d N old v
 have ht:=d.pos
 have hcost:=d.charged
 cases v with
 | inl v=>
  obtain ⟨i,j⟩:=v
  have hi:=i.isLt
  have hp:=(d.p i).isLt
  have hj:=j.isLt
  have lo:=d.lower i
  have up:=d.upper i
  have hgp:=d.gain_pos
  by_cases hj1:j.val=1
  ·have hi0:i.val≠0:=by
    intro hi0
    apply hv
    simp only [label]
    rw [if_neg (by omega),if_pos hj1]
    omega
   have hf:=d.first i hi0
   dsimp [delta]
   rw [if_neg (by omega),if_pos hj1]
   omega
  ·dsimp [delta]
   split_ifs <;> omega
 | inr x=>have hh:=hb x;change -((N:ℤ)+T+(d.p ⟨0,d.pos⟩).val-0)< old x;omega
end C3.O
namespace C3.G.O
open C3.B
def Y7 {q:ℕ} (T:ℕ) (L:Fin q→ℕ):Fin T⊕Fin q→ℕ:=Sum.elim (fun _=>3) L
def padded {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (i:Fin (T+q)):ℕ:=Y7 T L (finSumFinEquiv.symm i)
def leftEquiv {q:ℕ} (T:ℕ) (L:Fin q→ℕ):
  Vert (padded T L)≃Σi:Fin T⊕Fin q,Fin (Y7 T L i):=
 Equiv.sigmaCongrLeft (β:=fun i=>Fin (Y7 T L i)) finSumFinEquiv.symm
def Y17 {q:ℕ} (T:ℕ) (L:Fin q→ℕ):
  (Σi:Fin T⊕Fin q,Fin (Y7 T L i))≃ C3.O.Outer T⊕Vert L:=
 (Equiv.sumSigmaDistrib (fun i=>Fin (Y7 T L i))).trans
  (Equiv.sumCongr (Equiv.sigmaEquivProd (Fin T) (Fin 3)) (Equiv.refl (Vert L)))
def components {q:ℕ} (T:ℕ) (L:Fin q→ℕ):
 Vert (padded T L)≃ C3.O.Outer T⊕Vert L:=(leftEquiv T L).trans (Y17 T L)
def sumStep {q T:ℕ} {L:Fin q→ℕ} (v:Σi:Fin T⊕Fin q,Fin (Y7 T L i)):
 Σi:Fin T⊕Fin q,Fin (Y7 T L i):=⟨v.1,rot v.2⟩
def Y30 {q T:ℕ} {L:Fin q→ℕ}:
  C3.O.Outer T⊕Vert L→ C3.O.Outer T⊕Vert L
 | .inl (i,j)=>.inl (i,rot j)
 | .inr v=>.inr (step v)
def z121 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (v:Vert (padded T L)):
  components T L (step v)=Y30 (components T L v):=by
 have right:∀w:Σi:Fin T⊕Fin q,Fin (Y7 T L i),
   Y17 T L (sumStep w)=Y30 (Y17 T L w):=by
  rintro ⟨i,j⟩
  cases i <;> rfl
 exact right (leftEquiv T L v)
def z122 {q:ℕ} (T:ℕ) {L:Fin q→ℕ} (hL:∀i,2≤ L i):∀i,2≤ padded T L i:=by
 intro i
 dsimp [padded]
 cases finSumFinEquiv.symm i with
 | inl j=>change 2≤3;decide
 | inr j=>exact hL j
def z123 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (j:Fin T):padded T L (Fin.castAdd q j)=3:=by
 simp only [padded,finSumFinEquiv_symm_apply_castAdd,Y7,Sum.elim_inl]
def z124 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (j:Fin T)
  (p:Fin (padded T L (Fin.castAdd q j))):
  components T L ⟨Fin.castAdd q j,p⟩=
   Sum.inl (j,⟨p.val,by simpa only [z123] using p.isLt⟩):=by
 rcases p with ⟨p,hp⟩
 change Y17 T L ⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩=_
 have hi:finSumFinEquiv.symm (Fin.castAdd q j)=Sum.inl j:=finSumFinEquiv_symm_apply_castAdd j
 have hs:(⟨finSumFinEquiv.symm (Fin.castAdd q j),⟨p,hp⟩⟩:
   Σi:Fin T⊕Fin q,Fin (Y7 T L i))=
   ⟨Sum.inl j,⟨p,by simpa only [z123,Y7,Sum.elim_inl] using hp⟩⟩:=by
  apply Sigma.ext hi
  exact (Fin.heq_ext_iff (congrArg (Y7 T L) hi)).2 rfl
 rw [hs]
 rfl
def Y5 {q N:ℕ} (T:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N):
  Vert (padded T L)≃ C3.O.Y11 T N:=
 (components T L).trans (Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e)
def Y2 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N) (x:Fin N):Fin N:=e (step (e.symm x))
def z125 {q N:ℕ} (T:ℕ) {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  Y5 T e (step v)=C3.O.Y25 (Y2 e) (Y5 T e v):=by
 change (Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e) (components T L (step v))=
  C3.O.Y25 (Y2 e)
   ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e) (components T L v))
 rw [z121]
 generalize components T L v=w
 cases w with
 | inl v=>rfl
 | inr v=>change Sum.inr (e (step v))=Sum.inr (e (step (e.symm (e v))));rw [Equiv.symm_apply_apply]
def baseLabel {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N):Vert (padded T L)≃ Fin (N+3*T):=
 (Y5 T e).trans (C3.O.labelEquiv d N)
def Y23 {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
 {L:Fin q→ℕ} (e:Vert L≃ Fin N):Vert (padded T L)≃ Fin (N+3*T):=reflectedLabel (baseLabel d e)
def base_diff {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  diff (baseLabel d e) v=C3.O.delta d N (fun x=>diff e (e.symm x)) (Y5 T e v):=by
 change ((C3.O.labelEquiv d N (Y5 T e (step v))).val:ℤ)-
  (C3.O.labelEquiv d N (Y5 T e v)).val=_
 rw [z125]
 simp only [C3.O.z150]
 have hh:=C3.O.z151 d (Y2 e) (Y5 T e v)
 simpa only [Y2,diff,Equiv.apply_symm_apply] using hh
def seed_diff {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  diff (Y23 d e) v=-C3.O.delta d N (fun x=>diff e (e.symm x)) (Y5 T e v):=by
 rw [Y23,z75,base_diff]
def z157 {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  (Y23 d e v).val=(N+3*T)-1-C3.O.label d N (Y5 T e v):=by
 change ((baseLabel d e v).rev).val=_
 rw [Fin.val_rev]
 change N+3*T-(C3.O.label d N (Y5 T e v)+1)=
  N+3*T-1-C3.O.label d N (Y5 T e v)
 omega
def Y19 {q T:ℕ} {L:Fin q→ℕ}:C3.O.Outer T⊕Vert L→ Fin (T+q)
 | .inl v=>Fin.castAdd q v.1
 | .inr v=>Fin.natAdd T v.1
def Y16 {q T:ℕ} {L:Fin q→ℕ}:C3.O.Outer T⊕Vert L→ℕ
 | .inl v=>v.2.val
 | .inr v=>v.2.val
def z128 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (v:Vert (padded T L)):
  Y19 (components T L v)=v.1:=by
 have hh:∀w:Σi:Fin T⊕Fin q,Fin (Y7 T L i),
   Y19 (Y17 T L w)=finSumFinEquiv w.1:=by rintro ⟨i,j⟩;cases i <;> rfl
 change Y19 (Y17 T L (leftEquiv T L v))=v.1
 rw [hh]
 exact finSumFinEquiv.apply_symm_apply v.1
def z129 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (v:Vert (padded T L)):
  Y16 (components T L v)=v.2.val:=by
 have hh:∀w:Σi:Fin T⊕Fin q,Fin (Y7 T L i),
   Y16 (Y17 T L w)=w.2.val:=by rintro ⟨i,j⟩;cases i <;> rfl
 change Y16 (Y17 T L (leftEquiv T L v))=v.2.val
 rw [hh]
 rfl
def z131 {q N T:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (padded T L)):
  C3.O.port (Y5 T e v)↔isPort T v:=by
 have hi:=congrArg Fin.val (z128 T L v)
 have hp:=z129 T L v
 change C3.O.port ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e) (components T L v))↔_
 cases he:components T L v with
 | inl w=>
  simp only [he,Y19,Fin.val_castAdd] at hi
  simp only [he,Y16] at hp
  change w.2.val=0↔v.1.val< T∧v.2.val=0
  have hw:=w.1.isLt
  omega
 | inr w=>
  simp only [he,Y19,Fin.val_natAdd] at hi
  change False↔v.1.val< T∧v.2.val=0
  change T+w.1.val=v.1.val at hi
  constructor
  ·intro hh;exact hh.elim
  ·rintro ⟨hh,_⟩
   have hle:T≤ v.1.val:=calc T≤ T+w.1.val:=Nat.le_add_right _ _
    _=v.1.val:=hi
   exact (Nat.not_lt_of_ge hle) hh
def z158 {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  (hN:cost≤ N) {L:Fin q→ℕ} (e:Vert L≃ Fin N) (hi:Injective (diff e))
  (hq:Y0 cost (diff e)):Injective (diff (Y23 d e)):=by
 apply z76
 intro v w he
 apply (Y5 T e).injective
 have hb:∀x:Fin N,-(N:ℤ)< diff e (e.symm x)∧diff e (e.symm x)<(N:ℤ):=by
  intro x
  have h1:=(e (e.symm x)).isLt
  have h2:=(e (step (e.symm x))).isLt
  dsimp [diff]
  omega
 apply C3.O.z90 d hN (fun x=>diff e (e.symm x))
  (fun x y h=>e.symm.injective (hi h)) hb (fun x=>hq (e.symm x))
 simpa only [base_diff] using he
def canonicalState {q N T cost gain:ℕ} (d:C3.O.Data T cost gain)
  (hN:cost≤ N) {L:Fin q→ℕ} (hL:∀i,2≤ L i) (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hq:Y0 cost (diff e)):
  Y38 (padded T L) (N+3*T) T where
 hL:=z122 T hL
 active:=by omega
 room:=by have ht:=d.pos;have hh:=d.charged;have hg:=d.gain_pos;omega
 f:=Y23 d e
 inj:=z158 d hN e hi hq
 ports:=by
  intro i
  constructor
  ·rw [z157]
   have hc:=z124 T L i ⟨0,by rw [z123];decide⟩
   change (N+3*T)-1-C3.O.label d N
    ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e)
     (components T L ⟨Fin.castAdd q i,⟨0,_⟩⟩))=_
   rw [hc]
   simp [C3.O.label]
  ·rw [z157]
   have hc:=z124 T L i ⟨1,by rw [z123];decide⟩
   change (N+3*T)-1-C3.O.label d N
    ((Equiv.sumCongr (Equiv.refl (C3.O.Outer T)) e)
     (components T L ⟨Fin.castAdd q i,⟨1,_⟩⟩))=_
   rw [hc]
   simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.refl_apply,C3.O.label,Fin.val_one,one_ne_zero,if_false,if_true]
   have ht:=d.pos
   have hh:=i.isLt
   omega
 bound:=by
  intro v hv
  have hb:∀x:Fin N,-(N:ℤ)< diff e (e.symm x)∧diff e (e.symm x)<(N:ℤ):=by
   intro x
   have h1:=(e (e.symm x)).isLt
   have h2:=(e (step (e.symm x))).isLt
   dsimp [diff]
   omega
  rw [seed_diff]
  have hh:=C3.O.z154 d _ hb (Y5 T e v) (fun hh=>hv ((z131 e v).mp hh))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega
 maximum:=by
  intro v w hw hv
  have hb:∀x:Fin N,-(N:ℤ)< diff e (e.symm x)∧diff e (e.symm x)<(N:ℤ):=by
   intro x
   have h1:=(e (e.symm x)).isLt
   have h2:=(e (step (e.symm x))).isLt
   dsimp [diff]
   omega
  have hwval:=z157 d e w
  have hvval:=z157 d e v
  have hwb:=C3.O.z8 d N (Y5 T e w)
  have hvb:=C3.O.z8 d N (Y5 T e v)
  have htop:C3.O.label d N (Y5 T e w)=N+3*T-1:=by omega
  have hnot:C3.O.label d N (Y5 T e v)≠N+3*T-1:=by omega
  have hh:=C3.O.z156 d hN _ hb (Y5 T e v) (Y5 T e w) htop hnot
  rw [seed_diff,seed_diff]
  omega
end C3.G.O
namespace C3.G.O
open C3.B
def z137 {q N T cost gain P:ℕ} (d:C3.O.Data T cost gain)
  (hN:cost≤ N) (hPN:P≤ N) {L:Fin q→ℕ} (hL:∀i,2≤ L i) (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hp:Y1 P (diff e)) (hq:Y0 cost (diff e))
  (H:Fin (T+q)→ℕ) (hm:∀i j,i.val≤ j.val→ H j≤ H i) (ht:Terminal H T):
  ∃K,∃f:Vert (fun i=>padded T L i+2*H i)≃ Fin K,
   Injective (diff f)∧Y1 P (diff f)∧Y0 gain (diff f):=by
 let st:=canonicalState d hN hL e hi hq
 have hh:=d.charged
 have hs:Y32 gain P (padded T L) (N+3*T) T:=by
  refine ⟨by omega,by omega,Or.inr ⟨st,?_,?_⟩⟩
  ·intro v
   change diff (Y23 d e) v≤0∨(gain:ℤ)≤ diff (Y23 d e) v
   rw [seed_diff]
   have hx:=C3.O.z153 d (by omega) (fun x=>diff e (e.symm x))
    (fun x=>hq (e.symm x)) (Y5 T e v)
   omega
  ·intro v
   change 0≤ diff (Y23 d e) v∨diff (Y23 d e) v≤-(P:ℤ)
   rw [seed_diff]
   have hx:=C3.O.z152 d hPN (fun x=>diff e (e.symm x))
    (fun x=>hp (e.symm x)) (Y5 T e v)
   omega
 let m:=∑i:Fin (T+q),H i
 have hmax:∀i,H i≤ m:=by intro i;exact Finset.single_le_sum (fun j hj=>Nat.zero_le (H j)) (Finset.mem_univ i)
 obtain ⟨K,f,hf,hg,hp'⟩:=z134 m H hm hmax hs ht
 exact ⟨K,reflectedLabel f,z76 f hf,
  z78 f hp',z77 f hg⟩
def z141 {q:ℕ} (T:ℕ) (L:Fin q→ℕ):padded T L=Fin.append (fun _:Fin T=>3) L:=by
 funext i
 refine Fin.addCases ?_ ?_ i
 ·intro j
  rw [z123,Fin.append_left]
 ·intro j
  simp only [padded,finSumFinEquiv_symm_apply_natAdd,Y7,Sum.elim_inr,Fin.append_right]
def z142 {q:ℕ} (T:ℕ) (L:Fin q→ℕ) (H:Fin T→ℕ):
  (fun i=>padded T L i+2*Fin.append H (fun _:Fin q=>0) i)=Fin.append (fun j=>3+2*H j) L:=by
 funext i
 rw [z141]
 refine Fin.addCases ?_ ?_ i
 ·intro j;simp only [Fin.append_left]
 ·intro j;simp only [Fin.append_right,Nat.mul_zero,Nat.add_zero]
def rule {T cost gain:ℕ} (d:C3.O.Data T cost gain):Y33 cost T gain where
 count_pos:=d.pos
 gain_count:=d.gain_le
 charged:=d.charged
 act:=by
  intro ks Hs P hks hs hP hQ hlen hsort
  obtain ⟨N,e,hi,hp,hq,hcard⟩:=hs.card
  have hL:∀i,2≤ Y22 ks i:=by intro i;exact hks _ (List.getElem_mem i.isLt)
  let H:Fin T→ℕ:=fun i=>Hs[i.val]'(by omega)
  have he:List.ofFn H=Hs:=by
   apply List.ext_getElem
   ·simpa only [List.length_ofFn] using hlen.symm
   ·intro i h1 h2;simp only [List.getElem_ofFn,H]
  have hH:∀i j,i.val≤ j.val→ H j≤ H i:=by
   intro i j hij
   by_cases heq:i.val=j.val
   ·have heq':i=j:=Fin.ext heq;subst j;exact le_refl _
   ·have hij':i.val< j.val:=by omega
    have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
    simpa only [H,List.get_eq_getElem] using hh
  have res:=z137 d (by omega) (by omega) hL e hi hp hq
   (Fin.append H (fun _:Fin ks.length=>0))
   (z143 H hH) (z144 H)
  rw [z142] at res
  obtain ⟨K,f,hf,hp',hq'⟩:=res
  have out:=Y36.ofFn f hf hp' hq'
  rw [List.ofFn_fin_append] at out
  have ho:List.ofFn (Y22 ks)=ks:=List.ofFn_getElem
  rw [ho] at out
  have hmap:=List.ofFn_comp' H (fun n=>3+2*n)
  rw [he] at hmap
  rw [hmap] at out
  exact out
end C3.G.O
namespace C3.G
open C3.B
def Y35 (B P Q R:ℕ):Prop:=
 (∃a b,a+b=R∧Y34 0 Q a∧Y34 B P b)∨
 (∃a b,a+b=R∧Y34 0 P a∧Y34 B Q b)
def Y34.weaken {B B' G R:ℕ} (h:Y34 B G R) (hB:B'≤ B):Y34 B' G R:=by
 induction h with
 | nil G hg=>exact .nil G (by omega)
 | step rule hc tail ih=>exact .step rule hc ih
def z159 {B P Q a b:ℕ} (pa:Y34 0 Q a) (pb:Y34 B P b)
  (ks Hs:List ℕ) (hks:∀k∈ks,2≤ k) (hs:Y36 ks P Q)
  (hP:2*P≤ ks.sum) (hQ:2*Q≤ ks.sum)
  (hlen:Hs.length=a+b) (hsort:Hs.Pairwise (·≥·)):
  ∃p q,B≤ q∧Y36 (Hs.map (fun n=>3+2*n)++ks) p q∧
   2*p≤(Hs.map (fun n=>3+2*n)++ks).sum∧2*q≤(Hs.map (fun n=>3+2*n)++ks).sum:=by
 let front:=Hs.take b
 let back:=Hs.drop b
 have hf:front.length=b:=by simp only [front,List.length_take];omega
 have hb:back.length=a:=by simp only [back,List.length_drop];omega
 have hfs:front.Pairwise (·≥·):=hsort.take
 have hbs:back.Pairwise (·≥·):=hsort.drop
 obtain ⟨g0,hg0,hs0,hP0,hg0b⟩:=pa.sound ks back P hks hs hP hQ hb hbs
 let ks':=back.map (fun n=>3+2*n)++ks
 have hk':∀k∈ks',2≤ k:=z148 back ks hks
 obtain ⟨g1,hg1,hs1,hg0',hg1b⟩:=pb.sound ks' front g0 hk' hs0.reflect hg0b hP0 hf hfs
 have he:front.map (fun n=>3+2*n)++ks'=Hs.map (fun n=>3+2*n)++ks:=by
  dsimp [ks',front,back]
  rw [←List.append_assoc,←List.map_append,List.take_append_drop]
 exact ⟨g0,g1,hg1,by simpa only [he] using hs1,
  by simpa only [he] using hg0',by simpa only [he] using hg1b⟩
def Y35.sound {B P Q R:ℕ} (h:Y35 B P Q R) (ks Hs:List ℕ)
  (hks:∀k∈ks,2≤ k) (hs:Y36 ks P Q) (hP:2*P≤ ks.sum) (hQ:2*Q≤ ks.sum)
  (hlen:Hs.length=R) (hsort:Hs.Pairwise (·≥·)):
  ∃p q,B≤ q∧Y36 (Hs.map (fun n=>3+2*n)++ks) p q∧
   2*p≤(Hs.map (fun n=>3+2*n)++ks).sum∧2*q≤(Hs.map (fun n=>3+2*n)++ks).sum:=by
 rcases h with ⟨a,b,hab,pa,pb⟩|⟨a,b,hab,pa,pb⟩
 ·exact z159 pa pb ks Hs hks hs hP hQ (by omega) hsort
 ·exact z159 pa pb ks Hs hks hs.reflect hQ hP (by omega) hsort
end C3.G
namespace C3.R
inductive Stack:ℕ→ℕ→ Prop
 | nil (G:ℕ) (hG:2≤ G):Stack G 0
 | step (G h R:ℕ) (h3:(2*h+1)%3≠0) (hroom:5*h+3≤ G)
  (tail:Stack (h+1) R):Stack G (4*h+2+R)
def Stack.mono {G G' R:ℕ} (hs:Stack G R) (hG:G≤ G'):Stack G' R:=by
 cases hs with
 | nil G hG0=> exact Stack.nil G' (by omega)
 | step G h R h3 hroom tail=> exact Stack.step G' h R h3 (by omega) tail
def total:List ℕ→ℕ
 | []=> 0
 | h::hs=> 4*h+2+total hs
def verify (G:ℕ):List ℕ→ Bool
 | []=> decide (2≤ G)
 | h::hs=> decide ((2*h+1)%3≠0∧5*h+3≤ G) && verify (h+1) hs
def z160 (hs:List ℕ):∀G,verify G hs=true→ Stack G (total hs):=by
 induction hs with
 | nil=> intro G h;exact Stack.nil G (by simpa only [verify,decide_eq_true_eq] using h)
 | cons h hs ih=>
  intro G hh
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact Stack.step G h (total hs) hh.1.1 hh.1.2 (ih (h+1) hh.2)
structure Span where
  last:ℕ
  rest:ℕ
  gap:ℕ
  steps:List ℕ

def Span.valid (s:Span) (start:ℕ):Bool:=
  decide (start ≤ s.last ∧ s.last%12=start%12 ∧ s.rest + 4*s.gap ≤ start + 2 ∧
    95*s.last ≤ 495*s.rest + 31802 ∧
    (start-s.rest)%12 ∈ [2,10] ∧ s.rest ≤ start ∧ total s.steps=s.rest) &&
  verify s.gap s.steps

def Span.sound (s:Span) (start R G:ℕ) (hv:s.valid start=true)
    (hlo:start ≤ R) (hhi:R ≤ s.last) (hmod:R%12=start%12)
    (hG:100*R+8000≤99*G):Stack G R:=by
  simp only [Span.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  rcases hv with ⟨⟨hl,hcong,hg,hu,hm,hr,ht⟩,hs⟩
  have tail:=z160 s.steps s.gap hs
  rw [ht] at tail
  have hrmod:(R-s.rest)%12 ∈ [2,10]:=by
    have he:(R-s.rest)%12=(start-s.rest)%12:=by omega
    rw [he]
    exact hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hrmod
  let h:=(R-s.rest-2)/4
  have hh:4*h+2+s.rest=R ∧ (2*h+1)%3≠0 ∧ 5*h+3≤G ∧ s.gap≤h+1:=by
    dsimp [h]
    omega
  rw [←hh.1]
  exact Stack.step G h s.rest hh.2.1 hh.2.2.1 (tail.mono hh.2.2.2)

def validate:ℕ→List Span→Bool
 | start,[]=>decide (6000<start)
 | start,s::xs=>s.valid start && validate (s.last+12) xs

def cover (xs:List Span) (start R G:ℕ) (hv:validate start xs=true)
   (hlo:start ≤ R) (hhi:R≤6000) (hmod:R%12=start%12)
   (hG:100*R+8000≤99*G):Stack G R:=by
 induction xs generalizing start with
 | nil=> simp only [validate,decide_eq_true_eq] at hv; omega
 | cons s xs ih=>
   simp only [validate,Bool.and_eq_true] at hv
   by_cases h:R ≤ s.last
   · exact s.sound start R G hv.1 hlo h hmod hG
   · have hs:=hv.1
     simp only [Span.valid,Bool.and_eq_true,decide_eq_true_eq] at hs
     have hstep : (s.last+12)%12=start%12 := by
       have htest:s.last%12=start%12 := by
         exact hs.1.2.1
       omega
     exact ih (s.last+12) hv.2 (by omega) (by omega)

def rows:Fin 6→List Span:=![[⟨652,62,78,[15]⟩,⟨904,110,138,[27]⟩,⟨1084,146,183,[36]⟩,⟨1276,182,228,[45]⟩,⟨1408,206,258,[51]⟩,⟨1528,230,288,[57]⟩,⟨1648,254,318,[63]⟩,⟨2032,326,333,[66, 12, 2]⟩,⟨2404,398,408,[81, 15, 2]⟩,⟨2800,474,483,[96, 18, 3]⟩,⟨3172,546,558,[111, 21, 3]⟩,⟨3544,618,633,[126, 24, 3]⟩,⟨3964,698,708,[141, 27, 5]⟩,⟨4408,782,798,[159, 30, 5]⟩,⟨4864,870,888,[177, 33, 6]⟩,⟨5344,962,978,[195, 38, 6]⟩,⟨5836,1058,1068,[213, 42, 8]⟩,⟨6340,1154,1173,[234, 45, 8]⟩],[⟨678,68,73,[14, 2]⟩,⟨978,124,138,[27, 3]⟩,⟨1290,184,198,[39, 6]⟩,⟨1602,244,258,[51, 9]⟩,⟨1914,304,318,[63, 12]⟩,⟨2250,368,388,[77, 14]⟩,⟨2562,428,448,[89, 17]⟩,⟨2850,484,513,[102, 18]⟩,⟨3162,544,573,[114, 21]⟩,⟨3474,604,633,[126, 24]⟩,⟨3810,668,703,[140, 26]⟩,⟨4158,736,768,[153, 30]⟩,⟨4494,800,838,[167, 32]⟩,⟨4806,860,898,[179, 35]⟩,⟨5118,920,973,[194, 35]⟩,⟨5430,980,1033,[206, 38]⟩,⟨5790,1048,1098,[219, 42]⟩,⟨6126,1112,1168,[233, 44]⟩],[⟨632,58,73,[14]⟩,⟨884,106,133,[26]⟩,⟨1064,142,178,[35]⟩,⟨1256,178,223,[44]⟩,⟨1376,202,253,[50]⟩,⟨1508,226,283,[56]⟩,⟨1628,250,313,[62]⟩,⟨2012,322,328,[65, 12, 2]⟩,⟨2384,394,403,[80, 15, 2]⟩,⟨2756,466,478,[95, 17, 3]⟩,⟨3128,538,553,[110, 20, 3]⟩,⟨3512,610,628,[125, 23, 3]⟩,⟨3944,694,703,[140, 27, 5]⟩,⟨4388,778,793,[158, 30, 5]⟩,⟨4820,862,883,[176, 32, 6]⟩,⟨5252,946,963,[192, 38, 5]⟩,⟨5696,1030,1048,[209, 41, 6]⟩,⟨6200,1126,1138,[227, 45, 8]⟩],[⟨706,72,78,[15, 2]⟩,⟨1018,132,138,[27, 5]⟩,⟨1330,192,208,[41, 6]⟩,⟨1642,252,268,[53, 9]⟩,⟨1954,312,328,[65, 12]⟩,⟨2266,372,388,[77, 15]⟩,⟨2578,432,453,[90, 17]⟩,⟨2938,500,523,[104, 20]⟩,⟨3262,564,588,[117, 23]⟩,⟨3586,624,658,[131, 24]⟩,⟨3898,684,718,[143, 27]⟩,⟨4210,744,778,[155, 30]⟩,⟨4558,812,853,[170, 32]⟩,⟨4894,876,913,[182, 36]⟩,⟨5266,948,988,[197, 39]⟩,⟨5638,1020,1063,[212, 42]⟩,⟨6022,1092,1138,[227, 45]⟩],[⟨648,62,78,[15]⟩,⟨900,110,138,[27]⟩,⟨1092,146,183,[36]⟩,⟨1272,182,228,[45]⟩,⟨1440,214,268,[53]⟩,⟨1584,242,303,[60]⟩,⟨1968,314,318,[63, 12, 2]⟩,⟨2340,386,393,[78, 15, 2]⟩,⟨2712,458,463,[92, 18, 3]⟩,⟨3096,530,538,[107, 21, 3]⟩,⟨3468,602,613,[122, 24, 3]⟩,⟨3900,686,693,[138, 27, 5]⟩,⟨4344,770,783,[156, 30, 5]⟩,⟨4776,854,868,[173, 33, 6]⟩,⟨5220,938,958,[191, 36, 6]⟩,⟨5700,1030,1048,[209, 41, 6]⟩,⟨6216,1130,1143,[228, 45, 8]⟩],[⟨698,72,78,[15, 2]⟩,⟨1022,132,138,[27, 5]⟩,⟨1334,192,208,[41, 6]⟩,⟨1658,256,273,[54, 9]⟩,⟨1970,316,333,[66, 12]⟩,⟨2282,376,393,[78, 15]⟩,⟨2642,444,463,[92, 18]⟩,⟨2954,504,528,[105, 20]⟩,⟨3266,564,588,[117, 23]⟩,⟨3602,628,663,[132, 24]⟩,⟨3914,688,723,[144, 27]⟩,⟨4262,756,793,[158, 30]⟩,⟨4598,820,858,[171, 33]⟩,⟨4958,888,928,[185, 36]⟩,⟨5330,960,1003,[200, 39]⟩,⟨5702,1032,1078,[215, 42]⟩,⟨6086,1104,1153,[230, 45]⟩]]
def starts (i:Fin 6):ℕ:=400+2*i.val
def checked (i:Fin 6):validate (starts i) (rows i)=true:=by
  fin_cases i <;> decide +kernel

def base (R G:ℕ) (hlo:400≤ R) (hhi:R≤6000) (heven:R%2=0)
  (hG:100*R+8000≤99*G):Stack G R:=by
  let i:Fin 6:=⟨(R-400)/2%6,by omega⟩
  exact cover (rows i) (starts i) R G (checked i) (by dsimp [starts,i];omega)
    hhi (by dsimp [starts,i];omega) hG
def attainable (R:ℕ):R%2=0→400≤ R→∀G,100*R+8000≤99*G→ Stack G R:=by
 induction R using Nat.strong_induction_on with
 | h R ih=>
  intro heven hlo G hG
  by_cases hsmall:R≤6000
  ·exact base R G hlo hsmall heven hG
  let a:=(100*R+8199)/499
  let h:=a+(if a%3=1 then 1 else 0)
  let r:=R-(4*h+2)
  have hp:4*h+2≤ R∧r< R∧400≤ r∧r%2=0∧
    (2*h+1)%3≠0∧100*r+8000≤99*(h+1)∧5*h+3≤ G:=by
   dsimp [r,h,a]
   split_ifs <;> omega
  have hs:=ih r hp.2.1 hp.2.2.2.1 hp.2.2.1 (h+1) hp.2.2.2.2.2.1
  have hr:4*h+2+r=R:=by dsimp [r];omega
  rw [←hr]
  exact Stack.step G h r hp.2.2.2.2.1 hp.2.2.2.2.2.2 hs
end C3.R
namespace C3.O
def one:Data 1 2 1 where
 pos:=by decide
 gain_pos:=by decide
 gain_le:=by decide
 charged:=by decide
 p:=Equiv.refl _
 sums:=by decide
 diags:=by decide
 first:=by decide
 lower:=by decide
 upper:=by decide
end C3.O
namespace C3.R
def Stack.lower {G R:ℕ} (h:Stack G R):2≤ G:=by
 cases h with
 | nil G hG=>exact hG
 | step G h R h3 hroom tail=>omega
def Stack.toPlan3 {G R:ℕ} (h:Stack G R):3≤ G→ C3.G.Y34 3 G R:=by
 induction h with
 | nil G hG=>intro h3;exact .nil G h3
 | step G h R h3 hroom tail ih=>
  intro hG
  have hh:=tail.lower
  have hge:2≤ h:=by omega
  exact .step (C3.G.z149 h h3) hroom (ih (by omega))
end C3.R
namespace C3.G
def Y34.z164 {G R:ℕ} (h:Y34 3 G R):Y34 0 G (R+1):=by
 induction h with
 | nil G hG=>
  simpa only [Nat.zero_add,Nat.add_zero] using
   (Y34.step (B:=0) (G:=G) (R:=0) (O.rule C3.O.one)
    (by omega) (Y34.nil (B:=0) 1 (by decide)))
 | step rule hc tail ih=>
  simpa only [Nat.add_assoc] using Y34.step rule hc ih
def z165 (R:ℕ) (he:R%2=0) (hR:400≤ R)
  (G:ℕ) (hG:100*R+8000≤99*G):Y34 3 G R:=
 (C3.R.attainable R he hR G hG).toPlan3 (by omega)
end C3.G
namespace C3.FrameCert
structure Cert (T cost gain:ℕ) where
 pos:0< T
 perm:ℕ→ℕ
 inverse:ℕ→ℕ
 inverseSum:ℕ→ℕ
 inverseDiag:ℕ→ℕ
namespace Cert
variable {T cost gain:ℕ}
def value (c:Cert T cost gain)(n:ℕ):ℕ:=c.perm n%T
def Point (c:Cert T cost gain)(i:Fin T):Prop:=
 c.inverse (c.value i.val)=i.val∧
 c.inverseSum (i.val+c.value i.val)=i.val∧
 c.inverseDiag (((c.value i.val:ℤ)-i.val+T).toNat)=i.val∧
 (i.val≠0→(c.value i.val:ℤ)-i.val<(c.value 0:ℤ))∧
 (gain:ℤ)≤(2*T:ℤ)-1-i.val-c.value i.val∧
 (2*T:ℤ)-1-i.val-c.value i.val<(cost:ℤ)
def check : ℕ→(ℕ→Bool)→Bool
 | 0,_=>true
 | n+1,f=>f n && check n f
def checked {n i:ℕ} {f:ℕ→Bool} (h:check n f=true) (hi:i<n):f i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
   rw [check,Bool.and_eq_true] at h
   by_cases e:i=n
   · subst i; exact h.1
   · exact ih h.2 (by omega)
def pass (c:Cert T cost gain) (i:ℕ):Bool:=
 let a:=c.value i
 (c.inverse a==i) && (c.inverseSum (i+a)==i) &&
 (c.inverseDiag (a+T-i)==i) &&
 ((i==0) || (a < i+c.value 0)) &&
 (gain+i+a<2*T) && (2*T ≤ cost+i+a)
def valid (c:Cert T cost gain):Bool:=
 decide (0 < gain∧gain ≤ T∧T+gain≤cost) && check T c.pass
def parts{c:Cert T cost gain}(h:c.valid=true):
 0< gain∧gain≤ T∧T+gain≤ cost∧∀i:Fin T,c.Point i:=by
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
 refine ⟨h.1.1,h.1.2.1,h.1.2.2,?_⟩
 intro i
 have ht:=checked h.2 i.isLt
 simp only [pass,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ht
 have ha:i.val<T:=i.isLt
 have he:((c.value i.val:ℤ)-i.val+T).toNat=c.value i.val+T-i.val:=by omega
 unfold Point
 rw [he]
 exact ⟨ht.1.1.1.1.1,ht.1.1.1.1.2,ht.1.1.1.2,by omega,by omega,by omega⟩
def pFun (c:Cert T cost gain)(i:Fin T):Fin T:=⟨c.value i.val,Nat.mod_lt _ c.pos⟩
def injective{c:Cert T cost gain}(h:c.valid=true):Injective c.pFun:=by
 intro i j he
 apply Fin.ext
 have hp:=parts h
 calc
  i.val=c.inverse (c.value i.val):=(hp.2.2.2 i).1.symm
  _=c.inverse (c.value j.val):=by exact congrArg c.inverse (congrArg Fin.val he)
  _=j.val:=(hp.2.2.2 j).1
def equiv (c:Cert T cost gain)(h:c.valid=true):Fin T≃ Fin T:=
 Equiv.ofBijective c.pFun ((Fintype.bijective_iff_injective_and_card c.pFun).mpr
  ⟨injective h,rfl⟩)
def sound (c:Cert T cost gain)(h:c.valid=true):C3.O.Data T cost gain where
 pos:=c.pos
 gain_pos:=(parts h).1
 gain_le:=(parts h).2.1
 charged:=(parts h).2.2.1
 p:=c.equiv h
 sums:=by
  intro i j he
  change i.val+c.value i.val=j.val+c.value j.val at he
  apply Fin.ext
  calc
   i.val=c.inverseSum (i.val+c.value i.val):=((parts h).2.2.2 i).2.1.symm
   _=c.inverseSum (j.val+c.value j.val):=congrArg c.inverseSum he
   _=j.val:=((parts h).2.2.2 j).2.1
 diags:=by
  intro i j he
  change (c.value i.val:ℤ)-i.val=(c.value j.val:ℤ)-j.val at he
  apply Fin.ext
  calc
   i.val=c.inverseDiag (((c.value i.val:ℤ)-i.val+T).toNat):=((parts h).2.2.2 i).2.2.1.symm
   _=c.inverseDiag (((c.value j.val:ℤ)-j.val+T).toNat):=by rw [he]
   _=j.val:=((parts h).2.2.2 j).2.2.1
 first:=by intro i hi;exact ((parts h).2.2.2 i).2.2.2.1 hi
 lower:=by intro i;exact ((parts h).2.2.2 i).2.2.2.2.1
 upper:=by intro i;exact ((parts h).2.2.2 i).2.2.2.2.2
end Cert
end C3.FrameCert
namespace C3.O.Frames.N1
def cert:C3.FrameCert.Cert 1 2 1 where
 pos:=by decide
 perm:=fun n=>(((0x0:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x0:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x0:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x0:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 1 2 1:=cert.sound checked
end C3.O.Frames.N1
namespace C3.O.Frames.N4
def cert:C3.FrameCert.Cert 4 7 2 where
 pos:=by decide
 perm:=fun n=>(((0x43002:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x800c1:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x83000040:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x80043000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 4 7 2:=cert.sound checked
end C3.O.Frames.N4
namespace C3.O.Frames.N5
def cert:C3.FrameCert.Cert 5 8 3 where
 pos:=by decide
 perm:=fun n=>(((0x84043:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x2003044:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x20c4001000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x80043000100:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 5 8 3:=cert.sound checked
end C3.O.Frames.N5
namespace C3.O.Frames.N6
def cert:C3.FrameCert.Cert 6 10 3 where
 pos:=by decide
 perm:=fun n=>(((0x43140084:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0xc0101142:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x3105000042000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x3040102005000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 6 10 3:=cert.sound checked
end C3.O.Frames.N6
namespace C3.O.Frames.N7
def cert:C3.FrameCert.Cert 7 11 4 where
 pos:=by decide
 perm:=fun n=>(((0x841810c5:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x3004045086:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0xc4146001080000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x3040102005000180:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 7 11 4:=cert.sound checked
end C3.O.Frames.N7
namespace C3.O.Frames.N8
def cert:C3.FrameCert.Cert 8 13 3 where
 pos:=by decide
 perm:=fun n=>(((0xc11c5002106:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x1401011c2183:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x50071001800420c0000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x451020000c7180000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 8 13 3:=cert.sound checked
end C3.O.Frames.N8
namespace C3.O.Frames.N9
def cert:C3.FrameCert.Cert 9 15 2 where
 pos:=by decide
 perm:=fun n=>(((0x62000841c10c5:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x70c8004045086:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x1c8000003004146001080000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0xc0047102205000180000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 9 15 2:=cert.sound checked
end C3.O.Frames.N9
namespace C3.O.Frames.N10
def cert:C3.FrameCert.Cert 10 16 5 where
 pos:=by decide
 perm:=fun n=>(((0x43147240084188:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x1401811c2203244:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x51872090000420c4000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x450021800c7004200009000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 10 16 5:=cert.sound checked
end C3.O.Frames.N10
namespace C3.O.Frames.N11
def cert:C3.FrameCert.Cert 11 17 6 where
 pos:=by decide
 perm:=fun n=>(((0x841882810c51c9:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x50060470880c910a:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x1461c824a001083100000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x450021800c7004200009000280:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 11 17 6:=cert.sound checked
end C3.O.Frames.N11
namespace C3.O.Frames.N12
def cert:C3.FrameCert.Cert 12 19 6 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b00210620a:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x1801c12022432842c5:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x18720928b0000420c4140000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x401820070c020400914028000b000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 12 19 6:=cert.sound checked
end C3.O.Frames.N12
namespace C3.O.Frames.N13
def cert:C3.FrameCert.Cert 13 20 7 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c04314724b:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x60070480890ca10b14c:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x61c824a2cc001083105000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x401820070c020400914028000b000300:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 13 20 7:=cert.sound checked
end C3.O.Frames.N13
namespace C3.O.Frames.N14
def cert:C3.FrameCert.Cert 14 22 5 where
 pos:=by decide
 perm:=fun n=>(((0x2410c51cd2c008418828c:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x2001c13422432842c5306:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0xd20000700928b3000420c4146000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400022070c000400914d28600b000300000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 14 22 5:=cert.sound checked
end C3.O.Frames.N14
namespace C3.O.Frames.N15
def cert:C3.FrameCert.Cert 15 24 2 where
 pos:=by decide
 perm:=fun n=>(((0xc38008418828d04314724b:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0xd18e0070480890ca10b14c:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x34e0000000001801c824a2cc001083105000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x460020070cd20438914028000b000300000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 15 24 2:=cert.sound checked
end C3.O.Frames.N15
namespace C3.O.Frames.N16
def cert:C3.FrameCert.Cert 16 25 8 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f00210620a30e:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x2002412822c33043453863c7:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x20928b30d38f0000420c41461c0000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400022000c900428014b0063001cd00038000f000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 16 25 8:=cert.sound checked
end C3.O.Frames.N16
namespace C3.O.Frames.N17
def cert:C3.FrameCert.Cert 17 26 9 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c39004314724b34f:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x800904a08b0cc10d14e18f1d0:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x824a2cc34e3d0001083105187000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400022000c900428014b0063001cd00038000f000400:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 17 26 9:=cert.sound checked
end C3.O.Frames.N17
namespace C3.O.Frames.N18
def cert:C3.FrameCert.Cert 18 28 9 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f44008418828c390:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x2402812c23033443853c6407448:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x928b30d38f4110000420c41461c8000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020090c028400b14030600d1c038800f000400011000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 18 28 9:=cert.sound checked
end C3.O.Frames.N18
namespace C3.O.Frames.N19
def cert:C3.FrameCert.Cert 19 29 10 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c3904810c51c92cd3d1:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x900a04b08c0cd10e14f1901d1212:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x24a2cc34e3d0452001083105187200000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020090c028400b14030600d1c038800f000400011000480:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 19 29 10:=cert.sound checked
end C3.O.Frames.N19
namespace C3.O.Frames.N20
def cert:C3.FrameCert.Cert 20 31 5 where
 pos:=by decide
 perm:=fun n=>(((0x3c10c51c92cd4d100210620a30e412:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x2c02814c23033443853c6407448489:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x1300000b00028030d38f4114800420c41461c8240000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000cb28400014030600d1d338800f240400011000480000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 20 31 5:=cert.sound checked
end C3.O.Frames.N20
namespace C3.O.Frames.N21
def cert:C3.FrameCert.Cert 21 33 2 where
 pos:=by decide
 perm:=fun n=>(((0x1250008418828c3904c10c51c92cd3d1:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x1325400a04b08c0cd10e14f1901d1212:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x4d400000000000000900a2cc34e3d0452001083105187200000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400022400c028400b15330650d1c038800f000400011000480000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 21 33 2:=cert.sound checked
end C3.O.Frames.N21
namespace C3.O.Frames.N22
def cert:C3.FrameCert.Cert 22 34 11 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f45354008418828c390494:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x2c03013423833c44054464874c850954a:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0xb30d38f4114935150000420c41461c824a000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000cb00430014d0063801cf00840025100a480013000500015000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 22 34 11:=cert.sound checked
end C3.O.Frames.N22
namespace C3.O.Frames.N23
def cert:C3.FrameCert.Cert 23 35 12 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c3904945810c51c92cd3d14d5:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0xb00c04d08e0cf1101511921d3214255296:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x2cc34e3d04524d4556001083105187209280000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000cb00430014d0063801cf00840025100a480013000500015000580:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 23 35 12:=cert.sound checked
end C3.O.Frames.N23
namespace C3.O.Frames.N24
def cert:C3.FrameCert.Cert 24 37 12 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f45355700210620a30e412516:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x3003413823c34044454864c750854958a5cb:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x30d38f4114935155970000420c41461c824a2c0000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c030400d14038600f1c040801124048a0132c0500015000580017000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 24 37 12:=cert.sound checked
end C3.O.Frames.N24
namespace C3.O.Frames.N25
def cert:C3.FrameCert.Cert 25 38 13 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c39049459804314724b34f453557:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0xc00d04e08f0d01111521931d42152562972d8:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0xc34e3d04524d45565d800108310518720928b000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c030400d14038600f1c040801124048a0132c0500015000580017000600:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 25 38 13:=cert.sound checked
end C3.O.Frames.N25
namespace C3.O.Frames.N26
def cert:C3.FrameCert.Cert 26 40 5 where
 pos:=by decide
 perm:=fun n=>(((0x5410c51c92cd3d14d95c008418828c390494598:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x3803416423c34044454864c750854958a5cb60c:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x1900000000038000d00f4114935155976000420c41461c824a2cc000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c000438d14000600f1c040801125948a0132c050c015000580017000600000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 26 40 5:=cert.sound checked
end C3.O.Frames.N26
namespace C3.O.Frames.N27
def cert:C3.FrameCert.Cert 27 42 2 where
 pos:=by decide
 perm:=fun n=>(((0x1868008418828c39049459904314724b34f453557:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x1931a00d04e08f0d01111521931d42152562972d8:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x65a00000000000000000030034e3d04524d45565d800108310518720928b000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000cc00400d14038600f1d940869124048a0132c0500015000580017000600000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 27 42 2:=cert.sound checked
end C3.O.Frames.N27
namespace C3.O.Frames.N28
def cert:C3.FrameCert.Cert 28 43 14 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f45355765b00210620a30e41251661a:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x3803c14024434844c55065475885c960a64b68c6cd:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x38f41149351559761969b0000420c41461c824a2cc340000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c000438014f0064001d100848025300a5002d500c58035700060001900068001b000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 28 43 14:=cert.sound checked
end C3.O.Frames.N28
namespace C3.O.Frames.N29
def cert:C3.FrameCert.Cert 29 44 15 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c39049459869c04314724b34f45355765b:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0xe00f0500910d21131541951d62172582992da31b35c:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0xe3d04524d45565d865a6dc00108310518720928b30d000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c000438014f0064001d100848025300a5002d500c58035700060001900068001b000700:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 29 44 15:=cert.sound checked
end C3.O.Frames.N29
namespace C3.O.Frames.N30
def cert:C3.FrameCert.Cert 30 46 15 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f45355765b74008418828c39049459869c:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x3c04014424834c45055465875c860964a68b6cc70d74e:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0xf41149351559761969b71d0000420c41461c824a2cc34e000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c000400f1404060111c048801324050a0152c058c01734060e01900068001b00070001d000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 30 46 15:=cert.sound checked
end C3.O.Frames.N30
namespace C3.O.Frames.N31
def cert:C3.FrameCert.Cert 31 47 16 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c39049459869c7810c51c92cd3d14d55d96dd:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0xf0100510920d31141551961d721825929a2db31c35d39e:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x3d04524d45565d865a6dc75e00108310518720928b30d380000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c000400f1404060111c048801324050a0152c058c01734060e01900068001b00070001d000780:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 31 47 16:=cert.sound checked
end C3.O.Frames.N31
namespace C3.O.Frames.N32
def cert:C3.FrameCert.Cert 32 49 5 where
 pos:=by decide
 perm:=fun n=>(((0x6c10c51c92cd3d14d55d97dd00210620a30e41251661a71e:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x4404017c24834c45055465875c860964a68b6cc70d74e78f:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x1f00000000000001100040049351559761969b71d7800420c41461c824a2cc34e3c0000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001514060001c048801324050a0152df58c01734060e0193c068001b00070001d000780000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 32 49 5:=cert.sound checked
end C3.O.Frames.N32
namespace C3.O.Frames.N33
def cert:C3.FrameCert.Cert 33 51 2 where
 pos:=by decide
 perm:=fun n=>(((0x1e80008418828c39049459869c7c10c51c92cd3d14d55d96dd:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x1f3e00100510920d31141551961d721825929a2db31c35d39e:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x7e000000000000000000000000f0104524d45565d865a6dc75e00108310518720928b30d380000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00043c01404060111c048801325f50a8152c058c01734060e01900068001b00070001d000780000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 33 51 2:=cert.sound checked
end C3.O.Frames.N33
namespace C3.O.Frames.N34
def cert:C3.FrameCert.Cert 34 52 17 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f45355765b75f84008418828c39049459869c7a0:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x4404814c25035445855c66076486896ca70b74c78d7ce80f850:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x1149351559761969b71d79f8210000420c41461c824a2cc34e3d0000000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001510064801d300850025500a5802d700c60035900e6803db01070001d00078001f000800021000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 34 52 17:=cert.sound checked
end C3.O.Frames.N34
namespace C3.O.Frames.N35
def cert:C3.FrameCert.Cert 35 53 18 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c39049459869c7a08810c51c92cd3d14d55d96dd7e1:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x110120530940d51161571981d921a25b29c2dd31e35f3a03e1422:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x4524d45565d865a6dc75e7e086200108310518720928b30d38f400000000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001510064801d300850025500a5802d700c60035900e6803db01070001d00078001f000800021000880:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 35 53 18:=cert.sound checked
end C3.O.Frames.N35
namespace C3.O.Frames.N36
def cert:C3.FrameCert.Cert 36 55 18 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f45355765b75f86300210620a30e41251661a71e822:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x4804c15025435845c56066476886c970a74b78c7cd80e84f8908d1:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x49351559761969b71d79f8218a30000420c41461c824a2cc34e3d0440000000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001404860131c050801524058a0172c060c01934068e01b3c071001d44078001f000800021000880023000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 36 55 18:=cert.sound checked
end C3.O.Frames.N36
namespace C3.O.Frames.N37
def cert:C3.FrameCert.Cert 37 56 19 where
 pos:=by decide
 perm:=fun n=>(((0x8418828c39049459869c7a08a404314724b34f45355765b75f863:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x120130540950d61171581991da21b25c29d2de31f3603a13e2423464:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x124d45565d865a6dc75e7e08628e400108310518720928b30d38f411000000000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001404860131c050801524058a0172c060c01934068e01b3c071001d44078001f000800021000880023000900:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 37 56 19:=cert.sound checked
end C3.O.Frames.N37
namespace C3.O.Frames.N38
def cert:C3.FrameCert.Cert 38 58 5 where
 pos:=by decide
 perm:=fun n=>(((0x8410c51c92cd3d14d55d96dd7e58c008418828c39049459869c7a08a4:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x5004c19425435845c56066476886c970a74b78c7cd80e84f8908d1912:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x2500000000000000000050001301559761969b71d79f8218a39000420c41461c824a2cc34e3d0452000000000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001400065131c000801524058a0172c060c01936568e01b3c071001d44079201f000800021000880023000900000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 38 58 5:=cert.sound checked
end C3.O.Frames.N38
namespace C3.O.Frames.N39
def cert:C3.FrameCert.Cert 39 60 2 where
 pos:=by decide
 perm:=fun n=>(((0x2498008418828c39049459869c7a08a504314724b34f45355765b75f863:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x254a60130540950d61171581991da21b25c29d2de31f3603a13e2423464:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x9660000000000000000000000000004804d45565d865a6dc75e7e08628e400108310518720928b30d38f411000000000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001520060131c050801524058a0172e560c99934068e01b3c071001d44078001f000800021000880023000900000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 39 60 2:=cert.sound checked
end C3.O.Frames.N39
namespace C3.O.Frames.N40
def cert:C3.FrameCert.Cert 40 61 20 where
 pos:=by decide
 perm:=fun n=>(((0x4314724b34f45355765b75f86396700210620a30e41251661a71e822926:ℕ) >>> (6*n))%64)
 inverse:=fun n=>(((0x5005415825c36046456866c770874978a7cb80c84d88e8cf9109519929d3:ℕ) >>> (6*n))%64)
 inverseSum:=fun n=>(((0x51559761969b71d79f8218a39259a70000420c41461c824a2cc34e3d04524c0000000000000000000000000000:ℕ) >>> (6*n))%64)
 inverseDiag:=fun n=>(((0x400020000c00040001400065001d500858025700a6002d900c68035b00e7003dd01078045f0128004e1000880023000900025000980027000:ℕ) >>> (6*n))%64)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:cert.valid=true:=by decide +kernel
def data:C3.O.Data 40 61 20:=cert.sound checked
end C3.O.Frames.N40
namespace C3.O.Frames
def count (i:Fin 38):ℕ:=(if i.val < 19 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 4) else (if i.val < 3 then 5 else 6)) else (if i.val < 6 then (if i.val < 5 then 7 else 8) else (if i.val < 7 then 9 else (if i.val < 8 then 10 else 11)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then 12 else 13) else (if i.val < 12 then 14 else (if i.val < 13 then 15 else 16))) else (if i.val < 16 then (if i.val < 15 then 17 else 18) else (if i.val < 17 then 19 else (if i.val < 18 then 20 else 21))))) else (if i.val < 28 then (if i.val < 23 then (if i.val < 21 then (if i.val < 20 then 22 else 23) else (if i.val < 22 then 24 else 25)) else (if i.val < 25 then (if i.val < 24 then 26 else 27) else (if i.val < 26 then 28 else (if i.val < 27 then 29 else 30)))) else (if i.val < 33 then (if i.val < 30 then (if i.val < 29 then 31 else 32) else (if i.val < 31 then 33 else (if i.val < 32 then 34 else 35))) else (if i.val < 35 then (if i.val < 34 then 36 else 37) else (if i.val < 36 then 38 else (if i.val < 37 then 39 else 40))))))
def cost (i:Fin 38):ℕ:=(if i.val < 19 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 2 else 7) else (if i.val < 3 then 8 else 10)) else (if i.val < 6 then (if i.val < 5 then 11 else 13) else (if i.val < 7 then 15 else (if i.val < 8 then 16 else 17)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then 19 else 20) else (if i.val < 12 then 22 else (if i.val < 13 then 24 else 25))) else (if i.val < 16 then (if i.val < 15 then 26 else 28) else (if i.val < 17 then 29 else (if i.val < 18 then 31 else 33))))) else (if i.val < 28 then (if i.val < 23 then (if i.val < 21 then (if i.val < 20 then 34 else 35) else (if i.val < 22 then 37 else 38)) else (if i.val < 25 then (if i.val < 24 then 40 else 42) else (if i.val < 26 then 43 else (if i.val < 27 then 44 else 46)))) else (if i.val < 33 then (if i.val < 30 then (if i.val < 29 then 47 else 49) else (if i.val < 31 then 51 else (if i.val < 32 then 52 else 53))) else (if i.val < 35 then (if i.val < 34 then 55 else 56) else (if i.val < 36 then 58 else (if i.val < 37 then 60 else 61))))))
def gain (i:Fin 38):ℕ:=(if i.val < 19 then (if i.val < 9 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else 3) else (if i.val < 6 then (if i.val < 5 then 4 else 3) else (if i.val < 7 then 2 else (if i.val < 8 then 5 else 6)))) else (if i.val < 14 then (if i.val < 11 then (if i.val < 10 then 6 else 7) else (if i.val < 12 then 5 else (if i.val < 13 then 2 else 8))) else (if i.val < 16 then 9 else (if i.val < 17 then 10 else (if i.val < 18 then 5 else 2))))) else (if i.val < 28 then (if i.val < 23 then (if i.val < 21 then (if i.val < 20 then 11 else 12) else (if i.val < 22 then 12 else 13)) else (if i.val < 25 then (if i.val < 24 then 5 else 2) else (if i.val < 26 then 14 else 15))) else (if i.val < 33 then (if i.val < 30 then (if i.val < 29 then 16 else 5) else (if i.val < 31 then 2 else (if i.val < 32 then 17 else 18))) else (if i.val < 35 then (if i.val < 34 then 18 else 19) else (if i.val < 36 then 5 else (if i.val < 37 then 2 else 20))))))
def z166 (i:Fin 38):Nonempty (C3.O.Data (count i) (cost i) (gain i)):=by
 fin_cases i
 ·exact ⟨N1.data⟩
 ·exact ⟨N4.data⟩
 ·exact ⟨N5.data⟩
 ·exact ⟨N6.data⟩
 ·exact ⟨N7.data⟩
 ·exact ⟨N8.data⟩
 ·exact ⟨N9.data⟩
 ·exact ⟨N10.data⟩
 ·exact ⟨N11.data⟩
 ·exact ⟨N12.data⟩
 ·exact ⟨N13.data⟩
 ·exact ⟨N14.data⟩
 ·exact ⟨N15.data⟩
 ·exact ⟨N16.data⟩
 ·exact ⟨N17.data⟩
 ·exact ⟨N18.data⟩
 ·exact ⟨N19.data⟩
 ·exact ⟨N20.data⟩
 ·exact ⟨N21.data⟩
 ·exact ⟨N22.data⟩
 ·exact ⟨N23.data⟩
 ·exact ⟨N24.data⟩
 ·exact ⟨N25.data⟩
 ·exact ⟨N26.data⟩
 ·exact ⟨N27.data⟩
 ·exact ⟨N28.data⟩
 ·exact ⟨N29.data⟩
 ·exact ⟨N30.data⟩
 ·exact ⟨N31.data⟩
 ·exact ⟨N32.data⟩
 ·exact ⟨N33.data⟩
 ·exact ⟨N34.data⟩
 ·exact ⟨N35.data⟩
 ·exact ⟨N36.data⟩
 ·exact ⟨N37.data⟩
 ·exact ⟨N38.data⟩
 ·exact ⟨N39.data⟩
 ·exact ⟨N40.data⟩
def certificate (i:Fin 38):C3.O.Data (count i) (cost i) (gain i):=
 Classical.choice (z166 i)
end C3.O.Frames
namespace C3.SevenCopy
def digit (c:Fin 3) (i:Fin 7):Fin 7:=
 if c=0 then i else if c=1 then ![0,2,4,6,1,3,5] i else ![0,4,1,5,2,6,3] i
def z167 (c:Fin 3):Bijective (digit c):=by
 have hinj:∀ (c:Fin 3) (i j:Fin 7),digit c i=digit c j→ i=j:=by decide
 have hsurj:∀ (c:Fin 3) (j:Fin 7),∃ i:Fin 7,digit c i=j:=by decide
 exact ⟨fun i j h=> hinj c i j h,hsurj c⟩
def z168:∀ a b:Fin 3,a ≠ b→∀ i:Fin 7,
 -3≤((digit b i).val:ℤ) - (digit a i).val∧
 ((digit b i).val:ℤ) - (digit a i).val≤3:=by decide
def z169:∀ a b:Fin 3,a ≠ b→
  Injective (fun i:Fin 7=> ((digit b i).val:ℤ) - (digit a i).val):=by
 have h:∀ (a b:Fin 3),a ≠ b→∀ (i j:Fin 7),
   ((digit b i).val:ℤ) - (digit a i).val=
   ((digit b j).val:ℤ) - (digit a j).val→ i=j:=by decide
 exact fun a b hab i j hij=> h a b hab i j hij
def cycleColor {k:ℕ} (j:Fin k):Fin 3:=
 ⟨if j.val+1=k then 2 else j.val % 2,by split_ifs <;> omega⟩
def z170 (k:ℕ) (hk:2≤ k) (j:Fin k):
  cycleColor j ≠ cycleColor (⟨(j.val+1) % k,Nat.mod_lt _ (by omega)⟩:Fin k):=by
 intro h
 have hj:=j.isLt
 have hv:=congrArg Fin.val h
 change (if j.val+1=k then 2 else j.val % 2)=
  (if (j.val+1) % k+1=k then 2 else ((j.val+1) % k) % 2) at hv
 by_cases hlast:j.val+1=k
 ·have hm:(j.val+1) % k=0:=by rw [hlast,Nat.mod_self]
  rw [hm] at hv
  split_ifs at hv <;> omega
 ·have hj':j.val+1 < k:=by omega
  rw [Nat.mod_eq_of_lt hj'] at hv
  split_ifs at hv <;> omega
variable {V:Type*} {N:ℕ}
def label (f:V→ Fin N) (color:V→ Fin 3) (x:V × Fin 7):Fin (7*N):=
 ⟨7*(f x.1).val+(digit (color x.1) x.2).val,by
  have hf:=(f x.1).isLt
  have hd:=(digit (color x.1) x.2).isLt
  omega⟩
def z14 (f:V→ Fin N) (hf:Bijective f) (color:V→ Fin 3):
  Bijective (label f color):=by
 constructor
 ·rintro ⟨v,i⟩ ⟨w,j⟩ h
  have hv:=(digit (color v) i).isLt
  have hw:=(digit (color w) j).isLt
  have hval:=congrArg Fin.val h
  change 7*(f v).val+(digit (color v) i).val=
   7*(f w).val+(digit (color w) j).val at hval
  have hvw:(f v).val=(f w).val:=by omega
  have hvw':v=w:=hf.1 (Fin.ext hvw)
  subst w
  have hij:(digit (color v) i).val=(digit (color v) j).val:=by omega
  have hij':i=j:=(z167 (color v)).1 (Fin.ext hij)
  exact Prod.ext rfl hij'
 ·intro z
  have hz:=z.isLt
  have hn:z.val / 7 < N:=by omega
  obtain ⟨v,hv⟩:=hf.2 ⟨z.val / 7,hn⟩
  have hm:z.val % 7 < 7:=by omega
  obtain ⟨i,hi⟩:=(z167 (color v)).2 ⟨z.val % 7,hm⟩
  refine ⟨(v,i),Fin.ext ?_⟩
  have hfv:=congrArg Fin.val hv
  have hdv:=congrArg Fin.val hi
  change 7*(f v).val+(digit (color v) i).val=z.val
  change (f v).val=z.val / 7 at hfv
  change (digit (color v) i).val=z.val % 7 at hdv
  omega
def z171 (next:V→ V) (f:V→ Fin N)
  (hd:Injective (fun v=> ((f (next v)).val:ℤ) - (f v).val))
  (color:V→ Fin 3) (hc:∀ v,color v ≠ color (next v)):
  Injective (fun x:V × Fin 7=>
   ((label f color (next x.1,x.2)).val:ℤ) - (label f color x).val):=by
 rintro ⟨v,i⟩ ⟨w,j⟩ h
 have hv:=z168 (color v) (color (next v)) (hc v) i
 have hw:=z168 (color w) (color (next w)) (hc w) j
 simp only [label,Int.natCast_add,Int.natCast_mul] at h
 have old:((f (next v)).val:ℤ) - (f v).val=
   ((f (next w)).val:ℤ) - (f w).val:=by omega
 have eqv:=hd old
 subst w
 have eqi:((digit (color (next v)) i).val:ℤ) - (digit (color v) i).val=
   ((digit (color (next v)) j).val:ℤ) - (digit (color v) j).val:=by omega
 have hij:=z169 (color v) (color (next v)) (hc v) eqi
 exact Prod.ext rfl hij
end C3.SevenCopy
namespace C3.FiveCopy
def digit (c:Fin 3) (i:Fin 5):Fin 5:=
 if c=0 then i else if c=1 then ![0,2,4,1,3] i else ![1,0,4,3,2] i
def z167 (c:Fin 3):Bijective (digit c):=by
 have hinj:∀ (c:Fin 3) (i j:Fin 5),digit c i=digit c j→ i=j:=by decide
 have hsurj:∀ (c:Fin 3) (j:Fin 5),∃ i:Fin 5,digit c i=j:=by decide
 exact ⟨fun i j h=> hinj c i j h,hsurj c⟩
def z168:∀ a b:Fin 3,a ≠ b→∀ i:Fin 5,
 -2≤((digit b i).val:ℤ) - (digit a i).val∧
 ((digit b i).val:ℤ) - (digit a i).val≤2:=by decide
def z169:∀ a b:Fin 3,a ≠ b→
  Injective (fun i:Fin 5=> ((digit b i).val:ℤ) - (digit a i).val):=by
 have h:∀ (a b:Fin 3),a ≠ b→∀ (i j:Fin 5),
   ((digit b i).val:ℤ) - (digit a i).val=
   ((digit b j).val:ℤ) - (digit a j).val→ i=j:=by decide
 exact fun a b hab i j hij=> h a b hab i j hij
def cycleColor {k:ℕ} (j:Fin k):Fin 3:=
 ⟨if j.val+1=k then 2 else j.val % 2,by split_ifs <;> omega⟩
def z170 (k:ℕ) (hk:2≤ k) (j:Fin k):
  cycleColor j ≠ cycleColor (⟨(j.val+1) % k,Nat.mod_lt _ (by omega)⟩:Fin k):=by
 intro h
 have hj:=j.isLt
 have hv:=congrArg Fin.val h
 change (if j.val+1=k then 2 else j.val % 2)=
  (if (j.val+1) % k+1=k then 2 else ((j.val+1) % k) % 2) at hv
 by_cases hlast:j.val+1=k
 ·have hm:(j.val+1) % k=0:=by rw [hlast,Nat.mod_self]
  rw [hm] at hv
  split_ifs at hv <;> omega
 ·have hj':j.val+1 < k:=by omega
  rw [Nat.mod_eq_of_lt hj'] at hv
  split_ifs at hv <;> omega
variable {V:Type*} {N:ℕ}
def label (f:V→ Fin N) (color:V→ Fin 3) (x:V × Fin 5):Fin (5*N):=
 ⟨5*(f x.1).val+(digit (color x.1) x.2).val,by
  have hf:=(f x.1).isLt
  have hd:=(digit (color x.1) x.2).isLt
  omega⟩
def z14 (f:V→ Fin N) (hf:Bijective f) (color:V→ Fin 3):
  Bijective (label f color):=by
 constructor
 ·rintro ⟨v,i⟩ ⟨w,j⟩ h
  have hv:=(digit (color v) i).isLt
  have hw:=(digit (color w) j).isLt
  have hval:=congrArg Fin.val h
  change 5*(f v).val+(digit (color v) i).val=
   5*(f w).val+(digit (color w) j).val at hval
  have hvw:(f v).val=(f w).val:=by omega
  have hvw':v=w:=hf.1 (Fin.ext hvw)
  subst w
  have hij:(digit (color v) i).val=(digit (color v) j).val:=by omega
  have hij':i=j:=(z167 (color v)).1 (Fin.ext hij)
  exact Prod.ext rfl hij'
 ·intro z
  have hz:=z.isLt
  have hn:z.val / 5 < N:=by omega
  obtain ⟨v,hv⟩:=hf.2 ⟨z.val / 5,hn⟩
  have hm:z.val % 5 < 5:=by omega
  obtain ⟨i,hi⟩:=(z167 (color v)).2 ⟨z.val % 5,hm⟩
  refine ⟨(v,i),Fin.ext ?_⟩
  have hfv:=congrArg Fin.val hv
  have hdv:=congrArg Fin.val hi
  change 5*(f v).val+(digit (color v) i).val=z.val
  change (f v).val=z.val / 5 at hfv
  change (digit (color v) i).val=z.val % 5 at hdv
  omega
def z171 (next:V→ V) (f:V→ Fin N)
  (hd:Injective (fun v=> ((f (next v)).val:ℤ) - (f v).val))
  (color:V→ Fin 3) (hc:∀ v,color v ≠ color (next v)):
  Injective (fun x:V × Fin 5=>
   ((label f color (next x.1,x.2)).val:ℤ) - (label f color x).val):=by
 rintro ⟨v,i⟩ ⟨w,j⟩ h
 have hv:=z168 (color v) (color (next v)) (hc v) i
 have hw:=z168 (color w) (color (next w)) (hc w) j
 simp only [label,Int.natCast_add,Int.natCast_mul] at h
 have old:((f (next v)).val:ℤ) - (f v).val=
   ((f (next w)).val:ℤ) - (f w).val:=by omega
 have eqv:=hd old
 subst w
 have eqi:((digit (color (next v)) i).val:ℤ) - (digit (color v) i).val=
   ((digit (color (next v)) j).val:ℤ) - (digit (color v) j).val:=by omega
 have hij:=z169 (color v) (color (next v)) (hc v) eqi
 exact Prod.ext rfl hij
end C3.FiveCopy
namespace C3.FiveCopy
variable {V:Type*} {N:ℕ}
def z172 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (G:ℕ) (hG:1≤ G)
  (hg:∀v,0≤((f (next v)).val:ℤ)-(f v).val∨
   ((f (next v)).val:ℤ)-(f v).val≤-(G:ℤ)):
  ∀x:V×Fin 5,
   0≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val∨
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤-((5*G-2:ℕ):ℤ):=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((5*G-2:ℕ):ℤ)=5*(G:ℤ)-2:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hg v with hp|hp
 ·left;omega
 ·right;omega
end C3.FiveCopy
namespace C3.SevenCopy
variable {V:Type*} {N:ℕ}
def z172 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (G:ℕ) (hG:1≤ G)
  (hg:∀v,0≤((f (next v)).val:ℤ)-(f v).val∨
   ((f (next v)).val:ℤ)-(f v).val≤-(G:ℤ)):
  ∀x:V×Fin 7,
   0≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val∨
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤-((7*G-3:ℕ):ℤ):=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((7*G-3:ℕ):ℤ)=7*(G:ℤ)-3:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hg v with hp|hp
 ·left;omega
 ·right;omega
end C3.SevenCopy
namespace C3.TS
def next {s:ℕ} (v:Fin s×Fin 3):Fin s×Fin 3:=(v.1,v.2+1)
def delta {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)) (v:Fin s×Fin 3):ℤ:=
 ((e (next v)).val:ℤ)-(e v).val
def Source (s G:ℕ):Prop:=
 ∃e:(Fin s×Fin 3)≃ Fin (3*s),Injective (delta e)∧
  ∀v,0≤ delta e v∨delta e v≤-(G:ℤ)
def spread (s m:ℕ):
  (Fin (m*s)×Fin 3)≃((Fin s×Fin 3)×Fin m):=
 (Equiv.prodCongr ((finCongr (Nat.mul_comm m s)).trans finProdFinEquiv.symm)
  (Equiv.refl (Fin 3))).trans {
   toFun:=fun x=>((x.1.1,x.2),x.1.2)
   invFun:=fun x=>((x.1.1,x.2),x.1.2)
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl
  }
def z173 (s m:ℕ) (v:Fin (m*s)×Fin 3):
 spread s m (next v)=(next (spread s m v).1,(spread s m v).2):=rfl
def z174 {s:ℕ} (v:Fin s×Fin 3):v.2≠(next v).2:=by
 rcases v with ⟨i,j⟩
 change j≠j+1
 fin_cases j <;> decide
def copyFive {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)):
  (Fin (5*s)×Fin 3)≃ Fin (3*(5*s)):=
 (spread s 5).trans ((Equiv.ofBijective (C3.FiveCopy.label e Prod.snd)
  (C3.FiveCopy.z14 e e.bijective Prod.snd)).trans
   (finCongr (Nat.mul_left_comm 5 3 s)))
def z175 {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)) (v:Fin (5*s)×Fin 3):
  delta (copyFive e) v=
   ((C3.FiveCopy.label e Prod.snd (next (spread s 5 v).1,(spread s 5 v).2)).val:ℤ)-
    (C3.FiveCopy.label e Prod.snd (spread s 5 v)).val:=by
 change ((C3.FiveCopy.label e Prod.snd (spread s 5 (next v))).val:ℤ)-
  (C3.FiveCopy.label e Prod.snd (spread s 5 v)).val=_
 rw [z173]
def Source.five {s G:ℕ} (hs:Source s G) (hG:1≤ G):Source (5*s) (5*G-2):=by
 obtain ⟨e,hi,hg⟩:=hs
 refine ⟨copyFive e,?_,?_⟩
 ·intro v w he
  apply (spread s 5).injective
  apply C3.FiveCopy.z171 next e hi Prod.snd z174
  simpa only [z175] using he
 ·intro v
  have h:=C3.FiveCopy.z172 next e e.injective Prod.snd z174 G hG hg
   (spread s 5 v)
  simpa only [z175] using h
def copySeven {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)):
  (Fin (7*s)×Fin 3)≃ Fin (3*(7*s)):=
 (spread s 7).trans ((Equiv.ofBijective (C3.SevenCopy.label e Prod.snd)
  (C3.SevenCopy.z14 e e.bijective Prod.snd)).trans
   (finCongr (Nat.mul_left_comm 7 3 s)))
def z176 {s:ℕ} (e:(Fin s×Fin 3)≃ Fin (3*s)) (v:Fin (7*s)×Fin 3):
  delta (copySeven e) v=
   ((C3.SevenCopy.label e Prod.snd (next (spread s 7 v).1,(spread s 7 v).2)).val:ℤ)-
    (C3.SevenCopy.label e Prod.snd (spread s 7 v)).val:=by
 change ((C3.SevenCopy.label e Prod.snd (spread s 7 (next v))).val:ℤ)-
  (C3.SevenCopy.label e Prod.snd (spread s 7 v)).val=_
 rw [z173]
def Source.seven {s G:ℕ} (hs:Source s G) (hG:1≤ G):Source (7*s) (7*G-3):=by
 obtain ⟨e,hi,hg⟩:=hs
 refine ⟨copySeven e,?_,?_⟩
 ·intro v w he
  apply (spread s 7).injective
  apply C3.SevenCopy.z171 next e hi Prod.snd z174
  simpa only [z176] using he
 ·intro v
  have h:=C3.SevenCopy.z172 next e e.injective Prod.snd z174 G hG hg
   (spread s 7 v)
  simpa only [z176] using h
end C3.TS
namespace C3.TS
def audit : ℕ→(ℕ→Bool)→Bool
 | 0,_=>true
 | n+1,f=>f n && audit n f
def audited {n i:ℕ} {f:ℕ→Bool} (h:audit n f=true) (hi:i<n):f i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
   rw [audit,Bool.and_eq_true] at h
   by_cases e:i=n
   · subst i; exact h.1
   · exact ih h.2 (by omega)
def read (w k:ℕ):ℕ:=(w >>> (7*k))%128
def pass (n g x y z:ℕ) (k:ℕ):Bool:=
 let a:=read x k
 let b:=read x (3*(k/3)+(k%3+1)%3)
 let d:=b+3*n-a
 (a<3*n) && (b<3*n) && (read y a==k) && (read z d==k) &&
 ((a≤b) || (b+g≤a))
def cert (n g x y z:ℕ) (h:audit (3*n) (pass n g x y z)=true):Source n g:=by
 let k:=fun v:Fin n×Fin 3=>3*v.1.val+v.2.val
 have hk (v:Fin n×Fin 3):k v<3*n:=by
   have h1:=v.1.isLt
   have h2:=v.2.isLt
   dsimp [k];omega
 have hi (v:Fin n×Fin 3):read x (k v)<3*n ∧ read y (read x (k v))=k v ∧
    read z (read x (k (next v))+3*n-read x (k v))=k v ∧
    (read x (k v)≤read x (k (next v))∨read x (k (next v))+g≤read x (k v)):=by
   have p:=audited h (hk v)
   simp only [pass,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at p
   have he:3*(k v/3)+(k v%3+1)%3=k (next v):=by
     have h2:=v.2.isLt
     simp only [k,next,Fin.val_add,Fin.val_one]
     omega
   rw [he] at p
   exact ⟨p.1.1.1.1,p.1.1.2,p.1.2,p.2⟩
 have ki:Injective k:=by
   intro v u e
   have h1:=v.2.isLt
   have h2:=u.2.isLt
   dsimp [k] at e
   exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
 let f:=fun v=> (⟨read x (k v),(hi v).1⟩:Fin (3*n))
 have hf:Bijective f:=by
   apply (Fintype.bijective_iff_injective_and_card f).mpr
   refine ⟨?_,by simp [Nat.mul_comm]⟩
   intro v u he
   have eq:read x (k v)=read x (k u):=congrArg Fin.val he
   exact ki ((hi v).2.1.symm.trans ((congrArg (read y) eq).trans (hi u).2.1))
 let e:=Equiv.ofBijective f hf
 refine ⟨e,?_,?_⟩
 · intro v u he
   apply ki
   rw [←(hi v).2.2.1,←(hi u).2.2.1]
   apply congrArg (read z)
   change (read x (k (next v)):ℤ)-read x (k v)=(read x (k (next u)):ℤ)-read x (k u) at he
   omega
 · intro v
   change 0≤(read x (k (next v)):ℤ)-read x (k v)∨(read x (k (next v)):ℤ)-read x (k v)≤-(g:ℤ)
   have ht:=(hi v).2.2.2
   omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z178:Source 2 1:=cert 2 1 0x205040c080 0x205040c080 0x18100002050400000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z179:Source 3 2:=cert 3 2 0x61004283041c200 0x70420281080c300 0x60000001080c0000e140080008000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z180:Source 4 4:=cert 4 4 0x141c0851200406042c203 0x42c3851410401000c486 0x30002240031410000000000710140021600000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z181:Source 5 5:=cert 5 5 0x2c481103818a0e086060a34200 0x281051c2068b0e101811218600 0x240011800206001c6830000000002c50510007000008000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z182:Source 6 7:=cert 6 7 0x7880624882201c28d181070b0228300 0x68b2214407080871014044861e30180 0x600000000314188001e042090e0000000000001c3440216442800000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z183:Source 7 8:=cert 7 8 0x101a04513043c7052230214120c9080c2c380 0x820145941c3498a0444384020c6090c3c900 0x3c000000090708304800c280930634000000000000008901c0828b00500080000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z184:Source 8 10:=cert 8 10 0x2820393220cb8a0a4870620341151610616023c480 0x2210417283898b04345050e400962a307862424180 0x18000000000048816121c00c0c0478d144ca8000000000000000001028e2e2c11410440000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z185:Source 9 11:=cert 9 11 0x5868728483171814a91083c50226400191604c091038d03 0x44052868897165880a1c08c930e34203305490f0030309 0x121038f2a4c3191848c0d2028b030000000000000000000020238b9a0a44a0b00000001000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z186:Source 10 13:=cert 10 13 0xe8c125c808303819c1e18b0a0864a02342c39526149110234d80 0xe94022c717344440d0e14219265811c1440d98124830f2a30180 0xc380c5062640a962460c8f1a24d87080000000000000000000000010134202911674b941c000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z187:Source 11 14:=cert 11 14 0x192020d0f067c88a365429c1a24b940e60b043c2c32018089920238e80 0x8342c0942e7500e2234b100a10c9f3808987146091e1e24a8c3618180 0x38a180ca93323cd9c0c7cf182c249101a1000000000000000000000000004048a00a5071a2e7458000000001000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z188:Source 12 16:=cert 12 16 0x383821f240d00f0c7898b464451a2820e8d126cc0544303992e08b150241080 0x2e2c09d40688a31c5040d0e14213327cb02388880a3054792126c6213c18180 0x283031858e103c88f923284d982a4c48f1a1c20000000000000000000000000000020250d110a384232e745a000000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z189:Source 13 17:=cert 13 17 0x708893a503202c290920a887883664397260918e167cd043c600a4200128d1855303 0x42882268ea01c2d1a62e34b0a287c122267128732402031e792182a84d8c0048486 0x8246100e64a920c7109b3c94fa2486050d263cb03000000000000000000000000000000041262e510232214d0e3a2c00000000001000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z190:Source 14 19:=cert 14 19 0x11181494a0540541a32e1120f0c78b0942445a92435310187ce08503839d3608d19024d380 0xa0b024531d40a4ba31c6840d0e142283e65125044cb10382890f2a9cc0c126d21e4218180 0xa0c0c9903830f214a59227307d1283664495243c687080000000000000000000000000000000000404d171ca4291105119d409858000000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z191:Source 15 20:=cert 15 20 0x262a2d4120e9cb884a642a32c34f980ca898e44702213a2920f18ac88940781ac2008d9a0251480 0x81c680a94cb1191405ca0b3a289960a1111c4a7d58232a06872060f0f54486244e6d0951218180 0x3891a0ca99504109236ad2a40c7d127547861c2c6098f141000000000000000000000000000000000000101405089d0ab0d0b2e991a91c0000000000001000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z192:Source 16 22:=cert 16 22 0x4e685ab301949b0aa8987505c7a43225614149890c42701af2a3919f089480d5c444224008f1d0259680 0x282c09d58994a35e687202220b87201421650b8fab440899c4a6450d42486185a6cf0948a938f2a18180 0x185031e4ca9c4a9c69956a911e5aa17243e6c4a12460b10181c20000000000000000000000000000000000000000808e466902f0a5c8882875329582c00000000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z193:Source 17 23:=cert 17 23 0xb8c884e7422a381531b0eb4a8952686ab30414161ec0a0e4a845ac22311a00cc498a48881b22408f9e025d780 0x2071a02c931440b119d5ea4b8b2228b100a1172b508989f04712991a1c99e36610922a312304e3d52d1218180 0xe24683324c7ad4aa8ab14e7ce300c895a148a170c3c6cc122c405040000000000000000000000000000000000000000020274ba046442a9282cd2f4cb190e000000000000001000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z194:Source 18 25:=cert 18 25 0x159c1cb0d875c782ad401981a10a0e8a5e6082928358962294f8364546352e2d3a308a890f684c4a648091210265980 0xa0b025cea946bd6326a390262220d07201422b32b92b462a01222670b1f1434da118ccf1524904a760a968f3018180 0x6140c7932c60e2a5a351283ec122762b9a3356492892a84f19364060708000000000000000000000000000000000000000000001011c81aa6467429a222191758a5794160000000000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z195:Source 19 26:=cert 19 26 0x2a363581d12b4e0f588022f3e1999e10d0c9052845323045b1718ad285624c72e2c493a40edca8b50981b828091a20269a80 0x81c740a65280bb5585192f34e118b2228c900a1112e56a1a316e0929f384c6872c48f246055b1b18859a71ea8c2d1218180 0x3891a0cc1c2c3d6a53ea89a14ea19b40cc55b76cc171b189111e325491014100000000000000000000000000000000000000000000000404a38648c8a00a5d30b34d57ac3aa4700000000000000001000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z196:Source 20 28:=cert 20 28 0x627c8334421a1e0ab900b6074335303d91a26b508d528c3b73225b1724ecd8e58901b82c315a708bca11745452a50093250271c80 0x342c094407563570a5daf1cc93172221187201421644dd2b174d170232a0fab384c50d4e6c63954612126024f3642b598f2a18180 0x185031e4ca99387d5a11ad99a85ad18245ce9b9e72c4c2512495164e88d90181c200000000000000000000000000000000000000000000000000202394a6768d91d0ab08882ebdc143481a8b000000000000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z197:Source 21 29:=cert 21 29 0xcd0106a747b73421b1c16b908c60904ba3c298a206b118d686c9bb3239c9822ad3064e943af5215c1528b550464a00be2c49e17007de82 0x2008540b0e9170d5da37c2d4af28c8726343498a2e64b2e4aa18bd04add3444dcf9c081c80f4218dbc727923066a96b62a6090c4e00483 0xe246042440f9c309cab756b5a22740d23054f5b3378a1cb15c78525426c9990c34b0f000000000000000000000000000000000000000000000000000080a62e8d93e2269daf3a38a3510814b8582c000000000000000000a00000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z198:Source 22 31:=cert 22 31 0x1ca516c4f9064907bc36299a318d9007688423d3a45b9c24e8f065c980b05215c1a28ecc137e6473550017ab12a93887c5caad580e0161a8a082 0x852e2d638349a09d52c8a2f6aedf20228c4072038f931a8a03a68097317a955a86e70b19141049b309d53c72541b37ed878c6090f2d0c01092 0x40c485164278c8f6eac61c5a9543f60919b1730173d6cd1e3a26a8aa70688f9b30406890e0000000000000000000000000000000000000000000000000000000209f0e76754916a6858840b11c164bcbb80a98a00000000000000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z199:Source 23 32:=cert 23 32 0x3a4449a231ee128b7c805394821aa60efcf0c787c9b24e3a11d2100d116e70a315419b2802f4d9660b02335a0dd982b10c82865c6ab52257ae0a86080 0xe16a40a664ecd2f2311c3e4675ac128b10170a10996107c39c56d1eb7810c13a5cc5422329469014607a15b092277ea84b078e433666781952430d80 0x50d240ca9b4aa0f1032c433374b9b2278aa18c72ddfbd6102134389d6ab129109f2660b0f0e1000000000000000000000000000000000000000000000000000000000082108d641226a22f0a80bbe6a98a3852c9d9d1600000000000000000001c00000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z200:Source 24 34:=cert 24 34 0x7c943bc4055e9e1edd08c74888c34c2dca71ae1214807c9bf5019b290908e0e88745335409a2c02d5785766cb315a2631a211cc925cac432600e0982e8e280 0x1c440a370982af591e0c42eedab27ca4d1d4020a07322c99c147d42b68de33104e9ec35d011252c4068406561305a31c8f7e919bc6c849098aa8c270c78d80 0x34310366021e449539212a97168115bc36cce33a56f5e3142d1cb07e9142d843cf9c1864a93141c1800000000000000000000000000000000000000000000000000000000000041322e2e2147615f355f0441a40a4ea61c463b8588c000000000000000000000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z201:Source 25 35:=cert 25 35 0x10518774948bf4e21ea616e54127c84737523dda22b0d0106aac4c03e5a21e18d16868474bb8580e31c1acd8048a68c36641649b2720c9478c40ca54097ae1492380 0x2088e0274ba9648e52c88ee08b6b1df2070517a6344c5190a1129f5c1dbbd870230292d1d3156a111c205869542a998c1ef22b06ce4da77e0d6c290909183c18480 0x12348123058e1e0c9142206c56ab0f0a4ba90fdb348701e468ae53bd606dbb33e2972a1e9508c2664a840000000000000000000000000000000000000000000000000000000000000010415abe711d6235e5d31a76520b21c808c4527650b0000000000000000000001000000 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z202:Source 26 37:=cert 26 37 0x1da2231530c8e9044256121a31cf150d7ca033d522dd2d24d938f8c84ac14059bae1520f947eb0140601661e2128e9770c40c4386192f12e5a039a6c9b5661e49a3296580 0x59d02682a68ebe514831162046edc3e9ad471752c840d0e44b1f20a1a2286f5bba6324146813172b4a70c93141019230a96a412ce59b60fde486c9c7c50ce4f421884a80 0xa185421c3218f214a4e10f5c9e33957024b679159c898c21ba7edd13d967d89b68b522a5024b181a48807060000000000000000000000000000000000000000000000000000000000000000010164d48cd58514887c157b8349a08e2eee50b40751c48e00000000000000000000000000 (by decide +kernel)
end C3.TS
namespace C3.FiveCopy
variable {V:Type*} {N:ℕ}
def z203 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (P:ℕ) (hP:1≤ P)
  (hp:∀v,((f (next v)).val:ℤ)-(f v).val≤0∨
   (P:ℤ)≤((f (next v)).val:ℤ)-(f v).val):
  ∀x:V×Fin 5,
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤0∨
   ((5*P-2:ℕ):ℤ)≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val:=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((5*P-2:ℕ):ℤ)=5*(P:ℤ)-2:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hp v with hp|hp
 ·left;omega
 ·right;omega
end C3.FiveCopy
namespace C3.SevenCopy
variable {V:Type*} {N:ℕ}
def z203 (next:V→ V) (f:V→ Fin N) (hf:Injective f)
  (color:V→ Fin 3) (hc:∀v,color v≠color (next v))
  (P:ℕ) (hP:1≤ P)
  (hp:∀v,((f (next v)).val:ℤ)-(f v).val≤0∨
   (P:ℤ)≤((f (next v)).val:ℤ)-(f v).val):
  ∀x:V×Fin 7,
   ((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val≤0∨
   ((7*P-3:ℕ):ℤ)≤((label f color (next x.1,x.2)).val:ℤ)-(label f color x).val:=by
 rintro ⟨v,i⟩
 have hb:=z168 (color v) (color (next v)) (hc v) i
 have hn:((f (next v)).val:ℤ)-(f v).val≠0:=by
  intro he
  have hfv:f (next v)=f v:=Fin.ext (by omega)
  have hv:next v=v:=hf hfv
  exact hc v (congrArg color hv.symm)
 have hnat:((7*P-3:ℕ):ℤ)=7*(P:ℤ)-3:=by omega
 simp only [label,Int.natCast_add,Int.natCast_mul]
 rw [hnat]
 rcases hp v with hp|hp
 ·left;omega
 ·right;omega
end C3.SevenCopy
namespace C3.TS
def Y4 (s P G:ℕ):Prop:=
 ∃e:(Fin s×Fin 3)≃ Fin (3*s),Injective (delta e)∧
  (∀v,delta e v≤0∨(P:ℤ)≤ delta e v)∧
  (∀v,0≤ delta e v∨delta e v≤-(G:ℤ))
def Y4.Y20 {s G:ℕ} (hs:Source s G):Y4 s 1 G:=by
 obtain ⟨e,hi,hg⟩:=hs
 exact ⟨e,hi,by intro v;omega,hg⟩
def Y4.five {s P G:ℕ} (hs:Y4 s P G) (hP:1≤ P) (hG:1≤ G):
  Y4 (5*s) (5*P-2) (5*G-2):=by
 obtain ⟨e,hi,hp,hg⟩:=hs
 refine ⟨copyFive e,?_,?_,?_⟩
 ·intro v w he
  apply (spread s 5).injective
  apply C3.FiveCopy.z171 next e hi Prod.snd z174
  simpa only [z175] using he
 ·intro v
  have h:=C3.FiveCopy.z203 next e e.injective Prod.snd z174 P hP hp (spread s 5 v)
  simpa only [z175] using h
 ·intro v
  have h:=C3.FiveCopy.z172 next e e.injective Prod.snd z174 G hG hg (spread s 5 v)
  simpa only [z175] using h
def Y4.seven {s P G:ℕ} (hs:Y4 s P G) (hP:1≤ P) (hG:1≤ G):
  Y4 (7*s) (7*P-3) (7*G-3):=by
 obtain ⟨e,hi,hp,hg⟩:=hs
 refine ⟨copySeven e,?_,?_,?_⟩
 ·intro v w he
  apply (spread s 7).injective
  apply C3.SevenCopy.z171 next e hi Prod.snd z174
  simpa only [z176] using he
 ·intro v
  have h:=C3.SevenCopy.z203 next e e.injective Prod.snd z174 P hP hp (spread s 7 v)
  simpa only [z176] using h
 ·intro v
  have h:=C3.SevenCopy.z172 next e e.injective Prod.snd z174 G hG hg (spread s 7 v)
  simpa only [z176] using h
end C3.TS
namespace C3.TC
def baseSize (i:Fin 27):ℕ:=
 if i.val<25 then i.val+2 else if i.val=25 then 32 else 38
def baseGap (i:Fin 27):ℕ:=
 ![1,2,4,5,7,8,10,11,13,14,16,17,19,20,22,23,25,26,28,29,31,32,34,35,37,34,38] i
inductive Code
 | base (i:Fin 27)
 | five (c:Code)
 | seven (c:Code)
def Code.size:Code→ℕ
 | .base i=>baseSize i
 | .five c=>5*c.size
 | .seven c=>7*c.size
def Code.pgap:Code→ℕ
 | .base _=>1
 | .five c=>5*c.pgap-2
 | .seven c=>7*c.pgap-3
def Code.ngap:Code→ℕ
 | .base i=>baseGap i
 | .five c=>5*c.ngap-2
 | .seven c=>7*c.ngap-3
def Code.geometry (c:Code):
  2≤ c.size∧1≤ c.pgap∧1≤ c.ngap∧2*c.pgap≤3*c.size∧2*c.ngap≤3*c.size:=by
 induction c with
 | base i=>fin_cases i <;> decide
 | five c ih=>simp only [Code.size,Code.pgap,Code.ngap];omega
 | seven c ih=>simp only [Code.size,Code.pgap,Code.ngap];omega
def BasesRealized:Prop:=∀i:Fin 27,C3.TS.Y4 (baseSize i) 1 (baseGap i)
def Code.sound (hb:BasesRealized) (c:Code):
  C3.TS.Y4 c.size c.pgap c.ngap:=by
 induction c with
 | base i=>exact hb i
 | five c ih=>exact ih.five c.geometry.2.1 c.geometry.2.2.1
 | seven c ih=>exact ih.seven c.geometry.2.1 c.geometry.2.2.1
end C3.TC
namespace C3.FC
def finiteSize (i:Fin 22):ℕ:=(if i.val < 11 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 3 else (if i.val < 4 then 4 else 5))) else (if i.val < 8 then (if i.val < 6 then 6 else (if i.val < 7 then 7 else 8)) else (if i.val < 9 then 9 else (if i.val < 10 then 10 else 11)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then 13 else 15) else (if i.val < 14 then 19 else (if i.val < 15 then 26 else 29))) else (if i.val < 19 then (if i.val < 17 then 30 else (if i.val < 18 then 33 else 36)) else (if i.val < 20 then 38 else (if i.val < 21 then 42 else 50)))))
def finitePositive (i:Fin 22):ℕ:=(if i.val < 11 then (if i.val < 5 then (if i.val < 2 then (if i.val < 1 then 1 else 2) else (if i.val < 3 then 2 else (if i.val < 4 then 3 else 4))) else (if i.val < 8 then (if i.val < 6 then 4 else (if i.val < 7 then 5 else 6)) else (if i.val < 9 then 7 else 8))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then 10 else 11) else (if i.val < 14 then 14 else (if i.val < 15 then 17 else 19))) else (if i.val < 19 then (if i.val < 17 then 20 else (if i.val < 18 then 22 else 25)) else (if i.val < 20 then 25 else (if i.val < 21 then 28 else 33)))))
def finiteNegative (i:Fin 22):ℕ:=(if i.val < 11 then (if i.val < 5 then (if i.val < 2 then 2 else (if i.val < 3 then 2 else (if i.val < 4 then 3 else 4))) else (if i.val < 8 then (if i.val < 6 then 4 else (if i.val < 7 then 5 else 6)) else (if i.val < 9 then 7 else (if i.val < 10 then 6 else 8)))) else (if i.val < 16 then (if i.val < 13 then (if i.val < 12 then 10 else 11) else (if i.val < 14 then 14 else (if i.val < 15 then 18 else 19))) else (if i.val < 19 then (if i.val < 17 then 20 else (if i.val < 18 then 22 else 24)) else (if i.val < 20 then 25 else (if i.val < 21 then 28 else 33)))))
inductive Code
 | finite (i:Fin 22)
 | uniform (k:ℕ)
def Code.size:Code→ℕ
 | .finite i=>finiteSize i
 | .uniform k=>12*k+24
def Code.pgap:Code→ℕ
 | .finite i=>finitePositive i
 | .uniform k=>8*k+16
def Code.ngap:Code→ℕ
 | .finite i=>finiteNegative i
 | .uniform k=>8*k+16
def Code.geometry (c:Code):1≤ c.size∧1≤ c.pgap∧1≤ c.ngap∧2*c.pgap≤5*c.size∧2*c.ngap≤5*c.size:=by
 cases c with
 | finite i=>fin_cases i <;> decide
 | uniform k=>simp only[Code.size,Code.pgap,Code.ngap];omega
end C3.FC
namespace C3.CT
open C3.G C3.B
def Y12 : ℕ → (ℕ → Bool) → Bool
 | 0,_=>true
 | n+1,test=>test n && Y12 n test
def z204 {n:ℕ} {test:ℕ→ Bool} (h:Y12 n test=true)
  (i:ℕ) (hi:i< n):test i=true:=by
 induction n with
 | zero=>omega
 | succ n ih=>
   rw [Y12,Bool.and_eq_true] at h
   rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
   ·exact ih h.2 hlt
   ·exact h.1
structure Data (q N R P Q:ℕ) where
 len:ℕ→ℕ
 label:ℕ→ Fin N
 inverseLabel:ℕ→ℕ
 inverseDelta:ℕ→ℕ
 phase:Bool
 zeroDelta:ℤ
namespace Data
variable {q N R P Q:ℕ}
def lengths (c:Data q N R P Q) (i:Fin q):ℕ:=c.len i.val
def key (c:Data q N R P Q) (v:Vert c.lengths):ℕ:=5*v.1.val+v.2.val
def seed (c:Data q N R P Q) (v:Vert c.lengths):Fin N:=c.label (c.key v)
def rawDelta (c:Data q N R P Q) (i j:ℕ):ℤ:=
 ((c.label (5*i+(if j+1< c.len i then j+1 else 0))).val:ℤ)-(c.label (5*i+j)).val
def Point (c:Data q N R P Q) (i j:ℕ):Prop:=
 c.inverseLabel (c.label (5*i+j)).val=5*i+j∧
 c.inverseDelta (c.rawDelta i j+N).toNat=5*i+j∧
 (c.rawDelta i j≤0∨(P:ℤ)≤ c.rawDelta i j)∧
 (0≤ c.rawDelta i j∨c.rawDelta i j≤-(Q:ℤ))∧
 ((i< R∧j=0)∨if c.phase then
  -(N:ℤ)+R< c.rawDelta i j∧c.rawDelta i j<(N:ℤ)-R
  else c.rawDelta i j<(N:ℤ)-R)∧
 (c.phase=true→((c.label (5*i+j)).val=0→ c.rawDelta i j=c.zeroDelta)∧
  ((c.label (5*i+j)).val≠0→ c.rawDelta i j< c.zeroDelta))
instance pointDecidable (c:Data q N R P Q) (i j:ℕ):Decidable (c.Point i j):=by
 unfold Point
 infer_instance
def ok (c:Data q N R P Q) (i j:ℕ):Bool:=
 let k:=5*i+j
 let a:=(c.label k).val
 let b:=(c.label (5*i+(if j+1<c.len i then j+1 else 0))).val
 let d:=b+N-a
 (c.inverseLabel a == k) && (c.inverseDelta d == k) &&
 ((d≤N) || (N+P≤d)) && ((N≤d) || (d+Q≤N)) &&
 ((i<R && j==0) || ((!(c.phase) || R<d) && d+R<2*N)) &&
 (!(c.phase) || if a==0 then (b:ℤ)-a==c.zeroDelta else (b:ℤ)-a<c.zeroDelta)

def checkedPoint (c:Data q N R P Q) (i j:ℕ) (h:c.ok i j=true):c.Point i j:=by
  let a:=(c.label (5*i+j)).val
  let b:=(c.label (5*i+(if j+1<c.len i then j+1 else 0))).val
  let d:=b+N-a
  have ha:a<N:=(c.label _).isLt
  have hd:(d:ℤ)=(b:ℤ)+N-a:=by dsimp [d];omega
  have hd':(c.rawDelta i j+N).toNat=d:=by
    change ((b:ℤ)-a+N).toNat=d
    omega
  change ((c.inverseLabel a == 5*i+j) && (c.inverseDelta d == 5*i+j) &&
    ((d≤N) || (N+P≤d)) && ((N≤d) || (d+Q≤N)) &&
    ((i<R && j==0) || ((!(c.phase) || R<d) && d+R<2*N)) &&
    (!(c.phase) || if a==0 then (b:ℤ)-a==c.zeroDelta else (b:ℤ)-a<c.zeroDelta)) = true at h
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hx,hy⟩,hp⟩,hq⟩,hr⟩,hh⟩
  refine ⟨hx,by rw [hd']; exact hy,?_,?_,?_,?_⟩
  · change (b:ℤ)-a≤0∨(P:ℤ)≤(b:ℤ)-a
    omega
  · change 0≤(b:ℤ)-a∨(b:ℤ)-a≤-(Q:ℤ)
    omega
  · change (i<R∧j=0)∨if c.phase then
      -(N:ℤ)+R<(b:ℤ)-a∧(b:ℤ)-a<(N:ℤ)-R else (b:ℤ)-a<(N:ℤ)-R
    cases hc:c.phase <;> simp [hc] at hr ⊢ <;> omega
  · intro hc
    change (a=0→(b:ℤ)-a=c.zeroDelta)∧(a≠0→(b:ℤ)-a<c.zeroDelta)
    by_cases hz:a=0 <;> simp [hc,hz] at hh ⊢ <;> exact hh
def countLen (f:ℕ→ℕ):ℕ→ℕ
 | 0=>0
 | n+1=> countLen f n+f n
def countLen_eq (f:ℕ→ℕ) (n:ℕ):countLen f n=∑i:Fin n,f i.val:=by
 induction n with
 | zero=>simp [countLen]
 | succ n ih=>simp only [countLen,Fin.sum_univ_castSucc,ih,Fin.val_castSucc,Fin.val_last]
def valid (c:Data q N R P Q):Bool:=
 decide (R≤ q∧2*R+2≤ N∧countLen c.len q=N) &&
 (Y12 q (fun i=>decide (2≤ c.len i∧c.len i≤5) &&
   Y12 (c.len i) (fun j=>c.ok i j)) &&
  Y12 R (fun i=>if c.phase then
   decide ((c.label (5*i)).val=N-1-i∧(c.label (5*i+1)).val=i)
   else decide ((c.label (5*i)).val=i+1∧(c.label (5*i+1)).val=N-1-i)))
def global {c:Data q N R P Q} (h:c.valid=true):
  R≤ q∧2*R+2≤ N∧(∑i:Fin q,c.len i.val)=N:=by
 have hh:=h
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq,countLen_eq] at hh
 exact hh.1
def rows {c:Data q N R P Q} (h:c.valid=true) (i:ℕ) (hi:i< q):
  2≤ c.len i∧c.len i≤5∧Y12 (c.len i) (fun j=>c.ok i j)=true:=by
 have hh:=h
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
 have hr:=z204 hh.2.1 i hi
 simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using hr
def point {c:Data q N R P Q} (h:c.valid=true) (i j:ℕ) (hi:i< q) (hj:j< c.len i):
  c.Point i j:=by
 have hh:=z204 (rows h i hi).2.2 j hj
 exact c.checkedPoint i j hh
def z205 {c:Data q N R P Q} (h:c.valid=true) (i:ℕ) (hi:i< R):
  if c.phase then (c.label (5*i)).val=N-1-i∧(c.label (5*i+1)).val=i
  else (c.label (5*i)).val=i+1∧(c.label (5*i+1)).val=N-1-i:=by
 have hh:=h
 simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hh
 have hp:=z204 hh.2.2 i hi
 split_ifs at hp ⊢ <;> simpa only [decide_eq_true_eq] using hp
def z206 {c:Data q N R P Q} (h:c.valid=true):Injective c.key:=by
 rintro ⟨i,j⟩ ⟨k,l⟩ he
 have hj:=j.isLt
 have hl:=l.isLt
 change j.val< c.len i.val at hj
 change l.val< c.len k.val at hl
 have hb:=(rows h i.val i.isLt).2.1
 have hc:=(rows h k.val k.isLt).2.1
 have hik:i=k:=Fin.ext (by change 5*i.val+j.val=5*k.val+l.val at he;omega)
 subst k
 have hjl:j=l:=Fin.ext (by change 5*i.val+j.val=5*i.val+l.val at he;omega)
 subst l
 rfl
def z158 {c:Data q N R P Q} (h:c.valid=true):Injective c.seed:=by
 intro v w he
 have hv:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).1
 have hw:=(point h w.1.val w.2.val w.1.isLt w.2.isLt).1
 have hh:=congrArg c.inverseLabel (congrArg Fin.val he)
 change c.inverseLabel (c.label (5*v.1.val+v.2.val)).val=
  c.inverseLabel (c.label (5*w.1.val+w.2.val)).val at hh
 rw [hv,hw] at hh
 exact z206 h hh
def equiv (c:Data q N R P Q) (h:c.valid=true):Vert c.lengths≃ Fin N:=
 Equiv.ofBijective c.seed ((Fintype.bijective_iff_injective_and_card c.seed).mpr
  ⟨z158 h,by
   simp only [Vert,Fintype.card_sigma,Fintype.card_fin]
   exact (global h).2.2⟩)
def z207 (c:Data q N R P Q) (h:c.valid=true) (v:Vert c.lengths):
 diff (c.equiv h) v=c.rawDelta v.1.val v.2.val:=rfl
def z208 {c:Data q N R P Q} (h:c.valid=true):
  Injective (diff (c.equiv h)):=by
 intro v w he
 have hv:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.1
 have hw:=(point h w.1.val w.2.val w.1.isLt w.2.isLt).2.1
 have hh:=congrArg (fun d:ℤ=>c.inverseDelta (d+N).toNat) he
 rw [z207,z207,hv,hw] at hh
 exact z206 h hh
def Y39 {c:Data q N R P Q} (h:c.valid=true):Y1 P (diff (c.equiv h)):=by
 intro v
 exact (point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.1
def Y40 {c:Data q N R P Q} (h:c.valid=true):Y0 Q (diff (c.equiv h)):=by
 intro v
 exact (point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.1
def stateA (c:Data q N R P Q) (h:c.valid=true) (ha:c.phase=false):
  Y37 c.lengths N R where
 hL:=by intro i;exact (rows h i.val i.isLt).1
 active:=(global h).1
 room:=(global h).2.1
 f:=c.equiv h
 inj:=z208 h
 ports:=by
  intro i
  have hp:=z205 h i.val i.isLt
  rw [ha] at hp
  exact hp
 bound:=by
  intro v hv
  have hp:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.2.1
  rw [ha] at hp
  exact hp.resolve_left hv
def stateB (c:Data q N R P Q) (h:c.valid=true) (hb:c.phase=true):
  Y38 c.lengths N R where
 hL:=by intro i;exact (rows h i.val i.isLt).1
 active:=(global h).1
 room:=(global h).2.1
 f:=c.equiv h
 inj:=z208 h
 ports:=by
  intro i
  have hp:=z205 h i.val i.isLt
  rw [hb] at hp
  exact hp
 bound:=by
  intro v hv
  have hp:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.2.1
  rw [hb] at hp
  exact hp.resolve_left hv
 maximum:=by
  intro v w hw hv
  have hvm:=(point h v.1.val v.2.val v.1.isLt v.2.isLt).2.2.2.2.2 hb
  have hwm:=(point h w.1.val w.2.val w.1.isLt w.2.isLt).2.2.2.2.2 hb
  have h1:=hvm.2 hv
  have h2:=hwm.1 hw
  rw [z207,z207]
  omega
end Data
end C3.CT
namespace C3.C.M3m1e0
open C3.CT C3.B C3.G
def data:Data 3 11 1 1 1 where
 len:=fun n=>(if n < 1 then 5 else 3)
 label:=fun n=>⟨(readByte 0x108050000060403020709000a n)%11,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x20b03070a0605040c01 n
 inverseDelta:=fun n=>readByte 0x1040000000c0a0605000002070003000b00000000 n
 phase:=true
 zeroDelta:=9
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 11 1:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M3m1e0
namespace C3.C.M3m1e1
open C3.CT C3.B C3.G
def data:Data 4 15 1 1 1 where
 len:=fun n=>(if n < 2 then (if n < 1 then 5 else 3) else (if n < 3 then 3 else 4))
 label:=fun n=>⟨(readByte 0xc0b0108000005070200000a040906030d000e n)%15,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x2121107050f0b040c06030a1001 n
 inverseDelta:=fun n=>readByte 0x1000010000400060a0003001100070b0c1205000f0000020000000000 n
 phase:=true
 zeroDelta:=13
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 15 1:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M3m1e1
namespace C3.C.M5m2e0
open C3.CT C3.B C3.G
def data:Data 5 19 2 1 1 where
 len:=fun n=>(if n < 2 then 5 else 3)
 label:=fun n=>⟨(readByte 0x50f0200000c030b0000080e0a090d0601110704100012 n)%19,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x502150b08110f0a090c0407160310140601 n
 inverseDelta:=fun n=>readByte 0x100001400040010090700060a030c000011001608000b000f0015000200000005000000 n
 phase:=true
 zeroDelta:=16
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 19 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M5m2e0
namespace C3.C.M5m2e1
open C3.CT C3.B C3.G
def data:Data 6 23 2 1 1 where
 len:=fun n=>(if n < 3 then (if n < 1 then 5 else (if n < 2 then 5 else 3)) else (if n < 4 then 3 else (if n < 5 then 3 else 4)))
 label:=fun n=>⟨(readByte 0x8040d0e00001311050000030a10000009020c0b0f0601150712140016 n)%23,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x5021603150f08191a0a09100c1c0407141b110b0601 n
 inverseDelta:=fun n=>readByte 0x10000000004001114000907000b1c061b0c15000019020008000f10001a0a03000016000000000005000000 n
 phase:=true
 zeroDelta:=20
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 23 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M5m2e1
namespace C3.C.M6m2e1
open C3.CT C3.B C3.G
def data:Data 7 26 2 1 1 where
 len:=fun n=>(if n < 3 then (if n < 1 then 5 else (if n < 2 then 5 else 3)) else (if n < 5 then 3 else (if n < 6 then 3 else 4)))
 label:=fun n=>⟨(readByte 0x70815120000060c130000140a05000002100e00000b04030f11160118090d170019 n)%26,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x502071f16191e0810090f031a0c150420211b140b0a110601 n
 inverseDelta:=fun n=>readByte 0x10006000000000400001b11211509000b0014001e0f0a0020080003071a190c000200001f10160000000000000005000000 n
 phase:=true
 zeroDelta:=23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 26 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M6m2e1
namespace C3.C.M6m3e0
open C3.CT C3.B C3.G
def data:Data 6 24 3 1 1 where
 len:=fun n=>(if n < 3 then 5 else 3)
 label:=fun n=>⟨(readByte 0x8131000000d0f0900000c120e050407021503110a0116060b140017 n)%24,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a021a100819150f16110307141b0c040e0d090b0601 n
 inverseDelta:=fun n=>readByte 0x10900040e000000000000061b07140b0f19110d0000150c160310000002001a000008000000000a0005000000 n
 phase:=true
 zeroDelta:=20
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 24 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M6m3e0
namespace C3.C.M6m3e1
open C3.CT C3.B C3.G
def data:Data 7 28 3 1 1 where
 len:=fun n=>(if n < 3 then 5 else (if n < 5 then 3 else (if n < 6 then 3 else 4)))
 label:=fun n=>⟨(readByte 0x71704120000050d11000009130c00000a08030f141002190b160e011a061518001b n)%28,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a022008030d151e190c0e071a140911161021041b1f0f0b0601 n
 inverseDelta:=fun n=>readByte 0x1000004001f000000090b061b210e000714000f0c16100000000002190d00111a00150800001e03200000000000000a0005000000 n
 phase:=true
 zeroDelta:=24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 28 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M6m3e1
namespace C3.C.M7m2e1
open C3.CT C3.B C3.G
def data:Data 8 29 2 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else 3) else (if n < 6 then 3 else (if n < 7 then 3 else 4)))
 label:=fun n=>⟨(readByte 0x121503110000050c0e0000100d070000130b1800000902140000061716190a0f011b08041a001c n)%29,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50209140b0a250f1626231b071e1a1f15081104190c200324100601 n
 inverseDelta:=fun n=>readByte 0x10000000000040024000c0806000011002015101916031a090a00261e250007001f001b000000142300000b0f0000000200000005000000 n
 phase:=true
 zeroDelta:=26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 29 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M7m2e1
namespace C3.C.M7m3e0
open C3.CT C3.B C3.G
def data:Data 7 27 3 1 1 where
 len:=fun n=>(if n < 3 then 5 else 3)
 label:=fun n=>⟨(readByte 0xc1605000013090300000b0a0d00000f100704080e02181106140119151217001a n)%27,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a021f04071b030910110c142016151a0d0f081e0e190b0601 n
 inverseDelta:=fun n=>readByte 0x100000e06001e000000000b081a0f0900190400031615001000140d020c2011001f00000007001b00000000000a0005000000 n
 phase:=true
 zeroDelta:=23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 27 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M7m3e0
namespace C3.C.M7m3e1
open C3.CT C3.B C3.G
def data:Data 8 31 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 6 then 3 else (if n < 7 then 3 else 4)))
 label:=fun n=>⟨(readByte 0x70315060000171a11000019080f000005140d000010120c0a0916021c04180b011d0e131b001e n)%31,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a021f1b08200c241503101e111904140f070e0d1a26231609250b0601 n
 inverseDelta:=fun n=>readByte 0x10009000000000b000e1a042300070000061e16140f002500000d0026101f1103201902001b00000c0015000024000800000000000a0005000000 n
 phase:=true
 zeroDelta:=27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 31 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M7m3e1
namespace C3.C.M8m2e1
open C3.CT C3.B C3.G
def data:Data 9 32 2 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else 3) else (if n < 6 then 3 else (if n < 7 then 3 else (if n < 8 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x15171b0c000009051c000006180d0000120f1400000e19040000030a0b000010130211071a011e16081d001f n)%32,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x502232907151f2a042b190b1b090c1a161e280f10250308202414110a0601 n
 inverseDelta:=fun n=>readByte 0x100000006000000140025000a00280309001e080411200000241a1b00000f2a0b29190010002b161500000c0000001f0700020023000000000005000000 n
 phase:=true
 zeroDelta:=29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 32 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m2e1
namespace C3.C.M8m3e0
open C3.CT C3.B C3.G
def data:Data 8 30 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else 3)
 label:=fun n=>⟨(readByte 0x1004110000180e030000090c12000014190b00000a070f131708021b051516011c0d061a001d n)%30,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0215200d0708160e1923250f1f041a14111b0c100309241e0b0601 n
 inverseDelta:=fun n=>readByte 0x1000009000600000000040c1400241e1f1b0e030b11001000250007001a0d1519000f160000002300000800000002200000000a0005000000 n
 phase:=true
 zeroDelta:=26
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 30 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m3e0
namespace C3.C.M8m3e1
open C3.CT C3.B C3.G
def data:Data 9 34 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 6 then 3 else (if n < 7 then 3 else (if n < 8 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x814071a0000130e0a00001c101d000016060c00001912150000170405031b18021f09110b01200d0f1e0021 n)%34,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a021e200d28160c111b142a2515081f032404190723092b291a0f100e0b0601 n
 inverseDelta:=fun n=>readByte 0x1000e00000000090b0004102b001a0000291f00060000150724230c0020000f03141600190008251b002a1e000200001128000000000d000000000a0005000000 n
 phase:=true
 zeroDelta:=30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 34 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m3e1
namespace C3.C.M8m4e1
open C3.CT C3.B C3.G
def data:Data 9 36 4 1 1 where
 len:=fun n=>(if n < 4 then 5 else (if n < 6 then 3 else (if n < 7 then 3 else (if n < 8 then 3 else 4))))
 label:=fun n=>⟨(readByte 0xa181b1a000014160e00001e0d08000004131d00001217050c100703200b09110221151c190122060f1f0023 n)%36,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f022019082928072a152409251a160c1203231f130e2b0d1e1104141b100b0601 n
 inverseDelta:=fun n=>readByte 0x100040000001b06000e001300141f2b0b0009000000112300001e10070d2800002429121525080c03190000162a1a020000000000200000000000000f000a0005000000 n
 phase:=true
 zeroDelta:=31
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 36 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M8m4e1
namespace C3.C.M9m2e1
open C3.CT C3.B C3.G
def data:Data 10 35 2 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else 3) else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x30c1b1e00000f0b1500001a041c000013181f00000d061200001d0809000011071400001605170e191001210a02200022 n)%35,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x5021e2d16232e25081f0a0c280f201911072a091b2f29041415101a0b2430030601 n
 inverseDelta:=fun n=>readByte 0x100000000300000040024150009000b0006000020001007031a2a1b2911250c0014002d001f001e002f2808190f002e00000a0016000000230000000000020005000000 n
 phase:=true
 zeroDelta:=32
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 35 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m2e1
namespace C3.C.M9m3e0
open C3.CT C3.B C3.G
def data:Data 9 33 3 1 1 where
 len:=fun n=>(if n < 4 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else 3)
 label:=fun n=>⟨(readByte 0xc10130000170b0d00001914050000061c070000081b11000018120f0e0315021e04091a011f0a161d0020 n)%33,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a021a1507201125030c1f281014290f0e232a24040816191b1e090d0b0601 n
 inverseDelta:=fun n=>readByte 0x10009000600000419000b00000e1e0000240d1416002a101f000f001b0000232829080002001125000300000000070c1520001a00000000000a0005000000 n
 phase:=true
 zeroDelta:=29
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 33 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m3e0
namespace C3.C.M9m3e1
open C3.CT C3.B C3.G
def data:Data 10 37 3 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x1b060c1600000f101400001e1c03000018091f00001a110d0000130b1d000017070e150a19022212200401230508210024 n)%37,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a02081e251424301b0c20112d0e2816091a292a0f192e150d1f03102f0407230b0601 n
 inverseDelta:=fun n=>readByte 0x10004000007000023000b002f00000009101f000e000d161a1520002a190624000029000328302e0f00112d00001b080c0000140000001e0000020025000000000a0005000000 n
 phase:=true
 zeroDelta:=33
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 37 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m3e1
namespace C3.C.M9m4e0
open C3.CT C3.B C3.G
def data:Data 9 35 4 1 1 where
 len:=fun n=>(if n < 4 then 5 else 3)
 label:=fun n=>⟨(readByte 0x181d05000016121500000f170d00000e0b0a00001a1304140819031f0c061b0220111c09012107101e0022 n)%35,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f0229080c16112a1f25231315240903201b1e0e1a190712040d2814100b0601 n
 inverseDelta:=fun n=>readByte 0x1000004000b280010000e0700000914000012131e0006150d00241a0019002520231b2900001f030008000002000011002a000c1600000000000f000a0005000000 n
 phase:=true
 zeroDelta:=30
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 35 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m4e0
namespace C3.C.M9m4e1
open C3.CT C3.B C3.G
def data:Data 10 39 4 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else (if n < 4 then 5 else 3))) else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x41e120f0000171b0b0000180e0700001f080a0000051c0d00001306151016200323091d140224111a190125210c220026 n)%39,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f020411202f0d1a290807252a12140c162e09132d241903281e0e1f23151b30100b0601 n
 inverseDelta:=fun n=>readByte 0x10000000010000e0000061f000309130b00281900152e30240c1b230004002d160700001e0029001200000811002a000014002500000d20021a00002f00000000000f000a0005000000 n
 phase:=true
 zeroDelta:=34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 39 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m4e1
namespace C3.C.M9m5e1
open C3.CT C3.B C3.G
def data:Data 10 41 5 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 7 then 3 else (if n < 8 then 3 else (if n < 9 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x220d1719000010091c000018131a000015160500001b1e07200e1d042408141f03250c120f0226110b210127060a230028 n)%41,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f1402300718111a16281b232d252e1f2012240d092a0c172f0e0803291319041e15100b0601 n
 inverseDelta:=fun n=>readByte 0x104000600001310000e150019092f0000171e0000000b2a00000000290824180c2500001f2d1a03000d2300302e1112000016200000281b000700000200000000000014000f000a0005000000 n
 phase:=true
 zeroDelta:=35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 41 5:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M9m5e1
namespace C3.C.M10m2e1
open C3.CT C3.B C3.G
def data:Data 11 38 2 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else 3) else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x20c1e0d00001a0b1800000a03060000220e1c000007161300000f1f0800002005210000141209000019151017111d0124041b230025 n)%38,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x5022514161a330723032f0c2d091f0b111e10080a1b2432342e2a0f192028150429350601 n
 inverseDelta:=fun n=>readByte 0x1000400000000061500000019000024000032002e00092035000f0029080a0b1e101600002f282a00251b020c3411072d231f1a00330000000003000000001400000000000005000000 n
 phase:=true
 zeroDelta:=35
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 38 2:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m2e1
namespace C3.C.M10m3e1
open C3.CT C3.B C3.G
def data:Data 11 40 3 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else 3)) else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x80a130f0000061c170000071f04000015122000000b1e1100001b221000001d090e000005231a16140c0225030d2101261918240027 n)%40,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a02101a0723291f162e1b0f04032d0e250d33241e193214080c203415352a2f1128090b0601 n
 inverseDelta:=fun n=>readByte 0x10900000600000000280000000000111500192f000e041e00250b0f0c35202d32240d030000342a0014001a0033081b020023160000001f07002e0029000000000010000000000a0005000000 n
 phase:=true
 zeroDelta:=36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 40 3:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m3e1
namespace C3.C.M10m4e1
open C3.CT C3.B C3.G
def data:Data 11 42 4 1 1 where
 len:=fun n=>(if n < 5 then (if n < 2 then 5 else (if n < 3 then 5 else (if n < 4 then 5 else 3))) else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x1f2022150000120b1e00001a1d2300000519210000140a0400001b16060000240d18110f1c0326070e130227100c0901281708250029 n)%42,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f021628332334352d29111b2a2414041a32200c2f1309120d15082e1f07030e19251e100b0601 n
 inverseDelta:=fun n=>readByte 0x1000000000e00000025000010091500130000040b190300322f001f2a062e1e1a0807120000343329000c280d23003514161100002000002d241b000000000000000200000000000f000a0005000000 n
 phase:=true
 zeroDelta:=37
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 42 4:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m4e1
namespace C3.C.M10m5e0
open C3.CT C3.B C3.G
def data:Data 10 40 5 1 1 where
 len:=fun n=>(if n < 5 then 5 else 3)
 label:=fun n=>⟨(readByte 0x1906170000181b1100000f090e0000211c130000201d100b141a0423071e0503240a16120225151f0801260d0c220027 n)%40,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f1402201b08121a1f29162f2a2d0d09171e0c281925230403180e2407132e1115100b0601 n
 inverseDelta:=fun n=>readByte 0x10000000013000e041118071500002e00090b0000190000281e0006241f0c1a100300252f290023162a001708000d0020001b2d0000000002120000000000000014000f000a0005000000 n
 phase:=true
 zeroDelta:=34
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 40 5:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m5e0
namespace C3.C.M10m5e1
open C3.CT C3.B C3.G
def data:Data 11 44 5 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 8 then 3 else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x200b121300000e0810000023150d00001c211a00000a091d0000071925160c1f04271114240328060f1e0229052217012a1b1826002b n)%44,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f140219112a082435160c1e2504231a03071829123233132d0d2f281734201f2e1b0e0915100b0601 n
 inverseDelta:=fun n=>readByte 0x109000e001000001b000b1500000013063400200018040029000007170028232e0000032f1f00322512002400332d0d00001935020c11001a161e002a00000000000008000000000014000f000a0005000000 n
 phase:=true
 zeroDelta:=38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 44 5:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m5e1
namespace C3.C.M10m6e1
open C3.CT C3.B C3.G
def data:Data 11 46 6 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 8 then (if n < 6 then 5 else 3) else (if n < 9 then 3 else (if n < 10 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x1f22260800000e0a1100000c1b07000012251d0000150f230d1918052820141c04290b211a032a161724022b091306012c101e27002d n)%46,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14190233240c1e3412183503231629111c1b0d0e201708252d041f2f1d2a132e093228071a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000000090b0000133204001d00001510000e281a0000000020071725001823111f062e2f001b000d0034332a002d160208001c0c0329000000241e0012350000000000000000000000190014000f000a0005000000 n
 phase:=true
 zeroDelta:=39
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 46 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M10m6e1
namespace C3.C.M11m6e0
open C3.CT C3.B C3.G
def data:Data 11 45 6 1 1 where
 len:=fun n=>(if n < 5 then 5 else (if n < 8 then (if n < 6 then 5 else 3) else 3))
 label:=fun n=>⟨(readByte 0x16240600001f140b000012110f00000817210000230d0e0720190527221d1004280a1b1803291a0c13022a1c0925012b151e26002c n)%45,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14190207332018231c2f031709120e1b112434042e0c2a2916281e1f0d2d1308251d321a15100b0601 n
 inverseDelta:=fun n=>readByte 0x100060000001d1332000000002500041f101a08000b0e090d16152e002d001b181700112829001e002a0000000c0203230000003324341200002f200000001c0000070000000000190014000f000a0005000000 n
 phase:=true
 zeroDelta:=38
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 45 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M11m6e0
namespace C3.C.M11m6e1
open C3.CT C3.B C3.G
def data:Data 12 49 6 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then 3 else (if n < 10 then 3 else (if n < 11 then 3 else 4))))
 label:=fun n=>⟨(readByte 0xd140a2600001a1d0c0000112013000007171f0000080e29000016220b0f2419052b23151e042c061027032d182521022e12281c012f1b092a0030 n)%49,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f141902230811370d1c181f0c2e2816330704341b0e292017392d092f121d243a321e3803252a131a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000013000010000025000b00091d06153a2a1e0e041a0003320000172d071b3818000000000c002f000000003300002439281612201f0d342e29000000001c08110000002337000000000200000000190014000f000a0005000000 n
 phase:=true
 zeroDelta:=42
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 49 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M11m6e1
namespace C3.C.M11m7e1
open C3.CT C3.B C3.G
def data:Data 12 51 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else (if n < 10 then 3 else (if n < 11 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x1f1c241500000b27140000161911000025170d000010210a260920062c0c1329052d082223042e1d1807032f0e1a1e02302a0f280131121b2b0032 n)%51,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e02091b0733222a38161724203a0c1339030d2e12292f37321c042d25080e281d34232118111f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10000000618001a000e1d041500210b081f00002300000032131100372900000028342d092212103900000016002e0c2f251c38033a000d0000000224000000001b202a071700330000000000000000001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=43
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 51 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M11m7e1
namespace C3.C.M12m6e0
open C3.CT C3.B C3.G
def data:Data 12 48 6 1 1 where
 len:=fun n=>(if n < 6 then 5 else 3)
 label:=fun n=>⟨(readByte 0x23280a0000201b1d000019120c0000250d0b000013101c0000060f26161524052a14091e042b110718032c171f0e022d08271a012e212229002f n)%48,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14190238081e2a1b390304340d16322333072f110e1d1c18252e13241f0c292d2837170912201a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10000090000000000201a37000013150629180e101d00000c000004070b171225002e2d330024281c00033234003800020d1f0000232f001b001100000016001e00392a00000000080000000000190014000f000a0005000000 n
 phase:=true
 zeroDelta:=41
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 48 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m6e0
namespace C3.C.M12m6e1
open C3.CT C3.B C3.G
def data:Data 13 52 6 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then 3 else (if n < 11 then 3 else (if n < 12 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x1019150a00000828170000112926000020160e000007062c00002a12250000130d27181a22052e23241d042f09142103300f1b1e02310c1c2b01320b1f2d0033 n)%52,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14190228072533381e322317181b112f030c16080d1c3e1d372e3d122024343f0e2d1f09043c13392a291a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000006000413092a00000e000000101a0b00001524001d342000003700390000183c2e002d161f003d32002900171c0c00253f001b3e00120d11020708002f230300000033001e0000000000380000000000280000190014000f000a0005000000 n
 phase:=true
 zeroDelta:=45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 52 6:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m6e1
namespace C3.C.M12m7e0
open C3.CT C3.B C3.G
def data:Data 12 50 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else 3))
 label:=fun n=>⟨(readByte 0x17261600001e180e000008210c0000142012000019070b09240d062b1b2310052c13291a042d15270f032e0a281f022f1c221d013011252a0031 n)%50,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e02170d123803211c082e290c3407091d1625333937132a1828041b1132202d230e222f241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000000000e000022000400000b060018131120152d091b241d37162800101a320c001f33072f00000000392a00230208001c000000290025383400120003001700002e002100000d0000000000001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=42
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 50 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m7e0
namespace C3.C.M12m7e1
open C3.CT C3.B C3.G
def data:Data 13 54 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else (if n < 11 then 3 else (if n < 12 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x2a0818160000211c14000022232c0000151d0f00002b0e2800002613101e2011062f12271705300c0b1904311a0d2403320a2d09023307252901341f1b2e0035 n)%54,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e020d322a3f07281c2508113334392104222e380313163d1b3c2f37241d20232d291218170e0c3e091f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1090000000e060000180c003e1000001d29000000001300041500241a221b202d12001f3400370b003803233c170033212a07002f002e320000003916003d0000023f1c251100002800000008000000000d00000000001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=46
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 54 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m7e1
namespace C3.C.M12m8e1
open C3.CT C3.B C3.G
def data:Data 13 56 8 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else (if n < 8 then 5 else 3)) else (if n < 11 then 3 else (if n < 12 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x2c2b172600002a091a0000182d2500000c0e160000141f1b0b2e1d073023112906311920150532271e28043312242103340a0f2202350d081c013610132f0037 n)%56,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e230226333f3e392016183c3212220c111c2917250728371d343d2d1b2a031321040d2e092f270e3808241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10000000e000900040027151f13380b0010000006001d000024003d0021251a002234181b2f17322a00082811003e00002e03000d3f1c2d0016290000003c3937120c07330000200000000200000000000026000000000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=47
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 56 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M12m8e1
namespace C3.C.M13m7e0
open C3.CT C3.B C3.G
def data:Data 13 53 7 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else 3) else 3))
 label:=fun n=>⟨(readByte 0x26172a0000250824000027101b000016132200000e1218000020230f150c21062e290d1d052f0a1e2b043007191103311f1a1c023228092c01330b142d0034 n)%53,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e0207163c1d09343e3937242d20250e171b0c320d12283d2f22032e291133232a1c2104180838131f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000613040015180000000000000800381c1f0b221a330000230e0000003d10002f092a2111001d0d3e2e000000390c2429002800000300323416002d1b25123c17200000000200003700000000000007000000001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=45
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 53 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m7e0
namespace C3.C.M13m7e1
open C3.CT C3.B C3.G
def data:Data 14 57 7 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then 3 else (if n < 12 then 3 else (if n < 13 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x1d090e0d00000c2b130000102c1a0000201e2600001225280000182f160000111f080f1c2706322e1b3005330719230434241529033521142a0236170b2d01370a22310038 n)%57,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e021b291d07383d0c112d20322e1316030e34243344211c37172a0928120d3c2f25392242413e08044323181f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x100000418061a00000b0010000022001f09150000000000283c232f0e431c37130012000d08003900003e341d0000334100002a2d0042000032251620002124024400172e111b0c29030000003800003d0000070000000000000000001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 57 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m7e1
namespace C3.C.M13m8e0
open C3.CT C3.B C3.G
def data:Data 13 55 8 1 1 where
 len:=fun n=>(if n < 6 then 5 else (if n < 9 then (if n < 7 then 5 else (if n < 8 then 5 else 3)) else 3))
 label:=fun n=>⟨(readByte 0x291822000028211600001a0c1f000019110d00001c081325152d072f17241206301027140531090f2004321b1d2b03331e232602340e0b2c01350a2a2e0036 n)%55,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e2302250711033e391c0c27210d3c3816320e122a13342f3d2237261b28202e1d17092d3308041829241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10004060018100924000b00001d000000001500002213000e00291b203d261a33001f3727002e3800342d0800000000120c020d173e002a3c282f211100001639320000001c2500000000000000030700000000000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=46
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 55 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m8e0
namespace C3.C.M13m8e1
open C3.CT C3.B C3.G
def data:Data 14 59 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then (if n < 8 then 5 else 3) else (if n < 12 then 3 else (if n < 13 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x1e160c23000021222e00000f200a0000132c2b00001c181500001f290b10191707331a1127063426122d053528092a04361b1d2f03370d302402380831140139250e32003a n)%59,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e2302080d113c1b3332162918201d040c413d3e382a44122f1322262e25432d07341c212739030e4228371709241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10900000000100e00001a00150000270b1f0017280713002200340337041c060000241d183e0c004221430000442e2d2532003d12000039002f002629003c000000003811002a0020410033001b000000000016000d020000000008000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=50
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 59 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m8e1
namespace C3.C.M13m9e1
open C3.CT C3.B C3.G
def data:Data 14 61 9 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then (if n < 8 then 5 else (if n < 9 then 5 else 3)) else (if n < 12 then 3 else (if n < 13 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x192b203100001e1230000025100f00001c2c2d00002a0d0a11132e08341623210735140e270636290b3205371d182f04380926170339241b22023a1f0c1a013b152833003c n)%61,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e2328021b413c162a3233432f1d032012390e260c2542093e18340d074417112704222b3d2c3837212e081c2d1329241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x100001300001a0015000000042900002c221f0b271c2e0918240644000e3810083e3400111d003d42000d00002117002d253700322b000000000c000000020026070033414303000039160020002a00123c002f0000000000001b00000000280023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=51
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 61 9:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M13m9e1
namespace C3.C.M14m7e1
open C3.CT C3.B C3.G
def data:Data 15 60 7 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 11 then 3 else (if n < 13 then 3 else (if n < 14 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x2f2d33130000071f230000202c0b000017162900000e151a000027111900001c0c3100001425320f301d06351b242e053612220904370a0d26033821182a0239082b28013a1e1034003b n)%60,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e0247232821491b483d080c37072f11241c41170e3e4204202a1d322d0d3938332546182e03223412293c131609431f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000900000013000000001a0b0622180010003c46002504431d00160e1f2e2a00203900290003003400000d000000150007483800000012413247332d1c1b003d232f0017240c37003e000042110000490000000021000802280000000000000000001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=52
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 60 7:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M14m7e1
namespace C3.C.M14m8e0
open C3.CT C3.B C3.G
def data:Data 14 58 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 10 then (if n < 8 then 5 else 3) else 3))
 label:=fun n=>⟨(readByte 0x13192a000020251c00002b120d000008280a00002c2229000009261811101b0732142716063317241d05342d0b2e04350e1a0f033621301502371e1f2f01380c23310039 n)%58,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e23020d0716182f39412d3321293d1c032e0e3e08091b3c251242281d200c22433827261113370417322a34241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000006040000150013000000000017270022321d000c09381a430e00240b00201f2a280010112e3c181b0037000034260008002f3e3d422d00000025121c020d07410021000000030000000000293900330000160000000000000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=49
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 58 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M14m8e0
namespace C3.C.M14m8e1
open C3.CT C3.B C3.G
def data:Data 15 62 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 11 then (if n < 9 then (if n < 8 then 5 else 3) else 3) else (if n < 13 then 3 else (if n < 14 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x11161e0e000021192700002b221f00001c0f3000002015320000132e2d00000a240923142a0736260d2c063708283105383410290439330b18033a1a252f023b1d1b17013c0c1235003d n)%62,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e23021813321b370c2e2d203e25161c41220d29273d43343c470939080e4211074833262f03491738462104122a281d241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x1000000041d00000b1a00000012001f151724000e0009000000282f210000061039273422462600380033003d42134318073c082d002a004900480300471b0c0d3e11410000000000000025000016292e003200201c370002000000000000000000000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=53
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 62 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M14m8e1
namespace C3.C.M15m8e0
open C3.CT C3.B C3.G
def data:Data 15 61 8 1 1 where
 len:=fun n=>(if n < 7 then 5 else (if n < 11 then (if n < 9 then (if n < 8 then 5 else 3) else 3) else 3))
 label:=fun n=>⟨(readByte 0x231a08000026253000001b0a2b00002a2e13000011331d000027101800000e24322f28310735220f0b06362c0d2d053709211204381c1f2903390c1e20023a141916013b171534003c n)%61,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e23023328254127381b1d3c3911262f4342294822170c120d32133e47082d040703093716342e212a1c0e203d1846241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x100000000180e00000024001a0910042a000000001c0b1300370000002e32062221463d3e161500341d43470026271f2007034200000c12380800002d2511410000282f00000d000000293917000048000000021b3c33000000000000000000000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=52
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 61 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M15m8e0
namespace C3.C.M15m8e1
open C3.CT C3.B C3.G
def data:Data 16 65 8 1 1 where
 len:=fun n=>(if n < 8 then 5 else (if n < 12 then 3 else (if n < 14 then 3 else (if n < 15 then 3 else 4))))
 label:=fun n=>⟨(readByte 0x29280c1700001b1e0b0000222437000035081f0000091a2100002d0d2c000025152e00001d0f311c36120739341620063a101911053b262332043c2b272f033d140a33023e300e2a013f1813380040 n)%65,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e230241263e220c162809112d343213074e4d12182f42174337203c472a2748381c044b212e0e03251b1d2908334c460d393d241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10000000000000b0000153d101d0e060400000025000800330021274c001f00390018432a4613002e0929001a240d2f1b0022031217004d0034424700000037111c204b0000001648384e4100003e3c002d2600070000320000280000020000000c000000000000000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 65 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M15m8e1
namespace C3.C.M16m8e1
open C3.CT C3.B C3.G
def data:Data 17 68 8 1 1 where
 len:=fun n=>(if n < 8 then 5 else (if n < 12 then 3 else (if n < 14 then 3 else (if n < 15 then 3 else (if n < 16 then 3 else 4)))))
 label:=fun n=>⟨(readByte 0x3913331e00000e352d0000161c0900002e0b2500002210260000212832000011342700000c371a0000382f200d3a12073c1b1d30063d23241f053e0f312b043f14182c03400a083602411729190142152a3b0043 n)%68,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e230226532a2e0c4c335137172029434b1116030838323c411c1d3e39281b502147222d0712094804135225343d184d272f420e460d241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10000000e00000b0000001827040013091f102515520000422200004d002d001d1a000600345000463d3907282f32002400294b00161b3e000d00001c21001200473800433700004800000002082011033c002a00415300000000510017330000004c0000002e00260c00000000000023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=59
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 68 8:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M16m8e1
namespace C3.C.M17m9e1
open C3.CT C3.B C3.G
def data:Data 18 73 9 1 1 where
 len:=fun n=>(if n < 9 then 5 else (if n < 13 then 3 else (if n < 15 then 3 else (if n < 16 then 3 else (if n < 17 then 3 else 4)))))
 label:=fun n=>⟨(readByte 0x1f2f2e190000130c3700003c291c000039182000003a0d2800000e3324000025263d00002a342c0000141b110b173b0840350a27074116213606423e0f22054310382d04441d1a09034523321e024630152b014712313f0048 n)%73,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e2328021d374d2a434817502027333d0d03095756163207344c412538393c0e1b2146580c134b2e1255472b22082f52042d181c3e42512c261129241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x10000000000000000042c182900001f1c00422226061513000000520e00472400001a0b08000039093e550c4c0011003c004b27162d003251101d001234560038002f0000582e460033212b00020d5700431b0020073700480041002500034d0000002a3d000017000050000000000000000000000000280023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=63
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 73 9:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M17m9e1
namespace C3.C.M20m10e1
open C3.CT C3.B C3.G
def data:Data 21 84 10 1 1 where
 len:=fun n=>(if n < 10 then 5 else (if n < 15 then 3 else (if n < 18 then 3 else (if n < 19 then 3 else (if n < 20 then 3 else 4)))))
 label:=fun n=>⟨(readByte 0x3a2b0d290000230f3c000036263b00001a4422000031241d0000300b2a0000411118000013354800001b3810000025331c00002e323f20390c094a122d2c084b343e15074c192842064d160a40054e46272f044f1f214703500e451e025137144301523d17490053 n)%84,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x50a0f14191e23282d024111180d560720481b3226045f5a67303d095c42273833524d16342b2a664b6421175b395161551231130c50373e572246031d2508432c473c600e652f4c1c2e29241f1a15100b0601 n
 inverseDelta:=fun n=>readByte 0x100000000100e0600000000001f1a002c1d000043220000134700002f001531253c0c034c29085500001765000b09006127370400600000345b6624511c0000185750005c002e002a0000120033004d461639263e0032382100670041525a00000030202b643d004b000042000000110000485600005f00070000020000001b0d0000000000000000002d00280023001e00190014000f000a0005000000 n
 phase:=true
 zeroDelta:=73
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y38 data.lengths 84 10:=Data.stateB data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.M20m10e1
namespace C3.C.fourTri2
open C3.CT C3.B C3.G
def data:Data 3 10 0 1 1 where
 len:=fun n=>(if n < 1 then 3 else (if n < 2 then 3 else 4))
 label:=fun n=>⟨(readByte 0x508090300000704020000060100 n)%10,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0xb0c07020d060a050100 n
 inverseDelta:=fun n=>readByte 0xa0100060500000b0d0c00070200000000 n
 phase:=false
 zeroDelta:=1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 10 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.fourTri2
namespace C3.C.fourTri3
open C3.CT C3.B C3.G
def data:Data 4 13 0 1 1 where
 len:=fun n=>(if n < 2 then 3 else (if n < 3 then 3 else 4))
 label:=fun n=>⟨(readByte 0xb06090500000c0a0300000708020000040100 n)%13,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0xc120b100607110f020a050100 n
 inverseDelta:=fun n=>readByte 0xa05110f010b000006001002071200000c00000000 n
 phase:=false
 zeroDelta:=1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 13 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
theorem Y40:Y0 1 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.fourTri3
namespace C3.C.tri32
open C3.CT C3.B C3.G
def data:Data 32 96 0 1 34 where
 len:=fun n=>3
 label:=fun n=>⟨(readByte 0x48451a000054430b00004a1c10000049420500004b1913000047461700005b1f0200005339120000521e0f0000552b2000005d3729000038280d0000572e1b0000275604000050321d00004c330e000059230c00002f510600005825110000245a0000003f350800004d2a2600005e2d010000443c1800004f301400005c2c1600003a310900003b361500005f3d030000403e07000034220a00004e4121 n)%96,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x112f6b207f3d4d43615b70987a7547572502345289938e9d84839c2a978d010c390b1029161b79666a15380751561a2448602e1f6f3369655c32423e4c06006e7e7455925f9b8828821e1423877841917350644b960519370a468c5a0f7d2d3c n
 inverseDelta:=fun n=>readByte 0x3c000000000000005a00000000000046000000000000000000000000008c7e000f00960a4c007442882e1f8292372d9b6f6019786a50283310140024567d23647951054b1e55415f069765736901916e381a298d8715329c0b8300000000000000000000000000000000000000000000000000000000000000000000475c3e001634004807662a029d5b841b00576b703d39890c932561005200007a00758e00204300980000004d00000000000000000000007f0000112f000000 n
 phase:=false
 zeroDelta:=90
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 96 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 34 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.tri32
namespace C3.C.tri38
open C3.CT C3.B C3.G
def data:Data 38 114 0 1 38 where
 len:=fun n=>3
 label:=fun n=>⟨(readByte 0x64311c00006b29160000601913000069301a00006e5a1d00006a21110000520c0b0000662a0f000068420d0000476d1200004335060000573f070000365f030000325c0a00006f341b00004a480e00006137150000673c2f00003d6c040000653e080000633a0900007039140000582c270000533310000059382d00003b62000000544d2000005b491700005d1f050000712e2b000056452800004f462200004e261e00005e4024000055512300004b410200004c18010000504425 n)%114,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x2a5275a78d60b6a2ac9366985cbb573d6bb17e162f7934a6434d84251139489d1002201b38070c70336f8e1f240189920b15835b61653e5651426a7f8874477abaab6429414c2897b5234b1a00140f1ea1372e19a5b973aab00632b46950af8ca046966e919c9b78555a82872d5f7d0a053c n
 inverseDelta:=fun n=>readByte 0x5f00000000003c00000000007d8c0000000000000000780000000000000000a100b09c000029b500000a2ea597746eab82515a9106ba325500870f374c656a561a5b92501e4669424700152314962d738305aab9a6b43324a000886401410b1f1938af4b10286f9b00000000000000000000000000000000000000000000000000000000000000000000000000008d3d7a7e7902432025601b4d117f398e00006661163e708900000000004834002a9dbb0c00076bb100ac84a7000075b600982fa25793525c000000000000000000000000000000000000000000 n
 phase:=false
 zeroDelta:=98
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 114 0:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 38 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.tri38
namespace C3.C.five1
open C3.CT C3.B C3.G
def data:Data 1 5 1 1 2 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x302000401 n)%5,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x104030002 n
 inverseDelta:=fun n=>readByte 0x203000004000100 n
 phase:=false
 zeroDelta:=2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 5 1:=Data.stateA data checked rfl
theorem Y39:Y1 1 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 2 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five1
namespace C3.C.five2
open C3.CT C3.B C3.G
def data:Data 2 10 2 2 2 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x7050008020406030901 n)%10,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060903080402050007 n
 inverseDelta:=fun n=>readByte 0x507000208000000030400090100060000 n
 phase:=false
 zeroDelta:=5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 10 2:=Data.stateA data checked rfl
def Y39:Y1 2 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 2 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five2
namespace C3.C.five3
open C3.CT C3.B C3.G
def data:Data 3 15 3 2 2 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0xa08000c03060b050d020709040e01 n)%15,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b080e030d040907020a05000c n
 inverseDelta:=fun n=>readByte 0x5000a0c00070200000d00000003000908040e060001000b000000 n
 phase:=false
 zeroDelta:=8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 15 3:=Data.stateA data checked rfl
def Y39:Y1 2 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 2 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five3
namespace C3.C.five4
open C3.CT C3.B C3.G
def data:Data 4 20 4 3 3 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0xe0b071004090c0611030a0f0512020d08001301 n)%20,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b100813040d12090e03110c070f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00070002000c03111200000000000d00080e000910130b040600000000000100 n
 phase:=false
 zeroDelta:=8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 20 4:=Data.stateA data checked rfl
def Y39:Y1 3 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 3 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five4
namespace C3.C.five5
open C3.CT C3.B C3.G
def data:Data 5 25 5 4 4 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0xd13091405110b0615040a0f0816030c10071702120e001801 n)%25,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b1015170413080d031809120e160c0711140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f0014020000001607000c12110300000000000000080d170e1800091500130b1006040000000000000100 n
 phase:=false
 zeroDelta:=14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 25 5:=Data.stateA data checked rfl
def Y39:Y1 4 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 4 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five5
namespace C3.C.five6
open C3.CT C3.B C3.G
def data:Data 6 30 6 4 4 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x160f0b180610140a19050d15091a041711081b030c12071c02130e001d01 n)%30,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a0e1d121704080d181c0313091b16110c0719140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f0014001900000002001107160c001c0d031b000000000000001700080012130918001a00151d10040b0e06000000000000000100 n
 phase:=false
 zeroDelta:=14
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 30 6:=Data.stateA data checked rfl
def Y39:Y1 4 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 4 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five6
namespace C3.C.five7
open C3.CT C3.B C3.G
def data:Data 7 35 7 5 5 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x131b0d1c070f150c1d06101a0b1e0512170a1f041914092003160e0821021118002201 n)%35,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f21170e0312091c0d221304181d08201b16110c071e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140219001e0000000000162011000c001b0800070d000000000000000000121c03211d17182200131f041a001509100e0b000600000000000000000100 n
 phase:=false
 zeroDelta:=24
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 35 7:=Data.stateA data checked rfl
def Y39:Y1 5 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 5 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five7
namespace C3.C.five8
open C3.CT C3.B C3.G
def data:Data 8 40 8 6 6 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x151b0f200810180e21071c160d2206131a0c2305141e0b24041f170a2503111d0926021912002701 n)%40,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f240e12081d261704210d1c27131803092225201b16110c07231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e0023000000071102000000160c2500201b0d031c0000000000000000000000261721221200082718091324001f001a1d150410000b0e060000000000000000000100 n
 phase:=false
 zeroDelta:=18
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 40 8:=Data.stateA data checked rfl
def Y39:Y1 6 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 6 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five8
namespace C3.C.five9
open C3.CT C3.B C3.G
def data:Data 9 45 9 7 7 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x1923112409151d102508211a0f260717220e2706131c0d280520180c2904121e0b2a03141b0a2b021f16002c01 n)%45,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292b1c2213040d261708212c121d032709180e2a25201b16110c0728231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e002300280000000002001b0c2a0700160025112000031221000000000000000000000000000826172b1c0d27180e2c1d09290024001f001a22151310040b0006000000000000000000000100 n
 phase:=false
 zeroDelta:=22
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 45 9:=Data.stateA data checked rfl
def Y39:Y1 7 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 7 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five9
namespace C3.C.five10
open C3.CT C3.B C3.G
def data:Data 10 50 10 8 6 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x1a2413280a181e1229091b27112a081d25102b0714210f2c0619220e2d0520160d2e0415260c2f031c230b30021f17003101 n)%50,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e260d213008171c13042b22092731182c03120e1d2f2a25201b16110c072d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d0000000c000702252016001b2f000000002a00121103000000000000000000000000002b0821173000261c1d2c310d0e27182e22290024091f131a04150010000b000600000000000000000000000100 n
 phase:=false
 zeroDelta:=23
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 50 10:=Data.stateA data checked rfl
def Y39:Y1 8 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 6 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five10
namespace C3.C.five11
open C3.CT C3.B C3.G
def data:Data 11 55 11 8 8 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x1b23152c0b1d28142d0a1f2b132e091a27122f081821113007202a10310625190f320522170e3304291c0d3403261e0c35021624003601 n)%55,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e332b1c0e30260918033513211d2c08310d362717221204342f2a25201b16110c07322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028022d00320000000000001b002a0000252f000700200c340d171216110800000000000000000000000000000035211c302b2603003622273100042c33002e1d290024131f181a001509100e0b00060000000000000000000000000100 n
 phase:=false
 zeroDelta:=36
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 55 11:=Data.stateA data checked rfl
def Y39:Y1 8 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 8 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five11
namespace C3.C.five13
open C3.CT C3.B C3.G
def data:Data 13 65 13 10 10 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x213017340d263119350c1e2818360b2f2214370a1f2c1638091a2a1539081c2d113a072533133b063223123c052b200e3d042e24103e031d290f3f02271b004001 n)%65,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d1c183a3f310e212b13260835043b1d0d173040122c360922032739343e2a252f1b16200c07113c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c0000000000001b0000002002073e39002a250c00111634172f3003120d00000000000000000000000000000000000000353a082b1c3f2621273640222c0000003b09383d331d0000292e243104131a1f150e00180b10060000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=27
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 65 13:=Data.stateA data checked rfl
def Y39:Y1 10 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 10 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five13
namespace C3.C.five15
open C3.CT C3.B C3.G
def data:Data 15 75 15 11 11 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x392a1d3c0f26311c3d0e28351b3e0d25371a3f0c223019400b203418410a1e2f1742093a2c1643082b3b15440736241445063327134605212d1247041f321148032e231049022938004a01 n)%75,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d424721274a033a1d3f30180d44352b0912262249044017453b1c083613310e2c48433e39342f2a25201b16110c0746413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028022d00320037003c0041004600000000000020000000000c000000392f113e002a34254316071c001b492648170800000000000000000000000000000000000000000044123f3503212b3a0d302c3136453b00400e1300470042003d22380033042e4a290924181f1d1a27150010000b0006000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=56
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 75 15:=Data.stateA data checked rfl
def Y39:Y1 11 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 11 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five15
namespace C3.C.five19
open C3.CT C3.B C3.G
def data:Data 19 95 19 14 14 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x3443254c132b47244d122739234e113849224f102e3c21500f293d20510e2d441f520d2a3a1e530c4b361d540b30481c550a3f2f1b560940311a570841331958072842185906374a175a054635165b04263b155c033e2c145d024532005e01 n)%95,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b36174e305813043f5d1c22272c0944490d3a534f1835125e210326312b4a4008593b451d540e5c57524d48433e39342f2a25201b16110c075a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a0000000000160200000000002f001b00004d0c3e0057000000115c4339482034072552352a0308122b2621000000000000000000000000000000000000000000000000000000495d3a4e5317440d543f30591c4558003b4a405e1d0e0000315b4f560051004c00470042183d00382c33272e22290924001f361a13150410000b000600000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=50
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 95 19:=Data.stateA data checked rfl
def Y39:Y1 14 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 14 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five19
namespace C3.C.five26
open C3.CT C3.B C3.G
def data:Data 26 130 26 17 18 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x405233681a3e58326919435c316a183961306b174c632f6c1646652e6d15603f2d6e1434512c6f1356412b70123a5a2a7111664d297210594528730f3d6427740e4b5f26750d364e25760c533b24770b3c4f23780a49672279093550217a08375b207b0742571f7c0638541e7d0562471d7e045d4a1c7f03485e1b80025544008101 n)%130,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e2b4f67446c1371633f080e7621534a7b1c59041736805d26303a4e6d400d2c0912684903771d5881627c453135547218223b275e7f7a75706b66615c57524d48433e39342f2a25201b16110c077d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00000000000000002a02070000000000430020003e1b6616006b00007052250c002f75113900007a5c4d000062007f00480012004e35345758490d61030000000000000000000000000000000000000000000000000000000000000000000080303f1c086c3a767b26175d2b67535e7200217c814471543b770027004522683118007e6d790074006f1d6a40652c60005b59560951364c4a476342003d00380033042e4f2900240e1f001a13150010000b00060000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=68
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 130 26:=Data.stateA data checked rfl
def Y39:Y1 17 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 18 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five26
namespace C3.C.five29
open C3.CT C3.B C3.G
def data:Data 29 145 29 19 19 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x516d39741d566f38751c495e37761b724e36771a45583578194b63347918485c337a173c60327b166753317c155271307d144a612f7e133d642e7f1246732d80113a5d2c811047692b820f50662a830e3f5929840d6e5428850c4f7027860b5a4126870a653b258809684c248908436b238a076a4d228b063e5b218c056c55208d0457441f8e0342621e8f025f40009001 n)%145,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d538162358a3b8f13211d492768442c5876085d6c04854e7117313f7b0e8b123a6763904536801c26775e86724a547c0d220930034018596d2b4f8e89847f7a75706b66615c57524d48433e39342f2a25201b16110c078c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00820087008c000000000000000000000000003420005200070000610200480043001600008957118e005c4d3e756b00391b2b702584000c807a66000003001c262f3a307f122a00670d000000000000000000000000000000000000000000000000000000000000000000000000007b7185445d768a3f008f1700620835494e6c006d5821004f597c538600007240779054005e4a188b8d22886383097e45793674006f006a00650060005b315668510e4c00478142003d2c380433272e3b291d24001f131a00150010000b00060000000000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=64
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 145 29:=Data.stateA data checked rfl
def Y39:Y1 19 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 19 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five29
namespace C3.C.five30
open C3.CT C3.B C3.G
def data:Data 30 150 30 20 20 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x4f643b781e54743a791d586f397a1c556b387b1b7057377c1a465a367d19446a357e183e77347f174c653380163d62328115436e31821453713083133c5b2f84126d422e851156722d8610516c2c870f41632b880e75502a890d5e47298a0c5f4a288b0b4860278c0a4d76268d094061258e08674b248f0768522390065d452291053f5c219204694e20930366491f94027359009501 n)%150,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92712b408f044e5d818a62544985760e1d22096c9444672630363b1812587b038b804f86905e1c4a3f950d2c6d213508313a7c17776353452713726859938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00820087008c00910200000000000000002a000000000000000000004d0070005c4800006125118e2f4300897500846b00661b0c005753079300203e3f7a1634007f003908210d0380173a1c35520000000000000000000000000000000000000000000000000000000000000000000000000000007b94858a306c00494e125d588f26440000677672682b5962777c00630095004500006d90277186138b92318d5e884a832c7e4f790074006f006a006500603b5b36568151184c00475442003d22381d33092e0e294024001f001a00150010040b0006000000000000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=89
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 150 30:=Data.stateA data checked rfl
def Y39:Y1 20 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 20 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five30
namespace C3.C.five33
open C3.CT C3.B C3.G
def data:Data 33 165 33 22 22 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x52784184217a594085205c7e3f861f46673e871e486f3d881d4a743c891c4f6a3b8a1b4c653a8b1a755b398c195079388d186d56378e174266368f16447b3590158060349114496c3392134b6832931257713194115a723095104e832f960f5e7c2e970e77432d980d54812c990c5d732b9a0b6e512a9b0a4564299c097055289d08694d279e074763269f066b5325a005587d24a1047f6123a203628222a3025f7600a401 n)%165,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca149083a630e991244679f76a340037c8a354e53278f31725d18852258946c802b1c090d620445369a7b4f9e135471263b17a43077864a2181598b5e901d952c683f6da29d98938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e02730078007d00820087008c00910096009b00a000000700000000000011000000394800000000004300000000003400660000004d7552980c1b002a005c89a257003f008e006b841625617f0093002f200000007a9e62700d3021267b9d17713e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000035034e8053851c58442b0894995d6c12a38f95768a906d3a8b6800a4810086495e67775900002c9a004a001d00a1009c54973b924f8d00880083457e36791374726f006a9f657c60045b09562251314c18472742403d63380033002e00290024001f001a00150e10000b0006000000000000000000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=118
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 165 33:=Data.stateA data checked rfl
def Y39:Y1 22 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 22 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five33
namespace C3.C.five36
open C3.CT C3.B C3.G
def data:Data 36 180 36 25 24 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x8269479024527f46912388644592225f8f4493216079439420876742951f4c6d41961e507240971d58763f981c546c3e991b5b7a3d9a1a4e783c9b19578b3b9c1881653a9d17688c399e165973389f156a8637a014617e36a1135c7c35a2124b7734a3114d7533a410557032a50f8a6231a60e714a30a70d668d2fa80c7b5e2ea90b5a832daa0a5d802cab094f742bac08896b2aad07846329ae06855128af058e5627b0047d5326b1036e4825b202496f00b301 n)%180,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca1a6abb0a3133a6c764522a99a62181d30b3722bad5d0e5836809e7b538a4e26678f4049030994852163b26d993b71a81c445e9fa4352c598131688b77124a860dae1790277c4f95543f0408b1aca7a29d98938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00820087008c00910096009b00a000a502aa00af0000000000000000000000000039000000000000002f002a6b00007561000000a200255c57000000524d200000487f7a661bac12899d0017008e433411840c93700d16443f0898a807b11c99a7213571003eb2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000859e6749625d8a8058948f2b6c26033a4e307b0053ad95aea3000090767c0000008654008b4fa4779f81000068004a2704b059ab00a65ea1319c6d972c92638d00883b83007eb3790074006f406aa9659a60725b09560051364c00470042003d00380e33452e1d291824221f001a00150010130b0006000000000000000000000000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=111
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 180 36:=Data.stateA data checked rfl
def Y39:Y1 25 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 24 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five36
namespace C3.C.five38
open C3.CT C3.B C3.G
def data:Data 38 190 38 25 25 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x6b884b982657934a9925547b499a24607c489b235174479c22678d469d218a6f459e205280449f1f5c9143a01e956e42a11d557641a21c5b7940a31b61833fa41a5a753ea5196c973da6186d863ca7174d7a3ba8165e7d3aa9158e5839aa14659638ab13906237ac125f8936ad118c6835ae10816334af0f597e33b00e507832b10d826931b20c718b30b30b724f2fb40a53732eb50966922db608775d2cb707567f2bb806874c2ab905709429ba048f6a28bb034e8427bc02856400bd01 n)%190,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca1a6abb0b5ba765d9012b72694590e63a34f359f53bc18710408803b4a991c4467adb26c853f228a7ba82b3136139e8f7277bd0d3a4ea4275e03495881ae54682195867c4562b81d8bb32c9aa94030096d17bbb6b1aca7a29d98938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07b9b4afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00820087008c00910096009b00a000a500aa00af00b400b9000000000000110000000000250200000000005c0700347500000000001b52000000009300004370b600a23e2a7f660c00006b00bb98170084397a6289ac4db120004858a78e579d00008f000d4e3016032f614900009e213a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000071357badbc85672b8a80a81244a3b23f1c5376266c99a9b35db89a0094086d008b0000b7ae9500867c004000bda48100682c4509ba54b51db05eab77a672a1009c00970092278d00880083007e367931749f6f136a006522604a5b00563b51904c63474f42593d00381833042e00290024001f0e1a00150010000b00060000000000000000000000000000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=100
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 190 38:=Data.stateA data checked rfl
def Y39:Y1 25 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 25 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five38
namespace C3.C.five42
open C3.CT C3.B C3.G
def data:Data 42 210 42 28 28 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x629553a82a7da352a929739b51aa28578150ab2796784fac268d6a4ead2559984dae245f934caf23708c4bb022a17c4ab1215e9949b2207b9c48b31f8a6d47b41ea77946b51d5c7e45b61c688744b71b6c9143b81a77a442b9195d8041ba188b6140bb1794743fbc1656903ebd1567853dbe14976b3cbf13547f3bc01260923ac11172a039c2109d7638c30f6e8e37c40e835836c50d9e7135c60c639a34c70b5b8233c80a6fa532c909a27a31ca0875a630cb0788692fcc0655842ecd055a862dce049f642ccf03668f2bd002896500d101 n)%210,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca1a6abb0b5babfc4c9ce90212b7bcb27a44e0e3b4a99c6359eb25ebdd06dad5380670844b8a87295041d851262174030c176588acca39a268fbc7c49226cc74f3aa92c4594815db71c866309030d36d17154ae9f778b3113b33fc2681859cfcac5c0bbb6b1aca7a29d98938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07cdc8c3beb9b4afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00820087008c00910096009b00a000a500aa00af00b400b900be00c300c800cd000000000000002000002a00000000000000000000004d340207007a00000000000000001152431600980066ca9d2f7f0000b1c52561ac00005784cfa700754800390d1b890c00006b008ea2c0005c8f3a5d3f71bb264993a303b73e706c1cbc94b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a800628544998a760080cb30c608c158127b4e17c22153d0adb32b35d100679eae009fb28b68590000770000000000c70086a95418318163ccce13c936c400bf9aba7cb545b04fab09a62ca1b89c00979592228dbd880083727e40790074006f006a6d65a4601d5b5e560051044c904700424a3d00383b33002e00290024271f0e1a00150010000b0006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=101
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 210 42:=Data.stateA data checked rfl
def Y39:Y1 28 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 28 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five42
namespace C3.C.five50
open C3.CT C3.B C3.G
def data:Data 50 250 50 33 33 where
 len:=fun n=>5
 label:=fun n=>⟨(readByte 0x78a463c832719c62c9318aaf61ca3070a360cb2f82c05fcc2e659a5ecd2d67b35dce2ca7835ccf2b7da55bd02ab5865ad1296d9b59d2287cc558d327b08f57d42695bb56d525729955d62491ba54d72364ac53d822bf8b52d92177a151da2093b450db1f84c14fdc1e7fbe4edd1dae8c4dde1c6ca64cdf1b7ea04be01a69964ae119986e49e21875bc48e3178ebd47e416749746e515b89245e6146fab44e713c68843e81287b942e91168b241ea108dc340eb0f76aa3fec0e799d3eed0dc2903dee0cc7943cef0ba26b3bf00ab7813af1097ab139f2086aad38f307a88037f406669f36f505c48935f60485b634f7039e7333f802a97b00f901 n)%250,Nat.mod_lt _ (by decide)⟩
 inverseLabel:=fun n=>readByte 0x1060b10151a1f24292e33383d42474c51565b60656a6f74797e83888d92979ca1a6abb0b5babfc4c9ced3d8dde2e7ecf1f63659c113493b94e4a48f6c71b7ad53632c0dcc99da4e26bdee8b21a85d44041dd685d0f8e9319e8017093ff3c6dfb277677bb8359a62ae3abc6d4a8aa3ef125854cb0e95d5e52b1c9081d1c2032740f99f45726808b3f4ea5e76c78630227c4fdb18e0a9f7f2ede8e3ded9d4cfcac5c0bbb6b1aca7a29d98938e89847f7a75706b66615c57524d48433e39342f2a25201b16110c07f5f0ebe6e1dcd7d2cdc8c3beb9b4afaaa5a09b96918c87827d78736e69645f5a55504b46413c37322d28231e19140f0a050002 n
 inverseDelta:=fun n=>readByte 0x5000a000f00140019001e00230028002d00320037003c00410046004b00500055005a005f00640069006e00730078007d00820087008c00910096009b00a000a500aa00af00b400b900be00c300c800cd00d200d700dc00e100e600eb00f000f5000000000000000000000000000000000000480c00000000000002000025526b207000934d8e0000c000430016005cacb6980000e3003e0000000084a73400d97f113900669d00ed617a00cf1b002a0057b1e8c5f707895800de12f2a2bb302b00a3353a002fcb0300ca0876001cd46275d5008abc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009980673feeb7b2d0ad9ef3f87bc66c000d53e944df4926e01785db5d94e48ff4eaa92100c7f971a8c14e00da00b3007c8600d1e5c2009f4f00ef005e0072680018902281f695f145ec00e740e2aeddb8d827d39ace54c96dc400bfd6ba4ab577b00eab00a600a1009cbd97cc92008d00888b83007e00793174006f096aa46500601d5b63560051044c004700422c3d00380033592e3b290024001f361a00151310000b00060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100 n
 phase:=false
 zeroDelta:=123
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:data.valid=true:=by decide +kernel
def state:Y37 data.lengths 250 50:=Data.stateA data checked rfl
def Y39:Y1 33 (diff (data.equiv checked)):=Data.Y39 checked
def Y40:Y0 33 (diff (data.equiv checked)):=Data.Y40 checked
end C3.C.five50
namespace C3.BothGap.CS
def size (k:ℕ) (a:Fin 20):ℕ:=
 if a.val<5 then 4*k+7 else if a.val<10 then 4*k+8 else if a.val<15 then 4*k+8 else 1
structure Line where
  slope : ℤ
  step : ℤ
  base : ℤ
  span : ℤ
  last : ℤ

def Line.value (a : Line) (k i : ℕ) : ℤ := a.slope*k + a.step*i + a.base
def Line.lo (a : Line) : ℤ × ℤ :=
  (a.slope + min a.step 0 * a.span, a.base + min a.step 0 * a.last)
def Line.hi (a : Line) : ℤ × ℤ :=
  (a.slope + max a.step 0 * a.span, a.base + max a.step 0 * a.last)
def Line.atK (u : ℤ × ℤ) (k : ℕ) := u.1 * (k:ℤ) + u.2
def Line.before (a b : Line) : Prop :=
  a.hi.1 ≤ b.lo.1 ∧ a.hi.2 < b.lo.2
def Line.modSep (a b : Line) (d : ℤ) : Prop :=
  d ∣ a.slope - b.slope ∧ d ∣ a.step ∧ d ∣ b.step ∧ ¬ d ∣ a.base - b.base
def Line.sep (a b : Line) : Prop :=
  a.before b ∨ b.before a ∨ a.modSep b 2 ∨ a.modSep b 3 ∨ a.modSep b 4 ∨ a.modSep b 6
instance (a b : Line) : Decidable (a.sep b) := by
  unfold Line.sep Line.before Line.modSep
  infer_instance

def Line.bounds (a : Line) (k i : ℕ) (h : (i:ℤ) ≤ a.span*k + a.last) :
    atK a.lo k ≤ a.value k i ∧ a.value k i ≤ atK a.hi k := by
  unfold atK lo hi value
  dsimp
  by_cases hp : 0 ≤ a.step
  · rw [min_eq_right hp,max_eq_left hp]
    have h0 := mul_nonneg hp (Int.natCast_nonneg i)
    have h1 := mul_le_mul_of_nonneg_left h hp
    constructor <;> linarith
  · have hn : a.step ≤ 0 := by omega
    rw [min_eq_left hn,max_eq_right hn]
    have h0 := mul_nonpos_of_nonpos_of_nonneg hn (Int.natCast_nonneg i)
    have h1 := mul_le_mul_of_nonpos_left h hn
    constructor <;> linarith

def Line.lt {a b : Line} (h : a.before b) (k i j : ℕ)
    (hi : (i:ℤ) ≤ a.span*k + a.last) (hj : (j:ℤ) ≤ b.span*k + b.last) :
    a.value k i < b.value k j :=
  lt_of_le_of_lt (a.bounds k i hi).2
    (lt_of_lt_of_le (add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg k)) h.2) (b.bounds k j hj).1)

def Line.mod_ne {a b : Line} {d : ℤ} (h : a.modSep b d) (k i j : ℕ) :
    a.value k i ≠ b.value k j := by
  intro he
  apply h.2.2.2
  have hd : d ∣ (a.slope - b.slope)*k + a.step*i - b.step*j :=
    dvd_sub (dvd_add (dvd_mul_of_dvd_left h.1 _) (dvd_mul_of_dvd_left h.2.1 _))
      (dvd_mul_of_dvd_left h.2.2.1 _)
  rw [show a.base - b.base = -((a.slope - b.slope)*k + a.step*i - b.step*j) by
    unfold value at he
    linarith]
  exact dvd_neg.mpr hd

def separate (f : Fin 20 → Line)
    (h : ∀ a b, if a=b then (f a).step ≠ 0 ∨ ((f a).span = 0 ∧ (f a).last = 0)
      else (f a).sep (f b))
    (k : ℕ) (a b : Fin 20) (i j : ℕ)
    (hi : (i:ℤ) ≤ (f a).span*k + (f a).last)
    (hj : (j:ℤ) ≤ (f b).span*k + (f b).last)
    (he : (f a).value k i = (f b).value k j) : a=b ∧ i=j := by
  have hh := h a b
  by_cases hab : a=b
  · subst b
    rw [if_pos rfl] at hh
    refine ⟨rfl, ?_⟩
    rcases hh with hs|⟨hs,ht⟩
    · unfold Line.value at he
      exact_mod_cast (mul_left_cancel₀ hs (show (f a).step*(i:ℤ) = (f a).step*(j:ℤ) by linarith))
    · rw [hs,ht] at hi hj
      omega
  rw [if_neg hab] at hh
  rcases hh with h|h|h|h|h|h
  · exact ((Line.lt h k i j hi hj).ne he).elim
  · exact ((Line.lt h k j i hj hi).ne he.symm).elim
  all_goals exact (Line.mod_ne h k i j he).elim

def entryLines : Fin 20 → Line := ![⟨0,3,4,4,6⟩,⟨60,-3,116,4,6⟩,⟨16,1,33,4,6⟩,⟨36,-1,71,4,6⟩,⟨44,1,88,4,6⟩,⟨0,3,2,4,7⟩,⟨60,-3,118,4,7⟩,⟨12,1,25,4,7⟩,⟨40,-1,79,4,7⟩,⟨24,1,48,4,7⟩,⟨0,3,3,4,7⟩,⟨60,-3,117,4,7⟩,⟨24,-1,47,4,7⟩,⟨40,1,80,4,7⟩,⟨32,-1,64,4,7⟩,⟨0,0,1,0,0⟩,⟨60,0,119,0,0⟩,⟨0,0,0,0,0⟩,⟨48,0,95,0,0⟩,⟨28,0,56,0,0⟩]
def entry (k:ℕ) (a:Fin 20) (i:ℕ):ℤ:=(entryLines a).value k i
def entryValue (a:Fin 20) (k i:ℕ) : entry k a i = (entryLines a).value k i := rfl
def entryBound (a:Fin 20) (k i:ℕ) (h:i<size k a) :
    (i:ℤ) ≤ (entryLines a).span*k + (entryLines a).last := by
  have h1:(entryLines a).span=(if a.val<15 then 4 else 0) ∧
    (entryLines a).last=(if a.val<5 then 6 else if a.val<15 then 7 else 0):=
      (show ∀ a:Fin 20, (entryLines a).span=(if a.val<15 then 4 else 0) ∧ (entryLines a).last=(if a.val<5 then 6 else if a.val<15 then 7 else 0) from by decide +kernel) a
  rw [h1.1,h1.2]
  unfold size at h
  split_ifs at * <;> omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1600 in
def entrySep : ∀ a b, if a=b then (entryLines a).step ≠ 0 ∨ ((entryLines a).span = 0 ∧ (entryLines a).last = 0)
    else (entryLines a).sep (entryLines b) := by decide +kernel
def z209 (k:ℕ) (hk:0≤ k) (a b:Fin 20) (i j:ℕ)
 (hi:i< size k a) (hj:j< size k b) (he:entry k a i=entry k b j):a=b∧i=j:=by
 rw [entryValue,entryValue] at he
 exact separate entryLines entrySep k a b i j (entryBound a k i hi) (entryBound b k j hj) he
def arcLines : Fin 20 → Line := ![⟨60,-6,112,4,6⟩,⟨-44,4,-83,4,6⟩,⟨20,-2,38,4,6⟩,⟨8,2,17,4,6⟩,⟨-44,2,-84,4,6⟩,⟨60,-6,116,4,7⟩,⟨-48,4,-93,4,7⟩,⟨28,-2,54,4,7⟩,⟨-16,2,-31,4,7⟩,⟨-24,2,-46,4,7⟩,⟨60,-6,114,4,7⟩,⟨-36,2,-70,4,7⟩,⟨16,2,33,4,7⟩,⟨-8,-2,-16,4,7⟩,⟨-32,4,-61,4,7⟩,⟨60,0,118,0,0⟩,⟨-60,0,-119,0,0⟩,⟨48,0,95,0,0⟩,⟨-20,0,-39,0,0⟩,⟨-28,0,-55,0,0⟩]
def arc (k:ℕ) (a:Fin 20) (i:ℕ):ℤ:=(arcLines a).value k i
def arcValue (a:Fin 20) (k i:ℕ) : arc k a i = (arcLines a).value k i := rfl
def arcBound (a:Fin 20) (k i:ℕ) (h:i<size k a) :
    (i:ℤ) ≤ (arcLines a).span*k + (arcLines a).last := by
  have h1:(arcLines a).span=(if a.val<15 then 4 else 0) ∧
    (arcLines a).last=(if a.val<5 then 6 else if a.val<15 then 7 else 0):=
      (show ∀ a:Fin 20, (arcLines a).span=(if a.val<15 then 4 else 0) ∧ (arcLines a).last=(if a.val<5 then 6 else if a.val<15 then 7 else 0) from by decide +kernel) a
  rw [h1.1,h1.2]
  unfold size at h
  split_ifs at * <;> omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1600 in
def arcSep : ∀ a b, if a=b then (arcLines a).step ≠ 0 ∨ ((arcLines a).span = 0 ∧ (arcLines a).last = 0)
    else (arcLines a).sep (arcLines b) := by decide +kernel
def z210 (k:ℕ) (hk:0≤ k) (a b:Fin 20) (i j:ℕ)
 (hi:i< size k a) (hj:j< size k b) (he:arc k a i=arc k b j):a=b∧i=j:=by
 rw [arcValue,arcValue] at he
 exact separate arcLines arcSep k a b i j (arcBound a k i hi) (arcBound b k j hj) he
def entryLimits : ∀ a, 0 ≤ (entryLines a).lo.1 ∧ 0 ≤ (entryLines a).lo.2 ∧
   (entryLines a).hi.1 ≤ 60 ∧ (entryLines a).hi.2 < 120 := by decide +kernel
def z211 (k:ℕ) (hk:0≤ k) (a:Fin 20) (i:ℕ)
  (hi:i < size k a):0≤ entry k a i∧entry k a i < 60*k+120:=by
 rw [entryValue]
 obtain ⟨hl,hl',hu,hu'⟩ := entryLimits a
 obtain ⟨h1,h2⟩ := (entryLines a).bounds k i (entryBound a k i hi)
 exact ⟨le_trans (add_nonneg (mul_nonneg hl (Int.natCast_nonneg k)) hl') h1,
   lt_of_le_of_lt h2 (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hu (Int.natCast_nonneg k)) hu')⟩
def count (k:ℕ) (a:Fin 4):ℕ:=
 if a.val=0 then 4*k+7 else if a.val=1 then 4*k+8 else if a.val=2 then 4*k+8 else 1
abbrev Row (k:ℕ):=Σ a:Fin 4,Fin (count k a)
abbrev Vertex (k:ℕ):=Row k × Fin 5
def code (a:Fin 4) (z:Fin 5):Fin 20:=⟨5*a.val+z.val,by omega⟩
def size_code (k:ℕ) (a:Fin 4) (z:Fin 5):
  size k (code a z)=count k a:=by
 have hz:=z.isLt
 have h1:5*a.val+z.val<5↔a.val=0:=by omega
 have h2:5*a.val+z.val<10↔a.val≤1:=by omega
 have h3:5*a.val+z.val<15↔a.val≤2:=by omega
 simp only [size,code,count,h1,h2,h3]
 split_ifs <;> first | rfl | omega
def label {k:ℕ} (v:Vertex k):ℤ:=entry k (code v.1.1 v.2) v.1.2.val
def next {k:ℕ} (v:Vertex k):Vertex k:=(v.1,v.2+1)
def z212 {k:ℕ} (u v:Vertex k)
  (hc:code u.1.1 u.2=code v.1.1 v.2) (hi:u.1.2.val=v.1.2.val):u=v:=by
 rcases u with ⟨⟨a,i⟩,z⟩
 rcases v with ⟨⟨b,j⟩,w⟩
 have hcv:=congrArg Fin.val hc
 change 5*a.val+z.val=5*b.val+w.val at hcv
 have hz:=z.isLt
 have hw:=w.isLt
 have hab:a=b:=Fin.ext (by omega)
 subst b
 have hzw:z=w:=Fin.ext (by omega)
 subst w
 have hij:i=j:=Fin.ext hi
 subst j
 rfl
def z9 (k:ℕ) (hk:0≤ k):Injective (@label k):=by
 intro u v he
 have hu:u.1.2.val < size k (code u.1.1 u.2):=by
  rw [size_code]; exact u.1.2.isLt
 have hv:v.1.2.val < size k (code v.1.1 v.2):=by
  rw [size_code]; exact v.1.2.isLt
 obtain ⟨hc,hi⟩:=z209 k hk _ _ _ _ hu hv he
 exact z212 u v hc hi
def z88 (k:ℕ) (hk:0≤ k) (v:Vertex k):
  0≤ label v∧label v < 60*k+120:=by
 apply z211 k hk
 rw [size_code]
 exact v.1.2.isLt
def z87 (k:ℕ) (v:Vertex k):
  label (next v) - label v=arc k (code v.1.1 v.2) v.1.2.val:=by
 let a:=v.1.1
 let z:=v.2
 let f:=entryLines (code a z)
 let g:=entryLines (code a (z+1))
 let d:=arcLines (code a z)
 have hh:g.slope-f.slope=d.slope ∧ g.step-f.step=d.step ∧ g.base-f.base=d.base:=
   (show ∀ a:Fin 4,∀ z:Fin 5,
      (entryLines (code a (z+1))).slope-(entryLines (code a z)).slope=(arcLines (code a z)).slope ∧
      (entryLines (code a (z+1))).step-(entryLines (code a z)).step=(arcLines (code a z)).step ∧
      (entryLines (code a (z+1))).base-(entryLines (code a z)).base=(arcLines (code a z)).base by decide +kernel) a z
 change g.value k v.1.2.val-f.value k v.1.2.val=d.value k v.1.2.val
 rw [Line.value,Line.value,Line.value,←hh.1,←hh.2.1,←hh.2.2]
 ring
def z208 (k:ℕ) (hk:0≤ k):
  Injective (fun v:Vertex k=> label (next v)-label v):=by
 intro u v he
 change label (next u)-label u=label (next v)-label v at he
 rw [z87,z87] at he
 have hu:u.1.2.val < size k (code u.1.1 u.2):=by
  rw [size_code]; exact u.1.2.isLt
 have hv:v.1.2.val < size k (code v.1.1 v.2):=by
  rw [size_code]; exact v.1.2.isLt
 obtain ⟨hc,hi⟩:=z210 k hk _ _ _ _ hu hv he
 exact z212 u v hc hi
def card_row (k:ℕ):Fintype.card (Row k)=12*k+24:=by
 calc
  Fintype.card (Row k)=∑ a:Fin 4,count k a:=by
   simpa only [Fintype.card_fin] using
    (Fintype.card_sigma (α:=fun a:Fin 4=> Fin (count k a)))
  _=12*k+24:=by simp [Fin.sum_univ_succ,count]; omega
def labelFin (k:ℕ) (hk:0≤ k) (v:Vertex k):Fin (60*k+120):=
 ⟨(label v).toNat,by have h:=z88 k hk v; omega⟩
def z213 (k:ℕ) (hk:0≤ k) (v:Vertex k):
  ((labelFin k hk v).val:ℤ)=label v:=by
 exact Int.toNat_of_nonneg (z88 k hk v).1
def z214 (k:ℕ) (hk:0≤ k):
  Injective (labelFin k hk):=by
 intro u v h
 apply z9 k hk
 have h':=congrArg (fun a:Fin (60*k+120)=> (a.val:ℤ)) h
 simpa only [z213] using h'
def labeling (k:ℕ) (hk:0≤ k):Vertex k≃ Fin (60*k+120):=
 Equiv.ofBijective (labelFin k hk)
  ((Fintype.bijective_iff_injective_and_card _).2
   ⟨z214 k hk,by
    change Fintype.card (Row k × Fin 5)=Fintype.card (Fin (60*k+120))
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,card_row]
    omega⟩)
def z215 (k:ℕ) (hk:0≤ k):
  Injective (fun v:Vertex k=>
   ((labeling k hk (next v)).val:ℤ) - (labeling k hk v).val):=by
 simpa only [labeling,Equiv.ofBijective_apply,z213] using z208 k hk
def owner {k:ℕ} (r:Row k):ℕ:=
 if r.1.val<3 then 3*r.2.val+(if r.1.val=0 then 3 else r.1.val) else 0
def z216 (k:ℕ) (r:Row k):owner r < 12*k+24:=by
 rcases r with ⟨a,i⟩
 have hi:=i.isLt
 fin_cases a
 ·change i.val<4*k+7 at hi
  change 3*i.val+3<12*k+24
  omega
 ·change i.val<4*k+8 at hi
  change 3*i.val+1<12*k+24
  omega
 ·change i.val<4*k+8 at hi
  change 3*i.val+2<12*k+24
  omega
 ·change i.val<1 at hi
  change 0<12*k+24
  omega
def port_low (k:ℕ) (r:Row k):label (r,0)=(owner r:ℤ)+1:=by
 rcases r with ⟨a,i⟩
 have hi:=i.isLt
 fin_cases a <;> norm_num [label,entry,code,owner,count,entryLines,Line.value] at hi ⊢ <;> omega
def port_high (k:ℕ) (r:Row k):
  label (r,1)=(60*k+119:ℤ)-(owner r:ℕ):=by
 rcases r with ⟨a,i⟩
 have hi:=i.isLt
 fin_cases a <;> norm_num [label,entry,code,owner,count,entryLines,Line.value] at hi ⊢ <;> omega
def z217 (k:ℕ) (hk:0≤ k) (v:Vertex k) (hz:v.2 ≠ 0):
  label (next v)-label v < 48*k+96:=by
 rw [z87,arcValue]
 let a:=code v.1.1 v.2
 have hi:v.1.2.val<size k a:=by dsimp [a]; rw [size_code];exact v.1.2.isLt
 have b:=(arcLines a).bounds k _ (arcBound a k _ hi)
 have h:(arcLines a).hi.1≤48 ∧ (arcLines a).hi.2<96:=
   (show ∀ a:Fin 4,∀ z:Fin 5,z≠0→
      (arcLines (code a z)).hi.1≤48 ∧ (arcLines (code a z)).hi.2<96 by decide +kernel) _ _ hz
 exact lt_of_le_of_lt b.2 (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg k)) h.2)
def ownerFin (k:ℕ) (r:Row k):Fin (12*k+24):=⟨owner r,z216 k r⟩
def z218 (k:ℕ):Injective (ownerFin k):=by
 rintro ⟨a,i⟩ ⟨b,j⟩ h
 have he:=congrArg Fin.val h
 have hi:=i.isLt
 have hj:=j.isLt
 change owner ⟨a,i⟩=owner ⟨b,j⟩ at he
 clear h
 dsimp only [owner] at he
 unfold count at hi hj
 have ha:a=b:=by
   apply Fin.ext
   have h1:=a.isLt
   have h2:=b.isLt
   split_ifs at he <;> omega
 subst b
 have hij:i=j:=by
   apply Fin.ext
   by_cases h:a.val<3
   · rw [if_pos h,if_pos h] at he
     omega
   · have ha:a.val=3:=by have ha:=a.isLt;omega
     simp [ha] at hi hj
     omega
 subst j
 rfl
def ownerEquiv (k:ℕ):Row k≃ Fin (12*k+24):=
 Equiv.ofBijective (ownerFin k)
  ((Fintype.bijective_iff_injective_and_card _).2
   ⟨z218 k,by rw [card_row,Fintype.card_fin]⟩)
def Y26 (k:ℕ):Fin (12*k+24) × Fin 5≃ Vertex k:=
 Equiv.prodCongr (ownerEquiv k).symm (Equiv.refl _)
def Y14 {k:ℕ} (v:Fin (12*k+24) × Fin 5):=(v.1,v.2+1)
def z219 (k:ℕ) (v:Fin (12*k+24) × Fin 5):
 Y26 k (Y14 v)=next (Y26 k v):=rfl
def Y9 (k:ℕ) (hk:0≤ k):
 Fin (12*k+24) × Fin 5≃ Fin (60*k+120):=(Y26 k).trans (labeling k hk)
def z220 (k:ℕ) (hk:0≤ k):
  Injective (fun v:Fin (12*k+24) × Fin 5=>
   ((Y9 k hk (Y14 v)).val:ℤ) - (Y9 k hk v).val):=by
 intro u v h
 apply (Y26 k).injective
 apply z215 k hk
 change ((labeling k hk (Y26 k (Y14 u))).val:ℤ) -
  (labeling k hk (Y26 k u)).val=
  ((labeling k hk (Y26 k (Y14 v))).val:ℤ) -
  (labeling k hk (Y26 k v)).val at h
 rw [z219,z219] at h
 exact h
def z221 (k:ℕ) (hk:0≤ k) (i:Fin (12*k+24)):
  ((Y9 k hk (i,0)).val:ℤ)=(i.val:ℤ)+1:=by
 change ((labelFin k hk ((ownerEquiv k).symm i,0)).val:ℤ)=_
 rw [z213,port_low]
 have h:=congrArg Fin.val ((ownerEquiv k).apply_symm_apply i)
 change owner ((ownerEquiv k).symm i)=i.val at h
 omega
def z222 (k:ℕ) (hk:0≤ k) (i:Fin (12*k+24)):
  ((Y9 k hk (i,1)).val:ℤ)=60*k+119-(i.val:ℤ):=by
 change ((labelFin k hk ((ownerEquiv k).symm i,1)).val:ℤ)=_
 rw [z213,port_high]
 have h:=congrArg Fin.val ((ownerEquiv k).apply_symm_apply i)
 change owner ((ownerEquiv k).symm i)=i.val at h
 omega
def z223 (k:ℕ) (hk:0≤ k)
  (v:Fin (12*k+24) × Fin 5) (hz:v.2 ≠ 0):
  ((Y9 k hk (Y14 v)).val:ℤ) -
   (Y9 k hk v).val < 48*k+96:=by
 change ((labelFin k hk (Y26 k (Y14 v))).val:ℤ) -
   (labelFin k hk (Y26 k v)).val < _
 rw [z219,z213,z213]
 exact z217 k hk (Y26 k v) hz
end C3.BothGap.CS
namespace C3.BothGap.CS
def z225 (k i:ℕ) (hk:0≤ k) (a:Fin 20) (hi:i< size k a):
  arc k a i≤-((8*k+16:ℕ):ℤ)∨((8*k+16:ℕ):ℤ)≤ arc k a i:=by
 have hh:=(arcLines a).bounds k i (arcBound a k i hi)
 have hc:=(show ∀ a:Fin 20, ((arcLines a).hi.1≤-8 ∧ (arcLines a).hi.2≤-16) ∨
   (8≤(arcLines a).lo.1 ∧ 16≤(arcLines a).lo.2) by decide +kernel) a
 rw [arcValue]
 rcases hc with h|h
 · left
   have h1:=mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg k)
   unfold Line.atK at hh
   omega
 · right
   have h1:=mul_le_mul_of_nonneg_right h.1 (Int.natCast_nonneg k)
   unfold Line.atK at hh
   omega
end C3.BothGap.CS
namespace C3.BothGap.CS
def z226 (k:ℕ) (hk:0≤ k) (v:Fin (12*k+24)×Fin 5):
  ((Y9 k hk (Y14 v)).val:ℤ)-(Y9 k hk v).val
    ≤-((8*k+16:ℕ):ℤ)∨
  ((8*k+16:ℕ):ℤ)≤((Y9 k hk (Y14 v)).val:ℤ)-(Y9 k hk v).val:=by
 have hc:((Y9 k hk (Y14 v)).val:ℤ)-(Y9 k hk v).val=
   label (next (Y26 k v))-label (Y26 k v):=by
  change ((labelFin k hk (Y26 k (Y14 v))).val:ℤ)-
   (labelFin k hk (Y26 k v)).val=_
  rw [z219,z213,z213]
 have hb:(Y26 k v).1.2.val< size k (code (Y26 k v).1.1 (Y26 k v).2):=by
  rw [size_code]
  exact (Y26 k v).1.2.isLt
 have hg:=z225 k (Y26 k v).1.2.val hk
  (code (Y26 k v).1.1 (Y26 k v).2) hb
 simpa only [hc,z87] using hg
end C3.BothGap.CS
namespace C3.G.BothSources
open C3.B
def dual_cr0 (k:ℕ) (hk:0≤ k):
  Y32 (8*k+16) (8*k+16) (fun _:Fin (12*k+24)=>5)
   (5*(12*k+24)) (12*k+24):=by
 have hn:60*k+120=5*(12*k+24):=by omega
 let src:Fin (12*k+24)×Fin 5≃ Fin (5*(12*k+24)):=
  (C3.BothGap.CS.Y9 k hk).trans (finCongr hn)
 let e:Vert (fun _:Fin (12*k+24)=>5)≃ Fin (12*k+24)×Fin 5:=
  Equiv.sigmaEquivProd (Fin (12*k+24)) (Fin 5)
 have he:∀v,e (step v)=C3.BothGap.CS.Y14 (e v):=by
  intro v
  apply Prod.ext
  ·rfl
  ·change rot v.2=v.2+1
   rw [z29,finRotate_apply]
 have hd:∀v,diff (e.trans src) v=
   ((src (C3.BothGap.CS.Y14 (e v))).val:ℤ)-(src (e v)).val:=by
  intro v
  change ((src (e (step v))).val:ℤ)-(src (e v)).val=_
  rw [he]
 let st:Y37 (fun _:Fin (12*k+24)=>5) (5*(12*k+24)) (12*k+24):={
  hL:=by intro i;decide
  active:=Nat.le_refl _
  room:=by omega
  f:=e.trans src
  inj:=by
   intro v w hvw
   rw [hd,hd] at hvw
   apply e.injective
   apply C3.BothGap.CS.z220 k hk
   exact hvw
  ports:=by
   intro i
   have hp:=C3.BothGap.CS.z221 k hk i
   have hq:=C3.BothGap.CS.z222 k hk i
   change ((src (i,0)).val:ℤ)=(i.val:ℤ)+1 at hp
   change ((src (i,1)).val:ℤ)=60*k+119-(i.val:ℤ) at hq
   have hi:=i.isLt
   change (src (i,0)).val=i.val+1∧(src (i,1)).val=5*(12*k+24)-1-i.val
   omega
  bound:=by
   intro v hv
   have hv0:(e v).2≠0:=by
    intro heq
    apply hv
    refine ⟨v.1.isLt,?_⟩
    exact congrArg Fin.val heq
   have hb:=C3.BothGap.CS.z223 k hk (e v) hv0
   change ((src (C3.BothGap.CS.Y14 (e v))).val:ℤ)-(src (e v)).val<48*k+96 at hb
   rw [hd]
   omega
 }
 have hg:SignedGap (8*k+16) (diff (e.trans src)):=by
  intro v
  change diff (e.trans src) v≤-((8*k+16:ℕ):ℤ)∨((8*k+16:ℕ):ℤ)≤ diff (e.trans src) v
  rw [hd]
  exact C3.BothGap.CS.z226 k hk (e v)
 refine ⟨by omega,by omega,Or.inl ⟨st,?_,?_⟩⟩
 ·intro v
  have hv:=hg v
  change diff (e.trans src) v≤0∨((8*k+16:ℕ):ℤ)≤ diff (e.trans src) v
  rcases hv with hv|hv <;> omega
 ·intro v
  have hv:=hg v
  change 0≤ diff (e.trans src) v∨diff (e.trans src) v≤-((8*k+16:ℕ):ℤ)
  rcases hv with hv|hv <;> omega
end C3.G.BothSources
namespace C3.TS
open C3.G C3.B
def z227 {s P G:ℕ} (e:Vert (fun _:Fin s=>3)≃ Fin (3*s))
  (hi:Injective (diff e)) (hp:Y1 P (diff e)) (hg:Y0 G (diff e)):
  Y4 s P G:=by
 let a:Vert (fun _:Fin s=>3)≃ Fin s×Fin 3:=Equiv.sigmaEquivProd (Fin s) (Fin 3)
 let f:=a.symm.trans e
 have hd:∀v,delta f v=diff e (a.symm v):=by
  rintro ⟨i,j⟩
  fin_cases j <;> rfl
 refine ⟨f,?_,?_,?_⟩
 ·intro v w he
  apply a.symm.injective
  apply hi
  simpa only [hd] using he
 ·intro v;simpa only [hd] using hp (a.symm v)
 ·intro v;simpa only [hd] using hg (a.symm v)
def dual_list {s P G:ℕ} (hs:Y4 s P G):Y36 (List.replicate s 3) P G:=by
 obtain ⟨e,hi,hp,hg⟩:=hs
 let a:Vert (fun _:Fin s=>3)≃ Fin s×Fin 3:=Equiv.sigmaEquivProd (Fin s) (Fin 3)
 let f:=a.trans e
 have hd:∀v,diff f v=delta e (a v):=by
  rintro ⟨i,j⟩
  change ((e (i,rot j)).val:ℤ)-(e (i,j)).val=
   ((e (i,j+1)).val:ℤ)-(e (i,j)).val
  rw [z29,finRotate_apply]
 have hf:Injective (diff f):=by
  intro v w he
  apply a.injective
  apply hi
  simpa only [hd] using he
 have hP:Y1 P (diff f):=by intro v;simpa only [hd] using hp (a v)
 have hG:Y0 G (diff f):=by intro v;simpa only [hd] using hg (a v)
 simpa using Y36.ofFn f hf hP hG
end C3.TS
namespace C3.TC
def z228:BasesRealized:=by
 intro i
 fin_cases i
 ·exact C3.TS.Y4.Y20 C3.TS.z178
 ·exact C3.TS.Y4.Y20 C3.TS.z179
 ·exact C3.TS.Y4.Y20 C3.TS.z180
 ·exact C3.TS.Y4.Y20 C3.TS.z181
 ·exact C3.TS.Y4.Y20 C3.TS.z182
 ·exact C3.TS.Y4.Y20 C3.TS.z183
 ·exact C3.TS.Y4.Y20 C3.TS.z184
 ·exact C3.TS.Y4.Y20 C3.TS.z185
 ·exact C3.TS.Y4.Y20 C3.TS.z186
 ·exact C3.TS.Y4.Y20 C3.TS.z187
 ·exact C3.TS.Y4.Y20 C3.TS.z188
 ·exact C3.TS.Y4.Y20 C3.TS.z189
 ·exact C3.TS.Y4.Y20 C3.TS.z190
 ·exact C3.TS.Y4.Y20 C3.TS.z191
 ·exact C3.TS.Y4.Y20 C3.TS.z192
 ·exact C3.TS.Y4.Y20 C3.TS.z193
 ·exact C3.TS.Y4.Y20 C3.TS.z194
 ·exact C3.TS.Y4.Y20 C3.TS.z195
 ·exact C3.TS.Y4.Y20 C3.TS.z196
 ·exact C3.TS.Y4.Y20 C3.TS.z197
 ·exact C3.TS.Y4.Y20 C3.TS.z198
 ·exact C3.TS.Y4.Y20 C3.TS.z199
 ·exact C3.TS.Y4.Y20 C3.TS.z200
 ·exact C3.TS.Y4.Y20 C3.TS.z201
 ·exact C3.TS.Y4.Y20 C3.TS.z202
 ·exact C3.TS.z227 C3.C.tri32.state.f C3.C.tri32.state.inj C3.C.tri32.Y39 C3.C.tri32.Y40
 ·exact C3.TS.z227 C3.C.tri38.state.f C3.C.tri38.state.inj C3.C.tri38.Y39 C3.C.tri38.Y40
def Code.actual (c:Code):C3.TS.Y4 c.size c.pgap c.ngap:=Code.sound z228 c
end C3.TC
namespace C3.G
open C3.B
def Y37.dual {q N R P Q:ℕ} {L:Fin q→ℕ} (st:Y37 L N R)
  (hp:Y1 P (diff st.f)) (hq:Y0 Q (diff st.f)) (hP:2*P≤ N) (hQ:2*Q≤ N):
  Y32 P Q L N R:=by
 have hr:=st.room
 exact ⟨by omega,by omega,Or.inl ⟨st,hp,hq⟩⟩
def z229 {q P Q:ℕ} (hs:Y32 P Q (fun _:Fin q=>5) (5*q) q)
  (H:Fin q→ℕ) (hm:∀i j,i.val≤ j.val→ H j≤ H i):
  Y36 (List.ofFn (fun i=>5+2*H i)) P Q:=by
 let m:=∑i:Fin q,H i
 have hmax:∀i,H i≤ m:=by intro i;exact Finset.single_le_sum (fun j hj=>Nat.zero_le (H j)) (Finset.mem_univ i)
 have ht:Terminal H q:=by intro i hi;have hj:=i.isLt;omega
 obtain ⟨K,f,hi,hp,hq⟩:=z134 m H hm hmax hs ht
 exact Y36.ofFn f hi hp hq
end C3.G
namespace C3.FC
open C3.G
def Code.actual (c:Code):Y32 c.pgap c.ngap (fun _:Fin c.size=>5) (5*c.size) c.size:=by
 cases c with
 | finite i=>
  fin_cases i
  ·exact C3.C.five1.state.dual C3.C.five1.Y39 C3.C.five1.Y40 (by decide) (by decide)
  ·exact C3.C.five2.state.dual C3.C.five2.Y39 C3.C.five2.Y40 (by decide) (by decide)
  ·exact C3.C.five3.state.dual C3.C.five3.Y39 C3.C.five3.Y40 (by decide) (by decide)
  ·exact C3.C.five4.state.dual C3.C.five4.Y39 C3.C.five4.Y40 (by decide) (by decide)
  ·exact C3.C.five5.state.dual C3.C.five5.Y39 C3.C.five5.Y40 (by decide) (by decide)
  ·exact C3.C.five6.state.dual C3.C.five6.Y39 C3.C.five6.Y40 (by decide) (by decide)
  ·exact C3.C.five7.state.dual C3.C.five7.Y39 C3.C.five7.Y40 (by decide) (by decide)
  ·exact C3.C.five8.state.dual C3.C.five8.Y39 C3.C.five8.Y40 (by decide) (by decide)
  ·exact C3.C.five9.state.dual C3.C.five9.Y39 C3.C.five9.Y40 (by decide) (by decide)
  ·exact C3.C.five10.state.dual C3.C.five10.Y39 C3.C.five10.Y40 (by decide) (by decide)
  ·exact C3.C.five11.state.dual C3.C.five11.Y39 C3.C.five11.Y40 (by decide) (by decide)
  ·exact C3.C.five13.state.dual C3.C.five13.Y39 C3.C.five13.Y40 (by decide) (by decide)
  ·exact C3.C.five15.state.dual C3.C.five15.Y39 C3.C.five15.Y40 (by decide) (by decide)
  ·exact C3.C.five19.state.dual C3.C.five19.Y39 C3.C.five19.Y40 (by decide) (by decide)
  ·exact C3.C.five26.state.dual C3.C.five26.Y39 C3.C.five26.Y40 (by decide) (by decide)
  ·exact C3.C.five29.state.dual C3.C.five29.Y39 C3.C.five29.Y40 (by decide) (by decide)
  ·exact C3.C.five30.state.dual C3.C.five30.Y39 C3.C.five30.Y40 (by decide) (by decide)
  ·exact C3.C.five33.state.dual C3.C.five33.Y39 C3.C.five33.Y40 (by decide) (by decide)
  ·exact C3.C.five36.state.dual C3.C.five36.Y39 C3.C.five36.Y40 (by decide) (by decide)
  ·exact C3.C.five38.state.dual C3.C.five38.Y39 C3.C.five38.Y40 (by decide) (by decide)
  ·exact C3.C.five42.state.dual C3.C.five42.Y39 C3.C.five42.Y40 (by decide) (by decide)
  ·exact C3.C.five50.state.dual C3.C.five50.Y39 C3.C.five50.Y40 (by decide) (by decide)
 | uniform k=>exact BothSources.dual_cr0 k (Nat.zero_le _)
end C3.FC
namespace C3.CC
open C3.G
inductive Atom
 | balanced (h:ℕ)
 | frame (i:Fin 38)
def Atom.count:Atom→ℕ
 | .balanced h=>4*h+2
 | .frame i=>C3.O.Frames.count i
def Atom.cost:Atom→ℕ
 | .balanced h=>5*h+3
 | .frame i=>C3.O.Frames.cost i
def Atom.gain:Atom→ℕ
 | .balanced h=>h+1
 | .frame i=>C3.O.Frames.gain i
def Atom.allowed:Atom→ Bool
 | .balanced h=>decide ((2*h+1)%3≠0)
 | .frame _=>true
def Atom.rule (a:Atom) (hAllow:a.allowed=true):Y33 a.cost a.count a.gain:=by
 cases a with
 | balanced n=>exact z149 n (of_decide_eq_true hAllow)
 | frame i=>exact O.rule (C3.O.Frames.certificate i)
def total:List Atom→ℕ
 | []=>0
 | a::as=>a.count+total as
def verify (B G:ℕ):List Atom→ Bool
 | []=>decide (B≤ G)
 | a::as=>a.allowed &&(decide (a.cost≤ G) &&verify B a.gain as)
def z160 (xs:List Atom) (B:ℕ):∀G,verify B G xs=true→ Y34 B G (total xs):=by
 induction xs with
 | nil=>intro G h;exact .nil G (of_decide_eq_true h)
 | cons a as ih=>
  intro G h
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  exact .step (a.rule h.1) h.2.1 (ih _ h.2.2)
structure Plan where
 flip:Bool
 first:List Atom
 second:List Atom
def Plan.valid (p:Plan) (B P Q R:ℕ):Bool:=
 decide (total p.first+total p.second=R) &&
  (verify 0 (if p.flip then P else Q) p.first &&
   verify B (if p.flip then Q else P) p.second)
def Plan.sound {p:Plan} {B P Q R:ℕ} (h:p.valid B P Q R=true):Y35 B P Q R:=by
 cases hf:p.flip with
 | false=>
  simp [Plan.valid,hf] at h
  exact Or.inl ⟨total p.first,total p.second,h.1,
   z160 p.first 0 Q h.2.1,z160 p.second B P h.2.2⟩
 | true=>
  simp [Plan.valid,hf] at h
  exact Or.inr ⟨total p.first,total p.second,h.1,
   z160 p.first 0 P h.2.1,z160 p.second B Q h.2.2⟩
def z231 {B B' P Q R:ℕ} (h:Y35 B P Q R) (hB:B'≤ B):Y35 B' P Q R:=by
 rcases h with ⟨a,b,he,pa,pb⟩|⟨a,b,he,pa,pb⟩
 ·exact Or.inl ⟨a,b,he,pa,pb.weaken hB⟩
 ·exact Or.inr ⟨a,b,he,pa,pb.weaken hB⟩
inductive Available (B M m:ℕ):Prop
 | dense (c:C3.TC.Code) (hm:c.size+m≤ M)
  (plan:Y35 B c.pgap c.ngap (M-c.size)):Available B M m
 | sparse (c:C3.FC.Code) (hm:c.size≤ m) (hmM:m≤ M)
  (plan:Y35 B c.pgap c.ngap (M-c.size)):Available B M m
def Available.weaken {B B' M m:ℕ} (h:Available B M m) (hB:B'≤ B):Available B' M m:=by
 cases h with
 | dense c hm plan=>exact .dense c hm (z231 plan hB)
 | sparse c hm hmM plan=>exact .sparse c hm hmM (z231 plan hB)
structure Dense where
 source:C3.TC.Code
 plan:Plan
structure Sparse where
 source:C3.FC.Code
 plan:Plan
def Dense.valid (c:Dense) (B M:ℕ):Bool:=
 decide (c.source.size≤ M) &&c.plan.valid B c.source.pgap c.source.ngap (M-c.source.size)
def Sparse.valid (c:Sparse) (B M:ℕ):Bool:=
 decide (c.source.size≤ M) &&c.plan.valid B c.source.pgap c.source.ngap (M-c.source.size)
def Dense.sound {c:Dense} {B M m:ℕ} (h:c.valid B M=true) (hm:c.source.size+m≤ M):
  Available B M m:=by
 simp only [Dense.valid,Bool.and_eq_true,decide_eq_true_eq] at h
 exact .dense c.source hm (Plan.sound h.2)
def Sparse.sound {c:Sparse} {B M m:ℕ} (h:c.valid B M=true) (hm:c.source.size≤ m)
  (hmM:m≤ M):Available B M m:=by
 simp only [Sparse.valid,Bool.and_eq_true,decide_eq_true_eq] at h
 exact .sparse c.source hm hmM (Plan.sound h.2)
structure Row where
 dense:Option Dense
 sparse:Option Sparse
def optionValid {α:Type*} (f:α→ Bool):Option α→ Bool
 | none=>true
 | some a=>f a
def Row.valid (r:Row) (B M:ℕ):Bool:=
 optionValid (fun c:Dense=>c.valid B M) r.dense &&
  optionValid (fun c:Sparse=>c.valid B M) r.sparse
def Row.lower (r:Row) (M:ℕ):ℕ:=match r.dense with
 | none=>0
 | some c=>M-c.source.size+1
def Row.upper (r:Row) (M:ℕ):ℕ:=match r.sparse with
 | none=>M+1
 | some c=>c.source.size
def Row.below {r:Row} {B M m:ℕ} (h:r.valid B M=true) (hm:m< r.lower M):Available B M m:=by
 cases hd:r.dense with
 | none=>simp only [Row.lower,hd] at hm;omega
 | some c=>
  have hv:c.valid B M=true:=by
   have hh:=h
   simp only [Row.valid,Bool.and_eq_true] at hh
   simpa only [hd,optionValid] using hh.1
  have hn:=hv
  simp only [Dense.valid,Bool.and_eq_true,decide_eq_true_eq] at hn
  apply Dense.sound hv
  simp only [Row.lower,hd] at hm
  omega
def Row.above {r:Row} {B M m:ℕ} (h:r.valid B M=true) (hm:r.upper M≤ m) (hmM:m≤ M):
  Available B M m:=by
 cases hs:r.sparse with
 | none=>simp only [Row.upper,hs] at hm;omega
 | some c=>
  have hv:c.valid B M=true:=by
   have hh:=h
   simp only [Row.valid,Bool.and_eq_true] at hh
   simpa only [hs,optionValid] using hh.2
  apply Sparse.sound hv _ hmM
  simpa only [Row.upper,hs] using hm
def Row.outside {r:Row} {B M m:ℕ} (h:r.valid B M=true)
  (hm:m< r.lower M∨r.upper M≤ m) (hmM:m≤ M):Available B M m:=by
 rcases hm with hm|hm
 ·exact Row.below h hm
 ·exact Row.above h hm hmM
end C3.CC
namespace C3.CC
open C3.CT
def knowns:List (ℕ×ℕ×ℕ):=[(2,0,1),(3,0,1),(3,1,0),(3,1,1),(5,2,0),(5,2,1),(6,2,1),(6,3,0),(6,3,1),(7,2,1),(7,3,0),(7,3,1),(8,2,1),(8,3,0),(8,3,1),(8,4,1),(9,2,1),(9,3,0),(9,3,1),(9,4,0),(9,4,1),(9,5,1),(10,2,1),(10,3,1),(10,4,1),(10,5,0),(10,5,1),(10,6,1),(11,6,0),(11,6,1),(11,7,1),(12,6,0),(12,6,1),(12,7,0),(12,7,1),(12,8,1),(13,7,0),(13,7,1),(13,8,0),(13,8,1),(13,9,1),(14,7,1),(14,8,0),(14,8,1),(15,8,0),(15,8,1),(16,8,1),(17,9,1),(20,10,1)]
def Known (M m e:ℕ):Prop:=(M,m,e)∈knowns
instance knownDecidable (M m e:ℕ):Decidable (Known M m e):=by unfold Known;infer_instance
def ordinaryHoles (r:Row) (M:ℕ):Bool:=
 Y12 (min (M+1) (r.upper M)-r.lower M)
  (fun j=>decide (Known M (r.lower M+j) 0))
def z232 {r:Row} {M m:ℕ} (hv:r.valid 0 M=true)
  (hh:ordinaryHoles r M=true) (hm:m≤ M):Known M m 0∨Available 0 M m:=by
 by_cases hlow:m< r.lower M
 ·exact Or.inr (Row.below hv hlow)
 by_cases hup:r.upper M≤ m
 ·exact Or.inr (Row.above hv hup hm)
 have hj:m-r.lower M< min (M+1) (r.upper M)-r.lower M:=by omega
 have he:=z204 hh (m-r.lower M) hj
 have hn:Known M (r.lower M+(m-r.lower M)) 0:=of_decide_eq_true he
 have heq:r.lower M+(m-r.lower M)=m:=by omega
 rw [heq] at hn
 exact Or.inl hn
def fourHoles (r:Row) (M:ℕ):Bool:=
 (if r.lower (M-1)=0∧0< r.upper (M-1) then decide (Known M 0 1) else true) &&
 ((if r.lower (M-1)≤ M-1∧M-1< r.upper (M-1) then decide (Known M M 1) else true) &&
  Y12 (min M (r.upper (M-1))-(r.lower (M-1)+1))
   (fun j=>decide (Known M (r.lower (M-1)+1+j) 1)))
def z233 {r:Row} {M m:ℕ} (hM:2≤ M) (hm:m≤ M)
  (hv:r.valid 2 (M-1)=true) (hh:fourHoles r M=true):
  Known M m 1∨(m< M∧Available 2 (M-1) m)∨
   (0< m∧Available 2 (M-1) (m-1)):=by
 have hparts:=hh
 simp only [fourHoles,Bool.and_eq_true] at hparts
 by_cases hz:m=0
 ·subst m
  by_cases hout:0< r.lower (M-1)∨r.upper (M-1)≤0
  ·exact Or.inr (Or.inl ⟨by omega,Row.outside hv hout (by omega)⟩)
  ·have hc:r.lower (M-1)=0∧0< r.upper (M-1):=by omega
   have hk:=hparts.1
   rw [if_pos hc] at hk
   exact Or.inl (of_decide_eq_true hk)
 by_cases hfull:m=M
 ·subst m
  by_cases hout:M-1< r.lower (M-1)∨r.upper (M-1)≤ M-1
  ·exact Or.inr (Or.inr ⟨by omega,Row.outside hv hout (le_refl _)⟩)
  ·have hc:r.lower (M-1)≤ M-1∧M-1< r.upper (M-1):=by omega
   have hk:=hparts.2.1
   rw [if_pos hc] at hk
   exact Or.inl (of_decide_eq_true hk)
 by_cases htri:m< r.lower (M-1)∨r.upper (M-1)≤ m
 ·exact Or.inr (Or.inl ⟨by omega,Row.outside hv htri (by omega)⟩)
 by_cases hlong:m-1< r.lower (M-1)∨r.upper (M-1)≤ m-1
 ·exact Or.inr (Or.inr ⟨by omega,Row.outside hv hlong (by omega)⟩)
 have hj:m-(r.lower (M-1)+1)< min M (r.upper (M-1))-(r.lower (M-1)+1):=by omega
 have he:=z204 hparts.2.2 (m-(r.lower (M-1)+1)) hj
 have hk:Known M (r.lower (M-1)+1+(m-(r.lower (M-1)+1))) 1:=of_decide_eq_true he
 have heq:r.lower (M-1)+1+(m-(r.lower (M-1)+1))=m:=by omega
 rw [heq] at hk
 exact Or.inl hk
structure PairRow where
 ordinary:Row
 retained:Row
def PairRow.valid (r:PairRow) (n:ℕ):Bool:=
 r.ordinary.valid 0 n &&(r.retained.valid 2 n &&
  ((if 3≤ n then ordinaryHoles r.ordinary n else true) &&
   (if 1≤ n then fourHoles r.retained (n+1) else true)))
def PairRow.z234 {r:PairRow} {n m:ℕ} (h:r.valid n=true)
  (hn:3≤ n) (hm:m≤ n):Known n m 0∨Available 0 n m:=by
 have hh:=h
 simp only [PairRow.valid,Bool.and_eq_true] at hh
 have hholes:=hh.2.2.1
 rw [if_pos hn] at hholes
 exact z232 hh.1 hholes hm
def PairRow.z235 {r:PairRow} {n m:ℕ} (h:r.valid n=true)
  (hn:1≤ n) (hm:m≤ n+1):Known (n+1) m 1∨
   (m< n+1∧Available 2 n m)∨(0< m∧Available 2 n (m-1)):=by
 have hh:=h
 simp only [PairRow.valid,Bool.and_eq_true] at hh
 have hholes:=hh.2.2.2
 rw [if_pos hn] at hholes
 have hvalid:(r.retained).valid 2 ((n+1)-1)=true:=by simpa using hh.2.1
 have hout:=z233 (M:=n+1) (by omega) hm hvalid hholes
 simpa using hout
end C3.CC
namespace C3.CC.PackedCensus
open C3.CT
def choice0 (r:ℕ):ℕ:=get 10 (fun b=>(if b < 156 then (if b < 78 then (if b < 39 then (if b < 19 then (if b < 9 then (if b < 4 then (if b < 2 then (if b < 1 then 0x802004010002600000 else 0xa429020280a00501003) else (if b < 3 then 0x340d0340d0380a02829 else 0xb02c04c2c0401003c0e)) else (if b < 6 then (if b < 5 then 0x6419058160581605414 else 0x7c2f0bc2f0701b0b819) else (if b < 7 then 0xc431088210802008020 else (if b < 8 then 0xd0320c8320c82509425 else 0xd4340d0340d0340d034)))) else (if b < 14 then (if b < 11 then (if b < 10 then 0xdc370dc370dc350d435 else 0xe0370dc370dc370dc37) else (if b < 12 then 0xe83a0e83a0e8380e038 else (if b < 13 then 0xec3b0ec3a0e83a0e83a else 0xf43d0f43d0f43d0f43b))) else (if b < 16 then (if b < 15 then 0xf83e1003e0f83e0f83d else 0x1004010040100400f83e) else (if b < 17 then 0x10441104411044010040 else (if b < 18 then 0x10c4310c4310c4310c43 else 0x11846110441104410c43))))) else (if b < 29 then (if b < 24 then (if b < 21 then (if b < 20 then 0x11c46118461184611846 else 0x1244911c4711c4711846) else (if b < 22 then 0x12849124491244912449 else (if b < 23 then 0x1304c1304c1284a1284a else 0x1304c1304c1304c1304c))) else (if b < 26 then (if b < 25 then 0x13c4f13c4f1344d1344d else 0x140501405013c4f13c4f) else (if b < 27 then 0x14852148521405014050 else (if b < 28 then 0x14c5314c531485214852 else 0x15455154551545515453)))) else (if b < 34 then (if b < 31 then (if b < 30 then 0x15856158551545515455 else 0x16058160581605816056) else (if b < 32 then 0x16c5b164591645916458 else (if b < 33 then 0x16c5b16c5b16c5b16c5b else 0x1785c1705c1705c16c5b))) else (if b < 36 then (if b < 35 then 0x1785e1785e1785e1785e else 0x1846117c5f17c5f17c5f) else (if b < 37 then 0x18862184611846118461 else (if b < 38 then 0x19064190621886218862 else 0x19064190641906419064)))))) else (if b < 58 then (if b < 48 then (if b < 43 then (if b < 41 then (if b < 40 then 0x19c6719c651946519464 else 0x1a0681a06719c6719c67) else (if b < 42 then 0x1a86a1a86a1a86a1a868 else 0x1b46d1b46b1ac6b1ac6a)) else (if b < 45 then (if b < 44 then 0x1b86e1b86d1b46d1b46d else 0x1b86e1b86e1b86e1b86e) else (if b < 46 then 0x1c0701c0701c0701c06e else (if b < 47 then 0x1cc731cc711c4711c470 else 0x1cc731cc731cc731cc73)))) else (if b < 53 then (if b < 50 then (if b < 49 then 0x1d8761d8741d0741d073 else 0x1dc771dc761d8761d876) else (if b < 51 then 0x1e4791e4791e4791e477 else (if b < 52 then 0x1f07c1f07a1e87a1e879 else 0x1f47d1f47c1f07c1f07c))) else (if b < 55 then (if b < 54 then 0x1f47d1f47d1f47d1f47d else 0x1fc7f1fc7d1f47d1f47d) else (if b < 56 then 0x200802007f1fc7f1fc7f else (if b < 57 then 0x20882208822088220880 else 0x20c8320c822088220882))))) else (if b < 68 then (if b < 63 then (if b < 60 then (if b < 59 then 0x21485214852148521483 else 0x22088220862188621885) else (if b < 61 then 0x22489224882208822088 else (if b < 62 then 0x22c8b22c8b22c8b22c89 else 0x2308c2308c2308c2308b))) else (if b < 65 then (if b < 64 then 0x2388c2308c2308c2308c else 0x23c8e2388e2388e2388e) else (if b < 66 then 0x24491244912448f23c8f else (if b < 67 then 0x24891244912449124491 else 0x25094250942509224892)))) else (if b < 73 then (if b < 70 then (if b < 69 then 0x25c95254952549425094 else 0x2609725c9725c9725c97) else (if b < 71 then 0x2689a2689a2689826098 else (if b < 72 then 0x26c9b26c9b26c9a2689a else 0x2749b26c9b26c9b26c9b))) else (if b < 75 then (if b < 74 then 0x2789d2749d2749d2749d else 0x280a0280a02809e2789e) else (if b < 76 then 0x284a0280a0280a0280a0 else (if b < 77 then 0x284a1284a1280a0280a0 else 0x28ca328ca3290a328ca3))))))) else (if b < 117 then (if b < 97 then (if b < 87 then (if b < 82 then (if b < 80 then (if b < 79 then 0x29ca6298a6290a4290a4 else 0x29ca729ca7298a6298a6) else (if b < 81 then 0x2a4a92a4a92a8a92a4a9 else 0x2a8aa2a8aa2a8aa2a8aa)) else (if b < 84 then (if b < 83 then 0x2b0ac2b0aa2a8aa2a8aa else 0x2b4ad2b4ac2b0ac2b0ac) else (if b < 85 then 0x2bcaf2bcaf2bcaf2bcad else (if b < 86 then 0x2c0b02bcaf2bcaf2bcaf else 0x2c8b22c8b22c8b22c0b0)))) else (if b < 92 then (if b < 89 then (if b < 88 then 0x2d4b52ccb32ccb32c8b2 else 0x2d8b62d4b52d4b52d4b5) else (if b < 90 then 0x2e0b82e0b82e0b82d8b6 else (if b < 91 then 0x2e4b92e4b92e4b92e0b8 else 0x2e4b92e4b92e4b92e4b9))) else (if b < 94 then (if b < 93 then 0x2ecbb2ecbb2ecbb2ecbb else 0x2f8be2f8be2f0bc2f0bc) else (if b < 95 then 0x2f8be2f8be2f8be2f8be else (if b < 96 then 0x304c1304c12fcbf2fcbf else 0x308c2308c2304c1304c1))))) else (if b < 107 then (if b < 102 then (if b < 99 then (if b < 98 then 0x310c4310c4310c4310c4 else 0x31cc731cc7314c5314c5) else (if b < 100 then 0x320c8320c831cc731cc7 else (if b < 101 then 0x320c8320c8320c8320c8 else 0x328ca328ca320c8328c8))) else (if b < 104 then (if b < 103 then 0x32ccb334cb328ca32cca else 0x334cd334cd334cd334cd) else (if b < 105 then 0x338ce338ce334cd334cd else (if b < 106 then 0x340d0340d0340d0340d0 else 0x34cd334cd3344d1344d1)))) else (if b < 112 then (if b < 109 then (if b < 108 then 0x350d4350d434cd334cd3 else 0x358d6358d6358d6358d6) else (if b < 110 then 0x35cd735cd735cd735cd7 else (if b < 111 then 0x364d9364d735cd735cd7 else 0x368da368d9364d9364d9))) else (if b < 114 then (if b < 113 then 0x370dc370dc370dc370da else 0x374dd370dc370dc370dc) else (if b < 115 then 0x37cdf37cdf37cdf374dd else (if b < 116 then 0x388e2380e0380e037cdf else 0x38ce3388e2388e2388e2)))))) else (if b < 136 then (if b < 126 then (if b < 121 then (if b < 119 then (if b < 118 then 0x394e5394e5394e538ce3 else 0x398e6398e6398e6394e5) else (if b < 120 then 0x398e6398e6398e6398e6 else 0x3a0e83a0e83a0e8398e6)) else (if b < 123 then (if b < 122 then 0x3aceb3a4e93a4e93a0e8 else 0x3aceb3aceb3aceb3aceb) else (if b < 124 then 0x3b8ee3b0ec3b0ec3aceb else (if b < 125 then 0x3bcef3b8ee3b8ee3b8ee else 0x3c4f13c4f13c4f13bcef)))) else (if b < 131 then (if b < 128 then (if b < 127 then 0x3d0f43c8f23c8f23c4f1 else 0x3d4f53d0f43d0f43d0f4) else (if b < 129 then 0x3d4f53d4f53d4f53d4f5 else (if b < 130 then 0x3dcf73dcf73dcf73d4f5 else 0x3e8fa3e0f83e0f83dcf7))) else (if b < 133 then (if b < 132 then 0x3e8fa3e8fa3e8fa3e8fa else 0x3ecfb3e8fa3e8fa3e8fa) else (if b < 134 then 0x3f4fd3f4fd3f4fd3ecfb else (if b < 135 then 0x401003f8fe3f8fe3f4fd else 0x40501401004010040100))))) else (if b < 146 then (if b < 141 then (if b < 138 then (if b < 137 then 0x40d0340d0340d0340501 else 0x41104411044110440d03) else (if b < 139 then 0x41906411044110441104 else (if b < 140 then 0x41d07419064190641906 else 0x42509425094250941d07))) else (if b < 143 then (if b < 142 then 0x42909425094250942509 else 0x4310c4310c4310a4290a) else (if b < 144 then 0x43d0d4350d4350c4310c else (if b < 145 then 0x4410f43d0f43d0f43d0f else 0x44912449124491044110)))) else (if b < 151 then (if b < 148 then (if b < 147 then 0x44d1344d1344d1244912 else 0x44d1344d1344d1344d13) else (if b < 149 then 0x45515455154551344d13 else (if b < 150 then 0x46116459164591545515 else 0x46118461184611846118))) else (if b < 153 then (if b < 152 then 0x46d19465194651846118 else 0x4711b46d1b46d1b46d1b) else (if b < 154 then 0x4791e4791e4791c4711c else (if b < 155 then 0x4851f47d1f47d1e4791e else 0x48921485214852148521)))))))) else (if b < 234 then (if b < 195 then (if b < 175 then (if b < 165 then (if b < 160 then (if b < 158 then (if b < 157 then 0x48922489224892248922 else 0x49124491244912248922) else (if b < 159 then 0x49d25495254952449124 else 0x49d2749d2749d2749d27)) else (if b < 162 then (if b < 161 then 0x4a1284a12849d2749d27 else 0x4a92a4a92a4a92a4a92a) else (if b < 163 then 0x4b52d4b52d4ad2b4ad2b else (if b < 164 then 0x4b92e4b92e4b52d4b52d else 0x4c1304c1304c1304c130)))) else (if b < 170 then (if b < 167 then 0x4c5314c5314c5314c531 else (if b < 168 then 0x4cd334cd334cd334cd33 else (if b < 169 then 0x4d9364d9364d1344d134 else 0x4d9364d9364d9364d936))) else (if b < 172 then (if b < 171 then 0x4e5394e5374dd374dd36 else 0x4e93a4e9394e5394e539) else (if b < 173 then 0x4f13c4f13c4f13c4f13a else (if b < 174 then 0x4fd3f4fd3d4f53d4f53c else 0x501405013f4fd3f4fd3f))))) else (if b < 185 then (if b < 180 then (if b < 177 then (if b < 176 then 320 else 0) else 0) else 0) else 0)) else 0) else 0))) (r)
def choice2 (r:ℕ):ℕ:=get 10 (fun b=>(if b < 156 then (if b < 78 then (if b < 39 then (if b < 19 then (if b < 9 then (if b < 4 then (if b < 2 then (if b < 1 then 0x1003008010000000000 else 47269791593117253637) else (if b < 3 then 0x3c0e0340d0000002800 else 0x542c04c1304c2c04010)) else (if b < 6 then (if b < 5 then 0xb800000000580000000 else 34954574158626843) else (if b < 7 then 55169131977146368 else (if b < 8 then 54975581426688 else 57174604644352)))) else (if b < 14 then (if b < 11 then (if b < 10 then 53 else 60473139527680) else (if b < 12 then 56 else (if b < 13 then 0xec00000000e80000000 else 0xf400000000000000000))) else (if b < 16 then (if b < 15 then 0xf83e000000f80000000 else 0) else (if b < 17 then 73183493944770624 else (if b < 18 then 0x10c00000000000000000 else 73014444032))))) else (if b < 29 then (if b < 24 then (if b < 21 then (if b < 20 then 0 else 78065325572096) else (if b < 22 then 0 else (if b < 23 then 75776 else 0))) else (if b < 26 then (if b < 25 then 78848 else 80896) else (if b < 27 then 81920 else (if b < 28 then 95692484882368382976 else 0)))) else (if b < 34 then (if b < 31 then (if b < 30 then 99151249396277968896 else 101457092405402533888) else (if b < 32 then 95563022336 else (if b < 33 then 0x16c00000000000000000 else 101155069755392))) else (if b < 36 then (if b < 35 then 0 else 102005473280) else (if b < 37 then 0 else (if b < 38 then 105226698752 else 0)))))) else (if b < 58 then (if b < 48 then (if b < 43 then (if b < 41 then (if b < 40 then 105906176 else 119903836479220088832) else (if b < 42 then 122209679488325779456 else 112197632)) else (if b < 45 then (if b < 44 then 114294784 else 126821365506753167360) else (if b < 46 then 129127208515966861312 else (if b < 47 then 118489088 else 132585973029787402240)))) else (if b < 53 then (if b < 50 then (if b < 49 then 121634816 else 137197659048214790144) else (if b < 51 then 0 else (if b < 52 then 127926272 else 0))) else (if b < 55 then (if b < 54 then 0 else 131072000) else (if b < 56 then 147573952589809582080 else (if b < 57 then 0 else 151032717103633268736))))) else (if b < 68 then (if b < 63 then (if b < 60 then (if b < 59 then 153338560112710647808 else 140509184) else (if b < 61 then 157950246131280642048 else (if b < 62 then 160256089140351729664 else 0))) else (if b < 65 then (if b < 64 then 157625986957967360 else 0) else (if b < 66 then 146432 else (if b < 67 then 163255486492180480 else 149504)))) else (if b < 73 then (if b < 70 then (if b < 69 then 167759086119550976 else 170010885933236224) else (if b < 71 then 155648 else (if b < 72 then 157696 else 174514485560606720))) else (if b < 75 then (if b < 74 then 176766285374291968 else 161792) else (if b < 76 then 0 else (if b < 77 then 181269885001826464 else 183700905210675200))))))) else (if b < 117 then (if b < 97 then (if b < 87 then (if b < 82 then (if b < 80 then (if b < 79 then 167936 else 188025284442718208) else 0) else (if b < 84 then (if b < 83 then 178257920 else 199455420296984526848) else (if b < 85 then 0 else (if b < 86 then 0x2c000000002bc0000000 else 0x2c800000000000000000)))) else (if b < 92 then (if b < 89 then (if b < 88 then 192199786496 else 0x2d800000002d40000000) else 0) else 0)) else (if b < 107 then (if b < 102 then 0 else (if b < 104 then 0 else (if b < 105 then 214958080 else (if b < 106 then 0 else 219152384)))) else 0)) else 0)) else 0)) (r)
def atom (n:ℕ):Atom:=if h:n<38 then .frame ⟨n,h⟩ else .balanced (n-38)
def trace (B:ℕ):ℕ→ℕ→ List Atom
 | 0,_=>[]
 | fuel+1,r=>if r=0 then [] else
  let a:=atom (if B=0 then choice0 r else choice2 r)
  a::trace B fuel (r-a.count)
def plan (B R n:ℕ):Plan:=
 ⟨decide (n%2=1),trace 0 16 (n/2),trace B 16 (R-n/2)⟩
def five:ℕ→ C3.TC.Code→ C3.TC.Code
 | 0,c=>c
 | n+1,c=>five n (.five c)
def seven:ℕ→ C3.TC.Code→ C3.TC.Code
 | 0,c=>c
 | n+1,c=>seven n (.seven c)
def triangle (n:ℕ):C3.TC.Code:=
 seven (n/216%8) (five (n/27%8) (.base ⟨n%27,Nat.mod_lt _ (by decide)⟩))
def dense (B M n:ℕ):Option Dense:=if n%2048=0 then none else
 let c:=triangle (n%2048-1)
 some ⟨c,plan B (M-c.size) (n/2048)⟩
def fiveSource (n:ℕ):C3.FC.Code:=if h:n<22 then .finite ⟨n,h⟩ else .uniform (n-22)
def sparse (B M n:ℕ):Option Sparse:=if n%256=0 then none else
 let c:=fiveSource (n%256-1)
 some ⟨c,plan B (M-c.size) (n/256)⟩
def row (B M n:ℕ):Row:=⟨dense B M (n%2^24),sparse B M (n/2^24)⟩
def pair (M n:ℕ):PairRow:=⟨row 0 M (n%2^45),row 2 M (n/2^45)⟩
def lowCode (M:ℕ):ℕ:=get 90 (fun b=>(if b < 9 then (if b < 4 then (if b < 2 then (if b < 1 then 0x2028004030008100080100080800100a000040020030010200040200080c00400c0040600100600202001002001010004010000080000080000400000000201000001000808000000000040000000000000000000000000000 else 0x20480040400082401c01c0041200100e00009007006000048004038000240180180081400100c004080050060020480040300101c0140140081000100a00406004005002038004040010140080180080c00100e00404002005) else (if b < 3 then 0x70580040600282c030028018160010160080b00c0090050580040500202c02c024010160010120040b00a009004058004050028240240240141200101200809009008004048004048020240200200041400101000409008007 else 0x9068004080038340400380201a00101e00c0d01000d0070680040700403003c0340181a00101a00e0c00e00d0080600040700303003403401c1800101a00a0c00d00c0060600040680382c0300300141800101800c0b00c00b)) else (if b < 6 then (if b < 5 then 0xa070004088040380540440241c00102200e0e0140110080700040980303804804801c1c00102400a0e012011006070004088020380480400141c0010200080e01200f004070004078048340480380141c00101c0100d01100e else 0xa0780040a80585c0680500302e0010280141701901400b0b80040a00485c06404c0282e001028010170180130090b8004098060380600480202e0010260160e01701200c0700040900503805c04402c1c0010240120e016011) else (if b < 7 then 0xc0800040c00803c07c05c02c2000102e01e0f01e0170100780040b80703c07405c03c1e00102e01a0f01c01700e0780040b80603c06c05c0341e00102e0160f01b01600c0780040b80503c06c05402c1e00102c0181701b014 else (if b < 8 then 0x100880e01080784407c08003c2200504001c1101e02000e0880f8100080400780800342203c04001e1001c0200100800040d00704008406403c2003804001a1002001900e0800040c806040080060034200010320161001f018 else 0xe0981201080604c088084034260460420161302102100c09811010809048080084048240420420221201f021011090100108080480780840402403e0420241101d0210120880f0108088440700840442203a0420201101b0dc)))) else (if b < 13 then (if b < 11 then (if b < 10 then 0x140a0138110090500940880502804c044022140240220120a01281100904c08c08805e26048044022130220220120981181100804c09406c0442604404401e130250210100980040d80704c09008403c2604a04201a13023021 else 0x160a81501180a0540b40880542a05c0440261502c0220140a8168110090540ac08804c2a05804402e1402a0220120a81581100b0500a408805c2805404402a140280220160a01481100a05009c0880542805004402814026022) else (if b < 12 then 0x160c81901180a0640c008c054320620460261902f0230140c8180118090640b808c04c3205e0460321502d0230120c81701180c0540b008c0642a05a04602e1502b0230180a81601180b0540a808c05c2a05604602a1502e022 else 0x170b01a81200b0580cc0900582c068048036190330de0150b01981200d0640c837806c320661bc032190310de01a0c81906f00c0640c0378064320621bc02e190330230180c81806f00b0640c808c05c3206604602a19031023)) else (if b < 15 then (if b < 14 then 0x1f0b01e81200f0580ec0900782c07804803c1603a02400e0d01d81200e0580e40900702c0740480361603802401b0b01c81200d0580dc0900682c070048032160360240190b01b81200c0580d40900602c06c04802e16034024 else 0x180d01d81300b0680f809405c3407c1be02a1a03d0250160d01f01280a0680f00940543407a04a0261a03b0250140d01e0128090680e809404c3407604a0221a03e0240120d01d0128080680f40900443407c04803e1603c024) else (if b < 16 then 0x200d02181300f06810409807c3408404c03a1a04002601e0d02081300e0680fc0980743408004c0361a03e02601c0d01f81300d0680f409806c3407c04c0321a03c02601a0d01e81300c0680ec0980643407804c02e1a03e0df else (if b < 17 then 0x130d82301380886c1240980483609404c04a1a0480260110d82481301206811c0980943409004c0461a0460260240d02381301106811409808c3408c04c0421a0440260220d02281301006810c0980843408804c03e1a042026 else 0x603608c1c202c1b0490270170d82501380a86c12009c0583609204e0281b0470270150d82401380986c11809c0503608e04e0241b04a026)))))) (M)
open C3.G
open C3.CT
def step0 (r:ℕ):Atom:=atom (choice0 r)
def fee (r:ℕ):ℕ:=if r=0 then 0 else (step0 r).cost
def pass (r:ℕ):Bool:=
 let a:=step0 r
 (r==0) || (a.allowed && decide (r≠3 ∧ a.count≤r ∧ 0<a.count ∧ r-a.count≠3 ∧ fee (r-a.count) ≤ a.gain))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps0:Y12 176 (fun r=>(0+r)==3 || pass (0+r))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps1:Y12 176 (fun r=>(176+r)==3 || pass (176+r))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps2:Y12 176 (fun r=>(352+r)==3 || pass (352+r))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps3:Y12 176 (fun r=>(528+r)==3 || pass (528+r))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps4:Y12 176 (fun r=>(704+r)==3 || pass (704+r))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps5:Y12 176 (fun r=>(880+r)==3 || pass (880+r))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps6:Y12 176 (fun r=>(1056+r)==3 || pass (1056+r))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem steps7:Y12 169 (fun r=>(1232+r)==3 || pass (1232+r))=true:=by decide +kernel
theorem allSteps (r:ℕ) (hr:r≤1400):(r==3 || pass r)=true:=by
 by_cases h0:r<176
 · have hk:=z204 steps0 (r-0) (by omega)
   rwa [show 0+(r-0)=r by omega] at hk
 by_cases h1:r<352
 · have hk:=z204 steps1 (r-176) (by omega)
   rwa [show 176+(r-176)=r by omega] at hk
 by_cases h2:r<528
 · have hk:=z204 steps2 (r-352) (by omega)
   rwa [show 352+(r-352)=r by omega] at hk
 by_cases h3:r<704
 · have hk:=z204 steps3 (r-528) (by omega)
   rwa [show 528+(r-528)=r by omega] at hk
 by_cases h4:r<880
 · have hk:=z204 steps4 (r-704) (by omega)
   rwa [show 704+(r-704)=r by omega] at hk
 by_cases h5:r<1056
 · have hk:=z204 steps5 (r-880) (by omega)
   rwa [show 880+(r-880)=r by omega] at hk
 by_cases h6:r<1232
 · have hk:=z204 steps6 (r-1056) (by omega)
   rwa [show 1056+(r-1056)=r by omega] at hk
 have hk:=z204 steps7 (r-1232) (by omega)
 rwa [show 1232+(r-1232)=r by omega] at hk
def sound0 (r:ℕ) (hr:r≤1400) (hne:r≠3) (g:ℕ) (hg:fee r≤g):Y34 0 g r:=by
 induction r using Nat.strong_induction_on generalizing g with
 | h r ih=>
   by_cases h:r=0
   · subst r; exact .nil g (Nat.zero_le _)
   have test:=allSteps r hr
   simp only [pass,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,h,hne,false_or] at test
   let a:=step0 r
   have htail:=ih (r-a.count) (by have ht:0<a.count:=test.2.2.2.1;omega) (by omega)
     test.2.2.2.2.1 a.gain test.2.2.2.2.2
   have hg':a.cost≤g:=by simpa [fee,h,a] using hg
   have he:a.count+(r-a.count)=r:=by have ht:a.count≤r:=test.2.2.1;omega
   rw [←he]
   exact .step (a.rule test.1) hg' htail

structure Range where
 last:ℕ
 tri:ℕ
 five:ℕ
 x:ℕ
 y:ℕ
def Range.d (s:Range):C3.TC.Code:=triangle s.tri
def Range.f (s:Range):C3.FC.Code:=fiveSource s.five
def Range.left (s:Range):ℕ:=if s.x%2=1 then s.d.pgap else s.d.ngap
def Range.right (s:Range):ℕ:=if s.x%2=1 then s.d.ngap else s.d.pgap
def term (g r:ℕ):Bool:=decide (r≤1400 ∧ r≠3 ∧ fee r≤g)
def tail (g r:ℕ):Bool:=
 let t:=trace 2 16 r
 (total t==r) && verify 2 g t
def Range.ok (s:Range) (n:ℕ):Bool:=
 decide (n≤ s.last ∧ s.d.size+s.f.size≤n+1 ∧ s.d.size+s.x/2≤n ∧ s.f.size+s.y/2≤n) &&
 tail s.right (n-s.d.size-s.x/2) && tail s.f.pgap (n-s.f.size-s.y/2) &&
 Y12 (s.last+1-n) (fun j=>term s.left (s.x/2+j) && term s.f.ngap (s.y/2+j))
def split (s:Range) (n m:ℕ) (hv:s.ok n=true) (hn:n≤ m) (hm:m≤ s.last)
   (k:ℕ) (hk:k≤ m):Available 2 m k:=by
 simp only [Range.ok,Bool.and_eq_true,decide_eq_true_eq] at hv
 rcases hv with ⟨⟨⟨⟨_,he,hd,hf⟩,td⟩,tf⟩,hb⟩
 have h:=z204 hb (m-n) (by omega)
 simp only [Bool.and_eq_true,term,decide_eq_true_eq] at h
 by_cases hkl:k<s.f.size
 · apply Available.dense s.d (by omega)
   simp only [tail,Bool.and_eq_true,beq_iff_eq] at td
   have a:=sound0 _ h.1.1 h.1.2.1 _ h.1.2.2
   have b:=z160 _ 2 _ td.2
   rw [td.1] at b
   unfold Range.left at a
   unfold Range.right at b
   split at a <;> simp_all only [if_true,if_false]
   · exact Or.inr ⟨_,_,by omega,a,b⟩
   · exact Or.inl ⟨_,_,by omega,a,b⟩
 · apply Available.sparse s.f (by omega) hk
   simp only [tail,Bool.and_eq_true,beq_iff_eq] at tf
   have a:=sound0 _ h.2.1 h.2.2.1 _ h.2.2.2
   have b:=z160 _ 2 _ tf.2
   rw [tf.1] at b
   exact Or.inl ⟨_,_,by omega,a,b⟩
def cover (limit:ℕ):ℕ→List Range→Bool
 | n,[]=>decide (limit≤n)
 | n,s::ss=>s.ok n && cover limit (s.last+1) ss
def reach {limit:ℕ} (ss:List Range) (n m:ℕ) (hv:cover limit n ss=true) (hn:n≤ m) (hm:m<limit)
   (k:ℕ) (hk:k≤ m):Available 2 m k:=by
 induction ss generalizing n with
 | nil=>simp only [cover,decide_eq_true_eq] at hv; omega
 | cons s ss ih=>
   simp only [cover,Bool.and_eq_true] at hv
   by_cases hs:m≤ s.last
   · exact split s n m hv.1 hn hs k hk
   · exact ih _ hv.2 (by omega)
def tab0:List Range:=[⟨156,224,26,142,50⟩,⟨160,39,26,174,82⟩,⟨162,40,26,172,90⟩,⟨165,40,27,176,56⟩,⟨167,225,27,178,62⟩,⟨184,41,27,176,66⟩,⟨185,41,27,5,100⟩,⟨188,226,27,204,102⟩,⟨189,226,28,5,66⟩,⟨190,42,28,5,68⟩,⟨206,43,28,202,70⟩,⟨207,43,28,5,102⟩,⟨211,43,28,236,104⟩,⟨212,44,28,5,112⟩,⟨216,44,28,236,114⟩,⟨218,228,28,238,122⟩,⟨219,228,29,242,102⟩,⟨230,45,29,240,104⟩,⟨235,45,30,262,78⟩,⟨240,46,30,262,88⟩,⟨259,47,30,262,98⟩,⟨264,48,30,290,136⟩,⟨266,231,30,292,146⟩,⟨268,231,31,296,102⟩,⟨285,49,31,298,106⟩,⟨286,49,31,5,140⟩,⟨290,50,31,324,142⟩,⟨291,50,31,5,150⟩,⟨292,232,31,5,152⟩,⟨302,51,31,326,154⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ck0:cover 303 141 tab0=true:=by decide +kernel
def tab30:List Range:=[⟨309,51,32,346,142⟩,⟨322,234,32,340,156⟩,⟨331,234,33,366,136⟩,⟨342,235,33,370,154⟩,⟨355,236,33,378,176⟩,⟨365,236,34,404,170⟩,⟨372,237,34,410,190⟩,⟨375,238,34,410,204⟩,⟨392,238,35,416,170⟩,⟨403,239,35,436,204⟩,⟨411,239,36,458,186⟩,⟨427,240,36,460,202⟩,⟨428,240,36,492,236⟩,⟨430,240,36,494,236⟩,⟨432,60,36,442,240⟩,⟨446,60,37,446,202⟩,⟨448,247,37,446,230⟩,⟨462,61,37,428,234⟩,⟨484,61,38,456,228⟩,⟨488,61,39,500,228⟩,⟨512,248,39,460,236⟩,⟨516,62,39,506,284⟩,⟨536,62,40,514,260⟩,⟨572,62,41,554,242⟩,⟨581,63,41,576,314⟩,⟨593,63,42,594,308⟩,⟨613,63,43,618,282⟩,⟨622,249,43,640,322⟩,⟨631,436,43,616,340⟩,⟨632,64,43,644,358⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ck30:cover 633 303 tab30=true:=by decide +kernel
def tab60:List Range:=[⟨644,64,44,646,336⟩,⟨688,64,45,670,304⟩,⟨694,64,46,758,352⟩,⟨716,65,46,720,364⟩,⟨735,65,47,764,368⟩,⟨744,251,47,744,406⟩,⟨772,251,48,762,384⟩,⟨794,251,49,818,406⟩,⟨800,251,50,862,402⟩,⟨820,66,50,882,414⟩,⟨830,67,50,872,454⟩,⟨850,67,51,892,442⟩,⟨861,67,52,932,442⟩,⟨863,252,52,926,464⟩,⟨873,438,52,902,468⟩,⟨878,68,52,928,488⟩,⟨900,68,53,938,464⟩,⟨936,68,54,982,460⟩,⟨944,68,55,1054,498⟩,⟨945,68,55,25,514⟩,⟨958,253,55,1024,516⟩,⟨972,253,56,1050,488⟩,⟨973,253,56,33,516⟩,⟨985,69,56,1078,518⟩,⟨986,69,56,25,542⟩,⟨1000,70,56,1054,544⟩,⟨1012,70,57,1082,548⟩,⟨1055,70,58,1106,516⟩,⟨1066,70,59,1192,578⟩,⟨1067,70,59,1218,600⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ck60:cover 1068 633 tab60=true:=by decide +kernel
def tab90:List Range:=[⟨1071,70,60,1216,548⟩,⟨1110,71,60,1174,556⟩,⟨1112,71,61,1252,594⟩,⟨1117,440,61,1204,598⟩,⟨1118,440,61,1216,608⟩,⟨1122,440,61,1216,610⟩,⟨1138,255,61,1238,618⟩,⟨1143,255,62,1270,618⟩,⟨1158,72,62,1268,628⟩,⟨1186,72,63,1298,618⟩,⟨1195,72,64,1354,642⟩,⟨1206,256,64,1314,660⟩,⟨1211,256,65,1336,642⟩,⟨1234,73,65,1354,652⟩,⟨1236,73,66,1400,650⟩,⟨1270,74,66,1354,654⟩,⟨1298,74,67,1422,682⟩,⟨1318,74,68,1478,706⟩,⟨1319,74,69,1518,698⟩,⟨1321,257,69,1492,700⟩,⟨1354,75,69,1474,704⟩,⟨1360,75,70,1540,738⟩,⟨1374,258,70,1504,750⟩,⟨1384,258,71,1532,730⟩,⟨1410,76,71,1550,750⟩,⟨1422,76,72,1602,778⟩,⟨1445,76,73,1626,754⟩,⟨1446,76,73,25,800⟩,⟨1458,77,73,1624,802⟩,⟨1470,77,74,1648,802⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ck90:cover 1471 1068 tab90=true:=by decide +kernel
def tab120:List Range:=[⟨1486,77,75,1672,754⟩,⟨1487,77,75,25,786⟩,⟨1495,259,75,1688,788⟩,⟨1496,259,75,33,804⟩,⟨1530,78,75,1674,806⟩,⟨1558,78,76,1742,834⟩,⟨1569,78,77,1798,858⟩,⟨1578,444,77,1726,880⟩,⟨1603,444,78,1744,850⟩,⟨1614,261,78,1780,900⟩,⟨1634,261,79,1802,890⟩,⟨1662,261,80,1842,890⟩,⟨1675,261,81,1898,914⟩,⟨1682,445,81,1840,940⟩,⟨1693,445,82,1854,914⟩,⟨1710,262,82,1890,936⟩,⟨1730,262,83,1924,938⟩,⟨1738,262,84,1964,938⟩,⟨1758,263,84,1910,954⟩,⟨1799,263,85,1950,940⟩,⟨1835,263,86,2032,974⟩,⟨1847,263,87,2104,1022⟩,⟨1849,263,88,2128,990⟩,⟨1850,446,88,2090,994⟩,⟨1891,264,88,2064,996⟩,⟨1903,264,89,2146,1054⟩,⟨1908,264,90,2170,1030⟩,⟨1939,447,90,2110,1040⟩,⟨1943,447,91,2172,1062⟩,⟨1967,265,91,2180,1070⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ck120:cover 1968 1471 tab120=true:=by decide +kernel
def tab150:List Range:=[⟨1987,265,92,2228,1086⟩,⟨2015,265,93,2268,1086⟩,⟨2016,265,94,2324,1094⟩,⟨2051,266,94,2256,1096⟩,⟨2079,266,95,2326,1126⟩,⟨2087,266,96,2382,1150⟩,⟨2097,448,96,2370,1166⟩,⟨2099,267,96,2348,1186⟩,⟨2139,267,97,2352,1134⟩,⟨2140,267,97,2432,1216⟩,⟨2144,267,97,2434,1216⟩,⟨2164,267,98,2442,1192⟩,⟨2187,267,99,2482,1192⟩,⟨2188,267,99,2528,1240⟩,⟨2192,267,99,2530,1240⟩,⟨2194,267,100,2538,1216⟩,⟨2212,450,100,2388,1220⟩,⟨2248,450,101,2424,1208⟩,⟨2260,450,102,2496,1256⟩,⟨2314,450,103,2520,1214⟩,⟨2326,450,104,2628,1298⟩,⟨2344,450,105,2652,1274⟩,⟨2362,451,105,2590,1310⟩,⟨2400,451,106,2626,1296⟩,⟨2420,451,107,2702,1340⟩,⟨2434,451,108,2742,1340⟩,⟨2448,452,108,2672,1368⟩,⟨2468,452,109,2700,1364⟩,⟨2496,452,110,2740,1364⟩,⟨2499,452,111,2796,1388⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def ck150:cover 2500 1968 tab150=true:=by decide +kernel
def available (n:Fin 2500) (hn:141≤n.val) (m:ℕ) (hm:m≤n.val):Available 2 n.val m:=by
 by_cases h0:n.val<303
 · exact reach tab0 141 n.val ck0 (by omega) (by omega) m hm
 by_cases h30:n.val<633
 · exact reach tab30 303 n.val ck30 (by omega) (by omega) m hm
 by_cases h60:n.val<1068
 · exact reach tab60 633 n.val ck60 (by omega) (by omega) m hm
 by_cases h90:n.val<1471
 · exact reach tab90 1068 n.val ck90 (by omega) (by omega) m hm
 by_cases h120:n.val<1968
 · exact reach tab120 1471 n.val ck120 (by omega) (by omega) m hm
 exact reach tab150 1968 n.val ck150 (by omega) n.isLt m hm

def table (M:ℕ):PairRow:=pair M (lowCode M)
end C3.CC.PackedCensus
namespace C3.CC.Census
open C3.CT PackedCensus
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked:Y12 141 (fun j=>(table j).valid j)=true:=by decide +kernel
def ordinary (n:Fin 2500)(m:ℕ)(hn:3≤ n.val)(hm:m≤ n.val):
  Known n.val m 0∨Available 0 n.val m:=by
 by_cases h:n.val<141
 · exact PairRow.z234 (z204 checked n.val h) hn hm
 · exact Or.inr ((available n (by omega) m hm).weaken (by decide))
def four (n:Fin 2500)(m:ℕ)(hn:1≤ n.val)(hm:m≤ n.val+1):
  Known (n.val+1) m 1∨(m< n.val+1∧Available 2 n.val m)∨
   (0< m∧Available 2 n.val (m-1)):=by
 by_cases h:n.val<141
 · exact PairRow.z235 (z204 checked n.val h) hn hm
 · by_cases hm':m≤n.val
   · exact Or.inr (Or.inl ⟨by omega,available n (by omega) m hm'⟩)
   · exact Or.inr (Or.inr ⟨by omega,available n (by omega) _ (by omega)⟩)
end C3.CC.Census
namespace C3.SmallThreshold
open C3.TC C3.G
def ok (p n m:ℕ) (c:Code):Bool:=
 decide (c.size%2=p ∧ 400≤n-c.size ∧ 100*(m-c.size)+8000≤99*c.ngap ∧ 15*c.size≤8*n)
def covers (p:ℕ):ℕ→List (ℕ×Code)→Bool
 | n,[]=>decide (12500<n)
 | n,(m,c)::l=>ok p n m c && covers p (m+1) l
def pick (p n M:ℕ) (l:List (ℕ×Code)) (hc:covers p n l=true) (hlo:n≤ M) (hhi:M≤12500):
  ∃c:Code,c.size%2=p∧400≤ M-c.size∧
   100*(M-c.size)+8000≤99*c.ngap∧15*c.size≤8*M:=by
 induction l generalizing n with
 | nil=>simp only [covers,decide_eq_true_eq] at hc;omega
 | cons i l ih=>
   obtain ⟨m,c⟩:=i
   simp only [covers,Bool.and_eq_true,ok,decide_eq_true_eq] at hc
   by_cases h:M≤ m
   · refine ⟨c,hc.1.1,?_,?_,?_⟩ <;> omega
   · exact ih (m+1) hc.2 (by omega)
def seeds0:List (ℕ×Code):=[⟨2965,(.seven (.seven (.base (24:Fin 27))))⟩,⟨3338,(.five (.five (.five (.base (10:Fin 27)))))⟩,⟨3959,(.five (.five (.five (.base (12:Fin 27)))))⟩,⟨4705,(.seven (.five (.five (.base (10:Fin 27)))))⟩,⟨5823,(.five (.five (.five (.base (18:Fin 27)))))⟩,⟨7066,(.five (.five (.five (.base (22:Fin 27)))))⟩,⟨8184,(.seven (.five (.five (.base (18:Fin 27)))))⟩,⟨9924,(.seven (.five (.five (.base (22:Fin 27)))))⟩,⟨11490,(.seven (.seven (.five (.base (18:Fin 27)))))⟩,⟨12500,(.seven (.seven (.five (.base (22:Fin 27)))))⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z238 (M:ℕ)(hlo:2500≤ M)(hhi:M≤12500):
  ∃c:Code,c.size%2=0∧400≤ M-c.size∧
   100*(M-c.size)+8000≤99*c.ngap∧15*c.size≤8*M:=
 pick 0 2500 M seeds0 (by decide +kernel) hlo hhi
def seeds1:List (ℕ×Code):=[⟨2819,(.seven (.seven (.base (23:Fin 27))))⟩,⟨2966,(.five (.five (.five (.base (9:Fin 27)))))⟩,⟨3314,(.seven (.five (.five (.base (7:Fin 27)))))⟩,⟨3587,(.five (.five (.five (.base (11:Fin 27)))))⟩,⟨4208,(.five (.five (.five (.base (13:Fin 27)))))⟩,⟨4829,(.five (.five (.five (.base (15:Fin 27)))))⟩,⟨5451,(.five (.five (.five (.base (17:Fin 27)))))⟩,⟨6693,(.five (.five (.five (.base (21:Fin 27)))))⟩,⟨7663,(.seven (.five (.five (.base (17:Fin 27)))))⟩,⟨9402,(.seven (.five (.five (.base (21:Fin 27)))))⟩,⟨10760,(.seven (.seven (.five (.base (17:Fin 27)))))⟩,⟨12500,(.seven (.seven (.five (.base (21:Fin 27)))))⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def z239 (M:ℕ)(hlo:2500≤ M)(hhi:M≤12500):
  ∃c:Code,c.size%2=1∧400≤ M-c.size∧
   100*(M-c.size)+8000≤99*c.ngap∧15*c.size≤8*M:=
 pick 1 2500 M seeds1 (by decide +kernel) hlo hhi
def z240 (M:ℕ):2500≤ M→∀p:ℕ,p<2→
  ∃c:Code,c.size%2=p∧400≤ M-c.size∧
   100*(M-c.size)+8000≤99*c.ngap∧15*c.size≤8*M:=by
 induction M using Nat.strong_induction_on with
 | h M ih=>
  intro hM p hp
  by_cases hsmall:M≤12500
  ·have hc:p=0∨p=1:=by omega
   rcases hc with rfl|rfl
   ·exact z238 M hM hsmall
   ·exact z239 M hM hsmall
  let m:=M/5
  have hm:2500≤ m∧m< M:=by dsimp[m];omega
  obtain ⟨c,hpar,hR,hbudget,hcut⟩:=ih m hm.2 hm.1 p hp
  have hG:=c.geometry.2.2.1
  refine ⟨.five c,?_,?_,?_,?_⟩
  all_goals simp only[Code.size,Code.ngap]
  all_goals dsimp[m] at*
  all_goals omega
def z241 (M:ℕ)(hM:2500≤ M):
  ∃k a b e:ℕ,e<2∧(12*k+24)+a+b+e=M∧a%2=0∧b%2=0∧400≤ a∧400≤ b∧
   100*a+8000≤99*(8*k+16)∧100*b+8000≤99*(8*k+16)∧15*(12*k+24)≤7*M:=by
 let n:=7*M/180
 let k:=n-2
 let q:=12*k+24
 let R:=M-q
 let e:=R%2
 let a:=2*(R/4)
 let b:=R-e-a
 refine ⟨k,a,b,e,?_⟩
 dsimp[n,k,q,R,e,a,b]
 omega
def z242 (M:ℕ)(hM:2500≤ M):
  ∃k:ℕ,15*(12*k+24)≤7*M∧Y35 2 (8*k+16) (8*k+16) (M-(12*k+24)):=by
 obtain ⟨k,a,b,e,he,hs,ha,hb,ha4,hb4,haG,hbG,hcut⟩:=z241 M hM
 have pa:=z165 a ha ha4 (8*k+16) haG
 have pb:=z165 b hb hb4 (8*k+16) hbG
 refine ⟨k,hcut,Or.inl ?_⟩
 have hc:e=0∨e=1:=by omega
 rcases hc with rfl|rfl
 ·exact ⟨a,b,by omega,pa.weaken (by decide),pb.weaken (by decide)⟩
 ·exact ⟨a+1,b,by omega,pa.z164,pb.weaken (by decide)⟩
def available (M m:ℕ)(hM:2500≤ M)(hm:m≤ M):C3.CC.Available 2 M m:=by
 obtain ⟨c,hpar,hR,hbudget,hcut⟩:=z240 M hM (M%2) (Nat.mod_lt _ (by decide))
 have he:(M-c.size)%2=0:=by omega
 by_cases hd:m≤ M-c.size
 ·have st:=z165 (M-c.size) he hR c.ngap hbudget
  have hp:Y35 2 c.pgap c.ngap (M-c.size):=by
   exact Or.inr ⟨0,M-c.size,by omega,Y34.nil (B:=0) c.pgap (by omega),st.weaken (by decide)⟩
  exact .dense c (by omega) hp
 ·obtain ⟨k,hq,plan⟩:=z242 M hM
  have hov:12*k+24≤ M-c.size:=by omega
  exact .sparse (.uniform k) (by change 12*k+24≤ m;omega) hm plan
end C3.SmallThreshold
namespace C3.G
def z243 {ks₁ ks₂:List ℕ} (hp:ks₁.Perm ks₂):
  ∃ e:Fin ks₁.length≃ Fin ks₂.length,∀ i,ks₂[e i]=ks₁[i]:=by
 induction hp with
 | nil=>
  exact ⟨Equiv.refl _,fun i=> Fin.elim0 i⟩
 | @cons x l₁ l₂ _ ih=>
  rcases ih with ⟨e,he⟩
  let e':Fin (x::l₁).length≃ Fin (x::l₂).length:=
   (finSuccEquiv l₁.length).trans
    ((Equiv.optionCongr e).trans (finSuccEquiv l₂.length).symm)
  refine ⟨e',fun i=> ?_⟩
  refine Fin.cases ?_ ?_ i
  ·simp [e']
  ·intro j
   simp only [e',Equiv.trans_apply,finSuccEquiv_succ,Equiv.optionCongr_apply,
    Option.map_some,finSuccEquiv_symm_some,Fin.getElem_fin,Fin.val_succ,
    List.getElem_cons_succ]
   exact he j
 | swap x y l=>
  let i0:Fin (y::x::l).length:=⟨0,by simp⟩
  let i1:Fin (y::x::l).length:=⟨1,by simp⟩
  let e:Fin (y::x::l).length≃ Fin (x::y::l).length:=
   Equiv.swap i0 i1
  refine ⟨e,fun i=> ?_⟩
  rcases i with ⟨n,hn⟩
  match n with
  | 0=>
   have h:(e ⟨0,hn⟩).1=1:=congrArg Fin.val (Equiv.swap_apply_left i0 i1)
   simp only [Fin.getElem_fin,h]; rfl
  | 1=>
   have h:(e ⟨1,hn⟩).1=0:=congrArg Fin.val (Equiv.swap_apply_right i0 i1)
   simp only [Fin.getElem_fin,h]; rfl
  | n+2=>
   have h0:(⟨n+2,hn⟩:Fin (y::x::l).length) ≠ i0:=by
    intro h; have:=congrArg Fin.val h; simp [i0] at this
   have h1:(⟨n+2,hn⟩:Fin (y::x::l).length) ≠ i1:=by
    intro h; have:=congrArg Fin.val h; simp [i1] at this
   have h:(e ⟨n+2,hn⟩).1=n+2:=congrArg Fin.val (Equiv.swap_apply_of_ne_of_ne h0 h1)
   simp only [Fin.getElem_fin,h]; rfl
 | trans _ _ ih₁ ih₂=>
  rcases ih₁ with ⟨e₁,he₁⟩
  rcases ih₂ with ⟨e₂,he₂⟩
  exact ⟨e₁.trans e₂,fun i=> by simp [he₂,he₁]⟩
open C3.B
def Y36.perm {ks ls:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q) (hp:ks.Perm ls):Y36 ls P Q:=by
 obtain ⟨N,e,hi,hpos,hneg⟩:=hs
 obtain ⟨a,ha⟩:=z243 hp
 let hlen:∀i,Y22 ks i=Y22 ls (a i):=fun i=>(ha i).symm
 let b:=Y28 (Y22 ks) (Y22 ls) a hlen
 let f:=b.symm.trans e
 have hb:∀v,b.symm (step v)=step (b.symm v):=z139 _ _ a hlen
 have hd:∀v,diff f v=diff e (b.symm v):=by
  intro v
  simp only [diff,f,Equiv.trans_apply,hb]
 refine ⟨N,f,?_,?_,?_⟩
 ·intro v w he
  apply b.symm.injective
  apply hi
  simpa only [hd] using he
 ·intro v;simpa only [hd] using hpos (b.symm v)
 ·intro v;simpa only [hd] using hneg (b.symm v)
def canonical (Hs:List ℕ) (t:ℕ):List ℕ:=Hs.map (fun h=>5+2*h)++List.replicate t 3
def z244 (Hs:List ℕ)(t:ℕ):(canonical Hs t).length=Hs.length+t:=by simp[canonical]
def odd_word (ks:List ℕ) (hk:∀k∈ks,3≤ k∧k%2=1):
  ∃Hs:List ℕ,∃t:ℕ,(canonical Hs t).Perm ks:=by
 induction ks with
 | nil=>exact ⟨[],0,by simp[canonical]⟩
 | cons k ks ih=>
  have hkk:=hk k (by simp)
  have htail:∀j∈ks,3≤ j∧j%2=1:=by intro j hj;exact hk j (by simp[hj])
  obtain ⟨Hs,t,hp⟩:=ih htail
  by_cases hk3:k=3
  ·subst k
   refine ⟨Hs,t+1,?_⟩
   have hmove:(Hs.map (fun h=>5+2*h)++3::List.replicate t 3).Perm (3::canonical Hs t):=by
    have hc:(Hs.map (fun h=>5+2*h)++[3]).Perm ([3]++Hs.map (fun h=>5+2*h)):=List.perm_append_comm
    simpa only [canonical,List.append_assoc,List.singleton_append,List.append_nil,List.cons_append,List.nil_append] using
     hc.append_right (List.replicate t 3)
   have hout:=hmove.trans (hp.cons 3)
   simpa only [canonical,List.replicate_succ] using hout
  ·have hk5:5≤ k:=by omega
   let h:=(k-5)/2
   have he:5+2*h=k:=by dsimp[h];omega
   refine ⟨h::Hs,t,?_⟩
   change ((5+2*h)::canonical Hs t).Perm (k::ks)
   rw [he]
   exact hp.cons k
def z245 (ks:List ℕ) (hk:∀k∈ks,3≤ k∧k%2=1):
  ∃Hs:List ℕ,∃t:ℕ,Hs.Pairwise (·≥·)∧(canonical Hs t).Perm ks∧Hs.length+t=ks.length:=by
 obtain ⟨Hs,t,hp⟩:=odd_word ks hk
 let out:=Hs.mergeSort (fun a b=>decide (a≥ b))
 have hsort:out.Pairwise (·≥·):=List.pairwise_mergeSort' (r:=fun a b:ℕ=>a≥ b) Hs
 have hperm:out.Perm Hs:=List.mergeSort_perm _ _
 have hc:(canonical out t).Perm ks:=
  ((hperm.map (fun h=>5+2*h)).append_right (List.replicate t 3)).trans hp
 exact ⟨out,t,hsort,hc,by simpa only[z244] using hc.length_eq⟩
def heights (Hs:List ℕ):Fin Hs.length→ℕ:=fun i=>Hs[i.val]'i.isLt
end C3.G
namespace C3.G.KF
open C3.B
def profile (m t e:ℕ):Fin (m+(t+e))→ℕ:=
 Fin.append (fun _:Fin m=>5) (Fin.append (fun _:Fin t=>3) (fun _:Fin e=>4))
def z248 {m t e N:ℕ} (hs:EitherState (profile m t e) N m)
  (H:Fin m→ℕ) (hH:∀i j,i.val≤ j.val→ H j≤ H i):
  Y36 ((List.ofFn (fun i=>5+2*H i)++List.replicate t 3)++List.replicate e 4) 1 1:=by
 let full:Fin (m+(t+e))→ℕ:=Fin.append H (fun _=>0)
 have hm:∀i j,i.val≤ j.val→ full j≤ full i:=z143 H hH
 have ht:Terminal full m:=z144 H
 let maxh:=∑i:Fin (m+(t+e)),full i
 have hmax:∀i,full i≤ maxh:=by intro i;exact Finset.single_le_sum (fun j hj=>Nat.zero_le (full j)) (Finset.mem_univ i)
 have out:=z62 maxh full hm hmax hs ht
 have he:(fun i=>profile m t e i+2*full i)=
   Fin.append (fun i=>5+2*H i) (Fin.append (fun _:Fin t=>3) (fun _:Fin e=>4)):=by
  funext i
  refine Fin.addCases ?_ ?_ i
  ·intro j;simp only[profile,full,Fin.append_left]
  ·intro j;simp only[profile,full,Fin.append_right,Nat.mul_zero,Nat.add_zero]
 rw [he] at out
 obtain ⟨K,f,hi⟩:=out
 have hout:=Y36.ofFn f hi (show Y1 1 (diff f) from by intro v;omega)
  (show Y0 1 (diff f) from by intro v;omega)
 simpa only[List.ofFn_fin_append,List.ofFn_const,List.append_assoc] using hout
def z249 {m t e N:ℕ} (hs:EitherState (profile m t e) N m)
  (Hs:List ℕ) (hlen:Hs.length=m) (hsort:Hs.Pairwise (·≥·)):
  Y36 (canonical Hs t++List.replicate e 4) 1 1:=by
 let H:Fin m→ℕ:=fun i=>Hs[i.val]'(by omega)
 have hH:∀i j,i.val≤ j.val→ H j≤ H i:=by
  intro i j hij
  by_cases he:i.val=j.val
  ·have he':i=j:=Fin.ext he;subst j;exact le_refl _
  ·have hij':i.val< j.val:=by omega
   have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
   simpa only[H,List.get_eq_getElem] using hh
 have hrepr:List.ofFn H=Hs:=by
  apply List.ext_getElem
  ·simpa only[List.length_ofFn] using hlen.symm
  ·intro i h1 h2;simp only[List.getElem_ofFn,H]
 have hout:=z248 hs H hH
 have hmap:=List.ofFn_comp' H (fun h=>5+2*h)
 rw [hrepr] at hmap
 rw [hmap] at hout
 exact hout
end C3.G.KF
namespace C3.G.KF
open C3.CC
def realize {M m e:ℕ} (hk:Known M m e) (Hs:List ℕ) (hlen:Hs.length=m)
  (hsort:Hs.Pairwise (·≥·)):Y36 (canonical Hs (M-m)++List.replicate e 4) 1 1:=by
 simp only[Known,knowns,List.mem_cons,List.mem_singleton,Prod.mk.injEq,List.not_mem_nil,or_false] at hk
 rcases hk with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31|h32|h33|h34|h35|h36|h37|h38|h39|h40|h41|h42|h43|h44|h45|h46|h47|h48
 ·rcases h0 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=0) (t:=2) (e:=1) (N:=10) ?_ Hs hlen hsort
  have he:C3.C.fourTri2.data.lengths=profile 0 2 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inl ⟨C3.C.fourTri2.state⟩
 ·rcases h1 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=0) (t:=3) (e:=1) (N:=13) ?_ Hs hlen hsort
  have he:C3.C.fourTri3.data.lengths=profile 0 3 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inl ⟨C3.C.fourTri3.state⟩
 ·rcases h2 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=1) (t:=2) (e:=0) (N:=11) ?_ Hs hlen hsort
  have he:C3.C.M3m1e0.data.lengths=profile 1 2 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M3m1e0.state⟩
 ·rcases h3 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=1) (t:=2) (e:=1) (N:=15) ?_ Hs hlen hsort
  have he:C3.C.M3m1e1.data.lengths=profile 1 2 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M3m1e1.state⟩
 ·rcases h4 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=3) (e:=0) (N:=19) ?_ Hs hlen hsort
  have he:C3.C.M5m2e0.data.lengths=profile 2 3 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M5m2e0.state⟩
 ·rcases h5 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=3) (e:=1) (N:=23) ?_ Hs hlen hsort
  have he:C3.C.M5m2e1.data.lengths=profile 2 3 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M5m2e1.state⟩
 ·rcases h6 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=4) (e:=1) (N:=26) ?_ Hs hlen hsort
  have he:C3.C.M6m2e1.data.lengths=profile 2 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M6m2e1.state⟩
 ·rcases h7 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=3) (e:=0) (N:=24) ?_ Hs hlen hsort
  have he:C3.C.M6m3e0.data.lengths=profile 3 3 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M6m3e0.state⟩
 ·rcases h8 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=3) (e:=1) (N:=28) ?_ Hs hlen hsort
  have he:C3.C.M6m3e1.data.lengths=profile 3 3 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M6m3e1.state⟩
 ·rcases h9 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=5) (e:=1) (N:=29) ?_ Hs hlen hsort
  have he:C3.C.M7m2e1.data.lengths=profile 2 5 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M7m2e1.state⟩
 ·rcases h10 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=4) (e:=0) (N:=27) ?_ Hs hlen hsort
  have he:C3.C.M7m3e0.data.lengths=profile 3 4 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M7m3e0.state⟩
 ·rcases h11 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=4) (e:=1) (N:=31) ?_ Hs hlen hsort
  have he:C3.C.M7m3e1.data.lengths=profile 3 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M7m3e1.state⟩
 ·rcases h12 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=6) (e:=1) (N:=32) ?_ Hs hlen hsort
  have he:C3.C.M8m2e1.data.lengths=profile 2 6 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M8m2e1.state⟩
 ·rcases h13 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=5) (e:=0) (N:=30) ?_ Hs hlen hsort
  have he:C3.C.M8m3e0.data.lengths=profile 3 5 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M8m3e0.state⟩
 ·rcases h14 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=5) (e:=1) (N:=34) ?_ Hs hlen hsort
  have he:C3.C.M8m3e1.data.lengths=profile 3 5 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M8m3e1.state⟩
 ·rcases h15 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=4) (e:=1) (N:=36) ?_ Hs hlen hsort
  have he:C3.C.M8m4e1.data.lengths=profile 4 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M8m4e1.state⟩
 ·rcases h16 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=7) (e:=1) (N:=35) ?_ Hs hlen hsort
  have he:C3.C.M9m2e1.data.lengths=profile 2 7 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M9m2e1.state⟩
 ·rcases h17 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=6) (e:=0) (N:=33) ?_ Hs hlen hsort
  have he:C3.C.M9m3e0.data.lengths=profile 3 6 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M9m3e0.state⟩
 ·rcases h18 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=6) (e:=1) (N:=37) ?_ Hs hlen hsort
  have he:C3.C.M9m3e1.data.lengths=profile 3 6 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M9m3e1.state⟩
 ·rcases h19 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=5) (e:=0) (N:=35) ?_ Hs hlen hsort
  have he:C3.C.M9m4e0.data.lengths=profile 4 5 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M9m4e0.state⟩
 ·rcases h20 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=5) (e:=1) (N:=39) ?_ Hs hlen hsort
  have he:C3.C.M9m4e1.data.lengths=profile 4 5 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M9m4e1.state⟩
 ·rcases h21 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=5) (t:=4) (e:=1) (N:=41) ?_ Hs hlen hsort
  have he:C3.C.M9m5e1.data.lengths=profile 5 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M9m5e1.state⟩
 ·rcases h22 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=2) (t:=8) (e:=1) (N:=38) ?_ Hs hlen hsort
  have he:C3.C.M10m2e1.data.lengths=profile 2 8 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M10m2e1.state⟩
 ·rcases h23 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=3) (t:=7) (e:=1) (N:=40) ?_ Hs hlen hsort
  have he:C3.C.M10m3e1.data.lengths=profile 3 7 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M10m3e1.state⟩
 ·rcases h24 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=4) (t:=6) (e:=1) (N:=42) ?_ Hs hlen hsort
  have he:C3.C.M10m4e1.data.lengths=profile 4 6 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M10m4e1.state⟩
 ·rcases h25 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=5) (t:=5) (e:=0) (N:=40) ?_ Hs hlen hsort
  have he:C3.C.M10m5e0.data.lengths=profile 5 5 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M10m5e0.state⟩
 ·rcases h26 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=5) (t:=5) (e:=1) (N:=44) ?_ Hs hlen hsort
  have he:C3.C.M10m5e1.data.lengths=profile 5 5 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M10m5e1.state⟩
 ·rcases h27 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=4) (e:=1) (N:=46) ?_ Hs hlen hsort
  have he:C3.C.M10m6e1.data.lengths=profile 6 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M10m6e1.state⟩
 ·rcases h28 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=5) (e:=0) (N:=45) ?_ Hs hlen hsort
  have he:C3.C.M11m6e0.data.lengths=profile 6 5 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M11m6e0.state⟩
 ·rcases h29 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=5) (e:=1) (N:=49) ?_ Hs hlen hsort
  have he:C3.C.M11m6e1.data.lengths=profile 6 5 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M11m6e1.state⟩
 ·rcases h30 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=4) (e:=1) (N:=51) ?_ Hs hlen hsort
  have he:C3.C.M11m7e1.data.lengths=profile 7 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M11m7e1.state⟩
 ·rcases h31 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=6) (e:=0) (N:=48) ?_ Hs hlen hsort
  have he:C3.C.M12m6e0.data.lengths=profile 6 6 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M12m6e0.state⟩
 ·rcases h32 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=6) (t:=6) (e:=1) (N:=52) ?_ Hs hlen hsort
  have he:C3.C.M12m6e1.data.lengths=profile 6 6 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M12m6e1.state⟩
 ·rcases h33 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=5) (e:=0) (N:=50) ?_ Hs hlen hsort
  have he:C3.C.M12m7e0.data.lengths=profile 7 5 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M12m7e0.state⟩
 ·rcases h34 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=5) (e:=1) (N:=54) ?_ Hs hlen hsort
  have he:C3.C.M12m7e1.data.lengths=profile 7 5 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M12m7e1.state⟩
 ·rcases h35 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=4) (e:=1) (N:=56) ?_ Hs hlen hsort
  have he:C3.C.M12m8e1.data.lengths=profile 8 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M12m8e1.state⟩
 ·rcases h36 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=6) (e:=0) (N:=53) ?_ Hs hlen hsort
  have he:C3.C.M13m7e0.data.lengths=profile 7 6 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M13m7e0.state⟩
 ·rcases h37 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=6) (e:=1) (N:=57) ?_ Hs hlen hsort
  have he:C3.C.M13m7e1.data.lengths=profile 7 6 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M13m7e1.state⟩
 ·rcases h38 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=5) (e:=0) (N:=55) ?_ Hs hlen hsort
  have he:C3.C.M13m8e0.data.lengths=profile 8 5 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M13m8e0.state⟩
 ·rcases h39 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=5) (e:=1) (N:=59) ?_ Hs hlen hsort
  have he:C3.C.M13m8e1.data.lengths=profile 8 5 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M13m8e1.state⟩
 ·rcases h40 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=9) (t:=4) (e:=1) (N:=61) ?_ Hs hlen hsort
  have he:C3.C.M13m9e1.data.lengths=profile 9 4 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M13m9e1.state⟩
 ·rcases h41 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=7) (t:=7) (e:=1) (N:=60) ?_ Hs hlen hsort
  have he:C3.C.M14m7e1.data.lengths=profile 7 7 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M14m7e1.state⟩
 ·rcases h42 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=6) (e:=0) (N:=58) ?_ Hs hlen hsort
  have he:C3.C.M14m8e0.data.lengths=profile 8 6 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M14m8e0.state⟩
 ·rcases h43 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=6) (e:=1) (N:=62) ?_ Hs hlen hsort
  have he:C3.C.M14m8e1.data.lengths=profile 8 6 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M14m8e1.state⟩
 ·rcases h44 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=7) (e:=0) (N:=61) ?_ Hs hlen hsort
  have he:C3.C.M15m8e0.data.lengths=profile 8 7 0:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M15m8e0.state⟩
 ·rcases h45 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=7) (e:=1) (N:=65) ?_ Hs hlen hsort
  have he:C3.C.M15m8e1.data.lengths=profile 8 7 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M15m8e1.state⟩
 ·rcases h46 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=8) (t:=8) (e:=1) (N:=68) ?_ Hs hlen hsort
  have he:C3.C.M16m8e1.data.lengths=profile 8 8 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M16m8e1.state⟩
 ·rcases h47 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=9) (t:=8) (e:=1) (N:=73) ?_ Hs hlen hsort
  have he:C3.C.M17m9e1.data.lengths=profile 9 8 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M17m9e1.state⟩
 ·rcases h48 with ⟨rfl,rfl,rfl⟩
  apply z249 (m:=10) (t:=10) (e:=1) (N:=84) ?_ Hs hlen hsort
  have he:C3.C.M20m10e1.data.lengths=profile 10 10 1:=funext (by decide +kernel)
  rw [←he]
  exact Or.inr ⟨C3.C.M20m10e1.state⟩
end C3.G.KF
namespace C3.AG
open C3.G C3.B C3.CC
structure Sources:Prop where
 triangles:∀c:C3.TC.Code,Y36 (List.replicate c.size 3) c.pgap c.ngap
 fives:∀c:C3.FC.Code,Y32 c.pgap c.ngap (fun _:Fin c.size=>5) (5*c.size) c.size
def sortH (Hs:List ℕ):List ℕ:=Hs.mergeSort (fun a b=>decide (a≥ b))
def z250 (Hs:List ℕ):(sortH Hs).Pairwise (·≥·):=
 List.pairwise_mergeSort' (r:=fun a b:ℕ=>a≥ b) Hs
def z251 (Hs:List ℕ):(sortH Hs).Perm Hs:=List.mergeSort_perm _ _
def odd_map (Hs:List ℕ):
  (Hs.map (fun h=>h+1)).map (fun n=>3+2*n)=Hs.map (fun h=>5+2*h):=by
 rw [List.map_map]
 apply congrArg (fun f:ℕ→ℕ=>Hs.map f)
 funext h
 dsimp[Function.comp_def]
 omega
def z252 (Hs:List ℕ):∀k∈Hs.map (fun h=>5+2*h),2≤ k:=by
 intro k hk
 obtain ⟨h,hh,rfl⟩:=List.mem_map.mp hk
 omega
def z253 (Hs:List ℕ):5*Hs.length≤(Hs.map (fun h=>5+2*h)).sum:=by
 induction Hs with
 | nil=>simp
 | cons h hs ih=>simp only[List.length_cons,List.map_cons,List.sum_cons];omega
def z254 (sources:Sources) (c:C3.FC.Code) (Hs:List ℕ)
  (hlen:Hs.length=c.size) (hsort:Hs.Pairwise (·≥·)):
  Y36 (Hs.map (fun h=>5+2*h)) c.pgap c.ngap:=by
 let H:Fin c.size→ℕ:=fun i=>Hs[i.val]'(by omega)
 have hm:∀i j,i.val≤ j.val→ H j≤ H i:=by
  intro i j hij
  by_cases he:i.val=j.val
  ·have he':i=j:=Fin.ext he;subst j;exact le_refl _
  ·have hij':i.val< j.val:=by omega
   have hh:=hsort.rel_get_of_lt (a:=⟨i.val,by omega⟩) (b:=⟨j.val,by omega⟩) hij'
   simpa only[H,List.get_eq_getElem] using hh
 have he:List.ofFn H=Hs:=by
  apply List.ext_getElem
  ·simpa only[List.length_ofFn] using hlen.symm
  ·intro i h1 h2;simp only[List.getElem_ofFn,H]
 have out:=z229 (sources.fives c) H hm
 have hmap:=List.ofFn_comp' H (fun h=>5+2*h)
 rw [he] at hmap
 rw [hmap] at out
 exact out
def realize (sources:Sources) {B M m:ℕ} (avail:Available B M m)
  (Hs:List ℕ) (t:ℕ) (hlen:Hs.length=m) (hcount:M=m+t) (hsort:Hs.Pairwise (·≥·)):
  ∃p:ℕ,Y36 (canonical Hs t) p B:=by
 cases avail with
 | dense c hcm plan=>
  have hst:c.size≤ t:=by omega
  let raw:=Hs.map (fun h=>h+1)++List.replicate (t-c.size) 0
  let out:=sortH raw
  have hsort':out.Pairwise (·≥·):=z250 raw
  have hlen':out.length=M-c.size:=by
   have hp:out.Perm raw:=z251 raw
   have hh:=hp.length_eq
   simp only[raw,List.length_append,List.length_map,List.length_replicate] at hh
   omega
  have hks:∀k∈List.replicate c.size 3,2≤ k:=by
   intro k hk
   have he:k=3:=List.eq_of_mem_replicate hk
   subst k
   decide
  have hP:2*c.pgap≤(List.replicate c.size 3).sum:=by
   simpa [Nat.mul_comm] using c.geometry.2.2.2.1
  have hQ:2*c.ngap≤(List.replicate c.size 3).sum:=by
   simpa [Nat.mul_comm] using c.geometry.2.2.2.2
  obtain ⟨p,q,hq,hlabel,hpB,hqB⟩:=plan.sound (List.replicate c.size 3) out hks
   (sources.triangles c) hP hQ hlen' hsort'
  have htr:List.replicate (t-c.size) 3++List.replicate c.size 3=List.replicate t 3:=by
   rw [←List.replicate_add,Nat.sub_add_cancel hst]
  have hraw:raw.map (fun n=>3+2*n)++List.replicate c.size 3=canonical Hs t:=by
   dsimp[raw]
   rw [List.map_append,odd_map,List.map_replicate]
   change (Hs.map (fun h=>5+2*h)++List.replicate (t-c.size) 3)++List.replicate c.size 3=_
   rw [List.append_assoc,htr]
   rfl
  have hperm:(out.map (fun n=>3+2*n)++List.replicate c.size 3).Perm (canonical Hs t):=by
   have hp:(out.map (fun n=>3+2*n)++List.replicate c.size 3).Perm
     (raw.map (fun n=>3+2*n)++List.replicate c.size 3):=
    ((z251 raw).map (fun n=>3+2*n)).append_right (List.replicate c.size 3)
   rw [hraw] at hp
   exact hp
  exact ⟨p,(hlabel.z145 hq).perm hperm⟩
 | sparse c hc hmM plan=>
  let inner:=Hs.drop (m-c.size)
  let front:=Hs.take (m-c.size)
  have hin:inner.length=c.size:=by simp only[inner,List.length_drop];omega
  have his:inner.Pairwise (·≥·):=hsort.drop
  have hsource:=z254 sources c inner hin his
  have hinner:=z253 inner
  have hP:2*c.pgap≤(inner.map (fun h=>5+2*h)).sum:=by
   have hh:=c.geometry.2.2.2.1
   omega
  have hQ:2*c.ngap≤(inner.map (fun h=>5+2*h)).sum:=by
   have hh:=c.geometry.2.2.2.2
   omega
  let raw:=front.map (fun h=>h+1)++List.replicate t 0
  let out:=sortH raw
  have hsort':out.Pairwise (·≥·):=z250 raw
  have hlen':out.length=M-c.size:=by
   have hp:out.Perm raw:=z251 raw
   have hh:=hp.length_eq
   simp only[raw,front,List.length_append,List.length_map,List.length_replicate,List.length_take] at hh
   omega
  obtain ⟨p,q,hq,hlabel,hpB,hqB⟩:=plan.sound (inner.map (fun h=>5+2*h)) out
   (z252 inner) hsource hP hQ hlen' hsort'
  have hraw:raw.map (fun n=>3+2*n)=front.map (fun h=>5+2*h)++List.replicate t 3:=by
   dsimp[raw]
   rw [List.map_append,odd_map,List.map_replicate]
  have hsplit:front.map (fun h=>5+2*h)++inner.map (fun h=>5+2*h)=Hs.map (fun h=>5+2*h):=by
   rw [←List.map_append]
   dsimp[front,inner]
   rw [List.take_append_drop]
  have hcomm:(List.replicate t 3++inner.map (fun h=>5+2*h)).Perm
    (inner.map (fun h=>5+2*h)++List.replicate t 3):=List.perm_append_comm
  have hmoved:((front.map (fun h=>5+2*h)++List.replicate t 3)++inner.map (fun h=>5+2*h)).Perm
    (canonical Hs t):=by
   have hp:((front.map (fun h=>5+2*h)++List.replicate t 3)++inner.map (fun h=>5+2*h)).Perm
     ((front.map (fun h=>5+2*h)++inner.map (fun h=>5+2*h))++List.replicate t 3):=by
    simpa only[←List.append_assoc] using hcomm.append_left (front.map (fun h=>5+2*h))
   rw [hsplit] at hp
   exact hp
  have hfirst:(out.map (fun n=>3+2*n)++inner.map (fun h=>5+2*h)).Perm
    ((front.map (fun h=>5+2*h)++List.replicate t 3)++inner.map (fun h=>5+2*h)):=by
   have hp:(out.map (fun n=>3+2*n)++inner.map (fun h=>5+2*h)).Perm
     (raw.map (fun n=>3+2*n)++inner.map (fun h=>5+2*h)):=
    ((z251 raw).map (fun n=>3+2*n)).append_right (inner.map (fun h=>5+2*h))
   rw [hraw] at hp
   exact hp
  exact ⟨p,(hlabel.z145 hq).perm (hfirst.trans hmoved)⟩
end C3.AG
namespace C3.G.FourOdd
open C3.B
def profile {q:ℕ} (L:Fin q→ℕ):Fin (q+1+1)→ℕ:=
 Fin.cons (α:=fun _:Fin (q+1+1)=>ℕ) 3
  (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L)
def splitCycles {q:ℕ} (k:ℕ) (L:Fin q→ℕ):
  Vert (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) k L)≃ Fin k⊕Vert L where
 toFun:=fun ⟨i,j⟩=>Fin.cases (fun j=>Sum.inl j) (fun i j=>Sum.inr ⟨i,j⟩) i j
 invFun:=fun v=>match v with
  | .inl j=>⟨0,j⟩
  | .inr v=>⟨v.1.succ,v.2⟩
 left_inv:=by rintro ⟨i,j⟩;cases i using Fin.cases <;> rfl
 right_inv:=by intro v;cases v <;> rfl
def components {q:ℕ} (L:Fin q→ℕ):
  Vert (profile L)≃ Fin 3⊕(Fin 4⊕Vert L):=
 (splitCycles 3 (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L)).trans
  (Equiv.sumCongr (Equiv.refl (Fin 3)) (splitCycles 4 L))
def Y30 {q:ℕ} {L:Fin q→ℕ}:Fin 3⊕(Fin 4⊕Vert L)→ Fin 3⊕(Fin 4⊕Vert L)
 | .inl j=>.inl (rot j)
 | .inr (.inl j)=>.inr (.inl (rot j))
 | .inr (.inr v)=>.inr (.inr (step v))
def z121 {q:ℕ} (L:Fin q→ℕ) (v:Vert (profile L)):
  components L (step v)=Y30 (components L v):=by
 rcases v with ⟨i,j⟩
 cases i using Fin.cases with
 | zero=>rfl
 | succ i=>cases i using Fin.cases <;> rfl
def triangle (N:ℕ) (j:Fin 3):ℕ:=if j.val=0 then 1 else if j.val=1 then N+6 else N+5
def square (N:ℕ) (j:Fin 4):ℕ:=if j.val=0 then 0 else if j.val=1 then N+4 else if j.val=2 then 2 else N+3
def frame (N:ℕ):Fin 3⊕(Fin 4⊕Fin N)→ℕ
 | .inl j=>triangle N j
 | .inr (.inl j)=>square N j
 | .inr (.inr x)=>x.val+3
def z255 (N:ℕ) (v:Fin 3⊕(Fin 4⊕Fin N)):frame N v< N+7:=by
 cases v with
 | inl j=>fin_cases j <;> norm_num [frame,triangle] <;> omega
 | inr v=>
  cases v with
  | inl j=>fin_cases j <;> norm_num [frame,square] <;> omega
  | inr x=>have hx:=x.isLt;dsimp [frame];omega
def z256 (N:ℕ):Injective (frame N):=by
 intro v w he
 cases v with
 | inl i=>
  cases w with
  | inl j=>
   have hi:=i.isLt
   have hj:=j.isLt
   apply congrArg Sum.inl
   apply Fin.ext
   dsimp [frame,triangle] at he
   split_ifs at he <;> omega
  | inr w=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [frame,triangle,square] at he <;> omega
   | inr x=>have hx:=x.isLt;fin_cases i <;> norm_num [frame,triangle] at he <;> omega
 | inr v=>
  cases v with
  | inl i=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [frame,triangle,square] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>
     have hi:=i.isLt
     have hj:=j.isLt
     apply congrArg Sum.inr
     apply congrArg Sum.inl
     apply Fin.ext
     dsimp [frame,square] at he
     split_ifs at he <;> omega
    | inr x=>have hx:=x.isLt;fin_cases i <;> norm_num [frame,square] at he <;> omega
  | inr x=>
   have hx:=x.isLt
   cases w with
   | inl j=>fin_cases j <;> norm_num [frame,triangle] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>fin_cases j <;> norm_num [frame,square] at he <;> omega
    | inr y=>
     apply congrArg Sum.inr
     apply congrArg Sum.inr
     exact Fin.ext (by dsimp [frame] at he;omega)
def frameEquiv (N:ℕ):Fin 3⊕(Fin 4⊕Fin N)≃ Fin (N+7):=by
 let f:Fin 3⊕(Fin 4⊕Fin N)→ Fin (N+7):=fun v=>⟨frame N v,z255 N v⟩
 have hi:Injective f:=fun v w h=>z256 N (congrArg Fin.val h)
 exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
  ⟨hi,by simp only [Fintype.card_sum,Fintype.card_fin];omega⟩)
def z257 (N:ℕ) (v:Fin 3⊕(Fin 4⊕Fin N)):(frameEquiv N v).val=frame N v:=rfl
def label {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N):
  Vert (profile L)≃ Fin (N+7):=
 (components L).trans ((Equiv.sumCongr (Equiv.refl (Fin 3))
  (Equiv.sumCongr (Equiv.refl (Fin 4)) e)).trans (frameEquiv N))
def Y31 (N:ℕ) (j:Fin 3):ℤ:=if j.val=0 then (N:ℤ)+5 else if j.val=1 then -1 else -((N:ℤ)+4)
def squareDelta (N:ℕ) (j:Fin 4):ℤ:=if j.val=0 then (N:ℤ)+4 else if j.val=1 then -((N:ℤ)+2) else if j.val=2 then (N:ℤ)+1 else -((N:ℤ)+3)
def Y24 {q:ℕ} {L:Fin q→ℕ} (N:ℕ) (d:Vert L→ℤ):Fin 3⊕(Fin 4⊕Vert L)→ℤ
 | .inl j=>Y31 N j
 | .inr (.inl j)=>squareDelta N j
 | .inr (.inr v)=>d v
def z258 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N) (v:Vert (profile L)):
  diff (label e) v=Y24 N (diff e) (components L v):=by
 change ((frameEquiv N ((Equiv.sumCongr (Equiv.refl (Fin 3))
   (Equiv.sumCongr (Equiv.refl (Fin 4)) e)) (components L (step v)))).val:ℤ)-
  (frameEquiv N ((Equiv.sumCongr (Equiv.refl (Fin 3))
   (Equiv.sumCongr (Equiv.refl (Fin 4)) e)) (components L v))).val=_
 rw [z121]
 generalize hw:components L v=w
 cases w with
 | inl j=>fin_cases j <;> simp [z257,frame,triangle,Y30,rot,Y24,Y31,Equiv.sumCongr_apply] <;> omega
 | inr w=>
  cases w with
  | inl j=>fin_cases j <;> simp [z257,frame,square,Y30,rot,Y24,squareDelta,Equiv.sumCongr_apply] <;> omega
  | inr v=>
   simp only [Y30,Equiv.sumCongr_apply,Sum.map_inr,z257,frame,Y24]
   simp only [Nat.cast_add,Nat.cast_ofNat,diff]
   omega
def z259 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hg:Y0 2 (diff e)):
  Injective (Y24 N (diff e)):=by
 intro v w he
 have bounds:∀v,-(N:ℤ)< diff e v∧diff e v<(N:ℤ):=by
  intro v
  have hv:=(e v).isLt
  have hw:=(e (step v)).isLt
  dsimp [diff]
  omega
 cases v with
 | inl i=>
  cases w with
  | inl j=>
   have hi:=i.isLt
   have hj:=j.isLt
   apply congrArg Sum.inl
   apply Fin.ext
   dsimp [Y24,Y31] at he
   split_ifs at he <;> omega
  | inr w=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [Y24,Y31,squareDelta] at he <;> omega
   | inr w=>have hb:=bounds w;have hgap:=hg w;fin_cases i <;> norm_num [Y24,Y31] at he <;> omega
 | inr v=>
  cases v with
  | inl i=>
   cases w with
   | inl j=>fin_cases i <;> fin_cases j <;> norm_num [Y24,Y31,squareDelta] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>
     have hi:=i.isLt
     have hj:=j.isLt
     apply congrArg Sum.inr
     apply congrArg Sum.inl
     apply Fin.ext
     dsimp [Y24,squareDelta] at he
     split_ifs at he <;> omega
    | inr w=>have hb:=bounds w;fin_cases i <;> norm_num [Y24,squareDelta] at he <;> omega
  | inr v=>
   cases w with
   | inl j=>have hb:=bounds v;have hgap:=hg v;fin_cases j <;> norm_num [Y24,Y31] at he <;> omega
   | inr w=>
    cases w with
    | inl j=>have hb:=bounds v;fin_cases j <;> norm_num [Y24,squareDelta] at he <;> omega
    | inr w=>
     apply congrArg Sum.inr
     exact congrArg Sum.inr (hi he)
def z9 {q N:ℕ} {L:Fin q→ℕ} (e:Vert L≃ Fin N)
  (hi:Injective (diff e)) (hg:Y0 2 (diff e)):
  Injective (diff (label e)):=by
 intro v w he
 apply (components L).injective
 apply z259 e hi hg
 simpa only [z258] using he
def z260 {q:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i):∀i,2≤ profile L i:=by
 intro i
 cases i using Fin.cases with
 | zero=>simp only [profile,Fin.cons_zero];omega
 | succ i=>
  cases i using Fin.cases with
  | zero=>simp only [profile,Fin.cons_succ,Fin.cons_zero];omega
  | succ i=>exact hL i
def initialState {q N:ℕ} {L:Fin q→ℕ}
  (hL:∀i,2≤ L i) (e:Vert L≃ Fin N) (hi:Injective (diff e))
  (hg:Y0 2 (diff e)):Y37 (profile L) (N+7) 1 where
 hL:=z260 hL
 active:=by omega
 room:=by omega
 f:=label e
 inj:=z9 e hi hg
 ports:=by
  intro i
  have hi:i=0:=Fin.ext (by have hb:=i.isLt;omega)
  subst i
  constructor
  ·change frame N (Sum.inl (0:Fin 3))=1
   simp [frame,triangle]
  ·change frame N (Sum.inl (1:Fin 3))=(N+7)-1
   simp [frame,triangle]
 bound:=by
  intro v hv
  rw [z258]
  generalize hw:components L v=w
  cases w with
  | inl j=>fin_cases j <;> norm_num [Y24,Y31] <;> omega
  | inr w=>
   cases w with
   | inl j=>fin_cases j <;> norm_num [Y24,squareDelta] <;> omega
   | inr v=>
    have h1:=(e v).isLt
    have h2:=(e (step v)).isLt
    dsimp [Y24,diff]
    omega
def z261 {q N:ℕ} {L:Fin q→ℕ} (hL:∀i,2≤ L i)
  (e:Vert L≃ Fin N) (hi:Injective (diff e))
  (hg:Y0 2 (diff e)) (H:ℕ):
  ∃K,∃f:Vert (Fin.cons (α:=fun _:Fin (q+1+1)=>ℕ) (3+2*H)
   (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L))≃ Fin K,Injective (diff f):=by
 let st:=initialState hL e hi hg
 let heights:Fin (q+1+1)→ℕ:=Fin.cons H (fun _=>0)
 have hm:∀i j,i.val≤ j.val→ heights j≤ heights i:=by
  intro i j hij
  cases i using Fin.cases with
  | zero=>cases j using Fin.cases <;> simp [heights]
  | succ i=>
   cases j using Fin.cases with
   | zero=>have hi:=i.isLt;simp only [Fin.val_zero,Fin.val_succ] at hij;omega
   | succ j=>simp [heights]
 have hmax:∀i,heights i≤ H:=by intro i;cases i using Fin.cases <;> simp [heights]
 have ht:Terminal heights 1:=by
  intro i hi
  cases i using Fin.cases with
  | zero=>simp at hi
  | succ i=>simp [heights]
 have res:=z62 H heights hm hmax (Or.inl ⟨st⟩) ht
 have he:(fun i=>profile L i+2*heights i)=
   Fin.cons (α:=fun _:Fin (q+1+1)=>ℕ) (3+2*H)
    (Fin.cons (α:=fun _:Fin (q+1)=>ℕ) 4 L):=by
  funext i
  cases i using Fin.cases <;> simp [heights,profile]
 rw [he] at res
 exact res
end C3.G.FourOdd
namespace C3.G
open C3.B
def Y36.hasGDL {ks:List ℕ} {P Q:ℕ} (hs:Y36 ks P Q):
  OMA.S_arxiv_1908_11300.HasGDL ks:=by
 obtain ⟨N,e,hi,hp,hq⟩:=hs
 have hn:N=Fintype.card (OMA.S_arxiv_1908_11300.Vert ks):=by
  have hc:=Fintype.card_congr e
  simpa only[Fintype.card_fin] using hc.symm
 let f:OMA.S_arxiv_1908_11300.Vert ks≃ Fin (Fintype.card (OMA.S_arxiv_1908_11300.Vert ks)):=
  e.trans (finCongr hn)
 have hstep:∀v:OMA.S_arxiv_1908_11300.Vert ks,step v=OMA.S_arxiv_1908_11300.next v:=by
  rintro ⟨i,j⟩
  change (⟨i,rot j⟩:OMA.S_arxiv_1908_11300.Vert ks)=⟨i,finRotate _ j⟩
  rw [z29]
 have hd:∀v,diff e v=((f (OMA.S_arxiv_1908_11300.next v):ℕ):ℤ)-(f v:ℕ):=by
  intro v
  change ((e (step v)).val:ℤ)-(e v).val=((e (OMA.S_arxiv_1908_11300.next v)).val:ℤ)-(e v).val
  rw [hstep]
 refine ⟨f,?_⟩
 intro v w he
 apply hi
 simpa only[hd] using he
def Y36.z262 {ks:List ℕ} {P:ℕ} (hs:Y36 ks P 2)
  (hks:∀k∈ks,2≤ k) (H:ℕ):Y36 ((3+2*H)::4::ks) 1 1:=by
 obtain ⟨N,e,hi,hp,hg⟩:=hs
 have hL:∀i,2≤ Y22 ks i:=by
  intro i
  exact hks _ (List.getElem_mem i.isLt)
 obtain ⟨K,f,hf⟩:=FourOdd.z261 hL e hi hg H
 have hout:=Y36.ofFn f hf
  (show Y1 1 (diff f) from by intro v;omega)
  (show Y0 1 (diff f) from by intro v;omega)
 have he:List.ofFn (Y22 ks)=ks:=List.ofFn_getElem
 simpa only[List.ofFn_cons,he] using hout
end C3.G
namespace C3.RC
open C3.CC
structure Coverage:Prop where
 ordinary:∀M m:ℕ,3≤ M→ m≤ M→ Known M m 0∨Available 0 M m
 four:∀M m:ℕ,2≤ M→ m≤ M→ Known M m 1∨
  (m< M∧Available 2 (M-1) m)∨(0< m∧Available 2 (M-1) (m-1))
def coverage:Coverage:=by
 constructor
 ·intro M m hM hm
  by_cases hsmall:M<2500
  ·exact Census.ordinary ⟨M,hsmall⟩ m hM hm
  ·exact Or.inr ((C3.SmallThreshold.available M m (by omega) hm).weaken (by decide))
 ·intro M m hM hm
  by_cases hsmall:M-1<2500
  ·have hn:1≤ M-1:=by omega
   have he:(M-1)+1=M:=by omega
   have hout:=Census.four ⟨M-1,hsmall⟩ m hn (by change m≤(M-1)+1; rwa [he])
   simpa only[he] using hout
  ·by_cases htri:m< M
   ·exact Or.inr (Or.inl ⟨htri,C3.SmallThreshold.available (M-1) m (by omega) (by omega)⟩)
   ·exact Or.inr (Or.inr ⟨by omega,C3.SmallThreshold.available (M-1) (m-1) (by omega) (by omega)⟩)
end C3.RC
namespace C3.RP
open C3.G C3.CC C3.B
structure KnownSupply:Prop where
 realize:∀{M m e:ℕ},Known M m e→∀Hs:List ℕ,Hs.length=m→ Hs.Pairwise (·≥·)→
  Y36 (canonical Hs (M-m)++List.replicate e 4) 1 1
def z263 (Hs:List ℕ)(t:ℕ):∀k∈canonical Hs t,2≤ k:=by
 intro k hk
 rcases List.mem_append.mp hk with hk|hk
 ·obtain ⟨h,hh,rfl⟩:=List.mem_map.mp hk
  omega
 ·have he:k=3:=List.eq_of_mem_replicate hk
  omega
def all_odd (sources:C3.AG.Sources) (known:KnownSupply)
  (cover:C3.RC.Coverage) (ks:List ℕ) (hlen:3≤ ks.length)
  (hk:∀k∈ks,3≤ k∧k%2=1):OMA.S_arxiv_1908_11300.HasGDL ks:=by
 obtain ⟨Hs,t,hsort,hperm,hcount⟩:=z245 ks hk
 have hM:3≤ Hs.length+t:=by omega
 have hcases:=cover.ordinary (Hs.length+t) Hs.length hM (by omega)
 rcases hcases with hknown|havail
 ·have out:=known.realize hknown Hs rfl hsort
  have he:Hs.length+t-Hs.length=t:=by omega
  simp only[he,List.replicate_zero,List.append_nil] at out
  exact (out.perm hperm).hasGDL
 ·obtain ⟨p,out⟩:=C3.AG.realize sources havail Hs t rfl rfl hsort
  exact (out.perm hperm).hasGDL
def four_odd (sources:C3.AG.Sources) (known:KnownSupply)
  (cover:C3.RC.Coverage) (ks:List ℕ) (hlen:2≤ ks.length)
  (hk:∀k∈ks,3≤ k∧k%2=1):OMA.S_arxiv_1908_11300.HasGDL (4::ks):=by
 obtain ⟨Hs,t,hsort,hperm,hcount⟩:=z245 ks hk
 have hM:2≤ Hs.length+t:=by omega
 have hcases:=cover.four (Hs.length+t) Hs.length hM (by omega)
 rcases hcases with hknown|htri|hlong
 ·have out:=known.realize hknown Hs rfl hsort
  have he:Hs.length+t-Hs.length=t:=by omega
  simp only[he,List.replicate_one] at out
  have hmove:(canonical Hs t++[4]).Perm (4::canonical Hs t):=List.perm_append_comm
  exact (out.perm (hmove.trans (hperm.cons 4))).hasGDL
 ·have ht:1≤ t:=by omega
  obtain ⟨p,old⟩:=C3.AG.realize sources htri.2 Hs (t-1) rfl (by omega) hsort
  have out:=old.z262 (z263 Hs (t-1)) 0
  have hcomm:([3]++Hs.map (fun h=>5+2*h)).Perm (Hs.map (fun h=>5+2*h)++[3]):=
   List.perm_append_comm
  have hrep:List.replicate t 3=3::List.replicate (t-1) 3:=by
   have he:(t-1)+1=t:=by omega
   calc
    List.replicate t 3=List.replicate ((t-1)+1) 3:=by rw[he]
    _=3::List.replicate (t-1) 3:=List.replicate_succ
  have hrest:(3::canonical Hs (t-1)).Perm (canonical Hs t):=by
   simpa only[canonical,hrep,List.append_assoc,List.singleton_append,List.append_nil,List.cons_append,List.nil_append] using
    hcomm.append_right (List.replicate (t-1) 3)
  have hmove:(3::4::canonical Hs (t-1)).Perm (4::canonical Hs t):=
   (List.Perm.swap 4 3 _).trans (hrest.cons 4)
  have out':Y36 (3::4::canonical Hs (t-1)) 1 1:=by simpa using out
  exact (out'.perm (hmove.trans (hperm.cons 4))).hasGDL
 ·cases Hs with
  | nil=>simp at hlong
  | cons h tail=>
   have htail:tail.Pairwise (·≥·):=hsort.tail
   obtain ⟨p,old⟩:=C3.AG.realize sources hlong.2 tail t rfl (by simp only[List.length_cons] at*;omega) htail
   have out:=old.z262 (z263 tail t) (h+1)
   have he:3+2*(h+1)=5+2*h:=by omega
   rw [he] at out
   have hmove:((5+2*h)::4::canonical tail t).Perm (4::canonical (h::tail) t):=
    List.Perm.swap 4 (5+2*h) _
   exact (out.perm (hmove.trans (hperm.cons 4))).hasGDL
end C3.RP
namespace C3.RP
def sources:C3.AG.Sources where
 triangles:=fun c=>C3.TS.dual_list (C3.TC.Code.actual c)
 fives:=C3.FC.Code.actual
def known:KnownSupply where
 realize:=C3.G.KF.realize
def z264 (cover:C3.RC.Coverage):
  ∀ks:List ℕ,3≤ ks.length→(∀k∈ks,3≤ k∧k%2=1)→ OMA.S_arxiv_1908_11300.HasGDL ks:=
 all_odd sources known cover
def z265 (cover:C3.RC.Coverage):
  ∀ks:List ℕ,2≤ ks.length→(∀k∈ks,3≤ k∧k%2=1)→ OMA.S_arxiv_1908_11300.HasGDL (4::ks):=
 four_odd sources known cover
end C3.RP
namespace OMA.R_arxiv_1908_11300_R1
open OMA.S_arxiv_1908_11300
def H1:Prop:=
 ∀ ks:List ℕ,3≤ ks.length→(∀ k∈ks,3≤ k∧k % 2=1)→
  OMA.S_arxiv_1908_11300.HasGDL ks
def H2:Prop:=
 ∀ ks:List ℕ,2≤ ks.length→(∀ k∈ks,3≤ k∧k % 2=1)→
  OMA.S_arxiv_1908_11300.HasGDL (4::ks)
section
private def card_vert (ks:List ℕ):Fintype.card (Vert ks)=ks.sum:=by
 simp only [Vert,Fintype.card_sigma,Fintype.card_fin]
 induction ks with
 | nil=> simp
 | cons k ks ih=>
  rw [List.sum_cons,← ih]
  simp [Fin.sum_univ_succ]
private def z266 {ks:List ℕ} (f:Vert ks→ℕ)
  (hbound:∀ v,f v < ks.sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - (f v:ℕ)):
  HasGDL ks:=by
 let g:Vert ks→ Fin (Fintype.card (Vert ks)):=
  fun v=> ⟨f v,by rw [card_vert]; exact hbound v⟩
 have hg:Injective g:=fun u v h=> hinj (congrArg Fin.val h)
 have hbij:Bijective g:=
  (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,by simp⟩
 refine ⟨Equiv.ofBijective g hbij,?_⟩
 intro u v h
 exact hdiff h
private def z267 {ks:List ℕ} (h:HasGDL ks):
  ∃ f:Vert ks→ℕ,(∀ v,f v < ks.sum)∧Injective f∧
   Injective fun v=> (f (next v):ℤ) - (f v:ℕ):=by
 rcases h with ⟨e,he⟩
 refine ⟨fun v=> (e v:ℕ),?_,?_,?_⟩
 ·intro v; rw [← card_vert]; exact (e v).isLt
 ·intro u v huv; exact e.injective (Fin.ext huv)
 ·exact he
private def z268 {n:ℕ} (j:Fin n):
  (finRotate n j:ℕ)=if j.1+1 < n then j.1+1 else 0:=by
 cases n with
 | zero=> exact Fin.elim0 j
 | succ m=>
  cases m with
  | zero=>
   simp
  | succ m'=>
   rw [finRotate_apply,Fin.val_add_one]
   have hj:j.1 < m'+2:=j.2
   by_cases h:j.1+1 < m'+2
   ·rw [if_pos h]
    have hne:j ≠ Fin.last (m'+1):=by
     intro heq
     have:j.1=m'+1:=by simpa [Fin.val_last] using congrArg Fin.val heq
     omega
    rw [if_neg hne]
   ·rw [if_neg h]
    have heq:j=Fin.last (m'+1):=Fin.ext (by simp [Fin.val_last]; omega)
    rw [if_pos heq]
private def z269 {m n:ℕ} (h:m=n) (j:Fin m):
  (finRotate m j).cast h=finRotate n (j.cast h):=by
 subst h; rfl
private def z271 {ks₁ ks₂:List ℕ} (hp:ks₁.Perm ks₂) (h:HasGDL ks₁):
  HasGDL ks₂:=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 rcases C3.G.z243 hp.symm with ⟨e,he⟩
 let V:Vert ks₂→ Vert ks₁:=fun v=> ⟨e v.1,v.2.cast (he v.1).symm⟩
 have hV_inj:Injective V:=by
  intro ⟨i₁,j₁⟩ ⟨i₂,j₂⟩ hEq
  have hi:e i₁=e i₂:=congrArg Sigma.fst hEq
  have hi':i₁=i₂:=e.injective hi
  subst hi'
  have hj:j₁.cast (he i₁).symm=j₂.cast (he i₁).symm:=eq_of_heq (Sigma.mk.inj hEq).2
  have hj':j₁=j₂:=Fin.ext (by simpa using congrArg Fin.val hj)
  subst hj'; rfl
 have hV_next:∀ v,V (next v)=next (V v):=by
  intro ⟨i,j⟩
  simp only [V,next]
  exact Sigma.ext rfl (heq_of_eq (z269 (he i).symm j))
 refine z266 (fun v=> f (V v)) ?_ (hinj.comp hV_inj) ?_
 ·intro v
  rw [← hp.sum_eq]
  exact hbound (V v)
 ·intro u v huv
  apply hV_inj
  apply hdiff
  simpa [hV_next] using huv
private def z272:HasGDL []:=
 z266 (fun v=> Fin.elim0 v.1) (fun v=> Fin.elim0 v.1)
  (fun u=> Fin.elim0 u.1) (fun u=> Fin.elim0 u.1)
private def z273:¬ HasGDL [3]:=by
 intro h
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let v0:Vert [3]:=⟨⟨0,by decide⟩,⟨0,by decide⟩⟩
 let v1:Vert [3]:=⟨⟨0,by decide⟩,⟨1,by decide⟩⟩
 let v2:Vert [3]:=⟨⟨0,by decide⟩,⟨2,by decide⟩⟩
 have hn0:next v0=v1:=by decide
 have hn1:next v1=v2:=by decide
 have hn2:next v2=v0:=by decide
 have hb0:f v0 < 3:=hbound v0
 have hb1:f v1 < 3:=hbound v1
 have hb2:f v2 < 3:=hbound v2
 have h01:f v0 ≠ f v1:=fun hEq=> absurd (hinj hEq) (by decide)
 have h02:f v0 ≠ f v2:=fun hEq=> absurd (hinj hEq) (by decide)
 have h12:f v1 ≠ f v2:=fun hEq=> absurd (hinj hEq) (by decide)
 have hd01:(f v1:ℤ) - f v0 ≠ (f v2:ℤ) - f v1:=fun hEq=> by
  have:=hdiff (show (f (next v0):ℤ) - f v0=(f (next v1):ℤ) - f v1 by simpa [hn0,hn1] using hEq)
  exact absurd this (by decide)
 have hd02:(f v1:ℤ) - f v0 ≠ (f v0:ℤ) - f v2:=fun hEq=> by
  have:=hdiff (show (f (next v0):ℤ) - f v0=(f (next v2):ℤ) - f v2 by simpa [hn0,hn2] using hEq)
  exact absurd this (by decide)
 have hd12:(f v2:ℤ) - f v1 ≠ (f v0:ℤ) - f v2:=fun hEq=> by
  have:=hdiff (show (f (next v1):ℤ) - f v1=(f (next v2):ℤ) - f v2 by simpa [hn1,hn2] using hEq)
  exact absurd this (by decide)
 omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def z275 (a b c d e:ℕ)
  (ha:a < 5) (hb:b < 5) (hc:c < 5) (hd:d < 5) (he:e < 5)
  (hab:a < b) (hac:a ≠ c) (had:a ≠ d) (hae:a ≠ e)
  (hbc:b ≠ c) (hbd:b ≠ d) (hbe:b ≠ e)
  (hcd:c ≠ d) (hce:c ≠ e) (hde:d ≠ e)
  (h12:(b:ℤ) - a ≠ (a:ℤ) - b)
  (h13:(b:ℤ) - a ≠ (d:ℤ) - c)
  (h14:(b:ℤ) - a ≠ (e:ℤ) - d)
  (h15:(b:ℤ) - a ≠ (c:ℤ) - e)
  (h23:(a:ℤ) - b ≠ (d:ℤ) - c)
  (h24:(a:ℤ) - b ≠ (e:ℤ) - d)
  (h25:(a:ℤ) - b ≠ (c:ℤ) - e)
  (h34:(d:ℤ) - c ≠ (e:ℤ) - d)
  (h35:(d:ℤ) - c ≠ (c:ℤ) - e)
  (h45:(e:ℤ) - d ≠ (c:ℤ) - e):False:=by
 have h:(∀ a b c d e:Fin 5,
  (a.val < b.val) →
  (a.val ≠ c.val) →
  (a.val ≠ d.val) →
  (a.val ≠ e.val) →
  (b.val ≠ c.val) →
  (b.val ≠ d.val) →
  (b.val ≠ e.val) →
  (c.val ≠ d.val) →
  (c.val ≠ e.val) →
  (d.val ≠ e.val) →
  ((b:ℤ) - a ≠ (a:ℤ) - b) →
  ((b:ℤ) - a ≠ (d:ℤ) - c) →
  ((b:ℤ) - a ≠ (e:ℤ) - d) →
  ((b:ℤ) - a ≠ (c:ℤ) - e) →
  ((a:ℤ) - b ≠ (d:ℤ) - c) →
  ((a:ℤ) - b ≠ (e:ℤ) - d) →
  ((a:ℤ) - b ≠ (c:ℤ) - e) →
  ((d:ℤ) - c ≠ (e:ℤ) - d) →
  ((d:ℤ) - c ≠ (c:ℤ) - e) →
  ((e:ℤ) - d ≠ (c:ℤ) - e) → False):=by decide +kernel
 exact h ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ⟨e,he⟩ hab hac had hae hbc hbd hbe hcd hce hde h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
private def z276:¬ HasGDL [2,3]:=by
 intro h
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let v0:Vert [2,3]:=⟨⟨0,by decide⟩,⟨0,by decide⟩⟩
 let v1:Vert [2,3]:=⟨⟨0,by decide⟩,⟨1,by decide⟩⟩
 let v2:Vert [2,3]:=⟨⟨1,by decide⟩,⟨0,by decide⟩⟩
 let v3:Vert [2,3]:=⟨⟨1,by decide⟩,⟨1,by decide⟩⟩
 let v4:Vert [2,3]:=⟨⟨1,by decide⟩,⟨2,by decide⟩⟩
 have hn0:next v0=v1:=by decide
 have hn1:next v1=v0:=by decide
 have hn2:next v2=v3:=by decide
 have hn3:next v3=v4:=by decide
 have hn4:next v4=v2:=by decide
 have hne:∀ {u v:Vert [2,3]},u ≠ v→ f u ≠ f v:=fun huv hEq=> huv (hinj hEq)
 have hdne:∀ {u v:Vert [2,3]},u ≠ v→(f (next u):ℤ) - f u ≠ (f (next v):ℤ) - f v:=
  fun huv hEq=> huv (hdiff hEq)
 have hab:f v0 ≠ f v1:=hne (by decide)
 have h12:(f v1:ℤ) - f v0 ≠ (f v0:ℤ) - f v1:=by simpa [hn0,hn1] using hdne (show v0 ≠ v1 by decide)
 have h13:(f v1:ℤ) - f v0 ≠ (f v3:ℤ) - f v2:=by simpa [hn0,hn2] using hdne (show v0 ≠ v2 by decide)
 have h14:(f v1:ℤ) - f v0 ≠ (f v4:ℤ) - f v3:=by simpa [hn0,hn3] using hdne (show v0 ≠ v3 by decide)
 have h15:(f v1:ℤ) - f v0 ≠ (f v2:ℤ) - f v4:=by simpa [hn0,hn4] using hdne (show v0 ≠ v4 by decide)
 have h23:(f v0:ℤ) - f v1 ≠ (f v3:ℤ) - f v2:=by simpa [hn1,hn2] using hdne (show v1 ≠ v2 by decide)
 have h24:(f v0:ℤ) - f v1 ≠ (f v4:ℤ) - f v3:=by simpa [hn1,hn3] using hdne (show v1 ≠ v3 by decide)
 have h25:(f v0:ℤ) - f v1 ≠ (f v2:ℤ) - f v4:=by simpa [hn1,hn4] using hdne (show v1 ≠ v4 by decide)
 have h34:(f v3:ℤ) - f v2 ≠ (f v4:ℤ) - f v3:=by simpa [hn2,hn3] using hdne (show v2 ≠ v3 by decide)
 have h35:(f v3:ℤ) - f v2 ≠ (f v2:ℤ) - f v4:=by simpa [hn2,hn4] using hdne (show v2 ≠ v4 by decide)
 have h45:(f v4:ℤ) - f v3 ≠ (f v2:ℤ) - f v4:=by simpa [hn3,hn4] using hdne (show v3 ≠ v4 by decide)
 by_cases hlt:f v0 < f v1
 ·exact z275 (f v0) (f v1) (f v2) (f v3) (f v4)
   (hbound v0) (hbound v1) (hbound v2) (hbound v3) (hbound v4)
   hlt (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   h12 h13 h14 h15 h23 h24 h25 h34 h35 h45
 ·exact z275 (f v1) (f v0) (f v2) (f v3) (f v4)
   (hbound v1) (hbound v0) (hbound v2) (hbound v3) (hbound v4)
   (by omega) (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   (hne (by decide)) (hne (by decide)) (hne (by decide))
   h12.symm h23 h24 h25 h13 h14 h15 h34 h35 h45
private def z277 {ks:List ℕ} (h:HasGDL ks):HasGDL (2::ks):=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let m:=ks.sum
 let g:Vert (2::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> if j.1=0 then 0 else m+1
  | i'+1=> f ⟨⟨i',by simpa using hi⟩,j⟩+1
 have hg_bound:∀ v,g v < (2::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if j.1=0 then 0 else m+1) < 2+m
   split_ifs <;> omega
  | succ i'=>
   have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
   change f ⟨⟨i',by simpa using hi⟩,j⟩+1 < 2+m
   omega
 have hg_inj:Injective g:=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if j₁.1=0 then 0 else m+1)=(if j₂.1=0 then 0 else m+1) at hEq
    have hj1:j₁.1 < 2:=j₁.2
    have hj2:j₂.1 < 2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    change (if j₁.1=0 then 0 else m+1)=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=(if j₂.1=0 then 0 else m+1) at hEq
    have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hg_diff0:∀ j:Fin 2,
   (g (next ⟨⟨0,by simp⟩,j⟩):ℤ) - g ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then (m+1:ℤ) else -(m+1:ℤ):=by
  intro ⟨j,hj⟩
  change ((if (finRotate 2 ⟨j,hj⟩).1=0 then 0 else m+1:ℕ):ℤ) -
   ((if j=0 then 0 else m+1:ℕ):ℤ)=_
  rw [z268]
  interval_cases j <;> simp
 have hg_diffS:∀ (i':ℕ) (hi:i'+1 < (2::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (g (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - g ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine z266 g hg_bound hg_inj ?_
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hg_diff0 j₁,hg_diff0 j₂] at hEq
   have hj1:j₁.1 < 2:=j₁.2
   have hj2:j₂.1 < 2:=j₂.2
   have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
   subst hj; rfl
  | succ i₂'=>
   rw [hg_diff0 j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
   have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
   split_ifs at hEq <;> omega
 | succ i₁'=>
  cases i₂ with
  | zero=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diff0 j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
   have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
   split_ifs at hEq <;> omega
  | succ i₂'=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hv:=hdiff hEq
   have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
   subst h1
   have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
   subst h2; rfl
private def z278 {ks:List ℕ} (k:ℕ) (hk:3≤ k) (h:HasGDL ks):
  HasGDL (2*k::ks):=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let m:=ks.sum
 let b:ℕ:=if (k / 2) % 2=1 then k / 2 else k / 2 - 1
 let r:ℕ→ℕ:=fun i=>
  if k % 2=1 then k - 1 - i
  else if i < b then k - 1 - i
  else if i=b then 0
  else k - i
 have hr_lt:∀ i < k,r i < k:=by
  intro i hi
  dsimp only [r,b]
  split_ifs <;> omega
 have hr_inj:∀ i₁ < k,∀ i₂ < k,r i₁=r i₂→ i₁=i₂:=by
  intro i₁ hi₁ i₂ hi₂ hEq
  dsimp only [r,b] at hEq
  split_ifs at hEq <;> omega
 have hup_inj:∀ i₁ < k,∀ i₂ < k,(r i₁:ℤ) - i₁=(r i₂:ℤ) - i₂→ i₁=i₂:=by
  intro i₁ hi₁ i₂ hi₂ hEq
  dsimp only [r,b] at hEq
  split_ifs at hEq <;> omega
 have hdn_inj:∀ i₁ < k,∀ i₂ < k,
   (r i₁:ℤ) - ((if i₁+1 < k then i₁+1 else 0:ℕ):ℤ)=
   (r i₂:ℤ) - ((if i₂+1 < k then i₂+1 else 0:ℕ):ℤ)→ i₁=i₂:=by
  intro i₁ hi₁ i₂ hi₂ hEq
  dsimp only [r,b] at hEq
  split_ifs at hEq <;> omega
 let g:Vert (2*k::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> if j.1 % 2=0 then j.1 / 2 else m+k+r (j.1 / 2)
  | i'+1=> f ⟨⟨i',by simpa using hi⟩,j⟩+k
 have hg_bound:∀ v,g v < (2*k::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if j.1 % 2=0 then j.1 / 2 else m+k+r (j.1 / 2)) < 2*k+m
   have hj:j.1 < 2*k:=j.2
   have hrl:=hr_lt (j.1 / 2) (by omega)
   split_ifs <;> omega
  | succ i'=>
   have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
   change f ⟨⟨i',by simpa using hi⟩,j⟩+k < 2*k+m
   omega
 have hg_inj:Injective g:=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if j₁.1 % 2=0 then j₁.1 / 2 else m+k+r (j₁.1 / 2))=
     (if j₂.1 % 2=0 then j₂.1 / 2 else m+k+r (j₂.1 / 2)) at hEq
    have hj1:j₁.1 < 2*k:=j₁.2
    have hj2:j₂.1 < 2*k:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     split_ifs at hEq with h1 h2 h2
     ·omega
     ·omega
     ·omega
     ·have:=hr_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
      omega)
    subst hj; rfl
   | succ i₂'=>
    change (if j₁.1 % 2=0 then j₁.1 / 2 else m+k+r (j₁.1 / 2))=
     f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+k at hEq
    have hj1:j₁.1 < 2*k:=j₁.2
    have hb:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+k=
     (if j₂.1 % 2=0 then j₂.1 / 2 else m+k+r (j₂.1 / 2)) at hEq
    have hj2:j₂.1 < 2*k:=j₂.2
    have hb:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+k=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+k at hEq
    have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hg_diff0:∀ j:Fin (2*k),
   (g (next ⟨⟨0,by simp⟩,j⟩):ℤ) - g ⟨⟨0,by simp⟩,j⟩=
    if j.1 % 2=0 then (m+k:ℤ)+(r (j.1 / 2):ℤ) - (j.1 / 2:ℕ)
    else -((m+k:ℤ)+(r (j.1 / 2):ℤ) -
     ((if j.1 / 2+1 < k then j.1 / 2+1 else 0:ℕ):ℤ)):=by
  intro j
  have hj:j.1 < 2*k:=j.2
  change ((if (finRotate (2*k) j).1 % 2=0 then (finRotate (2*k) j).1 / 2
    else m+k+r ((finRotate (2*k) j).1 / 2):ℕ):ℤ) -
   ((if j.1 % 2=0 then j.1 / 2 else m+k+r (j.1 / 2):ℕ):ℤ)=_
  rw [z268]
  by_cases hev:j.1 % 2=0
  ·have hlt:j.1+1 < 2*k:=by omega
   have hmod:(j.1+1) % 2 ≠ 0:=by omega
   have hdiv:(j.1+1) / 2=j.1 / 2:=by omega
   rw [if_pos hlt,if_neg hmod,if_pos hev,if_pos hev,hdiv]
   omega
  ·by_cases hlt:j.1+1 < 2*k
   ·have hmod:(j.1+1) % 2=0:=by omega
    have hdiv:(j.1+1) / 2=j.1 / 2+1:=by omega
    have hdiv_lt:j.1 / 2+1 < k:=by omega
    rw [if_pos hlt,if_pos hmod,if_neg hev,if_neg hev,if_pos hdiv_lt,hdiv]
    omega
   ·have hdiv_nlt:¬ (j.1 / 2+1 < k):=by omega
    rw [if_neg hlt,if_pos (by decide:0 % 2=0),if_neg hev,if_neg hev,if_neg hdiv_nlt]
    simp only [Nat.zero_div,Nat.cast_zero]
    omega
 have hg_diffS:∀ (i':ℕ) (hi:i'+1 < (2*k::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (g (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - g ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+k:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+k:ℕ):ℤ)=_
  omega
 refine z266 g hg_bound hg_inj ?_
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hg_diff0 j₁,hg_diff0 j₂] at hEq
   have hj1:j₁.1 < 2*k:=j₁.2
   have hj2:j₂.1 < 2*k:=j₂.2
   have hr1:=hr_lt (j₁.1 / 2) (by omega)
   have hr2:=hr_lt (j₂.1 / 2) (by omega)
   have hj:j₁=j₂:=Fin.ext (by
    by_cases h1:j₁.1 % 2=0 <;> by_cases h2:j₂.1 % 2=0
    ·rw [if_pos h1,if_pos h2] at hEq
     have:=hup_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
     omega
    ·rw [if_pos h1,if_neg h2] at hEq
     split_ifs at hEq <;> omega
    ·rw [if_neg h1,if_pos h2] at hEq
     split_ifs at hEq <;> omega
    ·rw [if_neg h1,if_neg h2] at hEq
     have:=hdn_inj (j₁.1 / 2) (by omega) (j₂.1 / 2) (by omega) (by omega)
     omega)
   subst hj; rfl
  | succ i₂'=>
   rw [hg_diff0 j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hj1:j₁.1 < 2*k:=j₁.2
   have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
   have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
   have hr1:=hr_lt (j₁.1 / 2) (by omega)
   split_ifs at hEq <;> omega
 | succ i₁'=>
  cases i₂ with
  | zero=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diff0 j₂] at hEq
   have hj2:j₂.1 < 2*k:=j₂.2
   have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
   have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
   have hr2:=hr_lt (j₂.1 / 2) (by omega)
   split_ifs at hEq <;> omega
  | succ i₂'=>
   rw [hg_diffS i₁' hi₁ j₁,hg_diffS i₂' hi₂ j₂] at hEq
   have hv:=hdiff hEq
   have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
   subst h1
   have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
   subst h2; rfl
private def z279 {ks:List ℕ} (h:HasGDL ks):HasGDL (4::4::ks):=by
 rcases z267 h with ⟨f,hbound,hinj,hdiff⟩
 let m:=ks.sum
 let c0:ℕ→ℕ:=fun j=> if j=0 then 0 else if j=1 then m+5 else if j=2 then 1 else m+7
 let c1:ℕ→ℕ:=fun j=> if j=0 then 2 else if j=1 then m+6 else if j=2 then 3 else m+4
 let g:Vert (4::4::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> c0 j.1
  | 1=> c1 j.1
  | i'+2=> f ⟨⟨i',by simpa using hi⟩,j⟩+4
 have hg_bound:∀ v,g v < (4::4::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change c0 j.1 < 4+(4+m)
   have hj:j.1 < 4:=j.2
   dsimp only [c0]; split_ifs <;> omega
  | succ i=>
   cases i with
   | zero=>
    change c1 j.1 < 4+(4+m)
    have hj:j.1 < 4:=j.2
    dsimp only [c1]; split_ifs <;> omega
   | succ i'=>
    have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
    change f ⟨⟨i',by simpa using hi⟩,j⟩+4 < 4+(4+m)
    omega
 have hg_inj:Injective g:=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change c0 j₁.1=c0 j₂.1 at hEq
    have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂=>
    cases i₂ with
    | zero=>
     change c0 j₁.1=c1 j₂.1 at hEq
     have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
     dsimp only [c0,c1] at hEq; split_ifs at hEq <;> omega
    | succ i₂'=>
     change c0 j₁.1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+4 at hEq
     have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
     dsimp only [c0] at hEq; split_ifs at hEq <;> omega
  | succ i₁=>
   cases i₁ with
   | zero=>
    cases i₂ with
    | zero=>
     change c1 j₁.1=c0 j₂.1 at hEq
     have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
     dsimp only [c0,c1] at hEq; split_ifs at hEq <;> omega
    | succ i₂=>
     cases i₂ with
     | zero=>
      change c1 j₁.1=c1 j₂.1 at hEq
      have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
      have hj:j₁=j₂:=Fin.ext (by dsimp only [c1] at hEq; split_ifs at hEq <;> omega)
      subst hj; rfl
     | succ i₂'=>
      change c1 j₁.1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+4 at hEq
      have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
      dsimp only [c1] at hEq; split_ifs at hEq <;> omega
   | succ i₁'=>
    cases i₂ with
    | zero=>
     change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+4=c0 j₂.1 at hEq
     have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
     dsimp only [c0] at hEq; split_ifs at hEq <;> omega
    | succ i₂=>
     cases i₂ with
     | zero=>
      change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+4=c1 j₂.1 at hEq
      have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
      dsimp only [c1] at hEq; split_ifs at hEq <;> omega
     | succ i₂'=>
      change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+4=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+4 at hEq
      have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
      have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
      subst h1
      have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
      subst h2; rfl
 have hg_diff0:∀ j:Fin 4,
   (g (next ⟨⟨0,by simp⟩,j⟩):ℤ) - g ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then (m+5:ℤ) else if j.1=1 then -(m+4:ℤ)
    else if j.1=2 then (m+6:ℤ) else -(m+7:ℤ):=by
  intro ⟨j,hj⟩
  change (c0 (finRotate 4 ⟨j,hj⟩).1:ℤ) - (c0 j:ℤ)=_
  rw [z268]
  interval_cases j <;> simp [c0] <;> omega
 have hg_diff1:∀ j:Fin 4,
   (g (next ⟨⟨1,by simp⟩,j⟩):ℤ) - g ⟨⟨1,by simp⟩,j⟩=
    if j.1=0 then (m+4:ℤ) else if j.1=1 then -(m+3:ℤ)
    else if j.1=2 then (m+1:ℤ) else -(m+2:ℤ):=by
  intro ⟨j,hj⟩
  change (c1 (finRotate 4 ⟨j,hj⟩).1:ℤ) - (c1 j:ℤ)=_
  rw [z268]
  interval_cases j <;> simp [c1] <;> omega
 have hg_diffS:∀ (i':ℕ) (hi:i'+2 < (4::4::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (g (next ⟨⟨i'+2,hi⟩,j⟩):ℤ) - g ⟨⟨i'+2,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+4:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+4:ℕ):ℤ)=_
  omega
 refine z266 g hg_bound hg_inj ?_
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hg_diff0 j₁,hg_diff0 j₂] at hEq
   have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
   have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
   subst hj; rfl
  | succ i₂=>
   cases i₂ with
   | zero=>
    rw [hg_diff0 j₁,hg_diff1 j₂] at hEq
    split_ifs at hEq <;> omega
   | succ i₂'=>
    rw [hg_diff0 j₁,hg_diffS i₂' hi₂ j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
    have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    split_ifs at hEq <;> omega
 | succ i₁=>
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    rw [hg_diff1 j₁,hg_diff0 j₂] at hEq
    split_ifs at hEq <;> omega
   | succ i₂=>
    cases i₂ with
    | zero=>
     rw [hg_diff1 j₁,hg_diff1 j₂] at hEq
     have hj1:j₁.1 < 4:=j₁.2; have hj2:j₂.1 < 4:=j₂.2
     have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
     subst hj; rfl
    | succ i₂'=>
     rw [hg_diff1 j₁,hg_diffS i₂' hi₂ j₂] at hEq
     have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
     have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
     split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    rw [hg_diffS i₁' hi₁ j₁,hg_diff0 j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
    have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    split_ifs at hEq <;> omega
   | succ i₂=>
    cases i₂ with
    | zero=>
     rw [hg_diffS i₁' hi₁ j₁,hg_diff1 j₂] at hEq
     have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
     have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
     split_ifs at hEq <;> omega
    | succ i₂'=>
     rw [hg_diffS i₁' hi₁ j₁,hg_diffS i₂' hi₂ j₂] at hEq
     have hv:=hdiff hEq
     have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
     subst h1
     have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
     subst h2; rfl
private def z280 {k:ℕ} {rest:List ℕ} (hk:2≤ k)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hA1:f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=1)
  (hA2:f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 1):
  ∃ f':Vert ((k+2)::rest)→ℕ,
   (∀ v,f' v < ((k+2)::rest).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   f' ⟨⟨0,by simp⟩,⟨k+1,by simp⟩⟩=0∧
   f' ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩=((k+2)::rest).sum - 2∧
   (∀ v,(f' (next v):ℤ) - f' v=-1→∃ u,(f (next u):ℤ) - f u=-1):=by
 let m:=(k::rest).sum
 have hm:2≤ m:=by simp [m]; omega
 let f':Vert ((k+2)::rest)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=>
   if hj:j.1 < k then f ⟨⟨0,by simp⟩,⟨j.1,hj⟩⟩+1
   else if j.1=k then m+1
   else 0
  | i'+1=> f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1
 have hno_max:∀ u:Vert (k::rest),(f (next u):ℤ) - f u ≠ (m - 1:ℤ):=by
  intro u hEq
  have hu1:=hbound (next u)
  have hu2:=hbound u
  have hfu:f u=0:=by omega
  have hfnu:f (next u)=m - 1:=by omega
  have hnu:next u=⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩:=hinj (by rw [hfnu,hA2])
  rcases u with ⟨⟨ui,hui⟩,uj⟩
  have hui0:ui=0:=by
   have:=congrArg (fun x=> x.1.1) hnu
   simpa [next] using this
  subst hui0
  have huj:(finRotate ((k::rest)[0]) uj).1=0:=congrArg (fun x=> x.2.1) hnu
  rw [z268] at huj
  have huj_lt:uj.1 < k:=uj.2
  have huj_last:uj.1=k - 1:=by
   change (if uj.1+1 < k then uj.1+1 else 0)=0 at huj
   split_ifs at huj <;> omega
  have heq_u:(⟨⟨0,hui⟩,uj⟩:Vert (k::rest))=⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=
   Sigma.ext rfl (heq_of_eq (Fin.ext huj_last))
  rw [heq_u,hA1] at hfu
  omega
 have hf'_bound:∀ v,f' v < ((k+2)::rest).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if hj:j.1 < k then f ⟨⟨0,by simp⟩,⟨j.1,hj⟩⟩+1 else if j.1=k then m+1 else 0) < (k+2)+rest.sum
   split_ifs with hj
   ·have:=hbound ⟨⟨0,by simp⟩,⟨j.1,hj⟩⟩; rw [List.sum_cons] at this; omega
   ·change m+1 < (k+2)+rest.sum; simp only [m,List.sum_cons]; omega
   ·omega
  | succ i'=>
   have:=hbound ⟨⟨i'+1,by simpa using hi⟩,j⟩
   change f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1 < (k+2)+rest.sum
   rw [List.sum_cons] at this; omega
 have hf'_inj:Injective f':=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if hj:j₁.1 < k then f ⟨⟨0,by simp⟩,⟨j₁.1,hj⟩⟩+1 else if j₁.1=k then m+1 else 0)=
     (if hj:j₂.1 < k then f ⟨⟨0,by simp⟩,⟨j₂.1,hj⟩⟩+1 else if j₂.1=k then m+1 else 0) at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases h1:j₁.1 < k <;> by_cases h2:j₂.1 < k
     ·rw [dif_pos h1,dif_pos h2] at hEq
      have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1,h1⟩⟩=f ⟨⟨0,by simp⟩,⟨j₂.1,h2⟩⟩ by omega)
      exact congrArg (fun x=> x.2.1) hv
     ·rw [dif_pos h1,dif_neg h2] at hEq
      have:=hbound ⟨⟨0,by simp⟩,⟨j₁.1,h1⟩⟩; split_ifs at hEq <;> omega
     ·rw [dif_neg h1,dif_pos h2] at hEq
      have:=hbound ⟨⟨0,by simp⟩,⟨j₂.1,h2⟩⟩; split_ifs at hEq <;> omega
     ·rw [dif_neg h1,dif_neg h2] at hEq
      split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    change (if hj:j₁.1 < k then f ⟨⟨0,by simp⟩,⟨j₁.1,hj⟩⟩+1 else if j₁.1=k then m+1 else 0)=
     f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hb:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases h1:j₁.1 < k
    ·rw [dif_pos h1] at hEq
     have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1,h1⟩⟩=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg h1] at hEq
     split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=
     (if hj:j₂.1 < k then f ⟨⟨0,by simp⟩,⟨j₂.1,hj⟩⟩+1 else if j₂.1=k then m+1 else 0) at hEq
    have hb:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases h2:j₂.1 < k
    ·rw [dif_pos h2] at hEq
     have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=f ⟨⟨0,by simp⟩,⟨j₂.1,h2⟩⟩ by omega)
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg h2] at hEq
     split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hf'_diff0:∀ j:Fin (k+2),
   (f' (next ⟨⟨0,by simp⟩,j⟩):ℤ) - f' ⟨⟨0,by simp⟩,j⟩=
    if hlt:j.1 < k - 1 then
     (f (next ⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩):ℤ) - f ⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩
    else if j.1=k - 1 then (m - 1:ℤ)
    else if j.1=k then -(m+1:ℤ)
    else (m:ℤ):=by
  intro j
  have hj:j.1 < k+2:=j.2
  change ((if h1:(finRotate (k+2) j).1 < k then f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1,h1⟩⟩+1
    else if (finRotate (k+2) j).1=k then m+1 else 0:ℕ):ℤ) -
   ((if h2:j.1 < k then f ⟨⟨0,by simp⟩,⟨j.1,h2⟩⟩+1
    else if j.1=k then m+1 else 0:ℕ):ℤ)=_
  by_cases h1:j.1 < k - 1
  ·rw [dif_pos h1]
   have hrot1:(finRotate (k+2) j).1=j.1+1:=by rw [z268]; split_ifs <;> omega
   have hrot2:(finRotate k ⟨j.1,by omega⟩).1=j.1+1:=by
    rw [z268]; simp only [Fin.val_mk]; split_ifs <;> omega
   have hj1:(finRotate (k+2) j).1 < k:=by omega
   have hjk:j.1 < k:=by omega
   rw [dif_pos hj1,dif_pos hjk]
   have hfin:(⟨(finRotate (k+2) j).1,hj1⟩:Fin k)=finRotate k ⟨j.1,by omega⟩:=
    Fin.ext (by simp only [Fin.val_mk]; rw [hrot1,hrot2])
   have hEq1:f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1,hj1⟩⟩=
     f (next ⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩):=by
    congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
   rw [hEq1]; omega
  ·rw [dif_neg h1]
   by_cases h2:j.1=k - 1
   ·rw [if_pos h2]
    have hrot:(finRotate (k+2) j).1=k:=by rw [z268]; split_ifs <;> omega
    have hjk:j.1 < k:=by omega
    have hnlt:¬ (finRotate (k+2) j).1 < k:=by omega
    rw [dif_neg hnlt,if_pos hrot,dif_pos hjk]
    have hfin:(⟨j.1,hjk⟩:Fin k)=⟨k - 1,by omega⟩:=Fin.ext h2
    rw [hfin,hA1]; omega
   ·rw [if_neg h2]
    by_cases h3:j.1=k
    ·rw [if_pos h3]
     have hrot:(finRotate (k+2) j).1=k+1:=by rw [z268]; split_ifs <;> omega
     have hnlt1:¬ (finRotate (k+2) j).1 < k:=by omega
     have hne1:(finRotate (k+2) j).1 ≠ k:=by omega
     have hnlt2:¬ j.1 < k:=by omega
     rw [dif_neg hnlt1,if_neg hne1,dif_neg hnlt2,if_pos h3]
     omega
    ·rw [if_neg h3]
     have h4:j.1=k+1:=by omega
     have hrot:(finRotate (k+2) j).1=0:=by rw [z268]; split_ifs <;> omega
     have hlt0:(finRotate (k+2) j).1 < k:=by omega
     have hnlt2:¬ j.1 < k:=by omega
     rw [dif_pos hlt0,dif_neg hnlt2,if_neg h3]
     have hfin:(⟨(finRotate (k+2) j).1,hlt0⟩:Fin k)=⟨0,by omega⟩:=Fin.ext hrot
     rw [hfin,hA2]; omega
 have hf'_diffS:∀ (i':ℕ) (hi:i'+1 < ((k+2)::rest).length)
   (j:Fin (rest[i']'(by simpa using hi))),
   (f' (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - f' ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i'+1,by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine ⟨f',hf'_bound,hf'_inj,?_,?_,?_,?_⟩
 ·intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    rw [hf'_diff0 j₁,hf'_diff0 j₂] at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases a1:j₁.1 < k - 1 <;> by_cases a2:j₂.1 < k - 1
     ·rw [dif_pos a1,dif_pos a2] at hEq
      have hv:=hdiff hEq
      exact congrArg (fun x=> x.2.1) hv
     ·rw [dif_pos a1,dif_neg a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₁.1,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₁.1,by simp; omega⟩⟩
      split_ifs at hEq
      ·exact absurd hEq (hno_max _)
      ·omega
      ·omega
     ·rw [dif_neg a1,dif_pos a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₂.1,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₂.1,by simp; omega⟩⟩
      split_ifs at hEq
      ·exact absurd hEq.symm (hno_max _)
      ·omega
      ·omega
     ·rw [dif_neg a1,dif_neg a2] at hEq
      split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    rw [hf'_diff0 j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩)
    have hb2:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases a1:j₁.1 < k - 1
    ·rw [dif_pos a1] at hEq
     have hv:=hdiff hEq
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg a1] at hEq
     split_ifs at hEq
     ·exact absurd hEq.symm (hno_max _)
     ·omega
     ·omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diff0 j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩)
    have hb2:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases a2:j₂.1 < k - 1
    ·rw [dif_pos a2] at hEq
     have hv:=hdiff hEq
     have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
    ·rw [dif_neg a2] at hEq
     split_ifs at hEq
     ·exact absurd hEq (hno_max _)
     ·omega
     ·omega
   | succ i₂'=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hv:=hdiff hEq
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 ·change (if hj:k+1 < k then _ else if k+1=k then m+1 else 0)=0
  simp
 ·change (if hj:0 < k then f ⟨⟨0,by simp⟩,⟨0,hj⟩⟩+1 else _)=(k+2)+rest.sum - 2
  rw [dif_pos (by omega:0 < k),hA2]
  simp only [List.sum_cons]; omega
 ·intro ⟨⟨i,hi⟩,j⟩ hEq
  cases i with
  | zero=>
   rw [hf'_diff0 j] at hEq
   by_cases a1:j.1 < k - 1
   ·rw [dif_pos a1] at hEq
    exact ⟨⟨⟨0,by simp⟩,⟨j.1,by simp; omega⟩⟩,hEq⟩
   ·rw [dif_neg a1] at hEq
    split_ifs at hEq <;> omega
  | succ i'=>
   rw [hf'_diffS i' hi j] at hEq
   exact ⟨⟨⟨i'+1,by simpa using hi⟩,j⟩,hEq⟩
private def z281 {k:ℕ} {rest:List ℕ} (hk:2≤ k)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hB1:f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=0)
  (hB2:f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 2):
  ∃ f':Vert ((k+2)::rest)→ℕ,
   (∀ v,f' v < ((k+2)::rest).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   f' ⟨⟨0,by simp⟩,⟨k+1,by simp⟩⟩=1∧
   f' ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩=((k+2)::rest).sum - 1∧
   (∀ v,(f' (next v):ℤ) - f' v=-1→∃ u,(f (next u):ℤ) - f u=-1):=by
 let m:=(k::rest).sum
 have hm:2≤ m:=by simp [m]; omega
 let f':Vert ((k+2)::rest)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=>
   if j.1=0 then m+1
   else if j.1=1 then 0
   else f ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp at this ⊢; omega⟩⟩+1
  | i'+1=> f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1
 have hno_max:∀ u:Vert (k::rest),(f (next u):ℤ) - f u ≠ (m - 1:ℤ):=by
  intro u hEq
  have hu1:=hbound (next u)
  have hu2:=hbound u
  have hfu:f u=0:=by omega
  have hfnu:f (next u)=m - 1:=by omega
  have hu:u=⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=hinj (by rw [hfu,hB1])
  have hrot:next (⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:Vert (k::rest))=
    ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩:=by
   refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
   change (finRotate k ⟨k - 1,by omega⟩).1=0
   rw [z268]; simp only [Fin.val_mk]; split_ifs <;> omega
  rw [hu,hrot,hB2] at hfnu
  omega
 have hf'_bound:∀ v,f' v < ((k+2)::rest).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change (if j.1=0 then m+1 else if j.1=1 then 0
    else f ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp at this ⊢; omega⟩⟩+1) < (k+2)+rest.sum
   split_ifs
   ·change m+1 < (k+2)+rest.sum; simp only [m,List.sum_cons]; omega
   ·omega
   ·have:=hbound ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp at this ⊢; omega⟩⟩
    rw [List.sum_cons] at this; omega
  | succ i'=>
   have:=hbound ⟨⟨i'+1,by simpa using hi⟩,j⟩
   change f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1 < (k+2)+rest.sum
   rw [List.sum_cons] at this; omega
 have hf'_inj:Injective f':=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change (if j₁.1=0 then m+1 else if j₁.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by have:=j₁.2; simp at this ⊢; omega⟩⟩+1)=
     (if j₂.1=0 then m+1 else if j₂.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by have:=j₂.2; simp at this ⊢; omega⟩⟩+1) at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases a1:j₁.1=0 <;> by_cases a2:j₂.1=0
     ·omega
     ·rw [if_pos a1,if_neg a2] at hEq
      by_cases b2:j₂.1=1
      ·rw [if_pos b2] at hEq; omega
      ·rw [if_neg b2] at hEq; have:=hbound ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩; omega
     ·rw [if_neg a1,if_pos a2] at hEq
      by_cases b1:j₁.1=1
      ·rw [if_pos b1] at hEq; omega
      ·rw [if_neg b1] at hEq; have:=hbound ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩; omega
     ·rw [if_neg a1,if_neg a2] at hEq
      by_cases b1:j₁.1=1 <;> by_cases b2:j₂.1=1
      ·omega
      ·rw [if_pos b1,if_neg b2] at hEq; omega
      ·rw [if_neg b1,if_pos b2] at hEq; omega
      ·rw [if_neg b1,if_neg b2] at hEq
       have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩=
         f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩ by omega)
       have:=congrArg (fun x=> x.2.1) hv
       simp at this; omega)
    subst hj; rfl
   | succ i₂'=>
    change (if j₁.1=0 then m+1 else if j₁.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by have:=j₁.2; simp at this ⊢; omega⟩⟩+1)=
     f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hb:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases a1:j₁.1=0
    ·rw [if_pos a1] at hEq; omega
    ·rw [if_neg a1] at hEq
     by_cases b1:j₁.1=1
     ·rw [if_pos b1] at hEq; omega
     ·rw [if_neg b1] at hEq
      have hv:=hinj (show f ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by have:=j₁.2; simp at this ⊢; omega⟩⟩=
        f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
      have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=
     (if j₂.1=0 then m+1 else if j₂.1=1 then 0
     else f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by have:=j₂.2; simp at this ⊢; omega⟩⟩+1) at hEq
    have hb:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases a2:j₂.1=0
    ·rw [if_pos a2] at hEq; omega
    ·rw [if_neg a2] at hEq
     by_cases b2:j₂.1=1
     ·rw [if_pos b2] at hEq; omega
     ·rw [if_neg b2] at hEq
      have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=
        f ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by have:=j₂.2; simp at this ⊢; omega⟩⟩ by omega)
      have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
   | succ i₂'=>
    change f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩=
      f ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hf'_diff0:∀ j:Fin (k+2),
   (f' (next ⟨⟨0,by simp⟩,j⟩):ℤ) - f' ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then -(m+1:ℤ)
    else if j.1=1 then (m - 1:ℤ)
    else if j.1=k+1 then (m:ℤ)
    else (f (next ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp; omega⟩⟩):ℤ) -
     f ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp; omega⟩⟩:=by
  intro j
  have hj:j.1 < k+2:=j.2
  change ((if (finRotate (k+2) j).1=0 then m+1 else if (finRotate (k+2) j).1=1 then 0
    else f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1 - 2,by have:=(finRotate (k+2) j).2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩+1:ℕ):ℤ) -
   ((if j.1=0 then m+1 else if j.1=1 then 0
    else f ⟨⟨0,by simp⟩,⟨j.1 - 2,by simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩+1:ℕ):ℤ)=_
  by_cases h0:j.1=0
  ·rw [if_pos h0]
   have hrot:(finRotate (k+2) j).1=1:=by rw [z268]; split_ifs <;> omega
   rw [if_neg (by omega:(finRotate (k+2) j).1 ≠ 0),if_pos hrot,if_pos h0]
   omega
  ·rw [if_neg h0]
   by_cases h1:j.1=1
   ·rw [if_pos h1]
    have hrot:(finRotate (k+2) j).1=2:=by rw [z268]; split_ifs <;> omega
    rw [if_neg (by omega:(finRotate (k+2) j).1 ≠ 0),
     if_neg (by omega:(finRotate (k+2) j).1 ≠ 1),if_neg h0,if_pos h1]
    have hfin:(⟨(finRotate (k+2) j).1 - 2,by omega⟩:Fin k)=⟨0,by omega⟩:=
     Fin.ext (by simp only [Fin.val_mk]; omega)
    have hEq1:f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1 - 2,by have:=(finRotate (k+2) j).2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩=
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩:=by
     congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
    rw [hEq1,hB2]; omega
   ·rw [if_neg h1]
    by_cases hlast:j.1=k+1
    ·rw [if_pos hlast]
     have hrot:(finRotate (k+2) j).1=0:=by rw [z268]; split_ifs <;> omega
     rw [if_pos hrot,if_neg h0,if_neg h1]
     have hfin:(⟨j.1 - 2,by omega⟩:Fin k)=⟨k - 1,by omega⟩:=
      Fin.ext (by simp only [Fin.val_mk]; omega)
     have hEq1:f ⟨⟨0,by simp⟩,⟨j.1 - 2,by simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩=
       f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=by
      congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
     rw [hEq1,hB1]; omega
    ·rw [if_neg hlast]
     have hrot:(finRotate (k+2) j).1=j.1+1:=by rw [z268]; split_ifs <;> omega
     rw [if_neg (by omega:(finRotate (k+2) j).1 ≠ 0),
      if_neg (by omega:(finRotate (k+2) j).1 ≠ 1),if_neg h0,if_neg h1]
     have hrotk:(finRotate k ⟨j.1 - 2,by omega⟩).1=j.1 - 1:=by
      rw [z268]; simp only [Fin.val_mk]; split_ifs <;> omega
     have hfin:(⟨(finRotate (k+2) j).1 - 2,by omega⟩:Fin k)=
       finRotate k ⟨j.1 - 2,by omega⟩:=
      Fin.ext (by simp only [Fin.val_mk]; rw [hrot,hrotk]; omega)
     have hEq1:f ⟨⟨0,by simp⟩,⟨(finRotate (k+2) j).1 - 2,by have:=(finRotate (k+2) j).2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero]; omega⟩⟩=
       f (next ⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp; omega⟩⟩):=by
      congr 1; exact Sigma.ext rfl (heq_of_eq hfin)
     rw [hEq1]; omega
 have hf'_diffS:∀ (i':ℕ) (hi:i'+1 < ((k+2)::rest).length)
   (j:Fin (rest[i']'(by simpa using hi))),
   (f' (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - f' ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i'+1,by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i'+1,by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i'+1,by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine ⟨f',hf'_bound,hf'_inj,?_,?_,?_,?_⟩
 ·intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  dsimp only at hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    rw [hf'_diff0 j₁,hf'_diff0 j₂] at hEq
    have hj1:j₁.1 < k+2:=j₁.2
    have hj2:j₂.1 < k+2:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by
     by_cases a1:j₁.1=0 <;> by_cases a2:j₂.1=0
     ·omega
     ·rw [if_pos a1,if_neg a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩
      split_ifs at hEq <;> omega
     ·rw [if_neg a1,if_pos a2] at hEq
      have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩)
      have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩
      split_ifs at hEq <;> omega
     ·rw [if_neg a1,if_neg a2] at hEq
      by_cases b1:j₁.1=1 <;> by_cases b2:j₂.1=1
      ·omega
      ·rw [if_pos b1,if_neg b2] at hEq
       by_cases c2:j₂.1=k+1
       ·rw [if_pos c2] at hEq; omega
       ·rw [if_neg c2] at hEq; exact absurd hEq.symm (hno_max _)
      ·rw [if_neg b1,if_pos b2] at hEq
       by_cases c1:j₁.1=k+1
       ·rw [if_pos c1] at hEq; omega
       ·rw [if_neg c1] at hEq; exact absurd hEq (hno_max _)
      ·rw [if_neg b1,if_neg b2] at hEq
       by_cases c1:j₁.1=k+1 <;> by_cases c2:j₂.1=k+1
       ·omega
       ·rw [if_pos c1,if_neg c2] at hEq
        have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩)
        have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₂.1 - 2,by simp; omega⟩⟩
        omega
       ·rw [if_neg c1,if_pos c2] at hEq
        have hb1:=hbound (next ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩)
        have hb2:=hbound ⟨⟨0,by simp⟩,⟨j₁.1 - 2,by simp; omega⟩⟩
        omega
       ·rw [if_neg c1,if_neg c2] at hEq
        have hv:=hdiff hEq
        have:=congrArg (fun x=> x.2.1) hv
        simp at this; omega)
    subst hj; rfl
   | succ i₂'=>
    rw [hf'_diff0 j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩)
    have hb2:=hbound ⟨⟨i₂'+1,by simpa using hi₂⟩,j₂⟩
    by_cases a1:j₁.1=0
    ·rw [if_pos a1] at hEq; omega
    ·rw [if_neg a1] at hEq
     by_cases b1:j₁.1=1
     ·rw [if_pos b1] at hEq; exact absurd hEq.symm (hno_max _)
     ·rw [if_neg b1] at hEq
      by_cases c1:j₁.1=k+1
      ·rw [if_pos c1] at hEq; omega
      ·rw [if_neg c1] at hEq
       have hv:=hdiff hEq
       have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
  | succ i₁'=>
   cases i₂ with
   | zero=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diff0 j₂] at hEq
    have hb1:=hbound (next ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩)
    have hb2:=hbound ⟨⟨i₁'+1,by simpa using hi₁⟩,j₁⟩
    by_cases a2:j₂.1=0
    ·rw [if_pos a2] at hEq; omega
    ·rw [if_neg a2] at hEq
     by_cases b2:j₂.1=1
     ·rw [if_pos b2] at hEq; exact absurd hEq (hno_max _)
     ·rw [if_neg b2] at hEq
      by_cases c2:j₂.1=k+1
      ·rw [if_pos c2] at hEq; omega
      ·rw [if_neg c2] at hEq
       have hv:=hdiff hEq
       have h10:=congrArg (fun x=> x.1.1) hv; simp at h10
   | succ i₂'=>
    rw [hf'_diffS i₁' hi₁ j₁,hf'_diffS i₂' hi₂ j₂] at hEq
    have hv:=hdiff hEq
    have h1:i₁'=i₂':=by have:=congrArg (fun x=> x.1.1) hv; simp at this; exact this
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 ·change (if k+1=0 then m+1 else if k+1=1 then 0
   else f ⟨⟨0,by simp⟩,⟨k+1 - 2,by simp; omega⟩⟩+1)=1
  rw [if_neg (by omega),if_neg (by omega)]
  have hEq1:f ⟨⟨0,by simp⟩,⟨k+1 - 2,by simp; omega⟩⟩=
    f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩:=rfl
  rw [hEq1,hB1]
 ·change m+1=(k+2)+rest.sum - 1
  simp only [m,List.sum_cons]; omega
 ·intro ⟨⟨i,hi⟩,j⟩ hEq
  cases i with
  | zero=>
   rw [hf'_diff0 j] at hEq
   by_cases a1:j.1=0
   ·rw [if_pos a1] at hEq; omega
   ·rw [if_neg a1] at hEq
    by_cases b1:j.1=1
    ·rw [if_pos b1] at hEq; omega
    ·rw [if_neg b1] at hEq
     by_cases c1:j.1=k+1
     ·rw [if_pos c1] at hEq; omega
     ·rw [if_neg c1] at hEq
      exact ⟨⟨⟨0,by simp⟩,⟨j.1 - 2,by have:=j.2; simp only [Fin.getElem_fin,Fin.val_zero,List.getElem_cons_zero] at this ⊢; omega⟩⟩,hEq⟩
  | succ i'=>
   rw [hf'_diffS i' hi j] at hEq
   exact ⟨⟨⟨i'+1,by simpa using hi⟩,j⟩,hEq⟩
private def z282 {k:ℕ} {rest:List ℕ} (hk:2≤ k) (t:ℕ)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hstate:(f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=1∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 1)∨
     (f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=0∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 2))
  (hno_neg1:∀ v,(f (next v):ℤ) - f v ≠ -1):
  ∃ f':Vert ((k+2*t)::rest)→ℕ,
   (∀ v,f' v < ((k+2*t)::rest).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   (∀ v,(f' (next v):ℤ) - f' v ≠ -1):=by
 induction t generalizing k f with
 | zero=>
  exact ⟨f,hbound,hinj,hdiff,hno_neg1⟩
 | succ t ih=>
  have heq:k+2+2*t=k+2*(t+1):=by omega
  rw [← heq]
  rcases hstate with ⟨hA1,hA2⟩ | ⟨hB1,hB2⟩
  ·rcases z280 hk f hbound hinj hdiff hA1 hA2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,hneg1⟩
   exact ih (by omega:2≤ k+2) f1 hb1 hi1 hd1 (Or.inr ⟨hs1,hs2⟩)
    (fun v hv=> by rcases hneg1 v hv with ⟨u,hu⟩; exact hno_neg1 u hu)
  ·rcases z281 hk f hbound hinj hdiff hB1 hB2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,hneg1⟩
   exact ih (by omega:2≤ k+2) f1 hb1 hi1 hd1 (Or.inl ⟨hs1,hs2⟩)
    (fun v hv=> by rcases hneg1 v hv with ⟨u,hu⟩; exact hno_neg1 u hu)
private def z283 {k:ℕ} {rest:List ℕ} (hk:2≤ k) (t:ℕ)
  (f:Vert (k::rest)→ℕ)
  (hbound:∀ v,f v < (k::rest).sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hstate:(f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=1∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 1)∨
     (f ⟨⟨0,by simp⟩,⟨k - 1,by simp; omega⟩⟩=0∧
      f ⟨⟨0,by simp⟩,⟨0,by simp; omega⟩⟩=(k::rest).sum - 2)):
  HasGDL ((k+2*t)::rest):=by
 induction t generalizing k f with
 | zero=> exact z266 f hbound hinj hdiff
 | succ t ih=>
  have heq:k+2+2*t=k+2*(t+1):=by omega
  rw [← heq]
  rcases hstate with ⟨hA1,hA2⟩ | ⟨hB1,hB2⟩
  ·rcases z280 hk f hbound hinj hdiff hA1 hA2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,_⟩
   exact ih (by omega) f1 hb1 hi1 hd1 (Or.inr ⟨hs1,hs2⟩)
  ·rcases z281 hk f hbound hinj hdiff hB1 hB2 with
    ⟨f1,hb1,hi1,hd1,hs1,hs2,_⟩
   exact ih (by omega) f1 hb1 hi1 hd1 (Or.inl ⟨hs1,hs2⟩)
private def z284:HasGDL [4]:=by
 let f:Vert [4]→ℕ:=fun v=>
  match v.2.1 with | 0=> 0 | 1=> 1 | 2=> 3 | _=> 2
 refine z266 f ?_ ?_ ?_
 · dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
private def z285:HasGDL [2,2,3]:=by
 let f:Vert [2,2,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 0 | 0,_=> 3
  | 1,0=> 2 | 1,_=> 4
  | _,0=> 1 | _,1=> 5 | _,_=> 6
 refine z266 f ?_ ?_ ?_
 · dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
private def z286:HasGDL [4,4,3]:=by
 let f:Vert [4,4,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 5 | 0,1=> 6 | 0,2=> 0 | 0,_=> 2
  | 1,0=> 7 | 1,1=> 3 | 1,2=> 10 | 1,_=> 8
  | _,0=> 1 | _,1=> 9 | _,_=> 4
 refine z266 f ?_ ?_ ?_
 · dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
private def z287:HasGDL [3,3]:=by
 let f:Vert [3,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 0 | 0,1=> 1 | 0,_=> 3
  | _,0=> 2 | _,1=> 5 | _,_=> 4
 refine z266 f ?_ ?_ ?_
 · dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
 · unfold Function.Injective; dsimp only [f]; decide +kernel
private def z288 (t:ℕ) (ht:2≤ t):HasGDL [2*t,3]:=by
 let f:Vert [4,3]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 6 | 0,1=> 0 | 0,2=> 3 | 0,_=> 1
  | _,0=> 2 | _,1=> 4 | _,_=> 5
 have hres:=z283 (by omega:2≤4) (t - 2) f
  (by dsimp only [f]; decide +kernel)
  (by unfold Function.Injective; dsimp only [f]; decide +kernel)
  (by unfold Function.Injective; dsimp only [f]; decide +kernel)
  (Or.inl ⟨rfl,rfl⟩)
 have heq:4+2*(t - 2)=2*t:=by omega
 rwa [heq] at hres
private def z289 (t:ℕ) (ht:1≤ t):HasGDL [4,2*t+1]:=by
 let f:Vert [3,4]→ℕ:=fun ⟨i,j⟩=>
  match i.1,j.1 with
  | 0,0=> 6 | 0,1=> 3 | 0,_=> 1
  | _,0=> 0 | _,1=> 2 | _,2=> 5 | _,_=> 4
 have hres:=z283 (by omega:2≤3) (t - 1) f
  (by dsimp only [f]; decide +kernel)
  (by unfold Function.Injective; dsimp only [f]; decide +kernel)
  (by unfold Function.Injective; dsimp only [f]; decide +kernel)
  (Or.inl ⟨rfl,rfl⟩)
 have heq:3+2*(t - 1)=2*t+1:=by omega
 rw [heq] at hres
 exact z271 (List.Perm.swap 4 (2*t+1) []) hres
private def z290 (a:ℕ) (ha:2≤ a):
  ∃ f:Vert [2*a+1]→ℕ,
   (∀ v,f v < [2*a+1].sum)∧
   Injective f∧
   (Injective fun v=> (f (next v):ℤ) - f v)∧
   (∀ v,(f (next v):ℤ) - f v ≠ -1):=by
 let f:Vert [5]→ℕ:=fun ⟨_,j⟩=>
  match j.1 with | 0=> 4 | 1=> 0 | 2=> 2 | 3=> 3 | _=> 1
 have hres:=z282 (by omega:2≤5) (a - 2) f
  (by dsimp only [f]; decide +kernel)
  (by unfold Function.Injective; dsimp only [f]; decide +kernel)
  (by unfold Function.Injective; dsimp only [f]; decide +kernel)
  (Or.inl ⟨rfl,rfl⟩)
  (by dsimp only [f]; decide +kernel)
 have heq:5+2*(a - 2)=2*a+1:=by omega
 rwa [heq] at hres
private def z291 (n:ℕ) (hn:2≤ n) (hne3:n ≠ 3):HasGDL [n]:=by
 by_cases hev:n % 2=0
 ·by_cases h2:n=2
  ·subst h2; exact z277 z272
  ·by_cases h4:n=4
   ·subst h4; exact z284
   ·have hk:3≤ n / 2:=by omega
    have heq:2*(n / 2)=n:=by omega
    rw [← heq]
    exact z278 (n / 2) hk z272
 ·have ha:2≤ n / 2:=by omega
  have heq:2*(n / 2)+1=n:=by omega
  rw [← heq]
  rcases z290 (n / 2) ha with ⟨f,hb,hi,hd,_⟩
  exact z266 f hb hi hd
private def z292 {ks:List ℕ} (hm:1≤ ks.sum)
  (f:Vert ks→ℕ)
  (hbound:∀ v,f v < ks.sum)
  (hinj:Injective f)
  (hdiff:Injective fun v=> (f (next v):ℤ) - f v)
  (hno1:∀ v,(f (next v):ℤ) - f v ≠ 1):
  ∃ f':Vert (3::ks)→ℕ,
   (∀ v,f' v < (3::ks).sum)∧
   Injective f'∧
   (Injective fun v=> (f' (next v):ℤ) - f' v)∧
   f' ⟨⟨0,by simp⟩,⟨2,by simp⟩⟩=0∧
   f' ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩=(3::ks).sum - 2:=by
 let m:=ks.sum
 let c0:ℕ→ℕ:=fun j=> if j=0 then m+1 else if j=1 then m+2 else 0
 let f':Vert (3::ks)→ℕ:=fun ⟨⟨i,hi⟩,j⟩=>
  match i with
  | 0=> c0 j.1
  | i'+1=> f ⟨⟨i',by simpa using hi⟩,j⟩+1
 have hf'_bound:∀ v,f' v < (3::ks).sum:=by
  intro ⟨⟨i,hi⟩,j⟩
  cases i with
  | zero=>
   change c0 j.1 < 3+m
   dsimp only [c0]; split_ifs <;> omega
  | succ i'=>
   have:=hbound ⟨⟨i',by simpa using hi⟩,j⟩
   change f ⟨⟨i',by simpa using hi⟩,j⟩+1 < 3+m
   omega
 have hf'_inj:Injective f':=by
  intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
  cases i₁ with
  | zero=>
   cases i₂ with
   | zero=>
    change c0 j₁.1=c0 j₂.1 at hEq
    have hj1:j₁.1 < 3:=j₁.2; have hj2:j₂.1 < 3:=j₂.2
    have hj:j₁=j₂:=Fin.ext (by dsimp only [c0] at hEq; split_ifs at hEq <;> omega)
    subst hj; rfl
   | succ i₂'=>
    change c0 j₁.1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
    dsimp only [c0] at hEq; split_ifs at hEq <;> omega
  | succ i₁'=>
   cases i₂ with
   | zero=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=c0 j₂.1 at hEq
    have:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
    dsimp only [c0] at hEq; split_ifs at hEq <;> omega
   | succ i₂'=>
    change f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩+1=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩+1 at hEq
    have hv:=hinj (show f ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩=f ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩ by omega)
    have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
    subst h1
    have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
    subst h2; rfl
 have hf'_diff0:∀ j:Fin 3,
   (f' (next ⟨⟨0,by simp⟩,j⟩):ℤ) - f' ⟨⟨0,by simp⟩,j⟩=
    if j.1=0 then 1 else if j.1=1 then -(m+2:ℤ) else (m+1:ℤ):=by
  intro ⟨j,hj⟩
  change (c0 (finRotate 3 ⟨j,hj⟩).1:ℤ) - (c0 j:ℤ)=_
  rw [z268]
  interval_cases j <;> simp [c0] <;> omega
 have hf'_diffS:∀ (i':ℕ) (hi:i'+1 < (3::ks).length) (j:Fin (ks[i']'(by simpa using hi))),
   (f' (next ⟨⟨i'+1,hi⟩,j⟩):ℤ) - f' ⟨⟨i'+1,hi⟩,j⟩=
    (f (next ⟨⟨i',by simpa using hi⟩,j⟩):ℤ) - f ⟨⟨i',by simpa using hi⟩,j⟩:=by
  intro i' hi j
  change ((f (next ⟨⟨i',by simpa using hi⟩,j⟩)+1:ℕ):ℤ) -
   ((f ⟨⟨i',by simpa using hi⟩,j⟩+1:ℕ):ℤ)=_
  omega
 refine ⟨f',hf'_bound,hf'_inj,?_,rfl,by change m+1=3+m - 2; omega⟩
 intro ⟨⟨i₁,hi₁⟩,j₁⟩ ⟨⟨i₂,hi₂⟩,j₂⟩ hEq
 dsimp only at hEq
 cases i₁ with
 | zero=>
  cases i₂ with
  | zero=>
   rw [hf'_diff0 j₁,hf'_diff0 j₂] at hEq
   have hj1:j₁.1 < 3:=j₁.2; have hj2:j₂.1 < 3:=j₂.2
   have hj:j₁=j₂:=Fin.ext (by split_ifs at hEq <;> omega)
   subst hj; rfl
  | succ i₂'=>
   rw [hf'_diff0 j₁,hf'_diffS i₂' hi₂ j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩)
   have hb2:=hbound ⟨⟨i₂',by simpa using hi₂⟩,j₂⟩
   split_ifs at hEq
   ·exact absurd hEq.symm (hno1 _)
   ·omega
   ·omega
 | succ i₁'=>
  cases i₂ with
  | zero=>
   rw [hf'_diffS i₁' hi₁ j₁,hf'_diff0 j₂] at hEq
   have hb1:=hbound (next ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩)
   have hb2:=hbound ⟨⟨i₁',by simpa using hi₁⟩,j₁⟩
   split_ifs at hEq
   ·exact absurd hEq (hno1 _)
   ·omega
   ·omega
  | succ i₂'=>
   rw [hf'_diffS i₁' hi₁ j₁,hf'_diffS i₂' hi₂ j₂] at hEq
   have hv:=hdiff hEq
   have h1:i₁'=i₂':=congrArg (fun x=> x.1.1) hv
   subst h1
   have h2:j₁=j₂:=eq_of_heq (Sigma.mk.inj hv).2
   subst h2; rfl
private def z293 (a b:ℕ) (ha:1≤ a) (hb:1≤ b):
  HasGDL [2*a+1,2*b+1]:=by
 by_cases ha1:a=1
 ·subst ha1
  by_cases hb1:b=1
  ·subst hb1; exact z287
  ·have hb2:2≤ b:=by omega
   rcases z290 b hb2 with ⟨f,hbound,hinj,hdiff,hno_neg1⟩
   let m:=[2*b+1].sum
   let f_rev:Vert [2*b+1]→ℕ:=fun v=> m - 1 - f v
   have hrev_bound:∀ v,f_rev v < m:=fun v=> by have:=hbound v; dsimp only [f_rev]; omega
   have hrev_inj:Injective f_rev:=fun u v hEq=> by
    have:=hbound u; have:=hbound v; dsimp only [f_rev] at hEq; exact hinj (by omega)
   have hrev_diff_eq:∀ v,(f_rev (next v):ℤ) - f_rev v=-((f (next v):ℤ) - f v):=
    fun v=> by have:=hbound (next v); have:=hbound v; dsimp only [f_rev]; omega
   have hrev_diff:Injective fun v=> (f_rev (next v):ℤ) - f_rev v:=by
    intro u v hEq; dsimp only at hEq; rw [hrev_diff_eq,hrev_diff_eq] at hEq
    exact hdiff (show (f (next u):ℤ) - f u=(f (next v):ℤ) - f v by omega)
   have hrev_no1:∀ v,(f_rev (next v):ℤ) - f_rev v ≠ 1:=by
    intro v hEq; rw [hrev_diff_eq] at hEq; exact hno_neg1 v (by omega)
   rcases z292 (by simp) f_rev hrev_bound hrev_inj hrev_diff hrev_no1 with
    ⟨f',hb',hi',hd',_,_⟩
   exact z266 f' hb' hi' hd'
 ·have ha2:2≤ a:=by omega
  rcases z290 a ha2 with ⟨f,hbound,hinj,hdiff,hno_neg1⟩
  let m:=[2*a+1].sum
  let f_rev:Vert [2*a+1]→ℕ:=fun v=> m - 1 - f v
  have hrev_bound:∀ v,f_rev v < m:=fun v=> by have:=hbound v; dsimp only [f_rev]; omega
  have hrev_inj:Injective f_rev:=fun u v hEq=> by
   have:=hbound u; have:=hbound v; dsimp only [f_rev] at hEq; exact hinj (by omega)
  have hrev_diff_eq:∀ v,(f_rev (next v):ℤ) - f_rev v=-((f (next v):ℤ) - f v):=
   fun v=> by have:=hbound (next v); have:=hbound v; dsimp only [f_rev]; omega
  have hrev_diff:Injective fun v=> (f_rev (next v):ℤ) - f_rev v:=by
   intro u v hEq; dsimp only at hEq; rw [hrev_diff_eq,hrev_diff_eq] at hEq
   exact hdiff (show (f (next u):ℤ) - f u=(f (next v):ℤ) - f v by omega)
  have hrev_no1:∀ v,(f_rev (next v):ℤ) - f_rev v ≠ 1:=by
   intro v hEq; rw [hrev_diff_eq] at hEq; exact hno_neg1 v (by omega)
  rcases z292 (by simp) f_rev hrev_bound hrev_inj hrev_diff hrev_no1 with
   ⟨f',hb',hi',hd',hB1,hB2⟩
  have hres:=z283 (by omega:2≤3) (b - 1) f' hb' hi' hd' (Or.inr ⟨hB1,hB2⟩)
  have heq:3+2*(b - 1)=2*b+1:=by omega
  rw [heq] at hres
  exact z271 (List.Perm.swap (2*a+1) (2*b+1) []) hres
private def z294 {ks:List ℕ} {a:ℕ}:
  (ks:Multiset ℕ)={a}↔ks.Perm [a]:=by
 constructor
 ·intro h
  exact Multiset.coe_eq_coe.mp (by simpa using h)
 ·intro h
  simpa using Multiset.coe_eq_coe.mpr h
private def z295 {ks:List ℕ} {a b:ℕ}:
  (ks:Multiset ℕ)={a,b}↔ks.Perm [a,b]:=by
 have heq:({a,b}:Multiset ℕ)=([a,b]:List ℕ):=rfl
 rw [heq,Multiset.coe_eq_coe]
private def z296 {ks:List ℕ} {a:ℕ} (ha:a∈ks):
  ∃ rest:List ℕ,ks.Perm (a::rest):=
 ⟨ks.erase a,List.perm_cons_erase ha⟩
private def z297 (h1:H1) (h2:H2):
  ∀ n:ℕ,∀ ks:List ℕ,ks.length=n→(∀ k∈ks,2≤ k)→
   ¬ ((ks:Multiset ℕ)={3}∨(ks:Multiset ℕ)={2,3})→ HasGDL ks:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro ks hlen hge hne
  by_cases hev:∃ k∈ks,k % 2=0∧k ≠ 4
  ·rcases hev with ⟨k,hk_mem,hk_ev,hk_ne4⟩
   have hk_ge:2≤ k:=hge k hk_mem
   rcases z296 hk_mem with ⟨rest,hperm⟩
   have hlen_rest:rest.length < n:=by
    have:=hperm.length_eq; simp at this; omega
   have hge_rest:∀ x∈rest,2≤ x:=fun x hx=>
    hge x (hperm.mem_iff.mpr (List.mem_cons_of_mem k hx))
   by_cases hbad:(rest:Multiset ℕ)={3}∨(rest:Multiset ℕ)={2,3}
   ·rcases hbad with h3 | h23
    ·have hp3:rest.Perm [3]:=z294.mp h3
     have hks:ks.Perm [k,3]:=hperm.trans (hp3.cons k)
     by_cases hk2:k=2
     ·subst hk2
      exact absurd (Or.inr (z295.mpr hks)) hne
     ·have ht:3≤ k / 2:=by omega
      have heq:2*(k / 2)=k:=by omega
      have hgoal:HasGDL [k,3]:=by
       rw [← heq]; exact z288 (k / 2) (by omega)
      exact z271 hks.symm hgoal
    ·have hp23:rest.Perm [2,3]:=z295.mp h23
     have hks:ks.Perm [k,2,3]:=hperm.trans (hp23.cons k)
     by_cases hk2:k=2
     ·subst hk2
      exact z271 hks.symm z285
     ·have ht:3≤ k / 2:=by omega
      have heq:2*(k / 2)=k:=by omega
      have hgoal:HasGDL [2,k,3]:=by
       apply z277
       rw [← heq]; exact z288 (k / 2) (by omega)
      exact z271 ((List.Perm.swap k 2 [3]).trans hks.symm) hgoal
   ·have hrest_gdl:HasGDL rest:=ih rest.length hlen_rest rest rfl hge_rest hbad
    have hcons:HasGDL (k::rest):=by
     by_cases hk2:k=2
     ·subst hk2; exact z277 hrest_gdl
     ·have ht:3≤ k / 2:=by omega
      have heq:2*(k / 2)=k:=by omega
      rw [← heq]; exact z278 (k / 2) ht hrest_gdl
    exact z271 hperm.symm hcons
  ·push Not at hev
   by_cases h4:4∈ks
   ·rcases z296 h4 with ⟨rest,hperm⟩
    by_cases h4':4∈rest
    ·rcases z296 h4' with ⟨rest2,hperm2⟩
     have hks:ks.Perm (4::4::rest2):=hperm.trans (hperm2.cons 4)
     have hlen2:rest2.length < n:=by
      have:=hks.length_eq; simp at this; omega
     have hge2:∀ x∈rest2,2≤ x:=fun x hx=>
      hge x (hks.mem_iff.mpr (by simp [hx]))
     by_cases hbad2:(rest2:Multiset ℕ)={3}∨(rest2:Multiset ℕ)={2,3}
     ·rcases hbad2 with h3 | h23
      ·have hp3:rest2.Perm [3]:=z294.mp h3
       have hks3:ks.Perm [4,4,3]:=hks.trans ((hp3.cons 4).cons 4)
       exact z271 hks3.symm z286
      ·have hp23:rest2.Perm [2,3]:=z295.mp h23
       have h2mem:2∈ks:=hks.mem_iff.mpr (by simp [hp23.mem_iff])
       exact absurd (hev 2 h2mem (by decide)) (by decide)
     ·have hrest2_gdl:HasGDL rest2:=ih rest2.length hlen2 rest2 rfl hge2 hbad2
      exact z271 hks.symm (z279 hrest2_gdl)
    ·have hodd:∀ k∈rest,3≤ k∧k % 2=1:=by
      intro k hk
      have hk_mem:k∈ks:=hperm.mem_iff.mpr (List.mem_cons_of_mem 4 hk)
      have hk_ge:2≤ k:=hge k hk_mem
      have hk_ne4:k ≠ 4:=fun hEq=> h4' (hEq ▸ hk)
      have hk_odd:k % 2=1:=by
       by_contra hnot
       have:k % 2=0:=by omega
       exact hk_ne4 (hev k hk_mem this)
      exact ⟨by omega,hk_odd⟩
     match rest with
     | []=> exact z271 hperm.symm z284
     | [a]=>
      have ha:=hodd a (by simp)
      have heq:2*(a / 2)+1=a:=by omega
      have hgoal:HasGDL [4,a]:=by
       rw [← heq]; exact z289 (a / 2) (by omega)
      exact z271 hperm.symm hgoal
     | a::b::tail=>
      exact z271 hperm.symm (h2 (a::b::tail) (by simp) hodd)
   ·have hodd:∀ k∈ks,3≤ k∧k % 2=1:=by
     intro k hk
     have hk_ge:2≤ k:=hge k hk
     have hk_ne4:k ≠ 4:=fun hEq=> h4 (hEq ▸ hk)
     have hk_odd:k % 2=1:=by
      by_contra hnot
      have:k % 2=0:=by omega
      exact hk_ne4 (hev k hk this)
     exact ⟨by omega,hk_odd⟩
    match ks with
    | []=> exact z272
    | [a]=>
     have ha:=hodd a (by simp)
     have hne3:a ≠ 3:=by
      intro h3; subst h3
      exact hne (Or.inl rfl)
     exact z291 a (by omega) hne3
    | [a,b]=>
     have ha:=hodd a (by simp)
     have hb:=hodd b (by simp)
     have hea:2*(a / 2)+1=a:=by omega
     have heb:2*(b / 2)+1=b:=by omega
     rw [← hea,← heb]
     exact z293 (a / 2) (b / 2) (by omega) (by omega)
    | a::b::c::tail=>
     exact h1 (a::b::c::tail) (by simp) hodd
def main:H1→ H2→ type_of% @OMA.S_arxiv_1908_11300.main:=by
 intro h1 h2 ks hge
 constructor
 ·intro hgdl hbad
  rcases hbad with h3 | h23
  ·exact z273 (z271 (z294.mp h3) hgdl)
  ·exact z276 (z271 (z295.mp h23) hgdl)
 ·intro hne
  exact z297 h1 h2 ks.length ks rfl hge hne
end
end OMA.R_arxiv_1908_11300_R1
theorem OMA.solution:type_of% @OMA.S_arxiv_1908_11300.main:=
 OMA.R_arxiv_1908_11300_R1.main
  (C3.RP.z264 C3.RC.coverage)
  (C3.RP.z265 C3.RC.coverage)

end
