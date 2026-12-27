import OMAReductions.R_opg_length_of_surreal_product_R1

/-
Credit: @GusEllerm
This file contains a shortened port of parts of two Lean developments, both licensed under the Apache License 2.0,
https://www.apache.org/licenses/LICENSE-2.0.
1. https://github.com/gaearon/gonshor-birthday (commit 9843b9b7d84e937e06644e51f38a9f813a5c7ba9, folder GonshorBirthday/),
   the proof of birthday (x * y) ≤ birthday x ⨳ birthday y for surreal numbers. Copyright (c) 2026 Dan Abramov, Violeta
   Hernández Palacios. Its formalization.yaml names https://github.com/gaearon/conway-refinement as the origin of the
   normal form infrastructure.
2. https://github.com/vihdzp/combinatorial-games (commit ecb008ed1eef7928eed7150f1597b0f635d2253a, folder
   CombinatorialGames/), the library of games and surreal numbers under it. Copyright (c) 2019 Mario Carneiro; 2022, 2025,
   2026 Violeta Hernández Palacios; 2024 Theodore Hwa; 2025 Aaron Liu; 2025 Yuyang Zhao. Authors named in the files used:
   Reid Barton, Mario Carneiro, Isabel Longbottom, Kim Morrison, Apurva Nakade, Violeta Hernández Palacios, Junyan Xu,
   Theodore Hwa, Aaron Liu, Fox Thomson, Yuyang Zhao.
Changes: ported to Lean 4.33.1, merged into one file, only the needed declarations kept, comments, notations and attributes
removed, names and layout shortened. The bridge from the definitions of the problem (sign expansions) to that library, at
the end of the file, is new.
-/
noncomputable section
universe u v w
section
instance Sum.Lex.cV{α β:Type*}[LT α][LT β][WellFoundedLT α][WellFoundedLT β]:
  WellFoundedLT (α⊕ₗ β):=
 ⟨Sum.lex_wf IsWellFounded.wf IsWellFounded.wf⟩
lemma Ordinal.br{α β:Type u}[LinearOrder α][LinearOrder β]
  [WellFoundedLT α][WellFoundedLT β]:
  Ordinal.type (α:=α⊕ₗ β) (· <·)=
   Ordinal.type (α:=α) (· <·)+Ordinal.type (α:=β) (· <·):=
 Ordinal.type_sum_lex (α:=α) (β:=β) (· <·) (· <·)
lemma Ordinal.bd{α β:Type u}[LinearOrder α][LinearOrder β]
  [WellFoundedLT α][WellFoundedLT β]:
  Ordinal.type (α:=α×ₗ β) (· <·)=
   Ordinal.type (α:=β) (· <·)*Ordinal.type (α:=α) (· <·):=
 Ordinal.type_prod_lex (α:=β) (β:=α) (· <·) (· <·)
def OrderIso.prodCongr{α β γ δ:Type*}[Preorder α][Preorder β][Preorder γ][Preorder δ]
  (e:α≃o β)(f:γ≃o δ):α×γ≃o β×δ where
 toEquiv:=Equiv.prodCongr e.toEquiv f.toEquiv
 map_rel_iff':=by
  rintro⟨a,c⟩ ⟨b,d⟩
  exact and_congr e.le_iff_le f.le_iff_le
def OrderIso.uniqueProd(α β:Type*)[Preorder α][Preorder β][Unique β]:β×α≃o α where
 toEquiv:=Equiv.uniqueProd α β
 map_rel_iff':=by
  rintro⟨a,c⟩ ⟨b,d⟩
  simp[Prod.le_def,Subsingleton.elim a b]
end
section
inductive aV where
 | left :aV
 | right:aV
deriving DecidableEq,Inhabited
instance:Fintype aV:=⟨{.left, .right},fun x=>by cases x<;>simp⟩
open aV
end
section
section
def aA(α:Type (u+1)):Type (u+1):=
 {s:aV→Set α//∀p,Small.{u} (s p)}
namespace aA
lemma ext{α:Type (u+1)}{x y:aA α}:x.1=y.1→x=y:=Subtype.ext
instance{α:Type (u+1)}(x:aA α)(p:aV):Small.{u} (x.1 p):=x.2 p
instance:Functor aA where
 map f s:=⟨(f '' s.1 ·),fun _↦by infer_instance⟩
instance:QPF aA where
 P:=⟨aV→Type u,fun x↦Σ p,PLift (x p)⟩
 abs x:=⟨fun p↦Set.range (x.2∘ .mk p∘PLift.up),fun _↦by infer_instance⟩
 repr x:=⟨fun p↦Shrink (x.1 p),Sigma.rec (fun _ y↦((equivShrink _).symm y.1).1)⟩
 abs_repr x:=by apply aA.ext;ext;simp[←(equivShrink _).exists_congr_right]
 abs_map f:=by intro⟨x,f⟩;apply aA.ext;ext;simp[PFunctor.map,Functor.map]
end aA
end
end
section
open Set Pointwise
section
def ai:Type (u+1):=
 QPF.Fix aA
namespace ai
export aV (left right)
def aE(p:aV)(x:ai.{u}):Set ai.{u}:=x.dest.1 p
instance(p:aV)(x:ai.{u}):Small.{u} (x.aE p):=x.dest.2 p
def ak:ai→ai→Prop:=
 Relation.TransGen fun x y=>x∈⋃p,y.aE p
lemma ak.al{p}{x y:ai}(h:x∈y.aE p):ak x y:=
 Relation.TransGen.single (Set.mem_iUnion_of_mem p h)
lemma ak.trans{x y z:ai}(h₁:ak x y)(h₂:ak y z):
  ak x z:=
 Relation.TransGen.trans h₁ h₂
lemma ar:WellFounded ak:=by
 refine⟨fun x=>Acc.transGen ?_⟩
 apply QPF.Fix.ind
 unfold aE
 rintro _ ⟨⟨st,d8⟩,rfl⟩
 constructor
 rintro y hy
 erw[QPF.Fix.dest_mk,mem_iUnion]at hy
 obtain⟨_,⟨_,h⟩,_,rfl⟩:=hy
 exact h
instance:IsWellFounded ai ak:=⟨ar⟩
instance:WellFoundedRelation ai:=⟨ak,ar⟩
instance:LE ai where
 le:=Sym2.GameAdd.recursion ar fun x y le↦
  (∀z (h:z∈(ai.aE .left x)),¬le y z (Sym2.GameAdd.snd_fst (.al h)))∧
  (∀z (h:z∈(ai.aE .right y)),¬le z x (Sym2.GameAdd.fst_snd (.al h)))
lemma aw{x y:ai}:
  x≤y↔(∀z∈(ai.aE .left x),(¬y≤z))∧(∀z∈(ai.aE .right y),(¬z≤x)):=
 propext_iff.1<| Sym2.GameAdd.recursion_eq ..
lemma aP{x y:ai}:
  (¬y≤x)↔(∃z∈(ai.aE .left y),x≤z)∨(∃z∈(ai.aE .right x),z≤y):=by
 simpa[not_and_or,-not_and]using aw.not
lemma a9{x y z:ai}(h:x≤y)(h':z∈(ai.aE .left x)):(¬y≤z):=
 (aw.1 h).1 z h'
lemma aY{x y z:ai}(h:x≤y)(h':z∈(ai.aE .right y)):(¬z≤x):=
 (aw.1 h).2 z h'
lemma b8{x y z:ai}(h:x≤z)(h':z∈(ai.aE .left y)):(¬y≤x):=
 aP.2<| Or.inl ⟨z,h',h⟩
lemma b2{x y z:ai}(h:z≤y)(h':z∈(ai.aE .right x)):(¬y≤x):=
 aP.2<| Or.inr ⟨z,h',h⟩
lemma ch{x:ai}:x≤x:=by
 rw[aw]
 constructor<;>intro y hy
 exacts [b8 ch hy,b2 ch hy]
termination_by x
decreasing_by (all_goals solve_by_elim [Prod.Lex.left,Prod.Lex.right,PSigma.Lex.left,PSigma.Lex.right,ai.ak.al,ai.ak.trans,Subtype.prop])
lemma bh{x y z:ai}(h₁:x≤y)(h₂:y≤z):x≤z:=by
 rw[aw]
 constructor<;>intro a ha c5
 exacts [a9 h₁ ha (bh h₂ c5),aY h₂ ha (bh c5 h₁)]
termination_by ar.cutExpand.wrap {x,y,z}
decreasing_by
 on_goal 1=>convert! Relation.cutExpand_add_single {y,z} (ak.al ha)
 on_goal 2=>convert Relation.cutExpand_single_add (ak.al ha) {x,y}
 all_goals simp[←Multiset.singleton_add,add_comm,add_assoc,WellFounded.wrap]
instance:Preorder ai where
 le_refl _:=ch
 le_trans x y z:=bh
end ai
end
end
section
section
namespace ai
class inductive aj:ai→Prop where
 | mk {x:ai}:(∀y∈(ai.aE .left x),∀z∈(ai.aE .right x),y<z)→(∀p,∀y∈x.aE p,aj y)→aj x
lemma bW{x:ai}:aj x↔
  (∀y∈(ai.aE .left x),∀z∈(ai.aE .right x),y<z)∧(∀p,∀y∈x.aE p,aj y):=
 ⟨fun | .mk h h'=>⟨h,h'⟩,fun h=> .mk h.1 h.2⟩
namespace aj
variable{x y z:ai}
lemma bE[h:aj x](hy:y∈(ai.aE .left x))(hz:z∈(ai.aE .right x)):y<z:=
 (bW.1 h).1 y hy z hz
protected theorem al {p:aV} [h:aj x] (hy:y∈x.aE p):aj y:=
 (bW.1 h).2 p y hy
protected instance dJ (x:Subtype aj):aj x.1:=x.2
protected instance aE {x:ai} [aj x] {p:aV} (y:x.aE p):aj y:=
 .al y.2
protected theorem bj {x y:ai} [aj x] [aj y]:¬x≤y→y≤x:=by
 rw[aP,aw]
 rintro(⟨z,hz,h⟩ | ⟨z,hz,h⟩)<;>constructor<;>intro a ha h'
 ·have:=ai.aj.al hz;have:=ai.aj.al ha
  exact a9 h' hz (aj.bj (a9 h ha))
 ·exact(bE hz ha).not_ge (h'.trans h)
 ·exact(bE ha hz).not_ge (h.trans h')
 ·have:=ai.aj.al hz;have:=ai.aj.al ha
  exact aY h' hz (aj.bj (aY h ha))
termination_by x
decreasing_by (all_goals solve_by_elim [Prod.Lex.left,Prod.Lex.right,PSigma.Lex.left,PSigma.Lex.right,ai.ak.al,ai.ak.trans,Subtype.prop])
protected theorem lt_of_not_ge [aj x] [aj y] (h:¬x≤y):y<x:=
 (aj.bj h).lt_of_not_ge h
@[simp]
protected theorem dk [aj x] [aj y]:¬x≤y↔y<x:=
 ⟨aj.lt_of_not_ge,not_le_of_gt⟩
@[simp]
protected theorem not_lt [aj x] [aj y]:¬x<y↔y≤x:=
 not_iff_comm.1 aj.dk
end aj
end ai
end
end
section
open Order Set
section
section
def aa:Type _:=
 Ordinal deriving Zero,One,Nontrivial,Inhabited,WellFoundedRelation
namespace aa
instance:PartialOrder aa:=inferInstanceAs (PartialOrder Ordinal)
instance:SuccOrder aa:=inferInstanceAs (SuccOrder Ordinal)
instance:OrderBot aa:=inferInstanceAs (OrderBot Ordinal)
instance:NoMaxOrder aa:=inferInstanceAs (NoMaxOrder Ordinal)
instance:IsBotZeroClass aa:=inferInstanceAs (IsBotZeroClass Ordinal)
instance:NeZero (1:aa):=inferInstanceAs (NeZero (1:Ordinal))
instance:WellFoundedLT aa:=inferInstanceAs (WellFoundedLT Ordinal)
instance:ConditionallyCompleteLinearOrderBot aa:=
 inferInstanceAs (ConditionallyCompleteLinearOrderBot Ordinal)
lemma lt_wf:@WellFounded aa (· <·):=wellFounded_lt
def of:Ordinal≃o aa:= .refl _
def val:aa≃o Ordinal:= .refl _
@[simp] lemma dK: .symm aa.of=aa.val:=rfl
@[simp] lemma dF: .symm aa.val=aa.of:=rfl
@[simp] lemma bI(a):aa.of (aa.val a)=a:=rfl
@[simp] lemma bk(a):aa.val (aa.of a)=a:=rfl
lemma cz{a b}:aa.val a≤b↔a≤aa.of b:= .rfl
lemma bl{a b}:aa.val a<b↔a<aa.of b:= .rfl
lemma cA{a b}:aa.val a=b↔a=aa.of b:= .rfl
@[simp] lemma da:(⊥:aa)=0:=rfl
@[simp] lemma cy:(⊥:WithTop aa)=0:=rfl
@[simp] lemma c6:aa.of 0=0:=rfl
@[simp] lemma cp:aa.val 0=0:=rfl
@[simp] lemma dS:aa.of 1=1:=rfl
@[simp] lemma dL:aa.val 1=1:=rfl
@[simp] lemma dm{a}:aa.of a=0↔a=0:= .rfl
@[simp] lemma db{a}:aa.val a=0↔a=0:= .rfl
@[simp] lemma dT{a}:0<aa.of a↔0<a:= .rfl
@[simp] lemma dM{a}:0<aa.val a↔0<a:= .rfl
@[simp] lemma dA{a}:aa.of a=1↔a=1:= .rfl
@[simp] lemma dn{a}:aa.val a=1↔a=1:= .rfl
@[simp] lemma dB{a}:aa.of a≤1↔a≤1:= .rfl
@[simp] lemma dq{a}:aa.val a≤1↔a≤1:= .rfl
@[simp] lemma dC{a}:1<aa.of a↔1<a:= .rfl
@[simp] lemma dr{a}:1<aa.val a↔1<a:= .rfl
@[simp]
lemma dN(a:Ordinal):Order.succ (aa.of a)=aa.of (a+1):=
 rfl
end aa
end
section
namespace aa
instance(a:aa.{u}):Small.{u} (Set.Iio a):=Ordinal.small_Iio a
instance(a:aa.{u}):Small.{u} (Set.Iic a):=Ordinal.small_Iic a
instance:IsEmpty (Set.Iio (0:aa)):=Set.isEmpty_Iio_zero (α:=Ordinal)
instance:Unique (Set.Iio (1:aa)):=Ordinal.uniqueIioOne
@[simp]
lemma bJ:
  (default:Set.Iio (1:aa))=⟨0,zero_lt_one' aa⟩:=
 rfl
lemma bddAbove_of_small(s:Set aa.{u})[hs:Small.{u} s]:BddAbove s:=
 @Ordinal.bddAbove_of_small s hs
lemma le_iSup{ι:Type*}(f:ι→aa.{u})[Small.{u} ι](i:ι):f i≤ iSup f:=
 Ordinal.le_iSup f i
lemma iSup_le_iff{ι:Type*}{f:ι→aa.{u}}{a:aa.{u}}[Small.{u} ι]:
  ⨆i,f i≤a↔∀i,f i≤a:=
 Ordinal.iSup_le_iff
lemma lt_iSup_iff{ι:Type*}[Small.{u} ι](f:ι→aa.{u}){x}:
  x<⨆i,f i↔∃i,x<f i:=
 Ordinal.lt_iSup_iff
end aa
end
namespace aa
variable{a b c d a' b' c':aa.{u}}
def b3(a b:aa.{u}):aa.{u}:=
 max (⨆x:Iio a,succ (b3 x.1 b)) (⨆x:Iio b,succ (b3 a x.1))
termination_by (a,b)
decreasing_by all_goals cases x;decreasing_tactic
instance:Add aa:=⟨b3⟩
lemma bm(a b:aa):
  a+b=max (⨆x:Iio a,succ (x.1+b)) (⨆x:Iio b,succ (a+x.1)):=by
 change b3 ..=_
 rw[b3]
 rfl
lemma aK:a<b+c↔(∃b'<b,a≤b'+c)∨∃c'<c,a≤b+c':=by
 rw[bm]
 simp[aa.lt_iSup_iff]
lemma b4:b+c≤a↔(∀b'<b,b'+c<a)∧∀c'<c,b+c'<a:=by
 rw[←not_lt,aK]
 simp
instance:AddLeftStrictMono aa where
 elim _a _b _c h:=aK.2 (.inr ⟨_,h,le_rfl⟩)
instance:AddRightStrictMono aa where
 elim _a _b _c h:=aK.2 (.inl ⟨_,h,le_rfl⟩)
instance:AddLeftMono aa:=
 addLeftMono_of_addLeftStrictMono _
instance:AddRightMono aa:=
 addRightMono_of_addRightStrictMono _
lemma bn(a b:aa):a+b=b+a:=by
 rw[bm,bm,max_comm]
 congr with x<;>cases x<;>exact congrArg _ (bn ..)
termination_by (a,b)
lemma bT (a:aa):a+0=a:=by
 rw[bm,ciSup_of_empty fun _:Iio 0↦_,max_bot_right]
 convert iSup_succ a with x
 cases x
 exact bT _
termination_by a
lemma aR(f:aa.{u}→aa.{u})(h:Monotone f):
  ⨆x:Iio (a+b),f x=max (⨆a':Iio a,f (a'.1+b)) (⨆b':Iio b,f (a+b'.1)):=by
 apply(max_le _ _).antisymm'
 ·rw[iSup_le_iff]
  rintro⟨i,hi⟩
  obtain⟨x,hx,hi⟩ | ⟨x,hx,hi⟩:=aK.1 hi
  ·exact le_max_of_le_left ((h hi).trans<| le_iSup (fun x:Iio a↦_) ⟨x,hx⟩)
  ·exact le_max_of_le_right ((h hi).trans<| le_iSup (fun x:Iio b↦_) ⟨x,hx⟩)
 all_goals
  refine csSup_le_csSup' (bddAbove_of_small _) fun _↦ ?_
  aesop
lemma bF(a b c:aa):a+b+c=a+(b+c):=by
 rw[bm,bm a (b+c)]
 rw[aR (fun _↦succ _) (succ_mono.comp add_right_mono),
  aR (fun _↦succ _) (succ_mono.comp add_left_mono),max_assoc]
 congr with x<;>cases x<;>exact congrArg _ (bF ..)
termination_by (a,b,c)
instance:AddCommMonoid aa where
 add_zero:=bT
 zero_add x:=by rw[bn,bT]
 add_comm:=bn
 add_assoc:=bF
 nsmul:=nsmulRec
instance:IsOrderedCancelAddMonoid aa where
 add_le_add_left _ _:=add_le_add_left
 le_of_add_le_add_left a b c h:=by
  by_contra! h'
  exact h.not_gt (add_lt_add_right h' a)
lemma cq:a≤b+a:=by simp
lemma bo:a≤a+b:=by simp
@[simp]
lemma cU:a+b=0↔a=0∧b=0:=by
 refine⟨fun h↦ ?_, ?_⟩
 ·repeat rw[←le_zero_iff]
  exact⟨bo.trans_eq h,cq.trans_eq h⟩
 ·simp+contextual
lemma bf(a:aa):succ a=a+1:=by
 rw[bm,ciSup_unique (s:=fun _:Iio 1↦_),bJ,add_zero,
  eq_comm,max_eq_right_iff,iSup_le_iff]
 rintro⟨i,hi⟩
 rwa[←bf,succ_le_succ_iff,succ_le_iff]
termination_by a
instance:SuccAddOrder aa:=⟨by exact bf⟩
@[simp] lemma ds (a:Ordinal):of (a+1)=of a+1:=succ_eq_add_one _
@[simp] lemma a4(a:aa):val (a+1)=val a+1:=(succ_eq_add_one a).symm
instance:AddMonoidWithOne aa where
 natCast n:=of n
 natCast_succ n:=by simp
@[simp] lemma dt(n:ℕ):of n=n:=rfl
@[simp] lemma dc(n:ℕ):val n=n:=rfl
@[simp] lemma cM{a:ℕ}{b:Ordinal}:a≤of b↔a≤b:= .rfl
@[simp] lemma cN{a:ℕ}{b:Ordinal}:a<of b↔a<b:= .rfl
@[simp] lemma cO{a:ℕ}{b:Ordinal}:a=of b↔a=b:= .rfl
@[simp] lemma cB{a:ℕ}{b:aa}:a≤val b↔a≤b:= .rfl
@[simp] lemma cC{a:ℕ}{b:aa}:a<val b↔a<b:= .rfl
@[simp] lemma cD{a:ℕ}{b:aa}:a=val b↔a=b:= .rfl
@[simp] lemma cP{a:Ordinal}{b:ℕ}:of a≤b↔a≤b:= .rfl
@[simp] lemma cQ{a:Ordinal}{b:ℕ}:of a<b↔a<b:= .rfl
@[simp] lemma cR{a:Ordinal}{b:ℕ}:of a=b↔a=b:= .rfl
@[simp] lemma cE{a:aa}{b:ℕ}:val a≤b↔a≤b:= .rfl
@[simp] lemma cF{a:aa}{b:ℕ}:val a<b↔a<b:= .rfl
@[simp] lemma cG{a:aa}{b:ℕ}:val a=b↔a=b:= .rfl
lemma natCast_lt_omega0(n:ℕ):n<of .omega0:=
 Ordinal.natCast_lt_omega0 n
instance:CharZero aa where
 cast_injective m n h:=by
  apply_fun val at h
  simpa using h
lemma bO(a b:Ordinal):a+b≤val (of a+of b):=by
 induction b using Ordinal.limitRecOn with
 | zero=>simp
 | add_one c IH=>simpa[←add_assoc]using add_le_add_left IH 1
 | limit c hc IH=>
  rw[(Ordinal.isNormal_add_right a).apply_of_isSuccLimit hc,Ordinal.iSup_le_iff]
  rintro⟨i,hi⟩
  exact(IH i hi).trans (add_le_add_right hi.le (of a))
lemma cr(a b:aa):of (a.val+b.val)≤a+b:=
 bO ..
def bU(a b:aa.{u}):aa.{u}:=
 sInf {c | ∀a'<a,∀b'<b,bU a' b+bU a b'<c+bU a' b'}
termination_by (a,b)
instance:Mul aa:=⟨bU⟩
lemma bP(a b:aa):
  a*b=sInf {c | ∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b'}:=by
 change bU ..=_
 rw[bU]
 rfl
lemma bX(a b:aa.{u}):
  {c:aa.{u} | ∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b'}.Nonempty:=by
 obtain⟨c,hc⟩:BddAbove ((fun x↦x.1*b+a*x.2)'' Set.Iio a×ˢ Set.Iio b):=
  bddAbove_of_small _
 exact⟨_,fun x hx y hy↦
  (lt_succ_of_le<| hc<| Set.mem_image_of_mem _<| Set.mk_mem_prod hx hy).trans_le bo⟩
lemma aI(ha:a'<a)(hb:b'<b):a'*b+a*b'<a*b+a'*b':=by
 rw[bP a b]
 exact csInf_mem (bX a b) a' ha b' hb
lemma bK(ha:a'≤a)(hb:b'≤b):a'*b+a*b'≤a*b+a'*b':=by
 obtain rfl | ha:=ha.eq_or_lt;·rfl
 obtain rfl | hb:=hb.eq_or_lt;·rw[add_comm]
 exact(aI ha hb).le
lemma lt_mul_iff:c<a*b↔∃a'<a,∃b'<b,c+a'*b'≤a'*b+a*b':=by
 refine⟨fun h↦ ?_,fun⟨a',ha,b',hb,h⟩↦ ?_⟩
 ·rw[bP]at h
  simpa using notMem_of_lt_csInf h ⟨0,fun _ _=>bot_le⟩
 ·rw[←add_lt_add_iff_right]
  exact h.trans_lt (aI ha hb)
lemma bL:a*b≤c↔∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b':=by
 simpa using lt_mul_iff.not
lemma av(a b:aa):a*b=b*a:=by
 rw[bP,bP]
 congr with x;constructor<;>intro H c hc d hd
 ·rw[add_comm,←av,←av a,←av d]
  exact H _ hd _ hc
 ·rw[add_comm,av,av c,av c]
  exact H _ hd _ hc
termination_by (a,b)
instance:CommMagma aa where
 mul_comm:=av
lemma cf(a:aa):a*0=0:=by
 rw[←le_zero_iff,bL]
 simp
instance:MulZeroClass aa where
 mul_zero:=cf
 zero_mul a:=by rw[av,cf]
lemma bQ(a:aa):a*1=a:=by
 rw[bP]
 refine(congrArg sInf (Set.ext fun x=> ?_)).trans csInf_Ici
 refine⟨fun H↦le_of_forall_lt (a:=a) fun c hc↦ ?_,fun ha c hc↦ ?_⟩
 ·simpa[bQ c]using H c hc
 ·simpa[bQ c]using hc.trans_le ha
termination_by a
instance:MulZeroOneClass aa where
 mul_one:=bQ
 one_mul a:=by rw[av,bQ]
instance:PosMulStrictMono aa where
 mul_lt_mul_of_pos_left a ha b c h:=lt_mul_iff.2 ⟨0,ha,b,h,by simp⟩
instance:MulPosStrictMono aa where
 mul_lt_mul_of_pos_right a ha b c h:=lt_mul_iff.2 ⟨b,h,0,ha,by simp⟩
instance:MulLeftMono aa where
 elim a b c h:=by
  obtain rfl | h₁:=h.eq_or_lt;·simp
  obtain rfl | h₂:=eq_zero_or_pos a;·simp
  exact(mul_lt_mul_of_pos_left h₁ h₂).le
instance:MulRightMono aa where
 elim a b c h:=by convert mul_le_mul_right h a using 1<;>exact mul_comm ..
lemma aq(a b c:aa):a*(b+c)=a*b+a*c:=by
 refine le_antisymm (bL.2 fun a' ha d hd=> ?_)
  (b4.2 ⟨fun d hd=> ?_,fun d hd=> ?_⟩)
 ·rw[aq]
  rcases aK.1 hd with(⟨b',hb,hd⟩ | ⟨c',hc,hd⟩)
  ·have:=add_lt_add_of_lt_of_le (aI ha hb) (bK ha.le hd)
   rw[aq,aq]at this
   grind
  ·have:=add_lt_add_of_le_of_lt (bK ha.le hd) (aI ha hc)
   rw[aq,aq]at this
   grind
 ·rcases lt_mul_iff.1 hd with⟨a',ha,b',hb,hd⟩
  have:=add_lt_add_of_le_of_lt hd (aI ha (add_lt_add_left hb c))
  rw[aq,aq,aq a']at this
  grind
 ·rcases lt_mul_iff.1 hd with⟨a',ha,c',hc,hd⟩
  have:=add_lt_add_of_lt_of_le (aI ha (add_lt_add_right hc b)) hd
  rw[aq,aq,aq a']at this
  grind
termination_by (a,b,c)
instance:Distrib aa where
 left_distrib:=aq
 right_distrib a b c:=by rw[mul_comm,aq,mul_comm,mul_comm c]
lemma ba(ha:a'<a)(hb:b'<b)(hc:c'<c):
  a'*b*c+a*b'*c+a*b*c'+a'*b'*c'<
   a*b*c+a'*b'*c+a'*b*c'+a*b'*c':=by
 simpa only[add_mul,←add_assoc]using aI (aI ha hb) hc
lemma b5{a' b' c':aa}(ha:a'<a)(hb:b'<b)(hc:c'<c):
  a'*(b*c)+a*(b'*c)+a*(b*c')+a'*(b'*c')<
   a*(b*c)+a'*(b'*c)+a'*(b*c')+a*(b'*c'):=by
 simp only[mul_comm _ (_*_)]
 convert ba hb hc ha using 1<;>abel_nf
lemma b9:d<a*b*c↔∃a'<a,∃b'<b,∃c'<c,
  d+a'*b'*c+a'*b*c'+a*b'*c'≤
   a'*b*c+a*b'*c+a*b*c'+a'*b'*c':=by
 refine⟨fun h↦ ?_,fun⟨a',ha,b',hb,c',hc,h⟩↦ ?_⟩
 ·rcases lt_mul_iff.1 h with⟨e,he,c',hc,dU⟩
  rcases lt_mul_iff.1 he with⟨a',ha,b',hb,dV⟩
  refine⟨a',ha,b',hb,c',hc, ?_⟩
  have:=add_le_add dU (bK dV hc.le)
  simp only[add_mul,add_assoc]at this
  rw[add_left_comm,add_left_comm d,add_left_comm,add_le_add_iff_left,
   add_left_comm (a*b'*c),add_left_comm (a'*b*c),add_left_comm (a*b*c'),
   add_le_add_iff_left,add_left_comm (a*b*c'),add_left_comm (a*b*c')]at this
  simpa only[add_assoc]
 ·have:=h.trans_lt (ba ha hb hc)
  repeat rw[add_lt_add_iff_right]at this
  assumption
lemma bG:a*b*c≤d↔∀a'<a,∀b'<b,∀c'<c,
  a'*b*c+a*b'*c+a*b*c'+a'*b'*c'<
   d+a'*b'*c+a'*b*c'+a*b'*c':=by
 simpa using b9.not
lemma b6:a*(b*c)≤d↔∀a'<a,∀b'<b,∀c'<c,
  a'*(b*c)+a*(b'*c)+a*(b*c')+a'*(b'*c')<
   d+a'*(b'*c)+a'*(b*c')+a*(b'*c'):=by
 simp only[mul_comm _ (_*_),bG]
 constructor<;>intro h a' ha b' hb c' hc
 ·convert h b' hb c' hc a' ha using 1<;>abel_nf
 ·convert h c' hc a' ha b' hb using 1<;>abel_nf
lemma bq(a b c:aa):a*b*c=a*(b*c):=by
 apply le_antisymm
 ·rw[bG]
  intro a' ha b' hb c' hc
  repeat rw[bq]
  exact b5 ha hb hc
 ·rw[b6]
  intro a' ha b' hb c' hc
  repeat rw[←bq]
  exact ba ha hb hc
termination_by (a,b,c)
instance:CommSemiring aa where
 mul_assoc:=bq
instance:IsStrictOrderedRing aa where
lemma cj(a b:Ordinal):a*b≤val (of a*of b):=by
 induction b using Ordinal.limitRecOn with
 | zero=>simp
 | add_one c IH=>simpa[mul_add_one]using(add_left_mono IH).trans (bO ..)
 | limit c hc IH=>
  obtain rfl | ha:=eq_zero_or_pos a
  ·simp
  ·rw[(Ordinal.isNormal_mul_right ha).apply_of_isSuccLimit hc,Ordinal.iSup_le_iff]
   rintro⟨i,hi⟩
   exact(IH i hi).trans (mul_le_mul_right hi.le (of a))
lemma ct(a b:aa):of (a.val*b.val)≤a*b:=
 cj ..
end aa
end
end
section
namespace Dyadic
instance:Coe Dyadic Rat where
 coe:=toRat
instance:Inhabited Dyadic:=⟨0⟩
@[simp] lemma dG:(0:Dyadic).toRat=0:=rfl
@[simp] lemma dO:(1:Dyadic).toRat=1:=rfl
instance:Nontrivial Dyadic where
 exists_pair_ne:=⟨0,1,by decide⟩
instance:SMul Nat Dyadic where
 smul x y:=x*y
instance:SMul Int Dyadic where
 smul x y:=x*y
instance:LinearOrder Dyadic where
 le_refl:=Dyadic.le_refl
 le_trans:=@Dyadic.le_trans
 le_antisymm:=@Dyadic.le_antisymm
 le_total:=Dyadic.le_total
 lt_iff_le_not_ge:=Std.LawfulOrderLT.lt_iff
 toDecidableLE:=Dyadic.instDecidableLE
 toDecidableLT:=Dyadic.instDecidableLT
 toDecidableEq:=instDecidableEqDyadic
end Dyadic
end
section
open Ordinal
class ab (α:Type*) where
 af:α→α
namespace aa
variable{x y z:aa}
instance:ab aa where
 af x:=of (ω^x.val)
lemma bw(x:aa):(ab.af x)=of (ω^x.val):=rfl
@[simp] lemma cW(x:Ordinal):of (ω^x)=(ab.af (of x)):=rfl
@[simp] lemma aN(x:aa):((ab.af x)).val=ω^x.val:=rfl
@[simp] lemma dD:(ab.af (0:aa))=1:=by simp[bw]
@[simp] lemma cu(x:aa):0<(ab.af x):=opow_pos _ omega0_pos
lemma bH:Order.IsNormal (ab.af:aa→aa):=
 Ordinal.isNormal_opow one_lt_omega0
@[simp] lemma aX:(ab.af x)<(ab.af y)↔x<y:=bH.strictMono.lt_iff_lt
@[simp] lemma ck:(ab.af x)≤(ab.af y)↔x≤y:=bH.strictMono.le_iff_le
lemma ag{x y:aa}(hy:y<(ab.af x))(n:ℕ):
  (∀z<(ab.af x),z+y<(ab.af x))∧(ab.af x)*n+y=of (ω^x.val*n+y.val):=by
 obtain rfl | hx:=eq_or_ne x 0
 ·simp_all
 have H:∀z<(ab.af x),z+y<(ab.af x):=by
  intro z hz
  have hm:=max_lt hy hz
  rw[bw,←bl,lt_omega0_opow (b:=x.val) hx]at hm
  obtain⟨a,ha,n,hn⟩:=hm
  have dW (n):=(ag (cu (of a)) n).2
  simp_rw[cp,add_zero,←cA,bk]at dW
  rw[←dW]at hn
  calc
   z+y≤ max y z+max y z:=add_le_add (le_max_right ..) (le_max_left ..)
   _<(ab.af (of a))*n+(ab.af (of a))*n:=add_lt_add hn hn
   _<_:=by
    rw[←mul_add,←Nat.cast_add,←val.lt_iff_lt,dW,aN]
    exact opow_mul_lt_opow (natCast_lt_omega0 _) ha
 refine⟨H,le_antisymm ?_ ?_⟩
 ·refine b4.2 ⟨?_, ?_⟩<;>intro z hz
  ·match n with
   | 0=>simp at hz
   | 1=>
    simp_rw[Nat.cast_one,mul_one]at*
    apply(H z hz).trans_le
    rw[bw,of.le_iff_le]
    exact le_self_add ..
   | n+1+1=>
    rw[Nat.cast_add_one,mul_add_one]at hz
    obtain⟨a,ha,hz⟩:∃a<(ab.af x),z≤(ab.af x)*↑(n+1)+a:=by
     obtain(⟨a,ha,hz⟩ | h):=aK.1 hz
     ·have dP:=(ag (cu x) (n+1)).2
      simp_rw[cp,add_zero]at dP
      rw[dP,←bl,Nat.cast_add_one,lt_mul_add_one_iff]at ha
      obtain⟨b,(hb:of b<(ab.af x)),d9⟩:=ha
      rw[cz,←bk b,←(ag hb n).2]at d9
      refine⟨_,hb,hz.trans<| (add_le_add_left d9 _).trans ?_⟩
      rw[add_comm,←add_assoc,←mul_one_add,add_comm 1,←Nat.cast_add_one]
     ·exact h
    have dX:=H a ha
    apply(add_le_add_left hz _).trans_lt
    rw[add_assoc,(ag dX _).2,of.lt_iff_lt]
    apply(le_self_add ..).trans_lt'
    rw[Nat.cast_add_one (n+1),mul_add]
    simpa
  ·rw[(ag (hz.trans hy) n).2]
   simpa
 ·exact(cr ..).trans (add_le_add_left (ct ..) _)
termination_by (x,n,y)
lemma a5(hx:x<(ab.af z))(hy:y<(ab.af z)):x+y<(ab.af z):=
 (ag hy 0).1 x hx
lemma ao{x y:Ordinal}(hy:y<ω^x)(n:ℕ):
  of (ω^x*n+y)=(ab.af (of x))*n+of y:=
 (ag hy n).2.symm
@[simp]
lemma an(x:Ordinal)(n:ℕ):of (ω^x*n)=(ab.af (of x))*n:=by
 simpa using ao (opow_pos _ omega0_pos) n
lemma aQ(x:aa)(n:ℕ):(ab.af x)*n=of (ω^x.val*n):=by
 simp
lemma au(h:x<y)(n:ℕ):(ab.af x)*n<(ab.af y):=by
 rw[aQ]
 exact opow_mul_lt_opow (natCast_lt_omega0 n) h
lemma a6(hx:x≠0):y<(ab.af x)↔∃z<x,∃n:ℕ,y<(ab.af z)*n:=by
 rw[bw,←bl,lt_omega0_opow]
 ·simp_rw[aQ]
  rfl
 ·assumption
lemma cv(hx:x≠0):(ab.af x)≤y↔∀z<x,∀n:ℕ,(ab.af z)*n≤y:=by
 rw[←not_lt,a6 hx]
 simp
lemma bC:y<(ab.af (x+1))↔∃n:ℕ,y<(ab.af x)*n:=by
 rw[bw,←bl,a4,←Order.succ_eq_add_one,lt_omega0_opow_succ]
 simp_rw[aQ]
 rfl
lemma aC{x y:Ordinal}(hy:y<ω^(x+1))(n:ℕ):
  of (ω^x*n+y)=(ab.af (of x))*n+of y:=by
 simp_rw[opow_add_one,Ordinal.lt_mul_iff,Ordinal.lt_omega0]at hy
 obtain⟨_,⟨m,rfl⟩,⟨r,hr,rfl⟩⟩:=hy
 rw[ao hr]
 simp_rw[←add_assoc,←mul_add,←Nat.cast_add,ao hr]
lemma ay{x y:Ordinal}(hy:y<ω^(x+1)):
  of (ω^x+y)=(ab.af (of x))+of y:=by
 simpa using aC hy 1
lemma aS(x y:aa):(ab.af (x+y))=(ab.af x)*(ab.af y):=by
 obtain rfl | hx:=eq_or_ne x 0;·simp
 obtain rfl | hy:=eq_or_ne y 0;·simp
 have h:x+y≠0:=by simp_all
 apply le_antisymm
 ·simp_rw[cv h,aK]
  rintro z (⟨a,ha,hz⟩ | ⟨a,ha,hz⟩) n<;>apply(mul_le_mul_left (ck.2 hz) _).trans
  ·rw[aS,mul_comm,←mul_assoc,mul_comm _ ((ab.af a))]
   exact mul_le_mul_left (au ha n).le _
  ·rw[aS,mul_assoc]
   exact mul_le_mul_right (au ha n).le _
 ·simp_rw[bL,a6 hx,a6 hy]
  rintro z ⟨a,ha,n,hz⟩ w ⟨b,hb,m,hw⟩
  apply(a5 _ _).trans_le (bo ..)
  ·apply(mul_le_mul_left hz.le _).trans_lt
   rw[←mul_comm,←mul_assoc,mul_comm ((ab.af y)),←aS]
   exact au (add_lt_add_left ha y) n
  ·apply(mul_le_mul_right hw.le _).trans_lt
   rw[←mul_assoc,←aS]
   exact au (add_lt_add_right hb x) m
termination_by (x,y)
end aa
end
section
section
instance{α β:Type*}{r:α→α→Prop}{s}[IsWellOrder β s]:Subsingleton (r≃r s) where
 allEq f g:=by
  ext x
  change f.toInitialSeg x=g.toInitialSeg x
  congr 1
  subsingleton
open Order Set
end
end
section
section
open Ordinal
instance Sigma.Lex.c4{ι:Type*}{A:ι→Type*}
  [LT ι][WellFoundedLT ι]
  [∀i,LT (A i)][∀i,WellFoundedLT (A i)]:
  WellFoundedLT (Σₗ i,A i):=by
 refine⟨((WellFounded.psigma_lex (α:=ι) (β:=A)
  (wellFounded_lt:WellFounded ((· <·):ι→ι→Prop))
  (fun i↦(wellFounded_lt:WellFounded ((· <·):A i→A i→Prop)))).onFun
  (f:=fun x:Σₗ i,A i↦(⟨(ofLex x).1,(ofLex x).2⟩:PSigma A))).mono ?_⟩
 rintro⟨i,x⟩ ⟨j,y⟩ h
 cases h with
 | left a b hij=>exact PSigma.Lex.left _ _ hij
 | right a b hab=>exact PSigma.Lex.right _ hab
def bY{n:ℕ}(A:Fin (n+1)→Type u)
  [∀i,LinearOrder (A i)]:
  (Σₗ i,A i)≃o (A 0⊕ₗ (Σₗ i:Fin n,A i.succ)) where
 toFun x:=Fin.cases (fun a↦toLex (Sum.inl a))
  (fun i a↦toLex (Sum.inr (toLex ⟨i,a⟩))) (ofLex x).1 (ofLex x).2
 invFun y:=Sum.elim (fun a↦toLex ⟨0,a⟩)
  (fun x↦toLex ⟨(ofLex x).1.succ,(ofLex x).2⟩) (ofLex y)
 left_inv x:=by
  obtain⟨i,a⟩:=x
  induction i using Fin.cases<;>rfl
 right_inv y:=by
  induction y using Lex.rec
  rename_i y
  obtain a | ⟨i,a⟩:=y<;>rfl
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sum.Lex ((· ≤·):A 0→A 0→Prop)
   (Sigma.Lex ((· <·):Fin n→Fin n→Prop) (fun i a b↦a≤b))
   (Fin.cases (motive:=fun i↦A i→A 0⊕(Σ i:Fin n,A i.succ))
     Sum.inl (fun i a↦Sum.inr ⟨i,a⟩) i a)
   (Fin.cases (motive:=fun i↦A i→A 0⊕(Σ i:Fin n,A i.succ))
     Sum.inl (fun i a↦Sum.inr ⟨i,a⟩) j b)↔
   Sigma.Lex ((· <·):Fin (n+1)→Fin (n+1)→Prop)
    (fun i a b↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  induction i using Fin.cases<;>induction j using Fin.cases
  ·simp[Sigma.lex_iff]
  ·simp[Sigma.lex_iff]
  ·simp[Sigma.lex_iff]
  ·rename_i i j
   by_cases h:i=j
   ·subst j
    simp[Sigma.lex_iff]
   ·simp[Sigma.lex_iff,h]
namespace aa
lemma cw{ι:Type*}(s:Finset ι)(f:ι→aa.{u})
  {c:aa.{u}}(h:∀i∈s,f i<(ab.af c)):∑i∈s,f i<(ab.af c):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>
  rw[Finset.sum_insert hi]
  exact a5 (h i (Finset.mem_insert_self i s))
   (ih (fun j hj↦h j (Finset.mem_insert_of_mem hj)))
lemma aO{n:ℕ}(f:Fin n→aa.{u})
  (hf:Antitone f):
  of (typeLT (Σₗ i:Fin n,((ab.af (f i))).val.ToType))=∑i,(ab.af (f i)):=by
 induction n with
 | zero=>
  have:IsEmpty (Σₗ i:Fin 0,((ab.af (f i))).val.ToType):=⟨fun x↦Fin.elim0 x.1⟩
  rw[Ordinal.type_eq_zero_of_empty,c6,Fin.sum_univ_zero]
 | succ n ih=>
  have hi:=ih (fun i↦f i.succ) (hf.comp_monotone Fin.strictMono_succ.monotone)
  have ht:=(bY (fun i↦((ab.af (f i))).val.ToType)).toRelIsoLT.ordinalType_congr
  rw[ht,br,type_toType,Fin.sum_univ_succ]
  have hb:(∑i:Fin n,(ab.af (f i.succ)))<(ab.af (f 0+1)):=by
   apply cw
   intro i hi
   exact aX.mpr ((hf (Fin.zero_le i.succ)).trans_lt (lt_add_one _))
  have dY:(∑i:Fin n,(ab.af (f i.succ))).val<Ordinal.omega0^((f 0).val+1):=by
   simpa only[aN,a4]using val.strictMono hb
  have h:=ay dY
  rw[←hi]at h
  rw[←hi,aN (f 0)]
  simpa only[bk,bI]using h
lemma bb (a : aa.{u}) :
  ∃n:ℕ,∃f:Fin n→aa.{u},Antitone f∧a=∑i,(ab.af (f i)):=by
 induction a using aa.lt_wf.induction with
 | h a ih=>
  by_cases ha:a=0
  ·subst a
   exact⟨0,Fin.elim0,fun i↦Fin.elim0 i,by simp⟩
  have dd:a.val≠0:=by simpa using ha
  let c:aa.{u}:=of (Ordinal.log Ordinal.omega0 a.val)
  let r:aa.{u}:=of (a.val-((ab.af c)).val)
  have hr:r<a:=Ordinal.sub_omega0_opow_log_lt dd
  have du:((ab.af c)).val≤a.val:=Ordinal.opow_log_le_self _ dd
  have de:a<(ab.af (c+1)):=by
   apply val.lt_iff_lt.mp
   simpa only[aN,a4,c,bk,Order.succ_eq_add_one]using
    Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a.val
  have dv:a=(ab.af c)+r:=by
   have ht:r.val<Ordinal.omega0^(c.val+1):=by
    simpa only[aN,a4]using val.strictMono (hr.trans de)
   have hh:=ay ht
   change of (((ab.af c)).val+(a.val-((ab.af c)).val))=(ab.af c)+r at hh
   rw[Ordinal.add_sub_cancel_of_le du,bI]at hh
   exact hh
  obtain⟨n,f,hf,cH⟩:=ih r hr
  have ed (i:Fin n):f i≤c:=by
   have dH:(ab.af (f i))≤r:=by
    rw[cH]
    exact Finset.single_le_sum (f:=fun j:Fin n↦(ab.af (f j)))
          (fun j _↦(bot_le:(0:aa.{u})≤(ab.af (f j)))) (Finset.mem_univ i)
   exact Order.lt_add_one_iff.mp (aX.mp (dH.trans_lt (hr.trans de)))
  refine⟨n+1,Fin.cons c f, ?_, ?_⟩
  ·intro i j hij
   induction i using Fin.cases<;>induction j using Fin.cases
   ·exact le_rfl
   ·exact ed _
   ·exact False.elim ((not_le_of_gt (Fin.succ_pos _)) hij)
   ·exact hf (Fin.succ_le_succ_iff.mp hij)
  ·rw[Fin.sum_univ_succ,Fin.cons_zero]
   simpa only[Fin.cons_succ]using dv.trans (congrArg ((ab.af c)+·) cH)
end aa
end
end
section
section
namespace Ordinal
def cI{I:Type u}[LinearOrder I]{A B:I→Type u}
  [∀i,LinearOrder (A i)][∀i,LinearOrder (B i)](e:∀i,A i≃o B i):
  (Σₗ i,A i)≃o (Σₗ i,B i) where
 toEquiv:=ofLex.trans ((Equiv.sigmaCongrRight (fun i↦(e i).toEquiv)).trans toLex)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:B i)↦a≤b) ⟨i,e i a⟩ ⟨j,e j b⟩↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Sigma.lex_iff]
  ·simp[Sigma.lex_iff,h]
def ca{I:Type u}[LinearOrder I](A:I→Type u)
  [∀i,LinearOrder (A i)](j:I):
  ((Σₗ i:Set.Iio j,A i.1)⊕ₗ (Σₗ i:Set.Ici j,A i.1))≃o (Σₗ i,A i):=by
 let f:((Σₗ i:Set.Iio j,A i.1)⊕ₗ (Σₗ i:Set.Ici j,A i.1))→(Σₗ i,A i):=
  fun z↦Sum.elim (fun z↦toLex ⟨(ofLex z).1.1,(ofLex z).2⟩)
   (fun z↦toLex ⟨(ofLex z).1.1,(ofLex z).2⟩) (ofLex z)
 have hf:StrictMono f:=by
  intro z w h
  change Sum.Lex ((· <·):(Σₗ i:Set.Iio j,A i.1)→_→Prop)
   ((· <·):(Σₗ i:Set.Ici j,A i.1)→_→Prop) (ofLex z) (ofLex w)at h
  cases h with
  | inl h=>
   rename_i z w
   obtain⟨⟨i,hi⟩,a⟩:=z
   obtain⟨⟨k,hk⟩,b⟩:=w
   change Sigma.Lex ((· <·):Set.Iio j→Set.Iio j→Prop)
    (fun i (a b:A i.1)↦a<b) ⟨⟨i,hi⟩,a⟩ ⟨⟨k,hk⟩,b⟩at h
   change Sigma.Lex ((· <·):I→I→Prop)
    (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩
   cases h with
   | left a b h=>exact Sigma.Lex.left _ _ h
   | right a b h=>exact Sigma.Lex.right _ _ h
  | inr h=>
   rename_i z w
   obtain⟨⟨i,hi⟩,a⟩:=z
   obtain⟨⟨k,hk⟩,b⟩:=w
   change Sigma.Lex ((· <·):Set.Ici j→Set.Ici j→Prop)
    (fun i (a b:A i.1)↦a<b) ⟨⟨i,hi⟩,a⟩ ⟨⟨k,hk⟩,b⟩at h
   change Sigma.Lex ((· <·):I→I→Prop)
    (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩
   cases h with
   | left a b h=>exact Sigma.Lex.left _ _ h
   | right a b h=>exact Sigma.Lex.right _ _ h
  | sep z w=>exact Sigma.Lex.left _ _ ((ofLex z).1.2.trans_le (ofLex w).1.2)
 apply OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hf)
 rintro⟨i,t⟩
 by_cases h:i<j
 ·exact⟨toLex (Sum.inl (toLex ⟨⟨i,h⟩,t⟩)),rfl⟩
 ·exact⟨toLex (Sum.inr (toLex ⟨⟨i,le_of_not_gt h⟩,t⟩)),rfl⟩
lemma a1{I:Type u}[LinearOrder I][WellFoundedLT I]
  (A:I→Type u)[∀i,LinearOrder (A i)][∀i,WellFoundedLT (A i)](j:I):
  typeLT (Σₗ i,A i)=
   typeLT (Σₗ i:Set.Iio j,A i.1)+typeLT (Σₗ i:Set.Ici j,A i.1):=by
 rw[←(ca A j).toRelIsoLT.ordinalType_congr,br]
lemma aM{I:Type u}[LinearOrder I][WellFoundedLT I]
  (A:I→Type u)[∀i,LinearOrder (A i)][∀i,WellFoundedLT (A i)]
  (m:Ordinal.{u})
  (hm:∀i,∃j,i<j∧typeLT (Σₗ k:Set.Iio j,A k.1)≤ m):
  typeLT (Σₗ i,A i)≤ m:=by
 by_contra h
 obtain⟨z,hz⟩:=Ordinal.typein_surj ((· <·):(Σₗ i,A i)→_→Prop)
  (lt_of_not_ge h)
 obtain⟨k,b⟩:=z
 let z:(Σₗ i,A i):=toLex ⟨k,b⟩
 change Ordinal.typein ((· <·):(Σₗ i,A i)→_→Prop) z=m at hz
 obtain⟨j,hj,ee⟩:=hm k
 let z':(Σₗ k:Set.Iio j,A k.1):=toLex ⟨⟨k,hj⟩,b⟩
 have hi (w:Set.Iio z):(ofLex w.1).1<j:=by
  have hw:=w.2
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) (ofLex w.1) ⟨k,b⟩at hw
  rcases Sigma.lex_iff.mp hw with hw | ⟨hw,_⟩
  ·exact hw.trans hj
  ·exact hw.le.trans_lt hj
 let f:Set.Iio z→Set.Iio z':=fun w↦
  ⟨toLex ⟨⟨(ofLex w.1).1,hi w⟩,(ofLex w.1).2⟩,by
    obtain⟨⟨i,a⟩,hw⟩:=w
    change Sigma.Lex ((· <·):I→I→Prop)
     (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩at hw
    change Sigma.Lex ((· <·):Set.Iio j→Set.Iio j→Prop)
     (fun i (a b:A i.1)↦a<b) ⟨⟨i,_⟩,a⟩ ⟨⟨k,hj⟩,b⟩
    cases hw with
    | left a b h=>exact Sigma.Lex.left _ _ h
    | right a b h=>exact Sigma.Lex.right _ _ h⟩
 have hf:StrictMono f:=by
  rintro⟨⟨i,a⟩,hi⟩ ⟨⟨k,b⟩,hk⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩at h
  cases h with
  | left a b h=>exact Sigma.Lex.left _ _ h
  | right a b h=>exact Sigma.Lex.right _ _ h
 have ht:=(RelEmbedding.ofMonotone f hf).ordinal_type_le
 rw[Ordinal.type_Iio_lt,Ordinal.type_Iio_lt,hz]at ht
 exact(ht.trans_lt (Ordinal.typein_lt_type _ z')).not_ge ee
lemma bt{I:Type u}[LinearOrder I][WellFoundedLT I]
  (A:I→Type u)[∀i,LinearOrder (A i)][∀i,WellFoundedLT (A i)](S:Set I):
  typeLT (Σₗ i:S,A i.1)≤typeLT (Σₗ i,A i):=by
 let f:(Σₗ i:S,A i.1)→(Σₗ i,A i):=fun z↦toLex ⟨(ofLex z).1.1,(ofLex z).2⟩
 have hf:StrictMono f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun i (a b:A i.1)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Sigma.Lex.left _ _ h
  | right a b h=>exact Sigma.Lex.right _ _ h
 exact(RelEmbedding.ofMonotone f hf).ordinal_type_le
def cb{I J:Type u}[LinearOrder I][LinearOrder J]
  {A:I→Type u}{B:J→Type u}
  [∀i,LinearOrder (A i)][∀j,LinearOrder (B j)]
  (e:I≃o J)(f:∀i,A i≃o B (e i)):(Σₗ i,A i)≃o (Σₗ j,B j) where
 toEquiv:=ofLex.trans ((Equiv.sigmaCongr e.toEquiv (fun i↦(f i).toEquiv)).trans toLex)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):J→J→Prop)
   (fun j (a b:B j)↦a≤b) ⟨e i,f i a⟩ ⟨e j,f j b⟩↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Sigma.lex_iff]
  ·simp[Sigma.lex_iff,h]
lemma bg{I J:Type u}
  [LinearOrder I][WellFoundedLT I][LinearOrder J][WellFoundedLT J]
  (A:I→Type u)(B:J→Type u)
  [∀i,LinearOrder (A i)][∀i,WellFoundedLT (A i)]
  [∀j,LinearOrder (B j)][∀j,WellFoundedLT (B j)]
  (e:I≃o J)(h:∀i,typeLT (A i)=typeLT (B (e i))):
  typeLT (Σₗ i,A i)=typeLT (Σₗ j,B j):=by
 let f (i:I):=OrderIso.ofRelIsoLT (Classical.choice (Ordinal.type_eq.mp (h i)))
 exact(cb e f).toRelIsoLT.ordinalType_congr
end Ordinal
end
end
section
section
namespace aa
variable{x y a d:aa.{u}}
lemma bs (hx:x<(ab.af a))(hy:y<(ab.af (d+1))):
  x*y<(ab.af (a+d)):=by
 obtain rfl | ha:=eq_or_ne a 0
 ·have ef:x=0:=by simpa using hx
  simp[ef]
 obtain⟨c,eg,n,dP⟩:=(a6 ha).mp hx
 obtain⟨m,eh⟩:=bC.mp hy
 calc
  x*y≤((ab.af c)*n)*((ab.af d)*m):=mul_le_mul' dP.le eh.le
  _=(ab.af (c+d))*(n*m:ℕ):=by rw[aS,Nat.cast_mul];ac_rfl
  _<(ab.af (a+d)):=au (add_lt_add_of_lt_of_le eg le_rfl) (n*m)
end aa
end
end
section
section
namespace aa
open Set Ordinal
lemma aT{α:Type u}[LinearOrder α][WellFoundedLT α]
  {s t:Set α}(d8:s⊆t){x:α}(hx:x∈t)(hl:∀y∈s,y<x):
  typeLT s<typeLT t:=by
 let f:s→Iio (⟨x,hx⟩:t):=fun y↦⟨⟨y,d8 y.2⟩,hl y y.2⟩
 have hf:StrictMono f:=fun _ _ h↦h
 exact((RelEmbedding.ofMonotone f hf).ordinal_type_le.trans_eq
  (type_Iio_lt (⟨x,hx⟩:t))).trans_lt (typein_lt_type _ _)
lemma aF{α:Type u}[LinearOrder α][WellFoundedLT α]
  (s:Set α):of (typeLT α)≤of (typeLT s)+of (typeLT (sᶜ:Set α)):=by
 classical
 let F (x:α):aa.{u}:=
  of (typeLT {z:α | z∈s∧z<x})+of (typeLT {z:α | z∈sᶜ∧z<x})
 have df (t:Set α) {x y:α} (cm:x≤y):
   of (typeLT {z:α | z∈t∧z<x})≤
    of (typeLT {z:α | z∈t∧z<y}):=
  of.monotone (type_mono fun _ hz↦⟨hz.1,hz.2.trans_le cm⟩)
 have b0 (t:Set α) {x y:α} (cm:x<y) (hx:x∈t):
   of (typeLT {z:α | z∈t∧z<x})<
    of (typeLT {z:α | z∈t∧z<y}):=
  of.strictMono (aT
   (fun _ hz↦⟨hz.1,hz.2.trans cm⟩) ⟨hx,cm⟩ (fun _ hz↦hz.2))
 have hF:StrictMono F:=by
  intro x y cm
  by_cases hx:x∈s
  ·exact add_lt_add_of_lt_of_le (b0 s cm hx) (df sᶜ cm.le)
  ·exact add_lt_add_of_le_of_lt (df s cm.le) (b0 sᶜ cm hx)
 have dw (x:α):F x<of (typeLT s)+of (typeLT (sᶜ:Set α)):=by
  have ec (t:Set α):of (typeLT {z:α | z∈t∧z<x})≤of (typeLT t):=
   of.monotone (type_mono fun _ hz↦hz.1)
  have dQ (t:Set α) (hx:x∈t):
    of (typeLT {z:α | z∈t∧z<x})<of (typeLT t):=
   of.strictMono (aT (fun _ hz↦hz.1) hx (fun _ hz↦hz.2))
  by_cases hx:x∈s
  ·exact add_lt_add_of_lt_of_le (dQ s hx) (ec sᶜ)
  ·exact add_lt_add_of_le_of_lt (ec s) (dQ sᶜ hx)
 let f:α→(of (typeLT s)+of (typeLT (sᶜ:Set α))).val.ToType:=
  fun x↦Ordinal.ToType.mk ⟨(F x).val,val.strictMono (dw x)⟩
 have hf:StrictMono f:=by
  intro x y cm
  exact Ordinal.ToType.mk.strictMono (val.strictMono (hF cm))
 simpa only[type_toType,bI]using
  of.monotone (RelEmbedding.ofMonotone f hf).ordinal_type_le
end aa
end
end
section
section
namespace aa
open Set Ordinal
lemma aG(a:aa.{u}):
  a=0∨(∃c,a=(ab.af c))∨
   ∃bc bV:aa.{u},bc<a∧bV<a∧a=bc+bV∧
    a.val=bc.val+bV.val:=by
 by_cases ha:a=0
 ·exact Or.inl ha
 by_cases hp:∃c,a=(ab.af c)
 ·exact Or.inr (Or.inl hp)
 have dd:a.val≠0:=by simpa using ha
 let c:=Ordinal.log Ordinal.omega0 a.val
 have du:Ordinal.omega0^c≤a.val:=Ordinal.opow_log_le_self _ dd
 have de:a.val<Ordinal.omega0^(c+1):=by
  simpa only[Order.succ_eq_add_one]using
   Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a.val
 have hr:a.val-Ordinal.omega0^c<a.val:=
  Ordinal.sub_omega0_opow_log_lt dd
 have cH:=Ordinal.add_sub_cancel_of_le du
 refine Or.inr (Or.inr ⟨(ab.af (of c)),of (a.val-Ordinal.omega0^c), ?_,hr, ?_, ?_⟩)
 ·apply lt_of_le_of_ne (of.monotone du)
  intro he
  exact hp ⟨of c,he.symm⟩
 ·have h:=ay (hr.trans de)
  rw[cH,bI]at h
  exact h
 ·simpa only[aN,bk]using cH.symm
def ax(a b:aa.{u}):Prop:=
 ∀(γ:Type u) [LinearOrder γ] [WellFoundedLT γ]
  (p q:γ→aa.{u}),
  (∀x,p x<a)→(∀x,q x<b)→
  (∀x y,p x≤p y→q x≤q y→x≤y)→
  of (typeLT γ)≤a*b
lemma ax.b1{a b:aa.{u}}(h:ax a b):ax b a:=by
 intro γ _ _ p q hp hq hm
 simpa only[mul_comm]using h γ q p hq hp (fun x y hq hp↦hm x y hp hq)
lemma aW(b:aa.{u}):ax 0 b:=by
 intro γ _ _ p q hp hq hm
 let:IsEmpty γ:=⟨fun x↦(not_lt_of_ge (bot_le:(0:aa.{u})≤p x)) (hp x)⟩
 simp[Ordinal.type_eq_zero_of_empty]
lemma aZ{a bc bV b:aa.{u}}
  (hn:a=bc+bV)(ho:a.val=bc.val+bV.val)
  (dZ:ax bc b)(h₁:ax bV b):ax a b:=by
 intro γ _ _ p q hp hq hm
 let s:Set γ:={x | p x<bc}
 have hs:of (typeLT s)≤bc*b:=
  dZ s (fun x:s↦p x) (fun x:s↦q x) (fun x↦x.2) (fun x↦hq x)
   (fun x y hx hy↦hm x y hx hy)
 have cX (x:(sᶜ:Set γ)):bc.val≤(p x).val:=
  val.monotone (le_of_not_gt x.2)
 have d0 (x:(sᶜ:Set γ)):of ((p x).val-bc.val)<bV:=by
  rw[←bI bV]
  apply of.strictMono
  apply(Ordinal.sub_lt_of_le (cX x)).mpr
  rw[←ho]
  exact val.strictMono (hp x)
 have d1 (x y:(sᶜ:Set γ))
   (h:of ((p x).val-bc.val)≤of ((p y).val-bc.val)):p x≤p y:=by
  apply val.le_iff_le.mp
  calc
   (p x).val=bc.val+((p x).val-bc.val):=
     (Ordinal.add_sub_cancel_of_le (cX x)).symm
   _≤bc.val+((p y).val-bc.val):=add_le_add le_rfl (val.monotone h)
   _=(p y).val:=Ordinal.add_sub_cancel_of_le (cX y)
 have ht:of (typeLT (sᶜ:Set γ))≤bV*b:=
  h₁ (sᶜ:Set γ) (fun x:(sᶜ:Set γ)↦of ((p x).val-bc.val)) (fun x↦q x)
   d0 (fun x↦hq x) (fun x y hx hy↦hm x y (d1 x y hx) hy)
 calc
  of (typeLT γ)≤of (typeLT s)+of (typeLT (sᶜ:Set γ)):=
   aF s
  _≤bc*b+bV*b:=add_le_add hs ht
  _=a*b:=by rw[←add_mul,←hn]
lemma b7{a b:aa.{u}}
  (IH:∀a' b',a'≤(ab.af a)→b'≤(ab.af b)→(a'<(ab.af a)∨b'<(ab.af b))→
    ax a' b'):ax ((ab.af a)) ((ab.af b)):=by
 intro γ _ _ p q hp hq hm
 have c7 (z:γ):of (typeLT (Iio z))<(ab.af a)*(ab.af b):=by
  let s:Set (Iio z):={x | p x<p z}
  have hs:of (typeLT s)≤p z*(ab.af b):=
   IH (p z) ((ab.af b)) (hp z).le le_rfl (Or.inl (hp z)) s
    (fun x:s↦p x.1) (fun x:s↦q x.1) (fun x↦x.2) (fun x↦hq x.1)
    (fun x y hx hy↦hm x.1 y.1 hx hy)
  have ej (x:(sᶜ:Set (Iio z))):q x.1<q z:=by
   by_contra hn
   exact(not_le_of_gt x.1.2) (hm z x.1 (le_of_not_gt x.2) (le_of_not_gt hn))
  have ht:of (typeLT (sᶜ:Set (Iio z)))≤(ab.af a)*q z:=
   IH ((ab.af a)) (q z) le_rfl (hq z).le (Or.inr (hq z)) (sᶜ:Set (Iio z))
    (fun x:(sᶜ:Set (Iio z))↦p x.1) (fun x↦q x.1)
    (fun x↦hp x.1) ej (fun x y hx hy↦hm x.1 y.1 hx hy)
  have ek:p z*(ab.af b)<(ab.af (a+b)):=
   bs (hp z) (aX.mpr (lt_add_one b))
  have el:(ab.af a)*q z<(ab.af (a+b)):=by
   simpa only[mul_comm,add_comm]using
    bs (hq z) (aX.mpr (lt_add_one a))
  calc
   of (typeLT (Iio z))≤of (typeLT s)+of (typeLT (sᶜ:Set (Iio z))):=
    aF s
   _≤p z*(ab.af b)+(ab.af a)*q z:=add_le_add hs ht
   _<(ab.af (a+b)):=a5 ek el
   _=(ab.af a)*(ab.af b):=aS a b
 by_contra h
 have dQ:((ab.af a)*(ab.af b)).val<typeLT γ:=by
  simpa only[bk]using val.strictMono (lt_of_not_ge h)
 obtain⟨z,hz⟩:=Ordinal.typein_surj (α:=γ) (· <·) dQ
 have h:=c7 z
 rw[type_Iio_lt,hz,bI]at h
 exact(lt_irrefl _) h
lemma cS (a b : aa.{u}) : ax a b := by
 have d2:∀n:aa.{u},∀a b:aa.{u},a+b=n→ax a b:=by
  intro n
  induction n using aa.lt_wf.induction with
  | h n IH=>
   intro a b hn
   have ih (a' b':aa.{u}) (ha:a'≤a) (hb:b'≤b)
          (b0:a'<a∨b'<b):ax a' b':=by
    apply IH (a'+b') ?_ a' b' rfl
    rw[←hn]
    rcases b0 with dX | dY
    ·exact add_lt_add_of_lt_of_le dX hb
    ·exact add_lt_add_of_le_of_lt ha dY
   rcases aG a with rfl | ⟨c,rfl⟩ | ⟨bc,bV,dg,dh,en,eo⟩
   ·exact aW b
   ·rcases aG b with rfl | ⟨d,rfl⟩ | ⟨d3,d4,di,dj,er,et⟩
    ·exact(aW ((ab.af c))).b1
    ·exact b7 ih
    ·apply ax.b1
     exact aZ er et
           (ih ((ab.af c)) d3 le_rfl di.le (Or.inr di)).b1
           (ih ((ab.af c)) d4 le_rfl dj.le (Or.inr dj)).b1
   ·exact aZ en eo
          (ih bc b dg.le le_rfl (Or.inl dg))
          (ih bV b dh.le le_rfl (Or.inl dh))
 exact d2 (a+b) a b rfl
lemma aU{γ:Type u}[LinearOrder γ][WellFoundedLT γ]
  (a b:aa.{u})(p q:γ→aa.{u})
  (hp:∀x,p x<a)(hq:∀x,q x<b)
  (hm:∀x y,p x≤p y→q x≤q y→x≤y):
  of (typeLT γ)≤a*b:=
 cS a b γ p q hp hq hm
end aa
end
end
section
section
def bR{ι:Type v}{κ:Type w}
  [LinearOrder ι][LinearOrder κ](e:ι≃o κ)(A:κ→Type u)
  [∀i,LinearOrder (A i)]:(Σₗ i,A (e i))≃o (Σₗ j,A j) where
 toEquiv:=ofLex.trans ((Equiv.sigmaCongrLeft e.toEquiv).trans toLex)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):κ→κ→Prop) (fun j a b↦a≤b)
   ⟨e i,a⟩ ⟨e j,b⟩↔
   Sigma.Lex ((· <·):ι→ι→Prop) (fun i (a b:A (e i))↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Sigma.lex_iff]
  ·simp[Sigma.lex_iff,h]
namespace aa
open Ordinal
def bS{A B C H:Type u}(e:A×B≃C):
  (A×ₗ H)×B≃C×ₗ H where
 toFun x:=toLex (e ((ofLex x.1).1,x.2),(ofLex x.1).2)
 invFun y:=
  (toLex ((e.symm (ofLex y).1).1,(ofLex y).2),(e.symm (ofLex y).1).2)
 left_inv x:=by simp
 right_inv y:=by simp
lemma bu{A B C H:Type u}
  [LinearOrder A][LinearOrder B][LinearOrder C][LinearOrder H]
  (e:A×B≃C)(he:Monotone e):Monotone (bS (H:=H) e):=by
 intro x y cm
 change toLex (e ((ofLex x.1).1,x.2),(ofLex x.1).2)≤
  toLex (e ((ofLex y.1).1,y.2),(ofLex y.1).2)
 apply Prod.Lex.toLex_le_toLex'.mpr
 have hx:=Prod.Lex.le_iff'.mp cm.1
 refine⟨he ⟨hx.1,cm.2⟩, ?_⟩
 intro hh
 exact hx.2 (congrArg (fun z:A×B↦z.1) (e.injective hh))
lemma ah{A B:Type u}
  [LinearOrder A][WellFoundedLT A][LinearOrder B][WellFoundedLT B]
  (h:typeLT A=typeLT B):Nonempty (A≃o B):=by
 obtain⟨e⟩:=Ordinal.type_eq.mp h
 exact⟨OrderIso.ofRelIsoLT e⟩
def aD(a b:aa.{u}):Prop:=
 ∃e:((ab.af a)).val.ToType×((ab.af b)).val.ToType≃((ab.af (a+b))).val.ToType,
  Monotone e
lemma aD.c8{a b:aa.{u}}(h:aD a b):
  aD b a:=by
 obtain⟨e,he⟩:=h
 obtain⟨ez⟩:Nonempty (((ab.af (a+b))).val.ToType≃o ((ab.af (b+a))).val.ToType):=by
  apply ah
  exact(type_toType _).trans ((congrArg (fun x:aa↦((ab.af x)).val)
   (add_comm a b)).trans (type_toType _).symm)
 let es:((ab.af b)).val.ToType×((ab.af a)).val.ToType≃o
   ((ab.af a)).val.ToType×((ab.af b)).val.ToType:=OrderIso.prodComm
 refine⟨es.toEquiv.trans (e.trans ez.toEquiv), ?_⟩
 exact ez.monotone.comp (he.comp es.monotone)
lemma bx(b:aa.{u}):aD 0 b:=by
 obtain⟨d5⟩:Nonempty (((ab.af (0:aa.{u}))).val.ToType≃o (1:Ordinal.{u}).ToType):=by
  apply ah
  calc
   typeLT ((ab.af (0:aa.{u}))).val.ToType=((ab.af (0:aa.{u}))).val:=type_toType _
   _=(1:Ordinal.{u}):=by simp
   _=typeLT (1:Ordinal.{u}).ToType:=(type_toType _).symm
 obtain⟨ez⟩:Nonempty (((ab.af b)).val.ToType≃o ((ab.af (0+b))).val.ToType):=by
  apply ah
  calc
   typeLT ((ab.af b)).val.ToType=((ab.af b)).val:=type_toType _
   _=((ab.af (0+b))).val:=by rw[zero_add]
   _=typeLT ((ab.af (0+b))).val.ToType:=(type_toType _).symm
 let ep:=OrderIso.prodCongr d5 (OrderIso.refl ((ab.af b)).val.ToType)
 let eu:=OrderIso.uniqueProd ((ab.af b)).val.ToType (1:Ordinal.{u}).ToType
 exact⟨ep.toEquiv.trans (eu.toEquiv.trans ez.toEquiv),
  ez.monotone.comp (eu.monotone.comp ep.monotone)⟩
lemma bD{a h r b:aa.{u}}
  (ha:a.val=h.val+r.val)
  (hab:(a+b).val=h.val+(r+b).val)
  (ih:aD r b):aD a b:=by
 obtain⟨e,he⟩:=ih
 obtain ⟨ea⟩ : Nonempty (((ab.af a)).val.ToType ≃o
   (((ab.af r)).val.ToType×ₗ ((ab.af h)).val.ToType)):=by
  apply ah
  calc
   typeLT ((ab.af a)).val.ToType=((ab.af a)).val:=type_toType _
   _=((ab.af h)).val*((ab.af r)).val:=by simp only[aN,ha,Ordinal.opow_add]
   _=typeLT (((ab.af r)).val.ToType×ₗ ((ab.af h)).val.ToType):=by
    exact(Ordinal.bd.trans
         (congrArg₂ (· *·) (type_toType _) (type_toType _))).symm
 obtain ⟨ez⟩ : Nonempty ((((ab.af (r + b))).val.ToType ×ₗ ((ab.af h)).val.ToType) ≃o
   ((ab.af (a+b))).val.ToType):=by
  apply ah
  calc
   typeLT (((ab.af (r+b))).val.ToType×ₗ ((ab.af h)).val.ToType)=
         ((ab.af h)).val*((ab.af (r+b))).val:=
    Ordinal.bd.trans (congrArg₂ (· *·) (type_toType _) (type_toType _))
   _=((ab.af (a+b))).val:=by simp only[aN,hab,Ordinal.opow_add]
   _=typeLT ((ab.af (a+b))).val.ToType:=(type_toType _).symm
 let ep:=OrderIso.prodCongr ea (OrderIso.refl ((ab.af b)).val.ToType)
 refine⟨ep.toEquiv.trans ((bS e).trans ez.toEquiv), ?_⟩
 exact ez.monotone.comp ((bu e he).comp ep.monotone)
lemma cJ (a b : aa.{u}) : aD a b := by
 have d2:∀n:aa.{u},∀a b:aa.{u},a+b=n→aD a b:=by
  intro n
  induction n using aa.lt_wf.induction with
  | h n IH=>
   intro a b hn
   have step (a b:aa.{u}) (hn:a+b=n) (d6:b≤a):
          aD a b:=by
    by_cases ha:a=0
    ·subst a
     exact bx b
    have dd:a.val≠0:=by simpa using ha
    let c:=Ordinal.log Ordinal.omega0 a.val
    let h:aa.{u}:=(ab.af (of c))
    let r:aa.{u}:=of (a.val-Ordinal.omega0^c)
    have du:Ordinal.omega0^c≤a.val:=Ordinal.opow_log_le_self _ dd
    have de:a.val<Ordinal.omega0^(c+1):=by
          simpa only[Order.succ_eq_add_one]using
           Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a.val
    have hr:r<a:=Ordinal.sub_omega0_opow_log_lt dd
    have c9:a.val=h.val+r.val:=by
          simpa only[h,r,aN,bk]using
           (Ordinal.add_sub_cancel_of_le du).symm
    have cT:a=h+r:=by
          have hh:=ay (hr.trans de)
          change of (Ordinal.omega0^c+(a.val-Ordinal.omega0^c))=h+r at hh
          rw[Ordinal.add_sub_cancel_of_le du,bI]at hh
          exact hh
    have ew:r+b<(ab.af (of (c+1))):=
          a5 (hr.trans de) (d6.trans_lt de)
    have cH:of (h.val+(r+b).val)=h+(r+b):=by
          exact ay ew
    have cY:(a+b).val=h.val+(r+b).val:=by
          rw[cT,add_assoc,←cH,bk]
    apply bD c9 cY
    exact IH (r+b) (by rw[←hn];exact add_lt_add_of_lt_of_le hr le_rfl) r b rfl
   rcases le_total b a with d6 | hab
   ·exact step a b hn d6
   ·exact(step b a (by simpa[add_comm]using hn) hab).c8
 exact d2 (a+b) a b rfl
lemma aL(a b:aa.{u}):
  ∃e:((ab.af a)).val.ToType×((ab.af b)).val.ToType≃((ab.af (a+b))).val.ToType,
   Monotone e:=
 cJ a b
lemma a2{ι:Type}[Fintype ι][LinearOrder ι]
  (f:ι→aa.{u})(hf:Antitone f):
  of (typeLT (Σₗ i:ι,((ab.af (f i))).val.ToType))=∑i,(ab.af (f i)):=by
 let e:=Fintype.orderIsoFinOfCardEq ι rfl
 have ht:=(bR e (fun i↦((ab.af (f i))).val.ToType)).toRelIsoLT.ordinalType_congr
 calc
  of (typeLT (Σₗ i : ι, ((ab.af (f i))).val.ToType)) =
      of (typeLT (Σₗ i:Fin (Fintype.card ι),((ab.af (f (e i)))).val.ToType)):=
   congrArg of ht.symm
  _=∑i:Fin (Fintype.card ι),(ab.af (f (e i))):=
   aO _ (hf.comp_monotone e.monotone)
  _=∑i:ι,(ab.af (f i)):=e.toEquiv.sum_comp (fun i↦(ab.af (f i)))
lemma aH(a:aa.{u}):
  ∃n:ℕ,∃f:Fin n→aa.{u},Antitone f∧a=∑i,(ab.af (f i))∧
   Nonempty (a.val.ToType≃o (Σₗ i:Fin n,((ab.af (f i))).val.ToType)):=by
 obtain⟨n,f,hf,ha⟩:=bb a
 refine⟨n,f,hf,ha, ?_⟩
 apply ah
 have ht:=congrArg val (aO f hf)
 rw[←ha,bk]at ht
 exact(type_toType _).trans ht.symm
structure aB(n m:ℕ)where
 cK:Fin n
 cL:Fin m
def bB(n m:ℕ):aB n m≃Fin n×Fin m where
 toFun p:=(p.cK,p.cL)
 invFun p:=⟨p.1,p.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance(n m:ℕ):Fintype (aB n m):=
 Fintype.ofEquiv (Fin n×Fin m) (bB n m).symm
lemma a3 (a b : aa.{u}) :
  ∃e:a.val.ToType×b.val.ToType≃(a*b).val.ToType,Monotone e:=by
 classical
 obtain⟨n,f,hf,ha,⟨ea⟩⟩:=aH a
 obtain⟨m,g,hg,hb,⟨eb⟩⟩:=aH b
 let dE:aB n m→aa.{u}ᵒᵈ×ₗ (Fin n×ₗ Fin m):=
  fun p↦toLex (OrderDual.toDual (f p.cK+g p.cL),toLex (bB n m p))
 have hk:Function.Injective dE:=by
  intro p q dR
  have hh:=congrArg (fun x↦ofLex (ofLex x).2) dR
  exact(bB n m).injective hh
 let:LinearOrder (aB n m):=LinearOrder.lift' dE hk
 have hc:Antitone (fun p:aB n m↦f p.cK+g p.cL):=by
  intro p q dR
  change dE p≤dE q at dR
  exact Prod.Lex.monotone_fst_ofLex dR
 have dI {p q:aB n m} (hp:p.cK≤q.cK) (hq:p.cL≤q.cL):p≤q:=by
  change dE p≤dE q
  exact Prod.Lex.toLex_le_toLex'.mpr ⟨add_le_add (hf hp) (hg hq),
   fun _↦Prod.Lex.toLex_le_toLex'.mpr ⟨hp,fun _↦hq⟩⟩
 choose E hE using fun(i:Fin n) (j:Fin m)↦
  aL (f i) (g j)
 let em:((Σₗ i:Fin n,((ab.af (f i))).val.ToType)×
   (Σₗ j:Fin m,((ab.af (g j))).val.ToType))≃
   (Σₗ p:aB n m,((ab.af (f p.cK+g p.cL))).val.ToType):={
  toFun:=fun x↦toLex ⟨⟨(ofLex x.1).1,(ofLex x.2).1⟩,
   E (ofLex x.1).1 (ofLex x.2).1 ((ofLex x.1).2,(ofLex x.2).2)⟩
  invFun:=fun z↦
   (toLex ⟨(ofLex z).1.cK,((E (ofLex z).1.cK (ofLex z).1.cL).symm (ofLex z).2).1⟩,
    toLex ⟨(ofLex z).1.cL,((E (ofLex z).1.cK (ofLex z).1.cL).symm (ofLex z).2).2⟩)
  left_inv:=by
   rintro⟨⟨i,x⟩,⟨j,y⟩⟩
   change((toLex ⟨i,((E i j).symm (E i j (x,y))).1⟩,
          toLex ⟨j,((E i j).symm (E i j (x,y))).2⟩):
          (Σₗ i:Fin n,((ab.af (f i))).val.ToType)×
          (Σₗ j:Fin m,((ab.af (g j))).val.ToType))=
    (toLex ⟨i,x⟩,toLex ⟨j,y⟩)
   rw[Equiv.symm_apply_apply]
  right_inv:=by
   rintro⟨⟨i,j⟩,z⟩
   change(toLex ⟨(⟨i,j⟩:aB n m),E i j ((E i j).symm z)⟩:
          Σₗ p:aB n m,((ab.af (f p.cK+g p.cL))).val.ToType)=
    toLex ⟨(⟨i,j⟩:aB n m),z⟩
   rw[Equiv.apply_symm_apply]
 }
 have ey:Monotone em:=by
  rintro⟨⟨i,x⟩,⟨j,y⟩⟩ ⟨⟨i',x'⟩,⟨j',y'⟩⟩ cm
  change Sigma.Lex ((· <·):aB n m→aB n m→Prop)
   (fun p (x y:((ab.af (f p.cK+g p.cL))).val.ToType)↦x≤y)
   ⟨⟨i,j⟩,E i j (x,y)⟩ ⟨⟨i',j'⟩,E i' j' (x',y')⟩
  change Sigma.Lex ((· <·):Fin n→Fin n→Prop)
    (fun i (x y:((ab.af (f i))).val.ToType)↦x≤y) ⟨i,x⟩ ⟨i',x'⟩∧
   Sigma.Lex ((· <·):Fin m→Fin m→Prop)
    (fun j (x y:((ab.af (g j))).val.ToType)↦x≤y) ⟨j,y⟩ ⟨j',y'⟩at cm
  rcases cm with⟨hx,hy⟩
  cases hx with
  | left _ _ hi=>
   have hj:j≤j':=by
    rcases Sigma.lex_iff.mp hy with hj | ⟨hj,_⟩
    ·exact hj.le
    ·exact hj.le
   apply Sigma.Lex.left
   exact lt_of_le_of_ne (dI hi.le hj) (fun hh↦hi.ne (congrArg aB.cK hh))
  | right _ _ eA=>
   cases hy with
   | left _ _ hj=>
    apply Sigma.Lex.left
    exact lt_of_le_of_ne (dI le_rfl hj.le) (fun hh↦hj.ne (congrArg aB.cL hh))
   | right _ _ eB=>exact Sigma.Lex.right _ _ (hE _ _ ⟨eA,eB⟩)
 have ht:of (typeLT (Σₗ p:aB n m,
   ((ab.af (f p.cK+g p.cL))).val.ToType))=a*b:=by
  rw[a2 _ hc]
  calc
   (∑p:aB n m,(ab.af (f p.cK+g p.cL)))=
          ∑p:Fin n×Fin m,(ab.af (f p.1+g p.2)):=
     (bB n m).sum_comp (fun p↦(ab.af (f p.1+g p.2)))
   _=a*b:=by
    rw[ha,hb,Finset.sum_mul]
    simp only[Finset.mul_sum,←aS,Fintype.sum_prod_type]
 obtain⟨ez⟩:Nonempty ((Σₗ p:aB n m,
   ((ab.af (f p.cK+g p.cL))).val.ToType)≃o (a*b).val.ToType):=by
  apply ah
  exact(congrArg val ht).trans (type_toType _).symm
 let ei:=OrderIso.prodCongr ea eb
 exact⟨ei.toEquiv.trans (em.trans ez.toEquiv),
  ez.monotone.comp (ey.comp ei.monotone)⟩
end aa
end
end
section
open Ordinal
namespace Br
abbrev cx (t:Ordinal.{u}×Ordinal.{u}):Ordinal.{u}:=ω^t.1*t.2
lemma cZ(l:List (Ordinal.{u}×Ordinal.{u}))(s:Ordinal.{u}):
  l.foldl (fun a t=>a+(ω:Ordinal.{u})^t.1*t.2) s=s+(l.map cx).sum:=by
 induction l generalizing s with
 | nil=>simp
 | cons t l ih=>rw[List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
lemma dx{e:Ordinal.{u}}(l:List (Ordinal.{u}×Ordinal.{u}))
  (h:∀t∈l,t.1≤e∧t.2<ω):(l.map cx).sum<ω^(e+1):=by
 induction l with
 | nil=>exact opow_pos _ omega0_pos
 | cons t l ih=>
  rw[List.map_cons,List.sum_cons]
  refine isPrincipal_add_omega0_opow _ ?_ (ih fun t ht=>h t (List.mem_cons_of_mem _ ht))
  obtain⟨h₁,h₂⟩:=h t List.mem_cons_self
  refine(mul_lt_mul_of_pos_left h₂ (opow_pos _ omega0_pos)).trans_le ?_
  rw[←opow_succ]
  exact opow_le_opow_right omega0_pos (Order.succ_le_succ h₁)
lemma c0(l:List (Ordinal.{u}×Ordinal.{u}))(h:l.Pairwise fun a b=>b.1≤a.1)
  (hc:∀t∈l,t.2<ω):
  aa.of (l.map cx).sum=(l.map fun t=>aa.of (cx t)).sum:=by
 induction l with
 | nil=>simp
 | cons t l ih=>
  rw[List.pairwise_cons]at h
  obtain⟨n,hn⟩:=lt_omega0.1 (hc t List.mem_cons_self)
  rw[List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
   ←ih h.2 fun t ht=>hc t (List.mem_cons_of_mem _ ht),cx,hn,
   aa.aC
    (dx l fun s hs=>⟨h.1 s hs,hc s (List.mem_cons_of_mem _ hs)⟩),
   aa.an]
lemma a0(l:List (Ordinal.{u}×Ordinal.{u}))(hc:∀t∈l,t.2<ω):
  aa.of (OMA.S_opg_length_of_surreal_product.fromCantorTerms l)=
   (l.map fun t=>aa.of (cx t)).sum:=by
 rw[OMA.S_opg_length_of_surreal_product.fromCantorTerms,cZ,zero_add,
  c0 _ _ fun t ht=>hc t ((List.mergeSort_perm l _).mem_iff.1 ht)]
 ·exact((List.mergeSort_perm l _).map _).sum_eq
 ·have h:=List.pairwise_mergeSort (le:=fun a b:Ordinal.{u}×Ordinal.{u}=>
   decide (b.1≤a.1)) (by intro a b c;simpa using fun h₁ h₂=>h₂.trans h₁)
   (by intro a b;simpa using le_total _ _) l
  simpa using h
lemma cn(a:Ordinal.{u}):
  ((CNF ω a).map fun t=>aa.of (cx t)).sum=aa.of a:=by
 rw[←c0 _ _ fun t ht=>CNF.snd_lt one_lt_omega0 ht]
 ·congr 1
  conv_rhs=>rw[←CNF.foldr ω a]
  rw[List.sum_eq_foldr,List.foldr_map]
 ·exact(List.pairwise_map.1 (CNF.sortedGT ω a).pairwise).imp le_of_lt
lemma cd(a b:Ordinal.{u}):
  aa.of (OMA.S_opg_length_of_surreal_product.naturalSum a b)=
   aa.of a+aa.of b:=by
 rw[OMA.S_opg_length_of_surreal_product.naturalSum,a0,List.map_append,
  List.sum_append,cn,cn]
 intro t ht
 rcases List.mem_append.1 ht with h | h<;>exact CNF.snd_lt one_lt_omega0 h
lemma a7(a b:Ordinal.{u}):
  aa.of (OMA.S_opg_length_of_surreal_product.naturalProduct a b)=
   aa.of a*aa.of b:=by
 have hs {a:Ordinal.{u}}:∀t∈CNF ω a,t.2<ω:=fun t ht=>CNF.snd_lt one_lt_omega0 ht
 rw[OMA.S_opg_length_of_surreal_product.naturalProduct,a0]
 ·conv_rhs=>rw[←cn a,←cn b]
  generalize ha:CNF ω a=l at*
  generalize hb:CNF ω b=m at*
  have hl:∀t∈l,t.2<ω:=ha▸hs
  have hm:∀t∈m,t.2<ω:=hb▸hs
  clear ha hb
  induction l with
  | nil=>simp
  | cons s l ih=>
   rw[List.flatMap_cons,List.map_append,List.sum_append,
    ih fun t ht=>hl t (List.mem_cons_of_mem _ ht),List.map_cons,List.sum_cons,add_mul]
   congr 1
   rw[List.map_map,←List.sum_map_mul_left]
   congr 1
   refine List.map_congr_left fun t ht=> ?_
   obtain⟨m,hm⟩:=lt_omega0.1 (hm t ht)
   obtain⟨n,hn⟩:=lt_omega0.1 (hl s List.mem_cons_self)
   simp only[Function.comp_apply,cx,hm,hn]
   rw[←natCast_mul,aa.an,cd,aa.aS,
    aa.an,aa.an,Nat.cast_mul]
   ring
 ·intro t ht
  obtain⟨s,eC,ht⟩:=List.mem_flatMap.1 ht
  obtain⟨t,eD,rfl⟩:=List.mem_map.1 ht
  exact isPrincipal_mul_omega0 (hs s eC) (hs t eD)
end Br
end
section
open Ordinal
namespace Br
def S(w:Ordinal.{u}→Ordinal.{u}):Ordinal.{u}→Ordinal.{u}:=
 lt_wf.fix fun o s=>⨆i:Set.Iio o,s i i.2+w i
def T (w:Ordinal.{u}→Ordinal.{u})(o:Ordinal.{u}):Ordinal.{u}:=
 typeLT (Σₗ i:o.ToType,(w i.toOrd.1).ToType)
lemma bZ{I:Type u}[LinearOrder I][WellFoundedLT I](j:I)(h:∀i,i=j)
  (W:I→Ordinal.{u}):typeLT (Σₗ i,(W i).ToType)=W j:=by
 let:Unique I:=⟨⟨j⟩,h⟩
 let e:(W j).ToType≃o (Σₗ i,(W i).ToType):=
  { toEquiv := (Equiv.uniqueSigma (fun i ↦ (W i).ToType)).symm.trans toLex
    map_rel_iff':=by
     intro a b
     change Sigma.Lex ((· <·):I→I→Prop)
      (fun(i:I) (a b:(W i).ToType)↦a≤b)
      ⟨default,a⟩ ⟨default,b⟩↔a≤b
     simp[Sigma.lex_iff]}
 exact e.toRelIsoLT.ordinalType_congr.symm.trans (Ordinal.type_toType _)
def c1{o:Ordinal.{u}}(j:o.ToType):Set.Iio j≃o (j.toOrd.1).ToType where
 toFun i:=ToType.mk ⟨i.1.toOrd.1,ToType.mk.symm.strictMono i.2⟩
 invFun i:=⟨ToType.mk ⟨i.toOrd.1,(Set.mem_Iio.1 i.toOrd.2).trans j.toOrd.2⟩,by
  refine(OrderIso.lt_symm_apply (e:=ToType.mk)).1 ?_
  exact i.toOrd.2⟩
 left_inv i:=by simp
 right_inv i:=by simp
 map_rel_iff':=by
  intro a b
  exact ToType.mk.le_iff_le.trans (ToType.mk.symm.le_iff_le (x:=a.1) (y:=b.1))
lemma c2(w:Ordinal.{u}→Ordinal.{u}){o:Ordinal.{u}}(j:o.ToType):
  typeLT (Σₗ i:Set.Iio j,(w i.1.toOrd.1).ToType)=T w j.toOrd.1:=
 bg _ _ (c1 j) fun i=>by
  rw[type_toType,type_toType]
  have h:((c1 j) i).toOrd=⟨i.1.toOrd.1,ToType.mk.symm.strictMono i.2⟩:=
   ToType.mk.symm_apply_apply _
  rw[h]
lemma c3(w:Ordinal.{u}→Ordinal.{u})(o:Ordinal.{u}):
  T w (Order.succ o)=T w o+w o:=by
 let j:(Order.succ o).ToType:=ToType.mk ⟨o,Order.lt_succ o⟩
 have hj:j.toOrd.1=o:=by simp[j]
 rw[T,a1 _ j,c2,hj]
 congr 1
 rw[bZ ⟨j,Set.mem_Ici.2 le_rfl⟩ _ fun i:Set.Ici j=>w i.1.toOrd.1,hj]
 rintro⟨i,hi⟩
 refine Subtype.ext (le_antisymm ?_ hi)
 rw[←ToType.mk.symm.le_iff_le]
 change i.toOrd.1≤j.toOrd.1
 rw[hj]
 exact Order.lt_succ_iff.1 i.toOrd.2
lemma dy(w:Ordinal.{u}→Ordinal.{u}):Monotone (T w):=by
 intro a b h
 rcases h.eq_or_lt with rfl | h
 ·rfl
 let j:b.ToType:=ToType.mk ⟨a,h⟩
 have hj:j.toOrd.1=a:=by simp[j]
 conv_lhs=>rw[←hj,←c2]
 exact bt (fun i:b.ToType=>(w i.toOrd.1).ToType) _
lemma dz (w : Ordinal.{u} → Ordinal.{u}) (o : Ordinal.{u}) : S w o = T w o := by
 induction o using WellFoundedLT.induction with
 | ind o ih=>
  have h:S w o=⨆i:Set.Iio o,T w i+w i:=by
   rw[S,lt_wf.fix_eq]
   exact iSup_congr fun i=>congrArg (· +w i) (ih i i.2)
  rw[h]
  apply le_antisymm
  ·refine Ordinal.iSup_le fun i=> ?_
   rw[←c3]
   exact dy w (Order.succ_le_of_lt i.2)
  ·have hs (i:Ordinal.{u}) (hi:i<o):T w (Order.succ i)≤⨆i:Set.Iio o,T w i+w i:=by
    rw[c3]
    exact le_ciSup (f:=fun i:Set.Iio o=>T w i+w i) bddAbove_of_small ⟨i,hi⟩
   rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨a,rfl⟩ | hl
   ·have:IsEmpty (Σₗ i:(0:Ordinal.{u}).ToType,(w i.toOrd.1).ToType):=
          ⟨fun z↦isEmptyElim (ofLex z).1⟩
    rw[T,type_eq_zero_of_empty]
    exact zero_le
   ·exact hs a (Order.lt_succ a)
   ·refine aM _ _ fun i=> ?_
    have hi:i.toOrd.1<o:=i.toOrd.2
    refine⟨ToType.mk ⟨_,hl.succ_lt hi⟩, ?_, ?_⟩
    ·rw[←ToType.mk.symm.lt_iff_lt,OrderIso.symm_apply_apply]
     exact Order.lt_succ i.toOrd.1
    ·rw[c2]
     simpa using hs _ hi
end Br
end
section
open Ordinal aa
namespace Br
open OMA.S_opg_length_of_surreal_product (naturalProduct)
lemma aJ{A B G:Type u}
  [LinearOrder A][WellFoundedLT A][LinearOrder B][WellFoundedLT B]
  [LinearOrder G][WellFoundedLT G](p:G→A)(q:G→B)
  (hm:∀x y,p x≤p y→q x≤q y→x≤y):
  of (typeLT G)≤of (typeLT A)*of (typeLT B):=by
 apply aU (of (typeLT A)) (of (typeLT B))
  (fun x↦of (typein (α:=A) (· <·) (p x)))
  (fun x↦of (typein (α:=B) (· <·) (q x)))
 ·exact fun x↦of.strictMono (typein_lt_type _ _)
 ·exact fun x↦of.strictMono (typein_lt_type _ _)
 ·intro x y hp hq
  exact hm x y
   (le_of_not_gt ((typein_le_typein (α:=A) (· <·)).mp (of.le_iff_le.mp hp)))
   (le_of_not_gt ((typein_le_typein (α:=B) (· <·)).mp (of.le_iff_le.mp hq)))
lemma bz{I:Type u}{A:I→Type u}
  [LinearOrder I][∀i,LE (A i)]{x y:Σₗ i,A i}(h:x≤y):
  (ofLex x).1≤(ofLex y).1:=by
 rcases Sigma.Lex.le_def.mp h with h | ⟨h,_⟩
 ·exact h.le
 ·exact h.le
lemma a8{I:Type u}{A:I→Type u}
  [LinearOrder I][∀i,LE (A i)](i:I)(a b:A i):
  (toLex ⟨i,a⟩:Σₗ i,A i)≤toLex ⟨i,b⟩↔a≤b:=by
 change Sigma.Lex ((· <·):I→I→Prop) (fun i a b↦a≤b) ⟨i,a⟩ ⟨i,b⟩↔_
 simp[Sigma.lex_iff]
lemma bA{I J K:Type u}
  [LinearOrder I][WellFoundedLT I][LinearOrder J][WellFoundedLT J]
  [LinearOrder K][WellFoundedLT K]
  (a:I→aa.{u})(b:J→aa.{u})(e:K→I×J)
  (he:∀k l,(e k).1≤(e l).1→(e k).2≤(e l).2→k≤l):
  of (typeLT (Σₗ k : K, (a (e k).1 * b (e k).2).val.ToType)) ≤
   of (typeLT (Σₗ i:I,(a i).val.ToType))*
      of (typeLT (Σₗ j:J,(b j).val.ToType)):=by
 classical
 choose E hE using fun k:K↦a3 (a (e k).1) (b (e k).2)
 let p:(Σₗ k:K,(a (e k).1*b (e k).2).val.ToType)→
   (Σₗ i:I,(a i).val.ToType):=fun z↦
  toLex ⟨(e (ofLex z).1).1,((E (ofLex z).1).symm (ofLex z).2).1⟩
 let q:(Σₗ k:K,(a (e k).1*b (e k).2).val.ToType)→
   (Σₗ j:J,(b j).val.ToType):=fun z↦
  toLex ⟨(e (ofLex z).1).2,((E (ofLex z).1).symm (ofLex z).2).2⟩
 apply aJ p q
 rintro⟨k,x⟩ ⟨l,y⟩ hp hq
 have hi:(e k).1≤(e l).1:=bz hp
 have hj:(e k).2≤(e l).2:=bz hq
 rcases (he k l hi hj).lt_or_eq with eE | rfl
 ·exact Sigma.Lex.left _ _ eE
 ·have hx:((E k).symm x).1≤((E k).symm y).1:=
   (a8 _ _ _).mp hp
  have hy:((E k).symm x).2≤((E k).symm y).2:=
   (a8 _ _ _).mp hq
  have cm:x≤y:=by
   simpa only[Equiv.apply_symm_apply]using hE k ⟨hx,hy⟩
  exact Sigma.Lex.right _ _ cm
lemma h3:OMA.R_opg_length_of_surreal_product_R1.H3:=by
 unfold OMA.R_opg_length_of_surreal_product_R1.H3
 intro S θ η κ a b f g h
 change of (Br.S (fun r=>naturalProduct (a (f r)) (b (g r))) κ)≤
  of (naturalProduct (Br.S a θ) (Br.S b η))
 rw[a7,dz,dz,dz]
 let e (k:κ.ToType):θ.ToType×η.ToType:=
  (ToType.mk ⟨f k.toOrd.1,(h _ k.toOrd.2).1⟩,ToType.mk ⟨g k.toOrd.1,(h _ k.toOrd.2).2.1⟩)
 have h₁ (k):(e k).1.toOrd.1=f k.toOrd.1:=congrArg Subtype.val (ToType.mk.symm_apply_apply _)
 have h₂ (k):(e k).2.toOrd.1=g k.toOrd.1:=congrArg Subtype.val (ToType.mk.symm_apply_apply _)
 have:=bA (fun i:θ.ToType=>of (a i.toOrd.1))
  (fun j:η.ToType=>of (b j.toOrd.1)) e fun k l hk hl=>by
    have c5:=ToType.mk.le_iff_le.1 hk
    have d7:=ToType.mk.le_iff_le.1 hl
    exact ToType.mk.symm.le_iff_le.1 ((h _ k.toOrd.2).2.2 _ l.toOrd.2 c5 d7)
 refine le_of_eq_of_le ?_ this
 refine congrArg of (bg _ _ (OrderIso.refl _) fun k=> ?_)
 rw[type_toType,type_toType,OrderIso.refl_apply,h₁,h₂,←a7]
 rfl
end Br
end
end
theorem OMA.solution:OMA.R_opg_length_of_surreal_product_R1.H3:=
  Br.h3
