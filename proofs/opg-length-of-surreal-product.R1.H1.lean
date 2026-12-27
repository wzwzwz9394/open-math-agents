import OMAReductions.R_opg_length_of_surreal_product_R1
open _root_ renaming AntisymmRel->AB,ArchimedeanClass.addValuation->RL,
 ArchimedeanClass.lt_of_mk_lt_mk_of_nonneg->Rs,ArchimedeanClass.mk->PK,ArchimedeanClass.mk_div->Q2,
 Classical.choose->Rh,Classical.choose_spec->Q6,Dyadic->Do,Dyadic.toRat_lt_toRat_iff->RD,
 False.elim->Qm,Fin.sum_univ_succ->Rr,IsStrictOrderedRing->Rw,LinearOrder->L1,
 LinearOrderedAddCommGroupWithTop.sub_pos->RJ,Nonempty->QB,Or.inl->PP,Or.inr->PX,
 Order.IsSuccLimit->QN,Order.IsSuccPrelimit->QW,Order.add_one_le_iff->Qg,Order.lt_add_one_iff->Qi,
 Order.succ_eq_add_one->QQ,OrderEmbedding.ofStrictMono->Rg,OrderIso.ofRelIsoLT->RI,
 OrderIso.symm_apply_apply->PI,Ordinal->rq,Ordinal.ToType.mk->AP,Ordinal.ToType.toOrd->PO,
 Ordinal.add_sub_cancel_of_le->QO,Ordinal.bddAbove_of_small->Rn,Ordinal.isNormal_add_right->QX,
 Ordinal.isSuccLimit_iff->RA,Ordinal.lt_omega0->Q5,Ordinal.lt_opow_succ_log_self->RN,
 Ordinal.omega0->Co,Ordinal.one_lt_omega0->QS,Ordinal.type_Iio_lt->Rl,
 Ordinal.type_eq_zero_of_empty->RB,Ordinal.type_toType->PJ,Ordinal.typein_lt_type->Rm,
 PSigma.Lex.left->PS,PSigma.Lex.right->P6,Pi.single_apply->QZ,Prod.Lex.left->PL,Prod.Lex.right->P5,
 Rat.mkRat_eq_div->Ra,RelEmbedding.ofMonotone->Re,Set->Se,Set.Subset.antisymm->SS,
 Sigma.Lex.left->Sg,Sigma.Lex.right->Sa,Sigma.lex_iff->Si,Small->Sm,StrictMono->St,
 Submonoid.powers->Sb,Subtype.prop->Su,WellFoundedLT->We,abs_of_pos->Qt,add_assoc->PG,add_comm->Fg,
 add_le_add->L2,add_le_add_iff_left->Q1,add_le_add_iff_right->RF,add_le_add_left->QD,
 add_le_add_right->PV,add_left_comm->Q8,add_lt_add->QM,add_lt_add_iff_left->RG,add_lt_add_left->Q9,
 add_lt_add_of_le_of_lt->QE,add_lt_add_of_lt_of_le->P9,add_lt_add_right->PW,add_mul->P7,
 add_right_comm->Ri,add_sub_assoc->QY,add_zero->PH,congrArg->Lt,dif_neg->Qr,dif_pos->Qe,
 eq_or_ne->PN,equivShrink->QV,exists_between->Q4,exists_rat_btwn->QK,le_add_of_nonneg_left->Rv,
 le_add_of_nonneg_right->PU,le_antisymm->PF,le_max_right->Rd,le_of_not_gt->PM,le_rfl->AE,
 le_self_add->Qw,le_trans->QI,lt_add_of_pos_right->QF,lt_add_one->Qb,lt_iff_not_ge->Qp,
 lt_irrefl->Ql,lt_of_le_of_ne->Qn,lt_of_lt_of_le->Rj,lt_of_not_ge->PQ,lt_sub_iff_add_lt->Q0,
 lt_trichotomy->Qd,min_le_right->Rf,mul_assoc->QJ,mul_comm->H4,mul_le_mul'->Qa,
 mul_le_mul_of_nonneg_left->RK,mul_le_mul_of_nonneg_right->Qu,mul_le_mul_right->QP,
 mul_lt_mul_of_pos_left->Ru,mul_lt_mul_of_pos_right->Qx,mul_pos->Qv,mul_pos_of_neg_of_neg->RH,
 neg_neg->PY,not_le_of_gt->Qq,not_lt->Qk,nsmul_eq_mul->QR,ofLex->AC,one_mul->PR,
 pos_iff_ne_zero->QL,pow_succ->Qs,small_subset->QH,sub_eq_add_neg->P8,sub_lt_iff_lt_add->QT,
 sub_lt_iff_lt_add'->Rt,sub_mul->Qf,sub_pos->PC,sub_zero->QC,toLex->GE,wellFounded_lt->Rk,
 zero_add->PZ,zero_lt_one->Qy,Finset.mem_singleton->Q3
open Function renaming Injective->Rp,comp_apply->Ro
open Int renaming cast_natCast->Rx,natAbs_natCast->Q7
open Nat renaming cast_add->Qo,cast_add_one->QU,cast_one->Qj,div_mul_cancel->RE,
 mul_div_mul_right->Rq
open Set renaming Ici->H3,Iio->IR,Ioi->If,eq_empty_iff_forall_notMem->RM,exists_mem_image->Rz,
 forall_mem_image->Qz,image_image->QG,image_union->Rb,inter_subset_right->Ry,mem_Iio->CO,
 mem_image_of_mem->Rc,mem_singleton->QA,mem_singleton_iff->Qc,range->PE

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
lemma Set.tl{α:Type*}{s t:Se α}{p:α→Prop}:
  (∀x∈s∪t,p x)↔(∀x∈s,p x)∧∀x∈t,p x:=
 ⟨fun h=>⟨fun x hx=>h x (.inl hx),fun x hx=>h x (.inr hx)⟩,
   fun h x hx=>hx.elim (h.1 x) (h.2 x)⟩
lemma Set.tn{α:Type*}{s t:Se α}{p:α→Prop}:
  (∃x∈s∪t,p x)↔(∃x∈s,p x)∨∃x∈t,p x:=by
 simp only[Set.mem_union,or_and_right,exists_or]
lemma Set.jz{α:Type*}{a:α}{p:α→Prop}:
  (∀x∈({a}:Se α),p x)↔p a:=by
 simp
instance Sum.Lex.Fb{α β:Type*}[LT α][LT β][We α][We β]:
  We (α⊕ₗ β):=
 ⟨Sum.lex_wf IsWellFounded.wf IsWellFounded.wf⟩
lemma Ordinal.qS{α β:Type u}[L1 α][L1 β]
  [We α][We β]:
  Ordinal.type (α:=α⊕ₗ β) (· <·)=
   Ordinal.type (α:=α) (· <·)+Ordinal.type (α:=β) (· <·):=
 Ordinal.type_sum_lex (α:=α) (β:=β) (· <·) (· <·)
lemma Ordinal.iL{α β:Type u}[L1 α][L1 β]
  [We α][We β]:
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
section
inductive aC where
 | left :aC
 | right:aC
deriving DecidableEq,Inhabited
instance:Fintype aC:=⟨{.left, .right},fun x=>by cases x<;>simp⟩
namespace aC
@[simp]
abbrev cases{α:Sort*} (l r:α):aC→α
 | left=>l
 | right=>r
lemma B9{α β:Sort*}(f:α→β)(l r:α)(p:aC):
  f (cases l r p)=cases (f l) (f r) p:=by
 cases p<;>rfl
@[simp]
lemma Jd{α:Sort*}{JA JC JE JF:α}:
  cases JA JC=cases JE JF↔JA=JE∧JC=JF:=
 ⟨fun h↦⟨congr($h left),congr($h right)⟩,fun⟨hl,hr⟩↦hl▸hr▸rfl⟩
@[simp]
protected lemma«forall» {p:aC→Prop}:
  (∀x,p x)↔p left∧p right:=
 ⟨fun h↦⟨h left,h right⟩,fun⟨hl,hr⟩↦fun | left=>hl | right=>hr⟩
@[simp]
protected lemma«exists» {p:aC→Prop}:
  (∃x,p x)↔p left∨p right:=
 ⟨fun | ⟨left,h⟩=> .inl h | ⟨right,h⟩=> .inr h,fun | .inl h | .inr h=>⟨_,h⟩⟩
lemma Gv:Set.univ={left,right}:=Set.ext (by simp)
lemma Ca{α:Type*}(f:aC→α):PE f={f left,f right}:=by
 rw[←Set.image_univ,Gv,Set.image_pair]
@[simp]
lemma Cc{α:Type*}(l r:α):PE (aC.cases l r)={l,r}:=
 aC.Ca _
instance:Neg aC where
 neg:=cases right left
@[simp] lemma rH:-left=right:=rfl
@[simp] lemma pJ:-right=left:=rfl
instance:InvolutiveNeg aC where
 neg_neg:=by decide
instance:Mul aC where mul
 | left,p=>p
 | right,p=>-p
instance:CommGroup aC where
 one:=left
 inv:=id
 mul_assoc:=by decide
 mul_comm:=by decide
 one_mul:=by decide
 mul_one:=by decide
 inv_mul_cancel:=by decide
@[simp] lemma Cd(p:aC):left*p=p:=rfl
@[simp] lemma Bc(p:aC):right*p=-p:=rfl
@[simp] lemma rI:∀p,p*left=p:=by decide
@[simp] lemma pK:∀p,p*right=-p:=by decide
@[simp] lemma JG:∀p,p*p=left:=by decide
end aC
open aC
class aJ (α:Type (u+1)) (DM:outParam ((aC→Se α)→Prop)) where
 ofSets (st:aC→Se α) (h:DM st) [Sm.{u} (st left)] [Sm.{u} (st right)]:α
export aJ (ofSets)
lemma c7{α}{DM:(aC→Se α)→Prop}[aJ α DM]
  (st:aC→Se α)(h:DM st)[Sm (st left)][Sm (st right)]:
  (aJ.ofSets st h)=(aJ.ofSets (aC.cases (st left) (st right)) (by convert h;aesop)):=by
 congr;ext1 p;cases p<;>rfl
end
open _root_ renaming aJ.ofSets->RP,aC.cases->RR
def jA(α:Type (u+1)):Type (u+1):=
 {s:aC→Se α//∀p,Sm.{u} (s p)}
namespace jA
lemma ext{α:Type (u+1)}{x y:jA α}:x.1=y.1→x=y:=Subtype.ext
instance{α:Type (u+1)}(x:jA α)(p:aC):Sm.{u} (x.1 p):=x.2 p
instance:Functor jA where
 map f s:=⟨(f '' s.1 ·),fun _↦by infer_instance⟩
instance:QPF jA where
 P:=⟨aC→Type u,fun x↦Σ p,PLift (x p)⟩
 abs x:=⟨fun p↦PE (x.2∘ .mk p∘PLift.up),fun _↦by infer_instance⟩
 repr x:=⟨fun p↦Shrink (x.1 p),Sigma.rec (fun _ y↦((QV _).symm y.1).1)⟩
 abs_repr x:=by apply jA.ext;ext;simp[←(QV _).exists_congr_right]
 abs_map f:=by intro⟨x,f⟩;apply jA.ext;ext;simp[PFunctor.map,Functor.map]
end jA
section
lemma Relation.wK{α:Type*}{r:α→α→Prop}{x y:α}:
  Relation.TransGen r x y↔∃z,r z y∧(x=z∨TransGen r x z):=by
 rw[transGen_iff]
 simp[and_or_left,exists_or,and_comm]
open Set Pointwise
def aj:Type (u+1):=
 QPF.Fix jA
namespace aj
export aC (left right)
instance:aJ aj fun _↦True where
 ofSets st _:=QPF.Fix.mk ⟨st,by rintro(_ | _)<;>assumption⟩
def aB(p:aC)(x:aj.{u}):Se aj.{u}:=x.dest.1 p
instance(p:aC)(x:aj.{u}):Sm.{u} (x.aB p):=x.dest.2 p
@[simp]
lemma cC (p)(st:aC→Se aj)[Sm.{u} (st left)][Sm.{u} (st right)]:
  (RP st ⟨⟩).aB p=st p:=by
 dsimp[ofSets,aB]
 erw[QPF.Fix.dest_mk]
@[simp]
lemma ri(x:aj):(RP x.aB ⟨⟩)=x:=x.mk_dest
@[simp]
lemma sU(x:aj):(RP (RR (aj.aB .left x) (aj.aB .right x)) ⟨⟩)=x:=by
 rw[←c7 x.aB ⟨⟩,ri]
lemma bd(s t:Se aj)[Sm.{u} s][Sm.{u} t]:(aj.aB .left (RP (RR s t) ⟨⟩))=s:=
 cC ..
lemma a7(s t:Se aj)[Sm.{u} s][Sm.{u} t]:(aj.aB .right (RP (RR s t) ⟨⟩))=t:=
 cC ..
lemma ext{x y:aj.{u}}(h:∀p,x.aB p=y.aB p):
  x=y:=by
 rw[←ri x,←ri y]
 simp_rw[funext h]
lemma ext_iff{x y:aj.{u}}:x=y↔∀p,x.aB p=y.aB p:=⟨fun h _↦h▸rfl,ext⟩
@[simp]
lemma Ce{ps pv:aC→Se aj}
  [Sm (ps left)][Sm (ps right)][Sm (pv left)][Sm (pv right)]:
  (RP ps ⟨⟩)=(RP pv ⟨⟩)↔ps=pv:=by
 simp_rw[aj.ext_iff,cC,funext_iff]
lemma z9{oJ pe pg oK:Se aj}[Sm oJ][Sm pe][Sm pg][Sm oK]:
  (RP (RR oJ pg) ⟨⟩)=(RP (RR pe oK) ⟨⟩)↔oJ=pe∧pg=oK:=by
 simp
def aK:aj→aj→Prop:=
 Relation.TransGen fun x y=>x∈⋃p,y.aB p
lemma aK.aw{p}{x y:aj}(h:x∈y.aB p):aK x y:=
 Relation.TransGen.single (Set.mem_iUnion_of_mem p h)
lemma aK.trans{x y z:aj}(h₁:aK x y)(h₂:aK y z):
  aK x z:=
 Relation.TransGen.trans h₁ h₂
lemma cS:WellFounded aK:=by
 refine⟨fun x=>Acc.transGen ?_⟩
 apply QPF.Fix.ind
 unfold aB
 rintro _ ⟨⟨st,Ep⟩,rfl⟩
 constructor
 rintro y hy
 erw[QPF.Fix.dest_mk,mem_iUnion]at hy
 obtain⟨_,⟨_,h⟩,_,rfl⟩:=hy
 exact h
instance:IsWellFounded aj aK:=⟨cS⟩
instance:WellFoundedRelation aj:=⟨aK,cS⟩
lemma aK.irrefl(x:aj):¬aK x x:=_root_.irrefl x
def c8(x y:aj):Prop:=x=y∨aK x y
lemma df{x y:aj}:
  c8 x y↔x=y∨aK x y:= .rfl
lemma kW{x y:aj}:aK x y↔
  ∃p,∃z∈y.aB p,c8 x z:=by
 unfold c8 aK
 rw[Relation.wK]
 simp_rw[mem_iUnion,←exists_and_right,and_or_left]
 exact exists_comm
@[simp] lemma c8.refl(x:aj):c8 x x:= .inl rfl
lemma c8.rfl{x:aj}:c8 x x:= .refl x
lemma rj{x y:aj}(h:aK x y):
  c8 x y:= .inr h
alias aK.mP:=rj
lemma kX{x y z:aj}
  (nf:c8 x y)(w9:aK y z):aK x z:=by
 obtain rfl | nf:=nf
 ·exact w9
 ·exact nf.trans w9
alias c8.x4:=kX
lemma xq{x y z:aj}
  (nf:c8 x y)(w9:c8 y z):c8 x z:=by
 obtain rfl | w9:=w9
 ·exact nf
 ·exact(nf.x4 w9).mP
alias c8.trans:=xq
lemma c8.aw{p:aC}{x y:aj}(nf:x∈y.aB p):
  c8 x y:=(aK.aw nf).mP
def lI{motive:aj→Sort*}(x)
  (ind:Π x,(Π p,Π y∈x.aB p,motive y)→motive x):
  motive x:=
 cS.recursion x fun x IH↦ind x (fun _ _ h↦IH _ (.aw h))
def sC{motive:aj.{u}→Sort*}(x)
  (ofSets:Π (s t:Se aj) [Sm s] [Sm t],
    (Π x∈s,motive x)→(Π x∈t,motive x)→motive (RP (RR s t) ⟨⟩)):
  motive x:=
 cast (by simp)<| lI (motive:=fun x↦motive (RP (RR (aj.aB .left x) (aj.aB .right x)) ⟨⟩)) x
  fun x IH↦ofSets _ _
   (fun y hy↦cast (by simp) (IH left y hy)) (fun y hy↦cast (by simp) (IH right y hy))
instance:Zero aj:=⟨(RP (fun _↦∅) ⟨⟩)⟩
@[simp] lemma H7(p:aC):aB p 0=∅:=cC ..
instance:One aj:=⟨(RP (RR {0} (∅)) ⟨⟩)⟩
lemma Gw:(1:aj)=(RP (RR {0} (∅)) ⟨⟩):=rfl
@[simp] lemma Aa:(aj.aB .left 1)={0}:=bd ..
@[simp] lemma zD:(aj.aB .right 1)=∅:=a7 ..
instance:LE aj where
 le:=Sym2.GameAdd.recursion cS fun x y le↦
  (∀z (h:z∈(aj.aB .left x)),¬le y z (Sym2.GameAdd.snd_fst (.aw h)))∧
  (∀z (h:z∈(aj.aB .right y)),¬le z x (Sym2.GameAdd.fst_snd (.aw h)))
lemma aU{x y:aj}:
  x≤y↔(∀z∈(aj.aB .left x),(¬y≤z))∧(∀z∈(aj.aB .right y),(¬z≤x)):=
 propext_iff.1<| Sym2.GameAdd.recursion_eq ..
lemma fu{x y:aj}:
  (¬y≤x)↔(∃z∈(aj.aB .left y),x≤z)∨(∃z∈(aj.aB .right x),z≤y):=by
 simpa[not_and_or,-not_and]using aU.not
lemma Gx{x:aj}:x≤0↔∀y∈(aj.aB .left x),(¬0≤y):=by
 rw[aU];simp
lemma p8{x y z:aj}(h:x≤y)(h':z∈(aj.aB .left x)):(¬y≤z):=
 (aU.1 h).1 z h'
lemma oL{x y z:aj}(h:x≤y)(h':z∈(aj.aB .right y)):(¬z≤x):=
 (aU.1 h).2 z h'
lemma lJ{x y z:aj}(h:x≤z)(h':z∈(aj.aB .left y)):(¬y≤x):=
 fu.2<| PP ⟨z,h',h⟩
lemma gH{x y z:aj}(h:z≤y)(h':z∈(aj.aB .right x)):(¬y≤x):=
 fu.2<| PX ⟨z,h',h⟩
lemma BA{x:aj}:x≤x:=by
 rw[aU]
 constructor<;>intro y hy
 exacts [lJ BA hy,gH BA hy]
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
lemma ug{x y z:aj}(h₁:x≤y)(h₂:y≤z):x≤z:=by
 rw[aU]
 constructor<;>intro a ha Gy
 exacts [p8 h₁ ha (ug h₂ Gy),oL h₂ ha (ug Gy h₁)]
termination_by cS.cutExpand.wrap {x,y,z}
decreasing_by
 on_goal 1=>convert! Relation.cutExpand_add_single {y,z} (aK.aw ha)
 on_goal 2=>convert Relation.cutExpand_single_add (aK.aw ha) {x,y}
 all_goals simp[←Multiset.singleton_add,Fg,PG,WellFounded.wrap]
instance:Preorder aj where
 le_refl _:=BA
 le_trans x y z:=ug
lemma sD{x y:aj}(h:y∈(aj.aB .left x)):(¬x≤y):=
 lJ AE h
lemma vF{x y:aj}(h:y∈(aj.aB .right x)):(¬y≤x):=
 gH AE h
lemma rk{x y:aj}
  (hx:∀z∈(aj.aB .right y),(¬z≤x))(hl:∀z∈(aj.aB .left x),∃w∈(aj.aB .left y),z≤w):x≤y:=by
 refine aU.2 ⟨fun z hz↦ ?_,hx⟩
 obtain⟨w,hw,Gz⟩:=hl z hz
 exact mt Gz.trans' (sD hw)
lemma rJ{x y:aj}
  (hx:∀z∈(aj.aB .left y),(¬x≤z))(hr:∀z∈(aj.aB .right x),∃w∈(aj.aB .right y),w≤z):y≤x:=by
 refine aU.2 ⟨hx,fun z hz↦ ?_⟩
 obtain⟨w,hw,Gz⟩:=hr z hz
 exact mt Gz.trans (vF hw)
lemma xr{x y:aj}
  (Fc:∀a∈(aj.aB .left x),(¬y≤a))(Fd:∀a∈(aj.aB .right x),(¬a≤y))
  (Fe:∀b∈(aj.aB .left y),(¬x≤b))(Ff:∀b∈(aj.aB .right y),(¬b≤x)):(AB (· ≤·) x y):=by
 constructor<;>refine aU.2 ⟨?_, ?_⟩<;>assumption
lemma xt{x y:aj}
  (Fc:∀a∈(aj.aB .left x),∃b∈(aj.aB .left y),a≤b)(Fd:∀a∈(aj.aB .right x),∃b∈(aj.aB .right y),b≤a)
  (Fe:∀b∈(aj.aB .left y),∃a∈(aj.aB .left x),b≤a)(Ff:∀b∈(aj.aB .right y),∃a∈(aj.aB .right x),a≤b):(AB (· ≤·) x y):=by
 apply xr<;>simp+contextual [Fc,Fe,Fd,Ff,fu]
lemma zE{x y:aj}
  (Fc:∀a∈(aj.aB .left x),∃b∈(aj.aB .left y),(AB (· ≤·) a b))(Fd:∀a∈(aj.aB .right x),∃b∈(aj.aB .right y),(AB (· ≤·) a b))
  (Fe:∀b∈(aj.aB .left y),∃a∈(aj.aB .left x),(AB (· ≤·) a b))(Ff:∀b∈(aj.aB .right y),∃a∈(aj.aB .right x),(AB (· ≤·) a b)):(AB (· ≤·) x y):=by
 apply xt<;>grind [AB]
@[simp]
protected theorem zero_lt_one:(0:aj)<1:=by
 rw[lt_iff_le_not_ge,aU,aU]
 simp
instance:ZeroLEOneClass aj where
 zero_le_one:=aj.zero_lt_one.le
def x5(x:aj):aj:=
 (RP (RR (PE fun y:(aj.aB .right x)↦x5 y.1) (PE fun y:(aj.aB .left x)↦x5 y.1)) ⟨⟩)
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
instance:Neg aj where
 neg:=x5
lemma uh(s t:Se aj)[Sm s][Sm t]:
  -(RP (RR s t) ⟨⟩)=(RP (RR (Neg.neg '' t) (Neg.neg '' s)) ⟨⟩):=by
 change x5 _=_
 rw[x5]
 simp[Neg.neg,Set.ext_iff]
instance:InvolutiveNeg aj where
 neg_neg x:=by
  induction x using sC with | ofSets s t ihs iht
  rw[uh,uh]
  simp[Set.ext_iff]
  grind
@[simp]
lemma xu(s t:Se aj)[Sm s][Sm t]:-(RP (RR s t) ⟨⟩)=(RP (RR (-t) (-s)) ⟨⟩):=by
 simp_rw[uh,Set.image_neg_eq_neg]
lemma Cf(st:aC→Se aj)[Sm (st left)][Sm (st right)]:
  -(RP st ⟨⟩)=(RP (fun p↦-st (-p)) ⟨⟩):=by
 rw[c7,c7 fun _↦-_,xu]
 rfl
@[simp]
lemma Er(s:Se aj)[Sm s]:
  -(RP (fun _↦s) ⟨⟩)=(RP (fun _↦-s) ⟨⟩):=by
 simp[Cf]
instance:NegZeroClass aj where
 neg_zero:=by change -(RP (fun _↦∅) ⟨⟩:aj)=RP (fun _↦∅) ⟨⟩;simp
lemma H8(x:aj):-x=(RP (RR (-(aj.aB .right x)) (-(aj.aB .left x))) ⟨⟩):=by
 rw[←xu,sU]
lemma GA(x:aj):-x=(RP (fun p↦-x.aB (-p)) ⟨⟩):=by
 rw[H8,c7 (fun _↦-_)];rfl
@[simp]
lemma pL(p:aC)(x:aj):
  (-x).aB p=-x.aB (-p):=by
 rw[GA,cC]
lemma mQ{P:aj→Prop}{p:aC}{x:aj}:
  (∀y∈(-x).aB p,P y)↔(∀y∈x.aB (-p),P (-y)):=by
 simp
lemma y0{P:aj→Prop}{p:aC}{x:aj}:
  (∃y∈(-x).aB p,P y)↔(∃y∈x.aB (-p),P (-y)):=by
 simp
@[simp]
protected theorem neg_le_neg_iff {x y:aj}:-x≤-y↔y≤x:=by
 induction x,y using Sym2.GameAdd.recursion cS with | _ x y IH
 rw[aU,aU,and_comm,mQ,mQ]
 dsimp
 congr! 3 with z hz z hz
 ·rw[IH _ _ (Sym2.GameAdd.fst_snd (.aw hz))]
 ·rw[IH _ _ (Sym2.GameAdd.snd_fst (.aw hz))]
protected theorem neg_le {x y:aj}:-x≤y↔-y≤x:=by
 simpa using@aj.neg_le_neg_iff x (-y)
@[simp]
protected theorem neg_lt_neg_iff {x y:aj}:-x< -y↔y<x:=by
 simp[lt_iff_le_not_ge]
protected theorem neg_lt {x y:aj}:-x<y↔-y<x:=by
 simpa using@aj.neg_lt_neg_iff x (-y)
protected theorem lt_neg {x y:aj}:x< -y↔y< -x:=by
 simpa using@aj.neg_lt_neg_iff (-x) y
@[simp]
lemma sE{x y:aj}:(AB (· ≤·) (-x) (-y))↔(AB (· ≤·) x y):=by
 simp[AB,and_comm]
alias ⟨_,wD⟩:=sE
@[simp] lemma Cg{x:aj}:-x≤0↔0≤x:=by simpa using@aj.neg_le x 0
@[simp] lemma Hd{x:aj}:-x<0↔0<x:=by simpa using@aj.neg_lt x 0
@[simp] lemma vG{x:aj}:0< -x↔x<0:=by simpa using@aj.lt_neg 0 x
def ui(x y:aj):aj:=
 (RP (RR ((PE fun z:(aj.aB .left x)↦ui z y)∪(PE fun z:(aj.aB .left y)↦ui x z)) ((PE fun z:(aj.aB .right x)↦ui z y)∪(PE fun z:(aj.aB .right y)↦ui x z))) ⟨⟩)
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
instance:Add aj where
 add:=ui
lemma Fh(x y:aj):x+y=
  (RP (RR ((· +y)'' (aj.aB .left x)∪(x+·)'' (aj.aB .left y)) ((· +y)'' (aj.aB .right x)∪(x+·)'' (aj.aB .right y))) ⟨⟩):=by
 change ui _ _=_
 rw[ui]
 simp[HAdd.hAdd,Add.add,Set.ext_iff]
lemma BB(x y:aj):x+y=
  (RP (fun p↦(· +y)'' x.aB p∪(x+·)'' y.aB p) ⟨⟩):=by
 rw[Fh,c7 (fun _↦_∪_)]
lemma lW
  (oJ pg pe oK:Se aj)[Sm oJ][Sm pg][Sm pe][Sm oK]:
  (RP (RR oJ pg) ⟨⟩)+(RP (RR pe oK) ⟨⟩)=
    (RP (RR ((· +(RP (RR pe oK) ⟨⟩))'' oJ∪((RP (RR oJ pg) ⟨⟩)+·)'' pe) ((· +(RP (RR pe oK) ⟨⟩))'' pg∪((RP (RR oJ pg) ⟨⟩)+·)'' oK)) ⟨⟩):=by
 rw[Fh]
 simp
@[simp]
lemma e4(p:aC)(x y:aj):
  (x+y).aB p=(· +y)'' x.aB p∪(x+·)'' y.aB p:=by
 rw[BB,cC]
lemma fF{p:aC}{x y:aj}(h:x∈y.aB p)(z:aj):
  z+x∈(z+y).aB p:=by
 rw[e4];right;use x
lemma kj{p:aC}{x y:aj}(h:x∈y.aB p)(z:aj):
  x+z∈(y+z).aB p:=by
 rw[e4];left;use x
lemma dQ{p:aC}{P:aj→Prop}{x y:aj}:
  (∀a∈(x+y).aB p,P a)↔
    (∀a∈x.aB p,P (a+y))∧(∀b∈y.aB p,P (x+b)):=by
 rw[e4,Set.tl,Qz,Qz]
lemma y1{p:aC}{P:aj→Prop}{x y:aj}:
  (∃a∈(x+y).aB p,P a)↔
    (∃a∈x.aB p,P (a+y))∨(∃b∈y.aB p,P (x+b)):=by
 rw[e4,Set.tn,Rz,Rz]
@[simp]
lemma va{x y:aj}:x+y=0↔x=0∧y=0:=by
 constructor<;>simp_all[aj.ext_iff]
lemma x6(x:aj):x+0=x:=by
 induction x using lI with | ind x ih
 rw[BB,←ri x,Ce]
 simp[Set.image_congr (ih _)]
lemma uj(x y:aj):x+y=y+x:=by
 refine ext fun _=>Set.ext fun _=> ?_
 simp only[e4,mem_union,mem_image,or_comm]
 congr! 3<;>
 ·refine and_congr_right_iff.2 fun h↦ ?_
  rw[uj]
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
lemma xb(x y z:aj):x+y+z=x+(y+z):=by
 refine ext fun _=> ?_
 simp only[e4,Rb,QG,union_assoc]
 refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)<;>
 ·ext
  congr! 2
  rw[xb]
termination_by (x,y,z)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
instance:AddCommMonoid aj where
 add_zero:=by exact x6
 zero_add _:=by exact uj ..▸x6 _
 add_comm:=by exact uj
 add_assoc:=by exact xb
 nsmul:=nsmulRec
instance:SubNegMonoid aj where
 sub a b:=a+-b
 zsmul:=zsmulRec
@[simp]
lemma Es (p:aC)(x y:aj):
  (x-y).aB p=(· -y)'' x.aB p∪(x+·)'' (-y.aB (-p)):=by
 simp[P8]
lemma pM(p:aC)(n:Nat)(x:aj):
  ((n+1)•x).aB p=(n•x+·)'' x.aB p:=by
 induction n with
 | zero=>simp
 | succ n IH=>
  rw[succ_nsmul,e4,IH,union_eq_right]
  simp_rw[image_subset_iff,subset_def,mem_preimage,mem_image]
  refine fun y hy↦⟨y,hy, ?_⟩
  rw[succ_nsmul,Ri]
lemma uk{p:aC}{x y:aj}(h:x∈y.aB p)(z:aj):
  z-x∈(z-y).aB (-p):=by
 apply fF;simpa
lemma zq(x y:aj):-(x+y)=-x+-y:=by
 refine ext fun _=>Set.ext fun _=> ?_
 simp only[pL,e4,union_neg,mem_union,mem_neg,mem_image,exists_neg_mem]
 congr! 3<;>
 ·refine and_congr_right_iff.2 fun _↦ ?_
  rw[←neg_inj,zq,PY]
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
instance:SubtractionCommMonoid aj where
 neg_neg:=PY
 neg_add_rev x y:=by rw[zq,Fg]
 neg_eq_of_add:=by simp
 add_comm:=Fg
lemma vH(x:aj):x-x≤0:=by
 rw[Gx,Es]
 rintro _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
 ·exact gH (vH y) (uk hy y)
 ·apply gH (vH (-y))
  rw[mem_neg]at hy
  rw[sub_neg_eq_add]
  exact kj hy _
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
lemma mv(x:aj):(AB (· ≤·) (x-x) 0):=by
 rw[AB,←Cg,neg_sub,and_self]
 exact vH x
lemma p9(x:aj):(AB (· ≤·) (-x+x) 0):=by
 simpa[Fg,P8]using mv x
lemma tp{x y:aj}(h:x≤y)(z:aj):z+x≤z+y:=by
 induction x using cS.induction generalizing y z with | _ x Je
 induction y using cS.induction generalizing z with | _ y Lq
 induction z using aj.lI with | ind z MX
 rw[aU,e4,e4]
 refine⟨?_, ?_⟩<;>rintro a (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
 ·exact lJ (MX left a ha) (kj ha y)
 ·obtain(⟨b,hb,um⟩ | ⟨b,hb,um⟩):=fu.1 (p8 h ha)
  ·exact lJ (Je a (.aw ha) um z) (fF hb z)
  ·exact gH (Je b (.trans (.aw hb) (.aw ha)) um z)
    (fF hb z)
 ·exact gH (MX right a ha) (kj ha x)
 ·obtain(⟨b,hb,um⟩ | ⟨b,hb,um⟩):=fu.1 (oL h ha)
  ·exact lJ (Lq b (.trans (.aw hb) (.aw ha)) um z)
    (fF hb z)
  ·exact gH (Je b (.aw hb) um z) (fF hb z)
lemma x7{x y:aj}(h:x≤y)(z:aj):x+z≤y+z:=by
 simpa[Fg]using tp h z
instance:AddLeftMono aj:=⟨fun x _ _ h↦tp h x⟩
instance:AddRightMono aj:=⟨fun x _ _ h↦x7 h x⟩
instance:AddLeftReflectLE aj where
 le_of_add_le_add_left {x y} z h:=by
  rw[←PZ y,←PZ z]
  apply(QD (p9 x).ge y).trans
  rw[PG]
  apply(PV h (-x)).trans
  rw[←PG]
  exact QD (p9 x).le z
instance:AddRightReflectLE aj:=
 addRightReflectLE_of_addLeftReflectLE _
instance:AddLeftStrictMono aj where
 elim x y z h:=by
  apply lt_of_le_not_ge (PV h.le x)
  contrapose h
  exact(le_of_add_le_add_left h).not_gt
instance:AddRightStrictMono aj:=
 addRightStrictMono_of_addLeftStrictMono _
instance:AddLeftReflectLT aj where
 elim _:=by simp[lt_iff_le_not_ge]
instance:AddRightReflectLT aj:=
 addRightReflectLT_of_addLeftReflectLT _
lemma rE{a b:aj}(h₁:(AB (· ≤·) a b)){c d:aj}(h₂:(AB (· ≤·) c d)):(AB (· ≤·) (a+c) (b+d)):=
 ⟨L2 h₁.1 h₂.1,L2 h₁.2 h₂.2⟩
lemma vb{a b c:aj}(h:(AB (· ≤·) a b)):(AB (· ≤·) (c+a) (c+b)):=
 rE .rfl h
lemma Bd{a b:aj}(h₁:(AB (· ≤·) a b)){c d:aj}(h₂:(AB (· ≤·) c d)):(AB (· ≤·) (a-c) (b-d)):=
 rE h₁ (wD h₂)
lemma vI{n:Nat}{a b:aj}(h:(AB (· ≤·) a b)):(AB (· ≤·) (n•a) (n•b)):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[succ_nsmul,succ_nsmul]
  exact rE ih h
lemma zr{n:Int}{a b:aj}(h:(AB (· ≤·) a b)):(AB (· ≤·) (n•a) (n•b)):=by
 induction n using Int.negInduction with
 | nat n=>
  rw[natCast_zsmul,natCast_zsmul]
  exact vI h
 | neg ih n=>
  rw[neg_zsmul,neg_zsmul]
  exact wD (ih n)
instance:AddCommMonoidWithOne aj where
 natCast:=Nat.unaryCast
lemma nB:∀n:ℕ,(aj.aB .left n.succ)={(n:aj)}
 | 0=>by simp
 | n+1=>by
  rw[Nat.cast_succ,e4,nB]
  simp
@[simp]
lemma om(n:ℕ):(aj.aB .left (n+1))={(n:aj)}:=
 nB n
@[simp]
lemma wL:∀n:ℕ,(aj.aB .right n)=∅
 | 0=>by simp
 | n+1=>by
  rw[Nat.cast_succ,e4,wL]
  simp
instance:IntCast aj where
 intCast
 | .ofNat n=>n
 | .negSucc n=>-(n+1)
@[simp] lemma zs (n:ℕ):((n:ℤ):aj)=n:=rfl
@[simp] lemma intCast_ofNat (n:ℕ):((ofNat(n):ℤ):aj)=n:=rfl
@[simp] lemma intCast_negSucc(n:ℕ):(Int.negSucc n:aj)=-(n+1):=rfl
@[simp]
lemma intCast_neg(n:ℤ):((-n:ℤ):aj)=-(n:aj):=by
 cases n with
 | ofNat n=>
  cases n with
  | zero=>simp
  | succ n=>rfl
 | negSucc n=>exact(PY _).symm
lemma eT{n:ℤ}{x:aj}(hx:x∈(aj.aB .left n)):
  x=(n-1:ℤ):=by
 obtain⟨n,rfl | rfl⟩:=n.eq_nat_or_neg
 ·cases n
  ·simp at hx
  ·rw[zs,Nat.cast_succ,om]at hx
   simp_all
 ·simp at hx
lemma mR{n:ℤ}{x:aj}(hx:x∈(aj.aB .right n)):
  x=(n+1:ℤ):=by
 have:-x∈(aj.aB .left (-n:ℤ)):=by simpa
 rw[←neg_inj]
 simpa[←aj.intCast_neg,Fg,P8]using
  eT this
lemma ni{n:ℤ}{x:aj}(hx:x∈(aj.aB .left n)):
  ∃m:ℤ,m<n∧m=x:=by
 use n-1
 simp[eT hx]
lemma mS{n:ℤ}{x:aj}(hx:x∈(aj.aB .right n)):
  ∃m:ℤ,n< m∧m=x:=by
 use n+1
 simp[mR hx]
def rl(x y:aj):aj:=
 (RP (RR (PE fun a:((aj.aB .left x)×ˢ (aj.aB .left y)∪(aj.aB .right x)×ˢ (aj.aB .right y):)↦
   rl a.1.1 y+rl x a.1.2-rl a.1.1 a.1.2) (PE fun a:((aj.aB .left x)×ˢ (aj.aB .right y)∪(aj.aB .right x)×ˢ (aj.aB .left y):)↦
   rl a.1.1 y+rl x a.1.2-rl a.1.1 a.1.2)) ⟨⟩)
termination_by (x,y)
decreasing_by all_goals aesop (add 50% apply[PL,P5,aK.aw])
instance:Mul aj where
 mul:=rl
def aN(x y a b:aj):aj:=
 a*y+x*b-a*b
lemma Ac(x y:aj):x*y=
  (RP (RR ((fun a↦aN x y a.1 a.2)'' ((aj.aB .left x)×ˢ (aj.aB .left y)∪(aj.aB .right x)×ˢ (aj.aB .right y))) ((fun a↦aN x y a.1 a.2)'' ((aj.aB .left x)×ˢ (aj.aB .right y)∪(aj.aB .right x)×ˢ (aj.aB .left y)))) ⟨⟩):=by
 change rl _ _=_
 rw[rl]
 simp[aN,HMul.hMul,Mul.mul,Set.ext_iff]
lemma DN(x y:aj):x*y=
  (RP (fun p↦(fun a↦aN x y a.1 a.2)''
    ((aj.aB .left x)×ˢ y.aB p∪(aj.aB .right x)×ˢ y.aB (-p))) ⟨⟩):=by
 rw[Ac,c7 (fun _↦_ '' _)];rfl
lemma sF(oJ pg pe oK:Se aj)[Sm oJ][Sm pg][Sm pe][Sm oK]:
  (RP (RR oJ pg) ⟨⟩)*(RP (RR pe oK) ⟨⟩)=
    (RP (RR ((fun a↦aN (RP (RR oJ pg) ⟨⟩) (RP (RR pe oK) ⟨⟩) a.1 a.2)'' (oJ×ˢ pe∪pg×ˢ oK)) ((fun a↦aN (RP (RR oJ pg) ⟨⟩) (RP (RR pe oK) ⟨⟩) a.1 a.2)'' (oJ×ˢ oK∪pg×ˢ pe))) ⟨⟩):=by
 rw[Ac]
 simp
@[simp]
lemma pN(p:aC)(x y:aj):
  (x*y).aB p=(fun a↦aN x y a.1 a.2)''
    ((aj.aB .left x)×ˢ y.aB p∪(aj.aB .right x)×ˢ y.aB (-p)):=by
 rw[DN,cC]
@[simp]
lemma EV(p:aC)(x y a b:aj):
  (aN x y a b).aB p=(a*y+x*b-a*b).aB p:=
 rfl
lemma oo{px py:aC}{x y a b:aj}
  (h₁:a∈x.aB px)(h₂:b∈y.aB py):aN x y a b∈(x*y).aB (px*py):=by
 rw[pN];use (a,b);cases px<;>cases py<;>simp_all
lemma b9{p:aC}{P:aj→Prop}{x y:aj}:
  (∀a∈(x*y).aB p,P a)↔
    (∀p',∀a∈x.aB p',∀b∈y.aB (p'*p),P (aN x y a b)):=by
 rw[pN,Qz,tl]
 simp
 grind only
lemma tq{p:aC}{P:aj→Prop}{x y:aj}:
  (∃a∈(x*y).aB p,P a)↔
    (∃p',∃a∈x.aB p',∃b∈y.aB (p'*p),P (aN x y a b)):=by
 rw[pN,Rz,tn]
 simp
 grind only
lemma y2(x:aj):0*x=0:=by
 refine ext fun p=> ?_;cases p<;>simp
lemma Ch(x:aj):1*x=x:=by
 induction x using lI with | ind x ih
 rw[Ac]
 simp[aN,Set.singleton_prod,QG,y2,Set.image_congr (ih _)]
lemma uo(x y:aj):x*y=y*x:=by
 induction x using lI generalizing y with | ind x Je
 induction y using lI with | ind y Lq
 rw[Ac x y,Ac y x,z9]
 simp_rw[Rb,
  ←Set.image_swap_prod (x.aB _) (y.aB _),
  QG,Set.union_comm (_ '' aj.aB left _×ˢ _) (_ '' aj.aB right _×ˢ _),
  Prod.fst_swap,Prod.snd_swap]
 constructor<;>refine congrArg₂ (α:=Se aj) (· ∪·) ?_ ?_<;>apply Set.image_congr<;>
 ·simp_rw[Prod.forall,Set.mem_prod,and_imp,aN]
  intro a b ha hb
  rw[Je _ _ ha,Je _ _ ha,Lq _ _ hb]
  ac_rfl
instance:CommMagma aj where
 mul_comm:=uo
instance:MulZeroClass aj where
 zero_mul:=y2
 mul_zero x:=uo ..▸y2 x
instance:MulZeroOneClass aj where
 one_mul:=Ch
 mul_one x:=uo ..▸Ch x
lemma rK(x y a b:aj):aN x y a b=aN y x b a:=by
 simp[aN,Fg,H4]
lemma vJ(x y:aj):-x*y=-(x*y):=by
 refine ext fun _=>Set.ext fun _=> ?_
 simp only[pN,pL,mem_image,mem_union,mem_prod,mem_neg,Prod.exists]
 rw[←(Equiv.neg _).exists_congr_right]
 dsimp only[aC.rH,aC.pJ]
 simp only[Equiv.neg_apply,PY,aN,or_comm]
 congr! 4
 rw[and_congr_right_iff]
 rintro(⟨_,_⟩ | ⟨_,_⟩)
 all_goals
  rw[←neg_inj,vJ,vJ,vJ]
  simp[P8,Fg]
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,aj.aK.aw,aj.aK.trans,Su])
instance:HasDistribNeg aj where
 neg_mul:=vJ
 mul_neg _ _:=by rw[H4,vJ,H4]
lemma xv(x y a b:aj):aN (-x) y a b=-aN x y (-a) b:=by
 simp[aN,sub_eq_neg_add,Fg]
lemma wM(x y a b:aj):aN x (-y) a b=-aN x y a (-b):=by
 simp[aN,sub_eq_neg_add,Fg]
lemma AY(x y a b:aj):aN (-x) (-y) a b=aN x y (-a) (-b):=by
 simp[aN,sub_eq_neg_add,Fg]
@[simp]
lemma q4(x y a:aj):aN x y 0 a=x*a:=by
 simp[aN]
@[simp]
lemma qg(x y a:aj):aN x y a 0=a*y:=by
 simp[aN]
inductive qh (lr:aC→Type u):aC→Type u
 | zero:qh lr left
 | mk (p₁ x8):(lr (-(p₁*x8)))→qh lr p₁→qh lr x8
def qh.Fi{x:aj}
  (IH:∀p,Shrink {y∈x.aB p | 0<y}→aj)(b:aC):
  qh (fun p↦Shrink {y∈x.aB p | 0<y}) b→aj
 | zero=>0
 | mk _ _ i j=>(1+((QV _).symm i-x)*Fi IH _ j)*IH _ i
def sG(x:aj.{u}):aj.{u}:=
 let IH (p):Shrink {y∈x.aB p | 0<y}→aj:=
  fun x↦sG (Subtype.val<| (QV _).symm x)
 (RP (RR (.range (qh.Fi IH left)) (.range (qh.Fi IH right))) ⟨⟩)
termination_by x
decreasing_by exact .aw ((QV _).symm x).2.1
abbrev qh.Ad (x:aj) (b:aC)
  (i:qh (fun p↦Shrink {y∈x.aB p | 0<y}) b):aj:=
 i.Fi (fun _↦sG∘Subtype.val∘(QV _).symm) b
instance:Inv aj where
 inv x:=by classical exact if 0<x then sG x else if x<0 then -sG (-x)else 0
instance:Div aj where
 div x y:=x*y⁻¹
open Classical in
lemma vK{x:aj}:
  x⁻¹=if 0<x then sG x else if x<0 then -sG (-x)else 0:=
 rfl
lemma y3{x:aj.{u}}(hx:0<x):
  x⁻¹=(RP (RR (.range (qh.Ad x left)) (.range (qh.Ad x right))) ⟨⟩):=by
 rw[vK,if_pos hx,sG]
 rfl
lemma Ae{x:aj.{u}}(hx:0<x):
  x⁻¹=(RP (fun p↦ .range (qh.Ad x p)) ⟨⟩):=by
 rw[y3 hx,c7 fun _↦PE _]
protected theorem div_eq_mul_inv (x y:aj):x/y=x*y⁻¹:=rfl
lemma lX{x:aj}(h:(AB (· ≤·) x 0)):x⁻¹=0:=by
 simp[vK,h.not_lt,h.not_gt]
@[simp] protected theorem inv_zero:(0:aj)⁻¹=0:=lX .rfl
@[simp] protected theorem zero_div (x:aj):0/x=0:=zero_mul _
@[simp]
protected theorem KY (x:aj):(-x)⁻¹=-x⁻¹:=by
 rw[vK,vK]
 obtain h | h | h | h:=lt_or_antisymmRel_or_gt_or_incompRel x 0
 repeat
  simp[h,h.asymm]
  simp[h.not_lt,h.not_gt]
def mT (x y a:aj):aj:=
 (1+(y-x)*a)/y
lemma uq{x y a:aj}(hy:0<y):
  mT x y a=(1+(y-x)*a)*sG y:=by
 rw[mT,aj.div_eq_mul_inv,vK,if_pos hy]
lemma kk{x:aj}(hx:0<x):0∈(aj.aB .left (x⁻¹)):=by
 rw[y3 hx,bd]
 exact⟨qh.zero,rfl⟩
lemma ew{x y a:aj}{p₁ x8}(hx:0<x)(hy:0<y)
  (oD:y∈x.aB (-(p₁*x8)))(ha:a∈x⁻¹.aB p₁):
  mT x y a∈x⁻¹.aB x8:=by
 rw[Ae hx,cC]at*
 obtain⟨i,rfl⟩:=ha
 use qh.mk _ _ (QV _ ⟨_,(by simpa[mul_left_comm x8]),hy⟩) i
 simp[qh.Ad,qh.Fi,uq hy]
lemma GB{x:aj.{u}}(hx:0<x)
  {P:∀p,∀y∈x⁻¹.aB p,Prop}
  (zero:P left 0 (kk hx))
  (mk:∀p₁ x8,∀y (hy:0<y) (oD:y∈x.aB (-(p₁*x8))),∀a (ha:a∈x⁻¹.aB p₁),
    P p₁ a ha→P x8 _ (uq hy▸ew hx hy oD ha)):
  (∀p y (hy:y∈x⁻¹.aB p),P p y hy):=by
 suffices∀p:aC,∀i,P p (qh.Ad x p i) (by cases p<;>simp[y3 hx]) by
  intro p y hy
  rw[Ae hx,cC]at hy
  obtain⟨i,rfl⟩:=hy
  simpa using this p i
 intro b i
 induction i
 ·simpa
 ·apply mk
  ·exact((QV {y∈_ | 0<y}).symm _).2.2
  ·exact((QV {y∈_ | 0<y}).symm _).2.1
  ·assumption
lemma C3{x:aj}(hx:0<x)
  {P:∀p,∀y∈x⁻¹.aB p,Prop}
  (zero:P left 0 (kk hx))
  (mk:∀p₁ x8,∀y (hy:0<y) (oD:y∈x.aB (-(p₁*x8))),∀a (ha:a∈x⁻¹.aB p₁),
    P p₁ a ha→P x8 _ (ew hx hy oD ha)):
  (∀p y (hy:y∈x⁻¹.aB p),P p y hy):=by
 apply GB hx zero
 convert mk using 8 with _ _ _ ha
 simp_rw[uq ha]
instance:RatCast aj where
 ratCast q:=q.num/q.den
lemma vL(q:ℚ):(q:aj)=q.num/q.den:=rfl
@[simp] lemma GC:((0:ℚ):aj)=0:=by simp[vL]
end aj
end
open _root_ renaming aj.aB->RS,aj.aK.trans->RX,aj.aK.aw->R2
namespace aj
class inductive ak:aj→Prop where
 | mk {x:aj}:(∀y∈(RS .left x),∀z∈(RS .right x),y<z)→(∀p,∀y∈x.aB p,ak y)→ak x
lemma gI{x:aj}:ak x↔
  (∀y∈(RS .left x),∀z∈(RS .right x),y<z)∧(∀p,∀y∈x.aB p,ak y):=
 ⟨fun | .mk h h'=>⟨h,h'⟩,fun h=> .mk h.1 h.2⟩
namespace ak
variable{x y z:aj}
lemma fD[h:ak x](hy:y∈(RS .left x))(hz:z∈(RS .right x)):y<z:=
 (gI.1 h).1 y hy z hz
protected theorem aw {p:aC} [h:ak x] (hy:y∈x.aB p):ak y:=
 (gI.1 h).2 p y hy
protected theorem zt [ak x] (h:aK y x):ak y:=by
 induction x using aj.lI generalizing ‹x.ak›with | ind x ih
 obtain⟨p,z,hz,hy⟩:=kW.1 h
 obtain rfl | hy:=df.1 hy
 ·exact .aw hz
 ·exact@ih p z hz (.aw hz) hy
protected theorem mP [ak x] (h:c8 y x):ak y:=by
 obtain rfl | hy:=df.1 h
 ·assumption
 ·exact .zt hy
@[simp]
protected instance zero:ak 0:=by
 rw[gI];simp
@[simp]
protected instance one:ak 1:=by
 rw[gI];simp
protected instance KZ (x:Subtype ak):ak x.1:=x.2
protected instance aB {x:aj} [ak x] {p:aC} (y:x.aB p):ak y:=
 .aw y.2
protected theorem rm {x y:aj} [ak x] [ak y]:¬x≤y→y≤x:=by
 rw[fu,aU]
 rintro(⟨z,hz,h⟩ | ⟨z,hz,h⟩)<;>constructor<;>intro a ha h'
 ·have:=aj.ak.aw hz;have:=aj.ak.aw ha
  exact p8 h' hz (ak.rm (p8 h ha))
 ·exact(fD hz ha).not_ge (h'.trans h)
 ·exact(fD ha hz).not_ge (h.trans h')
 ·have:=aj.ak.aw hz;have:=aj.ak.aw ha
  exact oL h' hz (ak.rm (oL h ha))
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
protected theorem le_total (x y:aj) [ak x] [ak y]:x≤y∨y≤x:=by
 rw[or_iff_not_imp_left]
 exact ak.rm
protected theorem lt_of_not_ge [ak x] [ak y] (h:¬x≤y):y<x:=
 (ak.rm h).lt_of_not_ge h
@[simp]
protected theorem not_le [ak x] [ak y]:¬x≤y↔y<x:=
 ⟨ak.lt_of_not_ge,Qq⟩
@[simp]
protected theorem not_lt [ak x] [ak y]:¬x<y↔y≤x:=
 not_iff_comm.1 ak.not_le
protected theorem lt_or_ge (x y:aj) [ak x] [ak y]:x<y∨y≤x:=by
 rw[←ak.not_lt]
 exact em _
lemma oM(x y:aj)[ak x][ak y]:x<y∨(AB (· ≤·) x y)∨y<x:=by
 simp_rw[←ak.not_le];tauto
lemma c1[ak x](h:y∈(RS .left x)):y<x:=by
 have:=aj.ak.aw h;simpa using sD h
lemma cF[ak x](h:y∈(RS .right x)):x<y:=by
 have:=aj.ak.aw h;simpa using vF h
protected instance neg (x:aj) [ak x]:ak (-x):=by
 refine mk (fun y hy z hz↦ ?_) ?_
 ·rw[←aj.neg_lt_neg_iff]
  apply@fD x<;>simp_all
 ·simp_rw[mQ]
  intro p y hy
  have:=aj.ak.aw hy
  simpa using ak.neg y
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
@[simp]
lemma K0{x:aj}:ak (-x)↔ak x:=
 ⟨fun _↦by simpa using ak.neg (-x),fun _↦ak.neg x⟩
protected instance add (x y:aj) [ak x] [ak y]:ak (x+y):=by
 apply mk<;>simp only[e4,Set.mem_union,Set.mem_image]
 ·rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ (⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  any_goals simpa using fD ha hb
  all_goals
   trans x+y
   ·simpa using c1 ha
   ·simpa using cF hb
 ·rintro p _ (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
  all_goals (try have:=aj.ak.aw hz);exact ak.add ..
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
protected instance sub (x y:aj) [ak x] [ak y]:ak (x-y):=
 .add ..
protected instance nsmul (n:ℕ) (x:aj) [ak x]:ak (n•x):=by
 induction n with
 | zero=>simp
 | succ n=>rw[succ_nsmul];infer_instance
protected instance zsmul (n:ℤ) (x:aj) [ak x]:ak (n•x):=by
 induction n using Int.negInduction with
 | nat n=>rw[natCast_zsmul];infer_instance
 | neg _ n=>rw[neg_zsmul];infer_instance
protected instance natCast (n:ℕ):ak n:=by
 simpa using ak.nsmul n 1
protected instance intCast:∀n:ℤ,ak n
 | .ofNat n=>inferInstanceAs (ak n)
 | .negSucc n=>inferInstanceAs (ak (-(n+1)))
end ak
class inductive Short:aj→Prop where
 | MY (x:aj):(∀p,(x.aB p).Finite)→(∀p,∀y∈x.aB p,Short y)→Short x
lemma rF{x:aj}:Short x↔∀p,(x.aB p).Finite∧∀y∈x.aB p,Short y:=
 ⟨fun | .MY _ h h'=>fun p=>⟨h p,h' p⟩,fun h=> .MY _ (fun p=>(h p).1) fun p=>(h p).2⟩
alias ⟨_,Short.mk⟩:=rF
namespace Short
variable{x y:aj}
lemma oN(p:aC)(x:aj)[h:Short x]:(x.aB p).Finite:=
 (rF.1 h p).1
instance(p:aC)(x:aj)[Short x]:Finite (x.aB p):=
 (Short.oN _ x).to_subtype
protected theorem aw [h:Short x] {p} (hy:y∈x.aB p):Short y:=
 (rF.1 h p).2 y hy
lemma qT (x:aj)[Short x]:{y | aK y x}.Finite:=by
 induction x using aj.lI generalizing ‹x.Short›with | ind x ih
 convert Set.finite_iUnion fun p=>(oN p x).biUnion fun y hy↦
  (@ih p y hy (.aw hy)).insert y
 ext y
 rw[Set.mem_ofPred_eq,kW]
 simp[df]
lemma _root_.aj.gJ{x:aj}:
  Short x↔{y | aK y x}.Finite:=by
 refine⟨@qT x,fun h↦mk fun p↦⟨?_, ?_⟩⟩
 on_goal 1=>refine h.subset fun y hy↦ ?_
 on_goal 2=>refine fun y hy↦gJ.2<| h.subset fun z hz↦ ?_
 all_goals (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
@[simp]
protected instance zero:Short 0:=by
 rw[rF];simp
@[simp]
protected instance one:Short 1:=by
 rw[rF];simp
protected instance neg (x:aj) [Short x]:Short (-x):=by
 refine mk fun p↦⟨?_, ?_⟩
 ·simpa[←Set.image_neg_eq_neg]using(oN _ x).image _
 ·rw[mQ]
  intro y hy
  simpa using(Short.aw hy).neg
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
protected instance add (x y:aj) [Short x] [Short y]:Short (x+y):=by
 refine mk fun p↦⟨?_, ?_⟩
 ·simpa using⟨(oN _ x).image _,(oN _ y).image _⟩
 ·rw[dQ]
  constructor
  all_goals intro z hz;(try have:=aj.Short.aw hz);exact Short.add ..
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
protected instance natCast:∀n:ℕ,Short n
 | 0=>inferInstanceAs (Short 0)
 | n+1=>have:=Short.natCast n;inferInstanceAs (Short (n+1))
protected instance intCast:∀n:ℤ,Short n
 | .ofNat n=>inferInstanceAs (Short n)
 | .negSucc n=>inferInstanceAs (Short (-(n+1)))
end Short
end aj
open _root_ renaming aj.ak.aw->RT
section
open aj Set Pointwise
def cO:Type (u+1):=
 Antisymmetrization aj (· ≤·)
namespace cO
def mk(x:aj):cO:=Quotient.mk _ x
lemma bR{x y:aj}:mk x=mk y↔(AB (· ≤·) x y):=Quotient.eq
alias ⟨_,kQ⟩:=bR
def out(x:cO):aj:=Quotient.out x
@[simp] lemma out_eq(x:cO):mk x.out=x:=Quotient.out_eq x
lemma BC (x:aj):(AB (· ≤·) ((mk x).out) x):=Quotient.mk_out (s:=AntisymmRel.setoid ..) x
lemma BD(x:aj):(AB (· ≤·) x ((mk x).out)):=(BC x).symm
instance:aJ cO.{u} fun _↦True where
 ofSets st _:=mk (RP (fun p↦out '' (st p)) ⟨⟩)
lemma jR{st:aC→Se cO.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]:
  (RP st ⟨⟩)=mk (RP (fun p↦out '' st p) ⟨⟩):=
 rfl
lemma mw(st:aC→Se aj.{u})[Sm.{u} (st left)][Sm.{u} (st right)]:
  mk (RP st ⟨⟩)=(RP (fun p↦mk '' st p) ⟨⟩):=by
 refine kQ<| aj.zE ?_ ?_ ?_ ?_<;>
  simpa using fun a ha↦⟨a,ha,BD a⟩
@[simp]
lemma oq(s t:Se aj.{u})[Sm.{u} s][Sm.{u} t]:
  mk (RP (RR s t) ⟨⟩)=(RP (RR (mk '' s) (mk '' t)) ⟨⟩):=by
 rw[mw]
 simp_rw[aC.B9]
instance:Zero cO:=⟨mk 0⟩
instance:One cO:=⟨mk 1⟩
instance:Add cO:=⟨Quotient.map₂ (· +·) @rE⟩
instance:Neg cO:=⟨Quotient.map (-·) @wD⟩
instance:Sub cO:=⟨Quotient.map₂ (· -·) @Bd⟩
instance:PartialOrder cO:=inferInstanceAs (PartialOrder (Antisymmetrization ..))
instance:NSMul cO:=⟨fun n=>Quotient.map (n•·) (@vI n)⟩
instance:ZSMul cO:=⟨fun n=>Quotient.map (n•·) (@zr n)⟩
instance:NatCast cO:=⟨fun n=>mk n⟩
instance:IntCast cO:=⟨fun n=>mk n⟩
instance:AddCommGroupWithOne cO where
 zero_add:=by rintro⟨x⟩;exact congr(mk $(PZ _))
 add_zero:=by rintro⟨x⟩;exact congr(mk $(PH _))
 add_comm:=by rintro⟨x⟩ ⟨y⟩;exact congr(mk $(Fg _ _))
 add_assoc:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact congr(mk $(PG _ _ _))
 neg_add_cancel:=by rintro⟨a⟩;exact kQ (p9 _)
 nsmul_zero:=by rintro⟨a⟩;rfl
 nsmul_succ:=by rintro n ⟨a⟩;rfl
 zsmul_zero':=by rintro⟨a⟩;rfl
 zsmul_succ':=by rintro n ⟨a⟩;rfl
 zsmul_neg':=by rintro n ⟨a⟩;rfl
 sub_eq_add_neg:=by rintro⟨a⟩ ⟨b⟩;rfl
instance:IsOrderedAddMonoid cO where
 add_le_add_left:=by rintro⟨a⟩ ⟨b⟩ h ⟨c⟩;exact QD (α:=aj) h _
@[simp] lemma ur:mk 0=0:=rfl
@[simp] lemma mk_one:mk 1=1:=rfl
@[simp] lemma eL(x y:aj):mk (x+y)=mk x+mk y:=rfl
@[simp] lemma C4(x:aj):mk (-x)=-mk x:=rfl
@[simp] lemma lL(x y:aj):mk (x-y)=mk x-mk y:=rfl
@[simp] lemma rL(n:Nat)(x:aj):mk (n•x)=n•mk x:=rfl
@[simp] lemma Fj(n:Int)(x:aj):mk (n•x)=n•mk x:=rfl
lemma oO(x y a b:aj):
  mk (aN x y a b)=mk (a*y)+mk (x*b)-mk (a*b):=
 rfl
@[simp] lemma mk_le_mk{x y:aj}:mk x≤ mk y↔x≤y:= .rfl
@[simp] lemma mk_lt_mk{x y:aj}:mk x< mk y↔x<y:= .rfl
@[simp] lemma He{x y:aj}:(IncompRel (· ≤·) (mk x) (mk y))↔(IncompRel (· ≤·) x y):= .rfl
@[simp]
lemma C5(n:Nat):mk n=n:=rfl
@[simp]
lemma C6(n:ℤ):mk n=n:=rfl
instance:ZeroLEOneClass cO where
 zero_le_one:=zero_le_one (α:=aj)
instance:NeZero (1:cO) where
 out:=by apply ne_of_gt;exact aj.zero_lt_one
instance:CharZero cO:=AddMonoidWithOne.toCharZero
lemma nY(x y z:aj):mk (x*(y+z))=mk (x*y)+mk (x*z):=by
 rw[←eL,BB (x*y),DN]
 simp only[e4,pN,prod_union,union_assoc,QG,Rb,mw]
 congr! 2
 ext p
 nth_rewrite 2 [union_left_comm]
 congrm _∈(?_∪(?_∪(?_∪ ?_)):Se _)
 all_goals
  ext
  simp only[aN,lL,eL,mem_image,mem_prod,and_assoc,Prod.exists,
   exists_and_left,exists_exists_and_eq_and]
  iterate 2 (congr! 2;rw[and_congr_right_iff];intros)
  congr! 1
  rw[nY,nY,nY]
  abel
termination_by (x,y,z)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
lemma xw(x y z:aj):mk (x*(y-z))=mk (x*y)-mk (x*z):=by
 simpa[P8]using nY x y (-z)
lemma xx(x y z:aj):mk ((x+y)*z)=mk (x*z)+mk (y*z):=by
 rw[H4,nY,H4,H4 z]
lemma C7(x y z:aj):mk ((x-y)*z)=mk (x*z)-mk (y*z):=by
 simpa[P8]using xx x (-y) z
lemma BE(x y z:aj):mk (x*y*z)=mk (x*(y*z)):=by
 induction x using aj.sC generalizing y z with | ofSets xL xR Lr Lu
 induction y using aj.sC generalizing z with | ofSets yL yR Lv Lw
 induction z using aj.sC with | ofSets zL zR Lx Ly
 simp_rw[sF,oq,Rb,QG,oO,
  ←Rb,←sF,
  Set.prod_image_left,Set.prod_image_right,Set.union_prod,Set.prod_union,
  ←Equiv.prod_assoc_image,←Rb,QG,Equiv.prodAssoc_apply]
 have e1:(xL×ˢ yL)×ˢ zL∪(xR×ˢ yR)×ˢ zL∪((xL×ˢ yR)×ˢ zR∪(xR×ˢ yL)×ˢ zR)=
   (xL×ˢ yL)×ˢ zL∪(xL×ˢ yR)×ˢ zR∪((xR×ˢ yL)×ˢ zR∪(xR×ˢ yR)×ˢ zL):=by
  ac_rfl
 have e2:(xL×ˢ yL)×ˢ zR∪(xR×ˢ yR)×ˢ zR∪((xL×ˢ yR)×ˢ zL∪(xR×ˢ yL)×ˢ zL)=
   (xL×ˢ yL)×ˢ zR∪(xL×ˢ yR)×ˢ zL∪((xR×ˢ yL)×ˢ zL∪(xR×ˢ yR)×ˢ zR):=by
  ac_rfl
 simp only[e1,e2]
 congrm (RP (RR ?_ ?_) ⟨⟩)<;>
 ·refine Set.image_congr fun⟨⟨x,y⟩,z⟩ Lz=> ?_
  obtain⟨hx,hy,hz⟩:(x∈xL∨x∈xR)∧(y∈yL∨y∈yR)∧(z∈zL∨z∈zR):=by
   simp only[mem_union,mem_prod]at Lz
   tauto
  simp only[aN,C7,xx,xw,nY,
   hx.elim (Lr x) (Lu x),hy.elim (Lv y) (Lw y),hz.elim (Lx z) (Ly z)]
  abel
lemma uu{st:aC→Se cO.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{x:cO.{u}}
  (h:x∈st .left):(¬(RP st ⟨⟩)≤x):=by
 rw[jR,←x.out_eq,mk_le_mk]
 apply sD
 rw[cC]
 exact Rc out h
lemma ts{st:aC→Se cO.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{x:cO.{u}}
  (h:x∈st .right):(¬x≤(RP st ⟨⟩)):=by
 rw[jR,←x.out_eq,mk_le_mk]
 apply vF
 rw[cC]
 exact Rc out h
lemma lM{ps pv:aC→Se cO.{u}}
  [Sm.{u} (ps .left)][Sm.{u} (ps .right)]
  [Sm.{u} (pv .left)][Sm.{u} (pv .right)]:
  (RP ps ⟨⟩)≤(RP pv ⟨⟩)↔(∀z∈ps .left,(¬(RP pv ⟨⟩)≤z))∧(∀z∈pv .right,(¬z≤(RP ps ⟨⟩))):=by
 apply aj.aU.trans
 simp_rw[cC,Qz]
 simp_rw[←cO.mk_le_mk,mw,QG,out_eq,image_id']
end cO
namespace aj
protected theorem le_sub_iff_add_le {x y z:aj}:x≤z-y↔x+y≤z:=
 @le_sub_iff_add_le cO _ _ _ (.mk x) (.mk y) (.mk z)
protected theorem sub_lt_iff_lt_add {x y z:aj}:x-z<y↔x<y+z:=
 @QT cO _ _ _ (.mk x) (.mk y) (.mk z)
protected theorem lt_sub_iff_add_lt {x y z:aj}:x<z-y↔x+y<z:=
 @Q0 cO _ _ _ (.mk x) (.mk y) (.mk z)
protected theorem sub_nonneg {x y:aj}:0≤x-y↔y≤x:=
 @sub_nonneg cO _ _ _ (.mk x) (.mk y)
protected theorem sub_nonpos {x y:aj}:x-y≤0↔x≤y:=
 @sub_nonpos cO _ _ _ (.mk x) (.mk y)
protected theorem sub_pos {x y:aj}:0<x-y↔y<x:=
 @PC cO _ _ _ (.mk x) (.mk y)
protected theorem sub_neg {x y:aj}:x-y<0↔x<y:=
 @sub_neg cO _ _ _ (.mk x) (.mk y)
lemma AZ(x y z:aj):(AB (· ≤·) (x*(y+z)) (x*y+x*z)):=
 cO.bR.1 (cO.nY x y z)
lemma A0(x y z:aj):(AB (· ≤·) ((x+y)*z) (x*z+y*z)):=
 cO.bR.1 (cO.xx x y z)
lemma fh(x y z:aj):(AB (· ≤·) (x*y*z) (x*(y*z))):=
 cO.bR.1 (cO.BE x y z)
@[simp]
lemma Af{m n:ℕ}:(m:aj)<n↔m<n:=by
 simp[←cO.mk_lt_mk]
lemma xy:St ((↑):ℕ→aj):=
 fun _ _ h↦Af.2 h
instance:CharZero aj where
 cast_injective:=xy.injective
@[simp]
lemma C8{m n:ℤ}:(m:aj)<n↔m<n:=by
 simp[←cO.mk_lt_mk]
lemma x9(m n:ℤ):(AB (· ≤·) ((m+n:ℤ):aj) (m+n)):=by
 simp[←cO.bR]
end aj
end
open _root_ renaming aj.sub_lt_iff_lt_add->R1,aj.lt_sub_iff_add_lt->R6,cO.mk->R7
section
open Order Set
def aa:Type _:=
 rq deriving Zero,One,Nontrivial,Inhabited,WellFoundedRelation
namespace aa
instance:PartialOrder aa:=inferInstanceAs (PartialOrder rq)
instance:SuccOrder aa:=inferInstanceAs (SuccOrder rq)
instance:OrderBot aa:=inferInstanceAs (OrderBot rq)
instance:NoMaxOrder aa:=inferInstanceAs (NoMaxOrder rq)
instance:IsBotZeroClass aa:=inferInstanceAs (IsBotZeroClass rq)
instance:NeZero (1:aa):=inferInstanceAs (NeZero (1:rq))
instance:We aa:=inferInstanceAs (We rq)
instance:ConditionallyCompleteLinearOrderBot aa:=
 inferInstanceAs (ConditionallyCompleteLinearOrderBot rq)
lemma lt_wf:@WellFounded aa (· <·):=Rk
def of:rq≃o aa:= .refl _
def val:aa≃o rq:= .refl _
@[simp] lemma K1: .symm aa.of=aa.val:=rfl
@[simp] lemma JH: .symm aa.val=aa.of:=rfl
@[simp] lemma b1(a):aa.of (aa.val a)=a:=rfl
@[simp] lemma b3(a):aa.val (aa.of a)=a:=rfl
lemma C9{a b}:aa.val a≤b↔a≤aa.of b:= .rfl
lemma uv{a b}:aa.val a<b↔a<aa.of b:= .rfl
lemma Da{a b}:aa.val a=b↔a=aa.of b:= .rfl
lemma Et{a b}:aa.of a=b↔a=aa.val b:= .rfl
@[simp] lemma Hh:(⊥:aa)=0:=rfl
@[simp] lemma CX:(⊥:WithTop aa)=0:=rfl
@[simp] lemma DO:aa.of 0=0:=rfl
@[simp] lemma ia:aa.val 0=0:=rfl
@[simp] lemma Db:aa.of 1=1:=rfl
@[simp] lemma ya:aa.val 1=1:=rfl
@[simp] lemma H9{a}:aa.of a=0↔a=0:= .rfl
@[simp] lemma Hi{a}:aa.val a=0↔a=0:= .rfl
@[simp] lemma LA{a}:0<aa.of a↔0<a:= .rfl
@[simp] lemma K2{a}:0<aa.val a↔0<a:= .rfl
@[simp] lemma Jf{a}:aa.of a=1↔a=1:= .rfl
@[simp] lemma Ia{a}:aa.val a=1↔a=1:= .rfl
@[simp] lemma Jg{a}:aa.of a≤1↔a≤1:= .rfl
@[simp] lemma Ib{a}:aa.val a≤1↔a≤1:= .rfl
@[simp] lemma Jh{a}:1<aa.of a↔1<a:= .rfl
@[simp] lemma Ic{a}:1<aa.val a↔1<a:= .rfl
@[simp]
lemma K3(a:rq):Order.succ (aa.of a)=aa.of (a+1):=
 rfl
lemma lt_one_iff{a:aa}:a<1↔a=0:=
 Order.lt_one_iff (α:=rq)
lemma le_one_iff{a:aa}:a≤1↔a=0∨a=1:=
 Order.le_one_iff (α:=rq)
@[simp]
lemma one_le_iff_ne_zero{a:aa}:1≤a↔a≠0:=
 Order.one_le_iff_ne_zero (α:=rq)
instance(a:aa.{u}):Sm.{u} (IR a):=Ordinal.small_Iio a
instance(a:aa.{u}):Sm.{u} (Set.Iic a):=Ordinal.small_Iic a
instance:IsEmpty (IR (0:aa)):=Set.isEmpty_Iio_zero (α:=rq)
instance:Unique (IR (1:aa)):=Ordinal.uniqueIioOne
@[simp]
lemma xA:
  (default:IR (1:aa))=⟨0,zero_lt_one' aa⟩:=
 rfl
lemma bddAbove_of_small(s:Se aa.{u})[hs:Sm.{u} s]:BddAbove s:=
 @Rn s hs
lemma le_iSup{ι:Type*}(f:ι→aa.{u})[Sm.{u} ι](i:ι):f i≤ iSup f:=
 Ordinal.le_iSup f i
lemma iSup_le_iff{ι:Type*}{f:ι→aa.{u}}{a:aa.{u}}[Sm.{u} ι]:
  ⨆i,f i≤a↔∀i,f i≤a:=
 Ordinal.iSup_le_iff
lemma lt_iSup_iff{ι:Type*}[Sm.{u} ι](f:ι→aa.{u}){x}:
  x<⨆i,f i↔∃i,x<f i:=
 Ordinal.lt_iSup_iff
lemma iSup_eq_zero_iff{ι:Type*}[Sm.{u} ι]{f:ι→aa.{u}}:
  ⨆i,f i=0↔∀i,f i=0:=
 Ordinal.iSup_eq_zero_iff
variable{a b c d a' b' c':aa.{u}}
def Ag(a b:aa.{u}):aa.{u}:=
 max (⨆x:IR a,succ (Ag x.1 b)) (⨆x:IR b,succ (Ag a x.1))
termination_by (a,b)
decreasing_by all_goals cases x;decreasing_tactic
instance:Add aa:=⟨Ag⟩
lemma uw(a b:aa):
  a+b=max (⨆x:IR a,succ (x.1+b)) (⨆x:IR b,succ (a+x.1)):=by
 change Ag ..=_
 rw[Ag]
 rfl
lemma lt_add_iff:a<b+c↔(∃b'<b,a≤b'+c)∨∃c'<c,a≤b+c':=by
 rw[uw]
 simp[aa.lt_iSup_iff]
lemma add_le_iff:b+c≤a↔(∀b'<b,b'+c<a)∧∀c'<c,b+c'<a:=by
 rw[←Qk,lt_add_iff]
 simp
instance:AddLeftStrictMono aa where
 elim _a _b _c h:=lt_add_iff.2 (.inr ⟨_,h,AE⟩)
instance:AddRightStrictMono aa where
 elim _a _b _c h:=lt_add_iff.2 (.inl ⟨_,h,AE⟩)
instance:AddLeftMono aa:=
 addLeftMono_of_addLeftStrictMono _
instance:AddRightMono aa:=
 addRightMono_of_addRightStrictMono _
lemma ux(a b:aa):a+b=b+a:=by
 rw[uw,uw,max_comm]
 congr with x<;>cases x<;>exact Lt _ (ux ..)
termination_by (a,b)
lemma uy(a:aa):a+0=a:=by
 rw[uw,ciSup_of_empty fun _:IR 0↦_,max_bot_right]
 convert iSup_succ a with x
 cases x
 exact uy _
termination_by a
lemma qi(f:aa.{u}→aa.{u})(h:Monotone f):
  ⨆x:IR (a+b),f x=max (⨆a':IR a,f (a'.1+b)) (⨆b':IR b,f (a+b'.1)):=by
 apply(max_le _ _).antisymm'
 ·rw[iSup_le_iff]
  rintro⟨i,hi⟩
  obtain⟨x,hx,hi⟩ | ⟨x,hx,hi⟩:=lt_add_iff.1 hi
  ·exact le_max_of_le_left ((h hi).trans<| le_iSup (fun x:IR a↦_) ⟨x,hx⟩)
  ·exact le_max_of_le_right ((h hi).trans<| le_iSup (fun x:IR b↦_) ⟨x,hx⟩)
 all_goals
  refine csSup_le_csSup' (bddAbove_of_small _) fun _↦ ?_
  aesop
lemma xc(a b c:aa):a+b+c=a+(b+c):=by
 rw[uw,uw a (b+c)]
 rw[qi (fun _↦succ _) (succ_mono.comp add_right_mono),
  qi (fun _↦succ _) (succ_mono.comp add_left_mono),max_assoc]
 congr with x<;>cases x<;>exact Lt _ (xc ..)
termination_by (a,b,c)
instance:AddCommMonoid aa where
 add_zero:=uy
 zero_add x:=by rw[ux,uy]
 add_comm:=ux
 add_assoc:=xc
 nsmul:=nsmulRec
instance:IsOrderedCancelAddMonoid aa where
 add_le_add_left _ _:=QD
 le_of_add_le_add_left a b c h:=by
  by_contra! h'
  exact h.not_gt (PW h' a)
lemma Ci:a≤b+a:=by simp
lemma uz:a≤a+b:=by simp
@[simp]
lemma va:a+b=0↔a=0∧b=0:=by
 refine⟨fun h↦ ?_, ?_⟩
 ·repeat rw[←le_zero_iff]
  exact⟨uz.trans_eq h,Ci.trans_eq h⟩
 ·simp+contextual
lemma tu(a:aa):succ a=a+1:=by
 rw[uw,ciSup_unique (s:=fun _:IR 1↦_),xA,PH,
  eq_comm,max_eq_right_iff,iSup_le_iff]
 rintro⟨i,hi⟩
 rwa[←tu,succ_le_succ_iff,succ_le_iff]
termination_by a
instance:SuccAddOrder aa:=⟨by exact tu⟩
@[simp] lemma rM(a:rq):of (a+1)=of a+1:=QQ _
@[simp] lemma f1(a:aa):val (a+1)=val a+1:=(QQ a).symm
instance:AddMonoidWithOne aa where
 natCast n:=of n
 natCast_succ n:=by simp
@[simp] lemma xB(n:ℕ):of n=n:=rfl
@[simp] lemma Hj(n:ℕ):val n=n:=rfl
@[simp] lemma DP{a:ℕ}{b:rq}:a≤of b↔a≤b:= .rfl
@[simp] lemma DQ{a:ℕ}{b:rq}:a<of b↔a<b:= .rfl
@[simp] lemma DR{a:ℕ}{b:rq}:a=of b↔a=b:= .rfl
@[simp] lemma Dc{a:ℕ}{b:aa}:a≤val b↔a≤b:= .rfl
@[simp] lemma Dd{a:ℕ}{b:aa}:a<val b↔a<b:= .rfl
@[simp] lemma De{a:ℕ}{b:aa}:a=val b↔a=b:= .rfl
@[simp] lemma DS{a:rq}{b:ℕ}:of a≤b↔a≤b:= .rfl
@[simp] lemma DT{a:rq}{b:ℕ}:of a<b↔a<b:= .rfl
@[simp] lemma DU{a:rq}{b:ℕ}:of a=b↔a=b:= .rfl
@[simp] lemma Df{a:aa}{b:ℕ}:val a≤b↔a≤b:= .rfl
@[simp] lemma Dg{a:aa}{b:ℕ}:val a<b↔a<b:= .rfl
@[simp] lemma Dh{a:aa}{b:ℕ}:val a=b↔a=b:= .rfl
lemma lt_omega0{o:aa}:o<of .omega0↔∃n:ℕ,o=n:=
 Q5
lemma natCast_lt_omega0(n:ℕ):n<of .omega0:=
 Ordinal.natCast_lt_omega0 n
instance:CharZero aa where
 cast_injective m n h:=by
  apply_fun val at h
  simpa using h
lemma yb(a b:rq):a+b≤val (of a+of b):=by
 induction b using Ordinal.limitRecOn with
 | zero=>simp
 | add_one c IH=>simpa[←PG]using QD IH 1
 | limit c hc IH=>
  rw[(QX a).apply_of_isSuccLimit hc,Ordinal.iSup_le_iff]
  rintro⟨i,hi⟩
  exact(IH i hi).trans (PV hi.le (of a))
lemma zu(a b:aa):of (a.val+b.val)≤a+b:=
 yb ..
def y4(a b:aa.{u}):aa.{u}:=
 sInf {c | ∀a'<a,∀b'<b,y4 a' b+y4 a b'<c+y4 a' b'}
termination_by (a,b)
instance:Mul aa:=⟨y4⟩
lemma mul_def(a b:aa):
  a*b=sInf {c | ∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b'}:=by
 change y4 ..=_
 rw[y4]
 rfl
lemma zF(a b:aa.{u}):
  {c:aa.{u} | ∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b'}.Nonempty:=by
 obtain⟨c,hc⟩:BddAbove ((fun x↦x.1*b+a*x.2)'' IR a×ˢ IR b):=
  bddAbove_of_small _
 exact⟨_,fun x hx y hy↦
  (lt_succ_of_le<| hc<| Rc _<| Set.mk_mem_prod hx hy).trans_le uz⟩
lemma kY(ha:a'<a)(hb:b'<b):a'*b+a*b'<a*b+a'*b':=by
 rw[mul_def a b]
 exact csInf_mem (zF a b) a' ha b' hb
lemma xC (ha:a'≤a)(hb:b'≤b):a'*b+a*b'≤a*b+a'*b':=by
 obtain rfl | ha:=ha.eq_or_lt;·rfl
 obtain rfl | hb:=hb.eq_or_lt;·rw[Fg]
 exact(kY ha hb).le
lemma lt_mul_iff:c<a*b↔∃a'<a,∃b'<b,c+a'*b'≤a'*b+a*b':=by
 refine⟨fun h↦ ?_,fun⟨a',ha,b',hb,h⟩↦ ?_⟩
 ·rw[mul_def]at h
  simpa using notMem_of_lt_csInf h ⟨0,fun _ _=>bot_le⟩
 ·rw[←add_lt_add_iff_right]
  exact h.trans_lt (kY ha hb)
lemma xD:a*b≤c↔∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b':=by
 simpa using lt_mul_iff.not
lemma iq(a b:aa):a*b=b*a:=by
 rw[mul_def,mul_def]
 congr with x;constructor<;>intro H c hc d hd
 ·rw[Fg,←iq,←iq a,←iq d]
  exact H _ hd _ hc
 ·rw[Fg,iq,iq c,iq c]
  exact H _ hd _ hc
termination_by (a,b)
instance:CommMagma aa where
 mul_comm:=iq
lemma Be(a:aa):a*0=0:=by
 rw[←le_zero_iff,xD]
 simp
instance:MulZeroClass aa where
 mul_zero:=Be
 zero_mul a:=by rw[iq,Be]
lemma yc(a:aa):a*1=a:=by
 rw[mul_def]
 refine(Lt sInf (Set.ext fun x=> ?_)).trans csInf_Ici
 refine⟨fun H↦le_of_forall_lt (a:=a) fun c hc↦ ?_,fun ha c hc↦ ?_⟩
 ·simpa[yc c]using H c hc
 ·simpa[yc c]using hc.trans_le ha
termination_by a
instance:MulZeroOneClass aa where
 mul_one:=yc
 one_mul a:=by rw[iq,yc]
instance:PosMulStrictMono aa where
 mul_lt_mul_of_pos_left a ha b c h:=lt_mul_iff.2 ⟨0,ha,b,h,by simp⟩
instance:MulPosStrictMono aa where
 mul_lt_mul_of_pos_right a ha b c h:=lt_mul_iff.2 ⟨b,h,0,ha,by simp⟩
instance:MulLeftMono aa where
 elim a b c h:=by
  obtain rfl | h₁:=h.eq_or_lt;·simp
  obtain rfl | h₂:=eq_zero_or_pos a;·simp
  exact(Ru h₁ h₂).le
instance:MulRightMono aa where
 elim a b c h:=by convert QP h a using 1<;>exact H4 ..
lemma gm(a b c:aa):a*(b+c)=a*b+a*c:=by
 refine PF (xD.2 fun a' ha d hd=> ?_)
  (add_le_iff.2 ⟨fun d hd=> ?_,fun d hd=> ?_⟩)
 ·rw[gm]
  rcases lt_add_iff.1 hd with(⟨b',hb,hd⟩ | ⟨c',hc,hd⟩)
  ·have:=P9 (kY ha hb) (xC ha.le hd)
   rw[gm,gm]at this
   grind
  ·have:=QE (xC ha.le hd) (kY ha hc)
   rw[gm,gm]at this
   grind
 ·rcases lt_mul_iff.1 hd with⟨a',ha,b',hb,hd⟩
  have:=QE hd (kY ha (Q9 hb c))
  rw[gm,gm,gm a']at this
  grind
 ·rcases lt_mul_iff.1 hd with⟨a',ha,c',hc,hd⟩
  have:=P9 (kY ha (PW hc b)) hd
  rw[gm,gm,gm a']at this
  grind
termination_by (a,b,c)
instance:Distrib aa where
 left_distrib:=gm
 right_distrib a b c:=by rw[H4,gm,H4,H4 c]
lemma sV(ha:a'<a)(hb:b'<b)(hc:c'<c):
  a'*b*c+a*b'*c+a*b*c'+a'*b'*c'<
   a*b*c+a'*b'*c+a'*b*c'+a*b'*c':=by
 simpa only[P7,←PG]using kY (kY ha hb) hc
lemma Ah{a' b' c':aa}(ha:a'<a)(hb:b'<b)(hc:c'<c):
  a'*(b*c)+a*(b'*c)+a*(b*c')+a'*(b'*c')<
   a*(b*c)+a'*(b'*c)+a'*(b*c')+a*(b'*c'):=by
 simp only[H4 _ (_*_)]
 convert sV hb hc ha using 1<;>abel_nf
lemma A1:d<a*b*c↔∃a'<a,∃b'<b,∃c'<c,
  d+a'*b'*c+a'*b*c'+a*b'*c'≤
   a'*b*c+a*b'*c+a*b*c'+a'*b'*c':=by
 refine⟨fun h↦ ?_,fun⟨a',ha,b',hb,c',hc,h⟩↦ ?_⟩
 ·rcases lt_mul_iff.1 h with⟨e,he,c',hc,y5⟩
  rcases lt_mul_iff.1 he with⟨a',ha,b',hb,BF⟩
  refine⟨a',ha,b',hb,c',hc, ?_⟩
  have:=L2 y5 (xC BF hc.le)
  simp only[P7,PG]at this
  rw[Q8,Q8 d,Q8,Q1,
   Q8 (a*b'*c),Q8 (a'*b*c),Q8 (a*b*c'),
   Q1,Q8 (a*b*c'),Q8 (a*b*c')]at this
  simpa only[PG]
 ·have:=h.trans_lt (sV ha hb hc)
  repeat rw[add_lt_add_iff_right]at this
  assumption
lemma xd:a*b*c≤d↔∀a'<a,∀b'<b,∀c'<c,
  a'*b*c+a*b'*c+a*b*c'+a'*b'*c'<
   d+a'*b'*c+a'*b*c'+a*b'*c':=by
 simpa using A1.not
lemma Ai:a*(b*c)≤d↔∀a'<a,∀b'<b,∀c'<c,
  a'*(b*c)+a*(b'*c)+a*(b*c')+a'*(b'*c')<
   d+a'*(b'*c)+a'*(b*c')+a*(b'*c'):=by
 simp only[H4 _ (_*_),xd]
 constructor<;>intro h a' ha b' hb c' hc
 ·convert h b' hb c' hc a' ha using 1<;>abel_nf
 ·convert h c' hc a' ha b' hb using 1<;>abel_nf
lemma uA(a b c:aa):a*b*c=a*(b*c):=by
 apply PF
 ·rw[xd]
  intro a' ha b' hb c' hc
  repeat rw[uA]
  exact Ah ha hb hc
 ·rw[Ai]
  intro a' ha b' hb c' hc
  repeat rw[←uA]
  exact sV ha hb hc
termination_by (a,b,c)
instance:CommSemiring aa where
 mul_assoc:=uA
instance:Rw aa where
lemma BG(a b:rq):a*b≤val (of a*of b):=by
 induction b using Ordinal.limitRecOn with
 | zero=>simp
 | add_one c IH=>simpa[mul_add_one]using(add_left_mono IH).trans (yb ..)
 | limit c hc IH=>
  obtain rfl | ha:=eq_zero_or_pos a
  ·simp
  ·rw[(Ordinal.isNormal_mul_right ha).apply_of_isSuccLimit hc,Ordinal.iSup_le_iff]
   rintro⟨i,hi⟩
   exact(IH i hi).trans (QP hi.le (of a))
lemma Cj(a b:aa):of (a.val*b.val)≤a*b:=
 BG ..
end aa
end
open _root_ renaming aa.of->RQ,aa.val->RV,aa.b1->RZ,aa.b3->R0
section
open Set aj
namespace aa
def oP(o:aa.{u}):aj.{u}:=
 (RP (RR (.range fun(⟨x,_⟩:IR o)↦oP x) (∅)) ⟨⟩)
termination_by o
lemma uB(o:aa):o.oP=(RP (RR (oP '' IR o) (∅)) ⟨⟩):=by
 rw[oP];simp[image_eq_range]
lemma nj(o:aa):(RS .left o.oP)=oP '' IR o:=by
 rw[uB];exact bd ..
lemma qj(o:aa):(RS .right o.oP)=∅:=by
 rw[uB];exact a7 ..
lemma q5:St oP:=by
 refine fun a b h↦lt_of_le_not_ge ?_ (sD ?_)
 ·rw[aU]
  simpa[nj,qj]using
   fun c hc↦(q5 (hc.trans h)).not_ge
 ·rw[nj]
  exact⟨a,h,rfl⟩
termination_by a=>a
def aQ:aa.{u}↪o aj.{u}:=
 .ofStrictMono aa.oP q5
instance:Coe aa aj where
 coe x:=aQ x
lemma Ck(o:aa):o.aQ=(RP (RR (aQ '' IR o) (∅)) ⟨⟩):=
 uB o
@[simp]
lemma iT (o:aa):(RS .left o.aQ)=aQ '' IR o:=
 nj o
@[simp]
lemma ib(o:aa):(RS .right o.aQ)=∅:=
 qj o
lemma lv{a b:aa}(h:a<b):
  a.aQ∈(RS .left b.aQ):=by
 simpa
@[simp] lemma uC:aQ 0=0:=by refine aj.ext fun p↦ ?_;cases p<;>simp
@[simp] lemma Cl:aQ 1=1:=by refine aj.ext fun p↦ ?_;cases p<;>simp
lemma mx(a b:aa):(AB (· ≤·) ((a+b).aQ) (a.aQ+b.aQ)):=by
 rw[AB,aU,aU]
 simp only[iT,Qz,CO,lt_add_iff,dQ,ib,
  forall_mem_empty,and_true]
 refine⟨?_,⟨fun _↦ ?_,fun _↦ ?_⟩⟩
 ·rintro c (⟨d,_,hd⟩ | ⟨d,_,hd⟩)
  all_goals
  ·rw[←aQ.le_iff_le]at hd
   apply(hd.trans_lt _).not_ge
   grw [mx]
   simpa
 all_goals
  grw [←mx]
  simp
termination_by (a,b)
lemma my(a b:aa):(AB (· ≤·) ((a*b).aQ) (a.aQ*b.aQ)):=by
 rw[AB,aU,aU]
 simp only[iT,Qz,CO,lt_mul_iff,forall_exists_index,and_imp,
  b9,aN,P8,aC.forall,aC.Cd,ib,forall_mem_empty,
  implies_true,aC.Bc,aC.pJ,and_true,aC.rH]
 refine⟨fun e c hc d hd he↦ ?_,fun c hc d hd↦ ?_⟩
 ·grw [←aQ.le_iff_le,mx,mx]at he
  rw[←RF (aQ (c*d))]
  apply mt he.trans'
  grw [my,my,my,←aj.le_sub_iff_add_le]
  exact sD<| oo
   (lv hc) (lv hd)
 ·grw [←P8,aj.le_sub_iff_add_le,←my,←my,←my,
   ←mx,←mx,aQ.le_iff_le,not_le]
  exact kY hc hd
termination_by (a,b)
end aa
end
section
open aa Order Set
namespace aj
def af(x:aj.{u}):aa.{u}:=
 ⨆p,⨆y:x.aB p,af y+1
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
lemma lx{x:aj}{o:aa}:o<x.af↔
  ∃p y,y∈x.aB p∧o≤y.af:=by
 rw[af]
 simp[aa.lt_iSup_iff]
lemma qU{x:aj}{o:aa}:x.af≤o↔
  ∀p,∀y∈x.aB p,y.af<o:=by
 simpa using lx.not
lemma zG(x:aj):af x=
  max (⨆y:(RS .left x),y.1.af+1) (⨆y:(RS .right x),y.1.af+1):=by
 apply eq_of_forall_lt_iff
 simp[lx,aa.lt_iSup_iff]
lemma bz{p:aC}{x y:aj}(hy:y∈x.aB p):
  y.af<x.af:=
 lx.2 ⟨p,y,hy,AE⟩
lemma mz{x y:aj}(hy:aK y x):
  y.af<x.af:=by
 induction x using lI with | ind x ih
 obtain⟨p,z,hz,hy⟩:=kW.1 hy
 obtain rfl | hy:=df.1 hy
 ·exact bz hz
 ·exact(ih p z hz hy).trans (bz hz)
lemma ir{x y:aj}(hy:c8 y x):
  y.af≤x.af:=by
 obtain rfl | hy:=df.1 hy
 ·rfl
 ·exact(mz hy).le
lemma ly(s t:Se aj.{u})[Sm.{u} s][Sm.{u} t]:
  af (RP (RR s t) ⟨⟩)=
   max (sSup ((fun x=>af x+1)'' s)) (sSup ((fun x=>af x+1)'' t)):=by
 rw[zG,bd,a7]
 simp[iSup,image_eq_range]
lemma y6(st:aC→Se aj.{u})
  [Sm.{u} (st .left)][Sm.{u} (st .right)]:
  af (RP st ⟨⟩)=sSup ((fun x=>af x+1)'' iUnion st):=by
 rw[c7,ly,Set.image_iUnion,
  ←Set.sUnion_range,aC.Ca,sUnion_pair,
  csSup_union' (bddAbove_of_small _) (bddAbove_of_small _)]
@[simp]
lemma kl{x:aj}:af x=0↔x=0:=by
 rw[af]
 simp[iSup_eq_zero_iff,aj.ext_iff,RM]
@[simp] lemma nC:af 0=0:=by simp
@[simp] lemma yd:af 1=1:=by rw[Gw,ly];simp
@[simp]
lemma ch(x:aj):(-x).af=x.af:=by
 refine eq_of_forall_lt_iff fun y↦ ?_
 simp_rw[lx,y0,aC.exists]
 rw[or_comm]
 congr! 3
 all_goals
  dsimp;rw[and_congr_right]
  intro h
  rw[ch]
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
@[simp]
lemma y7(o:aa):o.aQ.af=o:=by
 rw[Ck,ly,image_empty,csSup_empty,max_bot_right,QG]
 conv_rhs=>rw[←iSup_succ o,←sSup_range]
 simp_rw[←image_eq_range,QQ]
 congr!
 rw[y7]
termination_by o
lemma q6(x:aj):x≤x.af.aQ:=by
 rw[aU]
 refine⟨fun y hy↦((q6 y).trans_lt ?_).not_ge, ?_⟩
 ·simpa using bz hy
 ·simp
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
@[simp]
lemma uD(x y:aj):(x+y).af=x.af+y.af:=by
 refine eq_of_forall_lt_iff fun o↦ ?_
 simp_rw[lt_add_iff,lx,aC.exists,y1,
  or_and_right,exists_or]
 refine .trans ?_ or_or_or_comm
 congr! 2
 all_goals
  constructor
  ·rintro⟨z,hz,uE⟩
   refine⟨_,⟨z,hz,AE⟩, ?_⟩
   rwa[←uD]
  ·rintro⟨a,⟨⟨z,hz,uE⟩,ha⟩⟩
   use z,hz
   rw[uD]
   apply ha.trans
   first | exact QD uE _ | exact PV uE _
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
@[simp]
lemma km:∀n:ℕ,af n=n
 | 0=>nC
 | n+1=>by simp_rw[QU,uD,km,yd]
@[simp]
lemma kn(n:ℤ):af n=n.natAbs:=by
 induction n using Int.negInduction with
 | nat n=>rw[zs,Q7,km]
 | neg ih n=>rw[intCast_neg,ch,Int.natAbs_neg,ih]
instance lY(o:aa.{u}):Sm.{u} {x | af x<o}:=by
 induction o using SuccOrder.prelimitRecOn with
 | succ o _ ih=>
  apply QH
   (s:=PE fun s:Se {x | af x<o}×Se {x | af x<o}↦
     ((RP (RR s.1 (↑s.2)) ⟨⟩):aj))
  refine fun x hx↦⟨((↑) ⁻¹' (RS .left x),(↑) ⁻¹' (RS .right x)), ?_⟩
  simp_rw[lt_succ_iff,qU]at hx
  refine aj.ext fun p↦ ?_;cases p<;>simp[image_preimage_eq_inter_range]<;>exact hx _
 | isSuccPrelimit o ho ih=>
  convert@small_biUnion _ _ (IR o) _ (fun i _=>{x:aj.{u} | x.af< i}) ih
  ext x
  rw[Set.mem_ofPred_eq,ho.lt_iff_exists_lt]
  simp[and_comm]
instance lZ(o:aa.{u}):Sm.{u} {x | af x≤o}:=by
 simpa using lY (o+1)
def e6:ℕ→Finset aj.{u}
 | 0=>{0}
 | n+1=>((e6 n).powerset×ˢ (e6 n).powerset).map
  ⟨fun a=>(RP (RR a.1 a.2) ⟨⟩),fun a b hab=>by aesop⟩
@[simp] lemma CY:e6 0={0}:=(rfl)
lemma tv{x:aj}{n:ℕ}:x∈e6 (n+1)↔
  ∃l r,(l⊆e6 n∧r⊆e6 n)∧(RP (RR l r) ⟨⟩)=x:=by
 simp[e6]
 rfl
@[simp]
lemma Di{x:aj}{n:ℕ}:x∈e6 n↔x.af≤n:=by
 induction n generalizing x with
 | zero=>simp
 | succ n IH=>
  simp_rw[tv,qU,Finset.subset_iff,QU,
   ←QQ,lt_succ_iff,IH]
  constructor
  ·aesop
  ·intro p
   have hx (p):x.aB p⊆e6 n:=by cases p<;>simp_all[subset_def]
   classical have(p:aC):=Set.fintypeSubset _ (hx p)
   use (RS .left x).toFinset,(RS .right x).toFinset
   aesop
lemma jo{x:aj}:x.Short↔x.af<of .omega0:=by
 refine⟨fun h↦ ?_, ?_⟩
 ·have(p:aC) (y:x.aB p):∃n:ℕ,af y=n:=by
   rw[←aa.lt_omega0,←jo]
   exact .aw y.2
  choose f hf using this
  obtain⟨n,hn⟩:=(finite_iUnion fun p=>finite_range (f p)).exists_le
  apply lt_of_le_of_lt _ (aa.natCast_lt_omega0 (n+1))
  rw[qU,QU]
  simp only[mem_iUnion,mem_range,aC.exists]at hn
  intro p y hy
  rw[hf _ ⟨y,hy⟩,Qi,Nat.cast_le]
  cases p
  exacts [hn _ (.inl ⟨_,rfl⟩),hn _ (.inr ⟨_,rfl⟩)]
 ·rw[aa.lt_omega0,gJ]
  intro⟨n,hn⟩
  apply(e6 n).finite_toSet.subset fun y hy↦ ?_
  simpa using(mz hy).le.trans_eq hn
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
lemma Short.rN(x:aj)[Short x]:af x<of .omega0:=
 jo.1 ‹_›
end aj
namespace cO
def af(x:cO.{u}):aa.{u}:=
 sInf (aj.af '' (mk ⁻¹' {x}))
lemma bl(x:cO):
  ∃y:aj,R7 y=x∧y.af=af x:=by
 refine csInf_mem (s:=aj.af '' (mk ⁻¹' {x})) (image_nonempty.2 ?_)
 exact⟨_,x.out_eq⟩
lemma bX(x:aj):af (mk x)≤x.af:=
 csInf_le' ⟨x,rfl,rfl⟩
instance lZ(o:aa.{u}):Sm.{u} {x | af x≤o}:=by
 refine QH (s:=mk '' {x | aj.af x≤o}) fun x hx↦ ?_
 obtain⟨y,rfl,hy⟩:=bl x
 exact Rc mk (hy.trans_le hx)
end cO
end
section
namespace aj
def da(x y:aj):Prop:=
 (∀z∈(RS .left y),(¬x≤z))∧(∀z∈(RS .right y),(¬z≤x))
lemma xe{x y:aj}(h:(AB (· ≤·) x y)):da x y:=
 ⟨fun _ hz↦mt h.ge.trans (sD hz),fun _ hz↦mt h.le.trans' (vF hz)⟩
lemma da.refl(x:aj):x.da x:=
 xe .rfl
lemma da.antisymm{x y:aj}(h₁:da x y)(h₂:da y x):(AB (· ≤·) x y):=by
 rw[AB,aU,aU]
 exact⟨⟨h₂.1,h₁.2⟩,⟨h₁.1,h₂.2⟩⟩
@[simp]
lemma BH{x y:aj}:da (-x) (-y)↔da x y:=by
 simp[da,and_comm]
alias ⟨_,da.neg⟩:=BH
lemma kZ{x y:aj}:
  ¬da x y↔(∃z∈(RS .left y),x≤z)∨(∃z∈(RS .right y),z≤x):=by
 rw[da,not_and_or];simp
lemma da.congr{x y z:aj}(h:(AB (· ≤·) x y))(hx:x.da z):y.da z:=by
 constructor<;>intro w hw<;>grw [←h]
 exacts [hx.1 w hw,hx.2 w hw]
lemma da.gf{x y:aj}(hx:x.da y)
  (hl:∀z∈(RS .left x),∃w∈(RS .left y),z≤w)(hr:∀z∈(RS .right x),∃w∈(RS .right y),w≤z):(AB (· ≤·) x y):=
 ⟨rk hx.2 hl,rJ hx.1 hr⟩
lemma da.pO{x y:aj}(a:aj)(h:(AB (· ≤·) x a))(hx:x.da y)
  (hl:∀z∈(RS .left a),∃w∈(RS .left y),z≤w)(hr:∀z∈(RS .right a),∃w∈(RS .right y),w≤z):(AB (· ≤·) x y):=
 h.trans<| da.gf (hx.congr h) hl hr
lemma da.e7{x y:aj}[ak x](hx:x.da y)
  (h:∀p,∀z∈x.aB p,¬z.da y):(AB (· ≤·) x y):=by
 simp_rw[kZ]at h
 apply hx.gf
 ·refine fun z hz↦(h _ z hz).resolve_right ?_
  rintro⟨w,hw,Bf⟩
  exact hx.2 w hw<| Bf.trans (ak.c1 hz).le
 ·refine fun z hz↦(h _ z hz).resolve_left ?_
  rintro⟨w,hw,Bf⟩
  exact hx.1 w hw<| (ak.cF hz).le.trans Bf
lemma da.iu{x y:aj}[ak x](hx:x.da y)
  (H:∀z,ak z→z.da y→x.af≤z.af):(AB (· ≤·) x y):=
 hx.e7
  fun _ z hz h↦(bz hz).not_ge<| H z (.aw hz) h
lemma da.jq{x y:aj}[ak x](hx:x.da y):
  ∃z,c8 z x∧(AB (· ≤·) z y):=by
 induction x using lI generalizing ‹ak x›with | ind x ih
 by_cases! hm:∀p,∀z∈x.aB p,¬z.da y
 ·exact⟨x, .rfl,hx.e7 hm⟩
 obtain⟨p,z,sW,hz⟩:=hm
 have:=RT sW
 obtain⟨w,Bf,hw⟩:=ih p z sW hz
 exact⟨w,Bf.trans (.aw sW),hw⟩
@[simp]
lemma CZ{x:aj}:da 0 x↔(AB (· ≤·) x 0):=
 ⟨fun hx↦(hx.e7<| by simp).symm,fun h↦xe h.symm⟩
lemma ye{x:aj}(hx:da 1 x)(h:¬(AB (· ≤·) x 0)):(AB (· ≤·) x 1):=by
 apply(hx.e7 _).symm
 simpa
end aj
open aj
def au:Type (u+1):=
 Antisymmetrization (Subtype ak) (· ≤·)
namespace au
def mk(x:aj)[h:ak x]:au:=Quotient.mk _ ⟨x,h⟩
lemma bR{x y:aj}[ak x][ak y]:mk x=mk y↔(AB (· ≤·) x y):=Quotient.eq
alias ⟨_,kQ⟩:=bR
lemma ind{motive:au→Prop}(mk:∀y [ak y],motive (mk y))(x:au):
  motive x:=Quotient.ind (fun h↦@mk _ h.2) x
def out(x:au):aj:=(Quotient.out x).1
@[simp] instance(x:au):ak x.out:=(Quotient.out x).2
@[simp] lemma out_eq(x:au):mk x.out=x:=Quotient.out_eq x
instance:Zero au:=⟨mk 0⟩
instance:One au:=⟨mk 1⟩
instance:NatCast au:=⟨fun n=>mk n⟩
instance:IntCast au:=⟨fun n=>mk n⟩
instance:Add au where
 add:=Quotient.map₂ (fun a b↦⟨a.1+b.1,inferInstance⟩) fun _ _ h₁ _ _ h₂↦rE h₁ h₂
instance:Neg au where
 neg:=Quotient.map (fun a↦⟨-a.1,inferInstance⟩) fun _ _↦wD
instance:Sub au where
 sub:=Quotient.map₂ (fun a b↦⟨a.1-b.1,inferInstance⟩) fun _ _ h₁ _ _ h₂↦Bd h₁ h₂
instance:NSMul au where
 nsmul n:=Quotient.map (fun a↦⟨n•a.1,inferInstance⟩) fun _ _↦vI
instance:ZSMul au where
 zsmul n:=Quotient.map (fun a↦⟨n•a.1,inferInstance⟩) fun _ _↦zr
instance:PartialOrder au:=
 inferInstanceAs (PartialOrder (Antisymmetrization ..))
instance:L1 au where
 le_total:=by rintro⟨x⟩ ⟨y⟩;exact ak.le_total x y
 toDecidableLE:=Classical.decRel _
instance:AddCommGroupWithOne au where
 zero_add:=by rintro⟨x⟩;change mk (0+x)=mk x;simp_rw[PZ]
 add_zero:=by rintro⟨x⟩;change mk (x+0)=mk x;simp_rw[PH]
 add_comm:=by rintro⟨x⟩ ⟨y⟩;change mk (x+y)=mk (y+x);simp_rw[Fg]
 add_assoc:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;change mk (x+y+z)=mk (x+(y+z));simp_rw[PG]
 neg_add_cancel:=by rintro⟨a⟩;exact kQ (p9 _)
 nsmul_zero:=by rintro⟨a⟩;rfl
 nsmul_succ:=by rintro n ⟨a⟩;rfl
 zsmul_zero':=by rintro⟨a⟩;rfl
 zsmul_succ':=by rintro n ⟨a⟩;rfl
 zsmul_neg':=by rintro n ⟨a⟩;rfl
 sub_eq_add_neg:=by rintro⟨a⟩ ⟨b⟩;rfl
instance:IsOrderedAddMonoid au where
 add_le_add_left:=by rintro⟨a⟩ ⟨b⟩ h ⟨c⟩;exact QD (α:=aj) h _
@[simp] lemma ur:mk 0=0:=rfl
@[simp] lemma mk_one:mk 1=1:=rfl
@[simp] lemma eL(x y:aj)[ak x][ak y]:mk (x+y)=mk x+mk y:=rfl
@[simp] lemma C4(x:aj)[ak x]:mk (-x)=-mk x:=rfl
@[simp] lemma lL(x y:aj)[ak x][ak y]:mk (x-y)=mk x-mk y:=rfl
@[simp] lemma rL(n:Nat)(x:aj)[ak x]:mk (n•x)=n•mk x:=rfl
@[simp] lemma Fj(n:Int)(x:aj)[ak x]:mk (n•x)=n•mk x:=rfl
@[simp] lemma mk_le_mk{x y:aj}[ak x][ak y]:mk x≤ mk y↔x≤y:= .rfl
@[simp] lemma mk_lt_mk{x y:aj}[ak x][ak y]:mk x< mk y↔x<y:= .rfl
lemma vM:St out:=fun _↦by simp[←mk_lt_mk]
@[simp] lemma Ie{x y:au}:x.out≤y.out↔x≤y:=vM.le_iff_le
@[simp] lemma Ig{x y:au}:x.out<y.out↔x<y:=vM.lt_iff_lt
@[simp]
lemma C5(n:ℕ):mk n=n:=rfl
@[simp]
lemma C6(n:ℤ):mk n=n:=rfl
instance:ZeroLEOneClass au where
 zero_le_one:=zero_le_one (α:=aj)
instance:NeZero (1:au) where
 out:=by apply ne_of_gt;exact aj.zero_lt_one
instance:Nontrivial au:=
 ⟨_,_,zero_ne_one⟩
def gK:au↪o cO where
 toFun:=Quotient.lift (fun x↦ .mk x) fun _ _↦cO.kQ
 inj' x y:=by
  induction x using Quotient.ind;induction y using Quotient.ind
  change R7 _=R7 _→mk _=mk _
  simp[cO.bR,bR]
 map_rel_iff':=by rintro⟨_⟩ ⟨_⟩;rfl
@[simp] lemma pP(x:aj)[ak x]:gK (mk x)= .mk x:=rfl
@[simp] lemma Hk:gK 0=0:=rfl
@[simp] lemma Ih:gK 1=1:=rfl
@[simp]
lemma uF(x:au):R7 x.out=x.gK:=by
 conv_rhs=>rw[←out_eq x,pP]
lemma sX{a b:au}:gK a≤gK b↔a≤b:=by simp
lemma Aj{a b:au}:gK a=gK b↔a=b:=by simp
def BI:au→+o cO where
 toFun:=gK
 map_zero':=rfl
 map_add':=by rintro⟨_⟩ ⟨_⟩;rfl
 monotone':=gK.monotone
@[simp]
lemma Dj(x y:au):gK (x+y)=gK x+gK y:=
 BI.map_add x y
instance:aJ au.{u} (fun st↦∀x∈st left,∀y∈st right,x<y) where
 ofSets st H _ _:=@mk (RP (fun p↦out '' st p) ⟨⟩) (.mk (by aesop) (by simp))
lemma jR{st:aC→Se au.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]
  {H:∀x∈st left,∀y∈st right,x<y}:
  (RP st (by first | trivial | assumption | aesop))=@mk (RP (fun p↦out '' st p) ⟨⟩) (.mk (by aesop) (by simp)):=
 rfl
lemma dv{s t:Se au.{u}}[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}:
  (RP (RR s t) (by first | trivial | assumption | aesop))=@mk (RP (RR (out '' s) (out '' t)) ⟨⟩) (.mk (by aesop) (by simp)):=by
 rw[jR]
 rw! [c7]
 rfl
lemma mA(st:aC→Se au.{u})[Sm.{u} (st left)][Sm.{u} (st right)]
  {H:∀x∈st left,∀y∈st right,x<y}:
  gK (RP st (by first | trivial | assumption | aesop))=(RP (fun p↦gK '' st p) ⟨⟩):=by
 change gK (@mk _ (_))=_
 simp_rw[pP,cO.mw,QG,uF]
@[simp]
lemma xf(s t:Se au.{u})[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}:
  gK (RP (RR s t) (by first | trivial | assumption | aesop))=(RP (RR (gK '' s) (gK '' t)) ⟨⟩):=by
 rw[mA]
 congr;aesop
lemma mw{st:aC→Se aj.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]{H:ak (RP st ⟨⟩)}:
  mk (RP st ⟨⟩)=
   (RP (fun p↦ .range fun x:st p↦mk x (h:=H.aw (p:=p) (by simp))) (by have:=@H.fD;aesop)):=by
 change _=@mk _ (_)
 simp_rw[←Aj,pP,cO.mw]
 congr;aesop
lemma oq{s t:Se aj.{u}}[Sm.{u} s][Sm.{u} t]{H:ak (RP (RR s t) ⟨⟩)}:
  mk (RP (RR s t) ⟨⟩)=
   (RP (RR (.range fun x:s↦mk x (h:=H.aw (p:=left) (by simp))) (.range fun x:t↦mk x (h:=H.aw (p:=right) (by simp)))) (by have:=@H.fD;aesop)):=by
 rw[mw]
 congr!;aesop
lemma oQ{st:aC→Se au.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]
  {H:∀x∈st .left,∀y∈st .right,x<y}{x:au}(hx:x∈st .left):
  x<(RP st (by first | trivial | assumption | aesop)):=by
 rw[Qp,←sX,mA]
 exact cO.uu (Rc _ hx)
lemma os{st:aC→Se au.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]
  {H:∀x∈st .left,∀y∈st .right,x<y}{x:au}(hx:x∈st .right):
  (RP st (by first | trivial | assumption | aesop))<x:=by
 rw[Qp,←sX,mA]
 exact cO.ts (Rc _ hx)
lemma bC{s t:Se au.{u}}[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}{x:au}(hx:x∈s):
  x<(RP (RR s t) (by first | trivial | assumption | aesop)):=
 oQ hx
lemma bn{s t:Se au.{u}}[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}{x:au}(hx:x∈t):
  (RP (RR s t) (by first | trivial | assumption | aesop))<x:=
 os hx
lemma lM{ps pv:aC→Se au.{u}}
  [Sm.{u} (ps .left)][Sm.{u} (ps .right)]
  [Sm.{u} (pv .left)][Sm.{u} (pv .right)]
  {y5:∀x∈ps .left,∀y∈ps .right,x<y}
  {y5:∀x∈pv .left,∀y∈pv .right,x<y}:
  (RP ps (by first | trivial | assumption | aesop))≤(RP pv (by first | trivial | assumption | aesop))↔(∀z∈ps .left,z<(RP pv (by first | trivial | assumption | aesop)))∧(∀z∈pv .right,(RP ps (by first | trivial | assumption | aesop))<z):=by
 simp_rw[Qp,←sX,mA,
  cO.lM,Qz]
lemma vN{oJ pg pe oK:Se au.{u}}
  [Sm.{u} oJ][Sm.{u} pg][Sm.{u} pe][Sm.{u} oK]
  {y5:∀x∈oJ,∀y∈pg,x<y}{y5:∀x∈pe,∀y∈oK,x<y}:
  (RP (RR oJ pg) (by first | trivial | assumption | aesop))≤(RP (RR pe oK) (by first | trivial | assumption | aesop))↔(∀z∈oJ,z<(RP (RR pe oK) (by first | trivial | assumption | aesop)))∧(∀z∈oK,(RP (RR oJ pg) (by first | trivial | assumption | aesop))<z):=
 lM
instance:DenselyOrdered au where
 dense a b hab:=⟨(RP (RR {a} {b}) (by first | trivial | assumption | aesop)),
  bC (QA a),bn (QA b)⟩
end au
end
open _root_ renaming au.mk_lt_mk->RU,au.mk_le_mk->RW,au.mk->R8
section
open cO aj Relation WellFounded
lemma mB{P:aj→Prop}{x y:aj}:
  (∀a∈(RS .left (x*y)),P a)↔
    (∀a∈(RS .left x),∀b∈(RS .left y),P (aN x y a b))∧
    (∀a∈(RS .left (-x)),∀b∈(RS .left (-y)),P (aN (-x) (-y) a b)):=by
 rw[b9]
 simp[AY]
lemma ot{P:aj→Prop}{x y:aj}:
  (∀a∈(RS .right (x*y)),P a)↔
    (∀a∈(RS .left x),∀b∈(RS .left (-y)),P (-aN x (-y) a b))∧
    (∀a∈(RS .left (-x)),∀b∈(RS .left y),P (-aN (-x) y a b)):=by
 rw[b9]
 simp[wM,xv]
def P1(x y a b c d:aj):=R7 (aN x y a b)<R7 (aN x y c d)
def P2(bU b7 y:aj):=(AB (· ≤·) bU b7)→R7 (bU*y)=R7 (b7*y)
def P3(bU b7 kK ko:aj):=
 R7 (bU*ko)+R7 (b7*kK)<R7 (bU*kK)+R7 (b7*ko)
def P4(bU b7 y:aj):=
 bU<b7→(∀a∈(RS .left y),P3 bU b7 a y)∧(∀b∈(RS .left (-y)),P3 bU b7 b (-y))
def x2(bU b7 y:aj):Prop:=P2 bU b7 y∧P4 bU b7 y
variable{x bU b7 A2 x' y kK ko Fk y' a b c d:aj.{u}}
lemma DV:P3 bU b7 kK ko↔P3 kK ko bU b7:=by
 simp[P3,Fg,H4]
lemma P3.trans (h₁:P3 bU b7 kK ko)(h₂:P3 b7 A2 kK ko):P3 bU A2 kK ko:=by
 rw[P3,←RG (R7 (b7*kK)+R7 (b7*ko))]
 convert QM h₁ h₂ using 1<;>abel
lemma Dk:P3 (-b7) (-bU) kK ko↔P3 bU b7 kK ko:=by
 simp_rw[P3,neg_mul,cO.C4]
 rw[←_root_.neg_lt_neg_iff]
 abel_nf
lemma zv:P2 (-b7) (-bU) y↔P2 bU b7 y:=by
 simp[P2,AB,eq_comm]
lemma yf:P2 bU b7 (-y)↔P2 bU b7 y:=by
 simp[P2]
lemma Cm:P4 (-b7) (-bU) y↔P4 bU b7 y :=by
 simp_rw[P4,aj.neg_lt_neg_iff,Dk]
lemma BJ:P4 bU b7 (-y)↔P4 bU b7 y:=by
 rw[P4,P4,PY,and_comm]
lemma yg:x2 (-b7) (-bU) y↔x2 bU b7 y:=by rw[x2,x2,zv,Cm]
lemma sY:x2 bU b7 (-y)↔x2 bU b7 y:=by rw[x2,x2,yf,BJ]
inductive jS:Type (u+1)
 | P1 (x y:aj.{u}):jS
 | x2 (bU b7 y:aj.{u}):jS
def jS.pQ:jS→Multiset aj
 | (jS.P1 x y)=>{x,y}
 | (jS.x2 bU b7 y)=>{bU,b7,y}
@[simp] lemma jS.Gl{x y}:(jS.P1 x y).pQ={x,y}:=rfl
@[simp] lemma jS.Fl{bU b7 y}:(jS.x2 bU b7 y).pQ={bU,b7,y}:=rfl
def jS.ak(a:jS):=∀x∈a.pQ,x.ak
lemma jS.Ak{x y}:(jS.P1 x y).ak↔x.ak∧y.ak:=by
 simp[jS.ak,jS.pQ]
lemma jS.zw{bU b7 y}:
  (jS.x2 bU b7 y).ak↔bU.ak∧b7.ak∧y.ak:=by
 simp[jS.ak,jS.pQ]
def i7:=InvImage (TransGen<| CutExpand fun x y=>∃p,x∈y.aB p) jS.pQ
lemma wN:WellFounded i7:=
 InvImage.wf _ (Subrelation.wf (fun h=>h.elim fun _=>aK.aw)
  cS).cutExpand.transGen
lemma i7.Al{a' a}:i7 a' a→a.ak→a'.ak:=
 TransGen.closed'<| @cutExpand_closed _ _
  ⟨fun _ h=>(h.elim fun _=>aK.aw).irrefl⟩ _ fun h h'↦
    h'.zt (h.elim fun _=>aK.aw)
def yh:jS→Prop
 | (jS.P1 x y)=>ak (x*y)
 | (jS.x2 bU b7 y)=>x2 bU b7 y
lemma uG{p:aC}(IH:∀a,i7 a (jS.P1 x y)→yh a)
  (h:x'∈x.aB p):(x'*y).ak:=
 IH (jS.P1 x' y) (TransGen.single<| cutExpand_pair_left ⟨p,h⟩)
lemma uH{p:aC}(IH:∀a,i7 a (jS.P1 x y)→yh a)
  (h:y'∈y.aB p):(x*y').ak:=
 IH (jS.P1 x y') (TransGen.single<| cutExpand_pair_right ⟨p,h⟩)
lemma rn{p q:aC}(IH:∀a,i7 a (jS.P1 x y)→yh a)
  (hx:x'∈x.aB p)(hy:y'∈y.aB q):(x'*y').ak:=
 IH (jS.P1 x' y')
  ((TransGen.single (cutExpand_pair_right ⟨q,hy⟩)).tail (cutExpand_pair_left ⟨p,hx⟩))
def EW(x y:aj):Prop:=
 ∀⦃p q bU b7 y'⦄,bU∈x.aB p→b7∈x.aB q→(y'=y∨∃u,y'∈y.aB u)→x2 bU b7 y'
lemma Bg(IH:∀a,i7 a (jS.P1 x y)→yh a):EW x y:=by
 rintro p q bU b7 y' h₁ h₂ (rfl | hy)<;>apply IH (.x2 ..)
 on_goal 2=>refine .tail ?_ (cutExpand_pair_right hy)
 all_goals exact .single (cutExpand_double_left ⟨p,h₁⟩ ⟨q,h₂⟩)
lemma Am(IH:∀a,i7 a (jS.P1 x y)→yh a):EW y x:=Bg<| by
 simpa[-Multiset.insert_eq_cons,i7,InvImage,Multiset.pair_comm]using IH
lemma uI:EW x y→EW (-x) y:=by
 intro h p q bU b7 y' h₁ h₂ hy
 rw[pL]at h₁ h₂
 exact yg.1 (h h₂ h₁ hy)
lemma sZ:EW x y→EW x (-y):=by
 intro h p q bU b7 y' h₁ h₂ hy
 rw[←sY]
 apply h h₁ h₂
 simpa[neg_eq_iff_eq_neg,or_comm]using hy
lemma Cn(he:(AB (· ≤·) bU A2))(h₁:P2 bU A2 kK)(Gy:P2 bU A2 Fk)(h3:P3 bU b7 ko Fk):
  P1 b7 kK bU ko A2 Fk:=by
 rw[P1,oO,oO,←h₁ he,←Gy he,sub_lt_sub_iff]
 convert Q9 h3 (.mk (bU*kK))using 1<;>abel
lemma Fm(h₁:P3 A2 b7 ko Fk)(h₂:P3 bU A2 ko kK):P1 b7 kK bU ko A2 Fk:=by
 rw[P1,oO,oO,sub_lt_sub_iff,←RG (.mk (A2*ko))]
 convert QM h₁ h₂ using 1<;>abel
lemma Bh[ak y](An:EW y x)
  (ha:a∈(RS .left x))(hb:b∈(RS .left y))(hd:d∈(RS .left (-y))):P3 a x b (-d):=by
 rw[DV]
 rw[pL]at hd
 refine((An hb hd (.inl rfl)).2 ?_).1 a ha
 exact ak.fD hb hd
lemma Ao(zH:EW x y)(ha:a∈(RS .left x))(hb:b∈(RS .left x)):x2 a b y:=
 zH ha hb (PP rfl)
lemma q7:
  R7 (aN x y a b)< -R7 (aN x (-y) c d)↔P1 x y a b c (-d):=by
 simp[P1,aN,P8,Fg]
lemma rO[ak y](zH:EW x y)(An:EW y x){a b c d}(h:a<c)
  (ha:a∈(RS .left x))(hb:b∈(RS .left y))(hc:c∈(RS .left x))(hd:d∈(RS .left (-y))):
  R7 (aN x y a b)< -R7 (aN x (-y) c d):=by
 rw[q7]
 exact Fm (Bh An hc hb hd)<| ((Ao zH ha hc).2 h).1 b hb
lemma ro[ak x][ak y](zH:EW x y)(An:EW y x){a b c d}
  (ha:a∈(RS .left x))(hb:b∈(RS .left y))(hc:c∈(RS .left x))(hd:d∈(RS .left (-y))):
  R7 (aN x y a b)< -R7 (aN x (-y) c d):=by
 have:=RT ha;have:=RT hb;have:=RT hc;have:=RT hd
 obtain(h | h | h):=ak.oM a c
 ·exact rO zH An h ha hb hc hd
 ·exact q7.2 (Cn h (Ao zH ha hc).1
   (zH ha hc<| .inr ⟨right,by simpa using hd⟩).1<| Bh An ha hb hd)
 ·rw[←PY y]at hb
  simpa[lt_neg]using rO (sZ zH) (uI An) h hc hd ha hb
lemma Fn(IH:∀a,i7 a (jS.P1 x y)→yh a)[ak x][ak y]:
  (x*y).ak:=by
 have zH:=Bg IH
 have An:=Am IH
 have Hm:=uI (sZ zH)
 have Hn:=uI (sZ An)
 refine .mk ?_ ?_
 ·simp_rw[mB,ot]
  constructor<;>intro a ha b hb<;>constructor<;>intro c hc d hd
  ·exact ro zH An ha hb hc hd
  ·simpa[rK,←mk_lt_mk]using ro An zH hb ha hd hc
  ·rw[←PY x]at hc
   simpa[rK,←mk_lt_mk]using ro Hn Hm hb ha hd hc
  ·rw[←PY y]at hd
   simpa[←mk_lt_mk]using ro Hm Hn ha hb hc hd
 ·intro p
  simp only[pN,pN,aN,Set.mem_image,Prod.exists,
   forall_exists_index,and_imp]
  rintro _ a b (⟨ha,hb⟩ | ⟨ha,hb⟩) rfl
  all_goals
   have:=uG IH ha
   have:=uH IH hb
   have:=rn IH ha hb
   infer_instance
lemma A3(IH:∀a,i7 a (jS.x2 bU b7 y)→yh a):
  (bU*y).ak∧(b7*y).ak:=by
 constructor<;>refine IH (.P1 ..) (.single ?_)
 ·exact(cutExpand_add_right {y}).2<| (cutExpand_add_left {bU}).2 cutExpand_zero
 ·exact(cutExpand_add_right {b7,y}).2 cutExpand_zero
def Ap(bU b7 y:aj):Prop:=
 ∀⦃p z⦄,
  (z∈bU.aB p→x2 z b7 y)∧
  (z∈b7.aB p→x2 bU z y)∧
  (z∈y.aB p→x2 bU b7 z)
def Ji(bU b7 y:aj):Prop:=
 ∀⦃p q z w⦄,w∈y.aB p→(z∈bU.aB q→P2 z b7 w)∧(z∈b7.aB q→P2 bU z w)
lemma uJ(IH:∀a,i7 a (jS.x2 bU b7 y)→yh a):Ap bU b7 y:=by
 rw[Ap]
 refine fun p z↦⟨?_, ?_, ?_⟩<;>refine fun h↦IH (.x2 ..) (.single ?_)
 ·exact(cutExpand_add_right {y}).2 (cutExpand_pair_left ⟨p,h⟩)
 ·exact(cutExpand_add_left {bU}).2 (cutExpand_pair_left ⟨p,h⟩)
 ·exact(cutExpand_add_left {bU}).2 (cutExpand_pair_right ⟨p,h⟩)
lemma vc(IH:∀a,i7 a (jS.x2 bU b7 y)→yh a):Ap b7 bU y:=by
 apply uJ
 convert IH using 2
 dsimp[i7,InvImage,Multiset.insert_eq_cons,←Multiset.singleton_add]
 abel_nf
lemma Eu(IH:∀a,i7 a (jS.x2 bU b7 y)→yh a):Ji bU b7 y:=by
 refine fun p q a b h↦⟨?_, ?_⟩<;>
  refine fun h'↦(IH (.x2 ..)<| (TransGen.single ?_).tail<|
   (cutExpand_add_left {bU}).2<| cutExpand_pair_right ⟨p,h⟩).1
 ·exact(cutExpand_add_right {b}).2<| cutExpand_pair_left ⟨q,h'⟩
 ·exact(cutExpand_add_right {b}).2<| cutExpand_pair_right ⟨q,h'⟩
lemma tw:Ap bU b7 y→Ap (-b7) (-bU) y∧Ap bU b7 (-y):=by
 simp_rw[Ap,sY,pL]
 refine fun h↦⟨fun p z↦⟨?_, ?_, ?_⟩,
  fun p z↦⟨(@h p z).1,(@h p z).2.1,sY.1∘(@h (-p) (-z)).2.2⟩⟩
 all_goals
  rw[←yg]
  simp only[PY]
 ·exact(@h (-p) (-z)).2.1
 ·exact(@h (-p) (-z)).1
 ·exact(@h p z).2.2
lemma DW:Ji bU b7 y→Ji (-b7) (-bU) y∧Ji bU b7 (-y):=by
 simp_rw[Ji,pL,Set.mem_neg]
 refine fun h↦⟨fun p q z w h'↦ ?_,fun p q z w h'↦ ?_⟩
 ·convert(h h').symm using 2<;>rw[←zv,PY]
 ·convert h h' using 2<;>rw[yf]
lemma gb[ak bU](h:Ap bU b7 y)(he:(AB (· ≤·) bU b7))
  (hi:a∈(RS .left bU))(hj:b∈(RS .left y)):
  R7 (aN bU y a b)<R7 (b7*y):=by
 convert Rt.2 (((h.1 hi).2 _).1 b hj)using 1
 ·rw[←(h.2.2 hj).1 he]
  rfl
 ·grw [←he]
  exact ak.c1 hi
lemma pw[ak bU][ak b7]
  (Cp:Ap bU b7 y)(Cq:Ap b7 bU y)(he:(AB (· ≤·) bU b7)):bU*y≤b7*y:=by
 have Gm:=sE.2 he
 rw[aj.aU]
 simp_rw[←cO.mk_le_mk]
 constructor
 ·rw[mB]
  constructor<;>intro a ha b hb
  ·exact(gb Cp he ha hb).not_ge
  ·simpa using(gb (tw<| (tw Cq).1).2 Gm ha hb).not_ge
 ·rw[ot]
  constructor<;>intro a ha b hb
  ·simpa[neg_le]using(gb (tw Cq).2 he.symm ha hb).not_ge
  ·simpa[neg_le]using(gb (tw Cp).1 Gm.symm ha hb).not_ge
lemma Fo(IH:∀a,i7 a (jS.x2 bU b7 y)→yh a)[ak bU][ak b7]
  (he:(AB (· ≤·) bU b7)):(AB (· ≤·) (bU*y) (b7*y)):=
 ⟨pw (uJ IH) (vc IH) he,
   pw (vc IH) (uJ IH) he.symm⟩
lemma tx:aN x y a b<x*y↔P3 a x b y:=
 @Rt cO _ _ _ (.mk _) (.mk _) (.mk _)
def K4(bU x' b7 kK ko:aj):Prop:=
 P2 bU x' kK∧P2 bU x' ko∧P3 x' b7 kK ko∧(bU<x'→P3 bU x' kK ko)
lemma Ev(LB:Ap bU b7 y)(NA:Ji bU b7 y)
  (hi:a∈(RS .left b7))(hb:b∈(RS .left y))(hl:aN b7 y a b<b7*y):
  K4 bU a b7 b y:=
 have MZ:=LB.2.1 hi
 ⟨(NA hb).2 hi, MZ.1,
   tx.1 hl,fun l↦(MZ.2 l).1 b hb⟩
lemma xg{kK ko}(i)(h:K4 bU i b7 kK ko)(hl:bU≤ i):P3 bU b7 kK ko:=by
 obtain(hl | he):=le_iff_lt_or_antisymmRel.1 hl
 ·exact(h.2.2.2 hl).trans h.2.2.1
 ·rw[P3,h.1 he,h.2.1 he]
  exact h.2.2.1
lemma Bi{kK ko}(h:∀i∈(RS .left b7),K4 bU i b7 kK ko)
  (hs:∀i∈(RS .left (-bU)),K4 (-b7) i (-bU) kK ko)(hl:bU<b7):P3 bU b7 kK ko:=by
 obtain(⟨i,hi,uK⟩ | ⟨i,hi,uK⟩):=fu.1 hl.not_ge
 ·exact xg i (h i hi) uK
 ·refine Dk.1<| xg _ (hs (-i) ?_) ?_<;>simpa
lemma Fp(IH:∀a,i7 a (.x2 bU b7 y)→yh a):P4 bU b7 y:=by
 have GD:=uJ IH
 have h4:=Eu IH
 obtain⟨JI,Fq⟩:=tw GD
 obtain⟨h4x,NB⟩:=DW h4
 have:=(tw Fq).1
 have:=(DW NB).1
 obtain⟨M0,M1⟩:=A3 IH
 have:(-bU*y).ak:=by simpa
 have:(-bU*-y).ak:=by simpa
 have:(b7*-y).ak:=by simpa
 refine fun hl↦⟨?_, ?_⟩<;>
  refine fun a ha↦Bi ?_ ?_ hl<;>
  intro b hb<;>
  apply Ev
 assumption'
 all_goals
  exact ak.c1 (oo hb ha)
lemma Cr(a:jS):a.ak→yh a:=by
 apply wN.induction a
 intro a IH ha
 replace ih:∀a',i7 a' a→yh a':=fun a' hr↦IH a' hr (hr.Al ha)
 cases a with
 | P1 x y=>
  obtain⟨_,_⟩:=jS.Ak.1 ha
  exact Fn ih
 | x2 bU b7 y=>
  obtain⟨_,_,_⟩:=jS.zw.1 ha
  constructor
  ·exact(cO.kQ<| Fo ih ·)
  ·exact Fp ih
lemma vO(bU b7 y:aj)[JJ:ak bU][JK:ak b7][hy:ak y]:
  x2 bU b7 y:=
 Cr _<| jS.zw.mpr ⟨JJ,JK,hy⟩
lemma rP{bU b7 kK ko}[ak bU][ak b7][ak kK][ak ko]
  (hx:bU<b7)(hy:kK<ko):P3 bU b7 kK ko:=by
 refine Bi ?_ ?_ hx
 all_goals
  intro i hi
  have:=RT hi
  refine⟨(vO ..).1,(vO ..).1,DV.2 ?_,fun h↦ ?_⟩
 ·exact((vO kK ko b7).2 hy).1 _ hi
 ·exact rP h hy
 ·exact((vO kK ko bU).2 hy).2 _ hi
 ·rw[aj.neg_lt]at h
  rw[←Dk,PY]
  exact rP h hy
termination_by (bU,b7)
decreasing_by all_goals (try rw[pL]at*);(all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
namespace aj.ak
variable{x bU b7 y kK ko:aj}
instance mul(x y:aj)[hx:ak x][hy:ak y]:ak (x*y):=
 Cr _<| jS.Ak.mpr ⟨hx,hy⟩
protected instance aN (x y a b:aj) [ak x] [ak y] [ak a] [ak b]:
  ak (aN x y a b):=
 .sub ..
lemma kp[ak bU][ak b7][ak y](he:(AB (· ≤·) bU b7)):(AB (· ≤·) (bU*y) (b7*y)):=
 cO.bR.1 ((vO ..).1 he)
lemma d6[ak x][ak kK][ak ko](he:(AB (· ≤·) kK ko)):(AB (· ≤·) (x*kK) (x*ko)):=by
 rw[H4,H4 x];exact ak.kp he
lemma Ew[ak bU][ak b7][ak kK][ak ko]
  (hx:(AB (· ≤·) bU b7))(hy:(AB (· ≤·) kK ko)):(AB (· ≤·) (bU*kK) (b7*ko)):=
 (kp hx).trans (d6 hy)
protected theorem mul_pos [ak bU] [ak b7] (h₁:0<bU) (h₂:0<b7):0<bU*b7:=by
 simpa[P3,←mk_lt_mk]using rP h₁ h₂
end aj.ak
namespace au
instance:CommRing au where
 mul:=Quotient.map₂ (fun a b↦⟨a.1*b.1,inferInstance⟩) fun _ _ h _ _↦ak.Ew h
 zero_mul:=by rintro⟨x⟩;change mk (0*x)=mk 0;simp_rw[zero_mul]
 mul_zero:=by rintro⟨x⟩;change mk (x*0)=mk 0;simp_rw[mul_zero]
 one_mul:=by rintro⟨x⟩;change mk (1*x)=mk x;simp_rw[PR]
 mul_one:=by rintro⟨x⟩;change mk (x*1)=mk x;simp_rw[mul_one]
 left_distrib:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact kQ (AZ ..)
 right_distrib:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact kQ (A0 ..)
 mul_comm:=by rintro⟨x⟩ ⟨y⟩;change mk (x*y)=mk (y*x);simp_rw[H4]
 mul_assoc:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact kQ (fh ..)
instance:Rw au:=
 .of_mul_pos (by rintro⟨x⟩ ⟨y⟩;exact ak.mul_pos)
instance:IsOrderedRing au:=IsStrictOrderedRing.toIsOrderedRing
@[simp]
lemma gn(x y:aj)[ak x][ak y]:
  R8 (x*y)=R8 x*R8 y:=
 rfl
end au
namespace aj.ak
protected theorem mul_neg_of_pos_of_neg {x y:aj} [ak x] [ak y]
  (hx:0<x) (hy:y<0):x*y<0:=
 @mul_neg_of_pos_of_neg au _ (.mk x) (.mk y) _ _ hx hy
protected theorem mul_neg_of_neg_of_pos {x y:aj} [ak x] [ak y]
  (hx:x<0) (hy:0<y):x*y<0:=
 @mul_neg_of_neg_of_pos au _ (.mk x) (.mk y) _ _ hx hy
protected theorem mul_pos_of_neg_of_neg {x y:aj} [ak x] [ak y]
  (hx:x<0) (hy:y<0):0<x*y:=
 @RH au _ _ _ _ _ _ (.mk x) (.mk y) hx hy
protected theorem mul_nonpos_of_nonpos_of_nonneg {x y:aj} [ak x] [ak y]
  (hx:x≤0) (hy:0≤y):x*y≤0:=
 @mul_nonpos_of_nonpos_of_nonneg au _ (.mk x) (.mk y) _ _ hx hy
protected theorem mul_nonneg_of_nonpos_of_nonpos {x y:aj} [ak x] [ak y]
  (hx:x≤0) (hy:y≤0):0≤x*y:=
 @mul_nonneg_of_nonpos_of_nonpos au _ _ (.mk x) (.mk y) _ _ _ _ hx hy
protected theorem zI {x y z:aj} [ak x] [ak y] [ak z]
  (hx:¬(AB (· ≤·) x 0)) (h:(AB (· ≤·) (x*y) (x*z))):(AB (· ≤·) y z):=by
 rw[←au.bR]at*
 exact mul_left_cancel₀ hx h
@[simp]
protected theorem C2 {x y z:aj} [ak x] [ak y] [ak z]
  (hx:0<x):y*x≤z*x↔y≤z:=
 mul_le_mul_iff_left₀ (a:=R8 x) (b:=R8 y) (c:=R8 z) hx
@[simp]
protected theorem vP {x y z:aj} [ak x] [ak y] [ak z]
  (hx:0<x):x*y≤x*z↔y≤z:=
 mul_le_mul_iff_right₀ (a:=R8 x) (b:=R8 y) (c:=R8 z) hx
@[simp]
protected theorem kg {x y z:aj} [ak x] [ak y] [ak z]
  (hx:0<x):y*x<z*x↔y<z:=
 mul_lt_mul_iff_left₀ (a:=R8 x) (b:=R8 y) (c:=R8 z) hx
@[simp]
protected theorem mC {x y z:aj} [ak x] [ak y] [ak z]
  (hx:0<x):x*y<x*z↔y<z:=
 mul_lt_mul_iff_right₀ (a:=R8 x) (b:=R8 y) (c:=R8 z) hx
@[simp]
protected theorem mul_le_mul_right_of_neg {x y z:aj} [ak x] [ak y] [ak z]
  (hz:z<0):x*z≤y*z↔y≤x:=
 mul_le_mul_right_of_neg (a:=R8 x) (b:=R8 y) (c:=R8 z) hz
@[simp]
protected theorem mul_pos_iff_of_pos_left {a b:aj} [ak a] [ak b]:
  0<a→(0<a*b↔0<b):=
 mul_pos_iff_of_pos_left (a:=R8 a) (b:=R8 b)
lemma vQ{x y:aj}[ak x][ak y]:(AB (· ≤·) (x*y) 0)↔(AB (· ≤·) x 0)∨(AB (· ≤·) y 0):=by
 repeat rw[←au.bR]
 exact@mul_eq_zero au _ _ (.mk x) (.mk y)
lemma k0{x y vR Ii b:aj}
  [ak x][ak y][ak vR][ak Ii][ak b](he:(AB (· ≤·) vR Ii)):
  (AB (· ≤·) (aN x y vR b) (aN x y Ii b)):=by
 simp_all[←au.bR,aN]
lemma k1{x y a Fr Ij:aj}
  [ak x][ak y][ak a][ak Fr][ak Ij](he:(AB (· ≤·) Fr Ij)):
  (AB (· ≤·) (aN x y a Fr) (aN x y a Ij)):=by
 simp_all[←au.bR,aN]
end aj.ak
end
section
open aj Set au
instance aj.ak.aQ(o:aa):ak o.aQ:=by
 rw[gI]
 simpa using fun a ha↦aj.ak.aQ a
termination_by o
namespace aa
def aM:aa↪o au:=
 .ofStrictMono (fun o↦ .mk o.aQ) fun _ _ h↦aQ.strictMono h
instance:Coe aa au where
 coe x:=aM x
@[simp]
lemma _root_.au.pz(o:aa): .mk o.aQ=o.aM:=
 rfl
@[simp] lemma ca:aM 0=0:=by simp[←au.pz]
@[simp] lemma b8:aM 1=1:=by simp[←au.pz]
@[simp]
lemma e8(a b:aa):(a+b).aM=a.aM+b.aM:=
 kQ (mx a b)
@[simp]
lemma cV(a b:aa):(a*b).aM=a.aM*b.aM:=
 kQ (my a b)
def fv:aa→+*o au where
 toFun:=aM
 map_zero':=ca
 map_one':=b8
 map_add':=e8
 map_mul':=cV
 monotone':=aM.monotone
@[simp]
lemma cp:∀n:ℕ,aM n=n:=
 map_natCast' fv b8
end aa
end
namespace au
open aj aa Order Set
def af(x:au.{u}):aa.{u}:=
 sInf (aj.af '' {c | ∃_:ak c,mk c=x})
lemma bl(x:au):
  ∃(y:aj) (_:ak y),mk y=x∧y.af=af x:=by
 simp_rw[exists_and_right]
 refine csInf_mem (s:=(aj.af '' {c | _})) (image_nonempty.2 ?_)
 exact⟨_,_,x.out_eq⟩
lemma bX(x:aj)[ak x]:af (mk x)≤x.af:=
 csInf_le' ⟨x,⟨_,rfl⟩,rfl⟩
lemma xE(x:au):x.gK.af≤x.af:=by
 obtain⟨c,_,rfl,h⟩:=bl x
 rw[←h,pP]
 exact cO.bX c
@[simp]
lemma nC:af 0=0:=by
 simpa using bX 0
@[simp]
lemma kl{x:au}:af x=0↔x=0:=by
 obtain⟨_,_,_,_⟩:=bl x
 refine⟨fun _↦ ?_, ?_⟩<;>simp_all
lemma vd(x:au):(-x).af≤x.af:=by
 obtain⟨y,_,rfl,hy⟩:=bl x
 rw[←hy,←aj.ch]
 exact bX _
@[simp]
lemma ch(x:au):(-x).af=x.af:=by
 apply(vd x).antisymm
 simpa using vd (-x)
lemma pA(x:au):x≤x.af.aM:=by
 obtain⟨y,_,rfl,hy⟩:=bl x
 rw[←hy]
 exact y.q6
@[simp]
lemma rQ(o:aa):af o.aM=o:=by
 apply PF
 ·simpa using bX o.aQ
 ·simpa using o.aM.pA
@[simp]
lemma km(n:ℕ):af n=n:=by
 simpa using rQ n
@[simp]
lemma kn(n:ℤ):af n=n.natAbs:=by
 induction n using Int.negInduction with
 | nat n=>rw[Rx,Q7,km]
 | neg ih n=>rw[Int.cast_neg,ch,Int.natAbs_neg,ih]
@[simp]
lemma yd:af 1=1:=by
 simpa using km 1
lemma _root_.aj.da.dX{x y:aj}[ak x][ak y](h:da x y):
  af (.mk y)≤af (.mk x):=by
 obtain⟨x',_,Cs,Ct⟩:=au.bl (.mk x)
 obtain⟨z,sW,x3⟩:=(h.congr (bR.1 Cs.symm)).jq
 have:=aj.ak.mP sW
 rw[←Ct,←kQ x3]
 exact(bX z).trans<| ir sW
lemma _root_.aj.da.nZ{x y:aj}[ak x][ak y](h:da x y)
  (he:¬(AB (· ≤·) x y)):af (.mk y)<af (.mk x):=by
 apply h.dX.lt_of_not_ge
 contrapose he
 obtain⟨z,_,hz,uE⟩:=bl (.mk x)
 rw[←uE]at he
 rw[eq_comm,bR]at hz
 exact hz.trans<| (h.congr hz).iu fun w _ hw↦
  he.trans (hw.dX.trans<| bX _)
lemma rp{st:aC→Se au.{u}}{z:au}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{H:∀x∈st .left,∀y∈st .right,x<y}
  (hL:∀x∈st .left,x<z)(hR:∀y∈st .right,z<y):(RP st (by first | trivial | assumption | aesop)).af≤z.af:=by
 rw[jR,←out_eq z]
 generalize_proofs
 apply aj.da.dX
 simp_all[aj.da]
lemma l0{st:aC→Se au.{u}}{z:au}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{H:∀x∈st .left,∀y∈st .right,x<y}
  (hL:∀x∈st .left,x<z)(hR:∀y∈st .right,z<y)(h:(RP st (by first | trivial | assumption | aesop))≠z):
  (RP st (by first | trivial | assumption | aesop)).af<z.af:=by
 rw[jR,←out_eq z]
 generalize_proofs
 apply aj.da.nZ
 ·simp_all[aj.da]
 ·rwa[←bR,←jR,out_eq,eq_comm]
lemma cq{s t:Se au.{u}}{z:au}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  (hL:∀x∈s,x<z)(hR:∀y∈t,z<y):(RP (RR s t) (by first | trivial | assumption | aesop)).af≤z.af:=
 rp hL hR
lemma fG{s t:Se au.{u}}{z:au}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  (hL:∀x∈s,x<z)(hR:∀y∈t,z<y)(h:(RP (RR s t) (by first | trivial | assumption | aesop))≠z):
  (RP (RR s t) (by first | trivial | assumption | aesop)).af<z.af:=
 l0 hL hR h
lemma oR{st:aC→Se au.{u}}{z:au}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{H:∀x∈st .left,∀y∈st .right,x<y}
  (hL:∀x∈st .left,x<z)(hR:∀y∈st .right,z<y)
  (h:∀w,(∀x∈st .left,x<w)→(∀y∈st .right,w<y)→z.af≤w.af):
  (RP st (by first | trivial | assumption | aesop))=z:=by
 by_contra hz
 exact(l0 hL hR hz).not_ge<|
  h _ (fun x↦oQ) (fun x↦os)
lemma j6{s t:Se au.{u}}{z:au}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  (hL:∀x∈s,x<z)(hR:∀y∈t,z<y)
  (h:∀w,(∀x∈s,x<w)→(∀y∈t,w<y)→z.af≤w.af):
  (RP (RR s t) (by first | trivial | assumption | aesop))=z:=
 oR hL hR h
lemma wO{st:aC→Se au.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]{H:∀x∈st left,∀y∈st right,x<y}:
  (RP st (by first | trivial | assumption | aesop)).af≤ sSup ((fun x=>af x+1)'' iUnion st):=by
 choose f NC LC LD using bl
 have:ak (RP (fun p=>f '' st p) ⟨⟩):=by
  rw[gI]
  simp_rw[cC,Qz]
  refine⟨fun x hx y hy=> ?_,fun p x _=>NC x⟩
  rw[←mk_lt_mk,LC x,LC y]
  exact H x hx y hy
 calc
  _=_:=Lt af<| by
   rw[←Aj,mA,pP,cO.mw]
   simp_rw[QG,←pP,LC]
  _≤_:=bX (RP (fun p=>f '' st p) ⟨⟩)
  _=_:=by simp_rw[aj.y6,image_iUnion,QG,LD]
lemma iU{s t:Se au.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}:
  (RP (RR s t) (by first | trivial | assumption | aesop)).af≤
    max (sSup ((fun x=>af x+1)'' s)) (sSup ((fun x=>af x+1)'' t)):=by
 grw [wO]
 rw[←sUnion_range,aC.Cc,sUnion_pair,Rb,
  csSup_union' (bddAbove_of_small _) (bddAbove_of_small _)]
lemma c2{o:aa}
  {x y:au}(hx:af x=o)(hy:af y=o)(nf:x<y):
  af (RP (RR {x} {y}) (by first | trivial | assumption | aesop))<o:=by
 obtain⟨x,nx,rfl,Ct⟩:=bl x
 obtain⟨y,ny,rfl,Cu⟩:=bl y
 have nxy:(RP (RR {x} {y}) ⟨⟩).ak:=by rw[gI];aesop
 have M3:mk (RP (RR {x} {y}) ⟨⟩)=(RP (RR {mk x} {mk y}) (by simpa)):=by simp[oq]
 by_contra JL
 apply nf.ne
 rw[bR]
 apply da.antisymm
 ·constructor
  ·intro z x3 Ex
   have:=RT x3
   have sW:¬z≤x:=by
    intro sW
    apply hx.not_lt
    grw [bR.2 ⟨Ex,sW⟩,bX,bz x3,Cu,hy]
   have LF:z.da (RP (RR {x} {y}) ⟨⟩):=by
    constructor
    ·rwa[bd,Set.jz]
    ·rw[a7,Set.jz]
     exact sD x3
   obtain⟨w,Bf,Ik⟩:=LF.jq
   apply JL
   have:=ak.mP Bf
   grw [←M3,←bR.2 Ik,bX,ir Bf,
    bz x3,Cu,hy]
  ·intro z hz
   exact((mk_lt_mk.1 nf).trans (ak.cF hz)).not_ge
 ·constructor
  ·intro z hz
   exact((ak.c1 hz).trans (mk_lt_mk.1 nf)).not_ge
  ·intro z sW x3
   have:=RT sW
   have w9:¬y≤z:=by
    intro w9
    apply hy.not_lt
    grw [bR.2 ⟨w9,x3⟩,bX,bz sW,Ct,hx]
   have LF:z.da (RP (RR {x} {y}) ⟨⟩):=by
    constructor
    ·rw[bd,Set.jz]
     exact vF sW
    ·rwa[a7,Set.jz]
   obtain⟨w,Bf,Ik⟩:=LF.jq
   apply JL
   have:=ak.mP Bf
   grw [←M3,←bR.2 Ik,bX,ir Bf,
    bz sW,Ct,hx]
lemma zJ{x:au}:af x=1↔x=1∨x=-1:=by
 constructor
 ·intro hx
  obtain⟨x,nx,rfl,Ct⟩:=bl x
  have h:∀p,∀y∈x.aB p,y=0:=fun p y hy↦by
   have:=bz hy
   rwa[Ct,hx,aa.lt_one_iff,aj.kl]at this
  have hs:∀p,0∉x.aB p→x.aB p=∅:=fun p hp↦
   RM.2 fun y hy↦hp (h p y hy▸hy)
  have ht:∀p,0∈x.aB p→x.aB p={0}:=fun p hp↦
   Set.eq_singleton_iff_unique_mem.2 ⟨hp,h p⟩
  by_cases hl:0∈(RS .left x)<;>by_cases hr:0∈(RS .right x)
  ·exact absurd (ak.fD hl hr) (Ql _)
  ·have:x=1:=by apply aj.ext;intro p;cases p<;>simp[ht _ hl,hs _ hr]
   left;simp[this]
  ·have:x=-1:=by apply aj.ext;intro p;cases p<;>simp[hs _ hl,ht _ hr]
   right;simp[this]
  ·have:x=0:=by apply aj.ext;intro p;cases p<;>simp[hs _ hl,hs _ hr]
   have h0:=Ct.trans hx
   rw[this,aj.nC]at h0
   exact absurd h0 zero_ne_one
 ·rintro(rfl | rfl)<;>simp
lemma zK{x:au}:af x≤1↔x=0∨x=1∨x=-1:=by
 rw[le_one_iff,zJ,kl]
instance lZ(o:aa.{u}):Sm.{u} {x | af x≤o}:=by
 have h₁:{x | af x≤o}⊆gK ⁻¹' {x | x.af≤o}:=by
  intro x hx
  exact x.xE.trans hx
 have h₂:=Set.restrictPreimage_injective {x | x.af≤o} gK.injective
 have:Sm.{u} (gK ⁻¹' {x | x.af≤o}):=small_of_injective h₂
 exact QH h₁
instance lY(o:aa.{u}):Sm.{u} {x | af x<o}:=by
 refine QH (?_:{x:au | x.af<o}⊆{x:au | x.af≤o})
 simp+contextual [le_of_lt]
end au
lemma qk{α β:Type*}[PartialOrder α][Preorder β]{x y:α}
  {f:α→β}(h:x<y→f x<f y)(nf:x≤y):f x≤f y:=by
 obtain rfl | h':=nf.eq_or_lt
 ·rfl
 ·exact(h h').le
lemma yi{n:ℕ}(h:n∈Sb 2):0<n:=by
 obtain⟨n,rfl⟩:=h
 exact pow_pos (Nat.succ_pos 1) n
lemma vs{n:ℕ}(h:n∈Sb 2):n≠0:=
 (yi h).ne'
lemma s0{m n:ℕ}
  (hm:m∈Sb 2)(hn:n∈Sb 2):m∣n↔m≤n:=by
 obtain⟨m,rfl⟩:=hm
 obtain⟨n,rfl⟩:=hn
 simp_all[pow_dvd_pow_iff,pow_le_pow_iff_right₀]
namespace Dyadic
instance:Coe Do Rat where
 coe:=toRat
alias coe_le_coe:=toRat_le_toRat_iff
alias jT:=RD
@[simp] alias yj:=toRat_inj
abbrev num (x:Do):ℤ:=x.toRat.num
abbrev den (x:Do):ℕ:=x.toRat.den
lemma den_ne_zero(x:Do):x.den≠0:=Rat.den_ne_zero x
lemma den_pos (x:Do):0<x.den:=Rat.den_pos x
lemma Dl(x:Do):1≤x.den:=x.den_pos
lemma fH(x:Do):x.den∈Sb 2:=by
 fun_cases toRat x with
 | case1
 | case3=>exact one_mem _
 | case2=>apply pow_mem;exact Submonoid.mem_powers 2
lemma dd(x:Do):
  x.den=2^(x.precision.getD 0).toNat:=by
 cases x with
 | zero=>rfl
 | ofOdd n k hn=>
  cases k with
  | ofNat k=>rfl
  | negSucc k=>rfl
lemma yk{x:Do}:x.precision=none↔x=0:=by
 cases x<;>simp
lemma s3{x:Do}:x.precision.isSome=true↔x≠0:=
 Option.isSome_iff_ne_none.trans Dyadic.yk.not
lemma gL{x:Do}(hx:x.den≠1):
  x.precision.isSome=true:=
 x.s3.mpr (mt (by rintro rfl;rfl) hx)
@[simp]
lemma lN{x:Do}:x.den≤1↔x.den=1:=by
 simp_rw[Nat.le_one_iff_eq_zero_or_eq_one,x.den_ne_zero,false_or]
@[simp]
lemma B5{x:Do}:1<x.den↔x.den≠1:=by
 simp[←lN]
lemma ql{x y:Do}(h:x.den<y.den):y.den≠1:=by
 simpa using(Dl x).trans_lt h
lemma ext{x y:Do}(h:(x:ℚ)=y):x=y:=toRat_inj.1 h
alias qm:=toRat_natCast
@[simp] lemma Jj(n:ℕ):(ofNat(n):Do).toRat=n:=
 toRat_natCast n
alias jB:=toRat_intCast
@[simp] lemma num_intCast(n:ℤ):(n:Do).num=n:=
 Lt Rat.num (jB n)
@[simp] lemma den_intCast(n:ℤ):(n:Do).den=1:=
 Lt Rat.den (jB n)
@[simp] lemma Fs{x:ℤ}{y:Do}:x<y.toRat↔x<y:=by rw[←jT,jB]
@[simp] lemma Ft{x:Do}{y:ℤ}:x.toRat<y↔x<y:=by rw[←jT,jB]
instance:Inhabited Do:=⟨0⟩
@[simp] lemma yl:(0:Do).toRat=0:=rfl
@[simp] lemma JM:(0:Do).num=0:=rfl
@[simp] lemma JN:(0:Do).den=1:=rfl
@[simp] lemma qn{x:Do}:0<x.toRat↔0<x:=RD (x:=0)
@[simp] lemma Ho{x:Do}:0≤x.toRat↔0≤x:=toRat_le_toRat_iff (x:=0)
@[simp] lemma Hp{x:Do}:x.toRat<0↔x<0:=RD (y:=0)
@[simp] lemma K5:(1:Do).toRat=1:=rfl
@[simp] lemma K6:(1:Do).num=1:=rfl
@[simp] lemma K7:(1:Do).den=1:=rfl
instance:Nontrivial Do where
 exists_pair_ne:=⟨0,1,by decide⟩
@[simp] lemma DX(x:Do):(-x).num=-x.num:=Lt Rat.num (toRat_neg x)
@[simp] lemma z5(x:Do):(-x).den=x.den:=(Lt Rat.den (toRat_neg x):)
alias DY:=toRat_neg
alias BK:=toRat_add
alias qa:=toRat_mul
lemma Dm{r:Do}{n:ℕ}(h:r≤n):r.toRat≤n:=by
 rw[←qm];exact toRat_le_toRat_iff.2 h
instance:SMul Nat Do where
 smul x y:=x*y
lemma Bj(x:ℕ)(y:Do):(x•y).toRat=x•y.toRat:=
 (qa x y).trans (by simp)
instance:SMul Int Do where
 smul x y:=x*y
lemma Bk(x:ℤ)(y:Do):(x•y).toRat=x•y.toRat:=
 (qa x y).trans (by simp)
def GF:Do:=(1:Do)>>>1
@[simp] lemma JO:GF.toRat=2⁻¹:=(Rat.inv_def 2).symm
@[simp] lemma JP:GF.num=1:=rfl
@[simp] lemma K8:GF.den=2:=rfl
protected def mkRat (m:ℤ) {n:ℕ} (h:n∈Sb 2):Do:=
 ofIntWithPrec m (Submonoid.log ⟨n,h⟩)
@[simp]
lemma kq(m:ℤ){n:ℕ}(h:n∈Sb 2):
  (Dyadic.mkRat m h).toRat=mkRat m n:=by
 rw[Dyadic.mkRat,toRat_ofIntWithPrec_eq_mul_two_pow,zpow_neg,
  ←Nat.cast_two,zpow_natCast,←Nat.cast_pow,←Submonoid.pow_coe,
  Submonoid.pow_log_eq_self,Ra,div_eq_mul_inv]
@[simp] lemma rR(x:Do):Dyadic.mkRat x.num x.fH=x:=by apply Dyadic.ext;simp
@[simp]
lemma mkRat_one(m:ℤ)(h:1∈Sb 2):Dyadic.mkRat m h=m:=by
 apply Dyadic.ext;simp[Rat.mkRat_one]
@[simp]
lemma rS{m n:ℤ}{k:ℕ}(h₁ h₂:k∈Sb 2):
  Dyadic.mkRat m h₁<Dyadic.mkRat n h₂↔m<n:=by
 have hk:0<(k:ℚ):=by
  rw[Rat.natCast_pos,Nat.pos_iff_ne_zero]
  obtain⟨n,rfl⟩:=h₁
  simp
 rw[←jT]
 simp[Ra,div_lt_div_iff_of_pos_right hk]
instance:L1 Do where
 le_refl:=Dyadic.le_refl
 le_trans:=@Dyadic.le_trans
 le_antisymm:=@Dyadic.le_antisymm
 le_total:=Dyadic.le_total
 lt_iff_le_not_ge:=Std.LawfulOrderLT.lt_iff
 toDecidableLE:=Dyadic.instDecidableLE
 toDecidableLT:=Dyadic.instDecidableLT
 toDecidableEq:=instDecidableEqDyadic
@[simp]
lemma Aq{m n:ℤ}{k:ℕ}(h₁ h₂:k∈Sb 2):
  Dyadic.mkRat m h₁≤Dyadic.mkRat n h₂↔m≤n:=
 le_iff_le_iff_lt_iff_lt.2 (rS h₁ h₂)
lemma vS{m n:ℤ}{k:ℕ}(h₁ h₂:k∈Sb 2):
  Dyadic.mkRat m h₁+Dyadic.mkRat n h₂= .mkRat (m+n) h₁:=by
 apply Dyadic.ext;simp[Ra,add_div]
instance:CommRing Do where
 add_assoc:=add_assoc
 zero_add:=Dyadic.zero_add
 add_zero:=Dyadic.add_zero
 add_comm:=add_comm
 mul_comm:=mul_comm
 left_distrib:=mul_add
 right_distrib:=add_mul
 zero_mul:=Dyadic.zero_mul
 mul_zero:=Dyadic.mul_zero
 mul_assoc:=mul_assoc
 one_mul:=one_mul
 mul_one:=mul_one
 neg_add_cancel:=neg_add_cancel
 sub_eq_add_neg _ _:=rfl
 natCast_succ _:=by
  rw[←yj,qm,Rat.natCast_add,BK,qm]
  rfl
 intCast_negSucc _:=by
  rw[←yj,jB,DY,qm,←Rx,
   ←Rat.intCast_neg,Int.neg_ofNat_succ]
 nsmul n x:=n•x
 nsmul_zero x:=by apply Dyadic.ext;simp[Bj]
 nsmul_succ n x:=by apply Dyadic.ext;simp[add_one_mul,Bj]
 zsmul n x:=n•x
 zsmul_zero' x:=by apply Dyadic.ext;simp[Bk]
 zsmul_succ' n x:=by apply Dyadic.ext;simp[add_one_mul,Bk]
 zsmul_neg' n x:=by
  change _*_=-(_*_)
  rw[←neg_mul,←yj,qa,qa,jB,DY,jB,
   ←Rat.intCast_neg,Int.neg_ofNat_succ]
 npow n x:=x^n
 npow_zero x:=by apply Dyadic.ext;simp
 npow_succ n x:=by apply Dyadic.ext;simp[Qs]
instance:Rw Do where
 add_le_add_left:=by simp[←toRat_le_toRat_iff]
 le_of_add_le_add_left:=by simp[←toRat_le_toRat_iff]
 mul_lt_mul_of_pos_left x hx y z h:=by
  rw[←jT]at hx h⊢
  rw[qa,qa]
  rw[yl]at hx
  exact Ru h hx
 mul_lt_mul_of_pos_right x hx y z h:=by
  rw[←jT]at hx h⊢
  rw[qa,qa]
  rw[yl]at hx
  exact Qx h hx
 zero_le_one:=by decide
instance:DenselyOrdered Do where
 dense x y h:=by
  use GF*(x+y)
  simp_rw[←jT]at*
  constructor
  ·simpa[inv_mul_eq_div]using left_lt_add_div_two.2 h
  ·simpa[inv_mul_eq_div]using add_div_two_lt_right.2 h
instance:Archimedean Do where
 arch x y h:=by
  rw[←jT,yl]at h
  obtain⟨n,hn⟩:=exists_lt_nsmul h x.toRat
  refine⟨n, ?_⟩
  rw[←coe_le_coe,QR,qa,qm,←QR]
  exact hn.le
lemma Cv{x:Do}(hx:x.den≠1):Even x.den:=by
 obtain⟨n,hn⟩:=x.fH
 rw[←hn]
 cases n
 ·simp_all
 ·rw[even_iff_two_dvd]
  exact dvd_mul_left ..
lemma ym{x:Do}(hx:x.den≠1):Odd x.num:=by
 rw[←Int.not_even_iff_odd]
 have hd:=Cv hx
 rw[even_iff_two_dvd]at*
 rw[←Int.natAbs_dvd_natAbs]
 exact(Nat.not_coprime_of_dvd_of_dvd one_lt_two · hd x.toRat.reduced)
lemma cN{x:Do}(hx:x.den=1):x.num=x:=by
 apply Dyadic.ext
 rw[jB]
 exact Rat.coe_int_num_of_den_eq_one hx
lemma BL(x:ℤ){n:ℕ}(hn:n≠0):(mkRat x n).den≤n:=by
 rw[←Rat.normalize_eq_mkRat hn,Rat.normalize_eq hn]
 exact Nat.div_le_self n _
lemma uL{x:Do}{n:ℤ}(hn:2∣n)(hd:x.den≠1):
  (mkRat n x.den).den<x.den:=by
 rw[←Rat.normalize_eq_mkRat x.den_ne_zero,Rat.normalize_eq]
 apply Nat.div_lt_self x.den_pos
 apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ x.den_pos) (Nat.dvd_gcd _ (Cv hd).two_dvd)
 rwa[←Int.natAbs_dvd_natAbs]at hn
lemma zM{x:Do}(hx:x.den≠1):(x+x).den<x.den:=by
 suffices x+x=Dyadic.mkRat (2*x.num) x.fH by
  rw[this,den,Dyadic.kq]
  exact uL (Int.dvd_mul_right 2 x.num) hx
 apply Dyadic.ext
 simp[Ra,Rat.num_div_den,mul_div_assoc,←two_mul]
lemma rT{x:Do}{n:ℕ}(h:x.den≤n)(hn:n∈Sb 2):
  ∃m,x= .mkRat m hn:=by
 use x.num*(n/x.den)
 apply Dyadic.ext
 rw[←x.rR,kq,kq,
  Rat.mkRat_eq_iff x.den_ne_zero (vs hn),rR,Int.mul_assoc]
 congr
 exact(RE ((s0 x.fH hn).2 h)).symm
lemma vT{x y:Do}(h:x.den≤y.den):(x+y).den≤y.den:=by
 obtain⟨n,hn⟩:=rT h y.fH
 conv_lhs=>rw[←y.rR,hn,vS]
 rw[den,Dyadic.kq]
 exact BL _ y.den_ne_zero
def Dn:Do→+*ℚ where
 toFun:=Dyadic.toRat
 map_zero':=rfl
 map_one':=rfl
 map_add':=BK
 map_mul':=qa
end Dyadic
section
open aj
instance{x y:aj}[ak x][ak y⁻¹]:ak (x/y):= .mul ..
instance{x y a:aj}[ak x][ak y][ak y⁻¹][ak a]:
  ak (mT x y a):=
 .mul ..
lemma vU{x:aj}[ak x⁻¹](hx:0<x):0<x⁻¹:=
 ak.c1 (kk hx)
lemma au.DZ(x y:aj)[ak x][ak y⁻¹]:
  R8 (x/y)=R8 x*R8 y⁻¹:=rfl
lemma i8(x:aj){y:aj}(hy:(AB (· ≤·) (y*y⁻¹) 1))(a:aj)
  [ak x][ak y][ak y⁻¹][ak a]:
  (AB (· ≤·) (1-x*mT x y a) ((1-x*a)*(y-x)/y)):=by
 rw[←au.bR]at*
 dsimp[mT,au.DZ]at*
 simp only[PR,P8,P7,hy]
 ring
lemma k2(x:aj){y:aj}(hy:(AB (· ≤·) (y*y⁻¹) 1))(a:aj)
  [ak x][ak x⁻¹][ak y][ak y⁻¹][ak a]:
  (AB (· ≤·) (aN x x⁻¹ y a) (1+(x⁻¹-mT x y a)*y)):=by
 rw[H4]at hy
 rw[←au.bR]at*
 dsimp[aN,mT,au.DZ]at*
 simp only[P8,P7,neg_mul,QJ,hy]
 ring
lemma BM(x y:aj){a b:aj}[ak y][ak a][ak b]
  (ha:a≤0)(hb:b≤y):aN x y a b≤x*b:=by
 rw[aN,←cO.mk_le_mk]
 dsimp
 have:R7 (a*y)-R7 (a*b)≤0:=by
  rw[←cO.xw]
  apply ak.mul_nonpos_of_nonpos_of_nonneg ha
  rwa[aj.sub_nonneg]
 rw[←Q1 (R7 (x*b))]at this
 convert this using 1<;>abel
lemma BN(x y:aj){a b:aj}[ak y][ak a][ak b]
  (ha:a≤0)(hb:y≤b):x*b≤aN x y a b:=by
 rw[aN,←cO.mk_le_mk]
 dsimp
 have:0≤R7 (a*y)-R7 (a*b):=by
  rw[←cO.xw]
  apply ak.mul_nonneg_of_nonpos_of_nonpos ha
  rwa[aj.sub_nonpos]
 rw[←Q1 (R7 (x*b))]at this
 convert this using 1<;>abel
lemma gp{x:aj}[ak x](hx:0<x)
  (hl:∀y∈(RS .left x),0<y→ak y⁻¹)(hr:∀y∈(RS .right x),ak y⁻¹):
  (∀p,∀y∈x⁻¹.aB p,ak y):=by
 refine C3 hx ak.zero fun p₁ x8 y hy oD _ _ _↦ ?_
 have:=RT oD
 cases p₁<;>cases x8
 all_goals
  first
  | have:=hl _ oD hy
  | have:=hr _ oD
  infer_instance
lemma n0{x:aj}[ak x](hx:0<x)
  (hl:∀y∈(RS .left x),0<y→ak y⁻¹)(hr:∀y∈(RS .right x),ak y⁻¹)
  (Ar:∀y∈(RS .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(uM:∀y∈(RS .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  (∀y∈(RS .left (x⁻¹)),x*y<1)∧(∀y∈(RS .right (x⁻¹)),1<x*y):=by
 suffices∀p y,y∈x⁻¹.aB p→p.cases (x*y<1) (1<x*y) by
  exact⟨this left,this right⟩
 apply C3 (P:=fun p y hy↦p.cases (x*y<1) (1<x*y)) hx
 ·simp
 rintro(_ | _) (_ | _) y hy oD a ha h<;>dsimp
 ·have:=RT oD
  have:=hr y oD
  have:=gp hx hl hr left a ha
  rw[←aj.sub_pos]
  grw [i8 x (uM y oD) a]
  apply ak.mul_pos (ak.mul_pos _ _) (vU hy)
  ·rwa[aj.sub_pos]
  ·rw[aj.sub_pos]
   exact ak.cF oD
 ·have:=RT oD
  have:=hl y oD hy
  have:=gp hx hl hr left a ha
  rw[←aj.sub_neg]
  grw [i8 x (Ar y oD hy) a]
  apply ak.mul_neg_of_neg_of_pos (ak.mul_neg_of_pos_of_neg _ _) (vU hy)
  ·rwa[aj.sub_pos]
  ·rw[aj.sub_neg]
   exact ak.c1 oD
 ·have:=RT oD
  have:=hl y oD hy
  have:=gp hx hl hr right a ha
  rw[←aj.sub_pos]
  grw [i8 x (Ar y oD hy) a]
  apply ak.mul_pos (ak.mul_pos_of_neg_of_neg _ _) (vU hy)
  ·rwa[aj.sub_neg]
  ·rw[aj.sub_neg]
   exact ak.c1 oD
 ·have:=RT oD
  have:=hr y oD
  have:=gp hx hl hr right a ha
  rw[←aj.sub_neg]
  grw [i8 x (uM y oD) a]
  apply ak.mul_neg_of_neg_of_pos (ak.mul_neg_of_neg_of_pos _ _) (vU hy)
  ·rwa[aj.sub_neg]
  ·rw[aj.sub_pos]
   exact ak.cF oD
lemma vV{x:aj}[ak x](hx:0<x)
  (hl:∀y∈(RS .left x),0<y→ak y⁻¹)(hr:∀y∈(RS .right x),ak y⁻¹)
  (Ar:∀y∈(RS .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(uM:∀y∈(RS .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  ak x⁻¹:=by
 obtain⟨Hl,Hr⟩:=n0 hx hl hr Ar uM
 have H':=gp hx hl hr
 refine ak.mk (fun y hy z hz↦ ?_) H'
 have:=H' _ y hy
 have:=H' _ z hz
 exact(ak.mC hx).1<| (Hl y hy).trans (Hr z hz)
lemma yo{x:aj}[ak x](hx:0<x)
  (hl:∀y∈(RS .left x),0<y→ak y⁻¹)(hr:∀y∈(RS .right x),ak y⁻¹)
  (Ar:∀y∈(RS .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(uM:∀y∈(RS .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  (∀y∈(RS .left (x*x⁻¹)),y<1)∧(∀y∈(RS .right (x*x⁻¹)),1<y):=by
 have:=vV hx hl hr Ar uM
 obtain H:=gp hx hl hr
 rw[b9,b9]
 refine⟨?_, ?_⟩<;>rintro(_ | _)
 all_goals
  intro y oD a ha
  have:=RT oD;have:=RT ha
  have:=H _ a ha
  try(have:=hr y oD;have hy:=hx.trans (ak.cF oD))
 ·obtain hy | hy:=ak.lt_or_ge 0 y
  ·have:=hl y oD hy
   grw [k2 x (Ar y oD hy) a]
   rw[Fg,←R6]
   grw [aj.mv]
   apply ak.mul_neg_of_neg_of_pos _ hy
   rw[aj.sub_neg]
   exact ak.cF (ew (p₁:=left) hx hy oD ha)
  ·apply(BM _ _ hy (ak.c1 ha).le).trans_lt
   exact(n0 hx hl hr Ar uM).1 a ha
 ·grw [k2 x (uM y oD) a]
  rw[Fg,←R6]
  grw [aj.mv]
  apply ak.mul_neg_of_neg_of_pos _ hy
  rw[aj.sub_neg]
  exact ak.cF (ew (p₁:=right) hx hy oD ha)
 ·obtain hy | hy:=ak.lt_or_ge 0 y
  ·have:=hl y oD hy
   grw [k2 x (Ar y oD hy) a]
   rw[Fg,←R1]
   grw [aj.mv]
   apply ak.mul_pos _ hy
   rw[aj.sub_pos]
   apply ak.c1 (ew (p₁:=right) hx hy oD ha)
  ·apply((n0 hx hl hr Ar uM).2 a ha).trans_le
   exact BN _ _ hy (ak.cF ha).le
 ·grw [k2 x (uM y oD) a]
  rw[Fg,←R1]
  grw [aj.mv]
  apply ak.mul_pos _ hy
  rw[aj.sub_pos]
  exact ak.c1 (ew (p₁:=left) hx hy oD ha)
lemma BO{x:aj}[ak x](hx:0<x)
  (hl:∀y∈(RS .left x),0<y→ak y⁻¹)(hr:∀y∈(RS .right x),ak y⁻¹)
  (Ar:∀y∈(RS .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(uM:∀y∈(RS .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  (AB (· ≤·) (x*x⁻¹) 1):=by
 obtain⟨Hl,Hr⟩:=yo hx hl hr Ar uM
 have:=vV hx hl hr Ar uM
 apply ye ⟨fun z hz↦(Hl z hz).not_ge,fun z hz↦(Hr z hz).not_ge⟩
 rw[ak.vQ,not_or]
 exact⟨hx.not_antisymmRel_symm,(vU hx).not_antisymmRel_symm⟩
lemma tz{x:aj}[ak x](hx:0<x):ak x⁻¹∧(AB (· ≤·) (x*x⁻¹) 1):=by
 have K9:∀y∈(RS .left x),0<y→ak y⁻¹∧(AB (· ≤·) (y*y⁻¹) 1):=
  fun y hy qb↦have:=ak.aw hy;tz qb
 have La:∀y∈(RS .right x),ak y⁻¹∧(AB (· ≤·) (y*y⁻¹) 1):=
  fun y hy↦have:=ak.aw hy;tz (hx.trans (ak.cF hy))
 have hl:=fun y hy qb↦(K9 y hy qb).1
 have hr:=fun y hy↦(La y hy).1
 have Ar:=fun y hy qb↦(K9 y hy qb).2
 have uM:=fun y hy↦(La y hy).2
 exact⟨vV hx hl hr Ar uM,BO hx hl hr Ar uM⟩
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
namespace aj.ak
protected instance inv (x:aj) [ak x]:ak x⁻¹:=by
 obtain h | h | h:=ak.oM x 0
 ·rw[←aj.vG]at h
  simpa using(tz h).1
 ·simp[lX h]
 ·exact(tz h).1
protected instance div (x y:aj) [ak x] [ak y]:ak (x/y):= .mul ..
protected instance ratCast (q:ℚ):ak q:= .div ..
protected theorem mul_inv_cancel {x:aj} [ak x] (hx:¬(AB (· ≤·) x 0)):(AB (· ≤·) (x*x⁻¹) 1):=by
 obtain h | h | h:=ak.oM x 0
 ·rw[←aj.vG]at h
  simpa using(tz h).2
 ·contradiction
 ·exact(tz h).2
lemma Ey{x y:aj}[ak x][ak y](he:(AB (· ≤·) x y)):(AB (· ≤·) (x⁻¹) (y⁻¹)):=by
 by_cases hy:(AB (· ≤·) y 0)
 ·rw[lX hy,lX (he.trans hy)]
 ·have hx:=(hy<| he.symm.trans ·)
  have:=(ak.mul_inv_cancel hx).trans (ak.mul_inv_cancel hy).symm
  rw[←(ak.kp he).antisymmRel_congr_right]at this
  exact ak.zI hx this
end aj.ak
namespace au
instance:Field au where
 inv:=Quotient.map (fun x↦⟨x⁻¹,by infer_instance⟩) fun _ _↦ak.Ey
 mul_inv_cancel:=by rintro⟨a⟩ h;exact kQ (ak.mul_inv_cancel (bR.not.1 h))
 inv_zero:=by change mk 0⁻¹=_;simp
 qsmul:=_
 nnqsmul:=_
@[simp] lemma LG(x:aj)[ak x]:mk x⁻¹=(mk x)⁻¹:=rfl
@[simp] lemma mk_div(x y:aj)[ak x][ak y]:mk (x/y)=mk x/mk y:=rfl
@[simp]
lemma Il(q:ℚ):mk q=q:=by
 conv_rhs=>rw[←q.num_div_den]
 simp[vL]
end au
namespace aj
namespace ak
protected theorem As {x y z:aj} [ak x] [ak y] [ak z] (hz:0<z):
  x<y/z↔x*z<y:=by
 simp_all[←RU,lt_div_iff₀]
protected theorem Cw {x y z:aj} [ak x] [ak y] [ak z] (hz:0<z):
  x<y/z↔z*x<y:=by
 simp_all[←RU,lt_div_iff₀']
protected theorem At {x y z:aj} [ak x] [ak y] [ak z] (hy:0<y):
  x/y<z↔x<z*y:=by
 simp_all[←RU,div_lt_iff₀]
protected theorem vW {x y z:aj} [ak x] [ak y] [ak z] (hz:0<y):
  x/y<z↔x<y*z:=by
 simp_all[←RU,div_lt_iff₀']
protected theorem lt_div_iff_of_neg {x y z:aj} [ak x] [ak y] [ak z]
  (hz:z<0):x<y/z↔y<x*z:=by
 simp_all[←RU,lt_div_iff_of_neg]
protected theorem div_lt_iff_of_neg {x y z:aj} [ak x] [ak y] [ak z]
  (hy:y<0):x/y<z↔z*y<x:=by
 simp_all[←RU,div_lt_iff_of_neg]
end ak
@[simp]
lemma Im{m n:ℚ}:(m:aj)≤n↔m≤n:=by
 simp[←RW]
@[simp]
lemma ratCast_lt{m n:ℚ}:(m:aj)<n↔m<n:=by
 simp[←RU]
lemma e5(n:ℤ):(AB (· ≤·) ((n:ℚ):aj) n):=by
 simp[←au.bR]
lemma sH(m n:ℚ):(AB (· ≤·) ((m+n:ℚ):aj) (m+n)):=by
 simp[←au.bR]
lemma g1(m n:ℚ):(AB (· ≤·) ((m-n:ℚ):aj) (m-n)):=by
 simp[←au.bR]
lemma g2(m n:ℚ):(AB (· ≤·) ((m/n:ℚ):aj) (m/n)):=by
 simp[←au.bR]
@[simp]
lemma EX{q:ℚ}:0<(q:aj)↔0<q:=by
 simpa using ratCast_lt (m:=0)
@[simp]
lemma EY{q:ℚ}:(q:aj)<0↔q<0:=by
 simpa using ratCast_lt (n:=0)
lemma mU{n:ℕ}:
  (∀p,∀x∈aB.{u} p n⁻¹,∃q:ℚ,(AB (· ≤·) x q)):=by
 cases n with
 | zero=>simp
 | succ n=>
  refine C3 (by simpa using Af.2 n.succ_pos) ⟨0,by simp⟩ ?_
  rintro(_ | _) (_ | _)<;>try(· simp)
  all_goals
   dsimp
   simp_rw[Qo,Qj,om,forall_exists_index]
   rintro _ hn rfl x hx q hq
   use (1+-q)/n
   have:=RT hx
   simp_all[mT,←au.bR]
lemma jj{q:ℚ}:
  (∀x∈(RS .left (q:aj.{u})),∃r:ℚ,(AB (· ≤·) x r))∧(∀x∈(RS .right (q:aj.{u})),∃r:ℚ,(AB (· ≤·) x r)):=by
 constructor
 all_goals
  rw[vL]
  simp only[aj.div_eq_mul_inv,b9,b9]
  obtain⟨m,n,hn,_⟩:=q
  rintro(_ | _)
  all_goals
  ·intro x hx y hy
   first |
    obtain⟨k,_,rfl⟩:=ni hx |
    obtain⟨k,_,rfl⟩:=mS hx
   obtain⟨q,hq⟩:=mU _ _ hy
   use k*(n:ℚ)⁻¹+m*q-k*q
   have:=RT hy;have:=RT hx
   simp_all[aN,←au.bR]
lemma dt{q:ℚ}{x:aj}(hx:x∈(RS .left q)):
  ∃r:ℚ,r<q∧(AB (· ≤·) x r):=by
 obtain⟨r,hr⟩:=jj.1 x hx
 refine⟨r, ?_,hr⟩
 rw[←ratCast_lt]
 grw [←hr]
 simpa using ak.c1 hx
lemma dj{q:ℚ}{x:aj}(hx:x∈(RS .right q)):
  ∃r:ℚ,q<r∧(AB (· ≤·) x r):=by
 obtain⟨r,hr⟩:=jj.2 x hx
 refine⟨r, ?_,hr⟩
 rw[←ratCast_lt]
 grw [←hr]
 simpa using ak.cF hx
end aj
end
section
open aj
namespace Dyadic
def dK(x:Do):Do:=
 .mkRat (x.num-1) x.fH
def d3(x:Do):Do:=
 .mkRat (x.num+1) x.fH
lemma jE{x:Do}(h:x.den≠1):(dK x).den<x.den:=by
 rw[den,dK,kq]
 exact uL ((ym h).sub_odd odd_one).two_dvd h
lemma k3{x:Do}(h:x.den≠1):(d3 x).den<x.den:=by
 rw[den,d3,kq]
 exact uL ((ym h).add_odd odd_one).two_dvd h
@[simp]
lemma Bl(x:Do):dK (-x)=-d3 x:=by
 unfold dK d3
 apply Dyadic.ext
 simp[Rat.neg_mkRat,←sub_eq_neg_add]
@[simp]
lemma Jk(x:Do):d3 (-x)=-dK x:=by
 unfold dK d3
 apply Dyadic.ext
 simp[Rat.neg_mkRat,←sub_eq_neg_add]
lemma vX{x y:Do}(hd:x.den≤y.den)(h:x<y):x≤y.dK:=by
 obtain⟨m,rfl⟩:=rT hd y.fH
 conv_rhs at h=>rw[←y.rR]
 rw[rS]at h
 rwa[dK,Aq,Int.le_sub_one_iff]
lemma Au{x y:Do}(hd:y.den≤x.den)(h:x<y):x.d3≤y:=by
 have Dp:(-y).den≤(-x).den:=by simpa using hd
 simpa using vX Dp (neg_lt_neg h)
lemma iv{x:Do}(h:x.den=1):dK x=x.num-1:=by
 simp[dK,h]
@[simp]
lemma vY(x:Do):dK x<x:=by
 conv_rhs=>rw[←x.rR]
 rw[dK,rS]
 exact sub_one_lt x.num
@[simp]
lemma yp(x:Do):x<d3 x:=by
 simpa using vY (-x)
lemma Av(x:Do):dK x<d3 x:=
 (vY x).trans (yp x)
lemma pR(x:Do):dK x=x-(x.den:ℚ)⁻¹:=by
 simp[dK,Ra,sub_div,Rat.num_div_den]
lemma tA(x:Do):d3 x=x+(x.den:ℚ)⁻¹:=by
 simp[d3,Ra,add_div,Rat.num_div_den]
lemma k4{x y:Do}(h:x.den≤y.den):
  dK (x+y)≤x+dK y:=by
 rw[←Dyadic.coe_le_coe]
 suffices (y.den:ℚ)⁻¹≤((x+y).den:ℚ)⁻¹ by simpa[pR,Rat.add_assoc,P8]
 rw[inv_le_inv₀ (mod_cast y.den_pos) (mod_cast den_pos _)]
 exact_mod_cast vT h
lemma uN{x y:Do}(h:y.den≤x.den):
  dK (x+y)≤dK x+y:=by
 simpa[add_comm]using k4 h
lemma oS{x y:Do}(h:x.den≤y.den):
  x+d3 y≤d3 (x+y):=by
 simpa only[←neg_add,Bl,neg_le_neg_iff]using
  @k4 (-x) (-y) (by simpa using h)
lemma uO{x y:Do}(h:y.den≤x.den):
  d3 x+y≤d3 (x+y):=by
 simpa[add_comm]using oS h
lemma wP{x:Do}(hx:x.den≠1):
  max x.dK.den x.d3.den=x.den/2:=by
 unfold Dyadic.den at hx⊢
 rw[pR,tA]
 unfold Dyadic.den
 rw[Rat.sub_def',Rat.den_mkRat,if_neg (by positivity),
  Rat.add_def',Rat.den_mkRat,if_neg (by positivity),
  Rat.den_inv_of_ne_zero (by positivity),Rat.num_inv,Rat.num_natCast,
  Q7,Rat.den_natCast,Int.sign_natCast_of_ne_zero x.den_ne_zero,
  Qj,Int.one_mul,←Int.sub_mul,←Int.add_mul,
  Int.natAbs_mul,Int.natAbs_mul,Q7,
  Nat.gcd_mul_right,Rq _ _ x.den_pos,
  Nat.gcd_mul_right,Rq _ _ x.den_pos]
 generalize hn:x.toRat.num=n,hd:x.toRat.den=d
 obtain⟨e,rfl⟩:∃e,2^e=d:=by
  rw[←hd,←Submonoid.mem_powers_iff]
  exact x.fH
 cases e with
 | zero=>exact(hx hd).elim
 | succ e=>
  have⟨l2,ND⟩:Even (n-1).natAbs:=by simpa[hn]using x.ym hx
  have⟨u2,NH⟩:Even (n+1).natAbs:=by simpa[hn]using x.ym hx
  rw[Qs,Nat.mul_div_cancel _ two_pos,ND,NH,
   ←Nat.mul_two,←Nat.mul_two,Nat.gcd_mul_right,Nat.gcd_mul_right,
   Rq _ _ two_pos,Rq _ _ two_pos]
  refine PF (max_le (Nat.div_le_self _ _) (Nat.div_le_self _ _)) ?_
  suffices h:Nat.gcd 2 l2=1∨Nat.gcd 2 u2=1 by
   obtain h | h:=h
   ·rw[Nat.gcd_pow_left_of_gcd_eq_one h,Nat.div_one]
    exact Nat.le_max_left _ _
   ·rw[Nat.gcd_pow_left_of_gcd_eq_one h,Nat.div_one]
    exact Nat.le_max_right _ _
  rw[←Nat.coprime_iff_gcd_eq_one,←Nat.coprime_iff_gcd_eq_one,
   Nat.coprime_two_left,Nat.coprime_two_left,
   ←Nat.not_even_iff_odd,←Nat.not_even_iff_odd,←not_and_or]
  rintro⟨⟨l4,rfl⟩,⟨u4,rfl⟩⟩
  lia
def aQ(x:Do):aj:=
 if _:x.den=1 then x.num else(RP (RR {aQ (dK x)} {aQ (d3 x)}) ⟨⟩)
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [PL,P5,Dyadic.jE,Dyadic.k3] | decreasing_tactic)
instance:Coe Do aj:=⟨aQ⟩
lemma dL{x:Do}(hx:x.den=1):(x:aj)=x.num:=by
 rw[aQ,Qe hx]
@[simp] lemma nU(n:ℤ):((n:Do):aj)=n:=by
 simpa using dL (Dyadic.den_intCast n)
@[simp] lemma ve(n:ℕ):((n:Do):aj)=n:=nU n
@[simp] lemma uC:((0:Do):aj)=0:=ve 0
@[simp] lemma Cl: ((1:Do):aj)=1:=by simpa using ve 1
lemma cW{x:Do}(hx:x.den≠1):
  x=(RP (RR {(dK x:aj)} {(d3 x:aj)}) ⟨⟩):=by
 rw[aQ,Qr hx]
@[simp]
lemma qo(x:Do):(-x:Do)=-(x:aj):=by
 unfold aQ
 rw[z5]
 split_ifs with h
 ·simp
 ·simpa using⟨qo _,qo _⟩
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [PL,P5,Dyadic.jE,Dyadic.k3] | decreasing_tactic)
lemma b4{x:Do}{y:aj}(h:y∈(RS .left x)):
  y=dK x:=by
 by_cases hx:x.den=1
 ·rw[dL hx]at h
  rw[iv hx,eT h,
   ←Int.cast_one (R:=Do),←Int.cast_sub,nU]
 ·simpa[cW hx]using h
lemma bY{x:Do}{y:aj}(h:y∈(RS .right x)):
  y=d3 x:=by
 have:-y∈(RS .left (-x:Do)):=by simpa
 simpa using b4 this
instance _root_.aj.Short.y8(x:Do):Short x:=by
 rw[aQ]
 split_ifs with h
 ·exact .intCast _
 ·rw[rF]
  simpa using⟨.y8 _, .y8 _⟩
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [PL,P5,Dyadic.jE,Dyadic.k3] | decreasing_tactic)
lemma xh(x:Do)[hx:ak (x:aj.{u})]:
  ak (dK x:aj.{u}):=by
 by_cases h:x.den=1
 ·rw[iv h,←Int.cast_one,←Int.cast_sub,nU]
  infer_instance
 ·apply hx.aw (p:=left)
  simp[cW h]
lemma A4(x:Do)[hx:ak (x:aj.{u})]:
  ak (aQ.{u} (d3 x)):=by
 have:ak (-x:Do):=by simpa
 simpa using xh (-x)
lemma yq(x:Do)[hx:ak (x:aj.{u})]:
  (dK x:aj.{u})<x:=by
 by_cases h:x.den=1
 ·rw[iv h,←Int.cast_one,←Int.cast_sub,nU,
   dL h]
  simp
 ·apply hx.c1
  simp[cW h]
lemma BP(x:Do)[hx:ak (x:aj.{u})]:
  x<(d3 x:aj.{u}):=by
 have:ak (-x:Do):=by simpa
 simpa using yq (-x)
lemma iw{x y:Do}
  [ak (x:aj.{u})][ak (aQ.{u} y)](h:x<y):(x:aj.{u})<y:=by
 by_cases H:x.den=1∧y.den=1
 ·rwa[dL H.1,dL H.2,C8,
   ←Int.cast_lt (R:=Do),cN H.1,
   cN H.2]
 ·obtain hd | hd:=le_total x.den y.den
  ·have:=xh y
   have hy:=yq y
   by_cases qb:y.den=1
   ·rw[qb,lN]at hd
    exact(H ⟨hd,qb⟩).elim
   ·exact(qk iw (vX hd h)).trans_lt hy
  ·have:=A4 x
   have hx:=BP x
   by_cases Cs:x.den=1
   ·rw[Cs,lN]at hd
    exact(H ⟨Cs,hd⟩).elim
   ·exact hx.trans_le (qk iw (Au hd h))
termination_by (x.den,y.den)
decreasing_by (all_goals first | solve_by_elim [PL,P5,Dyadic.jE,Dyadic.k3] | decreasing_tactic)
instance _root_.aj.ak.y8(x:Do):ak x:=by
 by_cases h:x.den=1
 ·rw[dL h]
  infer_instance
 ·rw[gI,cW h]
  have:=aj.ak.y8 (dK x)
  have:=aj.ak.y8 (d3 x)
  have:=iw (Av x)
  simp_all
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [PL,P5,Dyadic.jE,Dyadic.k3] | decreasing_tactic)
def gq:Do↪o aj:=
 .ofStrictMono aQ fun _ _↦by exact iw
@[simp]
lemma Dq{x y:Do}:(x:aj)≤y↔x≤y:=
 gq.le_iff_le
@[simp]
lemma fo{x y:Do}:(x:aj)<y↔x<y:=
 gq.lt_iff_lt
@[simp]
lemma Hq{x y:Do}:(x:aj)=y↔x=y:=
 gq.inj
lemma el(x y:Do):(AB (· ≤·) ((x+y:Do):aj.{u}) (x+y)):=by
 by_cases H:x.den=1∧y.den=1
 ·rw[←cN H.1,←cN H.2]
  simpa[←Int.cast_add]using x9 ..
 apply da.gf ?_ (fun z hz↦ ?_) (fun z hz↦ ?_)
 ·rw[da,dQ,dQ]
  refine⟨⟨?_, ?_⟩,⟨?_, ?_⟩⟩
  all_goals
   intro z hz
   first
    | obtain rfl:=b4 hz
    | obtain rfl:=bY hz
   grw [←el]
   simp
 ·obtain rfl:=b4 hz
  obtain h | h:=le_or_gt x.den y.den
  ·by_cases hy:y.den=1;·simp_all
   use x+dK y
   have hy:=cW hy
   have:(dK y:aj)∈(RS .left y):=by rw[hy];simp
   rw[←(el ..).le_congr_right,hy]
   simpa using k4 h
  ·use dK x+y
   have hx:=cW (ql h)
   have:(dK x:aj)∈(RS .left x):=by rw[hx];simp
   rw[←(el ..).le_congr_right,hx]
   simpa using uN h.le
 ·obtain rfl:=bY hz
  obtain h | h:=le_or_gt x.den y.den
  ·by_cases hy:y.den=1;·simp_all
   use x+d3 y
   have hy:=cW hy
   have:(d3 y:aj)∈(RS .right y):=by rw[hy];simp
   grw [←(el ..).le_congr_left,hy]
   simpa using oS h
  ·use d3 x+y
   have hx:=cW (ql h)
   have:(d3 x:aj)∈(RS .right x):=by rw[hx];simp
   rw[←(el ..).le_congr_left,hx]
   simpa using uO h.le
termination_by ((x:aj.{u}),(y:aj.{u}))
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
lemma bE(x:Do):(AB (· ≤·) (x:aj) (x:ℚ)):=by
 by_cases h:x.den=1
 ·rw[dL h,←(e5 _).antisymmRel_congr_left,
   Rat.coe_int_num_of_den_eq_one h]
 ·have:=zM h
  have:=(el x x).symm.trans (bE (x+x))
  simp_all[←au.bR,←two_mul]
termination_by x.den
@[simp]
lemma _root_.au.cx(x:Do):R8 x=x:=by
 simpa using au.kQ x.bE
@[simp]
lemma rU{x:Do}{y:ℚ}:(x:aj)<y↔x<y:=by
 simp[(bE x).lt_congr_left]
@[simp]
lemma xF{x:Do}{y:ℚ}:(x:aj)≤y↔x≤y:=by
 simp[(bE x).le_congr_left]
@[simp]
lemma rV{x:ℚ}{y:Do}:(x:aj)<y↔x<y:=by
 simp[(bE y).lt_congr_right]
@[simp]
lemma xG{x:ℚ}{y:Do}:(x:aj)≤y↔x≤y:=by
 simp[(bE y).le_congr_right]
@[simp]
lemma n1{x:Do}{y:ℤ}:(x:aj)<y↔x<y:=by
 simp[←(e5 y).lt_congr_right]
@[simp]
lemma n2{x:ℤ}{y:Do}:(x:aj)<y↔x<y:=by
 simp[←(e5 x).lt_congr_left]
@[simp]
lemma n3{x:Do}{y:ℕ}:(x:aj)<y↔x<y:=
 n1 (y:=y)
@[simp]
lemma n4{x:ℕ}{y:Do}:(x:aj)<y↔x<y:=
 n2 (x:=x)
@[simp]
lemma EZ{x:Do}:(x:aj)<0↔x<0:=
 n3 (y:=0)
@[simp]
lemma vf{x:Do}:0<(x:aj)↔0<x:=
 n4 (x:=0)
end Dyadic
namespace aj
lemma rr(x:aj)[Short x][ak x]:∃y:Do,(AB (· ≤·) x y.aQ):=by
 have y5 (y:(RS .left x)):∃z:Do,(AB (· ≤·) y.1 z.aQ):=by
  have:=ak.aw y.2
  have:=Short.aw y.2
  exact aj.rr _
 have BF (y:(RS .right x)):∃z:Do,(AB (· ≤·) y.1 z.aQ):=by
  have:=ak.aw y.2
  have:=Short.aw y.2
  exact aj.rr _
 choose f hf using y5
 choose g hg using BF
 obtain⟨y,JQ,JR⟩:=by
  refine(Set.finite_range f).exists_between' (Set.finite_range g) (fun x hx y hy↦ ?_)
  obtain⟨a,rfl⟩:=hx
  obtain⟨b,rfl⟩:=hy
  rw[←Dyadic.fo]
  grw [←hf,←hg]
  exact ak.fD a.2 b.2
 have:∃y,da (Dyadic.aQ y) x:=by
  use y
  constructor<;>intro z hz
  ·have:=JQ _ (Set.mem_range_self ⟨z,hz⟩)
   rw[←Dyadic.fo]at this
   grw [←hf]at this
   exact this.not_ge
  ·have:=JR _ (Set.mem_range_self ⟨z,hz⟩)
   rw[←Dyadic.fo]at this
   grw [←hg]at this
   exact this.not_ge
 obtain⟨z,H⟩:=exists_minimalFor_of_wellFoundedLT _ (af∘Dyadic.aQ) this
 use z
 refine(da.e7 H.1 fun p _ uE hz↦ ?_).symm
 cases p
 ·obtain rfl:=Dyadic.b4 uE
  have uE:=bz uE
  exact(H.2 hz uE.le).not_gt uE
 ·obtain rfl:=Dyadic.bY uE
  have uE:=bz uE
  exact(H.2 hz uE.le).not_gt uE
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
def dW(x:aj)[Short x][ak x]:Do:=
 Rh x.rr
@[simp]
lemma uP(x:aj)[Short x][ak x]:(AB (· ≤·) x x.dW):=
 Q6 x.rr
@[simp]
lemma uQ(x:aj)[Short x][ak x]:(AB (· ≤·) (x.dW:aj) x):=
 (uP x).symm
@[simp]
lemma _root_.au.tB(x:aj)[Short x][ak x]:
  x.dW=R8 x:=by
 simpa using au.kQ (uQ x)
end aj
end
section
open aj
lemma iV{K:Type*}[Field K][L1 K][Rw K]
  [Archimedean K]{x y:K}(h:x<y):∃q:Do,x<q.toRat∧q.toRat<y:=by
 obtain⟨n,nh⟩:=exists_nat_gt (y-x)⁻¹
 have:=nh.trans (Nat.cast_lt.2 Nat.lt_two_pow_self)
 obtain⟨z,hz,uE⟩:=exists_div_btwn h (nh.trans (Nat.cast_lt.2 Nat.lt_two_pow_self))
 use .mkRat z ((Submonoid.mem_powers_iff ..).2 ⟨n,rfl⟩)
 simp_all[Ra]
namespace Real
def aQ(x:ℝ):aj.{u}:=
 (RP (RR ((↑)'' {q:Do | q.toRat<x}) ((↑)'' {q:Do | x<q.toRat})) ⟨⟩)
instance:Coe ℝ aj:=⟨aQ⟩
instance ak.aQ(x:ℝ):ak x:=by
 rw[Real.aQ]
 apply ak.mk
 ·simp only[bd,a7,Qz,Set.mem_ofPred]
  intro x hx y hy
  simpa using hx.trans hy
 ·aesop (add simp[ak.y8])
@[simp]
lemma iT (x:ℝ):(RS .left x)=(↑)'' {q:Do | q.toRat<x}:=
 bd ..
@[simp]
lemma ib(x:ℝ):(RS .right x)=(↑)'' {q:Do | x<q.toRat}:=
 a7 ..
lemma eX{P:aj→Prop}{x:ℝ}:
  (∀y∈(RS .left x),P y)↔∀q:Do,q.toRat<x→P q:=by
 aesop
lemma fI{P:aj→Prop}{x:ℝ}:
  (∀y∈(RS .right x),P y)↔∀q:Do,x<q.toRat→P q:=by
 aesop
def gq:ℝ↪o aj:=
 .ofStrictMono aQ fun x y h↦by
  obtain⟨q,hx,hy⟩:=iV h
  trans (q:aj)
  ·apply ak.cF
   simpa[aQ]
  ·apply ak.c1
   simpa[aQ]
@[simp]
lemma Fu{x y:ℝ}:(x:aj)≤y↔x≤y:=
 gq.le_iff_le
@[simp]
lemma kr{x y:ℝ}:(x:aj)<y↔x<y:=
 gq.lt_iff_lt
@[simp]
lemma qo(x:ℝ):aQ (-x)=-aQ x:=by
 simp_rw[aQ,xu,z9,
  ←Set.image_neg_of_apply_neg_eq_neg (fun _ _↦Dyadic.qo _)]
 aesop (add simp[lt_neg,neg_lt])
lemma i9(q:ℚ):(AB (· ≤·) (aQ q) q):=by
 rw[AB,aU,aU]
 refine⟨⟨?_,fun x hx↦ ?_⟩,⟨fun x hx↦ ?_, ?_⟩⟩
 ·aesop
 ·obtain⟨r,hr,uM⟩:=dj hx
  obtain⟨s,hs,y9⟩:=iV hr
  rw[←aj.ratCast_lt]at y9
  grw [←uM]at y9
  apply gH (z:=s)
  ·rw[Rat.cast_eq_id,id]at y9
   grw [←s.bE]at y9
   exact y9.le
  ·simpa
 ·obtain⟨r,hr,uM⟩:=dt hx
  obtain⟨s,hs,y9⟩:=iV hr
  rw[←aj.ratCast_lt]at hs
  grw [←uM]at hs
  apply lJ (z:=s)
  ·rw[Rat.cast_eq_id,id]at hs
   grw [←s.bE]at hs
   exact hs.le
  ·simpa
 ·aesop
lemma jF(q:Do):(AB (· ≤·) (aQ q.toRat) q):=by
 rw[q.bE.antisymmRel_congr_right]
 exact i9 _
lemma vt(n:ℕ):(AB (· ≤·) (aQ n) n):=by
 rw[←Rat.cast_natCast]
 simpa using jF n
lemma iW:(AB (· ≤·) (aQ 0) 0):=by simpa using vt 0
@[simp]
lemma rV{q:ℚ}{x:ℝ}:q<(x:aj)↔q<x:=by
 rw[←(i9 q).lt_congr_left,kr]
@[simp]
lemma rU{q:ℚ}{x:ℝ}:(x:aj)<q↔x<q:=by
 rw[←(i9 q).lt_congr_right,kr]
@[simp]
lemma xG{q:ℚ}{x:ℝ}:q≤(x:aj)↔q≤x:=by
 simp[←Qk,←ak.not_lt]
@[simp]
lemma xF{q:ℚ}{x:ℝ}:(x:aj)≤q↔x≤q:=by
 simp[←Qk,←ak.not_lt]
lemma sn(x:ℝ)(q:ℚ):(AB (· ≤·) (aQ (x+q)) (x+q)):=by
 rw[AB,aU,aU,dQ,dQ]
 simp_rw[eX,fI,ak.not_le]
 refine⟨⟨fun r hr↦ ?_,⟨fun r hr↦ ?_, ?_⟩⟩,⟨⟨fun r hr↦ ?_, ?_⟩,fun r hr↦ ?_⟩⟩
 ·grw [r.bE]
  rw[←R1]
  grw [←aj.g1]
  simpa[QT]
 ·grw [r.bE,←aj.sH]
  simpa
 ·intro y hy
  obtain⟨r,hr,hy⟩:=dj hy
  grw [hy]
  rw[←ratCast_lt,←RG x]at hr
  obtain⟨s,hs,y9⟩:=QK hr
  apply(lt_trans (b:=(s:aj)) _ _).not_ge
  ·simpa
  ·rw[←R1]
   grw [←aj.g1]
   simpa[QT]
 ·grw [r.bE,←aj.sH]
  simpa
 ·intro y hy
  obtain⟨r,hr,hy⟩:=dt hy
  grw [hy]
  rw[←ratCast_lt,←RG x]at hr
  obtain⟨s,hs,y9⟩:=QK hr
  apply(lt_trans (b:=(s:aj)) _ _).not_ge
  ·rw[←R6]
   grw [←aj.g1]
   simpa[Q0]
  ·simpa
 ·grw [r.bE]
  rw[←R6]
  grw [←aj.g1]
  simpa[Q0]
lemma nD(x:ℝ)(q:Do):(AB (· ≤·) (aQ (x+q.toRat)) (x+q)):=
 (sn _ _).trans (vb q.bE.symm)
lemma s4(q:Do)(x:ℝ):(AB (· ≤·) (aQ (q.toRat+x)) (q+x)):=by
 simpa[Fg]using nD x q
lemma el(x y:ℝ):(AB (· ≤·) (aQ (x+y)) (x+y)):=by
 rw[AB,aU,aU,dQ,dQ]
 simp_rw[eX,fI,ak.not_le]
 refine⟨⟨?_,⟨?_, ?_⟩⟩,⟨⟨?_, ?_⟩, ?_⟩⟩<;>intro q hq
 ·rw[←QT]at hq
  obtain⟨r,hr,uM⟩:=QK hq
  rw[sub_lt_comm]at hr
  obtain⟨s,hs,y9⟩:=QK hr
  trans r+s
  ·rw[Fg,q.bE.lt_congr_left,←R1,
    ←(g1 ..).lt_congr_left]
   simp_all[←Rat.cast_sub]
  ·apply QM<;>simpa
 on_goal 5=>
  rw[←Q0]at hq
  obtain⟨r,hr,uM⟩:=QK hq
  rw[lt_sub_comm]at uM
  obtain⟨s,hs,y9⟩:=QK uM
  trans r+s
  ·apply QM<;>simpa
  ·grw [q.bE]
   rw[Fg,←R6]
   grw [←g1]
   simp_all[←Rat.cast_sub]
 all_goals
  first | grw [←s4] | grw [←nD]
  simpa
lemma yr(x y:ℝ):(AB (· ≤·) (aQ (x-y)) (x-y)):=by
 simpa[P8]using el x (-y)
def aM(x:ℝ):au:= .mk x
instance:Coe ℝ au:=⟨aM⟩
@[simp] lemma _root_.au.cL(x:ℝ): .mk x.aQ=x.aM:=rfl
def k5:ℝ↪o au:=
 .ofStrictMono aM fun _ _ h↦gq.strictMono h
@[simp]
lemma cy{x y:ℝ}:(x:au)≤y↔x≤y:=
 k5.le_iff_le
@[simp]
lemma aS{x y:ℝ}:(x:au)<y↔x<y:=
 k5.lt_iff_lt
@[simp]
lemma iF{x y:ℝ}:(x:au)=y↔x=y:=
 k5.inj
@[simp]
lemma a9(q:ℚ):aM q=q:=by
 simpa using au.kQ (i9 q)
@[simp] lemma cp(n:ℕ):aM n=n:=by
 simpa using a9 n
@[simp] lemma f2(n:ℕ)[n.AtLeastTwo]:aM ofNat(n)=n:=
 cp n
@[simp] lemma ca:aM 0=0:=by simpa using cp 0
@[simp] lemma b8:aM 1=1:=by simpa using cp 1
@[simp] lemma B6{x:ℝ}:(x:au)=0↔x=0:=by rw[←iF,ca]
@[simp] lemma Cx{x:ℝ}:(x:au)=1↔x=1:=by rw[←iF,b8]
@[simp] lemma fw{x:ℝ}:0≤(x:au)↔0≤x:=by rw[←cy,ca]
@[simp] lemma vZ{x:ℝ}:(x:au)≤0↔x≤0:=by rw[←cy,ca]
@[simp] lemma b6{x:ℝ}:0<(x:au)↔0<x:=by rw[←aS,ca]
@[simp] lemma ys{x:ℝ}:(x:au)<0↔x<0:=by rw[←aS,ca]
@[simp]
lemma bJ(x:ℝ):aM (-x)=-aM x:=
 au.kQ (qo _).antisymmRel
@[simp]
lemma e8(x y:ℝ):aM (x+y)=x+y:=
 au.kQ (el x y)
@[simp]
lemma bS(x y:ℝ):aM (x-y)=x-y:=
 au.kQ (yr x y)
lemma q8{a b x:ℝ}(h:a*x<b):
  ∃q:ℚ,a*x≤q*x∧q*x<b:=by
 obtain hx | rfl | hx:=Qd x 0
 ·rw[←div_lt_iff_of_neg hx]at h
  obtain⟨q,hq,Jl⟩:=QK h
  use q,mul_le_mul_of_nonpos_right Jl.le hx.le
  rwa[←div_lt_iff_of_neg hx]
 ·use 0
  simp_all
 ·rw[←lt_div_iff₀ hx]at h
  obtain⟨q,hq,Jl⟩:=QK h
  use q,Qu hq.le hx.le
  rwa[←lt_div_iff₀ hx]
lemma v3{a b x:ℝ}(h:a<b*x):
  ∃q:ℚ,a<q*x∧q*x≤b*x:=by
 have:-b*x< -a:=by simpa
 obtain⟨q,hq,Jl⟩:=q8 this
 use -q
 simp_all[lt_neg,neg_le]
lemma xH{x:ℝ}{q r:ℚ}(h:x*r≤q*r):
  aQ x*r≤q*r:=by
 obtain hr | rfl | hr:=Qd r 0<;>simp_all
lemma wQ{x:ℝ}{q r:ℚ}(h:q*r≤x*r):
  q*r≤aQ x*r:=by
 obtain hr | rfl | hr:=Qd r 0<;>simp_all
lemma qr{x:ℝ}{q r s:ℚ}(h:x*s<x*q-r*q+r*s):
  aN (aQ x) q r s<aQ.{u} (x*q):=by
 obtain⟨t,ht,vg⟩:=q8 h
 apply lt_of_le_of_lt (b:=((r*q+t*s-r*s:):aj))
 ·have:=xH.{u} ht
  simp_all[aN,←RW]
 ·rw[←QT,Q0]at vg
  convert vg
  simp only[rV,Rat.cast_sub,Rat.cast_add,Rat.cast_mul]
  abel_nf
lemma qs{x:ℝ}{q r s:ℚ}(h:x*q-r*q+r*s<x*s):
  aQ.{u} (x*q)<aN (aQ x) q r s:=by
 obtain⟨t,ht,vg⟩:=v3 h
 apply Rj (b:=((r*q+t*s-r*s:):aj))
 ·rw[←Q0,QT]at ht
  convert ht
  simp only[rU,Rat.cast_sub,Rat.cast_add,Rat.cast_mul]
  abel_nf
 ·have:=wQ.{u} vg
  simp_all[aN,←RW]
lemma ss (x:ℝ)(q:ℚ):(AB (· ≤·) ((x*q).aQ) (x*q)):=by
 rw[AB,aU,aU,b9,b9,
  aC.forall,aC.forall]
 simp_rw[eX,fI,ak.not_le]
 refine⟨⟨fun r h↦ ?_,⟨?_, ?_⟩⟩,⟨⟨?_, ?_⟩,fun r h↦ ?_⟩⟩
 any_goals intro r hr y hy;(try have:=RT hy)
 ·grw [r.bE]
  obtain hq | rfl | hq:=Qd q 0
  ·rw[←lt_div_iff_of_neg (mod_cast hq)]at h
   rw[←ak.lt_div_iff_of_neg (by simpa)]
   grw [←g2]
   simpa
  ·simp_all
  ·rw[←div_lt_iff₀ (mod_cast hq)]at h
   rw[←ak.At (by simpa)]
   grw [←g2]
   simpa
 ·obtain⟨s,hs,hy⟩:=dj hy
  grw [ak.k0 r.bE,ak.k1 hy]
  apply(qs _).not_ge
  have:0<(x-r.toRat)*(s-q):=by apply Qv<;>simpa[PC]
  simp_all[Qf,mul_sub,Q0]
 ·obtain⟨s,hs,hy⟩:=dt hy
  grw [ak.k0 r.bE,ak.k1 hy]
  apply(qs _).not_ge
  have:0<(x-r.toRat)*(s-q):=by apply RH<;>simpa[PC]
  simp_all[Qf,mul_sub,Q0]
 ·obtain⟨s,hs,hy⟩:=dt hy
  grw [ak.k0 r.bE,ak.k1 hy]
  apply(qr _).not_ge
  have:0<(x-r.toRat)*(q-s):=by apply Qv<;>simpa[PC]
  simp_all[Qf,mul_sub,QT]
 ·obtain⟨s,hs,hy⟩:=dj hy
  grw [ak.k0 r.bE,ak.k1 hy]
  apply(qr _).not_ge
  have:0<(x-r.toRat)*(q-s):=by apply RH<;>simpa[PC]
  simp_all[Qf,mul_sub,QT]
 ·rw[r.bE.lt_congr_right]
  obtain hq | rfl | hq:=Qd q 0
  ·rw[←div_lt_iff_of_neg (mod_cast hq)]at h
   rw[←ak.div_lt_iff_of_neg (by simpa)]
   grw [←g2]
   simpa
  ·simp_all
  ·rw[←lt_div_iff₀ (mod_cast hq)]at h
   rw[←ak.As (by simpa)]
   grw [←g2]
   simpa
lemma oT{x y:ℝ}{q:Do}
  (hx:0<x)(hy:0<y)(h:q.toRat<x*y):(q:aj)<x*y:=by
 rw[←div_lt_iff₀ hy]at h
 obtain⟨r,hr,uM⟩:=QK (max_lt h hx)
 obtain⟨hr,Fv⟩:=max_lt_iff.1 hr
 rw[div_lt_comm₀ hy Fv]at hr
 obtain⟨s,hs,y9⟩:=QK (max_lt hr hy)
 trans r*s
 ·grw [H4,q.bE,←aj.ak.At,←g2]<;>
   simp_all[←Rat.cast_div]
 ·simp_rw[←RU]
  dsimp
  apply mul_lt_mul _ (le_of_lt _) _ (le_of_lt _)<;>
   simp_all[←ca,←a9]
lemma oU{x y:ℝ}{q:Do}
  (hx:0<x)(hy:0<y)(h:x*y<q.toRat):x*y<(q:aj):=by
 rw[←lt_div_iff₀ hy]at h
 obtain⟨r,hr,uM⟩:=QK h
 have Fv:=hx.trans hr
 rw[lt_div_comm₀ Fv hy]at uM
 obtain⟨s,hs,y9⟩:=QK uM
 trans r*s
 ·simp_rw[←RU]
  dsimp
  apply mul_lt_mul _ (le_of_lt _) _ (le_of_lt _)<;>
   simp_all[←ca,←a9]
 ·grw [H4,q.bE, ←aj.ak.As,←g2]<;>
   simp_all[←Rat.cast_div]
lemma pB{x y:ℝ}(q:Do)(h:q.toRat<x*y):
  (q:aj.{u})<x*y:=by
 obtain hx | rfl | hx:=Qd x 0
 ·obtain hy | rfl | hy:=Qd y 0
  ·have:=@oT.{u} (-x) (-y) q
   simp_all
  ·grw [ak.d6 iW]
   simp_all
  ·have:=@oU.{u} (-x) y (-q)
   simp_all
 ·grw [ak.kp iW]
  simp_all
 ·obtain hy | rfl | hy:=Qd y 0
  ·have:=@oU.{u} x (-y) (-q)
   simp_all
  ·grw [ak.d6 iW]
   simp_all
  ·exact oT hx hy h
lemma vu{x y:ℝ}(q:Do)(h:x*y<q.toRat):
  x*y<(q:aj.{u}):=by
 have:=@pB.{u} (-x) y (-q)
 simp_all
lemma vv(x:ℝ)(q:ℚ):aM (x*q)=x*q:=by
 simpa using au.kQ (ss x q)
lemma tC {x y : ℝ} {q r : Do} :
  (AB (· ≤·) (aN (aQ x) (aQ y) q r) (aQ (q.toRat*y+x*r.toRat-q.toRat*r.toRat))):=by
 simp[←au.bR,aN,H4,vv]
lemma yt(x y:ℝ):(AB (· ≤·) ((x*y).aQ) (x*y)):=by
 rw[AB,aU,aU,b9,b9,
  aC.forall,aC.forall]
 dsimp
 simp_rw[eX,fI,ak.not_le]
 refine⟨⟨pB,⟨?_, ?_⟩⟩,⟨⟨?_, ?_⟩,vu⟩⟩<;>
  (intro q hq r hr;grw [tC];rw[kr])
 ·have:0<(x-q.toRat)*(r.toRat-y):=by apply Qv<;>simpa[PC]
  simp_all[Qf,mul_sub,Rt,QY]
 ·have:0<(x-q.toRat)*(r.toRat-y):=by apply RH<;>simpa[PC]
  simp_all[Qf,mul_sub,Rt,QY]
 ·have:0<(x-q.toRat)*(y-r.toRat):=by apply Qv<;>simpa[PC]
  simp_all[Qf,mul_sub,lt_sub_iff_add_lt',QY]
 ·have:0<(x-q.toRat)*(y-r.toRat):=by apply RH<;>simpa[PC]
  simp_all[Qf,mul_sub,lt_sub_iff_add_lt',QY]
@[simp]
lemma cV(x y:ℝ):(x*y).aM=x*y:=
 au.kQ (yt x y)
def fv:ℝ→+*o au where
 toFun:=aM
 map_zero':=ca
 map_one':=b8
 map_add':=e8
 map_mul':=cV
 monotone':=k5.monotone
@[simp]
lemma gA(x:ℝ):x⁻¹.aM=x.aM⁻¹:=
 map_inv₀ fv x
@[simp]
lemma s5(x y:ℝ):(x/y).aM=x/y:=
 map_div₀ fv x y
lemma yu(x:ℝ):(AB (· ≤·) (x⁻¹.aQ) (x.aQ⁻¹)):=by
 simp[←au.bR]
@[simp]
lemma D0{q:Do}{x:ℝ}:q<(x:aj)↔q.toRat<x:=by
 rw[←(jF q).lt_congr_left,kr]
@[simp]
lemma D1{q:Do}{x:ℝ}:(x:aj)<q↔x<q.toRat:=by
 rw[←(jF q).lt_congr_right,kr]
@[simp]
lemma D3{q:Do}{x:ℝ}:q≤(x:aj)↔q.toRat≤x:=by
 simp[←Qk,←ak.not_lt]
@[simp]
lemma D4{q:Do}{x:ℝ}:(x:aj)≤q↔x≤q.toRat:=by
 simp[←Qk,←ak.not_lt]
@[simp]
lemma n1{x:ℝ}{y:ℤ}:(x:aj)<y↔x<y:=by
 simp[←(e5 y).lt_congr_right]
@[simp]
lemma xI{x:ℝ}{y:ℤ}:(x:aj)≤y↔x≤y:=by
 simp[←(e5 y).le_congr_right]
@[simp]
lemma n2{x:ℤ}{y:ℝ}:(x:aj)<y↔x<y:=by
 simp[←(e5 x).lt_congr_left]
@[simp]
lemma n3{x:ℝ}{y:ℕ}:(x:aj)<y↔x<y:=
 n1 (y:=y)
@[simp]
lemma xJ{x:ℝ}{y:ℕ}:(x:aj)≤y↔x≤y:=
 xI (y:=y)
@[simp]
lemma n4{x:ℕ}{y:ℝ}:(x:aj)<y↔x<y:=
 n2 (x:=x)
lemma sI{x:ℝ}(h:0<x):0<(x:aj):=by
 simpa using n4 (x:=0) (y:=x) |>.2 (by simpa)
@[simp] lemma zN{x:ℝ}:(x:aj)≤0↔x≤0:=by simpa using xJ (x:=x) (y:=0)
end Real
end
open _root_ renaming Real.aS->RY,Real.bJ->R3,Real.bS->R4,Real.a9->R5,Real.b8->R9,Real.b6->Sc,
 Real.cV->Sd
section
open Ordinal
class ao (α:Type*) where
 an:α→α
namespace aa
variable{x y z:aa}
instance:ao aa where
 an x:=of (ω^x.val)
lemma mD(x:aa):(ao.an x)=of (ω^x.val):=rfl
@[simp] lemma rW(x:rq):of (ω^x)=(ao.an (of x)):=rfl
@[simp] lemma c3(x:aa):((ao.an x)).val=ω^x.val:=rfl
@[simp] lemma g3:(ao.an (0:aa))=1:=by simp[mD]
@[simp] lemma a4(x:aa):0<(ao.an x):=opow_pos _ omega0_pos
@[simp] lemma fi(x:aa):(ao.an x)≠0:=(a4 x).ne'
@[simp] lemma Cy:(ao.an (1:aa))=of ω:=by simp[mD]
lemma xi:Order.IsNormal (ao.an:aa→aa):=
 Ordinal.isNormal_opow QS
@[simp] lemma c9:(ao.an x)<(ao.an y)↔x<y:=xi.strictMono.lt_iff_lt
@[simp] lemma cr:(ao.an x)≤(ao.an y)↔x≤y:=xi.strictMono.le_iff_le
lemma cJ{x y:aa}(hy:y<(ao.an x))(n:ℕ):
  (∀z<(ao.an x),z+y<(ao.an x))∧(ao.an x)*n+y=of (ω^x.val*n+y.val):=by
 obtain rfl | hx:=PN x 0
 ·simp_all
 have H:∀z<(ao.an x),z+y<(ao.an x):=by
  intro z hz
  have hm:=max_lt hy hz
  rw[mD,←uv,lt_omega0_opow (b:=x.val) hx]at hm
  obtain⟨a,ha,n,hn⟩:=hm
  have w9 (n):=(cJ (a4 (of a)) n).2
  simp_rw[ia,PH,←Da,b3]at w9
  rw[←w9]at hn
  calc
   z+y≤ max y z+max y z:=L2 (Rd ..) (le_max_left ..)
   _<(ao.an (of a))*n+(ao.an (of a))*n:=QM hn hn
   _<_:=by
    rw[←mul_add,←Qo,←val.lt_iff_lt,w9,c3]
    exact opow_mul_lt_opow (natCast_lt_omega0 _) ha
 refine⟨H,PF ?_ ?_⟩
 ·refine add_le_iff.2 ⟨?_, ?_⟩<;>intro z hz
  ·match n with
   | 0=>simp at hz
   | 1=>
    simp_rw[Qj,mul_one]at*
    apply(H z hz).trans_le
    rw[mD,of.le_iff_le]
    exact Qw ..
   | n+1+1=>
    rw[QU,mul_add_one]at hz
    obtain⟨a,ha,hz⟩:∃a<(ao.an x),z≤(ao.an x)*↑(n+1)+a:=by
     obtain(⟨a,ha,hz⟩ | h):=lt_add_iff.1 hz
     ·have Jm:=(cJ (a4 x) (n+1)).2
      simp_rw[ia,PH]at Jm
      rw[Jm,←uv,QU,lt_mul_add_one_iff]at ha
      obtain⟨b,(hb:of b<(ao.an x)),Jn⟩:=ha
      rw[C9,←b3 b,←(cJ hb n).2]at Jn
      refine⟨_,hb,hz.trans<| (QD Jn _).trans ?_⟩
      rw[Fg,←PG,←mul_one_add,Fg 1,←QU]
     ·exact h
    have yZ:=H a ha
    apply(QD hz _).trans_lt
    rw[PG,(cJ yZ _).2,of.lt_iff_lt]
    apply(Qw ..).trans_lt'
    rw[QU (n+1),mul_add]
    simpa
  ·rw[(cJ (hz.trans hy) n).2]
   simpa
 ·exact(zu ..).trans (QD (Cj ..) _)
termination_by (x,n,y)
lemma ou(hx:x<(ao.an z))(hy:y<(ao.an z)):x+y<(ao.an z):=
 (cJ hy 0).1 x hx
lemma ey{x y:rq}(hy:y<ω^x)(n:ℕ):
  of (ω^x*n+y)=(ao.an (of x))*n+of y:=
 (cJ hy n).2.symm
@[simp]
lemma bZ(x:rq)(n:ℕ):of (ω^x*n)=(ao.an (of x))*n:=by
 simpa using ey (opow_pos _ omega0_pos) n
lemma mV(x:aa)(n:ℕ):(ao.an x)*n=of (ω^x.val*n):=by
 simp
lemma dO(h:x<y)(n:ℕ):(ao.an x)*n<(ao.an y):=by
 rw[mV]
 exact opow_mul_lt_opow (natCast_lt_omega0 n) h
lemma qt(hx:x≠0):y<(ao.an x)↔∃z<x,∃n:ℕ,y<(ao.an z)*n:=by
 rw[mD,←uv,lt_omega0_opow]
 ·simp_rw[mV]
  rfl
 ·assumption
lemma qu(hx:x≠0):(ao.an x)≤y↔∀z<x,∀n:ℕ,(ao.an z)*n≤y:=by
 rw[←Qk,qt hx]
 simp
lemma wR:y<(ao.an (x+1))↔∃n:ℕ,y<(ao.an x)*n:=by
 rw[mD,←uv,f1,←QQ,lt_omega0_opow_succ]
 simp_rw[mV]
 rfl
lemma ks{x y:rq}(hy:y<ω^(x+1))(n:ℕ):
  of (ω^x*n+y)=(ao.an (of x))*n+of y:=by
 simp_rw[opow_add_one,Ordinal.lt_mul_iff,Q5]at hy
 obtain⟨_,⟨m,rfl⟩,⟨r,hr,rfl⟩⟩:=hy
 rw[ey hr]
 simp_rw[←PG,←mul_add,←Qo,ey hr]
lemma dY{x y:rq}(hy:y<ω^(x+1)):
  of (ω^x+y)=(ao.an (of x))+of y:=by
 simpa using ks hy 1
lemma eS(x y:aa):(ao.an (x+y))=(ao.an x)*(ao.an y):=by
 obtain rfl | hx:=PN x 0;·simp
 obtain rfl | hy:=PN y 0;·simp
 have h:x+y≠0:=by simp_all
 apply PF
 ·simp_rw[qu h,lt_add_iff]
  rintro z (⟨a,ha,hz⟩ | ⟨a,ha,hz⟩) n<;>apply(mul_le_mul_left (cr.2 hz) _).trans
  ·rw[eS,H4,←QJ,H4 _ ((ao.an a))]
   exact mul_le_mul_left (dO ha n).le _
  ·rw[eS,QJ]
   exact QP (dO ha n).le _
 ·simp_rw[xD,qt hx,qt hy]
  rintro z ⟨a,ha,n,hz⟩ w ⟨b,hb,m,hw⟩
  apply(ou _ _).trans_le (uz ..)
  ·apply(mul_le_mul_left hz.le _).trans_lt
   rw[←H4,←QJ,H4 ((ao.an y)),←eS]
   exact dO (Q9 ha y) n
  ·apply(QP hw.le _).trans_lt
   rw[←QJ,←eS]
   exact dO (PW hb x) m
termination_by (x,y)
end aa
end
open _root_ renaming ao.an->RO
section
open Set
lemma Set.qV{α β γ:Type*}(f:α→β→γ)(s:Se α)(t:Se β):
  Set.image2 f s t=PE (fun x:s×t↦f x.1 x.2):=by
 aesop
namespace ArchimedeanClass
lemma wS{x y:au}:
  PK x≤ PK y↔∃q:Do,0<q∧q* |y| ≤ |x| :=by
 convert! mk_le_mk_iff_denselyOrdered ((Rat.castHom _).comp Dyadic.Dn) (x:=x) ?_
 ·exact(Dyadic.qn.symm.trans Rat.cast_pos.symm)
 ·exact Rat.cast_strictMono.comp fun x y↦Dyadic.jT.mpr
end ArchimedeanClass
namespace aj
def yv(x:aj.{u}):aj.{u}:=
 (RP (RR (insert 0 (PE (fun y:If (0:Do)×(RS .left x)↦y.1*yv y.2))) (PE (fun y:If (0:Do)×(RS .right x)↦y.1*yv y.2))) ⟨⟩)
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
instance:ao aj where
 an:=yv
lemma mD(x:aj.{u}):(RO x)=
  (RP (RR (insert 0 (image2 (fun r y↦↑r*(RO (y:aj))) (If (0:Do)) (RS .left x))) (image2 (fun r y↦↑r*(RO y)) (If (0:Do)) (RS .right x))) ⟨⟩):=by
 change yv _=_
 rw[yv]
 simp_rw[Set.qV]
 rfl
lemma du(x:aj):(RS .left ((RO x)))=
  insert 0 (image2 (fun r y↦↑r*(RO (y:aj))) (If (0:Do)) (RS .left x)):=by
 rw[mD,bd,Set.qV]
lemma de(x:aj):(RS .right ((RO x)))=
  image2 (fun r y↦↑r*(RO (y:aj))) (If (0:Do)) (RS .right x):=by
 rw[mD,a7,Set.qV]
@[simp]
lemma eB{x:aj}{P:aj→Prop}:(∀y∈(RS .left ((RO x))),P y)↔
  P 0∧∀r:Do,0<r→∀y∈(RS .left x),P (r*(RO y)):=by
 rw[du,forall_mem_insert,forall_mem_image2]
 rfl
@[simp]
lemma fx{x:aj}{P:aj→Prop}:(∀y∈(RS .right ((RO x))),P y)↔
  ∀r:Do,0<r→∀y∈(RS .right x),P (r*(RO y)):=by
 rw[de]
 exact forall_mem_image2
@[simp]
lemma uR{x:aj}{P:aj→Prop}:(∃y∈(RS .left ((RO x))),P y)↔
  P 0∨∃r:Do,0<r∧∃y∈(RS .left x),P (r*(RO y)):=by
 rw[du,exists_mem_insert,exists_mem_image2]
 rfl
@[simp]
lemma tD{x:aj}{P:aj→Prop}:(∃y∈(RS .right ((RO x))),P y)↔
  ∃r:Do,0<r∧∃y∈(RS .right x),P (r*(RO y)):=by
 rw[de]
 exact exists_mem_image2
@[simp]
lemma s6(x:aj):0∈(RS .left ((RO x))):=by
 simp[du]
lemma qW{x y:aj}{r:Do}(hr:0≤r)
  (hy:y∈(RS .left x)):r*(RO y)∈(RS .left ((RO x))):=by
 obtain rfl | hr:=hr.eq_or_lt
 ·simp
 ·rw[du]
  apply mem_insert_of_mem
  use r,hr,y
lemma kR{x y:aj}{r:Do}(hr:0<r)
  (hy:y∈(RS .right x)):r*(RO y)∈(RS .right ((RO x))):=by
 rw[de]
 use r,hr,y
lemma ic{x y:aj}(n:ℕ)(hy:y∈(RS .left x)):
  n*(RO y)∈(RS .left ((RO x))):=by
 simpa using qW n.cast_nonneg hy
lemma mW{x y:aj}{n:ℕ}(hn:0<n)
  (hy:y∈(RS .right x)):n*(RO y)∈(RS .right ((RO x))):=by
 simpa using kR (n.cast_pos.2 hn) hy
lemma nE{x y:aj}(hy:y∈(RS .left x)):
  (RO y)∈(RS .left ((RO x))):=by
 simpa using ic 1 hy
lemma m8{x y:aj}(hy:y∈(RS .right x)):
  (RO y)∈(RS .right ((RO x))):=by
 simpa using mW one_pos hy
lemma yw(x:aj):(¬(RO x)≤0):=
 sD (s6 x)
lemma wE(x:aj)[ak ((RO x))]:0<(RO x):=by
 simpa using yw x
@[simp]
lemma g3:(RO (0:aj))=1:=by
 refine aj.ext fun p↦ ?_;cases p<;>simp[du,de]
namespace ak
variable{x y z w:aj}[ak x][ak y][ak z][ak w]
lemma eU{x y:aj}[ak x][ak y]
  [ak ((RO x))][ak ((RO y))]:
  (x<y→∀{r:ℝ},0<r→ r*(RO x)<(RO y))∧(x≤y→(RO x)≤(RO y)):=by
 refine⟨fun nf r hr↦ ?_,fun nf↦ ?_⟩
 ·obtain(⟨z,hz,Ex⟩ | ⟨z,hz,x3⟩):=fu.1 nf.not_ge
  ·have:=nE hz
   have:=RT this;have:=RT hz
   apply((ak.vP (Real.sI hr)).2 (eU.2 Ex)).trans_lt
   obtain⟨n,hn⟩:=exists_nat_gt r
   exact((ak.kg (wE z)).2 (Real.n3.2 hn)).trans
    (ak.c1 (ic n hz))
  ·have:=m8 hz
   have:=RT this;have:=RT hz
   apply(eU.2 x3).trans_lt'
   rw[←ak.Cw (Real.sI hr),aj.div_eq_mul_inv,H4]
   grw [←ak.kp r.yu]
   obtain⟨q,hq,Jl⟩:=iV (inv_pos.2 hr)
   apply(ak.cF (kR (Dyadic.qn.1 (by exact_mod_cast hq)) hz)).trans
   rw[ak.kg (wE z)]
   simpa
 ·rw[aU,eB,fx]
  refine⟨⟨yw _, ?_⟩, ?_⟩<;>intro r hr z hz
  ·have:=nE hz
   have:=RT this;have:=RT hz
   grw [←ak.kp (Real.jF r)]
   exact(eU.1 ((ak.c1 hz).trans_le nf) (by simpa using hr)).not_ge
  ·have:=m8 hz
   have:=RT this;have:=RT hz
   have uM:0<(r:ℝ)⁻¹:=by simpa
   rw[←RW,au.gn,←le_div_iff₀' (by simpa),div_eq_inv_mul]
   simpa[←RU]using
    eU.1 (nf.trans_lt (ak.cF hz)) uM
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
protected instance an (x:aj) [ak x]:ak ((RO x)):=by
 rw[gI]
 simp_rw[aC.forall,eB,fx]
 refine⟨⟨fun r hr y hy↦ ?_,fun r hr y hy s hs z hz↦ ?_⟩,
  ⟨.zero,fun r hr y hy↦ ?_⟩,fun r hr y hy↦ ?_⟩
 all_goals (try have:=RT hy);(try have:=RT hz);have:=ak.an y
 ·exact ak.mul_pos (Dyadic.vf.2 hr) (wE y)
 ·have:=ak.an z
  rw[←ak.vW (Dyadic.vf.2 hs),←RU]
  dsimp
  simp_rw[div_eq_inv_mul,←QJ,au.cx,
   ←R5,←Real.gA,←Sd]
  apply eU.1 (ak.fD hy hz) (Qv ..)<;>simpa
 all_goals infer_instance
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
@[simp] lemma a4(x:aj)[ak x]:0<(RO x):=wE x
@[simp] lemma b0(x:aj)[ak x]:0≤(RO x):=(a4 x).le
lemma eM(r:ℝ)(h:x<y):r*(RO x)<(RO y):=by
 obtain hr | hr:=le_or_gt r 0
 ·apply(ak.mul_nonpos_of_nonpos_of_nonneg _ (b0 x)).trans_lt (a4 y)
  exact Real.zN.mpr hr
 ·exact eU.1 h hr
lemma fJ(r:Do)(h:x<y):r*(RO x)<(RO y):=by
 simpa[←RU]using eM r h
lemma kt{r:ℝ}(hr:0<r)(h:x<y):(RO x)<r*(RO y):=by
 rw[←ak.vW (Real.sI hr),aj.div_eq_mul_inv,H4]
 simpa[←RU]using eM (r⁻¹) h
lemma eY{r:Do}(hr:0<r)(h:x<y):(RO x)<r*(RO y):=by
 have hr:(0:ℝ)<r:=by simpa
 simpa[←RU]using kt hr h
lemma a0(r:ℝ){s:ℝ}(hs:0<s)(h:x<y):
  r*(RO x)<s*(RO y):=by
 rw[←ak.vW (Real.sI hs),←RU]
 dsimp
 rw[div_eq_mul_inv,H4,←QJ,←Real.gA,←Sd]
 exact eM _ h
lemma lz(r:Do){s:Do}(hs:0<s)(h:x<y):
  r*(RO x)<s*(RO y):=by
 have hs:(0:ℝ)<s:=by simpa
 simpa[←RU]using a0 r hs h
lemma l1{r:ℝ}(s:ℝ)(hr:r<0)(h:y<x):
  r*(RO x)<s*(RO y):=by
 simpa[←RU]using a0 (-s) (Left.neg_pos_iff.2 hr) h
lemma oE(r s:ℝ){t:ℝ}(ht:0<t)
   (hx:x<z)(hy:y<z):r*(RO x)+s*(RO y)<t*(RO z):=by
 have h:0<t/2:=by simpa
 apply(QM
  (a0 r h hx) (a0 s h hy)).trans_le
 simp[←RW,←P7]
lemma dg(r s:Do){t:Do}(ht:0<t)
  (hx:x<z)(hy:y<z):r*(RO x)+s*(RO y)<t*(RO z):=by
 have ht:(0:ℝ)<t:=by simpa
 simpa[←RU]using oE r s ht hx hy
@[simp]
lemma c9:(RO x)<(RO y)↔x<y:=by
 constructor
 ·contrapose
  repeat rw[ak.not_lt]
  exact eU.2
 ·simpa using fJ 1
@[simp]
lemma cr:(RO x)≤(RO y)↔x≤y:=by
 rw[←ak.not_lt,c9,ak.not_lt]
lemma Dr(h:(AB (· ≤·) x y)):(AB (· ≤·) (RO x) (RO y)):=by
 simpa[AB]using h
lemma ku(r:ℝ)(x:aj.{u})[ak x]:
  (AB (· ≤·) (r*(RO x)) (RP (RR ((fun s:ℝ↦s*(RO x))'' IR r) ((fun s:ℝ↦s*(RO x))'' If r)) ⟨⟩)):=by
 apply da.gf
 ·simp[da]
 all_goals
  simp only[b9,aC.rI,aC.pK,
   cC,RR,Rz]
  rintro(_ | _) a ha b hb
 ·rw[Real.iT]at ha
  rw[du]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain(rfl | ⟨a,-,y,hy,rfl⟩):=hb;·aesop
  have:=RT hy
  obtain⟨t,ht,vg⟩:=Q4 (Set.mem_ofPred.1 hs)
  use t,vg
  have:=(a0 ((r-s)*a) (PC.2 ht) (c1 hy)).le
  simp[←RW,aN]at this⊢
  linarith only[this]
 ·rw[Real.ib]at ha
  rw[de]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain⟨a,ha,y,hy,rfl⟩:=hb
  have:=RT hy
  obtain⟨t,ht⟩:=exists_lt r
  use t,ht
  have Cz:0<(s-r)*a:=by simp_all
  have:=(a0 (s-t) Cz (cF hy)).le
  simp[←RW,aN]at this⊢
  linarith only[this]
 ·rw[Real.iT]at ha
  rw[aC.rH,de]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain⟨a,ha,y,hy,rfl⟩:=hb
  have:=RT hy
  obtain⟨t,ht⟩:=exists_gt r
  use t,ht
  have Aw:0<(r-s)*a:=by simp_all
  have:=(a0 (t-s) Aw (cF hy)).le
  simp[←RW,aN]at this⊢
  linarith only[this]
 ·rw[Real.ib]at ha
  rw[aC.pJ,du]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain(rfl | ⟨a,-,y,hy,rfl⟩):=hb;·aesop
  have:=RT hy
  obtain⟨t,ht,vg⟩:=Q4 (Set.mem_ofPred.1 hs)
  use t,ht
  have:=(a0 ((s-r)*a) (PC.2 vg) (c1 hy)).le
  simp[←RW,aN]at this⊢
  linarith only[this]
lemma yx{r s:Do}(hr:0<r)(hs:0<s)
  (h₁:x<z)(h₂:y<w)(Hs:(AB (· ≤·) (RO (x+w)) ((RO x)*(RO w))))
  (Ht:(AB (· ≤·) (RO (z+y)) ((RO z)*(RO y))))(JS:(AB (· ≤·) (RO (z+w)) ((RO z)*(RO w)))):
  aN ((RO x)) ((RO y)) (r*(RO z)) (s*(RO w))<(RO (x+y)):=by
 apply R1.2
 have H:r*(RO (z+y))+s*(RO (x+w))<(RO (x+y))+↑(r*s)*(RO (z+w)):=by
  apply(dg ..).trans (lt_add_of_pos_left ..)<;>simp_all
 rw[←RU,←au.bR]at*
 convert H using 1<;>simp_all<;>ring_nf
lemma xK{r s:Do}(hr:0<r)(hs:0<s)
  (h₁:z<x)(h₂:w<y)(Hs:(AB (· ≤·) (RO (x+w)) ((RO x)*(RO w))))
  (Ht:(AB (· ≤·) (RO (z+y)) ((RO z)*(RO y))))(JS:(AB (· ≤·) (RO (z+w)) ((RO z)*(RO w)))):
  aN ((RO x)) ((RO y)) (r*(RO z)) (s*(RO w))<(RO (x+y)):=by
 apply R1.2
 have H:r*(RO (z+y))+s*(RO (x+w))<(1:Do)*(RO (x+y))+(r*s)*(RO (z+w)):=by
  apply(dg ..).trans (QF ..)<;>simp_all
 rw[←RU,←au.bR]at*
 convert H using 1<;>simp_all<;>ring_nf
lemma sJ{r s:Do}(hr:0<r)(hs:0<s)
  (h₁:x<z)(h₂:w<y)(Hs:(AB (· ≤·) (RO (z+y)) ((RO z)*(RO y))))(Ht:(AB (· ≤·) (RO (z+w)) ((RO z)*(RO w)))):
  (RO (x+y))<aN ((RO x)) ((RO y)) (r*(RO z)) (s*(RO w)):=by
 apply R6.2
 have H:(1:Do)*(RO (x+y))+↑(r*s)*(RO (z+w))
   <r*(RO (z+y))+s*(RO x)*(RO w):=by
  apply(dg ..).trans (QF ..)<;>simp_all
 rw[←RU,←au.bR]at*
 convert H using 1<;>simp_all<;>ring_nf
lemma cG(x y:aj)[ak x][ak y]:(AB (· ≤·) (RO (x+y)) ((RO x)*(RO y))):=by
 rw[AB,aU,aU]
 simp only[eB,fx,forall_and,
  dQ,b9,aC.forall,
  aC.Cd,aC.Bc,aC.rH,aC.pJ]
 repeat any_goals constructor
 on_goal 1=>exact(ak.mul_pos (a4 _) (a4 _)).not_ge
 on_goal 7=>simp
 all_goals intro r hr z hz
 any_goals intro s hs w hw
 all_goals (try have:=RT hz);(try have:=RT hw);apply Qq
 ·grw [d6 (cG ..),←fh]
  rw[ak.kg (a4 _)]
  exact fJ r (ak.c1 hz)
 ·grw [d6 (cG ..),H4 (r:aj),fh]
  rw[ak.mC (a4 _),H4]
  exact fJ r (ak.c1 hz)
 ·rw[q4,H4 (r:aj)]
  grw [←fh,H4,←d6 (cG ..)]
  exact eY hr (add_right_strictMono (ak.cF hz))
 ·rw[rK,Fg]
  apply sJ hs hr (ak.cF hw) (ak.c1 hz)<;>
   rw[Fg,H4]<;>exact cG ..
 ·rw[qg]
  grw [fh,←d6 (cG ..)]
  exact eY hr (add_left_strictMono (ak.cF hz))
 ·exact sJ hr hs (ak.cF hz) (ak.c1 hw)
   (cG ..) (cG ..)
 ·rw[qg]
  grw [fh,←d6 (cG ..)]
  exact fJ r (add_left_strictMono (ak.c1 hz))
 ·rw[q4,H4]
  grw [fh,H4 ((RO z)),←d6 (cG ..)]
  exact fJ _ (add_right_strictMono (ak.c1 hz))
 ·exact xK hr hs (ak.c1 hz) (ak.c1 hw)
   (cG ..) (cG ..) (cG ..)
 ·exact yx hr hs (ak.cF hz) (ak.cF hw)
   (cG ..) (cG ..) (cG ..)
 ·grw [d6 (cG ..),←fh]
  rw[ak.kg (a4 _)]
  exact eY hr (ak.cF hz)
 ·grw [d6 (cG ..),H4 (r:aj),fh]
  rw[ak.mC (a4 _),H4]
  exact eY hr (ak.cF hz)
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
end ak
end aj
namespace au
open aj
variable{x y:au}
instance:ao au where
 an:=Quotient.lift (fun x↦mk ((RO x))) fun _ _ h↦kQ (ak.Dr h)
@[simp]
lemma en(x:aj)[ak x]:mk ((RO x))=(RO (mk x)):=
 rfl
@[simp]
lemma g3:(RO (0:au))=1:=
 kQ aj.g3.antisymmRel
@[simp]
lemma a4:∀x:au,0<(RO x):=by
 rintro⟨x,_⟩
 exact ak.a4 x
@[simp]
lemma b0(x:au):0≤(RO x):=
 (a4 x).le
@[simp]
lemma fi(x:au):(RO x)≠0:=
 (a4 x).ne'
@[simp]
lemma Ax(x:au): |(RO x)| =(RO x):=
 Qt (a4 x)
lemma vh:St (RO:au→au):=by
 rintro⟨x,_⟩ ⟨y,_⟩
 exact ak.c9.2
@[simp]
lemma cr:(RO x)≤(RO y)↔x≤y:=
 vh.le_iff_le
@[simp]
lemma JT:(RO x)=(RO y)↔x=y:=
 vh.injective.eq_iff
@[simp]
lemma eS:∀x y:au,(RO (x+y))=(RO x)*(RO y):=by
 rintro⟨x,_⟩ ⟨y,_⟩
 exact kQ (ak.cG x y)
lemma eM(r:ℝ)(h:x<y):r*(RO x)<(RO y):=by
 cases x using ind;cases y using ind;exact ak.eM r h
lemma kt{r:ℝ}(hr:0<r)(h:x<y):(RO x)<r*(RO y):=by
 cases x using ind;cases y using ind;exact ak.kt hr h
lemma a0(r:ℝ){s:ℝ}(hs:0<s)(h:x<y):
  r*(RO x)<s*(RO y):=by
 cases x using ind;cases y using ind;exact ak.a0 r hs h
open ArchimedeanClass
@[simp]
lemma CA{r:ℝ}(hr:r≠0):PK (r:au)=0:=
 mk_map_of_archimedean' Real.fv hr
instance:ValuativeRel au:=
 .ofValuation (RL _)
instance:(RL au).Compatible where
 vle_iff_le _ _:= .rfl
lemma wF{x y:au}:x≤ᵥ y↔PK y≤ .mk x:=
 .rfl
lemma mX{x y:au}:x<ᵥ y↔PK y< .mk x:=
 (RL _).vlt_iff_lt
lemma qc{x y:au}:x=ᵥ y↔PK x= .mk y:=
 (RL _).veq_iff_eq
@[simp] lemma Lb{x y:au}:x=ᵥ -y↔x=ᵥ y:=by simp[qc]
@[simp] lemma GG{x y:au}:-x≤ᵥ y↔x≤ᵥ y:=by simp[wF]
lemma fp:
  StrictAnti fun x:au↦PK ((RO x)):=by
 refine fun x y h↦(mk_antitoneOn (b0 _) (b0 _)
  (cr.2 h.le)).lt_of_not_ge fun⟨n,hn⟩↦hn.not_gt ?_
 simpa using eM n h
@[simp]
lemma yy:(RO x)<ᵥ (RO y)↔x<y:=
 mX.trans fp.lt_iff_gt
@[simp]
lemma sK:(RO x)≤ᵥ (RO y)↔x≤y:=
 wF.trans fp.le_iff_ge
@[simp]
lemma yA:(RO x)=ᵥ (RO y)↔x=y:=
 qc.trans fp.injective.eq_iff
lemma v5{x:aj}[ak x](h:0<x)
  (Hl:∀y (h:y∈(RS .left x)),0<y→have:=ak.aw h;
    PK (mk y)≠ .mk (mk x)):
  ∀y (h:y∈(RS .left x)),0<y→have:=ak.aw h;
   PK (mk x)< .mk (mk y):=
 fun y hy qb↦lt_of_le_of_ne' (mk_antitoneOn qb.le h.le (ak.c1 hy).le) (Hl y hy qb)
lemma vi{x:aj}[ak x](h:0<x)
  (Hr:∀y (h:y∈(RS .right x)),have:=ak.aw h;
    PK (mk y)≠ .mk (mk x)):
  ∀y (h:y∈(RS .right x)),have:=ak.aw h;
   PK (mk y)< .mk (mk x):=
 fun y hy↦have qb:=(ak.cF hy);
  Qn (mk_antitoneOn h.le (h.trans qb).le qb.le) (Hr y hy)
local instance (x:aj) [ak x] (y:((RS .left x)∩If 0:)):ak y:=
 .aw y.2.1
lemma l3{x:aj}[ak x](h:0<x)
  {f:((RS .left x)∩If 0:)→Subtype ak.{u}}{g:(RS .right x)→Subtype ak.{u}}
  (hf:∀y,PK ((RO (mk (f y).1)))= .mk (mk y.1))
  (hg:∀y,PK ((RO (mk (g y).1)))= .mk (mk y.1))
  (Hl:∀y (h:y∈(RS .left x)),0<y→have:=ak.aw h;
    PK (mk y)≠ .mk (mk x))
  (Hr:∀y (h:y∈(RS .right x)),have:=ak.aw h;
    PK (mk y)≠ .mk (mk x)):
  ak (RP (RR (PE (Subtype.val∘f)) (PE (Subtype.val∘g))) ⟨⟩):=by
 apply ak.mk
 ·simp_rw[bd,a7]
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  simp_rw[Ro,←mk_lt_mk,←yy,mX,hf,hg]
  exact(vi h Hr _ b.2).trans (v5 h Hl _ a.2.1 a.2.2)
 ·aesop (add simp[Su])
lemma pS{x:aj.{u}}[ak x](h:0<x)
  {f:((RS .left x)∩If 0:)→Subtype ak.{u}}{g:(RS .right x)→Subtype ak.{u}}
  (hf:∀y,PK ((RO (mk (f y).1)))= .mk (mk y.1))
  (hg:∀y,PK ((RO (mk (g y).1)))= .mk (mk y.1))
  (Hl:∀y (h:y∈(RS .left x)),0<y→have:=ak.aw h;
    PK (mk y)≠ .mk (mk x))
  (Hr:∀y (h:y∈(RS .right x)),have:=ak.aw h;
    PK (mk y)≠ .mk (mk x)):
  (AB (· ≤·) (RO (RP (RR (PE (Subtype.val∘f)) (PE (Subtype.val∘g))) ⟨⟩)) x):=by
 have NI:=v5 h Hl
 have NJ:=vi h Hr
 have:=l3 h hf hg Hl Hr
 apply(da.gf ..).symm
 ·constructor
  ·simp_rw[eB,bd,forall_mem_range,
    Ro,←RW]
   refine⟨h.not_ge,fun r hr y↦(Rs ?_ h.le).not_ge⟩
   simpa[hr.ne',hf]using NI _ y.2.1 y.2.2
  ·simp_rw[fx,a7,forall_mem_range,
    Ro,←RW]
   refine fun r hr y↦(Rs ?_ ?_).not_ge
   ·simpa[hr.ne',hg]using NJ _ y.2
   ·simpa using hr.le
 all_goals
  intro y hy
  have:=RT hy
  simp only[tD,uR]
 ·refine or_iff_not_imp_left.2 fun qb↦ ?_
  rw[ak.not_le]at qb
  obtain⟨(_ | n),hn⟩:=(hf ⟨y,hy,qb⟩).le
  ·apply(qb.not_antisymmRel_symm _).elim
   simpa[←bR]using hn
  ·refine⟨n+1,mod_cast n.succ_pos, ?_⟩
   simp_rw[bd,exists_range_iff,Ro,←RW]
   use ⟨y,hy,qb⟩
   convert←hn
   ·exact Qt qb
   ·simp
 ·obtain⟨r,hr,uM⟩:=wS.1 (hg ⟨y,hy⟩).ge
  refine⟨r,hr, ?_⟩
  simp_rw[a7,exists_range_iff,Ro,←RW]
  use ⟨y,hy⟩
  convert←uM using 1
  ·simp
  ·exact Qt<| h.trans (ak.cF hy)
lemma l5{x:aj.{u}}[ak x](h:0<x):
  ∃y:Subtype ak,PK ((RO (mk y)))= .mk (mk x):=by
 have K9 (y:((RS .left x)∩If 0:)):
   ∃z:Subtype ak,PK ((RO (mk z)))= .mk (mk y):=
  have:=y.2.1;l5 y.2.2
 have La (y:(RS .right x)):
   ∃z:Subtype ak,PK ((RO (mk z)))= .mk (mk y):=
  l5 (h.trans (ak.cF y.2))
 choose f hf using K9
 choose g hg using La
 by_contra! H
 have Hf (y:aj) (h:y∈(RS .left x)) (hy:0<y):
   have:=ak.aw h;PK (mk y)≠PK (mk x):=by
  dsimp
  rw[←hf ⟨y,h,hy⟩]
  exact H _
 have Hg (y:aj) (h:y∈(RS .right x)):
   have:=ak.aw h;PK (mk y)≠PK (mk x):=by
  dsimp
  rw[←hg ⟨y,h⟩]
  exact H _
 have:=l3 h hf hg Hf Hg
 apply H ⟨_,this⟩
 congr
 rw[←en,bR]
 exact pS h hf hg Hf Hg
termination_by x
decreasing_by (all_goals solve_by_elim [PL,P5,PS,P6,R2,RX,Su])
lemma vj(h:x≠0):∃y,(RO y)=ᵥ x:=by
 simp_rw[qc]
 obtain h | h:=h.lt_or_gt<;>cases x using ind
 ·obtain⟨⟨y,_⟩,hy⟩:=l5 (aj.vG.2 h)
  use .mk y
  simpa using hy
 ·obtain⟨⟨y,_⟩,hy⟩:=l5 h
  exact⟨_,hy⟩
def wlog(x:au):au:=
 if h:x=0 then 0 else Rh (vj h)
@[simp]
lemma Jo:wlog 0=0:=
 Qe rfl
lemma dC (h:x≠0):(RO (wlog x))=ᵥ x:=by
 rw[wlog,Qr h]
 exact Q6 (vj h)
@[simp]
lemma zO(h:x≠0):PK ((RO x.wlog))= .mk x:=
 qc.1 (dC h)
lemma ie(h:(RO y)=ᵥ x):wlog x=y:=by
 obtain rfl | hx:=PN x 0
 ·simp at h
 ·grw [←dC hx,yA]at h
  rwa[eq_comm]at h
@[simp]
lemma CB(h:x≠0):wlog x=y↔(RO y)=ᵥ x:=
 ⟨fun hy↦hy▸dC h,ie⟩
lemma xM(h:x=ᵥ y):wlog x=wlog y:=by
 obtain rfl | hy:=PN y 0;·simp_all
 apply ie
 grw [dC hy]
 rwa[ValuativeRel.veq_comm]
@[simp]
lemma g4(x:au):wlog ((RO x))=x:=by
 simp
@[simp]
lemma JU(x:au):wlog (-x)=wlog x:=by
 obtain rfl | hx:=PN x 0
 ·simp
 ·apply ie
  simpa using dC hx
lemma zP:MonotoneOn wlog (If 0):=by
 intro a ha b hb h
 grw [←sK,dC ha.ne',dC hb.ne']
 apply mk_antitoneOn ha.le hb.le h
lemma tE{x y:au}(h:y<ᵥ x):wlog (x+y)=wlog x:=by
 apply xM
 rw[qc,mk_add_eq_mk_left (mX.1 h)]
lemma mY(hx:x≠0)(hy:y≠0):wlog x≤wlog y↔x≤ᵥ y:=by
 rw[←sK]
 constructor
 ·intro h
  grw [dC hx,dC hy]at h
  exact h
 ·intro h
  grw [dC hx,dC hy]
  exact h
lemma nk(hx:x≠0)(h:x≤ᵥ y):wlog x≤wlog y:=by
 obtain rfl | hy:=PN y 0;·simp_all
 rwa[mY hx hy]
lemma fy(hx:x≠0)(hy:y≠0):wlog x<wlog y↔x<ᵥ y:=by
 rw[←not_le,mY hy hx,ValuativeRel.not_vle]
lemma wT (hx:x≠0)(h:x<ᵥ y):wlog x<wlog y:=by
 obtain rfl | hy:=PN y 0;·simp at h
 rwa[fy hx hy]
@[simp]
lemma tF{x y:au}(hx:x≠0)(hy:y≠0):wlog (x*y)=wlog x+wlog y:=by
 apply ie
 rw[eS]
 apply ValuativeRel.mul_veq_mul<;>exact dC ‹_›
@[simp]
lemma nF(r:ℝ):wlog r=0:=by
 obtain rfl | hr:=PN r 0
 ·simp
 ·rw[CB (by simpa),qc,CA hr,g3,ArchimedeanClass.mk_one]
@[simp]
lemma jG(x:au):
  PK (x/(RO x.wlog))= .mk x- .mk x:=by
 obtain rfl | hx:=PN x 0<;>simp_all
lemma l6{x:au}(hx:x≠0):
  PK (x/(RO x.wlog))=0:=by
 rw[jG,LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top]
 simpa
end au
end
namespace au
open ArchimedeanClass
def bf(x:au):ℝ:=
 stdPart (x/(RO x.wlog))
@[simp]
lemma vw(r:ℝ):bf r=r:=by
 rw[bf,nF,g3,div_one]
 exact stdPart_map_real Real.fv r
@[simp]
lemma v7(n:ℕ):bf n=n:=
 by simpa using vw n
@[simp]
lemma D5:bf 0=0:=
 by simpa using v7 0
@[simp]
lemma Ez(x:au):bf (-x)=-bf x:=by
 simp[bf,neg_div]
@[simp]
lemma EA(x y:au):
  bf (x*y)=bf x*bf y:=by
 unfold bf
 by_cases hx:x=0;·simp[hx]
 by_cases hy:y=0;·simp[hy]
 rw[tF hx hy,eS,←stdPart_mul,mul_div_mul_comm]
 all_goals
  rw[jG,
   LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top]
  simpa
@[simp]
lemma D6(x:au):bf ((RO x))=1:=by
 simp[bf]
@[simp]
lemma qv{x:au}:bf x=0↔x=0:=by
 simp[bf,-Q2]
lemma wU{x:au}(h:0≤x):0≤bf x:=
 stdPart_nonneg<| div_nonneg h (b0 _)
lemma wV{x:au}(h:x≤0):bf x≤0:=
 stdPart_nonpos<| div_nonpos_of_nonpos_of_nonneg h (b0 _)
@[simp]
lemma tG{x:au}:0≤bf x↔0≤x:=by
 refine⟨?_,wU⟩
 contrapose!
 refine fun h↦(wV h.le).lt_of_ne ?_
 rw[ne_eq,qv]
 exact h.ne
@[simp]
lemma Bm{x:au}:bf x≤0↔x≤0:=by
 simpa using tG (x:=-x)
lemma tH(x:au):MonotoneOn bf (wlog ⁻¹' {x}):=by
 rintro y rfl z (hw:wlog _=_) h
 obtain rfl | hy:=PN y 0;·simpa
 obtain rfl | hz:=PN z 0;·simpa
 ·rw[bf,bf,hw]
  apply stdPart_monotoneOn
  ·simp[-Q2]
  ·rw[←hw];simp[-Q2]
  ·simpa[div_eq_mul_inv]
lemma zx{x y:au}{r:ℝ}
  (hL:∀s<r,s*(RO y)≤x)(hR:∀s>r,x≤ s*(RO y)):stdPart (x/(RO y))=r:=by
 apply stdPart_eq Real.fv<;>intro s hs
 ·rw[le_div_iff₀ (a4 _)]
  exact hL s hs
 ·rw[div_le_iff₀ (a4 _)]
  exact hR s hs
lemma D7{x y:au}{r:ℝ}(hr:r≠0)
  (hL:∀s<r,s*(RO y)≤x)(hR:∀s>r,x≤ s*(RO y)):x.wlog=y:=by
 apply ie
 rw[qc,eq_comm,←LinearOrderedAddCommGroupWithTop.sub_eq_zero (by simp),
  ←Q2,←stdPart_eq_zero.ne_left]
 exact(zx hL hR).trans_ne hr
lemma zQ{x y:au}{r:ℝ}(hr:r≠0)
  (hL:∀s<r,s*(RO y)≤x)(hR:∀s>r,x≤ s*(RO y)):bf x=r:=by
 rw[bf,D7 hr hL hR,zx hL hR]
lemma s7{x y:au}(h:y<ᵥ x):
  bf (x+y)=bf x:=by
 rw[bf,bf,add_div,tE h,stdPart_add_eq_left]
 rw[Q2,RJ]
 left
 rwa[qc.1 (dC h.ne_zero),←mX]
def a8(x:au):au:=
 x.bf*(RO x.wlog)
@[simp]
lemma v8(r:ℝ):a8 r=r:=by
 simp[a8]
@[simp]
lemma wW(n:ℕ):a8 n=n:=
 by simpa using v8 n
@[simp]
lemma tI:a8 0=0:=
 by simpa using wW 0
@[simp]
lemma vk(x:au):a8 (-x)=-a8 x:=by
 simp[a8]
@[simp]
lemma E0(x y:au):a8 (x*y)=a8 x*a8 y:=by
 obtain rfl | hx:=PN x 0;·simp
 obtain rfl | hy:=PN y 0;·simp
 simp[a8,tF hx hy,mul_mul_mul_comm]
@[simp]
lemma EB(x:au):a8 ((RO x))=(RO x):=by
 simp[a8]
@[simp]
lemma q9{x:au}:a8 x=0↔x=0:=by
 simp[a8]
@[simp]
lemma uS{x:au}:0≤a8 x↔0≤x:=by
 simp[a8]
@[simp]
lemma uT{x:au}:a8 x≤0↔x≤0:=by
 simp[a8,mul_nonpos_iff]
lemma nG{x:au}(hx:x≠0):
  PK x< .mk (x-x.a8):=by
 rw[←LinearOrderedAddCommGroupWithTop.sub_lt_sub_iff_left_of_ne_top
  (a:= .mk<| (RO x.wlog)) (by simp)]
 simp_rw[←Q2,sub_div,l6 hx]
 convert mk_sub_stdPart_pos Real.fv _
 ·simp only[a8,bf];rw[mul_div_cancel_right₀ _ (by simp)];rfl
 ·rw[l6 hx]
@[simp]
lemma oV(x:au):PK x.a8= .mk x:=by
 obtain rfl | hx:=PN x 0;·simp
 simpa using mk_sub_eq_mk_left (nG hx)
lemma zS(x:au):x.a8=ᵥ x:=
 qc.2 (oV x)
@[simp]
lemma pT (x:au):x.a8.wlog=x.wlog:=
 xM x.zS
@[simp]
lemma s8(x:au):x.a8.bf=x.bf:=by
 simp[a8]
lemma sL{x y:au}(hx:0≤x)(h:x≤y):
  x.a8≤y.a8:=by
 have hy:=hx.trans h
 obtain nf | nf:=(mk_antitoneOn hx hy h).eq_or_lt
 ·have JV:=xM (qc.2 nf)
  unfold a8
  rw[JV,mul_le_mul_iff_left₀ (a4 _),Real.cy]
  exact tH _ rfl JV h
 ·apply(Rs ..).le<;>simpa
lemma za:Monotone a8:=by
 intro x y h
 obtain hx | hx:=le_total 0 x
 ·exact sL hx h
 ·obtain hy | hy:=le_total 0 y
  ·exact(uT.2 hx).trans (uS.2 hy)
  ·rw[←neg_le_neg_iff,←vk,←vk]
   apply sL<;>simpa
lemma Ay{x y:au}{r:ℝ}(hr:r≠0)
  (hL:∀s<r,s*(RO y)≤x)(hR:∀s>r,x≤ s*(RO y)):a8 x=r*(RO y):=by
 rw[a8,zQ hr hL hR,D7 hr hL hR]
lemma tJ{x y:au}(h:y<ᵥ x):
  a8 (x+y)=a8 x:=by
 rw[a8,a8,s7 h,tE h]
end au
section
lemma Set.IsWF.to_subtype{α:Type*}[LT α]{s:Se α}(h:IsWF s):We s:=⟨h⟩
def RelIso.Ds{α:Type*}(r:α→α→Prop){p q:α→Prop}(H:∀x,p x↔q x):
  Subrel r p≃r Subrel r q where
 map_rel_iff':= .rfl
 __:=Equiv.subtypeEquiv (Equiv.refl _) H
instance{α β:Type*}{r:α→α→Prop}{s}[IsWellOrder β s]:Subsingleton (r≃r s) where
 allEq f g:=by
  ext x
  change f.toInitialSeg x=g.toInitialSeg x
  congr 1
  subsingleton
def Az{R:Type*}[Ring R]:R≃+*Lex R where
 toFun:=GE
 invFun:=AC
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
open Order Set
def surrealHahnSeriesSubfield:Subfield (Lex<| HahnSeries auᵒᵈ ℝ):=
 have:Fact (_<_):=⟨Cardinal.aleph0_lt_univ.{u,u}⟩
 (HahnSeries.cardSuppLTSubfield auᵒᵈ ℝ .univ).comap Az.toRingHom
def ah:Type (u+1):=
 surrealHahnSeriesSubfield
namespace ah
instance:Field ah:=
 inferInstanceAs (Field surrealHahnSeriesSubfield)
instance:L1 ah:=
 inferInstanceAs (L1 surrealHahnSeriesSubfield)
instance:Rw ah:=
 inferInstanceAs (Rw surrealHahnSeriesSubfield)
instance:IsOrderedRing ah:=IsStrictOrderedRing.toIsOrderedRing
open Cardinal in
def mk(f:au.{u}→ℝ)(Fw:Sm.{u} (Function.support f))
  (wf:(Function.support f).WellFoundedOn (· >·)):ah where
 val:=GE ⟨f∘OrderDual.ofDual,IsWF.isPWO wf⟩
 property:=by rwa[small_iff_lift_mk_lt_univ,lift_id,univ_umax.{u,u}]at Fw
def coeff(x:ah)(i:au):ℝ:=
 x.1.coeff<| OrderDual.toDual i
@[simp] lemma Fx(f Fw wf):coeff (mk f Fw wf)=f:=(rfl)
@[simp] lemma In:coeff 0=0:=(rfl)
@[simp]
lemma zb(x:ah):(-x).coeff=-x.coeff:=(rfl)
@[simp]
lemma rG(x y:ah):(x+y).coeff=x.coeff+y.coeff:=(rfl)
lemma fj(x y:ah)(i:au):
  (x+y).coeff i=x.coeff i+y.coeff i:=(rfl)
lemma ext{x y:ah}(h:x.coeff=y.coeff):x=y:=
 Subtype.ext<| HahnSeries.ext h
def support(x:ah):Se au:=
 Function.support x.coeff
@[simp]
lemma mem_support_iff{x:ah}{i:au}:i∈x.support↔x.coeff i≠0:=
 .rfl
lemma dZ{x:ah}{i:au}:i∉x.support↔x.coeff i=0:=
 mem_support_iff.not_left
@[simp]
lemma zc{x:ah}:support x=∅↔x=0:=by
 simp only[RM,mem_support_iff,not_not]
 exact⟨fun h↦ah.ext (funext h),by rintro rfl;simp⟩
@[simp]
lemma GH:support 0=∅:=
 zc.2 rfl
lemma eC{x y:ah}:(x+y).support⊆x.support∪y.support:=
 Function.support_add ..
lemma vx(x:ah):x.support.WellFoundedOn (· >·):=
 x.1.isWF_support
instance(x:ah):WellFoundedGT x.support:=
 x.1.isWF_support.to_subtype
instance(x:ah):
  IsWellOrder x.support (Subrel (· >·) (· ∈x.support)):=
 inferInstanceAs (IsWellOrder x.support (· >·))
instance Gn(x:ah.{u}):Sm.{u} x.support:=by
 rw[Cardinal.small_iff_lift_mk_lt_univ,Cardinal.lift_id]
 exact lt_of_lt_of_eq x.2 Cardinal.univ_umax.symm
lemma zd{x y:ah}:x<y↔toColex x.coeff<toColex y.coeff:= .rfl
def single(x:au)(r:ℝ):ah:=
 mk (Pi.single x r) (QH Pi.support_single_subset)
  (WellFoundedOn.subset wellFoundedOn_singleton Pi.support_single_subset)
@[simp]
lemma coeff_single(x:au)(r:ℝ):(single x r).coeff=Pi.single x r:=(rfl)
@[simp]
lemma yB(x:au)(r:ℝ):(single x r).coeff x=r:=by
 aesop
lemma dh{x y:au}(h:x≠y)(r:ℝ):(single x r).coeff y=0:=by
 aesop
@[simp] lemma CD(x:au):single x 0=0:=by
 apply ah.ext;simp
lemma support_single_subset{x:au}{r:ℝ}:support (single x r)⊆{x}:=by
 intro y;aesop (add simp QZ)
def cb(x:ah)(i:au):ah:=
 let g j:=if i<j then x.coeff j else 0
 have hg:Function.support g⊆x.support:=by simp[g]
 mk _ (QH hg) (WellFoundedOn.subset x.vx hg)
lemma coeff_trunc(x:ah)(i:au):
  (x.cb i).coeff=fun j↦if i<j then x.coeff j else 0:=
 (rfl)
@[simp]
lemma cT{x:ah}{i j:au}(h:i<j):
  (x.cb i).coeff j=x.coeff j:=
 if_pos h
@[simp]
lemma eo{x:ah}{i j:au}(h:j≤ i):
  (x.cb i).coeff j=0:=
 if_neg h.not_gt
@[simp]
lemma dU(x:ah)(i:au):
  (x.cb i).support=x.support∩If i:=by
 ext;simp[coeff_trunc,and_comm]
lemma mE(x:ah)(i:au):
  (x.cb i).support⊆x.support:=by
 simp
lemma wX{x:ah}{i j:au}(h:x.coeff i=0):
  (x.cb j).coeff i=0:=by
 simp[coeff_trunc,h]
lemma xN{x:ah}{i j:au}(h:j∈(x.cb i).support):
  (x.cb i).coeff j=x.coeff j:=by
 aesop
@[simp]
lemma Io(i:au):cb 0 i=0:=by
 apply ah.ext;ext;simp[coeff_trunc]
@[simp]
lemma ov(x y:ah)(i:au):
  (x+y).cb i=x.cb i+y.cb i:=by
 apply ah.ext;ext;simp[coeff_trunc];split_ifs<;>simp
@[simp]
lemma fq{i j:au}{r:ℝ}(h:i≤j):
  (single i r).cb j=0:=by
 apply ah.ext;ext k;simp only[coeff_trunc,coeff_single,QZ]
 split_ifs<;>first | rfl | (subst_vars;order)
lemma oW{x:ah}{i:au}:
  x.cb i=x↔∀j∈x.support,i<j:=by
 refine⟨fun hx j hj↦ ?_,fun _↦ ?_⟩
 ·by_contra! hi
  apply_fun (coeff · j)at hx
  rw[eo hi]at hx
  exact hj hx.symm
 ·apply ah.ext;ext j
  by_cases j∈x.support<;>aesop (add simp coeff_trunc)
alias ⟨_,fE⟩:=oW
lemma v9(x:ah):x∈PE x.cb:=by
 refine⟨(RP (RR (∅) x.support) (by first | trivial | assumption | aesop)),fE ?_⟩
 intro j hj
 exact au.bn hj
lemma AA{x:ah}{i j:au}(h:j∈(x.cb i).support):i<j:=by
 rw[dU]at h;exact h.2
lemma wa{x y:ah}{i:au}
  (h:∀j,i<j→x.coeff j=y.coeff j):x.cb i=y.cb i:=by
 apply ah.ext;ext j;simp only[coeff_trunc];split_ifs with h'
 exacts [h j h',rfl]
lemma kv{x:ah}{i j:au}(h:i≤j)
  (H:∀k,i<k→k≤j→x.coeff k=0):x.cb i=x.cb j:=by
 apply ah.ext;ext k
 obtain hi | hi:=le_or_gt k i
 ·rw[eo hi,eo (hi.trans h)]
 ·rw[cT hi]
  obtain hj | hj:=lt_or_ge j k
  ·rw[cT hj]
  ·rw[eo hj]
   exact H _ hi hj
lemma tK{x:ah}{i:au}(hi:i∈lowerBounds x.support):
  x.cb i+single i (x.coeff i)=x:=by
 apply ah.ext;ext j
 have:=@hi j
 aesop (add simp[le_iff_lt_or_eq',coeff_trunc,QZ])
open Ordinal
local instance (x:ah.{u}):IsWellOrder (Shrink.{u} x.support) (· >·):=
 (orderIsoShrink x.support).dual.symm.toRelIsoLT.toRelEmbedding.isWellOrder
def aG(x:ah.{u}):rq.{u}:=
 type (α:=Shrink.{u} x.support) (· >·)
@[simp]
lemma uU(x:ah.{u}):
  type (α:=x.support) (· >·)=lift.{u+1} x.aG:=
 ((orderIsoShrink x.support).dual.toRelIsoLT.trans
   (RelIso.preimage Equiv.ulift _).symm).ordinalType_congr
@[simp]
lemma AD{x:ah}:aG x=0↔x=0:=by
 rw[←lift_inj,←uU,lift_zero,type_eq_zero_iff_isEmpty]
 aesop
@[simp]
lemma Hu:aG 0=0:=
 AD.2 rfl
def f3(x:ah):(· <· :IR x.aG→_)≃r (· >· :x.support→_):=
 (Ordinal.enum _).trans (orderIsoShrink x.support).toRelIsoGT.symm
@[simp]
lemma CE{x:ah}(i):x.f3.symm i<x.aG:=
 (x.f3.symm i).2
lemma cP{x:ah}:StrictAnti x.f3:=
 fun _ _↦x.f3.map_rel_iff'.2
@[simp]
lemma wb{x:ah}{i j:IR x.aG}:
  x.f3 i<x.f3 j↔j< i:=
 x.cP.lt_iff_gt
@[simp]
lemma wc{x:ah}{i j:IR x.aG}:
  x.f3 i≤x.f3 j↔j≤ i:=
 x.cP.le_iff_ge
@[simp]
lemma s9{x:ah}{i j:x.support}:
  x.f3.symm i≤x.f3.symm j↔j≤ i:=by
 simp[←wc]
lemma gg{x:ah}{i:au}(h:i∈x.support):
  ∃j,x.f3 j=i:=by
 use x.f3.symm ⟨i,h⟩
 simp
lemma ze{x y:ah}(h:x=y)(i:IR x.aG):
  (x.f3 i).1=(y.f3 ⟨i.1,h▸i.2⟩).1:=by
 subst h;rfl
@[simp]
lemma Fy{x:ah.{u}}(i:x.support):
  typein (· >·) i=lift.{u+1} (x.f3.symm i):=by
 unfold f3 aG
 rw[typein,RelEmbedding.ofMonotone_coe,←lift_id'.{u,u+1} (type _)]
 dsimp
 apply RelIso.ordinal_lift_type_eq
 refine⟨Equiv.subtypeEquiv (QV _) ?_, ?_⟩<;>simp
def er(x:ah)(i:rq):ℝ:=
 if h:i<x.aG then x.coeff (x.f3 ⟨i,h⟩)else 0
lemma oX{x:ah}{i:rq}(h:i<x.aG):
  x.er i=x.coeff (x.f3 ⟨i,h⟩):=by
 rw[er,Qe]
lemma wd{x:ah}{i:rq}(h:x.aG≤ i):
  x.er i=0:=by
 rw[er,Qr h.not_gt]
@[simp]
lemma Bn(x:ah)(i):x.coeff (x.f3 i)=x.er i:=
 (oX i.2).symm
@[simp]
lemma D8(x:ah)(i):x.er (x.f3.symm i)=x.coeff i:=by
 rw[oX (x.f3.symm i).2]
 exact Lt (fun j:x.support↦x.coeff j) (x.f3.apply_symm_apply i)
@[simp]
lemma we{x:ah}{i:rq}:
  x.er i=0↔x.aG≤ i where
 mp h:=by
  contrapose! h
  rw[oX h]
  exact(x.f3 _).2
 mpr:=wd
def a3(x:ah)(i:rq.{u}):ah:=
 if h:i<x.aG then x.cb (x.f3 ⟨i,h⟩)else x
lemma tL(x:ah)(i:rq):
  (a3 x i).support=
    if hi:i<x.aG then x.support∩If (x.f3 ⟨i,hi⟩)else x.support:=by
 unfold a3
 aesop
lemma di{x:ah}{i:rq}(h:i<x.aG):
  x.a3 i=x.cb (x.f3 ⟨i,h⟩):=by
 rw[a3,Qe]
lemma zy{x:ah}{i:rq}(h:i<x.aG){j:au}
  (hj:j∈(x.a3 i).support):x.f3 ⟨i,h⟩<j:=by
 rw[di h]at hj;exact AA hj
lemma d7{x:ah}{i:rq}(h:x.aG≤ i):
  x.a3 i=x:=by
 rw[a3,Qr h.not_gt]
@[simp]
lemma g5(x:ah)(i):x.cb (x.f3 i)=x.a3 i:=
 (di i.2).symm
@[simp]
lemma yC (x:ah)(i):x.a3 (x.f3.symm i)=x.cb i:=by
 rw[di (x.f3.symm i).2]
 exact Lt (fun j:x.support↦x.cb j) (x.f3.apply_symm_apply i)
lemma ta{x:ah}{i:rq}(h:i<x.aG):
  support (a3 x i)⊂support x:=by
 rw[di h]
 refine⟨mE .., ?_⟩
 rw[not_subset]
 use x.f3 ⟨i,h⟩
 exact⟨(x.f3 ⟨i,h⟩).2,fun h'↦h' (eo AE)⟩
lemma tM(x:ah)(i:rq):
  support (a3 x i)⊆support x:=by
 obtain h | h:=lt_or_ge i x.aG
 ·exact(ta h).le
 ·rw[d7 h]
@[simp]
lemma eK(x:ah)(i:rq):
  (x.a3 i).aG=min i x.aG:=by
 obtain hi | hi:=lt_or_ge i x.aG
 ·rw[←lift_inj,←uU]
  trans type (Subrel (· >· :x.support→_) (· >x.f3 ⟨i,hi⟩))
  ·apply((RelIso.Ds (q:=fun y↦∃h:y∈x.support,⟨y,h⟩∈If (x.f3 ⟨i,hi⟩))
    (· >·) _).trans _).ordinalType_congr
   ·rw[di hi,dU]
    exact fun _↦⟨fun h↦⟨h.1,h.2⟩,fun⟨h,h'⟩↦⟨h,h'⟩⟩
   ·use (Equiv.subtypeSubtypeEquivSubtypeExists ..).symm
    aesop
  ·simpa using hi.le
 ·rw[d7 hi,min_eq_right hi]
lemma vl{x:ah}{i:au}(h:i∈x.support):
  (x.cb i).aG<x.aG:=by
 obtain⟨⟨i,hi⟩,rfl⟩:=gg h
 rwa[g5,eK,min_eq_left hi.le]
lemma zz{x:ah}{i:rq}(h:i<x.aG):
  x.a3 i≠x:=by
 apply_fun aG
 simpa
@[simp]
lemma CF{x:ah}{i:rq}:
  x.a3 i=x↔x.aG≤ i where
 mp h:=by
  contrapose! h
  exact zz h
 mpr:=d7
@[simp]
lemma vm(x:ah):x.a3 x.aG=x:=by
 simp
lemma pC{x:ah}{i:rq}{j k:au}
  (LH:j≤k)(h:j∈(x.a3 i).support):(x.a3 i).coeff k=x.coeff k:=by
 obtain hi | hi:=lt_or_ge i x.aG
 ·by_cases hk:k∈(x.a3 i).support
  ·rw[di hi,xN]
   rwa[g5]
  ·rw[dZ]at hk
   rw[hk,eq_comm]
   rwa[di hi,cT]at hk
   apply LH.trans_lt'
   rw[di hi,dU]at h
   exact h.2
 ·rw[d7 hi]
lemma vy{x:ah}{i:rq}{a b:au}
  (hab:a≤b)(ha:a∈(x.a3 i).support):(x.a3 i).cb b=x.cb b:=by
 apply ah.ext;ext k
 obtain h | h:=lt_or_ge b k
 ·rw[cT h,cT h,pC (hab.trans h.le) ha]
 ·rw[eo h,eo h]
lemma kS(x:ah):
  range x.a3=PE x.cb:=by
 ext y
 constructor<;>rintro⟨i,rfl⟩
 ·obtain h | h:=lt_or_ge i x.aG
  ·rw[di h]
   exact mem_range_self _
  ·rw[d7 h]
   exact v9 x
 ·by_cases! hx:∀j∈x.support,i<j
  ·rw[oW.2 hx]
   use x.aG
   simp
  ·have H:{j:x.support | j.1≤ i}.Nonempty:=by
    obtain⟨j,hj,zT⟩:=hx
    exact⟨⟨j,hj⟩,zT⟩
   obtain⟨j,hj,zT⟩:=wellFounded_gt.has_min _ H
   use x.f3.symm j
   rw[yC]
   refine kv hj fun k hk Ip↦ ?_
   by_contra LI
   exact zT ⟨k,LI⟩ Ip hk
lemma tb(x:ah)(i:rq):
  x.a3 i∈PE x.cb:=by
 simp[←kS]
lemma jU(x:ah)(i:au):
  x.cb i∈PE x.a3:=by
 simp[kS]
def lA(x:ah)(i:rq):au:=
 if hi:i<x.aG then x.er i*(RO ((x.f3 ⟨i,hi⟩).1))else 0
lemma jV{x:ah}{i:rq}(hi:i<x.aG):
  x.lA i=x.er i*(RO ((x.f3 ⟨i,hi⟩).1)):=
 Qe hi
@[simp]
lemma rt{x:ah}{i:rq}:x.lA i=0↔x.aG≤ i:=by
 simp[lA,←not_le]
alias ⟨_,n5⟩:=rt
@[simp]
lemma sM(x:ah)(i:rq):
  (x.lA i).bf=x.er i:=by
 rw[lA]
 aesop (add simp[eq_comm 0])
lemma wG{x:ah}{i:rq}(hi:i<x.aG):
  (x.lA i).wlog=x.f3 ⟨i,hi⟩:=by
 rw[jV hi]
 aesop
lemma D9{x:ah}{i:rq}(hi:i<x.aG):
  PK (x.lA i)= .mk ((RO (x.f3 ⟨i,hi⟩))):=by
 rw[jV hi]
 aesop
structure a5:Type (u+1) where
 protected aG:rq.{u}
 protected f3:IR aG→au.{u}
 protected coeff:IR aG→ℝ
 cP:StrictAnti f3
 iG (i):coeff i≠0
namespace a5
lemma ext{s t:a5}(hl:s.aG=t.aG)
  (he:∀i (hs:i<s.aG) (ht:i<t.aG),s.f3 ⟨i,hs⟩=t.f3 ⟨i,ht⟩)
  (hc:∀i (hs:i<s.aG) (ht:i<t.aG),s.coeff ⟨i,hs⟩=t.coeff ⟨i,ht⟩):
  s=t:=by
 cases s
 cases t
 cases hl
 simp_rw[mk.injEq,heq_eq_eq,true_and]
 constructor<;>ext x
 ·exact he _ x.2 _
 ·exact hc _ x.2 _
@[simp]
lemma wb{s:a5}{i j}:s.f3 i<s.f3 j↔j< i:=
 s.cP.lt_iff_gt
@[simp]
lemma wc{s:a5}{i j}:s.f3 i≤ s.f3 j↔j≤ i:=
 s.cP.le_iff_ge
@[simp]
lemma Lc{s:a5}{i j}:s.f3 i=s.f3 j↔i=j:=
 s.cP.injective.eq_iff
open Classical in
lemma tN(o:rq.{u})(f:IR o→au.{u}×ℝ):
  Function.support (fun i↦if h:∃o,(f o).1=i then(f<| Rh h).2 else 0)⊆
   PE (Prod.fst∘f):=by
 aesop
def nm(s:a5):ah:=
 have H:=tN s.aG fun i↦(s.f3 i,s.coeff i)
 .mk _ (QH H) (.subset (by
  rw[wellFoundedOn_range]
  convert! Rk (α:=IR s.aG)
  ext
  exact s.cP.lt_iff_gt
 ) H)
instance:Coe a5 ah where
 coe:=nm
def ee(x:ah):a5 where
 aG:=x.aG
 f3:=(↑)∘x.f3
 coeff i:=x.er i
 cP _:=by simp
 iG:=by simp
@[simp]
lemma rX(x:ah):
  (ee x).aG=x.aG:=
 (rfl)
@[simp]
lemma Bo(x:ah)(i):
  (ee x).f3 i=x.f3 ⟨i.1,rX _▸i.2⟩:=
 (rfl)
@[simp]
lemma AU(x:ah)(i):
  (ee x).coeff i=x.er i:=
 (rfl)
@[simp]
lemma pU{s:a5}(i:IR s.aG):coeff s (s.f3 i)=s.coeff i:=by
 rw[nm,Fx,Qe ⟨i,rfl⟩]
 generalize_proofs H
 rw[s.cP.injective<| Q6 H]
lemma fY{s:a5}{x:au}(h:x∉PE s.f3):coeff s x=0:=by
 exact Qr fun⟨o,ho⟩↦h ⟨o,ho⟩
lemma qw{x:ah}(i:IR x.aG):
  coeff (ee x) (x.f3 i)=x.er i:=
 pU ..
@[simp]
lemma CI(s:a5):support s=PE s.f3:=by
 ext i
 by_cases hi:i∈PE s.f3
 ·obtain⟨i,rfl⟩:=hi
  simp[s.iG]
 ·simp only[mem_support_iff,fY hi,hi,ne_eq,not_true]
def GI(s:a5):(· <· :IR s.aG→_)≃r (· >· :PE s.f3→_):=by
 refine .ofSurjective ⟨⟨fun i↦⟨s.f3 i,mem_range_self i⟩, ?_⟩,
  s.wb⟩ fun _↦ ?_
 ·
  unfold Rp
  aesop
 ·aesop
def Fz(s:a5):(· <· :IR s.aG→_)≃r (· >· :support s→_):=
 (GI s).trans (RelIso.Ds (· >·) (by simp))
@[simp]
lemma pV(s:a5):aG s=s.aG:=by
 rw[←lift_inj,←uU,←type_lt_Iio]
 exact(Fz s).ordinalType_congr.symm
@[simp]
lemma sN(s:a5)(i):f3 s i=s.f3 ⟨i,by simpa using i.2⟩:=by
 change _=(((RelIso.Ds (· <·) (by simp)).trans<| Fz s) i).1
 congr
 subsingleton
lemma gr{s:a5}{i}(h:i<s.aG):
  er s i=s.coeff ⟨i,h⟩:=by
 rw[oX (by simpa),sN,pU]
lemma xO{s:a5}{i}(h:s.aG≤ i):er s i=0:=
 wd (by simpa)
lemma BQ(s:a5)(i):
  er s i=if h:i<s.aG then s.coeff ⟨i,h⟩else 0:=by
 split_ifs with h
 ·exact gr h
 ·exact xO (PM h)
lemma wg{s:a5}{i}(h:i<s.aG):
  lA s i=s.coeff ⟨i,h⟩*(RO (s.f3 ⟨i,h⟩)):=by
 rw[jV (by simpa),gr,sN]
def uV:a5≃ah where
 toFun:=nm
 invFun:=ee
 left_inv s:=by
  apply a5.ext<;>try intro x _ h
  ·simp
  ·simp
  ·simp[gr h]
 right_inv x:=by
  apply ah.ext;ext i
  by_cases h:i∈x.support
  ·obtain⟨⟨i,_⟩,hi,rfl⟩:=gg h
   rw[qw]
   simp
  ·have hx:x.coeff i=0:=by rwa[←dZ]
   rw[fY,hx]
   simpa[ee]
@[simp]
lemma Bp(x:ah):ee x=x:=
 uV.apply_symm_apply x
end a5
end ah
end
section
open Order Set
namespace ah
open Ordinal
namespace a5
def fK(s:a5)(r:ℝ)(e:au)(hr:r≠0)(he:∀i,e<s.f3 i):
  a5 where
 aG:=s.aG+1
 f3 i:=if h:i=s.aG then e else s.f3 ⟨i,CO.2 (Qn (Qi.1 (CO.1 i.2)) h)⟩
 coeff i:=if h:i=s.aG then r else s.coeff ⟨i,CO.2 (Qn (Qi.1 (CO.1 i.2)) h)⟩
 cP:=fun i j hij↦by
  have hij:(i:rq)<j:=hij
  have hi:=(hij.trans_le (Qi.1 j.2)).ne
  dsimp only
  rw[Qr hi]
  split_ifs with h
  exacts [he _,s.cP hij]
 iG:=fun i↦by split_ifs;exacts [hr,s.iG _]
@[simp]
lemma kh(s:a5)(r e hr he):
  (s.fK r e hr he).aG=s.aG+1:=rfl
lemma kx(s:a5)(r e hr he)
  (i:IR (s.fK r e hr he).aG):
  (s.fK r e hr he).f3 i=
    if h:(i:rq)=s.aG then e else s.f3 ⟨i,CO.2 (Qn (Qi.1 (CO.1 i.2)) h)⟩:=rfl
lemma k6(s:a5)(r e hr he)
  (i:IR (s.fK r e hr he).aG):
  (s.fK r e hr he).coeff i=
    if h:(i:rq)=s.aG then r else s.coeff ⟨i,CO.2 (Qn (Qi.1 (CO.1 i.2)) h)⟩:=rfl
lemma ow(s:a5)(i r e hr he):
  s.f3 i=(s.fK r e hr he).f3 ⟨i.1,CO.2 (lt_trans (CO.1 i.2) (Qb _))⟩:=by
 rw[kx,Qr (ne_of_lt i.2)]
@[simp]
lemma lO(s:a5)(r e hr he):
  (s.fK r e hr he).f3 ⟨s.aG,CO.2 (Qb s.aG)⟩=e:=by
 rw[kx,Qe rfl]
@[simp]
lemma mZ{s:a5}{r:ℝ}{e:au}(hr:r≠0)(he:∀i,e<s.f3 i):
  fK s r e hr he=s+ah.single e r:=by
 apply ah.ext;ext j
 by_cases hj:j∈PE s.f3
 ·obtain⟨j,rfl⟩:=hj
  rw[fj]
  conv_lhs=>rw[ow s j r e hr he]
  rw[pU,k6,Qr (ne_of_lt j.2),pU,
   dh (ne_of_lt (he j)),PH]
 ·rw[fj,fY hj,PZ]
  obtain rfl | he:=PN e j
  ·conv_lhs=>right;rw[←lO s r e hr he]
   rw[pU]
   simp[fK]
  ·rw[dh he,fY]
   rintro⟨k,hk⟩
   rw[kx]at hk
   split at hk
   ·exact he hk
   ·apply hj
    refine⟨⟨k, ?_⟩,hk⟩
    have Ip:↑k≤ s.aG:=by
     rw[←Qi,←kh]
     exact k.2
    exact Qn Ip ‹↑k≠s.aG›
def cb(s:a5)(i:rq):a5 where
 aG:=min i s.aG
 f3 i:=s.f3 ⟨i,CO.2 ((lt_min_iff.1 (CO.1 i.2)).2)⟩
 coeff i:=s.coeff ⟨i,CO.2 ((lt_min_iff.1 (CO.1 i.2)).2)⟩
 cP:=fun _ _ h↦s.cP h
 iG:=fun _↦s.iG _
@[simp]
lemma gB(s:a5)(i:rq):(s.cb i).aG=min i s.aG:=rfl
@[simp]
lemma g5(s:a5)(i:rq)(j:IR (s.cb i).aG):
  (s.cb i).f3 j=s.f3 ⟨j,CO.2 ((lt_min_iff.1 (CO.1 j.2)).2)⟩:=rfl
@[simp]
lemma ox(s:a5)(i:rq)(j:IR (s.cb i).aG):
  (s.cb i).coeff j=s.coeff ⟨j,CO.2 ((lt_min_iff.1 (CO.1 j.2)).2)⟩:=rfl
@[simp]
lemma CJ{s:a5}{i:rq}(h:s.aG≤ i):s.cb i=s:=by
 apply a5.ext
 ·simpa
 ·intros;rfl
 ·intros;rfl
@[simp]
lemma Hv(s:a5)(i j:rq):(s.cb i).cb j=s.cb (min i j):=by
 apply a5.ext
 ·simp only[gB]
  ac_rfl
 ·intros;rfl
 ·intros;rfl
lemma pW (s : a5) (i : rq) : s.cb i = a3 s i := by
 obtain hi | hi:=lt_or_ge i s.aG
 ·rw [di (by simpa), sN]
  apply ah.ext;ext j
  by_cases hj:j∈PE s.f3
  ·obtain ⟨⟨j, hj⟩, _, rfl⟩ := hj
   obtain zT | zT:=lt_or_ge j i
   ·rw[cT]
    ·have LJ:j<(s.cb i).aG:=by
          simpa only[gB,CO,lt_inf_iff]using And.intro zT hj
     change
          coeff (s.cb i:ah)
              ((s.cb i).f3 ⟨j,LJ⟩)=
           coeff (s:ah) (s.f3 ⟨j,hj⟩)
     rw[pU,pU]
     rw[ox]
    ·simpa
   ·rw[eo,fY]
    ·rintro⟨k,hk⟩
     rw[g5]at hk
     exact((lt_min_iff.1 (CO.1 k.2)).1.trans_le zT).ne (Lt Subtype.val (s.cP.injective hk))
    ·simpa
  ·rw[wX,fY]
   ·rintro⟨k,hk⟩
    exact hj ⟨_,hk⟩
   ·rwa[←CI,mem_support_iff,not_ne_iff]at hj
 ·rw[CJ hi,d7 (by simpa)]
lemma xP{s:a5}{r e hr he}{i}(hi:i≤ s.aG):
  cb (s.fK r e hr he) i=cb s i:=by
 apply a5.ext
 ·have uK:i≤ s.aG+1:=hi.trans (by simp)
  rw[gB,gB,kh,min_eq_left hi,min_eq_left uK]
 ·intro k hs ht
  have hk:k<s.aG:=by
   apply Rj ht
   rw[gB]
   exact Rf ..
  rw[g5,g5,kx,Qr (ne_of_lt hk)]
 ·intro k hs ht
  have hk:k<s.aG:=by
   apply Rj ht
   rw[gB]
   exact Rf ..
  rw[ox,ox,k6,Qr (ne_of_lt hk)]
lemma A5{s:a5}{i}(hi:i<s.aG):
  s.cb (i+1)=
   (s.cb i).fK (s.coeff ⟨i,hi⟩) (s.f3 ⟨i,hi⟩) (s.iG _)
     (by intro j;rw[g5];exact s.cP (lt_min_iff.1 (CO.1 j.2)).1):=by
 have uK:i+1≤ s.aG:=Qg.mpr hi
 have yD:(s.cb i).aG=i:=by
  rw[gB,min_eq_left hi.le]
 apply a5.ext
 ·rw[gB,kh,yD,min_eq_left uK]
 ·intro k hs ht
  have hk:k< i+1:=by
   apply Rj hs
   rw[gB]
   exact min_le_left ..
  rw[kx]
  by_cases Iq:k=i
  ·rw[Qe (Iq.trans yD.symm),g5]
   subst k
   rfl
  ·rw[Qr (by
    intro h
    exact Iq (h.trans yD)),g5,g5]
 ·intro k hs ht
  have hk:k< i+1:=by
   apply Rj hs
   rw[gB]
   exact min_le_left ..
  rw[k6]
  by_cases Iq:k=i
  ·rw[Qe (Iq.trans yD.symm),ox]
   subst k
   rfl
  ·rw[Qr (by
    intro h
    exact Iq (h.trans yD)),ox,ox]
end a5
def ix{motive:ah→Sort*}(x:ah)
  (mk:∀s:a5,motive s):motive x:=
 cast (Lt _ (by simp)) (mk (.ee x))
lemma fL{x:ah}{i:au}{r:ℝ}
  (h:∀j∈x.support,i<j)(hr:r≠0):(x+single i r).aG=x.aG+1:=by
 induction x using ix with | mk s
 rw[←a5.mZ hr fun _↦h _ (by simp)]
 rw[a5.pV]
 simp
lemma qx{x:ah}{i:au}{r:ℝ}
  (h:∀j∈x.support,i<j):(x+single i r).aG≤x.aG+1:=by
 obtain rfl | hr:=PN r 0
 ·simp
 ·rw[fL h hr]
lemma qy{x:ah}{o:rq}(h:x.aG=o+1):
  (x.f3 ⟨o,by simp_all⟩).1∈lowerBounds x.support:=by
 refine fun j hj↦ ?_
 change _≤↑(⟨j,hj⟩:x.support)
 rw[←s9,x.f3.symm_apply_apply,←Subtype.coe_le_coe,←Qi]
 exact h▸CE _
def mF{motive:ah→Sort*}(o:rq)
  (succ:∀y i r,(∀j∈y.support,i<j)→ r≠0→motive y→motive (y+single i r))
  (limit:∀y,QW y.aG→(∀z,aG z<aG y→motive z)→motive y):
  ∀x,x.aG=o→motive x:=
 SuccOrder.prelimitRecOn o
  (by
    refine fun a _ IH x hx↦cast (Lt _<| tK (qy hx))
     (succ (x.cb<| x.f3 ⟨a, ?_⟩) _ _ ?_ ?_ (IH _ ?_))
    all_goals first | exact fun _↦AA | aesop
  )
  (fun a ha IH x hx↦limit _ (hx▸ha) fun y hy↦IH _ (hx▸hy) _ rfl)
lemma wY{motive:ah→Sort*}
  {o a:rq}(ha:a=o+1){succ limit}:
  mF (motive := motive) a succ limit = fun x _ ↦
   cast (Lt _<| tK (qy<| by simp_all))
      (succ (x.cb<| x.f3 ⟨o,_⟩) _ _ (fun _↦AA) (by simp_all)
        (mF o succ limit _ (by simp_all))):=by
 subst ha;exact SuccOrder.prelimitRecOn_succ ..
lemma wh{motive:ah→Sort*}
  {o:rq}(ho:QW o){succ limit}:
  mF (motive:=motive) o succ limit=fun y hy↦
   limit y (by simp_all) fun z _↦mF _ succ limit z rfl:=
 SuccOrder.prelimitRecOn_of_isSuccPrelimit _ _ ho
def f4{motive:ah→Sort*}(x:ah)
  (succ:∀y i r,(∀j∈y.support,i<j)→ r≠0→motive y→motive (y+single i r))
  (limit:∀y,QW y.aG→(∀z,aG z<aG y→motive z)→motive y):
  motive x:=
 mF _ succ limit _ rfl
lemma zf{motive:ah→Sort*}{succ limit}
  {x:ah}{i:au}{r:ℝ}(hi:∀j∈x.support,i<j)(hr:r≠0):
  f4 (motive:=motive) (x+single i r) succ limit=
   succ _ _ _ hi hr (f4 x succ limit):=by
 rw[f4,wY (o:=x.aG),cast_eq_iff_heq,f4]
 ·have H:∀{hx},↑((x+single i r).f3 ⟨x.aG,hx⟩)=i:=by
   induction x using ix with | mk s
   rw[←a5.mZ hr fun _↦hi _ (by simp)]
   simp only[a5.pV,a5.sN]
   exact fun{hx}↦a5.lO s _ _ _ _
  congr! 4
  ·rw[H,ov,fq AE,PH,fE hi]
  ·exact H
  ·rw[H]
   simpa using mt (hi i) (Ql i)
 ·exact fL hi hr
lemma yE{motive:ah→Sort*}
  {x:ah}(hx:QW x.aG){succ limit}:
  f4 (motive:=motive) x succ limit=
   limit x hx fun y _↦f4 y succ limit:=by
 rw[f4,wh hx]
 rfl
lemma rY{x:ah}(i:IR x.aG){r:ℝ}(hr:r≠0):
  (x.a3 i+single (x.f3 i) r).aG=i+1:=by
 rw[fL _ hr,eK]
 ·grind
 ·rw[di i.2,dU]
  aesop
@[simp]
lemma oY(x:ah)(i j:rq):
  (x.a3 i).a3 j=x.a3 (min i j):=by
 induction x using ix with | mk s
 simp[←a5.pW]
lemma yF(x:ah)(i:rq):
  (x.a3 i).er=fun j↦if j< i then x.er j else 0:=by
 ext j
 induction x using ix with | mk s
 rw[←a5.pW]
 aesop (add simp[a5.cb,a5.BQ])
lemma tO{x:ah}{i j:rq}(h:j< i):
  (x.a3 i).er j=x.er j:=by
 rw[yF]
 exact if_pos h
lemma tP{x:ah}{i:rq}(hi:i<x.aG):
  x.a3 (i+1)=x.a3 i+single (x.f3 ⟨i,hi⟩) (x.er i):=by
 induction x using ix with | mk s
 rw[←a5.pW,←a5.pW,a5.sN,
  ←a5.mZ,a5.A5]
 ·congr
  rw[a5.gr (by simpa using hi)]
 ·simpa using hi
 ·simp_rw[a5.g5]
  exact fun j↦s.cP (lt_min_iff.1 (CO.1 j.2)).1
lemma tQ{x:ah}{i:rq}(hi:x.aG=i+1):
  x=x.a3 i+single (x.f3 ⟨i,by simp[hi]⟩) (x.er i):=by
 rw[←tP (hi.symm▸Qb i),d7 hi.le]
@[simp]
lemma BR{x:ah}{i:rq}(j:IR (x.a3 i).aG):
  (x.a3 i).f3 j=
    ⟨x.f3 ⟨j,CO.2
      ((lt_min_iff.1 ((CO.1 j.2).trans_eq (eK x i))).2)⟩,by
      have h:=lt_min_iff.1 ((CO.1 j.2).trans_eq (eK x i))
      rw[tL]
      split_ifs with hi
      ·exact⟨(x.f3 _).2,x.f3.map_rel_iff.2 (Subtype.mk_lt_mk.2 h.1)⟩
      ·exact(x.f3 _).2⟩:=by
 induction x using ix with | mk s
 apply Subtype.val_injective
 rw[ze (a5.pW s i).symm]
 simp only[a5.sN]
 exact a5.g5 ..
lemma ki{x:ah}{i j:rq}(h:j< i):
  (x.a3 i).lA j=x.lA j:=by
 obtain h' | h':=le_or_gt x.aG j
 ·rw[d7 (h'.trans h.le)]
 ·rw[jV,jV h',tO h]
  ·simp
  ·simpa[h]
lemma ra{x:ah}{i j:rq}(h:i≤j):
  (x.a3 i).lA j=0:=by
 rw[n5]
 simp[h]
lemma wj:lA.Injective:=by
 intro x y h
 induction x using ix with | mk s
 induction y using ix with | mk t
 congr
 apply a5.ext
 ·refine eq_of_forall_ge_iff fun _↦ ?_
  simp_rw[←a5.pV,←rt,h]
 ·intro i hs ht
  have:=congrFun h i
  convert Lt au.wlog this<;>
  ·rw[wG,a5.sN]
   simpa
 ·intro i hs ht
  have:=congrFun h i
  convert Lt au.bf this<;>
  ·rw[sM,a5.gr]
end ah
end
namespace au
lemma vz(x:aj)[hx:aj.ak x]:
  af (.mk x)=
   ⨅y:{y:Subtype aj.ak//aj.da y x},af (.mk y.1.1):=by
 let f (y:{y:Subtype aj.ak//aj.da y x}):=af (.mk y.1)
 let:Inhabited {y:Subtype aj.ak//aj.da y x}:=
  ⟨⟨x,hx⟩,aj.da.refl _⟩
 apply(ciInf_le' f default).antisymm'
 obtain⟨⟨⟨y,_⟩,hy⟩,qb⟩:=ciInf_mem f
 obtain⟨z,_,hz,uE⟩:=bl (.mk y)
 rw[←uE.trans qb]
 apply(bX z).trans'
 congr! 1
 rw[eq_comm,bR]at hz⊢
 refine(hy.congr hz).iu fun w hw Gz↦uE▸ ?_
 exact qb.trans_le<| (ciInf_le' f ⟨⟨w,hw⟩,Gz⟩).trans (bX _)
end au
namespace aj
lemma da.oy{x y:aj}[hx:ak x][ak y](h:da x y):
  au.af (.mk y)≤au.af (.mk x):=by
 let f (x:{x:Subtype ak//da x y}):=au.af (.mk x.1)
 rw[au.vz y]
 exact ciInf_le' f ⟨⟨x,hx⟩,h⟩
lemma da.CK{x y:aj}[ak x][ak y]
  (h:da x y)(he:¬(AB (· ≤·) x y)):au.af (.mk y)<au.af (.mk x):=by
 apply h.oy.lt_of_not_ge
 contrapose he
 obtain⟨z,_,hz,uE⟩:=au.bl (.mk x)
 rw[←uE]at he
 rw[eq_comm,au.bR]at hz
 exact hz.trans<| (h.congr hz).iu fun w _ hw↦
  he.trans (hw.oy.trans<| au.bX _)
end aj
section
open aj Order Set
namespace ah
def dM(x:ah)(R:ℝ→ℝ→Prop):Se ah:=
 PE fun i:(j:x.support)×{r//R r (x.coeff j)}↦x.cb i.1+single i.1 i.2
def iy(x:ah):Se ah:=
 dM x (· <·)
def iz(x:ah):Se ah:=
 dM x (· >·)
lemma uW{x y:ah}{R:ℝ→ℝ→Prop}:
  x∈dM y R↔∃i∈y.support,∃r:ℝ,R r (y.coeff i)∧y.cb i+single i r=x:=by
 simp[dM]
lemma qz{x y:ah}:
  (x∈ah.iy y)↔∃i∈y.support,∃r:ℝ,r<y.coeff i∧y.cb i+single i r=x:=
 uW
lemma qA{x y:ah}:
  (x∈ah.iz y)↔∃i∈y.support,∃r:ℝ,y.coeff i<r∧y.cb i+single i r=x:=
 uW
lemma nn{y:ah}
  {P:ah→Prop}{R:ℝ→ℝ→Prop}:
  (∀x∈dM y R,P x)↔
    ∀i∈y.support,∀r:ℝ,R r (y.coeff i)→P (y.cb i+single i r):=by
 aesop (add simp[dM])
lemma xQ{y:ah}{P:ah→Prop}:
  (∀x∈iy y,P x)↔
    ∀i∈y.support,∀r:ℝ,r<y.coeff i→P (y.cb i+single i r):=
 nn
lemma xS{y:ah}{P:ah→Prop}:
  (∀x∈iz y,P x)↔
    ∀i∈y.support,∀r:ℝ,y.coeff i<r→P (y.cb i+single i r):=
 nn
lemma np{y:ah}
  {P:ah→Prop}{R:ℝ→ℝ→Prop}:
  (∃x∈dM y R,P x)↔
    ∃i∈y.support,∃r:ℝ,R r (y.coeff i)∧P (y.cb i+single i r):=by
 aesop (add simp[dM])
lemma xT{y:ah}{P:ah→Prop}:
  (∃x∈iy y,P x)↔
    ∃i∈y.support,∃r:ℝ,r<y.coeff i∧P (y.cb i+single i r):=
 np
lemma xU{y:ah}{P:ah→Prop}:
  (∃x∈iz y,P x)↔
    ∃i∈y.support,∃r:ℝ,y.coeff i<r∧P (y.cb i+single i r):=
 np
lemma xj(R:ℝ→ℝ→Prop):dM 0 R=∅:=by
 unfold dM;simp
@[simp] lemma GJ:iy 0=∅:=xj _
@[simp] lemma GK:iz 0=∅:=xj _
instance wk(x:ah.{u})(R:ℝ→ℝ→Prop):
  Sm.{u} (dM x R):=
 by unfold dM;infer_instance
instance Go(x:ah.{u}):Sm.{u} (iy x):=wk ..
instance Gp(x:ah.{u}):Sm.{u} (iz x):=wk ..
lemma vA{x y:ah}{R:ℝ→ℝ→Prop}
  (h:x∈dM y R):x.aG≤y.aG:=by
 obtain⟨⟨i,hi⟩,rfl⟩:=h
 apply(qx ..).trans
 ·rw[Qg]
  exact vl i.2
 ·simp
lemma pD{x y:ah}(hy:QW y.aG)
  {R:ℝ→ℝ→Prop}(h:x∈dM y R):x.aG<y.aG:=by
 obtain⟨⟨i,hi⟩,rfl⟩:=h
 apply(qx ..).trans_lt
 ·exact hy.add_one_lt<| vl i.2
 ·simp
lemma qB{x y:ah}(hy:QW y.aG)(h:(x∈ah.iy y)):
  x.aG<y.aG:=
 pD hy h
lemma qC{x y:ah}(hy:QW y.aG)(h:(x∈ah.iz y)):
  x.aG<y.aG:=
 pD hy h
lemma qd{x y:ah}(h:(x∈ah.iy y)):x<y:=by
 obtain⟨⟨⟨i,hi⟩,s,hs⟩,rfl⟩:=h
 rw[zd]
 use i
 aesop (add simp QZ)
lemma qe{x y:ah}(h:(x∈ah.iz y)):y<x:=by
 obtain⟨⟨⟨i,hi⟩,s,hs⟩,rfl⟩:=h
 rw[zd]
 use i
 aesop (add simp QZ)
lemma su{x:ah}{R:ℝ→ℝ→Prop}{i:rq}
  (h:i<x.aG)(hR:∀r,∃s≠0,R s r):dM (a3 x i) R⊂dM x R:=by
 constructor
 ·intro y hy
  rw[uW]at hy⊢
  obtain⟨a,ha,r,hr,rfl⟩:=hy
  refine⟨a,tM _ _ ha,r, ?_, ?_⟩
  ·rwa[pC AE ha]at hr
  ·rw[vy AE ha]
 ·rw[not_subset,np]
  obtain⟨s,hs,y9⟩:=hR (x.coeff ↑(x.f3 ⟨i,h⟩))
  refine⟨x.f3 ⟨i,h⟩,Subtype.coe_prop _,s,y9,fun H↦(vA H).not_gt ?_⟩
  rw[g5,rY _ hs,eK,Qi]
  exact min_le_left ..
lemma nH{x:ah}{R:ℝ→ℝ→Prop}{i:rq}
  (hR:∀r,∃s≠0,R s r):dM (a3 x i) R⊆dM x R:=by
 obtain hi | hi:=lt_or_ge i x.aG
 ·exact(su hi hR).le
 ·rw[d7 hi]
lemma CL(r:ℝ):∃s≠0,s<r:=⟨min (r-1) (-1),by grind⟩
lemma CM(r:ℝ):∃s≠0,r<s:=⟨max (r+1) 1,by grind⟩
lemma tR{x:ah}{i:rq}:
  iy (a3 x i)⊆iy x:=
 nH CL
lemma tS{x:ah}{i:rq}:
  iz (a3 x i)⊆iz x:=
 nH CM
def aQ(x:ah.{u}):aj.{u}:=
 f4 x (fun _ i r _ _ IH↦IH+r*(RO i.out)) fun y hy IH↦
  (RP (RR (PE fun i:iy y↦IH i<| qB hy i.2) (PE fun i:iz y↦IH i<| qC hy i.2)) ⟨⟩)
instance GM:Coe ah aj where
 coe:=aQ
lemma k7{x:ah}
  {i:au}{r:ℝ}(hi:∀j∈x.support,i<j)(hr:r≠0):
  aQ (x+single i r)=aQ x+r*(RO i.out):=
 zf hi hr
lemma cX{x:ah}
  {i:au}{r:ℝ}(hi:∀j∈x.support,i<j):
  (AB (· ≤·) (aQ (x+single i r)) (aQ x+r*(RO i.out))):=by
 obtain rfl | hr:=PN r 0
 ·rw[CD,PH]
  have hz:(AB (· ≤·) (((0:ℝ):aj)*(RO i.out)) 0):=by
   rw[ak.vQ]
   exact PP Real.iW
  simpa using(aj.vb hz).symm
 ·rw[k7 hi hr]
lemma nI{x:ah.{u}}(hx:QW x.aG):
  aQ x=(RP (RR (aQ '' iy x) (aQ '' iz x)) ⟨⟩):=by
 simp_rw[image_eq_range]
 exact yE hx
@[simp]
lemma uC:aQ 0=0:=by
 rw[nI (by simp)];apply aj.ext;intro p;cases p<;>simp
lemma tT{x:ah}(hx:QW x.aG):
  (RS .left (aQ x))=aQ '' iy x:=by
 rw[nI hx,cC]
lemma tc{x:ah}(hx:QW x.aG):
  (RS .right (aQ x))=aQ '' iz x:=by
 rw[nI hx,cC]
lemma eZ{x y:ah}(h:(x∈ah.iy y))
  [qb:ak y](IH:∀z,aG z<y.aG→ak z):
  aQ x<aQ y:=by
 induction y using f4 generalizing qb x with
 | succ y i r hi hr Ir=>
  obtain⟨⟨⟨j,hj⟩,s,hs⟩,rfl⟩:=h
  rw[fj]at hs
  replace hj:=union_subset_union_right y.support support_single_subset (eC hj)
  have hij:i≤j:=by rw[le_iff_lt_or_eq];aesop
  dsimp
  rw[ov,fq hij,PH,k7 hi hr]
  grw [cX (by simp)]
  obtain hj | rfl:=hj
  ·replace hij:=hi _ hj
   rw[dh hij.ne,PH]at hs
   obtain⟨t,ht,vg⟩:=Q4 hs
   have Ep:(AB (· ≤·) (s*(RO j.out)) (t*(RO j.out)+↑(s-t)*(RO j.out))):=by
    rw[←au.bR]
    simp[←P7]
   grw [Ep,←PG]
   apply QM _ (ak.l1 ..)
   ·grw [←cX (by simp)]
    simp_rw[fL hi hr,Qi]at IH
    have:=IH _ AE
    apply Ir
    ·rw[qz]
     exact⟨j,hj,t,vg,rfl⟩
    ·exact fun z hz↦IH z hz.le
   ·rwa[sub_neg]
   ·rw[←RU]
    simpa
  ·rw[fE hi]
   have:y.coeff j=0:=by
    by_contra h
    exact(hi _ h).false
   simpa[this]using hs
 | limit y hy Ir=>
  apply ak.c1
  rw[tT hy]
  exact Rc _ h
lemma e3{x y:ah}(h:(x∈ah.iz y))
  [qb:ak y](IH:∀z,aG z<y.aG→ak z):
  aQ y<aQ x:=by
 induction y using f4 generalizing qb x with
 | succ y i r hi hr Ir=>
  obtain⟨⟨⟨j,hj⟩,s,hs⟩,rfl⟩:=h
  rw[fj]at hs
  replace hj:=union_subset_union_right y.support support_single_subset (eC hj)
  have hij:i≤j:=by rw[le_iff_lt_or_eq];aesop
  dsimp
  rw[ov,fq hij,PH,k7 hi hr]
  grw [cX (by simp)]
  obtain hj | rfl:=hj
  ·replace hij:=hi _ hj
   rw[dh hij.ne,PH]at hs
   obtain⟨t,vg,ht⟩:=Q4 hs
   have Ep:(AB (· ≤·) (s*(RO j.out)) (t*(RO j.out)+↑(s-t)*(RO j.out))):=by
    rw[←au.bR]
    simp[←P7]
   grw [Ep,←PG]
   apply QM _ (ak.a0 ..)
   ·grw [←cX (by simp)]
    simp_rw[fL hi hr,Qi]at IH
    have:=IH _ AE
    apply Ir
    ·rw[qA]
     exact⟨j,hj,t,vg,rfl⟩
    ·exact fun z hz↦IH z hz.le
   ·rwa[PC]
   ·rw[←RU]
    simpa
  ·rw[fE hi]
   have:y.coeff j=0:=by
    by_contra h
    exact(hi _ h).false
   simpa[this]using hs
 | limit y hy Ir=>
  apply ak.cF
  rw[tc hy]
  exact Rc _ h
lemma tU(x:ah)
  (IH:∀{y z},aG y<x.aG→aG z<x.aG→
    ak y∧ak z∧(y<z→aQ y<aQ z)):ak x:=by
 have Ir {y:ah} (hy:y.aG<_):=(IH hy hy).1
 cases x using f4 with
 | succ x i r hi hr=>
  rw[k7 hi hr]
  have hx:x.aG<(x+single i r).aG:=by
   rw[fL hi hr,Qi]
  have:=Ir hx
  infer_instance
 | limit _ hx=>
  rw[nI hx,gI]
  aesop (add apply forward safe [qB,qC,
   qd,qe,lt_trans])
lemma oz{o:rq}{x y:ah}
  (_:x.aG<o)(_:y.aG<o):ak x∧ak y∧
    (x<y→aQ x<aQ y):=by
 have Cs:=tU x oz
 have qb:=tU y oz
 have Ld (z) (hz:aG z<x.aG):ak z:=(oz hz hz).1
 have Lf (z) (hz:aG z<y.aG):ak z:=(oz hz hz).1
 refine⟨Cs,qb,fun h↦ ?_⟩
 obtain⟨i,hi,uK⟩:=zd.1 h
 dsimp at*
 obtain hx | hx:=PN (x.coeff i) 0<;>obtain hy | hy:=PN (y.coeff i) 0
 ·simp_all
 ·by_cases! H:∀j:x.support,i<j
  ·apply eZ _ Lf
   rw[qz]
   use i,hy,x.coeff i,uK
   apply ah.ext;ext j
   have(hj:j< i):x.coeff j=0:=by
    by_contra zT
    exact(H ⟨_,zT⟩).not_gt hj
   have:=Qd i j
   aesop (add simp[coeff_trunc,QZ])
  ·obtain⟨⟨j,hj⟩,(zT:j≤ i),hij⟩:=wellFounded_gt.has_min {j:x.support | j≤ i} H
   obtain rfl | zT:=zT.eq_or_lt
   ·cases hj hx
   ·obtain⟨r,hr⟩:=exists_gt (x.coeff j)
    trans ↑(x.cb j+single j r)
    ·apply e3 _ Ld
     rw[qA]
     use j,hj,r
    ·rw[hx]at uK
     obtain⟨s,hs,y9⟩:=Q4 uK
     trans ↑(y.cb i+single i s)
     ·grw [cX (by simp),k7 (by simp) hs.ne']
      apply QE (le_of_eq _)
      ·apply ak.a0 _ hs
       simpa[←RU]
      ·congr 1
       trans x.cb i
       ·refine kv zT.le fun k hj hi↦ ?_
        by_contra h
        exact hij ⟨_,h⟩ hi hj
       ·exact wa hi
     ·apply eZ _ Lf
      rw[qz]
      use i,hy,s
 ·by_cases! H:∀j:y.support,i<j
  ·apply e3 _ Ld
   rw[qA]
   use i,hx,y.coeff i,uK
   apply ah.ext;ext j
   have(hj:j< i):y.coeff j=0:=by
    by_contra zT
    exact(H ⟨_,zT⟩).not_gt hj
   have:=Qd i j
   aesop (add safe tactic (by order),simp[coeff_trunc,QZ])
  ·obtain⟨⟨j,hj⟩,(zT:j≤ i),hij⟩:=wellFounded_gt.has_min {j:y.support | j≤ i} H
   obtain rfl | zT:=zT.eq_or_lt
   ·cases hj hy
   ·obtain⟨r,hr⟩:=exists_lt (y.coeff j)
    trans ↑(y.cb j+single j r)
    ·rw[hy]at uK
     obtain⟨s,y9,hs⟩:=Q4 uK
     trans ↑(x.cb i+single i s)
     ·apply e3 _ Ld
      rw[qA]
      use i,hx,s
     ·grw [k7 (by simp) hs.ne,cX (by simp)]
      apply QE (le_of_eq _)
      ·apply ak.l1 _ hs
       simpa[←RU]
      ·congr 1
       trans y.cb i
       ·exact wa hi
       ·symm
        refine kv zT.le fun k hj hi↦ ?_
        by_contra h
        exact hij ⟨_,h⟩ hi hj
    ·apply eZ _ Lf
     rw[qz]
     use j,hj,r
 ·obtain⟨r,hr,uM⟩:=Q4 uK
  trans ↑(x.cb i+single i r)
  ·apply e3 _ Ld
   rw[qA]
   use i,hx,r
  ·apply eZ _ Lf
   rw[qz]
   exact⟨i,hy,r,uM,by rw[wa hi]⟩
termination_by o
instance zU(x:ah):ak (aQ x):=
 (oz (Qb _) (Qb _)).1
lemma n6:St aQ:=by
 refine fun x y h↦(oz (o:=max (x.aG+1) (y.aG+1)) ?_ ?_).2.2 h<;>simp
@[simp]
lemma oZ{x y:ah}:aQ x<aQ y↔x<y:=
 n6.lt_iff_lt
@[simp]
lemma iA{x y:ah}:aQ x≤aQ y↔x≤y:=
 n6.le_iff_le
@[simp]
lemma sv{x y:ah}:(AB (· ≤·) (aQ x) (aQ y))↔x=y:=by
 simp[AB,le_antisymm_iff]
lemma bE(x:ah):
  (AB (· ≤·) (aQ x) (RP (RR (aQ '' iy x) (aQ '' iz x)) ⟨⟩)):=by
 induction x using f4 with
 | succ x i r hi hr IH=>
  have uK:i∉x.support:=fun uK↦(hi i uK).false
  apply da.pO (
   (RP (RR (aQ '' iy x) (aQ '' iz x)) ⟨⟩)+
   (RP (RR ((fun s:ℝ↦s*(RO i.out))'' IR r) ((fun s:ℝ↦s*(RO i.out))'' If r)) ⟨⟩))
  ·rw[k7 hi hr]
   exact aj.rE IH (ak.ku r i.out)
  ·constructor
   all_goals
    rw[cC,Qz]
    intro y hy
   ·simpa using qd hy
   ·simpa using qe hy
  ·simp_rw [dQ, cC, RR,
    Qz,Rz,xQ,xT,ov]
   constructor
   ·intro j hj s hs
    obtain⟨t,ht⟩:=exists_lt ((x+single i r).coeff i)
    refine⟨i, ?_,t,ht, ?_⟩
    ·simp_all
    ·grw [←ak.ku,fq AE,
           ←cX fun k hk↦(eC hk).elim
            (fun h↦hi _ (mE _ _ h)) (fun h↦(support_single_subset h)▸hi _ hj),
           iA]
     refine(zd.2 ⟨j,fun k hk↦ ?_, ?_⟩).le
     ·change
           (x.cb j+single j s+single i r).coeff k=
             (x.cb i+0+single i t).coeff k
      simp only[fj]
      rw[cT hk,cT ((hi _ hj).trans hk)]
      rw[dh hk.ne,
           dh ((hi _ hj).trans hk).ne]
      simpa using dh (r:=t) ((hi _ hj).trans hk).ne
     ·have h:=hi _ hj
      simpa[coeff_trunc,QZ,h,h.ne,h.ne']using hs
   ·intro s hs
    obtain⟨t,ht,vg⟩:=Q4 (α:=ℝ) hs
    refine⟨i, ?_,t, ?_, ?_⟩
    ·simp_all
    ·simp_all
    ·grw [fq AE,←IH,cX (by simp),fE hi]
     simpa using ht.le
  ·simp_rw [dQ, cC, RR,
    Qz,Rz,xS,xU,ov]
   constructor
   ·intro j hj s hs
    obtain⟨t,ht⟩:=exists_gt ((x+single i r).coeff i)
    refine⟨i, ?_,t,ht, ?_⟩
    ·simp_all
    ·grw [←ak.ku,fq AE,
           ←cX fun k hk↦(eC hk).elim
            (fun h↦hi _ (mE _ _ h)) (fun h↦(support_single_subset h)▸hi _ hj),
           iA]
     refine(zd.2 ⟨j,fun k hk↦ ?_, ?_⟩).le
     ·change
           (x.cb i+0+single i t).coeff k=
             (x.cb j+single j s+single i r).coeff k
      simp only[fj]
      rw[cT hk,cT ((hi _ hj).trans hk)]
      rw[dh hk.ne,
           dh ((hi _ hj).trans hk).ne]
      simpa using dh (r:=r) ((hi _ hj).trans hk).ne
     ·have h:=hi _ hj
      simpa[coeff_trunc,QZ,h,h.ne,h.ne']using hs
   ·intro s hs
    obtain⟨t,ht,vg⟩:=Q4 (α:=ℝ) hs
    refine⟨i, ?_,t, ?_, ?_⟩
    ·simp_all
    ·simp_all
    ·grw [fq AE,←IH,cX (by simp),fE hi]
     simpa using vg.le
 | limit x hx IH=>rw[nI hx]
instance zg(x:ah):
  ak (RP (RR (aQ '' iy x) (aQ '' iz x)) ⟨⟩):=by
 rw[gI]
 constructor
 ·simp_rw[cC,RR,Qz]
  intro i hi j hj
  exact oZ.2 ((qd hi).trans (qe hj))
 ·simp[zU]
lemma iB(x:ah)(i:rq):
  (aQ x).da
    (RP (RR (aQ '' (x.a3 i).iy) (aQ '' (x.a3 i).iz)) ⟨⟩):=by
 constructor
 all_goals
  intro k hk
  rw[cC]at hk
  obtain⟨k,hk,rfl⟩:=hk
  rw[iA,not_le]
 exacts [qd (tR hk),qe (tS hk)]
def aM(x:ah):au:=
 .mk x
@[simp]
lemma AF(x:ah):R8 x.aQ=aM x:=
 (rfl)
instance FA:Coe ah au where
 coe:=aM
lemma qD:St aM:=
 n6
@[simp]
lemma rZ{x y:ah}:aM x<aM y↔x<y:=
 oZ
@[simp]
lemma r0{x y:ah}:aM x≤aM y↔x≤y:=
 iA
@[simp]
lemma iF{x y:ah}:aM x=aM y↔x=y:=
 qD.injective.eq_iff
@[simp]
lemma ca:aM 0=0:=by simp[aM]
lemma r2{x:ah}
  {i:au}{r:ℝ}(hi:∀j∈x.support,i<j):
  aM (x+single i r)=aM x+r*(RO i):=by
 simpa using au.kQ (cX hi)
@[simp]
lemma iM(i:au)(r:ℝ):aM (single i r)=r*(RO i):=by
 rw[←PZ (single i r),r2]<;>simp
lemma pX{x:ah}{i:rq}
  (hi:x.aG≤ i+1):aM x=aM (x.a3 i)+x.lA i:=by
 obtain hi | hi:=hi.eq_or_lt
 ·conv_lhs=>rw[tQ hi]
  rw[r2]
  ·rw[jV (by simp[hi])]
  ·exact fun _↦zy _
 ·rw[Qi]at hi
  rw[d7 hi,n5 hi,PH]
lemma qf(x:ah):
  aM x= .mk (RP (RR (aQ '' iy x) (aQ '' iz x)) ⟨⟩):=
 au.kQ<| bE x
lemma e9{x:ah}{i:rq}:
  au.a8 (x-x.a3 i)=x.lA i:=by
 obtain hi | hi:=le_or_gt x.aG i
 ·rw[n5 hi,d7 hi,sub_self,au.tI]
 ·rw[jV hi]
  apply au.Ay (by simpa)<;>refine fun s hs↦le_of_lt ?_
  on_goal 1=>rw[lt_sub_iff_add_lt']
  on_goal 2=>rw[Rt]
  all_goals
   rw[←r2 (fun _↦zy hi),rZ,zd,di hi]
   use x.f3 ⟨i,hi⟩
   dsimp
   refine⟨fun j hj↦ ?_, ?_⟩
   ·simp only[fj]
    rw[cT hj,dh hj.ne]
    simp
   ·rw[fj,eo AE,yB,
     PZ,Bn]
    exact hs
lemma wm(x:ah)(i:rq):
  au.af (x.a3 i)≤au.af x:=by
 conv_lhs=>rw[qf]
 exact(iB ..).oy
lemma qE{x:ah}{i:rq}(h:i<x.aG):
  au.af (x.a3 i)<au.af x:=by
 conv_lhs=>rw[qf]
 apply(iB ..).CK
 grw [←bE,sv]
 exact(zz h).symm
lemma yG(x:ah)(i:au):
  au.af (x.cb i)≤au.af x:=by
 obtain⟨j,hj⟩:=jU x i
 rw[←hj]
 exact wm ..
end ah
namespace au
structure aO(x:au):Type _ where
 cj:ah
 cd {i} (hi:i<cj.aG):
  cj.lA i=(x-cj.a3 i).a8
namespace aO
variable{x:au.{u}}
open ah
lemma l7:Rp (cj (x:=x)):=by
 rintro⟨⟩ ⟨⟩ ⟨⟩
 rfl
@[simp]
lemma wq{y z:aO x}:y.cj=z.cj↔y=z:=
 l7.eq_iff
def aG(y:aO x):rq:=
 y.cj.aG
@[simp]
lemma dD(y:aO x):y.aG=y.cj.aG:=
 (rfl)
instance:Preorder (aO x):=
 .lift aG
instance:We (aO x):=
 ⟨InvImage.wf aG Rk⟩
instance:WellFoundedRelation (aO x):=
 ⟨_,Rk⟩
lemma iN{y z:aO x}:aG y<aG z↔y<z:= .rfl
lemma pY{y z:aO x}:aG y≤aG z↔y≤z:= .rfl
def a3(y:aO x)(i:rq):aO x where
 cj:=y.cj.a3 i
 cd {j} hj:=by
  have zT:j< i:=hj.trans_le (by simp)
  rw[ki zT,oY,min_eq_right zT.le]
  apply y.cd (hj.trans_le _)
  simp
@[simp]
lemma eN(y:aO x)(i:rq):
  (y.a3 i).cj=y.cj.a3 i:=
 (rfl)
lemma eK(y:aO x)(i:rq):(y.a3 i).aG=min i y.aG:=
 y.cj.eK i
lemma CN(y:aO x)(i:rq):y.a3 i≤y:=
 (eK ..).trans_le (Rf ..)
@[simp]
lemma oY(y:aO x)(i j:rq):
  (y.a3 i).a3 j=y.a3 (min i j):=
 l7<| ah.oY ..
lemma vm(y:aO x):y.a3 y.aG=y:=by
 apply l7
 rw[eN,d7]
 rfl
@[simp]
lemma E1{y:aO x}{i:rq}:y.a3 i<y↔i<y.aG:=by
 simp[←iN]
lemma dk{y z:aO x}(h:y≤z):z.a3 y.aG=y:=by
 have CP:y.aG≤z.aG:=h
 have IH {i} (hi:i<y.aG):(z.a3 y.aG).a3 i=y.a3 i:=by
  have:y.a3 i<y:=by simpa
  convert dk (y:=y.a3 i) (z:=z) _ using 1
  ·simp[min_comm]
  ·exact(CN y i).trans h
 refine l7 (wj<| funext fun i↦ ?_)
 obtain hi | hi:=lt_or_ge i y.aG
 ·rw[cd,cd _ hi]
  ·congr 3
   rw[←eN,←eN,wq,IH hi]
  ·rw[←dD,eK,min_eq_left CP]
   exact hi
 ·rw[n5,n5 hi]
  rw[←dD,eK,min_eq_left CP]
  exact hi
termination_by y
lemma zh:Rp (aG (x:=x)):=by
 intro y z h
 rw[←dk h.le,h,vm]
lemma AG{y z:aO x}:aG y=aG z↔y=z:=
 zh.eq_iff
instance M4:L1 (aO x) where
 le_antisymm y z h₁ h₂:=by
  rw[←AG]
  exact h₁.antisymm h₂
 le_total y z:=le_total y.aG z.aG
 toDecidableLE:=Classical.decRel _
lemma Dt{y z:aO x}{i:IR y.cj.aG}{j:IR z.cj.aG}
  (h:i.1<j.1):(z.cj.f3 j).1<(y.cj.f3 i).1:=by
 obtain w9 | w9:=le_total y z
 all_goals
  rw[ze (wq.2 (dk w9).symm),
   ze (eN ..),BR]
  simpa
lemma AH{y z:aO x}{i:rq}(hy:i<y.aG)(hz:i<z.aG):
  lA y.cj i=lA z.cj i:=by
 obtain w9 | w9:=le_total y z<;>
  rwa[←dk w9,eN,ki]
lemma wZ:St fun y:aO x↦af y.cj:=by
 intro y z h
 dsimp
 rw[←dk h.le]
 exact qE h
lemma oy(y:aO x):af y.cj≤af x:=by
 cases x using au.ind with | mk z
 rw[qf]
 apply da.oy
 unfold iy iz
 constructor
 all_goals
  rw[cC,Qz,nn]
  intro i hi r hr
  grw [ak.not_le,cX (by simp),Fg]
  first | rw[←R6] | rw[←R1]
  rw[←RU]
  apply za.reflect_lt
  obtain⟨⟨i,uK⟩,rfl⟩:=gg hi
  rw[lL,AF,g5,←cd _ uK,jV uK]
  simpa using hr
instance:Sm.{u} (aO x):=by
 refine small_of_injective (β:=Iic x.af) (f:=fun y↦⟨_,oy y⟩) fun y z h↦
  wZ.injective ?_
 exact Lt Subtype.val h
def ru(s:Se (aO x)):a5 where
 aG:=⨆x:s,x.1.aG
 f3 i:=
  haveI H:=(lt_ciSup_iff' Rn).1 i.2
  f3 (Rh H).1.1 ⟨_,by
   rw[←dD]
   exact Q6 H⟩
 coeff i:=
  haveI H:=(lt_ciSup_iff' Rn).1 i.2
  er (Rh H).1.1 i
 cP _ _ h:=Dt h
 iG i:=by
  generalize_proofs H
  rw[ne_eq,we,not_le,←dD]
  exact Q6 H
@[simp]
lemma AI(s:Se (aO x)):
  (ru s).aG=⨆x:s,x.1.aG:=
 (rfl)
lemma yH{s:Se (aO x)}{y:aO x}
  {i:rq}(hs:i<(ru s).aG)(hi:i<y.aG):
  lA (ru s) i=lA y.cj i:=by
 have y9:i<⨆x:s,x.1.aG:=by
  rw[←AI]
  exact hs
 unfold ru
 generalize_proofs _ H _
 rw[a5.wg y9,←jV (H ⟨i,y9⟩),
  AH (by
   rw[dD]
   exact H ⟨i,y9⟩) hi]
lemma zi{s:Se (aO x)}{y:aO x}
  {i:rq}(hs:i<(ru s).aG)(hy:i<y.aG):
  .a3 (ru s) i=y.cj.a3 i:=by
 refine wj<| funext fun j↦ ?_
 obtain hj | hj:=lt_or_ge j i
 ·rw[ki hj,ki hj,yH (hj.trans hs) (hj.trans hy)]
 ·rw[ra hj,ra hj]
instance LK:SupSet (aO x) where
 sSup s:=⟨ru s,fun hi↦by
  have uK:=a5.pV (ru s)▸hi
  obtain⟨⟨y,hy⟩,qb⟩:=(lt_ciSup_iff' Rn).1 uK
  rw[zi uK qb,yH uK qb,cd _ qb]
 ⟩
lemma zA(s:Se (aO x)):(sSup s).aG=⨆x:s,x.1.aG:=
 a5.pV (ru s)
instance:CompleteSemilatticeSup (aO x) where
 __:=M4
 __:=LK
 isLUB_sSup s:=⟨
  fun y hy↦by
   rw[←pY,zA]
   exact le_ciSup Rn (⟨y,hy⟩:s),
  fun y hy↦by
   rw[←pY,zA,ciSup_le_iff' Rn]
   intro a
   have ha:=hy a.2
   change a.1.aG≤y.aG at ha
   exact ha⟩
instance NK:CompleteLattice (aO x):=
 completeLatticeOfCompleteSemilatticeSup _
instance:CompleteLinearOrder (aO x) where
 __:=LinearOrder.toBiheytingAlgebra _
 __:=NK
 __:=M4
lemma zV{x y:au}(h:PK x≤PK (x-y)):
  PK x≤ .mk y:=by
 simpa using ArchimedeanClass.mk_left_le_mk_sub h
lemma yI:
  St fun y:aO x↦PK (x-y.cj):=by
 intro y z h
 obtain⟨z,hz⟩:=z
 dsimp at*
 induction uE:z.aG using SuccOrder.prelimitRecOn generalizing y z with
 | succ i _ IH=>
  have hi:i<z.aG:=by simp[uE]
  have H:PK (x-z.a3 i)< .mk (x-z):=by
   conv_rhs=>rw[pX uE.le,←sub_sub]
   rw[hz hi]
   apply nG
   rwa[ne_eq,←q9,←hz hi,rt,not_le]
  rw[←iN]at h
  have hy:=h.trans_eq uE
  rw[Order.lt_succ_iff]at hy
  obtain hy | hy:=hy.eq_or_lt
  ·obtain rfl:=hy▸dk h.le
   exact H
  ·apply(IH _ (a3 ⟨z,hz⟩ i).2 (hy.trans_eq _) _).trans H<;>simp[aG,uE]
 | isSuccPrelimit i hi IH=>
  subst uE
  have uK:=hi.add_one_lt h
  apply(IH _ uK _ (a3 ⟨z,hz⟩ (y.aG+1)).2 _ _).trans_le
  ·apply zV
   simp_rw[sub_sub_sub_cancel_left,←oV (_-_)]
   rw[eN]
   rwa[←hz,←e9]
  ·rw[←iN]
   simpa[aG]
  ·simpa
lemma zB{y:aO x}(h:x≠y.cj)(i):
  (x-y.cj).wlog<y.cj.f3 i:=by
 obtain⟨i,hi⟩:=i
 have uK:(y.a3 i).aG=i:=by simpa using hi.le
 have hy:=uK▸hi
 refine lt_of_lt_of_eq ?_ (wG (CO.1 hi))
 rw[cd _ hi,←eN,pT]
 exact wT (by simpa[sub_eq_zero]) (mX.2<| yI hy)
def Ea (y : aO x) : aO x where
 cj:=y.cj+single (x-y.cj).wlog (x-y.cj).bf
 cd {j} hj:=by
  obtain hx | hx:=PN x y.cj
  ·simp_all[y.cd]
  obtain⟨y,hy⟩:=y
  induction y using ix with | mk s
  have hr:(x-↑↑s).bf≠0:=by simpa[sub_eq_zero]
  have he:∀i,(x-s).wlog<s.f3 i:=by simpa using zB hx
  rw[←a5.mZ hr he]at⊢hj
  rw[a5.pV,a5.kh,Qi]at hj
  rw[a5.wg (by simpa),a5.k6,
   ←a5.pW,a5.xP hj]
  split_ifs with h
  ·subst h
   simpa [a8] using
        (PP (b:=x-↑↑s=0)
          (a5.lO s (x-↑↑s).bf (x-↑↑s).wlog hr he))
  ·have hj:j<s.aG:=hj.lt_of_ne h
   rw[a5.pW,←hy (by simpa),jV (by simpa),a5.gr hj]
   simp only[a5.sN]
   rw[a5.ow s ⟨j,hj⟩ _ _ hr he]
lemma r3{y:aO x}(h:x≠y.cj):
  (Ea y).aG=y.aG+1:=by
 have h':¬x-y.cj=0:=by rwa[sub_eq_zero]
 apply fL
 ·intro i hi
  obtain⟨⟨i,hi⟩,rfl⟩:=gg hi
  exact zB h _
 ·rwa[ne_eq,qv]
variable(x)in
lemma nV:(⊤:aO x).cj=x:=by
 by_contra! h
 apply(le_top (a:=Ea ⊤)).not_gt
 rw[←iN,r3 h.symm,Qi]
instance:SuccOrder (aO x):=
 .ofCore Ea (by
  intro y hy z
  rw[isMax_iff_eq_top]at hy
  rw[←iN,←pY,r3,Qg]
  contrapose hy
  rwa[←wq,←iF,nV,eq_comm]
 ) (by simp[Ea,nV])
lemma zj(y:aO x):
  (succ y).cj.lA y.aG=(x-y.cj).a8:=by
 obtain rfl | hy:=eq_top_or_lt_top y
 ·rw[succ_top,nV,n5]
  ·simp
  ·rfl
 ·rw[cd]
  ·rw[←eN,dk]
   exact le_succ y
  ·exact lt_succ_of_not_isMax hy.not_isMax
end aO
variable{x y:au}
def aV(x:au):ah:=
 (⊤:aO x).cj
@[simp]
lemma bI(x:au):x.aV=x:=
 aO.nV x
@[simp]
lemma aO.wt(x:au):(⊤:aO x).cj=x.aV:=
 (rfl)
@[simp]
lemma _root_.ah.k8(x:ah):
  x.aM.aV=x:=by
 apply ah.qD.injective
 rw[bI]
def qF:au≃o ah:=
 .symm {
  toFun:=ah.aM
  invFun:=aV
  left_inv:=ah.k8
  right_inv:=bI
  map_rel_iff':=ah.r0
 }
lemma oA:St aV:=
 qF.strictMono
@[simp]
lemma o0:aV x≤aV y↔x≤y:=
 oA.le_iff_le
@[simp]
lemma tV:aV x=aV y↔x=y:=
 oA.injective.eq_iff
lemma nW{x:au}{y:ah}
  (h:y.aM=x):aV x=y:=by
 rw[←h,y.k8]
@[simp]
lemma vB(r:ℝ):aV r= .single 0 r:=
 nW (by simp)
@[simp]
lemma wu(n:ℕ):aV n= .single 0 n:=
 by rw[←Real.cp];exact vB n
@[simp]
lemma yJ:aV 0=0:=by
 simpa using wu 0
end au
end
namespace au
open Set
def coeff(x:au):au→ℝ:=
 x.aV.coeff
@[simp]
lemma cY(x:au):x.aV.coeff=x.coeff:=
 (rfl)
def support(x:au):Se au:=
 x.aV.support
@[simp]
lemma xk(x:au):x.coeff.support=x.support:=
 (rfl)
@[simp]
lemma gM(x:au):x.aV.support=x.support:=
 (rfl)
@[simp]
lemma _root_.ah.yK(x:ah):
  x.aM.support=x.support:=by
 simp[support]
instance(x:au.{u}):Sm.{u} x.support:=
 inferInstanceAs (Sm (ah.support _))
instance(x:au):WellFoundedGT x.support:=
 inferInstanceAs (WellFoundedGT (ah.support _))
def aG(x:au):rq:=
 x.aV.aG
@[simp]
lemma mem_support_iff{x i:au}:i∈x.support↔x.coeff i≠0:=
 (Iff.rfl)
lemma dZ{x i:au}:i∉x.support↔x.coeff i=0:=
 mem_support_iff.not_left
@[simp]
lemma rb(x:au):x.aV.aG=x.aG:=
 (rfl)
lemma aO.AJ(x:au):(⊤:aO x).aG=x.aG:=by
 rw[aO.dD,aO.wt,rb]
@[simp]
lemma _root_.ah.EC (x:ah):
  x.aM.aG=x.aG:=by
 simp[aG]
def aF(x i:au):au:=
 x.aV.cb i
@[simp]
lemma k9(x i:au):
  (x.aF i).aV=x.aV.cb i:=by
 simp[aF]
@[simp]
lemma _root_.ah.jx(x:ah)(i:au):
  x.cb i=x.aM.aF i:=by
 simp[aF]
lemma coeff_trunc(x i:au):
  (x.aF i).coeff=fun j↦if i<j then x.coeff j else 0:=by
 unfold coeff
 aesop
@[simp]
lemma dU(x i:au):(x.aF i).support=x.support∩If i:=by
 ext j;simp[mem_support_iff,coeff_trunc,and_comm]
lemma iC{x i:au}:
  x.aF i=x↔∀j∈x.support,i<j:=by
 nth_rw 2 [←bI x]
 rw[aF,ah.iF]
 exact ah.oW
alias ⟨_,fE⟩:=iC
lemma kv{x i j:au}(h:i≤j)
  (H:∀k,i<k→k≤j→x.coeff k=0):x.aF i=x.aF j:=by
 simpa[←k9]using x.aV.kv h H
open ah in
lemma aO.zW{x:au}(y:aO x):
  y.cj.aM∈PE x.aF:=by
 rw[←dk (y:=y) le_top,eN,wt]
 obtain⟨z,hz⟩:=tb x.aV y.aG
 rw[←hz]
 simp
end au
namespace au
open Set Order
instance xV(x:au.{u})(a:aa.{u}):
  Sm.{u} {z:au | z.af<a∧z<x}:=
 QH (s:={z:au | z.af<a}) (fun _ hz↦hz.1)
instance xW(x:au.{u})(a:aa.{u}):
  Sm.{u} {z:au | z.af<a∧x<z}:=
 QH (s:={z:au | z.af<a}) (fun _ hz↦hz.1)
def ab(x:au.{u})(a:aa.{u}):au.{u}:=
 (RP (RR {z | z.af<a∧z<x} {z | z.af<a∧x<z}) (fun _ hz _ hw↦hz.2.trans hw.2))
lemma fk(x:au.{u})(a:aa.{u}):
  ab x a=
   (RP (RR {z | z.af<a∧z<x} {z | z.af<a∧x<z}) (fun _ hz _ hw↦hz.2.trans hw.2)):=by
 unfold ab
 rfl
lemma eh{x z:au.{u}}{a:aa.{u}}
  (hz:z.af<a)(sW:z<x):z<ab x a:=by
 unfold ab
 exact bC ⟨hz,sW⟩
lemma ck{x z:au.{u}}{a:aa.{u}}
  (hz:z.af<a)(Ex:x<z):ab x a<z:=by
 unfold ab
 exact bn ⟨hz,Ex⟩
lemma iD(a:aa.{u}):
  Monotone (fun x:au.{u}↦ab x a):=by
 intro x y nf
 unfold ab
 apply vN.mpr
 constructor
 ·intro z hz
  exact eh hz.1 (hz.2.trans_le nf)
 ·intro z hz
  exact ck hz.1 (nf.trans_lt hz.2)
lemma jH{x y z:au.{u}}{a:aa.{u}}
  (nf:x≤y)(w9:y≤z)
  (h:ab x a=ab z a):
  ab y a=ab x a:=by
 apply PF
 ·exact(iD a w9).trans_eq h.symm
 ·exact iD a nf
lemma bF(x:au.{u})(a:aa.{u}):
  (ab x a).af≤a:=by
 unfold ab
 apply iU.trans
 apply max_le
 all_goals
  apply csSup_le'
  rintro _ ⟨z,hz,rfl⟩
  exact Qg.mpr hz.1
lemma aE(x:au.{u})(a:aa.{u}):
  (ab x a).af≤x.af:=by
 unfold ab
 exact cq (fun _ hz↦hz.2) (fun _ hz↦hz.2)
lemma aA(x:au.{u}){a:aa.{u}}
  (ha:a≤x.af):(ab x a).af=a:=by
 apply(bF x a).antisymm
 by_contra h
 have hb:(ab x a).af<a:=PQ h
 rcases Qd (ab x a) x with hx | hx | hx
 ·exact(eh hb hx).false
 ·exact(ha.trans_eq (Lt af hx).symm).not_gt hb
 ·exact(ck hb hx).false
lemma bg(x:au.{u}){a:aa.{u}}
  (ha:x.af≤a):ab x a=x:=by
 by_contra h
 have hb:(ab x a).af<x.af:=by
  unfold ab at h⊢
  exact fG (fun _ hz↦hz.2) (fun _ hz↦hz.2) h
 have z6:=hb.trans_le ha
 rcases Qd (ab x a) x with hx | hx | hx
 ·exact(eh z6 hx).false
 ·exact h hx
 ·exact(ck z6 hx).false
@[simp]
lemma a1(x:au.{u}):
  ab x x.af=x:=
 bg x AE
lemma cD{x z:au.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hz:z.af<a):
  z<ab x a↔z<x:=by
 refine⟨fun h↦ ?_,eh hz⟩
 rcases Qd z x with hx | hx | hx
 ·exact hx
 ·exact Qm ((hz.trans_le ha).ne (Lt af hx))
 ·exact Qm ((ck hz hx).not_gt h)
lemma cE{x z:au.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hz:z.af<a):
  ab x a<z↔x<z:=by
 refine⟨fun h↦ ?_,ck hz⟩
 rcases Qd x z with hx | hx | hx
 ·exact hx
 ·exact Qm ((hz.trans_le ha).ne (Lt af hx.symm))
 ·exact Qm ((eh hz hx).not_gt h)
lemma aH(x:au.{u})
  {a b:aa.{u}}(hab:a≤b)(hb:b≤x.af):
  ab (ab x b) a=ab x a:=by
 have hL:{z:au | z.af<a∧z<ab x b}=
   {z:au | z.af<a∧z<x}:=by
  ext z
  exact and_congr_right (fun hz↦cD hb (hz.trans_le hab))
 have hR:{z:au | z.af<a∧ab x b<z}=
   {z:au | z.af<a∧x<z}:=by
  ext z
  exact and_congr_right (fun hz↦cE hb (hz.trans_le hab))
 change(RP (RR {z | z.af<a∧z<ab x b} {z | z.af<a∧ab x b<z}) (fun _ hz _ hw↦hz.2.trans hw.2))=
  (RP (RR {z | z.af<a∧z<x} {z | z.af<a∧x<z}) (fun _ hz _ hw↦hz.2.trans hw.2))
 congr 1
 rw[hL,hR]
lemma bx(x:au.{u})
  {a b:aa.{u}}(hab:a<b)(hb:b≤x.af):
  ab x a<ab x b↔ab x a<x:=
 cD hb
  ((bF x a).trans_lt hab)
lemma qX{a b:aa.{u}}(hab:a≤b):
  ab b.aM a=a.aM:=by
 have hL:∀z:au.{u},z.af<a∧z<b.aM→z<a.aM:=by
  intro z hz
  exact z.pA.trans_lt (aa.aM.lt_iff_lt.mpr hz.1)
 have hR:∀z:au.{u},z.af<a∧b.aM<z→a.aM<z:=by
  intro z hz
  exact(aa.aM.monotone hab).trans_lt hz.2
 have he:=aA b.aM (by simpa using hab)
 by_contra h
 have ht : (ab b.aM a).af < a.aM.af := by
  change((RP (RR {z | z.af<a∧z<b.aM} {z | z.af<a∧b.aM<z}) (fun _ hz _ hw↦hz.2.trans hw.2))).af<_
  exact fG hL hR h
 simp[he]at ht
lemma jk{s t:Se au.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  {z:au.{u}}(hz:z<(RP (RR s t) H))(hb:z.af<((RP (RR s t) H)).af):
  ∃y∈s,z≤y:=by
 by_contra h
 have hL:∀y∈s,y<z:=by
  intro y hy
  exact PQ (fun x3↦h ⟨y,hy,x3⟩)
 have hR:∀y∈t,z<y:=fun y hy↦hz.trans (bn hy)
 exact hb.not_ge (cq hL hR)
lemma iX{s t:Se au.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  {z:au.{u}}(hz:((RP (RR s t) H))<z)(hb:z.af<((RP (RR s t) H)).af):
  ∃y∈t,y≤z:=by
 by_contra h
 have hL:∀y∈s,y<z:=fun y hy↦(bC hy).trans hz
 have hR:∀y∈t,z<y:=by
  intro y hy
  exact PQ (fun w9↦h ⟨y,hy,w9⟩)
 exact hb.not_ge (cq hL hR)
lemma bK{s t:Se au.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}{x:au.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z):
  ab x ((RP (RR s t) H)).af=(RP (RR s t) H):=by
 let u:au.{u}:=(RP (RR s t) H)
 have ha:u.af≤x.af:=cq hL hR
 have NL:∀z:au.{u},z.af<u.af∧z<x→z<u:=by
  intro z hz
  by_contra h
  have LL:u≤z:=PM h
  have LM:∀w∈s,w<z:=fun w hw↦(bC hw).trans_le LL
  have LN:∀w∈t,z<w:=fun w hw↦hz.2.trans (hR w hw)
  exact hz.1.not_ge (cq LM LN)
 have NM:∀z:au.{u},z.af<u.af∧x<z→u<z:=by
  intro z hz
  by_contra h
  have FB:z≤u:=PM h
  have LM:∀w∈s,w<z:=fun w hw↦(hL w hw).trans hz.2
  have LN:∀w∈t,z<w:=fun w hw↦FB.trans_lt (bn hw)
  exact hz.1.not_ge (cq LM LN)
 have he:(ab x u.af).af=u.af:=
  aA x ha
 by_contra h
 have ht:(ab x u.af).af<u.af:=by
  unfold ab
  exact fG NL NM h
 exact ht.ne he
open aj in
lemma _root_.aj.da.bV{x y:aj.{u}}
  [aj.ak x][aj.ak y](h:aj.da x y):
  ab (mk x) (mk y).af=mk y:=by
 have hn:aj.ak (RP (RR (RS .left y) (RS .right y)) (by first | trivial | assumption | aesop)):=by simpa only[aj.sU]using
  (inferInstance:aj.ak y)
 have he:=oq (s:=(RS .left y)) (t:=(RS .right y)) (H:=hn)
 simp only[aj.sU]at he
 have hL:∀z∈PE (fun z:(RS .left y)↦
   @mk z.1 (RT z.2)),z< mk x:=by
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  have:=RT hz
  rw[Qp,mk_le_mk]
  exact h.1 z hz
 have hR:∀z∈PE (fun z:(RS .right y)↦
   @mk z.1 (RT z.2)),mk x<z:=by
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  have:=RT hz
  rw[Qp,mk_le_mk]
  exact h.2 z hz
 have ht:=bK (H:=fun z hz w hw↦
  (hL z hz).trans (hR w hw)) hL hR
 simpa only[←he]using ht
lemma bQ{x y:au.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hL:ab x a≤y)(hR:y≤x):
  ab y a=ab x a:=by
 have hi:ab (ab x a) a=ab x a:=
  aH x AE ha
 exact(jH hL hR hi).trans hi
lemma bB{x y:au.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hL:x≤y)(hR:y≤ab x a):
  ab y a=ab x a:=by
 have hi:ab (ab x a) a=ab x a:=
  aH x AE ha
 exact jH hL hR hi.symm
lemma oF{x y:au.{u}}
  (hy:y.af<x.af)(oD:y<x):
  ∃a<x.af,y≤ab x a∧ab x a<x:=by
 have B7:∀b:aa.{u},∀y:au.{u},y.af=b→
   b<x.af→y<x→
   ∃a<x.af,y≤ab x a∧ab x a<x:=by
  intro b
  induction b using aa.lt_wf.induction with
  | h b ih=>
   intro y Cu hb oD
   have hu:(ab x b).af=b:=aA x hb.le
   rcases Qd (ab x b) x with hx | hx | hx
   ·refine⟨b,hb, ?_,hx⟩
    by_contra h
    have LO:ab y b=ab x b:=
     bQ hb.le (le_of_not_ge h) oD.le
    have JW:ab y b=y:=by
     rw[←Cu]
     exact a1 y
    exact h (JW.symm.trans LO).le
   ·exact Qm (hb.ne (hu.symm.trans (Lt af hx)))
   ·have Lg:y<ab x b:=oD.trans hx
    let z:au.{u}:=(RP (RR {y} {ab x b}) (by simpa using Lg))
    have x3:y<z:=bC (QA y)
    have FB:z<ab x b:=
     bn (QA _)
    have qR:z.af<b:=
     c2 Cu hu Lg
    have sW:z<x:=(cD hb.le qR).mp FB
    obtain⟨a,ha,Gq,JX⟩:=ih z.af qR z rfl (qR.trans hb) sW
    exact⟨a,ha,x3.le.trans Gq,JX⟩
 exact B7 y.af y rfl hy oD
lemma d0{x y:au.{u}}
  (hy:y.af<x.af)(nf:x<y):
  ∃a<x.af,x<ab x a∧ab x a≤y:=by
 have B7:∀b:aa.{u},∀y:au.{u},y.af=b→
   b<x.af→x<y→
   ∃a<x.af,x<ab x a∧ab x a≤y:=by
  intro b
  induction b using aa.lt_wf.induction with
  | h b ih=>
   intro y Cu hb nf
   have hu:(ab x b).af=b:=aA x hb.le
   rcases Qd (ab x b) x with hx | hx | hx
   ·have M5:ab x b<y:=hx.trans nf
    let z:au.{u}:=(RP (RR {ab x b} {y}) (by simpa using M5))
    have LL:ab x b<z:=bC (QA _)
    have x3:z<y:=bn (QA _)
    have qR:z.af<b:=
     c2 hu Cu M5
    have Ex:x<z:=(cE hb.le qR).mp LL
    obtain⟨a,ha,z7,JY⟩:=ih z.af qR z rfl (qR.trans hb) Ex
    exact⟨a,ha,z7,JY.trans x3.le⟩
   ·exact Qm (hb.ne (hu.symm.trans (Lt af hx)))
   ·refine⟨b,hb,hx, ?_⟩
    by_contra h
    have LO:ab y b=ab x b:=
     bB hb.le nf.le (le_of_not_ge h)
    have JW:ab y b=y:=by
     rw[←Cu]
     exact a1 y
    exact h (JW.symm.trans LO).ge
 exact B7 y.af y rfl hy nf
@[simp]
lemma Bq(x:au.{u}):ab x 0=0:=by
 apply kl.mp
 exact PF (bF x 0) zero_le
end au
namespace au
open Set
def av(x:au.{u}):Se au.{u}:=
 {z | ∃a<x.af,ab x a=z∧z<x}
def ai(x:au.{u}):Se au.{u}:=
 {z | ∃a<x.af,ab x a=z∧x<z}
lemma bb{x z:au.{u}}:z∈av x↔
  ∃a<x.af,ab x a=z∧z<x:=by
 unfold av
 rfl
lemma aY{x z:au.{u}}:z∈ai x↔
  ∃a<x.af,ab x a=z∧x<z:=by
 unfold ai
 rfl
lemma aD{x z:au.{u}}(hz:z∈av x):
  z.af<x.af:=by
 obtain⟨a,ha,rfl,_⟩:=bb.mp hz
 exact(bF x a).trans_lt ha
lemma ar{x z:au.{u}}(hz:z∈ai x):
  z.af<x.af:=by
 obtain⟨a,ha,rfl,_⟩:=aY.mp hz
 exact(bF x a).trans_lt ha
instance(x:au.{u}):Sm.{u} (av x):=
 QH (s:={z:au | z.af<x.af})
  (fun _ hz↦aD hz)
instance(x:au.{u}):Sm.{u} (ai x):=
 QH (s:={z:au | z.af<x.af})
  (fun _ hz↦ar hz)
lemma aT (x:au.{u}):
  ∀y∈av x,∀z∈ai x,y<z:=by
 intro y hy z hz
 exact(bb.mp hy).choose_spec.2.2.trans
  (aY.mp hz).choose_spec.2.2
lemma aX(x:au.{u}):
  (RP (RR (av x) (ai x)) (aT x))=x:=by
 apply j6
 ·intro z hz
  exact(bb.mp hz).choose_spec.2.2
 ·intro z hz
  exact(aY.mp hz).choose_spec.2.2
 ·intro y hL hR
  by_contra h
  have hy:y.af<x.af:=PQ h
  rcases Qd y x with oD | oD | oD
  ·obtain⟨a,ha,JZ,JX⟩:=oF hy oD
   exact(hL _ (bb.mpr ⟨a,ha,rfl,JX⟩)).not_ge JZ
  ·exact hy.ne (Lt af oD)
  ·obtain⟨a,ha,z7,J0⟩:=d0 hy oD
   exact(hR _ (aY.mpr ⟨a,ha,rfl,z7⟩)).not_ge J0
lemma f7(x:au.{u})(o:aa.{u}):
  x.af≤o↔(∀z∈av x,z.af<o)∧
   (∀z∈ai x,z.af<o):=by
 constructor
 ·intro h
  exact⟨fun _ hz↦(aD hz).trans_le h,
   fun _ hz↦(ar hz).trans_le h⟩
 ·rintro⟨hL,hR⟩
  have ht:=iU (s:=av x) (t:=ai x)
   (H:=aT x)
  rw[aX]at ht
  apply ht.trans
  apply max_le
  ·apply csSup_le'
   rintro _ ⟨z,hz,rfl⟩
   exact Qg.mpr (hL z hz)
  ·apply csSup_le'
   rintro _ ⟨z,hz,rfl⟩
   exact Qg.mpr (hR z hz)
lemma ax{x z:au.{u}}:
  z∈av x↔ab x z.af=z∧z<x:=by
 constructor
 ·intro hz
  obtain⟨a,ha,he,hl⟩:=bb.mp hz
  have hb:z.af=a:=by
   rw[←he,aA x ha.le]
  exact⟨hb.symm▸he,hl⟩
 ·rintro⟨he,hl⟩
  have hb:z.af≤x.af:=by
   have ht:=aE x z.af
   rwa[he]at ht
  have um:z.af<x.af:=by
   apply hb.lt_of_ne
   intro h
   rw[h,a1]at he
   exact hl.ne he.symm
  exact bb.mpr ⟨z.af,um,he,hl⟩
lemma bw{x:au.{u}}(hx:0<x):0∈av x:=by
 exact ax.mpr ⟨by simp,hx⟩
lemma bh{x z:au.{u}}(hx:0<x)
  (hz:z∈av x):0≤z:=by
 obtain hb | hb:=PN z.af 0
 ·rw[kl.mp hb]
 ·have um:(0:au.{u}).af<z.af:=by
   simpa only[nC]using
    (Qy.trans_le (aa.one_le_iff_ne_zero.mpr hb))
  have ht:=eh um hx
  rw[(ax.mp hz).1]at ht
  exact ht.le
lemma al{x z:au.{u}}:
  z∈ai x↔ab x z.af=z∧x<z:=by
 constructor
 ·intro hz
  obtain⟨a,ha,he,hl⟩:=aY.mp hz
  have hb:z.af=a:=by
   rw[←he,aA x ha.le]
  exact⟨hb.symm▸he,hl⟩
 ·rintro⟨he,hl⟩
  have hb:z.af≤x.af:=by
   have ht:=aE x z.af
   rwa[he]at ht
  have um:z.af<x.af:=by
   apply hb.lt_of_ne
   intro h
   rw[h,a1]at he
   exact hl.ne he
  exact aY.mpr ⟨z.af,um,he,hl⟩
lemma dH{x y z:au.{u}}
  (nf:ab x y.af=y)
  (w9:ab y z.af=z):ab x z.af=z:=by
 have hy:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[nf]at ht
 have hz:z.af≤y.af:=by
  have ht:=aE y z.af
  rwa[w9]at ht
 have ht:=aH x hz hy
 rw[nf,w9]at ht
 exact ht.symm
lemma aP{x y:au.{u}}
  (h:ab x y.af=y):av y⊆av x:=by
 have hb:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[h]at ht
 intro z hz
 apply ax.mpr
 refine⟨dH h (ax.mp hz).1, ?_⟩
 apply(cD hb (aD hz)).mp
 rw[h]
 exact(ax.mp hz).2
lemma ay{x y:au.{u}}
  (h:ab x y.af=y):ai y⊆ai x:=by
 have hb:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[h]at ht
 intro z hz
 apply al.mpr
 refine⟨dH h (al.mp hz).1, ?_⟩
 apply(cE hb (ar hz)).mp
 rw[h]
 exact(al.mp hz).2
lemma gN{x y z:au.{u}}
  (hp:ab x y.af=y)(hz:z∈av x)
  (hb:z.af≤y.af)(x3:z<y):z∈av y:=by
 have Cu:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[hp]at ht
 have ht:=aH x hb Cu
 rw[hp,(ax.mp hz).1]at ht
 exact ax.mpr ⟨ht,x3⟩
lemma gC{x y z:au.{u}}
  (hp:ab x y.af=y)(hz:z∈ai x)
  (hb:z.af≤y.af)(w9:y<z):z∈ai y:=by
 have Cu:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[hp]at ht
 have ht:=aH x hb Cu
 rw[hp,(al.mp hz).1]at ht
 exact al.mpr ⟨ht,w9⟩
lemma cI{x z w:au.{u}}
  (hz:z∈av x)(Jp:z≤w)(FC:w≤x):z.af≤w.af:=by
 have hp:=(ax.mp hz).1
 have ht:=bQ
  (aD hz).le (by rwa[hp]) FC
 have hb:=aE w z.af
 rw[ht,hp]at hb
 exact hb
open aj in
lemma d8{x y:au.{u}}
  (h:ab x y.af=y):ab (-x) y.af=-y:=by
 have he:=dv (s:=av y) (t:=ai y)
  (H:=aT y)
 generalize_proofs at he
 rw[aX]at he
 let g:aj.{u}:=(RP (RR (out '' av y) (out '' ai y)) (by first | trivial | assumption | aesop))
 have:ak g:=by assumption
 change y=mk g at he
 have hf:da x.out g:=by
  constructor
  ·intro z hz
   change z∈(RS .left ((RP (RR (out '' av y) (out '' ai y)) (by first | trivial | assumption | aesop)):aj))at hz
   rw[bd]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have sW:=(ax.mp (aP h hz)).2
   rw[←mk_le_mk,out_eq,out_eq]
   exact sW.not_ge
  ·intro z hz
   change z∈(RS .right ((RP (RR (out '' av y) (out '' ai y)) (by first | trivial | assumption | aesop)):aj))at hz
   rw[a7]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have Ex:=(al.mp (ay h hz)).2
   rw[←mk_le_mk,out_eq,out_eq]
   exact Ex.not_ge
 have ht:=hf.neg.bV
 simpa only[C4,←he,out_eq,ch]using ht
lemma o1(x:au.{u})(a:aa.{u}):
  ab (-x) a=-ab x a:=by
 rcases le_total a x.af with ha | ha
 ·have hp:ab x (ab x a).af=ab x a:=by
   rw[aA x ha]
  have ht:=d8 hp
  rwa[aA x ha]at ht
 ·rw[bg x ha,
   bg (-x) (by simpa only[ch]using ha)]
lemma dE{x z:au.{u}}:
  -z∈av (-x)↔z∈ai x:=by
 rw[ax,al,ch,o1]
 simp only[neg_inj,neg_lt_neg_iff]
lemma c0{x z:au.{u}}:
  -z∈ai (-x)↔z∈av x:=by
 rw[ax,al,ch,o1]
 simp only[neg_inj,neg_lt_neg_iff]
lemma pZ(x:au.{u}):av (-x)=(-·)'' ai x:=by
 ext z
 constructor
 ·intro hz
  refine⟨-z, ?_,PY z⟩
  exact(dE (x:=x) (z:=-z)).mp (by simpa using hz)
 ·rintro⟨z,hz,rfl⟩
  exact dE.mpr hz
lemma l8(x:au.{u}):ai (-x)=(-·)'' av x:=by
 ext z
 constructor
 ·intro hz
  refine⟨-z, ?_,PY z⟩
  exact(c0 (x:=x) (z:=-z)).mp (by simpa using hz)
 ·rintro⟨z,hz,rfl⟩
  exact c0.mpr hz
lemma g6{x y:au.{u}}
  (hb:x.af=y.af)(hR:ai x=ai y):x=y:=by
 have B7:∀{x y:au.{u}},x.af=y.af→
   ai x=ai y→¬x<y:=by
  intro x y hb hR nf
  let z:au.{u}:=(RP (RR {x} {y}) (by simpa using nf))
  have Ex:x<z:=bC (QA x)
  have x3:z<y:=bn (QA y)
  have qR:z.af<x.af:=
   c2 rfl hb.symm nf
  obtain⟨a,ha,z7,JY⟩:=d0 qR Ex
  have hr:ab x a∈ai x:=
   aY.mpr ⟨a,ha,rfl,z7⟩
  rw[hR]at hr
  have JW:=(aY.mp hr).choose_spec.2.2
  exact((JW.trans_le JY).trans x3).false
 exact PF (PM (B7 hb.symm hR.symm)) (PM (B7 hb hR))
@[simp]
lemma yM:av (0:au.{u})=∅:=by
 apply RM.mpr
 intro z hz
 simpa using aD hz
end au
namespace au
open Ordinal
def aq(x:au.{u}):aa.{u}:=
 RQ (typeLT {i:x.af.val.ToType |
  ab x (RQ i.toOrd.1)<x})
lemma o2(x:au.{u}):
  aq x=RQ (typeLT {i:x.af.val.ToType |
   ab x (RQ i.toOrd.1)<x}):=by
 unfold aq
 rfl
lemma l9{x:au.{u}}{b:aa.{u}}
  (hb:x.af=b):
  aq x=RQ (typeLT {i:b.val.ToType |
   ab x (RQ i.toOrd.1)<x}):=by
 subst b
 exact o2 x
@[simp]
lemma w0(b:aa.{u}):aq b.aM=b:=by
 rw[l9 (rQ b)]
 have hs:{i:b.val.ToType | ab b.aM (RQ i.toOrd.1)<
   b.aM}=Set.univ:=by
  apply Set.eq_univ_of_forall
  intro i
  have hi:RQ i.toOrd.1<b:=RQ.lt_iff_lt.mpr (CO.1 i.toOrd.2)
  change ab b.aM (RQ i.toOrd.1)<b.aM
  rw[qX hi.le]
  exact aa.aM.lt_iff_lt.mpr hi
 rw[hs,(OrderIso.Set.univ).ordinalType_congr,PJ,RZ]
lemma eA(x:au.{u}){a:aa.{u}}
  (ha:a≤x.af):
  aq (ab x a)=RQ (typeLT {i:a.val.ToType |
   ab x (RQ i.toOrd.1)<x}):=by
 rw[l9 (aA x ha)]
 have hs:{i:a.val.ToType |
   ab (ab x a) (RQ i.toOrd.1)<
    ab x a}=
   {i:a.val.ToType | ab x (RQ i.toOrd.1)<x}:=by
  ext i
  have hi:RQ i.toOrd.1<a:=RQ.lt_iff_lt.mpr (CO.1 i.toOrd.2)
  change ab (ab x a) (RQ i.toOrd.1)<
   ab x a↔ab x (RQ i.toOrd.1)<x
  rw[aH x hi.le ha,
   bx x hi ha]
 rw[hs]
lemma a6 (x : au.{u}) {a : aa.{u}}
  (ha:a≤x.af):aq (ab x a)≤aq x:=by
 rw[eA x ha,o2]
 apply RQ.monotone
 let f : {i : a.val.ToType | ab x (RQ i.toOrd.1) < x} →
   {i:x.af.val.ToType | ab x (RQ i.toOrd.1)<x}:=
  fun i↦⟨AP ⟨i.1.toOrd.1,CO.2<|
   (CO.1 i.1.toOrd.2).trans_le (RV.monotone ha)⟩,by
     change ab x
          (RQ ((AP _).toOrd.1))<x
     simpa only[PO,PI,Set.mem_ofPred_eq]using i.2⟩
 have hf:St f:=by
  intro i j hij
  change AP _<AP _
  apply AP.strictMono
  exact AP.symm.strictMono hij
 exact(Re f hf).ordinal_type_le
lemma bO (x : au.{u}) {a : aa.{u}}
  (ha:a<x.af)(hl:ab x a<x):
  aq (ab x a)<aq x:=by
 rw[eA x ha.le,o2]
 apply RQ.lt_iff_lt.mpr
 let j:{i:x.af.val.ToType |
   ab x (RQ i.toOrd.1)<x}:=
  ⟨AP ⟨a.val,RV.strictMono ha⟩,by
    change ab x (RQ ((AP _).toOrd.1))<x
    simpa only[PO,PI,RZ]using hl⟩
 let f : {i : a.val.ToType | ab x (RQ i.toOrd.1) < x} →
   IR j:=fun i↦⟨⟨AP ⟨i.1.toOrd.1,CO.2<|
    (CO.1 i.1.toOrd.2).trans (RV.strictMono ha)⟩,by
          change ab x (RQ ((AP _).toOrd.1))<x
          simpa only[PO,PI,
           Set.mem_ofPred_eq]using i.2⟩,by
            change AP _<AP _
            exact AP.strictMono (CO.1 i.1.toOrd.2)⟩
 have hf:St f:=by
  intro i k J1
  change AP _<AP _
  apply AP.strictMono
  exact AP.symm.strictMono J1
 exact((Re f hf).ordinal_type_le.trans_eq
  (Rl j)).trans_lt (Rm _ j)
lemma ct (x : au.{u}) (o : aa.{u}) :
  aq x≤o↔∀a<x.af,ab x a<x→
   aq (ab x a)<o:=by
 refine⟨fun h a ha hl↦(bO x ha hl).trans_le h, ?_⟩
 intro h
 by_contra ho
 have NN:o.val<typeLT {i:x.af.val.ToType |
   ab x (RQ i.toOrd.1)<x}:=by
  simpa only[o2,R0]using
   RV.strictMono (PQ ho)
 obtain⟨i,hi⟩:=Ordinal.typein_surj (· <·) NN
 let a:aa.{u}:=RQ i.1.toOrd.1
 have ha:a<x.af:=RQ.lt_iff_lt.mpr (CO.1 i.1.toOrd.2)
 have hl:ab x a<x:=i.2
 let f:IR i→{j:a.val.ToType |
   ab x (RQ j.toOrd.1)<x}:=fun k↦
  ⟨AP ⟨k.1.1.toOrd.1,
    AP.symm.strictMono k.2⟩,by
     change ab x (RQ ((AP _).toOrd.1))<x
     simpa only[PO,PI,
          Set.mem_ofPred_eq]using k.1.2⟩
 have hf:St f:=by
  intro j k LH
  change AP _<AP _
  apply AP.strictMono
  exact AP.symm.strictMono LH
 have he:o.val≤typeLT {j:a.val.ToType |
   ab x (RQ j.toOrd.1)<x}:=by
  rw[←hi,←Rl i]
  exact(Re f hf).ordinal_type_le
 have hb:o≤aq (ab x a):=by
  rw[eA x ha.le]
  exact RQ.monotone he
 exact(h a ha hl).not_ge hb
lemma bo{x:au.{u}}{o:aa.{u}}
  (ho:o<aq x):∃z∈av x,o≤aq z:=by
 by_contra h
 have hb:aq x≤o:=by
  apply(ct x o).mpr
  intro a ha hl
  apply PQ
  intro hg
  exact h ⟨_,bb.mpr ⟨a,ha,rfl,hl⟩,hg⟩
 exact ho.not_ge hb
lemma d9{x y:au.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hL:ab x a≤y)(hR:y≤x):
  aq (ab x a)≤aq y:=by
 have he:ab y a=ab x a:=
  bQ ha hL hR
 have J0:a≤y.af:=by
  rw[←aA x ha,←he]
  exact aE y a
 rw[←he]
 exact a6 y J0
lemma ba{x z:au.{u}}(hz:z∈av x):
  aq z<aq x:=by
 obtain⟨a,ha,rfl,hl⟩:=bb.mp hz
 exact bO x ha hl
lemma g7(x:au.{u}){a:aa.{u}}
  (ha:a≤x.af)(he:aq (ab x a)=aq x):
  x≤ab x a:=by
 by_contra h
 have hx:ab x a<x:=PQ h
 obtain ha | ha:=ha.lt_or_eq
 ·exact(bO x ha hx).ne he
 ·rw[ha,a1]at hx
  exact hx.false
@[simp]
lemma ky:aq (0:au.{u})=0:=by
 simpa using w0 (0:aa.{u})
end au
namespace au
open Set Order
def bs (x:au.{u}):au.{u}:=
 (RP (RR {x} (ai x)) (by
   intro z hz y hy
   obtain rfl:=Qc.mp hz
   exact(aY.mp hy).choose_spec.2.2))
def aW(x:au.{u}):au.{u}:=
 (RP (RR (av x) {x}) (by
   intro z hz y hy
   obtain rfl:=Qc.mp hy
   exact(bb.mp hz).choose_spec.2.2))
lemma qG(x:au.{u}):bs x=
  (RP (RR {x} (ai x)) (by
    intro z hz y hy
    obtain rfl:=Qc.mp hz
    exact(aY.mp hy).choose_spec.2.2)):=by
 unfold bs
 rfl
lemma lP(x:au.{u}):aW x=
  (RP (RR (av x) {x}) (by
    intro z hz y hy
    obtain rfl:=Qc.mp hy
    exact(bb.mp hz).choose_spec.2.2)):=by
 unfold aW
 rfl
lemma iH(x:au.{u}):x<bs x:=by
 unfold bs
 exact bC (QA x)
lemma c4(x:au.{u}):aW x<x:=by
 unfold aW
 exact bn (QA x)
lemma n7{x z:au.{u}}(hz:z∈ai x):
  bs x<z:=by
 unfold bs
 exact bn hz
lemma n8{x z:au.{u}}(hz:z∈av x):
  z<aW x:=by
 unfold aW
 exact bC hz
lemma cn(x:au.{u}):
  ab (bs x) x.af=x:=by
 have ht:=bK
  (H:=aT x)
  (fun z hz↦((bb.mp hz).choose_spec.2.2).trans (iH x))
  (fun _ hz↦n7 hz)
 simpa only[aX]using ht
lemma aZ(x:au.{u}):
  ab (aW x) x.af=x:=by
 have ht:=bK
  (H:=aT x)
  (fun _ hz↦n8 hz)
  (fun z hz↦(c4 x).trans ((aY.mp hz).choose_spec.2.2))
 simpa only[aX]using ht
lemma eV(x:au.{u}):(bs x).af=x.af+1:=by
 apply PF
 ·unfold bs
  apply iU.trans
  apply max_le
  ·simp
  ·apply csSup_le'
   rintro _ ⟨z,hz,rfl⟩
   exact(Qg.mpr (ar hz)).trans
    (PU zero_le)
 ·apply Qg.mpr
  by_contra h
  have he:=bg (bs x) (PM h)
  rw[cn]at he
  exact(iH x).ne he
lemma db(x:au.{u}):(aW x).af=x.af+1:=by
 apply PF
 ·unfold aW
  apply iU.trans
  apply max_le
  ·apply csSup_le'
   rintro _ ⟨z,hz,rfl⟩
   exact(Qg.mpr (aD hz)).trans
    (PU zero_le)
  ·simp
 ·apply Qg.mpr
  by_contra h
  have he:=bg (aW x) (PM h)
  rw[aZ]at he
  exact(c4 x).ne he.symm
lemma iI(x:au.{u}){a:aa.{u}}
  (ha:a≤x.af):ab (bs x) a=ab x a:=by
 have hb:x.af≤(bs x).af:=by
  rw[eV]
  exact PU zero_le
 have ht:=aH (bs x) ha hb
 rw[cn]at ht
 exact ht.symm
lemma nq(x:au.{u}){a:aa.{u}}
  (ha:a≤x.af):ab (aW x) a=ab x a:=by
 have hb:x.af≤(aW x).af:=by
  rw[db]
  exact PU zero_le
 have ht:=aH (aW x) ha hb
 rw[aZ]at ht
 exact ht.symm
lemma pE(x:au.{u}):aq (aW x)=aq x:=by
 apply PF
 ·apply(ct _ _).mpr
  intro a ha hl
  rw[db]at ha
  have yZ:a≤x.af:=Qi.mp ha
  rw[nq x yZ]at hl⊢
  rcases yZ.lt_or_eq with yZ | yZ
  ·exact bO x yZ (hl.trans (c4 x))
  ·rw[yZ,a1]at hl
   exact Qm ((c4 x).not_gt hl)
 ·have hb:x.af≤(aW x).af:=by
   rw[db]
   exact PU zero_le
  have hc:=a6 (aW x) hb
  rwa[aZ]at hc
lemma mG{x y:au.{u}}
  (hp:ab y x.af=x)(hb:y.af=x.af+1)
  (nf:x<y):y=bs x:=by
 have hR:=ay hp
 have ht:ab y (bs x).af=bs x:=by
  rw[qG]
  apply bK
  ·intro z hz
   obtain rfl:=Qc.mp hz
   exact nf
  ·intro z hz
   exact(al.mp (hR hz)).2
 rw[eV,←hb,a1]at ht
 exact ht
lemma et{x y:au.{u}}
  (hp:ab y x.af=x)(hb:y.af=x.af+1)
  (oD:y<x):y=aW x:=by
 have hL:=aP hp
 have ht:ab y (aW x).af=aW x:=by
  rw[lP]
  apply bK
  ·intro z hz
   exact(ax.mp (hL hz)).2
  ·intro z hz
   obtain rfl:=Qc.mp hz
   exact oD
 rw[db,←hb,a1]at ht
 exact ht
lemma lQ(x:au.{u}){a:aa.{u}}
  (ha:a+1≤x.af)(hl:ab x a<x):
  ab x (a+1)=bs (ab x a):=by
 have hab:a≤x.af:=(PU (by simp)).trans ha
 have hb:(ab x a).af=a:=aA x hab
 apply mG
 ·rw[hb,aH x (by simp) ha]
 ·rw[aA x ha,hb]
 ·apply(cD ha (by rw[hb];simp)).mpr hl
lemma ec(x:au.{u}){a:aa.{u}}
  (ha:a+1≤x.af)(hr:x<ab x a):
  ab x (a+1)=aW (ab x a):=by
 have hab:a≤x.af:=(PU (by simp)).trans ha
 have hb:(ab x a).af=a:=aA x hab
 apply et
 ·rw[hb,aH x (by simp) ha]
 ·rw[aA x ha,hb]
 ·apply(cE ha (by rw[hb];simp)).mpr hr
end au
namespace au
open Set
def jy(x:au.{u})(a:rq.{u}):
  {y:au.{u}//∀z∈ai x,y<z}:=
 if ha:a=0 then
  ⟨x,fun _ hz↦(aY.mp hz).choose_spec.2.2⟩
 else
  let s:Se au.{u}:=insert x
   (PE (fun b:IR a↦(jy x b.1).1))
  let H:∀z∈s,∀w∈ai x,z<w:=by
   rintro z (rfl | ⟨b,rfl⟩) w hw
   ·exact(aY.mp hw).choose_spec.2.2
   ·exact(jy x b.1).2 w hw
  ⟨(RP (RR s (ai x)) H),fun _ hz↦bn hz⟩
termination_by a
decreasing_by all_goals exact b.2
def aL(x:au.{u})(a:rq.{u}):au.{u}:=
 (jy x a).1
@[simp]
lemma dV(x:au.{u}):aL x 0=x:=by
 unfold aL jy
 simp
lemma c5(x:au.{u})(a:rq.{u})
  {z:au.{u}}(hz:z∈ai x):aL x a<z:=
 (jy x a).2 z hz
lemma dR(x:au.{u}){a:rq.{u}}(ha:a≠0):
  aL x a=
   (RP (RR (insert x (PE (fun b:IR a↦aL x b.1))) (ai x)) (by
     rintro z (rfl | ⟨b,rfl⟩) w hw
     ·exact(aY.mp hw).choose_spec.2.2
     ·exact c5 x b.1 hw)):=by
 unfold aL
 rw[jy,Qr ha]
@[simp]
lemma p3(x:au.{u}):aL x 1=bs x:=by
 have hr:PE (fun b:IR (1:rq.{u})↦aL x b.1)={x}:=by
  ext z
  constructor
  ·rintro⟨b,rfl⟩
   have hb:b.1=0:=Order.lt_one_iff.mp b.2
   simp only[hb,dV,Qc]
  ·intro hz
   have uE:z=x:=Qc.mp hz
   subst z
   exact⟨⟨0,(show(0:rq.{u})<1 from Qy)⟩,dV x⟩
 rw[dR x one_ne_zero,qG]
 congr 1
 rw[hr,insert_eq_of_mem (QA x)]
lemma nX(x:au.{u})(a:rq.{u}):x≤aL x a:=by
 obtain rfl | ha:=PN a 0
 ·rw[dV]
 ·rw[dR x ha]
  exact(bC (mem_insert x _)).le
lemma cU(x:au.{u}):St (aL x):=by
 intro a b hab
 rw[dR x (ne_bot_of_gt hab)]
 exact bC (mem_insert_of_mem _ (mem_range_self (⟨a,hab⟩:IR b)))
lemma cz(x:au.{u})(a:rq.{u}):
  ab (aL x a) x.af=x:=by
 have ht:=bK
  (H:=aT x)
  (fun z hz↦((bb.mp hz).choose_spec.2.2).trans_le (nX x a))
  (fun _ hz↦c5 x a hz)
 simpa only[aX]using ht
lemma eO(x:au.{u}){a b:rq.{u}}
  (hab:a<b):ab (aL x b) (aL x a).af=
    aL x a:=by
 obtain rfl | ha:=PN a 0
 ·rw[dV]
  exact cz x b
 ·rw[dR x ha]
  apply bK
  ·rintro z (hz | ⟨c,rfl⟩)
   ·subst z
    exact(nX x a).trans_lt (cU x hab)
   ·exact cU x (c.2.trans hab)
  ·exact fun _ hz↦c5 x b hz
lemma fM(x:au.{u}):
  St (fun a:rq.{u}↦(aL x a).af):=by
 intro a b hab
 have hp:=eO x hab
 have AV:(aL x a).af≤(aL x b).af:=by
  rw[←hp]
  exact aE _ _
 apply AV.lt_of_ne
 intro he
 rw[he,a1]at hp
 exact(cU x hab).ne hp.symm
lemma dN(x:au.{u})(a:rq.{u}):
  (aL x a).af=RQ (x.af.val+a):=by
 induction a using Ordinal.lt_wf.induction with
 | h a ih=>
  obtain rfl | ha:=PN a 0
  ·simp only[dV,PH,RZ]
  ·apply PF
   ·rw[dR x ha]
    apply iU.trans
    apply max_le
    ·apply csSup_le'
     rintro _ ⟨z,(hz | ⟨b,rfl⟩),rfl⟩
     ·subst z
      have ht:=RQ.monotone
           (PV (Order.one_le_iff_ne_zero.mpr ha) x.af.val)
      simpa only[aa.rM,RZ]using ht
     ·change(aL x b.1).af+1≤_
      rw[ih b.1 b.2,←aa.rM]
      apply RQ.monotone
      rw[PG]
      exact PV (Qg.mpr b.2) _
    ·apply csSup_le'
     rintro _ ⟨z,hz,rfl⟩
     apply(Qg.mpr (ar hz)).trans
     exact RQ.monotone Qw
   ·apply RV.le_iff_le.mp
    rw[R0]
    apply(Ordinal.add_le_iff ha).mpr
    intro b hb
    have ht:=fM x hb
    change(aL x b).af<(aL x a).af at ht
    rw[ih b hb]at ht
    exact RV.strictMono ht
lemma nJ(x:au.{u}){a b:rq.{u}}
  (hb:b≤a):ab (aL x a)
    (RQ (x.af.val+b))=aL x b:=by
 rw[←dN x b]
 rcases hb.lt_or_eq with hb | hb
 ·exact eO x hb
 ·rw[hb,a1]
lemma g8(x:au.{u})(a:rq.{u})
  {b:aa.{u}}(hb:b≤x.af):
  ab (aL x a) b=ab x b:=by
 have hx:x.af≤(aL x a).af:=by
  have ht:=aE (aL x a) x.af
  rwa[cz]at ht
 have ht:=aH (aL x a) hb hx
 rw[cz]at ht
 exact ht.symm
lemma iY{x:au.{u}}{a:rq.{u}}
  {b:aa.{u}}(Ct:x.af≤b)(hb:b<(aL x a).af):
  ab (aL x a) b<aL x a:=by
 let c:rq.{u}:=b.val-x.af.val
 have hc:x.af.val+c=b.val:=
  QO (RV.monotone Ct)
 have Gr:c<a:=by
  have ht:=RV.strictMono hb
  rw[dN,R0,←hc]at ht
  exact(RG x.af.val).mp ht
 have ht:=nJ x Gr.le
 rw[hc,RZ]at ht
 rw[ht]
 exact cU x Gr
lemma eD(x:au.{u})(a:rq.{u}):
  ai (aL x a)=ai x:=by
 ext z
 constructor
 ·intro hz
  obtain⟨b,hb,he,hl⟩:=aY.mp hz
  rcases le_or_gt x.af b with Ct | M6
  ·have ht:=iY Ct hb
   rw[he]at ht
   exact Qm (ht.not_gt hl)
  ·apply aY.mpr
   refine⟨b,M6, ?_,(nX x a).trans_lt hl⟩
   rw[←g8 x a M6.le]
   exact he
 ·intro hz
  obtain⟨b,hb,he,_⟩:=aY.mp hz
  have hx:x.af≤(aL x a).af:=by
   have ht:=aE (aL x a) x.af
   rwa[cz]at ht
  apply aY.mpr
  refine⟨b,hb.trans_le hx, ?_,c5 x a hz⟩
  rw[g8 x a hb.le]
  exact he
lemma ig(x y:au.{u})(a:rq.{u}):
  aL x a=y↔y.af=RQ (x.af.val+a)∧
   ai y=ai x:=by
 constructor
 ·rintro rfl
  exact⟨dN x a,eD x a⟩
 ·rintro⟨hb,hR⟩
  apply g6
  ·exact(dN x a).trans hb.symm
  ·exact(eD x a).trans hR.symm
lemma td(x:au.{u}):
  ai (bs x)=ai x:=by
 simpa only[p3]using eD x 1
lemma g9 (x : au.{u}) :
  av (bs x)=insert x (av x):=by
 ext z
 constructor
 ·intro hz
  have qR:z.af≤x.af:=by
   have ht:=aD hz
   rw[eV]at ht
   exact Qi.mp ht
  have ED:=(ax.mp hz).1
  have sW:=(ax.mp hz).2
  rcases qR.lt_or_eq with qR | qR
  ·right
   apply ax.mpr
   constructor
   ·rw[←iI x qR.le]
    exact ED
   ·have hb:x.af≤(bs x).af:=by
          rw[eV]
          exact PU zero_le
    have ht:=(cD hb qR).mpr sW
    rwa[cn]at ht
  ·left
   rw[qR,cn]at ED
   exact ED.symm
 ·rintro(hz | hz)
  ·subst z
   exact ax.mpr ⟨cn x,iH x⟩
  ·apply ax.mpr
   constructor
   ·rw[iI x (aD hz).le]
    exact(ax.mp hz).1
   ·exact(ax.mp hz).2.trans (iH x)
lemma jl(x:au.{u}):
  St (fun a:rq.{u}↦aq (aL x a)):=by
 intro a b hab
 have hp:=eO x hab
 have hb:=fM x hab
 have hl:ab (aL x b) (aL x a).af<
   aL x b:=by
  rw[hp]
  exact cU x hab
 have ht:=bO (aL x b) hb hl
 simpa only[hp]using ht
lemma o3 (x : au.{u}) (a : rq.{u}) :
  aq (aL x a)=RQ ((aq x).val+a):=by
 induction a using Ordinal.lt_wf.induction with
 | h a ih=>
  obtain rfl | ha:=PN a 0
  ·simp only[dV,PH,RZ]
  ·apply PF
   ·apply (ct _ _).mpr
    intro c hc hl
    let z:au.{u}:=ab (aL x a) c
    have M7:z<aL x a:=hl
    have qR:z.af<(aL x a).af:=by
          rw[aA _ hc.le]
          exact hc
    rw[dR x ha]at M7 qR
    obtain⟨w,hw,Jp⟩:=jk M7 qR
    rcases hw with hw | ⟨b,rfl⟩
    ·subst w
     have ht:=d9 hc.le Jp (nX x a)
     apply ht.trans_lt
     have sw:(0:rq.{u})<a:=bot_lt_iff_ne_bot.mpr ha
     have vg:=RQ.strictMono (PW sw (aq x).val)
     simpa only[PH,RZ]using vg
    ·have ht:=d9 hc.le Jp
           (cU x b.2).le
     apply ht.trans_lt
     rw[ih b.1 b.2]
     exact RQ.strictMono (PW b.2 _)
   ·apply RV.le_iff_le.mp
    rw[R0]
    apply(Ordinal.add_le_iff ha).mpr
    intro b hb
    have ht:=jl x hb
    change aq (aL x b)<aq (aL x a)at ht
    rw[ih b hb]at ht
    exact RV.strictMono ht
end au
namespace au
open Set aj
lemma _root_.aj.da.xX{a b c:aj.{u}}
  [ak a][ak b][ak c](h:da b c)(hc:0≤c)(B8:c≤b)
  (hR:∀z∈(RS .right a),a+b<z):da (a+b) (a+c):=by
 constructor
 ·intro z hz
  rw[e4]at hz
  rcases hz with⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
  ·exact(P9 (ak.c1 hw) B8).not_ge
  ·have:=RT hw
   have LP:w<b:=by
    rw[←mk_lt_mk,Qp,mk_le_mk]
    exact h.1 w hw
   exact(PW LP a).not_ge
 ·intro z hz
  rw[e4]at hz
  rcases hz with⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
  ·exact((hR w hw).trans_le (PU hc)).not_ge
  ·have:=RT hw
   have Jn:b<w:=by
    rw[←mk_lt_mk,Qp,mk_le_mk]
    exact h.2 w hw
   exact(PW Jn a).not_ge
lemma lW{oJ pg pe oK:Se au.{u}}
  [Sm.{u} oJ][Sm.{u} pg][Sm.{u} pe][Sm.{u} oK]
  {y5:∀x∈oJ,∀y∈pg,x<y}{BF:∀x∈pe,∀y∈oK,x<y}:
  (RP (RR oJ pg) y5)+(RP (RR pe oK) BF)=
    (RP (RR ((· +(RP (RR pe oK) BF))'' oJ∪((RP (RR oJ pg) y5)+·)'' pe) ((· +(RP (RR pe oK) BF))'' pg∪((RP (RR oJ pg) y5)+·)'' oK)) (by
      rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
      ·exact Q9 (y5 x hx y hy) _
      ·exact QM (bC hx) (bn hy)
      ·exact QM (bn hy) (bC hx)
      ·exact PW (BF x hx y hy) _)):=by
 conv_lhs=>
  rw[dv,dv,←eL]
  simp only[aj.lW]
 apply gK.injective
 rw[pP,cO.oq,xf]
 have NO (a:aj.{u}):(fun z:au.{u}↦R7 (z.out+a))=
   (fun z↦gK z+R7 a):=by
  funext z
  exact(cO.eL z.out a).trans (Lt (· +R7 a) (uF z))
 have LD (a:aj.{u}):(fun z:au.{u}↦R7 (a+z.out))=
   (fun z↦R7 a+gK z):=by
  funext z
  exact(cO.eL a z.out).trans (Lt (R7 a+·) (uF z))
 simp only[Rb,QG]
 simp only[NO,LD]
 simp only[cO.oq,QG,uF,Dj,xf]
lemma fN (x y : au.{u}) :
  x+y=(RP (RR ((· +y)'' av x∪(x+·)'' av y) ((· +y)'' ai x∪(x+·)'' ai y)) (by
    rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ (⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
    all_goals
          have yZ:=(bb.mp ha).choose_spec.2.2
          have um:=(aY.mp hb).choose_spec.2.2
    ·exact Q9 (yZ.trans um) _
    ·exact QM yZ um
    ·exact QM um yZ
    ·exact PW (yZ.trans um) _)):=by
 simpa only[aX]using
  (lW (y5:=aT x)
    (BF:=aT y))
lemma eE{x y z:au.{u}}(hz:z∈av (x+y)):
  (∃a∈av x,z≤a+y)∨(∃b∈av y,z≤x+b):=by
 have sW:z<x+y:=(bb.mp hz).choose_spec.2.2
 have qR:z.af<(x+y).af:=aD hz
 rw[fN]at sW qR
 obtain⟨w,hw,Jp⟩:=jk sW qR
 rcases hw with⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
 ·exact PP ⟨a,ha,Jp⟩
 ·exact PX ⟨b,hb,Jp⟩
lemma bT{a b v:au.{u}}
  (hv:v∈ai (a+b)):
  (∃u∈ai a,u+b≤v)∨(∃u∈ai b,a+u≤v):=by
 have J2:a+b<v:=(al.mp hv).2
 have M8:=ar hv
 rw[fN]at J2 M8
 obtain⟨w,hw,E3⟩:=iX J2 M8
 rcases hw with⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
 ·exact PP ⟨u,hu,E3⟩
 ·exact PX ⟨u,hu,E3⟩
lemma n9 (x : au.{u}) (n : ℕ)
  {z:au.{u}}(hz:z∈av (((n+1:ℕ):au)*x)):
  ∃a∈av x,z≤(n:au)*x+a:=by
 induction n generalizing z with
 | zero=>
  simp only[PZ,Qj,PR]at hz
  exact⟨z,hz,by simp⟩
 | succ n ih=>
  have he:((n+2:ℕ):au)*x=((n+1:ℕ):au)*x+x:=by
   change(((n+1)+1:ℕ):au)*x=_
   rw[Qo (n+1) 1,Qj,P7,PR]
  change z∈av (((n+2:ℕ):au)*x)at hz
  rw[he]at hz
  rcases eE hz with⟨a,ha,Gq⟩ | ⟨a,ha,Gq⟩
  ·obtain⟨b,hb,hab⟩:=ih ha
   refine⟨b,hb,Gq.trans ?_⟩
   calc
    a+x≤((n:au)*x+b)+x:=QD hab x
    _ = ((n + 1 : ℕ) : au) * x + b := by
          rw[Qo,Qj,P7,PR,Ri]
  ·exact⟨a,ha,Gq⟩
lemma dS (x y : au.{u}) :
  aq (x+y)≤aq x+aq y:=by
 have B7:∀b:aa.{u},∀x y:au.{u},x.af+y.af=b→
   aq (x+y)≤aq x+aq y:=by
  intro b
  induction b using aa.lt_wf.induction with
  | h b ih=>
   intro x y hb
   apply(ct (x+y) _).mpr
   intro a ha hl
   have hz:ab (x+y) a∈av (x+y):=
    bb.mpr ⟨a,ha,rfl,hl⟩
   rcases eE hz with⟨u,hu,FB⟩ | ⟨v,hv,Eb⟩
   ·have NQ:u<x:=(bb.mp hu).choose_spec.2.2
    have NR:u.af+y.af<b:=by
          rw[←hb]
          exact P9 (aD hu) AE
    have hc:=d9 ha.le FB (QD NQ.le y)
    exact(hc.trans (ih _ NR u y rfl)).trans_lt
          (P9 (ba hu) AE)
   ·have LQ:v<y:=(bb.mp hv).choose_spec.2.2
    have EE:x.af+v.af<b:=by
          rw[←hb]
          exact QE AE (aD hv)
    have hc:=d9 ha.le Eb (PV LQ.le x)
    exact(hc.trans (ih _ EE x v rfl)).trans_lt
          (QE AE (ba hv))
 exact B7 _ x y rfl
lemma kz{a b c:au.{u}}
  (hp:ab b c.af=c)(hc:0≤c)(B8:c≤b)
  (hR:∀z∈ai a,a+b<z):
  ab (a+b) (a+c).af=a+c:=by
 have J3:=dv (s:=av a) (t:=ai a)
  (H:=aT a)
 generalize_proofs at J3
 rw[aX]at J3
 let A:aj.{u}:=(RP (RR (out '' av a) (out '' ai a)) (by first | trivial | assumption | aesop))
 have:ak A:=by assumption
 change a=mk A at J3
 have Jq:=dv (s:=av c) (t:=ai c)
  (H:=aT c)
 generalize_proofs at Jq
 rw[aX]at Jq
 let C:aj.{u}:=(RP (RR (out '' av c) (out '' ai c)) (by first | trivial | assumption | aesop))
 have:ak C:=by assumption
 change c=mk C at Jq
 have M9:c.af≤b.af:=by
  have ht:=aE b c.af
  rwa[hp]at ht
 have hf:da b.out C:=by
  constructor
  ·intro z hz
   change z∈(RS .left ((RP (RR (out '' av c) (out '' ai c)) (by first | trivial | assumption | aesop)):aj))at hz
   rw[bd]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have hzc:=(bb.mp hz).choose_spec.2.2
   have qR:z<b:=(cD M9
    (aD hz)).mp (by rwa[hp])
   rw[←mk_le_mk,out_eq,out_eq]
   exact qR.not_ge
  ·intro z hz
   change z∈(RS .right ((RP (RR (out '' av c) (out '' ai c)) (by first | trivial | assumption | aesop)):aj))at hz
   rw[a7]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have Lh:=(aY.mp hz).choose_spec.2.2
   have It:b<z:=(cE M9
    (ar hz)).mp (by rwa[hp])
   rw[←mk_le_mk,out_eq,out_eq]
   exact It.not_ge
 have J4:0≤C:=by
  rw[←mk_le_mk,ur,←Jq]
  exact hc
 have LR:C≤b.out:=by
  rw[←mk_le_mk,←Jq,out_eq]
  exact B8
 have NS:∀z∈(RS .right A),A+b.out<z:=by
  intro z hz
  change z∈(RS .right ((RP (RR (out '' av a) (out '' ai a)) (by first | trivial | assumption | aesop)):aj))at hz
  rw[a7]at hz
  obtain⟨z,hz,rfl⟩:=hz
  rw[←mk_lt_mk,eL,←J3,out_eq,out_eq]
  exact hR z hz
 have ht:=(hf.xX J4 LR NS).bV
 simpa only[eL,←J3,←Jq,out_eq]using ht
lemma iO(x y:au.{u})
  {a b:aa.{u}}(ha:a≤x.af)(hb:b≤y.af)
  (hs:ab x a+ab y b=x+y)
  (hc:aq (x+y)=aq x+aq y):
  ab x a=x∧ab y b=y:=by
 have z7:=a6 x ha
 have Cu:=a6 y hb
 have mh:aq x+aq y≤
   aq (ab x a)+aq (ab y b):=by
  rw[←hc,←hs]
  exact dS _ _
 have NU:aq (ab x a)=aq x:=by
  apply z7.antisymm
  by_contra h
  exact(P9 (PQ h) Cu).not_ge mh
 have NV:aq (ab y b)=aq y:=by
  apply Cu.antisymm
  by_contra h
  exact(QE z7 (PQ h)).not_ge mh
 have hx:x≤ab x a:=g7 x ha NU
 have hy:y≤ab y b:=g7 y hb NV
 have Cs:ab x a≤x:=by
  have h:=(PV hy (ab x a)).trans_eq hs
  simpa only[RF]using h
 have qb:ab y b≤y:=by
  have h:=(QD hx (ab y b)).trans_eq hs
  simpa only[Q1]using h
 exact⟨Cs.antisymm hx,qb.antisymm hy⟩
end au
namespace aj
lemma da.an{x y:aj.{u}}[ak x][ak y](h:da x y):
  da ((RO x)) ((RO y)):=by
 constructor
 ·rw[eB]
  constructor
  ·exact(ak.a4 x).not_ge
  ·intro r hr z hz
   have:=RT hz
   have sW:z<x:=by
    rw[←RU,Qp,RW]
    exact h.1 z hz
   exact(ak.fJ r sW).not_ge
 ·rw[fx]
  intro r hr z hz
  have:=RT hz
  have Ex:x<z:=by
   rw[←RU,Qp,RW]
   exact h.2 z hz
  exact(ak.eY hr Ex).not_ge
lemma da.Du{x y:aj.{u}}[ak x][ak y]
  (h:da x y)(oD:y<x)(n:ℕ):da ((RO x)) (n•(RO y)):=by
 cases n with
 | zero=>simp[da]
 | succ n=>
  constructor
  ·intro z hz
   rw[pM]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[du]at hz
   obtain rfl | ⟨r,hr,w,hw,rfl⟩:=hz
   ·rw[←RW]
    apply Qq
    simpa only[au.eL,au.rL,au.en,au.ur,
     PH,QR,Real.cp]using
     (au.eM (n:ℝ) (RU.mpr oD))
   ·have:=RT hw
    have FC:w<x:=by
     rw[←RU,Qp,RW]
     exact h.1 w hw
    have ht:=ak.dg (n:Do) r
     (t:=1) (by simp) oD FC
    rw[←RU]at ht
    rw[←RW]
    apply Qq
    simpa[au.eL,au.rL,au.gn,au.en,
     QR]using ht
  ·intro z hz
   rw[pM]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[de]at hz
   obtain⟨r,hr,w,hw,rfl⟩:=hz
   have:=RT hw
   have NW:x<w:=by
    rw[←RU,Qp,RW]
    exact h.2 w hw
   have ht:R8 ((RO x))<R8 (n•(RO y)+r*(RO w)):=by
    rw[au.eL,au.rL]
    apply(RU.mpr (ak.eY hr NW)).trans_le
    exact Rv (nsmul_nonneg (by simp) _)
   rw[←RW]
   exact ht.not_ge
end aj
namespace au
open Set aj
lemma cH{x z:au.{u}}
  (hz:z∈ai ((RO x)))(n:ℕ):(n:au)*(RO x)<z:=by
 have qR:=ar hz
 have sW:(RO x)<z:=(aY.mp hz).choose_spec.2.2
 have hn:¬da z.out ((RO x.out)):=by
  intro h
  have hb:=h.dX
  exact qR.not_ge (by simpa only[en,out_eq]using hb)
 rw[kZ]at hn
 rcases hn with⟨v,hv,Eb⟩ | ⟨v,hv,FD⟩
 ·have:=RT hv
  have ht:=mk_lt_mk.mpr (Eb.trans_lt (ak.c1 hv))
  have vg:z<(RO x):=by simpa only[en,out_eq]using ht
  exact Qm (sW.not_gt vg)
 ·rw[de]at hv
  obtain⟨r,hr,w,hw,rfl⟩:=hv
  have:=RT hw
  have ht:=ak.lz (n:Do) hr (ak.cF hw)
  have hs:=mk_lt_mk.mpr (ht.trans_le FD)
  simpa[gn,en,out_eq]using hs
lemma cK(x:au.{u})(n:ℕ):
  ai (((n+1:ℕ):au)*(RO x))=ai ((RO x)):=by
 have he:=dv (s:=av ((RO x))) (t:=ai ((RO x)))
  (H:=aT ((RO x)))
 generalize_proofs ng at he
 rw[aX]at he
 let g:aj.{u}:=(RP (RR (out '' av ((RO x))) (out '' ai ((RO x)))) (by first | trivial | assumption | aesop))
 have:ak g:=by assumption
 change(RO x)=mk g at he
 have mh:mk ((n+1)•g)=((n+1:ℕ):au)*(RO x):=by
  rw[rL,←he,QR]
 ext z
 constructor
 ·intro hz
  have qR:=ar hz
  have sW:=(aY.mp hz).choose_spec.2.2
  have hn:¬da z.out ((n+1)•g):=by
   intro h
   have hb:=h.dX
   exact qR.not_ge (by simpa only[mh,out_eq]using hb)
  rw[kZ]at hn
  rcases hn with⟨v,hv,Eb⟩ | ⟨v,hv,FD⟩
  ·have:=RT hv
   have ht:=mk_lt_mk.mpr (Eb.trans_lt (ak.c1 hv))
   have vg:z<((n+1:ℕ):au)*(RO x):=by
    simpa only[mh,out_eq]using ht
   exact Qm (sW.not_gt vg)
  ·rw[pM]at hv
   obtain⟨v,hv,rfl⟩:=hv
   change v∈(RS .right ((RP (RR (out '' av ((RO x))) (out '' ai ((RO x)))) (by first | trivial | assumption | aesop)):aj))at hv
   rw[a7]at hv
   obtain⟨b,hb,rfl⟩:=hv
   have AV:(n:au)*(RO x)+b≤z:=by
    have ht:=mk_le_mk.mpr FD
    simpa only[eL,rL,←he,out_eq,QR]using ht
   have It:b≤z:=(Rv
    (mul_nonneg (Nat.cast_nonneg n) (b0 x))).trans AV
   have gW:=cH hb (n+1)
   have ED:=(al.mp hz).1
   have LS:ab b z.af=z:=by
    have ht:=bB qR.le gW.le (by rwa[ED])
    exact ht.trans ED
   apply al.mpr
   exact⟨dH (al.mp hb).1 LS,
    ((al.mp hb).2).trans_le It⟩
 ·intro hz
  have gW:=cH hz (n+1)
  have EG:(RO x)≤((n+1:ℕ):au)*(RO x):=by
   have ht:(RO x)≤(n:au)*(RO x)+(RO x):=
    Rv (mul_nonneg (Nat.cast_nonneg n) (b0 x))
   simpa only[Qo,Qj,P7,PR]using ht
  have ED:=(al.mp hz).1
  have ht:=bB
   (ar hz).le EG (by rw[ED];exact gW.le)
  exact al.mpr ⟨ht.trans ED,gW⟩
lemma bt{x z:au.{u}}
  (hz:z∈av ((RO x))):z=0∨
    ∃v∈av x,∃n:ℕ,z≤(n:au)*(RO v):=by
 have he:=dv (s:=av x) (t:=ai x)
  (H:=aT x)
 generalize_proofs at he
 rw[aX]at he
 let g:aj.{u}:=(RP (RR (out '' av x) (out '' ai x)) (by first | trivial | assumption | aesop))
 have:ak g:=by assumption
 change x=mk g at he
 have J5:mk ((RO g))=(RO x):=by rw[en,←he]
 have qR:=aD hz
 have sW:=(bb.mp hz).choose_spec.2.2
 have hn:¬da z.out ((RO g)):=by
  intro h
  have hb:=h.dX
  exact qR.not_ge (by simpa only[J5,out_eq]using hb)
 rw[kZ]at hn
 rcases hn with⟨v,hv,Eb⟩ | ⟨v,hv,FD⟩
 ·rw[du]at hv
  rcases hv with hv | ⟨r,hr,w,hw,rfl⟩
  ·obtain rfl:=Qc.mp hv
   have ht:z≤0:=by simpa only[out_eq,ur]using mk_le_mk.mpr Eb
   exact PP (ht.antisymm (bh (a4 x) hz))
  ·change w∈(RS .left ((RP (RR (out '' av x) (out '' ai x)) (by first | trivial | assumption | aesop)):aj))at hw
   rw[bd]at hw
   obtain⟨v,hv,rfl⟩:=hw
   obtain⟨n,hn⟩:=exists_nat_gt r
   have LU:(r:au.{u})≤(n:au):=by
    exact_mod_cast Dyadic.Dm hn.le
   have AV:z≤(r:au)*(RO v):=by
    simpa only[gn,en,cx,out_eq]using mk_le_mk.mpr Eb
   exact PX ⟨v,hv,n,AV.trans (Qu LU (b0 v))⟩
 ·have:=RT hv
  have ht:=mk_lt_mk.mpr ((ak.cF hv).trans_le FD)
  have vg:(RO x)<z:=by simpa only[J5,out_eq]using ht
  exact Qm (sW.not_gt vg)
lemma oa{s t:Se au.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀a∈s,∀b∈t,a<b}{x:au.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z):
  ab ((RO x)) ((RO ((RP (RR s t) H)))).af=(RO ((RP (RR s t) H))):=by
 rw[dv]
 generalize_proofs hn
 have hf:da x.out (RP (RR (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  constructor
  ·intro z hz
   rw[bd]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←mk_le_mk,out_eq,out_eq]
   exact(hL z hz).not_ge
  ·intro z hz
   rw[a7]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←mk_le_mk,out_eq,out_eq]
   exact(hR z hz).not_ge
 have ht:=hf.an.bV
 simpa only[en,out_eq]using ht
lemma jW{s t:Se au.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀a∈s,∀b∈t,a<b}{x:au.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z)(hx:((RP (RR s t) H))<x)(n:ℕ):
  ab ((RO x)) ((n:au)*(RO ((RP (RR s t) H)))).af=
   (n:au)*(RO ((RP (RR s t) H))):=by
 rw[dv]at hx⊢
 generalize_proofs hn at hx⊢
 have hf:da x.out (RP (RR (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  constructor
  ·intro z hz
   rw[bd]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←mk_le_mk,out_eq,out_eq]
   exact(hL z hz).not_ge
  ·intro z hz
   rw[a7]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←mk_le_mk,out_eq,out_eq]
   exact(hR z hz).not_ge
 have Cs:(RP (RR (out '' s) (out '' t)) (by first | trivial | assumption | aesop))<x.out:=by
  rw[←mk_lt_mk,out_eq]
  exact hx
 have ht:=(hf.Du Cs n).bV
 simpa only[rL,en,out_eq,QR]using ht
lemma ed(x:au.{u})
  (a:aa.{u})(ha:ab x a<x)(n:ℕ):
  ab ((RO x)) ((n:au)*(RO (ab x a))).af=
   (n:au)*(RO (ab x a)):=by
 rw[fk x a]at ha⊢
 exact jW
  (s:={z:au | z.af<a∧z<x})
  (t:={z:au | z.af<a∧x<z})
  (H:=fun _ hz _ hw↦hz.2.trans hw.2)
  (fun _ hz↦hz.2) (fun _ hz↦hz.2) ha n
lemma la(x:au.{u})(a:aa.{u}):
  ab ((RO x)) ((RO (ab x a))).af=
   (RO (ab x a)):=by
 rw[fk x a]
 exact oa (fun _ hz↦hz.2) (fun _ hz↦hz.2)
end au
namespace au
open Set
lemma eF{H x t:au.{u}}(hx:0<x)
  (hR:∀z∈av x,ai (H+z)=ai H)
  (hP:∀y∈av x,
    ab t (H+y).af=H+y)
  (hB:∀y∈av x,H+y≤t)
  (hG:∀y∈av x,∀p∈av H,p+y≤H)
  {y:au.{u}}(hy:y∈av x):
  (H+y).af=RQ (H.af.val+(aq y).val):=by
 have NX {z w:au.{u}} (hz:z∈av x) (hw:w∈av z):
   H+w∈av (H+z):=by
  have FC:=aP (ax.mp hz).1 hw
  have hp:=hP w FC
  have LP:(H+w).af≤t.af:=by
   have ht:=aE t (H+w).af
   rwa[hp]at ht
  have Bf:H+w<H+z:=PW (ax.mp hw).2 H
  have sW:H+z≤t:=hB z hz
  have ht:=bQ LP (by rw[hp];exact Bf.le) sW
  exact ax.mpr ⟨ht.trans hp,Bf⟩
 have B7:∀o:aa.{u},∀z:au.{u},
   z∈av x→z.af=o→
   (H+z).af=RQ (H.af.val+(aq z).val):=by
  intro o
  induction o using aa.lt_wf.induction with
  | h o ih=>
   intro z hz Na
   obtain rfl | Iu:=PN z 0
   ·simp only[PH,ky,aa.ia,RZ]
   have vn:0<z:=Qn (bh hx hz) Iu.symm
   have Hw:0<aq z:=by
    simpa only[ky]using
     ba (bw vn)
   have GN:(0:rq.{u})<(aq z).val:=by
    simpa only[aa.ia]using RV.strictMono Hw
   apply PF
   ·apply(f7 _ _).mpr
    constructor
    ·intro p hp
     rcases eE hp with⟨q,hq,Jr⟩ | ⟨w,hw,BS⟩
     ·have J6:=cI hp (Jr.trans (hG z hz q hq))
       (PU vn.le)
      have ht:=RQ.strictMono (PW GN H.af.val)
      have vg:H.af<RQ (H.af.val+(aq z).val):=by
       simpa only[PH,RZ]using ht
      exact J6.trans_lt vg
     ·have FC:=aP
       (ax.mp hz).1 hw
      have hi:=ih w.af ((aD hw).trans_eq Na)
       w FC rfl
      have J6:=cI hp BS
       (PV (ax.mp hw).2.le H)
      apply J6.trans_lt
      rw[hi]
      exact RQ.strictMono (PW
       (RV.strictMono (ba hw)) _)
    ·intro p hp
     rw[hR z hz]at hp
     apply(ar hp).trans_le
     exact RQ.monotone Qw
   ·apply RV.le_iff_le.mp
    rw[R0]
    apply(Ordinal.add_le_iff GN.ne').mpr
    intro d hd
    have Dp:RQ d<aq z:=RQ.lt_iff_lt.mpr hd
    obtain⟨w,hw,NY⟩:=bo Dp
    have FC:=aP
     (ax.mp hz).1 hw
    have hi:=ih w.af ((aD hw).trans_eq Na) w FC rfl
    have sO:=aD (NX hz hw)
    rw[hi]at sO
    have Nb:d≤(aq w).val:=by
     simpa only[R0]using RV.monotone NY
    have ht:=RV.strictMono sO
    exact(PV Nb H.af.val).trans_lt (by
     simpa only[R0]using ht)
 exact B7 y.af y hy rfl
lemma kA{H x t:au.{u}}(hx:0<x)
  (hR:ai t=ai H)
  (hP:∀y∈av x,
    ab t (H+y).af=H+y)
  (hB:∀y∈av x,H+y≤t)
  (hG:∀y∈av x,∀p∈av H,p+y≤H)
  {y:au.{u}}(hy:y∈av x):
  (H+y).af=RQ (H.af.val+(aq y).val):=by
 have h0:ab t H.af=H:=by
  simpa only[PH]using hP 0 (bw hx)
 have NZ:H.af≤t.af:=by
  have ht:=aE t H.af
  rwa[h0]at ht
 have hH (z:au.{u}) (hz:z∈av x):
   ab (H+z) H.af=H:=by
  have hHz:H≤H+z:=PU (bh hx hz)
  have sW:H+z≤t:=hB z hz
  have ht:=bQ NZ (by rwa[h0]) sW
  exact ht.trans h0
 have N0 (z:au.{u}) (hz:z∈av x):
   ai (H+z)=ai H:=by
  apply SS
  ·have ht:=ay (hP z hz)
   simpa only[hR]using ht
  ·exact ay (hH z hz)
 exact eF hx N0 hP hB hG hy
lemma rv{H x:au.{u}}(hx:0<x)
  (hR:ai (H+x)=ai H)
  (hP:∀y∈av x,
    ab (H+x) (H+y).af=H+y)
  (hG:∀y∈av x,∀p∈av H,p+y≤H)
  {y:au.{u}}(hy:y∈av x):
  (H+y).af=RQ (H.af.val+(aq y).val):=
 kA hx hR hP
  (fun _ hy↦PV (ax.mp hy).2.le H) hG hy
end au
namespace ah
lemma ma(x:ah.{u})(i:rq.{u}):
  au.ab x.aM (x.a3 i).aM.af=
   (x.a3 i).aM:=by
 have h:=(iB x i).bV
 simpa only[AF,←qf]using h
lemma dc(x:ah.{u})(s:au.{u}):
  au.ab x.aM (x.cb s).aM.af=
   (x.cb s).aM:=by
 obtain⟨i,hi⟩:=jU x s
 rw[←hi]
 exact ma x i
end ah
namespace au
open aj Set
lemma J7{x r:au}:x-r<x+r↔0<r:=by
 simp[PG,QT]
def vo(x r:au):au:=
 if hr:0<r then(RP (RR {x-r} {x+r}) (by simpa[J7]))else x
lemma uX{x r:au}(hr:0<r):x.vo r=(RP (RR {x-r} {x+r}) (by simpa[J7])):=
 Qe hr
lemma zX{x r:au}(hr:r≤0):x.vo r=x:=
 Qr hr.not_gt
lemma zY{x r:aj}(hr:0<r)[x.ak][r.ak]:
  (mk x).vo (mk r)=@mk (RP (RR {x-r} {x+r}) ⟨⟩)
    (.mk (by simpa[←RU,J7]) (by simp[ak.add,ak.sub])):=by
 rw[uX hr,oq]
 congr<;>aesop
lemma yN{x y r:au}(h:y∈Ioo (x-r) (x+r)):
  (x.vo r).af≤y.af:=by
 have hr:0<r:=J7.1 (nonempty_Ioo.1 ⟨y,h⟩)
 cases h
 rw[uX hr]
 apply cq<;>simp_all
lemma p4{x y r:au}
  (h:y∈Ioo (x-r) (x+r))(hz:∀z,z∈Ioo (x-r) (x+r)→y.af≤z.af):
  x.vo r=y:=by
 have hr:0<r:=J7.1 (nonempty_Ioo.1 ⟨y,h⟩)
 cases h with | intro hl
 rw[uX hr]
 apply j6
 ·simpa using hl
 ·simpa
 ·simpa using hz
lemma zZ{x y r:au}(hx:x.vo r=x)(hy:y.vo r=y):
  (x+y).vo r=x+y:=by
 obtain h | h:=le_or_gt r 0
 ·rw[zX h]
 cases x using au.ind with | mk x
 cases y using au.ind with | mk y
 cases r using au.ind with | mk r
 conv_rhs=>rw[←hx,←hy]
 simp only[←eL,zY h]at*
 generalize_proofs at hx hy
 simp only[aj.lW,oq,image_singleton,union_singleton,
  range_singleton,range_insert]
 dsimp
 congr<;>rw[hx,hy]<;>grind
end au
namespace au
open ArchimedeanClass Order Set ah
namespace aO
variable{x y:au}(h:x.support⊆If y.wlog)
def yO(x y:au)(h:x.support⊆If y.wlog):aO (x+y) where
 cj:=x.aV
 cd {j} hj:=by
  rw[←e9,bI]
  obtain rfl | qb:=PN y 0
  ·simp
  rw[add_sub_right_comm,tJ]
  nth_rw 1 [←bI x]
  rw[mX,←oV,e9,D9 hj,←mX,
   ←fy qb (fi _),g4]
  apply h
  rw[←gM]
  exact(x.aV.f3 ⟨j,hj⟩).2
@[simp]
lemma te:(yO x y h).cj=x.aV:=
 (rfl)
lemma o4:(yO x y h).aG=x.aG:=by
 rw[dD,te,rb]
lemma tW{x y:au}
  (h:x.support⊆If y.wlog):
  (⊤:aO (x+y)).a3 x.aG=yO x y h:=
 by
  rw[←o4 h]
  exact aO.dk (y:=yO x y h) le_top
@[simp]
lemma uY{x y:au}(h:x.support⊆If y.wlog):
  (succ (yO x y h)).cj.lA x.aG=y.a8:=by
 rw[←o4 h,zj,te,
  bI,add_sub_cancel_left]
end aO
lemma gO{x y:au}
  (hx:x.support⊆If y.wlog):(x+y).aV.a3 x.aG=x:=by
 have h:=Lt aO.cj (aO.tW hx)
 have h':=Lt ah.aM h
 simpa using h'
lemma tX{x y:au}
  (hx:x.support⊆If y.wlog):x.aG≤(x+y).aG:=by
 conv_lhs=>rw[←gO hx]
 simp
open aO in
lemma kB{x y:au}
  (hx:x.support⊆If y.wlog)(hy:y≠0):x.aG<(x+y).aG:=by
 apply(tX hx).lt_of_ne
 rw[←aO.o4 hx,←aO.AJ]
 rw[ne_eq,AG]
 apply_fun cj
 simpa
lemma m9{x y:au}
  (hx:x.support⊆If y.wlog)(hy:y≠0):
  (x+y).aV.lA x.aG=y.a8:=by
 have hl:=kB hx hy
 have LV:x.aG<(⊤:aO (x+y)).aG:=by
  simpa using hl
 have na:aO.yO x y hx<(⊤:aO (x+y)):=by
  rw[←aO.iN,aO.o4,
   aO.AJ]
  exact hl
 have hs:x.aG<(succ (aO.yO x y hx)).aG:=by
  rw[←aO.o4 hx]
  exact lt_succ_of_not_isMax na.not_isMax
 calc
  (x+y).aV.lA x.aG=
    (⊤:aO (x+y)).cj.lA x.aG:=
    Lt (fun q:ah↦q.lA x.aG)
     (aO.wt (x+y)).symm
  _=(succ (aO.yO x y hx)).cj.lA x.aG:=
   aO.AH LV hs
  _=y.a8:=aO.uY hx
lemma nK{x y:au}
  (hx:x.support⊆If y.wlog)(hy:y≠0):
  ↑((x + y).aV.f3 ⟨x.aG, by
    simpa using kB hx hy⟩)=y.wlog:=by
 refine(ah.wG _).symm.trans ?_
 rw[m9 hx hy,pT]
open aO in
lemma rd{x y i:au}
  (hx:x.support⊆If i)(hy:y≤ᵥ (RO i)):(x+y).aF i=x:=by
 obtain rfl | qb:=PN y 0
 ·rw[PH]
  exact fE hx
 have LW:y.wlog≤ i:=by
  simpa using nk qb hy
 have Cs:x.support⊆If y.wlog:=hx.trans (by simpa)
 have hl:=kB Cs qb
 have Ar:x.aG<(x+y).aV.aG:=by
  simpa using hl
 conv_rhs=>rw[←gO Cs]
 rw[di Ar]
 rw[ah.jx]
 rw[bI]
 let e:au:=↑((x+y).aV.f3 ⟨x.aG,Ar⟩)
 have he:e=y.wlog:=by
  exact nK Cs qb
 apply(kv (he.le.trans LW) _).symm
 intro k N1 Iq
 apply dZ.mp
 intro hk
 have GO:k∈((x+y).aF e).support:=by
  rw[dU]
  exact⟨hk,N1⟩
 have Dv:(x+y).aF e=x:=by
  nth_rw 1 [←bI (x+y)]
  rw[←ah.jx,←di Ar,
   gO Cs]
 have N2:k∈x.support:=by
  rwa[Dv]at GO
 exact(not_lt_of_ge Iq) (hx N2)
lemma rf{x y i:au}
  (hx:x.support⊆If i)(hy:y≤ᵥ (RO i)):
  (x+y).coeff i=stdPart (y/(RO i)):=by
 obtain rfl | qb:=PN y 0
 ·simp only[PH,zero_div,stdPart_zero]
  apply dZ.mp
  intro hi
  exact(Ql i) (hx hi)
 have J8:y.wlog≤ i:=by
  simpa using nk qb hy
 obtain E4 | sO:=J8.eq_or_lt
 ·subst i
  have J9:=nK hx qb
  rw[←cY,←J9,ah.Bn,
   ←ah.sM,
   m9 hx qb,s8,bf,
   J9]
 ·have Ka:x.support⊆If y.wlog:=fun _ hk↦sO.trans (hx hk)
  have Dv:(x+y).aF y.wlog=x:=
   rd Ka (dC qb).symm.1
  have p5:(x+y).coeff i=0:=by
   apply dZ.mp
   intro hi
   have Ec:i∈((x+y).aF y.wlog).support:=by
    rw[dU]
    exact⟨hi,sO⟩
   rw[Dv]at Ec
   exact(Ql i) (hx Ec)
  rw[p5]
  symm
  rw[stdPart_eq_zero]
  apply ne_of_gt
  rw[Q2,RJ]
  left
  apply mX.mp
  rw[←fy qb (fi _),g4]
  exact sO
lemma iZ (x i : au) : x - x.aF i ≤ᵥ (RO i) := by
 let s:=x.aV
 obtain⟨j,hj⟩:=ah.jU s i
 have Nc:s.aM=x:=by
  simp[s]
 have Ed:(s.cb i).aM=x.aF i:=by
  rw[ah.jx,Nc]
 have CQ:(x-x.aF i).a8=s.lA j:=by
  calc
   (x-x.aF i).a8=
          (s.aM-(s.a3 j).aM).a8:=by
     rw[Nc,hj,Ed]
   _=s.lA j:=ah.e9
 obtain wv | wv:=lt_or_ge j s.aG
 ·have Iv:↑(s.f3 ⟨j,wv⟩)≤ i:=by
   by_contra AV
   have Kb:i<↑(s.f3 ⟨j,wv⟩):=PQ AV
   have FE:↑(s.f3 ⟨j,wv⟩)∈(s.cb i).support:=by
    rw[ah.dU]
    exact⟨(s.f3 ⟨j,wv⟩).2,Kb⟩
   rw[←hj,ah.tL,Qe wv]at FE
   have Iw:↑(s.f3 ⟨j,wv⟩)<↑(s.f3 ⟨j,wv⟩):=by
    simpa using FE.2
   exact(Ql _) Iw
  have Ix:x-x.aF i≠0:=by
   intro Bs
   have GQ:s.lA j≠0:=by
    rw[ne_eq,ah.rt,not_le]
    exact wv
   apply GQ
   rw[←CQ,Bs,tI]
  rw[←mY Ix (fi _),g4,
   ←pT,CQ,ah.wG wv]
  exact Iv
 ·have Bs:x-x.aF i=0:=by
   rw[←q9,CQ,ah.n5 wv]
  simp[Bs]
lemma tY{x i:au}:
  x.coeff i=stdPart ((x-x.aF i)/(RO i)):=by
 conv_lhs=>rw[←add_sub_cancel (x.aF i) x]
 apply rf
 ·simp
 ·exact iZ x i
lemma r4{x y:au}(hx:x.vo y=x)(hy:0<y):
  x.support⊆H3 y.wlog:=by
 intro z x3
 rw[mem_Ici]
 contrapose! x3
 intro hz
 have uE:z∈x.aV.support:=by
  simpa using hz
 obtain⟨i,rfl⟩:=ah.gg uE
 have H:PK y< .mk (x-x.aV.a3 i):=by
  nth_rw 1 [←bI x]
  conv_rhs=>rw[←oV,ah.e9,
   ah.D9 i.2]
  rw[←mX,←fy (by simp) hy.ne']
  simpa
 refine(@yN x (x.aV.a3 i) y ⟨?_, ?_⟩).not_gt ?_
 ·rw[sub_lt_comm]
  exact Rs H hy.le
 ·rw[←Rt]
  apply Rs _ hy.le
  rwa[mk_sub_comm]
 ·apply(ah.qE i.2).trans_eq
  simp[hx]
lemma ph{x y:au}(h:x.vo ((RO y))=x):
  x.support⊆H3 y:=by
 simpa using r4 h
lemma r5{x y:au}
  (hx:x.support⊆If y.wlog)(hy:0<y):x.vo y=x:=by
 apply p4
 ·simpa
 ·intro w hw
  convert ah.yG w.aV y.wlog
  ·symm
   rw[ah.jx,bI]
   calc
    w.aF y.wlog=(x+(w-x)).aF y.wlog:=by
     congr 2
     abel
    _=x:=rd hx<| by
     have Iy: |w-x| <y:=by
      rw[abs_lt]
      constructor<;>linarith[hw.1,hw.2]
     apply ValuativeRel.vle_trans _ (dC hy.ne').symm.1
     rw[wF]
     exact ArchimedeanClass.mk_le_mk_of_abs (by simpa[Qt hy]using Iy.le)
  ·exact(bI w).symm
lemma pj{x y:au}(hx:x.support⊆If y):
  x.vo ((RO y))=x:=
 r5 (by simpa) (by simp)
lemma uZ{x y z:au}
  (hx:x.support⊆If z)(hy:y.support⊆If z):(x+y).support⊆If z:=by
 have H:∀a∈({z}:Se au),∀b∈x.support∪y.support,a<b:=by
  rintro _ rfl b (h | h)
  exacts [hx h,hy h]
 apply(ph (y:=(RP (RR {z} (x.support∪y.support)) H)) _).trans
 ·exact fun _ h↦Rj (bC (QA z)) (Set.mem_Ici.1 h)
 ·apply zZ
  all_goals
   refine pj fun w hw↦ ?_
   first | exact bn (H:=H) (.inl hw) | exact bn (H:=H) (.inr hw)
@[simp]
lemma iP(x y:au):
  (x+y).aV=x.aV+y.aV:=by
 apply ah.ext;ext i
 rw[cY,ah.fj]
 trans ((x.aF i+y.aF i)+
   ((x-x.aF i)+(y-y.aF i))).coeff i
 ·abel_nf
 ·rw[rf,add_div,stdPart_add]
  ·rw[cY x,cY y,tY,
    tY]
  ·rw[Q2]
   obtain E4 | sO:=(wF.mp (iZ x i)).eq_or_lt
   ·rw[E4]
    exact LinearOrderedAddCommGroupWithTop.sub_self_nonneg
   ·exact(RJ.mpr (PP sO)).le
  ·rw[Q2]
   obtain E4 | sO:=(wF.mp (iZ y i)).eq_or_lt
   ·rw[E4]
    exact LinearOrderedAddCommGroupWithTop.sub_self_nonneg
   ·exact(RJ.mpr (PP sO)).le
  ·apply uZ<;>simp
  ·apply ValuativeRel.vle_add<;>exact iZ _ _
@[simp]
lemma rG(x y:au):(x+y).coeff=x.coeff+y.coeff:=by
 rw[←cY,iP,
  ah.rG,cY,cY]
lemma eC{x y:au}:
  (x+y).support⊆x.support∪y.support:=by
 intro i hi
 have uK:i∈(x.aV+y.aV).support:=by
  rw[←iP]
  simpa only[gM]using hi
 have GR:=ah.eC uK
 simpa only[gM]using GR
def qH:au≃+o ah where
 toEquiv:=qF.toEquiv
 map_add':=iP
 map_le_map_iff':=o0
@[simp]
lemma zk(x:au):(-x).aV=-x.aV:=by
 apply eq_neg_of_add_eq_zero_left
 rw[←iP,neg_add_cancel,yJ]
@[simp]
lemma zb(x:au):(-x).coeff=-x.coeff:=by
 rw[←cY,zk,
  ah.zb,cY]
@[simp]
lemma _root_.ah.e8(x y:ah):
  (x+y).aM=x.aM+y.aM:=
 qH.symm.map_add x y
end au
namespace au
open Set
lemma dc(x s:au.{u}):
  ab x (x.aF s).af=x.aF s:=by
 simpa only[ah.jx,bI]using
  ah.dc x.aV s
lemma mb(x s:au.{u}):
  (x.aF s).af≤x.af:=by
 rw[←dc x s]
 exact aE x _
@[simp]
lemma ov(x y s:au.{u}):
  (x+y).aF s=x.aF s+y.aF s:=by
 apply tV.mp
 simp only[k9,iP,ah.ov]
lemma oG(x y s:au.{u})
  (hs:(x+y).aF s=x+y)
  (hc:aq (x+y)=aq x+aq y):
  x.aF s=x∧y.aF s=y:=by
 have mh:ab x (x.aF s).af+
   ab y (y.aF s).af=x+y:=by
  rw[dc,dc,←ov,hs]
 simpa only[dc]using
  iO x y
   (mb x s) (mb y s) mh hc
lemma mH(x y s:au.{u})
  (hs:(x+y).support⊆If s)
  (hc:aq (x+y)=aq x+aq y):
  x.support⊆If s∧y.support⊆If s:=by
 obtain⟨hx,hy⟩:=oG x y s (fE hs) hc
 exact⟨iC.mp hx,iC.mp hy⟩
lemma mI(x y s:au.{u})
  (hs:(x+y).support⊆H3 s)
  (hc:aq (x+y)=aq x+aq y):
  x.support⊆H3 s∧y.support⊆H3 s:=by
 have h (j:au.{u}) (hj:j<s):
   x.support⊆If j∧y.support⊆If j:=
  mH x y j
   (fun _ hk↦hj.trans_le (hs hk)) hc
 constructor
 ·intro j hj
  by_contra hn
  have Kc:j<s:=PQ hn
  exact(Ql j) ((h j Kc).1 hj)
 ·intro j hj
  by_contra hn
  have Kc:j<s:=PQ hn
  exact(Ql j) ((h j Kc).2 hj)
end au
namespace au
open Set
lemma aO.bV{x:au.{u}}(y:aO x):
  ab x y.cj.aM.af=y.cj.aM:=by
 obtain⟨s,hs⟩:=y.zW
 rw[←hs]
 exact dc x s
lemma bG{x y:au.{u}}
  (hs:x.support⊆If y.wlog):
  ab (x+y) x.af=x:=by
 simpa only[aO.te,bI]using
  (aO.yO x y hs).bV
lemma lB{x p:au.{u}}
  (hp:p.af<x.af):∃s∈x.support,s≤(p-x).wlog:=by
 by_contra hn
 push Not at hn
 have kL:ab p x.af=x:=by
  have hs:x.support⊆If (p-x).wlog:=fun s hs↦hn s hs
  simpa only[←QY,add_sub_cancel_left]using
   bG hs
 have hb:x.af≤p.af:=by
  rw[←kL]
  exact aE p _
 exact hp.not_ge hb
lemma mJ{x p s:au.{u}}
  (hs:x.support⊆H3 s)(hp:p.af<x.af):
  s≤(p-x).wlog:=by
 by_contra hn
 have hg:(p-x).wlog<s:=PQ hn
 have kL:ab p x.af=x:=by
  have hh:x.support⊆If (p-x).wlog:=fun j hj↦hg.trans_le (hs hj)
  simpa only[←QY,add_sub_cancel_left]using
   bG hh
 have hb:x.af≤p.af:=by
  rw[←kL]
  exact aE p _
 exact hp.not_ge hb
lemma rx{x p s w:au.{u}}
  (hs:x.support⊆H3 s)(hp:p.af<x.af)(hw:w<s):
  (RO w)<ᵥ p-x:=by
 have oI:p-x≠0:=by
  intro h
  have hh:=Lt af (sub_eq_zero.mp h)
  exact hp.ne hh
 rw[←fy (fi _) oI,g4]
 exact hw.trans_le (mJ hs hp)
lemma fO{x p s w:au.{u}}
  (hs:x.support⊆H3 s)(hp:p.af<x.af)(hw:w<s)(n:ℕ):
  n*(RO w)< |p-x| :=by
 have h:=(ArchimedeanClass.mk_lt_mk.mp
  (mX.mp (rx hs hp hw))) n
 simpa only[Ax,QR]using h
end au
namespace au
open Set
lemma lb{H x y p:au.{u}}
  (hH:H.support⊆H3 x)(hy:y∈av ((RO x)))(hp:p∈av H):
  p+y<H:=by
 rcases bt hy with N3 | ⟨v,hv,n,N4⟩
 ·rw[N3,PH]
  exact(ax.mp hp).2
 ·have ht:=fO hH
   (aD hp) (ax.mp hv).2 n
  have sO:(n:au)*(RO v)<H-p:=by
   simpa only[abs_of_neg (sub_neg.mpr (ax.mp hp).2),neg_sub]using ht
  have mh:p+(n:au)*(RO v)<H:=by
   simpa only[Fg]using(Q0.mp sO)
  exact(PV N4 p).trans_lt mh
lemma m0(x:au.{u})(n:ℕ)
  {y:au.{u}}(hy:y∈av ((RO x))):
  ((n + 1 : ℕ) : au) * (RO x) + y ∈
    av (((n+1:ℕ):au)*(RO x)+(RO x)):=by
 have mh:((n+1:ℕ):au)*(RO x)+(RO x)=
   ((n+2:ℕ):au)*(RO x):=by
  change _=(((n+1)+1:ℕ):au)*(RO x)
  rw[Qo (n+1) 1,Qj,P7,PR]
 have hR:∀z∈ai (((n+1:ℕ):au)*(RO x)),
   ((n+1:ℕ):au)*(RO x)+(RO x)<z:=by
  intro z hz
  rw[cK]at hz
  rw[mh]
  exact cH hz (n+2)
 apply ax.mpr
 exact⟨kz (ax.mp hy).1
  (bh (a4 x) hy) (ax.mp hy).2.le hR,
  PW (ax.mp hy).2 _⟩
lemma gh(x:au.{u})(n:ℕ)
  {y:au.{u}}(hy:y∈av ((RO x))):
  (((n + 1 : ℕ) : au) * (RO x) + y).af =
    RQ ((((n+1:ℕ):au)*(RO x)).af.val+(aq y).val):=by
 have mh:((n+1:ℕ):au)*(RO x)+(RO x)=
   ((n+2:ℕ):au)*(RO x):=by
  change _=(((n+1)+1:ℕ):au)*(RO x)
  rw[Qo (n+1) 1,Qj,P7,PR]
 have hR:∀z∈ai (((n+1:ℕ):au)*(RO x)),
   ((n+1:ℕ):au)*(RO x)+(RO x)<z:=by
  intro z hz
  rw[cK]at hz
  rw[mh]
  exact cH hz (n+2)
 have hP:∀z∈av ((RO x)),
   ab (((n+1:ℕ):au)*(RO x)+(RO x))
    (((n + 1 : ℕ) : au) * (RO x) + z).af =
      ((n+1:ℕ):au)*(RO x)+z:=by
  intro z hz
  exact kz (ax.mp hz).1
   (bh (a4 x) hz) (ax.mp hz).2.le hR
 have FF:(((n+1:ℕ):au)*(RO x)).support⊆H3 x:=by
  have he:((n+1:ℕ):au)*(RO x)=
    (ah.single x ((n+1:ℕ):ℝ)).aM:=by
   rw[ah.iM,Real.cp]
  rw[he,ah.yK]
  intro z hz
  have uE:z=x:=Qc.mp (ah.support_single_subset hz)
  rw[uE]
  change x≤x
  exact AE
 apply rv (a4 x) _ hP _ hy
 ·rw[mh,cK,cK]
 ·intro z hz p hp
  exact(lb FF hz hp).le
lemma ob (x : au.{u}) (n : ℕ) :
  (((n + 1 : ℕ) : au) * (RO x) + (RO x)).af =
    RQ
      ((((n+1:ℕ):au)*(RO x)).af.val+(aq ((RO x))).val):=by
 have mh:((n+1:ℕ):au)*(RO x)+(RO x)=
   ((n+2:ℕ):au)*(RO x):=by
  change _=(((n+1)+1:ℕ):au)*(RO x)
  rw[Qo (n+1) 1,Qj,P7,PR]
 have hR:ai (((n+1:ℕ):au)*(RO x)+(RO x))=
   ai (((n+1:ℕ):au)*(RO x)):=by
  rw[mh,cK,cK]
 have Hw:0<aq ((RO x)):=by
  simpa only[ky]using
   ba (bw (a4 x))
 have GN:(0:rq.{u})<(aq ((RO x))).val:=by
  simpa only[aa.ia]using RV.strictMono Hw
 apply PF
 ·apply(f7 _ _).mpr
  constructor
  ·intro p hp
   have BT:=hp
   rw[mh]at BT
   obtain⟨a,ha,Dw⟩:=n9 ((RO x)) (n+1) BT
   have hab:((n+1:ℕ):au)*(RO x)+a<
          ((n+1:ℕ):au)*(RO x)+(RO x):=
    PW (ax.mp ha).2 _
   apply(cI hp Dw hab.le).trans_lt
   rw[gh x n ha]
   exact RQ.strictMono (PW
    (RV.strictMono (ba ha)) _)
  ·intro p hp
   rw[hR]at hp
   apply(ar hp).trans_le
   exact RQ.monotone Qw
 ·apply RV.le_iff_le.mp
  rw[R0]
  apply(Ordinal.add_le_iff GN.ne').mpr
  intro d hd
  have Dp:RQ d<aq ((RO x)):=RQ.lt_iff_lt.mpr hd
  obtain⟨a,ha,N5⟩:=bo Dp
  have sO:=aD (m0 x n ha)
  rw[gh x n ha]at sO
  have LX:d≤(aq a).val:=by
   simpa only[R0]using RV.monotone N5
  have ht:=RV.strictMono sO
  exact(PV LX _).trans_lt (by simpa only[R0]using ht)
lemma mK(x:au.{u})(n:ℕ):
  (((n + 1 : ℕ) : au) * (RO x)).af =
    RQ (((RO x)).af.val+(aq ((RO x))).val*(n:rq)):=by
 induction n with
 | zero=>
  simp only[PZ,Qj,PR,Nat.cast_zero,mul_zero,PH,
   RZ]
 | succ n ih=>
  have he:((n+1:ℕ):au)*(RO x)+(RO x)=
    ((n+2:ℕ):au)*(RO x):=by
   change _=(((n+1)+1:ℕ):au)*(RO x)
   rw[Qo (n+1) 1,Qj,P7,PR]
  change(((n+2:ℕ):au)*(RO x)).af=
   RQ (((RO x)).af.val+(aq ((RO x))).val*((n+1:ℕ):rq))
  rw[←he,ob,ih,R0,
   Qo,Qj,mul_add_one,PG]
lemma ld(x:au.{u})(n:ℕ):
  ((n + 1 : ℕ) : au) * (RO x) =
    aL ((RO x)) ((aq ((RO x))).val*(n:rq)):=by
 apply Eq.symm
 apply(ig _ _ _).mpr
 exact⟨mK x n,cK x n⟩
lemma fP(x:au.{u})(n:ℕ):
  aq ((n:au)*(RO x))=
   RQ ((aq ((RO x))).val*(n:rq)):=by
 cases n with
 | zero=>simp only[Nat.cast_zero,zero_mul,ky,mul_zero,aa.DO]
 | succ n=>
  rw[ld,
   o3,Qo,Qj,Nat.cast_add_one_comm,mul_add,mul_one]
lemma r6 (x : au.{u}) : aq ((RO x)) = (RO (aq x)) := by
 have B7:∀b:aa.{u},∀x:au.{u},x.af=b→
   aq ((RO x))=(RO (aq x)):=by
  intro b
  induction b using aa.lt_wf.induction with
  | h b ih=>
   intro x Ct
   have hI (v:au.{u}) (hv:v∈av x):
          aq ((RO v))=(RO (aq v)):=
    ih v.af ((aD hv).trans_eq Ct) v rfl
   apply PF
   ·apply (ct _ _).mpr
    intro a ha hl
    have hz:ab ((RO x)) a∈av ((RO x)):=
          bb.mpr ⟨a,ha,rfl,hl⟩
    rcases bt hz with Iu | ⟨v,hv,n,N6⟩
    ·rw[Iu,ky]
     exact aa.a4 _
    ·have hn:(n:au)*(RO v)<(RO x):=by
           have ht:=eM (n:ℝ) (ax.mp hv).2
           simpa only[Real.cp]using ht
     have hc:=d9 ha.le N6 hn.le
     rw[fP,hI v hv,aa.c3,
           aa.bZ,RZ]at hc
     exact hc.trans_lt (aa.dO
           (ba hv) n)
   ·obtain Iz | Iz:=PN (aq x) 0
    ·rw[Iz,aa.g3]
     have ht:0<aq ((RO x)):=by
           simpa only[ky]using
            ba (bw (a4 x))
     exact aa.one_le_iff_ne_zero.mpr ht.ne'
    ·apply (aa.qu Iz).mpr
     intro c hc n
     obtain⟨v,hv,N7⟩:=bo hc
     obtain⟨a,ha,he,LY⟩:=bb.mp hv
     have hp:=ed x a
           (by rwa[he]) n
     rw[he]at hp
     have hb:((n:au)*(RO v)).af≤((RO x)).af:=by
           have ht:=aE ((RO x))
            ((n:au)*(RO v)).af
           rwa[hp]at ht
     have hq:=a6 ((RO x)) hb
     rw[hp,fP,hI v hv,aa.c3,
           aa.bZ,RZ]at hq
     exact(Qu (aa.cr.mpr N7) zero_le).trans hq
 exact B7 x.af x rfl
end au
namespace au
def dF(x:au.{u})(a:rq.{u}):au.{u}:=
 -aL (-x) a
lemma dw(x:au.{u})(a:rq.{u}):
  dF x a=-aL (-x) a:=by
 unfold dF
 rfl
@[simp]
lemma sP(x:au.{u}):dF x 1=aW x:=by
 have hL:∀z∈av x,z<dF x 1:=by
  intro z hz
  rw[dw]
  have h:=c5 (-x) 1
   (c0.mpr hz)
  simpa only[PY]using neg_lt_neg_iff.mpr h
 have hR:∀z∈({x}:Se au.{u}),dF x 1<z:=by
  intro z hz
  have he:z=x:=Qc.mp hz
  subst z
  rw[dw]
  have h:=cU (-x) (show(0:rq.{u})<1 from Qy)
  rw[dV]at h
  simpa only[PY]using neg_lt_neg_iff.mpr h
 by_contra he
 have hb:(aW x).af<(dF x 1).af:=by
  rw[lP]at he⊢
  exact fG hL hR (Ne.symm he)
 rw[db,dw,ch,
  dN,ch]at hb
 rw[aa.rM,RZ]at hb
 exact hb.false
lemma fQ(x:au.{u})(a:rq.{u}):
  (dF x a).af=RQ (x.af.val+a):=by
 rw[dw,ch,dN,ch]
lemma i0(x:au.{u})(a:rq.{u}):
  av (dF x a)=av x:=by
 rw[dw,pZ,eD,
  ←pZ,PY]
end au
lemma Nat.pF{a b c:ℕ}:a/c<b/c↔∃d,a<d∧d≤b∧c∣d:=by
 constructor
 ·intro h
  have N8:0<c:=Nat.pos_of_ne_zero (by rintro rfl;simp at h)
  exact⟨b/c*c,(Nat.div_lt_iff_lt_mul N8).1 h,Nat.div_mul_le_self b c,Nat.dvd_mul_left ..⟩
 ·intro⟨d,ha,hb,hc⟩
  grw [←hb]
  exact Nat.div_lt_div_of_lt_of_dvd hc ha
section Ordinal
open Ordinal
lemma au.nb(x:Do):au.af x< .of ω:=by
 rw[←au.cx]
 exact(au.bX _).trans_lt (aj.Short.rN _)
lemma au.fR{x:au}:
  x.af< .of ω↔x∈PE ((↑):Dyadic→_):=by
 refine⟨fun h↦ ?_, ?_⟩
 ·obtain⟨x,_,rfl,hx⟩:=au.bl x
  rw[←hx,←aj.jo]at h
  exact⟨_,tB _⟩
 ·rintro⟨q,rfl⟩
  exact au.nb q
end Ordinal
def Dyadic.af(x:Do):Nat:=
 if h:x.den=1 then x.num.natAbs else
 (x.precision.get (gL h)).toNat+x.num.natAbs/x.den+1
@[simp]
lemma Dyadic.kn(n:Int):Dyadic.af n=n.natAbs:=by
 unfold Dyadic.af
 rw[Qe (Dyadic.den_intCast n),Dyadic.num_intCast]
lemma Dyadic.eP{x:Do}(hx:x.den=1):
  x.af=x.num.natAbs:=
 (Lt af (cN hx)).symm.trans
   (kn x.num)
lemma Dyadic.fS{x:Do}(hx:x.den≠1):
  x.af=
   (x.precision.get (gL hx)).toNat+
     x.num.natAbs/x.den+1:=
 Qr hx
lemma Dyadic.dG{x:Do}
  (Gs:x.dK.den≠1):x.dK.num.natAbs/x.dK.den=x.num.natAbs/x.den:=by
 have IA:x.num/x.den=x.toRat:=x.toRat.num_div_den
 have hd:x.den≠1:=by
  contrapose Gs
  rw[x.iv Gs,←Int.cast_one,←Int.cast_sub,Dyadic.den_intCast]
 have AV:x.dK.toRat=Int.cast (x.num-1)/x.den:=by
  rw[x.pR,←IA,←one_div,←sub_div,←Rat.intCast_one,←Int.cast_sub]
 have EH:x.dK.num.natAbs/x.dK.den=(x.num-1).natAbs/x.den:=by
  rw[Dyadic.num,Dyadic.den,x.pR,←IA,←one_div,←sub_div,
   ←Int.cast_one,←Int.cast_sub,←Ra,Rat.num_mkRat,Rat.den_mkRat,
   if_neg x.den_ne_zero,if_neg x.den_ne_zero,
   Int.natAbs_ediv_of_dvd (Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)),
   Q7,←Rq _ _ (Nat.gcd_pos_of_pos_left _ x.den_pos),
   RE (Nat.gcd_dvd_left _ _),RE (Nat.gcd_dvd_right _ _)]
 rw[EH]
 apply PF
 ·rw[←Qk,Nat.pF]
  push Not
  intro k LZ Js
  cases PF (Nat.add_one_le_of_lt LZ) (Js.trans (Int.natAbs_sub_le _ 1))
  rw[PF Js (Int.natAbs_sub_le _ 1),←Int.natCast_dvd]
  contrapose Gs
  obtain⟨e,he⟩:=Gs
  rw[he,Int.cast_mul,Rx,mul_div_cancel_left₀ _ (by positivity)]at AV
  rw[Dyadic.den,AV,Rat.den_intCast]
 ·rw[←Qk,Nat.pF]
  push Not
  intro k LZ Js
  rw[←Int.sub_add_cancel x.num 1]at Js
  cases PF (Nat.add_one_le_of_lt LZ) (Js.trans (Int.natAbs_add_le _ 1))
  rw[PF Js (Int.natAbs_add_le _ 1),Int.sub_add_cancel,←Int.natCast_dvd]
  contrapose hd
  obtain⟨e,he⟩:=hd
  rw[he,Int.cast_mul,Rx,mul_div_cancel_left₀ _ (by positivity)]at IA
  rw[Dyadic.den,←IA,Rat.den_intCast]
lemma Dyadic.fa{x:Do}
  (Gs:x.d3.den≠1):x.d3.num.natAbs/x.d3.den=x.num.natAbs/x.den:=by
 rw[←z5]at Gs
 rw[←Int.natAbs_neg x.d3.num,←Int.natAbs_neg x.num,←z5 x.d3,←z5 x,
  ←DX x.d3,←DX x]
 rw[←Bl]at Gs⊢
 exact Dyadic.dG Gs
lemma Dyadic.d4{x:Do}
  (hx:x.den≠1):max x.dK.af x.d3.af+1=x.af:=by
 have IA:x.num/x.den=x.toRat:=x.toRat.num_div_den
 have Hx:=x.wP hx
 have Kd:(x.precision.getD 0).toNat≠0:=by
  apply_fun (2^·)
  rwa[←Dyadic.dd]
 simp_rw[Dyadic.dd]at Hx
 rw[←(pow_right_monotone one_le_two).map_max,
  ←Nat.pow_sub_one two_ne_zero Kd,pow_right_inj₀ Nat.two_pos (by decide),
  eq_comm,Nat.sub_eq_iff_eq_add (Nat.one_le_iff_ne_zero.2 Kd)]at Hx
 rw[fS hx,Option.get_eq_getD,Hx,Nat.add_one_inj,Nat.add_right_comm]
 have hk (c:ℤ) (d:ℕ):(Rat.num (c/d)).natAbs/Rat.den (c/d)=c.natAbs/d:=by
  obtain IB | IB:=eq_zero_or_pos d
  ·simp[IB]
  ·rw[←Ra,Rat.num_mkRat,Rat.den_mkRat,
    if_neg IB.ne',if_neg IB.ne',
    Int.natAbs_ediv_of_dvd (Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _)),
    Q7,←Rq _ _ (Nat.gcd_pos_of_pos_left c.natAbs IB),
    RE (Nat.gcd_dvd_left _ _),RE (Nat.gcd_dvd_right _ _)]
 have AV:x.dK.toRat=Int.cast (x.num-1)/x.den:=by
  rw[x.pR,←IA,←one_div,←sub_div,←Rat.intCast_one,←Int.cast_sub]
 have Nd:x.d3.toRat=Int.cast (x.num+1)/x.den:=by
  rw[x.tA,←IA,←one_div,←add_div,←Rat.intCast_one,←Int.cast_add]
 have EH (hl:x.dK.den=1):x.dK.num.natAbs=(x.num-1).natAbs/x.den:=by
  have EH:=congr((x.dK.num/ $hl :ℚ))
  rw[Qj,div_one,←Rx,←Rat.intCast_div _ _ (by simp[hl]),
   Int.cast_inj]at EH
  rw[←EH,Int.natAbs_ediv_of_dvd (by simp[hl]),Q7,
   Dyadic.num,Dyadic.den,AV,hk]
 have GS (hr:x.d3.den=1):x.d3.num.natAbs=(x.num+1).natAbs/x.den:=by
  have GS:=congr((x.d3.num/ $hr :Rat))
  rw[Qj,div_one,←Rx,←Rat.intCast_div _ _ (by simp[hr]),
   Int.cast_inj]at GS
  rw[←GS,Int.natAbs_ediv_of_dvd (by simp[hr]),Q7,
   Dyadic.num,Dyadic.den,Nd,hk]
 by_cases hl:x.dK.den=1<;>by_cases hr:x.d3.den=1
 ·rw[eP hl,eP hr]
  rw[Dyadic.dd,Nat.pow_eq_one,or_iff_right (by decide)]at hl hr
  rw[hl,hr,max_self,PZ,←Nat.pow_right_inj Nat.one_lt_two,Nat.pow_one,
   ←Dyadic.dd]at Hx
  rw[Hx,hl,hr,max_self,PZ]
  obtain⟨c,hc⟩:=x.ym hx
  unfold Dyadic.num
  rw[AV,Nd,Hx,hc,Int.add_sub_cancel,Int.add_assoc,←two_mul,←Int.mul_add,
   Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat,Rat.natCast_ofNat,
   mul_div_cancel_left₀ _ two_ne_zero,mul_div_cancel_left₀ _ two_ne_zero,
   Rat.num_intCast,Rat.num_intCast]
  lia
 ·rw[eP hl,fS hr,
   Dyadic.fa hr,EH hl]
  rw[Dyadic.dd,Nat.pow_eq_one,or_iff_right (by decide)]at hl
  rw[hl,zero_max]at Hx⊢
  rw[Option.get_eq_getD,max_eq_right_iff,Nat.add_assoc]
  apply le_add_of_le_right
  grw [Int.natAbs_sub_le]
  rw[Int.natAbs_one,Nat.succ_div,Nat.add_le_add_iff_left]
  apply ite_le_sup
 ·rw[fS hl,eP hr,
   Dyadic.dG hl,GS hr]
  rw[Dyadic.dd,Nat.pow_eq_one,or_iff_right (by decide)]at hr
  rw[hr,max_zero]at Hx⊢
  rw[Option.get_eq_getD,max_eq_left_iff,Nat.add_assoc]
  apply le_add_of_le_right
  grw [Int.natAbs_add_le]
  rw[Int.natAbs_one,Nat.succ_div,Nat.add_le_add_iff_left]
  apply ite_le_sup
 ·rw[fS hl,fS hr,
   Dyadic.dG hl,
   Dyadic.fa hr,
   Nat.add_max_add_right,Nat.add_max_add_right,Option.get_eq_getD,Option.get_eq_getD]
@[simp]
lemma aj.f5(x:Do):aj.af x=x.af:=by
 induction hd:x.den using Nat.strongRec generalizing x with | ind d ih
 subst hd
 obtain hd | hd:=PN x.den 1
 ·rw[Dyadic.eP hd,Dyadic.dL hd,aj.kn]
 ·rw[Dyadic.cW hd,ly]
  simp_rw[Set.image_singleton,csSup_singleton]
  rw[ih _ (x.jE hd) _ rfl,ih _ (x.k3 hd) _ rfl,
   ←QU,←QU,←Nat.cast_max,Nat.cast_inj,Nat.add_max_add_right,
   Dyadic.d4 hd]
section
open aj
namespace Dyadic
lemma lC{x:Do}(hx:x.den≠1):x<x.dK.d3:=by
 rw[←Dyadic.jT,tA,pR]
 have hd:((x.den:ℚ)⁻¹)<((x.dK.den:ℚ)⁻¹):=by
  apply(inv_lt_inv₀ (by exact_mod_cast x.den_pos) (by exact_mod_cast x.dK.den_pos)).mpr
  exact_mod_cast jE hx
 calc
  (x:ℚ)=(x-(x.den:ℚ)⁻¹)+(x.den:ℚ)⁻¹:=(sub_add_cancel _ _).symm
  _<_:=PW hd _
lemma qY{x:Do}(hx:x.den≠1):x.d3.dK<x:=by
 have hn:(-x).den≠1:=by simpa using hx
 simpa using lC hn
lemma Dx{x:Do}(hx:x.den≠1):
  da (x:aj) (x.dK:aj):=by
 constructor
 ·intro z hz
  rw[b4 hz]
  exact(fo.mpr ((vY x.dK).trans (vY x))).not_ge
 ·intro z hz
  rw[bY hz]
  exact(fo.mpr (lC hx)).not_ge
lemma Dy{x:Do}(hx:x.den≠1):
  da (x:aj) (x.d3:aj):=by
 constructor
 ·intro z hz
  rw[b4 hz]
  exact(fo.mpr (qY hx)).not_ge
 ·intro z hz
  rw[bY hz]
  exact(fo.mpr ((yp x).trans (yp x.d3))).not_ge
end Dyadic
end
lemma au.f5(x:Do):
  au.af x=x.af:=by
 induction hd:x.den using Nat.strongRec generalizing x with | ind d ih
 subst hd
 obtain hd | hd:=PN x.den 1
 ·have he:(x.num:au)=(x:au):=by
   have hh:(x.num:ℚ)=x.toRat:=by
    rw[←Dyadic.jB,Dyadic.cN hd]
   exact_mod_cast hh
  rw[←he,au.kn,Dyadic.eP hd]
 ·apply PF
  ·rw[←au.cx,←aj.f5]
   exact au.bX _
  ·have hl:au.af (x.dK:au)<au.af (x:au):=by
    have he:¬(AB (· ≤·) (x:aj) (x.dK:aj)):=by
     rw[←au.bR,au.cx,au.cx]
     have Gs:(x.dK:au)<(x:au):=by exact_mod_cast RD.2 x.vY
     exact Gs.ne'
    simpa only[au.cx]using(Dyadic.Dx hd).nZ he
   have hr:au.af (x.d3:au)<au.af (x:au):=by
    have he:¬(AB (· ≤·) (x:aj) (x.d3:aj)):=by
     rw[←au.bR,au.cx,au.cx]
     have N9:(x:au)<(x.d3:au):=by exact_mod_cast RD.2 x.yp
     exact N9.ne
    simpa only[au.cx]using(Dyadic.Dy hd).nZ he
   rw[ih _ (x.jE hd) _ rfl]at hl
   rw[ih _ (x.k3 hd) _ rfl]at hr
   rw[←Dyadic.d4 hd]
   rw[Qo,Qj,Nat.cast_max]
   exact Qg.mpr (max_lt hl hr)
namespace Dyadic
lemma oc{r:Do}(hr:r.num=1):
  r.toRat=1/(r.den:ℚ):=by
 rw[←Rat.num_div_den r.toRat]
 simp only[show r.toRat.num=1 from hr,Int.cast_one]
lemma yP{r:Do}(hr:r.num=1):0<r:=by
 rw[←jT,yl,oc hr]
 positivity
lemma ry{r:Do}(hr:r.num=1):r.dK=0:=by
 rw[←yj,dK,kq]
 simp[hr]
lemma pk{r:Do}(hr:r.num=1):
  r.d3=r+r:=by
 rw[←yj,d3,kq,BK]
 have he:r.toRat=1/(r.den:ℚ):=by
  rw[←Rat.num_div_den r.toRat]
  simp only[show r.toRat.num=1 from hr,Int.cast_one]
 rw[Ra]
 rw[show r.num+1=2 by omega,he]
 ring
lemma dx{r:Do}
  (hr:r.num=1)(hd:r.den≠1):
  (r:aj.{u})=(RP (RR {0} {((r+r:Do):aj)}) (by first | trivial | assumption | aesop)):=by
 rw[cW hd,ry hr,
  pk hr,uC]
end Dyadic
namespace aj
lemma da.w1{x y:aj.{u}}[ak x][ak y]
  (h:da x y)(nf:x<y){r:Do}(hr:r.num=1)(hd:r.den≠1):
  da ((RO x)) ((r:aj)*(RO y)):=by
 have sQ:=Dyadic.yP hr
 have Ee:0<r+r:=add_pos sQ sQ
 have Ef:((r+r:Do):au.{u})=(r:au)+(r:au):=by
  rw[Dyadic.toRat_add,Rat.cast_add]
 have FH {w:aj.{u}} (hw:w∈(RS .left y)):w<x:=by
  have:=RT hw
  rw[←RU,Qp,RW]
  exact h.1 w hw
 have FI {w:aj.{u}} (hw:w∈(RS .right y)):x<w:=by
  have:=RT hw
  rw[←RU,Qp,RW]
  exact h.2 w hw
 constructor
 ·rw[b9]
  rintro(_ | _) a ha b hb
  ·rw[Dyadic.dx hr hd,bd]at ha
   obtain rfl:=Qc.mp ha
   simp only[aC.rI]at hb
   rw[du]at hb
   rcases hb with hb | ⟨s,hs,w,hw,rfl⟩
   ·obtain rfl:=Qc.mp hb
    rw[←RW]
    simp[aN]
   ·have:=RT hw
    have ht:=ak.fJ (r*s) (FH hw)
    rw[←RW]
    apply Qq
    simpa[←RU,aN,au.eL,au.lL,
     au.gn,au.cx,au.en,QJ]using ht
  ·rw[Dyadic.dx hr hd,a7]at ha
   obtain rfl:=Qc.mp ha
   simp only[aC.rI]at hb
   rw[de]at hb
   obtain⟨s,hs,w,hw,rfl⟩:=hb
   have:=RT hw
   have tf:=ak.lz (r+r)
    (Qv sQ (show 0<s from hs)) (ak.cF hw)
   have y9:=RU.mpr tf
   simp only[au.gn,au.en,au.cx]at y9
   have sw:=RU.mpr (ak.a4 x)
   simp only[au.ur,au.en]at sw
   rw[←RW]
   apply Qq
   simp only[aN,au.eL,au.lL,au.gn,
    au.cx,au.en]
   rw[Dyadic.toRat_mul,Dyadic.toRat_add]at y9
   push_cast at y9
   rw[Ef]
   nlinarith only[y9,sw]
 ·rw[b9]
  rintro(_ | _) a ha b hb
  ·rw[Dyadic.dx hr hd,bd]at ha
   obtain rfl:=Qc.mp ha
   simp only[aC.pK,aC.rH]at hb
   rw[de]at hb
   obtain⟨s,hs,w,hw,rfl⟩:=hb
   have:=RT hw
   have ht:=ak.eY (Qv sQ (show 0<s from hs)) (FI hw)
   rw[←RW]
   apply Qq
   simpa[←RU,aN,au.eL,au.lL,
    au.gn,au.cx,au.en,QJ]using ht
  ·rw[Dyadic.dx hr hd,a7]at ha
   obtain rfl:=Qc.mp ha
   simp only[aC.pK,aC.pJ]at hb
   rw[du]at hb
   rcases hb with hb | ⟨s,hs,w,hw,rfl⟩
   ·obtain rfl:=Qc.mp hb
    have ht:=ak.eY Ee nf
    rw[←RW]
    apply Qq
    simpa[←RU,aN,au.eL,au.lL,
     au.gn,au.cx,au.en]using ht
   ·have:=RT hw
    have ht:=ak.dg 1 (r*s) Ee
     nf (ak.c1 hw)
    have vg:=RU.mpr ht
    simp only[au.eL,au.gn,au.en,au.cx]at vg
    rw[←RW]
    apply Qq
    simp only[aN,au.eL,au.lL,au.gn,
     au.cx,au.en]
    rw[Dyadic.toRat_mul,Dyadic.toRat_add,show(Dyadic.toRat 1)=1 from rfl]at vg
    push_cast at vg
    rw[Ef]
    nlinarith only[vg]
end aj
namespace au
open Set aj
lemma oB(n:ℕ):
  Real.aM ((2:ℝ)⁻¹^n)=(2:au.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qs,Sd,ih,Real.gA]
  norm_num only[Real.f2]
  rw[Qs]
lemma jc{s t:Se au.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀a∈s,∀b∈t,a<b}{x:au.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z)(hx:x<((RP (RR s t) H))){r:Do}
  (hr:r.num=1)(hd:r.den≠1):
  ab ((RO x)) ((r:au)*(RO ((RP (RR s t) H)))).af=
   (r:au)*(RO ((RP (RR s t) H))):=by
 rw[dv]at hx⊢
 generalize_proofs hn at hx⊢
 have hf:da x.out (RP (RR (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  constructor
  ·intro z hz
   rw[bd]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←mk_le_mk,out_eq,out_eq]
   exact(hL z hz).not_ge
  ·intro z hz
   rw[a7]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←mk_le_mk,out_eq,out_eq]
   exact(hR z hz).not_ge
 have Cs:x.out<(RP (RR (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  rw[←mk_lt_mk,out_eq]
  exact hx
 have ht:=(hf.w1 Cs hr hd).bV
 simpa only[gn,cx,en,out_eq]using ht
lemma gD(x:au.{u})
  (a:aa.{u})(ha:x<ab x a){r:Do}
  (hr:r.num=1)(hd:r.den≠1):
  ab ((RO x)) ((r:au)*(RO (ab x a))).af=
   (r:au)*(RO (ab x a)):=by
 rw[fk x a]at ha⊢
 exact jc
  (s:={z:au | z.af<a∧z<x})
  (t:={z:au | z.af<a∧x<z})
  (H:=fun _ hz _ hw↦hz.2.trans hw.2)
  (fun _ hz↦hz.2) (fun _ hz↦hz.2) ha hr hd
lemma gs (x:au.{u})
  (a:aa.{u})(ha:x<ab x a)(n:ℕ):
  ab ((RO x))
   ((2 : au)⁻¹ ^ n * (RO (ab x a))).af =
     (2:au)⁻¹^n*(RO (ab x a)):=by
 cases n with
 | zero=>
  simpa only[pow_zero,PR]using la x a
 | succ n=>
  let r:Do:=Dyadic.mkRat 1
   (show 2^(n+1)∈Sb 2 from⟨n+1,rfl⟩)
  have hr:r.num=1:=by
   change r.toRat.num=1
   simp[r,Dyadic.kq,Ra]
  have hd:r.den=2^(n+1):=by
   change r.toRat.den=2^(n+1)
   simp[r,Dyadic.kq,Ra]
  have Oa:r.den≠1:=by
   rw[hd,Qs]
   have hp:0<2^n:=by positivity
   omega
  have L0:(r:au.{u})=(2:au)⁻¹^(n+1):=by
   simp[r,Dyadic.kq,Ra,div_eq_mul_inv,inv_pow]
  rw[←L0]
  exact gD x a ha hr Oa
lemma gP{x v:au.{u}}
  (hv:v∈ai x)(n:ℕ):
  (2:au)⁻¹^n*(RO v)∈ai ((RO x)):=by
 obtain⟨a,ha,rfl,Nf⟩:=aY.mp hv
 apply al.mpr
 refine⟨gs x a Nf n, ?_⟩
 have hr:(0:ℝ)<(2:ℝ)⁻¹^n:=by positivity
 have ht:=kt hr Nf
 have hm:=oB.{u} n
 rw[hm]at ht
 exact ht
lemma cm{x z:au.{u}}
  (hz:z∈ai ((RO x))):
  ∃v∈ai x,∃n:ℕ,(2:au)⁻¹^n*(RO v)≤z:=by
 have he:=dv (s:=av x) (t:=ai x)
  (H:=aT x)
 generalize_proofs at he
 rw[aX]at he
 let g:aj.{u}:=(RP (RR (out '' av x) (out '' ai x)) (by first | trivial | assumption | aesop))
 have:aj.ak g:=by assumption
 change x=mk g at he
 have J5:mk ((RO g))=(RO x):=by rw[en,←he]
 have qR:=ar hz
 have sW:=(al.mp hz).2
 have hn:¬da z.out ((RO g)):=by
  intro h
  have hb:=h.dX
  exact qR.not_ge (by simpa only[J5,out_eq]using hb)
 rw[kZ]at hn
 rcases hn with⟨v,hv,Eb⟩ | ⟨v,hv,FD⟩
 ·have:=RT hv
  have ht:=mk_lt_mk.mpr (Eb.trans_lt (ak.c1 hv))
  have vg:z<(RO x):=by simpa only[J5,out_eq]using ht
  exact Qm (sW.not_gt vg)
 ·rw[de]at hv
  obtain⟨r,hr,w,hw,rfl⟩:=hv
  rw[a7]at hw
  obtain⟨v,hv,rfl⟩:=hw
  have sQ:(0:ℝ)<r.toRat:=by exact_mod_cast(Dyadic.qn.2 (show(0:Do)<r from hr))
  obtain⟨n,hn⟩:=exists_pow_lt_of_lt_one sQ (show(2:ℝ)⁻¹<1 by norm_num)
  have p5:(2:au.{u})⁻¹^n≤(r:au):=by
   have ht:=Real.cy.mpr hn.le
   simpa only[oB,R5]using ht
  have AV:(r:au)*(RO v)≤z:=by
   simpa only[gn,en,cx,out_eq]using mk_le_mk.mpr FD
  exact⟨v,hv,n,(Qu p5 (b0 v)).trans AV⟩
end au
namespace au
open Set Order
lemma bj{x v:au.{u}}
  (hv:v∈av x)(n:ℕ):(n:au)*(RO v)∈av ((RO x)):=by
 obtain⟨a,ha,rfl,LY⟩:=bb.mp hv
 apply ax.mpr
 refine⟨ed x a LY n, ?_⟩
 have ht:=eM (n:ℝ) LY
 simpa only[Real.cp]using ht
end au
section
open Ordinal
instance Sigma.Lex.Gt{ι:Type*}{A:ι→Type*}
  [LT ι][We ι]
  [∀i,LT (A i)][∀i,We (A i)]:
  We (Σₗ i,A i):=by
 refine⟨((WellFounded.psigma_lex (α:=ι) (β:=A)
  (Rk:WellFounded ((· <·):ι→ι→Prop))
  (fun i↦(Rk:WellFounded ((· <·):A i→A i→Prop)))).onFun
  (f:=fun x:Σₗ i,A i↦(⟨(AC x).1,(AC x).2⟩:PSigma A))).mono ?_⟩
 rintro⟨i,x⟩ ⟨j,y⟩ h
 cases h with
 | left a b hij=>exact PS _ _ hij
 | right a b hab=>exact P6 _ hab
def z0{n:ℕ}(A:Fin (n+1)→Type u)
  [∀i,L1 (A i)]:
  (Σₗ i,A i)≃o (A 0⊕ₗ (Σₗ i:Fin n,A i.succ)) where
 toFun x:=Fin.cases (fun a↦GE (Sum.inl a))
  (fun i a↦GE (Sum.inr (GE ⟨i,a⟩))) (AC x).1 (AC x).2
 invFun y:=Sum.elim (fun a↦GE ⟨0,a⟩)
  (fun x↦GE ⟨(AC x).1.succ,(AC x).2⟩) (AC y)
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
  ·simp[Si]
  ·simp[Si]
  ·simp[Si]
  ·rename_i i j
   by_cases h:i=j
   ·subst j
    simp[Si]
   ·simp[Si,h]
namespace aa
lemma qI{ι:Type*}(s:Finset ι)(f:ι→aa.{u})
  {c:aa.{u}}(h:∀i∈s,f i<(RO c)):∑i∈s,f i<(RO c):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>
  rw[Finset.sum_insert hi]
  exact ou (h i (Finset.mem_insert_self i s))
   (ih (fun j hj↦h j (Finset.mem_insert_of_mem hj)))
lemma o5{n:ℕ}(f:Fin n→aa.{u})
  (hf:Antitone f):
  of (typeLT (Σₗ i:Fin n,((RO (f i))).val.ToType))=∑i,(RO (f i)):=by
 induction n with
 | zero=>
  have:IsEmpty (Σₗ i:Fin 0,((RO (f i))).val.ToType):=⟨fun x↦Fin.elim0 x.1⟩
  rw[RB,DO,Fin.sum_univ_zero]
 | succ n ih=>
  have hi:=ih (fun i↦f i.succ) (hf.comp_monotone Fin.strictMono_succ.monotone)
  have ht:=(z0 (fun i↦((RO (f i))).val.ToType)).toRelIsoLT.ordinalType_congr
  rw[ht,qS,PJ,Rr]
  have hb:(∑i:Fin n,(RO (f i.succ)))<(RO (f 0+1)):=by
   apply qI
   intro i hi
   exact c9.mpr ((hf (Fin.zero_le i.succ)).trans_lt (Qb _))
  have um:(∑i:Fin n,(RO (f i.succ))).val<Co^((f 0).val+1):=by
   simpa only[c3,f1]using val.strictMono hb
  have h:=dY um
  rw[←hi]at h
  rw[←hi,c3 (f 0)]
  simpa only[b3,b1]using h
lemma fb (a : aa.{u}) :
  ∃n:ℕ,∃f:Fin n→aa.{u},Antitone f∧a=∑i,(RO (f i)):=by
 induction a using aa.lt_wf.induction with
 | h a ih=>
  by_cases ha:a=0
  ·subst a
   exact⟨0,Fin.elim0,fun i↦Fin.elim0 i,by simp⟩
  have EI:a.val≠0:=by simpa using ha
  let c:aa.{u}:=of (Ordinal.log Co a.val)
  let r:aa.{u}:=of (a.val-((RO c)).val)
  have hr:r<a:=Ordinal.sub_omega0_opow_log_lt EI
  have EJ:((RO c)).val≤a.val:=Ordinal.opow_log_le_self _ EI
  have E5:a<(RO (c+1)):=by
   apply val.lt_iff_lt.mp
   simpa only[c3,f1,c,b3,QQ]using
    RN QS a.val
  have wx:a=(RO c)+r:=by
   have ht:r.val<Co^(c.val+1):=by
    simpa only[c3,f1]using val.strictMono (hr.trans E5)
   have hh:=dY ht
   change of (((RO c)).val+(a.val-((RO c)).val))=(RO c)+r at hh
   rw[QO EJ,b1]at hh
   exact hh
  obtain⟨n,f,hf,mh⟩:=ih r hr
  have Ob (i:Fin n):f i≤c:=by
   have Ke:(RO (f i))≤r:=by
    rw[mh]
    exact Finset.single_le_sum (f:=fun j:Fin n↦(RO (f j)))
          (fun j _↦(bot_le:(0:aa.{u})≤(RO (f j)))) (Finset.mem_univ i)
   exact Qi.mp (c9.mp (Ke.trans_lt (hr.trans E5)))
  refine⟨n+1,Fin.cons c f, ?_, ?_⟩
  ·intro i j hij
   induction i using Fin.cases<;>induction j using Fin.cases
   ·exact AE
   ·exact Ob _
   ·exact Qm ((Qq (Fin.succ_pos _)) hij)
   ·exact hf (Fin.succ_le_succ_iff.mp hij)
  ·rw[Rr,Fin.cons_zero]
   simpa only[Fin.cons_succ]using wx.trans (Lt ((RO c)+·) mh)
end aa
end
namespace Ordinal
def toNat(o:rq):ℕ:=
 if h:o<ω then Rh (Q5.1 h)else 0
@[simp]
lemma xl(n:ℕ):toNat n=n:=by
 have h:=natCast_lt_omega0 n
 rw[toNat,Qe h,←@Nat.cast_inj rq,←Q6 (Q5.1 h)]
lemma A6{o:rq}(h:o<ω):toNat o=o:=by
 obtain⟨n,rfl⟩:=Q5.1 h
 rw[xl]
@[simp]
lemma Dz:toNat 0=0:=
 xl 0
namespace CNF
lemma FJ{b:rq}(hb:1<b)(o e:rq):coeff b o e<b:=by
 by_cases he:e∈(CNF b o).map Prod.fst
 ·rw[List.mem_map,Prod.exists]at he
  obtain⟨c,_,hc,rfl⟩:=he
  rw[coeff_of_mem_CNF hc]
  exact snd_lt hb hc
 ·rw[coeff_of_notMem_CNF he]
  exact hb.pos
end CNF
end Ordinal
namespace Finsupp
variable{M N α:Type*}[AddZeroClass M]
@[simp]
lemma xY{f:α≃N}{Kf Kg:α→₀ M}:
  equivMapDomain f (Kf+Kg)=equivMapDomain f Kf+equivMapDomain f Kg:=by
 ext;simp
end Finsupp
namespace aa
open AddMonoidAlgebra Ordinal
def bu(x:aa):ℕ[aa]:=
 .ofCoeff<| ((CNF.coeff ω x.val).mapRange toNat Dz).equivMapDomain of
@[simp]
lemma tg(x e:aa):
  (bu x).coeff e=(CNF.coeff ω x.val e.val).toNat:=
 rfl
@[simp]
lemma Bt:bu 0=0:=by
 ext;simp
def cu(x:ℕ[aa]):aa:=
 of (CNF.eval ω ((x.coeff.mapRange (↑) Nat.cast_zero).equivMapDomain val))
@[simp]
lemma Bu:cu 0=0:=by
 simp[cu]
@[simp]
lemma hJ(x):
  bu (cu x)=x:=by
 ext e
 simp only[cu,tg,b3]
 rw[CNF.coeff_eval QS]<;>simp
@[simp]
lemma m1(x):
  cu (bu x)=x:=by
 rw[cu,Et]
 convert CNF.eval_coeff ..
 ext
 simp[A6 (CNF.FJ QS _ _)]
lemma qZ:Rp cu:=
 Function.LeftInverse.injective (hJ)
@[simp]
lemma u0{x y}:cu x=cu y↔x=y:=
 qZ.eq_iff
lemma tZ(x y:aa→₀ ℕ):
  (x+y).sum (fun o y↦y*(RO o))=x.sum (fun o y↦y*(RO o))+y.sum (fun o y↦y*(RO o)):=
 Finsupp.sum_add_index' (by simp) (by simp[P7])
lemma t3(x:aa→₀ ℕ)(f:aa→ℕ→aa→₀ ℕ):
  (x.sum f).sum (fun o y↦y*(RO o))=x.sum fun a b↦(f a b).sum (fun o y↦y*(RO o)):=
 Finsupp.sum_sum_index (by simp) (by simp[P7])
open Finsupp in
lemma lf(x):cu x=x.coeff.sum fun o y↦y*(RO o):=by
 cases x with | ofCoeff x
 induction x using induction_on_max with
 | zero=>simp
 | single_add o n f hf hn IH=>
  rw[cu,mapRange_add (by simp),mapRange_single,xY,
   equivMapDomain_single,CNF.eval_single_add',←b3 (CNF.eval ..),
   ey]
  ·rw[coeff_ofCoeff,tZ,←IH,Finsupp.sum_single_index (by simp),H4]
   simp[cu]
  ·apply CNF.eval_lt
   ·simp
   ·simpa using! hf
  ·simpa using! hf
@[simp]
lemma AW(x y):cu (single x y)=y*(RO x):=by
 simp[lf]
@[simp]
lemma Bv(x):bu ((RO x))=single x 1:=by
 simp[←u0]
def pG:aa≃+*ℕ[aa]:=
 .symm {
  toFun:=cu
  invFun:=bu
  left_inv:=hJ
  right_inv:=m1
  map_add' x y:=by
   simp_rw[lf]
   exact tZ ..
  map_mul' x y:=by
   simp_rw[lf,Finsupp.sum_mul,AddMonoidAlgebra.mul_def,coeff_finsuppSum]
   rw[t3]
   congr!
   rw[t3]
   rw[Finsupp.mul_sum]
   refine Finsupp.sum_congr fun a _=> ?_
   rw[coeff_single,Finsupp.sum_single_index (by simp),eS]
   push_cast
   ring
 }
@[simp]
lemma BU(x y):
  bu (x+y)=bu x+bu y:=
 (pG).map_add x y
@[simp]
lemma o6(x y):
  bu (x*y)=bu x*bu y:=
 (pG).map_mul x y
end aa
namespace Ordinal
def xZ{I:Type u}[L1 I]{A B:I→Type u}
  [∀i,L1 (A i)][∀i,L1 (B i)](e:∀i,A i≃o B i):
  (Σₗ i,A i)≃o (Σₗ i,B i) where
 toEquiv:=AC.trans ((Equiv.sigmaCongrRight (fun i↦(e i).toEquiv)).trans GE)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:B i)↦a≤b) ⟨i,e i a⟩ ⟨j,e j b⟩↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Si]
  ·simp[Si,h]
def z1{I:Type u}[L1 I](A:I→Type u)(B:Type u)
  [∀i,L1 (A i)][L1 B]:
  (Σₗ i,A i×ₗ B)≃o ((Σₗ i,A i)×ₗ B) where
 toFun z:=GE (GE ⟨(AC z).1,(AC (AC z).2).1⟩,(AC (AC z).2).2)
 invFun z:=GE ⟨(AC (AC z).1).1,
  GE ((AC (AC z).1).2,(AC z).2)⟩
 left_inv z:=rfl
 right_inv z:=rfl
 map_rel_iff':=by
  rintro⟨i,⟨a,b⟩⟩ ⟨j,⟨c,d⟩⟩
  change Prod.Lex
   (Sigma.Lex ((· <·):I→I→Prop) (fun i (a b:A i)↦a<b))
   ((· ≤·):B→B→Prop) (⟨i,a⟩,b) (⟨j,c⟩,d)↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i↦Prod.Lex ((· <·):A i→A i→Prop) ((· ≤·):B→B→Prop))
   ⟨i,(a,b)⟩ ⟨j,(c,d)⟩
  by_cases h:i=j
  ·subst j
   simp[Prod.lex_def,Si]
  ·simp[Prod.lex_def,Si,h]
lemma w2{I:Type u}[L1 I][We I]
  (a:rq.{u})(f:I→ rq.{u}):
  typeLT (Σₗ i,(a*f i).ToType)=a*typeLT (Σₗ i,(f i).ToType):=by
 have h (i:I):QB ((a*f i).ToType≃o ((f i).ToType×ₗ a.ToType)):=by
  apply Nonempty.map RI
  apply Ordinal.type_eq.mp
  simp only[PJ,iL]
 let e:=xZ (fun i↦Classical.choice (h i))
 rw[e.toRelIsoLT.ordinalType_congr,
  (z1 (fun i↦(f i).ToType) a.ToType).toRelIsoLT.ordinalType_congr,
  iL,PJ]
lemma AK{I:Type u}[L1 I][We I]
  (a:rq.{u})(f:I→ rq.{u})(h:∀i,a∣f i):
  a∣typeLT (Σₗ i,(f i).ToType):=by
 choose q hq using h
 have he:f=fun i↦a*q i:=funext hq
 rw[he,w2]
 exact dvd_mul_right _ _
def A7{I:Type u}[L1 I](A:I→Type u)
  [∀i,L1 (A i)](j:I):
  ((Σₗ i:IR j,A i.1)⊕ₗ (Σₗ i:H3 j,A i.1))≃o (Σₗ i,A i):=by
 let f:((Σₗ i:IR j,A i.1)⊕ₗ (Σₗ i:H3 j,A i.1))→(Σₗ i,A i):=
  fun z↦Sum.elim (fun z↦GE ⟨(AC z).1.1,(AC z).2⟩)
   (fun z↦GE ⟨(AC z).1.1,(AC z).2⟩) (AC z)
 have hf:St f:=by
  intro z w h
  change Sum.Lex ((· <·):(Σₗ i:IR j,A i.1)→_→Prop)
   ((· <·):(Σₗ i:H3 j,A i.1)→_→Prop) (AC z) (AC w)at h
  cases h with
  | inl h=>
   rename_i z w
   obtain⟨⟨i,hi⟩,a⟩:=z
   obtain⟨⟨k,hk⟩,b⟩:=w
   change Sigma.Lex ((· <·):IR j→IR j→Prop)
    (fun i (a b:A i.1)↦a<b) ⟨⟨i,hi⟩,a⟩ ⟨⟨k,hk⟩,b⟩at h
   change Sigma.Lex ((· <·):I→I→Prop)
    (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩
   cases h with
   | left a b h=>exact Sg _ _ h
   | right a b h=>exact Sa _ _ h
  | inr h=>
   rename_i z w
   obtain⟨⟨i,hi⟩,a⟩:=z
   obtain⟨⟨k,hk⟩,b⟩:=w
   change Sigma.Lex ((· <·):H3 j→H3 j→Prop)
    (fun i (a b:A i.1)↦a<b) ⟨⟨i,hi⟩,a⟩ ⟨⟨k,hk⟩,b⟩at h
   change Sigma.Lex ((· <·):I→I→Prop)
    (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩
   cases h with
   | left a b h=>exact Sg _ _ h
   | right a b h=>exact Sa _ _ h
  | sep z w=>exact Sg _ _ ((AC z).1.2.trans_le (AC w).1.2)
 apply OrderIso.ofSurjective (Rg f hf)
 rintro⟨i,t⟩
 by_cases h:i<j
 ·exact⟨GE (Sum.inl (GE ⟨⟨i,h⟩,t⟩)),rfl⟩
 ·exact⟨GE (Sum.inr (GE ⟨⟨i,PM h⟩,t⟩)),rfl⟩
lemma jr{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](j:I):
  typeLT (Σₗ i,A i)=
   typeLT (Σₗ i:IR j,A i.1)+typeLT (Σₗ i:H3 j,A i.1):=by
 rw[←(A7 A j).toRelIsoLT.ordinalType_congr,qS]
lemma jm{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]
  (m:rq.{u})
  (hm:∀i,∃j,i<j∧typeLT (Σₗ k:IR j,A k.1)≤ m):
  typeLT (Σₗ i,A i)≤ m:=by
 by_contra h
 obtain⟨z,hz⟩:=Ordinal.typein_surj ((· <·):(Σₗ i,A i)→_→Prop)
  (PQ h)
 obtain⟨k,b⟩:=z
 let z:(Σₗ i,A i):=GE ⟨k,b⟩
 change Ordinal.typein ((· <·):(Σₗ i,A i)→_→Prop) z=m at hz
 obtain⟨j,hj,L3⟩:=hm k
 let z':(Σₗ k:IR j,A k.1):=GE ⟨⟨k,hj⟩,b⟩
 have hi (w:IR z):(AC w.1).1<j:=by
  have hw:=w.2
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) (AC w.1) ⟨k,b⟩at hw
  rcases Si.mp hw with hw | ⟨hw,_⟩
  ·exact hw.trans hj
  ·exact hw.le.trans_lt hj
 let f:IR z→IR z':=fun w↦
  ⟨GE ⟨⟨(AC w.1).1,hi w⟩,(AC w.1).2⟩,by
    obtain⟨⟨i,a⟩,hw⟩:=w
    change Sigma.Lex ((· <·):I→I→Prop)
     (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩at hw
    change Sigma.Lex ((· <·):IR j→IR j→Prop)
     (fun i (a b:A i.1)↦a<b) ⟨⟨i,_⟩,a⟩ ⟨⟨k,hj⟩,b⟩
    cases hw with
    | left a b h=>exact Sg _ _ h
    | right a b h=>exact Sa _ _ h⟩
 have hf:St f:=by
  rintro⟨⟨i,a⟩,hi⟩ ⟨⟨k,b⟩,hk⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩at h
  cases h with
  | left a b h=>exact Sg _ _ h
  | right a b h=>exact Sa _ _ h
 have ht:=(Re f hf).ordinal_type_le
 rw[Rl,Rl,hz]at ht
 exact(ht.trans_lt (Rm _ z')).not_ge L3
lemma pH{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](S:Se I):
  typeLT (Σₗ i:S,A i.1)≤typeLT (Σₗ i,A i):=by
 let f:(Σₗ i:S,A i.1)→(Σₗ i,A i):=fun z↦GE ⟨(AC z).1.1,(AC z).2⟩
 have hf:St f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun i (a b:A i.1)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Sg _ _ h
  | right a b h=>exact Sa _ _ h
 exact(Re f hf).ordinal_type_le
lemma t4{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]
  {S T:Se I}(L4:S⊆T):
  typeLT (Σₗ i:S,A i.1)≤typeLT (Σₗ i:T,A i.1):=by
 let f:(Σₗ i:S,A i.1)→(Σₗ i:T,A i.1):=
  fun z↦GE ⟨⟨(AC z).1.1,L4 (AC z).1.2⟩,(AC z).2⟩
 have hf:St f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun i (a b:A i.1)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Sg _ _ h
  | right a b h=>exact Sa _ _ h
 exact(Re f hf).ordinal_type_le
lemma u1{I:Type u}[L1 I][We I][NoMaxOrder I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]:
  typeLT (Σₗ i,A i)=⨆j:I,typeLT (Σₗ i:IR j,A i.1):=by
 apply PF
 ·apply jm
  intro i
  obtain⟨j,hij⟩:=exists_gt i
  exact⟨j,hij,Ordinal.le_iSup _ j⟩
 ·exact Ordinal.iSup_le (fun j↦pH A (IR j))
lemma m2{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]
  (c m:rq.{u})(hcm:c≤ m)
  (hm:∀i,∃j,i<j∧c+typeLT (Σₗ k:IR j,A k.1)≤ m):
  c+typeLT (Σₗ i,A i)≤ m:=by
 by_cases hI:QB I
 ·let:QB I:=hI
  let:NoMaxOrder I:=⟨fun i↦⟨(hm i).choose,(hm i).choose_spec.1⟩⟩
  rw[u1,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro i
  obtain⟨j,hij,L3⟩:=hm i
  exact(PV (t4 A (S:=IR i) (T:=IR j)
   (fun _ hk↦lt_trans hk hij)) c).trans L3
 ·have:IsEmpty I:=not_nonempty_iff.mp hI
  have:IsEmpty (Σₗ i,A i):=⟨fun z↦isEmptyElim (AC z).1⟩
  rwa[RB,PH]
lemma r7{I:Type u}[L1 I][We I]
  (f:I→ rq.{u})(j:I):
  ∃c,typeLT (Σₗ i,(f i).ToType)=c+typeLT (Σₗ i:H3 j,(f i.1).ToType):=
 ⟨typeLT (Σₗ i:IR j,(f i.1).ToType),
   jr (fun i↦(f i).ToType) j⟩
lemma r8{p b:rq.{u}}(a:rq.{u})
  (hb:b≠0)(hd:Co^p∣b):Co^p∣a+b:=by
 have hr:a% (Co^p)<Co^p:=
  Ordinal.mod_lt _ (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)
 have Iy:=Ordinal.add_of_omega0_opow_le hr (Ordinal.le_of_dvd hb hd)
 have he:a+b=(Co^p)*(a/(Co^p))+b:=by
  conv_lhs=>rw[←Ordinal.div_add_mod a (Co^p)]
  rw[PG,Iy]
 rw[he]
 exact(Ordinal.dvd_add_iff (dvd_mul_right _ _)).mpr hd
lemma mL{I:Type u}[L1 I][We I]
  (f:I→ rq.{u})(j:I)(p c:rq.{u})(hj:f j≠0)
  (hd:∀i,j≤ i→ Co^p∣f i):
  Co^p∣c+typeLT (Σₗ i,(f i).ToType):=by
 obtain⟨a,ha⟩:=r7 f j
 rw[ha,←PG]
 apply r8
 ·have:QB (Σₗ i:H3 j,(f i.1).ToType):=
   ⟨GE ⟨⟨j,AE⟩,AP ⟨0,QL.mpr hj⟩⟩⟩
  exact Ordinal.type_ne_zero_of_nonempty _
 ·exact AK _ _ (fun i↦hd i.1 i.2)
def A8{I J:Type u}[L1 I][L1 J]
  {A:I→Type u}{B:J→Type u}
  [∀i,L1 (A i)][∀j,L1 (B j)]
  (e:I≃o J)(f:∀i,A i≃o B (e i)):(Σₗ i,A i)≃o (Σₗ j,B j) where
 toEquiv:=AC.trans ((Equiv.sigmaCongr e.toEquiv (fun i↦(f i).toEquiv)).trans GE)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):J→J→Prop)
   (fun j (a b:B j)↦a≤b) ⟨e i,f i a⟩ ⟨e j,f j b⟩↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Si]
  ·simp[Si,h]
lemma kC{I J:Type u}
  [L1 I][We I][L1 J][We J]
  (A:I→Type u)(B:J→Type u)
  [∀i,L1 (A i)][∀i,We (A i)]
  [∀j,L1 (B j)][∀j,We (B j)]
  (e:I≃o J)(h:∀i,typeLT (A i)=typeLT (B (e i))):
  typeLT (Σₗ i,A i)=typeLT (Σₗ j,B j):=by
 let f (i:I):=RI (Classical.choice (Ordinal.type_eq.mp (h i)))
 exact(A8 e f).toRelIsoLT.ordinalType_congr
def A9(I A:Type u)[L1 I][L1 A]:
  (Σₗ _i:I,A)≃o (I×ₗ A) where
 toEquiv:=AC.trans ((Equiv.sigmaEquivProd I A).trans GE)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Prod.Lex ((· <·):I→I→Prop) ((· ≤·):A→A→Prop)
   (i,a) (j,b)↔Sigma.Lex ((· <·):I→I→Prop)
   (fun _ (a b:A)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Prod.lex_def,Si]
  ·simp[Prod.lex_def,Si,h]
lemma t5(I A:Type u)
  [L1 I][We I][L1 A][We A]:
  typeLT (Σₗ _i:I,A)=(typeLT A)*typeLT I:=by
 rw[(A9 I A).toRelIsoLT.ordinalType_congr,iL]
lemma rg{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](j:I):
  typeLT (A j)≤typeLT (Σₗ i,A i):=by
 let f:A j→(Σₗ i,A i):=fun a↦GE ⟨j,a⟩
 have hf:St f:=fun _ _ h↦Sa _ _ h
 exact(Re f hf).ordinal_type_le
end Ordinal
namespace aa
open Ordinal
open scoped Pointwise
def a2(x:aa.{u}):Finset aa.{u}:=
 (bu x).coeff.support
lemma o7{x e:aa.{u}}:
  e∈a2 x↔(bu x).coeff e≠0:=by
 exact Finsupp.mem_support_iff
@[simp]
lemma DA:a2 (0:aa.{u})=∅:=by
 simp[a2]
@[simp]
lemma d1(e:aa.{u}):a2 ((RO e))={e}:=by
 simp[a2]
@[simp]
lemma yQ(x y:aa.{u}):
  a2 (x+y)=a2 x∪a2 y:=by
 classical
 simp[a2,Finsupp.support_add_eq_union]
lemma th(x y:aa.{u}):
  a2 (x*y)⊆a2 x+a2 y:=by
 classical
 simpa only[a2,o6]using
  AddMonoidAlgebra.support_coeff_mul_subset (bu x) (bu y)
lemma sx{x y a b:aa.{u}}
  (ha:a∈a2 x)(hb:b∈a2 y):
  a+b∈a2 (x*y):=by
 classical
 rw[o7,o6,AddMonoidAlgebra.coeff_mul]
 apply Nat.ne_of_gt
 apply Rj (Nat.mul_pos (Nat.pos_of_ne_zero (o7.mp ha))
  (Nat.pos_of_ne_zero (o7.mp hb)))
 change _≤∑i∈(bu x).coeff.support,
  ∑j∈(bu y).coeff.support,
   if i+j=a+b then _ else 0
 apply QI ?_ (Finset.single_le_sum (fun _ _↦Nat.zero_le _) ha)
 simpa only[ite_true]using
  (Finset.single_le_sum (s:=(bu y).coeff.support)
    (f:=fun j↦if a+j=a+b then
      (bu x).coeff a*(bu y).coeff j else 0)
    (fun _ _↦Nat.zero_le _) hb)
@[simp]
lemma yS(x y:aa.{u}):
  a2 (x*y)=a2 x+a2 y:=by
 classical
 refine Finset.Subset.antisymm (th x y) ?_
 intro e he
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp he
 exact sx ha hb
lemma qJ{x y p q:aa.{u}}
  (hp:∀a∈a2 x,p≤a)(hq:∀b∈a2 y,q≤b):
  ∀e∈a2 (x*y),p+q≤e:=by
 classical
 intro e he
 rw[yS]at he
 obtain⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp he
 exact L2 (hp a ha) (hq b hb)
lemma mc{ι:Type*}(s:Finset ι)(f:ι→aa.{u}):
  a2 (∑i∈s,f i)=s.biUnion (fun i↦a2 (f i)):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih=>simp[Finset.sum_insert hi,ih]
lemma i1{n:ℕ}(f:Fin n→aa.{u})(i:Fin n):
  f i∈a2 (∑j,(RO (f j))):=by
 classical
 simp only[mc,d1,Finset.mem_biUnion,
  Finset.mem_univ,Q3,true_and]
 exact⟨i,rfl⟩
lemma zl{n:ℕ}(f:Fin n→aa.{u})
  (hf:Antitone f)(p:aa.{u})(hp:∀i,p≤f i):
  of ((∑i,(RO (f i))).val+((RO p)).val)=(∑i,(RO (f i)))+(RO p):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  let t:aa.{u}:=∑i:Fin n,(RO (f i.succ))
  have ht:t<(RO (f 0+1)):=by
   apply qI
   intro i hi
   exact c9.mpr ((hf (Fin.zero_le i.succ)).trans_lt (Qb _))
  have IC:t+(RO p)<(RO (f 0+1)):=
   ou ht (c9.mpr ((hp 0).trans_lt (Qb _)))
  have wx:of (((RO (f 0))).val+t.val)=(RO (f 0))+t:=
   dY (by simpa only[c3,f1]using val.strictMono ht)
  have hi:of (t.val+((RO p)).val)=t+(RO p):=
   ih (fun i↦f i.succ) (hf.comp_monotone Fin.strictMono_succ.monotone)
    (fun i↦hp i.succ)
  have uK:t.val+((RO p)).val=(t+(RO p)).val:=by
   exact Lt val hi
  rw[Rr]
  change of (((RO (f 0))+t).val+((RO p)).val)=(RO (f 0))+t+(RO p)
  rw[←wx,b3,PG,uK,wx,PG]
  exact dY
   (by simpa only[c3,f1]using val.strictMono IC)
lemma jI{x p:aa.{u}}
  (hp:∀e∈a2 x,p≤e):
  of (x.val+((RO p)).val)=x+(RO p):=by
 obtain⟨n,f,hf,rfl⟩:=fb x
 exact zl f hf p (fun i↦hp _ (i1 f i))
lemma zm{n:ℕ}(f:Fin n→aa.{u})
  (hf:Antitone f)(p:aa.{u})(hp:∀i,p≤f i):
  ((RO p)).val∣(∑i,(RO (f i))).val:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  let t:aa.{u}:=∑i:Fin n,(RO (f i.succ))
  have ht:t<(RO (f 0+1)):=by
   apply qI
   intro i hi
   exact c9.mpr ((hf (Fin.zero_le i.succ)).trans_lt (Qb _))
  have wx:of (((RO (f 0))).val+t.val)=(RO (f 0))+t:=
   dY (by simpa only[c3,f1]using val.strictMono ht)
  rw[Rr]
  change((RO p)).val∣((RO (f 0))+t).val
  rw[←wx,b3]
  have hd:((RO p)).val∣((RO (f 0))).val:=by
   simp only[c3]
   exact Ordinal.opow_dvd_opow _ (val.monotone (hp 0))
  exact(Ordinal.dvd_add_iff hd).mpr
   (ih (fun i↦f i.succ) (hf.comp_monotone Fin.strictMono_succ.monotone)
     (fun i↦hp i.succ))
lemma jJ{x p:aa.{u}}
  (hp:∀e∈a2 x,p≤e):((RO p)).val∣x.val:=by
 obtain⟨n,f,hf,rfl⟩:=fb x
 exact zm f hf p (fun i↦hp _ (i1 f i))
lemma gQ{x y p:aa.{u}}
  (nf:x<y)(hp:∀e∈a2 y,p≤e):
  of (x.val+((RO p)).val)≤y:=by
 obtain⟨q,hq⟩:=jJ hp
 apply of.monotone
 change x.val+((RO p)).val≤y.val
 have hv:=val.strictMono nf
 rw[hq]at hv⊢
 obtain⟨a,ha,b,hb,hx⟩:=Ordinal.lt_mul_iff.mp hv
 rw[hx,PG,c3,Ordinal.add_omega0_opow hb,←mul_add_one]
 exact QP (Qg.mpr ha) _
lemma vq{x p:aa.{u}}(hx:x<(RO p)):
  of (((RO p)).val-x.val)=(RO p):=by
 exact Lt of (Ordinal.sub_eq_of_add_eq
  (Ordinal.add_omega0_opow (val.strictMono hx)))
lemma u3{n:ℕ}(f:Fin n→aa.{u})
  (hf:Antitone f)(p:aa.{u})
  (hd:((RO p)).val∣(∑i,(RO (f i))).val):∀i,p≤f i:=by
 induction n with
 | zero=>intro i;exact Fin.elim0 i
 | succ n ih=>
  let t:aa.{u}:=∑i:Fin n,(RO (f i.succ))
  have ht:t<(RO (f 0+1)):=by
   apply qI
   intro i hi
   exact c9.mpr ((hf (Fin.zero_le i.succ)).trans_lt (Qb _))
  have wx:of (((RO (f 0))).val+t.val)=(RO (f 0))+t:=
   dY (by simpa only[c3,f1]using val.strictMono ht)
  have FK:0<∑i,(RO (f i)):=by
   rw[Rr]
   exact(a4 (f 0)).trans_le (PU bot_le)
  have E9:p≤f 0:=by
   by_contra hp
   have BT:f 0<p:=PQ hp
   have hs:(∑i,(RO (f i)))<(RO p):=by
    apply qI
    intro i hi
    exact c9.mpr ((hf (Fin.zero_le i)).trans_lt BT)
   have L5:(∑i,(RO (f i))).val≠0:=(val.strictMono FK).ne'
   exact hs.not_ge (of.monotone (Ordinal.le_of_dvd L5 hd))
  rw[Rr]at hd
  change((RO p)).val∣((RO (f 0))+t).val at hd
  rw[←wx,b3]at hd
  have IB:((RO p)).val∣((RO (f 0))).val:=by
   simp only[c3]
   exact Ordinal.opow_dvd_opow _ (val.monotone E9)
  have Oc:=(Ordinal.dvd_add_iff IB).mp hd
  have hi:=ih (fun i↦f i.succ) (hf.comp_monotone Fin.strictMono_succ.monotone) Oc
  intro i
  induction i using Fin.cases
  ·exact E9
  ·exact hi _
lemma o8{x p:aa.{u}}
  (hd:((RO p)).val∣x.val):∀e∈a2 x,p≤e:=by
 classical
 obtain⟨n,f,hf,rfl⟩:=fb x
 have hi:=u3 f hf p hd
 intro e he
 simp only[mc,d1,Finset.mem_biUnion,
  Finset.mem_univ,Q3,true_and]at he
 obtain⟨i,rfl⟩:=he
 exact hi i
lemma ej{I:Type u}
  [L1 I][We I](p:I→aa.{u})(j:I)
  (a:aa.{u})(c:rq.{u})(ha:∀i,j≤ i→a≤p i):
  ∀e∈a2 (of (c+typeLT (Σₗ i,((RO (p i))).val.ToType))),a≤e:=by
 apply o8
 change((RO a)).val∣c+typeLT (Σₗ i,((RO (p i))).val.ToType)
 rw[c3]
 apply Ordinal.mL
  (fun i↦((RO (p i))).val) j a.val c
 ·simpa only[c3]using
   (Ordinal.opow_ne_zero (p j).val Ordinal.omega0_ne_zero)
 ·intro i hi
  rw[c3]
  exact Ordinal.opow_dvd_opow _ (val.monotone (ha i hi))
end aa
namespace aa
open Ordinal
lemma qK{I:Type u}[L1 I][We I]
  (p:I→aa.{u})(a:aa.{u})(hp:St p)
  (ha:∀i,p i<a):
  of (1+typeLT (Σₗ i,((RO (p i+1))).val.ToType))≤(RO a):=by
 obtain rfl | DB:=PN a 0
 ·have:IsEmpty I:=⟨fun i↦(not_lt_of_ge (bot_le:(0:aa.{u})≤p i)) (ha i)⟩
  have:IsEmpty (Σₗ i,((RO (p i+1))).val.ToType):=
   ⟨fun z↦isEmptyElim (AC z).1⟩
  simp only[RB,PH,Db,g3,le_refl]
 let W:=(Σₗ i,((RO (p i+1))).val.ToType)
 have hV (i:I) (t:((RO (p i+1))).val.ToType):
   ((RO (p i))).val+t.toOrd.1<((RO (p i+1))).val:=by
  exact Ordinal.isPrincipal_add_omega0_opow _
   (val.strictMono (c9.mpr (Qb (p i)))) t.toOrd.2
 let f:W→((RO a)).val.ToType:=fun z↦AP
  ⟨((RO (p (AC z).1))).val + (AC z).2.toOrd.1,
    (hV _ _).trans_le (val.monotone (cr.mpr
      (Qg.mpr (ha _))))⟩
 have hf:St f:=by
  rintro⟨i,s⟩ ⟨j,t⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun(i:I) (a b:((RO (p i+1))).val.ToType)↦a<b) ⟨i,s⟩ ⟨j,t⟩at h
  apply AP.strictMono
  change((RO (p i))).val+s.toOrd.1<((RO (p j))).val+t.toOrd.1
  cases h with
  | left s t h=>
   exact(hV _ _).trans_le ((val.monotone (cr.mpr
    (Qg.mpr (hp h)))).trans Qw)
  | right s t h=>
   exact(QX _).strictMono (AP.symm.strictMono h)
 have ht:typeLT W≤((RO a)).val:=
  (Re f hf).ordinal_type_le.trans_eq (PJ _)
 have h1:(1:rq.{u})<((RO a)).val:=by
  have h:(1:aa.{u})<(RO a):=by
   simpa only[g3]using c9.mpr (QL.mpr DB)
  simpa only[ya]using val.strictMono h
 apply of.monotone
 calc
  1+typeLT W≤1+((RO a)).val:=PV ht _
  _=((RO a)).val:=by simpa only[c3]using Ordinal.add_omega0_opow h1
lemma qL{I:Type u}[L1 I][We I]
  (p:I→aa.{u})(a:aa.{u})
  (hc:∀b<a,∃i,b≤p i):
  (RO a)≤of (1+typeLT (Σₗ i,((RO (p i+1))).val.ToType)):=by
 obtain rfl | DB:=PN a 0
 ·simpa only[g3,Db]using(of.monotone
   (Qw:(1:rq.{u})≤1+typeLT (Σₗ i,((RO (p i+1))).val.ToType)))
 apply(qu DB).mpr
 intro b hb n
 obtain⟨i,hi⟩:=hc b hb
 let W:=(Σₗ i,((RO (p i+1))).val.ToType)
 let f:((RO (p i+1))).val.ToType→W:=fun t↦GE ⟨i,t⟩
 have hf:St f:=fun _ _ h↦Sa _ _ h
 have ht:((RO (p i+1))).val≤typeLT W:=by
  simpa only[PJ]using(Re f hf).ordinal_type_le
 exact(dO (hi.trans_lt (Qb (p i))) n).le.trans
  (of.monotone (ht.trans le_add_self))
lemma kT{I:Type u}[L1 I][We I]
  (p:I→aa.{u})(a:aa.{u})(hp:St p)
  (ha:∀i,p i<a)(hc:∀b<a,∃i,b≤p i):
  of (1+typeLT (Σₗ i,((RO (p i+1))).val.ToType))=(RO a):=
 PF (qK p a hp ha)
  (qL p a hc)
end aa
namespace au
open Ordinal Order
lemma qM{I J:Type u}{A:I→Type u}{B:J→Type u}
  [L1 I][We I][L1 J][We J]
  [∀i,L1 (A i)][∀i,We (A i)]
  [∀j,L1 (B j)][∀j,We (B j)]
  (e:I↪o J)(f:∀i,A i↪o B (e i)):
  typeLT (Σₗ i,A i)≤typeLT (Σₗ j,B j):=by
 let g:(Σₗ i,A i)→(Σₗ j,B j):=fun z↦
  GE ⟨e (AC z).1,f (AC z).1 (AC z).2⟩
 have hg:St g:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun(i:I) (a b:A i)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Sg _ _ (e.strictMono h)
  | right a b h=>exact Sa _ _ ((f _).strictMono h)
 exact(Re g hg).ordinal_type_le
lemma r9{I J:Type u}{A:I→Type u}{B:J→Type u}
  [L1 I][We I][L1 J][We J]
  [∀i,L1 (A i)][∀i,We (A i)]
  [∀j,L1 (B j)][∀j,We (B j)]
  (e:I↪o J)(f:∀i,A i↪o B (e i))(j:J)(b:B j)
  (hj:∀i,e i<j):typeLT (Σₗ i,A i)<typeLT (Σₗ j,B j):=by
 let z:(Σₗ j,B j):=GE ⟨j,b⟩
 let g:(Σₗ i,A i)→IR z:=fun y↦
  ⟨GE ⟨e (AC y).1,f (AC y).1 (AC y).2⟩,
    Sg _ _ (hj (AC y).1)⟩
 have hg:St g:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun(i:I) (a b:A i)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Sg _ _ (e.strictMono h)
  | right a b h=>exact Sa _ _ ((f _).strictMono h)
 exact((Re g hg).ordinal_type_le.trans_eq
  (Rl z)).trans_lt (Rm _ z)
def bH(x:au.{u})(S:Se x.af.val.ToType):aa.{u}:=
 RQ (1+typeLT (Σₗ i:S,
  ((RO (aq (ab x (RQ i.1.toOrd.1))+1))).val.ToType))
lemma bL(x:au.{u})(S:Se x.af.val.ToType):
  bH x S=RQ (1+typeLT (Σₗ i:S,
   ((RO (aq (ab x (RQ i.1.toOrd.1))+1))).val.ToType)):=by
 unfold bH
 rfl
@[simp]
lemma sa(x:au.{u}):bH x ∅=1:=by
 have:IsEmpty (Σₗ i:(∅:Se x.af.val.ToType),
   ((RO (aq (ab x (RQ i.1.toOrd.1))+1))).val.ToType):=
  ⟨fun z↦(AC z).1.2⟩
 rw[bL,RB,PH,aa.Db]
lemma md(x:au.{u})(S:Se x.af.val.ToType):
  1≤bH x S:=by
 rw[bL]
 exact RQ.monotone Qw
lemma nc(x:au.{u}):Monotone (bH x):=by
 intro S T L4
 rw[bL,bL]
 apply RQ.monotone
 apply PV
 let W (i:x.af.val.ToType):=
  ((RO (aq (ab x (RQ i.toOrd.1))+1))).val.ToType
 let f:(Σₗ i:S,W i.1)→(Σₗ i:T,W i.1):=
  fun z↦GE ⟨⟨(AC z).1.1,L4 (AC z).1.2⟩,(AC z).2⟩
 have hf:St f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun(i:S) (a b:W i.1)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left i j h=>exact Sg _ _ h
  | right a b h=>exact Sa _ _ h
 exact(Re f hf).ordinal_type_le
def aR(C x:au.{u}):Se x.af.val.ToType:=
 {i | ab x (RQ i.toOrd.1)<x∨
  ab x (RQ i.toOrd.1)≤C}
lemma bm{C x:au.{u}}{i:x.af.val.ToType}:
  i∈aR C x↔ab x (RQ i.toOrd.1)<x∨
   ab x (RQ i.toOrd.1)≤C:=by
 unfold aR
 rfl
def ag(C x:au.{u}):aa.{u}:=
 bH x (aR C x)
lemma gR(C x:au.{u}):
  ag C x=bH x (aR C x):=by
 unfold ag
 rfl
lemma dr(C x:au.{u}):
  ag C x=bH x
   {i | ab x (RQ i.toOrd.1)<x∨
    ab x (RQ i.toOrd.1)≤C}:=by
 unfold ag aR
 rfl
lemma ft(C:au.{u})
  {x:au.{u}}{b:aa.{u}}(hb:x.af=b):
  ag C x=RQ (1+typeLT (Σₗ i:
   {i:b.val.ToType | ab x (RQ i.toOrd.1)<x∨
    ab x (RQ i.toOrd.1)≤C},
   ((RO (aq (ab x (RQ i.1.toOrd.1))+1))).val.ToType)):=by
 subst b
 rw[dr,bL]
lemma ja(x:au.{u}):Monotone (fun C↦ag C x):=by
 intro C D FL
 change ag C x≤ag D x
 rw[dr,dr]
 apply nc
 intro i hi
 exact hi.imp_right (fun h↦h.trans FL)
lemma br(C x:au.{u}):1≤ag C x:=by
 rw[dr]
 exact md x _
lemma vC (x:au.{u}):
  ag x x=bH x
   {i | ab x (RQ i.toOrd.1)<x}:=by
 rw[dr]
 congr 1
 ext i
 change(_∨_)↔_
 have hi:RQ i.toOrd.1<x.af:=RQ.strictMono (CO.1 i.toOrd.2)
 have oI:ab x (RQ i.toOrd.1)≠x:=by
  intro he
  have hb:=aA x hi.le
  rw[he]at hb
  exact hi.ne hb.symm
 exact⟨fun h↦h.elim id (fun h↦h.lt_of_ne oI),PP⟩
lemma fT (C x:au.{u})
  {a:aa.{u}}
  (ha:a≤x.af):
  ag C (ab x a)≤ag C x∧
   (a<x.af→(ab x a<x∨ab x a≤C)→
     ag C (ab x a)<ag C x):=by
 rw[ft C (aA x ha),
  ft C rfl]
 let S:={i:a.val.ToType |
  ab (ab x a) (RQ i.toOrd.1)<
   ab x a∨
  ab (ab x a) (RQ i.toOrd.1)≤C}
 let T:={i:x.af.val.ToType |
  ab x (RQ i.toOrd.1)<x∨
  ab x (RQ i.toOrd.1)≤C}
 have hv (i:a.val.ToType):
   ab (ab x a) (RQ i.toOrd.1)=
    ab x (RQ i.toOrd.1):=
  aH x (RQ.strictMono (CO.1 i.toOrd.2)).le ha
 let f:S→T:=fun i↦
  ⟨AP ⟨i.1.toOrd.1,CO.2 ((CO.1 i.1.toOrd.2).trans_le (RV.monotone ha))⟩,by
    change ab x (RQ ((AP _).toOrd.1))<x∨
     ab x (RQ ((AP _).toOrd.1))≤C
    simp only[PO,PI]
    have h:=i.2
    change _∨_ at h
    rw[hv i.1]at h
    exact h.imp_left ((bx x
     (RQ.strictMono (CO.1 i.1.toOrd.2)) ha).mp)⟩
 have hf:St f:=by
  intro i j hij
  change AP _<AP _
  exact AP.strictMono (AP.symm.strictMono hij)
 let W (i:S):=((RO (aq (ab (ab x a)
  (RQ i.1.toOrd.1))+1))).val.ToType
 let V (i:T):=((RO (aq (ab x
  (RQ i.1.toOrd.1))+1))).val.ToType
 have hF (i:S):QB (W i≃o V (f i)):=by
  have he:typeLT
   ((RO (aq (ab (ab x a)
     (RQ i.1.toOrd.1))+1))).val.ToType=typeLT
   ((RO (aq (ab x (RQ (f i).1.toOrd.1))+1))).val.ToType:=by
   simp only[PJ,f,PO,PI,hv]
  exact⟨RI (Classical.choice (Ordinal.type_eq.mp he))⟩
 let F:∀i:S,W i↪o V (f i):=fun i↦(Classical.choice (hF i)).toOrderEmbedding
 constructor
 ·apply RQ.monotone
  apply PV
  exact qM (Rg f hf) F
 ·intro yZ hr
  apply RQ.strictMono
  apply(QX 1).strictMono
  let j:T:=⟨AP ⟨a.val,RV.strictMono yZ⟩,by
   change ab x (RQ ((AP _).toOrd.1))<x∨
    ab x (RQ ((AP _).toOrd.1))≤C
   simpa only[PO,PI,RZ]using hr⟩
  let b:V j:=AP ⟨0,aa.a4 _⟩
  apply r9 (Rg f hf) F j b
  intro i
  change AP _<AP _
  exact AP.strictMono (CO.1 i.1.toOrd.2)
lemma cQ(C x:au.{u}){a:aa.{u}}
  (ha:a≤x.af):
  ag C (ab x a)≤ag C x:=
 (fT C x ha).1
lemma dy(C x:au.{u}){a:aa.{u}}
  (ha:a<x.af)
  (hr:ab x a<x∨ab x a≤C):
  ag C (ab x a)<ag C x:=
 (fT C x ha.le).2 ha hr
lemma gw(C:au.{u})
  {x y:au.{u}}(hy:y∈av x):
  ag C y<ag C x:=by
 obtain⟨a,ha,rfl,hl⟩:=bb.mp hy
 exact dy C x ha (PP hl)
lemma bW{C x y:au.{u}}
  (hy:y∈ai x)(hC:y≤C):
  ag C y<ag C x:=by
 obtain⟨a,ha,rfl,_⟩:=aY.mp hy
 exact dy C x ha (PX hC)
lemma fc{C x:au.{u}}
  {a b:aa.{u}}(hab:a≤b)(hb:b≤x.af)
  (Kh:x<ab x a)(Ng:ab x a≤C):
  ab x b≤C:=by
 rcases hab.lt_or_eq with hab | rfl
 ·apply QI ?_ Ng
  apply PM
  intro h
  exact Kh.not_gt ((bx x hab hb).mp h)
 ·exact Ng
lemma d2(x:au.{u}):
  bH x {i | ab x (RQ i.toOrd.1)<x}=
   (RO (aq x)):=by
 rw[bL]
 let S:={i:x.af.val.ToType |
  ab x (RQ i.toOrd.1)<x}
 let p:S→aa.{u}:=fun i↦
  aq (ab x (RQ i.1.toOrd.1))
 apply aa.kT p (aq x)
 ·intro i j hij
  have ID:RQ i.1.toOrd.1<RQ j.1.toOrd.1:=
   RQ.strictMono (AP.symm.strictMono hij)
  have L6:RQ j.1.toOrd.1<x.af:=
   RQ.strictMono (CO.1 j.1.toOrd.2)
  have hv:=aH x ID.le L6.le
  have hi:RQ i.1.toOrd.1<
    (ab x (RQ j.1.toOrd.1)).af:=by
   rw[aA x L6.le]
   exact ID
  have hl:ab (ab x (RQ j.1.toOrd.1))
    (RQ i.1.toOrd.1)<ab x (RQ j.1.toOrd.1):=by
   rw[hv]
   exact(bx x ID L6.le).mpr i.2
  have h:=bO _ hi hl
  rw[hv]at h
  exact h
 ·intro i
  exact bO x (RQ.strictMono (CO.1 i.1.toOrd.2)) i.2
 ·intro b hb
  obtain⟨z,hz,It⟩:=bo hb
  obtain⟨a,ha,z7,hl⟩:=bb.mp hz
  let i:S:=⟨AP ⟨a.val,RV.strictMono ha⟩,by
   change ab x (RQ ((AP _).toOrd.1))<x
   simpa only[PO,PI,RZ,z7]
    using hl⟩
  refine⟨i, ?_⟩
  change b≤aq (ab x (RQ i.1.toOrd.1))
  simpa only[i,PO,PI,RZ,z7]
   using It
@[simp]
lemma kU(x:au.{u}):
  ag x x=(RO (aq x)):=by
 rw[vC,d2]
lemma b5(C x:au.{u}):
  (RO (aq x))≤ag C x:=by
 rw[←d2 x,dr]
 apply nc
 exact fun _ hi↦PP hi
lemma vD(x:au.{u}){a b:aa.{u}}
  (hab:a≤b)(hb:b≤x.af):
  aq (ab x a)≤aq (ab x b):=by
 have ha:a≤(ab x b).af:=by
  rw[aA x hb]
  exact hab
 simpa only[aH x hab hb]using
  a6 (ab x b) ha
lemma jK(x:au.{u})
  (S:Se x.af.val.ToType)
  (hS:∀i,ab x (RQ i.toOrd.1)<x→i∈S):
  ∀e∈aa.a2 (bH x S),aq x≤e:=by
 intro e he
 by_contra h
 have Gm:e<aq x:=PQ h
 obtain⟨z,hz,Od⟩:=bo Gm
 obtain⟨a,ha,z7,hl⟩:=bb.mp hz
 let j:S:=⟨AP ⟨a.val,RV.strictMono ha⟩,by
  apply hS
  simpa only[PO,PI,RZ,z7]
   using hl⟩
 let p:S→aa.{u}:=fun i↦
  aq (ab x (RQ i.1.toOrd.1))+1
 have hj:aq z+1≤e:=by
  rw[bL]at he
  apply aa.ej
   p j (aq z+1) 1 ?_ e he
  intro i L7
  have ID:RQ i.1.toOrd.1≤x.af:=
   (RQ.strictMono (CO.1 i.1.toOrd.2)).le
  have L8:a≤RQ i.1.toOrd.1:=by
   have hh:=RQ.monotone (AP.symm.monotone L7)
   simpa only[j,PO,PI,RZ]using hh
  change aq z+1≤aq (ab x (RQ i.1.toOrd.1))+1
  rw[←z7]
  exact L2 (vD x L8 ID) AE
 exact(Qb (aq z)).not_ge (hj.trans Od)
lemma bA(C x:au.{u}):
  ∀e∈aa.a2 (ag C x),aq x≤e:=by
 rw[dr]
 exact jK x _ (fun _ hi↦PP hi)
lemma mi{C x:au.{u}}{h:aa.{u}}
  (hh:h<ag C x):
  RQ (h.val+((RO (aq x))).val)≤ag C x:=
 aa.gQ hh
  (bA C x)
lemma kD(x:au.{u})
  (S:Se x.af.val.ToType)(hS:S.Nonempty):
  QN (bH x S).val:=by
 obtain⟨j,hj⟩:=hS
 have hs:∀e∈aa.a2 (bH x S),
   (1:aa.{u})≤e:=by
  rw[bL]
  exact aa.ej
   (fun i:S↦aq (ab x (RQ i.1.toOrd.1))+1)
   ⟨j,hj⟩ 1 1 (fun _ _↦Rv bot_le)
 obtain⟨q,hq⟩:=aa.jJ hs
 have sw:0<(bH x S).val:=
  RV.strictMono ((Qy:(0:aa.{u})<1).trans_le
   (md x S))
 have Ee:0<q:=by
  apply QL.mpr
  intro Oe
  rw[Oe,mul_zero]at hq
  exact sw.ne' hq
 rw[hq,aa.Cy,R0]
 exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 Ee
lemma lg(x:au.{u})
  (S:Se x.af.val.ToType):
  bH x S=1∨QN (bH x S).val:=by
 rcases S.eq_empty_or_nonempty with rfl | hS
 ·exact PP (sa x)
 ·exact PX (kD x S hS)
lemma mM(C x:au.{u}):
  ag C x=1∨QN (ag C x).val:=by
 rw[dr]
 exact lg x _
end au
namespace au
open Ordinal
lemma fU(C x:au.{u})
  (j:aR C x):
  ag C (ab x (RQ j.1.toOrd.1))=
   RQ (1+typeLT (Σₗ i:IR j,
    ((RO (aq (ab x (RQ i.1.1.toOrd.1))+1))).val.ToType)):=by
 let a:aa.{u}:=RQ j.1.toOrd.1
 have ha:a<x.af:=RQ.strictMono (CO.1 j.1.toOrd.2)
 rw[ft C (aA x ha.le)]
 let S:={i:a.val.ToType |
  ab (ab x a) (RQ i.toOrd.1)<
   ab x a∨
  ab (ab x a) (RQ i.toOrd.1)≤C}
 have hv (i:a.val.ToType):
   ab (ab x a) (RQ i.toOrd.1)=
    ab x (RQ i.toOrd.1):=
  aH x (RQ.strictMono (CO.1 i.toOrd.2)).le ha.le
 let f:S→IR j:=fun i↦
  ⟨⟨AP ⟨i.1.toOrd.1, CO.2 ((CO.1 i.1.toOrd.2).trans (RV.strictMono ha))⟩, by
    apply bm.mpr
    simp only[PO,PI]
    have h:=i.2
    change _∨_ at h
    rw[hv i.1]at h
    exact h.imp_left ((bx x
     (RQ.strictMono (CO.1 i.1.toOrd.2)) ha.le).mp)⟩,by
    change AP _<j.1
    apply AP.symm.lt_iff_lt.mp
    rw[PI]
    change i.1.toOrd.1<j.1.toOrd.1
    exact(CO.1 i.1.toOrd.2).trans_eq (R0 _)⟩
 have hf:St f:=by
  intro i k J1
  change AP _<AP _
  exact AP.strictMono (AP.symm.strictMono J1)
 have FM:Function.Surjective f:=by
  rintro⟨i,hij⟩
  have Li:i.1.toOrd.1<a.val:=by
   have h:=AP.symm.strictMono hij
   change i.1.toOrd.1<j.1.toOrd.1 at h
   exact h.trans_eq (R0 _).symm
  let i':a.val.ToType:=AP ⟨i.1.toOrd.1,Li⟩
  have uK:i'∈S:=by
   have hi:=bm.mp i.2
   change _∨_
   rw[hv i']
   simp only[i',PO,PI]
   exact hi.imp_left ((bx x
    (RQ.strictMono Li) ha.le).mpr)
  refine⟨⟨i',uK⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply AP.symm.injective
  apply Subtype.ext
  simp only[f,i',PO,PI]
 let e:S≃o IR j:=OrderIso.ofSurjective (Rg f hf) FM
 let W (i:S):=((RO (aq (ab (ab x a)
  (RQ i.1.toOrd.1))+1))).val.ToType
 let V (i:IR j):=((RO (aq (ab x
  (RQ i.1.1.toOrd.1))+1))).val.ToType
 change RQ (1+typeLT (Σₗ i:S,W i))=
  RQ (1+typeLT (Σₗ i:IR j,V i))
 apply Lt RQ
 congr 1
 apply Ordinal.kC W V e
 intro i
 change typeLT (W i)=typeLT (V (f i))
 simp only[W,V,PJ,f,PO,
  PI,hv]
lemma cA (C x : au.{u})
  (j:aR C x):
  ag C x=RQ
   ((ag C (ab x (RQ j.1.toOrd.1))).val +
     typeLT (Σₗ i:H3 j,
          ((RO (aq (ab x
            (RQ i.1.1.toOrd.1))+1))).val.ToType)):=by
 rw[fU,R0,
  gR,bL,
  Ordinal.jr _ j,PG]
lemma nr(C x:au.{u})
  (j:aR C x):
  RQ ((ag C
    (ab x (RQ j.1.toOrd.1))).val+
   ((RO (aq (ab x (RQ j.1.toOrd.1)) + 1))).val) ≤
     ag C x:=by
 rw[cA C x j]
 apply RQ.monotone
 apply PV
 simpa only[PJ]using
  (Ordinal.rg (fun i:H3 j↦
    ((RO (aq (ab x
      (RQ i.1.1.toOrd.1))+1))).val.ToType) ⟨j,le_refl j⟩)
lemma eG{C x y:au.{u}}
  (hy:y∈ai x)(lK:y≤C):
  RQ ((ag C y).val+((RO (aq y+1))).val)≤
   ag C x:=by
 obtain⟨a,ha,z7,_⟩:=aY.mp hy
 let j:aR C x:=
  ⟨AP ⟨a.val,RV.strictMono ha⟩,by
    apply bm.mpr
    right
    simpa only[PO,PI,RZ,z7]
     using lK⟩
 simpa only[j,PO,PI,RZ,z7]
  using nr C x j
lemma mj(C x:au.{u})(M:aa.{u})
  (hM:1≤M)
  (hm:∀i:aR C x,∃j:aR C x,
    i<j∧ag C (ab x (RQ j.1.toOrd.1))≤M):
  ag C x≤M:=by
 rw[gR,bL]
 apply RQ.monotone
 change 1+typeLT (Σₗ i:aR C x,
  ((RO (aq (ab x (RQ i.1.toOrd.1))+1))).val.ToType)≤M.val
 apply Ordinal.m2
 ·exact RV.monotone hM
 ·intro i
  obtain⟨j,hij,hj⟩:=hm i
  refine⟨j,hij, ?_⟩
  rw[fU]at hj
  exact RV.monotone hj
lemma cf(C x:au.{u})
  (M:aa.{u})(hM:1≤M)
  (hc:∀a<x.af,∃y∈ai x,a<y.af∧y≤C)
  (hb:∀y∈ai x,y≤C→ag C y≤M):
  ag C x≤M:=by
 apply mj C x M hM
 intro i
 obtain⟨y,hy,Lj,lK⟩:=hc (RQ i.1.toOrd.1)
  (RQ.strictMono (CO.1 i.1.toOrd.2))
 obtain⟨a,ha,z7,_⟩:=aY.mp hy
 have JZ:y.af=a:=by
  rw[←z7,aA x ha.le]
 let j:aR C x:=
  ⟨AP ⟨a.val,RV.strictMono ha⟩,by
    apply bm.mpr
    right
    simpa only[PO,PI,RZ,z7]
     using lK⟩
 refine⟨j, ?_, ?_⟩
 ·change i.1<AP _
  apply AP.symm.lt_iff_lt.mp
  rw[PI]
  change i.1.toOrd.1<a.val
  have h:=RV.strictMono Lj
  rw[R0,JZ]at h
  exact h
 ·simpa only[j,PO,PI,RZ,z7]
   using hb y hy lK
end au
namespace au
open Set Order
lemma fA(r:ℝ):
  (r:au.{u}).af≤RQ Co:=by
 rw[←cL]
 apply(bX _).trans
 rw[Real.aQ,aj.ly]
 apply max_le
 all_goals
  apply csSup_le'
  rintro _ ⟨q,⟨q,hq,rfl⟩,rfl⟩
  exact Order.add_one_le_of_lt (aj.Short.rN (q:aj.{u}))
lemma gj(r:ℝ){a:aa.{u}}
  (ha:a<(r:au.{u}).af):
  ab (r:au) a∈PE ((↑):Do→au.{u}):=by
 apply fR.mp
 rw[aA _ ha.le]
 exact ha.trans_le (fA r)
lemma eH(r:ℝ)(a:aa.{u}):
  ab (r:au.{u}) a∈PE ((↑):ℝ→au.{u}):=by
 by_cases ha:a<(r:au.{u}).af
 ·obtain⟨q,hq⟩:=gj r ha
  refine⟨(q.toRat:ℝ), ?_⟩
  simpa only[R5]using hq
 ·rw[bg _ (PM ha)]
  exact⟨r,rfl⟩
end au
namespace aj
lemma bD(g:aj.{u})[Short g][ak g]:
  R8 g=Real.aM g.dW.toRat:=by
 rw[R5]
 exact(au.tB g).symm
lemma wy(g:aj.{u})[Short g][ak g](s:ℝ):
  (g.dW.toRat:ℝ)<s↔g<(s:aj):=by
 rw[←RU,bD g,au.cL]
 exact RY.symm
lemma wz(s:ℝ)(g:aj.{u})[Short g][ak g]:
  s<(g.dW.toRat:ℝ)↔(s:aj)<g:=by
 rw[←RU,bD g,au.cL]
 exact RY.symm
lemma da.xm{g x:aj.{u}}[Short g][ak g][ak x]
  {s:ℝ}(h:da (s:aj) g):da ((s:aj)*(RO x)) (g*(RO x)):=by
 have FH {a:aj.{u}} [Short a] [ak a] (ha:a∈(RS .left g)):(a.dW.toRat:ℝ)<s:=by
  have:=RT ha
  have:=aj.Short.aw ha
  apply(wy a s).mpr
  rw[←RU,Qp,RW]
  exact h.1 a ha
 have FI {a:aj.{u}} [Short a] [ak a] (ha:a∈(RS .right g)):s<(a.dW.toRat:ℝ):=by
  have:=RT ha
  have:=aj.Short.aw ha
  apply(wz s a).mpr
  rw[←RU,Qp,RW]
  exact h.2 a ha
 constructor
 ·rw[b9]
  rintro(_ | _) a ha b hb
  ·have:=RT ha;have:=RT hb
   have:=aj.Short.aw ha
   have Nh:=FH ha
   have Lk:(a.dW.toRat:ℝ)<(g.dW.toRat:ℝ):=by
    apply RY.mp
    rw[←bD a,←bD g]
    exact RU.mpr (ak.c1 ha)
   simp only[aC.rI]at hb
   rw[du]at hb
   rcases hb with hb | ⟨r,hr,w,hw,rfl⟩
   ·obtain rfl:=Qc.mp hb
    rw[←RW]
    apply Qq
    have ht:=Qx (RY.mpr Nh)
     (au.a4 (R8 x))
    simpa only[aN,au.eL,au.lL,au.gn,
     au.en,au.cL,bD a,
     au.ur,mul_zero,PH,QC,R5]using ht
   ·have:=RT ha;have:=RT hw
    have gW:0<s-(a.dW.toRat:ℝ):=PC.mpr Nh
    have ht:=au.a0
     (((g.dW.toRat:ℝ)-(a.dW.toRat:ℝ))*(r.toRat:ℝ)) gW
     (RU.mpr (ak.c1 hw))
    rw[←RW]
    apply Qq
    simp only[aN,au.eL,au.lL,au.gn,
     au.en,au.cL,au.cx,
     bD a,bD g,R5]
    simp only[Sd,R4,R5]at ht
    nlinarith only[ht]
  ·have:=RT ha;have:=RT hb
   have:=aj.Short.aw ha
   have Of:(g.dW.toRat:ℝ)<(a.dW.toRat:ℝ):=by
    apply RY.mp
    rw[←bD a,←bD g]
    exact RU.mpr (ak.cF ha)
   simp only[aC.rI]at hb
   rw[de]at hb
   obtain⟨r,hr,w,hw,rfl⟩:=hb
   have:=RT ha;have:=RT hw
   have DC:(0:ℝ)<r.toRat:=Rat.cast_pos.2 (Dyadic.qn.2 hr)
   have gW:0<((a.dW.toRat:ℝ)-(g.dW.toRat:ℝ))*r.toRat:=
    Qv (PC.mpr Of) DC
   have ht:=au.a0
    ((a.dW.toRat:ℝ)-s) gW (RU.mpr (ak.cF hw))
   rw[←RW]
   apply Qq
   simp only[aN,au.eL,au.lL,au.gn,
    au.en,au.cL,au.cx,
    bD a,bD g,R5]
   simp only[Sd,R4,R5]at ht
   nlinarith only[ht]
 ·rw[b9]
  rintro(_ | _) a ha b hb
  ·have:=RT ha;have:=RT hb
   have:=aj.Short.aw ha
   have Lk:(a.dW.toRat:ℝ)<(g.dW.toRat:ℝ):=by
    apply RY.mp
    rw[←bD a,←bD g]
    exact RU.mpr (ak.c1 ha)
   simp only[aC.pK,aC.rH]at hb
   rw[de]at hb
   obtain⟨r,hr,w,hw,rfl⟩:=hb
   have:=RT ha;have:=RT hw
   have DC:(0:ℝ)<r.toRat:=Rat.cast_pos.2 (Dyadic.qn.2 hr)
   have gW:0<((g.dW.toRat:ℝ)-(a.dW.toRat:ℝ))*r.toRat:=
    Qv (PC.mpr Lk) DC
   have ht:=au.a0
    (s-(a.dW.toRat:ℝ)) gW (RU.mpr (ak.cF hw))
   rw[←RW]
   apply Qq
   simp only[aN,au.eL,au.lL,au.gn,
    au.en,au.cL,au.cx,
    bD a,bD g,R5]
   simp only[Sd,R4,R5]at ht
   nlinarith only[ht]
  ·have:=RT ha;have:=RT hb
   have:=aj.Short.aw ha
   have Ni:=FI ha
   simp only[aC.pK,aC.pJ]at hb
   rw[du]at hb
   rcases hb with hb | ⟨r,hr,w,hw,rfl⟩
   ·obtain rfl:=Qc.mp hb
    rw[←RW]
    apply Qq
    have ht:=Qx (RY.mpr Ni)
     (au.a4 (R8 x))
    simpa only[aN,au.eL,au.lL,au.gn,
     au.en,au.cL,bD a,
     au.ur,mul_zero,PH,QC,R5]using ht
   ·have:=RT ha;have:=RT hw
    have gW:0<(a.dW.toRat:ℝ)-s:=PC.mpr Ni
    have ht:=au.a0
     (((a.dW.toRat:ℝ)-(g.dW.toRat:ℝ))*(r.toRat:ℝ)) gW
     (RU.mpr (ak.c1 hw))
    rw[←RW]
    apply Qq
    simp only[aN,au.eL,au.lL,au.gn,
     au.en,au.cL,au.cx,
     bD a,bD g,R5]
    simp only[Sd,R4,R5]at ht
    nlinarith only[ht]
end aj
namespace au
open aj
lemma jd{r:ℝ}{q:Do}
  (h:ab (r:au.{u}) (q:au).af=(q:au))
  (x:au.{u}):ab ((r:au)*(RO x))
    ((q:au)*(RO x)).af=(q:au)*(RO x):=by
 have hb:(q:au.{u}).af≤(r:au).af:=by
  have ht:=aE (r:au.{u}) (q:au).af
  rwa[h]at ht
 have hf:da (r:aj.{u}) (q:aj):=by
  constructor
  ·intro a ha
   have:=RT ha
   have z6:(mk a).af<(q:au.{u}).af:=by
    have ht:=(bX a).trans_lt (aj.bz ha)
    rw[aj.f5]at ht
    rw[au.f5]
    exact ht
   have Ll:mk a<(q:au.{u}):=by
    simpa only[cx]using mk_lt_mk.mpr (ak.c1 ha)
   have L9:mk a<(r:au.{u}):=
    (cD hb z6).mp (by rwa[h])
   rw[←mk_le_mk,cL]
   exact L9.not_ge
  ·intro a ha
   have:=RT ha
   have z6:(mk a).af<(q:au.{u}).af:=by
    have ht:=(bX a).trans_lt (aj.bz ha)
    rw[aj.f5]at ht
    rw[au.f5]
    exact ht
   have GU:(q:au.{u})< mk a:=by
    simpa only[cx]using mk_lt_mk.mpr (ak.cF ha)
   have Kh:(r:au.{u})< mk a:=
    (cE hb z6).mp (by rwa[h])
   rw[←mk_le_mk,cL]
   exact Kh.not_ge
 have ht:=(hf.xm (x:=x.out)).bV
 simpa only[gn,cL,cx,en,out_eq]using ht
lemma cv{r:ℝ}{y:au.{u}}
  (h:ab (r:au) y.af=y)(x:au.{u}):
  ab ((r:au)*(RO x)) (y*(RO x)).af=y*(RO x):=by
 have hb:y.af≤(r:au.{u}).af:=by
  have ht:=aE (r:au.{u}) y.af
  rwa[h]at ht
 obtain sO | he:=hb.lt_or_eq
 ·obtain⟨q,hq⟩:=gj r sO
  rw[h]at hq
  rw[←hq]at h⊢
  exact jd h x
 ·have hy:y=(r:au.{u}):=by
   rw[he,a1]at h
   exact h.symm
  rw[hy,a1]
lemma dz(r:ℝ)(hr:0<r)(x:au.{u}):
  ab ((r:au)*(RO x)) ((RO x)).af=(RO x):=by
 have hf:da (r:aj.{u}) 1:=by
  constructor
  ·intro a ha
   have he:a=0:=by simpa only[Aa,Qc]using ha
   subst a
   have uM:(0:aj.{u})<(r:aj):=Real.iW.2.trans_lt (Real.kr.2 hr)
   exact uM.not_ge
  ·intro a ha
   simp only[zD,Set.mem_empty_iff_false]at ha
 have ht:=(hf.xm (x:=x.out)).bV
 simpa only[gn,cL,mk_one,en,out_eq,PR]using ht
end au
namespace au
open Set aj
lemma sb{x p s:au.{u}}
  (hs:x.support⊆If s)(hp:p.af<x.af):s<(p-x).wlog:=by
 by_contra hn
 have hg:(p-x).wlog≤ s:=PM hn
 have kL:ab p x.af=x:=by
  have hh:x.support⊆If (p-x).wlog:=fun j hj↦hg.trans_lt (hs hj)
  simpa only[←QY,add_sub_cancel_left]using
   bG hh
 have hb:x.af≤p.af:=by
  rw[←kL]
  exact aE p _
 exact hp.not_ge hb
lemma bk{x p s:au.{u}}
  (hs:x.support⊆If s)(hp:p.af<x.af)(r:ℝ):
  (r:au)*(RO s)< |p-x| :=by
 have oI:p-x≠0:=by
  intro he
  exact hp.ne (Lt af (sub_eq_zero.mp he))
 have hv:(RO s)<ᵥ p-x:=by
  rw[←fy (fi _) oI,g4]
  exact sb hs hp
 obtain⟨n,hn⟩:=exists_nat_gt r
 have p5:(r:au.{u})≤(n:au):=by
  rw[←Real.cp];exact Real.cy.2 hn.le
 have hg:=(ArchimedeanClass.mk_lt_mk.mp (mX.mp hv)) n
 have Og:(n:au)*(RO s)< |p-x| :=by
  simpa only[Ax,QR]using hg
 exact(Qu p5 (b0 s)).trans_lt Og
lemma b2{K a b:au.{u}}
  (hp:ab a b.af=b)
  (hL:∀p∈av K,p+b<K+a)
  (hR:∀p∈ai K,K+a<p+b):
  ab (K+a) (K+b).af=K+b:=by
 have Jt:=dv (s:=av K) (t:=ai K)
  (H:=aT K)
 have Ju:=dv (s:=av b) (t:=ai b)
  (H:=aT b)
 generalize_proofs at Jt Ju
 rw[aX]at Jt Ju
 let k:aj.{u}:=(RP (RR (out '' av K) (out '' ai K)) (by first | trivial | assumption | aesop))
 let f:aj.{u}:=(RP (RR (out '' av b) (out '' ai b)) (by first | trivial | assumption | aesop))
 have:ak k:=by assumption
 have:ak f:=by assumption
 change K=mk k at Jt
 change b=mk f at Ju
 have Bw:da a.out f:=by
  constructor
  ·intro p BV
   rw[bd]at BV
   obtain⟨p,BV,rfl⟩:=BV
   have Dw:=aP hp BV
   rw[←mk_le_mk,out_eq,out_eq]
   exact(ax.mp Dw).2.not_ge
  ·intro p BV
   rw[a7]at BV
   obtain⟨p,BV,rfl⟩:=BV
   have Dw:=ay hp BV
   rw[←mk_le_mk,out_eq,out_eq]
   exact(al.mp Dw).2.not_ge
 have hf:da (k+a.out) (k+f):=by
  constructor
  ·intro z hz
   rw[e4]at hz
   rcases hz with⟨p,AL,rfl⟩ | ⟨p,BV,rfl⟩
   ·rw[bd]at AL
    obtain⟨p,AL,rfl⟩:=AL
    rw[←mk_le_mk,eL,eL,out_eq,out_eq,←Jt,←Ju]
    exact(hL p AL).not_ge
   ·have:=RT BV
    have Dw:p<a.out:=by
     rw[←mk_lt_mk,Qp,mk_le_mk]
     exact Bw.1 p BV
    exact(PW Dw k).not_ge
  ·intro z hz
   rw[e4]at hz
   rcases hz with⟨p,AL,rfl⟩ | ⟨p,BV,rfl⟩
   ·rw[a7]at AL
    obtain⟨p,AL,rfl⟩:=AL
    rw[←mk_le_mk,eL,eL,out_eq,out_eq,←Jt,←Ju]
    exact(hR p AL).not_ge
   ·have:=RT BV
    have EK:a.out<p:=by
     rw[←mk_lt_mk,Qp,mk_le_mk]
     exact Bw.2 p BV
    exact(PW EK k).not_ge
 have ht:=hf.bV
 simpa only[eL,out_eq,←Jt,←Ju]using ht
lemma bq(K:au.{u})(u:au.{u})
  (hK:K.support⊆If u){r s:ℝ}
  (hp:ab (r:au.{u}) (s:au).af=(s:au)):
  ab (K+(r:au)*(RO u)) (K+(s:au)*(RO u)).af=
   K+(s:au)*(RO u):=by
 apply b2
  (cv hp u)
 ·intro p AL
  have gW:=bk hK
   (aD AL) (s-r)
  rw[abs_of_neg (sub_neg.mpr (ax.mp AL).2),neg_sub,
   R4]at gW
  nlinarith only[gW]
 ·intro p AL
  have gW:=bk hK
   (ar AL) (r-s)
  rw[Qt (PC.mpr (al.mp AL).2),
   R4]at gW
  nlinarith only[gW]
lemma i2{r t:ℝ}
  (hb:(r:au.{u}).af=RQ Co)(AX:r<t):
  ∃s:ℝ,(s:au.{u})∈ai (r:au.{u})∧s<t:=by
 obtain⟨q,Oh,Oi⟩:=iV AX
 have Oj:(q:au.{u}).af<(r:au.{u}).af:=by
  rw[hb]
  exact nb q
 have Ma:(r:au.{u})<(q:au.{u}):=by
  rw[←R5]
  exact RY.mpr Oh
 obtain⟨a,ha,Kh,Ll⟩:=d0 Oj Ma
 obtain⟨s,hs⟩:=eH r a
 refine⟨s, ?_, ?_⟩
 ·rw[hs]
  exact aY.mpr ⟨a,ha,rfl,Kh⟩
 ·have Ol:s≤(q.toRat:ℝ):=by
   apply Real.cy.mp
   rw[R5,hs]
   exact Ll
  exact Ol.trans_lt Oi
lemma lR(K u:au.{u})
  (hK:K.support⊆If u){r t:ℝ}
  (hb:(r:au.{u}).af=RQ Co)(AX:r<t):
  ∃s:ℝ,K+(s:au)*(RO u)∈ai (K+(r:au)*(RO u))∧
   s<t:=by
 obtain⟨s,hs,Ep⟩:=i2 hb AX
 refine⟨s,al.mpr ⟨?_, ?_⟩,Ep⟩
 ·exact bq K u hK
   (al.mp hs).1
 ·exact PW (Qx (al.mp hs).2
   (a4 u)) K
lemma ds (K u:au.{u})
  (hK:K.support⊆If u)(r:ℝ):
  (K+(r:au)*(RO u)).support⊆H3 u:=by
 intro i hi
 rcases eC hi with hi | hi
 ·exact Set.mem_Ici.mpr (Set.mem_Ioi.mp (hK hi)).le
 ·have hm:((r:au.{u})*(RO u)).aV=
    ah.single u r:=
   nW (ah.iM u r)
  have uK:i∈(ah.single u r).support:=by
   rw[←hm,gM]
   exact hi
  have he:=ah.support_single_subset uK
  exact le_of_eq (Qc.mp he).symm
lemma ml(K u:au.{u})
  (hK:K.support⊆If u)(r:ℝ){p:au.{u}}
  (hp:p∈ai (K+(r:au)*(RO u))):
  ∃δ:ℝ,0<δ∧(δ:au)*(RO u)<p-(K+(r:au)*(RO u)):=by
 let x:=K+(r:au)*(RO u)
 have Mb:x<p:=(al.mp hp).2
 have oI:p-x≠0:=sub_ne_zero.mpr (ne_of_gt Mb)
 have hv:(RO u)≤ᵥ p-x:=by
  rw[←mY (fi _) oI,g4]
  exact mJ (ds K u hK r)
   (ar hp)
 obtain⟨n,hn⟩:=ArchimedeanClass.mk_le_mk.mp (wF.mp hv)
 have LU:(RO u)≤(n:au)*(p-x):=by
  simpa only[Ax,Qt (PC.mpr Mb),QR]using hn
 have hd:0<(n:ℝ)+1:=by positivity
 refine⟨((n:ℝ)+1)⁻¹,inv_pos.mpr hd, ?_⟩
 have Om:0<((n:au)+1):=by positivity
 have hh:(RO u)<((n:au)+1)*(p-x):=by
  nlinarith only[LU,PC.mpr Mb]
 rw[Real.gA,Real.e8,Real.cp,
  R9]
 calc
  ((n:au)+1)⁻¹*(RO u)=(RO u)/((n:au)+1):=by ring
  _<p-x:=(div_lt_iff₀ Om).mpr (by simpa only[H4]using hh)
lemma jX(K u:au.{u})
  (hK:K.support⊆If u){r:ℝ}
  (hb:(r:au.{u}).af=RQ Co){p:au.{u}}
  (hp:p∈ai (K+(r:au)*(RO u))):
  ∃s:ℝ,K+(s:au)*(RO u)∈ai (K+(r:au)*(RO u))∧
   2*((K+(s:au)*(RO u))-(K+(r:au)*(RO u)))<
    p-(K+(r:au)*(RO u)):=by
 obtain⟨δ,hd,gW⟩:=ml K u hK r hp
 obtain⟨s,hs,Ep⟩:=lR K u hK hb
  (show r<r+δ/2 by linarith)
 refine⟨s,hs, ?_⟩
 have Mc:(s:au.{u})<(r:au)+(δ:au)/2:=by
  have hh:=RY.mpr Ep
  simpa using hh
 have GV:=Qx Mc (a4 u)
 nlinarith only[gW,GV]
end au
namespace au
open Set aj
lemma dP{r:ℝ}(hr:0<r)
  {x a:au.{u}}(ha:a∈av ((RO x))):a<(r:au)*(RO x):=by
 obtain rfl | ⟨v,hv,n,GW⟩:=bt ha
 ·exact Qv (Sc.mpr hr) (a4 x)
 apply GW.trans_lt
 have ht:=a0 (n:ℝ) hr (ax.mp hv).2
 simpa only[Real.cp]using ht
lemma jL{r s:ℝ}
  (hr:0<r)(Aw:r<s)
  (hp:ab (s:au.{u}) (r:au).af=(r:au))
  {x a:au.{u}}(ha:a∈av ((RO x))):
  ab ((s:au)*(RO x)) ((r:au)*(RO x)+a).af=
   (r:au)*(RO x)+a:=by
 have kL:=cv hp x
 have hV:=dP (PC.mpr Aw) ha
 rw[R4,Qf]at hV
 have gW:(r:au)*(RO x)+a<(s:au)*(RO x):=by
  linarith only[hV]
 have DB:=bh (a4 x) ha
 have Fa:0≤(r:au.{u})*(RO x):=
  mul_nonneg (Real.fw.mpr hr.le) (b0 x)
 have hL:∀z∈(· +a)'' av ((r:au)*(RO x))∪
   ((r:au)*(RO x)+·)'' av a,z<(s:au)*(RO x):=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·exact(Q9 (ax.mp hp).2 a).trans gW
  ·exact(PW (ax.mp hp).2 _).trans gW
 have hR:∀z∈(· +a)'' ai ((r:au)*(RO x))∪
   ((r:au)*(RO x)+·)'' ai a,(s:au)*(RO x)<z:=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·have ht:=ay kL hp
   exact(al.mp ht).2.trans_le (PU DB)
  ·have Hy:=ay
    (ax.mp ha).1 hp
   have On:=ay
    (dz s (hr.trans Aw) x) Hy
   exact(al.mp On).2.trans_le (Rv Fa)
 have ht:=bK
  (H:=fun z hz w hw↦(hL z hz).trans (hR w hw)) hL hR
 rw[←fN ((r:au)*(RO x)) a]at ht
 exact ht
lemma jM{r s:ℝ}
  (hs:0<s)(Cz:s<r)
  (hp:ab (s:au.{u}) (r:au).af=(r:au))
  {x a:au.{u}}(ha:a∈av ((RO x))):
  ab ((s:au)*(RO x)) ((r:au)*(RO x)-a).af=
   (r:au)*(RO x)-a:=by
 have kL:=cv hp x
 have hV:=dP (PC.mpr Cz) ha
 rw[R4,Qf]at hV
 have gW:(s:au)*(RO x)<(r:au)*(RO x)-a:=by
  linarith only[hV]
 have DB:=bh (a4 x) ha
 have IE:0<(s:au.{u})*(RO x):=
  Qv (Sc.mpr hs) (a4 x)
 have hL:∀z∈(· +-a)'' av ((r:au)*(RO x))∪
   ((r:au)*(RO x)+·)'' av (-a),z<(s:au)*(RO x):=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·have ht:=aP kL hp
   exact(add_le_of_nonpos_right (neg_nonpos.mpr DB)).trans_lt
    (ax.mp ht).2
  ·rw[pZ]at hp
   obtain⟨p,hp,rfl⟩:=hp
   have Hy:=ay
    (ax.mp ha).1 hp
   have Oo:=ay
    (dz r (hs.trans Cz) x) Hy
   have ht:=sub_neg.mpr (al.mp Oo).2
   simpa only[P8]using ht.trans IE
 have hR:∀z∈(· +-a)'' ai ((r:au)*(RO x))∪
   ((r:au)*(RO x)+·)'' ai (-a),(s:au)*(RO x)<z:=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·have ht:=sub_lt_sub_right (al.mp hp).2 a
   simpa only[P8]using gW.trans ht
  ·rw[l8]at hp
   obtain⟨p,hp,rfl⟩:=hp
   have ht:=sub_lt_sub_left (ax.mp hp).2 ((r:au)*(RO x))
   simpa only[P8]using gW.trans ht
 have ht:=bK
  (H:=fun z hz w hw↦(hL z hz).trans (hR w hw)) hL hR
 rw[←fN ((r:au)*(RO x)) (-a)]at ht
 simpa only[P8]using ht
end au
namespace au
open Set
lemma cR
  {K a b s:au.{u}}(hK:K.support⊆If s)
  (hp:ab a b.af=b)(r:ℝ)
  (hab: |a-b| ≤(r:au)*(RO s)):
  ab (K+a) (K+b).af=K+b:=by
 apply b2 hp
 ·intro p AL
  have hg:=hab.trans_lt (bk hK
   (aD AL) r)
  rw[abs_of_neg (sub_neg.mpr (ax.mp AL).2),neg_sub]at hg
  have hb:=neg_abs_le (a-b)
  linarith only[hb,hg]
 ·intro p AL
  have hg:=hab.trans_lt (bk hK
   (ar AL) r)
  rw[Qt (PC.mpr (al.mp AL).2)]at hg
  have hb:=(le_abs_self (a-b)).trans_lt hg
  linarith only[hb]
lemma fW{r s:ℝ}
  (Cz:s<r)
  (hp:ab (s:au.{u}) (r:au).af=r)
  {x a:au.{u}}(ha:a∈av ((RO x))):
  ab ((s:au)*(RO x)) ((r:au)*(RO x)-a).af=
   (r:au)*(RO x)-a:=by
 by_cases hs:0<s
 ·exact jM hs Cz hp ha
 have hr:r≤0:=by
  by_contra hn
  have Fa:(0:au.{u})<(r:au):=
   Sc.mpr (PQ hn)
  have hz:=aP hp (bw Fa)
  exact hs (Sc.mp (ax.mp hz).2)
 obtain hr | rfl:=hr.lt_or_eq
 ·have Ki:ab ((-s:ℝ):au.{u})
    (((-r:ℝ):au.{u})).af=((-r:ℝ):au.{u}):=by
   simpa only[R3,ch]using d8 hp
  have ht:=jL (neg_pos.mpr hr)
   (neg_lt_neg_iff.mpr Cz) Ki ha
  have Jv:=d8 ht
  rw[←ch (((-r:ℝ):au.{u})*(RO x)+a)]at Jv
  simpa only[R3,neg_mul,neg_add_rev,PY,P8,
   Fg]using Jv
 ·have kL:=dz (-s) (by linarith) x
  have yZ:=dH kL (ax.mp ha).1
  have ht:=d8 yZ
  simpa only[R3,neg_mul,ch,PY,
   Real.ca,zero_mul,zero_sub]using ht
lemma fl
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}
  (Cz:s<r)
  (hp:ab (s:au.{u}) (r:au).af=r)
  {a:au.{u}}(ha:a∈av ((RO x))):
  ab (K + (s : au) * (RO x))
   (K+((r:au)*(RO x)-a)).af=
      K+((r:au)*(RO x)-a):=by
 apply cR hK
  (fW Cz hp ha) (r-s)
 have hV:=dP (PC.mpr Cz) ha
 have DB:=bh (a4 x) ha
 rw[R4,Qf]at hV⊢
 rw[abs_of_neg (by linarith only[hV])]
 linarith only[DB]
lemma aI
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}
  (Cz:s<r)
  (hp:ab (s:au.{u}) (r:au).af=r)
  {a:au.{u}}(ha:a∈av ((RO x))):
  K+((r:au)*(RO x)-a)∈ai (K+(s:au)*(RO x)):=by
 apply al.mpr
 refine⟨fl K x hK Cz hp ha,
  ?_⟩
 have ht:=dP (PC.mpr Cz) ha
 rw[R4,Qf]at ht
 linarith only[ht]
lemma gS(K s:au.{u})
  (hK:K.support⊆If s){w:au.{u}}
  (hw:w∈ai (K-(RO s))):
  K≤w∨∃v∈av s,∃n:ℕ,K-(n:au)*(RO v)≤w:=by
 rw[P8]at hw
 rcases bT hw with⟨p,hp,BS⟩ | ⟨p,hp,BS⟩
 ·left
  have hg:=bk hK
   (ar hp) (1:ℝ)
  rw[R9,PR,
   Qt (PC.mpr (al.mp hp).2)]at hg
  linarith only[hg,BS]
 ·rw[l8]at hp
  obtain⟨a,ha,rfl⟩:=hp
  rcases bt ha with rfl | ⟨v,hv,n,GW⟩
  ·left
   simpa using BS
  ·exact PX ⟨v,hv,n,(sub_le_sub_left GW K).trans
    (by simpa only[P8]using BS)⟩
lemma pl(K s:au.{u})
  (hK:K.support⊆If s):K∈ai (K-(RO s)):=by
 have ht:=aI K s hK
  (r:=(0:ℝ)) (s:=(-1:ℝ)) (by norm_num) (by simp)
  (bw (a4 s))
 simpa[P8]using ht
end au
namespace au
open Set
lemma kE{r:ℝ}
  (hr:(r:au.{u}).af<RQ Co):
  ∃s:ℝ,(s:au.{u})=bs (r:au.{u}):=by
 have hf:(bs (r:au.{u})).af<RQ Co:=by
  rw[eV]
  obtain⟨n,hn⟩:=aa.lt_omega0.mp hr
  rw[hn]
  exact_mod_cast aa.natCast_lt_omega0 (n+1)
 obtain⟨q,hq⟩:=fR.mp hf
 refine⟨(q.toRat:ℝ), ?_⟩
 simpa only[R5]using hq
lemma j8{r:ℝ}
  (hr:(r:au.{u}).af<RQ Co):
  ∃s:ℝ,(s:au.{u})=aW (r:au.{u}):=by
 have hf:(aW (r:au.{u})).af<RQ Co:=by
  rw[db]
  obtain⟨n,hn⟩:=aa.lt_omega0.mp hr
  rw[hn]
  exact_mod_cast aa.natCast_lt_omega0 (n+1)
 obtain⟨q,hq⟩:=fR.mp hf
 refine⟨(q.toRat:ℝ), ?_⟩
 simpa only[R5]using hq
end au
namespace au
open Set aj
lemma se{x y z:au.{u}}
  (hz:z∈av (x*y)):
  (∃a∈av x,∃b∈av y,z≤a*y+x*b-a*b)∨
    (∃a∈ai x,∃b∈ai y,z≤a*y+x*b-a*b):=by
 have hx:=dv (s:=av x) (t:=ai x)
  (H:=aT x)
 have hy:=dv (s:=av y) (t:=ai y)
  (H:=aT y)
 generalize_proofs at hx hy
 rw[aX]at hx hy
 let g:aj.{u}:=(RP (RR (out '' av x) (out '' ai x)) (by first | trivial | assumption | aesop))
 let f:aj.{u}:=(RP (RR (out '' av y) (out '' ai y)) (by first | trivial | assumption | aesop))
 have:ak g:=by assumption
 have:ak f:=by assumption
 change x=mk g at hx
 change y=mk f at hy
 have t6:mk (g*f)=x*y:=by rw[gn,←hx,←hy]
 have qR:=aD hz
 have sW:=(ax.mp hz).2
 have hn:¬da z.out (g*f):=by
  intro h
  have hb:=h.dX
  exact qR.not_ge (by simpa only[t6,out_eq]using hb)
 rw[kZ]at hn
 rcases hn with⟨v,hv,Eb⟩ | ⟨v,hv,FD⟩
 ·have hm:∃v∈(RS .left (g*f)),z.out≤v:=⟨v,hv,Eb⟩
  rw[tq]at hm
  obtain⟨p,a,ha,b,hb,hab⟩:=hm
  cases p
  ·simp only[aC.rI]at hb
   rw[bd]at ha hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine PP ⟨a,ha,b,hb, ?_⟩
   simpa only[aN,eL,lL,gn,out_eq,←hx,←hy]using
    mk_le_mk.mpr hab
  ·simp only[aC.rI]at hb
   rw[a7]at ha hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine PX ⟨a,ha,b,hb, ?_⟩
   simpa only[aN,eL,lL,gn,out_eq,←hx,←hy]using
    mk_le_mk.mpr hab
 ·have:=RT hv
  have ht:=mk_lt_mk.mpr ((ak.cF hv).trans_le FD)
  have vg:x*y<z:=by simpa only[t6,out_eq]using ht
  exact Qm (sW.not_gt vg)
lemma rz{x y z:au.{u}}
  (hz:z∈ai (x*y)):
  (∃a∈av x,∃b∈ai y,a*y+x*b-a*b≤z)∨
    (∃a∈ai x,∃b∈av y,a*y+x*b-a*b≤z):=by
 have hx:=dv (s:=av x) (t:=ai x)
  (H:=aT x)
 have hy:=dv (s:=av y) (t:=ai y)
  (H:=aT y)
 generalize_proofs at hx hy
 rw[aX]at hx hy
 let g:aj.{u}:=(RP (RR (out '' av x) (out '' ai x)) (by first | trivial | assumption | aesop))
 let f:aj.{u}:=(RP (RR (out '' av y) (out '' ai y)) (by first | trivial | assumption | aesop))
 have:ak g:=by assumption
 have:ak f:=by assumption
 change x=mk g at hx
 change y=mk f at hy
 have t6:mk (g*f)=x*y:=by rw[gn,←hx,←hy]
 have qR:=ar hz
 have sW:=(al.mp hz).2
 have hn:¬da z.out (g*f):=by
  intro h
  have hb:=h.dX
  exact qR.not_ge (by simpa only[t6,out_eq]using hb)
 rw[kZ]at hn
 rcases hn with⟨v,hv,Eb⟩ | ⟨v,hv,FD⟩
 ·have:=RT hv
  have ht:=mk_lt_mk.mpr (Eb.trans_lt (ak.c1 hv))
  have vg:z<x*y:=by simpa only[t6,out_eq]using ht
  exact Qm (sW.not_gt vg)
 ·have hm:∃v∈(RS .right (g*f)),v≤z.out:=⟨v,hv,FD⟩
  rw[tq]at hm
  obtain⟨p,a,ha,b,hb,hab⟩:=hm
  cases p
  ·simp only[aC.pK,aC.rH]at hb
   rw[bd]at ha
   rw[a7]at hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine PP ⟨a,ha,b,hb, ?_⟩
   simpa only[aN,eL,lL,gn,out_eq,←hx,←hy]using
    mk_le_mk.mpr hab
  ·simp only[aC.pK,aC.pJ]at hb
   rw[a7]at ha
   rw[bd]at hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine PX ⟨a,ha,b,hb, ?_⟩
   simpa only[aN,eL,lL,gn,out_eq,←hx,←hy]using
    mk_le_mk.mpr hab
end au
namespace au
open Set aj
lemma ij{r:ℝ}(hr:0≤r)
  {x a:au.{u}}(ha:a∈av ((RO x))):
  ∃b∈av ((RO x)),(r:au)*a≤b:=by
 obtain rfl | ⟨v,hv,n,GW⟩:=bt ha
 ·exact⟨0,bw (a4 x),by simp⟩
 obtain⟨m,hm⟩:=exists_nat_gt (r*(n:ℝ))
 refine⟨(m:au)*(RO v),bj hv m, ?_⟩
 have p5:(r:au.{u})*(n:au)≤(m:au):=by
  rw[←Real.cp,←Real.cp,←Sd]
  exact Real.cy.2 hm.le
 calc
  (r:au)*a≤(r:au)*((n:au)*(RO v)):=
    RK GW (Real.fw.mpr hr)
  _=((r:au)*(n:au))*(RO v):=(QJ _ _ _).symm
  _≤(m:au)*(RO v):=Qu p5 (b0 v)
lemma t7(n:ℕ):
  Real.aM ((2:ℝ)⁻¹^n)=(2:au.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qs,Sd,ih,Real.gA]
  norm_num only[Real.f2]
  rw[Qs]
lemma m3{r:ℝ}(hr:0<r)
  {x a:au.{u}}(ha:a∈ai ((RO x))):
  ∃b∈ai ((RO x)),b≤(r:au)*a:=by
 obtain⟨v,hv,n,Md⟩:=cm ha
 have sw:0<r*(2:ℝ)⁻¹^n:=Qv hr (by positivity)
 obtain⟨m,hm⟩:=exists_pow_lt_of_lt_one sw (show(2:ℝ)⁻¹<1 by norm_num)
 refine⟨(2:au)⁻¹^m*(RO v),gP hv m, ?_⟩
 have p5:(2:au.{u})⁻¹^m≤(r:au)*(2:au)⁻¹^n:=by
  have ht:=Real.cy.mpr hm.le
  simpa only[Sd,t7]using ht
 calc
  (2:au)⁻¹^m*(RO v)≤((r:au)*(2:au)⁻¹^n)*(RO v):=
    Qu p5 (b0 v)
  _=(r:au)*((2:au)⁻¹^n*(RO v)):=QJ _ _ _
  _≤(r:au)*a:=
   RK Md (Real.fw.mpr hr.le)
lemma hO{r:ℝ}{x a:au.{u}}
  (ha:a∈ai ((RO x))):(r:au)*(RO x)<a:=by
 obtain⟨n,hn⟩:=exists_nat_gt r
 have p5:(r:au.{u})≤(n:au):=by
  rw[←Real.cp];exact Real.cy.2 hn.le
 exact(Qu p5 (b0 x)).trans_lt
  (cH ha n)
lemma jb{r:ℝ}{c:au.{u}}
  (hp:ab (r:au) c.af=c):
  ∃s:ℝ,(s:au)=c:=by
 have ht:=eH r c.af
 rwa[hp]at ht
lemma hU{r:ℝ}(hr:0<r)
  {x z:au.{u}}(hz:z∈ai ((r:au)*(RO x))):
  (∃a∈ai ((RO x)),a≤z)∨
    ∃s:ℝ,0<s∧(s:au.{u})∈ai (r:au.{u})∧
     ∃a∈av ((RO x)),(s:au)*(RO x)-a≤z:=by
 rcases rz hz with⟨c,hc,b,hb,B8⟩ | ⟨c,hc,b,hb,B8⟩
 ·obtain⟨s,hs⟩:=jb (ax.mp hc).1
  have Cz:s<r:=RY.mp (by rw[hs];exact(ax.mp hc).2)
  obtain⟨a,ha,hab⟩:=m3 (PC.mpr Cz) hb
  have IE:0≤(s:au.{u}):=by
   rw[hs]
   exact bh (Sc.mpr hr) hc
  left
  refine⟨a,ha,hab.trans ?_⟩
  rw[R4]
  have he:((r:au)-(s:au))*b≤
    c*(RO x)+(r:au)*b-c*b:=by rw[←hs];nlinarith only[IE,b0 x]
  exact he.trans B8
 ·obtain⟨s,hs⟩:=jb (al.mp hc).1
  have Aw:r<s:=RY.mp
   (by rw[hs];exact(al.mp hc).2)
  obtain⟨a,ha,z6⟩:=ij (PC.mpr Aw).le hb
  right
  refine⟨s,hr.trans Aw,by rwa[hs],a,ha, ?_⟩
  rw[R4]at z6
  have he:(s:au)*(RO x)-a≤
    c*(RO x)+(r:au)*b-c*b:=by rw[←hs];nlinarith only[z6]
  exact he.trans B8
lemma ik{r:ℝ}(hr:0<r)
  {x z:au.{u}}(hz:z∈av ((r:au)*(RO x))):
  (∃a∈av ((RO x)),z≤a)∨
    ∃s:ℝ,0<s∧(s:au.{u})∈av (r:au.{u})∧
     ∃a∈av ((RO x)),z≤(s:au)*(RO x)+a:=by
 rcases se hz with⟨c,hc,b,hb,B8⟩ | ⟨c,hc,b,hb,B8⟩
 ·obtain⟨s,hs⟩:=jb (ax.mp hc).1
  have Cz:s<r:=RY.mp
   (by rw[hs];exact(ax.mp hc).2)
  have IE:0≤ s:=by
   apply Real.fw.mp
   rw[hs]
   exact bh (Sc.mpr hr) hc
  obtain⟨a,ha,z6⟩:=ij (PC.mpr Cz).le hb
  rw[R4]at z6
  obtain rfl | FK:=IE.eq_or_lt
  ·left
   refine⟨a,ha, ?_⟩
   rw[←hs]at B8
   simp only[Real.ca,zero_mul,PZ,QC]at B8 z6
   exact B8.trans z6
  ·right
   refine⟨s,FK,by rwa[hs],a,ha, ?_⟩
   rw[←hs]at B8
   nlinarith only[B8,z6]
 ·obtain⟨s,hs⟩:=jb (al.mp hc).1
  have Aw:r<s:=RY.mp
   (by rw[hs];exact(al.mp hc).2)
  have FN:0<s-r:=PC.mpr Aw
  have ht:=hO (r:=s/(s-r)) hb
  have IF:=Ru ht (Sc.mpr FN)
  have he:(s-r)*(s/(s-r))=s:=by field_simp[ne_of_gt FN]
  have Gm:=Lt (fun t:ℝ↦(t:au.{u})) he
  rw[Sd]at Gm
  rw[←QJ,Gm]at IF
  rw[R4]at IF
  have Iu:=bh
   (Qv (Sc.mpr hr) (a4 x)) hz
  rw[←hs]at B8
  exfalso
  nlinarith only[IF,B8,Iu]
end au
namespace au
open Set
lemma i3
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}(hs:0<s)
  (hr:(r:au.{u})∈ai (s:au.{u}))
  (w3:∀t:ℝ,(t:au.{u})∈ai (s:au.{u})→ r≤t)
  {w:au.{u}}(hw:w∈ai (K+(s:au)*(RO x))):
  ∃a∈av ((RO x)),K+((r:au)*(RO x)-a)≤w:=by
 have Aw:s<r:=RY.mp (al.mp hr).2
 rcases bT hw with⟨p,hp,BS⟩ | ⟨p,hp,BS⟩
 ·refine⟨0,bw (a4 x), ?_⟩
  have hg:=bk hK
   (ar hp) (r-s)
  rw[Qt (PC.mpr (al.mp hp).2),
   R4,Qf]at hg
  simp only[QC]
  linarith only[hg,BS]
 ·rcases hU hs hp with⟨a,ha,EK⟩ |
    ⟨t,ht,IC,a,ha,EK⟩
  ·refine⟨0,bw (a4 x), ?_⟩
   have hg:=hO (r:=r) ha
   simp only[QC]
   exact(PV (hg.le.trans EK) K).trans BS
  ·refine⟨a,ha, ?_⟩
   have AX:(r:au.{u})≤(t:au):=Real.cy.mpr (w3 t IC)
   have hm:=Qu AX (b0 x)
   exact(PV ((sub_le_sub_right hm a).trans EK) K).trans BS
lemma iJ{x p:au.{u}}
  (hp:p∈ai (aW x)):x≤p:=by
 have Eg:=ar hp
 have Nj:=(al.mp hp).2
 rw[lP]at Eg Nj
 obtain⟨q,hq,BW⟩:=iX Nj Eg
 obtain rfl:=Qc.mp hq
 exact BW
lemma j9{r s:ℝ}(hs:s<0)
  (hr:r≤0)
  (w3:∀t:ℝ,(t:au.{u})∈ai (s:au.{u})→ r≤t)
  {x p:au.{u}}(hp:p∈ai ((s:au)*(RO x))):
  ∃a∈av ((RO x)),(r:au)*(RO x)-a≤p:=by
 have IG:-p∈av (((-s:ℝ):au.{u})*(RO x)):=by
  simpa only[R3,neg_mul]using dE.mpr hp
 rcases ik (neg_pos.mpr hs) IG with
   ⟨a,ha,Dw⟩ | ⟨t,ht,IC,a,ha,Dw⟩
 ·refine⟨a,ha, ?_⟩
  have Fa:=mul_nonpos_of_nonpos_of_nonneg (Real.vZ.mpr hr)
   (b0 x)
  linarith only[Fa,Dw]
 ·have Jv:((-t:ℝ):au.{u})∈ai (s:au.{u}):=by
   have hh:=c0.mpr IC
   simpa only[R3,PY]using hh
  have AX:=Real.cy.mpr (w3 (-t) Jv)
  rw[R3]at AX
  have hm:=Qu AX (b0 x)
  rw[neg_mul]at hm
  refine⟨a,ha, ?_⟩
  linarith only[hm,Dw]
lemma kM
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}
  (hr:(r:au.{u})∈ai (s:au.{u}))
  (w3:∀t:ℝ,(t:au.{u})∈ai (s:au.{u})→ r≤t)
  {w:au.{u}}(hw:w∈ai (K+(s:au)*(RO x))):
  ∃a∈av ((RO x)),K+((r:au)*(RO x)-a)≤w:=by
 by_cases hs:0<s
 ·exact i3 K x hK hs hr w3 hw
 have Aw:s<r:=RY.mp (al.mp hr).2
 have Fa:r≤0:=by
  by_contra hn
  have hz:=aP (al.mp hr).1
   (bw (Sc.mpr (PQ hn)))
  exact hs (Sc.mp (ax.mp hz).2)
 have IE:s<0:=Aw.trans_le Fa
 rcases bT hw with⟨p,hp,BS⟩ | ⟨p,hp,BS⟩
 ·refine⟨0,bw (a4 x), ?_⟩
  have hg:=bk hK
   (ar hp) (r-s)
  rw[Qt (PC.mpr (al.mp hp).2),
   R4,Qf]at hg
  simp only[QC]
  linarith only[hg,BS]
 ·obtain⟨a,ha,EK⟩:=j9 IE Fa w3 hp
  exact⟨a,ha,(PV EK K).trans BS⟩
lemma dn
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}
  (dm:(s:au.{u})=aW (r:au.{u}))
  {w:au.{u}}(hw:w∈ai (K+(s:au)*(RO x))):
  K+(r:au)*(RO x)≤w∨
   ∃v∈av x,∃n:ℕ,
    K+((r:au)*(RO x)-(n:au)*(RO v))≤w:=by
 have hr:(r:au.{u})∈ai (s:au.{u}):=by
  apply al.mpr
  rw[dm]
  exact⟨aZ _,c4 _⟩
 have w3 (t:ℝ) (ht:(t:au.{u})∈ai (s:au.{u})):r≤t:=by
  apply Real.cy.mp
  rw[dm]at ht
  exact iJ ht
 obtain⟨a,ha,Kj⟩:=kM K x hK hr w3 hw
 rcases bt ha with rfl | ⟨v,hv,n,GW⟩
 ·left
  simpa only[QC]using Kj
 ·right
  refine⟨v,hv,n, ?_⟩
  exact(PV (sub_le_sub_left GW ((r:au)*(RO x))) K).trans Kj
lemma jN
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}
  (dm:(s:au.{u})=aW (r:au.{u}))
  (dA:∀a<(K+(s:au)*(RO x)).af,
    ∃w∈ai (K+(s:au)*(RO x)),a<w.af):
  ∀a<(K+(s:au)*(RO x)).af,
   ∃p∈ai (K+(s:au)*(RO x)),a<p.af∧
    (p=K+(r:au)*(RO x)∨∃v∈av x,∃n:ℕ,
      p=K+((r:au)*(RO x)-(n:au)*(RO v))):=by
 have Aw:s<r:=by
  apply RY.mp
  rw[dm]
  exact c4 _
 have hp:ab (s:au.{u}) (r:au).af=r:=by
  rw[dm]
  exact aZ _
 have na:K+(r:au)*(RO x)∈ai (K+(s:au)*(RO x)):=by
  simpa only[QC]using aI
   K x hK Aw hp (bw (a4 x))
 intro a ha
 obtain⟨w,hw,Kj⟩:=dA a ha
 have hb {p:au.{u}} (hp:p∈ai (K+(s:au)*(RO x)))
   (BS:p≤w):w.af≤p.af:=by
  have ht:=cI (dE.mpr hw)
   (neg_le_neg BS) (neg_le_neg (al.mp hp).2.le)
  simpa only[ch]using ht
 rcases dn K x hK dm hw with
  Jn | ⟨v,hv,n,hn⟩
 ·exact⟨_,na,Kj.trans_le (hb na Jn),PP rfl⟩
 ·have hm:=aI K x hK Aw hp
   (bj hv n)
  exact⟨_,hm,Kj.trans_le (hb hm hn),PX ⟨v,hv,n,rfl⟩⟩
lemma f8
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}
  (dm:(s:au.{u})=aW (r:au.{u}))
  (dA:∀a<(K+(s:au)*(RO x)).af,
    ∃w∈ai (K+(s:au)*(RO x)),a<w.af):
  ∀a<(K+(s:au)*(RO x)).af,
   ∃v∈av x,∃n:ℕ,0<n∧
    a<(K+((r:au)*(RO x)-(n:au)*(RO v))).af:=by
 have Aw:s<r:=by
  apply RY.mp
  rw[dm]
  exact c4 _
 have hp:ab (s:au.{u}) (r:au).af=r:=by
  rw[dm]
  exact aZ _
 have na:K+(r:au)*(RO x)∈ai (K+(s:au)*(RO x)):=by
  simpa only[QC]using aI
   K x hK Aw hp (bw (a4 x))
 have hf:=jN K x hK dm dA
 obtain⟨p,_,Eg,BV⟩:=hf _ (ar na)
 have Kk:∃v∈av x,True:=by
  rcases BV with rfl | ⟨v,hv,n,_⟩
  ·exact(Ql _ Eg).elim
  ·exact⟨v,hv,trivial⟩
 obtain⟨v0,Kk,_⟩:=Kk
 have hm:=aI K x hK Aw hp
  (bj Kk 1)
 have FO:(K+(r:au)*(RO x)).af≤
   (K+((r:au)*(RO x)-((1:ℕ):au)*(RO v0))).af:=by
  have ht:=cI (dE.mpr na)
   (neg_le_neg (show K+((r:au)*(RO x)-((1:ℕ):au)*(RO v0))≤
     K+(r:au)*(RO x) by simp[b0]))
   (neg_le_neg (al.mp hm).2.le)
  simpa only[ch]using ht
 intro a ha
 obtain⟨p,_,EK,BV⟩:=hf a ha
 rcases BV with rfl | ⟨v,hv,n,rfl⟩
 ·exact⟨v0,Kk,1,by omega,EK.trans_le FO⟩
 ·cases n with
  | zero=>
   simp only[Nat.cast_zero,zero_mul,QC]at EK
   exact⟨v0,Kk,1,by omega,EK.trans_le FO⟩
  | succ n=>exact⟨v,hv,n+1,by omega,EK⟩
lemma iQ
  (K x:au.{u})(hK:K.support⊆If x){r s:ℝ}
  (dm:(s:au.{u})=aW (r:au.{u}))
  (dA:∀a<(K+(s:au)*(RO x)).af,
    ∃w∈ai (K+(s:au)*(RO x)),a<w.af):
  ∀a<(K+(s:au)*(RO x)).af,
   ∃v∈av x,∃n:ℕ,0<n∧
    K+((r:au)*(RO x)-(n:au)*(RO v))∈
     ai (K+(s:au)*(RO x))∧
    a<(K+((r:au)*(RO x)-(n:au)*(RO v))).af:=by
 intro a ha
 obtain⟨v,hv,n,hn,hb⟩:=
  f8 K x hK dm dA a ha
 have Aw:s<r:=by
  apply RY.mp
  rw[dm]
  exact c4 _
 have hp:ab (s:au.{u}) (r:au).af=r:=by
  rw[dm]
  exact aZ _
 exact⟨v,hv,n,hn,aI K x hK Aw hp
  (bj hv n),hb⟩
end au
namespace au
open Set
lemma je
  {a l r c:ℝ}{w b:au.{u}}
  (hl:ab (l:au.{u}) (a:au).af=a)
  (hr:ab (r:au.{u}) (a:au).af=a)
  (Me:c<a-l)(hc:0≤c)(hb:0≤b)
  (Jw:b<((r-a:ℝ):au)*(RO w))
  (hp:ab b ((c:au)*(RO w)).af=(c:au)*(RO w)):
  ab ((a:au)*(RO w)+b)
   ((a : au) * (RO w) + (c : au) * (RO w)).af =
     (a:au)*(RO w)+(c:au)*(RO w):=by
 apply b2 hp
 ·intro p Dw
  have Mf:=aP
   (cv hl w) Dw
  have BX:(c:au.{u})*(RO w)<((a-l:ℝ):au)*(RO w):=
   Qx (RY.mpr Me) (a4 w)
  have Mg:=(ax.mp Mf).2
  rw[R4,Qf]at BX
  linarith only[BX,Mg,hb]
 ·intro p Dw
  have Mf:=ay
   (cv hr w) Dw
  have Oq:=(al.mp Mf).2
  have Lh:=mul_nonneg (Real.fw.mpr hc) (b0 w)
  rw[R4,Qf]at Jw
  linarith only[Oq,Lh,Jw]
lemma h5
  (K w:au.{u})(hK:K.support⊆If w){a l r c:ℝ}{b:au.{u}}
  (hl:ab (l:au.{u}) (a:au).af=a)
  (hr:ab (r:au.{u}) (a:au).af=a)
  (Me:c<a-l)(hc:0≤c)(hb:0≤b)
  (Jw:b<((r-a:ℝ):au)*(RO w))
  (hp:ab b ((c:au)*(RO w)).af=(c:au)*(RO w)):
  ab (K + ((a : au) * (RO w) + b))
   (K+((a:au)*(RO w)+(c:au)*(RO w))).af=
      K+((a:au)*(RO w)+(c:au)*(RO w)):=by
 apply cR hK
  (je hl hr Me hc hb Jw hp) (r-a+c)
 have Lh:=mul_nonneg (Real.fw.mpr hc) (b0 w)
 rw[Real.e8,R4,P7,Qf]
 rw[R4,Qf]at Jw
 apply abs_le.mpr
 constructor<;>linarith only[hb,Lh,Jw]
lemma kF(n:ℕ):
  Real.aM ((2:ℝ)⁻¹^n)=(2:au.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qs,Sd,ih,Real.gA]
  norm_num only[Real.f2]
  rw[Qs]
lemma gT
  (K w:au.{u})(hK:K.support⊆If w){a:ℝ}
  (ha:(a:au.{u}).af<RQ Co)
  {t:ℝ}(ht:0<t){s:au.{u}}(hw:w∈ai s):
  ∃N:ℕ,∀n:ℕ,N≤n→
   K+((a:au)*(RO w)+(2:au)⁻¹^n*(RO w))∈
    ai (K+((a:au)*(RO w)+(t:au)*(RO s))):=by
 obtain⟨l,hl⟩:=j8 ha
 obtain⟨r,hr⟩:=kE ha
 have Kl:l<a:=RY.mp (by rw[hl];exact c4 _)
 have L9:a<r:=RY.mp (by rw[hr];exact iH _)
 have Os:ab (l:au.{u}) (a:au).af=a:=by
  rw[hl]
  exact aZ _
 have Ot:ab (r:au.{u}) (a:au).af=a:=by
  rw[hr]
  exact cn _
 obtain⟨N,hN⟩:=exists_pow_lt_of_lt_one (PC.mpr Kl)
  (show(2:ℝ)⁻¹<1 by norm_num)
 refine⟨N,fun n hn↦ ?_⟩
 have IJ:(2:ℝ)⁻¹^n<a-l:=by
  obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
  rw[pow_add]
  apply(mul_le_of_le_one_right (by positivity)
   (pow_le_one₀ (by positivity) (by norm_num))).trans_lt hN
 have hb:(t:au)*(RO s)<((r-a:ℝ):au.{u})*(RO w):=by
  have ht:=a0 t (PC.mpr L9)
   (al.mp hw).2
  simpa using ht
 have Hw:=ay
  (dz t ht s)
  (gP hw n)
 have Ou:ab ((t:au)*(RO s))
   (((((2 : ℝ)⁻¹ ^ n) : ℝ) : au.{u}) * (RO w)).af =
     (((((2:ℝ)⁻¹^n):ℝ):au.{u})*(RO w)):=by
  rw[kF]
  exact(al.mp Hw).1
 have kL:=h5 K w hK
  Os Ot IJ (by positivity)
   (mul_nonneg (Sc.mpr ht).le (b0 s)) hb Ou
 rw[kF]at kL
 exact al.mpr ⟨kL,
  PW (PW (al.mp Hw).2 _) K⟩
lemma wA{m n:ℕ}(Ov:m≤n):
  (2:ℝ)⁻¹^n≤(2:ℝ)⁻¹^m:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le Ov
 rw[pow_add]
 exact mul_le_of_le_one_right (by positivity)
  (pow_le_one₀ (by positivity) (by norm_num))
lemma kG
  (K w:au.{u})(hK:K.support⊆If w)(a:ℝ){t:ℝ}(ht:0<t)
  {s:au.{u}}(hw:w∈ai s){ε:ℝ}(FQ:0<ε):
  ∃q:ℝ,a<q∧q<a+ε∧K+(q:au)*(RO w)∈
   ai (K+((a:au)*(RO w)+(t:au)*(RO s))):=by
 by_cases ha:(a:au.{u}).af<RQ Co
 ·obtain⟨N,hN⟩:=gT K w hK ha ht hw
  obtain⟨M,hM⟩:=exists_pow_lt_of_lt_one FQ (show(2:ℝ)⁻¹<1 by norm_num)
  let n:=max N M
  have IJ:(2:ℝ)⁻¹^n<ε:=
   (wA (Rd N M)).trans_lt hM
  refine⟨a+(2:ℝ)⁻¹^n,
   QF a (by positivity),by linarith only[IJ], ?_⟩
  rw[Real.e8,P7,kF]
  exact hN n (le_max_left _ _)
 ·have hb:(a:au.{u}).af=RQ Co:=
   PF (fA a) (PM ha)
  obtain⟨q,GU,IK⟩:=i2 hb
   (show a<a+ε by linarith only[FQ])
  have BW:K+(q:au)*(RO w)∈ai (K+(a:au)*(RO w)):=by
   apply al.mpr
   exact⟨bq K w hK
    (al.mp GU).1,
    PW (Qx (al.mp GU).2
     (a4 w)) K⟩
  have FR:(K+(a:au)*(RO w)).support⊆If ((t:au)*(RO s)).wlog:=by
   rw[tF (Sc.mpr ht).ne' (fi _),
    nF,g4,PZ]
   intro i hi
   exact(al.mp hw).2.trans_le
    (ds K w hK a hi)
  have kL:=bG FR
  have hq:=ay kL BW
  refine⟨q,RY.mp (al.mp GU).2,IK, ?_⟩
  simpa only[PG]using hq
end au
namespace au
open Set
lemma nL
  {S:Se au.{u}}(hS:∀x∈S,∃y∈S,y<x)
  {s:au.{u}}(hs:s∈S):
  ∃x∈S,x<s∧∃v∈ai x,v≤ s:=by
 obtain⟨x,hx,Ow⟩:=hS s hs
 obtain⟨x,hx,w3⟩:=exists_minimalFor_of_wellFoundedLT
  (fun x:au.{u}↦x∈S∧x<s) af ⟨x,hx,Ow⟩
 obtain⟨y,hy,oD⟩:=hS x hx.1
 refine⟨y,hy,oD.trans hx.2, ?_⟩
 by_contra hn
 have kL:ab s y.af=y:=by
  have hp:=bK (H:=aT y)
   (fun z hz↦(ax.mp hz).2.trans (oD.trans hx.2))
   (fun z hz↦PQ (fun Mh↦hn ⟨z,hz,Mh⟩))
  simpa only[aX]using hp
 have Ox:y.af≤ s.af:=by
  have h:=aE s y.af
  rwa[kL]at h
 have FT:ab x y.af=y:=by
  have h:=bQ Ox
   (by simpa only[kL]using oD.le) hx.2.le
  simpa only[kL]using h
 have Km:y.af<x.af:=
  aD (ax.mpr ⟨FT,oD⟩)
 exact Km.not_ge (w3 ⟨hy,oD.trans hx.2⟩ Km.le)
lemma nM
  {S:Se au.{u}}(hS:∀x∈S,∃y∈S,y<x)
  {s:au.{u}}(hs:s∈S):
  ∃x∈S,∃v∈ai x,v<s:=by
 obtain⟨t,ht,Oy⟩:=hS s hs
 obtain⟨x,hx,_,v,hv,Oz⟩:=nL hS ht
 exact⟨x,hx,v,hv,Oz.trans_lt Oy⟩
lemma mm(x s:au.{u}):
  ab x (x.aF s+(x.coeff s:au)*(RO s)).af=
   x.aF s+(x.coeff s:au)*(RO s):=by
 by_cases hs:s∈x.support
 ·let i:=x.aV.f3.symm ⟨s,by simpa only[gM]using hs⟩
  have he:(x.aV.f3 i).1=s:=by simp[i]
  have hc:x.aV.er i=x.coeff s:=by simp[i]
  have h:=x.aV.ma (i.val+1)
  rw[ah.tP i.2,
   ah.di i.2,he,hc,
   ah.e8,ah.iM]at h
  simpa only[bI,ah.jx]using h
 ·simpa only[dZ.mp hs,Real.ca,zero_mul,PH]using
   dc x s
lemma u5{v w u:au.{u}}
  (hu:u∈ai v)(Jx:v≤w)(GX:w<u):
  u∈ai w:=by
 apply al.mpr
 refine⟨?_,GX⟩
 have h:=bB
  (ar hu).le Jx
  (by simpa only[(al.mp hu).1]using GX.le)
 simpa only[(al.mp hu).1]using h
lemma fe{x w u:au.{u}}
  (GX:w<u)(gW:∀j∈x.support,j<u→j≤w):
  x.aF w=x.aF u+(x.coeff u:au)*(RO u):=by
 apply tV.mp
 rw[k9,iP,k9]
 rw[←ah.iM,ah.k8]
 apply ah.ext;ext j
 by_cases Kn:j=u
 ·subst j
  simp[GX]
 ·by_cases hj:u<j
  ·simp[ah.cT hj,
    ah.cT (GX.trans hj),
    ah.rG,ah.coeff_single,Kn]
  ·have Mi:j<u:=Qn (PM hj) Kn
   have hz:w<j→x.coeff j=0:=by
    intro Mj
    by_contra hn
    exact Mj.not_ge (gW j (mem_support_iff.mpr hn) Mi)
   simp only[ah.rG,Pi.add_apply,
    ah.coeff_trunc,ah.coeff_single,
    Pi.single_eq_of_ne Kn,if_neg hj,PZ]
   split_ifs with Mj
   ·simpa only[cY]using hz Mj
   ·rfl
lemma fZ
  {z v u:au.{u}}(hv:v∈z.support)(hu:u∈ai v)
  {ε:ℝ}(FQ:0<ε):
  ∃w∈z.support,∃p∈ai (z.aF w+(z.coeff w:au)*(RO w)),
   p∈ai z∧p-z<(ε:au)*(RO u):=by
 have oI:{w:z.support | (w:au)<u}.Nonempty:=
  ⟨⟨v,hv⟩,(al.mp hu).2⟩
 obtain⟨w,GX,Ko⟩:=wellFounded_gt.has_min _ oI
 have gW:∀j∈z.support,j<u→j≤w:=by
  intro j hj Kn
  exact PM (Ko ⟨j,hj⟩ Kn)
 have OA:u∈ai (w:au):=
  u5 hu (gW v hv (al.mp hu).2) GX
 have hK:(z.aF u).support⊆If u:=by
  simp only[dU]
  exact Ry
 have hH:(z.aF w).support⊆If (w:au):=by
  simp only[dU];exact Ry
 have ht:z.coeff w≠0:=mem_support_iff.mp w.2
 have CQ:((z.coeff w:au)*(RO (w:au))).wlog=w:=by
  rw[tF (by simpa using ht) (fi _),
   nF,g4,PZ]
 have kL:=mm z (w:au)
 have t8:ab
   (z.aF w+(z.coeff w:au)*(RO (w:au)))
     (z.aF w).af=
   z.aF w:=by
  apply bG
  rwa[CQ]
 obtain CR | Hz:=lt_or_gt_of_ne ht
 ·have Kp:z.aF w∈
    ai (z.aF w+(z.coeff w:au)*(RO (w:au))):=by
   apply al.mpr
   refine⟨t8, ?_⟩
   exact add_lt_of_neg_right _
    (mul_neg_of_neg_of_pos (by simpa using CR) (a4 _))
  have hR:z.aF w∈ai z:=
   ay kL Kp
  have sw:0<z.aF w-z:=PC.mpr (al.mp hR).2
  have tf:(z.aF w-z).wlog≤w:=by
   have hh:z.aF w-z≤ᵥ (RO (w:au)):=by
    rw[←neg_sub z (z.aF w),GG]
    exact iZ z w
   simpa only[g4]using nk sw.ne' hh
  have Eh:0<(ε:au.{u})*(RO u):=
   Qv (Sc.mpr FQ) (a4 _)
  have hV:z.aF w-z<ᵥ (ε:au)*(RO u):=by
   rw[←fy sw.ne' Eh.ne',
    tF (Sc.mpr FQ).ne' (fi _),
    nF,g4,PZ]
   exact tf.trans_lt GX
  exact⟨w,w.2,z.aF w,Kp,hR,
   Rs (mX.mp hV) Eh.le⟩
 ·have hL:z.aF w∈av z:=by
   apply aP kL
   apply ax.mpr
   refine⟨t8, ?_⟩
   exact QF _
    (Qv (Sc.mpr Hz) (a4 _))
  have Ei:=fe GX gW
  obtain⟨q,GU,IK,BW⟩:=kG
   (z.aF u) u hK (z.coeff u) Hz OA FQ
  have Kp:z.aF u+(q:au)*(RO u)∈
    ai (z.aF w+(z.coeff w:au)*(RO (w:au))):=by
   simpa only[Ei,PG]using BW
  have hR:z.aF u+(q:au)*(RO u)∈ai z:=
   ay kL Kp
  refine⟨w,w.2,z.aF u+(q:au)*(RO u),Kp,hR, ?_⟩
  have Kq:z.aF u+(q:au)*(RO u)-z.aF w<
    (ε:au)*(RO u):=by
   rw[Ei,add_sub_add_left_eq_sub,←Qf]
   apply Qx _ (a4 _)
   have OB:q-z.coeff u<ε:=by linarith only[IK]
   rw[←R4]
   exact RY.mpr OB
  exact(sub_lt_sub_left (ax.mp hL).2 _).trans Kq
lemma cw
  {z v u:au.{u}}(hv:v∈z.support)(hu:u∈ai v)
  {ε:ℝ}(FQ:0<ε):
  ∃p∈ai z,p-z<(ε:au)*(RO u):=by
 obtain⟨_,_,p,_,hp,gW⟩:=
  fZ hv hu FQ
 exact⟨p,hp,gW⟩
lemma jY
  {z:au.{u}}(hz:∀s∈z.support,∃t∈z.support,t<s)
  {s:au.{u}}(hs:s∈z.support):
  ∃p∈ai z,(p-z).wlog<s:=by
 obtain⟨v,hv,u,hu,OC⟩:=nM hz hs
 obtain⟨p,hp,gW⟩:=cw
  hv hu (show(0:ℝ)<1 by norm_num)
 have sw:0<p-z:=PC.mpr (al.mp hp).2
 have hV:(p-z).wlog≤u:=by
  have AV:p-z≤(RO u):=by simpa only[R9,PR]using gW.le
  simpa only[g4]using zP sw (a4 u) AV
 exact⟨p,hp,hV.trans_lt OC⟩
lemma dI{x s:au.{u}}
  (hs:x.support⊆H3 s):x=x.aF s+(x.coeff s:au)*(RO s):=by
 have z2:s-1<s:=sub_lt_self _ Qy
 have Ed:x.aF (s-1)=x:=fE (fun j hj↦z2.trans_le (hs hj))
 have gW:∀j∈x.support,j<s→j≤ s-1:=
  fun j hj Kc↦(Kc.not_ge (hs hj)).elim
 simpa only[Ed]using fe z2 gW
end au
namespace au
open Set
lemma il
  {H x a:au.{u}}(hx:0<x)(ha:a∈av x)
  (t8:ab (H+a) H.af=H)
  (dA:∀b∈ai x,∃p∈ai H,p≤H+b):
  ai (H+a)=ai H:=by
 have DB:=bh hx ha
 apply SS
 ·intro z hz
  have Bx:∀w∈ai H,w≤z→z∈ai H:=by
   intro w hw Bf
   have OD:=ay t8 hw
   have Kr:=(al.mp OD).2
   have HA:=(al.mp hz).1
   have ht:=bB
    (ar hz).le Kr.le (by rwa[HA])
   rw[HA]at ht
   exact al.mpr
    ⟨dH (al.mp hw).1 ht,
      (al.mp hw).2.trans_le Bf⟩
  rcases bT hz with⟨w,hw,Bf⟩ | ⟨w,hw,Bf⟩
  ·exact Bx w hw ((PU DB).trans Bf)
  ·have FC:=ay
    (ax.mp ha).1 hw
   obtain⟨p,hp,BS⟩:=dA w FC
   exact Bx p hp (BS.trans Bf)
 ·exact ay t8
lemma f9{H s a p:au.{u}}
  (hH:H.support⊆H3 s)(ha:a∈av ((RO s)))
  (hp:p.af<H.af):a< |p-H| :=by
 rcases bt ha with rfl | ⟨v,hv,n,GW⟩
 ·apply abs_pos.mpr
  exact sub_ne_zero.mpr (fun he↦hp.ne (Lt af he))
 ·exact GW.trans_lt (fO hH hp
   (ax.mp hv).2 n)
lemma kN{H s a:au.{u}}
  (hH:H.support⊆H3 s)(ha:a∈av ((RO s))):
  ab (H+a) H.af=H:=by
 have DB:=bh (a4 s) ha
 have ht:=b2 (K:=H) (a:=a) (b:=0)
  (by simp) (fun p hp↦ ?_) (fun p hp↦ ?_)
 ·simpa using ht
 ·have Mk:=(ax.mp hp).2
  linarith only[Mk,DB]
 ·have hg:=f9 hH ha (ar hp)
  rw[Qt (PC.mpr (al.mp hp).2)]at hg
  simpa using(show H+a<p+0 by linarith only[hg])
lemma jZ{H s a z:au.{u}}
  (hH:H.support⊆H3 s)(ha:a∈av ((RO s)))(hz:z∈av a):
  ab (H+a) (H+z).af=H+z:=by
 have Gq:=(ax.mp hz).2
 have Mh:=aP (ax.mp ha).1 hz
 have Iu:=bh (a4 s) Mh
 apply b2 (ax.mp hz).1
 ·intro p hp
  have Mk:=(ax.mp hp).2
  linarith only[Gq,Mk]
 ·intro p hp
  have hg:=f9 hH ha (ar hp)
  rw[Qt (PC.mpr (al.mp hp).2)]at hg
  linarith only[hg,Iu]
lemma gu
  {H s a:au.{u}}(hH:H.support⊆H3 s)(ha:a∈av ((RO s)))
  (dA:∀b∈ai ((RO s)),∃p∈ai H,p≤H+b):
  aL H (aq a).val=H+a:=by
 have Kl:∀z∈av (bs a),z∈av ((RO s)):=by
  intro z hz
  rw[g9]at hz
  rcases hz with rfl | hz
  ·exact ha
  ·exact aP (ax.mp ha).1 hz
 have DB:=bh (a4 s) ha
 have hR:∀z∈av (bs a),ai (H+z)=ai H:=by
  intro z hz
  exact il (a4 s) (Kl z hz)
   (kN hH (Kl z hz)) dA
 have hP:∀z∈av (bs a),
   ab (H+a) (H+z).af=H+z:=by
  intro z hz
  rw[g9]at hz
  rcases hz with rfl | hz
  ·exact a1 _
  ·exact jZ hH ha hz
 have hB:∀z∈av (bs a),H+z≤H+a:=by
  intro z hz
  rw[g9]at hz
  rcases hz with rfl | hz
  ·exact AE
  ·exact PV (ax.mp hz).2.le H
 have hG:∀z∈av (bs a),∀p∈av H,p+z≤H:=by
  intro z hz p hp
  have hg:=f9 hH (Kl z hz) (aD hp)
  rw[abs_of_neg (sub_neg.mpr (ax.mp hp).2),neg_sub]at hg
  linarith only[hg]
 have hx:0<bs a:=DB.trans_lt (iH a)
 have FE:a∈av (bs a):=by rw[g9];simp
 have hb:=eF hx hR hP hB hG FE
 exact(ig _ _ _).mpr ⟨hb,hR a FE⟩
lemma t9(n:ℕ):
  Real.aM ((2:ℝ)⁻¹^n)=(2:au.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qs,Sd,ih,Real.gA]
  norm_num only[Real.f2]
  rw[Qs]
lemma lS{H s:au.{u}}
  (hs:s∈H.support){b:au.{u}}(hb:b∈ai ((RO s))):
  ∃p∈ai H,p≤H+b:=by
 obtain⟨w,hw,n,Ks⟩:=cm hb
 obtain⟨p,hp,gW⟩:=cw hs hw
  (show 0<(2:ℝ)⁻¹^n by positivity)
 rw[t9]at gW
 refine⟨p,hp, ?_⟩
 linarith only[gW,Ks]
lemma iK{H s a:au.{u}}
  (hH:H.support⊆H3 s)(hs:s∈H.support)(ha:a∈av ((RO s))):
  aL H (aq a).val=H+a:=
 gu hH ha
  (fun _ hb↦lS hs hb)
@[simp] lemma support_neg(x:au.{u}):(-x).support=x.support:=by
 rw[←xk,zb]
 simp only[Function.support_neg,xk]
lemma nt{H s a:au.{u}}
  (hH:H.support⊆H3 s)(hs:s∈H.support)(ha:a∈av ((RO s))):
  dF H (aq a).val=H-a:=by
 have Ml:(-H).support⊆H3 s:=by simpa only[support_neg]using hH
 have Kt:s∈(-H).support:=by simpa only[support_neg]using hs
 rw[dw,iK Ml Kt ha]
 ring
lemma od{H s v:au.{u}}
  (hH:H.support⊆H3 s)(hs:s∈H.support)(hv:v∈av s)(n:ℕ):
  aL H (((RO (aq v))).val*(n:rq))=H+(n:au)*(RO v):=by
 have ht:=iK hH hs (bj hv n)
 simpa only[fP,r6,R0]using ht
lemma nN{H s v:au.{u}}
  (hH:H.support⊆H3 s)(hs:s∈H.support)(hv:v∈av s)(n:ℕ):
  dF H (((RO (aq v))).val*(n:rq))=H-(n:au)*(RO v):=by
 have ht:=nt hH hs (bj hv n)
 simpa only[fP,r6,R0]using ht
lemma eQ(K s:au.{u})
  (hK:K.support⊆If s){r:ℝ}(hr:r≠0):
  s∈(K+(r:au)*(RO s)).support:=by
 have Mm:K.coeff s=0:=dZ.mp (fun hs↦(Ql s) (hK hs))
 have hm:((r:au.{u})*(RO s)).aV=ah.single s r:=
  nW (ah.iM s r)
 have p5:((r:au.{u})*(RO s)).coeff s=r:=by
  rw[←cY,hm,ah.coeff_single]
  simp
 apply mem_support_iff.mpr
 rw[rG,Pi.add_apply,Mm,p5,PZ]
 exact hr
lemma j7(K s:au.{u})
  (hK:K.support⊆If s){r:ℝ}(hr:r≠0)
  {v:au.{u}}(hv:v∈av s)(n:ℕ):
  aL (K+(r:au)*(RO s)) (((RO (aq v))).val*(n:rq))=
   K+(r:au)*(RO s)+(n:au)*(RO v):=
 od (ds K s hK r)
  (eQ K s hK hr) hv n
lemma o9(K s:au.{u})
  (hK:K.support⊆If s){r:ℝ}(hr:r≠0)
  {v:au.{u}}(hv:v∈av s)(n:ℕ):
  dF (K+(r:au)*(RO s)) (((RO (aq v))).val*(n:rq))=
   K+(r:au)*(RO s)-(n:au)*(RO v):=
 nN (ds K s hK r)
  (eQ K s hK hr) hv n
end au
namespace au
open Set
lemma rA{s v:au.{u}}
  (hv:v∈av s)(n:ℕ):
  ((RO (aq v))).val*(n:rq)<((RO (aq s))).val:=by
 have hn:RQ (((RO (aq v))).val*(n:rq))<(RO (aq s)):=by
  rw[aa.c3,aa.bZ,RZ]
  exact aa.dO (ba hv) n
 simpa only[R0]using RV.strictMono hn
lemma cM
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (dm:(r:au.{u})=aW (t:au.{u}))
  (dA:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈ai (K+(r:au)*(RO s)),a<p.af):
  dF (K+(t:au)*(RO s)) ((RO (aq s))).val=
   K+(r:au)*(RO s):=by
 let W:=K+(t:au)*(RO s)
 let Z:=K+(r:au)*(RO s)
 have AX:r<t:=RY.mp (by rw[dm];exact c4 _)
 have u6:ab (r:au.{u}) (t:au).af=t:=by
  rw[dm]
  exact aZ _
 have hW:W∈ai Z:=by
  have h:=aI K s hK AX u6
   (bw (a4 s))
  simpa only[QC]using h
 have sf (v:au.{u}) (hv:v∈av s) (n:ℕ):
   W-(n:au)*(RO v)∈ai Z∧
   (W-(n:au)*(RO v)).af=
     RQ (W.af.val+((RO (aq v))).val*(n:rq))∧
   av (W-(n:au)*(RO v))=av W:=by
  have EL:=o9 K s hK ht hv n
  change dF W _=_ at EL
  refine⟨?_, ?_, ?_⟩
  ·have h:=aI K s hK AX u6
    (bj hv n)
   simpa only[W,QY]using h
  ·rw[←EL,fQ]
  ·rw[←EL,i0]
 have hf:∀a<Z.af,∃v∈av s,∃n:ℕ,
   a<(W-(n:au)*(RO v)).af:=by
  intro a ha
  obtain⟨v,hv,n,_,_,hb⟩:=
   iQ K s hK dm dA a ha
  exact⟨v,hv,n,by simpa only[W,QY]using hb⟩
 have DD:Z.af≤RQ (W.af.val+((RO (aq s))).val):=by
  by_contra hn
  obtain⟨v,hv,n,Nk⟩:=hf _ (PQ hn)
  rw[(sf v hv n).2.1]at Nk
  have hc:=(QX W.af.val).strictMono
   (rA hv n)
  have J4:=RQ.strictMono hc
  exact(lt_asymm Nk J4).elim
 have BX:aq s≠0:=by
  obtain⟨v,hv,n,_⟩:=hf W.af (ar hW)
  intro hz
  have hh:=ba hv
  rw[hz]at hh
  exact(not_lt_of_ge (show 0≤aq v from bot_le)) hh
 have Ku:W.af.val≤Z.af.val:=
  RV.monotone (ar hW).le
 have DE:((RO (aq s))).val≤Z.af.val-W.af.val:=by
  have IL:(RO (aq s))≤RQ (Z.af.val-W.af.val):=by
   apply(aa.qu BX).mpr
   intro α DF n
   obtain⟨v,hv,FU⟩:=bo DF
   have hb:=ar (sf v hv n).1
   rw[(sf v hv n).2.1]at hb
   have um:=RV.strictMono hb
   simp only[R0]at um
   have CP:RQ (((RO (aq v))).val*(n:rq))≤
     RQ (Z.af.val-W.af.val):=
    RQ.monotone ((Ordinal.le_sub_of_le Ku).mpr um.le)
   rw[aa.c3,aa.bZ,
    RZ]at CP
   exact(Qu (aa.cr.mpr FU) bot_le).trans CP
  simpa only[R0]using RV.monotone IL
 have hb:Z.af=RQ (W.af.val+((RO (aq s))).val):=by
  apply PF DD
  apply RV.le_iff_le.mp
  simpa only[R0]using((Ordinal.le_sub_of_le Ku).mp DE)
 have hL:av Z=av W:=by
  apply SS
  ·intro p hp
   obtain⟨v,hv,n,IG⟩:=hf p.af (aD hp)
   have h:=gN
    (al.mp (sf v hv n).1).1 hp IG.le
    ((ax.mp hp).2.trans (al.mp (sf v hv n).1).2)
   rwa[(sf v hv n).2.2]at h
  ·exact aP (al.mp hW).1
 change dF W ((RO (aq s))).val=Z
 apply neg_injective
 apply g6
 ·rw[ch,ch,fQ]
  exact hb.symm
 ·rw[l8,l8,i0,hL]
lemma gX
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (dm:(r:au.{u})=bs (t:au.{u}))
  (dA:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈av (K+(r:au)*(RO s)),a<p.af):
  aL (K+(t:au)*(RO s)) ((RO (aq s))).val=
   K+(r:au)*(RO s):=by
 have Kv:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have By:((-r:ℝ):au.{u})=aW ((-t:ℝ):au.{u}):=by
  rw[R3,R3,dm]
  rw[←sP,dw,PY,p3]
 have Nl:-K+((-r:ℝ):au.{u})*(RO s)=-(K+(r:au)*(RO s)):=by
  rw[R3]
  ring
 have OE:-K+((-t:ℝ):au.{u})*(RO s)=-(K+(t:au)*(RO s)):=by
  rw[R3]
  ring
 have Kw:∀a<(-K+((-r:ℝ):au.{u})*(RO s)).af,
   ∃p∈ai (-K+((-r:ℝ):au.{u})*(RO s)),a<p.af:=by
  rw[Nl,ch]
  intro a ha
  obtain⟨p,hp,Eg⟩:=dA a ha
  exact⟨-p,c0.mpr hp,by simpa only[ch]using Eg⟩
 have h:=cM (-K) s Kv
  (neg_ne_zero.mpr ht) By Kw
 rw[Nl,OE,dw,PY]at h
 exact neg_injective h
lemma ga
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (dm:(r:au.{u})=bs (t:au.{u})∨
    (r:au.{u})=aW (t:au.{u}))
  (hL:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈av (K+(r:au)*(RO s)),a<p.af)
  (hR:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈ai (K+(r:au)*(RO s)),a<p.af):False:=by
 have hQ:0<((RO (aq s))).val:=by
  simpa only[aa.ia]using RV.strictMono
   (aa.a4 (aq s))
 rcases dm with dm | dm
 ·have he:=gX K s hK ht dm hL
  have hb:(K+(t:au)*(RO s)).af<(K+(r:au)*(RO s)).af:=by
   rw[←he,dN]
   exact RQ.strictMono (QF _ hQ)
  obtain⟨p,hp,Eg⟩:=hR _ hb
  rw[←he,eD]at hp
  exact Eg.not_gt (ar hp)
 ·have he:=cM K s hK ht dm hR
  have hb:(K+(t:au)*(RO s)).af<(K+(r:au)*(RO s)).af:=by
   rw[←he,fQ]
   exact RQ.strictMono (QF _ hQ)
  obtain⟨p,hp,Eg⟩:=hL _ hb
  rw[←he,i0]at hp
  exact Eg.not_gt (aD hp)
lemma eI{r:ℝ}
  (Fa:r≠0)(HB:r≠1)(EM:r≠-1)
  (hf:(r:au.{u}).af<RQ Co):
  ∃t:ℝ,t≠0∧((r:au.{u})=bs (t:au.{u})∨
   (r:au.{u})=aW (t:au.{u})):=by
 have hb:1<(r:au.{u}).af:=by
  by_contra hn
  rcases zK.mp (PM hn)with h0 | h1 | OF
  ·exact Fa (Real.iF.{u}.mp (by simpa using h0))
  ·exact HB (Real.iF.{u}.mp (by simpa using h1))
  ·exact EM (Real.iF.{u}.mp (by simpa using OF))
 obtain⟨n,hn⟩:=aa.lt_omega0.mp hf
 have hn2:2≤n:=by
  have hh:(1:aa.{u})<(n:aa.{u}):=by simpa only[hn]using hb
  exact_mod_cast hh
 cases n with
 | zero=>omega
 | succ n=>
  have yT:(n:aa.{u})+1=(r:au.{u}).af:=by
   simpa only[Qo,Qj]using hn.symm
  have sO:(n:aa.{u})<(r:au.{u}).af:=by
   rw[←yT]
   exact Qb _
  obtain⟨t,ht⟩:=eH r (n:aa.{u})
  have Nm:(t:au.{u}).af=(n:aa.{u}):=by
   rw[ht,aA _ sO.le]
  have OG:t≠0:=by
   intro he
   have OH:(n:aa.{u})=0:=by simpa only[he,Real.ca,
    nC]using Nm.symm
   have:n=0:=by exact_mod_cast OH
   omega
  refine⟨t,OG, ?_⟩
  rcases Qd (t:au.{u}) (r:au.{u})with Ed | he | AX
  ·left
   have hh:=lQ (r:au.{u}) yT.le
    (by simpa only[←ht]using Ed)
   rw[yT,a1,←ht]at hh
   exact hh
  ·have hh:=Lt af he
   rw[Nm]at hh
   exact(sO.ne hh).elim
  ·right
   have hh:=ec (r:au.{u}) yT.le
    (by simpa only[←ht]using AX)
   rw[yT,a1,←ht]at hh
   exact hh
lemma gY
  (K s:au.{u})(hK:K.support⊆If s){r:ℝ}(hr:r≠0)
  (hf:(r:au.{u}).af<RQ Co)
  (hL:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈av (K+(r:au)*(RO s)),a<p.af)
  (hR:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈ai (K+(r:au)*(RO s)),a<p.af):
  r=1∨r=-1:=by
 by_cases HB:r=1
 ·exact PP HB
 ·right
  by_contra EM
  obtain⟨t,ht,dm⟩:=eI hr HB EM hf
  exact ga K s hK ht dm hL hR
end au
namespace au
open Set
lemma ua(n:ℕ):
  Real.aM ((2:ℝ)⁻¹^n)=(2:au.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qs,Sd,ih,Real.gA]
  norm_num only[Real.f2]
  rw[Qs]
lemma kH(K s:au.{u})
  (hK:K.support⊆If s){t:ℝ}(ht:t≠0){b:au.{u}}
  (hb:b∈ai ((RO s))):
  ∃p∈ai (K+(t:au)*(RO s)),p≤K+b:=by
 obtain⟨w,hw,n,Ks⟩:=cm hb
 have FQ:0<(2:ℝ)⁻¹^(n+1):=by positivity
 obtain⟨p,hp,gW⟩:=cw
  (eQ K s hK ht) hw FQ
 have HC:=a0 t FQ (al.mp hw).2
 rw[ua]at gW HC
 have he:2*((2:au.{u})⁻¹^(n+1)*(RO w))=
   (2:au)⁻¹^n*(RO w):=by
  rw[Qs]
  field_simp
 refine⟨p,hp, ?_⟩
 linarith only[gW,HC,he,Ks]
lemma mn{W Z:au.{u}}
  (kL:ab Z W.af=W)
  (dA:∀p∈ai Z,∃q∈ai W,q≤p):
  ai Z=ai W:=by
 apply SS
 ·intro p hp
  obtain⟨q,hq,BW⟩:=dA p hp
  have OI:=ay kL hq
  have HG:=(al.mp hp).1
  have Ed:=bB (ar hp).le
   (al.mp OI).2.le (by rwa[HG])
  rw[HG]at Ed
  exact al.mpr
   ⟨dH (al.mp hq).1 Ed,
     (al.mp hq).2.trans_le BW⟩
 ·exact ay kL
lemma fC
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (dm:(r:au.{u})=bs (t:au.{u})):
  ai (K+(r:au)*(RO s))=
   ai (K+(t:au)*(RO s)):=by
 have Ed:t<r:=RY.mp (by rw[dm];exact iH _)
 have u6:ab (r:au.{u}) (t:au).af=t:=by
  rw[dm]
  exact cn _
 have kL:=bq K s hK u6
 have Nn:ai (r:au.{u})=ai (t:au.{u}):=by
  rw[dm,td]
 have OJ:(t:au.{u})≠0:=by simpa using ht
 have HI:ab (K+(t:au)*(RO s)) K.af=K:=by
  apply bG
  rw[tF OJ (fi _),nF,g4,PZ]
  exact hK
 apply mn kL
 intro p hp
 rcases bT hp with⟨q,hq,BW⟩ | ⟨q,hq,BW⟩
 ·by_cases sQ:0<r
  ·have OK:=ay HI hq
   refine⟨q,OK, ?_⟩
   have Fa:=mul_nonneg (Sc.mpr sQ).le (b0 s)
   exact(PU Fa).trans BW
  ·have CR:t<0:=Ed.trans_le (PM sQ)
   have OL:K∈ai (K+(t:au)*(RO s)):=by
    apply al.mpr
    refine⟨HI, ?_⟩
    have Jv:=mul_neg_of_neg_of_pos (Real.ys.mpr CR) (a4 s)
    linarith only[Jv]
   have hg:=bk hK
    (ar hq) (-r)
   rw[Qt (PC.mpr (al.mp hq).2),R3,
    neg_mul]at hg
   refine⟨K,OL, ?_⟩
   linarith only[hg,BW]
 ·by_cases sQ:0<r
  ·rcases hU sQ hq with⟨b,hb,OM⟩ |
     ⟨c,hc,No,a,ha,Gr⟩
   ·obtain⟨p0,E9,Mn⟩:=kH K s hK ht hb
    exact⟨p0,E9,Mn.trans ((PV OM K).trans BW)⟩
   ·have Np:(c:au.{u})∈ai (t:au.{u}):=by rwa[←Nn]
    have Mo:t<c:=RY.mp (al.mp Np).2
    have E9:=aI K s hK Mo
     (al.mp Np).1 ha
    exact⟨_,E9,(PV Gr K).trans BW⟩
  ·have Mp:r≠0:=by
    intro he
    have IC:(t:au.{u})∈av (r:au.{u}):=
     ax.mpr ⟨u6,RY.mpr Ed⟩
    simp only[he,Real.ca,yM,Set.mem_empty_iff_false]at IC
   have Bz:r<0:=Qn (PM sQ) Mp
   have CR:t<0:=Ed.trans Bz
   have ON:-q∈av (((-r:ℝ):au.{u})*(RO s)):=by
    simpa only[R3,neg_mul]using dE.mpr hq
   rcases ik (neg_pos.mpr Bz) ON with
     ⟨a,ha,GU⟩ | ⟨c,hc,No,a,ha,Gr⟩
   ·have E9:=aI K s hK CR
     (by simp) ha
    refine⟨K-a, ?_, ?_⟩
    ·simpa only[Real.ca,zero_mul,zero_sub,P8,PZ]using E9
    ·linarith only[GU,BW]
   ·have IJ:((-c:ℝ):au.{u})∈ai (r:au.{u}):=by
     have hh:=c0.mpr No
     simpa only[R3,PY]using hh
    rw[Nn]at IJ
    have Mo:t< -c:=RY.mp (al.mp IJ).2
    have E9:=aI K s hK Mo
     (al.mp IJ).1 ha
    refine⟨_,E9, ?_⟩
    rw[R3,neg_mul]
    linarith only[Gr,BW]
lemma gZ
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (dm:(r:au.{u})=bs (t:au.{u}))
  (dA:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈ai (K+(r:au)*(RO s)),a<p.af):False:=by
 have Ed:t<r:=RY.mp (by rw[dm];exact iH _)
 have u6:ab (r:au.{u}) (t:au).af=t:=by
  rw[dm]
  exact cn _
 have kL:=bq K s hK u6
 have hW:K+(t:au)*(RO s)∈av (K+(r:au)*(RO s)):=
  ax.mpr ⟨kL,
   PW (Qx (RY.mpr Ed) (a4 s)) K⟩
 obtain⟨p,hp,Eg⟩:=dA _ (aD hW)
 rw[fC K s hK ht dm]at hp
 exact Eg.not_gt (ar hp)
lemma eR
  (K s:au.{u})(hK:K.support⊆If s){r:ℝ}(hr:r≠0)
  (hf:(r:au.{u}).af<RQ Co)
  (dA:∀a<(K+(r:au)*(RO s)).af,
    ∃p∈ai (K+(r:au)*(RO s)),a<p.af):
  r=1∨∃t:ℝ,(r:au.{u})=aW (t:au.{u}):=by
 by_cases HB:r=1
 ·exact PP HB
 ·right
  by_cases EM:r=-1
  ·refine⟨0, ?_⟩
   rw[EM,Real.ca]
   apply et
   ·simp
   ·simp
   ·norm_num
  ·obtain⟨t,ht,dm⟩:=eI hr HB EM hf
   rcases dm with dm | dm
   ·exact(gZ K s hK ht dm dA).elim
   ·exact⟨t,dm⟩
end au
namespace au
open Set
lemma xo(r t:ℝ)
  (h:(r:au.{u})=bs (t:au.{u})):
  ((-r:ℝ):au.{u})=aW ((-t:ℝ):au.{u}):=by
 rw[R3,R3,h]
 rw[←sP,dw,PY,p3]
lemma eJ
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}
  (dm:(r:au.{u})=bs (t:au.{u}))
  {a:au.{u}}(ha:a∈av ((RO s))):
  K+((t:au)*(RO s)+a)∈av (K+(r:au)*(RO s)):=by
 have Kv:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have By:=xo r t dm
 have IM:-r< -t:=RY.mp (by rw[By];exact c4 _)
 have u6:ab ((-r:ℝ):au.{u})
   (((-t:ℝ):au.{u})).af=((-t:ℝ):au.{u}):=by
  rw[By]
  exact aZ _
 have h:=aI (-K) s Kv IM u6 ha
 have hZ:-K+((-r:ℝ):au.{u})*(RO s)=-(K+(r:au)*(RO s)):=by
  rw[R3]
  ring
 have hP:-K+(((-t:ℝ):au.{u})*(RO s)-a)=
   -(K+((t:au)*(RO s)+a)):=by
  rw[R3]
  ring
 rw[hZ,hP]at h
 exact c0.mp h
lemma jf
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}
  (dm:(r:au.{u})=bs (t:au.{u}))
  {p:au.{u}}(hp:p∈av (K+(r:au)*(RO s))):
  p≤K+(t:au)*(RO s)∨
   ∃v∈av s,∃n:ℕ,
    p≤K+((t:au)*(RO s)+(n:au)*(RO v)):=by
 have Kv:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have By:=xo r t dm
 have hZ:-K+((-r:ℝ):au.{u})*(RO s)=-(K+(r:au)*(RO s)):=by
  rw[R3]
  ring
 have hW:-K+((-t:ℝ):au.{u})*(RO s)=-(K+(t:au)*(RO s)):=by
  rw[R3]
  ring
 have IG:-p∈ai (-K+((-r:ℝ):au.{u})*(RO s)):=by
  rw[hZ]
  exact c0.mpr hp
 rcases dn (-K) s Kv By IG with
  h | ⟨v,hv,n,hn⟩
 ·left
  rw[hW]at h
  exact neg_le_neg_iff.mp h
 ·right
  refine⟨v,hv,n, ?_⟩
  rw[R3,neg_mul]at hn
  linarith only[hn]
lemma rB{s v:au.{u}}
  (hv:v∈av s)(n:ℕ):
  ((RO (aq v))).val*(n:rq)<((RO (aq s))).val:=by
 have hn:RQ (((RO (aq v))).val*(n:rq))<(RO (aq s)):=by
  rw[aa.c3,aa.bZ,RZ]
  exact aa.dO (ba hv) n
 simpa only[R0]using RV.strictMono hn
lemma ka
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (dm:(r:au.{u})=bs (t:au.{u})):
  aL (K+(t:au)*(RO s)) ((RO (aq s))).val=
   K+(r:au)*(RO s):=by
 let W:=K+(t:au)*(RO s)
 let Z:=K+(r:au)*(RO s)
 have hW:W∈av Z:=by
  have hh:=eJ K s hK dm
   (bw (a4 s))
  simpa only[PH]using hh
 have hR:ai Z=ai W:=
  fC K s hK ht dm
 have sf (v:au.{u}) (hv:v∈av s) (n:ℕ):
   W+(n:au)*(RO v)∈av Z∧
   (W+(n:au)*(RO v)).af=
     RQ (W.af.val+((RO (aq v))).val*(n:rq)):=by
  have EL:=j7 K s hK ht hv n
  change aL W _=_ at EL
  constructor
  ·have hh:=eJ K s hK dm
    (bj hv n)
   simpa only[W,PG]using hh
  ·rw[←EL,dN]
 have hQ:0<((RO (aq s))).val:=by
  simpa only[aa.ia]using RV.strictMono
   (aa.a4 (aq s))
 have hB:W.af<RQ (W.af.val+((RO (aq s))).val):=
  RQ.strictMono (QF _ hQ)
 have DD:Z.af≤RQ (W.af.val+((RO (aq s))).val):=by
  apply(f7 _ _).mpr
  constructor
  ·intro p hp
   rcases jf K s hK dm hp with
    OO | ⟨v,hv,n,IG⟩
   ·exact(cI hp OO (ax.mp hW).2.le).trans_lt hB
   ·have hb:=cI hp (by simpa only[W,PG]using IG)
     (ax.mp (sf v hv n).1).2.le
    rw[(sf v hv n).2]at hb
    exact hb.trans_lt (RQ.strictMono
     ((QX W.af.val).strictMono (rB hv n)))
  ·intro p hp
   rw[hR]at hp
   exact(ar hp).trans hB
 have DE:RQ (W.af.val+((RO (aq s))).val)≤Z.af:=by
  by_cases BX:aq s=0
  ·have hb:=Order.add_one_le_of_lt (aD hW)
   simpa only[BX,aa.g3,aa.ya,aa.rM,
    RZ]using hb
  ·have Ku:W.af.val≤Z.af.val:=
    RV.monotone (aD hW).le
   have IL:(RO (aq s))≤RQ (Z.af.val-W.af.val):=by
    apply(aa.qu BX).mpr
    intro α DF n
    obtain⟨v,hv,FU⟩:=bo DF
    have hb:=aD (sf v hv n).1
    rw[(sf v hv n).2]at hb
    have um:=RV.strictMono hb
    simp only[R0]at um
    have CP:RQ (((RO (aq v))).val*(n:rq))≤
      RQ (Z.af.val-W.af.val):=
     RQ.monotone ((Ordinal.le_sub_of_le Ku).mpr um.le)
    rw[aa.c3,aa.bZ,
     RZ]at CP
    exact(Qu (aa.cr.mpr FU) bot_le).trans CP
   have Ej:=RV.monotone IL
   simp only[R0]at Ej
   apply RV.le_iff_le.mp
   simpa only[R0]using((Ordinal.le_sub_of_le Ku).mp Ej)
 change aL W ((RO (aq s))).val=Z
 exact(ig _ _ _).mpr ⟨PF DD DE,hR⟩
lemma lD
  (K s:au.{u})(hK:K.support⊆If s){r:ℝ}(hr:r≠0)
  (hf:(r:au.{u}).af<RQ Co):
  ∃q:Do,q≠0∧(q:au.{u})=bs (r:au.{u})∧
   aL (K+(r:au)*(RO s)) ((RO (aq s))).val=
    K+(q:au)*(RO s):=by
 have IN:(bs (r:au.{u})).af<RQ Co:=by
  rw[eV]
  obtain⟨n,hn⟩:=aa.lt_omega0.mp hf
  rw[hn]
  exact_mod_cast aa.natCast_lt_omega0 (n+1)
 obtain⟨q,hq⟩:=fR.mp IN
 have OP:q≠0:=by
  intro he
  have hh:(bs (r:au.{u})).af=0:=by rw[←hq,he];simp
  simp only[eV,aa.va,one_ne_zero,and_false]at hh
 have dm:((q.toRat:ℝ):au.{u})=bs (r:au.{u}):=by
  simpa only[R5]using hq
 refine⟨q,OP,hq, ?_⟩
 have hh:=ka K s hK hr dm
 simpa only[R5]using hh
end au
namespace au
open Ordinal
lemma ub(x:au.{u}){a b:aa.{u}}
  (hab:a≤b)(hb:b≤x.af):
  aq (ab x a)≤aq (ab x b):=by
 have ha:a≤(ab x b).af:=by
  rw[aA x hb]
  exact hab
 simpa only[aH x hab hb]using
  a6 (ab x b) ha
lemma pI(x:au.{u}){a b:aa.{u}}
  (hab:a<b)(hb:b≤x.af)(hl:ab x a<x):
  aq (ab x a)<aq (ab x b):=by
 have ha:a<(ab x b).af:=by
  rw[aA x hb]
  exact hab
 have hv:=aH x hab.le hb
 have h:=bO (ab x b) ha
  (by rw[hv];exact(bx x hab hb).mpr hl)
 rwa[hv]at h
lemma pn(C x:au.{u})
  (j:aR C x):
  ∀b<aq x,∃i:H3 j,
   b≤aq (ab x (RQ i.1.1.toOrd.1)):=by
 intro b hb
 obtain⟨z,hz,It⟩:=bo hb
 obtain⟨a,ha,z7,hl⟩:=bb.mp hz
 let k:aR C x:=
  ⟨AP ⟨a.val,RV.strictMono ha⟩,by
    apply bm.mpr
    left
    simpa only[PO,PI,RZ,z7]
     using hl⟩
 refine⟨⟨max j k,le_max_left j k⟩, ?_⟩
 have hk:b≤aq (ab x (RQ k.1.toOrd.1)):=by
  simpa only[k,PO,PI,RZ,z7]
   using It
 apply hk.trans
 apply ub x
 ·exact RQ.monotone (AP.symm.monotone (Rd j k))
 ·exact(RQ.strictMono (CO.1 (max j k).1.toOrd.2)).le
lemma u7 (C x : au.{u}) (j : aR C x) :
  Co≤typeLT (Σₗ i:H3 j,
   ((RO (aq (ab x (RQ i.1.1.toOrd.1))+1))).val.ToType):=by
 let W (i:H3 j):=
  ((RO (aq (ab x (RQ i.1.1.toOrd.1))+1))).val.ToType
 have h:=Ordinal.rg W ⟨j,le_refl j⟩
 rw[PJ]at h
 apply QI ?_ h
 change Co≤((RO (aq (ab x
  (RQ j.1.toOrd.1))+1))).val
 simpa only[aa.Cy,R0]using
  RV.monotone (aa.cr.mpr
   (show (1 : aa.{u}) ≤
     aq (ab x (RQ j.1.toOrd.1))+1 from
          Rv bot_le))
lemma js (C x:au.{u})
  (j:aR C x)
  (Ek:∀i:H3 j,ab x (RQ i.1.1.toOrd.1)<x):
  ag C x=RQ
   ((ag C (ab x (RQ j.1.toOrd.1))).val +
     ((RO (aq x))).val):=by
 let p (i:H3 j):=aq (ab x (RQ i.1.1.toOrd.1))
 have hp:St p:=by
  intro i k J1
  apply pI x
  ·exact RQ.strictMono (AP.symm.strictMono J1)
  ·exact(RQ.strictMono (CO.1 k.1.1.toOrd.2)).le
  ·exact Ek i
 have he:=aa.kT p (aq x) hp
  (fun i↦bO x
    (RQ.strictMono (CO.1 i.1.1.toOrd.2)) (Ek i))
  (pn C x j)
 rw[Ordinal.one_add_of_omega0_le (u7 C x j)]at he
 have J2:=Lt RV he
 rw[R0]at J2
 rw[cA C x j,J2]
lemma qN (C x : au.{u}) {a : rq.{u}} (ha : a ≠ 0) :
  ag C (aL x a)=RQ
   ((ag C x).val+((RO (aq (aL x a)))).val):=by
 have z6:x.af<(aL x a).af:=by
  simpa only[dV]using fM x
   (QL.mpr ha)
 let j:aR C (aL x a):=
  ⟨AP ⟨x.af.val,RV.strictMono z6⟩,by
    apply bm.mpr
    left
    simpa only[PO,PI,
     RZ,cz,dV]using
          cU x (QL.mpr ha)⟩
 have hp (i:H3 j):ab (aL x a)
   (RQ i.1.1.toOrd.1)<aL x a:=by
  apply iY
  ·have hi:=AP.symm.monotone i.2
   change(AP _).toOrd.1≤ i.1.1.toOrd.1 at hi
   simpa only[PO,PI,RZ]using
    RQ.monotone hi
  ·exact RQ.strictMono (CO.1 i.1.1.toOrd.2)
 simpa only[j,PO,PI,RZ,
  cz]using
   js C (aL x a) j hp
lemma h6(C x:au.{u})
  {a:aa.{u}}(ha:a≤x.af)
  (hp:aq (ab x a)<aq x):
  ag C (ab x a)<ag C x:=by
 obtain⟨z,hz,ED⟩:=bo hp
 obtain⟨b,hb,Ct,hl⟩:=bb.mp hz
 have hab:a≤b:=by
  apply PM
  intro z6
  have h:=pI x z6 ha (Ct▸hl)
  rw[Ct]at h
  exact h.not_ge ED
 have yZ:a≤(ab x b).af:=by
  rw[aA x hb.le]
  exact hab
 have h:=cQ C (ab x b) yZ
 rw[aH x hab hb.le,Ct]at h
 exact h.trans_lt (gw C hz)
lemma gk{C x y:au.{u}}
  (hy:y∈ai x)(lK:y≤C)(hp:aq y<aq x):
  RQ ((ag C y).val+((RO (aq y+1))).val+
   ((RO (aq x))).val)≤ag C x:=by
 obtain⟨a,ha,rfl,hr⟩:=aY.mp hy
 have Nq:a+1≤x.af:=Qg.mpr ha
 have he:=ec x Nq hr
 have BT:aq (ab x (a+1))<aq x:=by
  rw[he,pE]
  exact hp
 have hs:=h6 C x Nq BT
 have hR:ab x a∈ai (aW (ab x a)):=
  al.mpr
   ⟨aZ _,c4 _⟩
 have x0:=eG hR lK
 rw[←he]at x0
 simpa only[R0]using
  mi (x0.trans_lt hs)
lemma nO{C x y:au.{u}}
  (hy:y∈ai x)(lK:y≤C):
  RQ ((ag C y).val+((RO (aq y+1))).val+
   if aq y<aq x then((RO (aq x))).val else 0)≤
    ag C x:=by
 split_ifs with hp
 ·exact gk hy lK hp
 ·simpa only[PH]using eG hy lK
end au
namespace au
open Ordinal
lemma gU(C x:au.{u})
  (j:aR C x)(p:aa.{u})
  (hp:∀i:H3 j,
    aq (ab x (RQ i.1.1.toOrd.1))=p):
  ag C x=RQ
   ((ag C (ab x (RQ j.1.toOrd.1))).val +
     ((RO (p+1))).val*typeLT (H3 j)):=by
 rw[cA C x j]
 have he:typeLT (Σₗ i:H3 j,
   ((RO (aq (ab x (RQ i.1.1.toOrd.1))+1))).val.ToType)=
   typeLT (Σₗ _i:H3 j,((RO (p+1))).val.ToType):=by
  apply Ordinal.kC _ _ (OrderIso.refl (H3 j))
  intro i
  simp only[PJ,hp]
 rw[he,Ordinal.t5,PJ]
end au
namespace au
open Ordinal
lemma c6 (C x : au.{u})
  (h:∀y∈ai x,¬y≤C):ag C x=(RO (aq x)):=by
 rw[dr]
 have hs:{i:x.af.val.ToType |
   ab x (RQ i.toOrd.1)<x∨
    ab x (RQ i.toOrd.1)≤C}=
   {i | ab x (RQ i.toOrd.1)<x}:=by
  ext i
  change(_∨_)↔_
  constructor
  ·rintro(hl | hC)
   ·exact hl
   ·by_contra hn
    have hi:RQ i.toOrd.1<x.af:=RQ.strictMono (CO.1 i.toOrd.2)
    have oI:ab x (RQ i.toOrd.1)≠x:=by
          intro he
          have hb:=aA x hi.le
          rw[he]at hb
          exact hi.ne hb.symm
    have hr:x<ab x (RQ i.toOrd.1):=
          Qn (PM hn) oI.symm
    exact h _ (aY.mpr ⟨_,hi,rfl,hr⟩) hC
  ·exact PP
 rw[hs,d2]
lemma eW{C x y z:au.{u}}
  (hy:y∈ai x)(lK:y≤C)
  (hz:z∈ai x)(w9:y.af≤z.af):z≤C:=by
 have qb:=al.mp hy
 have uE:=al.mp hz
 have h:=fc (C:=C) w9
  (ar hz).le
  (by rw[qb.1];exact qb.2) (by rw[qb.1];exact lK)
 simpa only[uE.1]using h
lemma fm{C x:au.{u}}
  {a:aa.{u}}(oI:∃y∈ai x,y≤C)
  (lh:∀y∈ai x,y≤C→y.af<a):
  ∀z∈ai x,z.af<a:=by
 obtain⟨y,hy,lK⟩:=oI
 intro z hz
 rcases le_total z.af y.af with x3 | w9
 ·exact x3.trans_lt (lh y hy lK)
 ·exact lh z hz (eW hy lK hz w9)
lemma gv(x:au.{u})
  {a:aa.{u}}(ha:a≤x.af)
  (hR:∀y∈ai x,y.af<a):
  aL (ab x a) (x.af.val-a.val)=x:=by
 apply(ig _ _ _).mpr
 constructor
 ·rw[aA x ha,
   QO (RV.monotone ha),RZ]
 ·apply SS
  ·intro y hy
   have qb:=al.mp hy
   apply al.mpr
   constructor
   ·rw[aH x (hR y hy).le ha,qb.1]
   ·exact(cE ha (hR y hy)).mpr qb.2
  ·apply ay
   rw[aA x ha]
lemma bP(C x:au.{u})
  {a:aa.{u}}(ha:a<x.af)
  (hR:∀y∈ai x,y.af<a):
  aq (ab x a) < aq x ∧
   ag C x=RQ
      ((ag C (ab x a)).val+((RO (aq x))).val):=by
 have he:=gv x ha.le hR
 have sw:0<x.af.val-a.val:=by
  exact QL.mpr (Ordinal.sub_ne_zero_iff_lt.mpr (RV.strictMono ha))
 constructor
 ·have hp:=jl (ab x a) sw
  simpa only[dV,he]using hp
 ·have hc:=qN C (ab x a) (ne_of_gt sw)
  rwa[he]at hc
lemma oe{C x:au.{u}}(hC:x≤C):
  ag C (aW x)=RQ
   ((ag C x).val+((RO (aq x+1))).val):=by
 have hx:x.af<(aW x).af:=by
  rw[db]
  exact Qb _
 let j:aR C (aW x):=
  ⟨AP ⟨x.af.val,RV.strictMono hx⟩,by
    apply bm.mpr
    right
    simpa only[PO,PI,RZ,
     aZ]using hC⟩
 have Kx (i:aR C (aW x)):i≤j:=by
  change i.1≤AP _
  apply AP.symm.le_iff_le.mp
  rw[PI]
  change i.1.toOrd.1≤x.af.val
  have he:(aW x).af.val=x.af.val+1:=
   (Lt RV (db x)).trans (aa.f1 _)
  exact Qi.mp (i.1.toOrd.2.trans_eq he)
 let:Unique (H3 j):=
  { default := ⟨j, le_refl j⟩
    uniq:=fun i↦Subtype.ext (PF (Kx i.1) i.2)}
 have hp (i:H3 j):
   aq (ab (aW x) (RQ i.1.1.toOrd.1))=
    aq x:=by
  have hi:i=⟨j,le_refl j⟩:=Subsingleton.elim _ _
  rw[hi]
  simp only[j,PO,PI,RZ,
   aZ]
 have h:=gU C (aW x)
  j (aq x) hp
 rw[Ordinal.type_eq_one_of_unique,mul_one]at h
 simpa only[j,PO,PI,RZ,
  aZ]using h
lemma jt{C x y:au.{u}}
  (hy:y∈ai x)(lK:y≤C)
  (yT:∀z∈ai x,z≤C→z.af≤y.af):
  ag C x=RQ
   ((ag C y).val + ((RO (aq y + 1))).val +
     if aq y<aq x then((RO (aq x))).val else 0):=by
 have ha:y.af+1≤x.af:=
  Qg.mpr (ar hy)
 have hR:∀z∈ai x,z.af<y.af+1:=
  fm ⟨y,hy,lK⟩
   (fun z hz FV↦(yT z hz FV).trans_lt (Qb _))
 have ht:ab x (y.af+1)=aW y:=by
  have ht:=ec x ha
   (by rw[(al.mp hy).1];exact(al.mp hy).2)
  simpa only[(al.mp hy).1]using ht
 have hp:aq (ab x (y.af+1))=aq y:=by
  rw[ht,pE]
 have hc:ag C (ab x (y.af+1))=
   RQ ((ag C y).val+((RO (aq y+1))).val):=by
  rw[ht,oe lK]
 rcases ha.lt_or_eq with ha | ha
 ·obtain⟨BT,he⟩:=bP C x ha hR
  rw[hp]at BT
  rw[hc,R0]at he
  rw[if_pos BT]
  exact he
 ·have he:ab x (y.af+1)=x:=by
   rw[ha,a1]
  rw[he]at hp hc
  rw[hp,if_neg (Ql (aq y)),PH]
  exact hc
end au
namespace aa
variable{x y a d:aa.{u}}
lemma q0(hx:x<(RO a))(hy:y<(RO (d+1))):
  x*y<(RO (a+d)):=by
 obtain rfl | ha:=PN a 0
 ·have Iz:x=0:=by simpa using hx
  simp[Iz]
 obtain⟨c,Gr,n,Jm⟩:=(qt ha).mp hx
 obtain⟨m,OQ⟩:=wR.mp hy
 calc
  x*y≤((RO c)*n)*((RO d)*m):=Qa Jm.le OQ.le
  _=(RO (c+d))*(n*m:ℕ):=by rw[eS,Nat.cast_mul];ac_rfl
  _<(RO (a+d)):=dO (P9 Gr AE) (n*m)
lemma po(gE:aa.{u})
  (hx:x<of (gE.val+((RO a)).val))(hy:y<(RO (d+1))):
  x*y<gE*y+(RO (a+d)):=by
 obtain⟨c,hc,OR⟩:=(Ordinal.lt_add_iff (fi a)).mp hx
 have Jm:x≤gE+of c:=
  (of.monotone OR).trans (zu gE (of c))
 calc
  x*y≤(gE+of c)*y:=Qa Jm AE
  _=gE*y+of c*y:=P7 ..
  _<gE*y+(RO (a+d)):=
   QE AE (q0 hc hy)
lemma sg(gE:aa.{u})(hy:(RO d)<y):
  gE*y+(RO (a+d))<(gE+(RO a))*y:=by
 rw[P7,eS]
 exact QE AE (Ru hy (a4 a))
lemma u8(gE:aa.{u})
  (AM:of (gE.val+((RO a)).val)=gE+(RO a))
  (OS:(RO d)≤y)(Lg:y<(RO (d+1)))
  (hc:∀b<(gE+(RO a))*y,
    ∃z<gE+(RO a),b≤z*y):y=(RO d):=by
 by_contra h
 have hy:(RO d)<y:=Qn OS (Ne.symm h)
 obtain⟨z,hz,hb⟩:=hc (gE*y+(RO (a+d)))
  (sg gE hy)
 rw[←AM]at hz
 exact(po gE hz Lg).not_ge hb
lemma qO(gE:aa.{u})
  (AM:of (gE.val+((RO a)).val)=gE+(RO a))(hy:y≠0)
  (hc:∀b<(gE+(RO a))*y,
    ∃z<gE+(RO a),b≤z*y):∃d,y=(RO d):=by
 have Jy:y.val≠0:=by simpa using hy
 refine⟨of (Ordinal.log Co y.val),u8 gE AM ?_ ?_ hc⟩
 ·simpa only[rW,b1]using
   of.monotone (Ordinal.opow_log_le_self Co Jy)
 ·simpa only[QQ,rW,rM,b1]using
   of.strictMono (RN QS y.val)
end aa
namespace aa
open Set Ordinal
lemma qP{α:Type u}[L1 α][We α]
  {s t:Se α}(Ep:s⊆t){x:α}(hx:x∈t)(hl:∀y∈s,y<x):
  typeLT s<typeLT t:=by
 let f:s→IR (⟨x,hx⟩:t):=fun y↦⟨⟨y,Ep y.2⟩,hl y y.2⟩
 have hf:St f:=fun _ _ h↦h
 exact((Re f hf).ordinal_type_le.trans_eq
  (Rl (⟨x,hx⟩:t))).trans_lt (Rm _ _)
lemma h7{α:Type u}[L1 α][We α]
  (s:Se α):of (typeLT α)≤of (typeLT s)+of (typeLT (sᶜ:Se α)):=by
 classical
 let F (x:α):aa.{u}:=
  of (typeLT {z:α | z∈s∧z<x})+of (typeLT {z:α | z∈sᶜ∧z<x})
 have HJ (t:Se α) {x y:α} (nf:x≤y):
   of (typeLT {z:α | z∈t∧z<x})≤
    of (typeLT {z:α | z∈t∧z<y}):=
  of.monotone (type_mono fun _ hz↦⟨hz.1,hz.2.trans_le nf⟩)
 have wH (t:Se α) {x y:α} (nf:x<y) (hx:x∈t):
   of (typeLT {z:α | z∈t∧z<x})<
    of (typeLT {z:α | z∈t∧z<y}):=
  of.strictMono (qP
   (fun _ hz↦⟨hz.1,hz.2.trans nf⟩) ⟨hx,nf⟩ (fun _ hz↦hz.2))
 have hF:St F:=by
  intro x y nf
  by_cases hx:x∈s
  ·exact P9 (wH s nf hx) (HJ sᶜ nf.le)
  ·exact QE (HJ s nf.le) (wH sᶜ nf hx)
 have lh (x:α):F x<of (typeLT s)+of (typeLT (sᶜ:Se α)):=by
  have AV (t:Se α):of (typeLT {z:α | z∈t∧z<x})≤of (typeLT t):=
   of.monotone (type_mono fun _ hz↦hz.1)
  have sO (t:Se α) (hx:x∈t):
    of (typeLT {z:α | z∈t∧z<x})<of (typeLT t):=
   of.strictMono (qP (fun _ hz↦hz.1) hx (fun _ hz↦hz.2))
  by_cases hx:x∈s
  ·exact P9 (sO s hx) (AV sᶜ)
  ·exact QE (AV s) (sO sᶜ hx)
 let f:α→(of (typeLT s)+of (typeLT (sᶜ:Se α))).val.ToType:=
  fun x↦AP ⟨(F x).val,val.strictMono (lh x)⟩
 have hf:St f:=by
  intro x y nf
  exact AP.strictMono (val.strictMono (hF nf))
 simpa only[PJ,b1]using
  of.monotone (Re f hf).ordinal_type_le
end aa
namespace aa
open Set Ordinal
lemma me(a:aa.{u}):
  a=0∨(∃c,a=(RO c))∨
   ∃ti vR:aa.{u},ti<a∧vR<a∧a=ti+vR∧
    a.val=ti.val+vR.val:=by
 by_cases ha:a=0
 ·exact PP ha
 by_cases hp:∃c,a=(RO c)
 ·exact PX (PP hp)
 have EI:a.val≠0:=by simpa using ha
 let c:=Ordinal.log Co a.val
 have EJ:Co^c≤a.val:=Ordinal.opow_log_le_self _ EI
 have E5:a.val<Co^(c+1):=by
  simpa only[QQ]using
   RN QS a.val
 have hr:a.val-Co^c<a.val:=
  Ordinal.sub_omega0_opow_log_lt EI
 have mh:=QO EJ
 refine PX (PX ⟨(RO (of c)),of (a.val-Co^c), ?_,hr, ?_, ?_⟩)
 ·apply Qn (of.monotone EJ)
  intro he
  exact hp ⟨of c,he.symm⟩
 ·have h:=dY (hr.trans E5)
  rw[mh,b1]at h
  exact h
 ·simpa only[c3,b3]using mh.symm
def iR(a b:aa.{u}):Prop:=
 ∀(γ:Type u) [L1 γ] [We γ]
  (p q:γ→aa.{u}),
  (∀x,p x<a)→(∀x,q x<b)→
  (∀x y,p x≤p y→q x≤q y→x≤y)→
  of (typeLT γ)≤a*b
lemma iR.z8{a b:aa.{u}}(h:iR a b):iR b a:=by
 intro γ _ _ p q hp hq hm
 simpa only[H4]using h γ q p hq hp (fun x y hq hp↦hm x y hp hq)
lemma rh(b:aa.{u}):iR 0 b:=by
 intro γ _ _ p q hp hq hm
 let:IsEmpty γ:=⟨fun x↦(not_lt_of_ge (bot_le:(0:aa.{u})≤p x)) (hp x)⟩
 simp[RB]
lemma sh{a ti vR b:aa.{u}}
  (hn:a=ti+vR)(ho:a.val=ti.val+vR.val)
  (Mq:iR ti b)(h₁:iR vR b):iR a b:=by
 intro γ _ _ p q hp hq hm
 let s:Se γ:={x | p x<ti}
 have hs:of (typeLT s)≤ti*b:=
  Mq s (fun x:s↦p x) (fun x:s↦q x) (fun x↦x.2) (fun x↦hq x)
   (fun x y hx hy↦hm x y hx hy)
 have FW (x:(sᶜ:Se γ)):ti.val≤(p x).val:=
  val.monotone (PM x.2)
 have Ix (x:(sᶜ:Se γ)):of ((p x).val-ti.val)<vR:=by
  rw[←b1 vR]
  apply of.strictMono
  apply(Ordinal.sub_lt_of_le (FW x)).mpr
  rw[←ho]
  exact val.strictMono (hp x)
 have Mr (x y:(sᶜ:Se γ))
   (h:of ((p x).val-ti.val)≤of ((p y).val-ti.val)):p x≤p y:=by
  apply val.le_iff_le.mp
  calc
   (p x).val=ti.val+((p x).val-ti.val):=
     (QO (FW x)).symm
   _≤ti.val+((p y).val-ti.val):=L2 AE (val.monotone h)
   _=(p y).val:=QO (FW y)
 have ht:of (typeLT (sᶜ:Se γ))≤vR*b:=
  h₁ (sᶜ:Se γ) (fun x:(sᶜ:Se γ)↦of ((p x).val-ti.val)) (fun x↦q x)
   Ix (fun x↦hq x) (fun x y hx hy↦hm x y (Mr x y hx) hy)
 calc
  of (typeLT γ)≤of (typeLT s)+of (typeLT (sᶜ:Se γ)):=
   h7 s
  _≤ti*b+vR*b:=L2 hs ht
  _=a*b:=by rw[←P7,←hn]
lemma AN{a b:aa.{u}}
  (IH:∀a' b',a'≤(RO a)→b'≤(RO b)→(a'<(RO a)∨b'<(RO b))→
    iR a' b'):iR ((RO a)) ((RO b)):=by
 intro γ _ _ p q hp hq hm
 have BY (z:γ):of (typeLT (IR z))<(RO a)*(RO b):=by
  let s:Se (IR z):={x | p x<p z}
  have hs:of (typeLT s)≤p z*(RO b):=
   IH (p z) ((RO b)) (hp z).le AE (PP (hp z)) s
    (fun x:s↦p x.1) (fun x:s↦q x.1) (fun x↦x.2) (fun x↦hq x.1)
    (fun x y hx hy↦hm x.1 y.1 hx hy)
  have Jl (x:(sᶜ:Se (IR z))):q x.1<q z:=by
   by_contra hn
   exact(Qq x.1.2) (hm z x.1 (PM x.2) (PM hn))
  have ht:of (typeLT (sᶜ:Se (IR z)))≤(RO a)*q z:=
   IH ((RO a)) (q z) AE (hq z).le (PX (hq z)) (sᶜ:Se (IR z))
    (fun x:(sᶜ:Se (IR z))↦p x.1) (fun x↦q x.1)
    (fun x↦hp x.1) Jl (fun x y hx hy↦hm x.1 y.1 hx hy)
  have J6:p z*(RO b)<(RO (a+b)):=
   q0 (hp z) (c9.mpr (Qb b))
  have Ll:(RO a)*q z<(RO (a+b)):=by
   simpa only[H4,Fg]using
    q0 (hq z) (c9.mpr (Qb a))
  calc
   of (typeLT (IR z))≤of (typeLT s)+of (typeLT (sᶜ:Se (IR z))):=
    h7 s
   _≤p z*(RO b)+(RO a)*q z:=L2 hs ht
   _<(RO (a+b)):=ou J6 Ll
   _=(RO a)*(RO b):=eS a b
 by_contra h
 have sO:((RO a)*(RO b)).val<typeLT γ:=by
  simpa only[b3]using val.strictMono (PQ h)
 obtain⟨z,hz⟩:=Ordinal.typein_surj (α:=γ) (· <·) sO
 have h:=BY z
 rw[Rl,hz,b1]at h
 exact(Ql _) h
lemma EN (a b : aa.{u}) : iR a b := by
 have B7:∀n:aa.{u},∀a b:aa.{u},a+b=n→iR a b:=by
  intro n
  induction n using aa.lt_wf.induction with
  | h n IH=>
   intro a b hn
   have ih (a' b':aa.{u}) (ha:a'≤a) (hb:b'≤b)
          (wH:a'<a∨b'<b):iR a' b':=by
    apply IH (a'+b') ?_ a' b' rfl
    rw[←hn]
    rcases wH with yZ | um
    ·exact P9 yZ hb
    ·exact QE ha um
   rcases me a with rfl | ⟨c,rfl⟩ | ⟨ti,vR,HK,HL,Md,OT⟩
   ·exact rh b
   ·rcases me b with rfl | ⟨d,rfl⟩ | ⟨Ms,Fr,HM,HN,Ks,OU⟩
    ·exact(rh ((RO c))).z8
    ·exact AN ih
    ·apply iR.z8
     exact sh Ks OU
           (ih ((RO c)) Ms AE HM.le (PX HM)).z8
           (ih ((RO c)) Fr AE HN.le (PX HN)).z8
   ·exact sh Md OT
          (ih ti b HK.le AE (PP HK))
          (ih vR b HL.le AE (PP HL))
 exact B7 (a+b) a b rfl
lemma qQ{γ:Type u}[L1 γ][We γ]
  (a b:aa.{u})(p q:γ→aa.{u})
  (hp:∀x,p x<a)(hq:∀x,q x<b)
  (hm:∀x y,p x≤p y→q x≤q y→x≤y):
  of (typeLT γ)≤a*b:=
 EN a b γ p q hp hq hm
end aa
def yU{ι:Type v}{κ:Type w}
  [L1 ι][L1 κ](e:ι≃o κ)(A:κ→Type u)
  [∀i,L1 (A i)]:(Σₗ i,A (e i))≃o (Σₗ j,A j) where
 toEquiv:=AC.trans ((Equiv.sigmaCongrLeft e.toEquiv).trans GE)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):κ→κ→Prop) (fun j a b↦a≤b)
   ⟨e i,a⟩ ⟨e j,b⟩↔
   Sigma.Lex ((· <·):ι→ι→Prop) (fun i (a b:A (e i))↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Si]
  ·simp[Si,h]
namespace aa
open Ordinal
def yV{A B C H:Type u}(e:A×B≃C):
  (A×ₗ H)×B≃C×ₗ H where
 toFun x:=GE (e ((AC x.1).1,x.2),(AC x.1).2)
 invFun y:=
  (GE ((e.symm (AC y).1).1,(AC y).2),(e.symm (AC y).1).2)
 left_inv x:=by simp
 right_inv y:=by simp
lemma vE{A B C H:Type u}
  [L1 A][L1 B][L1 C][L1 H]
  (e:A×B≃C)(he:Monotone e):Monotone (yV (H:=H) e):=by
 intro x y nf
 change GE (e ((AC x.1).1,x.2),(AC x.1).2)≤
  GE (e ((AC y.1).1,y.2),(AC y.1).2)
 apply Prod.Lex.toLex_le_toLex'.mpr
 have hx:=Prod.Lex.le_iff'.mp nf.1
 refine⟨he ⟨hx.1,nf.2⟩, ?_⟩
 intro hh
 exact hx.2 (Lt (fun z:A×B↦z.1) (e.injective hh))
lemma cZ{A B:Type u}
  [L1 A][We A][L1 B][We B]
  (h:typeLT A=typeLT B):QB (A≃o B):=by
 obtain⟨e⟩:=Ordinal.type_eq.mp h
 exact⟨RI e⟩
def lj(a b:aa.{u}):Prop:=
 ∃e:((RO a)).val.ToType×((RO b)).val.ToType≃((RO (a+b))).val.ToType,
  Monotone e
lemma lj.GY{a b:aa.{u}}(h:lj a b):
  lj b a:=by
 obtain⟨e,he⟩:=h
 obtain⟨ez⟩:QB (((RO (a+b))).val.ToType≃o ((RO (b+a))).val.ToType):=by
  apply cZ
  exact(PJ _).trans ((Lt (fun x:aa↦((RO x)).val)
   (Fg a b)).trans (PJ _).symm)
 let es:((RO b)).val.ToType×((RO a)).val.ToType≃o
   ((RO a)).val.ToType×((RO b)).val.ToType:=OrderIso.prodComm
 refine⟨es.toEquiv.trans (e.trans ez.toEquiv), ?_⟩
 exact ez.monotone.comp (he.comp es.monotone)
lemma wB(b:aa.{u}):lj 0 b:=by
 obtain⟨Mt⟩:QB (((RO (0:aa.{u}))).val.ToType≃o (1:rq.{u}).ToType):=by
  apply cZ
  calc
   typeLT ((RO (0:aa.{u}))).val.ToType=((RO (0:aa.{u}))).val:=PJ _
   _=(1:rq.{u}):=by simp
   _=typeLT (1:rq.{u}).ToType:=(PJ _).symm
 obtain⟨ez⟩:QB (((RO b)).val.ToType≃o ((RO (0+b))).val.ToType):=by
  apply cZ
  calc
   typeLT ((RO b)).val.ToType=((RO b)).val:=PJ _
   _=((RO (0+b))).val:=by rw[PZ]
   _=typeLT ((RO (0+b))).val.ToType:=(PJ _).symm
 let ep:=OrderIso.prodCongr Mt (OrderIso.refl ((RO b)).val.ToType)
 let eu:=OrderIso.uniqueProd ((RO b)).val.ToType (1:rq.{u}).ToType
 exact⟨ep.toEquiv.trans (eu.toEquiv.trans ez.toEquiv),
  ez.monotone.comp (eu.monotone.comp ep.monotone)⟩
lemma w4{a h r b:aa.{u}}
  (ha:a.val=h.val+r.val)
  (hab:(a+b).val=h.val+(r+b).val)
  (ih:lj r b):lj a b:=by
 obtain⟨e,he⟩:=ih
 obtain ⟨ea⟩ : QB (((RO a)).val.ToType ≃o
   (((RO r)).val.ToType×ₗ ((RO h)).val.ToType)):=by
  apply cZ
  calc
   typeLT ((RO a)).val.ToType=((RO a)).val:=PJ _
   _=((RO h)).val*((RO r)).val:=by simp only[c3,ha,Ordinal.opow_add]
   _=typeLT (((RO r)).val.ToType×ₗ ((RO h)).val.ToType):=by
    exact(Ordinal.iL.trans
         (congrArg₂ (· *·) (PJ _) (PJ _))).symm
 obtain ⟨ez⟩ : QB ((((RO (r + b))).val.ToType ×ₗ ((RO h)).val.ToType) ≃o
   ((RO (a+b))).val.ToType):=by
  apply cZ
  calc
   typeLT (((RO (r+b))).val.ToType×ₗ ((RO h)).val.ToType)=
         ((RO h)).val*((RO (r+b))).val:=
    Ordinal.iL.trans (congrArg₂ (· *·) (PJ _) (PJ _))
   _=((RO (a+b))).val:=by simp only[c3,hab,Ordinal.opow_add]
   _=typeLT ((RO (a+b))).val.ToType:=(PJ _).symm
 let ep:=OrderIso.prodCongr ea (OrderIso.refl ((RO b)).val.ToType)
 refine⟨ep.toEquiv.trans ((yV e).trans ez.toEquiv), ?_⟩
 exact ez.monotone.comp ((vE e he).comp ep.monotone)
lemma DG (a b : aa.{u}) : lj a b := by
 have B7:∀n:aa.{u},∀a b:aa.{u},a+b=n→lj a b:=by
  intro n
  induction n using aa.lt_wf.induction with
  | h n IH=>
   intro a b hn
   have step (a b:aa.{u}) (hn:a+b=n) (z6:b≤a):
          lj a b:=by
    by_cases ha:a=0
    ·subst a
     exact wB b
    have EI:a.val≠0:=by simpa using ha
    let c:=Ordinal.log Co a.val
    let h:aa.{u}:=(RO (of c))
    let r:aa.{u}:=of (a.val-Co^c)
    have EJ:Co^c≤a.val:=Ordinal.opow_log_le_self _ EI
    have E5:a.val<Co^(c+1):=by
          simpa only[QQ]using
           RN QS a.val
    have hr:r<a:=Ordinal.sub_omega0_opow_log_lt EI
    have GZ:a.val=h.val+r.val:=by
          simpa only[h,r,c3,b3]using
           (QO EJ).symm
    have EO:a=h+r:=by
          have hh:=dY (hr.trans E5)
          change of (Co^c+(a.val-Co^c))=h+r at hh
          rw[QO EJ,b1]at hh
          exact hh
    have OV:r+b<(RO (of (c+1))):=
          ou (hr.trans E5) (z6.trans_lt E5)
    have mh:of (h.val+(r+b).val)=h+(r+b):=by
          exact dY OV
    have FX:(a+b).val=h.val+(r+b).val:=by
          rw[EO,PG,←mh,b3]
    apply w4 GZ FX
    exact IH (r+b) (by rw[←hn];exact P9 hr AE) r b rfl
   rcases le_total b a with z6 | hab
   ·exact step a b hn z6
   ·exact(step b a (by simpa[Fg]using hn) hab).GY
 exact B7 (a+b) a b rfl
lemma og(a b:aa.{u}):
  ∃e:((RO a)).val.ToType×((RO b)).val.ToType≃((RO (a+b))).val.ToType,
   Monotone e:=
 DG a b
lemma sy{ι:Type}[Fintype ι][L1 ι]
  (f:ι→aa.{u})(hf:Antitone f):
  of (typeLT (Σₗ i:ι,((RO (f i))).val.ToType))=∑i,(RO (f i)):=by
 let e:=Fintype.orderIsoFinOfCardEq ι rfl
 have ht:=(yU e (fun i↦((RO (f i))).val.ToType)).toRelIsoLT.ordinalType_congr
 calc
  of (typeLT (Σₗ i : ι, ((RO (f i))).val.ToType)) =
      of (typeLT (Σₗ i:Fin (Fintype.card ι),((RO (f (e i)))).val.ToType)):=
   Lt of ht.symm
  _=∑i:Fin (Fintype.card ι),(RO (f (e i))):=
   o5 _ (hf.comp_monotone e.monotone)
  _=∑i:ι,(RO (f i)):=e.toEquiv.sum_comp (fun i↦(RO (f i)))
lemma mf(a:aa.{u}):
  ∃n:ℕ,∃f:Fin n→aa.{u},Antitone f∧a=∑i,(RO (f i))∧
   QB (a.val.ToType≃o (Σₗ i:Fin n,((RO (f i))).val.ToType)):=by
 obtain⟨n,f,hf,ha⟩:=fb a
 refine⟨n,f,hf,ha, ?_⟩
 apply cZ
 have ht:=Lt val (o5 f hf)
 rw[←ha,b3]at ht
 exact(PJ _).trans ht.symm
structure jO(n m:ℕ)where
 fst:Fin n
 DH:Fin m
def wI(n m:ℕ):jO n m≃Fin n×Fin m where
 toFun p:=(p.fst,p.DH)
 invFun p:=⟨p.1,p.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance(n m:ℕ):Fintype (jO n m):=
 Fintype.ofEquiv (Fin n×Fin m) (wI n m).symm
lemma nd (a b : aa.{u}) :
  ∃e:a.val.ToType×b.val.ToType≃(a*b).val.ToType,Monotone e:=by
 classical
 obtain⟨n,f,hf,ha,⟨ea⟩⟩:=mf a
 obtain⟨m,g,hg,hb,⟨eb⟩⟩:=mf b
 let G0:jO n m→aa.{u}ᵒᵈ×ₗ (Fin n×ₗ Fin m):=
  fun p↦GE (OrderDual.toDual (f p.fst+g p.DH),GE (wI n m p))
 have hk:Rp G0:=by
  intro p q Jr
  have hh:=Lt (fun x↦AC (AC x).2) Jr
  exact(wI n m).injective hh
 let:L1 (jO n m):=LinearOrder.lift' G0 hk
 have hc:Antitone (fun p:jO n m↦f p.fst+g p.DH):=by
  intro p q Jr
  change G0 p≤G0 q at Jr
  exact Prod.Lex.monotone_fst_ofLex Jr
 have Ky {p q:jO n m} (hp:p.fst≤q.fst) (hq:p.DH≤q.DH):p≤q:=by
  change G0 p≤G0 q
  exact Prod.Lex.toLex_le_toLex'.mpr ⟨L2 (hf hp) (hg hq),
   fun _↦Prod.Lex.toLex_le_toLex'.mpr ⟨hp,fun _↦hq⟩⟩
 choose E hE using fun(i:Fin n) (j:Fin m)↦
  og (f i) (g j)
 let em:((Σₗ i:Fin n,((RO (f i))).val.ToType)×
   (Σₗ j:Fin m,((RO (g j))).val.ToType))≃
   (Σₗ p:jO n m,((RO (f p.fst+g p.DH))).val.ToType):={
  toFun:=fun x↦GE ⟨⟨(AC x.1).1,(AC x.2).1⟩,
   E (AC x.1).1 (AC x.2).1 ((AC x.1).2,(AC x.2).2)⟩
  invFun:=fun z↦
   (GE ⟨(AC z).1.fst,((E (AC z).1.fst (AC z).1.DH).symm (AC z).2).1⟩,
    GE ⟨(AC z).1.DH,((E (AC z).1.fst (AC z).1.DH).symm (AC z).2).2⟩)
  left_inv:=by
   rintro⟨⟨i,x⟩,⟨j,y⟩⟩
   change((GE ⟨i,((E i j).symm (E i j (x,y))).1⟩,
          GE ⟨j,((E i j).symm (E i j (x,y))).2⟩):
          (Σₗ i:Fin n,((RO (f i))).val.ToType)×
          (Σₗ j:Fin m,((RO (g j))).val.ToType))=
    (GE ⟨i,x⟩,GE ⟨j,y⟩)
   rw[Equiv.symm_apply_apply]
  right_inv:=by
   rintro⟨⟨i,j⟩,z⟩
   change(GE ⟨(⟨i,j⟩:jO n m),E i j ((E i j).symm z)⟩:
          Σₗ p:jO n m,((RO (f p.fst+g p.DH))).val.ToType)=
    GE ⟨(⟨i,j⟩:jO n m),z⟩
   rw[Equiv.apply_symm_apply]
 }
 have OW:Monotone em:=by
  rintro⟨⟨i,x⟩,⟨j,y⟩⟩ ⟨⟨i',x'⟩,⟨j',y'⟩⟩ nf
  change Sigma.Lex ((· <·):jO n m→jO n m→Prop)
   (fun p (x y:((RO (f p.fst+g p.DH))).val.ToType)↦x≤y)
   ⟨⟨i,j⟩,E i j (x,y)⟩ ⟨⟨i',j'⟩,E i' j' (x',y')⟩
  change Sigma.Lex ((· <·):Fin n→Fin n→Prop)
    (fun i (x y:((RO (f i))).val.ToType)↦x≤y) ⟨i,x⟩ ⟨i',x'⟩∧
   Sigma.Lex ((· <·):Fin m→Fin m→Prop)
    (fun j (x y:((RO (g j))).val.ToType)↦x≤y) ⟨j,y⟩ ⟨j',y'⟩at nf
  rcases nf with⟨hx,hy⟩
  cases hx with
  | left _ _ hi=>
   have hj:j≤j':=by
    rcases Si.mp hy with hj | ⟨hj,_⟩
    ·exact hj.le
    ·exact hj.le
   apply Sg
   exact Qn (Ky hi.le hj) (fun hh↦hi.ne (Lt jO.fst hh))
  | right _ _ OX=>
   cases hy with
   | left _ _ hj=>
    apply Sg
    exact Qn (Ky AE hj.le) (fun hh↦hj.ne (Lt jO.DH hh))
   | right _ _ OY=>exact Sa _ _ (hE _ _ ⟨OX,OY⟩)
 have ht:of (typeLT (Σₗ p:jO n m,
   ((RO (f p.fst+g p.DH))).val.ToType))=a*b:=by
  rw[sy _ hc]
  calc
   (∑p:jO n m,(RO (f p.fst+g p.DH)))=
          ∑p:Fin n×Fin m,(RO (f p.1+g p.2)):=
     (wI n m).sum_comp (fun p↦(RO (f p.1+g p.2)))
   _=a*b:=by
    rw[ha,hb,Finset.sum_mul]
    simp only[Finset.mul_sum,←eS,Fintype.sum_prod_type]
 obtain⟨ez⟩:QB ((Σₗ p:jO n m,
   ((RO (f p.fst+g p.DH))).val.ToType)≃o (a*b).val.ToType):=by
  apply cZ
  exact(Lt val ht).trans (PJ _).symm
 let ei:=OrderIso.prodCongr ea eb
 exact⟨ei.toEquiv.trans (em.trans ez.toEquiv),
  ez.monotone.comp (OW.comp ei.monotone)⟩
end aa
namespace aa
open Ordinal
lemma nv{A B G:Type u}
  [L1 A][We A][L1 B][We B]
  [L1 G][We G](p:G→A)(q:G→B)
  (hm:∀x y,p x≤p y→q x≤q y→x≤y):
  of (typeLT G)≤of (typeLT A)*of (typeLT B):=by
 apply qQ (of (typeLT A)) (of (typeLT B))
  (fun x↦of (typein (α:=A) (· <·) (p x)))
  (fun x↦of (typein (α:=B) (· <·) (q x)))
 ·exact fun x↦of.strictMono (Rm _ _)
 ·exact fun x↦of.strictMono (Rm _ _)
 ·intro x y hp hq
  exact hm x y
   (PM ((typein_le_typein (α:=A) (· <·)).mp (of.le_iff_le.mp hp)))
   (PM ((typein_le_typein (α:=B) (· <·)).mp (of.le_iff_le.mp hq)))
lemma mN (a b c : aa.{u}) :
  of ((a*c).val+(b*c).val)≤of (a.val+b.val)*c:=by
 obtain⟨e,he⟩:=nd a c
 obtain⟨f,hf⟩:=nd b c
 let p:(a*c).val.ToType⊕ₗ (b*c).val.ToType→a.val.ToType⊕ₗ b.val.ToType:=
  fun z↦Sum.elim (fun x↦GE (Sum.inl (e.symm x).1))
   (fun x↦GE (Sum.inr (f.symm x).1)) (AC z)
 let q:(a*c).val.ToType⊕ₗ (b*c).val.ToType→c.val.ToType:=
  fun z↦Sum.elim (fun x↦(e.symm x).2) (fun x↦(f.symm x).2) (AC z)
 have h:of (typeLT ((a*c).val.ToType⊕ₗ (b*c).val.ToType))≤
   of (typeLT (a.val.ToType⊕ₗ b.val.ToType))*of (typeLT c.val.ToType):=by
  apply nv p q
  intro x y hp hq
  obtain x | x:=x
  ·obtain y | y:=y
   ·change(GE (Sum.inl (e.symm x).1):a.val.ToType⊕ₗ b.val.ToType)≤
          GE (Sum.inl (e.symm y).1)at hp
    have BT:=Sum.Lex.inl_le_inl_iff.mp hp
    change(e.symm x).2≤(e.symm y).2 at hq
    apply Sum.Lex.inl_le_inl_iff.mpr
    simpa only[Equiv.apply_symm_apply]using he ⟨BT,hq⟩
   ·exact Sum.Lex.inl_le_inr _ _
  ·obtain y | y:=y
   ·exact Qm (Sum.Lex.not_inr_le_inl hp)
   ·change(GE (Sum.inr (f.symm x).1):a.val.ToType⊕ₗ b.val.ToType)≤
          GE (Sum.inr (f.symm y).1)at hp
    have BT:=Sum.Lex.inr_le_inr_iff.mp hp
    change(f.symm x).2≤(f.symm y).2 at hq
    apply Sum.Lex.inr_le_inr_iff.mpr
    simpa only[Equiv.apply_symm_apply]using hf ⟨BT,hq⟩
 simpa only[Ordinal.qS,PJ,b1]using h
lemma w5(a b c d:aa.{u}):
  of ((a*d).val+(b*d).val+(c*d).val)≤of (a.val+b.val+c.val)*d:=by
 have h:=mN (of (a.val+b.val)) c d
 rw[b3]at h
 apply QI ?_ h
 exact of.monotone (L2 (val.monotone (mN a b d)) AE)
end aa
namespace aa
open Ordinal
lemma w6(A P C:aa.{u})(t:rq.{u}):
  of ((A*C).val+(P*C).val*t)≤of (A.val+P.val*t)*C:=by
 induction t using Ordinal.limitRecOn with
 | zero=>simp
 | add_one t ih=>
  have h:=mN (of (A.val+P.val*t)) P C
  rw[b3]at h
  rw[mul_add_one,mul_add_one,←PG,←PG]
  exact(of.monotone (L2 (val.monotone ih) AE)).trans h
 | limit t ht ih=>
  by_cases Bs:(P*C).val=0
  ·rw[Bs,zero_mul,PH,b1]
   exact Qa (of.monotone Qw) AE
  ·change(A*C).val+(P*C).val*t≤(of (A.val+P.val*t)*C).val
   apply(((QX (A*C).val).comp
    (Ordinal.isNormal_mul_right (QL.mpr Bs))).le_iff_forall_le ht).mpr
   intro s Ep
   apply(val.monotone (ih s Ep)).trans
   apply val.monotone
   apply Qa ?_ AE
   exact of.monotone (L2 AE (QP Ep.le P.val))
lemma gd{A P C G H:aa.{u}}
  (hG:G≤A*C)(hH:H≤P*C)(t:rq.{u}):
  of (G.val+H.val*t)≤of (A.val+P.val*t)*C:=by
 apply QI ?_ (w6 A P C t)
 exact of.monotone (L2 (val.monotone hG) (mul_le_mul_left (val.monotone hH) t))
lemma rC{A B P Q G H:aa.{u}}
  (hP:P≤A)(hQ:Q≤B)(hG:G≤A*B)(hH:H≤P*Q)
  (m n:ℕ):
  of (G.val+H.val*((m+n+m*n:ℕ):rq.{u}))≤
   of (A.val+P.val*(m:rq))*of (B.val+Q.val*(n:rq)):=by
 have OZ:H≤A*Q:=hH.trans (Qa hP AE)
 have O0:H≤P*B:=hH.trans (Qa AE hQ)
 have Mu:of (H.val*((n+1:ℕ):rq.{u}))≤
   P*of (B.val+Q.val*(n:rq)):=by
  have h:=gd (A:=B) (P:=Q) (C:=P)
   (by simpa only[H4]using O0) (by simpa only[H4]using hH)
   (n:rq.{u})
  have he:H.val+H.val*(n:rq.{u})=H.val*((n+1:ℕ):rq.{u}):=by
   rw[show n+1=1+n by omega,Qo,Qj,mul_add,mul_one]
  simpa only[he,H4 P]using h
 induction m with
 | zero=>
  have h:=gd (A:=B) (P:=Q) (C:=A)
   (by simpa only[H4]using hG) (by simpa only[H4]using OZ)
   (n:rq.{u})
  simpa only[PZ,zero_mul,PH,Nat.cast_zero,mul_zero,b1,H4 A]using h
 | succ m ih=>
  have he:m+1+n+(m+1)*n=(m+n+m*n)+(n+1):=by ring
  have h:=mN (of (A.val+P.val*(m:rq))) P
   (of (B.val+Q.val*(n:rq)))
  rw[b3]at h
  rw[he,Qo,mul_add,←PG]
  simpa only[b3,QU,mul_add_one,PG]using
   (of.monotone (L2 (val.monotone ih) (val.monotone Mu))).trans h
lemma sA{A B P Q G H:aa.{u}}
  (hP:P≤A)(hQ:Q≤B)(hG:G≤A*B)(hH:H≤P*Q)
  (t u:rq.{u})(FY:Co≤t∨Co≤u):
  of (G.val+H.val*Co)≤
   of (A.val+P.val*t)*of (B.val+Q.val*u):=by
 rcases FY with ht | hu
 ·have h:=gd hG
   (hH.trans (Qa AE hQ)) Co
  apply h.trans
  apply Qa
  ·exact of.monotone (L2 AE (QP ht P.val))
  ·exact of.monotone Qw
 ·have h:=gd (A:=B) (P:=Q) (C:=A)
   (by simpa only[H4]using hG)
   (by simpa only[H4]using hH.trans (Qa hP AE)) Co
  rw[H4]at h
  apply h.trans
  apply Qa
  ·exact of.monotone Qw
  ·exact of.monotone (L2 AE (QP hu Q.val))
end aa
namespace au
lemma sB(a b:au.{u}):
  (RO (aq (a+b)))≤(RO (aq a))*(RO (aq b)):=by
 rw[←aa.eS]
 exact aa.cr.mpr (dS a b)
lemma h8(a b A B:au.{u}):
  ag (a+b) (a+b)≤ag A a*ag B b:=by
 rw[kU]
 calc
  (RO (aq (a+b)))≤(RO (aq a+aq b)):=
    aa.cr.mpr (dS a b)
  _=(RO (aq a))*(RO (aq b)):=aa.eS _ _
  _≤_:=Qa (b5 A a)
   (b5 B b)
lemma bc (a b : au.{u}) :
  (∀d:au.{u},0<d→
    ag (a+b+d) (a+b)≤
     ag (a+d) a*ag (b+d) b)↔
  (∀A B:au.{u},a≤A→b≤B→
    ag (min (A+b) (a+B)) (a+b)≤
     ag A a*ag B b):=by
 constructor
 ·intro h A B ha hb
  rcases ha.lt_or_eq with ha | rfl
  ·rcases hb.lt_or_eq with hb | rfl
   ·let d:=min (A-a) (B-b)
    have hd:0<d:=lt_min (PC.mpr ha) (PC.mpr hb)
    have yZ:a+d≤A:=by
          simpa only[Fg]using
           (le_sub_iff_add_le.mp (min_le_left (A-a) (B-b)))
    have um:b+d≤B:=by
          simpa only[Fg]using
           (le_sub_iff_add_le.mp (Rf (A-a) (B-b)))
    have hC:min (A+b) (a+B)=a+b+d:=by
          dsimp only[d]
          rw[add_min]
          congr 1<;>abel
    rw[hC]
    exact(h d hd).trans (Qa (ja a yZ)
          (ja b um))
   ·rw[min_eq_right (L2 ha.le AE)]
    exact h8 a b A b
  ·rw[min_eq_left (L2 AE hb)]
   exact h8 a b a B
 ·intro h d hd
  have he:a+d+b=a+(b+d):=by abel
  simpa only[he,min_self,PG]using
   h (a+d) (b+d) (PU hd.le) (PU hd.le)
lemma cB{a b A B u v:au.{u}}
  (hu:u∈ai a)(hv:v∈ai (a+b))(BZ:u+b≤v)
  (h:ag (min (A+b) (u+B)) (u+b)≤
    ag A u*ag B b):
  ag (min (A+b) (a+B)) v≤
   ag A u*ag B b:=by
 have hp:ab (u+b) v.af=v:=by
  exact(bB
   (ar hv).le
   (L2 (al.mp hu).2.le AE)
   (BZ.trans_eq (al.mp hv).1.symm)).trans
     (al.mp hv).1
 have hb:v.af≤(u+b).af:=by
  simpa only[hp]using aE (u+b) v.af
 calc
  ag (min (A + b) (a + B)) v ≤
      ag (min (A+b) (a+B)) (u+b):=by
   simpa only[hp]using
      cQ (min (A+b) (a+B)) (u+b) hb
  _≤ag (min (A+b) (u+B)) (u+b):=
   ja (u+b)
    (min_le_min AE (L2 (al.mp hu).2.le AE))
  _≤_:=h
lemma j0{a b A B v:au.{u}}
  (ha:a≤A)(hb:b≤B)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀d:au.{u},0<d→ag (x+y+d) (x+y)≤
     ag (x+d) x*ag (y+d) y)
  (hv:v∈ai (a+b))(CS:v≤ min (A+b) (a+B)):
  ag (min (A+b) (a+B)) v≤
   ag A a*ag B b:=by
 rcases bT hv with⟨u,hu,BZ⟩ | ⟨u,hu,BZ⟩
 ·have G1:u≤A:=by
   have h:=BZ.trans (CS.trans (min_le_left _ _))
   simpa only[RF]using h
  have hi:=(bc u b).mp
   (ih u b (P9 (ar hu) AE))
   A B G1 hb
  exact(cB hu hv BZ hi).trans
   (Qa (bW hu G1).le AE)
 ·have IP:u≤B:=by
   have h:=BZ.trans (CS.trans (Rf _ _))
   simpa only[Q1]using h
  have hi:=(bc u a).mp
   (ih u a (by
     simpa only[Fg]using
      P9 (ar hu)
       (le_refl a.af))) B A IP ha
  have EE:v∈ai (b+a):=by simpa only[Fg]using hv
  have IQ:u+a≤v:=by simpa only[Fg]using BZ
  have h:=(cB hu EE IQ hi).trans
   (Qa (bW hu IP).le AE)
  simpa only[Fg,min_comm,H4]using h
end au
namespace aa
open Ordinal
lemma uc{S X Y α p q ρ h:aa.{u}}
  (hX:of (S.val+((RO (α+1))).val+if α<p then((RO p)).val else 0)≤X)
  (hY:(RO q)≤Y)(DF:α≤p)(Gu:ρ≤α+q)(hh:h≤p+q):
  of ((S*Y).val+((RO (ρ+1))).val+if ρ<h then((RO h)).val else 0)≤X*Y:=by
 have hm:(RO (α+q+1))≤(RO (α+1))*Y:=by
  have h:=Qa (le_refl ((RO (α+1)))) hY
  rwa[←eS,Ri α 1 q]at h
 by_cases Kz:α<p
 ·rw[if_pos Kz]at hX
  have hb:=(w5 S ((RO (α+1))) ((RO p)) Y).trans
   (Qa hX AE)
  apply QI ?_ hb
  apply of.monotone
  apply L2
  ·apply L2 AE
   exact val.monotone ((cr.mpr (L2 Gu AE)).trans hm)
  ·have hp:(RO h)≤(RO p)*Y:=by
    calc
     (RO h)≤(RO (p+q)):=cr.mpr hh
     _=(RO p)*(RO q):=eS _ _
     _≤_:=Qa AE hY
   split_ifs
   ·exact val.monotone hp
   ·exact bot_le
 ·have EK:α=p:=PF DF (PM Kz)
  subst p
  rw[if_neg (Ql α),PH]at hX
  have hb:=(mN S ((RO (α+1))) Y).trans (Qa hX AE)
  apply QI ?_ hb
  apply of.monotone
  rw[PG]
  apply PV
  apply QI ?_ (val.monotone hm)
  split_ifs with Mv
  ·exact(Ordinal.isPrincipal_add_omega0_opow _
    (val.strictMono (c9.mpr
      (P9 (Mv.trans_le hh) AE)))
    (val.strictMono (c9.mpr (hh.trans_lt (Qb _))))).le
  ·rw[PH]
   exact val.monotone (cr.mpr (L2 Gu AE))
end aa
namespace au
lemma gx{a b A B u v:au.{u}}
  (hu:u∈ai a)(G1:u≤A)
  (hv:v∈ai (a+b))(BZ:u+b≤v)
  (h:ag (min (A+b) (u+B)) (u+b)≤
    ag A u*ag B b):
  RQ ((ag (min (A+b) (a+B)) v).val+
   ((RO (aq v+1))).val+
   if aq v<aq (a+b)then((RO (aq (a+b)))).val else 0)≤
    ag A a*ag B b:=by
 have hp:ab (u+b) v.af=v:=by
  exact(bB
   (ar hv).le
   (L2 (al.mp hu).2.le AE)
   (BZ.trans_eq (al.mp hv).1.symm)).trans
     (al.mp hv).1
 have DF:aq u≤aq a:=by
  simpa only[(al.mp hu).1]using
   a6 a (ar hu).le
 have Gu:aq v≤aq u+aq b:=by
  have hb:v.af≤(u+b).af:=by
   simpa only[hp]using aE (u+b) v.af
  have BT:=a6 (u+b) hb
  rw[hp]at BT
  exact BT.trans (dS u b)
 have hb:=aa.uc
  (nO hu G1)
  (b5 B b) DF Gu (dS a b)
 apply QI ?_ hb
 exact RQ.monotone (L2
  (L2 (RV.monotone (cB hu hv BZ h))
    AE) AE)
lemma i4{a b A B v:au.{u}}
  (ha:a≤A)(hb:b≤B)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀d:au.{u},0<d→ag (x+y+d) (x+y)≤
     ag (x+d) x*ag (y+d) y)
  (hv:v∈ai (a+b))(CS:v≤ min (A+b) (a+B)):
  RQ ((ag (min (A+b) (a+B)) v).val+
   ((RO (aq v+1))).val+
   if aq v<aq (a+b)then((RO (aq (a+b)))).val else 0)≤
    ag A a*ag B b:=by
 rcases bT hv with⟨u,hu,BZ⟩ | ⟨u,hu,BZ⟩
 ·have G1:u≤A:=by
   have h:=BZ.trans (CS.trans (min_le_left _ _))
   simpa only[RF]using h
  have hi:=(bc u b).mp
   (ih u b (P9 (ar hu) AE))
   A B G1 hb
  exact gx hu G1 hv BZ hi
 ·have IP:u≤B:=by
   have h:=BZ.trans (CS.trans (Rf _ _))
   simpa only[Q1]using h
  have hi:=(bc u a).mp
   (ih u a (by
     simpa only[Fg]using
      P9 (ar hu)
       (le_refl a.af))) B A IP ha
  have EE:v∈ai (b+a):=by simpa only[Fg]using hv
  have IQ:u+a≤v:=by simpa only[Fg]using BZ
  simpa only[Fg,min_comm,H4]using
   gx hu IP EE IQ hi
open Ordinal
lemma lk (C x : au.{u}) (M : aa.{u})
  (na:(RO (aq x))≤M)
  (AO:∀p∈aa.a2 M,aq x≤p)
  (El:∀y∈ai x,y≤C→
    RQ ((ag C y).val+((RO (aq y+1))).val+
     if aq y<aq x then((RO (aq x))).val else 0)≤M)
  (pa:M<ag C x):
  ∃a:aa.{u},a<x.af∧QN a.val∧
   (∀y∈ai x,y.af<a)∧
   (∀b<a,∃y∈ai (ab x a),b<y.af∧y≤C)∧
   ag C (ab x a)=M∧
   aq (ab x a)<aq x∧
   ag C x=RQ (M.val+((RO (aq x))).val):=by
 have oI:∃y∈ai x,y≤C:=by
  by_contra hn
  have he:=c6 C x
   (fun y hy lK↦hn ⟨y,hy,lK⟩)
  rw[he]at pa
  exact pa.not_ge na
 have KA:∀y∈ai x,y≤C→
   ∃z∈ai x,z≤C∧y.af<z.af:=by
  intro y hy lK
  by_contra hn
  have yT:∀z∈ai x,z≤C→z.af≤y.af:=by
   intro z hz FV
   exact PM (fun sO↦hn ⟨z,hz,FV,sO⟩)
  have he:=jt hy lK yT
  have hb:=El y hy lK
  rw[←he]at hb
  exact pa.not_ge hb
 let R:={i:x.af.val.ToType |
  x<ab x (RQ i.toOrd.1)∧
   ab x (RQ i.toOrd.1)≤C}
 let a:aa.{u}:=RQ (⨆i:R,i.1.toOrd.1+1)
 have ha:a≤x.af:=by
  apply RQ.monotone
  exact Ordinal.iSup_le (fun i↦Qg.mpr (CO.1 i.1.toOrd.2))
 let pos (y : au.{u}) (hy : y ∈ ai x) (lK : y ≤ C) : R :=
  ⟨AP ⟨y.af.val,
    RV.strictMono (ar hy)⟩,by
     change _∧_
     simpa only[PO,PI,RZ,
          (al.mp hy).1]using⟨(al.mp hy).2,lK⟩⟩
 have Li (i:R):RQ i.1.toOrd.1<a:=by
  apply RQ.strictMono
  exact(Qb i.1.toOrd.1).trans_le (Ordinal.le_iSup _ i)
 have B0:∀y∈ai x,y≤C→y.af<a:=by
  intro y hy lK
  simpa only[pos,PO,PI,RZ]using
   Li (pos y hy lK)
 have hR:∀y∈ai x,y.af<a:=
  fm oI B0
 have dA:∀b<a,∃y∈ai x,b<y.af∧y≤C:=by
  intro b hb
  have um:b.val<⨆i:R,i.1.toOrd.1+1:=by
   simpa only[a,R0]using RV.strictMono hb
  obtain⟨i,Mw⟩:=Ordinal.lt_iSup_iff.mp um
  have hi:RQ i.1.toOrd.1<x.af:=RQ.strictMono (CO.1 i.1.toOrd.2)
  have O1:ab x (RQ i.1.toOrd.1)∈ai x:=
   aY.mpr ⟨_,hi,rfl,i.2.1⟩
  obtain⟨y,hy,lK,Lj⟩:=KA _ O1 i.2.2
  refine⟨y,hy, ?_,lK⟩
  have KB:b≤RQ i.1.toOrd.1:=by
   simpa only[RZ]using RQ.monotone
    (Qi.mp Mw)
  rw[aA x hi.le]at Lj
  exact KB.trans_lt Lj
 have sw:0<a:=by
  obtain⟨y,hy,lK⟩:=oI
  exact(bot_le:(0:aa.{u})≤y.af).trans_lt (B0 y hy lK)
 have zn:QN a.val:=by
  rw[RA,Order.isSuccPrelimit_iff_succ_lt]
  constructor
  ·simpa only[aa.ia]using ne_of_gt (RV.strictMono sw)
  ·intro b hb
   have um:RQ b<a:=by
    simpa only[RZ]using RQ.strictMono hb
   obtain⟨y,hy,FZ,lK⟩:=dA _ um
   have Mx:b<y.af.val:=by
    simpa only[R0]using RV.strictMono FZ
   exact(Order.succ_le_of_lt Mx).trans_lt (RV.strictMono (B0 y hy lK))
 have zC:∀b<a,∃y∈ai (ab x a),
   b<y.af∧y≤C:=by
  intro b hb
  obtain⟨y,hy,FZ,lK⟩:=dA b hb
  refine⟨y, ?_,FZ,lK⟩
  apply al.mpr
  constructor
  ·rw[aH x (hR y hy).le ha,
    (al.mp hy).1]
  ·exact(cE ha (hR y hy)).mpr (al.mp hy).2
 have BY:∀y∈ai x,y≤C→ag C y≤M:=by
  intro y hy lK
  apply QI ?_ (El y hy lK)
  apply RV.le_iff_le.mp
  rw[R0]
  exact(Qw:(ag C y).val≤
   (ag C y).val+((RO (aq y+1))).val).trans Qw
 have hM:1≤M:=by
  apply QI ?_ na
  calc
   (1:aa.{u})=(RO (0:aa.{u})):=aa.g3.symm
   _≤(RO (aq x)):=aa.cr.mpr bot_le
 have My:ag C (ab x a)≤M:=by
  apply cf C (ab x a) M hM
  ·simpa only[aA x ha]using zC
  ·intro y hy lK
   apply BY y ?_ lK
   apply ay ?_ hy
   rw[aA x ha]
 have yZ:a<x.af:=by
  apply ha.lt_of_ne
  intro he
  rw[he,a1]at My
  exact pa.not_ge My
 obtain⟨hp,he⟩:=bP C x yZ hR
 have Nr:ag C (ab x a)=M:=by
  apply My.antisymm
  apply PM
  intro sO
  have h:=aa.gQ sO AO
  rw[←he]at h
  exact pa.not_ge h
 refine⟨a,yZ,zn,hR,zC,Nr,hp, ?_⟩
 rwa[Nr]at he
lemma dT (a b d:au.{u})(hd:0<d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  (pa:ag (a+d) a*ag (b+d) b<
    ag (a+b+d) (a+b)):
  ∃c:aa.{u},c<(a+b).af∧QN c.val∧
   (∀y∈ai (a+b),y.af<c)∧
   (∀e<c,∃y∈ai (ab (a+b) c),
     e<y.af∧y≤a+b+d)∧
   ag (a+b+d) (ab (a+b) c)=
    ag (a+d) a*ag (b+d) b∧
   aq (ab (a+b) c)<aq (a+b)∧
   ag (a+b+d) (a+b)=RQ
    ((ag (a + d) a * ag (b + d) b).val +
      ((RO (aq (a+b)))).val):=by
 apply lk (a+b+d) (a+b) _ ?_ ?_ ?_ pa
 ·simpa only[kU]using
   h8 a b (a+d) (b+d)
 ·intro p hp
  exact(dS a b).trans (aa.qJ
   (bA (a+d) a)
   (bA (b+d) b) p hp)
 ·intro y hy lK
  have z2:min (a+d+b) (a+(b+d))=a+b+d:=by
   rw[Ri a d b,←PG,min_self]
  have h:=i4
   (PU hd.le) (PU hd.le) ih hy
   (by rwa[z2])
  simpa only[z2]using h
end au
namespace au
lemma f6{C x v:au.{u}}
  (dA:∀a<x.af,∃y∈ai x,a<y.af∧y≤C)
  (hv:v∈ai x){a:aa.{u}}(ha:a<x.af):
  ∃y∈ai x,a<y.af∧y≤C∧y<v:=by
 obtain⟨y,hy,FZ,lK⟩:=dA (max a v.af)
  (max_lt ha (ar hv))
 have O2:v.af<y.af:=(Rd a v.af).trans_lt FZ
 have Jy:=ck O2 (al.mp hv).2
 rw[(al.mp hy).1]at Jy
 exact⟨y,hy,(le_max_left a v.af).trans_lt FZ,lK,Jy⟩
lemma ju{a b A B v:au.{u}}
  (ha:a≤A)(hb:b≤B)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀d:au.{u},0<d→ag (x+y+d) (x+y)≤
     ag (x+d) x*ag (y+d) y)
  (hv:v∈ai (a+b))(CS:v≤ min (A+b) (a+B)):
  (∃w∈ai a,w≤A∧
    ag (min (A+b) (a+B)) v≤
     ag A w*ag B b)∨
  (∃w∈ai b,w≤B∧
    ag (min (A+b) (a+B)) v≤
     ag A a*ag B w):=by
 rcases bT hv with⟨w,hw,E3⟩ | ⟨w,hw,E3⟩
 ·have G3:w≤A:=by
   have h:=E3.trans (CS.trans (min_le_left _ _))
   simpa only[RF]using h
  have hi:=(bc w b).mp
   (ih w b (P9 (ar hw) AE))
   A B G3 hb
  exact PP ⟨w,hw,G3,cB hw hv E3 hi⟩
 ·have Lm:w≤B:=by
   have h:=E3.trans (CS.trans (Rf _ _))
   simpa only[Q1]using h
  have hi:=(bc w a).mp
   (ih w a (by
     simpa only[Fg]using
      P9 (ar hw)
       (le_refl a.af))) B A Lm ha
  have EE:v∈ai (b+a):=by simpa only[Fg]using hv
  have Mz:w+a≤v:=by simpa only[Fg]using E3
  refine PX ⟨w,hw,Lm, ?_⟩
  simpa only[Fg,min_comm,H4]using
   cB hw EE Mz hi
lemma dB(C x:au.{u})
  (nP:∀S<ag C x,∃y∈ai x,
    y≤C∧S<ag C y):
  ∀a<x.af,∃y∈ai x,a<y.af∧y≤C:=by
 obtain⟨y,hy,lK,_⟩:=nP 0
  (Qy.trans_le (br C x))
 intro a ha
 by_contra hn
 have lh:∀z∈ai x,z≤C→z.af≤a:=by
  intro z hz FV
  exact PM (fun h↦hn ⟨z,hz,h,FV⟩)
 have hr:ab x a<x∨ab x a≤C:=by
  by_cases hl:ab x a<x
  ·exact PP hl
  have oI:ab x a≠x:=by
   intro he
   have Gm:=aA x ha.le
   rw[he]at Gm
   exact ha.ne Gm.symm
  have hz:ab x a∈ai x:=
   aY.mpr ⟨a,ha,rfl,Qn (PM hl) oI.symm⟩
  apply PX
  apply eW hy lK hz
  rw[aA x ha.le]
  exact lh y hy lK
 obtain⟨z,hz,FV,IS⟩:=nP _ (dy C x ha hr)
 have Gq:z.af≤a:=lh z hz FV
 have ht:ab (ab x a) z.af=z:=by
  rw[aH x Gq ha.le,(al.mp hz).1]
 have z6:z.af≤(ab x a).af:=by
  rw[aA x ha.le]
  exact Gq
 have hb:=cQ C (ab x a) z6
 rw[ht]at hb
 exact IS.not_ge hb
lemma jP{C x:au.{u}}
  (hx:0<x.af)
  (dA:∀a<x.af,∃y∈ai x,a<y.af∧y≤C):
  ∀S<ag C x,∃y∈ai x,
   y≤C∧S<ag C y:=by
 intro S hS
 by_contra hn
 have lh:∀y∈ai x,y≤C→ag C y≤S:=by
  intro y hy lK
  exact PM (fun h↦hn ⟨y,hy,lK,h⟩)
 have F0:1≤S:=by
  obtain⟨y,hy,_,lK⟩:=dA 0 hx
  exact(br C y).trans (lh y hy lK)
 exact hS.not_ge (cf C x S F0 dA lh)
lemma dJ(C x:au.{u})
  (nP:∀S<ag C x,∃y∈ai x,
    y≤C∧S<ag C y):
  QN (ag C x).val:=by
 rcases mM C x with he | hl
 ·obtain⟨y,hy,lK,_⟩:=nP 0
   (Qy.trans_le (br C x))
  have h:=(br C y).trans_lt
   (bW hy lK)
  rw[he]at h
  exact Qm (Ql _ h)
 ·exact hl
lemma ff(C x:au.{u})
  {Y:aa.{u}}(hY:0<Y)
  (t6:∀S<ag C x*Y,∃y∈ai x,
    y≤C∧S<ag C y*Y):
  ∀S<ag C x,∃y∈ai x,
   y≤C∧S<ag C y:=by
 intro S hS
 obtain⟨y,hy,lK,hp⟩:=t6 (S*Y) (Qx hS hY)
 refine⟨y,hy,lK,PQ ?_⟩
 intro O3
 exact hp.not_ge (Qa O3 AE)
lemma j1{a b A B z:au.{u}}
  (ha:a≤A)(hb:b≤B)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀d:au.{u},0<d→ag (x+y+d) (x+y)≤
     ag (x+d) x*ag (y+d) y)
  (hz:ab (a+b) z.af=z)(vn:0<z.af)
  (dA:∀c<z.af,∃v∈ai z,
    c<v.af∧v≤ min (A+b) (a+B))
  (hH:ag A a*ag B b≤
    ag (min (A+b) (a+B)) z):
  (∀S<ag A a*ag B b,
    ∃w∈ai a,w≤A∧S<ag A w*ag B b)∨
  (∀S<ag A a*ag B b,
    ∃w∈ai b,w≤B∧S<ag A a*ag B w):=by
 classical
 by_contra hn
 rcases not_or.mp hn with⟨Ns,Nt⟩
 push Not at Ns Nt
 obtain⟨S,hS,O4⟩:=Ns
 obtain⟨T,hT,O5⟩:=Nt
 have lh:∀v∈ai z,v≤ min (A+b) (a+B)→
   ag (min (A+b) (a+B)) v≤ max S T:=by
  intro v hv CS
  have EE:=ay hz hv
  rcases ju ha hb ih EE CS with
   ⟨w,hw,G3,nP⟩ | ⟨w,hw,Lm,nP⟩
  ·exact nP.trans ((O4 w hw G3).trans (le_max_left S T))
  ·exact nP.trans ((O5 w hw Lm).trans (Rd S T))
 have F0:1≤ max S T:=by
  obtain⟨v,hv,_,CS⟩:=dA 0 vn
  exact(br _ v).trans (lh v hv CS)
 have nP:=cf
  (min (A+b) (a+B)) z (max S T) F0 dA lh
 exact(max_lt hS hT).not_ge (hH.trans nP)
lemma lT{a b A B z w:au.{u}}
  (hb:b≤B)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀d:au.{u},0<d→ag (x+y+d) (x+y)≤
     ag (x+d) x*ag (y+d) y)
  (hz:ab (a+b) z.af=z)
  (dA:∀c<z.af,∃v∈ai z,
    c<v.af∧v≤ min (A+b) (a+B))
  (hH:ag A a*ag B b≤
    ag (min (A+b) (a+B)) z)
  (hw:w∈ai a)(G3:w≤A):
  ∃v∈ai z,v≤ min (A+b) (a+B)∧v<w+b:=by
 by_contra hn
 have hi:=(bc w b).mp
  (ih w b (P9 (ar hw) AE))
  A B G3 hb
 have F0:1≤ag A w*ag B b:=by
  simpa only[PR]using Qa (br A w)
   (br B b)
 have nP:ag (min (A+b) (a+B)) z≤
   ag A w*ag B b:=by
  apply cf _ z _ F0 dA
  intro v hv CS
  have E3:w+b≤v:=PM (fun h↦hn ⟨v,hv,CS,h⟩)
  exact cB hw
   (ay hz hv) E3 hi
 have wH:=Qx (bW hw G3)
  (Qy.trans_le (br B b))
 exact wH.not_ge (hH.trans nP)
lemma j2{a b A B z w:au.{u}}
  (hb:b≤B)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀d:au.{u},0<d→ag (x+y+d) (x+y)≤
     ag (x+d) x*ag (y+d) y)
  (hz:ab (a+b) z.af=z)
  (dA:∀c<z.af,∃v∈ai z,
    c<v.af∧v≤ min (A+b) (a+B))
  (hH:ag A a*ag B b≤
    ag (min (A+b) (a+B)) z)
  (hw:w∈ai a)(G3:w≤A)
  {c:aa.{u}}(hc:c<z.af):
  ∃v∈ai z,c<v.af∧
   v< min (A+b) (a+B)∧v<w+b:=by
 obtain⟨v,hv,CS,Jx⟩:=
  lT hb ih hz dA hH hw G3
 obtain⟨v',EE,MA,_,KC⟩:=f6 dA hv hc
 exact⟨v',EE,MA,KC.trans_le CS,KC.trans Jx⟩
end au
namespace aa
lemma sR{x:aa.{u}}(hx:x≠0):
  ∃gE p:aa.{u},x=of (gE.val+((RO p)).val)∧
   of (gE.val+((RO p)).val)=gE+(RO p)∧
   IsLeast (a2 x:Se aa.{u}) p:=by
 classical
 obtain⟨n,f,hf,hs⟩:=fb x
 cases n with
 | zero=>exact Qm (hx (by simpa only[Fin.sum_univ_zero]using hs))
 | succ n=>
  let gE:aa.{u}:=∑i:Fin n,(RO (f i.castSucc))
  let p:=f (Fin.last n)
  have hp:∀e∈a2 gE,p≤e:=by
   intro e he
   simp only[gE,mc,d1,Finset.mem_biUnion,
    Finset.mem_univ,Q3,true_and]at he
   obtain⟨i,rfl⟩:=he
   exact hf (Fin.le_last _)
  have AM:of (gE.val+((RO p)).val)=gE+(RO p):=
   jI hp
  refine⟨gE,p, ?_,AM, ?_, ?_⟩
  ·rw[AM,hs,Fin.sum_univ_castSucc]
  ·rw[hs]
   exact i1 f (Fin.last n)
  ·intro e he
   change e∈a2 x at he
   rw[hs]at he
   simp only[mc,d1,Finset.mem_biUnion,
    Finset.mem_univ,Q3,true_and]at he
   obtain⟨i,rfl⟩:=he
   exact hf (Fin.le_last _)
lemma pb{x:aa.{u}}
  (hx:QN x.val):
  ∃gE p:aa.{u},0<p∧x=of (gE.val+((RO p)).val)∧
   of (gE.val+((RO p)).val)=gE+(RO p)∧
   IsLeast (a2 x:Se aa.{u}) p:=by
 have Iz:x≠0:=by
  intro he
  exact(RA.mp hx).1 (by rw[he,ia])
 obtain⟨gE,p,he,AM,hp⟩:=sR Iz
 refine⟨gE,p, ?_,he,AM,hp⟩
 by_contra hn
 have E9:p=0:=PF (PM hn) bot_le
 rw[E9,g3,ya]at he
 have hv:x.val=gE.val+1:=Lt val he
 exact hx.succ_ne gE.val (by simpa only[QQ]using hv.symm)
lemma oh{x y:aa.{u}}(hx:x≠0)(hy:y≠0)
  (dA:∀S<x*y,∃z<x,S≤z*y):∃p,y=(RO p):=by
 obtain⟨gE,p,KD,AM,_⟩:=sR hx
 have he:x=gE+(RO p):=KD.trans AM
 apply qO gE AM hy
 simpa only[←he]using dA
lemma z3{gE z p:aa.{u}}(EJ:gE≤z)
  (E5:z<of (gE.val+((RO p)).val)):
  of ((gE.val+((RO p)).val)-z.val)=(RO p):=by
 have ht:z.val-gE.val<((RO p)).val:=
  (Ordinal.sub_lt_of_le (val.monotone EJ)).mpr (val.strictMono E5)
 have hs:gE.val+(z.val-gE.val)=z.val:=
  QO (val.monotone EJ)
 calc
  of ((gE.val + ((RO p)).val) - z.val) =
      of (((RO p)).val-(z.val-gE.val)):=by
   conv_lhs=>rw[←hs,Ordinal.add_sub_add_cancel]
  _=(RO p):=vq (of.strictMono ht)
end aa
namespace au
lemma d5{C x:au.{u}}
  {Y:aa.{u}}(hY:Y≠0)
  (t6:∀S<ag C x*Y,∃y∈ai x,
    y≤C∧S<ag C y*Y):∃p,Y=(RO p):=by
 have hx:ag C x≠0:=
  ne_of_gt (Qy.trans_le (br C x))
 apply aa.oh hx hY
 intro S hS
 obtain⟨y,hy,lK,O6⟩:=t6 S hS
 exact⟨ag C y,bW hy lK,O6.le⟩
lemma gy (a b d : au.{u}) (hd : 0 < d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  (pa:ag (a+d) a*ag (b+d) b<
    ag (a+b+d) (a+b)):
  (∃p,ag (b+d) b=(RO p)∧
    QN (ag (a+d) a).val∧
    ∀S<ag (a+d) a,∃w∈ai a,
     w≤a+d∧S<ag (a+d) w)∨
  (∃p,ag (a+d) a=(RO p)∧
    QN (ag (b+d) b).val∧
    ∀S<ag (b+d) b,∃w∈ai b,
     w≤b+d∧S<ag (b+d) w):=by
 obtain⟨c,hc,zn,_,dA,nP,_⟩:=
  dT a b d hd ih pa
 let z:=ab (a+b) c
 have qR:z.af=c:=aA (a+b) hc.le
 have hz:ab (a+b) z.af=z:=by rw[qR]
 have vn:0<z.af:=by
  rw[qR]
  exact RV.lt_iff_lt.mp (by
   simpa only[aa.ia]using
    (QL.mpr (RA.mp zn).1))
 have z2:min (a+d+b) (a+(b+d))=a+b+d:=by
  rw[Ri a d b,←PG,min_self]
 have J4:∀e<z.af,∃v∈ai z,
   e<v.af∧v≤ min (a+d+b) (a+(b+d)):=by
  simpa only[z2,qR]using dA
 have hH:ag (a+d) a*ag (b+d) b≤
   ag (min (a+d+b) (a+(b+d))) z:=by
  rw[z2]
  exact nP.ge
 have hX:0<ag (a+d) a:=
  Qy.trans_le (br _ _)
 have hY:0<ag (b+d) b:=
  Qy.trans_le (br _ _)
 rcases j1
  (PU hd.le) (PU hd.le)
  ih hz vn J4 hH with hA | hB
 ·obtain⟨p,hp⟩:=d5 hY.ne' hA
  have HO:=ff (a+d) a hY hA
  exact PP ⟨p,hp,dJ _ _ HO,HO⟩
 ·have Nu:∀S<ag (b+d) b*ag (a+d) a,
    ∃w∈ai b,w≤b+d∧
          S<ag (b+d) w*ag (a+d) a:=by
   simpa only[H4]using hB
  obtain⟨p,hp⟩:=d5 hX.ne' Nu
  have HP:=ff (b+d) b hX Nu
  exact PX ⟨p,hp,dJ _ _ HP,HP⟩
open Ordinal
lemma pq{x y z:au.{u}}
  (hy:y∈ai x)(hz:z∈ai x)(x3:z<y):
  y.af<z.af:=by
 apply PQ
 intro h
 exact x3.not_ge (eW hz AE hy h)
lemma gz(D:au.{u}){x y z:au.{u}}
  (hy:y∈ai x)(hz:z∈ai x)(x3:z<y):
  ag D y≤ag D z:=by
 have FZ:=pq hy hz x3
 have ht:ab z y.af=y:=by
  rw[←(al.mp hz).1,
   aH x FZ.le (ar hz).le,
   (al.mp hy).1]
 simpa only[ht]using cQ D z FZ.le
lemma ll{C D x y:au.{u}}
  (dA:∀a<x.af,∃z∈ai x,a<z.af∧z≤D)
  (hy:y∈ai x)(lK:y≤C):
  ∀a<x.af,∃z∈ai x,a<z.af∧z≤C:=by
 intro a ha
 obtain⟨z,hz,JY,_,x3⟩:=f6 dA hy ha
 exact⟨z,hz,JY,x3.le.trans lK⟩
lemma ef{C x:au.{u}}
  (dA:∀a<x.af,∃y∈ai x,a<y.af∧y≤C)
  {a p:aa.{u}}(ha:a<x.af)
  (hp:p∈aa.a2 (ag C x)):
  aq (ab x a)<p:=by
 obtain⟨y,hy,J0,lK⟩:=dA a ha
 let j:aR C x:=
  ⟨AP ⟨y.af.val,
    RV.strictMono (ar hy)⟩,by
    apply bm.mpr
    right
    simpa only[PO,PI,RZ,
     (al.mp hy).1]using lK⟩
 let q (i:aR C x):=
  aq (ab x (RQ i.1.toOrd.1))+1
 have lh:aq (ab x a)+1≤p:=by
  rw[gR,bL]at hp
  apply aa.ej q j
   (aq (ab x a)+1) 1 ?_ p hp
  intro i L7
  have O7:y.af≤RQ i.1.toOrd.1:=by
   have hi:=RQ.monotone (AP.symm.monotone L7)
   simpa only[j,PO,PI,RZ]using hi
  have KE:=J0.le.trans O7
  have Nv:RQ i.1.toOrd.1≤x.af:=
   (RQ.strictMono (CO.1 i.1.toOrd.2)).le
  have yZ:a≤(ab x (RQ i.1.toOrd.1)).af:=by
   rw[aA x Nv]
   exact KE
  have BX:=a6
   (ab x (RQ i.1.toOrd.1)) yZ
  rw[aH x KE Nv]at BX
  exact L2 BX AE
 exact(Qb _).trans_le lh
lemma mo{C D x y:au.{u}}
  (FL:C≤D)(hy:y∈ai x)(lK:y≤C):
  ag C x=RQ ((ag C y).val+
   ((ag D x).val-(ag D y).val)):=by
 let r:x.af.val.ToType:=AP
  ⟨y.af.val,RV.strictMono (ar hy)⟩
 have hr:RQ r.toOrd.1=y.af:=by
  simp only[r,PO,PI,RZ]
 have O8:r∈aR C x:=by
  apply bm.mpr
  rw[hr,(al.mp hy).1]
  exact PX lK
 have O9:r∈aR D x:=by
  apply bm.mpr
  rw[hr,(al.mp hy).1]
  exact PX (lK.trans FL)
 let jC:aR C x:=⟨r,O8⟩
 let jD:aR D x:=⟨r,O9⟩
 let f:H3 jC→H3 jD:=fun i↦
  ⟨⟨i.1.1, by
    apply bm.mpr
    exact(bm.mp i.1.2).imp_right (fun h↦h.trans FL)⟩,i.2⟩
 have hf:St f:=fun _ _ h↦h
 have FM:Function.Surjective f:=by
  intro i
  have ID:y.af≤RQ i.1.1.toOrd.1:=by
   have h:=RQ.monotone (AP.symm.monotone i.2)
   simpa only[jD,r,PO,PI,
    RZ]using h
  have Pa:i.1.1∈aR C x:=by
   apply bm.mpr
   right
   apply fc (C:=C) ID
    (RQ.strictMono (CO.1 i.1.1.toOrd.2)).le
   ·rw[(al.mp hy).1]
    exact(al.mp hy).2
   ·rwa[(al.mp hy).1]
  exact⟨⟨⟨i.1.1,Pa⟩,i.2⟩,rfl⟩
 let e:H3 jC≃o H3 jD:=
  OrderIso.ofSurjective (Rg f hf) FM
 let W (i:H3 jC):=
  ((RO (aq (ab x (RQ i.1.1.toOrd.1))+1))).val.ToType
 let V (i:H3 jD):=
  ((RO (aq (ab x (RQ i.1.1.toOrd.1))+1))).val.ToType
 have he:typeLT (Σₗ i,W i)=typeLT (Σₗ i,V i):=by
  apply Ordinal.kC W V e
  intro i
  rfl
 have hC:=cA C x jC
 have hD:=cA D x jD
 change ag C x=RQ
  ((ag C (ab x (RQ r.toOrd.1))).val +
    typeLT (Σₗ i,W i))at hC
 change ag D x=RQ
  ((ag D (ab x (RQ r.toOrd.1))).val +
    typeLT (Σₗ i,V i))at hD
 rw[hr,(al.mp hy).1,he]at hC
 rw[hr,(al.mp hy).1]at hD
 rw[hD,R0,Ordinal.add_sub_cancel]
 exact hC
lemma oH{C x:au.{u}}
  (oI:∃y∈ai x,y≤C):
  ∃y∈ai x,y≤C∧
   ∀z∈ai x,z≤C→y.af≤z.af:=by
 let S:Se aa.{u}:={a | ∃y∈ai x,y≤C∧y.af=a}
 have hS:S.Nonempty:=by
  obtain⟨y,hy,lK⟩:=oI
  exact⟨y.af,y,hy,lK,rfl⟩
 obtain⟨a,ha,w3⟩:=aa.lt_wf.has_min S hS
 obtain⟨y,hy,lK,JZ⟩:=ha
 refine⟨y,hy,lK, ?_⟩
 intro z hz FV
 rw[JZ]
 exact PM (w3 z.af ⟨z,hz,FV,rfl⟩)
lemma ek{C D x:au.{u}}
  {X₀ p:aa.{u}}(FL:C≤D)
  (B1:ag D x=RQ (X₀.val+((RO p)).val))
  (t8:∀y∈ai x,y≤C→X₀≤ag D y)
  (F1:∀y∈ai x,y≤C→aq y<p)
  (oI:∃y∈ai x,y≤C):ag C x=(RO p):=by
 obtain⟨y,hy,lK,IT⟩:=oH oI
 have na:ag C y=(RO (aq y)):=by
  apply c6
  intro z hz FV
  have uE:=ay (al.mp hy).1 hz
  exact(ar hz).not_ge (IT z uE FV)
 have sO:ag D y<RQ (X₀.val+((RO p)).val):=by
  rw[←B1]
  exact bW hy (lK.trans FL)
 have Bw:=aa.z3 (t8 y hy lK) sO
 have he:=mo FL hy lK
 rw[na,B1,R0]at he
 have ht:(X₀.val+((RO p)).val)-(ag D y).val=((RO p)).val:=
  Lt RV Bw
 rw[ht,aa.c3,aa.c3]at he
 have hV:((RO (aq y))).val<Co^p.val:=by
  simpa only[aa.c3]using
   RV.strictMono (aa.c9.mpr (F1 y hy lK))
 rw[aa.c3]at hV
 rw[Ordinal.add_omega0_opow hV,aa.rW,RZ]at he
 exact he
lemma lU{C D x:au.{u}}
  {X₀ p:aa.{u}}(FL:C≤D)
  (B1:ag D x=RQ (X₀.val+((RO p)).val))
  (t8:∀y∈ai x,y≤C→X₀≤ag D y)
  (F1:∀y∈ai x,y≤C→aq y<p)
  (na:aq x≤p):ag C x≤(RO p):=by
 by_cases oI:∃y∈ai x,y≤C
 ·exact(ek FL B1 t8 F1 oI).le
 ·rw[c6 C x
   (fun y hy lK↦oI ⟨y,hy,lK⟩)]
  exact aa.cr.mpr na
end au
namespace au
lemma eg
  (a b d:au.{u})(hd:0<d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  {c β:aa.{u}}(hc:c<(a+b).af)(zn:QN c.val)
  (hR:∀y∈ai (a+b),y.af<c)
  (dA:∀e<c,∃v∈ai (ab (a+b) c),
    e<v.af∧v≤a+b+d)
  (hH:ag (a+b+d) (ab (a+b) c)=
    ag (a+d) a*ag (b+d) b)
  (CT:∀S<ag (a+d) a,∃w∈ai a,
    w≤a+d∧S<ag (a+d) w)
  (hY:ag (b+d) b=(RO β)):
  ∃d':au.{u},∃α:aa.{u},0<d'∧d'<d∧0<α∧
   ag (a+d') a=(RO α)∧
   ag (b+d') b=(RO β)∧
   ag (a+b+d') (ab (a+b) c)=(RO (α+β))∧
   ag (a+d') a*ag (b+d') b<
    ag (a+b+d') (a+b):=by
 let z:=ab (a+b) c
 have qR:z.af=c:=aA (a+b) hc.le
 have hz:ab (a+b) z.af=z:=by rw[qR]
 have vn:0<z.af:=by
  rw[qR]
  exact RV.lt_iff_lt.mp (by
   simpa only[aa.ia]using
    (QL.mpr (RA.mp zn).1))
 have zC:∀e<z.af,∃v∈ai z,
   e<v.af∧v≤a+b+d:=by simpa only[qR]using dA
 have KF:=dJ (a+d) a CT
 obtain⟨X₀,α,DF,hX,KG,AQ⟩:=
  aa.pb KF
 have F2:ag (a+d) a=X₀+(RO α):=hX.trans KG
 let EP:=X₀*(RO β)
 have HQ:ag (a+b+d) z=EP+(RO (α+β)):=by
  rw[hH,hY,F2,P7,←aa.eS]
 have B2:∀e∈aa.a2 X₀,α≤e:=by
  intro e he
  apply AQ.2
  change e∈aa.a2 (ag (a+d) a)
  rw[F2,aa.yQ]
  exact Finset.mem_union.mpr (PP he)
 have B3:∀e∈aa.a2 EP,α+β≤e:=by
  apply aa.qJ B2
  intro e he
  rw[aa.d1,Q3]at he
  exact he.ge
 have G4:ag (a+b+d) z=
   RQ (EP.val+((RO (α+β))).val):=
  HQ.trans (aa.jI B3).symm
 have Hy:aq a≤α:=
  bA (a+d) a α AQ.1
 have MB:aq b≤β:=by
  have h:=bA (b+d) b
  rw[hY]at h
  exact h β (by simp only[aa.d1,Q3])
 have ED:aq z<α+β:=by
  have sO:=(bP
   (a+b+d) (a+b) hc hR).1
  exact sO.trans_le ((dS a b).trans (L2 Hy MB))
 have F3:=dB (a+d) a CT
 have G5:X₀<ag (a+d) a:=by
  rw[F2]
  exact QF X₀ (aa.a4 α)
 obtain⟨MC,HR,IU,IV⟩:=CT X₀ G5
 have G6:EP<ag (a+b+d) z:=by
  rw[HQ]
  exact QF EP (aa.a4 (α+β))
 obtain⟨MD,F4,ME,IW⟩:=
  jP vn zC EP G6
 have z2:min (a+d+b) (a+(b+d))=a+b+d:=by
  rw[Ri a d b,←PG,min_self]
 obtain⟨AR,Em,ER,DI,Jz⟩:=
  j2
   (PU hd.le) ih hz
   (by simpa only[z2]using zC)
   (by simpa only[z2]using hH.ge) HR IU
   (ar F4)
 rw[z2]at DI
 have ES:AR<MD:=by
  have h:=ck ER (al.mp F4).2
  rwa[(al.mp Em).1]at h
 have IX:=(al.mp
  (ay hz Em)).2
 let d':=AR-(a+b)
 have Dp:0<d':=PC.mpr IX
 have DJ:d'<d:=by
  exact(QT).mpr (by simpa only[Fg]using DI)
 have F5:a+b+d'=AR:=by dsimp only[d'];abel
 have KH:a+d'<MC:=by
  apply(add_lt_add_iff_right b).mp
  have he:a+d'+b=AR:=by dsimp only[d'];abel
  rwa[he]
 have IY:AR≤a+b+d:=DI.le
 have IZ:a+d'≤a+d:=L2 AE DJ.le
 have I0:b+d'≤b+d:=L2 AE DJ.le
 have HS:ag AR z=(RO (α+β)):=by
  apply ek IY G4
  ·intro y hy I1
   exact IW.le.trans (gz (a+b+d)
    F4 hy (I1.trans_lt ES))
  ·intro y hy _
   have hb:=(ar hy).le
   have hp:=a6 z hb
   rw[(al.mp hy).1]at hp
   exact hp.trans_lt ED
  ·exact⟨AR,Em,AE⟩
 have HT:ag (a+d') a≤(RO α):=by
  apply lU IZ hX
  ·intro y hy lK
   exact IV.le.trans (gz (a+d)
    HR hy (lK.trans_lt KH))
  ·intro y hy _
   have h:=ef F3
    (ar hy) AQ.1
   simpa only[(al.mp hy).1]using h
  ·exact Hy
 have F6:ag (b+d') b≤(RO β):=by
  rw[←hY]
  exact ja b I0
 have G7:=ll zC Em
  (show AR≤AR from AE)
 have HU:min (a+d'+b) (a+(b+d'))=AR:=by
  rw[Ri a d' b,←PG,min_self,F5]
 have I2:(RO (α+β))≤ag (a+d') a*ag (b+d') b:=by
  rw[←HS]
  refine cf _ z _ ?_ G7 ?_
  ·simpa only[PR]using Qa (br _ _)
    (br _ _)
  ·intro v hv CS
   have h:=j0
    (PU Dp.le) (PU Dp.le) ih
    (ay hz hv)
    (by rwa[HU])
   simpa only[HU]using h
 have t6:ag (a+d') a*ag (b+d') b=(RO (α+β)):=by
  apply PF ?_ I2
  rw[aa.eS]
  exact Qa HT F6
 have KI:ag (a+d') a=(RO α):=by
  apply HT.antisymm
  apply PM
  intro sO
  have h:=(Qa AE F6).trans_lt
   (Qx sO (aa.a4 β))
  rw[t6,←aa.eS]at h
  exact Ql _ h
 have MF:ag (b+d') b=(RO β):=by
  apply F6.antisymm
  apply PM
  intro sO
  have h:ag (a+d') a*ag (b+d') b<(RO α)*(RO β):=by
   rw[KI]
   exact Ru sO (aa.a4 α)
  rw[t6,←aa.eS]at h
  exact Ql _ h
 refine⟨d',α,Dp,DJ,DF,KI,MF, ?_, ?_⟩
 ·rwa[F5]
 ·have he:=(bP
   AR (a+b) hc hR).2
  rw[F5,he,t6,HS]
  exact RQ.strictMono (QF _ (aa.a4 _))
lemma gF
  (a b d:au.{u})(hd:0<d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  (pa:ag (a+d) a*ag (b+d) b<
    ag (a+b+d) (a+b)):
  ∃d':au.{u},∃α β:aa.{u},
   0<d'∧d'<d∧(0<α∨0<β)∧
   ag (a+d') a=(RO α)∧
   ag (b+d') b=(RO β)∧
   ag (a+d') a*ag (b+d') b<
    ag (a+b+d') (a+b):=by
 obtain⟨c,hc,zn,hR,dA,hH,_⟩:=
  dT a b d hd ih pa
 rcases gy a b d hd ih pa with
  ⟨β,hY,_,CT⟩ | ⟨α,hX,_,KJ⟩
 ·obtain⟨d',α,Dp,DJ,DF,hA,hB,_,DK⟩:=
   eg a b d hd ih
    hc zn hR dA hH CT hY
  exact⟨d',α,β,Dp,DJ,PP DF,hA,hB,DK⟩
 ·have Ln:∀x y:au.{u},x.af+y.af<b.af+a.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y:=by
   simpa only[Fg]using ih
  obtain⟨d',β,Dp,DJ,MG,hB,hA,_,DK⟩:=
   eg b a d hd Ln
    (by simpa only[Fg]using hc) zn
    (by simpa only[Fg]using hR)
    (by simpa only[Fg]using dA)
    (by simpa only[Fg,H4]using hH) KJ hX
  refine⟨d',α,β,Dp,DJ,PX MG,hA,hB, ?_⟩
  simpa only[Fg,H4]using DK
lemma ln{C D x:au.{u}}
  {p:aa.{u}}(FL:C≤D)(hD:ag D x=(RO p))
  (hp:aq x<p)(oI:∃y∈ai x,y≤C):
  ag C x=(RO p):=by
 apply ek (X₀:=0) FL
  (by simpa only[aa.ia,PZ,RZ]using hD)
  (fun _ _ _↦bot_le) ?_ oI
 intro y hy _
 have h:=a6 x (ar hy).le
 rw[(al.mp hy).1]at h
 exact h.trans_lt hp
lemma gl(x:au.{u})
  {c:aa.{u}}(hc:c<x.af)
  (hR:∀y∈ai x,y.af<c):
  ab x c∈av x:=by
 apply bb.mpr
 refine⟨c,hc,rfl, ?_⟩
 apply PQ
 intro hx
 have oI:ab x c≠x:=by
  intro he
  have hb:=aA x hc.le
  rw[he]at hb
  exact hc.ne hb.symm
 have hy:ab x c∈ai x:=
  aY.mpr ⟨c,hc,rfl,Qn hx oI.symm⟩
 have h:=hR _ hy
 rw[aA x hc.le]at h
 exact Ql c h
lemma i5{a b d u z:au.{u}}
  (hu:u∈av a)(hz:z∈av (a+b))(FB:z≤u+b)
  (HV:ag (min (a+d+b) (u+(b+d))) (u+b)≤
    ag (a+d) u*ag (b+d) b):
  ag (u+b+d) z<
   ag (a+d) a*ag (b+d) b:=by
 have Lo:=(ax.mp hu).2
 have hp:ab (u+b) z.af=z:=by
  exact(bQ
   (aD hz).le
   (by rwa[(ax.mp hz).1])
   (L2 Lo.le AE)).trans (ax.mp hz).1
 have hb:z.af≤(u+b).af:=by
  simpa only[hp]using aE (u+b) z.af
 have w3:min (a+d+b) (u+(b+d))=u+b+d:=by
  rw[←PG u b d,min_eq_right]
  linarith
 have kL:ag (u+b+d) z≤ag (u+b+d) (u+b):=by
  simpa only[hp]using cQ (u+b+d) (u+b) hb
 rw[w3]at HV
 exact(kL.trans HV).trans_lt
  (Qx (gw (a+d) hu)
    (Qy.trans_le (br (b+d) b)))
lemma lV{a b d z:au.{u}}(hd:0≤d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  (hz:z∈av (a+b)):
  ∃K:au.{u},z+d≤K∧K≤a+b+d∧
   ag K z<ag (a+d) a*ag (b+d) b:=by
 rcases eE hz with⟨u,hu,FB⟩ | ⟨u,hu,FB⟩
 ·have Lo:=(ax.mp hu).2
  have G1:u≤a+d:=Lo.le.trans (PU hd)
  have hi:=(bc u b).mp
   (ih u b (P9 (aD hu) AE))
   (a+d) (b+d) G1 (PU hd)
  exact⟨u+b+d,L2 FB AE,
   L2 (L2 Lo.le AE) AE,
   i5 hu hz FB hi⟩
 ·have Nw:=(ax.mp hu).2
  have IP:u≤b+d:=Nw.le.trans (PU hd)
  have hi:=(bc u a).mp
   (ih u a (by simpa only[Fg]using P9 (aD hu) (le_refl a.af)))
   (b+d) (a+d) IP (PU hd)
  have uE:z∈av (b+a):=by simpa only[Fg]using hz
  have KK:z≤u+a:=by simpa only[Fg]using FB
  refine⟨u+a+d,L2 KK AE, ?_, ?_⟩
  ·simpa only[Fg]using L2 (L2 Nw.le (le_refl a)) (le_refl d)
  ·simpa only[H4]using i5 hu uE KK hi
lemma lq{a b d z:au.{u}}
  {p:aa.{u}}(hd:0≤d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  (hz:z∈av (a+b))(hp:aq z<p)
  (hH:ag (a+b+d) z=(RO p))
  (hM:ag (a+d) a*ag (b+d) b=(RO p)):
  ∀w∈ai z,z+d<w:=by
 obtain⟨K,KL,I3,F7⟩:=lV hd ih hz
 intro w hw
 apply PQ
 intro Ba
 have he:=ln I3 hH hp
  ⟨w,hw,Ba.trans KL⟩
 rw[he,hM]at F7
 exact Ql _ F7
lemma kV{e z d:au.{u}}
  (hz:ab e z.af=z)
  (f0:∀w∈ai z,z+d<w)
  (oI:∃w∈ai z,w≤e+d):
  ∃w∈ai z,max d (e-z)<w-z∧
   w-z≤d+(e-z)∧d+(e-z)≤2*max d (e-z):=by
 obtain⟨w,hw,Ba⟩:=oI
 have Nb:=f0 w hw
 have hew:=(al.mp
  (ay hz hw)).2
 refine⟨w,hw,max_lt (by linarith) (by linarith),by linarith, ?_⟩
 have h₁:=le_max_left d (e-z)
 have h₂:=Rd d (e-z)
 linarith
lemma dq{e z d:au.{u}}
  (hz:ab e z.af=z)
  (f0:∀w∈ai z,z+d<w)
  (oI:∃w∈ai z,w≤e+d)
  (S:Se au.{u})(hS:S⊆ai z)
  (DL:∀w∈ai z,∃v∈S,v≤w):
  ¬(∀v∈S,∃u∈S,2*(u-z)<v-z):=by
 intro KM
 obtain⟨w,hw,_,gW,mh⟩:=kV hz f0 oI
 obtain⟨v,hv,Jx⟩:=DL w hw
 obtain⟨u,hu,BZ⟩:=KM v hv
 have hdu:=f0 u (hS hu)
 have heu:=(al.mp
  (ay hz (hS hu))).2
 have Ko:max d (e-z)<u-z:=max_lt (by linarith) (by linarith)
 linarith
lemma gG
  (a b d:au.{u})(hd:0<d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  {α β:aa.{u}}
  (hA:ag (a+d) a=(RO α))
  (hB:ag (b+d) b=(RO β))
  (pa:ag (a+d) a*ag (b+d) b<
    ag (a+b+d) (a+b)):
  ∃c:aa.{u},c<(a+b).af∧QN c.val∧
   (∀y∈ai (a+b),y.af<c)∧
   (∀e<c,∃y∈ai (ab (a+b) c),
     e<y.af∧y≤a+b+d)∧
   ag (a+b+d) (ab (a+b) c)=(RO (α+β))∧
   aq (ab (a+b) c)<α+β∧
   (∀w∈ai (ab (a+b) c),
     ab (a+b) c+d<w)∧
   ∃w∈ai (ab (a+b) c),
    max d (a+b-ab (a+b) c)<
     w-ab (a+b) c∧
    w-ab (a+b) c≤d+(a+b-ab (a+b) c):=by
 obtain⟨c,hc,zn,hR,dA,hH,hp,_⟩:=
  dT a b d hd ih pa
 have hM:ag (a+d) a*ag (b+d) b=(RO (α+β)):=by
  rw[hA,hB,aa.eS]
 rw[hM]at hH
 have Hy:aq a≤α:=by
  have h:=bA (a+d) a
  rw[hA]at h
  exact h α (by simp only[aa.d1,Q3])
 have MB:aq b≤β:=by
  have h:=bA (b+d) b
  rw[hB]at h
  exact h β (by simp only[aa.d1,Q3])
 have BT:aq (ab (a+b) c)<α+β:=
  hp.trans_le ((dS a b).trans (L2 Hy MB))
 have hz:=gl (a+b) hc hR
 have f0:=lq hd.le ih hz BT hH hM
 refine⟨c,hc,zn,hR,dA,hH,BT,f0, ?_⟩
 have KN:0<c:=RV.lt_iff_lt.mp (by
  simpa only[aa.ia]using
   (QL.mpr (RA.mp zn).1))
 obtain⟨w,hw,_,Ba⟩:=dA 0 KN
 have F8:ab (a+b)
   (ab (a+b) c).af=ab (a+b) c:=by
  rw[aA (a+b) hc.le]
 obtain⟨v,hv,EG,KO,_⟩:=
  kV F8 f0 ⟨w,hw,Ba⟩
 exact⟨v,hv,EG,KO⟩
lemma kI
  (K u:au.{u})(r:ℝ)(hK:K.support⊆If u)
  (hr:(r:au.{u}).af=RQ Co)
  {e d:au.{u}}
  (hz:ab e (K+(r:au)*(RO u)).af=
    K+(r:au)*(RO u))
  (f0:∀w∈ai (K+(r:au)*(RO u)),
    K+(r:au)*(RO u)+d<w)
  (oI:∃w∈ai (K+(r:au)*(RO u)),w≤e+d):False:=by
 apply dq hz f0 oI
  (ai (K+(r:au)*(RO u))) (Set.Subset.refl _) ?_ ?_
 ·intro w hw
  exact⟨w,hw,AE⟩
 ·intro w hw
  obtain⟨s,hs,gW⟩:=jX K u hK hr hw
  exact⟨K+(s:au)*(RO u),hs,gW⟩
lemma kO{z:au.{u}}
  (hV:∀s∈z.support,∃v∈ai z,(v-z).wlog<s)
  {w:au.{u}}(hw:w∈ai z):
  ∃v∈ai z,2*(v-z)<w-z:=by
 obtain⟨s,hs,Pb⟩:=lB
  (ar hw)
 obtain⟨v,hv,Pc⟩:=hV s hs
 have HW:0<v-z:=PC.mpr (al.mp hv).2
 have HX:0<w-z:=PC.mpr (al.mp hw).2
 have Pd:v-z<ᵥ w-z:=by
  rw[←fy HW.ne' HX.ne']
  exact Pc.trans_le Pb
 have hh:=(ArchimedeanClass.mk_lt_mk.mp (mX.mp Pd)) 2
 refine⟨v,hv, ?_⟩
 simpa only[QR,Nat.cast_ofNat,Qt HW,Qt HX]using hh
lemma p6{z e d:au.{u}}
  (hV:∀s∈z.support,∃v∈ai z,(v-z).wlog<s)
  (hz:ab e z.af=z)
  (f0:∀w∈ai z,z+d<w)
  (oI:∃w∈ai z,w≤e+d):False:=by
 apply dq hz f0 oI
  (ai z) (Set.Subset.refl _) ?_ ?_
 ·intro w hw
  exact⟨w,hw,AE⟩
 ·exact fun w hw↦kO hV hw
lemma pc{z e d:au.{u}}
  (hs:∀s∈z.support,∃t∈z.support,t<s)
  (hz:ab e z.af=z)
  (f0:∀w∈ai z,z+d<w)
  (oI:∃w∈ai z,w≤e+d):False:=
 p6
  (fun _ ht↦jY hs ht) hz f0 oI
lemma oi{z e d:au.{u}}
  (hz:ab e z.af=z)
  (f0:∀w∈ai z,z+d<w)
  (oI:∃w∈ai z,w≤e+d):
  ∃s∈z.support,∀t∈z.support,s≤t:=by
 by_contra hn
 push Not at hn
 exact pc hn hz f0 oI
lemma m4{z e d:au.{u}}
  (hz:ab e z.af=z)
  (f0:∀w∈ai z,z+d<w)
  (oI:∃w∈ai z,w≤e+d):
  ∃K s:au.{u},∃r:ℝ,
   K.support⊆If s∧r≠0∧
   (r:au.{u}).af<RQ Co∧
   z=K+(r:au)*(RO s):=by
 obtain⟨s,hs,w3⟩:=oi hz f0 oI
 have hK:(z.aF s).support⊆If s:=by
  simp only[dU];exact Ry
 have E4:=dI w3
 refine⟨z.aF s,s,z.coeff s,hK,mem_support_iff.mp hs, ?_,E4⟩
 apply(fA _).lt_of_ne
 intro hr
 apply kI (z.aF s) s (z.coeff s) hK hr
 ·simpa only[←E4]using hz
 ·simpa only[←E4]using f0
 ·simpa only[←E4]using oI
end au
namespace Ordinal
lemma si{I J:Type u}{A:I→Type u}{B:J→Type u}
  [L1 I][We I][L1 J][We J]
  [∀i,L1 (A i)][∀i,We (A i)]
  [∀j,L1 (B j)][∀j,We (B j)]
  (e:I↪o J)(f:∀i,A i↪o B (e i)):
  typeLT (Σₗ i,A i)≤typeLT (Σₗ j,B j):=by
 let g:(Σₗ i,A i)→(Σₗ j,B j):=fun z↦
  GE ⟨e (AC z).1,f (AC z).1 (AC z).2⟩
 have hg:St g:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Sg _ _ (e.strictMono h)
  | right a b h=>exact Sa _ _ ((f _).strictMono h)
 exact(Re g hg).ordinal_type_le
lemma ud{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]
  (m:rq.{u})(h:∀i,typeLT (A i)≤ m):
  typeLT (Σₗ i,A i)≤ m*typeLT I:=by
 let f:(Σₗ i,A i)→(I×ₗ m.ToType):=fun z↦GE
  ((AC z).1, AP
    ⟨typein ((· <·):A (AC z).1→_→Prop) (AC z).2,
      (Rm _ _).trans_le (h (AC z).1)⟩)
 have hf:St f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ hab
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨j,b⟩at hab
  cases hab with
  | left a b hij=>exact PL _ _ hij
  | right a b hab=>
   exact P5 _ (AP.strictMono ((typein_lt_typein _).mpr hab))
 simpa only[iL,PJ]using
  (Re f hf).ordinal_type_le
def w7{I:Type u}[L1 I]
  (A:I→Type u)[∀i,L1 (A i)](S:Se I):
  {z:(Σₗ i,A i) | (AC z).1∈S}≃o (Σₗ i:S,A i.1) where
 toFun z:=GE ⟨⟨(AC z.1).1,z.2⟩,(AC z.1).2⟩
 invFun z:=⟨GE ⟨(AC z).1.1,(AC z).2⟩,(AC z).1.2⟩
 left_inv z:=rfl
 right_inv z:=rfl
 map_rel_iff':=by
  rintro⟨⟨i,a⟩,hi⟩ ⟨⟨j,b⟩,hj⟩
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun i (a b:A i.1)↦a≤b) ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases hij:i=j
  ·subst j
   simp only[Si,lt_self_iff_false,false_or,exists_true_left]
  ·simp[Si,hij,Subtype.ext_iff]
   rfl
lemma oC{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](S:Se I):
  typeLT {z:(Σₗ i,A i) | (AC z).1∈S}=typeLT (Σₗ i:S,A i.1):=
 (w7 A S).toRelIsoLT.ordinalType_congr
end Ordinal
namespace aa
open Ordinal
lemma sj{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](S:Se I):
  of (typeLT (Σₗ i,A i))≤of (typeLT (Σₗ i:S,A i.1))+
   of (typeLT (Σₗ i:(Sᶜ:Se I),A i.1)):=by
 have h:=h7 {z:(Σₗ i,A i) | (AC z).1∈S}
 rw[oC]at h
 have he:({z:(Σₗ i,A i) | (AC z).1∈S}ᶜ:Se (Σₗ i,A i))=
   {z:(Σₗ i,A i) | (AC z).1∈Sᶜ}:=rfl
 rw[he,oC]at h
 exact h
end aa
namespace au
open Ordinal
lemma lu(x:au.{u})
  {I:Type u}[L1 I][We I](e:I↪o x.af.val.ToType):
  RQ (typeLT (Σₗ i:I,
   ((RO (aq (ab x (RQ (e i).toOrd.1))+1))).val.ToType))≤
   RQ (((RO (aq x+1))).val*
    typeLT {i:I | x<ab x (RQ (e i).toOrd.1)})+
   (RO (aq x)):=by
 let W (i:x.af.val.ToType):=
  ((RO (aq (ab x (RQ i.toOrd.1))+1))).val.ToType
 let M:Se I:={i | x<ab x (RQ (e i).toOrd.1)}
 have q1:typeLT (Σₗ i:M,W (e i.1))≤
   ((RO (aq x+1))).val*typeLT M:=by
  apply Ordinal.ud
  intro i
  rw[PJ]
  apply RV.monotone
  apply aa.cr.mpr
  exact L2 (a6 x
   (RQ.strictMono (CO.1 (e i.1).toOrd.2)).le) AE
 let P:Se x.af.val.ToType:=
  {i | ab x (RQ i.toOrd.1)<x}
 have hp (i:(Mᶜ:Se I)):ab x (RQ (e i.1).toOrd.1)<x:=by
  have hi:=RQ.strictMono (CO.1 (e i.1).toOrd.2)
  apply Qn (PM (Set.mem_compl_iff _ _ |>.1 i.2))
  intro he
  have hb:=aA x hi.le
  rw[he]at hb
  exact hi.ne hb.symm
 let f:(Mᶜ:Se I)→P:=fun i↦⟨e i.1,hp i⟩
 have hf:St f:=fun _ _ h↦e.strictMono h
 have Ek:RQ (typeLT (Σₗ i:(Mᶜ:Se I),W (e i.1)))≤
   (RO (aq x)):=by
  have hb:=Ordinal.si
   (A:=fun i:(Mᶜ:Se I)↦W (e i.1)) (B:=fun i:P↦W i.1)
   (Rg f hf)
   (fun _↦Rg id strictMono_id)
  have he:=d2 x
  rw[bL]at he
  exact(RQ.monotone hb).trans
   ((RQ.monotone le_add_self).trans_eq he)
 exact(aa.sj (fun i:I↦W (e i)) M).trans
  (L2 (RQ.monotone q1) Ek)
lemma nQ{C x:au.{u}}{p:aa.{u}}
  (nP:ag C x=(RO p))(j:aR C x):
  RQ (typeLT (Σₗ i:H3 j,
   ((RO (aq (ab x
     (RQ i.1.1.toOrd.1))+1))).val.ToType))=(RO p):=by
 have kL:ag C (ab x (RQ j.1.toOrd.1))<
   (RO p):=by
  rw[←nP]
  apply dy C x
   (RQ.strictMono (CO.1 j.1.toOrd.2))
  exact bm.mp j.2
 have hv:=Lt RV (cA C x j)
 rw[nP,R0]at hv
 have hs:=aa.vq kL
 rw[hv,Ordinal.add_sub_cancel]at hs
 exact hs
lemma lE{C x:au.{u}}
  {p q:aa.{u}}(nP:ag C x=(RO p))
  (j:aR C x)
  (q1:typeLT {i:H3 j | x<ab x
    (RQ i.1.1.toOrd.1)}≤((RO q)).val):
  p≤RQ ((aq x).val+1+q.val):=by
 let e:H3 j↪o x.af.val.ToType:=
  Rg (fun i↦i.1.1) (fun _ _ h↦h)
 have hb:=lu x e
 change RQ (typeLT (Σₗ i:H3 j,
  ((RO (aq (ab x (RQ i.1.1.toOrd.1))+1))).val.ToType))≤
  RQ (((RO (aq x+1))).val*typeLT {i:H3 j |
   x<ab x (RQ i.1.1.toOrd.1)})+(RO (aq x))at hb
 rw[nQ nP j]at hb
 have hm:RQ (((RO (aq x+1))).val*typeLT {i:H3 j |
   x<ab x (RQ i.1.1.toOrd.1)})≤
   (RO (RQ ((aq x).val+1+q.val))):=by
  have h:=QP q1 ((RO (aq x+1))).val
  apply RQ.monotone
  simpa only[aa.c3,aa.f1,R0,
   ←Ordinal.opow_add]using h
 have hP:aq x≤RQ ((aq x).val+1+q.val):=
  RQ.monotone (Qw.trans Qw)
 by_contra hn
 have sO:=PQ hn
 have mh:=aa.ou (aa.c9.mpr sO)
  (aa.c9.mpr (hP.trans_lt sO))
 exact(hb.trans (L2 hm AE)).not_gt mh
lemma jg{C x:au.{u}}
  {p q c:aa.{u}}(nP:ag C x=(RO p))(hc:c<x.af)
  (dA:∀a<x.af,∃y∈ai x,a<y.af∧y≤C)
  (q1:typeLT {i:x.af.val.ToType | c≤RQ i.toOrd.1∧
    x<ab x (RQ i.toOrd.1)}≤((RO q)).val):
  p≤RQ ((aq x).val+1+q.val):=by
 obtain⟨y,hy,Pe,lK⟩:=dA c hc
 have Cu:=ar hy
 let j:aR C x:=
  ⟨AP ⟨y.af.val,RV.strictMono Cu⟩,by
    apply bm.mpr
    right
    simpa only[PO,PI,RZ,
     (al.mp hy).1]using lK⟩
 apply lE nP j
 let M:={i:H3 j | x<ab x (RQ i.1.1.toOrd.1)}
 let N:={i:x.af.val.ToType | c≤RQ i.toOrd.1∧
  x<ab x (RQ i.toOrd.1)}
 have hi (i:M):c≤RQ i.1.1.1.toOrd.1:=by
  have hb:RQ j.1.toOrd.1≤RQ i.1.1.1.toOrd.1:=
   RQ.monotone (AP.symm.monotone i.1.2)
  have hj:RQ j.1.toOrd.1=y.af:=by
   simp only[j,PO,PI,RZ]
  rw[hj]at hb
  exact Pe.le.trans hb
 let f:M→N:=fun i↦⟨i.1.1.1,hi i,i.2⟩
 have hf:St f:=fun _ _ h↦h
 exact(Re f hf).ordinal_type_le.trans q1
end au
namespace au
open Ordinal
lemma mO
  (a b d z:au.{u}){α β q c:aa.{u}}{ρ:rq.{u}}
  (hA:ag (a+d) a=(RO α))
  (hB:ag (b+d) b=(RO β))
  (hH:ag (a+b+d) z=(RO (α+β)))
  (he:a+b=aL z ρ)(Gu:((RO q)).val≤ρ)
  (hc:c<z.af)
  (dA:∀j<z.af,∃y∈ai z,
    j<y.af∧y≤a+b+d)
  (q1:typeLT {i:z.af.val.ToType | c≤RQ i.toOrd.1∧
    z<ab z (RQ i.toOrd.1)}≤((RO q)).val):
  ρ=((RO q)).val∧aq (a+b)=α+β∧
   α=aq a∧β=aq b∧
   ag (a+d) a=(RO (aq a))∧
   ag (b+d) b=(RO (aq b)):=by
 have ha:aq a≤α:=by
  apply aa.cr.mp
  rw[←hA]
  exact b5 (a+d) a
 have hb:aq b≤β:=by
  apply aa.cr.mp
  rw[←hB]
  exact b5 (b+d) b
 have BX:aq (a+b)=RQ ((aq z).val+ρ):=by
  rw[he,o3]
 have EJ:(aq z).val+ρ≤(α+β).val:=by
  have h:=(dS a b).trans (L2 ha hb)
  rw[BX]at h
  exact RV.monotone h
 have E5:(α+β).val≤(aq z).val+1+q.val:=
  RV.monotone
   (jg hH hc dA q1)
 have G8:1+q.val≤((RO q)).val:=by
  by_cases hq:q=0
  ·simp only[hq,aa.ia,aa.g3,aa.ya,
    PH,le_refl]
  have hq:0<q:=QL.mpr hq
  rw[aa.c3]
  calc
   1+q.val≤1+Co^q.val:=
    (QX 1).monotone
      (Ordinal.right_le_opow q.val QS)
   _=_:=Ordinal.one_add_of_omega0_le
    (Ordinal.left_le_opow _ (RV.strictMono hq))
 have F9:(α+β).val≤(aq z).val+((RO q)).val:=by
  exact E5.trans (by
   rw[PG]
   exact(QX _).monotone G8)
 have HY:ρ=((RO q)).val:=
  PF ((Q1 _).mp (EJ.trans F9)) Gu
 have mh:(α+β).val=(aq z).val+ρ:=PF
  (by simpa only[←HY]using F9) EJ
 have E4:aq (a+b)=α+β:=by
  apply RV.injective
  rw[BX,R0,mh]
 have KP:α+β≤aq a+aq b:=by
  rw[←E4]
  exact dS a b
 have KQ:α=aq a:=by
  apply PF ?_ ha
  by_contra hn
  exact(P9 (PQ hn) hb).not_ge KP
 have KR:β=aq b:=by
  apply PF ?_ hb
  by_contra hn
  exact(QE ha (PQ hn)).not_ge KP
 refine⟨HY,E4,KQ,KR, ?_, ?_⟩
 ·simpa only[KQ]using hA
 ·simpa only[KR]using hB
end au
namespace au
open Set Ordinal
lemma kb
  {K s p:au.{u}}(hK:K.support⊆If s)
  (hp:p∈ai (K-(RO s)))(hb:K.af≤p.af):
  K-p∈av ((RO s)):=by
 have AL:p≤K:=by
  have hm:=iD p.af
   (show K-(RO s)≤K by simp[b0])
  change ab (K-(RO s)) p.af≤ab K p.af at hm
  rw[(al.mp hp).1,bg K hb]at hm
  exact hm
 have Pf:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have lh: |(K-(RO s))-p| ≤((1:ℝ):au)*(RO s):=by
  rw[R9,PR,
   abs_of_neg (sub_neg.mpr (al.mp hp).2)]
  linarith only[AL]
 have G9:=cR Pf
  (al.mp hp).1 (1:ℝ) lh
 have Ha:-K+(K-(RO s))=-(RO s):=by ring
 have KS:-K+p=-(K-p):=by ring
 rw[Ha,KS]at G9
 have kL:ab ((RO s)) (K-p).af=K-p:=by
  simpa only[PY,ch]using d8 G9
 refine ax.mpr ⟨kL, ?_⟩
 have hs:=(al.mp hp).2
 linarith only[hs]
lemma pr (K s : au.{u}) (hK : K.support ⊆ If s) :
  typeLT {i:(K-(RO s)).af.val.ToType | K.af≤RQ i.toOrd.1∧
   K-(RO s)<ab (K-(RO s)) (RQ i.toOrd.1)}≤
    ((RO (aq s))).val:=by
 let Z:=K-(RO s)
 let D:={i:Z.af.val.ToType | K.af≤RQ i.toOrd.1∧
  Z<ab Z (RQ i.toOrd.1)}
 let E:={i:((RO s)).af.val.ToType |
  ab ((RO s)) (RQ i.toOrd.1)<(RO s)}
 have KT (i:D):RQ i.1.toOrd.1<Z.af:=
  RQ.lt_iff_lt.mpr (CO.1 i.1.toOrd.2)
 have sw (i:D):ab Z (RQ i.1.toOrd.1)∈ai Z:=
  aY.mpr ⟨_,KT i,rfl,i.2.2⟩
 have HZ (i:D):(ab Z (RQ i.1.toOrd.1)).af=
   RQ i.1.toOrd.1:=aA Z (KT i).le
 have hA (i:D):K-ab Z (RQ i.1.toOrd.1)∈
   av ((RO s)):=by
  apply kb hK (sw i)
  rw[HZ]
  exact i.2.1
 let f:D→E:=fun i↦
  ⟨AP ⟨(K-ab Z (RQ i.1.toOrd.1)).af.val,
    RV.strictMono (aD (hA i))⟩,by
     change ab ((RO s)) (RQ ((AP _).toOrd.1))<(RO s)
     simpa only[PO,PI,RZ,
          (ax.mp (hA i)).1]using(ax.mp (hA i)).2⟩
 have hf:St f:=by
  intro i j hij
  have MH:i.1<j.1:=hij
  have MI:=AP.symm.strictMono MH
  have Mw:(ab Z (RQ i.1.toOrd.1)).af<
    RQ j.1.toOrd.1:=by
   rw[HZ]
   exact RQ.strictMono MI
  have MJ:=ck Mw i.2.2
  have KE:=sub_lt_sub_left MJ K
  have AV:=cI (hA i) KE.le (ax.mp (hA j)).2.le
  have oI:(K-ab Z (RQ i.1.toOrd.1)).af≠
    (K-ab Z (RQ j.1.toOrd.1)).af:=by
   intro he
   have kL:=(ax.mp (hA i)).1
   rw[he,(ax.mp (hA j)).1]at kL
   exact KE.ne kL.symm
  have sO:=RV.strictMono (Qn AV oI)
  change AP _<AP _
  exact AP.strictMono sO
 have KU:=(Re f hf).ordinal_type_le
 have BX:typeLT E=((RO (aq s))).val:=by
  rw[←r6 s,o2]
  simp only[R0]
  rfl
 exact KU.trans_eq BX
lemma nw (K s : au.{u}) (hK : K.support ⊆ If s) :
  ∃c<(K-(RO s)).af,
   typeLT {i:(K-(RO s)).af.val.ToType | c≤RQ i.toOrd.1∧
    K-(RO s)<ab (K-(RO s)) (RQ i.toOrd.1)}≤
          ((RO (aq s))).val:=
 ⟨K.af,ar (pl K s hK),
   pr K s hK⟩
end au
namespace Ordinal
lemma oj(a b c:rq.{u})(hab:a≤b+c)
  (S:Se a.ToType)(hS:∀i∈S,b≤ i.toOrd.1):typeLT S≤c:=by
 let f:S→c.ToType:=fun i↦
  AP ⟨i.1.toOrd.1-b,
   (sub_lt_of_le (hS i.1 i.2)).mpr (i.1.toOrd.2.trans_le hab)⟩
 have hf:St f:=by
  intro i j hij
  apply AP.strictMono
  change i.1.toOrd.1-b<j.1.toOrd.1-b
  apply(QX b).strictMono.lt_iff_lt.mp
  rw[QO (hS i.1 i.2),
   QO (hS j.1 j.2)]
  exact AP.symm.strictMono hij
 simpa only[PJ]using(Re f hf).ordinal_type_le
end Ordinal
namespace au
open Set
lemma nA{s:au.{u}}
  (hq:aq s≠0){ρ:rq.{u}}(Gu:ρ<((RO (aq s))).val):
  ∃v∈av s,∃n:ℕ,ρ<((RO (aq v))).val*(n:rq):=by
 have MK:RQ ρ<(RO (aq s)):=Gu
 obtain⟨α,DF,n,hn⟩:=(aa.qt hq).mp MK
 obtain⟨v,hv,FU⟩:=bo DF
 have lh:RQ ρ<(RO (aq v))*n:=
  hn.trans_le (Qu (aa.cr.mpr FU) bot_le)
 refine⟨v,hv,n, ?_⟩
 simpa only[aa.mV,R0,aa.c3]using
  RV.strictMono lh
lemma kc
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}(hr:r≠0)
  (dm:(r:au.{u})=aW (t:au.{u}))
  {ρ:rq.{u}}(q2:0<ρ){d:au.{u}}
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w)
  (oI:∃w∈ai (K+(r:au)*(RO s)),
    w≤aL (K+(r:au)*(RO s)) ρ+d):
  ((RO (aq s))).val≤ρ:=by
 by_cases hq:aq s=0
 ·simp only[hq,aa.g3,aa.ya]
  simpa only[PZ]using Qg.mpr q2
 by_contra hn
 obtain⟨u,hu,n,ML⟩:=nA hq (PQ hn)
 have KV:aL (K+(r:au)*(RO s)) ρ≤
   K+(r:au)*(RO s)+(n:au)*(RO u):=by
  rw[←j7 K s hK hr hu n]
  exact(cU _).monotone ML.le
 obtain⟨w,hw,Ba⟩:=oI
 have Aw:r<t:=RY.mp (by rw[dm];exact c4 _)
 have hp:ab (r:au.{u}) (t:au).af=t:=by
  rw[dm];exact aZ _
 rcases dn K s hK dm hw with
   na | ⟨v,hv,m,hm⟩
 ·have I4:=aI K s hK Aw hp
   (bj hu n)
  have hd:=f0 _ I4
  linarith only[hd,na,Ba,KV]
 ·let v':=max u v
  have EE:v'∈av s:=by
   rcases le_total u v with BZ | Pg
   ·simpa only[v',max_eq_right BZ]using hv
   ·simpa only[v',max_eq_left Pg]using hu
  have Ph:(n:au)*(RO u)≤(n:au)*(RO v'):=
   RK (cr.mpr (le_max_left u v)) (Nat.cast_nonneg n)
  have Pj:(m:au)*(RO v)≤(m:au)*(RO v'):=
   RK (cr.mpr (Rd u v)) (Nat.cast_nonneg m)
  have mh:(n:au)*(RO u)+(m:au)*(RO v)≤
    ((n+m:ℕ):au)*(RO v'):=by
   simpa only[Qo,P7]using L2 Ph Pj
  have I4:=aI K s hK Aw hp
   (bj EE (n+m))
  have hd:=f0 _ I4
  linarith only[hd,hm,Ba,KV,mh]
open Ordinal in
lemma nR{x y:au.{u}}{ρ:rq.{u}}
  (h:x=dF y ρ):
  typeLT {i:x.af.val.ToType | y.af≤RQ i.toOrd.1∧
   x<ab x (RQ i.toOrd.1)}≤ρ:=by
 apply Ordinal.oj _ y.af.val
 ·rw[h,fQ,R0]
 ·intro i hi
  exact RV.monotone hi.1
open Ordinal in
lemma fB
  (a b d K s:au.{u}){r t:ℝ}(hK:K.support⊆If s)(hr:r≠0)
  (dm:(r:au.{u})=aW (t:au.{u}))
  {α β c:aa.{u}}{ρ:rq.{u}}(q2:0<ρ)
  (hA:ag (a+d) a=(RO α))
  (hB:ag (b+d) b=(RO β))
  (hH:ag (a+b+d) (K+(r:au)*(RO s))=(RO (α+β)))
  (he:a+b=aL (K+(r:au)*(RO s)) ρ)
  (hc:c<(K+(r:au)*(RO s)).af)
  (dA:∀j<(K+(r:au)*(RO s)).af,
    ∃y∈ai (K+(r:au)*(RO s)),j<y.af∧y≤a+b+d)
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w)
  (q1:typeLT {i:(K+(r:au)*(RO s)).af.val.ToType |
    c≤RQ i.toOrd.1∧K+(r:au)*(RO s)<
     ab (K+(r:au)*(RO s)) (RQ i.toOrd.1)}≤
      ((RO (aq s))).val):
  ρ=((RO (aq s))).val∧
   aq (a+b)=α+β∧α=aq a∧β=aq b∧
   ag (a+d) a=(RO (aq a))∧
   ag (b+d) b=(RO (aq b)):=by
 have oI:∃w∈ai (K+(r:au)*(RO s)),
   w≤aL (K+(r:au)*(RO s)) ρ+d:=by
  obtain⟨w,hw,_,Ba⟩:=dA c hc
  exact⟨w,hw,by simpa only[←he]using Ba⟩
 exact mO a b d (K+(r:au)*(RO s))
  hA hB hH he (kc K s hK hr dm
   q2 f0 oI) hc dA q1
lemma iS
  (a b d K s:au.{u}){r t:ℝ}(hK:K.support⊆If s)(hr:r≠0)
  (ht:t≠0)(dm:(r:au.{u})=aW (t:au.{u}))
  {α β:aa.{u}}{ρ:rq.{u}}(q2:0<ρ)
  (hA:ag (a+d) a=(RO α))
  (hB:ag (b+d) b=(RO β))
  (hH:ag (a+b+d) (K+(r:au)*(RO s))=(RO (α+β)))
  (he:a+b=aL (K+(r:au)*(RO s)) ρ)
  (dA:∀j<(K+(r:au)*(RO s)).af,
    ∃y∈ai (K+(r:au)*(RO s)),j<y.af∧y≤a+b+d)
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w):
  ρ=((RO (aq s))).val∧
   aq (a+b)=α+β∧α=aq a∧β=aq b∧
   ag (a+d) a=(RO (aq a))∧
   ag (b+d) b=(RO (aq b)):=by
 have x0:=cM K s hK ht dm
  (fun j hj↦by obtain⟨y,hy,Pk,_⟩:=dA j hj;exact⟨y,hy,Pk⟩)
 have hc:(K+(t:au)*(RO s)).af<
   (K+(r:au)*(RO s)).af:=by
  rw[←x0,fQ]
  apply RV.lt_iff_lt.mp
  simp only[R0]
  simpa only[PH,aa.ia]using
   (QX (K+(t:au)*(RO s)).af.val).strictMono
     (RV.strictMono (aa.a4 (aq s)))
 exact fB a b d K s hK hr dm q2
  hA hB hH he hc dA f0 (nR x0.symm)
lemma jh
  (a b d K s:au.{u}){r t:ℝ}(hK:K.support⊆If s)(hr:r≠0)
  (dm:(r:au.{u})=aW (t:au.{u}))
  {α β:aa.{u}}{ρ:rq.{u}}(q2:0<ρ)
  (hA:ag (a+d) a=(RO α))
  (hB:ag (b+d) b=(RO β))
  (hH:ag (a+b+d) (K+(r:au)*(RO s))=(RO (α+β)))
  (he:a+b=aL (K+(r:au)*(RO s)) ρ)
  (dA:∀j<(K+(r:au)*(RO s)).af,
    ∃y∈ai (K+(r:au)*(RO s)),j<y.af∧y≤a+b+d)
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w):
  ρ=((RO (aq s))).val∧
   aq (a+b)=α+β∧α=aq a∧β=aq b∧
   ag (a+d) a=(RO (aq a))∧
   ag (b+d) b=(RO (aq b)):=by
 by_cases ht:t=0
 ·subst t
  have hm:((-1:ℝ):au.{u})=aW (0:au.{u}):=by
   apply et
   ·simp
   ·simp
   ·norm_num
  have hz:K+(r:au)*(RO s)=K-(RO s):=by
   rw[dm,Real.ca,←hm]
   simp only[R3,R9,neg_one_mul,P8]
  obtain⟨c,hc,q1⟩:=nw K s hK
  rw[←hz]at hc q1
  exact fB a b d K s hK hr dm q2
   hA hB hH he hc dA f0 q1
 ·exact iS a b d K s hK hr ht dm q2
   hA hB hH he dA f0
end au
namespace au
open Set
lemma ue(n:ℕ):
  Real.aM ((2:ℝ)⁻¹^n)=(2:au.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qs,Sd,ih,Real.gA]
  norm_num only[Real.f2]
  rw[Qs]
lemma ji
  (K s:au.{u})(hK:K.support⊆If s){v:au.{u}}
  (hv:v∈ai (K+(RO s)))(Ga:K.af≤v.af):
  ∃p∈ai (K+(RO s)),
   2*(p-(K+(RO s)))<v-(K+(RO s)):=by
 have t8:ab (K+(RO s)) K.af=K:=by
  apply bG
  simpa only[g4]using hK
 have hs:s∈(K+(RO s)).support:=by
  simpa only[R9,PR]using
   eQ K s hK (r:=1) one_ne_zero
 rcases bT hv with⟨p,hp,Pl⟩ | ⟨q,hq,Pm⟩
 ·have Pn:=ay t8 hp
  have EG:=ck
   ((ar hp).trans_le Ga)
   (al.mp Pn).2
  rw[(al.mp hv).1]at EG
  have sw:=a4 s
  linarith only[EG,Pl,sw]
 ·obtain⟨u,hu,n,Po⟩:=cm hq
  let c:ℝ:=(2:ℝ)⁻¹^n
  have hc:0<c:=by dsimp only[c];positivity
  have dA:K+(c:au)*(RO u)≤v:=by
   dsimp only[c]
   rw[ue]
   exact(L2 AE Po).trans Pm
  obtain⟨p,hp,gW⟩:=cw hs hu
   (show 0<c/4 by positivity)
  have hV:(RO s)<((c/2:ℝ):au)*(RO u):=
   kt (by positivity) (al.mp hu).2
  have MM:((c/2:ℝ):au)*(RO u)=
    2*(((c/4:ℝ):au)*(RO u)):=by
   rw[Real.s5,Real.s5]
   norm_num only[Real.f2]
   ring
  have KW:(c:au)*(RO u)=
    4*(((c/4:ℝ):au)*(RO u)):=by
   rw[Real.s5]
   norm_num only[Real.f2]
   ring
  rw[MM]at hV
  rw[KW]at dA
  refine⟨p,hp, ?_⟩
  linarith only[gW,hV,dA]
lemma iE
  (K s:au.{u})(hK:K.support⊆If s)
  (dA:∀a<(K+(RO s)).af,
    ∃v∈ai (K+(RO s)),a<v.af)
  {w:au.{u}}(hw:w∈ai (K+(RO s))):
  ∃p∈ai (K+(RO s)),
   2*(p-(K+(RO s)))<w-(K+(RO s)):=by
 have t8:K∈av (K+(RO s)):=by
  apply ax.mpr
  refine⟨?_,QF _ (a4 s)⟩
  apply bG
  simpa only[g4]using hK
 obtain⟨v,hv,EI⟩:=dA (max K.af w.af)
  (max_lt (aD t8) (ar hw))
 have Ga:K.af≤v.af:=(le_max_left _ _).trans EI.le
 have E3:w.af<v.af:=(Rd _ _).trans_lt EI
 have Jx:v<w:=by
  have h:=ck E3 (al.mp hw).2
  rwa[(al.mp hv).1]at h
 obtain⟨p,hp,gW⟩:=ji K s hK hv Ga
 exact⟨p,hp,gW.trans (sub_lt_sub_right Jx _)⟩
lemma mq
  (K s:au.{u})(hK:K.support⊆If s)
  (dA:∀a<(K+(RO s)).af,
    ∃v∈ai (K+(RO s)),a<v.af)
  {e d:au.{u}}
  (hz:ab e (K+(RO s)).af=K+(RO s))
  (f0:∀w∈ai (K+(RO s)),K+(RO s)+d<w)
  (oI:∃w∈ai (K+(RO s)),w≤e+d):False:=by
 apply dq hz f0 oI
  (ai (K+(RO s))) (Subset.refl _) ?_ ?_
 ·exact fun w hw↦⟨w,hw,AE⟩
 ·exact fun w hw↦iE K s hK dA hw
end au
namespace au
lemma kP{z e d:au.{u}}
  (hz:ab e z.af=z)
  (dA:∀a<z.af,∃p∈ai z,a<p.af)
  (f0:∀w∈ai z,z+d<w)
  (oI:∃w∈ai z,w≤e+d):
  ∃K s:au.{u},∃r t:ℝ,
   K.support⊆If s∧r≠0∧
   (r:au.{u}).af<RQ Co∧
   (r:au.{u})=aW (t:au.{u})∧
   z=K+(r:au)*(RO s):=by
 obtain⟨K,s,r,hK,hr,hf,rfl⟩:=m4 hz f0 oI
 obtain HB | ⟨t,dm⟩:=
  eR
   K s hK hr hf dA
 ·subst r
  simp only[R9,PR]at hz dA f0 oI
  exact(mq K s hK dA hz f0 oI).elim
 ·exact⟨K,s,r,t,hK,hr,hf,dm,rfl⟩
lemma j3
  (a b d z:au.{u})(vn:0<z.af)
  {α β:aa.{u}}{ρ:rq.{u}}(q2:0<ρ)
  (hA:ag (a+d) a=(RO α))
  (hB:ag (b+d) b=(RO β))
  (hH:ag (a+b+d) z=(RO (α+β)))
  (he:a+b=aL z ρ)
  (dA:∀j<z.af,
    ∃w∈ai z,j<w.af∧w≤a+b+d)
  (f0:∀w∈ai z,z+d<w):
  ∃K s:au.{u},∃r t:ℝ,
   K.support⊆If s∧r≠0∧
   (r:au.{u}).af<RQ Co∧
   (r:au.{u})=aW (t:au.{u})∧
   z=K+(r:au)*(RO s)∧
   ρ=((RO (aq s))).val∧
   aq (a+b)=α+β∧α=aq a∧β=aq b∧
   ag (a+d) a=(RO (aq a))∧
   ag (b+d) b=(RO (aq b)):=by
 have hz:ab (a+b) z.af=z:=by
  rw[he]
  exact cz z ρ
 have oI:∃w∈ai z,w≤a+b+d:=by
  obtain⟨w,hw,_,Ba⟩:=dA 0 vn
  exact⟨w,hw,Ba⟩
 obtain⟨K,s,r,t,hK,hr,hf,dm,rfl⟩:=
  kP hz
   (fun j hj↦by obtain⟨w,hw,MN,_⟩:=dA j hj;exact⟨w,hw,MN⟩) f0 oI
 exact⟨K,s,r,t,hK,hr,hf,dm,rfl,
  jh a b d K s hK hr dm q2
   hA hB hH he dA f0⟩
lemma m5{C x:au.{u}}
  (na:ag C x=(RO (aq x)))
  (dA:∀a<x.af,∃y∈ai x,a<y.af∧y≤C):
  ∀a<x.af,∃y∈av x,a<y.af:=by
 have AO:aq x∈aa.a2 (ag C x):=by
  rw[na,aa.d1,Q3]
 intro a ha
 obtain⟨v,hv,EI,_⟩:=dA a ha
 have hp:aq v<aq x:=by
  have h:=ef dA
   (ar hv) AO
  simpa only[(al.mp hv).1]using h
 obtain⟨y,hy,LQ⟩:=bo hp
 have FZ:v.af<y.af:=by
  apply PQ
  intro Jy
  have ht:ab v y.af=y:=by
   rw[←(al.mp hv).1,
    aH x Jy (ar hv).le,
    (ax.mp hy).1]
  have MO:y∈av v:=ax.mpr
   ⟨ht,(ax.mp hy).2.trans (al.mp hv).2⟩
  exact(ba MO).not_ge LQ
 exact⟨y,hy,EI.trans FZ⟩
open aj
lemma nS (q : Do) {p : au.{u}}
  (dm:(q:au.{u})=aW p):p-(q:au)≤1:=by
 have BW:(q:au.{u})<p:=by
  rw[dm]
  exact c4 p
 have Eg:p.af<(q:au.{u}).af:=by
  rw[dm,db]
  exact Qb _
 have MP:∃g:aj.{u},g∈(RS .right (q:aj)):=by
  by_contra hn
  push Not at hn
  have hf:da p.out (q:aj.{u}):=by
   constructor
   ·intro g hg
    have:=RT hg
    have Pp:mk g<(q:au.{u}):=by
          simpa only[cx]using mk_lt_mk.mpr (ak.c1 hg)
    rw[←mk_le_mk,out_eq]
    exact(Pp.trans BW).not_ge
   ·exact fun g hg↦(hn g hg).elim
  have hp:=hf.bV
  rw[out_eq,cx]at hp
  have hb:=aE p (q:au.{u}).af
  rw[hp]at hb
  exact Eg.not_ge hb
 obtain⟨g,hg⟩:=MP
 have:ak g:=ak.aw hg
 have Pq:(mk g).af<(q:au.{u}).af:=by
  have hb:=(bX g).trans_lt (aj.bz hg)
  rw[aj.f5,au.f5]at*
  exact hb
 have Pr:(q:au.{u})< mk g:=by
  simpa only[cx]using mk_lt_mk.mpr (ak.cF hg)
 obtain⟨a,ha,GU,Lk⟩:=d0 Pq Pr
 have G9:ab (q:au.{u}) a∈ai (aW p):=by
  rw[←dm]
  exact aY.mpr ⟨a,ha,rfl,GU⟩
 have Nx:p≤ mk g:=(iJ G9).trans Lk
 have he:mk g=(q.d3:au.{u}):=by
  simp only[Dyadic.bY hg,cx]
 rw[he]at Nx
 have MQ:(q.d3:au.{u})≤(q:au)+1:=by
  have hd:(1:ℚ)≤q.den:=by exact_mod_cast q.den_pos
  have MR:(q.den:ℚ)⁻¹≤1:=inv_le_one_of_one_le₀ hd
  have MS:q.d3.toRat≤q.toRat+1:=by
   rw[q.tA]
   exact L2 AE MR
  exact_mod_cast MS
 exact sub_le_iff_le_add.mpr (by simpa only[Fg]using Nx.trans MQ)
lemma lF{r t:ℝ}
  (dm:(r:au.{u})=aW (t:au.{u})):
  (r:au.{u}).af<RQ Co:=by
 apply(fA r).lt_of_ne
 intro he
 rw[dm,db]at he
 have hv:=Lt RV he
 rw[aa.f1,R0]at hv
 exact Ordinal.isSuccLimit_omega0.succ_ne (t:au.{u}).af.val (by
  simpa only[QQ]using hv)
lemma jn{r t:ℝ}
  (dm:(r:au.{u})=aW (t:au.{u})):t-r≤1:=by
 obtain⟨q,hq⟩:=fR.mp
  (lF dm)
 change(q:au.{u})=(r:au)at hq
 have h:=nS q (hq.trans dm)
 rw[hq]at h
 apply Real.cy.mp
 simpa only[R4,R9]using h
end au
namespace au
open Set
lemma j4
  (K s:au.{u})(hK:K.support⊆If s)(r:ℝ)
  {w:au.{u}}(hw:w∈ai (K+(RO s))):
  (r:au)*(RO s)<w-(K+(RO s)):=by
 let t:ℝ:= |r| +1
 have ht:0<t:=by dsimp[t];positivity
 have KX:ab (t:au.{u}) (1:au).af=1:=by
  simpa using dz t ht (0:au.{u})
 have hp:ab (K+(t:au)*(RO s)) (K+(RO s)).af=
   K+(RO s):=by
  simpa only[R9,PR]using
   bq K s hK (r:=t) (s:=1)
    (by simpa only[R9]using KX)
 have Gz:=(al.mp
  (ay hp hw)).2
 have hc:(r:au.{u})≤(|r| :ℝ):=Real.cy.mpr (le_abs_self r)
 have hm:=Qu hc (b0 s)
 dsimp[t]at Gz
 rw[Real.e8,R9,P7,PR]at Gz
 linarith only[Gz,hm]
lemma kd{K s d:au.{u}}
  (hK:K.support⊆If s)(hd:d≤(RO s)):
  ∀w∈ai K,K+d<w:=by
 intro w hw
 have hg:=bk hK
  (ar hw) (1:ℝ)
 rw[R9,PR,
  Qt (PC.mpr (al.mp hw).2)]at hg
 linarith only[hg,hd]
lemma ke{K s d:au.{u}}
  (hK:K.support⊆If s)(hd:d≤(RO s)):
  ∀w∈ai (K+(RO s)),K+(RO s)+d<w:=by
 intro w hw
 have hg:=j4 K s hK (1:ℝ) hw
 rw[R9,PR]at hg
 linarith only[hg,hd]
lemma h9
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}
  (AX:r<t)
  (hp:ab (r:au.{u}) (t:au).af=t)
  (Gb:t-r≤1){d:au.{u}}
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w):d<(RO s):=by
 have hw:=f0 _ (aI K s hK
  AX hp (bw (a4 s)))
 simp only[QC]at hw
 have tf:=Qu (Real.cy.mpr Gb)
  (b0 s)
 rw[R4,R9,Qf,PR]at tf
 linarith only[hw,tf]
lemma g0
  (K H s:au.{u})(hK:K.support⊆If s)(hH:H.support⊆If s)
  {r t:ℝ}(AX:r<t)
  (hp:ab (r:au.{u}) (t:au).af=t)
  (Gb:t-r≤1){d:au.{u}}
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w):
  ∀w∈ai (H-(RO s)),H-(RO s)+d<w:=by
 have tf:=Qu (Real.cy.mpr Gb)
  (b0 s)
 rw[R4,R9,Qf,PR]at tf
 intro w hw
 rcases gS H s hH hw with
  Ps | ⟨v,hv,n,hn⟩
 ·have hz:=f0 _ (aI K s hK
   AX hp (bw (a4 s)))
  simp only[QC]at hz
  linarith only[Ps,tf,hz]
 ·have hz:=f0 _ (aI K s hK
   AX hp (bj hv n))
  linarith only[hn,tf,hz]
lemma lG
  (K s:au.{u})(hK:K.support⊆If s){r t:ℝ}
  (dm:(r:au.{u})=aW (t:au.{u})){d:au.{u}}
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w):d<(RO s):=by
 have AX:r<t:=RY.mp (by rw[dm];exact c4 _)
 have hp:ab (r:au.{u}) (t:au).af=t:=by
  rw[dm]
  exact aZ _
 exact h9 K s hK AX hp
  (jn dm) f0
lemma i6
  (K H s:au.{u})(hK:K.support⊆If s)(hH:H.support⊆If s)
  {r t:ℝ}(dm:(r:au.{u})=aW (t:au.{u}))
  {d:au.{u}}
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w):
  ∀w∈ai (H-(RO s)),H-(RO s)+d<w:=by
 have AX:r<t:=RY.mp (by rw[dm];exact c4 _)
 have hp:ab (r:au.{u}) (t:au).af=t:=by
  rw[dm]
  exact aZ _
 exact g0 K H s hK hH AX hp
  (jn dm) f0
end au
namespace au
lemma jv(r:ℝ)(q:Do)
  (hl:(q.dK.toRat:ℝ)<r)(hu:r<(q.d3.toRat:ℝ)):
  ab (r:au.{u}) (q:au).af=(q:au):=by
 have hf:aj.da (r:aj.{u}) (q:aj):=by
  constructor
  ·intro z hz
   rw[Dyadic.b4 hz,←mk_le_mk,
    cL,cx]
   have h:=RY.mpr hl
   simpa only[R5]using h.not_ge
  ·intro z hz
   rw[Dyadic.bY hz,←mk_le_mk,
    cL,cx]
   have h:=RY.mpr hu
   simpa only[R5]using h.not_ge
 simpa only[cL,cx]using hf.bV
lemma j5(A B s:au.{u})
  (hA:A.support⊆If s)(hB:B.support⊆If s)
  (r t:ℝ)(q:Do)(hs:r+t=(q.toRat:ℝ))
  (hr:(r:au.{u}).af=RQ Co):
  aq ((A+(r:au)*(RO s))+(B+(t:au)*(RO s)))<
   aq (A+(r:au)*(RO s))+aq (B+(t:au)*(RO s)):=by
 have gW:0<(q.toRat:ℝ)-q.dK.toRat:=by
  rw[Dyadic.pR,Rat.cast_sub,Rat.cast_inv,Rat.cast_natCast]
  exact PC.mpr (sub_lt_self _ (inv_pos.mpr (by exact_mod_cast q.den_pos)))
 have Bz:((-r:ℝ):au.{u}).af=RQ Co:=by
  rwa[R3,ch]
 obtain⟨c,hc,MT⟩:=i2 Bz
  (show -r< -r+((q.toRat:ℝ)-q.dK.toRat)from QF _ gW)
 have Ny:-c<r:=by
  have hh:=RY.mp (al.mp hc).2
  linarith only[hh]
 have Hw:ab (r:au.{u}) ((-c:ℝ):au).af=
   ((-c:ℝ):au):=by
  have hh:=dE.mpr hc
  simp only[R3,PY]at hh
  simpa only[R3]using(ax.mp hh).1
 have BW:ab ((-c+t:ℝ):au.{u}) (q:au).af=
   (q:au):=by
  apply jv
  ·linarith only[MT,hs]
  ·have MQ:(q.toRat:ℝ)<q.d3.toRat:=by
    rw[Dyadic.tA,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast]
    exact QF _ (inv_pos.mpr (by exact_mod_cast q.den_pos))
   linarith only[Ny,hs,MQ]
 have Pt:(A+B).support⊆If s:=by
  intro v hv
  exact(eC hv).elim (fun h↦hA h) (fun h↦hB h)
 have GR:=bq (A+B) s Pt
  (show ab ((-c+t:ℝ):au.{u})
    (((q.toRat : ℝ) : au).af) = ((q.toRat : ℝ) : au) by
      simpa only[R5]using BW)
 have mh:(A+(r:au)*(RO s))+(B+(t:au)*(RO s))=
   A+B+((q.toRat:ℝ):au)*(RO s):=by
  rw[←hs,Real.e8]
  ring
 have I5:(A+((-c:ℝ):au)*(RO s))+(B+(t:au)*(RO s))=
   A+B+((-c+t:ℝ):au)*(RO s):=by
  rw[Real.e8]
  ring
 have BX:aq ((A+(r:au)*(RO s))+(B+(t:au)*(RO s)))≤
   aq ((A+((-c:ℝ):au)*(RO s))+(B+(t:au)*(RO s))):=by
  rw[mh,I5]
  have hb:=aE
   (A+B+((-c+t:ℝ):au)*(RO s))
   (A+B+((q.toRat:ℝ):au)*(RO s)).af
  rw[GR]at hb
  have hh:=a6 _ hb
  rwa[GR]at hh
 have I6:=bq A s hA Hw
 have Gc:A+((-c:ℝ):au)*(RO s)<A+(r:au)*(RO s):=by
  exact _root_.add_lt_add_right (Qx (RY.mpr Ny)
   (a4 s)) A
 exact(BX.trans (dS _ _)).trans_lt
  (P9 (ba
    (ax.mpr ⟨I6,Gc⟩)) AE)
lemma jw(A B s:au.{u})
  (hA:A.support⊆If s)(hB:B.support⊆If s)
  (r t:ℝ)(q:Do)(hs:r+t=(q.toRat:ℝ))
  (x1:aq ((A+(r:au)*(RO s))+(B+(t:au)*(RO s)))=
    aq (A+(r:au)*(RO s))+aq (B+(t:au)*(RO s))):
  (r:au.{u}).af<RQ Co:=by
 by_contra hn
 have hr:=PF (fA r) (PM hn)
 exact(j5 A B s hA hB r t q hs hr).ne x1
open Set
lemma lH(a d s:au.{u})
  (FR:a.support⊆H3 s)
  (I7:(a.coeff s:au.{u}).af<RQ Co)
  (na:ag (a+d) a=(RO (aq a)))
  (dA:∀j<a.af,
    ∃w∈ai a,j<w.af∧w≤a+d)
  (B0:∃w∈ai a,w≤a+d)(hd:d≤(RO s)):
  ∃H:au.{u},H.support⊆If s∧a=H-(RO s):=by
 have hK:(a.aF s).support⊆If s:=by
  simp only[dU]
  exact Ry
 have ha:=dI FR
 have hr:a.coeff s≠0:=by
  intro hr
  have he:a=a.aF s:=by
   simpa only[hr,Real.ca,zero_mul,PH]using ha
  have f0:=kd hK hd
  rw[←he]at f0
  obtain⟨w,hw,Ba⟩:=B0
  exact(f0 w hw).not_ge Ba
 have hL:=m5 na dA
 have hR:∀j<a.af,∃w∈ai a,j<w.af:=by
  intro j hj
  obtain⟨w,hw,MN,_⟩:=dA j hj
  exact⟨w,hw,MN⟩
 obtain sQ | Bz:=gY
  (a.aF s) s hK hr I7 (by simpa only[←ha]using hL)
    (by simpa only[←ha]using hR)
 ·have he:a=a.aF s+(RO s):=by
   simpa only[sQ,R9,PR]using ha
  have f0:=ke hK hd
  rw[←he]at f0
  obtain⟨w,hw,Ba⟩:=B0
  exact((f0 w hw).not_ge Ba).elim
 ·refine⟨a.aF s,hK, ?_⟩
  simpa only[Bz,R3,R9,neg_one_mul,
   P8]using ha
lemma fX
  (a b d K s:au.{u}){r t:ℝ}(q:Do)
  (hK:K.support⊆If s)
  (dm:(r:au.{u})=aW (t:au.{u}))
  (he:a+b=K+((q.toRat:ℝ):au)*(RO s))
  (x1:aq (a+b)=aq a+aq b)
  (na:ag (a+d) a=(RO (aq a)))
  (dA:∀j<a.af,
    ∃w∈ai a,j<w.af∧w≤a+d)
  (B0:∃w∈ai a,w≤a+d)
  (f0:∀w∈ai (K+(r:au)*(RO s)),
    K+(r:au)*(RO s)+d<w):False:=by
 have hd:=lG K s hK dm f0
 have mh:(a+b).support⊆H3 s:=by
  rw[he]
  exact ds K s hK _
 obtain⟨ha,hb⟩:=mI a b s mh x1
 have Pu:(a.aF s).support⊆If s:=by
  simp only[dU];exact Ry
 have Pv:(b.aF s).support⊆If s:=by
  simp only[dU];exact Ry
 have Pw:=dI ha
 have Px:=dI hb
 have Mm:K.coeff s=0:=dZ.mp (fun hs↦(Ql s) (hK hs))
 have hm:(((q.toRat:ℝ):au.{u})*(RO s)).aV=
   ah.single s (q.toRat:ℝ):=
  nW (ah.iM s (q.toRat:ℝ))
 have Py:(((q.toRat:ℝ):au.{u})*(RO s)).coeff s=(q.toRat:ℝ):=by
  rw[←cY,hm,ah.coeff_single]
  simp
 have Pz:a.coeff s+b.coeff s=(q.toRat:ℝ):=by
  have hc:=Lt (fun x:au.{u}↦x.coeff s) he
  simpa only[rG,Pi.add_apply,Mm,Py,PZ]using hc
 have I7:=jw
  (a.aF s) (b.aF s) s Pu Pv (a.coeff s) (b.coeff s) q Pz
    (by simpa only[←Pw,←Px]using x1)
 obtain⟨H,hH,JX⟩:=
  lH a d s ha I7 na dA B0 hd.le
 have En:=i6 K H s hK hH dm f0
 rw[←JX]at En
 obtain⟨w,hw,Ba⟩:=B0
 exact(En w hw).not_ge Ba
end au
namespace au
lemma mr(x:au.{u}){c:aa.{u}}
  (hc:c<x.af)(hR:∀y∈ai x,y.af<c):
  x=aL (ab x c) (x.af.val-c.val):=by
 have qR:=aA x hc.le
 have hz:ab x (ab x c).af=ab x c:=by
  rw[qR]
 apply((ig _ _ _).mpr ?_).symm
 constructor
 ·rw[qR,QO (RV.monotone hc.le),RZ]
 ·apply SS
  ·intro y hy
   apply gC hz hy
   ·rw[qR]
    exact(hR y hy).le
   ·exact ck (hR y hy) (al.mp hy).2
  ·exact ay hz
lemma p7(a b d:au.{u})(hd:0<d)
  (ih:∀x y:au.{u},x.af+y.af<a.af+b.af→
    ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
     ag (x+t) x*ag (y+t) y)
  {α β:aa.{u}}
  (hA:ag (a+d) a=(RO α))
  (hB:ag (b+d) b=(RO β))
  (pa:ag (a+d) a*ag (b+d) b<
    ag (a+b+d) (a+b)):False:=by
 obtain⟨c,hc,zn,hR,dA,hH,_,f0,_⟩:=
  gG a b d hd ih hA hB pa
 let z:=ab (a+b) c
 let ρ:=(a+b).af.val-c.val
 have qR:z.af=c:=aA (a+b) hc.le
 have vn:0<z.af:=by
  rw[qR]
  exact RV.lt_iff_lt.mp (by
   simpa only[aa.ia]using
    (QL.mpr (RA.mp zn).1))
 have q2:0<ρ:=Ordinal.lt_sub.mpr (by
  simpa only[PH]using RV.strictMono hc)
 have he:a+b=aL z ρ:=mr _ hc hR
 have zC:∀j<z.af,
   ∃w∈ai z,j<w.af∧w≤a+b+d:=by
  simpa only[qR]using dA
 obtain⟨K,s,r,t,hK,hr,hf,dm,hz,Gu,BX,DF,MG,I8,I9⟩:=
  j3 a b d z vn q2
   hA hB hH he zC f0
 obtain⟨q,_,_,x0⟩:=lD K s hK hr hf
 have Eo:a+b=K+((q.toRat:ℝ):au)*(RO s):=by
  rw[R5,←x0,←Gu,←hz,←he]
 have x1:aq (a+b)=aq a+aq b:=by
  simpa only[DF,MG]using BX
 have CV:∀w∈ai (K+(r:au)*(RO s)),
   K+(r:au)*(RO s)+d<w:=by
  simpa only[←hz]using f0
 rcases gy a b d hd ih pa with
  ⟨_,_,_,Gd⟩ | ⟨_,_,_,Ge⟩
 ·have Gr:=dB (a+d) a Gd
  obtain⟨w,hw,Ba,_⟩:=Gd 0
   (Qy.trans_le (br _ _))
  exact fX a b d K s q hK dm Eo x1
   I8 Gr ⟨w,hw,Ba⟩ CV
 ·have B8:=dB (b+d) b Ge
  obtain⟨w,hw,Ba,_⟩:=Ge 0
   (Qy.trans_le (br _ _))
  exact fX b a d K s q hK dm
   (by simpa only[Fg]using Eo) (by simpa only[Fg]using x1)
   I9 B8 ⟨w,hw,Ba⟩ CV
lemma m6 (a b d : au.{u}) (hd : 0 < d) :
  ag (a+b+d) (a+b)≤
   ag (a+d) a*ag (b+d) b:=by
 have B7:∀μ:aa.{u},∀a b:au.{u},a.af+b.af=μ→
   ∀d:au.{u},0<d→ag (a+b+d) (a+b)≤
    ag (a+d) a*ag (b+d) b:=by
  intro μ
  induction μ using aa.lt_wf.induction with
  | h μ ih=>
   intro a b hab d hd
   have Ln:∀x y:au.{u},x.af+y.af<a.af+b.af→
          ∀t:au.{u},0<t→ag (x+y+t) (x+y)≤
           ag (x+t) x*ag (y+t) y:=by
    intro x y nf
    exact ih _ (by simpa only[hab]using nf) x y rfl
   by_contra hn
   obtain⟨d',α,β,Dp,_,_,hA,hB,pa⟩:=
    gF a b d hd Ln
          (PQ hn)
   exact p7 a b d' Dp Ln hA hB pa
 exact B7 _ a b rfl d hd
lemma uf(a b A B:au.{u})(ha:a≤A)(hb:b≤B):
  ag (min (A+b) (a+B)) (a+b)≤
   ag A a*ag B b:=
 (bc a b).mp
   (fun d hd↦m6 a b d hd) A B ha hb
end au
section
open Ordinal
namespace Br
abbrev lA (t:rq.{u}×rq.{u}):rq.{u}:=ω^t.1*t.2
lemma Gf(l:List (rq.{u}×rq.{u}))(s:rq.{u}):
  l.foldl (fun a t=>a+(ω:rq.{u})^t.1*t.2) s=s+(l.map lA).sum:=by
 induction l generalizing s with
 | nil=>simp
 | cons t l ih=>rw[List.foldl_cons,ih,List.map_cons,List.sum_cons,PG]
lemma Ja{e:rq.{u}}(l:List (rq.{u}×rq.{u}))
  (h:∀t∈l,t.1≤e∧t.2<ω):(l.map lA).sum<ω^(e+1):=by
 induction l with
 | nil=>exact opow_pos _ omega0_pos
 | cons t l ih=>
  rw[List.map_cons,List.sum_cons]
  refine isPrincipal_add_omega0_opow _ ?_ (ih fun t ht=>h t (List.mem_cons_of_mem _ ht))
  obtain⟨h₁,h₂⟩:=h t List.mem_cons_self
  refine(Ru h₂ (opow_pos _ omega0_pos)).trans_le ?_
  rw[←opow_succ]
  exact opow_le_opow_right omega0_pos (Order.succ_le_succ h₁)
lemma Gg(l:List (rq.{u}×rq.{u}))(h:l.Pairwise fun a b=>b.1≤a.1)
  (hc:∀t∈l,t.2<ω):
  RQ (l.map lA).sum=(l.map fun t=>RQ (lA t)).sum:=by
 induction l with
 | nil=>simp
 | cons t l ih=>
  rw[List.pairwise_cons]at h
  obtain⟨n,hn⟩:=Q5.1 (hc t List.mem_cons_self)
  rw[List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
   ←ih h.2 fun t ht=>hc t (List.mem_cons_of_mem _ ht),lA,hn,
   aa.ks
    (Ja l fun s hs=>⟨h.1 s hs,hc s (List.mem_cons_of_mem _ hs)⟩),
   aa.bZ]
lemma sm(l:List (rq.{u}×rq.{u}))(hc:∀t∈l,t.2<ω):
  RQ (OMA.S_opg_length_of_surreal_product.fromCantorTerms l)=
   (l.map fun t=>RQ (lA t)).sum:=by
 rw[OMA.S_opg_length_of_surreal_product.fromCantorTerms,Gf,PZ,
  Gg _ _ fun t ht=>hc t ((List.mergeSort_perm l _).mem_iff.1 ht)]
 ·exact((List.mergeSort_perm l _).map _).sum_eq
 ·have h:=List.pairwise_mergeSort (le:=fun a b:rq.{u}×rq.{u}=>
   decide (b.1≤a.1)) (by intro a b c;simpa using fun h₁ h₂=>h₂.trans h₁)
   (by intro a b;simpa using le_total _ _) l
  simpa using h
lemma B4(a:rq.{u}):
  ((CNF ω a).map fun t=>RQ (lA t)).sum=RQ a:=by
 rw[←Gg _ _ fun t ht=>CNF.snd_lt QS ht]
 ·congr 1
  conv_rhs=>rw[←CNF.foldr ω a]
  rw[List.sum_eq_foldr,List.foldr_map]
 ·exact(List.pairwise_map.1 (CNF.sortedGT ω a).pairwise).imp le_of_lt
lemma Bb(a b:rq.{u}):
  RQ (OMA.S_opg_length_of_surreal_product.naturalSum a b)=
   RQ a+RQ b:=by
 rw[OMA.S_opg_length_of_surreal_product.naturalSum,sm,List.map_append,
  List.sum_append,B4,B4]
 intro t ht
 rcases List.mem_append.1 ht with h | h<;>exact CNF.snd_lt QS h
lemma sS(a b:rq.{u}):
  RQ (OMA.S_opg_length_of_surreal_product.naturalProduct a b)=
   RQ a*RQ b:=by
 have hs {a:rq.{u}}:∀t∈CNF ω a,t.2<ω:=fun t ht=>CNF.snd_lt QS ht
 rw[OMA.S_opg_length_of_surreal_product.naturalProduct,sm]
 ·conv_rhs=>rw[←B4 a,←B4 b]
  generalize ha:CNF ω a=l at*
  generalize hb:CNF ω b=m at*
  have hl:∀t∈l,t.2<ω:=ha▸hs
  have hm:∀t∈m,t.2<ω:=hb▸hs
  clear ha hb
  induction l with
  | nil=>simp
  | cons s l ih=>
   rw[List.flatMap_cons,List.map_append,List.sum_append,
    ih fun t ht=>hl t (List.mem_cons_of_mem _ ht),List.map_cons,List.sum_cons,P7]
   congr 1
   rw[List.map_map,←List.sum_map_mul_left]
   congr 1
   refine List.map_congr_left fun t ht=> ?_
   obtain⟨m,hm⟩:=Q5.1 (hm t ht)
   obtain⟨n,hn⟩:=Q5.1 (hl s List.mem_cons_self)
   simp only[Ro,lA,hm,hn]
   rw[←natCast_mul,aa.bZ,Bb,aa.eS,
    aa.bZ,aa.bZ,Nat.cast_mul]
   ring
 ·intro t ht
  obtain⟨s,y9,ht⟩:=List.mem_flatMap.1 ht
  obtain⟨t,vg,rfl⟩:=List.mem_map.1 ht
  exact isPrincipal_mul_omega0 (hs s y9) (hs t vg)
end Br
end
section
open Ordinal
namespace Br
def S(w:rq.{u}→ rq.{u}):rq.{u}→ rq.{u}:=
 lt_wf.fix fun o s=>⨆i:IR o,s i i.2+w i
def T (w:rq.{u}→ rq.{u})(o:rq.{u}):rq.{u}:=
 typeLT (Σₗ i:o.ToType,(w i.toOrd.1).ToType)
lemma z4{I:Type u}[L1 I][We I](j:I)(h:∀i,i=j)
  (W:I→ rq.{u}):typeLT (Σₗ i,(W i).ToType)=W j:=by
 let:Unique I:=⟨⟨j⟩,h⟩
 let e:(W j).ToType≃o (Σₗ i,(W i).ToType):=
  { toEquiv := (Equiv.uniqueSigma (fun i ↦ (W i).ToType)).symm.trans GE
    map_rel_iff':=by
     intro a b
     change Sigma.Lex ((· <·):I→I→Prop)
      (fun(i:I) (a b:(W i).ToType)↦a≤b)
      ⟨default,a⟩ ⟨default,b⟩↔a≤b
     simp[Si]}
 exact e.toRelIsoLT.ordinalType_congr.symm.trans (PJ _)
def Gh{o:rq.{u}}(j:o.ToType):IR j≃o (j.toOrd.1).ToType where
 toFun i:=AP ⟨i.1.toOrd.1,AP.symm.strictMono i.2⟩
 invFun i:=⟨AP ⟨i.toOrd.1,(CO.1 i.toOrd.2).trans j.toOrd.2⟩,by
  refine(OrderIso.lt_symm_apply (e:=AP)).1 ?_
  exact i.toOrd.2⟩
 left_inv i:=by simp
 right_inv i:=by simp
 map_rel_iff':=by
  intro a b
  exact AP.le_iff_le.trans (AP.symm.le_iff_le (x:=a.1) (y:=b.1))
lemma Gi(w:rq.{u}→ rq.{u}){o:rq.{u}}(j:o.ToType):
  typeLT (Σₗ i:IR j,(w i.1.toOrd.1).ToType)=T w j.toOrd.1:=
 kC _ _ (Gh j) fun i=>by
  rw[PJ,PJ]
  have h:((Gh j) i).toOrd=⟨i.1.toOrd.1,ToType.mk.symm.strictMono i.2⟩:=
   AP.symm_apply_apply _
  rw[h]
lemma Gj(w:rq.{u}→ rq.{u})(o:rq.{u}):
  T w (Order.succ o)=T w o+w o:=by
 let j:(Order.succ o).ToType:=AP ⟨o,Order.lt_succ o⟩
 have hj:j.toOrd.1=o:=by simp[j]
 rw[T,jr _ j,Gi,hj]
 congr 1
 rw[z4 ⟨j,Set.mem_Ici.2 AE⟩ _ fun i:H3 j=>w i.1.toOrd.1,hj]
 rintro⟨i,hi⟩
 refine Subtype.ext (PF ?_ hi)
 rw[←AP.symm.le_iff_le]
 change i.toOrd.1≤j.toOrd.1
 rw[hj]
 exact Order.lt_succ_iff.1 i.toOrd.2
lemma Jb(w:rq.{u}→ rq.{u}):Monotone (T w):=by
 intro a b h
 rcases h.eq_or_lt with rfl | h
 ·rfl
 let j:b.ToType:=AP ⟨a,h⟩
 have hj:j.toOrd.1=a:=by simp[j]
 conv_lhs=>rw[←hj,←Gi]
 exact pH (fun i:b.ToType=>(w i.toOrd.1).ToType) _
lemma MU (w : rq.{u} → rq.{u}) (o : rq.{u}) : S w o = T w o := by
 induction o using WellFoundedLT.induction with
 | ind o ih=>
  have h:S w o=⨆i:IR o,T w i+w i:=by
   rw[S,lt_wf.fix_eq]
   exact iSup_congr fun i=>Lt (· +w i) (ih i i.2)
  rw[h]
  apply PF
  ·refine Ordinal.iSup_le fun i=> ?_
   rw[←Gj]
   exact Jb w (Order.succ_le_of_lt i.2)
  ·have hs (i:rq.{u}) (hi:i<o):T w (Order.succ i)≤⨆i:IR o,T w i+w i:=by
    rw[Gj]
    exact le_ciSup (f:=fun i:IR o=>T w i+w i) Rn ⟨i,hi⟩
   rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨a,rfl⟩ | hl
   ·have:IsEmpty (Σₗ i:(0:rq.{u}).ToType,(w i.toOrd.1).ToType):=
          ⟨fun z↦isEmptyElim (AC z).1⟩
    rw[T,RB]
    exact zero_le
   ·exact hs a (Order.lt_succ a)
   ·refine jm _ _ fun i=> ?_
    have hi:i.toOrd.1<o:=i.toOrd.2
    refine⟨AP ⟨_,hl.succ_lt hi⟩, ?_, ?_⟩
    ·rw[←AP.symm.lt_iff_lt,PI]
     exact Order.lt_succ i.toOrd.1
    ·rw[Gi]
     simpa using hs _ hi
lemma w8{I:Type u}[L1 I][We I](P:I→Prop)
  [DecidablePred P](W:I→ rq.{u}):
  typeLT (Σₗ i:{i//P i},(W i.1).ToType)=
   typeLT (Σₗ i,(if P i then W i else 0).ToType):=by
 have hc (i:I) (a:(if P i then W i else 0).ToType):P i:=by
  by_contra h
  rw[if_neg h]at a
  exact isEmptyElim a
 let c (i:I) (h:P i):(if P i then W i else 0).ToType≃o (W i).ToType:=
  RI (Classical.choice (type_eq.1 (by rw[PJ,PJ,if_pos h])))
 apply PF
 ·let g:(Σₗ i:{i//P i},(W i.1).ToType)→(Σₗ i,(if P i then W i else 0).ToType):=
   fun z=>GE ⟨(AC z).1.1,(c _ (AC z).1.2).symm (AC z).2⟩
  have hg:St g:=by
   rintro⟨i,a⟩ ⟨j,b⟩ h
   cases h with
   | left a b h=>exact Sg _ _ h
   | right a b h=>exact Sa _ _ ((c _ i.2).symm.strictMono h)
  exact(Re g hg).ordinal_type_le
 ·let g:(Σₗ i,(if P i then W i else 0).ToType)→(Σₗ i:{i//P i},(W i.1).ToType):=
   fun z=>GE ⟨⟨(AC z).1,hc _ (AC z).2⟩,c _ (hc _ (AC z).2) (AC z).2⟩
  have hg:St g:=by
   rintro⟨i,a⟩ ⟨j,b⟩ h
   cases h with
   | left a b h=>exact Sg _ _ h
   | right a b h=>exact Sa _ _ ((c _ (hc _ a)).strictMono h)
  exact(Re g hg).ordinal_type_le
open scoped Classical in
lemma AS(P:rq.{u}→Prop)[hP:DecidablePred P](w:rq.{u}→ rq.{u})(o:rq.{u}):
  S (fun i=>if P i then w i else 0) o=
   typeLT (Σₗ i:{i:o.ToType//P i.toOrd.1},(w i.1.toOrd.1).ToType):=by
 obtain rfl:hP=fun _=>Classical.propDecidable _:=Subsingleton.elim _ _
 rw[MU,T]
 exact(w8 (fun i:o.ToType=>P i.toOrd.1) fun i=>w i.toOrd.1).symm
open scoped Classical in
lemma Hb(P:rq.{u}→Prop)[DecidablePred P](o:rq.{u}):
  S (fun i=>if P i then 1 else 0) o=typeLT {i:o.ToType//P i.toOrd.1}:=by
 rw[AS P (fun _=>1)]
 have:=t5 {i:o.ToType//P i.toOrd.1} (1:rq.{u}).ToType
 rwa[PJ,PR]at this
end Br
end
namespace Br
open au
open OMA.S_opg_length_of_surreal_product (digit Less add mul negate simplest IsPrefix Between Left Right)
abbrev Z:=OMA.S_opg_length_of_surreal_product.Surreal
lemma tj{s:Z.{u}}{i:rq.{u}}(h:i<s.len):digit s i≠0:=by
 rw[digit,Qe h]
 split_ifs<;>decide
lemma jQ{s:Z.{u}}{i:rq.{u}}(h:s.len≤ i):digit s i=0:=by
 rw[digit,Qr h.not_gt]
lemma zo{s t:Z.{u}}(h:∀i,digit s i=digit t i):s=t:=by
 have hl:s.len=t.len:=by
  apply PF<;>by_contra! hc
  ·exact tj hc ((h _).trans (jQ AE))
  ·exact tj hc ((h _).symm.trans (jQ AE))
 obtain⟨a,f⟩:=s
 obtain⟨b,g⟩:=t
 obtain rfl:a=b:=hl
 congr 1
 ext ⟨i,hi⟩
 have:=h i
 simp only[digit,Qe hi]at this
 cases hf:f ⟨i,hi⟩<;>cases hg:g ⟨i,hi⟩<;>simp[hf,hg]at this⊢
lemma sT (s:Z.{u}):¬Less s s:=fun⟨_,_,h⟩=>Ql _ h
lemma u9{s t r:Z.{u}}(h:Less s t)(h':Less t r):Less s r:=by
 obtain⟨i,hi,uK⟩:=h
 obtain⟨j,hj,zT⟩:=h'
 rcases Qd i j with hij | rfl | hij
 ·exact⟨i,fun k hk=>(hi k hk).trans (hj k (hk.trans hij)),uK.trans_eq (hj i hij)⟩
 ·exact⟨i,fun k hk=>(hi k hk).trans (hj k hk),uK.trans zT⟩
 ·exact⟨j,fun k hk=>(hi k (hk.trans hij)).trans (hj k hk),(hi j hij).trans_lt zT⟩
def mg(x:au.{u}):Z.{u}:=
 ⟨x.af.val,by
   classical exact fun i=>decide (ab x (RQ i.1)<x)⟩
open scoped Classical in
lemma m7(x:au.{u})(i:rq.{u}):digit (mg x) i=
  if ab x (RQ i)<x then 1
  else if x<ab x (RQ i)then -1 else 0:=by
 by_cases h:i<x.af.val
 ·have hi:RQ i<x.af:=h
  have oI:ab x (RQ i)≠x:=fun he=>by
   have:=aA x hi.le
   rw[he]at this
   exact hi.ne' this
  rw[digit,Qe (show i<(mg x).len from h)]
  simp only[mg,decide_eq_true_eq]
  split_ifs with h₁ h₂
  ·rfl
  ·rfl
  ·exact(h₂ (oI.lt_or_gt.resolve_left h₁)).elim
 ·have hi:x.af≤RQ i:=Qk.1 h
  rw[bg x hi,jQ (Qk.1 h)]
  simp
lemma AT{x y:au.{u}}{a:aa.{u}}
  (h:∀z:au.{u},z.af<a→(z<x↔z<y)∧(x<z↔y<z)):
  ab x a=ab y a:=by
 have h₁:{z | z.af<a∧z<x}={z | z.af<a∧z<y}:=
  Set.ext fun z=>and_congr_right fun hz=>(h z hz).1
 have h₂:{z | z.af<a∧x<z}={z | z.af<a∧y<z}:=
  Set.ext fun z=>and_congr_right fun hz=>(h z hz).2
 simp only[fk,h₁,h₂]
lemma vr{x y:au.{u}}{a:aa.{u}}
  (h:∀z:au.{u},z.af<a→(z<x↔z<y)∧(x<z↔y<z))
  {i:rq.{u}}(hi:RQ i<a):digit (mg x) i=digit (mg y) i:=by
 have hb:=(bF y (RQ i)).trans_lt hi
 rw[m7,m7,AT fun z hz=>h z (hz.trans hi)]
 simp only[(h _ hb).1,(h _ hb).2]
lemma kJ{x y:au.{u}}(h:x<y):Less (mg x) (mg y):=by
 obtain⟨c,hc,hm⟩:=(InvImage.wf au.af Rk).has_min
  (Set.Icc x y) ⟨x,AE,h.le⟩
 have hx (z:au.{u}) (hz:z.af<c.af):(z<x↔z<c)∧(x<z↔c<z):=
  ⟨⟨fun h' => h'.trans_le hc.1, fun h' => by
    by_contra! hh
    exact hm z ⟨hh,h'.le.trans hc.2⟩ hz⟩,⟨fun h'=>by
    by_contra! hh
    exact hm z ⟨h'.le,hh.trans hc.2⟩ hz,fun h'=>hc.1.trans_lt h'⟩⟩
 have hy (z:au.{u}) (hz:z.af<c.af):(z<y↔z<c)∧(y<z↔c<z):=
  ⟨⟨fun h' => by
    by_contra! hh
    exact hm z ⟨hc.1.trans hh,h'.le⟩ hz,fun h'=>h'.trans_le hc.2⟩,⟨fun h'=>hc.2.trans_lt h',
    fun h'=>by
    by_contra! hh
    exact hm z ⟨hc.1.trans h'.le,hh⟩ hz⟩⟩
 refine⟨c.af.val,fun j hj=> ?_, ?_⟩
 ·exact(vr hx hj).trans (vr hy hj).symm
 ·rw[m7,m7,RZ,AT hx,AT hy,a1,
   if_neg hc.1.not_gt,if_neg hc.2.not_gt]
  split_ifs with h₁ h₂ h₂
  ·decide
  ·decide
  ·decide
  ·exact(h.not_ge ((Qk.1 h₂).trans (Qk.1 h₁))).elim
lemma ip{x y:au.{u}}:Less (mg x) (mg y)↔x<y:=by
 refine⟨fun h=> ?_,kJ⟩
 rcases Qd x y with h' | rfl | h'
 ·exact h'
 ·exact(sT _ h).elim
 ·exact(sT _ (u9 h (kJ h'))).elim
lemma tk:Rp mg.{u}:=by
 intro x y h
 rcases Qd x y with h' | h' | h'
 ·exact(sT _ (h▸kJ h')).elim
 ·exact h'
 ·exact(sT _ (h▸kJ h')).elim
lemma rD(x:au.{u})(a:aa.{u})(j:rq.{u}):
  digit (mg (ab x a)) j=if RQ j<a then digit (mg x) j else 0:=by
 split_ifs with hj
 ·rcases le_total a x.af with ha | ha
  ·have hb:=(bF x (RQ j)).trans_lt hj
   rw[m7,m7,aH x hj.le ha]
   simp only[cD ha hb,cE ha hb]
  ·rw[bg x ha]
 ·exact jQ ((bF x a).trans (Qk.1 hj))
lemma gV:Function.Surjective mg.{u}:=by
 intro s
 let a:=RQ s.len
 have:Sm.{u} {x:au.{u} | x.af<a∧Less (mg x) s}:=
  QH (s:={x:au.{u} | x.af<a}) fun _ h=>And.left h
 have:Sm.{u} {x:au.{u} | x.af<a∧Less s (mg x)}:=
  QH (s:={x:au.{u} | x.af<a}) fun _ h=>And.left h
 have H:∀x∈{x:au.{u} | x.af<a∧Less (mg x) s},
   ∀y∈{x:au.{u} | x.af<a∧Less s (mg x)},x<y:=
  fun x hx y hy=>ip.1 (u9 hx.2 hy.2)
 let c:=(RP (RR {x:au.{u} | x.af<a∧Less (mg x) s} {x:au.{u} | x.af<a∧Less s (mg x)}) H)
 have hl {x:au.{u}} (h:x.af<a) (h':Less (mg x) s):x<c:=
  bC (H:=H) ⟨h,h'⟩
 have hr {x:au.{u}} (h:x.af<a) (h':Less s (mg x)):c<x:=
  bn (H:=H) ⟨h,h'⟩
 have hc:c.af≤a:=by
  refine(cq (z:=ab c a) ?_ ?_).trans
   (bF c a)
  ·exact fun x hx=>eh hx.1 (hl hx.1 hx.2)
  ·exact fun x hx=>ck hx.1 (hr hx.1 hx.2)
 refine⟨c,zo fun i=> ?_⟩
 induction i using WellFoundedLT.induction with
 | ind i ih=>
  by_cases hi:i<s.len
  ·have hb:(ab c (RQ i)).af≤RQ i:=
    bF _ _
   have um:(ab c (RQ i)).af<a:=hb.trans_lt hi
   have he (j:rq.{u}) (hj:j< i):
     digit (mg (ab c (RQ i))) j=digit s j:=by
    rw[rD,if_pos (show RQ j<RQ i from hj),ih j hj]
   have h0:digit (mg (ab c (RQ i))) i=0:=jQ hb
   by_cases hs:s.signs ⟨i,hi⟩
   ·have h1:digit s i=1:=by rw[digit,Qe hi,if_pos hs]
    rw[m7,if_pos (hl um ⟨i,he,by rw[h0,h1];decide⟩),h1]
   ·have h1:digit s i=-1:=by rw[digit,Qe hi,if_neg hs]
    have:=hr um ⟨i,fun j hj=>(he j hj).symm,by rw[h0,h1];decide⟩
    rw[m7,if_neg this.not_gt,if_pos this,h1]
  ·rw[jQ (Qk.1 hi),jQ (hc.trans (Qk.1 hi))]
lemma yW{x w:au.{u}}:
  IsPrefix (mg w) (mg x)↔w.af<x.af∧ab x w.af=w:=by
 refine and_congr_right fun h=>⟨fun h'=>tk (zo fun i=> ?_),fun h' i hi=> ?_⟩
 ·rw[rD]
  split_ifs with hi
  ·exact(h' i hi).symm
  ·exact(jQ (Qk.1 hi)).symm
 ·conv_lhs=>rw[←h',rD,if_pos (show RQ i<w.af from hi)]
lemma yX{x:au.{u}}{t:Z.{u}}:
  IsPrefix t (mg x)∧Less t (mg x)↔∃a∈av x,t=mg a:=by
 obtain⟨w,rfl⟩:=gV t
 rw[yW,ip]
 constructor
 ·rintro⟨⟨h,h'⟩,MV⟩
  exact⟨w,ax.2 ⟨h',MV⟩,rfl⟩
 ·rintro⟨a,ha,h⟩
  obtain rfl:=tk h
  exact⟨⟨aD ha,(ax.1 ha).1⟩,
   (ax.1 ha).2⟩
lemma wJ{x:au.{u}}{t:Z.{u}}:
  IsPrefix t (mg x)∧Less (mg x) t↔∃a∈ai x,t=mg a:=by
 obtain⟨w,rfl⟩:=gV t
 rw[yW,ip]
 constructor
 ·rintro⟨⟨h,h'⟩,MV⟩
  exact⟨w,al.2 ⟨h',MV⟩,rfl⟩
 ·rintro⟨a,ha,h⟩
  obtain rfl:=tk h
  exact⟨⟨ar ha,(al.1 ha).1⟩,
   (al.1 ha).2⟩
lemma CW{L R:Se Z.{u}}{z:au.{u}}(hz:Between L R (mg z))
  (hm:∀w:au.{u},Between L R (mg w)→z.af≤w.af):
  simplest L R=mg z:=by
 have h:∃x,Between L R x∧∀y,Between L R y→x.len≤y.len:=by
  refine⟨mg z,hz,fun y hy=> ?_⟩
  obtain⟨w,rfl⟩:=gV y
  exact hm w hy
 have hs:simplest L R=Rh h:=by
  rw[simplest]
  exact Qe h
 obtain⟨w,hw⟩:=gV (simplest L R)
 have h1:Between L R (mg w):=by
  rw[hw,hs]
  exact(Q6 h).1
 have h2:w.af=z.af:=by
  refine PF ?_ (hm w h1)
  have:=(Q6 h).2 (mg z) hz
  rwa[←hs,←hw]at this
 rw[←hw]
 have G0 {x y:au.{u}} (hx:Between L R (mg x)) (hy:Between L R (mg y))
   (hb:x.af=z.af) (um:y.af=z.af):¬x<y:=fun nf=>by
  have sO:=c2 hb um nf
  refine(hm _ ⟨fun l hl=> ?_,fun r hr=> ?_⟩).not_gt sO
  ·exact u9 (hx.1 l hl) (kJ (bC (QA x)))
  ·exact u9 (kJ (bn (QA y))) (hy.2 r hr)
 rcases Qd w z with h' | h' | h'
 ·exact(G0 h1 hz h2 rfl h').elim
 ·rw[h']
 ·exact(G0 hz h1 rfl h2 h').elim
lemma q3{x w:au.{u}}(hL:∀z∈av x,z<w)
  (hR:∀z∈ai x,w<z):x.af≤w.af:=by
 conv_lhs=>rw[←aX x]
 exact cq hL hR
lemma yY(x y:au.{u}):add (mg x) (mg y)=mg (x+y):=by
 have hl (a) (ha:a∈av x):add (mg a) (mg y)=mg (a+y):=yY a y
 have Ar (b) (hb:b∈av y):add (mg x) (mg b)=mg (x+b):=yY x b
 have hr (a) (ha:a∈ai x):add (mg a) (mg y)=mg (a+y):=yY a y
 have uM (b) (hb:b∈ai y):add (mg x) (mg b)=mg (x+b):=yY x b
 rw[add]
 refine CW ⟨?_, ?_⟩ fun w hw=>q3 (fun z hz=> ?_) fun z hz=> ?_
 ·rintro l (⟨⟨a,h⟩,rfl⟩ | ⟨⟨b,h⟩,rfl⟩)
  ·obtain⟨a,ha,rfl⟩:=yX.1 h
   rw[hl a ha,ip]
   exact Q9 (ax.1 ha).2 y
  ·obtain⟨b,hb,rfl⟩:=yX.1 h
   rw[Ar b hb,ip]
   exact PW (ax.1 hb).2 x
 ·rintro l (⟨⟨a,h⟩,rfl⟩ | ⟨⟨b,h⟩,rfl⟩)
  ·obtain⟨a,ha,rfl⟩:=wJ.1 h
   rw[hr a ha,ip]
   exact Q9 (al.1 ha).2 y
  ·obtain⟨b,hb,rfl⟩:=wJ.1 h
   rw[uM b hb,ip]
   exact PW (al.1 hb).2 x
 ·rcases eE hz with⟨a,ha,h⟩ | ⟨b,hb,h⟩
  ·refine h.trans_lt (ip.1 ?_)
   rw[←hl a ha]
   exact hw.1 _ (PP ⟨⟨mg a,yX.2 ⟨a,ha,rfl⟩⟩,rfl⟩)
  ·refine h.trans_lt (ip.1 ?_)
   rw[←Ar b hb]
   exact hw.1 _ (PX ⟨⟨mg b,yX.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
 ·rcases bT hz with⟨a,ha,h⟩ | ⟨b,hb,h⟩
  ·refine(ip.1 ?_).trans_le h
   rw[←hr a ha]
   exact hw.2 _ (PP ⟨⟨mg a,wJ.2 ⟨a,ha,rfl⟩⟩,rfl⟩)
  ·refine(ip.1 ?_).trans_le h
   rw[←uM b hb]
   exact hw.2 _ (PX ⟨⟨mg b,wJ.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
termination_by (x.af,y.af)
decreasing_by
 ·exact PL _ _ (aD ha)
 ·exact P5 _ (aD hb)
 ·exact PL _ _ (ar ha)
 ·exact P5 _ (ar hb)
end Br
section
open OMA.S_opg_length_of_surreal_product (naturalProduct Less digit)
open au
open scoped Classical
namespace Br
def p(x:Z.{u}):rq.{u}→ rq.{u}:=S fun i=>if digit x i=1 then 1 else 0
def Jc(x:Z.{u})(i:rq.{u}):Z.{u}:=⟨i,fun j=>decide (digit x j=1)⟩
def L(R:Z.{u}→Prop)(x:Z.{u})(k:rq.{u}):rq.{u}:=
 1+S (fun i=>if digit x i=1∨R (Jc x i)then Co^(p x i+1)else 0) x.len+
  Co^p x x.len*(k-1)
lemma xp{x:au.{u}}{i:rq.{u}}:
  digit (mg x) i=1↔ab x (RQ i)<x:=by
 rw[m7]
 split_ifs<;>simp_all
lemma Hc{x:au.{u}}{i:rq.{u}}(hi:i≤x.af.val):
  Jc (mg x) i=mg (ab x (RQ i)):=by
 apply zo
 intro j
 rw[rD]
 by_cases h:j< i
 ·rw[if_pos (show RQ j<RQ i from h),digit,Qe (show j<(Jc (mg x) i).len from h)]
  have h':j<(mg x).len:=h.trans_le hi
  have:=tj h'
  simp only[Jc,decide_eq_true_eq]
  split_ifs with h₁
  ·exact h₁.symm
  ·rw[digit,Qe h']at h₁⊢
   split_ifs at h₁⊢
   ·exact(h₁ rfl).elim
   ·rfl
 ·rw[if_neg (show¬RQ j<RQ i from h),jQ (PM h)]
lemma H5{x:au.{u}}{i:rq.{u}}(hi:i≤x.af.val):
  p (mg x) i=(aq (ab x (RQ i))).val:=by
 rw[eA x (show RQ i≤x.af from hi),p,
  Hb (fun i=>digit (mg x) i=1)]
 exact(OrderIso.setCongr {j:i.ToType | digit (mg x) j.toOrd.1=1}
  {j:i.ToType | ab x (RQ j.toOrd.1)<x}
  (Set.ext fun j=>xp)).toRelIsoLT.ordinalType_congr
lemma ET (x:au.{u}):p (mg x) (mg x).len=(aq x).val:=by
 have:=H5 (x:=x) (i:=x.af.val) AE
 rwa[RZ,a1]at this
lemma Gk{C x:au.{u}}{R:Z.{u}→Prop}(hR:∀w,R (mg w)↔w≤C)(k:rq.{u}):
  L R (mg x) k=
   (ag C x).val+((RO (aq x))).val*(k-1):=by
 rw[L,ET,aa.mD,dr,bL,
  AS (fun i=>digit (mg x) i=1∨R (Jc (mg x) i))]
 congr 2
 have he (i:x.af.val.ToType):(digit (mg x) i.toOrd.1=1∨R (Jc (mg x) i.toOrd.1))↔
   (ab x (RQ i.toOrd.1)<x∨
     ab x (RQ i.toOrd.1)≤C):=by
  rw[xp,Hc (le_of_lt i.toOrd.2),hR]
 rw[R0]
 congr 1
 refine Ordinal.kC _ _ (OrderIso.setCongr _ _ (Set.ext he)) fun i=> ?_
 rw[PJ,PJ,H5 (le_of_lt i.1.toOrd.2),aa.mD,
  R0,aa.f1]
 rfl
end Br
end
section
open OMA.S_opg_length_of_surreal_product (naturalProduct Less digit add)
open au
open scoped Classical
namespace Br
lemma nT (n:ℕ):
  (((n+1:ℕ):rq.{u})-1)=(n:rq):=by
 simpa only[Qj,Nat.add_sub_cancel]using(Ordinal.natCast_sub (n+1) 1).symm
lemma pd:Co-(1:rq.{u})=Co:=by
 calc
  _=(1+Co)-1:=by simp
  _=_:=Ordinal.add_sub_cancel 1 _
lemma wC{k:rq.{u}}(h:1≤k)(h':k<Co):
  ∃n:ℕ,k=((n+1:ℕ):rq.{u}):=by
 obtain⟨n,rfl⟩:=Q5.1 h'
 cases n with
 | zero=>exact(not_lt_of_ge h (by simp)).elim
 | succ n=>exact⟨n,rfl⟩
lemma EU(a b A B:au.{u})(hA:a≤A)(hB:b≤B)(k m:rq.{u})
  (hk:1≤k)(Ip:k≤Co)(hm:1≤ m)(MW:m≤Co):
  RQ ((ag (min (A+b) (a+B)) (a+b)).val+
    ((RO (aq (a+b)))).val*(min Co (naturalProduct k m)-1))≤
   RQ ((ag A a).val+((RO (aq a))).val*(k-1))*
    RQ ((ag B b).val+((RO (aq b))).val*(m-1)):=by
 have H6:=uf a b A B hA hB
 have hP:=b5 A a
 have hQ:=b5 B b
 have Nz:=sB a b
 by_cases FY:k=Co∨m=Co
 ·have Bw:Co≤k-1∨Co≤ m-1:=by
   rcases FY with rfl | rfl
   ·left;rw[pd]
   ·right;rw[pd]
  apply QI _ (aa.sA hP hQ H6 Nz _ _ Bw)
  apply RQ.monotone
  apply L2 AE
  apply QP
  exact(Ordinal.sub_le_self _ _).trans (min_le_left _ _)
 ·obtain⟨m',rfl⟩:=wC hk (Ip.lt_of_ne fun h=>FY (PP h))
  obtain⟨n,rfl⟩:=wC hm (MW.lt_of_ne fun h=>FY (PX h))
  rw[nT,nT]
  apply QI _ (aa.rC hP hQ H6 Nz m' n)
  apply RQ.monotone
  apply L2 AE
  apply QP
  apply Ordinal.sub_le.mpr
  refine(Rf _ _).trans (le_of_eq ?_)
  have h:=sS ((m'+1:ℕ):rq.{u}) ((n+1:ℕ):rq.{u})
  rw[aa.xB,aa.xB,←Nat.cast_mul,←aa.xB]at h
  rw[show naturalProduct _ _=_ from h,
   show(m'+1)*(n+1)=1+(m'+n+m'*n) by ring]
  push_cast
  rfl
lemma PA(a b A B:Z.{u})(k m:rq.{u})(hA:Less a A)(hB:Less b B)
  (hk:1≤k)(Ip:k≤Co)(hm:1≤ m)(MW:m≤Co):
  L (fun w=>¬Less (add A b) w∧¬Less (add a B) w) (add a b)
      (min Co (naturalProduct k m))≤
   naturalProduct (L (fun w=>¬Less A w) a k) (L (fun w=>¬Less B w) b m):=by
 obtain⟨a,rfl⟩:=gV a
 obtain⟨b,rfl⟩:=gV b
 obtain⟨A,rfl⟩:=gV A
 obtain⟨B,rfl⟩:=gV B
 rw[ip]at hA hB
 simp only[yY]
 apply RQ.le_iff_le.mp
 rw[sS,Gk (C:=min (A+b) (a+B)),Gk (C:=A),Gk (C:=B)]
 ·exact EU a b A B hA.le hB.le k m hk Ip hm MW
 ·intro w;rw[ip,Qk]
 ·intro w;rw[ip,Qk]
 ·intro w;rw[ip,ip,Qk,Qk,le_min_iff]
lemma h1:OMA.R_opg_length_of_surreal_product_R1.H1:=by
 unfold OMA.R_opg_length_of_surreal_product_R1.H1
 intro S p Jc L
 have hL:L=Br.L:=rfl
 clear_value L
 subst hL
 exact PA
end Br
end
end
theorem OMA.solution:OMA.R_opg_length_of_surreal_product_R1.H1:=
  Br.h1
