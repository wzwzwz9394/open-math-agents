import OMAReductions.R_opg_length_of_surreal_product_R1
open _root_ renaming And.intro->RY,AntisymmRel->AB,Antisymmetrization->TG,
 ArchimedeanClass.addValuation->Tw,ArchimedeanClass.lt_of_mk_lt_mk_of_nonneg->R3,
 ArchimedeanClass.mk->P8,ArchimedeanClass.mk_div->Rx,Classical.choice->Rs,Classical.choose->So,
 Classical.choose_spec->RX,ConditionallyCompleteLinearOrderBot->Uc,Dyadic->Do,Dyadic.toRat_add->Rg,
 Dyadic.toRat_le_toRat_iff->Sr,Dyadic.toRat_lt_toRat_iff->SP,False.elim->QG,Fin.cases->Ss,
 IsEmpty->RB,IsStrictOrderedRing->SG,IsStrictOrderedRing.toIsOrderedRing->Ub,LinearOrder->L1,
 LinearOrderedAddCommGroupWithTop.sub_pos->Tp,
 LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top->T9,
 LinearOrderedAddCommGroupWithTop.sub_self_nonneg->Ua,List.map_cons->Sw,List.mem_cons_of_mem->Ti,
 List.sum_cons->RM,MulZeroClass.zero_mul->Rn,Nonempty->RZ,Option.get_eq_getD->Sz,Or.inl->Lt,
 Or.inr->Qa,Order.IsSuccLimit->Tc,Order.IsSuccPrelimit->Qx,Order.add_one_le_iff->QO,
 Order.add_one_le_of_lt->TV,Order.lt_add_one_iff->Qv,Order.lt_succ_iff->TJ,
 Order.one_le_iff_ne_zero->TW,Order.succ_eq_add_one->Tx,OrderDual.toDual->RJ,
 OrderEmbedding.ofStrictMono->S9,OrderIso.ofRelIsoLT->TH,OrderIso.ofSurjective->TZ,
 OrderIso.symm_apply_apply->Qm,Ordinal->rq,Ordinal.ToType.mk->AP,Ordinal.ToType.toOrd->Qs,
 Ordinal.add_le_iff->SM,Ordinal.add_sub_cancel->T3,Ordinal.add_sub_cancel_of_le->T4,
 Ordinal.bddAbove_of_small->Sn,Ordinal.iSup_le_iff->T8,Ordinal.isNormal_add_right->QR,
 Ordinal.isNormal_mul_right->Td,Ordinal.isSuccLimit_omega0->TK,Ordinal.le_sub_of_le->Rd,
 Ordinal.limitRecOn->TL,Ordinal.lt_omega0->Rq,Ordinal.mul_le_iff_of_isSuccLimit->T5,
 Ordinal.natCast_lt_omega0->SN,Ordinal.omega0->AC,Ordinal.omega0_pos->Rf,
 Ordinal.one_add_omega0->TM,Ordinal.sub_le_self->T6,Ordinal.type->Rr,Ordinal.type_Iio_lt->Te,
 Ordinal.type_eq_zero_of_empty->Tf,Ordinal.type_toType->Qt,Ordinal.typein_lt_type->T7,
 PSigma.Lex.left->Qd,PSigma.Lex.right->Qe,PartialOrder->Sj,Pi.single_apply->Rt,Prod.Lex.left->P5,
 Prod.Lex.right->P6,Quotient.map->Sc,Quotient.map₂->S4,Rat.cast_add->R0,Rat.den_mkRat->Tl,
 Rat.mkRat_eq_div->Ra,Rat.num_div_den->SH,RelEmbedding.ofMonotone->Re,Relation.TransGen.single->SO,
 Relation.cutExpand_add_left->TF,Relation.cutExpand_add_right->S7,Set->Se,Set.Subset.antisymm->TC,
 Set.WellFoundedOn.subset->T2,Sigma.Lex.left->Si,Sigma.Lex.right->Sg,Sigma.lex_iff->Sa,Small->Sm,
 StrictMono->St,Submonoid.powers->Sb,Subtype->Sp,Subtype.ext->Sy,Subtype.prop->Su,Subtype.val->Sv,
 SuccOrder.prelimitRecOn->T0,Transcendental->Tr,WellFounded->Wl,WellFoundedLT->We,
 WellFoundedRelation->Wo,abs_of_neg->Rh,abs_of_nonneg->SW,abs_of_pos->Q7,add_assoc->GE,
 add_comm->P7,add_le_add->QX,add_le_add_iff_left->Tu,add_le_add_left->Rj,add_le_add_right->PW,
 add_left_comm->RN,add_lt_add->Q9,add_lt_add_iff_left->SZ,add_lt_add_left->Rw,
 add_lt_add_of_le_of_lt->S0,add_lt_add_of_lt_of_le->Tv,add_lt_add_right->Qb,add_mul->Qo,
 add_sub_assoc->RO,add_sub_cancel_left->Tn,add_zero->PY,and_comm->RK,and_congr_right->SA,
 and_congr_right_iff->Tm,congrArg->H3,csSup_le'->RV,dif_neg->QB,dif_pos->Qj,div_eq_mul_inv->R2,
 div_lt_iff_of_neg->SV,div_lt_iff₀->Tq,eq_comm->Q0,eq_of_forall_lt_iff->TY,eq_or_ne->P9,
 equivShrink->Ro,exists_between->RD,exists_nat_gt->RQ,exists_pow_lt_of_lt_one->SD,
 exists_rat_btwn->Q6,forall_exists_index->TR,if_neg->QM,if_pos->QV,inferInstance->Q5,
 isEmptyElim->S8,le_add_of_nonneg_left->S2,le_add_of_nonneg_right->Qr,le_antisymm->PV,
 le_max_left->QS,le_max_right->QT,le_of_lt->RF,le_of_not_gt->Qg,le_or_gt->RE,le_rfl->L2,
 le_self_add->QE,le_total->Rp,le_trans->Sk,lt_add_of_pos_right->Rk,lt_add_one->Ri,lt_div_iff₀->SF,
 lt_iff_not_ge->QK,lt_irrefl->RG,lt_min_iff->RI,lt_of_le_of_ne->QQ,lt_of_lt_of_le->Sl,
 lt_of_not_ge->QA,lt_or_ge->QZ,lt_or_gt_of_ne->Sf,lt_sub_iff_add_lt->Q8,lt_trichotomy->Qw,
 min_eq_left->Sh,mul_add->QJ,mul_assoc->QI,mul_comm->PX,mul_div_cancel_left₀->To,
 mul_le_mul_of_nonneg_right->QD,mul_le_mul_right->RR,mul_le_of_le_one_left->Ts,
 mul_lt_mul_of_pos_left->R5,mul_lt_mul_of_pos_right->Q3,mul_neg_of_neg_of_pos->SX,
 mul_neg_of_pos_of_neg->TU,mul_nonneg->Q2,mul_one->QC,mul_pos->Qq,mul_pos_of_neg_of_neg->R6,
 mul_sub->RS,ne_of_gt->RH,neg_le_neg->QN,neg_lt_neg_iff->R4,neg_mul->Rl,neg_neg->Qn,neg_sub->Q1,
 not_le_of_gt->QU,not_lt->QF,nsmul_eq_mul->Ry,ofLex->AE,one_mul->PZ,one_ne_zero->SB,
 pos_iff_ne_zero->SY,pow_le_pow_of_le_one->Tt,pow_pos->Rv,pow_succ->Qi,pow_zero->RP,
 small_subset->QP,sub_eq_add_neg->Qp,sub_eq_neg_add->SS,sub_eq_zero->SU,sub_lt_iff_lt_add->Ru,
 sub_lt_iff_lt_add'->SE,sub_mul->Qy,sub_neg->Qu,sub_pos->PP,sub_zero->R1,subset_antisymm->TI,
 toLex->H4,wellFounded_gt->Ta,wellFounded_lt->RW,zero_add->Qk,zero_le->QW,zero_lt_one->Rb
open Function renaming Injective->SQ,Surjective->TN,comp_apply->Sq,mem_support->TT,support->SC,
 support_neg->TS
open Int renaming cast_natCast->R7,cast_one->R8,cast_sub->R9,natAbs_add_le->TO,
 natAbs_ediv_of_dvd->Tg,natAbs_natCast->RL,natAbs_neg->Th,natAbs_sub_le->TP,natCast_dvd->Ty,
 negInduction->Tz
open Nat renaming add_max_add_right->TQ,cast_add->Ql,cast_add_one->Rz,cast_mul->TA,cast_nonneg->S3,
 cast_one->Qc,cast_succ->TB,cast_zero->RT,div_mul_cancel->SR,gcd_dvd_right->Tj,gcd_mul_right->Tk,
 mul_div_mul_right->Sx
open Set renaming Ici->IR,Iio->Co,Ioi->If,eq_empty_iff_forall_notMem->S5,exists_mem_image->SK,
 ext->RA,forall_mem_image->Qz,image_congr->TD,image_eq_range->TE,image_image->Q4,image_union->RU,
 inter_subset_right->Rc,mem_Ici->Rm,mem_Iio->CO,mem_Ioi->QL,mem_empty_iff_false->TX,mem_iUnion->Tb,
 mem_image->Sd,mem_image_of_mem->QH,mem_ofPred_eq->SL,mem_range_self->S6,mem_singleton->QY,
 mem_singleton_iff->Qf,mem_union->SI,not_subset->SJ,range->Fg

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
universe u v
lemma Set.ui{α:Type*}{s t:Se α}{p:α→Prop}:
  (∀x∈s∪t,p x)↔(∀x∈s,p x)∧∀x∈t,p x:=
 ⟨fun h=>⟨fun x hx=>h x (.inl hx),fun x hx=>h x (.inr hx)⟩,
   fun h x hx=>hx.elim (h.1 x) (h.2 x)⟩
lemma Set.uj{α:Type*}{s t:Se α}{p:α→Prop}:
  (∃x∈s∪t,p x)↔(∃x∈s,p x)∨∃x∈t,p x:=by
 simp only[SI,or_and_right,exists_or]
lemma Set.kJ{α:Type*}{a:α}{p:α→Prop}:
  (∀x∈({a}:Se α),p x)↔p a:=by
 simp
instance Sum.Lex.F6{α β:Type*}[LT α][LT β][We α][We β]:
  We (α⊕ₗ β):=
 ⟨Sum.lex_wf IsWellFounded.wf IsWellFounded.wf⟩
lemma Ordinal.vV{α β:Type u}[L1 α][L1 β]
  [We α][We β]:
  Rr (α:=α⊕ₗ β) (· <·)=
   Rr (α:=α) (· <·)+Rr (α:=β) (· <·):=
 Ordinal.type_sum_lex (α:=α) (β:=β) (· <·) (· <·)
lemma Ordinal.zV{α β:Type u}[L1 α][L1 β]
  [We α][We β]:
  Rr (α:=α×ₗ β) (· <·)=
   Rr (α:=β) (· <·)*Rr (α:=α) (· <·):=
 Ordinal.type_prod_lex (α:=β) (β:=α) (· <·) (· <·)
section
inductive aD where
 | left :aD
 | right:aD
deriving DecidableEq,Inhabited
instance:Fintype aD:=⟨{.left, .right},fun x=>by cases x<;>simp⟩
namespace aD
@[simp]
abbrev cases{α:Sort*} (l r:α):aD→α
 | left=>l
 | right=>r
lemma Dg{α β:Sort*}(f:α→β)(l r:α)(p:aD):
  f (cases l r p)=cases (f l) (f r) p:=by
 cases p<;>rfl
@[simp]
lemma JW{α:Sort*}{Km Kn Ko Kp:α}:
  cases Km Kn=cases Ko Kp↔Km=Ko∧Kn=Kp:=
 ⟨fun h↦⟨congr($h left),congr($h right)⟩,fun⟨hl,hr⟩↦hl▸hr▸rfl⟩
@[simp]
protected lemma«forall» {p:aD→Prop}:
  (∀x,p x)↔p left∧p right:=
 ⟨fun h↦⟨h left,h right⟩,fun⟨hl,hr⟩↦fun | left=>hl | right=>hr⟩
@[simp]
protected lemma«exists» {p:aD→Prop}:
  (∃x,p x)↔p left∨p right:=
 ⟨fun | ⟨left,h⟩=> .inl h | ⟨right,h⟩=> .inr h,fun | .inl h | .inr h=>⟨_,h⟩⟩
lemma Ho:Set.univ={left,right}:=RA (by simp)
lemma Dh{α:Type*}(f:aD→α):Fg f={f left,f right}:=by
 rw[←Set.image_univ,Ho,Set.image_pair]
@[simp]
lemma Di{α:Type*}(l r:α):Fg (aD.cases l r)={l,r}:=
 aD.Dh _
instance:Neg aD where
 neg:=cases right left
@[simp] lemma rh:-left=right:=rfl
@[simp] lemma pe:-right=left:=rfl
instance:InvolutiveNeg aD where
 neg_neg:=by decide
instance:Mul aD where mul
 | left,p=>p
 | right,p=>-p
instance:CommGroup aD where
 one:=left
 inv:=id
 mul_assoc:=by decide
 mul_comm:=by decide
 one_mul:=by decide
 mul_one:=by decide
 inv_mul_cancel:=by decide
@[simp] lemma Dj(p:aD):left*p=p:=rfl
@[simp] lemma Ci(p:aD):right*p=-p:=rfl
@[simp] lemma pN:∀p,p*left=p:=by decide
@[simp] lemma nN:∀p,p*right=-p:=by decide
@[simp] lemma Kq:∀p,p*p=left:=by decide
end aD
open aD
class aL (α:Type (u+1)) (EO:outParam ((aD→Se α)→Prop)) where
 ofSets (st:aD→Se α) (h:EO st) [Sm.{u} (st left)] [Sm.{u} (st right)]:α
export aL (ofSets)
lemma dB{α}{EO:(aD→Se α)→Prop}[aL α EO]
  (st:aD→Se α)(h:EO st)[Sm (st left)][Sm (st right)]:
  (aL.ofSets st h)=(aL.ofSets (aD.cases (st left) (st right)) (by convert h;aesop)):=by
 congr;ext1 p;cases p<;>rfl
end
open _root_ renaming aL.ofSets->Ue,aD.cases->Ug,aD.forall->UW
def kK(α:Type (u+1)):Type (u+1):=
 {s:aD→Se α//∀p,Sm.{u} (s p)}
namespace kK
lemma ext{α:Type (u+1)}{x y:kK α}:x.1=y.1→x=y:=Sy
instance{α:Type (u+1)}(x:kK α)(p:aD):Sm.{u} (x.1 p):=x.2 p
instance:Functor kK where
 map f s:=⟨(f '' s.1 ·),fun _↦by infer_instance⟩
instance:QPF kK where
 P:=⟨aD→Type u,fun x↦Σ p,PLift (x p)⟩
 abs x:=⟨fun p↦Fg (x.2∘ .mk p∘PLift.up),fun _↦by infer_instance⟩
 repr x:=⟨fun p↦Shrink (x.1 p),Sigma.rec (fun _ y↦((Ro _).symm y.1).1)⟩
 abs_repr x:=by apply kK.ext;ext;simp[←(Ro _).exists_congr_right]
 abs_map f:=by intro⟨x,f⟩;apply kK.ext;ext;simp[PFunctor.map,Functor.map]
end kK
section
lemma Relation.xE{α:Type*}{r:α→α→Prop}{x y:α}:
  Relation.TransGen r x y↔∃z,r z y∧(x=z∨TransGen r x z):=by
 rw[transGen_iff]
 simp[and_or_left,exists_or,RK]
open Set Pointwise
def ah:Type (u+1):=
 QPF.Fix kK
namespace ah
export aD (left right)
instance:aL ah fun _↦True where
 ofSets st _:=QPF.Fix.mk ⟨st,by rintro(_ | _)<;>assumption⟩
def aF(p:aD)(x:ah.{u}):Se ah.{u}:=x.dest.1 p
instance(p:aD)(x:ah.{u}):Sm.{u} (x.aF p):=x.dest.2 p
@[simp]
lemma bs (p)(st:aD→Se ah)[Sm.{u} (st left)][Sm.{u} (st right)]:
  (Ue st ⟨⟩).aF p=st p:=by
 dsimp[ofSets,aF]
 erw[QPF.Fix.dest_mk]
@[simp]
lemma sg(x:ah):(Ue x.aF ⟨⟩)=x:=x.mk_dest
@[simp]
lemma tR(x:ah):(Ue (Ug (ah.aF .left x) (ah.aF .right x)) ⟨⟩)=x:=by
 rw[←dB x.aF ⟨⟩,sg]
lemma bn(s t:Se ah)[Sm.{u} s][Sm.{u} t]:(ah.aF .left (Ue (Ug s t) ⟨⟩))=s:=
 bs ..
lemma bc(s t:Se ah)[Sm.{u} s][Sm.{u} t]:(ah.aF .right (Ue (Ug s t) ⟨⟩))=t:=
 bs ..
lemma ext{x y:ah.{u}}(h:∀p,x.aF p=y.aF p):
  x=y:=by
 rw[←sg x,←sg y]
 simp_rw[funext h]
lemma ext_iff{x y:ah.{u}}:x=y↔∀p,x.aF p=y.aF p:=⟨fun h _↦h▸rfl,ext⟩
@[simp]
lemma Dk{qx qy:aD→Se ah}
  [Sm (qx left)][Sm (qx right)][Sm (qy left)][Sm (qy right)]:
  (Ue qx ⟨⟩)=(Ue qy ⟨⟩)↔qx=qy:=by
 simp_rw[ah.ext_iff,bs,funext_iff]
lemma Be{pO qj qk pP:Se ah}[Sm pO][Sm qj][Sm qk][Sm pP]:
  (Ue (Ug pO qk) ⟨⟩)=(Ue (Ug qj pP) ⟨⟩)↔pO=qj∧qk=pP:=by
 simp
def aN:ah→ah→Prop:=
 Relation.TransGen fun x y=>x∈⋃p,y.aF p
lemma aN.av{p}{x y:ah}(h:x∈y.aF p):aN x y:=
 SO (Set.mem_iUnion_of_mem p h)
lemma aN.trans{x y z:ah}(h₁:aN x y)(h₂:aN y z):
  aN x z:=
 Relation.TransGen.trans h₁ h₂
lemma dn:Wl aN:=by
 refine⟨fun x=>Acc.transGen ?_⟩
 apply QPF.Fix.ind
 unfold aF
 rintro _ ⟨⟨st,F7⟩,rfl⟩
 constructor
 rintro y hy
 erw[QPF.Fix.dest_mk,Tb]at hy
 obtain⟨_,⟨_,h⟩,_,rfl⟩:=hy
 exact h
instance:IsWellFounded ah aN:=⟨dn⟩
instance:Wo ah:=⟨aN,dn⟩
lemma aN.irrefl(x:ah):¬aN x x:=_root_.irrefl x
def dC (x y:ah):Prop:=x=y∨aN x y
lemma dM{x y:ah}:
  dC x y↔x=y∨aN x y:= .rfl
lemma ma{x y:ah}:aN x y↔
  ∃p,∃z∈y.aF p,dC x z:=by
 unfold dC aN
 rw[Relation.xE]
 simp_rw[Tb,←exists_and_right,and_or_left]
 exact exists_comm
@[simp] lemma dC.refl(x:ah):dC x x:= .inl rfl
lemma dC.rfl{x:ah}:dC x x:= .refl x
lemma sh{x y:ah}(h:aN x y):
  dC x y:= .inr h
alias aN.nO:=sh
lemma mb{x y z:ah}
  (ti:dC x y)(zT:aN y z):aN x z:=by
 obtain rfl | ti:=ti
 ·exact zT
 ·exact ti.trans zT
alias dC.yY:=mb
lemma yg{x y z:ah}
  (ti:dC x y)(zT:dC y z):dC x z:=by
 obtain rfl | zT:=zT
 ·exact ti
 ·exact(ti.yY zT).nO
alias dC.trans:=yg
lemma dC.av{p:aD}{x y:ah}(ti:x∈y.aF p):
  dC x y:=(aN.av ti).nO
def lA{motive:ah→Sort*}(x)
  (ind:Π x,(Π p,Π y∈x.aF p,motive y)→motive x):
  motive x:=
 dn.recursion x fun x IH↦ind x (fun _ _ h↦IH _ (.av h))
def tz{motive:ah.{u}→Sort*}(x)
  (ofSets:Π (s t:Se ah) [Sm s] [Sm t],
    (Π x∈s,motive x)→(Π x∈t,motive x)→motive (Ue (Ug s t) ⟨⟩)):
  motive x:=
 cast (by simp)<| lA (motive:=fun x↦motive (Ue (Ug (ah.aF .left x) (ah.aF .right x)) ⟨⟩)) x
  fun x IH↦ofSets _ _
   (fun y hy↦cast (by simp) (IH left y hy)) (fun y hy↦cast (by simp) (IH right y hy))
instance:Zero ah:=⟨(Ue (fun _↦∅) ⟨⟩)⟩
@[simp] lemma IZ(p:aD):aF p 0=∅:=bs ..
instance:One ah:=⟨(Ue (Ug {0} (∅)) ⟨⟩)⟩
lemma Hp:(1:ah)=(Ue (Ug {0} (∅)) ⟨⟩):=rfl
@[simp] lemma Bf:(ah.aF .left 1)={0}:=bn ..
@[simp] lemma AH:(ah.aF .right 1)=∅:=bc ..
instance:LE ah where
 le:=Sym2.GameAdd.recursion dn fun x y le↦
  (∀z (h:z∈(ah.aF .left x)),¬le y z (Sym2.GameAdd.snd_fst (.av h)))∧
  (∀z (h:z∈(ah.aF .right y)),¬le z x (Sym2.GameAdd.fst_snd (.av h)))
lemma a2{x y:ah}:
  x≤y↔(∀z∈(ah.aF .left x),(¬y≤z))∧(∀z∈(ah.aF .right y),(¬z≤x)):=
 propext_iff.1<| Sym2.GameAdd.recursion_eq ..
lemma gI{x y:ah}:
  (¬y≤x)↔(∃z∈(ah.aF .left y),x≤z)∨(∃z∈(ah.aF .right x),z≤y):=by
 simpa[not_and_or,-not_and]using a2.not
lemma Hq{x:ah}:x≤0↔∀y∈(ah.aF .left x),(¬0≤y):=by
 rw[a2];simp
lemma q8{x y z:ah}(h:x≤y)(h':z∈(ah.aF .left x)):(¬y≤z):=
 (a2.1 h).1 z h'
lemma pQ{x y z:ah}(h:x≤y)(h':z∈(ah.aF .right y)):(¬z≤x):=
 (a2.1 h).2 z h'
lemma mI{x y z:ah}(h:x≤z)(h':z∈(ah.aF .left y)):(¬y≤x):=
 gI.2<| Lt ⟨z,h',h⟩
lemma iS{x y z:ah}(h:z≤y)(h':z∈(ah.aF .right x)):(¬y≤x):=
 gI.2<| Qa ⟨z,h',h⟩
lemma CJ{x:ah}:x≤x:=by
 rw[a2]
 constructor<;>intro y hy
 exacts [mI CJ hy,iS CJ hy]
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
lemma vb{x y z:ah}(h₁:x≤y)(h₂:y≤z):x≤z:=by
 rw[a2]
 constructor<;>intro a ha Hs
 exacts [q8 h₁ ha (vb h₂ Hs),pQ h₂ ha (vb Hs h₁)]
termination_by dn.cutExpand.wrap {x,y,z}
decreasing_by
 on_goal 1=>convert! Relation.cutExpand_add_single {y,z} (aN.av ha)
 on_goal 2=>convert Relation.cutExpand_single_add (aN.av ha) {x,y}
 all_goals simp[←Multiset.singleton_add,P7,GE,WellFounded.wrap]
instance:Preorder ah where
 le_refl _:=CJ
 le_trans x y z:=vb
lemma tA{x y:ah}(h:y∈(ah.aF .left x)):(¬x≤y):=
 mI L2 h
lemma wD{x y:ah}(h:y∈(ah.aF .right x)):(¬y≤x):=
 iS L2 h
lemma si{x y:ah}
  (hx:∀z∈(ah.aF .right y),(¬z≤x))(hl:∀z∈(ah.aF .left x),∃w∈(ah.aF .left y),z≤w):x≤y:=by
 refine a2.2 ⟨fun z hz↦ ?_,hx⟩
 obtain⟨w,hw,Kr⟩:=hl z hz
 exact mt Kr.trans' (tA hw)
lemma sP{x y:ah}
  (hx:∀z∈(ah.aF .left y),(¬x≤z))(hr:∀z∈(ah.aF .right x),∃w∈(ah.aF .right y),w≤z):y≤x:=by
 refine a2.2 ⟨hx,fun z hz↦ ?_⟩
 obtain⟨w,hw,Kr⟩:=hr z hz
 exact mt Kr.trans (wD hw)
lemma yh{x y:ah}
  (F8:∀a∈(ah.aF .left x),(¬y≤a))(F9:∀a∈(ah.aF .right x),(¬a≤y))
  (Ga:∀b∈(ah.aF .left y),(¬x≤b))(Gb:∀b∈(ah.aF .right y),(¬b≤x)):(AB (· ≤·) x y):=by
 constructor<;>refine a2.2 ⟨?_, ?_⟩<;>assumption
lemma yi{x y:ah}
  (F8:∀a∈(ah.aF .left x),∃b∈(ah.aF .left y),a≤b)(F9:∀a∈(ah.aF .right x),∃b∈(ah.aF .right y),b≤a)
  (Ga:∀b∈(ah.aF .left y),∃a∈(ah.aF .left x),b≤a)(Gb:∀b∈(ah.aF .right y),∃a∈(ah.aF .right x),a≤b):(AB (· ≤·) x y):=by
 apply yh<;>simp+contextual [F8,Ga,F9,Gb,gI]
lemma AI{x y:ah}
  (F8:∀a∈(ah.aF .left x),∃b∈(ah.aF .left y),(AB (· ≤·) a b))(F9:∀a∈(ah.aF .right x),∃b∈(ah.aF .right y),(AB (· ≤·) a b))
  (Ga:∀b∈(ah.aF .left y),∃a∈(ah.aF .left x),(AB (· ≤·) a b))(Gb:∀b∈(ah.aF .right y),∃a∈(ah.aF .right x),(AB (· ≤·) a b)):(AB (· ≤·) x y):=by
 apply yi<;>grind [AB]
@[simp]
protected theorem zero_lt_one:(0:ah)<1:=by
 rw[lt_iff_le_not_ge,a2,a2]
 simp
instance:ZeroLEOneClass ah where
 zero_le_one:=ah.zero_lt_one.le
def yZ(x:ah):ah:=
 (Ue (Ug (Fg fun y:(ah.aF .right x)↦yZ y.1) (Fg fun y:(ah.aF .left x)↦yZ y.1)) ⟨⟩)
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
instance:Neg ah where
 neg:=yZ
lemma vc(s t:Se ah)[Sm s][Sm t]:
  -(Ue (Ug s t) ⟨⟩)=(Ue (Ug (Neg.neg '' t) (Neg.neg '' s)) ⟨⟩):=by
 change yZ _=_
 rw[yZ]
 simp[Neg.neg,Set.ext_iff]
instance:InvolutiveNeg ah where
 neg_neg x:=by
  induction x using tz with | ofSets s t ihs iht
  rw[vc,vc]
  simp[Set.ext_iff]
  grind
@[simp]
lemma yj(s t:Se ah)[Sm s][Sm t]:-(Ue (Ug s t) ⟨⟩)=(Ue (Ug (-t) (-s)) ⟨⟩):=by
 simp_rw[vc,Set.image_neg_eq_neg]
lemma Dl(st:aD→Se ah)[Sm (st left)][Sm (st right)]:
  -(Ue st ⟨⟩)=(Ue (fun p↦-st (-p)) ⟨⟩):=by
 rw[dB,dB fun _↦-_,yj]
 rfl
@[simp]
lemma Fw(s:Se ah)[Sm s]:
  -(Ue (fun _↦s) ⟨⟩)=(Ue (fun _↦-s) ⟨⟩):=by
 simp[Dl]
instance:NegZeroClass ah where
 neg_zero:=by change -(Ue (fun _↦∅) ⟨⟩:ah)=Ue (fun _↦∅) ⟨⟩;simp
lemma I0(x:ah):-x=(Ue (Ug (-(ah.aF .right x)) (-(ah.aF .left x))) ⟨⟩):=by
 rw[←yj,tR]
lemma Ht(x:ah):-x=(Ue (fun p↦-x.aF (-p)) ⟨⟩):=by
 rw[I0,dB (fun _↦-_)];rfl
@[simp]
lemma qJ(p:aD)(x:ah):
  (-x).aF p=-x.aF (-p):=by
 rw[Ht,bs]
lemma nP{P:ah→Prop}{p:aD}{x:ah}:
  (∀y∈(-x).aF p,P y)↔(∀y∈x.aF (-p),P (-y)):=by
 simp
lemma zW{P:ah→Prop}{p:aD}{x:ah}:
  (∃y∈(-x).aF p,P y)↔(∃y∈x.aF (-p),P (-y)):=by
 simp
@[simp]
protected theorem neg_le_neg_iff {x y:ah}:-x≤-y↔y≤x:=by
 induction x,y using Sym2.GameAdd.recursion dn with | _ x y IH
 rw[a2,a2,RK,nP,nP]
 dsimp
 congr! 3 with z hz z hz
 ·rw[IH _ _ (Sym2.GameAdd.fst_snd (.av hz))]
 ·rw[IH _ _ (Sym2.GameAdd.snd_fst (.av hz))]
protected theorem neg_le {x y:ah}:-x≤y↔-y≤x:=by
 simpa using@ah.neg_le_neg_iff x (-y)
@[simp]
protected theorem neg_lt_neg_iff {x y:ah}:-x< -y↔y<x:=by
 simp[lt_iff_le_not_ge]
protected theorem neg_lt {x y:ah}:-x<y↔-y<x:=by
 simpa using@ah.neg_lt_neg_iff x (-y)
protected theorem lt_neg {x y:ah}:x< -y↔y< -x:=by
 simpa using@ah.neg_lt_neg_iff (-x) y
@[simp]
lemma tB{x y:ah}:(AB (· ≤·) (-x) (-y))↔(AB (· ≤·) x y):=by
 simp[AB,RK]
alias ⟨_,xy⟩:=tB
@[simp] lemma Dm{x:ah}:-x≤0↔0≤x:=by simpa using@ah.neg_le x 0
@[simp] lemma Ic{x:ah}:-x<0↔0<x:=by simpa using@ah.neg_lt x 0
@[simp] lemma wE{x:ah}:0< -x↔x<0:=by simpa using@ah.lt_neg 0 x
def vd(x y:ah):ah:=
 (Ue (Ug ((Fg fun z:(ah.aF .left x)↦vd z y)∪(Fg fun z:(ah.aF .left y)↦vd x z)) ((Fg fun z:(ah.aF .right x)↦vd z y)∪(Fg fun z:(ah.aF .right y)↦vd x z))) ⟨⟩)
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
instance:Add ah where
 add:=vd
lemma Gc(x y:ah):x+y=
  (Ue (Ug ((· +y)'' (ah.aF .left x)∪(x+·)'' (ah.aF .left y)) ((· +y)'' (ah.aF .right x)∪(x+·)'' (ah.aF .right y))) ⟨⟩):=by
 change vd _ _=_
 rw[vd]
 simp[HAdd.hAdd,Add.add,Set.ext_iff]
lemma CK(x y:ah):x+y=
  (Ue (fun p↦(· +y)'' x.aF p∪(x+·)'' y.aF p) ⟨⟩):=by
 rw[Gc,dB (fun _↦_∪_)]
lemma mS
  (pO qk qj pP:Se ah)[Sm pO][Sm qk][Sm qj][Sm pP]:
  (Ue (Ug pO qk) ⟨⟩)+(Ue (Ug qj pP) ⟨⟩)=
    (Ue (Ug ((· +(Ue (Ug qj pP) ⟨⟩))'' pO∪((Ue (Ug pO qk) ⟨⟩)+·)'' qj) ((· +(Ue (Ug qj pP) ⟨⟩))'' qk∪((Ue (Ug pO qk) ⟨⟩)+·)'' pP)) ⟨⟩):=by
 rw[Gc]
 simp
@[simp]
lemma gd(p:aD)(x y:ah):
  (x+y).aF p=(· +y)'' x.aF p∪(x+·)'' y.aF p:=by
 rw[CK,bs]
lemma g4{p:aD}{x y:ah}(h:x∈y.aF p)(z:ah):
  z+x∈(z+y).aF p:=by
 rw[gd];right;use x
lemma lB{p:aD}{x y:ah}(h:x∈y.aF p)(z:ah):
  x+z∈(y+z).aF p:=by
 rw[gd];left;use x
lemma eC{p:aD}{P:ah→Prop}{x y:ah}:
  (∀a∈(x+y).aF p,P a)↔
    (∀a∈x.aF p,P (a+y))∧(∀b∈y.aF p,P (x+b)):=by
 rw[gd,Set.ui,Qz,Qz]
lemma zX{p:aD}{P:ah→Prop}{x y:ah}:
  (∃a∈(x+y).aF p,P a)↔
    (∃a∈x.aF p,P (a+y))∨(∃b∈y.aF p,P (x+b)):=by
 rw[gd,Set.uj,SK,SK]
@[simp]
lemma oP{x y:ah}:x+y=0↔x=0∧y=0:=by
 constructor<;>simp_all[ah.ext_iff]
lemma y0(x:ah):x+0=x:=by
 induction x using lA with | ind x ih
 rw[CK,←sg x,Dk]
 simp[TD (ih _)]
lemma ve(x y:ah):x+y=y+x:=by
 refine ext fun _=>RA fun _=> ?_
 simp only[gd,SI,Sd,or_comm]
 congr! 3<;>
 ·refine Tm.2 fun h↦ ?_
  rw[ve]
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
lemma x3(x y z:ah):x+y+z=x+(y+z):=by
 refine ext fun _=> ?_
 simp only[gd,RU,Q4,union_assoc]
 refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)<;>
 ·ext
  congr! 2
  rw[x3]
termination_by (x,y,z)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
instance:AddCommMonoid ah where
 add_zero:=by exact y0
 zero_add _:=by exact ve ..▸y0 _
 add_comm:=by exact ve
 add_assoc:=by exact x3
 nsmul:=nsmulRec
instance:SubNegMonoid ah where
 sub a b:=a+-b
 zsmul:=zsmulRec
@[simp]
lemma Fx(p:aD)(x y:ah):
  (x-y).aF p=(· -y)'' x.aF p∪(x+·)'' (-y.aF (-p)):=by
 simp[Qp]
lemma qK(p:aD)(n:Nat)(x:ah):
  ((n+1)•x).aF p=(n•x+·)'' x.aF p:=by
 induction n with
 | zero=>simp
 | succ n IH=>
  rw[succ_nsmul,gd,IH,union_eq_right]
  simp_rw[image_subset_iff,subset_def,mem_preimage,Sd]
  refine fun y hy↦⟨y,hy, ?_⟩
  rw[succ_nsmul,add_right_comm]
lemma vf{p:aD}{x y:ah}(h:x∈y.aF p)(z:ah):
  z-x∈(z-y).aF (-p):=by
 apply g4;simpa
lemma Aq(x y:ah):-(x+y)=-x+-y:=by
 refine ext fun _=>RA fun _=> ?_
 simp only[qJ,gd,union_neg,SI,mem_neg,Sd,exists_neg_mem]
 congr! 3<;>
 ·refine Tm.2 fun _↦ ?_
  rw[←neg_inj,Aq,Qn]
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
instance:SubtractionCommMonoid ah where
 neg_neg:=Qn
 neg_add_rev x y:=by rw[Aq,P7]
 neg_eq_of_add:=by simp
 add_comm:=P7
lemma wF(x:ah):x-x≤0:=by
 rw[Hq,Fx]
 rintro _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
 ·exact iS (wF y) (vf hy y)
 ·apply iS (wF (-y))
  rw[mem_neg]at hy
  rw[sub_neg_eq_add]
  exact lB hy _
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
lemma ni(x:ah):(AB (· ≤·) (x-x) 0):=by
 rw[AB,←Dm,Q1,and_self]
 exact wF x
lemma q9(x:ah):(AB (· ≤·) (-x+x) 0):=by
 simpa[P7,Qp]using ni x
lemma uk{x y:ah}(h:x≤y)(z:ah):z+x≤z+y:=by
 induction x using dn.induction generalizing y z with | _ x JX
 induction y using dn.induction generalizing z with | _ y L5
 induction z using ah.lA with | ind z Nx
 rw[a2,gd,gd]
 refine⟨?_, ?_⟩<;>rintro a (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩)
 ·exact mI (Nx left a ha) (lB ha y)
 ·obtain(⟨b,hb,zU⟩ | ⟨b,hb,zU⟩):=gI.1 (q8 h ha)
  ·exact mI (JX a (.av ha) zU z) (g4 hb z)
  ·exact iS (JX b (.trans (.av hb) (.av ha)) zU z)
    (g4 hb z)
 ·exact iS (Nx right a ha) (lB ha x)
 ·obtain(⟨b,hb,zU⟩ | ⟨b,hb,zU⟩):=gI.1 (pQ h ha)
  ·exact mI (L5 b (.trans (.av hb) (.av ha)) zU z)
    (g4 hb z)
  ·exact iS (JX b (.av hb) zU z) (g4 hb z)
lemma y1{x y:ah}(h:x≤y)(z:ah):x+z≤y+z:=by
 simpa[P7]using uk h z
instance:AddLeftMono ah:=⟨fun x _ _ h↦uk h x⟩
instance:AddRightMono ah:=⟨fun x _ _ h↦y1 h x⟩
instance:AddLeftReflectLE ah where
 le_of_add_le_add_left {x y} z h:=by
  rw[←Qk y,←Qk z]
  apply(Rj (q9 x).ge y).trans
  rw[GE]
  apply(PW h (-x)).trans
  rw[←GE]
  exact Rj (q9 x).le z
instance:AddRightReflectLE ah:=
 addRightReflectLE_of_addLeftReflectLE _
instance:AddLeftStrictMono ah where
 elim x y z h:=by
  apply lt_of_le_not_ge (PW h.le x)
  contrapose h
  exact(le_of_add_le_add_left h).not_gt
instance:AddRightStrictMono ah:=
 addRightStrictMono_of_addLeftStrictMono _
instance:AddLeftReflectLT ah where
 elim _:=by simp[lt_iff_le_not_ge]
instance:AddRightReflectLT ah:=
 addRightReflectLT_of_addLeftReflectLT _
lemma sM{a b:ah}(h₁:(AB (· ≤·) a b)){c d:ah}(h₂:(AB (· ≤·) c d)):(AB (· ≤·) (a+c) (b+d)):=
 ⟨QX h₁.1 h₂.1,QX h₁.2 h₂.2⟩
lemma vW{a b c:ah}(h:(AB (· ≤·) a b)):(AB (· ≤·) (c+a) (c+b)):=
 sM .rfl h
lemma Cj{a b:ah}(h₁:(AB (· ≤·) a b)){c d:ah}(h₂:(AB (· ≤·) c d)):(AB (· ≤·) (a-c) (b-d)):=
 sM h₁ (xy h₂)
lemma wG{n:Nat}{a b:ah}(h:(AB (· ≤·) a b)):(AB (· ≤·) (n•a) (n•b)):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[succ_nsmul,succ_nsmul]
  exact sM ih h
lemma Ar{n:Int}{a b:ah}(h:(AB (· ≤·) a b)):(AB (· ≤·) (n•a) (n•b)):=by
 induction n using Tz with
 | nat n=>
  rw[natCast_zsmul,natCast_zsmul]
  exact wG h
 | neg ih n=>
  rw[neg_zsmul,neg_zsmul]
  exact xy (ih n)
instance:AddCommMonoidWithOne ah where
 natCast:=Nat.unaryCast
lemma ov:∀n:ℕ,(ah.aF .left n.succ)={(n:ah)}
 | 0=>by simp
 | n+1=>by
  rw[TB,gd,ov]
  simp
@[simp]
lemma pg(n:ℕ):(ah.aF .left (n+1))={(n:ah)}:=
 ov n
@[simp]
lemma xF:∀n:ℕ,(ah.aF .right n)=∅
 | 0=>by simp
 | n+1=>by
  rw[TB,gd,xF]
  simp
instance:IntCast ah where
 intCast
 | .ofNat n=>n
 | .negSucc n=>-(n+1)
@[simp] lemma As (n:ℕ):((n:ℤ):ah)=n:=rfl
@[simp] lemma intCast_ofNat (n:ℕ):((ofNat(n):ℤ):ah)=n:=rfl
@[simp] lemma intCast_negSucc(n:ℕ):(Int.negSucc n:ah)=-(n+1):=rfl
@[simp]
lemma intCast_neg(n:ℤ):((-n:ℤ):ah)=-(n:ah):=by
 cases n with
 | ofNat n=>
  cases n with
  | zero=>simp
  | succ n=>rfl
 | negSucc n=>exact(Qn _).symm
lemma fW{n:ℤ}{x:ah}(hx:x∈(ah.aF .left n)):
  x=(n-1:ℤ):=by
 obtain⟨n,rfl | rfl⟩:=n.eq_nat_or_neg
 ·cases n
  ·simp at hx
  ·rw[As,TB,pg]at hx
   simp_all
 ·simp at hx
lemma nQ{n:ℤ}{x:ah}(hx:x∈(ah.aF .right n)):
  x=(n+1:ℤ):=by
 have:-x∈(ah.aF .left (-n:ℤ)):=by simpa
 rw[←neg_inj]
 simpa[←ah.intCast_neg,P7,Qp]using
  fW this
lemma od{n:ℤ}{x:ah}(hx:x∈(ah.aF .left n)):
  ∃m:ℤ,m<n∧m=x:=by
 use n-1
 simp[fW hx]
lemma nR{n:ℤ}{x:ah}(hx:x∈(ah.aF .right n)):
  ∃m:ℤ,n< m∧m=x:=by
 use n+1
 simp[nQ hx]
def sj(x y:ah):ah:=
 (Ue (Ug (Fg fun a:((ah.aF .left x)×ˢ (ah.aF .left y)∪(ah.aF .right x)×ˢ (ah.aF .right y):)↦
   sj a.1.1 y+sj x a.1.2-sj a.1.1 a.1.2) (Fg fun a:((ah.aF .left x)×ˢ (ah.aF .right y)∪(ah.aF .right x)×ˢ (ah.aF .left y):)↦
   sj a.1.1 y+sj x a.1.2-sj a.1.1 a.1.2)) ⟨⟩)
termination_by (x,y)
decreasing_by all_goals aesop (add 50% apply[P5,P6,aN.av])
instance:Mul ah where
 mul:=sj
def aM(x y a b:ah):ah:=
 a*y+x*b-a*b
lemma Bg(x y:ah):x*y=
  (Ue (Ug ((fun a↦aM x y a.1 a.2)'' ((ah.aF .left x)×ˢ (ah.aF .left y)∪(ah.aF .right x)×ˢ (ah.aF .right y))) ((fun a↦aM x y a.1 a.2)'' ((ah.aF .left x)×ˢ (ah.aF .right y)∪(ah.aF .right x)×ˢ (ah.aF .left y)))) ⟨⟩):=by
 change sj _ _=_
 rw[sj]
 simp[aM,HMul.hMul,Mul.mul,Set.ext_iff]
lemma EP(x y:ah):x*y=
  (Ue (fun p↦(fun a↦aM x y a.1 a.2)''
    ((ah.aF .left x)×ˢ y.aF p∪(ah.aF .right x)×ˢ y.aF (-p))) ⟨⟩):=by
 rw[Bg,dB (fun _↦_ '' _)];rfl
lemma tC (pO qk qj pP:Se ah)[Sm pO][Sm qk][Sm qj][Sm pP]:
  (Ue (Ug pO qk) ⟨⟩)*(Ue (Ug qj pP) ⟨⟩)=
    (Ue (Ug ((fun a↦aM (Ue (Ug pO qk) ⟨⟩) (Ue (Ug qj pP) ⟨⟩) a.1 a.2)'' (pO×ˢ qj∪qk×ˢ pP)) ((fun a↦aM (Ue (Ug pO qk) ⟨⟩) (Ue (Ug qj pP) ⟨⟩) a.1 a.2)'' (pO×ˢ pP∪qk×ˢ qj))) ⟨⟩):=by
 rw[Bg]
 simp
@[simp]
lemma qL(p:aD)(x y:ah):
  (x*y).aF p=(fun a↦aM x y a.1 a.2)''
    ((ah.aF .left x)×ˢ y.aF p∪(ah.aF .right x)×ˢ y.aF (-p)):=by
 rw[EP,bs]
@[simp]
lemma FW(p:aD)(x y a b:ah):
  (aM x y a b).aF p=(a*y+x*b-a*b).aF p:=
 rfl
lemma c5{px py:aD}{x y a b:ah}
  (h₁:a∈x.aF px)(h₂:b∈y.aF py):aM x y a b∈(x*y).aF (px*py):=by
 rw[qL];use (a,b);cases px<;>cases py<;>simp_all
lemma cq{p:aD}{P:ah→Prop}{x y:ah}:
  (∀a∈(x*y).aF p,P a)↔
    (∀p',∀a∈x.aF p',∀b∈y.aF (p'*p),P (aM x y a b)):=by
 rw[qL,Qz,ui]
 simp
 grind only
lemma nS{p:aD}{P:ah→Prop}{x y:ah}:
  (∃a∈(x*y).aF p,P a)↔
    (∃p',∃a∈x.aF p',∃b∈y.aF (p'*p),P (aM x y a b)):=by
 rw[qL,SK,uj]
 simp
 grind only
lemma zY(x:ah):0*x=0:=by
 refine ext fun p=> ?_;cases p<;>simp
lemma Dn(x:ah):1*x=x:=by
 induction x using lA with | ind x ih
 rw[Bg]
 simp[aM,Set.singleton_prod,Q4,zY,TD (ih _)]
lemma vg(x y:ah):x*y=y*x:=by
 induction x using lA generalizing y with | ind x JX
 induction y using lA with | ind y L5
 rw[Bg x y,Bg y x,Be]
 simp_rw[RU,
  ←Set.image_swap_prod (x.aF _) (y.aF _),
  Q4,Set.union_comm (_ '' ah.aF left _×ˢ _) (_ '' ah.aF right _×ˢ _),
  Prod.fst_swap,Prod.snd_swap]
 constructor<;>refine congrArg₂ (α:=Se ah) (· ∪·) ?_ ?_<;>apply TD<;>
 ·simp_rw[Prod.forall,Set.mem_prod,and_imp,aM]
  intro a b ha hb
  rw[JX _ _ ha,JX _ _ ha,L5 _ _ hb]
  ac_rfl
instance:CommMagma ah where
 mul_comm:=vg
instance:MulZeroClass ah where
 zero_mul:=zY
 mul_zero x:=vg ..▸zY x
instance:MulZeroOneClass ah where
 one_mul:=Dn
 mul_one x:=vg ..▸Dn x
lemma sQ(x y a b:ah):aM x y a b=aM y x b a:=by
 simp[aM,P7,PX]
lemma wH(x y:ah):-x*y=-(x*y):=by
 refine ext fun _=>RA fun _=> ?_
 simp only[qL,qJ,Sd,SI,mem_prod,mem_neg,Prod.exists]
 rw[←(Equiv.neg _).exists_congr_right]
 dsimp only[aD.rh,aD.pe]
 simp only[Equiv.neg_apply,Qn,aM,or_comm]
 congr! 4
 rw[Tm]
 rintro(⟨_,_⟩ | ⟨_,_⟩)
 all_goals
  rw[←neg_inj,wH,wH,wH]
  simp[Qp,P7]
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,ah.aN.av,ah.aN.trans,Su])
instance:HasDistribNeg ah where
 neg_mul:=wH
 mul_neg _ _:=by rw[PX,wH,PX]
lemma yk(x y a b:ah):aM (-x) y a b=-aM x y (-a) b:=by
 simp[aM,SS,P7]
lemma xG(x y a b:ah):aM x (-y) a b=-aM x y a (-b):=by
 simp[aM,SS,P7]
lemma B1(x y a b:ah):aM (-x) (-y) a b=aM x y (-a) (-b):=by
 simp[aM,SS,P7]
@[simp]
lemma r0(x y a:ah):aM x y 0 a=x*a:=by
 simp[aM]
@[simp]
lemma ri(x y a:ah):aM x y a 0=a*y:=by
 simp[aM]
inductive rj (lr:aD→Type u):aD→Type u
 | zero:rj lr left
 | mk (p₁ y2):(lr (-(p₁*y2)))→ rj lr p₁→ rj lr y2
def rj.Gd{x:ah}
  (IH:∀p,Shrink {y∈x.aF p | 0<y}→ah)(b:aD):
  rj (fun p↦Shrink {y∈x.aF p | 0<y}) b→ah
 | zero=>0
 | mk _ _ i j=>(1+((Ro _).symm i-x)*Gd IH _ j)*IH _ i
def tD(x:ah.{u}):ah.{u}:=
 let IH (p):Shrink {y∈x.aF p | 0<y}→ah:=
  fun x↦tD (Sv<| (Ro _).symm x)
 (Ue (Ug (.range (rj.Gd IH left)) (.range (rj.Gd IH right))) ⟨⟩)
termination_by x
decreasing_by exact .av ((Ro _).symm x).2.1
abbrev rj.Bh (x:ah) (b:aD)
  (i:rj (fun p↦Shrink {y∈x.aF p | 0<y}) b):ah:=
 i.Gd (fun _↦tD∘Sv∘(Ro _).symm) b
instance:Inv ah where
 inv x:=by classical exact if 0<x then tD x else if x<0 then -tD (-x)else 0
instance:Div ah where
 div x y:=x*y⁻¹
open Classical in
lemma wI{x:ah}:
  x⁻¹=if 0<x then tD x else if x<0 then -tD (-x)else 0:=
 rfl
lemma zZ{x:ah.{u}}(hx:0<x):
  x⁻¹=(Ue (Ug (.range (rj.Bh x left)) (.range (rj.Bh x right))) ⟨⟩):=by
 rw[wI,QV hx,tD]
 rfl
lemma Bi{x:ah.{u}}(hx:0<x):
  x⁻¹=(Ue (fun p↦ .range (rj.Bh x p)) ⟨⟩):=by
 rw[zZ hx,dB fun _↦Fg _]
protected theorem div_eq_mul_inv (x y:ah):x/y=x*y⁻¹:=rfl
lemma mT{x:ah}(h:(AB (· ≤·) x 0)):x⁻¹=0:=by
 simp[wI,h.not_lt,h.not_gt]
@[simp] protected theorem inv_zero:(0:ah)⁻¹=0:=mT .rfl
@[simp] protected theorem zero_div (x:ah):0/x=0:=Rn _
@[simp]
protected theorem LI (x:ah):(-x)⁻¹=-x⁻¹:=by
 rw[wI,wI]
 obtain h | h | h | h:=lt_or_antisymmRel_or_gt_or_incompRel x 0
 repeat
  simp[h,h.asymm]
  simp[h.not_lt,h.not_gt]
def nT (x y a:ah):ah:=
 (1+(y-x)*a)/y
lemma vh{x y a:ah}(hy:0<y):
  nT x y a=(1+(y-x)*a)*tD y:=by
 rw[nT,ah.div_eq_mul_inv,wI,QV hy]
lemma lC{x:ah}(hx:0<x):0∈(ah.aF .left (x⁻¹)):=by
 rw[zZ hx,bn]
 exact⟨rj.zero,rfl⟩
lemma fx{x y a:ah}{p₁ y2}(hx:0<x)(hy:0<y)
  (pB:y∈x.aF (-(p₁*y2)))(ha:a∈x⁻¹.aF p₁):
  nT x y a∈x⁻¹.aF y2:=by
 rw[Bi hx,bs]at*
 obtain⟨i,rfl⟩:=ha
 use rj.mk _ _ (Ro _ ⟨_,(by simpa[mul_left_comm y2]),hy⟩) i
 simp[rj.Bh,rj.Gd,vh hy]
lemma Hu{x:ah.{u}}(hx:0<x)
  {P:∀p,∀y∈x⁻¹.aF p,Prop}
  (zero:P left 0 (lC hx))
  (mk:∀p₁ y2,∀y (hy:0<y) (pB:y∈x.aF (-(p₁*y2))),∀a (ha:a∈x⁻¹.aF p₁),
    P p₁ a ha→P y2 _ (vh hy▸fx hx hy pB ha)):
  (∀p y (hy:y∈x⁻¹.aF p),P p y hy):=by
 suffices∀p:aD,∀i,P p (rj.Bh x p i) (by cases p<;>simp[zZ hx]) by
  intro p y hy
  rw[Bi hx,bs]at hy
  obtain⟨i,rfl⟩:=hy
  simpa using this p i
 intro b i
 induction i
 ·simpa
 ·apply mk
  ·exact((Ro {y∈_ | 0<y}).symm _).2.2
  ·exact((Ro {y∈_ | 0<y}).symm _).2.1
  ·assumption
lemma Eb{x:ah}(hx:0<x)
  {P:∀p,∀y∈x⁻¹.aF p,Prop}
  (zero:P left 0 (lC hx))
  (mk:∀p₁ y2,∀y (hy:0<y) (pB:y∈x.aF (-(p₁*y2))),∀a (ha:a∈x⁻¹.aF p₁),
    P p₁ a ha→P y2 _ (fx hx hy pB ha)):
  (∀p y (hy:y∈x⁻¹.aF p),P p y hy):=by
 apply Hu hx zero
 convert mk using 8 with _ _ _ ha
 simp_rw[vh ha]
instance:RatCast ah where
 ratCast q:=q.num/q.den
lemma wJ(q:ℚ):(q:ah)=q.num/q.den:=rfl
@[simp] lemma Hv:((0:ℚ):ah)=0:=by simp[wJ]
end ah
end
open _root_ renaming ah.aF->Uh,ah.aN.trans->Un,ah.aN.av->Us,ah.aM->US,ah.div_eq_mul_inv->U5,
 ah.ext->U8
namespace ah
class inductive ai:ah→Prop where
 | mk {x:ah}:(∀y∈(Uh .left x),∀z∈(Uh .right x),y<z)→(∀p,∀y∈x.aF p,ai y)→ai x
lemma iT{x:ah}:ai x↔
  (∀y∈(Uh .left x),∀z∈(Uh .right x),y<z)∧(∀p,∀y∈x.aF p,ai y):=
 ⟨fun | .mk h h'=>⟨h,h'⟩,fun h=> .mk h.1 h.2⟩
namespace ai
variable{x y z:ah}
lemma g2[h:ai x](hy:y∈(Uh .left x))(hz:z∈(Uh .right x)):y<z:=
 (iT.1 h).1 y hy z hz
protected theorem av {p:aD} [h:ai x] (hy:y∈x.aF p):ai y:=
 (iT.1 h).2 p y hy
protected theorem At [ai x] (h:aN y x):ai y:=by
 induction x using ah.lA generalizing ‹x.ai›with | ind x ih
 obtain⟨p,z,hz,hy⟩:=ma.1 h
 obtain rfl | hy:=dM.1 hy
 ·exact .av hz
 ·exact@ih p z hz (.av hz) hy
protected theorem nO [ai x] (h:dC y x):ai y:=by
 obtain rfl | hy:=dM.1 h
 ·assumption
 ·exact .At hy
@[simp]
protected instance zero:ai 0:=by
 rw[iT];simp
@[simp]
protected instance one:ai 1:=by
 rw[iT];simp
protected instance LJ (x:Sp ai):ai x.1:=x.2
protected instance aF {x:ah} [ai x] {p:aD} (y:x.aF p):ai y:=
 .av y.2
protected theorem sm {x y:ah} [ai x] [ai y]:¬x≤y→y≤x:=by
 rw[gI,a2]
 rintro(⟨z,hz,h⟩ | ⟨z,hz,h⟩)<;>constructor<;>intro a ha h'
 ·have:=ah.ai.av hz;have:=ah.ai.av ha
  exact q8 h' hz (ai.sm (q8 h ha))
 ·exact(g2 hz ha).not_ge (h'.trans h)
 ·exact(g2 ha hz).not_ge (h.trans h')
 ·have:=ah.ai.av hz;have:=ah.ai.av ha
  exact pQ h' hz (ai.sm (pQ h ha))
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
protected theorem le_total (x y:ah) [ai x] [ai y]:x≤y∨y≤x:=by
 rw[or_iff_not_imp_left]
 exact ai.sm
protected theorem lt_of_not_ge [ai x] [ai y] (h:¬x≤y):y<x:=
 (ai.sm h).lt_of_not_ge h
@[simp]
protected theorem not_le [ai x] [ai y]:¬x≤y↔y<x:=
 ⟨ai.lt_of_not_ge,QU⟩
@[simp]
protected theorem not_lt [ai x] [ai y]:¬x<y↔y≤x:=
 not_iff_comm.1 ai.not_le
protected theorem lt_or_ge (x y:ah) [ai x] [ai y]:x<y∨y≤x:=by
 rw[←ai.not_lt]
 exact em _
lemma pR(x y:ah)[ai x][ai y]:x<y∨(AB (· ≤·) x y)∨y<x:=by
 simp_rw[←ai.not_le];tauto
lemma dm[ai x](h:y∈(Uh .left x)):y<x:=by
 have:=ah.ai.av h;simpa using tA h
lemma cR[ai x](h:y∈(Uh .right x)):x<y:=by
 have:=ah.ai.av h;simpa using wD h
protected instance neg (x:ah) [ai x]:ai (-x):=by
 refine mk (fun y hy z hz↦ ?_) ?_
 ·rw[←ah.neg_lt_neg_iff]
  apply@g2 x<;>simp_all
 ·simp_rw[nP]
  intro p y hy
  have:=ah.ai.av hy
  simpa using ai.neg y
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
@[simp]
lemma LK{x:ah}:ai (-x)↔ai x:=
 ⟨fun _↦by simpa using ai.neg (-x),fun _↦ai.neg x⟩
protected instance add (x y:ah) [ai x] [ai y]:ai (x+y):=by
 apply mk<;>simp only[gd,SI,Sd]
 ·rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ (⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
  any_goals simpa using g2 ha hb
  all_goals
   trans x+y
   ·simpa using dm ha
   ·simpa using cR hb
 ·rintro p _ (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
  all_goals (try have:=ah.ai.av hz);exact ai.add ..
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
protected instance sub (x y:ah) [ai x] [ai y]:ai (x-y):=
 .add ..
protected instance nsmul (n:ℕ) (x:ah) [ai x]:ai (n•x):=by
 induction n with
 | zero=>simp
 | succ n=>rw[succ_nsmul];infer_instance
protected instance zsmul (n:ℤ) (x:ah) [ai x]:ai (n•x):=by
 induction n using Tz with
 | nat n=>rw[natCast_zsmul];infer_instance
 | neg _ n=>rw[neg_zsmul];infer_instance
protected instance natCast (n:ℕ):ai n:=by
 simpa using ai.nsmul n 1
protected instance intCast:∀n:ℤ,ai n
 | .ofNat n=>inferInstanceAs (ai n)
 | .negSucc n=>inferInstanceAs (ai (-(n+1)))
end ai
class inductive Short:ah→Prop where
 | Ny (x:ah):(∀p,(x.aF p).Finite)→(∀p,∀y∈x.aF p,Short y)→Short x
lemma sN{x:ah}:Short x↔∀p,(x.aF p).Finite∧∀y∈x.aF p,Short y:=
 ⟨fun | .Ny _ h h'=>fun p=>⟨h p,h' p⟩,fun h=> .Ny _ (fun p=>(h p).1) fun p=>(h p).2⟩
alias ⟨_,Short.mk⟩:=sN
namespace Short
variable{x y:ah}
lemma pS(p:aD)(x:ah)[h:Short x]:(x.aF p).Finite:=
 (sN.1 h p).1
instance(p:aD)(x:ah)[Short x]:Finite (x.aF p):=
 (Short.pS _ x).to_subtype
protected theorem av [h:Short x] {p} (hy:y∈x.aF p):Short y:=
 (sN.1 h p).2 y hy
lemma rK(x:ah)[Short x]:{y | aN y x}.Finite:=by
 induction x using ah.lA generalizing ‹x.Short›with | ind x ih
 convert Set.finite_iUnion fun p=>(pS p x).biUnion fun y hy↦
  (@ih p y hy (.av hy)).insert y
 ext y
 rw[SL,ma]
 simp[dM]
lemma _root_.ah.iU{x:ah}:
  Short x↔{y | aN y x}.Finite:=by
 refine⟨@rK x,fun h↦mk fun p↦⟨?_, ?_⟩⟩
 on_goal 1=>refine h.subset fun y hy↦ ?_
 on_goal 2=>refine fun y hy↦iU.2<| h.subset fun z hz↦ ?_
 all_goals (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
@[simp]
protected instance zero:Short 0:=by
 rw[sN];simp
@[simp]
protected instance one:Short 1:=by
 rw[sN];simp
protected instance neg (x:ah) [Short x]:Short (-x):=by
 refine mk fun p↦⟨?_, ?_⟩
 ·simpa[←Set.image_neg_eq_neg]using(pS _ x).image _
 ·rw[nP]
  intro y hy
  simpa using(Short.av hy).neg
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
protected instance add (x y:ah) [Short x] [Short y]:Short (x+y):=by
 refine mk fun p↦⟨?_, ?_⟩
 ·simpa using⟨(pS _ x).image _,(pS _ y).image _⟩
 ·rw[eC]
  constructor
  all_goals intro z hz;(try have:=ah.Short.av hz);exact Short.add ..
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
protected instance natCast:∀n:ℕ,Short n
 | 0=>inferInstanceAs (Short 0)
 | n+1=>have:=Short.natCast n;inferInstanceAs (Short (n+1))
protected instance intCast:∀n:ℤ,Short n
 | .ofNat n=>inferInstanceAs (Short n)
 | .negSucc n=>inferInstanceAs (Short (-(n+1)))
end Short
end ah
open _root_ renaming ah.ai.av->Ui,ah.Short.av->UU,ah.ai->U6
section
open ah Set Pointwise
def dg:Type (u+1):=
 TG ah (· ≤·)
namespace dg
def mk(x:ah):dg:=Quotient.mk _ x
lemma b9{x y:ah}:mk x=mk y↔(AB (· ≤·) x y):=Quotient.eq
alias ⟨_,kL⟩:=b9
def out(x:dg):ah:=Quotient.out x
@[simp] lemma out_eq(x:dg):mk x.out=x:=Quotient.out_eq x
lemma CL(x:ah):(AB (· ≤·) ((mk x).out) x):=Quotient.mk_out (s:=AntisymmRel.setoid ..) x
lemma CM(x:ah):(AB (· ≤·) x ((mk x).out)):=(CL x).symm
instance:aL dg.{u} fun _↦True where
 ofSets st _:=mk (Ue (fun p↦out '' (st p)) ⟨⟩)
lemma kZ{st:aD→Se dg.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]:
  (Ue st ⟨⟩)=mk (Ue (fun p↦out '' st p) ⟨⟩):=
 rfl
lemma nj(st:aD→Se ah.{u})[Sm.{u} (st left)][Sm.{u} (st right)]:
  mk (Ue st ⟨⟩)=(Ue (fun p↦mk '' st p) ⟨⟩):=by
 refine kL<| ah.AI ?_ ?_ ?_ ?_<;>
  simpa using fun a ha↦⟨a,ha,CM a⟩
@[simp]
lemma ph(s t:Se ah.{u})[Sm.{u} s][Sm.{u} t]:
  mk (Ue (Ug s t) ⟨⟩)=(Ue (Ug (mk '' s) (mk '' t)) ⟨⟩):=by
 rw[nj]
 simp_rw[aD.Dg]
instance:Zero dg:=⟨mk 0⟩
instance:One dg:=⟨mk 1⟩
instance:Add dg:=⟨S4 (· +·) @sM⟩
instance:Neg dg:=⟨Sc (-·) @xy⟩
instance:Sub dg:=⟨S4 (· -·) @Cj⟩
instance:Sj dg:=inferInstanceAs (Sj (TG ..))
instance:NSMul dg:=⟨fun n=>Sc (n•·) (@wG n)⟩
instance:ZSMul dg:=⟨fun n=>Sc (n•·) (@Ar n)⟩
instance:NatCast dg:=⟨fun n=>mk n⟩
instance:IntCast dg:=⟨fun n=>mk n⟩
instance:AddCommGroupWithOne dg where
 zero_add:=by rintro⟨x⟩;exact congr(mk $(Qk _))
 add_zero:=by rintro⟨x⟩;exact congr(mk $(PY _))
 add_comm:=by rintro⟨x⟩ ⟨y⟩;exact congr(mk $(P7 _ _))
 add_assoc:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact congr(mk $(GE _ _ _))
 neg_add_cancel:=by rintro⟨a⟩;exact kL (q9 _)
 nsmul_zero:=by rintro⟨a⟩;rfl
 nsmul_succ:=by rintro n ⟨a⟩;rfl
 zsmul_zero':=by rintro⟨a⟩;rfl
 zsmul_succ':=by rintro n ⟨a⟩;rfl
 zsmul_neg':=by rintro n ⟨a⟩;rfl
 sub_eq_add_neg:=by rintro⟨a⟩ ⟨b⟩;rfl
instance:IsOrderedAddMonoid dg where
 add_le_add_left:=by rintro⟨a⟩ ⟨b⟩ h ⟨c⟩;exact Rj (α:=ah) h _
@[simp] lemma vi:mk 0=0:=rfl
@[simp] lemma mk_one:mk 1=1:=rfl
@[simp] lemma eD(x y:ah):mk (x+y)=mk x+mk y:=rfl
@[simp] lemma Ec(x:ah):mk (-x)=-mk x:=rfl
@[simp] lemma ji(x y:ah):mk (x-y)=mk x-mk y:=rfl
@[simp] lemma sR(n:Nat)(x:ah):mk (n•x)=n•mk x:=rfl
@[simp] lemma Ge(n:Int)(x:ah):mk (n•x)=n•mk x:=rfl
lemma pT (x y a b:ah):
  mk (aM x y a b)=mk (a*y)+mk (x*b)-mk (a*b):=
 rfl
@[simp] lemma bd{x y:ah}:mk x≤ mk y↔x≤y:= .rfl
@[simp] lemma mk_lt_mk{x y:ah}:mk x< mk y↔x<y:= .rfl
@[simp] lemma Ie{x y:ah}:(IncompRel (· ≤·) (mk x) (mk y))↔(IncompRel (· ≤·) x y):= .rfl
@[simp]
lemma Ed(n:Nat):mk n=n:=rfl
@[simp]
lemma Ee(n:ℤ):mk n=n:=rfl
instance:ZeroLEOneClass dg where
 zero_le_one:=zero_le_one (α:=ah)
instance:NeZero (1:dg) where
 out:=by apply RH;exact ah.zero_lt_one
instance:CharZero dg:=AddMonoidWithOne.toCharZero
lemma oU(x y z:ah):mk (x*(y+z))=mk (x*y)+mk (x*z):=by
 rw[←eD,CK (x*y),EP]
 simp only[gd,qL,prod_union,union_assoc,Q4,RU,nj]
 congr! 2
 ext p
 nth_rewrite 2 [union_left_comm]
 congrm _∈(?_∪(?_∪(?_∪ ?_)):Se _)
 all_goals
  ext
  simp only[aM,ji,eD,Sd,mem_prod,and_assoc,Prod.exists,
   exists_and_left,exists_exists_and_eq_and]
  iterate 2 (congr! 2;rw[Tm];intros)
  congr! 1
  rw[oU,oU,oU]
  abel
termination_by (x,y,z)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
lemma yl(x y z:ah):mk (x*(y-z))=mk (x*y)-mk (x*z):=by
 simpa[Qp]using oU x y (-z)
lemma ym(x y z:ah):mk ((x+y)*z)=mk (x*z)+mk (y*z):=by
 rw[PX,oU,PX,PX z]
lemma Ef(x y z:ah):mk ((x-y)*z)=mk (x*z)-mk (y*z):=by
 simpa[Qp]using ym x (-y) z
lemma CN(x y z:ah):mk (x*y*z)=mk (x*(y*z)):=by
 induction x using ah.tz generalizing y z with | ofSets xL xR L6 L7
 induction y using ah.tz generalizing z with | ofSets yL yR L8 L9
 induction z using ah.tz with | ofSets zL zR Ma Mb
 simp_rw[tC,ph,RU,Q4,pT,
  ←RU,←tC,
  Set.prod_image_left,Set.prod_image_right,Set.union_prod,Set.prod_union,
  ←Equiv.prod_assoc_image,←RU,Q4,Equiv.prodAssoc_apply]
 have e1:(xL×ˢ yL)×ˢ zL∪(xR×ˢ yR)×ˢ zL∪((xL×ˢ yR)×ˢ zR∪(xR×ˢ yL)×ˢ zR)=
   (xL×ˢ yL)×ˢ zL∪(xL×ˢ yR)×ˢ zR∪((xR×ˢ yL)×ˢ zR∪(xR×ˢ yR)×ˢ zL):=by
  ac_rfl
 have e2:(xL×ˢ yL)×ˢ zR∪(xR×ˢ yR)×ˢ zR∪((xL×ˢ yR)×ˢ zL∪(xR×ˢ yL)×ˢ zL)=
   (xL×ˢ yL)×ˢ zR∪(xL×ˢ yR)×ˢ zL∪((xR×ˢ yL)×ˢ zL∪(xR×ˢ yR)×ˢ zR):=by
  ac_rfl
 simp only[e1,e2]
 congrm (Ue (Ug ?_ ?_) ⟨⟩)<;>
 ·refine TD fun⟨⟨x,y⟩,z⟩ Mc=> ?_
  obtain⟨hx,hy,hz⟩:(x∈xL∨x∈xR)∧(y∈yL∨y∈yR)∧(z∈zL∨z∈zR):=by
   simp only[SI,mem_prod]at Mc
   tauto
  simp only[aM,Ef,ym,yl,oU,
   hx.elim (L6 x) (L7 x),hy.elim (L8 y) (L9 y),hz.elim (Ma z) (Mb z)]
  abel
lemma vj{st:aD→Se dg.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{x:dg.{u}}
  (h:x∈st .left):(¬(Ue st ⟨⟩)≤x):=by
 rw[kZ,←x.out_eq,bd]
 apply tA
 rw[bs]
 exact QH out h
lemma um{st:aD→Se dg.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{x:dg.{u}}
  (h:x∈st .right):(¬x≤(Ue st ⟨⟩)):=by
 rw[kZ,←x.out_eq,bd]
 apply wD
 rw[bs]
 exact QH out h
lemma mJ{qx qy:aD→Se dg.{u}}
  [Sm.{u} (qx .left)][Sm.{u} (qx .right)]
  [Sm.{u} (qy .left)][Sm.{u} (qy .right)]:
  (Ue qx ⟨⟩)≤(Ue qy ⟨⟩)↔(∀z∈qx .left,(¬(Ue qy ⟨⟩)≤z))∧(∀z∈qy .right,(¬z≤(Ue qx ⟨⟩))):=by
 apply ah.a2.trans
 simp_rw[bs,Qz]
 simp_rw[←dg.bd,nj,Q4,out_eq,image_id']
end dg
namespace ah
protected theorem le_sub_iff_add_le {x y z:ah}:x≤z-y↔x+y≤z:=
 @le_sub_iff_add_le dg _ _ _ (.mk x) (.mk y) (.mk z)
protected theorem sub_lt_iff_lt_add {x y z:ah}:x-z<y↔x<y+z:=
 @Ru dg _ _ _ (.mk x) (.mk y) (.mk z)
protected theorem lt_sub_iff_add_lt {x y z:ah}:x<z-y↔x+y<z:=
 @Q8 dg _ _ _ (.mk x) (.mk y) (.mk z)
protected theorem sub_nonneg {x y:ah}:0≤x-y↔y≤x:=
 @sub_nonneg dg _ _ _ (.mk x) (.mk y)
protected theorem sub_nonpos {x y:ah}:x-y≤0↔x≤y:=
 @sub_nonpos dg _ _ _ (.mk x) (.mk y)
protected theorem sub_pos {x y:ah}:0<x-y↔y<x:=
 @PP dg _ _ _ (.mk x) (.mk y)
protected theorem sub_neg {x y:ah}:x-y<0↔x<y:=
 @Qu dg _ _ _ (.mk x) (.mk y)
lemma B2(x y z:ah):(AB (· ≤·) (x*(y+z)) (x*y+x*z)):=
 dg.b9.1 (dg.oU x y z)
lemma B3(x y z:ah):(AB (· ≤·) ((x+y)*z) (x*z+y*z)):=
 dg.b9.1 (dg.ym x y z)
lemma gs (x y z:ah):(AB (· ≤·) (x*y*z) (x*(y*z))):=
 dg.b9.1 (dg.CN x y z)
@[simp]
lemma Bj{m n:ℕ}:(m:ah)<n↔m<n:=by
 simp[←dg.mk_lt_mk]
lemma yo:St ((↑):ℕ→ah):=
 fun _ _ h↦Bj.2 h
instance:CharZero ah where
 cast_injective:=yo.injective
@[simp]
lemma Eg{m n:ℤ}:(m:ah)<n↔m<n:=by
 simp[←dg.mk_lt_mk]
lemma y3(m n:ℤ):(AB (· ≤·) ((m+n:ℤ):ah) (m+n)):=by
 simp[←dg.b9]
end ah
end
open _root_ renaming ah.sub_lt_iff_lt_add->Ur,ah.lt_sub_iff_add_lt->Uz,dg.mk->UD,ah.sub_pos->UL,
 ah.sub_neg->UM
section
open Order Set
def aa:Type _:=
 rq deriving Zero,One,Nontrivial,Inhabited,Wo
namespace aa
instance:Sj aa:=inferInstanceAs (Sj rq)
instance:SuccOrder aa:=inferInstanceAs (SuccOrder rq)
instance:OrderBot aa:=inferInstanceAs (OrderBot rq)
instance:NoMaxOrder aa:=inferInstanceAs (NoMaxOrder rq)
instance:IsBotZeroClass aa:=inferInstanceAs (IsBotZeroClass rq)
instance:NeZero (1:aa):=inferInstanceAs (NeZero (1:rq))
instance:We aa:=inferInstanceAs (We rq)
instance:Uc aa:=
 inferInstanceAs (Uc rq)
lemma lt_wf:@Wl aa (· <·):=RW
def of:rq≃o aa:= .refl _
def val:aa≃o rq:= .refl _
@[simp] lemma LL: .symm aa.of=aa.val:=rfl
@[simp] lemma Ks: .symm aa.val=aa.of:=rfl
@[simp] lemma e4(a):aa.of (aa.val a)=a:=rfl
@[simp] lemma bx(a):aa.val (aa.of a)=a:=rfl
lemma Eh{a b}:aa.val a≤b↔a≤aa.of b:= .rfl
lemma yp{a b}:aa.val a<b↔a<aa.of b:= .rfl
lemma Ei{a b}:aa.val a=b↔a=aa.of b:= .rfl
@[simp] lemma Ig:(⊥:aa)=0:=rfl
@[simp] lemma D5:(⊥:WithTop aa)=0:=rfl
@[simp] lemma xA:aa.of 0=0:=rfl
@[simp] lemma jm:aa.val 0=0:=rfl
@[simp] lemma Ej:aa.of 1=1:=rfl
@[simp] lemma Ba:aa.val 1=1:=rfl
@[simp] lemma I1{a}:aa.of a=0↔a=0:= .rfl
@[simp] lemma Ih{a}:aa.val a=0↔a=0:= .rfl
@[simp] lemma Md{a}:0<aa.of a↔0<a:= .rfl
@[simp] lemma LM{a}:0<aa.val a↔0<a:= .rfl
@[simp] lemma JY{a}:aa.of a=1↔a=1:= .rfl
@[simp] lemma I2{a}:aa.val a=1↔a=1:= .rfl
@[simp] lemma JZ{a}:aa.of a≤1↔a≤1:= .rfl
@[simp] lemma I3{a}:aa.val a≤1↔a≤1:= .rfl
@[simp] lemma J0{a}:1<aa.of a↔1<a:= .rfl
@[simp] lemma I4{a}:1<aa.val a↔1<a:= .rfl
@[simp]
lemma LN(a:rq):Order.succ (aa.of a)=aa.of (a+1):=
 rfl
lemma lt_one_iff{a:aa}:a<1↔a=0:=
 Order.lt_one_iff (α:=rq)
@[simp]
lemma one_le_iff_ne_zero{a:aa}:1≤a↔a≠0:=
 TW (α:=rq)
instance(a:aa.{u}):Sm.{u} (Co a):=Ordinal.small_Iio a
instance(a:aa.{u}):Sm.{u} (Set.Iic a):=Ordinal.small_Iic a
instance:RB (Co (0:aa)):=Set.isEmpty_Iio_zero (α:=rq)
instance:Unique (Co (1:aa)):=Ordinal.uniqueIioOne
@[simp]
lemma yq:
  (default:Co (1:aa))=⟨0,zero_lt_one' aa⟩:=
 rfl
lemma bddAbove_of_small(s:Se aa.{u})[hs:Sm.{u} s]:BddAbove s:=
 @Sn s hs
lemma le_iSup{ι:Type*}(f:ι→aa.{u})[Sm.{u} ι](i:ι):f i≤ iSup f:=
 Ordinal.le_iSup f i
lemma iSup_le_iff{ι:Type*}{f:ι→aa.{u}}{a:aa.{u}}[Sm.{u} ι]:
  ⨆i,f i≤a↔∀i,f i≤a:=
 T8
lemma lt_iSup_iff{ι:Type*}[Sm.{u} ι](f:ι→aa.{u}){x}:
  x<⨆i,f i↔∃i,x<f i:=
 Ordinal.lt_iSup_iff
lemma iSup_eq_zero_iff{ι:Type*}[Sm.{u} ι]{f:ι→aa.{u}}:
  ⨆i,f i=0↔∀i,f i=0:=
 Ordinal.iSup_eq_zero_iff
variable{a b c d a' b' c':aa.{u}}
def Bk(a b:aa.{u}):aa.{u}:=
 max (⨆x:Co a,succ (Bk x.1 b)) (⨆x:Co b,succ (Bk a x.1))
termination_by (a,b)
decreasing_by all_goals cases x;decreasing_tactic
instance:Add aa:=⟨Bk⟩
lemma vk(a b:aa):
  a+b=max (⨆x:Co a,succ (x.1+b)) (⨆x:Co b,succ (a+x.1)):=by
 change Bk ..=_
 rw[Bk]
 rfl
lemma mc:a<b+c↔(∃b'<b,a≤b'+c)∨∃c'<c,a≤b+c':=by
 rw[vk]
 simp[aa.lt_iSup_iff]
lemma add_le_iff:b+c≤a↔(∀b'<b,b'+c<a)∧∀c'<c,b+c'<a:=by
 rw[←QF,mc]
 simp
instance:AddLeftStrictMono aa where
 elim _a _b _c h:=mc.2 (.inr ⟨_,h,L2⟩)
instance:AddRightStrictMono aa where
 elim _a _b _c h:=mc.2 (.inl ⟨_,h,L2⟩)
instance:AddLeftMono aa:=
 addLeftMono_of_addLeftStrictMono _
instance:AddRightMono aa:=
 addRightMono_of_addRightStrictMono _
lemma vl(a b:aa):a+b=b+a:=by
 rw[vk,vk,max_comm]
 congr with x<;>cases x<;>exact H3 _ (vl ..)
termination_by (a,b)
lemma vm(a:aa):a+0=a:=by
 rw[vk,ciSup_of_empty fun _:Co 0↦_,max_bot_right]
 convert iSup_succ a with x
 cases x
 exact vm _
termination_by a
lemma rk(f:aa.{u}→aa.{u})(h:Monotone f):
  ⨆x:Co (a+b),f x=max (⨆a':Co a,f (a'.1+b)) (⨆b':Co b,f (a+b'.1)):=by
 apply(max_le _ _).antisymm'
 ·rw[iSup_le_iff]
  rintro⟨i,hi⟩
  obtain⟨x,hx,hi⟩ | ⟨x,hx,hi⟩:=mc.1 hi
  ·exact le_max_of_le_left ((h hi).trans<| le_iSup (fun x:Co a↦_) ⟨x,hx⟩)
  ·exact le_max_of_le_right ((h hi).trans<| le_iSup (fun x:Co b↦_) ⟨x,hx⟩)
 all_goals
  refine csSup_le_csSup' (bddAbove_of_small _) fun _↦ ?_
  aesop
lemma x4(a b c:aa):a+b+c=a+(b+c):=by
 rw[vk,vk a (b+c)]
 rw[rk (fun _↦succ _) (succ_mono.comp add_right_mono),
  rk (fun _↦succ _) (succ_mono.comp add_left_mono),max_assoc]
 congr with x<;>cases x<;>exact H3 _ (x4 ..)
termination_by (a,b,c)
instance:AddCommMonoid aa where
 add_zero:=vm
 zero_add x:=by rw[vl,vm]
 add_comm:=vl
 add_assoc:=x4
 nsmul:=nsmulRec
instance:IsOrderedCancelAddMonoid aa where
 add_le_add_left _ _:=Rj
 le_of_add_le_add_left a b c h:=by
  by_contra! h'
  exact h.not_gt (Qb h' a)
lemma Dp:a≤b+a:=by simp
lemma vn:a≤a+b:=by simp
@[simp]
lemma oP:a+b=0↔a=0∧b=0:=by
 refine⟨fun h↦ ?_, ?_⟩
 ·repeat rw[←le_zero_iff]
  exact⟨vn.trans_eq h,Dp.trans_eq h⟩
 ·simp+contextual
lemma uo(a:aa):succ a=a+1:=by
 rw[vk,ciSup_unique (s:=fun _:Co 1↦_),yq,PY,
  Q0,max_eq_right_iff,iSup_le_iff]
 rintro⟨i,hi⟩
 rwa[←uo,succ_le_succ_iff,succ_le_iff]
termination_by a
instance:SuccAddOrder aa:=⟨by exact uo⟩
@[simp] lemma k0(a:rq):of (a+1)=of a+1:=Tx _
@[simp] lemma pj(a:aa):val (a+1)=val a+1:=(Tx a).symm
instance:AddMonoidWithOne aa where
 natCast n:=of n
 natCast_succ n:=by simp
@[simp] lemma Bl(n:ℕ):of n=n:=rfl
@[simp] lemma tE(n:ℕ):val n=n:=rfl
@[simp] lemma ER{a:ℕ}{b:rq}:a≤of b↔a≤b:= .rfl
@[simp] lemma ES{a:ℕ}{b:rq}:a<of b↔a<b:= .rfl
@[simp] lemma ET{a:ℕ}{b:rq}:a=of b↔a=b:= .rfl
@[simp] lemma Ek{a:ℕ}{b:aa}:a≤val b↔a≤b:= .rfl
@[simp] lemma El{a:ℕ}{b:aa}:a<val b↔a<b:= .rfl
@[simp] lemma Em{a:ℕ}{b:aa}:a=val b↔a=b:= .rfl
@[simp] lemma EU{a:rq}{b:ℕ}:of a≤b↔a≤b:= .rfl
@[simp] lemma EV{a:rq}{b:ℕ}:of a<b↔a<b:= .rfl
@[simp] lemma EW{a:rq}{b:ℕ}:of a=b↔a=b:= .rfl
@[simp] lemma En{a:aa}{b:ℕ}:val a≤b↔a≤b:= .rfl
@[simp] lemma Eo{a:aa}{b:ℕ}:val a<b↔a<b:= .rfl
@[simp] lemma Ep{a:aa}{b:ℕ}:val a=b↔a=b:= .rfl
lemma lt_omega0{o:aa}:o<of .omega0↔∃n:ℕ,o=n:=
 Rq
lemma natCast_lt_omega0(n:ℕ):n<of .omega0:=
 SN n
instance:CharZero aa where
 cast_injective m n h:=by
  apply_fun val at h
  simpa using h
lemma y4(a b:rq):a+b≤val (of a+of b):=by
 induction b using TL with
 | zero=>simp
 | add_one c IH=>simpa[←GE]using Rj IH 1
 | limit c hc IH=>
  rw[(QR a).apply_of_isSuccLimit hc,T8]
  rintro⟨i,hi⟩
  exact(IH i hi).trans (PW hi.le (of a))
lemma Dq(a b:aa):of (a.val+b.val)≤a+b:=
 y4 ..
def z0(a b:aa.{u}):aa.{u}:=
 sInf {c | ∀a'<a,∀b'<b,z0 a' b+z0 a b'<c+z0 a' b'}
termination_by (a,b)
instance:Mul aa:=⟨z0⟩
lemma y5(a b:aa):
  a*b=sInf {c | ∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b'}:=by
 change z0 ..=_
 rw[z0]
 rfl
lemma AJ(a b:aa.{u}):
  {c:aa.{u} | ∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b'}.Nonempty:=by
 obtain⟨c,hc⟩:BddAbove ((fun x↦x.1*b+a*x.2)'' Co a×ˢ Co b):=
  bddAbove_of_small _
 exact⟨_,fun x hx y hy↦
  (lt_succ_of_le<| hc<| QH _<| Set.mk_mem_prod hx hy).trans_le vn⟩
lemma md(ha:a'<a)(hb:b'<b):a'*b+a*b'<a*b+a'*b':=by
 rw[y5 a b]
 exact csInf_mem (AJ a b) a' ha b' hb
lemma yr(ha:a'≤a)(hb:b'≤b):a'*b+a*b'≤a*b+a'*b':=by
 obtain rfl | ha:=ha.eq_or_lt;·rfl
 obtain rfl | hb:=hb.eq_or_lt;·rw[P7]
 exact(md ha hb).le
lemma lt_mul_iff:c<a*b↔∃a'<a,∃b'<b,c+a'*b'≤a'*b+a*b':=by
 refine⟨fun h↦ ?_,fun⟨a',ha,b',hb,h⟩↦ ?_⟩
 ·rw[y5]at h
  simpa using notMem_of_lt_csInf h ⟨0,fun _ _=>bot_le⟩
 ·rw[←add_lt_add_iff_right]
  exact h.trans_lt (md ha hb)
lemma ys:a*b≤c↔∀a'<a,∀b'<b,a'*b+a*b'<c+a'*b':=by
 simpa using lt_mul_iff.not
lemma jt(a b:aa):a*b=b*a:=by
 rw[y5,y5]
 congr with x;constructor<;>intro H c hc d hd
 ·rw[P7,←jt,←jt a,←jt d]
  exact H _ hd _ hc
 ·rw[P7,jt,jt c,jt c]
  exact H _ hd _ hc
termination_by (a,b)
instance:CommMagma aa where
 mul_comm:=jt
lemma Ck(a:aa):a*0=0:=by
 rw[←le_zero_iff,ys]
 simp
instance:MulZeroClass aa where
 mul_zero:=Ck
 zero_mul a:=by rw[jt,Ck]
lemma y6(a:aa):a*1=a:=by
 rw[y5]
 refine(H3 sInf (RA fun x=> ?_)).trans csInf_Ici
 refine⟨fun H↦le_of_forall_lt (a:=a) fun c hc↦ ?_,fun ha c hc↦ ?_⟩
 ·simpa[y6 c]using H c hc
 ·simpa[y6 c]using hc.trans_le ha
termination_by a
instance:MulZeroOneClass aa where
 mul_one:=y6
 one_mul a:=by rw[jt,y6]
instance:PosMulStrictMono aa where
 mul_lt_mul_of_pos_left a ha b c h:=lt_mul_iff.2 ⟨0,ha,b,h,by simp⟩
instance:MulPosStrictMono aa where
 mul_lt_mul_of_pos_right a ha b c h:=lt_mul_iff.2 ⟨b,h,0,ha,by simp⟩
instance:MulLeftMono aa where
 elim a b c h:=by
  obtain rfl | h₁:=h.eq_or_lt;·simp
  obtain rfl | h₂:=eq_zero_or_pos a;·simp
  exact(R5 h₁ h₂).le
instance:MulRightMono aa where
 elim a b c h:=by convert RR h a using 1<;>exact PX ..
lemma iB(a b c:aa):a*(b+c)=a*b+a*c:=by
 refine PV (ys.2 fun a' ha d hd=> ?_)
  (add_le_iff.2 ⟨fun d hd=> ?_,fun d hd=> ?_⟩)
 ·rw[iB]
  rcases mc.1 hd with(⟨b',hb,hd⟩ | ⟨c',hc,hd⟩)
  ·have:=Tv (md ha hb) (yr ha.le hd)
   rw[iB,iB]at this
   grind
  ·have:=S0 (yr ha.le hd) (md ha hc)
   rw[iB,iB]at this
   grind
 ·rcases lt_mul_iff.1 hd with⟨a',ha,b',hb,hd⟩
  have:=S0 hd (md ha (Rw hb c))
  rw[iB,iB,iB a']at this
  grind
 ·rcases lt_mul_iff.1 hd with⟨a',ha,c',hc,hd⟩
  have:=Tv (md ha (Qb hc b)) hd
  rw[iB,iB,iB a']at this
  grind
termination_by (a,b,c)
instance:Distrib aa where
 left_distrib:=iB
 right_distrib a b c:=by rw[PX,iB,PX,PX c]
lemma tS(ha:a'<a)(hb:b'<b)(hc:c'<c):
  a'*b*c+a*b'*c+a*b*c'+a'*b'*c'<
   a*b*c+a'*b'*c+a'*b*c'+a*b'*c':=by
 simpa only[Qo,←GE]using md (md ha hb) hc
lemma Bm{a' b' c':aa}(ha:a'<a)(hb:b'<b)(hc:c'<c):
  a'*(b*c)+a*(b'*c)+a*(b*c')+a'*(b'*c')<
   a*(b*c)+a'*(b'*c)+a'*(b*c')+a*(b'*c'):=by
 simp only[PX _ (_*_)]
 convert tS hb hc ha using 1<;>abel_nf
lemma B4:d<a*b*c↔∃a'<a,∃b'<b,∃c'<c,
  d+a'*b'*c+a'*b*c'+a*b'*c'≤
   a'*b*c+a*b'*c+a*b*c'+a'*b'*c':=by
 refine⟨fun h↦ ?_,fun⟨a',ha,b',hb,c',hc,h⟩↦ ?_⟩
 ·rcases lt_mul_iff.1 h with⟨e,he,c',hc,z1⟩
  rcases lt_mul_iff.1 he with⟨a',ha,b',hb,CP⟩
  refine⟨a',ha,b',hb,c',hc, ?_⟩
  have:=QX z1 (yr CP hc.le)
  simp only[Qo,GE]at this
  rw[RN,RN d,RN,Tu,
   RN (a*b'*c),RN (a'*b*c),RN (a*b*c'),
   Tu,RN (a*b*c'),RN (a*b*c')]at this
  simpa only[GE]
 ·have:=h.trans_lt (tS ha hb hc)
  repeat rw[add_lt_add_iff_right]at this
  assumption
lemma x5:a*b*c≤d↔∀a'<a,∀b'<b,∀c'<c,
  a'*b*c+a*b'*c+a*b*c'+a'*b'*c'<
   d+a'*b'*c+a'*b*c'+a*b'*c':=by
 simpa using B4.not
lemma Bn:a*(b*c)≤d↔∀a'<a,∀b'<b,∀c'<c,
  a'*(b*c)+a*(b'*c)+a*(b*c')+a'*(b'*c')<
   d+a'*(b'*c)+a'*(b*c')+a*(b'*c'):=by
 simp only[PX _ (_*_),x5]
 constructor<;>intro h a' ha b' hb c' hc
 ·convert h b' hb c' hc a' ha using 1<;>abel_nf
 ·convert h c' hc a' ha b' hb using 1<;>abel_nf
lemma vo(a b c:aa):a*b*c=a*(b*c):=by
 apply PV
 ·rw[x5]
  intro a' ha b' hb c' hc
  repeat rw[vo]
  exact Bm ha hb hc
 ·rw[Bn]
  intro a' ha b' hb c' hc
  repeat rw[←vo]
  exact tS ha hb hc
termination_by (a,b,c)
instance:CommSemiring aa where
 mul_assoc:=vo
instance:SG aa where
lemma CQ(a b:rq):a*b≤val (of a*of b):=by
 induction b using TL with
 | zero=>simp
 | add_one c IH=>simpa[mul_add_one]using(add_left_mono IH).trans (y4 ..)
 | limit c hc IH=>
  obtain rfl | ha:=eq_zero_or_pos a
  ·simp
  ·rw[(Td ha).apply_of_isSuccLimit hc,T8]
   rintro⟨i,hi⟩
   exact(IH i hi).trans (RR hi.le (of a))
lemma Dr(a b:aa):of (a.val*b.val)≤a*b:=
 CQ ..
end aa
end
open _root_ renaming aa.of->Uf,aa.val->Uk,aa.bx->Ul,aa.natCast_lt_omega0->Ut,aa.e4->Uy,
 aa.lt_omega0->UC,aa.jm->UY
section
open Set ah
namespace aa
def pU(o:aa.{u}):ah.{u}:=
 (Ue (Ug (.range fun(⟨x,_⟩:Co o)↦pU x) (∅)) ⟨⟩)
termination_by o
lemma vq(o:aa):o.pU=(Ue (Ug (pU '' Co o) (∅)) ⟨⟩):=by
 rw[pU];simp[TE]
lemma oe(o:aa):(Uh .left o.pU)=pU '' Co o:=by
 rw[vq];exact bn ..
lemma rl(o:aa):(Uh .right o.pU)=∅:=by
 rw[vq];exact bc ..
lemma r2:St pU:=by
 refine fun a b h↦lt_of_le_not_ge ?_ (tA ?_)
 ·rw[a2]
  simpa[oe,rl]using
   fun c hc↦(r2 (hc.trans h)).not_ge
 ·rw[oe]
  exact⟨a,h,rfl⟩
termination_by a=>a
def aI:aa.{u}↪o ah.{u}:=
 .ofStrictMono aa.pU r2
instance:Coe aa ah where
 coe x:=aI x
lemma Ds (o:aa):o.aI=(Ue (Ug (aI '' Co o) (∅)) ⟨⟩):=
 vq o
@[simp]
lemma jV(o:aa):(Uh .left o.aI)=aI '' Co o:=
 oe o
@[simp]
lemma jn(o:aa):(Uh .right o.aI)=∅:=
 rl o
lemma e5{a b:aa}(h:a<b):
  a.aI∈(Uh .left b.aI):=by
 simpa
@[simp] lemma sn:aI 0=0:=by refine U8 fun p↦ ?_;cases p<;>simp
@[simp] lemma Dt:aI 1=1:=by refine U8 fun p↦ ?_;cases p<;>simp
lemma nk(a b:aa):(AB (· ≤·) ((a+b).aI) (a.aI+b.aI)):=by
 rw[AB,a2,a2]
 simp only[jV,Qz,CO,mc,eC,jn,
  forall_mem_empty,and_true]
 refine⟨?_,⟨fun _↦ ?_,fun _↦ ?_⟩⟩
 ·rintro c (⟨d,_,hd⟩ | ⟨d,_,hd⟩)
  all_goals
  ·rw[←aI.le_iff_le]at hd
   apply(hd.trans_lt _).not_ge
   grw [nk]
   simpa
 all_goals
  grw [←nk]
  simp
termination_by (a,b)
lemma nm(a b:aa):(AB (· ≤·) ((a*b).aI) (a.aI*b.aI)):=by
 rw[AB,a2,a2]
 simp only[jV,Qz,CO,lt_mul_iff,TR,and_imp,
  cq,aM,Qp,UW,aD.Dj,jn,forall_mem_empty,
  implies_true,aD.Ci,aD.pe,and_true,aD.rh]
 refine⟨fun e c hc d hd he↦ ?_,fun c hc d hd↦ ?_⟩
 ·grw [←aI.le_iff_le,nk,nk]at he
  rw[←add_le_add_iff_right (aI (c*d))]
  apply mt he.trans'
  grw [nm,nm,nm,←ah.le_sub_iff_add_le]
  exact tA<| c5
   (e5 hc) (e5 hd)
 ·grw [←Qp,ah.le_sub_iff_add_le,←nm,←nm,←nm,
   ←nk,←nk,aI.le_iff_le,not_le]
  exact md hc hd
termination_by (a,b)
end aa
end
section
open aa Order Set
namespace ah
def af(x:ah.{u}):aa.{u}:=
 ⨆p,⨆y:x.aF p,af y+1
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
lemma mz{x:ah}{o:aa}:o<x.af↔
  ∃p y,y∈x.aF p∧o≤y.af:=by
 rw[af]
 simp[aa.lt_iSup_iff]
lemma rL{x:ah}{o:aa}:x.af≤o↔
  ∀p,∀y∈x.aF p,y.af<o:=by
 simpa using mz.not
lemma AK(x:ah):af x=
  max (⨆y:(Uh .left x),y.1.af+1) (⨆y:(Uh .right x),y.1.af+1):=by
 apply TY
 simp[mz,aa.lt_iSup_iff]
lemma cf{p:aD}{x y:ah}(hy:y∈x.aF p):
  y.af<x.af:=
 mz.2 ⟨p,y,hy,L2⟩
lemma nn{x y:ah}(hy:aN y x):
  y.af<x.af:=by
 induction x using lA with | ind x ih
 obtain⟨p,z,hz,hy⟩:=ma.1 hy
 obtain rfl | hy:=dM.1 hy
 ·exact cf hz
 ·exact(ih p z hz hy).trans (cf hz)
lemma ju{x y:ah}(hy:dC y x):
  y.af≤x.af:=by
 obtain rfl | hy:=dM.1 hy
 ·rfl
 ·exact(nn hy).le
lemma mA(s t:Se ah.{u})[Sm.{u} s][Sm.{u} t]:
  af (Ue (Ug s t) ⟨⟩)=
   max (sSup ((fun x=>af x+1)'' s)) (sSup ((fun x=>af x+1)'' t)):=by
 rw[AK,bn,bc]
 simp[iSup,TE]
lemma z2(st:aD→Se ah.{u})
  [Sm.{u} (st .left)][Sm.{u} (st .right)]:
  af (Ue st ⟨⟩)=sSup ((fun x=>af x+1)'' iUnion st):=by
 rw[dB,mA,Set.image_iUnion,
  ←Set.sUnion_range,aD.Dh,sUnion_pair,
  csSup_union' (bddAbove_of_small _) (bddAbove_of_small _)]
@[simp]
lemma cK{x:ah}:af x=0↔x=0:=by
 rw[af]
 simp[iSup_eq_zero_iff,ah.ext_iff,S5]
@[simp] lemma d3:af 0=0:=by simp
@[simp] lemma ss:af 1=1:=by rw[Hp,mA];simp
@[simp]
lemma bg(x:ah):(-x).af=x.af:=by
 refine TY fun y↦ ?_
 simp_rw[mz,zW,aD.exists]
 rw[or_comm]
 congr! 3
 all_goals
  dsimp;rw[SA]
  intro h
  rw[bg]
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
@[simp]
lemma z3(o:aa):o.aI.af=o:=by
 rw[Ds,mA,image_empty,csSup_empty,max_bot_right,Q4]
 conv_rhs=>rw[←iSup_succ o,←sSup_range]
 simp_rw[←TE,Tx]
 congr!
 rw[z3]
termination_by o
lemma r3(x:ah):x≤x.af.aI:=by
 rw[a2]
 refine⟨fun y hy↦((r3 y).trans_lt ?_).not_ge, ?_⟩
 ·simpa using cf hy
 ·simp
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
@[simp]
lemma su(x y:ah):(x+y).af=x.af+y.af:=by
 refine TY fun o↦ ?_
 simp_rw[mc,mz,aD.exists,zX,
  or_and_right,exists_or]
 refine .trans ?_ or_or_or_comm
 congr! 2
 all_goals
  constructor
  ·rintro⟨z,hz,xH⟩
   refine⟨_,⟨z,hz,L2⟩, ?_⟩
   rwa[←su]
  ·rintro⟨a,⟨⟨z,hz,xH⟩,ha⟩⟩
   use z,hz
   rw[su]
   apply ha.trans
   first | exact Rj xH _ | exact PW xH _
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
@[simp]
lemma gJ:∀n:ℕ,af n=n
 | 0=>d3
 | n+1=>by simp_rw[Rz,su,gJ,ss]
@[simp]
lemma lD(n:ℤ):af n=n.natAbs:=by
 induction n using Tz with
 | nat n=>rw[As,RL,gJ]
 | neg ih n=>rw[intCast_neg,bg,Th,ih]
instance mU(o:aa.{u}):Sm.{u} {x | af x<o}:=by
 induction o using T0 with
 | succ o _ ih=>
  apply QP
   (s:=Fg fun s:Se {x | af x<o}×Se {x | af x<o}↦
     ((Ue (Ug s.1 (↑s.2)) ⟨⟩):ah))
  refine fun x hx↦⟨((↑) ⁻¹' (Uh .left x),(↑) ⁻¹' (Uh .right x)), ?_⟩
  simp_rw[TJ,rL]at hx
  refine U8 fun p↦ ?_;cases p<;>simp[image_preimage_eq_inter_range]<;>exact hx _
 | isSuccPrelimit o ho ih=>
  convert@small_biUnion _ _ (Co o) _ (fun i _=>{x:ah.{u} | x.af< i}) ih
  ext x
  rw[SL,ho.lt_iff_exists_lt]
  simp[RK]
instance mV(o:aa.{u}):Sm.{u} {x | af x≤o}:=by
 simpa using mU (o+1)
def gg:ℕ→Finset ah.{u}
 | 0=>{0}
 | n+1=>((gg n).powerset×ˢ (gg n).powerset).map
  ⟨fun a=>(Ue (Ug a.1 a.2) ⟨⟩),fun a b hab=>by aesop⟩
@[simp] lemma D6:gg 0={0}:=(rfl)
lemma uq{x:ah}{n:ℕ}:x∈gg (n+1)↔
  ∃l r,(l⊆gg n∧r⊆gg n)∧(Ue (Ug l r) ⟨⟩)=x:=by
 simp[gg]
 rfl
@[simp]
lemma Er{x:ah}{n:ℕ}:x∈gg n↔x.af≤n:=by
 induction n generalizing x with
 | zero=>simp
 | succ n IH=>
  simp_rw[uq,rL,Finset.subset_iff,Rz,
   ←Tx,TJ,IH]
  constructor
  ·aesop
  ·intro p
   have hx (p):x.aF p⊆gg n:=by cases p<;>simp_all[subset_def]
   classical have(p:aD):=Set.fintypeSubset _ (hx p)
   use (Uh .left x).toFinset,(Uh .right x).toFinset
   aesop
lemma kv{x:ah}:x.Short↔x.af<of .omega0:=by
 refine⟨fun h↦ ?_, ?_⟩
 ·have(p:aD) (y:x.aF p):∃n:ℕ,af y=n:=by
   rw[←UC,←kv]
   exact .av y.2
  choose f hf using this
  obtain⟨n,hn⟩:=(finite_iUnion fun p=>finite_range (f p)).exists_le
  apply lt_of_le_of_lt _ (Ut (n+1))
  rw[rL,Rz]
  simp only[Tb,mem_range,aD.exists]at hn
  intro p y hy
  rw[hf _ ⟨y,hy⟩,Qv,Nat.cast_le]
  cases p
  exacts [hn _ (.inl ⟨_,rfl⟩),hn _ (.inr ⟨_,rfl⟩)]
 ·rw[UC,iU]
  intro⟨n,hn⟩
  apply(gg n).finite_toSet.subset fun y hy↦ ?_
  simpa using(nn hy).le.trans_eq hn
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
lemma Short.sS(x:ah)[Short x]:af x<of .omega0:=
 kv.1 ‹_›
end ah
namespace dg
def af(x:dg.{u}):aa.{u}:=
 sInf (ah.af '' (mk ⁻¹' {x}))
lemma bw(x:dg):
  ∃y:ah,UD y=x∧y.af=af x:=by
 refine csInf_mem (s:=ah.af '' (mk ⁻¹' {x})) (image_nonempty.2 ?_)
 exact⟨_,x.out_eq⟩
lemma cE(x:ah):af (mk x)≤x.af:=
 csInf_le' ⟨x,rfl,rfl⟩
instance mV(o:aa.{u}):Sm.{u} {x | af x≤o}:=by
 refine QP (s:=mk '' {x | ah.af x≤o}) fun x hx↦ ?_
 obtain⟨y,rfl,hy⟩:=bw x
 exact QH mk (hy.trans_le hx)
end dg
end
section
namespace ah
def de(x y:ah):Prop:=
 (∀z∈(Uh .left y),(¬x≤z))∧(∀z∈(Uh .right y),(¬z≤x))
lemma x6{x y:ah}(h:(AB (· ≤·) x y)):de x y:=
 ⟨fun _ hz↦mt h.ge.trans (tA hz),fun _ hz↦mt h.le.trans' (wD hz)⟩
lemma de.refl(x:ah):x.de x:=
 x6 .rfl
lemma de.antisymm{x y:ah}(h₁:de x y)(h₂:de y x):(AB (· ≤·) x y):=by
 rw[AB,a2,a2]
 exact⟨⟨h₂.1,h₁.2⟩,⟨h₁.1,h₂.2⟩⟩
@[simp]
lemma CR{x y:ah}:de (-x) (-y)↔de x y:=by
 simp[de,RK]
alias ⟨_,de.neg⟩:=CR
lemma jv{x y:ah}:
  ¬de x y↔(∃z∈(Uh .left y),x≤z)∨(∃z∈(Uh .right y),z≤x):=by
 rw[de,not_and_or];simp
lemma de.congr{x y z:ah}(h:(AB (· ≤·) x y))(hx:x.de z):y.de z:=by
 constructor<;>intro w hw<;>grw [←h]
 exacts [hx.1 w hw,hx.2 w hw]
lemma de.eu{x y:ah}(hx:x.de y)
  (hl:∀z∈(Uh .left x),∃w∈(Uh .left y),z≤w)(hr:∀z∈(Uh .right x),∃w∈(Uh .right y),w≤z):(AB (· ≤·) x y):=
 ⟨si hx.2 hl,sP hx.1 hr⟩
lemma de.qM{x y:ah}(a:ah)(h:(AB (· ≤·) x a))(hx:x.de y)
  (hl:∀z∈(Uh .left a),∃w∈(Uh .left y),z≤w)(hr:∀z∈(Uh .right a),∃w∈(Uh .right y),w≤z):(AB (· ≤·) x y):=
 h.trans<| de.eu (hx.congr h) hl hr
lemma de.gh{x y:ah}[ai x](hx:x.de y)
  (h:∀p,∀z∈x.aF p,¬z.de y):(AB (· ≤·) x y):=by
 simp_rw[jv]at h
 apply hx.eu
 ·refine fun z hz↦(h _ z hz).resolve_right ?_
  rintro⟨w,hw,Cl⟩
  exact hx.2 w hw<| Cl.trans (ai.dm hz).le
 ·refine fun z hz↦(h _ z hz).resolve_left ?_
  rintro⟨w,hw,Cl⟩
  exact hx.1 w hw<| (ai.cR hz).le.trans Cl
lemma de.jw{x y:ah}[ai x](hx:x.de y)
  (H:∀z,ai z→z.de y→x.af≤z.af):(AB (· ≤·) x y):=
 hx.gh
  fun _ z hz h↦(cf hz).not_ge<| H z (.av hz) h
lemma de.kx{x y:ah}[ai x](hx:x.de y):
  ∃z,dC z x∧(AB (· ≤·) z y):=by
 induction x using lA generalizing ‹ai x›with | ind x ih
 by_cases! hm:∀p,∀z∈x.aF p,¬z.de y
 ·exact⟨x, .rfl,hx.gh hm⟩
 obtain⟨p,z,sT,hz⟩:=hm
 have:=Ui sT
 obtain⟨w,Cl,hw⟩:=ih p z sT hz
 exact⟨w,Cl.trans (.av sT),hw⟩
@[simp]
lemma D7{x:ah}:de 0 x↔(AB (· ≤·) x 0):=
 ⟨fun hx↦(hx.gh<| by simp).symm,fun h↦x6 h.symm⟩
lemma y7{x:ah}(hx:de 1 x)(h:¬(AB (· ≤·) x 0)):(AB (· ≤·) x 1):=by
 apply(hx.gh _).symm
 simpa
end ah
open ah
def aq:Type (u+1):=
 TG (Sp ai) (· ≤·)
namespace aq
def mk(x:ah)[h:ai x]:aq:=Quotient.mk _ ⟨x,h⟩
lemma b9{x y:ah}[ai x][ai y]:mk x=mk y↔(AB (· ≤·) x y):=Quotient.eq
alias ⟨_,kL⟩:=b9
lemma ind{motive:aq→Prop}(mk:∀y [ai y],motive (mk y))(x:aq):
  motive x:=Quotient.ind (fun h↦@mk _ h.2) x
def out(x:aq):ah:=(Quotient.out x).1
@[simp] instance(x:aq):ai x.out:=(Quotient.out x).2
@[simp] lemma out_eq(x:aq):mk x.out=x:=Quotient.out_eq x
instance:Zero aq:=⟨mk 0⟩
instance:One aq:=⟨mk 1⟩
instance:NatCast aq:=⟨fun n=>mk n⟩
instance:IntCast aq:=⟨fun n=>mk n⟩
instance:Add aq where
 add:=S4 (fun a b↦⟨a.1+b.1,Q5⟩) fun _ _ h₁ _ _ h₂↦sM h₁ h₂
instance:Neg aq where
 neg:=Sc (fun a↦⟨-a.1,Q5⟩) fun _ _↦xy
instance:Sub aq where
 sub:=S4 (fun a b↦⟨a.1-b.1,Q5⟩) fun _ _ h₁ _ _ h₂↦Cj h₁ h₂
instance:NSMul aq where
 nsmul n:=Sc (fun a↦⟨n•a.1,Q5⟩) fun _ _↦wG
instance:ZSMul aq where
 zsmul n:=Sc (fun a↦⟨n•a.1,Q5⟩) fun _ _↦Ar
instance:Sj aq:=
 inferInstanceAs (Sj (TG ..))
instance:L1 aq where
 le_total:=by rintro⟨x⟩ ⟨y⟩;exact ai.le_total x y
 toDecidableLE:=Classical.decRel _
instance:AddCommGroupWithOne aq where
 zero_add:=by rintro⟨x⟩;change mk (0+x)=mk x;simp_rw[Qk]
 add_zero:=by rintro⟨x⟩;change mk (x+0)=mk x;simp_rw[PY]
 add_comm:=by rintro⟨x⟩ ⟨y⟩;change mk (x+y)=mk (y+x);simp_rw[P7]
 add_assoc:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;change mk (x+y+z)=mk (x+(y+z));simp_rw[GE]
 neg_add_cancel:=by rintro⟨a⟩;exact kL (q9 _)
 nsmul_zero:=by rintro⟨a⟩;rfl
 nsmul_succ:=by rintro n ⟨a⟩;rfl
 zsmul_zero':=by rintro⟨a⟩;rfl
 zsmul_succ':=by rintro n ⟨a⟩;rfl
 zsmul_neg':=by rintro n ⟨a⟩;rfl
 sub_eq_add_neg:=by rintro⟨a⟩ ⟨b⟩;rfl
instance:IsOrderedAddMonoid aq where
 add_le_add_left:=by rintro⟨a⟩ ⟨b⟩ h ⟨c⟩;exact Rj (α:=ah) h _
@[simp] lemma vi:mk 0=0:=rfl
@[simp] lemma mk_one:mk 1=1:=rfl
@[simp] lemma eD(x y:ah)[ai x][ai y]:mk (x+y)=mk x+mk y:=rfl
@[simp] lemma Ec(x:ah)[ai x]:mk (-x)=-mk x:=rfl
@[simp] lemma ji(x y:ah)[ai x][ai y]:mk (x-y)=mk x-mk y:=rfl
@[simp] lemma sR(n:Nat)(x:ah)[ai x]:mk (n•x)=n•mk x:=rfl
@[simp] lemma Ge(n:Int)(x:ah)[ai x]:mk (n•x)=n•mk x:=rfl
@[simp] lemma bd{x y:ah}[ai x][ai y]:mk x≤ mk y↔x≤y:= .rfl
@[simp] lemma mk_lt_mk{x y:ah}[ai x][ai y]:mk x< mk y↔x<y:= .rfl
lemma wK:St out:=fun _↦by simp[←mk_lt_mk]
@[simp] lemma I5{x y:aq}:x.out≤y.out↔x≤y:=wK.le_iff_le
@[simp] lemma I6{x y:aq}:x.out<y.out↔x<y:=wK.lt_iff_lt
@[simp]
lemma Ed(n:ℕ):mk n=n:=rfl
@[simp]
lemma Ee(n:ℤ):mk n=n:=rfl
instance:ZeroLEOneClass aq where
 zero_le_one:=zero_le_one (α:=ah)
instance:NeZero (1:aq) where
 out:=by apply RH;exact ah.zero_lt_one
instance:Nontrivial aq:=
 ⟨_,_,zero_ne_one⟩
def iV:aq↪o dg where
 toFun:=Quotient.lift (fun x↦ .mk x) fun _ _↦dg.kL
 inj' x y:=by
  induction x using Quotient.ind;induction y using Quotient.ind
  change UD _=UD _→mk _=mk _
  simp[dg.b9,b9]
 map_rel_iff':=by rintro⟨_⟩ ⟨_⟩;rfl
@[simp] lemma qN(x:ah)[ai x]:iV (mk x)= .mk x:=rfl
@[simp] lemma Ii:iV 0=0:=rfl
@[simp] lemma I7:iV 1=1:=rfl
@[simp]
lemma vr(x:aq):UD x.out=x.iV:=by
 conv_rhs=>rw[←out_eq x,qN]
lemma tT{a b:aq}:iV a≤ iV b↔a≤b:=by simp
lemma Bo{a b:aq}:iV a=iV b↔a=b:=by simp
def CS:aq→+o dg where
 toFun:=iV
 map_zero':=rfl
 map_add':=by rintro⟨_⟩ ⟨_⟩;rfl
 monotone':=iV.monotone
@[simp]
lemma Es (x y:aq):iV (x+y)=iV x+iV y:=
 CS.map_add x y
instance:aL aq.{u} (fun st↦∀x∈st left,∀y∈st right,x<y) where
 ofSets st H _ _:=@mk (Ue (fun p↦out '' st p) ⟨⟩) (.mk (by aesop) (by simp))
lemma kZ{st:aD→Se aq.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]
  {H:∀x∈st left,∀y∈st right,x<y}:
  (Ue st (by first | trivial | assumption | aesop))=@mk (Ue (fun p↦out '' st p) ⟨⟩) (.mk (by aesop) (by simp)):=
 rfl
lemma dD{s t:Se aq.{u}}[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}:
  (Ue (Ug s t) (by first | trivial | assumption | aesop))=@mk (Ue (Ug (out '' s) (out '' t)) ⟨⟩) (.mk (by aesop) (by simp)):=by
 rw[kZ]
 rw! [dB]
 rfl
lemma np(st:aD→Se aq.{u})[Sm.{u} (st left)][Sm.{u} (st right)]
  {H:∀x∈st left,∀y∈st right,x<y}:
  iV (Ue st (by first | trivial | assumption | aesop))=(Ue (fun p↦iV '' st p) ⟨⟩):=by
 change iV (@mk _ (_))=_
 simp_rw[qN,dg.nj,Q4,vr]
@[simp]
lemma x7(s t:Se aq.{u})[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}:
  iV (Ue (Ug s t) (by first | trivial | assumption | aesop))=(Ue (Ug (iV '' s) (iV '' t)) ⟨⟩):=by
 rw[np]
 congr;aesop
lemma nj{st:aD→Se ah.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]{H:ai (Ue st ⟨⟩)}:
  mk (Ue st ⟨⟩)=
   (Ue (fun p↦ .range fun x:st p↦mk x (h:=H.av (p:=p) (by simp))) (by have:=@H.g2;aesop)):=by
 change _=@mk _ (_)
 simp_rw[←Bo,qN,dg.nj]
 congr;aesop
lemma ph{s t:Se ah.{u}}[Sm.{u} s][Sm.{u} t]{H:ai (Ue (Ug s t) ⟨⟩)}:
  mk (Ue (Ug s t) ⟨⟩)=
   (Ue (Ug (.range fun x:s↦mk x (h:=H.av (p:=left) (by simp))) (.range fun x:t↦mk x (h:=H.av (p:=right) (by simp)))) (by have:=@H.g2;aesop)):=by
 rw[nj]
 congr!;aesop
lemma pV{st:aD→Se aq.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]
  {H:∀x∈st .left,∀y∈st .right,x<y}{x:aq}(hx:x∈st .left):
  x<(Ue st (by first | trivial | assumption | aesop)):=by
 rw[QK,←tT,np]
 exact dg.vj (QH _ hx)
lemma pk{st:aD→Se aq.{u}}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]
  {H:∀x∈st .left,∀y∈st .right,x<y}{x:aq}(hx:x∈st .right):
  (Ue st (by first | trivial | assumption | aesop))<x:=by
 rw[QK,←tT,np]
 exact dg.um (QH _ hx)
lemma bQ{s t:Se aq.{u}}[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}{x:aq}(hx:x∈s):
  x<(Ue (Ug s t) (by first | trivial | assumption | aesop)):=
 pV hx
lemma bD{s t:Se aq.{u}}[Sm.{u} s][Sm.{u} t]
  {H:∀x∈s,∀y∈t,x<y}{x:aq}(hx:x∈t):
  (Ue (Ug s t) (by first | trivial | assumption | aesop))<x:=
 pk hx
lemma mJ{qx qy:aD→Se aq.{u}}
  [Sm.{u} (qx .left)][Sm.{u} (qx .right)]
  [Sm.{u} (qy .left)][Sm.{u} (qy .right)]
  {z1:∀x∈qx .left,∀y∈qx .right,x<y}
  {z1:∀x∈qy .left,∀y∈qy .right,x<y}:
  (Ue qx (by first | trivial | assumption | aesop))≤(Ue qy (by first | trivial | assumption | aesop))↔(∀z∈qx .left,z<(Ue qy (by first | trivial | assumption | aesop)))∧(∀z∈qy .right,(Ue qx (by first | trivial | assumption | aesop))<z):=by
 simp_rw[QK,←tT,np,
  dg.mJ,Qz]
lemma wL{pO qk qj pP:Se aq.{u}}
  [Sm.{u} pO][Sm.{u} qk][Sm.{u} qj][Sm.{u} pP]
  {z1:∀x∈pO,∀y∈qk,x<y}{z1:∀x∈qj,∀y∈pP,x<y}:
  (Ue (Ug pO qk) (by first | trivial | assumption | aesop))≤(Ue (Ug qj pP) (by first | trivial | assumption | aesop))↔(∀z∈pO,z<(Ue (Ug qj pP) (by first | trivial | assumption | aesop)))∧(∀z∈pP,(Ue (Ug pO qk) (by first | trivial | assumption | aesop))<z):=
 mJ
instance:DenselyOrdered aq where
 dense a b hab:=⟨(Ue (Ug {a} {b}) (by first | trivial | assumption | aesop)),
  bQ (QY a),bD (QY b)⟩
end aq
end
open _root_ renaming aq.mk_lt_mk->Uj,aq.mk->Um,aq.bd->UA,aq.b9->UF,aq.eD->UT,aq.kL->UZ,aq.ji->U2
section
open dg ah Relation WellFounded
lemma nq{P:ah→Prop}{x y:ah}:
  (∀a∈(Uh .left (x*y)),P a)↔
    (∀a∈(Uh .left x),∀b∈(Uh .left y),P (aM x y a b))∧
    (∀a∈(Uh .left (-x)),∀b∈(Uh .left (-y)),P (aM (-x) (-y) a b)):=by
 rw[cq]
 simp[B1]
lemma pl{P:ah→Prop}{x y:ah}:
  (∀a∈(Uh .right (x*y)),P a)↔
    (∀a∈(Uh .left x),∀b∈(Uh .left (-y)),P (-aM x (-y) a b))∧
    (∀a∈(Uh .left (-x)),∀b∈(Uh .left y),P (-aM (-x) y a b)):=by
 rw[cq]
 simp[xG,yk]
def P1(x y a b c d:ah):=UD (aM x y a b)<UD (aM x y c d)
def P2(cy cG y:ah):=(AB (· ≤·) cy cG)→UD (cy*y)=UD (cG*y)
def P3(cy cG kM ky:ah):=
 UD (cy*ky)+UD (cG*kM)<UD (cy*kM)+UD (cG*ky)
def P4(cy cG y:ah):=
 cy<cG→(∀a∈(Uh .left y),P3 cy cG a y)∧(∀b∈(Uh .left (-y)),P3 cy cG b (-y))
def yW(cy cG y:ah):Prop:=P2 cy cG y∧P4 cy cG y
variable{x cy cG B5 x' y kM ky Gf y' a b c d:ah.{u}}
lemma EX:P3 cy cG kM ky↔P3 kM ky cy cG:=by
 simp[P3,P7,PX]
lemma P3.trans (h₁:P3 cy cG kM ky)(h₂:P3 cG B5 kM ky):P3 cy B5 kM ky:=by
 rw[P3,←SZ (UD (cG*kM)+UD (cG*ky))]
 convert Q9 h₁ h₂ using 1<;>abel
lemma Et:P3 (-cG) (-cy) kM ky↔P3 cy cG kM ky:=by
 simp_rw[P3,Rl,dg.Ec]
 rw[←_root_.neg_lt_neg_iff]
 abel_nf
lemma Au:P2 (-cG) (-cy) y↔P2 cy cG y:=by
 simp[P2,AB,Q0]
lemma y8:P2 cy cG (-y)↔P2 cy cG y:=by
 simp[P2]
lemma Du:P4 (-cG) (-cy) y↔P4 cy cG y :=by
 simp_rw[P4,ah.neg_lt_neg_iff,Et]
lemma CT:P4 cy cG (-y)↔P4 cy cG y:=by
 rw[P4,P4,Qn,RK]
lemma y9:yW (-cG) (-cy) y↔yW cy cG y:=by rw[yW,yW,Au,Du]
lemma tU:yW cy cG (-y)↔yW cy cG y:=by rw[yW,yW,y8,CT]
inductive k1:Type (u+1)
 | P1 (x y:ah.{u}):k1
 | yW (cy cG y:ah.{u}):k1
def k1.qO:k1→Multiset ah
 | (k1.P1 x y)=>{x,y}
 | (k1.yW cy cG y)=>{cy,cG,y}
@[simp] lemma k1.G9{x y}:(k1.P1 x y).qO={x,y}:=rfl
@[simp] lemma k1.Gg{cy cG y}:(k1.yW cy cG y).qO={cy,cG,y}:=rfl
def k1.ai(a:k1):=∀x∈a.qO,x.ai
lemma k1.Bp{x y}:(k1.P1 x y).ai↔x.ai∧y.ai:=by
 simp[k1.ai,k1.qO]
lemma k1.Av{cy cG y}:
  (k1.yW cy cG y).ai↔cy.ai∧cG.ai∧y.ai:=by
 simp[k1.ai,k1.qO]
def kc:=InvImage (TransGen<| CutExpand fun x y=>∃p,x∈y.aF p) k1.qO
lemma xI:Wl kc:=
 InvImage.wf _ (Subrelation.wf (fun h=>h.elim fun _=>aN.av)
  dn).cutExpand.transGen
lemma kc.Bq{a' a}:kc a' a→a.ai→a'.ai:=
 TransGen.closed'<| @cutExpand_closed _ _
  ⟨fun _ h=>(h.elim fun _=>aN.av).irrefl⟩ _ fun h h'↦
    h'.At (h.elim fun _=>aN.av)
def za:k1→Prop
 | (k1.P1 x y)=>ai (x*y)
 | (k1.yW cy cG y)=>yW cy cG y
lemma vs{p:aD}(IH:∀a,kc a (k1.P1 x y)→za a)
  (h:x'∈x.aF p):(x'*y).ai:=
 IH (k1.P1 x' y) (SO<| cutExpand_pair_left ⟨p,h⟩)
lemma vt{p:aD}(IH:∀a,kc a (k1.P1 x y)→za a)
  (h:y'∈y.aF p):(x*y').ai:=
 IH (k1.P1 x y') (SO<| cutExpand_pair_right ⟨p,h⟩)
lemma sv{p q:aD}(IH:∀a,kc a (k1.P1 x y)→za a)
  (hx:x'∈x.aF p)(hy:y'∈y.aF q):(x'*y').ai:=
 IH (k1.P1 x' y')
  ((SO (cutExpand_pair_right ⟨q,hy⟩)).tail (cutExpand_pair_left ⟨p,hx⟩))
def FX(x y:ah):Prop:=
 ∀⦃p q cy cG y'⦄,cy∈x.aF p→cG∈x.aF q→(y'=y∨∃u,y'∈y.aF u)→yW cy cG y'
lemma Cm(IH:∀a,kc a (k1.P1 x y)→za a):FX x y:=by
 rintro p q cy cG y' h₁ h₂ (rfl | hy)<;>apply IH (.yW ..)
 on_goal 2=>refine .tail ?_ (cutExpand_pair_right hy)
 all_goals exact .single (cutExpand_double_left ⟨p,h₁⟩ ⟨q,h₂⟩)
lemma Bs (IH:∀a,kc a (k1.P1 x y)→za a):FX y x:=Cm<| by
 simpa[-Multiset.insert_eq_cons,kc,InvImage,Multiset.pair_comm]using IH
lemma vu:FX x y→FX (-x) y:=by
 intro h p q cy cG y' h₁ h₂ hy
 rw[qJ]at h₁ h₂
 exact y9.1 (h h₂ h₁ hy)
lemma tV:FX x y→FX x (-y):=by
 intro h p q cy cG y' h₁ h₂ hy
 rw[←tU]
 apply h h₁ h₂
 simpa[neg_eq_iff_eq_neg,or_comm]using hy
lemma Dv(he:(AB (· ≤·) cy B5))(h₁:P2 cy B5 kM)(Hs:P2 cy B5 Gf)(h3:P3 cy cG ky Gf):
  P1 cG kM cy ky B5 Gf:=by
 rw[P1,pT,pT,←h₁ he,←Hs he,sub_lt_sub_iff]
 convert Rw h3 (.mk (cy*kM))using 1<;>abel
lemma Gh(h₁:P3 B5 cG ky Gf)(h₂:P3 cy B5 ky kM):P1 cG kM cy ky B5 Gf:=by
 rw[P1,pT,pT,sub_lt_sub_iff,←SZ (.mk (B5*ky))]
 convert Q9 h₁ h₂ using 1<;>abel
lemma Cn[ai y](Bt:FX y x)
  (ha:a∈(Uh .left x))(hb:b∈(Uh .left y))(hd:d∈(Uh .left (-y))):P3 a x b (-d):=by
 rw[EX]
 rw[qJ]at hd
 refine((Bt hb hd (.inl rfl)).2 ?_).1 a ha
 exact ai.g2 hb hd
lemma Bu(AL:FX x y)(ha:a∈(Uh .left x))(hb:b∈(Uh .left x)):yW a b y:=
 AL ha hb (Lt rfl)
lemma r4:
  UD (aM x y a b)< -UD (aM x (-y) c d)↔P1 x y a b c (-d):=by
 simp[P1,aM,Qp,P7]
lemma sU[ai y](AL:FX x y)(Bt:FX y x){a b c d}(h:a<c)
  (ha:a∈(Uh .left x))(hb:b∈(Uh .left y))(hc:c∈(Uh .left x))(hd:d∈(Uh .left (-y))):
  UD (aM x y a b)< -UD (aM x (-y) c d):=by
 rw[r4]
 exact Gh (Cn Bt hc hb hd)<| ((Bu AL ha hc).2 h).1 b hb
lemma sw[ai x][ai y](AL:FX x y)(Bt:FX y x){a b c d}
  (ha:a∈(Uh .left x))(hb:b∈(Uh .left y))(hc:c∈(Uh .left x))(hd:d∈(Uh .left (-y))):
  UD (aM x y a b)< -UD (aM x (-y) c d):=by
 have:=Ui ha;have:=Ui hb;have:=Ui hc;have:=Ui hd
 obtain(h | h | h):=ai.pR a c
 ·exact sU AL Bt h ha hb hc hd
 ·exact r4.2 (Dv h (Bu AL ha hc).1
   (AL ha hc<| .inr ⟨right,by simpa using hd⟩).1<| Cn Bt ha hb hd)
 ·rw[←Qn y]at hb
  simpa[lt_neg]using sU (tV AL) (vu Bt) h hc hd ha hb
lemma Gi(IH:∀a,kc a (k1.P1 x y)→za a)[ai x][ai y]:
  (x*y).ai:=by
 have AL:=Cm IH
 have Bt:=Bs IH
 have Ij:=vu (tV AL)
 have Ik:=vu (tV Bt)
 refine .mk ?_ ?_
 ·simp_rw[nq,pl]
  constructor<;>intro a ha b hb<;>constructor<;>intro c hc d hd
  ·exact sw AL Bt ha hb hc hd
  ·simpa[sQ,←mk_lt_mk]using sw Bt AL hb ha hd hc
  ·rw[←Qn x]at hc
   simpa[sQ,←mk_lt_mk]using sw Ik Ij hb ha hd hc
  ·rw[←Qn y]at hd
   simpa[←mk_lt_mk]using sw Ij Ik ha hb hc hd
 ·intro p
  simp only[qL,qL,aM,Sd,Prod.exists,
   TR,and_imp]
  rintro _ a b (⟨ha,hb⟩ | ⟨ha,hb⟩) rfl
  all_goals
   have:=vs IH ha
   have:=vt IH hb
   have:=sv IH ha hb
   infer_instance
lemma B6(IH:∀a,kc a (k1.yW cy cG y)→za a):
  (cy*y).ai∧(cG*y).ai:=by
 constructor<;>refine IH (.P1 ..) (.single ?_)
 ·exact(S7 {y}).2<| (TF {cy}).2 cutExpand_zero
 ·exact(S7 {cG,y}).2 cutExpand_zero
def Bv(cy cG y:ah):Prop:=
 ∀⦃p z⦄,
  (z∈cy.aF p→yW z cG y)∧
  (z∈cG.aF p→yW cy z y)∧
  (z∈y.aF p→yW cy cG z)
def J1(cy cG y:ah):Prop:=
 ∀⦃p q z w⦄,w∈y.aF p→(z∈cy.aF q→P2 z cG w)∧(z∈cG.aF q→P2 cy z w)
lemma vv(IH:∀a,kc a (k1.yW cy cG y)→za a):Bv cy cG y:=by
 rw[Bv]
 refine fun p z↦⟨?_, ?_, ?_⟩<;>refine fun h↦IH (.yW ..) (.single ?_)
 ·exact(S7 {y}).2 (cutExpand_pair_left ⟨p,h⟩)
 ·exact(TF {cy}).2 (cutExpand_pair_left ⟨p,h⟩)
 ·exact(TF {cy}).2 (cutExpand_pair_right ⟨p,h⟩)
lemma vX(IH:∀a,kc a (k1.yW cy cG y)→za a):Bv cG cy y:=by
 apply vv
 convert IH using 2
 dsimp[kc,InvImage,Multiset.insert_eq_cons,←Multiset.singleton_add]
 abel_nf
lemma Fy(IH:∀a,kc a (k1.yW cy cG y)→za a):J1 cy cG y:=by
 refine fun p q a b h↦⟨?_, ?_⟩<;>
  refine fun h'↦(IH (.yW ..)<| (SO ?_).tail<|
   (TF {cy}).2<| cutExpand_pair_right ⟨p,h⟩).1
 ·exact(S7 {b}).2<| cutExpand_pair_left ⟨q,h'⟩
 ·exact(S7 {b}).2<| cutExpand_pair_right ⟨q,h'⟩
lemma ur:Bv cy cG y→Bv (-cG) (-cy) y∧Bv cy cG (-y):=by
 simp_rw[Bv,tU,qJ]
 refine fun h↦⟨fun p z↦⟨?_, ?_, ?_⟩,
  fun p z↦⟨(@h p z).1,(@h p z).2.1,tU.1∘(@h (-p) (-z)).2.2⟩⟩
 all_goals
  rw[←y9]
  simp only[Qn]
 ·exact(@h (-p) (-z)).2.1
 ·exact(@h (-p) (-z)).1
 ·exact(@h p z).2.2
lemma EY:J1 cy cG y→J1 (-cG) (-cy) y∧J1 cy cG (-y):=by
 simp_rw[J1,qJ,Set.mem_neg]
 refine fun h↦⟨fun p q z w h'↦ ?_,fun p q z w h'↦ ?_⟩
 ·convert(h h').symm using 2<;>rw[←Au,Qn]
 ·convert h h' using 2<;>rw[y8]
lemma ir[ai cy](h:Bv cy cG y)(he:(AB (· ≤·) cy cG))
  (hi:a∈(Uh .left cy))(hj:b∈(Uh .left y)):
  UD (aM cy y a b)<UD (cG*y):=by
 convert SE.2 (((h.1 hi).2 _).1 b hj)using 1
 ·rw[←(h.2.2 hj).1 he]
  rfl
 ·grw [←he]
  exact ai.dm hi
lemma qz[ai cy][ai cG]
  (Dw:Bv cy cG y)(Dx:Bv cG cy y)(he:(AB (· ≤·) cy cG)):cy*y≤cG*y:=by
 have Kt:=tB.2 he
 rw[ah.a2]
 simp_rw[←dg.bd]
 constructor
 ·rw[nq]
  constructor<;>intro a ha b hb
  ·exact(ir Dw he ha hb).not_ge
  ·simpa using(ir (ur<| (ur Dx).1).2 Kt ha hb).not_ge
 ·rw[pl]
  constructor<;>intro a ha b hb
  ·simpa[neg_le]using(ir (ur Dx).2 he.symm ha hb).not_ge
  ·simpa[neg_le]using(ir (ur Dw).1 Kt.symm ha hb).not_ge
lemma Gj(IH:∀a,kc a (k1.yW cy cG y)→za a)[ai cy][ai cG]
  (he:(AB (· ≤·) cy cG)):(AB (· ≤·) (cy*y) (cG*y)):=
 ⟨qz (vv IH) (vX IH) he,
   qz (vX IH) (vv IH) he.symm⟩
lemma uu:aM x y a b<x*y↔P3 a x b y:=
 @SE dg _ _ _ (.mk _) (.mk _) (.mk _)
def LO(cy x' cG kM ky:ah):Prop:=
 P2 cy x' kM∧P2 cy x' ky∧P3 x' cG kM ky∧(cy<x'→P3 cy x' kM ky)
lemma Fz(Me:Bv cy cG y)(Ov:J1 cy cG y)
  (hi:a∈(Uh .left cG))(hb:b∈(Uh .left y))(hl:aM cG y a b<cG*y):
  LO cy a cG b y:=
 have Nz:=Me.2.1 hi
 ⟨(Ov hb).2 hi, Nz.1,
   uu.1 hl,fun l↦(Nz.2 l).1 b hb⟩
lemma x8{kM ky}(i)(h:LO cy i cG kM ky)(hl:cy≤ i):P3 cy cG kM ky:=by
 obtain(hl | he):=le_iff_lt_or_antisymmRel.1 hl
 ·exact(h.2.2.2 hl).trans h.2.2.1
 ·rw[P3,h.1 he,h.2.1 he]
  exact h.2.2.1
lemma Cp{kM ky}(h:∀i∈(Uh .left cG),LO cy i cG kM ky)
  (hs:∀i∈(Uh .left (-cy)),LO (-cG) i (-cy) kM ky)(hl:cy<cG):P3 cy cG kM ky:=by
 obtain(⟨i,hi,wd⟩ | ⟨i,hi,wd⟩):=gI.1 hl.not_ge
 ·exact x8 i (h i hi) wd
 ·refine Et.1<| x8 _ (hs (-i) ?_) ?_<;>simpa
lemma Gk(IH:∀a,kc a (.yW cy cG y)→za a):P4 cy cG y:=by
 have Hw:=vv IH
 have h4:=Fy IH
 obtain⟨Ku,Gl⟩:=ur Hw
 obtain⟨h4x,Ow⟩:=EY h4
 have:=(ur Gl).1
 have:=(EY Ow).1
 obtain⟨NA,NB⟩:=B6 IH
 have:(-cy*y).ai:=by simpa
 have:(-cy*-y).ai:=by simpa
 have:(cG*-y).ai:=by simpa
 refine fun hl↦⟨?_, ?_⟩<;>
  refine fun a ha↦Cp ?_ ?_ hl<;>
  intro b hb<;>
  apply Fz
 assumption'
 all_goals
  exact ai.dm (c5 hb ha)
lemma Dy(a:k1):a.ai→za a:=by
 apply xI.induction a
 intro a IH ha
 replace ih:∀a',kc a' a→za a':=fun a' hr↦IH a' hr (hr.Bq ha)
 cases a with
 | P1 x y=>
  obtain⟨_,_⟩:=k1.Bp.1 ha
  exact Gi ih
 | yW cy cG y=>
  obtain⟨_,_,_⟩:=k1.Av.1 ha
  constructor
  ·exact(dg.kL<| Gj ih ·)
  ·exact Gk ih
lemma wM(cy cG y:ah)[Kv:ai cy][Kw:ai cG][hy:ai y]:
  yW cy cG y:=
 Dy _<| k1.Av.mpr ⟨Kv,Kw,hy⟩
lemma sV{cy cG kM ky}[ai cy][ai cG][ai kM][ai ky]
  (hx:cy<cG)(hy:kM<ky):P3 cy cG kM ky:=by
 refine Cp ?_ ?_ hx
 all_goals
  intro i hi
  have:=Ui hi
  refine⟨(wM ..).1,(wM ..).1,EX.2 ?_,fun h↦ ?_⟩
 ·exact((wM kM ky cG).2 hy).1 _ hi
 ·exact sV h hy
 ·exact((wM kM ky cy).2 hy).2 _ hi
 ·rw[ah.neg_lt]at h
  rw[←Et,Qn]
  exact sV h hy
termination_by (cy,cG)
decreasing_by all_goals (try rw[qJ]at*);(all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
namespace ah.ai
variable{x cy cG y kM ky:ah}
instance mul(x y:ah)[hx:ai x][hy:ai y]:ai (x*y):=
 Dy _<| k1.Bp.mpr ⟨hx,hy⟩
protected instance aM (x y a b:ah) [ai x] [ai y] [ai a] [ai b]:
  ai (aM x y a b):=
 .sub ..
lemma lE[ai cy][ai cG][ai y](he:(AB (· ≤·) cy cG)):(AB (· ≤·) (cy*y) (cG*y)):=
 dg.b9.1 ((wM ..).1 he)
lemma e6[ai x][ai kM][ai ky](he:(AB (· ≤·) kM ky)):(AB (· ≤·) (x*kM) (x*ky)):=by
 rw[PX,PX x];exact ai.lE he
lemma FA[ai cy][ai cG][ai kM][ai ky]
  (hx:(AB (· ≤·) cy cG))(hy:(AB (· ≤·) kM ky)):(AB (· ≤·) (cy*kM) (cG*ky)):=
 (lE hx).trans (e6 hy)
protected theorem mul_pos [ai cy] [ai cG] (h₁:0<cy) (h₂:0<cG):0<cy*cG:=by
 simpa[P3,←mk_lt_mk]using sV h₁ h₂
end ah.ai
namespace aq
instance:CommRing aq where
 mul:=S4 (fun a b↦⟨a.1*b.1,Q5⟩) fun _ _ h _ _↦ai.FA h
 zero_mul:=by rintro⟨x⟩;change mk (0*x)=mk 0;simp_rw[Rn]
 mul_zero:=by rintro⟨x⟩;change mk (x*0)=mk 0;simp_rw[mul_zero]
 one_mul:=by rintro⟨x⟩;change mk (1*x)=mk x;simp_rw[PZ]
 mul_one:=by rintro⟨x⟩;change mk (x*1)=mk x;simp_rw[QC]
 left_distrib:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact kL (B2 ..)
 right_distrib:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact kL (B3 ..)
 mul_comm:=by rintro⟨x⟩ ⟨y⟩;change mk (x*y)=mk (y*x);simp_rw[PX]
 mul_assoc:=by rintro⟨x⟩ ⟨y⟩ ⟨z⟩;exact kL (gs ..)
instance:SG aq:=
 .of_mul_pos (by rintro⟨x⟩ ⟨y⟩;exact ai.mul_pos)
instance:IsOrderedRing aq:=Ub
@[simp]
lemma eE(x y:ah)[ai x][ai y]:
  Um (x*y)=Um x*Um y:=
 rfl
end aq
namespace ah.ai
protected theorem mul_neg_of_pos_of_neg {x y:ah} [ai x] [ai y]
  (hx:0<x) (hy:y<0):x*y<0:=
 @TU aq _ (.mk x) (.mk y) _ _ hx hy
protected theorem mul_neg_of_neg_of_pos {x y:ah} [ai x] [ai y]
  (hx:x<0) (hy:0<y):x*y<0:=
 @SX aq _ (.mk x) (.mk y) _ _ hx hy
protected theorem mul_pos_of_neg_of_neg {x y:ah} [ai x] [ai y]
  (hx:x<0) (hy:y<0):0<x*y:=
 @R6 aq _ _ _ _ _ _ (.mk x) (.mk y) hx hy
protected theorem mul_nonpos_of_nonpos_of_nonneg {x y:ah} [ai x] [ai y]
  (hx:x≤0) (hy:0≤y):x*y≤0:=
 @mul_nonpos_of_nonpos_of_nonneg aq _ (.mk x) (.mk y) _ _ hx hy
protected theorem mul_nonneg_of_nonpos_of_nonpos {x y:ah} [ai x] [ai y]
  (hx:x≤0) (hy:y≤0):0≤x*y:=
 @mul_nonneg_of_nonpos_of_nonpos aq _ _ (.mk x) (.mk y) _ _ _ _ hx hy
protected theorem AM {x y z:ah} [ai x] [ai y] [ai z]
  (hx:¬(AB (· ≤·) x 0)) (h:(AB (· ≤·) (x*y) (x*z))):(AB (· ≤·) y z):=by
 rw[←UF]at*
 exact mul_left_cancel₀ hx h
@[simp]
protected theorem D8 {x y z:ah} [ai x] [ai y] [ai z]
  (hx:0<x):y*x≤z*x↔y≤z:=
 mul_le_mul_iff_left₀ (a:=Um x) (b:=Um y) (c:=Um z) hx
@[simp]
protected theorem wN {x y z:ah} [ai x] [ai y] [ai z]
  (hx:0<x):x*y≤x*z↔y≤z:=
 mul_le_mul_iff_right₀ (a:=Um x) (b:=Um y) (c:=Um z) hx
@[simp]
protected theorem lx {x y z:ah} [ai x] [ai y] [ai z]
  (hx:0<x):y*x<z*x↔y<z:=
 mul_lt_mul_iff_left₀ (a:=Um x) (b:=Um y) (c:=Um z) hx
@[simp]
protected theorem nr {x y z:ah} [ai x] [ai y] [ai z]
  (hx:0<x):x*y<x*z↔y<z:=
 mul_lt_mul_iff_right₀ (a:=Um x) (b:=Um y) (c:=Um z) hx
@[simp]
protected theorem mul_le_mul_right_of_neg {x y z:ah} [ai x] [ai y] [ai z]
  (hz:z<0):x*z≤y*z↔y≤x:=
 mul_le_mul_right_of_neg (a:=Um x) (b:=Um y) (c:=Um z) hz
@[simp]
protected theorem mul_pos_iff_of_pos_left {a b:ah} [ai a] [ai b]:
  0<a→(0<a*b↔0<b):=
 mul_pos_iff_of_pos_left (a:=Um a) (b:=Um b)
lemma wO{x y:ah}[ai x][ai y]:(AB (· ≤·) (x*y) 0)↔(AB (· ≤·) x 0)∨(AB (· ≤·) y 0):=by
 repeat rw[←UF]
 exact@mul_eq_zero aq _ _ (.mk x) (.mk y)
lemma me{cy cG y a b:ah}
  [ai cy][ai cG][ai y][ai a][ai b](he:(AB (· ≤·) cy cG)):
  (AB (· ≤·) (aM cy y a b) (aM cG y a b)):=by
 simp_all[←UF,aM]
lemma mf{x kM ky a b:ah}
  [ai x][ai kM][ai ky][ai a][ai b](he:(AB (· ≤·) kM ky)):
  (AB (· ≤·) (aM x kM a b) (aM x ky a b)):=by
 simp_all[←UF,aM]
lemma gy{x y I8 I9 b:ah}
  [ai x][ai y][ai I8][ai I9][ai b](he:(AB (· ≤·) I8 I9)):
  (AB (· ≤·) (aM x y I8 b) (aM x y I9 b)):=by
 simp_all[←UF,aM]
lemma mg{x y a Ja Jb:ah}
  [ai x][ai y][ai a][ai Ja][ai Jb](he:(AB (· ≤·) Ja Jb)):
  (AB (· ≤·) (aM x y a Ja) (aM x y a Jb)):=by
 simp_all[←UF,aM]
end ah.ai
end
open _root_ renaming aq.eE->UK
section
open ah Set aq
instance ah.ai.aI(o:aa):ai o.aI:=by
 rw[iT]
 simpa using fun a ha↦ah.ai.aI a
termination_by o
namespace aa
def aB:aa↪o aq:=
 .ofStrictMono (fun o↦ .mk o.aI) fun _ _ h↦aI.strictMono h
instance:Coe aa aq where
 coe x:=aB x
@[simp]
lemma _root_.aq.qA(o:aa): .mk o.aI=o.aB:=
 rfl
@[simp] lemma bC:aB 0=0:=by simp[←aq.qA]
@[simp] lemma bS:aB 1=1:=by simp[←aq.qA]
@[simp]
lemma dq(a b:aa):(a+b).aB=a.aB+b.aB:=
 kL (nk a b)
@[simp]
lemma bT (a b:aa):(a*b).aB=a.aB*b.aB:=
 kL (nm a b)
def gK:aa→+*o aq where
 toFun:=aB
 map_zero':=bC
 map_one':=bS
 map_add':=dq
 map_mul':=bT
 monotone':=aB.monotone
@[simp]
lemma ca:∀n:ℕ,aB n=n:=
 map_natCast' gK bS
end aa
end
namespace aq
open ah aa Order Set
def af(x:aq.{u}):aa.{u}:=
 sInf (ah.af '' {c | ∃_:ai c,mk c=x})
lemma bw(x:aq):
  ∃(y:ah) (_:ai y),mk y=x∧y.af=af x:=by
 simp_rw[exists_and_right]
 refine csInf_mem (s:=(ah.af '' {c | _})) (image_nonempty.2 ?_)
 exact⟨_,_,x.out_eq⟩
lemma cE(x:ah)[ai x]:af (mk x)≤x.af:=
 csInf_le' ⟨x,⟨_,rfl⟩,rfl⟩
lemma yt(x:aq):x.iV.af≤x.af:=by
 obtain⟨c,_,rfl,h⟩:=bw x
 rw[←h,qN]
 exact dg.cE c
@[simp]
lemma d3:af 0=0:=by
 simpa using cE 0
@[simp]
lemma cK{x:aq}:af x=0↔x=0:=by
 obtain⟨_,_,_,_⟩:=bw x
 refine⟨fun _↦ ?_, ?_⟩<;>simp_all
lemma vY(x:aq):(-x).af≤x.af:=by
 obtain⟨y,_,rfl,hy⟩:=bw x
 rw[←hy,←ah.bg]
 exact cE _
@[simp]
lemma bg(x:aq):(-x).af=x.af:=by
 apply(vY x).antisymm
 simpa using vY (-x)
lemma qB(x:aq):x≤x.af.aB:=by
 obtain⟨y,_,rfl,hy⟩:=bw x
 rw[←hy]
 exact y.r3
@[simp]
lemma sW(o:aa):af o.aB=o:=by
 apply PV
 ·simpa using cE o.aI
 ·simpa using o.aB.qB
@[simp]
lemma gJ(n:ℕ):af n=n:=by
 simpa using sW n
@[simp]
lemma lD(n:ℤ):af n=n.natAbs:=by
 induction n using Tz with
 | nat n=>rw[R7,RL,gJ]
 | neg ih n=>rw[Int.cast_neg,bg,Th,ih]
@[simp]
lemma ss:af 1=1:=by
 simpa using gJ 1
lemma _root_.ah.de.dN{x y:ah}[ai x][ai y](h:de x y):
  af (.mk y)≤af (.mk x):=by
 obtain⟨x',_,Eu,Dz⟩:=aq.bw (.mk x)
 obtain⟨z,sT,BX⟩:=(h.congr (b9.1 Eu.symm)).kx
 have:=ah.ai.nO sT
 rw[←Dz,←kL BX]
 exact(cE z).trans<| ju sT
lemma _root_.ah.de.oV{x y:ah}[ai x][ai y](h:de x y)
  (he:¬(AB (· ≤·) x y)):af (.mk y)<af (.mk x):=by
 apply h.dN.lt_of_not_ge
 contrapose he
 obtain⟨z,_,hz,xH⟩:=bw (.mk x)
 rw[←xH]at he
 rw[Q0,b9]at hz
 exact hz.trans<| (h.congr hz).jw fun w _ hw↦
  he.trans (hw.dN.trans<| cE _)
lemma sx{st:aD→Se aq.{u}}{z:aq}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{H:∀x∈st .left,∀y∈st .right,x<y}
  (hL:∀x∈st .left,x<z)(hR:∀y∈st .right,z<y):(Ue st (by first | trivial | assumption | aesop)).af≤z.af:=by
 rw[kZ,←out_eq z]
 generalize_proofs
 apply ah.de.dN
 simp_all[ah.de]
lemma mW{st:aD→Se aq.{u}}{z:aq}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{H:∀x∈st .left,∀y∈st .right,x<y}
  (hL:∀x∈st .left,x<z)(hR:∀y∈st .right,z<y)(h:(Ue st (by first | trivial | assumption | aesop))≠z):
  (Ue st (by first | trivial | assumption | aesop)).af<z.af:=by
 rw[kZ,←out_eq z]
 generalize_proofs
 apply ah.de.oV
 ·simp_all[ah.de]
 ·rwa[←b9,←kZ,out_eq,Q0]
lemma cS{s t:Se aq.{u}}{z:aq}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  (hL:∀x∈s,x<z)(hR:∀y∈t,z<y):(Ue (Ug s t) (by first | trivial | assumption | aesop)).af≤z.af:=
 sx hL hR
lemma g5{s t:Se aq.{u}}{z:aq}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  (hL:∀x∈s,x<z)(hR:∀y∈t,z<y)(h:(Ue (Ug s t) (by first | trivial | assumption | aesop))≠z):
  (Ue (Ug s t) (by first | trivial | assumption | aesop)).af<z.af:=
 mW hL hR h
lemma pW{st:aD→Se aq.{u}}{z:aq}
  [Sm.{u} (st .left)][Sm.{u} (st .right)]{H:∀x∈st .left,∀y∈st .right,x<y}
  (hL:∀x∈st .left,x<z)(hR:∀y∈st .right,z<y)
  (h:∀w,(∀x∈st .left,x<w)→(∀y∈st .right,w<y)→z.af≤w.af):
  (Ue st (by first | trivial | assumption | aesop))=z:=by
 by_contra hz
 exact(mW hL hR hz).not_ge<|
  h _ (fun x↦pV) (fun x↦pk)
lemma lk{s t:Se aq.{u}}{z:aq}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  (hL:∀x∈s,x<z)(hR:∀y∈t,z<y)
  (h:∀w,(∀x∈s,x<w)→(∀y∈t,w<y)→z.af≤w.af):
  (Ue (Ug s t) (by first | trivial | assumption | aesop))=z:=
 pW hL hR h
lemma xJ{st:aD→Se aq.{u}}
  [Sm.{u} (st left)][Sm.{u} (st right)]{H:∀x∈st left,∀y∈st right,x<y}:
  (Ue st (by first | trivial | assumption | aesop)).af≤ sSup ((fun x=>af x+1)'' iUnion st):=by
 choose f Ox Mf Il using bw
 have:ai (Ue (fun p=>f '' st p) ⟨⟩):=by
  rw[iT]
  simp_rw[bs,Qz]
  refine⟨fun x hx y hy=> ?_,fun p x _=>Ox x⟩
  rw[←mk_lt_mk,Mf x,Mf y]
  exact H x hx y hy
 calc
  _=_:=H3 af<| by
   rw[←Bo,np,qN,dg.nj]
   simp_rw[Q4,←qN,Mf]
  _≤_:=cE (Ue (fun p=>f '' st p) ⟨⟩)
  _=_:=by simp_rw[ah.z2,image_iUnion,Q4,Il]
lemma jW{s t:Se aq.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}:
  (Ue (Ug s t) (by first | trivial | assumption | aesop)).af≤
    max (sSup ((fun x=>af x+1)'' s)) (sSup ((fun x=>af x+1)'' t)):=by
 grw [xJ]
 rw[←sUnion_range,aD.Di,sUnion_pair,RU,
  csSup_union' (bddAbove_of_small _) (bddAbove_of_small _)]
lemma dw{o:aa}
  {x y:aq}(hx:af x=o)(hy:af y=o)(ti:x<y):
  af (Ue (Ug {x} {y}) (by first | trivial | assumption | aesop))<o:=by
 obtain⟨x,nx,rfl,Dz⟩:=bw x
 obtain⟨y,ny,rfl,Ev⟩:=bw y
 have nxy:(Ue (Ug {x} {y}) ⟨⟩).ai:=by rw[iT];aesop
 have NC:mk (Ue (Ug {x} {y}) ⟨⟩)=(Ue (Ug {mk x} {mk y}) (by simpa)):=by simp[ph]
 by_contra Kx
 apply ti.ne
 rw[b9]
 apply de.antisymm
 ·constructor
  ·intro z BX FB
   have:=Ui BX
   have sT:¬z≤x:=by
    intro sT
    apply hx.not_lt
    grw [b9.2 ⟨FB,sT⟩,cE,cf BX,Ev,hy]
   have Mg:z.de (Ue (Ug {x} {y}) ⟨⟩):=by
    constructor
    ·rwa[bn,Set.kJ]
    ·rw[bc,Set.kJ]
     exact tA BX
   obtain⟨w,Cl,Jc⟩:=Mg.kx
   apply Kx
   have:=ai.nO Cl
   grw [←NC,←b9.2 Jc,cE,ju Cl,
    cf BX,Ev,hy]
  ·intro z hz
   exact((mk_lt_mk.1 ti).trans (ai.cR hz)).not_ge
 ·constructor
  ·intro z hz
   exact((ai.dm hz).trans (mk_lt_mk.1 ti)).not_ge
  ·intro z sT BX
   have:=Ui sT
   have zT:¬y≤z:=by
    intro zT
    apply hy.not_lt
    grw [b9.2 ⟨zT,BX⟩,cE,cf sT,Dz,hx]
   have Mg:z.de (Ue (Ug {x} {y}) ⟨⟩):=by
    constructor
    ·rw[bn,Set.kJ]
     exact wD sT
    ·rwa[bc,Set.kJ]
   obtain⟨w,Cl,Jc⟩:=Mg.kx
   apply Kx
   have:=ai.nO Cl
   grw [←NC,←b9.2 Jc,cE,ju Cl,
    cf sT,Dz,hx]
lemma rM(x y:aq):(x+y).af≤x.af+y.af:=by
 obtain⟨a,_,ha,BY⟩:=bw x
 obtain⟨b,_,hb,zU⟩:=bw y
 rw[←BY,←zU,←ha,←hb,←ah.su]
 exact cE _
lemma AN{x:aq}:af x=1↔x=1∨x=-1:=by
 constructor
 ·intro hx
  obtain⟨x,nx,rfl,Dz⟩:=bw x
  have h:∀p,∀y∈x.aF p,y=0:=fun p y hy↦by
   have:=cf hy
   rwa[Dz,hx,aa.lt_one_iff,ah.cK]at this
  have hs:∀p,0∉x.aF p→x.aF p=∅:=fun p hp↦
   S5.2 fun y hy↦hp (h p y hy▸hy)
  have ht:∀p,0∈x.aF p→x.aF p={0}:=fun p hp↦
   Set.eq_singleton_iff_unique_mem.2 ⟨hp,h p⟩
  by_cases hl:0∈(Uh .left x)<;>by_cases hr:0∈(Uh .right x)
  ·exact absurd (ai.g2 hl hr) (RG _)
  ·have:x=1:=by apply U8;intro p;cases p<;>simp[ht _ hl,hs _ hr]
   left;simp[this]
  ·have:x=-1:=by apply U8;intro p;cases p<;>simp[hs _ hl,ht _ hr]
   right;simp[this]
  ·have:x=0:=by apply U8;intro p;cases p<;>simp[hs _ hl,hs _ hr]
   have h0:=Dz.trans hx
   rw[this,ah.d3]at h0
   exact absurd h0 zero_ne_one
 ·rintro(rfl | rfl)<;>simp
instance mV(o:aa.{u}):Sm.{u} {x | af x≤o}:=by
 have h₁:{x | af x≤o}⊆iV ⁻¹' {x | x.af≤o}:=by
  intro x hx
  exact x.yt.trans hx
 have h₂:=Set.restrictPreimage_injective {x | x.af≤o} iV.injective
 have:Sm.{u} (iV ⁻¹' {x | x.af≤o}):=small_of_injective h₂
 exact QP h₁
instance mU(o:aa.{u}):Sm.{u} {x | af x<o}:=by
 refine QP (?_:{x:aq | x.af<o}⊆{x:aq | x.af≤o})
 simp+contextual [RF]
end aq
open _root_ renaming aq.af->UP
lemma rm{α β:Type*}[Sj α][Preorder β]{x y:α}
  {f:α→β}(h:x<y→f x<f y)(ti:x≤y):f x≤f y:=by
 obtain rfl | h':=ti.eq_or_lt
 ·rfl
 ·exact(h h').le
lemma zb{n:ℕ}(h:n∈Sb 2):0<n:=by
 obtain⟨n,rfl⟩:=h
 exact Rv (Nat.succ_pos 1) n
lemma we{n:ℕ}(h:n∈Sb 2):n≠0:=
 (zb h).ne'
lemma tW{m n:ℕ}
  (hm:m∈Sb 2)(hn:n∈Sb 2):m∣n↔m≤n:=by
 obtain⟨m,rfl⟩:=hm
 obtain⟨n,rfl⟩:=hn
 simp_all[pow_dvd_pow_iff,pow_le_pow_iff_right₀]
namespace Dyadic
instance:Coe Do Rat where
 coe:=toRat
alias coe_le_coe:=Sr
alias k2:=SP
@[simp] alias zc:=toRat_inj
abbrev num (x:Do):ℤ:=x.toRat.num
abbrev den (x:Do):ℕ:=x.toRat.den
lemma den_ne_zero(x:Do):x.den≠0:=Rat.den_ne_zero x
lemma den_pos (x:Do):0<x.den:=Rat.den_pos x
lemma Bw(x:Do):1≤x.den:=x.den_pos
lemma gj(x:Do):x.den∈Sb 2:=by
 fun_cases toRat x with
 | case1
 | case3=>exact one_mem _
 | case2=>apply pow_mem;exact Submonoid.mem_powers 2
lemma cz(x:Do):
  x.den=2^(x.precision.getD 0).toNat:=by
 cases x with
 | zero=>rfl
 | ofOdd n k hn=>
  cases k with
  | ofNat k=>rfl
  | negSucc k=>rfl
lemma zd{x:Do}:x.precision=none↔x=0:=by
 cases x<;>simp
lemma tX{x:Do}:x.precision.isSome=true↔x≠0:=
 Option.isSome_iff_ne_none.trans Dyadic.zd.not
lemma iW{x:Do}(hx:x.den≠1):
  x.precision.isSome=true:=
 x.tX.mpr (mt (by rintro rfl;rfl) hx)
@[simp]
lemma mK{x:Do}:x.den≤1↔x.den=1:=by
 simp_rw[Nat.le_one_iff_eq_zero_or_eq_one,x.den_ne_zero,false_or]
@[simp]
lemma Dd{x:Do}:1<x.den↔x.den≠1:=by
 simp[←mK]
lemma rn{x y:Do}(h:x.den<y.den):y.den≠1:=by
 simpa using(Bw x).trans_lt h
lemma ext{x y:Do}(h:(x:ℚ)=y):x=y:=toRat_inj.1 h
alias ro:=toRat_natCast
@[simp] lemma den_natCast(n:ℕ):(n:Do).den=1:=
 H3 Rat.den (toRat_natCast n)
@[simp] lemma J2(n:ℕ):(ofNat(n):Do).toRat=n:=
 toRat_natCast n
@[simp] lemma J3(n:ℕ):(ofNat(n):Do).den=1:=
 den_natCast n
alias kN:=toRat_intCast
@[simp] lemma num_intCast(n:ℤ):(n:Do).num=n:=
 H3 Rat.num (kN n)
@[simp] lemma den_intCast(n:ℤ):(n:Do).den=1:=
 H3 Rat.den (kN n)
@[simp] lemma Gm{x:ℤ}{y:Do}:x<y.toRat↔x<y:=by rw[←k2,kN]
@[simp] lemma Gn{x:Do}{y:ℤ}:x.toRat<y↔x<y:=by rw[←k2,kN]
instance:Inhabited Do:=⟨0⟩
@[simp] lemma ze:(0:Do).toRat=0:=rfl
@[simp] lemma Ky:(0:Do).num=0:=rfl
@[simp] lemma Kz:(0:Do).den=1:=rfl
@[simp] lemma eP{x:Do}:0<x.toRat↔0<x:=SP (x:=0)
@[simp] lemma Im{x:Do}:0≤x.toRat↔0≤x:=Sr (x:=0)
@[simp] lemma In{x:Do}:x.toRat<0↔x<0:=SP (y:=0)
@[simp] lemma Hx:(1:Do).toRat=1:=rfl
@[simp] lemma LP:(1:Do).num=1:=rfl
@[simp] lemma LQ:(1:Do).den=1:=rfl
instance:Nontrivial Do where
 exists_pair_ne:=⟨0,1,by decide⟩
@[simp] lemma EZ(x:Do):(-x).num=-x.num:=H3 Rat.num (toRat_neg x)
@[simp] lemma Bb(x:Do):(-x).den=x.den:=(H3 Rat.den (toRat_neg x):)
alias E0:=toRat_neg
alias CV:=Rg
alias nU:=toRat_mul
lemma vw{r:Do}(h:r≤1):r.toRat≤1:=Sr.2 h
lemma yu{r:Do}{n:ℕ}(h:r≤n):r.toRat≤n:=by
 rw[←ro];exact Sr.2 h
instance:SMul Nat Do where
 smul x y:=x*y
lemma Cq(x:ℕ)(y:Do):(x•y).toRat=x•y.toRat:=
 (nU x y).trans (by simp)
instance:SMul Int Do where
 smul x y:=x*y
lemma Cr(x:ℤ)(y:Do):(x•y).toRat=x•y.toRat:=
 (nU x y).trans (by simp)
def Hy:Do:=(1:Do)>>>1
@[simp] lemma KA:Hy.toRat=2⁻¹:=(Rat.inv_def 2).symm
@[simp] lemma KB:Hy.num=1:=rfl
@[simp] lemma LR:Hy.den=2:=rfl
protected def mkRat (m:ℤ) {n:ℕ} (h:n∈Sb 2):Do:=
 ofIntWithPrec m (Submonoid.log ⟨n,h⟩)
@[simp]
lemma i9(m:ℤ){n:ℕ}(h:n∈Sb 2):
  (Dyadic.mkRat m h).toRat=mkRat m n:=by
 rw[Dyadic.mkRat,toRat_ofIntWithPrec_eq_mul_two_pow,zpow_neg,
  ←Nat.cast_two,zpow_natCast,←Nat.cast_pow,←Submonoid.pow_coe,
  Submonoid.pow_log_eq_self,Ra,R2]
@[simp] lemma sX(x:Do):Dyadic.mkRat x.num x.gj=x:=by apply Dyadic.ext;simp
@[simp]
lemma mkRat_one(m:ℤ)(h:1∈Sb 2):Dyadic.mkRat m h=m:=by
 apply Dyadic.ext;simp[Rat.mkRat_one]
@[simp]
lemma sY{m n:ℤ}{k:ℕ}(h₁ h₂:k∈Sb 2):
  Dyadic.mkRat m h₁<Dyadic.mkRat n h₂↔m<n:=by
 have hk:0<(k:ℚ):=by
  rw[Rat.natCast_pos,Nat.pos_iff_ne_zero]
  obtain⟨n,rfl⟩:=h₁
  simp
 rw[←k2]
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
lemma Bx{m n:ℤ}{k:ℕ}(h₁ h₂:k∈Sb 2):
  Dyadic.mkRat m h₁≤Dyadic.mkRat n h₂↔m≤n:=
 le_iff_le_iff_lt_iff_lt.2 (sY h₁ h₂)
lemma wP{m n:ℤ}{k:ℕ}(h₁ h₂:k∈Sb 2):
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
  rw[←zc,ro,Rat.natCast_add,CV,ro]
  rfl
 intCast_negSucc _:=by
  rw[←zc,kN,E0,ro,←R7,
   ←Rat.intCast_neg,Int.neg_ofNat_succ]
 nsmul n x:=n•x
 nsmul_zero x:=by apply Dyadic.ext;simp[Cq]
 nsmul_succ n x:=by apply Dyadic.ext;simp[add_one_mul,Cq]
 zsmul n x:=n•x
 zsmul_zero' x:=by apply Dyadic.ext;simp[Cr]
 zsmul_succ' n x:=by apply Dyadic.ext;simp[add_one_mul,Cr]
 zsmul_neg' n x:=by
  change _*_=-(_*_)
  rw[←neg_mul,←zc,nU,nU,kN,E0,kN,
   ←Rat.intCast_neg,Int.neg_ofNat_succ]
 npow n x:=x^n
 npow_zero x:=by apply Dyadic.ext;simp
 npow_succ n x:=by apply Dyadic.ext;simp[Qi]
instance:SG Do where
 add_le_add_left:=by simp[←Sr]
 le_of_add_le_add_left:=by simp[←Sr]
 mul_lt_mul_of_pos_left x hx y z h:=by
  rw[←k2]at hx h⊢
  rw[nU,nU]
  rw[ze]at hx
  exact R5 h hx
 mul_lt_mul_of_pos_right x hx y z h:=by
  rw[←k2]at hx h⊢
  rw[nU,nU]
  rw[ze]at hx
  exact Q3 h hx
 zero_le_one:=by decide
instance:DenselyOrdered Do where
 dense x y h:=by
  use Hy*(x+y)
  simp_rw[←k2]at*
  constructor
  ·simpa[inv_mul_eq_div]using left_lt_add_div_two.2 h
  ·simpa[inv_mul_eq_div]using add_div_two_lt_right.2 h
instance:Archimedean Do where
 arch x y h:=by
  rw[←k2,ze]at h
  obtain⟨n,hn⟩:=exists_lt_nsmul h x.toRat
  refine⟨n, ?_⟩
  rw[←coe_le_coe,Ry,nU,ro,←Ry]
  exact hn.le
lemma DA{x:Do}(hx:x.den≠1):Even x.den:=by
 obtain⟨n,hn⟩:=x.gj
 rw[←hn]
 cases n
 ·simp_all
 ·rw[even_iff_two_dvd]
  exact dvd_mul_left ..
lemma zf{x:Do}(hx:x.den≠1):Odd x.num:=by
 rw[←Int.not_even_iff_odd]
 have hd:=DA hx
 rw[even_iff_two_dvd]at*
 rw[←Int.natAbs_dvd_natAbs]
 exact(Nat.not_coprime_of_dvd_of_dvd one_lt_two · hd x.toRat.reduced)
lemma cA{x:Do}(hx:x.den=1):x.num=x:=by
 apply Dyadic.ext
 rw[kN]
 exact Rat.coe_int_num_of_den_eq_one hx
lemma CW(x:ℤ){n:ℕ}(hn:n≠0):(mkRat x n).den≤n:=by
 rw[←Rat.normalize_eq_mkRat hn,Rat.normalize_eq hn]
 exact Nat.div_le_self n _
lemma vx{x:Do}{n:ℤ}(hn:2∣n)(hd:x.den≠1):
  (mkRat n x.den).den<x.den:=by
 rw[←Rat.normalize_eq_mkRat x.den_ne_zero,Rat.normalize_eq]
 apply Nat.div_lt_self x.den_pos
 apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ x.den_pos) (Nat.dvd_gcd _ (DA hd).two_dvd)
 rwa[←Int.natAbs_dvd_natAbs]at hn
lemma AO{x:Do}(hx:x.den≠1):(x+x).den<x.den:=by
 suffices x+x=Dyadic.mkRat (2*x.num) x.gj by
  rw[this,den,Dyadic.i9]
  exact vx (Int.dvd_mul_right 2 x.num) hx
 apply Dyadic.ext
 simp[Ra,SH,mul_div_assoc,←two_mul]
lemma sZ{x:Do}{n:ℕ}(h:x.den≤n)(hn:n∈Sb 2):
  ∃m,x= .mkRat m hn:=by
 use x.num*(n/x.den)
 apply Dyadic.ext
 rw[←x.sX,i9,i9,
  Rat.mkRat_eq_iff x.den_ne_zero (we hn),sX,Int.mul_assoc]
 congr
 exact(SR ((tW x.gj hn).2 h)).symm
lemma wQ{x y:Do}(h:x.den≤y.den):(x+y).den≤y.den:=by
 obtain⟨n,hn⟩:=sZ h y.gj
 conv_lhs=>rw[←y.sX,hn,wP]
 rw[den,Dyadic.i9]
 exact CW _ y.den_ne_zero
def Ew:Do→+*ℚ where
 toFun:=Dyadic.toRat
 map_zero':=rfl
 map_one':=rfl
 map_add':=CV
 map_mul':=nU
end Dyadic
open _root_ renaming Dyadic.eP->Ux,Dyadic.den->UN,Dyadic.i9->U0,Dyadic.cz->U1,Dyadic.ext->U3,
 Dyadic.den_intCast->U4
section
open ah
instance{x y:ah}[ai x][ai y⁻¹]:ai (x/y):= .mul ..
instance{x y a:ah}[ai x][ai y][ai y⁻¹][ai a]:
  ai (nT x y a):=
 .mul ..
lemma wR{x:ah}[ai x⁻¹](hx:0<x):0<x⁻¹:=
 ai.dm (lC hx)
lemma aq.E1(x y:ah)[ai x][ai y⁻¹]:
  Um (x/y)=Um x*Um y⁻¹:=rfl
lemma kd(x:ah){y:ah}(hy:(AB (· ≤·) (y*y⁻¹) 1))(a:ah)
  [ai x][ai y][ai y⁻¹][ai a]:
  (AB (· ≤·) (1-x*nT x y a) ((1-x*a)*(y-x)/y)):=by
 rw[←UF]at*
 dsimp[nT,aq.E1]at*
 simp only[PZ,Qp,Qo,hy]
 ring
lemma mh(x:ah){y:ah}(hy:(AB (· ≤·) (y*y⁻¹) 1))(a:ah)
  [ai x][ai x⁻¹][ai y][ai y⁻¹][ai a]:
  (AB (· ≤·) (aM x x⁻¹ y a) (1+(x⁻¹-nT x y a)*y)):=by
 rw[PX]at hy
 rw[←UF]at*
 dsimp[aM,nT,aq.E1]at*
 simp only[Qp,Qo,Rl,QI,hy]
 ring
lemma CX(x y:ah){a b:ah}[ai y][ai a][ai b]
  (ha:a≤0)(hb:b≤y):aM x y a b≤x*b:=by
 rw[aM,←dg.bd]
 dsimp
 have:UD (a*y)-UD (a*b)≤0:=by
  rw[←dg.yl]
  apply ai.mul_nonpos_of_nonpos_of_nonneg ha
  rwa[ah.sub_nonneg]
 rw[←Tu (UD (x*b))]at this
 convert this using 1<;>abel
lemma CY(x y:ah){a b:ah}[ai y][ai a][ai b]
  (ha:a≤0)(hb:y≤b):x*b≤aM x y a b:=by
 rw[aM,←dg.bd]
 dsimp
 have:0≤UD (a*y)-UD (a*b):=by
  rw[←dg.yl]
  apply ai.mul_nonneg_of_nonpos_of_nonpos ha
  rwa[ah.sub_nonpos]
 rw[←Tu (UD (x*b))]at this
 convert this using 1<;>abel
lemma iC{x:ah}[ai x](hx:0<x)
  (hl:∀y∈(Uh .left x),0<y→ai y⁻¹)(hr:∀y∈(Uh .right x),ai y⁻¹):
  (∀p,∀y∈x⁻¹.aF p,ai y):=by
 refine Eb hx ai.zero fun p₁ y2 y hy pB _ _ _↦ ?_
 have:=Ui pB
 cases p₁<;>cases y2
 all_goals
  first
  | have:=hl _ pB hy
  | have:=hr _ pB
  infer_instance
lemma oW{x:ah}[ai x](hx:0<x)
  (hl:∀y∈(Uh .left x),0<y→ai y⁻¹)(hr:∀y∈(Uh .right x),ai y⁻¹)
  (By:∀y∈(Uh .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(va:∀y∈(Uh .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  (∀y∈(Uh .left (x⁻¹)),x*y<1)∧(∀y∈(Uh .right (x⁻¹)),1<x*y):=by
 suffices∀p y,y∈x⁻¹.aF p→p.cases (x*y<1) (1<x*y) by
  exact⟨this left,this right⟩
 apply Eb (P:=fun p y hy↦p.cases (x*y<1) (1<x*y)) hx
 ·simp
 rintro(_ | _) (_ | _) y hy pB a ha h<;>dsimp
 ·have:=Ui pB
  have:=hr y pB
  have:=iC hx hl hr left a ha
  rw[←UL]
  grw [kd x (va y pB) a]
  apply ai.mul_pos (ai.mul_pos _ _) (wR hy)
  ·rwa[UL]
  ·rw[UL]
   exact ai.cR pB
 ·have:=Ui pB
  have:=hl y pB hy
  have:=iC hx hl hr left a ha
  rw[←UM]
  grw [kd x (By y pB hy) a]
  apply ai.mul_neg_of_neg_of_pos (ai.mul_neg_of_pos_of_neg _ _) (wR hy)
  ·rwa[UL]
  ·rw[UM]
   exact ai.dm pB
 ·have:=Ui pB
  have:=hl y pB hy
  have:=iC hx hl hr right a ha
  rw[←UL]
  grw [kd x (By y pB hy) a]
  apply ai.mul_pos (ai.mul_pos_of_neg_of_neg _ _) (wR hy)
  ·rwa[UM]
  ·rw[UM]
   exact ai.dm pB
 ·have:=Ui pB
  have:=hr y pB
  have:=iC hx hl hr right a ha
  rw[←UM]
  grw [kd x (va y pB) a]
  apply ai.mul_neg_of_neg_of_pos (ai.mul_neg_of_neg_of_pos _ _) (wR hy)
  ·rwa[UM]
  ·rw[UL]
   exact ai.cR pB
lemma wS{x:ah}[ai x](hx:0<x)
  (hl:∀y∈(Uh .left x),0<y→ai y⁻¹)(hr:∀y∈(Uh .right x),ai y⁻¹)
  (By:∀y∈(Uh .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(va:∀y∈(Uh .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  ai x⁻¹:=by
 obtain⟨Hl,Hr⟩:=oW hx hl hr By va
 have H':=iC hx hl hr
 refine ai.mk (fun y hy z hz↦ ?_) H'
 have:=H' _ y hy
 have:=H' _ z hz
 exact(ai.nr hx).1<| (Hl y hy).trans (Hr z hz)
lemma zg{x:ah}[ai x](hx:0<x)
  (hl:∀y∈(Uh .left x),0<y→ai y⁻¹)(hr:∀y∈(Uh .right x),ai y⁻¹)
  (By:∀y∈(Uh .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(va:∀y∈(Uh .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  (∀y∈(Uh .left (x*x⁻¹)),y<1)∧(∀y∈(Uh .right (x*x⁻¹)),1<y):=by
 have:=wS hx hl hr By va
 obtain H:=iC hx hl hr
 rw[cq,cq]
 refine⟨?_, ?_⟩<;>rintro(_ | _)
 all_goals
  intro y pB a ha
  have:=Ui pB;have:=Ui ha
  have:=H _ a ha
  try(have:=hr y pB;have hy:=hx.trans (ai.cR pB))
 ·obtain hy | hy:=ai.lt_or_ge 0 y
  ·have:=hl y pB hy
   grw [mh x (By y pB hy) a]
   rw[P7,←Uz]
   grw [ah.ni]
   apply ai.mul_neg_of_neg_of_pos _ hy
   rw[UM]
   exact ai.cR (fx (p₁:=left) hx hy pB ha)
  ·apply(CX _ _ hy (ai.dm ha).le).trans_lt
   exact(oW hx hl hr By va).1 a ha
 ·grw [mh x (va y pB) a]
  rw[P7,←Uz]
  grw [ah.ni]
  apply ai.mul_neg_of_neg_of_pos _ hy
  rw[UM]
  exact ai.cR (fx (p₁:=right) hx hy pB ha)
 ·obtain hy | hy:=ai.lt_or_ge 0 y
  ·have:=hl y pB hy
   grw [mh x (By y pB hy) a]
   rw[P7,←Ur]
   grw [ah.ni]
   apply ai.mul_pos _ hy
   rw[UL]
   apply ai.dm (fx (p₁:=right) hx hy pB ha)
  ·apply((oW hx hl hr By va).2 a ha).trans_le
   exact CY _ _ hy (ai.cR ha).le
 ·grw [mh x (va y pB) a]
  rw[P7,←Ur]
  grw [ah.ni]
  apply ai.mul_pos _ hy
  rw[UL]
  exact ai.dm (fx (p₁:=left) hx hy pB ha)
lemma CZ{x:ah}[ai x](hx:0<x)
  (hl:∀y∈(Uh .left x),0<y→ai y⁻¹)(hr:∀y∈(Uh .right x),ai y⁻¹)
  (By:∀y∈(Uh .left x),0<y→(AB (· ≤·) (y*y⁻¹) 1))(va:∀y∈(Uh .right x),(AB (· ≤·) (y*y⁻¹) 1)):
  (AB (· ≤·) (x*x⁻¹) 1):=by
 obtain⟨Hl,Hr⟩:=zg hx hl hr By va
 have:=wS hx hl hr By va
 apply y7 ⟨fun z hz↦(Hl z hz).not_ge,fun z hz↦(Hr z hz).not_ge⟩
 rw[ai.wO,not_or]
 exact⟨hx.not_antisymmRel_symm,(wR hx).not_antisymmRel_symm⟩
lemma uv{x:ah}[ai x](hx:0<x):ai x⁻¹∧(AB (· ≤·) (x*x⁻¹) 1):=by
 have LS:∀y∈(Uh .left x),0<y→ai y⁻¹∧(AB (· ≤·) (y*y⁻¹) 1):=
  fun y hy tj↦have:=ai.av hy;uv tj
 have LU:∀y∈(Uh .right x),ai y⁻¹∧(AB (· ≤·) (y*y⁻¹) 1):=
  fun y hy↦have:=ai.av hy;uv (hx.trans (ai.cR hy))
 have hl:=fun y hy tj↦(LS y hy tj).1
 have hr:=fun y hy↦(LU y hy).1
 have By:=fun y hy tj↦(LS y hy tj).2
 have va:=fun y hy↦(LU y hy).2
 exact⟨wS hx hl hr By va,CZ hx hl hr By va⟩
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
namespace ah.ai
protected instance inv (x:ah) [ai x]:ai x⁻¹:=by
 obtain h | h | h:=ai.pR x 0
 ·rw[←ah.wE]at h
  simpa using(uv h).1
 ·simp[mT h]
 ·exact(uv h).1
protected instance div (x y:ah) [ai x] [ai y]:ai (x/y):= .mul ..
protected instance ratCast (q:ℚ):ai q:= .div ..
protected theorem mul_inv_cancel {x:ah} [ai x] (hx:¬(AB (· ≤·) x 0)):(AB (· ≤·) (x*x⁻¹) 1):=by
 obtain h | h | h:=ai.pR x 0
 ·rw[←ah.wE]at h
  simpa using(uv h).2
 ·contradiction
 ·exact(uv h).2
lemma FC{x y:ah}[ai x][ai y](he:(AB (· ≤·) x y)):(AB (· ≤·) (x⁻¹) (y⁻¹)):=by
 by_cases hy:(AB (· ≤·) y 0)
 ·rw[mT hy,mT (he.trans hy)]
 ·have hx:=(hy<| he.symm.trans ·)
  have:=(ai.mul_inv_cancel hx).trans (ai.mul_inv_cancel hy).symm
  rw[←(ai.lE he).antisymmRel_congr_right]at this
  exact ai.AM hx this
end ah.ai
namespace aq
instance:Field aq where
 inv:=Sc (fun x↦⟨x⁻¹,by infer_instance⟩) fun _ _↦ai.FC
 mul_inv_cancel:=by rintro⟨a⟩ h;exact kL (ai.mul_inv_cancel (b9.not.1 h))
 inv_zero:=by change mk 0⁻¹=_;simp
 qsmul:=_
 nnqsmul:=_
@[simp] lemma Mh(x:ah)[ai x]:mk x⁻¹=(mk x)⁻¹:=rfl
@[simp] lemma mk_div(x y:ah)[ai x][ai y]:mk (x/y)=mk x/mk y:=rfl
@[simp]
lemma Jd(q:ℚ):mk q=q:=by
 conv_rhs=>rw[←q.num_div_den]
 simp[wJ]
end aq
namespace ah
namespace ai
protected theorem Bz {x y z:ah} [ai x] [ai y] [ai z] (hz:0<z):
  x<y/z↔x*z<y:=by
 simp_all[←Uj,SF]
protected theorem DB {x y z:ah} [ai x] [ai y] [ai z] (hz:0<z):
  x<y/z↔z*x<y:=by
 simp_all[←Uj,lt_div_iff₀']
protected theorem BA {x y z:ah} [ai x] [ai y] [ai z] (hy:0<y):
  x/y<z↔x<z*y:=by
 simp_all[←Uj,Tq]
protected theorem wT {x y z:ah} [ai x] [ai y] [ai z] (hz:0<y):
  x/y<z↔x<y*z:=by
 simp_all[←Uj,div_lt_iff₀']
protected theorem lt_div_iff_of_neg {x y z:ah} [ai x] [ai y] [ai z]
  (hz:z<0):x<y/z↔y<x*z:=by
 simp_all[←Uj,lt_div_iff_of_neg]
protected theorem div_lt_iff_of_neg {x y z:ah} [ai x] [ai y] [ai z]
  (hy:y<0):x/y<z↔z*y<x:=by
 simp_all[←Uj,SV]
end ai
@[simp]
lemma Je{m n:ℚ}:(m:ah)≤n↔m≤n:=by
 simp[←UA]
@[simp]
lemma ratCast_lt{m n:ℚ}:(m:ah)<n↔m<n:=by
 simp[←Uj]
lemma gf(n:ℤ):(AB (· ≤·) ((n:ℚ):ah) n):=by
 simp[←UF]
lemma tF(m n:ℚ):(AB (· ≤·) ((m+n:ℚ):ah) (m+n)):=by
 simp[←UF]
lemma ja(m n:ℚ):(AB (· ≤·) ((m-n:ℚ):ah) (m-n)):=by
 simp[←UF]
lemma jb(m n:ℚ):(AB (· ≤·) ((m/n:ℚ):ah) (m/n)):=by
 simp[←UF]
@[simp]
lemma FY{q:ℚ}:0<(q:ah)↔0<q:=by
 simpa using ratCast_lt (m:=0)
@[simp]
lemma FZ{q:ℚ}:(q:ah)<0↔q<0:=by
 simpa using ratCast_lt (n:=0)
lemma nV{n:ℕ}:
  (∀p,∀x∈aF.{u} p n⁻¹,∃q:ℚ,(AB (· ≤·) x q)):=by
 cases n with
 | zero=>simp
 | succ n=>
  refine Eb (by simpa using Bj.2 n.succ_pos) ⟨0,by simp⟩ ?_
  rintro(_ | _) (_ | _)<;>try(· simp)
  all_goals
   dsimp
   simp_rw[Ql,Qc,pg,TR]
   rintro _ hn rfl x hx q hq
   use (1+-q)/n
   have:=Ui hx
   simp_all[nT,←UF]
lemma kr{q:ℚ}:
  (∀x∈(Uh .left (q:ah.{u})),∃r:ℚ,(AB (· ≤·) x r))∧(∀x∈(Uh .right (q:ah.{u})),∃r:ℚ,(AB (· ≤·) x r)):=by
 constructor
 all_goals
  rw[wJ]
  simp only[U5,cq,cq]
  obtain⟨m,n,hn,_⟩:=q
  rintro(_ | _)
  all_goals
  ·intro x hx y hy
   first |
    obtain⟨k,_,rfl⟩:=od hx |
    obtain⟨k,_,rfl⟩:=nR hx
   obtain⟨q,hq⟩:=nV _ _ hy
   use k*(n:ℚ)⁻¹+m*q-k*q
   have:=Ui hy;have:=Ui hx
   simp_all[aM,←UF]
lemma d5{q:ℚ}{x:ah}(hx:x∈(Uh .left q)):
  ∃r:ℚ,r<q∧(AB (· ≤·) x r):=by
 obtain⟨r,hr⟩:=kr.1 x hx
 refine⟨r, ?_,hr⟩
 rw[←ratCast_lt]
 grw [←hr]
 simpa using ai.dm hx
lemma dT{q:ℚ}{x:ah}(hx:x∈(Uh .right q)):
  ∃r:ℚ,q<r∧(AB (· ≤·) x r):=by
 obtain⟨r,hr⟩:=kr.2 x hx
 refine⟨r, ?_,hr⟩
 rw[←ratCast_lt]
 grw [←hr]
 simpa using ai.cR hx
end ah
end
section
open ah
namespace Dyadic
def eQ(x:Do):Do:=
 .mkRat (x.num-1) x.gj
def fC (x:Do):Do:=
 .mkRat (x.num+1) x.gj
lemma kO{x:Do}(h:x.den≠1):(eQ x).den<x.den:=by
 rw[den,eQ,i9]
 exact vx ((zf h).sub_odd odd_one).two_dvd h
lemma mi{x:Do}(h:x.den≠1):(fC x).den<x.den:=by
 rw[den,fC,i9]
 exact vx ((zf h).add_odd odd_one).two_dvd h
@[simp]
lemma Cs (x:Do):eQ (-x)=-fC x:=by
 unfold eQ fC
 apply U3
 simp[Rat.neg_mkRat,←SS]
@[simp]
lemma J4(x:Do):fC (-x)=-eQ x:=by
 unfold eQ fC
 apply U3
 simp[Rat.neg_mkRat,←SS]
lemma wU{x y:Do}(hd:x.den≤y.den)(h:x<y):x≤y.eQ:=by
 obtain⟨m,rfl⟩:=sZ hd y.gj
 conv_rhs at h=>rw[←y.sX]
 rw[sY]at h
 rwa[eQ,Bx,Int.le_sub_one_iff]
lemma BB{x y:Do}(hd:y.den≤x.den)(h:x<y):x.fC≤y:=by
 have Jf:(-y).den≤(-x).den:=by simpa using hd
 simpa using wU Jf (neg_lt_neg h)
lemma jx{x:Do}(h:x.den=1):eQ x=x.num-1:=by
 simp[eQ,h]
@[simp]
lemma wV(x:Do):eQ x<x:=by
 conv_rhs=>rw[←x.sX]
 rw[eQ,sY]
 exact sub_one_lt x.num
@[simp]
lemma zh(x:Do):x<fC x:=by
 simpa using wV (-x)
lemma BC (x:Do):eQ x<fC x:=
 (wV x).trans (zh x)
lemma sO(x:Do):eQ x=x-(x.den:ℚ)⁻¹:=by
 simp[eQ,Ra,sub_div,SH]
lemma z4(x:Do):fC x=x+(x.den:ℚ)⁻¹:=by
 simp[fC,Ra,add_div,SH]
lemma mj{x y:Do}(h:x.den≤y.den):
  eQ (x+y)≤x+eQ y:=by
 rw[←Dyadic.coe_le_coe]
 suffices (y.den:ℚ)⁻¹≤((x+y).den:ℚ)⁻¹ by simpa[sO,Rat.add_assoc,Qp]
 rw[inv_le_inv₀ (mod_cast y.den_pos) (mod_cast den_pos _)]
 exact_mod_cast wQ h
lemma vy{x y:Do}(h:y.den≤x.den):
  eQ (x+y)≤eQ x+y:=by
 simpa[add_comm]using mj h
lemma pX{x y:Do}(h:x.den≤y.den):
  x+fC y≤fC (x+y):=by
 simpa only[←neg_add,Cs,neg_le_neg_iff]using
  @mj (-x) (-y) (by simpa using h)
lemma vz{x y:Do}(h:y.den≤x.den):
  fC x+y≤fC (x+y):=by
 simpa[add_comm]using pX h
lemma xK{x:Do}(hx:x.den≠1):
  max x.eQ.den x.fC.den=x.den/2:=by
 unfold UN at hx⊢
 rw[sO,z4]
 unfold UN
 rw[Rat.sub_def',Tl,QM (by positivity),
  Rat.add_def',Tl,QM (by positivity),
  Rat.den_inv_of_ne_zero (by positivity),Rat.num_inv,Rat.num_natCast,
  RL,Rat.den_natCast,Int.sign_natCast_of_ne_zero x.den_ne_zero,
  Qc,Int.one_mul,←Int.sub_mul,←Int.add_mul,
  Int.natAbs_mul,Int.natAbs_mul,RL,
  Tk,Sx _ _ x.den_pos,
  Tk,Sx _ _ x.den_pos]
 generalize hn:x.toRat.num=n,hd:x.toRat.den=d
 obtain⟨e,rfl⟩:∃e,2^e=d:=by
  rw[←hd,←Submonoid.mem_powers_iff]
  exact x.gj
 cases e with
 | zero=>exact(hx hd).elim
 | succ e=>
  have⟨l2,Oy⟩:Even (n-1).natAbs:=by simpa[hn]using x.zf hx
  have⟨u2,Oz⟩:Even (n+1).natAbs:=by simpa[hn]using x.zf hx
  rw[Qi,Nat.mul_div_cancel _ two_pos,Oy,Oz,
   ←Nat.mul_two,←Nat.mul_two,Tk,Tk,
   Sx _ _ two_pos,Sx _ _ two_pos]
  refine PV (max_le (Nat.div_le_self _ _) (Nat.div_le_self _ _)) ?_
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
def aI(x:Do):ah:=
 if _:x.den=1 then x.num else(Ue (Ug {aI (eQ x)} {aI (fC x)}) ⟨⟩)
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [P5,P6,Dyadic.kO,Dyadic.mi] | decreasing_tactic)
instance:Coe Do ah:=⟨aI⟩
lemma ew{x:Do}(hx:x.den=1):(x:ah)=x.num:=by
 rw[aI,Qj hx]
@[simp] lemma oQ(n:ℤ):((n:Do):ah)=n:=by
 simpa using ew (U4 n)
@[simp] lemma vZ(n:ℕ):((n:Do):ah)=n:=oQ n
@[simp] lemma sn:((0:Do):ah)=0:=vZ 0
@[simp] lemma Dt: ((1:Do):ah)=1:=by simpa using vZ 1
lemma dr{x:Do}(hx:x.den≠1):
  x=(Ue (Ug {(eQ x:ah)} {(fC x:ah)}) ⟨⟩):=by
 rw[aI,QB hx]
@[simp]
lemma rp(x:Do):(-x:Do)=-(x:ah):=by
 unfold aI
 rw[Bb]
 split_ifs with h
 ·simp
 ·simpa using⟨rp _,rp _⟩
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [P5,P6,Dyadic.kO,Dyadic.mi] | decreasing_tactic)
lemma da{x:Do}{y:ah}(h:y∈(Uh .left x)):
  y=eQ x:=by
 by_cases hx:x.den=1
 ·rw[ew hx]at h
  rw[jx hx,fW h,
   ←R8 (R:=Do),←R9,oQ]
 ·simpa[dr hx]using h
lemma dE{x:Do}{y:ah}(h:y∈(Uh .right x)):
  y=fC x:=by
 have:-y∈(Uh .left (-x:Do)):=by simpa
 simpa using da this
instance _root_.ah.Short.z5(x:Do):Short x:=by
 rw[aI]
 split_ifs with h
 ·exact .intCast _
 ·rw[sN]
  simpa using⟨.z5 _, .z5 _⟩
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [P5,P6,Dyadic.kO,Dyadic.mi] | decreasing_tactic)
lemma x9(x:Do)[hx:ai (x:ah.{u})]:
  ai (eQ x:ah.{u}):=by
 by_cases h:x.den=1
 ·rw[jx h,←R8,←R9,oQ]
  infer_instance
 ·apply hx.av (p:=left)
  simp[dr h]
lemma B7(x:Do)[hx:ai (x:ah.{u})]:
  ai (aI.{u} (fC x)):=by
 have:ai (-x:Do):=by simpa
 simpa using x9 (-x)
lemma zi(x:Do)[hx:ai (x:ah.{u})]:
  (eQ x:ah.{u})<x:=by
 by_cases h:x.den=1
 ·rw[jx h,←R8,←R9,oQ,
   ew h]
  simp
 ·apply hx.dm
  simp[dr h]
lemma C2(x:Do)[hx:ai (x:ah.{u})]:
  x<(fC x:ah.{u}):=by
 have:ai (-x:Do):=by simpa
 simpa using zi (-x)
lemma jy{x y:Do}
  [ai (x:ah.{u})][ai (aI.{u} y)](h:x<y):(x:ah.{u})<y:=by
 by_cases H:x.den=1∧y.den=1
 ·rwa[ew H.1,ew H.2,Eg,
   ←Int.cast_lt (R:=Do),cA H.1,
   cA H.2]
 ·obtain hd | hd:=Rp x.den y.den
  ·have:=x9 y
   have hy:=zi y
   by_cases tj:y.den=1
   ·rw[tj,mK]at hd
    exact(H ⟨hd,tj⟩).elim
   ·exact(rm jy (wU hd h)).trans_lt hy
  ·have:=B7 x
   have hx:=C2 x
   by_cases Eu:x.den=1
   ·rw[Eu,mK]at hd
    exact(H ⟨Eu,hd⟩).elim
   ·exact hx.trans_le (rm jy (BB hd h))
termination_by (x.den,y.den)
decreasing_by (all_goals first | solve_by_elim [P5,P6,Dyadic.kO,Dyadic.mi] | decreasing_tactic)
instance _root_.ah.ai.z5(x:Do):ai x:=by
 by_cases h:x.den=1
 ·rw[ew h]
  infer_instance
 ·rw[iT,dr h]
  have:=ah.ai.z5 (eQ x)
  have:=ah.ai.z5 (fC x)
  have:=jy (BC x)
  simp_all
termination_by x.den
decreasing_by (all_goals first | solve_by_elim [P5,P6,Dyadic.kO,Dyadic.mi] | decreasing_tactic)
def iD:Do↪o ah:=
 .ofStrictMono aI fun _ _↦by exact jy
@[simp]
lemma Ex{x y:Do}:(x:ah)≤y↔x≤y:=
 iD.le_iff_le
@[simp]
lemma gz{x y:Do}:(x:ah)<y↔x<y:=
 iD.lt_iff_lt
@[simp]
lemma Io{x y:Do}:(x:ah)=y↔x=y:=
 iD.inj
lemma fp(x y:Do):(AB (· ≤·) ((x+y:Do):ah.{u}) (x+y)):=by
 by_cases H:x.den=1∧y.den=1
 ·rw[←cA H.1,←cA H.2]
  simpa[←Int.cast_add]using y3 ..
 apply de.eu ?_ (fun z hz↦ ?_) (fun z hz↦ ?_)
 ·rw[de,eC,eC]
  refine⟨⟨?_, ?_⟩,⟨?_, ?_⟩⟩
  all_goals
   intro z hz
   first
    | obtain rfl:=da hz
    | obtain rfl:=dE hz
   grw [←fp]
   simp
 ·obtain rfl:=da hz
  obtain h | h:=RE x.den y.den
  ·by_cases hy:y.den=1;·simp_all
   use x+eQ y
   have hy:=dr hy
   have:(eQ y:ah)∈(Uh .left y):=by rw[hy];simp
   rw[←(fp ..).le_congr_right,hy]
   simpa using mj h
  ·use eQ x+y
   have hx:=dr (rn h)
   have:(eQ x:ah)∈(Uh .left x):=by rw[hx];simp
   rw[←(fp ..).le_congr_right,hx]
   simpa using vy h.le
 ·obtain rfl:=dE hz
  obtain h | h:=RE x.den y.den
  ·by_cases hy:y.den=1;·simp_all
   use x+fC y
   have hy:=dr hy
   have:(fC y:ah)∈(Uh .right y):=by rw[hy];simp
   grw [←(fp ..).le_congr_left,hy]
   simpa using pX h
  ·use fC x+y
   have hx:=dr (rn h)
   have:(fC x:ah)∈(Uh .right x):=by rw[hx];simp
   rw[←(fp ..).le_congr_left,hx]
   simpa using vz h.le
termination_by ((x:ah.{u}),(y:ah.{u}))
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
lemma a1(x:Do):(AB (· ≤·) (x:ah) (x:ℚ)):=by
 by_cases h:x.den=1
 ·rw[ew h,←(gf _).antisymmRel_congr_left,
   Rat.coe_int_num_of_den_eq_one h]
 ·have:=AO h
  have:=(fp x x).symm.trans (a1 (x+x))
  simp_all[←UF,←two_mul]
termination_by x.den
@[simp]
lemma _root_.aq.cC (x:Do):Um x=x:=by
 simpa using UZ x.a1
@[simp]
lemma s0{x:Do}{y:ℚ}:(x:ah)<y↔x<y:=by
 simp[(a1 x).lt_congr_left]
@[simp]
lemma yv{x:Do}{y:ℚ}:(x:ah)≤y↔x≤y:=by
 simp[(a1 x).le_congr_left]
@[simp]
lemma s3{x:ℚ}{y:Do}:(x:ah)<y↔x<y:=by
 simp[(a1 y).lt_congr_right]
@[simp]
lemma yw{x:ℚ}{y:Do}:(x:ah)≤y↔x≤y:=by
 simp[(a1 y).le_congr_right]
@[simp]
lemma oX{x:Do}{y:ℤ}:(x:ah)<y↔x<y:=by
 simp[←(gf y).lt_congr_right]
@[simp]
lemma oY{x:ℤ}{y:Do}:(x:ah)<y↔x<y:=by
 simp[←(gf x).lt_congr_left]
@[simp]
lemma oZ{x:Do}{y:ℕ}:(x:ah)<y↔x<y:=
 oX (y:=y)
@[simp]
lemma o0{x:ℕ}{y:Do}:(x:ah)<y↔x<y:=
 oY (x:=x)
@[simp]
lemma F0{x:Do}:(x:ah)<0↔x<0:=
 oZ (y:=0)
@[simp]
lemma rN{x:Do}:0<(x:ah)↔0<x:=
 o0 (x:=0)
end Dyadic
namespace ah
lemma sy(x:ah)[Short x][ai x]:∃y:Do,(AB (· ≤·) x y.aI):=by
 have z1 (y:(Uh .left x)):∃z:Do,(AB (· ≤·) y.1 z.aI):=by
  have:=ai.av y.2
  have:=Short.av y.2
  exact ah.sy _
 have CP (y:(Uh .right x)):∃z:Do,(AB (· ≤·) y.1 z.aI):=by
  have:=ai.av y.2
  have:=Short.av y.2
  exact ah.sy _
 choose f hf using z1
 choose g hg using CP
 obtain⟨y,KC,KD⟩:=by
  refine(Set.finite_range f).exists_between' (Set.finite_range g) (fun x hx y hy↦ ?_)
  obtain⟨a,rfl⟩:=hx
  obtain⟨b,rfl⟩:=hy
  rw[←Dyadic.gz]
  grw [←hf,←hg]
  exact ai.g2 a.2 b.2
 have:∃y,de (Dyadic.aI y) x:=by
  use y
  constructor<;>intro z hz
  ·have:=KC _ (S6 ⟨z,hz⟩)
   rw[←Dyadic.gz]at this
   grw [←hf]at this
   exact this.not_ge
  ·have:=KD _ (S6 ⟨z,hz⟩)
   rw[←Dyadic.gz]at this
   grw [←hg]at this
   exact this.not_ge
 obtain⟨z,H⟩:=exists_minimalFor_of_wellFoundedLT _ (af∘Dyadic.aI) this
 use z
 refine(de.gh H.1 fun p _ xH hz↦ ?_).symm
 cases p
 ·obtain rfl:=Dyadic.da xH
  have xH:=cf xH
  exact(H.2 hz xH.le).not_gt xH
 ·obtain rfl:=Dyadic.dE xH
  have xH:=cf xH
  exact(H.2 hz xH.le).not_gt xH
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
def eR(x:ah)[Short x][ai x]:Do:=
 So x.sy
@[simp]
lemma vA(x:ah)[Short x][ai x]:(AB (· ≤·) x x.eR):=
 RX x.sy
@[simp]
lemma vB(x:ah)[Short x][ai x]:(AB (· ≤·) (x.eR:ah) x):=
 (vA x).symm
@[simp]
lemma _root_.aq.uw(x:ah)[Short x][ai x]:
  x.eR=Um x:=by
 simpa using UZ (vB x)
end ah
end
open _root_ renaming aq.cC->UJ
section
open ah
lemma jX{K:Type*}[Field K][L1 K][SG K]
  [Archimedean K]{x y:K}(h:x<y):∃q:Do,x<q.toRat∧q.toRat<y:=by
 obtain⟨n,nh⟩:=RQ (y-x)⁻¹
 have:=nh.trans (Nat.cast_lt.2 Nat.lt_two_pow_self)
 obtain⟨z,hz,xH⟩:=exists_div_btwn h (nh.trans (Nat.cast_lt.2 Nat.lt_two_pow_self))
 use .mkRat z ((Submonoid.mem_powers_iff ..).2 ⟨n,rfl⟩)
 simp_all[Ra]
namespace Real
def aI(x:ℝ):ah.{u}:=
 (Ue (Ug ((↑)'' {q:Do | q.toRat<x}) ((↑)'' {q:Do | x<q.toRat})) ⟨⟩)
instance:Coe ℝ ah:=⟨aI⟩
instance ai.aI(x:ℝ):ai x:=by
 rw[Real.aI]
 apply ai.mk
 ·simp only[bn,bc,Qz,Set.mem_ofPred]
  intro x hx y hy
  simpa using hx.trans hy
 ·aesop (add simp[ai.z5])
@[simp]
lemma jV(x:ℝ):(Uh .left x)=(↑)'' {q:Do | q.toRat<x}:=
 bn ..
@[simp]
lemma jn(x:ℝ):(Uh .right x)=(↑)'' {q:Do | x<q.toRat}:=
 bc ..
lemma dX{P:ah→Prop}{x:ℝ}:
  (∀y∈(Uh .left x),P y)↔∀q:Do,q.toRat<x→P q:=by
 aesop
lemma eF{P:ah→Prop}{x:ℝ}:
  (∀y∈(Uh .right x),P y)↔∀q:Do,x<q.toRat→P q:=by
 aesop
lemma e5{q:Do}{x:ℝ}(h:q.toRat<x):
  (q:ah)∈(Uh .left x):=by
 simpa
lemma l3{q:Do}{x:ℝ}(h:x<q.toRat):
  (q:ah)∈(Uh .right x):=by
 simpa
def iD:ℝ↪o ah:=
 .ofStrictMono aI fun x y h↦by
  obtain⟨q,hx,hy⟩:=jX h
  trans (q:ah)
  ·apply ai.cR
   simpa[aI]
  ·apply ai.dm
   simpa[aI]
@[simp]
lemma Go{x y:ℝ}:(x:ah)≤y↔x≤y:=
 iD.le_iff_le
@[simp]
lemma lF{x y:ℝ}:(x:ah)<y↔x<y:=
 iD.lt_iff_lt
@[simp]
lemma rp(x:ℝ):aI (-x)=-aI x:=by
 simp_rw[aI,yj,Be,
  ←Set.image_neg_of_apply_neg_eq_neg (fun _ _↦Dyadic.rp _)]
 aesop (add simp[lt_neg,neg_lt])
lemma ke(q:ℚ):(AB (· ≤·) (aI q) q):=by
 rw[AB,a2,a2]
 refine⟨⟨?_,fun x hx↦ ?_⟩,⟨fun x hx↦ ?_, ?_⟩⟩
 ·aesop
 ·obtain⟨r,hr,va⟩:=dT hx
  obtain⟨s,hs,zj⟩:=jX hr
  rw[←ah.ratCast_lt]at zj
  grw [←va]at zj
  apply iS (z:=s)
  ·rw[Rat.cast_eq_id,id]at zj
   grw [←s.a1]at zj
   exact zj.le
  ·simpa
 ·obtain⟨r,hr,va⟩:=d5 hx
  obtain⟨s,hs,zj⟩:=jX hr
  rw[←ah.ratCast_lt]at hs
  grw [←va]at hs
  apply mI (z:=s)
  ·rw[Rat.cast_eq_id,id]at hs
   grw [←s.a1]at hs
   exact hs.le
  ·simpa
 ·aesop
lemma iX(q:Do):(AB (· ≤·) (aI q.toRat) q):=by
 rw[q.a1.antisymmRel_congr_right]
 exact ke _
lemma wg(n:ℕ):(AB (· ≤·) (aI n) n):=by
 rw[←Rat.cast_natCast]
 simpa using iX n
lemma jY:(AB (· ≤·) (aI 0) 0):=by simpa using wg 0
@[simp]
lemma s3{q:ℚ}{x:ℝ}:q<(x:ah)↔q<x:=by
 rw[←(ke q).lt_congr_left,lF]
@[simp]
lemma s0{q:ℚ}{x:ℝ}:(x:ah)<q↔x<q:=by
 rw[←(ke q).lt_congr_right,lF]
@[simp]
lemma yw{q:ℚ}{x:ℝ}:q≤(x:ah)↔q≤x:=by
 simp[←QF,←ai.not_lt]
@[simp]
lemma yv{q:ℚ}{x:ℝ}:(x:ah)≤q↔x≤q:=by
 simp[←QF,←ai.not_lt]
lemma tk(x:ℝ)(q:ℚ):(AB (· ≤·) (aI (x+q)) (x+q)):=by
 rw[AB,a2,a2,eC,eC]
 simp_rw[dX,eF,ai.not_le]
 refine⟨⟨fun r hr↦ ?_,⟨fun r hr↦ ?_, ?_⟩⟩,⟨⟨fun r hr↦ ?_, ?_⟩,fun r hr↦ ?_⟩⟩
 ·grw [r.a1]
  rw[←Ur]
  grw [←ah.ja]
  simpa[Ru]
 ·grw [r.a1,←ah.tF]
  simpa
 ·intro y hy
  obtain⟨r,hr,hy⟩:=dT hy
  grw [hy]
  rw[←ratCast_lt,←SZ x]at hr
  obtain⟨s,hs,zj⟩:=Q6 hr
  apply(lt_trans (b:=(s:ah)) _ _).not_ge
  ·simpa
  ·rw[←Ur]
   grw [←ah.ja]
   simpa[Ru]
 ·grw [r.a1,←ah.tF]
  simpa
 ·intro y hy
  obtain⟨r,hr,hy⟩:=d5 hy
  grw [hy]
  rw[←ratCast_lt,←SZ x]at hr
  obtain⟨s,hs,zj⟩:=Q6 hr
  apply(lt_trans (b:=(s:ah)) _ _).not_ge
  ·rw[←Uz]
   grw [←ah.ja]
   simpa[Q8]
  ·simpa
 ·grw [r.a1]
  rw[←Uz]
  grw [←ah.ja]
  simpa[Q8]
lemma ow(x:ℝ)(q:Do):(AB (· ≤·) (aI (x+q.toRat)) (x+q)):=
 (tk _ _).trans (vW q.a1.symm)
lemma tY(q:Do)(x:ℝ):(AB (· ≤·) (aI (q.toRat+x)) (q+x)):=by
 simpa[P7]using ow x q
lemma fp(x y:ℝ):(AB (· ≤·) (aI (x+y)) (x+y)):=by
 rw[AB,a2,a2,eC,eC]
 simp_rw[dX,eF,ai.not_le]
 refine⟨⟨?_,⟨?_, ?_⟩⟩,⟨⟨?_, ?_⟩, ?_⟩⟩<;>intro q hq
 ·rw[←Ru]at hq
  obtain⟨r,hr,va⟩:=Q6 hq
  rw[sub_lt_comm]at hr
  obtain⟨s,hs,zj⟩:=Q6 hr
  trans r+s
  ·rw[P7,q.a1.lt_congr_left,←Ur,
    ←(ja ..).lt_congr_left]
   simp_all[←Rat.cast_sub]
  ·apply Q9<;>simpa
 on_goal 5=>
  rw[←Q8]at hq
  obtain⟨r,hr,va⟩:=Q6 hq
  rw[lt_sub_comm]at va
  obtain⟨s,hs,zj⟩:=Q6 va
  trans r+s
  ·apply Q9<;>simpa
  ·grw [q.a1]
   rw[P7,←Uz]
   grw [←ja]
   simp_all[←Rat.cast_sub]
 all_goals
  first | grw [←tY] | grw [←ow]
  simpa
lemma zk(x y:ℝ):(AB (· ≤·) (aI (x-y)) (x-y)):=by
 simpa[Qp]using fp x (-y)
def aB(x:ℝ):aq:= .mk x
instance:Coe ℝ aq:=⟨aB⟩
@[simp] lemma _root_.aq.dK(x:ℝ): .mk x.aI=x.aB:=rfl
def ml:ℝ↪o aq:=
 .ofStrictMono aB fun _ _ h↦iD.strictMono h
@[simp]
lemma dJ{x y:ℝ}:(x:aq)≤y↔x≤y:=
 ml.le_iff_le
@[simp]
lemma bb{x y:ℝ}:(x:aq)<y↔x<y:=
 ml.lt_iff_lt
@[simp]
lemma jF{x y:ℝ}:(x:aq)=y↔x=y:=
 ml.inj
@[simp]
lemma aY(q:ℚ):aB q=q:=by
 simpa using UZ (ke q)
@[simp] lemma ca(n:ℕ):aB n=n:=by
 simpa using aY n
@[simp] lemma fK(n:ℕ)[n.AtLeastTwo]:aB ofNat(n)=n:=
 ca n
@[simp] lemma bC:aB 0=0:=by simpa using ca 0
@[simp] lemma bS:aB 1=1:=by simpa using ca 1
@[simp] lemma dU{x:ℝ}:(x:aq)=0↔x=0:=by rw[←jF,bC]
@[simp] lemma DC{x:ℝ}:(x:aq)=1↔x=1:=by rw[←jF,bS]
@[simp] lemma gL{x:ℝ}:0≤(x:aq)↔0≤x:=by rw[←dJ,bC]
@[simp] lemma wW{x:ℝ}:(x:aq)≤0↔x≤0:=by rw[←dJ,bC]
@[simp] lemma bK{x:ℝ}:0<(x:aq)↔0<x:=by rw[←bb,bC]
@[simp] lemma zl{x:ℝ}:(x:aq)<0↔x<0:=by rw[←bb,bC]
@[simp]
lemma bP(x:ℝ):aB (-x)=-aB x:=
 UZ (rp _).antisymmRel
@[simp]
lemma dq(x y:ℝ):aB (x+y)=x+y:=
 UZ (fp x y)
@[simp]
lemma cJ(x y:ℝ):aB (x-y)=x-y:=
 UZ (zk x y)
lemma r5{a b x:ℝ}(h:a*x<b):
  ∃q:ℚ,a*x≤q*x∧q*x<b:=by
 obtain hx | rfl | hx:=Qw x 0
 ·rw[←SV hx]at h
  obtain⟨q,hq,Hz⟩:=Q6 h
  use q,mul_le_mul_of_nonpos_right Hz.le hx.le
  rwa[←SV hx]
 ·use 0
  simp_all
 ·rw[←SF hx]at h
  obtain⟨q,hq,Hz⟩:=Q6 h
  use q,QD hq.le hx.le
  rwa[←SF hx]
lemma wX{a b x:ℝ}(h:a<b*x):
  ∃q:ℚ,a<q*x∧q*x≤b*x:=by
 have:-b*x< -a:=by simpa
 obtain⟨q,hq,Hz⟩:=r5 this
 use -q
 simp_all[lt_neg,neg_le]
lemma yx{x:ℝ}{q r:ℚ}(h:x*r≤q*r):
  aI x*r≤q*r:=by
 obtain hr | rfl | hr:=Qw r 0<;>simp_all
lemma xM{x:ℝ}{q r:ℚ}(h:q*r≤x*r):
  q*r≤aI x*r:=by
 obtain hr | rfl | hr:=Qw r 0<;>simp_all
lemma rr{x:ℝ}{q r s:ℚ}(h:x*s<x*q-r*q+r*s):
  aM (aI x) q r s<aI.{u} (x*q):=by
 obtain⟨t,ht,uh⟩:=r5 h
 apply lt_of_le_of_lt (b:=((r*q+t*s-r*s:):ah))
 ·have:=yx.{u} ht
  simp_all[aM,←UA]
 ·rw[←Ru,Q8]at uh
  convert uh
  simp only[s3,Rat.cast_sub,R0,Rat.cast_mul]
  abel_nf
lemma rt{x:ℝ}{q r s:ℚ}(h:x*q-r*q+r*s<x*s):
  aI.{u} (x*q)<aM (aI x) q r s:=by
 obtain⟨t,ht,uh⟩:=wX h
 apply Sl (b:=((r*q+t*s-r*s:):ah))
 ·rw[←Q8,Ru]at ht
  convert ht
  simp only[s0,Rat.cast_sub,R0,Rat.cast_mul]
  abel_nf
 ·have:=xM.{u} uh
  simp_all[aM,←UA]
lemma tl(x:ℝ)(q:ℚ):(AB (· ≤·) ((x*q).aI) (x*q)):=by
 rw[AB,a2,a2,cq,cq,
  UW,UW]
 simp_rw[dX,eF,ai.not_le]
 refine⟨⟨fun r h↦ ?_,⟨?_, ?_⟩⟩,⟨⟨?_, ?_⟩,fun r h↦ ?_⟩⟩
 any_goals intro r hr y hy;(try have:=Ui hy)
 ·grw [r.a1]
  obtain hq | rfl | hq:=Qw q 0
  ·rw[←lt_div_iff_of_neg (mod_cast hq)]at h
   rw[←ai.lt_div_iff_of_neg (by simpa)]
   grw [←jb]
   simpa
  ·simp_all
  ·rw[←Tq (mod_cast hq)]at h
   rw[←ai.BA (by simpa)]
   grw [←jb]
   simpa
 ·obtain⟨s,hs,hy⟩:=dT hy
  grw [ai.gy r.a1,ai.mg hy]
  apply(rt _).not_ge
  have:0<(x-r.toRat)*(s-q):=by apply Qq<;>simpa[PP]
  simp_all[Qy,RS,Q8]
 ·obtain⟨s,hs,hy⟩:=d5 hy
  grw [ai.gy r.a1,ai.mg hy]
  apply(rt _).not_ge
  have:0<(x-r.toRat)*(s-q):=by apply R6<;>simpa[PP]
  simp_all[Qy,RS,Q8]
 ·obtain⟨s,hs,hy⟩:=d5 hy
  grw [ai.gy r.a1,ai.mg hy]
  apply(rr _).not_ge
  have:0<(x-r.toRat)*(q-s):=by apply Qq<;>simpa[PP]
  simp_all[Qy,RS,Ru]
 ·obtain⟨s,hs,hy⟩:=dT hy
  grw [ai.gy r.a1,ai.mg hy]
  apply(rr _).not_ge
  have:0<(x-r.toRat)*(q-s):=by apply R6<;>simpa[PP]
  simp_all[Qy,RS,Ru]
 ·rw[r.a1.lt_congr_right]
  obtain hq | rfl | hq:=Qw q 0
  ·rw[←SV (mod_cast hq)]at h
   rw[←ai.div_lt_iff_of_neg (by simpa)]
   grw [←jb]
   simpa
  ·simp_all
  ·rw[←SF (mod_cast hq)]at h
   rw[←ai.Bz (by simpa)]
   grw [←jb]
   simpa
lemma pY{x y:ℝ}{q:Do}
  (hx:0<x)(hy:0<y)(h:q.toRat<x*y):(q:ah)<x*y:=by
 rw[←Tq hy]at h
 obtain⟨r,hr,va⟩:=Q6 (max_lt h hx)
 obtain⟨hr,Gp⟩:=max_lt_iff.1 hr
 rw[div_lt_comm₀ hy Gp]at hr
 obtain⟨s,hs,zj⟩:=Q6 (max_lt hr hy)
 trans r*s
 ·grw [PX,q.a1,←ah.ai.BA,←jb]<;>
   simp_all[←Rat.cast_div]
 ·simp_rw[←Uj]
  dsimp
  apply mul_lt_mul _ (RF _) _ (RF _)<;>
   simp_all[←bC,←aY]
lemma pZ{x y:ℝ}{q:Do}
  (hx:0<x)(hy:0<y)(h:x*y<q.toRat):x*y<(q:ah):=by
 rw[←SF hy]at h
 obtain⟨r,hr,va⟩:=Q6 h
 have Gp:=hx.trans hr
 rw[lt_div_comm₀ Gp hy]at va
 obtain⟨s,hs,zj⟩:=Q6 va
 trans r*s
 ·simp_rw[←Uj]
  dsimp
  apply mul_lt_mul _ (RF _) _ (RF _)<;>
   simp_all[←bC,←aY]
 ·grw [PX,q.a1, ←ah.ai.Bz,←jb]<;>
   simp_all[←Rat.cast_div]
lemma qC{x y:ℝ}(q:Do)(h:q.toRat<x*y):
  (q:ah.{u})<x*y:=by
 obtain hx | rfl | hx:=Qw x 0
 ·obtain hy | rfl | hy:=Qw y 0
  ·have:=@pY.{u} (-x) (-y) q
   simp_all
  ·grw [ai.e6 jY]
   simp_all
  ·have:=@pZ.{u} (-x) y (-q)
   simp_all
 ·grw [ai.lE jY]
  simp_all
 ·obtain hy | rfl | hy:=Qw y 0
  ·have:=@pZ.{u} x (-y) (-q)
   simp_all
  ·grw [ai.e6 jY]
   simp_all
  ·exact pY hx hy h
lemma wh{x y:ℝ}(q:Do)(h:x*y<q.toRat):
  x*y<(q:ah.{u}):=by
 have:=@qC.{u} (-x) y (-q)
 simp_all
lemma wj(x:ℝ)(q:ℚ):aB (x*q)=x*q:=by
 simpa using UZ (tl x q)
lemma ux {x y : ℝ} {q r : Do} :
  (AB (· ≤·) (aM (aI x) (aI y) q r) (aI (q.toRat*y+x*r.toRat-q.toRat*r.toRat))):=by
 simp[←UF,aM,PX,wj]
lemma zm(x y:ℝ):(AB (· ≤·) ((x*y).aI) (x*y)):=by
 rw[AB,a2,a2,cq,cq,
  UW,UW]
 dsimp
 simp_rw[dX,eF,ai.not_le]
 refine⟨⟨qC,⟨?_, ?_⟩⟩,⟨⟨?_, ?_⟩,wh⟩⟩<;>
  (intro q hq r hr;grw [ux];rw[lF])
 ·have:0<(x-q.toRat)*(r.toRat-y):=by apply Qq<;>simpa[PP]
  simp_all[Qy,RS,SE,RO]
 ·have:0<(x-q.toRat)*(r.toRat-y):=by apply R6<;>simpa[PP]
  simp_all[Qy,RS,SE,RO]
 ·have:0<(x-q.toRat)*(y-r.toRat):=by apply Qq<;>simpa[PP]
  simp_all[Qy,RS,lt_sub_iff_add_lt',RO]
 ·have:0<(x-q.toRat)*(y-r.toRat):=by apply R6<;>simpa[PP]
  simp_all[Qy,RS,lt_sub_iff_add_lt',RO]
@[simp]
lemma bT (x y:ℝ):(x*y).aB=x*y:=
 UZ (zm x y)
def gK:ℝ→+*o aq where
 toFun:=aB
 map_zero':=bC
 map_one':=bS
 map_add':=dq
 map_mul':=bT
 monotone':=ml.monotone
@[simp]
lemma eL(x:ℝ):x⁻¹.aB=x.aB⁻¹:=
 map_inv₀ gK x
@[simp]
lemma Ha(x y:ℝ):(x/y).aB=x/y:=
 map_div₀ gK x y
lemma zn(x:ℝ):(AB (· ≤·) (x⁻¹.aI) (x.aI⁻¹)):=by
 simp[←UF]
@[simp]
lemma E3{q:Do}{x:ℝ}:q<(x:ah)↔q.toRat<x:=by
 rw[←(iX q).lt_congr_left,lF]
@[simp]
lemma E4{q:Do}{x:ℝ}:(x:ah)<q↔x<q.toRat:=by
 rw[←(iX q).lt_congr_right,lF]
@[simp]
lemma E5{q:Do}{x:ℝ}:q≤(x:ah)↔q.toRat≤x:=by
 simp[←QF,←ai.not_lt]
@[simp]
lemma E9{q:Do}{x:ℝ}:(x:ah)≤q↔x≤q.toRat:=by
 simp[←QF,←ai.not_lt]
@[simp]
lemma oX{x:ℝ}{y:ℤ}:(x:ah)<y↔x<y:=by
 simp[←(gf y).lt_congr_right]
@[simp]
lemma yy{x:ℝ}{y:ℤ}:(x:ah)≤y↔x≤y:=by
 simp[←(gf y).le_congr_right]
@[simp]
lemma oY{x:ℤ}{y:ℝ}:(x:ah)<y↔x<y:=by
 simp[←(gf x).lt_congr_left]
@[simp]
lemma oZ{x:ℝ}{y:ℕ}:(x:ah)<y↔x<y:=
 oX (y:=y)
@[simp]
lemma yA{x:ℝ}{y:ℕ}:(x:ah)≤y↔x≤y:=
 yy (y:=y)
@[simp]
lemma o0{x:ℕ}{y:ℝ}:(x:ah)<y↔x<y:=
 oY (x:=x)
lemma tG{x:ℝ}(h:0<x):0<(x:ah):=by
 simpa using o0 (x:=0) (y:=x) |>.2 (by simpa)
@[simp] lemma AQ{x:ℝ}:(x:ah)≤0↔x≤0:=by simpa using yA (x:=x) (y:=0)
end Real
end
open _root_ renaming Real.aY->Uo,Real.bb->Up,Real.bP->Uq,Real.bT->Uu,Real.bS->Uv,Real.bK->Uw,
 Real.cJ->UB,Real.bC->UE,Real.ca->UG,Real.eL->UH,Real.dJ->UQ,Real.fK->UV,Real.dU->UX,Real.dq->U7
section
open Ordinal
class au (α:Type*) where
 ar:α→α
namespace aa
variable{x y z:aa}
instance:au aa where
 ar x:=of (ω^x.val)
lemma ox(x:aa):(au.ar x)=of (ω^x.val):=rfl
@[simp] lemma Gq(x:rq):of (ω^x)=(au.ar (of x)):=rfl
@[simp] lemma oy(x:aa):((au.ar x)).val=ω^x.val:=rfl
@[simp] lemma iE:(au.ar (0:aa))=1:=by simp[ox]
@[simp] lemma a9(x:aa):0<(au.ar x):=opow_pos _ Rf
@[simp] lemma Gr:(au.ar (1:aa))=of ω:=by simp[ox]
lemma ya:Order.IsNormal (au.ar:aa→aa):=
 Ordinal.isNormal_opow one_lt_omega0
@[simp] lemma p3:(au.ar x)<(au.ar y)↔x<y:=ya.strictMono.lt_iff_lt
@[simp] lemma g6:(au.ar x)≤(au.ar y)↔x≤y:=ya.strictMono.le_iff_le
lemma db{x y:aa}(hy:y<(au.ar x))(n:ℕ):
  (∀z<(au.ar x),z+y<(au.ar x))∧(au.ar x)*n+y=of (ω^x.val*n+y.val):=by
 obtain rfl | hx:=P9 x 0
 ·simp_all
 have H:∀z<(au.ar x),z+y<(au.ar x):=by
  intro z hz
  have hm:=max_lt hy hz
  rw[ox,←yp,lt_omega0_opow (b:=x.val) hx]at hm
  obtain⟨a,ha,n,hn⟩:=hm
  have zT (n):=(db (a9 (of a)) n).2
  simp_rw[jm,PY,←Ei,bx]at zT
  rw[←zT]at hn
  calc
   z+y≤ max y z+max y z:=QX (QT ..) (QS ..)
   _<(au.ar (of a))*n+(au.ar (of a))*n:=Q9 hn hn
   _<_:=by
    rw[←QJ,←Ql,←val.lt_iff_lt,zT,oy]
    exact opow_mul_lt_opow (natCast_lt_omega0 _) ha
 refine⟨H,PV ?_ ?_⟩
 ·refine add_le_iff.2 ⟨?_, ?_⟩<;>intro z hz
  ·match n with
   | 0=>simp at hz
   | 1=>
    simp_rw[Qc,QC]at*
    apply(H z hz).trans_le
    rw[ox,of.le_iff_le]
    exact QE ..
   | n+1+1=>
    rw[Rz,mul_add_one]at hz
    obtain⟨a,ha,hz⟩:∃a<(au.ar x),z≤(au.ar x)*↑(n+1)+a:=by
     obtain(⟨a,ha,hz⟩ | h):=mc.1 hz
     ·have ND:=(db (a9 x) (n+1)).2
      simp_rw[jm,PY]at ND
      rw[ND,←yp,Rz,lt_mul_add_one_iff]at ha
      obtain⟨b,(hb:of b<(au.ar x)),J5⟩:=ha
      rw[Eh,←bx b,←(db hb n).2]at J5
      refine⟨_,hb,hz.trans<| (Rj J5 _).trans ?_⟩
      rw[P7,←GE,←mul_one_add,P7 1,←Rz]
     ·exact h
    have BY:=H a ha
    apply(Rj hz _).trans_lt
    rw[GE,(db BY _).2,of.lt_iff_lt]
    apply(QE ..).trans_lt'
    rw[Rz (n+1),QJ]
    simpa
  ·rw[(db (hz.trans hy) n).2]
   simpa
 ·exact(Dq ..).trans (Rj (Dr ..) _)
termination_by (x,n,y)
lemma DD(hx:x<(au.ar z))(hy:y<(au.ar z)):x+y<(au.ar z):=
 (db hy 0).1 x hx
lemma ip{x y:rq}(hy:y<ω^x)(n:ℕ):
  of (ω^x*n+y)=(au.ar (of x))*n+of y:=
 (db hy n).2.symm
@[simp]
lemma dh(x:rq)(n:ℕ):of (ω^x*n)=(au.ar (of x))*n:=by
 simpa using ip (opow_pos _ Rf) n
lemma uy(x:aa)(n:ℕ):(au.ar x)*n=of (ω^x.val*n):=by
 simp
lemma fX(h:x<y)(n:ℕ):(au.ar x)*n<(au.ar y):=by
 rw[uy]
 exact opow_mul_lt_opow (natCast_lt_omega0 n) h
lemma wY(hx:x≠0):y<(au.ar x)↔∃z<x,∃n:ℕ,y<(au.ar z)*n:=by
 rw[ox,←yp,lt_omega0_opow]
 ·simp_rw[uy]
  rfl
 ·assumption
lemma tH(hx:x≠0):(au.ar x)≤y↔∀z<x,∀n:ℕ,(au.ar z)*n≤y:=by
 rw[←QF,wY hx]
 simp
lemma qP{x y:rq}(hy:y<ω^(x+1))(n:ℕ):
  of (ω^x*n+y)=(au.ar (of x))*n+of y:=by
 simp_rw[opow_add_one,Ordinal.lt_mul_iff,Rq]at hy
 obtain⟨_,⟨m,rfl⟩,⟨r,hr,rfl⟩⟩:=hy
 rw[ip hr]
 simp_rw[←GE,←QJ,←Ql,ip hr]
lemma p4(x y:aa):(au.ar (x+y))=(au.ar x)*(au.ar y):=by
 obtain rfl | hx:=P9 x 0;·simp
 obtain rfl | hy:=P9 y 0;·simp
 have h:x+y≠0:=by simp_all
 apply PV
 ·simp_rw[tH h,mc]
  rintro z (⟨a,ha,hz⟩ | ⟨a,ha,hz⟩) n<;>apply(mul_le_mul_left (g6.2 hz) _).trans
  ·rw[p4,PX,←QI,PX _ ((au.ar a))]
   exact mul_le_mul_left (fX ha n).le _
  ·rw[p4,QI]
   exact RR (fX ha n).le _
 ·simp_rw[ys,wY hx,wY hy]
  rintro z ⟨a,ha,n,hz⟩ w ⟨b,hb,m,hw⟩
  apply(DD _ _).trans_le (vn ..)
  ·apply(mul_le_mul_left hz.le _).trans_lt
   rw[←PX,←QI,PX ((au.ar y)),←p4]
   exact fX (Rw ha y) n
  ·apply(RR hw.le _).trans_lt
   rw[←QI,←p4]
   exact fX (Qb hb x) m
termination_by (x,y)
end aa
end
open _root_ renaming au.ar->Ud
section
open Set
lemma Set.rO{α β γ:Type*}(f:α→β→γ)(s:Se α)(t:Se β):
  Set.image2 f s t=Fg (fun x:s×t↦f x.1 x.2):=by
 aesop
namespace ArchimedeanClass
lemma xN{x y:aq}:
  P8 x≤ P8 y↔∃q:Do,0<q∧q* |y| ≤ |x| :=by
 convert! mk_le_mk_iff_denselyOrdered ((Rat.castHom _).comp Dyadic.Ew) (x:=x) ?_
 ·exact(Ux.symm.trans Rat.cast_pos.symm)
 ·exact Rat.cast_strictMono.comp fun x y↦Dyadic.k2.mpr
end ArchimedeanClass
namespace ah
def zo(x:ah.{u}):ah.{u}:=
 (Ue (Ug (insert 0 (Fg (fun y:If (0:Do)×(Uh .left x)↦y.1*zo y.2))) (Fg (fun y:If (0:Do)×(Uh .right x)↦y.1*zo y.2))) ⟨⟩)
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
instance:au ah where
 ar:=zo
lemma ox(x:ah.{u}):(Ud x)=
  (Ue (Ug (insert 0 (image2 (fun r y↦↑r*(Ud (y:ah))) (If (0:Do)) (Uh .left x))) (image2 (fun r y↦↑r*(Ud y)) (If (0:Do)) (Uh .right x))) ⟨⟩):=by
 change zo _=_
 rw[zo]
 simp_rw[Set.rO]
 rfl
lemma ds (x:ah):(Uh .left ((Ud x)))=
  insert 0 (image2 (fun r y↦↑r*(Ud (y:ah))) (If (0:Do)) (Uh .left x)):=by
 rw[ox,bn,Set.rO]
lemma dc(x:ah):(Uh .right ((Ud x)))=
  image2 (fun r y↦↑r*(Ud (y:ah))) (If (0:Do)) (Uh .right x):=by
 rw[ox,bc,Set.rO]
@[simp]
lemma di{x:ah}{P:ah→Prop}:(∀y∈(Uh .left ((Ud x))),P y)↔
  P 0∧∀r:Do,0<r→∀y∈(Uh .left x),P (r*(Ud y)):=by
 rw[ds,forall_mem_insert,forall_mem_image2]
 rfl
@[simp]
lemma dY{x:ah}{P:ah→Prop}:(∀y∈(Uh .right ((Ud x))),P y)↔
  ∀r:Do,0<r→∀y∈(Uh .right x),P (r*(Ud y)):=by
 rw[dc]
 exact forall_mem_image2
@[simp]
lemma vC{x:ah}{P:ah→Prop}:(∃y∈(Uh .left ((Ud x))),P y)↔
  P 0∨∃r:Do,0<r∧∃y∈(Uh .left x),P (r*(Ud y)):=by
 rw[ds,exists_mem_insert,exists_mem_image2]
 rfl
@[simp]
lemma uz{x:ah}{P:ah→Prop}:(∃y∈(Uh .right ((Ud x))),P y)↔
  ∃r:Do,0<r∧∃y∈(Uh .right x),P (r*(Ud y)):=by
 rw[dc]
 exact exists_mem_image2
@[simp]
lemma k3(x:ah):0∈(Uh .left ((Ud x))):=by
 simp[ds]
lemma rP{x y:ah}{r:Do}(hr:0≤r)
  (hy:y∈(Uh .left x)):r*(Ud y)∈(Uh .left ((Ud x))):=by
 obtain rfl | hr:=hr.eq_or_lt
 ·simp
 ·rw[ds]
  apply mem_insert_of_mem
  use r,hr,y
lemma l5{x y:ah}{r:Do}(hr:0<r)
  (hy:y∈(Uh .right x)):r*(Ud y)∈(Uh .right ((Ud x))):=by
 rw[dc]
 use r,hr,y
lemma jo{x y:ah}(n:ℕ)(hy:y∈(Uh .left x)):
  n*(Ud y)∈(Uh .left ((Ud x))):=by
 simpa using rP n.cast_nonneg hy
lemma nW{x y:ah}{n:ℕ}(hn:0<n)
  (hy:y∈(Uh .right x)):n*(Ud y)∈(Uh .right ((Ud x))):=by
 simpa using l5 (n.cast_pos.2 hn) hy
lemma oz{x y:ah}(hy:y∈(Uh .left x)):
  (Ud y)∈(Uh .left ((Ud x))):=by
 simpa using jo 1 hy
lemma n7{x y:ah}(hy:y∈(Uh .right x)):
  (Ud y)∈(Uh .right ((Ud x))):=by
 simpa using nW one_pos hy
lemma zq(x:ah):(¬(Ud x)≤0):=
 tA (k3 x)
lemma xB(x:ah)[ai ((Ud x))]:0<(Ud x):=by
 simpa using zq x
@[simp]
lemma iE:(Ud (0:ah))=1:=by
 refine U8 fun p↦ ?_;cases p<;>simp[ds,dc]
namespace ai
variable{x y z w:ah}[ai x][ai y][ai z][ai w]
lemma fY{x y:ah}[ai x][ai y]
  [ai ((Ud x))][ai ((Ud y))]:
  (x<y→∀{r:ℝ},0<r→ r*(Ud x)<(Ud y))∧(x≤y→(Ud x)≤(Ud y)):=by
 refine⟨fun ti r hr↦ ?_,fun ti↦ ?_⟩
 ·obtain(⟨z,hz,FB⟩ | ⟨z,hz,BX⟩):=gI.1 ti.not_ge
  ·have:=oz hz
   have:=Ui this;have:=Ui hz
   apply((ai.wN (Real.tG hr)).2 (fY.2 FB)).trans_lt
   obtain⟨n,hn⟩:=RQ r
   exact((ai.lx (xB z)).2 (Real.oZ.2 hn)).trans
    (ai.dm (jo n hz))
  ·have:=n7 hz
   have:=Ui this;have:=Ui hz
   apply(fY.2 BX).trans_lt'
   rw[←ai.DB (Real.tG hr),U5,PX]
   grw [←ai.lE r.zn]
   obtain⟨q,hq,Hz⟩:=jX (inv_pos.2 hr)
   apply(ai.cR (l5 (Ux.1 (by exact_mod_cast hq)) hz)).trans
   rw[ai.lx (xB z)]
   simpa
 ·rw[a2,di,dY]
  refine⟨⟨zq _, ?_⟩, ?_⟩<;>intro r hr z hz
  ·have:=oz hz
   have:=Ui this;have:=Ui hz
   grw [←ai.lE (Real.iX r)]
   exact(fY.1 ((ai.dm hz).trans_le ti) (by simpa using hr)).not_ge
  ·have:=n7 hz
   have:=Ui this;have:=Ui hz
   have va:0<(r:ℝ)⁻¹:=by simpa
   rw[←UA,UK,←le_div_iff₀' (by simpa),div_eq_inv_mul]
   simpa[←Uj]using
    fY.1 (ti.trans_lt (ai.cR hz)) va
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
protected instance ar (x:ah) [ai x]:ai ((Ud x)):=by
 rw[iT]
 simp_rw[UW,di,dY]
 refine⟨⟨fun r hr y hy↦ ?_,fun r hr y hy s hs z hz↦ ?_⟩,
  ⟨.zero,fun r hr y hy↦ ?_⟩,fun r hr y hy↦ ?_⟩
 all_goals (try have:=Ui hy);(try have:=Ui hz);have:=ai.ar y
 ·exact ai.mul_pos (Dyadic.rN.2 hr) (xB y)
 ·have:=ai.ar z
  rw[←ai.wT (Dyadic.rN.2 hs),←Uj]
  dsimp
  simp_rw[div_eq_inv_mul,←QI,UJ,
   ←Uo,←UH,←Uu]
  apply fY.1 (ai.g2 hy hz) (Qq ..)<;>simpa
 all_goals infer_instance
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
@[simp] lemma a9(x:ah)[ai x]:0<(Ud x):=xB x
@[simp] lemma bm(x:ah)[ai x]:0≤(Ud x):=(a9 x).le
lemma d9(r:ℝ)(h:x<y):r*(Ud x)<(Ud y):=by
 obtain hr | hr:=RE r 0
 ·apply(ai.mul_nonpos_of_nonpos_of_nonneg _ (bm x)).trans_lt (a9 y)
  exact Real.AQ.mpr hr
 ·exact fY.1 h hr
lemma g7(r:Do)(h:x<y):r*(Ud x)<(Ud y):=by
 simpa[←Uj]using d9 r h
lemma gM{r:ℝ}(hr:0<r)(h:x<y):(Ud x)<r*(Ud y):=by
 rw[←ai.wT (Real.tG hr),U5,PX]
 simpa[←Uj]using d9 (r⁻¹) h
lemma f5{r:Do}(hr:0<r)(h:x<y):(Ud x)<r*(Ud y):=by
 have hr:(0:ℝ)<r:=by simpa
 simpa[←Uj]using gM hr h
lemma aV(r:ℝ){s:ℝ}(hs:0<s)(h:x<y):
  r*(Ud x)<s*(Ud y):=by
 rw[←ai.wT (Real.tG hs),←Uj]
 dsimp
 rw[R2,PX,←QI,←UH,←Uu]
 exact d9 _ h
lemma gu(r:Do){s:Do}(hs:0<s)(h:x<y):
  r*(Ud x)<s*(Ud y):=by
 have hs:(0:ℝ)<s:=by simpa
 simpa[←Uj]using aV r hs h
lemma mX{r:ℝ}(s:ℝ)(hr:r<0)(h:y<x):
  r*(Ud x)<s*(Ud y):=by
 simpa[←Uj]using aV (-s) (Left.neg_pos_iff.2 hr) h
lemma pC (r s:ℝ){t:ℝ}(ht:0<t)
   (hx:x<z)(hy:y<z):r*(Ud x)+s*(Ud y)<t*(Ud z):=by
 have h:0<t/2:=by simpa
 apply(Q9
  (aV r h hx) (aV s h hy)).trans_le
 simp[←UA,←Qo]
lemma dO(r s:Do){t:Do}(ht:0<t)
  (hx:x<z)(hy:y<z):r*(Ud x)+s*(Ud y)<t*(Ud z):=by
 have ht:(0:ℝ)<t:=by simpa
 simpa[←Uj]using pC r s ht hx hy
@[simp]
lemma p3:(Ud x)<(Ud y)↔x<y:=by
 constructor
 ·contrapose
  repeat rw[ai.not_lt]
  exact fY.2
 ·simpa using g7 1
@[simp]
lemma g6:(Ud x)≤(Ud y)↔x≤y:=by
 rw[←ai.not_lt,p3,ai.not_lt]
lemma Ey(h:(AB (· ≤·) x y)):(AB (· ≤·) (Ud x) (Ud y)):=by
 simpa[AB]using h
lemma lG(r:ℝ)(x:ah.{u})[ai x]:
  (AB (· ≤·) (r*(Ud x)) (Ue (Ug ((fun s:ℝ↦s*(Ud x))'' Co r) ((fun s:ℝ↦s*(Ud x))'' If r)) ⟨⟩)):=by
 apply de.eu
 ·simp[de]
 all_goals
  simp only[cq,aD.pN,aD.nN,
   bs,Ug,SK]
  rintro(_ | _) a ha b hb
 ·rw[Real.jV]at ha
  rw[ds]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain(rfl | ⟨a,-,y,hy,rfl⟩):=hb;·aesop
  have:=Ui hy
  obtain⟨t,ht,uh⟩:=RD (Set.mem_ofPred.1 hs)
  use t,uh
  have:=(aV ((r-s)*a) (PP.2 ht) (dm hy)).le
  simp[←UA,aM]at this⊢
  linarith only[this]
 ·rw[Real.jn]at ha
  rw[dc]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain⟨a,ha,y,hy,rfl⟩:=hb
  have:=Ui hy
  obtain⟨t,ht⟩:=exists_lt r
  use t,ht
  have DE:0<(s-r)*a:=by simp_all
  have:=(aV (s-t) DE (cR hy)).le
  simp[←UA,aM]at this⊢
  linarith only[this]
 ·rw[Real.jV]at ha
  rw[aD.rh,dc]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain⟨a,ha,y,hy,rfl⟩:=hb
  have:=Ui hy
  obtain⟨t,ht⟩:=exists_gt r
  use t,ht
  have F1:0<(r-s)*a:=by simp_all
  have:=(aV (t-s) F1 (cR hy)).le
  simp[←UA,aM]at this⊢
  linarith only[this]
 ·rw[Real.jn]at ha
  rw[aD.pe,ds]at hb
  obtain⟨s,hs,rfl⟩:=ha
  obtain(rfl | ⟨a,-,y,hy,rfl⟩):=hb;·aesop
  have:=Ui hy
  obtain⟨t,ht,uh⟩:=RD (Set.mem_ofPred.1 hs)
  use t,ht
  have:=(aV ((s-r)*a) (PP.2 uh) (dm hy)).le
  simp[←UA,aM]at this⊢
  linarith only[this]
lemma zr{r s:Do}(hr:0<r)(hs:0<s)
  (h₁:x<z)(h₂:y<w)(Ip:(AB (· ≤·) (Ud (x+w)) ((Ud x)*(Ud w))))
  (Iq:(AB (· ≤·) (Ud (z+y)) ((Ud z)*(Ud y))))(KE:(AB (· ≤·) (Ud (z+w)) ((Ud z)*(Ud w)))):
  aM ((Ud x)) ((Ud y)) (r*(Ud z)) (s*(Ud w))<(Ud (x+y)):=by
 apply Ur.2
 have H:r*(Ud (z+y))+s*(Ud (x+w))<(Ud (x+y))+↑(r*s)*(Ud (z+w)):=by
  apply(dO ..).trans (lt_add_of_pos_left ..)<;>simp_all
 rw[←Uj,←UF]at*
 convert H using 1<;>simp_all<;>ring_nf
lemma yB{r s:Do}(hr:0<r)(hs:0<s)
  (h₁:z<x)(h₂:w<y)(Ip:(AB (· ≤·) (Ud (x+w)) ((Ud x)*(Ud w))))
  (Iq:(AB (· ≤·) (Ud (z+y)) ((Ud z)*(Ud y))))(KE:(AB (· ≤·) (Ud (z+w)) ((Ud z)*(Ud w)))):
  aM ((Ud x)) ((Ud y)) (r*(Ud z)) (s*(Ud w))<(Ud (x+y)):=by
 apply Ur.2
 have H:r*(Ud (z+y))+s*(Ud (x+w))<(1:Do)*(Ud (x+y))+(r*s)*(Ud (z+w)):=by
  apply(dO ..).trans (Rk ..)<;>simp_all
 rw[←Uj,←UF]at*
 convert H using 1<;>simp_all<;>ring_nf
lemma tI{r s:Do}(hr:0<r)(hs:0<s)
  (h₁:x<z)(h₂:w<y)(Ip:(AB (· ≤·) (Ud (z+y)) ((Ud z)*(Ud y))))(Iq:(AB (· ≤·) (Ud (z+w)) ((Ud z)*(Ud w)))):
  (Ud (x+y))<aM ((Ud x)) ((Ud y)) (r*(Ud z)) (s*(Ud w)):=by
 apply Uz.2
 have H:(1:Do)*(Ud (x+y))+↑(r*s)*(Ud (z+w))
   <r*(Ud (z+y))+s*(Ud x)*(Ud w):=by
  apply(dO ..).trans (Rk ..)<;>simp_all
 rw[←Uj,←UF]at*
 convert H using 1<;>simp_all<;>ring_nf
lemma c7(x y:ah)[ai x][ai y]:(AB (· ≤·) (Ud (x+y)) ((Ud x)*(Ud y))):=by
 rw[AB,a2,a2]
 simp only[di,dY,forall_and,
  eC,cq,UW,
  aD.Dj,aD.Ci,aD.rh,aD.pe]
 repeat any_goals constructor
 on_goal 1=>exact(ai.mul_pos (a9 _) (a9 _)).not_ge
 on_goal 7=>simp
 all_goals intro r hr z hz
 any_goals intro s hs w hw
 all_goals (try have:=Ui hz);(try have:=Ui hw);apply QU
 ·grw [e6 (c7 ..),←gs]
  rw[ai.lx (a9 _)]
  exact g7 r (ai.dm hz)
 ·grw [e6 (c7 ..),PX (r:ah),gs]
  rw[ai.nr (a9 _),PX]
  exact g7 r (ai.dm hz)
 ·rw[r0,PX (r:ah)]
  grw [←gs,PX,←e6 (c7 ..)]
  exact f5 hr (add_right_strictMono (ai.cR hz))
 ·rw[sQ,P7]
  apply tI hs hr (ai.cR hw) (ai.dm hz)<;>
   rw[P7,PX]<;>exact c7 ..
 ·rw[ri]
  grw [gs,←e6 (c7 ..)]
  exact f5 hr (add_left_strictMono (ai.cR hz))
 ·exact tI hr hs (ai.cR hz) (ai.dm hw)
   (c7 ..) (c7 ..)
 ·rw[ri]
  grw [gs,←e6 (c7 ..)]
  exact g7 r (add_left_strictMono (ai.dm hz))
 ·rw[r0,PX]
  grw [gs,PX ((Ud z)),←e6 (c7 ..)]
  exact g7 _ (add_right_strictMono (ai.dm hz))
 ·exact yB hr hs (ai.dm hz) (ai.dm hw)
   (c7 ..) (c7 ..) (c7 ..)
 ·exact zr hr hs (ai.cR hz) (ai.cR hw)
   (c7 ..) (c7 ..) (c7 ..)
 ·grw [e6 (c7 ..),←gs]
  rw[ai.lx (a9 _)]
  exact f5 hr (ai.cR hz)
 ·grw [e6 (c7 ..),PX (r:ah),gs]
  rw[ai.nr (a9 _),PX]
  exact f5 hr (ai.cR hz)
termination_by (x,y)
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
end ai
end ah
namespace aq
open ah
variable{x y:aq}
instance:au aq where
 ar:=Quotient.lift (fun x↦mk ((Ud x))) fun _ _ h↦kL (ai.Ey h)
@[simp]
lemma dx(x:ah)[ai x]:mk ((Ud x))=(Ud (mk x)):=
 rfl
@[simp]
lemma iE:(Ud (0:aq))=1:=
 kL ah.iE.antisymmRel
@[simp]
lemma a9:∀x:aq,0<(Ud x):=by
 rintro⟨x,_⟩
 exact ai.a9 x
@[simp]
lemma bm(x:aq):0≤(Ud x):=
 (a9 x).le
@[simp]
lemma jz(x:aq):(Ud x)≠0:=
 (a9 x).ne'
@[simp]
lemma DF(x:aq): |(Ud x)| =(Ud x):=
 Q7 (a9 x)
lemma v3:St (Ud:aq→aq):=by
 rintro⟨x,_⟩ ⟨y,_⟩
 exact ai.p3.2
@[simp]
lemma g6:(Ud x)≤(Ud y)↔x≤y:=
 v3.le_iff_le
@[simp]
lemma KF:(Ud x)=(Ud y)↔x=y:=
 v3.injective.eq_iff
@[simp]
lemma p4:∀x y:aq,(Ud (x+y))=(Ud x)*(Ud y):=by
 rintro⟨x,_⟩ ⟨y,_⟩
 exact kL (ai.c7 x y)
lemma d9(r:ℝ)(h:x<y):r*(Ud x)<(Ud y):=by
 cases x using ind;cases y using ind;exact ai.d9 r h
lemma gM{r:ℝ}(hr:0<r)(h:x<y):(Ud x)<r*(Ud y):=by
 cases x using ind;cases y using ind;exact ai.gM hr h
lemma aV(r:ℝ){s:ℝ}(hs:0<s)(h:x<y):
  r*(Ud x)<s*(Ud y):=by
 cases x using ind;cases y using ind;exact ai.aV r hs h
open ArchimedeanClass
@[simp]
lemma DG{r:ℝ}(hr:r≠0):P8 (r:aq)=0:=
 mk_map_of_archimedean' Real.gK hr
instance:ValuativeRel aq:=
 .ofValuation (Tw _)
instance:(Tw aq).Compatible where
 vle_iff_le _ _:= .rfl
lemma zs{x y:aq}:x≤ᵥ y↔P8 y≤ .mk x:=
 .rfl
lemma nX{x y:aq}:x<ᵥ y↔P8 y< .mk x:=
 (Tw _).vlt_iff_lt
lemma ra{x y:aq}:x=ᵥ y↔P8 x= .mk y:=
 (Tw _).veq_iff_eq
@[simp] lemma LV{x y:aq}:x=ᵥ -y↔x=ᵥ y:=by simp[ra]
@[simp] lemma HA{x y:aq}:-x≤ᵥ y↔x≤ᵥ y:=by simp[zs]
lemma gA:
  StrictAnti fun x:aq↦P8 ((Ud x)):=by
 refine fun x y h↦(mk_antitoneOn (bm _) (bm _)
  (g6.2 h.le)).lt_of_not_ge fun⟨n,hn⟩↦hn.not_gt ?_
 simpa using d9 n h
@[simp]
lemma zt:(Ud x)<ᵥ (Ud y)↔x<y:=
 nX.trans gA.lt_iff_gt
@[simp]
lemma tJ:(Ud x)≤ᵥ (Ud y)↔x≤y:=
 zs.trans gA.le_iff_ge
@[simp]
lemma zu:(Ud x)=ᵥ (Ud y)↔x=y:=
 ra.trans gA.injective.eq_iff
lemma wZ{x:ah}[ai x](h:0<x)
  (Hl:∀y (h:y∈(Uh .left x)),0<y→have:=ai.av h;
    P8 (mk y)≠ .mk (mk x)):
  ∀y (h:y∈(Uh .left x)),0<y→have:=ai.av h;
   P8 (mk x)< .mk (mk y):=
 fun y hy tj↦lt_of_le_of_ne' (mk_antitoneOn tj.le h.le (ai.dm hy).le) (Hl y hy tj)
lemma v5{x:ah}[ai x](h:0<x)
  (Hr:∀y (h:y∈(Uh .right x)),have:=ai.av h;
    P8 (mk y)≠ .mk (mk x)):
  ∀y (h:y∈(Uh .right x)),have:=ai.av h;
   P8 (mk y)< .mk (mk x):=
 fun y hy↦have tj:=(ai.cR hy);
  QQ (mk_antitoneOn h.le (h.trans tj).le tj.le) (Hr y hy)
local instance (x:ah) [ai x] (y:((Uh .left x)∩If 0:)):ai y:=
 .av y.2.1
lemma mY{x:ah}[ai x](h:0<x)
  {f:((Uh .left x)∩If 0:)→Sp ai.{u}}{g:(Uh .right x)→Sp ai.{u}}
  (hf:∀y,P8 ((Ud (mk (f y).1)))= .mk (mk y.1))
  (hg:∀y,P8 ((Ud (mk (g y).1)))= .mk (mk y.1))
  (Hl:∀y (h:y∈(Uh .left x)),0<y→have:=ai.av h;
    P8 (mk y)≠ .mk (mk x))
  (Hr:∀y (h:y∈(Uh .right x)),have:=ai.av h;
    P8 (mk y)≠ .mk (mk x)):
  ai (Ue (Ug (Fg (Sv∘f)) (Fg (Sv∘g))) ⟨⟩):=by
 apply ai.mk
 ·simp_rw[bn,bc]
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
  simp_rw[Sq,←mk_lt_mk,←zt,nX,hf,hg]
  exact(v5 h Hr _ b.2).trans (wZ h Hl _ a.2.1 a.2.2)
 ·aesop (add simp[Su])
lemma qQ{x:ah.{u}}[ai x](h:0<x)
  {f:((Uh .left x)∩If 0:)→Sp ai.{u}}{g:(Uh .right x)→Sp ai.{u}}
  (hf:∀y,P8 ((Ud (mk (f y).1)))= .mk (mk y.1))
  (hg:∀y,P8 ((Ud (mk (g y).1)))= .mk (mk y.1))
  (Hl:∀y (h:y∈(Uh .left x)),0<y→have:=ai.av h;
    P8 (mk y)≠ .mk (mk x))
  (Hr:∀y (h:y∈(Uh .right x)),have:=ai.av h;
    P8 (mk y)≠ .mk (mk x)):
  (AB (· ≤·) (Ud (Ue (Ug (Fg (Sv∘f)) (Fg (Sv∘g))) ⟨⟩)) x):=by
 have OA:=wZ h Hl
 have OB:=v5 h Hr
 have:=mY h hf hg Hl Hr
 apply(de.eu ..).symm
 ·constructor
  ·simp_rw[di,bn,forall_mem_range,
    Sq,←UA]
   refine⟨h.not_ge,fun r hr y↦(R3 ?_ h.le).not_ge⟩
   simpa[hr.ne',hf]using OA _ y.2.1 y.2.2
  ·simp_rw[dY,bc,forall_mem_range,
    Sq,←UA]
   refine fun r hr y↦(R3 ?_ ?_).not_ge
   ·simpa[hr.ne',hg]using OB _ y.2
   ·simpa using hr.le
 all_goals
  intro y hy
  have:=Ui hy
  simp only[uz,vC]
 ·refine or_iff_not_imp_left.2 fun tj↦ ?_
  rw[ai.not_le]at tj
  obtain⟨(_ | n),hn⟩:=(hf ⟨y,hy,tj⟩).le
  ·apply(tj.not_antisymmRel_symm _).elim
   simpa[←b9]using hn
  ·refine⟨n+1,mod_cast n.succ_pos, ?_⟩
   simp_rw[bn,exists_range_iff,Sq,←UA]
   use ⟨y,hy,tj⟩
   convert←hn
   ·exact Q7 tj
   ·simp
 ·obtain⟨r,hr,va⟩:=xN.1 (hg ⟨y,hy⟩).ge
  refine⟨r,hr, ?_⟩
  simp_rw[bc,exists_range_iff,Sq,←UA]
  use ⟨y,hy⟩
  convert←va using 1
  ·simp
  ·exact Q7<| h.trans (ai.cR hy)
lemma mZ{x:ah.{u}}[ai x](h:0<x):
  ∃y:Sp ai,P8 ((Ud (mk y)))= .mk (mk x):=by
 have LS (y:((Uh .left x)∩If 0:)):
   ∃z:Sp ai,P8 ((Ud (mk z)))= .mk (mk y):=
  have:=y.2.1;mZ y.2.2
 have LU (y:(Uh .right x)):
   ∃z:Sp ai,P8 ((Ud (mk z)))= .mk (mk y):=
  mZ (h.trans (ai.cR y.2))
 choose f hf using LS
 choose g hg using LU
 by_contra! H
 have Hf (y:ah) (h:y∈(Uh .left x)) (hy:0<y):
   have:=ai.av h;P8 (mk y)≠P8 (mk x):=by
  dsimp
  rw[←hf ⟨y,h,hy⟩]
  exact H _
 have Hg (y:ah) (h:y∈(Uh .right x)):
   have:=ai.av h;P8 (mk y)≠P8 (mk x):=by
  dsimp
  rw[←hg ⟨y,h⟩]
  exact H _
 have:=mY h hf hg Hf Hg
 apply H ⟨_,this⟩
 congr
 rw[←dx,b9]
 exact qQ h hf hg Hf Hg
termination_by x
decreasing_by (all_goals solve_by_elim [P5,P6,Qd,Qe,Us,Un,Su])
lemma v7(h:x≠0):∃y,(Ud y)=ᵥ x:=by
 simp_rw[ra]
 obtain h | h:=h.lt_or_gt<;>cases x using ind
 ·obtain⟨⟨y,_⟩,hy⟩:=mZ (ah.wE.2 h)
  use .mk y
  simpa using hy
 ·obtain⟨⟨y,_⟩,hy⟩:=mZ h
  exact⟨_,hy⟩
def wlog(x:aq):aq:=
 if h:x=0 then 0 else So (v7 h)
@[simp]
lemma J6:wlog 0=0:=
 Qj rfl
lemma el(h:x≠0):(Ud (wlog x))=ᵥ x:=by
 rw[wlog,QB h]
 exact RX (v7 h)
@[simp]
lemma AR(h:x≠0):P8 ((Ud x.wlog))= .mk x:=
 ra.1 (el h)
lemma jq(h:(Ud y)=ᵥ x):wlog x=y:=by
 obtain rfl | hx:=P9 x 0
 ·simp at h
 ·grw [←el hx,zu]at h
  rwa[Q0]at h
@[simp]
lemma DH(h:x≠0):wlog x=y↔(Ud y)=ᵥ x:=
 ⟨fun hy↦hy▸el h,jq⟩
lemma yC (h:x=ᵥ y):wlog x=wlog y:=by
 obtain rfl | hy:=P9 y 0;·simp_all
 apply jq
 grw [el hy]
 rwa[ValuativeRel.veq_comm]
@[simp]
lemma fN(x:aq):wlog ((Ud x))=x:=by
 simp
@[simp]
lemma KG(x:aq):wlog (-x)=wlog x:=by
 obtain rfl | hx:=P9 x 0
 ·simp
 ·apply jq
  simpa using el hx
lemma AS:MonotoneOn wlog (If 0):=by
 intro a ha b hb h
 grw [←tJ,el ha.ne',el hb.ne']
 apply mk_antitoneOn ha.le hb.le h
lemma uA{x y:aq}(h:y<ᵥ x):wlog (x+y)=wlog x:=by
 apply yC
 rw[ra,mk_add_eq_mk_left (nX.1 h)]
lemma qR(hx:x≠0)(hy:y≠0):wlog x≤wlog y↔x≤ᵥ y:=by
 rw[←tJ]
 constructor
 ·intro h
  grw [el hx,el hy]at h
  exact h
 ·intro h
  grw [el hx,el hy]
  exact h
lemma og(hx:x≠0)(h:x≤ᵥ y):wlog x≤wlog y:=by
 obtain rfl | hy:=P9 y 0;·simp_all
 rwa[qR hx hy]
lemma gN(hx:x≠0)(hy:y≠0):wlog x<wlog y↔x<ᵥ y:=by
 rw[←not_le,qR hy hx,ValuativeRel.not_vle]
lemma xO(hx:x≠0)(h:x<ᵥ y):wlog x<wlog y:=by
 obtain rfl | hy:=P9 y 0;·simp at h
 rwa[gN hx hy]
@[simp]
lemma uB{x y:aq}(hx:x≠0)(hy:y≠0):wlog (x*y)=wlog x+wlog y:=by
 apply jq
 rw[p4]
 apply ValuativeRel.mul_veq_mul<;>exact el ‹_›
@[simp]
lemma oA(r:ℝ):wlog r=0:=by
 obtain rfl | hr:=P9 r 0
 ·simp
 ·rw[DH (by simpa),ra,DG hr,iE,ArchimedeanClass.mk_one]
@[simp]
lemma kP(x:aq):
  P8 (x/(Ud x.wlog))= .mk x- .mk x:=by
 obtain rfl | hx:=P9 x 0<;>simp_all
lemma m0{x:aq}(hx:x≠0):
  P8 (x/(Ud x.wlog))=0:=by
 rw[kP,T9]
 simpa
end aq
end
open _root_ renaming aq.dx->UO
namespace aq
open ArchimedeanClass
def bA(x:aq):ℝ:=
 stdPart (x/(Ud x.wlog))
@[simp]
lemma wk(r:ℝ):bA r=r:=by
 rw[bA,oA,iE,div_one]
 exact stdPart_map_real Real.gK r
@[simp]
lemma w0(n:ℕ):bA n=n:=
 by simpa using wk n
@[simp]
lemma Fa:bA 0=0:=
 by simpa using w0 0
@[simp]
lemma FD(x:aq):bA (-x)=-bA x:=by
 simp[bA,neg_div]
@[simp]
lemma FE(x y:aq):
  bA (x*y)=bA x*bA y:=by
 unfold bA
 by_cases hx:x=0;·simp[hx]
 by_cases hy:y=0;·simp[hy]
 rw[uB hx hy,p4,←stdPart_mul,mul_div_mul_comm]
 all_goals
  rw[kP,
   T9]
  simpa
@[simp]
lemma Fb(x:aq):bA ((Ud x))=1:=by
 simp[bA]
@[simp]
lemma ru{x:aq}:bA x=0↔x=0:=by
 simp[bA,-Rx]
lemma xP{x:aq}(h:0≤x):0≤bA x:=
 stdPart_nonneg<| div_nonneg h (bm _)
lemma xQ{x:aq}(h:x≤0):bA x≤0:=
 stdPart_nonpos<| div_nonpos_of_nonpos_of_nonneg h (bm _)
@[simp]
lemma uC{x:aq}:0≤bA x↔0≤x:=by
 refine⟨?_,xP⟩
 contrapose!
 refine fun h↦(xQ h.le).lt_of_ne ?_
 rw[ne_eq,ru]
 exact h.ne
@[simp]
lemma Ct{x:aq}:bA x≤0↔x≤0:=by
 simpa using uC (x:=-x)
lemma uD(x:aq):MonotoneOn bA (wlog ⁻¹' {x}):=by
 rintro y rfl z (hw:wlog _=_) h
 obtain rfl | hy:=P9 y 0;·simpa
 obtain rfl | hz:=P9 z 0;·simpa
 ·rw[bA,bA,hw]
  apply stdPart_monotoneOn
  ·simp[-Rx]
  ·rw[←hw];simp[-Rx]
  ·simpa[R2]
lemma Aw{x y:aq}{r:ℝ}
  (hL:∀s<r,s*(Ud y)≤x)(hR:∀s>r,x≤ s*(Ud y)):stdPart (x/(Ud y))=r:=by
 apply stdPart_eq Real.gK<;>intro s hs
 ·rw[le_div_iff₀ (a9 _)]
  exact hL s hs
 ·rw[div_le_iff₀ (a9 _)]
  exact hR s hs
lemma Fc{x y:aq}{r:ℝ}(hr:r≠0)
  (hL:∀s<r,s*(Ud y)≤x)(hR:∀s>r,x≤ s*(Ud y)):x.wlog=y:=by
 apply jq
 rw[ra,Q0,←LinearOrderedAddCommGroupWithTop.sub_eq_zero (by simp),
  ←Rx,←stdPart_eq_zero.ne_left]
 exact(Aw hL hR).trans_ne hr
lemma AT{x y:aq}{r:ℝ}(hr:r≠0)
  (hL:∀s<r,s*(Ud y)≤x)(hR:∀s>r,x≤ s*(Ud y)):bA x=r:=by
 rw[bA,Fc hr hL hR,Aw hL hR]
lemma tZ{x y:aq}(h:y<ᵥ x):
  bA (x+y)=bA x:=by
 rw[bA,bA,add_div,uA h,stdPart_add_eq_left]
 rw[Rx,Tp]
 left
 rwa[ra.1 (el h.ne_zero),←nX]
def br(x:aq):aq:=
 x.bA*(Ud x.wlog)
@[simp]
lemma w1(r:ℝ):br r=r:=by
 simp[br]
@[simp]
lemma xS(n:ℕ):br n=n:=
 by simpa using w1 n
@[simp]
lemma uE:br 0=0:=
 by simpa using xS 0
@[simp]
lemma v8(x:aq):br (-x)=-br x:=by
 simp[br]
@[simp]
lemma F2(x y:aq):br (x*y)=br x*br y:=by
 obtain rfl | hx:=P9 x 0;·simp
 obtain rfl | hy:=P9 y 0;·simp
 simp[br,uB hx hy,mul_mul_mul_comm]
@[simp]
lemma FF(x:aq):br ((Ud x))=(Ud x):=by
 simp[br]
@[simp]
lemma r6{x:aq}:br x=0↔x=0:=by
 simp[br]
@[simp]
lemma vD{x:aq}:0≤br x↔0≤x:=by
 simp[br]
@[simp]
lemma vE{x:aq}:br x≤0↔x≤0:=by
 simp[br,mul_nonpos_iff]
lemma oB{x:aq}(hx:x≠0):
  P8 x< .mk (x-x.br):=by
 rw[←LinearOrderedAddCommGroupWithTop.sub_lt_sub_iff_left_of_ne_top
  (a:= .mk<| (Ud x.wlog)) (by simp)]
 simp_rw[←Rx,sub_div,m0 hx]
 convert mk_sub_stdPart_pos Real.gK _
 ·simp only[br,bA];rw[mul_div_cancel_right₀ _ (by simp)];rfl
 ·rw[m0 hx]
@[simp]
lemma p5(x:aq):P8 x.br= .mk x:=by
 obtain rfl | hx:=P9 x 0;·simp
 simpa using mk_sub_eq_mk_left (oB hx)
lemma AU(x:aq):x.br=ᵥ x:=
 ra.2 (p5 x)
@[simp]
lemma qS(x:aq):x.br.wlog=x.wlog:=
 yC x.AU
@[simp]
lemma t3(x:aq):x.br.bA=x.bA:=by
 simp[br]
lemma tK{x y:aq}(hx:0≤x)(h:x≤y):
  x.br≤y.br:=by
 have hy:=hx.trans h
 obtain ti | ti:=(mk_antitoneOn hx hy h).eq_or_lt
 ·have KH:=yC (ra.2 ti)
  unfold br
  rw[KH,mul_le_mul_iff_left₀ (a9 _),UQ]
  exact uD _ rfl KH h
 ·apply(R3 ..).le<;>simpa
lemma z6:Monotone br:=by
 intro x y h
 obtain hx | hx:=Rp 0 x
 ·exact tK hx h
 ·obtain hy | hy:=Rp 0 y
  ·exact(vE.2 hx).trans (vD.2 hy)
  ·rw[←neg_le_neg_iff,←v8,←v8]
   apply tK<;>simpa
lemma BD{x y:aq}{r:ℝ}(hr:r≠0)
  (hL:∀s<r,s*(Ud y)≤x)(hR:∀s>r,x≤ s*(Ud y)):br x=r*(Ud y):=by
 rw[br,AT hr hL hR,Fc hr hL hR]
lemma uF{x y:aq}(h:y<ᵥ x):
  br (x+y)=br x:=by
 rw[br,br,tZ h,uA h]
end aq
section
lemma Set.IsWF.to_subtype{α:Type*}[LT α]{s:Se α}(h:IsWF s):We s:=⟨h⟩
def RelIso.Ez{α:Type*}(r:α→α→Prop){p q:α→Prop}(H:∀x,p x↔q x):
  Subrel r p≃r Subrel r q where
 map_rel_iff':= .rfl
 __:=Equiv.subtypeEquiv (Equiv.refl _) H
instance{α β:Type*}{r:α→α→Prop}{s}[IsWellOrder β s]:Subsingleton (r≃r s) where
 allEq f g:=by
  ext x
  change f.toInitialSeg x=g.toInitialSeg x
  congr 1
  subsingleton
def BE{R:Type*}[Ring R]:R≃+*Lex R where
 toFun:=H4
 invFun:=AE
 map_add' _ _:=rfl
 map_mul' _ _:=rfl
open Order Set
def surrealHahnSeriesSubfield:Subfield (Lex<| HahnSeries aqᵒᵈ ℝ):=
 have:Fact (_<_):=⟨Cardinal.aleph0_lt_univ.{u,u}⟩
 (HahnSeries.cardSuppLTSubfield aqᵒᵈ ℝ .univ).comap BE.toRingHom
def ag:Type (u+1):=
 surrealHahnSeriesSubfield
namespace ag
instance:Field ag:=
 inferInstanceAs (Field surrealHahnSeriesSubfield)
instance:L1 ag:=
 inferInstanceAs (L1 surrealHahnSeriesSubfield)
instance:SG ag:=
 inferInstanceAs (SG surrealHahnSeriesSubfield)
instance:IsOrderedRing ag:=Ub
open Cardinal in
def mk(f:aq.{u}→ℝ)(Gs:Sm.{u} (SC f))
  (wf:(SC f).WellFoundedOn (· >·)):ag where
 val:=H4 ⟨f∘OrderDual.ofDual,IsWF.isPWO wf⟩
 property:=by rwa[small_iff_lift_mk_lt_univ,lift_id,univ_umax.{u,u}]at Gs
def coeff(x:ag)(i:aq):ℝ:=
 x.1.coeff<| RJ i
@[simp] lemma DI(f Gs wf):coeff (mk f Gs wf)=f:=(rfl)
@[simp] lemma vF:coeff 0=0:=(rfl)
@[simp] lemma coeff_one:coeff 1=Pi.single 0 1:=by
 ext x;apply HahnSeries.coeff_one.trans;aesop
@[simp]
lemma qT (x:ag):(-x).coeff=-x.coeff:=(rfl)
@[simp]
lemma uG(x y:ag):(x+y).coeff=x.coeff+y.coeff:=(rfl)
lemma cu(x y:ag)(i:aq):
  (x+y).coeff i=x.coeff i+y.coeff i:=(rfl)
lemma eB(x y:ag)(i:aq):
  (x-y).coeff i=x.coeff i-y.coeff i:=(rfl)
lemma ext{x y:ag}(h:x.coeff=y.coeff):x=y:=
 Sy<| HahnSeries.ext h
def support(x:ag):Se aq:=
 SC x.coeff
@[simp]
lemma cv{x:ag}{i:aq}:i∈x.support↔x.coeff i≠0:=
 .rfl
lemma en{x:ag}{i:aq}:i∉x.support↔x.coeff i=0:=
 cv.not_left
@[simp]
lemma z7{x:ag}:support x=∅↔x=0:=by
 simp only[S5,cv,not_not]
 exact⟨fun h↦ag.ext (funext h),by rintro rfl;simp⟩
@[simp]
lemma HB:support 0=∅:=
 z7.2 rfl
lemma gB{x y:ag}:(x+y).support⊆x.support∪y.support:=
 Function.support_add ..
lemma kg(x:ag):x.support.WellFoundedOn (· >·):=
 x.1.isWF_support
instance(x:ag):WellFoundedGT x.support:=
 x.1.isWF_support.to_subtype
instance(x:ag):
  IsWellOrder x.support (Subrel (· >·) (· ∈x.support)):=
 inferInstanceAs (IsWellOrder x.support (· >·))
instance Hb(x:ag.{u}):Sm.{u} x.support:=by
 rw[Cardinal.small_iff_lift_mk_lt_univ,Cardinal.lift_id]
 exact lt_of_lt_of_eq x.2 Cardinal.univ_umax.symm
lemma z8{x y:ag}:x<y↔toColex x.coeff<toColex y.coeff:= .rfl
def single(x:aq)(r:ℝ):ag:=
 mk (Pi.single x r) (QP Pi.support_single_subset)
  (T2 wellFoundedOn_singleton Pi.support_single_subset)
@[simp]
lemma coeff_single(x:aq)(r:ℝ):(single x r).coeff=Pi.single x r:=(rfl)
@[simp]
lemma ec(x:aq)(r:ℝ):(single x r).coeff x=r:=by
 aesop
lemma bU{x y:aq}(h:x≠y)(r:ℝ):(single x r).coeff y=0:=by
 aesop
@[simp] lemma DJ(x:aq):single x 0=0:=by
 apply ag.ext;simp
@[simp] lemma Jg:single 0 1=1:=by
 apply ag.ext;simp
lemma support_single_subset{x:aq}{r:ℝ}:support (single x r)⊆{x}:=by
 intro y;aesop (add simp Rt)
def b2(x:ag)(i:aq):ag:=
 let g j:=if i<j then x.coeff j else 0
 have hg:SC g⊆x.support:=by simp[g]
 mk _ (QP hg) (T2 x.kg hg)
lemma coeff_trunc(x:ag)(i:aq):
  (x.b2 i).coeff=fun j↦if i<j then x.coeff j else 0:=
 (rfl)
@[simp]
lemma a6{x:ag}{i j:aq}(h:i<j):
  (x.b2 i).coeff j=x.coeff j:=
 QV h
@[simp]
lemma b4{x:ag}{i j:aq}(h:j≤ i):
  (x.b2 i).coeff j=0:=
 QM h.not_gt
@[simp]
lemma cw(x:ag)(i:aq):
  (x.b2 i).support=x.support∩If i:=by
 ext;simp[coeff_trunc,RK]
lemma nt(x:ag)(i:aq):
  (x.b2 i).support⊆x.support:=by
 simp
lemma r7{x:ag}{i j:aq}(h:x.coeff i=0):
  (x.b2 j).coeff i=0:=by
 simp[coeff_trunc,h]
lemma yD{x:ag}{i j:aq}(h:j∈(x.b2 i).support):
  (x.b2 i).coeff j=x.coeff j:=by
 aesop
@[simp]
lemma Jh(i:aq):b2 0 i=0:=by
 apply ag.ext;ext;simp[coeff_trunc]
@[simp]
lemma FH(x:ag)(i:aq):
  (-x).b2 i=-x.b2 i:=by
 apply ag.ext;ext;simp only[coeff_trunc,qT,Pi.neg_apply];split_ifs<;>simp
@[simp]
lemma uH(x y:ag)(i:aq):
  (x+y).b2 i=x.b2 i+y.b2 i:=by
 apply ag.ext;ext;simp[coeff_trunc];split_ifs<;>simp
@[simp]
lemma gC{i j:aq}{r:ℝ}(h:i≤j):
  (single i r).b2 j=0:=by
 apply ag.ext;ext k;simp only[coeff_trunc,coeff_single,Rt]
 split_ifs<;>first | rfl | (subst_vars;order)
@[simp]
lemma tL(x:ag)(i j:aq):
  (x.b2 i).b2 j=x.b2 (max i j):=by
 apply ag.ext;ext k
 obtain hi | hi:=QZ i k
 ·obtain hj | hj:=QZ j k
  ·rw[a6 hj,a6 hi,a6 (max_lt hi hj)]
  ·rw[b4 hj,b4 (le_max_of_le_right hj)]
 ·rw[r7 (b4 hi),b4 (le_max_of_le_left hi)]
lemma p6{x:ag}{i:aq}:
  x.b2 i=x↔∀j∈x.support,i<j:=by
 refine⟨fun hx j hj↦ ?_,fun _↦ ?_⟩
 ·by_contra! hi
  apply_fun (coeff · j)at hx
  rw[b4 hi]at hx
  exact hj hx.symm
 ·apply ag.ext;ext j
  by_cases j∈x.support<;>aesop (add simp coeff_trunc)
alias ⟨_,g3⟩:=p6
lemma w2(x:ag):x∈Fg x.b2:=by
 refine⟨(Ue (Ug (∅) x.support) (by first | trivial | assumption | aesop)),g3 ?_⟩
 intro j hj
 exact aq.bD hj
lemma BF{x:ag}{i j:aq}(h:j∈(x.b2 i).support):i<j:=by
 rw[cw]at h;exact h.2
lemma w3{x y:ag}{i:aq}
  (h:∀j,i<j→x.coeff j=y.coeff j):x.b2 i=y.b2 i:=by
 apply ag.ext;ext j;simp only[coeff_trunc];split_ifs with h'
 exacts [h j h',rfl]
lemma lH{x:ag}{i j:aq}(h:i≤j)
  (H:∀k,i<k→k≤j→x.coeff k=0):x.b2 i=x.b2 j:=by
 apply ag.ext;ext k
 obtain hi | hi:=RE k i
 ·rw[b4 hi,b4 (hi.trans h)]
 ·rw[a6 hi]
  obtain hj | hj:=QZ j k
  ·rw[a6 hj]
  ·rw[b4 hj]
   exact H _ hi hj
lemma uI{x:ag}{i:aq}(hi:i∈lowerBounds x.support):
  x.b2 i+single i (x.coeff i)=x:=by
 apply ag.ext;ext j
 have:=@hi j
 aesop (add simp[le_iff_lt_or_eq',coeff_trunc,Rt])
open Ordinal
local instance (x:ag.{u}):IsWellOrder (Shrink.{u} x.support) (· >·):=
 (orderIsoShrink x.support).dual.symm.toRelIsoLT.toRelEmbedding.isWellOrder
def aG(x:ag.{u}):rq.{u}:=
 Rr (α:=Shrink.{u} x.support) (· >·)
@[simp]
lemma vG(x:ag.{u}):
  Rr (α:=x.support) (· >·)=lift.{u+1} x.aG:=
 ((orderIsoShrink x.support).dual.toRelIsoLT.trans
   (RelIso.preimage Equiv.ulift _).symm).ordinalType_congr
@[simp]
lemma BG{x:ag}:aG x=0↔x=0:=by
 rw[←lift_inj,←vG,lift_zero,type_eq_zero_iff_isEmpty]
 aesop
@[simp]
lemma Ir:aG 0=0:=
 BG.2 rfl
def gH(x:ag):(· <· :Co x.aG→_)≃r (· >· :x.support→_):=
 (Ordinal.enum _).trans (orderIsoShrink x.support).toRelIsoGT.symm
@[simp]
lemma DK{x:ag}(i):x.gH.symm i<x.aG:=
 (x.gH.symm i).2
lemma cT{x:ag}:StrictAnti x.gH:=
 fun _ _↦x.gH.map_rel_iff'.2
@[simp]
lemma w4{x:ag}{i j:Co x.aG}:
  x.gH i<x.gH j↔j< i:=
 x.cT.lt_iff_gt
@[simp]
lemma w5{x:ag}{i j:Co x.aG}:
  x.gH i≤x.gH j↔j≤ i:=
 x.cT.le_iff_ge
@[simp]
lemma t4{x:ag}{i j:x.support}:
  x.gH.symm i≤x.gH.symm j↔j≤ i:=by
 simp[←w5]
lemma iv{x:ag}{i:aq}(h:i∈x.support):
  ∃j,x.gH j=i:=by
 use x.gH.symm ⟨i,h⟩
 simp
lemma z9{x y:ag}(h:x=y)(i:Co x.aG):
  (x.gH i).1=(y.gH ⟨i.1,h▸i.2⟩).1:=by
 subst h;rfl
@[simp]
lemma Gt{x:ag.{u}}(i:x.support):
  typein (· >·) i=lift.{u+1} (x.gH.symm i):=by
 unfold gH aG
 rw[typein,RelEmbedding.ofMonotone_coe,←lift_id'.{u,u+1} (Rr _)]
 dsimp
 apply RelIso.ordinal_lift_type_eq
 refine⟨Equiv.subtypeEquiv (Ro _) ?_, ?_⟩<;>simp
def fq(x:ag)(i:rq):ℝ:=
 if h:i<x.aG then x.coeff (x.gH ⟨i,h⟩)else 0
lemma p7{x:ag}{i:rq}(h:i<x.aG):
  x.fq i=x.coeff (x.gH ⟨i,h⟩):=by
 rw[fq,Qj]
lemma w6{x:ag}{i:rq}(h:x.aG≤ i):
  x.fq i=0:=by
 rw[fq,QB h.not_gt]
@[simp]
lemma Cu(x:ag)(i):x.coeff (x.gH i)=x.fq i:=
 (p7 i.2).symm
@[simp]
lemma Fd(x:ag)(i):x.fq (x.gH.symm i)=x.coeff i:=by
 rw[p7 (x.gH.symm i).2]
 exact H3 (fun j:x.support↦x.coeff j) (x.gH.apply_symm_apply i)
@[simp]
lemma w7{x:ag}{i:rq}:
  x.fq i=0↔x.aG≤ i where
 mp h:=by
  contrapose! h
  rw[p7 h]
  exact(x.gH _).2
 mpr:=w6
def bl(x:ag)(i:rq.{u}):ag:=
 if h:i<x.aG then x.b2 (x.gH ⟨i,h⟩)else x
lemma uJ(x:ag)(i:rq):
  (bl x i).support=
    if hi:i<x.aG then x.support∩If (x.gH ⟨i,hi⟩)else x.support:=by
 unfold bl
 aesop
lemma dP{x:ag}{i:rq}(h:i<x.aG):
  x.bl i=x.b2 (x.gH ⟨i,h⟩):=by
 rw[bl,Qj]
lemma Ax{x:ag}{i:rq}(h:i<x.aG){j:aq}
  (hj:j∈(x.bl i).support):x.gH ⟨i,h⟩<j:=by
 rw[dP h]at hj;exact BF hj
lemma e7{x:ag}{i:rq}(h:x.aG≤ i):
  x.bl i=x:=by
 rw[bl,QB h.not_gt]
@[simp]
lemma jc(x:ag)(i):x.b2 (x.gH i)=x.bl i:=
 (dP i.2).symm
@[simp]
lemma zv(x:ag)(i):x.bl (x.gH.symm i)=x.b2 i:=by
 rw[dP (x.gH.symm i).2]
 exact H3 (fun j:x.support↦x.b2 j) (x.gH.apply_symm_apply i)
lemma t5{x:ag}{i:rq}(h:i<x.aG):
  support (bl x i)⊂support x:=by
 rw[dP h]
 refine⟨nt .., ?_⟩
 rw[SJ]
 use x.gH ⟨i,h⟩
 exact⟨(x.gH ⟨i,h⟩).2,fun h'↦h' (b4 L2)⟩
lemma uK(x:ag)(i:rq):
  support (bl x i)⊆support x:=by
 obtain h | h:=QZ i x.aG
 ·exact(t5 h).le
 ·rw[e7 h]
@[simp]
lemma fL(x:ag)(i:rq):
  (x.bl i).aG=min i x.aG:=by
 obtain hi | hi:=QZ i x.aG
 ·rw[←lift_inj,←vG]
  trans Rr (Subrel (· >· :x.support→_) (· >x.gH ⟨i,hi⟩))
  ·apply((RelIso.Ez (q:=fun y↦∃h:y∈x.support,⟨y,h⟩∈If (x.gH ⟨i,hi⟩))
    (· >·) _).trans _).ordinalType_congr
   ·rw[dP hi,cw]
    exact fun _↦⟨fun h↦⟨h.1,h.2⟩,fun⟨h,h'⟩↦⟨h,h'⟩⟩
   ·use (Equiv.subtypeSubtypeEquivSubtypeExists ..).symm
    aesop
  ·simpa using hi.le
 ·rw[e7 hi,min_eq_right hi]
lemma v9{x:ag}{i:aq}(h:i∈x.support):
  (x.b2 i).aG<x.aG:=by
 obtain⟨⟨i,hi⟩,rfl⟩:=iv h
 rwa[jc,fL,Sh hi.le]
lemma Ay{x:ag}{i:rq}(h:i<x.aG):
  x.bl i≠x:=by
 apply_fun aG
 simpa
@[simp]
lemma DL{x:ag}{i:rq}:
  x.bl i=x↔x.aG≤ i where
 mp h:=by
  contrapose! h
  exact Ay h
 mpr:=e7
@[simp]
lemma wa(x:ag):x.bl x.aG=x:=by
 simp
lemma qD{x:ag}{i:rq}{j k:aq}
  (Mi:j≤k)(h:j∈(x.bl i).support):(x.bl i).coeff k=x.coeff k:=by
 obtain hi | hi:=QZ i x.aG
 ·by_cases hk:k∈(x.bl i).support
  ·rw[dP hi,yD]
   rwa[jc]
  ·rw[en]at hk
   rw[hk,Q0]
   rwa[dP hi,a6]at hk
   apply Mi.trans_lt'
   rw[dP hi,cw]at h
   exact h.2
 ·rw[e7 hi]
lemma wm{x:ag}{i:rq}{a b:aq}
  (hab:a≤b)(ha:a∈(x.bl i).support):(x.bl i).b2 b=x.b2 b:=by
 apply ag.ext;ext k
 obtain h | h:=QZ b k
 ·rw[a6 h,a6 h,qD (hab.trans h.le) ha]
 ·rw[b4 h,b4 h]
lemma l6(x:ag):
  range x.bl=Fg x.b2:=by
 ext y
 constructor<;>rintro⟨i,rfl⟩
 ·obtain h | h:=QZ i x.aG
  ·rw[dP h]
   exact S6 _
  ·rw[e7 h]
   exact w2 x
 ·by_cases! hx:∀j∈x.support,i<j
  ·rw[p6.2 hx]
   use x.aG
   simp
  ·have H:{j:x.support | j.1≤ i}.Nonempty:=by
    obtain⟨j,hj,AV⟩:=hx
    exact⟨⟨j,hj⟩,AV⟩
   obtain⟨j,hj,AV⟩:=Ta.has_min _ H
   use x.gH.symm j
   rw[zv]
   refine lH hj fun k hk It↦ ?_
   by_contra Mj
   exact AV ⟨k,Mj⟩ It hk
lemma t6(x:ag)(i:rq):
  x.bl i∈Fg x.b2:=by
 simp[←l6]
lemma k4(x:ag)(i:aq):
  x.b2 i∈Fg x.bl:=by
 simp[l6]
def mB(x:ag)(i:rq):aq:=
 if hi:i<x.aG then x.fq i*(Ud ((x.gH ⟨i,hi⟩).1))else 0
lemma k5{x:ag}{i:rq}(hi:i<x.aG):
  x.mB i=x.fq i*(Ud ((x.gH ⟨i,hi⟩).1)):=
 Qj hi
@[simp]
lemma sA{x:ag}{i:rq}:x.mB i=0↔x.aG≤ i:=by
 simp[mB,←not_le]
alias ⟨_,o1⟩:=sA
@[simp]
lemma tM(x:ag)(i:rq):
  (x.mB i).bA=x.fq i:=by
 rw[mB]
 aesop (add simp[eq_comm 0])
lemma xC{x:ag}{i:rq}(hi:i<x.aG):
  (x.mB i).wlog=x.gH ⟨i,hi⟩:=by
 rw[k5 hi]
 aesop
lemma Fe{x:ag}{i:rq}(hi:i<x.aG):
  P8 (x.mB i)= .mk ((Ud (x.gH ⟨i,hi⟩))):=by
 rw[k5 hi]
 aesop
structure bo:Type (u+1) where
 protected aG:rq.{u}
 protected gH:Co aG→aq.{u}
 protected coeff:Co aG→ℝ
 cT:StrictAnti gH
 jG (i):coeff i≠0
namespace bo
lemma ext{s t:bo}(hl:s.aG=t.aG)
  (he:∀i (hs:i<s.aG) (ht:i<t.aG),s.gH ⟨i,hs⟩=t.gH ⟨i,ht⟩)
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
lemma w4{s:bo}{i j}:s.gH i<s.gH j↔j< i:=
 s.cT.lt_iff_gt
@[simp]
lemma w5{s:bo}{i j}:s.gH i≤ s.gH j↔j≤ i:=
 s.cT.le_iff_ge
@[simp]
lemma LW{s:bo}{i j}:s.gH i=s.gH j↔i=j:=
 s.cT.injective.eq_iff
open Classical in
lemma uL(o:rq.{u})(f:Co o→aq.{u}×ℝ):
  SC (fun i↦if h:∃o,(f o).1=i then(f<| So h).2 else 0)⊆
   Fg (Prod.fst∘f):=by
 aesop
def oh(s:bo):ag:=
 have H:=uL s.aG fun i↦(s.gH i,s.coeff i)
 .mk _ (QP H) (.subset (by
  rw[wellFoundedOn_range]
  convert! RW (α:=Co s.aG)
  ext
  exact s.cT.lt_iff_gt
 ) H)
instance:Coe bo ag where
 coe:=oh
def fh(x:ag):bo where
 aG:=x.aG
 gH:=(↑)∘x.gH
 coeff i:=x.fq i
 cT _:=by simp
 jG:=by simp
@[simp]
lemma s4(x:ag):
  (fh x).aG=x.aG:=
 (rfl)
@[simp]
lemma Cv(x:ag)(i):
  (fh x).gH i=x.gH ⟨i.1,s4 _▸i.2⟩:=
 (rfl)
@[simp]
lemma BZ(x:ag)(i):
  (fh x).coeff i=x.fq i:=
 (rfl)
@[simp]
lemma qU{s:bo}(i:Co s.aG):coeff s (s.gH i)=s.coeff i:=by
 rw[oh,DI,Qj ⟨i,rfl⟩]
 generalize_proofs H
 rw[s.cT.injective<| RX H]
lemma ig{s:bo}{x:aq}(h:x∉Fg s.gH):coeff s x=0:=by
 exact QB fun⟨o,ho⟩↦h ⟨o,ho⟩
lemma rv{x:ag}(i:Co x.aG):
  coeff (fh x) (x.gH i)=x.fq i:=
 qU ..
@[simp]
lemma DM(s:bo):support s=Fg s.gH:=by
 ext i
 by_cases hi:i∈Fg s.gH
 ·obtain⟨i,rfl⟩:=hi
  simp[s.jG]
 ·simp only[cv,ig hi,hi,ne_eq,not_true]
def HC (s:bo):(· <· :Co s.aG→_)≃r (· >· :Fg s.gH→_):=by
 refine .ofSurjective ⟨⟨fun i↦⟨s.gH i,S6 i⟩, ?_⟩,
  s.w4⟩ fun _↦ ?_
 ·
  unfold SQ
  aesop
 ·aesop
def Gu(s:bo):(· <· :Co s.aG→_)≃r (· >· :support s→_):=
 (HC s).trans (RelIso.Ez (· >·) (by simp))
@[simp]
lemma qV(s:bo):aG s=s.aG:=by
 rw[←lift_inj,←vG,←type_lt_Iio]
 exact(Gu s).ordinalType_congr.symm
@[simp]
lemma tN(s:bo)(i):gH s i=s.gH ⟨i,by simpa using i.2⟩:=by
 change _=(((RelIso.Ez (· <·) (by simp)).trans<| Gu s) i).1
 congr
 subsingleton
lemma iF{s:bo}{i}(h:i<s.aG):
  fq s i=s.coeff ⟨i,h⟩:=by
 rw[p7 (by simpa),tN,qU]
lemma yE{s:bo}{i}(h:s.aG≤ i):fq s i=0:=
 w6 (by simpa)
lemma C3(s:bo)(i):
  fq s i=if h:i<s.aG then s.coeff ⟨i,h⟩else 0:=by
 split_ifs with h
 ·exact iF h
 ·exact yE (Qg h)
lemma w8{s:bo}{i}(h:i<s.aG):
  mB s i=s.coeff ⟨i,h⟩*(Ud (s.gH ⟨i,h⟩)):=by
 rw[k5 (by simpa),iF,tN]
def vH:bo≃ag where
 toFun:=oh
 invFun:=fh
 left_inv s:=by
  apply bo.ext<;>try intro x _ h
  ·simp
  ·simp
  ·simp[iF h]
 right_inv x:=by
  apply ag.ext;ext i
  by_cases h:i∈x.support
  ·obtain⟨⟨i,_⟩,hi,rfl⟩:=iv h
   rw[rv]
   simp
  ·have hx:x.coeff i=0:=by rwa[←en]
   rw[ig,hx]
   simpa[fh]
@[simp]
lemma Cw(x:ag):fh x=x:=
 vH.apply_symm_apply x
end bo
end ag
end
section
open Order Set
namespace ag
open Ordinal
namespace bo
def g8(s:bo)(r:ℝ)(e:aq)(hr:r≠0)(he:∀i,e<s.gH i):
  bo where
 aG:=s.aG+1
 gH i:=if h:i=s.aG then e else s.gH ⟨i,CO.2 (QQ (Qv.1 (CO.1 i.2)) h)⟩
 coeff i:=if h:i=s.aG then r else s.coeff ⟨i,CO.2 (QQ (Qv.1 (CO.1 i.2)) h)⟩
 cT:=fun i j hij↦by
  have hij:(i:rq)<j:=hij
  have hi:=(hij.trans_le (Qv.1 j.2)).ne
  dsimp only
  rw[QB hi]
  split_ifs with h
  exacts [he _,s.cT hij]
 jG:=fun i↦by split_ifs;exacts [hr,s.jG _]
@[simp]
lemma ly(s:bo)(r e hr he):
  (s.g8 r e hr he).aG=s.aG+1:=rfl
lemma lI(s:bo)(r e hr he)
  (i:Co (s.g8 r e hr he).aG):
  (s.g8 r e hr he).gH i=
    if h:(i:rq)=s.aG then e else s.gH ⟨i,CO.2 (QQ (Qv.1 (CO.1 i.2)) h)⟩:=rfl
lemma mm(s:bo)(r e hr he)
  (i:Co (s.g8 r e hr he).aG):
  (s.g8 r e hr he).coeff i=
    if h:(i:rq)=s.aG then r else s.coeff ⟨i,CO.2 (QQ (Qv.1 (CO.1 i.2)) h)⟩:=rfl
lemma pn(s:bo)(i r e hr he):
  s.gH i=(s.g8 r e hr he).gH ⟨i.1,CO.2 (lt_trans (CO.1 i.2) (Ri _))⟩:=by
 rw[lI,QB (ne_of_lt i.2)]
@[simp]
lemma mL(s:bo)(r e hr he):
  (s.g8 r e hr he).gH ⟨s.aG,CO.2 (Ri s.aG)⟩=e:=by
 rw[lI,Qj rfl]
@[simp]
lemma nY{s:bo}{r:ℝ}{e:aq}(hr:r≠0)(he:∀i,e<s.gH i):
  g8 s r e hr he=s+ag.single e r:=by
 apply ag.ext;ext j
 by_cases hj:j∈Fg s.gH
 ·obtain⟨j,rfl⟩:=hj
  rw[cu]
  conv_lhs=>rw[pn s j r e hr he]
  rw[qU,mm,QB (ne_of_lt j.2),qU,
   bU (ne_of_lt (he j)),PY]
 ·rw[cu,ig hj,Qk]
  obtain rfl | he:=P9 e j
  ·conv_lhs=>right;rw[←mL s r e hr he]
   rw[qU]
   simp[g8]
  ·rw[bU he,ig]
   rintro⟨k,hk⟩
   rw[lI]at hk
   split at hk
   ·exact he hk
   ·apply hj
    refine⟨⟨k, ?_⟩,hk⟩
    have It:↑k≤ s.aG:=by
     rw[←Qv,←ly]
     exact k.2
    exact QQ It ‹↑k≠s.aG›
def b2(s:bo)(i:rq):bo where
 aG:=min i s.aG
 gH i:=s.gH ⟨i,CO.2 ((RI.1 (CO.1 i.2)).2)⟩
 coeff i:=s.coeff ⟨i,CO.2 ((RI.1 (CO.1 i.2)).2)⟩
 cT:=fun _ _ h↦s.cT h
 jG:=fun _↦s.jG _
@[simp]
lemma iM(s:bo)(i:rq):(s.b2 i).aG=min i s.aG:=rfl
@[simp]
lemma jc(s:bo)(i:rq)(j:Co (s.b2 i).aG):
  (s.b2 i).gH j=s.gH ⟨j,CO.2 ((RI.1 (CO.1 j.2)).2)⟩:=rfl
@[simp]
lemma po(s:bo)(i:rq)(j:Co (s.b2 i).aG):
  (s.b2 i).coeff j=s.coeff ⟨j,CO.2 ((RI.1 (CO.1 j.2)).2)⟩:=rfl
@[simp]
lemma DN{s:bo}{i:rq}(h:s.aG≤ i):s.b2 i=s:=by
 apply bo.ext
 ·simpa
 ·intros;rfl
 ·intros;rfl
@[simp]
lemma tL(s:bo)(i j:rq):(s.b2 i).b2 j=s.b2 (min i j):=by
 apply bo.ext
 ·simp only[iM]
  ac_rfl
 ·intros;rfl
 ·intros;rfl
lemma qW (s : bo) (i : rq) : s.b2 i = bl s i := by
 obtain hi | hi:=QZ i s.aG
 ·rw [dP (by simpa), tN]
  apply ag.ext;ext j
  by_cases hj:j∈Fg s.gH
  ·obtain ⟨⟨j, hj⟩, _, rfl⟩ := hj
   obtain AV | AV:=QZ j i
   ·rw[a6]
    ·have Mk:j<(s.b2 i).aG:=by
          simpa only[iM,CO,lt_inf_iff]using RY AV hj
     change
          coeff (s.b2 i:ag)
              ((s.b2 i).gH ⟨j,Mk⟩)=
           coeff (s:ag) (s.gH ⟨j,hj⟩)
     rw[qU,qU]
     rw[po]
    ·simpa
   ·rw[b4,ig]
    ·rintro⟨k,hk⟩
     rw[jc]at hk
     exact((RI.1 (CO.1 k.2)).1.trans_le AV).ne (H3 Sv (s.cT.injective hk))
    ·simpa
  ·rw[r7,ig]
   ·rintro⟨k,hk⟩
    exact hj ⟨_,hk⟩
   ·rwa[←DM,cv,not_ne_iff]at hj
 ·rw[DN hi,e7 (by simpa)]
lemma yF{s:bo}{r e hr he}{i}(hi:i≤ s.aG):
  b2 (s.g8 r e hr he) i=b2 s i:=by
 apply bo.ext
 ·have wd:i≤ s.aG+1:=hi.trans (by simp)
  rw[iM,iM,ly,Sh hi,Sh wd]
 ·intro k hs ht
  have hk:k<s.aG:=by
   apply Sl ht
   rw[iM]
   exact min_le_right ..
  rw[jc,jc,lI,QB (ne_of_lt hk)]
 ·intro k hs ht
  have hk:k<s.aG:=by
   apply Sl ht
   rw[iM]
   exact min_le_right ..
  rw[po,po,mm,QB (ne_of_lt hk)]
lemma B8{s:bo}{i}(hi:i<s.aG):
  s.b2 (i+1)=
   (s.b2 i).g8 (s.coeff ⟨i,hi⟩) (s.gH ⟨i,hi⟩) (s.jG _)
     (by intro j;rw[jc];exact s.cT (RI.1 (CO.1 j.2)).1):=by
 have wd:i+1≤ s.aG:=QO.mpr hi
 have zw:(s.b2 i).aG=i:=by
  rw[iM,Sh hi.le]
 apply bo.ext
 ·rw[iM,ly,zw,Sh wd]
 ·intro k hs ht
  have hk:k< i+1:=by
   apply Sl hs
   rw[iM]
   exact min_le_left ..
  rw[lI]
  by_cases Ji:k=i
  ·rw[Qj (Ji.trans zw.symm),jc]
   subst k
   rfl
  ·rw[QB (by
    intro h
    exact Ji (h.trans zw)),jc,jc]
 ·intro k hs ht
  have hk:k< i+1:=by
   apply Sl hs
   rw[iM]
   exact min_le_left ..
  rw[mm]
  by_cases Ji:k=i
  ·rw[Qj (Ji.trans zw.symm),po]
   subst k
   rfl
  ·rw[QB (by
    intro h
    exact Ji (h.trans zw)),po,po]
end bo
def jA{motive:ag→Sort*}(x:ag)
  (mk:∀s:bo,motive s):motive x:=
 cast (H3 _ (by simp)) (mk (.fh x))
lemma g9{x:ag}{i:aq}{r:ℝ}
  (h:∀j∈x.support,i<j)(hr:r≠0):(x+single i r).aG=x.aG+1:=by
 induction x using jA with | mk s
 rw[←bo.nY hr fun _↦h _ (by simp)]
 rw[bo.qV]
 simp
lemma rx{x:ag}{i:aq}{r:ℝ}
  (h:∀j∈x.support,i<j):(x+single i r).aG≤x.aG+1:=by
 obtain rfl | hr:=P9 r 0
 ·simp
 ·rw[g9 h hr]
lemma ry{x:ag}{o:rq}(h:x.aG=o+1):
  (x.gH ⟨o,by simp_all⟩).1∈lowerBounds x.support:=by
 refine fun j hj↦ ?_
 change _≤↑(⟨j,hj⟩:x.support)
 rw[←t4,x.gH.symm_apply_apply,←Subtype.coe_le_coe,←Qv]
 exact h▸DK _
def nv{motive:ag→Sort*}(o:rq)
  (succ:∀y i r,(∀j∈y.support,i<j)→ r≠0→motive y→motive (y+single i r))
  (limit:∀y,Qx y.aG→(∀z,aG z<aG y→motive z)→motive y):
  ∀x,x.aG=o→motive x:=
 T0 o
  (by
    refine fun a _ IH x hx↦cast (H3 _<| uI (ry hx))
     (succ (x.b2<| x.gH ⟨a, ?_⟩) _ _ ?_ ?_ (IH _ ?_))
    all_goals first | exact fun _↦BF | aesop
  )
  (fun a ha IH x hx↦limit _ (hx▸ha) fun y hy↦IH _ (hx▸hy) _ rfl)
lemma xT{motive:ag→Sort*}
  {o a:rq}(ha:a=o+1){succ limit}:
  nv (motive := motive) a succ limit = fun x _ ↦
   cast (H3 _<| uI (ry<| by simp_all))
      (succ (x.b2<| x.gH ⟨o,_⟩) _ _ (fun _↦BF) (by simp_all)
        (nv o succ limit _ (by simp_all))):=by
 subst ha;exact SuccOrder.prelimitRecOn_succ ..
lemma w9{motive:ag→Sort*}
  {o:rq}(ho:Qx o){succ limit}:
  nv (motive:=motive) o succ limit=fun y hy↦
   limit y (by simp_all) fun z _↦nv _ succ limit z rfl:=
 SuccOrder.prelimitRecOn_of_isSuccPrelimit _ _ ho
def fi{motive:ag→Sort*}(x:ag)
  (succ:∀y i r,(∀j∈y.support,i<j)→ r≠0→motive y→motive (y+single i r))
  (limit:∀y,Qx y.aG→(∀z,aG z<aG y→motive z)→motive y):
  motive x:=
 nv _ succ limit _ rfl
lemma Aa{motive:ag→Sort*}{succ limit}
  {x:ag}{i:aq}{r:ℝ}(hi:∀j∈x.support,i<j)(hr:r≠0):
  fi (motive:=motive) (x+single i r) succ limit=
   succ _ _ _ hi hr (fi x succ limit):=by
 rw[fi,xT (o:=x.aG),cast_eq_iff_heq,fi]
 ·have H:∀{hx},↑((x+single i r).gH ⟨x.aG,hx⟩)=i:=by
   induction x using jA with | mk s
   rw[←bo.nY hr fun _↦hi _ (by simp)]
   simp only[bo.qV,bo.tN]
   exact fun{hx}↦bo.mL s _ _ _ _
  congr! 4
  ·rw[H,uH,gC L2,PY,g3 hi]
  ·exact H
  ·rw[H]
   simpa using mt (hi i) (RG i)
 ·exact g9 hi hr
lemma zx{motive:ag→Sort*}
  {x:ag}(hx:Qx x.aG){succ limit}:
  fi (motive:=motive) x succ limit=
   limit x hx fun y _↦fi y succ limit:=by
 rw[fi,w9 hx]
 rfl
lemma s5{x:ag}(i:Co x.aG){r:ℝ}(hr:r≠0):
  (x.bl i+single (x.gH i) r).aG=i+1:=by
 rw[g9 _ hr,fL]
 ·grind
 ·rw[dP i.2,cw]
  aesop
@[simp]
lemma p8(x:ag)(i j:rq):
  (x.bl i).bl j=x.bl (min i j):=by
 induction x using jA with | mk s
 simp[←bo.qW]
lemma zy(x:ag)(i:rq):
  (x.bl i).fq=fun j↦if j< i then x.fq j else 0:=by
 ext j
 induction x using jA with | mk s
 rw[←bo.qW]
 aesop (add simp[bo.b2,bo.C3])
lemma uM{x:ag}{i j:rq}(h:j< i):
  (x.bl i).fq j=x.fq j:=by
 rw[zy]
 exact QV h
lemma uN{x:ag}{i:rq}(hi:i<x.aG):
  x.bl (i+1)=x.bl i+single (x.gH ⟨i,hi⟩) (x.fq i):=by
 induction x using jA with | mk s
 rw[←bo.qW,←bo.qW,bo.tN,
  ←bo.nY,bo.B8]
 ·congr
  rw[bo.iF (by simpa using hi)]
 ·simpa using hi
 ·simp_rw[bo.jc]
  exact fun j↦s.cT (RI.1 (CO.1 j.2)).1
lemma uO{x:ag}{i:rq}(hi:x.aG=i+1):
  x=x.bl i+single (x.gH ⟨i,by simp[hi]⟩) (x.fq i):=by
 rw[←uN (hi.symm▸Ri i),e7 hi.le]
@[simp]
lemma C4{x:ag}{i:rq}(j:Co (x.bl i).aG):
  (x.bl i).gH j=
    ⟨x.gH ⟨j,CO.2
      ((RI.1 ((CO.1 j.2).trans_eq (fL x i))).2)⟩,by
      have h:=RI.1 ((CO.1 j.2).trans_eq (fL x i))
      rw[uJ]
      split_ifs with hi
      ·exact⟨(x.gH _).2,x.gH.map_rel_iff.2 (Subtype.mk_lt_mk.2 h.1)⟩
      ·exact(x.gH _).2⟩:=by
 induction x using jA with | mk s
 apply Subtype.val_injective
 rw[z9 (bo.qW s i).symm]
 simp only[bo.tN]
 exact bo.jc ..
lemma lz{x:ag}{i j:rq}(h:j< i):
  (x.bl i).mB j=x.mB j:=by
 obtain h' | h':=RE x.aG j
 ·rw[e7 (h'.trans h.le)]
 ·rw[k5,k5 h',uM h]
  ·simp
  ·simpa[h]
lemma r8{x:ag}{i j:rq}(h:i≤j):
  (x.bl i).mB j=0:=by
 rw[o1]
 simp[h]
lemma xb:mB.Injective:=by
 intro x y h
 induction x using jA with | mk s
 induction y using jA with | mk t
 congr
 apply bo.ext
 ·refine eq_of_forall_ge_iff fun _↦ ?_
  simp_rw[←bo.qV,←sA,h]
 ·intro i hs ht
  have:=congrFun h i
  convert H3 aq.wlog this<;>
  ·rw[xC,bo.tN]
   simpa
 ·intro i hs ht
  have:=congrFun h i
  convert H3 aq.bA this<;>
  ·rw[tM,bo.iF]
end ag
end
namespace aq
lemma wq(x:ah)[hx:U6 x]:
  af (.mk x)=
   ⨅y:{y:Sp U6//ah.de y x},af (.mk y.1.1):=by
 let f (y:{y:Sp U6//ah.de y x}):=af (.mk y.1)
 let:Inhabited {y:Sp U6//ah.de y x}:=
  ⟨⟨x,hx⟩,ah.de.refl _⟩
 apply(ciInf_le' f default).antisymm'
 obtain⟨⟨⟨y,_⟩,hy⟩,tj⟩:=ciInf_mem f
 obtain⟨z,_,hz,xH⟩:=bw (.mk y)
 rw[←xH.trans tj]
 apply(cE z).trans'
 congr! 1
 rw[Q0,b9]at hz⊢
 refine(hy.congr hz).jw fun w hw Kr↦xH▸ ?_
 exact tj.trans_le<| (ciInf_le' f ⟨⟨w,hw⟩,Kr⟩).trans (cE _)
end aq
namespace ah
lemma de.pq{x y:ah}[hx:ai x][ai y](h:de x y):
  UP (.mk y)≤UP (.mk x):=by
 let f (x:{x:Sp ai//de x y}):=UP (.mk x.1)
 rw[aq.wq y]
 exact ciInf_le' f ⟨⟨x,hx⟩,h⟩
lemma de.DO{x y:ah}[ai x][ai y]
  (h:de x y)(he:¬(AB (· ≤·) x y)):UP (.mk y)<UP (.mk x):=by
 apply h.pq.lt_of_not_ge
 contrapose he
 obtain⟨z,_,hz,xH⟩:=aq.bw (.mk x)
 rw[←xH]at he
 rw[Q0,UF]at hz
 exact hz.trans<| (h.congr hz).jw fun w _ hw↦
  he.trans (hw.pq.trans<| aq.cE _)
end ah
section
open ah Order Set
namespace ag
def dZ(x:ag)(R:ℝ→ℝ→Prop):Se ag:=
 Fg fun i:(j:x.support)×{r//R r (x.coeff j)}↦x.b2 i.1+single i.1 i.2
def cb(x:ag):Se ag:=
 dZ x (· <·)
def cp(x:ag):Se ag:=
 dZ x (· >·)
lemma vI{x y:ag}{R:ℝ→ℝ→Prop}:
  x∈dZ y R↔∃i∈y.support,∃r:ℝ,R r (y.coeff i)∧y.b2 i+single i r=x:=by
 simp[dZ]
lemma nw{x y:ag}:
  (x∈ag.cb y)↔∃i∈y.support,∃r:ℝ,r<y.coeff i∧y.b2 i+single i r=x:=
 vI
lemma nA{x y:ag}:
  (x∈ag.cp y)↔∃i∈y.support,∃r:ℝ,y.coeff i<r∧y.b2 i+single i r=x:=
 vI
lemma oi{y:ag}
  {P:ag→Prop}{R:ℝ→ℝ→Prop}:
  (∀x∈dZ y R,P x)↔
    ∀i∈y.support,∀r:ℝ,R r (y.coeff i)→P (y.b2 i+single i r):=by
 aesop (add simp[dZ])
lemma yG{y:ag}{P:ag→Prop}:
  (∀x∈cb y,P x)↔
    ∀i∈y.support,∀r:ℝ,r<y.coeff i→P (y.b2 i+single i r):=
 oi
lemma yH{y:ag}{P:ag→Prop}:
  (∀x∈cp y,P x)↔
    ∀i∈y.support,∀r:ℝ,y.coeff i<r→P (y.b2 i+single i r):=
 oi
lemma oj{y:ag}
  {P:ag→Prop}{R:ℝ→ℝ→Prop}:
  (∃x∈dZ y R,P x)↔
    ∃i∈y.support,∃r:ℝ,R r (y.coeff i)∧P (y.b2 i+single i r):=by
 aesop (add simp[dZ])
lemma yI{y:ag}{P:ag→Prop}:
  (∃x∈cb y,P x)↔
    ∃i∈y.support,∃r:ℝ,r<y.coeff i∧P (y.b2 i+single i r):=
 oj
lemma yJ{y:ag}{P:ag→Prop}:
  (∃x∈cp y,P x)↔
    ∃i∈y.support,∃r:ℝ,y.coeff i<r∧P (y.b2 i+single i r):=
 oj
lemma yb(R:ℝ→ℝ→Prop):dZ 0 R=∅:=by
 unfold dZ;simp
@[simp] lemma HG:cb 0=∅:=yb _
@[simp] lemma HI:cp 0=∅:=yb _
lemma n8{x:ag}{i:aq}{r:ℝ}
  {R:ℝ→ℝ→Prop}(hi:i∈x.support)(hr:R r (x.coeff i)):
  x.b2 i+single i r∈dZ x R:=by
 unfold dZ
 aesop
lemma gk{x:ag}{i:aq}{r:ℝ}
  (hi:i∈x.support)(hr:r<x.coeff i):(x.b2 i+single i r∈ag.cb x):=
 n8 hi hr
lemma k6{x:ag}{i:aq}{r:ℝ}
  (hi:i∈x.support)(hr:x.coeff i<r):(x.b2 i+single i r∈ag.cp x):=
 n8 hi hr
instance xd(x:ag.{u})(R:ℝ→ℝ→Prop):
  Sm.{u} (dZ x R):=
 by unfold dZ;infer_instance
instance Hc(x:ag.{u}):Sm.{u} (cb x):=xd ..
instance Hd(x:ag.{u}):Sm.{u} (cp x):=xd ..
lemma wt{x y:ag}{R:ℝ→ℝ→Prop}
  (h:x∈dZ y R):x.aG≤y.aG:=by
 obtain⟨⟨i,hi⟩,rfl⟩:=h
 apply(rx ..).trans
 ·rw[QO]
  exact v9 i.2
 ·simp
lemma qE{x y:ag}(hy:Qx y.aG)
  {R:ℝ→ℝ→Prop}(h:x∈dZ y R):x.aG<y.aG:=by
 obtain⟨⟨i,hi⟩,rfl⟩:=h
 apply(rx ..).trans_lt
 ·exact hy.add_one_lt<| v9 i.2
 ·simp
lemma iY{x y:ag}(hy:Qx y.aG)(h:(x∈ag.cb y)):
  x.aG<y.aG:=
 qE hy h
lemma iZ{x y:ag}(hy:Qx y.aG)(h:(x∈ag.cp y)):
  x.aG<y.aG:=
 qE hy h
lemma d4{x y:ag}(h:(x∈ag.cb y)):x<y:=by
 obtain⟨⟨⟨i,hi⟩,s,hs⟩,rfl⟩:=h
 rw[z8]
 use i
 aesop (add simp Rt)
lemma eM{x y:ag}(h:(x∈ag.cp y)):y<x:=by
 obtain⟨⟨⟨i,hi⟩,s,hs⟩,rfl⟩:=h
 rw[z8]
 use i
 aesop (add simp Rt)
lemma tn{x:ag}{R:ℝ→ℝ→Prop}{i:rq}
  (h:i<x.aG)(hR:∀r,∃s≠0,R s r):dZ (bl x i) R⊂dZ x R:=by
 constructor
 ·intro y hy
  rw[vI]at hy⊢
  obtain⟨a,ha,r,hr,rfl⟩:=hy
  refine⟨a,uK _ _ ha,r, ?_, ?_⟩
  ·rwa[qD L2 ha]at hr
  ·rw[wm L2 ha]
 ·rw[SJ,oj]
  obtain⟨s,hs,zj⟩:=hR (x.coeff ↑(x.gH ⟨i,h⟩))
  refine⟨x.gH ⟨i,h⟩,Subtype.coe_prop _,s,zj,fun H↦(wt H).not_gt ?_⟩
  rw[jc,s5 _ hs,fL,Qv]
  exact min_le_left ..
lemma oC{x:ag}{R:ℝ→ℝ→Prop}{i:rq}
  (hR:∀r,∃s≠0,R s r):dZ (bl x i) R⊆dZ x R:=by
 obtain hi | hi:=QZ i x.aG
 ·exact(tn hi hR).le
 ·rw[e7 hi]
lemma DP(r:ℝ):∃s≠0,s<r:=⟨min (r-1) (-1),by grind⟩
lemma DQ(r:ℝ):∃s≠0,r<s:=⟨max (r+1) 1,by grind⟩
lemma uP{x:ag}{i:rq}:
  cb (bl x i)⊆cb x:=
 oC DP
lemma uQ{x:ag}{i:rq}:
  cp (bl x i)⊆cp x:=
 oC DQ
def aI(x:ag.{u}):ah.{u}:=
 fi x (fun _ i r _ _ IH↦IH+r*(Ud i.out)) fun y hy IH↦
  (Ue (Ug (Fg fun i:cb y↦IH i<| iY hy i.2) (Fg fun i:cp y↦IH i<| iZ hy i.2)) ⟨⟩)
instance HJ:Coe ag ah where
 coe:=aI
lemma mn{x:ag}
  {i:aq}{r:ℝ}(hi:∀j∈x.support,i<j)(hr:r≠0):
  aI (x+single i r)=aI x+r*(Ud i.out):=
 Aa hi hr
lemma dt{x:ag}
  {i:aq}{r:ℝ}(hi:∀j∈x.support,i<j):
  (AB (· ≤·) (aI (x+single i r)) (aI x+r*(Ud i.out))):=by
 obtain rfl | hr:=P9 r 0
 ·rw[DJ,PY]
  have hz:(AB (· ≤·) (((0:ℝ):ah)*(Ud i.out)) 0):=by
   rw[ai.wO]
   exact Lt Real.jY
  simpa using(ah.vW hz).symm
 ·rw[mn hi hr]
lemma iN{x:ag.{u}}(hx:Qx x.aG):
  aI x=(Ue (Ug (aI '' cb x) (aI '' cp x)) ⟨⟩):=by
 simp_rw[TE]
 exact zx hx
@[simp]
lemma sn:aI 0=0:=by
 rw[iN (by simp)];apply U8;intro p;cases p<;>simp
lemma uR{x:ag}(hx:Qx x.aG):
  (Uh .left (aI x))=aI '' cb x:=by
 rw[iN hx,bs]
lemma t7{x:ag}(hx:Qx x.aG):
  (Uh .right (aI x))=aI '' cp x:=by
 rw[iN hx,bs]
lemma f6{x y:ag}(h:(x∈ag.cb y))
  [tj:ai y](IH:∀z,aG z<y.aG→ai z):
  aI x<aI y:=by
 induction y using fi generalizing tj x with
 | succ y i r hi hr Jj=>
  obtain⟨⟨⟨j,hj⟩,s,hs⟩,rfl⟩:=h
  rw[cu]at hs
  replace hj:=union_subset_union_right y.support support_single_subset (gB hj)
  have hij:i≤j:=by rw[le_iff_lt_or_eq];aesop
  dsimp
  rw[uH,gC hij,PY,mn hi hr]
  grw [dt (by simp)]
  obtain hj | rfl:=hj
  ·replace hij:=hi _ hj
   rw[bU hij.ne,PY]at hs
   obtain⟨t,ht,uh⟩:=RD hs
   have F7:(AB (· ≤·) (s*(Ud j.out)) (t*(Ud j.out)+↑(s-t)*(Ud j.out))):=by
    rw[←UF]
    simp[←Qo]
   grw [F7,←GE]
   apply Q9 _ (ai.mX ..)
   ·grw [←dt (by simp)]
    simp_rw[g9 hi hr,Qv]at IH
    have:=IH _ L2
    apply Jj
    ·rw[nw]
     exact⟨j,hj,t,uh,rfl⟩
    ·exact fun z hz↦IH z hz.le
   ·rwa[Qu]
   ·rw[←Uj]
    simpa
  ·rw[g3 hi]
   have:y.coeff j=0:=by
    by_contra h
    exact(hi _ h).false
   simpa[this]using hs
 | limit y hy Jj=>
  apply ai.dm
  rw[uR hy]
  exact QH _ h
lemma f7{x y:ag}(h:(x∈ag.cp y))
  [tj:ai y](IH:∀z,aG z<y.aG→ai z):
  aI y<aI x:=by
 induction y using fi generalizing tj x with
 | succ y i r hi hr Jj=>
  obtain⟨⟨⟨j,hj⟩,s,hs⟩,rfl⟩:=h
  rw[cu]at hs
  replace hj:=union_subset_union_right y.support support_single_subset (gB hj)
  have hij:i≤j:=by rw[le_iff_lt_or_eq];aesop
  dsimp
  rw[uH,gC hij,PY,mn hi hr]
  grw [dt (by simp)]
  obtain hj | rfl:=hj
  ·replace hij:=hi _ hj
   rw[bU hij.ne,PY]at hs
   obtain⟨t,uh,ht⟩:=RD hs
   have F7:(AB (· ≤·) (s*(Ud j.out)) (t*(Ud j.out)+↑(s-t)*(Ud j.out))):=by
    rw[←UF]
    simp[←Qo]
   grw [F7,←GE]
   apply Q9 _ (ai.aV ..)
   ·grw [←dt (by simp)]
    simp_rw[g9 hi hr,Qv]at IH
    have:=IH _ L2
    apply Jj
    ·rw[nA]
     exact⟨j,hj,t,uh,rfl⟩
    ·exact fun z hz↦IH z hz.le
   ·rwa[PP]
   ·rw[←Uj]
    simpa
  ·rw[g3 hi]
   have:y.coeff j=0:=by
    by_contra h
    exact(hi _ h).false
   simpa[this]using hs
 | limit y hy Jj=>
  apply ai.cR
  rw[t7 hy]
  exact QH _ h
lemma uS(x:ag)
  (IH:∀{y z},aG y<x.aG→aG z<x.aG→
    ai y∧ai z∧(y<z→aI y<aI z)):ai x:=by
 have Jj {y:ag} (hy:y.aG<_):=(IH hy hy).1
 cases x using fi with
 | succ x i r hi hr=>
  rw[mn hi hr]
  have hx:x.aG<(x+single i r).aG:=by
   rw[g9 hi hr,Qv]
  have:=Jj hx
  infer_instance
 | limit _ hx=>
  rw[iN hx,iT]
  aesop (add apply forward safe [iY,iZ,
   d4,eM,lt_trans])
lemma pr{o:rq}{x y:ag}
  (_:x.aG<o)(_:y.aG<o):ai x∧ai y∧
    (x<y→aI x<aI y):=by
 have Eu:=uS x pr
 have tj:=uS y pr
 have J7 (z) (hz:aG z<x.aG):ai z:=(pr hz hz).1
 have Iu (z) (hz:aG z<y.aG):ai z:=(pr hz hz).1
 refine⟨Eu,tj,fun h↦ ?_⟩
 obtain⟨i,hi,wd⟩:=z8.1 h
 dsimp at*
 obtain hx | hx:=P9 (x.coeff i) 0<;>obtain hy | hy:=P9 (y.coeff i) 0
 ·simp_all
 ·by_cases! H:∀j:x.support,i<j
  ·apply f6 _ Iu
   rw[nw]
   use i,hy,x.coeff i,wd
   apply ag.ext;ext j
   have(hj:j< i):x.coeff j=0:=by
    by_contra AV
    exact(H ⟨_,AV⟩).not_gt hj
   have:=Qw i j
   aesop (add simp[coeff_trunc,Rt])
  ·obtain⟨⟨j,hj⟩,(AV:j≤ i),hij⟩:=Ta.has_min {j:x.support | j≤ i} H
   obtain rfl | AV:=AV.eq_or_lt
   ·cases hj hx
   ·obtain⟨r,hr⟩:=exists_gt (x.coeff j)
    trans ↑(x.b2 j+single j r)
    ·apply f7 _ J7
     rw[nA]
     use j,hj,r
    ·rw[hx]at wd
     obtain⟨s,hs,zj⟩:=RD wd
     trans ↑(y.b2 i+single i s)
     ·grw [dt (by simp),mn (by simp) hs.ne']
      apply S0 (le_of_eq _)
      ·apply ai.aV _ hs
       simpa[←Uj]
      ·congr 1
       trans x.b2 i
       ·refine lH AV.le fun k hj hi↦ ?_
        by_contra h
        exact hij ⟨_,h⟩ hi hj
       ·exact w3 hi
     ·apply f6 _ Iu
      rw[nw]
      use i,hy,s
 ·by_cases! H:∀j:y.support,i<j
  ·apply f7 _ J7
   rw[nA]
   use i,hx,y.coeff i,wd
   apply ag.ext;ext j
   have(hj:j< i):y.coeff j=0:=by
    by_contra AV
    exact(H ⟨_,AV⟩).not_gt hj
   have:=Qw i j
   aesop (add safe tactic (by order),simp[coeff_trunc,Rt])
  ·obtain⟨⟨j,hj⟩,(AV:j≤ i),hij⟩:=Ta.has_min {j:y.support | j≤ i} H
   obtain rfl | AV:=AV.eq_or_lt
   ·cases hj hy
   ·obtain⟨r,hr⟩:=exists_lt (y.coeff j)
    trans ↑(y.b2 j+single j r)
    ·rw[hy]at wd
     obtain⟨s,zj,hs⟩:=RD wd
     trans ↑(x.b2 i+single i s)
     ·apply f7 _ J7
      rw[nA]
      use i,hx,s
     ·grw [mn (by simp) hs.ne,dt (by simp)]
      apply S0 (le_of_eq _)
      ·apply ai.mX _ hs
       simpa[←Uj]
      ·congr 1
       trans y.b2 i
       ·exact w3 hi
       ·symm
        refine lH AV.le fun k hj hi↦ ?_
        by_contra h
        exact hij ⟨_,h⟩ hi hj
    ·apply f6 _ Iu
     rw[nw]
     use j,hj,r
 ·obtain⟨r,hr,va⟩:=RD wd
  trans ↑(x.b2 i+single i r)
  ·apply f7 _ J7
   rw[nA]
   use i,hx,r
  ·apply f6 _ Iu
   rw[nw]
   exact⟨i,hy,r,va,by rw[w3 hi]⟩
termination_by o
instance AW(x:ag):ai (aI x):=
 (pr (Ri _) (Ri _)).1
lemma o2:St aI:=by
 refine fun x y h↦(pr (o:=max (x.aG+1) (y.aG+1)) ?_ ?_).2.2 h<;>simp
@[simp]
lemma bE{x y:ag}:aI x<aI y↔x<y:=
 o2.lt_iff_lt
@[simp]
lemma jB{x y:ag}:aI x≤aI y↔x≤y:=
 o2.le_iff_le
@[simp]
lemma tp{x y:ag}:(AB (· ≤·) (aI x) (aI y))↔x=y:=by
 simp[AB,le_antisymm_iff]
lemma a1(x:ag):
  (AB (· ≤·) (aI x) (Ue (Ug (aI '' cb x) (aI '' cp x)) ⟨⟩)):=by
 induction x using fi with
 | succ x i r hi hr IH=>
  have wd:i∉x.support:=fun wd↦(hi i wd).false
  apply de.qM (
   (Ue (Ug (aI '' cb x) (aI '' cp x)) ⟨⟩)+
   (Ue (Ug ((fun s:ℝ↦s*(Ud i.out))'' Co r) ((fun s:ℝ↦s*(Ud i.out))'' If r)) ⟨⟩))
  ·rw[mn hi hr]
   exact ah.sM IH (ai.lG r i.out)
  ·constructor
   all_goals
    rw[bs,Qz]
    intro y hy
   ·simpa using d4 hy
   ·simpa using eM hy
  ·simp_rw [eC, bs, Ug,
    Qz,SK,yG,yI,uH]
   constructor
   ·intro j hj s hs
    obtain⟨t,ht⟩:=exists_lt ((x+single i r).coeff i)
    refine⟨i, ?_,t,ht, ?_⟩
    ·simp_all
    ·grw [←ai.lG,gC L2,
           ←dt fun k hk↦(gB hk).elim
            (fun h↦hi _ (nt _ _ h)) (fun h↦(support_single_subset h)▸hi _ hj),
           jB]
     refine(z8.2 ⟨j,fun k hk↦ ?_, ?_⟩).le
     ·change
           (x.b2 j+single j s+single i r).coeff k=
             (x.b2 i+0+single i t).coeff k
      simp only[cu]
      rw[a6 hk,a6 ((hi _ hj).trans hk)]
      rw[bU hk.ne,
           bU ((hi _ hj).trans hk).ne]
      simpa using bU (r:=t) ((hi _ hj).trans hk).ne
     ·have h:=hi _ hj
      simpa[coeff_trunc,Rt,h,h.ne,h.ne']using hs
   ·intro s hs
    obtain⟨t,ht,uh⟩:=RD (α:=ℝ) hs
    refine⟨i, ?_,t, ?_, ?_⟩
    ·simp_all
    ·simp_all
    ·grw [gC L2,←IH,dt (by simp),g3 hi]
     simpa using ht.le
  ·simp_rw [eC, bs, Ug,
    Qz,SK,yH,yJ,uH]
   constructor
   ·intro j hj s hs
    obtain⟨t,ht⟩:=exists_gt ((x+single i r).coeff i)
    refine⟨i, ?_,t,ht, ?_⟩
    ·simp_all
    ·grw [←ai.lG,gC L2,
           ←dt fun k hk↦(gB hk).elim
            (fun h↦hi _ (nt _ _ h)) (fun h↦(support_single_subset h)▸hi _ hj),
           jB]
     refine(z8.2 ⟨j,fun k hk↦ ?_, ?_⟩).le
     ·change
           (x.b2 i+0+single i t).coeff k=
             (x.b2 j+single j s+single i r).coeff k
      simp only[cu]
      rw[a6 hk,a6 ((hi _ hj).trans hk)]
      rw[bU hk.ne,
           bU ((hi _ hj).trans hk).ne]
      simpa using bU (r:=r) ((hi _ hj).trans hk).ne
     ·have h:=hi _ hj
      simpa[coeff_trunc,Rt,h,h.ne,h.ne']using hs
   ·intro s hs
    obtain⟨t,ht,uh⟩:=RD (α:=ℝ) hs
    refine⟨i, ?_,t, ?_, ?_⟩
    ·simp_all
    ·simp_all
    ·grw [gC L2,←IH,dt (by simp),g3 hi]
     simpa using uh.le
 | limit x hx IH=>rw[iN hx]
instance Ac(x:ag):
  ai (Ue (Ug (aI '' cb x) (aI '' cp x)) ⟨⟩):=by
 rw[iT]
 constructor
 ·simp_rw[bs,Ug,Qz]
  intro i hi j hj
  exact bE.2 ((d4 hi).trans (eM hj))
 ·simp[AW]
lemma jC (x:ag)(i:rq):
  (aI x).de
    (Ue (Ug (aI '' (x.bl i).cb) (aI '' (x.bl i).cp)) ⟨⟩):=by
 constructor
 all_goals
  intro k hk
  rw[bs]at hk
  obtain⟨k,hk,rfl⟩:=hk
  rw[jB,not_le]
 exacts [d4 (uP hk),eM (uQ hk)]
def aB(x:ag):aq:=
 .mk x
@[simp]
lemma hJ(x:ag):Um x.aI=aB x:=
 (rfl)
instance Gv:Coe ag aq where
 coe:=aB
lemma nB:St aB:=
 o2
@[simp]
lemma fD{x y:ag}:aB x<aB y↔x<y:=
 bE
@[simp]
lemma s6{x y:ag}:aB x≤aB y↔x≤y:=
 jB
@[simp]
lemma jF{x y:ag}:aB x=aB y↔x=y:=
 nB.injective.eq_iff
@[simp]
lemma bC:aB 0=0:=by simp[aB]
lemma jZ{x:ag}
  {i:aq}{r:ℝ}(hi:∀j∈x.support,i<j):
  aB (x+single i r)=aB x+r*(Ud i):=by
 simpa using UZ (dt hi)
@[simp]
lemma bF(i:aq)(r:ℝ):aB (single i r)=r*(Ud i):=by
 rw[←Qk (single i r),jZ]<;>simp
lemma qX{x:ag}{i:rq}
  (hi:x.aG≤ i+1):aB x=aB (x.bl i)+x.mB i:=by
 obtain hi | hi:=hi.eq_or_lt
 ·conv_lhs=>rw[uO hi]
  rw[jZ]
  ·rw[k5 (by simp[hi])]
  ·exact fun _↦Ax _
 ·rw[Qv]at hi
  rw[e7 hi,o1 hi,PY]
lemma rb(x:ag):
  aB x= .mk (Ue (Ug (aI '' cb x) (aI '' cp x)) ⟨⟩):=
 UZ<| a1 x
lemma gl{x:ag}{i:rq}:
  aq.br (x-x.bl i)=x.mB i:=by
 obtain hi | hi:=RE x.aG i
 ·rw[o1 hi,e7 hi,sub_self,aq.uE]
 ·rw[k5 hi]
  apply aq.BD (by simpa)<;>refine fun s hs↦RF ?_
  on_goal 1=>rw[lt_sub_iff_add_lt']
  on_goal 2=>rw[SE]
  all_goals
   rw[←jZ (fun _↦Ax hi),fD,z8,dP hi]
   use x.gH ⟨i,hi⟩
   dsimp
   refine⟨fun j hj↦ ?_, ?_⟩
   ·simp only[cu]
    rw[a6 hj,bU hj.ne]
    simp
   ·rw[cu,b4 L2,ec,
     Qk,Cu]
    exact hs
lemma xf(x:ag)(i:rq):
  UP (x.bl i)≤UP x:=by
 conv_lhs=>rw[rb]
 exact(jC ..).pq
lemma rz{x:ag}{i:rq}(h:i<x.aG):
  UP (x.bl i)<UP x:=by
 conv_lhs=>rw[rb]
 apply(jC ..).DO
 grw [←a1,tp]
 exact(Ay h).symm
lemma zz(x:ag)(i:aq):
  UP (x.b2 i)≤UP x:=by
 obtain⟨j,hj⟩:=k4 x i
 rw[←hj]
 exact xf ..
end ag
namespace aq
structure aS(x:aq):Type _ where
 cM:ag
 cL {i} (hi:i<cM.aG):
  cM.mB i=(x-cM.bl i).br
namespace aS
variable{x:aq.{u}}
open ag
lemma m1:SQ (cM (x:=x)):=by
 rintro⟨⟩ ⟨⟩ ⟨⟩
 rfl
@[simp]
lemma xg{y z:aS x}:y.cM=z.cM↔y=z:=
 m1.eq_iff
def aG(y:aS x):rq:=
 y.cM.aG
@[simp]
lemma eo(y:aS x):y.aG=y.cM.aG:=
 (rfl)
instance:Preorder (aS x):=
 .lift aG
instance:We (aS x):=
 ⟨InvImage.wf aG RW⟩
instance:Wo (aS x):=
 ⟨_,RW⟩
lemma jR{y z:aS x}:aG y<aG z↔y<z:= .rfl
lemma qY{y z:aS x}:aG y≤aG z↔y≤z:= .rfl
def bl(y:aS x)(i:rq):aS x where
 cM:=y.cM.bl i
 cL {j} hj:=by
  have AV:j< i:=hj.trans_le (by simp)
  rw[lz AV,p8,min_eq_right AV.le]
  apply y.cL (hj.trans_le _)
  simp
@[simp]
lemma fO(y:aS x)(i:rq):
  (y.bl i).cM=y.cM.bl i:=
 (rfl)
lemma fL(y:aS x)(i:rq):(y.bl i).aG=min i y.aG:=
 y.cM.fL i
lemma DR(y:aS x)(i:rq):y.bl i≤y:=
 (fL ..).trans_le (min_le_right ..)
@[simp]
lemma p8(y:aS x)(i j:rq):
  (y.bl i).bl j=y.bl (min i j):=
 m1<| ag.p8 ..
lemma wa(y:aS x):y.bl y.aG=y:=by
 apply m1
 rw[fO,e7]
 rfl
@[simp]
lemma F3{y:aS x}{i:rq}:y.bl i<y↔i<y.aG:=by
 simp[←jR]
lemma dV{y z:aS x}(h:y≤z):z.bl y.aG=y:=by
 have Gw:y.aG≤z.aG:=h
 have IH {i} (hi:i<y.aG):(z.bl y.aG).bl i=y.bl i:=by
  have:y.bl i<y:=by simpa
  convert dV (y:=y.bl i) (z:=z) _ using 1
  ·simp[min_comm]
  ·exact(DR y i).trans h
 refine m1 (xb<| funext fun i↦ ?_)
 obtain hi | hi:=QZ i y.aG
 ·rw[cL,cL _ hi]
  ·congr 3
   rw[←fO,←fO,xg,IH hi]
  ·rw[←eo,fL,Sh Gw]
   exact hi
 ·rw[o1,o1 hi]
  rw[←eo,fL,Sh Gw]
  exact hi
termination_by y
lemma Ad:SQ (aG (x:=x)):=by
 intro y z h
 rw[←dV h.le,h,wa]
lemma BH{y z:aS x}:aG y=aG z↔y=z:=
 Ad.eq_iff
instance NH:L1 (aS x) where
 le_antisymm y z h₁ h₂:=by
  rw[←BH]
  exact h₁.antisymm h₂
 le_total y z:=Rp y.aG z.aG
 toDecidableLE:=Classical.decRel _
lemma EA{y z:aS x}{i:Co y.cM.aG}{j:Co z.cM.aG}
  (h:i.1<j.1):(z.cM.gH j).1<(y.cM.gH i).1:=by
 obtain zT | zT:=Rp y z
 all_goals
  rw[z9 (xg.2 (dV zT).symm),
   z9 (fO ..),C4]
  simpa
lemma BI{y z:aS x}{i:rq}(hy:i<y.aG)(hz:i<z.aG):
  mB y.cM i=mB z.cM i:=by
 obtain zT | zT:=Rp y z<;>
  rwa[←dV zT,fO,lz]
lemma xU:St fun y:aS x↦af y.cM:=by
 intro y z h
 dsimp
 rw[←dV h.le]
 exact rz h
lemma pq(y:aS x):af y.cM≤af x:=by
 cases x using aq.ind with | mk z
 rw[rb]
 apply de.pq
 unfold cb cp
 constructor
 all_goals
  rw[bs,Qz,oi]
  intro i hi r hr
  grw [ai.not_le,dt (by simp),P7]
  first | rw[←Uz] | rw[←Ur]
  rw[←Uj]
  apply z6.reflect_lt
  obtain⟨⟨i,wd⟩,rfl⟩:=iv hi
  rw[ji,hJ,jc,←cL _ wd,k5 wd]
  simpa using hr
instance:Sm.{u} (aS x):=by
 refine small_of_injective (β:=Iic x.af) (f:=fun y↦⟨_,pq y⟩) fun y z h↦
  xU.injective ?_
 exact H3 Sv h
def sB(s:Se (aS x)):bo where
 aG:=⨆x:s,x.1.aG
 gH i:=
  haveI H:=(lt_ciSup_iff' Sn).1 i.2
  gH (So H).1.1 ⟨_,by
   rw[←eo]
   exact RX H⟩
 coeff i:=
  haveI H:=(lt_ciSup_iff' Sn).1 i.2
  fq (So H).1.1 i
 cT _ _ h:=EA h
 jG i:=by
  generalize_proofs H
  rw[ne_eq,w7,not_le,←eo]
  exact RX H
@[simp]
lemma BJ(s:Se (aS x)):
  (sB s).aG=⨆x:s,x.1.aG:=
 (rfl)
lemma zA{s:Se (aS x)}{y:aS x}
  {i:rq}(hs:i<(sB s).aG)(hi:i<y.aG):
  mB (sB s) i=mB y.cM i:=by
 have zj:i<⨆x:s,x.1.aG:=by
  rw[←BJ]
  exact hs
 unfold sB
 generalize_proofs _ H _
 rw[bo.w8 zj,←k5 (H ⟨i,zj⟩),
  BI (by
   rw[eo]
   exact H ⟨i,zj⟩) hi]
lemma Ae{s:Se (aS x)}{y:aS x}
  {i:rq}(hs:i<(sB s).aG)(hy:i<y.aG):
  .bl (sB s) i=y.cM.bl i:=by
 refine xb<| funext fun j↦ ?_
 obtain hj | hj:=QZ j i
 ·rw[lz hj,lz hj,zA (hj.trans hs) (hj.trans hy)]
 ·rw[r8 hj,r8 hj]
instance Ml:SupSet (aS x) where
 sSup s:=⟨sB s,fun hi↦by
  have wd:=bo.qV (sB s)▸hi
  obtain⟨⟨y,hy⟩,tj⟩:=(lt_ciSup_iff' Sn).1 wd
  rw[Ae wd tj,zA wd tj,cL _ tj]
 ⟩
lemma Az(s:Se (aS x)):(sSup s).aG=⨆x:s,x.1.aG:=
 bo.qV (sB s)
instance:CompleteSemilatticeSup (aS x) where
 __:=NH
 __:=Ml
 isLUB_sSup s:=⟨
  fun y hy↦by
   rw[←qY,Az]
   exact le_ciSup Sn (⟨y,hy⟩:s),
  fun y hy↦by
   rw[←qY,Az,ciSup_le_iff' Sn]
   intro a
   have ha:=hy a.2
   change a.1.aG≤y.aG at ha
   exact ha⟩
instance OC:CompleteLattice (aS x):=
 completeLatticeOfCompleteSemilatticeSup _
instance:CompleteLinearOrder (aS x) where
 __:=LinearOrder.toBiheytingAlgebra _
 __:=OC
 __:=NH
lemma AX{x y:aq}(h:P8 x≤P8 (x-y)):
  P8 x≤ .mk y:=by
 simpa using ArchimedeanClass.mk_left_le_mk_sub h
lemma zB:
  St fun y:aS x↦P8 (x-y.cM):=by
 intro y z h
 obtain⟨z,hz⟩:=z
 dsimp at*
 induction xH:z.aG using T0 generalizing y z with
 | succ i _ IH=>
  have hi:i<z.aG:=by simp[xH]
  have H:P8 (x-z.bl i)< .mk (x-z):=by
   conv_rhs=>rw[qX xH.le,←sub_sub]
   rw[hz hi]
   apply oB
   rwa[ne_eq,←r6,←hz hi,sA,not_le]
  rw[←jR]at h
  have hy:=h.trans_eq xH
  rw[TJ]at hy
  obtain hy | hy:=hy.eq_or_lt
  ·obtain rfl:=hy▸dV h.le
   exact H
  ·apply(IH _ (bl ⟨z,hz⟩ i).2 (hy.trans_eq _) _).trans H<;>simp[aG,xH]
 | isSuccPrelimit i hi IH=>
  subst xH
  have wd:=hi.add_one_lt h
  apply(IH _ wd _ (bl ⟨z,hz⟩ (y.aG+1)).2 _ _).trans_le
  ·apply AX
   simp_rw[sub_sub_sub_cancel_left,←p5 (_-_)]
   rw[fO]
   rwa[←hz,←gl]
  ·rw[←jR]
   simpa[aG]
  ·simpa
lemma AA{y:aS x}(h:x≠y.cM)(i):
  (x-y.cM).wlog<y.cM.gH i:=by
 obtain⟨i,hi⟩:=i
 have wd:(y.bl i).aG=i:=by simpa using hi.le
 have hy:=wd▸hi
 refine lt_of_lt_of_eq ?_ (xC (CO.1 hi))
 rw[cL _ hi,←fO,qS]
 exact xO (by simpa[SU]) (nX.2<| zB hy)
def Ff (y : aS x) : aS x where
 cM:=y.cM+single (x-y.cM).wlog (x-y.cM).bA
 cL {j} hj:=by
  obtain hx | hx:=P9 x y.cM
  ·simp_all[y.cL]
  obtain⟨y,hy⟩:=y
  induction y using jA with | mk s
  have hr:(x-↑↑s).bA≠0:=by simpa[SU]
  have he:∀i,(x-s).wlog<s.gH i:=by simpa using AA hx
  rw[←bo.nY hr he]at⊢hj
  rw[bo.qV,bo.ly,Qv]at hj
  rw[bo.w8 (by simpa),bo.mm,
   ←bo.qW,bo.yF hj]
  split_ifs with h
  ·subst h
   simpa [br] using
        (Lt (b:=x-↑↑s=0)
          (bo.mL s (x-↑↑s).bA (x-↑↑s).wlog hr he))
  ·have hj:j<s.aG:=hj.lt_of_ne h
   rw[bo.qW,←hy (by simpa),k5 (by simpa),bo.iF hj]
   simp only[bo.tN]
   rw[bo.pn s ⟨j,hj⟩ _ _ hr he]
lemma s7{y:aS x}(h:x≠y.cM):
  (Ff y).aG=y.aG+1:=by
 have h':¬x-y.cM=0:=by rwa[SU]
 apply g9
 ·intro i hi
  obtain⟨⟨i,hi⟩,rfl⟩:=iv hi
  exact AA h _
 ·rwa[ne_eq,ru]
variable(x)in
lemma oR:(⊤:aS x).cM=x:=by
 by_contra! h
 apply(le_top (a:=Ff ⊤)).not_gt
 rw[←jR,s7 h.symm,Qv]
instance:SuccOrder (aS x):=
 .ofCore Ff (by
  intro y hy z
  rw[isMax_iff_eq_top]at hy
  rw[←jR,←qY,s7,QO]
  contrapose hy
  rwa[←xg,←jF,oR,Q0]
 ) (by simp[Ff,oR])
lemma Af(y:aS x):
  (succ y).cM.mB y.aG=(x-y.cM).br:=by
 obtain rfl | hy:=eq_top_or_lt_top y
 ·rw[succ_top,oR,o1]
  ·simp
  ·rfl
 ·rw[cL]
  ·rw[←fO,dV]
   exact le_succ y
  ·exact lt_succ_of_not_isMax hy.not_isMax
end aS
variable{x y:aq}
def aH(x:aq):ag:=
 (⊤:aS x).cM
@[simp]
lemma bR(x:aq):x.aH=x:=
 aS.oR x
@[simp]
lemma aS.xh(x:aq):(⊤:aS x).cM=x.aH:=
 (rfl)
@[simp]
lemma _root_.ag.mo(x:ag):
  x.aB.aH=x:=by
 apply ag.nB.injective
 rw[bR]
def rA:aq≃o ag:=
 .symm {
  toFun:=ag.aB
  invFun:=aH
  left_inv:=ag.mo
  right_inv:=bR
  map_rel_iff':=ag.s6
 }
lemma ps:St aH:=
 rA.strictMono
@[simp]
lemma p9:aH x≤aH y↔x≤y:=
 ps.le_iff_le
@[simp]
lemma jS:aH x=aH y↔x=y:=
 ps.injective.eq_iff
lemma rQ{x:aq}{y:ag}
  (h:y.aB=x):aH x=y:=by
 rw[←h,y.mo]
@[simp]
lemma mM(r:ℝ):aH r= .single 0 r:=
 rQ (by simp)
@[simp]
lemma xi(q:ℚ):aH q= .single 0 q:=
 by rw[←Uo];exact mM q
@[simp]
lemma xj(n:ℕ):aH n= .single 0 n:=
 by rw[←UG];exact mM n
@[simp]
lemma zC:aH 0=0:=by
 simpa using xj 0
end aq
end
namespace aq
open Set
def coeff(x:aq):aq→ℝ:=
 x.aH.coeff
@[simp]
lemma cU(x:aq):x.aH.coeff=x.coeff:=
 (rfl)
@[simp]
lemma _root_.ag.AY(x:ag):
  x.aB.coeff=x.coeff:=by
 simp[coeff]
def support(x:aq):Se aq:=
 x.aH.support
@[simp]
lemma fe(x:aq):x.coeff.support=x.support:=
 (rfl)
@[simp]
lemma bG(x:aq):x.aH.support=x.support:=
 (rfl)
@[simp]
lemma _root_.ag.tO(x:ag):
  x.aB.support=x.support:=by
 simp[support]
lemma kg(x:aq):x.support.WellFoundedOn (fun a b↦a>b):=
 x.aH.kg
instance(x:aq.{u}):Sm.{u} x.support:=
 inferInstanceAs (Sm (ag.support _))
instance(x:aq):WellFoundedGT x.support:=
 inferInstanceAs (WellFoundedGT (ag.support _))
def aG(x:aq):rq:=
 x.aH.aG
@[simp]
lemma cv{x i:aq}:i∈x.support↔x.coeff i≠0:=
 (Iff.rfl)
lemma en{x i:aq}:i∉x.support↔x.coeff i=0:=
 cv.not_left
@[simp]
lemma r9(x:aq):x.aH.aG=x.aG:=
 (rfl)
lemma aS.BK(x:aq):(⊤:aS x).aG=x.aG:=by
 rw[aS.eo,aS.xh,r9]
@[simp]
lemma _root_.ag.FI(x:ag):
  x.aB.aG=x.aG:=by
 simp[aG]
def al(x i:aq):aq:=
 x.aH.b2 i
@[simp]
lemma cV(x i:aq):
  (x.al i).aH=x.aH.b2 i:=by
 simp[al]
@[simp]
lemma _root_.ag.kG(x:ag)(i:aq):
  x.b2 i=x.aB.al i:=by
 simp[al]
lemma coeff_trunc(x i:aq):
  (x.al i).coeff=fun j↦if i<j then x.coeff j else 0:=by
 unfold coeff
 aesop
@[simp]
lemma a6{x i j:aq}(h:i<j):
  (x.al i).coeff j=x.coeff j:=by
 rw[coeff_trunc]
 exact QV h
@[simp]
lemma cw(x i:aq):(x.al i).support=x.support∩If i:=by
 ext j;simp[cv,coeff_trunc,RK]
lemma sC{x i:aq}:
  x.al i=x↔∀j∈x.support,i<j:=by
 nth_rw 2 [←bR x]
 rw[al,ag.jF]
 exact ag.p6
alias ⟨_,g3⟩:=sC
lemma lH{x i j:aq}(h:i≤j)
  (H:∀k,i<k→k≤j→x.coeff k=0):x.al i=x.al j:=by
 simpa[←cV]using x.aH.lH h H
open ag in
lemma aS.AZ{x:aq}(y:aS x):
  y.cM.aB∈Fg x.al:=by
 rw[←dV (y:=y) le_top,fO,xh]
 obtain⟨z,hz⟩:=t6 x.aH y.aG
 rw[←hz]
 simp
end aq
namespace aq
open Set Order
instance yK(x:aq.{u})(a:aa.{u}):
  Sm.{u} {z:aq | z.af<a∧z<x}:=
 QP (s:={z:aq | z.af<a}) (fun _ hz↦hz.1)
instance yM(x:aq.{u})(a:aa.{u}):
  Sm.{u} {z:aq | z.af<a∧x<z}:=
 QP (s:={z:aq | z.af<a}) (fun _ hz↦hz.1)
def ab(x:aq.{u})(a:aa.{u}):aq.{u}:=
 (Ue (Ug {z | z.af<a∧z<x} {z | z.af<a∧x<z}) (fun _ hz _ hw↦hz.2.trans hw.2))
lemma gv(x:aq.{u})(a:aa.{u}):
  ab x a=
   (Ue (Ug {z | z.af<a∧z<x} {z | z.af<a∧x<z}) (fun _ hz _ hw↦hz.2.trans hw.2)):=by
 unfold ab
 rfl
lemma ey{x z:aq.{u}}{a:aa.{u}}
  (hz:z.af<a)(sT:z<x):z<ab x a:=by
 unfold ab
 exact bQ ⟨hz,sT⟩
lemma fo{x z:aq.{u}}{a:aa.{u}}
  (hz:z.af<a)(FB:x<z):ab x a<z:=by
 unfold ab
 exact bD ⟨hz,FB⟩
lemma m2(a:aa.{u}):
  Monotone (fun x:aq.{u}↦ab x a):=by
 intro x y ti
 unfold ab
 apply wL.mpr
 constructor
 ·intro z hz
  exact ey hz.1 (hz.2.trans_le ti)
 ·intro z hz
  exact fo hz.1 (ti.trans_lt hz.2)
lemma kQ{x y z:aq.{u}}{a:aa.{u}}
  (ti:x≤y)(zT:y≤z)
  (h:ab x a=ab z a):
  ab y a=ab x a:=by
 apply PV
 ·exact(m2 a zT).trans_eq h.symm
 ·exact m2 a ti
lemma bO(x:aq.{u})(a:aa.{u}):
  (ab x a).af≤a:=by
 unfold ab
 apply jW.trans
 apply max_le
 all_goals
  apply RV
  rintro _ ⟨z,hz,rfl⟩
  exact QO.mpr hz.1
lemma aE(x:aq.{u})(a:aa.{u}):
  (ab x a).af≤x.af:=by
 unfold ab
 exact cS (fun _ hz↦hz.2) (fun _ hz↦hz.2)
lemma aJ(x:aq.{u}){a:aa.{u}}
  (ha:a≤x.af):(ab x a).af=a:=by
 apply(bO x a).antisymm
 by_contra h
 have hb:(ab x a).af<a:=QA h
 rcases Qw (ab x a) x with hx | hx | hx
 ·exact(ey hb hx).false
 ·exact(ha.trans_eq (H3 af hx).symm).not_gt hb
 ·exact(fo hb hx).false
lemma bV(x:aq.{u}){a:aa.{u}}
  (ha:x.af≤a):ab x a=x:=by
 by_contra h
 have hb:(ab x a).af<x.af:=by
  unfold ab at h⊢
  exact g5 (fun _ hz↦hz.2) (fun _ hz↦hz.2) h
 have Ag:=hb.trans_le ha
 rcases Qw (ab x a) x with hx | hx | hx
 ·exact(ey Ag hx).false
 ·exact h hx
 ·exact(fo Ag hx).false
@[simp]
lemma aZ(x:aq.{u}):
  ab x x.af=x:=
 bV x L2
lemma cB{x z:aq.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hz:z.af<a):
  z<ab x a↔z<x:=by
 refine⟨fun h↦ ?_,ey hz⟩
 rcases Qw z x with hx | hx | hx
 ·exact hx
 ·exact QG ((hz.trans_le ha).ne (H3 af hx))
 ·exact QG ((fo hz hx).not_gt h)
lemma du{x z:aq.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hz:z.af<a):
  ab x a<z↔x<z:=by
 refine⟨fun h↦ ?_,fo hz⟩
 rcases Qw x z with hx | hx | hx
 ·exact hx
 ·exact QG ((hz.trans_le ha).ne (H3 af hx.symm))
 ·exact QG ((ey hz hx).not_gt h)
lemma aR(x:aq.{u})
  {a b:aa.{u}}(hab:a≤b)(hb:b≤x.af):
  ab (ab x b) a=ab x a:=by
 have hL:{z:aq | z.af<a∧z<ab x b}=
   {z:aq | z.af<a∧z<x}:=by
  ext z
  exact SA (fun hz↦cB hb (hz.trans_le hab))
 have hR:{z:aq | z.af<a∧ab x b<z}=
   {z:aq | z.af<a∧x<z}:=by
  ext z
  exact SA (fun hz↦du hb (hz.trans_le hab))
 change(Ue (Ug {z | z.af<a∧z<ab x b} {z | z.af<a∧ab x b<z}) (fun _ hz _ hw↦hz.2.trans hw.2))=
  (Ue (Ug {z | z.af<a∧z<x} {z | z.af<a∧x<z}) (fun _ hz _ hw↦hz.2.trans hw.2))
 congr 1
 rw[hL,hR]
lemma b3(x:aq.{u})
  {a b:aa.{u}}(hab:a<b)(hb:b≤x.af):
  ab x a<ab x b↔ab x a<x:=
 cB hb
  ((bO x a).trans_lt hab)
lemma rR{a b:aa.{u}}(hab:a≤b):
  ab b.aB a=a.aB:=by
 have hL:∀z:aq.{u},z.af<a∧z<b.aB→z<a.aB:=by
  intro z hz
  exact z.qB.trans_lt (aa.aB.lt_iff_lt.mpr hz.1)
 have hR:∀z:aq.{u},z.af<a∧b.aB<z→a.aB<z:=by
  intro z hz
  exact(aa.aB.monotone hab).trans_lt hz.2
 have he:=aJ b.aB (by simpa using hab)
 by_contra h
 have ht : (ab b.aB a).af < a.aB.af := by
  change((Ue (Ug {z | z.af<a∧z<b.aB} {z | z.af<a∧b.aB<z}) (fun _ hz _ hw↦hz.2.trans hw.2))).af<_
  exact g5 hL hR h
 simp[he]at ht
lemma gW{s t:Se aq.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  {z:aq.{u}}(hz:z<(Ue (Ug s t) H))(hb:z.af<((Ue (Ug s t) H)).af):
  ∃y∈s,z≤y:=by
 by_contra h
 have hL:∀y∈s,y<z:=by
  intro y hy
  exact QA (fun BX↦h ⟨y,hy,BX⟩)
 have hR:∀y∈t,z<y:=fun y hy↦hz.trans (bD hy)
 exact hb.not_ge (cS hL hR)
lemma j0{s t:Se aq.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}
  {z:aq.{u}}(hz:((Ue (Ug s t) H))<z)(hb:z.af<((Ue (Ug s t) H)).af):
  ∃y∈t,y≤z:=by
 by_contra h
 have hL:∀y∈s,y<z:=fun y hy↦(bQ hy).trans hz
 have hR:∀y∈t,z<y:=by
  intro y hy
  exact QA (fun zT↦h ⟨y,hy,zT⟩)
 exact hb.not_ge (cS hL hR)
lemma bW{s t:Se aq.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀x∈s,∀y∈t,x<y}{x:aq.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z):
  ab x ((Ue (Ug s t) H)).af=(Ue (Ug s t) H):=by
 let u:aq.{u}:=(Ue (Ug s t) H)
 have ha:u.af≤x.af:=cS hL hR
 have OD:∀z:aq.{u},z.af<u.af∧z<x→z<u:=by
  intro z hz
  by_contra h
  have Mm:u≤z:=Qg h
  have Mn:∀w∈s,w<z:=fun w hw↦(bQ hw).trans_le Mm
  have Mo:∀w∈t,z<w:=fun w hw↦hz.2.trans (hR w hw)
  exact hz.1.not_ge (cS Mn Mo)
 have OE:∀z:aq.{u},z.af<u.af∧x<z→u<z:=by
  intro z hz
  by_contra h
  have Mp:z≤u:=Qg h
  have Mn:∀w∈s,w<z:=fun w hw↦(hL w hw).trans hz.2
  have Mo:∀w∈t,z<w:=fun w hw↦Mp.trans_lt (bD hw)
  exact hz.1.not_ge (cS Mn Mo)
 have he:(ab x u.af).af=u.af:=
  aJ x ha
 by_contra h
 have ht:(ab x u.af).af<u.af:=by
  unfold ab
  exact g5 OD OE h
 exact ht.ne he
open ah in
lemma _root_.ah.de.cO{x y:ah.{u}}
  [U6 x][U6 y](h:ah.de x y):
  ab (mk x) (mk y).af=mk y:=by
 have hn:U6 (Ue (Ug (Uh .left y) (Uh .right y)) (by first | trivial | assumption | aesop)):=by simpa only[ah.tR]using
  (Q5:U6 y)
 have he:=ph (s:=(Uh .left y)) (t:=(Uh .right y)) (H:=hn)
 simp only[ah.tR]at he
 have hL:∀z∈Fg (fun z:(Uh .left y)↦
   @mk z.1 (Ui z.2)),z< mk x:=by
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  have:=Ui hz
  rw[QK,bd]
  exact h.1 z hz
 have hR:∀z∈Fg (fun z:(Uh .right y)↦
   @mk z.1 (Ui z.2)),mk x<z:=by
  rintro _ ⟨⟨z,hz⟩,rfl⟩
  have:=Ui hz
  rw[QK,bd]
  exact h.2 z hz
 have ht:=bW (H:=fun z hz w hw↦
  (hL z hz).trans (hR w hw)) hL hR
 simpa only[←he]using ht
lemma bY{x y:aq.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hL:ab x a≤y)(hR:y≤x):
  ab y a=ab x a:=by
 have hi:ab (ab x a) a=ab x a:=
  aR x L2 ha
 exact(kQ hL hR hi).trans hi
lemma bz{x y:aq.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hL:x≤y)(hR:y≤ab x a):
  ab y a=ab x a:=by
 have hi:ab (ab x a) a=ab x a:=
  aR x L2 ha
 exact kQ hL hR hi.symm
lemma pD{x y:aq.{u}}
  (hy:y.af<x.af)(pB:y<x):
  ∃a<x.af,y≤ab x a∧ab x a<x:=by
 have Fh:∀b:aa.{u},∀y:aq.{u},y.af=b→
   b<x.af→y<x→
   ∃a<x.af,y≤ab x a∧ab x a<x:=by
  intro b
  induction b using aa.lt_wf.induction with
  | h b ih=>
   intro y Ev hb pB
   have hu:(ab x b).af=b:=aJ x hb.le
   rcases Qw (ab x b) x with hx | hx | hx
   ·refine⟨b,hb, ?_,hx⟩
    by_contra h
    have Mq:ab y b=ab x b:=
     bY hb.le (le_of_not_ge h) pB.le
    have KI:ab y b=y:=by
     rw[←Ev]
     exact aZ y
    exact h (KI.symm.trans Mq).le
   ·exact QG (hb.ne (hu.symm.trans (H3 af hx)))
   ·have NI:y<ab x b:=pB.trans hx
    let z:aq.{u}:=(Ue (Ug {y} {ab x b}) (by simpa using NI))
    have BX:y<z:=bQ (QY y)
    have Mp:z<ab x b:=
     bD (QY _)
    have uT:z.af<b:=
     dw Ev hu NI
    have sT:z<x:=(cB hb.le uT).mp Mp
    obtain⟨a,ha,Jk,Mr⟩:=ih z.af uT z rfl (uT.trans hb) sT
    exact⟨a,ha,BX.le.trans Jk,Mr⟩
 exact Fh y.af y rfl hy pB
lemma gD{x y:aq.{u}}
  (hy:y.af<x.af)(ti:x<y):
  ∃a<x.af,x<ab x a∧ab x a≤y:=by
 have Fh:∀b:aa.{u},∀y:aq.{u},y.af=b→
   b<x.af→x<y→
   ∃a<x.af,x<ab x a∧ab x a≤y:=by
  intro b
  induction b using aa.lt_wf.induction with
  | h b ih=>
   intro y Ev hb ti
   have hu:(ab x b).af=b:=aJ x hb.le
   rcases Qw (ab x b) x with hx | hx | hx
   ·have NJ:ab x b<y:=hx.trans ti
    let z:aq.{u}:=(Ue (Ug {ab x b} {y}) (by simpa using NJ))
    have Mm:ab x b<z:=bQ (QY _)
    have BX:z<y:=bD (QY _)
    have uT:z.af<b:=
     dw hu Ev NJ
    have FB:x<z:=(du hb.le uT).mp Mm
    obtain⟨a,ha,Gx,Ms⟩:=ih z.af uT z rfl (uT.trans hb) FB
    exact⟨a,ha,Gx,Ms.trans BX.le⟩
   ·exact QG (hb.ne (hu.symm.trans (H3 af hx)))
   ·refine⟨b,hb,hx, ?_⟩
    by_contra h
    have Mq:ab y b=ab x b:=
     bz hb.le ti.le (le_of_not_ge h)
    have KI:ab y b=y:=by
     rw[←Ev]
     exact aZ y
    exact h (KI.symm.trans Mq).ge
 exact Fh y.af y rfl hy ti
@[simp]
lemma uU(x:aq.{u}):ab x 0=0:=by
 apply cK.mp
 exact PV (bO x 0) QW
end aq
namespace aq
open Set
def ao(x:aq.{u}):Se aq.{u}:=
 {z | ∃a<x.af,ab x a=z∧z<x}
def aj(x:aq.{u}):Se aq.{u}:=
 {z | ∃a<x.af,ab x a=z∧x<z}
lemma bZ{x z:aq.{u}}:z∈ao x↔
  ∃a<x.af,ab x a=z∧z<x:=by
 unfold ao
 rfl
lemma bq{x z:aq.{u}}:z∈aj x↔
  ∃a<x.af,ab x a=z∧x<z:=by
 unfold aj
 rfl
lemma ay{x z:aq.{u}}(hz:z∈ao x):
  z.af<x.af:=by
 obtain⟨a,ha,rfl,_⟩:=bZ.mp hz
 exact(bO x a).trans_lt ha
lemma aw{x z:aq.{u}}(hz:z∈aj x):
  z.af<x.af:=by
 obtain⟨a,ha,rfl,_⟩:=bq.mp hz
 exact(bO x a).trans_lt ha
instance(x:aq.{u}):Sm.{u} (ao x):=
 QP (s:={z:aq | z.af<x.af})
  (fun _ hz↦ay hz)
instance(x:aq.{u}):Sm.{u} (aj x):=
 QP (s:={z:aq | z.af<x.af})
  (fun _ hz↦aw hz)
lemma aU(x:aq.{u}):
  ∀y∈ao x,∀z∈aj x,y<z:=by
 intro y hy z hz
 exact(bZ.mp hy).choose_spec.2.2.trans
  (bq.mp hz).choose_spec.2.2
lemma aW(x:aq.{u}):
  (Ue (Ug (ao x) (aj x)) (aU x))=x:=by
 apply lk
 ·intro z hz
  exact(bZ.mp hz).choose_spec.2.2
 ·intro z hz
  exact(bq.mp hz).choose_spec.2.2
 ·intro y hL hR
  by_contra h
  have hy:y.af<x.af:=QA h
  rcases Qw y x with pB | pB | pB
  ·obtain⟨a,ha,OF,Mr⟩:=pD hy pB
   exact(hL _ (bZ.mpr ⟨a,ha,rfl,Mr⟩)).not_ge OF
  ·exact hy.ne (H3 af pB)
  ·obtain⟨a,ha,Gx,Jl⟩:=gD hy pB
   exact(hR _ (bq.mpr ⟨a,ha,rfl,Gx⟩)).not_ge Jl
lemma cr(x:aq.{u})(o:aa.{u}):
  x.af≤o↔(∀z∈ao x,z.af<o)∧
   (∀z∈aj x,z.af<o):=by
 constructor
 ·intro h
  exact⟨fun _ hz↦(ay hz).trans_le h,
   fun _ hz↦(aw hz).trans_le h⟩
 ·rintro⟨hL,hR⟩
  have ht:=jW (s:=ao x) (t:=aj x)
   (H:=aU x)
  rw[aW]at ht
  apply ht.trans
  apply max_le
  ·apply RV
   rintro _ ⟨z,hz,rfl⟩
   exact QO.mpr (hL z hz)
  ·apply RV
   rintro _ ⟨z,hz,rfl⟩
   exact QO.mpr (hR z hz)
lemma an{x z:aq.{u}}:
  z∈ao x↔ab x z.af=z∧z<x:=by
 constructor
 ·intro hz
  obtain⟨a,ha,he,hl⟩:=bZ.mp hz
  have hb:z.af=a:=by
   rw[←he,aJ x ha.le]
  exact⟨hb.symm▸he,hl⟩
 ·rintro⟨he,hl⟩
  have hb:z.af≤x.af:=by
   have ht:=aE x z.af
   rwa[he]at ht
  have zU:z.af<x.af:=by
   apply hb.lt_of_ne
   intro h
   rw[h,aZ]at he
   exact hl.ne he.symm
  exact bZ.mpr ⟨z.af,zU,he,hl⟩
lemma cj{x:aq.{u}}(hx:0<x):0∈ao x:=by
 exact an.mpr ⟨by simp,hx⟩
lemma bh{x z:aq.{u}}(hx:0<x)
  (hz:z∈ao x):0≤z:=by
 obtain hb | hb:=P9 z.af 0
 ·rw[cK.mp hb]
 ·have zU:(0:aq.{u}).af<z.af:=by
   simpa only[d3]using
    (Rb.trans_le (aa.one_le_iff_ne_zero.mpr hb))
  have ht:=ey zU hx
  rw[(an.mp hz).1]at ht
  exact ht.le
lemma ak{x z:aq.{u}}:
  z∈aj x↔ab x z.af=z∧x<z:=by
 constructor
 ·intro hz
  obtain⟨a,ha,he,hl⟩:=bq.mp hz
  have hb:z.af=a:=by
   rw[←he,aJ x ha.le]
  exact⟨hb.symm▸he,hl⟩
 ·rintro⟨he,hl⟩
  have hb:z.af≤x.af:=by
   have ht:=aE x z.af
   rwa[he]at ht
  have zU:z.af<x.af:=by
   apply hb.lt_of_ne
   intro h
   rw[h,aZ]at he
   exact hl.ne he
  exact bq.mpr ⟨z.af,zU,he,hl⟩
lemma b6{x y z:aq.{u}}
  (ti:ab x y.af=y)
  (zT:ab y z.af=z):ab x z.af=z:=by
 have hy:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[ti]at ht
 have hz:z.af≤y.af:=by
  have ht:=aE y z.af
  rwa[zT]at ht
 have ht:=aR x hz hy
 rw[ti,zT]at ht
 exact ht.symm
lemma aT{x y:aq.{u}}
  (h:ab x y.af=y):ao y⊆ao x:=by
 have hb:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[h]at ht
 intro z hz
 apply an.mpr
 refine⟨b6 h (an.mp hz).1, ?_⟩
 apply(cB hb (ay hz)).mp
 rw[h]
 exact(an.mp hz).2
lemma aA{x y:aq.{u}}
  (h:ab x y.af=y):aj y⊆aj x:=by
 have hb:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[h]at ht
 intro z hz
 apply ak.mpr
 refine⟨b6 h (ak.mp hz).1, ?_⟩
 apply(du hb (aw hz)).mp
 rw[h]
 exact(ak.mp hz).2
lemma eS{x y z:aq.{u}}
  (hp:ab x y.af=y)(hz:z∈ao x)
  (hb:z.af≤y.af)(BX:z<y):z∈ao y:=by
 have Ev:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[hp]at ht
 have ht:=aR x hb Ev
 rw[hp,(an.mp hz).1]at ht
 exact an.mpr ⟨ht,BX⟩
lemma eN{x y z:aq.{u}}
  (hp:ab x y.af=y)(hz:z∈aj x)
  (hb:z.af≤y.af)(zT:y<z):z∈aj y:=by
 have Ev:y.af≤x.af:=by
  have ht:=aE x y.af
  rwa[hp]at ht
 have ht:=aR x hb Ev
 rw[hp,(ak.mp hz).1]at ht
 exact ak.mpr ⟨ht,zT⟩
lemma a7{x z w:aq.{u}}
  (hz:z∈ao x)(HK:z≤w)(FJ:w≤x):z.af≤w.af:=by
 have hp:=(an.mp hz).1
 have ht:=bY
  (ay hz).le (by rwa[hp]) FJ
 have hb:=aE w z.af
 rw[ht,hp]at hb
 exact hb
open ah in
lemma ea{x y:aq.{u}}
  (h:ab x y.af=y):ab (-x) y.af=-y:=by
 have he:=dD (s:=ao y) (t:=aj y)
  (H:=aU y)
 generalize_proofs at he
 rw[aW]at he
 let g:ah.{u}:=(Ue (Ug (out '' ao y) (out '' aj y)) (by first | trivial | assumption | aesop))
 have:ai g:=by assumption
 change y=mk g at he
 have hf:de x.out g:=by
  constructor
  ·intro z hz
   change z∈(Uh .left ((Ue (Ug (out '' ao y) (out '' aj y)) (by first | trivial | assumption | aesop)):ah))at hz
   rw[bn]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have sT:=(an.mp (aT h hz)).2
   rw[←bd,out_eq,out_eq]
   exact sT.not_ge
  ·intro z hz
   change z∈(Uh .right ((Ue (Ug (out '' ao y) (out '' aj y)) (by first | trivial | assumption | aesop)):ah))at hz
   rw[bc]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have FB:=(ak.mp (aA h hz)).2
   rw[←bd,out_eq,out_eq]
   exact FB.not_ge
 have ht:=hf.neg.cO
 simpa only[Ec,←he,out_eq,bg]using ht
lemma mq(x:aq.{u})(a:aa.{u}):
  ab (-x) a=-ab x a:=by
 rcases Rp a x.af with ha | ha
 ·have hp:ab x (ab x a).af=ab x a:=by
   rw[aJ x ha]
  have ht:=ea hp
  rwa[aJ x ha]at ht
 ·rw[bV x ha,
   bV (-x) (by simpa only[bg]using ha)]
lemma cx{x z:aq.{u}}:
  -z∈ao (-x)↔z∈aj x:=by
 rw[an,ak,bg,mq]
 simp only[neg_inj,R4]
lemma c6{x z:aq.{u}}:
  -z∈aj (-x)↔z∈ao x:=by
 rw[an,ak,bg,mq]
 simp only[neg_inj,R4]
lemma nZ(x:aq.{u}):ao (-x)=(-·)'' aj x:=by
 ext z
 constructor
 ·intro hz
  refine⟨-z, ?_,Qn z⟩
  exact(cx (x:=x) (z:=-z)).mp (by simpa using hz)
 ·rintro⟨z,hz,rfl⟩
  exact cx.mpr hz
lemma dL(x:aq.{u}):aj (-x)=(-·)'' ao x:=by
 ext z
 constructor
 ·intro hz
  refine⟨-z, ?_,Qn z⟩
  exact(c6 (x:=x) (z:=-z)).mp (by simpa using hz)
 ·rintro⟨z,hz,rfl⟩
  exact c6.mpr hz
lemma fP{x y:aq.{u}}
  (hb:x.af=y.af)(hR:aj x=aj y):x=y:=by
 have Fh:∀{x y:aq.{u}},x.af=y.af→
   aj x=aj y→¬x<y:=by
  intro x y hb hR ti
  let z:aq.{u}:=(Ue (Ug {x} {y}) (by simpa using ti))
  have FB:x<z:=bQ (QY x)
  have BX:z<y:=bD (QY y)
  have uT:z.af<x.af:=
   dw rfl hb.symm ti
  obtain⟨a,ha,Gx,Ms⟩:=gD uT FB
  have hr:ab x a∈aj x:=
   bq.mpr ⟨a,ha,rfl,Gx⟩
  rw[hR]at hr
  have KI:=(bq.mp hr).choose_spec.2.2
  exact((KI.trans_le Ms).trans BX).false
 exact PV (Qg (Fh hb.symm hR.symm)) (Qg (Fh hb hR))
@[simp]
lemma zD:ao (0:aq.{u})=∅:=by
 apply S5.mpr
 intro z hz
 simpa using ay hz
@[simp]
lemma yN:aj (0:aq.{u})=∅:=by
 apply S5.mpr
 intro z hz
 simpa using aw hz
end aq
namespace aq
open Ordinal
def ax(x:aq.{u}):aa.{u}:=
 Uf (typeLT {i:x.af.val.ToType |
  ab x (Uf i.toOrd.1)<x})
lemma sD(x:aq.{u}):
  ax x=Uf (typeLT {i:x.af.val.ToType |
   ab x (Uf i.toOrd.1)<x}):=by
 unfold ax
 rfl
lemma m3{x:aq.{u}}{b:aa.{u}}
  (hb:x.af=b):
  ax x=Uf (typeLT {i:b.val.ToType |
   ab x (Uf i.toOrd.1)<x}):=by
 subst b
 exact sD x
@[simp]
lemma xV(b:aa.{u}):ax b.aB=b:=by
 rw[m3 (sW b)]
 have hs:{i:b.val.ToType | ab b.aB (Uf i.toOrd.1)<
   b.aB}=Set.univ:=by
  apply Set.eq_univ_of_forall
  intro i
  have hi:Uf i.toOrd.1<b:=Uf.lt_iff_lt.mpr (CO.1 i.toOrd.2)
  change ab b.aB (Uf i.toOrd.1)<b.aB
  rw[rR hi.le]
  exact aa.aB.lt_iff_lt.mpr hi
 rw[hs,(OrderIso.Set.univ).ordinalType_congr,Qt,Uy]
lemma fA(x:aq.{u}){a:aa.{u}}
  (ha:a≤x.af):
  ax (ab x a)=Uf (typeLT {i:a.val.ToType |
   ab x (Uf i.toOrd.1)<x}):=by
 rw[m3 (aJ x ha)]
 have hs:{i:a.val.ToType |
   ab (ab x a) (Uf i.toOrd.1)<
    ab x a}=
   {i:a.val.ToType | ab x (Uf i.toOrd.1)<x}:=by
  ext i
  have hi:Uf i.toOrd.1<a:=Uf.lt_iff_lt.mpr (CO.1 i.toOrd.2)
  change ab (ab x a) (Uf i.toOrd.1)<
   ab x a↔ab x (Uf i.toOrd.1)<x
  rw[aR x hi.le ha,
   b3 x hi ha]
 rw[hs]
lemma es (x : aq.{u}) {a : aa.{u}}
  (ha:a≤x.af):ax (ab x a)≤ax x:=by
 rw[fA x ha,sD]
 apply Uf.monotone
 let f : {i : a.val.ToType | ab x (Uf i.toOrd.1) < x} →
   {i:x.af.val.ToType | ab x (Uf i.toOrd.1)<x}:=
  fun i↦⟨AP ⟨i.1.toOrd.1,CO.2<|
   (CO.1 i.1.toOrd.2).trans_le (Uk.monotone ha)⟩,by
     change ab x
          (Uf ((AP _).toOrd.1))<x
     simpa only[Qs,Qm,SL]using i.2⟩
 have hf:St f:=by
  intro i j hij
  change AP _<AP _
  apply AP.strictMono
  exact AP.symm.strictMono hij
 exact(Re f hf).ordinal_type_le
lemma ct (x : aq.{u}) {a : aa.{u}}
  (ha:a<x.af)(hl:ab x a<x):
  ax (ab x a)<ax x:=by
 rw[fA x ha.le,sD]
 apply Uf.lt_iff_lt.mpr
 let j:{i:x.af.val.ToType |
   ab x (Uf i.toOrd.1)<x}:=
  ⟨AP ⟨a.val,Uk.strictMono ha⟩,by
    change ab x (Uf ((AP _).toOrd.1))<x
    simpa only[Qs,Qm,Uy]using hl⟩
 let f : {i : a.val.ToType | ab x (Uf i.toOrd.1) < x} →
   Co j:=fun i↦⟨⟨AP ⟨i.1.toOrd.1,CO.2<|
    (CO.1 i.1.toOrd.2).trans (Uk.strictMono ha)⟩,by
          change ab x (Uf ((AP _).toOrd.1))<x
          simpa only[Qs,Qm,
           SL]using i.2⟩,by
            change AP _<AP _
            exact AP.strictMono (CO.1 i.1.toOrd.2)⟩
 have hf:St f:=by
  intro i k KJ
  change AP _<AP _
  apply AP.strictMono
  exact AP.symm.strictMono KJ
 exact((Re f hf).ordinal_type_le.trans_eq
  (Te j)).trans_lt (T7 _ j)
lemma cW (x : aq.{u}) (o : aa.{u}) :
  ax x≤o↔∀a<x.af,ab x a<x→
   ax (ab x a)<o:=by
 refine⟨fun h a ha hl↦(ct x ha hl).trans_le h, ?_⟩
 intro h
 by_contra ho
 have OG:o.val<typeLT {i:x.af.val.ToType |
   ab x (Uf i.toOrd.1)<x}:=by
  simpa only[sD,Ul]using
   Uk.strictMono (QA ho)
 obtain⟨i,hi⟩:=Ordinal.typein_surj (· <·) OG
 let a:aa.{u}:=Uf i.1.toOrd.1
 have ha:a<x.af:=Uf.lt_iff_lt.mpr (CO.1 i.1.toOrd.2)
 have hl:ab x a<x:=i.2
 let f:Co i→{j:a.val.ToType |
   ab x (Uf j.toOrd.1)<x}:=fun k↦
  ⟨AP ⟨k.1.1.toOrd.1,
    AP.symm.strictMono k.2⟩,by
     change ab x (Uf ((AP _).toOrd.1))<x
     simpa only[Qs,Qm,
          SL]using k.1.2⟩
 have hf:St f:=by
  intro j k Mi
  change AP _<AP _
  apply AP.strictMono
  exact AP.symm.strictMono Mi
 have he:o.val≤typeLT {j:a.val.ToType |
   ab x (Uf j.toOrd.1)<x}:=by
  rw[←hi,←Te i]
  exact(Re f hf).ordinal_type_le
 have hb:o≤ax (ab x a):=by
  rw[fA x ha.le]
  exact Uf.monotone he
 exact(h a ha hl).not_ge hb
lemma cX{x:aq.{u}}{o:aa.{u}}
  (ho:o<ax x):∃z∈ao x,o≤ax z:=by
 by_contra h
 have hb:ax x≤o:=by
  apply(cW x o).mpr
  intro a ha hl
  apply QA
  intro hg
  exact h ⟨_,bZ.mpr ⟨a,ha,rfl,hl⟩,hg⟩
 exact ho.not_ge hb
lemma jj{x y:aq.{u}}{a:aa.{u}}
  (ha:a≤x.af)(hL:ab x a≤y)(hR:y≤x):
  ax (ab x a)≤ax y:=by
 have he:ab y a=ab x a:=
  bY ha hL hR
 have Jl:a≤y.af:=by
  rw[←aJ x ha,←he]
  exact aE y a
 rw[←he]
 exact es y Jl
lemma b5{x z:aq.{u}}(hz:z∈ao x):
  ax z<ax x:=by
 obtain⟨a,ha,rfl,hl⟩:=bZ.mp hz
 exact ct x ha hl
@[simp]
lemma hO:ax (0:aq.{u})=0:=by
 simpa using xV (0:aa.{u})
end aq
namespace aq
open Set Order
def aX(x:aq.{u}):aq.{u}:=
 (Ue (Ug {x} (aj x)) (by
   intro z hz y hy
   obtain rfl:=Qf.mp hz
   exact(bq.mp hy).choose_spec.2.2))
def aP(x:aq.{u}):aq.{u}:=
 (Ue (Ug (ao x) {x}) (by
   intro z hz y hy
   obtain rfl:=Qf.mp hy
   exact(bZ.mp hz).choose_spec.2.2))
lemma nC (x:aq.{u}):aX x=
  (Ue (Ug {x} (aj x)) (by
    intro z hz y hy
    obtain rfl:=Qf.mp hz
    exact(bq.mp hy).choose_spec.2.2)):=by
 unfold aX
 rfl
lemma mN(x:aq.{u}):aP x=
  (Ue (Ug (ao x) {x}) (by
    intro z hz y hy
    obtain rfl:=Qf.mp hy
    exact(bZ.mp hz).choose_spec.2.2)):=by
 unfold aP
 rfl
lemma ff(x:aq.{u}):x<aX x:=by
 unfold aX
 exact bQ (QY x)
lemma e8(x:aq.{u}):aP x<x:=by
 unfold aP
 exact bD (QY x)
lemma o3{x z:aq.{u}}(hz:z∈aj x):
  aX x<z:=by
 unfold aX
 exact bD hz
lemma o4{x z:aq.{u}}(hz:z∈ao x):
  z<aP x:=by
 unfold aP
 exact bQ hz
lemma bH(x:aq.{u}):
  ab (aX x) x.af=x:=by
 have ht:=bW
  (H:=aU x)
  (fun z hz↦((bZ.mp hz).choose_spec.2.2).trans (ff x))
  (fun _ hz↦o3 hz)
 simpa only[aW]using ht
lemma bt(x:aq.{u}):
  ab (aP x) x.af=x:=by
 have ht:=bW
  (H:=aU x)
  (fun _ hz↦o4 hz)
  (fun z hz↦(e8 x).trans ((bq.mp hz).choose_spec.2.2))
 simpa only[aW]using ht
lemma dy(x:aq.{u}):(aX x).af=x.af+1:=by
 apply PV
 ·unfold aX
  apply jW.trans
  apply max_le
  ·simp
  ·apply RV
   rintro _ ⟨z,hz,rfl⟩
   exact(QO.mpr (aw hz)).trans
    (Qr QW)
 ·apply QO.mpr
  by_contra h
  have he:=bV (aX x) (Qg h)
  rw[bH]at he
  exact(ff x).ne he
lemma dF(x:aq.{u}):(aP x).af=x.af+1:=by
 apply PV
 ·unfold aP
  apply jW.trans
  apply max_le
  ·apply RV
   rintro _ ⟨z,hz,rfl⟩
   exact(QO.mpr (ay hz)).trans
    (Qr QW)
  ·simp
 ·apply QO.mpr
  by_contra h
  have he:=bV (aP x) (Qg h)
  rw[bt]at he
  exact(e8 x).ne he.symm
lemma gm(x:aq.{u}){a:aa.{u}}
  (ha:a≤x.af):ab (aX x) a=ab x a:=by
 have hb:x.af≤(aX x).af:=by
  rw[dy]
  exact Qr QW
 have ht:=aR (aX x) ha hb
 rw[bH]at ht
 exact ht.symm
lemma om(x:aq.{u}){a:aa.{u}}
  (ha:a≤x.af):ab (aP x) a=ab x a:=by
 have hb:x.af≤(aP x).af:=by
  rw[dF]
  exact Qr QW
 have ht:=aR (aP x) ha hb
 rw[bt]at ht
 exact ht.symm
lemma xl(x:aq.{u}):ax (aX x)=ax x+1:=by
 apply PV
 ·apply(cW _ _).mpr
  intro a ha _
  rw[dy]at ha
  have BY:a≤x.af:=Qv.mp ha
  rw[gm x BY]
  exact Qv.mpr (es x BY)
 ·have hb:x.af<(aX x).af:=by
   rw[dy]
   exact Qv.mpr L2
  have hl:ab (aX x) x.af<aX x:=by
   rw[bH]
   exact ff x
  have hc:=ct (aX x) hb hl
  rw[bH]at hc
  exact QO.mpr hc
lemma wu(x:aq.{u}):ax (aP x)=ax x:=by
 apply PV
 ·apply(cW _ _).mpr
  intro a ha hl
  rw[dF]at ha
  have BY:a≤x.af:=Qv.mp ha
  rw[om x BY]at hl⊢
  rcases BY.lt_or_eq with BY | BY
  ·exact ct x BY (hl.trans (e8 x))
  ·rw[BY,aZ]at hl
   exact QG ((e8 x).not_gt hl)
 ·have hb:x.af≤(aP x).af:=by
   rw[dF]
   exact Qr QW
  have hc:=es (aP x) hb
  rwa[bt]at hc
lemma nD{x y:aq.{u}}
  (hp:ab y x.af=x)(hb:y.af=x.af+1)
  (ti:x<y):y=aX x:=by
 have hR:=aA hp
 have ht:ab y (aX x).af=aX x:=by
  rw[nC]
  apply bW
  ·intro z hz
   obtain rfl:=Qf.mp hz
   exact ti
  ·intro z hz
   exact(ak.mp (hR hz)).2
 rw[dy,←hb,aZ]at ht
 exact ht
lemma na{x y:aq.{u}}
  (hp:ab y x.af=x)(hb:y.af=x.af+1)
  (pB:y<x):y=aP x:=by
 have hL:=aT hp
 have ht:ab y (aP x).af=aP x:=by
  rw[mN]
  apply bW
  ·intro z hz
   exact(an.mp (hL hz)).2
  ·intro z hz
   obtain rfl:=Qf.mp hz
   exact pB
 rw[dF,←hb,aZ]at ht
 exact ht
lemma dW(x:aq.{u}){a:aa.{u}}
  (ha:a+1≤x.af)(hl:ab x a<x):
  ab x (a+1)=aX (ab x a):=by
 have hab:a≤x.af:=(Qr (by simp)).trans ha
 have hb:(ab x a).af=a:=aJ x hab
 apply nD
 ·rw[hb,aR x (by simp) ha]
 ·rw[aJ x ha,hb]
 ·apply(cB ha (by rw[hb];simp)).mpr hl
lemma c3(x:aq.{u}){a:aa.{u}}
  (ha:a+1≤x.af)(hr:x<ab x a):
  ab x (a+1)=aP (ab x a):=by
 have hab:a≤x.af:=(Qr (by simp)).trans ha
 have hb:(ab x a).af=a:=aJ x hab
 apply na
 ·rw[hb,aR x (by simp) ha]
 ·rw[aJ x ha,hb]
 ·apply(du ha (by rw[hb];simp)).mpr hr
end aq
namespace aq
open Set
def kH(x:aq.{u})(a:rq.{u}):
  {y:aq.{u}//∀z∈aj x,y<z}:=
 if ha:a=0 then
  ⟨x,fun _ hz↦(bq.mp hz).choose_spec.2.2⟩
 else
  let s:Se aq.{u}:=insert x
   (Fg (fun b:Co a↦(kH x b.1).1))
  let H:∀z∈s,∀w∈aj x,z<w:=by
   rintro z (rfl | ⟨b,rfl⟩) w hw
   ·exact(bq.mp hw).choose_spec.2.2
   ·exact(kH x b.1).2 w hw
  ⟨(Ue (Ug s (aj x)) H),fun _ hz↦bD hz⟩
termination_by a
decreasing_by all_goals exact b.2
def aQ(x:aq.{u})(a:rq.{u}):aq.{u}:=
 (kH x a).1
@[simp]
lemma ft(x:aq.{u}):aQ x 0=x:=by
 unfold aQ kH
 simp
lemma dz(x:aq.{u})(a:rq.{u})
  {z:aq.{u}}(hz:z∈aj x):aQ x a<z:=
 (kH x a).2 z hz
lemma eG(x:aq.{u}){a:rq.{u}}(ha:a≠0):
  aQ x a=
   (Ue (Ug (insert x (Fg (fun b:Co a↦aQ x b.1))) (aj x)) (by
     rintro z (rfl | ⟨b,rfl⟩) w hw
     ·exact(bq.mp hw).choose_spec.2.2
     ·exact dz x b.1 hw)):=by
 unfold aQ
 rw[kH,QB ha]
@[simp]
lemma lJ(x:aq.{u}):aQ x 1=aX x:=by
 have hr:Fg (fun b:Co (1:rq.{u})↦aQ x b.1)={x}:=by
  ext z
  constructor
  ·rintro⟨b,rfl⟩
   have hb:b.1=0:=Order.lt_one_iff.mp b.2
   simp only[hb,ft,Qf]
  ·intro hz
   have xH:z=x:=Qf.mp hz
   subst z
   exact⟨⟨0,(show(0:rq.{u})<1 from Rb)⟩,ft x⟩
 rw[eG x SB,nC]
 congr 1
 rw[hr,insert_eq_of_mem (QY x)]
lemma oS(x:aq.{u})(a:rq.{u}):x≤aQ x a:=by
 obtain rfl | ha:=P9 a 0
 ·rw[ft]
 ·rw[eG x ha]
  exact(bQ (mem_insert x _)).le
lemma d0(x:aq.{u}):St (aQ x):=by
 intro a b hab
 rw[eG x (ne_bot_of_gt hab)]
 exact bQ (mem_insert_of_mem _ (S6 (⟨a,hab⟩:Co b)))
lemma dA(x:aq.{u})(a:rq.{u}):
  ab (aQ x a) x.af=x:=by
 have ht:=bW
  (H:=aU x)
  (fun z hz↦((bZ.mp hz).choose_spec.2.2).trans_le (oS x a))
  (fun _ hz↦dz x a hz)
 simpa only[aW]using ht
lemma fQ(x:aq.{u}){a b:rq.{u}}
  (hab:a<b):ab (aQ x b) (aQ x a).af=
    aQ x a:=by
 obtain rfl | ha:=P9 a 0
 ·rw[ft]
  exact dA x b
 ·rw[eG x ha]
  apply bW
  ·rintro z (hz | ⟨c,rfl⟩)
   ·subst z
    exact(oS x a).trans_lt (d0 x hab)
   ·exact d0 x (c.2.trans hab)
  ·exact fun _ hz↦dz x b hz
lemma hT (x:aq.{u}):
  St (fun a:rq.{u}↦(aQ x a).af):=by
 intro a b hab
 have hp:=fQ x hab
 have zE:(aQ x a).af≤(aQ x b).af:=by
  rw[←hp]
  exact aE _ _
 apply zE.lt_of_ne
 intro he
 rw[he,aZ]at hp
 exact(d0 x hab).ne hp.symm
lemma ck(x:aq.{u})(a:rq.{u}):
  (aQ x a).af=Uf (x.af.val+a):=by
 induction a using Ordinal.lt_wf.induction with
 | h a ih=>
  obtain rfl | ha:=P9 a 0
  ·simp only[ft,PY,Uy]
  ·apply PV
   ·rw[eG x ha]
    apply jW.trans
    apply max_le
    ·apply RV
     rintro _ ⟨z,(hz | ⟨b,rfl⟩),rfl⟩
     ·subst z
      have ht:=Uf.monotone
           (PW (TW.mpr ha) x.af.val)
      simpa only[aa.k0,Uy]using ht
     ·change(aQ x b.1).af+1≤_
      rw[ih b.1 b.2,←aa.k0]
      apply Uf.monotone
      rw[GE]
      exact PW (QO.mpr b.2) _
    ·apply RV
     rintro _ ⟨z,hz,rfl⟩
     apply(QO.mpr (aw hz)).trans
     exact Uf.monotone QE
   ·apply Uk.le_iff_le.mp
    rw[Ul]
    apply(SM ha).mpr
    intro b hb
    have ht:=hT x hb
    change(aQ x b).af<(aQ x a).af at ht
    rw[ih b hb]at ht
    exact Uk.strictMono ht
lemma oD(x:aq.{u}){a b:rq.{u}}
  (hb:b≤a):ab (aQ x a)
    (Uf (x.af.val+b))=aQ x b:=by
 rw[←ck x b]
 rcases hb.lt_or_eq with hb | hb
 ·exact fQ x hb
 ·rw[hb,aZ]
lemma jd(x:aq.{u})(a:rq.{u})
  {b:aa.{u}}(hb:b≤x.af):
  ab (aQ x a) b=ab x b:=by
 have hx:x.af≤(aQ x a).af:=by
  have ht:=aE (aQ x a) x.af
  rwa[dA]at ht
 have ht:=aR (aQ x a) hb hx
 rw[dA]at ht
 exact ht.symm
lemma j1{x:aq.{u}}{a:rq.{u}}
  {b:aa.{u}}(Dz:x.af≤b)(hb:b<(aQ x a).af):
  ab (aQ x a) b<aQ x a:=by
 let c:rq.{u}:=b.val-x.af.val
 have hc:x.af.val+c=b.val:=
  T4 (Uk.monotone Dz)
 have J8:c<a:=by
  have ht:=Uk.strictMono hb
  rw[ck,Ul,←hc]at ht
  exact(SZ x.af.val).mp ht
 have ht:=oD x J8.le
 rw[hc,Uy]at ht
 rw[ht]
 exact d0 x J8
lemma hV(x:aq.{u})(a:rq.{u}):
  aj (aQ x a)=aj x:=by
 ext z
 constructor
 ·intro hz
  obtain⟨b,hb,he,hl⟩:=bq.mp hz
  rcases RE x.af b with Dz | NK
  ·have ht:=j1 Dz hb
   rw[he]at ht
   exact QG (ht.not_gt hl)
  ·apply bq.mpr
   refine⟨b,NK, ?_,(oS x a).trans_lt hl⟩
   rw[←jd x a NK.le]
   exact he
 ·intro hz
  obtain⟨b,hb,he,_⟩:=bq.mp hz
  have hx:x.af≤(aQ x a).af:=by
   have ht:=aE (aQ x a) x.af
   rwa[dA]at ht
  apply bq.mpr
  refine⟨b,hb.trans_le hx, ?_,dz x a hz⟩
  rw[jd x a hb.le]
  exact he
lemma ij(x y:aq.{u})(a:rq.{u}):
  aQ x a=y↔y.af=Uf (x.af.val+a)∧
   aj y=aj x:=by
 constructor
 ·rintro rfl
  exact⟨ck x a,hV x a⟩
 ·rintro⟨hb,hR⟩
  apply fP
  ·exact(ck x a).trans hb.symm
  ·exact(hV x a).trans hR.symm
lemma oE(x:aq.{u}):
  aj (aX x)=aj x:=by
 simpa only[lJ]using hV x 1
lemma cD (x : aq.{u}) :
  ao (aX x)=insert x (ao x):=by
 ext z
 constructor
 ·intro hz
  have uT:z.af≤x.af:=by
   have ht:=ay hz
   rw[dy]at ht
   exact Qv.mp ht
  have HL:=(an.mp hz).1
  have sT:=(an.mp hz).2
  rcases uT.lt_or_eq with uT | uT
  ·right
   apply an.mpr
   constructor
   ·rw[←gm x uT.le]
    exact HL
   ·have hb:x.af≤(aX x).af:=by
          rw[dy]
          exact Qr QW
    have ht:=(cB hb uT).mpr sT
    rwa[bH]at ht
  ·left
   rw[uT,bH]at HL
   exact HL.symm
 ·rintro(hz | hz)
  ·subst z
   exact an.mpr ⟨bH x,ff x⟩
  ·apply an.mpr
   constructor
   ·rw[gm x (ay hz).le]
    exact(an.mp hz).1
   ·exact(an.mp hz).2.trans (ff x)
lemma pE(x:aq.{u}):
  St (fun a:rq.{u}↦ax (aQ x a)):=by
 intro a b hab
 have hp:=fQ x hab
 have hb:=hT x hab
 have hl:ab (aQ x b) (aQ x a).af<
   aQ x b:=by
  rw[hp]
  exact d0 x hab
 have ht:=ct (aQ x b) hb hl
 simpa only[hp]using ht
lemma vJ (x : aq.{u}) (a : rq.{u}) :
  ax (aQ x a)=Uf ((ax x).val+a):=by
 induction a using Ordinal.lt_wf.induction with
 | h a ih=>
  obtain rfl | ha:=P9 a 0
  ·simp only[ft,PY,Uy]
  ·apply PV
   ·apply (cW _ _).mpr
    intro c hc hl
    let z:aq.{u}:=ab (aQ x a) c
    have NL:z<aQ x a:=hl
    have uT:z.af<(aQ x a).af:=by
          rw[aJ _ hc.le]
          exact hc
    rw[eG x ha]at NL uT
    obtain⟨w,hw,HK⟩:=gW NL uT
    rcases hw with hw | ⟨b,rfl⟩
    ·subst w
     have ht:=jj hc.le HK (oS x a)
     apply ht.trans_lt
     have tq:(0:rq.{u})<a:=bot_lt_iff_ne_bot.mpr ha
     have uh:=Uf.strictMono (Qb tq (ax x).val)
     simpa only[PY,Uy]using uh
    ·have ht:=jj hc.le HK
           (d0 x b.2).le
     apply ht.trans_lt
     rw[ih b.1 b.2]
     exact Uf.strictMono (Qb b.2 _)
   ·apply Uk.le_iff_le.mp
    rw[Ul]
    apply(SM ha).mpr
    intro b hb
    have ht:=pE x hb
    change ax (aQ x b)<ax (aQ x a)at ht
    rw[ih b hb]at ht
    exact Uk.strictMono ht
end aq
namespace aq
open Set ah
lemma _root_.ah.de.yO{a b c:ah.{u}}
  [ai a][ai b][ai c](h:de b c)(hc:0≤c)(De:c≤b)
  (hR:∀z∈(Uh .right a),a+b<z):de (a+b) (a+c):=by
 constructor
 ·intro z hz
  rw[gd]at hz
  rcases hz with⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
  ·exact(Tv (ai.dm hw) De).not_ge
  ·have:=Ui hw
   have HM:w<b:=by
    rw[←mk_lt_mk,QK,bd]
    exact h.1 w hw
   exact(Qb HM a).not_ge
 ·intro z hz
  rw[gd]at hz
  rcases hz with⟨w,hw,rfl⟩ | ⟨w,hw,rfl⟩
  ·exact((hR w hw).trans_le (Qr hc)).not_ge
  ·have:=Ui hw
   have J5:b<w:=by
    rw[←mk_lt_mk,QK,bd]
    exact h.2 w hw
   exact(Qb J5 a).not_ge
lemma mS{pO qk qj pP:Se aq.{u}}
  [Sm.{u} pO][Sm.{u} qk][Sm.{u} qj][Sm.{u} pP]
  {z1:∀x∈pO,∀y∈qk,x<y}{CP:∀x∈qj,∀y∈pP,x<y}:
  (Ue (Ug pO qk) z1)+(Ue (Ug qj pP) CP)=
    (Ue (Ug ((· +(Ue (Ug qj pP) CP))'' pO∪((Ue (Ug pO qk) z1)+·)'' qj) ((· +(Ue (Ug qj pP) CP))'' qk∪((Ue (Ug pO qk) z1)+·)'' pP)) (by
      rintro _ (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩) _ (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩)
      ·exact Rw (z1 x hx y hy) _
      ·exact Q9 (bQ hx) (bD hy)
      ·exact Q9 (bD hy) (bQ hx)
      ·exact Qb (CP x hx y hy) _)):=by
 conv_lhs=>
  rw[dD,dD,←eD]
  simp only[ah.mS]
 apply iV.injective
 rw[qN,dg.ph,x7]
 have J9 (a:ah.{u}):(fun z:aq.{u}↦UD (z.out+a))=
   (fun z↦iV z+UD a):=by
  funext z
  exact(dg.eD z.out a).trans (H3 (· +UD a) (vr z))
 have Il (a:ah.{u}):(fun z:aq.{u}↦UD (a+z.out))=
   (fun z↦UD a+iV z):=by
  funext z
  exact(dg.eD a z.out).trans (H3 (UD a+·) (vr z))
 simp only[RU,Q4]
 simp only[J9,Il]
 simp only[dg.ph,Q4,vr,Es,x7]
lemma fE (x y : aq.{u}) :
  x+y=(Ue (Ug ((· +y)'' ao x∪(x+·)'' ao y) ((· +y)'' aj x∪(x+·)'' aj y)) (by
    rintro _ (⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩) _ (⟨b,hb,rfl⟩ | ⟨b,hb,rfl⟩)
    all_goals
          have BY:=(bZ.mp ha).choose_spec.2.2
          have zU:=(bq.mp hb).choose_spec.2.2
    ·exact Rw (BY.trans zU) _
    ·exact Q9 BY zU
    ·exact Q9 zU BY
    ·exact Qb (BY.trans zU) _)):=by
 simpa only[aW]using
  (mS (z1:=aU x)
    (CP:=aU y))
lemma dj{x y z:aq.{u}}(hz:z∈ao (x+y)):
  (∃a∈ao x,z≤a+y)∨(∃b∈ao y,z≤x+b):=by
 have sT:z<x+y:=(bZ.mp hz).choose_spec.2.2
 have uT:z.af<(x+y).af:=ay hz
 rw[fE]at sT uT
 obtain⟨w,hw,HK⟩:=gW sT uT
 rcases hw with⟨a,ha,rfl⟩ | ⟨b,hb,rfl⟩
 ·exact Lt ⟨a,ha,HK⟩
 ·exact Qa ⟨b,hb,HK⟩
lemma cn{a b v:aq.{u}}
  (hv:v∈aj (a+b)):
  (∃u∈aj a,u+b≤v)∨(∃u∈aj b,a+u≤v):=by
 have KK:a+b<v:=(ak.mp hv).2
 have NM:=aw hv
 rw[fE]at KK NM
 obtain⟨w,hw,He⟩:=j0 KK NM
 rcases hw with⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
 ·exact Lt ⟨u,hu,He⟩
 ·exact Qa ⟨u,hu,He⟩
lemma o5 (x : aq.{u}) (n : ℕ)
  {z:aq.{u}}(hz:z∈ao (((n+1:ℕ):aq)*x)):
  ∃a∈ao x,z≤(n:aq)*x+a:=by
 induction n generalizing z with
 | zero=>
  simp only[Qk,Qc,PZ]at hz
  exact⟨z,hz,by simp⟩
 | succ n ih=>
  have he:((n+2:ℕ):aq)*x=((n+1:ℕ):aq)*x+x:=by
   change(((n+1)+1:ℕ):aq)*x=_
   rw[Ql (n+1) 1,Qc,Qo,PZ]
  change z∈ao (((n+2:ℕ):aq)*x)at hz
  rw[he]at hz
  rcases dj hz with⟨a,ha,Jk⟩ | ⟨a,ha,Jk⟩
  ·obtain⟨b,hb,hab⟩:=ih ha
   refine⟨b,hb,Jk.trans ?_⟩
   calc
    a+x≤((n:aq)*x+b)+x:=Rj hab x
    _ = ((n + 1 : ℕ) : aq) * x + b := by
          rw[Ql,Qc,Qo,PZ,add_right_comm]
  ·exact⟨a,ha,Jk⟩
lemma lK{a b c:aq.{u}}
  (hp:ab b c.af=c)(hc:0≤c)(De:c≤b)
  (hR:∀z∈aj a,a+b<z):
  ab (a+b) (a+c).af=a+c:=by
 have KL:=dD (s:=ao a) (t:=aj a)
  (H:=aU a)
 generalize_proofs at KL
 rw[aW]at KL
 let A:ah.{u}:=(Ue (Ug (out '' ao a) (out '' aj a)) (by first | trivial | assumption | aesop))
 have:ai A:=by assumption
 change a=mk A at KL
 have Ka:=dD (s:=ao c) (t:=aj c)
  (H:=aU c)
 generalize_proofs at Ka
 rw[aW]at Ka
 let C:ah.{u}:=(Ue (Ug (out '' ao c) (out '' aj c)) (by first | trivial | assumption | aesop))
 have:ai C:=by assumption
 change c=mk C at Ka
 have KM:c.af≤b.af:=by
  have ht:=aE b c.af
  rwa[hp]at ht
 have hf:de b.out C:=by
  constructor
  ·intro z hz
   change z∈(Uh .left ((Ue (Ug (out '' ao c) (out '' aj c)) (by first | trivial | assumption | aesop)):ah))at hz
   rw[bn]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have hzc:=(bZ.mp hz).choose_spec.2.2
   have uT:z<b:=(cB KM
    (ay hz)).mp (by rwa[hp])
   rw[←bd,out_eq,out_eq]
   exact uT.not_ge
  ·intro z hz
   change z∈(Uh .right ((Ue (Ug (out '' ao c) (out '' aj c)) (by first | trivial | assumption | aesop)):ah))at hz
   rw[bc]at hz
   obtain⟨z,hz,rfl⟩:=hz
   have LX:=(bq.mp hz).choose_spec.2.2
   have Jm:b<z:=(du KM
    (aw hz)).mp (by rwa[hp])
   rw[←bd,out_eq,out_eq]
   exact Jm.not_ge
 have OH:0≤C:=by
  rw[←bd,vi,←Ka]
  exact hc
 have Mt:C≤b.out:=by
  rw[←bd,←Ka,out_eq]
  exact De
 have OI:∀z∈(Uh .right A),A+b.out<z:=by
  intro z hz
  change z∈(Uh .right ((Ue (Ug (out '' ao a) (out '' aj a)) (by first | trivial | assumption | aesop)):ah))at hz
  rw[bc]at hz
  obtain⟨z,hz,rfl⟩:=hz
  rw[←mk_lt_mk,eD,←KL,out_eq,out_eq]
  exact hR z hz
 have ht:=(hf.yO OH Mt OI).cO
 simpa only[eD,←KL,←Ka,out_eq]using ht
end aq
namespace ah
lemma de.ar{x y:ah.{u}}[ai x][ai y](h:de x y):
  de ((Ud x)) ((Ud y)):=by
 constructor
 ·rw[di]
  constructor
  ·exact(ai.a9 x).not_ge
  ·intro r hr z hz
   have:=Ui hz
   have sT:z<x:=by
    rw[←Uj,QK,UA]
    exact h.1 z hz
   exact(ai.g7 r sT).not_ge
 ·rw[dY]
  intro r hr z hz
  have:=Ui hz
  have FB:x<z:=by
   rw[←Uj,QK,UA]
   exact h.2 z hz
  exact(ai.f5 hr FB).not_ge
lemma de.EB{x y:ah.{u}}[ai x][ai y]
  (h:de x y)(pB:y<x)(n:ℕ):de ((Ud x)) (n•(Ud y)):=by
 cases n with
 | zero=>simp[de]
 | succ n=>
  constructor
  ·intro z hz
   rw[qK]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[ds]at hz
   obtain rfl | ⟨r,hr,w,hw,rfl⟩:=hz
   ·rw[←UA]
    apply QU
    simpa only[UT,aq.sR,UO,aq.vi,
     PY,Ry,UG]using
     (aq.d9 (n:ℝ) (Uj.mpr pB))
   ·have:=Ui hw
    have FJ:w<x:=by
     rw[←Uj,QK,UA]
     exact h.1 w hw
    have ht:=ai.dO (n:Do) r
     (t:=1) (by simp) pB FJ
    rw[←Uj]at ht
    rw[←UA]
    apply QU
    simpa[UT,aq.sR,UK,UO,
     Ry]using ht
  ·intro z hz
   rw[qK]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[dc]at hz
   obtain⟨r,hr,w,hw,rfl⟩:=hz
   have:=Ui hw
   have OJ:x<w:=by
    rw[←Uj,QK,UA]
    exact h.2 w hw
   have ht:Um ((Ud x))<Um (n•(Ud y)+r*(Ud w)):=by
    rw[UT,aq.sR]
    apply(Uj.mpr (ai.f5 hr OJ)).trans_le
    exact S2 (nsmul_nonneg (by simp) _)
   rw[←UA]
   exact ht.not_ge
end ah
namespace aq
open Set ah
lemma c8{x z:aq.{u}}
  (hz:z∈aj ((Ud x)))(n:ℕ):(n:aq)*(Ud x)<z:=by
 have uT:=aw hz
 have sT:(Ud x)<z:=(bq.mp hz).choose_spec.2.2
 have hn:¬de z.out ((Ud x.out)):=by
  intro h
  have hb:=h.dN
  exact uT.not_ge (by simpa only[dx,out_eq]using hb)
 rw[jv]at hn
 rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
 ·have:=Ui hv
  have ht:=mk_lt_mk.mpr (Cx.trans_lt (ai.dm hv))
  have uh:z<(Ud x):=by simpa only[dx,out_eq]using ht
  exact QG (sT.not_gt uh)
 ·rw[dc]at hv
  obtain⟨r,hr,w,hw,rfl⟩:=hv
  have:=Ui hw
  have ht:=ai.gu (n:Do) hr (ai.cR hw)
  have hs:=mk_lt_mk.mpr (ht.trans_le C5)
  simpa[eE,dx,out_eq]using hs
lemma dd(x:aq.{u})(n:ℕ):
  aj (((n+1:ℕ):aq)*(Ud x))=aj ((Ud x)):=by
 have he:=dD (s:=ao ((Ud x))) (t:=aj ((Ud x)))
  (H:=aU ((Ud x)))
 generalize_proofs ng at he
 rw[aW]at he
 let g:ah.{u}:=(Ue (Ug (out '' ao ((Ud x))) (out '' aj ((Ud x)))) (by first | trivial | assumption | aesop))
 have:ai g:=by assumption
 change(Ud x)=mk g at he
 have s8:mk ((n+1)•g)=((n+1:ℕ):aq)*(Ud x):=by
  rw[sR,←he,Ry]
 ext z
 constructor
 ·intro hz
  have uT:=aw hz
  have sT:=(bq.mp hz).choose_spec.2.2
  have hn:¬de z.out ((n+1)•g):=by
   intro h
   have hb:=h.dN
   exact uT.not_ge (by simpa only[s8,out_eq]using hb)
  rw[jv]at hn
  rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
  ·have:=Ui hv
   have ht:=mk_lt_mk.mpr (Cx.trans_lt (ai.dm hv))
   have uh:z<((n+1:ℕ):aq)*(Ud x):=by
    simpa only[s8,out_eq]using ht
   exact QG (sT.not_gt uh)
  ·rw[qK]at hv
   obtain⟨v,hv,rfl⟩:=hv
   change v∈(Uh .right ((Ue (Ug (out '' ao ((Ud x))) (out '' aj ((Ud x)))) (by first | trivial | assumption | aesop)):ah))at hv
   rw[bc]at hv
   obtain⟨b,hb,rfl⟩:=hv
   have zE:(n:aq)*(Ud x)+b≤z:=by
    have ht:=bd.mpr C5
    simpa only[eD,sR,←he,out_eq,Ry]using ht
   have Jm:b≤z:=(S2
    (Q2 (S3 n) (bm x))).trans zE
   have kz:=c8 hb (n+1)
   have HL:=(ak.mp hz).1
   have Mu:ab b z.af=z:=by
    have ht:=bz uT.le kz.le (by rwa[HL])
    exact ht.trans HL
   apply ak.mpr
   exact⟨b6 (ak.mp hb).1 Mu,
    ((ak.mp hb).2).trans_le Jm⟩
 ·intro hz
  have kz:=c8 hz (n+1)
  have Jn:(Ud x)≤((n+1:ℕ):aq)*(Ud x):=by
   have ht:(Ud x)≤(n:aq)*(Ud x)+(Ud x):=
    S2 (Q2 (S3 n) (bm x))
   simpa only[Ql,Qc,Qo,PZ]using ht
  have HL:=(ak.mp hz).1
  have ht:=bz
   (aw hz).le Jn (by rw[HL];exact kz.le)
  exact ak.mpr ⟨ht.trans HL,kz⟩
lemma a4{x z:aq.{u}}
  (hz:z∈ao ((Ud x))):z=0∨
    ∃v∈ao x,∃n:ℕ,z≤(n:aq)*(Ud v):=by
 have he:=dD (s:=ao x) (t:=aj x)
  (H:=aU x)
 generalize_proofs at he
 rw[aW]at he
 let g:ah.{u}:=(Ue (Ug (out '' ao x) (out '' aj x)) (by first | trivial | assumption | aesop))
 have:ai g:=by assumption
 change x=mk g at he
 have KN:mk ((Ud g))=(Ud x):=by rw[dx,←he]
 have uT:=ay hz
 have sT:=(bZ.mp hz).choose_spec.2.2
 have hn:¬de z.out ((Ud g)):=by
  intro h
  have hb:=h.dN
  exact uT.not_ge (by simpa only[KN,out_eq]using hb)
 rw[jv]at hn
 rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
 ·rw[ds]at hv
  rcases hv with hv | ⟨r,hr,w,hw,rfl⟩
  ·obtain rfl:=Qf.mp hv
   have ht:z≤0:=by simpa only[out_eq,vi]using bd.mpr Cx
   exact Lt (ht.antisymm (bh (a9 x) hz))
  ·change w∈(Uh .left ((Ue (Ug (out '' ao x) (out '' aj x)) (by first | trivial | assumption | aesop)):ah))at hw
   rw[bn]at hw
   obtain⟨v,hv,rfl⟩:=hw
   obtain⟨n,hn⟩:=RQ r
   have OK:(r:aq.{u})≤(n:aq):=by
    exact_mod_cast Dyadic.yu hn.le
   have zE:z≤(r:aq)*(Ud v):=by
    simpa only[eE,dx,cC,out_eq]using bd.mpr Cx
   exact Qa ⟨v,hv,n,zE.trans (QD OK (bm v))⟩
 ·have:=Ui hv
  have ht:=mk_lt_mk.mpr ((ai.cR hv).trans_le C5)
  have uh:(Ud x)<z:=by simpa only[KN,out_eq]using ht
  exact QG (sT.not_gt uh)
lemma o6{s t:Se aq.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀a∈s,∀b∈t,a<b}{x:aq.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z):
  ab ((Ud x)) ((Ud ((Ue (Ug s t) H)))).af=(Ud ((Ue (Ug s t) H))):=by
 rw[dD]
 generalize_proofs hn
 have hf:de x.out (Ue (Ug (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  constructor
  ·intro z hz
   rw[bn]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←bd,out_eq,out_eq]
   exact(hL z hz).not_ge
  ·intro z hz
   rw[bc]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←bd,out_eq,out_eq]
   exact(hR z hz).not_ge
 have ht:=hf.ar.cO
 simpa only[dx,out_eq]using ht
lemma k7{s t:Se aq.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀a∈s,∀b∈t,a<b}{x:aq.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z)(hx:((Ue (Ug s t) H))<x)(n:ℕ):
  ab ((Ud x)) ((n:aq)*(Ud ((Ue (Ug s t) H)))).af=
   (n:aq)*(Ud ((Ue (Ug s t) H))):=by
 rw[dD]at hx⊢
 generalize_proofs hn at hx⊢
 have hf:de x.out (Ue (Ug (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  constructor
  ·intro z hz
   rw[bn]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←bd,out_eq,out_eq]
   exact(hL z hz).not_ge
  ·intro z hz
   rw[bc]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←bd,out_eq,out_eq]
   exact(hR z hz).not_ge
 have Eu:(Ue (Ug (out '' s) (out '' t)) (by first | trivial | assumption | aesop))<x.out:=by
  rw[←mk_lt_mk,out_eq]
  exact hx
 have ht:=(hf.EB Eu n).cO
 simpa only[sR,dx,out_eq,Ry]using ht
lemma cH(x:aq.{u})
  (a:aa.{u})(ha:ab x a<x)(n:ℕ):
  ab ((Ud x)) ((n:aq)*(Ud (ab x a))).af=
   (n:aq)*(Ud (ab x a)):=by
 rw[gv x a]at ha⊢
 exact k7
  (s:={z:aq | z.af<a∧z<x})
  (t:={z:aq | z.af<a∧x<z})
  (H:=fun _ hz _ hw↦hz.2.trans hw.2)
  (fun _ hz↦hz.2) (fun _ hz↦hz.2) ha n
lemma hX(x:aq.{u})(a:aa.{u}):
  ab ((Ud x)) ((Ud (ab x a))).af=
   (Ud (ab x a)):=by
 rw[gv x a]
 exact o6 (fun _ hz↦hz.2) (fun _ hz↦hz.2)
end aq
namespace aq
open Set
lemma dQ{H x t:aq.{u}}(hx:0<x)
  (hR:∀z∈ao x,aj (H+z)=aj H)
  (hP:∀y∈ao x,
    ab t (H+y).af=H+y)
  (hB:∀y∈ao x,H+y≤t)
  (hG:∀y∈ao x,∀p∈ao H,p+y≤H)
  {y:aq.{u}}(hy:y∈ao x):
  (H+y).af=Uf (H.af.val+(ax y).val):=by
 have OL {z w:aq.{u}} (hz:z∈ao x) (hw:w∈ao z):
   H+w∈ao (H+z):=by
  have FJ:=aT (an.mp hz).1 hw
  have hp:=hP w FJ
  have HM:(H+w).af≤t.af:=by
   have ht:=aE t (H+w).af
   rwa[hp]at ht
  have Cl:H+w<H+z:=Qb (an.mp hw).2 H
  have sT:H+z≤t:=hB z hz
  have ht:=bY HM (by rw[hp];exact Cl.le) sT
  exact an.mpr ⟨ht.trans hp,Cl⟩
 have Fh:∀o:aa.{u},∀z:aq.{u},
   z∈ao x→z.af=o→
   (H+z).af=Uf (H.af.val+(ax z).val):=by
  intro o
  induction o using aa.lt_wf.induction with
  | h o ih=>
   intro z hz NN
   obtain rfl | Hh:=P9 z 0
   ·simp only[PY,hO,UY,Uy]
   have Iv:0<z:=QQ (bh hx hz) Hh.symm
   have Iw:0<ax z:=by
    simpa only[hO]using
     b5 (cj Iv)
   have FK:(0:rq.{u})<(ax z).val:=by
    simpa only[UY]using Uk.strictMono Iw
   apply PV
   ·apply(cr _ _).mpr
    constructor
    ·intro p hp
     rcases dj hp with⟨q,hq,yX⟩ | ⟨w,hw,F4⟩
     ·have Ix:=a7 hp (yX.trans (hG z hz q hq))
       (Qr Iv.le)
      have ht:=Uf.strictMono (Qb FK H.af.val)
      have uh:H.af<Uf (H.af.val+(ax z).val):=by
       simpa only[PY,Uy]using ht
      exact Ix.trans_lt uh
     ·have FJ:=aT
       (an.mp hz).1 hw
      have hi:=ih w.af ((ay hw).trans_eq NN)
       w FJ rfl
      have Ix:=a7 hp F4
       (PW (an.mp hw).2.le H)
      apply Ix.trans_lt
      rw[hi]
      exact Uf.strictMono (Qb
       (Uk.strictMono (b5 hw)) _)
    ·intro p hp
     rw[hR z hz]at hp
     apply(aw hp).trans_le
     exact Uf.monotone QE
   ·apply Uk.le_iff_le.mp
    rw[Ul]
    apply(SM FK.ne').mpr
    intro d hd
    have Jf:Uf d<ax z:=Uf.lt_iff_lt.mpr hd
    obtain⟨w,hw,Mv⟩:=cX Jf
    have FJ:=aT
     (an.mp hz).1 hw
    have hi:=ih w.af ((ay hw).trans_eq NN) w FJ rfl
    have yc:=ay (OL hz hw)
    rw[hi]at yc
    have OM:d≤(ax w).val:=by
     simpa only[Ul]using Uk.monotone Mv
    have ht:=Uk.strictMono yc
    exact(PW OM H.af.val).trans_lt (by
     simpa only[Ul]using ht)
 exact Fh y.af y hy rfl
lemma gO{H x t:aq.{u}}(hx:0<x)
  (hR:aj t=aj H)
  (hP:∀y∈ao x,
    ab t (H+y).af=H+y)
  (hB:∀y∈ao x,H+y≤t)
  (hG:∀y∈ao x,∀p∈ao H,p+y≤H)
  {y:aq.{u}}(hy:y∈ao x):
  (H+y).af=Uf (H.af.val+(ax y).val):=by
 have h0:ab t H.af=H:=by
  simpa only[PY]using hP 0 (cj hx)
 have B0:H.af≤t.af:=by
  have ht:=aE t H.af
  rwa[h0]at ht
 have hH (z:aq.{u}) (hz:z∈ao x):
   ab (H+z) H.af=H:=by
  have hHz:H≤H+z:=Qr (bh hx hz)
  have sT:H+z≤t:=hB z hz
  have ht:=bY B0 (by rwa[h0]) sT
  exact ht.trans h0
 have ON (z:aq.{u}) (hz:z∈ao x):
   aj (H+z)=aj H:=by
  apply TC
  ·have ht:=aA (hP z hz)
   simpa only[hR]using ht
  ·exact aA (hH z hz)
 exact dQ hx ON hP hB hG hy
lemma sE{H x:aq.{u}}(hx:0<x)
  (hR:aj (H+x)=aj H)
  (hP:∀y∈ao x,
    ab (H+x) (H+y).af=H+y)
  (hG:∀y∈ao x,∀p∈ao H,p+y≤H)
  {y:aq.{u}}(hy:y∈ao x):
  (H+y).af=Uf (H.af.val+(ax y).val):=
 gO hx hR hP
  (fun _ hy↦PW (an.mp hy).2.le H) hG hy
end aq
namespace ag
lemma m4(x:ag.{u})(i:rq.{u}):
  aq.ab x.aB (x.bl i).aB.af=
   (x.bl i).aB:=by
 have h:=(jC x i).cO
 simpa only[hJ,←rb]using h
lemma gn(x:ag.{u})(s:aq.{u}):
  aq.ab x.aB (x.b2 s).aB.af=
   (x.b2 s).aB:=by
 obtain⟨i,hi⟩:=k4 x s
 rw[←hi]
 exact m4 x i
end ag
namespace aq
open ah Set
lemma KO{x r:aq}:x-r<x+r↔0<r:=by
 simp[GE,Ru]
def wb(x r:aq):aq:=
 if hr:0<r then(Ue (Ug {x-r} {x+r}) (by simpa[KO]))else x
lemma vK{x r:aq}(hr:0<r):x.wb r=(Ue (Ug {x-r} {x+r}) (by simpa[KO])):=
 Qj hr
lemma A0{x r:aq}(hr:r≤0):x.wb r=x:=
 QB hr.not_gt
lemma A1{x r:ah}(hr:0<r)[x.ai][r.ai]:
  (mk x).wb (mk r)=@mk (Ue (Ug {x-r} {x+r}) ⟨⟩)
    (.mk (by simpa[←Uj,KO]) (by simp[ai.add,ai.sub])):=by
 rw[vK hr,ph]
 congr<;>aesop
lemma zF{x y r:aq}(h:y∈Ioo (x-r) (x+r)):
  (x.wb r).af≤y.af:=by
 have hr:0<r:=KO.1 (nonempty_Ioo.1 ⟨y,h⟩)
 cases h
 rw[vK hr]
 apply cS<;>simp_all
lemma qZ{x y r:aq}
  (h:y∈Ioo (x-r) (x+r))(hz:∀z,z∈Ioo (x-r) (x+r)→y.af≤z.af):
  x.wb r=y:=by
 have hr:0<r:=KO.1 (nonempty_Ioo.1 ⟨y,h⟩)
 cases h with | intro hl
 rw[vK hr]
 apply lk
 ·simpa using hl
 ·simpa
 ·simpa using hz
lemma A2{x y r:aq}(hx:x.wb r=x)(hy:y.wb r=y):
  (x+y).wb r=x+y:=by
 obtain h | h:=RE r 0
 ·rw[A0 h]
 cases x using aq.ind with | mk x
 cases y using aq.ind with | mk y
 cases r using aq.ind with | mk r
 conv_rhs=>rw[←hx,←hy]
 simp only[←eD,A1 h]at*
 generalize_proofs at hx hy
 simp only[ah.mS,ph,image_singleton,union_singleton,
  range_singleton,range_insert]
 dsimp
 congr<;>rw[hx,hy]<;>grind
end aq
namespace aq
open ArchimedeanClass Order Set ag
namespace aS
variable{x y:aq}(h:x.support⊆If y.wlog)
def zG(x y:aq)(h:x.support⊆If y.wlog):aS (x+y) where
 cM:=x.aH
 cL {j} hj:=by
  rw[←gl,bR]
  obtain rfl | tj:=P9 y 0
  ·simp
  rw[add_sub_right_comm,uF]
  nth_rw 1 [←bR x]
  rw[nX,←p5,gl,Fe hj,←nX,
   ←gN tj (jz _),fN]
  apply h
  rw[←bG]
  exact(x.aH.gH ⟨j,hj⟩).2
@[simp]
lemma t8:(zG x y h).cM=x.aH:=
 (rfl)
lemma qa:(zG x y h).aG=x.aG:=by
 rw[eo,t8,r9]
lemma uV{x y:aq}
  (h:x.support⊆If y.wlog):
  (⊤:aS (x+y)).bl x.aG=zG x y h:=
 by
  rw[←qa h]
  exact aS.dV (y:=zG x y h) le_top
@[simp]
lemma vL{x y:aq}(h:x.support⊆If y.wlog):
  (succ (zG x y h)).cM.mB x.aG=y.br:=by
 rw[←qa h,Af,t8,
  bR,Tn]
end aS
lemma i0{x y:aq}
  (hx:x.support⊆If y.wlog):(x+y).aH.bl x.aG=x:=by
 have h:=H3 aS.cM (aS.uV hx)
 have h':=H3 ag.aB h
 simpa using h'
lemma uW{x y:aq}
  (hx:x.support⊆If y.wlog):x.aG≤(x+y).aG:=by
 conv_lhs=>rw[←i0 hx]
 simp
open aS in
lemma lL{x y:aq}
  (hx:x.support⊆If y.wlog)(hy:y≠0):x.aG<(x+y).aG:=by
 apply(uW hx).lt_of_ne
 rw[←aS.qa hx,←aS.BK]
 rw[ne_eq,BH]
 apply_fun cM
 simpa
lemma n9{x y:aq}
  (hx:x.support⊆If y.wlog)(hy:y≠0):
  (x+y).aH.mB x.aG=y.br:=by
 have hl:=lL hx hy
 have Mw:x.aG<(⊤:aS (x+y)).aG:=by
  simpa using hl
 have Iy:aS.zG x y hx<(⊤:aS (x+y)):=by
  rw[←aS.jR,aS.qa,
   aS.BK]
  exact hl
 have hs:x.aG<(succ (aS.zG x y hx)).aG:=by
  rw[←aS.qa hx]
  exact lt_succ_of_not_isMax Iy.not_isMax
 calc
  (x+y).aH.mB x.aG=
    (⊤:aS (x+y)).cM.mB x.aG:=
    H3 (fun q:ag↦q.mB x.aG)
     (aS.xh (x+y)).symm
  _=(succ (aS.zG x y hx)).cM.mB x.aG:=
   aS.BI Mw hs
  _=y.br:=aS.vL hx
lemma oF{x y:aq}
  (hx:x.support⊆If y.wlog)(hy:y≠0):
  ↑((x + y).aH.gH ⟨x.aG, by
    simpa using lL hx hy⟩)=y.wlog:=by
 refine(ag.xC _).symm.trans ?_
 rw[n9 hx hy,qS]
open aS in
lemma sa{x y i:aq}
  (hx:x.support⊆If i)(hy:y≤ᵥ (Ud i)):(x+y).al i=x:=by
 obtain rfl | tj:=P9 y 0
 ·rw[PY]
  exact g3 hx
 have Mx:y.wlog≤ i:=by
  simpa using og tj hy
 have Eu:x.support⊆If y.wlog:=hx.trans (by simpa)
 have hl:=lL Eu tj
 have By:x.aG<(x+y).aH.aG:=by
  simpa using hl
 conv_rhs=>rw[←i0 Eu]
 rw[dP By]
 rw[ag.kG]
 rw[bR]
 let e:aq:=↑((x+y).aH.gH ⟨x.aG,By⟩)
 have he:e=y.wlog:=by
  exact oF Eu tj
 apply(lH (he.le.trans Mx) _).symm
 intro k OO Ji
 apply en.mp
 intro hk
 have HN:k∈((x+y).al e).support:=by
  rw[cw]
  exact⟨hk,OO⟩
 have EC:(x+y).al e=x:=by
  nth_rw 1 [←bR (x+y)]
  rw[←ag.kG,←dP By,
   i0 Eu]
 have OP:k∈x.support:=by
  rwa[EC]at HN
 exact(not_lt_of_ge Ji) (hx OP)
lemma sb{x y i:aq}
  (hx:x.support⊆If i)(hy:y≤ᵥ (Ud i)):
  (x+y).coeff i=stdPart (y/(Ud i)):=by
 obtain rfl | tj:=P9 y 0
 ·simp only[PY,zero_div,stdPart_zero]
  apply en.mp
  intro hi
  exact(RG i) (hx hi)
 have KP:y.wlog≤ i:=by
  simpa using og tj hy
 obtain Iz | yc:=KP.eq_or_lt
 ·subst i
  have KQ:=oF hx tj
  rw[←cU,←KQ,ag.Cu,
   ←ag.tM,
   n9 hx tj,t3,bA,
   KQ]
 ·have KR:x.support⊆If y.wlog:=fun _ hk↦yc.trans (hx hk)
  have EC:(x+y).al y.wlog=x:=
   sa KR (el tj).symm.1
  have eW:(x+y).coeff i=0:=by
   apply en.mp
   intro hi
   have Fi:i∈((x+y).al y.wlog).support:=by
    rw[cw]
    exact⟨hi,yc⟩
   rw[EC]at Fi
   exact(RG i) (hx Fi)
  rw[eW]
  symm
  rw[stdPart_eq_zero]
  apply RH
  rw[Rx,Tp]
  left
  apply nX.mp
  rw[←gN tj (jz _),fN]
  exact yc
lemma j2 (x i : aq) : x - x.al i ≤ᵥ (Ud i) := by
 let s:=x.aH
 obtain⟨j,hj⟩:=ag.k4 s i
 have Jo:s.aB=x:=by
  simp[s]
 have A3:(s.b2 i).aB=x.al i:=by
  rw[ag.kG,Jo]
 have DS:(x-x.al i).br=s.mB j:=by
  calc
   (x-x.al i).br=
          (s.aB-(s.bl j).aB).br:=by
     rw[Jo,hj,A3]
   _=s.mB j:=ag.gl
 obtain xm | xm:=QZ j s.aG
 ·have Jp:↑(s.gH ⟨j,xm⟩)≤ i:=by
   by_contra zE
   have KS:i<↑(s.gH ⟨j,xm⟩):=QA zE
   have A4:↑(s.gH ⟨j,xm⟩)∈(s.b2 i).support:=by
    rw[ag.cw]
    exact⟨(s.gH ⟨j,xm⟩).2,KS⟩
   rw[←hj,ag.uJ,Qj xm]at A4
   have BL:↑(s.gH ⟨j,xm⟩)<↑(s.gH ⟨j,xm⟩):=by
    simpa using A4.2
   exact(RG _) BL
  have My:x-x.al i≠0:=by
   intro Gy
   have HO:s.mB j≠0:=by
    rw[ne_eq,ag.sA,not_le]
    exact xm
   apply HO
   rw[←DS,Gy,uE]
  rw[←qR My (jz _),fN,
   ←qS,DS,ag.xC xm]
  exact Jp
 ·have Gy:x-x.al i=0:=by
   rw[←r6,DS,ag.o1 xm]
  simp[Gy]
lemma uX{x i:aq}:
  x.coeff i=stdPart ((x-x.al i)/(Ud i)):=by
 conv_lhs=>rw[←add_sub_cancel (x.al i) x]
 apply sb
 ·simp
 ·exact j2 x i
lemma s9{x y:aq}(hx:x.wb y=x)(hy:0<y):
  x.support⊆IR y.wlog:=by
 intro z BX
 rw[Rm]
 contrapose! BX
 intro hz
 have xH:z∈x.aH.support:=by
  simpa using hz
 obtain⟨i,rfl⟩:=ag.iv xH
 have H:P8 y< .mk (x-x.aH.bl i):=by
  nth_rw 1 [←bR x]
  conv_rhs=>rw[←p5,ag.gl,
   ag.Fe i.2]
  rw[←nX,←gN (by simp) hy.ne']
  simpa
 refine(@zF x (x.aH.bl i) y ⟨?_, ?_⟩).not_gt ?_
 ·rw[sub_lt_comm]
  exact R3 H hy.le
 ·rw[←SE]
  apply R3 _ hy.le
  rwa[mk_sub_comm]
 ·apply(ag.rz i.2).trans_eq
  simp[hx]
lemma ql{x y:aq}(h:x.wb ((Ud y))=x):
  x.support⊆IR y:=by
 simpa using s9 h
lemma ta{x y:aq}
  (hx:x.support⊆If y.wlog)(hy:0<y):x.wb y=x:=by
 apply qZ
 ·simpa
 ·intro w hw
  convert ag.zz w.aH y.wlog
  ·symm
   rw[ag.kG,bR]
   calc
    w.al y.wlog=(x+(w-x)).al y.wlog:=by
     congr 2
     abel
    _=x:=sa hx<| by
     have Jq: |w-x| <y:=by
      rw[abs_lt]
      constructor<;>linarith[hw.1,hw.2]
     apply ValuativeRel.vle_trans _ (el hy.ne').symm.1
     rw[zs]
     exact ArchimedeanClass.mk_le_mk_of_abs (by simpa[Q7 hy]using Jq.le)
  ·exact(bR w).symm
lemma qm{x y:aq}(hx:x.support⊆If y):
  x.wb ((Ud y))=x:=
 ta (by simpa) (by simp)
lemma vM{x y z:aq}
  (hx:x.support⊆If z)(hy:y.support⊆If z):(x+y).support⊆If z:=by
 have H:∀a∈({z}:Se aq),∀b∈x.support∪y.support,a<b:=by
  rintro _ rfl b (h | h)
  exacts [hx h,hy h]
 apply(ql (y:=(Ue (Ug {z} (x.support∪y.support)) H)) _).trans
 ·exact fun _ h↦Sl (bQ (QY z)) (Rm.1 h)
 ·apply A2
  all_goals
   refine qm fun w hw↦ ?_
   first | exact bD (H:=H) (.inl hw) | exact bD (H:=H) (.inr hw)
@[simp]
lemma lM(x y:aq):
  (x+y).aH=x.aH+y.aH:=by
 apply ag.ext;ext i
 rw[cU,ag.cu]
 trans ((x.al i+y.al i)+
   ((x-x.al i)+(y-y.al i))).coeff i
 ·abel_nf
 ·rw[sb,add_div,stdPart_add]
  ·rw[cU x,cU y,uX,
    uX]
  ·rw[Rx]
   obtain Iz | yc:=(zs.mp (j2 x i)).eq_or_lt
   ·rw[Iz]
    exact Ua
   ·exact(Tp.mpr (Lt yc)).le
  ·rw[Rx]
   obtain Iz | yc:=(zs.mp (j2 y i)).eq_or_lt
   ·rw[Iz]
    exact Ua
   ·exact(Tp.mpr (Lt yc)).le
  ·apply vM<;>simp
  ·apply ValuativeRel.vle_add<;>exact j2 _ _
@[simp]
lemma uG(x y:aq):(x+y).coeff=x.coeff+y.coeff:=by
 rw[←cU,lM,
  ag.uG,cU,cU]
lemma gB{x y:aq}:
  (x+y).support⊆x.support∪y.support:=by
 intro i hi
 have wd:i∈(x.aH+y.aH).support:=by
  rw[←lM]
  simpa only[bG]using hi
 have HP:=ag.gB wd
 simpa only[bG]using HP
def eT:aq≃+o ag where
 toEquiv:=rA.toEquiv
 map_add':=lM
 map_le_map_iff':=p9
@[simp]
lemma jH(x:aq):
  eT x=x.aH:=
 (rfl)
@[simp]
lemma iw(x:ag):
  eT.symm x=x.aB:=
 (rfl)
@[simp]
lemma Ah:(1:aq).aH= .single 0 1:=by
 simpa using mM (1:ℝ)
@[simp]
lemma q1(x:aq):(-x).aH=-x.aH:=by
 apply eq_neg_of_add_eq_zero_left
 rw[←lM,neg_add_cancel,zC]
@[simp]
lemma qT (x:aq):(-x).coeff=-x.coeff:=by
 rw[←cU,q1,
  ag.qT,cU]
@[simp]
lemma _root_.ag.dq(x y:ag):
  (x+y).aB=x.aB+y.aB:=
 eT.symm.map_add x y
@[simp]
lemma _root_.ag.bP(x:ag):
  (-x).aB=-x.aB:=
 eq_neg_of_add_eq_zero_left<| by
  rw[←ag.dq,neg_add_cancel,
   ag.bC]
end aq
namespace aq
open Set
lemma gn(x s:aq.{u}):
  ab x (x.al s).af=x.al s:=by
 simpa only[ag.kG,bR]using
  ag.gn x.aH s
lemma sF(x s:aq.{u}):
  (x.al s).af≤x.af:=by
 rw[←gn x s]
 exact aE x _
end aq
namespace aq
open Set
lemma aS.cO{x:aq.{u}}(y:aS x):
  ab x y.cM.aB.af=y.cM.aB:=by
 obtain⟨s,hs⟩:=y.AZ
 rw[←hs]
 exact gn x s
lemma ba{x y:aq.{u}}
  (hs:x.support⊆If y.wlog):
  ab (x+y) x.af=x:=by
 simpa only[aS.t8,bR]using
  (aS.zG x y hs).cO
lemma mC{x p:aq.{u}}
  (hp:p.af<x.af):∃s∈x.support,s≤(p-x).wlog:=by
 by_contra hn
 push Not at hn
 have jk:ab p x.af=x:=by
  have hs:x.support⊆If (p-x).wlog:=fun s hs↦hn s hs
  simpa only[←RO,Tn]using
   ba hs
 have hb:x.af≤p.af:=by
  rw[←jk]
  exact aE p _
 exact hp.not_ge hb
lemma tb{x p s:aq.{u}}
  (hs:x.support⊆IR s)(hp:p.af<x.af):
  s≤(p-x).wlog:=by
 by_contra hn
 have hg:(p-x).wlog<s:=QA hn
 have jk:ab p x.af=x:=by
  have hh:x.support⊆If (p-x).wlog:=fun j hj↦hg.trans_le (hs hj)
  simpa only[←RO,Tn]using
   ba hh
 have hb:x.af≤p.af:=by
  rw[←jk]
  exact aE p _
 exact hp.not_ge hb
lemma sG{x p s w:aq.{u}}
  (hs:x.support⊆IR s)(hp:p.af<x.af)(hw:w<s):
  (Ud w)<ᵥ p-x:=by
 have xW:p-x≠0:=by
  intro h
  have hh:=H3 af (SU.mp h)
  exact hp.ne hh
 rw[←gN (jz _) xW,fN]
 exact hw.trans_le (tb hs hp)
lemma hY{x p s w:aq.{u}}
  (hs:x.support⊆IR s)(hp:p.af<x.af)(hw:w<s)(n:ℕ):
  n*(Ud w)< |p-x| :=by
 have h:=(ArchimedeanClass.mk_lt_mk.mp
  (nX.mp (sG hs hp hw))) n
 simpa only[DF,Ry]using h
end aq
namespace aq
open Set
lemma h5{H x y p:aq.{u}}
  (hH:H.support⊆IR x)(hy:y∈ao ((Ud x)))(hp:p∈ao H):
  p+y<H:=by
 rcases a4 hy with Kb | ⟨v,hv,n,OQ⟩
 ·rw[Kb,PY]
  exact(an.mp hp).2
 ·have ht:=hY hH
   (ay hp) (an.mp hv).2 n
  have yc:(n:aq)*(Ud v)<H-p:=by
   simpa only[Rh (Qu.mpr (an.mp hp).2),Q1]using ht
  have s8:p+(n:aq)*(Ud v)<H:=by
   simpa only[P7]using(Q8.mp yc)
  exact(PW OQ p).trans_lt s8
lemma n0(x:aq.{u})(n:ℕ)
  {y:aq.{u}}(hy:y∈ao ((Ud x))):
  ((n + 1 : ℕ) : aq) * (Ud x) + y ∈
    ao (((n+1:ℕ):aq)*(Ud x)+(Ud x)):=by
 have s8:((n+1:ℕ):aq)*(Ud x)+(Ud x)=
   ((n+2:ℕ):aq)*(Ud x):=by
  change _=(((n+1)+1:ℕ):aq)*(Ud x)
  rw[Ql (n+1) 1,Qc,Qo,PZ]
 have hR:∀z∈aj (((n+1:ℕ):aq)*(Ud x)),
   ((n+1:ℕ):aq)*(Ud x)+(Ud x)<z:=by
  intro z hz
  rw[dd]at hz
  rw[s8]
  exact c8 hz (n+2)
 apply an.mpr
 exact⟨lK (an.mp hy).1
  (bh (a9 x) hy) (an.mp hy).2.le hR,
  Qb (an.mp hy).2 _⟩
lemma iy(x:aq.{u})(n:ℕ)
  {y:aq.{u}}(hy:y∈ao ((Ud x))):
  (((n + 1 : ℕ) : aq) * (Ud x) + y).af =
    Uf ((((n+1:ℕ):aq)*(Ud x)).af.val+(ax y).val):=by
 have s8:((n+1:ℕ):aq)*(Ud x)+(Ud x)=
   ((n+2:ℕ):aq)*(Ud x):=by
  change _=(((n+1)+1:ℕ):aq)*(Ud x)
  rw[Ql (n+1) 1,Qc,Qo,PZ]
 have hR:∀z∈aj (((n+1:ℕ):aq)*(Ud x)),
   ((n+1:ℕ):aq)*(Ud x)+(Ud x)<z:=by
  intro z hz
  rw[dd]at hz
  rw[s8]
  exact c8 hz (n+2)
 have hP:∀z∈ao ((Ud x)),
   ab (((n+1:ℕ):aq)*(Ud x)+(Ud x))
    (((n + 1 : ℕ) : aq) * (Ud x) + z).af =
      ((n+1:ℕ):aq)*(Ud x)+z:=by
  intro z hz
  exact lK (an.mp hz).1
   (bh (a9 x) hz) (an.mp hz).2.le hR
 have BM:(((n+1:ℕ):aq)*(Ud x)).support⊆IR x:=by
  have he:((n+1:ℕ):aq)*(Ud x)=
    (ag.single x ((n+1:ℕ):ℝ)).aB:=by
   rw[ag.bF,UG]
  rw[he,ag.tO]
  intro z hz
  have xH:z=x:=Qf.mp (ag.support_single_subset hz)
  rw[xH]
  change x≤x
  exact L2
 apply sE (a9 x) _ hP _ hy
 ·rw[s8,dd,dd]
 ·intro z hz p hp
  exact(h5 BM hz hp).le
lemma o7 (x : aq.{u}) (n : ℕ) :
  (((n + 1 : ℕ) : aq) * (Ud x) + (Ud x)).af =
    Uf
      ((((n+1:ℕ):aq)*(Ud x)).af.val+(ax ((Ud x))).val):=by
 have s8:((n+1:ℕ):aq)*(Ud x)+(Ud x)=
   ((n+2:ℕ):aq)*(Ud x):=by
  change _=(((n+1)+1:ℕ):aq)*(Ud x)
  rw[Ql (n+1) 1,Qc,Qo,PZ]
 have hR:aj (((n+1:ℕ):aq)*(Ud x)+(Ud x))=
   aj (((n+1:ℕ):aq)*(Ud x)):=by
  rw[s8,dd,dd]
 have Iw:0<ax ((Ud x)):=by
  simpa only[hO]using
   b5 (cj (a9 x))
 have FK:(0:rq.{u})<(ax ((Ud x))).val:=by
  simpa only[UY]using Uk.strictMono Iw
 apply PV
 ·apply(cr _ _).mpr
  constructor
  ·intro p hp
   have Hi:=hp
   rw[s8]at Hi
   obtain⟨a,ha,Cy⟩:=o5 ((Ud x)) (n+1) Hi
   have hab:((n+1:ℕ):aq)*(Ud x)+a<
          ((n+1:ℕ):aq)*(Ud x)+(Ud x):=
    Qb (an.mp ha).2 _
   apply(a7 hp Cy hab.le).trans_lt
   rw[iy x n ha]
   exact Uf.strictMono (Qb
    (Uk.strictMono (b5 ha)) _)
  ·intro p hp
   rw[hR]at hp
   apply(aw hp).trans_le
   exact Uf.monotone QE
 ·apply Uk.le_iff_le.mp
  rw[Ul]
  apply(SM FK.ne').mpr
  intro d hd
  have Jf:Uf d<ax ((Ud x)):=Uf.lt_iff_lt.mpr hd
  obtain⟨a,ha,KT⟩:=cX Jf
  have yc:=ay (n0 x n ha)
  rw[iy x n ha]at yc
  have Jr:d≤(ax a).val:=by
   simpa only[Ul]using Uk.monotone KT
  have ht:=Uk.strictMono yc
  exact(PW Jr _).trans_lt (by simpa only[Ul]using ht)
lemma nE(x:aq.{u})(n:ℕ):
  (((n + 1 : ℕ) : aq) * (Ud x)).af =
    Uf (((Ud x)).af.val+(ax ((Ud x))).val*(n:rq)):=by
 induction n with
 | zero=>
  simp only[Qk,Qc,PZ,RT,mul_zero,PY,
   Uy]
 | succ n ih=>
  have he:((n+1:ℕ):aq)*(Ud x)+(Ud x)=
    ((n+2:ℕ):aq)*(Ud x):=by
   change _=(((n+1)+1:ℕ):aq)*(Ud x)
   rw[Ql (n+1) 1,Qc,Qo,PZ]
  change(((n+2:ℕ):aq)*(Ud x)).af=
   Uf (((Ud x)).af.val+(ax ((Ud x))).val*((n+1:ℕ):rq))
  rw[←he,o7,ih,Ul,
   Ql,Qc,mul_add_one,GE]
lemma mr(x:aq.{u})(n:ℕ):
  ((n + 1 : ℕ) : aq) * (Ud x) =
    aQ ((Ud x)) ((ax ((Ud x))).val*(n:rq)):=by
 apply Eq.symm
 apply(ij _ _ _).mpr
 exact⟨nE x n,dd x n⟩
lemma j3(x:aq.{u})(n:ℕ):
  ax ((n:aq)*(Ud x))=
   Uf ((ax ((Ud x))).val*(n:rq)):=by
 cases n with
 | zero=>simp only[RT,Rn,hO,mul_zero,aa.xA]
 | succ n=>
  rw[mr,
   vJ,Ql,Qc,Nat.cast_add_one_comm,QJ,QC]
lemma qb (x : aq.{u}) : ax ((Ud x)) = (Ud (ax x)) := by
 have Fh:∀b:aa.{u},∀x:aq.{u},x.af=b→
   ax ((Ud x))=(Ud (ax x)):=by
  intro b
  induction b using aa.lt_wf.induction with
  | h b ih=>
   intro x Dz
   have hI (v:aq.{u}) (hv:v∈ao x):
          ax ((Ud v))=(Ud (ax v)):=
    ih v.af ((ay hv).trans_eq Dz) v rfl
   apply PV
   ·apply (cW _ _).mpr
    intro a ha hl
    have hz:ab ((Ud x)) a∈ao ((Ud x)):=
          bZ.mpr ⟨a,ha,rfl,hl⟩
    rcases a4 hz with Hh | ⟨v,hv,n,NO⟩
    ·rw[Hh,hO]
     exact aa.a9 _
    ·have hn:(n:aq)*(Ud v)<(Ud x):=by
           have ht:=d9 (n:ℝ) (an.mp hv).2
           simpa only[UG]using ht
     have hc:=jj ha.le NO hn.le
     rw[j3,hI v hv,aa.oy,
           aa.dh,Uy]at hc
     exact hc.trans_lt (aa.fX
           (b5 hv) n)
   ·obtain LY | LY:=P9 (ax x) 0
    ·rw[LY,aa.iE]
     have ht:0<ax ((Ud x)):=by
           simpa only[hO]using
            b5 (cj (a9 x))
     exact aa.one_le_iff_ne_zero.mpr ht.ne'
    ·apply (aa.tH LY).mpr
     intro c hc n
     obtain⟨v,hv,OR⟩:=cX hc
     obtain⟨a,ha,he,Js⟩:=bZ.mp hv
     have hp:=cH x a
           (by rwa[he]) n
     rw[he]at hp
     have hb:((n:aq)*(Ud v)).af≤((Ud x)).af:=by
           have ht:=aE ((Ud x))
            ((n:aq)*(Ud v)).af
           rwa[hp]at ht
     have hq:=es ((Ud x)) hb
     rw[hp,j3,hI v hv,aa.oy,
           aa.dh,Uy]at hq
     exact(QD (aa.g6.mpr OR) QW).trans hq
 exact Fh x.af x rfl
end aq
namespace aq
def ep(x:aq.{u})(a:rq.{u}):aq.{u}:=
 -aQ (-x) a
lemma dk(x:aq.{u})(a:rq.{u}):
  ep x a=-aQ (-x) a:=by
 unfold ep
 rfl
@[simp]
lemma kR(x:aq.{u}):ep x 1=aP x:=by
 have hL:∀z∈ao x,z<ep x 1:=by
  intro z hz
  rw[dk]
  have h:=dz (-x) 1
   (c6.mpr hz)
  simpa only[Qn]using R4.mpr h
 have hR:∀z∈({x}:Se aq.{u}),ep x 1<z:=by
  intro z hz
  have he:z=x:=Qf.mp hz
  subst z
  rw[dk]
  have h:=d0 (-x) (show(0:rq.{u})<1 from Rb)
  rw[ft]at h
  simpa only[Qn]using R4.mpr h
 by_contra he
 have hb:(aP x).af<(ep x 1).af:=by
  rw[mN]at he⊢
  exact g5 hL hR (Ne.symm he)
 rw[dF,dk,bg,
  ck,bg]at hb
 rw[aa.k0,Uy]at hb
 exact hb.false
lemma ed(x:aq.{u})(a:rq.{u}):
  (ep x a).af=Uf (x.af.val+a):=by
 rw[dk,bg,ck,bg]
lemma h6(x:aq.{u})(a:rq.{u}):
  ao (ep x a)=ao x:=by
 rw[dk,nZ,hV,
  ←nZ,Qn]
end aq
lemma Nat.qF{a b c:ℕ}:a/c<b/c↔∃d,a<d∧d≤b∧c∣d:=by
 constructor
 ·intro h
  have OS:0<c:=Nat.pos_of_ne_zero (by rintro rfl;simp at h)
  exact⟨b/c*c,(Nat.div_lt_iff_lt_mul OS).1 h,Nat.div_mul_le_self b c,Nat.dvd_mul_left ..⟩
 ·intro⟨d,ha,hb,hc⟩
  grw [←hb]
  exact Nat.div_lt_div_of_lt_of_dvd hc ha
section Ordinal
open Ordinal
lemma aq.oa(x:Do):UP x< .of ω:=by
 rw[←UJ]
 exact(aq.cE _).trans_lt (ah.Short.sS _)
lemma aq.fR{x:aq}:
  x.af< .of ω↔x∈Fg ((↑):Dyadic→_):=by
 refine⟨fun h↦ ?_, ?_⟩
 ·obtain⟨x,_,rfl,hx⟩:=aq.bw x
  rw[←hx,←ah.kv]at h
  exact⟨_,uw _⟩
 ·rintro⟨q,rfl⟩
  exact aq.oa q
end Ordinal
def Dyadic.af(x:Do):Nat:=
 if h:x.den=1 then x.num.natAbs else
 (x.precision.get (iW h)).toNat+x.num.natAbs/x.den+1
@[simp]
lemma Dyadic.lD(n:Int):Dyadic.af n=n.natAbs:=by
 unfold Dyadic.af
 rw[Qj (U4 n),Dyadic.num_intCast]
lemma Dyadic.eX{x:Do}(hx:x.den=1):
  x.af=x.num.natAbs:=
 (H3 af (cA hx)).symm.trans
   (lD x.num)
lemma Dyadic.fS{x:Do}(hx:x.den≠1):
  x.af=
   (x.precision.get (iW hx)).toNat+
     x.num.natAbs/x.den+1:=
 QB hx
lemma Dyadic.er{x:Do}
  (Hj:x.eQ.den≠1):x.eQ.num.natAbs/x.eQ.den=x.num.natAbs/x.den:=by
 have IA:x.num/x.den=x.toRat:=x.toRat.num_div_den
 have hd:x.den≠1:=by
  contrapose Hj
  rw[x.jx Hj,←R8,←R9,U4]
 have zE:x.eQ.toRat=Int.cast (x.num-1)/x.den:=by
  rw[x.sO,←IA,←one_div,←sub_div,←Rat.intCast_one,←R9]
 have FL:x.eQ.num.natAbs/x.eQ.den=(x.num-1).natAbs/x.den:=by
  rw[Dyadic.num,UN,x.sO,←IA,←one_div,←sub_div,
   ←R8,←R9,←Ra,Rat.num_mkRat,Tl,
   QM x.den_ne_zero,QM x.den_ne_zero,
   Tg (Ty.2 (Tj _ _)),
   RL,←Sx _ _ (Nat.gcd_pos_of_pos_left _ x.den_pos),
   SR (Nat.gcd_dvd_left _ _),SR (Tj _ _)]
 rw[FL]
 apply PV
 ·rw[←QF,Nat.qF]
  push Not
  intro k Mz Kc
  cases PV (Nat.add_one_le_of_lt Mz) (Kc.trans (TP _ 1))
  rw[PV Kc (TP _ 1),←Ty]
  contrapose Hj
  obtain⟨e,he⟩:=Hj
  rw[he,Int.cast_mul,R7,To _ (by positivity)]at zE
  rw[UN,zE,Rat.den_intCast]
 ·rw[←QF,Nat.qF]
  push Not
  intro k Mz Kc
  rw[←Int.sub_add_cancel x.num 1]at Kc
  cases PV (Nat.add_one_le_of_lt Mz) (Kc.trans (TO _ 1))
  rw[PV Kc (TO _ 1),Int.sub_add_cancel,←Ty]
  contrapose hd
  obtain⟨e,he⟩:=hd
  rw[he,Int.cast_mul,R7,To _ (by positivity)]at IA
  rw[UN,←IA,Rat.den_intCast]
lemma Dyadic.gp{x:Do}
  (Hj:x.fC.den≠1):x.fC.num.natAbs/x.fC.den=x.num.natAbs/x.den:=by
 rw[←Bb]at Hj
 rw[←Th x.fC.num,←Th x.num,←Bb x.fC,←Bb x,
  ←EZ x.fC,←EZ x]
 rw[←Cs]at Hj⊢
 exact Dyadic.er Hj
lemma Dyadic.e3{x:Do}
  (hx:x.den≠1):max x.eQ.af x.fC.af+1=x.af:=by
 have IA:x.num/x.den=x.toRat:=x.toRat.num_div_den
 have IB:=x.xK hx
 have KU:(x.precision.getD 0).toNat≠0:=by
  apply_fun (2^·)
  rwa[←U1]
 simp_rw[U1]at IB
 rw[←(pow_right_monotone one_le_two).map_max,
  ←Nat.pow_sub_one two_ne_zero KU,pow_right_inj₀ Nat.two_pos (by decide),
  Q0,Nat.sub_eq_iff_eq_add (Nat.one_le_iff_ne_zero.2 KU)]at IB
 rw[fS hx,Sz,IB,Nat.add_one_inj,Nat.add_right_comm]
 have hk (c:ℤ) (d:ℕ):(Rat.num (c/d)).natAbs/Rat.den (c/d)=c.natAbs/d:=by
  obtain KV | KV:=eq_zero_or_pos d
  ·simp[KV]
  ·rw[←Ra,Rat.num_mkRat,Tl,
    QM KV.ne',QM KV.ne',
    Tg (Ty.2 (Tj _ _)),
    RL,←Sx _ _ (Nat.gcd_pos_of_pos_left c.natAbs KV),
    SR (Nat.gcd_dvd_left _ _),SR (Tj _ _)]
 have zE:x.eQ.toRat=Int.cast (x.num-1)/x.den:=by
  rw[x.sO,←IA,←one_div,←sub_div,←Rat.intCast_one,←R9]
 have NQ:x.fC.toRat=Int.cast (x.num+1)/x.den:=by
  rw[x.z4,←IA,←one_div,←add_div,←Rat.intCast_one,←Int.cast_add]
 have FL (hl:x.eQ.den=1):x.eQ.num.natAbs=(x.num-1).natAbs/x.den:=by
  have FL:=congr((x.eQ.num/ $hl :ℚ))
  rw[Qc,div_one,←R7,←Rat.intCast_div _ _ (by simp[hl]),
   Int.cast_inj]at FL
  rw[←FL,Tg (by simp[hl]),RL,
   Dyadic.num,UN,zE,hk]
 have HQ (hr:x.fC.den=1):x.fC.num.natAbs=(x.num+1).natAbs/x.den:=by
  have HQ:=congr((x.fC.num/ $hr :Rat))
  rw[Qc,div_one,←R7,←Rat.intCast_div _ _ (by simp[hr]),
   Int.cast_inj]at HQ
  rw[←HQ,Tg (by simp[hr]),RL,
   Dyadic.num,UN,NQ,hk]
 by_cases hl:x.eQ.den=1<;>by_cases hr:x.fC.den=1
 ·rw[eX hl,eX hr]
  rw[U1,Nat.pow_eq_one,or_iff_right (by decide)]at hl hr
  rw[hl,hr,max_self,Qk,←Nat.pow_right_inj Nat.one_lt_two,Nat.pow_one,
   ←U1]at IB
  rw[IB,hl,hr,max_self,Qk]
  obtain⟨c,hc⟩:=x.zf hx
  unfold Dyadic.num
  rw[zE,NQ,IB,hc,Int.add_sub_cancel,Int.add_assoc,←two_mul,←Int.mul_add,
   Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat,Rat.natCast_ofNat,
   To _ two_ne_zero,To _ two_ne_zero,
   Rat.num_intCast,Rat.num_intCast]
  lia
 ·rw[eX hl,fS hr,
   Dyadic.gp hr,FL hl]
  rw[U1,Nat.pow_eq_one,or_iff_right (by decide)]at hl
  rw[hl,zero_max]at IB⊢
  rw[Sz,max_eq_right_iff,Nat.add_assoc]
  apply le_add_of_le_right
  grw [TP]
  rw[Int.natAbs_one,Nat.succ_div,Nat.add_le_add_iff_left]
  apply ite_le_sup
 ·rw[fS hl,eX hr,
   Dyadic.er hl,HQ hr]
  rw[U1,Nat.pow_eq_one,or_iff_right (by decide)]at hr
  rw[hr,max_zero]at IB⊢
  rw[Sz,max_eq_left_iff,Nat.add_assoc]
  apply le_add_of_le_right
  grw [TO]
  rw[Int.natAbs_one,Nat.succ_div,Nat.add_le_add_iff_left]
  apply ite_le_sup
 ·rw[fS hl,fS hr,
   Dyadic.er hl,
   Dyadic.gp hr,
   TQ,TQ,Sz,Sz]
@[simp]
lemma ah.eb(x:Do):ah.af x=x.af:=by
 induction hd:x.den using Nat.strongRec generalizing x with | ind d ih
 subst hd
 obtain hd | hd:=P9 x.den 1
 ·rw[Dyadic.eX hd,Dyadic.ew hd,ah.lD]
 ·rw[Dyadic.dr hd,mA]
  simp_rw[Set.image_singleton,csSup_singleton]
  rw[ih _ (x.kO hd) _ rfl,ih _ (x.mi hd) _ rfl,
   ←Rz,←Rz,←Nat.cast_max,Nat.cast_inj,TQ,
   Dyadic.e3 hd]
section
open ah
namespace Dyadic
lemma mD{x:Do}(hx:x.den≠1):x<x.eQ.fC:=by
 rw[←Dyadic.k2,z4,sO]
 have hd:((x.den:ℚ)⁻¹)<((x.eQ.den:ℚ)⁻¹):=by
  apply(inv_lt_inv₀ (by exact_mod_cast x.den_pos) (by exact_mod_cast x.eQ.den_pos)).mpr
  exact_mod_cast kO hx
 calc
  (x:ℚ)=(x-(x.den:ℚ)⁻¹)+(x.den:ℚ)⁻¹:=(sub_add_cancel _ _).symm
  _<_:=Qb hd _
lemma rS{x:Do}(hx:x.den≠1):x.fC.eQ<x:=by
 have hn:(-x).den≠1:=by simpa using hx
 simpa using mD hn
lemma ED{x:Do}(hx:x.den≠1):
  de (x:ah) (x.eQ:ah):=by
 constructor
 ·intro z hz
  rw[da hz]
  exact(gz.mpr ((wV x.eQ).trans (wV x))).not_ge
 ·intro z hz
  rw[dE hz]
  exact(gz.mpr (mD hx)).not_ge
lemma EE{x:Do}(hx:x.den≠1):
  de (x:ah) (x.fC:ah):=by
 constructor
 ·intro z hz
  rw[da hz]
  exact(gz.mpr (rS hx)).not_ge
 ·intro z hz
  rw[dE hz]
  exact(gz.mpr ((zh x).trans (zh x.fC))).not_ge
end Dyadic
end
lemma aq.eb(x:Do):
  UP x=x.af:=by
 induction hd:x.den using Nat.strongRec generalizing x with | ind d ih
 subst hd
 obtain hd | hd:=P9 x.den 1
 ·have he:(x.num:aq)=(x:aq):=by
   have hh:(x.num:ℚ)=x.toRat:=by
    rw[←Dyadic.kN,Dyadic.cA hd]
   exact_mod_cast hh
  rw[←he,aq.lD,Dyadic.eX hd]
 ·apply PV
  ·rw[←UJ,←ah.eb]
   exact aq.cE _
  ·have hl:UP (x.eQ:aq)<UP (x:aq):=by
    have he:¬(AB (· ≤·) (x:ah) (x.eQ:ah)):=by
     rw[←UF,UJ,UJ]
     have Hj:(x.eQ:aq)<(x:aq):=by exact_mod_cast SP.2 x.wV
     exact Hj.ne'
    simpa only[UJ]using(Dyadic.ED hd).oV he
   have hr:UP (x.fC:aq)<UP (x:aq):=by
    have he:¬(AB (· ≤·) (x:ah) (x.fC:ah)):=by
     rw[←UF,UJ,UJ]
     have OT:(x:aq)<(x.fC:aq):=by exact_mod_cast SP.2 x.zh
     exact OT.ne
    simpa only[UJ]using(Dyadic.EE hd).oV he
   rw[ih _ (x.kO hd) _ rfl]at hl
   rw[ih _ (x.mi hd) _ rfl]at hr
   rw[←Dyadic.e3 hd]
   rw[Ql,Qc,Nat.cast_max]
   exact QO.mpr (max_lt hl hr)
namespace ah
lemma de.A5(r:Do)(hr:0<r)(x:ah.{u})[ai x]:
  de (r*(Ud x)) ((Ud x)):=by
 constructor
 ·rw[di]
  constructor
  ·exact(ai.mul_pos (Dyadic.rN.2 hr) (ai.a9 x)).not_ge
  ·intro s hs y hy
   have:=Ui hy
   exact(ai.gu s hr (ai.dm hy)).not_ge
 ·rw[dY]
  intro s hs y hy
  have:=Ui hy
  exact(ai.gu r hs (ai.cR hy)).not_ge
end ah
namespace aq
open Set ah
lemma j4(r:Do)(hr:0<r)
  (x:aq.{u}):
  ab ((r:aq)*(Ud x)) ((Ud x)).af=(Ud x):=by
 have ht:=(ah.de.A5 r hr x.out).cO
 simpa only[eE,cC,dx,out_eq]using ht
end aq
namespace Dyadic
lemma eY{r:Do}(hr:r.num=1):
  r.toRat=1/(r.den:ℚ):=by
 rw[←SH r.toRat]
 simp only[show r.toRat.num=1 from hr,R8]
lemma eO{r:Do}(hr:r.num=1):0<r:=by
 rw[←k2,ze,eY hr]
 positivity
lemma kS{r:Do}(hr:r.num=1):r≤1:=by
 rw[←coe_le_coe,Hx,eY hr]
 exact(div_le_one (by exact_mod_cast r.den_pos)).mpr (by exact_mod_cast r.Bw)
lemma e9{r:Do}(hr:r.num=1)
  (hd:r.den≠1):(r+r).num=1:=by
 obtain⟨n,hn⟩:=r.gj
 change 2^n=r.den at hn
 cases n with
 | zero=>exact QG (hd hn.symm)
 | succ n=>
  have he:(r+r).toRat=(1:ℚ)/(2^n:ℕ):=by
   rw[Rg,eY hr,←hn]
   push_cast
   rw[Qi]
   field_simp
   ring
  change(r+r).toRat.num=1
  rw[he]
  simp
lemma nF{r:Do}(hr:r.num=1)
  {n:ℕ}(hd:r.den=2^(n+1)):(r+r).den=2^n:=by
 have he:(r+r).toRat=(1:ℚ)/(2^n:ℕ):=by
  rw[Rg,eY hr,hd]
  push_cast
  rw[Qi]
  field_simp
  ring
 change(r+r).toRat.den=2^n
 rw[he]
 simp
lemma sH{r:Do}(hr:r.num=1):r.eQ=0:=by
 rw[←zc,eQ,i9]
 simp[hr]
lemma qn{r:Do}(hr:r.num=1):
  r.fC=r+r:=by
 rw[←zc,fC,i9,CV]
 have he:r.toRat=1/(r.den:ℚ):=by
  rw[←SH r.toRat]
  simp only[show r.toRat.num=1 from hr,R8]
 rw[Ra]
 rw[show r.num+1=2 by omega,he]
 ring
lemma b7{r:Do}
  (hr:r.num=1)(hd:r.den≠1):
  (r:ah.{u})=(Ue (Ug {0} {((r+r:Do):ah)}) (by first | trivial | assumption | aesop)):=by
 rw[dr hd,sH hr,
  qn hr,sn]
end Dyadic
open _root_ renaming Dyadic.eO->UI,Dyadic.b7->UR
namespace ah
lemma de.xX{x y:ah.{u}}[ai x][ai y]
  (h:de x y)(ti:x<y){r:Do}(hr:r.num=1)(hd:r.den≠1):
  de ((Ud x)) ((r:ah)*(Ud y)):=by
 have se:=UI hr
 have DT:0<r+r:=add_pos se se
 have qc:((r+r:Do):aq.{u})=(r:aq)+(r:aq):=by
  rw[Rg,R0]
 have Gz {w:ah.{u}} (hw:w∈(Uh .left y)):w<x:=by
  have:=Ui hw
  rw[←Uj,QK,UA]
  exact h.1 w hw
 have GA {w:ah.{u}} (hw:w∈(Uh .right y)):x<w:=by
  have:=Ui hw
  rw[←Uj,QK,UA]
  exact h.2 w hw
 constructor
 ·rw[cq]
  rintro(_ | _) a ha b hb
  ·rw[UR hr hd,bn]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.pN]at hb
   rw[ds]at hb
   rcases hb with hb | ⟨s,hs,w,hw,rfl⟩
   ·obtain rfl:=Qf.mp hb
    rw[←UA]
    simp[aM]
   ·have:=Ui hw
    have ht:=ai.g7 (r*s) (Gz hw)
    rw[←UA]
    apply QU
    simpa[←Uj,aM,UT,U2,
     UK,UJ,UO,QI]using ht
  ·rw[UR hr hd,bc]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.pN]at hb
   rw[dc]at hb
   obtain⟨s,hs,w,hw,rfl⟩:=hb
   have:=Ui hw
   have xo:=ai.gu (r+r)
    (Qq se (show 0<s from hs)) (ai.cR hw)
   have zj:=Uj.mpr xo
   simp only[UK,UO,UJ]at zj
   have tq:=Uj.mpr (ai.a9 x)
   simp only[aq.vi,UO]at tq
   rw[←UA]
   apply QU
   simp only[aM,UT,U2,UK,
    UJ,UO]
   rw[Dyadic.toRat_mul,Rg]at zj
   push_cast at zj
   rw[qc]
   nlinarith only[zj,tq]
 ·rw[cq]
  rintro(_ | _) a ha b hb
  ·rw[UR hr hd,bn]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.nN,aD.rh]at hb
   rw[dc]at hb
   obtain⟨s,hs,w,hw,rfl⟩:=hb
   have:=Ui hw
   have ht:=ai.f5 (Qq se (show 0<s from hs)) (GA hw)
   rw[←UA]
   apply QU
   simpa[←Uj,aM,UT,U2,
    UK,UJ,UO,QI]using ht
  ·rw[UR hr hd,bc]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.nN,aD.pe]at hb
   rw[ds]at hb
   rcases hb with hb | ⟨s,hs,w,hw,rfl⟩
   ·obtain rfl:=Qf.mp hb
    have ht:=ai.f5 DT ti
    rw[←UA]
    apply QU
    simpa[←Uj,aM,UT,U2,
     UK,UJ,UO]using ht
   ·have:=Ui hw
    have ht:=ai.dO 1 (r*s) DT
     ti (ai.dm hw)
    have uh:=Uj.mpr ht
    simp only[UT,UK,UO,UJ]at uh
    rw[←UA]
    apply QU
    simp only[aM,UT,U2,UK,
     UJ,UO]
    rw[Dyadic.toRat_mul,Rg,show(Dyadic.toRat 1)=1 from rfl]at uh
    push_cast at uh
    rw[qc]
    nlinarith only[uh]
end ah
namespace aq
open Set ah
lemma pv(n:ℕ):
  Real.aB ((2:ℝ)⁻¹^n)=(2:aq.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma iO
  {r:Do}(B9:r.num=1)(hd:r.den≠1){x z:aq.{u}}
  (hz:z∈ao ((r:aq)*(Ud x))):z=0∨
    ∃v∈ao x,∃n:ℕ,z≤(n:aq)*(Ud v):=by
 have he:=dD (s:=ao x) (t:=aj x)
  (H:=aU x)
 generalize_proofs at he
 rw[aW]at he
 let g:ah.{u}:=(Ue (Ug (out '' ao x) (out '' aj x)) (by first | trivial | assumption | aesop))
 have:U6 g:=by assumption
 change x=mk g at he
 have hh:mk ((r:ah)*(Ud g))=(r:aq)*(Ud x):=by
  rw[eE,cC,dx,←he]
 have tq:(0:aq.{u})<(r:aq)*(Ud x):=
  Qq (by exact_mod_cast Ux.2 (UI B9)) (a9 x)
 have uT:=ay hz
 have sT:=(an.mp hz).2
 have hn:¬ah.de z.out ((r:ah)*(Ud g)):=by
  intro h
  have hb:=h.dN
  exact uT.not_ge (by simpa only[hh,out_eq]using hb)
 rw[ah.jv]at hn
 rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
 ·have hm:∃v∈(Uh .left ((r:ah)*(Ud g))),z.out≤v:=⟨v,hv,Cx⟩
  rw[ah.nS]at hm
  rcases hm with⟨p,a,ha,b,hb,Cx⟩
  cases p
  ·rw [UR B9 hd,
    ah.bn]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.pN]at hb
   rw[ah.ds]at hb
   rcases hb with hb | ⟨s,hr,w,hw,rfl⟩
   ·obtain rfl:=Qf.mp hb
    have zE:=bd.mpr Cx
    have Hh:z≤0:=by simpa[US,eD,ji,eE]using zE
    exact Lt (Hh.antisymm (bh tq hz))
   ·rw[ah.bn]at hw
    obtain⟨v,hv,rfl⟩:=hw
    have zE:=bd.mpr Cx
    have MA:z≤((r:aq)*(s:aq))*(Ud v):=by
     simpa[US,eD,ji,eE,dx,cC,
      cC,out_eq,QI]using zE
    obtain⟨n,hn⟩:=RQ s
    have MB:(s:aq.{u})≤(n:aq):=by exact_mod_cast Dyadic.yu hn.le
    have MC:(r:aq.{u})≤1:=by
     exact_mod_cast Dyadic.vw (Dyadic.kS B9)
    have GB:(r:aq.{u})*(s:aq)≤(n:aq):=
     (Ts
       (by exact_mod_cast(Ux.2 (show(0:Do)<s from hr)).le) MC).trans MB
    exact Qa ⟨v,hv,n,
     MA.trans (QD GB (bm v))⟩
  ·rw [UR B9 hd,
    ah.bc]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.pN]at hb
   rw[ah.dc]at hb
   obtain⟨s,hr,w,hw,rfl⟩:=hb
   rw[ah.bc]at hw
   obtain⟨v,hv,rfl⟩:=hw
   have Kd:=(ak.mp hv).2
   have xo:((r+r:Do):aq)*(Ud x)<
     (r:aq)*((s:aq)*(Ud v)):=by
    have yP:(0:ℝ)<s.toRat:=by
     exact_mod_cast(Ux.2 (show(0:Do)<s from hr))
    have HR:(0:ℝ)<r.toRat:=by
     exact_mod_cast Ux.2 (UI B9)
    have se:(0:ℝ)<s.toRat*r.toRat:=by positivity
    have ht:=aV
     (((r+r:Do):ℚ):ℝ) se Kd
    simpa[R2,QI,mul_left_comm,Uu,
     UH,Uo]using ht
   have zE:=bd.mpr Cx
   have KW:z<0:=by
    have ht:mk (US (r:ah) ((Ud g))
      ((r+r:Do):ah) (s*(Ud v.out)))<0:=by
     simp only[US,eD,ji,eE,dx,
      cC,out_eq,←he]
     have qc:((r+r:Do):aq.{u})=
       (r:aq)+(r:aq):=by rw[Rg,R0]
     rw[qc]at xo⊢
     nlinarith only[xo]
    exact lt_of_le_of_lt (by simpa only[out_eq]using zE) ht
   exact QG ((bh tq hz).not_gt KW)
 ·have ht:=mk_lt_mk.mpr ((ah.ai.cR hv).trans_le C5)
  have uh:(r:aq)*(Ud x)<z:=by simpa only[hh,out_eq]using ht
  exact QG (sT.not_gt uh)
lemma cY{r:Do}(hr:r.num=1)
  {x a:aq.{u}}(ha:a∈ao ((Ud x))):a<(r:aq)*(Ud x):=by
 obtain rfl | ⟨v,hv,n,HS⟩:=a4 ha
 ·exact Qq (by exact_mod_cast Ux.2 (UI hr)) (a9 x)
 apply HS.trans_lt
 have yP:(0:ℝ)<r.toRat:=by exact_mod_cast Ux.2 (UI hr)
 have ht:=aV (n:ℝ) yP (an.mp hv).2
 simpa using ht
lemma ee{r:Do}(hr:r.num=1)
  (x:aq.{u}):ao ((r:aq)*(Ud x))=ao ((Ud x)):=by
 obtain hd | hd:=P9 r.den 1
 ·have he:r=1:=by
   rw[←Dyadic.cA hd,hr]
   simp
  simp[he]
 apply TC
 ·intro z hz
  obtain rfl | ⟨v,hv,n,NO⟩:=
   iO hr hd hz
  ·exact cj (a9 x)
  have Js:=(an.mp hv).2
  have jk:ab ((Ud x)) ((n:aq)*(Ud v)).af=
    (n:aq)*(Ud v):=by
   obtain⟨a,ha,rfl,hl⟩:=bZ.mp hv
   exact cH x a hl n
  have hn:(n:aq.{u})*(Ud v)<(r:aq)*(Ud x):=by
   have hh:(0:ℝ)<r.toRat:=by exact_mod_cast Ux.2 (UI hr)
   have ht:=aV (n:ℝ) hh Js
   simpa using ht
  have DU:=(an.mp hz).1
  have ht:=bY
   (ay hz).le (by rwa[DU]) hn.le
  rw[DU]at ht
  apply an.mpr
  refine⟨b6 jk ht, ?_⟩
  have hh:(r:aq.{u})*(Ud x)≤(Ud x):=
   Ts (bm x) (by exact_mod_cast Dyadic.vw (Dyadic.kS hr))
  exact(an.mp hz).2.trans_le hh
 ·exact aT
   (j4 r (UI hr) x)
lemma fj{r:Do}
  (hr:r.num=1)(hd:r.den≠1){x a:aq.{u}}
  (ha:a∈ao ((Ud x))):
  ab ((r:aq)*(Ud x))
   (((r + r : Do) : aq) * (Ud x) - a).af =
     ((r+r:Do):aq)*(Ud x)-a:=by
 have hq:=Dyadic.e9 hr hd
 have qc:((r+r:Do):aq.{u})=(r:aq)+(r:aq):=by
  rw[Rg,R0]
 have Df:=bh (a9 x) ha
 have haA:=(an.mp ha).2
 have tq:0<(r:aq.{u})*(Ud x):=
  Qq (by exact_mod_cast Ux.2 (UI hr)) (a9 x)
 have hL:∀z∈(· +-a)'' ao (((r+r:Do):aq)*(Ud x))∪
   (((r+r:Do):aq)*(Ud x)+·)'' ao (-a),
   z<(r:aq)*(Ud x):=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·rw[ee hq]at hp
   exact(add_le_of_nonpos_right (neg_nonpos.mpr Df)).trans_lt
    (cY hr hp)
  ·rw[nZ]at hp
   obtain⟨b,hb,rfl⟩:=hp
   have OU:=aA
    (an.mp ha).1 hb
   have OV:=(ak.mp OU).2
   have MD:((r+r:Do):aq.{u})*(Ud x)≤(Ud x):=
    Ts (bm x)
     (by exact_mod_cast Dyadic.vw (Dyadic.kS hq))
   have ht:((r+r:Do):aq.{u})*(Ud x)-b<0:=
    Qu.mpr (MD.trans_lt OV)
   simpa only[Qp]using ht.trans tq
 have hR:∀z∈(· +-a)'' aj (((r+r:Do):aq)*(Ud x))∪
   (((r+r:Do):aq)*(Ud x)+·)'' aj (-a),
   (r:aq)*(Ud x)<z:=by
  rintro z (⟨b,hb,rfl⟩ | ⟨p,hp,rfl⟩)
  ·have Fj:=(ak.mp hb).2
   have ht:=cY hr ha
   rw[qc,Qo]at Fj
   change(r:aq)*(Ud x)<b+-a
   linarith only[Fj,ht]
  ·rw[dL]at hp
   obtain⟨p,hp,rfl⟩:=hp
   have KX:=aT
    (an.mp ha).1 hp
   have ht:=cY hr KX
   rw[qc,Qo]
   change(r:aq)*(Ud x)<(r:aq)*(Ud x)+
    (r:aq)*(Ud x)+-p
   linarith only[ht]
 have ht:=bW
  (H:=fun z hz w hw↦(hL z hz).trans (hR w hw)) hL hR
 have he:=fE (((r+r:Do):aq)*(Ud x)) (-a)
 rw[←he]at ht
 simpa only[Qp]using ht
lemma g0{r:Do}
  (hr:r.num=1)(hd:r.den≠1){x a:aq.{u}}
  (ha:a∈ao ((Ud x))):
  (((r + r : Do) : aq) * (Ud x) - a).af = Uf
    ((((r+r:Do):aq)*(Ud x)).af.val+(ax a).val):=by
 let H:aq.{u}:=-(((r+r:Do):aq)*(Ud x))
 let t:aq.{u}:=-((r:aq)*(Ud x))
 have hq:=Dyadic.e9 hr hd
 have hR:aj t=aj H:=by
  dsimp only[t,H]
  rw[dL,dL,ee hr,
   ee hq]
 have hP:∀y∈ao ((Ud x)),
   ab t (H+y).af=H+y:=by
  intro y hy
  have ht:=ea
   (fj hr hd hy)
  have he:-(((r+r:Do):aq)*(Ud x)-y)=H+y:=by
   dsimp only[H]
   ring
  rw[←bg (((r+r:Do):aq)*(Ud x)-y),he]at ht
  exact ht
 have hB:∀y∈ao ((Ud x)),H+y≤t:=by
  intro y hy
  have ht:=cY hr hy
  have qc:((r+r:Do):aq.{u})=(r:aq)+(r:aq):=by
   rw[Rg,R0]
  dsimp only[H,t]
  rw[qc,Qo]
  linarith only[ht]
 have BM:H.support⊆IR x:=by
  have he:H=(ag.single x (-((r+r:Do).toRat:ℝ))).aB:=by
   rw[ag.bF,Uq,
    Uo,Rl]
  rw[he,ag.tO]
  intro z hz
  have OW:z=x:=Qf.mp (ag.support_single_subset hz)
  rw[OW]
  change x≤x
  exact L2
 have hG:∀y∈ao ((Ud x)),∀p∈ao H,p+y≤H:=
  fun _ hy _ hp↦(h5 BM hy hp).le
 have ht:=gO (a9 x) hR hP hB hG ha
 have he:H+a=-(((r+r:Do):aq)*(Ud x)-a):=by
  dsimp only[H]
  ring
 rw[he,bg]at ht
 simpa only[H,bg]using ht
lemma gP
  {r:Do}(B9:r.num=1)(hd:r.den≠1){x z:aq.{u}}
  (hz:z∈aj ((r:aq)*(Ud x))):
  ∃a∈ao ((Ud x)),((r+r:Do):aq)*(Ud x)-a≤z:=by
 have he:=dD (s:=ao x) (t:=aj x)
  (H:=aU x)
 generalize_proofs at he
 rw[aW]at he
 let g:ah.{u}:=(Ue (Ug (out '' ao x) (out '' aj x)) (by first | trivial | assumption | aesop))
 have:U6 g:=by assumption
 change x=mk g at he
 have hh:mk ((r:ah)*(Ud g))=(r:aq)*(Ud x):=by
  rw[eE,cC,dx,←he]
 have uT:=aw hz
 have sT:=(ak.mp hz).2
 have hn:¬ah.de z.out ((r:ah)*(Ud g)):=by
  intro h
  have hb:=h.dN
  exact uT.not_ge (by simpa only[hh,out_eq]using hb)
 rw[ah.jv]at hn
 rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
 ·have:=Ui hv
  have ht:=mk_lt_mk.mpr (Cx.trans_lt (ah.ai.dm hv))
  have uh:z<(r:aq)*(Ud x):=by simpa only[hh,out_eq]using ht
  exact QG (sT.not_gt uh)
 ·have hm:∃v∈(Uh .right ((r:ah)*(Ud g))),v≤z.out:=⟨v,hv,C5⟩
  rw[ah.nS]at hm
  rcases hm with⟨p,a,ha,b,hb,C5⟩
  cases p
  ·rw[UR B9 hd,
    ah.bn]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.nN,aD.rh]at hb
   rw[ah.dc]at hb
   obtain⟨s,hr,w,hw,rfl⟩:=hb
   rw[ah.bc]at hw
   obtain⟨v,hv,rfl⟩:=hw
   have Kd:=(ak.mp hv).2
   have yP:(0:ℝ)<s.toRat:=by exact_mod_cast(Ux.2 (show(0:Do)<s from hr))
   have HR:(0:ℝ)<r.toRat:=by
    exact_mod_cast Ux.2 (UI B9)
   have se:(0:ℝ)<s.toRat*r.toRat:=by positivity
   have ht:=aV
    (((r+r:Do):ℚ):ℝ) se Kd
   have xo:((r+r:Do):aq)*(Ud x)<
     (r:aq)*((s:aq)*(Ud v)):=by
    simpa[R2,QI,mul_left_comm,Uu,
     UH,Uo]using ht
   have zE:=bd.mpr C5
   have GB:(r:aq)*((s:aq)*(Ud v))≤z:=by
    simpa[US,eD,ji,eE,dx,cC,
     cC,out_eq]using zE
   exact⟨0,cj (a9 x),by simpa using xo.le.trans GB⟩
  ·rw [UR B9 hd,
    ah.bc]at ha
   obtain rfl:=Qf.mp ha
   simp only[aD.nN,aD.pe]at hb
   rw[ah.ds]at hb
   rcases hb with hb | ⟨s,hr,w,hw,rfl⟩
   ·obtain rfl:=Qf.mp hb
    have zE:=bd.mpr C5
    refine⟨0,cj (a9 x), ?_⟩
    simpa[US,eD,ji,eE,dx,cC,
     out_eq,←he]using zE
   ·rw [ah.bn] at hw
    obtain⟨v,hv,rfl⟩:=hw
    obtain⟨n,hn⟩:=RQ s
    have MB:(s:aq.{u})≤(n:aq):=by exact_mod_cast Dyadic.yu hn.le
    have MC:(r:aq.{u})≤1:=by
     exact_mod_cast Dyadic.vw (Dyadic.kS B9)
    have D9:(0:aq.{u})≤(s:aq):=by
     exact_mod_cast(Ux.2 (show(0:Do)<s from hr)).le
    have eW:=(Ts D9 MC).trans MB
    have zE:=bd.mpr C5
    have GB:((r+r:Do):aq)*(Ud x) -
      ((r:aq)*(s:aq))*(Ud v)≤z:=by
     have Iz:mk (US (r:ah) ((Ud g))
       ((r+r:Do):ah) (s*(Ud v.out)))=
       ((r + r : Do) : aq) * (Ud x) -
         ((r:aq)*(s:aq))*(Ud v):=by
      simp only[US,eD,ji,eE,dx,
       cC,cC,out_eq,←he]
      have qc:((r+r:Do):aq.{u})=
        (r:aq)+(r:aq):=by rw[Rg,R0]
      rw[qc]
      ring
     simpa only[Iz,out_eq]using zE
    have jk:ab ((Ud x)) ((n:aq)*(Ud v)).af=
      (n:aq)*(Ud v):=by
     obtain⟨a,ha,rfl,hl⟩:=bZ.mp hv
     exact cH x a hl n
    have yc:(n:aq)*(Ud v)<(Ud x):=by
     have ht:=d9 (n:ℝ) (an.mp hv).2
     simpa only[UG]using ht
    refine⟨(n:aq)*(Ud v),an.mpr ⟨jk,yc⟩, ?_⟩
    exact(sub_le_sub_left (QD eW (bm v)) _).trans GB
lemma pF{r:Do}
  (hr:r.num=1)(hd:r.den≠1)(x:aq.{u}):
  ((r : aq) * (Ud x)).af =
    Uf ((((r+r:Do):aq)*(Ud x)).af.val+
     ((Ud (ax x))).val):=by
 have Iw:0<ax ((Ud x)):=by
  simpa only[hO]using
   b5 (cj (a9 x))
 have FK:(0:rq.{u})<(ax ((Ud x))).val:=by
  simpa only[UY]using Uk.strictMono Iw
 have IC (a:aq.{u}) (ha:a∈ao ((Ud x))):
   (r:aq)*(Ud x)<((r+r:Do):aq)*(Ud x)-a:=by
  have ht:=cY hr ha
  have he:((r+r:Do):aq.{u})=(r:aq)+(r:aq):=by
   rw[Rg,R0]
  rw[he,Qo]
  linarith only[ht]
 rw[←qb]
 apply PV
 ·apply(cr _ _).mpr
  constructor
  ·intro p hp
   rw[ee hr]at hp
   have jk:=j4 (r+r)
    (UI (Dyadic.e9 hr hd)) x
   have hb:=aE
    (((r+r:Do):aq)*(Ud x)) ((Ud x)).af
   rw[jk]at hb
   apply(ay hp).trans_le
   exact hb.trans (Uf.monotone QE)
  ·intro p hp
   obtain⟨a,ha,GC⟩:=
    gP hr hd hp
   have EG:-p∈ao (-((r:aq)*(Ud x))):=
    cx.mpr hp
   have Ix:=a7 EG (QN GC)
    (QN (IC a ha).le)
   rw[bg,bg,g0 hr hd ha]at Ix
   apply Ix.trans_lt
   exact Uf.strictMono (Qb
    (Uk.strictMono (b5 ha)) _)
 ·apply Uk.le_iff_le.mp
  rw[Ul]
  apply(SM FK.ne').mpr
  intro d ho
  have Jf:Uf d<ax ((Ud x)):=Uf.lt_iff_lt.mpr ho
  obtain⟨a,ha,KT⟩:=cX Jf
  have hp:((r+r:Do):aq)*(Ud x)-a∈aj ((r:aq)*(Ud x)):=
   ak.mpr
    ⟨fj hr hd ha,IC a ha⟩
  have yc:=aw hp
  rw[g0 hr hd ha]at yc
  have Jr:d≤(ax a).val:=by
   simpa only[Ul]using Uk.monotone KT
  exact(PW Jr _).trans_lt (by
   simpa only[Ul]using Uk.strictMono yc)
lemma rT{r:Do}(hr:r.num=1){n:ℕ}
  (hd:r.den=2^n)(x:aq.{u}):
  ((r : aq) * (Ud x)).af = Uf
    (((Ud x)).af.val+((Ud (ax x))).val*(n:rq)):=by
 induction n generalizing r with
 | zero=>
  have Ke:r.den=1:=by simpa using hd
  have he:r=1:=by
   rw[←Dyadic.cA Ke,hr]
   simp
  simp[he]
 | succ n ih=>
  have Ke:r.den≠1:=by
   rw[hd,Qi]
   have hp:0<2^n:=by positivity
   omega
  rw[pF hr Ke,
   ih (Dyadic.e9 hr Ke)
    (Dyadic.nF hr hd),Ul]
  congr 1
  simp only[Ql,Qc,QJ,QC,GE]
lemma oo{r:Do}(hr:r.num=1){n:ℕ}
  (hd:r.den=2^n)(x:aq.{u}):
  (r:aq)*(Ud x)=ep ((Ud x)) (((Ud (ax x))).val*(n:rq)):=by
 have he:aQ (-((Ud x))) (((Ud (ax x))).val*(n:rq))=
   -((r:aq)*(Ud x)):=by
  apply(ij _ _ _).mpr
  constructor
  ·rw[bg,bg,rT hr hd]
  ·rw[dL,dL,ee hr]
 rw[dk,he,Qn]
lemma n1(n:ℕ)(x:aq.{u}):
  (2:aq)⁻¹^n*(Ud x)=
    ep ((Ud x)) (((Ud (ax x))).val*(n:rq)):=by
 let r:Do:=Dyadic.mkRat 1 (show 2^n∈Sb 2 from⟨n,rfl⟩)
 have hr:r.num=1:=by
  change r.toRat.num=1
  simp[r,U0,Ra]
 have hd:r.den=2^n:=by
  change r.toRat.den=2^n
  simp[r,U0,Ra]
 have GD:(r:aq.{u})=(2:aq)⁻¹^n:=by
  simp[r,U0,Ra,R2,inv_pow]
 rw[←GD]
 exact oo hr hd x
lemma l7(n:ℕ)(x:aq.{u}):
  ((2 : aq)⁻¹ ^ n * (Ud x)).af = Uf
    (((Ud x)).af.val+((Ud (ax x))).val*(n:rq)):=by
 rw[n1,ed]
lemma ki{s t:Se aq.{u}}
  [Sm.{u} s][Sm.{u} t]{H:∀a∈s,∀b∈t,a<b}{x:aq.{u}}
  (hL:∀z∈s,z<x)(hR:∀z∈t,x<z)(hx:x<((Ue (Ug s t) H))){r:Do}
  (hr:r.num=1)(hd:r.den≠1):
  ab ((Ud x)) ((r:aq)*(Ud ((Ue (Ug s t) H)))).af=
   (r:aq)*(Ud ((Ue (Ug s t) H))):=by
 rw[dD]at hx⊢
 generalize_proofs hn at hx⊢
 have hf:de x.out (Ue (Ug (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  constructor
  ·intro z hz
   rw[bn]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←bd,out_eq,out_eq]
   exact(hL z hz).not_ge
  ·intro z hz
   rw[bc]at hz
   obtain⟨z,hz,rfl⟩:=hz
   rw[←bd,out_eq,out_eq]
   exact(hR z hz).not_ge
 have Eu:x.out<(Ue (Ug (out '' s) (out '' t)) (by first | trivial | assumption | aesop)):=by
  rw[←mk_lt_mk,out_eq]
  exact hx
 have ht:=(hf.xX Eu hr hd).cO
 simpa only[eE,cC,dx,out_eq]using ht
lemma iP(x:aq.{u})
  (a:aa.{u})(ha:x<ab x a){r:Do}
  (hr:r.num=1)(hd:r.den≠1):
  ab ((Ud x)) ((r:aq)*(Ud (ab x a))).af=
   (r:aq)*(Ud (ab x a)):=by
 rw[gv x a]at ha⊢
 exact ki
  (s:={z:aq | z.af<a∧z<x})
  (t:={z:aq | z.af<a∧x<z})
  (H:=fun _ hz _ hw↦hz.2.trans hw.2)
  (fun _ hz↦hz.2) (fun _ hz↦hz.2) ha hr hd
lemma iG(x:aq.{u})
  (a:aa.{u})(ha:x<ab x a)(n:ℕ):
  ab ((Ud x))
   ((2 : aq)⁻¹ ^ n * (Ud (ab x a))).af =
     (2:aq)⁻¹^n*(Ud (ab x a)):=by
 cases n with
 | zero=>
  simpa only[RP,PZ]using hX x a
 | succ n=>
  let r:Do:=Dyadic.mkRat 1
   (show 2^(n+1)∈Sb 2 from⟨n+1,rfl⟩)
  have hr:r.num=1:=by
   change r.toRat.num=1
   simp[r,U0,Ra]
  have hd:r.den=2^(n+1):=by
   change r.toRat.den=2^(n+1)
   simp[r,U0,Ra]
  have Ke:r.den≠1:=by
   rw[hd,Qi]
   have hp:0<2^n:=by positivity
   omega
  have GD:(r:aq.{u})=(2:aq)⁻¹^(n+1):=by
   simp[r,U0,Ra,R2,inv_pow]
  rw[←GD]
  exact iP x a ha hr Ke
lemma fF{x v:aq.{u}}
  (hv:v∈aj x)(n:ℕ):
  (2:aq)⁻¹^n*(Ud v)∈aj ((Ud x)):=by
 obtain⟨a,ha,rfl,Kd⟩:=bq.mp hv
 apply ak.mpr
 refine⟨iG x a Kd n, ?_⟩
 have hr:(0:ℝ)<(2:ℝ)⁻¹^n:=by positivity
 have ht:=gM hr Kd
 have hm:=pv.{u} n
 rw[hm]at ht
 exact ht
lemma bf{x z:aq.{u}}
  (hz:z∈aj ((Ud x))):
  ∃v∈aj x,∃n:ℕ,(2:aq)⁻¹^n*(Ud v)≤z:=by
 have he:=dD (s:=ao x) (t:=aj x)
  (H:=aU x)
 generalize_proofs at he
 rw[aW]at he
 let g:ah.{u}:=(Ue (Ug (out '' ao x) (out '' aj x)) (by first | trivial | assumption | aesop))
 have:U6 g:=by assumption
 change x=mk g at he
 have KN:mk ((Ud g))=(Ud x):=by rw[dx,←he]
 have uT:=aw hz
 have sT:=(ak.mp hz).2
 have hn:¬de z.out ((Ud g)):=by
  intro h
  have hb:=h.dN
  exact uT.not_ge (by simpa only[KN,out_eq]using hb)
 rw[jv]at hn
 rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
 ·have:=Ui hv
  have ht:=mk_lt_mk.mpr (Cx.trans_lt (ai.dm hv))
  have uh:z<(Ud x):=by simpa only[KN,out_eq]using ht
  exact QG (sT.not_gt uh)
 ·rw[dc]at hv
  obtain⟨r,hr,w,hw,rfl⟩:=hv
  rw[bc]at hw
  obtain⟨v,hv,rfl⟩:=hw
  have se:(0:ℝ)<r.toRat:=by exact_mod_cast(Ux.2 (show(0:Do)<r from hr))
  obtain⟨n,hn⟩:=SD se (show(2:ℝ)⁻¹<1 by norm_num)
  have eW:(2:aq.{u})⁻¹^n≤(r:aq):=by
   have ht:=UQ.mpr hn.le
   simpa only[pv,Uo]using ht
  have zE:(r:aq)*(Ud v)≤z:=by
   simpa only[eE,dx,cC,out_eq]using bd.mpr C5
  exact⟨v,hv,n,(QD eW (bm v)).trans zE⟩
end aq
namespace aq
open Set Order
lemma cN{x v:aq.{u}}
  (hv:v∈ao x)(n:ℕ):(n:aq)*(Ud v)∈ao ((Ud x)):=by
 obtain⟨a,ha,rfl,Js⟩:=bZ.mp hv
 apply an.mpr
 refine⟨cH x a Js n, ?_⟩
 have ht:=d9 (n:ℝ) Js
 simpa only[UG]using ht
lemma k8(x:aq.{u}):
  ao (aP x)=ao x:=by
 rw[←kR,h6]
lemma fU(x:aq.{u}):
  aj (aP x)=insert x (aj x):=by
 rw[←kR,dk,lJ,dL,
  cD,Set.image_insert_eq,Qn,←dL,Qn]
end aq
section
open Ordinal
instance Sigma.Lex.Hk{ι:Type*}{A:ι→Type*}
  [LT ι][We ι]
  [∀i,LT (A i)][∀i,We (A i)]:
  We (Σₗ i,A i):=by
 refine⟨((WellFounded.psigma_lex (α:=ι) (β:=A)
  (RW:Wl ((· <·):ι→ι→Prop))
  (fun i↦(RW:Wl ((· <·):A i→A i→Prop)))).onFun
  (f:=fun x:Σₗ i,A i↦(⟨(AE x).1,(AE x).2⟩:PSigma A))).mono ?_⟩
 rintro⟨i,x⟩ ⟨j,y⟩ h
 cases h with
 | left a b hij=>exact Qd _ _ hij
 | right a b hab=>exact Qe _ hab
def A6{n:ℕ}(A:Fin (n+1)→Type u)
  [∀i,L1 (A i)]:
  (Σₗ i,A i)≃o (A 0⊕ₗ (Σₗ i:Fin n,A i.succ)) where
 toFun x:=Ss (fun a↦H4 (Sum.inl a))
  (fun i a↦H4 (Sum.inr (H4 ⟨i,a⟩))) (AE x).1 (AE x).2
 invFun y:=Sum.elim (fun a↦H4 ⟨0,a⟩)
  (fun x↦H4 ⟨(AE x).1.succ,(AE x).2⟩) (AE y)
 left_inv x:=by
  obtain⟨i,a⟩:=x
  induction i using Ss<;>rfl
 right_inv y:=by
  induction y using Lex.rec
  rename_i y
  obtain a | ⟨i,a⟩:=y<;>rfl
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sum.Lex ((· ≤·):A 0→A 0→Prop)
   (Sigma.Lex ((· <·):Fin n→Fin n→Prop) (fun i a b↦a≤b))
   (Ss (motive:=fun i↦A i→A 0⊕(Σ i:Fin n,A i.succ))
     Sum.inl (fun i a↦Sum.inr ⟨i,a⟩) i a)
   (Ss (motive:=fun i↦A i→A 0⊕(Σ i:Fin n,A i.succ))
     Sum.inl (fun i a↦Sum.inr ⟨i,a⟩) j b)↔
   Sigma.Lex ((· <·):Fin (n+1)→Fin (n+1)→Prop)
    (fun i a b↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  induction i using Ss<;>induction j using Ss
  ·simp[Sa]
  ·simp[Sa]
  ·simp[Sa]
  ·rename_i i j
   by_cases h:i=j
   ·subst j
    simp[Sa]
   ·simp[Sa,h]
lemma Ordinal.BN{n:ℕ}(A:Fin n→Type u)
  [∀i,L1 (A i)][∀i,We (A i)]:
  typeLT (Σₗ i:Fin n,A i)=(List.ofFn (fun i↦typeLT (A i))).sum:=by
 induction n with
 | zero=>
  have:RB (Σₗ i:Fin 0,A i):=⟨fun x↦Fin.elim0 x.1⟩
  rw[Tf,List.ofFn_zero,List.sum_nil]
 | succ n ih=>
  rw[(A6 A).toRelIsoLT.ordinalType_congr,vV,
   ih (fun i↦A i.succ),List.ofFn_succ,RM]
end
namespace Ordinal
def EH{I:Type u}[L1 I]{A B:I→Type u}
  [∀i,L1 (A i)][∀i,L1 (B i)](e:∀i,A i≃o B i):
  (Σₗ i,A i)≃o (Σₗ i,B i) where
 toEquiv:=AE.trans ((Equiv.sigmaCongrRight (fun i↦(e i).toEquiv)).trans H4)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:B i)↦a≤b) ⟨i,e i a⟩ ⟨j,e j b⟩↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Sa]
  ·simp[Sa,h]
def F5{I:Type u}[L1 I](A:I→Type u)(B:Type u)
  [∀i,L1 (A i)][L1 B]:
  (Σₗ i,A i×ₗ B)≃o ((Σₗ i,A i)×ₗ B) where
 toFun z:=H4 (H4 ⟨(AE z).1,(AE (AE z).2).1⟩,(AE (AE z).2).2)
 invFun z:=H4 ⟨(AE (AE z).1).1,
  H4 ((AE (AE z).1).2,(AE z).2)⟩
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
   simp[Prod.lex_def,Sa]
  ·simp[Prod.lex_def,Sa,h]
def Ca{I:Type u}[L1 I](A:I→Type u)
  [∀i,L1 (A i)](j:I):
  ((Σₗ i:Co j,A i.1)⊕ₗ (Σₗ i:IR j,A i.1))≃o (Σₗ i,A i):=by
 let f:((Σₗ i:Co j,A i.1)⊕ₗ (Σₗ i:IR j,A i.1))→(Σₗ i,A i):=
  fun z↦Sum.elim (fun z↦H4 ⟨(AE z).1.1,(AE z).2⟩)
   (fun z↦H4 ⟨(AE z).1.1,(AE z).2⟩) (AE z)
 have hf:St f:=by
  intro z w h
  change Sum.Lex ((· <·):(Σₗ i:Co j,A i.1)→_→Prop)
   ((· <·):(Σₗ i:IR j,A i.1)→_→Prop) (AE z) (AE w)at h
  cases h with
  | inl h=>
   rename_i z w
   obtain⟨⟨i,hi⟩,a⟩:=z
   obtain⟨⟨k,hk⟩,b⟩:=w
   change Sigma.Lex ((· <·):Co j→ Co j→Prop)
    (fun i (a b:A i.1)↦a<b) ⟨⟨i,hi⟩,a⟩ ⟨⟨k,hk⟩,b⟩at h
   change Sigma.Lex ((· <·):I→I→Prop)
    (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩
   cases h with
   | left a b h=>exact Si _ _ h
   | right a b h=>exact Sg _ _ h
  | inr h=>
   rename_i z w
   obtain⟨⟨i,hi⟩,a⟩:=z
   obtain⟨⟨k,hk⟩,b⟩:=w
   change Sigma.Lex ((· <·):IR j→IR j→Prop)
    (fun i (a b:A i.1)↦a<b) ⟨⟨i,hi⟩,a⟩ ⟨⟨k,hk⟩,b⟩at h
   change Sigma.Lex ((· <·):I→I→Prop)
    (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩
   cases h with
   | left a b h=>exact Si _ _ h
   | right a b h=>exact Sg _ _ h
  | sep z w=>exact Si _ _ ((AE z).1.2.trans_le (AE w).1.2)
 apply TZ (S9 f hf)
 rintro⟨i,t⟩
 by_cases h:i<j
 ·exact⟨H4 (Sum.inl (H4 ⟨⟨i,h⟩,t⟩)),rfl⟩
 ·exact⟨H4 (Sum.inr (H4 ⟨⟨i,Qg h⟩,t⟩)),rfl⟩
lemma ob{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](j:I):
  typeLT (Σₗ i,A i)=
   typeLT (Σₗ i:Co j,A i.1)+typeLT (Σₗ i:IR j,A i.1):=by
 rw[←(Ca A j).toRelIsoLT.ordinalType_congr,vV]
lemma ks{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]
  (m:rq.{u})
  (hm:∀i,∃j,i<j∧typeLT (Σₗ k:Co j,A k.1)≤ m):
  typeLT (Σₗ i,A i)≤ m:=by
 by_contra h
 obtain⟨z,hz⟩:=Ordinal.typein_surj ((· <·):(Σₗ i,A i)→_→Prop)
  (QA h)
 obtain⟨k,b⟩:=z
 let z:(Σₗ i,A i):=H4 ⟨k,b⟩
 change Ordinal.typein ((· <·):(Σₗ i,A i)→_→Prop) z=m at hz
 obtain⟨j,hj,ME⟩:=hm k
 let z':(Σₗ k:Co j,A k.1):=H4 ⟨⟨k,hj⟩,b⟩
 have hi (w:Co z):(AE w.1).1<j:=by
  have hw:=w.2
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) (AE w.1) ⟨k,b⟩at hw
  rcases Sa.mp hw with hw | ⟨hw,_⟩
  ·exact hw.trans hj
  ·exact hw.le.trans_lt hj
 let f:Co z→ Co z':=fun w↦
  ⟨H4 ⟨⟨(AE w.1).1,hi w⟩,(AE w.1).2⟩,by
    obtain⟨⟨i,a⟩,hw⟩:=w
    change Sigma.Lex ((· <·):I→I→Prop)
     (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩at hw
    change Sigma.Lex ((· <·):Co j→ Co j→Prop)
     (fun i (a b:A i.1)↦a<b) ⟨⟨i,_⟩,a⟩ ⟨⟨k,hj⟩,b⟩
    cases hw with
    | left a b h=>exact Si _ _ h
    | right a b h=>exact Sg _ _ h⟩
 have hf:St f:=by
  rintro⟨⟨i,a⟩,hi⟩ ⟨⟨k,b⟩,hk⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a<b) ⟨i,a⟩ ⟨k,b⟩at h
  cases h with
  | left a b h=>exact Si _ _ h
  | right a b h=>exact Sg _ _ h
 have ht:=(Re f hf).ordinal_type_le
 rw[Te,Te,hz]at ht
 exact(ht.trans_lt (T7 _ z')).not_ge ME
lemma qG{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](S:Se I):
  typeLT (Σₗ i:S,A i.1)≤typeLT (Σₗ i,A i):=by
 let f:(Σₗ i:S,A i.1)→(Σₗ i,A i):=fun z↦H4 ⟨(AE z).1.1,(AE z).2⟩
 have hf:St f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun i (a b:A i.1)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Si _ _ h
  | right a b h=>exact Sg _ _ h
 exact(Re f hf).ordinal_type_le
lemma uY{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]
  {S T:Se I}(MF:S⊆T):
  typeLT (Σₗ i:S,A i.1)≤typeLT (Σₗ i:T,A i.1):=by
 let f:(Σₗ i:S,A i.1)→(Σₗ i:T,A i.1):=
  fun z↦H4 ⟨⟨(AE z).1.1,MF (AE z).1.2⟩,(AE z).2⟩
 have hf:St f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun i (a b:A i.1)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Si _ _ h
  | right a b h=>exact Sg _ _ h
 exact(Re f hf).ordinal_type_le
lemma vN{I:Type u}[L1 I][We I][NoMaxOrder I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]:
  typeLT (Σₗ i,A i)=⨆j:I,typeLT (Σₗ i:Co j,A i.1):=by
 apply PV
 ·apply ks
  intro i
  obtain⟨j,hij⟩:=exists_gt i
  exact⟨j,hij,Ordinal.le_iSup _ j⟩
 ·exact Ordinal.iSup_le (fun j↦qG A (Co j))
lemma n2{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)]
  (c m:rq.{u})(MG:c≤ m)
  (hm:∀i,∃j,i<j∧c+typeLT (Σₗ k:Co j,A k.1)≤ m):
  c+typeLT (Σₗ i,A i)≤ m:=by
 by_cases hI:RZ I
 ·let:RZ I:=hI
  let:NoMaxOrder I:=⟨fun i↦⟨(hm i).choose,(hm i).choose_spec.1⟩⟩
  rw[vN,Ordinal.add_iSup]
  apply Ordinal.iSup_le
  intro i
  obtain⟨j,hij,ME⟩:=hm i
  exact(PW (uY A (S:=Co i) (T:=Co j)
   (fun _ hk↦lt_trans hk hij)) c).trans ME
 ·have:RB I:=not_nonempty_iff.mp hI
  have:RB (Σₗ i,A i):=⟨fun z↦S8 (AE z).1⟩
  rwa[Tf,PY]
def Cc{I J:Type u}[L1 I][L1 J]
  {A:I→Type u}{B:J→Type u}
  [∀i,L1 (A i)][∀j,L1 (B j)]
  (e:I≃o J)(f:∀i,A i≃o B (e i)):(Σₗ i,A i)≃o (Σₗ j,B j) where
 toEquiv:=AE.trans ((Equiv.sigmaCongr e.toEquiv (fun i↦(f i).toEquiv)).trans H4)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Sigma.Lex ((· <·):J→J→Prop)
   (fun j (a b:B j)↦a≤b) ⟨e i,f i a⟩ ⟨e j,f j b⟩↔
   Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:A i)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Sa]
  ·simp[Sa,h]
lemma jT{I J:Type u}
  [L1 I][We I][L1 J][We J]
  (A:I→Type u)(B:J→Type u)
  [∀i,L1 (A i)][∀i,We (A i)]
  [∀j,L1 (B j)][∀j,We (B j)]
  (e:I≃o J)(h:∀i,typeLT (A i)=typeLT (B (e i))):
  typeLT (Σₗ i,A i)=typeLT (Σₗ j,B j):=by
 let f (i:I):=TH (Rs (Ordinal.type_eq.mp (h i)))
 exact(Cc e f).toRelIsoLT.ordinalType_congr
def Cd(I A:Type u)[L1 I][L1 A]:
  (Σₗ _i:I,A)≃o (I×ₗ A) where
 toEquiv:=AE.trans ((Equiv.sigmaEquivProd I A).trans H4)
 map_rel_iff':=by
  rintro⟨i,a⟩ ⟨j,b⟩
  change Prod.Lex ((· <·):I→I→Prop) ((· ≤·):A→A→Prop)
   (i,a) (j,b)↔Sigma.Lex ((· <·):I→I→Prop)
   (fun _ (a b:A)↦a≤b) ⟨i,a⟩ ⟨j,b⟩
  by_cases h:i=j
  ·subst j
   simp[Prod.lex_def,Sa]
  ·simp[Prod.lex_def,Sa,h]
lemma uZ(I A:Type u)
  [L1 I][We I][L1 A][We A]:
  typeLT (Σₗ _i:I,A)=(typeLT A)*typeLT I:=by
 rw[(Cd I A).toRelIsoLT.ordinalType_congr,zV]
lemma xY{I:Type u}[L1 I][We I]
  (A:I→Type u)[∀i,L1 (A i)][∀i,We (A i)](j:I):
  typeLT (A j)≤typeLT (Σₗ i,A i):=by
 let f:A j→(Σₗ i,A i):=fun a↦H4 ⟨j,a⟩
 have hf:St f:=fun _ _ h↦Sg _ _ h
 exact(Re f hf).ordinal_type_le
end Ordinal
namespace aa
open Ordinal
lemma rB{I:Type u}[L1 I][We I]
  (p:I→aa.{u})(a:aa.{u})(hp:St p)
  (ha:∀i,p i<a):
  of (1+typeLT (Σₗ i,((Ud (p i+1))).val.ToType))≤(Ud a):=by
 obtain rfl | Df:=P9 a 0
 ·have:RB I:=⟨fun i↦(not_lt_of_ge (bot_le:(0:aa.{u})≤p i)) (ha i)⟩
  have:RB (Σₗ i,((Ud (p i+1))).val.ToType):=
   ⟨fun z↦S8 (AE z).1⟩
  simp only[Tf,PY,Ej,iE,le_refl]
 let W:=(Σₗ i,((Ud (p i+1))).val.ToType)
 have fv (i:I) (t:((Ud (p i+1))).val.ToType):
   ((Ud (p i))).val+t.toOrd.1<((Ud (p i+1))).val:=by
  exact Ordinal.isPrincipal_add_omega0_opow _
   (val.strictMono (p3.mpr (Ri (p i)))) t.toOrd.2
 let f:W→((Ud a)).val.ToType:=fun z↦AP
  ⟨((Ud (p (AE z).1))).val + (AE z).2.toOrd.1,
    (fv _ _).trans_le (val.monotone (g6.mpr
      (QO.mpr (ha _))))⟩
 have hf:St f:=by
  rintro⟨i,s⟩ ⟨j,t⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun(i:I) (a b:((Ud (p i+1))).val.ToType)↦a<b) ⟨i,s⟩ ⟨j,t⟩at h
  apply AP.strictMono
  change((Ud (p i))).val+s.toOrd.1<((Ud (p j))).val+t.toOrd.1
  cases h with
  | left s t h=>
   exact(fv _ _).trans_le ((val.monotone (g6.mpr
    (QO.mpr (hp h)))).trans QE)
  | right s t h=>
   exact(QR _).strictMono (AP.symm.strictMono h)
 have ht:typeLT W≤((Ud a)).val:=
  (Re f hf).ordinal_type_le.trans_eq (Qt _)
 have h1:(1:rq.{u})<((Ud a)).val:=by
  have h:(1:aa.{u})<(Ud a):=by
   simpa only[iE]using p3.mpr (SY.mpr Df)
  simpa only[Ba]using val.strictMono h
 apply of.monotone
 calc
  1+typeLT W≤1+((Ud a)).val:=PW ht _
  _=((Ud a)).val:=by simpa only[oy]using Ordinal.add_omega0_opow h1
lemma rC{I:Type u}[L1 I][We I]
  (p:I→aa.{u})(a:aa.{u})
  (hc:∀b<a,∃i,b≤p i):
  (Ud a)≤of (1+typeLT (Σₗ i,((Ud (p i+1))).val.ToType)):=by
 obtain rfl | Df:=P9 a 0
 ·simpa only[iE,Ej]using(of.monotone
   (QE:(1:rq.{u})≤1+typeLT (Σₗ i,((Ud (p i+1))).val.ToType)))
 apply(tH Df).mpr
 intro b hb n
 obtain⟨i,hi⟩:=hc b hb
 let W:=(Σₗ i,((Ud (p i+1))).val.ToType)
 let f:((Ud (p i+1))).val.ToType→W:=fun t↦H4 ⟨i,t⟩
 have hf:St f:=fun _ _ h↦Sg _ _ h
 have ht:((Ud (p i+1))).val≤typeLT W:=by
  simpa only[Qt]using(Re f hf).ordinal_type_le
 exact(fX (hi.trans_lt (Ri (p i))) n).le.trans
  (of.monotone (ht.trans le_add_self))
lemma l8{I:Type u}[L1 I][We I]
  (p:I→aa.{u})(a:aa.{u})(hp:St p)
  (ha:∀i,p i<a)(hc:∀b<a,∃i,b≤p i):
  of (1+typeLT (Σₗ i,((Ud (p i+1))).val.ToType))=(Ud a):=
 PV (rB p a hp ha)
  (rC p a hc)
end aa
namespace aq
open Ordinal Order
lemma tc{I J:Type u}{A:I→Type u}{B:J→Type u}
  [L1 I][We I][L1 J][We J]
  [∀i,L1 (A i)][∀i,We (A i)]
  [∀j,L1 (B j)][∀j,We (B j)]
  (e:I↪o J)(f:∀i,A i↪o B (e i)):
  typeLT (Σₗ i,A i)≤typeLT (Σₗ j,B j):=by
 let g:(Σₗ i,A i)→(Σₗ j,B j):=fun z↦
  H4 ⟨e (AE z).1,f (AE z).1 (AE z).2⟩
 have hg:St g:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun(i:I) (a b:A i)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Si _ _ (e.strictMono h)
  | right a b h=>exact Sg _ _ ((f _).strictMono h)
 exact(Re g hg).ordinal_type_le
lemma td{I J:Type u}{A:I→Type u}{B:J→Type u}
  [L1 I][We I][L1 J][We J]
  [∀i,L1 (A i)][∀i,We (A i)]
  [∀j,L1 (B j)][∀j,We (B j)]
  (e:I↪o J)(f:∀i,A i↪o B (e i))(j:J)(b:B j)
  (hj:∀i,e i<j):typeLT (Σₗ i,A i)<typeLT (Σₗ j,B j):=by
 let z:(Σₗ j,B j):=H4 ⟨j,b⟩
 let g:(Σₗ i,A i)→ Co z:=fun y↦
  ⟨H4 ⟨e (AE y).1,f (AE y).1 (AE y).2⟩,
    Si _ _ (hj (AE y).1)⟩
 have hg:St g:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun(i:I) (a b:A i)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left a b h=>exact Si _ _ (e.strictMono h)
  | right a b h=>exact Sg _ _ ((f _).strictMono h)
 exact((Re g hg).ordinal_type_le.trans_eq
  (Te z)).trans_lt (T7 _ z)
lemma wv{I:Type u}(A:I→Type u)
  [L1 I][We I][RB I]
  [∀i,L1 (A i)][∀i,We (A i)]:
  typeLT (Σₗ i,A i)=0:=by
 have:RB (Σₗ i,A i):=⟨fun z↦S8 (AE z).1⟩
 exact Tf _
def dG(x:aq.{u})(S:Se x.af.val.ToType):aa.{u}:=
 Uf (1+typeLT (Σₗ i:S,
  ((Ud (ax (ab x (Uf i.1.toOrd.1))+1))).val.ToType))
lemma eH(x:aq.{u})(S:Se x.af.val.ToType):
  dG x S=Uf (1+typeLT (Σₗ i:S,
   ((Ud (ax (ab x (Uf i.1.toOrd.1))+1))).val.ToType)):=by
 unfold dG
 rfl
lemma oc(x:aq.{u}):Monotone (dG x):=by
 intro S T MF
 rw[eH,eH]
 apply Uf.monotone
 apply PW
 let W (i:x.af.val.ToType):=
  ((Ud (ax (ab x (Uf i.toOrd.1))+1))).val.ToType
 let f:(Σₗ i:S,W i.1)→(Σₗ i:T,W i.1):=
  fun z↦H4 ⟨⟨(AE z).1.1,MF (AE z).1.2⟩,(AE z).2⟩
 have hf:St f:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  change Sigma.Lex ((· <·):S→S→Prop)
   (fun(i:S) (a b:W i.1)↦a<b) ⟨i,a⟩ ⟨j,b⟩at h
  cases h with
  | left i j h=>exact Si _ _ h
  | right a b h=>exact Sg _ _ h
 exact(Re f hf).ordinal_type_le
def a8(C x:aq.{u}):Se x.af.val.ToType:=
 {i | ab x (Uf i.toOrd.1)<x∨
  ab x (Uf i.toOrd.1)≤C}
lemma dv{C x:aq.{u}}{i:x.af.val.ToType}:
  i∈a8 C x↔ab x (Uf i.toOrd.1)<x∨
   ab x (Uf i.toOrd.1)≤C:=by
 unfold a8
 rfl
def aO(C x:aq.{u}):aa.{u}:=
 dG x (a8 C x)
lemma f8(C x:aq.{u}):
  aO C x=dG x (a8 C x):=by
 unfold aO
 rfl
lemma fZ(C x:aq.{u}):
  aO C x=dG x
   {i | ab x (Uf i.toOrd.1)<x∨
    ab x (Uf i.toOrd.1)≤C}:=by
 unfold aO a8
 rfl
lemma eZ(C:aq.{u})
  {x:aq.{u}}{b:aa.{u}}(hb:x.af=b):
  aO C x=Uf (1+typeLT (Σₗ i:
   {i:b.val.ToType | ab x (Uf i.toOrd.1)<x∨
    ab x (Uf i.toOrd.1)≤C},
   ((Ud (ax (ab x (Uf i.1.toOrd.1))+1))).val.ToType)):=by
 subst b
 rw[fZ,eH]
lemma wx(x:aq.{u}):Monotone (fun C↦aO C x):=by
 intro C D OX
 change aO C x≤aO D x
 rw[fZ,fZ]
 apply oc
 intro i hi
 exact hi.imp_right (fun h↦h.trans OX)
lemma wy(x:aq.{u}):
  aO x x=dG x
   {i | ab x (Uf i.toOrd.1)<x}:=by
 rw[fZ]
 congr 1
 ext i
 change(_∨_)↔_
 have hi:Uf i.toOrd.1<x.af:=Uf.strictMono (CO.1 i.toOrd.2)
 have xW:ab x (Uf i.toOrd.1)≠x:=by
  intro he
  have hb:=aJ x hi.le
  rw[he]at hb
  exact hi.ne hb.symm
 exact⟨fun h↦h.elim id (fun h↦h.lt_of_ne xW),Lt⟩
lemma mv(C x:aq.{u})
  {a:aa.{u}}
  (ha:a≤x.af):
  aO C (ab x a)≤aO C x∧
   (a<x.af→(ab x a<x∨ab x a≤C)→
     aO C (ab x a)<aO C x):=by
 rw[eZ C (aJ x ha),
  eZ C rfl]
 let S:={i:a.val.ToType |
  ab (ab x a) (Uf i.toOrd.1)<
   ab x a∨
  ab (ab x a) (Uf i.toOrd.1)≤C}
 let T:={i:x.af.val.ToType |
  ab x (Uf i.toOrd.1)<x∨
  ab x (Uf i.toOrd.1)≤C}
 have hv (i:a.val.ToType):
   ab (ab x a) (Uf i.toOrd.1)=
    ab x (Uf i.toOrd.1):=
  aR x (Uf.strictMono (CO.1 i.toOrd.2)).le ha
 let f:S→T:=fun i↦
  ⟨AP ⟨i.1.toOrd.1,CO.2 ((CO.1 i.1.toOrd.2).trans_le (Uk.monotone ha))⟩,by
    change ab x (Uf ((AP _).toOrd.1))<x∨
     ab x (Uf ((AP _).toOrd.1))≤C
    simp only[Qs,Qm]
    have h:=i.2
    change _∨_ at h
    rw[hv i.1]at h
    exact h.imp_left ((b3 x
     (Uf.strictMono (CO.1 i.1.toOrd.2)) ha).mp)⟩
 have hf:St f:=by
  intro i j hij
  change AP _<AP _
  exact AP.strictMono (AP.symm.strictMono hij)
 let W (i:S):=((Ud (ax (ab (ab x a)
  (Uf i.1.toOrd.1))+1))).val.ToType
 let V (i:T):=((Ud (ax (ab x
  (Uf i.1.toOrd.1))+1))).val.ToType
 have hF (i:S):RZ (W i≃o V (f i)):=by
  have he:typeLT
   ((Ud (ax (ab (ab x a)
     (Uf i.1.toOrd.1))+1))).val.ToType=typeLT
   ((Ud (ax (ab x (Uf (f i).1.toOrd.1))+1))).val.ToType:=by
   simp only[Qt,f,Qs,Qm,hv]
  exact⟨TH (Rs (Ordinal.type_eq.mp he))⟩
 let F:∀i:S,W i↪o V (f i):=fun i↦(Rs (hF i)).toOrderEmbedding
 constructor
 ·apply Uf.monotone
  apply PW
  exact tc (S9 f hf) F
 ·intro BY hr
  apply Uf.strictMono
  apply(QR 1).strictMono
  let j:T:=⟨AP ⟨a.val,Uk.strictMono BY⟩,by
   change ab x (Uf ((AP _).toOrd.1))<x∨
    ab x (Uf ((AP _).toOrd.1))≤C
   simpa only[Qs,Qm,Uy]using hr⟩
  let b:V j:=AP ⟨0,aa.a9 _⟩
  apply td (S9 f hf) F j b
  intro i
  change AP _<AP _
  exact AP.strictMono (CO.1 i.1.toOrd.2)
lemma i1(C x:aq.{u}){a:aa.{u}}
  (ha:a≤x.af):
  aO C (ab x a)≤aO C x:=
 (mv C x ha).1
@[simp]
lemma qH(C:aq.{u}):aO C 0=1:=by
 rw[eZ C d3,UY]
 rw[wv,PY,aa.Ej]
lemma k9{C x:aq.{u}}
  {a b:aa.{u}}(hab:a≤b)(hb:b≤x.af)
  (KY:x<ab x a)(NR:ab x a≤C):
  ab x b≤C:=by
 rcases hab.lt_or_eq with hab | rfl
 ·apply Sk ?_ NR
  apply Qg
  intro h
  exact KY.not_gt ((b3 x hab hb).mp h)
 ·exact NR
lemma gE(x:aq.{u}):
  dG x {i | ab x (Uf i.toOrd.1)<x}=
   (Ud (ax x)):=by
 rw[eH]
 let S:={i:x.af.val.ToType |
  ab x (Uf i.toOrd.1)<x}
 let p:S→aa.{u}:=fun i↦
  ax (ab x (Uf i.1.toOrd.1))
 apply aa.l8 p (ax x)
 ·intro i j hij
  have MH:Uf i.1.toOrd.1<Uf j.1.toOrd.1:=
   Uf.strictMono (AP.symm.strictMono hij)
  have MI:Uf j.1.toOrd.1<x.af:=
   Uf.strictMono (CO.1 j.1.toOrd.2)
  have hv:=aR x MH.le MI.le
  have hi:Uf i.1.toOrd.1<
    (ab x (Uf j.1.toOrd.1)).af:=by
   rw[aJ x MI.le]
   exact MH
  have hl:ab (ab x (Uf j.1.toOrd.1))
    (Uf i.1.toOrd.1)<ab x (Uf j.1.toOrd.1):=by
   rw[hv]
   exact(b3 x MH MI.le).mpr i.2
  have h:=ct _ hi hl
  rw[hv]at h
  exact h
 ·intro i
  exact ct x (Uf.strictMono (CO.1 i.1.toOrd.2)) i.2
 ·intro b hb
  obtain⟨z,hz,Jm⟩:=cX hb
  obtain⟨a,ha,Gx,hl⟩:=bZ.mp hz
  let i:S:=⟨AP ⟨a.val,Uk.strictMono ha⟩,by
   change ab x (Uf ((AP _).toOrd.1))<x
   simpa only[Qs,Qm,Uy,Gx]
    using hl⟩
  refine⟨i, ?_⟩
  change b≤ax (ab x (Uf i.1.toOrd.1))
  simpa only[i,Qs,Qm,Uy,Gx]
   using Jm
@[simp]
lemma rD(x:aq.{u}):
  aO x x=(Ud (ax x)):=by
 rw[wy,gE]
lemma o8(C x:aq.{u}):
  (Ud (ax x))≤aO C x:=by
 rw[←gE x,fZ]
 apply oc
 exact fun _ hi↦Lt hi
end aq
namespace aq
open Ordinal
lemma h7(C x:aq.{u})
  (j:a8 C x):
  aO C (ab x (Uf j.1.toOrd.1))=
   Uf (1+typeLT (Σₗ i:Co j,
    ((Ud (ax (ab x (Uf i.1.1.toOrd.1))+1))).val.ToType)):=by
 let a:aa.{u}:=Uf j.1.toOrd.1
 have ha:a<x.af:=Uf.strictMono (CO.1 j.1.toOrd.2)
 rw[eZ C (aJ x ha.le)]
 let S:={i:a.val.ToType |
  ab (ab x a) (Uf i.toOrd.1)<
   ab x a∨
  ab (ab x a) (Uf i.toOrd.1)≤C}
 have hv (i:a.val.ToType):
   ab (ab x a) (Uf i.toOrd.1)=
    ab x (Uf i.toOrd.1):=
  aR x (Uf.strictMono (CO.1 i.toOrd.2)).le ha.le
 let f:S→ Co j:=fun i↦
  ⟨⟨AP ⟨i.1.toOrd.1, CO.2 ((CO.1 i.1.toOrd.2).trans (Uk.strictMono ha))⟩, by
    apply dv.mpr
    simp only[Qs,Qm]
    have h:=i.2
    change _∨_ at h
    rw[hv i.1]at h
    exact h.imp_left ((b3 x
     (Uf.strictMono (CO.1 i.1.toOrd.2)) ha.le).mp)⟩,by
    change AP _<j.1
    apply AP.symm.lt_iff_lt.mp
    rw[Qm]
    change i.1.toOrd.1<j.1.toOrd.1
    exact(CO.1 i.1.toOrd.2).trans_eq (Ul _)⟩
 have hf:St f:=by
  intro i k KJ
  change AP _<AP _
  exact AP.strictMono (AP.symm.strictMono KJ)
 have KZ:TN f:=by
  rintro⟨i,hij⟩
  have NS:i.1.toOrd.1<a.val:=by
   have h:=AP.symm.strictMono hij
   change i.1.toOrd.1<j.1.toOrd.1 at h
   exact h.trans_eq (Ul _).symm
  let i':a.val.ToType:=AP ⟨i.1.toOrd.1,NS⟩
  have wd:i'∈S:=by
   have hi:=dv.mp i.2
   change _∨_
   rw[hv i']
   simp only[i',Qs,Qm]
   exact hi.imp_left ((b3 x
    (Uf.strictMono NS) ha.le).mpr)
  refine⟨⟨i',wd⟩, ?_⟩
  apply Sy
  apply Sy
  apply AP.symm.injective
  apply Sy
  simp only[f,i',Qs,Qm]
 let e:S≃o Co j:=TZ (S9 f hf) KZ
 let W (i:S):=((Ud (ax (ab (ab x a)
  (Uf i.1.toOrd.1))+1))).val.ToType
 let V (i:Co j):=((Ud (ax (ab x
  (Uf i.1.1.toOrd.1))+1))).val.ToType
 change Uf (1+typeLT (Σₗ i:S,W i))=
  Uf (1+typeLT (Σₗ i:Co j,V i))
 apply H3 Uf
 congr 1
 apply Ordinal.jT W V e
 intro i
 change typeLT (W i)=typeLT (V (f i))
 simp only[W,V,Qt,f,Qs,
  Qm,hv]
lemma jI (C x : aq.{u})
  (j:a8 C x):
  aO C x=Uf
   ((aO C (ab x (Uf j.1.toOrd.1))).val +
     typeLT (Σₗ i:IR j,
          ((Ud (ax (ab x
            (Uf i.1.1.toOrd.1))+1))).val.ToType)):=by
 rw[h7,Ul,
  f8,eH,
  Ordinal.ob _ j,GE]
lemma nb(C x:aq.{u})(M:aa.{u})
  (hM:1≤M)
  (hm:∀i:a8 C x,∃j:a8 C x,
    i<j∧aO C (ab x (Uf j.1.toOrd.1))≤M):
  aO C x≤M:=by
 rw[f8,eH]
 apply Uf.monotone
 change 1+typeLT (Σₗ i:a8 C x,
  ((Ud (ax (ab x (Uf i.1.toOrd.1))+1))).val.ToType)≤M.val
 apply Ordinal.n2
 ·exact Uk.monotone hM
 ·intro i
  obtain⟨j,hij,hj⟩:=hm i
  refine⟨j,hij, ?_⟩
  rw[h7]at hj
  exact Uk.monotone hj
end aq
namespace aq
open Set Order
lemma bu(r:ℝ):
  (r:aq.{u}).af≤Uf AC:=by
 rw[←dK]
 apply(cE _).trans
 rw[Real.aI,ah.mA]
 apply max_le
 all_goals
  apply RV
  rintro _ ⟨q,⟨q,hq,rfl⟩,rfl⟩
  exact TV (ah.Short.sS (q:ah.{u}))
lemma jD(r:ℝ):
  (r:aq.{u}).af<Uf AC↔
    r∈Fg (fun q:Do↦(q.toRat:ℝ)):=by
 rw[fR]
 constructor
 ·rintro⟨q,hq⟩
  refine⟨q, ?_⟩
  apply Real.jF.mp
  simpa only[Uo]using hq
 ·rintro⟨q,hq⟩
  refine⟨q, ?_⟩
  have ht:=H3 (fun t:ℝ↦(t:aq.{u})) hq
  simpa only[Uo]using ht
lemma gU(r:ℝ):
  (r:aq.{u}).af=Uf AC↔
    r∉Fg (fun q:Do↦(q.toRat:ℝ)):=by
 rw[←jD]
 constructor
 ·intro h
  rw[h]
  exact RG _
 ·intro h
  exact(bu r).lt_or_eq.resolve_left h
lemma iz(r:ℝ){a:aa.{u}}
  (ha:a<(r:aq.{u}).af):
  ab (r:aq) a∈Fg ((↑):Do→aq.{u}):=by
 apply fR.mp
 rw[aJ _ ha.le]
 exact ha.trans_le (bu r)
lemma ef(r:ℝ)(a:aa.{u}):
  ab (r:aq.{u}) a∈Fg ((↑):ℝ→aq.{u}):=by
 by_cases ha:a<(r:aq.{u}).af
 ·obtain⟨q,hq⟩:=iz r ha
  refine⟨(q.toRat:ℝ), ?_⟩
  simpa only[Uo]using hq
 ·rw[bV _ (Qg ha)]
  exact⟨r,rfl⟩
end aq
namespace ah
lemma b8(g:ah.{u})[Short g][ai g]:
  Um g=Real.aB g.eR.toRat:=by
 rw[Uo]
 exact(aq.uw g).symm
lemma xp(g:ah.{u})[Short g][ai g](s:ℝ):
  (g.eR.toRat:ℝ)<s↔g<(s:ah):=by
 rw[←Uj,b8 g,aq.dK]
 exact Up.symm
lemma xq(s:ℝ)(g:ah.{u})[Short g][ai g]:
  s<(g.eR.toRat:ℝ)↔(s:ah)<g:=by
 rw[←Uj,b8 g,aq.dK]
 exact Up.symm
lemma de.yd{g x:ah.{u}}[Short g][ai g][ai x]
  {s:ℝ}(h:de (s:ah) g):de ((s:ah)*(Ud x)) (g*(Ud x)):=by
 have Gz {a:ah.{u}} [Short a] [ai a] (ha:a∈(Uh .left g)):(a.eR.toRat:ℝ)<s:=by
  have:=Ui ha
  have:=UU ha
  apply(xp a s).mpr
  rw[←Uj,QK,UA]
  exact h.1 a ha
 have GA {a:ah.{u}} [Short a] [ai a] (ha:a∈(Uh .right g)):s<(a.eR.toRat:ℝ):=by
  have:=Ui ha
  have:=UU ha
  apply(xq s a).mpr
  rw[←Uj,QK,UA]
  exact h.2 a ha
 constructor
 ·rw[cq]
  rintro(_ | _) a ha b hb
  ·have:=Ui ha;have:=Ui hb
   have:=UU ha
   have NU:=Gz ha
   have NV:(a.eR.toRat:ℝ)<(g.eR.toRat:ℝ):=by
    apply Up.mp
    rw[←b8 a,←b8 g]
    exact Uj.mpr (ai.dm ha)
   simp only[aD.pN]at hb
   rw[ds]at hb
   rcases hb with hb | ⟨r,hr,w,hw,rfl⟩
   ·obtain rfl:=Qf.mp hb
    rw[←UA]
    apply QU
    have ht:=Q3 (Up.mpr NU)
     (aq.a9 (Um x))
    simpa only[aM,UT,U2,UK,
     UO,aq.dK,b8 a,
     aq.vi,mul_zero,PY,R1,Uo]using ht
   ·have:=Ui ha;have:=Ui hw
    have kz:0<s-(a.eR.toRat:ℝ):=PP.mpr NU
    have ht:=aq.aV
     (((g.eR.toRat:ℝ)-(a.eR.toRat:ℝ))*(r.toRat:ℝ)) kz
     (Uj.mpr (ai.dm hw))
    rw[←UA]
    apply QU
    simp only[aM,UT,U2,UK,
     UO,aq.dK,UJ,
     b8 a,b8 g,Uo]
    simp only[Uu,UB,Uo]at ht
    nlinarith only[ht]
  ·have:=Ui ha;have:=Ui hb
   have:=UU ha
   have OY:(g.eR.toRat:ℝ)<(a.eR.toRat:ℝ):=by
    apply Up.mp
    rw[←b8 a,←b8 g]
    exact Uj.mpr (ai.cR ha)
   simp only[aD.pN]at hb
   rw[dc]at hb
   obtain⟨r,hr,w,hw,rfl⟩:=hb
   have:=Ui ha;have:=Ui hw
   have yP:(0:ℝ)<r.toRat:=Rat.cast_pos.2 (Ux.2 hr)
   have kz:0<((a.eR.toRat:ℝ)-(g.eR.toRat:ℝ))*r.toRat:=
    Qq (PP.mpr OY) yP
   have ht:=aq.aV
    ((a.eR.toRat:ℝ)-s) kz (Uj.mpr (ai.cR hw))
   rw[←UA]
   apply QU
   simp only[aM,UT,U2,UK,
    UO,aq.dK,UJ,
    b8 a,b8 g,Uo]
   simp only[Uu,UB,Uo]at ht
   nlinarith only[ht]
 ·rw[cq]
  rintro(_ | _) a ha b hb
  ·have:=Ui ha;have:=Ui hb
   have:=UU ha
   have NV:(a.eR.toRat:ℝ)<(g.eR.toRat:ℝ):=by
    apply Up.mp
    rw[←b8 a,←b8 g]
    exact Uj.mpr (ai.dm ha)
   simp only[aD.nN,aD.rh]at hb
   rw[dc]at hb
   obtain⟨r,hr,w,hw,rfl⟩:=hb
   have:=Ui ha;have:=Ui hw
   have yP:(0:ℝ)<r.toRat:=Rat.cast_pos.2 (Ux.2 hr)
   have kz:0<((g.eR.toRat:ℝ)-(a.eR.toRat:ℝ))*r.toRat:=
    Qq (PP.mpr NV) yP
   have ht:=aq.aV
    (s-(a.eR.toRat:ℝ)) kz (Uj.mpr (ai.cR hw))
   rw[←UA]
   apply QU
   simp only[aM,UT,U2,UK,
    UO,aq.dK,UJ,
    b8 a,b8 g,Uo]
   simp only[Uu,UB,Uo]at ht
   nlinarith only[ht]
  ·have:=Ui ha;have:=Ui hb
   have:=UU ha
   have NW:=GA ha
   simp only[aD.nN,aD.pe]at hb
   rw[ds]at hb
   rcases hb with hb | ⟨r,hr,w,hw,rfl⟩
   ·obtain rfl:=Qf.mp hb
    rw[←UA]
    apply QU
    have ht:=Q3 (Up.mpr NW)
     (aq.a9 (Um x))
    simpa only[aM,UT,U2,UK,
     UO,aq.dK,b8 a,
     aq.vi,mul_zero,PY,R1,Uo]using ht
   ·have:=Ui ha;have:=Ui hw
    have kz:0<(a.eR.toRat:ℝ)-s:=PP.mpr NW
    have ht:=aq.aV
     (((a.eR.toRat:ℝ)-(g.eR.toRat:ℝ))*(r.toRat:ℝ)) kz
     (Uj.mpr (ai.dm hw))
    rw[←UA]
    apply QU
    simp only[aM,UT,U2,UK,
     UO,aq.dK,UJ,
     b8 a,b8 g,Uo]
    simp only[Uu,UB,Uo]at ht
    nlinarith only[ht]
end ah
namespace aq
open ah
lemma kj{r:ℝ}{q:Do}
  (h:ab (r:aq.{u}) (q:aq).af=(q:aq))
  (x:aq.{u}):ab ((r:aq)*(Ud x))
    ((q:aq)*(Ud x)).af=(q:aq)*(Ud x):=by
 have hb:(q:aq.{u}).af≤(r:aq).af:=by
  have ht:=aE (r:aq.{u}) (q:aq).af
  rwa[h]at ht
 have hf:de (r:ah.{u}) (q:ah):=by
  constructor
  ·intro a ha
   have:=Ui ha
   have Ag:(mk a).af<(q:aq.{u}).af:=by
    have ht:=(cE a).trans_lt (ah.cf ha)
    rw[ah.eb]at ht
    rw[aq.eb]
    exact ht
   have LZ:mk a<(q:aq.{u}):=by
    simpa only[cC]using mk_lt_mk.mpr (ai.dm ha)
   have Hm:mk a<(r:aq.{u}):=
    (cB hb Ag).mp (by rwa[h])
   rw[←bd,dK]
   exact Hm.not_ge
  ·intro a ha
   have:=Ui ha
   have Ag:(mk a).af<(q:aq.{u}).af:=by
    have ht:=(cE a).trans_lt (ah.cf ha)
    rw[ah.eb]at ht
    rw[aq.eb]
    exact ht
   have DV:(q:aq.{u})< mk a:=by
    simpa only[cC]using mk_lt_mk.mpr (ai.cR ha)
   have KY:(r:aq.{u})< mk a:=
    (du hb Ag).mp (by rwa[h])
   rw[←bd,dK]
   exact KY.not_ge
 have ht:=(hf.yd (x:=x.out)).cO
 simpa only[eE,dK,cC,dx,out_eq]using ht
lemma cZ{r:ℝ}{y:aq.{u}}
  (h:ab (r:aq) y.af=y)(x:aq.{u}):
  ab ((r:aq)*(Ud x)) (y*(Ud x)).af=y*(Ud x):=by
 have hb:y.af≤(r:aq.{u}).af:=by
  have ht:=aE (r:aq.{u}) y.af
  rwa[h]at ht
 obtain yc | he:=hb.lt_or_eq
 ·obtain⟨q,hq⟩:=iz r yc
  rw[h]at hq
  rw[←hq]at h⊢
  exact kj h x
 ·have hy:y=(r:aq.{u}):=by
   rw[he,aZ]at h
   exact h.symm
  rw[hy,aZ]
lemma eg(r:ℝ)(hr:0<r)(x:aq.{u}):
  ab ((r:aq)*(Ud x)) ((Ud x)).af=(Ud x):=by
 have hf:de (r:ah.{u}) 1:=by
  constructor
  ·intro a ha
   have he:a=0:=by simpa only[Bf,Qf]using ha
   subst a
   have va:(0:ah.{u})<(r:ah):=Real.jY.2.trans_lt (Real.lF.2 hr)
   exact va.not_ge
  ·intro a ha
   simp only[AH,TX]at ha
 have ht:=(hf.yd (x:=x.out)).cO
 simpa only[eE,dK,mk_one,dx,out_eq,PZ]using ht
end aq
namespace aq
open Set ah
lemma te{x p s:aq.{u}}
  (hs:x.support⊆If s)(hp:p.af<x.af):s<(p-x).wlog:=by
 by_contra hn
 have hg:(p-x).wlog≤ s:=Qg hn
 have jk:ab p x.af=x:=by
  have hh:x.support⊆If (p-x).wlog:=fun j hj↦hg.trans_lt (hs hj)
  simpa only[←RO,Tn]using
   ba hh
 have hb:x.af≤p.af:=by
  rw[←jk]
  exact aE p _
 exact hp.not_ge hb
lemma a0{x p s:aq.{u}}
  (hs:x.support⊆If s)(hp:p.af<x.af)(r:ℝ):
  (r:aq)*(Ud s)< |p-x| :=by
 have xW:p-x≠0:=by
  intro he
  exact hp.ne (H3 af (SU.mp he))
 have hv:(Ud s)<ᵥ p-x:=by
  rw[←gN (jz _) xW,fN]
  exact te hs hp
 obtain⟨n,hn⟩:=RQ r
 have eW:(r:aq.{u})≤(n:aq):=by
  rw[←UG];exact UQ.2 hn.le
 have hg:=(ArchimedeanClass.mk_lt_mk.mp (nX.mp hv)) n
 have OZ:(n:aq)*(Ud s)< |p-x| :=by
  simpa only[DF,Ry]using hg
 exact(QD eW (bm s)).trans_lt OZ
lemma cI{K a b:aq.{u}}
  (hp:ab a b.af=b)
  (hL:∀p∈ao K,p+b<K+a)
  (hR:∀p∈aj K,K+a<p+b):
  ab (K+a) (K+b).af=K+b:=by
 have Kf:=dD (s:=ao K) (t:=aj K)
  (H:=aU K)
 have Kg:=dD (s:=ao b) (t:=aj b)
  (H:=aU b)
 generalize_proofs at Kf Kg
 rw[aW]at Kf Kg
 let k:ah.{u}:=(Ue (Ug (out '' ao K) (out '' aj K)) (by first | trivial | assumption | aesop))
 let f:ah.{u}:=(Ue (Ug (out '' ao b) (out '' aj b)) (by first | trivial | assumption | aesop))
 have:ai k:=by assumption
 have:ai f:=by assumption
 change K=mk k at Kf
 change b=mk f at Kg
 have AD:de a.out f:=by
  constructor
  ·intro p EI
   rw[bn]at EI
   obtain⟨p,EI,rfl⟩:=EI
   have Cy:=aT hp EI
   rw[←bd,out_eq,out_eq]
   exact(an.mp Cy).2.not_ge
  ·intro p EI
   rw[bc]at EI
   obtain⟨p,EI,rfl⟩:=EI
   have Cy:=aA hp EI
   rw[←bd,out_eq,out_eq]
   exact(ak.mp Cy).2.not_ge
 have hf:de (k+a.out) (k+f):=by
  constructor
  ·intro z hz
   rw[gd]at hz
   rcases hz with⟨p,Ce,rfl⟩ | ⟨p,EI,rfl⟩
   ·rw[bn]at Ce
    obtain⟨p,Ce,rfl⟩:=Ce
    rw[←bd,eD,eD,out_eq,out_eq,←Kf,←Kg]
    exact(hL p Ce).not_ge
   ·have:=Ui EI
    have Cy:p<a.out:=by
     rw[←mk_lt_mk,QK,bd]
     exact AD.1 p EI
    exact(Qb Cy k).not_ge
  ·intro z hz
   rw[gd]at hz
   rcases hz with⟨p,Ce,rfl⟩ | ⟨p,EI,rfl⟩
   ·rw[bc]at Ce
    obtain⟨p,Ce,rfl⟩:=Ce
    rw[←bd,eD,eD,out_eq,out_eq,←Kf,←Kg]
    exact(hR p Ce).not_ge
   ·have:=Ui EI
    have GC:a.out<p:=by
     rw[←mk_lt_mk,QK,bd]
     exact AD.2 p EI
    exact(Qb GC k).not_ge
 have ht:=hf.cO
 simpa only[eD,out_eq,←Kf,←Kg]using ht
lemma a3(K:aq.{u})(u:aq.{u})
  (hK:K.support⊆If u){r s:ℝ}
  (hp:ab (r:aq.{u}) (s:aq).af=(s:aq)):
  ab (K+(r:aq)*(Ud u)) (K+(s:aq)*(Ud u)).af=
   K+(s:aq)*(Ud u):=by
 apply cI
  (cZ hp u)
 ·intro p Ce
  have kz:=a0 hK
   (ay Ce) (s-r)
  rw[Rh (Qu.mpr (an.mp Ce).2),Q1,
   UB]at kz
  nlinarith only[kz]
 ·intro p Ce
  have kz:=a0 hK
   (aw Ce) (r-s)
  rw[Q7 (PP.mpr (ak.mp Ce).2),
   UB]at kz
  nlinarith only[kz]
lemma nG{r t:ℝ}
  (hb:(r:aq.{u}).af=Uf AC)(Fk:r<t):
  ∃s:ℝ,(s:aq.{u})∈aj (r:aq.{u})∧s<t:=by
 obtain⟨q,O0,MJ⟩:=jX Fk
 have Fj:(q:aq.{u}).af<(r:aq.{u}).af:=by
  rw[hb]
  exact oa q
 have MK:(r:aq.{u})<(q:aq.{u}):=by
  rw[←Uo]
  exact Up.mpr O0
 obtain⟨a,ha,KY,LZ⟩:=gD Fj MK
 obtain⟨s,hs⟩:=ef r a
 refine⟨s, ?_, ?_⟩
 ·rw[hs]
  exact bq.mpr ⟨a,ha,rfl,KY⟩
 ·have O1:s≤(q.toRat:ℝ):=by
   apply UQ.mp
   rw[Uo,hs]
   exact LZ
  exact O1.trans_lt MJ
lemma mO(K u:aq.{u})
  (hK:K.support⊆If u){r t:ℝ}
  (hb:(r:aq.{u}).af=Uf AC)(Fk:r<t):
  ∃s:ℝ,K+(s:aq)*(Ud u)∈aj (K+(r:aq)*(Ud u))∧
   s<t:=by
 obtain⟨s,hs,F7⟩:=nG hb Fk
 refine⟨s,ak.mpr ⟨?_, ?_⟩,F7⟩
 ·exact a3 K u hK
   (ak.mp hs).1
 ·exact Qb (Q3 (ak.mp hs).2
   (a9 u)) K
lemma fa(K u:aq.{u})
  (hK:K.support⊆If u)(r:ℝ):
  (K+(r:aq)*(Ud u)).support⊆IR u:=by
 intro i hi
 rcases gB hi with hi | hi
 ·exact Rm.mpr (QL.mp (hK hi)).le
 ·have hm:((r:aq.{u})*(Ud u)).aH=
    ag.single u r:=
   rQ (ag.bF u r)
  have wd:i∈(ag.single u r).support:=by
   rw[←hm,bG]
   exact hi
  have he:=ag.support_single_subset wd
  exact le_of_eq (Qf.mp he).symm
end aq
namespace aq
open Set ah
lemma eA{r:ℝ}(hr:0<r)
  {x a:aq.{u}}(ha:a∈ao ((Ud x))):a<(r:aq)*(Ud x):=by
 obtain rfl | ⟨v,hv,n,HS⟩:=a4 ha
 ·exact Qq (Uw.mpr hr) (a9 x)
 apply HS.trans_lt
 have ht:=aV (n:ℝ) hr (an.mp hv).2
 simpa only[UG]using ht
lemma kT{r s:ℝ}
  (hr:0<r)(F1:r<s)
  (hp:ab (s:aq.{u}) (r:aq).af=(r:aq))
  {x a:aq.{u}}(ha:a∈ao ((Ud x))):
  ab ((s:aq)*(Ud x)) ((r:aq)*(Ud x)+a).af=
   (r:aq)*(Ud x)+a:=by
 have jk:=cZ hp x
 have fv:=eA (PP.mpr F1) ha
 rw[UB,Qy]at fv
 have kz:(r:aq)*(Ud x)+a<(s:aq)*(Ud x):=by
  linarith only[fv]
 have Df:=bh (a9 x) ha
 have D9:0≤(r:aq.{u})*(Ud x):=
  Q2 (Real.gL.mpr hr.le) (bm x)
 have hL:∀z∈(· +a)'' ao ((r:aq)*(Ud x))∪
   ((r:aq)*(Ud x)+·)'' ao a,z<(s:aq)*(Ud x):=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·exact(Rw (an.mp hp).2 a).trans kz
  ·exact(Qb (an.mp hp).2 _).trans kz
 have hR:∀z∈(· +a)'' aj ((r:aq)*(Ud x))∪
   ((r:aq)*(Ud x)+·)'' aj a,(s:aq)*(Ud x)<z:=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·have ht:=aA jk hp
   exact(ak.mp ht).2.trans_le (Qr Df)
  ·have KX:=aA
    (an.mp ha).1 hp
   have O2:=aA
    (eg s (hr.trans F1) x) KX
   exact(ak.mp O2).2.trans_le (S2 D9)
 have ht:=bW
  (H:=fun z hz w hw↦(hL z hz).trans (hR w hw)) hL hR
 rw[←fE ((r:aq)*(Ud x)) a]at ht
 exact ht
lemma kU{r s:ℝ}
  (hs:0<s)(DE:s<r)
  (hp:ab (s:aq.{u}) (r:aq).af=(r:aq))
  {x a:aq.{u}}(ha:a∈ao ((Ud x))):
  ab ((s:aq)*(Ud x)) ((r:aq)*(Ud x)-a).af=
   (r:aq)*(Ud x)-a:=by
 have jk:=cZ hp x
 have fv:=eA (PP.mpr DE) ha
 rw[UB,Qy]at fv
 have kz:(s:aq)*(Ud x)<(r:aq)*(Ud x)-a:=by
  linarith only[fv]
 have Df:=bh (a9 x) ha
 have ID:0<(s:aq.{u})*(Ud x):=
  Qq (Uw.mpr hs) (a9 x)
 have hL:∀z∈(· +-a)'' ao ((r:aq)*(Ud x))∪
   ((r:aq)*(Ud x)+·)'' ao (-a),z<(s:aq)*(Ud x):=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·have ht:=aT jk hp
   exact(add_le_of_nonpos_right (neg_nonpos.mpr Df)).trans_lt
    (an.mp ht).2
  ·rw[nZ]at hp
   obtain⟨p,hp,rfl⟩:=hp
   have KX:=aA
    (an.mp ha).1 hp
   have O3:=aA
    (eg r (hs.trans DE) x) KX
   have ht:=Qu.mpr (ak.mp O3).2
   simpa only[Qp]using ht.trans ID
 have hR:∀z∈(· +-a)'' aj ((r:aq)*(Ud x))∪
   ((r:aq)*(Ud x)+·)'' aj (-a),(s:aq)*(Ud x)<z:=by
  rintro z (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  ·have ht:=sub_lt_sub_right (ak.mp hp).2 a
   simpa only[Qp]using kz.trans ht
  ·rw[dL]at hp
   obtain⟨p,hp,rfl⟩:=hp
   have ht:=sub_lt_sub_left (an.mp hp).2 ((r:aq)*(Ud x))
   simpa only[Qp]using kz.trans ht
 have ht:=bW
  (H:=fun z hz w hw↦(hL z hz).trans (hR w hw)) hL hR
 rw[←fE ((r:aq)*(Ud x)) (-a)]at ht
 simpa only[Qp]using ht
end aq
namespace aq
open Set
lemma bj
  {K a b s:aq.{u}}(hK:K.support⊆If s)
  (hp:ab a b.af=b)(r:ℝ)
  (hab: |a-b| ≤(r:aq)*(Ud s)):
  ab (K+a) (K+b).af=K+b:=by
 apply cI hp
 ·intro p Ce
  have hg:=hab.trans_lt (a0 hK
   (ay Ce) r)
  rw[Rh (Qu.mpr (an.mp Ce).2),Q1]at hg
  have hb:=neg_abs_le (a-b)
  linarith only[hb,hg]
 ·intro p Ce
  have hg:=hab.trans_lt (a0 hK
   (aw Ce) r)
  rw[Q7 (PP.mpr (ak.mp Ce).2)]at hg
  have hb:=(le_abs_self (a-b)).trans_lt hg
  linarith only[hb]
lemma h8{r s:ℝ}
  (DE:s<r)
  (hp:ab (s:aq.{u}) (r:aq).af=r)
  {x a:aq.{u}}(ha:a∈ao ((Ud x))):
  ab ((s:aq)*(Ud x)) ((r:aq)*(Ud x)-a).af=
   (r:aq)*(Ud x)-a:=by
 by_cases hs:0<s
 ·exact kU hs DE hp ha
 have hr:r≤0:=by
  by_contra hn
  have D9:(0:aq.{u})<(r:aq):=
   Uw.mpr (QA hn)
  have hz:=aT hp (cj D9)
  exact hs (Uw.mp (an.mp hz).2)
 obtain hr | rfl:=hr.lt_or_eq
 ·have K0:ab ((-s:ℝ):aq.{u})
    (((-r:ℝ):aq.{u})).af=((-r:ℝ):aq.{u}):=by
   simpa only[Uq,bg]using ea hp
  have ht:=kT (neg_pos.mpr hr)
   (R4.mpr DE) K0 ha
  have Kh:=ea ht
  rw[←bg (((-r:ℝ):aq.{u})*(Ud x)+a)]at Kh
  simpa only[Uq,Rl,neg_add_rev,Qn,Qp,
   P7]using Kh
 ·have jk:=eg (-s) (by linarith) x
  have BY:=b6 jk (an.mp ha).1
  have ht:=ea BY
  simpa only[Uq,Rl,bg,Qn,
   UE,Rn,zero_sub]using ht
lemma gw
  (K x:aq.{u})(hK:K.support⊆If x){r s:ℝ}
  (DE:s<r)
  (hp:ab (s:aq.{u}) (r:aq).af=r)
  {a:aq.{u}}(ha:a∈ao ((Ud x))):
  ab (K + (s : aq) * (Ud x))
   (K+((r:aq)*(Ud x)-a)).af=
      K+((r:aq)*(Ud x)-a):=by
 apply bj hK
  (h8 DE hp ha) (r-s)
 have fv:=eA (PP.mpr DE) ha
 have Df:=bh (a9 x) ha
 rw[UB,Qy]at fv⊢
 rw[Rh (by linarith only[fv])]
 linarith only[Df]
lemma b1
  (K x:aq.{u})(hK:K.support⊆If x){r s:ℝ}
  (DE:s<r)
  (hp:ab (s:aq.{u}) (r:aq).af=r)
  {a:aq.{u}}(ha:a∈ao ((Ud x))):
  K+((r:aq)*(Ud x)-a)∈aj (K+(s:aq)*(Ud x)):=by
 apply ak.mpr
 refine⟨gw K x hK DE hp ha,
  ?_⟩
 have ht:=eA (PP.mpr DE) ha
 rw[UB,Qy]at ht
 linarith only[ht]
end aq
namespace aq
open Set
lemma gQ{r:ℝ}
  (hr:(r:aq.{u}).af<Uf AC):
  ∃s:ℝ,(s:aq.{u})=aX (r:aq.{u}):=by
 have hf:(aX (r:aq.{u})).af<Uf AC:=by
  rw[dy]
  obtain⟨n,hn⟩:=UC.mp hr
  rw[hn]
  exact_mod_cast Ut (n+1)
 obtain⟨q,hq⟩:=fR.mp hf
 refine⟨(q.toRat:ℝ), ?_⟩
 simpa only[Uo]using hq
lemma ll{r:ℝ}
  (hr:(r:aq.{u}).af<Uf AC):
  ∃s:ℝ,(s:aq.{u})=aP (r:aq.{u}):=by
 have hf:(aP (r:aq.{u})).af<Uf AC:=by
  rw[dF]
  obtain⟨n,hn⟩:=UC.mp hr
  rw[hn]
  exact_mod_cast Ut (n+1)
 obtain⟨q,hq⟩:=fR.mp hf
 refine⟨(q.toRat:ℝ), ?_⟩
 simpa only[Uo]using hq
end aq
namespace aq
open Set ah
lemma nH{x y z:aq.{u}}
  (hz:z∈ao (x*y)):
  (∃a∈ao x,∃b∈ao y,z≤a*y+x*b-a*b)∨
    (∃a∈aj x,∃b∈aj y,z≤a*y+x*b-a*b):=by
 have hx:=dD (s:=ao x) (t:=aj x)
  (H:=aU x)
 have hy:=dD (s:=ao y) (t:=aj y)
  (H:=aU y)
 generalize_proofs at hx hy
 rw[aW]at hx hy
 let g:ah.{u}:=(Ue (Ug (out '' ao x) (out '' aj x)) (by first | trivial | assumption | aesop))
 let f:ah.{u}:=(Ue (Ug (out '' ao y) (out '' aj y)) (by first | trivial | assumption | aesop))
 have:ai g:=by assumption
 have:ai f:=by assumption
 change x=mk g at hx
 change y=mk f at hy
 have xr:mk (g*f)=x*y:=by rw[eE,←hx,←hy]
 have uT:=ay hz
 have sT:=(an.mp hz).2
 have hn:¬de z.out (g*f):=by
  intro h
  have hb:=h.dN
  exact uT.not_ge (by simpa only[xr,out_eq]using hb)
 rw[jv]at hn
 rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
 ·have hm:∃v∈(Uh .left (g*f)),z.out≤v:=⟨v,hv,Cx⟩
  rw[nS]at hm
  obtain⟨p,a,ha,b,hb,hab⟩:=hm
  cases p
  ·simp only[aD.pN]at hb
   rw[bn]at ha hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine Lt ⟨a,ha,b,hb, ?_⟩
   simpa only[aM,eD,ji,eE,out_eq,←hx,←hy]using
    bd.mpr hab
  ·simp only[aD.pN]at hb
   rw[bc]at ha hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine Qa ⟨a,ha,b,hb, ?_⟩
   simpa only[aM,eD,ji,eE,out_eq,←hx,←hy]using
    bd.mpr hab
 ·have:=Ui hv
  have ht:=mk_lt_mk.mpr ((ai.cR hv).trans_le C5)
  have uh:x*y<z:=by simpa only[xr,out_eq]using ht
  exact QG (sT.not_gt uh)
lemma m5{x y z:aq.{u}}
  (hz:z∈aj (x*y)):
  (∃a∈ao x,∃b∈aj y,a*y+x*b-a*b≤z)∨
    (∃a∈aj x,∃b∈ao y,a*y+x*b-a*b≤z):=by
 have hx:=dD (s:=ao x) (t:=aj x)
  (H:=aU x)
 have hy:=dD (s:=ao y) (t:=aj y)
  (H:=aU y)
 generalize_proofs at hx hy
 rw[aW]at hx hy
 let g:ah.{u}:=(Ue (Ug (out '' ao x) (out '' aj x)) (by first | trivial | assumption | aesop))
 let f:ah.{u}:=(Ue (Ug (out '' ao y) (out '' aj y)) (by first | trivial | assumption | aesop))
 have:ai g:=by assumption
 have:ai f:=by assumption
 change x=mk g at hx
 change y=mk f at hy
 have xr:mk (g*f)=x*y:=by rw[eE,←hx,←hy]
 have uT:=aw hz
 have sT:=(ak.mp hz).2
 have hn:¬de z.out (g*f):=by
  intro h
  have hb:=h.dN
  exact uT.not_ge (by simpa only[xr,out_eq]using hb)
 rw[jv]at hn
 rcases hn with⟨v,hv,Cx⟩ | ⟨v,hv,C5⟩
 ·have:=Ui hv
  have ht:=mk_lt_mk.mpr (Cx.trans_lt (ai.dm hv))
  have uh:z<x*y:=by simpa only[xr,out_eq]using ht
  exact QG (sT.not_gt uh)
 ·have hm:∃v∈(Uh .right (g*f)),v≤z.out:=⟨v,hv,C5⟩
  rw[nS]at hm
  obtain⟨p,a,ha,b,hb,hab⟩:=hm
  cases p
  ·simp only[aD.nN,aD.rh]at hb
   rw[bn]at ha
   rw[bc]at hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine Lt ⟨a,ha,b,hb, ?_⟩
   simpa only[aM,eD,ji,eE,out_eq,←hx,←hy]using
    bd.mpr hab
  ·simp only[aD.nN,aD.pe]at hb
   rw[bc]at ha
   rw[bn]at hb
   obtain⟨a,ha,rfl⟩:=ha
   obtain⟨b,hb,rfl⟩:=hb
   refine Qa ⟨a,ha,b,hb, ?_⟩
   simpa only[aM,eD,ji,eE,out_eq,←hx,←hy]using
    bd.mpr hab
end aq
namespace aq
open Set ah
lemma jr{r:ℝ}(hr:0≤r)
  {x a:aq.{u}}(ha:a∈ao ((Ud x))):
  ∃b∈ao ((Ud x)),(r:aq)*a≤b:=by
 obtain rfl | ⟨v,hv,n,HS⟩:=a4 ha
 ·exact⟨0,cj (a9 x),by simp⟩
 obtain⟨m,hm⟩:=RQ (r*(n:ℝ))
 refine⟨(m:aq)*(Ud v),cN hv m, ?_⟩
 have eW:(r:aq.{u})*(n:aq)≤(m:aq):=by
  rw[←UG,←UG,←Uu]
  exact UQ.2 hm.le
 calc
  (r:aq)*a≤(r:aq)*((n:aq)*(Ud v)):=
    mul_le_mul_of_nonneg_left HS (Real.gL.mpr hr)
  _=((r:aq)*(n:aq))*(Ud v):=(QI _ _ _).symm
  _≤(m:aq)*(Ud v):=QD eW (bm v)
lemma u0(n:ℕ):
  Real.aB ((2:ℝ)⁻¹^n)=(2:aq.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma n3{r:ℝ}(hr:0<r)
  {x a:aq.{u}}(ha:a∈aj ((Ud x))):
  ∃b∈aj ((Ud x)),b≤(r:aq)*a:=by
 obtain⟨v,hv,n,O4⟩:=bf ha
 have tq:0<r*(2:ℝ)⁻¹^n:=Qq hr (by positivity)
 obtain⟨m,hm⟩:=SD tq (show(2:ℝ)⁻¹<1 by norm_num)
 refine⟨(2:aq)⁻¹^m*(Ud v),fF hv m, ?_⟩
 have eW:(2:aq.{u})⁻¹^m≤(r:aq)*(2:aq)⁻¹^n:=by
  have ht:=UQ.mpr hm.le
  simpa only[Uu,u0]using ht
 calc
  (2:aq)⁻¹^m*(Ud v)≤((r:aq)*(2:aq)⁻¹^n)*(Ud v):=
    QD eW (bm v)
  _=(r:aq)*((2:aq)⁻¹^n*(Ud v)):=QI _ _ _
  _≤(r:aq)*a:=
   mul_le_mul_of_nonneg_left O4 (Real.gL.mpr hr.le)
lemma je{r:ℝ}{x a:aq.{u}}
  (ha:a∈aj ((Ud x))):(r:aq)*(Ud x)<a:=by
 obtain⟨n,hn⟩:=RQ r
 have eW:(r:aq.{u})≤(n:aq):=by
  rw[←UG];exact UQ.2 hn.le
 exact(QD eW (bm x)).trans_lt
  (c8 ha n)
lemma kh{r:ℝ}{c:aq.{u}}
  (hp:ab (r:aq) c.af=c):
  ∃s:ℝ,(s:aq)=c:=by
 have ht:=ef r c.af
 rwa[hp]at ht
lemma fT{r:ℝ}(hr:0<r)
  {x z:aq.{u}}(hz:z∈aj ((r:aq)*(Ud x))):
  (∃a∈aj ((Ud x)),a≤z)∨
    ∃s:ℝ,0<s∧(s:aq.{u})∈aj (r:aq.{u})∧
     ∃a∈ao ((Ud x)),(s:aq)*(Ud x)-a≤z:=by
 rcases m5 hz with⟨c,hc,b,hb,De⟩ | ⟨c,hc,b,hb,De⟩
 ·obtain⟨s,hs⟩:=kh (an.mp hc).1
  have DE:s<r:=Up.mp (by rw[hs];exact(an.mp hc).2)
  obtain⟨a,ha,hab⟩:=n3 (PP.mpr DE) hb
  have ID:0≤(s:aq.{u}):=by
   rw[hs]
   exact bh (Uw.mpr hr) hc
  left
  refine⟨a,ha,hab.trans ?_⟩
  rw[UB]
  have he:((r:aq)-(s:aq))*b≤
    c*(Ud x)+(r:aq)*b-c*b:=by rw[←hs];nlinarith only[ID,bm x]
  exact he.trans De
 ·obtain⟨s,hs⟩:=kh (ak.mp hc).1
  have F1:r<s:=Up.mp
   (by rw[hs];exact(ak.mp hc).2)
  obtain⟨a,ha,Ag⟩:=jr (PP.mpr F1).le hb
  right
  refine⟨s,hr.trans F1,by rwa[hs],a,ha, ?_⟩
  rw[UB]at Ag
  have he:(s:aq)*(Ud x)-a≤
    c*(Ud x)+(r:aq)*b-c*b:=by rw[←hs];nlinarith only[Ag]
  exact he.trans De
lemma f0{r:ℝ}(hr:0<r)
  {x z:aq.{u}}(hz:z∈ao ((r:aq)*(Ud x))):
  (∃a∈ao ((Ud x)),z≤a)∨
    ∃s:ℝ,0<s∧(s:aq.{u})∈ao (r:aq.{u})∧
     ∃a∈ao ((Ud x)),z≤(s:aq)*(Ud x)+a:=by
 rcases nH hz with⟨c,hc,b,hb,De⟩ | ⟨c,hc,b,hb,De⟩
 ·obtain⟨s,hs⟩:=kh (an.mp hc).1
  have DE:s<r:=Up.mp
   (by rw[hs];exact(an.mp hc).2)
  have ID:0≤ s:=by
   apply Real.gL.mp
   rw[hs]
   exact bh (Uw.mpr hr) hc
  obtain⟨a,ha,Ag⟩:=jr (PP.mpr DE).le hb
  rw[UB]at Ag
  obtain rfl | K1:=ID.eq_or_lt
  ·left
   refine⟨a,ha, ?_⟩
   rw[←hs]at De
   simp only[UE,Rn,Qk,R1]at De Ag
   exact De.trans Ag
  ·right
   refine⟨s,K1,by rwa[hs],a,ha, ?_⟩
   rw[←hs]at De
   nlinarith only[De,Ag]
 ·obtain⟨s,hs⟩:=kh (ak.mp hc).1
  have F1:r<s:=Up.mp
   (by rw[hs];exact(ak.mp hc).2)
  have GF:0<s-r:=PP.mpr F1
  have ht:=je (r:=s/(s-r)) hb
  have wz:=R5 ht (Uw.mpr GF)
  have he:(s-r)*(s/(s-r))=s:=by field_simp[RH GF]
  have Kt:=H3 (fun t:ℝ↦(t:aq.{u})) he
  rw[Uu]at Kt
  rw[←QI,Kt]at wz
  rw[UB]at wz
  have Hh:=bh
   (Qq (Uw.mpr hr) (a9 x)) hz
  rw[←hs]at De
  exfalso
  nlinarith only[wz,De,Hh]
end aq
namespace aq
open Set
lemma j5
  (K x:aq.{u})(hK:K.support⊆If x){r s:ℝ}(hs:0<s)
  (hr:(r:aq.{u})∈aj (s:aq.{u}))
  (wA:∀t:ℝ,(t:aq.{u})∈aj (s:aq.{u})→ r≤t)
  {w:aq.{u}}(hw:w∈aj (K+(s:aq)*(Ud x))):
  ∃a∈ao ((Ud x)),K+((r:aq)*(Ud x)-a)≤w:=by
 have F1:s<r:=Up.mp (ak.mp hr).2
 rcases cn hw with⟨p,hp,F4⟩ | ⟨p,hp,F4⟩
 ·refine⟨0,cj (a9 x), ?_⟩
  have hg:=a0 hK
   (aw hp) (r-s)
  rw[Q7 (PP.mpr (ak.mp hp).2),
   UB,Qy]at hg
  simp only[R1]
  linarith only[hg,F4]
 ·rcases fT hs hp with⟨a,ha,GC⟩ |
    ⟨t,ht,K2,a,ha,GC⟩
  ·refine⟨0,cj (a9 x), ?_⟩
   have hg:=je (r:=r) ha
   simp only[R1]
   exact(PW (hg.le.trans GC) K).trans F4
  ·refine⟨a,ha, ?_⟩
   have Fk:(r:aq.{u})≤(t:aq):=UQ.mpr (wA t K2)
   have hm:=QD Fk (bm x)
   exact(PW ((sub_le_sub_right hm a).trans GC) K).trans F4
lemma jJ{x p:aq.{u}}
  (hp:p∈aj (aP x)):x≤p:=by
 have A7:=aw hp
 have NX:=(ak.mp hp).2
 rw[mN]at A7 NX
 obtain⟨q,hq,rU⟩:=j0 NX A7
 obtain rfl:=Qf.mp hq
 exact rU
lemma ln{r s:ℝ}(hs:s<0)
  (hr:r≤0)
  (wA:∀t:ℝ,(t:aq.{u})∈aj (s:aq.{u})→ r≤t)
  {x p:aq.{u}}(hp:p∈aj ((s:aq)*(Ud x))):
  ∃a∈ao ((Ud x)),(r:aq)*(Ud x)-a≤p:=by
 have Jt:-p∈ao (((-s:ℝ):aq.{u})*(Ud x)):=by
  simpa only[Uq,Rl]using cx.mpr hp
 rcases f0 (neg_pos.mpr hs) Jt with
   ⟨a,ha,Cy⟩ | ⟨t,ht,K2,a,ha,Cy⟩
 ·refine⟨a,ha, ?_⟩
  have D9:=mul_nonpos_of_nonpos_of_nonneg (Real.wW.mpr hr)
   (bm x)
  linarith only[D9,Cy]
 ·have Kh:((-t:ℝ):aq.{u})∈aj (s:aq.{u}):=by
   have hh:=c6.mpr K2
   simpa only[Uq,Qn]using hh
  have Fk:=UQ.mpr (wA (-t) Kh)
  rw[Uq]at Fk
  have hm:=QD Fk (bm x)
  rw[Rl]at hm
  refine⟨a,ha, ?_⟩
  linarith only[hm,Cy]
lemma lU
  (K x:aq.{u})(hK:K.support⊆If x){r s:ℝ}
  (hr:(r:aq.{u})∈aj (s:aq.{u}))
  (wA:∀t:ℝ,(t:aq.{u})∈aj (s:aq.{u})→ r≤t)
  {w:aq.{u}}(hw:w∈aj (K+(s:aq)*(Ud x))):
  ∃a∈ao ((Ud x)),K+((r:aq)*(Ud x)-a)≤w:=by
 by_cases hs:0<s
 ·exact j5 K x hK hs hr wA hw
 have F1:s<r:=Up.mp (ak.mp hr).2
 have D9:r≤0:=by
  by_contra hn
  have hz:=aT (ak.mp hr).1
   (cj (Uw.mpr (QA hn)))
  exact hs (Uw.mp (an.mp hz).2)
 have ID:s<0:=F1.trans_le D9
 rcases cn hw with⟨p,hp,F4⟩ | ⟨p,hp,F4⟩
 ·refine⟨0,cj (a9 x), ?_⟩
  have hg:=a0 hK
   (aw hp) (r-s)
  rw[Q7 (PP.mpr (ak.mp hp).2),
   UB,Qy]at hg
  simp only[R1]
  linarith only[hg,F4]
 ·obtain⟨a,ha,GC⟩:=ln ID D9 wA hp
  exact⟨a,ha,(PW GC K).trans F4⟩
lemma kk
  (K x:aq.{u})(hK:K.support⊆If x){r s:ℝ}
  (rV:(s:aq.{u})=aP (r:aq.{u}))
  {w:aq.{u}}(hw:w∈aj (K+(s:aq)*(Ud x))):
  K+(r:aq)*(Ud x)≤w∨
   ∃v∈ao x,∃n:ℕ,
    K+((r:aq)*(Ud x)-(n:aq)*(Ud v))≤w:=by
 have hr:(r:aq.{u})∈aj (s:aq.{u}):=by
  apply ak.mpr
  rw[rV]
  exact⟨bt _,e8 _⟩
 have wA (t:ℝ) (ht:(t:aq.{u})∈aj (s:aq.{u})):r≤t:=by
  apply UQ.mp
  rw[rV]at ht
  exact jJ ht
 obtain⟨a,ha,NY⟩:=lU K x hK hr wA hw
 rcases a4 ha with rfl | ⟨v,hv,n,HS⟩
 ·left
  simpa only[R1]using NY
 ·right
  refine⟨v,hv,n, ?_⟩
  exact(PW (sub_le_sub_left HS ((r:aq)*(Ud x))) K).trans NY
end aq
namespace aq
open Set
lemma kl
  {a l r c:ℝ}{w b:aq.{u}}
  (hl:ab (l:aq.{u}) (a:aq).af=a)
  (hr:ab (r:aq.{u}) (a:aq).af=a)
  (ML:c<a-l)(hc:0≤c)(hb:0≤b)
  (Fl:b<((r-a:ℝ):aq)*(Ud w))
  (hp:ab b ((c:aq)*(Ud w)).af=(c:aq)*(Ud w)):
  ab ((a:aq)*(Ud w)+b)
   ((a : aq) * (Ud w) + (c : aq) * (Ud w)).af =
     (a:aq)*(Ud w)+(c:aq)*(Ud w):=by
 apply cI hp
 ·intro p Cy
  have MM:=aT
   (cZ hl w) Cy
  have K3:(c:aq.{u})*(Ud w)<((a-l:ℝ):aq)*(Ud w):=
   Q3 (Up.mpr ML) (a9 w)
  have MN:=(an.mp MM).2
  rw[UB,Qy]at K3
  linarith only[K3,MN,hb]
 ·intro p Cy
  have MM:=aA
   (cZ hr w) Cy
  have GG:=(ak.mp MM).2
  have LX:=Q2 (Real.gL.mpr hc) (bm w)
  rw[UB,Qy]at Fl
  linarith only[GG,LX,Fl]
lemma jl
  (K w:aq.{u})(hK:K.support⊆If w){a l r c:ℝ}{b:aq.{u}}
  (hl:ab (l:aq.{u}) (a:aq).af=a)
  (hr:ab (r:aq.{u}) (a:aq).af=a)
  (ML:c<a-l)(hc:0≤c)(hb:0≤b)
  (Fl:b<((r-a:ℝ):aq)*(Ud w))
  (hp:ab b ((c:aq)*(Ud w)).af=(c:aq)*(Ud w)):
  ab (K + ((a : aq) * (Ud w) + b))
   (K+((a:aq)*(Ud w)+(c:aq)*(Ud w))).af=
      K+((a:aq)*(Ud w)+(c:aq)*(Ud w)):=by
 apply bj hK
  (kl hl hr ML hc hb Fl hp) (r-a+c)
 have LX:=Q2 (Real.gL.mpr hc) (bm w)
 rw[U7,UB,Qo,Qy]
 rw[UB,Qy]at Fl
 apply abs_le.mpr
 constructor<;>linarith only[hb,LX,Fl]
lemma d1(n:ℕ):
  Real.aB ((2:ℝ)⁻¹^n)=(2:aq.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma bI
  (K w:aq.{u})(hK:K.support⊆If w){a:ℝ}
  (ha:(a:aq.{u}).af<Uf AC)
  {t:ℝ}(ht:0<t){s:aq.{u}}(hw:w∈aj s):
  ∃N:ℕ,∀n:ℕ,N≤n→
   K+((a:aq)*(Ud w)+(2:aq)⁻¹^n*(Ud w))∈
    aj (K+((a:aq)*(Ud w)+(t:aq)*(Ud s))):=by
 obtain⟨l,hl⟩:=ll ha
 obtain⟨r,hr⟩:=gQ ha
 have K4:l<a:=Up.mp (by rw[hl];exact e8 _)
 have Hm:a<r:=Up.mp (by rw[hr];exact ff _)
 have O5:ab (l:aq.{u}) (a:aq).af=a:=by
  rw[hl]
  exact bt _
 have GH:ab (r:aq.{u}) (a:aq).af=a:=by
  rw[hr]
  exact bH _
 obtain⟨N,hN⟩:=SD (PP.mpr K4)
  (show(2:ℝ)⁻¹<1 by norm_num)
 refine⟨N,fun n hn↦ ?_⟩
 have Ju:(2:ℝ)⁻¹^n<a-l:=by
  obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
  rw[pow_add]
  apply(mul_le_of_le_one_right (by positivity)
   (pow_le_one₀ (by positivity) (by norm_num))).trans_lt hN
 have hb:(t:aq)*(Ud s)<((r-a:ℝ):aq.{u})*(Ud w):=by
  have ht:=aV t (PP.mpr Hm)
   (ak.mp hw).2
  simpa using ht
 have Iw:=aA
  (eg t ht s)
  (fF hw n)
 have O6:ab ((t:aq)*(Ud s))
   (((((2 : ℝ)⁻¹ ^ n) : ℝ) : aq.{u}) * (Ud w)).af =
     (((((2:ℝ)⁻¹^n):ℝ):aq.{u})*(Ud w)):=by
  rw[d1]
  exact(ak.mp Iw).1
 have jk:=jl K w hK
  O5 GH Ju (by positivity)
   (Q2 (Uw.mpr ht).le (bm s)) hb O6
 rw[d1]at jk
 exact ak.mpr ⟨jk,
  Qb (Qb (ak.mp Iw).2 _) K⟩
lemma km
  (K w:aq.{u})(hK:K.support⊆If w){a:ℝ}
  (ha:(a:aq.{u}).af<Uf AC)
  {s:aq.{u}}(hw:w∈aj s):
  ∃N:ℕ,∀n:ℕ,N≤n→
   K+((a:aq)*(Ud w)+(2:aq)⁻¹^n*(Ud w))∈
    aj (K+((a:aq)*(Ud w)+(Ud s))):=by
 have ht:=bI K w hK ha
  (t:=(1:ℝ)) (by norm_num) hw
 simpa only[Uv,PZ]using ht
lemma nI{m n:ℕ}(O7:m≤n):
  (2:ℝ)⁻¹^n≤(2:ℝ)⁻¹^m:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le O7
 rw[pow_add]
 exact mul_le_of_le_one_right (by positivity)
  (pow_le_one₀ (by positivity) (by norm_num))
lemma j6
  (w s:aq.{u})(wA:∀v∈aj s,w≤v)(N:ℕ)
  {p:aq.{u}}(hp:p∈aj ((Ud s))):
  ∃n:ℕ,N≤n∧(2:aq)⁻¹^n*(Ud w)≤p:=by
 obtain⟨v,hv,m,L0⟩:=bf hp
 have He:=wA v hv
 obtain He | rfl:=He.lt_or_eq
 ·refine⟨N,L2, ?_⟩
  have ht:=aV ((2:ℝ)⁻¹^N)
   (show 0<(2:ℝ)⁻¹^m by positivity) He
  rw[d1,d1]at ht
  exact ht.le.trans L0
 ·refine⟨max N m,QS _ _, ?_⟩
  have hc:=UQ.mpr (nI (QT N m))
  rw[d1,d1]at hc
  exact(QD hc (bm w)).trans L0
lemma gb
  (K w:aq.{u})(hK:K.support⊆If w){a:ℝ}
  (ha:(a:aq.{u}).af<Uf AC)
  {s:aq.{u}}(hw:w∈aj s)
  (wA:∀v∈aj s,w≤v):
  let X:=K+((a:aq)*(Ud w)+(Ud s))
  let P:=fun n:ℕ↦K+((a:aq)*(Ud w)+(2:aq)⁻¹^n*(Ud w))
  ∃N:ℕ,(∀n:ℕ,N≤n→P n∈aj X)∧
   (∀p∈aj X,∃n:ℕ,N≤n∧P n≤p)∧
   (∀n:ℕ,N≤n→2*(P (n+1)-X)<P n-X):=by
 dsimp only
 obtain⟨N,hN⟩:=km K w hK ha hw
 refine⟨N,hN, ?_, ?_⟩
 ·intro p hp
  rw[←GE]at hp
  rcases cn hp with⟨q,hq,rU⟩ | ⟨q,hq,rU⟩
  ·obtain⟨r,hr⟩:=gQ ha
   have Hm:a<r:=Up.mp (by rw[hr];exact ff _)
   have GH:ab (r:aq.{u}) (a:aq).af=a:=by
    rw[hr]
    exact bH _
   have jk:=a3 K w hK GH
   have L3:=aA jk hq
   have yc:=(ak.mp L3).2
   obtain⟨M,hM⟩:=SD (PP.mpr Hm)
    (show(2:ℝ)⁻¹<1 by norm_num)
   refine⟨max N M,QS _ _, ?_⟩
   have hc:=(nI (QT N M)).trans_lt hM
   have MG:=Q3 (Up.mpr hc) (a9 w)
   rw[d1,UB,Qy]at MG
   have hb:=a9 s
   linarith only[MG,yc,hb,rU]
  ·obtain⟨n,hn,O8⟩:=j6 w s wA N hq
   refine⟨n,hn, ?_⟩
   simpa only[GE]using
    (PW O8 (K+(a:aq)*(Ud w))).trans rU
 ·intro n _
  have he:2*((2:aq.{u})⁻¹^(n+1)*(Ud w))=
    (2:aq)⁻¹^n*(Ud w):=by
   rw[Qi]
   field_simp
  have hb:=a9 s
  linarith only[he,hb]
lemma j7
  (K w:aq.{u})(hK:K.support⊆If w){a:ℝ}
  (ha:(a:aq.{u}).af<Uf AC):
  let X:=K+((a:aq)*(Ud w)+(Ud (aP w)))
  let P:=fun n:ℕ↦K+((a:aq)*(Ud w)+(2:aq)⁻¹^n*(Ud w))
  ∃N:ℕ,(∀n:ℕ,N≤n→P n∈aj X)∧
   (∀p∈aj X,∃n:ℕ,N≤n∧P n≤p)∧
   (∀n:ℕ,N≤n→2*(P (n+1)-X)<P n-X):=by
 exact gb K w hK ha
  (ak.mpr ⟨bt w,e8 w⟩)
  (fun _ hv↦jJ hv)
lemma gR
  (K w:aq.{u})(hK:K.support⊆If w)(a:ℝ){t:ℝ}(ht:0<t)
  {s:aq.{u}}(hw:w∈aj s){ε:ℝ}(Ai:0<ε):
  ∃q:ℝ,a<q∧q<a+ε∧K+(q:aq)*(Ud w)∈
   aj (K+((a:aq)*(Ud w)+(t:aq)*(Ud s))):=by
 by_cases ha:(a:aq.{u}).af<Uf AC
 ·obtain⟨N,hN⟩:=bI K w hK ha ht hw
  obtain⟨M,hM⟩:=SD Ai (show(2:ℝ)⁻¹<1 by norm_num)
  let n:=max N M
  have Ju:(2:ℝ)⁻¹^n<ε:=
   (nI (QT N M)).trans_lt hM
  refine⟨a+(2:ℝ)⁻¹^n,
   Rk a (by positivity),by linarith only[Ju], ?_⟩
  rw[U7,Qo,d1]
  exact hN n (QS _ _)
 ·have hb:(a:aq.{u}).af=Uf AC:=
   PV (bu a) (Qg ha)
  obtain⟨q,DV,Jv⟩:=nG hb
   (show a<a+ε by linarith only[Ai])
  have rU:K+(q:aq)*(Ud w)∈aj (K+(a:aq)*(Ud w)):=by
   apply ak.mpr
   exact⟨a3 K w hK
    (ak.mp DV).1,
    Qb (Q3 (ak.mp DV).2
     (a9 w)) K⟩
  have K5:(K+(a:aq)*(Ud w)).support⊆If ((t:aq)*(Ud s)).wlog:=by
   rw[uB (Uw.mpr ht).ne' (jz _),
    oA,fN,Qk]
   intro i hi
   exact(ak.mp hw).2.trans_le
    (fa K w hK a hi)
  have jk:=ba K5
  have hq:=aA jk rU
  refine⟨q,Up.mp (ak.mp DV).2,Jv, ?_⟩
  simpa only[GE]using hq
end aq
namespace aq
open Set
lemma oG
  {S:Se aq.{u}}(hS:∀x∈S,∃y∈S,y<x)
  {s:aq.{u}}(hs:s∈S):
  ∃x∈S,x<s∧∃v∈aj x,v≤ s:=by
 obtain⟨x,hx,O9⟩:=hS s hs
 obtain⟨x,hx,wA⟩:=exists_minimalFor_of_wellFoundedLT
  (fun x:aq.{u}↦x∈S∧x<s) af ⟨x,hx,O9⟩
 obtain⟨y,hy,pB⟩:=hS x hx.1
 refine⟨y,hy,pB.trans hx.2, ?_⟩
 by_contra hn
 have jk:ab s y.af=y:=by
  have hp:=bW (H:=aU y)
   (fun z hz↦(an.mp hz).2.trans (pB.trans hx.2))
   (fun z hz↦QA (fun MO↦hn ⟨z,hz,MO⟩))
  simpa only[aW]using hp
 have Pa:y.af≤ s.af:=by
  have h:=aE s y.af
  rwa[jk]at h
 have GI:ab x y.af=y:=by
  have h:=bY Pa
   (by simpa only[jk]using pB.le) hx.2.le
  simpa only[jk]using h
 have K6:y.af<x.af:=
  ay (an.mpr ⟨GI,pB⟩)
 exact K6.not_ge (wA ⟨hy,pB.trans hx.2⟩ K6.le)
lemma oH
  {S:Se aq.{u}}(hS:∀x∈S,∃y∈S,y<x)
  {s:aq.{u}}(hs:s∈S):
  ∃x∈S,∃v∈aj x,v<s:=by
 obtain⟨t,ht,Jw⟩:=hS s hs
 obtain⟨x,hx,_,v,hv,Pb⟩:=oG hS ht
 exact⟨x,hx,v,hv,Pb.trans_lt Jw⟩
lemma fw(x s:aq.{u}):
  ab x (x.al s+(x.coeff s:aq)*(Ud s)).af=
   x.al s+(x.coeff s:aq)*(Ud s):=by
 by_cases hs:s∈x.support
 ·let i:=x.aH.gH.symm ⟨s,by simpa only[bG]using hs⟩
  have he:(x.aH.gH i).1=s:=by simp[i]
  have hc:x.aH.fq i=x.coeff s:=by simp[i]
  have h:=x.aH.m4 (i.val+1)
  rw[ag.uN i.2,
   ag.dP i.2,he,hc,
   ag.dq,ag.bF]at h
  simpa only[bR,ag.kG]using h
 ·simpa only[en.mp hs,UE,Rn,PY]using
   gn x s
lemma vO{v w u:aq.{u}}
  (hu:u∈aj v)(Fm:v≤w)(GJ:w<u):
  u∈aj w:=by
 apply ak.mpr
 refine⟨?_,GJ⟩
 have h:=bz
  (aw hu).le Fm
  (by simpa only[(ak.mp hu).1]using GJ.le)
 simpa only[(ak.mp hu).1]using h
lemma gq{x w u:aq.{u}}
  (GJ:w<u)(kz:∀j∈x.support,j<u→j≤w):
  x.al w=x.al u+(x.coeff u:aq)*(Ud u):=by
 apply jS.mp
 rw[cV,lM,cV]
 rw[←ag.bF,ag.mo]
 apply ag.ext;ext j
 by_cases K7:j=u
 ·subst j
  simp[GJ]
 ·by_cases hj:u<j
  ·simp[ag.a6 hj,
    ag.a6 (GJ.trans hj),
    ag.uG,ag.coeff_single,K7]
  ·have MP:j<u:=QQ (Qg hj) K7
   have hz:w<j→x.coeff j=0:=by
    intro MQ
    by_contra hn
    exact MQ.not_ge (kz j (cv.mpr hn) MP)
   simp only[ag.uG,Pi.add_apply,
    ag.coeff_trunc,ag.coeff_single,
    Pi.single_eq_of_ne K7,QM hj,Qk]
   split_ifs with MQ
   ·simpa only[cU]using hz MQ
   ·rfl
lemma ek
  {z v u:aq.{u}}(hv:v∈z.support)(hu:u∈aj v)
  {ε:ℝ}(Ai:0<ε):
  ∃w∈z.support,∃p∈aj (z.al w+(z.coeff w:aq)*(Ud w)),
   p∈aj z∧p-z<(ε:aq)*(Ud u):=by
 have xW:{w:z.support | (w:aq)<u}.Nonempty:=
  ⟨⟨v,hv⟩,(ak.mp hu).2⟩
 obtain⟨w,GJ,C6⟩:=Ta.has_min _ xW
 have kz:∀j∈z.support,j<u→j≤w:=by
  intro j hj K7
  exact Qg (C6 ⟨j,hj⟩ K7)
 have Pc:u∈aj (w:aq):=
  vO hu (kz v hv (ak.mp hu).2) GJ
 have hK:(z.al u).support⊆If u:=by
  simp only[cw]
  exact Rc
 have hH:(z.al w).support⊆If (w:aq):=by
  simp only[cw];exact Rc
 have ht:z.coeff w≠0:=cv.mp w.2
 have DS:((z.coeff w:aq)*(Ud (w:aq))).wlog=w:=by
  rw[uB (by simpa using ht) (jz _),
   oA,fN,Qk]
 have jk:=fw z (w:aq)
 have qI:ab
   (z.al w+(z.coeff w:aq)*(Ud (w:aq)))
     (z.al w).af=
   z.al w:=by
  apply ba
  rwa[DS]
 obtain DW | Cz:=Sf ht
 ·have K8:z.al w∈
    aj (z.al w+(z.coeff w:aq)*(Ud (w:aq))):=by
   apply ak.mpr
   refine⟨qI, ?_⟩
   exact add_lt_of_neg_right _
    (SX (by simpa using DW) (a9 _))
  have hR:z.al w∈aj z:=
   aA jk K8
  have tq:0<z.al w-z:=PP.mpr (ak.mp hR).2
  have xo:(z.al w-z).wlog≤w:=by
   have hh:z.al w-z≤ᵥ (Ud (w:aq)):=by
    rw[←Q1 z (z.al w),HA]
    exact j2 z w
   simpa only[fN]using og tq.ne' hh
  have Fn:0<(ε:aq.{u})*(Ud u):=
   Qq (Uw.mpr Ai) (a9 _)
  have fv:z.al w-z<ᵥ (ε:aq)*(Ud u):=by
   rw[←gN tq.ne' Fn.ne',
    uB (Uw.mpr Ai).ne' (jz _),
    oA,fN,Qk]
   exact xo.trans_lt GJ
  exact⟨w,w.2,z.al w,K8,hR,
   R3 (nX.mp fv) Fn.le⟩
 ·have hL:z.al w∈ao z:=by
   apply aT jk
   apply an.mpr
   refine⟨qI, ?_⟩
   exact Rk _
    (Qq (Uw.mpr Cz) (a9 _))
  have f9:=gq GJ kz
  obtain⟨q,DV,Jv,rU⟩:=gR
   (z.al u) u hK (z.coeff u) Cz Pc Ai
  have K8:z.al u+(q:aq)*(Ud u)∈
    aj (z.al w+(z.coeff w:aq)*(Ud (w:aq))):=by
   simpa only[f9,GE]using rU
  have hR:z.al u+(q:aq)*(Ud u)∈aj z:=
   aA jk K8
  refine⟨w,w.2,z.al u+(q:aq)*(Ud u),K8,hR, ?_⟩
  have K9:z.al u+(q:aq)*(Ud u)-z.al w<
    (ε:aq)*(Ud u):=by
   rw[f9,add_sub_add_left_eq_sub,←Qy]
   apply Q3 _ (a9 _)
   have L3:q-z.coeff u<ε:=by linarith only[Jv]
   rw[←UB]
   exact Up.mpr L3
  exact(sub_lt_sub_left (an.mp hL).2 _).trans K9
lemma dR
  {z v u:aq.{u}}(hv:v∈z.support)(hu:u∈aj v)
  {ε:ℝ}(Ai:0<ε):
  ∃p∈aj z,p-z<(ε:aq)*(Ud u):=by
 obtain⟨_,_,p,_,hp,kz⟩:=
  ek hv hu Ai
 exact⟨p,hp,kz⟩
lemma b0{x s:aq.{u}}
  (hs:x.support⊆IR s):x=x.al s+(x.coeff s:aq)*(Ud s):=by
 have La:s-1<s:=sub_lt_self _ Rb
 have A3:x.al (s-1)=x:=g3 (fun j hj↦La.trans_le (hs hj))
 have kz:∀j∈x.support,j<s→j≤ s-1:=
  fun j hj Pd↦(Pd.not_ge (hs hj)).elim
 simpa only[A3]using gq La kz
end aq
namespace aq
open Set
lemma kV
  {H s v w:aq.{u}}(hH:H.support⊆If s)(hv:v∈H.support)
  (Fm:v<w)(hw:w∈aj s){ε:ℝ}(Ai:0<ε):
  ∃p∈aj H,p-H<(ε:aq)*(Ud w):=by
 have He:w∈aj v:=by
  apply ak.mpr
  refine⟨?_,Fm⟩
  have ht:=bz
   (aw hw).le (hH hv).le
   (by simpa only[(ak.mp hw).1]using Fm.le)
  simpa only[(ak.mp hw).1]using ht
 exact dR hv He Ai
lemma d2
  {H s v w:aq.{u}}(hH:H.support⊆If s)(hv:v∈H.support)
  (Fm:v<w)(hw:w∈aj s){ε:ℝ}(Ai:0<ε):
  ∃p∈aj H,p+(Ud s)<H+(ε:aq)*(Ud w):=by
 obtain⟨p,hp,kz⟩:=kV hH hv Fm hw
  (half_pos Ai)
 have fv:=gM (half_pos Ai) (ak.mp hw).2
 have BO:((ε/2:ℝ):aq.{u})=(ε:aq)/2:=by
  push_cast
  norm_num
 rw[BO]at kz fv
 refine⟨p,hp, ?_⟩
 linarith
lemma iH
  {H w:aq.{u}}(hH:H.support⊆IR w)
  (hc:(H.coeff w:aq.{u}).af=Uf AC)
  {ε:ℝ}(Ai:0<ε):
  ∃p∈aj H,p-H<(ε:aq)*(Ud w):=by
 have hK:(H.al w).support⊆If w:=by
  simp only[cw]
  exact Rc
 obtain⟨r,hr,Fk⟩:=mO (H.al w) w hK hc
  (Rk (H.coeff w) Ai)
 have f9:=b0 hH
 refine⟨H.al w+(r:aq)*(Ud w), ?_, ?_⟩
 ·simpa only[←f9]using hr
 have yc:(r:aq.{u})<(H.coeff w:aq)+(ε:aq):=by
  simpa only[U7]using Up.mpr Fk
 have hm:=Q3 yc (a9 w)
 rw[Qo]at hm
 linarith
lemma c4
  {H s w:aq.{u}}(hH:H.support⊆IR w)(IE:s<w)
  (hc:(H.coeff w:aq.{u}).af=Uf AC)
  {ε:ℝ}(Ai:0<ε):
  ∃p∈aj H,p+(Ud s)<H+(ε:aq)*(Ud w):=by
 obtain⟨p,hp,kz⟩:=iH hH hc
  (half_pos Ai)
 have fv:=gM (half_pos Ai) IE
 have BO:((ε/2:ℝ):aq.{u})=(ε:aq)/2:=by
  push_cast
  norm_num
 rw[BO]at kz fv
 refine⟨p,hp, ?_⟩
 linarith
end aq
namespace aq
open Set
lemma fk
  {H x a:aq.{u}}(hx:0<x)(ha:a∈ao x)
  (qI:ab (H+a) H.af=H)
  (wB:∀b∈aj x,∃p∈aj H,p≤H+b):
  aj (H+a)=aj H:=by
 have Df:=bh hx ha
 apply TC
 ·intro z hz
  have CA:∀w∈aj H,w≤z→z∈aj H:=by
   intro w hw Cl
   have MR:=aA qI hw
   have Lb:=(ak.mp MR).2
   have DU:=(ak.mp hz).1
   have ht:=bz
    (aw hz).le Lb.le (by rwa[DU])
   rw[DU]at ht
   exact ak.mpr
    ⟨b6 (ak.mp hw).1 ht,
      (ak.mp hw).2.trans_le Cl⟩
  rcases cn hz with⟨w,hw,Cl⟩ | ⟨w,hw,Cl⟩
  ·exact CA w hw ((Qr Df).trans Cl)
  ·have FJ:=aA
    (an.mp ha).1 hw
   obtain⟨p,hp,F4⟩:=wB w FJ
   exact CA p hp (F4.trans Cl)
 ·exact aA qI
lemma iq{H s a p:aq.{u}}
  (hH:H.support⊆IR s)(ha:a∈ao ((Ud s)))
  (hp:p.af<H.af):a< |p-H| :=by
 rcases a4 ha with rfl | ⟨v,hv,n,HS⟩
 ·apply abs_pos.mpr
  exact sub_ne_zero.mpr (fun he↦hp.ne (H3 af he))
 ·exact HS.trans_lt (hY hH hp
   (an.mp hv).2 n)
lemma g1{H s a:aq.{u}}
  (hH:H.support⊆IR s)(ha:a∈ao ((Ud s))):
  ab (H+a) H.af=H:=by
 have Df:=bh (a9 s) ha
 have ht:=cI (K:=H) (a:=a) (b:=0)
  (by simp) (fun p hp↦ ?_) (fun p hp↦ ?_)
 ·simpa using ht
 ·have HT:=(an.mp hp).2
  linarith only[HT,Df]
 ·have hg:=iq hH ha (aw hp)
  rw[Q7 (PP.mpr (ak.mp hp).2)]at hg
  simpa using(show H+a<p+0 by linarith only[hg])
lemma la{H s a z:aq.{u}}
  (hH:H.support⊆IR s)(ha:a∈ao ((Ud s)))(hz:z∈ao a):
  ab (H+a) (H+z).af=H+z:=by
 have Jk:=(an.mp hz).2
 have MO:=aT (an.mp ha).1 hz
 have Hh:=bh (a9 s) MO
 apply cI (an.mp hz).1
 ·intro p hp
  have HT:=(an.mp hp).2
  linarith only[Jk,HT]
 ·intro p hp
  have hg:=iq hH ha (aw hp)
  rw[Q7 (PP.mpr (ak.mp hp).2)]at hg
  linarith only[hg,Hh]
lemma iI
  {H s a:aq.{u}}(hH:H.support⊆IR s)(ha:a∈ao ((Ud s)))
  (wB:∀b∈aj ((Ud s)),∃p∈aj H,p≤H+b):
  aQ H (ax a).val=H+a:=by
 have K4:∀z∈ao (aX a),z∈ao ((Ud s)):=by
  intro z hz
  rw[cD]at hz
  rcases hz with rfl | hz
  ·exact ha
  ·exact aT (an.mp ha).1 hz
 have Df:=bh (a9 s) ha
 have hR:∀z∈ao (aX a),aj (H+z)=aj H:=by
  intro z hz
  exact fk (a9 s) (K4 z hz)
   (g1 hH (K4 z hz)) wB
 have hP:∀z∈ao (aX a),
   ab (H+a) (H+z).af=H+z:=by
  intro z hz
  rw[cD]at hz
  rcases hz with rfl | hz
  ·exact aZ _
  ·exact la hH ha hz
 have hB:∀z∈ao (aX a),H+z≤H+a:=by
  intro z hz
  rw[cD]at hz
  rcases hz with rfl | hz
  ·exact L2
  ·exact PW (an.mp hz).2.le H
 have hG:∀z∈ao (aX a),∀p∈ao H,p+z≤H:=by
  intro z hz p hp
  have hg:=iq hH (K4 z hz) (ay hp)
  rw[Rh (Qu.mpr (an.mp hp).2),Q1]at hg
  linarith only[hg]
 have hx:0<aX a:=Df.trans_lt (ff a)
 have A4:a∈ao (aX a):=by rw[cD];simp
 have hb:=dQ hx hR hP hB hG A4
 exact(ij _ _ _).mpr ⟨hb,hR a A4⟩
lemma u1(n:ℕ):
  Real.aB ((2:ℝ)⁻¹^n)=(2:aq.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma mP{H s:aq.{u}}
  (hs:s∈H.support){b:aq.{u}}(hb:b∈aj ((Ud s))):
  ∃p∈aj H,p≤H+b:=by
 obtain⟨w,hw,n,MS⟩:=bf hb
 obtain⟨p,hp,kz⟩:=dR hs hw
  (show 0<(2:ℝ)⁻¹^n by positivity)
 rw[u1]at kz
 refine⟨p,hp, ?_⟩
 linarith only[kz,MS]
lemma gr{H s a:aq.{u}}
  (hH:H.support⊆IR s)(hs:s∈H.support)(ha:a∈ao ((Ud s))):
  aQ H (ax a).val=H+a:=
 iI hH ha
  (fun _ hb↦mP hs hb)
@[simp] lemma support_neg(x:aq.{u}):(-x).support=x.support:=by
 rw[←fe,qT]
 simp only[TS,fe]
lemma oq{H s a:aq.{u}}
  (hH:H.support⊆IR s)(hs:s∈H.support)(ha:a∈ao ((Ud s))):
  ep H (ax a).val=H-a:=by
 have EG:(-H).support⊆IR s:=by simpa only[support_neg]using hH
 have GK:s∈(-H).support:=by simpa only[support_neg]using hs
 rw[dk,gr EG GK ha]
 ring
lemma o9{H s v:aq.{u}}
  (hH:H.support⊆IR s)(hs:s∈H.support)(hv:v∈ao s)(n:ℕ):
  aQ H (((Ud (ax v))).val*(n:rq))=H+(n:aq)*(Ud v):=by
 have ht:=gr hH hs (cN hv n)
 simpa only[j3,qb,Ul]using ht
lemma eI(K s:aq.{u})
  (hK:K.support⊆If s){r:ℝ}(hr:r≠0):
  s∈(K+(r:aq)*(Ud s)).support:=by
 have Pe:K.coeff s=0:=en.mp (fun hs↦(RG s) (hK hs))
 have hm:((r:aq.{u})*(Ud s)).aH=ag.single s r:=
  rQ (ag.bF s r)
 have eW:((r:aq.{u})*(Ud s)).coeff s=r:=by
  rw[←cU,hm,ag.coeff_single]
  simp
 apply cv.mpr
 rw[uG,Pi.add_apply,Pe,eW,Qk]
 exact hr
lemma qo(K s:aq.{u})
  (hK:K.support⊆If s){r:ℝ}(hr:r≠0)
  {v:aq.{u}}(hv:v∈ao s)(n:ℕ):
  aQ (K+(r:aq)*(Ud s)) (((Ud (ax v))).val*(n:rq))=
   K+(r:aq)*(Ud s)+(n:aq)*(Ud v):=
 o9 (fa K s hK r)
  (eI K s hK hr) hv n
end aq
namespace aq
open Set
lemma u3(n:ℕ):
  Real.aB ((2:ℝ)⁻¹^n)=(2:aq.{u})⁻¹^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma gS(K s:aq.{u})
  (hK:K.support⊆If s){t:ℝ}(ht:t≠0){b:aq.{u}}
  (hb:b∈aj ((Ud s))):
  ∃p∈aj (K+(t:aq)*(Ud s)),p≤K+b:=by
 obtain⟨w,hw,n,MS⟩:=bf hb
 have Ai:0<(2:ℝ)⁻¹^(n+1):=by positivity
 obtain⟨p,hp,kz⟩:=dR
  (eI K s hK ht) hw Ai
 have IF:=aV t Ai (ak.mp hw).2
 rw[u3]at kz IF
 have he:2*((2:aq.{u})⁻¹^(n+1)*(Ud w))=
   (2:aq)⁻¹^n*(Ud w):=by
  rw[Qi]
  field_simp
 refine⟨p,hp, ?_⟩
 linarith only[kz,IF,he,MS]
lemma nc{W Z:aq.{u}}
  (jk:ab Z W.af=W)
  (wB:∀p∈aj Z,∃q∈aj W,q≤p):
  aj Z=aj W:=by
 apply TC
 ·intro p hp
  obtain⟨q,hq,rU⟩:=wB p hp
  have MT:=aA jk hq
  have DX:=(ak.mp hp).1
  have A3:=bz (aw hp).le
   (ak.mp MT).2.le (by rwa[DX])
  rw[DX]at A3
  exact ak.mpr
   ⟨b6 (ak.mp hq).1 A3,
     (ak.mp hq).2.trans_le rU⟩
 ·exact aA jk
lemma lV
  (K s:aq.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (rV:(r:aq.{u})=aX (t:aq.{u})):
  aj (K+(r:aq)*(Ud s))=
   aj (K+(t:aq)*(Ud s)):=by
 have A3:t<r:=Up.mp (by rw[rV];exact ff _)
 have C7:ab (r:aq.{u}) (t:aq).af=t:=by
  rw[rV]
  exact bH _
 have jk:=a3 K s hK C7
 have NZ:aj (r:aq.{u})=aj (t:aq.{u}):=by
  rw[rV,oE]
 have Pf:(t:aq.{u})≠0:=by simpa using ht
 have DY:ab (K+(t:aq)*(Ud s)) K.af=K:=by
  apply ba
  rw[uB Pf (jz _),oA,fN,Qk]
  exact hK
 apply nc jk
 intro p hp
 rcases cn hp with⟨q,hq,rU⟩ | ⟨q,hq,rU⟩
 ·by_cases se:0<r
  ·have Pg:=aA DY hq
   refine⟨q,Pg, ?_⟩
   have D9:=Q2 (Uw.mpr se).le (bm s)
   exact(Qr D9).trans rU
  ·have DW:t<0:=A3.trans_le (Qg se)
   have Ph:K∈aj (K+(t:aq)*(Ud s)):=by
    apply ak.mpr
    refine⟨DY, ?_⟩
    have Kh:=SX (Real.zl.mpr DW) (a9 s)
    linarith only[Kh]
   have hg:=a0 hK
    (aw hq) (-r)
   rw[Q7 (PP.mpr (ak.mp hq).2),Uq,
    Rl]at hg
   refine⟨K,Ph, ?_⟩
   linarith only[hg,rU]
 ·by_cases se:0<r
  ·rcases fT se hq with⟨b,hb,Lc⟩ |
     ⟨c,hc,N0,a,ha,J8⟩
   ·obtain⟨p0,Jx,MU⟩:=gS K s hK ht hb
    exact⟨p0,Jx,MU.trans ((PW Lc K).trans rU)⟩
   ·have N1:(c:aq.{u})∈aj (t:aq.{u}):=by rwa[←NZ]
    have MV:t<c:=Up.mp (ak.mp N1).2
    have Jx:=b1 K s hK MV
     (ak.mp N1).1 ha
    exact⟨_,Jx,(PW J8 K).trans rU⟩
  ·have MW:r≠0:=by
    intro he
    have K2:(t:aq.{u})∈ao (r:aq.{u}):=
     an.mpr ⟨C7,Up.mpr A3⟩
    simp only[he,UE,zD,TX]at K2
   have IG:r<0:=QQ (Qg se) MW
   have DW:t<0:=A3.trans IG
   have MX:-q∈ao (((-r:ℝ):aq.{u})*(Ud s)):=by
    simpa only[Uq,Rl]using cx.mpr hq
   rcases f0 (neg_pos.mpr IG) MX with
     ⟨a,ha,DV⟩ | ⟨c,hc,N0,a,ha,J8⟩
   ·have Jx:=b1 K s hK DW
     (by simp) ha
    refine⟨K-a, ?_, ?_⟩
    ·simpa only[UE,Rn,zero_sub,Qp,Qk]using Jx
    ·linarith only[DV,rU]
   ·have Ju:((-c:ℝ):aq.{u})∈aj (r:aq.{u}):=by
     have hh:=c6.mpr N0
     simpa only[Uq,Qn]using hh
    rw[NZ]at Ju
    have MV:t< -c:=Up.mp (ak.mp Ju).2
    have Jx:=b1 K s hK MV
     (ak.mp Ju).1 ha
    refine⟨_,Jx, ?_⟩
    rw[Uq,Rl]
    linarith only[J8,rU]
end aq
namespace aq
open Set
lemma ye(r t:ℝ)
  (h:(r:aq.{u})=aX (t:aq.{u})):
  ((-r:ℝ):aq.{u})=aP ((-t:ℝ):aq.{u}):=by
 rw[Uq,Uq,h]
 rw[←kR,dk,Qn,lJ]
lemma dS
  (K s:aq.{u})(hK:K.support⊆If s){r t:ℝ}
  (rV:(r:aq.{u})=aX (t:aq.{u}))
  {a:aq.{u}}(ha:a∈ao ((Ud s))):
  K+((t:aq)*(Ud s)+a)∈ao (K+(r:aq)*(Ud s)):=by
 have HU:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have CB:=ye r t rV
 have Jy:-r< -t:=Up.mp (by rw[CB];exact e8 _)
 have C7:ab ((-r:ℝ):aq.{u})
   (((-t:ℝ):aq.{u})).af=((-t:ℝ):aq.{u}):=by
  rw[CB]
  exact bt _
 have h:=b1 (-K) s HU Jy C7 ha
 have hZ:-K+((-r:ℝ):aq.{u})*(Ud s)=-(K+(r:aq)*(Ud s)):=by
  rw[Uq]
  ring
 have hP:-K+(((-t:ℝ):aq.{u})*(Ud s)-a)=
   -(K+((t:aq)*(Ud s)+a)):=by
  rw[Uq]
  ring
 rw[hZ,hP]at h
 exact c6.mp h
lemma fM
  (K s:aq.{u})(hK:K.support⊆If s){r t:ℝ}
  (rV:(r:aq.{u})=aX (t:aq.{u}))
  {p:aq.{u}}(hp:p∈ao (K+(r:aq)*(Ud s))):
  p≤K+(t:aq)*(Ud s)∨
   ∃v∈ao s,∃n:ℕ,
    p≤K+((t:aq)*(Ud s)+(n:aq)*(Ud v)):=by
 have HU:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have CB:=ye r t rV
 have hZ:-K+((-r:ℝ):aq.{u})*(Ud s)=-(K+(r:aq)*(Ud s)):=by
  rw[Uq]
  ring
 have hW:-K+((-t:ℝ):aq.{u})*(Ud s)=-(K+(t:aq)*(Ud s)):=by
  rw[Uq]
  ring
 have Jt:-p∈aj (-K+((-r:ℝ):aq.{u})*(Ud s)):=by
  rw[hZ]
  exact c6.mpr hp
 rcases kk (-K) s HU CB Jt with
  h | ⟨v,hv,n,hn⟩
 ·left
  rw[hW]at h
  exact neg_le_neg_iff.mp h
 ·right
  refine⟨v,hv,n, ?_⟩
  rw[Uq,Rl]at hn
  linarith only[hn]
lemma t9{s v:aq.{u}}
  (hv:v∈ao s)(n:ℕ):
  ((Ud (ax v))).val*(n:rq)<((Ud (ax s))).val:=by
 have hn:Uf (((Ud (ax v))).val*(n:rq))<(Ud (ax s)):=by
  rw[aa.oy,aa.dh,Uy]
  exact aa.fX (b5 hv) n
 simpa only[Ul]using Uk.strictMono hn
lemma et
  (K s:aq.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (rV:(r:aq.{u})=aX (t:aq.{u})):
  aQ (K+(t:aq)*(Ud s)) ((Ud (ax s))).val=
   K+(r:aq)*(Ud s):=by
 let W:=K+(t:aq)*(Ud s)
 let Z:=K+(r:aq)*(Ud s)
 have hW:W∈ao Z:=by
  have hh:=dS K s hK rV
   (cj (a9 s))
  simpa only[PY]using hh
 have hR:aj Z=aj W:=
  lV K s hK ht rV
 have C8 (v:aq.{u}) (hv:v∈ao s) (n:ℕ):
   W+(n:aq)*(Ud v)∈ao Z∧
   (W+(n:aq)*(Ud v)).af=
     Uf (W.af.val+((Ud (ax v))).val*(n:rq)):=by
  have FM:=qo K s hK ht hv n
  change aQ W _=_ at FM
  constructor
  ·have hh:=dS K s hK rV
    (cN hv n)
   simpa only[W,GE]using hh
  ·rw[←FM,ck]
 have hQ:0<((Ud (ax s))).val:=by
  simpa only[UY]using Uk.strictMono
   (aa.a9 (ax s))
 have hB:W.af<Uf (W.af.val+((Ud (ax s))).val):=
  Uf.strictMono (Rk _ hQ)
 have Jz:Z.af≤Uf (W.af.val+((Ud (ax s))).val):=by
  apply(cr _ _).mpr
  constructor
  ·intro p hp
   rcases fM K s hK rV hp with
    Pj | ⟨v,hv,n,Jt⟩
   ·exact(a7 hp Pj (an.mp hW).2.le).trans_lt hB
   ·have hb:=a7 hp (by simpa only[W,GE]using Jt)
     (an.mp (C8 v hv n).1).2.le
    rw[(C8 v hv n).2]at hb
    exact hb.trans_lt (Uf.strictMono
     ((QR W.af.val).strictMono (t9 hv n)))
  ·intro p hp
   rw[hR]at hp
   exact(aw hp).trans hB
 have JA:Uf (W.af.val+((Ud (ax s))).val)≤Z.af:=by
  by_cases K3:ax s=0
  ·have hb:=TV (ay hW)
   simpa only[K3,aa.iE,aa.Ba,aa.k0,
    Uy]using hb
  ·have N2:W.af.val≤Z.af.val:=
    Uk.monotone (ay hW).le
   have DZ:(Ud (ax s))≤Uf (Z.af.val-W.af.val):=by
    apply(aa.tH K3).mpr
    intro α Pk n
    obtain⟨v,hv,MY⟩:=cX Pk
    have hb:=ay (C8 v hv n).1
    rw[(C8 v hv n).2]at hb
    have zU:=Uk.strictMono hb
    simp only[Ul]at zU
    have Gw:Uf (((Ud (ax v))).val*(n:rq))≤
      Uf (Z.af.val-W.af.val):=
     Uf.monotone ((Rd N2).mpr zU.le)
    rw[aa.oy,aa.dh,
     Uy]at Gw
    exact(QD (aa.g6.mpr MY) bot_le).trans Gw
   have Fo:=Uk.monotone DZ
   simp only[Ul]at Fo
   apply Uk.le_iff_le.mp
   simpa only[Ul]using((Rd N2).mp Fo)
 change aQ W ((Ud (ax s))).val=Z
 exact(ij _ _ _).mpr ⟨PV Jz JA,hR⟩
lemma ga
  (K s:aq.{u})(hK:K.support⊆If s){r t:ℝ}(ht:t≠0)
  (rV:(r:aq.{u})=aP (t:aq.{u})):
  ep (K+(t:aq)*(Ud s)) ((Ud (ax s))).val=
   K+(r:aq)*(Ud s):=by
 have HU:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have CB:((-r:ℝ):aq.{u})=aX ((-t:ℝ):aq.{u}):=by
  rw[Uq,Uq,rV]
  rw[←kR,dk,Qn,lJ]
 have hZ:-K+((-r:ℝ):aq.{u})*(Ud s)=-(K+(r:aq)*(Ud s)):=by
  rw[Uq]
  ring
 have hW:-K+((-t:ℝ):aq.{u})*(Ud s)=-(K+(t:aq)*(Ud s)):=by
  rw[Uq]
  ring
 have hh:=et (-K) s HU
  (neg_ne_zero.mpr ht) CB
 rw[hZ,hW]at hh
 rw[dk,hh,Qn]
lemma il
  (K s:aq.{u})(hK:K.support⊆If s){r:ℝ}(hr:r≠0)
  (hf:(r:aq.{u}).af<Uf AC):
  ∃q:Do,q≠0∧(q:aq.{u})=aX (r:aq.{u})∧
   aQ (K+(r:aq)*(Ud s)) ((Ud (ax s))).val=
    K+(q:aq)*(Ud s):=by
 have JC:(aX (r:aq.{u})).af<Uf AC:=by
  rw[dy]
  obtain⟨n,hn⟩:=UC.mp hf
  rw[hn]
  exact_mod_cast Ut (n+1)
 obtain⟨q,hq⟩:=fR.mp JC
 have MZ:q≠0:=by
  intro he
  have hh:(aX (r:aq.{u})).af=0:=by rw[←hq,he];simp
  simp only[dy,aa.oP,SB,and_false]at hh
 have rV:((q.toRat:ℝ):aq.{u})=aX (r:aq.{u}):=by
  simpa only[Uo]using hq
 refine⟨q,MZ,hq, ?_⟩
 have hh:=et K s hK hr rV
 simpa only[Uo]using hh
end aq
namespace aq
open Set
lemma fG
  {H w z:aq.{u}}(hH:H.support⊆IR w)(HK:z<w):
  H.support⊆IR z∧
   (H.coeff z:aq.{u}).af<Uf AC:=by
 refine⟨fun v hv↦(HK.le.trans (hH hv)), ?_⟩
 have hz:H.coeff z=0:=en.mp (fun hz↦HK.not_ge (hH hz))
 rw[hz,UE,d3]
 exact_mod_cast Rf
lemma cm (H s : aq.{u}) :
  ∃C:aq,s≤C∧(C=s∨C∈aj s)∧
   ∀w∈aj s,
   (H.support⊆IR w∧
     (H.coeff w:aq.{u}).af<Uf AC)↔w≤C:=by
 classical
 let P:aq→Prop:=fun w↦w∈aj s∧H.support⊆IR w∧
  (H.coeff w:aq.{u}).af<Uf AC
 by_cases hP:∃w,P w
 ·obtain ⟨C, hC, wA⟩ := (InvImage.wf af RW).has_min {w | P w} hP
  refine⟨C,(ak.mp hC.1).2.le,Qa hC.1, ?_⟩
  intro w hw
  constructor
  ·intro mw
   have hb:C.af≤w.af:=Qg (wA w ⟨hw,mw⟩)
   have h:=k9 hb
    (aw hw).le
    (show s<ab s C.af by
          rw[(ak.mp hC.1).1]
          exact(ak.mp hC.1).2)
    (show ab s C.af≤C by
          rw[(ak.mp hC.1).1])
   simpa only[(ak.mp hw).1]using h
  ·intro IJ
   rcases IJ.lt_or_eq with IJ | rfl
   ·exact fG hC.2.1 IJ
   ·exact hC.2
 ·refine⟨s,L2,Lt rfl, ?_⟩
  intro w hw
  constructor
  ·intro mw
   exact(hP ⟨w,hw,mw⟩).elim
  ·intro MR
   exact((ak.mp hw).2.not_ge MR).elim
lemma lb (H s : aq.{u}) :
  ∃ C : aq, s ≤ C ∧ (C = s ∨ C ∈ aj s) ∧
   a8 C s=
    {i | ab s (Uf i.toOrd.1)<s∨
          (H.support⊆IR (ab s (Uf i.toOrd.1))∧
            (H.coeff (ab s (Uf i.toOrd.1)):aq.{u}).af<
              Uf AC)}:=by
 obtain⟨C,M0,hC,mw⟩:=cm H s
 refine⟨C,M0,hC, ?_⟩
 ext i
 rw[dv]
 change(_∨_)↔(_∨_)
 by_cases hl:ab s (Uf i.toOrd.1)<s
 ·simp only[hl,true_or]
 ·have hb:Uf i.toOrd.1<s.af:=by
   apply Uk.lt_iff_lt.mp
   simpa only[Ul,CO]using i.toOrd.2
  have xW:ab s (Uf i.toOrd.1)≠s:=by
   intro he
   have hh:=bO s (Uf i.toOrd.1)
   rw[he]at hh
   exact hb.not_ge hh
  have hr:ab s (Uf i.toOrd.1)∈aj s:=
   bq.mpr ⟨_,hb,rfl,QQ (Qg hl) xW.symm⟩
  simpa only[hl,false_or]using(mw _ hr).symm
end aq
namespace aq
open Set
def c0 (H s : aq.{u}) : Se s.af.val.ToType :=
 {i | ab s (Uf i.toOrd.1)<s∨
  (H.support⊆IR (ab s (Uf i.toOrd.1))∧
    (H.coeff (ab s (Uf i.toOrd.1)):aq.{u}).af<
        Uf AC)}
lemma qd (H s : aq.{u}) (i : s.af.val.ToType) :
  i∈c0 H s↔
   ab s (Uf i.toOrd.1) < s ∨
    (H.support⊆IR (ab s (Uf i.toOrd.1))∧
          (H.coeff (ab s (Uf i.toOrd.1)):aq.{u}).af<
         Uf AC):=by
 rw[c0]
 rfl
def aK(H s:aq.{u}):aa.{u}:=
 dG s (c0 H s)
lemma eJ(H s:aq.{u}):
  aK H s=dG s (c0 H s):=by
 rw[aK]
lemma lW(H s C:aq.{u})
  (hC:∀w∈aj s,
    (H.support⊆IR w∧
      (H.coeff w:aq.{u}).af<Uf AC)↔w≤C):
  c0 H s=a8 C s:=by
 ext i
 rw[qd,dv]
 by_cases hl:ab s (Uf i.toOrd.1)<s
 ·simp only[hl,true_or]
 ·have hb:Uf i.toOrd.1<s.af:=by
   apply Uk.lt_iff_lt.mp
   simpa only[Ul,CO]using i.toOrd.2
  have xW:ab s (Uf i.toOrd.1)≠s:=by
   intro he
   have hh:=bO s (Uf i.toOrd.1)
   rw[he]at hh
   exact hb.not_ge hh
  have hr:ab s (Uf i.toOrd.1)∈aj s:=
   bq.mpr ⟨_,hb,rfl,QQ (Qg hl) xW.symm⟩
  simpa only[hl,false_or]using hC _ hr
lemma cd(H s C:aq.{u})
  (hC:∀w∈aj s,
    (H.support⊆IR w∧
      (H.coeff w:aq.{u}).af<Uf AC)↔w≤C):
  aK H s=aO C s:=by
 rw[eJ,lW H s C hC,
  f8]
lemma iA(H s:aq.{u}):
  ∃C:aq,s≤C∧(C=s∨C∈aj s)∧
   c0 H s=a8 C s∧
   aK H s=aO C s:=by
 obtain⟨C,M0,hC,he⟩:=lb H s
 have hp:c0 H s=a8 C s:=by
  simpa only[c0]using he.symm
 exact⟨C,M0,hC,hp,by rw[eJ,hp,
  f8]⟩
lemma oI{H K:aq.{u}}(hs:H.support=K.support)
  (hc:∀w:aq.{u},
    (H.coeff w:aq.{u}).af<Uf AC↔
      (K.coeff w:aq.{u}).af<Uf AC)
  (s:aq.{u}):c0 H s=c0 K s:=by
 ext i
 simp only[qd,hs,hc]
lemma vP(H s:aq.{u}):
  c0 (-H) s=c0 H s:=by
 apply oI
 ·rw[←fe,←fe,qT,TS]
 ·intro w
  simp only[qT,Pi.neg_apply,Uq,bg]
lemma zH(H s:aq.{u}):aK (-H) s=aK H s:=by
 rw[eJ,vP,eJ]
lemma d7(H s:aq.{u})
  (zI:∀w∈aj s,¬(H.support⊆IR w∧
    (H.coeff w:aq.{u}).af<Uf AC)):
  aK H s=(Ud (ax s)):=by
 rw[cd H s s,rD]
 intro w hw
 exact iff_of_false (zI w hw) (ak.mp hw).2.not_ge
lemma os{H s:aq.{u}}
  (hs:s∈H.support):aK H s=(Ud (ax s)):=by
 apply d7
 intro w hw mw
 exact(ak.mp hw).2.not_ge (Rm.mp (mw.1 hs))
end aq
namespace aq
open Ordinal
lemma u5(x:aq.{u}){a b:aa.{u}}
  (hab:a≤b)(hb:b≤x.af):
  ax (ab x a)≤ax (ab x b):=by
 have ha:a≤(ab x b).af:=by
  rw[aJ x hb]
  exact hab
 simpa only[aR x hab hb]using
  es (ab x b) ha
lemma wC (x:aq.{u}){a b:aa.{u}}
  (hab:a<b)(hb:b≤x.af)(hl:ab x a<x):
  ax (ab x a)<ax (ab x b):=by
 have ha:a<(ab x b).af:=by
  rw[aJ x hb]
  exact hab
 have hv:=aR x hab.le hb
 have h:=ct (ab x b) ha
  (by rw[hv];exact(b3 x hab hb).mpr hl)
 rwa[hv]at h
lemma qr(C x:aq.{u})
  (j:a8 C x):
  ∀b<ax x,∃i:IR j,
   b≤ax (ab x (Uf i.1.1.toOrd.1)):=by
 intro b hb
 obtain⟨z,hz,Jm⟩:=cX hb
 obtain⟨a,ha,Gx,hl⟩:=bZ.mp hz
 let k:a8 C x:=
  ⟨AP ⟨a.val,Uk.strictMono ha⟩,by
    apply dv.mpr
    left
    simpa only[Qs,Qm,Uy,Gx]
     using hl⟩
 refine⟨⟨max j k,QS j k⟩, ?_⟩
 have hk:b≤ax (ab x (Uf k.1.toOrd.1)):=by
  simpa only[k,Qs,Qm,Uy,Gx]
   using Jm
 apply hk.trans
 apply u5 x
 ·exact Uf.monotone (AP.symm.monotone (QT j k))
 ·exact(Uf.strictMono (CO.1 (max j k).1.toOrd.2)).le
lemma vQ (C x : aq.{u}) (j : a8 C x) :
  AC≤typeLT (Σₗ i:IR j,
   ((Ud (ax (ab x (Uf i.1.1.toOrd.1))+1))).val.ToType):=by
 let W (i:IR j):=
  ((Ud (ax (ab x (Uf i.1.1.toOrd.1))+1))).val.ToType
 have h:=Ordinal.xY W ⟨j,le_refl j⟩
 rw[Qt]at h
 apply Sk ?_ h
 change AC≤((Ud (ax (ab x
  (Uf j.1.toOrd.1))+1))).val
 simpa only[aa.Gr,Ul]using
  Uk.monotone (aa.g6.mpr
   (show (1 : aa.{u}) ≤
     ax (ab x (Uf j.1.toOrd.1))+1 from
          S2 bot_le))
lemma kA(C x:aq.{u})
  (j:a8 C x)
  (IK:∀i:IR j,ab x (Uf i.1.1.toOrd.1)<x):
  aO C x=Uf
   ((aO C (ab x (Uf j.1.toOrd.1))).val +
     ((Ud (ax x))).val):=by
 let p (i:IR j):=ax (ab x (Uf i.1.1.toOrd.1))
 have hp:St p:=by
  intro i k KJ
  apply wC x
  ·exact Uf.strictMono (AP.symm.strictMono KJ)
  ·exact(Uf.strictMono (CO.1 k.1.1.toOrd.2)).le
  ·exact IK i
 have he:=aa.l8 p (ax x) hp
  (fun i↦ct x
    (Uf.strictMono (CO.1 i.1.1.toOrd.2)) (IK i))
  (qr C x j)
 rw[Ordinal.one_add_of_omega0_le (vQ C x j)]at he
 have KK:=H3 Uk he
 rw[Ul]at KK
 rw[jI C x j,KK]
lemma rE (C x : aq.{u}) {a : rq.{u}} (ha : a ≠ 0) :
  aO C (aQ x a)=Uf
   ((aO C x).val+((Ud (ax (aQ x a)))).val):=by
 have Ag:x.af<(aQ x a).af:=by
  simpa only[ft]using hT x
   (SY.mpr ha)
 let j:a8 C (aQ x a):=
  ⟨AP ⟨x.af.val,Uk.strictMono Ag⟩,by
    apply dv.mpr
    left
    simpa only[Qs,Qm,
     Uy,dA,ft]using
          d0 x (SY.mpr ha)⟩
 have hp (i:IR j):ab (aQ x a)
   (Uf i.1.1.toOrd.1)<aQ x a:=by
  apply j1
  ·have hi:=AP.symm.monotone i.2
   change(AP _).toOrd.1≤ i.1.1.toOrd.1 at hi
   simpa only[Qs,Qm,Uy]using
    Uf.monotone hi
  ·exact Uf.strictMono (CO.1 i.1.1.toOrd.2)
 simpa only[j,Qs,Qm,Uy,
  dA]using
   kA C (aQ x a) j hp
lemma m6(C x:aq.{u}):
  aO C (aX x)=Uf
   ((aO C x).val+((Ud (ax x+1))).val):=by
 simpa only[lJ,xl]using
  rE C x SB
end aq
namespace aq
open Ordinal
lemma eU(C x:aq.{u})
  (j:a8 C x)(p:aa.{u})
  (hp:∀i:IR j,
    ax (ab x (Uf i.1.1.toOrd.1))=p):
  aO C x=Uf
   ((aO C (ab x (Uf j.1.toOrd.1))).val +
     ((Ud (p+1))).val*typeLT (IR j)):=by
 rw[jI C x j]
 have he:typeLT (Σₗ i:IR j,
   ((Ud (ax (ab x (Uf i.1.1.toOrd.1))+1))).val.ToType)=
   typeLT (Σₗ _i:IR j,((Ud (p+1))).val.ToType):=by
  apply Ordinal.jT _ _ (OrderIso.refl (IR j))
  intro i
  simp only[Qt,hp]
 rw[he,Ordinal.uZ,Qt]
end aq
namespace aq
open Ordinal
lemma fl (C x : aq.{u})
  (h:∀y∈aj x,¬y≤C):aO C x=(Ud (ax x)):=by
 rw[fZ]
 have hs:{i:x.af.val.ToType |
   ab x (Uf i.toOrd.1)<x∨
    ab x (Uf i.toOrd.1)≤C}=
   {i | ab x (Uf i.toOrd.1)<x}:=by
  ext i
  change(_∨_)↔_
  constructor
  ·rintro(hl | hC)
   ·exact hl
   ·by_contra hn
    have hi:Uf i.toOrd.1<x.af:=Uf.strictMono (CO.1 i.toOrd.2)
    have xW:ab x (Uf i.toOrd.1)≠x:=by
          intro he
          have hb:=aJ x hi.le
          rw[he]at hb
          exact hi.ne hb.symm
    have hr:x<ab x (Uf i.toOrd.1):=
          QQ (Qg hn) xW.symm
    exact h _ (bq.mpr ⟨_,hi,rfl,hr⟩) hC
  ·exact Lt
 rw[hs,gE]
lemma j8{C x:aq.{u}}(hC:x≤C):
  aO C (aP x)=Uf
   ((aO C x).val+((Ud (ax x+1))).val):=by
 have hx:x.af<(aP x).af:=by
  rw[dF]
  exact Ri _
 let j:a8 C (aP x):=
  ⟨AP ⟨x.af.val,Uk.strictMono hx⟩,by
    apply dv.mpr
    right
    simpa only[Qs,Qm,Uy,
     bt]using hC⟩
 have Ld (i:a8 C (aP x)):i≤j:=by
  change i.1≤AP _
  apply AP.symm.le_iff_le.mp
  rw[Qm]
  change i.1.toOrd.1≤x.af.val
  have he:(aP x).af.val=x.af.val+1:=
   (H3 Uk (dF x)).trans (aa.pj _)
  exact Qv.mp (i.1.toOrd.2.trans_eq he)
 let:Unique (IR j):=
  { default := ⟨j, le_refl j⟩
    uniq:=fun i↦Sy (PV (Ld i.1) i.2)}
 have hp (i:IR j):
   ax (ab (aP x) (Uf i.1.1.toOrd.1))=
    ax x:=by
  have hi:i=⟨j,le_refl j⟩:=Subsingleton.elim _ _
  rw[hi]
  simp only[j,Qs,Qm,Uy,
   bt]
 have h:=eU C (aP x)
  j (ax x) hp
 rw[Ordinal.type_eq_one_of_unique,QC]at h
 simpa only[j,Qs,Qm,Uy,
  bt]using h
end aq
namespace aq
open Set Ordinal
lemma c9(H x C:aq.{u})
  (hC:∀w∈aj x,
    (H.support⊆IR w∧
      (H.coeff w:aq.{u}).af<Uf AC)↔w≤C)
  {v:aq.{u}}(hv:ab x v.af=v):
  aK H v=aO C v:=
 cd H v C
  (fun w hw↦hC w (aA hv hw))
lemma m7(H:aq.{u}):aK H 0=1:=by
 obtain⟨C,_,_,_,hC⟩:=iA H 0
 rw[hC,qH]
lemma ld(H x:aq.{u}):
  aK H (aX x)=Uf
   ((aK H x).val+((Ud (ax x+1))).val):=by
 obtain⟨C,_,_,hC⟩:=cm H (aX x)
 rw[cd H _ C hC,
  c9 H _ C hC (bH x),
  m6]
lemma cQ{H x:aq.{u}}
  (mw:H.support⊆IR x∧
    (H.coeff x:aq.{u}).af<Uf AC):
  aK H (aP x)=Uf
   ((aK H x).val+((Ud (ax x+1))).val):=by
 obtain⟨C,_,_,hC⟩:=cm H (aP x)
 have hx:x∈aj (aP x):=
  ak.mpr ⟨bt x,e8 x⟩
 rw[cd H _ C hC,
  c9 H _ C hC (bt x),
  j8 ((hC x hx).mp mw)]
lemma pa{C x:aq.{u}}(hC:C<x):
  aO C (aP x)=aO C x:=by
 have hx:∀w∈aj x,¬w≤C:=by
  intro w hw IJ
  exact((hC.trans (ak.mp hw).2).not_ge IJ)
 have hm:∀w∈aj (aP x),¬w≤C:=by
  intro w hw IJ
  rw[fU]at hw
  rcases mem_insert_iff.mp hw with rfl | hw
  ·exact hC.not_ge IJ
  ·exact hx w hw IJ
 rw[fl C _ hm,
  fl C _ hx,wu]
lemma ot{H x:aq.{u}}
  (zI:¬(H.support⊆IR x∧
    (H.coeff x:aq.{u}).af<Uf AC)):
  aK H (aP x)=aK H x:=by
 obtain⟨C,_,_,hC⟩:=cm H (aP x)
 have hx:x∈aj (aP x):=
  ak.mpr ⟨bt x,e8 x⟩
 rw[cd H _ C hC,
  c9 H _ C hC (bt x),
  pa (QA (fun h↦zI ((hC x hx).mpr h)))]
lemma dH(H x:aq.{u}){a:aa.{u}}
  (ha:a≤x.af):aK H (ab x a)≤aK H x:=by
 obtain⟨C,_,_,hC⟩:=cm H x
 rw[cd H _ C hC,
  c9 H _ C hC (by
   rw[aJ x ha])]
 exact i1 C x ha
lemma i6
  (C x:aq.{u}){a:aa.{u}}(ha:a+1≤x.af)
  (hr:ab x a<x∨ab x a≤C):
  aO C (ab x (a+1))=Uf
   ((aO C (ab x a)).val +
     ((Ud (ax (ab x a)+1))).val):=by
 have N3:a<x.af:=(Ri a).trans_le ha
 by_cases hl:ab x a<x
 ·rw[dW x ha hl,m6]
 ·have xW:ab x a≠x:=by
   intro he
   have hb:=aJ x N3.le
   rw[he]at hb
   exact N3.ne hb.symm
  have hh:x<ab x a:=QQ (Qg hl) xW.symm
  rw[c3 x ha hh,
   j8 (hr.resolve_left hl)]
lemma lX
  (C x:aq.{u})(j:a8 C x)
  (C6:∀i:a8 C x,i≤j):
  aO C x=Uf
   ((aO C (ab x (Uf j.1.toOrd.1))).val +
     ((Ud (ax (ab x (Uf j.1.toOrd.1))+1))).val):=by
 let:Unique (IR j):=
  { default := ⟨j, le_refl j⟩
    uniq:=fun i↦Sy (PV (C6 i.1) i.2)}
 have hp (i:IR j):
   ax (ab x (Uf i.1.1.toOrd.1))=
    ax (ab x (Uf j.1.toOrd.1)):=by
  have hi:i=⟨j,le_refl j⟩:=Subsingleton.elim _ _
  rw[hi]
 have h:=eU C x j
  (ax (ab x (Uf j.1.toOrd.1))) hp
 simpa only[Ordinal.type_eq_one_of_unique,QC]using h
lemma nJ (C x : aq.{u})
  (u6:Tc x.af.val)(M:aa.{u}):
  aO C x≤M↔
   ∀a<x.af,aO C (ab x a)≤M:=by
 constructor
 ·exact fun h a ha↦(i1 C x ha.le).trans h
 ·intro h
  have tq:(0:aa.{u})<x.af:=
   Uk.lt_iff_lt.mp (by simpa only[UY]using u6.pos)
  have hM:1≤M:=by
   simpa only[uU,qH]using h 0 tq
  by_cases wB:∀i:a8 C x,
    ∃j:a8 C x,i<j
  ·apply nb C x M hM
   intro i
   obtain⟨j,hij⟩:=wB i
   exact⟨j,hij,h _ (Uf.strictMono (CO.1 j.1.toOrd.2))⟩
  ·push Not at wB
   obtain⟨j,hj⟩:=wB
   let a:aa.{u}:=Uf j.1.toOrd.1
   have ha:a+1<x.af:=by
    apply Uk.lt_iff_lt.mp
    rw[aa.pj,Ul]
    exact u6.succ_lt j.1.toOrd.2
   have he:=i6 C x ha.le
    (dv.mp j.2)
   calc
    aO C x=Uf
           ((aO C (ab x a)).val +
             ((Ud (ax (ab x a)+1))).val):=
          lX C x j hj
    _=aO C (ab x (a+1)):=he.symm
    _≤M:=h _ ha
lemma jK(H x:aq.{u})
  (u6:Tc x.af.val)(M:aa.{u}):
  aK H x≤M↔
   ∀a<x.af,aK H (ab x a)≤M:=by
 obtain⟨C,_,_,hC⟩:=cm H x
 rw[cd H x C hC,
  nJ C x u6 M]
 apply forall_congr'
 intro a
 apply forall_congr'
 intro ha
 rw[c9 H x C hC (by
  rw[aJ x ha.le])]
lemma qs (H x:aq.{u}):
  (Ud (ax x))≤aK H x:=by
 obtain⟨C,_,_,_,hC⟩:=iA H x
 rw[hC]
 exact o8 C x
lemma kW{H s w:aq.{u}}
  (hw:w∈aj s)
  (mw:H.support⊆IR w∧
    (H.coeff w:aq.{u}).af<Uf AC):
  (aK H w).val+((Ud (ax w+1))).val≤
    (aK H s).val:=by
 have hb:w.af+1≤ s.af:=
  TV (aw hw)
 have IL:=c3 s hb
  (by rw[(ak.mp hw).1];exact(ak.mp hw).2)
 rw[(ak.mp hw).1]at IL
 have CD:=dH H s hb
 rw[IL,cQ mw]at CD
 simpa only[Ul]using Uk.monotone CD
end aq
namespace aq
open Set
lemma pG(H t:aq.{u})
  (u6:Tc t.af.val)(A M:rq.{u})(N4:A≤M)
  (h:∀a<t.af,
    A+(aK H (ab t a)).val≤M):
  A+(aK H t).val≤M:=by
 apply(Rd N4).mp
 have hh:aK H t≤Uf (M-A):=by
  apply(jK H t u6 _).mpr
  intro a ha
  apply Uk.le_iff_le.mp
  rw[Ul]
  exact(Rd N4).mpr (h a ha)
 simpa only[Ul]using Uk.monotone hh
lemma lq
  (H K t:aq.{u})(A B:rq.{u})(N5:A≤B)
  (Lf:∀w∈aj t,
    (H.support⊆IR w∧
      (H.coeff w:aq.{u}).af<Uf AC)→
    ¬(K.support⊆IR w∧
     (K.coeff w:aq.{u}).af<Uf AC)→
    A+(aK H w).val+((Ud (ax w+1))).val≤B):
  A+(aK H t).val≤B+(aK K t).val:=by
 classical
 have Fh:∀a:rq.{u},∀t:aq.{u},t.af=Uf a→
   (∀w∈aj t,
     (H.support⊆IR w∧
       (H.coeff w:aq.{u}).af<Uf AC)→
     ¬(K.support⊆IR w∧
      (K.coeff w:aq.{u}).af<Uf AC)→
     A+(aK H w).val+((Ud (ax w+1))).val≤B)→
   A+(aK H t).val≤B+(aK K t).val:=by
  intro a
  induction a using TL with
  | zero=>
   intro t ht _
   have ht0:t=0:=cK.mp (by simpa only[aa.xA]using ht)
   subst t
   rw[m7,m7]
   exact _root_.add_le_add_left N5 _
  | add_one a ih=>
   intro t ht hr
   let w:=ab t (Uf a)
   have ha:Uf a<t.af:=by
    rw[ht,aa.k0]
    exact Ri _
   have hw:w.af=Uf a:=aJ t ha.le
   have M1:ab t w.af=w:=by rw[hw]
   have M3:=ih w hw (fun z hz↦hr z
    (aA M1 hz))
   have xW:w≠t:=fun he↦ha.ne (hw.symm.trans (H3 af he))
   by_cases hl:w<t
   ·have he:t=aX w:=by
     have hh:=dW t (by
      rw[ht,aa.k0]) hl
     simpa only[←ht,←aa.k0,aZ]using hh
    rw[he,ld,ld,
     Ul,Ul,←GE,←GE]
    exact _root_.add_le_add_left M3 _
   ·have N6:t<w:=QQ (Qg hl) xW.symm
    have he:t=aP w:=by
     have hh:=c3 t (by
      rw[ht,aa.k0]) N6
     simpa only[←ht,←aa.k0,aZ]using hh
    have JE:w∈aj t:=ak.mpr ⟨M1,N6⟩
    by_cases hH:H.support⊆IR w∧
      (H.coeff w:aq.{u}).af<Uf AC
    ·by_cases hK:K.support⊆IR w∧
       (K.coeff w:aq.{u}).af<Uf AC
     ·rw[he,cQ hH,
       cQ hK,Ul,
       Ul,←GE,←GE]
      exact _root_.add_le_add_left M3 _
     ·calc
       A+(aK H t).val=
         A+(aK H w).val+((Ud (ax w+1))).val:=by
        rw[he,cQ hH,Ul,
         GE]
       _≤B:=hr w JE hH hK
       _≤_:=QE
    ·calc
       A+(aK H t).val=A+(aK H w).val:=by
        rw[he,ot hH]
       _≤B+(aK K w).val:=M3
       _≤B+(aK K t).val:=by
        apply(QR B).monotone
        apply Uk.monotone
        have hm:=dH K t
         (show w.af≤t.af by rw[hw];exact ha.le)
        rwa[M1]at hm
  | limit a u6 ih=>
   intro t ht hr
   apply pG H t
    (by simpa only[ht,Ul]using u6)
    A (B+(aK K t).val) (N5.trans QE)
   intro b hb
   have Ag:b.val<a:=by
    simpa only[ht,Ul]using Uk.strictMono hb
   have hp:ab t (ab t b).af=
     ab t b:=by rw[aJ t hb.le]
   exact(ih b.val Ag (ab t b)
    (by rw[aJ t hb.le,Uy])
    (fun w hw↦hr w (aA hp hw))).trans
      ((QR B).monotone (Uk.monotone
        (dH K t hb.le)))
 exact Fh t.af.val t (Uy t.af).symm Lf
end aq
namespace aq
open Set
lemma f1
  (K s:aq.{u})(hK:K.support⊆If s){r t:ℝ}(A3:t<r)
  (hp:ab (r:aq.{u}) (t:aq).af=t)
  {a:aq.{u}}(ha:a∈ao ((Ud s))):
  K+((t:aq)*(Ud s)+a)∈ao (K+(r:aq)*(Ud s)):=by
 have HU:(-K).support⊆If s:=by simpa only[support_neg]using hK
 have Jt:ab ((-r:ℝ):aq.{u})
   (((-t:ℝ):aq.{u})).af=((-t:ℝ):aq.{u}):=by
  simpa only[Uq,bg]using ea hp
 have hh:=b1 (-K) s HU
  (R4.mpr A3) Jt ha
 have hZ:-K+((-r:ℝ):aq.{u})*(Ud s)=-(K+(r:aq)*(Ud s)):=by
  rw[Uq]
  ring
 have hA:-K+(((-t:ℝ):aq.{u})*(Ud s)-a)=
   -(K+((t:aq)*(Ud s)+a)):=by
  rw[Uq]
  ring
 rw[hZ,hA]at hh
 exact c6.mp hh
lemma rW
  (K s:aq.{u})(hK:K.support⊆If s){r:ℝ}(hr:0<r):
  ab (K+(r:aq)*(Ud s)) (K+(Ud s)).af=K+(Ud s):=by
 have hp:ab (r:aq.{u}) (1:aq).af=1:=by
  simpa using eg r hr (0:aq.{u})
 have Hi:ab (r:aq.{u}) (((1:ℝ):aq).af)=
   ((1:ℝ):aq):=by simpa only[Uv]using hp
 simpa using a3 K s hK Hi
lemma u7{A Z p q:aq.{u}}
  (jk:ab Z A.af=A)(hp:p∈aj Z)
  (hq:q∈aj A)(rU:q≤p):p∈aj A:=by
 have MT:=aA jk hq
 have DX:=(ak.mp hp).1
 have A3:=bz (aw hp).le
  (ak.mp MT).2.le (by rwa[DX])
 rw[DX]at A3
 exact ak.mpr
  ⟨b6 (ak.mp hq).1 A3,
    (ak.mp hq).2.trans_le rU⟩
lemma mx
  (K s:aq.{u})(hK:K.support⊆If s){r:ℝ}(hr:0<r)
  (M:aa.{u})(hA:(K+(Ud s)).af≤M)
  (eW:∀t:ℝ,0<t→
    ((t : aq.{u}) ∈ ao (r : aq) ∨
      (t:aq.{u})∈aj (r:aq))→
    ∀a∈ao ((Ud s)),Uf
     ((K+(t:aq)*(Ud s)).af.val+(ax a).val)<M):
  (K+(r:aq)*(Ud s)).af≤M:=by
 let Z:=K+(r:aq)*(Ud s)
 let A:=K+(Ud s)
 have jk:ab Z A.af=A:=rW K s hK hr
 have DY:ab Z K.af=K:=by
  simpa using a3 K s hK
   (r:=r) (s:=(0:ℝ)) (by simp)
 have Lg:K∈ao Z:=an.mpr ⟨DY,
  Rk K (Qq (Uw.mpr hr) (a9 s))⟩
 have Pl:K.af≤A.af:=by
  have hh:ab A K.af=K:=by
   simpa using a3 K s hK
    (r:=(1:ℝ)) (s:=(0:ℝ)) (by simp)
  have hb:=aE A K.af
  rwa[hh]at hb
 apply(cr _ _).mpr
 constructor
 ·intro p hp
  rcases dj hp with⟨q,hq,yX⟩ | ⟨q,hq,yX⟩
  ·have hg:=a0 hK
    (ay hq) r
   rw[Rh (Qu.mpr (an.mp hq).2),Q1]at hg
   have N7:p<K:=by linarith only[hg,yX]
   have JF:=eS DY hp
    (a7 hp N7.le (an.mp Lg).2.le) N7
   exact((ay JF).trans_le Pl).trans_le hA
  ·rcases f0 hr hq with⟨a,ha,DV⟩ |
     ⟨t,ht,A3,a,ha,IM⟩
   ·have hz:=f1 K s hK hr (by simp) ha
    have N8:=f1 K s hK (show(0:ℝ)<1 by norm_num)
     (by simp) ha
    simp only[UE,Uv,Rn,PZ,Qk]at hz N8
    have A7:=a7 hp
     ((PW DV K).trans' yX) (an.mp hz).2.le
    exact(A7.trans_lt (ay N8)).trans_le hA
   ·have M4:=Up.mp (an.mp A3).2
    have hz:=f1 K s hK M4
     (an.mp A3).1 ha
    have A7:=a7 hp
     (yX.trans (PW IM K)) (an.mp hz).2.le
    have FM:=gr
     (fa K s hK t)
     (eI K s hK (RH ht)) ha
    rw[←GE]at hz A7
    rw[←FM,ck]at A7
    exact A7.trans_lt (eW t ht (Lt A3) a ha)
 ·intro p hp
  rcases cn hp with⟨q,hq,rU⟩ | ⟨q,hq,rU⟩
  ·have Pm:q∈aj A:=by
    have hh:ab A K.af=K:=by
     simpa using a3 K s hK
      (r:=(1:ℝ)) (s:=(0:ℝ)) (by simp)
    exact aA hh hq
   have Pn:q≤p:=(Qr
    (Q2 (Uw.mpr hr).le (bm s))).trans rU
   exact(aw (u7 jk hp Pm Pn)).trans_le hA
  ·rcases fT hr hq with⟨b,hb,Lc⟩ |
     ⟨t,ht,A3,a,ha,IM⟩
   ·obtain⟨q0,MZ,M5⟩:=gS K s hK
     (t:=(1:ℝ)) (by norm_num) hb
    have M6:q0∈aj A:=by simpa using MZ
    have M7:q0≤p:=M5.trans ((PW Lc K).trans rU)
    exact(aw (u7 jk hp M6 M7)).trans_le hA
   ·have Fk:=Up.mp (ak.mp A3).2
    have hz:=b1 K s hK Fk
     (ak.mp A3).1 ha
    have A7:=a7 (cx.mpr hp)
     (QN ((PW IM K).trans rU))
     (QN (ak.mp hz).2.le)
    simp only[bg]at A7
    have FM:=oq
     (fa K s hK t)
     (eI K s hK (RH ht)) ha
    rw[←RO]at hz A7
    rw[←FM,ed]at A7
    exact A7.trans_lt (eW t ht (Qa A3) a ha)
lemma cP
  (K s:aq.{u})(hK:K.support⊆If s){r:ℝ}(hr:0<r){n:ℕ}
  (Fl:(r:aq.{u}).af=((n+1:ℕ):aa.{u})):
  (K+(r:aq)*(Ud s)).af=
    Uf ((K+(Ud s)).af.val+((Ud (ax s))).val*(n:rq)):=by
 induction n generalizing r with
 | zero=>
  have M8:(r:aq.{u}).af=1:=by simpa using Fl
  rcases AN.mp M8 with Po | M9
  ·have va:r=1:=Real.jF.{u}.mp (by simpa using Po)
   subst r
   simp
  ·have N9:=Uw.mpr hr
   rw[M9]at N9
   norm_num at N9
 | succ n ih=>
  have ha:((n+1:ℕ):aa.{u})<(r:aq.{u}).af:=by
   rw[Fl]
   exact_mod_cast Nat.lt_succ_self (n+1)
  have Fp:((n+1:ℕ):aa.{u})+1=(r:aq.{u}).af:=by
   rw[Fl]
   simp only[Ql,Qc]
  obtain⟨t,ht⟩:=ef r ((n+1:ℕ):aa.{u})
  have L4:(t:aq.{u}).af=((n+1:ℕ):aa.{u}):=by
   rw[ht,aJ _ ha.le]
  have Cz:0<t:=by
   apply Uw.mp
   rw[ht]
   apply ey _ (Uw.mpr hr)
   simp only[d3]
   exact_mod_cast Nat.zero_lt_succ n
  have Nc:(t:aq.{u})≠(r:aq.{u}):=by
   intro he
   have hh:=H3 af he
   rw[L4]at hh
   exact ha.ne hh
  have pb:(K+(r:aq)*(Ud s)).af=
    Uf ((K+(t:aq)*(Ud s)).af.val+((Ud (ax s))).val):=by
   rcases Sf Nc with A3 | Fk
   ·have rV:=dW (r:aq.{u}) Fp.le
     (by simpa only[←ht]using A3)
    rw[Fp,aZ,←ht]at rV
    rw[←et K s hK (RH Cz) rV,
     ck]
   ·have rV:=c3 (r:aq.{u}) Fp.le
     (by simpa only[←ht]using Fk)
    rw[Fp,aZ,←ht]at rV
    rw[←ga K s hK (RH Cz) rV,
     ed]
  rw[pb,ih Cz L4,Ul]
  simp only[Ql,Qc,QJ,QC,GE]
lemma kt{r:ℝ}(hr:0<r)
  (hf:(r:aq.{u}).af<Uf AC):
  ∃n:ℕ,(r:aq.{u}).af=((n+1:ℕ):aa.{u}):=by
 obtain⟨n,hn⟩:=UC.mp hf
 cases n with
 | zero=>
  have hz:(r:aq.{u})=0:=cK.mp (by simpa using hn)
  have hp:=Uw.mpr hr
  rw[hz]at hp
  exact(RG _ hp).elim
 | succ n=>exact⟨n,hn⟩
lemma lf
  (K x:aq.{u})(hK:K.support⊆If x){r:ℝ}(hr:0<r)
  (hb:(r:aq.{u}).af=Uf AC):
  (K+(r:aq)*(Ud x)).af=Uf
    ((K+(Ud x)).af.val+((Ud (ax x))).val*AC):=by
 have hQ:0<((Ud (ax x))).val:=by
  rw[aa.oy]
  exact Ordinal.opow_pos _ Rf
 apply PV
 ·apply mx K x hK hr _
   (Uf.monotone QE)
  intro s hs JG a ha
  have Nd:(s:aq.{u}).af<Uf AC:=by
   rw[←hb]
   rcases JG with JG | JG
   ·exact ay JG
   ·exact aw JG
  obtain⟨n,GM⟩:=kt hs Nd
  rw[cP K x hK hs GM,Ul]
  have Cy:(ax a).val<((Ud (ax x))).val:=by
   have ht:=b5 ha
   rw[qb]at ht
   exact Uk.strictMono ht
  have ht:=Qb Cy
   ((K+(Ud x)).af.val+((Ud (ax x))).val*(n:rq))
  have he:(K+(Ud x)).af.val+((Ud (ax x))).val*(n:rq)+
    ((Ud (ax x))).val = (K + (Ud x)).af.val +
      ((Ud (ax x))).val*((n:rq)+1):=by rw[QJ,QC,GE]
  rw[he]at ht
  apply(Uf.strictMono ht).trans
  apply Uf.strictMono
  apply Qb
  apply R5 _ hQ
  simpa only[Ql,Qc]using SN (n+1)
 ·apply Uk.le_iff_le.mp
  rw[Ul]
  have Pp:=Qq hQ Rf
  apply(SM Pp.ne').mpr
  intro d hd
  obtain⟨k,hk,Pq⟩:=(Ordinal.lt_mul_iff_of_isSuccLimit TK).mp hd
  obtain⟨n,rfl⟩:=Rq.mp hk
  have Lh:((n+1:ℕ):aa.{u})<(r:aq.{u}).af:=by
   rw[hb]
   exact Uf.strictMono (SN (n+1))
  let y:aq.{u}:=ab (r:aq) ((n+1:ℕ):aa)
  have Ev:y.af=((n+1:ℕ):aa.{u}):=
   aJ _ Lh.le
  obtain⟨s,Fq⟩:=ef r
   (((n+1:ℕ):aa.{u}))
  change(s:aq.{u})=y at Fq
  have GM:(s:aq.{u}).af=((n+1:ℕ):aa.{u}):=by
   rw[Fq,Ev]
  have hs:0<s:=by
   apply Uw.mp
   rw[Fq]
   apply(cB Lh.le (by simp)).mpr
   exact Uw.mpr hr
  have hp:ab (r:aq.{u}) (s:aq).af=(s:aq):=by
   rw[Fq,Ev]
  have HV:=a3 K x hK hp
  have Aj:=aE
   (K+(r:aq)*(Ud x)) (K+(s:aq)*(Ud x)).af
  rw[HV,cP K x hK hs GM]at Aj
  have ht:=Uk.monotone Aj
  exact(Qb Pq _).trans_le (by simpa only[Ul]using ht)
lemma gV
  (K x:aq.{u})(hK:K.support⊆If x){r:ℝ}(hr:0<r):
  (K+(r:aq)*(Ud x)).af=Uf
    ((K + (Ud x)).af.val + ((Ud (ax x))).val *
      ((r:aq.{u}).af.val-1)):=by
 obtain hb | hb:=(bu r).lt_or_eq
 ·obtain⟨n,Oa⟩:=kt hr hb
  rw[cP K x hK hr Oa,Oa,aa.tE]
  have he:(((n+1:ℕ):rq.{u})-1)=(n:rq):=by
   simpa only[Qc,Nat.add_sub_cancel]using
    (Ordinal.natCast_sub (n+1) 1).symm
  rw[he]
 ·rw[lf K x hK hr hb,hb,Ul]
  have he:AC-1=AC:=by
   calc
    _=(1+AC)-1:=by simp
    _=_:=T3 1 _
  rw[he]
end aq
namespace aq
open Set
lemma jf(n:ℕ):
  (((2:ℝ)⁻¹^n:ℝ):aq.{u})=(2:aq)⁻¹^n:=by
 induction n with
 | zero=>simp only[RP,Uv]
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma pH
  {H a b:aq.{u}}(Cf:H.support⊆If a)(B0:H.support⊆If b)
  (he:aj a=aj b){p:aq.{u}}
  (hp:p∈aj (H+(Ud a))):
  ∃q,q∈aj (H+(Ud a))∧q∈aj (H+(Ud b))∧q≤p:=by
 have Li:ab (H+(Ud a)) H.af=H:=by
  apply ba
  simpa only[fN]using Cf
 have Lj:ab (H+(Ud b)) H.af=H:=by
  apply ba
  simpa only[fN]using B0
 have GN:∀q∈aj H,q≤p→
   ∃q,q∈aj (H+(Ud a))∧q∈aj (H+(Ud b))∧q≤p:=by
  intro q hq rU
  exact⟨q,aA Li hq,
   aA Lj hq,rU⟩
 rcases cn hp with⟨q,hq,rU⟩ | ⟨r,hr,GH⟩
 ·exact GN q hq ((Qr (bm a)).trans rU)
 ·obtain ⟨w, hw, n, JE⟩ := bf hr
  have HM:w∈aj b:=he▸hw
  by_cases mw:H.support⊆IR w∧
    (H.coeff w:aq.{u}).af<Uf AC
  ·have hK:(H.al w).support⊆If w:=by
    simp only[cw]
    exact Rc
   obtain⟨Na,Nf⟩:=bI
    (H.al w) w hK mw.2 Rb hw
   obtain⟨Nb,Ng⟩:=bI
    (H.al w) w hK mw.2 Rb HM
   let m:=max n (max Na Nb)
   have f9:=b0 mw.1
   have DV:H+(2:aq)⁻¹^m*(Ud w)∈aj (H+(Ud a)):=by
    simpa only[Uv,PZ,←GE,←f9]using
     Nf m ((QS Na Nb).trans (QT n (max Na Nb)))
   have Fj:H+(2:aq)⁻¹^m*(Ud w)∈aj (H+(Ud b)):=by
    simpa only[Uv,PZ,←GE,←f9]using
     Ng m ((QT Na Nb).trans (QT n (max Na Nb)))
   refine⟨_,DV,Fj, ?_⟩
   have DZ:(2:aq.{u})⁻¹^m≤(2:aq)⁻¹^n:=
    Tt (by positivity) (by norm_num) (QS _ _)
   exact(PW (QD DZ (bm w)) H).trans
    ((PW JE H).trans GH)
  ·have fv:∃q∈aj H,
     q+(Ud a)<H+(((2:ℝ)⁻¹^n:ℝ):aq)*(Ud w):=by
    by_cases Fr:H.support⊆IR w
    ·have hn:¬(H.coeff w:aq.{u}).af<Uf AC:=
          fun hc↦mw ⟨Fr,hc⟩
     have hc:=PV (bu (H.coeff w)) (Qg hn)
     exact c4 Fr
          (ak.mp hw).2 hc (Rv (by norm_num) _)
    ·obtain⟨v,hv,Fm⟩:=SJ.mp Fr
     exact d2 Cf hv
          (QA Fm) hw (Rv (by norm_num) _)
   obtain⟨q,hq,rU⟩:=fv
   rw[jf]at rU
   exact GN q hq ((Qr (bm a)).trans
    (rU.le.trans ((PW JE H).trans GH)))
lemma j9
  {H a b:aq.{u}}(Cf:H.support⊆If a)(B0:H.support⊆If b)
  (he:aj a=aj b):
  aj (H+(Ud a))=aj (H+(Ud b)):=by
 have EJ:∀{a b:aq.{u}},H.support⊆If a→H.support⊆If b→
   aj a=aj b→
   aj (H+(Ud a))⊆aj (H+(Ud b)):=by
  intro a b Cf B0 he p hp
  obtain⟨q,DV,Fj,rU⟩:=pH Cf B0 he hp
  have ht:=bz
   (aw hp).le (ak.mp DV).2.le
   (by simpa only[(ak.mp hp).1]using rU)
  rw[(ak.mp hp).1]at ht
  exact ak.mpr
   ⟨b6 (ak.mp Fj).1 ht,
     (ak.mp Fj).2.trans_le rU⟩
 exact TI (EJ Cf B0 he) (EJ B0 Cf he.symm)
lemma jL
  {H v:aq.{u}}(hH:H.support⊆If v)(n:ℕ):
  (H+((n+1:ℕ):aq)*(Ud v)).af=
    Uf ((H+(Ud v)).af.val+((Ud (ax v))).val*n):=by
 have hh:=cP H v hH
  (r:=((n+1:ℕ):ℝ)) (by positivity)
  (by rw[UG,gJ])
 simpa only[UG]using hh
lemma fH
  {H x v:aq.{u}}(hH:H.support⊆If x)(hv:v∈ao x)(n:ℕ):
  H+(n:aq)*(Ud v)∈ao (H+(Ud x)):=by
 have hn:=cN hv n
 apply an.mpr
 refine⟨?_,Qb (an.mp hn).2 H⟩
 apply bj hH
  (an.mp hn).1 1
 rw[Uv,PZ,
  SW (sub_nonneg.mpr (an.mp hn).2.le)]
 have Ob:0≤(n:aq.{u})*(Ud v):=Q2 (S3 _) (bm v)
 linarith
lemma i2
  {H v p:aq.{u}}(hH:H.support⊆If (aX v))
  (hp:p∈ao (H+(Ud (aX v)))):
  ∃n:ℕ,p≤H+((n+1:ℕ):aq)*(Ud v):=by
 rcases dj hp with⟨q,hq,yX⟩ | ⟨r,hr,GG⟩
 ·have hg:=a0 hH
   (ay hq) 1
  rw[Uv,PZ,
   Rh (Qu.mpr (an.mp hq).2),Q1]at hg
  refine⟨0,yX.trans ?_⟩
  have Pr:=bm v
  norm_num only[Ql,RT,Qk,Qc,PZ]
  linarith
 ·rcases a4 hr with rfl | ⟨u,hu,n,Oc⟩
  ·refine⟨0,GG.trans ?_⟩
   norm_num only[PY,Ql,RT,Qk,Qc,PZ]
   exact Qr (bm v)
  ·rw[cD]at hu
   rcases hu with rfl | hu
   ·refine⟨n,GG.trans ((PW Oc H).trans ?_)⟩
    apply PW
    apply QD _ (bm u)
    exact_mod_cast Nat.le_succ n
   ·have fv:=d9 (n:ℝ) (an.mp hu).2
    rw[UG]at fv
    refine⟨0,GG.trans ((PW (Oc.trans fv.le) H).trans ?_)⟩
    simp only[Qc,Qk,PZ,le_refl]
lemma pI{H v:aq.{u}}
  (hH:H.support⊆If (aX v)):
  aQ (H+(Ud v)) (((Ud (ax v))).val*AC)=
   H+(Ud (aX v)):=by
 have Hn:H.support⊆If v:=fun j hj↦
  QL.mpr ((ff v).trans (QL.mp (hH hj)))
 have hv:v∈ao (aX v):=by
  rw[cD]
  exact Lt rfl
 have hR:aj (H+(Ud (aX v)))=aj (H+(Ud v)):=
  j9 hH Hn (oE v)
 have BP:∀n:ℕ,H+((n+1:ℕ):aq)*(Ud v)∈
   ao (H+(Ud (aX v))):=fun n↦
  fH hH hv (n+1)
 have tP:∀n:ℕ,(H+(Ud v)).af.val+((Ud (ax v))).val*n<
   (H+(Ud (aX v))).af.val:=by
  intro n
  have hh:=ay (BP n)
  rw[jL Hn n]at hh
  exact Uk.lt_iff_lt.mpr hh
 have hQ:0<((Ud (ax v))).val:=by
  simpa only[UY]using Uk.strictMono (aa.a9 _)
 have yQ:(H+(Ud (aX v))).af≤Uf
   ((H+(Ud v)).af.val+((Ud (ax v))).val*AC):=by
  apply(cr _ _).mpr
  constructor
  ·intro p hp
   obtain⟨n,hn⟩:=i2 hH hp
   have A7:=a7 hp hn (an.mp (BP n)).2.le
   rw[jL Hn n]at A7
   apply A7.trans_lt
   apply Uf.strictMono
   exact(QR _).strictMono
    ((Td hQ).strictMono (SN n))
  ·intro p hp
   rw[hR]at hp
   exact(aw hp).trans_le
    (Uk.le_iff_le.mp (by
      rw[Ul]
      exact QE))
 have EK:(H+(Ud v)).af.val+((Ud (ax v))).val*AC≤
   (H+(Ud (aX v))).af.val:=by
  have Lk:(H+(Ud v)).af.val≤(H+(Ud (aX v))).af.val:=by
   simpa only[RT,mul_zero,PY]using(tP 0).le
  apply(Rd Lk).mp
  apply(T5 TK).mpr
  intro a ha
  obtain⟨n,rfl⟩:=Rq.mp ha
  exact(Rd Lk).mpr (tP n).le
 apply(ij _ _ _).mpr
 refine⟨PV yQ ?_,hR⟩
 exact Uk.le_iff_le.mp (by simpa only[Ul]using EK)
lemma kB
  {H a b:aq.{u}}(Cf:H.support⊆If a)(B0:H.support⊆If b)
  (he:ao a=ao b):
  ao (H+(Ud a))=ao (H+(Ud b)):=by
 have HW:∀{a b:aq.{u}},H.support⊆If a→H.support⊆If b→
   ao a=ao b→∀p∈ao (H+(Ud a)),
   ∃q,q∈ao (H+(Ud a))∧q∈ao (H+(Ud b))∧p≤q:=by
  intro a b Cf B0 he p hp
  have qI:∀x:aq.{u},H.support⊆If x→H∈ao (H+(Ud x)):=by
   intro x FN
   apply an.mpr
   refine⟨?_,Rk H (a9 x)⟩
   apply ba
   simpa only[fN]using FN
  have GN:p≤H→
    ∃q,q∈ao (H+(Ud a))∧q∈ao (H+(Ud b))∧p≤q:=
   fun HT↦⟨H,qI a Cf,qI b B0,HT⟩
  rcases dj hp with⟨q,hq,yX⟩ | ⟨r,hr,GG⟩
  ·have hg:=a0 Cf
    (ay hq) 1
   rw[Uv,PZ,
    Rh (Qu.mpr (an.mp hq).2),Q1]at hg
   exact GN (yX.trans (by linarith))
  ·rcases a4 hr with rfl | ⟨v,hv,n,Nh⟩
   ·exact GN (by simpa only[PY]using GG)
   ·exact⟨_,fH Cf hv n,
     fH B0 (he▸hv) n,
     GG.trans (PW Nh H)⟩
 have EJ:∀{a b:aq.{u}},H.support⊆If a→H.support⊆If b→
   ao a=ao b→
   ao (H+(Ud a))⊆ao (H+(Ud b)):=by
  intro a b Cf B0 he p hp
  obtain⟨q,DV,Fj,yX⟩:=HW Cf B0 he p hp
  have ht:=bY
   (ay hp).le
   (by simpa only[(an.mp hp).1]using yX)
   (an.mp DV).2.le
  rw[(an.mp hp).1]at ht
  exact an.mpr
   ⟨b6 (an.mp Fj).1 ht,
     yX.trans_lt (an.mp Fj).2⟩
 exact TI (EJ Cf B0 he) (EJ B0 Cf he.symm)
lemma ka
  {H v:aq.{u}}(hH:H.support⊆If v)(n:ℕ):
  (H+(2:aq)⁻¹^n*(Ud v)).af=
    Uf ((H+(Ud v)).af.val+((Ud (ax v))).val*n):=by
 have Fl:((((2:ℝ)⁻¹^n:ℝ):aq.{u})).af=
   ((n+1:ℕ):aa.{u}):=by
  rw[jf]
  have hb:=l7 n (0:aq.{u})
  simp only[iE,QC,ss,hO,aa.iE,
   aa.Ba,PZ]at hb
  rw[hb,←aa.Bl]
  congr 1
  rw[Ql,Qc]
  exact_mod_cast Nat.add_comm 1 n
 have hh:=cP H v hH
  (r:=(2:ℝ)⁻¹^n) (Rv (by norm_num) _) Fl
 simpa only[jf]using hh
lemma lY
  {H x v:aq.{u}}(hH:H.support⊆If v)(hv:v∈aj x)(n:ℕ):
  H+(2:aq)⁻¹^n*(Ud v)∈aj (H+(Ud x)):=by
 have hn:=fF hv n
 apply ak.mpr
 refine⟨?_,Qb (ak.mp hn).2 H⟩
 apply bj hH
  (ak.mp hn).1 1
 rw[Uv,PZ,
  abs_of_nonpos (sub_nonpos.mpr (ak.mp hn).2.le),Q1]
 have eW:(2:aq.{u})⁻¹^n≤1:=pow_le_one₀ (by positivity) (by norm_num)
 have hh:=QD eW (bm v)
 rw[PZ]at hh
 have LY:=bm x
 linarith
lemma h9
  {H v p:aq.{u}}(hH:H.support⊆If v)
  (hp:p∈aj (H+(Ud (aP v)))):
  ∃n:ℕ,H+(2:aq)⁻¹^n*(Ud v)≤p:=by
 rcases cn hp with⟨q,hq,rU⟩ | ⟨r,hr,GH⟩
 ·have hg:=a0 hH
   (aw hq) 1
  rw[Uv,PZ,
   Q7 (PP.mpr (ak.mp hq).2)]at hg
  refine⟨0,Sk ?_ rU⟩
  simp only[RP,PZ]
  have Pr:=bm (aP v)
  linarith
 ·obtain⟨w,hw,n,JE⟩:=bf hr
  rw[fU]at hw
  rcases hw with rfl | hw
  ·exact⟨n,(PW JE H).trans GH⟩
  ·have fv:=gM (Rv (by norm_num:(0:ℝ)<2⁻¹) n)
    (ak.mp hw).2
   rw[jf]at fv
   refine⟨0,Sk ?_ GH⟩
   simp only[RP,PZ]
   exact PW (fv.le.trans JE) H
lemma jM{H v:aq.{u}}
  (hH:H.support⊆If v):
  ep (H+(Ud v)) (((Ud (ax v))).val*AC)=
   H+(Ud (aP v)):=by
 have Ps:H.support⊆If (aP v):=fun j hj↦
  QL.mpr ((e8 v).trans (QL.mp (hH hj)))
 have hv:v∈aj (aP v):=by
  rw[fU]
  exact Lt rfl
 have hL:ao (H+(Ud (aP v)))=ao (H+(Ud v)):=
  kB Ps hH (k8 v)
 have BP:∀n:ℕ,H+(2:aq)⁻¹^n*(Ud v)∈
   aj (H+(Ud (aP v))):=fun n↦
  lY hH hv n
 have tP:∀n:ℕ,(H+(Ud v)).af.val+((Ud (ax v))).val*n<
   (H+(Ud (aP v))).af.val:=by
  intro n
  have hh:=aw (BP n)
  rw[ka hH n]at hh
  exact Uk.lt_iff_lt.mpr hh
 have hQ:0<((Ud (ax v))).val:=by
  simpa only[UY]using Uk.strictMono (aa.a9 _)
 have yQ:(H+(Ud (aP v))).af≤Uf
   ((H+(Ud v)).af.val+((Ud (ax v))).val*AC):=by
  apply(cr _ _).mpr
  constructor
  ·intro p hp
   rw[hL]at hp
   exact(ay hp).trans_le
    (Uk.le_iff_le.mp (by
      rw[Ul]
      exact QE))
  ·intro p hp
   obtain⟨n,hn⟩:=h9 hH hp
   have A7:=a7 (cx.mpr hp)
    (QN hn) (QN (ak.mp (BP n)).2.le)
   rw[bg,bg,ka hH n]at A7
   apply A7.trans_lt
   apply Uf.strictMono
   exact(QR _).strictMono
    ((Td hQ).strictMono (SN n))
 have EK:(H+(Ud v)).af.val+((Ud (ax v))).val*AC≤
   (H+(Ud (aP v))).af.val:=by
  have Lk:(H+(Ud v)).af.val≤(H+(Ud (aP v))).af.val:=by
   simpa only[RT,mul_zero,PY]using(tP 0).le
  apply(Rd Lk).mp
  apply(T5 TK).mpr
  intro a ha
  obtain⟨n,rfl⟩:=Rq.mp ha
  exact(Rd Lk).mpr (tP n).le
 have hb:(H+(Ud (aP v))).af=Uf
   ((H+(Ud v)).af.val+((Ud (ax v))).val*AC):=by
  exact PV yQ
   (Uk.le_iff_le.mp (by simpa only[Ul]using EK))
 apply neg_injective
 apply fP
 ·rw[bg,bg,ed,hb]
 ·rw[dL,dL,h6,hL]
end aq
namespace aq
open Set
lemma pJ{x p:aq.{u}}
  (hp:p∈ao (aX x)):p≤x:=by
 have A7:=ay hp
 have Od:=(an.mp hp).2
 rw[nC]at A7 Od
 obtain⟨q,hq,yX⟩:=gW Od A7
 obtain rfl:=Qf.mp hq
 exact yX
lemma i7
  {H s w:aq.{u}}(hH:H.support⊆IR w)(hw:w∈aj s)
  {r:ℝ}(Hm:H.coeff w<r)
  (hL:∀z∈ao (r:aq.{u}),z≤(H.coeff w:aq.{u})):
  H.al w+(r:aq.{u})*(Ud w)∈aj (H+(Ud s)):=by
 have hK:(H.al w).support⊆If w:=by
  simp only[cw]
  exact Rc
 obtain⟨q,LZ,L3,hq⟩:=
  gR (H.al w) w hK
  (H.coeff w) Rb hw (PP.mpr Hm)
 have Ll:(q:aq.{u})<(r:aq.{u}):=
  Up.mpr (by linarith)
 have Pt:(H.coeff w:aq.{u})<(q:aq.{u}):=
  Up.mpr LZ
 have hp:ab (q:aq.{u}) (r:aq.{u}).af=
   (r:aq.{u}):=by
  have ht:=bW
   (s:=ao (r:aq.{u})) (t:=aj (r:aq.{u}))
   (H:=aU (r:aq.{u}))
   (x:=(q:aq.{u}))
  apply(by simpa only[aW]using ht)
  ·intro z hz
   exact(hL z hz).trans_lt Pt
  ·intro z hz
   exact Ll.trans (ak.mp hz).2
 have Lm:=a3 (H.al w) w hK hp
 have f9:=b0 hH
 have Hz:H.al w+(q:aq.{u})*(Ud w)∈aj (H+(Ud s)):=by
  simpa only[Uv,PZ,←GE,←f9]using hq
 apply ak.mpr
 refine⟨b6 (ak.mp Hz).1 Lm, ?_⟩
 exact(ak.mp Hz).2.trans
  (Qb (Q3 Ll (a9 w)) _)
lemma q2
  {H w:aq.{u}}
  (hf:(H.coeff w:aq.{u}).af<Uf AC)
  {r:ℝ}(hr:(r:aq.{u})=aX (H.coeff w:aq.{u}))
  (pb:aQ H ((Ud (ax w))).val=
    H.al w+(r:aq)*(Ud w))(n:ℕ):
  ∃r:ℝ,(r:aq.{u}).af<Uf AC∧r≠0∧
   (H.coeff w:aq.{u})∈ao (r:aq.{u})∧
   (∀z∈ao (r:aq.{u}),z≤(H.coeff w:aq.{u}))∧
   (H.al w+(r:aq.{u})*(Ud w)).af=
     Uf (H.af.val+((Ud (ax w))).val*(n+1)):=by
 have hK:(H.al w).support⊆If w:=by
  simp only[cw]
  exact Rc
 induction n with
 | zero=>
  refine⟨r, ?_, ?_, ?_, ?_, ?_⟩
  ·rw[hr,dy]
   obtain⟨m,hm⟩:=UC.mp hf
   rw[hm]
   exact_mod_cast Ut (m+1)
  ·intro he
   have hh:(r:aq.{u})=0:=by rw[he,UE]
   rw[hr]at hh
   have hb:=H3 af hh
   simp only[dy,d3,aa.oP,
    SB,and_false]at hb
  ·rw[hr]
   exact an.mpr ⟨bH _,ff _⟩
  ·intro z hz
   rw[hr]at hz
   exact pJ hz
  ·rw[←pb,ck]
   simp only[RT,Qk,QC]
 | succ n ih=>
  obtain⟨r,Pu,D9,Hm,hL,hb⟩:=ih
  have GO:(aP (r:aq.{u})).af<
    Uf AC:=by
   rw[dF]
   obtain⟨m,hm⟩:=UC.mp Pu
   rw[hm]
   exact_mod_cast Ut (m+1)
  obtain⟨q,hq⟩:=fR.mp GO
  let t:ℝ:=q.toRat
  have ht:(t:aq.{u})=aP (r:aq.{u}):=by
   simpa only[t,Uo]using hq
  have Fs:ao (t:aq.{u})=ao (r:aq.{u}):=by
   rw[ht,←kR,h6]
  refine⟨t,by simpa only[ht]using GO, ?_, ?_, ?_, ?_⟩
  ·intro he
   have hh:(t:aq.{u})=0:=by rw[he,UE]
   rw[ht]at hh
   have Iz:=H3 af hh
   simp only[dF,d3,aa.oP,
    SB,and_false]at Iz
  ·rwa[Fs]
  ·simpa only[Fs]using hL
  ·have pb:=ga
    (H.al w) w hK D9 ht
   rw[←pb,ed,hb,Ul]
   congr 1
   simp only[TB,QJ,
    QC,GE]
lemma gF
  {H s w:aq.{u}}(hH:H.support⊆IR w)(hw:w∈aj s)
  (hf:(H.coeff w:aq.{u}).af<Uf AC)
  {r:ℝ}(hr:(r:aq.{u})=aX (H.coeff w:aq.{u}))
  (pb:aQ H ((Ud (ax w))).val=
    H.al w+(r:aq)*(Ud w))(n:ℕ):
  ∃p∈aj (H+(Ud s)),
   p.af=Uf (H.af.val+((Ud (ax w))).val*(n+1)):=by
 obtain⟨r,_,_,Hm,hL,hb⟩:=q2 hf hr pb n
 have yc:H.coeff w<r:=
  Up.mp (an.mp Hm).2
 exact⟨_,i7 hH hw yc hL,hb⟩
lemma kn
  {H s w:aq.{u}}(hH:H.support⊆IR w)(hw:w∈aj s)
  (hc:H.coeff w≠0)
  (hf:(H.coeff w:aq.{u}).af<Uf AC)(n:ℕ):
  ∃p∈aj (H+(Ud s)),
   p.af=Uf (H.af.val+((Ud (ax w))).val*(n+1)):=by
 have hK:(H.al w).support⊆If w:=by
  simp only[cw]
  exact Rc
 obtain⟨q,_,hq,pb⟩:=il
  (H.al w) w hK hc hf
 have hr:((q.toRat:ℝ):aq.{u})=aX (H.coeff w:aq.{u}):=by
  simpa only[Uo]using hq
 have f9:=b0 hH
 rw[←f9]at pb
 apply gF hH hw hf hr
 simpa only[Uo]using pb
lemma jE
  {H s w:aq.{u}}(hH:H.support⊆IR w)(hw:w∈aj s)
  (hc:H.coeff w≠0)
  (hf:(H.coeff w:aq.{u}).af<Uf AC):
  H.af.val+((Ud (ax w))).val*AC≤(H+(Ud s)).af.val:=by
 have tP:∀n:ℕ,H.af.val+((Ud (ax w))).val*(n+1)<
   (H+(Ud s)).af.val:=by
  intro n
  obtain⟨p,hp,hb⟩:=kn hH hw hc hf n
  have hh:=aw hp
  rw[hb]at hh
  exact Uk.lt_iff_lt.mpr hh
 have Ln:H.af.val≤(H+(Ud s)).af.val:=
  (QE).trans (tP 0).le
 apply(Rd Ln).mp
 apply(T5 TK).mpr
 intro a ha
 obtain⟨n,rfl⟩:=Rq.mp ha
 apply(Rd Ln).mpr
 apply Sk ?_ (tP n).le
 gcongr
 exact_mod_cast Nat.le_succ n
end aq
namespace aq
open Set
lemma kX
  {H s:aq.{u}}(hH:H.support⊆If s)
  (HX:∀w∈aj s,∀ε:ℝ,0<ε→
    ∃q∈aj H,q+(Ud s)<H+(ε:aq)*(Ud w)):
  aj (H+(Ud s))=aj H:=by
 have jk:ab (H+(Ud s)) H.af=H:=by
  apply ba
  simpa only[fN]using hH
 apply TI
 ·intro p hp
  have hq:∃q∈aj H,q≤p:=by
   rcases cn hp with⟨q,hq,rU⟩ | ⟨a,ha,GC⟩
   ·exact⟨q,hq,(Qr (bm s)).trans rU⟩
   ·obtain⟨w,hw,n,Ki⟩:=bf ha
    let ε:ℝ:=(2:ℝ)⁻¹^n
    have Ai:0<ε:=Rv (by norm_num) _
    obtain⟨q,hq,fv⟩:=HX w hw ε Ai
    have BO:(ε:aq.{u})=(2:aq)⁻¹^n:=by
     dsimp only[ε]
     clear Ki Ai fv ε
     induction n with
     | zero=>simp only[RP,Uv]
     | succ n ih=>
      rw[Qi,Uu,ih,UH]
      norm_num only[UV]
      rw[Qi]
    rw[BO]at fv
    refine⟨q,hq, ?_⟩
    exact(Qr (bm s)).trans
     (fv.le.trans ((PW Ki H).trans GC))
  obtain⟨q,hq,rU⟩:=hq
  have Hz:=aA jk hq
  have hb:=a7 (cx.mpr hp)
   (QN rU) (QN (ak.mp Hz).2.le)
  rw[bg,bg]at hb
  exact eN jk hp
   (hb.trans (aw hq).le)
   ((Rk H (a9 s)).trans (ak.mp hp).2)
 ·exact aA jk
lemma lg
  {H s:aq.{u}}(hH:H.support⊆If s)
  (HX:∀w∈aj s,∀ε:ℝ,0<ε→
    ∃q∈aj H,q+(Ud s)<H+(ε:aq)*(Ud w)):
  aQ H ((Ud (ax s))).val=H+(Ud s):=by
 have wB:∀b∈aj ((Ud s)),∃p∈aj H,p≤H+b:=by
  intro b hb
  obtain⟨w,hw,n,HM⟩:=bf hb
  have BO:∀n:ℕ,(((2:ℝ)⁻¹^n:ℝ):aq.{u})=
    (2:aq)⁻¹^n:=by
   intro n
   induction n with
   | zero=>simp only[RP,Uv]
   | succ n ih=>
    rw[Qi,Uu,ih,UH]
    norm_num only[UV]
    rw[Qi]
  obtain⟨q,hq,fv⟩:=HX w hw ((2:ℝ)⁻¹^n) (Rv (by norm_num) _)
  rw[BO]at fv
  exact⟨q,hq,(Qr (bm s)).trans
   (fv.le.trans (PW HM H))⟩
 have hR:∀z∈ao (aX ((Ud s))),
   aj (H+z)=aj H:=by
  intro z hz
  rw[cD]at hz
  rcases hz with rfl | hz
  ·exact kX hH HX
  ·exact fk (a9 s) hz
    (g1
      (show H.support⊆IR s from fun v hv↦Rm.mpr (QL.mp (hH hv)).le)
      hz) wB
 have hP:∀z∈ao (aX ((Ud s))),
   ab (H+(Ud s)) (H+z).af=H+z:=by
  intro z hz
  rw[cD]at hz
  rcases hz with rfl | hz
  ·exact aZ _
  ·apply bj hH
    (an.mp hz).1 1
   have Hh:=bh (a9 s) hz
   rw[Uv,PZ,
    SW (sub_nonneg.mpr (an.mp hz).2.le)]
   linarith
 have hB:∀z∈ao (aX ((Ud s))),H+z≤H+(Ud s):=by
  intro z hz
  rw[cD]at hz
  rcases hz with rfl | hz
  ·exact L2
  ·exact PW (an.mp hz).2.le H
 have hG:∀z∈ao (aX ((Ud s))),∀p∈ao H,p+z≤H:=by
  intro z hz p hp
  have Pv:z≤(Ud s):=by
   rw[cD]at hz
   exact hz.elim (fun h↦h.le) (fun h↦(an.mp h).2.le)
  have hg:=a0 hH
   (ay hp) 1
  rw[Uv,PZ,
   Rh (Qu.mpr (an.mp hp).2),Q1]at hg
  linarith
 have A4:(Ud s)∈ao (aX ((Ud s))):=by
  rw[cD]
  exact Lt rfl
 have hb:=dQ
  ((a9 s).trans (ff _)) hR hP hB hG A4
 rw[qb]at hb
 exact(ij _ _ _).mpr ⟨hb,hR _ A4⟩
lemma fm
  {H s:aq.{u}}(hH:H.support⊆If s)
  (zI:∀w∈aj s,¬(H.support⊆IR w∧
    (H.coeff w:aq.{u}).af<Uf AC)):
  aQ H ((Ud (ax s))).val=H+(Ud s):=by
 apply lg hH
 intro w hw ε Ai
 by_cases Fr:H.support⊆IR w
 ·have Ni:¬(H.coeff w:aq.{u}).af<Uf AC:=
   fun hc↦zI w hw ⟨Fr,hc⟩
  have hc:=PV (bu (H.coeff w)) (Qg Ni)
  exact c4 Fr
   (ak.mp hw).2 hc Ai
 ·obtain⟨v,hv,Fm⟩:=SJ.mp Fr
  exact d2 hH hv (QA Fm) hw Ai
end aq
namespace aq
open Set
lemma jg{x y:aq.{u}}
  (h:∀p∈ao x,∃q,q∈ao x∧q∈ao y∧p≤q):
  ao x⊆ao y:=by
 intro p hp
 obtain⟨q,Pw,Oe,yX⟩:=h p hp
 have ht:=bY
  (ay hp).le
  (by simpa only[(an.mp hp).1]using yX)
  (an.mp Pw).2.le
 rw[(an.mp hp).1]at ht
 exact an.mpr
  ⟨b6 (an.mp Oe).1 ht,
    yX.trans_lt (an.mp Oe).2⟩
lemma nK
  {H w:aq.{u}}(hH:H.support⊆IR w){r:ℝ}
  (hr:(r:aq.{u})=aX (H.coeff w:aq.{u})):
  ao (H+(Ud (aP w)))=
   ao (H.al w+(r:aq)*(Ud w)):=by
 let P:=H.al w+(r:aq)*(Ud w)
 have hK:(H.al w).support⊆If w:=by
  simp only[cw]
  exact Rc
 have f9:=b0 hH
 have FN:H.support⊆If (aP w):=fun v hv↦
  QL.mpr ((e8 w).trans_le (Rm.mp (hH hv)))
 have Of:H∈ao P:=by
  apply an.mpr
  refine⟨?_, ?_⟩
  ·have ht:=a3 (H.al w) w hK
    (show ab (r:aq) (H.coeff w:aq).af=
      (H.coeff w:aq) by rw[hr];exact bH _)
   simpa only[←f9]using ht
  ·have yc:(H.coeff w:aq.{u})<(r:aq):=by rw[hr];exact ff _
   dsimp only[P]
   linarith only[Q3 yc (a9 w),f9]
 have Og:H∈ao (H+(Ud (aP w))):=by
  apply an.mpr
  refine⟨?_,Rk _ (a9 _)⟩
  apply ba
  simpa only[fN]using FN
 have Bc:∀v∈ao w,∀n:ℕ,
   H+(n:aq)*(Ud v)∈ao (H+(Ud (aP w)))∧
   H+(n:aq)*(Ud v)∈ao P:=by
  intro v hv n
  have Js:v∈ao (aP w):=by rwa[k8]
  have hn:=cN Js n
  constructor
  ·apply an.mpr
   refine⟨?_,Qb (an.mp hn).2 H⟩
   apply bj FN
    (an.mp hn).1 1
   rw[Uv,PZ,
    SW (sub_nonneg.mpr (an.mp hn).2.le)]
   have Ob:0≤(n:aq.{u})*(Ud v):=
    Q2 (S3 _) (bm v)
   linarith
  ·have ht:=dS
    (H.al w) w hK hr (cN hv n)
   simpa only[←GE,←f9]using ht
 have Lo:∀p∈ao (H+(Ud (aP w))),
   p≤H∨∃v∈ao w,∃n:ℕ,p≤H+(n:aq)*(Ud v):=by
  intro p hp
  rcases dj hp with⟨q,hq,yX⟩ | ⟨a,ha,Cy⟩
  ·have hg:=a0 FN
    (ay hq) 1
   rw[Uv,PZ,
    Rh (Qu.mpr (an.mp hq).2),Q1]at hg
   exact Lt (yX.trans (by linarith))
  ·rcases a4 ha with rfl | ⟨v,hv,n,Kj⟩
   ·exact Lt (by simpa only[PY]using Cy)
   ·rw[k8]at hv
    exact Qa ⟨v,hv,n,Cy.trans (PW Kj H)⟩
 have Lq:∀p∈ao P,
   p≤H∨∃v∈ao w,∃n:ℕ,p≤H+(n:aq)*(Ud v):=by
  intro p hp
  have ht:=fM (H.al w) w hK hr hp
  simpa only[←GE,←f9]using ht
 apply TI
 ·apply jg
  intro p hp
  rcases Lo p hp with h | ⟨v,hv,n,hn⟩
  ·exact⟨H,Og,Of,h⟩
  ·exact⟨_,(Bc v hv n).1,(Bc v hv n).2,hn⟩
 ·apply jg
  intro p hp
  rcases Lq p hp with h | ⟨v,hv,n,hn⟩
  ·exact⟨H,Of,Og,h⟩
  ·exact⟨_,(Bc v hv n).2,(Bc v hv n).1,hn⟩
lemma i3
  {K w:aq.{u}}(hK:K.support⊆If w){a q:ℝ}(ha:0<a)(hq:0<q)
  (Nj:(q:aq.{u}).af<Uf AC):
  (K+(q:aq)*(Ud w)).af.val<
    (K+(a:aq)*(Ud w)).af.val+
      ((Ud (ax w))).val*AC:=by
 have Lc:=gV K w hK hq
 have Ag:=gV K w hK ha
 have Iy:(K+(Ud w)).af.val≤(K+(a:aq)*(Ud w)).af.val:=by
  rw[Ag,Ul]
  exact QE
 have AD:(q:aq.{u}).af.val-1<AC:=
  (T6 _ _).trans_lt (Uk.lt_iff_lt.mpr Nj)
 have hQ:0<((Ud (ax w))).val:=by
  simpa only[UY]using Uk.strictMono (aa.a9 _)
 rw[Lc,Ul]
 apply Sl ((QR _).strictMono
  ((Td hQ).strictMono AD))
 gcongr
lemma nL
  {K w:aq.{u}}(hK:K.support⊆If w){a q:ℝ}(ha:a<0)(hq:q<0)
  (Nj:(q:aq.{u}).af<Uf AC):
  (K+(q:aq)*(Ud w)).af.val<
    (K+(a:aq)*(Ud w)).af.val+
      ((Ud (ax w))).val*AC:=by
 have HU:(-K).support⊆If w:=by simpa only[support_neg]using hK
 have MX:((-q:ℝ):aq.{u}).af<Uf AC:=by
  simpa only[Uq,bg]using Nj
 have hh:=i3 HU (neg_pos.mpr ha) (neg_pos.mpr hq) MX
 have GD (r:ℝ):-K+((-r:ℝ):aq.{u})*(Ud w)=
   -(K+(r:aq)*(Ud w)):=by rw[Uq];ring
 simpa only[GD,bg]using hh
lemma pw(n:ℕ):
  (((2:ℝ)⁻¹^n:ℝ):aq.{u})=(2:aq)⁻¹^n:=by
 induction n with
 | zero=>simp only[RP,Uv]
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma jN(n:ℕ):
  ((((2:ℝ)⁻¹^n:ℝ):aq.{u})).af<Uf AC:=by
 rw[pw]
 have hb:=l7 n (0:aq.{u})
 simp only[iE,QC,ss,hO,aa.iE,
  aa.Ba,PZ]at hb
 rw[hb]
 have he:1+(n:rq.{u})=((n+1:ℕ):rq):=by
  rw[Ql,Qc]
  exact_mod_cast Nat.add_comm 1 n
 rw[he,aa.Bl]
 exact_mod_cast Ut (n+1)
lemma m8{a q:ℝ}
  (ha:(a:aq.{u}).af<Uf AC)
  (hq:(q:aq.{u}).af<Uf AC):
  ((a+q:ℝ):aq.{u}).af<Uf AC:=by
 rw[U7]
 apply(rM _ _).trans_lt
 obtain⟨m,hm⟩:=UC.mp ha
 obtain⟨n,hn⟩:=UC.mp hq
 rw[hm,hn,←Ql]
 exact_mod_cast Ut (m+n)
lemma q3{H w:aq.{u}}
  (hH:H.support⊆IR w)(hc:H.coeff w≠0)
  (hf:(H.coeff w:aq.{u}).af<Uf AC):
  ep (aQ H ((Ud (ax w))).val)
   (((Ud (ax w))).val*AC)=H+(Ud (aP w)):=by
 have hK:(H.al w).support⊆If w:=by
  simp only[cw]
  exact Rc
 have f9:=b0 hH
 obtain⟨q,_,hq,pb⟩:=il
  (H.al w) w hK hc hf
 have hr:((q.toRat:ℝ):aq.{u})=aX (H.coeff w:aq.{u}):=by
  simpa only[Uo]using hq
 rw[←f9]at pb
 have hL:=nK hH hr
 have Oh:ao (H+(Ud (aP w)))=
   ao (aQ H ((Ud (ax w))).val):=by
  simpa only[Uo,←pb]using hL
 have hw:w∈aj (aP w):=by
  rw[fU]
  exact Lt rfl
 obtain⟨N,hN,wB,_⟩:=j7
  (H.al w) w hK hf
 let P:ℕ→aq.{u}:=fun n↦H+(2:aq)⁻¹^n*(Ud w)
 have hP (n:ℕ):P n=H.al w+
   (((H.coeff w+(2:ℝ)⁻¹^n:ℝ):aq.{u})*(Ud w)):=by
  rw[U7,pw,Qo,←GE,←f9]
 have HY:∀n:ℕ,N≤n→P n∈aj (H+(Ud (aP w))):=by
  intro n hn
  simpa only[P,←GE,←f9]using hN n hn
 have GQ:∀p∈aj (H+(Ud (aP w))),
   ∃n:ℕ,N≤n∧P n≤p:=by
  simpa only[P,←GE,←f9]using wB
 have Aj:∃M:ℕ,∀n:ℕ,M≤n→
   (P n).af.val<H.af.val+((Ud (ax w))).val*AC:=by
  rcases Sf hc with ha | ha
  ·obtain⟨M,hM⟩:=SD (neg_pos.mpr ha)
    (show(2:ℝ)⁻¹<1 by norm_num)
   refine⟨M, ?_⟩
   intro n hn
   have DZ:(2:ℝ)⁻¹^n≤(2:ℝ)⁻¹^M:=
    Tt (by positivity) (by norm_num) hn
   have EG:H.coeff w+(2:ℝ)⁻¹^n<0:=by linarith
   have hh:=nL hK ha EG
    (m8 hf (jN n))
   simpa only[←f9,←hP]using hh
  ·refine⟨0, ?_⟩
   intro n _
   have tq:0<H.coeff w+(2:ℝ)⁻¹^n:=by positivity
   have hh:=i3 hK ha tq
    (m8 hf (jN n))
   simpa only[←f9,←hP]using hh
 obtain⟨M,hM⟩:=Aj
 have hQ:0<((Ud (ax w))).val:=by
  simpa only[UY]using Uk.strictMono (aa.a9 _)
 have yQ:(H+(Ud (aP w))).af≤
   Uf (H.af.val+((Ud (ax w))).val*AC):=by
  apply(cr _ _).mpr
  constructor
  ·intro p hp
   rw[Oh]at hp
   apply(ay hp).trans_le
   rw[ck]
   apply Uf.monotone
   apply(QR _).monotone
   simpa only[QC]using
    (Td hQ).monotone
      (show(1:rq.{u})≤AC by
        simpa only[Qc]using(SN 1).le)
  ·intro p hp
   obtain⟨n,hn,Px⟩:=GQ p hp
   let m:=max n M
   have Py:N≤ m:=hn.trans (QS _ _)
   have DZ:(2:aq.{u})⁻¹^m≤(2:aq)⁻¹^n:=
    Tt (by positivity) (by norm_num) (QS _ _)
   have L0:P m≤p:=
    (PW (QD DZ (bm w)) H).trans Px
   have A7:=a7 (cx.mpr hp)
    (QN L0) (QN (ak.mp (HY m Py)).2.le)
   rw[bg,bg]at A7
   exact A7.trans_lt (Uk.lt_iff_lt.mp (hM m (QT _ _)))
 have Jn:=jE hH hw hc hf
 have hb:(H+(Ud (aP w))).af=
   Uf (H.af.val+((Ud (ax w))).val*AC):=
  PV yQ (Uk.le_iff_le.mp
   (by simpa only[Ul]using Jn))
 apply neg_injective
 apply fP
 ·rw [bg, bg, ed, ck,
   Ul,hb]
  congr 1
  rw[GE]
  congr 1
  calc
   ((Ud (ax w))).val+((Ud (ax w))).val*AC=
      ((Ud (ax w))).val*(1+AC):=by rw[QJ,QC]
   _=_:=by rw[TM]
 ·rw[dL,dL,h6,Oh]
lemma ou{H w:aq.{u}}
  (hH:H.support⊆IR w)
  (hf:(H.coeff w:aq.{u}).af<Uf AC)
  (xt:∀v∈aj w,¬(H.support⊆IR v∧
    (H.coeff v:aq.{u}).af<Uf AC)):
  ep (aQ H ((Ud (ax w))).val)
   (((Ud (ax w))).val*AC)=H+(Ud (aP w)):=by
 by_cases hc:H.coeff w=0
 ·have Ft:H.support⊆If w:=by
   intro v hv
   apply QL.mpr
   apply QQ (Rm.mp (hH hv))
   intro he
   exact cv.mp hv (he▸hc)
  rw[fm Ft xt]
  exact jM Ft
 ·exact q3 hH hc hf
end aq
namespace aq
open Set
lemma i4{H a b:aq.{u}}
  (Cf:H.support⊆If a)(B0:H.support⊆If b)
  (hp:ab a b.af=b):
  ab (H+(Ud a)) (H+(Ud b)).af=H+(Ud b):=by
 have GR:=hX a b.af
 rw[hp]at GR
 have C6:H.support⊆If (max a b):=fun j hj↦
  QL.mpr (max_lt (QL.mp (Cf hj)) (QL.mp (B0 hj)))
 apply bj C6 GR 1
 rw[Uv,PZ,abs_sub_le_iff]
 have ha:=g6.mpr (QS a b)
 have hb:=g6.mpr (QT a b)
 have Df:=bm a
 have Kk:=bm b
 constructor<;>linarith
lemma u8(n:ℕ):
  (((2:ℝ)⁻¹^n:ℝ):aq.{u})=(2:aq)⁻¹^n:=by
 induction n with
 | zero=>simp only[RP,Uv]
 | succ n ih=>
  rw[Qi,Uu,ih,UH]
  norm_num only[UV]
  rw[Qi]
lemma my
  {H a b w:aq.{u}}(Cf:H.support⊆If a)(B0:H.support⊆If b)
  (Ki:w∈aj a)(HM:w∈aj b)(n:ℕ):
  ∃q,q∈aj (H+(Ud a))∧q∈aj (H+(Ud b))∧
   q≤H+(2:aq)⁻¹^n*(Ud w):=by
 by_cases mw:H.support⊆IR w∧
   (H.coeff w:aq.{u}).af<Uf AC
 ·have hK:(H.al w).support⊆If w:=by
   simp only[cw]
   exact Rc
  obtain⟨Na,Nf⟩:=bI
   (H.al w) w hK mw.2 Rb Ki
  obtain⟨Nb,Ng⟩:=bI
   (H.al w) w hK mw.2 Rb HM
  let m:=max n (max Na Nb)
  have f9:=b0 mw.1
  have DV:H+(2:aq)⁻¹^m*(Ud w)∈aj (H+(Ud a)):=by
   simpa only[Uv,PZ,←GE,←f9]using
    Nf m ((QS Na Nb).trans (QT n (max Na Nb)))
  have Fj:H+(2:aq)⁻¹^m*(Ud w)∈aj (H+(Ud b)):=by
   simpa only[Uv,PZ,←GE,←f9]using
    Ng m ((QT Na Nb).trans (QT n (max Na Nb)))
  refine⟨_,DV,Fj, ?_⟩
  have DZ:(2:aq.{u})⁻¹^m≤(2:aq)⁻¹^n:=
   Tt (by positivity) (by norm_num) (QS _ _)
  exact PW (QD DZ (bm w)) H
 ·have fv:∃q∈aj H,
    q+(Ud a)<H+(((2:ℝ)⁻¹^n:ℝ):aq)*(Ud w):=by
   by_cases Fr:H.support⊆IR w
   ·have hn:¬(H.coeff w:aq.{u}).af<Uf AC:=
     fun hc↦mw ⟨Fr,hc⟩
    have hc:=PV (bu (H.coeff w)) (Qg hn)
    exact c4 Fr
     (ak.mp Ki).2 hc (Rv (by norm_num) _)
   ·obtain⟨v,hv,Fm⟩:=SJ.mp Fr
    exact d2 Cf hv
     (QA Fm) Ki (Rv (by norm_num) _)
  obtain⟨q,hq,rU⟩:=fv
  rw[u8]at rU
  have jk (x:aq.{u}) (FN:H.support⊆If x):
    ab (H+(Ud x)) H.af=H:=by
   apply ba
   simpa only[fN]using FN
  exact⟨q,aA (jk a Cf) hq,
   aA (jk b B0) hq,
   (Qr (bm a)).trans rU.le⟩
lemma lu
  {I:Type v}[RZ I]{H s:aq.{u}}(t:I→aq.{u})
  (hH:H.support⊆If s)(Kl:∀i,H.support⊆If (t i))
  (ht:∀i,ab s (t i).af=t i)
  (wB:∀a<s.af,∃i,a<(t i).af)(M:aa.{u}):
  (H+(Ud s)).af≤M↔∀i,(H+(Ud (t i))).af≤M:=by
 have qI (x:aq.{u}) (FN:H.support⊆If x):
   H∈ao (H+(Ud x)):=by
  apply an.mpr
  refine⟨?_,Rk H (a9 x)⟩
  apply ba
  simpa only[fN]using FN
 have GS (x:aq.{u}) (FN:H.support⊆If x):
   aj H⊆aj (H+(Ud x)):=by
  exact aA (an.mp (qI x FN)).1
 have Lr (x:aq.{u}) (FN:H.support⊆If x)
   {v:aq.{u}} (hv:v∈ao x) (n:ℕ):
   H+(n:aq)*(Ud v)∈ao (H+(Ud x)):=by
  have hn:=cN hv n
  apply an.mpr
  refine⟨?_,Qb (an.mp hn).2 H⟩
  apply bj FN
   (an.mp hn).1 1
  rw[Uv,PZ,
   SW (sub_nonneg.mpr (an.mp hn).2.le)]
  have Ob:=Q2 (S3 n:(0:aq.{u})≤n) (bm v)
  linarith
 have Oi (i:I):(t i).af≤ s.af:=by
  have hh:=aE s (t i).af
  rwa[ht i]at hh
 constructor
 ·intro hm i
  have hp:=i4 hH (Kl i) (ht i)
  have hb:=aE (H+(Ud s)) (H+(Ud (t i))).af
  rw[hp]at hb
  exact hb.trans hm
 ·intro hm
  apply(cr _ _).mpr
  constructor
  ·intro p hp
   rcases dj hp with⟨q,hq,yX⟩ | ⟨r,hr,GG⟩
   ·have hg:=a0 hH
     (ay hq) 1
    rw[Uv,PZ,
     Rh (Qu.mpr (an.mp hq).2),Q1]at hg
    have HT:p≤H:=yX.trans (by linarith)
    have hb:=a7 hp HT (an.mp (qI s hH)).2.le
    let i:I:=Rs Q5
    exact hb.trans_lt ((ay (qI (t i) (Kl i))).trans_le (hm i))
   ·rcases a4 hr with rfl | ⟨v,hv,n,Nh⟩
    ·have HT:p≤H:=by simpa only[PY]using GG
     have hb:=a7 hp HT (an.mp (qI s hH)).2.le
     let i:I:=Rs Q5
     exact hb.trans_lt
      ((ay (qI (t i) (Kl i))).trans_le (hm i))
    ·obtain⟨i,Lu⟩:=wB v.af (ay hv)
     have JH:v∈ao (t i):=by
      apply eS (ht i) hv Lu.le
      have hh:=(cB (Oi i) Lu).mpr (an.mp hv).2
      simpa only[ht i]using hh
     have Aj:=a7 hp
      (GG.trans (PW Nh H)) (an.mp (Lr s hH hv n)).2.le
     exact Aj.trans_lt ((ay
      (Lr (t i) (Kl i) JH n)).trans_le (hm i))
  ·intro p hp
   rcases cn hp with⟨q,hq,rU⟩ | ⟨r,hr,GH⟩
   ·have Nk:q≤p:=(Qr (bm s)).trans rU
    have hb:=a7 (cx.mpr hp)
     (QN Nk) (QN (ak.mp (GS s hH hq)).2.le)
    rw[bg,bg]at hb
    let i:I:=Rs Q5
    exact hb.trans_lt
     ((aw (GS (t i) (Kl i) hq)).trans_le (hm i))
   ·obtain⟨v,hv,n,Pz⟩:=bf hr
    obtain⟨i,Lu⟩:=wB v.af (aw hv)
    have JH:v∈aj (t i):=by
     apply eN (ht i) hv Lu.le
     have hh:=(du (Oi i) Lu).mpr (ak.mp hv).2
     simpa only[ht i]using hh
    obtain⟨q,PA,PC,PE⟩:=my hH (Kl i) hv JH n
    have rU:q≤p:=PE.trans ((PW Pz H).trans GH)
    have hb:=a7 (cx.mpr hp)
     (QN rU) (QN (ak.mp PA).2.le)
    rw[bg,bg]at hb
    exact hb.trans_lt ((aw PC).trans_le (hm i))
lemma lZ
  {H x:aq.{u}}{a xZ:aa.{u}}(ha:a≤x.af)(CE:xZ<a)
  (u6:Tc a.val)
  (hH:∀b:aa.{u},xZ≤b→b≤a→
    H.support⊆If (ab x b))(M:aa.{u}):
  (H+(Ud (ab x a))).af≤M↔
    ∀b:aa.{u},xZ≤b→b<a→
     (H+(Ud (ab x b))).af≤M:=by
 let I:={b:aa.{u}//xZ≤b∧b<a}
 let t:I→aq.{u}:=fun b↦ab x b.1
 have:RZ I:=⟨⟨xZ,L2,CE⟩⟩
 have ht:∀b:I,ab (ab x a) (t b).af=t b:=by
  intro b
  have Ag:b.1≤a:=b.2.2.le
  have hb:=aJ x (Ag.trans ha)
  dsimp only[t]
  rw[hb]
  exact aR x Ag ha
 have wB:∀c<(ab x a).af,∃b:I,c<(t b).af:=by
  intro c hc
  rw[aJ x ha]at hc
  have C6:max xZ.val c.val<a.val:=
   max_lt (Uk.strictMono CE) (Uk.strictMono hc)
  obtain⟨d,KT,Oj⟩:=u6.lt_iff_exists_lt.mp C6
  have Nl:xZ≤Uf d:=by
   apply Uk.le_iff_le.mp
   simpa only[Ul]using(QS _ _).trans Oj.le
  have IA:c<Uf d:=by
   apply Uk.lt_iff_lt.mp
   simpa only[Ul]using(QT _ _).trans_lt Oj
  have Lv:Uf d<a:=by
   apply Uk.lt_iff_lt.mp
   simpa only[Ul]using KT
  refine⟨⟨Uf d,Nl,Lv⟩, ?_⟩
  dsimp only[t]
  rwa[aJ x (Lv.le.trans ha)]
 have hh:=lu t (hH a CE.le L2)
  (fun b↦hH b.1 b.2.1 b.2.2.le) ht wB M
 constructor
 ·intro hm b Kk Ag
  exact hh.mp hm ⟨b,Kk,Ag⟩
 ·intro hm
  exact hh.mpr (fun b↦hm b.1 b.2.1 b.2.2)
end aq
namespace aq
open Set
lemma vR(x:aq.{u}):
  ((Ud (ax x+1))).val=((Ud (ax x))).val*AC:=by
 rw[aa.oy,aa.pj,Ordinal.opow_add,Ordinal.opow_one]
 rfl
lemma zJ(x:aq.{u}):
  ((Ud (ax x))).val + ((Ud (ax x))).val * AC =
    ((Ud (ax x))).val*AC:=by
 calc
  _=((Ud (ax x))).val*(1+AC):=by rw[QJ,QC]
  _=_:=by rw[TM]
lemma gX
  {H x:aq.{u}}(hH:H.support⊆If x)
  (zI:∀w∈aj x,¬(H.support⊆IR w∧
    (H.coeff w:aq.{u}).af<Uf AC)):
  (H+(Ud x)).af=Uf (H.af.val+(aK H x).val):=by
 rw[d7 H x zI,
  ←fm hH zI,ck]
lemma pK
  {H w:aq.{u}}(hH:H.support⊆IR w)
  (hf:(H.coeff w:aq.{u}).af<Uf AC)
  (xt:∀v∈aj w,¬(H.support⊆IR v∧
    (H.coeff v:aq.{u}).af<Uf AC)):
  (H+(Ud (aP w))).af=
    Uf (H.af.val+(aK H (aP w)).val):=by
 have CD:aK H (aP w)=
   Uf (((Ud (ax w))).val*AC):=by
  rw[cQ ⟨hH,hf⟩,
   d7 H w xt,vR,zJ]
 rw[←ou hH hf xt,ed,
  ck,Ul,CD,Ul,
  GE,zJ]
lemma rX
  {H w:aq.{u}}(hH:H.support⊆If (aX w))
  (ih:(H+(Ud w)).af=Uf (H.af.val+(aK H w).val)):
  (H+(Ud (aX w))).af=
    Uf (H.af.val+(aK H (aX w)).val):=by
 rw[←pI hH,ck,ih,Ul,
  ld,Ul,vR,GE]
lemma rF
  {H w:aq.{u}}(hH:H.support⊆If w)
  (ih:(H+(Ud w)).af=Uf (H.af.val+(aK H w).val)):
  (H+(Ud (aP w))).af=
    Uf (H.af.val+(aK H (aP w)).val):=by
 have mw:H.support⊆IR w∧
   (H.coeff w:aq.{u}).af<Uf AC:=by
  refine⟨fun v hv↦Rm.mpr (QL.mp (hH hv)).le, ?_⟩
  have PF:H.coeff w=0:=en.mp (fun hw↦(QL.mp (hH hw)).false)
  rw[PF,UE,d3]
  exact_mod_cast Rf
 rw[←jM hH,ed,ih,Ul,
  cQ mw,Ul,vR,GE]
lemma rY
  {H s:aq.{u}}{a:aa.{u}}(hs:s.af=a+1)
  (hH:H.support⊆If s)
  (ih:∀v:aq.{u},v.af=a→H.support⊆If v→
    (H+(Ud v)).af=Uf (H.af.val+(aK H v).val)):
  (H+(Ud s)).af=Uf (H.af.val+(aK H s).val):=by
 let v:=ab s a
 have Kj:a<s.af:=by rw[hs];exact Ri a
 have hv:v.af=a:=aJ s Kj.le
 have xW:v≠s:=by
  intro he
  exact Kj.ne (hv.symm.trans (H3 af he))
 by_cases hl:v<s
 ·have he:s=aX v:=by
   have hh:=dW s (by rw[hs]) hl
   simpa only[←hs,aZ]using hh
  have Hn:H.support⊆If v:=fun j hj↦
   QL.mpr (hl.trans (QL.mp (hH hj)))
  rw[he]at hH⊢
  exact rX hH (ih v hv Hn)
 ·have hr:s<v:=QQ (Qg hl) xW.symm
  have he:s=aP v:=by
   have hh:=c3 s (by rw[hs]) hr
   simpa only[←hs,aZ]using hh
  by_cases mw:H.support⊆IR v∧
    (H.coeff v:aq.{u}).af<Uf AC
  ·by_cases xt:∀w∈aj v,¬(H.support⊆IR w∧
     (H.coeff w:aq.{u}).af<Uf AC)
   ·rw[he]
    exact pK mw.1 mw.2 xt
   ·push Not at xt
    obtain⟨w,hw,CF⟩:=xt
    have Hn:H.support⊆If v:=fun j hj↦
     QL.mpr ((ak.mp hw).2.trans_le (Rm.mp (CF.1 hj)))
    rw[he]
    exact rF Hn (ih v hv Hn)
  ·apply gX hH
   intro w hw CF
   rw[he,fU]at hw
   rcases mem_insert_iff.mp hw with rfl | hw
   ·exact mw CF
   ·exact mw (fG CF.1
     (ak.mp hw).2)
lemma ua
  {H s:aq.{u}}(hH:H.support⊆If s)
  (u6:Tc s.af.val)
  (ih:∀b<s.af,H.support⊆If (ab s b)→
    (H+(Ud (ab s b))).af=
      Uf (H.af.val+(aK H (ab s b)).val)):
  (H+(Ud s)).af=Uf (H.af.val+(aK H s).val):=by
 classical
 by_cases zI:∀w∈aj s,¬(H.support⊆IR w∧
   (H.coeff w:aq.{u}).af<Uf AC)
 ·exact gX hH zI
 push Not at zI
 obtain⟨w,hw,CF⟩:=zI
 obtain⟨d,PG,Mv⟩:=u6.lt_iff_exists_lt.mp
  (Uk.strictMono (aw hw))
 let xZ:=Uf d
 have CE:xZ<s.af:=by
  apply Uk.lt_iff_lt.mp
  simpa only[xZ,Ul]using PG
 have JI:w.af<xZ:=by
  apply Uk.lt_iff_lt.mp
  simpa only[xZ,Ul]using Mv
 have AD:∀b:aa.{u},xZ≤b→b≤ s.af→
   H.support⊆If (ab s b):=by
  intro b Kk _ v hv
  have J5:ab s b<w:=
   fo (JI.trans_le Kk) (ak.mp hw).2
  exact QL.mpr (J5.trans_le (Rm.mp (CF.1 hv)))
 have HZ (M:aa.{u}):(H+(Ud s)).af≤M↔
   ∀b:aa.{u},xZ≤b→b<s.af→
    (H+(Ud (ab s b))).af≤M:=by
  have hh:=lZ L2 CE u6 AD M
  simpa only[aZ]using hh
 have yQ:(H+(Ud s)).af≤
   Uf (H.af.val+(aK H s).val):=by
  apply(HZ _).mpr
  intro b Kk GM
  rw[ih b GM (AD b Kk GM.le)]
  apply Uf.monotone
  exact(QR _).monotone
   (Uk.monotone (dH H s GM.le))
 have jk:ab (H+(Ud s)) H.af=H:=by
  apply ba
  simpa only[fN]using hH
 have Ln:H.af.val≤(H+(Ud s)).af.val:=by
  have hb:=aE (H+(Ud s)) H.af
  rw[jk]at hb
  exact Uk.monotone hb
 have CD:aK H s≤
   Uf ((H+(Ud s)).af.val-H.af.val):=by
  apply(jK H s u6 _).mpr
  intro b GM
  let c:=max b xZ
  have Lw:c<s.af:=max_lt GM CE
  have Ol:=AD c (QT _ _) Lw.le
  have hp:=i4 hH Ol
   (show ab s (ab s c).af=
     ab s c by rw[aJ s Lw.le])
  have KM:=aE (H+(Ud s))
   (H+(Ud (ab s c))).af
  rw[hp,ih c Lw Ol]at KM
  have Nm:aK H (ab s c)≤
    Uf ((H+(Ud s)).af.val-H.af.val):=by
   apply Uk.le_iff_le.mp
   rw[Ul]
   apply(Rd Ln).mpr
   simpa only[Ul]using Uk.monotone KM
  have De:b≤(ab s c).af:=by
   rw[aJ s Lw.le]
   exact QS _ _
  have IN:=dH H (ab s c) De
  rw[aR s (QS b xZ) Lw.le]at IN
  exact IN.trans Nm
 apply PV yQ
 apply Uk.le_iff_le.mp
 rw[Ul]
 apply(Rd Ln).mp
 simpa only[Ul]using Uk.monotone CD
lemma tf(H s:aq.{u})(hH:H.support⊆If s):
  (H+(Ud s)).af=Uf (H.af.val+(aK H s).val):=by
 classical
 have Fh:∀a:rq.{u},∀s:aq.{u},s.af=Uf a→
   ∀H:aq.{u},H.support⊆If s→
    (H+(Ud s)).af=Uf (H.af.val+(aK H s).val):=by
  intro a
  induction a using TL with
  | zero=>
   intro s hs H hH
   have ID:s=0:=cK.mp (by simpa only[aa.xA]using hs)
   subst s
   apply gX hH
   intro w hw
   simp only[yN,TX]at hw
  | add_one a ih=>
   intro s hs H hH
   have zj:s.af=Uf a+1:=by rwa[aa.k0]at hs
   apply rY zj hH
   intro v hv Hn
   exact ih v hv H Hn
  | limit a u6 ih=>
   intro s hs H hH
   apply ua hH (by simpa only[hs,Ul]using u6)
   intro b hb B0
   have Ag:b.val<a:=by
    simpa only[hs,Ul]using Uk.strictMono hb
   exact ih b.val Ag (ab s b)
    (by rw[aJ s hb.le,Uy]) H B0
 exact Fh s.af.val s (Uy s.af).symm H hH
end aq
namespace Dyadic
lemma zK(x:Do):
  |x.toRat| =(x.num.natAbs:ℚ)/x.den:=by
 conv_lhs=>rw[←SH x.toRat]
 rw[abs_div,Nat.abs_cast,←Int.cast_abs,Int.abs_eq_natAbs,R7]
lemma Cg(x:Do): |x.toRat|.den=x.den:=by
 rcases Rp 0 x.toRat with h | h
 ·rw[SW h]
 ·rw[abs_of_nonpos h,Rat.den_neg_eq_den]
lemma eh(x:Do):
  x.af=⌈|x.toRat|⌉₊+Nat.log 2 x.den:=by
 by_cases hx:x.den=1
 ·rw[eX hx,zK,hx]
  simp only[Qc,div_one,Nat.ceil_natCast,Nat.log_one_right,PY]
 ·have JJ:⌊|x.toRat|⌋₊=x.num.natAbs/x.den:=by
   rw[zK,Nat.floor_div_eq_div]
  have IP:⌈|x.toRat|⌉₊=⌊|x.toRat|⌋₊+1:=by
   refine PV (Nat.ceil_le_floor_add_one _) ?_
   rw[Nat.add_one_le_ceil_iff]
   refine(Nat.floor_le (abs_nonneg _)).lt_of_ne ?_
   intro he
   have hd:=H3 Rat.den he
   rw[Rat.den_natCast,Cg]at hd
   exact hx hd.symm
  have Lx:Nat.log 2 x.den=(x.precision.getD 0).toNat:=by
   rw[cz,Nat.log_pow (by decide)]
  rw[fS hx,Sz (fallback:=0),Lx,IP,JJ]
  omega
lemma BQ(x y:Do):
  Nat.log 2 (x*y).den≤Nat.log 2 x.den+Nat.log 2 y.den:=by
 have Nn:(x*y).den≤x.den*y.den:=by
  apply Nat.le_of_dvd (Nat.mul_pos x.den_pos y.den_pos)
  simpa only[UN,Dyadic.nU]using Rat.mul_den_dvd x.toRat y.toRat
 refine(Nat.log_mono_right Nn).trans_eq ?_
 rw[cz,cz,
  ←pow_add,Nat.log_pow (by decide),Nat.log_pow (by decide),
  Nat.log_pow (by decide)]
lemma A8(x y:Do):(x*y).af≤x.af*y.af:=by
 by_cases hx:x=0
 ·subst x
  simp[eh]
 by_cases hy:y=0
 ·subst y
  simp[eh]
 have IP:⌈|(x*y).toRat|⌉₊≤⌈|x.toRat|⌉₊*⌈|y.toRat|⌉₊:=by
  rw[Nat.ceil_le,TA,Dyadic.nU,abs_mul]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (abs_nonneg _) (by positivity)
 have GU:1≤⌈|x.toRat|⌉₊:=by
  rw[Nat.one_le_ceil_iff,abs_pos]
  exact fun h↦hx (U3 (by simpa using h))
 have Om:1≤⌈|y.toRat|⌉₊:=by
  rw[Nat.one_le_ceil_iff,abs_pos]
  exact fun h↦hy (U3 (by simpa using h))
 have Lx:=BQ x y
 rw[eh,eh,
  eh]
 nlinarith
end Dyadic
namespace aq
lemma vS(x y:Do):
  ((x : aq.{u}) * (y : aq)).af ≤
    (x:aq).af*(y:aq).af:=by
 rw[←Rat.cast_mul,←Dyadic.nU,eb,eb,eb,
  ←TA,Nat.cast_le]
 exact Dyadic.A8 x y
lemma rG(r t:ℝ):
  ((r : aq.{u}) * (t : aq)).af ≤
    (r:aq).af*(t:aq).af:=by
 by_cases hr:r=0
 ·subst r
  simp
 by_cases ht:t=0
 ·subst t
  simp
 have PH:1≤(r:aq.{u}).af:=by
  rw[Order.one_le_iff_pos,SY,ne_eq,cK]
  exact fun h↦hr (UX.mp h)
 have JK:1≤(t:aq.{u}).af:=by
  rw[Order.one_le_iff_pos,SY,ne_eq,cK]
  exact fun h↦ht (UX.mp h)
 rcases (bu r).lt_or_eq with GV | Ly
 ·rcases (bu t).lt_or_eq with GW | Lz
  ·obtain⟨x,hx⟩:=(jD r).mp GV
   obtain⟨y,hy⟩:=(jD t).mp GW
   subst r t
   simpa only[Uo]using vS x y
  ·have hb:=bu (r*t)
   rw[Uu]at hb
   apply hb.trans
   rw[Lz]
   exact le_mul_of_one_le_left QW PH
 ·have hb:=bu (r*t)
  rw[Uu]at hb
  apply hb.trans
  rw[Ly]
  exact le_mul_of_one_le_right QW JK
end aq
section
open Polynomial
namespace aq
lemma q4:∃τ:ℝ,0<τ∧Tr ℚ τ:=by
 classical
 by_contra! h
 have hc:(Set.Ioo (0:ℝ) 1).Countable:=(Algebraic.countable ℚ ℝ).mono
  (fun x hx↦by simpa only[Tr,not_not,SL]using h x hx.1)
 have hf:=Cardinal.Real.Ioo_countable_iff.mp hc
 norm_num at hf
open Classical in
def bX(r:ℝ):ℚ[X]:=
 if h:r∈Fg (fun q:Do↦(q.toRat:ℝ))then
  C (h.choose.af:ℚ)else X
def ch(τ r:ℝ):ℝ:=
 aeval τ (bX r)
lemma f2(q:Do):
  bX (q.toRat:ℝ)=C (q.af:ℚ):=by
 have h:(q.toRat:ℝ)∈Fg (fun q:Do↦(q.toRat:ℝ)):=⟨q,rfl⟩
 rw[bX,Qj h]
 have he:h.choose=q:=U3 ((Rat.cast_inj (α:=ℝ)).mp h.choose_spec)
 rw[he]
lemma d6(r:ℝ)
  (hr:r∉Fg (fun q:Do↦(q.toRat:ℝ))):
  bX r=X:=by
 rw[bX,QB hr]
lemma eK(τ:ℝ)(q:Do):
  ch τ (q.toRat:ℝ)=(q.af:ℝ):=by
 rw[ch,f2]
 simp
lemma l9(τ r:ℝ)
  (hr:r∉Fg (fun q:Do↦(q.toRat:ℝ))):
  ch τ r=τ:=by
 rw[ch,d6 r hr,aeval_X]
lemma mE{τ:ℝ}(pL:Tr ℚ τ):
  (τ:aq.{u}).af=Uf AC:=by
 apply(gU τ).mpr
 rintro⟨q,rfl⟩
 exact pL (isAlgebraic_algebraMap q.toRat)
lemma rZ(τ r:ℝ)(pL:Tr ℚ τ):
  ((ch τ r:ℝ):aq.{u}).af=(r:aq).af:=by
 by_cases hr:r∈Fg (fun q:Do↦(q.toRat:ℝ))
 ·obtain⟨q,rfl⟩:=hr
  rw[eK,UG,gJ,
   Uo,eb]
 ·rw[l9 τ r hr,
   mE pL,(gU r).mpr hr]
lemma jh{τ r:ℝ}(pL:0<τ)(hr:r≠0):
  0<ch τ r:=by
 by_cases hd:r∈Fg (fun q:Do↦(q.toRat:ℝ))
 ·obtain⟨q,rfl⟩:=hd
  rw[eK,Nat.cast_pos]
  have hq:q.af≠0:=by
   intro he
   have hs:(q:aq.{0})=0:=cK.mp (by simp[eb,he])
   apply hr
   exact UX.mp (by simpa only[Uo]using hs)
  exact Nat.pos_of_ne_zero hq
 ·rw[l9 τ r hd]
  exact pL
@[simp]
lemma iQ(τ:ℝ):ch τ 0=0:=by
 simpa[show Dyadic.af 0=0 from rfl]using eK τ 0
lemma qt{τ:ℝ}(pL:0<τ)(r:ℝ):
  ch τ r=0↔r=0:=by
 constructor
 ·intro he
  by_contra hr
  exact(jh pL hr).ne' he
 ·rintro rfl
  exact iQ τ
lemma ia(r:ℝ)(n:ℕ):
  0≤(bX r).coeff n:=by
 by_cases hr:r∈Fg (fun q:Do↦(q.toRat:ℝ))
 ·obtain⟨q,rfl⟩:=hr
  rw[f2,coeff_C]
  split_ifs<;>positivity
 ·rw[d6 r hr,coeff_X]
  split_ifs<;>positivity
lemma lh(r s:ℝ)(n:ℕ):
  0≤(bX r*bX s).coeff n:=by
 rw[coeff_mul]
 exact Finset.sum_nonneg fun i _↦Q2
  (ia r i.1)
  (ia s i.2)
lemma fI(r s:ℝ)
  (hr:r∉Fg (fun q:Do↦(q.toRat:ℝ)))(hs:s≠0):
  ∃n:ℕ,0<n∧
   0<(bX r*bX s).coeff n:=by
 rw[d6 r hr]
 by_cases hd:s∈Fg (fun q:Do↦(q.toRat:ℝ))
 ·obtain⟨q,rfl⟩:=hd
  have hp:=jh (τ:=1) Rb hs
  rw[eK,Nat.cast_pos]at hp
  refine⟨1,Rb, ?_⟩
  simpa[f2]using(Nat.cast_pos (α:=ℚ)).mpr hp
 ·refine⟨2,by decide, ?_⟩
  simp[d6 s hd,←pow_two]
lemma n4{τ:ℝ}(pL:Tr ℚ τ)
  (p:ℚ[X])(n:ℕ)(hn:0<n)(hp:p.coeff n≠0):
  ((aeval τ p:ℝ):aq.{u}).af=Uf AC:=by
 apply(gU _).mpr
 rintro⟨q,hq⟩
 have he:p=C q.toRat:=(transcendental_iff_injective.mp pL)
  (by simpa using hq.symm)
 have hc:=H3 (fun f:ℚ[X]↦f.coeff n) he
 rw[coeff_C,QM hn.ne']at hc
 exact hp hc
lemma i5{ι:Type v}(I:Finset ι)
  (r s:ι→ℝ){τ:ℝ}(pL:Tr ℚ τ)
  (xW:∀i∈I,r i≠0∧s i≠0)
  (BR:∃i∈I,
    r i∉Fg (fun q:Do↦(q.toRat:ℝ))∨
    s i∉Fg (fun q:Do↦(q.toRat:ℝ))):
  (((∑ i ∈ I, ch τ (r i) * ch τ (s i) : ℝ)) :
    aq.{u}).af=Uf AC:=by
 let p:ι→ℚ[X]:=fun i↦
  bX (r i)*bX (s i)
 obtain⟨i,hi,BR⟩:=BR
 have tq:∃n:ℕ,0<n∧0<(p i).coeff n:=by
  rcases BR with hr | hs
  ·exact fI (r i) (s i) hr (xW i hi).2
  ·simpa only[p,PX]using
    fI (s i) (r i) hs (xW i hi).1
 obtain⟨n,hn,hp⟩:=tq
 have eW:0<(∑i∈I,p i).coeff n:=by
  rw[finsetSum_coeff]
  exact hp.trans_le (Finset.single_le_sum
   (fun j _↦lh (r j) (s j) n) hi)
 have hb:=n4 pL (∑i∈I,p i) n hn eW.ne'
 simpa only[map_sum,map_mul,p,ch]using hb
lemma mQ{ι:Type v}(I:Finset ι)
  (r s:ι→ℝ)(τ:ℝ)
  (hd:∀i∈I,
    r i∈Fg (fun q:Do↦(q.toRat:ℝ))∧
    s i∈Fg (fun q:Do↦(q.toRat:ℝ))):
  ∃n:ℕ,(∑i∈I,ch τ (r i)*ch τ (s i))=
   (n:ℝ)∧(((∑i∈I,r i*s i:ℝ)):aq.{u}).af≤(n:aa):=by
 classical
 revert hd
 induction I using Finset.induction_on with
 | empty=>
  intro _
  exact⟨0,by simp,by simp⟩
 | @insert i I hi ih=>
  intro hd
  obtain⟨n,he,hb⟩:=ih (fun j hj↦hd j (Finset.mem_insert_of_mem hj))
  obtain⟨q,hq⟩:=(hd i (Finset.mem_insert_self i I)).1
  obtain⟨t,ht⟩:=(hd i (Finset.mem_insert_self i I)).2
  refine⟨q.af*t.af+n, ?_, ?_⟩
  ·rw[Finset.sum_insert hi,←hq,←ht,
    eK,eK,he]
   push_cast
   rfl
  ·have Fl:(r i:aq.{u}).af=(q.af:aa):=by
    rw[←hq,Uo,eb]
   have GM:(s i:aq.{u}).af=(t.af:aa):=by
    rw[←ht,Uo,eb]
   have wz:=rG (r i) (s i)
   rw[←Uu,Fl,GM,←TA]at wz
   rw[Finset.sum_insert hi,U7,Ql]
   exact(rM _ _).trans (QX wz hb)
lemma qu{ι:Type v}(I:Finset ι)
  (r s:ι→ℝ){τ:ℝ}(pL:Tr ℚ τ)
  (xW:∀i∈I,r i≠0∧s i≠0):
  (((∑ i ∈ I, r i * s i : ℝ)) : aq.{u}).af ≤
    (((∑ i ∈ I, ch τ (r i) * ch τ (s i) : ℝ)) :
      aq.{u}).af:=by
 classical
 by_cases hd:∀i∈I,
   r i∈Fg (fun q:Do↦(q.toRat:ℝ))∧
   s i∈Fg (fun q:Do↦(q.toRat:ℝ))
 ·obtain⟨n,he,hb⟩:=mQ I r s τ hd
  rw[he,UG,gJ]
  exact hb
 ·have BR:∃i∈I,
    r i∉Fg (fun q:Do↦(q.toRat:ℝ))∨
    s i∉Fg (fun q:Do↦(q.toRat:ℝ)):=by
   simpa only[not_forall,not_and_or,exists_prop]using hd
  rw[i5 I r s pL xW BR]
  exact bu _
end aq
end
section
open ah Order Set
namespace ag
lemma rd(x y:ag):
  AE (x*y).1=AE x.1*AE y.1:=by
 with_unfolding_all rfl
def c2(x y:ag.{u})(s:aq.{u}):
  Finset (aq.{u}×aq.{u}):=
 Finset.antidiagonal (α:=aqᵒᵈ) (AE x.1).isPWO_support
  (AE y.1).isPWO_support (RJ s)
lemma fy(x y:ag.{u})(s:aq.{u})
  (p:aq.{u}×aq.{u}):
  p∈c2 x y s↔p.1∈x.support∧p.2∈y.support∧p.1+p.2=s:=by
 with_unfolding_all
  exact Finset.mem_antidiagonal (α:=aqᵒᵈ)
lemma coeff_mul(x y:ag.{u})(s:aq.{u}):
  (x*y).coeff s=∑p∈c2 x y s,x.coeff p.1*y.coeff p.2:=by
 change(AE (x*y).1).coeff (RJ s)=_
 rw[rd,HahnSeries.coeff_mul,c2]
 rfl
lemma f3{x y X Y:ag.{u}}
  (hx:x.support=X.support)(hy:y.support=Y.support)(s:aq.{u}):
  c2 x y s=c2 X Y s:=by
 ext p
 simp only[fy,hx,hy]
lemma lN(p:aq)(r:ℝ):
  AE (single p r).1=HahnSeries.single (RJ p) r:=by
 apply HahnSeries.ext
 funext k
 rw[HahnSeries.coeff_single]
 unfold single mk
 by_cases hk:k=RJ p
 ·subst k
  simp
 ·have It:k.ofDual≠p:=fun h↦hk (by simpa using H3 RJ h)
  simp[hk,It]
lemma kC (x:ag)(k:aq):
  RJ k∈(AE x.1).support↔k∈x.support:=by
 rfl
lemma ik{x y:ag}:
  x<y↔∃i:aq,(∀j,i<j→x.coeff j=y.coeff j)∧
   x.coeff i<y.coeff i:=by
 rfl
lemma yS:(1:ag)=single 0 1:=by
 apply Sy
 rw[←ofLex_inj,lN]
 with_unfolding_all rfl
lemma yT (q:ℚ)(x:ag.{u}):
  (q•x).aB=q•x.aB:=by
 rw[←aq.iw (q•x),
  ←aq.iw x]
 exact map_rat_smul aq.eT.symm.toAddMonoidHom q x
lemma vT (q:ℚ):
  (q:ag.{u})=single 0 (q:ℝ):=by
 calc
  (q:ag.{u})=q•(1:ag):=by simp
  _=q•(1:aq).aH:=by
   exact H3 (fun z:ag↦q•z)<|
    yS.trans aq.Ah.symm
  _=(q•(1:aq)).aH:=by
   rw[←aq.jH,
    ←aq.jH]
   exact(map_rat_smul
    aq.eT.toAddMonoidHom q 1).symm
  _=(q:aq).aH:=by simp
  _=single 0 (q:ℝ):=aq.xi q
lemma ku(q:ℚ)(x:ag.{u}):
  (single 0 (q:ℝ)*x).aB=(q:aq)*x.aB:=by
 rw[←vT,←Rat.smul_def,yT]
 simp[Rat.smul_def]
lemma single_mul_single(p q:aq.{u})(r s:ℝ):
  single p r*single q s=single (p+q) (r*s):=by
 apply Sy
 rw[←ofLex_inj,rd,lN,lN,
  HahnSeries.single_mul_single,lN]
 congr 2
lemma coeff_single_mul(p:aq.{u})(r:ℝ)
  (y:ag.{u})(k:aq):
  (single p r*y).coeff k=r*y.coeff (k-p):=by
 have h:=H3 (fun z:HahnSeries aqᵒᵈ ℝ↦
  z.coeff (RJ k)) (rd (single p r) y)
 rw[lN,HahnSeries.coeff_single_mul]at h
 exact h
lemma Ak(p q:aq.{u})(r:ℝ)
  (y:ag.{u}):
  (single p r*y).b2 (p+q)=single p r*y.b2 q:=by
 apply ag.ext;ext k
 obtain hk | hk:=RE k (p+q)
 ·rw[b4 hk,coeff_single_mul]
  rw[b4 (sub_le_iff_le_add'.2 (by simpa[P7]using hk))]
  simp
 ·rw[a6 hk,coeff_single_mul]
  rw[coeff_single_mul,a6]
  exact Q8.mpr (by simpa[P7]using hk)
lemma fB(p q:aq.{u})(r s:ℝ)
  (y:ag.{u})(hr:r≠0):
  single p r*(y.b2 q+single q (s/r))=
   (single p r*y).b2 (p+q)+single (p+q) s:=by
 rw[QJ,Ak,single_mul_single,mul_div_cancel₀ s hr]
lemma ei{x y:ag.{u}}{k:aq}
  (hk:k∈(x*y).support):
  ∃p∈x.support,∃q∈y.support,p+q=k:=by
 have It:RJ k∈(AE (x*y).1).support:=
  (kC (x*y) k).2 hk
 rw[rd]at It
 obtain⟨p,hp,q,hq,yX⟩:=HahnSeries.support_mul_subset It
 refine⟨p.ofDual,(kC x p.ofDual).1 ?_,
  q.ofDual,(kC y q.ofDual).1 ?_, ?_⟩
 ·simpa using hp
 ·simpa using hq
 ·simpa using H3 OrderDual.ofDual yX
lemma jO
  {p:aq.{u}}{r:ℝ}{y t:ag.{u}}
  (ht:t∈cb (single p r*y)):
  (0<r∧∃b∈cb y,single p r*b=t)∨
    (r<0∧∃b∈cp y,single p r*b=t):=by
 rw[nw]at ht
 obtain⟨k,hk,s,hs,rfl⟩:=ht
 obtain⟨p',Hi,q,hq,yX⟩:=ei hk
 have hp:p'=p:=support_single_subset Hi
 subst p'
 subst k
 have hr:r≠0:=by
  intro hr
  subst r
  simp at Hi
 have eW:(single p r*y).coeff (p+q)=r*y.coeff q:=by
  rw[coeff_single_mul]
  congr 1
  abel_nf
 rw[eW]at hs
 obtain zM | zN:=Sf hr
 ·right
  refine⟨zM,y.b2 q+single q (s/r), ?_, ?_⟩
  ·exact k6 hq<|
    (lt_div_iff_of_neg zM).2 (by simpa[PX]using hs)
  ·exact fB p q r s y hr
 ·left
  refine⟨zN,y.b2 q+single q (s/r), ?_, ?_⟩
  ·exact gk hq<|
    (Tq zN).2 (by simpa[PX]using hs)
  ·exact fB p q r s y hr
lemma jP
  {p:aq.{u}}{r:ℝ}{y t:ag.{u}}
  (ht:t∈cp (single p r*y)):
  (0<r∧∃b∈cp y,single p r*b=t)∨
    (r<0∧∃b∈cb y,single p r*b=t):=by
 rw[nA]at ht
 obtain⟨k,hk,s,hs,rfl⟩:=ht
 obtain⟨p',Hi,q,hq,yX⟩:=ei hk
 have hp:p'=p:=support_single_subset Hi
 subst p'
 subst k
 have hr:r≠0:=by
  intro hr
  subst r
  simp at Hi
 have eW:(single p r*y).coeff (p+q)=r*y.coeff q:=by
  rw[coeff_single_mul]
  congr 1
  abel_nf
 rw[eW]at hs
 obtain zM | zN:=Sf hr
 ·right
  refine⟨zM,y.b2 q+single q (s/r), ?_, ?_⟩
  ·exact gk hq<|
    (SV zM).2 (by simpa[PX]using hs)
  ·exact fB p q r s y hr
 ·left
  refine⟨zN,y.b2 q+single q (s/r), ?_, ?_⟩
  ·exact k6 hq<|
    (SF zN).2 (by simpa[PX]using hs)
  ·exact fB p q r s y hr
def c1(x y a b:ag):ag:=
 a*y+x*b-a*b
lemma qe(x y a b:ag):
  c1 x y a b=a*y+x*b-a*b:=
 (rfl)
lemma fb{x y a b:ag}
  (ha:a<x)(hb:b<y):c1 x y a b<x*y:=by
 dsimp[c1]
 nlinarith[Qq (PP.mpr ha) (PP.mpr hb)]
lemma gY{x y a b:ag}
  (ha:x<a)(hb:y<b):c1 x y a b<x*y:=by
 dsimp[c1]
 nlinarith[R6 (Qu.mpr ha) (Qu.mpr hb)]
lemma fc{x y a b:ag}
  (ha:a<x)(hb:y<b):x*y<c1 x y a b:=by
 dsimp[c1]
 nlinarith[TU (PP.mpr ha) (Qu.mpr hb)]
lemma gZ{x y a b:ag}
  (ha:x<a)(hb:b<y):x*y<c1 x y a b:=by
 dsimp[c1]
 nlinarith[SX (Qu.mpr ha) (PP.mpr hb)]
lemma pc(x:ag)(p:aq)(d:ℝ)
  (hd:0<d):
  0<x-(x.b2 p+single p (x.coeff p-d)):=by
 rw[ik]
 refine⟨p, ?_, ?_⟩
 ·intro j FO
  rw[vF,eB,cu,a6 FO,
   bU FO.ne]
  simp
 ·rw[vF,eB,cu,b4 L2,
   ec]
  simp only[Pi.zero_apply]
  linarith
lemma lj(x:ag)(p:aq)
  (d C:ℝ)(PI:d<C):
  x-(x.b2 p+single p (x.coeff p-d))<single p C:=by
 rw[ik]
 refine⟨p, ?_, ?_⟩
 ·intro j FO
  rw[eB,cu,a6 FO,
   bU FO.ne,bU FO.ne]
  simp
 ·rw[eB,cu,b4 L2,
   ec,ec]
  linarith
lemma x0(x:ag)(p:aq)(d:ℝ)
  (hd:0<d):
  0<(x.b2 p+single p (x.coeff p+d))-x:=by
 rw[ik]
 refine⟨p, ?_, ?_⟩
 ·intro j FO
  rw[vF,eB,cu,a6 FO,
   bU FO.ne]
  simp
 ·rw[vF,eB,cu,b4 L2,
   ec]
  simp only[Pi.zero_apply]
  linarith
lemma ts (x:ag)(p:aq)
  (d C:ℝ)(PI:d<C):
  (x.b2 p+single p (x.coeff p+d))-x<single p C:=by
 rw[ik]
 refine⟨p, ?_, ?_⟩
 ·intro j FO
  rw[eB,cu,a6 FO,
   bU FO.ne,bU FO.ne]
  simp
 ·rw[eB,cu,b4 L2,
   ec,ec]
  linarith
lemma sf{d:ℝ}(hd:0<d):
  ∃e:ℝ,0<e∧4*e^2<d:=by
 let e:=min 1 (d/8)
 have he1:e≤1:=min_le_left _ _
 have hed:e≤d/8:=min_le_right _ _
 have he:0<e:=lt_min Rb (by linarith)
 refine⟨e,he, ?_⟩
 nlinarith[sq_nonneg e]
lemma ub(x:ag)(k:aq)
  (r C:ℝ)(hC:C<x.coeff k-r):
  single k C<x-(x.b2 k+single k r):=by
 rw[ik]
 refine⟨k, ?_, ?_⟩
 ·intro j JL
  rw[eB,cu,a6 JL,
   bU JL.ne,bU JL.ne]
  simp
 ·rw[eB,cu,b4 L2,
   ec,ec]
  linarith
lemma tu(x:ag)(k:aq)
  (r C:ℝ)(hC:C<r-x.coeff k):
  single k C<(x.b2 k+single k r)-x:=by
 rw[ik]
 refine⟨k, ?_, ?_⟩
 ·intro j JL
  rw[eB,cu,a6 JL,
   bU JL.ne,bU JL.ne]
  simp
 ·rw[eB,cu,b4 L2,
   ec,ec]
  linarith
lemma lO
  {x y t:ag}(ht:t∈cb (x*y)):
  ∃a∈cb x,∃b∈cb y,
   t<c1 x y a b∧c1 x y a b<x*y:=by
 rw[nw]at ht
 obtain⟨k,hk,r,hr,rfl⟩:=ht
 obtain⟨p,hp,q,hq,yX⟩:=ei hk
 obtain⟨e,he,C9⟩:=sf (PP.mpr hr)
 let a:=x.b2 p+single p (x.coeff p-e)
 let b:=y.b2 q+single q (y.coeff q-e)
 have ha:a∈cb x:=by
  apply gk hp
  linarith
 have hb:b∈cb y:=by
  apply gk hq
  linarith
 have EL:0<x-a:=pc x p e he
 have JM:0<y-b:=pc y q e he
 have xu:x-a<single p (2*e):=by
  apply lj
  linarith
 have GX:y-b<single q (2*e):=by
  apply lj
  linarith
 have Al:0<single p (2*e):=EL.trans xu
 have uc:
   (x-a)*(y-b)<single (p+q) (4*e^2):=by
  calc
   (x-a)*(y-b)<single p (2*e)*(y-b):=
     Q3 xu JM
   _<single p (2*e)*single q (2*e):=
    R5 GX Al
   _=single (p+q) ((2*e)*(2*e)):=
    single_mul_single p q (2*e) (2*e)
   _=single (p+q) (4*e^2):=by ring_nf
 have BS:
   single (p+q) (4*e^2)<
    x*y-((x*y).b2 k+single k r):=by
  rw[yX]
  exact ub (x*y) k r (4*e^2) C9
 refine⟨a,ha,b,hb, ?_, ?_⟩
 ·dsimp[c1]
  have:=uc.trans BS
  nlinarith
 ·exact fb
   (d4 ha) (d4 hb)
lemma lP
  {x y t:ag}(ht:t∈cp (x*y)):
  ∃a∈cb x,∃b∈cp y,
   x*y<c1 x y a b∧c1 x y a b<t:=by
 rw[nA]at ht
 obtain⟨k,hk,r,hr,rfl⟩:=ht
 obtain⟨p,hp,q,hq,yX⟩:=ei hk
 obtain⟨e,he,C9⟩:=sf (PP.mpr hr)
 let a:=x.b2 p+single p (x.coeff p-e)
 let b:=y.b2 q+single q (y.coeff q+e)
 have ha:a∈cb x:=by
  apply gk hp
  linarith
 have hb:b∈cp y:=by
  apply k6 hq
  linarith
 have EL:0<x-a:=pc x p e he
 have JN:0<b-y:=x0 y q e he
 have xu:x-a<single p (2*e):=by
  apply lj
  linarith
 have GY:b-y<single q (2*e):=by
  apply ts
  linarith
 have Al:0<single p (2*e):=EL.trans xu
 have uc:
   (x-a)*(b-y)<single (p+q) (4*e^2):=by
  calc
   (x-a)*(b-y)<single p (2*e)*(b-y):=
     Q3 xu JN
   _<single p (2*e)*single q (2*e):=
    R5 GY Al
   _=single (p+q) ((2*e)*(2*e)):=
    single_mul_single p q (2*e) (2*e)
   _=single (p+q) (4*e^2):=by ring_nf
 have BS:
   single (p+q) (4*e^2)<
    ((x*y).b2 k+single k r)-x*y:=by
  rw[yX]
  exact tu (x*y) k r (4*e^2) C9
 refine⟨a,ha,b,hb, ?_, ?_⟩
 ·exact fc
   (d4 ha) (eM hb)
 ·dsimp[c1]
  have:=uc.trans BS
  nlinarith
lemma oT
  {x y a b:ag.{u}}
  (Jl:(a*y).aB=a.aB*y.aB)
  (Dz:(x*b).aB=x.aB*b.aB)
  (hab:(a*b).aB=a.aB*b.aB):
  (AB (· ≤·) (US x.aI y.aI a.aI b.aI) ((c1 x y a b).aI)):=by
 rw[←UF]
 simp only[US,U2,UT,UK,
  hJ]
 rw[qe]
 simp only[Qp,dq,bP]
 rw[Jl,Dz,hab]
lemma iJ
  {x y a b:ag.{u}}
  (Jl:(a*y).aB=a.aB*y.aB)
  (Dz:(x*b).aB=x.aB*b.aB)
  (hab:(a*b).aB=a.aB*b.aB):
  (AB (· ≤·) (US (Ue (Ug (aI '' cb x) (aI '' cp x)) (by first | trivial | assumption | aesop))
    (Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop)) a.aI b.aI) ((c1 x y a b).aI)):=by
 exact(ai.me (a1 x).symm).trans<|
  (ai.mf (a1 y).symm).trans<|
    oT Jl Dz hab
lemma bL{y b:ag.{u}}
  (hy:Qx y.aG)(hb:b∈cb y∨b∈cp y):
  b.aG<y.aG:=
 hb.elim (iY hy) (iZ hy)
lemma tv(r:ℝ):(AB (· ≤·) ((single 0 r).aI) (r:ah)):=by
 rw[←UF,hJ]
 simp[bF]
lemma qf(q:Do):
  (AB (· ≤·) ((single 0 (q.toRat:ℝ)).aI) (q:ah)):=by
 apply AntisymmRel.trans ?_ (Real.iX q)
 rw[←UF,hJ]
 simp[bF]
lemma ib{q r:ℝ}(h:q<r):
  single 0 q<single 0 r:=by
 rw[←fD,bF,bF,aq.iE,
  QC,QC]
 exact Up.mpr h
lemma rH(r:ℝ)(y:ag.{u})(q:Do)
  {b:ag.{u}}
  (hb:(single 0 r*b).aB=(r:aq)*b.aB):
  (AB (· ≤·) (US (r:ah) (Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop))
    (q:ah) b.aI) ((c1 (single 0 r) y (single 0 (q.toRat:ℝ)) b).aI)):=
 (ai.me (tv r).symm).trans <|
   (ai.mf (a1 y).symm).trans<|
     (ai.gy (qf q).symm).trans<|
       oT
         (by simpa[bF]using ku q.toRat y)
         (by simpa[bF]using hb)
         (by simpa[bF]using ku q.toRat b)
lemma iu(r:ℝ)(y:ag.{u})
  {b:ag.{u}}
  (hb:(single 0 r*b).aB=(r:aq)*b.aB):
  (AB (· ≤·) (US (r:ah) (Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop))
    ((0:Do):ah) b.aI) ((single 0 r*b).aI)):=by
 grw [rH r y 0 hb]
 simp[qe]
lemma xv(r:ℝ){y:ag.{u}}
  (hy:Qx y.aG)
  (wz:∀b:ag.{u},b.aG<y.aG→
    (single 0 r*b).aB=(r:aq)*b.aB):
  de (Ue (Ug (aI '' cb (single 0 r*y)) (aI '' cp (single 0 r*y))) (by first | trivial | assumption | aesop))
   ((r:ah)*(Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop))):=by
 have sI (q:Do) {b:ag.{u}}
   (hb:b∈cb y∨b∈cp y):=
  rH r y q (wz b (bL hy hb))
 simp only[de,cq,bs,Ug]
 constructor
 ·intro p
  cases p<;>simp only[Real.dX,
   Real.eF,Qz]
  ·intro q hq b hb
   rw[ai.not_le]
   grw [sI q (Lt hb),←a1 (single 0 r*y)]
   exact bE.2<| fb
    (ib hq) (d4 hb)
  ·intro q hq b hb
   rw[ai.not_le]
   grw [sI q (Qa hb),←a1 (single 0 r*y)]
   exact bE.2<| gY
    (ib hq) (eM hb)
 ·intro p
  cases p<;>simp only[Real.dX,
   Real.eF,Qz]
  ·intro q hq b hb
   rw[ai.not_le]
   grw [←a1 (single 0 r*y),sI q (Qa hb)]
   exact bE.2<| fc
    (ib hq) (eM hb)
  ·intro q hq b hb
   rw[ai.not_le]
   grw [←a1 (single 0 r*y),sI q (Lt hb)]
   exact bE.2<| gZ
    (ib hq) (d4 hb)
lemma ko(r:ℝ)
  {y:ag.{u}}(hy:Qx y.aG)
  (wz:∀b:ag.{u},b.aG<y.aG→
    (single 0 r*b).aB=(r:aq)*b.aB):
  ∀z∈(Uh .left (Ue (Ug (aI '' cb (single 0 r*y)) (aI '' cp (single 0 r*y))) (by first | trivial | assumption | aesop))),
   ∃w∈(Uh .left ((r:ah)*(Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop)))),z≤w:=by
 rw[bs]
 rintro _ ⟨t,ht,rfl⟩
 obtain⟨zN,b,hb,rfl⟩ | ⟨zM,b,hb,rfl⟩:=
  jO ht
 ·refine⟨_,c5 (b:=b.aI) (px:=left) (py:=left)
   (Real.e5 (q:=0) (by simpa using zN)) ?_, ?_⟩
  ·rw[bs]
   exact QH aI hb
  ·exact(iu r y
    (wz b (bL hy (Lt hb)))).symm.le
 ·refine⟨_,c5 (b:=b.aI) (px:=right) (py:=right)
   (Real.l3 (q:=0) (by simpa using zM)) ?_, ?_⟩
  ·rw[bs]
   exact QH aI hb
  ·exact(iu r y
    (wz b (bL hy (Qa hb)))).symm.le
lemma kb(r:ℝ)
  {y:ag.{u}}(hy:Qx y.aG)
  (wz:∀b:ag.{u},b.aG<y.aG→
    (single 0 r*b).aB=(r:aq)*b.aB):
  ∀z∈(Uh .right (Ue (Ug (aI '' cb (single 0 r*y)) (aI '' cp (single 0 r*y))) (by first | trivial | assumption | aesop))),
   ∃w∈(Uh .right ((r:ah)*(Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop)))),w≤z:=by
 rw[bs]
 rintro _ ⟨t,ht,rfl⟩
 obtain⟨zN,b,hb,rfl⟩ | ⟨zM,b,hb,rfl⟩:=
  jP ht
 ·refine⟨_,c5 (b:=b.aI) (px:=left) (py:=right)
   (Real.e5 (q:=0) (by simpa using zN)) ?_, ?_⟩
  ·rw[bs]
   exact QH aI hb
  ·exact(iu r y
    (wz b (bL hy (Qa hb)))).le
 ·refine⟨_,c5 (b:=b.aI) (px:=right) (py:=left)
   (Real.l3 (q:=0) (by simpa using zM)) ?_, ?_⟩
  ·rw[bs]
   exact QH aI hb
  ·exact(iu r y
    (wz b (bL hy (Lt hb)))).le
lemma l0(r:ℝ)
  {y:ag.{u}}(hy:Qx y.aG)
  (wz:∀b:ag.{u},b.aG<y.aG→
    (single 0 r*b).aB=(r:aq)*b.aB):
  (single 0 r*y).aB=(r:aq)*y.aB:=by
 rw[←hJ (single 0 r*y),←hJ y,←aq.dK,
  ←UK]
 apply UZ
 rw[iN hy]
 exact(a1 (single 0 r*y)).trans
  (de.eu (xv r hy wz)
    (ko r hy wz)
    (kb r hy wz))
lemma tw(r:ℝ)(y:ag.{u}):
  (single 0 r*y).aB=(r:aq)*y.aB:=by
 induction y using fi with
 | succ y i s hi hs IH=>
   rw[QJ,dq,IH,single_mul_single,bF,
    jZ hi,Uu]
   ring_nf
 | limit y hy IH=>exact l0 r hy IH
lemma m9(p:aq.{u})(r:ℝ)
  (y:ag.{u})
  (No:(single p 1*y).aB=(Ud p)*y.aB):
  (single p r*y).aB=(r:aq)*(Ud p)*y.aB:=by
 have H5:single p r=single 0 r*single p 1:=by
  rw[single_mul_single]
  simp
 rw[H5,QI,tw,No]
 ring
lemma rI(g:ah.{u})[ai g]
  {y:ag.{u}}{i:aq}{s:ℝ}
  (hi:∀j∈y.support,i<j)
  (IH:(single (Um g) 1*y).aB=
    (Ud (Um g))*y.aB):
  (single (Um g) 1*(y+single i s)).aB=
    (Ud (Um g))*(y+single i s).aB:=by
 rw[QJ,dq,IH,single_mul_single,bF,
  jZ hi,aq.p4]
 ring_nf
lemma oJ(g:ah.{u})[ai g]:
  (AB (· ≤·) ((single (Um g) 1).aI) (Ud g)):=by
 rw[←UF,hJ,UO]
 simp[bF]
lemma sJ(q:Do)(z:ah.{u})[ai z]:
  (AB (· ≤·) ((single (Um z) (q.toRat:ℝ)).aI) ((q:ah)*(Ud z))):=by
 rw[←UF,hJ,UK,UO,UJ]
 simp[bF]
lemma gT (g:ah.{u})[ai g]
  (q:Do){z:ah.{u}}[ai z](hz:z∈(Uh .left g)):
  single (Um z) (q.toRat:ℝ)<single (Um g) 1:=by
 rw[←fD]
 simp only[bF]
 simpa using
  aq.d9 q.toRat (Uj.mpr (ai.dm hz))
lemma gx(g:ah.{u})[ai g]
  {q:Do}{z:ah.{u}}[ai z](hq:0<q)(hz:z∈(Uh .right g)):
  single (Um g) 1<single (Um z) (q.toRat:ℝ):=by
 rw[←fD]
 simp only[bF]
 have JO:(0:ℝ)<(q.toRat:ℝ):=Rat.cast_pos.2 (Ux.2 hq)
 simpa using aq.gM JO
  (Uj.mpr (ai.cR hz))
lemma xw(g:ah.{u})[ai g](y:ag.{u})
  (q:Do){z:ah.{u}}[ai z]
  (hz:∀c:ag.{u},
    (single (Um z) 1*c).aB=(Ud (Um z))*c.aB)
  {b:ag.{u}}
  (hb:(single (Um g) 1*b).aB=(Ud (Um g))*b.aB):
  (AB (· ≤·) (US ((Ud g)) (Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop))
    ((q:ah)*(Ud z)) b.aI) ((c1 (single (Um g) 1) y
    (single (Um z) (q.toRat:ℝ)) b).aI)):=by
 have D0 (c:ag.{u}):
   (single (Um z) (q.toRat:ℝ)*c).aB=
     (single (Um z) (q.toRat:ℝ)).aB*c.aB:=by
  simpa[bF,QI]using
   m9 (Um z) (q.toRat:ℝ) c (hz c)
 exact(ai.me (oJ g).symm).trans<|
  (ai.mf (a1 y).symm).trans<|
    (ai.gy (sJ q z).symm).trans<|
      oT (D0 y) (by simpa[bF]using hb) (D0 b)
lemma kD(g:ah.{u})[ai g]
  (y:ag.{u}){b:ag.{u}}
  (hb:(single (Um g) 1*b).aB=(Ud (Um g))*b.aB):
  (AB (· ≤·) (US ((Ud g)) (Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop)) 0 b.aI) ((single (Um g) 1*b).aI)):=
 (ai.me (oJ g).symm).trans <|
   (ai.mf (a1 y).symm).trans<|
     (ai.gy sn.symm.antisymmRel).trans<| by
       grw [oT (x:=single (Um g) 1) (y:=y) (a:=0) (b:=b)
         (by simp) (by simpa[bF]using hb) (by simp)]
       simp[qe]
lemma x1 (g : ah.{u}) [ai g] {y : ag.{u}}
  (hy:Qx y.aG)
  (GZ:∀p z [ai z],z∈g.aF p→∀b:ag.{u},
    (single (Um z) 1*b).aB=(Ud (Um z))*b.aB)
  (rf:∀b:ag.{u},b.aG<y.aG→
    (single (Um g) 1*b).aB=(Ud (Um g))*b.aB):
  de (Ue (Ug (aI '' cb (single (Um g) 1*y)) (aI '' cp (single (Um g) 1*y))) (by first | trivial | assumption | aesop))
   ((Ud g)*(Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop))):=by
 have sI (q:Do) {p:aD} {z:ah.{u}} [ai z] (hz:z∈g.aF p)
   {b:ag.{u}} (hb:b∈cb y∨b∈cp y):=
  xw g y q (GZ p z hz)
   (rf b (bL hy hb))
 have AF {b:ag.{u}} (hb:b∈cb y∨b∈cp y):=
  kD g y (rf b (bL hy hb))
 have GU:0<single (Um g) 1:=by
  rw[←fD]
  simp[bF]
 simp only[de,cq,bs,Ug]
 constructor
 ·intro p
  cases p<;>simp only[di,dY,
   Qz]
  ·constructor
   ·intro b hb
    rw[ai.not_le]
    grw [AF (Lt hb),←a1 (single (Um g) 1*y)]
    exact bE.2<| mul_lt_mul_of_pos_left (d4 hb) GU
   ·intro q _ z hz b hb
    let:=ai.av hz
    rw[ai.not_le]
    grw [sI q hz (Lt hb),←a1 (single (Um g) 1*y)]
    exact bE.2<| fb
          (gT g q hz) (d4 hb)
  ·intro q hq z hz b hb
   let:=ai.av hz
   rw[ai.not_le]
   grw [sI q hz (Qa hb),←a1 (single (Um g) 1*y)]
   exact bE.2<| gY
    (gx g hq hz) (eM hb)
 ·intro p
  cases p<;>simp only[di,dY,
   Qz]
  ·constructor
   ·intro b hb
    rw[ai.not_le]
    grw [←a1 (single (Um g) 1*y),AF (Qa hb)]
    exact bE.2<| mul_lt_mul_of_pos_left (eM hb) GU
   ·intro q _ z hz b hb
    let:=ai.av hz
    rw[ai.not_le]
    grw [←a1 (single (Um g) 1*y),sI q hz (Qa hb)]
    exact bE.2<| fc
          (gT g q hz) (eM hb)
  ·intro q hq z hz b hb
   let:=ai.av hz
   rw[ai.not_le]
   grw [←a1 (single (Um g) 1*y),sI q hz (Lt hb)]
   exact bE.2<| gZ
    (gx g hq hz) (d4 hb)
lemma kE (g : ah.{u}) [ai g]
  {y:ag.{u}}(hy:Qx y.aG)
  (rf:∀b:ag.{u},b.aG<y.aG→
    (single (Um g) 1*b).aB=(Ud (Um g))*b.aB):
  ∀z∈(Uh .left (Ue (Ug (aI '' cb (single (Um g) 1*y)) (aI '' cp (single (Um g) 1*y))) (by first | trivial | assumption | aesop))),
   ∃w∈(Uh .left ((Ud g)*(Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop)))),z≤w:=by
 rw[bs]
 rintro _ ⟨t,ht,rfl⟩
 obtain⟨-,b,hb,rfl⟩ | ⟨BL,-⟩:=jO ht
 ·refine⟨_,c5 (b:=b.aI) (px:=left) (py:=left)
   (k3 g) ?_, ?_⟩
  ·rw[bs]
   exact QH aI hb
  ·exact(kD g y
    (rf b (bL hy (Lt hb)))).symm.le
 ·norm_num at BL
lemma kp(g:ah.{u})[ai g]
  {y:ag.{u}}(hy:Qx y.aG)
  (rf:∀b:ag.{u},b.aG<y.aG→
    (single (Um g) 1*b).aB=(Ud (Um g))*b.aB):
  ∀z∈(Uh .right (Ue (Ug (aI '' cb (single (Um g) 1*y)) (aI '' cp (single (Um g) 1*y))) (by first | trivial | assumption | aesop))),
   ∃w∈(Uh .right ((Ud g)*(Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop)))),w≤z:=by
 rw[bs]
 rintro _ ⟨t,ht,rfl⟩
 obtain⟨-,b,hb,rfl⟩ | ⟨BL,-⟩:=jP ht
 ·refine⟨_,c5 (b:=b.aI) (px:=left) (py:=right)
   (k3 g) ?_, ?_⟩
  ·rw[bs]
   exact QH aI hb
  ·exact(kD g y
    (rf b (bL hy (Qa hb)))).le
 ·norm_num at BL
lemma q5(g:ah.{u})[ai g]
  {y:ag.{u}}(hy:Qx y.aG)
  (GZ:∀p z [ai z],z∈g.aF p→∀b:ag.{u},
    (single (Um z) 1*b).aB=(Ud (Um z))*b.aB)
  (rf:∀b:ag.{u},b.aG<y.aG→
    (single (Um g) 1*b).aB=(Ud (Um g))*b.aB):
  (single (Um g) 1*y).aB=(Ud (Um g))*y.aB:=by
 rw[←hJ (single (Um g) 1*y),←hJ y,←UO,
  ←UK]
 apply UZ
 rw[iN hy]
 exact(a1 (single (Um g) 1*y)).trans
  (de.eu (x1 g hy GZ rf)
    (kE g hy rf)
    (kp g hy rf))
lemma ud(g:ah.{u})[ai g]
  (y:ag.{u}):
  (single (Um g) 1*y).aB=(Ud (Um g))*y.aB:=by
 let motive:=fun g:ah.{u}↦∀(_hg:ai g) (y:ag.{u}),
  (single (Um g) 1*y).aB=(Ud (Um g))*y.aB
 apply ah.lA (motive:=motive) g
 intro g IH hg y
 induction y using fi with
 | succ y i s hi hs G0=>exact rI g hi G0
 | limit y hy G0=>
   apply q5 g hy
   ·intro p z FQ hz b
    exact IH p z hz FQ b
   ·exact G0
lemma rJ(p:aq.{u})(r:ℝ)(y:ag.{u}):
  (single p r*y).aB=(single p r).aB*y.aB:=by
 calc
  (single p r*y).aB=(r:aq)*(Ud p)*y.aB:=
    m9 p r y (by simpa using ud p.out y)
  _=(single p r).aB*y.aB:=by rw[bF]
lemma nd
  {x y:ag.{u}}
  (hx:Qx x.aG)(hy:Qx y.aG)
  (D1:∀a b:ag.{u},
    a.aG<x.aG→b.aG≤y.aG→
    (a*b).aB=a.aB*b.aB)
  (FR:∀b:ag.{u},b.aG<y.aG→
    (x*b).aB=x.aB*b.aB):
  (x*y).aB=x.aB*y.aB:=by
 have IQ {a:ag.{u}}
   (ha:a∈cb x∨a∈cp x):a.aG<x.aG:=
  ha.elim (iY hx) (iZ hx)
 have IS {b:ag.{u}}
   (hb:b∈cb y∨b∈cp y):b.aG<y.aG:=
  hb.elim (iY hy) (iZ hy)
 have Am {a:ag.{u}} (ha:a∈cb x∨a∈cp x):
   (a*y).aB=a.aB*y.aB:=
  D1 a y (IQ ha) L2
 have An {b:ag.{u}} (hb:b∈cb y∨b∈cp y):
   (x*b).aB=x.aB*b.aB:=
  FR b (IS hb)
 have Ao {a b:ag.{u}}
   (ha:a∈cb x∨a∈cp x)
   (hb:b∈cb y∨b∈cp y):
   (a*b).aB=a.aB*b.aB:=
  D1 a b (IQ ha) (IS hb).le
 rw[←hJ (x*y),←hJ x,←hJ y,
  ←UK]
 apply UZ
 rw[iN hx,iN hy]
 apply(a1 (x*y)).trans
 apply de.eu
 ·simp only[de,cq,bs,Ug]
  constructor
  ·intro p
   cases p<;>simp only[Qz]
   ·intro a ha b hb
    rw[ai.not_le]
    grw [iJ (Am (Lt ha)) (An (Lt hb))
     (Ao (Lt ha) (Lt hb)),←a1 (x*y)]
    exact bE.2<| fb
     (d4 ha) (d4 hb)
   ·intro a ha b hb
    rw[ai.not_le]
    grw [iJ (Am (Qa ha)) (An (Qa hb))
     (Ao (Qa ha) (Qa hb)),←a1 (x*y)]
    exact bE.2<| gY
     (eM ha) (eM hb)
  ·intro p
   cases p<;>simp only[Qz]
   ·intro a ha b hb
    rw[ai.not_le]
    grw [←a1 (x*y),
     iJ (Am (Lt ha)) (An (Qa hb))
      (Ao (Lt ha) (Qa hb))]
    exact bE.2<| fc
     (d4 ha) (eM hb)
   ·intro a ha b hb
    rw[ai.not_le]
    grw [←a1 (x*y),
     iJ (Am (Qa ha)) (An (Lt hb))
      (Ao (Qa ha) (Lt hb))]
    exact bE.2<| gZ
     (eM ha) (d4 hb)
 ·rw[bs]
  rintro _ ⟨t,ht,rfl⟩
  obtain⟨a,ha,b,hb,JK,-⟩:=
   lO ht
  let w:=US
   (Ue (Ug (aI '' cb x) (aI '' cp x)) (by first | trivial | assumption | aesop))
   (Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop))
     a.aI b.aI
  refine⟨w, ?_, ?_⟩
  ·dsimp only[w]
   apply c5 (px:=left) (py:=left)
   ·rw[bs]
    exact QH aI ha
   ·rw[bs]
    exact QH aI hb
  ·dsimp only[w]
   grw [iJ (Am (Lt ha)) (An (Lt hb))
    (Ao (Lt ha) (Lt hb))]
   exact(bE.mpr JK).le
 ·rw[bs]
  rintro _ ⟨t,ht,rfl⟩
  obtain⟨a,ha,b,hb,-,L4⟩:=
   lP ht
  let w:=US
   (Ue (Ug (aI '' cb x) (aI '' cp x)) (by first | trivial | assumption | aesop))
   (Ue (Ug (aI '' cb y) (aI '' cp y)) (by first | trivial | assumption | aesop))
     a.aI b.aI
  refine⟨w, ?_, ?_⟩
  ·dsimp only[w]
   apply c5 (px:=left) (py:=right)
   ·rw[bs]
    exact QH aI ha
   ·rw[bs]
    exact QH aI hb
  ·dsimp only[w]
   grw [iJ (Am (Lt ha)) (An (Qa hb))
    (Ao (Lt ha) (Qa hb))]
   exact(bE.mpr L4).le
lemma bT (x y : ag.{u}) :
  (x*y).aB=x.aB*y.aB:=by
 apply fi (motive:=fun x↦∀y,
  (x*y).aB=x.aB*y.aB) x
 ·intro x i r hi _ IH y
  rw[Qo,dq,IH,rJ,jZ hi,
   bF]
  ring
 ·intro x hx J7 y
  apply fi (motive:=fun y↦
   (x*y).aB=x.aB*y.aB) y
  ·intro y i r hi _ Iu
   have H6:
          (x*single i r).aB=x.aB*(single i r).aB:=by
    rw[PX,rJ,PX]
   rw[QJ,dq,Iu,H6,jZ hi,bF]
   ring
  ·intro y hy Iu
   exact nd hx hy
    (fun a b ha _↦J7 a ha b) Iu
@[simp]
lemma _root_.aq.u9(x y:aq.{u}):
  (x*y).aH=x.aH*y.aH:=by
 apply nB.injective
 rw[bT,aq.bR,
  aq.bR,aq.bR]
lemma _root_.aq.coeff_mul(x y s:aq.{u}):
  (x*y).coeff s=∑p∈c2 x.aH y.aH s,
    x.coeff p.1*y.coeff p.2:=by
 rw[←aq.cU,aq.u9,ag.coeff_mul]
 simp only[aq.cU]
end ag
end
namespace aq
def aC (τ:ℝ)(x:aq.{u}):aq.{u}:=
 let f:aq.{u}→ℝ:=fun s↦ch τ (x.coeff s)
 have hf:SC f⊆x.support:=by
  simpa only[Function.comp_def,fe]using
   Function.support_comp_subset (iQ τ) x.coeff
 (ag.mk f (QP hf)
   (T2 x.kg hf)).aB
lemma cF(τ:ℝ)(x s:aq.{u}):
  (aC τ x).coeff s=ch τ (x.coeff s):=by
 rw[aC,ag.AY,
  ag.DI]
lemma bB{τ:ℝ}(pL:0<τ)(x:aq.{u}):
  (aC τ x).support=x.support:=by
 rw[←fe,←fe]
 ext s
 simp only[TT,cF,
  ne_eq,qt pL]
lemma bJ{τ:ℝ}(pL:Tr ℚ τ)
  (x s:aq.{u}):
  (((aC τ x).coeff s : ℝ) : aq.{u}).af =
    ((x.coeff s:ℝ):aq.{u}).af:=by
 rw[cF,rZ τ _ pL]
lemma iK{τ:ℝ}(pL:0<τ)
  (x:aq.{u}){s:aq.{u}}(hs:s∈x.support):
  0<(aC τ x).coeff s:=by
 rw[cF]
 apply jh pL
 rwa[←fe]at hs
lemma ic{τ:ℝ}(pL:0<τ)
  (x s:aq.{u}):0≤(aC τ x).coeff s:=by
 rw[cF]
 by_cases hs:x.coeff s=0
 ·rw[hs,iQ]
 ·exact(jh pL hs).le
lemma lv{τ:ℝ}(pL:0<τ)
  (x y s:aq.{u}):
  s∈(aC τ x*aC τ y).support↔
   ∃a∈x.support,∃b∈y.support,a+b=s:=by
 constructor
 ·intro hs
  rw[←bG,u9]at hs
  obtain⟨a,ha,b,hb,he⟩:=ag.ei hs
  simp only[bG,bB pL]at ha hb
  exact⟨a,ha,b,hb,he⟩
 ·rintro⟨a,ha,b,hb,he⟩
  rw[←fe]
  change(aC τ x*aC τ y).coeff s≠0
  apply RH
  rw[coeff_mul]
  apply(Finset.sum_pos_iff_of_nonneg (fun p _↦Q2
   (ic pL x p.1)
   (ic pL y p.2))).mpr
  refine⟨(a,b), ?_,Qq
   (iK pL x ha)
   (iK pL y hb)⟩
  apply(ag.fy _ _ _ _).mpr
  simpa only[bG,bB pL]using
   RY ha (RY hb he)
lemma jU{τ:ℝ}
  (gG:0<τ)(pL:Tr ℚ τ)(x y s:aq.{u}):
  (((x * y).coeff s : ℝ) : aq.{u}).af ≤
    (((aC τ x * aC τ y).coeff s : ℝ) :
      aq.{u}).af:=by
 have he:ag.c2
   (aC τ x).aH
   (aC τ y).aH s=
   ag.c2 x.aH y.aH s:=by
  apply ag.f3
  ·simp only[bG,bB gG]
  ·simp only[bG,bB gG]
 rw[coeff_mul,coeff_mul,he]
 simp only[cF]
 apply qu _ _ _ pL
 intro p hp
 obtain⟨ha,hb,_⟩:=(ag.fy _ _ _ _).mp hp
 simpa only[bG,←fe,TT]using RY ha hb
lemma oK(τ:ℝ)(x s:aq.{u}):
  aC τ (x.al s)=
   (aC τ x).al s:=by
 apply jS.mp
 apply ag.ext
 funext w
 simp only[cU,cF,coeff_trunc]
 split_ifs<;>simp only[iQ]
lemma kF{τ:ℝ}
  (gG:0<τ)(pL:Tr ℚ τ)(H s:aq.{u}):
  c0 (aC τ H) s=c0 H s:=by
 apply oI (bB gG H)
 intro w
 rw[bJ pL]
lemma l1{τ:ℝ}
  (gG:0<τ)(pL:Tr ℚ τ)(H s:aq.{u}):
  aK (aC τ H) s=aK H s:=by
 rw[eJ,
  kF gG pL,eJ]
lemma kq{τ:ℝ}
  (gG:0<τ)(pL:Tr ℚ τ)(x s:aq.{u}):
  aK ((aC τ x).al s) s=
   aK (x.al s) s:=by
 rw[←oK,
  l1 gG pL]
end aq
namespace aa
open Ordinal
lemma ue{G H:aa.{u}}(hH:H≤G)(m n:ℕ):
  of (G.val+H.val*((m+n+1:ℕ):rq.{u}))≤
   of ((G.val+H.val*(m:rq))+(G.val+H.val*(n:rq))):=by
 have he:G.val+H.val*((m+n+1:ℕ):rq.{u})=
   (G.val+H.val*(m:rq))+(H.val+H.val*(n:rq)):=by
  rw[show m+n+1=m+(1+n) by omega,
   Ql,Ql,Qc,QJ,QJ,QC]
  simp only[GE]
 rw[he]
 exact of.monotone (QX L2 (QX (val.monotone hH) L2))
end aa
section
open scoped Ordinal
namespace aq
def a5(H s:aq.{u})(r:ℝ):aa.{u}:=
 if r=0 then 0 else Uf
  ((aK H s).val+((Ud (ax s))).val*((r:aq.{u}).af.val-1))
lemma dI(H s:aq.{u}):a5 H s 0=0:=by
 rw[a5,QV rfl]
lemma bk(H s:aq.{u}){r:ℝ}(hr:r≠0):
  a5 H s r=Uf
   ((aK H s).val+((Ud (ax s))).val*((r:aq.{u}).af.val-1)):=by
 rw[a5,QM hr]
lemma tx{H K s:aq.{u}}{r t:ℝ}
  (hH:aK H s=aK K s)
  (hc:(r:aq.{u}).af=(t:aq.{u}).af):
  a5 H s r=a5 K s t:=by
 have hz:r=0↔t=0:=by
  rw[←UX.{u},←cK,
   ←UX.{u},←cK,hc]
 by_cases hr:r=0
 ·rw[hr,hz.mp hr,dI,dI]
 ·rw[bk H s hr,
   bk K s (mt hz.mpr hr),hH,hc]
lemma i8{τ:ℝ}
  (gG:0<τ)(pL:Tr ℚ τ)(x s:aq.{u}):
  a5 ((aC τ x).al s) s
   ((aC τ x).coeff s) =
     a5 (x.al s) s (x.coeff s):=
 tx (kq gG pL x s)
  (bJ pL x s)
lemma oL{r:ℝ}(hr:r≠0)
  (hf:(r:aq.{u}).af<Uf AC):
  ∃n:ℕ,(r:aq.{u}).af=((n+1:ℕ):aa.{u}):=by
 obtain⟨n,hn⟩:=UC.mp hf
 cases n with
 | zero=>
  have hz:(r:aq.{u})=0:=cK.mp (by simpa only[RT]using hn)
  exact(hr (UX.mp hz)).elim
 | succ n=>exact⟨n,hn⟩
lemma oM(n:ℕ):
  (((n+1:ℕ):rq.{u})-1)=(n:rq):=by
 simpa only[Qc,Nat.add_sub_cancel]using(Ordinal.natCast_sub (n+1) 1).symm
lemma qg:AC-(1:rq.{u})=AC:=by
 calc
  _=(1+AC)-1:=by simp
  _=_:=T3 1 _
lemma pM(H s:aq.{u})(r:ℝ):
  a5 H s r≤Uf
   ((aK H s).val+((Ud (ax s))).val*AC):=by
 by_cases hr:r=0
 ·rw[hr,dI]
  exact QW
 rw[bk H s hr]
 apply Uf.monotone
 apply QX L2
 apply RR
 exact(T6 _ _).trans (Uk.monotone (bu _))
lemma tg (H s : aq.{u}) (r t : ℝ) :
  a5 H s (r+t)≤Uf
   ((a5 H s r).val+(a5 H s t).val):=by
 by_cases hr:r=0
 ·rw[hr,Qk,dI,UY,Qk,Uy]
 by_cases ht:t=0
 ·rw[ht,PY,dI,UY,PY,Uy]
 by_cases HP:r+t=0
 ·rw[HP,dI]
  exact QW
 by_cases BR:(r:aq.{u}).af=Uf AC∨
   (t:aq.{u}).af=Uf AC
 ·have hh:=pM H s (r+t)
  rcases BR with Np | Np
  ·have he:a5 H s r=Uf
          ((aK H s).val+((Ud (ax s))).val*AC):=by
    rw[bk H s hr,Np,
          Ul,qg]
   rw[←he]at hh
   exact hh.trans (Uf.monotone QE)
  ·have he:a5 H s t=Uf
          ((aK H s).val+((Ud (ax s))).val*AC):=by
    rw[bk H s ht,Np,
          Ul,qg]
   rw[←he]at hh
   exact hh.trans (Uf.monotone le_add_self)
 ·have GV:=(bu r).lt_of_ne (fun hh↦BR (Lt hh))
  have GW:=(bu t).lt_of_ne (fun hh↦BR (Qa hh))
  obtain⟨m,hm⟩:=oL hr GV
  obtain⟨n,hn⟩:=oL ht GW
  rw[bk H s HP,
   bk H s hr,bk H s ht,
   hm,hn,aa.tE,aa.tE,
   oM,oM,Ul,Ul]
  apply Sk _ (aa.ue
   (qs H s) m n)
  apply Uf.monotone
  apply QX L2
  apply RR
  apply Ordinal.sub_le.mpr
  have s8:=Uk.monotone (rM (r:aq.{u}) (t:aq))
  rw[←U7,hm,hn,←Ql,aa.tE]at s8
  have he:(((m+1)+(n+1):ℕ):rq.{u})=
    1+((m+n+1:ℕ):rq.{u}):=by
   rw[show(m+1)+(n+1)=1+(m+n+1) by omega]
   simp only[Ql,Qc]
  exact s8.trans_eq he
lemma qv(H s:aq.{u})(l:List ℝ):
  a5 H s l.sum≤
   Uf ((l.map (fun r↦(a5 H s r).val)).sum):=by
 induction l with
 | nil=>
  simp only[List.sum_nil,dI,List.map_nil,aa.xA,le_refl]
 | cons r l ih=>
  rw[RM,Sw,RM]
  apply(tg H s r l.sum).trans
  apply Uf.monotone
  exact QX L2 (by simpa only[Ul]using Uk.monotone ih)
lemma q6(H s:aq.{u}){n:ℕ}(r:Fin n→ℝ):
  a5 H s (∑i,r i)≤
   Uf (typeLT (Σₗ i:Fin n,(a5 H s (r i)).val.ToType)):=by
 have h:=qv H s (List.ofFn r)
 rw[Ordinal.BN]
 simp only[Qt]
 simpa only[List.sum_ofFn,List.map_ofFn,Function.comp_def]using h
lemma pd{H s:aq.{u}}{r:ℝ}
  (hr:(r:aq.{u}).af=Uf AC):
  (a5 H s r).val=
    (aK H s).val+((Ud (ax s))).val*AC:=by
 have D9:r≠0:=by
  intro he
  rw[he,UE,d3]at hr
  exact(Uf.strictMono Rf).ne
   (by simpa only[aa.xA]using hr)
 have EJ:AC.{u}-1=AC:=by
  calc
   AC-1=(1+AC)-1:=by rw[TM]
   _=_:=T3 1 _
 rw[bk H s D9,Ul,hr,Ul,EJ]
end aq
end
namespace aq
open Set
lemma fJ
  (H s:aq.{u})(hH:H.support⊆If s)(r:ℝ):
  (H+(r:aq)*(Ud s)).af=
    Uf (H.af.val+(a5 H s r).val):=by
 by_cases hr:r=0
 ·rw[hr,UE,Rn,PY,dI,
   UY,PY,Uy]
 rw[bk H s hr,Ul,←GE]
 rcases Sf hr with EG | tq
 ·have On:(-H).support⊆If s:=by simpa only[support_neg]using hH
  have h:=gV (-H) s On (neg_pos.mpr EG)
  have he:-H+((-r:ℝ):aq)*(Ud s)=-(H+(r:aq)*(Ud s)):=by
   rw[Uq]
   ring
  rw[he,bg,tf (-H) s On,bg,
   zH,Ul,Uq,bg]at h
  exact h
 ·rw[gV H s hH tq,tf H s hH,
   Ul]
lemma df(x s:aq.{u}):
  (x.al s+(x.coeff s:aq)*(Ud s)).af=
    Uf ((x.al s).af.val+
     (a5 (x.al s) s (x.coeff s)).val):=by
 apply fJ
 rw[cw]
 exact Rc
lemma yU(s:aq.{u}){r:ℝ}
  (hr:(r:aq.{u}).af<Uf AC):
  ((((Ud (ax s))).val * ((r : aq.{u}).af.val - 1) +
    ((Ud (ax s))).val)+((Ud (ax s))).val*AC)=
    ((Ud (ax s))).val*AC:=by
 have ht:(r:aq.{u}).af.val-1<AC:=
  (T6 _ _).trans_lt (Uk.strictMono hr)
 obtain⟨n,hn⟩:=Rq.mp ht
 rw[hn]
 calc
  _=((Ud (ax s))).val*((n:rq)+1+AC):=by
   simp only[QJ,QC,GE]
  _=_:=by rw[GE,TM,Ordinal.natCast_add_omega0]
lemma Da(s:aq.{u}):
  ((Ud (ax s+1))).val=((Ud (ax s))).val*AC:=by
 rw[aa.oy,aa.pj,Ordinal.opow_add,Ordinal.opow_one]
 rfl
lemma n5(H s:aq.{u})
  (hH:H.support⊆If s){r:ℝ}(hr:r≠0)
  (hf:(r:aq.{u}).af<Uf AC):
  (H+(r:aq)*(Ud s)).af.val+
    (aK (H+(r:aq)*(Ud s)) s).val+
    ((Ud (ax s+1))).val=
  (H.af.val+(aK H s).val)+
    ((Ud (ax s+1))).val:=by
 have hs:=eI H s hH hr
 rw[fJ H s hH r,
  Ul,bk H s hr,Ul,
  os hs,Da]
 simp only[GE]
 rw[←GE (((Ud (ax s))).val*_) (((Ud (ax s))).val),
  yU s hf]
end aq
namespace aq
open Set
lemma EM(x s:aq.{u}):
  (-x).al s=-(x.al s):=by
 apply jS.mp
 rw[cV,q1,ag.FH,
  q1,cV]
lemma Db(x s t:aq.{u}):
  (x.al s).al t=x.al (max s t):=by
 apply jS.mp
 rw[cV,cV,ag.tL,
  cV]
lemma mF{x s t:aq.{u}}(Jw:t<s):
  (x.al s+(x.coeff s:aq)*(Ud s)).af≤
    (x.al t).af:=by
 have hp:=fw (x.al t) s
 rw[Db,max_eq_right Jw.le,a6 Jw]at hp
 have hb:=aE (x.al t)
  (x.al s+(x.coeff s:aq)*(Ud s)).af
 rwa[hp]at hb
lemma d8
  {x p:aq.{u}}(hs:∀s∈x.support,∃t∈x.support,t<s)
  (hp:p∈aj x):∃t∈x.support,p.af<(x.al t).af:=by
 obtain⟨s,Jo,JG⟩:=mC
  (aw hp)
 obtain⟨v,hv,u,hu,PJ⟩:=oH hs Jo
 obtain⟨w,hw,q,MJ,hq,kz⟩:=
  ek hv hu
   (show(0:ℝ)<1 by norm_num)
 have DT:0<q-x:=PP.mpr (ak.mp hq).2
 have IT:0<p-x:=PP.mpr (ak.mp hp).2
 have PK:(q-x).wlog≤u:=by
  have zE:q-x≤(Ud u):=by simpa only[Uv,PZ]using kz.le
  simpa only[fN]using AS DT (a9 u) zE
 have fv:q-x<ᵥ p-x:=by
  rw[←gN DT.ne' IT.ne']
  exact PK.trans_lt (PJ.trans_le JG)
 have rU:q<p:=sub_lt_sub_iff_right x |>.mp
  (R3 (nX.mp fv) IT.le)
 have Ix:p.af≤q.af:=by
  simpa only[bg]using a7
   (cx.mpr hp) (QN rU.le)
   (QN (ak.mp hq).2.le)
 obtain⟨t,ht,PL⟩:=hs w hw
 exact⟨t,ht,Ix.trans_lt ((aw MJ).trans_le
  (mF PL))⟩
lemma iR
  {x:aq.{u}}(hs:∀s∈x.support,∃t∈x.support,t<s)
  {a:aa.{u}}(ha:a<x.af):
  ∃t∈x.support,a<(x.al t).af:=by
 have hb:=aJ x ha.le
 have xW:ab x a≠x:=by
  intro he
  exact ha.ne (hb.symm.trans (H3 af he))
 obtain hl | hr:=Sf xW
 ·have LA:(-x).support=x.support:=by
   rw[←fe,←fe,qT,TS]
  have GK:∀s∈(-x).support,∃t∈(-x).support,t<s:=by
   simpa only[LA]using hs
  have hp:-(ab x a)∈aj (-x):=
   c6.mpr (bZ.mpr ⟨a,ha,rfl,hl⟩)
  obtain⟨t,ht,JK⟩:=
   d8 GK hp
  refine⟨t,LA▸ht, ?_⟩
  simpa only[bg,EM,hb]using JK
 ·obtain⟨t,ht,JK⟩:=
   d8 hs
    (bq.mpr ⟨a,ha,rfl,hr⟩)
  exact⟨t,ht,by simpa only[hb]using JK⟩
lemma nf(x:aq.{u})
  (hs:∀s∈x.support,∃t∈x.support,t<s)(B:aa.{u}):
  x.af≤B↔∀s∈x.support,(x.al s).af≤B:=by
 constructor
 ·exact fun h s _↦(sF x s).trans h
 ·intro h
  by_contra hn
  obtain⟨s,hs,Nd⟩:=
   iR hs (QA hn)
  exact Nd.not_ge (h s hs)
end aq
namespace aq
open Set
open scoped Ordinal
lemma fu(x s:aq.{u}):
  (x.al s+(x.coeff s:aq)*(Ud s)).af≤x.af:=by
 have h:=aE x
  (x.al s+(x.coeff s:aq)*(Ud s)).af
 rwa[fw]at h
lemma nM(x s:aq.{u}):
  (x.al s).af≤
    (x.al s+(x.coeff s:aq)*(Ud s)).af:=by
 rw[df]
 exact Uf.monotone QE
lemma f4(x:aq.{u})(B:aa.{u}):
  x.af≤B↔∀s∈x.support,
   (x.al s+(x.coeff s:aq)*(Ud s)).af≤B:=by
 constructor
 ·exact fun h s _↦(fu x s).trans h
 ·intro h
  by_cases u6:∀s∈x.support,∃t∈x.support,t<s
  ·apply(nf x u6 B).mpr
   exact fun s hs↦(nM x s).trans (h s hs)
  ·push Not at u6
   obtain⟨s,hs,wA⟩:=u6
   have he:=b0 (x:=x) (s:=s) wA
   exact he▸h s hs
lemma iL{x:aq.{u}}{a:aa.{u}}
  (ha:a<x.af):∃s∈x.support,
    a<(x.al s+(x.coeff s:aq)*(Ud s)).af:=by
 by_contra hn
 push Not at hn
 exact ha.not_ge ((f4 x a).mpr hn)
lemma pz{x s t:aq.{u}}(F7:s<t):
  (x.al s).al t=x.al t:=by
 apply jS.mp
 rw[cV,cV,ag.tL,
  max_eq_right F7.le,cV]
lemma ej{x s t:aq.{u}}(Jw:t<s):
  (x.al s+(x.coeff s:aq)*(Ud s)).af≤
    (x.al t).af:=by
 have h:=fu (x.al t) s
 rwa[pz Jw,a6 Jw]at h
lemma oN{x:aq.{u}}{a:aa.{u}}
  (ha:a<x.af):∃s∈x.support,
    (x.al s).af≤a∧
      a<(x.al s+(x.coeff s:aq)*(Ud s)).af:=by
 obtain⟨t,ht,IM⟩:=iL ha
 obtain⟨s,hs,C6⟩:=exists_maximal_of_wellFoundedGT
  (fun s:x.support↦
    a<(x.al s+(x.coeff s:aq)*(Ud (s:aq))).af)
  ⟨⟨t,ht⟩,IM⟩
 refine⟨s,s.2, ?_,hs⟩
 by_contra hn
 obtain⟨t,ht,IM⟩:=iL (QA hn)
 rw[cw,mem_inter_iff]at ht
 rw[pz ht.2,a6 ht.2]at IM
 exact ht.2.not_ge (C6 (y:=⟨t,ht.1⟩) IM ht.2.le)
lemma oO (x : aq.{u}) :
  ∃f:(Σₗ i:x.aH.aG.ToType,
   (a5 (x.al (x.aH.gH i.toOrd))
     (x.aH.gH i.toOrd) (x.coeff (x.aH.gH i.toOrd))).val.ToType)≃o
          x.af.val.ToType,
   ∀i t,(f (H4 ⟨i,t⟩)).toOrd.1=
    (x.al (x.aH.gH i.toOrd)).af.val+t.toOrd.1:=by
 let I:=x.aH.aG.ToType
 let e (i:I):aq.{u}:=x.aH.gH i.toOrd
 let B (i:I):rq.{u}:=(x.al (e i)).af.val
 let c (i:I):aa.{u}:=
  a5 (x.al (e i)) (e i) (x.coeff (e i))
 let W:=(Σₗ i:I,(c i).val.ToType)
 have JP (i:I):B i+(c i).val=
   (x.al (e i)+(x.coeff (e i):aq)*(Ud (e i))).af.val:=by
  rw[df,Ul]
 have H7 (i:I) (t:(c i).val.ToType):B i+t.toOrd.1<x.af.val:=by
  apply((QR (B i)).strictMono (CO.1 t.toOrd.2)).trans_le
  rw[JP]
  exact Uk.monotone (fu x (e i))
 have Nq {i j:I} (hij:i<j):B i+(c i).val≤B j:=by
  rw[JP]
  apply Uk.monotone
  apply ej
  exact x.aH.cT (AP.symm.strictMono hij)
 let f:W→x.af.val.ToType:=fun z↦AP
  ⟨B (AE z).1+(AE z).2.toOrd.1,H7 (AE z).1 (AE z).2⟩
 have hf:St f:=by
  rintro⟨i,s⟩ ⟨j,t⟩ h
  change Sigma.Lex ((· <·):I→I→Prop)
   (fun i (a b:(c i).val.ToType)↦a<b) ⟨i,s⟩ ⟨j,t⟩at h
  apply AP.strictMono
  change B i+s.toOrd.1<B j+t.toOrd.1
  cases h with
  | left s t h=>
   exact((QR (B i)).strictMono (CO.1 s.toOrd.2)).trans_le
    ((Nq h).trans QE)
  | right s t h=>
   exact(QR (B i)).strictMono (AP.symm.strictMono h)
 have LB:TN f:=by
  intro t
  have ht:Uf t.toOrd.1<x.af:=
   Uk.lt_iff_lt.mp (by simpa only[Ul,CO]using t.toOrd.2)
  obtain⟨s,hs,PM,PN⟩:=oN ht
  let j:Co x.aH.aG:=x.aH.gH.symm
   ⟨s,by simpa only[bG]using hs⟩
  let i:I:=AP j
  have hi:e i=s:=by simp[e,i,j]
  have LC:B i≤t.toOrd.1:=by
   simpa only[B,hi,Ul]using Uk.monotone PM
  have Nr:t.toOrd.1<B i+(c i).val:=by
   rw[JP,hi]
   simpa only[Ul]using Uk.strictMono PN
  let d:=t.toOrd.1-B i
  have hd:d<(c i).val:=by
   apply(QR (B i)).strictMono.lt_iff_lt.mp
   dsimp only[d]
   rw[T4 LC]
   exact Nr
  let v:(c i).val.ToType:=AP ⟨d,hd⟩
  have hv:v.toOrd.1=d:=H3 Sv
   (Qm (AP (o:=(c i).val)) ⟨d,hd⟩)
  have LD:(f (H4 ⟨i,v⟩)).toOrd.1=B i+v.toOrd.1:=by
   dsimp only[f,Qs]
   rw[Qm]
   rfl
  refine⟨H4 ⟨i,v⟩, ?_⟩
  apply AP.symm.injective
  apply Sy
  change(f (H4 ⟨i,v⟩)).toOrd.1=t.toOrd.1
  rw[LD,hv]
  exact T4 LC
 refine⟨TZ (S9 f hf) LB, ?_⟩
 intro i t
 change(f (H4 ⟨i,t⟩)).toOrd.1=B i+t.toOrd.1
 dsimp only[f,Qs]
 rw[Qm]
 rfl
lemma q7(x:aq.{u}):
  x.af=Uf (typeLT (Σₗ i:x.aH.aG.ToType,
   (a5 (x.al (x.aH.gH i.toOrd))
     (x.aH.gH i.toOrd) (x.coeff (x.aH.gH i.toOrd))).val.ToType)):=by
 obtain⟨f,_⟩:=oO x
 have he:=f.toRelIsoLT.ordinalType_congr
 rw[Qt]at he
 exact(H3 Uf he).symm
end aq
namespace aq
open Set
lemma jQ{x y:aq.{u}}
  (h:∀s:aq.{u},(y.coeff s:aq.{u}).af≤
    (x.coeff s:aq.{u}).af):y.support⊆x.support:=by
 intro s hs
 apply cv.mpr
 intro hx
 have hh:(y.coeff s:aq.{u}).af≤0:=by
  simpa only[hx,UE,d3]using h s
 have Kb:=cK.mp (PV hh QW)
 have hy:y.coeff s=0:=Real.jF.{u}.mp
  (by simpa only[UE]using Kb)
 exact cv.mp hs hy
lemma lQ{x s t:aq.{u}}(F7:s<t):
  (x.al s).al t=x.al t:=by
 apply jS.mp
 rw[cV,cV,ag.tL,
  max_eq_right F7.le,cV]
lemma zO{x s:aq.{u}}(hs:s∈x.support):
  (x.al s).af.val+(aK (x.al s) s).val≤
    (x.al s+(x.coeff s:aq)*(Ud s)).af.val:=by
 rw[df,Ul,
  bk _ _ (cv.mp hs),Ul,
  ←GE]
 exact QE
lemma pA{x y s:aq.{u}}
  (hx:s∈x.support)(hy:s∈y.support)
  (hc:(y.coeff s:aq.{u}).af≤(x.coeff s:aq.{u}).af)
  (hb:(y.al s).af.val+(aK (y.al s) s).val≤
    (x.al s).af.val+(aK (x.al s) s).val):
  (y.al s+(y.coeff s:aq)*(Ud s)).af≤
    (x.al s+(x.coeff s:aq)*(Ud s)).af:=by
 rw[df,df,
  bk _ _ (cv.mp hy),
  bk _ _ (cv.mp hx),Ul,
  Ul,←GE,←GE]
 apply Uf.monotone
 apply QX hb
 apply RR
 exact Ordinal.sub_le.mpr ((Uk.monotone hc).trans (Ordinal.le_add_sub _ _))
lemma n6{x y:aq.{u}}
  (eW:∀s,(y.coeff s:aq.{u}).af≤(x.coeff s:aq.{u}).af)
  (s:aq.{u})(hs:s∈x.support):
  (y.al s).af.val+(aK (y.al s) s).val≤
    (x.al s).af.val+(aK (x.al s) s).val:=by
 classical
 have D3:=jQ eW
 have PO:∀s:x.support,
   (y.al s).af.val+(aK (y.al s) s).val≤
     (x.al s).af.val+(aK (x.al s) s).val:=by
  intro s
  induction s using(Ta (α:=x.support)).induction with
  | h s ih=>
   have qI:(y.al s).af≤(x.al s).af:=by
    apply(f4 _ _).mpr
    intro v hv
    rw[cw]at hv
    rw[lQ hv.2,a6 hv.2]
    exact(pA (D3 hv.1) hv.1 (eW v)
     (ih ⟨v,D3 hv.1⟩ hv.2)).trans (ej hv.2)
   apply lq _ _ _ _ _
    (Uk.monotone qI)
   intro w hw mw zI
   have IE:(s:aq)<w:=(ak.mp hw).2
   by_cases Fr:(x.al s).support⊆IR w
   ·have hn:(x.coeff w:aq.{u}).af=Uf AC:=by
     have hf:¬((x.al s).coeff w:aq.{u}).af<
       Uf AC:=fun h↦zI ⟨Fr,h⟩
     rw[a6 IE]at hf
     exact PV (bu _) (Qg hf)
    have FJ:w∈x.support:=by
     apply cv.mpr
     intro hz
     rw[hz,UE,d3]at hn
     exact(Uf.strictMono Rf).ne
      (by simpa only[aa.xA]using hn)
    have hf:(y.coeff w:aq.{u}).af<Uf AC:=by
     simpa only[a6 IE]using mw.2
    have he:y.al s=
      y.al w+(y.coeff w:aq)*(Ud w):=by
     have hh:=b0 mw.1
     rwa[lQ IE,a6 IE]at hh
    have Jq:(y.al s).af.val+
      (aK (y.al s) w).val+((Ud (ax w+1))).val=
      ((y.al w).af.val +
        (aK (y.al w) w).val)+((Ud (ax w+1))).val:=by
     by_cases Kb:y.coeff w=0
     ·rw[he,Kb,UE,Rn,PY]
     ·rw[he]
      exact n5 _ _
       (by rw[cw];exact Rc) Kb hf
    rw[Jq]
    calc
     _≤((x.al w).af.val+
       (aK (x.al w) w).val)+((Ud (ax w+1))).val:=
      _root_.add_le_add_left (ih ⟨w,FJ⟩ IE) _
     _=(x.al w+(x.coeff w:aq)*(Ud w)).af.val:=by
      rw[df,Ul,
       pd hn]
      simp only[aa.oy,aa.pj,
       Ordinal.opow_add,Ordinal.opow_one,GE]
     _≤_:=Uk.monotone (ej IE)
   ·obtain⟨v,hv,Fm⟩:=SJ.mp Fr
    have JQ:v<w:=QA Fm
    rw[cw]at hv
    have He:w∈aj v:=by
     apply ak.mpr
     refine⟨?_,JQ⟩
     have ht:=bz
      (aw hw).le hv.2.le
      (by simpa only[(ak.mp hw).1]using JQ.le)
     simpa only[(ak.mp hw).1]using ht
    have he:y.al s=y.al v:=by
     have ht:(y.al s).al v=y.al s:=
      g3 (fun z hz↦JQ.trans_le (mw.1 hz))
     rw[lQ hv.2]at ht
     exact ht.symm
    have pb:(aK (y.al s) w).val+
      ((Ud (ax w+1))).val≤(aK (y.al s) v).val:=
     kW He mw
    calc
     _≤(y.al s).af.val+
       (aK (y.al s) v).val:=by
      rw[GE]
      exact(QR _).monotone pb
     _=(y.al v).af.val+
       (aK (y.al v) v).val:=by rw[he]
     _≤(x.al v).af.val+
       (aK (x.al v) v).val:=ih ⟨v,hv.1⟩ hv.2
     _≤(x.al v+(x.coeff v:aq)*(Ud v)).af.val:=
      zO hv.1
     _≤_:=Uk.monotone (ej hv.2)
 exact PO ⟨s,hs⟩
lemma qh{x y:aq.{u}}
  (eW:∀s,(y.coeff s:aq.{u}).af≤(x.coeff s:aq.{u}).af):
  y.af≤x.af:=by
 apply(f4 y x.af).mpr
 intro s hs
 have Jo:=jQ eW hs
 exact(pA Jo hs (eW s)
  (n6 eW s Jo)).trans
  (fu x s)
end aq
namespace aq
open Set
lemma mR{τ:ℝ}
  (gG:0<τ)(pL:Tr ℚ τ)(x y:aq.{u})
  {a b:aq.{u}}(ha:a∈x.support)(hb:b∈y.support)
  (BR:(x.coeff a:aq.{u}).af=Uf AC∨
    (y.coeff b:aq.{u}).af=Uf AC):
  ((aC τ x * aC τ y).coeff (a + b) :
    aq.{u}).af=Uf AC:=by
 have he:ag.c2
   (aC τ x).aH
   (aC τ y).aH (a+b)=
   ag.c2 x.aH y.aH (a+b):=by
  apply ag.f3
  ·simp only[bG,bB gG]
  ·simp only[bG,bB gG]
 rw[coeff_mul,he]
 simp only[cF]
 apply i5 _ _ _ pL
 ·intro p hp
  obtain⟨PQ,PR,_⟩:=(ag.fy _ _ _ _).mp hp
  simpa only[bG,←fe,TT]using
   RY PQ PR
 ·refine⟨(a,b), ?_, ?_⟩
  ·apply(ag.fy _ _ _ _).mpr
   simpa only[bG]using RY ha (RY hb (Eq.refl (a+b)))
  ·simpa only[gU]using BR
lemma ie{τ:ℝ}
  (gG:0<τ)(pL:Tr ℚ τ)(x y:aq.{u})
  {a b v:aq.{u}}(hb:b∈y.support)(hv:a+b<v)
  (mw:((aC τ x*aC τ y).al
    (a+b)).support⊆IR v∧
    (((aC τ x * aC τ y).al
      (a+b)).coeff v:aq.{u}).af<Uf AC):
  ((aC τ x).al a).support ⊆ IR (v - b) ∧
    (((aC τ x).al a).coeff (v - b) :
      aq.{u}).af<
      Uf AC:=by
 have Kj:a<v-b:=Q8.mpr hv
 constructor
 ·intro w hw
  rw[cw,mem_inter_iff,bB gG]at hw
  have hp:w+b∈
    (aC τ x*aC τ y).support:=
   (lv gG x y (w+b)).mpr
     ⟨w,hw.1,b,hb,rfl⟩
  have qI:w+b∈
    ((aC τ x * aC τ y).al
      (a+b)).support:=by
   rw[cw,mem_inter_iff]
   exact⟨hp,by change a+b<w+b;exact Rw hw.2 b⟩
  change v-b≤w
  exact sub_le_iff_le_add.mpr (show v≤w+b from mw.1 qI)
 ·rw[a6 Kj,bJ pL]
  by_contra hn
  have eW:(x.coeff (v-b):aq.{u}).af=
    Uf AC:=
   PV (bu _) (Qg hn)
  have xW:x.coeff (v-b)≠0:=by
   intro he
   rw[he,UE,d3]at eW
   exact(show(0:aa.{u})<Uf AC by
    exact_mod_cast Rf).ne eW
  have xr:=mR gG pL x y
   (cv.mpr xW) hb (Lt eW)
  rw[sub_add_cancel]at xr
  have hh:=mw.2
  rw[a6 hv,xr]at hh
  exact hh.false
lemma qi(z:aq.{u})(P:aq.{u}→Prop)
  (U:Se aq.{u})[Sm.{u} U]
  (hP:∀u v:aq.{u},u≤v→P v→P u)(hU:U⊆If z):
  ∃A:aq.{u},z<A∧∀u∈U,P u↔u≤A:=by
 let V:Se aq.{u}:={u∈U | P u}
 let W:Se aq.{u}:={u∈U | ¬P u}
 have:Sm.{u} V:=QP (show V⊆U from fun _ h↦h.1)
 have:Sm.{u} W:=QP (show W⊆U from fun _ h↦h.1)
 have Oo:∀u∈insert z V,∀w∈W,u<w:=by
  intro u hu w hw
  rcases mem_insert_iff.mp hu with rfl | hu
  ·exact hU hw.1
  ·exact QA (fun GJ↦hw.2 (hP w u GJ hu.2))
 let A:aq.{u}:=(Ue (Ug (insert z V) W) Oo)
 refine⟨A,bQ (mem_insert _ _), ?_⟩
 intro u hu
 constructor
 ·intro hp
  exact(bQ (H:=Oo)
   (show u∈insert z V from mem_insert_of_mem z ⟨hu,hp⟩)).le
 ·intro PS
  by_contra hn
  exact PS.not_gt (bD (show u∈W from⟨hu,hn⟩))
lemma qw(H s:aq.{u})(U:Se aq.{u})
  [Sm.{u} U](hU:U⊆If s):
  ∃A:aq.{u},s<A∧∀w∈U,
   (H.support⊆IR w∧
     (H.coeff w:aq.{u}).af<Uf AC)↔w≤A:=by
 apply qi s _ U _ hU
 intro u v Ns hv
 rcases Ns.lt_or_eq with Ns | rfl
 ·exact fG hv.1 Ns
 ·exact hv
end aq
section
open Ordinal
namespace Br
abbrev mB (t:rq.{u}×rq.{u}):rq.{u}:=ω^t.1*t.2
lemma G1(l:List (rq.{u}×rq.{u}))(s:rq.{u}):
  l.foldl (fun a t=>a+(ω:rq.{u})^t.1*t.2) s=s+(l.map mB).sum:=by
 induction l generalizing s with
 | nil=>simp
 | cons t l ih=>rw[List.foldl_cons,ih,Sw,RM,GE]
lemma JR{e:rq.{u}}(l:List (rq.{u}×rq.{u}))
  (h:∀t∈l,t.1≤e∧t.2<ω):(l.map mB).sum<ω^(e+1):=by
 induction l with
 | nil=>exact opow_pos _ Rf
 | cons t l ih=>
  rw[Sw,RM]
  refine isPrincipal_add_omega0_opow _ ?_ (ih fun t ht=>h t (Ti _ ht))
  obtain⟨h₁,h₂⟩:=h t List.mem_cons_self
  refine(R5 h₂ (opow_pos _ Rf)).trans_le ?_
  rw[←opow_succ]
  exact opow_le_opow_right Rf (Order.succ_le_succ h₁)
lemma G3(l:List (rq.{u}×rq.{u}))(h:l.Pairwise fun a b=>b.1≤a.1)
  (hc:∀t∈l,t.2<ω):
  Uf (l.map mB).sum=(l.map fun t=>Uf (mB t)).sum:=by
 induction l with
 | nil=>simp
 | cons t l ih=>
  rw[List.pairwise_cons]at h
  obtain⟨n,hn⟩:=Rq.1 (hc t List.mem_cons_self)
  rw[Sw,RM,Sw,RM,
   ←ih h.2 fun t ht=>hc t (Ti _ ht),mB,hn,
   aa.qP
    (JR l fun s hs=>⟨h.1 s hs,hc s (Ti _ hs)⟩),
   aa.dh]
lemma th(l:List (rq.{u}×rq.{u}))(hc:∀t∈l,t.2<ω):
  Uf (OMA.S_opg_length_of_surreal_product.fromCantorTerms l)=
   (l.map fun t=>Uf (mB t)).sum:=by
 rw[OMA.S_opg_length_of_surreal_product.fromCantorTerms,G1,Qk,
  G3 _ _ fun t ht=>hc t ((List.mergeSort_perm l _).mem_iff.1 ht)]
 ·exact((List.mergeSort_perm l _).map _).sum_eq
 ·have h:=List.pairwise_mergeSort (le:=fun a b:rq.{u}×rq.{u}=>
   decide (b.1≤a.1)) (by intro a b c;simpa using fun h₁ h₂=>h₂.trans h₁)
   (by intro a b;simpa using Rp _ _) l
  simpa using h
lemma Dc(a:rq.{u}):
  ((CNF ω a).map fun t=>Uf (mB t)).sum=Uf a:=by
 rw[←G3 _ _ fun t ht=>CNF.snd_lt one_lt_omega0 ht]
 ·congr 1
  conv_rhs=>rw[←CNF.foldr ω a]
  rw[List.sum_eq_foldr,List.foldr_map]
 ·exact(List.pairwise_map.1 (CNF.sortedGT ω a).pairwise).imp RF
lemma Ch(a b:rq.{u}):
  Uf (OMA.S_opg_length_of_surreal_product.naturalSum a b)=
   Uf a+Uf b:=by
 rw[OMA.S_opg_length_of_surreal_product.naturalSum,th,List.map_append,
  List.sum_append,Dc,Dc]
 intro t ht
 rcases List.mem_append.1 ht with h | h<;>exact CNF.snd_lt one_lt_omega0 h
lemma zP(a b:rq.{u}):
  Uf (OMA.S_opg_length_of_surreal_product.naturalProduct a b)=
   Uf a*Uf b:=by
 have hs {a:rq.{u}}:∀t∈CNF ω a,t.2<ω:=fun t ht=>CNF.snd_lt one_lt_omega0 ht
 rw[OMA.S_opg_length_of_surreal_product.naturalProduct,th]
 ·conv_rhs=>rw[←Dc a,←Dc b]
  generalize ha:CNF ω a=l at*
  generalize hb:CNF ω b=m at*
  have hl:∀t∈l,t.2<ω:=ha▸hs
  have hm:∀t∈m,t.2<ω:=hb▸hs
  clear ha hb
  induction l with
  | nil=>simp
  | cons s l ih=>
   rw[List.flatMap_cons,List.map_append,List.sum_append,
    ih fun t ht=>hl t (Ti _ ht),Sw,RM,Qo]
   congr 1
   rw[List.map_map,←List.sum_map_mul_left]
   congr 1
   refine List.map_congr_left fun t ht=> ?_
   obtain⟨m,hm⟩:=Rq.1 (hm t ht)
   obtain⟨n,hn⟩:=Rq.1 (hl s List.mem_cons_self)
   simp only[Sq,mB,hm,hn]
   rw[←natCast_mul,aa.dh,Ch,aa.p4,
    aa.dh,aa.dh,TA]
   ring
 ·intro t ht
  obtain⟨s,zj,ht⟩:=List.mem_flatMap.1 ht
  obtain⟨t,uh,rfl⟩:=List.mem_map.1 ht
  exact isPrincipal_mul_omega0 (hs s zj) (hs t uh)
end Br
end
section
open Ordinal
namespace Br
def S(w:rq.{u}→ rq.{u}):rq.{u}→ rq.{u}:=
 lt_wf.fix fun o s=>⨆i:Co o,s i i.2+w i
def T (w:rq.{u}→ rq.{u})(o:rq.{u}):rq.{u}:=
 typeLT (Σₗ i:o.ToType,(w i.toOrd.1).ToType)
lemma A9{I:Type u}[L1 I][We I](j:I)(h:∀i,i=j)
  (W:I→ rq.{u}):typeLT (Σₗ i,(W i).ToType)=W j:=by
 let:Unique I:=⟨⟨j⟩,h⟩
 let e:(W j).ToType≃o (Σₗ i,(W i).ToType):=
  { toEquiv := (Equiv.uniqueSigma (fun i ↦ (W i).ToType)).symm.trans H4
    map_rel_iff':=by
     intro a b
     change Sigma.Lex ((· <·):I→I→Prop)
      (fun(i:I) (a b:(W i).ToType)↦a≤b)
      ⟨default,a⟩ ⟨default,b⟩↔a≤b
     simp[Sa]}
 exact e.toRelIsoLT.ordinalType_congr.symm.trans (Qt _)
def G4{o:rq.{u}}(j:o.ToType):Co j≃o (j.toOrd.1).ToType where
 toFun i:=AP ⟨i.1.toOrd.1,AP.symm.strictMono i.2⟩
 invFun i:=⟨AP ⟨i.toOrd.1,(CO.1 i.toOrd.2).trans j.toOrd.2⟩,by
  refine(OrderIso.lt_symm_apply (e:=AP)).1 ?_
  exact i.toOrd.2⟩
 left_inv i:=by simp
 right_inv i:=by simp
 map_rel_iff':=by
  intro a b
  exact AP.le_iff_le.trans (AP.symm.le_iff_le (x:=a.1) (y:=b.1))
lemma G5(w:rq.{u}→ rq.{u}){o:rq.{u}}(j:o.ToType):
  typeLT (Σₗ i:Co j,(w i.1.toOrd.1).ToType)=T w j.toOrd.1:=
 jT _ _ (G4 j) fun i=>by
  rw[Qt,Qt]
  have h:((G4 j) i).toOrd=⟨i.1.toOrd.1,ToType.mk.symm.strictMono i.2⟩:=
   AP.symm_apply_apply _
  rw[h]
lemma G6(w:rq.{u}→ rq.{u})(o:rq.{u}):
  T w (Order.succ o)=T w o+w o:=by
 let j:(Order.succ o).ToType:=AP ⟨o,Order.lt_succ o⟩
 have hj:j.toOrd.1=o:=by simp[j]
 rw[T,ob _ j,G5,hj]
 congr 1
 rw[A9 ⟨j,Rm.2 L2⟩ _ fun i:IR j=>w i.1.toOrd.1,hj]
 rintro⟨i,hi⟩
 refine Sy (PV ?_ hi)
 rw[←AP.symm.le_iff_le]
 change i.toOrd.1≤j.toOrd.1
 rw[hj]
 exact TJ.1 i.toOrd.2
lemma JS(w:rq.{u}→ rq.{u}):Monotone (T w):=by
 intro a b h
 rcases h.eq_or_lt with rfl | h
 ·rfl
 let j:b.ToType:=AP ⟨a,h⟩
 have hj:j.toOrd.1=a:=by simp[j]
 conv_lhs=>rw[←hj,←G5]
 exact qG (fun i:b.ToType=>(w i.toOrd.1).ToType) _
lemma JT (w : rq.{u} → rq.{u}) (o : rq.{u}) : S w o = T w o := by
 induction o using WellFoundedLT.induction with
 | ind o ih=>
  have h:S w o=⨆i:Co o,T w i+w i:=by
   rw[S,lt_wf.fix_eq]
   exact iSup_congr fun i=>H3 (· +w i) (ih i i.2)
  rw[h]
  apply PV
  ·refine Ordinal.iSup_le fun i=> ?_
   rw[←G6]
   exact JS w (Order.succ_le_of_lt i.2)
  ·have hs (i:rq.{u}) (hi:i<o):T w (Order.succ i)≤⨆i:Co o,T w i+w i:=by
    rw[G6]
    exact le_ciSup (f:=fun i:Co o=>T w i+w i) Sn ⟨i,hi⟩
   rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨a,rfl⟩ | hl
   ·have:RB (Σₗ i:(0:rq.{u}).ToType,(w i.toOrd.1).ToType):=
          ⟨fun z↦S8 (AE z).1⟩
    rw[T,Tf]
    exact QW
   ·exact hs a (Order.lt_succ a)
   ·refine ks _ _ fun i=> ?_
    have hi:i.toOrd.1<o:=i.toOrd.2
    refine⟨AP ⟨_,hl.succ_lt hi⟩, ?_, ?_⟩
    ·rw[←AP.symm.lt_iff_lt,Qm]
     exact Order.lt_succ i.toOrd.1
    ·rw[G5]
     simpa using hs _ hi
lemma x2{I:Type u}[L1 I][We I](P:I→Prop)
  [DecidablePred P](W:I→ rq.{u}):
  typeLT (Σₗ i:{i//P i},(W i.1).ToType)=
   typeLT (Σₗ i,(if P i then W i else 0).ToType):=by
 have hc (i:I) (a:(if P i then W i else 0).ToType):P i:=by
  by_contra h
  rw[QM h]at a
  exact S8 a
 let c (i:I) (h:P i):(if P i then W i else 0).ToType≃o (W i).ToType:=
  TH (Rs (type_eq.1 (by rw[Qt,Qt,QV h])))
 apply PV
 ·let g:(Σₗ i:{i//P i},(W i.1).ToType)→(Σₗ i,(if P i then W i else 0).ToType):=
   fun z=>H4 ⟨(AE z).1.1,(c _ (AE z).1.2).symm (AE z).2⟩
  have hg:St g:=by
   rintro⟨i,a⟩ ⟨j,b⟩ h
   cases h with
   | left a b h=>exact Si _ _ h
   | right a b h=>exact Sg _ _ ((c _ i.2).symm.strictMono h)
  exact(Re g hg).ordinal_type_le
 ·let g:(Σₗ i,(if P i then W i else 0).ToType)→(Σₗ i:{i//P i},(W i.1).ToType):=
   fun z=>H4 ⟨⟨(AE z).1,hc _ (AE z).2⟩,c _ (hc _ (AE z).2) (AE z).2⟩
  have hg:St g:=by
   rintro⟨i,a⟩ ⟨j,b⟩ h
   cases h with
   | left a b h=>exact Si _ _ h
   | right a b h=>exact Sg _ _ ((c _ (hc _ a)).strictMono h)
  exact(Re g hg).ordinal_type_le
open scoped Classical in
lemma BT (P:rq.{u}→Prop)[hP:DecidablePred P](w:rq.{u}→ rq.{u})(o:rq.{u}):
  S (fun i=>if P i then w i else 0) o=
   typeLT (Σₗ i:{i:o.ToType//P i.toOrd.1},(w i.1.toOrd.1).ToType):=by
 obtain rfl:hP=fun _=>Classical.propDecidable _:=Subsingleton.elim _ _
 rw[JT,T]
 exact(x2 (fun i:o.ToType=>P i.toOrd.1) fun i=>w i.toOrd.1).symm
open scoped Classical in
lemma H8(P:rq.{u}→Prop)[DecidablePred P](o:rq.{u}):
  S (fun i=>if P i then 1 else 0) o=typeLT {i:o.ToType//P i.toOrd.1}:=by
 rw[BT P (fun _=>1)]
 have:=uZ {i:o.ToType//P i.toOrd.1} (1:rq.{u}).ToType
 rwa[Qt,PZ]at this
end Br
end
namespace Br
open aq
open OMA.S_opg_length_of_surreal_product (digit Less add mul negate simplest IsPrefix Between Left Right)
abbrev Z:=OMA.S_opg_length_of_surreal_product.Surreal
lemma uf{s:Z.{u}}{i:rq.{u}}(h:i<s.len):digit s i≠0:=by
 rw[digit,Qj h]
 split_ifs<;>decide
lemma kY{s:Z.{u}}{i:rq.{u}}(h:s.len≤ i):digit s i=0:=by
 rw[digit,QB h.not_gt]
lemma xD{s t:Z.{u}}(h:∀i,digit s i=digit t i):s=t:=by
 have hl:s.len=t.len:=by
  apply PV<;>by_contra! hc
  ·exact uf hc ((h _).trans (kY L2))
  ·exact uf hc ((h _).symm.trans (kY L2))
 obtain⟨a,f⟩:=s
 obtain⟨b,g⟩:=t
 obtain rfl:a=b:=hl
 congr 1
 ext ⟨i,hi⟩
 have:=h i
 simp only[digit,Qj hi]at this
 cases hf:f ⟨i,hi⟩<;>cases hg:g ⟨i,hi⟩<;>simp[hf,hg]at this⊢
lemma tQ(s:Z.{u}):¬Less s s:=fun⟨_,_,h⟩=>RG _ h
lemma vU{s t r:Z.{u}}(h:Less s t)(h':Less t r):Less s r:=by
 obtain⟨i,hi,wd⟩:=h
 obtain⟨j,hj,AV⟩:=h'
 rcases Qw i j with hij | rfl | hij
 ·exact⟨i,fun k hk=>(hi k hk).trans (hj k (hk.trans hij)),wd.trans_eq (hj i hij)⟩
 ·exact⟨i,fun k hk=>(hi k hk).trans (hj k hk),wd.trans AV⟩
 ·exact⟨j,fun k hk=>(hi k (hk.trans hij)).trans (hj k hk),(hi j hij).trans_lt AV⟩
def js (x:aq.{u}):Z.{u}:=
 ⟨x.af.val,by
   classical exact fun i=>decide (ab x (Uf i.1)<x)⟩
open scoped Classical in
lemma lR(x:aq.{u})(i:rq.{u}):digit (js x) i=
  if ab x (Uf i)<x then 1
  else if x<ab x (Uf i)then -1 else 0:=by
 by_cases h:i<x.af.val
 ·have hi:Uf i<x.af:=h
  have xW:ab x (Uf i)≠x:=fun he=>by
   have:=aJ x hi.le
   rw[he]at this
   exact hi.ne' this
  rw[digit,Qj (show i<(js x).len from h)]
  simp only[js,decide_eq_true_eq]
  split_ifs with h₁ h₂
  ·rfl
  ·rfl
  ·exact(h₂ (xW.lt_or_gt.resolve_left h₁)).elim
 ·have hi:x.af≤Uf i:=QF.1 h
  rw[bV x hi,kY (QF.1 h)]
  simp
lemma BU{x y:aq.{u}}{a:aa.{u}}
  (h:∀z:aq.{u},z.af<a→(z<x↔z<y)∧(x<z↔y<z)):
  ab x a=ab y a:=by
 have h₁:{z | z.af<a∧z<x}={z | z.af<a∧z<y}:=
  RA fun z=>SA fun hz=>(h z hz).1
 have h₂:{z | z.af<a∧x<z}={z | z.af<a∧y<z}:=
  RA fun z=>SA fun hz=>(h z hz).2
 simp only[gv,h₁,h₂]
lemma wc{x y:aq.{u}}{a:aa.{u}}
  (h:∀z:aq.{u},z.af<a→(z<x↔z<y)∧(x<z↔y<z))
  {i:rq.{u}}(hi:Uf i<a):digit (js x) i=digit (js y) i:=by
 have hb:=(bO y (Uf i)).trans_lt hi
 rw[lR,lR,BU fun z hz=>h z (hz.trans hi)]
 simp only[(h _ hb).1,(h _ hb).2]
lemma lS{x y:aq.{u}}(h:x<y):Less (js x) (js y):=by
 obtain⟨c,hc,hm⟩:=(InvImage.wf UP RW).has_min
  (Set.Icc x y) ⟨x,L2,h.le⟩
 have hx (z:aq.{u}) (hz:z.af<c.af):(z<x↔z<c)∧(x<z↔c<z):=
  ⟨⟨fun h' => h'.trans_le hc.1, fun h' => by
    by_contra! hh
    exact hm z ⟨hh,h'.le.trans hc.2⟩ hz⟩,⟨fun h'=>by
    by_contra! hh
    exact hm z ⟨h'.le,hh.trans hc.2⟩ hz,fun h'=>hc.1.trans_lt h'⟩⟩
 have hy (z:aq.{u}) (hz:z.af<c.af):(z<y↔z<c)∧(y<z↔c<z):=
  ⟨⟨fun h' => by
    by_contra! hh
    exact hm z ⟨hc.1.trans hh,h'.le⟩ hz,fun h'=>h'.trans_le hc.2⟩,⟨fun h'=>hc.2.trans_lt h',
    fun h'=>by
    by_contra! hh
    exact hm z ⟨hc.1.trans h'.le,hh⟩ hz⟩⟩
 refine⟨c.af.val,fun j hj=> ?_, ?_⟩
 ·exact(wc hx hj).trans (wc hy hj).symm
 ·rw[lR,lR,Uy,BU hx,BU hy,aZ,
   QM hc.1.not_gt,QM hc.2.not_gt]
  split_ifs with h₁ h₂ h₂
  ·decide
  ·decide
  ·decide
  ·exact(h.not_ge ((QF.1 h₂).trans (QF.1 h₁))).elim
lemma eV{x y:aq.{u}}:Less (js x) (js y)↔x<y:=by
 refine⟨fun h=> ?_,lS⟩
 rcases Qw x y with h' | rfl | h'
 ·exact h'
 ·exact(tQ _ h).elim
 ·exact(tQ _ (vU h (lS h'))).elim
lemma ug:SQ js.{u}:=by
 intro x y h
 rcases Qw x y with h' | h' | h'
 ·exact(tQ _ (h▸lS h')).elim
 ·exact h'
 ·exact(tQ _ (h▸lS h')).elim
lemma sK(x:aq.{u})(a:aa.{u})(j:rq.{u}):
  digit (js (ab x a)) j=if Uf j<a then digit (js x) j else 0:=by
 split_ifs with hj
 ·rcases Rp a x.af with ha | ha
  ·have hb:=(bO x (Uf j)).trans_lt hj
   rw[lR,lR,aR x hj.le ha]
   simp only[cB ha hb,du ha hb]
  ·rw[bV x ha]
 ·exact kY ((bO x a).trans (QF.1 hj))
lemma lT:TN js.{u}:=by
 intro s
 let a:=Uf s.len
 have:Sm.{u} {x:aq.{u} | x.af<a∧Less (js x) s}:=
  QP (s:={x:aq.{u} | x.af<a}) fun _ h=>And.left h
 have:Sm.{u} {x:aq.{u} | x.af<a∧Less s (js x)}:=
  QP (s:={x:aq.{u} | x.af<a}) fun _ h=>And.left h
 have H:∀x∈{x:aq.{u} | x.af<a∧Less (js x) s},
   ∀y∈{x:aq.{u} | x.af<a∧Less s (js x)},x<y:=
  fun x hx y hy=>eV.1 (vU hx.2 hy.2)
 let c:=(Ue (Ug {x:aq.{u} | x.af<a∧Less (js x) s} {x:aq.{u} | x.af<a∧Less s (js x)}) H)
 have hl {x:aq.{u}} (h:x.af<a) (h':Less (js x) s):x<c:=
  bQ (H:=H) ⟨h,h'⟩
 have hr {x:aq.{u}} (h:x.af<a) (h':Less s (js x)):c<x:=
  bD (H:=H) ⟨h,h'⟩
 have hc:c.af≤a:=by
  refine(cS (z:=ab c a) ?_ ?_).trans
   (bO c a)
  ·exact fun x hx=>ey hx.1 (hl hx.1 hx.2)
  ·exact fun x hx=>fo hx.1 (hr hx.1 hx.2)
 refine⟨c,xD fun i=> ?_⟩
 induction i using WellFoundedLT.induction with
 | ind i ih=>
  by_cases hi:i<s.len
  ·have hb:(ab c (Uf i)).af≤Uf i:=
    bO _ _
   have zU:(ab c (Uf i)).af<a:=hb.trans_lt hi
   have he (j:rq.{u}) (hj:j< i):
     digit (js (ab c (Uf i))) j=digit s j:=by
    rw[sK,QV (show Uf j<Uf i from hj),ih j hj]
   have h0:digit (js (ab c (Uf i))) i=0:=kY hb
   by_cases hs:s.signs ⟨i,hi⟩
   ·have h1:digit s i=1:=by rw[digit,Qj hi,QV hs]
    rw[lR,QV (hl zU ⟨i,he,by rw[h0,h1];decide⟩),h1]
   ·have h1:digit s i=-1:=by rw[digit,Qj hi,QM hs]
    have:=hr zU ⟨i,fun j hj=>(he j hj).symm,by rw[h0,h1];decide⟩
    rw[lR,QM this.not_gt,QV this,h1]
  ·rw[kY (QF.1 hi),kY (hc.trans (QF.1 hi))]
lemma zQ{x w:aq.{u}}:
  IsPrefix (js w) (js x)↔w.af<x.af∧ab x w.af=w:=by
 refine SA fun h=>⟨fun h'=>ug (xD fun i=> ?_),fun h' i hi=> ?_⟩
 ·rw[sK]
  split_ifs with hi
  ·exact(h' i hi).symm
  ·exact(kY (QF.1 hi)).symm
 ·conv_lhs=>rw[←h',sK,QV (show Uf i<w.af from hi)]
lemma mG{x:aq.{u}}{t:Z.{u}}:
  IsPrefix t (js x)∧Less t (js x)↔∃a∈ao x,t=js a:=by
 obtain⟨w,rfl⟩:=lT t
 rw[zQ,eV]
 constructor
 ·rintro⟨⟨h,h'⟩,Nt⟩
  exact⟨w,an.2 ⟨h',Nt⟩,rfl⟩
 ·rintro⟨a,ha,h⟩
  obtain rfl:=ug h
  exact⟨⟨ay ha,(an.1 ha).1⟩,
   (an.1 ha).2⟩
lemma kI{x:aq.{u}}{t:Z.{u}}:
  IsPrefix t (js x)∧Less (js x) t↔∃a∈aj x,t=js a:=by
 obtain⟨w,rfl⟩:=lT t
 rw[zQ,eV]
 constructor
 ·rintro⟨⟨h,h'⟩,Nt⟩
  exact⟨w,ak.2 ⟨h',Nt⟩,rfl⟩
 ·rintro⟨a,ha,h⟩
  obtain rfl:=ug h
  exact⟨⟨aw ha,(ak.1 ha).1⟩,
   (ak.1 ha).2⟩
lemma AG{L R:Se Z.{u}}{z:aq.{u}}(hz:Between L R (js z))
  (hm:∀w:aq.{u},Between L R (js w)→z.af≤w.af):
  simplest L R=js z:=by
 have h:∃x,Between L R x∧∀y,Between L R y→x.len≤y.len:=by
  refine⟨js z,hz,fun y hy=> ?_⟩
  obtain⟨w,rfl⟩:=lT y
  exact hm w hy
 have hs:simplest L R=So h:=by
  rw[simplest]
  exact Qj h
 obtain⟨w,hw⟩:=lT (simplest L R)
 have h1:Between L R (js w):=by
  rw[hw,hs]
  exact(RX h).1
 have h2:w.af=z.af:=by
  refine PV ?_ (hm w h1)
  have:=(RX h).2 (js z) hz
  rwa[←hs,←hw]at this
 rw[←hw]
 have Ea {x y:aq.{u}} (hx:Between L R (js x)) (hy:Between L R (js y))
   (hb:x.af=z.af) (zU:y.af=z.af):¬x<y:=fun ti=>by
  have yc:=dw hb zU ti
  refine(hm _ ⟨fun l hl=> ?_,fun r hr=> ?_⟩).not_gt yc
  ·exact vU (hx.1 l hl) (lS (bQ (QY x)))
  ·exact vU (lS (bD (QY y))) (hy.2 r hr)
 rcases Qw w z with h' | h' | h'
 ·exact(Ea h1 hz h2 rfl h').elim
 ·rw[h']
 ·exact(Ea hz h1 rfl h2 h').elim
lemma mH{x w:aq.{u}}(hL:∀z∈ao x,z<w)
  (hR:∀z∈aj x,w<z):x.af≤w.af:=by
 conv_lhs=>rw[←aW x]
 exact cS hL hR
lemma sL(x y:aq.{u}):add (js x) (js y)=js (x+y):=by
 have hl (a) (ha:a∈ao x):add (js a) (js y)=js (a+y):=sL a y
 have By (b) (hb:b∈ao y):add (js x) (js b)=js (x+b):=sL x b
 have hr (a) (ha:a∈aj x):add (js a) (js y)=js (a+y):=sL a y
 have va (b) (hb:b∈aj y):add (js x) (js b)=js (x+b):=sL x b
 rw[add]
 refine AG ⟨?_, ?_⟩ fun w hw=>mH (fun z hz=> ?_) fun z hz=> ?_
 ·rintro l (⟨⟨a,h⟩,rfl⟩ | ⟨⟨b,h⟩,rfl⟩)
  ·obtain⟨a,ha,rfl⟩:=mG.1 h
   rw[hl a ha,eV]
   exact Rw (an.1 ha).2 y
  ·obtain⟨b,hb,rfl⟩:=mG.1 h
   rw[By b hb,eV]
   exact Qb (an.1 hb).2 x
 ·rintro l (⟨⟨a,h⟩,rfl⟩ | ⟨⟨b,h⟩,rfl⟩)
  ·obtain⟨a,ha,rfl⟩:=kI.1 h
   rw[hr a ha,eV]
   exact Rw (ak.1 ha).2 y
  ·obtain⟨b,hb,rfl⟩:=kI.1 h
   rw[va b hb,eV]
   exact Qb (ak.1 hb).2 x
 ·rcases dj hz with⟨a,ha,h⟩ | ⟨b,hb,h⟩
  ·refine h.trans_lt (eV.1 ?_)
   rw[←hl a ha]
   exact hw.1 _ (Lt ⟨⟨js a,mG.2 ⟨a,ha,rfl⟩⟩,rfl⟩)
  ·refine h.trans_lt (eV.1 ?_)
   rw[←By b hb]
   exact hw.1 _ (Qa ⟨⟨js b,mG.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
 ·rcases cn hz with⟨a,ha,h⟩ | ⟨b,hb,h⟩
  ·refine(eV.1 ?_).trans_le h
   rw[←hr a ha]
   exact hw.2 _ (Lt ⟨⟨js a,kI.2 ⟨a,ha,rfl⟩⟩,rfl⟩)
  ·refine(eV.1 ?_).trans_le h
   rw[←va b hb]
   exact hw.2 _ (Qa ⟨⟨js b,kI.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
termination_by (x.af,y.af)
decreasing_by
 ·exact P5 _ _ (ay ha)
 ·exact P6 _ (ay hb)
 ·exact P5 _ _ (aw ha)
 ·exact P6 _ (aw hb)
lemma EN(x:aq.{u}):negate (js x)=js (-x):=by
 have hn (s:Z.{u}) (i:rq.{u}):digit (negate s) i=-digit s i:=by
  by_cases h:i<s.len
  ·rw[digit,digit,Qj h,Qj (show i<(negate s).len from h)]
   have hb (b:Bool):(if !b then 1 else -1:ℤ)=-if b then 1 else -1:=by cases b<;>rfl
   exact hb (s.signs ⟨i,h⟩)
  ·rw[digit,digit,QB h,QB (show¬i<(negate s).len from h),neg_zero]
 refine xD fun i=> ?_
 rw[hn,lR,lR,mq]
 simp only[R4]
 split_ifs with h h' h'<;>first | rfl | exact(lt_asymm h h').elim
lemma Fu{a b x y:aq.{u}}(h:0<(x-a)*(y-b)):
  a*y+x*b-a*b<x*y:=by
 rw[←PP]
 convert h using 1
 ring
lemma Fv{a b x y:aq.{u}}(h:(x-a)*(y-b)<0):
  x*y<a*y+x*b-a*b:=by
 rw[←Qu]
 convert h using 1
 ring
lemma Bd(x y:aq.{u}):mul (js x) (js y)=js (x*y):=by
 have Ea (a b) (ha:a∈ao x∨a∈aj x)
   (hb:b∈ao y∨b∈aj y):
   add (add (mul (js a) (js y)) (mul (js x) (js b))) (negate (mul (js a) (js b)))=
    js (a*y+x*b-a*b):=by
  rw[Bd a y,Bd x b,Bd a b,sL,EN,sL,Qp]
 have Oq {a} (h:a∈ao x):0<x-a:=PP.2 (an.1 h).2
 have Os {a} (h:a∈ao y):0<y-a:=PP.2 (an.1 h).2
 have Ot {a} (h:a∈aj x):x-a<0:=Qu.2 (ak.1 h).2
 have Ou {a} (h:a∈aj y):y-a<0:=Qu.2 (ak.1 h).2
 rw[mul]
 refine AG ⟨?_, ?_⟩ fun w hw=>mH (fun z hz=> ?_) fun z hz=> ?_
 ·rintro l (⟨⟨a,h⟩,⟨b,h'⟩,rfl⟩ | ⟨⟨a,h⟩,⟨b,h'⟩,rfl⟩)
  ·obtain⟨a,ha,rfl⟩:=mG.1 h
   obtain⟨b,hb,rfl⟩:=mG.1 h'
   rw[Ea a b (.inl ha) (.inl hb),eV]
   exact Fu (Qq (Oq ha) (Os hb))
  ·obtain⟨a,ha,rfl⟩:=kI.1 h
   obtain⟨b,hb,rfl⟩:=kI.1 h'
   rw[Ea a b (.inr ha) (.inr hb),eV]
   exact Fu (R6 (Ot ha) (Ou hb))
 ·rintro l (⟨⟨a,h⟩,⟨b,h'⟩,rfl⟩ | ⟨⟨a,h⟩,⟨b,h'⟩,rfl⟩)
  ·obtain⟨a,ha,rfl⟩:=mG.1 h
   obtain⟨b,hb,rfl⟩:=kI.1 h'
   rw[Ea a b (.inl ha) (.inr hb),eV]
   exact Fv (TU (Oq ha) (Ou hb))
  ·obtain⟨a,ha,rfl⟩:=kI.1 h
   obtain⟨b,hb,rfl⟩:=mG.1 h'
   rw[Ea a b (.inr ha) (.inl hb),eV]
   exact Fv (SX (Ot ha) (Os hb))
 ·rcases nH hz with⟨a,ha,b,hb,h⟩ | ⟨a,ha,b,hb,h⟩
  ·refine h.trans_lt (eV.1 ?_)
   rw[←Ea a b (.inl ha) (.inl hb)]
   exact hw.1 _ (Lt ⟨⟨js a,mG.2 ⟨a,ha,rfl⟩⟩,⟨js b,mG.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
  ·refine h.trans_lt (eV.1 ?_)
   rw[←Ea a b (.inr ha) (.inr hb)]
   exact hw.1 _ (Qa ⟨⟨js a,kI.2 ⟨a,ha,rfl⟩⟩,⟨js b,kI.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
 ·rcases m5 hz with⟨a,ha,b,hb,h⟩ | ⟨a,ha,b,hb,h⟩
  ·refine(eV.1 ?_).trans_le h
   rw[←Ea a b (.inl ha) (.inr hb)]
   exact hw.2 _ (Lt ⟨⟨js a,mG.2 ⟨a,ha,rfl⟩⟩,⟨js b,kI.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
  ·refine(eV.1 ?_).trans_le h
   rw[←Ea a b (.inr ha) (.inl hb)]
   exact hw.2 _ (Qa ⟨⟨js a,kI.2 ⟨a,ha,rfl⟩⟩,⟨js b,mG.2 ⟨b,hb,rfl⟩⟩,rfl⟩)
termination_by (x.af,y.af)
decreasing_by
 ·exact P5 _ _ (ha.elim ay aw)
 ·exact P6 _ (hb.elim ay aw)
 ·exact P5 _ _ (ha.elim ay aw)
end Br
section
open OMA.S_opg_length_of_surreal_product (naturalProduct Less digit)
open aq
open scoped Classical
namespace Br
def p(x:Z.{u}):rq.{u}→ rq.{u}:=S fun i=>if digit x i=1 then 1 else 0
def JU(x:Z.{u})(i:rq.{u}):Z.{u}:=⟨i,fun j=>decide (digit x j=1)⟩
def L(R:Z.{u}→Prop)(x:Z.{u})(k:rq.{u}):rq.{u}:=
 1+S (fun i=>if digit x i=1∨R (JU x i)then AC^(p x i+1)else 0) x.len+
  AC^p x x.len*(k-1)
lemma yf{x:aq.{u}}{i:rq.{u}}:
  digit (js x) i=1↔ab x (Uf i)<x:=by
 rw[lR]
 split_ifs<;>simp_all
lemma H9{x:aq.{u}}{i:rq.{u}}(hi:i≤x.af.val):
  JU (js x) i=js (ab x (Uf i)):=by
 apply xD
 intro j
 rw[sK]
 by_cases h:j< i
 ·rw[QV (show Uf j<Uf i from h),digit,Qj (show j<(JU (js x) i).len from h)]
  have h':j<(js x).len:=h.trans_le hi
  have:=uf h'
  simp only[JU,decide_eq_true_eq]
  split_ifs with h₁
  ·exact h₁.symm
  ·rw[digit,Qj h']at h₁⊢
   split_ifs at h₁⊢
   ·exact(h₁ rfl).elim
   ·rfl
 ·rw[QM (show¬Uf j<Uf i from h),kY (Qg h)]
lemma IU{x:aq.{u}}{i:rq.{u}}(hi:i≤x.af.val):
  p (js x) i=(ax (ab x (Uf i))).val:=by
 rw[fA x (show Uf i≤x.af from hi),p,
  H8 (fun i=>digit (js x) i=1)]
 exact(OrderIso.setCongr {j:i.ToType | digit (js x) j.toOrd.1=1}
  {j:i.ToType | ab x (Uf j.toOrd.1)<x}
  (RA fun j=>yf)).toRelIsoLT.ordinalType_congr
lemma FT (x:aq.{u}):p (js x) (js x).len=(ax x).val:=by
 have:=IU (x:=x) (i:=x.af.val) L2
 rwa[Uy,aZ]at this
lemma IV{C x:aq.{u}}{R:Z.{u}→Prop}(hR:∀w,R (js w)↔w≤C)(k:rq.{u}):
  L R (js x) k=
   (aO C x).val+((Ud (ax x))).val*(k-1):=by
 rw[L,FT,aa.ox,fZ,eH,
  BT (fun i=>digit (js x) i=1∨R (JU (js x) i))]
 congr 2
 have he (i:x.af.val.ToType):(digit (js x) i.toOrd.1=1∨R (JU (js x) i.toOrd.1))↔
   (ab x (Uf i.toOrd.1)<x∨
     ab x (Uf i.toOrd.1)≤C):=by
  rw[yf,H9 (RF i.toOrd.2),hR]
 rw[Ul]
 congr 1
 refine Ordinal.jT _ _ (OrderIso.setCongr _ _ (RA he)) fun i=> ?_
 rw[Qt,Qt,IU (RF i.1.toOrd.2),aa.ox,
  Ul,aa.pj]
 rfl
end Br
end
section
open OMA.S_opg_length_of_surreal_product (naturalProduct Less digit add mul)
open aq
open scoped Classical Ordinal
namespace Br
def Ia(H w:aq.{u}):Prop:=
 H.support⊆IR w∧(H.coeff w:aq.{u}).af<Uf AC
lemma BV(X:aq.{u})(V:Se aq.{u})[Sm.{u} V]:
  ∃A:aq.{u}→aq.{u},∀a,a<A a∧
   aK (X.al a) a=aO (A a) a∧
   ∀b∈V,∀v∈aj (a+b),
    Ia (X.al a) (v-b)↔v-b≤A a:=by
 have Ea (a:aq.{u}):∃A:aq.{u},a<A∧
   aK (X.al a) a=aO A a∧
   ∀b∈V,∀v∈aj (a+b),
    Ia (X.al a) (v-b)↔v-b≤A:=by
  let U:Se aq.{u}:=aj a∪
   ⋃b:V,(fun v↦v-b.1)'' aj (a+b.1)
  have hU:U⊆If a:=by
   intro u hu
   rcases hu with hu | hu
   ·exact(ak.mp hu).2
   ·obtain⟨b,v,hv,rfl⟩:=Tb.1 hu
    exact Q8.mpr (ak.mp hv).2
  obtain⟨A,h,hA⟩:=qw (X.al a) a U hU
  exact⟨A,h,cd _ a A fun w hw↦hA w (Lt hw),
   fun b hb v hv=>hA _ (Qa (Tb.2 ⟨⟨b,hb⟩,v,hv,rfl⟩))⟩
 choose A hA using Ea
 exact⟨A,hA⟩
lemma FU{τ:ℝ}(gG:0<τ)(pL:Tr ℚ τ)(x y:aq.{u})
  {A B:aq.{u}→aq.{u}}
  (hA:∀a,a<A a∧aK ((aC τ x).al a) a=
    aO (A a) a∧∀b∈y.support,∀v∈aj (a+b),
     Ia ((aC τ x).al a) (v-b)↔v-b≤A a)
  (hB:∀a,a<B a∧aK ((aC τ y).al a) a=
    aO (B a) a∧∀b∈x.support,∀v∈aj (a+b),
     Ia ((aC τ y).al a) (v-b)↔v-b≤B a)
  {a b:aq.{u}}(ha:a∈x.support)(hb:b∈y.support):
  aK
   ((aC τ x*aC τ y).al
   (a+b)) (a+b)≤aO (min (A a+b) (a+B b)) (a+b):=by
 obtain⟨C,_,hC,IW⟩:=cm
  ((aC τ x * aC τ y).al
    (a+b)) (a+b)
 have Ib:C≤ min (A a+b) (a+B b):=by
  rcases hC with rfl | hC
  ·exact le_min (QX (hA a).1.le L2) (QX L2 (hB b).1.le)
  ·have mw:=(IW C hC).mpr L2
   have Fs:=ie gG pL x y hb
    (ak.mp hC).2 mw
   have JV:=ie gG pL y x ha
    (a:=b) (v:=C) (by simpa only[P7]using(ak.mp hC).2)
    (by simpa only[PX,P7]using mw)
   have Nu:C-b≤A a:=((hA a).2.2 b hb C hC).mp Fs
   have Nv:C-a≤B b:=((hB b).2.2 a ha C (by rwa[P7])).mp JV
   exact le_min (sub_le_iff_le_add.mp Nu)
    (by simpa only[P7]using sub_le_iff_le_add.mp Nv)
 rw[cd _ _ C IW]
 exact wx (a+b) Ib
lemma FV(H s C:aq.{u})(r t:ℝ)(hr:r≠0)(ht:t≠0)
  (h:aK H s≤aO C s):
  a5 H s (r*t)≤Uf ((aO C s).val+
   ((Ud (ax s))).val * (min AC (naturalProduct (r : aq.{u}).af.val
     (t:aq.{u}).af.val)-1)):=by
 rw[bk H s (mul_ne_zero hr ht)]
 apply Uf.monotone
 apply QX (Uk.monotone h)
 apply RR
 apply Ordinal.sub_le.mpr
 refine Sk ?_ (Ordinal.le_add_sub _ _)
 refine le_min (Uk.monotone (bu _)) ?_
 have xr:((r*t:ℝ):aq.{u}).af≤
   (r:aq.{u}).af*(t:aq.{u}).af:=by
  simpa only[Uu]using rG.{u} r t
 have:=zP (r:aq.{u}).af.val (t:aq.{u}).af.val
 rw[Uy,Uy]at this
 rw[←this]at xr
 exact Uf.le_iff_le.mp xr
def ix(x:aq.{u}):x.aH.aG.ToType≃x.support:=
 AP.symm.toEquiv |>.trans x.aH.gH.toEquiv |>.trans
  (Equiv.subtypeEquivRight (fun s↦by rw[bG]))
lemma rg(x:aq.{u}):StrictAnti (fun i↦(ix x i).1):=by
 intro i j hij
 exact x.aH.cT (AP.symm.strictMono hij)
lemma xx(w:aq.{u}):
  w.af=Uf (typeLT (Σₗ i:w.aH.aG.ToType,
   (a5 (w.al (ix w i).1) (ix w i).1
     (w.coeff (ix w i).1)).val.ToType)):=
 q7 w
end Br
end
section
open OMA.S_opg_length_of_surreal_product (naturalProduct Less digit add mul)
open aq
open scoped Classical Ordinal
namespace Br
lemma D4{τ:ℝ}(gG:0<τ)(pL:Tr ℚ τ)(x y:aq.{u}):
  ∃(K:Type u) (_:L1 K) (_:We K)
   (f:K→x.aH.aG.ToType×y.aH.aG.ToType),
   (∀k l,f k≤f l→k≤l)∧
   (x*y).af≤Uf (typeLT (Σₗ k:K,(a5
      ((aC τ x * aC τ y).al
        ((ix x (f k).1).1+(ix y (f k).2).1)) ((ix x (f k).1).1+(ix y (f k).2).1)
      ((aC τ x).coeff (ix x (f k).1).1 *
        (aC τ y).coeff (ix y (f k).2).1)).val.ToType)):=by
 let X:=aC τ x
 let Y:=aC τ y
 let Z:=X*Y
 let S:=Z.aH.aG.ToType
 let ez:=ix Z
 let A (s:S):=ag.c2
  x.aH y.aH (ez s).1
 let n (s:S):=Fintype.card (A s)
 let E (s:S):Fin (n s)≃(A s):=(Fintype.equivFin (A s)).symm
 let K:=Σₗ s:S,Fin (n s)
 have A4 (s:S) (i:Fin (n s)):
   (E s i).1.1∈x.support∧(E s i).1.2∈y.support∧
     (E s i).1.1+(E s i).1.2=(ez s).1:=by
  simpa only[bG]using
   (ag.fy _ _ _ _).mp (E s i).2
 let f (k:K):x.aH.aG.ToType×y.aH.aG.ToType:=
  ((ix x).symm ⟨(E (AE k).1 (AE k).2).1.1, (A4 _ _).1⟩,
    (ix y).symm ⟨(E (AE k).1 (AE k).2).1.2,(A4 _ _).2.1⟩)
 have J9 (k:K):(ix x (f k).1).1=(E (AE k).1 (AE k).2).1.1:=by
  simp[f]
 have Il (k:K):(ix y (f k).2).1=(E (AE k).1 (AE k).2).1.2:=by
  simp[f]
 have s8 (k:K):(ix x (f k).1).1+(ix y (f k).2).1=(ez (AE k).1).1:=by
  rw[J9,Il]
  exact(A4 _ _).2.2
 have LF:SQ f:=by
  rintro⟨s,i⟩ ⟨t,j⟩ h
  have F7:s=t:=by
   apply ez.injective
   apply Sy
   exact(s8 (H4 ⟨s,i⟩)).symm.trans
    ((H3 (fun p : _ × _ ↦ (ix x p.1).1 + (ix y p.2).1) h).trans
      (s8 (H4 ⟨t,j⟩)))
  subst t
  have hij:i=j:=by
   apply(E s).injective
   apply Sy
   apply Prod.ext
   ·exact(J9 (H4 ⟨s,i⟩)).symm.trans
     ((H3 (fun p:_×_↦(ix x p.1).1) h).trans (J9 (H4 ⟨s,j⟩)))
   ·exact(Il (H4 ⟨s,i⟩)).symm.trans
     ((H3 (fun p:_×_↦(ix y p.2).1) h).trans (Il (H4 ⟨s,j⟩)))
  exact H3 (fun i:Fin (n s)↦(H4 ⟨s,i⟩:K)) hij
 have G7 (k l:K) (h:f k≤f l):k≤l:=by
  have hx:=rg x
  have hy:=rg y
  have hz:=rg Z
  rcases h.1.lt_or_eq with h₁ | h₁
  ·have hh:(ez (AE l).1).1<(ez (AE k).1).1:=by
    rw[←s8,←s8]
    exact Tv (hx h₁) (hy.antitone h.2)
   exact Si _ _ (hz.lt_iff_gt.mp hh)
  ·rcases h.2.lt_or_eq with h₂ | h₂
   ·have hh:(ez (AE l).1).1<(ez (AE k).1).1:=by
     rw[←s8,←s8]
     exact S0 (hx.antitone h.1) (hy h₂)
    exact Si _ _ (hz.lt_iff_gt.mp hh)
   ·exact(LF (Prod.ext h₁ h₂)).le
 refine⟨K,Q5,Q5,f,G7, ?_⟩
 refine(qh
  (jU gG pL x y)).trans ?_
 change Z.af≤_
 rw[xx Z]
 apply Uf.monotone
 let c (s:S):=a5 (Z.al (ez s).1) (ez s).1 (Z.coeff (ez s).1)
 let q (k:K):=a5 (Z.al ((ix x (f k).1).1+(ix y (f k).2).1))
  ((ix x (f k).1).1+(ix y (f k).2).1) (X.coeff (ix x (f k).1).1*Y.coeff (ix y (f k).2).1)
 have LG (s:aq.{u}):
   ag.c2 X.aH Y.aH s=
   ag.c2 x.aH y.aH s:=by
  apply ag.f3
  ·simp only[X,bG,bB gG]
  ·simp only[Y,bG,bB gG]
 have hc (s:S):c s≤Uf (typeLT (Σₗ i:Fin (n s),
   (q (H4 ⟨s,i⟩)).val.ToType)):=by
  have eW:Z.coeff (ez s).1=∑i,X.coeff (E s i).1.1*Y.coeff (E s i).1.2:=by
   change(X*Y).coeff _=_
   rw[coeff_mul,LG]
   calc
    _=∑q:A s,X.coeff q.1.1*Y.coeff q.1.2:=(Finset.sum_coe_sort _ _).symm
    _=_:=(Equiv.sum_comp (E s) (fun q↦X.coeff q.1.1*Y.coeff q.1.2)).symm
  have hq (i:Fin (n s)):a5 (Z.al (ez s).1) (ez s).1
    (X.coeff (E s i).1.1*Y.coeff (E s i).1.2)=q (H4 ⟨s,i⟩):=by
   dsimp only[q]
   rw[s8,J9,Il]
   rfl
  have:=q6 (Z.al (ez s).1) (ez s).1
   fun i=>X.coeff (E s i).1.1*Y.coeff (E s i).1.2
  rw[←eW]at this
  exact this.trans (le_of_eq (H3 (fun p:Fin (n s)→aa.{u}↦
   Uf (typeLT (Σₗ i:Fin (n s),(p i).val.ToType))) (funext hq)))
 have hE (s:S):RZ ((· <· :(c s).val.ToType→_→Prop)↪r
   (· <· :(Σₗ i:Fin (n s),(q (H4 ⟨s,i⟩)).val.ToType)→_→Prop)):=by
  apply Ordinal.type_le_iff'.mp
  simpa only[Qt,Ul]using Uk.monotone (hc s)
 let F (s:S):=Rs (hE s)
 let g:(Σₗ s:S,(c s).val.ToType)→(Σₗ k:K,(q k).val.ToType):=fun z↦
  H4 ⟨H4 ⟨(AE z).1,(AE (F (AE z).1 (AE z).2)).1⟩,
   (AE (F (AE z).1 (AE z).2)).2⟩
 have hg:St g:=by
  rintro⟨s,x⟩ ⟨t,y⟩ h
  change Sigma.Lex ((· <·):S→_→Prop)
   (fun s (x y:(c s).val.ToType)↦x<y) ⟨s,x⟩ ⟨t,y⟩at h
  cases h with
  | left x y h=>exact Si _ _ (Si _ _ h)
  | @right s x y h=>
   have hg:St (fun z:(Σₗ i:Fin (n s),(q (H4 ⟨s,i⟩)).val.ToType)↦
     (H4 ⟨H4 ⟨s,(AE z).1⟩,(AE z).2⟩:
       Σₗ k:K,(q k).val.ToType)):=by
    rintro⟨i,a⟩ ⟨j,b⟩ hab
    change Sigma.Lex ((· <·):Fin (n s)→_→Prop)
     (fun i (a b:(q (H4 ⟨s,i⟩)).val.ToType)↦a<b) ⟨i,a⟩ ⟨j,b⟩at hab
    cases hab with
    | left a b hij=>exact Si _ _ (Sg _ _ hij)
    | right a b hab=>exact Sg _ _ hab
   exact hg ((F s).map_rel_iff.mpr h)
 exact(Re g hg).ordinal_type_le
end Br
end
section
open OMA.S_opg_length_of_surreal_product (naturalProduct Less digit add mul)
open aq
open scoped Classical Ordinal
namespace Br
lemma yV{α:Type*}{o:rq.{u}}(i:o.ToType)(f:o.ToType→α)(z:α):
  (if h:i.toOrd.1<o then f (AP ⟨i.toOrd.1,h⟩)else z)=f i:=by
 have h:i.toOrd.1<o:=i.toOrd.2
 refine(Qj h).trans (H3 f (AP.apply_symm_apply i))
def xe(x:aq.{u})(i:rq.{u}):aq.{u}:=
 if h:i<x.aH.aG then(ix x (AP ⟨i,h⟩)).1 else 0
def xc(x:aq.{u})(i:rq.{u}):ℝ:=
 if i<x.aH.aG then x.coeff (xe x i)else 1
lemma zS(x:aq.{u})(i:x.aH.aG.ToType):
  xe x i.toOrd.1=(ix x i).1:=
 yV i (fun j=>(ix x j).1) 0
lemma BW(x:aq.{u})(i:x.aH.aG.ToType):
  xc x i.toOrd.1=x.coeff (ix x i).1:=by
 have h:i.toOrd.1<x.aH.aG:=i.toOrd.2
 rw[xc,QV h,zS]
lemma LH(x:aq.{u})(i:rq.{u}):xc x i≠0:=by
 rw[xc]
 split_ifs with h
 ·rw[xe,Qj h]
  exact cv.mp (ix x _).2
 ·exact SB
lemma IX(x:aq.{u}){i j:rq.{u}}(h:j< i)(hi:i<x.aH.aG):
  xe x i<xe x j:=by
 rw[xe,xe,Qj hi,Qj (h.trans hi)]
 exact rg x (AP.strictMono h)
def xk(x:aq.{u})(i:rq.{u}):rq.{u}:=
 (xc x i:aq.{u}).af.val
lemma CI(x:aq.{u})(i:rq.{u}):1≤xk x i:=by
 rw[TW]
 intro h
 have:(xc x i:aq.{u}).af=0:=Uk.injective h
 exact LH x i (UX.mp (cK.mp this))
lemma IY(x:aq.{u})(i:rq.{u}):xk x i≤ω:=
 Uk.monotone (bu _)
lemma G8{τ:ℝ}(gG:0<τ)(pL:Tr ℚ τ)(x:aq.{u})
  {A:aq.{u}→aq.{u}}
  (hA:∀a,aK ((aC τ x).al a) a=
    aO (A a) a):
  (js x).len=S (fun i=>L (fun w=>¬Less (js (A (xe x i))) w) (js (xe x i)) (xk x i))
    x.aH.aG:=by
 rw[JT,T]
 change x.af.val=_
 rw[xx,Ul]
 refine Ordinal.jT _ _ (OrderIso.refl _) fun i=> ?_
 rw[Qt,Qt,OrderIso.refl_apply,
  IV (C:=A (xe x i.toOrd.1)) (fun w=>by rw[eV,QF]),xk,BW,zS,
  ←i8 gG pL,
  bk _ _ ?_,hA,bJ pL,
  Ul]
 intro h
 have:=bJ.{u} pL x (ix x i).1
 rw[h,UE,d3,Q0,cK,
  UX]at this
 exact cv.mp (ix x i).2 this
lemma Ap{I:Type u}[L1 I][We I](c d:I→ rq.{u})
  (h:∀i,c i≤d i):typeLT (Σₗ i,(c i).ToType)≤typeLT (Σₗ i,(d i).ToType):=by
 have hE (i:I):RZ ((· <· :(c i).ToType→_→Prop)↪r
   (· <· :(d i).ToType→_→Prop)):=by
  apply Ordinal.type_le_iff'.mp
  simpa only[Qt]using h i
 let F (i:I):=Rs (hE i)
 let g:(Σₗ i,(c i).ToType)→(Σₗ i,(d i).ToType):=fun z↦H4 ⟨(AE z).1,F _ (AE z).2⟩
 have hg:St g:=by
  rintro⟨i,a⟩ ⟨j,b⟩ h
  cases h with
  | left a b h=>exact Si _ _ h
  | right a b h=>exact Sg _ _ ((F _).map_rel_iff.mpr h)
 exact(Re g hg).ordinal_type_le
lemma PU(x y:Z.{u}):∃(θ η κ:rq.{u}) (a A b B:rq.{u}→Z.{u})
  (k m f g:rq.{u}→ rq.{u}),
  (∀i,Less (a i) (A i)∧1≤k i∧k i≤ω∧∀j< i,i<θ→Less (a i) (a j))∧
  (∀i,Less (b i) (B i)∧1≤ m i∧m i≤ω∧∀j< i,i<η→Less (b i) (b j))∧
  x.len=S (fun i=>L (fun w=>¬Less (A i) w) (a i) (k i)) θ∧
  y.len=S (fun i=>L (fun w=>¬Less (B i) w) (b i) (m i)) η∧
  (∀r<κ,f r<θ∧g r<η∧∀s<κ,f r≤f s→ g r≤g s→ r≤ s)∧
  (mul x y).len≤S (fun r=>L
    (fun w=>¬Less (add (A (f r)) (b (g r))) w∧¬Less (add (a (f r)) (B (g r))) w)
    (add (a (f r)) (b (g r))) (min ω (naturalProduct (k (f r)) (m (g r))))) κ:=by
 obtain⟨x,rfl⟩:=lT x
 obtain⟨y,rfl⟩:=lT y
 obtain⟨τ,gG,pL⟩:=q4
 obtain⟨A,hA⟩:=BV (aC τ x) y.support
 obtain⟨B,hB⟩:=BV (aC τ y) x.support
 obtain⟨K,_,_,f,hf,hK⟩:=D4 gG pL x y
 let κ:=typeLT K
 obtain⟨Nw⟩:=Ordinal.type_eq.1 (Qt κ)
 let e:κ.ToType≃o K:=TH Nw
 let F (r:rq.{u}):rq.{u}:=
  if h:r<κ then(f (e (AP ⟨r,h⟩))).1.toOrd.1 else 0
 let G (r:rq.{u}):rq.{u}:=
  if h:r<κ then(f (e (AP ⟨r,h⟩))).2.toOrd.1 else 0
 have hF (r:κ.ToType):F r.toOrd.1=(f (e r)).1.toOrd.1:=
  yV r (fun j=>(f (e j)).1.toOrd.1) 0
 have hG (r:κ.ToType):G r.toOrd.1=(f (e r)).2.toOrd.1:=
  yV r (fun j=>(f (e j)).2.toOrd.1) 0
 refine⟨x.aH.aG,y.aH.aG,κ,fun i=>js (xe x i),
  fun i=>js (A (xe x i)),fun i=>js (xe y i),fun i=>js (B (xe y i)),xk x,xk y,F,G,
  fun i=>⟨eV.2 (hA _).1,CI x i,IY x i,
   fun j h hi=>eV.2 (IX x h hi)⟩,
  fun i=>⟨eV.2 (hB _).1,CI y i,IY y i,
   fun j h hi=>eV.2 (IX y h hi)⟩,
  G8 gG pL x fun a=>(hA a).2.1,G8 gG pL y fun a=>(hB a).2.1, ?_, ?_⟩
 ·intro r hr
  have Ea (r:rq.{u}) (hr:r<κ):r=(AP ⟨r,hr⟩:κ.ToType).toOrd.1:=by
   simp
  rw[Ea r hr]
  generalize (AP ⟨r,hr⟩:κ.ToType)=r
  refine⟨?_, ?_, ?_⟩
  ·rw[hF];exact(f (e r)).1.toOrd.2
  ·rw[hG];exact(f (e r)).2.toOrd.2
  ·intro s hs
   rw[Ea s hs]
   generalize (AP ⟨s,hs⟩:κ.ToType)=s
   rw[hF,hF,hG,hG]
   intro h₁ h₂
   have:e r≤e s:=hf _ _
    ⟨AP.symm.le_iff_le.mp h₁,AP.symm.le_iff_le.mp h₂⟩
   exact AP.symm.monotone (e.le_iff_le.mp this)
 ·rw[Bd,JT,T]
  change(x*y).af.val≤_
  refine(Uk.monotone hK).trans ?_
  rw[Ul]
  refine(le_of_eq (Ordinal.jT _ _ e fun r=>rfl).symm).trans ?_
  refine Ap (fun r=>_) (fun r=>_) fun r=> ?_
  rw[hF,hG]
  beta_reduce
  rw[zS,zS,xk,xk,BW,BW]
  set i:=(f (e r)).1
  set j:=(f (e r)).2
  rw[sL,sL,sL,IV (C:=min (A (ix x i).1+(ix y j).1)
   ((ix x i).1 + B (ix y j).1)) (fun w => by
     rw[eV,eV,QF,QF,le_min_iff])]
  have xW (z:aq.{u}) (i:z.aH.aG.ToType):
    (aC τ z).coeff (ix z i).1≠0:=by
   intro h
   have:=bJ.{u} pL z (ix z i).1
   rw[h,UE,d3,Q0,cK,
    UX]at this
   exact cv.mp (ix z i).2 this
  have:=FV _ _ _ _ _ (xW x i) (xW y j)
   (FU gG pL x y hA hB (ix x i).2 (ix y j).2)
  rw[bJ pL,
   bJ pL]at this
  exact Uk.monotone this
lemma h2:OMA.R_opg_length_of_surreal_product_R1.H2:=by
 unfold OMA.R_opg_length_of_surreal_product_R1.H2
 intro S p JU L
 have hS:S=Br.S:=rfl
 have hL:L=Br.L:=rfl
 clear_value S L
 subst hS hL
 exact PU
end Br
end
end
theorem OMA.solution:OMA.R_opg_length_of_surreal_product_R1.H2:=
  Br.h2
