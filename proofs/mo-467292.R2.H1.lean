import OMAReductions.R_mo_467292_R2

-- Credit: @laurilehtinen
-- Attribution: Follows Yang, Liu, Li, and Deng (arXiv:2611.19809) and OpenAI (2026), formalized independently in Lean 4.33.1.
namespace MO467292
open scoped Matrix BigOperators ComplexConjugate
open AddSubmonoidClass renaming coe_finsetSum->C1
open Bool renaming and_eq_true->AU,false_eq_true->CW,eq_false_iff->DS,or_eq_true->EI,true_and->EK,and_false->F3,false_or->GB,or_false->G4,and_true->G5,false_and->HX,not_true->JF
open Complex renaming I->BJ,star_def->CF,re_sum->CZ,re_ofReal_mul->DI,re->DL,mul_re->DX,normSq->D5,normSq_eq_norm_sq->EB,add_re->FR,real_smul->FT,ofReal_re->FU,mul_conj->F4,normSq_apply->F9,zero_re->GD,conj_re->GE,ext->GW,I_mul_I->HB,conj_I->HO,ofReal_im->IB,ofReal_intCast->JC,abs_re_le_norm->JD,normSq_nonneg->JI,conj_ofReal->JV
open Equiv renaming Perm->AV,swap_apply_of_ne_of_ne->BE,swap->BR,swap_apply_left->CY,trans_apply->C4,prod_comp->DC,coe_fn_mk->EY,ofBijective->FZ,swap_apply_right->F1,sum_comp->GU,symm_apply_apply->JM
open EuclideanSpace renaming inner_eq_star_dotProduct->EU
open Fin renaming ext->CB,val->DA,val_ne_of_ne->D7,sum_univ_eq_sum_range->EJ,prod_univ_three->ET,sum_univ_six->EW,sum_univ_def->FI,val_zero->GS,prod_univ_two->G8,rev->HK,sum_univ_succ->IT,val_two->I0,val_one->I1,isValue->I2,mk_one->JA,zero_eta->JW
open Finset renaming sum_congr->V,mul_sum->A0,mem_univ->A3,sum_comm->BB,mem_filter->BH,univ->BI,prod_congr->BN,sum_const->BY,sum_add_distrib->B1,sum_const_zero->B8,sum_mul->B9,prod_mul_distrib->CG,sum_eq_zero->CI,sum_sub_distrib->CM,card_univ->CO,sum_range_succ->DJ,mem_erase->DN,Ico->DP,mem_image_of_mem->D0,range->D4,mem_range->EN,sum_insert->E5,sum_bij->E7,mem_image->FA,prod_ite_eq'->FF,card_bij->FL,sum_ite_eq'->FM,subset_univ->GP,sum_eq_multiset_sum->GR,abs_sum_le_sum_abs->GY,sum_ite_eq->G0,smul_sum->HF,sum_ite->HR,sum_ite_irrel->HW,prod_eq_one->H8,sum_nonneg->IE,sum_le_sum->IF,mem_insert->IG,sum_eq_zero_iff_of_nonneg->IH,range_val->IN,prod_comm->IP,eq_of_subset_of_card_le->IR,card_image_of_injective->IS,card_union_of_disjoint->IU,sum_le_sum_of_subset->IZ,mem_Ico->I5,card_erase_of_mem->I9,disjoint_filter->JG,sum_range_one->JT,single_le_sum->JU,induction_on->JY,card_le_univ->JZ
open Fintype renaming card->AY,card_fin->B2,linearIndependent_iff->DG,sum_prod_type->EZ,sum_equiv->FS,sum_prod_type'->FV,sum_option->H3
open Function renaming comp_apply->CX,update->C9,Injective->ES,iterate_succ_apply'->EX,update_of_ne->F0,update_self->HJ,Surjective->HV,Bijective->JS
open Int renaming mul->DZ,dvd_of_emod_eq_zero->FX,ediv_mul_cancel->GO,units_eq_one_or->IA,add->J4
open LieAlgebra renaming ad->FY,ad_apply->HI
open LinearMap renaming trace_eq_matrix_trace->DQ,finrank_range_add_finrank_ker->E0,trace->F8,ext->GT,toMatrix_apply->GV,comp_apply->HG,ker->HQ,coe_mk->H9
open List renaming getD_eq_getElem->AT,all_eq_true->AX,range->A4,foldl_cons->A7,getElem_mem->BA,mem_cons->BF,map_cons->BK,mem_range->BM,getD_eq_default->BO,getD_cons_zero->BP,getD_cons_succ->BQ,sum_cons->BS,getElem_map->BW,getElem_of_mem->BX,mem_cons_of_mem->B0,mem_map->CA,length_cons->CD,getElem_range->CJ,nodup_cons->CT,not_mem_nil->CU,mem_toFinset->CV,map_nil->C5,replicate->DB,zip_cons_cons->DD,contains_iff_mem->DK,mem_flatMap->DO,sum_nil->DR,length_replicate->DW,finRange->DY,lookup_cons->D6,mem_replicate->D8,Perm->EG,range_succ->EH,length_flatMap->EO,foldl_nil->EQ,length_take->ER,getD_nil->E2,mem_finRange->E6,zip->E9,contains_eq_mem->FB,ext_getElem->FE,getElem_append_left->FN,map_append->FO,length_map->FP,filter_cons->GA,sum_append->GK,toFinset_card_of_nodup->GQ,length_eraseIdx_of_lt->GX,getElem_append_right->G1,length_set->HM,length_nil->HN,mem_of_mem_erase->HU,filterMap_cons->H7,map_map->II,any_eq_true->IV,foldr_cons->I4,getD_eq_getElem?_getD->I8,nodup_map_iff_inj_on->JB,any_cons->JE,getElem_set_self->JX,length_range->J1,foldl_append->J2,flatMap_cons->J3,cons_append->J5
open List.Nodup renaming getElem_inj_iff->IQ,mem_erase_iff->IX,of_map->JL
open Matrix renaming conjTranspose_apply->BZ,trace_smul->B5,mul_apply->CN,of_apply->CS,cons_val->C0,trace->C2,diag_apply->C3,smul_apply->DH,one_apply->DM,trace_sub->DU,mul_assoc->DV,trace_one->EL,trace_add->EM,star_apply->E4,conjTranspose_mul->FJ,mul_one->FW,trace_mul_comm->F5,sum_apply->F6,add_apply->F7,mul_smul->GF,diagonal->GG,toLin'_apply->GJ,of->GM,one_mul->GN,sub_apply->G7,smul_mul->HD,cons_val_three->HH,mul_sub->HP,cons_val_zero->HS,cons_val_four->HT,cons_val_two->HZ,cons_val_one->H0,trace_zero->ID,trace_sum->IJ,trace_neg->IK,tail_cons->IL,head_cons->IM,star_eq_conjTranspose->IW,sub_mul->I3,conjTranspose_smul->I6,mulVec->I7,diagonal_apply->JK,mulVec_mulVec->JR,zero_apply->J0
open Module renaming finrank->CP,finrank_pi_fintype->FD,finrank_self->HY
open Nat renaming mod->W,div_div_eq_div_mul->AZ,div->A5,add->A6,and_two_pow_sub_one_eq_mod->A8,mod_lt->BC,mul->BG,shiftRight->BL,pow_le_pow_right->BT,testBit_shiftRight->BU,shiftLeft->BV,eq_of_testBit_eq->B3,testBit_lt_two_pow->B4,shiftRight_eq_div_pow->B6,beq->B7,testBit_shiftLeft->CC,mod_eq_of_lt->CE,testBit_and->CK,shiftRight_zero->CL,or_lt_two_pow->CQ,mod_two_eq_zero_or_one->CR,testBit_two_pow_sub_one->C7,testBit_eq_decide_div_mod_eq->C8,testBit_or->DE,shiftLeft_zero->DF,sub->DT,beq_eq->EA,add_mul_div_right->EC,shiftLeft_eq->EV,add_mul_mod_self_right->FC,zero_mul->FG,add_zero->FH,blt->FQ,div_eq_of_lt->GC,one_le_pow->GZ,zero_le->G2,div_one->G3,or_assoc->HL,one_mul->H1,succ_lt_succ_iff->H2,gcd->H4,ble->H5,add_assoc->IC,zero_testBit->IY,dvd_trans->JJ,mul_div_cancel_left->JQ
open Ne renaming symm->E8
open Option renaming map_some->EE,bind_some->G6,map->H6
open Option.some renaming injEq->BD
open Or renaming inr->D3,inl->E1
open Prod renaming fst->EP,snd->HA
open Real renaming sqrt->EF,sq_sqrt->JN
open Submodule renaming eq_top_of_finrank_eq->F2,span->GH,smul_mem->GI,subset_span->G9,sum_mem->JO,add_mem->JP
open Subtype renaming ext->CH,val->ED
open Units renaming val_mul->FK
abbrev J8:=Option
abbrev J9:=Bool
abbrev KA:=List
abbrev C:=Fin
abbrev KD:=Finset
abbrev Q:=@congr_arg
abbrev KF:=@congr_fun
abbrev KG:=@decide_eq_true_eq
abbrev KH:=@beq_iff_eq
abbrev KI:=@of_decide_eq_true
abbrev KJ:=@if_neg
abbrev KK:=@if_pos
abbrev KL:=@lt_of_lt_of_le
abbrev KM:=@true_and
abbrev KN:=@decide_eq_true
abbrev KO:=@beq_self_eq_true
abbrev KP:=@smul_eq_mul
abbrev KQ:=@nsmul_eq_mul
abbrev KR:=@mul_one
abbrev KS:=@add_zero
abbrev KT:=@zero_add
abbrev KU:=@mul_zero
abbrev KV:=@mul_comm
abbrev KW:=@beq_false_of_ne
abbrev KX:=@mul_assoc
abbrev KY:=@decide_true
abbrev KZ:=@one_mul
abbrev K0:=@decide_false
abbrev K1:=@pow_add
abbrev K2:=@pow_zero
abbrev K3:=@absurd
abbrev K4:=@smul_zero
abbrev K5:=@congrArg
abbrev K6:=@sub_zero
abbrev K7:=@star_sum
abbrev K8:=@pow_succ
abbrev K9:=@map_mul
abbrev LA:=@smul_smul
open Finset List Complex Equiv Fintype Function
open Matrix hiding zpow_neg one_zpow inv_zpow
open Bool hiding true_and true_or or_true or_self and_self decide_true decide_false and_true not_not not_or or_false decide_eq_true false_and
open Option hiding or_self
local instance : LieRing (Matrix (Fin 6) (Fin 6) ℂ) := LieRing.ofAssociativeRing
noncomputable local instance : LieAlgebra ℝ (Matrix (Fin 6) (Fin 6) ℂ) := LieAlgebra.ofAssociativeAlgebra
abbrev J:=ℝ
abbrev K:=ℂ
abbrev Z:=Fin 6
abbrev AB:=Fin 3
abbrev AC:=Fin 7
abbrev R:=List Nat
abbrev O:=List Int
abbrev AF:=Complex.I
abbrev AG:=Equiv.Perm
abbrev AP:=Nat×Nat×Nat
abbrev AQ:=Nat×Int
abbrev AR:=Nat×Nat
abbrev bK:=Matrix (C 6) (C 6) K
def dU:LieSubalgebra J bK where
 carrier:={A | star A=-A/\A.trace=0}
 zero_mem':=by simp
 add_mem':=by rintro A B ⟨a,tA⟩ ⟨b,tB⟩;exact ⟨by rw[star_add,a,b,neg_add],by rw[EM,tA,tB,KS]⟩
 smul_mem':=by rintro r A ⟨a,tA⟩;exact ⟨by rw[star_smul,star_trivial,a,smul_neg],by rw[B5,tA,K4]⟩
 lie_mem':=by
  rintro A B ⟨a,_⟩ ⟨b,_⟩;change star (A*B-B*A)=-(A*B-B*A)/\(A*B-B*A).trace=0
  exact ⟨by simp[star_sub,star_mul,a,b,neg_sub],
   by rw[DU,F5,sub_self]⟩
def f6:Submodule J bK where
 carrier:={A | star A=-A}
 zero_mem':=by simp
 add_mem':=by intro A B a b;change star (A+B)=_;rw[star_add,a,b,neg_add]
 smul_mem':=by intro r A a;change star (r • A)=_;rw[star_smul,star_trivial,a,smul_neg]
lemma jT {A:bK} (a:star A=-A):A.trace.re=0:=by
 have h:=Q DL (show star A.trace=-A.trace by rw[<-Matrix.trace_conjTranspose,<-IW,a,IK])
 simp at h;linarith
lemma jJ {A:bK} (h:(star A*A).trace.re=0):A=0:=by
 simp only[C2,C3,CN,E4,CZ,CF] at h
 have a:∀ i j:Z,0<=((starRingEnd K) (A j i)*A j i).re:=λi j=>by
  have:((starRingEnd K) (A j i)*A j i).re=(A j i).re^2+(A j i).im^2:=by simp[DX];ring
  rw[this];positivity
 have b:=(IH λi _=>IE λj _=>a i j).mp h
 ext j i
 have hj:(A j i).re^2+(A j i).im^2=0:=by
  simpa [DX,sq] using
   (IH λk _=>a i k).mp (b i (A3 i)) j (A3 j)
 exact GW (show (A j i).re=0 by nlinarith [sq_nonneg (A j i).re,sq_nonneg (A j i).im])
  (show (A j i).im=0 by nlinarith [sq_nonneg (A j i).re,sq_nonneg (A j i).im])
lemma e9 (H:LieSubalgebra J dU) [H.IsCartanSubalgebra] :
 IsLieAbelian H:=by
 have e:∀ x y:H,∀ k:ℕ,(FY J H x)^[k] y=0->⁅x,y⁆=0:=by
  intro x y
  have a:∀ z:H,⁅x,⁅x,z⁆⁆=0->⁅x,z⁆=0:=λz i=>by
   have j:star (x.1.1:bK)=-x.1.1:=x.1.2.1;have ha:star (⁅x,z⁆.1.1:bK)=-(⁅x,z⁆.1.1:bK):=⁅x,z⁆.1.2.1
   have n:(x.1.1*⁅x,z⁆.1.1 - ⁅x,z⁆.1.1*x.1.1:bK)=0:=by change (⁅x,⁅x,z⁆⁆.1.1:bK)=0;rw[i];rfl
   apply CH;apply CH;apply jJ
   have o:(star (x.1.1*z.1.1-z.1.1*x.1.1)*(⁅x,z⁆.1.1:bK)).trace =
    -(star z.1.1*(x.1.1*⁅x,z⁆.1.1 - ⁅x,z⁆.1.1*x.1.1)).trace:=by
    have l:star (x.1.1*z.1.1-z.1.1*x.1.1)*⁅x,z⁆.1.1 =
     -(star z.1.1*(x.1.1*⁅x,z⁆.1.1))+x.1.1*(star z.1.1*⁅x,z⁆.1.1):=by
     rw[star_sub,star_mul,star_mul,j];noncomm_ring
    rw[l,EM,IK,F5 x.1.1,DV,HP,DU];ring
   change (star (x.1.1*z.1.1-z.1.1*x.1.1)*(⁅x,z⁆.1.1:bK)).trace.re=0;rw[o,n,Matrix.mul_zero,ID,neg_zero,GD]
  intro k;induction k with
  | zero=>intro g;simp at g;rw[g,lie_zero]
  | succ k f=>
   intro d;cases k with
   | zero=>simpa [HI] using d
   | succ m=>rw[EX,EX] at d;exact f (by rw[EX];simpa [HI] using a _ (by simpa [HI] using d))
 constructor;intro x y
 obtain ⟨k,d⟩:=LieModule.IsNilpotent.nilpotent J H H
 have b:∀ m:ℕ,(FY J H x)^[m] y∈LieModule.lowerCentralSeries J H H m:=by
  intro m;induction m with
  | zero=>simp[LieModule.lowerCentralSeries_zero]
  | succ m f=>rw[EX,LieModule.lowerCentralSeries_succ];exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) f
 have h:=b k;rw[d] at h;exact e x y k h
def jR:bK→ₗ[K] bK→ₗ[K] bK where
 toFun A:=
  { toFun:=λAA=>A*AA-AA*A
    map_add':=λ_ _=>by noncomm_ring
    map_smul':=λ_ _=>by simp[smul_sub] }
 map_add' _ _:=by ext AA i j;simp only[H9,AddHom.coe_mk,LinearMap.add_apply,add_mul,mul_add,G7,F7];ring
 map_smul' _ _:=by ext AA i j;simp only[H9,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply,HD,GF,G7,DH,KP];ring
lemma iL (X Y:bK) (k:X.trace=0) (g:Y.trace=0) :
 F8 K bK ((jR X).comp (jR Y))=12*(X*Y).trace:=by
 let b:Module.Basis (Z×Z) K bK:=
  { repr:=
     { toFun:=λA=>Finsupp.equivFunOnFinite.symm λp=>A p.1 p.2
       invFun:=λf=>GM λi j=>f (i,j)
       left_inv:=λ_=>by ext;simp
       right_inv:=λ_=>by ext ⟨_,_⟩;simp
       map_add':=λ_ _=>by ext ⟨_,_⟩;simp
       map_smul':=λ_ _=>by ext ⟨_,_⟩;simp } }
 rw[DQ K b,C2]
 have l:∀ p:Z×Z,LinearMap.toMatrix b b ((jR X).comp (jR Y)) p p =
  (X*Y) p.1 p.1-X p.1 p.1*Y p.2 p.2-Y p.1 p.1*X p.2 p.2+(Y*X) p.2 p.2:=by
  rintro ⟨i,j⟩;rw[GV]
  have e:b (i,j)=GM λr c=>if r=i/\c=j then (1:K) else 0:=by
   ext r c;change (Finsupp.single (i,j) (1:K)) (r,c)=_;simp[Finsupp.single_apply,Prod.mk.injEq,eq_comm]
  change (((jR X).comp (jR Y)) (b (i,j))) i j=_;rw[e];change (X*(Y*_-_*Y)-(Y*_-_*Y)*X) i j=_;simp only[HP,I3,G7,CN,CS,mul_ite,KR,KU,ite_mul,KZ,zero_mul,ite_and,FM,A3,↓reduceIte,HW,B8];ring
 simp_rw[C3,l];rw[EZ];simp only[B1,CM]
 have m:∑ i:Z,∑ _j:Z,(X*Y) i i=6*(X*Y).trace:=by simp[C2,A0]
 have d:∑ i:Z,∑ j:Z,X i i*Y j j=X.trace*Y.trace:=by simp only[C2,C3,B9,A0];exact BB
 have h:∑ i:Z,∑ j:Z,Y i i*X j j=Y.trace*X.trace:=by simp only[C2,C3,B9,A0];exact BB
 have a:∑ _i:Z,∑ j:Z,(Y*X) j j=6*(Y*X).trace:=by change ∑ _i:Z,(Y*X).trace=_;simp[KQ]
 rw[m,d,h,a,k,g,F5 Y X];ring
lemma gO (X Y:dU) :
 killingForm J dU X Y=12*((X.1:bK)*(Y.1:bK)).trace.re:=by
 let f:bK→ₗ[K] bK:=(jR X.1).comp (jR Y.1)
 have AE:∀ A∈f6,f A∈f6:=λA F=>by
  have G:star (Y.1*A-A*Y.1)=-(Y.1*A-A*Y.1):=by rw[star_sub,star_mul,star_mul,show star A=-A from F,Y.2.1];noncomm_ring
  change star (X.1*(Y.1*A-A*Y.1)-(Y.1*A-A*Y.1)*X.1) =
   -(X.1*(Y.1*A-A*Y.1)-(Y.1*A-A*Y.1)*X.1)
  rw[star_sub,star_mul,star_mul,G,X.2.1];noncomm_ring
 let fU:f6→ₗ[J] f6:=
  { toFun:=λA=>⟨f A.1,AE A.1 A.2⟩
    map_add':=λA B=>CH (f.map_add A.1 B.1)
    map_smul':=λr A=>CH (f.map_smul (r:K) A.1) }
 let bS:=Module.finBasis J dU;let iOne:f6:=⟨BJ • (1:bK),by change star _=_;simp⟩;let a:dU→ₗ[J] f6:={ toFun:=λA=>⟨A.1,A.2.1⟩,map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl }
 let vU:J8 (C (CP J dU))->f6
  | none=>iOne
  | some i=>a (bS i)
 have b:LinearIndependent J vU:=by
  rw[DG];intro g ha
  have L:∑ o,g o • (vU o).1=0:=by simpa [C1] using Q ED ha
  have e:=Q C2 L;rw[ID,H3,EM,IJ] at e;simp only[vU,iOne,a,H9,AddHom.coe_mk,B5,EL,B2] at e
  have D:∑ i,g (some i) • (bS i).1.trace=0:=CI λi _=>by rw[(bS i).2.2,K4]
  rw[D,KS] at e
  have v:g none=0:=by have:=Q Complex.im e;simp at this;linarith
  rw[H3,v,zero_smul,KT] at L;have n:∑ i,g (some i) • bS i=0:=CH (by simpa [vU,a,C1] using L);rintro (_ | i)
  . exact v
  . exact DG.mp bS.linearIndependent (λj=>g (some j)) n i
 have d:⊤<=GH J (Set.range vU):=by
  intro A _;let r:J:=A.1.trace.im/6
  let B:dU:=⟨A.1-r • (BJ • 1),
   by
    change star (A.1-r • (BJ • 1))=-(A.1-r • (BJ • 1));rw[star_sub,star_smul,star_trivial r,A.2,show star (BJ • (1:bK))=-(BJ • 1) from iOne.2,smul_neg,sub_neg_eq_add,neg_sub];abel,
   by rw[DU,B5,B5,EL,B2];exact GW (by simp[jT A.2]) (by simp[r])⟩
  have z:A=a B+r • iOne:=CH (by simp[a,iOne,B]);rw[z];refine JP _ ?_ (GI _ _ (G9 ⟨none,rfl⟩));rw[<-bS.sum_repr B,map_sum]
  exact JO _ λi _=>by
   rw[map_smul];exact GI _ _ (G9 ⟨some i,rfl⟩)
 let bU:=Module.Basis.mk b d
 have t:killingForm J dU X Y=F8 J f6 fU:=by
  change F8 J dU ((FY J dU X).comp (FY J dU Y))=_;rw[DQ J bS,DQ J bU,C2,C2,H3];simp only[C3,GV]
  have h:bU.repr (fU (bU none)) none=0:=by
   have y:fU (bU none)=0:=CH <| by
    change f ((Module.Basis.mk b d none).1)=0;rw[Module.Basis.mk_apply]
    change X.1*(Y.1*(BJ • 1)-(BJ • 1)*Y.1) -
     (Y.1*(BJ • 1)-(BJ • 1)*Y.1)*X.1=0;simp
   rw[y,map_zero,Finsupp.zero_apply]
  rw[h,KT];refine V rfl λi _=>?_
  set g:dU:=(FY J dU X).comp (FY J dU Y) (bS i)
  have w:fU (bU (some i))=a g:=CH <| by change f ((bU (some i)).1)=g.1;rw[show bU (some i)=vU (some i) from Module.Basis.mk_apply b d (some i)];rfl
  have he:a g=∑ j,bS.repr g j • bU (some j):=by
   conv_lhs=>rw[<-bS.sum_repr g,map_sum]
   refine V rfl λj _=>?_
   rw[map_smul,show bU (some j)=vU (some j) from Module.Basis.mk_apply b d (some j)]
  rw[w,he,map_sum];simp[map_smul,Finsupp.single_apply]
 have p:LinearIndependent K (λo=>(bU o).1):=by
  rw[DG];intro c hd;let AH:f6:=∑ o,(c o).re • bU o;let KE:f6:=∑ o,(c o).im • bU o
  have k:AH.1+BJ • KE.1=0:=by
   simp only[AH,KE,C1,HF,<-B1];convert hd using 1
   refine V rfl λo _=>?_
   ext r s
   simp only[F7,DH,FT,KP,Submodule.coe_smul_of_tower]
   have:((c o).re:K)+BJ*((c o).im:K)=c o:=by apply GW<;>simp
   linear_combination (bU o).1 r s*this
  have U:-AH.1+BJ • KE.1=0:=by
   have:=Q star k
   rwa [star_add,star_smul,CF,HO,AH.2,KE.2,star_zero,neg_smul,smul_neg,neg_neg] at this
  have l:KE=0:=CH <| by
   have AS:(2*BJ) • KE.1=0:=by
    ext r s
    have m:(AH.1+BJ • KE.1)+(-AH.1+BJ • KE.1)=0:=(by rw[k,U,KS]);have:=KF (KF m r) s;simp only[F7,Matrix.neg_apply,DH,J0,KP] at this ⊢;linear_combination this
   exact (smul_eq_zero.mp AS).resolve_left (by simp[Complex.I_ne_zero])
  have N:AH=0:=CH (by rwa [l,ZeroMemClass.coe_zero,K4,KS] at k)
  intro o;exact GW
   (DG.mp bU.linearIndependent (λx=>(c x).re) N o)
   (DG.mp bU.linearIndependent (λx=>(c x).im) l o)
 have q:⊤<=GH K (Set.range λo=>(bU o).1):=by
  intro A _
  let AH:f6:=⟨((2:J)⁻¹) • (A-star A),by
   change star _=_;rw[star_smul,star_trivial,star_sub,star_star,<-smul_neg,neg_sub]⟩
  let KE:f6:=⟨(-(2:J)⁻¹) • (BJ • (A+star A)),by
   change star ((-(2:J)⁻¹) • (BJ • (A+star A)))=-((-(2:J)⁻¹) • (BJ • (A+star A)))
   rw[star_smul,star_trivial,star_smul,CF,HO,star_add,star_star,add_comm (star A) A];simp[neg_smul,smul_neg,add_comm]⟩
  have F:A=AH.1+BJ • KE.1:=by
   ext i j;simp only[AH,KE,F7,G7,DH,FT,KP,E4,CF]
   push_cast;linear_combination ((A i j+(starRingEnd K) (A j i))/2)*HB
  have T:∀ AD:f6,AD.1∈GH K (Set.range λo=>(bU o).1):=λAD=>by
   have hb:AD.1=∑ o,((bU.repr AD o:J):K) • (bU o).1:=by
    rw[show AD.1=(∑ o,bU.repr AD o • bU o).1 from Q ED (bU.sum_repr AD).symm,C1]
    exact V rfl λo _=>by ext r s;simp[FT]
   rw[hb];exact JO _ λo _=>GI _ _ (G9 ⟨o,rfl⟩)
  rw[F];exact JP _ (T AH) (GI _ _ (T KE))
 let bC:=Module.Basis.mk p q
 have u:(F8 K bK f).re=F8 J f6 fU:=by
  rw[DQ K bC,DQ J bU,C2,C2,CZ]
  refine V rfl λo _=>?_
  simp only[C3,GV]
  have E:f (bC o)=∑ j,((bU.repr (fU (bU o)) j:J):K) • bC j:=by
   have:f (bC o)=(fU (bU o)).1:=by simp[bC,fU]
   rw[this,show (fU (bU o)).1=(∑ j,bU.repr (fU (bU o)) j • bU j).1 from
    Q ED (bU.sum_repr _).symm,C1]
   exact V rfl λj _=>by ext r s;simp[bC,FT]
  rw[E,map_sum];simp only[map_smul,Module.Basis.repr_self,Finsupp.coe_finsetSum,Finsupp.coe_smul,Finset.sum_apply,Pi.smul_apply,KP,Finsupp.single_apply,mul_ite,KR,KU,FM,A3,↓reduceIte,FU]
 rw[t,<-u,iL X.1 Y.1 X.2.2 Y.2.2];simp
lemma fa :
 ∀ (d:ℕ) {AS:Type*} [NormedAddCommGroup AS] [InnerProductSpace K AS]
  [FiniteDimensional K AS],CP K AS=d->
  ∀ S:Set (AS→ₗ[K] AS),(∀ T∈S,T.IsSymmetric)->
   (∀ T∈S,∀ U∈S,T.comp U=U.comp T)->
   ∃ b:OrthonormalBasis (C d) K AS,
    ∀ T∈S,∀ i:C d,∃ m:J,T (b i)=(m:K) • b i:=by
 intro d;induction d using Nat.strong_induction_on with
 | _ d ha=>
  intro AS _ _ _ o S g f
  by_cases l:∀ T∈S,∃ m:J,T=(m:K) • LinearMap.id
  . exact ⟨(stdOrthonormalBasis K AS).reindex (finCongr o),
     λT a i=>by obtain ⟨m,rfl⟩:=l T a;exact ⟨m,by simp⟩⟩
  . push Not at l;obtain ⟨T₀,hT₀,F⟩:=l
    have n:=g T₀ hT₀
    have AE:0< d:=by
     by_contra hh;have:Subsingleton AS:=Module.finrank_zero_iff.mp (o.trans (by omega));exact F 0 (GT λ_=>Subsingleton.elim _ _)
    let i0:C d:=⟨0,AE⟩;let μ₀:J:=n.eigenvalues o i0;let AW:Submodule K AS:=Module.End.eigenspace T₀ (μ₀:K)
    have t:AW ≠ ⊥:=λhr=>by
     have hg:n.eigenvectorBasis o i0∈AW:=(n.hasEigenvector_eigenvectorBasis o i0).1;rw[hr,Submodule.mem_bot] at hg;have hk:=(n.eigenvectorBasis o).orthonormal.1 i0;rw[hg,norm_zero] at hk;norm_num at hk
    have D:AW ≠ ⊤:=λhp=>F μ₀ <| GT λv=>Module.End.mem_eigenspace_iff.mp (show v∈AW by rw[hp];trivial)
    have hl:0< CP K AW:=by by_contra hh;exact t (Submodule.finrank_eq_zero.mp (by omega))
    have s:CP K AW+CP K AWᗮ=d:=by rw[<-o];exact Submodule.finrank_add_finrank_orthogonal AW
    have hj:0< CP K AWᗮ:=by by_contra hh;exact D (F2 (by omega))
    have q:∀ T∈S,∀ v∈AW,T v∈AW:=λT a v G=>by
     rw[Module.End.mem_eigenspace_iff] at G ⊢;have hi:=Q (λL:AS→ₗ[K] AS=>L v) (f T₀ hT₀ T a);simp only[HG] at hi;rw[hi,G,map_smul]
    have p:∀ T∈S,∀ v∈AWᗮ,T v∈AWᗮ:=λT a v G w hq=>by
     rw[<-g T a w v];exact G (T w) (q T a w hq)
    classical
    let mkR:∀ (U:Submodule K AS),(∀ T∈S,∀ v∈U,T v∈U)->
     ∀ T,T∈S->(U→ₗ[K] U):=λU z T a=>
     { toFun:=λv=>⟨T v.1,z T a v.1 v.2⟩
       map_add':=λu v=>CH (T.map_add u.1 v.1)
       map_smul':=λc v=>CH (T.map_smul c v.1) }
    let SW:={L | ∃ (T:AS→ₗ[K] AS) (h:T∈S),L=mkR AW q T h};let SWo:={L | ∃ (T:AS→ₗ[K] AS) (h:T∈S),L=mkR AWᗮ p T h}
    obtain ⟨E,Y⟩:=ha _ (by omega) rfl SW
     (by rintro _ ⟨T,a,rfl⟩ u v;exact g T a u.1 v.1)
     (by rintro _ ⟨T,a,rfl⟩ _ ⟨U,z,rfl⟩;exact GT λv=>CH (Q (λL:AS→ₗ[K] AS=>L v.1) (f T a U z)))
    obtain ⟨A,I⟩:=ha _ (by omega) rfl SWo
     (by rintro _ ⟨T,a,rfl⟩ u v;exact g T a u.1 v.1)
     (by rintro _ ⟨T,a,rfl⟩ _ ⟨U,z,rfl⟩;exact GT λv=>CH (Q (λL:AS→ₗ[K] AS=>L v.1) (f T a U z)))
    let eIdx:=finSumFinEquiv.trans (finCongr s)
    let fv:C (CP K AW) ⊕ C (CP K AWᗮ)->AS
     | Sum.inl i=>(E i).1
     | Sum.inr j=>(A j).1
    have N:∀ x,‖fv x‖=1:=by rintro (i | j);exact E.orthonormal.1 i;exact A.orthonormal.1 j
    have X:Pairwise λx y=>@inner K _ _ (fv x) (fv y)=0:=by
     rintro (i | j) (i' | j') h
     . exact E.orthonormal.2 λe=>h (Q Sum.inl e)
     . exact (A j').2 _ (E i).2
     . exact inner_eq_zero_symm.mp ((A j).2 _ (E i').2)
     . exact A.orthonormal.2 λe=>h (Q Sum.inr e)
    have he:Orthonormal K fv:=⟨N,X⟩
    let hf:=OrthonormalBasis.mkOfOrthogonalEqBot he <| by rw[Submodule.orthogonal_eq_bot_iff];apply F2;rw[finrank_span_eq_card he.linearIndependent];simp[s,o]
    refine ⟨hf.reindex eIdx,λT a k=>?_⟩
    rw[OrthonormalBasis.reindex_apply];simp[hf]
    cases eIdx.symm k with
    | inl i=>obtain ⟨m,hμ⟩:=Y (mkR AW q T a) ⟨T,a,rfl⟩ i;exact ⟨m,Q ED hμ⟩
    | inr j=>obtain ⟨m,hμ⟩:=I (mkR AWᗮ p T a) ⟨T,a,rfl⟩ j;exact ⟨m,Q ED hμ⟩
lemma iP:CP J dU=35:=by
 let off:={p:Z×Z // p.1< p.2}
 let φ:f6→ₗ[J] (Z->J)×(off->K):=
  { toFun:=λA=>(λi=>(A.1 i i).im,λp=>A.1 p.1.1 p.1.2)
    map_add':=λ_ _=>by ext<;>simp
    map_smul':=λ_ _=>by ext<;>simp }
 have e:JS φ:=⟨
  λA B h=>CH <| by
   ext i j
   rcases lt_trichotomy i j with l | rfl | n
   . exact KF (Q HA h) ⟨(i,j),l⟩
   . have f:=Q DL (KF (KF A.2 i) i);have m:=Q DL (KF (KF B.2 i) i);simp[E4] at f m;exact GW (by linarith) (KF (Q EP h) i)
   . have f:star (A.1 j i)=-A.1 i j:=by simpa [E4] using KF (KF A.2 i) j
     have m:star (B.1 j i)=-B.1 i j:=(by simpa [E4] using KF (KF B.2 i) j);have q:A.1 j i=B.1 j i:=KF (Q HA h) ⟨(j,i),n⟩;exact neg_injective (by rw[<-f,<-m,q]),
  λ⟨d,u⟩=>by
   let M:bK:=GM λi j=>
    if s:i< j then u ⟨(i,j),s⟩
    else if o:j< i then -star (u ⟨(j,i),o⟩)
    else BJ*(d i:K)
   refine ⟨⟨M,by
    ext i j;simp only[M,E4,Matrix.neg_apply,CS]
    rcases lt_trichotomy i j with h | rfl | h
    . simp[h,not_lt_of_gt h]
    . simp[HO]
    . simp[h,not_lt_of_gt h]⟩,by
    ext
    . simp[φ,M]
    . rename_i p;simp[φ,M,p.2]⟩⟩
 have k:CP J f6=36:=by
  rw[(LinearEquiv.ofBijective φ e).finrank_eq,Module.finrank_prod,FD,FD]
  simp[Complex.finrank_real_complex,show AY off=15 by decide]
 let trIm:f6→ₗ[J] J :=
  { toFun:=λA=>A.1.trace.im
    map_add':=λ_ _=>by simp[EM]
    map_smul':=λ_ _=>by simp[B5] }
 have a:HV trIm:=λr=>
  ⟨⟨(r/6:J) • (BJ • (1:bK)),by change star _=_;simp⟩,by
   change ((r/6:J) • (BJ • (1:bK))).trace.im=r;simp[B5,EL,B2]⟩
 have b:HQ trIm ≃ₗ[J] dU:=
  { toFun:=λA=>⟨A.1.1,A.1.2,GW (jT A.1.2) A.2⟩
    invFun:=λA=>⟨⟨A.1,A.2.1⟩,by change A.1.trace.im=0;rw[A.2.2];rfl⟩
    left_inv:=λ_=>rfl,right_inv:=λ_=>rfl
    map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl }
 have g:=E0 trIm;rw[LinearMap.range_eq_top.mpr a,finrank_top,HY,b.finrank_eq,k] at g;omega
structure SevenMUBs where
 U:AC->Matrix (Z) (Z) K
 unitary:∀ r,(U r)ᴴ*U r=1
 unbiased:∀ r s,r≠s->∀ j k:Z,‖((U r)ᴴ*U s) j k‖ ^ 2=(1:J)/6
set_option maxHeartbeats 400000 in
lemma cartanDecomp_to_sevenMUBs (H:AC->LieSubalgebra J dU) (m:∀ i,(H i).IsCartanSubalgebra) (E:∀ i j,i≠j->∀ x∈H i,∀ y∈H j,killingForm J dU x y=0) (Y:DirectSum.IsInternal λi=>(H i).toSubmodule) :
 Nonempty SevenMUBs:=by
 let f:bK->(EuclideanSpace K (Z)→ₗ[K] EuclideanSpace K (Z)):=
  λM=>(WithLp.linearEquiv 2 K (Z->K)).symm.toLinearMap.comp
   ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 K (Z->K)).toLinearMap)
 have D:∀ i:AC,∃ b:OrthonormalBasis (Z) K (EuclideanSpace K (Z)),
  ∀ A∈H i,∀ j:Z,∃ μ:J,f (-BJ • A.1) (b j)=(μ:K) • b j:=by
  intro i;have:=m i;have hx:=e9 (H i);let S:=(λA:H i=>f (-BJ • A.1.1)) '' Set.univ
  have h2:∀ T∈S,T.IsSymmetric:=by
   rintro _ ⟨A,_,rfl⟩ u v
   have h7:(-BJ • A.1.1)ᴴ=-BJ • A.1.1:=by rw[<-IW,star_smul,star_neg,CF,HO,A.1.2.1];simp
   simp only[f,HG,EU,WithLp.linearEquiv_apply,WithLp.linearEquiv_symm_apply,LinearEquiv.coe_coe,GJ];change v.ofLp ⬝ᵥ star ((-BJ • A.1.1) *ᵥ u.ofLp)=((-BJ • A.1.1) *ᵥ v.ofLp) ⬝ᵥ star u.ofLp;rw[Matrix.star_mulVec,h7];simp only[dotProduct,Matrix.vecMul,I7,A0,B9];rw[BB];exact V rfl λ_ _=>V rfl λ_ _=>by ring
  have hq:∀ T∈S,∀ U∈S,T.comp U=U.comp T:=by
   rintro _ ⟨A,_,rfl⟩ _ ⟨B,_,rfl⟩
   have ha:A.1.1*B.1.1=B.1.1*A.1.1:=sub_eq_zero.mp (Q (λz:H i=>z.1.1) (hx.trivial A B))
   refine GT λv=>?_
   simp only[f,HG,LinearEquiv.coe_coe,WithLp.linearEquiv_apply,WithLp.linearEquiv_symm_apply,GJ]
   change WithLp.toLp 2 ((-BJ • A.1.1) *ᵥ ((-BJ • B.1.1) *ᵥ v.ofLp)) =
    WithLp.toLp 2 ((-BJ • B.1.1) *ᵥ ((-BJ • A.1.1) *ᵥ v.ofLp))
   congr 1;rw[JR,JR];congr 1;simp[ha]
  obtain ⟨bi,h5⟩:=fa 6 (by simp) S h2 hq;exact ⟨bi,λA hp j=>h5 _ ⟨⟨A,hp⟩,Set.mem_univ _,rfl⟩ j⟩
 choose b h9 using D
 let U:AC->bK:=λr=>GM λk j=>b r j k
 have q:∀ r:AC,(U r)ᴴ*U r=1:=λr=>by
  ext j k;simp only[U,CN,BZ,CS,DM]
  have hab:@inner K _ _ (b r j) (b r k)=∑ l:Z,star (b r j l)*b r k l:=by simp[EU,dotProduct,KV]
  rw[<-hab];by_cases h:j=k
  . subst h;simp[inner_self_eq_norm_sq_to_K,(b r).orthonormal.1 j]
  . simp[h,(b r).orthonormal.2 h]
 have F:∀ r:AC,U r*(U r)ᴴ=1:=λr=>mul_eq_one_comm.mp (q r)
 let s:(Z->J)→ₗ[J] J :=
  { toFun:=λd=>∑ j:Z,d j
    map_add':=λ_ _=>B1
    map_smul':=λ_ _=>by simp[A0] }
 let T0:Submodule J (Z->J):=HQ s
 have X:CP J T0=5:=by
  have hg:=E0 s
  rw[LinearMap.range_eq_top.mpr λr=>⟨λj=>if j=0 then r else 0,by simp[s]⟩,finrank_top,HY,FD] at hg
  have:CP J (HQ s)=5:=by simp at hg;omega
  exact this
 let emb:∀ i:AC,H i→ₗ[J] (Z->J):=λi=>
  { toFun:=λA j=>(@inner K _ _ (b i j) (f (-BJ • A.1.1) (b i j))).re
    map_add':=λA B=>by
     ext j;have AE:f (-BJ • (A.1.1+B.1.1)) (b i j) =
      f (-BJ • A.1.1) (b i j)+f (-BJ • B.1.1) (b i j):=
      (WithLp.linearEquiv 2 K (Z->K)).injective (by ext r;simp[f,smul_add])
     change (@inner K _ _ _ (f (-BJ • (A.1.1+B.1.1)) _)).re=_;rw[AE,inner_add_right,FR];rfl
    map_smul':=λr A=>by
     ext j;have AE:f (-BJ • (r • A.1.1)) (b i j) =
      (r:K) • f (-BJ • A.1.1) (b i j):=
      (WithLp.linearEquiv 2 K (Z->K)).injective
       (by ext t;simp[f,FT,smul_comm (-BJ),Matrix.smul_mulVec])
     change (@inner K _ _ _ (f (-BJ • (r • A.1.1)) _)).re=_;rw[AE,inner_smul_right,DX];simp }
 have hw:∀ (i:AC) (A:H i) (j:Z),
  f (-BJ • A.1.1) (b i j)=(emb i A j:K) • b i j:=λi A j=>by
  obtain ⟨μ,hμ⟩:=h9 i A.1 A.2 j
  have hy:emb i A j=μ:=by change (@inner K _ _ (b i j) (f (-BJ • A.1.1) (b i j))).re=μ;rw[hμ,inner_smul_right];simp[inner_self_eq_norm_sq_to_K,(b i).orthonormal.1 j]
  rw[hy,hμ]
 have h6:∀ (i:AC) (A:H i),
  (U i)ᴴ*(-BJ • A.1.1)*U i=GG (λj=>(emb i A j:K)):=by
  intro i A;ext j k
  have ha:∀ l:Z,((-BJ • A.1.1)*U i) l k=(emb i A k:K)*b i k l:=λl=>by
   simpa [f,U,CN,GJ,I7,dotProduct,A0,KX] using KF (Q WithLp.ofLp (hw i A k)) l
  rw[DV,CN];simp_rw[ha,BZ,U,CS,JK]
  have hz:∑ l:Z,star (b i j l)*((emb i A k:K)*b i k l) =
   (emb i A k:K)*@inner K _ _ (b i j) (b i k):=by
   simp[EU,dotProduct,A0]
   exact V rfl λ_ _=>by ring
  rw[hz];by_cases h:j=k
  . subst h;simp[inner_self_eq_norm_sq_to_K,(b i).orthonormal.1 j]
  . simp[h,(b i).orthonormal.2 h]
 let embT:∀ i:AC,H i→ₗ[J] T0:=λi=>
  { toFun:=λA=>⟨emb i A,by
     have N:((U i)ᴴ*(-BJ • A.1.1)*U i).trace=0:=(by rw[Matrix.trace_mul_cycle,F i,GN,B5,A.1.2.2,K4]);rw[h6 i A,Matrix.trace_diagonal] at N;change s (emb i A)=0
     have:=Q DL N;simpa [s,CZ] using this⟩
    map_add':=λA B=>CH ((emb i).map_add A B)
    map_smul':=λr A=>CH ((emb i).map_smul r A) }
 have p:∀ i:AC,ES (embT i):=λi A B h=>by
  have AE:f (-BJ • A.1.1)=f (-BJ • B.1.1):=
   (b i).toBasis.ext λj=>by
    change f (-BJ • A.1.1) (b i j)=f (-BJ • B.1.1) (b i j);have hr:emb i A j=emb i B j:=KF (Q ED h) j;rw[hw,hw,hr]
  have ha:-BJ • A.1.1=-BJ • B.1.1:=by
   ext r c;simpa [f,GJ,I7,dotProduct,Pi.single_apply] using
    KF (Q WithLp.ofLp (Q (λL=>L (WithLp.toLp 2 (Pi.single c 1))) AE)) r
  exact CH (CH (by
   simpa [LA,HB] using Q (λM:bK=>BJ • M) ha))
 have o:∀ i:AC,CP J (H i)<=5:=λi=>by
  rw[<-X];exact LinearMap.finrank_le_finrank_of_injective (p i)
 have hf:∑ i:AC,CP J (H i)=35:=by let e:=LinearEquiv.ofBijective (DirectSum.coeLinearMap λi=>(H i).toSubmodule) Y;rw[<-iP,<-e.finrank_eq,Module.finrank_directSum];rfl
 have hh:∀ i:AC,CP J (H i)=5:=λi=>by
  by_contra h3
  have:=Finset.sum_lt_sum (λj _=>o j) ⟨i,A3 i,lt_of_le_of_ne (o i) h3⟩
  simp[hf] at this
 have n:∀ i:AC,HV (embT i):=λi=>(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw[hh i,X])).mp (p i)
 have g:∀ (i:AC) (A:H i),
  A.1.1=BJ • (U i*GG (λj=>(emb i A j:K))*(U i)ᴴ):=λi A=>by
  have hr:-BJ • A.1.1=U i*GG (λj=>(emb i A j:K))*(U i)ᴴ:=by
   rw[<-h6 i A]
   calc -BJ • A.1.1
       = (U i*(U i)ᴴ)*(-BJ • A.1.1)*(U i*(U i)ᴴ):=by rw[F i,GN,FW]
     _=U i*((U i)ᴴ*(-BJ • A.1.1)*U i)*(U i)ᴴ:=by simp[DV]
  simpa [LA,HB] using Q (λM:bK=>BJ • M) hr
 refine ⟨⟨U,q,λr s hj j k=>?_⟩⟩
 let mkD:Z->T0:=λx=>⟨λt=>(if t=x then (1:J) else 0)-1/6,by
  change ∑ t:Z,((if t=x then (1:J) else 0)-1/6)=0
  simp[CM]⟩
 obtain ⟨A,hp⟩:=n r (mkD j);obtain ⟨B,haa⟩:=n s (mkD k)
 have w:(A.1.1*B.1.1).trace.re=0:=by have h8:=E r s hj A.1 A.2 B.1 B.2;rw[gO] at h8;linarith
 have hv:(λt=>(emb r A t:K))=λt=>(if t=j then (1:K) else 0)-1/6:=by
  ext t;have N:emb r A t=(mkD j).1 t:=KF (Q ED hp) t;rw[N];by_cases h:t=j<;>simp[mkD,h]
 have hn:(λt=>(emb s B t:K))=λt=>(if t=k then (1:K) else 0)-1/6:=by
  ext t;have N:emb s B t=(mkD k).1 t:=KF (Q ED haa) t;rw[N];by_cases h:t=k<;>simp[mkD,h]
 rw[g r A,g s B,hv,hn] at w
 set D1:bK:=GG λt=>(if t=j then (1:K) else 0)-1/6
 set D2:bK:=GG λt=>(if t=k then (1:K) else 0)-1/6
 set G:bK:=(U r)ᴴ*U s
 have hs:((BJ • (U r*D1*(U r)ᴴ)) *
  (BJ • (U s*D2*(U s)ᴴ))).trace=-(D1*G*D2*Gᴴ).trace:=by
  rw[smul_mul_smul_comm,HB,neg_one_smul,IK];refine Q Neg.neg ?_
  rw[show U r*D1*(U r)ᴴ*(U s*D2*(U s)ᴴ) =
   U r*(D1*G*D2*(U s)ᴴ) by simp[G,DV],
   F5,DV,
   show (U s)ᴴ*U r=Gᴴ by simp[G,FJ]]
 rw[hs,Complex.neg_re,neg_eq_zero] at w
 have he:G*Gᴴ=1:=by rw[show G*Gᴴ=(U r)ᴴ*(U s*(U s)ᴴ)*U r by simp[G,FJ,DV],F s,FW,q r]
 have hu:∀ a:Z,∑ b:Z,G a b*star (G a b)=1:=λa=>by
  simpa [CN,BZ,DM] using KF (KF he a) a
 have h0:∀ b:Z,∑ a:Z,G a b*star (G a b)=1:=λb=>by
  have AS:Gᴴ*G=1:=mul_eq_one_comm.mp he;have h:=KF (KF AS b) b;simp only[CN,BZ,DM,↓reduceIte] at h;simpa only [KV] using h
 have ho:(D1*G*D2*Gᴴ).trace=((‖G j k‖ ^ 2-(1:J)/6:J):K):=by
  have h4:(D1*G*D2*Gᴴ).trace=∑ a:Z,∑ b:Z,
   ((if a=j then (1:K) else 0)-1/6)*((if b=k then (1:K) else 0)-1/6) *
    (G a b*star (G a b)):=by
   simp only[C2,C3,CN,BZ,D1,D2,JK,ite_mul,zero_mul,mul_ite,KU,G0,FM,A3,↓reduceIte]
   exact V rfl λ_ _=>V rfl λ_ _=>by ring
  rw[h4,show (∑ a:Z,∑ b:Z,((if a=j then (1:K) else 0)-1/6)*((if b=k then (1:K) else 0)-1/6) *
    (G a b*star (G a b))) =
   (∑ a,∑ b,(if a=j then (1:K) else 0)*(if b=k then (1:K) else 0)*(G a b*star (G a b))) -
   (1/6:K)*(∑ a,∑ b,(if a=j then (1:K) else 0)*(G a b*star (G a b))) -
   (1/6:K)*(∑ a,∑ b,(if b=k then (1:K) else 0)*(G a b*star (G a b))) +
   (1/36:K)*(∑ a,∑ b,G a b*star (G a b)) by
   simp only[A0,<-CM,<-B1]
   exact V rfl λ_ _=>V rfl λ_ _=>by ring]
  simp only[ite_mul,KZ,zero_mul,HW,B8,FM,A3,↓reduceIte,hu,h0,BY,CO,B2];rw[CF,F4,EB];push_cast;ring
 rw[ho,FU] at w;linarith
end MO467292
theorem OMA.solution : OMA.R_mo_467292_R2.H1 := by
  intro H hH
  obtain ⟨hM⟩ := MO467292.cartanDecomp_to_sevenMUBs H hH.1 hH.2.1 hH.2.2
  exact ⟨hM.U, hM.unitary, hM.unbiased⟩
