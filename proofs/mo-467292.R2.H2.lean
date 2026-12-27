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
structure SevenMUBs' where
 U:AC->Matrix (Z) (Z) K
 unitary:∀ r,(U r)ᴴ*U r=1
 unbiased:∀ r s,r≠s->∀ j k:Z,‖((U r)ᴴ*U s) j k‖ ^ 2=(1:J)/6
abbrev AI:=SevenMUBs'
lemma aV {z:K} (b:‖z‖=1) (n:ℤ) :
 z^(-n)=star (z^n):=by
 have d:z*star z=1:=by rw[CF,F4,EB,b];norm_num
 have e:z≠0:=by intro h;rw[h,norm_zero] at b;norm_num at b
 have a:z⁻¹=star z:=inv_eq_of_mul_eq_one_right d;rw[zpow_neg,<-inv_zpow,a,star_zpow₀]
lemma dk {z:K} (a:‖z‖=1) (n:ℤ) :
 ‖z^n‖=1:=by
 rw[norm_zpow,a,one_zpow]
lemma cP {z:K} (a:‖z‖=1) :
 z*star z=1:=by
 rw[CF,F4,EB,a];norm_num
def be {m:ℕ} (a:C m->ℤ):ℕ :=∑ i:C m,(a i).toNat
noncomputable def aB (M:AI) (r s:AC):Matrix (Z) (Z) K :=((EF 6:J):K) • ((M.U r)ᴴ*M.U s)
lemma bY (M:AI) (r s:AC) : (aB M r s)ᴴ=aB M s r:=by simp[aB,I6,FJ,Matrix.conjTranspose_conjTranspose]
lemma c3 (M:AI) {r s:AC} (a:r≠s) (i j:Z) :
 ‖aB M r s i j‖=1:=by
 have b:‖aB M r s i j‖ ^ 2=1:=by
  simp only[aB,DH,KP,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,JN (by norm_num:(0:J)<=6)];rw[M.unbiased r s a i j];norm_num
 nlinarith [norm_nonneg (aB M r s i j)]
lemma eU (M:AI) (r s:AC) (i j:Z) :
 ∑ k:Z,aB M r s i k*star (aB M r s j k) =
  if i=j then (6:K) else 0:=by
 have a:∀ t:AC,M.U t*(M.U t)ᴴ=1:=λt=>mul_eq_one_comm.mp (M.unitary t)
 have b:aB M r s*(aB M r s)ᴴ=(6:K) • (1:Matrix (Z) (Z) K):=by
  rw[bY,aB,aB,smul_mul_smul_comm]
  have d:(((EF 6:J):K)*((EF 6:J):K))=(6:K):=by
   have:EF 6*EF 6=6:=Real.mul_self_sqrt (by norm_num)
   exact_mod_cast this
  rw[d];congr 1
  calc (M.U r)ᴴ*M.U s*((M.U s)ᴴ*M.U r)
      = (M.U r)ᴴ*(M.U s*(M.U s)ᴴ)*M.U r:=by simp[DV]
    _=1:=by rw[a s,FW,M.unitary r]
 have:=KF (KF b i) j
 simpa [CN,BZ,DM,DH] using this
lemma gW (M:AI) (r s:AC) (i j:Z) :
 ∑ k:Z,star (aB M r s k i)*aB M r s k j =
  if i=j then (6:K) else 0:=by
 have h:=eU M s r i j;rw[<-bY] at h;convert h using 1
 apply V rfl;intro k _;simp[BZ]
lemma gP (M:AI) {r s t:AC} (e:s≠t) (p q:Z) :
 ‖∑ k:Z,star (aB M r s k p)*aB M r t k q‖ ^ 2=6:=by
 have a:∀ u:AC,M.U u*(M.U u)ᴴ=1:=λu=>mul_eq_one_comm.mp (M.unitary u)
 have b:(aB M r s)ᴴ*aB M r t =
  ((EF 6:J):K) • aB M s t:=by
  rw[bY,aB,aB,aB,smul_mul_smul_comm,LA]
  have g:(((EF 6:J):K)*((EF 6:J):K))=(6:K):=by
   have:EF 6*EF 6=6:=Real.mul_self_sqrt (by norm_num)
   exact_mod_cast this
  have d:(M.U s)ᴴ*M.U r*((M.U r)ᴴ*M.U t) =
   (M.U s)ᴴ*M.U t:=by
   calc (M.U s)ᴴ*M.U r*((M.U r)ᴴ*M.U t)
       = (M.U s)ᴴ*(M.U r*(M.U r)ᴴ)*M.U t:=by simp[DV]
     _=(M.U s)ᴴ*M.U t:=by rw[a r,FW]
  rw[d]
 have f:∑ k:Z,star (aB M r s k p)*aB M r t k q =
  ((EF 6:J):K)*aB M s t p q:=by
  have:=KF (KF b p) q
  simpa [CN,BZ,DH] using this
 rw[f,norm_mul,mul_pow,c3 M e p q,one_pow,KR,Complex.norm_real,Real.norm_eq_abs,sq_abs,JN (by norm_num:(0:J)<=6)]
lemma gN (M:AI) (a b c d:Z) :
 ∑ r:AC,∑ j:Z,
  M.U r a j*star (M.U r b j)*M.U r c j*star (M.U r d j) =
  (if a=b/\c=d then (1:K) else 0)+(if a=d/\b=c then (1:K) else 0):=by
 let bK:=Matrix (Z) (Z) K;let AH:AC->Z->bK:=λr j=>GM λp q=>M.U r p j*star (M.U r q j);let KE:AC->Z->bK:=λr j=>AH r j-((1:K)/6) • (1:bK);let g:bK->bK->K:=λA B=>(Aᴴ*B).trace
 have m:∀ r j,(AH r j)ᴴ=AH r j:=λr j=>by ext p q;simp[AH,BZ,KV]
 have n:∀ r j,(KE r j)ᴴ=KE r j:=λr j=>by
  change (AH r j-((1:K)/6) • (1:bK))ᴴ=AH r j-((1:K)/6) • (1:bK);rw[Matrix.conjTranspose_sub,I6,m,Matrix.conjTranspose_one];simp
 have F:∀ r j,(AH r j).trace=1:=λr j=>by
  simpa [AH,C2,C3,CN,BZ,DM,KV] using
   KF (KF (M.unitary r) j) j
 have hd:∀ r j,(KE r j).trace=0:=λr j=>by
  rw[show KE r j=AH r j-((1:K)/6) • 1 from rfl,DU,B5,F,EL,B2];simp[KP]
 have hm:∀ r,∑ j:Z,AH r j=1:=λr=>by
  ext p q;have h6:M.U r*(M.U r)ᴴ=1:=mul_eq_one_comm.mp (M.unitary r)
  have h:=KF (KF h6 p) q;rw[F6,DM];rw[DM] at h;simpa [AH,CN,BZ] using h
 have w:∀ r,∑ j:Z,KE r j=0:=λr=>by
  ext p q;have l:=KF (KF (hm r) p) q;rw[F6] at l;rw[F6,J0];change ∑ j:Z,(AH r j p q-(1:K)/6*(1:bK) p q)=0;rw[CM,l,BY,CO,B2,KQ];norm_num;ring
 have h3:∀ r s j k,g (AH r j) (AH s k)=((‖((M.U r)ᴴ*M.U s) j k‖ ^ 2:J):K):=λr s j k=>by
  have l:g (AH r j) (AH s k)=∑ p:Z,∑ q:Z,(M.U r p j*star (M.U r q j))*(M.U s q k*star (M.U s p k)):=by
   change ((AH r j)ᴴ*AH s k).trace=_;rw[m,C2];exact V rfl λp _=>by rw[C3,CN];exact V rfl λq _=>by simp[AH]
  have ho:∑ p:Z,∑ q:Z,(M.U r p j*star (M.U r q j))*(M.U s q k*star (M.U s p k)) =
   (∑ q:Z,star (M.U r q j)*M.U s q k)*star (∑ p:Z,star (M.U r p j)*M.U s p k):=by
   simp only[K7,star_mul,star_star,B9,A0]
   exact V rfl λ_ _=>V rfl λ_ _=>by ring
  rw[l,ho,CF,F4,EB];simp[CN,BZ]
 have AS:∀ r s j k,g (KE r j) (KE s k)=if r=s then ((if j=k then (1:K) else 0)-1/6) else 0:=λr s j k=>by
  have had:g (KE r j) (KE s k)=g (AH r j) (AH s k)-1/6:=by
   change ((KE r j)ᴴ*KE s k).trace=((AH r j)ᴴ*AH s k).trace-1/6;rw[n,m];change ((AH r j-((1:K)/6) • 1)*(AH s k-((1:K)/6) • 1)).trace=_;rw[I3,HP,HP,HD,GF,HD,GN,GF,GN,FW,DU,DU,DU,B5,B5,B5,B5,F,F,EL,B2];simp only[KP];norm_num
  rw[had,h3];by_cases o:r=s
  . subst o;rw[show ((M.U r)ᴴ*M.U r) j k=if j=k then 1 else 0 by rw[M.unitary r];simp[DM]]
    by_cases ht:j=k<;>simp[ht]
  . simp only[o,↓reduceIte,M.unbiased r s o j k];push_cast;ring
 let Φ:bK→ₗ[K] bK:=
  { toFun:=λA=>∑ r:AC,∑ j:Z,g (KE r j) A • KE r j
    map_add':=λA B=>by
     change ∑ r:AC,∑ j:Z,((KE r j)ᴴ*(A+B)).trace • KE r j=_
     have h:∀ r j,((KE r j)ᴴ*(A+B)).trace • KE r j=g (KE r j) A • KE r j+g (KE r j) B • KE r j:=λr j=>by
      rw[Matrix.mul_add,EM,add_smul]
     simp_rw[h,B1]
    map_smul':=λc A=>by
     simp only[RingHom.id_apply];change ∑ r:AC,∑ j:Z,((KE r j)ᴴ*(c • A)).trace • KE r j=_
     have h:∀ r j,((KE r j)ᴴ*(c • A)).trace • KE r j=c • (g (KE r j) A • KE r j):=λr j=>by
      rw[GF,B5,KP,LA]
     simp_rw[h,<-HF] }
 have hΦKE:∀ r₀ j₀,Φ (KE r₀ j₀)=KE r₀ j₀:=λr₀ j₀=>by
  change ∑ r:AC,∑ j:Z,g (KE r j) (KE r₀ j₀) • KE r j=KE r₀ j₀;simp_rw[AS]
  have l:∀ r:AC,∑ j:Z,(if r=r₀ then (if j=j₀ then (1:K) else 0)-1/6 else 0) • KE r j =
   if r=r₀ then KE r₀ j₀ else 0:=λr=>by
   by_cases h5:r=r₀
   . subst h5;simp only[↓reduceIte,sub_smul,CM,ite_smul,one_smul,zero_smul,FM,A3,<-HF,w r,K4,K6]
   . simp[h5]
  simp_rw[l];simp
 have hΦ1:Φ 1=0:=by change ∑ r,∑ j,g (KE r j) 1 • KE r j=0;simp[g,n,hd]
 let sl6:Submodule K bK:=
  { carrier:={A | A.trace=0}
    zero_mem':=by simp
    add_mem':=λ{A B} X hae=>by change (A+B).trace=0;rw[EM,X,hae,KS]
    smul_mem':=λc {A} X=>by change (c • A).trace=0;rw[B5,X,K4] }
 let q35:AC×C 5->sl6:=λp=>⟨KE p.1 p.2.castSucc,hd p.1 p.2.castSucc⟩
 have hl:LinearIndependent K q35:=by
  rw[DG];intro coef h9 ⟨r₀,j₀⟩
  have h4:∑ p:AC×C 5,coef p • KE p.1 p.2.castSucc=0:=by simpa [q35,C1] using Q ED h9
  have hb:∀ k:Z,g (KE r₀ k) (∑ p:AC×C 5,coef p • KE p.1 p.2.castSucc) =
   (if hf:k=5 then 0 else coef (r₀,⟨k.val,by have:=k.isLt;have:k.val≠5:=λh=>hf (CB h);omega⟩)) -
   (1/6:K)*∑ j:C 5,coef (r₀,j):=λk=>by
   change ((KE r₀ k)ᴴ*∑ p:AC×C 5,coef p • KE p.1 p.2.castSucc).trace=_;rw[Matrix.mul_sum,IJ,EZ]
   have L:∀ (r:AC) (j:C 5),((KE r₀ k)ᴴ*(coef (r,j) • KE r j.castSucc)).trace =
    coef (r,j)*(if r₀=r then (if k=j.castSucc then (1:K) else 0)-1/6 else 0):=λr j=>by
    rw[GF,B5,KP,show ((KE r₀ k)ᴴ*KE r j.castSucc).trace=g (KE r₀ k) (KE r j.castSucc) from rfl,AS]
   simp_rw[L];simp only[mul_ite,KU,mul_sub,HW,B8,G0,A3,↓reduceIte,CM,<-B9];congr 1
   . by_cases hf:k=5
     . simp only[hf,↓reduceDIte];exact CI λj _=>by
        have I:(5:Z)≠j.castSucc:=λh=>by have:=Q DA h;simp at this;omega
        simp[I]
     . simp only[hf,↓reduceDIte]
       let hh:C 5:=⟨k.val,by have:=k.isLt;have:k.val≠5:=λh=>hf (CB h);omega⟩
       have:∀ x:C 5,(k=x.castSucc)<->(hh=x):=λx=>
        ⟨λh=>CB (by have:=Q DA h;simpa [hh] using this),
         λh=>CB (by have:=Q DA h;simpa [hh] using this)⟩
       simp[this,hh]
   . ring
  have D:∑ j:C 5,coef (r₀,j)=0:=by have:=hb 5;rw[h4] at this;simp[g] at this;exact this
  have G:=hb j₀.castSucc;rw[h4,D] at G
  have I:j₀.castSucc≠(5:Z):=λh=>by have:=Q DA h;simp at this;omega
  simp[g,I] at G;exact G.symm
 have N:CP K sl6=35:=by
  let trL:bK→ₗ[K] K:={ toFun:=C2,map_add':=EM,map_smul':=B5 }
  let e:bK ≃ₗ[K] (Z×Z->K):=
   { toFun:=λA p=>A p.1 p.2,invFun:=λf=>GM λi j=>f (i,j)
     left_inv:=λ_=>rfl,right_inv:=λ_=>rfl,map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl }
  have ha:=E0 trL
  rw[LinearMap.range_eq_top.mpr λz=>⟨(z/6) • 1,by simp[trL,EL,B2]⟩,finrank_top,HY,e.finrank_eq,FD] at ha
  change CP K (HQ trL)=35;simp[Fintype.card_prod,B2] at ha;omega
 have t:GH K (Set.range q35)=⊤ :=F2 (by rw[finrank_span_eq_card hl,N];simp[Fintype.card_prod,B2])
 have hΦsl:∀ A:bK,A.trace=0->Φ A=A:=λA X=>
  (show ∀ x∈GH K (Set.range q35),Φ x.1=x.1 from λx hp=>by
   refine Submodule.span_induction ?_ Φ.map_zero ?_ ?_ hp
   . rintro _ ⟨p,rfl⟩;exact hΦKE p.1 p.2.castSucc
   . intro u v _ _ hn h8;change Φ (u.1+v.1)=u.1+v.1;rw[Φ.map_add,hn,h8]
   . intro k u _ hn;change Φ (k • u.1)=k • u.1;rw[Φ.map_smul,hn])
   ⟨A,X⟩ (by rw[t];trivial)
 have hΦall:∀ A:bK,Φ A=A-(A.trace/6) • 1:=λA=>by
  have l:=hΦsl (A-(A.trace/6) • 1) (by
   rw[DU,B5,EL,B2];simp[KP])
  rwa [Φ.map_sub,Φ.map_smul,hΦ1,K4,K6] at l
 let E:bK:=GM λp q=>if p=b/\q=a then (1:K) else 0
 have hz:∑ r:AC,∑ j:Z,g (AH r j) E • AH r j=E+E.trace • 1:=by
  have hw:∀ r j,g (AH r j) E • AH r j =
   g (KE r j) E • KE r j+(E.trace/6) • KE r j+(((1:K)/6)*g (KE r j) E) • 1+(E.trace/36) • 1:=λr j=>by
   have hi:g (AH r j) E=g (KE r j) E+E.trace/6:=by
    have l:g (KE r j) E=g (AH r j) E-E.trace/6:=by
     change ((KE r j)ᴴ*E).trace=((AH r j)ᴴ*E).trace-_;rw[n,m,show KE r j=AH r j-((1:K)/6) • 1 from rfl,I3,HD,GN,DU,B5,KP];ring
    linear_combination -l
   rw[hi,show AH r j=KE r j+((1:K)/6) • (1:bK) by ext p q;simp[KE],smul_add,add_smul,LA,add_mul,add_smul,show E.trace/6*(1/6:K)=E.trace/36 by ring,show g (KE r j) E*(1/6:K)=1/6*g (KE r j) E by ring];abel
  simp_rw[hw,B1]
  have haa:∑ r:AC,∑ j:Z,(E.trace/6) • KE r j=0:=CI λr _=>by rw[<-HF,w r,K4]
  have hac:∑ r:AC,∑ j:Z,(((1:K)/6)*g (KE r j) E) • (1:bK)=0:=
   CI λr _=>by
    rw[<-Finset.sum_smul,<-A0,show ∑ j,g (KE r j) E=0 by change ∑ j,((KE r j)ᴴ*E).trace=0;simp_rw[n];rw[<-IJ,<-B9,w r,Matrix.zero_mul,ID],KU,zero_smul]
  have h7:∑ _r:AC,∑ _j:Z,(E.trace/36) • (1:bK)=((42/36:K)*E.trace) • 1:=by simp_rw[BY,CO,B2,<-Nat.cast_smul_eq_nsmul K,LA];congr 1;push_cast;ring
  rw[show ∑ r,∑ j,g (KE r j) E • KE r j=E-(E.trace/6) • 1 from hΦall E,haa,hac,h7,KS,KS,sub_eq_add_neg,<-neg_smul,add_assoc,<-add_smul];congr 2;ring
 have Y:(∑ r:AC,∑ j:Z,g (AH r j) E • AH r j) c d =
  ∑ r:AC,∑ j:Z,M.U r a j*star (M.U r b j)*M.U r c j*star (M.U r d j):=by
  rw[F6];refine V rfl λr _=>?_
  rw[F6];refine V rfl λj _=>?_
  rw[DH,KP]
  have T:g (AH r j) E=M.U r a j*star (M.U r b j):=by
   change ((AH r j)ᴴ*E).trace=_;rw[m,C2]
   have:∀ x:Z,(AH r j*E).diag x=if x=a then M.U r a j*star (M.U r b j) else 0:=λx=>by
    rw[C3,CN];by_cases hp:x=a<;>simp[AH,E,hp]
   simp_rw[this];simp
  rw[T];simp only[AH,CS];ring
 have AE:(E+E.trace • (1:bK)) c d =
  (if a=b/\c=d then (1:K) else 0)+(if a=d/\b=c then (1:K) else 0):=by
  have hg:E.trace=if a=b then (1:K) else 0:=by
   simp only[E,C2,C3,CS]
   by_cases hq:a=b<;>simp[hq,E8]
  rw[F7,DH,KP,hg,DM]
  change (if c=b/\d=a then (1:K) else 0)+(if a=b then 1 else 0)*(if c=d then 1 else 0)=_
  have hy:(if c=b/\d=a then (1:K) else 0)=if a=d/\b=c then 1 else 0:=by congr 1;exact propext ⟨λ⟨x,y⟩=>⟨y.symm,x.symm⟩,λ⟨x,y⟩=>⟨y.symm,x.symm⟩⟩
  have hj:(if a=b then (1:K) else 0)*(if c=d then 1 else 0)=if a=b/\c=d then 1 else 0:=by by_cases l:a=b<;>by_cases ho:c=d<;>simp[l,ho]
  rw[hy,hj,add_comm]
 rw[<-Y,KF (KF hz c) d,AE]
lemma ce (n:Z->ℕ) (z:Z->K) :
 ∏ k:Z,z k^n k =
  (((DY 6).flatMap λk=>DB (n k) k).map z).prod:=by
 have b:∀ L:KA (Z),
  ((L.flatMap λk=>DB (n k) k).map z).prod=(L.map λk=>z k^n k).prod:=by
  intro L
  induction L with
  | nil=>simp
  | cons a t d=>simp[J3,FO,List.prod_append,List.map_replicate,List.prod_replicate,d]
 rw[b,<-Fin.prod_univ_def]
lemma fM (M:AI) (r:AC) (x:Z ≃ {t:AC // t≠r}) (a:Z->ℤ) (hb:∑ k:Z,a k=0) (y:be a=2) :
 ∑ s:Z,(1/6:K)*∑ j:Z,∏ k:Z,aB M r (x s).1 k j^a k=0:=by
 have n:∑ k:Z,(a k).toNat=2:=y
 have T:∑ k:Z,(-a k).toNat=2:=by
  have I:∑ k:Z,((a k).toNat:ℤ) - ∑ k:Z,((-a k).toNat:ℤ)=∑ k:Z,a k:=by rw[<-CM];exact V rfl λk _=>by omega
  have hZ:(∑ k:Z,((a k).toNat:ℤ))=2:=by exact_mod_cast n
  exact_mod_cast (show (∑ k:Z,((-a k).toNat:ℤ))=2 by linarith)
 have w:∃ p q u v:Z,p≠u/\p≠v/\∀ z:Z->K,(∀ k,‖z k‖=1)->
  ∏ k:Z,z k^a k=z p*star (z u)*z q*star (z v):=by
  let pL:=(DY 6).flatMap λk=>DB (a k).toNat k;let nL:=(DY 6).flatMap λk=>DB (-a k).toNat k
  have X:pL.length=2:=by simp only[pL,EO,DW];rw[<-FI];exact n
  have N:nL.length=2:=by simp only[nL,EO,DW];rw[<-FI];exact T
  have l:∀ k,k∈pL<->0< a k:=λk=>by
   simp only[pL,DO,E6,KM,D8]
   exact ⟨λ⟨_,AE,Y⟩=>by subst Y;omega,λhc=>⟨k,by omega,rfl⟩⟩
  have m:∀ k,k∈nL<->a k< 0:=λk=>by
   simp only[nL,DO,E6,KM,D8]
   exact ⟨λ⟨_,AE,Y⟩=>by subst Y;omega,λhc=>⟨k,by omega,rfl⟩⟩
  obtain ⟨p,q,F⟩:∃ p q,pL=[p,q]:=by
   match h:pL with|[p,q]=>exact ⟨p,q,rfl⟩ | [] | [_] | _::_::_::_=>simp at X
  obtain ⟨u,v,ha⟩:∃ u v,nL=[u,v]:=by
   match h:nL with|[u,v]=>exact ⟨u,v,rfl⟩ | [] | [_] | _::_::_::_=>simp at N
  refine ⟨p,q,u,v,
   λh=>by subst h;have:=(l p).mp (by rw[F];simp);have:=(m p).mp (by rw[ha];simp);omega,
   λh=>by subst h;have:=(l p).mp (by rw[F];simp);have:=(m p).mp (by rw[ha];simp);omega,
   λz hf=>?_⟩
  have d:∀ k:Z,z k^a k=z k^(a k).toNat*star (z k)^(-a k).toNat:=λk=>by
   by_cases hc:0<=a k
   . rw[show (-a k).toNat=0 by omega,K2,KR,<-zpow_natCast,show ((a k).toNat:ℤ)=a k by omega]
   . rw[show (a k).toNat=0 by omega,K2,KZ,show z k^a k=z k^(-((-a k).toNat:ℤ)) by congr 1;omega,aV (hf k),zpow_natCast,star_pow]
  simp_rw[d,CG]
  rw[ce (λk=>(a k).toNat) z,ce (λk=>(-a k).toNat) (λk=>star (z k))]
  change (pL.map z).prod*(nL.map (λk=>star (z k))).prod=_;rw[F,ha];simp only[BK,C5,List.prod_cons,List.prod_nil,KR];ring
 obtain ⟨p,q,u,v,o,D,hh⟩:=w;let AW:AC->Matrix (Z) (Z) K:=λt=>(M.U r)ᴴ*M.U t;have AS:M.U r*(M.U r)ᴴ=1:=mul_eq_one_comm.mp (M.unitary r)
 have A:∀ g f,(AW g)ᴴ*AW f=(M.U g)ᴴ*M.U f:=λg f=>by
  calc _=(M.U g)ᴴ*(M.U r*(M.U r)ᴴ)*M.U f:=by simp[AW,FJ,DV]
    _=_:=by rw[AS,FW]
 let MW:AI:=⟨AW,λt=>by rw[A,M.unitary t],λg f h j k=>by rw[A];exact M.unbiased g f h j k⟩
 have b:=gN MW p u q v;simp only[o,D,false_and,↓reduceIte,KS] at b
 have E:∑ j:Z,AW r p j*star (AW r u j)*AW r q j*star (AW r v j)=0:=
  CI λj _=>by
   have:∀ i,AW r i j=if i=j then 1 else 0:=λi=>by
    change ((M.U r)ᴴ*M.U r) i j=_;rw[M.unitary r];simp[DM]
   simp only[this];by_cases I:p=j<;>by_cases hg:u=j<;>simp[I,hg] at o ⊢
 have e:∑ t:{t:AC // t≠r},∑ j:Z,AW t.1 p j*star (AW t.1 u j)*AW t.1 q j*star (AW t.1 v j)=0:=by
  have d:=Finset.add_sum_erase BI (λt:AC=>∑ j:Z,AW t p j*star (AW t u j)*AW t q j*star (AW t v j)) (A3 r);change ∑ t:AC,_=0 at b;rw[<-d,E,KT] at b
  exact (Finset.sum_subtype (BI.erase r) (p:=λt:AC=>t≠r) (by intro;simp)
   (λt=>∑ j:Z,AW t p j*star (AW t u j)*AW t q j*star (AW t v j))).symm.trans b
 have L:((EF 6:J):K)^4=(36:K):=by
  have I:EF 6^2=6:=JN (by norm_num)
  exact_mod_cast (show EF 6^4=36 by nlinarith)
 have G:∀ s j,aB M r (x s).1 p j*star (aB M r (x s).1 u j)*aB M r (x s).1 q j*star (aB M r (x s).1 v j) =
  (36:K)*(AW (x s).1 p j*star (AW (x s).1 u j)*AW (x s).1 q j*star (AW (x s).1 v j)):=λs j=>by
  simp only[aB,DH,KP,star_mul,CF,JV];linear_combination (AW (x s).1 p j*(starRingEnd K) (AW (x s).1 u j)*AW (x s).1 q j*(starRingEnd K) (AW (x s).1 v j))*L
 simp_rw[<-A0]
 rw[V rfl λs _=>V rfl λj _=>hh (λk=>aB M r (x s).1 k j) (λk=>c3 M (x s).2.symm k j)]
 simp_rw[G,<-A0]
 rw[FS x _ (λt:{t:AC // t≠r}=>∑ j:Z,AW t.1 p j*star (AW t.1 u j)*AW t.1 q j*star (AW t.1 v j)) (λ_=>rfl),e,KU,KU]
end MO467292
theorem OMA.solution : OMA.R_mo_467292_R2.H2 := by
  intro U hu hb r x a ha hbe
  let M : MO467292.AI := ⟨U, hu, hb⟩
  simpa [MO467292.aB, M, Matrix.smul_apply, smul_eq_mul] using MO467292.fM M r x a ha hbe
