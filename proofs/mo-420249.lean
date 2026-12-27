import OMAStatements.S_mo_420249
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Tactic.FinCases
namespace Mo420249
open OMA.S_mo_420249
noncomputable section
open OMA.S_mo_420249 renaming natToZF->O,SetFormula->SF,constructibleL->cL,IsTransitiveSet->TS
open OMA.S_mo_420249 renaming ModelsKP->KP,IsCountableAdmissible->CA,IsRecursivelyInaccessible->RI
open OMA.S_mo_420249 renaming IsLocallyFraissean->LF,IsRStructIso->SI,ElemEquivAlpha->EA
open OMA.S_mo_420249 renaming IsLInfFormula->IL,IsLInfSentence->IS,LInfSat->SA,infDisj->iD
open OMA.S_mo_420249 renaming defPow->dP,IsRStruct->rS,IsRSABStruct->aS,restrictRel->rR,infRelR->i3
open OMA.S_mo_420249 renaming infRelS->i4,infPredA->i5,infPredB->i6,infEq->i7,infNeg->i8,infConj->i9
open OMA.S_mo_420249 renaming infEx->iX,infAll->iA
open _root_ renaming Nat->N,Fin->F0,List->L0,congrArg->cA,and_congr_right->aR,and_congr_left->aK
open _root_ renaming and_congr->aC,imp_congr_right->pR,exists_congr->xC,forall₂_congr->f2
open _root_ renaming not_congr->nC,lt_of_lt_of_le->l1,lt_of_le_of_lt->l2,lt_trans->l3,le_trans->e3
open _root_ renaming le_max_right->xR,le_max_left->xL,not_lt_of_ge->nG,lt_trichotomy->lY
open _root_ renaming lt_irrefl->lF,le_antisymm->eA,dif_pos->d1,dif_neg->d2,if_pos->i1,if_neg->i2
open _root_ renaming Countable->CT,wellFounded_lt->wL,inferInstance->iI,insert->iT
open _root_ renaming exists_exists_eq_and->xE,iff_of_eq->qE,le_of_lt->eL,lt_of_le_of_ne->l8
open _root_ renaming eq_or_lt_of_le->qL,lt_of_not_ge->lG,le_of_forall_lt->eF,not_forall->nA
open _root_ renaming add_lt_add_iff_left->qs,max_lt->qu,and_iff_right_iff_imp->uI,false_and->uL
open _root_ renaming true_and->uO,iff_false->uR,or_false->uU,false_or->uV,eq_comm->uW
open Function renaming update_of_ne->uN,update_self->uS,update->uP,comp_apply->fA,Injective->fI
open Function renaming Surjective->fS,iterate_succ_apply'->iF,comp->fO
open Function.Injective renaming countable->iC
open Classical renaming choose_spec->cS,choose->cH,byContradiction->bC,propDecidable->pD,not_not->cN
open Classical renaming em->cE,or_iff_not_imp_left->oN,not_imp->nI,choice->cI
open ZFSet renaming mem_sep->mS,pair_inj->pI,mem_insert_iff->mI,notMem_empty->nE,mem_sUnion->mU
open ZFSet renaming mem_singleton->m1,mem_union->mV,mem_powerset->mP,mem_range->mR,sUnion->zU
open ZFSet renaming range->zR,ext->zE,pair->I,mem_wf->mW,mem_sdiff->mF,pair_eq_singleton->q1
open ZFSet renaming ext_iff->u3
open Fin renaming snoc_castSucc->kC,snoc_last->kL,lastCases_castSucc->lC,lastCases_last->lL
open Fin renaming lastCases->fJ,cons_zero->cZ,cases->fC,cons->fN,snoc->fK,elim0->f0,last->fL
open Fin renaming castSucc->kS,ext->fX,cases_zero->qD,cases_succ->qF,cons_one->q3
open Order renaming succ_eq_add_one->sA,succ_le_of_lt->sO,lt_succ_iff->lS,lt_succ->lT,le_succ->eS
open Order renaming succ->oS,IsSuccLimit->iL
open Ordinal renaming typein_lt_self->tS,typein->tI,isSuccLimit_omega0->oM,natCast_lt_omega0->nQ
open Ordinal renaming omega0_pos->oP,omega0->o0,lt_omega0->lO,lt_iSup_iff->lI,le_iSup->eI
open Ordinal renaming iSup_le->iU,limitRecOn->lR,card_le_card->cC,typein_surj->tJ
open Ordinal renaming limitRecOn_limit->rL,bddAbove_iff_small->bS,isSuccLimit_add->lD
open Ordinal renaming isNormal_add_right->nR,add_sub_cancel_of_le->qp
open Cardinal renaming aleph0_lt_aleph_one->aA,mk_le_aleph0_iff->kA,lt_aleph_one_iff->lA,aleph0->a0
open Cardinal renaming aleph->aL,lt_ord->cO,card_ord->cD
open SetFormula renaming Eval->sV
open False renaming elim->fE
open Or renaming inr->oR,inl->oI
open Iff renaming rfl->iR,of_eq->iE,mpr->iM,mp->iP,symm->iY,trans->iW
open Subtype.mk renaming inj->sJ
open Subtype renaming ext->sX,val->sW,ext_iff->q0
open Prod.mk renaming inj->pJ
open Subsingleton renaming elim->bE,to_countable->qa
open Acc renaming intro->aI,recOn->aO,rec->qf
open Quot renaming out->qO
open Nat renaming lt_succ_iff_lt_or_eq->n8,pair_eq_pair->n9,lt_of_succ_lt_succ->n1
open Nat renaming lt_of_lt_of_le->n2,lt_succ_of_le->n3,lt_succ_self->n4,zero_lt_succ->n5
open Nat renaming succ_lt_succ->n6,not_lt_zero->nZ,succ_pos->sP,pair->nP,find_spec->fP,find->nF
open Nat renaming lt_succ_of_lt->n7,ne_of_lt->n0,ne_of_gt->g0,one_pos->o1,strongRecOn->s0
open Nat renaming strongRec->s5,rec->q4,succ_ne_zero->q5,le_add_right->u9,lt_of_succ_lt->uA
open Nat renaming succ_lt_succ_iff->uB
open List renaming getElem?_eq_getElem->gE,getElem?_eq_some_iff->gS,mem_ofFn->mO,not_mem_nil->lN
open List renaming mem_cons_self->l0,mem_cons->lK,append_nil->pL,ofFn->oF,length_cons->gC
open List renaming length_map->gM,length_append->gA,getElem?_append_left->gL,ext_getElem->xG
open List renaming nil_prefix->nX,cons_ne_nil->c1,map_cons->mC,mem_cons_of_mem->qk,getElem_mem->q7
open List renaming mem_map->u5,cons_append->u6,map_nil->u7,nil_append->u8
open List.Mem renaming tail->lM
open Set renaming countable_coe_iff->sK,finite_singleton->sG,mem_iUnion->sU,finite_lt_nat->fT
open Set renaming mem_iUnion₂->u2,mem_biUnion->bU,mem_singleton_iff->s1,mem_union->s4
open Set renaming finite_empty->uC,mem_sdiff->uF
open Relation renaming TransGen->TG
open Equiv renaming listEquivOfEquiv->lE,ofBijective->eB,apply_symm_apply->eY,symm_apply_apply->eZ
open Equiv renaming refl->qK
open Bool renaming noConfusion->bN,not_true->bT,false_ne_true->q2
open Option.some renaming inj->oJ
open Ne renaming symm->nM
open Prod renaming ext->pX
open Subrelation renaming wf->qx
open InvImage renaming wf->qy
open WellFounded renaming fix->qd,fix_eq->qe
private abbrev Z:=ZFSet.{0}
private abbrev Y:=Ordinal.{0}
private abbrev e0{R:F0 0->Sort*}i:R i:=i.elim0
private def a6:SF->N
 | .mem i j=>max i j+1
 | .eq i j=>max i j+1
 | .neg φ=>a6 φ
 | .conj φ ψ=>max (a6 φ) (a6 ψ)
 | .all i φ=>max (i+1) (a6 φ)
private lemma sS{M:Z}{a:SF}{e₁ e₂:N->Z}(h:∀k <a6 a,e₁ k=e₂ k):a.Eval M e₁↔a.Eval M e₂:=by
 induction a generalizing e₁ e₂ with
 |mem i j=>
  simp[sV,h i (n3 (xL i j)),h j (n3 (xR i j))]
 |eq i j=>
  simp[sV,h i (n3 (xL i j)),h j (n3 (xR i j))]
 |neg a f=>exact nC (f h)
 |conj a g b c=>
  exact aC (b λ k d=>h k (l1 d (xL _ _))) (c λ k d=>h k (l1 d (xR _ _)))
 |all i a f=>
  refine f2 λ x _=>f λ k d=> ?_
  by_cases e:k=i
  . subst e;simp
  . simp[uN e,h k (l1 d (xR _ _))]
private def m9(i j:N)(a:SF):SetFormula:= .all i (.neg (.conj (.mem i j) (.neg a)))
private def uH(a b:SF):SetFormula:= .neg (.conj (.neg a) (.neg b))
private lemma nb{M:Z}(d:TS M){i j:N}(b:i≠j){c:SF}{env:N->Z}(e:env j∈M):(m9 i j c).Eval M env↔∀x∈env
  j,c.Eval M (uP env i x):=by
 simp only[m9,sV,not_and,cN,uS,uN b.symm];exact⟨λ h x a=>h x (d _ e _ a) a,λ h x _ a=>h x a⟩
private lemma sT{d e:Z}(l:TS d)(m:TS e){q:SF}(r:q.IsDelta0){env:N->Z}(a:∀k<a6 q,env k∈d)(b:∀k<a6 q,
  env k∈e):q.Eval d env↔q.Eval e env:=by
 induction r generalizing env with
 |mem i j=>rfl
 |eq i j=>rfl
 |neg _ s=>exact nC (s a b)
 |conj _ _ o p=>
  exact aC (o (λ k f=>a k (l1 f (xL _ _))) (λ k f=>b k (l1 f (xL _ _)))) (p (λ k f=>a k (l1 f (xR _
   _))) (λ k f=>b k (l1 f (xR _ _))))
 | @ball i j ψ hij _ s=>
  have c:j<a6 (m9 i j ψ):=by
    simp only[m9,a6];exact l1 (n3 (xR i j)) (e3 (xL _ _) (xR _ _))
  have g:a6 ψ<=a6 (m9 i j ψ):=by
    simp only[m9,a6];exact e3 (xR _ _) (xR _ _)
  rw[show SetFormula.all i (.neg (.conj (.mem i j) (.neg ψ)))=m9 i j ψ from rfl,nb l hij (a j c),nb
   m hij (b j c)];refine f2 λ x t=>s (λ k f=> ?_) (λ k f=> ?_)
  . by_cases h:k=i
    . subst h;simpa using l _ (a j c) _ t
    . rw[uN h];exact a k (l1 f g)
  . by_cases h:k=i
    . subst h;simpa using m _ (b j c) _ t
    . rw[uN h];exact b k (l1 f g)
private def lU(a:N)(f:N->N):SF->SF
 | .mem i j=> .mem (f i) (f j)
 | .eq i j=> .eq (f i) (f j)
 | .neg φ=> .neg (lU a f φ)
 | .conj φ ψ=> .conj (lU a f φ) (lU a f ψ)
 | .all i φ=>
  let i':=a+i
  .all i' (lU (i'+1) (uP f i i') φ)
private lemma qB{M:Z}(c:SF)(a:N)(f:N->N)(h:∀k<a6 c,f k<a)(env:N->Z):(lU a f c).Eval M env↔c.Eval M (
  env∘f):=by
 induction c generalizing a f env with
 |mem i j=>rfl
 |eq i j=>rfl
 |neg c l=>exact nC (l a f h env)
 |conj c p d e=>
  exact aC (d a f (λ k g=>h k (l1 g (xL _ _))) env) (e a f (λ k g=>h k (l1 g (xR _ _))) env)
 |all i c l=>
  simp only[lU,sV];refine f2 λ x _=> ?_
  have hf':∀k <a6 c,uP f i (a+i) k<a+i+1:=by
    intro k g
    by_cases b:k=i
    . subst b;simp
    . rw[uN b]
      have:=h k (l1 g (xR _ _));omega
  rw[l (a+i+1) _ hf' (uP env (a+i) x)];refine sS λ k g=> ?_
  by_cases b:k=i
  . subst b;simp[Function.comp]
  . simp only[fO,uN b]
    have o:f k<a:=h k (l1 g (xR _ _));have m:f k≠a+i:=by omega
    exact uN m x env
private lemma nc{h:SF}(l:h.IsDelta0)(a:N)(f:N->N)(d:∀k <a6 h,f k<a):(lU a f h).IsDelta0:=by
 induction l generalizing a f with
 |mem i j=>exact .mem _ _
 |eq i j=>exact .eq _ _
 |neg _ m=>exact .neg (m a f d)
 |conj _ _ b c=>
  exact .conj (b a f λ k e=>d k (l1 e (xL _ _))) (c a f λ k e=>d k (l1 e (xR _ _)))
 | @ball i j ψ hij _ m=>
  simp only[lU,uS,uN hij.symm]
  have o:f j<a:=by
    refine d j (l1 (n3 (xR i j)) ?_);simp only[a6];exact e3 (xL _ _) (xR _ _)
  refine .ball (a+i) (f j) (by omega) (m (a+i+1) _ λ k e=> ?_)
  by_cases g:k=i
  . subst g;simp
  . rw[uN g]
    have p:f k<a:=d k (l1 e (by
     simp only[a6];exact e3 (xR _ _) (xR _ _)))
    omega
private def aq(n:N)(P:(F0 n->Z)->Prop):Type:=PLift (∃a:SF,a.IsDelta0/\∀(M:Z),TS M->∀env:N->Z,(∀k<n,
 env k∈M)->(a.Eval M env↔P λ k=>env k.1))
private def aq.congr {n:N}{P Q:(F0 n->Z)->Prop}(d:aq n P)(h:∀v,P v↔Q v):aq n Q:=⟨let⟨e,b,c⟩:=d.1
 ⟨e,b,λ M f env a=>(c M f env a).trans (h _)⟩⟩
private def aq.mem {n:N}(i j:F0 n):aq n λ v=>v i∈v j:=⟨⟨.mem i.1 j.1, .mem _ _,λ _ _ _ _=>iR⟩⟩
private def aq.eq {n:N}(i j:F0 n):aq n λ v=>v i=v j:=⟨⟨.eq i.1 j.1, .eq _ _,λ _ _ _ _=>iR⟩⟩
private def aq.neg {n:N}{P:(F0 n->Z)->Prop}(d:aq n P):aq n λ v=>¬P v:=⟨let⟨e,b,c⟩:=d.1
 ⟨.neg e, .neg b,λ M f env a=>nC (c M f env a)⟩⟩
private def aq.conj {n:N}{P Q:(F0 n->Z)->Prop}(g:aq n P)(h:aq n Q):aq n λ v=>P v/\Q v:=⟨let⟨i,d,b⟩:=
  g.1;let⟨j,e,c⟩:=h.1
 ⟨.conj i j, .conj d e,λ M f env a=>aC (b M f env a) (c M f env a)⟩⟩
private def aq.disj {n:N}{P Q:(F0 n->Z)->Prop}(a:aq n P)(b:aq n Q):aq n λ v=>P v\/Q v:=(a.neg.conj
 b.neg).neg.congr λ _=>by tauto
private def aq.imp {n:N}{P Q:(F0 n->Z)->Prop}(a:aq n P)(b:aq n Q):aq n λ v=>P v->Q v:=(a.conj b.neg
 ).neg.congr λ _=>by tauto
private def aq.iff {n:N}{P Q:(F0 n->Z)->Prop}(a:aq n P)(b:aq n Q):aq n λ v=>P v↔Q v:=((a.imp b).conj
 (b.imp a)).congr λ _=>by tauto
private def aq.true_ (n:N):aq n λ _=>True:=⟨⟨.eq 0 0, .eq 0 0,λ _ _ _ _=>by simp[sV]⟩⟩
private def aq.false_ (n:N):aq n λ _=>False:=(aq.true_ n).neg.congr λ _=>not_true
private def aq.comp {m n:N}{P:(F0 m->Z)->Prop}(f:F0 m->F0 n)(i:aq m P):aq n λ v=>P (v∘f):=⟨by
 have⟨c,d,e⟩:=i.1;let g:N->N:=λ k=>if a:k<m then(f ⟨k,a⟩).1 else 0
 have h:∀k <a6 c,g k<n+1:=λ k _=>by
  simp only[g];split_ifs with a
  . exact n7 (f ⟨k,a⟩).2
  . omega
 refine⟨lU (n+1) g c,nc d (n+1) g h,λ M j env b=> ?_⟩;rw[qB c (n+1) g h env]
 refine(e M j (env∘g) λ k a=> ?_).trans (qE (cA P (funext λ k=>by simp[Function.comp,g,k.2])))
 simp only[fO,g,d1 a];exact b _ (f ⟨k,a⟩).2⟩
private def aq.ball {n:N}(j:F0 n){P:(F0 (n+1)->Z)->Prop}(l:aq (n+1) P):aq n λ v=>∀x∈v j,P (fK v x):=
  ⟨by
 have⟨c,d,e⟩:=l.1;let g:N->N:=λ k=>if k<n+1 then k else 0
 have i:∀k <a6 c,g k<n+2:=λ k _=>by
   simp only[g];split_ifs<;>omega
 refine⟨m9 n j.1 (lU (n+2) g c), .ball n j.1 (g0 j.2) (nc d (n+2) g i),λ M f env a=> ?_⟩
 rw[nb f (g0 j.2) (a j.1 j.2)];refine f2 λ x m=> ?_;let env':=uP env n x
 have henv':∀k <n+1,env' k∈M:=λ k b=>by
   obtain hlt|rfl:=n8.1 b
   . simpa[env',uN (Nat.ne_of_lt hlt)] using a k hlt
   . simpa[env'] using f _ (a j.1 j.2) _ m
 rw[qB c (n+2) g i env'];refine(e M f (env'∘g) λ k b=> ?_).trans (qE (cA P (funext λ k=> ?_)))
 . dsimp only[fO,g];rw[i1 b];exact henv' k b
 . dsimp only[fO,g,env',fK];rw[i1 k.2]
   split_ifs with hlt
   . simp[uN (Nat.ne_of_lt hlt)]
   . have h:k.1=n:=by omega
     simp[h]⟩
private def aq.bex {n:N}(j:F0 n){P:(F0 (n+1)->Z)->Prop}(a:aq (n+1) P):aq n λ v=>∃x∈v j,P (fK v x):=(
  aq.ball j a.neg).neg.congr λ _=>by simp
open aq renaming mem->dM,eq->dE,ball->dA,bex->dX,conj->G,disj->dZ
private abbrev D:=@aq.comp
private abbrev dI n{P}(h:aq n P):=h
private lemma bG{M:Z}(h:KP M):TS M:=h.2.1
private lemma ir{M:Z}(h:KP M){x y}(a:x∈M)(b:y∈M):({x,y}:Z)∈M:=h.2.2.1 x a y b
private lemma c9{M:Z}(h:KP M){x}(a:x∈M):zU x∈M:=h.2.2.2.1 x a
private lemma pZ{M:Z}(h:KP M):∃w∈M,(∅:Z)∈w/\∀x∈w,iT x x∈w:=h.2.2.2.2.1
private lemma bL{M:Z}(h:KP M):(∅:Z)∈M:=by have⟨w,a,b,_⟩:=pZ h;exact bG h w a ∅ b
private lemma fQ{M:Z}(h:KP M){x}(a:x∈M):({x}:Z)∈M:=by have:=ir h a a;rwa[q1] at this
private lemma jx{M:Z}(h:KP M){x y}(b:x∈M)(c:y∈M):x∪y∈M:=by
 have d:=c9 h (ir h b c);have a:zU ({x,y}:Z)=x∪y:=by ext z;simp
 rwa[a] at d
private lemma b9{M:Z}(h:KP M){x y}(b:x∈M)(c:y∈M):iT x y∈M:=by
 have a:iT x y=({x}:Z)∪y:=by ext z;simp
 rw[a];exact jx h (fQ h b) c
private lemma ba{M:Z}(h:KP M){x y}(a:x∈M)(b:y∈M):I x y∈M:=ir h (fQ h a) (ir h a b)
private lemma l7{M:Z}(h:KP M){n}{P:(F0 (n+1)->Z)->Prop}(o:aq (n+1) P)(p:F0 n->Z)(q:∀k,p k∈M){a}(l:a∈
  M):a.sep (λ x=>P (fN x p))∈M:=by
 have⟨⟨m,d,e⟩⟩:=o;let env:N->Z:=λ k=>if hk:0<k/\k<n+1 then p ⟨k-1,by omega⟩ else ∅
 have b:∀k,env k∈M:=λ k=>by
  dsimp only[env];split_ifs with hk
  . exact q _
  . exact bL h
 have c:=h.2.2.2.2.2.1 m d env b a l
 have f:a.sep (λ x=>m.Eval M (uP env 0 x))=a.sep (λ x=>P (fN x p)):=by
  ext x;simp only[mS];refine aR λ g=> ?_
  have i:x∈M:=bG h a l x g
  refine(e M (bG h) (uP env 0 x) λ k _=> ?_).trans (qE (cA P (funext λ k=> ?_)))
  . obtain _|k:=k
    . simpa using i
    . simp[b]
  . refine fC (by simp) (λ j=> ?_) k
    have r:0<j.1+1/\j.1+1<n+1:=⟨sP _,n6 j.2⟩;change uP env 0 x (j.1+1)=p j;rw[uN (q5 j.1)]
    dsimp only[env];rw[d1 r];rfl
 rwa[f] at c
private lemma bD{M:Z}(h:KP M){n}{P:(F0 (n+1)->Z)->Prop}(c:aq (n+1) P)(p:F0 n->Z)(d:∀k,p k∈M){a}(e:a∈
  M){Q:Z->Prop}(f:∀x∈a,Q x↔P (fN x p)):a.sep Q∈M:=by
 have b:a.sep Q=a.sep (λ x=>P (fN x p)):=zE λ x=>by simp only[mS];exact aR (f x)
 exact b▸l7 h c p d e
private lemma h8{n}{a:Type*}(v:F0 n->a)(x:a)(i:F0 (n+1))(b:i.1<n): @fK n (λ _=>a) v x i=v ⟨i.1,b⟩:=
  by
 let j:F0 n:=⟨i.1,b⟩;have c:i=(kS j):=fX rfl;change @fK n (λ _=>a) v x i=v j;rw[c,kC]
private lemma mw{n}{a:Type*}(v:F0 n->a)(x:a)(i:F0 (n+1))(b:i.1=n): @fK n (λ _=>a) v x i=x:=by
 have c:i=fL n:=fX b;rw[c,kL]
private lemma ko{n}{a:Type*}(v:F0 (n+1)->a)(x:a): @fK (n+1) (λ _=>a) v x 0=v 0:=h8 v x 0 (n5 n)
private lemma l9{n:N}{a:Type*}(v:F0 (n+2)->a)(x:a): @fK (n+2) (λ _=>a) v x 1=v 1:=h8 v x 1 (n6 (n5 n
 ))
private lemma tL{n:N}{a:Type*}(v:F0 (n+3)->a)(x:a): @fK (n+3) (λ _=>a) v x 2=v 2:=h8 v x 2 (n6 (n6 (
 n5 n)))
private lemma gX{M:Z}(h:KP M){n}{P:(F0 (n+2)->Z)->Prop}(v:aq (n+2) P)(p:F0 n->Z)(w:∀k,p k∈M){a}(o:a∈
  M)(g:∀x∈a,∃y∈M,P (fN x (fN y p))):∃b∈M,∀x∈a,∃y∈b,P (fN x (fN y p)):=by
 have⟨⟨t,q,r⟩⟩:=v;let env:N->Z:=λ k=>if hk:2<=k/\k<n+2 then p ⟨k-2,by omega⟩ else ∅
 have d:∀k,env k∈M:=λ k=>by
  dsimp only[env];split_ifs with hk
  . exact w _
  . exact bL h
 have e:∀x∈M,∀y∈M,t.Eval M (uP (uP env 0 x) 1 y)↔P (fN x (fN y p)):=by
  intro x z y m;let e':=uP (uP env 0 x) 1 y
  have he':∀k <n+2,e' k∈M:=λ k _=>by
   obtain _|_|k:=k
   . simpa[e'] using z
   . simpa[e'] using m
   . simpa[e'] using d (k+2)
  refine(r M (bG h) e' he').trans (qE (cA P (funext λ k=> ?_)))
  refine fC (by simp[e']) (λ j=>fC (by simp[e']) (λ l=> ?_) j) k
  have A:2<= l.1+2/\l.1+2<n+2:=⟨by omega,by omega⟩;change uP (uP env 0 x) 1 y (l.1+2)=p l
  rw[uN (by omega:l.1+2≠1),uN (by omega:l.1+2≠0)];dsimp only[env];rw[d1 A];rfl
 rcases h.2.2.2.2.2.2 t q env d a o (λ x c=>let⟨y,m,f⟩:=g x c
   ⟨y,m,(e x (bG h a o x c) y m).2 f⟩) with ⟨b,u,s⟩
 exact⟨b,u,λ x c=>let⟨y,i,f⟩:=s x c
  ⟨y,i,(e x (bG h a o x c) y (bG h b u y i)).1 f⟩⟩
private lemma lV{M:Z}(h:KP M){n}{P Q:(F0 (n+2)->Z)->Prop}(v:aq (n+2) P)(B:aq (n+2) Q)(p:F0 n->Z)(y:∀
  k,p k∈M){a}(z:a∈M)(R:Z->Prop)(j:∀x∈a,R x↔∃w∈M,P (fN x (fN w p)))(l:∀x∈a,¬R x↔∃w∈M,Q (fN x (fN w p)
  )):a.sep R∈M:=by
 have m:∀x∈a,∃w∈M,P (fN x (fN w p))\/Q (fN x (fN w p)):=λ x A=>by
   by_cases r:R x
   . have⟨w,s,c⟩:=(j x A).1 r;exact⟨w,s,oI c⟩
   . have⟨w,s,f⟩:=(l x A).1 r;exact⟨w,s,oR f⟩
 have⟨b,t,u⟩:=gX h (dZ v B) p y z m
 let o:F0 (n+2)->F0 (n+3):=fC 0 (fC (fL (n+2)) λ k=>k.succ.succ.castSucc)
 let hP':=dX (1:F0 (n+2)) (v.comp o);have q:=l7 h hP' (fN b p) (fC t y) z
 convert q using 1;ext x;simp only[mS];refine aR λ g=> ?_
 have e:∀w,(fK (fN x (fN b p)) w∘o)=fN x (fN w p):=λ w=>by
   funext i;refine fC ?_ (fC ?_ λ k=> ?_) i
   . exact ko _ _
   . exact kL _ _
   . exact kC _ _ _
 constructor
 . intro r
   obtain⟨w,d,c|f⟩:=u x g
   . exact⟨w,d,(e w).symm▸c⟩
   . exact fE (((l x g).2 ⟨w,bG h b t w d,f⟩) r)
 . rintro⟨w,d,c⟩
   rw[e w] at c;exact(j x g).2 ⟨w,bG h b t w d,c⟩
private def kp:aq 3 (λ v=>v 0=({v 1,v 2}:Z)):=(G (dA 0 (dZ (dE 3 1) (dE 3 2))) (G (dM 1 0) (dM 2 0))
  ).congr λ v=>by
 constructor
 . rintro⟨b,c,d⟩;ext t;simp only[mI,m1]
   exact⟨λ a=>b t a,by rintro(rfl|rfl);exact c;exact d⟩
 . intro he;rw[he]
   refine⟨λ t a=> ?_,by simp,by simp⟩;change t=v 1\/t=v 2;simpa using a
private def bx:aq 3 (λ v=>v 0=I (v 1) (v 2)):=by
 have f:aq 4 (λ v=>v 3=({v 1,v 1}:Z)):=(D ![3,1,1] kp)
 have g:aq 4 (λ v=>v 3=({v 1,v 2}:Z)):=(D ![3,1,2] kp)
 refine(G (dA 0 (dZ f g)) (G (dX 0 f) (dX 0 g))).congr λ v=> ?_;simp only[fK,q1,I];constructor
 . rintro⟨i,⟨_,c,a⟩,⟨_,d,b⟩⟩
   ext u;simp only[mI,m1]
   exact⟨λ e=>i u e,by rintro(rfl|rfl);exact a▸c;exact b▸d⟩
 . intro he;rw[he]
   have a:∀u:Z,(@fK 3 (λ _=>Z) v u 3={@fK 3 (λ _=>Z) v u 1})↔u={v 1}:=λ u=>by
    rw[mw v u 3 rfl,l9 v u]
   have b:∀u:Z,(@fK 3 (λ _=>Z) v u 3={@fK 3 (λ _=>Z) v u 1,@fK 3 (λ _=>Z) v u 2})↔u={v 1,v 2}:=λ u=>
     by
    rw[mw v u 3 rfl,l9 v u,tL v u]
   refine⟨λ u e=> ?_,⟨{v 1},by simp,show _ from (a {v 1}).2 rfl⟩,⟨{v 1,v 2},by simp,show _ from (b {
    v 1,v 2}).2 rfl⟩⟩;obtain h|h:=(by simpa[I] using e:u={v 1}\/u={v 1,v 2})
   . exact oI ((a u).2 h)
   . exact oR ((b u).2 h)
private def aJ:aq 3 (λ v=>(I (v 0) (v 1))∈v 2):=(dX 2 (D ![3,0,1] bx)).congr λ v=>by
 change (∃x∈v 2,x=I (v 0) (v 1))↔(I (v 0) (v 1))∈v 2;simp
private def dq:aq 2 (λ v=>v 0⊆v 1):=(dA 0 (dM 2 1)).congr λ _=>iR
private def bJ:aq 1 (λ v=>v 0=∅):=(dA 0 (aq.false_ 2)).congr λ _=>by simp[ZFSet.ext_iff]
private def kH:aq 1 (λ v=>(∅:Z)∈v 0):=(dX 0 (D ![1] bJ)).congr λ v=>by
 change (∃x∈v 0,x=∅)↔(∅:Z)∈v 0;simp
private def ck:aq 2 (λ v=>v 0=iT (v 1) (v 1)):=(G (dA 0 (dZ (dE 2 1) (dM 2 1))) (G (dM 1 0) (dA 1 (
 dM 2 0)))).congr λ v=>by
 constructor
 . rintro⟨c,d,e⟩;ext z;simp only[mI]
   exact⟨λ a=>c z a,by rintro(rfl|a);exact d;exact e z a⟩
 . intro b
   refine⟨λ z a=> ?_,b▸mI.2 (oI rfl),λ z a=> ?_⟩
   . rw[b] at a;exact show z=v 1\/z∈v 1 from mI.1 a
   . change z∈v 0;rw[b];exact mI.2 (oR a)
private def r5:aq 3 (λ v=>v 0=iT (v 1) (v 2)):=(G (dA 0 (dZ (dE 3 1) (dM 3 2))) (G (dM 1 0) (D ![2,0
 ] dq))).congr λ v=>by
 constructor
 . rintro⟨c,d,e⟩;ext z;simp only[mI]
   exact⟨λ a=>c z a,by rintro(rfl|a);exact d;exact e a⟩
 . intro b
   refine⟨λ z a=> ?_,b▸mI.2 (oI rfl),λ z a=> ?_⟩
   . rw[b] at a;exact show z=v 1\/z∈v 2 from mI.1 a
   . change z∈v 0;rw[b];exact mI.2 (oR a)
private def eQ:aq 4 (λ v=>v 0=iT (I (v 1) (v 2)) (v 3)):=(G (dA 0 (dZ (D ![4,1,2] bx) (dM 4 3))) (G
 (D ![1,2,0] aJ) (D ![3,0] dq))).congr λ v=>by
 constructor
 . rintro⟨c,d,e⟩;ext z;simp only[mI]
   exact⟨λ a=>c z a,by rintro(rfl|a);exact d;exact e a⟩
 . intro b
   refine⟨λ z a=> ?_,?_,λ z a=> ?_⟩
   . rw[b] at a;exact show z=I (v 1) (v 2)\/z∈v 3 from mI.1 a
   . change (I (v 1) (v 2))∈v 0;rw[b];exact mI.2 (oI rfl)
   . change z∈v 0;rw[b];exact mI.2 (oR a)
private lemma cv{M:Z}(h:KP M){n}{P:(F0 (n+2)->Z)->Prop}(v:aq (n+2) P)(p:F0 n->Z)(w:∀k,p k∈M){a}(z:a∈
  M)(F:Z->Z)(m:∀x∈a,∀y∈M,y=F x↔P (fN x (fN y p)))(j:∀x∈a,F x∈M):∃o∈M,∀y,y∈o↔∃x∈a,y=F x:=by
 have⟨b,q,r⟩:=gX h v p w z (λ x s=>⟨F x,j x s,(m x s (F x) (j x s)).1 rfl⟩)
 let g:F0 (n+2)->F0 (n+3):=fC (fL (n+2)) (fC 0 λ k=>k.succ.succ.castSucc)
 have l:=l7 h (dX (1:F0 (n+2)) (v.comp g))
   (fN a p) (fC z w) q
 refine⟨_,l,λ y=> ?_⟩;simp only[mS]
 have e:∀x,(fK (fN y (fN a p)) x∘g)=fN x (fN y p):=λ x=>by
   funext i;refine fC ?_ (fC ?_ λ k=> ?_) i
   . exact kL _ _
   . exact ko _ _
   . exact kC _ _ _
 constructor
 . rintro⟨t,x,c,d⟩
   rw[e x] at d;exact⟨x,c,(m x c y (bG h b q y t)).2 d⟩
 . rintro⟨x,c,rfl⟩
   have⟨u,f,d⟩:=r x c;have hy':u=F x:=(m x c u (bG h b q u f)).2 d;refine⟨hy'▸f,x,c,?_⟩
   change P (fK (fN (F x) (fN a p)) x∘g);rw[e x,<-hy'];exact d
private lemma f4{M:Z}(h:KP M){n}{P:(F0 (n+3)->Z)->Prop}(L:aq (n+3) P)(p:F0 n->Z)(Q:∀k,p k∈M){a}(R:a∈
  M)(F:Z->Z)(H:∀x∈a,∀y∈M,y=F x↔∃w∈M,P (fN x (fN y (fN w p))))(r:∀x∈a,F x∈M):∃J∈M,∀y,y∈J↔∃x∈a,y=F x:=
  by
 let l:F0 3->F0 (n+5):= ![1,kS (fL (n+3)),fL (n+4)]
 let m:F0 (n+3)->F0 (n+5):=fC 0 (fC (kS (fL (n+3)))
     (fC (fL (n+4)) λ k=>k.succ.succ.castSucc.castSucc.castSucc))
 have S:=dX (1:F0 (n+2)) (dX (fL (n+2))
   (dX (kS (fL (n+2))) (G (bx.comp l) (L.comp m))))
 have e:∀x z u y w,(fK (fK (fK (fN x (fN z p)) u) y) w∘m)=fN x (fN y (fN w p)):=λ x z u y w=>by
   funext i;refine fC ?_ (fC ?_ (fC ?_ λ k=> ?_)) i
   . exact(ko _ _).trans ((ko _ _).trans (ko _ _))
   . exact(kC _ _ _).trans (kL _ _)
   . exact kL _ _
   . exact(kC _ _ _).trans ((kC _ _ _).trans (kC _ _ _))
 have s:∀x∈a,∃z∈M,∃u∈z,∃y∈u,∃w∈u,z=I y w/\P (fN x (fN y (fN w p))):=λ x t=>by
   have⟨w,T,c⟩:=(H x t (F x) (r x t)).1 rfl
   exact⟨I (F x) w,ba h (r x t) T,{F x,w},by
     simp[I],
     F x,by simp,w,by simp,rfl,c⟩
 rcases gX h S p Q R (λ x t=>by
   obtain⟨z,V,u,o,y,v,w,A,W,c⟩:=s x t;refine⟨z,V,u,show u∈z from o,y,?_,w,?_,?_,?_⟩
   . rwa[kL]
   . rwa[kC,kL]
   . change @fK (n+4) (λ _=>Z) _ w 1=(@fK (n+4) (λ _=>Z) _ w (kS (fL (n+3)))).pair (@fK (n+4) (λ _=>
     Z) _ w (fL (n+4)))
     rw[l9,l9,l9,kC,kL,kL];exact W
   . change P (fK (fK (fK (fN x (fN z p)) u) y) w∘m)
     rwa[e x z u y w]
   ) with ⟨b,X,K⟩
 let U:=zU (zU b);have q:U∈M:=c9 h (c9 h X);let B:F0 (n+3)->F0 (n+5):=fC (kS (fL (n+3)))
     (fC 0 (fC (fL (n+4)) λ k=>k.succ.succ.succ.castSucc.castSucc))
 have f:∀y x w,(fK (fK (fN y (fN a (fN U p))) x) w∘B)=fN x (fN y (fN w p)):=λ y x w=>by
   funext i;refine fC ?_ (fC ?_ (fC ?_ λ k=> ?_)) i
   . exact(kC _ _ _).trans (kL _ _)
   . exact(ko _ _).trans (ko _ _)
   . exact kL _ _
   . exact(kC _ _ _).trans (kC _ _ _)
 have C:=l7 h (dX (1:F0 (n+3)) (dX (2:F0 (n+4)) (L.comp B)))
   (fN a (fN U p)) (fC R (fC q Q)) q
 refine⟨_,C,λ y=> ?_⟩;simp only[mS];constructor
 . rintro⟨g,x,d,w,j,c⟩
   rw[f y x w] at c;exact⟨x,d,(H x d y (bG h U q y g)).2 ⟨w,bG h U q w j,c⟩⟩
 . rintro⟨x,d,rfl⟩
   obtain⟨z,E,u,o,y,v,w,A,_,c⟩:=K x d;have huz':u∈z:=by simpa[Fin.snoc_last,kC] using o
   have hyu':y∈u:=by simpa[Fin.snoc_last,kC] using v
   have hwu':w∈u:=by simpa[Fin.snoc_last,kC] using A
   have hpw':P (fN x (fN y (fN w p))):=by
     rw[<-e x z u y w];exact c
   have g:y∈U:=mU.2 ⟨u,mU.2 ⟨z,E,huz'⟩,hyu'⟩;have j:w∈U:=mU.2 ⟨u,mU.2 ⟨z,E,huz'⟩,hwu'⟩;have c:=hpw'
   have hy:y=F x:=(H x d y (bG h U q y g)).2 ⟨w,bG h U q w j,c⟩
   rw[<-hy];exact⟨g,x,d,w,j,(f y x w).symm▸c⟩
private def cm(A B:Z):Z:=zU (zR λ x:{x//x∈A}=>zR λ y:{y//y∈B}=>x.1.pair y.1)
private lemma aM{A B z:Z}:z∈cm A B↔∃x∈A,∃y∈B,z=(I x y):=by
 simp only[cm,mU,mR,Subtype.exists];constructor
 . rintro⟨_,⟨x,a,rfl⟩,b⟩
   obtain⟨⟨y,c⟩,rfl⟩:=mR.1 b;exact⟨x,a,y,c,rfl⟩
 . rintro⟨x,a,y,c,rfl⟩
   exact⟨_,⟨x,a,rfl⟩,mR.2 ⟨⟨y,c⟩,rfl⟩⟩
private lemma b7{M:Z}(h:KP M){A B}(m:A∈M)(j:B∈M):cm A B∈M:=by
 have b:∀x∈A,(zR λ y:{y//y∈B}=>x.pair y.1)∈M:=λ x e=>by
   have f:=bG h A m x e;obtain⟨o,g,a⟩:=cv h (D ![1,2,0] bx) ![x] (fC f e0) j (λ y=>(I x y)) (λ _ _ _
     _=>iR) (λ y c=>ba h f (bG h B j y c));convert g using 1;ext z;simp[a,uW]
 have p:aq 3 (λ v=>(∀z∈v 1,∃y∈v 2,z=I (v 0) y)/\(∀y∈v 2,I (v 0) y∈v 1)):=(G (dA 1 (dX 2 (D ![3,0,4]
   bx))) (dA 2 (D ![0,3,1] aJ)))
 rcases cv h p ![B] (fC j e0) m (λ x=>zR λ y:{y//y∈B}=>x.pair y.1) (λ x _ s _=>by
    simp only[cZ,q3];constructor
    . intro k;rw[k];exact⟨λ z d=>by
       obtain⟨y,rfl⟩:=mR.1 d;exact⟨y.1,y.2,rfl⟩,
       λ y c=>mR.2 ⟨⟨y,c⟩,rfl⟩⟩
    . rintro⟨q,r⟩;ext z;simp only[mR,Subtype.exists]
      exact⟨λ d=>by
       rcases q z d with ⟨y,c,rfl⟩;exact⟨y,c,rfl⟩,
       λ⟨y,c,k⟩=>k▸r y c⟩)
   b with ⟨t,i,a⟩
 convert c9 h i using 1;ext z;simp only[cm,mU,a];constructor
 . rintro⟨_,l,d⟩
   obtain⟨⟨x,e⟩,rfl⟩:=mR.1 l;exact⟨_,⟨x,e,rfl⟩,d⟩
 . rintro⟨_,⟨x,e,rfl⟩,d⟩
   exact⟨_,mR.2 ⟨⟨x,e⟩,rfl⟩,d⟩
private def fR(x:Z):Prop:=TS x/\∀y∈x,TS y
private def qC:=dI 1 (dA 0 (dA 1 (dM 2 0)))
private def kI:aq 1 (λ v=>fR (v 0)):=(G qC (dA 0 (D ![1] qC)))
private lemma be(x:Z):x∉x:=by
 have a:=mW.apply x
 induction a with
 |intro z _ c=>exact λ b=>c z b b
private lemma mx{x y:Z}(b:x∈y)(a:y∈x):False:=by
 have c:=mW.apply x
 induction c generalizing y with
 |intro z _ d=>exact d y a a b
private lemma nd{x y:Z}(a:fR x)(b:y∈x):fR y:=⟨a.2 y b,λ z c=>a.2 z (a.1 y b z c)⟩
private lemma oG(x:Z):Small.{0} {y:Z//y∈x}:=by
 induction x using ZFSet.inductionOn with
 |h p _=>
  rcases p with ⟨b,A⟩
  let g:b->{y:Z//y∈ZFSet.mk ⟨b,A⟩}:=λ a=>⟨ZFSet.mk (A a),ZFSet.mk_mem_iff.2 ⟨a,PSet.Equiv.refl _⟩⟩
  exact small_of_surjective (f:=g) λ⟨y,c⟩=>Quot.inductionOn y (λ q d=>by
   rcases ZFSet.mk_mem_iff.1 (show ZFSet.mk q∈ZFSet.mk ⟨b,A⟩ from d) with ⟨a,e⟩
   exact⟨a,sX (ZFSet.eq.2 (PSet.Equiv.symm e))⟩) c
private def pK{a:Type*}[Small.{0} a] (f:a->Y):Y:=⨆i:a,oS (f i)
private lemma nJ{a:Type*}[Small.{0} a] (f:a->Y) (i:a):f i<pK f:=l1 (lT (f i)) (le_ciSup (bS.2 iI) i)
private lemma nY{b:Type*}[Small.{0} b] {f:b->Y} {c:Y}:c<pK f↔∃i:b,c<= f i:=by
 constructor
 . intro h
   by_contra a;have d:pK f<=c:=ciSup_le' λ i=>sO (lG λ e=>a ⟨i,e⟩);exact not_le_of_gt h d
 . rintro⟨i,e⟩;exact l2 e (nJ f i)
private lemma ma(a:Y):Ordinal.type (qO a).r=a:=Quot.out_eq a
private lemma fu{a b:Y}(c:b<a):∃i:(qO a).α,tI (qO a).r i=b:=tJ (qO a).r (by rwa[ma])
private def an(α:Y):Z:=lR α ∅ (λ _ x=>iT x x) λ a _ b=>zU (zR λ i:(qO a).α=>b (tI (qO a).r i) (tS i)
 )
private lemma dh:an 0=∅:=by simp[an]
private lemma bf(a:Y):an (oS a)=iT (an a) (an a):=by rw[sA];simp[an]
private lemma oH{a:Y}(b:iL a){x:Z}:x∈an a↔∃e <a,x∈an e:=by
 unfold an;rw[rL _ _ _ _ b];simp only[mU,mR];refine⟨λ⟨_,⟨i,rfl⟩,c⟩=>⟨_,tS i,c⟩,λ⟨e,d,c⟩=> ?_⟩
 obtain⟨i,rfl⟩:=fu d;exact⟨_,⟨i,rfl⟩,c⟩
private lemma ar(c:Y)(x:Z):x∈an c↔∃d <c,x=an d:=by
 induction c using lR with
 |zero=>simp[dh]
 |add_one c g=>
  rw[<-sA,bf,mI,g];constructor
  . rintro(rfl|⟨d,a,rfl⟩)
    . exact⟨c,lT c,rfl⟩
    . exact⟨d,l3 a (lT c),rfl⟩
  . rintro⟨d,a,rfl⟩
    obtain hlt|rfl:=lt_or_eq_of_le (lS.1 a)
    . exact oR ⟨d,hlt,rfl⟩
    . exact oI rfl
 |limit i e g=>
  rw[oH e];constructor
  . rintro⟨d,a,h⟩
    obtain⟨f,b,rfl⟩:=(g d a).1 h;exact⟨f,l3 b a,rfl⟩
  . rintro⟨f,b,rfl⟩
    exact⟨oS f,e.succ_lt b,(g _ (e.succ_lt b)).2 ⟨f,lT f,rfl⟩⟩
private lemma aj{b a:Y}:an b∈an a↔b<a:=by
 refine⟨λ h=> ?_,λ h=>(ar a _).2 ⟨b,h,rfl⟩⟩;obtain⟨f,c,d⟩:=(ar a _).1 h;by_contra e
 obtain hlt|rfl:=lt_or_eq_of_le (not_lt.1 e)
 . exact mx h ((ar b _).2 ⟨a,hlt,rfl⟩)
 . have g:an f∈an a:=(ar a _).2 ⟨f,c,rfl⟩
   rw[<-d] at g;exact be _ g
private lemma bl:fI an:=λ a b h=>by
 obtain hlt|rfl|hgt:=lY a b
 . have:=aj.2 hlt;rw[h] at this;exact absurd this (be _)
 . rfl
 . have:=aj.2 hgt;rw[h] at this;exact absurd this (be _)
private lemma b5(b:Y):fR (an b):=by
 refine⟨λ y c z h=> ?_,λ y c u i v j=> ?_⟩
 . obtain⟨d,e,rfl⟩:=(ar b y).1 c
   obtain⟨g,a,rfl⟩:=(ar d z).1 h;exact aj.2 (l3 a e)
 . obtain⟨d,_,rfl⟩:=(ar b y).1 c
   obtain⟨g,a,rfl⟩:=(ar d u).1 i;obtain⟨k,f,rfl⟩:=(ar g v).1 j;exact aj.2 (l3 f a)
private lemma dU(x:Z):fR x↔∃b:Y,x=an b:=by
 refine⟨λ c=> ?_,by rintro⟨b,rfl⟩;exact b5 b⟩
 induction x using mW.induction with
 |h x g=>
  let f:{y//y∈x}->Y:=λ y=>cH (g y.1 y.2 (nd c y.2))
  have d:∀y:{y//y∈x},y.1=an (f y):=λ y=>cS (g y.1 y.2 (nd c y.2));have a:Small.{0} {y//y∈x}:=oG x
  refine⟨@pK {y//y∈x} a f,zE λ z=> ?_⟩;rw[ar];constructor
  . intro hz;exact⟨f ⟨z,hz⟩,@nJ _ a f ⟨z,hz⟩,d ⟨z,hz⟩⟩
  . rintro⟨h,e,rfl⟩
    obtain⟨y,i⟩:=(@nY _ a f h).1 e;obtain hlt|rfl:=lt_or_eq_of_le i
    . exact c.1 y.1 y.2 _ (d y▸aj.2 hlt)
    . rw[<-d y];exact y.2
private lemma bZ(n:N):O n=an n:=by
 induction n with
 |zero=>simp[O,dh]
 |succ n a=>
  rw[O,a,show((n+1:N):Y)=oS (n:Y) from by
   rw[sA];norm_cast,bf]
private lemma ai{i j}:O i∈O j↔i<j:=by rw[bZ,bZ,aj];exact_mod_cast iR
private lemma aG{n}{x:Z}:x∈O n↔∃i <n,x=O i:=by
 rw[bZ,ar];constructor
 . rintro⟨c,a,rfl⟩
   obtain⟨i,rfl⟩:=lO.1 (l3 a (nQ n));exact⟨i,by exact_mod_cast a,(bZ i).symm⟩
 . rintro⟨i,b,rfl⟩
   exact⟨i,by exact_mod_cast b,bZ i⟩
private lemma ao:fI natToZF:=λ _ _ h=>by
 rw[bZ,bZ] at h;exact Nat.cast_injective (bl h)
private def al:Z:=an o0
private lemma aa{x:Z}:x∈al↔∃n:N,x=O n:=by
 rw[al,ar];constructor
 . rintro⟨b,a,rfl⟩
   obtain⟨n,rfl⟩:=lO.1 a;exact⟨n,(bZ n).symm⟩
 . rintro⟨n,rfl⟩
   exact⟨n,nQ n,bZ n⟩
private def kJ(x:Z):Prop:=fR x/\∃y∈x,x=iT y y
private def th(x:Z):Prop:=fR x/\(x=∅\/kJ x)/\∀y∈x,y=∅\/kJ y
private def sY:aq 1 (λ v=>th (v 0)):=by
 have a:=dI 1 (G kI (dX 0 (D ![0,1] ck)))
 exact(G kI (G (dZ bJ a) (dA 0 (dZ (D ![1] bJ) (D ![1] a)))))
private lemma r6(x:Z):th x↔x∈al:=by
 rw[aa];constructor
 . rintro⟨d,b,e⟩
   obtain⟨j,rfl⟩:=(dU x).1 d
   by_cases f:j< o0
   . obtain⟨n,rfl⟩:=lO.1 f
     exact⟨n,(bZ n).symm⟩
   . have c:an o0=∅\/kJ (an o0):=by
       obtain he|hlt':=qL (not_lt.1 f)
       . exact he▸b
       . exact e _ (aj.2 hlt')
     obtain hemp|⟨_,y,g,hins⟩:=c
     . have i:an 0∈an Ordinal.omega0:=aj.2 oP
       rw[hemp] at i;simp at i
     . obtain⟨k,h,rfl⟩:=(ar _ y).1 g
       rw[<-bf] at hins;exact absurd (bl hins▸oM.succ_lt h) (lF _)
 . rintro⟨n,rfl⟩
   have a:∀m:N,O m=∅\/kJ (O m):=λ m=>by
     obtain _|m:=m
     . exact oI rfl
     . exact oR ⟨bZ (m+1)▸b5 _,O m,ai.2 (n4 m),rfl⟩
   refine⟨bZ n▸b5 _,a n,λ y g=> ?_⟩;obtain⟨m,_,rfl⟩:=aG.1 g;exact a m
private lemma a7{M:Z}(h:KP M):al∈M:=by
 have⟨w,d,e,a⟩:=pZ h;convert l7 h sY (![]:F0 0->Z) (e0) d using 1
 ext x;simp only[mS,cZ,r6]
 refine⟨λ b=>⟨?_,b⟩,λ b=>b.2⟩;have⟨n,c⟩:=aa.1 b;rw[c];clear b c
 induction n with
 |zero=>exact e
 |succ n f=>exact a _ f
private lemma bc{M:Z}(h:KP M)(n:N):O n∈M:=bG h al (a7 h) _ (aa.2 ⟨n,rfl⟩)
private def aT(k:Z):N:= @dite _ (∃n:N,k=O n) (pD _) (λ a=>cH a) (λ _=>0)
private lemma ae(n:N):aT (O n)=n:=by
 have a:∃m:N,O n=O m:=⟨n,rfl⟩;dsimp only[aT];rw[d1 a];exact ao (cS a).symm
private def av(f A:Z):Prop:=(∀p∈f,∃u∈p,∃x∈A,∃y∈u,p=I x y)/\(∀x∈A,∃p∈f,∃u∈p,∃y∈u,p=I x y)/\(∀x∈A,∀a∈f
 ,∀e∈a,∀b∈e,a=I x b->∀c∈f,∀g∈c,∀d∈g,c=I x d->b=d)
private def cM:aq 2 (λ v=>av (v 0) (v 1)):=by
 have a:aq 2 _:=dA 0 (dX 2 (dX 1 (dX 3
  (D ![2,4,5] bx))))
 have b:aq 2 _:=dA 1 (dX 0 (dX 3 (dX 4
  (D ![3,2,5] bx))))
 have c:aq 2 _:=dA 1 (dA 0 (dA 3 (dA 4
  ((D ![3,2,5] bx).imp (dA 0 (dA 6 (dA 7 ((D ![6,2,8] bx).imp (dE 5 8)))))))))
 exact(G a (G b c))
private lemma bi{f A:Z}:av f A↔(∀p∈f,∃x∈A,∃y,p=I x y)/\(∀x∈A,∃! y,I x y∈f):=by
 constructor
 . rintro⟨g,e,l⟩
   refine⟨λ p d=>by
     rcases g p d with ⟨_,_,x,a,y,_,rfl⟩;exact⟨x,a,y,rfl⟩,
     λ x a=> ?_⟩
   obtain⟨_,d,_,_,y,_,rfl⟩:=e x a;exact⟨y,d,λ i h=>l x a _ h {x,i} (by simp[I]) i (by simp) rfl _ d
    {x,y} (by simp[I]) y (by simp) rfl⟩
 . rintro⟨g,e⟩
   refine⟨λ p d=> ?_,λ x a=> ?_,λ x a _ b _ _ j _ e₁ _ c _ _ k _ e₂=>(e x a).unique (e₁▸b) (e₂▸c)⟩
   . obtain⟨x,a,y,rfl⟩:=g p d
     exact⟨{x,y},by simp[I],x,a,y,by simp,rfl⟩
   . have⟨y,m,_⟩:=e x a
     exact⟨I x y,m,{x,y},by simp[I],y,by simp,rfl⟩
private def aF(f x:Z):Z:= @dite _ (∃y,I x y∈f) (pD _) (λ h=>cH h) (λ _=>∅)
private lemma a5{f A x:Z}(b:av f A)(c:x∈A):I x (aF f x)∈f:=by
 have⟨y,d,_⟩:=(bi.1 b).2 x c;have a:∃y,I x y∈f:=⟨y,d⟩;dsimp only[aF];rw[d1 a];exact cS a
private lemma aX{f A x y:Z}(b:av f A)(c:x∈A):aF f x=y↔(I x y)∈f:=by
 have⟨_,_,a⟩:=(bi.1 b).2 x c;exact⟨λ d=>d▸a5 b c,λ e=>(a _ (a5 b c)).trans (a _ e).symm⟩
private def dy{n:N}(b a:F0 n){P:(F0 (n+1)->Z)->Prop}(e:aq (n+1) P):aq n (λ v=>∀p∈v b,∀u∈p,∀y∈u,p=I (
  v a) y->P (fK v y)):=by
 let c:F0 (n+1)->F0 (n+3):=fJ (fL (n+2)) λ k=>(kS (kS (kS k)))
 have d:=dA b (dA (fL n) (dA (fL (n+1))
  ((bx.comp ![kS (kS (fL n)),(kS (kS (kS a))),fL (n+2)]).imp (e.comp c))))
 refine d.congr λ v=>f2 λ p _=> ?_;rw[kL];refine f2 λ u _=> ?_;rw[kL]
 refine f2 λ y _=>imp_congr (show(@fK (n+2) (λ _=>Z) _ y (kS (kS (fL n)))=(@fK (n+2) (λ _=>Z) _ y (
  kS (kS (kS a)))).pair (@fK (n+2) (λ _=>Z) _ y (fL (n+2))))↔p=(I (v a) y) by
   simp only[kC,kL])
  (qE (cA P (funext λ k=> ?_)))
 refine fJ ?_ (λ j=> ?_) k
 . simp only[c,fA,lL,kL]
 . simp only[c,fA,lC,kC]
private lemma ad{f A x:Z}(a:av f A)(b:x∈A){Q:Z->Prop}:(∀p∈f,∀u∈p,∀y∈u,p=I x y->Q y)↔Q (aF f x):=⟨λ h
  =>h _ (a5 a b) {x,aF f x} (by simp[I]) _ (by simp) rfl,λ h _ c _ _ y _ d=>((aX a b).2 (d▸c))▸h⟩
private lemma bA{f g A:Z}(b:av f A)(c:av g A)(h:∀x∈A,aF f x=aF g x):f=g:=by
 ext p;constructor
 . intro hp;obtain⟨x,a,y,rfl⟩:=(bi.1 b).1 p hp
   have:=(aX b a).2 hp;rw[h x a] at this;exact(aX c a).1 this
 . intro hp;obtain⟨x,a,y,rfl⟩:=(bi.1 c).1 p hp
   have:=(aX c a).2 hp;rw[<-h x a] at this;exact(aX b a).1 this
private lemma it:av ∅ ∅:=bi.2 ⟨λ _ h=>by simp at h,λ _ h=>by simp at h⟩
private lemma cj{f A a b:Z}(d:av f A)(i:a∉A):av (iT (I a b) f) (iT a A):=by
 refine bi.2 ⟨λ p j=> ?_,λ x e=> ?_⟩
 . obtain rfl|hpf:=mI.1 j
   . exact⟨a,by simp,b,rfl⟩
   . obtain⟨x,e,y,rfl⟩:=(bi.1 d).1 p hpf
     exact⟨x,mI.2 (oR e),y,rfl⟩
 . obtain rfl|hxA:=mI.1 e
   . refine⟨b,by simp,λ z g=> ?_⟩
     obtain c|hzf:=mI.1 g
     . exact(pI.1 c).2
     . obtain⟨k,h,_,c⟩:=(bi.1 d).1 _ hzf
       exact absurd ((pI.1 c).1▸h) i
   . refine⟨aF f x,mI.2 (oR (a5 d hxA)),λ z g=> ?_⟩
     obtain c|hzf:=mI.1 g
     . exact absurd ((pI.1 c).1▸hxA) i
     . exact((aX d hxA).2 hzf).symm
private lemma cU{f A a b:Z}(c:av f A)(d:a∉A):aF (iT (I a b) f) a=b:=(aX (cj c d) (by simp)).2 (by
  simp)
private lemma cK{f A a b x:Z}(c:av f A)(e:a∉A)(d:x∈A):aF (iT (I a b) f) x=aF f x:=(aX (cj c e) (mI.2
 (oR d))).2 (mI.2 (oR (a5 c d)))
private def a9(A:Z)(F:Z->Z):Z:=zR λ x:{x//x∈A}=>x.1.pair (F x.1)
private lemma bo{A p:Z}{F:Z->Z}:p∈a9 A F↔∃x∈A,p=(I x (F x)):=by simp[a9,uW]
private lemma ab(A:Z)(F:Z->Z):av (a9 A F) A:=by
 refine bi.2 ⟨λ p c=> ?_,λ x a=>⟨F x,bo.2 ⟨x,a,rfl⟩,?_⟩⟩
 . obtain⟨x,a,rfl⟩:=bo.1 c;exact⟨x,a,F x,rfl⟩
 . intro y hy;have⟨d,_,b⟩:=bo.1 hy
   obtain⟨rfl,rfl⟩:=pI.1 b;rfl
private lemma ah{A x:Z}(F:Z->Z)(a:x∈A):aF (a9 A F) x=F x:=(aX (ab A F) a).2 (bo.2 ⟨x,a,rfl⟩)
private def my(s:Z):Z:=(zU (zU s)).sep λ y=>∃k∈al,I k y∈s
private lemma gl{s y:Z}:y∈my s↔∃k∈al,I k y∈s:=by
 simp only[my,mS,mU,uI];exact λ⟨k,_,a⟩=>⟨{k,y},⟨I k y,a,by simp[I]⟩,by simp⟩
private lemma mX{M s:Z}(h:KP M)(a:s∈M):my s∈M:=by
 have b:aq 3 (λ v=>∃k∈v 1,I k (v 0)∈v 2):=(dX 1 (D ![3,0,2] aJ)).congr λ v=>xC λ k=>aR λ _=>
  show(I k (v 0))∈v 2↔(I k (v 0))∈v 2 from iR
 exact bD h b ![al,s] (fC (a7 h) (fC a e0)) (c9 h (c9 h a)) λ _ _=>iR
private def aw{n:N}(j:F0 n){Q:(F0 n->Z)->Z->Prop}(a:aq (n+1) (λ w=>Q (λ k=>w (kS k)) (w (fL n)))):aq
  n (λ v=>∀x∈v j,Q v x):=(dA j a).congr λ _=>f2 λ _ _=>by simp[kC]
private def ap{n:N}(j:F0 n){Q:(F0 n->Z)->Z->Prop}(a:aq (n+1) (λ w=>Q (λ k=>w (kS k)) (w (fL n)))):aq
  n (λ v=>∃x∈v j,Q v x):=(dX j a).congr λ _=>xC λ _=>aR λ _=>by simp[kC]
private def aB{n:N}(a b:F0 n){Q:(F0 n->Z)->Z->Prop}(c:aq (n+1) (λ w=>Q (λ k=>w (kS k)) (w (fL n)))):
  aq n (λ v=>∀p∈v a,∀u∈p,∀y∈u,p=I (v b) y->Q v y):=(dy a b c).congr λ _=>f2 λ _ _=>f2 λ _ _=>f2 λ _
  _=>pR λ _=>by simp[kC]
private def qG{n:N}(q:F0 n){Q:(F0 (n+2)->Z)->Prop}(e:aq (n+2) Q):aq n (λ v=>∃c∈v q,∃a∈c,∃d∈v q,∃b∈d,
  v q=I a b/\Q (fK (fK v a) b)):=ap q (ap (fL n) (ap (kS (kS q)) (ap (fL (n+2)) ((G (bx.comp ![(kS (
  kS (kS q))).castSucc,(kS (fL (n+1))).castSucc,fL (n+3)]) (e.comp (fJ (fL (n+3)) (fJ (kS (fL (n+1))
  ).castSucc λ k=>(kS (kS (kS k))).castSucc)))).congr λ w=>aR λ _=>qE (cA Q (funext (fJ (by simp) (
  fJ (by simp) λ i=>by simp))))))))
private def nf{n:N}(f x:F0 n){Q:(F0 (n+2)->Z)->Prop}(e:aq (n+2) Q):aq n (λ v=>∀p∈v f,∀u∈p,∀y∈u,p=I (
  v x) y->∃c∈y,∃a∈c,∃d∈y,∃b∈d,y=I a b/\Q (fK (fK v a) b)):=
 let g:F0 (n+2)->F0 (n+3):=fJ (fL (n+2))
  (fJ (kS (fL (n+1))) λ k=>(kS (kS (kS k))))
 (dy f x (qG (fL n) (e.comp g))).congr λ v=>f2 λ _ _=>f2 λ _ _=>f2 λ y _=>pR λ _=>by
   simp only[kL];refine xC λ _=>aR λ _=>xC λ a=>aR λ _=>xC λ _=>aR λ _=>xC λ b=>aR λ _=>aR λ _=>qE (
    cA Q (funext (fJ (by simp[g]) (fJ (by simp[g]) λ i=>by simp[g]))))
private lemma e8{M:Z}(h:KP M){r}{c:(F0 (r+3)->Z)->Prop}(z:aq (r+3) c)(p:F0 r->Z)(hp:∀k,p k∈M)(a:N->Z
  )(V:a 0∈M)(W:∀i,a i∈M)(f:∀i:N,∀y:Z,c (fN (O i) (fN (a i) (fN y p)))↔y=a (i+1)):a9 al (λ k=>a (aT k
  ))∈M:=by
 let C:F0 (r+3)->F0 (r+7):=fC (kS (fL (r+3))).castSucc.castSucc
    (fC (kS (fL (r+5))) (fC (fL (r+6)) λ k=>k.succ.succ.succ.castSucc.castSucc.castSucc.castSucc))
 have E:aq (r+3) (λ v=>av (v 1) (v 0)/\(∀e∈v 0,e=∅->∀q∈v 1,∀u∈q,∀y∈u,q=I e y->y=v 2)/\(∀m∈v 0,∀T∈v 0
  ,T=iT m m->∀l∈v 1,∀F∈l,∀o∈F,l=I m o->∀t∈v 1,∀H∈t,∀w∈H,t=I T w->c (fN m (fN o (fN w λ k=>v
  k.succ.succ.succ))))):=(G (D ![1,0] cM) (G (aw 0 ((D ![fL (r+3)] bJ).imp
      (aB 1 (fL (r+3)) (dE (fL (r+4)) 2)))) (aw 0 (aw 0 ((D ![fL (r+4),(kS (fL (r+3)))] ck).imp (aB
       1 (kS (fL (r+3))) (aB 1 (kS (fL (r+4))) ((z.comp C).congr λ _=>qE (cA c (funext (fC rfl (fC
       rfl (fC rfl λ _=>rfl)))))))))))))
 let b (n:N):=a9 (O n) λ k=>a (aT k)
 have B:∀n,b n∈M:=λ n=>by
   induction n with
   |zero=>exact(show b 0=∅ by ext;simp[b,bo,O])▸bL h
   |succ n X=>
    refine(show iT (I (O n) (a n)) (b n)=b (n+1) by
     ext;simp only[b,bo,O,mI]
     exact⟨λ h=>h.elim (λ e=>⟨_,oI rfl,by rwa[ae]⟩) λ⟨x,d,e⟩=>⟨x,oR d,e⟩,λ⟨x,d,e⟩=>d.elim (λ ex=>oI
      (by subst ex;rwa[ae] at e)) λ d=>oR ⟨x,d,e⟩⟩)▸
     b9 h (ba h (bc h n) (W n)) X
 rcases cv h E (fN (a 0) p) (fC V hp) (a7 h) (λ k=>b (aT k)) (λ k J s _=>by
    obtain⟨n,rfl⟩:=aa.1 J;rw[ae];have g:av (b n) (O n):=ab _ _
    refine⟨λ he=>he▸⟨g,λ e K ac=>(ad g K).2 (by
      change aF (b n) e=a 0;rw[ah (A:=O n) _ K,ac];exact cA a (ae 0)),λ m L T P es=>(ad g L).2 ((ad
       g P).2 (by
      obtain⟨i,_,rfl⟩:=aG.1 L
      dsimp only[b];rw[ah (A:=O n) _ L,ah (A:=O n) _ P,ae,show aT T=i+1 from es▸ae (i+1)]
      exact(f i _).2 rfl))⟩,λ⟨j,af,Q⟩=>
     bA j g λ x d=>by
      obtain⟨i,hi,rfl⟩:=aG.1 d;dsimp only[b];rw[ah (A:=O n) _ d,ae]
      induction i with
      |zero=>exact(ad j d).1 (af _ d rfl)
      |succ i X=>
       have h1:=ai.2 (uA hi);have h2:=(ad j d).1 ((ad j h1).1 (Q _ h1 _ d rfl))
       exact(f i _).1 (X (uA hi) h1▸h2)⟩)
   (λ _ _=>B _) with ⟨aZ,R,S⟩
 convert c9 h R using 1;ext q;simp only[mU,S];refine⟨λ U=> ?_,λ⟨_,⟨k,J,rfl⟩,U⟩=> ?_⟩
 . obtain⟨_,J,rfl⟩:=bo.1 U;obtain⟨i,rfl⟩:=aa.1 J
   exact⟨b (i+1),⟨O (i+1),aa.2 ⟨i+1,rfl⟩,by rw[ae]⟩,bo.2 ⟨O i,ai.2 (n4 i),rfl⟩⟩
 . obtain⟨n,rfl⟩:=aa.1 J;rw[ae] at U
   obtain⟨_,L,rfl⟩:=bo.1 U;obtain⟨i,_,rfl⟩:=aG.1 L;exact bo.2 ⟨O i,aa.2 ⟨i,rfl⟩,rfl⟩
private def aE(A B:Z):Z:=(cm A B).powerset.sep λ f=>av f A
private lemma ak{A B f:Z}:f∈aE A B↔av f A/\∀x∈A,aF f x∈B:=by
 simp only[aE,mS,mP];constructor
 . rintro⟨b,a⟩;refine⟨a,λ x c=> ?_⟩
   have⟨_,_,i,e,g⟩:=aM.1 (b (a5 a c));exact(pI.1 g).2▸e
 . rintro⟨a,d⟩;refine⟨λ p h=> ?_,a⟩
   obtain⟨x,c,y,rfl⟩:=(bi.1 a).1 p h;exact aM.2 ⟨x,c,y,(aX a c).2 h▸d x c,rfl⟩
private lemma jR(A:Z):aE (O 0) A=({∅}:Z):=by
 ext f;rw[ak,m1]
 refine⟨λ⟨a,_⟩=>zE λ p=> ?_,λ b=>b▸⟨it,λ _ h=>by simp[O] at h⟩⟩;simp only[nE,uR]
 intro hp;have⟨_,c,_⟩:=(bi.1 a).1 p hp;simp[O] at c
private lemma cJ{n}{A f:Z}:f∈aE (O (n+1)) A↔∃g∈aE (O n) A,∃x∈A,f=iT (I (O n) x) g:=by
 have a:O n∉O n:=be _;constructor
 . intro hf;have⟨e,d⟩:=ak.1 hf
   let g:=a9 (O n) (aF f)
   have h:g∈aE (O n) A:=ak.2 ⟨ab _ _,λ k c=>(ah (aF f) c).symm▸d k (mI.2 (oR c))⟩
   have i:O n∈O (n+1):=by simp[O]
   refine⟨g,h,aF f (O n),d _ i,bA e (cj (ab _ _) a) λ k c=> ?_⟩;obtain rfl|hkn:=mI.1 c
   . rw[cU (ab _ _) a]
   . rw[cK (ab _ _) a hkn,ah _ hkn]
 . rintro⟨g,h,x,l,rfl⟩
   have⟨b,j⟩:=ak.1 h;refine ak.2 ⟨cj b a,λ k c=> ?_⟩;obtain rfl|hkn:=mI.1 c
   . rwa[cU b a]
   . rw[cK b a hkn];exact j k hkn
private lemma b8{M A:Z}(h:KP M)(m:A∈M)(n:N):aE (O n) A∈M:=by
 induction n with
 |zero=>rw[jR];exact fQ h (bL h)
 |succ n o=>
  let P:=cm (aE (O n) A) A;have s:P∈M:=b7 h o m;let c:Z->Z:=λ q=> @dite _ (∃g x,q=I g x) (pD _)
     (λ b=>iT ((O n).pair (cH (cS b))) (cH b))
     (λ _=>∅)
  have a:∀g x,c (I g x)=iT (I (O n) x) g:=λ g x=>by
    have b:∃p r:Z,I g x=(I p r):=⟨g,x,rfl⟩;have d:c (I g x)=iT ((O n).pair (cH (cS b))) (cH b):=d1 b
    rw[d];have t:=cS (cS b);have⟨u,v⟩:=pI.1 t;rw[<-v,<-u]
  have w:=dI 3 (dX 0 (dX 3 (dX 3
     (G (D ![0,4,5] bx) (D ![1,2,5,4] eQ)))))
  rcases cv h w ![O n] (fC (bc h n) e0) s c (λ q b y _=>by
     obtain⟨g,_,x,_,rfl⟩:=aM.1 b;rw[a g x];simp only[cZ];constructor
     . intro he;exact⟨{g,x},by simp[I],g,by simp,x,by simp,rfl,he⟩
     . rintro⟨_,_,p,_,r,_,d,l⟩
       obtain⟨rfl,rfl⟩:=pI.1 d;exact l)
    (λ q b=>by
     obtain⟨g,e,x,i,rfl⟩:=aM.1 b;rw[a g x]
     exact b9 h (ba h (bc h n) (bG h A m x i)) (bG h _ o g e)) with ⟨z,j,k⟩
  convert j using 1;ext f;rw[k,cJ];constructor
  . rintro⟨g,e,x,i,rfl⟩
    exact⟨I g x,aM.2 ⟨g,e,x,i,rfl⟩,(a g x).symm⟩
  . rintro⟨q,b,rfl⟩
    obtain⟨g,e,x,i,rfl⟩:=aM.1 b;exact⟨g,e,x,i,a g x⟩
private def dK(A:Z):Z:=zU (zR λ n:N=>aE (O n) A)
private lemma cx{A s:Z}:s∈dK A↔∃n:N,s∈aE (O n) A:=by simp[dK]
private lemma fW{M A:Z}(h:KP M)(c:A∈M):dK A∈M:=by
 have a:aq 4 (λ v=>(∀f∈v 2,∃g∈v 1,∃x∈v 3,f=iT (I (v 0) x) g)/\(∀g∈v 1,∀x∈v 3,∃f∈v 2,f=iT (I (v 0) x)
   g)):=(G (dA 2 (dX 1 (dX 3 (D ![4,0,6,5] eQ)))) (dA 1 (dA 3 (dX 2 (D ![6,0,5,4] eQ)))))
 have d:=e8 h a ![A] (fC c e0)
   (λ n=>aE (O n) A) (b8 h c 0)
   (b8 h c) λ i y=>by
    simp only[cZ,q3];constructor
    . rintro⟨p,q⟩;ext f;rw[cJ]
      exact⟨λ b=>p f b,λ⟨g,e,x,j,l⟩=>by
       have⟨s,r,m⟩:=q g e x j;rwa[l,<-m]⟩
    . intro l;rw[l]
      exact⟨λ _ b=>cJ.1 b,λ g e x j=>⟨_,cJ.2 ⟨g,e,x,j,rfl⟩,rfl⟩⟩
 convert c9 h (mX h d) using 1;ext f;simp only[dK,mU,mR,gl,bo];constructor
 . rintro⟨_,⟨n,rfl⟩,b⟩
   exact⟨_,⟨O n,aa.2 ⟨n,rfl⟩,O n,aa.2 ⟨n,rfl⟩,by rw[ae]⟩,b⟩
 . rintro⟨_,⟨_,_,k,_,o⟩,b⟩
   obtain⟨_,rfl⟩:=pI.1 o;exact⟨_,⟨aT k,rfl⟩,b⟩
private def b6(A:Z):Z:=A.powerset.sep λ B=>∃s:Finset Z,∀x,x∈B↔x∈s
private lemma hC{A B:Z}:B∈b6 A↔B⊆A/\∃s:Finset Z,∀x,x∈B↔x∈s:=by simp[b6]
private lemma gO{M A:Z}(h:KP M)(w:A∈M):b6 A∈M:=by
 have m:=fW h w
 have C:=dI 3 (G (dA 1 (dX 2 (D ![4,3,0] aJ))) (dA 0 (dA 3 (dA 2 (dA 4
       ((D ![3,5,6] bx).imp (dM 6 1)))))))
 rcases cv h C ![al] (fC (a7 h) e0) m my (λ s _ y _=>by
     simp only[cZ,q3];constructor
     . intro he;rw[he];exact⟨λ _ q=>gl.1 q,λ _ c _ _ k g _ _ a=>gl.2 ⟨k,g,a▸c⟩⟩
     . rintro⟨E,F⟩;ext z;rw[gl]
       exact⟨λ q=>E z q,λ⟨k,g,c⟩=>F _ c {k,z} (by simp[I]) k g z (by simp) rfl⟩)
   (λ s j=>mX h (bG h _ m s j)) with ⟨H,o,p⟩
 convert o using 1;ext B;rw[p,hC];constructor
 . rintro⟨r,s,j⟩
   let l:=s.toList;let f:=a9 (O l.length) λ k=>if g:aT k< l.length then l[aT k]'g else ∅
   have J:f∈dK A:=cx.2 ⟨l.length,ak.2
     ⟨ab _ _,λ k g=>by
       obtain⟨i,b,rfl⟩:=aG.1 g;rw[ah _ g];simp only[ae,d1 b]
       exact r ((j _).2 (Finset.mem_toList.1 (q7 b)))⟩⟩
   refine⟨f,J,zE λ x=> ?_⟩;rw[j,<-Finset.mem_toList,gl];constructor
   . intro hxl;obtain⟨i,b,rfl⟩:=List.mem_iff_getElem.1 hxl
     exact⟨O i,aa.2 ⟨i,rfl⟩,bo.2 ⟨O i,ai.2 b,by
        congr 1;rw[ae,d1 b]⟩⟩
   . rintro⟨_,_,c⟩
     have⟨k,g,a⟩:=bo.1 c;obtain⟨_,rfl⟩:=pI.1 a;obtain⟨i,b,rfl⟩:=aG.1 g;simp only[ae,d1 b];exact q7 b
 . rintro⟨s,j,rfl⟩
   have⟨n,t⟩:=cx.1 j;have⟨d,u⟩:=ak.1 t;refine⟨λ y K=> ?_,@Finset.image _ _ (Classical.decEq _) (λ i
    =>aF s (O i)) (Finset.range n),λ y=> ?_⟩
   . have⟨k,_,c⟩:=gl.1 K
     obtain⟨L,e,_,a⟩:=(bi.1 d).1 _ c;obtain⟨v,rfl⟩:=pI.1 a;subst v;exact(aX d e).2 c▸u k e
   . rw[gl,@Finset.mem_image _ _ (Classical.decEq _)]
     constructor
     . rintro⟨k,_,c⟩
       obtain⟨L,e,_,a⟩:=(bi.1 d).1 _ c;obtain⟨rfl,rfl⟩:=pI.1 a;obtain⟨i,b,rfl⟩:=aG.1 e
       exact⟨i,Finset.mem_range.2 b,(aX d e).2 c⟩
     . rintro⟨i,b,rfl⟩
       exact⟨O i,aa.2 ⟨i,rfl⟩,a5 d (ai.2 (Finset.mem_range.1 b))⟩
private lemma dJ{M s:Z}:s∈dP M↔s⊆M/\∃(b:SF) (a:L0 Z),(∀p∈a,p∈M)/\∀x∈M,x∈s↔b.Eval M (λ k=>(x::a).getD
  k ∅):=by
 simp[dP]
private lemma mY(M:Z):M∈dP M:=dJ.2 ⟨λ _ h=>h, .eq 0 0,[],by simp,λ _ a=>by simp[sV,a]⟩
private lemma jS{M:Z}(a:TS M):M⊆dP M:=λ y b=>dJ.2 ⟨λ x c=>a y b x c, .mem 0 1,[y],by
 simpa,
 λ _ _=>by simp[sV]⟩
private lemma mA{M:Z}(a:TS M):TS (dP M):=λ _ b _ c=>jS a ((dJ.1 b).1 c)
private lemma bu:cL 0=∅:=by simp[cL]
private lemma aP(a:Y):cL (oS a)=dP (cL a):=by rw[sA];simp[cL]
private lemma aD{a:Y}(b:iL a){x:Z}:x∈cL a↔∃e <a,x∈cL e:=by
 unfold cL;rw[rL _ _ _ _ b];simp only[mU,mR];refine⟨λ⟨_,⟨i,rfl⟩,c⟩=>⟨_,tS i,c⟩,λ⟨e,d,c⟩=> ?_⟩
 obtain⟨i,rfl⟩:=fu d;exact⟨_,⟨i,rfl⟩,c⟩
private lemma aH(d:Y):TS (cL d):=by
 induction d using lR with
 |zero=>intro _ h;simp[bu] at h
 |add_one d e=>
  rw[<-sA,aP];exact mA e
 |limit j a e=>
  intro x g y i;have⟨f,b,c⟩:=(aD a).1 g;exact(aD a).2 ⟨f,b,e f b x c y i⟩
private lemma ay{c b:Y}(h:c<=b):cL c⊆cL b:=by
 induction b using lR with
 |zero=>rw[nonpos_iff_eq_zero.1 h]
 |add_one b e=>
  rw[<-sA] at h⊢;obtain hlt|rfl:=lt_or_eq_of_le h
  . exact λ x a=>(aP b).symm▸jS (aH b) (e (lS.1 hlt) a)
  . exact λ _ a=>a
 |limit f d _=>
  obtain hlt|rfl:=lt_or_eq_of_le h
  . exact λ x a=>(aD d).2 ⟨c,hlt,a⟩
  . exact λ _ a=>a
private lemma aU{a b:Y}(h:a<b):cL a∈cL b:=ay (sO h) ((aP a).symm▸mY (cL a))
private lemma gp(a c:Y)(h:an c∈cL a):c<a:=by
 induction a using lR generalizing c with
 |zero=>simp[bu] at h
 |add_one a d=>
  rw[<-sA] at h⊢;rw[aP,dJ] at h;exact lS.2 (le_of_not_gt λ e=>lF a (d a (h.1 (aj.2 e))))
 |limit j f d=>
  have⟨i,b,g⟩:=(aD f).1 h;exact l3 (d i b c g) b
private lemma aQ(e a:Y):an a∈cL e↔a<e:=by
 refine⟨gp e a,λ h=> ?_⟩
 induction a using lR generalizing e with
 |zero=>
  refine ay (sO h) ?_;rw[dh,aP,bu];exact mY ∅
 |add_one a f=>
  rw[<-sA] at h⊢;refine ay (sO h) ?_;rw[bf,aP];have b:an a∈cL (oS a):=f _ (lT a)
  refine dJ.2 ⟨λ z g=> ?_,uH (.eq 0 1) (.mem 0 1),[an a],by
     simpa,λ _ _=>by
     simp only[uH,sV,List.getD_cons_zero,List.getD_cons_succ,mI,not_and,cN]
     exact⟨λ h i=>h.resolve_left i,λ h=>oN.2 h⟩⟩
  obtain rfl|hz':=mI.1 g
  . exact b
  . exact aH _ _ b z hz'
 |limit c q f=>
  refine ay (sO h) ?_;rw[aP];have⟨⟨r,_,j⟩⟩:=kI;refine dJ.2 ⟨λ z g=> ?_,r,[],by simp,λ x p=> ?_⟩
  . obtain⟨l,d,rfl⟩:=(ar c z).1 g;exact f l d c d
  . rw[j _ (aH c) _ λ k s=>by
     have rfl':k=0:=by omega
     subst rfl';simpa using p]
    refine⟨λ m=>nd (b5 c) m,λ o=> ?_⟩;obtain⟨l,rfl⟩:=(dU x).1 o;exact aj.2 (gp c l p)
private lemma f5{b:Y}(h:KP (cL b)):iL b:=by
 refine⟨λ f=>h.1 (le_bot_iff.1 (f bot_le)▸bu),λ e c=> ?_⟩;have a:an e∈cL b:=(aQ b e).2 c.lt
 have d:an (oS e)∈cL b:=by
  rw[bf];exact b9 h a a
 exact c.2 (lT e) ((aQ b _).1 d)
private def jy:SF->N
 | .mem i j=>nP 0 (nP i j)
 | .eq i j=>nP 1 (nP i j)
 | .neg φ=>nP 2 (jy φ)
 | .conj φ ψ=>nP 3 (nP (jy φ) (jy ψ))
 | .all i φ=>nP 4 (nP i (jy φ))
private lemma me:fI jy:=by
 intro a;induction a with
 |mem i j=>intro b h;cases b<;>obtain⟨t,p⟩:=n9.1 h<;>first
  |omega|(obtain⟨rfl,rfl⟩:=n9.1 p;rfl)
 |eq i j=>intro b h;cases b<;>obtain⟨t,p⟩:=n9.1 h<;>first
  |omega|(obtain⟨rfl,rfl⟩:=n9.1 p;rfl)
 |neg f c=>intro b h;cases b<;>obtain⟨t,p⟩:=n9.1 h<;>first
  |omega|exact cA SetFormula.neg (c p)
 |conj f g d e=>intro b h;cases b<;>obtain⟨t,p⟩:=n9.1 h<;>first
  |omega|exact congrArg₂ SetFormula.conj (d (n9.1 p).1) (e (n9.1 p).2)
 |all i f c=>intro b h;cases b<;>obtain⟨t,p⟩:=n9.1 h<;>first
  |omega|exact(n9.1 p).1▸cA _ (c (n9.1 p).2)
private lemma jA{c:Y}(q:c.card<=a0):CT {x:Z//x∈cL c}:=by
 have F:CT SetFormula:=me.countable
 induction c using lR with
 |zero=>
  exact @qa _ ⟨λ⟨_,h⟩=>by simp[bu] at h⟩
 |add_one c y=>
  rw[<-sA] at q⊢;have z:CT {x//x∈cL c}:=y (e3 (cC (eL (lT c))) q)
  let r:{s//s∈cL (oS c)}->SF×L0 {x//x∈cL c}:=λ s=>
    let A:=(dJ.1
     (Eq.mp (cA (s.1∈·) (aP c)) s.2)).2
    let H:=cH A;let J:=cH (cS A);let j:=(cS (cS A)).1
    (H,J.pmap (λ x k=>⟨x,k⟩) j)
  have K:CT (SF×L0 {x//x∈cL c}):= @instCountableProd _ _ F (@List.countable _ z)
  refine @iC _ _ K r λ l m t=>sX ?_;have a:=dJ.1 (Eq.mp (cA (l.1∈·) (aP c)) l.2)
  have b:=dJ.1 (Eq.mp (cA (m.1∈·) (aP c)) m.2);have d:=cS (cS a.2);have e:=cS (cS b.2)
  have u:cH a.2=cH b.2:=(pJ t).1
  have j:cH (cS a.2)=cH (cS b.2):=by
    have:=cA (List.map sW) (pJ t).2;simpa[List.map_pmap] using this
  ext x;constructor
  . intro k;have f:=a.1 k
    have g:=(d.2 x f).1 k;rw[j,u] at g;exact(e.2 x f).2 g
  . intro k;have f:=b.1 k
    have g:=(e.2 x f).1 k;rw[<-j,<-u] at g;exact(d.2 x f).2 g
 |limit o v y=>
  have B:CT (qO o).α:=by
    rw[<-kA]
    have:Cardinal.mk (qO o).α=o.card:=by
     conv_rhs=>rw[<-ma o,Ordinal.card_type]
    rwa[this]
  have cF':∀i:(qO o).α,CT {x//x∈cL (tI (qO o).r i)}:=λ i=>y _ (tS i)
     (e3 (cC (eL (tS i))) q)
  have C:CT (Σi:(qO o).α,{x//x∈cL (tI (qO o).r i)}):= @instCountableSigma _ _ B cF'
  refine @fS.countable _ _ C (λ p=>⟨p.2.1,(aD v).2 ⟨_,tS p.1,p.2.2⟩⟩) λ⟨x,k⟩=> ?_
  have⟨L,E,w⟩:=(aD v).1 k;obtain⟨i,rfl⟩:=fu E;exact⟨⟨i,⟨x,w⟩⟩,rfl⟩
private lemma ds{a:Y}(b:a.card<=a0){u:Z}(c:u∈cL a):CT {x:Z//x∈u}:= @iC _ _ (jA b) (λ x:{x//x∈u}=>⟨
  x.1,aH a u c x.1 x.2⟩) λ _ _ h=>sX (sJ h)
private def iv(X E r:Z):Prop:=av r X/\(∀x∈X,∀p∈r,∀u∈p,∀y∈u,p=I x y->fR y)/\(∀x∈X,∀y∈X,I y x∈E->∀a∈r,
 ∀c∈a,∀e∈c,a=I y e->∀b∈r,∀d∈b,∀f∈d,b=I x f->e∈f)
private def lk:=dI 3 (G (D ![2,0] cM) (G (dA 0 (dy 2 3 (D ![4] kI))) (dA 0 (dA 0 ((D ![4,3,1] aJ
 ).imp (dy 2 4 (dy 2 3 (dM 5 6))))))))
private lemma h9{X E r:Z}:iv X E r↔av r X/\(∀x∈X,fR (aF r x))/\(∀x∈X,∀y∈X,I y x∈E->aF r y∈aF r x):=
  by
 refine⟨λ⟨a,d,e⟩=>⟨a,λ x b=>(ad a b).1 (d x b),λ x b y c f=>(ad a b).1 ((ad a c).1 (e x b y c f))⟩,
  λ⟨a,d,e⟩=>⟨a,λ x b=>(ad a b).2 (d x b),λ x b y c f=>(ad a c).2 ((ad a b).2 (e x b y c f))⟩⟩
private def iw(X E:Z):Prop:=WellFounded λ y x:{z//z∈X}=>y.1.pair x.1∈E
private lemma ll{X E r:Z}(b:iv X E r):iw X E:=by
 have⟨_,_,a⟩:=h9.1 b
 exact qx (λ h=>a _ (Subtype.prop _) _ (Subtype.prop _) h) (qy (λ z:{z//z∈X}=>aF r z.1) mW)
private def fw(X E r:Z):Prop:=iv X E r/\∀x∈X,∀p∈r,∀u∈p,∀b∈u,p=I x b->∀z∈b,∃y∈X,I y x∈E/\∀q∈r,∀w∈q,∀a
 ∈w,q=I y a->(z=a\/z∈a)
private def k6:=dI 3 (G lk (dA 0 (dy 2 3 (dA 4 (dX 0 (G (D ![6,3,1] aJ) (dy 2 6 (dZ (dE 5 7) (dM 5 7
 )))))))))
private def fY(d X E:Z):Prop:=d⊆X/\∀u∈d,∀z∈X,I z u∈E->z∈d
private def k7:=dI 3 (G (D ![0,1] dq) (dA 0 (dA 1 ((D ![4,3,2] aJ).imp (dM 4 0)))))
private def r7:aq 4 (λ v=>∃d∈v 1,∃g∈v 1,v 0∈d/\fY d (v 2) (v 3)/\fw d (v 3) g):=(dX 1 (dX 1 (G (dM 0
 4) (G (D ![4,2,3] k7) (D ![4,3,5] k6))))).congr λ v=>xC λ d=>aR λ _=>by
 rw[l9 v d];exact xC λ g=>aR λ _=>iR
private def uk:=dI 4 (G (D ![0,2,3] k7) (dX 1 (D ![0,3,4] k6)))
private def um:=dI 4 (dX 1 (G (D ![4,2,3] k7) (D ![4,3,0] k6)))
private def tu:aq 3 (λ v=>∃b∈v 1,I b (v 0)∈v 2):=(dX 1 (D ![3,0,2] aJ)).congr λ _=>iR
private lemma kU{M X E:Z}(h:KP M)(hX:X∈M)(hE:E∈M)(a3:iw X E):∃r∈M,fw X E r/\∃γ:Y,an γ∈M/\∀x∈X,aF r x
  ∈an γ:=by
 have b1:Small.{0} {z//z∈X}:=oG X;have Q:∀x:{z//z∈X},Small.{0} {y:{z//z∈X}//y.1.pair x.1∈E}:=λ x=> @
   small_subtype {z//z∈X} b1 (λ y=>y.1.pair x.1∈E)
 let b2:∀x:{z//z∈X},(∀y:{z//z∈X},y.1.pair x.1∈E->Y)->Y:=λ x ih=> @pK {y:{z//z∈X}//y.1.pair x.1∈E} (Q
   x) λ y=>ih y.1 y.2;let rk:{x//x∈X}->Y:=a3.fix b2
 have q:∀x:{x//x∈X},∀z,z∈an (rk x)↔∃y:{z//z∈X},y.1.pair x.1∈E/\(z=an (rk y)\/z∈an (rk y)):=λ x z=>by
  have cP:rk x= @pK {y:{z//z∈X}//y.1.pair x.1∈E} (Q x) (λ y=>rk y.1):=a3.fix_eq b2 x;rw[cP,ar]
  constructor
  . rintro⟨β,bv,rfl⟩
    obtain⟨⟨y,hy⟩,c2⟩:=(@nY _ (Q x) _ β).1 bv;refine⟨y,hy,?_⟩;obtain hlt|rfl:=lt_or_eq_of_le c2
    . exact oR (aj.2 hlt)
    . exact oI rfl
  . rintro⟨y,hy,rfl|F⟩
    . exact⟨rk y,@nJ _ (Q x) (λ u:{u:{z//z∈X}//u.1.pair x.1∈E}=>rk u.1) ⟨y,hy⟩,rfl⟩
    . obtain⟨β,bv,rfl⟩:=(ar _ z).1 F
      exact⟨β,l3 bv (@nJ _ (Q x) (λ u:{u:{z//z∈X}//u.1.pair x.1∈E}=>rk u.1) ⟨y,hy⟩),rfl⟩
 have ax:∀d g (R:d⊆X),(∀u∈d,∀v∈X,I v u∈E->v∈d)->av g d->(∀a (A:a∈d),aF g a=an (rk ⟨a,R A⟩))->fw d E
   g:=λ d g R bk J T=>by
  refine⟨h9.2 ⟨J,λ a A=>T a A▸b5 _,λ a A b H l=>by
      rw[T a A,T b H,q ⟨a,R A⟩];exact⟨⟨b,R H⟩,l,oI rfl⟩⟩,
    λ a A=>(ad J A).2 λ z F=> ?_⟩
  rw[T a A,q ⟨a,R A⟩] at F;have⟨b,l,ca⟩:=F;have j:=bk a A b.1 b.2 l
  exact⟨b.1,j,l,(ad J j).2 (by rwa[T b.1 j])⟩
 have K:∀d g,d⊆X->(∀a∈d,∀b∈X,I b a∈E->b∈d)->fw d E g->∀a:{z//z∈X},a.1∈d->aF g a.1=an (rk a):=by
  intro d g R bk ⟨hrg,i⟩ a;refine a3.induction (C:=λ a=>a.1∈d->aF g a.1=an (rk a)) a λ a az t=> ?_
  have⟨J,aW,bt⟩:=h9.1 hrg
  ext z;rw[q a];constructor
  . intro F
    have⟨b,j,l,ca⟩:=(ad J t).1 (i a.1 t) z F;have hzb':=(ad J j).1 ca;rw[az ⟨b,R j⟩ l j] at hzb'
    exact⟨⟨b,R j⟩,l,hzb'⟩
  . rintro⟨b,l,rfl|F⟩
    . have j:=bk a.1 t b.1 b.2 l
      rw[<-az b l j];exact bt a.1 t b.1 j l
    . have j:=bk a.1 t b.1 b.2 l
      rw[<-az b l j] at F;exact(aW a.1 t).1 _ (bt a.1 t b.1 j l) z F
 have ac:∀{S d g},S∈M->g∈M->S⊆d->av g d->∃u∈M,∀z,z∈u↔∃b∈S,z=aF g b\/z∈aF g b:=λ{S _ g} ag L P J=>by
  let os:=(zU (zU g)).sep λ o=>∃b∈S,I b o∈g;have cb:os∈M:=bD h tu ![S,g]
    (fC ag (fC L e0)) (c9 h (c9 h L)) λ _ _=>iR
  have hm:∀o,o∈os↔∃b∈S,o=aF g b:=λ o=>mS.trans ⟨λ⟨_,b,H,hp⟩=>⟨b,H,((aX J (P H)).2 hp).symm⟩,λ⟨b,H,e⟩
   =>let hp:=e▸a5 J (P H);
        ⟨mU.2 ⟨{b,o},mU.2 ⟨_,hp,mI.2 (oR (m1.2 rfl))⟩,by simp⟩,b,H,hp⟩⟩
  exact⟨os∪zU os,jx h cb (c9 h cb),λ z=>by
    simp only[mV,mU,hm]
    exact⟨λ h=>h.elim (λ⟨b,H,e⟩=>⟨b,H,oI e⟩) λ⟨_,⟨b,H,e⟩,F⟩=>⟨b,H,oR (e▸F)⟩,λ⟨b,H,h⟩=>h.elim (λ e=>
     oI ⟨b,H,e⟩) λ F=>oR ⟨_,⟨b,H,rfl⟩,F⟩⟩⟩
 have af:∀S∈M,(∀a∈S,∃w∈M,∃d∈w,∃g∈w,a∈d/\fY d X E/\fw d E g)->∃d∈M,∃g∈M,S⊆d/\fY d X E/\fw d E g:=λ S
   ag cd=>by
  have⟨B,c3,c4⟩:=gX h r7 ![X,E] (fC hX (fC hE e0)) ag cd;let U:=zU B;have bI:=c9 h c3
  have ps:∀k:F0 3,(![U,X,E]:F0 3->_) k∈M:=fC bI (fC hX (fC hE e0))
  let d:=zU (U.sep λ d=>fY d X E/\∃g∈U,fw d E g);let g:=zU (U.sep λ g=>∃d'∈U,fY d' X E/\fw d' E g)
  have P:S⊆d:=λ a A=>let⟨w,hw,d',V,g',c5,f,W,c6⟩:=c4 a A
    mU.2 ⟨d',mS.2 ⟨mU.2 ⟨w,hw,V⟩,W,g',mU.2 ⟨w,hw,c5⟩,c6⟩,f⟩
  have c:fY d X E:=⟨λ _ A=>let⟨_,V,f⟩:=mU.1 A;(mS.1 V).2.1.1 f,λ u hu z F bn=>let⟨d',V,cf⟩:=mU.1 hu
      mU.2 ⟨d',V,(mS.1 V).2.1.2 u cf z F bn⟩⟩
  have cg:g=a9 d λ a=> @dite _ (a∈X) (pD _) (λ A=>an (rk ⟨a,A⟩)) λ _=>∅:=by
    ext p;simp only[g,mU,mS,bo]
    refine⟨λ⟨_,⟨bM,d',bO,hc,hm⟩,hp⟩=> ?_,λ⟨a,t,ep⟩=> ?_⟩
    . obtain⟨a,f,o,rfl⟩:=(bi.1 hm.1.1).1 p hp
      exact⟨a,mU.2 ⟨d',mS.2 ⟨bO,hc,_,bM,hm⟩,f⟩,by
        rw[d1 (hc.1 f),((aX hm.1.1 f).2 hp).symm,K d' _ hc.1 hc.2 hm ⟨a,hc.1 f⟩ f]⟩
    . have⟨d',V,f⟩:=mU.1 t
      have⟨bO,hc,g',bM,hm⟩:=mS.1 V
      exact⟨g',⟨bM,d',bO,hc,hm⟩,by
        rw[ep,d1 (hc.1 f),<-K d' g' hc.1 hc.2 hm ⟨a,hc.1 f⟩ f];exact a5 hm.1.1 f⟩
  exact⟨d,c9 h (bD h uk ![U,X,E] ps bI λ _ _=>iR),g,c9 h (bD h um ![U,X,E] ps bI λ _ _=>iR),P,c,ax d
   g c.1 c.2 (cg▸ab d _) λ a A=>by
      conv_lhs=>rw[cg]
      rw[ah _ A,d1 (c.1 A)]⟩
 rcases af X hX (λ a A=>a3.induction (C:=λ a:{z//z∈X}=>∃w∈M,∃d∈w,∃g∈w,a.1∈d/\fY d X E/\fw d E g) ⟨a,
   A⟩ λ a az=>by
    have bV:=bG h X hX _ a.2;let S:=X.sep λ b=>b.pair a.1∈E
    have ag:S∈M:=bD h (D ![0,1,2] aJ) ![a.1,E]
      (fC bV (fC hE e0)) hX λ _ _=>iR
    obtain⟨d,ch,g,L,P,c,i⟩:=af S ag (λ b H=>az ⟨b,(mS.1 H).1⟩ (mS.1 H).2)
    by_cases t:a.1∈d
    . exact⟨{d,g},ir h ch L,d,by simp,g,by simp,t,c,i⟩
    . have⟨oa,ci,c7⟩:=ac ag L P i.1.1
      have W:fY (iT a.1 d) X E:=⟨λ _ hu=>(mI.1 hu).elim (λ e=>e▸a.2) λ m=>c.1 m,λ u hu z F bn=>mI.2
       (oR ((mI.1 hu).elim
         (λ e=>P (mS.2 ⟨F,e▸bn⟩)) λ m=>c.2 u m z F bn))⟩
      refine⟨{iT a.1 d,iT (a.1.pair oa) g},ir h (b9 h bV ch) (b9 h (ba h bV ci) L),iT a.1 d,by simp,
       iT (a.1.pair oa) g,by simp,by
        simp,W,
        ax _ _ W.1 W.2 (cj i.1.1 t) λ u hu=> ?_⟩
      obtain rfl|hud:=mI.1 hu
      . rw[cU i.1.1 t];ext z;rw[c7,q a]
        exact⟨λ⟨b,H,F⟩=>let⟨cl,l⟩:=mS.1 H
          ⟨⟨b,cl⟩,l,K d g c.1 c.2 i ⟨b,cl⟩ (P H)▸F⟩,
         λ⟨b,l,F⟩=>let H:b.1∈S:=mS.2 ⟨b.2,l⟩
          ⟨b.1,H,(K d g c.1 c.2 i b (P H)).symm▸F⟩⟩
      . rw[cK i.1.1 t hud];exact K d g c.1 c.2 i ⟨u,c.1 hud⟩ hud)
  with ⟨d,_,g,L,c8,c,i⟩
 cases show d=X from zE λ _=>⟨λ m=>c.1 m,λ m=>c8 m⟩;have⟨J,aW,_⟩:=h9.1 i.1
 obtain⟨bd,dc,j⟩:=ac hX L (λ _ m=>m) J
 have de:fR bd:=⟨λ u hu z F=>let⟨a,A,s⟩:=(j u).1 hu
    (j z).2 ⟨a,A,oR (s.elim (λ e=>e▸F) λ m=>(aW a A).1 u m z F)⟩,
   λ u hu=>let⟨a,A,s⟩:=(j u).1 hu
    s.elim (λ e=>e▸(aW a A).1) λ m=>(aW a A).2 u m⟩
 have⟨γ,cr⟩:=(dU bd).1 de;exact⟨g,L,i,γ,cr▸dc,λ x hx=>cr▸(j _).2 ⟨x,hx,oI rfl⟩⟩
private lemma jo{M X E:Z}(h:KP M)(e:X∈M)(f:E∈M)(a:iw X E):∃r∈M,iv X E r/\∃d:Y,an d∈M/\∀x∈X,aF r x∈an
  d:=
 let⟨r,b,g,c⟩:=kU h e f a;⟨r,b,g.1,c⟩
private lemma dV{x:Z}:x≠∅↔∃y,y∈x:=by simp only[ne_eq,u3,nE,uR,nA,cN]
private lemma k8{M:Z}(h:KP M){n}{P:(F0 (n+2)->Z)->Prop}(m:aq (n+2) P)(p:F0 n->Z)(o:∀k,p k∈M){a}(q:a∈
  M){Q:Z->Z->Prop}(i:∀x∈a,∀y∈M,Q x y↔P (fN x (fN y p)))(d:∀x∈a,∃y∈M,Q x y):∃b∈M,∀x∈a,∃y∈b,Q x y:=by
 rcases gX h m p o q (λ x e=>by
  have⟨y,j,c⟩:=d x e;exact⟨y,j,(i x e y j).1 c⟩) with ⟨b,l,g⟩
 exact⟨b,l,λ x e=>by
  have⟨y,f,c⟩:=g x e;exact⟨y,f,(i x e y (bG h b l y f)).2 c⟩⟩
private lemma bF{M x y:Z}(h:KP M)(b:I x y∈M):x∈M/\y∈M:=by
 have a:({x,y}:Z)∈M:=bG h _ b _ (by simp[I])
 exact⟨bG h _ a x (mI.2 (oI rfl)),bG h _ a y (mI.2 (oR (m1.2 rfl)))⟩
private def dk{n:N}(c:F0 n){Q:(F0 n->Z)->Z->Z->Prop}(f:aq (n+2) (λ w=>Q (λ k=>w (kS (kS k))) (w (kS
  (fL n))) (w (fL (n+1))))):aq n (λ v=>∀d∈v c,∀a∈d,∀e∈v c,∀b∈e,v c=I a b->Q v a b):=by
 refine aw c (aw (fL n) (aw (kS (kS c)) (aw (fL (n+2)) ((bx.comp ![(kS (kS (kS c))).castSucc,(kS (fL
  (n+1))).castSucc,fL (n+3)]).imp ((f.comp (fJ (fL (n+3)) (fJ (kS (fL (n+1))).castSucc λ k=>(kS (kS
  (kS k))).castSucc))).congr λ _=>by
  simp only[fA,lL,lC])))))
private lemma b3{a b:Z}{R:Z->Z->Prop}:(∀c∈I a b,∀x∈c,∀d∈I a b,∀y∈d,I a b=I x y->R x y)↔R a b:=⟨λ h=>
 h {a} (by simp[I]) a (by simp) {a,b} (by simp[I]) b (by simp) rfl,λ h _ _ _ _ _ _ _ _ e=>by
  rcases pI.1 e with ⟨rfl,rfl⟩;exact h⟩
private def bh{n:N}(c:F0 n){Q:(F0 n->Z)->Z->Z->Prop}(f:aq (n+2) (λ w=>Q (λ k=>w (kS (kS k))) (w (kS
  (fL n))) (w (fL (n+1))))):aq n (λ v=>∃d∈v c,∃a∈d,∃e∈v c,∃b∈e,v c=I a b/\Q v a b):=by
 refine ap c (ap (fL n) (ap (kS (kS c)) (ap (fL (n+2)) (G (bx.comp ![(kS (kS (kS c))).castSucc,(kS (
  fL (n+1))).castSucc,fL (n+3)]) ((f.comp (fJ (fL (n+3)) (fJ (kS (fL (n+1))).castSucc λ k=>(kS (kS (
  kS k))).castSucc))).congr λ _=>by
  simp only[fA,lL,lC])))))
private lemma aN{q:Z}{R:Z->Z->Prop}:(∃c∈q,∃a∈c,∃d∈q,∃b∈d,q=I a b/\R a b)↔∃a b,q=I a b/\R a b:=⟨λ⟨_,_
  ,a,_,_,_,b,_,e,f⟩=>⟨a,b,e,f⟩,λ⟨a,b,e,f⟩=>e▸⟨{a},by simp[I],a,by
 simp,
 {a,b},by simp[I],b,by simp,rfl,f⟩⟩
private def tv:aq 2 (λ v=>v 0=({v 1}:Z)):=(D ![0,1,1] kp).congr λ v=>by simp
private def ng:aq 3 (λ v=>v 0=v 1\({v 2}:Z)):=by
 have c:aq 3 (λ v=>(∀z∈v 0,z∈v 1/\z≠v 2)/\(∀z∈v 1,z≠v 2->z∈v 0)):=(G (aw 0 (G (dM 3 1) ((dE 3 2).neg
   ))) (aw 1 (((dE 3 2).neg).imp (dM 3 0))))
 exact c.congr λ v=>⟨λ⟨d,e⟩=>zE λ z=>by
   simp only[mF,m1];exact⟨λ a=>d z a,λ⟨a,b⟩=>e z a b⟩,
  λ f=>f▸⟨λ _ a=>by
   simpa[mF] using a,
   λ _ a b=>by simp[mF,a,b]⟩⟩
private lemma cW{a b}{c d:Z}(h:I (O a) c=I (O b) d):a=b/\c=d:=⟨ao (pI.1 h).1,(pI.1 h).2⟩
private lemma cy{a b}(e:a≠b){c d:Z}(h:I (O a) c=I (O b) d):False:=e (cW h).1
private lemma gq{U R S A B env b}{i j:N}:SA U R S A B env b (i7 i j)↔(if b then env i=env j else env
 i≠env j):=by
 constructor
 . intro h;generalize he:i7 i j=d at h
   cases h<;>first|exact fE (cy (by omega) he)|
    (rcases pI.1 (cW he).2 with ⟨a,c⟩
     cases ao a;cases ao c;simpa)
 . cases b
   . exact LInfSat.eqFalse env i j
   . exact LInfSat.eqTrue env i j
private lemma eW{U R S A B env b}{i j:N}:SA U R S A B env b (i3 i j)↔(if b then(I (env i) (env j))∈R
 else(I (env i) (env j))∉R):=by
 constructor
 . intro h;generalize he:i3 i j=d at h
   cases h<;>first|exact fE (cy (by omega) he)|
    (rcases pI.1 (cW he).2 with ⟨a,c⟩
     cases ao a;cases ao c;simpa)
 . cases b
   . exact LInfSat.relRFalse env i j
   . exact LInfSat.relRTrue env i j
private lemma hH{U R S A B env b}{i j:N}:SA U R S A B env b (i4 i j)↔(if b then(I (env i) (env j))∈S
 else(I (env i) (env j))∉S):=by
 constructor
 . intro h;generalize he:i4 i j=d at h
   cases h<;>first|exact fE (cy (by omega) he)|
    (rcases pI.1 (cW he).2 with ⟨a,c⟩
     cases ao a;cases ao c;simpa)
 . cases b
   . exact LInfSat.relSFalse env i j
   . exact LInfSat.relSTrue env i j
private lemma gP{U R S A B env b}{i:N}:SA U R S A B env b (i5 i)↔(if b then env i∈A else env i∉A):=
 by
 constructor
 . intro h;generalize he:i5 i=a at h
   cases h<;>first|exact fE (cy (by omega) he)|
    (cases ao (cW he).2;simpa)
 . cases b
   . exact LInfSat.predAFalse env i
   . exact LInfSat.predATrue env i
private lemma gQ{U R S A B env b}{i:N}:SA U R S A B env b (i6 i)↔(if b then env i∈B else env i∉B):=
 by
 constructor
 . intro h;generalize he:i6 i=a at h
   cases h<;>first|exact fE (cy (by omega) he)|
    (cases ao (cW he).2;simpa)
 . cases b
   . exact LInfSat.predBFalse env i
   . exact LInfSat.predBTrue env i
private lemma fx{U R S A B env b}{a:Z}:SA U R S A B env b (i8 a)↔SA U R S A B env (!b) a:=by
 refine⟨λ h=> ?_,LInfSat.neg env b⟩;generalize he:i8 a=c at h
 cases h<;>first|exact fE (cy (by omega) he)|
  (rcases cW he with ⟨_,rfl⟩;assumption)
private lemma eD{U R S A B env}{a:Z}:SA U R S A B env true (i9 a)↔∀c∈a,SA U R S A B env true c:=by
 refine⟨λ h=> ?_,LInfSat.conjTrue env⟩;generalize he:i9 a=d at h;generalize hb:true=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases cW he with ⟨_,rfl⟩;assumption)
private lemma oq{U R S A B env}{a:Z}:SA U R S A B env false (i9 a)↔∃c∈a,SA U R S A B env false c:=by
 refine⟨λ h=> ?_,λ⟨_,d,e⟩=>LInfSat.conjFalse env d e⟩
 generalize he:i9 a=f at h;generalize hb:false=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases cW he with ⟨_,rfl⟩;exact⟨_,‹_›,‹_›⟩)
private lemma dL{U R S A B env}{a:Z}:SA U R S A B env true (iD a)↔∃c∈a,SA U R S A B env true c:=by
 refine⟨λ h=> ?_,λ⟨_,d,e⟩=>LInfSat.disjTrue env d e⟩
 generalize he:iD a=f at h;generalize hb:true=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases cW he with ⟨_,rfl⟩;exact⟨_,‹_›,‹_›⟩)
private lemma ot{U R S A B env}{a:Z}:SA U R S A B env false (iD a)↔∀c∈a,SA U R S A B env false c:=by
 refine⟨λ h=> ?_,LInfSat.disjFalse env⟩;generalize he:iD a=d at h;generalize hb:false=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases cW he with ⟨_,rfl⟩;assumption)
private lemma fy{U R S A B env}{i:N}{a:Z}:SA U R S A B env true (iX i a)↔∃x∈U,SA U R S A B (uP env i
  x) true a:=by
 refine⟨λ h=> ?_,λ⟨_,c,d⟩=>LInfSat.exTrue env i c d⟩
 generalize he:iX i a=e at h;generalize hb:true=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases pI.1 (cW he).2 with ⟨c,rfl⟩
   cases ao c;exact⟨_,‹_›,‹_›⟩)
private lemma pM{U R S A B env}{i:N}{a:Z}:SA U R S A B env false (iX i a)↔∀x∈U,SA U R S A B (uP env
  i x) false a:=by
 refine⟨λ h=> ?_,LInfSat.exFalse env i⟩;generalize he:iX i a=d at h;generalize hb:false=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases pI.1 (cW he).2 with ⟨c,rfl⟩
   cases ao c;assumption)
private lemma d9{U R S A B env}{i:N}{a:Z}:SA U R S A B env true (iA i a)↔∀x∈U,SA U R S A B (uP env i
  x) true a:=by
 refine⟨λ h=> ?_,LInfSat.allTrue env i⟩;generalize he:iA i a=d at h;generalize hb:true=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases pI.1 (cW he).2 with ⟨c,rfl⟩
   cases ao c;assumption)
private lemma oK{U R S A B env}{i:N}{a:Z}:SA U R S A B env false (iA i a)↔∃x∈U,SA U R S A B (uP env
  i x) false a:=by
 refine⟨λ h=> ?_,λ⟨_,c,d⟩=>LInfSat.allFalse env i c d⟩
 generalize he:iA i a=e at h;generalize hb:false=b at h
 cases h<;>first|exact fE (cy (by omega) he)|exact fE (bN hb)|
  (rcases pI.1 (cW he).2 with ⟨c,rfl⟩
   cases ao c;exact⟨_,‹_›,‹_›⟩)
private lemma fh{m:Bool}{k:Z}{o:Set N}(l:IL m k o)(U R S A B:Z)(env:N->Z):SA U R S A B env false k↔¬
 SA U R S A B env true k:=by
 induction l generalizing env with
 |eq i j=>simp[gq]
 |relR i j=>simp[eW]
 |relS _ i j=>simp[hH]
 |predA _ i=>simp[gP]
 |predB _ i=>simp[gQ]
 |neg _ b=>simp[fx,b env]
 |conj _ _ b=>
  rw[oq,eD];exact⟨λ⟨c,a,d⟩ ha=>(b c a env).1 d (ha c a),λ d=>bC λ h=>d λ c a=>cN.1 λ e=>h ⟨c,a,(b c
   a env).2 e⟩⟩
 |disj _ _ b=>
  rw[ot,dL];exact⟨λ ha ⟨c,a,f⟩=>(b c a env).1 (ha c a) f,λ d c a=>(b c a env).2 λ f=>d ⟨c,a,f⟩⟩
 |ex i _ b=>
  rw[pM,fy]
  exact⟨λ ha ⟨x,g,f⟩=>(b (uP env i x)).1 (ha x g) f,λ d x g=>(b (uP env i x)).2 λ f=>d ⟨x,g,f⟩⟩
 |all i _ b=>
  rw[oK,d9];exact⟨λ⟨x,g,d⟩ ha=>(b (uP env i x)).1 d (ha x g),λ d=>bC λ h=>d λ x g=>cN.1 λ e=>h ⟨x,g,
   (b (uP env i x)).2 e⟩⟩
private lemma e9{o:Bool}{e:Z}{m:Set N}(f:IL o e m){U R S A B}{e₁ e₂:N->Z}(c:∀i∈m,e₁ i=e₂ i):SA U R S
  A B e₁ true e↔SA U R S A B e₂ true e:=by
 induction f generalizing e₁ e₂ with
 |eq i j=>
  simp only[gq,ite_true,c i (by simp),c j (by simp)]
 |relR i j=>
  simp only[eW,ite_true,c i (by simp),c j (by simp)]
 |relS _ i j=>
  simp only[hH,ite_true,c i (by simp),c j (by simp)]
 |predA _ i=>simp only[gP,ite_true,c i (by simp)]
 |predB _ i=>simp only[gQ,ite_true,c i (by simp)]
 |neg a d=>
  simp only[fx,bT,fh a];exact nC (d c)
 |conj _ _ d=>
  simp only[eD];exact f2 λ g a=>d g a λ i h=>c i (bU a h)
 |disj _ _ d=>
  simp only[dL];exact xC λ g=>aR λ a=>d g a λ i h=>c i (bU a h)
 |ex i _ d=>
  simp only[fy];refine xC λ x=>aR λ _=>d λ k l=> ?_
  by_cases b:k=i
  . subst b;simp
  . simp[uN b,c k ⟨l,b⟩]
 |all i _ d=>
  simp only[d9];refine f2 λ x _=>d λ k l=> ?_
  by_cases b:k=i
  . subst b;simp
  . simp[uN b,c k ⟨l,b⟩]
private lemma r8{f a v b w:Z}(z:SI f a v b w){F}{L:Set N}(C:IL false F L){e₁ e₂:N->Z}(r:∀i∈L,e₁ i∈a
  /\e₂ i∈b/\(I (e₁ i) (e₂ i))∈f):SA a v ∅ ∅ ∅ e₁ true F↔SA b w ∅ ∅ ∅ e₂ true F:=by
 generalize hfs:false=M at C
 induction C generalizing e₁ e₂ with
 |eq i j=>
  have⟨A,B,o⟩:=r i (by simp);have⟨s,t,u⟩:=r j (by simp);simp only[gq,ite_true];constructor
  . intro h;rw[h] at o
    have⟨y,_,_,E⟩:=z.2.1 (e₁ j) s;exact(E _ B o).trans (E _ t u).symm
  . intro h;rw[h] at o
    have⟨x,_,_,E⟩:=z.2.2.1 (e₂ j) t;exact(E _ A o).trans (E _ s u).symm
 |relR i j=>
  have⟨A,B,o⟩:=r i (by simp);have⟨s,t,u⟩:=r j (by simp);simp only[eW,ite_true]
  exact z.2.2.2 _ A _ s _ B _ t o u
 |relS p=>exact fE (q2 (hfs.trans p))
 |predA p=>exact fE (q2 (hfs.trans p))
 |predB p=>exact fE (q2 (hfs.trans p))
 |neg e q=>
  subst hfs;simp only[fx,bT,fh e];exact nC (q r)
 |conj _ _ q=>
  simp only[eD];exact f2 λ H e=>q H e λ i J=>r i (bU e J)
 |disj _ _ q=>
  simp only[dL];exact xC λ H=>aR λ e=>q H e λ i J=>r i (bU e J)
 |ex i _ q=>
  simp only[fy]
  have d:∀x∈a,∀y∈b,I x y∈f->∀k,k∈_->uP e₁ i x k∈a/\uP e₂ i y k∈b/\(I (uP e₁ i x k) (uP e₂ i y k))∈f
   :=λ x g y l c k K=>by
     by_cases m:k=i
     . subst m;simpa using ⟨g,l,c⟩
     . simpa[uN m] using r k ⟨K,m⟩
  constructor
  . rintro⟨x,g,p⟩
    have⟨y,l,c,_⟩:=z.2.1 x g;exact⟨y,l,(q (d x g y l c)).1 p⟩
  . rintro⟨y,l,p⟩
    have⟨x,g,c,_⟩:=z.2.2.1 y l;exact⟨x,g,(q (d x g y l c)).2 p⟩
 |all i _ q=>
  simp only[d9]
  have d:∀x∈a,∀y∈b,I x y∈f->∀k,k∈_->uP e₁ i x k∈a/\uP e₂ i y k∈b/\(I (uP e₁ i x k) (uP e₂ i y k))∈f
   :=λ x g y l c k K=>by
     by_cases m:k=i
     . subst m;simpa using ⟨g,l,c⟩
     . simpa[uN m] using r k ⟨K,m⟩
  constructor
  . intro p y l
    have⟨x,g,c,_⟩:=z.2.2.1 y l;exact(q (d x g y l c)).1 (p x g)
  . intro p x g
    have⟨y,l,c,_⟩:=z.2.1 x g;exact(q (d x g y l c)).2 (p y l)
private lemma kh(g:Y){f a b c d:Z}(h:SI f a b c d):EA g a b c d:=λ _ _ e=>r8 h e λ _ i=>fE i
private lemma oL{f a h b i:Z}(C:SI f a h b i):∃g,SI g b i a h:=by
 refine⟨(cm b a).sep (λ p=>∃x∈a,∃y∈b,p=I y x/\(I x y)∈f),?_⟩
 have v:∀x y,I y x∈(cm b a).sep (λ p=>∃w∈a,∃z∈b,p=I z w/\(I w z)∈f)↔x∈a/\y∈b/\(I x y)∈f:=λ x y=>by
  simp only[mS,aM,pI]
  exact⟨λ⟨_,_,o,_,q,⟨H,J⟩,c⟩=>⟨J▸o,H▸q,J▸H▸c⟩,λ⟨d,e,c⟩=>⟨⟨y,e,x,d,⟨rfl,rfl⟩⟩,x,d,y,e,⟨rfl,rfl⟩,c⟩⟩
 refine⟨λ p K=>by
   obtain⟨x,d,y,e,rfl,_⟩:=(mS.1 K).2;exact⟨y,e,x,d,rfl⟩,
  λ y e=>by
   have⟨x,d,c,E⟩:=C.2.2.1 y e;exact⟨x,d,(v x y).2 ⟨d,e,c⟩,λ w o F=>E w o ((v w y).1 F).2.2⟩,
  λ x d=>by
   have⟨y,e,c,E⟩:=C.2.1 x d;exact⟨y,e,(v x y).2 ⟨d,e,c⟩,λ z q F=>E z q ((v x z).1 F).2.2⟩,
  λ j r k s l t m u A B=>(C.2.2.2 l t m u j r k s ((v l j).1 A).2.2 ((v m k).1 B).2.2).symm⟩
private lemma lm{f g a o c q b r:Z}(X:SI f a o c q)(hg:SI g c q b r):∃h,SI h a o b r:=by
 let h:=(cm a b).sep λ p=>∃x∈a,∃y∈c,∃z∈b,p=I x z/\(I x y)∈f/\(I y z)∈g
 have U:∀x z,I x z∈h↔x∈a/\z∈b/\∃y∈c,I x y∈f/\(I y z)∈g:=λ x z=>by
  simp only[h,mS,aM,pI];exact⟨λ⟨_,_,B,y,m,_,C,⟨e1,e2⟩,h1,h2⟩=>⟨e1▸B,e2▸C,y,m,e1▸h1,e2▸h2⟩,λ⟨k,l,y,m,
   h1,h2⟩=>⟨⟨x,k,z,l,⟨rfl,rfl⟩⟩,x,k,y,m,z,l,⟨rfl,rfl⟩,h1,h2⟩⟩
 refine⟨h,λ p hp=>by
   obtain⟨x,k,z,l,rfl⟩:=aM.1 (mS.1 hp).1;exact⟨x,k,z,l,rfl⟩,
  λ x k=>by
   have⟨y,m,E,F⟩:=X.2.1 x k;have⟨z,l,H,am⟩:=hg.2.1 y m
   refine⟨z,l,(U x z).2 ⟨k,l,y,m,E,H⟩,λ z' C h'=> ?_⟩;have⟨y',J,d,e⟩:=((U x z').1 h').2.2
   rw[F y' J d] at e;exact am z' C e,
  λ z l=>by
   have⟨y,m,H,F⟩:=hg.2.2.1 z l;have⟨x,k,E,az⟩:=X.2.2.1 y m
   refine⟨x,k,(U x z).2 ⟨k,l,y,m,E,H⟩,λ x' B h'=> ?_⟩;have⟨y',J,d,e⟩:=((U x' z).1 h').2.2
   rw[F y' J e] at d;exact az x' B d,
  λ s K t L u M v P V W=>by
   have⟨w,i,Q,R⟩:=((U s u).1 V).2.2;have⟨A,j,S,T⟩:=((U t v).1 W).2.2
   exact(X.2.2.2 s K t L w i A j Q S).trans (hg.2.2.2 w i A j u M v P R T)⟩
private def nh(a b:Z):Z:=i9 {a,b}
private def qH(a b:Z):Z:=iD {a,b}
private def f7(a b:Z):Z:=qH (i8 a) b
private def qI(a b:Z):Z:=nh (f7 a b) (f7 b a)
private lemma cq{k:Bool}{l:Z}{a b:Set N}(m:IL k l a)(c:IL k l b):a=b:=by
 induction m generalizing b with
 |eq i j=>generalize h0:i7 i j=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases pI.1 (cW h0).2 with ⟨e,g⟩
   cases ao e;cases ao g;rfl)
 |relR i j=>generalize h0:i3 i j=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases pI.1 (cW h0).2 with ⟨e,g⟩
   cases ao e;cases ao g;rfl)
 |relS _ i j=>generalize h0:i4 i j=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases pI.1 (cW h0).2 with ⟨e,g⟩
   cases ao e;cases ao g;rfl)
 |predA _ i=>generalize h0:i5 i=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (cases ao (cW h0).2;rfl)
 |predB _ i=>generalize h0:i6 i=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (cases ao (cW h0).2;rfl)
 |neg _ f=>generalize h0:i8 _=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases cW h0 with ⟨_,rfl⟩;exact f ‹_›)
 |conj _ _ f=>generalize h0:i9 _=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases cW h0 with ⟨_,rfl⟩
   rename_i h2 _;exact Set.iUnion₂_congr λ h d=>f h d (h2 h d))
 |disj _ _ f=>generalize h0:iD _=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases cW h0 with ⟨_,rfl⟩
   rename_i h2 _;exact Set.iUnion₂_congr λ h d=>f h d (h2 h d))
 |ex i _ f=>generalize h0:iX i _=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases pI.1 (cW h0).2 with ⟨e,rfl⟩
   cases ao e;rw[f ‹_›])
 |all i _ f=>generalize h0:iA i _=z at c;cases c<;>first|exact fE (cy (by omega) h0)|
  (rcases pI.1 (cW h0).2 with ⟨e,rfl⟩
   cases ao e;rw[f ‹_›])
private lemma iS{q f l a b}(d:IL q f a)(h:IL q l b)(c:a.Finite)(i:b.Finite):IL q (nh f l) (a∪b):=by
 let j:Z->Set N:=λ e=> @ite _ (e=f) (pD _) a b
 by_cases p:f=l
 . subst p
   have r:a=b:=cq d h;subst r;have o:(⋃e∈({f,f}:Z),(λ _=>a) e)=a∪a:=by ext k;simp
   rw[<-o];exact IsLInfFormula.conj (λ e g=>by simp at g;subst g;exact d) (o.symm▸c.union c)
 . have o:(⋃e∈({f,l}:Z),j e)=a∪b:=by
    ext k;simp only[sU,mI,m1,s4]
    constructor
    . rintro⟨e,rfl|rfl,m⟩
      . exact oI (by simpa[j] using m)
      . exact oR (by simpa[j,Ne.symm p] using m)
    . rintro(m|m)
      . exact⟨f,oI rfl,by simpa[j] using m⟩
      . exact⟨l,oR rfl,by simpa[j,Ne.symm p] using m⟩
   rw[<-o];refine IsLInfFormula.conj (λ e g=> ?_) (o.symm▸c.union i)
   obtain rfl|rfl:=(by simpa using g:e=f\/e=l)
   . simpa[j] using d
   . simpa[j,Ne.symm p] using h
private lemma bm{d e c}(h:IL d e c):c.Finite:=by
 induction h with
 |eq i j=>exact(sG j).insert i
 |relR i j=>exact(sG j).insert i
 |relS _ i j=>exact(sG j).insert i
 |predA _ i=>exact sG i
 |predB _ i=>exact sG i
 |neg _ a=>exact a
 |conj _ b=>exact b
 |disj _ b=>exact b
 |ex _ _ a=>exact a.sdiff
 |all _ _ a=>exact a.sdiff
private lemma pN{o h i b c}(d:IL o h b)(e:IL o i c):IL o (qH h i) (b∪c):=by
 let f:Z->Set N:=λ j=> @ite _ (j=h) (pD _) b c
 have m:∀j∈({h,i}:Z),IL o j (f j):=λ j p=>by
  rcases (by simpa using p:j=h\/j=i) with a|a<;>rw[a]
  . simpa[f] using d
  . by_cases l:i=h
    . subst l;simpa[f,cq d e] using d
    . simpa[f,l] using e
 have q:(⋃j∈({h,i}:Z),f j)=b∪c:=by
  ext k;simp only[sU,mI,m1,s4]
  refine⟨?_,?_⟩
  . rintro⟨j,a|a,g⟩
    . exact oI (by rw[a] at g;simpa[f] using g)
    . rw[a] at g;by_cases l:i=h
      . subst l;exact oI (by simpa[f] using g)
      . exact oR (by simpa[f,l] using g)
  . rintro(g|g)
    . exact⟨h,oI rfl,by simpa[f] using g⟩
    . by_cases l:i=h
      . subst l;rw[<-cq d e] at g
        exact⟨i,oI rfl,by simpa[f] using g⟩
      . exact⟨i,oR rfl,by simpa[f,l] using g⟩
 rw[<-q];exact IsLInfFormula.disj m (q.symm▸(bm d).union (bm e))
private lemma iV{e f g a b}(c:IL e f a)(d:IL e g b):IL e (f7 f g) (a∪b):=pN c.neg d
private lemma oO{g h i a b}(e:IL g h a)(f:IL g i b):IL g (qI h i) (a∪b):=by
 have c:=iV e f;have d:=iV f e;have j:=iS c d (bm c) (bm d)
 have k:(a∪b)∪(b∪a)=a∪b:=by ext;simp[or_comm]
 rwa[k] at j
private lemma ln{U R S A B env a b}:SA U R S A B env true (nh a b)↔SA U R S A B env true a/\SA U R S
 A B env true b:=by
 simp[nh,eD]
private lemma sZ{U R S A B env a b}:SA U R S A B env true (qH a b)↔SA U R S A B env true a\/SA U R S
 A B env true b:=by
 simp[qH,dL]
private lemma lp{U R S A B env e c d a}(b:IL e c a):SA U R S A B env true (f7 c d)↔(SA U R S A B env
 true c->SA U R S A B env true d):=by
 simp only[f7,sZ,fx,bT,fh b];exact⟨λ h f=>h.resolve_left (not_not.2 f),λ h=>(cE _).elim (oR∘h) oI⟩
private lemma r9{U R S A B env j g i c d}(e:IL j g c)(f:IL j i d):SA U R S A B env true (qI g i)↔(SA
 U R S A B env true g↔SA U R S A B env true i):=by
 simp only[qI,ln,lp e,lp f];exact⟨λ⟨a,b⟩=>⟨a,b⟩,λ h=>⟨h.1,h.2⟩⟩
private lemma dv{M:Z}(h:KP M):(∀i j,i7 i j∈M)/\(∀i j,i3 i j∈M)/\(∀i j,i4 i j∈M)/\(∀i,i5 i∈M)/\(∀i,i6
  i∈M)/\(∀e∈M,i8 e∈M)/\(∀g∈M,i9 g∈M)/\(∀g∈M,iD g∈M)/\(∀i,∀e∈M,iX i e∈M)/\(∀i,∀e∈M,iA i e∈M)/\(∀e∈M,∀
  f∈M,nh e f∈M)/\(∀e∈M,∀f∈M,qH e f∈M)/\(∀e∈M,∀f∈M,f7 e f∈M)/\(∀e∈M,∀f∈M,qI e f∈M):=by
 have c:=bc h;have d:=λ{a b} ha hb=>ba h (x:=a) (y:=b) ha hb
 refine⟨λ i j=>d (c 0) (d (c i) (c j)),λ i j=>d (c 1) (d (c i) (c j)),λ i j=>d (c 2) (d (c i) (c j))
  ,λ i=>d (c 3) (c i),λ i=>d (c 4) (c i),λ _ a=>d (c 5) a,λ _ a=>d (c 6) a,λ _ a=>d (c 7) a,λ i _ a
  =>d (c 8) (d (c i) a),λ i _ a=>d (c 9) (d (c i) a),λ _ a _ b=>d (c 6) (ir h a b),λ _ a _ b=>d (c 7
  ) (ir h a b),λ _ a _ b=>d (c 7) (ir h (d (c 5) a) b),λ _ a _ b=>d (c 6) (ir h (d (c 7) (ir h (d (c
  5) a) b)) (d (c 7) (ir h (d (c 5) b) a)))⟩
private def bP(s V:Z):Z:=s.sep λ p=>∃k∈V,∃y,p=I k y
private lemma fj{s V p:Z}:p∈bP s V↔p∈s/\∃k∈V,∃y,p=(I k y):=mS
private lemma bX{s W V:Z}(c:av s W)(a:V⊆W):av (bP s V) V:=by
 refine bi.2 ⟨λ p d=> ?_,λ k b=> ?_⟩
 . obtain⟨k,b,y,rfl⟩:=(fj.1 d).2;exact⟨k,b,y,rfl⟩
 . refine⟨aF s k,fj.2 ⟨a5 c (a b),k,b,_,rfl⟩,λ y e=>((aX c (a b)).2 (fj.1 e).1).symm⟩
private lemma bQ{s W V k:Z}(c:av s W)(a:V⊆W)(b:k∈V):aF (bP s V) k=aF s k:=(aX (bX c a) b).2 (fj.2 ⟨
  a5 c (a b),k,b,_,rfl⟩)
private def ff:aq 3 (λ v=>v 0=bP (v 1) (v 2)):=by
 have j:aq 3 (λ v=>(∀p∈v 0,p∈v 1/\∃u∈p,∃y∈u,∃k∈v 2,p=I k y)/\(∀p∈v 1,∀f∈p,∀k∈f,∀g∈p,∀y∈g,p=I k y->k∈
   v 2->p∈v 0)):=(G (aw 0 (G (dM 3 1) (ap 3 (ap 4 (ap 2 (D ![3,6,5] bx)))))) (aw 1 (dk 3 ((dM 4 2
   ).imp (dM 3 0)))))
 refine j.congr λ v=>⟨λ⟨l,m⟩=>zE λ p=>(⟨λ h=>by
    rcases l p h with ⟨c,_,_,y,_,k,d,e⟩;exact⟨c,k,d,y,e⟩,
    λ⟨c,k,d,y,e⟩=>(b3 (a:=k) (b:=y) (R:=λ a _=>a∈v 2->p∈v 0)).1 (e▸m p c) d⟩:
    p∈v 0↔_).trans fj.symm,
  λ e=>⟨λ p h=>by
    obtain⟨c,k,d,y,rfl⟩:=fj.1 (e▸h);exact⟨c,{k,y},by simp[I],y,by simp,k,d,rfl⟩,
   λ p c _ _ k _ _ _ y _ i d=>e.symm▸fj.2 ⟨c,k,d,y,i⟩⟩⟩
private lemma oQ{M s V:Z}(h:KP M)(c:s∈M)(d:V∈M):bP s V∈M:=by
 have e:=dI 2 (dX 0 (dX 2 (dX 1 (D ![0,4,3] bx))));exact bD h e ![V] (fC d e0) c λ _ _=>⟨λ⟨k,a,y,b⟩
   =>b▸⟨{k,y},by simp[I],y,by simp,k,a,rfl⟩,λ⟨_,_,y,_,k,a,b⟩=>⟨k,a,y,b⟩⟩
private def bj(U:Z):Z:=zU (zR λ V:{V//V∈b6 al}=>aE V.1 U)
private lemma dg{U s:Z}:s∈bj U↔∃V∈b6 al,s∈aE V U:=by
 simp only[bj,mU,mR,Subtype.exists];exact⟨λ⟨_,⟨V,a,rfl⟩,b⟩=>⟨V,a,b⟩,λ⟨V,a,b⟩=>⟨_,⟨V,a,rfl⟩,b⟩⟩
private lemma iQ{V:Z}(c:V∈b6 al):∃n:N,V⊆O n:=by
 have⟨a,s,d⟩:=hC.1 c;refine⟨s.sup aT+1,λ k b=> ?_⟩;obtain⟨i,rfl⟩:=aa.1 (a b);refine ai.2 (n3 ?_)
 have e:=Finset.le_sup (f:=aT) ((d (O i)).1 b);rwa[ae] at e
private lemma cR{M V U:Z}(h:KP M)(x:V∈b6 al)(y:U∈M):aE V U∈M:=by
 have e:V∈M:=bG h _ (gO h (a7 h)) V x
 by_cases i:U=∅
 . subst i
   by_cases j:V=∅
   . subst j
     have t:aE ∅ ∅=({∅}:Z):=by
      ext f;simp only[ak,m1]
      exact⟨λ⟨l,_⟩=>zE λ p=>by
        simp only[nE,uR];intro hp;have⟨_,z,_⟩:=(bi.1 l).1 p hp;exact nE _ z,
       λ l=>l.symm▸⟨bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩,λ _ h=>fE (nE _ h)⟩⟩
     rw[t];exact fQ h (bL h)
   . have t:aE V ∅=∅:=by
      ext f;simp only[ak,nE,uR]
      rintro⟨_,l⟩
      have⟨k,b⟩:=dV.1 j;exact l k b
     rw[t];exact bL h
 . have⟨n,a⟩:=iQ x
   obtain⟨A,m,o⟩:=cv h (D ![1,0,2] ff) ![V] (fC e e0) (b8 h y n) (λ g=>bP g V) (λ _ _ _ _=>iR) (λ g
    q=>oQ h (bG h _ (b8 h y n) g q) e);convert m using 1;ext f;rw[o,ak];constructor
   . rintro⟨u,v⟩
     have⟨r,c⟩:=dV.1 i;let g:=a9 (O n) λ k=> @ite _ (k∈V) (pD _) (aF f k) r
     have q:g∈aE (O n) U:=ak.2
      ⟨ab _ _,λ k b=>by
       rw[ah _ b];by_cases d:k∈V
       . rw[i1 d];exact v k d
       . rw[i2 d];exact c⟩
     refine⟨g,q,bA u (bX (ab _ _) a) λ k b=> ?_⟩;rw[bQ (ab _ _) a b,ah _ (a b),i1 b]
   . rintro⟨g,q,rfl⟩
     have⟨s,w⟩:=ak.1 q
     exact⟨bX s a,λ k b=>by
      rw[bQ s a b];exact w k (a b)⟩
private lemma ia{M U:Z}(h:KP M)(z:U∈M):bj U∈M:=by
 have o:=gO h (a7 h);have A:=fW h z
 by_cases q:U=∅
 . subst q
   have B:bj ∅=({∅}:Z):=by
    ext f;simp only[dg,ak,m1]
    constructor
    . rintro⟨V,_,r,C⟩
      ext p;simp only[nE,uR];intro R
      have⟨k,a,_⟩:=(bi.1 r).1 p R;exact nE _ (C k a)
    . rintro rfl
      exact⟨∅,hC.2 ⟨by simp,∅,by simp⟩,bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩,λ _ h=>fE (nE _
       h)⟩
   rw[B];exact fQ h (bL h)
 . have S:aq 4 (λ v=>(∀f∈v 1,av f (v 0)/\∀k∈v 0,∀p∈f,∀u∈p,∀y∈u,p=I k y->y∈v 2)/\(∀g∈v 3,(∀k∈v 0,∃p∈g
   ,∃u∈p,∃y∈u,p=I k y)->∃f∈v 1,f=bP g (v 0))):=(G (aw 1 (G (D ![4,0] cM) (aw 0 (aB 4 5 (dM 6 2)))))
   (aw 3 ((aw 0 (ap 4 (ap 6 (ap 7
        (D ![6,5,8] bx))))).imp
        (ap 1 (D ![5,4,0] ff)))))
   rcases cv h S ![U,dK U] (fC z (fC A e0)) o (λ V=>aE V U) (λ V i Y_ _=>by
      constructor
      . rintro rfl
        refine⟨λ f r=> ?_,λ g E d=> ?_⟩
        . have⟨c,e⟩:=ak.1 r
          exact⟨c,λ k a=>(ad c a).2 (e k a)⟩
        . have⟨n,F⟩:=cx.1 E
          have⟨j,H⟩:=ak.1 F
          have b:V⊆O n:=λ k a=>by
           obtain⟨p,J,_,_,y,_,rfl⟩:=d k a;obtain⟨k',K,_,B⟩:=(bi.1 j).1 _ J;exact(pI.1 B).1▸K
          exact⟨bP g V,ak.2 ⟨bX j b,λ k a=>by
           rw[bQ j b a];exact H k (b a)⟩,rfl⟩
      . rintro⟨T,W⟩;ext f;rw[ak]
        constructor
        . intro r;have⟨c,e⟩:=T f r
          exact⟨c,λ k a=>(ad c a).1 (e k a)⟩
        . rintro⟨c,e⟩
          have⟨n,b⟩:=iQ i;have⟨t,l⟩:=dV.1 q;let g:=a9 (O n) λ k=> @ite _ (k∈V) (pD _) (aF f k) t
          have E:g∈dK U:=cx.2 ⟨n,ak.2
           ⟨ab _ _,λ k a=>by
            rw[ah _ a];by_cases m:k∈V
            . rw[i1 m];exact e k m
            . rw[i2 m];exact l⟩⟩
          have d:∀k∈V,∃p∈g,∃u∈p,∃y∈u,p=(I k y):=λ k a=>⟨I k (aF g k),a5 (ab _ _) (b a),{k,aF g k},by
            simp[I],aF g k,by simp,rfl⟩
          have⟨X,L,P⟩:=W g E d;have hff':f=X:=P.symm▸bA c
           (bX (ab _ _) b) λ k a=>by
            dsimp only[g];change aF f k=aF (bP (a9 (O n) _) V) k;rw[bQ (ab _ _) b a,ah _ (b a),i1 a]
          exact hff'▸L)
    (λ _ i=>cR h i z) with ⟨ac,w,x⟩
   convert c9 h w using 1;ext s;simp only[dg,mU,x]
   exact⟨λ⟨V,i,Q⟩=>⟨_,⟨V,i,rfl⟩,Q⟩,λ⟨_,⟨V,i,rfl⟩,Q⟩=>⟨V,i,Q⟩⟩
private def aY(a:Set N):Z:=al.sep λ k=>∃i∈a,k=O i
private lemma bs{a:Set N}{k:Z}:k∈aY a↔∃i∈a,k=O i:=by simp only[aY,mS,aa,uI];exact λ⟨i,_,b⟩=>⟨i,b⟩
private lemma bb{b:Set N}(a:b.Finite):aY b∈b6 al:=by
 refine hC.2 ⟨λ _ c=>(mS.1 c).1,@Finset.image _ _ (Classical.decEq _) O a.toFinset,λ k=> ?_⟩
 simp only[bs,@Finset.mem_image _ _ (Classical.decEq _),Set.Finite.mem_toFinset,uW]
private def cn(U R S A B:Z)(a:Set N)(b:Z):Z:=(aE (aY a) U).sep λ s=>SA U R S A B (λ i=>aF s (O i))
 true b
private def fZ(V' g s x h:Z):Prop:=(g∈V'->∀p∈h,∀u∈p,∀y∈u,p=I g y->y=x)/\(∀k∈V',k≠g->∀a∈h,∀e∈a,∀b∈e,a
 =I k b->∀c∈s,∀f∈c,∀d∈f,c=I k d->b=d)
private def jb:=dI 5 (G ((dM 1 0).imp (dy 4 1 (dE 5 3))) (dA 0 (((dE 5 1).neg).imp (dy 4 5 (dy 2 5 (
 dE 6 7))))))
private def gG(V' a s x:Z):Z:=a9 V' λ k=> @ite _ (k=a) (pD _) x (aF s k)
private lemma iH{V' b s x U:Z}(e:s∈aE (V'\{b}) U)(f:x∈U):gG V' b s x∈aE V' U:=by
 have⟨_,c⟩:=ak.1 e;refine ak.2 ⟨ab _ _,λ k d=> ?_⟩;dsimp only[gG];rw[ah _ d]
 by_cases a:k=b
 . rw[i1 a];exact f
 . rw[i2 a];exact c k (by simp[mF,d,a])
private lemma dY{V' d s x f:Z}(h:av s (V'\{d}))(c:av f V'):fZ V' d s x f↔f=gG V' d s x:=by
 constructor
 . rintro⟨i,j⟩
   refine bA c (ab _ _) λ k b=> ?_;dsimp only[gG];rw[ah _ b]
   by_cases a:k=d
   . subst a;rw[i1 rfl];exact(ad c b).1 (i b)
   . rw[i2 a]
     have g:k∈V'\{d}:=by simp[mF,b,a]
     exact(ad h g).1 ((ad c b).1 (j k b a))
 . rintro rfl
   refine⟨λ a=>(ad (ab _ _) a).2 ?_,λ k b e=>(ad (ab _ _) b).2 ((ad h (by simp[mF,b,e])).2 ?_)⟩
   . rw[ah _ a,i1 rfl]
   . rw[ah _ b,i2 e]
private def di(a V T:Z)(P:Z->Prop):Prop:=(∀s∈T,s∈a/\av s V/\P s)/\(∀s∈a,av s V->P s->s∈T)
private lemma lW{U V T:Z}(l:V∈b6 al){P:Z->Prop}:di (bj U) V T P↔T=(aE V U).sep P:=by
 have a:∀s,s∈bj U/\av s V↔s∈aE V U:=λ s=>by
   simp only[dg,ak];refine⟨λ⟨⟨V',_,c,h⟩,b⟩=>⟨b,λ k m=> ?_⟩,λ⟨b,o⟩=>⟨⟨V,l,b,o⟩,b⟩⟩;have d:=a5 b m
   obtain⟨t,f,_,p⟩:=(bi.1 c).1 _ d;have⟨q,_⟩:=pI.1 p;subst q;exact(aX c f).2 d▸h k f
 constructor
 . rintro⟨i,r⟩;ext s;rw[mS]
   exact⟨λ e=>⟨(a s).1 ⟨(i s e).1,(i s e).2.1⟩,(i s e).2.2⟩,λ⟨e,d⟩=>r s ((a s).2 e).1 ((a s).2 e).2
    d⟩
 . rintro rfl
   exact⟨λ s e=>by
     have⟨g,d⟩:=mS.1 e;exact⟨((a s).2 g).1,((a s).2 g).2,d⟩,
    λ s j b d=>mS.2 ⟨(a s).1 ⟨j,b⟩,d⟩⟩
private def gR{n:N}(a b c:F0 n){P:(F0 n->Z)->Z->Prop}(d:aq (n+1) (λ w=>P (λ k=>w (kS k)) (w (fL n)))
  ):aq n (λ v=>di (v a) (v b) (v c) (P v)):=(G (aw c (G (dM (fL n) (kS a)) (G (D ![fL n,(kS b)] cM)
  d))) (aw a ((D ![fL n,(kS b)] cM).imp (d.imp (dM (fL n) (kS c))))))
private def dt:∀k:N,aq 1 (λ v=>v 0=O k)
 |0=>bJ
 |k+1=>by
  have b:aq 1 (λ v=>∃x∈v 0,x=O k/\v 0=iT x x):=ap 0 (G ((dt k).comp ![1]) (D ![0,1] ck))
  exact b.congr λ v=>⟨λ⟨_,_,c,d⟩=>d.trans (by rw[c];rfl),λ a=>⟨O k,a.symm▸mI.2 (oI rfl),rfl,a⟩⟩
private def fU(t:N):aq 2 (λ v=>v 0=I (O t) (v 1)):=by
 have f:aq 2 (λ v=>∃c∈v 0,∃a∈c,∃d∈v 0,∃b∈d,v 0=I a b/\a=O t/\b=v 1):=bh 0 (G ((dt t).comp ![2]) (dE
   3 1))
 exact f.congr λ v=>aN.trans ⟨λ⟨_,_,e,g,h⟩=>by
  rw[e,g,h],
  λ e=>⟨O t,v 1,e,rfl,rfl⟩⟩
private def cw(t:N):aq 3 (λ v=>v 0=(O t).pair (I (v 1) (v 2))):=by
 have f:aq 3 (λ v=>∃c∈v 0,∃a∈c,∃d∈v 0,∃b∈d,v 0=I a b/\a=O t/\b=I (v 1) (v 2)):=bh 0 (G ((dt t).comp
   ![3]) (D ![4,1,2] bx))
 exact f.congr λ v=>aN.trans ⟨λ⟨_,_,e,g,h⟩=>by
  rw[e,g,h],
  λ e=>⟨O t,I (v 1) (v 2),e,rfl,rfl⟩⟩
private def eE{n:N}(a:F0 n){Q:(F0 n->Z)->Z->Z->Z->Prop}(i:aq (n+3) (λ w=>Q (λ k=>w (kS (kS (kS k))))
  (w (kS (kS (fL n)))) (w (kS (fL (n+1)))) (w (fL (n+2))))):aq n (λ v=>∃q∈v a,∃b∈q,∃g∈b,∃c∈q,∃f∈c,q=
  I g f/\∃d∈f,∃V'∈d,∃e∈f,∃h∈e,f=I V' h/\Q v g V' h):=by
 refine ap a (bh (fL n) (bh (fL (n+2)) ((i.comp (fJ (fL (n+4)) (fJ (kS (fL (n+3))) (fJ (kS (fL (n+1)
  )).castSucc.castSucc λ k=>(kS (kS (kS k))).castSucc.castSucc)))).congr λ _=>by
  simp only[fA,lL,lC])))
private lemma bg{W:Z}{R:Z->Z->Z->Prop}:(∃q∈W,∃c∈q,∃b∈c,∃d∈q,∃e∈d,q=I b e/\∃f∈e,∃V'∈f,∃g∈e,∃a∈g,e=I
  V' a/\R b V' a)↔∃b V' a,I b (I V' a)∈W/\R b V' a:=by
 constructor
 . rintro⟨q,h,j⟩
   obtain⟨b,e,rfl,k⟩:=aN.1 j;obtain⟨V',a,rfl,i⟩:=aN.1 k;exact⟨b,V',a,h,i⟩
 . rintro⟨b,V',a,h,i⟩
   exact⟨_,h,aN.2 ⟨b,I V' a,rfl,aN.2 ⟨V',a,rfl,i⟩⟩⟩
private def oT{n:N}(a:F0 n){Q:(F0 n->Z)->Z->Z->Z->Prop}(i:aq (n+3) (λ w=>Q (λ k=>w (kS (kS (kS k))))
  (w (kS (kS (fL n)))) (w (kS (fL (n+1)))) (w (fL (n+2))))):aq n (λ v=>∀q∈v a,∀b∈q,∀g∈b,∀c∈q,∀f∈c,q=
  I g f->∀d∈f,∀V'∈d,∀e∈f,∀h∈e,f=I V' h->Q v g V' h):=by
 refine aw a (dk (fL n) (dk (fL (n+2)) ((i.comp (fJ (fL (n+4)) (fJ (kS (fL (n+3))) (fJ (kS (fL (n+1)
  )).castSucc.castSucc λ k=>(kS (kS (kS k))).castSucc.castSucc)))).congr λ _=>by
  simp only[fA,lL,lC])))
private lemma lX{W:Z}{R:Z->Z->Z->Prop}:(∀q∈W,∀c∈q,∀a∈c,∀d∈q,∀e∈d,q=I a e->∀f∈e,∀V'∈f,∀g∈e,∀b∈g,e=I
  V' b->R a V' b)↔∀a V' b,I a (I V' b)∈W->R a V' b:=by
 constructor
 . intro h a V' b i
   exact b3.1 (b3.1 (h _ i))
 . intro h q i _ _ a _ _ _ e _ j _ _ V' _ _ _ b _ k
   subst j;subst k;exact h a V' b i
private def kq(J:Bool)(U R S A B E H w W y V T:Z):Prop:=V∈H/\((∃j∈E,∃C∈E,y=I (O 0) (I j C)/\V={j,C}
  /\di w V T λ s=>∀l∈s,∀h∈l,∀m∈h,l=I j m->∀o∈s,∀i∈o,∀q∈i,o=I C q->m=q)\/(∃j∈E,∃C∈E,y=I (O 1) (I j C)
  /\V={j,C}/\di w V T λ s=>∀l∈s,∀h∈l,∀m∈h,l=I j m->∀o∈s,∀i∈o,∀q∈i,o=I C q->(I m q)∈R)\/(if J then(∃j
  ∈E,∃C∈E,y=I (O 2) (I j C)/\V={j,C}/\di w V T λ s=>∀l∈s,∀h∈l,∀m∈h,l=I j m->∀o∈s,∀i∈o,∀q∈i,o=I C q->
  (I m q)∈S)\/(∃j∈E,y=I (O 3) j/\V={j}/\di w V T λ s=>∀p∈s,∀u∈p,∀x∈u,p=I j x->x∈A)\/(∃j∈E,y=I (O 4)
  j/\V={j}/\di w V T λ s=>∀p∈s,∀u∈p,∀x∈u,p=I j x->x∈B) else False)\/(∃f∈W,∃a∈f,∃v∈a,∃b∈f,∃e∈b,f=I v
  e/\∃c∈e,∃V'∈c,∃d∈e,∃r∈d,e=I V' r/\y=I (O 5) v/\V=V'/\di w V T λ s=>s∉r)\/(∃h∈y,∃t∈h,∃i∈y,∃F∈i,y=
  t.pair F/\t=O 6/\(∀v∈F,∃f∈W,∃a∈f,∃g∈a,∃b∈f,∃e∈b,f=I g e/\∃c∈e,∃V'∈c,∃d∈e,∃r∈d,e=I V' r/\g=v/\V'⊆V)
  /\(∀k∈V,∃v∈F,∃f∈W,∃a∈f,∃g∈a,∃b∈f,∃e∈b,f=I g e/\∃c∈e,∃V'∈c,∃d∈e,∃r∈d,e=I V' r/\g=v/\k∈V')/\di w V T
  λ s=>∀v∈F,∀f∈W,∀a∈f,∀g∈a,∀b∈f,∀e∈b,f=I g e->∀c∈e,∀V'∈c,∀d∈e,∀r∈d,e=I V' r->g=v->∀z∈w,z=bP s V'->z∈
  r)\/(∃h∈y,∃t∈h,∃i∈y,∃F∈i,y=t.pair F/\t=O 7/\(∀v∈F,∃f∈W,∃a∈f,∃g∈a,∃b∈f,∃e∈b,f=I g e/\∃c∈e,∃V'∈c,∃d∈
  e,∃r∈d,e=I V' r/\g=v/\V'⊆V)/\(∀k∈V,∃v∈F,∃f∈W,∃a∈f,∃g∈a,∃b∈f,∃e∈b,f=I g e/\∃c∈e,∃V'∈c,∃d∈e,∃r∈d,e=I
  V' r/\g=v/\k∈V')/\di w V T λ s=>∃v∈F,∃f∈W,∃a∈f,∃g∈a,∃b∈f,∃e∈b,f=I g e/\∃c∈e,∃V'∈c,∃d∈e,∃r∈d,e=I V'
  r/\g=v/\∃z∈w,z=bP s V'/\z∈r)\/(∃j∈E,∃f∈W,∃a∈f,∃v∈a,∃b∈f,∃e∈b,f=I v e/\∃c∈e,∃V'∈c,∃d∈e,∃r∈d,e=I V'
  r/\y=I (O 8) (I j v)/\V=V'\{j}/\di w V T λ s=>∃x∈U,∃z∈w,av z V'/\fZ V' j s x z/\z∈r)\/(∃j∈E,∃f∈W,∃
  a∈f,∃v∈a,∃b∈f,∃e∈b,f=I v e/\∃c∈e,∃V'∈c,∃d∈e,∃r∈d,e=I V' r/\y=I (O 9) (I j v)/\V=V'\{j}/\di w V T
  λ s=>∀x∈U,∀z∈w,av z V'->fZ V' j s x z->z∈r))
private def fH(h:Bool)(U R S A B i f j W:Z):Prop:=∀q∈W,∃a∈q,∃g∈a,∃b∈q,∃e∈b,q=I g e/\∃c∈e,∃V∈c,∃d∈e,∃
 T∈d,e=I V T/\kq h U R S A B i f j W g V T
private def rc:aq 12 (λ v=>∃g∈v 5,∃h∈v 5,v 9=I (O 0) (I g h)/\v 10={g,h}/\di (v 7) (v 10) (v 11) λ s
  =>∀a∈s,∀e∈a,∀b∈e,a=I g b->∀c∈s,∀f∈c,∀d∈f,c=I h d->b=d):=ap 5 (ap 5 (G ((cw 0).comp ![9,12,13]) (G
  (D ![10,12,13] kp) (gR 7 10 11 (aB 14 12 (aB 14 13 (dE 15 16)))))))
private def ni(t:N)(a:F0 12):aq 12 (λ v=>∃h∈v 5,∃i∈v 5,v 9=I (O t) (I h i)/\v 10={h,i}/\di (v 7) (v
  10) (v 11) λ s=>∀b∈s,∀f∈b,∀c∈f,b=I h c->∀d∈s,∀g∈d,∀e∈g,d=I i e->(I c e)∈v a):=ap 5 (ap 5 (G ((cw t
  ).comp ![9,12,13]) (G (D ![10,12,13] kp) (gR 7 10 11 (aB 14 12 (aB 14 13 (D ![15,16,(kS (kS (kS a)
  )).castSucc.castSucc] aJ)))))))
private def ob(t:N)(a:F0 12):aq 12 (λ v=>∃b∈v 5,v 9=I (O t) b/\v 10={b}/\di (v 7) (v 10) (v 11) λ s
  =>∀p∈s,∀u∈p,∀x∈u,p=I b x->x∈v a):=ap 5 (G ((fU t).comp ![9,12]) (G (D ![10,12] tv) (gR 7 10 11 (aB
  13 12 (dM 14 (kS (kS (kS a))))))))
private def s3:aq 12 (λ v=>∃f∈v 8,∃a∈f,∃g∈a,∃b∈f,∃e∈b,f=I g e/\∃c∈e,∃V'∈c,∃d∈e,∃h∈d,e=I V' h/\v 9=I
 (O 5) g/\v 10=V'/\di (v 7) (v 10) (v 11) λ s=>s∉h):=eE 8 (G ((fU 5).comp ![9,12]) (G (dE 10 13) (gR
 7 10 11 ((dM 15 14).neg))))
private def sc:aq 12 (λ v=>∃i∈v 9,∃t∈i,∃j∈v 9,∃m∈j,v 9=t.pair m/\t=O 6/\(∀l∈m,∃g∈v 8,∃a∈g,∃b∈a,∃c∈g,
 ∃f∈c,g=I b f/\∃d∈f,∃V'∈d,∃e∈f,∃h∈e,f=I V' h/\b=l/\V'⊆v 10)/\(∀k∈v 10,∃l∈m,∃g∈v 8,∃a∈g,∃b∈a,∃c∈g,∃f∈
 c,g=I b f/\∃d∈f,∃V'∈d,∃e∈f,∃h∈e,f=I V' h/\b=l/\k∈V')/\di (v 7) (v 10) (v 11) λ s=>∀l∈m,∀g∈v 8,∀a∈g,
 ∀b∈a,∀c∈g,∀f∈c,g=I b f->∀d∈f,∀V'∈d,∀e∈f,∀h∈e,f=I V' h->b=l->∀o∈v 7,o=bP s V'->o∈h):=bh 9 (((dt 6
 ).comp ![12]).conj ((aw 13 (eE 8 ((dE 15 14).conj (D ![16,10] dq)))).conj ((aw 10 (ap 13 (eE 8 ((dE
 16 15).conj (dM 14 17))))).conj (gR 7 10 11 (aw 13 (oT 8 ((dE 16 15).imp (aw 7 ((D ![19,14,17] ff
 ).imp (dM 19 18))))))))))
private def sd:aq 12 (λ v=>∃i∈v 9,∃t∈i,∃j∈v 9,∃m∈j,v 9=t.pair m/\t=O 7/\(∀l∈m,∃g∈v 8,∃a∈g,∃b∈a,∃c∈g,
 ∃f∈c,g=I b f/\∃d∈f,∃V'∈d,∃e∈f,∃h∈e,f=I V' h/\b=l/\V'⊆v 10)/\(∀k∈v 10,∃l∈m,∃g∈v 8,∃a∈g,∃b∈a,∃c∈g,∃f∈
 c,g=I b f/\∃d∈f,∃V'∈d,∃e∈f,∃h∈e,f=I V' h/\b=l/\k∈V')/\di (v 7) (v 10) (v 11) λ s=>∃l∈m,∃g∈v 8,∃a∈g,
 ∃b∈a,∃c∈g,∃f∈c,g=I b f/\∃d∈f,∃V'∈d,∃e∈f,∃h∈e,f=I V' h/\b=l/\∃o∈v 7,o=bP s V'/\o∈h):=bh 9 (G ((dt 7
 ).comp ![12]) (G (aw 13 (eE 8 (G (dE 15 14) (D ![16,10] dq)))) (G (aw 10 (ap 13 (eE 8 (G (dE 16 15)
 (dM 14 17))))) (gR 7 10 11 (ap 13 (eE 8 (G (dE 16 15) (ap 7 (G (D ![19,14,17] ff) (dM 19 18))))))))
 ))
private def tx:aq 12 (λ v=>∃f∈v 5,∃g∈v 8,∃a∈g,∃i∈a,∃b∈g,∃e∈b,g=I i e/\∃c∈e,∃V'∈c,∃d∈e,∃j∈d,e=I V' j
  /\v 9=I (O 8) (I f i)/\v 10=V'\{f}/\di (v 7) (v 10) (v 11) λ s=>∃x∈v 0,∃h∈v 7,av h V'/\fZ V' f s x
  h/\h∈j):=ap 5 (eE 8 (G ((cw 8).comp ![9,12,13]) (G (D ![10,14,12] ng) (gR 7 10 11 (ap 0 (ap 7 (G (
  D ![18,14] cM) (G (D ![14,12,16,17,18] jb) (dM 18 15)))))))))
private def s6:aq 12 (λ v=>∃f∈v 5,∃g∈v 8,∃a∈g,∃i∈a,∃b∈g,∃e∈b,g=I i e/\∃c∈e,∃V'∈c,∃d∈e,∃j∈d,e=I V' j
  /\v 9=I (O 9) (I f i)/\v 10=V'\{f}/\di (v 7) (v 10) (v 11) λ s=>∀x∈v 0,∀h∈v 7,av h V'->fZ V' f s x
  h->h∈j):=ap 5 (eE 8 (G ((cw 9).comp ![9,12,13]) (G (D ![10,14,12] ng) (gR 7 10 11 (aw 0 (aw 7 ((D
  ![18,14] cM).imp ((D ![14,12,16,17,18] jb).imp (dM 18 15)))))))))
private def jp(i:Bool):aq 9 (λ v=>fH i (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)):=by
 have j:aq 12 (λ v=>if i then(∃a∈v 5,∃k∈v 5,v 9=I (O 2) (I a k)/\v 10={a,k}/\di (v 7) (v 10) (v 11)
   λ s=>∀b∈s,∀g∈b,∀c∈g,b=I a c->∀d∈s,∀h∈d,∀e∈h,d=I k e->(I c e)∈v 2)\/(∃a∈v 5,v 9=I (O 3) a/\v 10={a
   }/\di (v 7) (v 10) (v 11) λ s=>∀p∈s,∀u∈p,∀x∈u,p=I a x->x∈v 3)\/(∃a∈v 5,v 9=I (O 4) a/\v 10={a}/\
   di (v 7) (v 10) (v 11) λ s=>∀p∈s,∀u∈p,∀x∈u,p=I a x->x∈v 4) else False):=by
  cases i
  . exact(aq.false_ 12).congr λ _=>by simp
  . exact((ni 2 2).disj ((ob 3 3).disj (ob 4 4))).congr λ _=>by simp
 have f:=dI 12 ((dM 10 6).conj
  (rc.disj ((ni 1 1).disj (j.disj (s3.disj (sc.disj (sd.disj (tx.disj s6))))))))
 exact aw 8 (bh 9 (bh 11 ((D ![0,1,2,3,4,5,6,7,8,10,12,13] f).congr λ _=>iR)))
private lemma ib(i j:N):({O i,O j}:Z)=aY {i,j}:=by ext k;simp[bs,uW]
private lemma kr(i:N):({O i}:Z)=aY {i}:=by ext k;simp[bs,uW]
private lemma jc(e:Set N)(i:N):aY e\{O i}=aY (e\{i}):=by
 ext k;simp only[mF,bs,m1,uF,s1]
 exact⟨λ⟨⟨m,c,a⟩,b⟩=>⟨m,⟨c,λ d=>b (a.trans (d▸rfl))⟩,a⟩,λ⟨m,⟨c,b⟩,a⟩=>⟨⟨m,c,a⟩,λ d=>b (ao (
  a.symm.trans d))⟩⟩
private lemma eR{fs:Bool}{U R S A B W:Z}(hW:fH fs U R S A B al (b6 al) (bj U) W):∀F V T:Z,I F (I V T
  )∈W->∃fv:Set N,IL fs F fv/\V=aY fv/\T=cn U R S A B fv F:=by
 have f:∀x y:Z,TG (· ∈·) y (I x y):=λ x y=> .tail (.single (by simp:y∈({x,y}:Z))) (by simp[I])
 have u:∀{fv:Set N} {F V T} {P:Z->Prop},V∈b6 al->V=aY fv->di (bj U) V T P->(∀s,av s V->(∀k∈V,aF s k∈
   U)->(P s↔SA U R S A B (λ m=>aF s (O m)) true F))->T=cn U R S A B fv F:=λ g v w bz=>by
  rw[(lW g).1 w];subst v
  ext s;simp only[cn,mS]
  exact aR λ hs=>let⟨l,K⟩:=ak.1 hs;bz s l K
 have L:∀{s V c F} (E:IL fs F c) (aW:av s V) (bI:∀k∈V,aF s k∈U) (hv:aY c⊆V),bP s (aY c)∈aE (aY c) U
   /\bP s (aY c)∈bj U/\(SA U R S A B (λ m=>aF (bP s (aY c)) (O m)) true F↔SA U R S A B (λ m=>aF s (O
   m)) true F):=λ E aW bI hv=>
  let hr:=ak.2 ⟨bX aW hv,λ k hk=>(bQ aW hv hk).symm▸bI k (hv hk)⟩;
  ⟨hr,dg.2 ⟨_,bb (bm E),hr⟩,e9 E λ m C=>bQ aW hv (bs.2 ⟨m,C,rfl⟩)⟩
 have M:∀{c F} (E:IL fs F c) (i:N) (s x:Z),SA U R S A B (λ m=>aF (gG (aY c) (O i) s x) (O m)) true F
   ↔SA U R S A B (uP (λ m=>aF s (O m)) i x) true F:=λ E i s x=>e9 E λ m C=>by
    dsimp only[gG];rw[ah _ (bs.2 ⟨m,C,rfl⟩)]
    by_cases e:m=i;· subst e;simp
    . rw[i2 λ h=>e (ao h),uN e]
 have bO:∀{z V} (t:N),V∈b6 al->(∀a,TG (· ∈·) a ((O t).pair z)->∀V' T',I a (I V' T')∈W->∃c,IL fs a c
   /\V'=aY c/\T'=cn U R S A B c a)->(∀a∈z,∃c' V' T':Z,I c' (I V' T')∈W/\c'=a/\V'⊆V)->(∀k∈V,∃a∈z,∃c'
   V' T':Z,I c' (I V' T')∈W/\c'=a/\k∈V')->∃d:Z->Set N,(∀a∈z,IL fs a (d a)/\aY (d a)⊆V)/\(⋃a∈z,d a
   ).Finite/\V=aY (⋃a∈z,d a):=λ{z V} t g X p H=>by
    have bW:∀a∈z,∃c,IL fs a c/\aY c⊆V:=λ a b=>by
      have⟨_,V',T',Q,ec,cf⟩:=p a b;cases ec
      obtain⟨c,o,rfl,_⟩:=X a (.trans (.single b) (f _ z)) V' T' Q;exact⟨c,o,cf⟩
    let d (a:Z):Set N:= @dite _ (a∈z) (pD _) (λ h=>cH (bW a h)) λ _=>∅
    have q:∀a∈z,IL fs a (d a)/\aY (d a)⊆V:=λ a b=>by
      dsimp only[d];rw[d1 b];exact cS (bW a b)
    have v:V=aY (⋃a∈z,d a):=zE λ k=>⟨λ hk=>by
        obtain⟨m,rfl⟩:=aa.1 ((hC.1 g).1 hk);obtain⟨a,b,_,V',T',Q,ec,cg⟩:=H _ hk;cases ec
        obtain⟨c,o,rfl,_⟩:=X a (.trans (.single b) (f _ z)) V' T' Q
        have⟨m',aZ,em⟩:=bs.1 cg;cases ao em;exact bs.2 ⟨m,bU b (cq o (q a b).1▸aZ),rfl⟩,
       λ hk=>by
        obtain⟨m,C,rfl⟩:=bs.1 hk;have⟨a,b,aZ⟩:=u2.1 C;exact(q a b).2 (bs.2 ⟨m,aZ,rfl⟩)⟩
    have⟨_,s,hs⟩:=hC.1 g
    exact⟨d,q,(s.finite_toSet.image aT).subset λ m C=>⟨O m,(hs _).1 (v.symm▸bs.2 ⟨m,C,rfl⟩),ae m⟩,v⟩
 intro F;induction F using mW.transGen.induction with
 |h F X=>
  intro V T b1;obtain⟨_,_,e1,ch⟩:=aN.1 (hW _ b1);obtain⟨rfl,rfl⟩:=pI.1 e1
  have⟨_,_,e2,g,ci⟩:=aN.1 ch;obtain⟨rfl,rfl⟩:=pI.1 e2
  obtain⟨ki,r,kj,am,rfl,rfl,w⟩|⟨ki,r,kj,am,rfl,rfl,w⟩|b2|ca|a1|a2|⟨ki,r,hq⟩|⟨ki,r,hq⟩:=ci
  . obtain⟨i,rfl⟩:=aa.1 r;obtain⟨j,rfl⟩:=aa.1 am
    exact⟨_, .eq i j,ib i j,u g (ib i j) w λ _ l _=>(ad l (by simp)).trans ((ad l (by simp)).trans (
     by change _↔SA _ _ _ _ _ _ true (i7 i j);simp[gq]))⟩
  . obtain⟨i,rfl⟩:=aa.1 r;obtain⟨j,rfl⟩:=aa.1 am
    exact⟨_, .relR i j,ib i j,u g (ib i j) w λ _ l _=>(ad l (by simp)).trans ((ad l (by simp)).trans
     (by change _↔SA _ _ _ _ _ _ true (i3 i j);simp[eW]))⟩
  . cases fs;· simp at b2
    rcases i1 rfl▸b2 with ⟨ki,r,kj,am,rfl,rfl,w⟩|⟨ki,r,rfl,rfl,w⟩|⟨ki,r,rfl,rfl,w⟩<;>rcases aa.1 r
     with ⟨i,rfl⟩
    . obtain⟨j,rfl⟩:=aa.1 am
      exact⟨_, .relS rfl i j,ib i j,u g (ib i j) w λ _ l _=>(ad l (by simp)).trans ((ad l (by simp)
       ).trans (by change _↔SA _ _ _ _ _ _ true (i4 i j);simp[hH]))⟩
    . exact⟨_, .predA rfl i,kr i,u g (kr i) w λ _ l _=>(ad l (by simp)).trans (by
      change _↔SA _ _ _ _ _ _ true (i5 i);simp[gP])⟩
    . exact⟨_, .predB rfl i,kr i,u g (kr i) w λ _ l _=>(ad l (by simp)).trans (by
      change _↔SA _ _ _ _ _ _ true (i6 i);simp[gQ])⟩
  . obtain⟨a,_,_,J,rfl,rfl,w⟩:=bg.1 ca
    obtain⟨c,E,rfl,rfl⟩:=X a (f _ _) _ _ J
    exact⟨c,E.neg,rfl,u g rfl w λ s l K=>by
      change _↔SA _ _ _ _ _ _ true (i8 a);simp only[cn,mS,ak,fx,bT,fh E]
      exact⟨λ hn h=>hn ⟨⟨l,K⟩,h⟩,λ hn h=>hn h.2⟩⟩
  . obtain⟨_,z,rfl,rfl,p,H,w⟩:=aN.1 a1
    have⟨d,q,au,v⟩:=bO 6 g X (λ a b=>bg.1 (p a b)) (λ k hk=>let⟨a,b,e⟩:=H k hk;⟨a,b,bg.1 e⟩)
    refine⟨_, .conj (λ a b=>(q a b).1) au,v,u g v w λ s l K=> ?_⟩
    change _↔SA _ _ _ _ _ _ true (i9 z);rw[eD]
    refine f2 λ a b=>lX.trans ⟨λ ha=>by
        have⟨_,_,_,Q,ec,a3⟩:=bg.1 (p a b);cases ec
        obtain⟨_,o,rfl,rfl⟩:=X a (.trans (.single b) (f _ z)) _ _ Q;have⟨_,bd,hc⟩:=L o l K a3
        exact hc.1 (mS.1 (ha a _ _ Q rfl _ bd rfl)).2,
       λ hs _ _ _ Q ec _ _ es=>by
        cases ec;cases es;obtain⟨_,o,rfl,rfl⟩:=X a (.trans (.single b) (f _ z)) _ _ Q
        have⟨hr,_,hc⟩:=L o l K (cq o (q a b).1▸(q a b).2);exact mS.2 ⟨hr,hc.2 hs⟩⟩
  . obtain⟨_,z,rfl,rfl,p,H,w⟩:=aN.1 a2
    have⟨d,q,au,v⟩:=bO 7 g X (λ a b=>bg.1 (p a b)) (λ k hk=>let⟨a,b,e⟩:=H k hk;⟨a,b,bg.1 e⟩)
    refine⟨_, .disj (λ a b=>(q a b).1) au,v,u g v w λ s l K=> ?_⟩
    change _↔SA _ _ _ _ _ _ true (iD z);rw[dL]
    refine xC λ a=>aR λ b=>bg.trans ⟨λ⟨_,_,_,Q,ec,_,_,es,C⟩=>by
        cases ec;cases es;obtain⟨_,o,rfl,rfl⟩:=X a (.trans (.single b) (f _ z)) _ _ Q
        exact(L o l K (cq o (q a b).1▸(q a b).2)).2.2.1 (mS.1 C).2,
       λ hs=>by
        have⟨_,_,_,Q,ec,a3⟩:=bg.1 (p a b);cases ec
        obtain⟨_,o,rfl,rfl⟩:=X a (.trans (.single b) (f _ z)) _ _ Q;have⟨hr,bd,hc⟩:=L o l K a3
        exact⟨a,_,_,Q,rfl,_,bd,rfl,mS.2 ⟨hr,hc.2 hs⟩⟩⟩
  . obtain⟨i,rfl⟩:=aa.1 r
    obtain⟨a,_,_,J,rfl,rfl,w⟩:=bg.1 hq;obtain⟨c,E,rfl,rfl⟩:=X a (.trans (f _ _) (f _ _)) _ _ J
    refine⟨_,E.ex i,jc c i,u g (jc c i) w λ s l K=> ?_⟩;change _↔SA _ _ _ _ _ _ true (iX i a);rw[fy]
    exact xC λ x=>aR λ hx=>⟨λ⟨_,_,bk,he,C⟩=>(M E i s x).1 (mS.1 (show gG _ _ s x∈cn U R S A B c a
     from (dY l bk).1 he▸C)).2,λ hs=>let C:=iH (ak.2 ⟨l,K⟩) hx
        ⟨_,dg.2 ⟨_,bb (bm E),C⟩,(ak.1 C).1,(dY l (ak.1 C).1).2 rfl,mS.2 ⟨C,(M E i s x).2 hs⟩⟩⟩
  . obtain⟨i,rfl⟩:=aa.1 r
    obtain⟨a,_,_,J,rfl,rfl,w⟩:=bg.1 hq;obtain⟨c,E,rfl,rfl⟩:=X a (.trans (f _ _) (f _ _)) _ _ J
    refine⟨_,E.all i,jc c i,u g (jc c i) w λ s l K=> ?_⟩
    change _↔SA _ _ _ _ _ _ true (iA i a);rw[d9]
    exact f2 λ x hx=>⟨λ ha=>let C:=iH (ak.2 ⟨l,K⟩) hx
        (M E i s x).1 (mS.1 (ha _ (dg.2 ⟨_,bb (bm E),C⟩) (ak.1 C).1 ((dY l (ak.1 C).1).2 rfl))).2,
       λ hs _ _ bk he=>(dY l bk).1 he▸mS.2 ⟨iH (ak.2 ⟨l,K⟩) hx,(M E i s x).2 hs⟩⟩
private lemma nj{W:Bool}{U R S A B W₁ l X V T:Z}(b:W₁⊆l)(q:∀a V₁ f V₂ j:Z,I a (I V₁ f)∈W₁->(I a (I
  V₂ j))∈l->V₁=V₂/\f=j)(hl:kq W U R S A B al (b6 al) (bj U) W₁ X V T):kq W U R S A B al (b6 al) (bj
  U) l X V T:=by
 refine⟨hl.1,?_⟩;obtain c|c|c|c|c|c|⟨ki,hki,c⟩|⟨ki,hki,c⟩:=hl.2
 . exact oI c
 . exact oR (oI c)
 . exact oR (oR (oI c))
 . have⟨a,V',d,m,r⟩:=bg.1 c
   exact oR (oR (oR (oI (bg.2 ⟨a,V',d,b m,r⟩))))
 . obtain⟨_,y,rfl,rfl,t,z,g⟩:=aN.1 c
   refine oR (oR (oR (oR (oI (aN.2 ⟨_,y,rfl,rfl,λ a h=>by
     have⟨u,V',d,m,r⟩:=bg.1 (t a h);exact bg.2 ⟨u,V',d,b m,r⟩,
    λ k J=>by
     have⟨a,h,e⟩:=z k J;have⟨u,V',d,m,r⟩:=bg.1 e;exact⟨a,h,bg.2 ⟨u,V',d,b m,r⟩⟩,?_⟩)))))
   have o:∀s,(∀a∈y,∀i V' d,I i (I V' d)∈W₁->i=a->∀p∈bj U,p=bP s V'->p∈d)↔(∀a∈y,∀i V' d,I i (I V' d)∈
    l->i=a->∀p∈bj U,p=bP s V'->p∈d):=λ s=>f2 λ a h=>by
     have⟨v,V₁,f,x,H,_⟩:=bg.1 (t a h);subst v
     exact⟨λ K w V₂ j C L p E M=>by
       subst w;obtain⟨rfl,rfl⟩:=q a V₁ f V₂ j x C;exact K a V₁ f x rfl p E M,
      λ K u V' d m P p E M=>by subst u;exact K a V' d (b m) rfl p E M⟩
   simp only[lX] at g⊢
   exact⟨λ s F=>⟨(g.1 s F).1,(g.1 s F).2.1,(o s).1 (g.1 s F).2.2⟩,λ s x C Q=>g.2 s x C ((o s).2 Q)⟩
 . obtain⟨_,y,rfl,rfl,t,z,g⟩:=aN.1 c
   refine oR (oR (oR (oR (oR (oI (aN.2 ⟨_,y,rfl,rfl,λ a h=>by
     have⟨u,V',d,m,r⟩:=bg.1 (t a h);exact bg.2 ⟨u,V',d,b m,r⟩,
    λ k J=>by
     have⟨a,h,e⟩:=z k J;have⟨u,V',d,m,r⟩:=bg.1 e;exact⟨a,h,bg.2 ⟨u,V',d,b m,r⟩⟩,?_⟩))))))
   have o:∀s,(∃a∈y,∃i V' d,I i (I V' d)∈W₁/\i=a/\∃p∈bj U,p=bP s V'/\p∈d)↔(∃a∈y,∃i V' d,I i (I V' d)∈
    l/\i=a/\∃p∈bj U,p=bP s V'/\p∈d):=λ s=>xC λ a=>aR λ h=>by
     have⟨v,V₁,f,x,H,_⟩:=bg.1 (t a h);subst v
     exact⟨λ⟨u,V',d,m,P,r⟩=>by
      subst u;exact⟨a,V',d,b m,rfl,r⟩,
      λ⟨w,V₂,j,C,L,r⟩=>by
       subst w;obtain⟨rfl,rfl⟩:=q a V₁ f V₂ j x C;exact⟨a,V₁,f,x,rfl,r⟩⟩
   simp only[bg] at g⊢
   exact⟨λ s F=>⟨(g.1 s F).1,(g.1 s F).2.1,(o s).1 (g.1 s F).2.2⟩,λ s x C Q=>g.2 s x C ((o s).2 Q)⟩
 . have⟨a,V',d,m,r⟩:=bg.1 c
   exact oR (oR (oR (oR (oR (oR (oI ⟨ki,hki,bg.2 ⟨a,V',d,b m,r⟩⟩))))))
 . have⟨a,V',d,m,r⟩:=bg.1 c
   exact oR (oR (oR (oR (oR (oR (oR ⟨ki,hki,bg.2 ⟨a,V',d,b m,r⟩⟩))))))
private lemma mf{j:Bool}{U R S A B b d:Z}{e:Set N}(a:fH j U R S A B al (b6 al) (bj U) b)(k:IL j d e)
 (t:kq j U R S A B al (b6 al) (bj U) (iT (d.pair (I (aY e) (cn U R S A B e d))) b) d (aY e) (cn U R
 S A B e d)):fH j U R S A B al (b6 al) (bj U) (iT (d.pair (I (aY e) (cn U R S A B e d))) b):=by
 intro q u;obtain rfl|hq₀:=mI.1 u
 . exact aN.2 ⟨d,_,rfl,aN.2 ⟨_,_,rfl,t⟩⟩
 . obtain⟨l,z,rfl,m⟩:=aN.1 (a q hq₀)
   obtain⟨V',v,rfl,o⟩:=aN.1 m
   refine aN.2 ⟨l,_,rfl,aN.2 ⟨V',v,rfl,nj (λ _ w=>mI.2 (oR w)) (λ s V₁ g V₂ h x y=> ?_) o⟩⟩
   obtain⟨p,c,rfl,rfl⟩:=eR a s V₁ g x;obtain he|h2':=mI.1 y
   . obtain⟨rfl,i⟩:=pI.1 he
     obtain⟨rfl,rfl⟩:=pI.1 i;cases cq c k;exact⟨rfl,rfl⟩
   . obtain⟨r,f,rfl,rfl⟩:=eR a s V₂ h h2'
     cases cq c f;exact⟨rfl,rfl⟩
private lemma pO{p:Bool}{U R S A B f:Z}(a:∀W∈f,fH p U R S A B al (b6 al) (bj U) W):fH p U R S A B al
  (b6 al) (bj U) (zU f):=by
 intro q s;have⟨W,c,j⟩:=mU.1 s;obtain⟨t,y,rfl,k⟩:=aN.1 (a W c q j);obtain⟨V,T,rfl,u⟩:=aN.1 k
 refine aN.2 ⟨t,_,rfl,aN.2 ⟨V,T,rfl,nj (λ _ v=>mU.2 ⟨W,c,v⟩) (λ r V₁ g V₂ h w x=> ?_) u⟩⟩
 have⟨i,b,l⟩:=mU.1 x;obtain⟨m,d,rfl,rfl⟩:=eR (a W c) r V₁ g w
 obtain⟨o,e,rfl,rfl⟩:=eR (a i b) r V₂ h l;cases cq d e;exact⟨rfl,rfl⟩
private def tN:=dI 3 (dy 0 1 (dy 0 2 (dE 3 4)))
private def rv:=dI 4 (dy 0 1 (dy 0 2 (D ![4,5,3] aJ)))
private def sf:=dI 3 (dy 0 1 (dM 3 2))
private def s7:=dI 2 ((dM 0 1).neg)
private def s8:=dI 6 (dX 1 (dX 2 (G (D ![7,3] cM) (G (D ![3,4,0,6,7] jb) (dM 7 5)))))
private def sg:=dI 6 (dA 1 (dA 2 ((D ![7,3] cM).imp ((D ![3,4,0,6,7] jb).imp (dM 7 5)))))
private lemma jT{M U R S A B φ:Z}{fs:Bool}{fv:Set N}(h:KP M)(hU:U∈M)(hR:R∈M)(hS:S∈M)(hA:A∈M)(hB:B∈M)
  (w:φ∈M)(dr:IL fs φ fv):∃W∈M,fH fs U R S A B al (b6 al) (bj U) W/\φ.pair (I (aY fv) (cn U R S A B
  fv φ))∈W:=by
 have du:=a7 h;have bv:=gO h du;have cd:=ia h hU;let Ok:=fH fs U R S A B al (b6 al) (bj U)
 let o:=cn U R S A B;have b1:Ok ∅:=λ _ hq=>(nE _ hq).elim
 have cu:∀{x y:Z},TG (· ∈·) x y->x≠y:=λ dz e=>by
  have:∀z:Z,Acc (TG (· ∈·)) z->¬TG (· ∈·) z z:=λ z hz=>aO hz λ _ _ ih h'=>ih _ h' h'
  exact this _ (IsWellFounded.wf.transGen.apply _) (e▸dz)
 have af:∀{r ψ:Z} {g:Set N} {P:Z->Prop},r∈M->ψ∈M->IL fs ψ g->Ok r->(aE (aY g) U).sep P∈M->o g ψ=(aE
   (aY g) U).sep P->(di (bj U) (aY g) (o g ψ) P->kq fs U R S A B al (b6 al) (bj U) (iT (ψ.pair (I (
   aY g) (o g ψ))) r) ψ (aY g) (o g ψ))->∃W∈M,Ok W/\ψ.pair (I (aY g) (o g ψ))∈W:=λ{r ψ g P} C a3 hψ
   hok hPM hTe hmk=>by
   have l:=bb (bm hψ);have dC:o g ψ∈M:=by rw[hTe];exact hPM
   exact⟨_,b9 h (ba h a3 (ba h (bG h _ bv _ l) dC)) C,mf hok hψ (hmk ((lW l).2 hTe)),mI.2 (oI rfl)⟩
 have b2:∀(u ψ:Z) (t:N) (a:Z->Set N) (V:∀b∈u,IL fs b (a b)) (T:(⋃c∈u,a c).Finite) (cg:IL fs ψ (⋃c∈u,
  a c)) (ca:ψ=(O t).pair u) (a3:ψ∈M) (ih:∀b∈u,b∈M->∃W∈M,Ok W/\b.pair ((aY (a b)).pair (o (a b) b))∈W
  ) (P:Z->Z->Prop) (hP:aq 4 (λ v=>P (v 2) (v 0)|>λ _=>False)->True) (c3:∀r∈M,(aE (aY (⋃c∈u,a c)) U
  ).sep (P r)∈M) (ch:∀s (p:av s (aY (⋃c∈u,a c))) (X:∀k∈aY (⋃c∈u,a c),aF s k∈U) (W':Z),(∀b∈u,b.pair (
  (aY (a b)).pair (o (a b) b))∈W')->(∀b∈u,∀V' F,I b (I V' F)∈W'->V'=aY (a b)/\F=o (a b) b)->(SA U R
  S A B (λ m=>aF s (O m)) true ψ↔P W' s)) (ci:∀W₁,(∀b∈u,∃q∈W₁,∃H∈q,∃c'∈H,∃J∈q,∃vt∈J,q=I c' vt/\∃K∈vt
  ,∃V'∈K,∃L∈vt,∃F∈L,vt=I V' F/\c'=b/\V'⊆aY (⋃c∈u,a c))->(∀k∈aY (⋃c∈u,a c),∃b∈u,∃q∈W₁,∃H∈q,∃c'∈H,∃J∈q
  ,∃vt∈J,q=I c' vt/\∃K∈vt,∃V'∈K,∃L∈vt,∃F∈L,vt=I V' F/\c'=b/\k∈V')->di (bj U) (aY (⋃c∈u,a c)) (o (⋃c∈
  u,a c) ψ) (P W₁)->kq fs U R S A B al (b6 al) (bj U) W₁ ψ (aY (⋃c∈u,a c)) (o (⋃c∈u,a c) ψ)),∃W∈M,Ok
  W/\ψ.pair ((aY (⋃c∈u,a c)).pair (o (⋃c∈u,a c) ψ))∈W:=by
  intro u ψ t a V T cg ca a3 ih P _ c3 ch ci;have aW:=(bF h (ca▸a3)).2
  have p8:∀k:F0 8,![U,R,S,A,B,al,b6 al,bj U] k∈M:=λ k=>by fin_cases k<;>assumption
  rcases k8 h (((jp fs).comp ![2,3,4,5,6,7,8,9,1]).conj (eE (Q:=λ v c' _ _=>c'=v 0) 1 (dE 10 0))) _
   p8 aW (λ _ _ _ _=>iR) (λ b d=>let⟨W,dF,hW,hm⟩:=ih b d (bG h u aW b d)
    ⟨W,dF,hW,bg.2 ⟨b,_,_,hm,rfl⟩⟩) with ⟨Bf,c4,c5⟩
  let r:=zU (Bf.sep Ok)
  have f:r∈M:=c9 h (bD h
   ((jp fs).comp ![1,2,3,4,5,6,7,8,0]) _ p8 c4 λ _ _=>iR)
  have C:Ok r:=pO λ _ hw=>(mS.1 hw).2
  have E:∀b∈u,b.pair ((aY (a b)).pair (o (a b) b))∈r:=λ b d=>by
   have⟨W,dG,hW,he⟩:=c5 b d;have⟨_,V',F,hm,ec⟩:=bg.1 he;cases ec
   obtain⟨_,cB,rfl,rfl⟩:=eR hW b V' F hm;cases cq cB (V b d);exact mU.2 ⟨W,mS.2 ⟨dG,hW⟩,hm⟩
  have bI:∀b∈u,∀V' F,I b (I V' F)∈r->V'=aY (a b)/\F=o (a b) b:=λ b d V' F hm=>by
   obtain⟨_,cB,rfl,rfl⟩:=eR C b V' F hm;cases cq cB (V b d);exact⟨rfl,rfl⟩
  have c6:∀W',(∀b∈u,b.pair ((aY (a b)).pair (o (a b) b))∈W')->(∀b∈u,∀V' F,I b (I V' F)∈W'->V'=aY (a
   b)/\F=o (a b) b)->o (⋃c∈u,a c) ψ=(aE (aY (⋃c∈u,a c)) U).sep (P W'):=λ W' h1 h2=>zE λ s=>by
    simp only[o,cn,mS,ak];exact aR λ⟨p,X⟩=>ch s p X W' h1 h2
  have l:=bb T;let W₁:=iT (ψ.pair ((aY (⋃c∈u,a c)).pair (o (⋃c∈u,a c) ψ))) r
  refine⟨W₁,b9 h (ba h a3 (ba h (bG h _ bv _ l) ((c6 r E bI).symm▸c3 r f))) f,mf C cg (ci W₁ (λ b d
   =>bg.2 ⟨b,_,_,mI.2 (oR (E b d)),rfl,λ _ hk=>let⟨m,hm,em⟩:=bs.1 hk
      em▸bs.2 ⟨m,bU d hm,rfl⟩⟩)
    (λ _ hk=>by
     obtain⟨m,hm,rfl⟩:=bs.1 hk;have⟨b,d,dc⟩:=u2.1 hm
     exact⟨b,d,bg.2 ⟨b,_,_,mI.2 (oR (E b d)),rfl,bs.2 ⟨m,dc,rfl⟩⟩⟩)
    ((lW l).2 (c6 W₁ (λ b d=>mI.2 (oR (E b d))) λ b d V' F hm=>(mI.1 hm).elim (λ he=>(cu (TG.tail (
     TG.tail (.single d) (by simp:u∈({O t,u}:Z))) (ca▸by simp[I])) (pI.1 he).1).elim) (bI b d V' F))
     )),
   mI.2 (oI rfl)⟩
 have cr:∀{u:Z} {a:Z->Set N} (V:∀b∈u,IL fs b (a b)) {s b} (d:b∈u) (p:av s (aY (⋃c∈u,a c))) (X:∀k∈aY
   (⋃c∈u,a c),aF s k∈U),let rs:=bP s (aY (a b))
   rs∈aE (aY (a b)) U/\rs∈bj U/\
   (SA U R S A B (λ m=>aF rs (O m)) true b↔SA U R S A B (λ m=>aF s (O m)) true b):=
  λ{u a} V {s b} d p X=>by
   have sv:aY (a b)⊆aY (⋃c∈u,a c):=λ _ hk=>
    let⟨m,hm,e⟩:=bs.1 hk;e▸bs.2 ⟨m,u2.2 ⟨_,d,hm⟩,rfl⟩
   have bV:=ak.2 ⟨bX p sv,λ k hk=>(bQ p sv hk).symm▸X k (sv hk)⟩
   exact⟨bV,dg.2 ⟨_,bb (bm (V _ d)),bV⟩,e9 (V _ d) λ m hm=>bQ p sv (bs.2 ⟨m,hm,rfl⟩)⟩
 have bM:∀{b g} (d:IL fs b g) (i:N) (s x:Z),SA U R S A B (λ m=>aF (gG (aY g) (O i) s x) (O m)) true
   b↔SA U R S A B (uP (λ m=>aF s (O m)) i x) true b:=λ d i s x=>e9 d λ m hm=>by
   dsimp only[gG];rw[ah _ (bs.2 ⟨m,hm,rfl⟩)]
   by_cases e:m=i;· subst e;simp
   . rw[i2 (λ h'=>e (ao h')),uN e]
 induction dr with
 |eq i j=>
  have l:=bb (bm (IsLInfFormula.eq (fullSig:=fs) i j))
  exact af (bL h) w (.eq i j) b1 (bD h tN ![O i,O j] (fC (bc h i) (fC (bc h j) e0)) (cR h l hU) λ _
   _=>iR) (by
     ext s;simp only[o,cn,mS,ak,gq,ite_true]
     exact aR λ⟨p,_⟩=>((ad p (bs.2 ⟨i,by simp,rfl⟩)).trans (ad p (bs.2 ⟨j,by simp,rfl⟩))).symm)
   λ te=>⟨l,oI ⟨_,aa.2 ⟨i,rfl⟩,_,aa.2 ⟨j,rfl⟩,rfl,(ib i j).symm,te⟩⟩
 |relR i j=>
  have l:=bb (bm (IsLInfFormula.relR (fullSig:=fs) i j))
  exact af (bL h) w (.relR i j) b1 (bD h rv ![O i,O j,R] (fC (bc h i) (fC (bc h j) (fC hR e0))) (cR
   h l hU) λ _ _=>iR) (by
     ext s;simp only[o,cn,mS,ak,eW,ite_true]
     exact aR λ⟨p,_⟩=>((ad p (bs.2 ⟨i,by simp,rfl⟩)).trans (ad p (bs.2 ⟨j,by simp,rfl⟩))).symm)
   λ te=>⟨l,oR (oI ⟨_,aa.2 ⟨i,rfl⟩,_,aa.2 ⟨j,rfl⟩,rfl,(ib i j).symm,te⟩)⟩
 |relS ax i j=>
  have l:=bb (bm (IsLInfFormula.relS ax i j))
  exact af (bL h) w (.relS ax i j) b1 (bD h rv ![O i,O j,S] (fC (bc h i) (fC (bc h j) (fC hS e0))) (
   cR h l hU) λ _ _=>iR) (by
     ext s;simp only[o,cn,mS,ak,hH,ite_true]
     exact aR λ⟨p,_⟩=>((ad p (bs.2 ⟨i,by simp,rfl⟩)).trans (ad p (bs.2 ⟨j,by simp,rfl⟩))).symm)
   λ te=>⟨l,oR (oR (oI (by
    rw[i1 ax];exact oI ⟨_,aa.2 ⟨i,rfl⟩,_,aa.2 ⟨j,rfl⟩,rfl,(ib i j).symm,te⟩)))⟩
 |predA ax i=>
  have l:=bb (bm (IsLInfFormula.predA ax i))
  exact af (bL h) w (.predA ax i) b1 (bD h sf ![O i,A] (fC (bc h i) (fC hA e0)) (cR h l hU) λ _ _=>
   iR) (by
     ext s;simp only[o,cn,mS,ak,gP,ite_true]
     exact aR λ⟨p,_⟩=>(ad p (bs.2 ⟨i,by simp,rfl⟩)).symm)
   λ te=>⟨l,oR (oR (oI (by rw[i1 ax];exact oR (oI
    ⟨_,aa.2 ⟨i,rfl⟩,rfl,(kr i).symm,te⟩))))⟩
 |predB ax i=>
  have l:=bb (bm (IsLInfFormula.predB ax i))
  exact af (bL h) w (.predB ax i) b1 (bD h sf ![O i,B] (fC (bc h i) (fC hB e0)) (cR h l hU) λ _ _=>
   iR) (by
     ext s;simp only[o,cn,mS,ak,gQ,ite_true]
     exact aR λ⟨p,_⟩=>(ad p (bs.2 ⟨i,by simp,rfl⟩)).symm)
   λ te=>⟨l,oR (oR (oI (by rw[i1 ax];exact oR (oR
    ⟨_,aa.2 ⟨i,rfl⟩,rfl,(kr i).symm,te⟩))))⟩
 | @neg b g d ih=>
  have⟨r,f,C,E⟩:=ih (bF h w).2;have l:=bb (bm d)
  exact af f w d.neg C (bD h s7 ![o g b] (fC (bF h (bF h (bG h _ f _ E)).2).2 e0) (cR h l hU) (Q:=
   λ s=>s∉o g b) λ _ _=>iR) (by
     ext s;simp only[o,cn,mS,fx,bT,fh d]
     exact⟨λ⟨hs,hn⟩=>⟨hs,λ h'=>hn h'.2⟩,λ⟨hs,hn⟩=>⟨hs,λ h'=>hn ⟨hs,h'⟩⟩⟩)
   λ te=>⟨l,oR (oR (oR (oI (bg.2 ⟨b,_,_,mI.2 (oR E),rfl,rfl,te⟩))))⟩
 | @conj u a V T ih=>
  have aW:=(bF h w).2;have l:=bb T
  exact b2 u (i9 u) 6 a V T (.conj V T) rfl w ih (λ W' s=>∀b∈u,∀q'∈W',∀H∈q',∀c'∈H,∀J∈q',∀vt∈J,q'=I
   c' vt->∀K∈vt,∀V'∈K,∀L∈vt,∀F∈L,vt=I V' F->c'=b->∀s'∈bj U,s'=bP s V'->s'∈F) (λ _=>trivial) (λ r f=>
   bD h (aw (Q:=λ v b=>∀q'∈v 2,∀H∈q',∀c'∈H,∀J∈q',∀vt∈J,q'=I c' vt->∀K∈vt,∀V'∈K,∀L∈vt,∀F∈L,vt=I V' F
   ->c'=b->∀s'∈v 3,s'=bP (v 0) V'->s'∈F) 1 (oT (Q:=λ v c' V' F=>c'=v 4->∀s'∈v 3,s'=bP (v 0) V'->s'∈F
   ) 2 ((dE 5 4).imp (aw 3 ((D ![8,0,6] ff).imp (dM 8 7)))))) ![u,r,bj U] (fC aW (fC f (fC cd e0)))
   (cR h l hU) λ _ _=>iR) (λ s p X W' h1 h2=>by
    rw[eD];refine f2 λ b d=> ?_;rw[lX];have⟨bV,cF,cb⟩:=cr V d p X
    exact⟨λ hs _ V' F hm e _ _ es=>by
      cases e;cases es;obtain⟨rfl,rfl⟩:=h2 b d V' F hm;exact mS.2 ⟨bV,cb.2 hs⟩,
     λ ha=>cb.1 (mS.1 (ha b _ _ (h1 b d) rfl _ cF rfl)).2⟩)
   λ _ a1 a2 te=>⟨l,oR (oR (oR (oR (oI (aN.2 ⟨_,u,rfl,rfl,a1,a2,te⟩)))))⟩
 | @disj u a V T ih=>
  have aW:=(bF h w).2;have l:=bb T
  exact b2 u (iD u) 7 a V T (.disj V T) rfl w ih (λ W' s=>∃b∈u,∃q'∈W',∃H∈q',∃c'∈H,∃J∈q',∃vt∈J,q'=I
   c' vt/\∃K∈vt,∃V'∈K,∃L∈vt,∃F∈L,vt=I V' F/\c'=b/\∃s'∈bj U,s'=bP s V'/\s'∈F) (λ _=>trivial) (λ r f=>
   bD h (ap (Q:=λ v b=>∃q'∈v 2,∃H∈q',∃c'∈H,∃J∈q',∃vt∈J,q'=I c' vt/\∃K∈vt,∃V'∈K,∃L∈vt,∃F∈L,vt=I V' F
   /\c'=b/\∃s'∈v 3,s'=bP (v 0) V'/\s'∈F) 1 (eE (Q:=λ v c' V' F=>c'=v 4/\∃s'∈v 3,s'=bP (v 0) V'/\s'∈F
   ) 2 ((dE 5 4).conj (ap 3 ((D ![8,0,6] ff).conj (dM 8 7)))))) ![u,r,bj U] (fC aW (fC f (fC cd e0))
   ) (cR h l hU) λ _ _=>iR) (λ s p X W' h1 h2=>by
    rw[dL];refine xC λ b=>aR λ d=> ?_;rw[bg];have⟨bV,cF,cb⟩:=cr V d p X
    exact⟨λ hs=>⟨b,_,_,h1 b d,rfl,_,cF,rfl,mS.2 ⟨bV,cb.2 hs⟩⟩,λ⟨_,V',F,hm,e,_,_,es,hT⟩=>by
      cases e;cases es;obtain⟨rfl,rfl⟩:=h2 b d V' F hm;exact cb.1 (mS.1 hT).2⟩)
   λ _ a1 a2 te=>⟨l,oR (oR (oR (oR (oR (oI (aN.2 ⟨_,u,rfl,rfl,a1,a2,te⟩))))))⟩
 | @ex i b g d ih=>
  have⟨r,f,C,E⟩:=ih (bF h (bF h w).2).2;have bd:=bb (bm d);have l:=bb (bm (d.ex i))
  have cP:=(bF h (bF h (bG h _ f _ E)).2).2;have c0:(aE (aY (g\{i})) U).sep (λ s=>∃x∈U,∃s'∈bj U,av
    s' (aY g)/\fZ (aY g) (O i) s x s'/\s'∈o g b)∈M:=bD h s8 ![U,bj U,aY g,O i,o g b]
    (fC hU (fC cd (fC (bG h _ bv _ bd) (fC (bc h i) (fC cP e0)))))
    (cR h l hU) λ _ _=>iR
  exact af f w (d.ex i) C c0 (by
     ext s;simp only[o,cn,<-jc g i,mS,ak,fy]
     exact aR λ⟨p,X⟩=>xC λ x=>aR λ hx=>⟨λ hs=>let hm':=iH (ak.2 ⟨p,X⟩) hx
        ⟨_,dg.2 ⟨_,bd,hm'⟩,(ak.1 hm').1,(dY p (ak.1 hm').1).2 rfl,ak.1 hm',(bM d i s x).2 hs⟩,
       λ⟨_,_,c2,he,hT⟩=>(bM d i s x).1 (((dY p c2).1 he▸hT).2)⟩)
   λ te=>⟨l,oR (oR (oR (oR (oR (oR (oI ⟨_,aa.2 ⟨i,rfl⟩,bg.2 ⟨b,_,_,mI.2 (oR E),rfl,(jc g i).symm,te⟩
    ⟩))))))⟩
 | @all i b g d ih=>
  have⟨r,f,C,E⟩:=ih (bF h (bF h w).2).2;have bd:=bb (bm d);have l:=bb (bm (d.all i))
  have cP:=(bF h (bF h (bG h _ f _ E)).2).2;have c0:(aE (aY (g\{i})) U).sep (λ s=>∀x∈U,∀s'∈bj U,av
    s' (aY g)->fZ (aY g) (O i) s x s'->s'∈o g b)∈M:=bD h sg ![U,bj U,aY g,O i,o g b]
    (fC hU (fC cd (fC (bG h _ bv _ bd) (fC (bc h i) (fC cP e0)))))
    (cR h l hU) λ _ _=>iR
  exact af f w (d.all i) C c0 (by
     ext s;simp only[o,cn,<-jc g i,mS,ak,d9]
     exact aR λ⟨p,X⟩=>f2 λ x hx=>⟨λ hs _ _ c2 he=>((dY p c2).1 he).symm▸⟨ak.1 (iH (ak.2 ⟨p,X⟩) hx),(
      bM d i s x).2 hs⟩,λ ha=>let hm':=iH (ak.2 ⟨p,X⟩) hx
        (bM d i s x).1 (ha _ (dg.2 ⟨_,bd,hm'⟩) (ak.1 hm').1 ((dY p (ak.1 hm').1).2 rfl)).2⟩)
   λ te=>⟨l,oR (oR (oR (oR (oR (oR (oR ⟨_,aa.2 ⟨i,rfl⟩,bg.2 ⟨b,_,_,mI.2 (oR E),rfl,(jc g i).symm,te⟩
    ⟩))))))⟩
private lemma jB{M U R S A B a:Z}{w:Bool}(h:KP M)(y:U∈M)(z:R∈M)(C:S∈M)(E:A∈M)(F:B∈M)(c:a∈M)(b:IS w a
  ):SA U R S A B (λ _=>∅) true a↔∃W∈M,fH w U R S A B al (b6 al) (bj U) W/\∃q∈W,∃d∈q,∃x∈d,∃e∈q,∃m∈e,q
  =I x m/\∃f∈m,∃V∈f,∃g∈m,∃T∈g,m=I V T/\x=a/\(∅:Z)∈T:=by
 have o:aY (∅:Set N)=∅:=by ext k;simp[bs]
 have p:(∅:Z)∈aE (aY (∅:Set N)) U:=by
   rw[o];exact ak.2 ⟨bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩,λ _ h=>fE (nE _ h)⟩
 have j:SA U R S A B (λ i=>aF ∅ (O i)) true a↔SA U R S A B (λ _=>∅) true a:=e9 b λ _ H=>fE H
 constructor
 . intro l
   have⟨W,r,s,t⟩:=jT h y z C E F c b;exact⟨W,r,s,bg.2 ⟨a,_,_,t,rfl,mS.2 ⟨p,j.2 l⟩⟩⟩
 . rintro⟨W,_,s,J⟩
   have⟨K,V,T,t,L,u⟩:=bg.1 J;subst K;obtain⟨P,v,rfl,rfl⟩:=eR s a V T t;cases cq v b
   exact j.1 (mS.1 u).2
private def dN{n:N}(a:F0 n->Z)(i:N):Z:=if hi:i<n then a ⟨i,hi⟩ else ∅
private def gr{n:N}(a:F0 n->Z):Z:=a9 (O n) λ k=>dN a (aT k)
private lemma mB{M U:Z}(h:KP M)(e:U∈M){n}{a:F0 n->Z}(f:∀i,a i∈U):gr a∈aE (O n) U/\gr a∈M:=by
 have b:gr a∈aE (O n) U:=ak.2
  ⟨ab _ _,λ k c=>by
   obtain⟨i,d,rfl⟩:=aG.1 c;dsimp only[gr];rw[ah _ c,ae];simp only[dN,d1 d];exact f ⟨i,d⟩⟩
 exact⟨b,bG h _ (b8 h e n) _ b⟩
private def jd(j:Y)(c e d f:Z)(n:N)(a b:F0 n->Z):Prop:=(∀i,a i∈c)/\(∀i,b i∈d)/\∀g∈cL j,∀h:Set N,IL
 false g h->(∀i∈h,i<n)->(SA c e ∅ ∅ ∅ (dN a) true g↔SA d f ∅ ∅ ∅ (dN b) true g)
private def tO:aq 10 (λ v=>fH false (v 2) (v 3) (v 6) (v 6) (v 6) (v 7) (v 8) (v 9) (v 1)/\∃q∈v 1,∃a
 ∈q,∃f∈a,∃b∈q,∃e∈b,q=I f e/\∃c∈e,∃V∈c,∃d∈e,∃T∈d,e=I V T/\f=v 0/\V⊆v 4/\∃g∈v 9,g=bP (v 5) V/\g∈T):=(G
 ((jp false).comp ![2,3,6,6,6,7,8,9,1]) (eE 1 (G (dE 10 0) (G (D ![11,4] dq) (ap 9 (G (D ![13,5,11]
 ff) (dM 13 12)))))))
private def tP:aq 15 (λ v=>∃h∈v 1,∃o∈h,∃i∈v 1,∃a∈i,v 1=I o a/\∃j∈a,∃W₁∈j,∃k∈a,∃b∈k,a=I W₁ b/\fH
 false (v 2) (v 3) (v 8) (v 8) (v 8) (v 9) (v 10) (v 11) W₁/\fH false (v 4) (v 5) (v 8) (v 8) (v 8)
 (v 9) (v 10) (v 12) b/\(∃q∈W₁,∃c∈q,∃l∈c,∃d∈q,∃g∈d,q=I l g/\∃e∈g,∃V∈e,∃f∈g,∃T∈f,g=I V T/\l=o/\V⊆v 6
 /\∃m∈v 11,m=bP (v 7) V/\m∈T)/\(∃q∈b,∃c∈q,∃l∈c,∃d∈q,∃g∈d,q=I l g/\∃e∈g,∃V∈e,∃f∈g,∃T∈f,g=I V T/\l=o/\
 V⊆v 6/\∃p∈v 12,av p (v 6)/\fZ (v 6) (v 14) (v 13) (v 0) p/\∃m∈v 12,m=bP p V/\m∉T)):=bh 1 (bh 16 ((G
 ((jp false).comp ![2,3,8,8,8,9,10,11,17]) ((G ((jp false).comp ![4,5,8,8,8,9,10,12,18]) ((G (eE 17
 (G (dE 19 15) (G (D ![20,6] dq) (ap 11 (G (D ![22,7,20] ff) (dM 22 21)))))) (eE 18 (G (dE 19 15) (G
 (D ![20,6] dq) (ap 12 (G (D ![22,6] cM) (G (D ![6,14,13,0,22] jb) (ap 12 ((D ![23,22,20] ff).conj (
 dM 23 21).neg)))))))))))))))
private def tQ:aq 10 (λ v=>∃z∈v 1,∃a∈z,∃b∈a,∃c∈z,∃k∈c,z=I b k/\b=v 0/\∃d∈k,∃W₁∈d,∃e∈k,∃f∈e,k=I W₁ f
 /\(fH false (v 2) (v 3) (v 6) (v 6) (v 6) (v 7) (v 8) (v 9) W₁/\∃q∈W₁,∃g∈q,∃m∈g,∃h∈q,∃l∈h,q=I m l/\
 ∃i∈l,∃V∈i,∃j∈l,∃T∈j,l=I V T/\m=v 0/\V⊆v 4/\∃o∈v 9,o=bP (v 5) V/\o∈T)):=ap 1 (bh 10 (G (dE 11 0) (bh
 12 (D ![0,13,2,3,4,5,6,7,8,9] tO))))
private lemma mg{α:Y}(m:KP (cL α)){f l h q:Z}(K:f∈cL α)(bM:l∈cL α)(C:h∈cL α)(bO:q∈cL α){n}{a b:F0 n
  ->Z}(ac:jd α f l h q n a b){x}(hx:x∈f):∃y∈h,jd α f l h q (n+1) (fK a x) (fK b y):=by
 let M:=cL α;by_contra dr
 have ha':∀i:F0 (n+1),(fK a x:F0 (n+1)->Z) i∈f:=fJ (by simpa using hx) (λ i=>by simpa using ac.1 i)
 have bV:∀y∈h,∃d∈M,∃u:Set N,IL false d u/\(∀i∈u,i<n+1)/\SA f l ∅ ∅ ∅ (dN (fK a x:F0 (n+1)->Z)) true
  d/\¬SA h q ∅ ∅ ∅ (dN (fK b y:F0 (n+1)->Z)) true d:=by
  intro y hy;have hb':∀i:F0 (n+1),(fK b y:F0 (n+1)->Z) i∈h:=fJ (by simpa using hy) (λ i=>by
    simpa using ac.2.1 i)
  have⟨φ,W,u,af,o,ci⟩:∃φ∈M,∃u,IL false φ u/\(∀i∈u,i<n+1)/\¬(SA f l ∅ ∅ ∅ (dN (fK a x:F0 (n+1)->Z))
   true φ↔SA h q ∅ ∅ ∅ (dN (fK b y:F0 (n+1)->Z)) true φ):=by
    by_contra cl;exact dr ⟨y,hy,ha',hb',λ φ W u af o=>bC λ h'=>cl ⟨φ,W,u,af,o,h'⟩⟩
  by_cases h1:SA f l ∅ ∅ ∅ (dN (fK a x:F0 (n+1)->Z)) true φ
  . exact⟨φ,W,u,af,o,h1,λ h2=>ci ⟨λ _=>h2,λ _=>h1⟩⟩
  . have h2:SA h q ∅ ∅ ∅ (dN (fK b y:F0 (n+1)->Z)) true φ:=bC λ h2=>ci ⟨λ h'=>fE (h1 h'),λ h'=>fE (
    h2 h')⟩
    exact⟨i8 φ,(dv m).2.2.2.2.2.1 φ W,u,af.neg,o,fx.2 ((fh af _ _ _ _ _ _).2 h1),λ du=>(fh af _ _ _
     _ _ _).1 (fx.1 du) h2⟩
 let sa:=gr (fK a x:F0 (n+1)->Z);have ec:=(mB m K ha').2
 have cs:O (n+1)\{O n}=O n:=by
  ext k;simp only[O,mF,mI,m1]
  exact⟨λ⟨h1,h2⟩=>h1.resolve_left h2,λ X=>⟨oR X,λ he=>be _ (he▸X)⟩⟩
 let sb:=gr b;have cz:=mB m C ac.2.1;have ed:=cz.2
 have am:av sb (O (n+1)\{O n}):=cs.symm▸(ak.1 cz.1).1
 have H:∀y∈h,gG (O (n+1)) (O n) sb y=gr (fK b y:F0 (n+1)->Z):=λ y _=>by
  refine bA (ab _ _) (ab _ _) λ k X=> ?_;obtain⟨i,v,rfl⟩:=aG.1 X;dsimp only[gG,gr]
  rw[ah _ X,ah _ X,ae]
  by_cases bW:i=n
  . subst i;rw[i1 rfl];simp only[dN,d1 v];exact(mw _ _ ⟨n,v⟩ rfl).symm
  . have E:i<n:=by omega
    rw[i2 (λ e=>bW (ao e))];dsimp only[sb,gr];rw[ah _ (ai.2 E),ae];simp only[dN,d1 v,d1 E]
    exact(h8 b y ⟨i,v⟩ E).symm
 have he:=bL m;have dC:=a7 m;have ef:=gO m dC;have df:=ia m K;have dj:=ia m C;have en:=bc m (n+1)
 have eo:=bc m n
 have au:O (n+1)∈b6 al:=by
  have dF:O (n+1)=aY {i|i<n+1}:=by
    ext k;simp[bs,aG]
  exact dF▸bb (fT (n+1))
 have t:∀{u:Set N},(∀i∈u,i<n+1)->aY u⊆O (n+1):=λ hf _ X=>by
    obtain⟨i,v,rfl⟩:=bs.1 X;exact ai.2 (hf i v)
 have r:∀{U R:Z} {c:F0 (n+1)->Z} (hc:∀i,c i∈U) {d:Z} {u:Set N} (g:IL false d u) (o:∀i∈u,i<n+1),bP (
   gr c) (aY u)∈bj U/\(bP (gr c) (aY u)∈cn U R ∅ ∅ ∅ u d↔SA U R ∅ ∅ ∅ (dN c) true d):=by
  intro U R c hc d u g o;have b1:av (gr c) (O (n+1)):=ab _ _
  have cB:bP (gr c) (aY u)∈aE (aY u) U:=ak.2 ⟨bX b1 (t o),λ k X=>by
      rw[bQ b1 (t o) X];obtain⟨i,v,rfl⟩:=aG.1 (t o X);dsimp only[gr];rw[ah _ (ai.2 v),ae]
      simp only[dN,d1 v];exact hc ⟨i,v⟩⟩
  refine⟨dg.2 ⟨_,bb (bm g),cB⟩,?_⟩;simp only[cn,mS,cB,uO]
  exact e9 g λ i v=>by
    have X:O i∈aY u:=bs.2 ⟨i,v,rfl⟩;rw[bQ b1 (t o) X];dsimp only[gr];rw[ah _ (t o X),ae]
 rcases k8 m tP ![f,l,h,q,O (n+1),sa,∅,al,b6 al,bj f,bj h,sb,O n] (by
   intro k;repeat (first|exact f0 k|(refine fC ?_ (λ k=> ?_) k;· assumption))) C (λ _ _ _ _=>iR) (
    λ y hy=>by
    obtain⟨d,ax,u,g,o,dG,dO⟩:=bV y hy;have⟨W₁,a2,p,L⟩:=jT m K bM he he he ax g
    have⟨s,a3,P,Q⟩:=jT m C bO he he he ax g;have hb':∀i:F0 (n+1),(fK b y:F0 (n+1)->Z) i∈h:=fJ (by
      simpa using hy) (λ i=>by simpa using ac.2.1 i);have cF:=r (R:=l) ha' g o
    have cP:=r (R:=q) hb' g o;have F:=(mB m C hb').1
    refine⟨I d (I W₁ s),ba m ax (ba m a2 a3),aN.2 ⟨d,_,rfl,aN.2 ⟨W₁,s,rfl,p,P,bg.2 ⟨d,_,_,L,rfl,t o,
     _,cF.1,rfl,cF.2.2 dG⟩,bg.2 ⟨d,_,_,Q,rfl,t o,_,dg.2 ⟨_,au,F⟩,(ak.1 F).1,(dY am (ak.1 F).1).2 (H
     y hy).symm,_,cP.1,rfl,λ hm=>dO (cP.2.1 hm)⟩⟩⟩⟩)
  with ⟨B,dQ,dS⟩
 let U0:=zU (zU B);have c0:U0∈M:=c9 m (c9 m dQ);let Φ:=U0.sep λ d=>∃z∈B,∃W₁ s,z=I d (I W₁ s)/\fH
   false f l ∅ ∅ ∅ al (b6 al) (bj f) W₁/\∃V T,I d (I V T)∈W₁/\V⊆O (n+1)/\∃s'∈bj f,s'=bP sa V/\s'∈T
 have c2:Φ∈M:=bD m tQ
  ![B,f,l,O (n+1),sa,∅,al,b6 al,bj f]
  (by intro k;repeat (first|exact f0 k|(refine fC ?_ (λ k=> ?_) k;· assumption))) c0 λ d _=>by
    constructor
    . rintro⟨_,hz,W₁,s,rfl,p,V,T,hm,az,ca⟩
      exact⟨_,hz,aN.2 ⟨d,_,rfl,rfl,aN.2 ⟨W₁,s,rfl,p,bg.2 ⟨d,V,T,hm,rfl,az,ca⟩⟩⟩⟩
    . rintro⟨z,hz,h1⟩
      obtain⟨_,wp,rfl,rfl,h2⟩:=aN.1 h1;obtain⟨W₁,s,rfl,p,h3⟩:=aN.1 h2
      obtain⟨_,V,T,hm,rfl,az,ca⟩:=bg.1 h3;exact⟨_,hz,W₁,s,rfl,p,V,T,hm,az,ca⟩
 have S:∀d∈Φ,∃u,IL false d u/\(∀i∈u,i<n+1)/\SA f l ∅ ∅ ∅ (dN (fK a x:F0 (n+1)->Z)) true d:=by
  intro d g;obtain⟨_,_,W₁,_,_,p,V,T,hm,az,_,_,rfl,hT⟩:=(mS.1 g).2
  obtain⟨u,hf,rfl,rfl⟩:=eR p d V T hm;have o:∀i∈u,i<n+1:=λ i v=>ai.1 (az (bs.2 ⟨i,v,rfl⟩))
  exact⟨u,hf,o,(r (R:=l) ha' hf o).2.1 hT⟩
 let A:Z->Set N:=λ d=> @dite _ (d∈Φ) (pD _) (λ g=>cH (S d g))
    (λ _=>∅)
 have j:∀d∈Φ,IL false d (A d)/\(∀i∈A d,i<n+1)/\SA f l ∅ ∅ ∅ (dN (fK a x:F0 (n+1)->Z)) true d:=λ d g
  =>by
    have he':A d=cH (S d g):=d1 g;rw[he'];exact cS (S d g)
 have c3:(⋃d∈Φ,A d).Finite:=(fT (n+1)).subset λ i v=>by
  have⟨d,g,cb⟩:=u2.1 v;exact(j d g).2.1 i cb
 let θ:=iX n (i9 Φ);have c4:θ∈M:=(dv m).2.2.2.2.2.2.2.2.1 n _ ((dv m).2.2.2.2.2.2.1 Φ c2)
 have c5:IL false θ ((⋃d∈Φ,A d)\{n}):=(IsLInfFormula.conj (λ d g=>(j d g).1) c3).ex n
 have cd:∀i∈(⋃d∈Φ,A d)\{n},i<n:=λ i ⟨v,hne⟩=>by
  have⟨d,g,cb⟩:=u2.1 v;have:i≠n:=λ e=>hne (by simpa using e);have:=(j d g).2.1 i cb;omega
 have J:∀{c:F0 n->Z} (z:Z),∀i <n+1,uP (dN c) n z i=dN (fK c z:F0 (n+1)->Z) i:=λ{c} z i v=>by
  by_cases bW:i=n
  . subst i;simp only[uS,dN,d1 v];exact(mw _ _ ⟨n,v⟩ rfl).symm
  . have E:i<n:=by omega
    rw[uN bW];simp only[dN,d1 E,d1 v];exact(h8 c z ⟨i,v⟩ E).symm
 have c6:SA f l ∅ ∅ ∅ (dN a) true θ:=fy.2 ⟨x,hx,eD.2 λ d g=>(e9 (j d g).1 λ i v=>(J x i ((j d g).2.1
   i v)).symm).1 (j d g).2.2⟩;obtain⟨y,hy,c7⟩:=fy.1 ((ac.2.2 θ c4 _ c5 cd).1 c6)
 have⟨z,c8,d0⟩:=dS y hy;obtain⟨d,wp,rfl,d3⟩:=aN.1 d0;obtain⟨W₁,s,rfl,p,P,d4,d5⟩:=aN.1 d3
 obtain⟨c',V₁,dc,L,d7,bd,bk⟩:=bg.1 d4;subst c'
 have cf:d∈U0:=mU.2 ⟨{d},mU.2 ⟨_,c8,by simp[I]⟩,by simp⟩
 have w:d∈Φ:=mS.2 ⟨cf,_,c8,W₁,s,rfl,p,V₁,dc,L,bd,bk⟩;have cg:SA h q ∅ ∅ ∅ (dN (fK b y:F0 (n+1)->Z))
   true d:=(e9 (j d w).1 λ i v=>J y i ((j d w).2.1 i v)).1 (eD.1 c7 d w)
 obtain⟨c',V₂,bI,Q,d7,_,sp,_,de,bn,s2,_,ej,d8⟩:=bg.1 d5;subst c';subst s2
 have⟨ea,ch,ek,el⟩:=eR P d V₂ bI Q;subst V₂;subst bI;cases cq ch (j d w).1
 have hnT':bP (gG (O (n+1)) (O n) sb y) (aY (A d))∉cn h q ∅ ∅ ∅ (A d) d:=(dY am de).1 bn▸d8
 rw[H y hy] at hnT';have hb':∀i:F0 (n+1),(fK b y:F0 (n+1)->Z) i∈h:=fJ (by simpa using hy) (λ i=>by
   simpa using ac.2.1 i);exact hnT' ((r (R:=q) hb' (j d w).1 (j d w).2.1).2.2 cg)
private lemma mZ{k c d e f n}{a b:F0 n->Z}(h:jd k c d e f n a b):jd k e f c d n b a:=⟨h.2.1,h.1,λ l
  g m i j=>(h.2.2 l g m i j).symm⟩
private lemma kQ{S:Y}(V:CA S){c l d o:Z}(t:c∈cL S)(F:l∈cL S)(u:d∈cL S)(H:o∈cL S)(W:rS c l)(X:rS d o)
  (a2:EA S c l d o):∃f:Z,SI f c l d o:=by
 have T:=V.2.2;have⟨J,z⟩:=dV.1 W.1;have⟨K,A⟩:=dV.1 X.1
 have⟨e₁,ac⟩:= @exists_surjective_nat {x//x∈c} ⟨⟨J,z⟩⟩ (ds V.2.1 t)
 have⟨e₂,af⟩:= @exists_surjective_nat {x//x∈d} ⟨⟨K,A⟩⟩ (ds V.2.1 u)
 have h0:jd S c l d o 0 ![] ![]:=⟨e0,e0,λ φ au fv ag a3=>by
   have he:fv=∅:=Set.eq_empty_iff_forall_notMem.2 λ i r=>by have:=a3 i r;omega
   subst he;exact(e9 ag λ _ r=>fE r).trans ((a2 φ au ag).trans (e9 ag λ _ r=>fE r).symm)⟩
 let e:∀n:N,{p:(F0 n->Z)×(F0 n->Z)//jd S c l d o n p.1 p.2}->{p:(F0 (n+1)->Z)×(F0 (n+1)->Z)//jd S c
   l d o (n+1) p.1 p.2}:=λ n ⟨⟨a,b⟩,L⟩=>if n%2=0 then
   let M:=mg T t F u H L (e₁ (n/2)).2
   ⟨(fK a (e₁ (n/2)).1,fK b (cH M)),(cS M).2⟩
  else
   let M:=mg T u H t F (mZ L) (e₂ (n/2)).2
   ⟨(fK a (cH M),fK b (e₂ (n/2)).1),mZ (cS M).2⟩
 let q:∀n:N,{p:(F0 n->Z)×(F0 n->Z)//jd S c l d o n p.1 p.2}:=q4 ⟨(![],![]),h0⟩ e
 have ax:∀m n (U:m<=n) (i:F0 m),(q n).1.1 ⟨i.1,n2 i.2 U⟩=(q m).1.1 i/\(q n).1.2 ⟨i.1,n2 i.2 U⟩=(q m
  ).1.2 i:=by
  intro m n U;induction U with
  |refl=>intro _;exact⟨rfl,rfl⟩
  | @step k hmk ih=>
   intro i
   have h1:(e k (q k)).1.1 ⟨i.1,n7 (n2 i.2 hmk)⟩=(q k).1.1 ⟨i.1,n2 i.2 hmk⟩/\(e k (q k)).1.2 ⟨i.1,n7
    (n2 i.2 hmk)⟩=(q k).1.2 ⟨i.1,n2 i.2 hmk⟩:=by
    have⟨⟨a,b⟩,L⟩:=q k
    by_cases hk:k%2=0
    . simp only[e,i1 hk];exact⟨h8 _ _ _ _,h8 _ _ _ _⟩
    . simp only[e,i2 hk];exact⟨h8 _ _ _ _,h8 _ _ _ _⟩
   exact⟨h1.1.trans (ih i).1,h1.2.trans (ih i).2⟩
 let g:N->Z:=λ i=>(q (i+1)).1.1 (fL i);let h:N->Z:=λ i=>(q (i+1)).1.2 (fL i)
 have s:∀i n (r:i<n),(q n).1.1 ⟨i,r⟩=g i/\(q n).1.2 ⟨i,r⟩=h i:=λ i n r=>ax (i+1) n r (fL i)
 have az:∀i,g i∈c:=λ i=>(q (i+1)).2.1 (fL i);have aW:∀i,h i∈d:=λ i=>(q (i+1)).2.2.1 (fL i)
 have w:∀i j,g i=g j↔h i=h j:=λ i j=>by
  let v:=max i j+1;have r:i<v:=by omega
  have P:j<v:=by omega
  have Q:=(q v).2.2.2 (i7 i j) ((dv T).1 i j) {i,j} (.eq i j)
   (by rintro k (rfl|rfl)<;>assumption)
  simpa only[gq,ite_true,dN,d1 r,d1 P,(s i v r).1,(s j v P).1,(s i v r).2,(s j v P).2] using Q
 have R:∀i j,I (g i) (g j)∈l↔(I (h i) (h j))∈o:=λ i j=>by
  let v:=max i j+1;have r:i<v:=by omega
  have P:j<v:=by omega
  have Q:=(q v).2.2.2 (i3 i j) ((dv T).2.1 i j) {i,j} (.relR i j)
   (by rintro k (rfl|rfl)<;>assumption)
  simpa only[eW,ite_true,dN,d1 r,d1 P,(s i v r).1,(s j v P).1,(s i v r).2,(s j v P).2] using Q
 have B:∀x∈c,∃i,g i=x:=λ x hx=>by
  have⟨k,hk⟩:=ac ⟨x,hx⟩;refine⟨2*k,?_⟩;change (e (2*k) (q (2*k))).1.1 (fL (2*k))=x
  have⟨⟨a,b⟩,L⟩:=q (2*k);simp only[e,i1 (show(2*k)%2=0 by omega),show(2*k)/2=k by omega,kL]
  exact cA sW hk
 have C:∀y∈d,∃i,h i=y:=λ y hy=>by
  have⟨k,hk⟩:=af ⟨y,hy⟩;refine⟨2*k+1,?_⟩;change (e (2*k+1) (q (2*k+1))).1.2 (fL (2*k+1))=y
  have⟨⟨a,b⟩,L⟩:=q (2*k+1);simp only[e,i2 (show¬(2*k+1)%2=0 by omega),show(2*k+1)/2=k by omega,kL]
  exact cA sW hk
 let f:=zR λ i:N=>(I (g i) (h i))
 have E:∀x y,I x y∈f↔∃i,g i=x/\h i=y:=λ x y=>by
  simp only[f,mR,pI]
 refine⟨f,λ p hp=>by
  rcases mR.1 hp with ⟨i,rfl⟩;exact⟨_,az i,_,aW i,rfl⟩,
  λ x hx=>by
   obtain⟨i,rfl⟩:=B x hx;refine⟨h i,aW i,(E _ _).2 ⟨i,rfl,rfl⟩,λ y' _ h'=> ?_⟩
   obtain⟨j,P,rfl⟩:=(E _ _).1 h';exact(w j i).1 P,
  λ y hy=>by
   obtain⟨i,rfl⟩:=C y hy;refine⟨g i,az i,(E _ _).2 ⟨i,rfl,rfl⟩,λ x' _ h'=> ?_⟩
   obtain⟨j,rfl,P⟩:=(E _ _).1 h';exact(w j i).2 P,
  λ _ _ _ _ _ _ _ _ aZ a1=>by
   obtain⟨i,rfl,rfl⟩:=(E _ _).1 aZ;obtain⟨j,rfl,rfl⟩:=(E _ _).1 a1;exact R i j⟩
private def bp(n:N)(b:N->N):Z:=a9 (O n) λ k=>O (b (aT k))
private lemma e6(n:N)(b:N->N):bp n b∈dK al:=cx.2 ⟨n,ak.2 ⟨ab _ _,λ k a=>by
 dsimp only[bp];rw[ah _ a];exact aa.2 ⟨_,rfl⟩⟩⟩
private lemma kV{m n:N}(d:m<=n)(b:N->N):bP (bp n b) (O m)=bp m b:=by
 have a:O m⊆O n:=λ k c=>by
  obtain⟨i,e,rfl⟩:=aG.1 c;exact ai.2 (n2 e d)
 refine bA (bX (ab _ _) a) (ab _ _) λ k c=> ?_;dsimp only[bp];rw[bQ (ab _ _) a c,ah _ (a c),ah _ c]
private def kK(T:Z):Prop:=T⊆dK al/\(∅:Z)∈T/\∀s∈T,∀m n:N,av s (O n)->m<=n->bP s (O m)∈T
private def ou(T:Z):Prop:=∃b:N->N,∀n:N,bp n b∈T
private def p0(M T:Z):Prop:=∃f∈M,av f al/\(∀k∈al,aF f k∈al)/\∃b:N->N,(∀n,aF f (O n)=O (b n))/\∀n,bp
 n b∈T
private def jH(M:Z):Prop:=∀T∈M,kK T->ou T->p0 M T
private lemma dw{s:Z}{m n}(f:av s (O m))(g:av s (O n)):m=n:=by
 by_contra b;obtain h|h:=Nat.lt_or_gt_of_ne b
 . obtain⟨y,c,_⟩:=(bi.1 g).2 _ (ai.2 h)
   obtain⟨k,a,_,d⟩:=(bi.1 f).1 _ c;exact be k (by have e:=(pI.1 d).1;rw[e] at a;exact a)
 . obtain⟨y,c,_⟩:=(bi.1 f).2 _ (ai.2 h)
   obtain⟨k,a,_,d⟩:=(bi.1 g).1 _ c;exact be k (by have e:=(pI.1 d).1;rw[e] at a;exact a)
private def gH(T a:Z):Z:=T.sep λ b=>a⊆b
private def ic(T:Z):Z:=(cm T T).sep λ p=>∃a∈T,∃b∈T,p=I a b/\b⊆a/\b≠a
private lemma jU{M T a:Z}(h:KP M)(c:T∈M)(b:a∈M):gH T a∈M:=bD h (D ![1,0] dq) ![a] (fC b e0) c λ _ _
  =>iR
private lemma oU{M T:Z}(h:KP M)(a:T∈M):ic T∈M:=by
 have b:=dI 2 (dX 1 (dX 1 (G (D ![0,2,3] bx) (G (D ![3,2] dq) ((dE 3 2).neg)))))
 exact bD h b ![T] (fC a e0) (b7 h a a) λ _ _=>iR
private lemma jV{f g:Z}{m n}(e:av f (O m))(b:av g (O n)):f⊆g↔m<=n/\f=bP g (O m):=by
 constructor
 . intro c
   have h:m<=n:=by
    by_contra j;have l:n<m:=by omega
    obtain⟨y,o,_⟩:=(bi.1 e).2 _ (ai.2 l);obtain⟨k,d,_,q⟩:=(bi.1 b).1 _ (c o)
    exact be k (by have r:=(pI.1 q).1;rw[r] at d;exact d)
   have a:O m⊆O n:=λ k d=>by
    obtain⟨i,s,rfl⟩:=aG.1 d;exact ai.2 (by omega)
   refine⟨h,bA e (bX b a) λ k d=> ?_⟩;rw[bQ b a d];exact((aX b (a d)).2 (c (a5 e d))).symm
 . rintro⟨_,rfl⟩ p hp;exact(fj.1 hp).1
private lemma g9{X E:Z}:¬iw X E↔∃g:N->{z//z∈X},∀n,(g (n+1)).1.pair (g n).1∈E:=by
 let R (y x:{z//z∈X}):=y.1.pair x.1∈E;refine⟨λ b=> ?_,λ⟨g,c⟩ ⟨d⟩=>(show∀x,Acc R x->∀n,g n≠x from λ _
   h=>qf (λ _ _ f n e=>f _ (e▸c n) (n+1) rfl) h) (g 0) (d _) 0 rfl⟩
 have i:∃x,¬Acc R x:=bC λ h=>b ⟨λ x=>bC λ j=>h ⟨x,j⟩⟩;have a:∀u:{x//¬Acc R x},∃v:{x//¬Acc R x},R v.1
   u.1:=λ u=>bC λ h=>u.2 (aI u.1 λ y k=>bC λ l=>h ⟨⟨y,l⟩,k⟩)
 let s:N->{x//¬Acc R x}:=q4 ⟨_,cS i⟩ λ _ u=>cH (a u);exact⟨λ n=>(s n).1,λ n=>cS (a (s n))⟩
private lemma kl{T E:Z}(P:kK T)(F:E∈T){m}(y:av E (O m)):¬iw (gH T E) (ic T)↔∃b:N->N,E=bp m b/\∀n,bp
  n b∈T:=by
 let _:=F
 have A:∀o p,I o p∈ic T↔o∈T/\p∈T/\p⊆o/\p≠o:=λ o p=>by
   simp only[ic,mS,aM,pI]
   exact⟨λ⟨_,H,q,J,w,⟨R,S⟩,r⟩=>by
    subst H;subst J;exact⟨q,w,r⟩,
    λ⟨q,w,U,V⟩=>⟨⟨o,q,p,w,⟨rfl,rfl⟩⟩,o,q,p,w,⟨rfl,rfl⟩,U,V⟩⟩
 rw[g9];refine⟨λ⟨g,W⟩=> ?_,λ⟨b,e,K⟩=> ?_⟩
 . have s:∀k,∃l,av (g k).1 (O l)/\∀z∈O l,aF (g k).1 z∈al:=λ k=>
    let⟨l,X⟩:=cx.1 (P.1 (mS.1 (g k).2).1);
    ⟨l,ak.1 X⟩
   let L (k:N):=cH (s k);have c:∀k,av (g k).1 (O (L k)):=λ k=>(cS (s k)).1
   have B:∀k,(g k).1⊆(g (k+1)).1/\L k<L (k+1):=λ k=>by
    obtain⟨_,_,x,hn⟩:=(A _ _).1 (W k);have⟨t,er⟩:=(jV (c k) (c (k+1))).1 x
    exact⟨x,l8 t λ el=>hn (er.trans (by
     rw[el];exact bA (bX (c (k+1)) λ _ a=>a) (c (k+1)) λ _ d=>bQ (c (k+1)) (λ _ a=>a) d))⟩
   have u:∀k,k<=L k:=λ k=>by
    induction k with|zero=>exact Nat.zero_le _|succ k Q=>have:=(B k).2;omega
   have t:∀{i j},i<=j->(g i).1⊆(g j).1:=λ{_ _} h=>by
    induction h with|refl=>exact λ _ a=>a|step _ Q=>exact λ _ a=>(B _).1 (Q a)
   let b (i:N):=aT (aF (g (i+1)).1 (O i))
   have f:∀n,bP (g n).1 (O n)=bp n b:=λ n=>by
    have x:O n⊆O (L n):=λ _ d=>
     let⟨i,M,ei⟩:=aG.1 d;
     ei▸ai.2 (l1 M (u n))
    refine bA (bX (c n) x) (ab _ _) λ _ d=> ?_;obtain⟨i,M,rfl⟩:=aG.1 d
    have C:=ai.2 (l1 (n4 i) (u (i+1)));obtain⟨v,hv⟩:=aa.1 ((cS (s (i+1))).2 _ C)
    rw[bQ (c n) x d,(aX (c n) (x d)).2 (t M (a5 (c (i+1)) C))];dsimp only[bp,b];rw[ah _ d,ae,hv,ae]
   exact⟨b,((jV y (c m)).1 (mS.1 (g m).2).2).2.trans (f m),λ n=>f n▸P.2.2 _ (mS.1 (g n).2).1 n (L n)
    (c n) (u n)⟩
 . subst e
   have sub:∀{i j},i<=j->bp i b⊆bp j b:=λ{_ _} h _ hp=>(fj.1 (kV h b▸hp)).1
   exact⟨λ j=>⟨bp (m+j) b,mS.2 ⟨K _,sub (u9 m j)⟩⟩,λ j=>(A _ _).2 ⟨K _,K _,sub (by omega),λ he=>by
     have q:av (bp (m+j) b) (O (m+j)):=ab _ _;have w:av (bp (m+(j+1)) b) (O (m+(j+1))):=ab _ _
     have he':bp (m+j) b=bp (m+(j+1)) b:=he;rw[he'] at q;exact Nat.succ_ne_self (m+j) (dw w q)⟩⟩
private def oV:aq 4 (λ v=>∃r∈v 1,∃S∈v 1,(∀a∈S,a∈v 2/\v 0⊆a)/\(∀a∈v 2,v 0⊆a->a∈S)/\iv S (v 3) r):=ap
 1 (ap 1 (G (aw 5 (G (dM 6 2) (D ![0,6] dq))) (G (aw 2 ((D ![0,6] dq).imp (dM 6 5))) (D ![5,3,4] lk)
 )))
private def qi:aq 5 (λ v=>∃k∈v 4,v 2=iT (I (v 0) k) (v 1)/\v 2∈v 3/\∀j∈k,∀a∈v 3,a≠iT (I (v 0) j) (v
 1)):=ap 4 (G (D ![2,0,5,1] eQ) (G (dM 2 3) (aw 5 (aw 3 ((D ![7,0,6,1] eQ).neg)))))
private def rh:aq 4 (λ v=>∃a∈v 1,∃k∈a,∃b∈v 1,∃y∈b,v 1=I k y/\k=v 0/\∀c∈v 2,c=iT k k->∀p∈v 3,∀w∈p,∀s∈
 w,p=I c s->(I k y)∈s):=bh 1 (G (dE 4 0) (aw 2 ((D ![6,4] ck).imp (aB 3 6 (D ![4,5,7] aJ)))))
private lemma je{M T g:Z}(h:KP M)(s:g∈M)(J:g⊆T)(K:(∅:Z)∈g)(w:∀i∈g,∀n,av i (O n)->∃k:N,iT (I (O n) (O
  k)) i∈g):p0 M T:=by
 have d:∀i n,i∈g->av i (O n)->∃k,iT (I (O n) (O k)) i∈g/\∀j <k,iT (I (O n) (O j)) i∉g:=by
  intro i n L hd;have⟨m,P⟩:=w i L n hd
  induction m using s0 with
  |ind m Q=>
   by_cases H:∃j <m,iT (I (O n) (O j)) i∈g
   . have⟨j,t,R⟩:=H;exact Q j t R
   . exact⟨m,P,λ j t hp=>H ⟨j,t,hp⟩⟩
 let c:∀n:N,{i:Z//i∈g/\av i (O n)}:=q4 ⟨∅,K,bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩⟩ λ n A=>
   let e:=d A.1 n A.2.1 A.2.2
   ⟨iT ((O n).pair (O (cH e))) A.1,(cS e).1,cj A.2.2 (be _)⟩
 let b:N->N:=λ n=>cH (d (c n).1 n (c n).2.1 (c n).2.2)
 have a:∀n,(c (n+1)).1=iT ((O n).pair (O (b n))) (c n).1/\∀j<b n,iT (I (O n) (O j)) (c n).1∉g:=λ n=>
   ⟨rfl,(cS (d (c n).1 n (c n).2.1 (c n).2.2)).2⟩
 have r:∀n,(c n).1=bp n b:=λ n=>by
  induction n with
  |zero=>ext p;simp[c,bp,bo];intro x hx;exact fE (nE _ hx)
  |succ n Q=>
   rw[(a n).1];refine bA (cj (c n).2.2 (be _)) (ab _ _) λ z hz=> ?_;have hz':z∈O (n+1):=hz
   change _=aF (a9 (O (n+1)) _) z;rw[ah _ hz'];obtain rfl|hzn:=mI.1 hz
   . rw[ae,cU (c n).2.2 (be _)]
   . rw[cK (c n).2.2 (be _) hzn,Q]
     dsimp only[bp];rw[ah _ hzn]
 have B:=e8 h qi ![g,al]
  (fC s (fC (a7 h) e0))
  (λ n=>(c n).1) (bG h g s _ (c 0).2.1)
  (λ n=>bG h g s _ (c n).2.1) λ n y=>by
   constructor
   . rintro⟨k,S,U,C,E⟩
     obtain⟨m,rfl⟩:=aa.1 S;rw[show y=iT (I (O n) (O m)) (c n).1 from U] at C⊢
     have h1:¬m<b n:=λ u=>(a n).2 m u C;have V:¬b n<m:=λ u=>E _ (ai.2 u) _ (c (n+1)).2.1 (a n).1
     rw[show m=b n by omega,(a n).1]
   . rintro rfl
     refine⟨O (b n),aa.2 ⟨b n,rfl⟩,(a n).1,(c (n+1)).2.1,λ j H s' W X=> ?_⟩;obtain⟨m,P,rfl⟩:=aG.1 H
     exact(a n).2 m P (X▸W)
 rcases cv h rh ![al,a9 al (λ k=>(c (aT k)).1)] (fC (a7 h) (fC B e0)) (a7 h) (λ k=>k.pair (O (b (aT
  k)))) (λ k F q _=>by
   obtain⟨n,rfl⟩:=aa.1 F;rw[ae];constructor
   . rintro rfl
     have hF:av (a9 al λ k=>(c (aT k)).1) al:=ab _ _;refine aN.2 ⟨_,_,rfl,rfl,λ sk a1 X=> ?_⟩
     have l:O (n+1)∈al:=aa.2 ⟨n+1,rfl⟩
     rw[X];exact(ad hF l).2 (by
      rw[ah _ l,ae,(a n).1];exact mI.2 (oI rfl))
   . intro h1;have⟨x',y',af,v,ha⟩:=aN.1 h1
     have l:O (n+1)∈al:=aa.2 ⟨n+1,rfl⟩;have hF:av (a9 al λ k=>(c (aT k)).1) al:=ab _ _
     have V:=(ad hF l).1 (ha _ l (by rw[v];rfl));rw[ah _ l,ae,v] at V
     have hy:=((aX (c (n+1)).2.2
      (ai.2 (n4 n))).2 V).symm
     rw[(a n).1,cU (c n).2.2 (be _)] at hy;rw[show q=(I x' y') from af,v,hy];rfl)
  (λ k F=>ba h (bG h _ (a7 h) k F) (bc h _))
  with ⟨f,ag,am⟩
 have o:f=a9 al (λ k=>O (b (aT k))):=by
  ext q;simp only[am,bo]
 refine⟨f,ag,o▸ab _ _,λ k F=>by
   rw[o,ah _ F];exact aa.2 ⟨_,rfl⟩,
  b,λ n=>by rw[o,ah _ (aa.2 ⟨n,rfl⟩),ae],
  λ n=>r n▸J (c n).2.1⟩
private lemma qJ{X E r:Z}(b:iv X E r):iw X E:=by
 have⟨_,_,a⟩:=h9.1 b;refine⟨λ x=> ?_⟩
 have:∀o:Z,∀y:{z//z∈X},aF r y.1=o->Acc (λ u v:{z//z∈X}=>u.1.pair v.1∈E) y:=by
  intro o;induction o using mW.induction with
  |h o c=>intro y rfl;exact aI y λ z d=>c _ (a y.1 y.2 z.1 z.2 d) z rfl
 exact this _ x rfl
private lemma kW{α:Y}(w:RI α)(x:∀{P K:Y},KP (cL P)->K<P->cL K∈cL P):jH (cL α):=by
 intro T hTM hT ⟨b₀,hb₀⟩;have⟨K,y,F⟩:=(aD (f5 w.1.2.2)).1 hTM;have⟨d,q,s,c⟩:=w.2 K y
 have⟨g,a,t,i⟩:=w.2 d s;have e:T∈cL d:=ay (eL q) F;have u:ic T∈cL d:=oU c.2.2 e
 have A:cL d∈cL g:=x i.2.2 a;have v:T∈cL g:=ay (eL a) e;have B:ic T∈cL g:=ay (eL a) u
 let L:=T.sep λ o=>¬∃r∈cL d,iv (gH T o) (ic T) r;have Q:L∈cL g:=bD i.2.2 oV.neg
  ![cL d,T,ic T]
  (fC A (fC v (fC B e0))) v
  λ o k=>nC ⟨λ⟨r,H,l⟩=>⟨r,H,gH T o,jU c.2.2 e (bG c.2.2 T e o k),λ _ h=>mS.1 h,λ _ R U=>mS.2 ⟨R,U⟩,l
   ⟩,λ⟨r,H,S,_,R,U,l⟩=>by
     have M:S=gH T o:=zE λ τ=>⟨λ h=>mS.2 (R τ h),λ h=>U τ (mS.1 h).1 (mS.1 h).2⟩;exact⟨r,H,M▸l⟩⟩
 have j:∀o∈T,∀n,av o (O n)->(o∈L↔∃b:N->N,o=bp n b/\∀m,bp m b∈T):=λ o k n C=>by
  rw[<-kl hT k C];simp only[L,mS,k,uO]
  exact nC ⟨λ⟨_,_,l⟩=>ll l,λ V=>by
   have⟨r,H,l,_⟩:=jo c.2.2 (jU c.2.2 e (bG c.2.2 T e o k)) u V;exact⟨r,H,l⟩⟩
 have W:av (∅:Z) (O 0):=bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩
 have X:(∅:Z)∈L:=(j ∅ hT.2.1 0 W).2
  ⟨b₀,by ext p;simp[bp,bo,O],hb₀⟩
 rcases je i.2.2 Q (λ _ h=>(mS.1 h).1) X (λ o k n C=>by
   have⟨b,J,hb⟩:=(j o (mS.1 k).1 n C).1 k
   have M:iT ((O n).pair (O (b n))) o=bp (n+1) b:=by
    refine bA (cj C (be _)) (ab _ _) λ z hz=> ?_;have hz':z∈O (n+1):=hz
    change _=aF (a9 (O (n+1)) _) z;rw[ah _ hz'];obtain rfl|hzn:=mI.1 hz
    . rw[ae,cU C (be _)]
    . rw[cK C (be _) hzn,J]
      dsimp only[bp];rw[ah _ hzn]
   exact⟨b n,(j _ (M.symm▸hb (n+1)) (n+1) (cj C (be _))).2 ⟨b,M,hb⟩⟩)
  with ⟨f,hf,E⟩
 exact⟨f,ay (eL t) hf,E⟩
private def bK(M x:Z):Prop:=x=∅\/∃f∈M,av f al/\(∀k∈al,aF f k∈x)/\∀y∈x,∃k∈al,aF f k=y
private lemma kR{M:Z}(h:KP M):a9 al (λ k=>(O (aT k%2)).pair (O (aT k/2)))∈M:=by
 have a:aq 3 (λ v=>∃b∈v 1,∃p∈b,∃c∈v 1,∃q∈c,v 1=I p q/\((p=O 0/\v 2=I (O 1) q)\/(p=O 1/\∃u∈v 2,∃d∈u,d
  =iT q q/\v 2=I (O 0) d))):=bh 1 (dZ (G ((dt 0).comp ![3]) ((fU 1).comp ![2,4])) (G ((dt 1).comp ![
  3]) (ap 2 (ap 5
      (G (D ![6,4] ck) ((fU 0).comp ![2,6]))))))
 refine e8 h a ![] (e0) (λ n=>(O (n%2)).pair (O (n/2))) (ba h (bc h _) (bc h _)) (λ _=>ba h (bc h _)
  (bc h _)) λ n y=> ?_;rw[aN];constructor
 . rintro⟨_,_,j,(⟨e,f⟩|⟨e,_,_,d,_,g,f⟩)⟩
   . obtain⟨rfl,rfl⟩:=pI.1 j
     have i:n%2=0:=ao e;have hy':y=(O 1).pair (O (n/2)):=f
     rw[hy',show(n+1)%2=1 by omega,show(n+1)/2=n/2 by omega]
   . obtain⟨rfl,rfl⟩:=pI.1 j
     have hy':y=(O 0).pair (iT (O (n/2)) (O (n/2))):=g▸f;rw[hy'];have i:n%2=1:=ao e
     rw[show(n+1)%2=0 by omega,show(n+1)/2=n/2+1 by omega];rfl
 . rintro rfl
   refine⟨_,_,rfl,?_⟩
   by_cases i:n%2=0
   . exact oI ⟨by
      rw[i],by
      change (O ((n+1)%2)).pair (O ((n+1)/2))=_;rw[show(n+1)%2=1 by omega,show(n+1)/2=n/2 by omega]⟩
   . refine oR ⟨by rw[show n%2=1 by omega],?_⟩
     rw[show(n+1)%2=0 by omega,show(n+1)/2=n/2+1 by omega]
     exact⟨{O 0,O (n/2+1)},by
      simp[I],
      O (n/2+1),by simp,rfl,rfl⟩
private def qM:aq 7 (λ v=>∀i∈v 0,∀w∈i,∀p∈w,∀x∈i,∀j∈x,i=I p j->∀k∈v 0,∀y∈k,∀q∈y,∀z∈k,∀l∈z,k=I q l->∀r
 ∈v 1,∀A∈r,∀a∈A,r=I p a->∀B∈a,∀c∈B,∀C∈a,∀m∈C,a=I c m->∀s∈v 1,∀E∈s,∀b∈E,s=I q b->∀t∈b,∀d∈t,∀u∈b,∀o∈u,
 b=I d o->∀e∈v 6,((c=O 0/\(I m e)∈v 2)\/(c=O 1/\(I j e)∈v 2))->∀f∈v 6,((c=O 0/\(I j f)∈v 3)\/(c=O 1
 /\(I m f)∈v 3))->∀g∈v 6,((d=O 0/\(I o g)∈v 2)\/(d=O 1/\(I l g)∈v 2))->∀h∈v 6,((d=O 0/\(I l h)∈v 3)
 \/(d=O 1/\(I o h)∈v 3))->((e=g↔f=h)/\(I e g∈v 4↔(I f h)∈v 5))):=aw 0 (dk 7 (aw 0 (dk 10 (aB 1 8 (dk
 13 (aB 1 11 (dk 16 (aw 6 ((dZ (G ((dt 0).comp ![14]) (D ![15,19,2] aJ)) (G ((dt 1).comp ![14]) (D
 ![9,19,2] aJ))).imp (aw 6 ((dZ (G ((dt 0).comp ![14]) (D ![9,20,3] aJ)) (G ((dt 1).comp ![14]) (D
 ![15,20,3] aJ))).imp (aw 6 ((dZ (G ((dt 0).comp ![17]) (D ![18,21,2] aJ)) (G ((dt 1).comp ![17]) (D
 ![12,21,2] aJ))).imp (aw 6 ((dZ (G ((dt 0).comp ![17]) (D ![12,22,3] aJ)) (G ((dt 1).comp ![17]) (D
 ![18,22,3] aJ))).imp ((G ((dE 19 21).iff (dE 20 22)) ((D ![19,21,4] aJ).iff (D ![20,22,5] aJ)))))))
 ))))))))))))
private def sh:aq 6 (λ v=>∃a∈v 0,∃x∈a,∃b∈v 0,∃y∈b,v 0=I x y/\∃i∈v 1,∀r∈v 2,∀c∈r,∀g∈c,r=I i g->∀d∈g,∀
 p∈d,∀e∈g,∀k∈e,g=I p k->∀q∈v 3,∀f∈q,∀w∈f,q=I i w->((p=O 0/\(I k x)∈v 4/\(I w y)∈v 5)\/(p=O 1/\(I w x
 )∈v 4/\(I k y)∈v 5))):=bh 0 (ap 1 (aB 2 8 (dk 9 (aB 3 8 ((dZ (G ((dt 0).comp ![10]) (G (D ![11,6,4]
 aJ) (D ![12,7,5] aJ))) (G ((dt 1).comp ![10]) (G (D ![12,6,4] aJ) (D ![11,7,5] aJ)))))))))
private lemma ov{M r A t B:Z}(h:KP M)(cf:jH M)(ax:r∈M)(dz:A∈M)(az:t∈M)(dC:B∈M)(cg:rS r A)(ch:rS t B)
  (ci:bK M r)(cl:bK M t)(c2:∃f,SI f r A t B):∃f∈M,SI f r A t B:=by
 have⟨fV,aW⟩:=c2;have⟨e₁,dl,S,U,V⟩:=ci.resolve_left cg.1;have⟨e₂,dp,W,X,ac⟩:=cl.resolve_left ch.1
 let af:=a9 al λ k=>(O (aT k%2)).pair (O (aT k/2));have dF:af∈M:=kR h;have z:av af al:=ab _ _
 have c:∀i:N,aF af (O i)=(O (i%2)).pair (O (i/2)):=λ i=>by dsimp only[af];rw[ah _ (aa.2 ⟨i,rfl⟩),ae]
 let d:N->N->Z:=λ i w=>if i%2=0 then aF e₁ (O (i/2)) else aF e₁ (O w)
 let g:N->N->Z:=λ i w=>if i%2=0 then aF e₂ (O w) else aF e₂ (O (i/2))
 have K:∀i w,d i w∈r:=λ i w=>by
  dsimp only[d];split_ifs<;>exact U _ (aa.2 ⟨_,rfl⟩)
 have L:∀i w,g i w∈t:=λ i w=>by
  dsimp only[g];split_ifs<;>exact X _ (aa.2 ⟨_,rfl⟩)
 have a:∀i m:N,∀x y:Z,(((O (i%2)=O 0/\(O (i/2)).pair x∈e₁)\/(O (i%2)=O 1/\(I (O m) x)∈e₁))↔x=d i m)
  /\(((O (i%2)=O 0/\(I (O m) y)∈e₂)\/(O (i%2)=O 1/\(O (i/2)).pair y∈e₂))↔y=g i m):=by
  intro i m x y;have c3:=aa.2 ⟨i/2,rfl⟩;have c4:=aa.2 ⟨m,rfl⟩;have c5:O 0≠O 1:=λ e=>by cases ao e
  by_cases hm:i%2=0
  . simp only[d,g,hm,if_true,uO,c5,uL,uU,<-aX S c3,<-aX W c4,uW]
  . have aZ:i%2=1:=by omega
    simp only[d,g,aZ,reduceCtorEq,if_false,uO,c5.symm,uL,uV,<-aX S c4,<-aX W c3,uW]
 let T:=(dK al).sep λ s=>∀n,av s (O n)->∀i <n,∀j <n,let F:=aT (aF s (O i));let H:=aT (aF s (O j))
    (d i F=d j H↔g i F=g j H)/\
    (I (d i F) (d j H)∈A↔(I (g i F) (g j H))∈B)
 have ev:r∪t∈M:=jx h ax az;have dG:T∈M:=bD h qM ![af,e₁,e₂,A,B,r∪t]
  (by intro k;repeat (first|exact f0 k|(refine fC ?_ (λ k=> ?_) k;· assumption))) (fW h (a7 h)) λ s
   hs=>by
    have⟨n,dO⟩:=cx.1 hs;have⟨o,bn⟩:=ak.1 dO;constructor
    . intro dQ en a1 _ _ eo _ _ _ F _ rfl ep a2 _ _ er _ _ _ H _ rfl
      obtain⟨dS,P,_,dW⟩:=(bi.1 o).1 _ a1;obtain⟨rfl,rfl⟩:=pI.1 dW;obtain⟨d0,Q,_,d3⟩:=(bi.1 o).1 _ a2
      obtain⟨rfl,rfl⟩:=pI.1 d3;obtain⟨i,hi,rfl⟩:=aG.1 P;obtain⟨j,R,rfl⟩:=aG.1 Q
      obtain⟨u,C⟩:=aa.1 (bn _ P);obtain⟨v,E⟩:=aa.1 (bn _ Q)
      have cr:F=O u:=((aX o P).2 a1).symm.trans C;have cs:H=O v:=((aX o Q).2 a2).symm.trans E
      subst cr;subst cs;refine(ad z (aa.2 ⟨i,rfl⟩)).2 ?_;rw[c i];refine b3.2 ?_
      refine(ad z (aa.2 ⟨j,rfl⟩)).2 ?_;rw[c j];refine b3.2 ?_;intro bV _ bt bW _ bv b1 _ bz b2 _ bI
      rw[(a i u bV bW).1.1 bt,(a i u bV bW).2.1 bv,(a j v b1 b2).1.1 bz,(a j v b1 b2).2.1 bI]
      have ca:=dQ n o i hi j R;simp only[C,E,ae] at ca;exact ca
    . intro c7 m d4 i hi j R
      cases dw d4 o;obtain⟨u,C⟩:=aa.1 (bn _ (ai.2 hi));obtain⟨v,E⟩:=aa.1 (bn _ (ai.2 R))
      have d5:I (O i) (O u)∈s:=C▸a5 o (ai.2 hi);have d6:I (O j) (O v)∈s:=E▸a5 o (ai.2 R)
      have t0:=b3.1 (b3.1 (c7 _ d5) _ d6);have t0':=b3.1 (c i▸(ad z (aa.2 ⟨i,rfl⟩)).1 t0)
      have t1:=b3.1 (c j▸(ad z (aa.2 ⟨j,rfl⟩)).1 t0');simp only[C,E,ae]
      exact t1 _ (mV.2 (oI (K i u))) ((a i u _ ∅).1.2 rfl) _ (mV.2 (oR (L i u))) ((a i u ∅ _).2.2
       rfl) _ (mV.2 (oI (K j v))) ((a j v _ ∅).1.2 rfl) _ (mV.2 (oR (L j v))) ((a j v ∅ _).2.2 rfl)
 have bM:kK T:=by
  refine⟨λ _ hs=>(mS.1 hs).1,mS.2 ⟨cx.2 ⟨0,ak.2 ⟨bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩,λ _ h
   =>fE (nE _ h)⟩⟩,λ n hn i hi=>by
        have d7:av (∅:Z) (O 0):=bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩
        have h0:=dw hn d7;omega⟩,
    λ s hs m n o eC=> ?_⟩
  have⟨d8,c8⟩:=mS.1 hs;have⟨n',cb⟩:=cx.1 d8;cases dw o (ak.1 cb).1
  have J:O m⊆O n:=λ k hk=>by
    obtain⟨i,hi,rfl⟩:=aG.1 hk;exact ai.2 (by omega)
  refine mS.2 ⟨cx.2 ⟨m,ak.2 ⟨bX o J,λ k hk=>by
      rw[bQ o J hk];exact(ak.1 cb).2 k (J hk)⟩⟩,
    λ m' ea i hi j R=> ?_⟩
  cases dw ea (bX o J);rw[bQ o J (ai.2 hi),bQ o J (ai.2 R)];exact c8 n o i (by omega) j (by omega)
 have eb:ou T:=by
  have a3:∀i:N,∃w:N,I (d i w) (g i w)∈fV:=λ i=>by
    by_cases hm:i%2=0
    . obtain⟨y,hy,cu,_⟩:=aW.2.1 _ (U _ (aa.2 ⟨i/2,rfl⟩))
      obtain⟨kw,cz,rfl⟩:=ac y hy;obtain⟨w,rfl⟩:=aa.1 cz;exact⟨w,by simpa[d,g,hm] using cu⟩
    . obtain⟨x,hx,cu,_⟩:=aW.2.2.1 _ (X _ (aa.2 ⟨i/2,rfl⟩))
      obtain⟨kw,cz,rfl⟩:=V x hx;obtain⟨w,rfl⟩:=aa.1 cz;exact⟨w,by simpa[d,g,hm] using cu⟩
  let b:N->N:=λ i=>cH (a3 i);have hb:∀i,(d i (b i)).pair (g i (b i))∈fV:=λ i=>cS (a3 i)
  refine⟨b,λ n=>mS.2 ⟨e6 n b,λ n' ec i hi j R=> ?_⟩⟩;cases dw ec (ab _ _)
  have hv:∀l (hl:l<n),aT (aF (bp n b) (O l))=b l:=λ l hl=>by
    dsimp only[bp];rw[ah _ (ai.2 hl),ae,ae]
  rw[hv i hi,hv j R]
  refine⟨⟨λ he=> ?_,λ he=> ?_⟩,aW.2.2.2 _ (K i _) _ (K j _) _ (L i _) _ (L j _) (hb i) (hb j)⟩
  . obtain⟨_,_,_,hu⟩:=aW.2.1 _ (K j _)
    exact(hu _ (L i _) (he▸hb i)).trans (hu _ (L j _) (hb j)).symm
  . obtain⟨_,_,_,hu⟩:=aW.2.2.1 _ (L j _)
    exact(hu _ (K i _) (he▸hb i)).trans (hu _ (K j _) (hb j)).symm
 obtain⟨fb,eu,cd,_,b,dj,ed⟩:=cf T dG bM eb
 have bd:∀i j,(d i (b i)=d j (b j)↔g i (b i)=g j (b j))/\((d i (b i)).pair (d j (b j))∈A↔(g i (b i)
  ).pair (g j (b j))∈B):=by
  intro i j;let N_:=max i j+1;have hi:i<N_:=by omega
  have R:j<N_:=by omega
  have h1:=(mS.1 (ed N_)).2 N_ (ab _ _) i hi j R;dsimp only[bp] at h1
  rwa[ah _ (ai.2 hi),ah _ (ai.2 R),ae,ae,ae,ae] at h1
 have eP:=a7 h;let f:=(cm r t).sep λ q=>∃i:N,q=(d i (b i)).pair (g i (b i))
 have ef:f∈M:=bD h sh ![al,af,fb,e₁,e₂]
  (by intro k;repeat (first|exact f0 k|(refine fC ?_ (λ k=> ?_) k;· assumption))) (b7 h ax az) λ q
   hq=>by
    obtain⟨x,_,y,_,rfl⟩:=aM.1 hq;rw[aN];constructor
    . rintro⟨i,he⟩;obtain⟨rfl,rfl⟩:=pI.1 he
      refine⟨_,_,rfl,O i,aa.2 ⟨i,rfl⟩,?_⟩;refine(ad z (aa.2 ⟨i,rfl⟩)).2 ?_;rw[c i];refine b3.2 ?_
      refine(ad cd (aa.2 ⟨i,rfl⟩)).2 ?_;rw[dj i]
      by_cases hm:i%2=0
      . exact oI ⟨by
         rw[hm],((a i (b i) _ ∅).1.2 rfl).resolve_right
         (by simp[hm,show O 0≠O 1 from λ e=>by cases ao e])|>.2,
         ((a i (b i) ∅ _).2.2 rfl).resolve_right
         (by simp[hm,show O 0≠O 1 from λ e=>by cases ao e])|>.2⟩
      . have aZ:i%2=1:=by omega
        exact oR ⟨by
         rw[aZ],((a i (b i) _ ∅).1.2 rfl).resolve_left
         (by simp[aZ,show O 1≠O 0 from λ e=>by cases ao e])|>.2,
         ((a i (b i) ∅ _).2.2 rfl).resolve_left
         (by simp[aZ,show O 1≠O 0 from λ e=>by cases ao e])|>.2⟩
    . rintro⟨_,_,he,ki,eg,ha⟩
      obtain⟨rfl,rfl⟩:=pI.1 he;obtain⟨i,rfl⟩:=aa.1 eg;have ej:=b3.1 (c i▸(ad z (aa.2 ⟨i,rfl⟩)).1 ha)
      replace ha:=dj i▸(ad cd (aa.2 ⟨i,rfl⟩)).1 ej
      obtain⟨hp,h1,h2⟩|⟨hp,h1,h2⟩:=ha
      . exact⟨i,by rw[(a i (b i) x y).1.1 (oI ⟨hp,h1⟩),
         (a i (b i) x y).2.1 (oI ⟨hp,h2⟩)]⟩
      . exact⟨i,by rw[(a i (b i) x y).1.1 (oR ⟨hp,h1⟩),
         (a i (b i) x y).2.1 (oR ⟨hp,h2⟩)]⟩
 have au:∀x y,I x y∈f↔∃i,d i (b i)=x/\g i (b i)=y:=λ x y=>by
  simp only[f,mS,aM,pI];exact⟨λ⟨_,i,h1,h2⟩=>⟨i,h1.symm,h2.symm⟩,λ⟨i,h1,h2⟩=>⟨⟨_,h1▸K i _,_,h2▸L i _,
   rfl,rfl⟩,i,h1.symm,h2.symm⟩⟩
 refine⟨f,ef,λ p hp=>by
          rcases aM.1 (mS.1 hp).1 with ⟨x,hx,y,hy,rfl⟩
          exact⟨x,hx,y,hy,rfl⟩,
  λ x hx=>by
    obtain⟨kk,cP,rfl⟩:=V x hx;obtain⟨k,rfl⟩:=aa.1 cP
    have hx':d (2*k) (b (2*k))=aF e₁ (O k):=by
      simp[d,show(2*k)%2=0 by omega,show(2*k)/2=k by omega]
    refine⟨g (2*k) (b (2*k)),L _ _,(au _ _).2 ⟨2*k,hx',rfl⟩,λ y' _ h'=> ?_⟩
    obtain⟨j,R,rfl⟩:=(au _ _).1 h';exact(bd j (2*k)).1.1 (R.trans hx'.symm),
  λ y hy=>by
    obtain⟨kk,cP,rfl⟩:=ac y hy;obtain⟨k,rfl⟩:=aa.1 cP
    have hy':g (2*k+1) (b (2*k+1))=aF e₂ (O k):=by
      simp[g,show(2*k+1)/2=k by omega]
    refine⟨d (2*k+1) (b (2*k+1)),K _ _,(au _ _).2 ⟨2*k+1,rfl,hy'⟩,λ x' _ h'=> ?_⟩
    obtain⟨j,rfl,R⟩:=(au _ _).1 h';exact(bd j (2*k+1)).1.2 (R.trans hy'.symm),
  λ _ _ _ _ _ _ _ _ h1 h2=>by
    obtain⟨i,rfl,rfl⟩:=(au _ _).1 h1;obtain⟨j,rfl,rfl⟩:=(au _ _).1 h2;exact(bd i j).2⟩
private lemma rl:∃η:Z,IS true η/\(∀{M:Z},KP M->η∈M)/\(∀U R S A B,aS U R S A B->(SA U R S A B (λ _=>∅
  ) true η↔SI (S.sep λ p=>∃x∈A,∃y∈B,p=I x y) A (rR R A) B (rR R B))):=by
 let m (φ:Z) (v:Set N) (P:(Z->Z->Z->Z->Z->(N->Z)->Prop)):Prop:=IL true φ v/\(∀{M},KP M->φ∈M)/\∀U R S
   A B e,SA U R S A B e true φ↔P U R S A B e
 have oA:∀i,m (i5 i) {i} (λ _ _ _ A _ e=>e i∈A):=λ i=>⟨.predA rfl i,λ h=>(dv h).2.2.2.1 i,λ _ _ _ _
   _ _=>by simp[gP]⟩
 have oB:∀i,m (i6 i) {i} (λ _ _ _ _ B e=>e i∈B):=λ i=>⟨.predB rfl i,λ h=>(dv h).2.2.2.2.1 i,λ _ _ _
   _ _ _=>by simp[gQ]⟩
 have aW:∀i j,m (i3 i j) {i,j} (λ _ R _ _ _ e=>(I (e i) (e j))∈R):=λ i j=>⟨.relR i j,λ h=>(dv h).2.1
   i j,λ _ _ _ _ _ _=>by simp[eW]⟩;have w:∀i j,m (i4 i j) {i,j} (λ _ _ S _ _ e=>(I (e i) (e j))∈S):=
   λ i j=>⟨.relS rfl i j,λ h=>(dv h).2.2.1 i j,λ _ _ _ _ _ _=>by simp[hH]⟩
 have oE:∀i j,m (i7 i j) {i,j} (λ _ _ _ _ _ e=>e i=e j):=λ i j=>⟨.eq i j,λ h=>(dv h).1 i j,λ _ _ _ _
   _ _=>by simp[gq]⟩
 have c:∀{a b H J P Q},m a H P->m b J Q->m (nh a b) (H∪J) (λ U R S A B e=>P U R S A B e/\Q U R S A B
   e):=λ⟨u,l,d⟩ ⟨s,m2,E⟩=>⟨iS u s (bm u) (bm s),λ h=>(dv h).2.2.2.2.2.2.2.2.2.2.1 _ (l h) _ (m2 h),
   λ U R S A B e=>ln.trans (aC (d U R S A B e) (E U R S A B e))⟩
 have r:∀{a b H J P Q},m a H P->m b J Q->m (f7 a b) (H∪J) (λ U R S A B e=>P U R S A B e->Q U R S A B
   e):=λ⟨u,l,d⟩ ⟨s,m2,E⟩=>⟨iV u s,λ h=>(dv h).2.2.2.2.2.2.2.2.2.2.2.2.1 _ (l h) _ (m2 h),λ U R S A B
   e=>(lp u).trans (imp_congr (d U R S A B e) (E U R S A B e))⟩
 have a3:∀{a b H J P Q},m a H P->m b J Q->m (qI a b) (H∪J) (λ U R S A B e=>P U R S A B e↔Q U R S A B
   e):=λ⟨u,l,d⟩ ⟨s,m2,E⟩=>⟨oO u s,λ h=>(dv h).2.2.2.2.2.2.2.2.2.2.2.2.2 _ (l h) _ (m2 h),λ U R S A B
   e=>(r9 u s).trans (iff_congr (d U R S A B e) (E U R S A B e))⟩
 have f:∀i {a v P},m a v P->m (iA i a) (v\{i}) (λ U R S A B e=>∀x∈U,P U R S A B (uP e i x)):=λ i {_
   _ _} ⟨u,l,d⟩=>⟨u.all i,λ h=>(dv h).2.2.2.2.2.2.2.2.2.1 i _ (l h),λ U R S A B e=>d9.trans (f2 λ x
   _=>d U R S A B _)⟩
 have bd:∀i {a v P},m a v P->m (iX i a) (v\{i}) (λ U R S A B e=>∃x∈U,P U R S A B (uP e i x)):=λ i {_
   _ _} ⟨u,l,d⟩=>⟨u.ex i,λ h=>(dv h).2.2.2.2.2.2.2.2.1 i _ (l h),λ U R S A B e=>fy.trans (xC λ x=>aR
   λ _=>d U R S A B _)⟩;have W:∀{a v P},(∀k,k∉v)->m a v P->m a ∅ P:=λ hv ⟨u,l,d⟩=>⟨(
   Set.eq_empty_of_forall_notMem hv)▸u,l,d⟩
 have ac:=W (λ k=>by simp;omega) (f 0 (r (oA 0) (bd 1 (c (c (oB 1) (w 0 1))
  (f 2 (r (c (oB 2) (w 0 2)) (oE 2 1)))))))
 have af:=W (λ k=>by simp;omega) (f 1 (r (oB 1) (bd 0 (c (c (oA 0) (w 0 1))
  (f 2 (r (c (oA 2) (w 2 1)) (oE 2 0)))))))
 have ag:=W (λ k=>by simp) (f 0 (f 1 (f 2 (f 3 (r
  (c (c (c (oA 0) (oA 1)) (c (oB 2) (oB 3))) (c (w 0 2) (w 1 3)))
  (a3 (aW 0 1) (aW 2 3)))))))
 refine⟨nh (nh _ _) _,(by
    unfold IS;convert iS (iS ac.1 af.1 uC uC) ag.1 (by simp) uC using 1;simp),
  λ h=>(dv h).2.2.2.2.2.2.2.2.2.2.1 _ ((dv h).2.2.2.2.2.2.2.2.2.2.1 _ (ac.2.1 h) _ (af.2.1 h)) _ (
   ag.2.1 h),
  λ U R S A B ⟨_,_,_,hAU,hBU⟩=> ?_⟩
 refine((ln.trans (aC (ln.trans (aC (ac.2.2 U R S A B _) (af.2.2 U R S A B _))) (ag.2.2 U R S A B _)
  ))).trans ?_;have g:∀{x y},x∈A->y∈B->(I x y∈S.sep (λ p=>∃a∈A,∃b∈B,p=I a b)↔(I x y)∈S):=λ o q=>⟨λ h
  =>(mS.1 h).1,λ h=>mS.2 ⟨h,_,o,_,q,rfl⟩⟩;have F:∀{X x y},x∈X->y∈X->(I x y∈rR R X↔(I x y)∈R):=λ o q
  =>⟨λ h=>(mS.1 h).1,λ h=>mS.2 ⟨h,_,o,_,q,rfl⟩⟩
 simp only[uS,uN (by omega:(0:N)≠1),uN (by omega:(0:N)≠2),uN (by omega:(0:N)≠3),uN (by omega:(1:N)≠0
  ),uN (by omega:(1:N)≠2),uN (by omega:(1:N)≠3),uN (by omega:(2:N)≠3)]
 exact⟨λ⟨⟨h1,h2⟩,h3⟩=>⟨λ _ h=>(mS.1 h).2,λ x o=>let⟨y,_,⟨q,hs⟩,hu⟩:=h1 x (hAU o) o
    ⟨y,q,(g o q).2 hs,λ y' z t=>hu y' (hBU z) ⟨z,(g o z).1 t⟩⟩,
   λ y q=>let⟨x,_,⟨o,hs⟩,hu⟩:=h2 y (hBU q) q
    ⟨x,o,(g o q).2 hs,λ x' C t=>hu x' (hAU C) ⟨C,(g C q).1 t⟩⟩,
   λ x1 K x2 L y1 T y2 V d E=>(F K L).trans ((h3 x1 (hAU K) x2 (hAU L) y1 (hBU T) y2 (hBU V) ⟨⟨⟨K,L⟩
    ,T,V⟩,(g K T).1 d,(g L V).1 E⟩).trans (F T V).symm)⟩,
  λ⟨_,h1,h2,h3⟩=>⟨⟨λ x _ o=>let⟨y,q,hs,hu⟩:=h1 x o
    ⟨y,hBU q,⟨q,(g o q).1 hs⟩,λ y' _ ⟨z,t⟩=>hu y' z ((g o z).2 t)⟩,
   λ y _ q=>let⟨x,o,hs,hu⟩:=h2 y q
    ⟨x,hAU o,⟨o,(g o q).1 hs⟩,λ x' _ ⟨C,t⟩=>hu x' C ((g C q).2 t)⟩⟩,
   λ x1 _ x2 _ y1 _ y2 _ ⟨⟨⟨K,L⟩,T,V⟩,d,E⟩=>(F K L).symm.trans ((h3 x1 K x2 L y1 T y2 V ((g K T).2 d
    ) ((g L V).2 E)).trans (F T V))⟩⟩
private def oc:aq 3 (λ v=>∃g∈v 0,∃a∈g,∃h∈v 0,∃b∈h,v 0=I a b/\∃i∈a,∃c∈i,∃j∈a,∃d∈j,a=I c d/\∃k∈b,∃e∈k,
 ∃l∈b,∃f∈l,b=I e f/\c=v 1/\e=v 1/\(I d f)∈v 2):=bh 0 (bh 3 (bh 4 (G (dE 5 1) (G (dE 7 1) (D ![6,8,2]
 aJ)))))
private def p3:aq 2 (λ v=>∃b∈v 0,∃a∈b,∃c∈v 0,∃x∈c,v 0=I a x/\a=I (v 1) x):=bh 0 (D ![2,1,3] bx)
private def sj:aq 4 (λ v=>∃e∈v 0,∃a∈e,∃f∈v 0,∃b∈f,v 0=I a b/\∃g∈a,∃c∈g,∃h∈a,∃x∈h,a=I c x/\∃i∈b,∃d∈i,
 ∃j∈b,∃y∈j,b=I d y/\c=v 1/\d=v 2/\(I x y)∈v 3):=bh 0 (bh 4 (bh 5 (G (dE 6 1) (G (dE 8 2) (D ![7,9,3]
 aJ)))))
private lemma jf{α:Y}(bz:RI α)(hc:∀x∈cL α,bK (cL α) x)(ca:∀{δ β:Y},KP (cL δ)->β<δ->cL β∈cL δ):LF α:=
  by
 have c:=bz.1.2.2;have cb:=kW bz ca;have⟨η,c7,cd,bM⟩:=rl;have c8:η∈cL α:=cd c
 refine⟨bz.1,?_⟩;refine⟨η,c8,c7,?_⟩;intro s ac u af cf cg J bk;have⟨v,K⟩:=bF c cf;have⟨w,L⟩:=bF c cg
 constructor
 . intro d6
   have⟨bn,bI,M⟩:=ov c cb v K w L J bk (hc s v) (hc u w) (kQ bz.1 v K w L J bk d6)
   let d:=O 0;let i:=O 1;have bO:d≠i:=λ e=>by cases ao e
   let A:=cm {d} s;let B:=cm {i} u;let U:=A∪B;have az:=b7 c (fQ c (bc c 0)) v
   have aW:=b7 c (fQ c (bc c 1)) w;have d7:=jx c az aW
   let dc:=(cm A A).sep λ q=>∃j l,q=I (I d j) (I d l)/\(I j l)∈ac
   let de:=(cm B B).sep λ q=>∃m o,q=I (I i m) (I i o)/\(I m o)∈af;have df:dc∈cL α:=bD c oc ![d,ac]
    (fC (bc c 0) (fC K e0))
    (b7 c az az) λ _ _=>by
      simp only[aN];exact⟨λ⟨j,l,r,P⟩=>⟨_,_,r,_,_,rfl,_,_,rfl,rfl,rfl,P⟩,λ⟨_,_,r,_,j,F,_,l,h2,bt,bv,P
       ⟩=>⟨j,l,r.trans (by rw[F,h2,bt,bv];rfl),P⟩⟩
   have dj:de∈cL α:=bD c oc ![i,af]
    (fC (bc c 1) (fC L e0))
    (b7 c aW aW) λ _ _=>by
      simp only[aN];exact⟨λ⟨m,o,r,P⟩=>⟨_,_,r,_,_,rfl,_,_,rfl,rfl,rfl,P⟩,λ⟨_,_,r,_,m,F,_,o,h2,bt,bv,P
       ⟩=>⟨m,o,r.trans (by rw[F,h2,bt,bv];rfl),P⟩⟩
   let R:=dc∪de;have d8:=jx c df dj;let S:=(cm A B).sep λ q=>∃x y,q=I (I d x) (I i y)/\(I x y)∈bn
   have ea:S∈cL α:=bD c sj ![d,i,bn]
    (fC (bc c 0) (fC (bc c 1) (fC bI e0))) (b7 c az aW) λ _ _=>by
    simp only[aN];exact⟨λ⟨x,y,r,hs⟩=>⟨_,_,r,_,_,rfl,_,_,rfl,rfl,rfl,hs⟩,λ⟨_,_,r,_,x,F,_,y,h2,bt,bv,
     hs⟩=>⟨x,y,r.trans (by rw[F,h2,bt,bv];rfl),hs⟩⟩
   let f:=(cm A s).sep λ q=>∃x,q=I (I d x) x;let g:=(cm B u).sep λ q=>∃y,q=I (I i y) y
   have eb:f∈cL α:=bD c p3 ![d]
    (fC (bc c 0) e0) (b7 c az v) λ _ _=>by
    simp only[aN];exact⟨λ⟨x,r⟩=>⟨_,x,r,rfl⟩,λ⟨_,x,r,F⟩=>⟨x,r.trans (by rw[F];rfl)⟩⟩
   have ec:g∈cL α:=bD c p3 ![i]
    (fC (bc c 1) e0) (b7 c aW w) λ _ _=>by
    simp only[aN];exact⟨λ⟨y,r⟩=>⟨_,y,r,rfl⟩,λ⟨_,y,r,F⟩=>⟨y,r.trans (by rw[F];rfl)⟩⟩
   have ag:aS U R S A B:=by
    have⟨bV,ci⟩:=dV.1 J.1;refine⟨dV.2 ⟨I d bV,mV.2 (oI (aM.2 ⟨d,by simp,bV,ci,rfl⟩))⟩,λ p hp=> ?_,
     λ p hp=> ?_,λ _ h=>mV.2 (oI h),λ _ h=>mV.2 (oR h)⟩
    . obtain F|h2:=mV.1 hp
      . obtain⟨a,H,b,hb,rfl⟩:=aM.1 (mS.1 F).1
        exact⟨a,mV.2 (oI H),b,mV.2 (oI hb),rfl⟩
      . obtain⟨a,H,b,hb,rfl⟩:=aM.1 (mS.1 h2).1
        exact⟨a,mV.2 (oR H),b,mV.2 (oR hb),rfl⟩
    . obtain⟨a,H,b,hb,rfl⟩:=aM.1 (mS.1 hp).1
      exact⟨a,mV.2 (oI H),b,mV.2 (oR hb),rfl⟩
   have C:∀p,p∈A↔∃x∈s,p=(I d x):=λ p=>by simp[A,aM]
   have E:∀p,p∈B↔∃y∈u,p=(I i y):=λ p=>by simp[B,aM]
   have dl:∀j∈s,∀l∈s,I (I d j) (I d l)∈rR R A↔(I j l)∈ac:=λ j F l h2=>by
    have dp:=(C _).2 ⟨j,F,rfl⟩;have dr:=(C _).2 ⟨l,h2,rfl⟩
    refine⟨λ P=> ?_,λ P=>mS.2 ⟨mV.2 (oI (mS.2 ⟨aM.2 ⟨_,dp,_,dr,rfl⟩,j,l,rfl,P⟩)),_,dp,_,dr,rfl⟩⟩
    obtain hl|hr':=mV.1 (mS.1 P).1
    . have⟨_,_,r,h'⟩:=(mS.1 hl).2
      have⟨e1,e2⟩:=pI.1 r;cases (pI.1 e1).2;cases (pI.1 e2).2;exact h'
    . have⟨_,_,r,_⟩:=(mS.1 hr').2
      exact fE (bO (pI.1 (pI.1 r).1).1)
   have dC:∀m∈u,∀o∈u,I (I i m) (I i o)∈rR R B↔(I m o)∈af:=λ m F o h2=>by
    have dF:=(E _).2 ⟨m,F,rfl⟩;have dG:=(E _).2 ⟨o,h2,rfl⟩
    refine⟨λ P=> ?_,λ P=>mS.2 ⟨mV.2 (oR (mS.2 ⟨aM.2 ⟨_,dF,_,dG,rfl⟩,m,o,rfl,P⟩)),_,dF,_,dG,rfl⟩⟩
    obtain hl|hr':=mV.1 (mS.1 P).1
    . have⟨_,_,r,_⟩:=(mS.1 hl).2
      exact fE (bO (pI.1 (pI.1 r).1).1.symm)
    . have⟨_,_,r,h'⟩:=(mS.1 hr').2
      have⟨e1,e2⟩:=pI.1 r;cases (pI.1 e1).2;cases (pI.1 e2).2;exact h'
   have a2:∀x∈s,∀y∈u,I (I d x) (I i y)∈S.sep (λ p=>∃a∈A,∃b∈B,p=I a b)↔(I x y)∈bn:=λ x hx y hy=>by
    have H:=(C _).2 ⟨x,hx,rfl⟩;have hb:=(E _).2 ⟨y,hy,rfl⟩
    refine⟨λ hs=> ?_,λ hs=>mS.2 ⟨mS.2 ⟨aM.2 ⟨_,H,_,hb,rfl⟩,x,y,rfl,hs⟩,_,H,_,hb,rfl⟩⟩
    have⟨_,_,r,h'⟩:=(mS.1 (mS.1 hs).1).2;have⟨e1,e2⟩:=pI.1 r
    cases (pI.1 e1).2;cases (pI.1 e2).2;exact h'
   have am:∀(t:Z) (D_ V RV:Z) (k:Z),(∀p,p∈D_↔∃z∈V,p=I t z)->k=(cm D_ V).sep (λ q=>∃z,q=I (I t z) z)
     ->(∀au∈V,∀ax∈V,I (I t au) (I t ax)∈rR R D_↔(I au ax)∈RV)->SI k D_ (rR R D_) V RV:=λ t D_ V RV k
     cr hk ef=>by
    subst hk
    refine⟨λ p hp=>by
        obtain⟨a,H,z,hz,rfl⟩:=aM.1 (mS.1 hp).1;exact⟨a,H,z,hz,rfl⟩,
      λ a H=>by
        obtain⟨z,hz,rfl⟩:=(cr a).1 H
        exact⟨z,hz,mS.2 ⟨aM.2 ⟨_,H,z,hz,rfl⟩,z,rfl⟩,λ z' _ h'=>by
          rcases (mS.1 h').2 with ⟨_,r⟩
          exact(pI.1 r).2.trans (pI.1 (pI.1 r).1).2.symm⟩,
      λ z hz=>⟨I t z,(cr _).2 ⟨z,hz,rfl⟩,mS.2 ⟨aM.2 ⟨_,(cr _).2 ⟨z,hz,rfl⟩,z,hz,rfl⟩,z,rfl⟩,λ _ _ h'
       =>by
         rcases (mS.1 h').2 with ⟨_,r⟩
         rw[(pI.1 r).1,(pI.1 r).2]⟩,
      λ _ _ _ _ au cs ax cu F h2=>by
        have⟨_,eg⟩:=(mS.1 F).2;have⟨_,ei⟩:=(mS.1 h2).2;obtain⟨rfl,rfl⟩:=pI.1 eg
        obtain⟨rfl,rfl⟩:=pI.1 ei;exact ef au cs ax cu⟩
   refine⟨U,R,S,A,B,ba c d7 (ba c d8 (ba c ea (ba c az aW))),ag,(bM U R S A B ag).2 ⟨λ p hp=>(mS.1
    hp).2,λ a H=>by
        obtain⟨x,hx,rfl⟩:=(C a).1 H;have⟨y,hy,cz,hu⟩:=M.2.1 x hx
        refine⟨I i y,(E _).2 ⟨y,hy,rfl⟩,(a2 x hx y hy).2 cz,λ b hb h'=> ?_⟩
        obtain⟨y',dO,rfl⟩:=(E b).1 hb;rw[hu y' dO ((a2 x hx y' dO).1 h')],
      λ b hb=>by
        obtain⟨y,hy,rfl⟩:=(E b).1 hb;have⟨x,hx,cz,hu⟩:=M.2.2.1 y hy
        refine⟨I d x,(C _).2 ⟨x,hx,rfl⟩,(a2 x hx y hy).2 cz,λ a H h'=> ?_⟩
        obtain⟨x',dQ,rfl⟩:=(C a).1 H;rw[hu x' dQ ((a2 x' dQ y hy).1 h')],
      λ dS cB dW cF d0 cP d3 c0 c2 c3=>by
        obtain⟨j,Q,rfl⟩:=(C dS).1 cB;obtain⟨l,T,rfl⟩:=(C dW).1 cF;obtain⟨m,W,rfl⟩:=(E d0).1 cP
        obtain⟨o,X,rfl⟩:=(E d3).1 c0;rw[dl j Q l T,dC m W o X]
        exact M.2.2.2 j Q l T m W o X ((a2 j Q m W).1 c2) ((a2 l T o X).1 c3)⟩,
    ⟨f,eb,am d A s ac f C rfl dl⟩,
    ⟨g,ec,am i B u af g E rfl dC⟩⟩
 . rintro⟨U,R,S,A,B,_,ag,d4,⟨f,_,hf⟩,⟨g,_,hg⟩⟩
   have ek:=(bM U R S A B ag).1 d4;have⟨f',el⟩:=oL hf;have⟨et,c4⟩:=lm el ek;have⟨eu,c5⟩:=lm c4 hg
   exact kh α c5
private structure hJ{A:Type*}(r:A->A->Prop):Prop where
 irrefl:∀x,¬r x x
 trans:∀{x y z},r x y->r y z->r x z
 total:∀{x y},x≠y->r x y\/r y x
private lemma hJ.asymm {A:Type*}{r:A->A->Prop}(h:hJ r){x y:A}(a:r x y)(b:r y x):False:=h.irrefl x (
 h.trans a b)
private structure rK{A:Type*}(r:A->A->Prop):Prop where
 slo:hJ r
 cnt:CT A
 ne:Nonempty A
 noMin:∀x,∃y,r y x
 noMax:∀x,∃y,r x y
 dense:∀{x y},r x y->∃z,r x z/\r z y
private lemma tR{A B:Type 1}{i:A->A->Prop}{j:B->B->Prop}(d:rK i)(f:rK j):∃e:A≃ B,∀x y,i x y↔j (e x)
  (e y):=by
 let mk:∀{T:Type 1} {r:T->T->Prop},rK r->LinearOrder T:=λ{T r} hr=>
  let le (x y:T):Prop:=r x y\/x=y;
  let h (x y:T):Decidable (le x y):=pD _;
  let k:DecidableEq T:=λ _ _=>pD _;
  let l (x y:T):Decidable (r x y):=pD _;
  let m:PartialOrder T:= @PartialOrder.mk T (@Preorder.mk T ⟨le⟩ ⟨r⟩ (λ _=>oR rfl)
   (λ _ _ _ a b=>a.elim (λ x=>oI (b.elim (hr.slo.trans x) λ e=>e▸x)) λ e=>e▸b)
   λ _ _=>⟨λ a=>⟨oI a,λ b=>b.elim (hr.slo.asymm a) λ e=>hr.slo.irrefl _ (e▸a)⟩,λ⟨a,b⟩=>a.elim id λ e
    =>(b (oR e.symm)).elim⟩)
   λ _ _ a b=>a.elim (λ x=>b.elim (λ y=>(hr.slo.asymm x y).elim) Eq.symm) id
  @LinearOrder.mk T m ⟨λ a b=> @ite _ (le a b) (h a b) a b⟩ ⟨λ a b=> @ite _ (le a b) (h a b) b a⟩ ⟨
   λ a b=> @compareOfLessAndEq T a b ⟨r⟩ (l a b) k⟩ (λ x y=>(cE (x=y)).elim (oI∘oR) λ ne=>(
   hr.slo.total ne).imp oI oI) h k l (λ _ _=>rfl) (λ _ _=>rfl) (λ _ _=>rfl)
 let c:=mk d;let g:=mk f
 obtain⟨e⟩:= @Order.iso_of_countable_dense A B c g d.cnt (@DenselyOrdered.mk A c.toLT λ _ _=>d.dense
  ) (@NoMinOrder.mk A c.toLT d.noMin) (@NoMaxOrder.mk A c.toLT d.noMax) d.ne f.cnt (@
  DenselyOrdered.mk B g.toLT λ _ _=>f.dense) (@NoMinOrder.mk B g.toLT f.noMin) (@NoMaxOrder.mk B
  g.toLT f.noMax) f.ne
 exact⟨e.toEquiv,λ x y=>(@OrderIso.lt_iff_lt A B c.toPreorder g.toPreorder e x y).symm⟩
private structure gT{A:Type*}(r:A->A->Prop)(bot:A):Prop where
 slo:hJ r
 bot_lt:∀x,x≠bot->r bot x
 tail:rK (λ x y:{a:A//a≠bot}=>r x.1 y.1)
private lemma qN{A B:Type 1}{m:A->A->Prop}{o:B->B->Prop}{a:A}{c:B}(j:gT m a)(k:gT o c):∃e:A≃ B,∀x y,
  m x y↔o (e x) (e y):=by
 have⟨i,l⟩:=tR j.tail k.tail;let d:A->B:=λ x=> @dite _ (x=a) (pD _) (λ _=>c) (λ f=>(i ⟨x,f⟩).1)
 let b:B->A:=λ y=> @dite _ (y=c) (pD _) (λ _=>a) (λ g=>(i.symm ⟨y,g⟩).1)
 refine⟨⟨d,b,λ x=>by
    by_cases f:x=a
    . subst x;simp only[d,b,↓reduceDIte]
    . simp only[d,d2 f,b,d2 (i ⟨x,f⟩).2];exact cA sW (i.symm_apply_apply ⟨x,f⟩),
   λ y=>by
    by_cases g:y=c
    . subst y;simp only[b,d,↓reduceDIte]
    . simp only[b,d2 g,d,d2 (i.symm ⟨y,g⟩).2];exact cA sW (i.apply_symm_apply ⟨y,g⟩)⟩,
   λ x y=> ?_⟩
 dsimp only[Equiv.coe_fn_mk,d]
 by_cases f:x=a<;>by_cases g:y=a
 . subst f;subst g;simp[j.slo.irrefl,k.slo.irrefl]
 . subst f;simp only[d2 g]
   exact⟨λ _=>k.bot_lt _ (i ⟨y,g⟩).2,λ _=>j.bot_lt y g⟩
 . subst g;simp only[d2 f,]
   exact⟨λ h=>fE (j.slo.asymm h (j.bot_lt x f)),λ h=>fE (k.slo.asymm h (k.bot_lt _ (i ⟨x,f⟩).2))⟩
 . simp only[d2 f,d2 g];exact l ⟨x,f⟩ ⟨y,g⟩
private def oW{A B:Type*}(a:A->A->Prop)(b:B->B->Prop)(p q:A×B):Prop:=a p.1 q.1\/(p.1=q.1/\b p.2 q.2)
private lemma pQ{A B:Type*}{M:A->A->Prop}{L:B->B->Prop}{d:A}{c:B}(w:gT M d)(i:gT L c):gT (oW M L) (d
  ,c):=by
 have l:hJ (oW M L):=⟨λ⟨x,y⟩ h=>h.elim (w.slo.irrefl x) λ⟨_,o⟩=>i.slo.irrefl y o,λ s o=>by
     rcases s with l1_|⟨e1,l1_⟩<;>rcases o with l2_|⟨e2,l2_⟩
     . exact oI (w.slo.trans l1_ l2_)
     . exact oI (e2▸l1_)
     . exact oI (e1.symm▸l2_)
     . exact oR ⟨e1.trans e2,i.slo.trans l1_ l2_⟩,
   λ{p q} j=>by
     by_cases s:p.1=q.1
     . have o:p.2≠q.2:=λ o=>j (pX s o)
       exact(i.slo.total o).imp (λ h=>oR ⟨s,h⟩) (λ h=>oR ⟨s.symm,h⟩)
     . exact(w.slo.total s).imp oI oI⟩
 have R:CT A:=by
  have:=w.tail.cnt
  let f:A->Option {a:A//a≠d}:=λ a=> @dite _ (a=d) (pD _) (λ _=>none) (λ h=>some ⟨a,h⟩)
  refine iC (f:=f) λ x y h=> ?_
  by_cases r:x=d<;>by_cases t:y=d<;>simp[f,r,t] at h
  . exact r.trans t.symm
  . exact h
 have T:CT B:=by
  have:=i.tail.cnt
  let f:B->Option {b:B//b≠c}:=λ b=> @dite _ (b=c) (pD _) (λ _=>none) (λ h=>some ⟨b,h⟩)
  refine iC (f:=f) λ x y h=> ?_
  by_cases r:x=c<;>by_cases t:y=c<;>simp[f,r,t] at h
  . exact r.trans t.symm
  . exact h
 refine⟨l,λ⟨x,y⟩ j=>by
    by_cases r:x=d
    . subst r;exact oR ⟨rfl,i.bot_lt y λ t=>j (by rw[t])⟩
    . exact oI (w.bot_lt x r),
  ⟨⟨λ u h=>l.irrefl u.1 h,λ s o=>l.trans s o,λ j=>l.total λ h=>j (sX h)⟩,iI,⟨⟨((cI w.tail.ne).1,c),
   λ h=>(cI w.tail.ne).2 (pJ h).1⟩⟩,λ⟨⟨x,y⟩,j⟩=>by
     by_cases r:x=d
     . subst x
       have t:y≠c:=λ h=>j (by rw[h]);have⟨⟨z,g⟩,k⟩:=i.tail.noMin ⟨y,t⟩
       exact⟨⟨(d,z),λ h=>g (pJ h).2⟩,oR ⟨rfl,k⟩⟩
     . have⟨⟨E,F⟩,k⟩:=w.tail.noMin ⟨x,r⟩
       exact⟨⟨(E,c),λ h=>F (pJ h).1⟩,oI k⟩,
   λ⟨⟨x,y⟩,_⟩=>by
     by_cases r:x=d
     . subst r;let E:=cI w.tail.ne
       exact⟨⟨(E.1,c),λ h=>E.2 (pJ h).1⟩,oI (w.bot_lt E.1 E.2)⟩
     . have⟨⟨E,F⟩,k⟩:=w.tail.noMax ⟨x,r⟩
       exact⟨⟨(E,c),λ h=>F (pJ h).1⟩,oI k⟩,
   λ{u v} k=>by
     have⟨⟨C,e⟩,U⟩:=u;have⟨⟨Q,m⟩,_⟩:=v;obtain hl|⟨rfl,hl⟩:=k
     . have g:∃z,z≠c/\L e z:=by
         by_cases t:e=c
         . subst t;let J:=cI i.tail.ne
           exact⟨J.1,J.2,i.bot_lt J.1 J.2⟩
         . have⟨⟨J,P⟩,S⟩:=i.tail.noMax ⟨e,t⟩;exact⟨J,P,S⟩
       have⟨z,g,s⟩:=g;exact⟨⟨(C,z),λ h=>g (pJ h).2⟩,oR ⟨rfl,s⟩,oI hl⟩
     . by_cases K:e=c
       . subst e
         have H:m≠c:=λ h=>i.slo.irrefl c (h▸hl);have⟨⟨z,g⟩,o⟩:=i.tail.noMin ⟨m,H⟩
         exact⟨⟨(C,z),λ h=>g (pJ h).2⟩,oR ⟨rfl,i.bot_lt z g⟩,oR ⟨rfl,o⟩⟩
       . have H:m≠c:=λ h=>i.slo.asymm hl (h▸i.bot_lt e K)
         have⟨⟨z,g⟩,s,o⟩:=i.tail.dense (x:=⟨e,K⟩) (y:=⟨m,H⟩) hl
         exact⟨⟨(C,z),λ h=>g (pJ h).2⟩,oR ⟨rfl,s⟩,oR ⟨rfl,o⟩⟩⟩⟩
private def gu{L:Type*}(r:L->L->Prop):L0 (L×N)->Prop
 |[]=>True
 |(a,m)::t=>0<m/\(∀p∈t,r p.1 a)/\gu r t
private def ee{L:Type*}(r:L->L->Prop):L0 (L×N)->L0 (L×N)->Prop
 |[],[]=>False
 |[],_::_=>True
 |_::_,[]=>False
 |(a,m)::s,(b,n)::t=>r a b\/(a=b/\m<n)\/(a=b/\m=n/\ee r s t)
private lemma ty{L:Type*}{r:L->L->Prop}(j:hJ r):hJ (ee r):=by
 refine⟨λ l=> ?_,λ{u v w}=> ?_,λ{u v}=> ?_⟩
 . induction l with
   |nil=>simp[ee]
   |cons p t f=>
    have⟨a,m⟩:=p;simp only[ee];rintro(h|⟨_,h⟩|⟨_,_,h⟩)
    . exact j.irrefl a h
    . exact Nat.lt_irrefl m h
    . exact f h
 . induction u generalizing v w with
   |nil=>
    cases v<;>cases w<;>simp[ee]
   |cons p s f=>
    have⟨a,m⟩:=p;cases v with
    |nil=>simp[ee]
    |cons q t=>
     have⟨b,n⟩:=q;cases w with
     |nil=>simp[ee]
     |cons o x=>
       have⟨c,k⟩:=o;simp only[ee]
       rintro(d|⟨rfl,d⟩|⟨rfl,rfl,d⟩) (e|⟨rfl,e⟩|⟨rfl,rfl,e⟩)
       . exact oI (j.trans d e)
       . exact oI d
       . exact oI d
       . exact oI e
       . exact oR (oI ⟨rfl,Nat.lt_trans d e⟩)
       . exact oR (oI ⟨rfl,d⟩)
       . exact oI e
       . exact oR (oI ⟨rfl,e⟩)
       . exact oR (oR ⟨rfl,rfl,f d e⟩)
 . induction u generalizing v with
   |nil=>cases v with|nil=>intro h;exact fE (h rfl)|cons=>simp[ee]
   |cons p s f=>
    have⟨a,m⟩:=p;cases v with
    |nil=>simp[ee]
    |cons q t=>
     have⟨b,n⟩:=q;intro hne;simp only[ee]
     by_cases g:a=b
     . subst g
       by_cases i:m=n
       . subst i
         exact(f λ h=>hne (by rw[h])).imp (λ h=>oR (oR ⟨rfl,rfl,h⟩)) (λ h=>oR (oR ⟨rfl,rfl,h⟩))
       . exact(Nat.lt_or_gt_of_ne i).imp (λ h=>oR (oI ⟨rfl,h⟩)) (λ h=>oR (oI ⟨rfl,h⟩))
     . exact(j.total g).imp oI oI
private lemma jN{J:Type*}{r:J->J->Prop}(L:hJ r)(bd:CT J)(X:Nonempty J)(f:∀x,∃y,r y x):gT (λ u v:{l:
  L0 (J×N)//gu r l}=>ee r u.1 v.1) ⟨[],trivial⟩:=by
 have Q:=ty L
 have B:∀l:L0 (J×N),gu r l->∀a:J,(∀p∈l,r p.1 a)->∃c:J,r c a/\gu r (l++[(c,1)])/\(∀p∈l++[(c,1)],r p.1
  a)/\ee r l (l++[(c,1)]):=by
  intro l;induction l with
  |nil=>
    intro _ a _;have⟨c,hc⟩:=f a;exact⟨c,hc,⟨o1,λ _ h=>fE (lN h),trivial⟩,by simpa using hc,trivial⟩
  |cons p t ih=>
    have⟨b,m⟩:=p;rintro⟨R,o,af⟩ a hba;have⟨c,ag,z,F,j⟩:=ih af b o;have hb:r b a:=hba (b,m) l0
    exact⟨c,L.trans ag hb,⟨R,F,z⟩,λ q C=>by
        obtain rfl|hq':=lK.1 C
        . exact hb
        . exact L.trans (F q hq') hb,
      oR (oR ⟨rfl,rfl,j⟩)⟩
 have au:∀u v:L0 (J×N),gu r u->gu r v->u≠[]->ee r u v->∃w:L0 (J×N),gu r w/\(∀a,(∀p∈u,r p.1 a)->(∀p∈v
  ,r p.1 a)->∀p∈w,r p.1 a)/\w≠[]/\ee r u w/\ee r w v:=by
  intro u;induction u with
  |nil=>intro _ _ _ h;exact fE (h rfl)
  |cons p s ih=>
    have⟨a,m⟩:=p;intro v hu hv _ j;obtain _|⟨⟨b,n⟩,t⟩:=v
    . exact fE j
    have⟨R,E,M⟩:=hu;have⟨hn,o,ax⟩:=hv;obtain hab|⟨rfl,hmn⟩|⟨rfl,rfl,hst⟩:=j
    . refine⟨(a,m+1)::s,⟨by omega,E,M⟩,λ d i _ q C=> ?_,c1 _ _,oR (oI ⟨rfl,by omega⟩),oI hab⟩
      obtain rfl|hqs:=lK.1 C
      . exact i (a,m) l0
      . exact i q (qk _ hqs)
    . have⟨c,_,z,H,S⟩:=B s M a E
      refine⟨(a,m)::(s++[(c,1)]),⟨R,H,z⟩,λ d i _ q C=> ?_,c1 _ _,oR (oR ⟨rfl,rfl,S⟩),oR (oI ⟨rfl,hmn
       ⟩)⟩;have g:=i (a,m) l0;obtain rfl|hq':=lK.1 C
      . exact g
      . exact L.trans (H q hq') g
    . obtain _|⟨p',s'⟩:=s
      . obtain _|⟨⟨c,k⟩,t'⟩:=t
        . exact fE hst
        have⟨c',T⟩:=f c;have aW:r c a:=o (c,k) l0;have K:r c' a:=L.trans T aW
        refine⟨[(a,m),(c',1)],⟨R,by simpa using K,o1,by simp,trivial⟩,λ d i _ q C=> ?_,c1 _ _,oR (oR
         ⟨rfl,rfl,trivial⟩),oR (oR ⟨rfl,rfl,oI T⟩)⟩;have g:=i (a,m) l0
        obtain rfl|rfl:=(by simpa using C:q=(a,m)\/q=(c',1))
        . exact g
        . exact L.trans K g
      . obtain⟨w,hw,U,_,i,P⟩:=ih t M ax (c1 _ _) hst
        refine⟨(a,m)::w,⟨R,U a E o,hw⟩,λ d a1 bv q C=> ?_,c1 _ _,oR (oR ⟨rfl,rfl,i⟩),oR (oR ⟨rfl,rfl
         ,P⟩)⟩;have g:=a1 (a,m) l0;obtain rfl|hqw:=lK.1 C
        . exact g
        . exact L.trans (U a E o q hqw) g
 let V:=cI X
 refine⟨⟨λ u=>Q.irrefl u.1,λ i P=>Q.trans i P,λ h=>Q.total λ e=>h (sX e)⟩,λ⟨l,_⟩ h=>by
  cases l with|nil=>exact fE (h rfl)|cons=>trivial,
  ⟨⟨λ u=>Q.irrefl u.1.1,λ i P=>Q.trans i P,λ h=>Q.total λ e=>h (sX (sX e))⟩,iI,⟨⟨⟨[(V,1)],o1,by simp
   ,trivial⟩,λ h=>by cases cA sW h⟩⟩,λ⟨⟨l,hl⟩,A⟩=>by
     obtain _|⟨⟨a,m⟩,s⟩:=l
     . exact fE (A rfl)
     have⟨a',a3⟩:=f a;exact⟨⟨⟨[(a',1)],o1,by simp,trivial⟩,λ h=>by cases cA sW h⟩,oI a3⟩,
   λ⟨⟨l,hl⟩,A⟩=>by
     obtain _|⟨⟨a,m⟩,s⟩:=l
     . exact fE (A rfl)
     exact⟨⟨⟨(a,m+1)::s,by omega,hl.2.1,hl.2.2⟩,λ h=>by cases cA sW h⟩,oR (oI ⟨rfl,by omega⟩)⟩,
   λ{u v} j=>by
     have⟨w,hw,_,W,i,P⟩:=au u.1.1 v.1.1 u.1.2 v.1.2 (λ h=>u.2 (sX h)) j
     exact⟨⟨⟨w,hw⟩,λ h=>W (cA sW h)⟩,i,P⟩⟩⟩
private lemma ro{L:Type*}{r:L->L->Prop}(hr:hJ r):let H:={x:L//Acc r x}
  let J:={x:L//¬Acc r x}
  ∃e:{l:L0 (L×N)//gu r l}≃{l:L0 (J×N)//gu (λ a b:J=>r a.1 b.1) l}×{l:L0 (H×N)//gu (λ a b:H=>r a.1
    b.1) l},∀u v,ee r u.1 v.1↔oW (λ a b=>ee (λ x y:J=>r x.1 y.1) a.1 b.1) (λ a b=>ee (λ x y:H=>r x.1
    y.1) a.1 b.1) (e u) (e v):=by
 intro H J
 have C:∀(i:H) (j:J),r i.1 j.1:=λ i j=>bC λ hn=>j.2 (by
     obtain h|h:=hr.total (λ B:i.1=j.1=>j.2 (B▸i.2))
     . exact fE (hn h)
     . exact i.2.inv h)
 let d:L0 (J×N)->L0 (L×N):=List.map λ p=>(p.1.1,p.2)
 let f:L0 (H×N)->L0 (L×N):=List.map λ p=>(p.1.1,p.2)
 have E:∀(u:L0 (J×N)) (v:L0 (H×N)),gu (λ a b:J=>r a.1 b.1) u->gu (λ a b:H=>r a.1 b.1) v->gu r (d u++
  f v):=by
  intro u;induction u with
  |nil=>
   intro v _ S;induction v with
   |nil=>trivial
   |cons q t K=>
     have⟨i,m⟩:=q;have⟨hm,au,ax⟩:=S;refine⟨hm,λ p hp=> ?_,K ax⟩
     obtain⟨q',az,rfl⟩:=u5.1 hp;exact au q' az
  |cons p s K=>
   have⟨j,m⟩:=p;intro v ⟨hm,hjs,hsu⟩ S;refine⟨hm,λ q hq=> ?_,K v hsu S⟩
   obtain T|U:=List.mem_append.1 hq
   . obtain⟨p',aZ,rfl⟩:=u5.1 T;exact hjs p' aZ
   . obtain⟨p',_,rfl⟩:=u5.1 U;exact C p'.1 j
 have c:∀l:L0 (L×N),gu r l->∃(u:{l:L0 (J×N)//gu (λ a b:J=>r a.1 b.1) l}) (v:{l:L0 (H×N)//gu (λ a b:H
   =>r a.1 b.1) l}),d u.1++f v.1=l:=by
  intro l;induction l with
  |nil=>intro _;exact⟨⟨[],trivial⟩,⟨[],trivial⟩,rfl⟩
  |cons p t K=>
   have⟨a,m⟩:=p;rintro⟨hm,V,a1⟩;obtain⟨⟨u,hu⟩,⟨v,S⟩,F⟩:=K a1
   by_cases ha:Acc r a
   . have bd:u=[]:=by
       cases u with
       |nil=>rfl
       |cons q u'=>
         have bk:r q.1.1 a:=V (q.1.1,q.2) (F▸l0);exact fE (q.1.2 (ha.inv bk))
     subst bd
     refine⟨⟨[],trivial⟩,⟨(⟨a,ha⟩,m)::v,hm,λ q hq=> ?_,S⟩,by
       simp[d,f] at F⊢;exact F⟩
     exact V (q.1.1,q.2) (F▸u5.2 ⟨q,hq,rfl⟩)
   . refine⟨⟨(⟨a,ha⟩,m)::u,hm,λ q hq=> ?_,hu⟩,⟨v,S⟩,by
       simp[d,f,<-F]⟩
     exact V (q.1.1,q.2) (F▸List.mem_append_left _ (u5.2 ⟨q,hq,rfl⟩))
 have M:∀z o w v₂,d z++f o=d w++f v₂->z=w/\o=v₂:=by
  intro z;induction z with
  |nil=>
   intro o w v₂ h;cases w with
   |nil=>
     refine⟨rfl,List.map_injective_iff.2 (λ a b B=> ?_) h⟩;have⟨T,U⟩:=pJ B;exact pX (sX T) U
   |cons k A=>
     cases o with
     |nil=>simp[d,f] at h
     |cons g W=>
       have B:=(pJ (List.cons.inj h).1).1;exact fE (k.1.2 (B▸g.1.2))
  |cons g P K=>
   intro o w v₂ h;cases w with
   |nil=>
     cases v₂ with
     |nil=>simp[d,f] at h
     |cons k X=>
       have B:=(pJ (List.cons.inj h).1).1;exact fE (g.1.2 (B.symm▸k.1.2))
   |cons bt A=>
     simp only[d,mC,u6,List.cons.injEq,Prod.mk.injEq] at h;obtain⟨rfl,rfl⟩:=K o A v₂ h.2
     exact⟨by rw[pX (sX h.1.1) h.1.2],rfl⟩
 have R:∀z o w v₂,ee r (d z++f o) (d w++f v₂)↔ee (λ x y:J=>r x.1 y.1) z w\/(z=w/\ee (λ x y:H=>r x.1
  y.1) o v₂):=by
  intro z;induction z with
  |nil=>
   intro o w v₂;cases w with
   |nil=>
     simp only[d,u7,u8,ee,uV,uO]
     induction o generalizing v₂ with
     |nil=>cases v₂<;>simp[f,ee]
     |cons a s K=>
       cases v₂ with
       |nil=>simp[f,ee]
       |cons b t=>
         simp only[f,mC,ee,K t];exact or_congr_right (or_congr (aK λ _=>q0.symm) (aK λ _=>q0.symm))
   |cons k A=>
     simp only[d,u7,u8,mC,u6,ee,reduceCtorEq,uL,uU,iff_true];cases o with
     |nil=>trivial
     |cons g W=>exact oI (C g.1 k.1)
  |cons g P K=>
   intro o w v₂;cases w with
   |nil=>
     simp only[d,u7,u8,mC,u6,ee,reduceCtorEq,uL,or_self,uR];cases v₂ with
     |nil=>simp[f,ee]
     |cons k X=>
       simp only[f,mC,ee];rintro(h|⟨B,_⟩|⟨B,_⟩)
       . exact hr.asymm h (C k.1 g.1)
       . exact g.1.2 (B▸k.1.2)
       . exact g.1.2 (B▸k.1.2)
   |cons k A=>
     simp only[d,mC,u6,ee]
     by_cases B:g=k
     . subst B
       simp only[hr.irrefl g.1.1,lF g.2,and_false,uO,uV,List.cons.injEq];exact K o A v₂
     . have T:¬(g.1.1=k.1.1/\g.2=k.2):=λ⟨Q,e2⟩=>B (pX (sX Q) e2)
       have U:¬(g.1=k.1/\g.2=k.2):=λ⟨Q,e2⟩=>B (pX Q e2)
       have h3:g::P≠k::A:=λ h=>B (List.cons.inj h).1;constructor
       . rintro(h|⟨Q,hl⟩|⟨Q,e2,_⟩)
         . exact oI (oI h)
         . exact oI (oR (oI ⟨sX Q,hl⟩))
         . exact fE (T ⟨Q,e2⟩)
       . rintro((h|⟨Q,hl⟩|⟨Q,e2,_⟩)|⟨e,_⟩)
         . exact oI h
         . exact oR (oI ⟨cA sW Q,hl⟩)
         . exact fE (U ⟨Q,e2⟩)
         . exact fE (h3 e)
 refine⟨⟨λ x=>
   let e:=c x.1 x.2
   (cH e,cH (cS e)),
  λ p=>⟨d p.1.1++f p.2.1,E p.1.1 p.2.1 p.1.2 p.2.2⟩,
  λ x=>sX (cS (cS (c x.1 x.2))),
  λ⟨u,v⟩=>by
   have hs:=cS (cS
     (c (d u.1++f v.1) (E u.1 v.1 u.2 v.2)))
   obtain⟨T,U⟩:=M _ _ u.1 v.1 hs;exact pX (sX T) (sX U)⟩,λ u v=>by
  have hu:=cS (cS (c u.1 u.2));have S:=cS (cS (c v.1 v.2));dsimp only[Equiv.coe_fn_mk,oW]
  have h0:=R (cH (c u.1 u.2)).1 (cH (cS (c u.1 u.2))).1 (cH (c v.1 v.2)).1 (cH (cS (c v.1 v.2))).1
  rw[hu,S] at h0;exact h0.trans (or_congr_right (aK λ _=>q0.symm))⟩
private lemma m7{Q L:Type 1}{E:Q->Q->Prop}{k:Q}{c:L->L->Prop}(H:gT E k)(z:hJ c)(m:CT L)(o:¬
  WellFounded c):∃e:{l:L0 (L×N)//gu c l}≃ Q×{l:L0 (L×N)//gu c l},∀u v,ee c u.1 v.1↔oW E (λ a b=>ee c
  a.1 b.1) (e u) (e v):=by
 let R:={x:L//Acc c x};let J:={x:L//¬Acc c x};have s:Nonempty J:=bC λ h=>o ⟨λ x=>bC λ K=>h ⟨⟨x,K⟩⟩⟩
 have f:∀x:J,∃y:J,c y.1 x.1:=λ x=>bC λ h=>x.2 (aI x.1 λ y M=>bC λ A=>h ⟨⟨y,A⟩,M⟩)
 have t:=jN (J:=J) (r:=λ a b:J=>c a.1 b.1)
   ⟨λ x=>z.irrefl x.1,λ g i=>z.trans g i,λ h=>z.total λ e=>h (sX e)⟩ (@Subtype.countable L m _) s f
 have⟨j,B⟩:=qN t (pQ H t);have⟨d,w⟩:=ro z
 refine⟨⟨λ x=>let p:=d x;let q:=j p.1;(q.1,d.symm (q.2,p.2)),λ⟨q,x⟩=>let p:=d x;d.symm (j.symm (q,
  p.1),p.2),λ x=>by
   simp,
   λ⟨q,x⟩=>by simp⟩,λ u v=> ?_⟩
 dsimp only[Equiv.coe_fn_mk];rw[w u v,oW,B (d u).1 (d v).1,oW]
 conv_rhs=>rw[oW,w (d.symm _) (d.symm _),eY,eY,oW]
 constructor
 . rintro((g|⟨g,i⟩)|⟨P,C⟩)
   . exact oI g
   . exact oR ⟨g,oI i⟩
   . have F:j (d u).1=j (d v).1:=cA j P
     exact oR ⟨(pJ F).1,oR ⟨(pJ F).2,C⟩⟩
 . rintro(g|⟨g,i|⟨i,C⟩⟩)
   . exact oI (oI g)
   . exact oI (oR ⟨g,i⟩)
   . exact oR ⟨j.injective (pX g i),C⟩
private lemma rM{L:Type*}{r:L->L->Prop}(i:WellFounded r):WellFounded (λ u v:{l:L0 (L×N)//gu r l}=>ee
 r u.1 v.1):=by
 let R:=λ u v:{l:L0 (L×N)//gu r l}=>ee r u.1 v.1
 have b:Acc R ⟨[],trivial⟩:=aI _ λ⟨y,_⟩ hy=>by cases y<;>simp[R,ee] at hy
 have main:∀a:L,∀m:N,∀s:{l:L0 (L×N)//gu r l},∀(h:gu r ((a,m)::s.1)),Acc R ⟨(a,m)::s.1,h⟩:=by
  intro a;induction a using i.induction with|h a g=>
  have d:∀s:{l:L0 (L×N)//gu r l},(∀p∈s.1,r p.1 a)->Acc R s:=by
   rintro⟨_|⟨⟨c,k⟩,t⟩,w⟩ hlt
   . exact b
   . exact g c (hlt (c,k) l0) k ⟨t,w.2.2⟩ w
  intro m;induction m using s0 with
  |ind m j=>
   intro s h;have e:Acc R s:=d s h.2.1
   induction e with
   |intro s _ o=>
    refine aI _ λ⟨u,f⟩ hlt=> ?_;cases u with
    |nil=>exact b
    |cons q t=>
     have⟨c,k⟩:=q;obtain hca|⟨rfl,hkm⟩|⟨rfl,rfl,hts⟩:=hlt
     . exact g c hca k ⟨t,f.2.2⟩ f
     . exact j k hkm ⟨t,f.2.2⟩ f
     . exact o ⟨t,f.2.2⟩ hts ⟨h.1,f.2.1,f.2.2⟩
 refine⟨λ⟨l,x⟩=> ?_⟩;cases l with
 |nil=>exact b
 |cons p t=>exact main p.1 p.2 ⟨t,x.2.2⟩ x
private def f8{A:Z}(l:L0 {z//z∈A}):Z:=a9 (O l.length) λ k=> @dite _ (aT k< l.length) (pD _) (λ h=>(
 l[aT k]'h).1) (λ _=>∅)
private lemma fk{A:Z}(l:L0 {z//z∈A}):av (f8 l) (O l.length):=ab _ _
private lemma jW{A:Z}(l:L0 {z//z∈A}){i}(a:i< l.length):aF (f8 l) (O i)=(l[i]'a).1:=by
 unfold f8;rw[ah _ (ai.2 a),ae,d1 a]
private lemma jI{A:Z}(l:L0 {z//z∈A})(i:N)(z:Z):I (O i) z∈f8 l↔∃h:i< l.length,(l[i]'h).1=z:=by
 have c:=fk l;refine⟨λ d=> ?_,λ⟨b,e⟩=> ?_⟩
 . obtain⟨_,_,a,f,_,_,g⟩:=c.1 _ d
   have b:i< l.length:=ai.1 ((pI.1 g).1▸f);exact⟨b,(jW l b).symm.trans ((aX c (ai.2 b)).2 d)⟩
 . rw[<-e,<-jW l b];exact a5 c (ai.2 b)
private def p4(A:Z):L0 {z//z∈A}≃{s//s∈dK A}:=eB (λ l=>⟨f8 l,cx.2 ⟨l.length,ak.2 ⟨fk l,λ k d=>by
    obtain⟨i,c,rfl⟩:=aG.1 d;rw[jW l c];exact(l[i]'c).2⟩⟩⟩)
 ⟨λ a b j=>by
   have f:f8 a=f8 b:=sJ j;refine xG (dw (fk a) (f▸fk b)) λ i g r=>sX ?_
   have m:(O i).pair (a[i]'g).1∈f8 b:=f▸(jI a i _).2 ⟨g,rfl⟩;exact((jI b i _).1 m).2.symm,
  λ⟨s,o⟩=>by
   have⟨n,e⟩:=cx.1 o;have⟨p,q⟩:=ak.1 e;let l:L0 {z//z∈A}:=oF λ i:F0 n=>⟨aF s (O i.1),q _ (ai.2 i.2)⟩
   have h:l.length=n:=List.length_ofFn;refine⟨l,sX (bA (h▸fk l) p λ k d=> ?_)⟩
   obtain⟨i,c,rfl⟩:=aG.1 d;rw[jW l (h.symm▸c)];simp[l]⟩
private def nT(d s t:Z):Prop:=(t⊆s/\t≠s)\/∃i∈d,∃a∈d,∃b∈d,I i a∈s/\(I i b)∈t/\a∈b/\∀j∈i,∀c∈d,I j c∈s
 ->(I j c)∈t
private def rN:=dI 3 (dZ ((D ![2,1] dq).conj (dE 2 1).neg) (dX 0 (dX 0 (dX 0 (G (D ![3,4,1] aJ) (G (
 D ![3,5,2] aJ) (G (dM 4 5) (dA 3 (dA 0 ((D ![6,7,1] aJ).imp (D ![6,7,2] aJ)))))))))))
private def p5(S:Z):Z:=(cm S S).sep λ p=>∃x∈S,∃y∈S,p=I x y/\nT al x y
private def rO:=dI 3 (dX 1 (dX 1 (G (D ![0,3,4] bx) (D ![2,3,4] rN))))
private lemma oX{M S:Z}(h:KP M)(a:S∈M):p5 S∈M:=bD h rO ![S,al] (fC a (fC (a7 h) e0)) (b7 h a a) λ _
  _=>iR
private lemma gJ{S x y:Z}:I x y∈p5 S↔x∈S/\y∈S/\nT al x y:=by
 simp only[p5,mS,aM,pI]
 exact⟨λ⟨_,_,a,_,b,⟨c,d⟩,h⟩=>⟨c▸a,d▸b,c▸d▸h⟩,λ⟨a,b,h⟩=>⟨⟨x,a,y,b,rfl,rfl⟩,x,a,y,b,⟨rfl,rfl⟩,h⟩⟩
private def f9:L0 N->L0 N->Prop
 |[],[]=>False
 |_::_,[]=>True
 |[],_::_=>False
 |a::s,b::t=>a<b\/(a=b/\f9 s t)
private lemma k9:hJ f9:=⟨λ l=>by
   induction l with|nil=>simp[f9]|cons a s d=>
   simp only[f9];rintro(h|⟨_,h⟩);exact lF a h;exact d h,
 λ{x y z}=>by
  induction x generalizing y z with
  |nil=>cases y<;>simp[f9]
  |cons a s d=>
   cases y with
   |nil=>cases z<;>simp[f9]
   |cons b t=>
    cases z with
    |nil=>simp[f9]
    |cons c u=>
     simp only[f9]
     rintro(f|⟨rfl,f⟩) (g|⟨rfl,g⟩)
     . exact oI (l3 f g)
     . exact oI f
     . exact oI g
     . exact oR ⟨rfl,d f g⟩,
 λ{x y}=>by
  induction x generalizing y with
  |nil=>cases y with|nil=>intro h;exact(h rfl).elim|cons=>simp[f9]
  |cons a s d=>
   cases y with
   |nil=>simp[f9]
   |cons b t=>
    intro hne;simp only[f9]
    exact(lY a b).elim (λ h=>oI (oI h)) λ h=>h.elim (λ e=>(d λ i=>hne (by rw[e,i])).imp (λ h=>(oR ⟨e
     ,h⟩:a<b\/a=b/\f9 s t)) λ h=>(oR ⟨e.symm,h⟩:b<a\/b=a/\f9 t s)) λ h=>oR (oI h)⟩
private lemma oY:∃e:L0 N≃{s//s∈dK al},(∀l i a,I (O i) (O a)∈(e l).1↔l[i]? =some a)/\(∀f d,f9 f d↔nT
  al (e f).1 (e d).1):=by
 let o:N≃{z//z∈al}:=⟨λ n=>⟨O n,aa.2 ⟨n,rfl⟩⟩,λ z=>aT z.1,ae,λ⟨z,U⟩=>sX (by
     obtain⟨n,rfl⟩:=aa.1 U;simp[ae])⟩
 let e:L0 N≃{s//s∈dK al}:=(lE o).trans (p4 al)
 have E:∀l,av (e l).1 (O l.length):=λ l=>by
   change av (f8 (l.map o)) _;simpa only[gM] using fk (l.map o)
 have m:∀(l:L0 N) i a,I (O i) (O a)∈(e l).1↔l[i]? =some a:=λ l i a=>by
     change (I (O i) (O a))∈f8 (l.map o)↔_;rw[jI,gS];simp only[gM,List.getElem_map]
     exact xC λ _=>ao.eq_iff
 refine⟨e,m,λ f d=> ?_⟩
 have F:∀a b:L0 N,f9 a b↔(b.length<a.length/\∀j<b.length,a[j]? =b[j]?)\/∃i x y:N,a[i]? =some x/\b[i
  ]? =some y/\x<y/\∀j< i,a[j]? =b[j]? :=λ a=>by
   induction a with
   |nil=>intro b;cases b<;>simp[f9]
   |cons x s V=>
     intro b;cases b with
     |nil=>simp[f9]
     |cons y t=>
      simp only[f9,V t,gC,uB];constructor
      . rintro(h|⟨rfl,⟨g,k⟩|⟨i,u,v,p,A,g,k⟩⟩)
        . exact oR ⟨0,x,y,rfl,rfl,h,λ _ h=>by omega⟩
        . exact oI ⟨g,λ j h=>by cases j with|zero=>rfl|succ j=>exact k j (by omega)⟩
        . exact oR ⟨i+1,u,v,p,A,g,λ j h=>by cases j with|zero=>rfl|succ j=>exact k j (by omega)⟩
      . rintro(⟨g,k⟩|⟨_|i,u,v,p,A,g,k⟩)
        . exact oR ⟨oJ (k 0 (n5 _)),oI ⟨g,λ j h=>k (j+1) (n6 h)⟩⟩
        . cases p;cases A;exact oI g
        . exact oR ⟨oJ (k 0 (n5 _)),oR ⟨i,u,v,p,A,g,λ j h=>k (j+1) (n6 h)⟩⟩
 have B:(e d).1⊆(e f).1↔d.length<= f.length/\∀j <d.length,f[j]? =d[j]? :=⟨λ H=>by
     have r:∀j (h:j<d.length),f[j]? =some d[j]:=λ j h=>(m f j _).1 (H ((m d j _).2 (gE h)))
     exact⟨not_lt.1 λ g=>Nat.lt_irrefl _ (gS.1 (r _ g)).1,λ j h=>(r j h).trans (gE h).symm⟩,
    λ⟨_,r⟩ q hq=>by
     obtain⟨_,_,W,J,z,_,rfl⟩:=(E d).1 q hq;obtain⟨j,k,rfl⟩:=aG.1 J
     cases ((aX (E d) J).2 hq).symm.trans ((aX (E d) J).2 ((m d j d[j]).2 (gE k)))
     exact(m f j _).2 ((r j k).trans (gE k))⟩
 rw[F];unfold nT;constructor
 . rintro(⟨g,r⟩|⟨i,x,y,p,A,g,k⟩)
   . exact oI ⟨B.2 ⟨g.le,r⟩,λ X=>n0 g (cA List.length (e.injective (sX X)))⟩
   . exact oR ⟨_,aa.2 ⟨i,rfl⟩,_,aa.2 ⟨x,rfl⟩,_,aa.2 ⟨y,rfl⟩,(m f i x).2 p,(m d i y).2 A,ai.2 g,λ jz
     K cz L hp=>by
        obtain⟨j,w,rfl⟩:=aG.1 K;obtain⟨c,rfl⟩:=aa.1 L
        exact(m d j c).2 ((k j w).symm.trans ((m f j c).1 hp))⟩
 . rintro(⟨H,M⟩|⟨W,P,xz,Q,yz,R,p,A,g,k⟩)
   . have⟨S,r⟩:=B.1 H
     exact oI ⟨l8 S λ el=>M (cA sW (cA e (xG el λ j T C=>oJ ((gE T).symm.trans ((r j T).symm.trans (
      gE C)))))),r⟩
   . obtain⟨i,rfl⟩:=aa.1 P;obtain⟨x,rfl⟩:=aa.1 Q;obtain⟨y,rfl⟩:=aa.1 R
     refine oR ⟨i,x,y,(m f i x).1 p,(m d i y).1 A,ai.1 g,λ j w=> ?_⟩
     have C:=l3 w (gS.1 ((m f i x).1 p)).1
     exact(gE C).trans ((m d j f[j]).1 (k _ (ai.2 w) _ (aa.2 ⟨_,rfl⟩) ((m f j _).2 (gE C)))).symm
private lemma qQ:hJ (λ x y:{s//s∈dK al}=>nT al x.1 y.1):=by
 have⟨e,_,b⟩:=oY
 have a:∀x y,f9 (e.symm x) (e.symm y)↔nT al x.1 y.1:=λ x y=>by
  simpa only[eY] using b (e.symm x) (e.symm y)
 exact⟨λ x h=>k9.irrefl _ ((a x x).2 h),λ d f=>(a _ _).1 (k9.trans ((a _ _).2 d) ((a _ _).2 f)),λ c
  =>(k9.total λ g=>c (e.symm.injective g)).imp (a _ _).1 (a _ _).1⟩
private lemma gg{T V:Z}(hT:kK T)(bt:V∈T){m}(g:av V (O m)):¬iw (gH T V) (p5 (gH T V))↔∃b:N->N,V=bp m
  b/\∀n,bp n b∈T:=by
 rw[<-kl hT bt g];refine nC ⟨λ h=>⟨λ x=> ?_⟩,λ h=> ?_⟩
 . exact aO (h.apply x) λ u _ o=>aI u λ v K=>o v (gJ.2 ⟨v.2,u.2,oI (by
            simp only[ic,mS,aM,pI] at K;obtain⟨_,_,_,_,_,⟨rfl,rfl⟩,W,h2⟩:=K;exact⟨W,h2⟩)⟩)
 . have⟨e,ep,X⟩:=oY
   let S:=gH T V;let P (l:L0 N):Prop:=(e l).1∈S;let R (u v:L0 N):Prop:=P u/\f9 u v
   let M (q p:L0 N):Prop:=(∃u,P u/\q<+:u)/\∃a,q=p++[a]
   have A:∀l,av (e l).1 (O l.length):=λ l=>
    let⟨n,hf⟩:=cx.1 (e l).2
    have W:=(ak.1 hf).1
    (show n=l.length from eA (not_lt.1 λ hl=>by
      obtain⟨a,ea⟩:=aa.1 ((ak.1 hf).2 _ (ai.2 hl))
      exact lF _ (gS.1 ((ep l l.length a).1 (ea▸a5 W (ai.2 hl)))).1)
     (not_lt.1 λ hl=>by
      obtain⟨_,_,_,ha,_,_,bz⟩:=W.1 _ ((ep l n l[n]).2 (gE hl))
      exact lF n (ai.1 ((pI.1 bz).1▸ha))))▸W
   have B:∀{p u},p<+:u->(e p).1⊆(e u).1:=λ{p _} ⟨t,ht⟩ q hq=>by
    subst ht;obtain⟨_,_,iz,hi,z,_,rfl⟩:=(A p).1 q hq;obtain⟨j,hj,rfl⟩:=aG.1 hi
    cases ((aX (A p) hi).2 hq).symm.trans ((aX (A p) hi).2 ((ep p j p[j]).2 (gE hj)))
    exact(ep (p++t) j p[j]).2 (by rw[gL hj,gE hj])
   have C:∀p s t,f9 (p++s) (p++t)↔f9 s t:=λ p s t=>by
    induction p with|nil=>rfl|cons _ _ o=>simp[f9,o]
   have bk:∀p,Acc M p->(∀v,P v->f9 v p->¬p<+:v->Acc R v)->∀u,P u->p<+:u->Acc R u:=λ p ac=>aO ac λ p
     _ o L=>by
    have ha:∀a u,P u->p++[a]<+:u->Acc R u:=λ a=>s0 a λ a bO u d J=>o (p++[a]) ⟨⟨u,d,J⟩,a,rfl⟩ (λ v K
     f bV=>by
       by_cases E:p<+:v
       . obtain⟨_|⟨c,t⟩,rfl⟩:=E
         . rw[pL] at f
           exact((C p [] [a]).1 (by rwa[pL])).elim
         . obtain hca|⟨rfl,_⟩:=(C p (c::t) [a]).1 f
           . exact bO c hca _ K ⟨t,by simp⟩
           . exact(bV ⟨t,by simp⟩).elim
       . have bW:f9 (p++[a]) p:=by
           have:=(C p [a] []).2 trivial;rwa[pL] at this
         exact L v K (k9.trans f bW) E) u d J
    have ag:∀u,P u->p<+:u->p≠u->Acc R u:=λ u d ⟨t,ht⟩ hne=>by
     subst ht;cases t with|nil=>simp at hne|cons a t=>exact ha a _ d ⟨t,by simp⟩
    intro u d J;exact(cE (p=u)).elim (λ he=>he▸aI p λ v ⟨K,f⟩=>if E:p<+:v then ag v K E λ e=>
     k9.irrefl _ (e▸f) else L v K f E) (ag u d J)
   have F:∀{q u},m<=q.length->P u->q<+:u->P q:=λ{q u} H d hqu=>by
    have⟨b2,am⟩:=mS.1 d;have⟨au,ca⟩:=(jV (A q) (A u)).1 (B hqu)
    refine mS.2 ⟨ca.symm▸hT.2.2 _ b2 _ _ (A u) au,λ p hp=> ?_⟩;obtain⟨_,_,_,hi,z,_,rfl⟩:=g.1 p hp
    obtain⟨i,ax,rfl⟩:=aG.1 hi;have iq:=ai.2 (l1 ax H);have iu:=ai.2 (l1 ax (e3 H au))
    exact(((aX (A u) iu).2 (am hp)).symm.trans ((aX (A u) iu).2 (B hqu (a5 (A q) iq))))▸a5 (A q) iq
   have az:∀x:{z//z∈S},∀q,(e q).1=x.1->Acc M q:=λ x=>aO (h.apply x) λ x _ o q Q=>aI q λ r ⟨⟨u,d,hru⟩
     ,a,er⟩=>by
     have aW:=F (by
      have:=((jV g (Q▸A q)).1 (mS.1 x.2).2).1;rw[er,gA];omega) d hru
     refine o ⟨(e r).1,aW⟩ ?_ r rfl;have rT:=(mS.1 aW).1;have xT:=(mS.1 x.2).1
     exact mS.2 ⟨aM.2 ⟨_,rT,_,xT,rfl⟩,_,rT,_,xT,rfl,Q▸er▸B ⟨[a],rfl⟩,Q▸λ he=>by
       have:=cA List.length (e.injective (sX he));simp[er] at this⟩
   have cb:∀k q,m-q.length<=k->Acc M q:=λ k=>by
    induction k with
    |zero=>
     intro q hk;exact aI q λ r ⟨⟨u,d,hru⟩,a,er⟩=>az ⟨_,F (by rw[er,gA];omega) d hru⟩ r rfl
    |succ k o=>
     intro q hk;refine aI q λ r ⟨⟨u,d,hru⟩,a,er⟩=> ?_
     by_cases H:m<= r.length
     . exact az ⟨_,F H d hru⟩ r rfl
     . exact o r (by rw[er,gA,List.length_singleton] at H⊢;omega)
   have cd:∀l,Acc R l->∀y:{z//z∈S},(e l).1=y.1->Acc (λ u v:{z//z∈S}=>u.1.pair v.1∈p5 S) y:=λ l ac=>
     aO ac λ l _ o y ey=>aI y λ w hw=>
     let lw:=e.symm ⟨w.1,hT.1 (mS.1 w.2).1⟩;
     have U:(e lw).1=w.1:=cA sW (e.apply_symm_apply _);
     o lw ⟨show(e lw).1∈S from U.symm▸w.2,(X lw l).2 (by rw[U,ey];exact(gJ.1 hw).2.2)⟩ w U
   refine⟨λ x=> ?_⟩;let lx:=e.symm ⟨x.1,hT.1 (mS.1 x.2).1⟩
   have aZ:(e lx).1=x.1:=cA sW (e.apply_symm_apply _);exact cd lx (bk [] (cb m [] (by simp)) (λ _ _
     _ hn=>(hn nX).elim) lx (show(e lx).1∈S from aZ.symm▸x.2) nX) x aZ
private def jq(K z u:Z):Prop:=(∀q∈u,∀d∈q,∀i∈d,∀e∈q,∀p∈e,q=I i p->∀f∈p,∀x∈f,∀g∈p,∀c∈g,p=I x c->c≠∅)/\
 (∀h∈u,∀d∈h,∀k∈d,∀e∈h,∀a∈e,h=I k a->∀j∈u,∀r∈j,∀l∈r,∀s∈j,∀b∈s,j=I l b->k∈l->∀f∈a,∀m∈f,∀g∈a,∀t∈g,a=I m
 t->∀v∈b,∀o∈v,∀w∈b,∀y∈w,b=I o y->(I o m)∈K)/\(z=z)
private def mD:aq 3 (λ v=>jq (v 0) (v 1) (v 2)):=(G (aw 2 (dk 3 (dk 5 (D ![7] bJ).neg))) (G (aw 2 (
 dk 3 (aw 2 (dk 6 ((dM 4 7).imp (dk 5 (dk 8 (D ![11,9,0] aJ)))))))) (dE 1 1)))
private def db(S K:Z):Z:=(dK (cm S al)).sep (jq K al)
private def jC(K C u v:Z):Prop:=(∃i∈C,(∀p∈u,∀a∈p,∀s∈a,∀b∈p,∀z∈b,p=I s z->s≠i)/\(∃p∈v,∃a∈p,∃s∈a,∃b∈p,
 ∃z∈b,p=I s z/\s=i)/\(∀j∈i,∀c∈u,∀a∈c,∀e∈a,c=I j e->∀d∈v,∀b∈d,∀f∈b,d=I j f->e=f))\/(∃i∈C,(∃c∈u,∃a∈c,∃
 m∈a,∃b∈c,∃g∈b,c=I m g/\m=i/\∃d∈v,∃t∈d,∃o∈t,∃w∈d,∃h∈w,d=I o h/\o=i/\∃x∈g,∃k∈x,∃y∈g,∃q∈y,g=I k q/\∃A∈
 h,∃l∈A,∃B∈h,∃r∈B,h=I l r/\(I k l∈K\/(k=l/\q∈r)))/\(∀j∈i,∀c∈u,∀a∈c,∀e∈a,c=I j e->∀d∈v,∀b∈d,∀f∈b,d=I
 j f->e=f))
private def nl:aq 4 (λ v=>jC (v 0) (v 1) (v 2) (v 3)):=(dZ (ap 1 (G (aw 2 (dk 5 (dE 6 4).neg)) (G (
 ap 3 (bh 5 (dE 6 4))) (aw 4 (aB 2 5 (aB 3 5 (dE 6 7))))))) (ap 1 (G (ap 2 (bh 5 (G (dE 6 4) (ap 3 (
 bh 8 (G (dE 9 4) (bh 7 (bh 10 (dZ (D ![11,13,0] aJ) (G (dE 11 13) (dM 12 14))))))))))) (aw 4 (aB 2
 5 (aB 3 5 (dE 6 7)))))))
private def ga(S K:Z):Z:=(cm (db S K) (db S K)).sep λ q=>∃u∈db S K,∃v∈db S K,q=I u v/\jC K al u v
private def lZ(A e B f:Z):Z:=(cm (cm A B) (cm A B)).sep λ q=>∃a∈A,∃c∈B,∃b∈A,∃d∈B,q=I (I a c) (I b d)
 /\(I a b∈e\/(a=b/\(I c d)∈f))
private def rp:=dI 4 (dX 1 (dX 1 (G (D ![0,4,5] bx) (D ![2,3,4,5] nl))))
private def rq:aq 5 (λ v=>∃a∈v 1,∃c∈v 3,∃b∈v 1,∃d∈v 3,v 0=I (I a c) (I b d)/\(I a b∈v 2\/(a=b/\(I c
 d)∈v 4))):=by
 have j:aq 5 (λ v=>∃a∈v 1,∃c∈v 3,∃b∈v 1,∃d∈v 3,(∃h∈v 0,∃f∈h,∃i∈v 0,∃g∈i,v 0=I f g/\f=I a c/\g=I b d)
   /\(I a b∈v 2\/(a=b/\(I c d)∈v 4))):=ap 1 (ap 3 (ap 1 (ap 3 ((G (bh 0 (G (D ![9,5,6] bx) (D ![10,7
   ,8] bx))) (dZ (D ![5,7,2] aJ) (G (dE 5 7) (D ![6,8,4] aJ))))))))
 exact j.congr λ _=>xC λ _=>aR λ _=>xC λ _=>aR λ _=>xC λ _=>aR λ _=>xC λ _=>aR λ _=>aK λ _=>aN.trans
  ⟨λ⟨_,_,e,k,l⟩=>e.trans (by rw[k,l]),λ e=>⟨_,_,e,rfl,rfl⟩⟩
private def oZ:Z:=(cm al al).sep λ p=>∃a∈al,∃b∈al,p=I a b/\b∈a
private def ie:Z:=db al oZ
private def lc:Z:=ga al oZ
private lemma m4{M S K:Z}(h:KP M)(d:S∈M)(c:K∈M):db S K∈M/\ga S K∈M:=by
 have a:=a7 h;have b:db S K∈M:=bD h (D ![1,2,0] mD) ![K,al]
  (fC c (fC a e0))
  (fW h (b7 h d a)) λ _ _=>iR
 exact⟨b,bD h rp ![db S K,K,al] (fC b (fC c (fC a e0))) (b7 h b b) λ _ _=>iR⟩
private lemma mh{M:Z}(h:KP M):ie∈M/\lc∈M:=by
 have a:=a7 h;have b:oZ∈M:=bD h
  (dX 1 (dX 1 (G (D ![0,2,3] bx) (dM 3 2))))
  ![al] (fC a e0) (b7 h a a) λ _ _=>iR
 exact m4 h a b
private lemma qS{M S K:Z}(h:KP M)(e:S∈M)(f:K∈M):db S K∈M/\ga S K∈M/\cm ie (db S K)∈M/\lZ ie lc (db S
 K) (ga S K)∈M:=by
 have⟨b,c⟩:=m4 h e f;have⟨a,d⟩:=mh h;exact⟨b,c,b7 h a b,bD h rq ![ie,lc,db S K,ga S K] (fC a (fC d (
  fC b (fC c e0)))) (b7 h (b7 h a b) (b7 h a b)) λ _ _=>iR⟩
private lemma mE(S K:Z)(_:hJ (λ x y:{z//z∈S}=>x.1.pair y.1∈K)):rS (db S K) (ga S K)/\rS (cm ie (db S
  K)) (lZ ie lc (db S K) (ga S K))/\∃e:{l:L0 ({z//z∈S}×N)//gu (λ x y:{z//z∈S}=>x.1.pair y.1∈K) l}≃{u
  //u∈db S K},∀a b,ee (λ x y:{z//z∈S}=>x.1.pair y.1∈K) a.1 b.1↔(e a).1.pair (e b).1∈ga S K:=by
 let r (x y:{z//z∈S}):Prop:=x.1.pair y.1∈K;let P:=cm S al
 let W:({z//z∈S}×N)≃{z//z∈P}:=eB (λ q=>⟨q.1.1.pair (O q.2),aM.2 ⟨q.1.1,q.1.2,_,aa.2 ⟨q.2,rfl⟩,rfl⟩⟩)
     ⟨λ⟨a1,bO⟩ ⟨a2,m2⟩ h=>by
       have⟨ea,em⟩:=pI.1 (sJ h);exact pX (sX ea) (ao em),
      λ⟨z,hz⟩=>by
       obtain⟨x,hx,c,M,rfl⟩:=aM.1 hz;obtain⟨m,rfl⟩:=aa.1 M;exact⟨(⟨x,hx⟩,m),rfl⟩⟩
 let C:L0 ({z//z∈S}×N)≃{u//u∈dK P}:=(lE W).trans (p4 P);have se:∀l,(C l).1=f8 (l.map W):=λ _=>rfl
 have H:∀(l:L0 ({z//z∈S}×N)) (i:N) (z:Z),I (O i) z∈(C l).1↔∃h:i< l.length,(l[i]'h).1.1.pair (O (l[i
   ]'h).2)=z:=λ l i z=>by
   rw[se,jI];simp only[gM,List.getElem_map];exact xC λ _=>iR
 have E:∀(l:L0 ({z//z∈S}×N)) {q},q∈(C l).1->∃(i:N) (h:i< l.length),q=(O i).pair ((l[i]'h).1.1.pair (
   O (l[i]'h).2)):=λ l {q} hq=>by
     have hq':q∈f8 (l.map W):=hq;obtain⟨_,_,iz,B,z,_,rfl⟩:=(fk (l.map W)).1 q hq'
     obtain⟨i,_,rfl⟩:=aG.1 B;obtain⟨J,rfl⟩:=(H l i z).1 hq;exact⟨i,J,rfl⟩
 have F:∀l:L0 ({z//z∈S}×N),gu r l↔jq K al (C l).1:=by
   have Q:∀l:L0 ({z//z∈S}×N),gu r l↔(∀i (h:i< l.length),(l[i]'h).2≠0)/\(∀i j (B:i< l.length) (g:j<
     l.length),i<j->r (l[j]'g).1 (l[i]'B).1):=λ l=>by
     induction l with
     |nil=>simp[gu]
     |cons a t ih=>
       have⟨ax,am⟩:=a;simp only[gu,Nat.pos_iff_ne_zero,ih]
       refine⟨λ⟨ha,hb,t1,t2⟩=>⟨λ i B=>by
           cases i with|zero=>exact ha|succ i=>exact t1 i (n1 B),
         λ i j B g J=>by
           cases j with|zero=>omega|succ j=>
           cases i with
           |zero=>exact hb _ (q7 (n1 g))
           |succ i=>exact t2 i j (n1 B) (n1 g) (n1 J)⟩,
         λ⟨A,v⟩=>⟨A 0 (n5 _),λ p hp=>by
            obtain⟨j,g,rfl⟩:=List.mem_iff_getElem.1 hp;exact v 0 (j+1) (n5 _) (n6 g) (n5 _),
           λ i B=>A (i+1) (n6 B),
           λ i j B g J=>v (i+1) (j+1) (n6 B) (n6 g) (n6 J)⟩⟩
   intro l;rw[Q];unfold jq;constructor
   . rintro⟨A,v⟩
     refine⟨λ q hq=> ?_,λ R X=> ?_,rfl⟩
     . obtain⟨i,B,rfl⟩:=E l hq
       exact b3.2 (b3.2 λ ac=>A i B (ao ac))
     . obtain⟨a,ha,rfl⟩:=E l X
       exact b3.2 λ T af=>by
         obtain⟨b,hb,rfl⟩:=E l af;exact b3.2 λ L=>b3.2 (b3.2 (v a b ha hb (ai.1 L)))
   . rintro⟨A,v⟩;refine⟨λ i B ac=> ?_,λ i j B g L=> ?_⟩
     . exact b3.1 (b3.1 (A _ ((H l i _).2 ⟨B,rfl⟩))) (cA O ac)
     . exact b3.1 (b3.1 (b3.1 (b3.1 (v.1 _ ((H l i _).2 ⟨B,rfl⟩)) _ ((H l j _).2 ⟨g,rfl⟩)) (ai.2 L))
       )
 let e:{l//gu r l}≃{u//u∈db S K}:=eB (λ a=>⟨(C a.1).1,mS.2 ⟨(C a.1).2,(F a.1).1 a.2⟩⟩)
     ⟨λ a b h=>sX (C.injective (sX (sJ h))),λ⟨u,hu⟩=>by
       have⟨ca,cb⟩:=mS.1 hu;refine⟨⟨C.symm ⟨u,ca⟩,(F _).2 (by simpa using cb)⟩,sX (by simp)⟩⟩
 have aZ:(∅:Z)∈ie:=mS.2
   ⟨cx.2 ⟨0,ak.2 ⟨⟨λ _ h=>(nE _ h).elim,λ _ h=>(nE _ h).elim,λ _ h=>(nE _ h).elim⟩,λ _ h=>(nE _ h
    ).elim⟩⟩,λ _ h=>(nE _ h).elim,λ _ h=>(nE _ h).elim,rfl⟩
 refine⟨⟨dV.2 ⟨(e ⟨[],trivial⟩).1,(e ⟨[],trivial⟩).2⟩,λ _ h=>aM.1 (mS.1 h).1⟩,⟨dV.2 ⟨_,aM.2 ⟨∅,aZ,(e
  ⟨[],trivial⟩).1,(e ⟨[],trivial⟩).2,rfl⟩⟩,λ _ h=>aM.1 (mS.1 h).1⟩,e,λ a b=> ?_⟩
 have V:(e a).1.pair (e b).1∈ga S K↔jC K al (C a.1).1 (C b.1).1:=by
   simp only[ga,mS,aM,pI];exact⟨λ⟨_,_,_,_,_,⟨e1,e2⟩,h⟩=>e1▸e2▸h,λ h=>⟨⟨_,(e a).2,_,(e b).2,rfl,rfl⟩,
    _,(e a).2,_,(e b).2,⟨rfl,rfl⟩,h⟩⟩
 rw[V];change ee r a.1 b.1↔jC K al (C a.1).1 (C b.1).1;have _:=V
 have U:∀f d:L0 ({z//z∈S}×N),ee r f d↔(∃L:f.length<d.length,∀j (h:j< f.length),f[j]'h=d[j]'(l3 h L))
   \/∃i,∃(A:i< f.length) (v:i<d.length),(r (f[i]'A).1 (d[i]'v).1\/((f[i]'A).1=(d[i]'v).1/\(f[i]'A).2
   <(d[i]'v).2))/\∀j (g:j< i),f[j]'(l3 g A)=d[j]'(l3 g v):=λ f=>by
   induction f with
   |nil=>intro d;cases d<;>simp[ee]
   |cons p s ih=>
     intro d;cases d with
     |nil=>simp[ee]
     |cons q t=>
       have⟨x,m⟩:=p;have⟨y,n⟩:=q;simp only[ee,ih t,gC,uB];constructor
       . rintro(h|⟨rfl,h⟩|⟨rfl,rfl,⟨J,g⟩|⟨i,A,v,M,g⟩⟩)
         . exact oR ⟨0,by simp,by simp,oI h,λ _ h=>(nZ _ h).elim⟩
         . exact oR ⟨0,by simp,by simp,oR ⟨rfl,h⟩,λ _ h=>(nZ _ h).elim⟩
         . exact oI ⟨J,λ j h=>by cases j with|zero=>rfl|succ j=>exact g j (by omega)⟩
         . exact oR ⟨i+1,n6 A,n6 v,M,λ j h=>by cases j with|zero=>rfl|succ j=>exact g j (by omega)⟩
       . rintro(⟨J,g⟩|⟨_|i,A,v,M,g⟩)
         . obtain⟨rfl,rfl⟩:=pJ (g 0 (n5 _))
           exact oR (oR ⟨rfl,rfl,oI ⟨J,λ j h=>g (j+1) (n6 h)⟩⟩)
         . exact M.elim oI λ⟨e1,e2⟩=>oR (oI ⟨e1,e2⟩)
         . obtain⟨rfl,rfl⟩:=pJ (g 0 (n5 _))
           exact oR (oR ⟨rfl,rfl,oR ⟨i,n1 A,n1 v,M,λ j h=>g (j+1) (n6 h)⟩⟩)
 have w:∀(f d:L0 ({z//z∈S}×N)) {j} (j1:j< f.length) (j2:j<d.length),(∀R∈(C f).1,∀u1∈R,∀z1∈u1,R=I (O
   j) z1->∀T∈(C d).1,∀cg∈T,∀z2∈cg,T=I (O j) z2->z1=z2)↔f[j]'j1=d[j]'j2:=λ f d {j} j1 j2=>by
   have a3:av (C f).1 (O f.length):=by
     simpa only[se,gM] using fk (f.map W)
   have bd:av (C d).1 (O d.length):=by
     simpa only[se,gM] using fk (d.map W)
   have k1:O j∈O f.length:=ai.2 j1;have k2:O j∈O d.length:=ai.2 j2
   rw[ad a3 k1,ad bd k2,(aX a3 k1).2 ((H f j _).2 ⟨j1,rfl⟩),(aX bd k2).2 ((H d j _).2 ⟨j2,rfl⟩)]
   exact⟨λ he=>W.injective (sX he),λ he=>by rw[he]⟩
 rw[U];unfold jC;constructor
 . rintro(⟨J,g⟩|⟨i,A,v,M,g⟩)
   . refine oI ⟨O a.1.length,aa.2 ⟨_,rfl⟩,λ p hp=>by
         obtain⟨k,hk,rfl⟩:=E a.1 hp;exact b3.2 λ ei=>by cases ao ei.symm;omega,
       ⟨_,(H b.1 a.1.length _).2 ⟨J,rfl⟩,aN.2 ⟨_,_,rfl,rfl⟩⟩,
       λ jz ag=>by
         obtain⟨j,o,rfl⟩:=aG.1 ag;exact(w a.1 b.1 o (l3 o J)).2 (g j o)⟩
   . refine oR ⟨O i,aa.2 ⟨i,rfl⟩,⟨_,(H a.1 i _).2 ⟨A,rfl⟩,aN.2 ⟨_,_,rfl,rfl,_,(H b.1 i _).2 ⟨v,rfl⟩,
     aN.2 ⟨_,_,rfl,rfl,aN.2 ⟨_,_,rfl,aN.2 ⟨_,_,rfl,M.imp id λ⟨ex,em⟩=>⟨cA sW ex,ai.2 em⟩⟩⟩⟩⟩⟩,λ jz
     ag=>by
         obtain⟨j,o,rfl⟩:=aG.1 ag;exact(w a.1 b.1 (l3 o A) (l3 o v)).2 (g j o)⟩
 . rintro(⟨iz,bk,ci,⟨p,hp,au⟩,g⟩|⟨iz,bk,⟨R,X,au⟩,g⟩)<;>rcases aa.1 bk with ⟨i,rfl⟩
   . obtain⟨_,_,rfl,rfl⟩:=aN.1 au
     obtain⟨v,_⟩:=(H b.1 i _).1 hp
     have az:a.1.length<= i:=not_lt.1 λ A=>b3.1 (ci _ ((H a.1 i _).2 ⟨A,rfl⟩)) rfl
     refine oI ⟨l2 az v,λ j o=>(w a.1 b.1 o (l3 o (l2 az v))).1 (g _ (ai.2 (l1 o az)))⟩
   . obtain⟨_,p1,rfl,rfl,T,af,bn⟩:=aN.1 au
     obtain⟨_,p2,rfl,rfl,bt⟩:=aN.1 bn;obtain⟨x1,bO,rfl,bv⟩:=aN.1 bt;obtain⟨x2,m2,rfl,M⟩:=aN.1 bv
     obtain⟨A,cl⟩:=(H a.1 i _).1 X;obtain⟨v,cr⟩:=(H b.1 i _).1 af
     obtain⟨rfl,rfl⟩:=pI.1 cl;obtain⟨rfl,rfl⟩:=pI.1 cr;exact oR ⟨i,A,v,M.imp id λ⟨ex,em⟩=>⟨sX ex,
      ai.1 em⟩,λ j o=>(w a.1 b.1 (l3 o A) (l3 o v)).1 (g _ (ai.2 o))⟩
private lemma lq:∃bot:{z//z∈ie},gT (λ x y:{z//z∈ie}=>x.1.pair y.1∈lc) bot/\rS ie lc/\¬iw ie lc:=by
 have q:∀x y:{z//z∈al},x.1.pair y.1∈oZ↔y.1∈x.1:=λ x y=>by
  simp only[oZ,mS,aM,pI]
  exact⟨λ⟨_,_,_,_,_,⟨M,P⟩,h⟩=>M▸P▸h,λ h=>⟨⟨x.1,x.2,y.1,y.2,rfl,rfl⟩,x.1,x.2,y.1,y.2,⟨rfl,rfl⟩,h⟩⟩
 have J:hJ (λ x y:{z//z∈al}=>x.1.pair y.1∈oZ):=⟨λ x h=>by
    have⟨n,e⟩:=aa.1 x.2;exact lF n (ai.1 (e▸(q x x).1 h)),
   λ{x y z} s t=>(q x z).2 (by
    have⟨a,m⟩:=aa.1 x.2;have⟨b,o⟩:=aa.1 y.2;have⟨c,K⟩:=aa.1 z.2;have A:=ai.1 (m▸o▸(q x y).1 s)
    have B:=ai.1 (o▸K▸(q y z).1 t);exact m.symm▸K.symm▸ai.2 (l3 B A)),
   λ{x y} k=>by
    have⟨a,m⟩:=aa.1 x.2;have⟨b,o⟩:=aa.1 y.2
    exact(lY b a).elim (λ h=>oI ((q x y).2 (m.symm▸o.symm▸ai.2 h))) λ h=>h.elim (λ e=>(k (sX (
     m.trans (e▸o.symm)))).elim) λ h=>oR ((q y x).2 (o.symm▸m.symm▸ai.2 h))⟩
 have C:CT {z//z∈al}:=iC (f:=λ x:{z//z∈al}=>aT x.1)
    λ x y r=>sX (by
      have⟨a,m⟩:=aa.1 x.2;have⟨b,o⟩:=aa.1 y.2;change aT x.1=aT y.1 at r;rw[m,o,ae,ae] at r
      exact m.trans (r▸o.symm))
 have g:=jN J C ⟨⟨∅,aa.2 ⟨0,rfl⟩⟩⟩ λ x=>by
  have⟨n,Q⟩:=aa.1 x.2;exact⟨⟨O (n+1),aa.2 ⟨n+1,rfl⟩⟩,(q _ _).2 (Q.symm▸ai.2 (n4 n))⟩
 have⟨E,_,e,r⟩:=mE al oZ J;let bot:=e ⟨[],trivial⟩
 let j:{u:{z//z∈ie}//u≠bot}≃{a:{l//gu (λ x y:{z//z∈al}=>x.1.pair y.1∈oZ) l}//a≠⟨[],trivial⟩}:=eB (
   λ u=>⟨e.symm u.1,λ h=>u.2 ((e.apply_symm_apply u.1).symm.trans (cA e h))⟩)
    ⟨λ _ _ h=>sX (e.symm.injective (sJ h)),λ a=>⟨⟨e a.1,λ h=>a.2 (e.injective h)⟩,sX (
     e.symm_apply_apply a.1)⟩⟩
 have he':∀x y:{z//z∈ie},ee (λ a b:{z//z∈al}=>a.1.pair b.1∈oZ) (e.symm x).1 (e.symm y).1↔x.1.pair
   y.1∈lc:=λ x y=>by
  have:=r (e.symm x) (e.symm y);rw[e.apply_symm_apply x,e.apply_symm_apply y] at this;exact this
 have i:∀u v,u.1.1.pair v.1.1∈lc↔ee _ (j u).1.1 (j v).1.1:=λ u v=>(he' u.1 v.1).symm
 have p:hJ (λ x y:{z//z∈ie}=>x.1.pair y.1∈lc):=⟨λ x h=>g.slo.irrefl _ ((he' x x).2 h),λ s t=>(he' _
   _).1 (g.slo.trans ((he' _ _).2 s) ((he' _ _).2 t)),λ k=>(g.slo.total λ h=>k (e.symm.injective h)
   ).imp (he' _ _).1 (he' _ _).1⟩;have F:hJ (λ u v:{u:{z//z∈ie}//u≠bot}=>u.1.1.pair v.1.1∈lc):=⟨λ u
   =>p.irrefl u.1,λ s t=>p.trans s t,λ k=>p.total λ h=>k (sX h)⟩
 have d:∀a,j (j.symm a)=a:=j.apply_symm_apply
 refine⟨bot,⟨p,λ x R=>by
    have L:=(r ⟨[],trivial⟩ (e.symm x)).1
      (g.bot_lt _ λ h=>R ((e.apply_symm_apply x).symm.trans (cA e h)))
    rw[e.apply_symm_apply x] at L;exact L,
  ⟨F,@iC _ _ g.tail.cnt j j.injective,let⟨a⟩:=g.tail.ne;⟨j.symm a⟩,λ u=>let⟨a,S⟩:=g.tail.noMin (j u)
     ⟨j.symm a,(i _ _).2 (by rwa[d])⟩,
   λ u=>let⟨a,S⟩:=g.tail.noMax (j u)
     ⟨j.symm a,(i _ _).2 (by rwa[d])⟩,
   λ h=>let⟨a,s,t⟩:=g.tail.dense ((i _ _).1 h)
     ⟨j.symm a,(i _ _).2 (by rwa[d]),(i _ _).2 (by rwa[d])⟩⟩⟩,
  E,λ H=> ?_⟩
 let w (n:N):{z//z∈ie}:=e ⟨[(⟨O n,aa.2 ⟨n,rfl⟩⟩,1)],⟨o1,λ _ h=>(lN h).elim,trivial⟩⟩
 have T:∀x,Acc (λ a b:{z//z∈ie}=>a.1.pair b.1∈lc) x->∀n,x≠w n:=λ x U=>aO U λ _ _ V n ex=>V (w (n+1))
   (ex▸(r _ _).1
    (oI ((q _ _).2 (ai.2 (n4 n))))) (n+1) rfl
 exact T (w 0) (H.apply (w 0)) 0 rfl
private lemma m8{S K:Z}(Q:hJ (λ x y:{z//z∈S}=>x.1.pair y.1∈K))(w:CT {z//z∈S})(A:¬iw S K):∃f:Z,SI f (
  db S K) (ga S K) (cm ie (db S K)) (lZ ie lc (db S K) (ga S K)):=by
 have⟨_,_,i,B⟩:=mE S K Q;have⟨e,F⟩:=m7 (cS lq).1 Q w A
 let g:{u//u∈db S K}->Z:=λ u=>
  let p:=e (i.symm u);p.1.1.pair (i p.2).1
 have C:∀u,g u∈cm ie (db S K):=λ u=>aM.2 ⟨_,(e (i.symm u)).1.2,_,(i (e (i.symm u)).2).2,rfl⟩
 have r:fI g:=λ j k H=>by
  have⟨v,E⟩:=pI.1 H;have R:(e (i.symm j)).1=(e (i.symm k)).1:=sX v
  have T:(e (i.symm j)).2=(e (i.symm k)).2:=i.injective (sX E)
  exact i.symm.injective (e.injective (pX R T))
 have o:∀y∈cm ie (db S K),∃u,g u=y:=λ y J=>by
  obtain⟨q,U,x,m,rfl⟩:=aM.1 J;refine⟨i (e.symm (⟨q,U⟩,i.symm ⟨x,m⟩)),?_⟩;simp[g]
 have L:∀(c d:{z//z∈ie}) (a b:{u//u∈db S K}),I (c.1.pair a.1) (d.1.pair b.1)∈lZ ie lc (db S K) (ga S
   K)↔c.1.pair d.1∈lc\/(c=d/\a.1.pair b.1∈ga S K):=λ c d a b=>by
  simp only[lZ,mS,aM,pI,q0];refine⟨λ⟨_,_,_,_,_,_,_,_,_,⟨⟨v,E⟩,⟨M,V⟩⟩,h⟩=>v▸E▸M▸V▸h,λ h=>⟨⟨_,⟨_,c.2,_
   ,a.2,rfl⟩,_,⟨_,d.2,_,b.2,rfl⟩,rfl,rfl⟩,_,c.2,_,a.2,_,d.2,_,b.2,⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩,h⟩⟩
 let f:=zR λ u:{u//u∈db S K}=>u.1.pair (g u)
 have l:∀x y,I x y∈f↔∃m:x∈db S K,y=g ⟨x,m⟩:=λ x y=>by
  simp only[f,mR,pI,Subtype.exists]
  exact⟨λ⟨_,m,v,E⟩=>⟨v▸m,by subst v;exact E.symm⟩,λ⟨m,W⟩=>⟨x,m,rfl,W.symm⟩⟩
 refine⟨f,λ p X=>by
  rcases mR.1 X with ⟨u,rfl⟩;exact⟨u.1,u.2,g u,C u,rfl⟩,
  λ x m=>⟨g ⟨x,m⟩,C ⟨x,m⟩,(l _ _).2 ⟨m,rfl⟩,λ _ _ P=>(l _ _).1 P|>.2⟩,
  λ y J=>by
   obtain⟨u,rfl⟩:=o y J
   exact⟨u.1,u.2,(l _ _).2 ⟨u.2,rfl⟩,λ x' _ P=>by
    obtain⟨ac,H⟩:=(l _ _).1 P;exact cA sW (r H.symm)⟩,
  λ a s b t _ _ _ _ h1 h2=>by
   rw[((l _ _).1 h1).2,((l _ _).1 h2).2];let j:{u//u∈db S K}:=⟨a,s⟩;let k:{u//u∈db S K}:=⟨b,t⟩
   have:=(B (i.symm j) (i.symm k)).symm.trans (F (i.symm j) (i.symm k));simp only[eY] at this
   exact this.trans ((or_congr_right (aR λ _=>B _ _)).trans (L _ _ _ _).symm)⟩
private def ks:Y->Z×Z:=qd wL λ a b=>
 let c:=zR λ i:(qO a).α=>(b (tI (qO a).r i) (tS i)).2
 let d:=zR λ i:(qO a).α=>(b (tI (qO a).r i) (tS i)).1
 (iA 1 (f7 (i3 1 0) (iD c)),iA 0 (f7 (i3 0 1) (iD d)))
private lemma ow(a:Y):ks a=(iA 1 (f7 (i3 1 0) (iD (zR λ i:(qO a).α=>(ks (tI (qO a).r i)).2))),iA 0 (
 f7 (i3 0 1) (iD (zR λ i:(qO a).α=>(ks (tI (qO a).r i)).1)))):=qe wL _ a
private def mG(a:Y):Z:=iA 0 (iD (zR λ i:(qO a).α=>(ks (tI (qO a).r i)).1))
private lemma o3(c:Y):IL false (ks c).1 {0}/\IL false (ks c).2 {1}:=by
 apply wellFounded_lt.induction c;intro c q;rw[ow c];dsimp only
 have mk:∀(a b:N) (f:a≠b) (d:Z×Z->Z) (e:∀g<c,IL false (d (ks g)) {a}),IL false (iA a (f7 (i3 a b) (
   iD (zR λ i:(qO c).α=>d (ks (tI (qO c).r i)))))) {b}:=by
  intro a b f d e;let r:=zR λ i:(qO c).α=>d (ks (tI (qO c).r i))
  have t:∀s∈r,IL false s {a}:=λ s l=>by
   obtain⟨i,rfl⟩:=mR.1 l;exact e _ (tS i)
  have j:(⋃_∈r,({a}:Set N)).Finite:=(sG a).subset λ k m=>by
    have⟨_,_,o⟩:=u2.1 m;exact o
  have p:=(iV (IsLInfFormula.relR a b) (IsLInfFormula.disj t j)).all a;convert p using 1;ext k
  simp only[s1,uF,s4,Set.mem_insert_iff,sU]
  exact⟨λ m=>by
   subst m;exact⟨oI (oR rfl),f.symm⟩,
   λ⟨p,u⟩=>by rcases p with (rfl|rfl)|⟨_,_,rfl⟩<;>first|rfl|exact fE (u rfl)⟩
 exact⟨mk 1 0 (by omega) Prod.snd (λ g h=>(q g h).2),mk 0 1 (by omega) Prod.fst (λ g h=>(q g h).1)⟩
private lemma nm(o:Y):IS false (mG o)/\(∀U R,(∃r,iv U R r/\∀x∈U,aF r x∈an o)->SA U R ∅ ∅ ∅ (λ _=>∅)
 true (mG o))/\(∀U R,SA U R ∅ ∅ ∅ (λ _=>∅) true (mG o)->iw U R):=by
 let S:=zR λ i:(qO o).α=>(ks (tI (qO o).r i)).1
 have W:∀T∈S,IL false T {0}:=λ T H=>by
   obtain⟨i,rfl⟩:=mR.1 H;exact(o3 _).1
 have A:(⋃_∈S,({0}:Set N)).Finite:=(sG 0).subset λ k X=>by
    have⟨_,_,J⟩:=u2.1 X;exact J
 have s:IS false (mG o):=by
   unfold IS;dsimp only[mG];convert (IsLInfFormula.disj W A).all 0 using 1
   ext k;simp
 have d:∀U R c env,(SA U R ∅ ∅ ∅ env true (ks c).1↔∀y∈U,I y (env 0)∈R->∃f<c,SA U R ∅ ∅ ∅ (uP env 1 y
  ) true (ks f).2)/\(SA U R ∅ ∅ ∅ env true (ks c).2↔∀y∈U,I y (env 1)∈R->∃f<c,SA U R ∅ ∅ ∅ (uP env 0
  y) true (ks f).1):=by
   intro U R c env;have e1:(ks c).1=iA 1 (f7 (i3 1 0) (iD (zR λ i:(qO c).α=>(ks (tI (qO c).r i)).2))
    ):=cA Prod.fst (ow c);have e2:(ks c).2=iA 0 (f7 (i3 0 1) (iD (zR λ i:(qO c).α=>(ks (tI (qO c).r
    i)).1))):=cA Prod.snd (ow c)
   have one:∀(a b:N) (V:a≠b) (l:Z×Z->Z),SA U R ∅ ∅ ∅ env true (iA a (f7 (i3 a b) (iD (zR λ i:(qO c
    ).α=>l (ks (tI (qO c).r i))))))↔∀y∈U,I y (env b)∈R->∃f<c,SA U R ∅ ∅ ∅ (uP env a y) true (l (ks f
    )):=by
    intro a b V l;rw[d9];refine f2 λ y _=> ?_
    rw[lp (@IsLInfFormula.relR false a b),eW,dL,uS,uN (nM V),i1 rfl]
    exact pR λ _=>⟨λ⟨_,K,p⟩=>by
        obtain⟨i,rfl⟩:=mR.1 K;exact⟨_,tS i,p⟩,
      λ⟨f,e,p⟩=>by
        have⟨i,hi⟩:=fu e;refine⟨l (ks (tI (qO c).r i)),mR.2 ⟨i,rfl⟩,?_⟩;rwa[hi]⟩
   exact⟨e1▸one 1 0 (by omega) Prod.snd,e2▸one 0 1 (by omega) Prod.fst⟩
 refine⟨s,λ U R ⟨r,hrk,hbd⟩=> ?_,λ U R g=> ?_⟩
 . have q:=(h9.1 hrk).2.2
   have t (c:Y):∀x∈U,aF r x=an c->∀env,(env 0=x->SA U R ∅ ∅ ∅ env true (ks c).1)/\(env 1=x->SA U R ∅
    ∅ ∅ env true (ks c).2):=by
    refine wellFounded_lt.induction (C:=λ c=>∀x∈U,aF r x=an c->∀env,(env 0=x->SA U R ∅ ∅ ∅ env true
     (ks c).1)/\(env 1=x->SA U R ∅ ∅ ∅ env true (ks c).2)) c λ c B x E F env=> ?_
    refine⟨λ L=>(d U R c env).1.2 λ y w M=> ?_,λ P=>(d U R c env).2.2 λ y w M=> ?_⟩
    . have j:aF r y∈an c:=by rw[<-F];refine q x E y w ?_;rwa[<-L]
      obtain⟨f,e,m⟩:=(ar c _).1 j;exact⟨f,e,(B f e y w m _).2 (by simp)⟩
    . have j:aF r y∈an c:=by rw[<-F];refine q x E y w ?_;rwa[<-P]
      obtain⟨f,e,m⟩:=(ar c _).1 j;exact⟨f,e,(B f e y w m _).1 (by simp)⟩
   dsimp only[mG];rw[d9];intro x E;rw[dL];obtain⟨c,Q,m⟩:=(ar o _).1 (hbd x E);obtain⟨i,rfl⟩:=fu Q
   exact⟨_,mR.2 ⟨i,rfl⟩,(t _ x E m _).1 (by simp)⟩
 . have u (c:Y):∀(x:{z//z∈U}) env,((env 0=x.1/\SA U R ∅ ∅ ∅ env true (ks c).1)\/(env 1=x.1/\SA U R ∅
   ∅ ∅ env true (ks c).2))->Acc (λ a b:{z//z∈U}=>a.1.pair b.1∈R) x:=by
    refine wellFounded_lt.induction (C:=λ c=>∀(x:{z//z∈U}) env,((env 0=x.1/\SA U R ∅ ∅ ∅ env true (
      ks c).1)\/(env 1=x.1/\SA U R ∅ ∅ ∅ env true (ks c).2))->Acc (λ a b:{z//z∈U}=>a.1.pair b.1∈R) x
      ) c λ c B x env h=>aI x λ y w=>by
      obtain⟨m,p⟩|⟨m,p⟩:=h
      . have⟨f,e,v⟩:=(d U R c env).1.1 p y.1 y.2 (by rwa[m])
        exact B f e y _ (oR ⟨by simp,v⟩)
      . have⟨f,e,v⟩:=(d U R c env).2.1 p y.1 y.2 (by rwa[m])
        exact B f e y _ (oI ⟨by simp,v⟩)
   refine⟨λ x=> ?_⟩;dsimp only[mG] at g;rw[d9] at g;have⟨_,K,p⟩:=dL.1 (g x.1 x.2)
   obtain⟨i,rfl⟩:=mR.1 K;exact u _ x _ (oI ⟨by simp,p⟩)
private def o4(g o h:Z)(snd:Bool):Prop:=(∀y∈h,∃f∈o,∀q∈g,∀c∈q,∀p∈c,q=I f p->∀d∈p,∀a∈d,∀e∈p,∀b∈e,p=I a
 b->(if snd then y=b else y=a))/\(∀f∈o,∃y∈h,∀q∈g,∀c∈q,∀p∈c,q=I f p->∀d∈p,∀a∈d,∀e∈p,∀b∈e,p=I a b->(if
 snd then y=b else y=a))
private def p6(snd:Bool):aq 3 (λ v=>o4 (v 0) (v 1) (v 2) snd):=by
 have a:aq 3 (λ v=>if snd then v 0=v 2 else v 0=v 1):=by
  cases snd
  . exact(dE 0 1).congr λ _=>by simp
  . exact(dE 0 2).congr λ _=>by simp
 exact(G (aw 2 (ap 1 (aB 0 4 (dk 5 (D ![3,6,7] a))))) (aw 1 (ap 2 (aB 0 3 (dk 5 (D ![4,6,7] a))))))
private def o5(a b:N):aq 2 (λ v=>v 0=iA a (f7 (i3 a b) (iD (v 1)))):=by
 have d:aq 1 (λ v=>∃e∈v 0,∃F∈e,∃f∈v 0,∃r∈f,v 0=I F r/\F=O 5/\∃g∈r,∃H∈g,∃h∈r,∃t∈h,r=I H t/\H=O 1/\∃i∈
   t,∃j∈i,∃k∈t,∃J∈k,t=I j J/\j=O a/\J=O b):=bh 0 (G ((dt 5).comp ![1]) (bh 2 (G ((dt 1).comp ![3]) (
   bh 4 (G ((dt a).comp ![5]) ((dt b).comp ![6]))))))
 have w:aq 1 (λ v=>v 0=i8 (i3 a b)):=d.congr λ _=>by
  simp only[aN,i8,i3]
  exact⟨λ⟨_,_,x,y,_,_,z,A,_,_,c,B,C⟩=>by
   rw[x,y,z,A,c,B,C],
   λ E=>⟨_,_,E,rfl,_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩⟩
 have Q:aq 2 (λ v=>∃l∈v 0,∃K∈l,∃m∈v 0,∃u∈m,v 0=I K u/\K=O 9/\∃o∈u,∃j∈o,∃p∈u,∃im∈p,u=I j im/\j=O a/\∃
   q∈im,∃L∈q,∃s∈im,∃up∈s,im=I L up/\L=O 7/\∃M∈up,∃P∈up,M=i8 (i3 a b)/\P=I (O 7) (v 1)/\up={M,P}):=bh
   0 (G ((dt 9).comp ![2]) (bh 3 (G ((dt a).comp ![4]) (bh 5 (G ((dt 7).comp ![6]) (ap 7 (ap 7 (G (D
   ![8] w) (G ((fU 7).comp ![9,1]) (D ![7,8,9] kp))))))))))
 exact Q.congr λ v=>by
  simp only[aN,iA,f7,qH,iD]
  exact⟨λ⟨_,_,x,y,_,_,z,A,_,_,c,B,_,_,_,_,C,R,S⟩=>x.trans (by rw[y,z,A,c,B,S,C,R]),λ E=>⟨_,_,E,rfl,_
   ,_,rfl,rfl,_,_,rfl,rfl,
    _,by simp,_,by simp,rfl,rfl,rfl⟩⟩
private def pa{n:N}(a:F0 n){P:(F0 n->Z)->Z->Prop}(j:aq (n+1) (λ w=>P (λ k=>w (kS k)) (w (fL n)))):aq
  n (λ v=>∃b∈v a,∃c∈b,∃d∈c,∃e∈d,∃f∈e,∃g∈f,∃h∈g,∃i∈h,∃l∈i,P v l):=ap a (ap (fL n) (ap (fL (n+1)) (ap
  (fL (n+2)) (ap (fL (n+3)) (ap (fL (n+4)) (ap (fL (n+5)) (ap (fL (n+6)) (ap (fL (n+7)) ((j.comp (fJ
  (fL (n+8)) λ k=>(kS (kS (kS k))).castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)).congr λ _
  =>by simp only[fA,lL,lC])))))))))
private lemma m5(a b:N)(c:Z){P:Z->Prop}(o:P c):let f:=iA a (f7 (i3 a b) (iD c))
   ∃d∈f,∃e∈d,∃g∈e,∃h∈g,∃i∈h,∃j∈i,∃k∈j,∃l∈k,∃m∈l,P m:=
 ⟨{O 9,(O a).pair (f7 (i3 a b) (iD c))},by
  simp[iA,I],
  (O a).pair (f7 (i3 a b) (iD c)),by simp,
  {O a,f7 (i3 a b) (iD c)},by simp[I],
  f7 (i3 a b) (iD c),by simp,
  {O 7,{i8 (i3 a b),iD c}},by simp[f7,qH,iD,I],
  {i8 (i3 a b),iD c},by simp,
  iD c,by simp,{O 7,c},by simp[iD,I],c,by simp,o⟩
private def ss(o g:Z):Prop:=av g o/\∀r∈o,∀q∈g,∀k∈q,∀p∈k,q=I r p->∃l∈p,∃j∈l,∃m∈p,∃s∈m,p=I j s/\(∃a∈j,
 ∃b∈a,∃c∈b,∃d∈c,∃e∈d,∃f∈e,∃h∈f,∃i∈h,∃t∈i,o4 g r t true/\j=iA 1 (f7 (i3 1 0) (iD t)))/\(∃a∈s,∃b∈a,∃c∈
 b,∃d∈c,∃e∈d,∃f∈e,∃h∈f,∃i∈h,∃u∈i,o4 g r u false/\s=iA 0 (f7 (i3 0 1) (iD u)))
private def p7:aq 2 (λ v=>ss (v 0) (v 1)):=(G (D ![1,0] cM) (aw 0 (aB 1 2 (bh 3 ((G (pa 4 (G ((p6
 true).comp ![1,2,6]) ((o5 1 0).comp ![4,6]))) (pa 5 (G ((p6 false).comp ![1,2,6]) ((o5 0 1).comp ![
 5,6])))))))))
private def dR(o:Z):Y:= @dite _ (∃ξ,o=an ξ) (pD _) (λ h=>cH h) (λ _=>0)
private lemma a4(a:Y):dR (an a)=a:=by
 have h:∃b,an a=an b:=⟨a,rfl⟩;unfold dR;rw[d1 h];exact bl (cS h).symm
private def gy(a:Y):Z:=a9 (an a) λ o=>(ks (dR o)).1.pair (ks (dR o)).2
private lemma mH(j:Y)(g:Z):ss (an j) g↔g=gy j:=by
 have f:∀(t:Z) (b:Y) (c:b<j) (d:av t (an j)) (k:∀e<b,aF t (an e)=(ks e).1.pair (ks e).2) (B:Z) (snd:
  Bool),o4 t (an b) B snd↔B=zR λ i:(qO b).α=>if snd then(ks (tI (qO b).r i)).2 else(ks (tI (qO b).r
  i)).1:=by
   intro t b c d k B snd
   have h:∀e<b,∀y,(∀q∈t,∀u∈q,∀p∈u,q=I (an e) p->∀v∈p,∀r∈v,∀w∈p,∀s∈w,p=I r s->(if snd then y=s else y
    =r))↔y=(if snd then(ks e).2 else(ks e).1):=λ e a y=>by
     rw[ad d (aj.2 (l3 a c)),k e a,b3];cases snd<;>simp
   constructor
   . rintro⟨E,Q⟩;ext y;rw[mR];constructor
     . intro F;have⟨o,m,H⟩:=E y F
       obtain⟨e,a,rfl⟩:=(ar b o).1 m;obtain⟨i,rfl⟩:=fu a;exact⟨i,((h _ a y).1 H).symm⟩
     . rintro⟨i,rfl⟩
       obtain⟨R,J,H⟩:=Q _ (aj.2 (tS i));exact((h _ (tS i) R).1 H)▸J
   . rintro rfl;refine⟨λ y F=> ?_,λ o m=> ?_⟩
     . obtain⟨i,rfl⟩:=mR.1 F
       exact⟨_,aj.2 (tS i),(h _ (tS i) _).2 rfl⟩
     . obtain⟨e,a,rfl⟩:=(ar b o).1 m
       obtain⟨i,rfl⟩:=fu a;exact⟨_,mR.2 ⟨i,rfl⟩,(h _ a _).2 rfl⟩
 constructor
 . rintro⟨d,x⟩
   have l:∀b,b<j->aF g (an b)=(ks b).1.pair (ks b).2:=λ b=>wellFounded_lt.induction (C:=λ b=>b<j->aF
    g (an b)=(ks b).1.pair (ks b).2) b λ b M c=>by
       obtain⟨S,W,P,T,E⟩:=aN.1 ((ad d (aj.2 c)).1 (x _ (aj.2 c)))
       obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,U,_,K,rfl⟩:=T
       obtain⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,V,_,L,rfl⟩:=E
       have z:=(f g b c d (λ e a=>M e a (l3 a c)) U true).1 K
       have A:=(f g b c d (λ e a=>M e a (l3 a c)) V false).1 L
       simp only[Bool.false_eq_true,↓reduceIte] at z A;rw[z,A] at P;rw[P,ow b]
   refine bA d (ab _ _) λ o m=> ?_;obtain⟨b,c,rfl⟩:=(ar j o).1 m;dsimp only[gy];rw[ah _ m,a4,l b c]
 . rintro rfl
   have d:av (gy j) (an j):=ab _ _
   have l:∀e <j,aF (gy j) (an e)=(ks e).1.pair (ks e).2:=λ e a=>by
     dsimp only[gy];rw[ah _ (aj.2 a),a4]
   refine⟨d,λ o m=> ?_⟩;obtain⟨b,c,rfl⟩:=(ar j o).1 m;rw[ad d m,l b c];refine aN.2 ⟨_,_,rfl,?_,?_⟩
   . rw[show(ks b).1=_ from cA Prod.fst (ow b)]
     refine m5 1 0 _ ⟨?_,rfl⟩;rw[f _ b c d (λ e a=>l e (l3 a c)) _ true];simp
   . rw[show(ks b).2=_ from cA Prod.snd (ow b)]
     refine m5 0 1 _ ⟨?_,rfl⟩;rw[f _ b c d (λ e a=>l e (l3 a c)) _ false];simp
private def sw(snd:Bool):aq 3 (λ v=>∀q∈v 2,∀c∈q,∀p∈c,q=I (v 0) p->∀d∈p,∀a∈d,∀e∈p,∀b∈e,p=I a b->(if
 snd then v 1=b else v 1=a)):=by
 have f:aq 5 (λ v=>if snd then v 1=v 4 else v 1=v 3):=by
  cases snd
  . exact(dE 1 3).congr λ _=>by simp
  . exact(dE 1 4).congr λ _=>by simp
 exact aB 2 0 (dk 3 (D ![0,1,2,4,5] f))
private lemma rr{M:Z}(h:KP M)(E:Y)(w:an E∈M):mG E∈M:=by
 have k:∀b (f:an b∈M),gy b∈M->(zR λ i:(qO b).α=>(ks (tI (qO b).r i)).1)∈M/\(zR λ i:(qO b).α=>(ks (tI
  (qO b).r i)).2)∈M:=by
  intro b f X
  have one:∀(snd:Bool),(zR λ i:(qO b).α=>if snd then(ks (tI (qO b).r i)).2 else(ks (tI (qO b).r i)
    ).1)∈M:=λ snd=>by
   rcases cv h (sw snd) ![gy b] (fC X e0) f (λ o=>if snd then(ks (dR o)).2 else(ks (dR o)).1) (λ o c
    y _=>by
      obtain⟨ζ,_,rfl⟩:=(ar b o).1 c;have J:av (gy b) (an b):=ab _ _;refine((ad J c).trans ?_).symm
      dsimp only[gy];rw[ah _ c,a4,b3];cases snd<;>simp)
     (λ o c=>by
      have hp:=bG h _ X _ (a5 (ab _ _) c);have K:=(bF h hp).2;dsimp only[gy] at K;rw[ah _ c] at K
      have x:=bF h K;cases snd;exact x.1;exact x.2) with ⟨D_,L,P⟩
   convert L using 1;ext y;simp only[mR,P];constructor
   . rintro⟨i,rfl⟩
     exact⟨_,aj.2 (tS i),by rw[a4];rfl⟩
   . rintro⟨o,c,rfl⟩
     obtain⟨ζ,p,rfl⟩:=(ar b o).1 c;obtain⟨i,rfl⟩:=fu p;exact⟨i,by rw[a4]⟩
  exact⟨by simpa using one false,by simpa using one true⟩
 have z:∀b:Y,an b∈M->gy b∈M:=wellFounded_lt.fix (C:=λ b=>an b∈M->gy b∈M) λ b Q f=>by
   have R:∀a <b,(ks a).1.pair (ks a).2∈M:=λ a d=>by
     have j:=bG h _ f _ (aj.2 d);have⟨r,S⟩:=k a j (Q a d j)
     obtain⟨_,hR,_,_,_,_,_,A,_,l,_,_,m,_⟩:=dv h;rw[ow a]
     exact ba h (l 1 _ (m _ (hR 1 0) _ (A _ S))) (l 0 _ (m _ (hR 0 1) _ (A _ r)))
   rcases cv h (D ![0,1] p7) ![] (e0) f (λ o=>gy (dR o)) (λ o c g _=>by
      obtain⟨a,_,rfl⟩:=(ar b o).1 c;rw[a4];exact(mH a g).symm)
     (λ o c=>by
      obtain⟨a,d,rfl⟩:=(ar b o).1 c;rw[a4];exact Q a d (bG h _ f _ c))
     with ⟨au,B,s⟩
   let _:=B;let _:=s;have hP:=dI 2 (qG 1 (G (dE 2 0) (aq.true_ 4)));let _:=hP
   have t:∀a <b,gy (oS a)∈M:=λ a d=>by
     have j:=bG h _ f _ (aj.2 d)
     have T:gy (oS a)=iT ((an a).pair ((ks a).1.pair (ks a).2)) (gy a):=by
      ext q;simp only[gy,bo,bf,mI]
      exact⟨λ⟨o,U,F⟩=>U.elim (λ e=>oI (by subst e;rwa[a4] at F)) λ c=>oR ⟨o,c,F⟩,λ U=>U.elim (λ e=>⟨
       an a,oI rfl,by rw[a4];exact e⟩) λ⟨o,c,F⟩=>⟨o,oR c,F⟩⟩
     rw[T];exact b9 h (ba h j (R a d)) (Q a d j)
   rcases f4 h (G (D ![2,0] ck) (D ![2,1] p7)) ![] (e0) f (λ o=>gy (oS (dR o))) (λ o c g _=>by
      obtain⟨a,_,rfl⟩:=(ar b o).1 c;rw[a4]
      exact⟨λ T=>⟨an (oS a),(bf a).symm▸b9 h (bG h _ f _ c) (bG h _ f _ c),bf a,(mH (oS a) g).2 T⟩,
       λ⟨so,_,V,hw⟩=>(mH (oS a) g).1 (by have e:so=iT (an a) (an a):=V;rw[bf,<-e];exact hw)⟩)
     (λ o c=>by
      obtain⟨a,d,rfl⟩:=(ar b o).1 c;rw[a4];exact t a d) with ⟨ag,u,v⟩
   convert c9 h u using 1;ext q;simp only[mU,v];constructor
   . intro H;obtain⟨o,c,rfl⟩:=bo.1 H
     obtain⟨a,d,rfl⟩:=(ar b o).1 c
     exact⟨_,⟨an a,c,rfl⟩,bo.2 ⟨an a,by
      rw[a4,bf];exact mI.2 (oI rfl),rfl⟩⟩
   . rintro⟨_,⟨o,c,rfl⟩,H⟩
     obtain⟨a,d,rfl⟩:=(ar b o).1 c;rw[a4] at H;obtain⟨o',W,rfl⟩:=bo.1 H
     obtain⟨ζ,p,rfl⟩:=(ar _ o').1 W;exact bo.2 ⟨_,aj.2 (l2 (lS.1 p) d),rfl⟩
 have⟨r,_⟩:=k E w (z E w);exact(dv h).2.2.2.2.2.2.2.2.2.1 0 _ ((dv h).2.2.2.2.2.2.2.1 _ r)
private def od:=dI 2 (dA 1 (dX 0 (dX 0 (D ![2,3,4] bx))))
private def tA:=dI 5 ((D ![0] bJ).neg.conj (G (D ![0,1] od) (G (D ![0,2] od) (G (D ![3,0] dq) (D ![4
 ,0] dq)))))
private def pb(f A R a g:Z):Prop:=(∀p∈f,∃x∈A,∃y∈a,p=I x y)/\(∀x∈A,∃y∈a,I x y∈f/\∀h∈a,I x h∈f->h=y)/\
 (∀y∈a,∃x∈A,I x y∈f/\∀i∈A,I i y∈f->i=x)/\(∀b∈A,∀c∈A,∀d∈a,∀e∈a,I b d∈f->(I c e)∈f->(I b c∈R↔(I d e)∈g
 ))
private lemma kX{f A R a b:Z}:pb f A R a b↔SI f A (rR R A) a b:=aR λ _=>aR λ _=>aR λ _=>f2 λ c e=>f2
  λ d g=>f2 λ _ _=>f2 λ _ _=>pR λ _=>pR λ _=>iff_congr ⟨λ h=>mS.2 ⟨h,c,e,d,g,rfl⟩,λ h=>(mS.1 h).1⟩
  iR
private def p9:=dI 5 (G (dA 0 (dX 1 (dX 3 (D ![5,6,7] bx)))) (G (dA 1 (dX 3 (G (D ![5,6,0] aJ) (dA 3
 ((D ![5,7,0] aJ).imp (dE 7 6)))))) (G (dA 3 (dX 1 (G (D ![6,5,0] aJ) (dA 1 ((D ![7,5,0] aJ).imp (dE
 7 6)))))) (dA 1 (dA 1 (dA 3 (dA 3 ((D ![5,7,0] aJ).imp ((D ![6,8,0] aJ).imp ((D ![5,6,2] aJ).iff (D
 ![7,8,4] aJ)))))))))))
private def k4(A i j:Z):Prop:=av j i/\(∀e∈i,e=∅->∀q∈j,∀a∈q,∀z∈a,q=I e z->(∀f∈z,f=∅)/\(∃f∈z,f=∅))/\(∀
 m∈i,∀o∈i,o=iT m m->∀b∈j,∀d∈b,∀k∈d,b=I m k->∀c∈j,∀h∈c,∀l∈h,c=I o l->(∀f∈l,∃g∈k,∃x∈A,f=iT (I m x) g)
 /\(∀g∈k,∀x∈A,∃f∈l,f=iT (I m x) g))
private def ig:aq 3 (λ v=>k4 (v 0) (v 1) (v 2)):=(G (D ![2,1] cM) (G (aw 1 ((D ![3] bJ).imp (aB 2 3
 (G (aw 4 (D ![5] bJ)) (ap 4 (D ![5] bJ)))))) (aw 1 (aw 1 ((D ![4,3] ck).imp (aB 2 3 (aB 2 4 ((G (aw
 6 (ap 5 (ap 0 (D ![7,3,9,8] eQ)))) (aw 5 (aw 0 (ap 6 (D ![9,3,8,7] eQ)))))))))))))
private def aV(A:Z):Z:=a9 al λ k=>aE (O (aT k)) A
private lemma lv(A c u:Z)(v:∀x∈c,∃k,x=O k/\∀j <k,O j∈c):k4 A c u↔u=a9 c (λ x=>aE (O (aT x)) A):=by
 have d:av (a9 c λ x=>aE (O (aT x)) A) c:=ab _ _
 refine⟨λ⟨l,o,z⟩=>bA l d λ x a=> ?_,λ e=>e▸⟨d,λ _ w p=>(ad d w).2 (by
   subst p;rw[ah _ w,show(∅:Z)=O 0 from rfl,ae,jR A];exact⟨λ _=>m1.1,∅,m1.2 rfl,rfl⟩),
  λ k b H g B=>(ad d b).2 ((ad d g).2 (by
   obtain⟨j,rfl,_⟩:=v k b;subst B;rw[ah _ b,ah _ g,ae,show iT (O j) (O j)=O (j+1) from rfl,ae]
   exact⟨λ _=>cJ.1,λ q r x a=>⟨_,cJ.2 ⟨q,r,x,a,rfl⟩,rfl⟩⟩))⟩⟩
 obtain⟨k,rfl,i⟩:=v x a;rw[ah _ a,ae]
 induction k with
 |zero=>
  obtain⟨m,_,s,rfl⟩:=(ad l a).1 (o _ a rfl);rw[jR A];ext f;exact⟨λ h=>m1.2 (m f h),λ h=>m1.1 h▸s⟩
 |succ k C=>
  have b:=i k (n4 k);obtain⟨m,y⟩:=(ad l a).1 ((ad l b).1 (z _ b _ a rfl))
  rw[C (λ j E=>i j (n7 E)) b] at m y;ext f;rw[cJ]
  exact⟨m f,λ⟨q,r,x,a,e⟩=>let⟨J,t,F⟩:=y q r x a;e.trans F.symm▸t⟩
private lemma iJ(A a:Z):k4 A al a↔a=aV A:=lv A al a λ _ b=>
 let⟨k,e⟩:=aa.1 b;⟨k,e,λ j _=>aa.2 ⟨j,rfl⟩⟩
private lemma dD{M A:Z}(h:KP M)(b:A∈M):aV A∈M:=by
 have a:aq 4 (λ v=>(∀f∈v 2,∃g∈v 1,∃x∈v 3,f=iT (I (v 0) x) g)/\(∀g∈v 1,∀x∈v 3,∃f∈v 2,f=iT (I (v 0) x)
   g)):=(G (aw 2 (ap 1 (ap 3 (D ![4,0,6,5] eQ)))) (aw 1 (aw 3 (ap 2 (D ![6,0,5,4] eQ)))))
 exact e8 h a ![A] (fC b e0) (λ n=>aE (O n) A) (b8 h b 0) (b8 h b) λ n y=>⟨λ⟨l,m⟩=>zE λ f=>(⟨λ c=>l
  f c,λ⟨g,d,x,e,i⟩=>by
   have⟨o,j,k⟩:=m g d x e;exact i.trans k.symm▸j⟩:f∈y↔_).trans cJ.symm,
  λ i=>i▸⟨λ _ c=>cJ.1 c,λ g d x e=>⟨_,cJ.2 ⟨g,d,x,e,rfl⟩,rfl⟩⟩⟩
private def lH(A c d e:Z):Prop:=k4 A c d/\(∀u∈e,∃n∈c,∀q∈d,∀a∈q,∀b∈a,q=I n b->u∈b)/\(∀n∈c,∀q∈d,∀a∈q,∀
 b∈a,q=I n b->b⊆e)
private def nn:=dI 4 (G (D ![0,1,2] ig) (G (dA 3 (dX 1 (dy 2 5 (dM 4 6)))) (dA 1 (dy 2 4 (D ![5,3]
 dq)))))
private lemma jJ(A c d:Z):lH A al c d↔c=aV A/\d=dK A:=by
 refine⟨λ⟨g,h,i⟩=> ?_,λ⟨j,e⟩=> ?_⟩
 . have rfl':=(iJ A c).1 g;subst rfl'
   refine⟨rfl,zE λ u=>(⟨λ b=> ?_,λ⟨n,f⟩=> ?_⟩:u∈d↔_).trans cx.symm⟩
   . have⟨k,a,l⟩:=h u b;obtain⟨n,rfl⟩:=aa.1 a
     have:=(ad (ab _ _) a).1 l;rw[ah _ a,ae] at this;exact⟨n,this⟩
   . have a:=aa.2 ⟨n,rfl⟩
     have:=(ad (ab _ _) a).1 (i _ a);rw[ah _ a,ae] at this;exact this f
 . subst j;subst e;refine⟨(iJ A _).2 rfl,λ u b=> ?_,λ k a=> ?_⟩
   . have⟨n,f⟩:=cx.1 b
     have a:=aa.2 ⟨n,rfl⟩;refine⟨_,a,(ad (ab _ _) a).2 ?_⟩;rwa[ah _ a,ae]
   . obtain⟨n,rfl⟩:=aa.1 a
     refine(ad (ab _ _) a).2 ?_;rw[ah _ a,ae];exact λ _ b=>cx.2 ⟨n,b⟩
private def pS:=dI 4 (G (dA 3 (dX 1 (G (D ![4,5] cM) (dA 5 (dy 4 6 (dM 7 0)))))) (dA 1 (dA 2 ((dA 4
 (dX 5 (dX 7 (dX 8 (D ![7,6,9] bx))))).imp (dX 3 (D ![6,5,4] ff))))))
private lemma lJ{U o:Z}(A:U≠∅):((∀s∈o,∃V∈b6 al,av s V/\∀k∈V,∀q∈s,∀a∈q,∀y∈a,q=I k y->y∈U)/\(∀V∈b6 al,
  ∀g∈dK U,(∀k∈V,∃q∈g,∃a∈q,∃y∈a,q=I k y)->∃s∈o,s=bP g V))↔o=bj U:=by
 constructor
 . rintro⟨B,C⟩;ext s;rw[dg];constructor
   . intro j;have⟨V,f,d,e⟩:=B s j
     exact⟨V,f,ak.2 ⟨d,λ k b=>(ad d b).1 (e k b)⟩⟩
   . rintro⟨V,f,j⟩
     have⟨d,e⟩:=ak.1 j;have⟨n,c⟩:=iQ f;have⟨l,h⟩:=dV.1 A
     let g:=a9 (O n) λ k=> @ite _ (k∈V) (pD _) (aF s k) l
     have p:g∈dK U:=cx.2 ⟨n,ak.2
      ⟨ab _ _,λ k b=>by
       rw[ah _ b];split_ifs with h';exact e k h';exact h⟩⟩
     obtain⟨E,r,t⟩:=C V f g p (λ k b=>⟨_,a5 (ab _ _) (c b),{k,aF g k},by simp[I],aF g k,by simp,rfl⟩
       );have hss':s=E:=t.symm▸bA d
      (bX (ab _ _) c) λ k b=>by
       rw[bQ (ab _ _) c b,ah _ (c b),i1 b]
     exact hss'▸r
 . rintro rfl;refine⟨λ s j=> ?_,λ V f g p m=> ?_⟩
   . have⟨V,f,u⟩:=dg.1 j
     have⟨d,e⟩:=ak.1 u;exact⟨V,f,d,λ k b=>(ad d b).2 (e k b)⟩
   . have⟨n,v⟩:=cx.1 p
     have⟨i,w⟩:=ak.1 v
     have c:V⊆O n:=λ k b=>by
      obtain⟨q,x,_,_,y,_,rfl⟩:=m k b;obtain⟨F,z,_,t⟩:=(bi.1 i).1 _ x;exact(pI.1 t).1▸z
     exact⟨bP g V,dg.2 ⟨V,f,ak.2 ⟨bX i c,λ k b=>by
       rw[bQ i c b];exact w k (c b)⟩⟩,rfl⟩
private def tT(M w T o r m Q η:Z):Prop:=∃S∈w,∃K∈w,∃P∈w,∃G_∈w,∃H∈w,∃X∈w,∃z∈w,∃t∈w,∃J∈w,∃U∈w,∃R∈w,∃Sr∈
 w,∃A∈w,∃B∈w,∃f∈w,∃g∈w,∃GU∈w,∃C∈w,∃L∈w,∃W∈w,((∀E∈S,E∈T/\M⊆E)/\(∀E∈T,M⊆E->E∈S))/\((∀p∈K,∃x∈S,∃y∈S,p=I
 x y/\nT o x y)/\(∀x∈S,∀y∈S,nT o x y->(I x y)∈K))/\((∀p∈P,∃x∈S,∃c∈o,p=I x c)/\(∀x∈S,∀c∈o,I x c∈P))/\
 lH P o G_ H/\((∀u∈X,u∈H/\jq K o u)/\(∀u∈H,jq K o u->u∈X))/\((∀q∈z,∃u∈X,∃v∈X,q=I u v/\jC K o u v)/\(
 ∀u∈X,∀v∈X,jC K o u v->(I u v)∈z))/\((∀q∈t,∃a∈m,∃b∈X,q=I a b)/\(∀a∈m,∀b∈X,I a b∈t))/\((∀q∈J,∃d∈m,∃h∈
 X,∃e∈m,∃i∈X,∃j∈t,∃l∈t,j=I d h/\l=I e i/\q=I j l/\(I d e∈Q\/(d=e/\(I h i)∈z)))/\(∀d∈m,∀h∈X,∀e∈m,∀i∈X
 ,(I d e∈Q\/(d=e/\(I h i)∈z))->∀j∈t,j=I d h->∀l∈t,l=I e i->(I j l)∈J))/\aS U R Sr A B/\pb f A R X z
 /\pb g B R t J/\lH U o GU C/\((∀s∈L,∃V∈r,av s V/\∀k∈V,∀q∈s,∀a∈q,∀y∈a,q=I k y->y∈U)/\(∀V∈r,∀s∈C,(∀k∈
 V,∃q∈s,∃a∈q,∃y∈a,q=I k y)->∃s'∈L,s'=bP s V))/\fH true U R Sr A B o r L W/\(∃q∈W,∃d∈q,∃χ∈d,∃e∈q,∃F∈e
 ,q=I χ F/\∃h∈F,∃V∈h,∃i∈F,∃Tw∈i,F=I V Tw/\χ=η/\(∅:Z)∈Tw)
private def np:=dI 3 (G (dA 2 (G (dM 3 1) (D ![0,3] dq))) (dA 1 ((D ![0,3] dq).imp (dM 3 2))))
private def rx:=dI 3 (G (dA 2 (dX 0 (dX 0 (G (D ![3,4,5] bx) (D ![1,4,5] rN))))) (dA 0 (dA 0 ((D ![1
 ,3,4] rN).imp (D ![3,4,2] aJ)))))
private def qb:=dI 3 (G (dA 2 (dX 0 (dX 1 (D ![3,4,5] bx)))) (dA 0 (dA 1 (D ![3,4,2] aJ))))
private def sx:=dI 4 (G (dA 3 (G (dM 4 2) (D ![0,1,4] mD))) (dA 2 ((D ![0,1,4] mD).imp (dM 4 3))))
private def sy:=dI 4 (G (dA 3 (dX 2 (dX 2 (G (D ![4,5,6] bx) (D ![0,1,5,6] nl))))) (dA 2 (dA 2 ((D
 ![0,1,4,5] nl).imp (D ![4,5,3] aJ)))))
private def sz:=dI 6 (G (dA 5 (dX 0 (dX 2 (dX 0 (dX 2 (dX 4 (dX 4 ((G (D ![11,7,8] bx) (G (D ![12,9,
 10] bx) (G (D ![6,11,12] bx) (dZ (D ![7,9,1] aJ) (G (dE 7 9) (D ![8,10,3] aJ)))))))))))))) (dA 0 (
 dA 2 (dA 0 (dA 2 ((dZ (D ![6,8,1] aJ) (G (dE 6 8) (D ![7,9,3] aJ))).imp (dA 4 ((D ![10,6,7] bx).imp
 (dA 4 ((D ![11,8,9] bx).imp (D ![10,11,5] aJ)))))))))))
private def tB:aq 8 (λ v=>tT (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)):=ap 1 (ap 1 (ap 1 (ap
 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (ap 1 (
 (G (D ![0,2,8] np) ((G (D ![8,3,9] rx) ((G (D ![8,3,10] qb) ((G (D ![10,3,11,12] nn) ((G (D ![9,3,
 12,13] sx) ((G (D ![9,3,13,14] sy) ((G (D ![5,13,15] qb) ((G (D ![5,6,13,14,15,16] sz) ((G (D ![17,
 18,19,20,21] tA) ((G (D ![22,20,18,13,14] p9) ((G (D ![23,21,18,15,16] p9) ((G (D ![17,3,24,25] nn)
 ((G (D ![17,4,25,26] pS) ((G ((jp true).comp ![17,18,19,20,21,3,4,26,27]) (eE 27 (Q:=λ v a _ b=>a=v
 7/\(∅:Z)∈b) (G (dE 28 7) (D ![30] kH))))))))))))))))))))))))))))))))))))))))))))))))))
private def rP:aq 4 (λ v=>∃S∈v 1,∃K∈v 1,∃r∈v 1,((∀a∈S,a∈v 2/\v 0⊆a)/\(∀a∈v 2,v 0⊆a->a∈S))/\((∀p∈K,∃x
 ∈S,∃y∈S,p=I x y/\nT (v 3) x y)/\(∀x∈S,∀y∈S,nT (v 3) x y->(I x y)∈K))/\iv S K r):=ap 1 (ap 1 (ap 1 (
 G (D ![0,2,4] np) (G (D ![4,3,5] rx) (D ![4,5,6] lk)))))
private lemma hN{M:Z}(h:KP M):∀l:L0 Z,(∀x∈l,x∈M)->∃w∈M,∀x∈l,x∈w
 |[],_=>⟨∅,bL h,λ _ c=>fE (lN c)⟩
 |x::t,hl=>by
  have⟨w,d,a⟩:=hN h t (λ y b=>hl y (qk x b))
  exact⟨iT x w,b9 h (hl x l0) d,λ y b=>by
   obtain rfl|hyt:=lK.1 b
   . exact mI.2 (oI rfl)
   . exact mI.2 (oR (a y hyt))⟩
private lemma jr{α:Y}(ed:LF α):jH (cL α):=by
 have⟨c2,η,bI,bM,bk⟩:=ed;have d:=c2.2.2;let M:=cL α;have c3:=a7 d;have gj:=gO d c3;have⟨gI,g1⟩:=mh d
 intro T hTM hT ⟨b₀,hb₀⟩;let X (H:Z):Prop:=¬iw (gH T H) (p5 (gH T H))
 have bn:∀H∈T,X H↔∃w∈M,tT H w T al (b6 al) ie lc η:=by
  intro H ac;have c4:=bG d T hTM H ac;let S:=gH T H;let K:=p5 S;have Q:=jU d hTM c4;have bW:=oX d Q
  have⟨c5,bO,ef,c6⟩:=qS d Q bW
  have bV:hJ (λ x y:{z//z∈S}=>x.1.pair y.1∈K):=⟨λ x h=>qQ.irrefl ⟨x.1,hT.1 (mS.1 x.2).1⟩ (gJ.1 h
    ).2.2,λ{x y z} h1 h2=>gJ.2 ⟨x.2,z.2,qQ.trans (x:=⟨x.1,hT.1 (mS.1 x.2).1⟩)
         (y:=⟨y.1,hT.1 (mS.1 y.2).1⟩)
         (z:=⟨z.1,hT.1 (mS.1 z.2).1⟩)
         (gJ.1 h1).2.2 (gJ.1 h2).2.2⟩,
     λ{x y} hne=>(qQ.total (x:=⟨x.1,hT.1 (mS.1 x.2).1⟩) (y:=⟨y.1,hT.1 (mS.1 y.2).1⟩) λ e=>hne (sX (
       sJ e))).imp (λ h=>gJ.2 ⟨x.2,y.2,h⟩) (λ h=>gJ.2 ⟨y.2,x.2,h⟩)⟩
  have⟨c7,eg,eC,ei⟩:=mE S K bV
  have am:X H↔EA α (db S K) (ga S K) (cm ie (db S K)) (lZ ie lc (db S K) (ga S K)):=by
    constructor
    . intro c8
      have⟨f,hf⟩:=m8 bV (ds c2.2.1 Q) c8;exact kh α hf
    . intro de cb
      have df:iw (db S K) (ga S K):=by
        have hw:=rM cb
        have lift:∀a,Acc (λ u v:{l//gu (λ x y:{z//z∈S}=>x.1.pair y.1∈K) l}=>ee (λ x y:{z//z∈S}=>
          x.1.pair y.1∈K) u.1 v.1) a->Acc (λ u v:{z//z∈db S K}=>u.1.pair v.1∈ga S K) (eC a):=by
          intro a ha;induction ha with
          |intro a _ ih=>
           exact aI (eC a) λ u hu=>by
            have:=ih (eC.symm u) ((ei (eC.symm u) a).2 (by simpa using hu));simpa using this
        exact⟨λ u=>by simpa using lift (eC.symm u) (hw.apply (eC.symm u))⟩
      have⟨r,_,au,γ,dp,ek⟩:=jo d c5 bO df;have cd:=(nm γ).2.1 _ _ ⟨r,au,ek⟩
      have cf:=(de (mG γ) (rr d γ dp) (nm γ).1).1 cd;have dr:=(nm γ).2.2 _ _ cf
      refine(cS lq).2.2 ⟨λ q=> ?_⟩
      have bv:(∅:Z)∈db S K:=(eC ⟨[],trivial⟩).2|>λ _=>by
        have⟨x₀,cg⟩:=dV.1 c7.1;exact cg|>λ _=>mS.2 ⟨cx.2 ⟨0,ak.2 ⟨bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE
         (nE _ h)⟩,λ _ h=>fE (nE _ h)⟩⟩,by simp[jq]⟩
      have du:∀z:{u//u∈cm ie (db S K)},Acc (λ u v:{u//u∈cm ie (db S K)}=>u.1.pair v.1∈lZ ie lc (db S
        K) (ga S K)) z->∀q:{x//x∈ie},z.1=q.1.pair ∅->Acc (λ u v:{x//x∈ie}=>u.1.pair v.1∈lc) q:=by
        intro z hz;induction hz with
        |intro z _ ih=>
          intro q hzq;refine aI q λ q' el=> ?_
          have hz':q'.1.pair ∅∈cm ie (db S K):=aM.2 ⟨q'.1,q'.2,∅,bv,rfl⟩;exact ih ⟨_,hz'⟩ (mS.2 ⟨
            aM.2 ⟨_,hz',z.1,z.2,rfl⟩,q'.1,q'.2,∅,bv,q.1,q.2,∅,bv,by rw[hzq],oI el⟩) q' rfl
      exact du ⟨q.1.pair ∅,aM.2 ⟨q.1,q.2,∅,bv,rfl⟩⟩ (dr.apply _) q rfl
  rw[am,bk _ _ _ _ (ba d c5 bO) (ba d ef c6) c7 eg];constructor
  . rintro⟨U,R,Sr,A,B,dz,J,dC,⟨f,g3,hf⟩,⟨g,g5,hg⟩⟩
    have⟨bz,eo⟩:=bF d dz;have⟨ep,er⟩:=bF d eo;have⟨dF,es⟩:=bF d er;have⟨et,eu⟩:=bF d es
    have⟨W,g6,hW,ax⟩:=(jB d bz ep dF et eu bI bM).1 dC;let P:=cm S al;have dG:=b7 d Q c3
    have hh:=dD d dG;have gm:=fW d dG;have gn:=dD d bz;have ew:=fW d bz;have go:=ia d bz
    let L:L0 Z:=[S,K,P,aV P,dK P,db S K,ga S K,cm ie (db S K),lZ ie lc (db S K) (ga S K),U,R,Sr,A,B,
      f,g,aV U,dK U,bj U,W]
    rcases hN d L (λ z hz=>by
      simp only[L,lK,lN,uU] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>assumption)
      with ⟨w,az,aW⟩
    have m:∀z∈L,z∈w:=aW
    refine⟨w,az,S,m _ (by simp[L]),K,m _ (by simp[L]),P,m _ (by simp[L]),aV P,m _ (by simp[L]),dK P,
     m _ (by simp[L]),db S K,m _ (by simp[L]),ga S K,m _ (by simp[L]),cm ie (db S K),m _ (by simp[L]
     ),lZ ie lc (db S K) (ga S K),m _ (by simp[L]),U,m _ (by simp[L]),R,m _ (by simp[L]),Sr,m _ (by
      simp[L]),A,m _ (by simp[L]),B,m _ (by simp[L]),f,m _ (by simp[L]),g,m _ (by simp[L]),aV U,m _
       (by simp[L]),dK U,m _ (by simp[L]),bj U,m _ (by simp[L]),W,m _ (by simp[L]),⟨λ _ h=>mS.1 h,
       λ _ h1 h2=>mS.2 ⟨h1,h2⟩⟩,⟨λ _ h=>(mS.1 h).2,
       λ _ V _ hy h=>gJ.2 ⟨V,hy,h⟩⟩,
      ⟨λ _ h=>aM.1 h,λ x V c hc=>aM.2 ⟨x,V,c,hc,rfl⟩⟩,
      (jJ P _ _).2 ⟨rfl,rfl⟩,
      ⟨λ _ h=>mS.1 h,λ _ h1 h2=>mS.2 ⟨h1,h2⟩⟩,
      ⟨λ _ h=>(mS.1 h).2,λ u hu v hv hl=>mS.2 ⟨aM.2 ⟨u,hu,v,hv,rfl⟩,u,hu,v,hv,rfl,hl⟩⟩,
      ⟨λ _ h=>aM.1 h,λ a ha b hb=>aM.2 ⟨a,ha,b,hb,rfl⟩⟩,
      ⟨λ _ hq=>by
        obtain⟨t,i,C,j,E,o,F,s,rfl,hc⟩:=(mS.1 hq).2
        exact⟨t,i,C,j,E,o,F,s,_,aM.2 ⟨t,i,C,j,rfl⟩,_,aM.2 ⟨E,o,F,s,rfl⟩,rfl,rfl,rfl,hc⟩,
       λ t i C j E o F s hc gs cl a2 gx cr a3=>a2▸a3▸mS.2 ⟨aM.2 ⟨_,a2▸cl,_,a3▸cr,rfl⟩,t,i,C,j,E,o,F,
        s,rfl,hc⟩⟩,
      J,kX.2 hf,kX.2 hg,
      (jJ U _ _).2 ⟨rfl,rfl⟩,(lJ J.1).2 rfl,hW,ax⟩
  . rintro⟨w,az,S',_,K',_,P',_,hk,_,hm,_,X',_,eG,_,eJ,_,eT,_,U,dO,R,dQ,Sr,dS,A,dW,B,d0,f,e1,g,e2,GU,
    _,ho,_,FU,_,W,e4,⟨cs,cu⟩,⟨cz,cB⟩,⟨e5,fa⟩,fb,⟨fc,fd⟩,⟨d3,d4⟩,⟨fe,fi⟩,⟨d5,d6⟩,J,hf,hg,d7,fm,hW,ax⟩
    have cF:S'=S:=zE λ z=>⟨λ h=>mS.2 (cs z h),λ h=>cu z (mS.1 h).1 (mS.1 h).2⟩;subst cF
    have eK:K'=K:=zE λ p=>⟨λ h=>by
       rcases cz p h with ⟨x,V,y,hy,rfl,hl⟩;exact gJ.2 ⟨V,hy,hl⟩,
       λ h=>by rcases (mS.1 h).2 with ⟨x,V,y,hy,rfl,hl⟩;exact cB x V y hy hl⟩
    subst eK;have eP:P'=cm S al:=zE λ p=>⟨λ h=>aM.2 (e5 p h),λ h=>by
      rcases aM.1 h with ⟨x,V,c,hc,rfl⟩;exact fa x V c hc⟩;subst eP;obtain⟨rfl,rfl⟩:=(jJ _ _ _).1 fb
    have eX:X'=db S K:=zE λ u=>⟨λ h=>mS.2 (fc u h),λ h=>fd u (mS.1 h).1 (mS.1 h).2⟩;subst eX
    have fq:eG=ga S K:=zE λ q=>⟨λ h=>by
          obtain⟨u,hu,v,hv,rfl,hl⟩:=d3 q h;exact mS.2 ⟨aM.2 ⟨u,hu,v,hv,rfl⟩,u,hu,v,hv,rfl,hl⟩,
       λ h=>by
          obtain⟨u,hu,v,hv,rfl,hl⟩:=(mS.1 h).2;exact d4 u hu v hv hl⟩
    subst fq;have fs:eJ=cm ie (db S K):=zE λ q=>⟨λ h=>aM.2 (fe q h),λ h=>by
      rcases aM.1 h with ⟨a,ha,b,hb,rfl⟩;exact fi a ha b hb⟩;subst fs
    have fv:eT=lZ ie lc (db S K) (ga S K):=zE λ q=>⟨λ h=>by
          obtain⟨t,i,C,j,E,o,F,s,_,p1,_,p2,rfl,rfl,rfl,hc⟩:=d5 q h
          exact mS.2 ⟨aM.2 ⟨_,p1,_,p2,rfl⟩,t,i,C,j,E,o,F,s,rfl,hc⟩,
       λ h=>by
          obtain⟨t,i,C,j,E,o,F,s,rfl,hc⟩:=(mS.1 h).2
          exact d6 t i C j E o F s hc _ (aM.2 ⟨t,i,C,j,rfl⟩) rfl _ (aM.2 ⟨E,o,F,s,rfl⟩) rfl⟩
    subst fv;obtain⟨rfl,rfl⟩:=(jJ _ _ _).1 d7;have fz:=(lJ J.1).1 fm;subst fz
    have tM:∀{z},z∈w->z∈M:=bG d w az _;exact⟨U,R,Sr,A,B,ba d (tM dO) (ba d (tM dQ) (ba d (tM dS) (ba
      d (tM dW) (tM d0)))),J,(jB d (tM dO) (tM dQ) (tM dS) (tM dW) (tM d0) bI bM).2 ⟨W,tM e4,hW,ax⟩,
      ⟨f,tM e1,kX.1 hf⟩,⟨g,tM e2,kX.1 hg⟩⟩
 have fB:∀H∈T,¬X H↔∃w∈M,∃S∈w,∃K∈w,∃r∈w,((∀τ∈S,τ∈T/\H⊆τ)/\(∀τ∈T,H⊆τ->τ∈S))/\((∀p∈K,∃x∈S,∃y∈S,p=I x y
  /\nT al x y)/\(∀x∈S,∀y∈S,nT al x y->(I x y)∈K))/\iv S K r:=by
  intro H ac;simp only[X,cN];let S:=gH T H;let K:=p5 S;have Q:=jU d hTM (bG d T hTM H ac)
  have bW:=oX d Q;constructor
  . intro cb
    have⟨r,hA,au,_⟩:=jo d Q bW cb
    rcases hN d [S,K,r] (λ z hz=>by
      simp only[lK,lN,uU] at hz
      rcases hz with rfl|rfl|rfl<;>assumption) with ⟨w,az,aW⟩
    exact⟨w,az,S,aW _ (by simp),K,aW _ (by simp),r,aW _ (by simp),⟨λ _ h=>mS.1 h,λ _ h1 h2=>mS.2 ⟨h1
     ,h2⟩⟩,⟨λ _ h=>(mS.1 h).2,λ x V y hy h=>gJ.2 ⟨V,hy,h⟩⟩,au⟩
  . rintro⟨_,_,S',_,K',_,r,_,⟨cs,cu⟩,⟨cz,cB⟩,au⟩
    have cF:S'=S:=zE λ z=>⟨λ h=>mS.2 (cs z h),λ h=>cu z (mS.1 h).1 (mS.1 h).2⟩;subst cF
    have eK:K'=K:=zE λ p=>⟨λ h=>by
       rcases cz p h with ⟨x,V,y,hy,rfl,hl⟩;exact gJ.2 ⟨V,hy,hl⟩,
       λ h=>by rcases (mS.1 h).2 with ⟨x,V,y,hy,rfl,hl⟩;exact cB x V y hy hl⟩
    subst eK;exact qJ au
 have fV:T.sep X∈M:=lV d tB
  (D ![0,1,2,3] rP)
  ![T,al,b6 al,ie,lc,η]
  (by intro k;repeat (first|exact f0 k|(refine fC ?_ (λ k=> ?_) k;· assumption)))
  hTM X bn fB
 have f1:av (∅:Z) (O 0):=bi.2 ⟨λ _ h=>fE (nE _ h),λ _ h=>fE (nE _ h)⟩;refine je d fV (λ _ h=>(mS.1 h
   ).1) (mS.2 ⟨hT.2.1,(gg hT hT.2.1 f1).2 ⟨b₀,by ext p;simp[bp,bo,O],hb₀⟩⟩) λ H ac n hd=> ?_
 have⟨b,eb,hb⟩:=(gg hT (mS.1 ac).1 hd).1 (mS.1 ac).2
 have he:iT ((O n).pair (O (b n))) H=bp (n+1) b:=by
  refine bA (cj hd (be _)) (ab _ _) λ z hz=> ?_;have hz':z∈O (n+1):=hz
  change _=aF (a9 (O (n+1)) _) z;rw[ah _ hz'];obtain rfl|hzn:=mI.1 hz
  . rw[cU hd (be _),ae]
  . rw[cK hd (be _) hzn,eb]
    dsimp only[bp];rw[ah _ hzn]
 exact⟨b n,mS.2 ⟨he.symm▸hb (n+1),(gg hT (he.symm▸hb (n+1)) (cj hd (be _))).2 ⟨b,he,hb⟩⟩⟩
private def nK(a:Z):Prop:=(∅:Z)∈a/\(∀x∈a,fR x/\(x=∅\/∃y∈a,x=iT y y))/\(∀x∈a,∃y∈a,y=iT x x)
private def iK:aq 1 (λ v=>nK (v 0)):=(G (D ![0] kH) (G (aw 0 (G (D ![1] kI) (dZ (D ![1] bJ) (ap 0 (D
 ![1,2] ck))))) (aw 0 (ap 0 (D ![2,1] ck)))))
private lemma kD(c:Z):nK c↔c=al:=by
 constructor
 . rintro⟨l,h,m⟩
   have d:∀n:N,O n∈c:=λ n=>by
     induction n with
     |zero=>exact l
     |succ n i=>rcases m _ i with ⟨y,f,rfl⟩;exact f
   have e:∀a:Y,an a∈c->∃n:N,a=n:=wellFounded_lt.fix (C:=λ a=>an a∈c->∃n:N,a=n) λ a i j=>by
      obtain he|⟨y,f,he⟩:=(h _ j).2
      . exact⟨0,bl (he.trans dh.symm)⟩
      . obtain⟨g,rfl⟩:=(dU y).1 (h y f).1
        have k:a=oS g:=bl (he.trans (bf g).symm);obtain⟨n,rfl⟩:=i g (k▸lT g) f
        exact⟨n+1,by rw[k,sA];norm_cast⟩
   ext x;rw[aa]
   refine⟨λ b=> ?_,λ⟨n,o⟩=>o▸d n⟩;obtain⟨a,rfl⟩:=(dU x).1 (h x b).1;obtain⟨n,rfl⟩:=e a b
   exact⟨n,(bZ n).symm⟩
 . rintro rfl
   refine⟨aa.2 ⟨0,rfl⟩,λ x b=> ?_,λ x b=> ?_⟩
   . obtain⟨_|n,rfl⟩:=aa.1 b
     . exact⟨(bZ 0).symm▸b5 0,oI rfl⟩
     . exact⟨(bZ (n+1)).symm▸b5 _,oR ⟨O n,aa.2 ⟨n,rfl⟩,rfl⟩⟩
   . obtain⟨n,rfl⟩:=aa.1 b
     exact⟨O (n+1),aa.2 ⟨n+1,rfl⟩,rfl⟩
private def cY:SF->Z
 | .mem i j=>(O 0).pair (I (O i) (O j))
 | .eq i j=>(O 1).pair (I (O i) (O j))
 | .neg φ=>(I (O 2) (cY φ))
 | .conj φ ψ=>(O 3).pair (I (cY φ) (cY ψ))
 | .all i φ=>(O 4).pair (I (O i) (cY φ))
private lemma eU:fI cY:=by
 intro e;induction e with
 |mem i j=>
  rintro(⟨m,o⟩|⟨_,_⟩|_|⟨_,_⟩|⟨_,_⟩) h<;>(rcases pI.1 h with ⟨a,b⟩;first|(exfalso;have:=ao a;omega)|
   skip)
  have⟨c,d⟩:=pI.1 b;rw[ao c,ao d]
 |eq i j=>
  rintro(⟨_,_⟩|⟨m,o⟩|_|⟨_,_⟩|⟨_,_⟩) h<;>(rcases pI.1 h with ⟨a,b⟩;first|(exfalso;have:=ao a;omega)|
   skip)
  have⟨c,d⟩:=pI.1 b;rw[ao c,ao d]
 |neg e f=>
  rintro(⟨_,_⟩|⟨_,_⟩|p|⟨_,_⟩|⟨_,_⟩) h<;>(rcases pI.1 h with ⟨a,b⟩;first|(exfalso;have:=ao a;omega)|
   skip)
  rw[f b]
 |conj e p g k=>
  rintro(⟨_,_⟩|⟨_,_⟩|_|⟨l,q⟩|⟨_,_⟩) h<;>(rcases pI.1 h with ⟨a,b⟩;first|(exfalso;have:=ao a;omega)|
   skip)
  have⟨c,d⟩:=pI.1 b;rw[g c,k d]
 |all i e f=>
  rintro(⟨_,_⟩|⟨_,_⟩|_|⟨_,_⟩|⟨m,l⟩) h<;>(rcases pI.1 h with ⟨a,b⟩;first|(exfalso;have:=ao a;omega)|
   skip)
  have⟨c,d⟩:=pI.1 b;rw[ao c,f d]
private def co:SF->N
 | .mem i j=>max i j
 | .eq i j=>max i j
 | .neg φ=>co φ+1
 | .conj φ ψ=>max (co φ) (co ψ)+1
 | .all i φ=>max i (co φ)+1
private lemma bq:∀{a:SF} {m:N},co a<m->a6 a<=m
 | .mem _ _,_,h=>by dsimp[co,a6] at h⊢;omega
 | .eq _ _,_,h=>by dsimp[co,a6] at h⊢;omega
 | .neg a,m,h=> @bq a m (by change co a+1<m at h;omega)
 | .conj a ψ,m,h=>by
  dsimp[co] at h;exact max_le (bq (by omega)) (bq (by omega))
 | .all i a,m,h=>by
  dsimp[co,a6] at h⊢;exact max_le (by omega) (bq (by omega))
private lemma bH{M:Z}:∀(a:SF) {e₁ e₂:N->Z},(∀k <a6 a,e₁ k=e₂ k)->(a.Eval M e₁↔a.Eval M e₂)
 | .mem i j,_,_,h=>by
  dsimp[sV,a6] at h⊢;rw[h i (by omega),h j (by omega)]
 | .eq i j,_,_,h=>by
  dsimp[sV,a6] at h⊢;rw[h i (by omega),h j (by omega)]
 | .neg a,_,_,h=>nC (bH a h)
 | .conj a ψ,_,_,h=>aC (bH a λ k b=>h k (l1 b (xL _ _))) (bH ψ λ k b=>h k (l1 b (xR _ _)))
 | .all i a,e₁,e₂,h=>f2 λ x _=>bH a λ k b=>by
  by_cases c:k=i
  . subst c;simp
  . simp only[uN c]
    exact h k (l1 b (xR _ _))
private def qw(k e d c:Z):Prop:=(∃i∈e,∃j∈e,c=I (O 0) (I i j)\/c=I (O 1) (I i j))\/(∃a∈d,c=I (O 2) a)
 \/(∃a∈d,∃b∈d,c=I (O 3) (I a b))\/(∃i∈k,∃a∈d,c=I (O 4) (I i a))
private def qT:=dI 4 (dZ (dX 1 (dX 1 (dZ ((cw 0).comp ![3,4,5]) ((cw 1).comp ![3,4,5])))) (dZ (dX 2
 ((fU 2).comp ![3,4])) (dZ (dX 2 (dX 2 ((cw 3).comp ![3,4,5]))) (dX 0 (dX 2 ((cw 4).comp ![3,4,5])))
 )))
private def cp(n:N):Z:=zR λ p:{a:SF//co a<n}=>cY p.1
private lemma bR{n:N}{c:Z}:c∈cp n↔∃a:SF,co a<n/\c=cY a:=by
 simp only[cp,mR];exact⟨λ⟨⟨a,h⟩,e⟩=>⟨a,h,e.symm⟩,λ⟨a,h,e⟩=>⟨⟨a,h⟩,e.symm⟩⟩
private lemma h7:cp 0=∅:=by ext c;simp[bR]
private lemma dB{k}{c:Z}:c∈cp (k+1)↔qw (O k) (O (k+1)) (cp k) c:=by
 rw[bR];constructor
 . rintro⟨d,g,rfl⟩
   cases d with
   |mem i j=>
     dsimp[co] at g;exact oI ⟨_,ai.2 (by omega),_,ai.2 (by omega),oI rfl⟩
   |eq i j=>
     dsimp[co] at g;exact oI ⟨_,ai.2 (by omega),_,ai.2 (by omega),oR rfl⟩
   |neg d=>
     exact oR (oI ⟨_,bR.2 ⟨d,(by change co _+1<_ at g;omega),rfl⟩,rfl⟩)
   |conj d m=>
     dsimp[co] at g;exact oR (oR (oI ⟨_,bR.2 ⟨d,by omega,rfl⟩,_,bR.2 ⟨m,by omega,rfl⟩,rfl⟩))
   |all i d=>
     dsimp[co] at g;exact oR (oR (oR ⟨_,ai.2 (by omega),_,bR.2 ⟨d,by omega,rfl⟩,rfl⟩))
 . rintro(⟨o,e,r,l,rfl|rfl⟩|⟨a,h,rfl⟩|⟨a,h,b,p,rfl⟩|⟨o,e,a,h,rfl⟩)
   . obtain⟨i,e,rfl⟩:=aG.1 e
     obtain⟨j,l,rfl⟩:=aG.1 l;exact⟨.mem i j,by dsimp[co];omega,rfl⟩
   . obtain⟨i,e,rfl⟩:=aG.1 e
     obtain⟨j,l,rfl⟩:=aG.1 l;exact⟨.eq i j,by dsimp[co];omega,rfl⟩
   . obtain⟨d,f,rfl⟩:=bR.1 h
     exact⟨.neg d,n6 f,rfl⟩
   . obtain⟨d,f,rfl⟩:=bR.1 h
     obtain⟨m,q,rfl⟩:=bR.1 p;exact⟨.conj d m,by dsimp[co];omega,rfl⟩
   . obtain⟨i,e,rfl⟩:=aG.1 e
     obtain⟨d,f,rfl⟩:=bR.1 h;exact⟨.all i d,by dsimp[co];omega,rfl⟩
private lemma rt(n:N):Finite {c:Z//c∈cp n}:=by
 induction n with
 |zero=>
  rw[h7];exact @Finite.of_fintype _ ⟨∅,λ x=>fE (nE _ x.2)⟩
 |succ k v=>
  let S:=(F0 (k+1)×F0 (k+1)×Bool)⊕{c//c∈cp k}⊕
   ({c//c∈cp k}×{c//c∈cp k})⊕(F0 k×{c//c∈cp k})
  have l:Finite S:=by
   obtain⟨m,⟨em⟩⟩:= @Finite.exists_equiv_fin _ v;exact Finite.of_equiv ((F0 (k+1)×F0 (k+1)×Bool)⊕F0
    m⊕(F0 m×F0 m)⊕(F0 k×F0 m)) (Equiv.sumCongr (qK _) (Equiv.sumCongr em.symm (Equiv.sumCongr (
    Equiv.prodCongr em.symm em.symm) (Equiv.prodCongr (qK _) em.symm))))
  let g:S->Z
   | .inl (i,j,false)=>(O 0).pair (I (O i.1) (O j.1))
   | .inl (i,j,true)=>(O 1).pair (I (O i.1) (O j.1))
   | .inr (.inl a)=>(O 2).pair a.1
   | .inr (.inr (.inl (a,b)))=>(I (O 3) (a.1.pair b.1))
   | .inr (.inr (.inr (i,a)))=>(O 4).pair ((O i.1).pair a.1)
  have d:∀c:{z//z∈cp (k+1)},∃s:S,g s=c.1:=λ⟨c,w⟩=>by
   obtain⟨y,h,C,u,rfl|rfl⟩|⟨a,o,rfl⟩|⟨a,o,b,A,rfl⟩|⟨y,h,a,o,rfl⟩:=dB.1 w
   . obtain⟨r,e,rfl⟩:=aG.1 h
     obtain⟨t,f,rfl⟩:=aG.1 u;exact⟨.inl (⟨r,e⟩,⟨t,f⟩,false),rfl⟩
   . obtain⟨r,e,rfl⟩:=aG.1 h
     obtain⟨t,f,rfl⟩:=aG.1 u;exact⟨.inl (⟨r,e⟩,⟨t,f⟩,true),rfl⟩
   . exact⟨.inr (.inl ⟨a,o⟩),rfl⟩
   . exact⟨.inr (.inr (.inl (⟨a,o⟩,⟨b,A⟩))),rfl⟩
   . obtain⟨i,h,rfl⟩:=aG.1 h
     exact⟨.inr (.inr (.inr (⟨_,ai.1 h⟩,⟨a,o⟩))),rfl⟩
  exact @Finite.of_injective _ _ l (λ c=>cH (d c)) λ p q B=>sX ((cS (d p)).symm.trans ((cA g B
   ).trans (cS (d q))))
private lemma fg{M:Z}(h:KP M):∀n:N,cp n∈M
 |0=>h7▸bL h
 |k+1=>by
  have l:∀t A B,A∈M->B∈M->cm {O t} (cm A B)∈M:=λ t _ _ a b=>b7 h (fQ h (bc h t)) (b7 h a b)
  have p:=bc h k;have f:=bc h (k+1);have m:=fg h k;convert jx h (l 0 _ _ f f) (jx h (l 1 _ _ f f) (
    jx h (b7 h (fQ h (bc h 2)) m) (jx h (l 3 _ _ m m) (l 4 _ _ p m)))) using 1
  ext c;simp only[dB,qw,mV,aM,m1,exists_eq_left]
  constructor
  . rintro(⟨i,e,j,g,rfl|rfl⟩|⟨a,d,rfl⟩|⟨a,d,b,o,rfl⟩|⟨i,e,a,d,rfl⟩)
    . exact oI ⟨_,⟨i,e,j,g,rfl⟩,rfl⟩
    . exact oR (oI ⟨_,⟨i,e,j,g,rfl⟩,rfl⟩)
    . exact oR (oR (oI ⟨a,d,rfl⟩))
    . exact oR (oR (oR (oI ⟨_,⟨a,d,b,o,rfl⟩,rfl⟩)))
    . exact oR (oR (oR (oR ⟨_,⟨i,e,a,d,rfl⟩,rfl⟩)))
  . rintro(⟨_,⟨i,e,j,g,rfl⟩,rfl⟩|⟨_,⟨i,e,j,g,rfl⟩,rfl⟩|⟨a,d,rfl⟩|⟨_,⟨a,d,b,o,rfl⟩,rfl⟩|⟨_,⟨i,e,a,d,
    rfl⟩,rfl⟩)
    . exact oI ⟨i,e,j,g,oI rfl⟩
    . exact oI ⟨i,e,j,g,oR rfl⟩
    . exact oR (oI ⟨a,d,rfl⟩)
    . exact oR (oR (oI ⟨a,d,b,o,rfl⟩))
    . exact oR (oR (oR ⟨i,e,a,d,rfl⟩))
private def mi(k f d e:Z):Prop:=(∀c∈e,qw k f d c)/\(∀i∈f,∀j∈f,(∃c∈e,c=I (O 0) (I i j))/\(∃c∈e,c=I (O
 1) (I i j)))/\(∀a∈d,∃c∈e,c=I (O 2) a)/\(∀a∈d,∀b∈d,∃c∈e,c=I (O 3) (I a b))/\(∀i∈k,∀a∈d,∃c∈e,c=I (O 4
 ) (I i a))
private def pc:=dI 4 (G (dA 3 (D ![0,1,2,4] qT)) (G (dA 1 (dA 1 (G (dX 3 ((cw 0).comp ![6,4,5])) (dX
 3 ((cw 1).comp ![6,4,5]))))) (G (dA 2 (dX 3 ((fU 2).comp ![5,4]))) (G (dA 2 (dA 2 (dX 3 ((cw 3
 ).comp ![6,4,5])))) (dA 0 (dA 2 (dX 3 ((cw 4).comp ![6,4,5]))))))))
private lemma iN{k}{g:Z}:mi (O k) (O (k+1)) (cp k) g↔g=cp (k+1):=by
 constructor
 . rintro⟨o,h,p,q,r⟩
   ext c;rw[dB];refine⟨o c,?_⟩
   rintro(⟨i,e,j,l,rfl|rfl⟩|⟨a,d,rfl⟩|⟨a,d,b,m,rfl⟩|⟨i,e,a,d,rfl⟩)
   . obtain⟨_,f,rfl⟩:=(h i e j l).1;exact f
   . obtain⟨_,f,rfl⟩:=(h i e j l).2;exact f
   . obtain⟨_,f,rfl⟩:=p a d;exact f
   . obtain⟨_,f,rfl⟩:=q a d b m;exact f
   . obtain⟨_,f,rfl⟩:=r i e a d;exact f
 . rintro rfl
   exact⟨λ _ s=>dB.1 s,λ i e j l=>⟨⟨_,dB.2 (oI ⟨i,e,j,l,oI rfl⟩),rfl⟩,⟨_,dB.2 (oI ⟨i,e,j,l,oR rfl⟩),
    rfl⟩⟩,λ a d=>⟨_,dB.2 (oR (oI ⟨a,d,rfl⟩)),rfl⟩,λ a d b m=>⟨_,dB.2 (oR (oR (oI ⟨a,d,b,m,rfl⟩))),
    rfl⟩,λ i e a d=>⟨_,dB.2 (oR (oR (oR ⟨i,e,a,d,rfl⟩))),rfl⟩⟩
private def b0:Z:=a9 al λ k=>cp (aT k)
private def k5(h F:Z):Prop:=av F h/\(∀e∈h,e=∅->∀q∈F,∀u∈q,∀z∈u,q=I e z->z=∅)/\(∀k∈h,∀i∈h,i=iT k k->∀a
 ∈F,∀d∈a,∀b∈d,a=I k b->∀c∈F,∀f∈c,∀g∈f,c=I i g->mi k i b g)
private def js:aq 2 (λ v=>k5 (v 0) (v 1)):=(G (D ![1,0] cM) (G (aw 0 ((D ![2] bJ).imp (aB 1 2 (D ![3
 ] bJ)))) (aw 0 (aw 0 ((D ![3,2] ck).imp (aB 1 2 (aB 1 3 (D ![2,3,4,5] pc))))))))
private lemma kE(F:Z):k5 al F↔F=b0:=by
 have a:av b0 al:=ab _ _
 have b:∀n:N,aF b0 (O n)=cp n:=λ n=>by
   unfold b0;rw[ah _ (aa.2 ⟨n,rfl⟩),ae]
 constructor
 . rintro⟨f,g,i⟩
   refine bA f a λ x j=> ?_;obtain⟨n,rfl⟩:=aa.1 j;rw[b n]
   induction n with
   |zero=>
     exact(ad f (aa.2 ⟨0,rfl⟩)).1 (g _ (aa.2 ⟨0,rfl⟩) rfl)|>.trans h7.symm
   |succ k l=>
     have e:=aa.2 ⟨k,rfl⟩;have c:=aa.2 ⟨k+1,rfl⟩;have d:=(ad f c).1 ((ad f e).1 (i _ e _ c rfl))
     rw[l e] at d;exact iN.1 d
 . rintro rfl
   refine⟨a,λ _ h g=> ?_,λ _ e _ c h=> ?_⟩
   . subst g;refine(ad a h).2 ?_
     change aF b0 (O 0)=∅;rw[b 0,h7]
   . obtain⟨k,rfl⟩:=aa.1 e;subst h
     refine(ad a e).2 ((ad a c).2 ?_);have hsk':aF b0 (iT (O k) (O k))=cp (k+1):=b (k+1)
     rw[b k,hsk'];exact iN.2 rfl
private lemma eM{M:Z}(h:KP M):b0∈M:=by
 have a:aq 4 (λ v=>∀c∈v 3,c=iT (v 0) (v 0)->mi (v 0) c (v 1) (v 2)):=aw 3 ((D ![4,0] ck).imp (D ![0,
   4,1,2] pc));exact e8 h a ![al] (fC (a7 h) e0) cp (h7▸bL h) (fg h) λ k y=>⟨λ d=>iN.1 (d _ (aa.2 ⟨k
   +1,rfl⟩) rfl),λ e _ _ b=>b▸iN.2 e⟩
private def iZ(n:N):Z:=zR λ p:{a:SF//a.IsDelta0/\co a<n}=>cY p.1
private lemma eH{n:N}{c:Z}:c∈iZ n↔∃a:SF,a.IsDelta0/\co a<n/\c=cY a:=by
 simp only[iZ,mR];exact⟨λ⟨⟨a,b,d⟩,e⟩=>⟨a,b,d,e.symm⟩,λ⟨a,b,d,e⟩=>⟨⟨a,b,d⟩,e.symm⟩⟩
private def oz(i j a c:Z):Prop:=c=(O 4).pair (i.pair ((O 2).pair ((O 3).pair ((I (O 0) (I i j)).pair
 (I (O 2) a)))))
private def ru:aq 4 (λ v=>oz (v 0) (v 1) (v 2) (v 3)):=by
 have w:aq 4 (λ v=>∃e∈v 3,∃q∈e,∃f∈v 3,∃a∈f,v 3=I q a/\q=O 4/\∃g∈a,∃r∈g,∃v₂∈a,∃b∈v₂,a=I r b/\r=v 0/\∃
   h∈b,∃s∈h,∃i∈b,∃c∈i,b=I s c/\s=O 2/\∃j∈c,∃t∈j,∃k∈c,∃d∈k,c=I t d/\t=O 3/\∃l∈d,∃m∈l,∃o∈d,∃u∈o,d=I m
   u/\m=(O 0).pair (I (v 0) (v 1))/\u=I (O 2) (v 2)):=bh 3 (G ((dt 4).comp ![4]) (bh 5 (G (dE 6 0) (
   bh 7 (G ((dt 2).comp ![8]) (bh 9 (G ((dt 3).comp ![10]) (bh 11 (G ((cw 0).comp ![12,0,1]) ((fU 2
   ).comp ![13,2]))))))))))
 exact w.congr λ v=>by
  simp only[aN,oz];exact⟨λ⟨_,_,x,y,_,_,z,A,_,_,p,B,_,_,C,E,_,_,F,H,J⟩=>x.trans (by
    rw[y,z,A,p,B,C,E,F,H,J]),λ K=>⟨_,_,K,rfl,_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,_,_,rfl,rfl,rfl⟩⟩
private def mj(k f e d c:Z):Prop:=c∈e/\((∃i∈f,∃j∈f,c=I (O 0) (I i j)\/c=I (O 1) (I i j))\/(∃a∈d,c=I
 (O 2) a)\/(∃a∈d,∃b∈d,c=I (O 3) (I a b))\/(∃i∈k,∃j∈k,i≠j/\∃a∈d,oz i j a c))
private def nq:=dI 5 (G (dM 4 2) ((dZ (dX 1 (dX 1 (dZ ((cw 0).comp ![4,5,6]) ((cw 1).comp ![4,5,6]))
 )) (dZ (dX 3 ((fU 2).comp ![4,5])) (dZ (dX 3 (dX 3 ((cw 3).comp ![4,5,6]))) (dX 0 (dX 0 (G ((dE 5 6
 ).neg) (dX 3 (D ![5,6,7,4] ru))))))))))
private lemma jt{k}{c:Z}:c∈iZ (k+1)↔mj (O k) (O (k+1)) (cp (k+1)) (iZ k) c:=by
 rw[eH];constructor
 . rintro⟨f,w,o,rfl⟩
   refine⟨bR.2 ⟨f,o,rfl⟩,?_⟩;cases w with
   |mem i j=>
     dsimp[co] at o;exact oI ⟨_,ai.2 (by omega),_,ai.2 (by omega),oI rfl⟩
   |eq i j=>
     dsimp[co] at o;exact oI ⟨_,ai.2 (by omega),_,ai.2 (by omega),oR rfl⟩
   |neg d=>
     exact oR (oI ⟨_,eH.2 ⟨_,d,(by change co _+1<_ at o;omega),rfl⟩,rfl⟩)
   |conj x y=>
     dsimp[co] at o;exact oR (oR (oI ⟨_,eH.2 ⟨_,x,by omega,rfl⟩,_,eH.2 ⟨_,y,by omega,rfl⟩,rfl⟩))
   | @ball i j g l m=>
     dsimp[co] at o;exact oR (oR (oR ⟨_,ai.2 (by omega),_,ai.2 (by omega),λ e=>l (ao e),_,eH.2 ⟨g,m,
      by omega,rfl⟩,rfl⟩))
 . rintro⟨u,h⟩
   have⟨C,p,q⟩:=bR.1 u
   have mk:∀f:SF,f.IsDelta0->c=cY f->∃g,g.IsDelta0/\co g<k+1/\c=cY g:=λ f d v=>by
     have e:=eU (q.symm.trans v);exact⟨f,d,e▸p,v⟩
   obtain⟨z,s,A,t,e|e⟩|⟨a,r,e⟩|⟨a,r,b,B,e⟩|⟨z,s,A,t,l,a,r,e⟩:=h
   . obtain⟨i,_,rfl⟩:=aG.1 s;obtain⟨j,_,rfl⟩:=aG.1 t
     exact mk (.mem i j) (.mem i j) e
   . obtain⟨i,_,rfl⟩:=aG.1 s;obtain⟨j,_,rfl⟩:=aG.1 t
     exact mk (.eq i j) (.eq i j) e
   . obtain⟨f,d,_,rfl⟩:=eH.1 r;exact mk (.neg f) d.neg e
   . obtain⟨f,d,_,rfl⟩:=eH.1 r;obtain⟨g,m,_,rfl⟩:=eH.1 B
     exact mk (.conj f g) (d.conj m) e
   . obtain⟨i,_,rfl⟩:=aG.1 s;obtain⟨j,_,rfl⟩:=aG.1 t
     obtain⟨f,d,_,rfl⟩:=eH.1 r;exact mk _ (.ball i j (λ h=>l (h▸rfl)) d) e
private def sB:Z:=a9 al λ k=>iZ (aT k)
private lemma rU{M:Z}(h:KP M):sB∈M:=by
 have f:∀n:N,iZ n∈M:=by
  intro n;induction n with
  |zero=>
   have:iZ 0=∅:=by ext c;simp[eH]
   exact this▸bL h
  |succ k p=>
   convert bD h (D ![1,2,3,4,0] nq) ![O k,O (k+1),cp (k+1),iZ k] (by
     intro i;refine fC (bc h k) (fC (bc h (k+1))
      (fC (fg h (k+1)) (fC p e0))) i)
     (fg h (k+1)) (λ _ _=>iR) using 1
   ext c;simp only[mS,jt]
   exact⟨λ b=>⟨b.1,b⟩,λ⟨_,b⟩=>b⟩
 have e:aq 5 (λ v=>∀m∈v 3,m=iT (v 0) (v 0)->∀g∈v 4,∀q∈g,∀a∈q,g=I m a->(∀c∈v 2,mj (v 0) m a (v 1) c)
  /\(∀c∈a,mj (v 0) m a (v 1) c->c∈v 2)):=aw 3 ((D ![5,0] ck).imp (aB 4 5
   (G (aw 2 (D ![0,5,6,1,7] nq)) (aw 6 ((D ![0,5,6,1,7] nq).imp (dM 7 2))))))
 have j:av b0 al:=ab _ _
 exact e8 h e ![al,b0] (fC (a7 h) (fC (eM h) e0)) iZ (f 0) f λ k y=>by
   have d:=aa.2 ⟨k+1,rfl⟩
   have l:aF b0 (O (k+1))=cp (k+1):=by
     unfold b0;rw[ah _ d,ae]
   constructor
   . intro r
     have o:=l▸(ad j d).1 (r _ d rfl)
     ext c;rw[jt];exact⟨o.1 c,λ b=>o.2 c b.1 b⟩
   . rintro rfl _ _ rfl
     refine(ad j d).2 ?_;change (∀c∈iZ (k+1),mj (O k) (O (k+1)) (aF b0 (O (k+1))) (iZ k) c)/\(∀c∈aF
      b0 (O (k+1)),mj (O k) (O (k+1)) (aF b0 (O (k+1))) (iZ k) c->c∈iZ (k+1));rw[l]
     exact⟨λ _ b=>jt.1 b,λ _ _ b=>jt.2 b⟩
private def lP:N×N->N×N
 |(0,b)=>(b+1,0)
 |(a+1,b)=>(a,b+1)
private def br(n:N):N×N:=q4 (0,0) (λ _=>lP) n
private lemma fl(p:N×N):∃n,br n=p:=by
 suffices∀s a b,a+b=s->∃n,br n=(a,b) from this _ p.1 p.2 rfl
 intro s;induction s with
 |zero=>
    intro a b h;obtain⟨rfl,rfl⟩:a=0/\b=0:=by omega
    exact⟨0,rfl⟩
 |succ s e=>
  intro a b h;induction b generalizing a with
  |zero=>
   obtain _|a:=a;· omega
   have⟨n,c⟩:=e 0 a (by omega);exact⟨n+1,by change lP (br n)=_;rw[c,lP]⟩
  |succ b d=>
   have⟨n,c⟩:=d (a+1) (by omega);exact⟨n+1,by change lP (br n)=_;rw[c,lP]⟩
private def eN:Z:=a9 al λ k=>(O (br (aT k)).1).pair (O (br (aT k)).2)
private lemma gK{m:Z}(h:KP m):eN∈m:=by
 have o:=dI 3 (qG 1 (qG 2
    (dZ (G (D ![3] bJ) (G (D ![5,4] ck) (D ![6] bJ))) (G (D ![3,5] ck) (D ![6,4] ck)))))
 let a (n:N):Z:=(O (br n).1).pair (O (br n).2);have f:∀n,a n∈m:=λ n=>ba h (bc h _) (bc h _)
 exact e8 h o ![] (e0) a (f 0) f λ i y=>by
  simp only[aN];refine iY ⟨λ j=> ?_,?_⟩
  . rw[j];refine⟨_,_,rfl,_,_,rfl,?_⟩
    cases g:(br i).1 with
    |zero=>
      have e:br (i+1)=((br i).2+1,0):=by
       change lP (br i)=_;cases q:br i;rw[q] at g;dsimp at g;subst g;rfl
      rw[e];exact oI ⟨rfl,rfl,rfl⟩
    |succ k=>
      have e:br (i+1)=(k,(br i).2+1):=by
       change lP (br i)=_;cases q:br i;rw[q] at g;dsimp at g;subst g;rfl
      rw[e];exact oR ⟨rfl,rfl⟩
  . rintro⟨w,x,s,b,t,j,⟨p,l,r⟩|⟨p,r⟩⟩
    . obtain⟨c,d⟩:=pI.1 (show a i=_ from s)
      refine(j:y=_).trans ?_;rw[show b=_ from l,show t=_ from r,<-d]
      have g:(br i).1=0:=ao (c.trans p)
      have e:br (i+1)=((br i).2+1,0):=by
       change lP (br i)=_;cases q:br i;rw[q] at g;dsimp at g;subst g;rfl
      dsimp[a];rw[e];rfl
    . obtain⟨c,d⟩:=pI.1 (show a i=_ from s)
      have hx':O (br i).1=iT b b:=c.trans p;refine(j:y=_).trans ?_;rw[show t=_ from r,<-d]
      cases g:(br i).1 with
      |zero=>
       have u:b∈iT b b:=mI.2 (oI rfl);rw[<-hx',g] at u;exact(nE _ u).elim
      |succ k=>
       have v:b=O k:=by
        have l:iT (O k) (O k)=iT b b:=by rw[g] at hx';exact hx'
        obtain e|m1_:=mI.1 (l▸mI.2 (oI rfl))
        . exact e.symm
        . obtain e|m2:=mI.1 (l.symm▸mI.2 (oI rfl))
          . exact e
          . exact(mx m1_ m2).elim
       subst v
       have e:br (i+1)=(k,(br i).2+1):=by
        change lP (br i)=_;cases q:br i;rw[q] at g;dsimp at g;subst g;rfl
       dsimp[a];rw[e];rfl
private lemma jX(n:N):(br n).1+(br n).2<=n:=by
 induction n with
 |zero=>rfl
 |succ k c=>
  change (lP (br k)).1+(lP (br k)).2<=k+1
  rcases e:br k with ⟨_|a,b⟩<;>simp only[e,lP] at c⊢<;>omega
private lemma fD:∀n:N,2<=(br n).1+(br n).2->(br n).1<n/\(br n).2<n
 |0,h=>absurd h (by change¬2<=0+0;omega)
 |1,h=>absurd h (by change¬2<=1+0;omega)
 |2,h=>absurd h (by change¬2<=0+1;omega)
 |3,_=>by change 2<3/\0<3;omega
 |k+4,h=>by
  have e:br (k+4)=lP (br (k+3)):=rfl;have d:=jX (k+3);rw[e] at h⊢
  rcases he:br (k+3) with ⟨_|a,b⟩<;>simp only[he,lP] at h d⊢
  . by_cases f:2<=b
    . have c:=fD (k+3) (by rw[he];omega)
      rw[he] at c;dsimp at c;omega
    . omega
  . have c:=fD (k+3) (by rw[he];omega)
    rw[he] at c;dsimp at c;omega
private def ix:N->SetFormula:= @s5 (λ _=>SF) λ n a=>if ht0:(br n).1=0 then .mem (br (br n).2).1 (br
 (br n).2).2 else if ht1:(br n).1=1 then .eq (br (br n).2).1 (br (br n).2).2 else if ht2:(br n).1=2
 then
  have b:(br n).2<n:=(fD n (by omega)).2
  .neg (a (br n).2 b)
 else if ht3:(br n).1=3 then
  have b:(br n).2<n:=(fD n (by omega)).2;have c:=jX (br n).2
  .conj (a (br (br n).2).1 (by omega)) (a (br (br n).2).2 (by omega))
 else if ht4:(br n).1=4 then
  have b:(br n).2<n:=(fD n (by omega)).2;have c:=jX (br n).2
  .all (br (br n).2).1 (a (br (br n).2).2 (by omega))
 else .eq 0 0
private lemma mm(n:N):ix n=(let p:=br n;let q:=br p.2
  if p.1=0 then .mem q.1 q.2
  else if p.1=1 then .eq q.1 q.2
  else if p.1=2 then .neg (ix p.2)
  else if p.1=3 then .conj (ix q.1) (ix q.2)
  else if p.1=4 then .all q.1 (ix q.2)
  else .eq 0 0):=by
 unfold ix;conv_lhs=>rw[s5]
 rfl
private lemma ii:∀e:SF,∃n,ix n=e
 | .mem i j=>by
  have⟨r,c⟩:=fl (i,j);have⟨n,d⟩:=fl (0,r);exact⟨n,by rw[mm];simp[d,c]⟩
 | .eq i j=>by
  have⟨r,c⟩:=fl (i,j);have⟨n,d⟩:=fl (1,r);exact⟨n,by rw[mm];simp[d,c]⟩
 | .neg e=>by
  have⟨r,c⟩:=ii e;have⟨n,d⟩:=fl (2,r);exact⟨n,by rw[mm];simp[d,c]⟩
 | .conj e ψ=>by
  have⟨a,g⟩:=ii e;have⟨b,f⟩:=ii ψ;have⟨r,c⟩:=fl (a,b);have⟨n,d⟩:=fl (3,r)
  exact⟨n,by rw[mm];simp[d,c,g,f]⟩
 | .all i e=>by
  have⟨b,f⟩:=ii e;have⟨r,c⟩:=fl (i,b);have⟨n,d⟩:=fl (4,r);exact⟨n,by rw[mm];simp[d,c,f]⟩
private def fG:Z:=a9 al λ k=>cY (ix (aT k))
private lemma gU{b:Z}(h:KP b):∀a:SF,cY a∈b
 | .mem i j=>ba h (bc h 0) (ba h (bc h i) (bc h j))
 | .eq i j=>ba h (bc h 1) (ba h (bc h i) (bc h j))
 | .neg a=>ba h (bc h 2) (gU h a)
 | .conj a ψ=>ba h (bc h 3) (ba h (gU h a) (gU h ψ))
 | .all i a=>ba h (bc h 4) (ba h (bc h i) (gU h a))
private def pd:aq 4 (λ v=>v 0=iT (I (v 1) (v 2)) (v 3)):=(((G (aw 0 (dZ (D ![4,1,2] bx) (dM 4 3))) (
 G (D ![1,2,0] aJ) (aw 3 (dM 4 0)))):aq 4 λ v=>(∀z∈v 0,z=I (v 1) (v 2)\/z∈v 3)/\(I (v 1) (v 2))∈v 0
 /\∀z∈v 3,z∈v 0)).congr λ _=>⟨λ⟨b,c,d⟩=>zE λ z=>⟨λ a=>mI.2 (b z a),λ a=>(mI.1 a).elim (λ e=>e▸c) (d
 z)⟩,λ e=>⟨λ _ a=>mI.1 (e▸a),e.symm▸mI.2 (oI rfl),λ _ a=>e.symm▸mI.2 (oR a)⟩⟩
private def dT{n:N}(t:N)(i:F0 n):aq n (λ v=>v i=O t):=(dt t).comp ![i]
private def ry(t:N):aq 2 (λ v=>v 0=I (O t) (v 1)):=(bh (Q:=λ v a b=>a=O t/\b=v 1) 0 (G ((dT (t) 2))
 (dE 3 1))).congr λ _=>aN.trans ⟨λ⟨_,_,e,c,d⟩=>c▸d▸e,λ e=>⟨_,_,e,rfl,rfl⟩⟩
private def gY(t:N):aq 3 (λ v=>v 0=(O t).pair (I (v 1) (v 2))):=(bh (Q:=λ v a b=>a=O t/\b=I (v 1) (v
 2)) 0 (G ((dT (t) 3)) (D ![4,1,2] bx))).congr λ _=>aN.trans ⟨λ⟨_,_,e,c,d⟩=>c▸d▸e,λ e=>⟨_,_,e,rfl,
 rfl⟩⟩
private lemma lg{t:Z}(h:KP t)(g:N->Z)(B:∀n,g n∈t){r}{f:(F0 (r+3)->Z)->Prop}(C:aq (r+3) f)(p:F0 r->Z)
  (w:∀i,p i∈t)(o:∀n (T:Z),T=a9 (O n) (λ k=>g (aT k))->∀c,f (fN (O n) (fN T (fN c p)))↔c=g n):a9 al (
  λ k=>g (aT k))∈t:=by
 let a (n:N):Z:=a9 (O n) (λ k=>g (aT k))
 have d:∀n,a (n+1)=iT (I (O n) (g n)) (a n):=λ n=>bA (ab _ _)
   (cj (ab _ _) (be _)) λ z A=>by
   dsimp only[a];rw[ah _ A];obtain rfl|hz':=mI.1 A
   . rw[cU (ab _ _) (be _),ae]
   . rw[cK (ab _ _) (be _) hz',ah _ hz']
 have m:∀n,a n∈t:=λ n=>by
  induction n with
  |zero=>
   have e:a 0=∅:=zE λ z=>⟨λ A=>by rcases bo.1 A with ⟨_,hx,_⟩;exact(nE _ hx).elim,λ A=>(nE _ A).elim
     ⟩;exact e▸bL h
  |succ n ih=>rw[d n];exact b9 h (ba h (bc h n) (B n)) ih
 let E:F0 (r+3)->F0 (r+6):=fC 0 (fC 1 (fC (fL (r+5))
   λ k=>k.succ.succ.succ.castSucc.castSucc.castSucc))
 have s:aq (r+3) (λ v=>∃q∈v 2,∃u∈q,∃c∈u,v 2=iT (I (v 0) c) (v 1)/\f (fN (v 0) (fN (v 1) (fN c (λ k=>
  v k.succ.succ.succ))))):=ap (2:F0 (r+3)) (ap (fL (r+3)) (ap (fL (r+4))
   (G (D ![2,0,fL (r+5),1] pd) ((C.comp E).congr λ _=>iE (cA f (funext (fC rfl (fC rfl (fC rfl λ _=>
    rfl)))))))))
 have hP:a9 al (λ k=>a (aT k))∈t:=e8 h s p w a (m 0) m λ n y=>by
   have U:=o n (a n) rfl
   change (∃q∈y,∃u∈q,∃c∈u,y=iT (I (O n) c) (a n)/\f (fN (O n) (fN (a n) (fN c p))))↔y=a (n+1)
   rw[d n];constructor
   . rintro⟨_,_,_,_,c,_,rfl,hv⟩;rw[(U c).1 hv]
   . rintro rfl
     exact⟨I (O n) (g n),mI.2 (oI rfl),{O n,g n},by simp[I],g n,by simp,rfl,(U (g n)).2 rfl⟩
 let b:=a9 al (λ k=>a (aT k));have F:av b al:=ab _ _
 have hR:=dI 4 (dX 2 (G (D ![4,0] ck) (dy 3 4 (qG 1 (G (dE 6 0) (D ![6,7,5] aJ))))))
 rcases cv h hR ![al,b] (fC (a7 h) (fC hP e0)) (a7 h) (λ k=>k.pair (g (aT k))) (λ k P z _=>by
   change z=k.pair (g (aT k))↔∃V∈al,V=iT k k/\∀q∈b,∀u∈q,∀W∈u,q=I V W->∃H∈z,∃x∈H,∃J∈z,∃y∈J,z=I x y/\x
    =k/\(I x y)∈W;obtain⟨n,rfl⟩:=aa.1 P;have j:=aa.2 ⟨n+1,rfl⟩
   have K:aF b (O (n+1))=a (n+1):=by
     dsimp only[b];rw[ah _ j,ae]
   have l:O n∈O (n+1):=ai.2 (n4 n);rw[ae];constructor
   . rintro rfl;refine⟨_,j,rfl,(ad F j).2 ?_⟩
     rw[K];refine aN.2 ⟨_,_,rfl,rfl,?_⟩;have w:=a5 (ab (O (n+1)) (λ k=>g (aT k))) l
     rwa[ah _ l,ae] at w
   . rintro⟨_,_,rfl,Q⟩
     have w:=(ad F j).1 Q;rw[K] at w;have⟨x',y,ep,ex,R⟩:=aN.1 w;have ex':x'=O n:=ex
     have ep':_=(I (O n) y):=ex'▸ep;have X:=(aX (ab _ _) l).2 (ex'▸R);rw[ah _ l,ae] at X
     exact ep'.trans (cA _ X.symm))
  (λ k P=>ba h (bG h _ (a7 h) _ P) (B _))
  with ⟨fe,L,M⟩
 have S:a9 al (λ k=>g (aT k))=fe:=by
  ext z;simp only[M,bo]
 exact S▸L
private def gZ{n:N}(c d:F0 n){Q:(F0 n->Z)->Z->Z->Prop}(h:aq (n+2) (λ w=>Q (λ k=>w (kS (kS k))) (w (
  kS (fL n))) (w (fL (n+1))))):aq n (λ v=>∀p∈v c,∀u∈p,∀y∈u,p=I (v d) y->∃e∈y,∃a∈e,∃f∈y,∃b∈f,y=I a b
  /\Q v a b):=aB c d (bh (Q:=λ v a b=>Q (λ k=>v (kS k)) a b) (fL n) ((h.comp (fJ (fL (n+2)) (fJ (kS
  (fL (n+1))) λ k=>(kS (kS (kS k)))))).congr λ w=>by
 let mp:F0 (n+2)->F0 (n+3):=fJ (fL (n+2))
  (fJ (kS (fL (n+1))) λ k=>(kS (kS (kS k))))
 have i:(λ k:F0 n=>(w∘mp) (kS (kS k)))=λ k=>w (kS (kS (kS k))):=by
  funext k;simp only[fO,mp,lC]
 have j:(w∘mp) (kS (fL n))=w (kS (fL (n+1))):=by
  simp only[fO,mp,lC,lL]
 have g:(w∘mp) (fL (n+1))=w (fL (n+2)):=by
  simp only[fO,mp,lL]
 exact iE (by dsimp only;rw[i,j,g])))
private lemma dm{f A x a b:Z}(j:av f A)(k:x∈A)(l:aF f x=I a b){Q:Z->Z->Prop}:(∀p∈f,∀u∈p,∀y∈u,p=I x y
  ->∃c∈y,∃g∈c,∃d∈y,∃i∈d,y=I g i/\Q g i)↔Q a b:=by
 rw[ad j k,aN,l]
 exact⟨λ⟨_,_,h,e⟩=>by
  rcases pI.1 h with ⟨rfl,rfl⟩;exact e,
  λ e=>⟨a,b,rfl,e⟩⟩
private lemma jY(n:N):aF eN (O n)=(O (br n).1).pair (O (br n).2):=by
 dsimp only[eN];rw[ah _ (aa.2 ⟨n,rfl⟩),ae]
private lemma jg{T:Z}(h:KP T):fG∈T:=by
 let j (k:N):aq 8 (λ v=>v 4≠O k):=((dT (k) 4)).neg
 have z:aq 4 (λ v=>∀s∈v 3,∀l∈s,∀d∈l,s=I (v 0) d->∃A∈d,∃t∈A,∃B∈d,∃r∈B,d=I t r/\∀w∈v 3,∀o∈w,∀g∈o,w=I r
   g->∃C∈g,∃a∈C,∃E∈g,∃b∈E,g=I a b/\((t=O 0/\v 2=I (O 0) (I a b))\/(t=O 1/\v 2=I (O 1) (I a b))\/(t=O
   2/\∀q∈v 1,∀u∈q,∀U∈u,q=I r U->v 2=I (O 2) U)\/(t=O 3/\∀x∈v 1,∀l∈x,∀V∈l,x=I a V->∀y∈v 1,∀o∈y,∀F∈o,y
   =I b F->v 2=I (O 3) (I V F))\/(t=O 4/\∀q∈v 1,∀u∈q,∀F∈u,q=I b F->v 2=I (O 4) (I a F))\/(t≠O 0/\t≠O
   1/\t≠O 2/\t≠O 3/\t≠O 4/\v 2=(O 1).pair (I (O 0) (O 0))))):=
  let M:aq 1 (λ v=>v 0=I (O 0) (O 0)):=(bh (Q:=λ _ a b=>a=∅/\b=∅) 0
     (G (D ![1] bJ) (D ![2] bJ))).congr λ _=>
     aN.trans ⟨λ⟨_,_,e,P,R⟩=>by rw[P,R] at e;exact e,λ e=>⟨_,_,e,rfl,rfl⟩⟩
  let H:aq 1 (λ v=>v 0=(O 1).pair (I (O 0) (O 0))):=(bh (Q:=λ _ a b=>a=O 1/\b=I (O 0) (O 0)) 0
     (G ((dT (1) 1)) (D ![2] M))).congr λ _=>
     aN.trans ⟨λ⟨_,_,e,P,R⟩=>by rw[P,R] at e;exact e,λ e=>⟨_,_,e,rfl,rfl⟩⟩
  gZ 3 0 (gZ 3 5 (dZ (G ((dT (0) 4)) ((((gY 0).comp ![2,6,7]).congr λ _=>iR))) (dZ (G ((dT (1) 4)) (
   (((gY 1).comp ![2,6,7]).congr λ _=>iR))) (dZ (G ((dT (2) 4)) (aB 1 5 ((((ry 2).comp ![2,8]).congr
   λ _=>iR)))) (dZ (G ((dT (3) 4)) (aB 1 6 (aB 1 7 ((((gY 3).comp ![2,8,9]).congr λ _=>iR))))) (dZ (
   G ((dT (4) 4)) (aB 1 7 ((((gY 4).comp ![2,6,8]).congr λ _=>iR)))) (G (j 0) (G (j 1) (G (j 2) (G (
   j 3) (G (j 4) (D ![2] H))))))))))))
 have J:av eN al:=ab _ _
 exact lg h (λ n=>cY (ix n)) (λ n=>gU h _) z ![eN] (fC (gK h) e0) λ n pn S c=>by
   subst S;have p:av (a9 (O n) λ k=>cY (ix (aT k))) (O n):=ab _ _
   have i:∀m <n,aF (a9 (O n) λ k=>cY (ix (aT k))) (O m)=cY (ix m):=λ m X=>by
     rw[ah _ (ai.2 X),ae]
   refine(dm (f:=eN) J (aa.2 ⟨n,rfl⟩) (jY n)).trans ((dm (f:=eN) J (aa.2 ⟨(br n).2,rfl⟩) (jY (br n
    ).2)).trans ?_);rw[mm n];simp only[ao.eq_iff]
   rcases ht:(br n).1 with _|_|_|_|_|t
   . simp[cY]
   . simp[cY]
   . have L:(br n).2<n:=(fD n (by omega)).2
     simp only[show(2:N)≠0 by omega,show(2:N)≠1 by omega,show(2:N)≠3 by
      omega,
      show(2:N)≠4 by omega,uL,uO,uV,↓reduceIte,cY]
     refine iW ⟨λ h=>h.resolve_right λ c=>c.2.2.1 rfl,oI⟩ ?_
     exact(ad (f:=a9 (O n) _) p (ai.2 L)).trans (by rw[i _ L];rfl)
   . have L:(br n).2<n:=(fD n (by omega)).2
     have hq:=jX (br n).2;have W:(br (br n).2).1<n:=by omega
     have K:(br (br n).2).2<n:=by omega
     simp only[show(3:N)≠0 by omega,show(3:N)≠1 by omega,show(3:N)≠2 by
      omega,
      show(3:N)≠4 by omega,uL,uO,uV,↓reduceIte,cY]
     refine iW ⟨λ h=>h.resolve_right λ c=>c.2.2.2.1 rfl,oI⟩ ?_;exact(ad (f:=a9 (O n) _) p (ai.2 W)
      ).trans ((ad (f:=a9 (O n) _) p (ai.2 K)).trans (by rw[i _ W,i _ K];rfl))
   . have L:(br n).2<n:=(fD n (by omega)).2
     have hq:=jX (br n).2;have K:(br (br n).2).2<n:=by omega
     simp only[show(4:N)≠0 by omega,show(4:N)≠1 by omega,show(4:N)≠2 by
      omega,
      show(4:N)≠3 by omega,uL,uO,uV,↓reduceIte,cY]
     refine iW ⟨λ h=>h.resolve_right λ c=>c.2.2.2.2.1 rfl,oI⟩ ?_
     exact(ad (f:=a9 (O n) _) p (ai.2 K)).trans (by rw[i _ K];rfl)
   . simp only[ao.eq_iff,show t+1+1+1+1+1≠0 by
      omega,
      show t+1+1+1+1+1≠1 by omega,show t+1+1+1+1+1≠2 by omega,
      show t+1+1+1+1+1≠3 by omega,show t+1+1+1+1+1≠4 by omega,
      ne_eq,not_false_eq_true,uO,uL,uV,↓reduceIte,cY]
     rfl
private def gc(m s a x b:Z):Prop:=I a x∈b/\∀j∈m,j≠a->∀q∈s,∀u∈q,∀y∈u,q=I j y->(I j y)∈b
private def jh:aq 5 (λ v=>gc (v 0) (v 1) (v 2) (v 3) (v 4)):=(G (D ![2,3,4] aJ) (aw 0 (((dE 5 2).neg
 ).imp (aB 1 5 (D ![5,6,4] aJ)))))
private def iy(m:N)(s:Z)(i:N)(x:Z):Z:=a9 (O m) λ k=> @ite _ (k=O i) (pD _) x (aF s k)
private lemma jZ{m i:N}{M s x:Z}(c:s∈aE (O m) M)(d:x∈M):iy m s i x∈aE (O m) M:=by
 refine ak.2 ⟨ab _ _,λ k b=> ?_⟩;unfold iy;rw[ah _ b]
 by_cases a:k=O i;· rw[i1 a];exact d
 . rw[i2 a];exact(ak.1 c).2 k b
private lemma gv{m i j:N}{s x:Z}(b:j<m):aF (iy m s i x) (O j)=uP (λ k=>aF s (O k)) i x j:=by
 unfold iy;rw[ah _ (ai.2 b)]
 by_cases a:j=i
 . subst a;simp
 . rw[i2 (λ e=>a (ao e)),uN a]
private lemma gh{m i}{s x d:Z}(f:i<m)(g:av s (O m))(b:av d (O m)):gc (O m) s (O i) x d↔d=iy m s i x
 :=by
 constructor
 . rintro⟨j,l⟩
   refine bA b (ab _ _) λ k a=> ?_;unfold iy;rw[ah _ a]
   by_cases c:k=O i
   . subst c;rw[i1 rfl];exact(aX b a).2 j
   . rw[i2 c];exact(aX b a).2 ((ad g a).1 (l k a c))
 . rintro rfl
   have h:av (iy m s i x) (O m):=ab _ _
   refine⟨(aX h (ai.2 f)).1 (by
     unfold iy;rw[ah _ (ai.2 f),i1 rfl]),
    λ k a e=>(ad g a).2 ((aX h a).1 (by
     unfold iy;rw[ah _ a,i2 e]))⟩
private def bY(M:Z):Z:=zU (zR λ m:N=>(cm (cp m) (aE (O m) M)).sep λ q=>∃(a:SF) (s:Z),co a<m/\s∈aE (O
 m) M/\q=I (cY a) s/\a.Eval M (λ i=>aF s (O i)))
private lemma fo{M:Z}{m}{b:SF}{s}(e:co b<m)(c:s∈aE (O m) M):I (cY b) s∈bY M↔b.Eval M (λ i=>aF s (O i
 )):=by
 simp only[bY,mU,mR]
 refine⟨λ⟨_,⟨k,rfl⟩,f⟩=> ?_,λ a=>⟨_,⟨m,rfl⟩,mS.2 ⟨aM.2 ⟨_,bR.2 ⟨b,e,rfl⟩,s,c,rfl⟩,b,s,e,c,rfl,a⟩⟩⟩
 have⟨g,l,_,d,h,a⟩:=(mS.1 f).2;obtain⟨j,rfl⟩:=pI.1 h;cases eU j;cases dw (ak.1 c).1 (ak.1 d).1
 exact a
private def kt(M m l p T c s:Z):Prop:=(∃i∈m,∃j∈m,c=I (O 0) (I i j)/\(I c s∈T↔∀d∈s,∀h∈d,∀e∈h,d=I i e
 ->∀f∈s,∀k∈f,∀g∈k,f=I j g->e∈g))\/(∃i∈m,∃j∈m,c=I (O 1) (I i j)/\(I c s∈T↔∀d∈s,∀h∈d,∀e∈h,d=I i e->∀f∈
 s,∀k∈f,∀g∈k,f=I j g->e=g))\/(∃a∈l,c=I (O 2) a/\(I c s∈T↔(I a s)∉T))\/(∃a∈l,∃b∈l,c=I (O 3) (I a b)/\
 (I c s∈T↔(I a s)∈T/\(I b s)∈T))\/(∃i∈m,∃a∈l,c=I (O 4) (I i a)/\(I c s∈T↔∀x∈M,∀o∈p,gc m s i x o->(I
 a o)∈T))
private def mJ:aq 7 (λ v=>kt (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)):=(dZ (ap 1 (ap 1 (G ((cw 0
 ).comp ![5,7,8]) ((D ![5,6,4] aJ).iff (aB 6 7 (aB 6 8 (dM 9 10))))))) (dZ (ap 1 (ap 1 (G ((cw 1
 ).comp ![5,7,8]) ((D ![5,6,4] aJ).iff (aB 6 7 (aB 6 8 (dE 9 10))))))) (dZ (ap 2 (G ((fU 2).comp ![5
 ,7]) ((D ![5,6,4] aJ).iff (D ![7,6,4] aJ).neg))) (dZ (ap 2 (ap 2 (G ((cw 3).comp ![5,7,8]) ((D ![5,
 6,4] aJ).iff (G (D ![7,6,4] aJ) (D ![8,6,4] aJ)))))) (ap 1 (ap 2 (G ((cw 4).comp ![5,7,8]) ((D ![5,
 6,4] aJ).iff (aw 0 (aw 3 ((D ![1,6,7,9,10] jh).imp (D ![8,10,4] aJ))))))))))))
private def lh(M h i F T:Z):Prop:=(∀q∈T,∃m∈h,∀a∈F,∀f∈a,∀b∈f,a=I m b->∀e∈i,∀g∈e,∀d∈g,e=I m d->∃c∈b,∃s
 ∈d,q=I c s)/\(∀m∈h,∀a∈F,∀f∈a,∀b∈f,a=I m b->∀e∈i,∀g∈e,∀d∈g,e=I m d->∀c∈b,∀s∈d,kt M m b d T c s)
private def g4:aq 5 (λ v=>lh (v 0) (v 1) (v 2) (v 3) (v 4)):=(G (aw 4 (ap 1 (aB 3 6 (aB 2 6 (ap 7 (
 ap 8 (D ![5,9,10] bx))))))) (aw 1 (aB 3 5 (aB 2 5 (aw 6 (aw 7 (D ![0,5,6,7,4,8,9] mJ)))))))
private lemma jD{M T:Z}{m}{w:SF}{s}(z:co w<m)(r:s∈aE (O m) M)(t:∀h,co h<co w->∀A∈aE (O m) M,I (cY h)
  A∈T↔h.Eval M (λ i=>aF A (O i))):kt M (O m) (cp m) (aE (O m) M) T (cY w) s↔(I (cY w) s∈T↔w.Eval M (
  λ i=>aF s (O i))):=by
 have g:=(ak.1 r).1
 have o:∀{a b:N} {x y:Z},a≠b->(I (O a) x)=I (O b) y->False:=λ E d=>E (ao (pI.1 d).1);cases w with
 |mem i j=>
  dsimp[co] at z;have p:=ai.2 (show i<m by omega);have v:=ai.2 (show j<m by omega);constructor
  . rintro(⟨J,_,K,_,d,c⟩|⟨_,_,_,_,d,_⟩|⟨_,_,d,_⟩|⟨_,_,_,_,d,_⟩|⟨_,_,_,_,d,_⟩)
    any_goals (first|exact fE (o (by omega) d)|skip)
    obtain⟨rfl,rfl⟩:=pI.1 (pI.1 d).2;exact c.trans ((ad g p).trans (ad g v))
  . intro c;exact oI ⟨_,p,_,v,rfl,c.trans ((ad g p).trans (ad g v)).symm⟩
 |eq i j=>
  dsimp[co] at z;have p:=ai.2 (show i<m by omega);have v:=ai.2 (show j<m by omega);constructor
  . rintro(⟨_,_,_,_,d,_⟩|⟨J,_,K,_,d,c⟩|⟨_,_,d,_⟩|⟨_,_,_,_,d,_⟩|⟨_,_,_,_,d,_⟩)
    any_goals (first|exact fE (o (by omega) d)|skip)
    obtain⟨rfl,rfl⟩:=pI.1 (pI.1 d).2;exact c.trans ((ad g p).trans (ad g v))
  . intro c;exact oR (oI ⟨_,p,_,v,rfl,c.trans ((ad g p).trans (ad g v)).symm⟩)
 |neg h=>
  have F:co h<m:=(by change co _+1<_ at z;omega);constructor
  . rintro(⟨_,_,_,_,d,_⟩|⟨_,_,_,_,d,_⟩|⟨a,_,d,c⟩|⟨_,_,_,_,d,_⟩|⟨_,_,_,_,d,_⟩)
    any_goals (first|exact fE (o (by omega) d)|skip)
    cases (pI.1 d).2;exact c.trans (nC (t h (n4 _) s r))
  . intro c;exact oR (oR (oI ⟨_,bR.2 ⟨h,F,rfl⟩,rfl,c.trans (nC (t h (n4 _) s r)).symm⟩))
 |conj e f=>
  dsimp[co] at z;have l:co e<co (.conj e f):=by dsimp[co];omega
  have B:co f<co (.conj e f):=by dsimp[co];omega
  constructor
  . rintro(⟨_,_,_,_,d,_⟩|⟨_,_,_,_,d,_⟩|⟨_,_,d,_⟩|⟨a,_,b,_,d,c⟩|⟨_,_,_,_,d,_⟩)
    any_goals (first|exact fE (o (by omega) d)|skip)
    obtain⟨rfl,rfl⟩:=pI.1 (pI.1 d).2;exact c.trans (aC (t e l s r) (t f B s r))
  . intro c;exact oR (oR (oR (oI ⟨_,bR.2 ⟨e,by omega,rfl⟩,_,bR.2 ⟨f,by omega,rfl⟩,rfl,c.trans (aC (t
    e l s r) (t f B s r)).symm⟩)))
 |all i h=>
  dsimp[co] at z;have p:i<m:=by omega
  have l:co h<co (.all i h):=by dsimp[co];omega
  have u:(∀x∈M,∀A∈aE (O m) M,gc (O m) s (O i) x A->(I (cY h) A)∈T)↔(∀x∈M,h.Eval M (uP (λ k=>aF s (O
   k)) i x)):=f2 λ x L=>by
     have q:=jZ (i:=i) r L;have C:=bH (M:=M) h (e₁:=λ k=>aF (iy m s i x) (O k))
      (e₂:=uP (λ k=>aF s (O k)) i x) λ k P=>
      gv (l1 P (bq (l3 l z)))
     exact⟨λ Q=>C.1 ((t h l _ q).1 (Q _ q ((gh p g (ak.1 q).1).2 rfl))),λ d A H R=>(gh p g (ak.1 H
      ).1).1 R▸(t h l _ q).2 (C.2 d)⟩
  constructor
  . rintro(⟨_,_,_,_,d,_⟩|⟨_,_,_,_,d,_⟩|⟨_,_,d,_⟩|⟨_,_,_,_,d,_⟩|⟨J,_,a,_,d,c⟩)
    any_goals (first|exact fE (o (by omega) d)|skip)
    obtain⟨rfl,rfl⟩:=pI.1 (pI.1 d).2;exact c.trans u
  . intro c;exact oR (oR (oR (oR ⟨_,ai.2 p,_,bR.2 ⟨h,by omega,rfl⟩,rfl,c.trans u.symm⟩)))
private lemma j3(M T:Z):lh M al (aV M) b0 T↔T=bY M:=by
 have h:av b0 al:=ab _ _;have j:av (aV M) al:=ab _ _
 have c:∀m,aF b0 (O m)=cp m:=λ m=>by
   unfold b0;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 have d:∀m,aF (aV M) (O m)=aE (O m) M:=λ m=>by
   unfold aV;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 constructor
 . rintro⟨u,w⟩
   have l:∀(r m:N) (a:SF),co a=r->r<m->∀s∈aE (O m) M,I (cY a) s∈T↔a.Eval M (λ i=>aF s (O i)):= @s5 (
    λ r=>∀m (a:SF),co a=r->r<m->∀s∈aE (O m) M,I (cY a) s∈T↔a.Eval M (λ i=>aF s (O i))) (λ r B m a x
    o s e=>by
      subst x;have b:=aa.2 ⟨m,rfl⟩;have t:=(ad j b).1 ((ad h b).1 (w _ b));rw[c m,d m] at t
      exact(jD o e λ y k z p=>B (co y) k m y rfl (l3 k o) z p).1 (t _ (bR.2 ⟨a,o,rfl⟩) s e))
   ext q;constructor
   . intro f
     have⟨E,b,C⟩:=u q f;obtain⟨m,rfl⟩:=aa.1 b;have A:=(ad j b).1 ((ad h b).1 C);rw[c m,d m] at A
     obtain⟨_,t,s,e,rfl⟩:=A;obtain⟨a,g,rfl⟩:=bR.1 t;exact(fo g e).2 ((l _ m a rfl g s e).1 f)
   . intro f
     simp only[bY,mU,mR] at f;obtain⟨_,⟨m,rfl⟩,f⟩:=f;obtain⟨a,s,g,e,rfl,v⟩:=(mS.1 f).2
     exact(l _ m a rfl g s e).2 v
 . rintro rfl
   refine⟨λ q f=> ?_,λ _ b=> ?_⟩
   . simp only[bY,mU,mR] at f
     obtain⟨_,⟨m,rfl⟩,f⟩:=f;obtain⟨a,s,g,e,rfl,_⟩:=(mS.1 f).2;have b:=aa.2 ⟨m,rfl⟩
     refine⟨O m,b,(ad h b).2 ((ad j b).2 ?_)⟩;rw[c m,d m];exact⟨_,bR.2 ⟨a,g,rfl⟩,s,e,rfl⟩
   . obtain⟨m,rfl⟩:=aa.1 b
     refine(ad h b).2 ((ad j b).2 ?_);rw[c m,d m];intro _ t s e;obtain⟨a,g,rfl⟩:=bR.1 t
     exact(jD g e λ y k z p=>fo (l3 k g) p).2 (fo g e)
private def gf(M:Z)(m k:N):Z:=(cm (cp k) (aE (O m) M)).sep λ q=>∃(a:SF) (s:Z),co a<k/\s∈aE (O m) M/\
 q=I (cY a) s/\a.Eval M (λ i=>aF s (O i))
private lemma l4{M:Z}{m k:N}{a:SF}{s}(c:co a<k)(d:s∈aE (O m) M):I (cY a) s∈gf M m k↔a.Eval M (λ i=>
 aF s (O i)):=by
 simp only[gf,mS,aM];refine⟨λ⟨_,_,_,_,_,e,b⟩=> ?_,λ b=>⟨⟨_,bR.2 ⟨a,c,rfl⟩,s,d,rfl⟩,a,s,c,d,rfl,b⟩⟩
 obtain⟨f,rfl⟩:=pI.1 e;cases eU f;exact b
private lemma j4{M:Z}{m k}(g:k+1<=m){q}:q∈gf M m (k+1)↔∃c∈cp (k+1),∃s∈aE (O m) M,q=I c s/\kt M (O m)
  (cp m) (aE (O m) M) (iT q (gf M m k)) c s:=by
 have r:∀{b:SF} {s},co b<k+1->s∈aE (O m) M->q=I (cY b) s->(kt M (O m) (cp m) (aE (O m) M) (iT q (gf
   M m k)) (cY b) s↔b.Eval M (λ i=>aF s (O i))):=λ{b s} f d a=>(jD (l1 f g) d λ u h v j=>by
    have l:I (cY u) v≠q:=λ e=>by
     have w:=eU (pI.1 (e.trans a)).1;subst w;exact lF _ h
    rw[mI,or_iff_right l];exact l4 (by omega) j).trans
    ⟨λ H=>H.1 (a▸mI.2 (oI rfl)),λ H=>⟨λ _=>H,λ _=>a▸mI.2 (oI rfl)⟩⟩
 constructor
 . intro hq;have⟨b,s,f,d,a,o⟩:=(mS.1 hq).2
   exact⟨cY b,bR.2 ⟨b,f,rfl⟩,s,d,a,(r f d a).2 o⟩
 . rintro⟨_,t,s,d,a,p⟩;obtain⟨b,f,rfl⟩:=bR.1 t
   exact mS.2 ⟨aM.2 ⟨_,t,s,d,a⟩,b,s,f,d,a,(r f d a).1 p⟩
private lemma jL(M:Z)(n:N)(T:Z):lh M (O n) (aV M) b0 T↔∀q,q∈T↔∃m <n,q∈gf M m m:=by
 have p:av b0 al:=ab _ _;have t:av (aV M) al:=ab _ _
 have d:∀m,aF b0 (O m)=cp m:=λ m=>by
   unfold b0;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 have f:∀m,aF (aV M) (O m)=aE (O m) M:=λ m=>by
   unfold aV;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 constructor
 . rintro⟨x,B⟩
   have v:∀r (m:N) (a:SF),m<n->co a=r->r<m->∀s∈aE (O m) M,I (cY a) s∈T↔a.Eval M (λ i=>aF s (O i)):=
    λ r=>s0 r λ r J m a b z w s c=>by
      have j:=aa.2 ⟨m,rfl⟩;have y:=(ad t j).1 ((ad p j).1 (B _ (ai.2 b)));rw[d m,f m] at y;exact(jD
        (z▸w) c λ C u E k=>J (co C) (z▸u) m C b rfl (l3 u (z▸w)) E k).1 (y _ (bR.2 ⟨a,z▸w,rfl⟩) s c)
   intro q;refine⟨λ A=> ?_,λ⟨m,b,l⟩=> ?_⟩
   . have⟨K,b,L⟩:=x q A
     obtain⟨m,g,rfl⟩:=aG.1 b;have j:=aa.2 ⟨m,rfl⟩;have H:=(ad t j).1 ((ad p j).1 L);rw[d m,f m] at H
     obtain⟨_,F,s,c,rfl⟩:=H;obtain⟨a,h,rfl⟩:=bR.1 F
     exact⟨m,g,(l4 h c).2 ((v _ m a g rfl h s c).1 A)⟩
   . obtain⟨a,s,h,c,rfl,o⟩:=(mS.1 l).2
     exact(v _ m a b rfl h s c).2 o
 . intro hT;refine⟨λ q A=> ?_,λ K b=> ?_⟩
   . have⟨m,g,l⟩:=(hT q).1 A
     obtain⟨a,s,h,c,rfl,_⟩:=(mS.1 l).2;have j:=aa.2 ⟨m,rfl⟩
     refine⟨O m,ai.2 g,(ad p j).2 ((ad t j).2 ?_)⟩;rw[d m,f m];exact⟨_,bR.2 ⟨a,h,rfl⟩,s,c,rfl⟩
   . obtain⟨m,g,rfl⟩:=aG.1 b
     have j:=aa.2 ⟨m,rfl⟩
     have pr:∀{a:SF} {s},co a<m->s∈aE (O m) M->(I (cY a) s∈T↔a.Eval M (λ i=>aF s (O m|>λ _=>O i))):=
       λ{a s} h c=>(hT _).trans ⟨λ⟨R,_,l⟩=>by
        have⟨P,E,_,k,e,o⟩:=(mS.1 l).2;obtain⟨Q,rfl⟩:=pI.1 e;cases eU Q
        cases dw (ak.1 c).1 (ak.1 k).1;exact o,
       λ o=>⟨m,g,(l4 h c).2 o⟩⟩
     refine(ad p j).2 ((ad t j).2 ?_);rw[d m,f m];intro _ F s c;obtain⟨a,h,rfl⟩:=bR.1 F
     exact(jD h c λ C u E k=>pr (l3 u h) k).2 (pr h c)
private lemma iB{y M:Z}(h:KP y)(E:M∈y):bY M∈y:=by
 have F:∀m k,k<=m->gf M m k∈y:=λ m k=>by
  induction k with
  |zero=>
   intro _;convert bL h using 1;ext q;simp only[gf,mS,nE,uR]
   rintro⟨_,_,_,hr,_⟩;omega
  |succ k J=>
   intro hkm;have d:=J (by omega);have A:=b8 h E (n:=m);have K:=b7 h (fg h (k+1)) A;let f:=gf M m k
   have B:=dI 3 (G (dA 1 (dZ (dE 3 0) (dM 3 2))) (G (dM 0 1) (D ![2,1] dq)))
   obtain⟨U,L,P⟩:=gX h B ![f] (fC d e0) K (λ q a=>⟨iT q f,b9 h (h.2.1 _ K q a) d,λ _ g=>mI.1 g,mI.2
    (oI rfl),λ _ g=>mI.2 (oR g)⟩);have dS:=dI 8 (dX 6 (dX 4 (G (D ![0,8,9] bx) (dX 7 (G (G (dA 10 (
    dZ (dE 11 0) (dM 11 5))) (G (dM 0 10) (D ![5,10] dq))) (D ![1,2,3,4,10,8,9] mJ))))))
   convert bD h dS ![M,O m,cp m,aE (O m) M,f,cp (k+1),U] (fC E (fC (bc h m) (fC (fg h m) (fC A (fC d
    (fC (fg h (k+1)) (fC L e0))))))) K (λ _ _=>iR) using 1
   ext q;rw[mS,j4 hkm]
   refine⟨λ h1=>⟨by
      rcases h1 with ⟨c,x,s,p,rfl,_⟩;exact aM.2 ⟨c,x,s,p,rfl⟩,
      by
         rcases h1 with ⟨c,x,s,p,o,r⟩
         have⟨u,hu,a1,a2,a3⟩:=P q (o▸aM.2 ⟨c,x,s,p,rfl⟩)
         have Q:u=iT q f:=zE λ z=>⟨λ g=>mI.2 (a1 z g),λ g=>(mI.1 g).elim (λ e=>e▸a2) λ h=>a3 h⟩
         exact⟨c,x,s,p,o,u,hu,⟨a1,a2,a3⟩,Q.symm▸r⟩⟩,
     λ⟨_,c,x,s,p,o,u,_,⟨R,S,V⟩,r⟩=>by
      have Q:u=iT q f:=zE λ z=>⟨λ g=>mI.2 (R z g),λ g=>(mI.1 g).elim (λ e=>e▸S) λ h=>V h⟩
      exact⟨c,x,s,p,o,Q▸r⟩⟩
 let b:N->Z:=λ n=>zU (zR λ m:F0 n=>gf M m.1 m.1)
 have W:∀n,b n∈y:=λ n=>by
  induction n with
  |zero=>
   convert bL h using 1;ext q;simp only[b,mU,mR,nE,uR]
   rintro⟨_,⟨i,_⟩,_⟩;exact f0 i
  |succ n J=>
   convert jx h J (F n n le_rfl) using 1;ext q;simp only[b,mV,mU,mR]
   exact⟨λ⟨_,⟨i,rfl⟩,a⟩=>(n8.1 i.2).elim (λ hl=>oI ⟨_,⟨⟨i.1,hl⟩,rfl⟩,a⟩) λ e=>oR (e▸a),λ H=>H.elim (
    λ⟨_,⟨i,rfl⟩,a⟩=>⟨_,⟨(kS i),rfl⟩,a⟩) λ a=>⟨_,⟨fL n,rfl⟩,a⟩⟩
 have j:∀n T,lh M (O n) (aV M) b0 T↔T=b n:=λ n T=>(jL M n T).trans
   ⟨λ H=>zE λ q=>(H q).trans ⟨λ⟨m,X,a⟩=>mU.2 ⟨_,mR.2 ⟨⟨m,X⟩,rfl⟩,a⟩,λ a=>by
        have⟨t,C,l⟩:=mU.1 a;obtain⟨i,rfl⟩:=mR.1 C;exact⟨i.1,i.2,l⟩⟩,
    λ e=>e▸λ q=>⟨λ a=>by
        have⟨t,C,l⟩:=mU.1 a;obtain⟨i,rfl⟩:=mR.1 C;exact⟨i.1,i.2,l⟩,
       λ⟨m,X,a⟩=>mU.2 ⟨_,mR.2 ⟨⟨m,X⟩,rfl⟩,a⟩⟩⟩
 rcases f4 h ((D ![3,0,4,5,1] g4).congr λ _=>iR) ![M,aV M,b0] (fC E (fC (dD h E) (fC (eM h) e0))) (
  a7 h) (λ k=>b (aT k)) (λ k hk T _=>by
   obtain⟨n,rfl⟩:=aa.1 hk;rw[ae];exact⟨λ e=>⟨∅,bL h,(j n T).2 e⟩,λ⟨_,_,p⟩=>(j n T).1 p⟩)
  (λ _ _=>W _) with ⟨aZ,v,w⟩
 convert c9 h v using 1;ext q;simp only[bY,mU,w,mR]
 exact⟨λ⟨_,⟨m,rfl⟩,a⟩=>⟨b (m+1),⟨O (m+1),aa.2 ⟨m+1,rfl⟩,by rw[ae]⟩,mU.2 ⟨_,mR.2 ⟨fL m,rfl⟩,a⟩⟩,λ⟨_,⟨
  k,hk,rfl⟩,a⟩=>by
   obtain⟨n,rfl⟩:=aa.1 hk;rw[ae] at a
   have⟨t,C,l⟩:=mU.1 a;obtain⟨i,rfl⟩:=mR.1 C;exact⟨_,⟨i.1,rfl⟩,l⟩⟩
private def hO(M m b T c p s:Z):Prop:=s⊆M/\∀x∈M,x∈s↔∀e∈m,e=∅->∀a∈b,gc m p e x a->(I c a)∈T
private def ji:=dI 7 (G (D ![6,0] dq) (dA 0 ((dM 7 6).iff (dA 1 ((D ![8] bJ).imp (dA 2 ((D ![1,5,8,7
 ,9] jh).imp (D ![4,9,3] aJ))))))))
private lemma fp{M:Z}{m}(d:0<m){c:SF}(e:co c<m){p s}(f:p∈aE (O m) M):hO M (O m) (aE (O m) M) (bY M)
  (cY c) p s↔s⊆M/\∀x∈M,x∈s↔c.Eval M (uP (λ i=>aF p (O i)) 0 x):=aR λ _=>f2 λ x l=>iff_congr iR<|by
 have a:=jZ (i:=0) f l
 have b:=bH (M:=M) c (e₁:=λ k=>aF (iy m p 0 x) (O k)) (e₂:=uP (λ k=>aF p (O k)) 0 x) λ k o=>gv (l1 o
   (bq e));have q:=ai.2 d
 exact⟨λ r=>b.1 ((fo e a).1 (r ∅ q rfl _ a ((gh d (ak.1 f).1 (ak.1 a).1).2 rfl))),λ t _ _ g u h j=>(
  gh d (ak.1 f).1 (ak.1 h).1).1 (by rw[g] at j;exact j)▸(fo e a).2 (b.2 t)⟩
private lemma dH{M s:Z}(f:(∅:Z)∈M):s∈dP M↔∃m:N,0<m/\∃b:SF,co b<m/\∃p∈aE (O m) M,s⊆M/\∀x∈M,x∈s↔b.Eval
  M (uP (λ i=>aF p (O i)) 0 x):=by
 simp only[dP,mS,mP];constructor
 . rintro⟨c,b,a,o,d⟩
   let m:=max (co b+1) (a.length+1);have u:0<m:=by omega
   have t:co b<m:=by omega
   let p:=a9 (O m) λ k=>(∅::a).getD (aT k) ∅
   have l:p∈aE (O m) M:=ak.2 ⟨ab _ _,λ k e=>by
     obtain⟨i,_,rfl⟩:=aG.1 e;dsimp only[p];rw[ah _ e,ae];cases i with
     |zero=>exact f
     |succ j=>
       change a[j]?.getD ∅∈M;cases g:a[j]? with
       |none=>exact f
       |some z=>exact o z (List.mem_of_getElem? g)⟩
   refine⟨m,u,b,t,p,l,c,λ x q=>(d x q).trans (bH b λ k e=> ?_)⟩;have h:k<m:=l1 e (bq t);cases k with
   |zero=>simp
   |succ j=>
     rw[uN (q5 j)];dsimp only[p];rw[ah _ (ai.2 h),ae];rfl
 . rintro⟨m,_,b,_,p,l,c,d⟩
   let a:=oF λ i:F0 m=>aF p (O (i.1+1))
   refine⟨c,b,a,λ z v=> ?_,λ x q=>(d x q).trans (bH b λ k e=> ?_)⟩
   . obtain⟨i,rfl⟩:=mO.1 v
     by_cases w:i.1+1<m
     . exact(ak.1 l).2 _ (ai.2 w)
     . have:aF p (O (i.1+1))=∅:=d2 λ⟨y,A⟩=>by
        obtain⟨k,e,_,B⟩:=(bi.1 (ak.1 l).1).1 _ A;have:=ai.1 ((pI.1 B).1▸e);omega
       exact this▸f
   . have h:k<m:=l1 e (bq ‹co b<m›)
     cases k with
     |zero=>simp
     |succ j=>
       have r:j<m:=by omega
       rw[uN (q5 j)];simp[a,r]
private def ns(M h F i T P:Z):Prop:=(M=∅/\(∀s∈P,s=∅)/\(∃s∈P,s=∅))\/(M≠∅/\(∀s∈P,∃m∈h,m≠∅/\∀a∈F,∀f∈a,∀
 d∈f,a=I m d->∀e∈i,∀g∈e,∀b∈g,e=I m b->∃c∈d,∃p∈b,hO M m b T c p s)/\(∀m∈h,m≠∅->∀a∈F,∀f∈a,∀d∈f,a=I m d
 ->∀e∈i,∀g∈e,∀b∈g,e=I m b->∀c∈d,∀p∈b,∃s∈P,hO M m b T c p s))
private def kM:aq 6 (λ v=>ns (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)):=(dZ (G (D ![0] bJ) (G (aw 5 (D ![
 6] bJ)) (ap 5 (D ![6] bJ)))) ((D ![0] bJ).neg.conj (G (aw 5 (ap 1 ((D ![7] bJ).neg.conj (aB 2 7 (aB
 3 7 (ap 8 (ap 9 (D ![0,7,9,4,10,11,6] ji)))))))) (aw 1 ((D ![6] bJ).neg.imp (aB 2 6 (aB 3 6 (aw 7 (
 aw 8 (ap 5 (D ![0,6,8,4,9,10,11] ji)))))))))))
private lemma j5:dP ∅=({∅}:Z):=by
 ext s;simp only[dP,mS,mP,m1]
 refine⟨λ⟨a,_⟩=>zE λ x=>⟨λ b=>a b,λ b=>fE (nE _ b)⟩,λ a=>by
   subst a;exact⟨λ _ h=>h, .eq 0 0,[],λ _ h=>fE (lN h),λ _ h=>fE (nE _ h)⟩⟩
private lemma kY{M P:Z}(L:M=∅\/(∅:Z)∈M):ns M al b0 (aV M) (bY M) P↔P=dP M:=by
 have r:av b0 al:=ab _ _;have t:av (aV M) al:=ab _ _
 have b:∀m,aF b0 (O m)=cp m:=λ m=>by
   unfold b0;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 have c:∀m,aF (aV M) (O m)=aE (O m) M:=λ m=>by
   unfold aV;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 obtain rfl|h0M:=L
 . simp only[ns,uO,ne_eq,not_true_eq_false,uL,uU,j5]
   exact⟨λ⟨B,s,w,C⟩=>zE λ z=>by
       rw[m1];exact⟨B z,λ Q=>Q.trans C.symm▸w⟩,
     λ C=>C▸⟨λ _ h=>by simpa using h,∅,by simp,rfl⟩⟩
 . have E:M≠∅:=λ e=>nE _ (e▸h0M)
   simp only[ns,E,uL,ne_eq,not_false_eq_true,uO,uV];constructor
   . rintro⟨B,R⟩;ext s;rw[dH h0M];constructor
     . intro w;have⟨S,a,g,T⟩:=B s w
       obtain⟨m,rfl⟩:=aa.1 a;have u:0<m:=Nat.pos_of_ne_zero λ e=>g (e▸rfl)
       have y:=(ad t a).1 ((ad r a).1 T);rw[b m,c m] at y;have⟨_,F,p,j,U⟩:=y;obtain⟨v,k,rfl⟩:=bR.1 F
       exact⟨m,u,v,k,p,j,(fp u k j).1 U⟩
     . rintro⟨m,u,v,k,p,j,d,f⟩
       have a:=aa.2 ⟨m,rfl⟩;have g:O m≠∅:=λ e=>by have:=ao (show O m=O 0 from e);omega
       have y:=(ad t a).1 ((ad r a).1 (R _ a g));rw[b m,c m] at y
       obtain⟨V,H,J⟩:=y _ (bR.2 ⟨v,k,rfl⟩) p j;have⟨l,o⟩:=(fp u k j).1 J;have K:s=V:=zE λ x=>⟨λ q=>(
        o x (d q)).2 ((f x (d q)).1 q),λ q=>(f x (l q)).2 ((o x (l q)).1 q)⟩;exact K▸H
   . rintro rfl;refine⟨λ s w=> ?_,λ S a g=> ?_⟩
     . obtain⟨m,u,v,k,p,j,d,f⟩:=(dH h0M).1 w
       have a:=aa.2 ⟨m,rfl⟩
       refine⟨_,a,λ e=>by
        have:=ao (show O m=O 0 from e);omega,
        (ad r a).2 ((ad t a).2 ?_)⟩
       rw[b m,c m];exact⟨_,bR.2 ⟨v,k,rfl⟩,p,j,(fp u k j).2 ⟨d,f⟩⟩
     . obtain⟨m,rfl⟩:=aa.1 a
       have u:0<m:=Nat.pos_of_ne_zero λ e=>g (e▸rfl);refine(ad r a).2 ((ad t a).2 ?_)
       rw[b m,c m];intro _ F p j;obtain⟨v,k,rfl⟩:=bR.1 F
       let s:=M.sep λ x=>v.Eval M (uP (λ i=>aF p (O i)) 0 x);have A:s⊆M/\∀x∈M,x∈s↔v.Eval M (uP (λ i
         =>aF p (O i)) 0 x):=⟨λ _ q=>(mS.1 q).1,λ _ q=>⟨λ h=>(mS.1 h).2,λ h=>mS.2 ⟨q,h⟩⟩⟩
       exact⟨s,(dH h0M).2 ⟨m,u,v,k,p,j,A⟩,(fp u k j).2 A⟩
private lemma oe{J M:Z}(h:KP J)(H:M∈J)(h0:M=∅\/(∅:Z)∈M):dP M∈J:=by
 obtain rfl|h0M:=h0
 . rw[j5];exact fQ h (bL h)
 . have hT:=iB h H;have hF:=eM h;have hG:=dD h H
   have j:∀m:N,0<m->∃Y_∈J,∀s,s∈Y_↔∃c∈cp m,∃p∈aE (O m) M,hO M (O m) (aE (O m) M) (bY M) c p s:=λ m i
    =>by
     have w:=fg h m;have z:=b8 h H (n:=m);have hP:aq 6 (λ v=>∃K∈v 0,∃c∈K,∃L∈v 0,∃p∈L,v 0=I c p/\hO (
       v 2) (v 3) (v 4) (v 5) c p (v 1)):=bh 0 (D ![2,3,4,5,6,7,1] ji)
     let sub (c p:Z):Z:=M.sep λ x=>∀e∈O m,e=∅->∀u∈aE (O m) M,gc (O m) p e x u->(I c u)∈bY M
     have l:∀c∈cp m,∀p∈aE (O m) M,sub c p∈J:=λ c o p d=>
       let P:aq 6 (λ v=>∀e∈v 1,e=∅->∀u∈v 2,gc (v 1) (v 5) e (v 0) u->(I (v 4) u)∈v 3):=aw 1 ((D ![6]
        bJ).imp
           (aw 2 ((D ![1,5,6,0,7] jh).imp (D ![4,7,3] aJ))))
       bD h P ![O m,aE (O m) M,bY M,c,p] (fC (bc h m) (fC z (fC hT (fC (bG h _ w c o) (fC (bG h _ z
        p d) e0))))) H λ _ _=>iR
     let Fq (q:Z):Z:= @dite _ (∃c p,q=I c p) (pD _)
         (λ F=>sub (cH F) (cH (cS F)))
         (λ _=>∅)
     have A:∀c p,Fq (I c p)=sub c p:=λ c p=>by
       have F:∃c' p':Z,I c p=(I c' p'):=⟨c,p,rfl⟩;unfold Fq;rw[d1 F];have sp:=pI.1 (cS (cS F))
       exact congrArg₂ sub sp.1.symm sp.2.symm
     rcases cv h hP ![M,O m,aE (O m) M,bY M] (fC H (fC (bc h m) (fC z (fC hT e0)))) (b7 h w z) Fq (
      λ q Q y _=>by
         obtain⟨c,_,p,_,rfl⟩:=aM.1 Q;rw[A c p,aN]
         refine⟨λ F=>by
            subst F
            exact⟨c,p,rfl,λ _ a=>(mS.1 (show _∈sub c p from a)).1,λ x a=>by
              change x∈sub c p↔_;simp only[sub,mS];exact⟨And.right,λ r=>⟨a,r⟩⟩⟩,
           λ⟨_,_,ep,f,g⟩=> ?_⟩
         obtain⟨rfl,rfl⟩:=pI.1 ep
         ext x;simp only[sub,mS]
         exact⟨λ hy=>⟨f hy,(g x (f hy)).1 hy⟩,λ⟨a,R⟩=>(g x a).2 R⟩)
       (λ q Q=>by
         obtain⟨c,o,p,d,rfl⟩:=aM.1 Q;rw[A c p];exact l c o p d)
       with ⟨Y_,ax,az⟩
     refine⟨Y_,ax,λ s=>(az s).trans ?_⟩;constructor
     . rintro⟨q,Q,rfl⟩;obtain⟨c,o,p,d,rfl⟩:=aM.1 Q;rw[A c p]
       exact⟨c,o,p,d,λ _ a=>(mS.1 a).1,λ _ a=>⟨λ r=>(mS.1 r).2,λ r=>mS.2 ⟨a,r⟩⟩⟩
     . rintro⟨c,o,p,d,f,g⟩
       refine⟨I c p,aM.2 ⟨c,o,p,d,rfl⟩,?_⟩;rw[A c p];ext x;simp only[sub,mS]
       exact⟨λ t=>⟨f t,(g x (f t)).1 t⟩,λ⟨a,R⟩=>(g x a).2 R⟩
   have hQ:aq 6 (λ v=>(v 0=∅/\v 1=∅)\/(v 0≠∅/\∀S∈v 3,∀uf∈S,∀fm∈uf,S=I (v 0) fm->∀qg∈v 4,∀ug∈qg,∀T∈ug
     ,qg=I (v 0) T->(∀s∈v 1,∃c∈fm,∃p∈T,hO (v 2) (v 0) T (v 5) c p s)/\(∀c∈fm,∀p∈T,∃s∈v 1,hO (v 2) (v
     0) T (v 5) c p s))):=(dZ (G (D ![0] bJ) (D ![1] bJ)) ((D ![0] bJ).neg.conj (aB 3 0 (aB 4 0 ((G
     (aw 1 (ap 6 (ap 7 (D ![2,0,7,5,9,10,8] ji)))) (aw 6 (aw 7 (ap 1 (D ![2,0,7,5,8,9,10] ji))))))))
     ));let B (U:Z):Z:= @dite _ (0<aT U) (pD _)
       (λ i=>cH (j (aT U) i)) (λ _=>∅)
   have V:av b0 al:=ab _ _;have W:av (aV M) al:=ab _ _
   rcases cv h hQ ![M,b0,aV M,bY M] (fC H (fC hF (fC hG (fC hT e0)))) (a7 h) B (λ U b y _=>by
       obtain⟨_|k,rfl⟩:=aa.1 b
       . dsimp only[B];rw[ae,d2 (lF 0)];exact⟨λ e=>oI ⟨rfl,e⟩,λ r=>r.elim (λ h1=>h1.2) λ h2=>(h2.1
         rfl).elim⟩
       . have i:0<k+1:=sP k
         have X:O (k+1)≠∅:=λ e=>nE _ (by have m:O k∈O (k+1):=mI.2 (oI rfl);rwa[e] at m)
         have hY:=(cS (j (k+1) i)).2
         have a1:B (O (k+1))=cH (j (k+1) i):=by
           unfold B;simp only[ae,d1 i]
         have ef:aF b0 (O (k+1))=cp (k+1):=by
           unfold b0;rw[ah _ b,ae]
         have eg:aF (aV M) (O (k+1))=aE (O (k+1)) M:=by
           unfold aV;rw[ah _ b,ae]
         rw[a1];constructor
         . rintro rfl;refine oR ⟨X,(ad V b).2 ((ad W b).2 ?_)⟩
           rw[ef,eg];exact⟨λ s t=>(hY s).1 t,λ c o p d=>by
            let s:=M.sep λ x=>∀e∈O (k+1),e=∅->∀u∈aE (O (k+1)) M,gc (O (k+1)) p e x u->(I c u)∈bY M
            have C:hO M (O (k+1)) (aE (O (k+1)) M) (bY M) c p s:=⟨λ _ a=>(mS.1 a).1,λ _ a=>⟨λ r=>(
              mS.1 r).2,λ r=>mS.2 ⟨a,r⟩⟩⟩;exact⟨s,(hY s).2 ⟨c,o,p,d,C⟩,C⟩⟩
         . rintro(⟨e,_⟩|⟨_,R⟩);· exact fE (X e)
           have st:=(ad W b).1 ((ad V b).1 R);rw[ef,eg] at st;ext s;rw[hY]
           refine⟨st.1 s,λ⟨c,o,p,d,C⟩=> ?_⟩;have⟨u,a3,E⟩:=st.2 c o p d;have:s=u:=zE λ x=>⟨λ a=>(E.2
            x (C.1 a)).2 ((C.2 x (C.1 a)).1 a),λ a=>(C.2 x (E.1 a)).2 ((E.2 x (E.1 a)).1 a)⟩
           exact this▸a3)
     (λ U b=>by
       obtain⟨_|k,rfl⟩:=aa.1 b
       . dsimp only[B];rw[ae,d2 (lF 0)];exact bL h
       . simp only[B,ae,d1 (sP k)]
         exact(cS (j (k+1) (sP k))).1)
     with ⟨ci,ac,w⟩
   convert c9 h ac using 1
   ext s;simp only[mU,w,dH h0M];constructor
   . rintro⟨m,i,φ,hr,p,d,bk⟩
     refine⟨B (O m),⟨O m,aa.2 ⟨m,rfl⟩,rfl⟩,?_⟩;simp only[B,ae,d1 i]
     exact((cS (j m i)).2 s).2 ⟨_,bR.2 ⟨φ,hr,rfl⟩,p,d,(fp i hr d).2 bk⟩
   . rintro⟨_,⟨U,b,rfl⟩,t⟩
     obtain⟨_|k,rfl⟩:=aa.1 b
     . dsimp only[B] at t;rw[ae,d2 (lF 0)] at t;exact(nE _ t).elim
     . have i:=sP k
       simp only[B,ae,d1 i] at t;have⟨_,o,p,d,C⟩:=((cS (j (k+1) i)).2 s).1 t
       obtain⟨φ,hr,rfl⟩:=bR.1 o;exact⟨k+1,i,φ,hr,p,d,(fp i hr d).1 C⟩
private def oC(o t F f u:Z):Prop:=av f o/\av u o/\∀d∈o,∀i∈f,∀w∈i,∀b∈w,i=I d b->∀j∈u,∀y∈j,∀e∈y,j=I d
 e->∃k∈e,∃Gξ∈k,∃l∈e,∃m∈l,e=I Gξ m/\k4 b t Gξ/\lh b t Gξ F m/\(d=∅->b=∅)/\(∀c∈d,d=iT c c->∀h∈f,∀p∈h,∀
 a∈p,h=I c a->∀v∈u,∀z∈v,∀g∈z,v=I c g->∀q∈g,∀Gζ∈q,∀r∈g,∀s∈r,g=I Gζ s->ns a t F Gζ s b)/\((d≠∅/\∀c∈d,d
 ≠iT c c)->(∀x∈b,∃c∈d,∀h∈f,∀p∈h,∀a∈p,h=I c a->x∈a)/\(∀c∈d,∀h∈f,∀p∈h,∀a∈p,h=I c a->a⊆b))
private def pU:aq 5 (λ v=>oC (v 0) (v 1) (v 2) (v 3) (v 4)):=(G (D ![3,0] cM) (G (D ![4,0] cM) (aw 0
 (aB 3 5 (aB 4 5 (bh 7 ((G (D ![6,1,8] ig) (G (D ![6,1,8,2,9] g4) (G ((D ![5] bJ).imp (D ![6] bJ)) (
 G (aw 5 ((D ![5,10] ck).imp (aB 3 10 (aB 4 10 (dk 12 (D ![11,1,2,13,14,6] kM)))))) (((D ![5] bJ
 ).neg.conj (aw 5 (D ![5,10] ck).neg)).imp (G (aw 6 (ap 5 (aB 3 11 (dM 10 12)))) (aw 5 (aB 3 10 (D
 ![11,6] dq))))))))))))))))
private def cT(β:Y):Z:=a9 (an β) λ o=>cL (dR o)
private def kN(a:Y):Z:=a9 (an a) λ o=>(aV (cL (dR o))).pair (bY (cL (dR o)))
private lemma cG(a:Y):cL a=∅\/(∅:Z)∈cL a:=by
 by_cases b:a=0
 . exact oI (b▸bu)
 . exact oR (bu▸aU (pos_iff_ne_zero.2 b))
private lemma bw{b:Y}(d:b≠0)(e:∀c<b,b≠oS c):iL b:=⟨λ f=>d (eA (not_lt.1 (isMin_iff_forall_not_lt.1 f
  0)) bot_le),λ c a=>e c a.lt (Order.succ_eq_of_covBy a).symm⟩
private lemma ku(k:Y)(f u:Z):oC (an k) al b0 f u↔f=cT k/\u=kN k:=by
 have h:av (cT k) (an k):=ab _ _;have m:av (kN k) (an k):=ab _ _
 have j:∀c <k,aF (cT k) (an c)=cL c:=λ c d=>by
   unfold cT;rw[ah _ (aj.2 d),a4]
 have p:∀c <k,aF (kN k) (an c)=(aV (cL c)).pair (bY (cL c)):=λ c d=>by
   unfold kN;rw[ah _ (aj.2 d),a4]
 constructor
 . rintro⟨q,v,A⟩
   have s:∀c:Y,c<k->aF f (an c)=cL c/\aF u (an c)=(aV (cL c)).pair (bY (cL c)):=wellFounded_lt.fix (
    C:=λ c=>c<k->aF f (an c)=cL c/\aF u (an c)=(aV (cL c)).pair (bY (cL c)))
       λ c E d=>by
        have l:=aj.2 d;obtain⟨Gξ,U,w,R,F,V,H,J⟩:=aN.1 ((ad v l).1 ((ad q l).1 (A _ l)))
        have t:aF f (an c)=cL c:=by
         by_cases K:c=0
         . subst K;exact(V dh).trans bu.symm
         . by_cases y:∃g <c,c=oS g
           . obtain⟨g,b,rfl⟩:=y
             have a:=l3 b d;have i:=aj.2 a;have⟨W,X⟩:=E g b a
             have S:=b3.1 (X▸(ad v i).1
               ((ad q i).1 (H _ (aj.2 b) (bf g))))
             rw[W] at S;exact((kY (cG g)).1 S).trans (aP g).symm
           . have r:iL c:=bw K λ g b e=>y ⟨g,b,e⟩
             rcases J ⟨λ e=>K (bl (e.trans dh.symm)),λ o l e=>by
                obtain⟨g,b,rfl⟩:=(ar c o).1 l;exact y ⟨g,b,bl (e.trans (bf g).symm)⟩⟩
               with ⟨L,M⟩
             ext x;rw[aD r];constructor
             . intro B;have⟨o,l,ha⟩:=L x B
               obtain⟨g,b,rfl⟩:=(ar c o).1 l;have a:=l3 b d
               exact⟨g,b,(E g b a).1▸(ad q (aj.2 a)).1 ha⟩
             . rintro⟨g,b,B⟩;have a:=l3 b d
               exact((E g b a).1▸(ad q (aj.2 a)).1 (M _ (aj.2 b))) B
        rw[t] at R F;rw[(iJ _ _).1 R] at F w;rw[(j3 _ _).1 F] at w;exact⟨t,w⟩
   exact⟨bA q h λ o l=>by
       obtain⟨c,d,rfl⟩:=(ar k o).1 l;rw[j c d];exact(s c d).1,
     bA v m λ o l=>by
       obtain⟨c,d,rfl⟩:=(ar k o).1 l;rw[p c d];exact(s c d).2⟩
 . rintro⟨rfl,rfl⟩
   refine⟨h,m,λ o l=> ?_⟩;obtain⟨c,d,rfl⟩:=(ar k o).1 l;refine(ad h l).2 ((ad m l).2 ?_)
   rw[j c d,p c d]
   refine aN.2 ⟨_,_,rfl,(iJ _ _).2 rfl,(j3 _ _).2 rfl,λ e=>by
     cases bl (e.trans dh.symm);exact bu,
     λ z i he=> ?_,λ⟨P,Q⟩=> ?_⟩
   . obtain⟨g,b,rfl⟩:=(ar c z).1 i
     cases bl (he.trans (bf g).symm);have a:=l3 b d;have hoζ':=aj.2 a
     refine(ad h hoζ').2 ((ad m hoζ').2 ?_);rw[j g a,p g a];exact b3.2 ((kY (cG g)).2 (aP g))
   . have r:iL c:=bw
       (λ e=>P (e▸dh))
       (λ g b e=>Q _ (aj.2 b) (e▸bf g))
     refine⟨λ x B=> ?_,λ z i=> ?_⟩
     . have⟨g,b,T⟩:=(aD r).1 B
       have a:=l3 b d;have hoζ':=aj.2 a;exact⟨_,aj.2 b,(ad h hoζ').2 (by rwa[j g a])⟩
     . obtain⟨g,b,rfl⟩:=(ar c z).1 i
       have a:=l3 b d;have hoζ':=aj.2 a;exact(ad h hoζ').2 (by rw[j g a];exact ay (eL b))
private lemma jk{i:Z}(h:KP i):∀c:Y,an c∈i->cT c∈i/\kN c∈i/\cL c∈i:=wellFounded_lt.fix (C:=λ c=>an c∈
  i->cT c∈i/\kN c∈i/\cL c∈i) λ c ih m=>by
 have V:=a7 h;have hF:=eM h;let E (a:Y):=(aV (cL a)).pair (bY (cL a));have s:∀(g:Y->Z) (a:Y),a9 (an
   (oS a)) (λ o=>g (dR o))=iT (I (an a) (g a)) (a9 (an a) λ o=>g (dR o)):=λ g a=>bA (ab _ _)
    (bf a▸cj (ab _ _) (be _)) λ z hz=>by
    rw[ah _ hz];obtain rfl|hz':=mI.1 (bf a▸hz)
    . rw[a4,cU (ab _ _) (be _)]
    . rw[cK (ab _ _) (be _) hz',ah _ hz']
 have k:∀a <c,cT (oS a)∈i/\kN (oS a)∈i/\cL a∈i/\E a∈i:=λ a d=>by
  have l:=bG h _ m _ (aj.2 d);have⟨hf,hu,T⟩:=ih a d l;have F:=ba h (dD h T) (iB h T)
  exact⟨by rw[show cT (oS a)=_ from s cL a];exact b9 h (ba h l T) hf,by
    rw[show kN (oS a)=_ from s E a];exact b9 h (ba h l F) hu,T,F⟩
 have t:∀(b:Bool) (val:Y->Z),(∀a,a9 (an a) (λ o=>val (dR o))=cond b (cT a) (kN a))->(∀a<c,val a∈i)->
  a9 (an c) (λ o=>val (dR o))∈i:=λ b val H W=>by
    have X:aq 5 (λ v=>∃J∈v 1,∃o∈J,∃K∈v 1,∃y∈K,v 1=I o y/\o=v 0/\∃f∈v 2,∃u∈v 2,∃so∈v 2,so=iT o o/\oC
     so (v 3) (v 4) f u/\(I o y)∈cond b f u):=bh 1 (G (dE 5 0) (ap 2 (ap 2 (ap 2
       (G (D ![9,5] ck) (G (D ![9,3,4,7,8] pU) (by cases b;exact(D ![5,6,8] aJ);exact(D ![5,6,7] aJ)
        )))))))
    rcases f4 h X ![al,b0] (fC V (fC hF e0)) m (λ o=>o.pair (val (dR o))) (λ o l q hq=>by
       obtain⟨a,d,rfl⟩:=(ar c o).1 l;rw[a4];have⟨hf,hu,_,_⟩:=k a d
       have bv:an (oS a)∈i:=bf a▸b9 h (bG h _ m _ l) (bG h _ m _ l);have L:=aj.2 (lT a)
       have A:∀y,I (an a) y∈cond b (cT (oS a)) (kN (oS a))↔y=val a:=λ y=>by
         rw[<-H (oS a),<-aX (ab _ _) L,ah _ L,a4,uW]
       refine⟨λ eq=> ?_,λ⟨_,_,hp⟩=> ?_⟩
       . subst eq
         rcases hN h [cT (oS a),kN (oS a),an (oS a)] (by
          simp only[lK,lN,uU];rintro _ (rfl|rfl|rfl)<;>assumption) with ⟨w,hw,M⟩
         exact⟨w,hw,aN.2 ⟨_,_,rfl,rfl,_,M _ (by simp),_,M _ (by simp),_,M _ (by simp),bf a,(ku _ _ _
          ).2 ⟨rfl,rfl⟩,(A _).2 rfl⟩⟩
       . obtain⟨_,y,eq,rfl,_,_,_,_,_,_,af,hl,ag⟩:=aN.1 hp
         obtain⟨rfl,rfl⟩:=(ku _ _ _).1 (bf a▸af▸hl);exact eq.trans (cA _ ((A y).1 ag)))
      (λ o l=>by
       obtain⟨a,d,rfl⟩:=(ar c o).1 l;rw[a4];exact ba h (bG h _ m _ l) (W a d)) with ⟨fn,am,au⟩
    convert am using 1;ext;simp[au,bo]
 have P:cT c∈i:=t true cL (λ _=>rfl) λ a d=>(k a d).2.2.1
 have ax:kN c∈i:=t false E (λ _=>rfl) λ a d=>(k a d).2.2.2
 have az:cL c∈i:=by
  by_cases h0:c=0
  . exact h0▸bu▸bL h
  . by_cases Q:∃p <c,c=oS p
    . obtain⟨p,j,rfl⟩:=Q
      exact aP p▸oe h (k p j).2.2.1 (cG p)
    . have R:=bw h0 λ p j e=>Q ⟨p,j,e⟩
      rcases cv h (show aq 3 (λ v=>(I (v 0) (v 1))∈v 2) from aJ) ![cT c] (fC P e0) m (λ o=>cL (dR o)
       ) (λ o l y _=>by
         have r:=aX (f:=cT c) (y:=y) (ab _ _) l;unfold cT at r;rw[ah _ l] at r
         change y=cL (dR o)↔(I o y)∈cT c;exact⟨λ e=>r.1 e.symm,λ hp=>(r.2 hp).symm⟩)
       (λ o l=>by
         obtain⟨p,j,rfl⟩:=(ar c o).1 l;rw[a4];exact(k p j).2.2.1)
       with ⟨aW,S,B⟩
      have aZ:cL c=zU aW:=by
       ext x;rw[mU,aD R];constructor
       . rintro⟨p,j,U⟩
         exact⟨_,(B _).2 ⟨_,aj.2 j,by rw[a4]⟩,U⟩
       . rintro⟨_,M,U⟩;obtain⟨o,l,rfl⟩:=(B _).1 M
         obtain⟨p,j,rfl⟩:=(ar c o).1 l;rw[a4] at U;exact⟨p,j,U⟩
      exact aZ▸c9 h S
 exact⟨P,ax,az⟩
private lemma rz{X R:Z}(a:iw X R){P:{z//z∈X}->Prop}{x₀:{z//z∈X}}(b:P x₀):∃m:{z//z∈X},P m/\∀y:{z//z∈X
  },P y->y.1.pair m.1∉R:=a.induction (C:=λ x=>P x->∃m,P m/\∀y,P y->y.1.pair m.1∉R) x₀ (λ x c d=> @
  dite _ (∃y:{z//z∈X},P y/\y.1.pair x.1∈R) (pD _) (λ h=>c (cH h) (cS h).2 (cS h).1) λ e=>⟨x,d,λ y f
  g=>e ⟨y,f,g⟩⟩) b
private def mK(R m g h:Z):Prop:=∃k∈m,(∀a∈g,∀e∈a,∀b∈e,a=I k b->∀c∈h,∀f∈c,∀d∈f,c=I k d->(I b d)∈R)/\∀j
 ∈k,∀a∈g,∀e∈a,∀b∈e,a=I j b->∀c∈h,∀f∈c,∀d∈f,c=I j d->b=d
private def tC:=dI 4 (dX 1 (G (dy 2 4 (dy 3 4 (D ![5,6,0] aJ))) (dA 4 (dy 2 5 (dy 3 5 (dE 6 7))))))
private lemma s9{R:Z}{m}{a b}(h:av a (O m))(i:av b (O m)):mK R (O m) a b↔∃k<m,(aF a (O k)).pair (aF
  b (O k))∈R/\∀j<k,aF a (O j)=aF b (O j):=by
 constructor
 . rintro⟨p,g,l,o⟩
   obtain⟨k,c,rfl⟩:=aG.1 g;refine⟨k,c,(ad i g).1 ((ad h g).1 l),λ j e=> ?_⟩;have d:=ai.2 (l3 e c)
   exact(ad i d).1 ((ad h d).1 (o _ (ai.2 e)))
 . rintro⟨k,c,l,o⟩
   have g:=ai.2 c;refine⟨_,g,(ad h g).2 ((ad i g).2 l),λ q e=> ?_⟩;obtain⟨j,f,rfl⟩:=aG.1 e
   have d:=ai.2 (l3 f c);exact(ad h d).2 ((ad i d).2 (o j f))
private lemma kF{M R:Z}(F:hJ (λ a b:{z//z∈M}=>a.1.pair b.1∈R))(V:iw M R)(m:N):hJ (λ o s:{p//p∈aE (O
  m) M}=>mK R (O m) o.1 s.1)/\iw (aE (O m) M) ((cm (aE (O m) M) (aE (O m) M)).sep λ q=>∃o s,q=I o s
  /\mK R (O m) o s):=by
 let S:={p//p∈aE (O m) M};let d (p:S) (i:N) (h:i<m):{z//z∈M}:=⟨aF p.1 (O i),(ak.1 p.2).2 _ (ai.2 h)⟩
 have w:∀a b:S,mK R (O m) a.1 b.1↔∃i,∃h:i<m,(d a i h).1.pair (d b i h).1∈R/\∀j (f:j< i),d a j (l3 f
  h)=d b j (l3 f h):=λ a b=>(s9 (ak.1 a.2).1 (ak.1 b.2).1).trans
    (xC λ i=>⟨λ⟨h,r,g⟩=>⟨h,r,λ j f=>sX (g j f)⟩,λ⟨h,r,g⟩=>⟨h,r,λ j f=>cA sW (g j f)⟩⟩)
 refine⟨⟨λ a h=>let⟨i,t,r,_⟩:=(w a a).1 h;F.irrefl (d a i t) r,λ{a b c} h1 h2=>(w a c).2 ?_,λ{a b}
   hn=> ?_⟩,⟨λ p=> ?_⟩⟩
 . have⟨i,t,y,C⟩:=(w a b).1 h1;have⟨j,f,T,H⟩:=(w b c).1 h2
   obtain l|rfl|l:=lY i j
   . exact⟨i,t,H i l▸y,λ k u=>(C k u).trans (H k (l3 u l))⟩
   . exact⟨i,t,F.trans y T,λ k u=>(C k u).trans (H k u)⟩
   . exact⟨j,f,(C j l).symm▸T,λ k u=>(C k (l3 u l)).trans (H k u)⟩
 . have ex:∃i,∃h:i<m,d a i h≠d b i h:=bC λ W=>hn (sX (bA (ak.1 a.2).1 (ak.1 b.2).1 λ z X=>by
     obtain⟨i,t,rfl⟩:=aG.1 X;exact bC λ ne=>W ⟨i,t,λ e=>ne (cA sW e)⟩))
   have A:DecidablePred (λ i=>∃h:i<m,d a i h≠d b i h):=λ _=>pD _;obtain⟨t,ne⟩:= @fP _ A ex
   have B:∀j (f:j< @nF _ A ex),d a j (l3 f t)=d b j (l3 f t):=λ j f=>bC λ J=> @Nat.find_min _ A ex j
     f ⟨l3 f t,J⟩
   exact(F.total ne).imp (λ r=>(w a b).2 ⟨_,t,r,B⟩) λ r=>(w b a).2 ⟨_,t,r,λ j f=>(B j f).symm⟩
 . let rel (q r:S):Prop:=q.1.pair r.1∈(cm (aE (O m) M) (aE (O m) M)).sep
    λ z=>∃a b,z=I a b/\mK R (O m) a b
   let U (k:N) (q r:S):Prop:=(∀j (h:j<m-k),d q j (by omega)=d r j (by omega))/\mK R (O m) q.1 r.1
   have st:∀k ≤m,∀q,Acc (U k) q:=λ k=>by
    induction k with
    |zero=>
     intro _ q;exact aI q λ r ⟨B,E⟩=>by
      have⟨i,t,y,_⟩:=(w r q).1 E;exact(F.irrefl _ (B i (by omega)▸y)).elim
    |succ k K=>
     intro u;have L:m-(k+1)<m:=by omega
     have gx:∀x:{z//z∈M},∀q:S,d q _ L=x->Acc (U (k+1)) q:=λ x=>aO (V.apply x) λ _ _ P q v=>aO (K (by
       omega) q) (λ q _ Q v=>aI q λ r ⟨B,E⟩=>by
       by_cases e:d r _ L=d q _ L
       . exact Q r ⟨λ j f=>if J:j<m-(k+1) then B j J else by cases (show j=m-(k+1) by omega);exact e
         ,E⟩ (e.trans v)
       . have⟨i,t,y,C⟩:=(w r q).1 E
         obtain l|el|l:=lY i (m-(k+1))
         . exact(F.irrefl _ (B i l▸y)).elim
         . subst el;exact P _ (v▸y) r rfl
         . exact(e (C _ l)).elim) v
     exact λ q=>gx _ q rfl
   exact aO (st m le_rfl p) λ q _ K=>aI q λ r E=>K r ⟨λ _ h=>by
     omega,by
     have⟨_,_,ep,sl⟩:=(mS.1 E).2;obtain⟨rfl,rfl⟩:=pI.1 ep;exact sl⟩
private def qU(R a b e c d f:Z):Prop:=a∈c\/(a=c/\(b∈d\/(b=d/\mK R a e f)))
private def rC:=dI 7 (dZ (dM 1 4) (G (dE 1 4) (dZ (dM 2 5) (G (dE 2 5) (D ![0,1,3,6] tC)))))
private def mn(M F g h T s m k p:Z):Prop:=(∅:Z)∈m/\∀a∈g,∀re∈a,∀c∈re,a=I k c->(∀b∈F,∀i∈b,∀d∈i,b=I m d
 ->c∈d)/\(∀e∈h,∀j∈e,∀f∈j,e=I m f->hO M m f T c p s)
private def qh:=dI 9 (G (D ![6] kH) (dy 2 7 (G (dy 1 6 (dM 9 10)) (dy 3 6 (D ![0,6,10,4,9,8,5] ji)))
 ))
private def nL(M R d F e b T s m k p:Z):Prop:=mn M F e b T s m k p/\∀c∈d,∀f∈d,∀g∈b,∀i∈g,∀a∈i,g=I c a
 ->∀h∈a,mn M F e b T s c f h->¬qU R c f h m k p
private def pe:=dI 11 (G (D ![0,3,4,5,6,7,8,9,10] qh) (dA 2 (dA 2 (dy 5 11 (dA 13 ((D ![0,3,4,5,6,7,
 11,12,14] qh).imp (D ![1,11,12,14,8,9,10] rC).neg))))))
private def sC(M R k F r q T l m:Z):Prop:=∃a∈k,∃e∈k,∃f∈q,∃o∈f,∃b∈o,f=I a b/\∃g∈b,∃c∈k,∃h∈k,∃i∈q,∃p∈i
 ,∃d∈p,i=I c d/\∃j∈d,nL M R k F r q T l a e g/\nL M R k F r q T m c h j/\qU R a e g c h j
private def tU{n:N}(b a:F0 n){Q:(F0 n->Z)->Z->Prop}(c:aq (n+1) (λ w=>Q (λ i=>w (kS i)) (w (fL n)))):
  aq n (λ v=>∃q∈v b,∃r∈q,∃y∈r,q=I (v a) y/\∃p∈y,Q v p):=ap b (ap (fL n) (ap (fL (n+1)) (G (D ![(kS (
  kS (fL n))),(kS (kS (kS a))),fL (n+2)] bx) (ap (fL (n+2)) ((c.comp (fJ (fL (n+3)) λ i=>(kS (kS (kS
  i))).castSucc)).congr λ _=>by
 simp only[fA,lL,lC])))))
private def qV:aq 9 (λ v=>sC (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)):=ap 2 (ap 2 (tU
 5 9 (ap 2 (ap 2 (tU 5 12 (G (D ![0,1,2,3,4,5,6,7,9,10,11] pe) (G (D ![0,1,2,3,4,5,6,8,12,13,14] pe)
 (D ![1,9,10,11,12,13,14] rC))))))))
private def gw(M R:Z):Z:= @ite _ (M=∅) (pD _) ∅ ((cm (dP M) (dP M)).sep λ q=>∃a∈dP M,∃b∈dP M,q=I a b
 /\sC M R al b0 fG (aV M) (bY M) a b)
private lemma qj{M R:Z}(h0:M=∅\/(∅:Z)∈M)(hs:hJ (λ a b:{z//z∈M}=>a.1.pair b.1∈R))(hw:iw M R):hJ (λ a
 b:{z//z∈dP M}=>a.1.pair b.1∈gw M R)/\iw (dP M) (gw M R):=by
 obtain rfl|h0M:=h0
 . have az:∀a b:{z//z∈dP ∅},a.1.pair b.1∉gw ∅ R:=λ a b h=>by simp[gw] at h
   exact⟨⟨λ a=>az a a,λ h=>(az _ _ h).elim,λ{a b} h=>(h (sX (by
    have E:a.1∈({∅}:Z):=j5▸a.2;have F:b.1∈({∅}:Z):=j5▸b.2
    exact(m1.1 E).trans (m1.1 F).symm))).elim⟩,
    ⟨λ a=>aI a λ b h=>(az b a h).elim⟩⟩
 . have a3:M≠∅:=λ e=>nE _ (e▸h0M)
   let C:=Σm:N,N×{p//p∈aE (O m) M}
   let o:C->C->Prop:=λ⟨c,d,A⟩ ⟨f,i,t⟩=>c< f\/(c=f/\(d< i\/(d=i/\mK R (O c) A.1 t.1)))
   have dF:av b0 al:=ab _ _;have bV:av fG al:=ab _ _;have dG:av (aV M) al:=ab _ _
   have U:∀m,aF (aV M) (O m)=aE (O m) M:=λ m=>by
    dsimp only[aV];rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
   have af:∀{m:N} {Q:Z->Prop},(∃q∈aV M,∃r∈q,∃y∈r,q=I (O m) y/\∃p∈y,Q p)↔∃p∈aE (O m) M,Q p:=λ{m Q}=>⟨
     λ⟨_,hq,_,_,_,_,e,p,hp,hQ⟩=>U m▸((aX dG (aa.2 ⟨m,rfl⟩)).2 (e▸hq))▸⟨p,hp,hQ⟩,λ⟨p,hp,hQ⟩=>⟨_,a5 dG
     (aa.2 ⟨m,rfl⟩),{O m,aF (aV M) (O m)},by
      simp[I],
      aF (aV M) (O m),by simp,rfl,p,(U m).symm▸hp,hQ⟩⟩
   have j:∀u v:C,qU R (O u.1) (O u.2.1) u.2.2.1 (O v.1) (O v.2.1) v.2.2.1↔o u v:=λ⟨_,_,_⟩ ⟨_,_,_⟩=>
     by
    simp only[qU,o,ai,ao.eq_iff]
   have B:∀s (u:C),mn M b0 fG (aV M) (bY M) s (O u.1) (O u.2.1) u.2.2.1↔0<u.1/\cY (ix u.2.1)∈cp u.1
    /\hO M (O u.1) (aE (O u.1) M) (bY M) (cY (ix u.2.1)) u.2.2.1 s:=λ s ⟨m,k,p⟩=>by
      have T:=aa.2 ⟨m,rfl⟩;have hk:=aa.2 ⟨k,rfl⟩;unfold mn;dsimp only
      rw[show(∅:Z)=O 0 from rfl,ai,ad bV hk,ad dF T,ad dG T,U m]
      dsimp only[fG,b0];simp only[ah _ hk,ah _ T,ae]
   have J:hJ o:=⟨λ⟨m,k,p⟩ h=>by
      obtain h|⟨_,h|⟨_,h⟩⟩:=h;exact lF m h;exact lF k h;exact(kF hs hw m).1.irrefl p h,
     λ{u v w} E F=>by
      have⟨c,d,A⟩:=u;have⟨f,i,t⟩:=v;have⟨c3,c4,c5⟩:=w
      rcases E with E|⟨rfl,E|⟨rfl,E⟩⟩<;>rcases F with F|⟨rfl,F|⟨rfl,F⟩⟩
      exacts [oI (l3 E F),oI E,oI E,oI F,oR ⟨rfl,oI (l3 E F)⟩,oR ⟨rfl,oI E⟩,oI F,oR ⟨rfl,oI F⟩,oR ⟨
       rfl,oR ⟨rfl,(kF hs hw c).1.trans (y:=t) E F⟩⟩],
     λ{u v} hn=>by
      have⟨c,d,A⟩:=u;have⟨f,i,t⟩:=v;obtain h|rfl|h:=lY c f
      . exact oI (oI h)
      . obtain h|rfl|h:=lY d i
        . exact oI (oR ⟨rfl,oI h⟩)
        . exact((kF hs hw c).1.total λ e=>hn (by rw[e])).imp (λ h=>oR ⟨rfl,oR ⟨rfl,h⟩⟩) λ h=>oR ⟨rfl
          ,oR ⟨rfl,h⟩⟩
        . exact oR (oR ⟨rfl,oI h⟩)
      . exact oR (oI h)⟩
   have bk:WellFounded o:=⟨λ⟨m,k,p⟩=>(s0 m (motive:=λ m=>∀k p,Acc o ⟨m,k,p⟩) λ m b2 k=>s0 k λ k ca p
    =>(kF hs hw m).2.induction p λ K cb=>aI (⟨m,k,K⟩:C) λ⟨X,k',L⟩ h=>by
         obtain h|⟨T,h|⟨hk,h⟩⟩:=h
         . exact b2 X h k' L
         . cases T;exact ca k' h L
         . cases T;cases hk
           exact cb L (mS.2 ⟨aM.2 ⟨L.1,L.2,K.1,K.2,rfl⟩,L.1,K.1,rfl,h⟩)) k p⟩
   let gd (s:Z) (u:C):Prop:=mn M b0 fG (aV M) (bY M) s (O u.1) (O u.2.1) u.2.2.1
   have l:∀s (u:C),nL M R al b0 fG (aV M) (bY M) s (O u.1) (O u.2.1) u.2.2.1↔gd s u/\∀v,gd s v->¬o v
    u:=λ s u=>aR λ _=>⟨λ H ⟨X,k',L⟩ hg hl=>by
        have q:=(ad dG (aa.2 ⟨X,rfl⟩)).1
         (H _ (aa.2 ⟨X,rfl⟩) _ (aa.2 ⟨k',rfl⟩))
        rw[U X] at q;exact q L.1 L.2 hg ((j ⟨X,k',L⟩ u).2 hl),
       λ H mz bn kz cg=>by
        obtain⟨X,rfl⟩:=aa.1 bn;obtain⟨k',rfl⟩:=aa.1 cg;refine(ad dG bn).2 ?_;rw[U X]
        exact λ L bt hg hl=>H ⟨X,k',⟨L,bt⟩⟩ hg ((j ⟨X,k',⟨L,bt⟩⟩ u).1 hl)⟩
   have bv:∀s:{z//z∈dP M},∃u:C,gd s.1 u/\∀v,gd s.1 v->¬o v u:=λ s=>by
    obtain⟨m,T,φ,P,p,hp,hd⟩:=(dH h0M).1 s.2;have⟨k,ek⟩:=ii φ;exact bk.has_min {u|gd s.1 u} ⟨⟨m,k,⟨p,
     hp⟩⟩,(B s.1 ⟨m,k,⟨p,hp⟩⟩).2 ⟨T,ek▸bR.2 ⟨φ,P,rfl⟩,ek▸(fp T P hp).2 hd⟩⟩
   let S (s:{z//z∈dP M}):C:=cH (bv s)
   have cs:∀s,gd s.1 (S s)/\∀v,gd s.1 v->¬o v (S s):=λ s=>cS (bv s);have cu:∀s u,gd s.1 u/\(∀v,gd
     s.1 v->¬o v u)->u=S s:=λ s u ⟨g,m⟩=>bC λ ne=>(J.total ne).elim ((cs s).2 u g) (m _ (cs s).1)
   have ci:fI S:=λ a b e=>by
    have⟨T,hf,cl⟩:=(B a.1 (S a)).1 (cs a).1;have⟨_,_,cr⟩:=(B b.1 (S a)).1 (e▸(cs b).1)
    have⟨φ,P,bz⟩:=bR.1 hf;have am:=(fp T P (S a).2.2.2).1 (bz▸cl)
    have au:=(fp T P (S a).2.2.2).1 (bz▸cr);exact sX (zE λ x=>⟨λ hx=>(au.2 x (am.1 hx)).2 ((am.2 x (
      am.1 hx)).1 hx),λ hx=>(am.2 x (au.1 hx)).2 ((au.2 x (au.1 hx)).1 hx)⟩)
   have P:∀a b:{z//z∈dP M},a.1.pair b.1∈gw M R↔o (S a) (S b):=λ a b=>by
    simp only[gw,i2 a3,mS,aM,pI];refine⟨λ⟨_,_,_,_,_,⟨rfl,rfl⟩,dp,cz,k1,cB,E⟩=> ?_,λ hl=> ?_⟩
    . obtain⟨c,rfl⟩:=aa.1 cz;obtain⟨d,rfl⟩:=aa.1 cB
      obtain⟨A,V,m2,cF,k2,cP,F⟩:=af.1 E;obtain⟨f,rfl⟩:=aa.1 cF;obtain⟨i,rfl⟩:=aa.1 cP
      have⟨t,W,c0,c2,hl⟩:=af.1 F;exact cu a ⟨c,d,⟨A,V⟩⟩ ((l a.1 _).1 c0)▸cu b ⟨f,i,⟨t,W⟩⟩ ((l b.1 _
       ).1 c2)▸(j ⟨c,d,⟨A,V⟩⟩ ⟨f,i,⟨t,W⟩⟩).1 hl
    . exact⟨⟨_,a.2,_,b.2,rfl,rfl⟩,_,a.2,_,b.2,⟨rfl,rfl⟩,_,aa.2 ⟨_,rfl⟩,_,aa.2 ⟨_,rfl⟩,af.2 ⟨_,(S a
      ).2.2.2,_,aa.2 ⟨_,rfl⟩,_,aa.2 ⟨_,rfl⟩,af.2 ⟨_,(S b).2.2.2,(l a.1 _).2 (cs a),(l b.1 _).2 (cs b
      ),(j _ _).2 hl⟩⟩⟩
   exact⟨⟨λ a h=>J.irrefl _ ((P a a).1 h),λ E F=>(P _ _).2 (J.trans ((P _ _).1 E) ((P _ _).1 F)),
    λ hn=>(J.total λ e=>hn (ci e)).imp (P _ _).2 (P _ _).2⟩,⟨λ a=>(show∀u,Acc o u->∀x,S x=u->Acc _ x
    from λ u ac=>aO ac λ _ _ ih x ex=>aI x λ y hy=>ih _ (ex▸(P y x).1 hy) y rfl) _ (bk.apply _) a
    rfl⟩⟩
private lemma qm{a M R:Z}(h:KP a)(b:M∈a)(e:R∈a)(f:M=∅\/(∅:Z)∈M):gw M R∈a:=by
 by_cases d:M=∅
 . simp only[gw,i1 d];exact bL h
 . simp only[gw,i2 d]
   have c:=oe h b f;have g:=dI 9 (dX 8 (dX 8 (G (D ![0,9,10] bx) (D ![1,2,3,4,5,6,7,9,10] qV))))
   exact bD h g ![M,R,al,b0,fG,aV M,bY M,c|>λ _=>dP M] (fC b (fC e (fC (a7 h) (fC (eM h) (fC (jg h)
    (fC (dD h b) (fC (iB h b) (fC c e0)))))))) (b7 h c c) λ _ _=>iR
private def nt(f a x:Z):Prop:=(∀q∈f,∀u∈q,∀c∈u,q=I a c->x∈c)/\∀b∈a,∀q∈f,∀u∈q,∀d∈u,q=I b d->x∉d
private def rD:=dI 3 (G (dy 0 1 (dM 2 3)) (dA 1 (dy 0 3 (dM 2 4).neg)))
private def kZ(o f rw x y:Z):Prop:=∃a∈o,∃b∈o,nt f a x/\nt f b y/\(a∈b\/(a=b/\∀q∈rw,∀u∈q,∀c∈u,q=I a c
 ->(I x y)∈c))
private def oD:=dI 5 (dX 0 (dX 0 (G (D ![1,5,3] rD) (G (D ![1,6,4] rD) (dZ (dM 5 6) (G (dE 5 6) (dy
 2 5 (D ![3,4,7] aJ))))))))
private def nU:Y->Z:=wellFounded_lt.fix λ a c=> @dite _ (a=0) (pD _) (λ _=>∅) λ _=> @dite _ (∃d<a,a=
 oS d) (pD _) (λ b=>gw (cL (cH b)) (c (cH b) (cS b).1)) λ _=>(cm (cL a) (cL a)).sep λ q=>∃x∈cL a,∃y∈
 cL a,q=I x y/\kZ (an a) (cT a) (a9 (an a) λ o=> @dite _ (dR o<a) (pD _) (λ h=>c (dR o) h) λ _=>∅) x
 y
private def gb(a:Y):Z:=a9 (an a) λ o=>nU (dR o)
private lemma qW:nU 0=∅:=by rw[nU,wellFounded_lt.fix_eq];simp
private lemma pg(a:Y):nU (oS a)=gw (cL a) (nU a):=by
 have c:oS a≠0:=λ e=>nG bot_le (e▸lT a);have b:∃f < oS a,oS a=oS f:=⟨a,lT a,rfl⟩
 have d:cH b=a:=Order.succ_injective (cS b).2.symm
 conv_lhs=>rw[nU,wellFounded_lt.fix_eq]
 simp only[d2 c,d1 b];rw[d];rfl
private lemma nN{a:Y}(b:iL a):nU a=(cm (cL a) (cL a)).sep λ q=>∃x∈cL a,∃y∈cL a,q=I x y/\kZ (an a) (
  cT a) (gb a) x y:=by
 have i:a≠0:=b.bot_lt.ne';have f:¬∃c <a,a=oS c:=λ⟨c,_,e⟩=>(e▸b).2 c (Order.covBy_succ c)
 conv_lhs=>rw[nU,wellFounded_lt.fix_eq]
 simp only[d2 i,d2 f]
 have g:(a9 (an a) λ o=>if dR o<a then nU (dR o) else ∅)=gb a:=bA (ab _ _) (ab _ _) λ o d=>by
  obtain⟨j,h,rfl⟩:=(ar a o).1 d;unfold gb;simp only[ah _ d,a4,i1 h]
 ext q;simp only[mS]
 refine aR λ _=>xC λ x=>aR λ _=>xC λ y=>aR λ _=>aR λ _=> ?_;convert iR using 2
 refine g.symm.trans (bA (ab _ _) (ab _ _) λ o d=> ?_);simp only[ah _ d];split_ifs<;>rfl
private lemma qX(g:Y):hJ (λ a b:{z//z∈cL g}=>a.1.pair b.1∈nU g)/\iw (cL g) (nU g):=
 wellFounded_lt.induction (C:=λ g=>hJ (λ a b:{z//z∈cL g}=>a.1.pair b.1∈nU g)/\iw (cL g) (nU g)) g
 λ g ih=>by
 by_cases h0:g=0
 . subst h0
   have L:∀a:{z//z∈cL 0},False:=λ a=>nE _ (by have m:a.1∈(∅:Z):=bu▸a.2;exact m)
   exact⟨⟨λ a=>(L a).elim,λ{a}=>(L a).elim,λ{a}=>(L a).elim⟩,⟨λ a=>(L a).elim⟩⟩
 . by_cases hs:∃o < g,g=oS o
   . obtain⟨o,j,rfl⟩:=hs
     have M:=qj (cG o) (ih o j).1 (ih o j).2;rw[pg];exact⟨⟨λ a h=>M.1.irrefl ⟨a.1,aP o▸a.2⟩ h,λ{a b
       c} B Q=>M.1.trans (x:=⟨a.1,aP o▸a.2⟩) (y:=⟨b.1,aP o▸b.2⟩) (z:=⟨c.1,aP o▸c.2⟩) B Q,λ{a b} hn=>
       M.1.total (x:=⟨a.1,aP o▸a.2⟩) (y:=⟨b.1,aP o▸b.2⟩) λ e=>hn (sX (sJ e))⟩,by rw[aP];exact M.2⟩
   . have R:=bw h0 λ o j e=>hs ⟨o,j,e⟩
     have T:av (cT g) (an g):=ab _ _;have am:av (gb g) (an g):=ab _ _
     have F:∀f < g,aF (cT g) (an f)=cL f:=λ f l=>by
       unfold cT;rw[ah _ (aj.2 l),a4]
     have S:∀f < g,aF (gb g) (an f)=nU f:=λ f l=>by
       unfold gb;rw[ah _ (aj.2 l),a4]
     have i:∀f < g,∀x,nt (cT g) (an f) x↔x∈cL f/\∀o < f,x∉cL o:=λ f l x=>by
       unfold nt;rw[ad T (aj.2 l),F f l];refine aR λ _=>⟨λ H o j=> ?_,λ H b hb=> ?_⟩
       . have B:=(ad T (aj.2 (l3 j l))).1
          (H _ (aj.2 j))
         rwa[F o (l3 j l)] at B
       . obtain⟨o,j,rfl⟩:=(ar f b).1 hb
         refine(ad T (aj.2 (l3 j l))).2 ?_;rw[F o (l3 j l)];exact H o j
     let q (x:{z//z∈cL g}):Y:=sInf {f:Y|x.1∈cL f}
     have d:∀x:{z//z∈cL g},q x< g/\x.1∈cL (q x)/\∀o <q x,x.1∉cL o:=λ x=>by
       have⟨U,P,J⟩:=(aD R).1 x.2;exact⟨l2 (csInf_le' (s:={f|x.1∈cL f}) J) P,csInf_mem (s:={f|x.1∈cL
        f}) ⟨U,J⟩,λ o j (hm:x.1∈cL o)=>nG (csInf_le' (s:={f|x.1∈cL f}) hm) j⟩
     have r:∀(x:{z//z∈cL g}) f,x.1∈cL f->(∀o < f,x.1∉cL o)->f=q x:=λ x f B Q=>eA
         (not_lt.1 λ hl=>Q _ hl (d x).2.1) (csInf_le' B)
     have k:∀x y:{z//z∈cL g},x.1.pair y.1∈nU g↔q x<q y\/(q x=q y/\x.1.pair y.1∈nU (q x)):=λ x y=>by
       rw[nN R];simp only[mS,aM,pI];constructor
       . rintro⟨_,_,_,_,_,⟨rfl,rfl⟩,ax,K,az,V,b1,b2,hc⟩
         obtain⟨t,p,rfl⟩:=(ar g ax).1 K;obtain⟨A,E,rfl⟩:=(ar g az).1 V
         have W:=r x t ((i t p x.1).1 b1).1 ((i t p x.1).1 b1).2
         have e2:=r y A ((i A E y.1).1 b2).1 ((i A E y.1).1 b2).2;subst W;subst e2
         refine hc.imp aj.1 λ⟨e,hr⟩=>⟨bl e,?_⟩;have B:=(ad am K).1 hr;rwa[S _ p] at B
       . intro hc
         have B:=(d x).1;have Q:=(d y).1
         refine⟨⟨x.1,x.2,y.1,y.2,rfl,rfl⟩,x.1,x.2,y.1,y.2,⟨rfl,rfl⟩,_,aj.2 B,_,aj.2 Q,(i _ B x.1).2
          (d x).2,(i _ Q y.1).2 (d y).2,hc.imp aj.2 λ⟨e,hr⟩=>⟨cA an e,?_⟩⟩
         refine(ad am (aj.2 B)).2 ?_;rwa[S _ B]
     refine⟨⟨λ x h=> ?_,λ{x y z} B Q=> ?_,λ{x y} hne=> ?_⟩,⟨λ x=> ?_⟩⟩
     . obtain h|⟨_,h⟩:=(k x x).1 h
       . exact lF _ h
       . exact(ih _ (d x).1).1.irrefl ⟨x.1,(d x).2.1⟩ h
     . refine(k x z).2 ?_
       rcases (k x y).1 B with l1_|⟨W,r1⟩<;>rcases (k y z).1 Q with l2_|⟨e2,r2⟩
       . exact oI (l3 l1_ l2_)
       . exact oI (e2▸l1_)
       . exact oI (W.symm▸l2_)
       . exact oR ⟨W.trans e2,(ih _ (d x).1).1.trans (x:=⟨x.1,(d x).2.1⟩) (y:=⟨y.1,W.symm▸(d y).2.1⟩
         ) (z:=⟨z.1,(W.trans e2).symm▸(d z).2.1⟩) r1 (by rwa[<-W] at r2)⟩
     . obtain h|he|h:=lY (q x) (q y)
       . exact oI ((k x y).2 (oI h))
       . exact((ih _ (d x).1).1.total (x:=⟨x.1,(d x).2.1⟩) (y:=⟨y.1,he.symm▸(d y).2.1⟩) (λ e=>hne (
         sX (sJ e)))).imp (λ h=>(k x y).2 (oR ⟨he,h⟩)) λ h=>(k y x).2 (oR ⟨he.symm,by rwa[<-he]⟩)
       . exact oR ((k y x).2 (oI h))
     . let rB (u v:{z//z∈cL g}):Prop:=u.1.pair v.1∈nU g
       have X:∀f,f< g->∀a:{z//z∈cL g},q a=f->Acc rB a:=λ f=>wellFounded_lt.induction (C:=λ f=>f< g->
         ∀a,q a=f->Acc rB a) f
          λ f aZ l a ha=>by
           have af:∀w:{z//z∈cL f},∀a:{z//z∈cL g},q a=f->a.1=w.1->Acc rB a:=λ w=>(ih f l).2.induction
            (C:=λ w=>∀a,q a=f->a.1=w.1->Acc rB a) w
            λ w bn a ha bt=>aI a λ b hb=>by
             obtain hl|⟨eb,hr⟩:=(k b a).1 hb
             . rw[ha] at hl;exact aZ _ hl (l3 hl l) b rfl
             . exact bn ⟨b.1,(eb.trans ha)▸(d b).2.1⟩ (by
               have h':b.1.pair a.1∈nU (q b):=hr;rwa[bt,eb,ha] at h') b (eb.trans ha) rfl
           exact af ⟨a.1,ha▸(d a).2.1⟩ a ha rfl
       exact X (q x) (d x).1 x rfl
private def ph(o s F t f u rw:Z):Prop:=av rw o/\∀g∈o,∀v∈f,∀z∈v,∀a∈z,v=I g a->∀pr∈rw,∀A∈pr,∀d∈A,pr=I
 g d->(g=∅->d=∅)/\(∀i∈g,g=iT i i->∀l∈f,∀B∈l,∀e∈B,l=I i e->∀m∈u,∀C∈m,∀h∈C,m=I i h->∀w∈rw,∀E∈w,∀j∈E,w=
 I i j->∀p∈h,∀Gζ∈p,∀r∈h,∀k∈r,h=I Gζ k->(e=∅->d=∅)/\(e≠∅->(∀q∈d,∃b∈a,∃c∈a,q=I b c/\sC e j s F t Gζ k
 b c)/\(∀b∈a,∀c∈a,sC e j s F t Gζ k b c->(I b c)∈d)))/\((g≠∅/\∀i∈g,g≠iT i i)->(∀q∈d,∃x∈a,∃y∈a,q=I x
 y/\kZ g f rw x y)/\(∀x∈a,∀y∈a,kZ g f rw x y->(I x y)∈d))
private def sD:aq 7 (λ v=>ph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)):=(G (D ![6,0] cM) (aw 0 (aB
 4 7 (aB 6 7 (G ((D ![7] bJ).imp (D ![9] bJ)) (G (aw 7 ((D ![7,10] ck).imp (aB 4 10 (aB 5 10 (aB 6
 10 (dk 12 (G ((D ![11] bJ).imp (D ![9] bJ)) ((D ![11] bJ).neg.imp (G (aw 9 (ap 8 (ap 8 (G (D ![16,
 17,18] bx) (D ![11,13,1,2,3,14,15,17,18] qV))))) (aw 8 (aw 8 ((D ![11,13,1,2,3,14,15,16,17] qV).imp
 (D ![16,17,9] aJ))))))))))))) (((D ![7] bJ).neg.conj (aw 7 (D ![7,10] ck).neg)).imp (G (aw 9 (ap 8
 (ap 8 (G (D ![10,11,12] bx) (D ![7,4,6,11,12] oD))))) (aw 8 (aw 8 ((D ![7,4,6,10,11] oD).imp (D ![
 10,11,9] aJ))))))))))))
private lemma l5{d j:Y}(f:d<j){rw:Z}(q:av rw (an j))(r:∀k<d,aF rw (an k)=nU k)(x y:Z):kZ (an d) (cT
  j) rw x y↔kZ (an d) (cT d) (gb d) x y:=by
 have g:av (cT j) (an j):=ab _ _;have h:av (cT d) (an d):=ab _ _;have o:av (gb d) (an d):=ab _ _
 have t:∀a∈an d,∀z,nt (cT j) a z↔nt (cT d) a z:=λ a u z=>by
  obtain⟨k,c,rfl⟩:=(ar d a).1 u;unfold nt;have l:=aj.2 (l3 c f);rw[ad g l,ad h u]
  have v:∀m (e:m<d),aF (cT j) (an m)=aF (cT d) (an m):=λ m e=>by
   unfold cT;rw[ah _ (aj.2 (l3 e f)),ah _ (aj.2 e)]
  rw[v k c];refine aR λ _=>f2 λ b w=> ?_;obtain⟨m,e,rfl⟩:=(ar k b).1 w;have s:=aj.2 (l3 e c)
  rw[ad g (aj.2 (l3 (l3 e c) f)),ad h s,v m (l3 e c)]
 unfold kZ
 refine xC λ i=>aR λ l=>xC λ p=>aR λ A=>aC (t i l x) (aC (t p A y) (or_congr_right (aR λ _=> ?_)))
 obtain⟨k,c,rfl⟩:=(ar d i).1 l;rw[ad q (aj.2 (l3 c f)),ad o l,r k c];unfold gb;rw[ah _ l,a4]
private lemma pj(j:Y)(rw:Z):ph (an j) al b0 fG (cT j) (kN j) rw↔rw=gb j:=by
 have w:av (cT j) (an j):=ab _ _;have J:av (kN j) (an j):=ab _ _;have k:av (gb j) (an j):=ab _ _
 have l:∀g <j,aF (cT j) (an g)=cL g:=λ g c=>by
   unfold cT;rw[ah _ (aj.2 c),a4]
 have E:∀g <j,aF (kN j) (an g)=(aV (cL g)).pair (bY (cL g)):=λ g c=>by
   unfold kN;rw[ah _ (aj.2 c),a4]
 have m:∀g <j,aF (gb j) (an g)=nU g:=λ g c=>by
   unfold gb;rw[ah _ (aj.2 c),a4]
 constructor
 . rintro⟨r,H⟩
   have M:∀g,g<j->aF rw (an g)=nU g:=λ g=>wellFounded_lt.induction (C:=λ g=>g<j->aF rw (an g)=nU g)
    g
      λ g P c=>by
       have K:=aj.2 c;have L:=(ad r K).1 ((ad w K).1 (H _ K));rw[l g c] at L
       by_cases Q:g=0
       . subst Q;exact(L.1 dh).trans qW.symm
       . by_cases R:∃h < g,g=oS h
         . obtain⟨h,d,rfl⟩:=R
           have f:=l3 d c;have i:=aj.2 f
           have s:=(ad r i).1 ((ad J i).1
             ((ad w i).1 (L.2.1 _ (aj.2 d) (bf h))))
           rw[l h f,E h f,P h d f,b3] at s;rw[pg]
           by_cases z:cL h=∅
           . simp only[gw,i1 z];exact s.1 z
           . simp only[gw,i2 z];rw[aP] at s
             ext q;simp only[mS,aM]
             exact⟨λ F=>by
               obtain⟨a,t,b,u,rfl,p⟩:=(s.2 z).1 q F;exact⟨⟨a,t,b,u,rfl⟩,a,t,b,u,rfl,p⟩,
              λ⟨_,a,t,b,u,eq,p⟩=>eq▸(s.2 z).2 a t b u p⟩
         . have v:=bw Q λ h d e=>R ⟨h,d,e⟩
           have U:=L.2.2 ⟨λ e=>Q (bl (e.trans dh.symm)),λ b u e=>by
              obtain⟨h,d,rfl⟩:=(ar g b).1 u;exact R ⟨h,d,bl (e.trans (bf h).symm)⟩⟩
           rw[nN v];ext q;simp only[mS,aM]
           exact⟨λ F=>by
              obtain⟨x,A,y,B,rfl,p⟩:=U.1 q F
              exact⟨⟨x,A,y,B,rfl⟩,x,A,y,B,rfl,(l5 c r (λ h d=>P h d (l3 d c)) x y).1 p⟩,
             λ⟨_,x,A,y,B,eq,p⟩=>eq▸U.2 x A y B ((l5 c r (λ h d=>P h d (l3 d c)) x y).2 p)⟩
   refine bA r k λ o K=> ?_;obtain⟨g,c,rfl⟩:=(ar j o).1 K;rw[M g c,m g c]
 . rintro rfl;refine⟨k,λ a t=> ?_⟩
   obtain⟨g,c,rfl⟩:=(ar j a).1 t;refine(ad w t).2 ((ad k t).2 ?_);rw[l g c,m g c]
   refine⟨λ e=>by
     cases bl (e.trans dh.symm);exact qW,
     λ b u e=> ?_,λ⟨S,T⟩=> ?_⟩
   . obtain⟨h,d,rfl⟩:=(ar g b).1 u
     cases bl (e.trans (bf h).symm);have f:=l3 d c;have i:=aj.2 f
     refine(ad w i).2 ((ad J i).2 ((ad k i).2 ?_));rw[l h f,E h f,m h f,b3,aP,pg]
     refine⟨λ z=>by simp[gw,i1 z],λ z=> ?_⟩;simp only[gw,i2 z]
     exact⟨λ _ F=>(mS.1 F).2,λ a t b u p=>mS.2 ⟨aM.2 ⟨a,t,b,u,rfl⟩,a,t,b,u,rfl,p⟩⟩
   . have v:=bw (λ e=>S (by rw[e,dh]))
      λ h d e=>T _ (aj.2 d) (e▸bf h)
     have V:=l5 c k (λ h d=>m h (l3 d c));rw[nN v]
     exact⟨λ _ F=>by
       obtain⟨x,A,y,B,rfl,p⟩:=(mS.1 F).2;exact⟨x,A,y,B,rfl,(V x y).2 p⟩,
      λ x A y B p=>mS.2 ⟨aM.2 ⟨x,A,y,B,rfl⟩,x,A,y,B,rfl,(V x y).1 p⟩⟩
private lemma ta{k:Z}(h:KP k):∀b:Y,an b∈k->gb b∈k/\nU b∈k:=wellFounded_lt.fix λ b ih c=>by
 have g:∀a <b,gb (oS a)∈k/\nU a∈k:=λ a d=>by
   have l:=bG h _ c _ (aj.2 d);have⟨L,U⟩:=ih a d l
   have M:av (iT (I (an a) (nU a)) (gb a)) (an (oS a)):=(bf a).symm▸cj (ab _ _) (be _)
   have P:gb (oS a)=iT (I (an a) (nU a)) (gb a):=bA (ab _ _) M λ z t=>by
       unfold gb;rw[ah _ t];obtain rfl|hz':=mI.1 (bf a▸t)
       . rw[a4,cU (ab _ _) (be _)]
       . rw[cK (ab _ _) (be _) hz']
         rw[ah _ hz']
   exact⟨P▸b9 h (ba h l U) L,U⟩
 have⟨Q,au,s⟩:=jk h b c
 have V:aq 8 (λ v=>∃f∈v 2,∃u∈v 2,∃rw∈v 2,∃m∈v 2,m=iT (v 0) (v 0)/\oC m (v 3) (v 4) f u/\ph m (v 3) (
  v 4) (v 5) f u rw/\(I (v 0) (v 1))∈rw):=ap 2 (ap 2 (ap 2 (ap 2
     (G (D ![11,0] ck) (G (D ![11,3,4,8,9] pU) (G (D ![11,3,4,5,8,9,10] sD) (D ![0,1,10] aJ)))))))
 have hQ:aq 6 (λ v=>∃A∈v 1,∃o∈A,∃B∈v 1,∃y∈B,v 1=I o y/\o=v 0/\∃f∈v 2,∃u∈v 2,∃rw∈v 2,∃m∈v 2,m=iT o o
   /\oC m (v 3) (v 4) f u/\ph m (v 3) (v 4) (v 5) f u rw/\(I o y)∈rw):=bh 1 (G (dE 6 0) (D ![6,7,2,3
   ,4,5,0,0] V));have _:=V
 rcases f4 h hQ ![al,b0,fG] (fC (a7 h) (fC (eM h) (fC (jg h) e0))) c (λ o=>o.pair (nU (dR o))) (λ o
  l q _=>by
     obtain⟨a,d,rfl⟩:=(ar b o).1 l;rw[a4];constructor
     . rintro rfl
       have C:=bG h _ c _ l;have E:an (oS a)∈k:=bf a▸b9 h C C;obtain⟨lf,lu,_⟩:=jk h _ E
       have⟨lr,_⟩:=g a d
       rcases hN h [cT (oS a),kN (oS a),gb (oS a),an (oS a)] (by
          intro z t;simp only[lK,lN,uU] at t
          rcases t with rfl|rfl|rfl|rfl<;>assumption) with ⟨w,R,i⟩
       refine⟨w,R,aN.2 ⟨_,_,rfl,rfl,_,i _ (by simp),_,i _ (by simp),_,i _ (by simp),_,i _ (by simp),
        bf a,(ku _ _ _).2 ⟨rfl,rfl⟩,(pj _ _).2 rfl,?_⟩⟩;have W:=a5 (f:=gb (oS a)) (ab _ _)
         (aj.2 (lT a))
       unfold gb at W;rwa[ah _ (aj.2 (lT a)),a4] at W
     . rintro⟨w,_,S⟩
       obtain⟨x',y,ep,ex,f,_,u,_,rw,_,m,_,F,X,T,hp⟩:=aN.1 S;have ex':x'=an a:=ex;subst ex'
       refine(ep:_=I (an a) y).trans (cA _ ?_);rw[<-bf] at F;rw[F] at X T
       obtain⟨ef,eu⟩:=(ku _ _ _).1 X;rw[ef,eu] at T;have ew:=(pj _ _).1 T;rw[ew] at hp
       have he:=((aX (ab _ _)
         (aj.2 (lT a))).2 hp).symm
       rw[ah _ (aj.2 (lT a)),a4] at he;rw[he])
   (λ o l=>by
     obtain⟨a,d,rfl⟩:=(ar b o).1 l;rw[a4];exact ba h (bG h _ c _ l) (g a d).2)
   with ⟨rs,H,J⟩
 have p:gb b∈k:=by
   convert H using 1;ext q;simp only[gb,bo,J]
 refine⟨p,?_⟩
 by_cases h0:b=0
 . exact h0▸qW▸bL h
 . by_cases L:∃r <b,b=oS r
   . obtain⟨r,j,rfl⟩:=L
     exact pg r▸qm h (jk h r (bG h _ c _ (aj.2 j))).2.2 (g r j).2 (cG r)
   . have K:=bw h0 λ r j e=>L ⟨r,j,e⟩
     rw[nN K];have hD:aq 5 (λ v=>∃x∈v 4,∃y∈v 4,v 0=I x y/\kZ (v 1) (v 2) (v 3) x y):=ap 4 (ap 4 (G (
      D ![0,5,6] bx) (D ![1,2,3,5,6] oD)))
     exact bD h hD ![an b,cT b,gb b,cL b] (fC c (fC Q (fC p (fC s e0)))) (b7 h s s) λ _ _=>iR
private def a8{A:Type*}(E:A->A->Prop):(N->A)->SF->Prop
 |v, .mem i j=>E (v i) (v j)
 |v, .eq i j=>v i=v j
 |v, .neg φ=>¬a8 E v φ
 |v, .conj φ ψ=>a8 E v φ/\a8 E v ψ
 |v, .all i φ=>∀x:A,a8 E (uP v i x) φ
private lemma dx{A:Type*}{E:A->A->Prop}:∀(b:SF) {a v₂:N->A},(∀k<a6 b,a k=v₂ k)->(a8 E a b↔a8 E v₂ b)
 | .mem i j,_,_,h=>by
  dsimp[a8,a6] at h⊢;rw[h i (by omega),h j (by omega)]
 | .eq i j,_,_,h=>by
  dsimp[a8,a6] at h⊢;rw[h i (by omega),h j (by omega)]
 | .neg b,_,_,h=>nC (dx b h)
 | .conj b ψ,_,_,h=>aC (dx b λ k c=>h k (l1 c (xL _ _))) (dx ψ λ k c=>h k (l1 c (xR _ _)))
 | .all i b,a,v₂,h=>forall_congr' λ x=>dx b λ k c=>by
  by_cases d:k=i
  . subst d;simp
  . simp only[uN d];exact h k (l1 c (xR _ _))
private lemma jO{A B:Type*}{b:A->A->Prop}{d:B->B->Prop}(e:A≃ B)(f:∀x y,b x y↔d (e x) (e y)):∀(a:SF)
 (v:N->A),a8 b v a↔a8 d (λ k=>e (v k)) a
 | .mem i j,v=>f (v i) (v j)
 | .eq i j,v=>e.injective.eq_iff.symm
 | .neg a,v=>nC (jO e f a v)
 | .conj a ψ,v=>aC (jO e f a v) (jO e f ψ v)
 | .all i a,v=>⟨λ h y=>by
   have c:=(jO e f a (uP v i (e.symm y))).1 (h (e.symm y));refine(dx a (λ k _=> ?_)).1 c
   by_cases g:k=i;· subst g;simp
   . simp[uN g],
  λ h x=>(jO e f a _).2 ((dx a (λ k _=>by
   by_cases g:k=i;· subst g;simp
   . simp[uN g])).2 (h (e x)))⟩
private lemma iO(M:Z):∀(c:SF) (v:N->{z//z∈M}),a8 (λ a b:{z//z∈M}=>a.1∈b.1) v c↔c.Eval M (λ k=>(v k
 ).1)
 | .mem _ _,_=>iR
 | .eq _ _,_=>q0
 | .neg c,v=>nC (iO M c v)
 | .conj c ψ,v=>aC (iO M c v) (iO M ψ v)
 | .all i c,v=>⟨λ h x e=>(bH c λ k _=>by
   by_cases d:k=i;· subst d;simp
   . simp[uN d]).1 ((iO M c _).1 (h ⟨x,e⟩)),
  λ h ⟨x,e⟩=>(iO M c _).2 ((bH c λ k _=>by
   by_cases d:k=i;· subst d;simp
   . simp[uN d]).2 (h x e))⟩
private lemma nu{A:Type*}{E:A->A->Prop}{W:Set A}(f:∀x∈W,∀y,E y x->y∈W){g:SF}(s:g.IsDelta0):∀v:N->{a
  //a∈W},a8 (λ x y:{a//a∈W}=>E x.1 y.1) v g↔a8 E (λ k=>(v k).1) g:=by
 induction s with
 |mem _ _=>intro _;exact iR
 |eq _ _=>intro _;exact q0
 |neg _ e=>intro v;exact nC (e v)
 |conj _ _ l m=>intro v;exact aC (l v) (m v)
 | @ball i j ψ hne _ e=>
  intro v;dsimp only[a8]
  have d:∀x (c:x∈W),(λ k=>(uP v i ⟨x,c⟩ k).1)=uP (λ k=>(v k).1) i x:=λ x c=>funext λ k=>by
      by_cases q:k=i;· subst q;simp
      . simp[uN q]
  constructor
  . intro h x;by_cases r:¬(E x (v j).1/\¬a8 E (uP (λ k=>(v k).1) i x) ψ)
    . simpa[uN hne.symm] using r
    . exfalso;apply r;rintro⟨b,o⟩
      have c:=f (v j).1 (v j).2 x b
      exact h ⟨x,c⟩ ⟨by
       simpa[uN hne.symm] using b,
       λ p=>o (d x c▸(e _).1 p)⟩
  . rintro h ⟨x,c⟩ ⟨b,o⟩
    exact h x ⟨by
      simpa[uN hne.symm] using b,
      λ p=>o ((e _).2 (d x c▸p))⟩
private lemma pV{A:Type*}{E:A->A->Prop}(o:WellFounded E)(q:∀x y,(∀z,E z x↔E z y)->x=y)(p:Small.{0} A
  ):∃(M:Z) (f:A->Z),TS M/\fI f/\(∀z,z∈M↔∃a,f a=z)/\(∀a b,E a b↔f a∈f b)/\(∀a z,z∈f a->∃b,E b a/\f b=
  z)/\(∀(r:SF) (v:N->A),a8 E v r↔r.Eval M (λ k=>f (v k))):=by
 have l:∀a:A,Small.{0} {b:A//E b a}:=λ a=> @small_of_injective _ _ p sW Subtype.val_injective
 let f:A->Z:=o.fix λ a u=>zR λ i:Shrink.{0} {b:A//E b a}=>u ((@equivShrink _ (l a)).symm i).1 ((@
   equivShrink _ (l a)).symm i).2
 have d:∀a z,z∈f a↔∃b,E b a/\f b=z:=λ a z=>by
  conv_lhs=>rw[show f a=_ from o.fix_eq _ a]
  rw[mR];exact⟨λ⟨i,F⟩=>⟨_,((@equivShrink _ (l a)).symm i).2,F⟩,λ⟨b,P,B⟩=>⟨@equivShrink _ (l a) ⟨b,P⟩
   ,by rw[eZ];exact B⟩⟩
 have j:fI f:=λ a=>o.induction (C:=λ a=>∀b,f a=f b->a=b) a λ a u b B=>q a b λ z=>⟨λ s=>by
     have⟨w,H,J⟩:=(d b (f z)).1 (B▸(d a (f z)).2 ⟨z,s,rfl⟩);exact u z s w J.symm▸H,
    λ K=>by
     have⟨w,t,J⟩:=(d a (f z)).1 (B.symm▸(d b (f z)).2 ⟨z,K,rfl⟩);exact(u w t z J)▸t⟩
 have m:∀a b,E a b↔f a∈f b:=λ a b=>⟨λ h=>(d b _).2 ⟨a,h,rfl⟩,λ h=>by
   rcases (d b _).1 h with ⟨c,Q,R⟩;exact j R▸Q⟩
 let M:Z:=zR λ i:Shrink.{0} A=>f ((@equivShrink A p).symm i)
 have g:∀z,z∈M↔∃a,f a=z:=λ z=>by
  simp only[M,mR];exact⟨λ⟨i,F⟩=>⟨_,F⟩,λ⟨a,S⟩=>⟨@equivShrink A p a,by simp[S]⟩⟩
 let e:A≃{z//z∈M}:=eB (λ a=>⟨f a,(g _).2 ⟨a,rfl⟩⟩)
  ⟨λ a b h=>j (cA sW h),λ⟨z,L⟩=>by rcases (g z).1 L with ⟨a,rfl⟩;exact⟨a,rfl⟩⟩
 exact⟨M,f,λ x T y U=>by
   obtain⟨a,rfl⟩:=(g x).1 T;obtain⟨b,_,rfl⟩:=(d a y).1 U;exact(g _).2 ⟨b,rfl⟩,
  j,g,m,λ a z L=>(d a z).1 L,
  λ r v=>(jO e m r v).trans (iO M r _)⟩
private def f6(a b:SF):SetFormula:= .neg (.conj a (.neg b))
private def jQ(i:N)(a:SF):SetFormula:= .neg (.all i (.neg a))
private def ti:L0 N->SF->SF
 |[],φ=>φ
 |i::l,φ=>jQ i (ti l φ)
private lemma cc{M env a b}:(f6 a b).Eval M env↔(a.Eval M env->b.Eval M env):=by dsimp[f6,sV];tauto
private lemma dd{M env i a}:(jQ i a).Eval M env↔∃x∈M,a.Eval M (uP env i x):=by simp[jQ,sV]
private lemma bB{A:Type*}{E:A->A->Prop}{v a b}:a8 E v (f6 a b)↔(a8 E v a->a8 E v b):=by
 dsimp[f6,a8];tauto
private lemma cV{A:Type*}{E:A->A->Prop}{v i a}:a8 E v (jQ i a)↔∃x:A,a8 E (uP v i x) a:=by
 simp[jQ,a8]
private def mL{n:N}{P:(F0 n->Z)->Prop}(h:aq n P):SetFormula:=cH h.1
private lemma qn{n}{P:(F0 n->Z)->Prop}(h:aq n P):(mL h).IsDelta0:=(cS h.1).1
private lemma jP{n}{P:(F0 n->Z)->Prop}(h:aq n P){M:Z}(a:TS M){env:N->Z}(b:∀k<n,env k∈M):(mL h).Eval
  M env↔P (λ k=>env k.1):=(cS h.1).2 M a env b
private lemma ce:al=an Ordinal.omega0:=by
 ext z;rw[aa,ar]
 refine⟨λ⟨n,e⟩=>⟨n,nQ n,e.trans (bZ n)⟩,λ⟨b,a,e⟩=> ?_⟩;obtain⟨n,rfl⟩:=lO.1 a
 exact⟨n,e.trans (bZ n).symm⟩
private lemma hZ{M u v:Z}(b:u∈M)(c:v∈M):({u,v}:Z)∈dP M:=dJ.2 ⟨λ z d=>(mI.1 d).elim (λ e=>e▸b) λ h=>
  m1.1 h▸c, .neg (.conj (.neg (.eq 0 1)) (.neg (.eq 0 2))),[u,v],λ _ a=>by
  simp only[lK,lN,uU] at a
  rcases a with rfl|rfl<;>assumption,
 λ z _=>by
  change z∈({u,v}:Z)↔¬(¬z=u/\¬z=v);simp only[mI,m1,not_and,cN]
  exact⟨λ h f=>h.elim (λ e=>absurd e f) id,λ h=>(cE (z=u)).imp id h⟩⟩
private lemma j6{M u v:Z}(a:TS M)(c:u∈M)(d:v∈M):iT u v∈dP M:=dJ.2 ⟨λ z f=>(mI.1 f).elim (λ e=>e▸c) (
  a v d z), .neg (.conj (.neg (.eq 0 1)) (.neg (.mem 0 2))),[u,v],λ _ b=>by
  simp only[lK,lN,uU] at b
  rcases b with rfl|rfl<;>assumption,
 λ z _=>by
  change z∈iT u v↔¬(¬z=u/\¬z∈v);simp only[mI,not_and,cN]
  exact⟨λ h g=>h.elim (λ e=>absurd e g) id,λ h=>(cE (z=u)).imp id h⟩⟩
private lemma kv{a:Y}{x y:Z}(b:x∈cL a)(c:y∈cL a):I x y∈cL (oS (oS a)):=by
 have d:({x}:Z)∈cL (oS a):=by
  rw[aP];simpa using hZ b b
 have e:({x,y}:Z)∈cL (oS a):=by
  rw[aP];exact hZ b c
 rw[I,aP];exact hZ d e
private lemma oh:∀c:SF,cY c∈cL Ordinal.omega0:=by
 have b:=oM
 have pr:∀{x y},x∈cL o0->y∈cL o0->(I x y)∈cL Ordinal.omega0:=λ g h=>by
  have⟨l,m,o⟩:=(aD b).1 g;have⟨p,q,r⟩:=(aD b).1 h
  exact ay (b.succ_lt (b.succ_lt (qu m q))).le (kv (ay (xL _ _) o) (ay (xR _ _) r))
 have a:∀k:N,O k∈cL Ordinal.omega0:=λ k=>bZ k▸(aQ _ _).2 (nQ k);intro c;induction c with
 |mem i j=>exact pr (a 0) (pr (a i) (a j))
 |eq i j=>exact pr (a 1) (pr (a i) (a j))
 |neg _ d=>exact pr (a 2) d
 |conj _ _ e f=>exact pr (a 3) (pr e f)
 |all i _ d=>exact pr (a 4) (pr (a i) d)
private lemma gz{g:Y}(P:o0< g)(c:iL g)(Q:∀(w:SF),w.IsDelta0->∀(env:N->Z),(∀k,env k∈cL g)->∀a∈cL g,(∀
  x∈a,∃y∈cL g,w.Eval (cL g) (uP (uP env 0 x) 1 y))->∃b∈cL g,∀x∈a,∃y∈b,w.Eval (cL g) (uP (uP env 0 x)
  1 y)):KP (cL g):=by
 let M:=cL g;have F:TS M:=aH g;have A:(0:Y)< g:=l3 oP P;have ac:(∅:Z)∈M:=bu▸aU A
 have H:∀x∈M,∀y∈M,({x,y}:Z)∈M:=λ x R y hy=>by
  have⟨l,B,x1⟩:=(aD c).1 R;have⟨o,C,y2⟩:=(aD c).1 hy
  exact ay (c.succ_lt (qu B C)).le (aP (max l o)▸hZ (ay (xL _ _) x1) (ay (xR _ _) y2))
 have s:∀x∈M,zU x∈M:=λ x R=>by
  have⟨u,af,q⟩:=(aD c).1 R;have d:=aH u
  refine ay (c.succ_lt af).le (aP u▸dJ.2 ⟨λ z hz=>by
     have⟨t,v,J⟩:=mU.1 hz;exact d _ (d _ q _ v) _ J,
    jQ 2 (.conj (.mem 2 1) (.mem 0 2)),[x],
    λ _ S=>by simp at S;exact S▸q,
    λ z _=>by
     rw[mU,dd]
     exact⟨λ⟨t,v,J⟩=>⟨t,d _ q _ v,by
        dsimp[sV];simpa using v,
        by dsimp[sV];simpa using J⟩,
       λ⟨t,_,B,C⟩=>⟨t,by
        dsimp[sV] at B;simpa using B,
        by dsimp[sV] at C;simpa using C⟩⟩⟩)
 refine⟨dV.2 ⟨∅,ac⟩,F,H,s,⟨al,ce▸(aQ g _).2 P,aa.2 ⟨0,rfl⟩,λ x R=>by
     obtain⟨n,rfl⟩:=aa.1 R;exact aa.2 ⟨n+1,rfl⟩⟩,
  λ w hd env E a ha=> ?_,Q⟩
 have am:∀k:N,∃u < g,∀j <k,env j∈cL u:=λ k=>by
  induction k with
  |zero=>exact⟨0,A,λ _ h=>(nZ _ h).elim⟩
  |succ k ih=>
   have⟨l,B,hi⟩:=ih;have⟨o,C,L⟩:=(aD c).1 (E k)
   exact⟨max l o,qu B C,λ j hj=>(n8.1 hj).elim (λ h=>ay (xL _ _) (hi j h)) λ e=>e▸ay (xR _ _) L⟩
 let m:=a6 w;have⟨l,B,T⟩:=am (m+1);have⟨o,C,au⟩:=(aD c).1 ha;let u:=max l o;have d:=aH u
 have r:a∈cL u:=ay (xR _ _) au;let U:L0 Z:=((List.range m).map λ j=>env (j+1))++[a]
 exact ay (c.succ_lt (qu B C)).le (aP u▸dJ.2 ⟨λ z hz=>d _ r _ (mS.1 hz).1, .conj (.mem 0 (m+1)) w,U,
  λ p S=>by
     simp only[U,List.mem_append,u5,List.mem_range,List.mem_singleton] at S;obtain⟨j,hj,rfl⟩|rfl:=S
     . exact ay (xL _ _) (T _ (by omega))
     . exact r,
    λ z _=>by
     let f:N->Z:=λ i=>(z::U).getD i ∅
     have ea:f (m+1)=a:=by
       simp[f,U,List.getD_eq_getElem?_getD]
     have K:∀k <m,f k=uP env 0 z k:=λ k L=>by
       cases k with
       |zero=>simp[f]
       |succ j=>
        have V:j<m:=by omega
        have W:j<((List.range m).map λ i=>env (i+1)).length:=by simp[V]
        simp[f,U,List.getD_eq_getElem?_getD,List.getElem?_append_left W,V]
     change z∈a.sep _↔(z∈f (m+1)/\w.Eval (cL u) f);rw[mS,ea]
     refine aR λ X=>(bH w K).symm.trans (sT F d hd (λ k L=> ?_) (λ k L=> ?_))
     . cases k with
       |zero=>simpa[f] using F _ ha _ X
       |succ j=>rw[K (j+1) L,uN (by omega)];exact E _
     . cases k with
       |zero=>simpa[f] using d _ r _ X
       |succ j=>
        rw[K (j+1) L,uN (by omega)];exact ay (xL _ _) (T _ (by omega))⟩)
private lemma jl{F:Y}(X:KP (cL F))(q:N->Y)(aZ:o0<q 0)(a1:∀n,q n<F)(u:∀n,q n<q (n+1))(a2:∀n (f:SF) (i
  :N) (env:N->Z),(∀k<a6 f,k≠i->env k∈cL (q n))->(∃y∈cL F,f.Eval (cL F) (uP env i y))->∃y∈cL (q (n+1)
  ),f.Eval (cL F) (uP env i y)):let o:=⨆n:N,q n
   iL o/\o0< o/\KP (cL o):=by
 intro o
 have J:∀{a b},a<=b->q a<=q b:=λ{a b} h=>by
   induction h with
   |refl=>exact le_rfl
   | @step c _ K=>exact e3 K (u c).le
 have S:∀n,q n<= o:=eI q;have p:o0< o:=l1 aZ (S 0);have v:iL o:=bw
   (ne_of_gt (l3 oP p)) λ ξ ac af=>by
    have⟨n,hn⟩:=lI.1 (af▸lT ξ);exact nG (af▸S (n+1)) (l2 (sO hn) (u n))
 have L:∀{z},z∈cL o↔∃n,z∈cL (q n):=λ{z}=>(aD v).trans
    ⟨λ⟨ξ,ac,hz⟩=>by
      have⟨n,hn⟩:=lI.1 ac;exact⟨n,ay hn.le hz⟩,
     λ⟨n,hz⟩=>⟨q n,l1 (u n) (S (n+1)),hz⟩⟩
 have g:cL o⊆cL F:=ay (iU λ n=>(a1 n).le)
 have bd:∀(m i:N) (env:N->Z),(∀k <m,k≠i->env k∈cL o)->∃n,∀k <m,k≠i->env k∈cL (q n):=λ m i env=>by
   induction m with
   |zero=>intro _;exact⟨0,λ _ h=>(nZ _ h).elim⟩
   |succ m K=>
    intro he;have⟨s,r⟩:=K (λ k t=>he k (n3 t.le))
    by_cases hs:m≠i
    . have⟨bk,h2⟩:=L.1 (he m (n4 m) hs)
      exact⟨max s bk,λ k t sk=>(n8.1 t).elim (λ h=>ay (J (Nat.le_max_left _ _)) (r k h sk)) λ e=>e▸
       ay (J (Nat.le_max_right _ _)) h2⟩
    . exact⟨s,λ k t sk=>(n8.1 t).elim (λ h=>r k h sk) λ e=>absurd (e▸sk) hs⟩
 have M:∀(f:SF) (env:N->Z),(∀k <a6 f,env k∈cL o)->(f.Eval (cL o) env↔f.Eval (cL F) env):=λ f=>by
   induction f with
   |mem _ _=>intro _ _;exact iR
   |eq _ _=>intro _ _;exact iR
   |neg f K=>intro env he;exact nC (K env he)
   |conj f ψ bt bv=>
    intro env he;dsimp[a6] at he
    exact aC (bt env λ k t=>he k (by omega)) (bv env λ k t=>he k (by omega))
   |all i f K=>
    intro env he;dsimp[a6] at he
    have am:∀{y},y∈cL o->∀k <a6 f,uP env i y k∈cL o:=λ C k t=>by
      by_cases e:k=i;· subst e;simpa using C
      . rw[uN e];exact he k (by omega)
    refine⟨λ H y C=>bC λ hn=> ?_,λ H y C=>(K _ (am C)).2 (H y (g C))⟩
    obtain⟨n,bz⟩:=bd (a6 f) i env (λ k t _=>he k (by omega))
    have⟨y',bI,au⟩:=a2 n (.neg f) i env bz ⟨y,C,hn⟩;have P:y'∈cL o:=L.2 ⟨n+1,bI⟩
    exact au ((K _ (am P)).1 (H y' P))
 refine⟨v,p,gz p v λ f hd env w a ha az=> ?_⟩;let m:=max (a6 f) 2
 let ψ:SetFormula:= .all 0 (f6 (.mem 0 (m+1)) (jQ 1 (.conj (.mem 1 m) f)));let d:=uP env (m+1) a
 have Q:=aH o
 rcases X.2.2.2.2.2.2 f hd d (λ k=>by
    by_cases e:k=m+1;· subst e;simpa[d] using g ha
    . simp[d,e,g (w k)]) a (g ha)
   (λ x j=>by
    have⟨y,C,l⟩:=az x j
    refine⟨y,g C,(bH f λ k t=> ?_).2 ((M f _ λ k _=>by
       by_cases r:k=1;· subst r;simpa using C
       . by_cases A:k=0;· subst A;simpa using Q _ ha _ j
         . simp[r,A,w k]).1 l)⟩
    by_cases r:k=1;· subst r;simp
    . by_cases A:k=0;· subst A;simp
      . simp[d,r,A,uN (show k≠m+1 by omega)])
   with ⟨b,R,E⟩
 have T:(jQ m ψ).Eval (cL F) d:=dd.2 ⟨b,R,λ x _=>cc.2 λ j=>by
    have hxa':x∈a:=by
      dsimp[sV] at j;simpa[d,uN (by omega:m+1≠0),uN (by omega:m+1≠m)] using j
    have⟨y,B,l⟩:=E x hxa';have s:m≠1:=by omega
    have U:m≠0:=by omega
    refine dd.2 ⟨y,X.2.1 b R y B,by
      dsimp[sV];simpa[uN s,uN U] using B,
      (bH f λ k t=> ?_).2 l⟩
    by_cases r:k=1;· subst r;simp
    . by_cases A:k=0;· subst A;simp
      . simp[r,A,uN (show k≠m by omega)]⟩
 rcases dd.1 ((M (jQ m ψ) d λ k _=>by
    by_cases e:k=m+1;· subst e;simpa[d] using ha
    . simp[d,e,w k]).2 T) with ⟨b',V,W⟩
 refine⟨b',V,λ x j=> ?_⟩
 rcases dd.1 (cc.1 (W x (Q _ ha _ j)) (by
    dsimp[sV];simpa[d,uN (by omega:m+1≠0),uN (by omega:m+1≠m)] using j)) with ⟨y,_,B,l⟩
 have s:m≠1:=by omega
 have U:m≠0:=by omega
 refine⟨y,by
   dsimp[sV] at B;simpa[uN s,uN U] using B,
   (bH f λ k t=> ?_).1 l⟩
 by_cases r:k=1;· subst r;simp
 . by_cases A:k=0;· subst A;simp
   . simp[d,r,A,uN (show k≠m by omega),uN (show k≠m+1 by omega)]
private lemma kx:∃α:Y,RI α:=by
 let c:Y:=(aL 1).ord;have bk:c.card=aL 1:=cD _;have af:a0<aL 1:=aA
 have m:∀{d:Y},d<c->d.card<=Cardinal.aleph0:=λ r=>lA.1 (cO.1 r)
 have B:∀{d:Y},d.card<=a0->d<c:=λ hc=>lG λ cl=>nG (cC cl) (bk▸l2 hc af)
 have o:o0<c:=B (by rw[Ordinal.card_omega0]);have l:iL c:=bw
  (ne_of_gt (l3 oP o)) λ J L e=>nG e.le (B (lA.1 (by
    rw[sA,Ordinal.card_add_one]
    exact Cardinal.add_lt_of_lt af.le (l2 (m L) af) (l3 Cardinal.natCast_lt_aleph0 af))))
 have R:∀{I_:Type 1} (_:CT I_) (f:I_->Y),(∀i,f i<c)->⨆i,f i<c:=λ{I_} hI f hf=>by
  have bI:∀(d:Y),Cardinal.mk {J:Y//J<d}=Cardinal.lift.{1,0} d.card:=Cardinal.mk_Iio_ordinal
  have bn:∀{d:Y},d.card<=a0->({z:Z|z∈an d}).Countable:=λ{d} hc=>by
   have e:{J:Y//J<d}≃{z//z∈an d}:=eB (λ J=>⟨an J.1,aj.2 J.2⟩)
     ⟨λ _ _ h=>sX (bl (sJ h)),λ⟨z,hz⟩=>let⟨J,L,ez⟩:=(ar _ z).1 hz;⟨⟨J,L⟩,sX ez.symm⟩⟩
   exact sK.1 (kA.1 (by
    change Cardinal.mk {z//z∈an d}<=_;rw[<-Cardinal.mk_congr e,bI d,<-Cardinal.lift_aleph0.{1,0}]
    exact Cardinal.lift_le.2 hc))
  let b:=⨆i,f i
  have bv:({z:Z|z∈an b}).Countable:=(@Set.countable_iUnion _ _ (λ i=>{z|z∈an (f i)}) hI
    λ i=>bn (m (hf i))).mono λ z hz=>by
     obtain⟨J,L,rfl⟩:=(ar b z).1 hz;have⟨i,hi⟩:=lI.1 L;exact sU.2 ⟨i,aj.2 hi⟩
  have e:{J:Y//J<b}≃{z//z∈an b}:=eB (λ J=>⟨an J.1,aj.2 J.2⟩)
    ⟨λ _ _ h=>sX (bl (sJ h)),λ⟨z,hz⟩=>let⟨J,L,ez⟩:=(ar _ z).1 hz;⟨⟨J,L⟩,sX ez.symm⟩⟩
  exact B (Cardinal.lift_le.{1,0}.1 (by
   rw[<-bI b,Cardinal.lift_aleph0.{1,0},Cardinal.mk_congr e];exact kA.2 (sK.2 bv)))
 have q:∀{d},d<c->oS d<c:=λ r=>l.succ_lt r
 have bz:∀{d},d<c->CT {z//z∈cL d}:=λ{d} r=>sK.1 (ds (m (q r))
   (aU (lT d)))
 have aW:KP (cL c):=gz o l λ v _ env _ a ha bM=>by
   have⟨d,r,bO⟩:=(aD l).1 ha;have cu:CT {z//z∈a}:=sK.1 (ds (m r) bO);have ex:∀x:{z//z∈a},∃d<c,∃y∈cL
    d,v.Eval (cL c) (uP (uP env 0 x.1) 1 y):=λ x=>let⟨y,hy,hs⟩:=bM x.1 x.2
     let⟨d,r,T⟩:=(aD l).1 hy
     ⟨d,r,y,T,hs⟩
   let g (x:{z//z∈a}):Y:=cH (ex x)
   refine⟨cL (⨆x,g x),aU (R cu g λ x=>(cS (ex x)).1),λ x bW=>by
     have⟨y,hy,hs⟩:=(cS (ex ⟨x,bW⟩)).2;exact⟨y,ay (eI g ⟨x,bW⟩) hy,hs⟩⟩
 have cz:CT SetFormula:= @iC SF {z//z∈cL (oS o0)}
   (bz (q o)) (λ v=>⟨cY v,ay (eS _) (oh v)⟩)
   λ _ _ e=>eU (sJ e)
 have C:∀b,0<b->b<c->∃ag<c,b<ag/\∀(v:SF) (i:N) (env:N->Z),(∀k<a6 v,k≠i->env k∈cL b)->(∃y∈cL c,v.Eval
  (cL c) (uP env i y))->∃y∈cL ag,v.Eval (cL c) (uP env i y):=λ b b1 S=>by
   let D_:={z//z∈cL b};have d0:D_:=⟨∅,bu▸aU b1⟩;have cB:CT D_:=bz S
   have cP:CT (SF×N):= @instCountableProd _ _ cz iI;have cF:∀n:N,CT (F0 n->D_):=λ n=>Nat.recOn n (@
     qa _ ⟨λ _ _=>funext e0⟩) λ _ ih=> @iC _ (D_×_) (@instCountableProd _ _ cB ih)
      (λ f=>(f 0,Fin.tail f))
      λ _ _ e=>funext (fC (pJ e).1 (congrFun (pJ e).2))
   have b2:CT (Σp:SF×N,F0 (a6 p.1)->D_):= @instCountableSigma _ _ cP λ p=>cF _
   let U:=Σp:SF×N,F0 (a6 p.1)->D_
   let au {v:SF} (t:F0 (a6 v)->D_) (k:N):Z:= @dite _ (k<a6 v) (pD _) (λ h=>(t ⟨k,h⟩).1) (λ _=>∅)
   let P (u:U):Prop:=∃y∈cL c,u.1.1.Eval (cL c) (uP (au u.2) u.1.2 y);have ax:∀u:U,P u->∃d<c,∃y∈cL d,
     u.1.1.Eval (cL c) (uP (au u.2) u.1.2 y):=λ _ ⟨y,hy,hs⟩=>let⟨d,r,T⟩:=(aD l).1 hy
     ⟨d,r,y,T,hs⟩
   let g (u:U):Y:= @dite _ (P u) (pD _) (λ hp=>cH (ax u hp)) (λ _=>0)
   have hg:∀u,g u<c:=λ u=>by
    dsimp only[g];split_ifs with hp
    . exact(cS (ax u hp)).1
    . exact l3 oP o
   let ag:=max (oS b) (⨆u:U,g u)
   refine⟨ag,qu (q S) (R b2 g hg),l1 (lT b) (xL _ _),λ v i env he ⟨y,hy,hsat⟩=> ?_⟩
   let t:F0 (a6 v)->D_:=λ k=> @dite _ (k.1=i) (pD _)
     (λ _=>d0) (λ h=>⟨env k.1,he k.1 k.2 h⟩)
   let u:U:=⟨(v,i),t⟩
   have ca:∀(z:Z) k,k<a6 v->uP (au t) i z k=uP env i z k:=λ z k hk=>by
    by_cases e:k=i;· subst e;simp
    . simp[uN e,au,d1 hk,t,d2 e]
   have a2:P u:=⟨y,hy,(bH v (ca y)).2 hsat⟩;have c4:g u=cH (ax u a2):=d1 a2
   have⟨y',c5,c6⟩:=(cS (ax u a2)).2;exact⟨y',ay (e3 (c4▸eI g u) (xR _ _)) c5,(bH v (ca y')).1 c6⟩
 let E (b:Y):Y:= @dite _ (0<b/\b<c) (pD _)
   (λ h=>cH (C b h.1 h.2)) (λ _=>0)
 have j:∀{b},0<b->b<c->E b<c/\b<E b/\∀(v:SF) (i:N) (env:N->Z),(∀k<a6 v,k≠i->env k∈cL b)->(∃y∈cL c,
   v.Eval (cL c) (uP env i y))->∃y∈cL (E b),v.Eval (cL c) (uP env i y):=λ{b} h0 S=>by
   have e:E b=cH (C b h0 S):=d1 ⟨h0,S⟩;simpa only[<-e] using cS (C b h0 S)
 have w:∀H <c,∃γ <c,H<γ/\CA γ:=λ H M=>by
  let d0:=max (oS H) (oS o0);let b:N->Y:=λ n=>E^[n] d0;have V:∀n,b (n+1)=E (b n):=λ n=>iF E n d0
  have hd:∀n,0<b n/\b n<c:=λ n=>by
   induction n with
   |zero=>exact⟨l1 oP (e3 (eS _) (xR _ _)),qu (q M) (q o)⟩
   |succ n ih=>
    have s:=j ih.1 ih.2;rw[V n];exact⟨l3 ih.1 s.2.1,s.1⟩
  have cb:=jl aW b
   (l1 (lT _) (xR _ _)) (λ n=>(hd n).2)
   (λ n=>V n▸(j (hd n).1 (hd n).2).2.1)
   (λ n=>V n▸(j (hd n).1 (hd n).2).2.2)
  have W:⨆n,b n<c:=l2
   (iU λ n=>eI (λ x:ULift.{1} N=>b x.down) ⟨n⟩)
   (R iI (λ x:ULift.{1} N=>b x.down) λ x=>(hd x.down).2)
  exact⟨⨆n,b n,W,l1 (l1 (lT H) (xL _ _)) (eI b 0),cb.2.1,m W,cb.2.2⟩
 let Q (H:Y):Y:= @dite _ (H<c) (pD _)
   (λ h=>cH (w H h)) (λ _=>0)
 have F:∀{H},H<c->Q H<c/\H<Q H/\CA (Q H):=λ{H} M=>by
   have e:Q H=cH (w H M):=d1 M;simpa only[<-e] using cS (w H M)
 let X (b:Y):Y:=E (Q b);let cd:=oS o0;let A:N->Y:=λ n=>X^[n] cd
 have az:∀n,A (n+1)=E (Q (A n)):=λ n=>iF X n cd
 have ha:∀n,0<A n/\A n<c:=λ n=>by
  induction n with
  |zero=>exact⟨l3 oP (lT _),q o⟩
  |succ n ih=>
   have K:=F ih.2;have sn:=j (l3 ih.1 K.2.1) K.1;rw[az n];exact⟨l3 (l3 ih.1 K.2.1) sn.2.1,sn.1⟩
 have cf:=jl aW A (lT _) (λ n=>(ha n).2)
  (λ n=>by
   rw[az n];have K:=F (ha n).2;exact l3 K.2.1 (j (l3 (ha n).1 K.2.1) K.1).2.1)
  (λ n v i env he c7=>by
   rw[az n];have K:=F (ha n).2
   exact(j (l3 (ha n).1 K.2.1) K.1).2.2 v i env (λ k hk c8=>ay K.2.1.le (he k hk c8)) c7)
 have a3:⨆n,A n<c:=l2
  (iU λ n=>eI (λ x:ULift.{1} N=>A x.down) ⟨n⟩)
  (R iI (λ x:ULift.{1} N=>A x.down) λ x=>(ha x.down).2)
 refine⟨⨆n,A n,⟨cf.2.1,m a3,cf.2.2⟩,λ H M=> ?_⟩;have⟨n,hn⟩:=lI.1 M;have K:=F (ha n).2
 have sn:=j (l3 (ha n).1 K.2.1) K.1;exact⟨Q (A n),l3 hn K.2.1,l1 (az n▸sn.2.1) (eI A (n+1)),K.2.2⟩
private def gV(a x f:Z):Prop:=av f a/\(∀k∈a,∀q∈f,∀u∈q,∀y∈u,q=I k y->y∈x)/\(∀y∈x,∃k∈a,I k y∈f)
private def nv:=dI 3 (G (D ![2,0] cM) (G (dA 0 (dy 2 3 (dM 4 1))) (dA 1 (dX 0 (D ![4,3,2] aJ)))))
private lemma k0{x f:Z}:gV al x f↔av f al/\(∀k∈al,aF f k∈x)/\(∀y∈x,∃k∈al,aF f k=y):=aR λ b=>aC (f2
  λ _ a=>ad b a) (f2 λ _ _=>xC λ _=>aR λ a=>(aX b a).symm)
private lemma j7{m X b:Z}(h:KP m)(s:b∈m)(i:b⊆X)(E:bK m X):bK m b:=by
 by_cases B:b=∅;· exact oI B
 have⟨a,c⟩:=dV.1 B;obtain rfl|⟨f,hfN,hfd,_,hfs⟩:=E
 . exact(nE _ (i c)).elim
 . have F:=dI 5 (qG 1 (G (dE 5 0) (dy 2 5
     (dZ (G (dM 7 3) (dE 6 7)) ((dM 7 3).neg.conj (dE 6 4))))))
   let l (k:Z):Z:= @ite _ (aF f k∈b) (pD _) (aF f k) a
   have j:∀k,l k∈b:=λ k=>by
    dsimp[l];by_cases d:aF f k∈b;rwa[i1 d];rw[i2 d];exact c
   rcases cv h F ![f,b,a] (fC hfN (fC s (fC (h.2.1 _ s _ c) e0))) (a7 h) (λ k=>(I k (l k))) (λ k e q
    _=>by
     rw[aN];constructor
     . rintro rfl;refine⟨_,_,rfl,rfl,(ad hfd e).2 ?_⟩
       dsimp[l];by_cases d:aF f k∈b
       . rw[i1 d];exact oI ⟨d,rfl⟩
       . rw[i2 d];exact oR ⟨d,rfl⟩
     . rintro⟨t,y,H,o,r⟩;have ek':k=t:=(o:t=k).symm;subst t;refine(H:_=I k y).trans (cA _ ?_);have
       hv':∀p∈f,∀u∈p,∀z∈u,p=I k z->(z∈b/\y=z\/z∉b/\y=a):=r;clear r;rename' hv'=>r
       obtain⟨d,v⟩|⟨d,v⟩:=(ad hfd e).1 r
       . change y= @dite _ (aF f k∈b) (pD _) (λ _=>aF f k) (λ _=>a)
         rw[v,d1 (show aF f k∈b from d)]
       . change y= @dite _ (aF f k∈b) (pD _) (λ _=>aF f k) (λ _=>a)
         rw[v,d2 (show aF f k∉b from d)])
    (λ k e=>ba h (h.2.1 _ (a7 h) _ e) (h.2.1 _ s _ (j k)))
    with ⟨g,w,x⟩
   have A:g=a9 al l:=by ext q;simp only[bo,x]
   exact oR ⟨_,A▸w,ab _ _,λ k e=>by
    rw[ah _ e];exact j k,
    λ y C=>by
     have⟨k,e,o⟩:=hfs y (i C);exact⟨k,e,by rw[ah _ e];dsimp[l];rw[i1 (o▸C),o]⟩⟩
private lemma f3{c X:Z}(h:KP c)(J:bK c X){r}{P:(F0 (r+2)->Z)->Prop}(K:aq (r+2) P)(p:F0 r->Z)(L:∀i,p
  i∈c)(d:Z->Z)(e:∀x∈X,∀y∈c,y=d x↔P (fN x (fN y p)))(b:∀x∈X,d x∈c){E}(s:∀y,y∈E↔∃x∈X,d x=y):bK c E:=by
 obtain rfl|⟨f,hfN,hfd,hfX,hfs⟩:=J
 . exact oI (zE λ y=>⟨λ j=>by
    have⟨x,t,_⟩:=(s y).1 j;exact(nE _ t).elim,
    λ j=>(nE _ j).elim⟩)
 . have M:aq (r+3) (λ v=>∃l∈v 1,∃k∈l,∃m∈v 1,∃y∈m,v 1=I k y/\k=v 0/\∀q∈v 2,∀u∈q,∀x∈u,q=I k x->P (fN x
   (fN y λ i=>v i.succ.succ.succ))):=
    let F:F0 (r+5):=kS (fL (r+3));
    let mp:F0 (r+2)->F0 (r+6):=fC (fL (r+5))
     (fC (kS (fL (r+4))) λ i=>i.succ.succ.succ.castSucc.castSucc.castSucc)
    bh 1 (G (dE F 0) (aB 2 F ((K.comp mp).congr λ _=>iE (cA P (funext (fC rfl (fC rfl λ _=>rfl))))))
     )
   rcases cv h M (fN f p) (fC hfN L) (a7 h) (λ k=>k.pair (d (aF f k))) (λ k a q Q=>by
     rw[aN];constructor
     . rintro rfl;exact⟨_,_,rfl,rfl,(ad hfd a).2 ((e _ (hfX k a) _ (b _ (hfX k a))).1 rfl)⟩
     . rintro⟨R,y,o,w,H⟩
       have hke':R=k:=w;rw[hke'] at o H;have hqe':q=I k y:=o;rw[hqe'];have z:=(bF h (hqe'▸Q)).2
       exact(cA _ ((e _ (hfX k a) y z).2 ((ad hfd a).1 H))))
    (λ k a=>ba h (h.2.1 _ (a7 h) _ a) (b _ (hfX k a)))
    with ⟨g,A,B⟩
   have C:g=a9 al (λ k=>d (aF f k)):=by
    ext q;simp only[bo,B]
   exact oR ⟨_,C▸A,ab _ _,λ k a=>by
    rw[ah _ a];exact(s _).2 ⟨_,hfX k a,rfl⟩,
    λ y j=>by
     obtain⟨x,t,rfl⟩:=(s y).1 j;obtain⟨k,a,rfl⟩:=hfs x t;exact⟨k,a,ah _ a⟩⟩
private lemma e7{d:Z}(h:KP d):bK d al:=by
 obtain⟨g,e,b⟩:=cv h (D ![1,0,0] bx) ![] (e0) (a7 h) (λ k=>(I k k)) (λ _ _ _ _=>iR) (λ k a=>ba h (
  h.2.1 _ (a7 h) _ a) (h.2.1 _ (a7 h) _ a));have c:g=a9 al id:=by ext q;simp only[bo,b];rfl
 exact oR ⟨_,c▸e,ab _ _,λ k a=>by
  rw[ah _ a];exact a,
  λ k a=>⟨k,a,ah _ a⟩⟩
private lemma jK{t A B:Z}(h:KP t)(u:bK t A)(w:bK t B):bK t (cm A B):=by
 obtain rfl|⟨fA_,hfAN,hdA,hAX,hAs⟩:=u
 . exact oI (zE λ q=>⟨λ c=>by
   have⟨x,z,_⟩:=aM.1 c;exact(nE _ z).elim,
   λ c=>(nE _ c).elim⟩)
 obtain rfl|⟨fB,hfBN,hdB,hBX,hBs⟩:=w
 . exact oI (zE λ q=>⟨λ c=>by
   have⟨_,_,y,C,_⟩:=aM.1 c;exact(nE _ C).elim,
   λ c=>(nE _ c).elim⟩)
 have L:aq 5 (λ v=>∀H∈v 2,∀M∈H,∀p∈M,H=I (v 0) p->∀j∈p,∀a∈j,∀l∈p,∀b∈l,p=I a b->∀d∈v 3,∀m∈d,∀x∈m,d=I a
   x->∀f∈v 4,∀o∈f,∀y∈o,f=I b y->v 1=I x y):=aB 2 0 (dk 5 (aB 3 6 (aB 4 7 (D ![1,8,9] bx))))
 have E:av eN al:=ab _ _;let J (k:Z):Z:=(aF fA_ (O (br (aT k)).1)).pair (aF fB (O (br (aT k)).2))
 exact f3 h (e7 h) L ![eN,fA_,fB] (fC (gK h) (fC hfAN (fC hfBN e0))) J (λ k K _ _=>by
   have F:=aa.2 ⟨(br (aT k)).1,rfl⟩;have P:=aa.2 ⟨(br (aT k)).2,rfl⟩
   have Q:aF eN k=(O (br (aT k)).1).pair (O (br (aT k)).2):=ah _ K;refine iY ((ad E K).trans ?_)
   rw[Q];refine b3.trans ((ad hdA F).trans ((ad hdB P).trans iR)))
  (λ _ _=>ba h (bF h (h.2.1 _ hfAN _ (a5 hdA (aa.2 ⟨_,rfl⟩)))).2 (bF h (h.2.1 _ hfBN _ (a5 hdB (aa.2
   ⟨_,rfl⟩)))).2)
  λ q=>⟨λ c=>by
    obtain⟨x,z,y,C,rfl⟩:=aM.1 c;obtain⟨a,g,rfl⟩:=hAs x z;obtain⟨b,i,rfl⟩:=hBs y C
    obtain⟨r,rfl⟩:=aa.1 g;obtain⟨s,rfl⟩:=aa.1 i;have⟨n,R⟩:=fl (r,s)
    exact⟨O n,aa.2 ⟨n,rfl⟩,by dsimp[J];rw[ae,R]⟩,
   λ⟨_,_,e⟩=>e▸aM.2 ⟨_,hAX _ (aa.2 ⟨_,rfl⟩),_,hBX _ (aa.2 ⟨_,rfl⟩),rfl⟩⟩
private lemma j8{K:Y}(h:KP (cL K)){X:Z}(hX:X∈cL K)(bv:bK (cL K) X)(ac:∀y∈X,bK (cL K) y):bK (cL K) (
  zU X):=by
 let N_:=cL K;have af:=f5 h
 by_cases ag:zU X=∅;· exact oI ag
 have⟨r,o⟩:=dV.1 ag;have E:r∈N_:=h.2.1 _ (c9 h hX) _ o;obtain rfl|⟨fX_,hfXN,hdX,hXX,hXs⟩:=bv
 . have⟨y,b,_⟩:=mU.1 o;exact(nE _ b).elim
 let dC:=dI 3 (dZ (D ![0] bJ) (D ![2,0,1] nv))
 rcases k8 h dC ![al] (fC (a7 h) e0) hX (λ _ _ _ _=>iR) (λ y b=>by
    obtain rfl|⟨g,hgN,F,hg1,hg2⟩:=ac y b
    . exact⟨∅,bL h,oI rfl⟩
    . exact⟨g,hgN,oR (k0.2 ⟨F,hg1,hg2⟩)⟩) with ⟨B,bI,hB⟩
 have⟨f,am,au⟩:=(aD af).1 bI;have ax:cL f∈N_:=aU am;have az:nU f∈N_:=(ta h f ((aQ K f).2 am)).2
 have a:∀y∈X,y≠∅->∃g∈cL f,gV al y g/\∀l∈cL f,gV al y l->(I l g)∉nU f:=λ y b d=>by
  obtain⟨aW,H,he|hs⟩:=hB y b
  . exact(d he).elim
  . obtain⟨g,hg,aZ⟩:=rz (qX f).2 (P:=λ g=>gV al y g.1) (x₀:=⟨aW,aH f _ au _ H⟩) hs
    exact⟨g.1,g.2,hg,λ l L M=>aZ ⟨l,L⟩ M⟩
 have t:∀y∈X,∀i∈cL f,∀j∈cL f,gV al y i->(∀l∈cL f,gV al y l->(I l i)∉nU f)->gV al y j->(∀l∈cL f,gV al
  y l->(I l j)∉nU f)->i=j:=λ y _ i h1 j h2 bV bW s2 m2=>bC λ d=>((qX f).1.total (x:=⟨i,h1⟩) (y:=⟨j,
  h2⟩)
    (λ e=>d (sJ e))).elim (m2 i h1 bV) (bW j h2 s2)
 let m (k:Z):Z:=
  let p:=br (aT k);let y:=aF fX_ (O p.1);
  @dite _ (y∈X/\y≠∅) (pD _) (λ b=>aF (cH (a y b.1 b.2)) (O p.2)) λ _=>r
 have hP:aq 8 (λ v=>∀qc∈v 2,∀uc∈qc,∀pr∈uc,qc=I (v 0) pr->∀a1∈pr,∀u∈a1,∀a2∈pr,∀A∈a2,pr=I u A->∀a3∈v 3
  ,∀ux∈a3,∀y∈ux,a3=I u y->(y=∅/\v 1=v 7)\/(y≠∅/\∃g∈v 5,gV (v 4) y g/\(∀l∈v 5,gV (v 4) y l->(I l g)∉v
  6)/\(I A (v 1))∈g)):=aB 2 0 (dk 8 (aB 3 9
    (dZ (G (D ![11] bJ) (dE 1 7)) ((D ![11] bJ).neg.conj (ap 5 (G (D ![4,11,12] nv) (G (aw 5 ((D ![4
     ,11,13] nv).imp (D ![13,12,6] aJ).neg)) (D ![10,1,12] aJ))))))))
 have b1:av eN al:=ab _ _
 have s:∀k∈al,m k∈zU X:=λ k _=>by
  dsimp only[m]
  by_cases b:aF fX_ (O (br (aT k)).1)∈X/\aF fX_ (O (br (aT k)).1)≠∅
  . rw[d1 b]
    exact mU.2 ⟨_,b.1,(k0.1 (cS (a _ b.1 b.2)).2.1).2.1 _ (aa.2 ⟨_,rfl⟩)⟩
  . rw[d2 b];exact o
 exact f3 h (e7 h) hP ![eN,fX_,al,cL f,nU f,r] (fC (gK h) (fC hfXN (fC (a7 h) (fC ax (fC az (fC E e0
  )))))) m (λ k W w _=>by
    have bd:=aa.2 ⟨(br (aT k)).1,rfl⟩;have c2:=aa.2 ⟨(br (aT k)).2,rfl⟩
    have hc:aF eN k=(O (br (aT k)).1).pair (O (br (aT k)).2):=ah _ W
    trans (let y:=aF fX_ (O (br (aT k)).1)
         (y=∅/\w=r)\/(y≠∅/\∃g∈cL f,gV al y g/\(∀l∈cL f,gV al y l->(I l g)∉nU f)/\(O (br (aT k)).2
          ).pair w∈g))
    swap
    . refine iY ((ad b1 W).trans ?_)
      rw[hc];exact b3.trans (ad hdX bd)
    have Q:=hXX _ bd;dsimp only[m]
    by_cases q:aF fX_ (O (br (aT k)).1)=∅
    . rw[d2 λ h'=>h'.2 q]
      exact⟨λ e=>oI ⟨q,e⟩,λ h'=>(h'.resolve_right λ c=>c.1 q).2⟩
    . rw[d1 ⟨Q,q⟩]
      have R:=cS (a _ Q q);have F:=(k0.1 R.2.1).1;refine⟨λ e=>e▸oR ⟨q,_,R.1,R.2.1,R.2.2,a5 F c2⟩,?_⟩
      rintro(⟨e,_⟩|⟨_,g,hg,hs,hm,hp⟩);· exact(q e).elim
      cases t _ Q g hg _ R.1 hs hm R.2.1 R.2.2;exact((aX F c2).2 hp).symm)
  (λ k W=>h.2.1 _ (c9 h hX) _ (s k W))
  λ z=>⟨λ hz=>by
      have⟨y,b,bk⟩:=mU.1 hz;have d:y≠∅:=dV.2 ⟨z,bk⟩;have⟨u,S,C⟩:=hXs y b;obtain⟨bn,rfl⟩:=aa.1 S
      have⟨A,T,U⟩:=(k0.1 (cS (a y b d)).2.1).2.2 z bk;obtain⟨J,rfl⟩:=aa.1 T;have⟨n,hn⟩:=fl (bn,J)
      refine⟨O n,aa.2 ⟨n,rfl⟩,?_⟩
      have cb:aF fX_ (O (br n).1)∈X/\aF fX_ (O (br n).1)≠∅:=by
       rw[hn];dsimp;rw[C];exact⟨b,d⟩
      have V:aF fX_ (O (br (aT (O n))).1)=y:=by
       rw[ae,hn];exact C
      have cd:(br (aT (O n))).2=J:=by rw[ae,hn]
      dsimp only[m];rw[d1 (V.symm▸⟨b,d⟩)];generalize_proofs pf
      have ec:cH pf=cH (a y b d):=t y b _ (cS pf).1 _ (cS (a y b d)).1
        (V▸(cS pf).2.1)
        (λ l L M=>(cS pf).2.2 l L (V.symm▸M))
        (cS (a y b d)).2.1 (cS (a y b d)).2.2
      rw[ec,cd,U],
    λ⟨k,W,e⟩=>e▸s k W⟩
private lemma ja{j x A:Z}(h:KP j)(l:x∈j)(t:bK j A):bK j (iT x A):=by
 obtain rfl|⟨f,hfN,hfd,hfA,hfs⟩:=t
 . exact f3 h (e7 h) (dE 1 2) ![x] (fC l e0) (λ _=>x) (λ _ _ _ _=>iR) (λ _ _=>l) λ y=>⟨λ m=>⟨∅,aa.2
   ⟨0,rfl⟩,(m1.1 m).symm⟩,λ⟨_,_,e⟩=>m1.2 e.symm⟩
 . have u:=dI 4 (dZ (G (D ![0] bJ) (dE 1 2)) (dX 0 (G (D ![0,4] ck) (D ![4,1,3] aJ))))
   let a (k:Z):Z:= @ite _ (k=∅) (pD _) x (aF f (O (aT k-1)))
   have c:∀k∈al,a k∈iT x A:=λ k _=>by
    dsimp[a];by_cases d:k=∅
    . rw[i1 d];exact mI.2 (oI rfl)
    . rw[i2 d];exact mI.2 (oR (hfA _ (aa.2 ⟨_,rfl⟩)))
   exact f3 h (e7 h) u ![x,f] (fC l (fC hfN e0)) a (λ k g y _=>by
     obtain⟨_|n,rfl⟩:=aa.1 g
     . have o:a (O 0)=x:=i1 rfl;rw[o]
       exact⟨λ e=>oI ⟨rfl,e⟩,λ v=>(v.resolve_right λ⟨_,w,_⟩=>nE _ w).2⟩
     . have i:O (n+1)≠∅:=λ e=>by
         have:=ao (show O (n+1)=O 0 from e);omega
       dsimp[a];rw[i2 i,ae,Nat.add_sub_cancel];have r:=aa.2 ⟨n,rfl⟩
       refine⟨λ e=>e▸oR ⟨O n,mI.2 (oI rfl),rfl,a5 hfd r⟩,?_⟩
       rintro(⟨e,_⟩|⟨b,_,s,z⟩);· exact(i e).elim
       have B:b=O n:=by
         have p:O n∈iT b b:=s▸mI.2 (oI rfl);obtain e|m1_:=mI.1 p
         . exact e.symm
         . have q:b∈iT (O n) (O n):=by
            have es':iT (O n) (O n)=iT b b:=s;rw[es'];exact mI.2 (oI rfl)
           obtain e|m2:=mI.1 q
           . exact e
           . exact(mx m1_ m2).elim
       subst B;exact((aX hfd r).2 z).symm)
    (λ k _=>by
     dsimp[a];by_cases d:k=∅;· rw[i1 d];exact l
     . rw[i2 d]
       exact(bF h (h.2.1 _ hfN _ (a5 hfd (aa.2 ⟨_,rfl⟩)))).2)
    λ y=>⟨λ m=>by
       obtain rfl|hy':=mI.1 m
       . exact⟨∅,aa.2 ⟨0,rfl⟩,by dsimp[a];rw[i1 rfl]⟩
       . obtain⟨k,g,rfl⟩:=hfs y hy';obtain⟨n,rfl⟩:=aa.1 g
         refine⟨O (n+1),aa.2 ⟨n+1,rfl⟩,?_⟩
         dsimp[a];rw[i2 (λ e=>by
           have:=ao (show O (n+1)=O 0 from e);omega),
           ae,Nat.add_sub_cancel],
     λ⟨k,g,e⟩=>e▸c k g⟩
private lemma pm{g X:Z}(h:KP g)(j:X∈g)(c:Finite {z//z∈X}):bK g X:=by
 obtain⟨n,⟨e⟩⟩:= @Finite.exists_equiv_fin _ c
 revert X;induction n with
 |zero=>intro X _ _ e;exact oI (zE λ z=>⟨λ d=>f0 (e ⟨z,d⟩),λ d=>(nE _ d).elim⟩)
 |succ n m=>
  intro X j _ e;let x₀:=(e.symm (fL n)).1;have a:x₀∈X:=(e.symm (fL n)).2;let k:=X.sep λ z=>z≠x₀
  have o:k∈g:=bD h (dE 0 1).neg ![x₀]
   (fC (h.2.1 _ j _ a) e0) j λ _ _=>iR
  let f:{z//z∈k}≃ F0 n:=⟨λ z=>⟨(e ⟨z.1,(mS.1 z.2).1⟩).1,by
     have q:=(e ⟨z.1,(mS.1 z.2).1⟩).2
     have:(e ⟨z.1,(mS.1 z.2).1⟩).1≠n:=λ b=>(mS.1 z.2).2 (cA sW
      ((e.symm_apply_apply ⟨z.1,(mS.1 z.2).1⟩).symm.trans (cA e.symm (fX b))))
     omega⟩,
   λ i=>⟨(e.symm (kS i)).1,mS.2 ⟨(e.symm (kS i)).2,λ p=>(Fin.castSucc_lt_last i).ne (
    e.symm.injective (sX p))⟩⟩,
   λ z=>sX (by
     change (e.symm (kS ⟨(e _).1,_⟩)).1=z.1
     rw[show(kS ⟨(e ⟨z.1,(mS.1 z.2).1⟩).1,_⟩:F0 (n+1))=e ⟨z.1,(mS.1 z.2).1⟩ from fX rfl,eZ]),
   λ i=>fX (by simp)⟩
  have l:X=iT x₀ k:=zE λ z=>by
   simp only[k,mI,mS]
   exact⟨λ d=>by
    by_cases b:z=x₀;exact oI b;exact oR ⟨d,b⟩,
    λ b=>b.elim (λ e=>e▸a) And.left⟩
  exact l▸ja h (h.2.1 _ j _ a) (m o (Finite.of_equiv _ f.symm) f)
private lemma kO{k A:Z}(h:KP k)(s:A∈k)(u:bK k A)(m:N):bK k (aE (O m) A):=by
 induction m with
 |zero=>
  have l:aE (O 0) A={∅}:=zE λ f=>by
   rw[ak,m1];exact⟨λ⟨w,_⟩=>zE λ q=>⟨λ b=>by rcases w.1 q b with ⟨_,_,_,y,_⟩;exact(nE _ y).elim,λ b=>
    (nE q b).elim⟩,λ e=>e▸⟨it,λ _ z=>(nE _ z).elim⟩⟩
  exact l▸ja h (bL h) (oI rfl)
 |succ m B=>
  have C:aq 3 (λ v=>∃i∈v 0,∃g∈i,∃j∈v 0,∃x∈j,v 0=I g x/\∃p∈v 1,p=I (v 2) x/\v 1=iT p g):=bh 0 (ap 1 (
    G (D ![5,2,4] bx) (D ![1,5,3] r5)));let o (q:Z):Z:= @dite _ (q∈cm (aE (O m) A) A) (pD _)
    (λ b=>iT ((O m).pair (cH (cS (aM.1 b)).2)) (cH (aM.1 b))) λ _=>∅
  have a:∀g∈aE (O m) A,∀x∈A,o (I g x)=iT (I (O m) x) g:=λ g c x d=>by
   have b:I g x∈cm (aE (O m) A) A:=aM.2 ⟨g,c,x,d,rfl⟩;dsimp only[o];rw[d1 b];let g':=cH (aM.1 b)
   let x':=cH (cS (aM.1 b)).2;have t:g=g'/\x=x':=pI.1
    (cS (cS (aM.1 b)).2).2
   change iT (I (O m) x') g'=iT (I (O m) x) g;rw[t.1,t.2]
  exact f3 h (jK h B u) C ![O m] (fC (bc h m) e0) o (λ q b _ _=>by
    obtain⟨g,c,x,d,rfl⟩:=aM.1 b;rw[a g c x d,aN];constructor
    . rintro rfl;exact⟨g,x,rfl,_,mI.2 (oI rfl),rfl,rfl⟩
    . rintro⟨_,_,E,_,_,F,r⟩;obtain⟨H,ex⟩:=pI.1 (show(I g x)=_ from E);have e2':_=(I (O m) _):=F;
      exact(r:_=iT _ _).trans (by rw[e2',<-H,<-ex]))
   (λ q b=>by
    obtain⟨g,c,x,d,rfl⟩:=aM.1 b;rw[a g c x d]
    exact b9 h (ba h (bc h m) (h.2.1 _ s _ d)) (h.2.1 _ (b8 h s m) _ c))
   λ f=>by
    rw[cJ]
    exact⟨λ⟨g,c,x,d,e⟩=>⟨_,aM.2 ⟨g,c,x,d,rfl⟩,(a g c x d).trans e.symm⟩,λ⟨q,b,e⟩=>by
     rcases aM.1 b with ⟨g,c,x,d,rfl⟩
     exact⟨g,c,x,d,e.symm.trans (a g c x d)⟩⟩
private lemma kn{f:Y}(h:KP (cL f))(d:N->Z)(j:∀n,d n∈cL f)(z:∀n,bK (cL f) (d n)){r}{P:(F0 (r+3)->Z)->
  Prop}(M:aq (r+3) P)(x:F0 r->Z)(Q:∀i,x i∈cL f)(l:∀n y,y∈cL f->(y=d n↔∃w∈cL f,P (fN (O n) (fN y (fN
  w x))))):bK (cL f) (zU (zR d))/\zU (zR d)∈cL f:=by
 obtain⟨p,b,a⟩:=f4 h M x Q (a7 h) (λ k=>d (aT k)) (λ k c y s=>by
   rcases aa.1 c with ⟨n,rfl⟩;rw[ae];exact l n y s) (λ _ _=>j _)
 have A:zR d=p:=zE λ y=>by
  rw[mR,a];exact⟨λ⟨n,e⟩=>⟨O n,aa.2 ⟨n,rfl⟩,by rw[ae,e]⟩,λ⟨_,_,e⟩=>⟨_,e.symm⟩⟩
 rw[A]
 have S:aq (r+3) (λ v=>∃t∈v 1,∃k∈t,∃u∈v 1,∃y∈u,v 1=I k y/\k=v 0/\P (fN k (fN y (fN (v 2) λ i=>v
   i.succ.succ.succ)))):=
  let R:F0 (r+5):=kS (fL (r+3));
  let mp:F0 (r+3)->F0 (r+5):=fC R
   (fC (fL (r+4)) (fC 2 λ i=>i.succ.succ.succ.castSucc.castSucc))
  bh 1 (G (dE R 0) ((M.comp mp).congr λ _=>iE (cA P (funext (fC rfl (fC rfl (fC rfl λ _=>rfl)))))))
 rcases f4 h S x Q (a7 h) (λ k=>k.pair (d (aT k))) (λ k c q T=>by
   obtain⟨n,rfl⟩:=aa.1 c;rw[ae];constructor
   . rintro rfl;have⟨w,B,m⟩:=(l n (d n) (j n)).1 rfl
     exact⟨w,B,aN.2 ⟨_,_,rfl,rfl,m⟩⟩
   . rintro⟨w,B,C⟩;have⟨_,y,E,F,m⟩:=aN.1 C
     subst F;have hqe':q=(I (O n) y):=E;have H:=(bF h (hqe'▸T)).2
     exact hqe'.trans (cA _ ((l n y H).2 ⟨w,B,m⟩)))
  (λ k c=>ba h (h.2.1 _ (a7 h) _ c) (j _)) with ⟨g,J,K⟩
 have L:g=a9 al (λ k=>d (aT k)):=by ext q;simp only[bo,K]
 have o:bK (cL f) p:=oR ⟨_,L▸J,ab _ _,λ k c=>by
  rw[ah _ c];exact(a _).2 ⟨k,c,rfl⟩,
  λ y s=>by rcases (a y).1 s with ⟨k,c,rfl⟩;exact⟨k,c,ah _ c⟩⟩
 exact⟨j8 h b o λ y s=>by
  obtain⟨_,_,rfl⟩:=(a y).1 s;exact z _,c9 h b⟩
private lemma pp{L:Y}(h:KP (cL L)){M:Z}(F:M∈cL L)(h0:M=∅\/(∅:Z)∈M)(hc:bK (cL L) M):bK (cL L) (dP M)
 :=by
 obtain rfl|h0M:=h0
 . exact j5▸ja h (bL h) (oI rfl)
 . have hT:=iB h F;have hF:=eM h
   have hG:=dD h F;have hE:=jg h;have aW:=a7 h;have dF:av b0 al:=ab _ _;have P:av (aV M) al:=ab _ _
   have t:av fG al:=ab _ _
   have B:∀m,aF b0 (O m)=cp m:=λ m=>by
    dsimp only[b0];rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
   have u:∀m,aF (aV M) (O m)=aE (O m) M:=λ m=>by
    dsimp only[aV];rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
   have v:∀k,aF fG (O k)=cY (ix k):=λ k=>by
    dsimp only[fG];rw[ah _ (aa.2 ⟨k,rfl⟩),ae]
   have T:bK (cL L) (dK M):=by
    obtain⟨aZ,_⟩:=kn h (λ m=>aE (O m) M) (λ m=>b8 h F m) (λ m=>kO h F hc m) (D ![0,1,3] aJ) ![aV M]
     (fC hG e0) (λ m y _=>⟨λ e=>⟨∅,bL h,e▸u m▸a5 P (aa.2 ⟨m,rfl⟩)⟩,λ⟨_,_,d⟩=>((aX P (aa.2 ⟨m,rfl⟩)
     ).2 d).symm.trans (u m)⟩);convert aZ using 1;ext s;simp[dK,ZFSet.mem_sUnion,ZFSet.mem_range]
   let H (k:N) (p:Z):Prop:=∃m >0,cY (ix k)∈cp m/\p∈aE (O m) M
   let sub (m:N) (c p:Z):Z:=M.sep λ x=>∀e∈O m,e=∅->∀s'∈aE (O m) M,gc (O m) p e x s'->(I c s')∈bY M
   have o:∀{m c p s},hO M (O m) (aE (O m) M) (bY M) c p s↔s=sub m c p:=⟨λ⟨hs,hi⟩=>zE λ x=>⟨λ A=>mS.2
     ⟨hs A,(hi x (hs A)).1 A⟩,λ A=>(hi x (mS.1 A).1).2 (mS.1 A).2⟩,λ e=>e▸⟨λ _ h=>(mS.1 h).1,λ _ A=>
     ⟨λ h=>(mS.1 h).2,λ h=>mS.2 ⟨A,h⟩⟩⟩⟩;let fn (q:Z):Z:= @dite _ (∃k p,q=I (O k) p/\H k p) (pD _)
      (λ E=>
        let k:=cH E;let J:=cS E;
        let p:=cH J;let U:=cS J;
        sub (cH U.2) (cY (ix k)) p)
      λ _=>∅
   have a:∀k p,(∀{m},0<m->cY (ix k)∈cp m->p∈aE (O m) M->fn (I (O k) p)=sub m (cY (ix k)) p)/\(¬H k p
     ->fn (I (O k) p)=∅):=λ k p=>⟨λ{m} l r d=>by
      have ex:∃k' p',I (O k) p=I (O k') p'/\H k' p':=⟨k,p,rfl,m,l,r,d⟩;dsimp only[fn];rw[d1 ex]
      have J:=cS ex;have U:=cS J;have⟨Q,R⟩:=pI.1 U.1;have ek':k=cH ex:=ao Q;have ep':p=cH J:=R
      have hm':cH U.2=m:=dw (ak.1 (cS U.2).2.2).1 (ep'▸(ak.1 d).1)
      subst hm';exact congrArg₂ (sub _) (cA (λ j=>cY (ix j)) ek'.symm) ep'.symm,
     λ hn=>d2 λ⟨k',p',e,w⟩=>by
      have⟨Q,R⟩:=pI.1 e;cases ao Q;subst R;exact hn w⟩
   let bd:=dI 10 (dX 2 (G (D ![10] kH) (G (dy 4 10 (dy 5 8 (dM 12 11))) (dy 6 10 (dM 9 11)))))
   have dP_':=dI 8 (qG 0 (dZ (dX 2 (G (D ![10] kH) (G (dy 4 10 (dy 5 8 (dM 12 11))) (dy 6 10 (G (dM
     9 11) (dy 5 8 (D ![3,10,11,7,12,9,1] ji))))))) (bd.neg.conj (D ![1] bJ))))
   have V:∀m k p,cY (ix k)∈cp m->p∈aE (O m) M->sub m (cY (ix k)) p∈cL L:=λ m k p _ d=>by
    have W:=b8 h F (n:=m)
    have bk:=dI 6 (dA 1 ((D ![6] bJ).imp
        (dA 2 ((D ![1,5,6,0,7] jh).imp (D ![4,7,3] aJ)))))
    exact bD h bk ![O m,aE (O m) M,bY M,cY (ix k),p] (fC (bc h m) (fC W (fC hT (fC (gU h _) (fC (
     h.2.1 _ W _ d) e0))))) F λ _ _=>iR
   have z:∀k p,(∃X∈al,(∅:Z)∈X/\(∀g∈b0,∀rf∈g,∀fm∈rf,g=I X fm->∀ac∈fG,∀re∈ac,∀c∈re,ac=I (O k) c->c∈fm)
    /\(∀C∈aV M,∀rg∈C,∀gm∈rg,C=I X gm->p∈gm))↔H k p:=λ k p=>⟨λ⟨X,b,K,r,hg⟩=>by
      obtain⟨m,rfl⟩:=aa.1 b;have g:=(ad t (aa.2 ⟨k,rfl⟩)).1 ((ad dF b).1 r)
      have C:=(ad P b).1 hg;rw[B,v] at g;rw[u] at C;exact⟨m,ai.1 K,g,C⟩,
     λ⟨m,l,r,d⟩=>⟨_,aa.2 ⟨m,rfl⟩,ai.2 l,(ad dF (aa.2 ⟨m,rfl⟩)).2 ((ad t (aa.2 ⟨k,rfl⟩)).2 (by
       rwa[B,v])),(ad P (aa.2 ⟨m,rfl⟩)).2 (by rwa[u])⟩⟩
   exact f3 h (jK h (e7 h) T) dP_' ![al,M,b0,fG,aV M,bY M] (λ i=>by
     fin_cases i;exacts [aW,F,hF,hE,hG,hT]) fn (λ q E y _=>by
      obtain⟨kz,f,p,_,rfl⟩:=aM.1 E;obtain⟨k,rfl⟩:=aa.1 f;refine⟨λ S=>aN.2 ⟨_,_,rfl,?_⟩,λ A=> ?_⟩
      . by_cases w:H k p
        . have⟨m,l,r,d⟩:=w;rw[(a k p).1 l r d] at S
          have b:=aa.2 ⟨m,rfl⟩
          exact oI ⟨_,b,ai.2 l,(ad dF b).2 ((ad t f).2 (by rwa[B,v])),(ad P b).2 (by
            rw[u];exact⟨d,(ad t f).2
            (by rw[v];exact o.2 S)⟩)⟩
        . rw[(a k p).2 w] at S;exact oR ⟨mt (z k p).1 w,S⟩
      . obtain⟨_,_,R,J|⟨hn,S⟩⟩:=aN.1 A
        . obtain⟨rfl,rfl⟩:=pI.1 R
          have⟨X,b,K,r,hg⟩:=J;obtain⟨m,rfl⟩:=aa.1 b;have g:=(ad t f).1 ((ad dF b).1 r);rw[B,v] at g
          have C:=(ad P b).1 hg;rw[u] at C;have af:=(ad t f).1 C.2;rw[v] at af
          rw[(a k p).1 (ai.1 K) g C.1];exact o.1 af
        . obtain⟨rfl,rfl⟩:=pI.1 R
          rw[(a k p).2 (mt (z k p).2 hn)];exact S)
    (λ q E=>by
      obtain⟨kz,f,p,_,rfl⟩:=aM.1 E;obtain⟨k,rfl⟩:=aa.1 f
      by_cases w:H k p
      . have⟨m,l,r,d⟩:=w;rw[(a k p).1 l r d];exact V m k p r d
      . rw[(a k p).2 w];exact bL h)
    λ s=>⟨λ hs=>by
        obtain⟨m,l,φ,hr,p,d,hd⟩:=(dH h0M).1 hs;have⟨k,Q⟩:=ii φ
        exact⟨_,aM.2 ⟨_,aa.2 ⟨k,rfl⟩,p,cx.2 ⟨m,d⟩,rfl⟩,((a k p).1 l (Q▸bR.2 ⟨φ,hr,rfl⟩) d).trans (
         o.1 (Q▸(fp l hr d).2 hd)).symm⟩,
      λ⟨q,E,bt⟩=>by
        subst bt;obtain⟨kz,f,p,_,rfl⟩:=aM.1 E;obtain⟨k,rfl⟩:=aa.1 f
        by_cases w:H k p
        . have⟨m,l,r,d⟩:=w;rw[(a k p).1 l r d]
          have⟨φ,hr,bv⟩:=bR.1 r;exact(dH h0M).2 ⟨m,l,φ,hr,p,d,(fp l hr d).1 (bv▸o.2 rfl)⟩
        . rw[(a k p).2 w];exact(dH h0M).2 ⟨3,by
           omega, .neg (.eq 0 0),
           by simp[co],a9 (O 3) (λ _=>∅),
           ak.2 ⟨ab _ _,λ k hk=>by rw[ah _ hk];exact h0M⟩,
           λ _ h=>(nE _ h).elim,
           λ _ _=>by simp[sV]⟩⟩
private lemma gW{g:Y}(h:KP (cL g)):∀b< g,(∀m≤b,bK (cL g) (an m))->bK (cL g) (cL b):=λ b=>
  wellFounded_lt.induction (C:=λ b=>b< g->(∀m≤b,bK (cL g) (an m))->bK (cL g) (cL b)) b λ b E d k=>by
 by_cases F:b=0;· exact F▸bu▸oI rfl
 by_cases H:∃i <b,b=oS i
 . obtain⟨i,a,rfl⟩:=H;rw[aP]
   exact pp h (aU (l3 a d)) (cG i) (E i a (l3 a d) λ m p=>k m (e3 p a.le))
 . have s:=bw F λ i a e=>H ⟨i,a,e⟩
   have⟨t,_,_⟩:=jk h b ((aQ g b).2 d)
   have u:∀o∈an b,∀y∈cL g,y=cL (dR o)↔(I o y)∈cT b:=λ o j y _=>by
    have z:=aX (f:=cT b) (y:=y) (ab _ _) j;unfold cT at z;rw[ah _ j] at z
    exact⟨λ e=>z.1 e.symm,λ J=>(z.2 J).symm⟩
   have l:∀o∈an b,cL (dR o)∈cL g:=λ o j=>by
    obtain⟨i,a,rfl⟩:=(ar b o).1 j;rw[a4];exact aU (l3 a d)
   have⟨w,q,c⟩:=cv h (show aq 3 (λ v=>(I (v 0) (v 1))∈v 2) from aJ) ![cT b] (fC t e0) ((aQ g b).2 d)
    (λ o=>cL (dR o)) u l
   have r:bK (cL g) w:=f3 h (k b (le_refl b)) (show aq 3 (λ v=>(I (v 0) (v 1))∈v 2) from aJ) ![cT b]
      (fC t e0) (λ o=>cL (dR o)) u l
      λ y=>by rw[c];exact⟨λ⟨o,j,e⟩=>⟨o,j,e.symm⟩,
       λ⟨o,j,e⟩=>⟨o,j,e.symm⟩⟩
   have B:cL b=zU w:=zE λ x=>by
    rw[aD s,mU];constructor
    . rintro⟨i,a,A⟩
      exact⟨_,(c _).2 ⟨_,aj.2 a,by rw[a4]⟩,A⟩
    . rintro⟨_,K,A⟩;obtain⟨o,j,rfl⟩:=(c _).1 K
      obtain⟨i,a,rfl⟩:=(ar b o).1 j;rw[a4] at A;exact⟨i,a,A⟩
   rw[B];refine j8 h q r λ y L=> ?_;obtain⟨o,j,rfl⟩:=(c y).1 L;obtain⟨i,a,rfl⟩:=(ar b o).1 j;rw[a4]
   exact E i a (l3 a d) λ m p=>k m (e3 p a.le)
private lemma pt{s X E:Z}(h:KP s)(K:X∈s)(P:E∈s)(Q:hJ (λ a b:{z//z∈X}=>a.1.pair b.1∈E))(R:iw X E):∃(t
  :Y) (r:Z),an t∈s/\r∈s/\av r X/\(∀x∈X,aF r x∈an t)/\(∀z∈an t,∃x∈X,aF r x=z)/\(∀x∈X,∀y∈X,I x y∈E↔aF
  r x∈aF r y):=by
 obtain⟨r,l,⟨B,u⟩,_,_,_⟩:=kU h K P R;have⟨f,k,i⟩:=h9.1 B
 have m:∀x∈X,∀y∈X,I x y∈E↔aF r x∈aF r y:=λ x c y g=>⟨i y g x c,λ w=>by
   by_cases L:x=y;· subst L;exact(be _ w).elim
   exact(Q.total (x:=⟨x,c⟩) (y:=⟨y,g⟩) (λ e=>L (sJ e))).resolve_right λ S=>be _ ((k y g).1 _ w _ (i
    x c y g S))⟩
 obtain⟨M,A,d⟩:=cv h (show aq 3 (λ v=>(I (v 0) (v 1))∈v 2) from aJ) ![r] (fC l e0) K (aF r) (λ x c _
  _=>⟨λ e=>e▸a5 f c,λ T=>((aX f c).2 T).symm⟩) (λ x c=>(bF h (h.2.1 _ l _ (a5 f c))).2)
 have j:fR M:=by
  have p:∀o,fR o->(∃x∈X,aF r x=o)->∀z∈o,∃y∈X,aF r y=z:=λ o=>mW.induction (C:=λ o=>fR o->(∃x∈X,aF r x
   =o)->∀z∈o,∃y∈X,aF r y=z) o λ o ih _ ⟨x,c,exo⟩ z q=>by
    obtain⟨y,g,F,H⟩:=u x c _ (a5 f c) {x,aF r x} (by simp[I]) _ (by simp) rfl z (exo▸q)
    obtain rfl|hzy:=(ad f g).1 H
    . exact⟨y,g,rfl⟩
    . exact ih (aF r y) (exo▸i x c y g F) (k y g) ⟨y,g,rfl⟩ z hzy
  exact⟨λ o J z q=>by
    obtain⟨x,c,rfl⟩:=(d o).1 J;obtain⟨y,g,U⟩:=p _ (k x c) ⟨x,c,rfl⟩ z q;exact(d z).2 ⟨y,g,U.symm⟩,
   λ o J=>by rcases (d o).1 J with ⟨x,c,rfl⟩;exact(k x c).1⟩
 obtain⟨t,rfl⟩:=(dU M).1 j;exact⟨t,r,A,l,f,λ x c=>(d _).2 ⟨x,c,rfl⟩,λ z V=>by
   rcases (d z).1 V with ⟨x,c,e⟩;exact⟨x,c,e.symm⟩,m⟩
private lemma g8{α:Y}(i0:CA α)(jj:∃x∈cL α,¬bK (cL α) x):∃b <α,RI b:=by
 have⟨_,eg,h⟩:=i0;let U:=cL α;have cf:TS U:=h.2.1;have g6:=f5 h
 have hb:∃β:Y,β<α/\¬bK U (an β):=by
  have⟨x,hx,jz⟩:=jj;have⟨β,d6,hf⟩:=(aD g6).1 hx
  exact bC λ hn=>jz (j7 h hx (λ _ hz=>aH β _ hf _ hz) (gW h β d6 λ C g=>bC λ h'=>hn ⟨C,l2 g d6,h'⟩))
 let b:=sInf {β:Y|β<α/\¬bK U (an β)};have⟨H,a3⟩:=(csInf_mem hb:b<α/\¬bK U (an b))
 have bd:∀C <b,bK U (an C):=λ C g=>bC λ hn=>nG
   (csInf_le' (s:={β|β<α/\¬bK U (an β)}) ⟨l3 g H,hn⟩) g
 have cg:∀C <b,bK U (cL C):=λ C g=>gW h C (l3 g H)
   λ ζ ac=>bd ζ (l2 ac g)
 have t:iL b:=bw
  (λ e=>a3 (show bK U (an b) by rw[e,dh];exact oI rfl))
  λ ζ ac e=>a3 (show bK U (an b) by
   rw[e,bf];exact ja h ((aQ α ζ).2 (l3 ac H)) (bd ζ ac))
 have ch:o0<b:=lG λ j1=>a3 (show bK U (an b) from (qL j1).elim
   (λ e=>e▸ce▸e7 h)
   λ hl=>j7 h ((aQ α b).2 H) (λ z hz=>by
       obtain⟨C,g,rfl⟩:=(ar b z).1 hz;exact ce▸aj.2 (l3 g hl))
     (e7 h))
 have bW:an b∈U:=(aQ α b).2 H;have⟨j2,_,au⟩:=jk h b bW;let M:=cL b;have eC:av (cT b) (an b):=ab _ _
 have df:∀{C},C<b->aF (cT b) (an C)=cL C:=λ g=>by
  dsimp only[cT];rw[ah _ (aj.2 g),a4]
 have bk:∀{S:Z},S∈U->bK U S->S⊆an b->∃μ <b,∀o∈S,o∈an μ:=λ{S} hSN hcS A=>by
  have ka:bK U (zU S):=j8 h hSN hcS λ o ho=>by
   obtain⟨C,g,rfl⟩:=(ar b o).1 (A ho);exact bd C g
  have kb:fR (zU S):=⟨λ z hz w hw=>by
     have⟨o,ho,eG⟩:=mU.1 hz;obtain⟨C,_,rfl⟩:=(ar b o).1 (A ho);exact mU.2 ⟨_,ho,(b5 C).1 z eG w hw⟩,
    λ z hz=>by
     have⟨o,ho,eG⟩:=mU.1 hz;obtain⟨C,_,rfl⟩:=(ar b o).1 (A ho);exact(b5 C).2 z eG⟩
  obtain⟨μ,eJ⟩:=(dU _).1 kb
  have eK:μ<=b:=not_lt.1 λ hl=>by
   have⟨o,ho,hh⟩:=mU.1 (eJ.symm▸aj.2 hl);obtain⟨C,g,rfl⟩:=(ar b o).1 (A ho);exact nG (aj.1 hh).le g
  have eP:μ<b:=l8 eK λ e=>a3 (show bK U (an b) by rw[<-e,<-eJ];exact ka)
  refine⟨oS μ,t.succ_lt eP,λ o ho=> ?_⟩;obtain⟨C,_,rfl⟩:=(ar b o).1 (A ho)
  exact aj.2 (lS.2 (eF λ ζ ac=>aj.1 (eJ▸mU.2 ⟨an C,ho,aj.2 ac⟩)))
 have og:=eM h;have os:=dD h au;have ox:=iB h au;have ej:=a7 h;have d7:av b0 al:=ab _ _
 have d8:av (aV M) al:=ab _ _
 have cz:∀m,aF b0 (O m)=cp m:=λ m=>by
  unfold b0;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 have cB:∀m,aF (aV M) (O m)=aE (O m) M:=λ m=>by
  unfold aV;rw[ah _ (aa.2 ⟨m,rfl⟩),ae]
 have ht:∀m,bK U (cp m):=λ m=>pm h (fg h m) (rt m)
 let W (lf T m gm i c s o:Z):Prop:=∀ql∈lf,∀ul∈ql,∀lo∈ul,ql=I o lo->∃y∈lo,∃s'∈gm,gc m s i y s'/\(I c
   s')∈T;let LW (lf T m gm i c s o:Z):Prop:=W lf T m gm i c s o/\∀o'∈o,¬W lf T m gm i c s o'
 have ek:aq 8 (λ v=>W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)):=aB 0 7 (ap 8 (ap 3
   (G (D ![2,6,4,9,10] jh) (D ![5,10,1] aJ))))
 have cF:aq 8 (λ v=>LW (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)):=(G ek (aw 7 (D ![0,1,2,3,4,
   5,6,8] ek).neg))
 have bn:∀{m i:N} {V:SF} {s:Z} {C:Y},i<m->co V<m->s∈aE (O m) M->C<b->(W (cT b) (bY M) (O m) (aE (O m
   ) M) (O i) (cY V) s (an C)↔∃y∈cL C,V.Eval M (uP (λ k=>aF s (O k)) i y)):=λ{m i V s C} hi hr X g=>
   by
   dsimp only[W];rw[ad eC (aj.2 g),df g];refine xC λ y=>aR λ hy=> ?_;have eT:y∈M:=ay g.le hy
   exact⟨λ⟨s',kj,kk,hu⟩=>by
       rw[(gh hi (ak.1 X).1 (ak.1 kj).1).1 kk,fo hr (jZ X eT)] at hu
       exact(bH V λ k B=>gv (i:=i) (s:=s) (x:=y) (l1 B (bq hr))).1 hu,
     λ eX=>⟨iy m s i y,jZ X eT,(gh hi (ak.1 X).1 (ab _ _)).2 rfl,(fo hr (jZ X eT)).2 ((bH V λ k B=>
      gv (l1 B (bq hr))).2 eX)⟩⟩
 have dl:∀{m gm i c s c6 o2},c6∈an b->o2∈an b->LW (cT b) (bY M) m gm i c s c6->LW (cT b) (bY M) m gm
   i c s o2->c6=o2:=λ e4 e5 h1 h2=>by
  obtain⟨fb,_,rfl⟩:=(ar b _).1 e4;obtain⟨fc,_,rfl⟩:=(ar b _).1 e5;obtain hl|rfl|hl:=lY fb fc
  . exact(h2.2 _ (aj.2 hl) h1.1).elim
  . rfl
  . exact(h1.2 _ (aj.2 hl) h2.1).elim
 have dp:∀{m i:N} {V:SF} {s:Z},i<m->co V<m->s∈aE (O m) M->(∃y∈M,V.Eval M (uP (λ k=>aF s (O k)) i y))
   ->∃C<b,LW (cT b) (bY M) (O m) (aE (O m) M) (O i) (cY V) s (an C):=λ{m i V s} hi hr X ⟨y,hy,eX⟩=>
   by
   have⟨km,en,dr⟩:=(aD t).1 hy
   let S:Set Y:={C|C<b/\W (cT b) (bY M) (O m)
     (aE (O m) M) (O i) (cY V) s (an C)}
   have fd:S.Nonempty:=⟨km,en,(bn hi hr X en).2 ⟨y,dr,eX⟩⟩
   have ci:sInf S∈S:=csInf_mem fd;have⟨b2,hw⟩:=ci
   exact⟨sInf S,b2,hw,λ o' kw kz=>by
     obtain⟨ζ,ac,rfl⟩:=(ar _ o').1 kw;exact nG (csInf_le' (s:=S) ⟨l3 ac b2,kz⟩) ac⟩
 have ax:∀{m:N} {ld:Z},ld∈U->bK U ld->ld⊆M->
   let Wm:=(an b).sep λ o=>∃i∈O m,∃c∈cp m,∃s∈aE (O m) ld,LW (cT b) (bY M) (O m) (aE (O m) M) i c s
     o;
   Wm∈U/\bK U Wm:=λ{m ld} ca hcld hldM=>by
  intro Wm;have hv:=bc h m;have hA:=fg h m;have nw:=b8 h au (n:=m);have hB:=b8 h ca (n:=m)
  have fe:aE (O m) ld⊆aE (O m) M:=λ s X=>ak.2 ⟨(ak.1 X).1,λ k B=>hldM ((ak.1 X).2 k B)⟩
  have dW:aq 7 (λ v=>∃i∈v 3,∃c∈v 5,∃s∈v 6,LW (v 1) (v 2) (v 3) (v 4) i c s (v 0)):=ap 3 (ap 5 (ap 6
    (D ![1,2,3,4,7,8,9,0] cF)));have c0:Wm∈U:=bD h dW
   ![cT b,bY M,O m,aE (O m) M,cp m,aE (O m) ld]
   (λ bv=>by fin_cases bv<;>assumption) bW (λ _ _=>iR)
  let Im:=cm (O m) (cm (cp m) (aE (O m) ld));have hD:Im∈U:=b7 h hv (b7 h hA hB)
  have hE:bK U Im:=jK h
   (j7 h hv (λ _ z=>aa.2 ⟨_,(aG.1 z).choose_spec.2⟩) (e7 h))
   (jK h (ht m) (kO h ca hcld m))
  have eo:aq 8 (λ v=>v 1∈v 7/\∃i∈v 4,∃c∈v 6,∃s∈v 5,(∃u∈v 0,∃r∈u,v 0=I i r/\r=I c s)/\LW (v 2) (v 3)
   (v 4) (v 5) i c s (v 1)):=(G (dM 1 7) (ap 4 (ap 6 (ap 5
     (G (dX 0 (dX 11 (G (D ![0,8,12] bx) (D ![12,9,10] bx)))) (D ![2,3,4,5,8,9,10,1] cF))))))
  let du (q o:Z):Prop:=o∈Wm/\∃i∈O m,∃c∈cp m,∃s∈aE (O m) M,(∃u∈q,∃r∈u,q=I i r/\r=I c s)/\LW (cT b) (
    bY M) (O m) (aE (O m) M) i c s o
  have ep:∀q c6 o2,du q c6->du q o2->c6=o2:=λ _ _ _ a1 a2=>by
   obtain⟨e4,_,_,_,_,_,_,⟨_,_,_,_,e1,r1⟩,k1⟩:=a1;obtain⟨e5,_,_,_,_,_,_,⟨_,_,_,_,e2,r2⟩,k2⟩:=a2
   obtain⟨rfl,er⟩:=pI.1 (e1.symm.trans e2);obtain⟨rfl,rfl⟩:=pI.1 (r1.symm.trans (er.trans r2))
   exact dl (mS.1 e4).1 (mS.1 e5).1 k1 k2
  let ea:=Im.sep λ q=>∃o∈Wm,du q o;have fi:ea∈U:=bD h
   (ap (Q:=λ v o=>o∈v 6/\∃i∈v 3,∃c∈v 5,∃s∈v 4,(∃u∈v 0,∃r∈u,v 0=I i r/\r=I c s)/\LW (v 1) (v 2) (v 3)
    (v 4) i c s o) 6 (D ![0,7,1,2,3,4,5,6] eo))
   ![cT b,bY M,O m,aE (O m) M,cp m,Wm]
   (λ bv=>by fin_cases bv<;>assumption) hD λ _ _=>iR
  let fq (q:Z):Z:= @dite _ (q∈ea) (pD _)
     (λ hq=>cH (mS.1 hq).2) (λ _=>∅)
  have cb:∀{q},q∈ea->du q (fq q):=λ{q} hq=>by
   have e:fq q=cH (mS.1 hq).2:=d1 hq;exact e▸(cS (mS.1 hq).2).2
  refine⟨c0,f3 h (j7 h fi (λ _ x=>(mS.1 x).1) hE) eo ![cT b,bY M,O m,aE (O m) M,cp m,Wm] (λ bv=>by
    fin_cases bv<;>assumption) fq (λ q hq o _=>⟨λ e=>e▸cb hq,λ hm=>ep q o (fq q) hm (cb hq)⟩) (λ q
     hq=>cf _ c0 _ (cb hq).1) (λ o=>⟨λ ho=>by
       obtain⟨i,hi,c,hc,s,X,J⟩:=(mS.1 ho).2;have hG:du (I i (I c s)) o:=⟨ho,i,hi,c,hc,s,fe X,⟨{i,(I
        c s)},by simp[I],I c s,by simp,rfl,rfl⟩,J⟩;have hq:I i (I c s)∈ea:=mS.2
        ⟨aM.2 ⟨i,hi,_,aM.2 ⟨c,hc,s,X,rfl⟩,rfl⟩,o,ho,hG⟩
       exact⟨_,hq,ep _ _ o (cb hq) hG⟩,
     λ⟨q,hq,e⟩=>e▸(cb hq).1⟩)⟩
 have dz:KP M:=gz ch t λ V _ env hI a ha hK=>by
  let m:=max (co V+1) 2;have⟨k3,hL,hM⟩:=(aD t).1 ha
  have la:∀k,∃C <b,∀j <k,env j∈cL C:=λ k=>by
   induction k with
   |zero=>exact⟨0,t.bot_lt,λ _ x=>(nZ _ x).elim⟩
   |succ k ih=>
     have⟨lb,h1,hi⟩:=ih;have⟨lr,h2,B⟩:=(aD t).1 (hI k);exact⟨max lb lr,qu h1 h2,λ j hj=>(n8.1 hj
      ).elim (λ x=>ay (xL _ _) (hi j x)) λ e=>e▸ay (xR _ _) B⟩
  have⟨ls,hQ,hR⟩:=la m;let P:=max k3 ls;have az:P<b:=qu hL hQ;let ld:=cL P
  obtain⟨c0,hS⟩:=ax (m:=m) (cf _ au _ (aU az)) (cg P az) (ay az.le)
  obtain⟨μ,b2,cd⟩:=bk c0 hS (λ _ ho=>(mS.1 ho).1);refine⟨cL μ,aU b2,λ x hT=> ?_⟩
  have hU:x∈ld:=aH P a
   (ay (xL _ _) hM) x hT
  let s:=a9 (O m) λ k=>uP env 0 x (aT k)
  have es:s∈aE (O m) ld:=ak.2 ⟨ab _ _,λ k B=>by
     obtain⟨j,lu,rfl⟩:=aG.1 B;rw[ah _ B,ae]
     by_cases e:j=0;· subst e;simpa using hU
     . rw[uN e];exact ay (xR _ _) (hR j lu)⟩
  have L:s∈aE (O m) M:=ak.2 ⟨ab _ _,λ k B=>ay az.le ((ak.1 es).2 k B)⟩
  have dC:∀(y:Z) k,k<a6 V->uP (λ j=>aF s (O j)) 1 y k=uP (uP env 0 x) 1 y k:=λ y k B=>by
   have fn:k<m:=l1 B (bq (show co V<m by omega))
   by_cases e:k=1;· subst e;simp
   . simp only[uN e,s]
     rw[ah _ (ai.2 fn),ae]
  have⟨y0,dr,cr⟩:=hK x hT;have⟨C,g,J⟩:=dp (i:=1) (by omega) (by omega) L ⟨y0,dr,(bH V (dC y0)).2 cr⟩
  have fs:C<μ:=aj.1 (cd _ (mS.2
   ⟨aj.2 g,O 1,ai.2 (by omega),cY V,bR.2 ⟨V,by omega,rfl⟩,s,es,J⟩))
  have⟨y,hy,dF⟩:=(bn (by omega) (by omega) L g).1 J.1;exact⟨y,ay fs.le hy,(bH V (dC y)).1 dF⟩
 refine⟨b,H,⟨ch,e3 (cC H.le) eg,dz⟩,λ β d6=> ?_⟩;let HW (lf T om F G_ d o:Z):Prop:=∀hX∈lf,∀ud∈hX,∀ld
  ∈ud,hX=I d ld->∃m∈om,∃i∈m,∀dG∈F,∀uf∈dG,∀fm∈uf,dG=I m fm->∀qg∈G_,∀ug∈qg,∀gm∈ug,qg=I m gm->∃c∈fm,∃s∈
  gm,(∀k∈m,∀aW∈s,∀us∈aW,∀z∈us,aW=I k z->z∈ld)/\LW lf T m gm i c s o
 let UB (lf T om F G_ ok d e:Z):Prop:=d∈e/\∀o∈ok,HW lf T om F G_ d o->o∈e
 let TV (lf T om F G_ ok d e:Z):Prop:=e∈ok/\UB lf T om F G_ ok d e/\∀e'∈e,¬UB lf T om F G_ ok d e'
 have h3:aq 7 (λ v=>HW (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)):=aB 0 5 (ap 2 (ap 8 (aB 3 8 (aB 4
  8
   (ap 10 (ap 11 (G (aw 8 (aB 13 14 (dM 15 7))) (D ![0,1,8,11,9,12,13,6] cF))))))))
 have et:aq 8 (λ v=>UB (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)):=(G (dM 6 7) (aw 5 ((D ![0,1
   ,2,3,4,6,8] h3).imp (dM 8 7))));have h4:aq 9 (λ v=>TV (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 7) (
   v 8)):=(G (dM 8 5) (G (D ![0,1,2,3,4,5,7,8] et) (aw 8 (D ![0,1,2,3,4,5,7,9] et).neg)))
 let fz:=TV (cT b) (bY M) al b0 (aV M) (an b)
 have f:∀{m:N} {ld s:Z},ld⊆M->(s∈aE (O m) ld↔s∈aE (O m) M/\∀k∈O m,∀aW∈s,∀us∈aW,∀z∈us,aW=I k z->z∈ld)
   :=λ{m ld s} A=>⟨λ X=>by
     have⟨hd,hr⟩:=ak.1 X;exact⟨ak.2 ⟨hd,λ k B=>A (hr k B)⟩,λ k B=>(ad hd B).2 (hr k B)⟩,
   λ⟨X,hr⟩=>ak.2 ⟨(ak.1 X).1,λ k B=>(ad (ak.1 X).1 B).1 (hr k B)⟩⟩
 have cs:∀d∈an b,∃e∈U,fz d e:=λ d hd=>by
  obtain⟨P,az,rfl⟩:=(ar b d).1 hd;let ld:=cL P;have ca:ld∈U:=cf _ au _ (aU az);have A:ld⊆M:=ay az.le
  let Wm (m:N):Z:=(an b).sep λ o=>∃i∈O m,∃c∈cp m,∃s∈aE (O m) ld,LW (cT b) (bY M) (O m) (aE (O m) M)
    i c s o
  have lB:aq 9 (λ v=>∀dG∈v 5,∀uf∈dG,∀fm∈uf,dG=I (v 0) fm->∀qg∈v 6,∀ug∈qg,∀gm∈ug,qg=I (v 0) gm->(∀o∈v
    1,o∈v 7/\∃i∈v 0,∃c∈fm,∃s∈gm,(∀k∈v 0,∀aW∈s,∀us∈aW,∀z∈us,aW=I k z->z∈v 8)/\LW (v 3) (v 4) (v 0) gm
    i c s o)/\(∀o∈v 7,(∃i∈v 0,∃c∈fm,∃s∈gm,(∀k∈v 0,∀aW∈s,∀us∈aW,∀z∈us,aW=I k z->z∈v 8)/\LW (v 3) (v 4
    ) (v 0) gm i c s o)->o∈v 1)):=
   let eu:aq 12 _:=ap 0 (ap 9 (ap 10
     (G (aw 0 (aB 14 15 (dM 16 8))) (D ![3,4,0,10,12,13,14,11] cF))))
   aB 5 0 (aB 6 0 (G (aw 1 (G (dM 11 7) eu)) (aw 7 (eu.imp (dM 11 1)))))
  rcases kn h Wm (λ m=>(ax ca (cg P az) A).1) (λ m=>(ax ca (cg P az) A).2) lB ![cT b,bY M,b0,aV M,an
   b,ld] (λ bv=>by fin_cases bv<;>assumption) (λ m y _=>by
     have hm:=aa.2 ⟨m,rfl⟩;constructor
     . rintro rfl;refine⟨∅,bL h,(ad d7 hm).2 ((ad d8 hm).2 ?_)⟩
       rw[cz m,cB m]
       exact⟨λ o (ho:o∈Wm m)=>by
         obtain⟨bz,i,hi,c,hc,s,X,J⟩:=mS.1 ho;have⟨L,aZ⟩:=(f A).1 X;exact⟨bz,i,hi,c,hc,s,L,aZ,J⟩,
        λ o bz ⟨i,hi,c,hc,s,L,aZ,J⟩=>(mS.2 ⟨bz,i,hi,c,hc,s,(f A).2 ⟨L,aZ⟩,J⟩:o∈Wm m)⟩
     . rintro⟨_,_,hc⟩
       have hc':=(ad d8 hm).1 ((ad d7 hm).1 hc);rw[cz m,cB m] at hc'
       ext o;rw[mS]
       exact⟨λ ho=>by
         obtain⟨bz,i,hi,c,fB,s,L,aZ,J⟩:=hc'.1 o ho;exact⟨bz,i,hi,c,fB,s,(f A).2 ⟨L,aZ⟩,J⟩,
        λ⟨bz,i,hi,c,fB,s,X,J⟩=>by
         have⟨L,aZ⟩:=(f A).1 X;exact hc'.2 o bz ⟨i,hi,c,fB,s,L,aZ,J⟩⟩) with ⟨mb,mc⟩
  rcases bk mc mb (λ o ho=>by
   have⟨_,md,ml⟩:=mU.1 ho;obtain⟨m,rfl⟩:=mR.1 md;exact(mS.1 ml).1) with ⟨μ,b2,cd⟩
  let S:Set Y:={η|η<b/\UB (cT b) (bY M) al b0 (aV M) (an b)
     (an P) (an η)}
  have fd:S.Nonempty:=⟨max (oS P) μ,qu (t.succ_lt az) b2,aj.2 (l1 (lT P) (xL _ _)),λ o bz dO=>by
     dsimp only[HW] at dO;rw[ad eC hd,df az] at dO;have⟨mz,fV,i,hi,h1⟩:=dO;obtain⟨m,rfl⟩:=aa.1 fV
     have h2:=(ad d8 fV).1 ((ad d7 fV).1 h1);rw[cz m,cB m] at h2;have⟨c,hc,s,L,aZ,J⟩:=h2
     have mr:o∈zU (zR Wm):=mU.2
       ⟨Wm m,mR.2 ⟨m,rfl⟩,mS.2 ⟨bz,i,hi,c,hc,s,(f A).2 ⟨L,aZ⟩,J⟩⟩
     obtain⟨C,g,rfl⟩:=(ar μ o).1 (cd o mr);exact aj.2 (l1 g (xR _ _))⟩
  have ci:sInf S∈S:=csInf_mem fd;have⟨f1,mt⟩:=ci
  exact⟨an (sInf S),cf _ bW _ (aj.2 f1),aj.2 f1,mt,λ e' mu h6=>by
     obtain⟨ζ,ac,rfl⟩:=(ar _ e').1 mu;exact nG (csInf_le' (s:=S) ⟨l3 ac f1,h6⟩) ac⟩
 let d0:Y:=max (oS β) (oS o0);have gd:d0<b:=qu (t.succ_lt d6) (t.succ_lt ch)
 have eb:aq 9 (λ v=>TV (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 1) (v 2)):=(D ![3,4,5,6,7,8,0,1,2] h4)
 let R (x:Z):Z:= @dite _ (x∈an b) (pD _)
   (λ hx=>cH (cs x hx)) (λ _=>∅)
 have bI:∀{x},x∈an b->R x∈U/\fz x (R x):=λ{x} hx=>by
  have e:R x=cH (cs x hx):=d1 hx;exact e▸cS (cs x hx)
 let K (n:N):Z:=R^[n] (an d0)
 have l:∀n,K n∈an b:=λ n=>by
  induction n with
  |zero=>exact aj.2 gd
  |succ n ih=>
   rw[show K (n+1)=R (K n) from iF R n _];exact(bI ih).2.1
 let ag:=a9 al λ k=>K (aT k);have E:av ag al:=ab _ _;have bM:ag∈U:=e8 h eb
  ![cT b,bY M,al,b0,aV M,an b]
  (λ bv=>by fin_cases bv<;>assumption)
  K (cf _ bW _ (l 0)) (λ n=>cf _ bW _ (l n)) λ n y=>by
   have ev:K (n+1)=R (K n):=iF R n _;have X:=(bI (l n)).2;refine⟨λ hy=> ?_,λ ey=>ey▸ev▸X⟩;rw[ev]
   obtain⟨fb,_,rfl⟩:=(ar b _).1 hy.1;obtain⟨fc,_,e2⟩:=(ar b _).1 X.1;rw[e2]
   obtain hl|rfl|hl:=lY fb fc
   . exact(X.2.2 _ (e2.symm▸aj.2 hl) hy.2.1).elim
   . rfl
   . exact(hy.2.2 _ (aj.2 hl) (e2▸X.2.1)).elim
 have ec:∀n,aF ag (O n)∈an b:=λ n=>by
  dsimp only[ag];rw[ah _ (aa.2 ⟨n,rfl⟩),ae];exact l n
 let P (n:N):Y:=dR (K n)
 have ed:∀n,aF ag (O n)=an (P n):=λ n=>by
  dsimp only[ag];rw[ah _ (aa.2 ⟨n,rfl⟩),ae];obtain⟨C,_,e⟩:=(ar b _).1 (l n);dsimp only[P];rw[e,a4]
 have c2:∀n,K n=an (P n):=λ n=>by
  obtain⟨C,_,e⟩:=(ar b _).1 (l n);dsimp only[P];rw[e,a4]
 have bO:∀n,P n<b:=λ n=>aj.1 (c2 n▸l n);have dQ:P 0=d0:=bl (c2 0).symm
 have dS:∀n,fz (an (P n)) (an (P (n+1))):=λ n=>by
  rw[<-c2 n,<-c2 (n+1),show K (n+1)=R (K n) from iF R n _];exact(bI (l n)).2
 have c3:∀n,P n<P (n+1):=λ n=>aj.1 (dS n).2.1.1;obtain⟨ij,ef,gi⟩:=gX h (D ![0,1,2] aJ) ![ag] (fC bM
   e0) ej (λ k B=>⟨aF ag k,(bF h (cf _ bM _ (a5 E B))).2,a5 E B⟩);let gj:=ij.sep λ y=>∃k∈al,I k y∈ag
 have gn:gj∈U:=bD h
  (ap (Q:=λ v k=>(I k (v 0))∈v 2) 1 (D ![3,0,2] aJ))
  ![al,ag] (fC ej (fC bM e0)) ef λ _ _=>iR
 have bV:∀y,y∈gj↔∃k∈al,I k y∈ag:=λ y=>mS.trans ⟨λ h1=>h1.2,λ⟨k,B,hp⟩=>⟨let⟨w,hw,m2⟩:=gi k B
    ((aX E B).2 hp)▸((aX E B).2 m2).symm▸hw,k,B,hp⟩⟩
 have go:bK U gj:=oR ⟨ag,bM,E,λ k B=>(bV _).2 ⟨k,B,a5 E B⟩,λ y hy=>by
   have⟨k,B,hp⟩:=(bV y).1 hy;exact⟨k,B,(aX E B).2 hp⟩⟩
 rcases bk gn go (λ o ho=>by
  have⟨k,B,hp⟩:=(bV o).1 ho;obtain⟨n,rfl⟩:=aa.1 B;exact((aX E B).2 hp)▸ec n) with ⟨μ,b2,cd⟩
 let γ:=⨆n,P n
 have d3:γ<b:=l2 (iU λ n=>(aj.1 (cd _
  ((bV _).2 ⟨O n,aa.2 ⟨n,rfl⟩,ed n▸a5 E (aa.2 ⟨n,rfl⟩)⟩))).le) b2
 have ip:=jl dz P
  (dQ▸l1 (lT _) (xR _ _)) bO c3
  λ n V i env he m3=>by
   let m:=max (co V+1) (i+1)
   have iq:(0:Y)<P n:=by
     have:P 0<=P n:=by
       clear he;induction n with|zero=>exact le_rfl|succ k ih=>exact e3 ih (c3 k).le
     exact l1 oP (e3 (e3 (eS _) (xR _ _)) (dQ▸this))
   have na:(∅:Z)∈cL (P n):=bu▸aU iq;let s:=a9 (O m) λ k=> @dite _ (aT k<a6 V/\aT k≠i) (pD _)
       (λ p=>env (aT k)) (λ _=>∅)
   have nk:s∈aE (O m) (cL (P n)):=ak.2 ⟨ab _ _,λ _ B=>by
       dsimp only[s];rw[ah _ B];split_ifs with p;exact he _ p.1 p.2;exact na⟩
   have⟨L,aZ⟩:=(f (ay (bO n).le)).1 nk
   have dC:∀(y:Z) k,k<a6 V->uP (λ j=>aF s (O j)) i y k=uP env i y k:=λ y k B=>by
     have fn:k<m:=l1 B (bq (show co V<m by omega))
     by_cases e:k=i;· subst e;simp
     . simp only[uN e,s]
       rw[ah _ (ai.2 fn),ae,d1 ⟨B,e⟩]
   have⟨y0,dr,cr⟩:=m3
   have⟨C,g,J⟩:=dp (m:=m) (i:=i) (by omega) (by omega) L ⟨y0,dr,(bH V (dC y0)).2 cr⟩
   have d4:=aa.2 ⟨m,rfl⟩
   have dO:HW (cT b) (bY M) al b0 (aV M) (an (P n)) (an C):=by
     dsimp only[HW];rw[ad eC (aj.2 (bO n)),df (bO n)]
     refine⟨O m,d4,O i,ai.2 (by omega),(ad d7 d4).2 ((ad d8 d4).2 ?_)⟩;rw[cz m,cB m]
     exact⟨cY V,bR.2 ⟨V,by omega,rfl⟩,s,L,aZ,J⟩
   have gs:C<P (n+1):=aj.1
     ((dS n).2.1.2 _ (aj.2 g) dO)
   have⟨y,hy,dF⟩:=(bn (by omega) (by omega) L g).1 J.1;exact⟨y,ay gs.le hy,(bH V (dC y)).1 dF⟩
 exact⟨γ,l1 (l1 (lT β) (xL _ _)) (dQ▸eI P 0),d3,ip.2.1,e3 (cC (l3 d3 H).le) eg,ip.2.2⟩
private lemma lQ{A:Z}(g:Z->Z){a}(b:a∈A):I a (g a)∈a9 A g:=bo.2 ⟨a,b,rfl⟩
private lemma rV{E X:Z}(h:KP E)(hX:X∈E)(hc:bK E X)(w:∀(g:N->Z) (n:N),∃y∈X,∀j<n,y≠g j):∃(d:N->Z) (fe:
  Z),fe∈E/\fe=a9 al (λ k=>d (aT k))/\fI d/\(∀r,d r∈X)/\(∀y∈X,∃r,d r=y):=by
 obtain rfl|⟨f₀,hf₀N,hf₀d,hf₀r,hf₀on⟩:=hc
 . obtain⟨_,F,_⟩:=w (λ _=>∅) 0;exact(nE _ F).elim
 let Q (p:Z) (n k:N):Prop:=∀j <n,aF f₀ (O k)≠aF p (O j)
 have x:∀p n,∃k,Q p n k:=λ p n=>by
  have⟨y,F,A⟩:=w (λ j=>aF p (O j)) n;obtain⟨kz,t,rfl⟩:=hf₀on y F;obtain⟨k,rfl⟩:=aa.1 t;exact⟨k,A⟩
 let C (p:Z) (n:N):N:= @nF _ (λ _=>pD _) (x p n)
 let f:N->Z:=q4 ∅ λ n p=>iT ((O n).pair (aF f₀ (O (C p n)))) p;let d (n:N):Z:=aF f₀ (O (C (f n) n))
 have B:∀n,av (f n) (O n):=λ n=>Nat.recOn n it λ _ H=>cj H (be _)
 have o:∀{n j},j<n->aF (f n) (O j)=d j:=by
  intro n;induction n with
  |zero=>intro _ u;omega
  |succ n H=>
   intro j u;exact(n8.1 u).elim (λ i=>(cK (B n) (be _) (ai.2 i)).trans (H i)) λ e=>e▸cU (B j) (be _)
 have T:∀n,f n=a9 (O n) (λ k=>d (aT k)):=λ n=>bA (B n) (ab _ _) λ z hz=>by
   obtain⟨j,u,rfl⟩:=aG.1 hz;rw[o u,ah _ hz,ae]
 have q:∀n,Q (f n) n (C (f n) n)/\∀l<C (f n) n,¬Q (f n) n l:=λ n=>⟨@fP _ (λ _=>pD _) (x (f n) n),λ l
   i=> @Nat.find_min _ (λ _=>pD _) (x (f n) n) l i⟩
 have J:fI d:=λ a b he=>by
  obtain i|rfl|i:=lY a b
  . exact((q b).1 a i (he.symm.trans (o i).symm)).elim
  . rfl
  . exact((q a).1 b i (he.trans (o i).symm)).elim
 have K:∀k,∃r,d r=aF f₀ (O k):=λ k=>s0 k λ k H=>bC λ hn=>by
   have U:∀m ≤k,∃R,∀l <m,∃r <R,d r=aF f₀ (O l):=λ m=>by
    induction m with
    |zero=>exact λ _=>⟨0,λ _ i=>by omega⟩
    |succ m V=>
      intro hmk;have⟨R,W⟩:=V (by omega);have⟨r,S⟩:=H m hmk;exact⟨max R (r+1),λ l i=>(n8.1 i).elim (
       λ h1=>let⟨s,hs,es⟩:=W l h1;⟨s,by omega,es⟩) λ e=>⟨r,by omega,e▸S⟩⟩
   have⟨R,W⟩:=U k le_rfl
   obtain ek|i:=qL (not_lt.1 λ ag=>(q R).2 k ag λ j u e=>hn ⟨j,(o u).symm.trans e.symm⟩)
   . exact hn ⟨R,cA (λ m=>aF f₀ (O m)) ek⟩
   . obtain⟨r,S,er⟩:=W _ i;exact(q R).1 r S (er.symm.trans (o S).symm)
 have L:=dI 5 (dX 3 (G (dA 0 (dy 4 5 (dy 1 6 (dE 7 8).neg))) (G (dA 5 (dX 0 (dy 4 6 (dy 1 7 (dE 8 9)
   )))) (D ![5,2,4] aJ))))
 have am:a9 al (λ k=>d (aT k))∈E:=lg h d (λ n=>h.2.1 _ hX _ (hf₀r _ (aa.2 ⟨_,rfl⟩))) L
   ![al,f₀] (fC (a7 h) (fC hf₀N e0))
   λ n pn M c=>by
    rw[<-T n] at M;subst M;refine⟨λ⟨kz,t,h1,h2,h3⟩=> ?_,λ ec=>ec▸?_⟩
    . obtain⟨k,rfl⟩:=aa.1 t
      have au:Q (f n) n k:=λ j u=>(ad (B n) (ai.2 u)).1 ((ad hf₀d t).1 (h1 _ (ai.2 u)))
      have ek:k=C (f n) n:=eA
        (not_lt.1 λ i=>by
         obtain⟨jz,v,ax⟩:=h2 _ (ai.2 i);obtain⟨j,u,rfl⟩:=aG.1 v
         exact(q n).1 j u ((ad (B n) v).1 ((ad hf₀d (aa.2 ⟨_,rfl⟩)).1 ax)))
        (not_lt.1 λ i=>(q n).2 _ i au)
      exact((aX hf₀d t).2 h3).symm.trans (cA (λ m=>aF f₀ (O m)) ek)
    . have hk:=aa.2 ⟨C (f n) n,rfl⟩
      refine⟨_,hk,λ jz v=> ?_,λ lz aW=> ?_,a5 hf₀d hk⟩
      . obtain⟨j,u,rfl⟩:=aG.1 v
        exact(ad hf₀d hk).2 ((ad (B n) v).2 ((q n).1 j u))
      . obtain⟨l,i,rfl⟩:=aG.1 aW
        have⟨j,aZ⟩:=not_forall.1 ((q n).2 l i);have⟨P,A⟩:=nI.1 aZ
        exact⟨_,ai.2 P,(ad hf₀d (aa.2 ⟨l,rfl⟩)).2 ((ad (B n) (ai.2 P)).2 (cN.1 A))⟩
 exact⟨d,_,am,rfl,J,λ _=>hf₀r _ (aa.2 ⟨_,rfl⟩),λ y F=>by
  obtain⟨kz,t,rfl⟩:=hf₀on y F;obtain⟨k,rfl⟩:=aa.1 t;exact K k⟩
private def jE:Z:=a9 al λ k=>(O (aT k%2)).pair (O (aT k/2))
private lemma mM(n:N):aF jE (O n)=(O (n%2)).pair (O (n/2)):=by
 dsimp only[jE];rw[ah _ (aa.2 ⟨n,rfl⟩),ae]
private def jM:N->N×Z:= @s5 (λ _=>N×Z) λ n b=>match n with
 |0=>(0,∅)
 |k+1=>
  have c:(br k).1<k+1:=n3 (e3 (u9 _ _) (jX k));let a:=b (br k).1 c
  (a.1+1,iT ((O a.1).pair (O (br k).2)) a.2)
private lemma mo:jM 0=(0,∅):=by unfold jM;rw[s5]
private lemma mq(k:N):jM (k+1)=((jM (br k).1).1+1,iT ((O (jM (br k).1).1).pair (O (br k).2)) (jM (br
 k).1).2):=by
 unfold jM;conv_lhs=>rw[s5]
private lemma jF:∀n:N,(jM n).2∈aE (O (jM n).1) al:= @s5 (λ n=>(jM n).2∈aE (O (jM n).1) al) λ n b=>by
 cases n with
 |zero=>
  rw[mo];exact ak.2 ⟨it,λ _ h=>(nE _ h).elim⟩
 |succ k=>
  have c:(br k).1<k+1:=n3 (e3 (u9 _ _) (jX k));obtain⟨a,d⟩:=ak.1 (b _ c)
  rw[mq];refine ak.2 ⟨cj a (be _),λ z e=> ?_⟩;obtain rfl|hz':=mI.1 e
  . rw[cU a (be _)];exact aa.2 ⟨_,rfl⟩
  . rw[cK a (be _) hz'];exact d z hz'
private lemma pW(m:N)(v:N->N):∃f:N,(jM f).1=m/\(jM f).2=bp m v:=by
 induction m with
 |zero=>
  refine⟨0,by rw[mo],?_⟩
  rw[mo];exact zE λ z=>⟨λ a=>(nE _ a).elim,λ a=>by rcases bo.1 a with ⟨_,h,_⟩;exact(nE _ h).elim⟩
 |succ m i=>
  have⟨q,b,c⟩:=i;have⟨k,g⟩:=fl (q,v m);refine⟨k+1,by rw[mq,g,b],?_⟩;rw[mq,g,b,c]
  have d:av (bp m v) (O m):=ab _ _;refine bA (cj d (be _)) (ab _ _) λ z a=> ?_
  have e:z∈O (m+1):=a;conv_rhs=>dsimp only[bp];rw[ah _ e]
  obtain rfl|hz':=mI.1 a
  . rw[cU d (be _),ae]
  . rw[cK d (be _) hz'];dsimp only[bp];rw[ah _ hz']
private def nx:Z:=a9 al λ k=>(O (jM (aT k)).1).pair (jM (aT k)).2
private lemma oi{H:Z}(h:KP H):nx∈H:=by
 have J:∀n,(O (jM n).1).pair (jM n).2∈H:= @s5 (λ n=>(O (jM n).1).pair (jM n).2∈H) λ n X=>by
   cases n with
   |zero=>rw[mo];exact ba h (bL h) (bL h)
   |succ k=>
    have o:(br k).1<k+1:=n3 (e3 (u9 _ _) (jX k));have hp:=(bF h (X _ o)).2;rw[mq]
    exact ba h (bc h _) (b9 h (ba h (bc h _) (bc h _)) hp)
 have p:aq 4 (λ v=>(v 0=∅/\v 2=(∅:Z).pair ∅)\/(∃k∈v 0,v 0=iT k k/\∀i∈v 3,∀r∈i,∀d∈r,i=I k d->∃s∈d,∃q∈
   s,∃t∈d,∃x∈t,d=I q x/\∀l∈v 1,∀w∈l,∀g∈w,l=I q g->∃y∈g,∃m∈y,∃z∈g,∃u∈z,g=I m u/\∃A∈v 2,∃V∈A,∃B∈v 2,∃W
   ∈B,v 2=I V W/\V=iT m m/\W=iT (I m x) u)):=
  let K:aq 1 (λ v=>v 0=(∅:Z).pair ∅):=(bh (Q:=λ _ a b=>a=∅/\b=∅) 0
    (G (D ![1] bJ) (D ![2] bJ))).congr λ _=>
    aN.trans ⟨λ⟨_,_,e,L,M⟩=>by rw[L,M] at e;exact e,λ e=>⟨_,_,e,rfl,rfl⟩⟩
  (dZ (G (D ![0] bJ) (D ![2] K)) (ap 0 (G (D ![0,4] ck) (gZ 3 4 (gZ 1 5 (bh 2 (G (D ![9,7] ck) (D ![
   10,7,6,8] pd))))))))
 have C:av eN al:=ab _ _
 exact lg h (λ n=>(O (jM n).1).pair (jM n).2) J p ![eN] (fC (gK h) e0) λ n pn P c=>by
   subst P;have E:av (a9 (O n) λ k=>(O (jM (aT k)).1).pair (jM (aT k)).2) (O n):=ab _ _;cases n with
   |zero=>
    rw[mo];constructor
    . rintro(⟨_,rfl⟩|⟨_,hk,_⟩);· rfl
      . exact(nE _ hk).elim
    . rintro rfl;exact oI ⟨rfl,rfl⟩
   |succ k=>
    have R:O (k+1)≠∅:=λ e=>by cases ao (show O (k+1)=O 0 from e)
    have o:(br k).1<k+1:=n3 (e3 (u9 _ _) (jX k))
    have F:aF (a9 (O (k+1)) λ j=>(O (jM (aT j)).1).pair (jM (aT j)).2) (O (br k).1)=(O (jM (br k).1
     ).1).pair (jM (br k).1).2:=by
      rw[ah _ (ai.2 o),ae]
    rw[mq];constructor
    . rintro(⟨hc,_⟩|⟨kz,S,T,U⟩)
      . exact(R hc).elim
      . obtain⟨k',_,rfl⟩:=aG.1 S
        cases ao (show O (k+1)=O (k'+1) from T);have L:=(dm (f:=eN) C (aa.2 ⟨k,rfl⟩) (jY k)).1 U
        have M:=(dm E (ai.2 o) F).1 L;obtain⟨_,_,rfl,rfl,rfl⟩:=aN.1 M;rfl
    . rintro rfl;refine oR ⟨O k,ai.2 (n4 k),rfl,?_⟩
      refine(dm C (aa.2 ⟨k,rfl⟩) (jY k)).2 ?_;refine(dm E (ai.2 o) F).2 ?_
      exact aN.2 ⟨_,_,rfl,rfl,rfl⟩
private lemma sF(n:N):aF fG (O n)=cY (ix n):=by dsimp only[fG];rw[ah _ (aa.2 ⟨n,rfl⟩),ae]
private lemma tb(n:N):aF nx (O n)=(O (jM n).1).pair (jM n).2:=by
 dsimp only[nx];rw[ah _ (aa.2 ⟨n,rfl⟩),ae]
private def qY(a b:SF):SetFormula:= .conj (f6 a b) (f6 b a)
private lemma mN{M env a b}:(qY a b).Eval M env↔(a.Eval M env↔b.Eval M env):=by
 unfold qY;rw[sV,cc,cc,<-iff_def]
private lemma l6{A:Type*}{E:A->A->Prop}{v a b}:a8 E v (qY a b)↔(a8 E v a↔a8 E v b):=by
 unfold qY;rw[a8,bB,bB,<-iff_def]
private def rW:SetFormula:= .all 0 (.all 1 (f6 (.all 2 (qY (.mem 2 0) (.mem 2 1))) (.eq 0 1)))
private lemma qo{M:Z}(h:KP M)(env:N->Z):rW.Eval M env:=by
 intro x hx y hy;rw[cc];intro a;have d:∀z,z∈x↔z∈y:=λ z=>⟨λ b=>(mN.1 (a z (h.2.1 x hx z b))).1 b,λ c
  =>(mN.1 (a z (h.2.1 y hy z c))).2 c⟩;exact zE d
private lemma kg(b:Y):an b∈cL (oS b):=by
 have sub:∀c:Y,an c⊆cL c:=λ d=>wellFounded_lt.induction (C:=λ c=>an c⊆cL c) d λ c r z s=>by
    obtain⟨e,l,rfl⟩:=(ar c z).1 s;have m:=r e l
    have o:an e∈cL (oS e):=by
     rw[aP];have⟨⟨p,_,a⟩⟩:=kI;refine dJ.2 ⟨m,p,[],λ _ h=>(lN h).elim,λ w f=>⟨λ g=> ?_,λ i=> ?_⟩⟩
     . obtain⟨j,_,rfl⟩:=(ar e w).1 g
       exact(a _ (aH e) _ λ k q=>by cases k with|zero=>exact f|succ _=>omega).2 (b5 j)
     . have t:fR w:=(a _ (aH e) _ λ k q=>by cases k with|zero=>exact f|succ _=>omega).1 i
       obtain⟨j,rfl⟩:=(dU w).1 t;exact aj.2 (gp e j f)
    exact ay (sO l) o
 rw[aP];have⟨⟨p,_,a⟩⟩:=kI;refine dJ.2 ⟨sub b,p,[],λ _ h=>(lN h).elim,λ w f=>⟨λ g=> ?_,λ i=> ?_⟩⟩
 . obtain⟨j,_,rfl⟩:=(ar b w).1 g
   exact(a _ (aH b) _ λ k q=>by cases k with|zero=>exact f|succ _=>omega).2 (b5 j)
 . obtain⟨j,rfl⟩:=(dU w).1 ((a _ (aH b) _ λ k q=>by cases k with|zero=>exact f|succ _=>omega).1 i)
   exact aj.2 (gp b j f)
private def nO(m:N)(a:SF):SetFormula:= .all (m+1) (jQ (m+2) (.all 0 (qY (.mem 0 (m+2)) (.conj (.mem
 0 (m+1)) a))))
private def nS(m:N)(a:SF):SetFormula:= .all (m+2) (f6 (.all 0 (f6 (.mem 0 (m+2)) (jQ 1 a))) (jQ (m+3
 ) (.all 0 (f6 (.mem 0 (m+2)) (jQ 1 (.conj (.mem 1 (m+3)) a))))))
private lemma qq{M:Z}(h:KP M){m:N}{c:SF}(i:c.IsDelta0)(j:co c<m)(env:N->Z)(d:∀k,env k∈M):(nO m c
  ).Eval M env:=by
 have l:=bq j;intro a ha;rw[dd];let b:=uP env (m+1) a
 refine⟨a.sep λ x=>c.Eval M (uP b 0 x),h.2.2.2.2.2.1 c i b (λ k=>by
   dsimp only[b];by_cases f:k=m+1;rw[f,uS];exact ha;rw[uN f];exact d k) a ha,λ x _=>mN.2 ?_⟩
 have o:uP (uP b (m+2) (a.sep λ x=>c.Eval M (uP b 0 x))) 0 x (m+2)=a.sep λ x=>c.Eval M (uP b 0 x):=
  by
  rw[uN (by omega),uS]
 have p:uP (uP b (m+2) (a.sep λ x=>c.Eval M (uP b 0 x))) 0 x (m+1)=a:=by
  rw[uN (by omega),uN (by omega)];exact uS (m+1) a env
 have g:uP (uP b (m+2) (a.sep λ x=>c.Eval M (uP b 0 x))) 0 x 0=x:=by simp
 have q:=bH (M:=M) c
  (e₁:=uP (uP b (m+2) (a.sep λ x=>c.Eval M (uP b 0 x))) 0 x)
  (e₂:=uP b 0 x) λ k f=>by
   by_cases e:k=0
   . subst e;simp
   . simp only[uN e]
     exact uN (by omega) _ _
 dsimp only[sV];rw[g,p,o,q,mS]
private lemma qt{M:Z}(h:KP M){m:N}{e:SF}(t:e.IsDelta0)(u:co e<m)(env:N->Z)(f:∀k,env k∈M):(nS m e
  ).Eval M env:=by
 have v:=bq u;intro a ha;rw[cc];intro g;rw[dd];let c:=uP env (m+2) a
 have hall':∀x∈a,∃y∈M,e.Eval M (uP (uP c 0 x) 1 y):=by
   intro x s
   have w:=(cc.1 (g x (h.2.1 a ha x s))) (by
     change uP c 0 x 0∈uP c 0 x (m+2);rw[uS,uN (by omega)];simpa[c] using s)
   exact(dd.1 w)
 have⟨b,i,j⟩:=h.2.2.2.2.2.2 e t c (λ k=>by
   dsimp only[c];by_cases q:k=m+2;rw[q,uS];exact ha;rw[uN q];exact f k) a ha hall'
 refine⟨b,i,λ x _=>cc.2 λ d=>dd.2 ?_⟩
 have hxa':x∈a:=by
   change uP (uP c (m+3) b) 0 x 0∈uP (uP c (m+3) b) 0 x (m+2) at d
   rw[uS,uN (by omega),uN (by omega)] at d;simpa[c] using d
 have⟨y,l,r⟩:=j x hxa';refine⟨y,h.2.1 b i y l,?_,?_⟩
 . dsimp only[sV]
   rw[uS,uN (by omega),uN (by omega),uS];exact l
 . refine(bH e λ k q=> ?_).2 r
   by_cases o:k=1
   . subst o;simp
   . by_cases p:k=0
     . subst p;simp
     . simp only[uN o,uN p]
       exact uN (by omega) _ _
private def rE(a b:Z):Z:=(O 2).pair ((O 3).pair (a.pair (I (O 2) b)))
private def uo(a b:Z):Z:=(O 3).pair (I (rE a b) (rE b a))
private def tW(i a:Z):Z:=(O 2).pair ((O 4).pair (i.pair (I (O 2) a)))
private def tD(a c b:Z):Z:=(O 4).pair (a.pair (tW c ((O 4).pair ((O 0).pair (uo ((O 0).pair (I (O 0)
 c)) ((O 3).pair (((O 0).pair (I (O 0) a)).pair b)))))))
private def tE(d e c:Z):Z:=
 let a:=O 0;let b:=O 1;
 (O 4).pair (d.pair (rE ((O 4).pair (a.pair (rE (I a (I a d)) (tW b c)))) (tW e ((O 4).pair (a.pair
  (rE (I a (I a d)) (tW b ((O 3).pair ((I a (I b e)).pair c)))))))))
private def sH{n:N}{f g:(F0 n->Z)->Z}(h:aq (n+1) (λ v=>v 0=f (λ k=>v k.succ)))(i:aq (n+1) (λ v=>v 0=
 g (λ k=>v k.succ))):aq (n+1) (λ v=>v 0=(f (λ k=>v k.succ)).pair (g (λ k=>v k.succ))):=
 let c:F0 (n+1)->F0 (n+3):=fC (kS (fL (n+1))) λ k=>k.succ.castSucc.castSucc
 let d:F0 (n+1)->F0 (n+3):=fC (fL (n+2)) λ k=>k.succ.castSucc.castSucc
 (bh (Q:=λ v a b=>a=f (λ k=>v k.succ)/\b=g (λ k=>v k.succ)) 0 (G ((h.comp c).congr λ w=>by
   dsimp only[fO,c,qD,qF];rfl) ((i.comp d).congr λ w=>by dsimp only[fO,d,qD,qF];rfl))).congr λ v=>by
  rw[aN];constructor
  . rintro⟨a,b,e,j,l⟩
    have ha':a=f (λ k=>v k.succ):=j;have hb':b=g (λ k=>v k.succ):=l;exact ha'▸hb'▸e
  . intro e;exact⟨_,_,e,rfl,rfl⟩
private def j9(n:N)(f:(F0 n->Z)->Z):Type:=aq (n+1) (λ v=>v 0=f (λ k=>v k.succ))
private def eO{n:N}{f g:(F0 n->Z)->Z}(a:j9 n f)(b:j9 n g):j9 n (λ u=>(I (f u) (g u))):=sH a b
private def fr{n:N}(t:N):j9 n (λ _=>O t):=(dT (t) 0)
private def ms{n:N}(i:F0 n):j9 n (λ u=>u i):=dE 0 i.succ
private def nB{n:N}{f g:(F0 n->Z)->Z}(a:j9 n f)(b:j9 n g):j9 n (λ u=>rE (f u) (g u)):=eO (fr (n:=n)
 2) (eO (fr (n:=n) 3) (eO a (eO (fr (n:=n) 2) b)))
private def tX{n:N}{f g:(F0 n->Z)->Z}(a:j9 n f)(b:j9 n g):j9 n (λ u=>uo (f u) (g u)):=eO (fr (n:=n)
 3) (eO (nB a b) (nB b a))
private def qz{n:N}{a b:(F0 n->Z)->Z}(c:j9 n a)(d:j9 n b):j9 n (λ u=>tW (a u) (b u)):=eO (fr (n:=n)
 2) (eO (fr (n:=n) 4) (eO c (eO (fr (n:=n) 2) d)))
private def rX:=dI 4 (let a:=fr (n:=3) 0;let d:=fr (n:=3) 3
 let b:=fr (n:=3) 4;let c:=ms (n:=3) 0;let e:=ms (n:=3) 1;let f:=ms (n:=3) 2
 eO b (eO c (qz e (eO b (eO a (tX (eO a (eO a e)) (eO d (eO (eO a (eO a c)) f))))))))
private def rY:=dI 4 (let a:=fr (n:=3) 0;let c:=fr (n:=3) 1
 let e:=fr (n:=3) 3;let d:=fr (n:=3) 4;let f:=ms (n:=3) 0;let g:=ms (n:=3) 1;let h:=ms (n:=3) 2
 let b:=eO a (eO a f)
 eO d (eO f (nB (eO d (eO a (nB b (qz c h)))) (qz g (eO d (eO a (nB b (qz c (eO e (eO (eO a (eO c g)
  ) h))))))))))
private def iG(p:N):SetFormula:=ix (br p).1
private def gF(p:N):N:=(jM (br p).2).1
private def eh(p:N):Z:=(jM (br p).2).2
private def td(p k:N):N:= @dite _ (k< gF p) (pD _) (λ _=>aT (aF (eh p) (O k))) (λ _=>0)
private def oj(a:SF)(m:N)(v:N->N):N:=
 let b:=cH (ii a);
 let c:=cH (pW m v);
 cH (fl (b,c))
private lemma ft(a:SF)(m:N)(v:N->N):iG (oj a m v)=a/\gF (oj a m v)=m/\eh (oj a m v)=bp m v:=by
 have b:=cS (fl
  (cH (ii a),cH (pW m v)))
 have d:=cS (ii a);have c:=cS (pW m v)
 exact⟨by
  unfold iG oj;rw[b];exact d,
  by unfold gF oj;rw[b];exact c.1,
  by unfold eh oj;rw[b];exact c.2⟩
private lemma ju{a:SF}{m:N}{v:N->N}{k}(b:k<m):aF (eh (oj a m v)) (O k)=O (v k):=by
 rw[(ft a m v).2.2];dsimp only[bp];rw[ah _ (ai.2 b),ae]
private def tY{n:N}(t x y f:F0 n){R:(F0 n->Z)->Z->Z->Z->Prop}(B:aq (n+3) (λ w=>R (λ k=>w (kS (kS (kS
  k)))) (w (kS (kS (fL n)))) (w (kS (fL (n+1)))) (w (fL (n+2))))):aq n (λ v=>∀g∈v t,∀j∈g,∀a∈j,g=I (v
  f) a->∃l∈a,∃z∈l,∃o∈a,∃A∈o,a=I z A/\∀h∈v x,∀p∈h,∀c∈p,h=I z c->∀i∈v y,∀q∈i,∀b∈q,i=I A b->∃r∈b,∃m∈r,∃
  s∈b,∃u∈s,b=I m u/\R v c m u):=
 let d:F0 (n+3)->F0 (n+5):=fJ (fL (n+4))
  (fJ (kS (fL (n+3))) (fJ (kS (kS (fL (n+2)))) λ k=>(kS (kS (kS k))).castSucc.castSucc))
 gZ t f (aB (kS (kS x)) (kS (fL n)) (gZ (kS (kS (kS y))) (kS (fL (n+1))) ((B.comp d).congr λ w=>by
   have e:(λ k:F0 n=>(w∘d) (kS (kS (kS k))))=λ k=>w (kS (kS (kS k))).castSucc.castSucc:=by
    funext k;simp only[fO,d,lC]
   simp only[e];simp only[fO,d,lL,lC])))
private lemma cQ(p:N){R:Z->Z->Z->Prop}:(∀d∈eN,∀g∈d,∀a∈g,d=I (O p) a->∃h∈a,∃t∈h,∃i∈a,∃v∈i,a=I t v/\∀e
  ∈fG,∀j∈e,∀c∈j,e=I t c->∀f∈nx,∀k∈f,∀b∈k,f=I v b->∃l∈b,∃m∈l,∃o∈b,∃u∈o,b=I m u/\R c m u)↔R (cY (iG p)
  ) (O (gF p)) (eh p):=by
 have q:av eN al:=ab _ _;have r:av fG al:=ab _ _;have s:av nx al:=ab _ _;rw[dm q (aa.2 ⟨p,rfl⟩) (jY
   p),ad r (aa.2 ⟨(br p).1,rfl⟩),sF,dm s (aa.2 ⟨(br p).2,rfl⟩) (tb (br p).2)];rfl
private def tF{n:N}(c m d:F0 n){R:(F0 n->Z)->Z->Z->Prop}(p:aq (n+2) (λ w=>R (λ k=>w (kS (kS k))) (w
  (kS (fL n))) (w (fL (n+1))))):aq n (λ v=>∀f∈v c,∀h∈f,∀o∈h,f=I (v d) o->∀g∈v m,∀i∈g,∀a∈i,g=I o a->∃
  j∈a,∃t∈j,∃l∈a,∃w∈l,a=I t w/\R v t w):=
 let b:F0 (n+2)->F0 (n+3):=fJ (fL (n+2))
  (fJ (kS (fL (n+1))) λ k=>(kS (kS (kS k))))
 aB c d (gZ (kS m) (fL n) ((p.comp b).congr λ w=>by
  have e:(λ k:F0 n=>(w∘b) (kS (kS k)))=λ k=>w (kS (kS (kS k))):=by
   funext k;simp only[fO,b,lC]
  simp only[e];simp only[fO,b,lL,lC]))
private lemma ct{n p:N}(l:p<n)(b:N->N){R:Z->Z->Prop}:(∀c∈bp n b,∀e∈c,∀m∈e,c=I (O p) m->∀d∈jE,∀f∈d,∀a
  ∈f,d=I m a->∃g∈a,∃t∈g,∃h∈a,∃w∈h,a=I t w/\R t w)↔R (O (b p%2)) (O (b p/2)):=by
 have i:av (bp n b) (O n):=ab _ _;have j:av jE al:=ab _ _
 have k:aF (bp n b) (O p)=O (b p):=by
  dsimp only[bp];rw[ah _ (ai.2 l),ae]
 rw[ad i (ai.2 l),k,dm j (aa.2 ⟨b p,rfl⟩) (mM (b p))]
private lemma jv{f A B:Z}(e:av f A)(g:av f B):A=B:=zE λ x=>⟨λ b=>by
  obtain⟨p,c,_,_,_,_,rfl⟩:=e.2.1 x b;obtain⟨_,_,h,a,_,_,d⟩:=g.1 _ c;exact(pI.1 d).1.symm▸a,
 λ b=>by
  obtain⟨p,c,_,_,_,_,rfl⟩:=g.2.1 x b;obtain⟨_,_,h,a,_,_,d⟩:=e.1 _ c;exact(pI.1 d).1.symm▸a⟩
private def jm(e:N->Z)(f:L0 SF)(n:N)(b:N->N):Prop:=
 let t (p:N):Prop:=b p%2=1;
 let w (p:N):N:=b p/2;
 (∀p <n,∀r <n,iG p=iG r->gF p=gF r->eh p=eh r->(t p↔t r))/\
 (∀p<n,∀r<n,∀i< gF p,∀j< gF p,iG p= .mem i j->iG r= .mem 0 1->1< gF r->aF (eh r) (O 0)=aF (eh p) (O
  i)->aF (eh r) (O 1)=aF (eh p) (O j)->(t p↔t r))/\
 (∀p <n,∀i < gF p,∀j < gF p,iG p= .eq i j->(t p↔aF (eh p) (O i)=aF (eh p) (O j)))/\
 (∀p<n,∀i< gF p,∀j< gF p,iG p= .mem i j->aT (aF (eh p) (O j))%2=0->(t p↔aT (aF (eh p) (O i))%2=0/\e
  (aT (aF (eh p) (O i))/2)∈e (aT (aF (eh p) (O j))/2)))/\
 (∀p <n,∀r <n,iG p= .neg (iG r)->gF p=gF r->eh p=eh r->(t p↔¬t r))/\
 (∀p<n,∀a<n,∀c<n,iG p= .conj (iG a) (iG c)->gF p=gF a->gF p=gF c->eh p=eh a->eh p=eh c->(t p↔t a/\t
  c))/\
 (∀p<n,∀r<n,∀i< gF p,iG p= .all i (iG r)->gF p=gF r->((gc (O (gF p)) (eh p) (O i) (aF (eh r) (O i))
  (eh r)->t p->t r)/\(gc (O (gF p)) (eh p) (O i) (O (w p)) (eh r)->¬t p->¬t r)))/\
 (∀p<n,(iG p∈f->t p)/\(∀k,k+2< gF p->∀d:SF,d.IsDelta0->co d<k->iG p=nO k d->t p)/\(∀k,k+3< gF p->∀d:
  SF,d.IsDelta0->co d<k->iG p=nS k d->t p))
private def da{n:N}(b:F0 n){Q:(F0 (n+1)->Z)->Prop}(a:aq (n+1) Q):aq n (λ v=>∀x∈v b,Q (fK v x)):=dA b
  a
private def fM{n:N}(r s t d:F0 n){R:(F0 (n+3)->Z)->Prop}(z:aq (n+3) R):aq n (λ v=>∀e∈v r,∀h∈e,∀a∈h,e
  =I (v d) a->∃i∈a,∃x∈i,∃j∈a,∃y∈j,a=I x y/\∀f∈v s,∀l∈f,∀c∈l,f=I x c->∀g∈v t,∀o∈g,∀b∈o,g=I y b->∃p∈b,
  ∃m∈p,∃q∈b,∃u∈q,b=I m u/\R (fK (fK (fK v c) m) u)):=tY (R:=λ v c m u=>R (fK (fK (fK v c) m) u)) r s
  t d (z.congr λ w=>iE (cA R (funext (fJ (by simp) (fJ (by simp) (fJ (by simp) λ k=>by simp))))))
private def eV{n:N}(b j c:F0 n){R:(F0 (n+2)->Z)->Prop}(m:aq (n+2) R):aq n (λ v=>∀d∈v b,∀f∈d,∀l∈f,d=I
  (v c) l->∀e∈v j,∀g∈e,∀a∈g,e=I l a->∃h∈a,∃t∈h,∃i∈a,∃w∈i,a=I t w/\R (fK (fK v t) w)):=tF (R:=λ v t w
  =>R (fK (fK v t) w)) b j c (m.congr λ w=>iE (cA R (funext (fJ (by simp) (fJ (by simp) λ k=>by simp
  )))))
private lemma pv{N_:Z}(h:KP N_)(J:N->Z)(fe:Z)(ca:fe∈N_)(cb:fe=a9 al λ k=>J (aT k))(X:L0 SF):(dK al
  ).sep (λ s=>∃(n:N) (b:N->N),s=bp n b/\jm J X n b)∈N_:=by
 let W:Z:=X.foldr (λ φ dj=>iT (cY φ) dj) ∅
 have aW:W∈N_:=by
  dsimp only[W];induction X with
  |nil=>exact bL h
  |cons φ l ih=>exact b9 h (gU h φ) ih
 have L:∀φ:SF,cY φ∈W↔φ∈X:=λ φ=>by
  dsimp only[W];clear aW;induction X with
  |nil=>simp
  |cons ψ l ih=>
   simp only[List.foldr_cons,mI,eU.eq_iff,lK,ih]
 have ac:aq 10 _:=da (9:F0 10) (da (9:F0 11) (fM (2:F0 12) 3 4 10 (fM 2 3 4 11
   (eV 0 5 10 (eV 0 5 11 ((G (dE 12 15) (G (dE 13 16) (dE 14 17))).imp (((dT (1) 18)).iff ((dT (1)
    20)))))))))
 have af:aq 10 _:=da (9:F0 10) (da (9:F0 11) (fM (2:F0 12) 3 4 10 (fM 2 3 4 11
   (eV 0 5 10 (eV 0 5 11 (da 13 (da 13 (da 16 (da 16 ((G ((dT (0) 24)) (G ((dT (1) 25)) (G ((((gY 0
    ).comp ![12,22,23]).congr λ _=>iR)) (G ((((gY 0).comp ![15,24,25]).congr λ _=>iR)) (G (dy 17 24
    (dy 14 22 (dE 26 27))) (dy 17 25 (dy 14 23 (dE 26 27)))))))).imp (((dT (1) 18)).iff ((dT (1) 20)
    ))))))))))))
 have d3:aq 10 _:=da (9:F0 10) (fM (2:F0 11) 3 4 10 (eV 0 5 10
   (da 12 (da 12 (((((gY 1).comp ![11,16,17]).congr λ _=>iR)).imp (((dT (1) 14)).iff (dy 13 16 (dy
    13 17 (dE 18 19)))))))))
 have d4:aq 10 _:=da (9:F0 10) (fM (2:F0 11) 3 4 10 (eV 0 5 10
   (da 12 (da 12 (((((gY 0).comp ![11,16,17]).congr λ _=>iR)).imp (dy 13 16 (dy 13 17 (nf 5 18 (nf 5
    19 (((dT (0) 22)).imp (((dT (1) 14)).iff (G ((dT (0) 20)) (dy 6 21 (dy 6 23 (dM 24 25)))))))))))
    ))))
 have d5:aq 10 _:=da (9:F0 10) (da (9:F0 11) (fM (2:F0 12) 3 4 10 (fM 2 3 4 11
   (eV 0 5 10 (eV 0 5 11 ((G ((((ry 2).comp ![12,15]).congr λ _=>iR)) (G (dE 13 16) (dE 14 17))).imp
    (((dT (1) 18)).iff (((dT (1) 20)).neg))))))))
 have d6:aq 10 _:=da (9:F0 10) (da (9:F0 11) (da (9:F0 12)
   (fM (2:F0 13) 3 4 10 (fM 2 3 4 11 (fM 2 3 4 12 (eV 0 5 10 (eV 0 5 11 (eV 0 5 12 ((G ((((gY 3
    ).comp ![13,16,19]).congr λ _=>iR)) (G (dE 14 17) (G (dE 14 20) (G (dE 15 18) (dE 15 21))))).imp
    (((dT (1) 22)).iff (G ((dT (1) 24)) ((dT (1) 26)))))))))))))
 have d7:aq 10 _:=da (9:F0 10) (da (9:F0 11) (fM (2:F0 12) 3 4 10 (fM 2 3 4 11
   (eV 0 5 10 (eV 0 5 11 (da 13 ((G ((((gY 4).comp ![12,22,15]).congr λ _=>iR)) (dE 13 16)).imp (G (
    (dy 17 22 (D ![13,14,22,23,17] jh)).imp (((dT (1) 18)).imp ((dT (1) 20)))) ((D ![13,14,22,19,17]
    jh).imp ((((dT (1) 18)).neg).imp (((dT (1) 20)).neg)))))))))))
 have d8:aq 10 _:=da (9:F0 10) (fM (2:F0 11) 3 4 10 (eV 0 5 10
   (G ((dM 11 8).imp ((dT (1) 14))) (G (da 12 (da 12 (da 12 ((G (D ![17,16] ck) (D ![18,17] ck)).imp
    (dy 7 16 (da 19 ((D ![11,17,18,20] rX).imp ((dT (1) 14))))))))) (da 12 (da 12 (da 12 (da 12 ((G
    (D ![17,16] ck) (G (D ![18,17] ck) (D ![19,18] ck))).imp (dy 7 16 (da 20 ((D ![11,18,19,21] rY
    ).imp ((dT (1) 14))))))))))))))
 let a2:aq 9 _:=dX 1 (G (D ![0,9] cM) (G ac (G af (G d3 (G d4 (G d5 (G d6 (G d7 d8))))))))
 have a3:av fe al:=cb▸ab _ _
 have R:∀r,aF fe (O r)=J r:=λ r=>by
  rw[cb,ah _ (aa.2 ⟨r,rfl⟩),ae]
 have ag:av jE al:=ab _ _;have am:av sB al:=ab _ _
 have B:∀k,aF sB (O k)=iZ k:=λ k=>by
  dsimp only[sB];rw[ah _ (aa.2 ⟨k,rfl⟩),ae]
 have w:∀p,av (eh p) (O (gF p)):=λ p=>(ak.1 (jF (br p).2)).1
 have C:∀p k,k< gF p->aF (eh p) (O k)∈al:=λ p k T=>(ak.1 (jF (br p).2)).2 _ (ai.2 T)
 have K:∀p k,k< gF p->aF jE (aF (eh p) (O k))=(O (aT (aF (eh p) (O k))%2)).pair (O (aT (aF (eh p) (O
   k))/2)):=λ p k T=>by
  have⟨m,hm⟩:=aa.1 (C p k T);rw[hm,ae,mM]
 have bn:∀z:Z,(∃m,z=O m)->z=O (aT z):=by
  rintro _ ⟨m,rfl⟩;rw[ae]
 let _:=bn
 exact bD h a2 ![al,eN,fG,nx,jE,fe,sB,W] (fC (a7 h) (fC (gK h) (fC (jg h) (fC (oi h) (fC (kR h) (fC
  ca (fC (rU h) (fC aW e0)))))))) (fW h (a7 h)) λ s hs=>by
   have⟨n,du⟩:=cx.1 hs;have⟨dz,dC⟩:=ak.1 du;let b (k:N):N:=aT (aF s (O k))
   have es:s=bp n b:=bA dz (ab _ _) λ z hz=>by
     obtain⟨k,eG,rfl⟩:=aG.1 hz;dsimp only[bp,b];rw[ah _ hz,ae]
     obtain⟨m,hm⟩:=aa.1 (dC _ hz);rw[hm,ae]
   have P:∀{n':N} {b':N->N},bp n b=bp n' b'->(jm J X n b↔jm J X n' b'):=λ{n' b'} he=>by
     have d1_':av (bp n b) (O n):=ab _ _;have d2_':av (bp n' b') (O n'):=ab _ _;rw[<-he] at d2_'
     have en:n=n':=ao (jv d1_' d2_');subst en
     have S:∀k <n,b k=b' k:=λ k T=>by
       have hk':=ai.2 T;have e:=cA (λ f=>aF f (O k)) he;dsimp only[bp] at e
       rw[ah _ hk',ah _ hk',ae] at e;exact ao e
     unfold jm
     refine aC (f2 λ p g=>f2 λ r v=>by simp[S p g,S r v]) (aC (f2 λ p g=>f2 λ r v=>by
       simp[S p g,S r v])
        (aC (f2 λ p g=>by simp[S p g]) (aC (f2 λ p g=>by simp[S p g])
           (aC (f2 λ p g=>f2 λ r v=>by simp[S p g,S r v]) (aC (f2 λ p g=>f2 λ r1 dF=>
             f2 λ r2 dG=>by simp[S p g,S r1 dF,S r2 dG])
            (aC (f2 λ p g=>f2 λ r v=>by simp[S p g,S r v]) (f2 λ p g=>by simp[S p g])))))))
   have cf:(∃n' b',s=bp n' b'/\jm J X n' b')↔jm J X n b:=⟨λ⟨_,_,he,hh⟩=>(P (es.symm.trans he)).2 hh,
     λ hh=>⟨n,b,es,hh⟩⟩;rw[cf,es];have o:∀{k:N},O k=O 1↔k=1:=ao.eq_iff
   have U:∀{k:N},O k=O 0↔k=0:=ao.eq_iff;have cg:av (bp n b) (O n):=ab _ _
   have d:∀{M:N} {Q:Z->Prop},(∀z∈O M,Q z)↔(∀k <M,Q (O k)):=⟨λ H k T=>H _ (ai.2 T),λ H z hz=>by
     rcases aG.1 hz with ⟨k,T,rfl⟩;exact H k T⟩
   clear ac af d3 d4 d5 d6 d7 d8 a2 P cf;have ch:∀p i j,(∀q∈fe,∀u∈q,∀y∈u,q=(O (aT (aF (eh p) (O i))/
    2)).pair y->∀ci∈fe,∀dQ∈ci,∀y2∈dQ,ci=(O (aT (aF (eh p) (O j))/2)).pair y2->y∈y2)↔J (aT (aF (eh p)
    (O i))/2)∈J (aT (aF (eh p) (O j))/2):=λ p i j=>(ad a3 (aa.2 ⟨_,rfl⟩)).trans
       (by rw[R,ad a3 (aa.2 ⟨_,rfl⟩),R])
   have t:∀{a b},cY a=cY b↔a=b:=eU.eq_iff;have x:∀{a b},O a=O b↔a=b:=ao.eq_iff
   refine⟨λ⟨dS,c2,c3,c4,c5,c6,c7,c8⟩=>⟨_,aa.2 ⟨n,rfl⟩,cg,?_,?_,?_,?_,?_,?_,?_,?_⟩,λ⟨nz,_,d0,ac,af,d3
    ,d4,d5,d6,d7,d8⟩=> ?_⟩
   . exact d.2 λ p g=>d.2 λ r v=>(cQ p).2 ((cQ r).2 ((ct g b).2 ((ct v b).2 λ⟨ef,V,et⟩=>o.trans ((dS
     p g r v (t.1 ef) (x.1 V) et).trans o.symm))))
   . refine d.2 λ p g=>d.2 λ r v=>(cQ p).2 ((cQ r).2 ((ct g b).2 ((ct v b).2 (d.2 λ i A=>d.2 λ j F=>
     λ _ z0 _ z1 ⟨bM,e1,E,er,a0_,a1⟩=> ?_))))
     subst bM e1;exact(o.trans (iW (c2 p g r v i A j F (t.1 E) (t.1 er) (ai.1 z1) ((ad (w p) (ai.2 A
      )).1 ((ad (w r) z0).1 a0_)) ((ad (w p) (ai.2 F)).1 ((ad (w r) z1).1 a1))) o.symm))
   . refine d.2 λ p g=>(cQ p).2 ((ct g b).2 ?_);exact d.2 λ i A=>d.2 λ j F=>λ E=>by
       simpa[o,ad (w p) (ai.2 A),ad (w p) (ai.2 F)] using c3 p g i A j F (t.1 E)
   . refine d.2 λ p g=>(cQ p).2 ((ct g b).2 ?_);exact d.2 λ i A=>d.2 λ j F=>λ E=>(ad (w p) (ai.2 A)
     ).2 ((ad (w p) (ai.2 F)).2 ((dm ag (C p i A) (K p i A)).2 ((dm ag (C p j F) (K p j F)).2 λ ev=>
     o.trans ((c4 p g i A j F (t.1 E) (U.1 ev)).trans (aC U.symm (ch p i j).symm)))))
   . exact d.2 λ p g=>d.2 λ r v=>(cQ p).2 ((cQ r).2 ((ct g b).2 ((ct v b).2 λ⟨E,V,et⟩=>o.trans ((c5
     p g r v (t.1 E) (x.1 V) et).trans (nC o.symm)))))
   . exact d.2 λ p g=>d.2 λ r1 h1=>d.2 λ r2 h2=>(cQ p).2 ((cQ r1).2 ((cQ r2).2 ((ct g b).2 ((ct h1 b
     ).2 ((ct h2 b).2 λ⟨E,bW,b1,t1,t2⟩=>o.trans ((c6 p g r1 h1 r2 h2 (t.1 E) (x.1 bW) (x.1 b1) t1 t2
     ).trans (aC o.symm o.symm)))))))
   . exact d.2 λ p g=>d.2 λ r v=>(cQ p).2 ((cQ r).2 ((ct g b).2 ((ct v b).2 (d.2 λ i A=>λ⟨E,V⟩=>by
        simpa[o,U,ad (w r) (ai.2 (x.1 V▸A))] using c7 p g r v i A (t.1 E) (x.1 V)))))
   . refine d.2 λ p g=>(cQ p).2 ((ct g b).2 ?_);refine⟨λ m=>o.2 ((c8 p g).1 ((L _).1 m)),d.2 λ k _=>
     d.2 λ k1 _=>d.2 λ k2 h2=>λ⟨e1,e2⟩=> ?_,d.2 λ k _=>d.2 λ k1 _=>d.2 λ k2 _=>d.2 λ k3 h3=>λ⟨e1,e2,
     ew⟩=> ?_⟩
     . cases x.1 (show O k1=O (k+1) from e1)
       cases x.1 (show O k2=O (k+2) from e2);refine(ad am (aa.2 ⟨k,rfl⟩)).2 ?_;rw[B k]
       rintro _ m es;obtain⟨ψ,hd,v,rfl⟩:=eH.1 m;exact o.2 ((c8 p g).2.1 k h2 ψ hd v (t.1 es))
     . cases x.1 (show O k1=O (k+1) from e1)
       cases x.1 (show O k2=O (k+2) from e2);cases x.1 (show O k3=O (k+3) from ew)
       refine(ad am (aa.2 ⟨k,rfl⟩)).2 ?_;rw[B k];rintro _ m ec;obtain⟨ψ,hd,v,rfl⟩:=eH.1 m
       exact o.2 ((c8 p g).2.2 k h3 ψ hd v (t.1 ec))
   . cases jv d0 cg
     have cs:∀{a c:N},(O a=O 1↔O c=O 1)->(a=1↔c=1):=λ H=>o.symm.trans (H.trans o)
     refine⟨λ p g r v ef V et=>cs (((ct v b).1 ((ct g b).1 ((cQ r).1 ((cQ p).1 (d.1 (d.1 ac p g) r v
      ))))) ⟨t.2 ef,x.2 V,et⟩),λ p g r v i A j F E er r1 bM e1=>by
        have z0:O 0∈O (gF r):=ai.2 (by omega);have z1:=ai.2 r1
        exact cs (d.1 (d.1 (((ct v b).1 ((ct g b).1 ((cQ r).1 ((cQ p).1 (d.1 (d.1 af p g) r v))))))
         i A) j F _ z0 _ z1 ⟨rfl,rfl,t.2 E,t.2 er,(ad (w r) z0).2 ((ad (w p) (ai.2 A)).2 bM),(ad (w
         r) z1).2 ((ad (w p) (ai.2 F)).2 e1)⟩),
       λ p g i A j F E=>by
        simpa[o,ad (w p) (ai.2 A),ad (w p) (ai.2 F)] using d.1 (d.1 (((ct g b).1 ((cQ p).1 (d.1 d3 p
         g)))) i A) j F (t.2 E),
       λ p g i A j F E ev=>o.symm.trans (((dm ag (C p j F) (K p j F)).1 ((dm ag (C p i A) (K p i A)
        ).1 ((ad (w p) (ai.2 F)).1 ((ad (w p) (ai.2 A)).1 (d.1 (d.1 (((ct g b).1 ((cQ p).1 (d.1 d4 p
        g)))) i A) j F (t.2 E))))) (U.2 ev)).trans (aC U (ch p i j))),
       λ p g r v E V et=>o.symm.trans ((((ct v b).1 ((ct g b).1 ((cQ r).1 ((cQ p).1 (d.1 (d.1 d5 p g
        ) r v))))) ⟨t.2 E,x.2 V,et⟩).trans (nC o)),
       λ p g r1 h1 r2 h2 E bW b1 t1 t2=>o.symm.trans ((((ct h2 b).1 ((ct h1 b).1 ((ct g b).1 ((cQ r2
        ).1 ((cQ r1).1 ((cQ p).1 (d.1 (d.1 (d.1 d6 p g) r1 h1) r2 h2))))))) ⟨t.2 E,x.2 bW,x.2 b1,t1,
        t2⟩).trans (aC o o)),
       λ p g r v i A E V=>by
        have H:=d.1 (((ct v b).1 ((ct g b).1 ((cQ r).1 ((cQ p).1 (d.1 (d.1 d7 p g) r v)))))) i A ⟨
          t.2 E,x.2 V⟩;simpa[o,U,ad (w r) (ai.2 (V▸A))] using H,
       λ p g=>let⟨ha,hs,hc⟩:=((ct g b).1 ((cQ p).1 (d.1 d8 p g)))
        ⟨λ m=>o.1 (ha ((L _).2 m)),λ k T ψ hd v es=>by
          have H:=(ad am (aa.2 ⟨k,rfl⟩)).1
           (d.1 (d.1 (d.1 hs k (by omega)) (k+1) (by omega)) (k+2) T ⟨rfl,rfl⟩)
          rw[B k] at H;exact o.1 (H _ (eH.2 ⟨ψ,hd,v,rfl⟩) (t.2 es)),
         λ k T ψ hd v ec=>by
          have H:=(ad am (aa.2 ⟨k,rfl⟩)).1
           (d.1 (d.1 (d.1 (d.1 hc k (by omega)) (k+1) (by omega)) (k+2) (by omega)) (k+3) T ⟨rfl,rfl
            ,rfl⟩)
          rw[B k] at H;exact o.1 (H _ (eH.2 ⟨ψ,hd,v,rfl⟩) (t.2 ec))⟩⟩
private def qZ(a b:SF):SetFormula:=f6 (.neg a) b
private def fF(i j:N)(a:SF):SetFormula:= .all i (f6 (.mem i j) a)
private def kP(i j:N)(a:SF):SetFormula:= .neg (.all i (.neg (.conj (.mem i j) (.neg (.neg a)))))
private lemma ky{M env a b}:(qZ a b).Eval M env↔a.Eval M env\/b.Eval M env:=by
 unfold qZ;rw[cc];exact⟨oN.2,λ h c=>h.resolve_left c⟩
private lemma ik{A:Type*}{E:A->A->Prop}{v a b}:a8 E v (qZ a b)↔a8 E v a\/a8 E v b:=by
 unfold qZ;rw[bB];exact⟨oN.2,λ h c=>h.resolve_left c⟩
private lemma cX{M:Z}(e:TS M){env i j d}(f:env j∈M)(c:i≠j:=by omega):(fF i j d).Eval M env↔∀x∈env j,
  d.Eval M (uP env i x):=by
 unfold fF
 have a:∀x,(SetFormula.mem i j).Eval M (uP env i x)↔x∈env j:=λ x=>by
  dsimp[sV];rw[uS,uN c.symm]
 exact⟨λ H x b=>(cc.1 (H x (e _ f x b))) ((a x).2 b),λ H x _=>cc.2 λ b=>H x ((a x).1 b)⟩
private lemma b4{A:Type*}{E:A->A->Prop}{v i j b}(a:i≠j:=by omega):a8 E v (fF i j b)↔∀x,E x (v j)->a8
  E (uP v i x) b:=by
 unfold fF;refine forall_congr' λ x=>bB.trans (imp_congr ?_ iR);dsimp[a8];rw[uS,uN a.symm]
private lemma il{M:Z}(e:TS M){env i j d}(f:env j∈M)(b:i≠j:=by omega):(kP i j d).Eval M env↔∃x∈env j,
  d.Eval M (uP env i x):=by
 unfold kP;dsimp[sV];simp only[uS,uN b.symm,cN,nA]
 exact⟨λ⟨x,_,a,c⟩=>⟨x,a,c⟩,λ⟨x,a,c⟩=>⟨x,e _ f x a,a,c⟩⟩
private lemma dn{A:Type*}{E:A->A->Prop}{v i j b}(a:i≠j:=by omega):a8 E v (kP i j b)↔∃x,E x (v j)/\a8
  E (uP v i x) b:=by
 unfold kP;dsimp[a8];simp only[uS,uN a.symm,cN,nA]
private lemma tj{a b:SF}(c:a.IsDelta0)(d:b.IsDelta0):(qZ a b).IsDelta0:= .neg (.conj (.neg c) (.neg
 d))
private lemma pY{i j:N}(a:i≠j){b:SF}(c:b.IsDelta0):(fF i j b).IsDelta0:= .ball i j a c
private lemma mv{i j:N}(a:i≠j){b:SF}(c:b.IsDelta0):(kP i j b).IsDelta0:= .neg (.ball i j a (.neg c))
private def sI(i:N):SetFormula:=fF 20 i (.neg (.eq 20 20))
private def tG(u a b:N):SetFormula:= .conj (.conj (.mem a u) (.mem b u)) (fF 21 u (qZ (.eq 21 a)
 (.eq 21 b)))
private def uu(p a b:N):SetFormula:= .conj (fF 20 p (qZ (tG 20 a a) (tG 20 a b))) (.conj (kP 20 p (
 tG 20 a a)) (kP 20 p (tG 20 a b)))
private def tk(a b f:N):SetFormula:=kP 22 f (uu 22 a b)
private def pw(b a:N):SetFormula:= .conj (.conj (.mem a b) (fF 20 a (.mem 20 b))) (fF 20 b (qZ (.eq
 20 a) (.mem 20 a)))
private def nV(a:N):SetFormula:= .conj (fF 20 a (fF 21 20 (.mem 21 a))) (fF 22 a (fF 20 22 (fF 21 20
 (.mem 21 22))))
private lemma uv{p a b:N}(d:p≠20/\p≠21)(c:a<20)(e:b<20):(uu p a b).IsDelta0:=by
 have up:∀x y,x<20->y<20->(tG 20 x y).IsDelta0:=λ x y f g=> .conj (.conj (.mem _ _) (.mem _ _)) (pY
   (by omega) (tj (.eq _ _) (.eq _ _)));exact .conj (pY d.1.symm (tj (up a a c c) (up a b c e)))
   (.conj (mv d.1.symm (up a a c c)) (mv d.1.symm (up a b c e)))
private lemma uw{a b f:N}(c:a<20)(d:b<20)(e:f<20):(tk a b f).IsDelta0:=mv (by omega) (uv ⟨by omega,
  by omega⟩ c d)
private def tZ(E:N->N->Prop)(x:N):Prop:=∀z,¬E z x
private def uq(E:N->N->Prop)(u a b:N):Prop:=(E a u/\E b u)/\∀w,E w u->w=a\/w=b
private def uM(E:N->N->Prop)(p a b:N):Prop:=(∀z,E z p->uq E z a a\/uq E z a b)/\((∃z,E z p/\uq E z a
 a)/\(∃z,E z p/\uq E z a b))
private def uJ(E:N->N->Prop)(a b f:N):Prop:=∃p,E p f/\uM E p a b
private def rZ(E:N->N->Prop)(b a:N):Prop:=(E a b/\∀z,E z a->E z b)/\∀z,E z b->z=a\/E z a
private def px(E:N->N->Prop)(a:N):Prop:=(∀b,E b a->∀c,E c b->E c a)/\(∀b,E b a->∀c,E c b->∀d,E d c->
 E d b)
private lemma li{E:N->N->Prop}{v i}(a:i<20:=by omega):a8 E v (sI i)↔tZ E (v i):=by
 unfold sI tZ;rw[b4];simp[a8]
private lemma qA{M:Z}(a:TS M){e i}(b:e i∈M)(c:i<20:=by omega):(sI i).Eval M e↔e i=∅:=by
 unfold sI;rw[cX a b];simp[sV,ZFSet.ext_iff]
private lemma tl{E:N->N->Prop}{v u a b}(c:u≠21)(d:a≠21)(e:b≠21):a8 E v (tG u a b)↔uq E (v u) (v a) (
 v b):=by
 unfold tG uq;dsimp only[a8];rw[b4 c.symm];refine aC iR (forall_congr' λ w=>pR λ _=> ?_)
 rw[ik];dsimp[a8];rw[uS,uN d,uN e]
private lemma t6{M:Z}(c:TS M){e u a b}(d:u≠21)(f:a≠21)(g:b≠21)(i:e u∈M):(tG u a b).Eval M e↔e u=({e
  a,e b}:Z):=by
 unfold tG;dsimp only[sV];rw[cX c i d.symm];simp only[ky,sV,uS,uN f,uN g];rw[u3];simp only[mI,m1]
 exact⟨λ⟨⟨j,k⟩,l⟩ z=>⟨l z,λ h=>h.elim (λ r=>r▸j) (λ r=>r▸k)⟩,λ h=>⟨⟨(h _).2 (oI rfl),(h _).2 (oR rfl
  )⟩,λ z m=>(h z).1 m⟩⟩
private lemma un{E:N->N->Prop}{v p a b}(d:p≠20/\p≠21)(c:a≠20/\a≠21)(f:b≠20/\b≠21):a8 E v (uu p a b)↔
 uM E (v p) (v a) (v b):=by
 unfold uu uM;dsimp only[a8];rw[b4 d.1.symm,dn d.1.symm,dn d.1.symm]
 have g:∀z,a8 E (uP v 20 z) (tG 20 a a)↔uq E z (v a) (v a):=λ z=>by
  rw[tl (show(20:N)≠21 by omega) c.2 c.2];simp[uN c.1]
 have e:∀z,a8 E (uP v 20 z) (tG 20 a b)↔uq E z (v a) (v b):=λ z=>by
  rw[tl (by omega) c.2 f.2];simp[uN c.1,uN f.1]
 simp only[ik,g,e]
private lemma uy{M:Z}(f:TS M){e p a b}(o:p≠20/\p≠21)(j:a≠20/\a≠21)(s:b≠20/\b≠21)(k:e p∈M):(uu p a b
 ).Eval M e↔e p=(I (e a) (e b)):=by
 unfold uu;dsimp only[sV];rw[cX f k o.1.symm,il f k o.1.symm,il f k o.1.symm]
 have m:∀z∈e p,(tG 20 a a).Eval M (uP e 20 z)↔z={e a}:=λ z c=>by
   rw[t6 f (by omega) j.2 j.2 (by simpa using f _ k z c)];simp[uN j.1]
 have d:∀z∈e p,(tG 20 a b).Eval M (uP e 20 z)↔z={e a,e b}:=λ z c=>by
   rw[t6 f (by omega) j.2 s.2 (by simpa using f _ k z c)];simp[uN j.1,uN s.1]
 constructor
 . rintro⟨u,⟨v,g,w⟩,⟨x,i,y⟩⟩
   rw[(m v g).1 w] at g;rw[(d x i).1 y] at i
   ext z;simp only[I,mI,m1]
   exact⟨λ c=>(ky.1 (u z c)).imp (m z c).1 (d z c).1,λ h=>h.elim (λ r=>r▸g) (λ r=>r▸i)⟩
 . intro q
   have l:({e a}:Z)∈e p:=q▸by simp[I]
   have t:({e a,e b}:Z)∈e p:=q▸by simp[I]
   refine⟨λ z c=>ky.2 ?_,⟨_,l,(m _ l).2 rfl⟩,⟨_,t,(d _ t).2 rfl⟩⟩;have hz':=c;rw[q] at hz'
   simp only[I,mI,m1] at hz';exact hz'.imp (m z c).2 (d z c).2
private lemma kc{E:N->N->Prop}{v a b f}(c:a<20:=by omega)(d:b<20:=by omega)(e:f<20:=by omega):a8 E v
 (tk a b f)↔uJ E (v a) (v b) (v f):=by
 unfold tk uJ;rw[dn];refine xC λ p=>aR λ _=> ?_
 rw[un ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩]
 simp[uN (show a≠22 by omega),uN (show b≠22 by omega)]
private lemma nD{M:Z}(g:TS M){e a b f}(i:e f∈M)(k:a<20:=by omega)(l:b<20:=by omega)(m:f<20:=by omega
 ):(tk a b f).Eval M e↔(I (e a) (e b))∈e f:=by
 unfold tk;rw[il g i]
 have c:∀p∈e f,(uu 22 a b).Eval M (uP e 22 p)↔p=(I (e a) (e b)):=λ p d=>by
  rw[uy g ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by simpa using g _ i p d)]
  simp[uN (show a≠22 by omega),uN (show b≠22 by omega)]
 exact⟨λ⟨p,d,j⟩=>(c p d).1 j▸d,λ h=>⟨_,h,(c _ h).2 rfl⟩⟩
private lemma jn{E:N->N->Prop}{v b a}(c:b≠20:=by omega)(d:a≠20:=by omega):a8 E v (pw b a)↔rZ E (v b)
 (v a):=by
 unfold pw rZ;dsimp only[a8];rw[b4 d.symm,b4 c.symm];simp only[ik,a8,uS,uN d,uN c]
private lemma kG{M:Z}(g:TS M){e b a}(c:e b∈M)(d:e a∈M)(i:b≠20:=by omega)(j:a≠20:=by omega):(pw b a
 ).Eval M e↔e b=iT (e a) (e a):=by
 unfold pw;dsimp only[sV];rw[cX g d j.symm,cX g c i.symm];simp only[ky,sV,uS,uN j,uN i]
 rw[u3];simp only[mI];exact⟨λ⟨⟨k,l⟩,m⟩ z=>⟨m z,λ h=>h.elim (λ r=>r▸k) (l z)⟩,λ h=>⟨⟨(h _).2 (oI rfl)
  ,λ z f=>(h z).2 (oR f)⟩,λ z f=>(h z).1 f⟩⟩
private lemma kd{E:N->N->Prop}{v a}(d:a<20:=by omega):a8 E v (nV a)↔px E (v a):=by
 unfold nV px;dsimp only[a8];rw[b4,b4]
 refine aC (forall_congr' λ b=>pR λ _=> ?_) (forall_congr' λ b=>pR λ _=> ?_)
 . rw[b4];simp[a8,uN (show a≠21 by omega),uN (show a≠20 by omega)]
 . rw[b4];refine forall_congr' λ c=>pR λ _=> ?_
   rw[b4];simp[a8]
private lemma kf{M:Z}(d:TS M){e a}(f:e a∈M)(i:a<20:=by omega):(nV a).Eval M e↔fR (e a):=by
 unfold nV fR TS;dsimp only[sV];rw[cX d f,cX d f];refine aC (f2 λ b g=> ?_) (f2 λ b g=> ?_)
 . rw[cX d (by simpa using d _ f b g)]
   simp[sV,uN (show a≠21 by omega),uN (show a≠20 by omega)]
 . rw[cX d (by simpa using d _ f b g)]
   refine f2 λ c h=> ?_;rw[cX d (by simpa using d _ (d _ f b g) c h)];simp[sV]
private def py(a:N->N):SF->SF
 | .mem i j=> .mem (a i) (a j)
 | .eq i j=> .eq (a i) (a j)
 | .neg φ=> .neg (py a φ)
 | .conj φ ψ=> .conj (py a φ) (py a ψ)
 | .all i φ=> .all (a i) (py a φ)
private lemma pA{d:Type*}{a:N->N}(b:fI a)(v:N->d)(i:N)(x:d):uP v (a i) x∘a=uP (v∘a) i x:=by
 funext k;dsimp only[fA]
 by_cases c:k=i;· subst c;simp
 . rw[uN (λ e=>c (b e)),uN c];rfl
private lemma lj{c:N->N}(a:fI c)(M:Z):∀b env,(py c b).Eval M env↔b.Eval M (env∘c)
 | .mem _ _,_=>iR
 | .eq _ _,_=>iR
 | .neg b,e=>nC (lj a M b e)
 | .conj b ψ,e=>aC (lj a M b e) (lj a M ψ e)
 | .all i b,e=>f2 λ _ _=>(lj a M b _).trans (by rw[pA a])
private lemma g7{A:Type*}{E:A->A->Prop}{c:N->N}(a:fI c):∀b (v:N->A),a8 E v (py c b)↔a8 E (v∘c) b
 | .mem _ _,_=>iR
 | .eq _ _,_=>iR
 | .neg b,v=>nC (g7 a b v)
 | .conj b ψ,v=>aC (g7 a b v) (g7 a ψ v)
 | .all i b,v=>forall_congr' λ _=>(g7 a b _).trans (by rw[pA a])
private lemma t8{g:N->N}(a:fI g){h:SF}(i:h.IsDelta0):(py g h).IsDelta0:=by
 induction i with
 |mem _ _=>exact .mem _ _
 |eq _ _=>exact .eq _ _
 |neg _ b=>exact .neg b
 |conj _ _ c d=>exact .conj c d
 |ball _ _ f _ b=>exact .ball _ _ (λ e=>f (a e)) b
private def kB(r:N):N->SF->SF
 |0,φ=>φ
 |k+1,φ=> .all (r+k) (f6 (.eq (r+k) 0) (kB r k φ))
private lemma m6{M:Z}(r:N)(e:0< r){c:SF}{P:(F0 r->Z)->Prop}(a:∀env,(∀i< r,env i∈M)->(c.Eval M env↔P
 λ i=>env i.1)):∀k env,(∀i< r,env i∈M)->((kB r k c).Eval M env↔P λ i=>env i.1)
 |0,env,he=>a env he
 |k+1,env,he=>by
  have b:∀x,(SetFormula.eq (r+k) 0).Eval M (uP env (r+k) x)↔x=env 0:=λ x=>by
    dsimp[sV];simp[uN (show(0:N)≠r+k by omega)]
  have f:(kB r k c).Eval M (uP env (r+k) (env 0))↔P λ i=>env i.1:=(m6 r e a k _ λ i d=>by
   rw[uN (by omega)];exact he i d).trans
   (iE (cA P (funext λ i=>uN (by omega) _ _)))
  exact⟨λ H=>f.1 (cc.1 (H (env 0) (he 0 e)) ((b _).2 rfl)),λ g x _=>cc.2 λ h=>((b x).1 h).symm▸f.2 g
   ⟩
private lemma io{E:N->N->Prop}{r:N}(f:0< r)(b:SF):∀k (v:N->N),a8 E v (kB r k b)↔a8 E (λ i=> @ite _ (
 r<= i/\i< r+k) (pD _) (v 0) (v i)) b
 |0,v=>dx b λ i _=>by simp
 |k+1,v=>by
  have c:∀x,a8 E (uP v (r+k) x) (.eq (r+k) 0)↔x=v 0:=λ x=>by
    dsimp[a8];simp[uN (show(0:N)≠r+k by omega)]
  have a:a8 E (uP v (r+k) (v 0)) (kB r k b)↔a8 E (λ i=> @ite _ (r<= i/\i< r+(k+1)) (pD _) (v 0) (v i
    )) b:=(io f b k _).trans (dx b λ i _=>by
   rw[uN (show(0:N)≠r+k by omega)]
   by_cases d:r<= i/\i< r+k
   . rw[i1 d,i1 ⟨d.1,by omega⟩]
   . rw[i2 d]
     by_cases e:i=r+k
     . subst e;rw[uS,i1 ⟨by omega,by omega⟩]
     . rw[uN e,i2 (by omega)])
  exact⟨λ H=>a.1 (bB.1 (H (v 0)) ((c _).2 rfl)),λ H x=>bB.2 λ g=>((c x).1 g).symm▸a.2 H⟩
private def ua(r:N)(a:SF):SetFormula:=kB r (a6 a-r) a
private def pB{r:N}(a:F0 r->N)(n:N):N:= @dite _ (n< r) (pD _) (λ h=>a ⟨n,h⟩) (λ _=>n+40)
private def GA{r:N}(a:F0 r->N):Prop:=fI a/\∀k,a k<40
private lemma rF{r}{c:F0 r->N}(d:GA c):fI (pB c):=λ a b e=>by
 unfold pB at e
 by_cases f:a< r<;>by_cases g:b< r<;>simp only[f,g,↓reduceDIte] at e
 . exact Fin.mk.inj (d.1 e)
 . have:=d.2 ⟨a,f⟩;omega
 . have:=d.2 ⟨b,g⟩;omega
 . omega
private def rG{r:N}(b:SF)(a:F0 r->N):SetFormula:=py (pB a) (ua r b)
private def rH(E:N->N->Prop)(r:N)(a:SF)(w:F0 r->N):Prop:=a8 E (λ n=> @dite _ (n< r) (pD _) (λ h=>w ⟨
 n,h⟩) λ _=>0) (ua r a)
private lemma sL{M:Z}{r}{c:SF}{P:(F0 (r+1)->Z)->Prop}(b:∀env,(∀i< r+1,env i∈M)->(c.Eval M env↔P λ i
  =>env i.1)){a:F0 (r+1)->N}(e:GA a){env:N->Z}(f:∀k,env (a k)∈M):(rG c a).Eval M env↔P (λ k=>env (a
  k)):=by
 unfold rG ua;rw[lj (rF e)]
 exact(m6 (r+1) (sP r) b _ _ λ i d=>by
  simp only[fA,pB,d1 d];exact f ⟨i,d⟩).trans
  (iE (cA P (funext λ k=>by simp[fA,pB,k.2])))
private lemma rI{E:N->N->Prop}{r}(b:SF){a:F0 (r+1)->N}(e:GA a)(v:N->N):a8 E v (rG b a)↔rH E (r+1) b
 (λ k=>v (a k)):=by
 unfold rG rH ua;rw[g7 (rF e)];rw[io (sP r) b,io (sP r) b];refine dx b λ i f=> ?_
 by_cases d:r+1<= i/\i< r+1+(a6 b-(r+1))
 . rw[i1 d,i1 d];simp[fA,pB]
 . have c:i< r+1:=by omega
   rw[i2 d,i2 d];dsimp only[fA,pB];rw[d1 c,d1 c]
private def pr{r:N}{P:(F0 (r+1)->Z)->Prop}(b:aq (r+1) P)(a:F0 (r+1)->N):SetFormula:=rG (mL b) a
private def uK(E:N->N->Prop){r:N}{P:(F0 (r+1)->Z)->Prop}(a:aq (r+1) P)(w:F0 (r+1)->N):Prop:=rH E (r+
 1) (mL a) w
private lemma sM{M:Z}(h:KP M){r}{P:(F0 (r+1)->Z)->Prop}(c:aq (r+1) P){a:F0 (r+1)->N}(d:GA a){env:N->
  Z}(e:∀k,env (a k)∈M):(pr c a).Eval M env↔P (λ k=>env (a k)):=sL (λ _ b=>jP c h.2.1 b) d e
private lemma q6{E:N->N->Prop}{r}{P:(F0 (r+1)->Z)->Prop}(b:aq (r+1) P){a:F0 (r+1)->N}(c:GA a)(v:N->N
 ):a8 E v (pr b a)↔uK E b (λ k=>v (a k)):=rI _ c v
private def r0:=dI 7 (G (D ![0] kI) (G (D ![2,0] ck) (G (D ![3] iK) (G (D ![3,4] js) (G (D ![2,3,4,5
 ,6] pU) (D ![0,1,5] aJ))))))
private def rJ:SetFormula:=ti [2,3,4,5,6] (mL r0)
private def r4(a y:N):SetFormula:=rG rJ ![a,y]
private def rb(E:N->N->Prop)(a y:N):Prop:=rH E 2 rJ ![a,y]
private lemma tH{M:Z}(h:KP M)(env:N->Z)(t:∀i<2,env i∈M):rJ.Eval M env↔∃b:Y,env 0=an b/\env 1=cL b:=
  by
 unfold rJ ti;simp only[dd]
 have p:∀g e j l m,g∈M->e∈M->j∈M->l∈M->m∈M->∀k<7,uP (uP (uP (uP (uP env 2 g) 3 e) 4 j) 5 l) 6 m k∈M
  :=λ g e j l m u v w x y k H=>by
    obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl:=(show k=0\/k=1\/k=2\/k=3\/k=4\/k=5\/k=6 by omega)
    . simpa using t 0 (by omega)
    . simpa using t 1 (by omega)
    . simpa using u
    . simpa using v
    . simpa using w
    . simpa using x
    . simpa using y
 simp only[ti,dd];constructor
 . rintro⟨g,u,e,v,j,w,l,x,m,y,F⟩
   have⟨z,c,q,A,B,o⟩:=(jP r0 h.2.1 (p g e j l m u v w x y)).1 F
   change fR (env 0) at z;change g=iT (env 0) (env 0) at c;change nK e at q;change k5 e j at A
   change oC g e j l m at B;change (I (env 0) (env 1))∈l at o;have⟨b,a⟩:=(dU (env 0)).1 z
   rw[a,<-bf] at c;subst g;cases (kD e).1 q;cases (kE j).1 A;obtain⟨rfl,rfl⟩:=(ku _ _ _).1 B
   rw[a] at o;have d:=aj.2 (lT b);have s:=((aX (ab _ _) d).2 o).symm;rw[ah _ d,a4] at s;exact⟨b,a,s⟩
 . rintro⟨b,a,s⟩
   have r:an b∈M:=a▸t 0 (by omega);have c:an (oS b)∈M:=bf b▸b9 h r r;obtain⟨C,E,_⟩:=jk h _ c
   refine⟨_,c,_,a7 h,_,eM h,_,C,_,E,(jP r0 h.2.1 (p _ _ _ _ _ c (a7 h) (eM h) C E)).2 ?_⟩
   have d:=aj.2 (lT b);have o:=a5 (f:=cT (oS b)) (ab _ _) d;dsimp only[cT] at o;rw[ah _ d,a4] at o
   refine⟨by simpa[a] using b5 b,by
    simpa[a] using bf b,
    by simpa using (kD _).2 rfl,by simpa using (kE _).2 rfl,
    by simpa using (ku _ _ _).2 ⟨rfl,rfl⟩,by change (I (env 0) (env 1))∈cT (oS b);rwa[a,s]⟩
private lemma uQ{a b:N}(h:a≠b)(c:a<40)(d:b<40):GA ![a,b]:=⟨λ i j e=>by
 fin_cases i<;>fin_cases j<;>first|rfl|exact(h e).elim|exact(h e.symm).elim,
 λ k=>by fin_cases k<;>assumption⟩
private lemma jw{M:Z}(h:KP M){a y:N}{env:N->Z}(d:env a∈M)(e:env y∈M)(c:a≠y:=by omega)(f:a<40:=by
  omega)(g:y<40:=by omega):(r4 a y).Eval M env↔∃b:Y,env a=an b/\env y=cL b:=sL (P:=λ w=>∃b:Y,w 0=an
   b/\w 1=cL b) (tH h) (uQ c f g) (λ k=>by fin_cases k<;>assumption)
private lemma gB{E:N->N->Prop}{a y:N}{v:N->N}(b:a≠y:=by omega)(c:a<40:=by omega)(d:y<40:=by omega):
 a8 E v (r4 a y)↔rb E (v a) (v y):=by
 refine(rI rJ (uQ b c d) v).trans (iE (cA (rH E 2 rJ) ?_))
 funext k;fin_cases k<;>rfl
private def tm:SetFormula:= .all 0 (.all 1 (f6 (.conj (nV 0) (nV 1)) (qZ (.mem 0 1) (qZ (.eq 0 1)
 (.mem 1 0)))))
private def tn:SetFormula:= .all 0 (f6 (nV 0) (jQ 1 (.conj (nV 1) (pw 1 0))))
private def ur:SetFormula:= .all 0 (jQ 1 (jQ 2 (.conj (nV 1) (.conj (r4 1 2) (.mem 0 2)))))
private def ub:SetFormula:= .all 0 (f6 (nV 0) (jQ 1 (r4 0 1)))
private def tq:SetFormula:= .all 0 (.all 1 (.all 2 (f6 (.conj (r4 0 1) (r4 0 2)) (.eq 1 2))))
private def ut:SetFormula:= .all 0 (.all 1 (f6 (r4 0 1) (fF 2 1 (fF 3 2 (.mem 3 1)))))
private def ts:SetFormula:= .all 0 (.all 1 (.all 2 (.all 3 (f6 (.conj (r4 0 2) (.conj (r4 1 3) (.mem
 0 1))) (.conj (.mem 2 3) (fF 4 2 (.mem 4 3)))))))
private def q8:SetFormula:= .all 0 (.all 1 (f6 (r4 0 1) (.conj (f6 (sI 0) (sI 1)) (.conj (.all 2
 (.all 3 (f6 (.conj (pw 0 2) (r4 2 3)) (fF 4 1 (fF 5 4 (.mem 5 3)))))) (f6 (.conj (.neg (sI 0))
 (.neg (kP 2 0 (pw 0 2)))) (fF 3 1 (kP 2 0 (jQ 4 (.conj (r4 2 4) (.mem 3 4))))))))))
private def sN:SetFormula:= .all 0 (f6 (nV 0) (jQ 1 (jQ 2 (fF 3 0 (.all 4 (qY (.conj (.mem 4 2) (tk
 3 4 1)) (r4 3 4)))))))
private lemma ol{a:Y}{s:Z}(l:s⊆cL a){r}{P:(F0 (r+1)->Z)->Prop}(c:aq (r+1) P)(p:F0 r->Z)(d:∀i,p i∈cL
  a)(b:∀z∈cL a,z∈s↔P (fN z p)):s∈cL (oS a):=by
 rw[aP];refine dJ.2 ⟨l,mL c,oF p,λ x m=>by rcases mO.1 m with ⟨i,rfl⟩;exact d i,λ z e=> ?_⟩
 let env:N->Z:=λ i=>(z::oF p).getD i ∅
 have f:∀k:F0 (r+1),env k.1= @fN r (λ _=>Z) z p k:=λ k=>by
  obtain⟨_|j,g⟩:=k
  . rfl
  . have h:j< r:=by omega
    change (oF p).getD j ∅=p ⟨j,h⟩;simp[List.getD_eq_getElem?_getD,h]
 refine(b z e).trans ((iE (cA P (funext λ k=>(f k).symm))).trans (jP c (aH a) λ k g=> ?_).symm)
 rw[f ⟨k,g⟩];obtain _|j:=k;exact e;exact d ⟨j,by omega⟩
private lemma nH{c:Y}(u:0<c){s:Z}(v:s⊆cL c){r}{P:(F0 (r+3)->Z)->Prop}(h:aq (r+3) P)(p:F0 r->Z)(l:∀i,
  p i∈cL c)(d:∀z∈cL c,z∈s↔∃a∈cL c,∃b∈cL c,P (fN z (fN a (fN b p)))):s∈cL (oS c):=by
 let M:=cL c;have e:(∅:Z)∈M:=bu▸aU u;let g:L0 Z:=∅::∅::oF p;rw[aP]
 refine dJ.2 ⟨v,jQ 1 (jQ 2 (mL h)),g,λ x m=>by
    simp only[g,lK,mO] at m;obtain rfl|rfl|⟨i,rfl⟩:=m;exact e;exact e;exact l i,
  λ z o=> ?_⟩
 let env:N->Z:=λ i=>(z::g).getD i ∅
 have f:∀a b (k:F0 (r+3)),uP (uP env 1 a) 2 b k.1= @fN (r+2) (λ _=>Z) z (@fN (r+1) (λ _=>Z) a (@fN r
   (λ _=>Z) b p)) k:=λ a b k=>by
  obtain⟨_|_|_|j,q⟩:=k
  . change uP (uP env 1 a) 2 b 0=z;simp[env]
  . change uP (uP env 1 a) 2 b 1=a;simp
  . change uP (uP env 1 a) 2 b 2=b;simp
  . have t:j< r:=by omega
    change uP (uP env 1 a) 2 b (j+3)=p ⟨j,t⟩;rw[uN (by omega),uN (by omega)]
    simp[env,g,List.getD_eq_getElem?_getD,t]
 refine(d z o).trans ?_;simp only[dd]
 exact xC λ a=>aR λ w=>xC λ b=>aR λ y=>(iE (cA P (funext λ k=>(f a b k).symm))).trans (jP h (aH c) (
  env:=uP (uP env 1 a) 2 b) λ k q=>by
     rw[f a b ⟨k,q⟩];obtain _|_|_|j:=k
     . exact o
     . exact w
     . exact y
     . exact l ⟨j,by omega⟩).symm
private lemma mQ{h:Y}(l:iL h){s a:Z}(A:a∈cL h){r}{P:(F0 (r+1)->Z)->Prop}(B:aq (r+1) P)(p:F0 r->Z)(C:
  ∀i,p i∈cL h)(b:∀z,z∈s->z∈a/\P (fN z p))(j:∀z∈a,P (fN z p)->z∈s):s∈cL h:=by
 have m:∀(k:N) (q:F0 k->Z),(∀i,q i∈cL h)->∃o <h,∀i,q i∈cL o:=λ k=>by
  induction k with
  |zero=>
   intro _ _;have⟨o,t,_⟩:=(aD l).1 A;exact⟨o,t,e0⟩
  |succ k E=>
   intro q hq;have⟨d,u,F⟩:=E (Fin.tail q) (λ i=>hq i.succ);have⟨e,v,H⟩:=(aD l).1 (hq 0)
   exact⟨max d e,qu u v,fC (ay (xR _ _) H) λ i=>ay (xL _ _) (F i)⟩
 have⟨d,u,w⟩:=m r p C;have⟨e,v,x⟩:=(aD l).1 A;have c:a∈cL (max d e):=ay (xR _ _) x
 exact ay (l.succ_lt (qu u v)).le (ol (λ z y=>aH _ a c z (b z y).1) (G (dM 0 1) (B.comp (fN 0 λ i=>
  i.succ.succ))) (fN a p) (fC c λ i=>ay (xL _ _) (w i)) λ z _=>⟨λ y=>let⟨f,g⟩:=b z y
    ⟨f,by convert g using 1;funext i;cases i using fC<;>rfl⟩,
    λ⟨f,g⟩=>j z f (by convert g using 1;funext i;cases i using fC<;>rfl)⟩)
private def tf:=dI 3 (dX 1 (dX 2 (D ![0,3,4] bx)))
private lemma pC{e:Y}(c:iL e){x y:Z}(i:x∈cL e)(j:y∈cL e):cm x y∈cL e:=by
 have⟨f,m,o⟩:=(aD c).1 i;have⟨g,p,q⟩:=(aD c).1 j;let d:=max f g;have r:d<e:=qu m p;have h:=aH d
 have s:=ay (xL f g) o;have t:=ay (xR f g) q
 exact mQ c (aU (c.succ_lt (c.succ_lt r))) tf ![x,y] (fC i (fC j e0)) (λ z u=>by
   obtain⟨a,k,b,l,rfl⟩:=aM.1 u;exact⟨kv (h _ s a k) (h _ t b l),a,k,b,l,rfl⟩)
  λ _ _=>aM.2
private def ue:aq 8 (λ v=>∃c∈v 6,∃s∈v 4,v 0=I c s/\∃u∈v 7,((∀z∈u,z=v 0\/z∈v 5)/\v 0∈u/\v 5⊆u)/\kt (v
 1) (v 2) (v 3) (v 4) u c s):=ap 6 (ap 4 (G (D ![0,8,9] bx) (ap 7 (G (G (aw 10 (dZ (dE 11 0) (dM 11
 5))) (G (dM 0 10) (D ![5,10] dq))) (D ![1,2,3,4,10,8,9] mJ)))))
private def uh:aq 4 (λ v=>∃g∈v 1,∃x∈v 2,(∃p∈v 0,p=I (v 3) x/\∀z∈v 0,z=p\/z∈g)/\g⊆v 0):=ap 1 (ap 2 (G
 (ap 0 (G (D ![6,3,5] bx) (aw 0 (dZ (dE 7 6) (dM 7 4))))) (D ![4,0] dq)))
private lemma gN{l:Y}(e:iL l){x y:Z}(f:x∈cL l)(g:y∈cL l):({x,y}:Z)∈cL l/\iT x y∈cL l:=by
 have⟨c,h,i⟩:=(aD e).1 f;have⟨d,j,k⟩:=(aD e).1 g;have s:=(e.succ_lt (qu h j)).le
 have a:=ay (xL c d) i;have b:=ay (xR c d) k;exact⟨ay s (aP _▸hZ a b),ay s (aP _▸j6 (aH _) a b)⟩
private lemma q9{l:Y}(b:iL l)(i:(0:Y)< l)(c:o0< l)(g:N->Z)(j:∀k,g k∈cL l):∀n,a9 (O n) (λ x=>g (aT x)
 )∈cL l
 |0=>by
  convert bu▸aU i using 1
  ext z;simp only[bo,nE,uR];rintro⟨_,h,_⟩;exact nE _ h
 |n+1=>by
  have d:O n∈cL l:=aH l _
   (ce▸(aQ l _).2 c) _ (aa.2 ⟨n,rfl⟩)
  have m:I (O n) (g n)∈cL l:=(gN b (by simpa using (gN b d d).1) (gN b d (j n)).1).1
  convert (gN b m (q9 b i c g j n)).2 using 1
  ext z;simp only[bo,mI]
  exact⟨λ⟨a,f,e⟩=>(mI.1 f).imp (λ o=>by rw[e,o,ae]) λ h=>⟨a,h,e⟩,λ h=>h.elim (λ e=>⟨O n,mI.2 (oI rfl
   ),
    by rw[e,ae]⟩) λ⟨a,f,e⟩=>⟨a,mI.2 (oR f),e⟩⟩
private lemma mT{l:Y}(c:iL l)(a:o0< l):∀m,cp m∈cL l
 |0=>h7.symm▸bu▸aU (l3 oP a)
 |m+1=>by
  have b:∀k,O k∈cL l:=λ k=>aH l _
   (ce▸(aQ l _).2 a) _ (aa.2 ⟨k,rfl⟩)
  exact mQ c (aU a) (D ![1,2,3,0] qT) ![O m,O (m+1),cp m] (fC (b m) (fC (b (m+1)) (fC (mT c a m) e0)
   )) (λ z d=>⟨let⟨f,_,e⟩:=bR.1 d;e▸oh f,dB.1 d⟩) λ _ _=>dB.2
private lemma kT{l:Y}(a:iL l)(b:o0< l){M:Z}(p:M∈cL l):∀m,aE (O m) M∈cL l
 |0=>by
  have i:(∅:Z)∈cL l:=bu▸aU (l3 oP b);rw[jR M];simpa using (gN a i i).1
 |m+1=>by
  have r:=kT a b p m;have s:O m∈cL l:=aH l _
   (ce▸(aQ l _).2 b) _ (aa.2 ⟨m,rfl⟩)
  have⟨d,A,t⟩:=(aD a).1 (gN a (gN a r p).1 s).1;have c:=aH d
  have w:∀{u v:Z},u∈({u,v}:Z):=mI.2 (oI rfl);have y:∀{u v:Z},v∈({u,v}:Z):=mI.2 (oR (m1.2 rfl))
  have j:=c _ t _ w
  exact mQ a (aU (a.succ_lt (a.succ_lt (a.succ_lt A)))) uh ![aE (O m) M,M,O m] (fC r (fC p (fC s e0)
   )) (λ f B=>by
    obtain⟨g,k,x,o,rfl⟩:=cJ.1 B
    exact⟨aP (oS (oS d))▸j6 (aH _) (kv (c _ t _ y) (c _ (c _ j _ y) x o)) (ay (e3 (eS d) (eS _)) (c
     _ (c _ j _ w) g k)),g,k,x,o,⟨_,mI.2 (oI rfl),rfl,λ _=>mI.1⟩,λ _ h=>mI.2 (oR h)⟩)
   λ f _ ⟨g,k,x,o,⟨_,hpf,rfl,a1⟩,a2⟩=>cJ.2 ⟨g,k,x,o,zE λ z=>⟨λ q=>mI.2 (a1 z q),λ q=>(mI.1 q).elim (
    λ e=>e▸hpf) λ h=>a2 h⟩⟩
private lemma ui{l:Y}(a:iL l){x y:Z}(b:x∈cL l)(c:y∈cL l):I x y∈cL l:=(gN a (q1 x▸(gN a b b).1) (gN a
 b c).1).1
private lemma pH(n:N)(F:Z):k5 (O n) F↔F=a9 (O n) (λ x=>cp (aT x)):=by
 have c:av (a9 (O n) λ x=>cp (aT x)) (O n):=ab _ _
 refine⟨λ⟨g,h,m⟩=>bA g c λ x b=> ?_,λ e=>e▸⟨c,λ _ l i=>(ad c l).2 (by
   subst i;rw[ah _ l];change cp (aT (O 0))=∅;rw[ae,h7]),
  λ k a q d o=>(ad c a).2 ((ad c d).2 (by
   obtain⟨j,_,rfl⟩:=aG.1 a;subst o;rw[ah _ a,ah _ d,ae];change mi _ _ _ (cp (aT (O (j+1))))
   rw[ae];exact iN.2 rfl))⟩⟩
 obtain⟨k,f,rfl⟩:=aG.1 b;rw[ah _ b,ae]
 induction k with
 |zero=>exact((ad g b).1 (h _ b rfl)).trans h7.symm
 |succ k p=>
  have a:=ai.2 (uA f);exact iN.1 (p (uA f) a▸(ad g b).1 ((ad g a).1 (m _ a _ b rfl)))
private lemma oo{l:Y}(t:iL l)(c:o0< l)(g:N->Z)(u:∀k,g k∈cL l){r}(R:(F0 (r+1)->Z)->Z->Z->Prop)(p:F0 (
  r+1)->Z)(B:∀i,p i∈cL l)(f:p 0=al)(w:∀n e,R p (O n) e↔e=a9 (O n) (λ x=>g (aT x)))(o:aq (r+1+3) (λ v
  =>v 1∈v 3/\R (λ i=>v ⟨i.1+3,by omega⟩) (v 1) (v 2)/\v 0∈v 2)):a9 al (λ x=>g (aT x))∈cL (oS l):=by
 have y:(0:Y)< l:=l3 oP c;have q:al∈cL l:=ce▸(aQ l _).2 c
 have b:∀m,O m∈cL l:=λ m=>aH l _ q _ (aa.2 ⟨m,rfl⟩)
 refine nH (r:=r+1) (P:=λ v=>v 1∈v 3/\R (λ i=>v ⟨i.1+3,by omega⟩) (v 1) (v 2)/\v 0∈v 2) y (λ z d=>by
     have⟨_,h,j⟩:=bo.1 d;obtain⟨m,rfl⟩:=aa.1 h;rw[j,ae];exact ui t (b m) (u m))
   o p B λ z _=>⟨λ d=> ?_,λ⟨a,_,e,_,s,A,d⟩=> ?_⟩
 . have⟨_,h,j⟩:=bo.1 d;obtain⟨m,rfl⟩:=aa.1 h
   refine⟨O (m+1),b (m+1),a9 (O (m+1)) (λ x=>g (aT x)),q9 t y c g u (m+1),?_,?_,?_⟩
   . change O (m+1)∈p 0;rw[f];exact aa.2 ⟨m+1,rfl⟩
   . change R p (O (m+1)) _;exact(w (m+1) _).2 rfl
   . change z∈a9 (O (m+1)) (λ x=>g (aT x));rw[j]
     exact lQ (λ x=>g (aT x)) (ai.2 (n4 m))
 . change a∈p 0 at s;rw[f] at s;obtain⟨n,rfl⟩:=aa.1 s
   change R p (O n) e at A;change z∈e at d;rw[(w n e).1 A] at d
   have⟨_,h,j⟩:=bo.1 d;obtain⟨m,_,rfl⟩:=aG.1 h;rw[j];exact lQ (λ x=>g (aT x)) (aa.2 ⟨m,rfl⟩)
private lemma sQ{l:Y}(c:iL l)(a:o0< l){M:Z}(d:M∈cL l):b0∈cL (oS l)/\aV M∈cL (oS l):=by
 have b:al∈cL l:=ce▸(aQ l _).2 a
 exact⟨oo c a cp (mT c a) (r:=0) (λ _=>k5) ![al] (fC b e0) rfl pH (G (dM 1 3) (G (D ![1,2] js) (dM 0
  2))),oo c a (λ k=>aE (O k) M) (kT c a d) (r:=1) (λ q=>k4 (q 1)) ![al,M] (fC b (fC d e0)) rfl (λ n
  f=>lv M _ f λ _ g=>
   let⟨k,h,e⟩:=aG.1 g;
   ⟨k,e,λ j i=>ai.2 (l3 i h)⟩)
  (G (dM 1 3) (G (D ![4,1,2] ig) (dM 0 2)))⟩
private lemma tK(F:Y):let X:=max F o0+o0
  let S:=oS (oS X)
  b0∈cL S/\aV (cL F)∈cL S/\bY (cL F)∈cL S:=by
 intro l S;have f:iL l:=lD _ oM;have H:max F o0< l:=lt_add_of_pos_right _ oP
 have g:o0< l:=l2 (xR _ _) H;have h0:(0:Y)< l:=l3 oP g;let M:=cL F;have U:M∈cL l:=aU (l2 (xL _ _) H)
 have J:al∈cL l:=ce▸(aQ l _).2 g;have w:∀n,O n∈cL l:=λ n=>aH l _ J _ (aa.2 ⟨n,rfl⟩)
 have y:(∅:Z)∈cL l:=bu▸aU h0;have r:=mT f g;have A:=kT f g U;have⟨K,L⟩:=sQ f g U
 have ac:∀m k,k<=m->gf M m k∈cL l:=λ m k=>by
  induction k with
  |zero=>
    intro _;convert y using 1;ext q;simp only[gf,mS,nE,uR];rintro⟨_,_,_,hr,_⟩;omega
  |succ k ih=>
    intro hkm;have pr:=ih (Nat.le_of_succ_le hkm)
    have hP:cm (cp (k+1)) (aE (O m) M)∈cL l:=pC f (r (k+1)) (A m)
    have⟨d,hd,P⟩:=(aD f).1 (gN f hP pr).1;have B:=aH d
    exact mQ f hP ue ![M,O m,cp m,aE (O m) M,gf M m k,cp (k+1),cL (oS d)] (fC U (fC (w m) (fC (r m)
     (fC (A m) (fC pr (fC (r (k+1)) (fC (aU (f.succ_lt hd)) e0))))))) (λ q b=>by
      have⟨c,V,s,W,v,C⟩:=(j4 hkm).1 b;have qP:=v▸aM.2 ⟨c,V,s,W,rfl⟩
      exact⟨qP,c,V,s,W,v,iT q (gf M m k),aP d▸j6 B (B _ (B _ P _ (mI.2 (oI rfl))) q qP) (B _ P _ (
       mI.2 (oR (m1.2 rfl)))),⟨λ _=>mI.1,mI.2 (oI rfl),λ _ h=>mI.2 (oR h)⟩,C⟩)
     λ q _ ⟨c,V,s,W,v,u,_,⟨a1,a2,a3⟩,C⟩=>(j4 hkm).2 ⟨c,V,s,W,v,(show u=iT q (gf M m k) from zE λ z=>
      ⟨λ Q=>mI.2 (a1 z Q),λ Q=>(mI.1 Q).elim (λ e=>e▸a2) λ h=>a3 h⟩)▸C⟩
 let E (n:N):Z:=zU (zR λ i:F0 n=>gf M i.1 i.1)
 have am:∀n,E n∈cL l:=λ n=>by
  induction n with
  |zero=>convert y using 1;ext q;simp[E]
  |succ n ih=>
    have⟨d,hd,R⟩:=(aD f).1 (gN f ih (ac n n le_rfl)).1;have B:=aH d
    convert ay (f.succ_lt hd).le (ol (λ z Q=>let⟨t,ht,ax⟩:=mU.1 Q;B _ (B _ R t ht) z ax) (dX 1 (dM 0
     2)) ![_] (fC R e0) λ _ _=>mU) using 1;refine zE λ q=> ?_;rw[mU,mU];simp only[mR,mI,m1]
    exact⟨λ⟨_,⟨i,rfl⟩,b⟩=>(n8.1 i.2).elim (λ h=>⟨_,oI rfl,mU.2 ⟨_,mR.2 ⟨⟨i.1,h⟩,rfl⟩,b⟩⟩) λ e=>⟨_,oR
     rfl,e▸b⟩,λ⟨_,ht,b⟩=>ht.elim (λ e=>by
       have⟨_,hr,h⟩:=mU.1 (e▸b);obtain⟨i,rfl⟩:=mR.1 hr;exact⟨_,⟨(kS i),rfl⟩,h⟩)
      λ e=>⟨_,⟨fL n,rfl⟩,e▸b⟩⟩
 have o:=ay (eS l);have s2:=ay (eS (oS l))
 refine⟨s2 K,s2 L,nH (l3 h0 (lT l)) (λ q b=>by
    simp only[bY,mU,mR] at b;obtain⟨_,⟨m,rfl⟩,p⟩:=b
    exact o (aH l _ (pC f (r m) (A m)) q (mS.1 p).1))
  (G (dM 1 4) (G (D ![3,1,5,6,2] g4) (dM 0 2)))
  ![M,al,aV M,b0]
  (fC (o U) (fC (o J) (fC L (fC K e0)))) λ q _=>
  ⟨λ b=>by
    simp only[bY,mU,mR] at b;obtain⟨_,⟨m,rfl⟩,p⟩:=b
    exact⟨_,o (w (m+1)),E (m+1),o (am (m+1)),aa.2 ⟨m+1,rfl⟩,(jL M (m+1) _).2 λ x=>by
      change x∈(zR _).sUnion↔_;simp only[mU,mR,xE];exact⟨λ⟨i,h⟩=>⟨i.1,i.2,h⟩,λ⟨j,hj,h⟩=>⟨⟨j,hj⟩,h⟩⟩,
     mU.2 ⟨_,mR.2 ⟨fL m,rfl⟩,p⟩⟩,
   λ⟨a,_,T,_,ha,hT,az⟩=>by
    obtain⟨n,rfl⟩:=aa.1 ha;have⟨m,_,p⟩:=((jL M n T).1 hT q).1 az;exact mU.2 ⟨_,mR.2 ⟨m,rfl⟩,p⟩⟩⟩
private def uD(a w h b:N):SetFormula:= .conj (nV b) (.conj (fF 14 w (.all 15 (.all 16 (f6 (.conj (tk
 14 15 h) (tk 14 16 h)) (.eq 15 16))))) (.conj (fF 14 w (f6 (sI 14) (.conj (f6 (qZ (.eq a w) (.mem w
 a)) (tk 14 a h)) (f6 (.mem a w) (tk 14 w h))))) (.conj (fF 14 w (fF 15 w (f6 (pw 15 14) (.all 16 (
 f6 (tk 14 16 h) (jQ 17 (.conj (pw 17 16) (tk 15 17 h)))))))) (fF 14 b (kP 15 w (jQ 16 (.conj (tk 15
 16 h) (.mem 14 16))))))))
private def uE:SetFormula:= .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (f6 (.conj (nV 0) (.conj (r4 0 2)
 (.conj (pw 1 0) (.conj (r4 1 3) (pr iK ![4]))))) (jQ 5 (jQ 6 (.conj (uD 0 4 5 6) (jQ 7 (jQ 8 (jQ 9
 (jQ 10 (.conj (nV 7) (.conj (nV 8) (.conj (nV 9) (.conj (pw 7 6) (.conj (pw 8 7) (.conj (pw 9 8)
 (.conj (r4 9 10) (kP 11 10 (kP 12 10 (kP 13 10 (.conj (pr js ![4,11]) (.conj (pr ig ![2,4,12])
 (.conj (pr g4 ![2,4,12,11,13]) (pr kM ![2,4,11,12,13,3]))))))))))))))))))))))))))
private def tt:SetFormula:= .all 0 (.all 1 (.all 2 (.all 3 (f6 (.conj (r4 0 2) (.conj (r4 1 3) (pw 1
 0))) (.mem 0 3)))))
private def gk:L0 SetFormula:=[rW,tm,tn,ur,ub,tq,ut,ts,tt,q8,sN,uE]
private lemma uG{r}(v:F0 r->N)(h:∀i j:F0 r,i≠j->v i≠v j)(a:∀k:F0 r,v k<40):GA v:=⟨λ i j e=>bC λ ne=>
  h i j ne e,a⟩
private lemma uj:GA ![4]/\GA ![4,11]/\GA ![2,4,12]/\GA ![2,4,12,11,13]/\GA ![2,4,11,12,13,3]:=by
 refine⟨⟨λ i j _=>bE i j,λ k=>by fin_cases k;dsimp;omega⟩,?_,?_,?_,?_⟩<;>exact uG _ (λ i j _=>by
   fin_cases i<;>fin_cases j<;>dsimp<;>omega) (λ k=>by fin_cases k<;>dsimp<;>omega)
private lemma tg{l:Y}(h:KP (cL l))(env:N->Z):uE.Eval (cL l) env:=by
 let M:=cL l;have c:TS M:=h.2.1;have A:iL l:=f5 h;have⟨g1,g2,g3,g5,g6⟩:=uj
 intro a ha b hb ya S yb a1 w r;refine cc.2 λ⟨_,cg,ch,ci,cl⟩=> ?_
 have⟨F,ea,cr⟩:=(jw h (by simpa using ha) (by simpa using S)).1 cg
 have⟨X,eb,cs⟩:=(jw h (by simpa using hb) (by simpa using a1)).1 ci
 have ea':a=an F:=by simpa using ea
 have eb':b=an X:=by simpa using eb
 have eya':ya=cL F:=by simpa using cr
 have eyb':yb=cL X:=by simpa using cs
 have ew':w=al:=(kD w).1 (by
   simpa using (sM h iK g1 (λ k=>by fin_cases k;simpa using r)).1 cl)
 have es':b=iT a a:=by
   simpa using (kG c (by simpa using hb) (by simpa using ha)).1 ch
 have eζ':X=oS F:=bl (by rw[<-eb',es',ea',bf]);subst ea' eb' eya' eyb' ew' eζ';let T:=max F o0
 have ac:F< l:=(aQ l F).1 ha;have af:o0< l:=(aQ l _).1 (ce▸r);let f:N->Y:=λ k=>T+(k:Y)
 have s:∀k,f (k+1)=oS (f k):=λ k=>by
   simp[f,Order.succ_eq_add_one,add_assoc]
 have U:∀k,f k< l:=λ k=>by
   induction k with
   |zero=>dsimp only[f];rw[Nat.cast_zero,add_zero];exact qu ac af
   |succ k ih=>rw[s k];exact A.succ_lt ih
 have H:∀k,an (f k)∈M:=λ k=>(aQ l _).2 (U k);let m:=a9 al λ x=>an (f (aT x))
 have j:m∈M:=e8 h (D ![2,1] ck) ![] (e0)
   (λ k=>an (f k)) (H 0) H λ k y=>by
     change y=iT (an (f k)) (an (f k))↔y=an (f (k+1));rw[s k,bf]
 let g:=T+o0;have o:∀k,f k< g:=λ k=>(nR T).strictMono (nQ k)
 have p:an g=zU (zR λ k:N=>an (f k)):=by
   ext z;rw[ar,mU]
   simp only[mR,xE,ar];refine⟨λ⟨ξ,a2,ez⟩=> ?_,λ⟨k,ξ,Q,ez⟩=>⟨ξ,l3 Q (o k),ez⟩⟩
   obtain h1|h1:=lt_or_ge ξ T
   . exact⟨0,ξ,by simpa[f] using h1,ez⟩
   . rw[<-qp h1] at a2 ez
     have⟨k,ek⟩:=lO.1 ((qs T).1 a2);rw[ek] at ez;exact⟨k+1,T+k,(qs T).2 (Nat.cast_lt.2 (n4 k)),ez⟩
 have u:av m al:=ab _ _
 have d:∀k y,I (O k) y∈m↔y=an (f k):=λ k y=>by
   have Q:=aa.2 ⟨k,rfl⟩
   have a3:aF m (O k)=an (f k):=by
     dsimp only[m];rw[ah _ Q,ae]
   exact⟨λ hp=>((aX u Q).2 hp).symm.trans a3,λ ey=>ey▸a3▸a5 u Q⟩
 have i:an g∈M:=by
   obtain⟨cu,ag,bn⟩:=cv h (D ![0,1,2] aJ) ![m] (fC j e0) r (aF m) (λ x hx y _=>⟨λ ey=>ey▸a5 u hx,
    λ hp=>((aX u hx).2 hp).symm⟩) (λ x hx=>(bF h (c _ j _ (a5 u hx))).2)
   have er:an g=zU cu:=by
     rw[p];ext z;simp only[mU,bn,mR,xE]
     exact⟨λ⟨k,hz⟩=>⟨_,⟨O k,aa.2 ⟨k,rfl⟩,((d k _).1 (a5 u (aa.2 ⟨k,rfl⟩))).symm⟩,hz⟩,λ⟨_,⟨x,hx,rfl⟩,
      hz⟩=>by
        obtain⟨k,rfl⟩:=aa.1 hx;exact⟨k,(d k _).1 (a5 u hx)▸hz⟩⟩
   exact er▸c9 h ag
 have V:g< l:=(aQ l g).1 i;let W:=oS g;let J:=oS W;let R:=oS J;have K:W< l:=A.succ_lt V
 have L:J< l:=A.succ_lt K;have P:R< l:=A.succ_lt L;have B:an W∈M:=(aQ l W).2 K
 have C:an J∈M:=(aQ l J).2 L;have E:an R∈M:=(aQ l R).2 P;have q:cL R∈M:=aU P;have⟨bv,bz,bI⟩:=tK F
 have v:cL J⊆cL R:=ay (eS J);have bM:=v bv;have bO:=v bz;have bV:=v bI
 have au:=c _ q _ bM;have ax:=c _ q _ bO;have bW:=c _ q _ bV
 refine dd.2 ⟨m,j,dd.2 ⟨an g,i,?_,dd.2 ⟨an W,B,dd.2 ⟨an J,C,dd.2 ⟨an R,E,dd.2 ⟨cL R,q,(kf c (by
   simpa using B)).2 (by simpa using b5 W),(kf c (by simpa using C)).2 (by simpa using b5 J),(kf c (
    by simpa using E)).2 (by simpa using b5 R),(kG c (by simpa using B) (by simpa using i)).2 (by
     have e:=sA g▸bf g;simpa[W] using e),(kG c (by simpa using C) (by simpa using B)).2 (by
       have e:=sA W▸bf W;simpa[J] using e),(kG c (by simpa using E) (by simpa using C)).2 (by
         have e:=sA J▸bf J;simpa[R] using e),(jw h (by simpa using E) (by simpa using q)).2 ⟨R,by
           simp,by simp⟩,(il c (by simpa using q)).2 ⟨b0,by
        simpa using bM,
        (il c (by simpa using q)).2 ⟨aV (cL F),by
         simpa using bO,
         (il c (by simpa using q)).2 ⟨bY (cL F),by
          simpa using bV,
          (sM h js g2 (λ k=>by
           fin_cases k;(simpa using r);(simpa using au))).2
           (by simpa using (kE _).2 rfl),
          (sM h ig g3 (λ k=>by
           fin_cases k;(simpa using S);(simpa using r);(simpa using ax))).2
           (by simpa using (iJ _ _).2 rfl),
          (sM h g4 g5 (λ k=>by
           fin_cases k;(simpa using S);(simpa using r);(simpa using ax)
           (simpa using au);(simpa using bW))).2
           (by simpa using (j3 _ _).2 rfl),
          (sM h kM g6 (λ k=>by
           fin_cases k;(simpa using S);(simpa using r);(simpa using au)
           (simpa using ax);(simpa using bW);(simpa using a1))).2
           (by
            have dp:=(kY (cG F)).2 rfl;rw[<-aP,sA] at dp;simpa using dp)⟩⟩⟩⟩⟩⟩⟩⟩⟩
 refine⟨(kf c (by simpa using i)).2 (by simpa using b5 g),(cX c (by simpa using r)).2 λ k Q y1 _ y2
  _=>cc.2 λ⟨p1,p2⟩=> ?_,(cX c (by simpa using r)).2 λ e he=>cc.2 λ b1=> ?_,(cX c (by simpa using r)
  ).2 λ k Q=>(cX c (by simpa using r)).2 λ sk cz=>cc.2 λ b2 y hy=>cc.2 λ hp=> ?_,(cX c (by
   simpa using i)).2 λ z hz=> ?_⟩
 . obtain⟨n,rfl⟩:=aa.1 (by simpa using Q)
   have e1:=(d n y1).1 (by
     simpa using (nD c (by simpa using j)).1 p1)
   have e2:=(d n y2).1 (by
     simpa using (nD c (by simpa using j)).1 p2)
   dsimp[sV];simpa using e1.trans e2.symm
 . have cF:e=∅:=by
     simpa using (qA c (by simpa using c _ r e (by simpa using he))).1 b1
   subst cF
   refine⟨cc.2 λ cP=>(nD c (by simpa using j)).2 ?_,cc.2 λ ca=>(nD c (by simpa using j)).2 ?_⟩
   . have az:o0<=F:=by
      obtain h1|h2:=ky.1 cP
      . dsimp[sV] at h1
        exact(bl (by simpa[ce] using h1)).symm.le
      . dsimp[sV] at h2
        exact(aj.1 (by simpa[ce] using h2)).le
     have aW:=(d 0 (an F)).2 (by dsimp[f,T];rw[Nat.cast_zero,add_zero,max_eq_left az])
     simpa[O] using aW
   . have az:F<=Ordinal.omega0:=(aj.1 (by
      dsimp[sV] at ca;simpa[ce] using ca)).le
     have aW:=(d 0 al).2 (by rw[ce];dsimp[f,T];rw[Nat.cast_zero,add_zero,max_eq_right az])
     simpa[O] using aW
 . obtain⟨n,rfl⟩:=aa.1 (by simpa using Q)
   have c0:sk=O (n+1):=by
     simpa[O] using (kG c (by simpa using c _ r sk (by simpa using cz)) (by
       simpa using c _ r _ (by simpa using Q))).1 b2
   have ey:y=an (f n):=(d n y).1 (by
     simpa using (nD c (by simpa using j)).1 hp)
   subst c0 ey;have cb:iT (an (f n)) (an (f n))∈M:=b9 h hy hy;refine dd.2 ⟨_,cb,(kG c (by
     simpa using cb) (by simpa using hy)).2 (by simp),(nD c (by simpa using j)).2 ?_⟩
   have c2:=(d (n+1) (iT (an (f n)) (an (f n)))).2
     (by rw[s n,<-bf])
   simpa using c2
 . have hz':z∈an g:=by simpa using hz
   rw[p,mU] at hz';have⟨t,ht,c3⟩:=hz';obtain⟨n,rfl⟩:=mR.1 ht
   exact(il c (by simpa using r)).2 ⟨O n,by
      simpa using aa.2 ⟨n,rfl⟩,
      dd.2 ⟨an (f n),H n,(nD c (by simpa using j)).2 (by simpa using (d n _).2 rfl),by
        dsimp[sV];simpa using c3⟩⟩
private lemma qv{C:Y}(h:KP (cL C)){φ:SF}(F:φ∈gk)(env:N->Z):φ.Eval (cL C) env:=by
 let M:=cL C;have c:TS M:=h.2.1;simp only[gk,lK,lN,uU] at F
 obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl:=F
 . exact qo h env
 . intro a ha b l;refine cc.2 λ⟨W,X⟩=> ?_
   obtain⟨d,rfl⟩:=(dU a).1 (by simpa using (kf c (by simpa using ha)).1 W)
   obtain⟨e,rfl⟩:=(dU b).1 (by simpa using (kf c (by simpa using l)).1 X);rw[ky,ky];dsimp[sV]
   obtain r|rfl|r:=lY d e
   . exact oI (by simpa using aj.2 r)
   . exact oR (oI (by simp))
   . exact oR (oR (by simpa using aj.2 r))
 . intro a ha;refine cc.2 λ m=>dd.2 ?_
   obtain⟨d,rfl⟩:=(dU a).1 (by simpa using (kf c (by simpa using ha)).1 m);have s:=b9 h ha ha
   exact⟨_,s,(kf c (by simpa using s)).2 (by simpa[<-bf] using b5 (oS d)),(kG c (by simpa using s) (
    by simpa using ha)).2 (by simp)⟩
 . intro x t
   have⟨d,H,J⟩:=(aD (f5 h)).1 t;have m:an d∈M:=(aQ C d).2 H;have g:cL d∈M:=aU H
   exact dd.2 ⟨_,m,dd.2 ⟨_,g,(kf c (by simpa using m)).2 (by simpa using b5 d),(jw h (by
     simpa using m) (by simpa using g)).2 ⟨d,by simp,by simp⟩,by dsimp[sV];simpa using J⟩⟩
 . intro a ha;refine cc.2 λ m=> ?_
   obtain⟨d,rfl⟩:=(dU a).1 (by simpa using (kf c (by simpa using ha)).1 m)
   have g:=aU ((aQ C d).1 ha)
   exact dd.2 ⟨_,g,(jw h (by simpa using ha) (by simpa using g)).2 ⟨d,by simp,by simp⟩⟩
 . intro a ha y1 W y2 X;refine cc.2 λ⟨ac,af⟩=> ?_
   have⟨bt,e1,u1⟩:=(jw h (by simpa using ha) (by simpa using W)).1 ac
   have⟨bI,e2,ag⟩:=(jw h (by simpa using ha) (by simpa using X)).1 af
   cases bl (((by simpa using e1:a=_)).symm.trans (by simpa using e2));dsimp[sV]
   exact((by simpa using u1:y1=_)).trans ((by simpa using ag:y2=_)).symm
 . intro a ha y g;refine cc.2 λ r=> ?_
   have⟨d,_,ey⟩:=(jw h (by simpa using ha) (by simpa using g)).1 r
   have ey':y=cL d:=by simpa using ey
   refine(cX c (by simpa using g)).2 λ x t=> ?_;have hx':x∈y:=by simpa using t
   refine(cX c (by simpa using c y g x hx')).2 λ z K=> ?_
   dsimp[sV];simp only[uS,uN (by omega:(1:N)≠3),uN (by omega:(1:N)≠2)]
   exact ey'▸aH d x (ey'▸hx') z (by simpa using K)
 . intro a ha b l ya hya L j;refine cc.2 λ⟨la,lb,P⟩=> ?_
   have⟨d,Q,az⟩:=(jw h (by simpa using ha) (by simpa using hya)).1 la
   have⟨e,R,k⟩:=(jw h (by simpa using l) (by simpa using j)).1 lb
   have S:d<e:=aj.1 (by
     dsimp[sV] at P;simpa[(by simpa using Q:a=_),(by simpa using R:b=_)] using P)
   have eya':ya=cL d:=by simpa using az
   have eyb':L=cL e:=by simpa using k
   refine⟨by
     dsimp[sV];simpa[eya',eyb'] using aU S,
     (cX c (by simpa using hya)).2 λ z K=>by
      dsimp[sV];simp only[uS,uN (by omega:(3:N)≠4)];exact eyb'▸ay S.le (eya'▸by simpa using K)⟩
 . intro a ha b l ya hya L j;refine cc.2 λ⟨la,lb,s⟩=> ?_
   have⟨d,Q,_⟩:=(jw h (by simpa using ha) (by simpa using hya)).1 la
   have⟨e,R,k⟩:=(jw h (by simpa using l) (by simpa using j)).1 lb;have ea':a=an d:=by simpa using Q
   have u:e=oS d:=bl (by
     have E:b=iT a a:=by
      simpa using (kG c (by simpa using l) (by simpa using ha)).1 s
     rw[<-(by simpa using R:b=an e),E,ea',bf])
   dsimp[sV];simpa[ea',(by simpa using k:L=cL e),u] using kg d
 . intro a ha y g;refine cc.2 λ r=> ?_
   have⟨d,Q,ey⟩:=(jw h (by simpa using ha) (by simpa using g)).1 r;have ea':a=an d:=by simpa using Q
   have ey':y=cL d:=by simpa using ey
   refine⟨cc.2 λ he=> ?_,λ b l L j=>cc.2 λ⟨s,aW⟩=> ?_,cc.2 λ⟨aZ,a1⟩=> ?_⟩
   . have w:d=0:=bl (by
      rw[dh,<-ea'];simpa using (qA c (by simpa using ha)).1 he)
     exact(qA c (by simpa using g)).2 (by simp[ey',w,bu])
   . have⟨e,R,k⟩:=(jw h (by simpa using l) (by simpa using j)).1 aW
     have A:d=oS e:=bl (by
      have E:a=iT b b:=by
       simpa using (kG c (by simpa using ha) (by simpa using l)).1 s
      rw[<-ea',E,(by simpa using R:b=_),bf])
     have eyb':L=cL e:=by simpa using k
     refine(cX c (by simpa using g)).2 λ x t=> ?_;have hx':x∈y:=by simpa using t
     refine(cX c (by simpa using c y g x hx')).2 λ z K=> ?_
     have a2:x∈dP (cL e):=by rwa[<-aP,<-A,<-ey']
     dsimp[sV];simp only[uS,uN (by omega:(3:N)≠5),uN (by omega:(3:N)≠4)]
     exact eyb'▸(dJ.1 a2).1 (by simpa using K)
   . have h0:d≠0:=λ w=>aZ ((qA c (by simpa using ha)).2
      (by simp[ea',w,dh]))
     have a3:∀e <d,d≠oS e:=λ e i A=>a1
      ((il c (by simpa using ha)).2 ⟨an e,by
       simpa[ea'] using aj.2 i,
       (kG c (by simpa using ha) (by simpa using c a ha _ (ea'▸aj.2 i))).2 (by
         have E:=bf e;rw[<-A,<-ea'] at E;simpa using E)⟩)
     refine(cX c (by simpa using g)).2 λ x t=> ?_
     have⟨e,i,T⟩:=(aD (bw h0 a3)).1 (ey'▸show x∈y by simpa using t);have p:an e∈a:=ea'▸aj.2 i
     have q:cL e∈M:=aU
      (l3 i ((aQ C d).1 (ea'▸ha)))
     exact(il c (by simpa using ha)).2 ⟨an e,by
      simpa using p,
      dd.2 ⟨cL e,q,(jw h (by simpa using c a ha _ p) (by simpa using q)).2 ⟨e,by simp,by simp⟩,by
        dsimp[sV];simpa using T⟩⟩
 . intro a ha;refine cc.2 λ m=> ?_
   obtain⟨d,rfl⟩:=(dU a).1 (by simpa using (kf c (by simpa using ha)).1 m);have⟨B,_,_⟩:=jk h d ha
   have bd:zU (zU (cT d))∈M:=c9 h (c9 h B)
   refine dd.2 ⟨_,B,dd.2 ⟨_,bd,(cX c (by simpa using ha)).2 λ v hv y g=>mN.2 ?_⟩⟩
   have hv':v∈an d:=by simpa using hv
   rw[jw h (by simpa using c _ ha v hv') (by simpa using g)];dsimp only[sV]
   rw[nD c (by simpa using B)];change (y∈(cT d).sUnion.sUnion/\(I v y)∈cT d)↔(∃U,v=an U/\y=cL U)
   obtain⟨e,i,rfl⟩:=(ar d v).1 hv'
   have V:aF (cT d) (an e)=cL e:=by
     dsimp only[cT];rw[ah _ hv',a4]
   exact⟨λ⟨_,o⟩=>⟨e,rfl,((aX (ab _ _) hv').2 o).symm.trans V⟩,λ⟨_,u,bk⟩=>by
      cases bl u;subst bk
      have o:I (an e) (cL e)∈cT d:=by
       have:=a5 (f:=cT d) (ab _ _) hv';rwa[V] at this
      exact⟨mU.2 ⟨{an e,cL e},mU.2 ⟨_,o,by simp[I]⟩,by simp⟩,o⟩⟩
 . exact tg h env
private lemma ra{p:Z}(h:KP p){r t}(w:r∈p)(y:t∈p):(dK al).sep (λ s=>∃n:N,av s (O n)/\(∀i∈O n,I (aF s
  i) t∈r)/\(∀i∈O n,∀c∈O n,c=iT i i->(I (aF s c) (aF s i))∈r))∈p:=
 let k:aq 4 (λ v=>∃l∈v 1,av (v 0) l/\(∀i∈l,∀q∈v 0,∀u∈q,∀x∈u,q=I i x->(I x (v 3))∈v 2)/\(∀i∈l,∀c∈l,c=
  iT i i->∀e∈v 0,∀m∈e,∀f∈m,e=I c f->∀g∈v 0,∀o∈g,∀j∈o,g=I i j->(I f j)∈v 2)):=ap 1 (G (D ![0,4] cM) (
  G (aw 4 (aB 0 5 (D ![6,3,2] aJ))) (aw 4 (aw 4 ((D ![6,5] ck).imp
   (aB 0 6 (aB 0 5 (D ![7,8,2] aJ))))))))
 bD h k ![al,r,t] (fC (a7 h) (fC w (fC y e0))) (fW h (a7 h)) λ _ _=>⟨λ⟨n,d,z,A⟩=>⟨O n,aa.2 ⟨n,rfl⟩,d
  ,λ i a=>(ad d a).2 (z i a),λ i a c b B=>(ad d b).2 ((ad d a).2 (A i a c b B))⟩,λ⟨l,C,d,z,A⟩=>by
  obtain⟨n,rfl⟩:=aa.1 C
  exact⟨n,d,λ i a=>(ad d a).1 (z i a),λ i a c b B=>(ad d a).1 ((ad d b).1 (A i a c b B))⟩⟩
private def sR(x y i:N):N:=if i=0 then x else y
private lemma r3{J:Z}(h:KP J){K}(L:K∈J)(M:av K al)(b:N->N)(bk:∀n,aF K (O n)=O (b n))(bn:∀p,iG p=
  .mem 0 1->gF p=2->(b p%2=1↔b (oj (.mem 0 1) 2 (sR (aT (aF (eh p) (O 0))) (aT (aF (eh p) (O 1)))))%
  2=1)):(cm al al).sep (λ z=>∃x y:N,z=I (O x) (O y)/\b (oj (.mem 0 1) 2 (sR x y))%2=1)∈J:=by
 let P (H:N):=(G (dM (1:F0 9) 7) (qG (0:F0 9) (fM (2:F0 11) 3 4 1
    (eV 6 5 1 (G (dE 11 8) (G (dT 2 12) (dX 12 (dX 12 (G (dT 0 16) (G (dT 1 17) (G (dy 13 16 (dE 18
     9)) (G (dy 13 17 (dE 18 10)) (dT H 14)))))))))))))
 have E:=a7 h;have bt:av jE al:=ab _ _
 have p8:∀i:F0 7,(![eN,fG,nx,jE,K,al,cY (.mem 0 1)]:F0 7->Z) i∈J:=λ i=>by
  fin_cases i
  exacts [gK h,jg h,oi h,kR h,L,E,gU h _]
 let Q (S:Z) (R:Z->Z->Prop):=∀o∈K,∀T∈o,∀F∈T,o=I S F->∀s∈jE,∀U∈s,∀d∈U,s=I F d->∃k∈d,∃t∈k,∃l∈d,∃w∈l,d=
   I t w/\R t w
 have tw:∀(p:N) {R},Q (O p) R↔R (O (b p%2)) (O (b p/2)):=λ p=>(ad M (aa.2 ⟨p,rfl⟩)).trans
    (bk p▸dm bt (aa.2 ⟨b p,rfl⟩) (mM (b p)))
 have v:∀H x y,H<2->(b (oj (.mem 0 1) 2 (sR x y))%2=H↔∃S∈J,S∈al/\∃k∈I (O x) (O y),∃V∈k,∃l∈I (O x) (O
  y),∃W∈l,I (O x) (O y)=I V W/\∀A∈eN,∀X∈A,∀f∈X,A=I S f->∃ac∈f,∃fc∈ac,∃af∈f,∃tc∈af,f=I fc tc/\∀B∈fG,∀
  ag∈B,∀cf∈ag,B=I fc cf->∀C∈nx,∀am∈C,∀g∈am,C=I tc g->∃au∈g,∃m∈au,∃ax∈g,∃u∈ax,g=I m u/\Q S λ t _=>cf=
  cY (.mem 0 1)/\m=O 2/\∃i0∈m,∃az∈m,i0=O 0/\az=O 1/\(∀q∈u,∀r∈q,∀z∈r,q=I i0 z->z=V)/\(∀q∈u,∀r∈q,∀z∈r,
  q=I az z->z=W)/\t=O H):=λ H x y _=>⟨λ hv=>by
    let p:=oj (.mem 0 1) 2 (sR x y);have F:=ft (.mem 0 1) 2 (sR x y)
    have du:av (eh p) (O (gF p)):=(ak.1 (jF (br p).2)).1
    have z0:O 0∈O (gF p):=F.2.1.symm▸ai.2 (by omega)
    have z1:O 1∈O (gF p):=F.2.1.symm▸ai.2 (by omega)
    exact⟨_,bc h p,aa.2 ⟨p,rfl⟩,aN.2 ⟨_,_,rfl,(cQ p).2 ((tw p).2 ⟨cA cY F.1,cA O F.2.1,_,z0,_,z1,rfl
     ,rfl,(ad du z0).2 (ju (by omega)),(ad du z1).2 (ju (by omega)),cA O hv⟩)⟩⟩,
   λ⟨_,_,hp,hx⟩=>by
    obtain⟨p,rfl⟩:=aa.1 hp;have⟨_,_,ep,hq⟩:=aN.1 hx;obtain⟨rfl,rfl⟩:=pI.1 ep
    obtain⟨ef,hl,_,z0,_,z1,rfl,rfl,h0,h1,hv⟩:=(tw p).1 ((cQ p).1 hq)
    have du:av (eh p) (O (gF p)):=(ak.1 (jF (br p).2)).1;have cg:=bn p (eU ef) (ao hl)
    rw[(ad du z0).1 h0,(ad du z1).1 h1,ae,ae] at cg;have:=ao hv;omega⟩
 have j:∀x y,(∃V W,I (O x) (O y)=I (O V) (O W)/\b (oj (.mem 0 1) 2 (sR V W))%2=1)↔b (oj (.mem 0 1) 2
  (sR x y))%2=1:=λ x y=>⟨λ⟨_,_,e,h1⟩=>by
    have⟨e1,e2⟩:=pI.1 e;exact ao e1▸ao e2▸h1,λ h1=>⟨x,y,rfl,h1⟩⟩
 have a1:∀{z},z∈cm al al->∃x y,z=(I (O x) (O y)):=λ hz=>
  let⟨_,a,_,c,e⟩:=aM.1 hz;let⟨x,ex⟩:=aa.1 a;let⟨y,ey⟩:=aa.1 c;⟨x,y,by rw[e,ex,ey]⟩
 exact lV h (P 1) (P 0) _ p8 (b7 h E E) _ (λ _ hz=>let⟨x,y,e⟩:=a1 hz;e▸(j x y).trans (v 1 x y (by
   omega))) λ _ hz=>let⟨x,y,e⟩:=a1 hz;e▸(nC (j x y)).trans ((by omega:¬_=1↔_=0).trans (v 0 x y (by
     omega)))
private lemma jG{α:Y}(ox:CA α)(hc:∀x∈cL α,bK (cL α) x)(oA:jH (cL α)):RI α:=by
 refine⟨ox,λ β xO=> ?_⟩;let N_:=cL α;have h:KP N_:=ox.2.2;have ux:iL α:=f5 h
 let j2:=max β o0;let a3:=oS j2;have k3:a3<α:=ux.succ_lt (qu xO ox.1)
 have vn:β<a3:=l2 (xL _ _) (lT j2);have ea:o0<a3:=l2 (xR _ _) (lT j2);let X:=an a3
 have vo:X∈N_:=(aQ α a3).2 k3;have uT:TS X:=(b5 a3).1
 have oB:∀n:N,O n∈X:=λ n=>bZ n▸aj.2 (l3 (nQ n) ea)
 have vp:∀(g:N->Z) (n:N),∃y∈X,∀j <n,y≠g j:=λ g n=>by
  have:∃m:F0 (n+1),∀j:F0 n,O m.1≠g j.1:=bC λ eX=>by
      have ex:∀m:F0 (n+1),∃j:F0 n,O m.1=g j.1:=λ m=>bC λ h'=>eX ⟨m,λ j hj=>h' ⟨j,hj⟩⟩
      have inj:fI (λ m:F0 (n+1)=>cH (ex m)):=λ a b he=>fX (ao
          ((cS (ex a)).trans ((cA (λ j:F0 n=>g j.1) he).trans (cS (ex b)).symm)))
      exact absurd (Fintype.card_le_of_injective _ inj) (by simp)
  have⟨m,hm⟩:=this;exact⟨O m.1,oB m.1,λ j hj=>hm ⟨j,hj⟩⟩
 obtain⟨cg,fe,wk,xP,ml,ag,am⟩:=rV h vo (hc X vo) vp
 let T:Z:=(dK al).sep λ s=>∃(n:N) (b:N->N),s=bp n b/\jm cg gk n b;have xQ:T∈N_:=pv h cg fe wk xP gk
 have sb:kK T:=by
  refine⟨λ _ K=>(mS.1 K).1,?_,λ s hs m n hG dj=> ?_⟩
  . have mr:bp 0 (λ _=>0)=∅:=zE λ z=>⟨λ K=>by rcases bo.1 K with ⟨_,hx,_⟩;exact(nE _ hx).elim,λ K=>(
    nE _ K).elim⟩
    refine mS.2 ⟨mr▸e6 0 _,0,λ _=>0,mr.symm,?_⟩
    refine⟨?_,?_,?_,?_,?_,?_,?_,?_⟩<;>(intro _ hp;exact(nZ _ hp).elim)
  . obtain⟨n',b,rfl,mt,c2,c3,c4,c5,c6,c7,c8⟩:=(mS.1 hs).2
    have en:=ao (jv (ab _ _) hG);subst en;rw[kV dj b]
    exact mS.2 ⟨e6 m b,m,b,rfl,λ p hp r hr=>mt p (l1 hp dj) r (l1 hr dj),λ p hp r hr=>c2 p (l1 hp dj
     ) r (l1 hr dj),λ p hp=>c3 p (l1 hp dj),λ p hp=>c4 p (l1 hp dj),λ p hp r hr=>c5 p (l1 hp dj) r (
     l1 hr dj),λ p hp r1 h1 r2 h2=>c6 p (l1 hp dj) r1 (l1 h1 dj) r2 (l1 h2 dj),λ p hp r hr=>c7 p (l1
     hp dj) r (l1 hr dj),λ p hp=>c8 p (l1 hp dj)⟩
 have vq:ou T:=by
  let Y_:={z:Z|z∈N_/\z∉X};have wm:CT Y_:=sK.2 ((sK.1 (jA ox.2.1)).mono λ _ K=>K.1)
  let hY:N->Y:=q4 a3 λ _=>oS
  have og:∀k,a3<=hY k/\hY k<α:=λ k=>by
    induction k with
    |zero=>exact⟨le_refl a3,k3⟩
    |succ _ ih=>exact⟨e3 ih.1 (lT _).le,ux.succ_lt ih.2⟩
  have wn:∀{a b},a<b->hY a<hY b:=by
    intro a b;induction b with
    |zero=>intro h';omega
    |succ _ ih=>
      intro h';exact(n8.1 h').elim (λ hl=>l3 (ih hl) (lT _)) (λ e=>e▸lT _)
  have wo:Infinite Y_:=Infinite.of_injective
    (λ k:N=>(⟨an (hY k),(aQ α _).2 (og k).2,λ hm=>nG (og k).1 (aj.1 hm)⟩:Y_))
    λ a b he=>by
      have eo:=bl (sJ he);obtain hl|rfl|hl:=lY a b
      . exact(ne_of_lt (wn hl) eo).elim
      . rfl
      . exact(ne_of_gt (wn hl) eo).elim
  let d0:N≃ Y_:=cI (@nonempty_equiv_of_countable N Y_ iI iI wm wo)
  let cP (k:N):{z//z∈N_}:= @dite _ (k%2=0) (pD _)
      (λ _=>⟨cg (k/2),h.2.1 _ vo _ (ag (k/2))⟩)
      (λ _=>⟨(d0 (k/2)).1,(d0 (k/2)).2.1⟩)
  have oE:∀r,(cP (2*r)).1=cg r:=λ r=>by
    dsimp only[cP];rw[d1 (by omega)];simp
  have o2:∀z∈N_,∃k,(cP k).1=z:=λ z K=>by
    by_cases h4:z∈X
    . obtain⟨r,rfl⟩:=am z h4;exact⟨2*r,oE r⟩
    . let l:=d0.symm ⟨z,K,h4⟩;refine⟨2*l+1,?_⟩
      dsimp only[cP];rw[d2 (by omega)];have hd:(2*l+1)/2=l:=by omega
      rw[hd];change (d0 (d0.symm ⟨z,K,h4⟩)).1=z;rw[eY]
  have se:fI (λ k=>(cP k).1):=λ a b he=>by
    by_cases L:a%2=0<;>by_cases hb:b%2=0<;>(dsimp only[cP] at he;simp only[L,hb,↓reduceDIte] at he)
    . have:=ml he;omega
    . exact((d0 (b/2)).2.2 (he▸ag _)).elim
    . exact((d0 (a/2)).2.2 (he.symm▸ag _)).elim
    . have:=d0.injective (sX he);omega
  have sk:∀k r,(cP k).1∈cg r↔k%2=0/\cg (k/2)∈cg r:=λ k r=>⟨λ hm=>by
      have vr:=uT _ (ag r) _ hm
      by_cases he:k%2=0
      . dsimp only[cP] at hm;rw[d1 he] at hm;exact⟨he,hm⟩
      . dsimp only[cP] at vr;rw[d2 he] at vr;exact((d0 (k/2)).2.2 vr).elim,
     λ⟨he,hm⟩=>by dsimp only[cP];rw[d1 he];exact hm⟩
  let cu (p k:N):Z:=(cP (td p k)).1
  have pk:∀p {k},k< gF p->td p k=aT (aF (eh p) (O k)):=λ _ {_} hk=>i1 hk
  have sl:∀{p r},gF p=gF r->eh p=eh r->cu p=cu r:=λ el et=>funext λ _=>by unfold cu td;rw[el,et]
  let b1 (p:N):Prop:=(iG p).Eval N_ (cu p)
  let lf (p:N):N:=match iG p with
    | .all i ψ=> @dite _ (∃k,¬ψ.Eval N_ (uP (cu p) i (cP k).1)) (pD _) (λ hx=>cH hx) (λ _=>0)
    |_=>0
  let bV (p:N):N:=2*lf p+ @ite _ (b1 p) (pD _) 1 0
  have tV:∀p,bV p%2=1↔b1 p:=λ p=>by
    by_cases hs:b1 p
    . simp[bV,hs]
    . simp[bV,hs]
  have wV:∀p,bV p/2=lf p:=λ p=>by
    by_cases hs:b1 p
    . simp[bV,hs];omega
    . simp[bV,hs]
  have vs:∀{p i r j},i< gF p->j< gF r->(aF (eh p) (O i)=aF (eh r) (O j)↔td p i=td r j):=λ{p i r j}
    hi hj=>by
      rw[pk p hi,pk r hj];obtain⟨a,L⟩:=aa.1 ((ak.1 (jF (br p).2)).2 _ (ai.2 hi))
      obtain⟨b,hb⟩:=aa.1 ((ak.1 (jF (br r).2)).2 _ (ai.2 hj))
      rw[show aF (eh p) (O i)=O a from L,show aF (eh r) (O j)=O b from hb,ae,ae,ao.eq_iff]
  refine⟨bV,λ n=>mS.2 ⟨e6 n bV,n,bV,rfl,λ p _ r _ ef el et=>by
    simp only[tV,b1,ef,sl el et],
    λ p _ r _ i hi j hj ep er xV mr e1=>by
      simp only[tV,b1,ep,er,sV,cu];rw[(vs (by omega) hi).1 mr,(vs xV hj).1 e1],
    λ p _ i hi j hj ep=>by simp only[tV,b1,ep,sV,cu,se.eq_iff,vs hi hj],
    λ p _ i hi j hj ep zr=>by
      simp only[tV,b1,ep,sV,cu];have ej:td p j=2*(aT (aF (eh p) (O j))/2):=by rw[pk p hj];omega
      rw[ej,oE,sk,pk p hi],
    λ p _ r _ ep el et=>by simp only[tV,b1,ep,sV,sl el et],
    λ p _ r1 _ r2 _ ep m3 na t1 t2=>by simp only[tV,b1,ep,sV];rw[<-sl m3 t1,<-sl na t2],
    λ p _ r _ i hi ep el=> ?_,
    λ p _=>⟨λ xX=>(tV p).2 (qv h xX _),λ k _ ψ hd hr es=>(tV p).2 (by
      dsimp only[b1];rw[es];exact qq h hd hr _ (λ i=>(cP _).2)),λ k _ ψ hd hr ec=>(tV p).2 (by
        dsimp only[b1];rw[ec];exact qt h hd hr _ (λ i=>(cP _).2))⟩⟩⟩
  have wq:=(ak.1 (jF (br p).2)).1;have wr:av (eh r) (O (gF p)):=el▸(ak.1 (jF (br r).2)).1
  have ws:∀k,aF (eh r) (O i)=O k->gc (O (gF p)) (eh p) (O i) (O k) (eh r)->((iG r).Eval N_ (cu r)↔(
   iG r).Eval N_ (uP (cu p) i (cP k).1)):=λ k xY hu=>bH _ λ l _=>by
      have er:=(gh hi wq wr).1 hu
      by_cases vt:l=i
      . subst vt;simp only[uS,cu,pk r (el▸hi),xY,ae]
      . simp only[uN vt,cu,td,<-el]
        by_cases sm:l< gF p;· rw[d1 sm,d1 sm,er,gv sm,uN vt];rfl
        . simp[sm]
  refine⟨λ hu vu=> ?_,λ hu vv wt=> ?_⟩
  . obtain⟨k,hk⟩:=aa.1 ((ak.1 (jF (br r).2)).2 _ (ai.2 (el▸hi)))
    have hs:=(tV p).1 vu;simp only[b1,ep] at hs
    exact(tV r).2 ((ws k hk (hk▸hu)).2 (hs (cP k).1 (cP k).2))
  . change gc _ _ _ (O (bV p/2)) _ at hu;rw[wV p] at hu
    have g6:∃k,¬(iG r).Eval N_ (uP (cu p) i (cP k).1):=bC λ eX=>vv ((tV p).2 (by
        simp only[b1,ep];intro z K;obtain⟨k,rfl⟩:=o2 z K;exact bC λ h'=>eX ⟨k,h'⟩))
    have ew:lf p=cH g6:=by dsimp only[lf];rw[ep];dsimp only;exact d1 g6
    rw[ew] at hu
    have vw:aF (eh r) (O i)=O (cH g6):=by
      rw[(gh hi wq wr).1 hu,gv hi,uS]
    exact(cS g6) ((ws _ vw hu).1 ((tV r).1 wt))
 obtain⟨fb,wu,wv,_,b,pl,x0⟩:=oA T xQ sb vq
 have fq:∀n,jm cg gk n b:=λ n=>by
  obtain⟨n',M,he,mt,c2,c3,c4,c5,c6,c7,c8⟩:=(mS.1 (x0 n)).2;have x1:av (bp n b) (O n):=ab _ _
  have ww:av (bp n' M) (O n'):=ab _ _;rw[<-he] at ww;have en:n=n':=ao (jv x1 ww);subst en
  have eb:∀k <n,b k=M k:=λ k hk=>by
    have hk':=ai.2 hk
    have e1:aF (bp n b) (O k)=O (b k):=by
      dsimp[bp];rw[ah _ hk',ae]
    have e2:aF (bp n M) (O k)=O (M k):=by
      dsimp[bp];rw[ah _ hk',ae]
    have e:=e1.symm.trans ((cA (λ f=>aF f (O k)) he).trans e2);exact ao e
  exact⟨λ p hp r hr=>by
    dsimp at mt⊢;simpa only[eb p hp,eb r hr] using mt p hp r hr,
    λ p hp r hr=>by dsimp at c2⊢;simpa only[eb p hp,eb r hr] using c2 p hp r hr,
    λ p hp=>by dsimp at c3⊢;simpa only[eb p hp] using c3 p hp,
    λ p hp=>by dsimp at c4⊢;simpa only[eb p hp] using c4 p hp,
    λ p hp r hr=>by dsimp at c5⊢;simpa only[eb p hp,eb r hr] using c5 p hp r hr,
    λ p hp r1 h1 r2 h2=>by
      dsimp at c6⊢;simpa only[eb p hp,eb r1 h1,eb r2 h2] using c6 p hp r1 h1 r2 h2,
    λ p hp r hr=>by dsimp at c7⊢;simpa only[eb p hp,eb r hr] using c7 p hp r hr,
    λ p hp=>by dsimp at c8⊢;simpa only[eb p hp] using c8 p hp⟩
 let Tr (p:N):Prop:=b p%2=1;let E (x y:N):Prop:=Tr (oj (.mem 0 1) 2 (sR (x) (y)))
 have fv:∀φ m,a6 φ<=m->∀v,Tr (oj φ m v)↔a8 E v φ:=by
  intro φ;induction φ with
  |mem i j=>
    intro m hm v;dsimp[a6] at hm;have hi:i<m:=by omega
    have hj:j<m:=by omega
    let p:=oj (.mem i j) m v;let r:=oj (.mem 0 1) 2 (sR (v i) (v j))
    have sp:=ft (.mem i j) m v;have sr:=ft (.mem 0 1) 2 (sR (v i) (v j))
    exact(fq (max p r+1)).2.1 p (by omega) r (by omega) i (sp.2.1▸hi) j (sp.2.1▸hj) sp.1 sr.1 (by
      rw[sr.2.1];omega) ((ju (by omega)).trans (ju hi).symm) ((ju (by omega)).trans (ju hj).symm)
  |eq i j=>
    intro m hm v;dsimp[a6] at hm;have hi:i<m:=by omega
    have hj:j<m:=by omega
    let p:=oj (.eq i j) m v;have sp:=ft (.eq i j) m v;exact((fq (p+1)).2.2.1 p (by omega) i (sp.2.1▸
      hi) j (sp.2.1▸hj) sp.1).trans (by rw[ju hi,ju hj,ao.eq_iff];rfl)
  |neg ψ ih=>
    intro m hm v;let p:=oj (.neg ψ) m v;let r:=oj ψ m v;have sp:=ft (.neg ψ) m v;have sr:=ft ψ m v
    exact((fq (max p r+1)).2.2.2.2.1 p (by omega) r (by omega) (by rw[sp.1,sr.1]) (by
      rw[sp.2.1,sr.2.1]) (by rw[sp.2.2,sr.2.2])).trans (nC (ih m hm v))
  |conj hI hK x3 x4=>
    intro m hm v;dsimp[a6] at hm;let p:=oj (.conj hI hK) m v;let r1:=oj hI m v;let r2:=oj hK m v
    have sp:=ft (.conj hI hK) m v;have vx:=ft hI m v;have s2:=ft hK m v
    exact((fq (max (max p r1) r2+1)).2.2.2.2.2.1 p (by omega) r1 (by omega) r2 (by omega) (by
      rw[sp.1,vx.1,s2.1]) (by rw[sp.2.1,vx.2.1]) (by rw[sp.2.1,s2.2.1]) (by rw[sp.2.2,vx.2.2]) (by
        rw[sp.2.2,s2.2.2])).trans (aC (x3 m (e3 (xL _ _) hm) v) (x4 m (e3 (xR _ _) hm) v))
  |all i ψ ih=>
    intro m hm v;dsimp[a6] at hm;have hi:i<m:=by omega
    have wx:a6 ψ<=m:=e3 (xR _ _) hm;let p:=oj (.all i ψ) m v;have sp:=ft (.all i ψ) m v
    have wy:∀x,gc (O (gF p)) (eh p) (O i) (O x) (eh (oj ψ m (uP v i x))):=λ x=>by
      rw[sp.2.1,sp.2.2,(ft ψ m (uP v i x)).2.2]
      refine(gh hi (ab _ _) (ab _ _)).2 (bA (ab _ _) (ab _ _) λ z K=> ?_);obtain⟨k,x6,rfl⟩:=aG.1 K
      rw[gv x6,ah _ K,ae]
      by_cases wz:k=i;· subst wz;simp
      . simp[wz,ah _ K,ae]
    refine⟨λ vu x=> ?_,λ eX=>bC λ vv=> ?_⟩
    . let r:=oj ψ m (uP v i x);have sr:=ft ψ m (uP v i x)
      have vw:aF (eh r) (O i)=O x:=by simpa using (ju hi:aF (eh r) _=_)
      exact(ih m wx _).1 (((fq (max p r+1)).2.2.2.2.2.2.1 p (by omega) r (by omega) i (sp.2.1▸hi) (
       by rw[sp.1,sr.1]) (by rw[sp.2.1,sr.2.1])).1 (vw.symm▸wy x) vu)
    . let w:=b p/2;let r:=oj ψ m (uP v i w)
      have sr:=ft ψ m (uP v i w);exact((fq (max p r+1)).2.2.2.2.2.2.1 p (by omega) r (by omega) i (
        sp.2.1▸hi) (by rw[sp.1,sr.1]) (by rw[sp.2.1,sr.2.1])).2 (wy w) vv ((ih m wx _).2 (eX w))
 have dp:∀x r,E x (2*r)↔x%2=0/\cg (x/2)∈cg r:=λ x r=>by
  let p:=oj (.mem 0 1) 2 (sR (x) (2*r));have sp:=ft (.mem 0 1) 2 (sR (x) (2*r))
  have h0:aF (eh p) (O 0)=O x:=ju (by omega);have h1:aF (eh p) (O 1)=O (2*r):=ju (by omega)
  have sn:=(fq (p+1)).2.2.2.1 p (by omega) 0 (by rw[sp.2.1];omega) 1 (by rw[sp.2.1];omega)
    sp.1 (by rw[h1,ae];omega)
  rw[h0,h1,ae,ae,show 2*r/2=r by omega] at sn;exact sn
 have eg:∀φ∈gk,a8 E (λ _=>0) φ:=λ φ x7=>by
  let p:=oj φ (a6 φ) (λ _=>0);have sp:=ft φ (a6 φ) (λ _=>0)
  exact(fv φ _ (le_refl _) _).1 (((fq (p+1)).2.2.2.2.2.2.2 p (by omega)).1 (sp.1▸x7))
 have wA:∀{k ψ},ψ.IsDelta0->co ψ<k->∀v,a8 E v (nO k ψ):=λ{k ψ} hd hr v=>by
    let m:=max (a6 (nO k ψ)) (k+3);let p:=oj (nO k ψ) m v;have sp:=ft (nO k ψ) m v;exact(fv _ m (xL
      _ _) v).1 (((fq (p+1)).2.2.2.2.2.2.2 p (by omega)).2.1 k (by rw[sp.2.1];omega) ψ hd hr sp.1)
 have wB:∀{k ψ},ψ.IsDelta0->co ψ<k->∀v,a8 E v (nS k ψ):=λ{k ψ} hd hr v=>by
    let m:=max (a6 (nS k ψ)) (k+4);let p:=oj (nS k ψ) m v;have sp:=ft (nS k ψ) m v;exact(fv _ m (xL
      _ _) v).1 (((fq (p+1)).2.2.2.2.2.2.2 p (by omega)).2.2 k (by rw[sp.2.1];omega) ψ hd hr sp.1)
 have va:∀x y,(∀z,E z x↔E z y)->x=y:=λ x y h5=>by
  simpa[a8] using (bB.1 (eg rW (by unfold gk;repeat (first|exact .head _|apply lM _)) x y)) λ z=>
   l6.2 (by simpa[a8] using h5 z)
 have hq:∀a b,px E a->px E b->E a b\/a=b\/E b a:=λ a b L hb=>by
  have H:=bB.1 (eg tm (by unfold gk;repeat (first|exact .head _|apply lM _)) a b)
    ⟨(iM kd) (by simpa using L),(iM kd) (by simpa using hb)⟩
  rw[ik,ik] at H;simpa[a8] using H
 have wC:∀a,px E a->∃sa,px E sa/\rZ E sa a:=λ a L=>by
  obtain⟨sa,h1,h2⟩:=cV.1 (bB.1 (eg tn (by unfold gk;repeat (first|exact .head _|apply lM _)) a) ((iM
   kd) (by simpa using L)))
  exact⟨sa,by
    simpa using (iP kd) h1,
    by simpa using (iP jn) h2⟩
 have vy:∀x,∃a y,px E a/\rb E a y/\E x y:=λ x=>by
  obtain⟨a,h1⟩:=cV.1 (eg ur (by unfold gk;repeat (first|exact .head _|apply lM _)) x)
  have⟨y,ho,hl,hm⟩:=cV.1 h1
  exact⟨a,y,by
    simpa using (iP kd) ho,
    by simpa using (iP gB) hl,by simpa[a8] using hm⟩
 have b2:∀a,px E a->∃y,rb E a y:=λ a L=>by
  obtain⟨y,hl⟩:=cV.1 (bB.1 (eg ub (by unfold gk;repeat (first|exact .head _|apply lM _)) a) ((iM kd)
   (by simpa using L)));exact⟨y,by simpa using (iP gB) hl⟩
 have fz:∀{a y1 y2},rb E a y1->rb E a y2->y1=y2:=λ{a y1 y2} m3 na=>by
  simpa[a8] using bB.1 (eg tq (by unfold gk;repeat (first|exact .head _|apply lM _)) a y1 y2) ⟨(iM
   gB) (by simpa using m3),(iM gB) (by simpa using na)⟩
 have vz:∀{a y x z},rb E a y->E x y->E z x->E z y:=λ{a y x z} hl hx K=>by
  have H:=bB.1 (eg ut (by unfold gk;repeat (first|exact .head _|apply lM _)) a y)
    ((iM gB) (by simpa using hl))
  have H1:=(iP b4) H x (by simpa using hx);simpa[a8] using (iP b4) H1 z (by simpa using K)
 have dr:∀{a b ya yb},rb E a ya->rb E b yb->E a b->E ya yb/\∀z,E z ya->E z yb:=λ{a b ya yb} la lb hL
   =>by
  obtain⟨h1,h2⟩:=bB.1 (eg ts (by unfold gk;repeat (first|exact .head _|apply lM _)) a b ya yb) ⟨(iM
   gB) (by simpa using la),(iM gB) (by simpa using lb),by simpa[a8] using hL⟩
  exact⟨by
    simpa[a8] using h1,λ z K=>
    by simpa[a8] using (iP b4) h2 z (by simpa using K)⟩
 have pn:∀{a sa ya st},rb E a ya->rb E sa st->rZ E sa a->E a st:=λ{a sa ya st} la ls hs=>by
    have H:=bB.1 (eg tt (by unfold gk;repeat (first|exact .head _|apply lM _)) a sa ya st)
      ⟨(iM gB) (by simpa using la),(iM gB) (by simpa using ls),(iM jn) (by simpa using hs)⟩
    simpa[a8] using H
 let Er:Z:=(cm al al).sep λ z=>∃x y:N,z=I (O x) (O y)/\E x y
 have F:∀x y,I (O x) (O y)∈Er↔E x y:=λ x y=>⟨λ hm=>by
    rcases (mS.1 hm).2 with ⟨x',y',ep,he⟩;rcases pI.1 ep with ⟨e1,e2⟩;cases ao e1;cases ao e2;exact
     he,
    λ he=>mS.2 ⟨aM.2 ⟨_,aa.2 ⟨x,rfl⟩,_,aa.2 ⟨y,rfl⟩,rfl⟩,x,y,rfl,he⟩⟩
 have ht:Er∈N_:=r3 h wu wv b pl λ p ef el=>by
  let r:=oj (.mem 0 1) 2 (sR (aT (aF (eh p) (O 0))) (aT (aF (eh p) (O 1))))
  have sr:=ft (.mem 0 1) 2 (sR (aT (aF (eh p) (O 0))) (aT (aF (eh p) (O 1))));have wF:=jF (br p).2
  refine(fq (max p r+1)).1 p (by omega) r (by omega) (ef.trans sr.1.symm) (el.trans sr.2.1.symm) (bA
   (ak.1 wF).1
      (by change av (eh r) (O (gF p));rw[el,sr.2.2];exact ab _ _) λ z K=> ?_)
  have x8:z∈O 2:=el▸(K:z∈O (gF p));obtain⟨k,zw,rfl⟩:=aG.1 x8;obtain⟨nk,vA⟩:=aa.1 ((ak.1 wF).2 _ K)
  have hnk':aF (eh p) (O k)=O nk:=vA;obtain rfl|rfl:=(show k=0\/k=1 by omega)
  . change _=aF (eh r) _;rw[ju (by omega),sR,i1 rfl,hnk',ae]
  . change _=aF (eh r) _;rw[ju (by omega),sR,i2 one_ne_zero,hnk',ae]
 let po:Z:=al.sep λ ka=>px E (aT ka)
 have hM:po∈N_:=by
  let dO:aq 3 (λ v=>(∀b∈v 1,I b (v 0)∈v 2->∀c∈v 1,I c b∈v 2->(I c (v 0))∈v 2)/\(∀b∈v 1,I b (v 0)∈v 2
   ->∀c∈v 1,I c b∈v 2->∀d∈v 1,I d c∈v 2->(I d b)∈v 2)):=(G (aw 1 ((D ![3,0,2] aJ).imp
      (aw 1 ((D ![4,3,2] aJ).imp (D ![4,0,2] aJ))))) (aw 1 ((D ![3,0,2] aJ).imp (aw 1 ((D ![4,3,2]
       aJ).imp (aw 1 ((D ![5,4,2] aJ).imp (D ![5,3,2] aJ))))))))
  exact bD h dO ![al,Er] (fC (a7 h) (fC ht e0)) (a7 h) λ ka ki=>by
      obtain⟨a,rfl⟩:=aa.1 ki;rw[ae]
      have bO:∀{Q:N->Prop},(∀z∈al,Q (aT z))↔∀k,Q k:=⟨λ H k=>by
         simpa[ae] using H _ (aa.2 ⟨k,rfl⟩),
         λ H z K=>by rcases aa.1 K with ⟨k,rfl⟩;simpa[ae] using H k⟩
      dsimp
      exact⟨λ⟨h1,h2⟩=>⟨λ bz kj hL cz pq eJ=>by
          obtain⟨M,rfl⟩:=aa.1 kj;obtain⟨c',rfl⟩:=aa.1 pq
          exact(F _ _).2 (h1 M ((F _ _).1 hL) c' ((F _ _).1 eJ)),
        λ bz kj hL cz pq eJ dz yd vC=>by
          obtain⟨M,rfl⟩:=aa.1 kj;obtain⟨c',rfl⟩:=aa.1 pq;obtain⟨d',rfl⟩:=aa.1 yd
          exact(F _ _).2 (h2 M ((F _ _).1 hL) c' ((F _ _).1 eJ) d' ((F _ _).1 vC))⟩,
        λ⟨h1,h2⟩=>⟨λ M hL c' eJ=>(F _ _).1 (h1 _ (aa.2 ⟨M,rfl⟩) ((F _ _).2 hL) _ (aa.2 ⟨c',rfl⟩) ((F
         _ _).2 eJ)),λ M hL c' eJ d' vC=>(F _ _).1 (h2 _ (aa.2 ⟨M,rfl⟩) ((F _ _).2 hL) _ (aa.2 ⟨c',
         rfl⟩) ((F _ _).2 eJ) _ (aa.2 ⟨d',rfl⟩) ((F _ _).2 vC))⟩⟩
 let S (ka:Z):Z:=al.sep λ kb=>(I kb ka)∈Er
 have su:∀ka∈N_,S ka∈N_:=λ ka ki=>bD h (D ![0,1,2] aJ) ![ka,Er]
    (fC ki (fC ht e0)) (a7 h) λ _ _=>iR
 let O_:Z:=po.sep λ ka=>iw (S ka) Er
 have yf:O_∈N_:=by
  let yg:aq 4 (λ v=>∃P∈v 1,∃r∈v 1,(∀z∈P,z∈v 2/\(I z (v 0))∈v 3)/\(∀z∈v 2,I z (v 0)∈v 3->z∈P)/\iv P (
   v 3) r):=ap 1 (ap 1
      (G (aw 4 (G (dM 6 2) (D ![6,0,3] aJ))) (G (aw 2 ((D ![6,0,3] aJ).imp (dM 6 4))) (D ![4,3,5] lk
       ))))
  let dQ:aq 4 (λ v=>av (v 1) (v 2)/\(∀i∈v 2,∀q∈v 1,∀u∈q,∀x∈u,q=I i x->x∈v 2/\(I x (v 0))∈v 3)/\(∀i∈v
   2,∀si∈v 2,si=iT i i->∀vb∈v 1,∀wG∈vb,∀vc∈wG,vb=I si vc->∀vd∈v 1,∀wH∈vd,∀ve∈wH,vd=I i ve->(I vc ve)
   ∈v 3)):=(G (D ![1,2] cM) (G (aw 2 (aB 1 4 (G (dM 5 2) (D ![5,0,3] aJ)))) (aw 2 (aw 2 ((D ![5,4]
   ck).imp
         (aB 1 5 (aB 1 4 (D ![6,7,3] aJ))))))))
  exact lV h yg dQ ![al,Er] (fC (a7 h) (fC ht e0)) hM _ (λ ka ki=>by
      have wI:=h.2.1 _ hM _ ki;have yh:=su ka wI;constructor
      . intro hwf;have⟨r,zA,vE,_⟩:=jo h yh ht hwf
        rcases hN h [S ka,r] (by
          intro z K;simp at K;rcases K with rfl|rfl<;>assumption) with ⟨w,yi,wJ⟩
        exact⟨w,yi,S ka,wJ _ (by simp),r,wJ _ (by simp),λ _ K=>mS.1 K,λ _ K hm=>mS.2 ⟨K,hm⟩,vE⟩
      . rintro⟨_,_,P,_,r,_,h1,h2,vE⟩
        exact(show P=S ka from zE λ z=>⟨λ K=>mS.2 (h1 z K),λ K=>h2 z (mS.1 K).1 (mS.1 K).2⟩)▸ll vE)
    (λ ka ki=>⟨λ hn=>by
        have⟨g,hg⟩:=g9.1 hn;let Td:=(dK al).sep λ s=>∃n,av s (O n)/\(∀i∈O n,I (aF s i) ka∈Er)/\(∀i∈O
         n,∀si∈O n,si=iT i i->(I (aF s si) (aF s i))∈Er)
        have pr:∀k,O (aT (g k).1)=(g k).1:=λ k=>
          let⟨_,hm⟩:=aa.1 (mS.1 (g k).2).1
          by rw[hm,ae]
        have nr:∀n (b:N->N) {i},i<n->aF (bp n b) (O i)=O (b i):=λ _ _ {_} hi=>by
          dsimp[bp];rw[ah _ (ai.2 hi),ae]
        rcases oA Td (ra h ht (h.2.1 _ hM _ ki)) ⟨λ _ z=>(mS.1 z).1,mS.2 ⟨(show bp 0 (λ _=>0)=∅ by
          ext;simp[bp,bo,O])▸e6 0 _,0,it,λ _ z=>(nE _ z).elim,λ _ z=>(nE _ z).elim⟩,λ s hs m n hG dj
           =>by
            have sub:O m⊆O n:=λ _ z=>
             let⟨_,hi,e⟩:=aG.1 z;e▸ai.2 (l1 hi dj)
            have⟨yk,_,ps,h1,h2⟩:=mS.1 hs;have⟨_,wK⟩:=cx.1 yk;cases dw ps hG;cases dw (ak.1 wK).1 hG
            have rd:=bX hG sub
            exact mS.2 ⟨cx.2 ⟨m,ak.2 ⟨rd,λ i hi=>bQ hG sub hi▸(ak.1 wK).2 i (sub hi)⟩⟩,m,rd,λ i hi=>
             bQ hG sub hi▸h1 i (sub hi),λ i hi si nw e=>bQ hG sub nw▸bQ hG sub hi▸h2 i (sub hi) si (
             sub nw) e⟩⟩
          ⟨λ k=>aT (g k).1,λ n=>mS.2 ⟨e6 n _,n,ab _ _,λ _ hi=>let⟨k,hk,e⟩:=aG.1 hi
             by rw[e,nr n _ hk,pr];exact(mS.1 (g k).2).2,
            λ _ hi _ nw es=>let⟨k,hk,e⟩:=aG.1 hi;by
             subst e es;have hsi':O (k+1)∈O n:=nw;change (aF (bp n _) (O (k+1))).pair _∈Er
             rw[nr n _ (ai.1 hsi'),nr n _ hk,pr,pr];exact hg k⟩⟩
          with ⟨fd,wN,e4,wO,bd,pu,vf⟩
        refine⟨fd,wN,e4,λ _ hi=>(ad e4 hi).2 ⟨wO _ hi,?_⟩,λ _ hi _ nw es=>(ad e4 nw).2 ((ad e4 hi).2
         ?_)⟩
        . obtain⟨k,rfl⟩:=aa.1 hi
          have⟨_,ps,h1,_⟩:=(mS.1 (vf (k+1))).2;cases dw (ab _ _) ps;change (aF fd (O k)).pair ka∈Er
          simpa only[pu k,nr (k+1) bd (n4 k)] using h1 (O k) (ai.2 (n4 k))
        . obtain⟨k,rfl⟩:=aa.1 hi;subst es
          have⟨_,ps,_,h2⟩:=(mS.1 (vf (k+2))).2;cases dw (ab _ _) ps;have:=h2 (O k) (ai.2 (by omega))
            (O (k+1)) (ai.2 (by omega)) rfl
          change (aF fd (O (k+1))).pair (aF fd (O k))∈Er
          rwa[nr (k+2) bd (by omega),nr (k+2) bd (by omega),<-pu k,<-pu (k+1)] at this,
      λ⟨fd,_,e4,h1,h2⟩=>g9.2 ⟨λ k=>⟨_,mS.2 ((ad e4 (aa.2 ⟨k,rfl⟩)).1 (h1 _ (aa.2 ⟨k,rfl⟩)))⟩,λ k=>(
       ad e4 (aa.2 ⟨k,rfl⟩)).1 ((ad e4 (aa.2 ⟨k+1,rfl⟩)).1 (h2 _ (aa.2 ⟨k,rfl⟩) _ (aa.2 ⟨k+1,rfl⟩)
       rfl))⟩⟩)
 let R (a:N):Prop:=O a∈O_
 have o:∀a,R a↔px E a/\iw (S (O a)) Er:=λ a=>by
  simp only[R,O_,po,mS,aa,ae];exact⟨λ⟨⟨_,ho⟩,hw⟩=>⟨ho,hw⟩,λ⟨ho,hw⟩=>⟨⟨⟨a,rfl⟩,ho⟩,hw⟩⟩
 have ac:∀{z},z∈O_->∃a,z=O a/\R a:=λ K=>by
  obtain⟨a,rfl⟩:=aa.1 (mS.1 (mS.1 K).1).1;exact⟨a,rfl,K⟩
 have J:∀{a z},z∈S (O a)↔∃b,z=O b/\E b a:=λ{a z}=>⟨λ K=>by
   rcases aa.1 (mS.1 K).1 with ⟨b,rfl⟩;exact⟨b,rfl,(F b a).1 (mS.1 K).2⟩,
   λ⟨b,ez,he⟩=>ez▸mS.2 ⟨aa.2 ⟨b,rfl⟩,(F b a).2 he⟩⟩
 have hQ:∀{A B:Z},A⊆B->iw B Er->iw A Er:=λ wP hw=>qy (λ x:{z//z∈_}=>(⟨x.1,wP x.2⟩:{z//z∈_})) hw
 have af:∀{a b},R a->E b a->R b:=λ{a b} L dC=>by
  have⟨sv,vF⟩:=(o a).1 L
  refine(o b).2 ⟨⟨sv.2 b dC,λ c eJ=>sv.2 c (sv.1 b dC c eJ)⟩,hQ (λ z K=> ?_) vF⟩
  obtain⟨c,rfl,eJ⟩:=J.1 K;exact J.2 ⟨c,rfl,sv.1 b dC c eJ⟩
 have hA:∀{a},R a->¬E a a:=λ{a} L he=>g9.2 ⟨λ _=>⟨O a,J.2 ⟨a,rfl,he⟩⟩,λ _=>(F a a).2 he⟩ ((o a).1 L
   ).2
 have fB:iw O_ Er:=⟨λ⟨z,K⟩=>by
  obtain⟨a,rfl,L⟩:=ac K;refine aI _ λ⟨w,hw⟩ vF=> ?_
  have lift:∀u:{u//u∈S (O a)},Acc (λ x y:{u//u∈S (O a)}=>x.1.pair y.1∈Er) u->∀v:{z//z∈O_},v.1=u.1->
    Acc (λ x y:{z//z∈O_}=>x.1.pair y.1∈Er) v:=λ u hu=>qf (λ u _ ih v hv=>aI v λ t yn=>by
      have⟨c,ec,_⟩:=ac t.2;have⟨M,eb,dC⟩:=J.1 u.2;have eJ:I (O c) (O M)∈Er:=by rwa[<-ec,<-eb,<-hv]
      exact ih ⟨O c,J.2 ⟨c,rfl,((o a).1 L).1.1 M dC c ((F c M).1 eJ)⟩⟩ (by dsimp;rwa[<-ec,<-hv]) t
       ec) hu
  exact lift ⟨w,mS.2 ⟨(mS.1 (mS.1 hw).1).1,vF⟩⟩ (((o a).1 L).2.apply _) ⟨w,hw⟩ rfl⟩
 have vG:hJ (λ x y:{z//z∈O_}=>x.1.pair y.1∈Er):=⟨λ⟨z,K⟩ h'=>by
   rcases ac K with ⟨a,rfl,L⟩;exact hA L ((F a a).1 h'),
   λ{x y z} h1 h2=>by
    have⟨a,ex,_⟩:=ac x.2;have⟨M,ey,_⟩:=ac y.2
    have⟨c,ez,sn⟩:=ac z.2;rw[ex,ey] at h1;rw[ey,ez] at h2;rw[ex,ez]
    exact(F a c).2 (((o c).1 sn).1.1 M ((F M c).1 h2) a ((F a M).1 h1)),
   λ{x y} hne=>by
    have⟨a,ex,L⟩:=ac x.2;have⟨M,ey,hb⟩:=ac y.2;obtain hl|rfl|hl:=hq a M ((o a).1 L).1 ((o M).1 hb).1
    . exact oI (ex▸ey▸(F a M).2 hl)
    . exact(hne (sX (ex.trans ey.symm))).elim
    . exact oR (ey▸ex▸(F M a).2 hl)⟩
 have kk:∀{a},R a->∃sa,R sa/\rZ E sa a:=λ{a} L=>by
  have⟨sa,wQ,hR⟩:=wC a ((o a).1 L).1;refine⟨sa,(o sa).2 ⟨wQ,⟨λ⟨z,K⟩=> ?_⟩⟩,hR⟩;have lift:∀(u:{u//u∈
   O_}) (hu:u.1∈S (O sa)),Acc (λ x y:{u//u∈S (O sa)}=>x.1.pair y.1∈Er) ⟨u.1,hu⟩:=λ u=>fB.induction (
   C:=λ u=>∀hu:u.1∈S (O sa),Acc (λ x y:{u//u∈S (O sa)}=>x.1.pair y.1∈Er) ⟨u.1,hu⟩) u
      λ u ih hu=>aI (⟨u.1,hu⟩:{u//u∈S (O sa)}) λ⟨w,hw⟩ hwu=>by
        obtain⟨c,rfl,_⟩:=J.1 hw;have⟨d,ed,hd⟩:=ac u.2
        exact ih ⟨O c,af hd ((F c d).1 (by dsimp at hwu;rwa[<-ed]))⟩ hwu hw
  obtain⟨c,rfl,yp⟩:=J.1 K;have fV:R c:=(hR.2 c yp).elim (λ e=>e▸L) (af L);exact lift ⟨O c,fV⟩ K
 have cF:∀r,R (2*r):=λ r=>(o _).2 ⟨by
    have hB:=b5 a3;have ho:fR (cg r):=⟨hB.2 _ (ag r),λ y hy=>hB.2 _ (hB.1 _ (ag r) _ hy)⟩
    refine⟨λ M hb c hc=> ?_,λ M hb c hc d hd=> ?_⟩
    . have⟨eb,mb⟩:=(dp M r).1 hb
      have eb':M=2*(M/2):=by omega
      rw[eb'] at hc;have⟨ec,mc⟩:=(dp c (M/2)).1 hc;exact(dp c r).2 ⟨ec,ho.1 _ mb _ mc⟩
    . have⟨eb,mb⟩:=(dp M r).1 hb
      have eb':M=2*(M/2):=by omega
      rw[eb'] at hc⊢;have⟨ec,mc⟩:=(dp c (M/2)).1 hc;have ec':c=2*(c/2):=by omega
      rw[ec'] at hd;have⟨ed,md⟩:=(dp d (c/2)).1 hd;exact(dp d (M/2)).2 ⟨ed,ho.2 _ mb _ mc _ md⟩,
  ⟨λ u=>by
    have wR:∀w:Z,∀v:{z//z∈S (O (2*r))},cg (aT v.1/2)=w->Acc (λ x y:{z//z∈S (O (2*r))}=>x.1.pair y.1∈
      Er) v:=λ w=>mW.induction (C:=λ w=>∀v:{z//z∈S (O (2*r))},cg (aT v.1/2)=w->Acc (λ x y:{z//z∈S (O
      (2*r))}=>x.1.pair y.1∈Er) v) w
        λ w ih v hv=>aI v λ t yn=>by
          have⟨bv,ev,yu⟩:=J.1 v.2;have⟨bt,et,_⟩:=J.1 t.2;have⟨zF,_⟩:=(dp bv r).1 yu
          have ebv':bv=2*(bv/2):=by omega
          have yv:E bt (2*(bv/2)):=ebv'▸(F bt bv).1 (by rwa[<-et,<-ev]);refine ih _ (hv▸?_) t rfl
          rw[et,ev,ae,ae];exact((dp _ _).1 yv).2
    exact wR _ u rfl⟩⟩
 obtain⟨γ,rk,wU,_,zh,f1,gd,ij⟩:=pt h yf ht vG fB;have pz:γ<α:=gp α γ wU;have lr:iL γ:=bw
  (λ mr=>nE _ (dh▸mr▸f1 _ (cF 0)))
  λ ζ fi yw=>by
    have⟨z,K,ez⟩:=gd (an ζ) (aj.2 fi);obtain⟨a,rfl,L⟩:=ac K;have⟨sa,hR,hs⟩:=kk L
    obtain⟨ξ,d3,ny⟩:=(ar γ _).1 (f1 _ hR)
    have vH:ζ<ξ:=aj.1 (ez▸ny▸(ij _ L _ hR).1 ((F a sa).2 hs.1.1));exact nG (yw▸sO vH) d3
 let W:Set N:={x|∃a,R a/\∃y,rb E a y/\E x y}
 have cb:∀x∈W,∀z,E z x->z∈W:=λ _ ⟨a,L,y,hy,hx⟩ z K=>⟨a,L,y,hy,vz hy hx K⟩
 have dF:∀{a y},R a->rb E a y->y∈W/\a∈W:=λ{a y} L hy=>by
  have⟨sa,hR,hs⟩:=kk L;have⟨ys,tc⟩:=b2 sa ((o sa).1 hR).1
  exact⟨⟨sa,hR,ys,tc,(dr hy tc hs.1.1).1⟩,⟨sa,hR,ys,tc,pn hy tc hs⟩⟩
 have V:∀{a},R a->a∈W:=λ L=>
  let⟨_,hy⟩:=b2 _ ((o _).1 L).1;(dF L hy).2
 have vI:∀{a1 a2},R a1->R a2->∃a,R a/\(a1=a\/E a1 a)/\(a2=a\/E a2 a):=λ{a1 a2} h1 h2=>by
    obtain hl|rfl|hl:=hq a1 a2 ((o _).1 h1).1 ((o _).1 h2).1
    . exact⟨a2,h2,oR hl,oI rfl⟩
    . exact⟨a1,h1,oI rfl,oI rfl⟩
    . exact⟨a1,h1,oI rfl,oR hl⟩
 have wh:∀{u v},u∈W->v∈W->∃a,R a/\∃y,rb E a y/\E u y/\E v y:=λ⟨a1,h1,y1,m3,wW⟩ ⟨a2,h2,y2,na,m2⟩=>by
    have⟨a,L,mt,c2⟩:=vI h1 h2;have⟨y,ly⟩:=b2 a ((o a).1 L).1;exact⟨a,L,y,ly,mt.elim (λ r=>by
      subst r;exact fz m3 ly▸wW) λ hl=>(dr m3 ly hl).2 _ wW,c2.elim (λ r=>by
        subst r;exact fz na ly▸m2) λ hl=>(dr na ly hl).2 _ m2⟩
 let EW (x y:{z//z∈W}):Prop:=E x.1 y.1
 have vK:WellFounded EW:=by
  have wY:∀u:{z//z∈O_},∀a,u.1=O a->∀y,rb E a y->∀(x:{z//z∈W}),E x.1 y->Acc EW x:=λ u=>fB.induction (
    C:=λ u=>∀a,u.1=O a->∀y,rb E a y->∀x:{z//z∈W},E x.1 y->Acc EW x) u λ u ih a eu y ly x h5=>by
      have L:R a:=by have hm:u.1∈O_:=u.2;rwa[eu] at hm
      obtain⟨c0,cs,cl⟩:=bB.1 (eg q8 (by unfold gk;repeat (first|exact .head _|apply lM _)) a y) ((iM
       gB) (by simpa using ly))
      by_cases wZ:tZ E a
      . exact fE (((iP li) (bB.1 c0 ((iM li) (by simpa using wZ)))) x.1 h5)
      . by_cases w0:∃M,E M a/\rZ E a M
        . have⟨M,dC,hS⟩:=w0
          have au:=af L dC;have⟨yb,d4⟩:=b2 M ((o M).1 au).1;have H1:=bB.1 (cs M yb)
            ⟨(iM jn) (by simpa using hS),(iM gB) (by simpa using d4)⟩
          have H2:=(iP b4) H1 x.1 (by simpa using h5);exact aI x λ z h4=>ih ⟨O M,au⟩ (eu▸(F M a).2
            dC) M rfl yb d4 z (by simpa[a8] using (iP b4) H2 z.1 (by simpa using h4))
        . have H1:=bB.1 cl
            ⟨λ h'=>wZ (by simpa using (iP li) h'),λ h'=>by
             have⟨M,te,vL⟩:=(iP dn) h';exact w0 ⟨M,by simpa using te,by simpa using (iP jn) vL⟩⟩
          have⟨M,dC,pE⟩:=(iP dn) ((iP b4) H1 x.1 (by simpa using h5));have⟨yb,d4,vM⟩:=cV.1 pE
          have hba':E M a:=by simpa using dC
          exact ih ⟨O M,af L hba'⟩ (eu▸(F M a).2 hba') M rfl yb (by simpa using (iP gB) d4) x (by
            simpa[a8] using vM)
  exact⟨λ x=>by rcases x.2 with ⟨a,L,y,ly,hx⟩;exact wY ⟨O a,L⟩ a rfl y ly x hx⟩
 have tp:∀x y:{z//z∈W},(∀z,EW z x↔EW z y)->x=y:=λ x y h5=>sX (va x.1 y.1 λ z=>⟨λ h4=>(h5 ⟨z,cb x.1
   x.2 z h4⟩).1 h4,λ w1=>(h5 ⟨z,cb y.1 y.2 z w1⟩).2 w1⟩);obtain⟨MW,U,w2,p1,eK,cr,bk,lu⟩:=pV vK tp iI
 have hT:∀r,U ⟨2*r,V (cF r)⟩=cg r:=λ r=>by
  have go:∀z:Z,∀r,cg r=z->U ⟨2*r,V (cF r)⟩=z:=λ z=>mW.induction (C:=λ z=>∀r,cg r=z->U ⟨2*r,V (cF r)⟩
   =z) z
      λ z ih r hr=>zE λ w=>⟨λ hw=>by
          obtain⟨u,hu,rfl⟩:=bk _ w hw;have⟨eu,mu⟩:=(dp u.1 r).1 hu
          have eu':u=⟨2*(u.1/2),V (cF _)⟩:=sX (by dsimp;omega)
          rw[eu',ih _ (hr▸mu) _ rfl];exact hr▸mu,
         λ hw=>by
          obtain⟨l,rfl⟩:=am w (uT z (hr▸ag r) w hw);rw[<-ih _ (hr▸hw) l rfl]
          exact(cr ⟨2*l,V (cF l)⟩ _).1 ((dp (2*l) r).2 ⟨by omega,by
            simpa[show 2*l/2=l by omega,hr] using hw⟩)⟩
  exact go (cg r) r rfl
 have fn:∀{a} (L:R a),U ⟨a,V L⟩=aF rk (O a):=λ{a} L=>by
  have go:∀u:{z//z∈O_},∀a (L:R a),u.1=O a->U ⟨a,V L⟩=aF rk (O a):=λ u=>fB.induction (C:=λ u=>∀a (L:R
    a),u.1=O a->U ⟨a,V L⟩=aF rk (O a)) u λ u ih a L eu=>zE λ w=>⟨λ hw=>by
        obtain⟨c,nz,rfl⟩:=bk _ w hw;have fV:=af L nz;have:U c=U ⟨c.1,V fV⟩:=rfl
        rw[this,ih ⟨O c.1,fV⟩ (eu▸(F c.1 a).2 nz) c.1 fV rfl];exact(ij _ fV _ L).1 ((F c.1 a).2 nz),
       λ hw=>by
        have w3:w∈an γ:=((b5 γ).1) _ (f1 _ L) w hw;have⟨cz,pq,w4⟩:=gd w w3;obtain⟨c,rfl,fV⟩:=ac pq
        have nz:E c a:=(F c a).1 ((ij _ fV _ L).2 (w4.symm▸hw))
        rw[<-w4,<-ih ⟨O c,fV⟩ (eu▸(F c a).2 nz) c fV rfl];exact(cr ⟨c,V fV⟩ _).1 nz⟩
  exact go ⟨O a,L⟩ a L rfl
 have hE:a3<=γ:=eF λ ξ d3=>by
  have⟨r,hr⟩:=am (an ξ) (aj.2 d3);have e:=(fn (cF r)).symm.trans (hT r);rw[hr] at e
  exact aj.1 (e▸f1 _ (cF r))
 have vN:β<γ:=l1 vn hE;have p2:o0<γ:=l1 ea hE;have p8:∃ip,cg ip=al:=am al (ce▸aj.2 ea)
 let ip:=cH p8;have w5:cg ip=al:=cS p8;let rn (k:N):N:=cH (am (O k) (oB k))
 have yB:∀k,cg (rn k)=O k:=λ k=>cS (am _ (oB k));let du:{z//z∈W}:=⟨2*ip,V (cF ip)⟩
 let nW (k:N):{z//z∈W}:=⟨2*rn k,V (cF (rn k))⟩;have bn:U du=al:=(hT ip).trans w5
 have d5:∀k,U (nW k)=O k:=λ k=>(hT (rn k)).trans (yB k)
 have gj:∀x,E x du.1↔∃k,x=(nW k).1:=λ x=>⟨λ hx=>by
    obtain⟨_,_,_⟩:=bk du _ ((cr ⟨x,cb _ du.2 x hx⟩ du).1 hx)
    obtain⟨k,ek⟩:=aa.1 (bn▸(cr ⟨x,cb _ du.2 x hx⟩ du).1 hx);exact⟨k,sJ (p1 (ek.trans (d5 k).symm))⟩,
   λ⟨k,hk⟩=>hk▸(cr (nW k) du).2 (by rw[d5,bn];exact aa.2 ⟨k,rfl⟩)⟩
 have lw:∀x:{z//z∈W},tZ E x.1↔U x=∅:=λ x=>⟨λ he=>zE λ z=>by
      simp only[nE,uR];intro K;have⟨u,hu,_⟩:=bk x z K;exact he u hu,
   λ h0 u hu=>nE (U ⟨u,cb x.1 x.2 u hu⟩) (h0▸(cr ⟨u,cb x.1 x.2 u hu⟩ x).1 hu)⟩
 have qg:∀b a:{z//z∈W},rZ E b.1 a.1↔U b=iT (U a) (U a):=λ b a=>⟨λ⟨⟨h1,h2⟩,h3⟩=>zE λ z=>by
      rw[mI];constructor
      . intro K;obtain⟨u,hu,rfl⟩:=bk b z K
        exact(h3 u hu).imp (λ e=>cA U (sX e)) λ h=>(cr u a).1 h
      . rintro(rfl|K)
        . exact(cr a b).1 h1
        . obtain⟨u,hu,rfl⟩:=bk a z K;exact(cr u b).1 (h2 u hu),
    λ he=>⟨⟨(cr a b).2 (he▸mI.2 (oI rfl)),λ u hu=>(cr ⟨u,cb a.1 a.2 u hu⟩ b).2 (he▸mI.2 (oR ((cr ⟨u,
     cb a.1 a.2 u hu⟩ a).1 hu)))⟩,λ u hu=>(mI.1 (he▸(cr ⟨u,cb b.1 b.2 u hu⟩ b).1 hu)).imp (λ e=>sJ (
     p1 e)) λ h=>(cr ⟨u,cb b.1 b.2 u hu⟩ a).2 h⟩⟩
 have gm:∀{r:N} {P:(F0 (r+1)->Z)->Prop} (hP:aq (r+1) P) (u:F0 (r+1)->{z//z∈W}),uK E hP (λ k=>(u k).1
   )↔P (λ k=>U (u k)):=λ{r P} hP u=>by
  let φ:=mL hP;let φ:=mL hP
  let vW:N->{z//z∈W}:=λ i=> @dite _ (i< r+1) (pD _) (λ hi=>u ⟨i,hi⟩) (λ _=>u 0);unfold uK rH ua
  rw[io (sP r) φ];refine(dx φ (v₂:=λ i=>(vW i).1) λ i (hi:i<a6 φ)=> ?_).trans ((nu cb (qn hP) vW
   ).symm.trans ((lu φ vW).trans ((jP hP w2 λ j _=>(eK _).2 ⟨vW j,rfl⟩).trans (iE (cA P (funext λ k
   =>by dsimp only[vW];rw[d1 k.2]))))))
  by_cases vO:i< r+1
  . rw[i2 (by omega)];dsimp only[pB,vW];rw[d1 vO,d1 vO]
  . rw[i1 ⟨by omega,show i< r+1+(a6 φ-(r+1)) by omega⟩]
    dsimp only[pB,vW];rw[d1 (sP r),d2 vO];rfl
 have tr:uK E iK ![du.1]:=by
  convert (gm iK ![du]).2 (by simpa[bn] using (kD _).2 rfl) using 1
  funext k;fin_cases k;rfl
 have d6:∀{a b},R a->rZ E b a->R b:=λ{a b} L hS=>by
  have⟨s,hs,vP⟩:=kk L;have eq:b=s:=va b s λ z=>⟨λ K=>(hS.2 z K).elim (λ e=>e▸vP.1.1) (vP.1.2 z),λ K
   =>(vP.2 z K).elim (λ e=>e▸hS.1.1) (hS.1.2 z)⟩;exact eq▸hs
 have⟨w6,w7,w8,w9,xa⟩:=uj;have lx:∀ξ,ξ<γ->∀a (L:R a),aF rk (O a)=an ξ->∀y (ly:rb E a y),U ⟨y,(dF L
  ly).1⟩=cL ξ:=λ ξ=>wellFounded_lt.induction
    (C:=λ ξ=>ξ<γ->∀a (L:R a),aF rk (O a)=an ξ->∀y (ly:rb E a y),U ⟨y,(dF L ly).1⟩=cL ξ) ξ
    λ ξ ih d3 a L vQ y ly=>by
      let aW:{z//z∈W}:=⟨a,V L⟩;let yW:{z//z∈W}:=⟨y,(dF L ly).1⟩;have ca:U aW=an ξ:=(fn L).trans vQ
      obtain⟨c0,_,cl⟩:=bB.1 (eg q8 (by unfold gk;repeat (first|exact .head _|apply lM _)) a y) ((iM
       gB) (by simpa using ly))
      by_cases h0:ξ=0
      . subst h0;rw[bu]
        have yC:tZ E a:=(lw aW).2 (ca.trans dh);have ql:=bB.1 c0 ((iM li) (by simpa using yC))
        exact(lw yW).1 (by simpa using (iP li) ql)
      . by_cases g6:∃ζ <ξ,ξ=oS ζ
        . obtain⟨ζ,fi,rfl⟩:=g6
          have⟨bz,kj,qr⟩:=gd (an ζ) (aj.2 (l3 fi d3));obtain⟨M,rfl,au⟩:=ac kj
          have⟨yb,d4⟩:=b2 M ((o M).1 au).1;let bW:{z//z∈W}:=⟨M,V au⟩
          let kw:{z//z∈W}:=⟨yb,(dF au d4).1⟩;have vR:U kw=cL ζ:=ih ζ fi (l3 fi d3) M au qr yb d4
          have hS:rZ E a M:=(qg aW bW).2 (by rw[ca,(fn au).trans qr,<-bf]);have H:=bB.1
            (eg uE (by unfold gk;repeat (first|exact .head _|apply lM _)) M a yb y du.1)
            ⟨(iM kd) (by simpa using ((o M).1 au).1),(iM gB) (by simpa using d4),(iM jn) (by
              simpa using hS),(iM gB) (by simpa using ly),(q6 iK w6 _).2 (by
                convert tr using 1;funext k;fin_cases k;simp)⟩
          have⟨hf,H⟩:=cV.1 H;obtain⟨o6,⟨yD,yE,vS,vT,pu⟩,H⟩:=cV.1 H
          have qP:∀k,∃u,R u/\uJ E (nW k).1 u hf:=λ k=>by
            induction k with
            |zero=>
             obtain⟨te,vL⟩:=bB.1 ((iP b4) vS (nW 0).1 (by simpa using (gj _).2 ⟨0,rfl⟩)) ((iM li) (
              by simpa using (lw (nW 0)).2 (d5 0)))
             obtain vH|heq|hgt:=hq M du.1 ((o M).1 au).1 ((o _).1 (cF ip)).1
             . refine⟨du.1,cF ip,?_⟩
               have q:=bB.1 vL (by dsimp[a8];simpa using vH);simpa using (iP kc) q
             . refine⟨M,au,?_⟩
               have q:=bB.1 te (ik.2 (oI (by dsimp[a8];simpa using heq)));simpa using (iP kc) q
             . refine⟨M,au,?_⟩
               have q:=bB.1 te (ik.2 (oR (by dsimp[a8];simpa using hgt)));simpa using (iP kc) q
            |succ k yF=>
             have⟨u,tz,vU⟩:=yF;have yG:=(qg (nW (k+1)) (nW k)).2 (by rw[d5,d5];rfl)
             have H1:=bB.1 ((iP b4)
               ((iP b4) vT (nW k).1 (by simpa using (gj _).2 ⟨k,rfl⟩))
               (nW (k+1)).1 (by simpa using (gj _).2 ⟨k+1,rfl⟩))
               ((iM jn) (by simpa using yG))
             have⟨u',xc,xd⟩:=cV.1 (bB.1 (H1 u) ((iM kc) (by simpa using vU)))
             exact⟨u',d6 tz (by simpa using (iP jn) xc),by simpa using (iP kc) xd⟩
          have xe:R o6:=(o o6).2
            ⟨by simpa using (iP kd) yD,hQ (λ z K=>by
             obtain⟨t,rfl,yH⟩:=J.1 K;have⟨nk,vA,H1⟩:=(iP dn) ((iP b4) pu t (by simpa using yH))
             obtain⟨k,rfl⟩:=(gj nk).1 (by simpa using vA);have⟨u,vU,yI⟩:=cV.1 H1
             have⟨u0,xf,xg⟩:=qP k
             have eu:u=u0:=by
               simpa[a8] using bB.1 ((iP b4) yE (nW k).1 (by simpa using (gj _).2 ⟨k,rfl⟩) u u0) ⟨(
                iM kc) (by simpa using (iP kc) vU),(iM kc) (by simpa using xg)⟩
             exact af xf (eu▸by simpa[a8] using yI)) fB⟩
          have⟨o7,H⟩:=cV.1 H;have⟨o8,H⟩:=cV.1 H;have⟨o9,H⟩:=cV.1 H
          obtain⟨tM,_,_,_,yJ,yK,yL,xi,H⟩:=cV.1 H;have xj:R o7:=d6 xe (by simpa using (iP jn) yJ)
          have xk:R o8:=d6 xj (by simpa using (iP jn) yK)
          have qR:R o9:=d6 xk (by simpa using (iP jn) yL)
          have lz10':rb E o9 tM:=by simpa using (iP gB) xi
          have⟨Fe,yM,H⟩:=(iP dn) H;have⟨Ge,yN,H⟩:=(iP dn) H;have⟨Te,yO,pF,pG,pT,pP⟩:=(iP dn) H
          let FW:{z//z∈W}:=⟨Fe,o9,qR,tM,lz10',by simpa using yM⟩
          let GW:{z//z∈W}:=⟨Ge,o9,qR,tM,lz10',by simpa using yN⟩
          let TW:{z//z∈W}:=⟨Te,o9,qR,tM,lz10',by simpa using yO⟩
          have xm:U FW=b0:=(kE _).1 (by
            have r:=(gm js ![du,FW]).1 (by
             convert (q6 js w7 _).1 pF using 1
             funext k;fin_cases k<;>simp[FW])
            simpa[bn] using r)
          have eG:U GW=aV (cL ζ):=(iJ _ _).1 (by
            have r:=(gm ig ![kw,du,GW]).1 (by
             convert (q6 ig w8 _).1 pG using 1
             funext k;fin_cases k<;>simp[kw,GW])
            simpa[vR,bn] using r)
          have eT:U TW=bY (cL ζ):=(j3 _ _).1 (by
            have r:=(gm g4 ![kw,du,GW,FW,TW]).1 (by
             convert (q6 g4 w9 _).1 pT using 1
             funext k;fin_cases k<;>simp[kw,GW,FW,TW])
            simpa[vR,bn,eG,xm] using r)
          rw[aP]
          exact(kY (cG ζ)).1 (by
            have r:=(gm kM ![kw,du,FW,GW,TW,yW]).1 (by
             convert (q6 kM xa _).1 pP using 1
             funext k;fin_cases k<;>simp[kw,FW,GW,TW,yW])
            simpa[vR,bn,xm,eG,eT] using r)
        . have t0:iL ξ:=bw h0 λ ζ fi e=>g6 ⟨ζ,fi,e⟩
          have H:=bB.1 cl
            ⟨λ he=>h0 (bl ((ca.symm.trans ((lw aW).1 (by simpa using (iP li) he))).trans dh.symm)),
             λ hs=>by
             have⟨M,dC,hS⟩:=(iP dn) hs;have au:=af L (by simpa using dC)
             obtain⟨ζ,_,t3⟩:=(ar γ _).1 (f1 _ au);have es:=(qg aW ⟨M,V au⟩).1
               (by simpa using (iP jn) hS)
             rw[ca,(fn au).trans t3,<-bf] at es;have ny:=bl es;exact g6 ⟨ζ,ny▸lT ζ,ny⟩⟩
          ext z;rw[aD t0];constructor
          . intro K;obtain⟨xW,iu,rfl⟩:=bk yW z K
            have⟨M,dC,pE⟩:=(iP dn) ((iP b4) H xW.1 (by simpa using iu))
            have hba':E M a:=by simpa using dC
            have au:=af L hba';obtain⟨ζ,vY,t3⟩:=(ar γ _).1 (f1 _ au)
            have rf:ζ<ξ:=aj.1 (by
             rw[<-t3,<-vQ];exact(ij _ au _ L).1 ((F M a).2 hba'))
            have⟨yb,d4,vM⟩:=cV.1 pE;have lyb':rb E M yb:=by simpa using (iP gB) d4
            exact⟨ζ,rf,ih ζ rf vY M au t3 yb lyb'▸(cr xW ⟨yb,(dF au lyb').1⟩).1 (by
              simpa[a8] using vM)⟩
          . rintro⟨ζ,fi,K⟩
            have⟨bz,kj,qr⟩:=gd (an ζ) (aj.2 (l3 fi d3));obtain⟨M,rfl,au⟩:=ac kj
            have⟨yb,d4⟩:=b2 M ((o M).1 au).1
            obtain⟨xW,iu,rfl⟩:=bk ⟨yb,(dF au d4).1⟩ z ((ih ζ fi (l3 fi d3) M au qr yb d4).symm▸K)
            have dC:E M a:=(F M a).1 ((ij _ au _ L).2
             (by rw[qr,vQ];exact aj.2 fi))
            exact(cr xW yW).1 ((dr d4 ly dC).2 xW.1 iu)
 have yP:MW=cL γ:=zE λ z=>by
  rw[eK,aD lr];constructor
  . rintro⟨xW,rfl⟩;have⟨a,L,y,ly,hx⟩:=xW.2
    obtain⟨ξ,d3,ny⟩:=(ar γ _).1 (f1 _ L)
    exact⟨ξ,d3,lx ξ d3 a L ny y ly▸(cr xW ⟨y,(dF L ly).1⟩).1 hx⟩
  . rintro⟨ξ,d3,K⟩
    have⟨az,yQ,yR⟩:=gd (an ξ) (aj.2 d3);obtain⟨a,rfl,L⟩:=ac yQ;have⟨y,ly⟩:=b2 a ((o a).1 L).1
    obtain⟨xW,_,rfl⟩:=bk ⟨y,(dF L ly).1⟩ z ((lx ξ d3 a L yR y ly).symm▸K);exact⟨xW,rfl⟩
 have vZ:KP (cL γ):=gz p2 lr
  λ φ hd env vh aZ rg eX=>by
    rw[<-yP] at vh rg eX⊢;let eP (z:Z) (K:z∈MW):{x//x∈W}:=cH ((eK z).1 K)
    have gs:∀z K,U (eP z K)=z:=λ z K=>cS ((eK z).1 K);let aW:=eP aZ rg
    let vW (k:N):{x//x∈W}:=eP (env k) (vh k)
    have hU:∀x y:{z//z∈W},a8 E (uP (uP (λ k=>(vW k).1) 0 x.1) 1 y.1) φ↔φ.Eval MW (uP (uP env 0 (U x)
      ) 1 (U y)):=λ x y=>by
      have eu:(λ k=>(uP (uP vW 0 x) 1 y k).1)=uP (uP (λ k=>(vW k).1) 0 x.1) 1 y.1:=by
        funext k;by_cases h1:k=1;· subst h1;simp
        . by_cases h0:k=0;· subst h0;simp
          . simp[h1,h0]
      refine(eu▸(nu cb hd _).symm).trans ((lu φ _).trans (bH φ λ k _=> ?_))
      by_cases h1:k=1;· subst h1;simp
      . by_cases h0:k=0;· subst h0;simp
        . simp[h1,h0,vW,gs]
    have kz:∀x,E x aW.1->∃y∈W,a8 E (uP (uP (λ k=>(vW k).1) 0 x) 1 y) φ:=λ x hx=>by
      let xW:{z//z∈W}:=⟨x,cb aW.1 aW.2 x hx⟩;have⟨yZ,t4,fa⟩:=eX (U xW) (gs aZ rg▸(cr xW aW).1 hx)
      exact⟨(eP yZ t4).1,(eP yZ t4).2,(hU xW (eP yZ t4)).2 (by rwa[gs yZ t4])⟩
    by_cases ri:∀c,px E c->R c
    .
      have iz:∀x,x∈W:=λ x=>let⟨c,y,ho,ly,hx⟩:=vy x;⟨c,ri c ho,y,ly,hx⟩;let k:=co φ+1
      have xn:∀e x y,(∀j<k,j≠0->j≠1->e j=(vW j).1)->(a8 E (uP (uP e 0 x) 1 y) φ↔a8 E (uP (uP (λ j=>(
       vW j).1) 0 x) 1 y) φ):=λ e x y he=>dx φ λ j hj=>by
          by_cases j1:j=1;· subst j1;simp
          by_cases j0:j=0;· subst j0;simp
          simp only[uN j1,uN j0];exact he j (l1 hj (bq (n4 _))) j0 j1
      rcases cV.1 (bB.1 (wB (k:=k) hd (n4 _) (λ j=>(vW j).1) aW.1) λ x=>bB.2 λ rj=>cV.2 (by
          have⟨y,_,hs⟩:=kz x (by simpa[a8,show(0:N)≠k+2 by omega] using rj)
          exact⟨y,(xn (uP (λ j=>(vW j).1) (k+2) aW.1) x y λ j _ _ _=>uN (by omega:j≠k+2) _ _).2 hs⟩)
           )
        with ⟨bM,yS⟩
      refine⟨U ⟨bM,iz bM⟩,(eK _).2 ⟨_,rfl⟩,λ xZ v3=> ?_⟩
      obtain⟨xW,iu,rfl⟩:=bk aW xZ ((gs aZ rg).symm▸v3);have⟨y,pE,fa⟩:=cV.1 (bB.1 (yS xW.1) (by
        simpa[a8,show(0:N)≠k+3 by omega,show(0:N)≠k+2 by omega] using iu))
      exact⟨U ⟨y,iz y⟩,(cr ⟨y,iz y⟩ ⟨bM,iz bM⟩).1 (by simpa[a8,show(1:N)≠k+3 by omega] using pE),(hU
       xW ⟨y,iz y⟩).1 ((xn _ xW.1 y λ j _ _ _=>by
          simp[uN (show j≠k+3 by omega),uN (show j≠k+2 by omega)]).1 fa)⟩
    . have⟨cs,d7,vj⟩:=(bC λ h'=>ri λ c ho=>bC λ hn=>h' ⟨c,ho,hn⟩:∃cs,px E cs/\¬R cs)
      have gx:∀{c v},R c->px E v->¬R v->E c v:=λ{c v} hc hov t7=>(hq c v ((o c).1 hc).1 hov).elim id
        λ yU=>(yU.elim (λ r=>t7 (r▸hc)) λ h'=>t7 (af hc h')).elim;obtain⟨fs,yX⟩:=cV.1 (bB.1 (eg sN (
        by unfold gk;repeat (first|exact .head _|apply lM _)) cs) ((iM kd) (by simpa using d7)))
      have⟨us,xo⟩:=cV.1 yX
      have lz:∀{v ly},E v cs->(E ly us/\uJ E v ly fs↔rb E v ly):=λ{v ly} hv=>by
          have H:=l6.1 ((iP b4) xo v (by simpa using hv) ly);rw[gB] at H
          dsimp only[a8] at H;rw[kc] at H;simpa using H
      let σ (n:N):N:=if n=0 then 5 else if n=1 then 8 else n+40
      have v5:fI σ:=λ i j he=>by
        dsimp only[σ] at he;split_ifs at he<;>omega
      let θ:SetFormula:=kP 5 1 (fF 6 2 (f6
        (kP 7 4 (.conj (tk 6 7 3) (kP 8 7 (py σ φ)))) (.mem 0 6)))
      have y3:θ.IsDelta0:=mv (by omega) (pY (by omega)
        (.neg (.conj (mv (by omega) (.conj (uw (by omega) (by omega) (by omega))
          (mv (by omega) (t8 v5 hd)))) (.neg (.mem _ _)))))
      let gI:=co θ+1;let dS (n:N):N:=if n=1 then aW.1 else if n=2 then cs else if n=3 then fs
        else if n=4 then us else if 40<=n then(vW (n-40)).1 else 0
      obtain⟨d,uc⟩:=cV.1 (wA (k:=gI) y3 (n4 _) dS cs)
      have g1:∀u,E u d↔E u cs/\∃x,E x aW.1/\∀v,E v cs->(∃ly y,rb E v ly/\E y ly/\a8 E (uP (uP (λ k=>
       (vW k).1) 0 x) 1 y) φ)->E u v:=λ u=>by
        have H:=l6.1 (uc u);let eu:=uP (uP (uP dS (gI+1) cs) (gI+2) d) 0 u
        have y4:a8 E eu (.mem 0 (gI+2))↔E u d:=by
          dsimp[a8,eu];rw[uS,uN (by omega),uS]
        have eC:a8 E eu (.mem 0 (gI+1))↔E u cs:=by
          dsimp[a8,eu];rw[uS,uN (by omega),uN (by omega),uS]
        have xp:a8 E (uP (uP (uP dS (gI+1) cs) (gI+2) d) 0 u) θ↔a8 E (uP dS 0 u) θ:=dx θ λ j hj=>by
            have:=l1 hj (bq (n4 (co θ)))
            by_cases j0:j=0;· subst j0;simp
            . simp[j0,uN (show j≠gI+2 by omega),uN (show j≠gI+1 by omega)]
        have H':a8 E eu (.mem 0 (gI+2))↔a8 E eu (.mem 0 (gI+1))/\a8 E eu θ:=H
        rw[y4,eC] at H';dsimp only[eu] at H';rw[xp] at H';replace H:=H';refine H.trans (aC iR ?_)
        dsimp only[θ];rw[dn];have v1:uP dS 0 u 1=aW.1:=by simp[dS]
        rw[v1];refine xC λ x=>aR λ _=> ?_;rw[b4];have v2:uP (uP dS 0 u) 5 x 2=cs:=by simp[dS]
        rw[v2];refine forall_congr' λ v=>pR λ hv=> ?_;rw[bB,dn]
        have y5:a8 E (uP (uP (uP dS 0 u) 5 x) 6 v) (.mem 0 6)↔E u v:=by dsimp[a8];simp
        rw[y5];refine imp_congr ?_ iR;have v4:uP (uP (uP dS 0 u) 5 x) 6 v 4=us:=by simp[dS]
        rw[v4];constructor
        . rintro⟨ly,v6,v7,hy⟩
          have hpm':uJ E v ly fs:=by
            simpa[dS] using (iP kc) v7
          rw[dn] at hy;have⟨y,rm,vl⟩:=hy;rw[g7 v5] at vl
          refine⟨ly,y,lz hv|>.1 ⟨v6,hpm'⟩,by
            simpa using rm,
            (dx φ λ j _=> ?_).1 vl⟩
          by_cases j0:j=0;· subst j0;simp[fA,σ]
          . by_cases j1:j=1;· subst j1;simp[fA,σ]
            . simp[fA,σ,j0,j1,dS]
        . rintro⟨ly,y,y6,rm,fa⟩
          have⟨v6,v7⟩:=(lz hv).2 y6
          refine⟨ly,v6,(iM kc) (by simpa[dS] using v7),(iM dn) ⟨y,by
             simpa using rm,
             (g7 v5 φ _).2 ((dx φ λ j _=> ?_).2 fa)⟩⟩
          by_cases j0:j=0;· subst j0;simp[fA,σ]
          . by_cases j1:j=1;· subst j1;simp[fA,σ]
            . simp[fA,σ,j0,j1,dS]
      have v8:px E d:=⟨λ u k1 u' xq=>by
          have⟨y7,x,rj,k2⟩:=(g1 u).1 k1
          exact(g1 u').2 ⟨d7.1 u y7 u' xq,x,rj,λ v rs g6=>(d7.2 v rs) u (k2 v rs g6) u' xq⟩,
        λ u k1=>d7.2 u ((g1 u).1 k1).1⟩
      have ud:∀u,E u d->R u:=λ u k1=>by
        have⟨_,x,rj,k2⟩:=(g1 u).1 k1;obtain⟨y,⟨v0,uf,v9,rA,ql⟩,fa⟩:=kz x rj
        exact af uf (k2 v0 (gx uf d7 vj) ⟨v9,y,rA,ql,fa⟩)
      have xr:R d:=(o d).2 ⟨v8,hQ (λ z K=>by
        obtain⟨u,rfl,k1⟩:=J.1 K;exact ud u k1) fB⟩
      have⟨bM,wa⟩:=b2 d v8;let bW:{z//z∈W}:=⟨bM,(dF xr wa).1⟩
      refine⟨U bW,(eK _).2 ⟨bW,rfl⟩,λ xZ v3=> ?_⟩;obtain⟨xW,iu,rfl⟩:=bk aW xZ ((gs aZ rg).symm▸v3)
      let P (uz:{z//z∈O_}):Prop:=∃v ly y,uz.1=O v/\rb E v ly/\E y ly/\a8 E (uP (uP (λ k=>(vW k).1) 0
        xW.1) 1 y) φ;obtain⟨y0,⟨v0,uf,v9,rA,ql⟩,wb⟩:=kz xW.1 iu
      obtain⟨mz,⟨vm,z2,ym,xs,xt,xu,wc⟩,xv⟩:=rz fB (P:=P) (x₀:=⟨O v0,uf⟩) ⟨v0,v9,y0,rfl,rA,ql,wb⟩
      have rB:R vm:=by have hm:mz.1∈O_:=mz.2;rwa[xs] at hm
      have wd:∀u,E u vm->E u d:=λ u hu=>by
        have tz:=af rB hu;refine(g1 u).2 ⟨gx tz d7 vj,xW.1,iu,λ v rs ⟨ly,y,lmv,rm,fa⟩=> ?_⟩
        by_cases ul:R v
        . have t7:¬E v vm:=λ y8=>xv ⟨O v,ul⟩ ⟨v,ly,y,rfl,lmv,rm,fa⟩
            (xs▸(F v vm).2 y8)
          obtain hl|rfl|hl:=hq v vm ((o v).1 ul).1 ((o vm).1 rB).1
          . exact(t7 hl).elim
          . exact hu
          . exact((o v).1 ul).1.1 vm hl u hu
        . exact gx tz ⟨d7.2 v rs,λ c y9=>d7.2 c (d7.1 v rs c y9)⟩ ul
      have rQ:E ym bM:=by
        obtain hl|rfl|hl:=hq vm d ((o vm).1 rB).1 v8
        . exact(dr xt wa hl).2 ym xu
        . exact fz xt wa▸xu
        . exact(hA xr (wd d hl)).elim
      let yW:{z//z∈W}:=⟨ym,cb bM bW.2 ym rQ⟩;exact⟨U yW,(cr yW bW).1 rQ,(hU xW yW).1 wc⟩
 exact⟨γ,vN,pz,p2,e3 (cC pz.le) ox.2.1,vZ⟩
end
end Mo420249
theorem OMA.solution : type_of% @OMA.S_mo_420249.main := by
 have hex:∃α:Ordinal.{0},OMA.S_mo_420249.IsRecursivelyInaccessible α:=
   Mo420249.kx
 refine⟨hex,?_,λ α hLF=> ?_⟩
 . have h0:OMA.S_mo_420249.IsRecursivelyInaccessible
      (sInf {α|OMA.S_mo_420249.IsRecursivelyInaccessible α}):=csInf_mem hex
   refine Mo420249.jf h0 (λ x hx=>
     Classical.byContradiction λ hnc=> ?_) (λ _ hlt=>Mo420249.aU hlt)
   rcases Mo420249.g8 h0.1 ⟨x,hx,hnc⟩ with ⟨κ,hκ,hκr⟩
   exact not_lt_of_ge (csInf_le' (s:={α|OMA.S_mo_420249.IsRecursivelyInaccessible α}) hκr) hκ
 . refine le_of_not_gt λ hlt=> ?_
   by_cases hnc:∃x∈OMA.S_mo_420249.constructibleL α,
      ¬Mo420249.bK (OMA.S_mo_420249.constructibleL α) x
   . rcases Mo420249.g8 hLF.1 hnc with ⟨κ,hκα,hκr⟩
     exact not_lt_of_ge (csInf_le' (s:={α|OMA.S_mo_420249.IsRecursivelyInaccessible α}) hκr)
      (lt_trans hκα hlt)
   . have hc:∀x∈OMA.S_mo_420249.constructibleL α,
       Mo420249.bK (OMA.S_mo_420249.constructibleL α) x:=
      λ x hx=>Classical.byContradiction λ hn=>hnc ⟨x,hx,hn⟩
     have hri:=Mo420249.jG hLF.1 hc
      (Mo420249.jr hLF)
     exact not_lt_of_ge (csInf_le' (s:={α|OMA.S_mo_420249.IsRecursivelyInaccessible α}) hri) hlt
