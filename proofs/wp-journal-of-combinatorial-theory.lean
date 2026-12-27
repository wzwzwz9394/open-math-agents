import OMAStatements.S_wp_journal_of_combinatorial_theory
/-!
# The universality problem for C-free graphs is undecidable

This file is a port, not new mathematics. It is adapted from the Lean 4 development in
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment
at commit 4a77532db26107c5b333926bdcd6342d9166e2af, folder `cfree-universality/lean/`,
which formalizes the paper Universal graphs with forbidden subgraphs and the decision problem of
Cherlin and Shelah, by Qiyuan (Alex) Gu (University of Chicago), `cfree-universality/paper/` there.
The paper states that its proof was discovered by OpenAI's GPT-6.3 Astra under the substantial
direction of the author, and that the manuscript and the Lean formalization were written by
Anthropic's Claude Opus 5.5.

Licence: Apache License, Version 2.0, http://www.apache.org/licenses/LICENSE-2.0 (the repository's
LICENSE file names no copyright holder). This adapted file is under the same licence. It is provided
on an AS IS basis, without warranties or conditions of any kind.

Changes made here:
* 17 of the 30 source modules, cut down to the declarations this proof needs, put into one file and
  moved from Lean 4.35.0-rc4 to Lean 4.33.1 and its Mathlib; comments removed, most names and the
  layout shortened by script to fit the site's file size limit;
* the source reduces membership in a decided tree to universality (its `reduction`, a Pi-1-1 hardness
  statement for strong and weak universality); here only strong universality is kept, and the tree is
  fixed: for a program c, the all-zero lists of length n such that c has not halted within n steps;
* new at the end: that specialization, and the link to the definitions of this site's statement.

Proof. The tree above has an infinite branch exactly when c does not halt on input 0. The source turns
a program deciding a tree into a counter machine whose infinite runs have countably many instruction
sequences exactly when the tree has no infinite branch, then into finite relational constraints, then
into a finite list of finite connected graphs, all computably. That list has a strongly universal
countable graph exactly when c halts on 0, so deciding the statement would decide the halting problem.
-/
section
namespace ds
universe u v
def fU(Λ:ℕ→Type u)(V:Type v):Type (max u v):=
 ∀k:ℕ,(Fin k↪V)→Λ k
namespace fU
variable{Λ:ℕ→Type u}{V W X:Type*}
def comap(S:fU Λ V)(f:W↪V):fU Λ W:=fun k z=>S k (z.trans f)
lemma e5(S:fU Λ V)(f:W↪V)(g:X↪W):
  (S.comap f).comap g=S.comap (g.trans f):=rfl
lemma nR{p n:ℕ}(g c:Fin p↪Fin n):
  ∃σ:Equiv.Perm (Fin n),∀i,σ (g i)=c i:=by
 classical
 let e:{x//x∈Set.range g}≃{x//x∈Set.range c}:=
  (Equiv.ofInjective g g.injective).symm.trans (Equiv.ofInjective c c.injective)
 refine⟨e.extendSubtype,fun i=> ?_⟩
 rw[e.extendSubtype_apply_of_mem (g i) ⟨i,rfl⟩]
 simp[e,Equiv.ofInjective_symm_apply]
lemma nS (𝒜 : Set (Σ m : ℕ, fU Λ (Fin m))) (Ai : 𝒜.Countable)
  (vB:∀B∈𝒜,∀(m:ℕ) (f:Fin m↪Fin B.1),
    (⟨m,B.2.comap f⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜)
  (dj:∃A∈𝒜,A.1=0)
  (vC:∀A∈𝒜,∀B∈𝒜,A.1=0→B.1=0→A=B)
  (EV:∀A∈𝒜,∀rp∈𝒜,∀rt∈𝒜,
    ∀(jr:Fin A.1↪Fin rp.1) (gf:Fin A.1↪Fin rt.1),
     rp.2.comap jr=A.2→ rt.2.comap gf=A.2→
          ∃D∈𝒜,∃(kT:Fin rp.1↪Fin D.1) (jQ:Fin rt.1↪Fin D.1),
           D.2.comap kT=rp.2∧D.2.comap jQ=rt.2∧jr.trans kT=gf.trans jQ):
  ∃(W:Type) (_:Countable W) (U:fU Λ W),
   (∀(m:ℕ) (f:Fin m↪W),(⟨m,U.comap f⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜)∧
   ∀ (V : Type*) [Countable V] (S : fU Λ V),
      (∀ (m : ℕ) (f : Fin m ↪ V), (⟨m, S.comap f⟩ : Σ m : ℕ, fU Λ (Fin m)) ∈ 𝒜) →
          ∃e:V↪W,U.comap e=S:=by
 classical
 have:Countable 𝒜:=Ai.to_subtype
 have:∀k:ℕ,Countable {B:fU Λ (Fin (k+1))//
   (⟨k+1,B⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜}:=fun k=>
  Function.Injective.countable
   (f:=fun B=>(⟨⟨k+1,B.1⟩,B.2⟩:𝒜)) fun B B' h=>by
     have h':=congrArg Subtype.val h
     exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h').2)
 let Q:Type _:=Σ k m:ℕ,(Fin k↪Fin m)×(Fin k↪Fin (k+1))×
  {B:fU Λ (Fin (k+1))//(⟨k+1,B⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜}
 obtain⟨Cu,Aj⟩:=exists_surjective_nat (Option Q)
 have step:∀(S mI:𝒜) (o:Option Q),∃(T:𝒜) (h:S.1.1≤T.1.1),
   T.1.2.comap (Fin.castLEEmb h)=S.1.2∧
   ∀(jR:mI.1.1≤S.1.1),S.1.2.comap (Fin.castLEEmb jR)=mI.1.2→
    ∀(k:ℕ) (a:Fin k↪Fin mI.1.1) (f:Fin k↪Fin (k+1))
          (B:{B:fU Λ (Fin (k+1))//
            (⟨k+1,B⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜}),
          o=some ⟨k,mI.1.1,a,f,B⟩→B.1.comap f=mI.1.2.comap a→
           ∃b:Fin (k+1)↪Fin T.1.1,T.1.2.comap b=B.1∧
            f.trans b=(a.trans (Fin.castLEEmb jR)).trans (Fin.castLEEmb h):=by
  intro S mI o
  by_cases hv:∃(jR:mI.1.1≤S.1.1),S.1.2.comap (Fin.castLEEmb jR)=mI.1.2∧
    ∃(k:ℕ) (a:Fin k↪Fin mI.1.1) (f:Fin k↪Fin (k+1))
          (B:{B:fU Λ (Fin (k+1))//
            (⟨k+1,B⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜}),
          o=some ⟨k,mI.1.1,a,f,B⟩∧B.1.comap f=mI.1.2.comap a
  ·obtain⟨jR,vD,k,a,f,B,ho,hB⟩:=hv
   have hA:(⟨k,B.1.comap f⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜:=vB _ B.2 k f
   have dt:S.1.2.comap (a.trans (Fin.castLEEmb jR))=B.1.comap f:=by
    rw[hB,←vD]
    rfl
   obtain⟨D,hD,kT,jQ,Cv,Cw,hg⟩:=
    EV _ hA S.1 S.2 _ B.2 (a.trans (Fin.castLEEmb jR)) f dt rfl
   have oq:S.1.1≤D.1:=by simpa using Fintype.card_le_of_embedding kT
   obtain⟨σ,Ew⟩:=nR kT (Fin.castLEEmb oq)
   have lb:(Fin.castLEEmb oq).trans σ.symm.toEmbedding=kT:=by
    ext i:1
    change σ.symm (Fin.castLEEmb oq i)=kT i
    rw[←Ew i,Equiv.symm_apply_apply]
   have os:(jQ.trans σ.toEmbedding).trans σ.symm.toEmbedding=jQ:=by
    ext i:1
    exact σ.symm_apply_apply (jQ i)
   refine⟨⟨⟨D.1,D.2.comap σ.symm.toEmbedding⟩,vB D hD D.1 σ.symm.toEmbedding⟩,oq,
    ?_, ?_⟩
   ·change(D.2.comap σ.symm.toEmbedding).comap (Fin.castLEEmb oq)=S.1.2
    rw[e5,lb,Cv]
   ·intro Gp _ k' a' f' B' Gq _
    rw[ho]at Gq
    obtain⟨rfl,h2⟩:=Sigma.mk.inj_iff.mp (Option.some.inj Gq)
    have h3:=eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq h2)).2
    obtain⟨rfl,h4⟩:=Prod.mk.inj h3
    obtain⟨rfl,rfl⟩:=Prod.mk.inj h4
    refine⟨jQ.trans σ.toEmbedding, ?_, ?_⟩
    ·change(D.2.comap σ.symm.toEmbedding).comap (jQ.trans σ.toEmbedding)=B.1
     rw[e5,os,Cw]
    ·ext i:1
     have hi:kT (Fin.castLEEmb jR (a i))=jQ (f i):=DFunLike.congr_fun hg i
     change σ (jQ (f i))=_
     rw[←hi,Ew]
     rfl
  ·refine⟨S,le_rfl,rfl,fun jR vD k a f B ho hB=> ?_⟩
   exact absurd ⟨jR,vD,k,a,f,B,ho,hB⟩ hv
 choose next oq ot o7 using step
 obtain⟨E,hE,hE0⟩:=dj
 let Cx:ℕ→ℕ→𝒜:=Nat.rec (fun _=>⟨E,hE⟩) fun t h=>
  Function.update h (t+1) (next (h t) (h (Nat.unpair t).1) (Cu (Nat.unpair t).2))
 let l5:ℕ→𝒜:=fun t=>Cx t t
 have Cy:∀t s,s≤t→Cx t s=l5 s:=by
  intro t s h
  induction t,h using Nat.le_induction with
  | base=>rfl
  | succ t h ih=>
   refine Eq.trans ?_ ih
   exact Function.update_of_ne (by omega) _ _
 have Cz:∀t,l5 (t+1)=next (l5 t) (l5 (Nat.unpair t).1) (Cu (Nat.unpair t).2):=by
  intro t
  refine(Function.update_self _ _ _).trans ?_
  exact congrArg (fun S=>next (l5 t) S (Cu (Nat.unpair t).2))
   (Cy t (Nat.unpair t).1 (Nat.unpair_left_le t))
 have aN:∀t,∃h:(l5 t).1.1≤(l5 (t+1)).1.1,
   (l5 (t+1)).1.2.comap (Fin.castLEEmb h)=(l5 t).1.2:=by
  intro t
  rw[Cz t]
  exact⟨oq _ _ _,ot _ _ _⟩
 have qZ:Monotone fun t=>(l5 t).1.1:=
  monotone_nat_of_le_succ fun t=>(aN t).1
 have ka:∀s t (h:s≤t),
   (l5 t).1.2.comap (Fin.castLEEmb (qZ h))=(l5 s).1.2:=by
  intro s t h
  induction t,h using Nat.le_induction with
  | base=>rfl
  | succ t h ih=>
   obtain⟨h',hc⟩:=aN t
   rw[←ih,←hc]
   rfl
 let W:Type:={x:ℕ//∃t,x<(l5 t).1.1}
 have o8:∀{k:ℕ} (z:Fin k→W),∃t,∀i,(z i).1<(l5 t).1.1:=by
  intro k z
  choose t ht using fun i=>(z i).2
  exact⟨Finset.univ.sup t,fun i=>
   (ht i).trans_le (qZ (Finset.le_sup (Finset.mem_univ i)))⟩
 let lift:∀{k:ℕ} (z:Fin k↪W) (t:ℕ),(∀i,(z i).1<(l5 t).1.1)→
   (Fin k↪Fin (l5 t).1.1):=fun z t h=>
  ⟨fun i=>⟨(z i).1,h i⟩,fun i j EW=>
    z.injective (Subtype.ext (congrArg Fin.val EW))⟩
 let U:fU Λ W:=fun k z=>
  (l5 (o8 z).choose).1.2 k (lift z _ (o8 z).choose_spec)
 have hU:∀{k:ℕ} (z:Fin k↪W) (t:ℕ) (h:∀i,(z i).1<(l5 t).1.1),
   U k z=(l5 t).1.2 k (lift z t h):=by
  intro k z t h
  have sA:∀(s:ℕ) (hs:∀i,(z i).1<(l5 s).1.1) (M:ℕ) (EX:s≤M),
    (l5 s).1.2 k (lift z s hs)=
          (l5 M).1.2 k (lift z M fun i=>(hs i).trans_le (qZ EX)):=by
   intro s hs M EX
   rw[←ka s M EX]
   rfl
  exact(sA _ (o8 z).choose_spec _ (le_max_left _ t)).trans
   (sA t h _ (le_max_right _ t)).symm
 have ru:∀{m:ℕ} (f:Fin m↪W) (t:ℕ) (h:∀i,(f i).1<(l5 t).1.1),
   U.comap f=(l5 t).1.2.comap (lift f t h):=by
  intro m f t h
  funext k z
  exact hU (z.trans f) t fun i=>h (z i)
 have zv:∀(m:ℕ) (f:Fin m↪W),(⟨m,U.comap f⟩:Σ m:ℕ,fU Λ (Fin m))∈𝒜:=by
  intro m f
  obtain⟨t,ht⟩:=o8 f
  rw[ru f t ht]
  exact vB _ (l5 t).2 _ _
 have Ak:∀(k:ℕ) (a:Fin k↪W) (f:Fin k↪Fin (k+1)) (B:fU Λ (Fin (k+1))),
   (⟨k + 1, B⟩ : Σ m : ℕ, fU Λ (Fin m)) ∈ 𝒜 → B.comap f = U.comap a →
     ∃b:Fin (k+1)↪W,U.comap b=B∧f.trans b=a:=by
  intro k a f B hB G7
  obtain⟨s,hs⟩:=o8 a
  obtain⟨i,hi⟩:=Aj (some ⟨k,(l5 s).1.1,lift a s hs,f,⟨B,hB⟩⟩)
  let t:=Nat.pair s i
  have Al:s≤t:=Nat.left_le_pair s i
  have G8:Nat.unpair t=(s,i):=Nat.unpair_pair s i
  have sE:l5 (t+1)=next (l5 t) (l5 s) (Cu i):=by rw[Cz t,G8]
  have h':∃o9:Fin (k+1)↪Fin (l5 (t+1)).1.1,
    (l5 (t+1)).1.2.comap o9=B∧∀j,(o9 (f j)).1=(a j).1:=by
   rw[sE]
   obtain⟨o9,vE,Am⟩:=o7 (l5 t) (l5 s) (Cu i) (qZ Al) (ka s t Al)
    k (lift a s hs) f ⟨B,hB⟩ hi (G7.trans (ru a s hs))
   exact⟨o9,vE,fun j=>congrArg Fin.val (DFunLike.congr_fun Am j)⟩
  obtain⟨o9,vE,Am⟩:=h'
  let b:Fin (k+1)↪W:=⟨fun j=>⟨(o9 j).1,t+1,(o9 j).2⟩,fun x y h=>
   o9.injective (Fin.ext (by exact congrArg Subtype.val h))⟩
  refine⟨b, ?_, ?_⟩
  ·rw[ru b (t+1) fun j=>(o9 j).2]
   exact vE
  ·ext j:1
   exact Subtype.ext (Am j)
 refine⟨W,inferInstance,U,zv, ?_⟩
 intro V _ S hS
 obtain⟨oK,CA⟩:=Countable.exists_injective_nat V
 let Vn:ℕ→Type _:=fun n=>{v:V//oK v<n}
 have m0:∀n,Finite (Vn n):=fun n=>
  Finite.of_injective (fun v=>(⟨oK v.1,v.2⟩:Fin n)) fun v w h=>
   Subtype.ext (CA (congrArg Fin.val h))
 let nT:∀n,(Vn n↪W)→Prop:=fun n e=>
  U.comap e=S.comap (Function.Embedding.subtype _)
 let vF:∀n,Vn n↪Vn (n+1):=fun n=>
  ⟨fun v=>⟨v.1,Nat.lt_succ_of_lt v.2⟩,fun v w h=>
    Subtype.ext (by exact congrArg (fun x:Vn (n+1)=>x.1) h)⟩
 have ip:∃e:Vn 0↪W,nT 0 e:=by
  have:IsEmpty (Vn 0):=⟨fun v=>Nat.not_lt_zero _ v.2⟩
  refine⟨Function.Embedding.ofIsEmpty, ?_⟩
  funext k z
  let An:Fin k↪Fin 0:=
   ⟨fun i=>(this.false (z i)).elim,fun i=>(this.false (z i)).elim⟩
  let c:Fin 0↪W:=Function.Embedding.ofIsEmpty
  let d:Fin 0↪V:=Function.Embedding.ofIsEmpty
  have h0:=vC _ (zv 0 c) _ (hS 0 d) rfl rfl
  have h1:U.comap c=S.comap d:=eq_of_heq (Sigma.mk.inj_iff.mp h0).2
  have h2:=congrFun (congrFun h1 k) An
  change U k (z.trans Function.Embedding.ofIsEmpty)=
   S k (z.trans (Function.Embedding.subtype _))
  have e1:z.trans Function.Embedding.ofIsEmpty=An.trans c:=by
   ext i:1
   exact(this.false (z i)).elim
  have e2:z.trans (Function.Embedding.subtype _)=An.trans d:=by
   ext i:1
   exact(this.false (z i)).elim
  rw[e1,e2]
  exact h2
 have i8:∀n (e:Vn n↪W),nT n e→
   ∃e':Vn (n+1)↪W,nT (n+1) e'∧(vF n).trans e'=e:=by
  intro n e he
  by_cases hv:∃vG:V,oK vG=n
  ·obtain ⟨vG, CB⟩ := hv
   have:=m0 n
   let α:Fin (Nat.card (Vn n))≃Vn n:=(Finite.equivFin (Vn n)).symm
   let k:=Nat.card (Vn n)
   have vH:∀i:Fin k,(α i).1≠vG:=fun i h=>by
    have:=(α i).2
    rw[h,CB]at this
    exact lt_irrefl _ this
   let xX:Fin (k+1)→Vn (n+1):=
    Fin.lastCases ⟨vG,by omega⟩ fun i=>vF n (α i)
   have Ao:Function.Injective xX:=by
    intro x y
    induction x using Fin.lastCases with
    | last=>
          induction y using Fin.lastCases with
          | last=>intro _;rfl
          | cast j=>
           intro h
           simp only[xX,Fin.lastCases_last,Fin.lastCases_castSucc]at h
           exact absurd (congrArg Subtype.val h).symm (vH j)
    | cast i=>
          induction y using Fin.lastCases with
          | last=>
           intro h
           simp only[xX,Fin.lastCases_last,Fin.lastCases_castSucc]at h
           exact absurd (congrArg Subtype.val h) (vH i)
          | cast j=>
           intro h
           simp only[xX,Fin.lastCases_castSucc]at h
           rw[α.injective ((vF n).injective h)]
   have yf:Function.Surjective xX:=by
    intro v
    by_cases h:oK v.1<n
    ·refine⟨(α.symm ⟨v.1,h⟩).castSucc, ?_⟩
     simp only[xX,Fin.lastCases_castSucc,Equiv.apply_symm_apply]
     rfl
    ·refine⟨Fin.last k, ?_⟩
     simp only[xX,Fin.lastCases_last]
     have h':=v.2
     exact Subtype.ext (CA (by change oK vG=oK v.1;omega))
   let β:Fin (k+1)≃Vn (n+1):=Equiv.ofBijective xX ⟨Ao,yf⟩
   let CD:Fin (k+1)↪V:=β.toEmbedding.trans (Function.Embedding.subtype _)
   have CE:∀i:Fin k,β i.castSucc=vF n (α i):=fun i=>by
    change xX i.castSucc=_
    simp only[xX,Fin.lastCases_castSucc]
   have rv:(S.comap CD).comap Fin.castSuccEmb=U.comap (α.toEmbedding.trans e):=by
    have h1:Fin.castSuccEmb.trans CD=
           α.toEmbedding.trans (Function.Embedding.subtype _):=by
          ext i:1
          exact congrArg Subtype.val (CE i)
    rw[e5,h1,←e5,←e5,he]
   obtain⟨b,hb,G9⟩:=Ak k (α.toEmbedding.trans e) Fin.castSuccEmb (S.comap CD)
    (hS _ CD) rv
   refine⟨β.symm.toEmbedding.trans b, ?_, ?_⟩
   ·have h1:β.symm.toEmbedding.trans CD=Function.Embedding.subtype _:=by
          ext v:1
          exact congrArg Subtype.val (β.apply_symm_apply v)
    change U.comap (β.symm.toEmbedding.trans b)=S.comap (Function.Embedding.subtype _)
    rw[←e5,hb,e5,h1]
   ·ext v:1
    obtain⟨i,rfl⟩:=α.surjective v
    change b (β.symm (vF n (α i)))=e (α i)
    rw[←CE i,Equiv.symm_apply_apply]
    exact DFunLike.congr_fun G9 i
  ·have ef:∀v:Vn (n+1),oK v.1<n:=fun v=>by
    have h1:=v.2
    have h2:oK v.1≠n:=fun h=>hv ⟨v.1,h⟩
    omega
   let r:Vn (n+1)↪Vn n:=⟨fun v=>⟨v.1,ef v⟩,fun v w h=>
    Subtype.ext (by exact congrArg (fun x:Vn n=>x.1) h)⟩
   refine⟨r.trans e, ?_,rfl⟩
   change U.comap (r.trans e)=S.comap (Function.Embedding.subtype _)
   rw[←e5,he]
   rfl
 choose yg EY CF using i8
 let E':∀n,{e:Vn n↪W//nT n e}:=Nat.rec ⟨ip.choose,ip.choose_spec⟩
  fun n p=>⟨yg n p.1 p.2,EY n p.1 p.2⟩
 have EZ:∀n m (_:n≤ m) (v:V) (hv:oK v<n) (sB:oK v< m),
   (E' m).1 ⟨v,sB⟩=(E' n).1 ⟨v,hv⟩:=by
  intro n m Cc v hv
  induction m,Cc using Nat.le_induction with
  | base=>intro _;rfl
  | succ m Cc ih=>
   intro _
   have hm:oK v< m:=lt_of_lt_of_le hv Cc
   exact(DFunLike.congr_fun (CF m (E' m).1 (E' m).2) ⟨v,hm⟩).trans (ih hm)
 let e:V→W:=fun v=>(E' (oK v+1)).1 ⟨v,Nat.lt_succ_self _⟩
 have he:∀n (v:V) (hv:oK v<n),e v=(E' n).1 ⟨v,hv⟩:=fun n v hv=>
  (EZ (oK v+1) n hv v (Nat.lt_succ_self _) hv).symm
 have vI:Function.Injective e:=by
  intro v w h
  have h1:=he (max (oK v) (oK w)+1) v (by omega)
  have h2:=he (max (oK v) (oK w)+1) w (by omega)
  rw[h1,h2]at h
  exact congrArg (fun x:Vn (max (oK v) (oK w)+1)=>x.1) ((E' _).1.injective h)
 refine⟨⟨e,vI⟩, ?_⟩
 funext k z
 let N:=Finset.univ.sup (fun i=>oK (z i))+1
 have hz:∀i,oK (z i)<N:=fun i=>
  Nat.lt_succ_of_le (Finset.le_sup (f:=fun i=>oK (z i)) (Finset.mem_univ i))
 let z':Fin k↪Vn N:=⟨fun i=>⟨z i,hz i⟩,fun i j h=>
  z.injective (by exact congrArg (fun x:Vn N=>x.1) h)⟩
 have h1:=congrFun (congrFun (E' N).2 k) z'
 have h2:z.trans ⟨e,vI⟩=z'.trans (E' N).1:=by
  ext i:1
  exact he N (z i) (hz i)
 change U k (z.trans ⟨e,vI⟩)=S k z
 rw[h2]
 exact h1
end fU
end ds
end
section
universe u v
namespace ds
open SimpleGraph
def lX(T:List ℕ→Prop):Prop:=
 ∀s t,t<+:s→T s→T t
def nU(T:List ℕ→Prop):Prop:=
 ∃f:ℕ→ℕ,∀d:ℕ,T (List.ofFn fun i:Fin d=>f i)
def gs (T:List ℕ→Prop):Prop:=
 ¬nU T
end ds
end
section
namespace ds
def cH(a v:ℕ):ℕ:=2^v*(2*a+1)
lemma pa(a v:ℕ):0<cH a v:=by
 unfold cH
 exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
lemma uY(a v:ℕ):a<cH a v:=by
 unfold cH
 have E0:1≤2^v:=Nat.one_le_pow v 2 (by omega)
 calc a<2*a+1:=by omega
  _=1*(2*a+1):=(Nat.one_mul _).symm
  _≤2^v*(2*a+1):=Nat.mul_le_mul_right _ E0
def b9:ℕ→ℕ×ℕ
 | 0=>(0,0)
 | n+1=>
  if(n+1)% 2=0 then
   have:(n+1)/2<n+1:=Nat.div_lt_self (by omega) (by omega)
   let p:=b9 ((n+1)/2)
   (p.1,p.2+1)
  else
   ((n+1)/2,0)
lemma pb(n:ℕ)(hn:0<n):
  cH (b9 n).1 (b9 n).2=n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
  cases n with
  | zero=>omega
  | succ m=>
   unfold b9
   by_cases uy:(m+1)% 2=0
   ·rw[if_pos uy]
    have ef:(m+1)/2< m+1:=Nat.div_lt_self (by omega) (by omega)
    have kU:0<(m+1)/2:=by omega
    have fB:=ih ((m+1)/2) ef kU
    dsimp only
    unfold cH at fB⊢
    rw[pow_succ,Nat.mul_assoc,Nat.mul_comm 2,←Nat.mul_assoc,fB]
    omega
   ·rw[if_neg uy]
    dsimp only[cH]
    rw[pow_zero,Nat.one_mul]
    omega
lemma jS(n:ℕ)(hn:0<n):(b9 n).1<n:=by
 have h:=pb n hn
 have ef:=uY (b9 n).1 (b9 n).2
 omega
lemma nV(a v:ℕ):b9 (cH a v)=(a,v):=by
 induction v with
 | zero=>
  have kU:cH a 0=(2*a)+1:=by simp[cH]
  rw[kU]
  unfold b9
  have Ap:(2*a+1)% 2≠0:=by omega
  rw[if_neg Ap]
  ext<;>dsimp
  omega
 | succ v ih=>
  have dA:cH a (v+1)=2*cH a v:=by
   simp[cH,pow_succ];ring
  have kU:0<cH a v:=pa a v
  obtain⟨m,hm⟩:∃m,cH a (v+1)=m+1:=⟨cH a (v+1)-1,by omega⟩
  rw[hm]
  unfold b9
  have uy:(m+1)% 2=0:=by omega
  rw[if_pos uy]
  have kb:(m+1)/2=cH a v:=by omega
  rw[kb,ih]
def bc:ℕ→List ℕ
 | 0=>[]
 | n+1=>
  have:(b9 (n+1)).1<n+1:=jS (n+1) (by omega)
  bc (b9 (n+1)).1++[(b9 (n+1)).2]
lemma pd:bc 0=[]:=by unfold bc;rfl
lemma jT (a v:ℕ):bc (cH a v)=bc a++[v]:=by
 obtain⟨m,hm⟩:∃m,cH a v=m+1:=⟨cH a v-1,by have:=pa a v;omega⟩
 rw[hm]
 conv_lhs=>unfold bc
 rw[←hm,nV]
inductive aA (R:ℕ) where
 | d2 (r:Fin R)
 | gg (r:Fin R)
 | aY (r:Fin R)
 | d0
 deriving DecidableEq
structure d3(Q R:ℕ)where
 fC:Fin Q
 q3:Fin Q
 op:aA R
 deriving DecidableEq
structure ai where
 bH:ℕ
 ah:ℕ
 ak:List (d3 bH ah)
inductive RegVal where
 | ray (iR:ℕ) (n:ℕ)
 | line (iR:ℕ) (z:ℤ)
 | cycle (iR:ℕ) (cb:ℕ) (pos:Fin (cb+2))
 deriving DecidableEq
namespace RegVal
instance:Countable RegVal:=by
 let φ:RegVal→(ℕ×ℕ)⊕(ℕ×ℤ)⊕(ℕ×Σ l:ℕ,Fin (l+2)):=fun v=>
  match v with
  | ray c n=>Sum.inl (c,n)
  | line c z=>Sum.inr (Sum.inl (c,z))
  | cycle c l p=>Sum.inr (Sum.inr (c,⟨l,p⟩))
 have eU:Function.Injective φ:=by
  intro x y h
  cases x<;>cases y<;>simp[φ]at h
  ·rcases h with⟨rfl,rfl⟩;rfl
  ·rcases h with⟨rfl,rfl⟩;rfl
  ·rcases h with⟨rfl,rfl,hp⟩;rw[eq_of_heq hp]
 exact Function.Injective.countable eU
def succ:RegVal→RegVal
 | ray c n=>ray c (n+1)
 | line c z=>line c (z+1)
 | cycle c l p=>cycle c l ⟨(p.1+1)% (l+2),Nat.mod_lt _ (by omega)⟩
def dP:RegVal→Option RegVal
 | ray _ 0=>none
 | ray c (n+1)=>some (ray c n)
 | line c z=>some (line c (z-1))
 | cycle c l p=>some (cycle c l ⟨(p.1+l+1)% (l+2),Nat.mod_lt _ (by omega)⟩)
lemma kc(v:RegVal):v.succ≠v:=by
 cases v with
 | ray c n=>simp[succ]
 | line c z=>simp[succ]
 | cycle c l p=>
  intro h
  have hp:(p.1+1)% (l+2)=p.1:=by
   have:=cycle.inj h
   exact congrArg Fin.val (eq_of_heq this.2.2)
  have ef:=p.2
  by_cases fR:p.1+1<l+2
  ·rw[Nat.mod_eq_of_lt fR]at hp;omega
  ·have bY:p.1+1=l+2:=by omega
   rw[bY,Nat.mod_self]at hp;omega
lemma lY(v:RegVal):v.succ.dP=some v:=by
 cases v with
 | ray c n=>rfl
 | line c z=>simp[succ,dP]
 | cycle c l p=>
  simp only[succ,dP,Option.some.injEq]
  congr 1
  apply Fin.ext
  dsimp only
  have h1:((p.1+1)% (l+2)+l+1)% (l+2)=(p.1+(l+2))% (l+2):=by
   have:(p.1+1)% (l+2)+l+1=(p.1+1)% (l+2)+(l+1):=by omega
   rw[this,Nat.add_mod,Nat.mod_mod,←Nat.add_mod]
   congr 1;omega
  rw[h1,Nat.add_mod_right,Nat.mod_eq_of_lt p.2]
lemma kd{v u:RegVal}(h:v.dP=some u):u.succ=v:=by
 cases v with
 | ray c n=>
  cases n with
  | zero=>simp[dP]at h
  | succ n=>simp[dP]at h;rw[←h];rfl
 | line c z=>
  simp[dP]at h;rw[←h];simp[succ]
 | cycle c l p=>
  simp only[dP,Option.some.injEq]at h
  rw[←h]
  simp only[succ]
  congr 1
  apply Fin.ext
  dsimp only
  have h1:((p.1+l+1)% (l+2)+1)% (l+2)=(p.1+(l+2))% (l+2):=by
   rw[Nat.add_mod,Nat.mod_mod,←Nat.add_mod]
   have:p.1+l+1+1=p.1+(l+2):=by omega
   rw[this]
  rw[h1,Nat.add_mod_right,Nat.mod_eq_of_lt p.2]
lemma g3{v:RegVal}:v.dP=none↔∃c:ℕ,v=ray c 0:=by
 cases v with
 | ray c n=>
  cases n with
  | zero=>simp[dP]
  | succ n=>simp[dP]
 | line c z=>simp[dP]
 | cycle c l p=>simp[dP]
lemma m1{v u:RegVal}(h:v.dP=some u):u≠v:=by
 intro bY;subst bY;exact kc u (kd h)
lemma pe:Function.Injective succ:=by
 intro u v h
 have:=congrArg dP h
 rw[lY,lY]at this
 exact Option.some.inj this
end RegVal
def aA.ab{R:ℕ}(op:aA R)(x y:Fin R→RegVal):Prop:=
 match op with
 | .d2 r=>y=Function.update x r (x r).succ
 | .gg r=>(x r).dP=some (y r)∧∀j≠r,y j=x j
 | .aY r=>(x r).dP=none∧y=x
 | .d0=>y=x
lemma aA.fI{R:ℕ}{op:aA R}{x l6 l7:Fin R→RegVal}
  (h1:op.ab x l6)(h2:op.ab x l7):l6=l7:=by
 cases op with
 | d2 r=>exact h1.trans h2.symm
 | gg r=>
  funext j
  by_cases hj:j=r
  ·subst hj
   exact Option.some.inj (h1.1.symm.trans h2.1)
  ·rw[h1.2 j hj,h2.2 j hj]
 | aY r=>exact h1.2.trans h2.2.symm
 | d0=>exact h1.trans h2.symm
abbrev ei (M:ai):Type:=Fin M.bH×(Fin M.ah→RegVal)
def d3.ab{Q R:ℕ}(dc:d3 Q R)(c₁ c₂:Fin Q×(Fin R→RegVal)):Prop:=
 c₁.1=dc.fC∧c₂.1=dc.q3∧dc.op.ab c₁.2 c₂.2
lemma d3.fI{Q R:ℕ}{dc:d3 Q R}{c c₁ c₂:Fin Q×(Fin R→RegVal)}
  (h1:dc.ab c c₁)(h2:dc.ab c c₂):c₁=c₂:=
 Prod.ext (h1.2.1.trans h2.2.1.symm) (aA.fI h1.2.2 h2.2.2)
structure vJ(M:ai)where
 cb:ℕ
 dd:Fin (cb+1)→ei M
 dc:Fin cb→Fin M.ak.length
 valid:∀i:Fin cb,(M.ak[dc i]).ab (dd i.castSucc) (dd i.succ)
structure ld(M:ai)where
 cb:ℕ
 dd:Fin (cb+2)→ei M
 dc:Fin (cb+2)→Fin M.ak.length
 valid:∀i:Fin (cb+2),
  (M.ak[dc i]).ab (dd i)
    (dd ⟨(i.1+1)% (cb+2),Nat.mod_lt _ (by omega)⟩)
structure ca(M:ai)where
 dd:ℕ→ei M
 dc:ℕ→Fin M.ak.length
 valid:∀i:ℕ,(M.ak[dc i]).ab (dd i) (dd (i+1))
instance(M:ai):Countable (vJ M):=by
 let φ:vJ M→Σ l:ℕ,(Fin (l+1)→ei M)×(Fin l→Fin M.ak.length):=
  fun r=>⟨r.cb,r.dd,r.dc⟩
 have eU:Function.Injective φ:=by
  intro dI ey h
  rcases dI with⟨gu,c₁,a₁,_⟩
  rcases ey with⟨gv,c₂,a₂,_⟩
  simp only[φ,Sigma.mk.inj_iff]at h
  rcases h with⟨rfl,h2⟩
  rcases Prod.mk.inj (eq_of_heq h2)with⟨rfl,rfl⟩
  rfl
 exact Function.Injective.countable eU
instance(M:ai):Countable (ld M):=by
 let φ:ld M→Σ l:ℕ,(Fin (l+2)→ei M)×(Fin (l+2)→Fin M.ak.length):=
  fun r=>⟨r.cb,r.dd,r.dc⟩
 have eU:Function.Injective φ:=by
  intro dI ey h
  rcases dI with⟨gu,c₁,a₁,_⟩
  rcases ey with⟨gv,c₂,a₂,_⟩
  simp only[φ,Sigma.mk.inj_iff]at h
  rcases h with⟨rfl,h2⟩
  rcases Prod.mk.inj (eq_of_heq h2)with⟨rfl,rfl⟩
  rfl
 exact Function.Injective.countable eU
structure ag(D:List ℕ→Bool)where
 ah:ℕ
 dJ:3≤ah
 bH:ℕ
 ez:Fin bH
 cX:Fin bH
 pg:ez≠cX
 ak:List (d3 bH ah)
 mx:∀a∈ak,a.fC≠cX
 Gr:∀(i j:Fin ak.length) (c c₁ c₂:Fin bH×(Fin ah→RegVal)),
  (ak[i]).ab c c₁→(ak[j]).ab c c₂→i=j
 sound:∀(aW:Fin ah→ℕ) (a:ℕ) (cb:ℕ)
   (dd:Fin (cb+1)→Fin bH×(Fin ah→RegVal))
   (dc:Fin cb→Fin ak.length),
   (∀i:Fin cb,(ak[dc i]).ab (dd i.castSucc) (dd i.succ))→
   dd 0=(ez,fun r=>RegVal.ray (aW r) (if r.1=0 then a else 0))→
   (dd (Fin.last cb)).1=cX→
   D (bc a)=true∧
   (dd (Fin.last cb)).2 ⟨0,by omega⟩=RegVal.ray (aW ⟨0,by omega⟩) a
 m2:∀(a:ℕ),D (bc a)=true→
   ∃(cb:ℕ) (dd:Fin (cb+1)→Fin bH×(Fin ah→RegVal))
    (dc:Fin cb→Fin ak.length),
    (∀i:Fin cb,(ak[dc i]).ab (dd i.castSucc) (dd i.succ))∧
    dd 0=(ez,fun r=>RegVal.ray 0 (if r.1=0 then a else 0))∧
    (dd (Fin.last cb)).1=cX∧
    (∀r:Fin ah,∃n,(dd (Fin.last cb)).2 r=RegVal.ray 0 n)∧
    (dd (Fin.last cb)).2 ⟨0,by omega⟩=RegVal.ray 0 a
namespace ag
def ao{D:List ℕ→Bool}(af:ag D):ℕ:=
 af.ah+17+af.bH
def eA{D}(af:ag D):Fin (af.ao):=⟨0,by unfold ao;omega⟩
def aS{D}(af:ag D)(r:ℕ)(hr:r<af.ah):Fin (af.ao):=
 ⟨r,by unfold ao;omega⟩
def bn{D}(af:ag D):Fin (af.ao):=⟨af.ah+0,by unfold ao;omega⟩
def bz{D}(af:ag D):Fin (af.ao):=⟨af.ah+1,by unfold ao;omega⟩
def bF{D}(af:ag D):Fin (af.ao):=⟨af.ah+2,by unfold ao;omega⟩
def bA{D}(af:ag D):Fin (af.ao):=⟨af.ah+3,by unfold ao;omega⟩
def a5{D}(af:ag D):Fin (af.ao):=⟨af.ah+4,by unfold ao;omega⟩
def a6{D}(af:ag D):Fin (af.ao):=⟨af.ah+5,by unfold ao;omega⟩
def bZ{D}(af:ag D):Fin (af.ao):=⟨af.ah+6,by unfold ao;omega⟩
def b0{D}(af:ag D):Fin (af.ao):=⟨af.ah+7,by unfold ao;omega⟩
def ck{D}(af:ag D):Fin (af.ao):=⟨af.ah+8,by unfold ao;omega⟩
def a3{D}(af:ag D):Fin (af.ao):=⟨af.ah+9,by unfold ao;omega⟩
def bB{D}(af:ag D):Fin (af.ao):=⟨af.ah+10,by unfold ao;omega⟩
def aP{D}(af:ag D):Fin (af.ao):=⟨af.ah+11,by unfold ao;omega⟩
def bk{D}(af:ag D):Fin (af.ao):=⟨af.ah+12,by unfold ao;omega⟩
def b3{D}(af:ag D):Fin (af.ao):=⟨af.ah+13,by unfold ao;omega⟩
def b4{D}(af:ag D):Fin (af.ao):=⟨af.ah+14,by unfold ao;omega⟩
def aZ{D}(af:ag D):Fin (af.ao):=⟨af.ah+15,by unfold ao;omega⟩
def bC{D}(af:ag D):Fin (af.ao):=⟨af.ah+16,by unfold ao;omega⟩
def bt{D}(af:ag D)(q:Fin af.bH):Fin (af.ao):=
 ⟨af.ah+17+q.1,by unfold ao;omega⟩
def a9{D}(af:ag D):Fin af.ah:=⟨0,by have:=af.dJ;omega⟩
def bP{D}(af:ag D):Fin af.ah:=⟨1,by have:=af.dJ;omega⟩
def b5{D}(af:ag D):Fin af.ah:=⟨2,by have:=af.dJ;omega⟩
def bD{D}(af:ag D):List (d3 af.ao af.ah):=
 (List.finRange (af.ah-1)).flatMap fun i=>
   let r:ℕ:=i.1+1
   have hr:r<af.ah:=by omega
   let vK:Fin af.ao:=af.aS r hr
   let yg:Fin af.ao:=
    if h:r+1<af.ah then af.aS (r+1) h else af.bn
   [⟨vK,vK, .gg ⟨r,hr⟩⟩,⟨vK,yg, .aY ⟨r,hr⟩⟩]
def au{D}(af:ag D):List (d3 af.ao af.ah):=
 let Q:=af.ao
 let R:=af.ah
 let r0:=af.a9
 let r1:=af.bP
 let r2:=af.b5
 let base:List (d3 Q R):=
  [
   ⟨af.bt af.cX,af.eA, .d0⟩,
   ⟨af.bt af.cX,af.eA, .d0⟩,
   ⟨af.a5,af.a6, .d0⟩,
   ⟨af.a5,af.a5, .d2 r1⟩,
   ⟨af.eA,af.aS 1 (by have:=af.dJ;omega), .d0⟩,
   ⟨af.bn,af.bz, .gg r0⟩,
   ⟨af.bz,af.bn, .d2 r1⟩,
   ⟨af.bn,af.bF, .aY r0⟩,
   ⟨af.bF,af.bA, .gg r1⟩,
   ⟨af.bA,af.bF, .d2 r0⟩,
   ⟨af.bF,af.a5, .aY r1⟩,
   ⟨af.a6,af.bZ, .gg r0⟩,
   ⟨af.bZ,af.b0, .d2 r2⟩,
   ⟨af.b0,af.a6, .d2 r2⟩,
   ⟨af.a6,af.ck, .aY r0⟩,
   ⟨af.ck,af.a3, .d2 r2⟩,
   ⟨af.a3,af.bB, .gg r2⟩,
   ⟨af.bB,af.a3, .d2 r0⟩,
   ⟨af.a3,af.aP, .aY r2⟩,
   ⟨af.aP,af.bk, .gg r1⟩,
   ⟨af.aP,af.bt af.ez, .aY r1⟩,
   ⟨af.bk,af.b3, .gg r0⟩,
   ⟨af.b3,af.b4, .d2 r2⟩,
   ⟨af.b4,af.bk, .d2 r2⟩,
   ⟨af.bk,af.aZ, .aY r0⟩,
   ⟨af.aZ,af.bC, .gg r2⟩,
   ⟨af.bC,af.aZ, .d2 r0⟩,
   ⟨af.aZ,af.aP, .aY r2⟩]
 let uZ:List (d3 Q R):=
  af.ak.map fun a=>⟨af.bt a.fC,af.bt a.q3,a.op⟩
 base++af.bD++uZ
def c0{D}(af:ag D):ai where
 bH:=af.ao
 ah:=af.ah
 ak:=af.au
end ag
end ds
end
section
namespace ds
def aA.cO{R:ℕ}:aA R→Bool
 | .d2 _=>true
 | .gg _=>true
 | .aY _=>false
 | .d0=>false
def aA.c7{R:ℕ}:aA R→Option (Fin R)
 | .d2 r=>some r
 | .gg r=>some r
 | .aY _=>none
 | .d0=>none
def an(M:ai)(j:Fin M.ak.length):ℕ:=
 if(M.ak[j.1]).op.cO then M.ah+3 else M.ah+2
lemma iH(M:ai)(j:Fin M.ak.length):2≤an M j:=by
 unfold an
 split<;>omega
lemma sF(M:ai)(j:Fin M.ak.length):
  an M j≤M.ah+3:=by
 unfold an
 split<;>omega
lemma gW{M:ai}{j:Fin M.ak.length}
  (h:(M.ak[j.1]).op.cO=true):an M j=M.ah+3:=by
 simp[an,h]
lemma el{M:ai}{j:Fin M.ak.length}{k:Fin (an M j)}
  (qB:¬k.1<M.ah+2):(M.ak[j.1]).op.cO=true:=by
 have hk:=k.2
 unfold an at hk
 cases hb:(M.ak[j.1]).op.cO
 ·simp[hb]at hk;omega
 ·rfl
def bq(M:ai)(j:Fin M.ak.length):Fin (an M j):=
 ⟨0,by have:=iH M j;omega⟩
def cm(M:ai)(j:Fin M.ak.length):Fin (an M j):=
 ⟨1,by have:=iH M j;omega⟩
def iS(M:ai)(j:Fin M.ak.length)(sG:Bool):Fin (an M j):=
 if sG then cm M j else bq M j
def gp(M:ai)(j:Fin M.ak.length)(sG:Bool):Fin M.bH:=
 if sG then(M.ak[j.1]).q3 else(M.ak[j.1]).fC
def bV(M:ai)(j:Fin M.ak.length)(r:Fin M.ah):
  Fin (an M j):=
 ⟨2+r.1,by unfold an;split<;>omega⟩
def bI (M : ai) (j : Fin M.ak.length) (r : Fin M.ah) :
  Fin (an M j):=
 if h:(M.ak[j.1]).op.c7=some r then
  ⟨M.ah+2,by
    have js:(M.ak[j.1]).op.cO=true:=by
        cases fp:(M.ak[j.1]).op<;>simp[aA.c7,aA.cO,fp]at h⊢
    rw[gW js];omega⟩
 else
  bV M j r
def cR(M:ai)(j:Fin M.ak.length)(sG:Bool)
  (r:Fin M.ah):Fin (an M j):=
 if sG then bI M j r else bV M j r
def cy(M:ai)(j:Fin M.ak.length)(k:Fin (an M j)):
  Option (Fin M.ah):=
 if h0:k.1<2 then
  none
 else if h1:k.1<M.ah+2 then
  some ⟨k.1-2,by omega⟩
 else
  (M.ak[j.1]).op.c7
lemma lf(M:ai)(j:Fin M.ak.length):
  cy M j (bq M j)=none:=by
 simp[cy,bq]
lemma lg(M:ai)(j:Fin M.ak.length):
  cy M j (cm M j)=none:=by
 simp[cy,cm]
lemma m3(M:ai)(j:Fin M.ak.length)(b:Bool):
  cy M j (iS M j b)=none:=by
 cases b<;>simp[iS,lf,lg]
lemma eO(M:ai)(j:Fin M.ak.length)(r:Fin M.ah):
  cy M j (bV M j r)=some r:=by
 unfold cy bV
 have h1:¬(2+r.1<2):=by omega
 have h2:2+r.1<M.ah+2:=by omega
 simp[h1,h2]
lemma fW(M:ai)(j:Fin M.ak.length)(r:Fin M.ah):
  cy M j (bI M j r)=some r:=by
 unfold bI
 split_ifs with h
 ·unfold cy
  have h1:¬(M.ah+2<2):=by omega
  simp[h1,h]
 ·exact eO M j r
lemma iq(M:ai)(j:Fin M.ak.length)(b:Bool)
  (r:Fin M.ah):cy M j (cR M j b r)=some r:=by
 cases b<;>simp[cR,eO,fW]
def d4(M:ai)(j:Fin M.ak.length)(r:Fin M.ah):
  Option (Fin (an M j)×Fin (an M j)):=
 match(M.ak[j.1]).op with
 | .d2 r'=>if r'=r then some (bV M j r,bI M j r)else none
 | .gg r'=>if r'=r then some (bI M j r,bV M j r)else none
 | _=>none
def g4(M:ai)(j:Fin M.ak.length)(r:Fin M.ah):
  Option (Fin (an M j)):=
 match(M.ak[j.1]).op with
 | .aY r'=>if r'=r then some (bV M j r)else none
 | _=>none
lemma ph{M:ai}{j:Fin M.ak.length}{r:Fin M.ah}
  {a b:Fin (an M j)}(h:d4 M j r=some (a,b)):a≠b:=by
 unfold d4 at h
 cases fp:(M.ak[j.1]).op<;>simp[fp]at h
 ·rcases h with⟨rfl,rfl,rfl⟩
  intro bY
  have dA:=congrArg Fin.val bY
  simp[bV,bI,aA.c7,fp]at dA
  omega
 ·rcases h with⟨rfl,rfl,rfl⟩
  intro bY
  have dA:=congrArg Fin.val bY
  simp[bV,bI,aA.c7,fp]at dA
  omega
structure a7(M:ai)(V:Type*)where
 dr:∀j:Fin M.ak.length,(Fin (an M j)→V)→Prop
 inj:∀j en,dr j en→Function.Injective en
namespace a7
def eP{M:ai}{V:Type*}(S:a7 M V)(r:Fin M.ah)
  (x y:V):Prop:=
 ∃(j:Fin M.ak.length) (en:Fin (an M j)→V) (a b:Fin (an M j)),
  S.dr j en∧d4 M j r=some (a,b)∧en a=x∧en b=y
def ju{M:ai}{V:Type*}(S:a7 M V)(r:Fin M.ah)
  (x:V):Prop:=
 ∃(j:Fin M.ak.length) (en:Fin (an M j)→V) (a:Fin (an M j)),
  S.dr j en∧g4 M j r=some a∧en a=x
lemma tR{M:ai}{V:Type*}{S:a7 M V}{r:Fin M.ah}
  {x y:V}(h:S.eP r x y):x≠y:=by
 rcases h with⟨j,en,a,b,fB,dB,rfl,rfl⟩
 exact fun bY=>ph dB (S.inj j en fB bY)
end a7
def ea (M : ai) {V : Type*} (S : a7 M V) : Prop :=
 (∀ (aK aR : Fin M.ak.length) (eb : Fin (an M aK) → V)
     (ec:Fin (an M aR)→V) (ir:Fin (an M aK)) (g5:Fin (an M aR)),
     S.dr aK eb→S.dr aR ec→eb ir=ec g5→
     cy M aK ir=cy M aR g5)∧
 (∀ (aK aR : Fin M.ak.length) (eb : Fin (an M aK) → V)
     (ec:Fin (an M aR)→V) (fe fA:Bool),
     S.dr aK eb→S.dr aR ec→
     eb (iS M aK fe)=ec (iS M aR fA)→
     gp M aK fe=gp M aR fA∧
     ∀r:Fin M.ah,eb (cR M aK fe r)=ec (cR M aR fA r))∧
 (∀ (aK aR : Fin M.ak.length) (eb : Fin (an M aK) → V)
     (ec:Fin (an M aR)→V),
     S.dr aK eb→S.dr aR ec→
     eb (bq M aK)=ec (bq M aR)→
     ∃h:aK=aR,∀k:Fin (an M aK),
        eb k=ec (k.cast (congrArg (an M) h)))∧
 (∀r:Fin M.ah,
   (∀x l6 l7,S.eP r x l6→S.eP r x l7→l6=l7)∧
   (∀f2 gw y,S.eP r f2 y→S.eP r gw y→f2=gw)∧
   (∀x y,S.ju r y→¬S.eP r x y))
structure eo(M:ai){V W:Type*}
  (oL:a7 M V)(oM:a7 M W)where
 toEmbedding:V↪W
 f8:∀j en,oL.dr j en→ oM.dr j (toEmbedding∘en)
namespace eo
instance{M:ai}{V W:Type*}{oL:a7 M V}{oM:a7 M W}:
  CoeFun (eo M oL oM) (fun _=>V→W):=
 ⟨fun e=>e.toEmbedding⟩
end eo
lemma jU{M:ai}{V W:Type*}
  {oL:a7 M V}{oM:a7 M W}
  (e:eo M oL oM)(c3:ea M oM):ea M oL:=by
 rcases c3 with⟨h1,Ha,Hb,h3⟩
 refine⟨?_, ?_, ?_, ?_⟩
 ·intro aK aR eb ec ir g5 jw jV bY
  exact h1 aK aR _ _ ir g5 (e.f8 aK eb jw) (e.f8 aR ec jV)
   (congrArg e.toEmbedding bY)
 ·intro aK aR eb ec fe fA jw jV bY
  have h:=Ha aK aR _ _ fe fA (e.f8 aK eb jw) (e.f8 aR ec jV)
   (congrArg e.toEmbedding bY)
  exact⟨h.1,fun r=>e.toEmbedding.injective (h.2 r)⟩
 ·intro aK aR eb ec jw jV bY
  rcases Hb aK aR _ _ (e.f8 aK eb jw) (e.f8 aR ec jV)
   (congrArg e.toEmbedding bY)with⟨hj,vL⟩
  exact⟨hj,fun k=>e.toEmbedding.injective (vL k)⟩
 ·intro r
  have m4:∀x y,oL.eP r x y→ oM.eP r (e x) (e y):=by
   rintro x y ⟨j,en,a,b,hr,dB,rfl,rfl⟩
   exact⟨j,e.toEmbedding∘en,a,b,e.f8 j en hr,dB,rfl,rfl⟩
  have yh:∀x,oL.ju r x→ oM.ju r (e x):=by
   rintro x ⟨j,en,a,hr,dB,rfl⟩
   exact⟨j,e.toEmbedding∘en,a,e.f8 j en hr,dB,rfl⟩
  refine⟨?_, ?_, ?_⟩
  ·intro x l6 l7 dt c3
   exact e.toEmbedding.injective ((h3 r).1 _ _ _ (m4 _ _ dt) (m4 _ _ c3))
  ·intro f2 gw y dt c3
   exact e.toEmbedding.injective ((h3 r).2.1 _ _ _ (m4 _ _ dt) (m4 _ _ c3))
  ·intro x y hz hs
   exact(h3 r).2.2 _ _ (yh _ hz) (m4 _ _ hs)
def aB{A:Type*}(f:A→Option A):ℕ→A→Option A
 | 0,x=>some x
 | n+1,x=>(aB f n x).bind f
@[simp]
lemma iT{A:Type*}(f:A→Option A)(x:A):
  aB f 0 x=some x:=rfl
@[simp]
lemma fJ{A:Type*}(f:A→Option A)(n:ℕ)(x:A):
  aB f (n+1) x=(aB f n x).bind f:=rfl
lemma lh{A:Type*}(f:A→Option A)(x:A):
  aB f 1 x=f x:=rfl
lemma a1{A:Type*}(f:A→Option A)(m n:ℕ)(x:A):
  aB f (m+n) x=(aB f m x).bind (aB f n):=by
 induction n with
 | zero=>
  cases aB f m x<;>rfl
 | succ n ih=>
  change(aB f (m+n) x).bind f=_
  rw[ih,Option.bind_assoc]
  rfl
lemma iu{A:Type*}{f:A→Option A}{cz:A}{L:ℕ}
  (sH:aB f L cz=some cz)(m:ℕ):
  aB f m cz=aB f (m% L) cz:=by
 have pj:∀q:ℕ,aB f (L*q) cz=some cz:=by
  intro q
  induction q with
  | zero=>rfl
  | succ q ih=>rw[Nat.mul_succ,a1,ih,Option.bind_some,sH]
 have kb:L*(m/L)+m% L=m:=Nat.div_add_mod m L
 conv_lhs=>rw[←kb,a1,pj (m/L),Option.bind_some]
section mJ
lemma jW
  {A:Type*}[Countable A]
  (f9:A→A→Prop)
  (aY:A→Prop)
  (q4:∀x,¬f9 x x)
  (CI:∀x l6 l7,f9 x l6→f9 x l7→l6=l7)
  (eU:∀f2 gw y,f9 f2 y→f9 gw y→f2=gw)
  (sI:∀x y,aY y→¬f9 x y):
  ∃φ:A↪RegVal,
   (∀x y,f9 x y→(φ x).succ=φ y)∧
   (∀x,aY x→(φ x).dP=none):=by
 classical
 let f:A→Option A:=fun x=>
  if h:∃y,f9 x y then some (Classical.choose h)else none
 let p:A→Option A:=fun y=>
  if h:∃x,f9 x y then some (Classical.choose h)else none
 have ke:∀x y,f x=some y↔f9 x y:=by
  intro x y
  dsimp only[f]
  split_ifs with h
  ·constructor
   ·intro bY;cases bY;exact Classical.choose_spec h
   ·intro q5;congr 1;exact CI x _ y (Classical.choose_spec h) q5
  ·constructor
   ·intro bY;cases bY
   ·intro q5;exact absurd ⟨y,q5⟩ h
 have rx:∀x y,p y=some x↔f9 x y:=by
  intro x y
  dsimp only[p]
  split_ifs with h
  ·constructor
   ·intro bY;cases bY;exact Classical.choose_spec h
   ·intro q5;congr 1;exact eU _ x y (Classical.choose_spec h) q5
  ·constructor
   ·intro bY;cases bY
   ·intro q5;exact absurd ⟨x,q5⟩ h
 have b6:∀n x y,aB f n x=some y↔aB p n y=some x:=by
  intro n
  induction n with
  | zero=>
   intro x y
   simp[eq_comm]
  | succ n ih=>
   intro x y
   have h1:aB f (n+1) x=some y↔∃z,aB f n x=some z∧f z=some y:=by
    simp[Option.bind_eq_some_iff]
   have h2:aB p (n+1) y=some x↔∃z,p y=some z∧aB p n z=some x:=by
    have ry:n+1=1+n:=Nat.add_comm n 1
    rw[ry,a1 p 1 n y]
    simp[Option.bind_eq_some_iff]
   rw[h1,h2]
   constructor
   ·rintro⟨z,E1,CJ⟩
    exact⟨z,(rx z y).mpr ((ke z y).mp CJ),(ih x z).mp E1⟩
   ·rintro⟨z,E3,yi⟩
    exact⟨z,(ih x z).mpr yi,(ke z y).mpr ((rx z y).mp E3)⟩
 have nW:∀n f2 gw y,aB f n f2=some y→aB f n gw=some y→f2=gw:=by
  intro n f2 gw y dt c3
  rw[b6]at dt c3
  exact Option.some.inj (dt.symm.trans c3)
 have u0:∀n f2 gw y,aB p n f2=some y→aB p n gw=some y→f2=gw:=by
  intro n f2 gw y dt c3
  rw[←b6]at dt c3
  exact Option.some.inj (dt.symm.trans c3)
 let my (x y:A):Prop:=(∃n,aB f n x=some y)∨(∃n,aB p n x=some y)
 have tS:∀x,my x x:=fun x=>Or.inl ⟨0,rfl⟩
 have i9:∀{x y},my x y→my y x:=by
  intro x y h
  rcases h with⟨n,hn⟩ | ⟨n,hn⟩
  ·exact Or.inr ⟨n,(b6 n x y).mp hn⟩
  ·exact Or.inl ⟨n,(b6 n y x).mpr hn⟩
 have reach_trans:∀{x y z},my x y→my y z→my x z:=by
  intro x y z q5 E3
  rcases q5 with⟨m,hm⟩ | ⟨m,hm⟩<;>rcases E3 with⟨n,hn⟩ | ⟨n,hn⟩
  ·left;refine⟨m+n, ?_⟩;rw[a1,hm];exact hn
  ·by_cases oq:n≤ m
   ·left;refine⟨m-n, ?_⟩
    have iU:m-n+n=m:=Nat.sub_add_cancel oq
    rw[←iU,a1]at hm
    rw[Option.bind_eq_some_iff]at hm
    rcases hm with⟨w,Hc,Aq⟩
    have CJ:aB f n z=some y:=(b6 n z y).mpr hn
    have Ar:w=z:=nW n w z y Aq CJ
    rwa[←Ar]
   ·right;refine⟨n-m, ?_⟩
    have As:m≤n:=by omega
    have iU:m+(n-m)=n:=Nat.add_sub_cancel' As
    rw[←iU,a1]at hn
    rw[Option.bind_eq_some_iff]at hn
    rcases hn with⟨w,E4,Ar⟩
    have Cd:aB p m y=some x:=(b6 m x y).mp hm
    have sJ:w=x:=Option.some.inj (E4.symm.trans Cd)
    rwa[←sJ]
  ·by_cases oq:m≤n
   ·left;refine⟨n-m, ?_⟩
    have iU:m+(n-m)=n:=Nat.add_sub_cancel' oq
    rw[←iU,a1]at hn
    rw[Option.bind_eq_some_iff]at hn
    rcases hn with⟨w,E4,Ar⟩
    have Cd:aB f m y=some x:=(b6 m y x).mpr hm
    have sJ:w=x:=Option.some.inj (E4.symm.trans Cd)
    rwa[←sJ]
   ·right;refine⟨m-n, ?_⟩
    have As:n≤ m:=by omega
    have iU:m-n+n=m:=Nat.sub_add_cancel As
    rw[←iU,a1]at hm
    rw[Option.bind_eq_some_iff]at hm
    rcases hm with⟨w,Hc,Aq⟩
    have CJ:aB p n z=some y:=(b6 n y z).mp hn
    have Ar:w=z:=u0 n w z y Aq CJ
    rwa[←Ar]
  ·right;refine⟨m+n, ?_⟩;rw[a1,hm];exact hn
 let bR:Setoid A:=
  ⟨my,⟨tS,fun h=>i9 h,fun h1 h2=>reach_trans h1 h2⟩⟩
 let Q:=Quotient bR
 have:Countable Q:=Quotient.countable
 obtain⟨pk,vM⟩:=Countable.exists_injective_nat Q
 have m5:∀{cz:A} {L:ℕ},0<L→aB f L cz=some cz→
   ∀m:ℕ,aB p m cz=aB f ((L-m% L)% L) cz:=by
  intro cz L hL sH m
  have yj:m% L<L:=Nat.mod_lt m hL
  have h0:((L-m% L)% L+m)% L=0:=by
   by_cases hz:m% L=0
   ·rw[Nat.add_mod,hz,Nat.sub_zero,Nat.mod_self,Nat.zero_mod,Nat.zero_add,Nat.zero_mod]
   ·have ef:L-m% L<L:=by omega
    rw[Nat.mod_eq_of_lt ef,Nat.add_mod,Nat.mod_eq_of_lt ef,
     Nat.sub_add_cancel (le_of_lt yj),Nat.mod_self]
  have yk:aB f (((L-m% L)% L)+m) cz=some cz:=by
   rw[iu sH,h0];rfl
  rw[a1]at yk
  rw[Option.bind_eq_some_iff]at yk
  rcases yk with⟨y,Hd,He⟩
  rw[Hd]
  exact(b6 m y cz).mp He
 let jX (q:Q):Prop:=
  ∃x:A,Quotient.mk bR x=q∧∃k:ℕ,0<k∧aB f k x=some x
 let pl (q:Q):Prop:=
  ∃x:A,Quotient.mk bR x=q∧p x=none
 have jI:∀{q:Q} (hc:jX q) {x:A} (_:Quotient.mk bR x=q),
   ∃i:ℕ,i<Nat.find (Classical.choose_spec hc).2∧
    aB f i (Classical.choose hc)=some x:=by
  intro q hc x hx
  have e6:=Classical.choose_spec hc
  have dK:=Nat.find_spec e6.2
  have fX:my (Classical.choose hc) x:=Quotient.exact (e6.1.trans hx.symm)
  rcases fX with⟨m,hm⟩ | ⟨m,hm⟩
  ·refine⟨m% Nat.find e6.2,Nat.mod_lt m dK.1, ?_⟩
   rw[←iu dK.2 m];exact hm
  ·refine⟨(Nat.find e6.2-m% Nat.find e6.2)% Nat.find e6.2,
    Nat.mod_lt _ dK.1, ?_⟩
   rw[←m5 dK.1 dK.2 m];exact hm
 have jJ:∀{q:Q} (hs:pl q) {x:A} (_:Quotient.mk bR x=q),
   ∃n:ℕ,aB f n (Classical.choose hs)=some x:=by
  intro q hs x hx
  have e6:=Classical.choose_spec hs
  have fX:my (Classical.choose hs) x:=Quotient.exact (e6.1.trans hx.symm)
  rcases fX with⟨n,hn⟩ | ⟨n,hn⟩
  ·exact⟨n,hn⟩
  ·cases n with
   | zero=>exact⟨0,by simpa using hn⟩
   | succ n=>
    have ry:n+1=1+n:=Nat.add_comm n 1
    rw[ry,a1 p 1 n (Classical.choose hs)]at hn
    simp[e6.2]at hn
 have du:∀{q:Q} {x:A} (_:Quotient.mk bR x=q),
   (¬∃n:ℕ,aB f n (Quotient.out q)=some x)→
   ∃n:ℕ,aB p n (Quotient.out q)=some x:=by
  intro q x hx Hf
  exact(Quotient.exact ((Quotient.out_eq q).trans hx.symm)).resolve_left Hf
 let eQ (q:Q):{x:A//Quotient.mk bR x=q}→RegVal:=fun⟨x,hx⟩=>
  if hc:jX q then
   let cz:=Classical.choose hc
   have e6:Quotient.mk bR cz=q∧∃k,0<k∧aB f k cz=some cz:=
    Classical.choose_spec hc
   let L:=Nat.find e6.2
   have dK:0<L∧aB f L cz=some cz:=Nat.find_spec e6.2
   have zw:2≤L:=by
    by_contra ef
    have CK:L=1:=by omega
    have vN:aB f 1 cz=some cz:=CK▸dK.2
    exact q4 cz ((ke cz cz).mp vN)
   have hi:=Classical.choose_spec (jI hc hx)
   RegVal.cycle (pk q) (L-2) ⟨Classical.choose (jI hc hx),by omega⟩
  else if hs:pl q then
   RegVal.ray (pk q) (Classical.choose (jJ hs hx))
  else
   if hf:∃n:ℕ,aB f n (Quotient.out q)=some x then
    RegVal.line (pk q) ((Classical.choose hf:ℕ):ℤ)
   else
    RegVal.line (pk q) (-((Classical.choose (du hx hf):ℕ):ℤ))
 let oZ:RegVal→ℕ
  | .ray c _=>c
  | .line c _=>c
  | .cycle c _ _=>c
 have regCopy_mapComp:∀q x,oZ (eQ q x)=pk q:=by
  intro q ⟨x,hx⟩
  dsimp only[eQ]
  split_ifs<;>rfl
 have mapComp_inj:∀q,Function.Injective (eQ q):=by
  intro q ⟨f2,kF⟩ ⟨gw,kG⟩ bY
  apply Subtype.ext
  dsimp only[eQ]at bY
  split_ifs at bY with hc hs uz u1 u1
  ·have CL:=RegVal.cycle.inj bY
   have CM:Classical.choose (jI hc kF)=Classical.choose (jI hc kG):=
    congrArg Fin.val (eq_of_heq CL.2.2)
   have h1:=(Classical.choose_spec (jI hc kF)).2
   have h2:=(Classical.choose_spec (jI hc kG)).2
   rw[CM]at h1
   exact Option.some.inj (h1.symm.trans h2)
  ·have h1:=Classical.choose_spec (jJ hs kF)
   have h2:=Classical.choose_spec (jJ hs kG)
   have hn:Classical.choose (jJ hs kF)=Classical.choose (jJ hs kG):=
    (RegVal.ray.inj bY).2
   rw[hn]at h1
   exact Option.some.inj (h1.symm.trans h2)
  ·have hn:((Classical.choose uz:ℕ):ℤ)=((Classical.choose u1:ℕ):ℤ):=
    (RegVal.line.inj bY).2
   have Hg:Classical.choose uz=Classical.choose u1:=Int.ofNat.inj hn
   have h1:=Classical.choose_spec uz
   have h2:=Classical.choose_spec u1
   rw[Hg]at h1
   exact Option.some.inj (h1.symm.trans h2)
  ·have hz:((Classical.choose uz:ℕ):ℤ)=
     -((Classical.choose (du kG u1):ℕ):ℤ):=
    (RegVal.line.inj bY).2
   have E5:Classical.choose uz=0:=by omega
   have E9:Classical.choose (du kG u1)=0:=by omega
   have h1:=Classical.choose_spec uz
   have h2:=Classical.choose_spec (du kG u1)
   rw[E5]at h1;rw[E9]at h2
   simp only[iT,Option.some.injEq]at h1 h2
   exact h1.symm.trans h2
  ·have hz:-((Classical.choose (du kF uz):ℕ):ℤ)=
     ((Classical.choose u1:ℕ):ℤ):=(RegVal.line.inj bY).2
   have E5:Classical.choose (du kF uz)=0:=by omega
   have E9:Classical.choose u1=0:=by omega
   have h1:=Classical.choose_spec (du kF uz)
   have h2:=Classical.choose_spec u1
   rw[E5]at h1;rw[E9]at h2
   simp only[iT,Option.some.injEq]at h1 h2
   exact h1.symm.trans h2
  ·have hz:-((Classical.choose (du kF uz):ℕ):ℤ)=
     -((Classical.choose (du kG u1):ℕ):ℤ):=
    (RegVal.line.inj bY).2
   have hn:Classical.choose (du kF uz)=
     Classical.choose (du kG u1):=by omega
   have h1:=Classical.choose_spec (du kF uz)
   have h2:=Classical.choose_spec (du kG u1)
   rw[hn]at h1
   exact Option.some.inj (h1.symm.trans h2)
 let sK:A→RegVal:=fun x=>eQ (Quotient.mk bR x) ⟨x,rfl⟩
 have kH:∀{iI iV:Q} (hq:iI=iV) (x:A) (h1:Quotient.mk bR x=iI),
   eQ iI ⟨x,h1⟩=eQ iV ⟨x,h1.trans hq⟩:=by
  rintro _ _ rfl _ _;rfl
 have yl:Function.Injective sK:=by
  intro f2 gw bY
  have hq:Quotient.mk bR f2=Quotient.mk bR gw:=by
   have ou:oZ (eQ (Quotient.mk bR f2) ⟨f2,rfl⟩)=
     oZ (eQ (Quotient.mk bR gw) ⟨gw,rfl⟩):=congrArg oZ bY
   rw[regCopy_mapComp (Quotient.mk bR f2) ⟨f2,rfl⟩,
     regCopy_mapComp (Quotient.mk bR gw) ⟨gw,rfl⟩]at ou
   exact vM ou
  have kV:eQ (Quotient.mk bR f2) ⟨f2,rfl⟩=
    eQ (Quotient.mk bR f2) ⟨gw,hq.symm⟩:=
   bY.trans (kH hq.symm gw rfl)
  have CN:(⟨f2,rfl⟩:{x//Quotient.mk bR x=Quotient.mk bR f2})=
    ⟨gw,hq.symm⟩:=
   mapComp_inj (Quotient.mk bR f2) kV
  exact congrArg Subtype.val CN
 have fY:∀{q:Q},¬jX q→∀{cz:A},
   Quotient.mk bR cz=q→∀{m n:ℕ} {y:A},
   aB f m cz=some y→aB f n cz=some y→m=n:=by
  intro q At cz e6 m n y hm hn
  by_contra dj
  wlog ef:m<n generalizing m n
  ·exact this hn hm (Ne.symm dj) (by omega)
  have iU:m+(n-m)=n:=Nat.add_sub_cancel' (by omega)
  rw[←iU,a1,hm]at hn
  exact At ⟨y,(Quotient.sound (Or.inr ⟨m,(b6 m cz y).mp hm⟩)).trans e6,
   n-m,by omega,hn⟩
 have l8:∀{q:Q},¬jX q→∀{cz:A},
   Quotient.mk bR cz=q→∀{m n:ℕ} {y:A},
   aB p m cz=some y→aB p n cz=some y→m=n:=by
  intro q At cz e6 m n y hm hn
  by_contra dj
  wlog ef:m<n generalizing m n
  ·exact this hn hm (Ne.symm dj) (by omega)
  have iU:m+(n-m)=n:=Nat.add_sub_cancel' (by omega)
  rw[←iU,a1,hm]at hn
  exact At ⟨y,(Quotient.sound (Or.inl ⟨m,(b6 m y cz).mpr hm⟩)).trans e6,
   n-m,by omega,(b6 (n-m) y y).mpr hn⟩
 have pn:∀{q:Q},¬jX q→∀{cz:A},
   Quotient.mk bR cz=q→∀{m n:ℕ} {y:A},
   aB f m cz=some y→aB p n cz=some y→m=0∧n=0:=by
  intro q At cz e6 m n y hm hn
  by_contra dj
  have kU:0< m+n:=by omega
  have Hh:aB f n y=some cz:=(b6 n y cz).mpr hn
  have sH:aB f (m+n) cz=some cz:=by
   rw[a1,hm];exact Hh
  exact At ⟨cz,e6,m+n,kU,sH⟩
 have vO:∀x y,f9 x y→(sK x).succ=sK y:=by
  intro x y q5
  have uA:f x=some y:=(ke x y).mpr q5
  have hq:Quotient.mk bR x=Quotient.mk bR y:=
   Quotient.sound (Or.inl ⟨1,uA⟩)
  set q:=Quotient.mk bR x
  change(eQ q ⟨x,rfl⟩).succ=eQ (Quotient.mk bR y) ⟨y,rfl⟩
  rw[kH hq.symm y rfl]
  dsimp only[eQ]
  split_ifs with hc hs lj nX nX
  ·set cz:=Classical.choose hc
   have e6:=Classical.choose_spec hc
   set L:=Nat.find e6.2
   have dK:=Nat.find_spec e6.2
   have zw:2≤L:=by
    by_contra ef
    have CK:L=1:=by omega
    have vN:aB f 1 cz=some cz:=CK▸dK.2
    exact q4 cz ((ke cz cz).mp vN)
   have kW:=Classical.choose_spec (jI hc rfl)
   have Fa:=Classical.choose_spec (jI hc hq.symm)
   set br:=Classical.choose (jI hc rfl)
   set cn:=Classical.choose (jI hc hq.symm)
   have aN:aB f ((br+1)% L) cz=some y:=by
    rw[←iu dK.2 (br+1)]
    simp[kW.2,uA]
   have ym:(br+1)% L=cn:=by
    by_contra dj
    have vP:(br+1)% L<L:=Nat.mod_lt _ dK.1
    have qE:cn<L:=Fa.1
    have CP:∀k,0<k→aB f k cz=some cz→L≤k:=
     fun k hk Fb=>Nat.find_min' e6.2 ⟨hk,Fb⟩
    by_cases Hi:(br+1)% L<cn
    ·have kV:(br+1)% L+(cn-(br+1)% L)=cn:=Nat.add_sub_cancel' (by omega)
     have vQ:aB f (cn-(br+1)% L) cz=some cz:=by
      have Au:aB f ((br+1)% L+(cn-(br+1)% L)) cz=some y:=by
       rw[kV];exact Fa.2
      rw[Nat.add_comm,a1]at Au
      rw[Option.bind_eq_some_iff]at Au
      rcases Au with⟨w,tT,vR⟩
      have sJ:w=cz:=nW _ w cz y vR aN
      rw[sJ]at tT
      exact tT
     have:=CP (cn-(br+1)% L) (by omega) vQ
     omega
    ·have kV:cn+((br+1)% L-cn)=(br+1)% L:=Nat.add_sub_cancel' (by omega)
     have vQ:aB f ((br+1)% L-cn) cz=some cz:=by
      have Av:aB f (cn+((br+1)% L-cn)) cz=some y:=by
       rw[kV];exact aN
      rw[Nat.add_comm,a1]at Av
      rw[Option.bind_eq_some_iff]at Av
      rcases Av with⟨w,tT,vR⟩
      have sJ:w=cz:=nW _ w cz y vR Fa.2
      rw[sJ]at tT
      exact tT
     have:=CP ((br+1)% L-cn) (by omega) vQ
     omega
   simp only[RegVal.succ]
   congr 1
   apply Fin.ext
   dsimp only
   have Hj:L-2+2=L:=by omega
   rw[Hj,ym]
  ·have e6:=Classical.choose_spec hs
   have yo:=Classical.choose_spec (jJ hs rfl)
   have CQ:=Classical.choose_spec (jJ hs hq.symm)
   have aN:aB f (Classical.choose (jJ hs rfl)+1) (Classical.choose hs)=
     some y:=by
    simp[yo,uA]
   have bY:=fY hc e6.1 aN CQ
   simp[RegVal.succ,bY]
  ·set cz:=Quotient.out q
   have yo:=Classical.choose_spec lj
   have CQ:=Classical.choose_spec nX
   have aN:aB f (Classical.choose lj+1) cz=some y:=by
    simp[yo,uA]
   have bY:=fY hc (Quotient.out_eq q) aN CQ
   simp[RegVal.succ,←bY]
  ·set cz:=Quotient.out q
   have yo:=Classical.choose_spec lj
   exact absurd ⟨Classical.choose lj+1,by simp[yo,uA]⟩ nX
  ·set cz:=Quotient.out q
   have nY:=Classical.choose_spec (du rfl lj)
   have CR:=Classical.choose_spec nX
   cases hm:Classical.choose (du rfl lj)with
   | zero=>
    rw[hm]at nY
    simp only[iT,Option.some.injEq]at nY
    have aN:aB f 1 cz=some y:=by
     rw[lh];change f (Quotient.out (Quotient.mk bR x))=some y;rw[nY,uA]
    have yo:=fY hc (Quotient.out_eq q) aN CR
    simp[RegVal.succ,←yo]
   | succ m'=>
    rw[hm]at nY
    have Aw:aB p m' cz=some y:=by
     simp only[fJ,Option.bind_eq_some_iff]at nY
     rcases nY with⟨w,tT,vR⟩
     have Aq:w=y:=by
      have:=(ke x w).mpr ((rx x w).mp vR)
      exact Option.some.inj (this.symm.trans uA)
     rwa[←Aq]
    have h0:=pn hc (Quotient.out_eq q) CR Aw
    simp[RegVal.succ,h0.1,h0.2]
  ·set cz:=Quotient.out q
   have nY:=Classical.choose_spec (du rfl lj)
   have Fc:=Classical.choose_spec (du hq.symm nX)
   cases hm:Classical.choose (du rfl lj)with
   | zero=>
    rw[hm]at nY
    simp only[iT,Option.some.injEq]at nY
    exact absurd ⟨1,by
     rw[lh];change f (Quotient.out (Quotient.mk bR x))=some y;rw[nY,uA]⟩ nX
   | succ m'=>
    rw[hm]at nY
    have Aw:aB p m' cz=some y:=by
     simp only[fJ,Option.bind_eq_some_iff]at nY
     rcases nY with⟨w,tT,vR⟩
     have Aq:w=y:=by
      have:=(ke x w).mpr ((rx x w).mp vR)
      exact Option.some.inj (this.symm.trans uA)
     rwa[←Aq]
    have bY:=l8 hc (Quotient.out_eq q) Aw Fc
    simp only[RegVal.succ,RegVal.line.injEq,true_and]
    omega
 have vS:∀x,aY x→(sK x).dP=none:=by
  intro x yi
  have Hk:p x=none:=by
   dsimp only[p]
   split_ifs with h
   ·rcases h with⟨w,sJ⟩
    exact absurd sJ (sI w x yi)
   ·rfl
  set q:=Quotient.mk bR x
  change(eQ q ⟨x,rfl⟩).dP=none
  dsimp only[eQ]
  have At:¬jX q:=by
   rintro⟨cz,e6,k,hk,sH⟩
   have fX:my cz x:=Quotient.exact e6
   have o0:∃i,aB f i cz=some x:=by
    rcases fX with⟨m,hm⟩ | ⟨m,hm⟩
    ·exact⟨m,hm⟩
    ·exact⟨(k-m% k)% k,by rw[←m5 hk sH m];exact hm⟩
   rcases o0 with⟨i,hi⟩
   have vT:∃w,f w=some x:=by
    have aN:aB f (i+k) cz=some x:=by
     rw[Nat.add_comm,a1,sH];exact hi
    obtain⟨j,hj⟩:∃j,i+k=j+1:=⟨i+k-1,by omega⟩
    rw[hj]at aN
    simp only[fJ,Option.bind_eq_some_iff]at aN
    rcases aN with⟨w,_,sJ⟩
    exact⟨w,sJ⟩
   rcases vT with⟨w,sJ⟩
   exact sI w x yi ((ke w x).mp sJ)
  have hs:pl q:=⟨x,rfl,Hk⟩
  simp only[At,hs,↓reduceDIte]
  have hn:=Classical.choose_spec (jJ hs rfl)
  cases Gs:Classical.choose (jJ hs rfl)with
  | zero=>rfl
  | succ n'=>
   rw[Gs]at hn
   simp only[fJ,Option.bind_eq_some_iff]at hn
   rcases hn with⟨w,_,sJ⟩
   exact absurd ((ke w x).mp sJ) (sI w x yi)
 exact⟨⟨sK,yl⟩,vO,vS⟩
end mJ
section oN
inductive cS (M:ai):ei M→Type where
 | term (iR:ℕ) (c:ei M):cS M c
 | sL (iR:ℕ) (r:ld M) (i:Fin (r.cb+2)):cS M (r.dd i)
 | o1 (iR:ℕ) (r:ca M) (i:ℕ):cS M (r.dd i)
 | dP {c':ei M} (target:cS M c') (j:Fin M.ak.length)
   (c:ei M) (eJ:(M.ak[j.1]).ab c c') (iR:ℕ):cS M c
abbrev ax (M:ai):Type:=Σ c:ei M,cS M c
def cS.depth{M:ai}:∀{c:ei M},cS M c→ℕ
 | _, .term _ _=>0
 | _, .sL _ _ _=>0
 | _, .o1 _ _ _=>0
 | _, .dP target _ _ _ _=>target.depth+1
lemma l9 (M : ai) (yp : Countable (ca M)) :
  Countable (ax M):=by
 have Ax:∀d:ℕ,Countable {x:ax M//x.2.depth=d}:=by
  intro d
  induction d with
  | zero=>
   let φ:{x:ax M//x.2.depth=0}→
          (ℕ×ei M)⊕(ℕ×Σ r:ld M,Fin (r.cb+2))⊕(ℕ×ca M×ℕ):=
    fun ⟨⟨c, t⟩, ht⟩ =>
          match t,ht with
          | .term iR c,_=>Sum.inl (iR,c)
          | .sL iR r i,_=>Sum.inr (Sum.inl (iR,⟨r,i⟩))
          | .o1 iR r i,_=>Sum.inr (Sum.inr (iR,r,i))
          | .dP _ _ _ _ _,ht=>absurd ht (by simp[cS.depth])
   have eU:Function.Injective φ:=by
    rintro⟨⟨c₁,aE⟩,vU⟩ ⟨⟨c₂,a2⟩,vV⟩ h
    cases aE<;>cases a2<;>simp[cS.depth]at vU vV
    ·simp[φ]at h;rcases h with⟨rfl,rfl⟩;rfl
    ·simp[φ]at h
    ·simp[φ]at h
    ·simp[φ]at h
    ·simp[φ]at h;rcases h with⟨rfl,rfl,hi⟩;cases eq_of_heq hi;rfl
    ·simp[φ]at h
    ·simp[φ]at h
    ·simp[φ]at h
    ·simp[φ]at h;rcases h with⟨rfl,rfl,rfl⟩;rfl
   exact Function.Injective.countable eU
  | succ d ih=>
   have:Countable {x:ax M//x.2.depth=d}:=ih
   let φ:{x:ax M//x.2.depth=d+1}→
          {x:ax M//x.2.depth=d}×Fin M.ak.length×ei M×ℕ:=
    fun ⟨⟨c, t⟩, ht⟩ =>
          match t,ht with
          | .term _ _,ht=>absurd ht (by simp[cS.depth])
          | .sL _ _ _,ht=>absurd ht (by simp[cS.depth])
          | .o1 _ _ _,ht=>absurd ht (by simp[cS.depth])
          | .dP (c':=c') target j c _ iR,ht=>
           (⟨⟨c',target⟩,by simpa[cS.depth]using ht⟩,j,c,iR)
   have eU:Function.Injective φ:=by
    rintro⟨⟨c₁,aE⟩,vU⟩ ⟨⟨c₂,a2⟩,vV⟩ h
    cases aE<;>cases a2<;>simp[cS.depth]at vU vV
    simp only[φ,Prod.mk.injEq,Subtype.mk.injEq,Sigma.mk.inj_iff]at h
    rcases h with⟨⟨rfl,CS⟩,rfl,rfl,rfl⟩
    cases eq_of_heq CS
    rfl
   exact Function.Injective.countable eU
 have:∀d:ℕ,Countable {x:ax M//x.2.depth=d}:=Ax
 let ψ:ax M→Σ d:ℕ,{x:ax M//x.2.depth=d}:=
  fun x=>⟨x.2.depth,⟨x,rfl⟩⟩
 have eU:Function.Injective ψ:=by
  intro x y h
  let yq:(Σ d:ℕ,{z:ax M//z.2.depth=d})→ax M:=fun p=>p.2.1
  exact congrArg yq h
 exact Function.Injective.countable eU
def ax.eR{M:ai}:
  ax M→Option (Fin M.ak.length×ax M)
 | ⟨_, .term _ _⟩=>none
 | ⟨_, .sL iR r i⟩=>
  some (r.dc i,⟨r.dd ⟨(i.1+1)% (r.cb+2),Nat.mod_lt _ (by omega)⟩,
     .sL iR r ⟨(i.1+1)% (r.cb+2),Nat.mod_lt _ (by omega)⟩⟩)
 | ⟨_, .o1 iR r i⟩=>some (r.dc i,⟨r.dd (i+1), .o1 iR r (i+1)⟩)
 | ⟨_, .dP (c':=c') target j _ _ _⟩=>some (j,⟨c',target⟩)
lemma ax.ic{M:ai}{t u:ax M}
  {j:Fin M.ak.length}(h:t.eR=some (j,u)):
  (M.ak[j.1]).ab t.1 u.1:=by
 rcases t with⟨c,t⟩
 cases t with
 | term _ _=>simp[eR]at h
 | sL iR r i=>
  simp only[eR,Option.some.injEq,Prod.mk.injEq]at h
  rcases h with⟨rfl,rfl⟩
  exact r.valid i
 | o1 iR r i=>
  simp only[eR,Option.some.injEq,Prod.mk.injEq]at h
  rcases h with⟨rfl,rfl⟩
  exact r.valid i
 | dP target j' c' eJ iR=>
  simp only[eR,Option.some.injEq,Prod.mk.injEq]at h
  rcases h with⟨rfl,rfl⟩
  exact eJ
lemma ax.po{M:ai}{t u:ax M}
  {j:Fin M.ak.length}(h:t.eR=some (j,u)):t≠u:=by
 intro bY;subst bY
 rcases t with⟨c,t⟩
 cases t with
 | term _ _=>simp[eR]at h
 | sL iR r i=>
  simp only[eR,Option.some.injEq,Prod.mk.injEq]at h
  let proj:ax M→ℕ
   | ⟨_, .sL _ _ k⟩=>k.1
   | _=>0
  have dB:(i.1+1)% (r.cb+2)=i.1:=congrArg proj h.2
  have ef:=i.2
  by_cases fR:i.1+1<r.cb+2
  ·rw[Nat.mod_eq_of_lt fR]at dB;omega
  ·have:i.1+1=r.cb+2:=by omega
   rw[this,Nat.mod_self]at dB;omega
 | o1 iR r i=>
  simp only[eR,Option.some.injEq,Prod.mk.injEq]at h
  let proj:ax M→ℕ
   | ⟨_, .o1 _ _ k⟩=>k
   | _=>0
  have:=congrArg proj h.2
  dsimp[proj]at this
  omega
 | dP target j' c' eJ iR=>
  simp only[eR,Option.some.injEq,Prod.mk.injEq]at h
  have hd:=congrArg (fun x:ax M=>x.2.depth) h.2
  simp[cS.depth]at hd
inductive UV (M:ai) where
 | time (t:ax M)
 | reg (r:Fin M.ah) (v:RegVal)
 | spare (n:ℕ)
lemma rz(M:ai)(yp:Countable (ca M)):
  Countable (UV M):=by
 have:Countable (ax M):=l9 M yp
 let φ:UV M→ax M⊕(Fin M.ah×RegVal)⊕ℕ
  | .time t=>Sum.inl t
  | .reg r v=>Sum.inr (Sum.inl (r,v))
  | .spare n=>Sum.inr (Sum.inr n)
 have eU:Function.Injective φ:=by
  intro x y h
  cases x<;>cases y<;>simp[φ]at h
  ·rw[h]
  ·rcases h with⟨rfl,rfl⟩;rfl
  ·rw[h]
 exact Function.Injective.countable eU
def e8(M:ai)(j:Fin M.ak.length)(t u:ax M):
  Fin (an M j)→UV M:=fun k=>
 if h0:k.1=0 then UV.time t
 else if h1:k.1=1 then UV.time u
 else if ef:k.1<M.ah+2 then
  UV.reg ⟨k.1-2,by omega⟩ (t.1.2 ⟨k.1-2,by omega⟩)
 else
  match(M.ak[j.1]).op.c7 with
  | some r=>UV.reg r (u.1.2 r)
  | none=>UV.spare 0
lemma gx(M:ai)(j:Fin M.ak.length)(t u:ax M):
  e8 M j t u (bq M j)=UV.time t:=by
 simp[e8,bq]
lemma lk(M:ai)(j:Fin M.ak.length)(t u:ax M):
  e8 M j t u (cm M j)=UV.time u:=by
 simp[e8,cm]
lemma fl(M:ai)(j:Fin M.ak.length)(t u:ax M)
  (r:Fin M.ah):
  e8 M j t u (bV M j r)=UV.reg r (t.1.2 r):=by
 unfold e8 bV
 have h1:2+r.1≠1:=by omega
 have h2:2+r.1<M.ah+2:=by omega
 simp[h1,h2]
lemma ie(M:ai)(j:Fin M.ak.length)(t u:ax M)
  (eJ:(M.ak[j.1]).ab t.1 u.1)(r:Fin M.ah):
  e8 M j t u (bI M j r)=UV.reg r (u.1.2 r):=by
 unfold bI
 split_ifs with fK
 ·unfold e8
  have h1:M.ah+2≠1:=by omega
  simp[h1,fK]
 ·rw[fl]
  congr 1
  have aN:=eJ.2.2
  cases fp:(M.ak[j.1]).op with
  | d2 r'=>
   simp[aA.c7,fp]at fK
   simp[aA.ab,fp]at aN
   rw[aN,Function.update_of_ne (Ne.symm fK)]
  | gg r'=>
   simp[aA.c7,fp]at fK
   simp[aA.ab,fp]at aN
   exact(aN.2 r (Ne.symm fK)).symm
  | aY r'=>
   simp[aA.ab,fp]at aN
   rw[aN.2]
  | d0=>
   simp[aA.ab,fp]at aN
   rw[aN]
lemma jY{M:ai}{j:Fin M.ak.length}{t u:ax M}
  (dj:t≠u)(eJ:(M.ak[j.1]).ab t.1 u.1):
  Function.Injective (e8 M j t u):=by
 intro ir g5 bY
 apply Fin.ext
 unfold e8 at bY
 by_cases xY:ir.1=0<;>by_cases xZ:g5.1=0
 ·omega
 ·by_cases qC:g5.1=1
  ·simp[xY,qC]at bY;exact absurd bY dj
  ·by_cases qF:g5.1<M.ah+2
   ·simp[xY,xZ,qC,qF]at bY
   ·simp[xY,xZ,qC,qF]at bY
    cases fK:(M.ak[j.1]).op.c7<;>simp[fK]at bY
 ·by_cases vW:ir.1=1
  ·simp[vW,xZ]at bY;exact absurd bY.symm dj
  ·by_cases qG:ir.1<M.ah+2
   ·simp[xY,vW,qG,xZ]at bY
   ·simp[xY,vW,qG,xZ]at bY
    cases fK:(M.ak[j.1]).op.c7<;>simp[fK]at bY
 ·by_cases vW:ir.1=1<;>by_cases qC:g5.1=1
  ·omega
  ·by_cases qF:g5.1<M.ah+2
   ·simp[vW,xZ,qC,qF]at bY
   ·simp[vW,xZ,qC,qF]at bY
    cases fK:(M.ak[j.1]).op.c7<;>simp[fK]at bY
  ·by_cases qG:ir.1<M.ah+2
   ·simp[xY,vW,qG,qC]at bY
   ·simp[xY,vW,qG,qC]at bY
    cases fK:(M.ak[j.1]).op.c7<;>simp[fK]at bY
  ·by_cases qG:ir.1<M.ah+2<;>by_cases qF:g5.1<M.ah+2
   ·simp[xY,vW,qG,xZ,qC,qF]at bY
    omega
   ·simp[xY,vW,qG,xZ,qC,qF]at bY
    have js:(M.ak[j.1]).op.cO=true:=el qF
    cases fp:(M.ak[j.1]).op with
    | d2 r=>
     simp[aA.c7,fp]at bY
     rcases bY with⟨hr,dA⟩
     have aN:=eJ.2.2
     simp[aA.ab,fp]at aN
     rw[hr,aN,Function.update_self]at dA
     exact absurd dA.symm (RegVal.kc _)
    | gg r=>
     simp[aA.c7,fp]at bY
     rcases bY with⟨hr,dA⟩
     have aN:=eJ.2.2
     simp[aA.ab,fp]at aN
     rw[hr]at dA
     exact absurd dA.symm (RegVal.m1 aN.1)
    | aY r=>simp[aA.cO,fp]at js
    | d0=>simp[aA.cO,fp]at js
   ·simp[xY,vW,qG,xZ,qC,qF]at bY
    have js:(M.ak[j.1]).op.cO=true:=el qG
    cases fp:(M.ak[j.1]).op with
    | d2 r=>
     simp[aA.c7,fp]at bY
     rcases bY with⟨hr,dA⟩
     have aN:=eJ.2.2
     simp[aA.ab,fp]at aN
     rw[←hr,aN,Function.update_self]at dA
     exact absurd dA (RegVal.kc _)
    | gg r=>
     simp[aA.c7,fp]at bY
     rcases bY with⟨hr,dA⟩
     have aN:=eJ.2.2
     simp[aA.ab,fp]at aN
     rw[←hr]at dA
     exact absurd dA (RegVal.m1 aN.1)
    | aY r=>simp[aA.cO,fp]at js
    | d0=>simp[aA.cO,fp]at js
   ·have Hl:=ir.2
    have Gt:=g5.2
    have oq:=sF M j
    omega
def dv(M:ai):a7 M (UV M) where
 dr j en:=
  ∃t u:ax M,t.eR=some (j,u)∧en=e8 M j t u
 inj:=by
  rintro j en ⟨t,u,m6,rfl⟩
  exact jY (ax.po m6) (ax.ic m6)
lemma eB(M:ai):
  ea M (dv M):=by
 have m7:∀j t u k,t.eR=some (j,u)→
   match e8 M j t u k with
   | .time _=>cy M j k=none
   | .reg r _=>cy M j k=some r
   | .spare _=>False:=by
  intro j t u k m6
  unfold e8 cy
  by_cases h0:k.1=0
  ·simp[h0]
  ·by_cases h1:k.1=1
   ·simp[h1]
   ·by_cases ef:k.1<M.ah+2
    ·have yr:¬(k.1<2):=by omega
     simp[h0,h1,ef,yr]
    ·have yr:¬(k.1<2):=by omega
     have js:(M.ak[j.1]).op.cO=true:=el ef
     cases fp:(M.ak[j.1]).op<;>simp[aA.cO,aA.c7,fp]at js⊢
     ·simp[h0,h1,ef];omega
     ·simp[h0,h1,ef];omega
 have sM:∀j t u (b:Bool),t.eR=some (j,u)→
   ∃w:ax M,
    e8 M j t u (iS M j b)=UV.time w∧
    gp M j b=w.1.1∧
    ∀r:Fin M.ah,e8 M j t u (cR M j b r)=UV.reg r (w.1.2 r):=by
  intro j t u b m6
  have eJ:=ax.ic m6
  cases b with
  | false=>
   exact⟨t,gx M j t u,eJ.1.symm,fun r=>fl M j t u r⟩
  | true=>
   exact⟨u,lk M j t u,eJ.2.1.symm,
    fun r=>ie M j t u eJ r⟩
 refine⟨?_, ?_, ?_, ?_⟩
 ·
  rintro aK aR eb ec ir g5 ⟨aE,ys,sN,rfl⟩ ⟨a2,vX,pq,rfl⟩ bY
  have q6:=m7 aK aE ys ir sN
  have pr:=m7 aR a2 vX g5 pq
  rw[bY]at q6
  cases dA:e8 M aR a2 vX g5<;>simp[dA]at q6 pr
  ·exact q6.trans pr.symm
  ·exact q6.trans pr.symm
 ·
  rintro aK aR eb ec fe fA ⟨aE,ys,sN,rfl⟩ ⟨a2,vX,pq,rfl⟩ bY
  rcases sM aK aE ys fe sN with⟨qH,vY,CT,jw⟩
  rcases sM aR a2 vX fA pq with⟨qI,uB,vZ,jV⟩
  rw[vY,uB]at bY
  have hw:qH=qI:=UV.time.inj bY
  subst hw
  exact⟨CT.trans vZ.symm,fun r=>(jw r).trans (jV r).symm⟩
 ·
  rintro aK aR eb ec ⟨aE,ys,sN,rfl⟩ ⟨a2,vX,pq,rfl⟩ bY
  rw[gx,gx]at bY
  have ht:aE=a2:=UV.time.inj bY
  subst ht
  rw[sN]at pq
  simp only[Option.some.injEq,Prod.mk.injEq]at pq
  rcases pq with⟨rfl,rfl⟩
  exact⟨rfl,fun _=>rfl⟩
 ·
  intro r
  have ja:∀x y,(dv M).eP r x y→
    ∃v:RegVal,x=UV.reg r v∧y=UV.reg r v.succ:=by
   rintro x y ⟨j,en,a,b,⟨t,u,m6,rfl⟩,dB,rfl,rfl⟩
   have eJ:=ax.ic m6
   unfold d4 at dB
   cases fp:(M.ak[j.1]).op<;>simp[fp]at dB
   ·rcases dB with⟨sC,rfl,rfl⟩
    refine⟨t.1.2 r,fl M j t u r, ?_⟩
    rw[ie M j t u eJ r]
    have aN:=eJ.2.2
    simp[aA.ab,fp,sC]at aN
    rw[aN,Function.update_self]
   ·rcases dB with⟨sC,rfl,rfl⟩
    refine⟨u.1.2 r,ie M j t u eJ r, ?_⟩
    rw[fl M j t u r]
    have aN:=eJ.2.2
    simp[aA.ab,fp,sC]at aN
    rw[RegVal.kd aN.1]
  have tU:∀y,(dv M).ju r y→
    ∃v:RegVal,y=UV.reg r v∧v.dP=none:=by
   rintro y ⟨j,en,a,⟨t,u,m6,rfl⟩,dB,rfl⟩
   have eJ:=ax.ic m6
   unfold g4 at dB
   cases fp:(M.ak[j.1]).op<;>simp[fp]at dB
   rcases dB with⟨sC,rfl⟩
   refine⟨t.1.2 r,fl M j t u r, ?_⟩
   have aN:=eJ.2.2
   simp[aA.ab,fp,sC]at aN
   exact aN.1
  refine⟨?_, ?_, ?_⟩
  ·intro x l6 l7 dt c3
   rcases ja x l6 dt with⟨nZ,kF,rfl⟩
   rcases ja x l7 c3 with⟨m8,kG,rfl⟩
   have hv:nZ=m8:=(UV.reg.inj (kF.symm.trans kG)).2
   rw[hv]
  ·intro f2 gw y dt c3
   rcases ja f2 y dt with⟨nZ,rfl,v7⟩
   rcases ja gw y c3 with⟨m8,rfl,v8⟩
   have hv:nZ.succ=m8.succ:=(UV.reg.inj (v7.symm.trans v8)).2
   rw[RegVal.pe hv]
  ·intro x y hz hs
   rcases tU y hz with⟨nZ,v7,q7⟩
   rcases ja x y hs with⟨m8,_,v8⟩
   have hv:nZ=m8.succ:=(UV.reg.inj (v7.symm.trans v8)).2
   rw[hv,RegVal.lY]at q7
   cases q7
lemma iw (M : ai)
  (yp:Countable (ca M)):
  ∃(Gu:Type) (_:Countable Gu) (U:a7 M Gu),
   ea M U∧
   ∀ (V : Type) [Countable V] (S : a7 M V),
      ea M S→Nonempty (eo M S U):=by
 classical
 refine⟨UV M,rz M yp,dv M,
  eB M, ?_⟩
 intro V _ S rv
 rcases rv with⟨m7,yt,yu,v9⟩
 let ll (r:Fin M.ah) (v:V):Prop:=
  ∃j en k,S.dr j en∧cy M j k=some r∧en k=v
 let ps (r:Fin M.ah):={v:V//ll r v}
 have yv:∀r:Fin M.ah,
   ∃φ:ps r↪RegVal,
    (∀x y:ps r,S.eP r x.1 y.1→(φ x).succ=φ y)∧
    (∀x:ps r,S.ju r x.1→(φ x).dP=none):=by
  intro r
  exact jW
   (fun x y:ps r=>S.eP r x.1 y.1)
   (fun x:ps r=>S.ju r x.1)
   (fun x h=>S.tR h rfl)
   (fun x l6 l7 dt c3=>Subtype.ext ((v9 r).1 x.1 l6.1 l7.1 dt c3))
   (fun f2 gw y dt c3=>Subtype.ext ((v9 r).2.1 f2.1 gw.1 y.1 dt c3))
   (fun x y hz hs=>(v9 r).2.2 x.1 y.1 hz hs)
 choose jb m9 rB using yv
 let pv (v:V):Prop:=
  ∃j en b,S.dr j en∧en (iS M j b)=v
 let bu:={v:V//pv v}
 have rC:∀v r,pv v→¬ll r v:=by
  rintro v r ⟨aK,eb,fe,jw,sO⟩ ⟨aR,ec,g5,jV,pr,sP⟩
  have:=m7 aK aR eb ec (iS M aK fe) g5 jw jV (sO.trans sP.symm)
  rw[m3,pr]at this
  cases this
 have wa:∀v dI ey,ll dI v→ll ey v→dI=ey:=by
  rintro v dI ey ⟨aK,eb,ir,jw,q6,sO⟩ ⟨aR,ec,g5,jV,pr,sP⟩
  have:=m7 aK aR eb ec ir g5 jw jV (sO.trans sP.symm)
  rw[q6,pr]at this
  exact Option.some.inj this
 let bO (t : bu) : ei M :=
  let j:=Classical.choose t.2
  let en:=Classical.choose (Classical.choose_spec t.2)
  let b:=Classical.choose (Classical.choose_spec (Classical.choose_spec t.2))
  (gp M j b,fun r=>
    jb r ⟨en (cR M j b r),
     ⟨j, en, cR M j b r,
         (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec t.2))).1,
         iq M j b r,rfl⟩⟩)
 have kg:∀(t:bu) (j:Fin M.ak.length) (en:Fin (an M j)→V)
   (b:Bool) (fB:S.dr j en) (ht:en (iS M j b)=t.1),
   (bO t).1=gp M j b∧
   ∀r:Fin M.ah,(bO t).2 r=
    jb r ⟨en (cR M j b r),
          ⟨j,en,cR M j b r,fB,iq M j b r,rfl⟩⟩:=by
  intro t j en b fB ht
  let sQ:=Classical.choose t.2
  let tV:=Classical.choose (Classical.choose_spec t.2)
  let o9:=Classical.choose (Classical.choose_spec (Classical.choose_spec t.2))
  have jR:=Classical.choose_spec (Classical.choose_spec (Classical.choose_spec t.2))
  have h2:=yt sQ j tV en o9 b jR.1 fB (jR.2.trans ht.symm)
  refine⟨h2.1,fun r=> ?_⟩
  dsimp only[bO]
  congr 1
  exact Subtype.ext (h2.2 r)
 have qJ:∀(j:Fin M.ak.length) (en:Fin (an M j)→V)
   (fB:S.dr j en)
   (t u:bu)
   (ht:en (bq M j)=t.1) (hu:en (cm M j)=u.1),
   (M.ak[j.1]).ab (bO t) (bO u):=by
  intro j en fB t u ht hu
  have zx:=kg t j en false fB ht
  have Ce:=kg u j en true fB hu
  refine⟨by simpa[gp]using zx.1,by simpa[gp]using Ce.1, ?_⟩
  cases fp:(M.ak[j.1]).op with
  | d2 r=>
   simp only[aA.ab]
   funext r'
   rw[Ce.2 r']
   by_cases sC:r'=r
   ·subst sC
    rw[Function.update_self,zx.2 r']
    have hs:S.eP r' (en (bV M j r')) (en (bI M j r')):=
          ⟨j,en,bV M j r',bI M j r',fB,
            by simp[d4,fp],rfl,rfl⟩
    exact(m9 r' _ _ hs).symm
   ·rw[Function.update_of_ne sC,zx.2 r']
    congr 1
    apply Subtype.ext
    simp[cR,bI,aA.c7,fp,Ne.symm sC]
  | gg r=>
   simp only[aA.ab]
   refine⟨?_,fun r' sC=> ?_⟩
   ·rw[zx.2 r,Ce.2 r]
    have hs:S.eP r (en (bI M j r)) (en (bV M j r)):=
          ⟨j,en,bI M j r,bV M j r,fB,
            by simp[d4,fp],rfl,rfl⟩
    have i8:=m9 r
          ⟨en (bI M j r),⟨j,en,bI M j r,fB,fW M j r,rfl⟩⟩
          ⟨en (bV M j r),⟨j,en,bV M j r,fB,eO M j r,rfl⟩⟩
          hs
    simpa[cR]using congrArg RegVal.dP i8.symm |>.trans (RegVal.lY _)
   ·rw[Ce.2 r',zx.2 r']
    congr 1
    apply Subtype.ext
    simp[cR,bI,aA.c7,fp,Ne.symm sC]
  | aY r=>
   simp only[aA.ab]
   refine⟨?_, ?_⟩
   ·rw[zx.2 r]
    have hz:S.ju r (en (bV M j r)):=
          ⟨j,en,bV M j r,fB,by simp[g4,fp],rfl⟩
    exact rB r _ hz
   ·funext r'
    rw[Ce.2 r',zx.2 r']
    congr 1
    apply Subtype.ext
    simp[cR,bI,aA.c7,fp]
  | d0=>
   simp only[aA.ab]
   funext r'
   rw[Ce.2 r',zx.2 r']
   congr 1
   apply Subtype.ext
   simp[cR,bI,aA.c7,fp]
 let wb (t:bu):Prop:=
  ∃(j:Fin M.ak.length) (en:Fin (an M j)→V),
   S.dr j en∧en (bq M j)=t.1
 let fS (t:bu):Option (Fin M.ak.length×bu):=
  if h:wb t then
   let j:=Classical.choose h
   let en:=Classical.choose (Classical.choose_spec h)
   let fB:=(Classical.choose_spec (Classical.choose_spec h)).1
   some (j,⟨en (cm M j),⟨j,en,true,fB,rfl⟩⟩)
  else
   none
 have rD:∀(j:Fin M.ak.length) (en:Fin (an M j)→V)
   (fB:S.dr j en) (t u:bu),
   en (bq M j)=t.1→en (cm M j)=u.1→
   fS t=some (j,u):=by
  intro j en fB t u ht hu
  have gT:wb t:=⟨j,en,fB,ht⟩
  dsimp only[fS]
  simp only[gT,↓reduceDIte]
  let sQ:=Classical.choose gT
  let tV:=Classical.choose (Classical.choose_spec gT)
  have jR:=Classical.choose_spec (Classical.choose_spec gT)
  rcases yu sQ j tV en jR.1 fB (jR.2.trans ht.symm)with⟨hj,vL⟩
  congr 1
  apply Prod.ext hj
  apply Subtype.ext
  have h1:=vL (cm M sQ)
  have jc:(cm M sQ).cast (congrArg (an M) hj)=cm M j:=by
   apply Fin.ext;rfl
  rw[jc,hu]at h1
  exact h1
 have nextT_valid:∀{t u:bu} {j:Fin M.ak.length},
   fS t=some (j,u)→(M.ak[j.1]).ab (bO t) (bO u):=by
  intro t u j dY
  dsimp only[fS]at dY
  split_ifs at dY with gT
  simp only[Option.some.injEq,Prod.mk.injEq]at dY
  rcases dY with⟨rfl,rfl⟩
  exact qJ _ _ (Classical.choose_spec (Classical.choose_spec gT)).1
   t _ (Classical.choose_spec (Classical.choose_spec gT)).2 rfl
 have wc:∀{t u:bu} {j:Fin M.ak.length},
   fS t=some (j,u)→t≠u:=by
  intro t u j dY bY
  subst bY
  dsimp only[fS]at dY
  split_ifs at dY with gT
  simp only[Option.some.injEq,Prod.mk.injEq]at dY
  rcases dY with⟨rfl,hu⟩
  have fT:=Classical.choose_spec (Classical.choose_spec gT)
  have dA:Classical.choose (Classical.choose_spec gT) (cm M (Classical.choose gT))=
    Classical.choose (Classical.choose_spec gT) (bq M (Classical.choose gT)):=
   (congrArg Subtype.val hu).trans fT.2.symm
  have dB:=S.inj _ _ fT.1 dA
  have Ex:=congrArg Fin.val dB
  simp[bq,cm]at Ex
 let dm (t:bu):Option bu:=(fS t).map Prod.snd
 let ff (s t:bu):Prop:=
  ∃m n:ℕ,∃w:bu,aB dm m s=some w∧aB dm n t=some w
 have qK:∀t,ff t t:=fun t=>⟨0,0,t,rfl,rfl⟩
 have sameComp_symm:∀{s t},ff s t→ff t s:=by
  rintro s t ⟨m,n,w,hm,hn⟩;exact⟨n,m,w,hn,hm⟩
 have sameComp_trans:∀{s t u},ff s t→ff t u→ff s u:=by
  rintro s t u ⟨rF,gh,qH,Gv,Fd⟩ ⟨ma,ix,qI,Fe,Gw⟩
  by_cases oq:gh≤ ma
  ·have iU:gh+(ma-gh)=ma:=Nat.add_sub_cancel' oq
   rw[←iU,a1,Fd]at Fe
   refine⟨rF+(ma-gh),ix,qI, ?_,Gw⟩
   rw[a1,Gv];exact Fe
  ·have iU:ma+(gh-ma)=gh:=Nat.add_sub_cancel' (by omega)
   rw[←iU,a1,Fe]at Fd
   refine⟨rF,ix+(gh-ma),qH,Gv, ?_⟩
   rw[a1,Gw];exact Fd
 let bX:Setoid bu:=
  ⟨ff,⟨qK,fun h=>sameComp_symm h,fun h1 h2=>sameComp_trans h1 h2⟩⟩
 let TQ:=Quotient bX
 have:Countable TQ:=Quotient.countable
 obtain⟨iM,tW⟩:=Countable.exists_injective_nat TQ
 obtain⟨wd,u2⟩:=Countable.exists_injective_nat bu
 let sR:ax M→ℕ
  | ⟨_, .term c _⟩=>c
  | ⟨_, .sL c _ _⟩=>c
  | ⟨_, .o1 c _ _⟩=>c
  | ⟨_, .dP _ _ _ _ _⟩=>0
 let yw (q:TQ):Prop:=
  ∃w:bu,Quotient.mk bX w=q∧dm w=none
 let yx (q:TQ):Prop:=
  ∃w:bu,Quotient.mk bX w=q∧∃k:ℕ,0<k∧aB dm k w=some w
 let d5:∀{a b:bu} (h:a=b) (u:cS M (bO a)),
   (⟨bO b,h▸u⟩:ax M)=⟨bO a,u⟩:=by
  rintro a _ rfl _;rfl
 let ln:∀{a b:bu} (h:a=b) (u:cS M (bO a)),
   (h▸u:cS M (bO b)).depth=u.depth:=by
  rintro a _ rfl _;rfl
 have u3:∀q:TQ,
   ∃(dC:bu→Prop)
    (cE:∀t:bu,dC t→cS M (bO t)),
    (∀t,dC t→Quotient.mk bX t=q)∧
    (∀t,Quotient.mk bX t=q→∃d w,aB dm d t=some w∧dC w)∧
    (∀t (ht:dC t),(cE t ht).depth=0)∧
    (∀t (ht:dC t),sR ⟨bO t,cE t ht⟩=iM q)∧
    (∀aE (h1:dC aE) a2 (h2:dC a2),
          (⟨bO aE,cE aE h1⟩:ax M)=⟨bO a2,cE a2 h2⟩→aE=a2)∧
    (∀ t (ht : dC t) j u, fS t = some (j, u) →
          ∃hu:dC u,
           ax.eR ⟨bO t,cE t ht⟩=
          some (j,⟨bO u,cE u hu⟩)):=by
  intro q
  by_cases Ff:yw q
  ·let w := Classical.choose Ff
   have hw:Quotient.mk bX w=q∧dm w=none:=Classical.choose_spec Ff
   refine⟨fun t=>t=w,fun t ht=>ht▸cS.term (iM q) (bO w),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
   ·rintro t rfl;exact hw.1
   ·intro t ht
    have yy:ff t w:=Quotient.exact (ht.trans hw.1.symm)
    rcases yy with⟨m,n,z,hm,hn⟩
    have Hm:z=w:=by
          cases n with
          | zero=>exact(Option.some.inj hn).symm
          | succ n'=>
           have ry:n'+1=1+n':=Nat.add_comm n' 1
           rw[ry,a1 dm 1 n' w]at hn
           simp[hw.2]at hn
    subst Hm
    exact⟨m,w,hm,rfl⟩
   ·rintro t rfl;rfl
   ·rintro t rfl;rfl
   ·rintro aE rfl a2 rfl _;rfl
   ·rintro t rfl j u dY
    have:dm w=some u:=by simp[dm,dY]
    rw[hw.2]at this;cases this
  ·by_cases Fh:yx q
   ·let gU := Classical.choose Fh
    have ov:Quotient.mk bX gU=q∧∃k,0<k∧aB dm k gU=some gU:=
          Classical.choose_spec Fh
    let L:=Nat.find ov.2
    have dK:0<L∧aB dm L gU=some gU:=Nat.find_spec ov.2
    have CV:∀k,0<k→aB dm k gU=some gU→L≤k:=
          fun k hk Fb=>Nat.find_min' ov.2 ⟨hk,Fb⟩
    have zw:2≤L:=by
          by_contra ef
          have CK:L=1:=by omega
          rw[CK]at dK
          have hs:dm gU=some gU:=dK.2
          dsimp only[dm]at hs
          cases hn:fS gU with
          | none=>simp[hn]at hs
          | some p=>
           simp only[hn,Option.map_some,Option.some.injEq]at hs
           rw[←hs]at hn
           exact wc hn rfl
    have gy:∀n:ℕ,∃z,aB dm n gU=some z:=by
          intro n
          have pj:aB dm (L*(n+1)) gU=some gU:=by
           have:∀q:ℕ,aB dm (L*q) gU=some gU:=by
            intro q;induction q with
            | zero=>rfl
            | succ q ih=>rw[Nat.mul_succ,a1,ih,Option.bind_some,dK.2]
           exact this (n+1)
          have oq:n≤L*(n+1):=by nlinarith[dK.1]
          have iU:n+(L*(n+1)-n)=L*(n+1):=Nat.add_sub_cancel' oq
          rw[←iU,a1]at pj
          rw[Option.bind_eq_some_iff]at pj
          rcases pj with⟨z,hz,_⟩
          exact⟨z,hz⟩
    let fZ (i:Fin L):bu:=Classical.choose (gy i.1)
    have df:∀i:Fin L,aB dm i.1 gU=some (fZ i):=
          fun i=>Classical.choose_spec (gy i.1)
    have jd:∀i:Fin L,
           ∃j:Fin M.ak.length,
            fS (fZ i)=some (j,fZ ⟨(i.1+1)% L,Nat.mod_lt _ dK.1⟩):=by
          intro i
          have aN:aB dm (i.1+1) gU=
            some (fZ ⟨(i.1+1)% L,Nat.mod_lt _ dK.1⟩):=by
           rw[iu dK.2 (i.1+1)]
           exact df ⟨(i.1+1)% L,Nat.mod_lt _ dK.1⟩
          simp only[fJ,df i,Option.bind_some]at aN
          dsimp only[dm]at aN
          cases hn:fS (fZ i)with
          | none=>simp[hn]at aN
          | some p=>
           simp only[hn,Option.map_some,Option.some.injEq]at aN
           exact⟨p.1,by rw[←aN]⟩
    have hnode_inj:Function.Injective fZ:=by
          intro br cn bY
          by_contra dj
          wlog ef:br.1<cn.1 generalizing br cn
          ·exact this bY.symm (Ne.symm dj) (by omega)
          have h1:=df br
          have h2:=df cn
          rw[bY]at h1
          have CW:aB dm (L-cn.1) (fZ cn)=some gU:=by
           have iU:cn.1+(L-cn.1)=L:=Nat.add_sub_cancel' (le_of_lt cn.2)
           have Gx:=dK.2
           rw[←iU,a1,h2]at Gx
           exact Gx
          have tX:aB dm (br.1+(L-cn.1)) gU=some gU:=by
           rw[a1,h1];exact CW
          have qB:=CV (br.1+(L-cn.1)) (by omega) tX
          omega
    let jK:ℕ:=L-2
    have zy:jK+2=L:=by omega
    let eS:Fin (jK+2)≃Fin L:=finCongr zy
    let sS (i:Fin (jK+2)):Fin M.ak.length:=
          Classical.choose (jd (eS i))
    have iy:∀i:Fin (jK+2),
           fS (fZ (eS i))=
            some (sS i,fZ (eS ⟨(i.1+1)% (jK+2),Nat.mod_lt _ (by omega)⟩)):=by
          intro i
          have h:=Classical.choose_spec (jd (eS i))
          have dB:eS ⟨(i.1+1)% (jK+2),Nat.mod_lt _ (by omega)⟩=
            ⟨((eS i).1+1)% L,Nat.mod_lt _ dK.1⟩:=by
           apply Fin.ext
           simp[eS,zy]
          rw[dB]
          exact h
    let r:ld M:=
          { cb := jK
            dd:=fun i=>bO (fZ (eS i))
            dc:=sS
            valid:=fun i=>nextT_valid (iy i)}
    let dC (t:bu):Prop:=∃i:Fin (jK+2),fZ (eS i)=t
    let cE:∀t:bu,dC t→cS M (bO t):=fun t ht=>
          (Classical.choose_spec ht)▸cS.sL (iM q) r (Classical.choose ht)
    refine⟨dC,cE, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·rintro t ⟨i,rfl⟩
     have yy:ff gU (fZ (eS i)):=⟨(eS i).1,0,_,df _,rfl⟩
     exact(Quotient.sound yy).symm.trans ov.1
    ·intro t ht
     have yy:ff t gU:=Quotient.exact (ht.trans ov.1.symm)
     rcases yy with⟨m,n,z,hm,hn⟩
     have we:z=fZ ⟨n% L,Nat.mod_lt n dK.1⟩:=by
           rw[iu dK.2 n,df ⟨n% L,Nat.mod_lt n dK.1⟩]at hn
           exact(Option.some.inj hn).symm
     subst we
     refine⟨m,_,hm,eS.symm ⟨n% L,Nat.mod_lt n dK.1⟩,by simp⟩
    ·intro t ht
     exact ln (Classical.choose_spec ht) _
    ·intro t ht
     rw[show(⟨bO t,cE t ht⟩:ax M)=
           ⟨r.dd (Classical.choose ht),cS.sL (iM q) r (Classical.choose ht)⟩from
           d5 (Classical.choose_spec ht) _]
    ·intro aE h1 a2 h2 bY
     let br:=Classical.choose h1
     let cn:=Classical.choose h2
     have zz:fZ (eS br)=aE:=Classical.choose_spec h1
     have zA:fZ (eS cn)=a2:=Classical.choose_spec h2
     have CX:(⟨bO aE,cE aE h1⟩:ax M)=
           ⟨r.dd br,cS.sL (iM q) r br⟩:=d5 zz _
     have CY:(⟨bO a2,cE a2 h2⟩:ax M)=
           ⟨r.dd cn,cS.sL (iM q) r cn⟩:=d5 zA _
     have py:=CX.symm.trans (bY.trans CY)
     let rG:ax M→ℕ
           | ⟨_, .sL _ _ k⟩=>k.1
           | _=>0
     have CZ:br=cn:=Fin.ext (congrArg rG py)
     rw[←zz,←zA,CZ]
    ·intro t ht j u dY
     let i:=Classical.choose ht
     have hi:fZ (eS i)=t:=Classical.choose_spec ht
     let i':Fin (jK+2):=⟨(i.1+1)% (jK+2),Nat.mod_lt _ (by omega)⟩
     have fT:=iy i
     rw[hi,dY]at fT
     simp only[Option.some.injEq,Prod.mk.injEq]at fT
     rcases fT with⟨hj,pz⟩
     have gz:dC u:=⟨i',pz.symm⟩
     refine⟨gz, ?_⟩
     have Ay:Classical.choose gz=i':=by
           apply eS.injective
           apply hnode_inj
           exact(Classical.choose_spec gz).trans pz
     have Az:(⟨bO t,cE t ht⟩:ax M)=
           ⟨r.dd i,cS.sL (iM q) r i⟩:=d5 hi _
     have AA:(⟨bO u,cE u gz⟩:ax M)=
           ⟨r.dd i',cS.sL (iM q) r i'⟩:=
           (d5 (Classical.choose_spec gz) _).trans
             (congrArg (fun k=>(⟨r.dd k,cS.sL (iM q) r k⟩:ax M)) Ay)
     rw[Az,AA,hj]
     rfl
   ·let gU := Quotient.out q
    have ov:Quotient.mk bX gU=q:=Quotient.out_eq q
    have tY:∀t:bu,Quotient.mk bX t=q→
           ∃j u,fS t=some (j,u):=by
          intro t ht
          cases hn:fS t with
          | none=>
           exfalso
           exact Ff ⟨t,ht,by simp[dm,hn]⟩
          | some p=>exact⟨p.1,p.2,rfl⟩
    have gy:∀n:ℕ,∃z,aB dm n gU=some z∧
           Quotient.mk bX z=q:=by
          intro n
          induction n with
          | zero=>exact⟨gU,rfl,ov⟩
          | succ n ih=>
           rcases ih with⟨z,hz,Gy⟩
           rcases tY z Gy with⟨j,u,Ey⟩
           refine⟨u,by simp[hz,dm,Ey], ?_⟩
           have yy:ff z u:=⟨1,0,u,by simp[dm,Ey],rfl⟩
           exact(Quotient.sound yy).symm.trans Gy
    let fZ (n:ℕ):bu:=Classical.choose (gy n)
    have df:∀n:ℕ,
           aB dm n gU=some (fZ n)∧Quotient.mk bX (fZ n)=q:=
          fun n=>Classical.choose_spec (gy n)
    have jd:∀n:ℕ,
           ∃j:Fin M.ak.length,fS (fZ n)=some (j,fZ (n+1)):=by
          intro n
          have h1:=(df (n+1)).1
          simp only[fJ,(df n).1,Option.bind_some]at h1
          dsimp only[dm]at h1
          cases hn:fS (fZ n)with
          | none=>simp[hn]at h1
          | some p=>
           simp only[hn,Option.map_some,Option.some.injEq]at h1
           exact⟨p.1,by rw[←h1]⟩
    have hnode_inj:Function.Injective fZ:=by
          intro gh ix bY
          by_contra dj
          wlog ef:gh< ix generalizing gh ix
          ·exact this bY.symm (Ne.symm dj) (by omega)
          have h1:=(df gh).1
          have h2:=(df ix).1
          have iU:gh+(ix-gh)=ix:=Nat.add_sub_cancel' (le_of_lt ef)
          conv_lhs at h2=>rw[←iU,a1,h1]
          simp only[Option.bind_some]at h2
          rw[←bY]at h2
          exact Fh ⟨fZ gh,(df gh).2,ix-gh,by omega,h2⟩
    let sS (n:ℕ):Fin M.ak.length:=Classical.choose (jd n)
    have iy:∀n:ℕ,fS (fZ n)=some (sS n,fZ (n+1)):=
          fun n=>Classical.choose_spec (jd n)
    let r:ca M:=
          { dd := fun n => bO (fZ n)
            dc:=sS
            valid:=fun n=>nextT_valid (iy n)}
    let dC (t:bu):Prop:=∃n:ℕ,fZ n=t
    let cE:∀t:bu,dC t→cS M (bO t):=fun t ht=>
          (Classical.choose_spec ht)▸cS.o1 (iM q) r (Classical.choose ht)
    refine⟨dC,cE, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·rintro t ⟨n,rfl⟩;exact(df n).2
    ·intro t ht
     have yy:ff t gU:=Quotient.exact (ht.trans ov.symm)
     rcases yy with⟨m,n,z,hm,hn⟩
     have we:z=fZ n:=Option.some.inj (hn.symm.trans (df n).1)
     subst we
     exact⟨m,fZ n,hm,n,rfl⟩
    ·intro t ht
     exact ln (Classical.choose_spec ht) _
    ·intro t ht
     rw[show(⟨bO t,cE t ht⟩:ax M)=
           ⟨r.dd (Classical.choose ht),cS.o1 (iM q) r (Classical.choose ht)⟩from
           d5 (Classical.choose_spec ht) _]
    ·intro aE h1 a2 h2 bY
     let gh:=Classical.choose h1
     let ix:=Classical.choose h2
     have zB:fZ gh=aE:=Classical.choose_spec h1
     have zC:fZ ix=a2:=Classical.choose_spec h2
     have CX:(⟨bO aE,cE aE h1⟩:ax M)=
           ⟨r.dd gh,cS.o1 (iM q) r gh⟩:=d5 zB _
     have CY:(⟨bO a2,cE a2 h2⟩:ax M)=
           ⟨r.dd ix,cS.o1 (iM q) r ix⟩:=d5 zC _
     have py:=CX.symm.trans (bY.trans CY)
     let rG:ax M→ℕ
           | ⟨_, .o1 _ _ k⟩=>k
           | _=>0
     have C2:gh=ix:=congrArg rG py
     rw[←zB,←zC,C2]
    ·intro t ht j u dY
     let n:=Classical.choose ht
     have hn:fZ n=t:=Classical.choose_spec ht
     have fT:=iy n
     rw[hn,dY]at fT
     simp only[Option.some.injEq,Prod.mk.injEq]at fT
     rcases fT with⟨hj,pz⟩
     have gz:dC u:=⟨n+1,pz.symm⟩
     refine⟨gz, ?_⟩
     have AD:Classical.choose gz=n+1:=
           hnode_inj ((Classical.choose_spec gz).trans pz)
     have Az:(⟨bO t,cE t ht⟩:ax M)=
           ⟨r.dd n,cS.o1 (iM q) r n⟩:=d5 hn _
     have AA:(⟨bO u,cE u gz⟩:ax M)=
           ⟨r.dd (n+1),cS.o1 (iM q) r (n+1)⟩:=
           (d5 (Classical.choose_spec gz) _).trans
             (congrArg (fun k=>(⟨r.dd k,cS.o1 (iM q) r k⟩:ax M)) AD)
     rw[Az,AA,hj]
     rfl
 choose dC cE Cf hreach_core sT pA u4 u5 using u3
 have pB:∀t:bu,∃d w,aB dm d t=some w∧dC (Quotient.mk bX t) w:=
  fun t=>hreach_core (Quotient.mk bX t) t rfl
 let bS (t:bu):ℕ:=Nat.find (pB t)
 have n0:∀t:bu,
   ∃w,aB dm (bS t) t=some w∧dC (Quotient.mk bX t) w:=
  fun t=>Nat.find_spec (pB t)
 have pC:∀t d,(∃w,aB dm d t=some w∧dC (Quotient.mk bX t) w)→
   bS t≤d:=
  fun t d h=>Nat.find_min' (pB t) h
 have fm:∀t:bu,bS t=0↔dC (Quotient.mk bX t) t:=by
  intro t
  constructor
  ·intro h0
   rcases n0 t with⟨w,tT,vR⟩
   rw[h0]at tT
   have:t=w:=Option.some.inj tT
   exact this▸vR
  ·intro C3
   have oq:=pC t 0 ⟨t,rfl,C3⟩
   omega
 have q8:∀{t:bu} {d:ℕ},bS t=d+1→
   ∃j u,fS t=some (j,u)∧bS u=d:=by
  intro t d hd
  rcases n0 t with⟨w,tT,vR⟩
  rw[hd]at tT
  have ry:d+1=1+d:=Nat.add_comm d 1
  rw[ry,a1 dm 1 d t]at tT
  simp only[lh,Option.bind_eq_some_iff]at tT
  rcases tT with⟨u,aN,Hn⟩
  dsimp only[dm]at aN
  cases hn:fS t with
  | none=>simp[hn]at aN
  | some p=>
   simp only[hn,Option.map_some,Option.some.injEq]at aN
   have C4:Quotient.mk bX u=Quotient.mk bX t:=by
    apply Quotient.sound
    exact⟨0,1,u,rfl,by simp[dm,hn,aN]⟩
   refine⟨p.1,u,by rw[←aN], ?_⟩
   have oq:bS u≤d:=pC u d ⟨w,Hn,C4.symm▸vR⟩
   have qB:d≤bS u:=by
    rcases n0 u with⟨w',Fi,Fj⟩
    have wg:aB dm (bS u+1) t=some w':=by
          rw[Nat.add_comm,a1 dm 1 (bS u) t]
          simp[dm,hn,aN,Fi]
    have Fk:=pC t (bS u+1) ⟨w',wg,C4▸Fj⟩
    omega
   omega
 let iW:∀(d:ℕ) (t:bu),bS t=d→cS M (bO t):=
  Nat.rec
   (fun t hd=>cE (Quotient.mk bX t) t ((fm t).mp hd))
   (fun d ih t hd=>
     let o0:=q8 hd
     let j:=Classical.choose o0
     let u:=Classical.choose (Classical.choose_spec o0)
     let fT:=Classical.choose_spec (Classical.choose_spec o0)
     cS.dP (ih u fT.2) j (bO t) (nextT_valid fT.1) (wd t))
 let g6 (t:bu):cS M (bO t):=iW (bS t) t rfl
 have c8:∀{AF C5:ℕ} (h:AF=C5) (t:bu) (h1:bS t=AF),
   iW AF t h1=iW C5 t (h1.trans h):=by
  rintro _ _ rfl _ _;rfl
 have kI:∀{iI iV:TQ} (hq:iI=iV) (t:bu) (h1:dC iI t),
   cE iI t h1=cE iV t (hq▸h1):=by
  rintro _ _ rfl _ _;rfl
 have pD:∀d t (hd:bS t=d),(iW d t hd).depth=d:=by
  intro d
  induction d with
  | zero=>
   intro t hd
   exact sT (Quotient.mk bX t) t ((fm t).mp hd)
  | succ d ih=>
   intro t hd
   simp only[iW,cS.depth]
   rw[ih]
 have wh:∀aE a2:bu,
   (⟨bO aE,g6 aE⟩:ax M)=⟨bO a2,g6 a2⟩→aE=a2:=by
  intro aE a2 bY
  have hd:bS aE=bS a2:=by
   have h:=congrArg (fun x:ax M=>x.2.depth) bY
   dsimp only[g6]at h
   rw[pD _ aE rfl,pD _ a2 rfl]at h
   exact h
  cases h1:bS aE with
  | zero=>
   have h2:bS a2=0:=hd.symm.trans h1
   have rH:dC (Quotient.mk bX aE) aE:=(fm aE).mp h1
   have rI:dC (Quotient.mk bX a2) a2:=(fm a2).mp h2
   have CX:(⟨bO aE,g6 aE⟩:ax M)=
          ⟨bO aE,cE (Quotient.mk bX aE) aE rH⟩:=by
    dsimp only[g6];rw[c8 h1 aE rfl];rfl
   have CY:(⟨bO a2,g6 a2⟩:ax M)=
          ⟨bO a2,cE (Quotient.mk bX a2) a2 rI⟩:=by
    dsimp only[g6];rw[c8 h2 a2 rfl];rfl
   have wj:=CX.symm.trans (bY.trans CY)
   have C6:Quotient.mk bX aE=Quotient.mk bX a2:=by
    have Gz:=congrArg sR wj
    rw[pA _ aE rH,pA _ a2 rI]at Gz
    exact tW Gz
   have uC:dC (Quotient.mk bX aE) a2:=C6.symm▸rI
   have yA:(⟨bO aE,cE (Quotient.mk bX aE) aE rH⟩:ax M)=
          ⟨bO a2,cE (Quotient.mk bX aE) a2 uC⟩:=
    wj.trans (congrArg (Sigma.mk (bO a2)) (kI C6.symm a2 rI))
   exact u4 (Quotient.mk bX aE) aE rH a2 uC yA
  | succ d=>
   have h2:bS a2=d+1:=hd.symm.trans h1
   let sU:ax M→ℕ
    | ⟨_, .dP _ _ _ _ c⟩=>c
    | _=>0
   have Fl:sU ⟨bO aE,g6 aE⟩=wd aE:=by
    dsimp only[g6];rw[c8 h1 aE rfl]
   have Fm:sU ⟨bO a2,g6 a2⟩=wd a2:=by
    dsimp only[g6];rw[c8 h2 a2 rfl]
   have dB:wd aE=wd a2:=by
    rw[←Fl,←Fm,bY]
   exact u2 dB
 have wk:∀{t u:bu} {j:Fin M.ak.length},
   fS t=some (j,u)→
   ax.eR ⟨bO t,g6 t⟩=some (j,⟨bO u,g6 u⟩):=by
  intro t u j dY
  cases hd:bS t with
  | zero=>
   have wm:dC (Quotient.mk bX t) t:=(fm t).mp hd
   rcases u5 (Quotient.mk bX t) t wm j u dY with⟨wq,gT⟩
   have C4:Quotient.mk bX u=Quotient.mk bX t:=by
    apply Quotient.sound
    exact⟨0,1,u,rfl,by simp[dm,dY]⟩
   have Ho:bS u=0:=(fm u).mpr (C4.symm▸wq)
   have Fn:(⟨bO t,g6 t⟩:ax M)=
          ⟨bO t,cE (Quotient.mk bX t) t wm⟩:=by
    dsimp only[g6];rw[c8 hd t rfl];rfl
   have Hp:(⟨bO u,g6 u⟩:ax M)=
          ⟨bO u,cE (Quotient.mk bX t) u wq⟩:=by
    dsimp only[g6]
    rw[c8 Ho u rfl]
    exact congrArg (Sigma.mk (bO u)) (kI C4 u _)
   rw[Fn,Hp]
   exact gT
  | succ d=>
   have Fn:(⟨bO t,g6 t⟩:ax M)=
          ⟨bO t,iW (d+1) t hd⟩:=by
    dsimp only[g6];rw[c8 hd t rfl]
   rw[Fn]
   dsimp only[iW,ax.eR]
   let o0:=q8 hd
   let sQ:=Classical.choose o0
   let rJ:=Classical.choose (Classical.choose_spec o0)
   have fT:fS t=some (sQ,rJ)∧bS rJ=d:=
    Classical.choose_spec (Classical.choose_spec o0)
   have Ey:sQ=j∧rJ=u:=by
    have h:=fT.1.symm.trans dY
    simp only[Option.some.injEq,Prod.mk.injEq]at h
    exact h
   rcases Ey with⟨C7,pz⟩
   congr 1
   apply Prod.ext C7
   dsimp only[g6]
   have wu:(⟨bO rJ,iW d rJ fT.2⟩:ax M)=
          ⟨bO rJ,iW (bS rJ) rJ rfl⟩:=by
    rw[c8 fT.2 rJ rfl]
   exact wu.trans (congrArg (fun x=>(⟨bO x,g6 x⟩:ax M)) pz)
 obtain⟨Fo,u6⟩:=Countable.exists_injective_nat V
 let f:V→UV M:=fun v=>
  if ht:pv v then
   UV.time ⟨bO ⟨v,ht⟩,g6 ⟨v,ht⟩⟩
  else if hr:∃r:Fin M.ah,ll r v then
   let r:=Classical.choose hr
   UV.reg r (jb r ⟨v,Classical.choose_spec hr⟩)
  else
   UV.spare (Fo v)
 have AG:Function.Injective f:=by
  intro nZ m8 bY
  dsimp only[f]at bY
  split_ifs at bY with sE Fp gS rK gS gS
  ·exact congrArg Subtype.val (wh _ _ (UV.time.inj bY))
  ·rcases UV.reg.inj bY with⟨zD,dA⟩
   have C8:jb (Classical.choose rK) ⟨nZ,Classical.choose_spec rK⟩=
          jb (Classical.choose rK) ⟨m8,zD▸Classical.choose_spec gS⟩:=by
    have aux:∀{dI ey:Fin M.ah} (hr:dI=ey) (h1:ll dI nZ) (h2:ll ey m8),
           jb dI ⟨nZ,h1⟩=jb ey ⟨m8,h2⟩→
           jb dI ⟨nZ,h1⟩=jb dI ⟨m8,hr▸h2⟩:=by
          rintro _ _ rfl _ _ h;exact h
    exact aux zD _ _ dA
   exact congrArg Subtype.val ((jb (Classical.choose rK)).injective C8)
  ·exact u6 (UV.spare.inj bY)
 have uD:∀(v:V) (ht:pv v),
   f v=UV.time ⟨bO ⟨v,ht⟩,g6 ⟨v,ht⟩⟩:=by
  intro v ht;dsimp only[f];simp only[ht,↓reduceDIte]
 have wv:∀(v:V) (r:Fin M.ah) (hr:ll r v),
   f v=UV.reg r (jb r ⟨v,hr⟩):=by
  intro v r hr
  have Hq:¬pv v:=fun ht=>rC v r ht hr
  have AH:∃r',ll r' v:=⟨r,hr⟩
  dsimp only[f]
  simp only[Hq,AH,↓reduceDIte]
  have Aj:Classical.choose AH=r:=wa v _ r (Classical.choose_spec AH) hr
  cases Aj
  rfl
 refine⟨⟨⟨f,AG⟩, ?_⟩⟩
 intro j en fB
 let t:bu:=⟨en (bq M j),⟨j,en,false,fB,rfl⟩⟩
 let u:bu:=⟨en (cm M j),⟨j,en,true,fB,rfl⟩⟩
 have dY:fS t=some (j,u):=rD j en fB t u rfl rfl
 refine⟨⟨bO t,g6 t⟩,⟨bO u,g6 u⟩,wk dY, ?_⟩
 funext k
 change f (en k)=e8 M j ⟨bO t,g6 t⟩ ⟨bO u,g6 u⟩ k
 by_cases h0:k.1=0
 ·have hk:k=bq M j:=Fin.ext h0
  subst hk
  rw[gx,uD _ t.2]
 ·by_cases h1:k.1=1
  ·have hk:k=cm M j:=Fin.ext h1
   subst hk
   rw[lk,uD _ u.2]
  ·by_cases ef:k.1<M.ah+2
   ·let r:Fin M.ah:=⟨k.1-2,by omega⟩
    have hk:k=bV M j r:=Fin.ext (by dsimp[bV,r];omega)
    rw[hk,fl]
    have hr:ll r (en (bV M j r)):=
          ⟨j,en,bV M j r,fB,eO M j r,rfl⟩
    rw[wv _ r hr]
    congr 1
    exact((kg t j en false fB rfl).2 r).symm
   ·have js:(M.ak[j.1]).op.cO=true:=el ef
    have fK:∃r:Fin M.ah,(M.ak[j.1]).op.c7=some r:=by
          cases fp:(M.ak[j.1]).op<;>simp[aA.cO,aA.c7,fp]at js⊢
    rcases fK with⟨r,C9⟩
    have hk:k=bI M j r:=by
          apply Fin.ext
          have Hr:k.1<M.ah+3:=
           lt_of_lt_of_eq k.2 (gW js)
          simp only[bI,C9,↓reduceDIte]
          omega
    rw[hk,ie M j _ _ (nextT_valid dY) r]
    have hr:ll r (en (bI M j r)):=
          ⟨j,en,bI M j r,fB,fW M j r,rfl⟩
    rw[wv _ r hr]
    congr 1
    exact((kg u j en true fB rfl).2 r).symm
end oN
section sV
def gA(M:ai)(r:ca M)(t:ℕ):
  Fin (an M (r.dc t))→ℕ⊕(Fin M.ah×RegVal):=fun k=>
 if h0:k.1=0 then Sum.inl t
 else if h1:k.1=1 then Sum.inl (t+1)
 else if ef:k.1<M.ah+2 then
  Sum.inr (⟨k.1-2,by omega⟩,(r.dd t).2 ⟨k.1-2,by omega⟩)
 else
  match(M.ak[(r.dc t).1]).op.c7 with
  | some reg=>Sum.inr (reg,(r.dd (t+1)).2 reg)
  | none=>Sum.inl 0
lemma pE(M:ai)(r:ca M)(t:ℕ):
  gA M r t (bq M (r.dc t))=Sum.inl t:=by
 simp[gA,bq]
lemma pF(M:ai)(r:ca M)(t:ℕ):
  gA M r t (cm M (r.dc t))=Sum.inl (t+1):=by
 simp[gA,cm]
def ig(M:ai)(r:ca M):
  (ℕ⊕(Fin M.ah×RegVal))→UV M
 | Sum.inl t=>UV.time ⟨r.dd t,cS.o1 0 r t⟩
 | Sum.inr (reg,v)=>UV.reg reg v
lemma na(M:ai)(r:ca M):
  Function.Injective (ig M r):=by
 intro x y h
 cases x with
 | inl aE=>
  cases y with
  | inl a2=>
   have ht:=UV.time.inj h
   let proj:ax M→ℕ
    | ⟨_, .o1 _ _ k⟩=>k
    | _=>0
   exact congrArg Sum.inl (congrArg proj ht)
  | inr p=>cases h
 | inr AI=>
  cases y with
  | inl a2=>cases h
  | inr AJ=>
   rcases AI with⟨dI,nZ⟩
   rcases AJ with⟨ey,m8⟩
   rcases UV.reg.inj h with⟨rfl,rfl⟩
   rfl
lemma iN (M : ai) (r : ca M) (t : ℕ) :
  ig M r∘gA M r t=
   e8 M (r.dc t) ⟨r.dd t,cS.o1 0 r t⟩ ⟨r.dd (t+1),cS.o1 0 r (t+1)⟩:=by
 funext k
 change ig M r (gA M r t k)=_
 unfold gA e8
 by_cases h0:k.1=0
 ·simp[h0,ig]
 ·by_cases h1:k.1=1
  ·simp[h1,ig]
  ·by_cases ef:k.1<M.ah+2
   ·simp[h0,h1,ef,ig]
   ·have js:(M.ak[(r.dc t).1]).op.cO=true:=el ef
    cases fp:(M.ak[(r.dc t).1]).op<;>
          simp[aA.cO,fp]at js
    ·simp[h0,h1,ef,aA.c7,ig]
    ·simp[h0,h1,ef,aA.c7,ig]
lemma n1(M:ai)(r:ca M)(t:ℕ):
  Function.Injective (gA M r t):=by
 have ot:Function.Injective (ig M r∘gA M r t):=by
  rw[iN]
  exact jY (ax.po (t:=⟨r.dd t,cS.o1 0 r t⟩) rfl)
   (r.valid t)
 exact Function.Injective.of_comp ot
def dD(M:ai)(r:ca M):
  a7 M (ℕ⊕(Fin M.ah×RegVal)) where
 dr j en:=
  ∃(t:ℕ) (h:r.dc t=j),
   en=fun k=>gA M r t (k.cast (congrArg (an M) h.symm))
 inj:=by
  rintro j en ⟨t,rfl,rfl⟩
  exact n1 M r t
lemma iz (M : ai) (r : ca M) :
  ea M (dD M r):=by
 let Fq:eo M (dD M r) (dv M):=
  { toEmbedding := ⟨ig M r, na M r⟩
    f8 := by
     rintro j en ⟨t,rfl,rfl⟩
     exact⟨⟨r.dd t,cS.o1 0 r t⟩,⟨r.dd (t+1),cS.o1 0 r (t+1)⟩,rfl,
          iN M r t⟩}
 exact jU Fq (eB M)
end sV
end ds
end
section
namespace ds
open SimpleGraph
abbrev cT:Type:=ℕ×List (ℕ×ℕ)×List (ℕ×ℕ)
def mK.pG(D:cT):Prop:=
 (∀e∈D.2.1,e.1<D.1∧e.2<D.1)∧
 (∀p∈D.2.2,p.1<D.1∧p.2<D.1)
def ga{α:Type*}(f:α→Bool)(l:List α):Bool:=
 l.foldl (fun uE x=>uE&&f x) true
def bK{α:Type*}(f:α→Bool)(l:List α):Bool:=
 l.foldl (fun uE x=>uE || f x) false
lemma iJ{α:Type*}(f:α→Bool)(l:List α):
  ga f l=true↔∀x∈l,f x=true:=by
 have aux:∀(init:Bool) (xs:List α),
   xs.foldl (fun uE x=>uE&&f x) init=true↔init=true∧∀x∈xs,f x=true:=by
  intro init xs
  induction xs generalizing init with
  | nil=>simp
  | cons a xs ih=>
   simp only[List.foldl_cons,ih,Bool.and_eq_true,List.mem_cons,forall_eq_or_imp]
   tauto
 simpa[ga]using aux true l
lemma ep{α:Type*}(f:α→Bool)(l:List α):
  bK f l=true↔∃x∈l,f x=true:=by
 have aux:∀(init:Bool) (xs:List α),
   xs.foldl (fun uE x=>uE || f x) init=true↔init=true∨∃x∈xs,f x=true:=by
  intro init xs
  induction xs generalizing init with
  | nil=>simp
  | cons a xs ih=>
   simp only[List.foldl_cons,ih,Bool.or_eq_true,List.mem_cons]
   constructor
   ·rintro((h | h) | ⟨x,hx,uA⟩)
    ·exact Or.inl h
    ·exact Or.inr ⟨a,Or.inl rfl,h⟩
    ·exact Or.inr ⟨x,Or.inr hx,uA⟩
   ·rintro(h | ⟨x,rfl | hx,uA⟩)
    ·exact Or.inl (Or.inl h)
    ·exact Or.inl (Or.inr uA)
    ·exact Or.inr ⟨x,hx,uA⟩
 simpa[bK]using aux false l
lemma fh{α β:Type*}[Primcodable α][Primcodable β]
  {l:α→List β}{f:α→β→Bool}(hl:Primrec l)(hf:Primrec₂ f):
  Primrec fun a=>ga (f a) (l a):=by
 unfold ga
 exact Primrec.list_foldl hl (Primrec.const true)
  ((Primrec.and.comp (Primrec.fst.comp Primrec.snd)
    (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)
lemma bo{α β:Type*}[Primcodable α][Primcodable β]
  {l:α→List β}{f:α→β→Bool}(hl:Primrec l)(hf:Primrec₂ f):
  Primrec fun a=>bK (f a) (l a):=by
 unfold bK
 exact Primrec.list_foldl hl (Primrec.const false)
  ((Primrec.or.comp (Primrec.fst.comp Primrec.snd)
    (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)
def aj(l:List ℕ)(i:ℕ):ℕ:=
 (l[i]?).getD 0
lemma aG:Primrec₂ aj:=by
 unfold aj
 exact(Primrec.option_getD.comp
  (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const 0)).to₂
def gB(k:ℕ):ℕ→List (List ℕ)
 | 0=>[[]]
 | n+1=>(gB k n).flatMap fun l=>(List.range k).map fun x=>x::l
lemma nb{k n:ℕ}{l:List ℕ}:
  l∈gB k n↔l.length=n∧∀x∈l,x<k:=by
 induction n generalizing l with
 | zero=>
  simp only[gB,List.mem_singleton,List.length_eq_zero_iff]
  constructor
  ·rintro rfl;exact⟨rfl,by simp⟩
  ·rintro⟨rfl,_⟩;rfl
 | succ n ih=>
  simp only[gB,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  ·rintro⟨l',Hs,x,hx,rfl⟩
   rcases ih.mp Hs with⟨gC,lq⟩
   refine⟨by simp[gC], ?_⟩
   intro y hy
   rcases List.mem_cons.mp hy with rfl | sW
   ·exact hx
   ·exact lq y sW
  ·rintro⟨gC,lq⟩
   cases l with
   | nil=>simp at gC
   | cons x xs=>
    simp only[List.length_cons,Nat.succ.injEq]at gC
    refine⟨xs,ih.mpr ⟨gC,fun y hy=>lq y (List.mem_cons_of_mem x hy)⟩,
     x,lq x (List.mem_cons_self),rfl⟩
lemma jZ:Primrec₂ gB:=by
 have h:(fun p:ℕ×ℕ=>gB p.1 p.2)=
   fun p=>Nat.rec ([[]]:List (List ℕ))
    (fun _ ih=>ih.flatMap fun l=>(List.range p.1).map fun x=>x::l) p.2:=by
  funext ⟨k,n⟩
  induction n with
  | zero=>rfl
  | succ n ih=>simp only[gB,ih]
 rw[Primrec₂,h]
 have aN:Primrec (fun q:(ℕ×ℕ)×(ℕ×List (List ℕ))=>
   q.2.2.flatMap fun l=>(List.range q.1.1).map fun x=>x::l):=by
  refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
  have AK:Primrec (fun r:((ℕ×ℕ)×(ℕ×List (List ℕ)))×List ℕ=>
    (List.range r.1.1.1).map fun x=>x::r.2):=by
   refine Primrec.list_map
    (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
   exact(Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact AK.to₂
 exact Primrec.nat_rec' (Primrec.snd (α:=ℕ) (β:=ℕ))
  (Primrec.const (α:=ℕ×ℕ) ([[]]:List (List ℕ))) aN.to₂
end ds
end
section
namespace ds
namespace ag
variable{D:List ℕ→Bool}
def bW(af:ag D):List (d3 af.ao af.ah):=
 [⟨af.bt af.cX,af.eA, .d0⟩,
  ⟨af.bt af.cX,af.eA, .d0⟩,
  ⟨af.a5,af.a6, .d0⟩,
  ⟨af.a5,af.a5, .d2 af.bP⟩,
  ⟨af.eA,af.aS 1 (by have:=af.dJ;omega), .d0⟩,
  ⟨af.bn,af.bz, .gg af.a9⟩,
  ⟨af.bz,af.bn, .d2 af.bP⟩,
  ⟨af.bn,af.bF, .aY af.a9⟩,
  ⟨af.bF,af.bA, .gg af.bP⟩,
  ⟨af.bA,af.bF, .d2 af.a9⟩,
  ⟨af.bF,af.a5, .aY af.bP⟩,
  ⟨af.a6,af.bZ, .gg af.a9⟩,
  ⟨af.bZ,af.b0, .d2 af.b5⟩,
  ⟨af.b0,af.a6, .d2 af.b5⟩,
  ⟨af.a6,af.ck, .aY af.a9⟩,
  ⟨af.ck,af.a3, .d2 af.b5⟩,
  ⟨af.a3,af.bB, .gg af.b5⟩,
  ⟨af.bB,af.a3, .d2 af.a9⟩,
  ⟨af.a3,af.aP, .aY af.b5⟩,
  ⟨af.aP,af.bk, .gg af.bP⟩,
  ⟨af.aP,af.bt af.ez, .aY af.bP⟩,
  ⟨af.bk,af.b3, .gg af.a9⟩,
  ⟨af.b3,af.b4, .d2 af.b5⟩,
  ⟨af.b4,af.bk, .d2 af.b5⟩,
  ⟨af.bk,af.aZ, .aY af.a9⟩,
  ⟨af.aZ,af.bC, .gg af.b5⟩,
  ⟨af.bC,af.aZ, .d2 af.a9⟩,
  ⟨af.aZ,af.aP, .aY af.b5⟩]
def dn(af:ag D):List (d3 af.ao af.ah):=
 af.ak.map fun a=>⟨af.bt a.fC,af.bt a.q3,a.op⟩
lemma ba(af:ag D):af.bW.length=28:=rfl
lemma ij(af:ag D):
  af.au=af.bW++af.bD++af.dn:=rfl
def dk(af:ag D)(r:ℕ):Fin af.ao:=
 if h:r+1<af.ah then af.aS (r+1) h else af.bn
lemma bd(af:ag D):
  af.bD.length=2*(af.ah-1):=by
 unfold bD
 rw[List.length_flatMap]
 have sX:(List.finRange (af.ah-1)).map (fun i=>
   let r:ℕ:=i.1+1
   have hr:r<af.ah:=by omega
   let vK:Fin af.ao:=af.aS r hr
   let yg:Fin af.ao:=
    if h:r+1<af.ah then af.aS (r+1) h else af.bn
   ([⟨vK, vK, .gg ⟨r, hr⟩⟩, ⟨vK, yg, .aY ⟨r, hr⟩⟩] :
     List (d3 af.ao af.ah)).length)=
   List.replicate (af.ah-1) 2:=by
  apply List.ext_getElem
  ·simp
  ·intro k _ _
   simp
 rw[sX,List.sum_replicate,smul_eq_mul,Nat.mul_comm]
lemma iX{α β:Type*}(l:List α)(f:α→List β):
  l.flatMap f=(l.map f).flatten:=by
 induction l with
 | nil=>rfl
 | cons a t ih=>simp[List.flatMap_cons,ih]
lemma mb{α:Type*}(L:List (List α))(hL:∀x∈L,x.length=2)
  (j:ℕ)(hj:j<L.flatten.length):
  L.flatten[j]'hj=
   (L[j / 2]'(by
     have GA:L.flatten.length=2*L.length:=by
      rw[List.length_flatten]
      have:L.map List.length=List.replicate L.length 2:=by
       apply List.ext_getElem
       ·simp
       ·intro cG h1 _
        simp[hL _ (List.getElem_mem (by simpa using h1))]
      rw[this,List.sum_replicate,smul_eq_mul,Nat.mul_comm]
     omega))[j% 2]'(by rw[hL _ (List.getElem_mem _)];omega):=by
 induction L generalizing j with
 | nil=>simp at hj
 | cons x xs ih=>
  have hx:x.length=2:=hL x (by simp)
  by_cases d8:j<2
  ·have kb:j/2=0:=Nat.div_eq_of_lt d8
   have fK:j% 2=j:=Nat.mod_eq_of_lt d8
   simp only[List.flatten_cons]
   rw[List.getElem_append_left (by omega)]
   simp[kb,fK]
  ·simp only[List.flatten_cons]
   rw[List.getElem_append_right (by omega)]
   have Cg:j-2<xs.flatten.length:=by
    simp only[List.flatten_cons,List.length_append,hx]at hj;omega
   have kV:xs.flatten[j-x.length]'(by omega)=xs.flatten[j-2]'Cg:=by
    congr 1;omega
   rw[kV,ih (fun y hy=>hL y (by simp[hy])) (j-2) Cg]
   have kb:j/2=(j-2)/2+1:=by omega
   have fK:(j-2)% 2=j% 2:=by omega
   simp only[kb,List.getElem_cons_succ]
   congr 1
lemma f0(af:ag D)(k:ℕ)(hk:k<af.bD.length):
  let r:ℕ:=k/2+1
  have hr:r<af.ah:=by
   have:=af.bd;omega
  af.bD[k]'hk=
   if k% 2=0 then
    ⟨af.aS r hr,af.aS r hr, .gg ⟨r,hr⟩⟩
   else
    ⟨af.aS r hr,af.dk r, .aY ⟨r,hr⟩⟩:=by
 have gC:=af.bd
 let f:Fin (af.ah-1)→List (d3 af.ao af.ah):=fun i=>
  let r:ℕ:=i.1+1
  have hr:r<af.ah:=by omega
  [⟨af.aS r hr,af.aS r hr, .gg ⟨r,hr⟩⟩,
   ⟨af.aS r hr,af.dk r, .aY ⟨r,hr⟩⟩]
 have sY:af.bD=((List.finRange (af.ah-1)).map f).flatten:=by
  unfold bD
  exact iX _ f
 have fT:=mb ((List.finRange (af.ah-1)).map f)
  (by intro x hx;rw[List.mem_map]at hx;rcases hx with⟨i,_,rfl⟩;rfl)
  k (by rwa[←sY])
 have bY:af.bD[k]'hk=
   ((List.finRange (af.ah-1)).map f).flatten[k]'(by rwa[←sY]):=by
  congr 1
 rw[bY,fT]
 simp only[List.getElem_map,List.getElem_finRange,f]
 by_cases wx:k% 2=0
 ·simp[wx]
 ·have fK:k% 2=1:=by omega
  simp[fK]
lemma bw(af:ag D):
  af.au.length=28+2*(af.ah-1)+af.ak.length:=by
 rw[ij,List.length_append,List.length_append,ba,bd]
 simp[dn]
lemma cq(af:ag D)(i:ℕ)(hi:i<28)
  (h:i<af.au.length):
  af.au[i]'h=af.bW[i]'(by rw[ba];exact hi):=by
 have h1:(af.bW++af.bD++af.dn)[i]'(by
   rw[←ij];exact h)=
   af.bW[i]'(by rw[ba];exact hi):=by
  rw[List.getElem_append_left (by rw[List.length_append,ba];omega)]
  rw[List.getElem_append_left (by rw[ba];exact hi)]
 exact h1
lemma eK(af:ag D)(i:ℕ)
  (Ch:28≤ i)(Ez:i<28+2*(af.ah-1))
  (h:i<af.au.length):
  af.au[i]'h=af.bD[i-28]'(by rw[bd];omega):=by
 have h1:(af.bW++af.bD++af.dn)[i]'(by
   rw[←ij];exact h)=
   af.bD[i-28]'(by rw[bd];omega):=by
  rw[List.getElem_append_left (by rw[List.length_append,ba,bd];exact Ez)]
  rw[List.getElem_append_right (by rw[ba];exact Ch)]
  congr 1
 exact h1
lemma gD(af:ag D)(i:ℕ)
  (Ch:28+2*(af.ah-1)≤ i)
  (h:i<af.au.length):
  let j:=i-(28+2*(af.ah-1))
  have hj:j<af.ak.length:=by
   have:=af.bw;omega
  af.au[i]'h=
   ⟨af.bt (af.ak[j]'hj).fC,af.bt (af.ak[j]'hj).q3,(af.ak[j]'hj).op⟩:=by
 dsimp only
 have gC:(af.bW++af.bD).length=28+2*(af.ah-1):=by
  rw[List.length_append,ba,bd]
 have h1:(af.bW++af.bD++af.dn)[i]'(by
   rw[←ij];exact h)=
   af.dn[i-(af.bW++af.bD).length]'(by
    have:=af.bw;simp[dn,gC];omega):=
  List.getElem_append_right (by rw[gC];exact Ch)
 refine h1.trans ?_
 simp only[dn,List.getElem_map]
 congr 2<;>simp[gC]
lemma er(af:ag D)(cG:Fin af.au.length):
  (∃h:cG.1<28,af.au[cG]=af.bW[cG.1]'(by rw[ba];exact h))∨
  (∃ (r : ℕ) (_ : 1 ≤ r) (gS : r < af.ah),
    (cG.1=28+2*(r-1)∧
      af.au[cG]=⟨af.aS r gS,af.aS r gS, .gg ⟨r,gS⟩⟩)∨
    (cG.1=28+2*(r-1)+1∧
      af.au[cG]=⟨af.aS r gS,af.dk r, .aY ⟨r,gS⟩⟩))∨
  (∃j:Fin af.ak.length,
    cG.1=28+2*(af.ah-1)+j.1∧
    af.au[cG]=
     ⟨af.bt (af.ak[j]).fC,af.bt (af.ak[j]).q3,(af.ak[j]).op⟩):=by
 have gC:=af.bw
 by_cases h1:cG.1<28
 ·exact Or.inl ⟨h1,af.cq cG.1 h1 cG.2⟩
 ·by_cases h2:cG.1<28+2*(af.ah-1)
  ·right;left
   let k:=cG.1-28
   have hk:k<af.bD.length:=by rw[bd];omega
   let r:=k/2+1
   have rK:1≤r:=by omega
   have gS:r<af.ah:=by omega
   refine⟨r,rK,gS, ?_⟩
   have gE:af.au[cG]=af.bD[k]'hk:=
    af.eK cG.1 (by omega) h2 cG.2
   have uF:=af.f0 k hk
   by_cases wx:k% 2=0
   ·left
    refine⟨by omega, ?_⟩
    rw[gE]
    simpa[k,r,wx]using uF
   ·right
    refine⟨by omega, ?_⟩
    rw[gE]
    simpa[k,r,wx]using uF
  ·right;right
   let j:Fin af.ak.length:=⟨cG.1-(28+2*(af.ah-1)),by omega⟩
   refine⟨j,by dsimp[j];omega, ?_⟩
   exact af.gD cG.1 (by omega) cG.2
abbrev d1 (af:ag D):Type:=
 Fin af.ao×(Fin af.ah→RegVal)
lemma gX{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}(h:(af.au[cG]).ab c c')
  (Ch:af.ah≤c.1.1)(Ez:c.1.1<af.ah+17):
  ∃hi:cG.1<28,af.au[cG]=af.bW[cG.1]'(by rw[ba];exact hi):=by
 rcases af.er cG with ip | ⟨r',_,yB,⟨_,dS⟩ | ⟨_,dS⟩⟩ | ⟨j,_,dS⟩
 ·exact ip
 ·rw[dS]at h
  have:=congrArg Fin.val h.1;simp[aS]at this;omega
 ·rw[dS]at h
  have:=congrArg Fin.val h.1;simp[aS]at this;omega
 ·rw[dS]at h
  have:=congrArg Fin.val h.1;simp[bt]at this;omega
lemma gj{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}(h:(af.au[cG]).ab c c')(hc:c.1=af.eA):
  cG.1=4∧c'=(af.aS 1 (by have:=af.dJ;omega),c.2):=by
 have dJ:=af.dJ
 rcases af.er cG with⟨hi,dS⟩ | ⟨r,_,gS,⟨_,dS⟩ | ⟨_,dS⟩⟩ | ⟨j,_,dS⟩
 ·rw[dS]at h
  rcases cG with⟨i,_⟩
  dsimp only at hi h⊢
  interval_cases i
  all_goals
   simp only[bW,List.getElem_cons_zero,List.getElem_cons_succ]at h
   try(have:=congrArg Fin.val (hc.symm.trans h.1);simp only[eA,bt,a5,
    bn,bz,bF,bA,a6,bZ,b0,
    ck,a3,bB,aP,bk,b3,b4,
    aZ,bC]at this;omega)
  exact⟨rfl,Prod.ext h.2.1 h.2.2⟩
 ·rw[dS]at h
  have:=congrArg Fin.val (hc.symm.trans h.1);simp[eA,aS]at this;omega
 ·rw[dS]at h
  have:=congrArg Fin.val (hc.symm.trans h.1);simp[eA,aS]at this;omega
 ·rw[dS]at h
  have:=congrArg Fin.val (hc.symm.trans h.1);simp[eA,bt]at this;omega
lemma e9{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}{r:ℕ}(rK:1≤r)(gS:r<af.ah)
  (h:(af.au[cG]).ab c c')(hc:c.1=af.aS r gS):
  (cG.1=28+2*(r-1)∧c'.1=af.aS r gS∧
    (aA.gg ⟨r,gS⟩).ab c.2 c'.2)∨
  (cG.1=28+2*(r-1)+1∧c'.1=af.dk r∧
    (aA.aY ⟨r,gS⟩).ab c.2 c'.2):=by
 have dJ:=af.dJ
 rcases af.er cG with⟨hi,dS⟩ | ⟨r',_,yB,⟨dB,dS⟩ | ⟨dB,dS⟩⟩ | ⟨j,_,dS⟩
 ·rw[dS]at h
  rcases cG with⟨i,_⟩
  dsimp only at hi h
  interval_cases i
  all_goals
   simp only[bW,List.getElem_cons_zero,List.getElem_cons_succ]at h
   have:=congrArg Fin.val (hc.symm.trans h.1)
   simp[aS,eA,bt,a5,bn,bz,bF,bA,
    a6,bZ,b0,ck,a3,bB,aP,
    bk,b3,b4,aZ,bC]at this
   omega
 ·rw[dS]at h
  have AL:r=r':=by
   have:=congrArg Fin.val (hc.symm.trans h.1);simpa[aS]using this
  subst AL
  exact Or.inl ⟨dB,h.2.1,h.2.2⟩
 ·rw[dS]at h
  have AL:r=r':=by
   have:=congrArg Fin.val (hc.symm.trans h.1);simpa[aS]using this
  subst AL
  exact Or.inr ⟨dB,h.2.1,h.2.2⟩
 ·rw[dS]at h
  have:=congrArg Fin.val (hc.symm.trans h.1);simp[aS,bt]at this;omega
lemma dL{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}{q:Fin af.bH}
  (h:(af.au[cG]).ab c c')(hc:c.1=af.bt q):
  (q=af.cX∧(cG.1=0∨cG.1=1)∧c'=(af.eA,c.2))∨
  (∃j:Fin af.ak.length,
    cG.1=28+2*(af.ah-1)+j.1∧
    ∃q':Fin af.bH,c'.1=af.bt q'∧
     (af.ak[j]).ab (q,c.2) (q',c'.2)):=by
 have dJ:=af.dJ
 rcases af.er cG with⟨hi,dS⟩ | ⟨r',_,yB,⟨_,dS⟩ | ⟨_,dS⟩⟩ | ⟨j,dB,dS⟩
 ·rw[dS]at h
  rcases cG with⟨i,_⟩
  dsimp only at hi h⊢
  interval_cases i
  all_goals
   simp only[bW,List.getElem_cons_zero,List.getElem_cons_succ]at h
   try(have:=congrArg Fin.val (hc.symm.trans h.1);simp only[eA,bt,a5,
    bn,bz,bF,bA,a6,bZ,b0,
    ck,a3,bB,aP,bk,b3,b4,
    aZ,bC]at this;omega)
  ·have hq:q=af.cX:=Fin.ext (by have:=congrArg Fin.val (hc.symm.trans h.1);simp[bt]at this;omega)
   exact Or.inl ⟨hq,Or.inl rfl,Prod.ext h.2.1 h.2.2⟩
  ·have hq:q=af.cX:=Fin.ext (by have:=congrArg Fin.val (hc.symm.trans h.1);simp[bt]at this;omega)
   exact Or.inl ⟨hq,Or.inr rfl,Prod.ext h.2.1 h.2.2⟩
 ·rw[dS]at h
  have:=congrArg Fin.val (hc.symm.trans h.1);simp[aS,bt]at this;omega
 ·rw[dS]at h
  have:=congrArg Fin.val (hc.symm.trans h.1);simp[aS,bt]at this;omega
 ·right
  rw[dS]at h
  have hq:q=(af.ak[j]).fC:=Fin.ext (by
   have:=congrArg Fin.val (hc.symm.trans h.1);simp[bt]at this;omega)
  exact⟨j,dB,(af.ak[j]).q3,h.2.1,hq,rfl,h.2.2⟩
lemma n2{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}(h:(af.au[cG]).ab c c')(mL:c'.1=af.eA):
  (cG.1=0∨cG.1=1)∧c.1=af.bt af.cX∧c'.2=c.2:=by
 have dJ:=af.dJ
 rcases af.er cG with⟨hi,dS⟩ | ⟨r',Ht,yB,⟨_,dS⟩ | ⟨_,dS⟩⟩ | ⟨j,_,dS⟩
 ·rw[dS]at h
  rcases cG with⟨i,_⟩
  dsimp only at hi h⊢
  interval_cases i
  all_goals
   simp only[bW,List.getElem_cons_zero,List.getElem_cons_succ]at h
   try(have:=congrArg Fin.val (mL.symm.trans h.2.1);simp only[eA,aS,bt,a5,
    bn,bz,bF,bA,a6,bZ,b0,
    ck,a3,bB,aP,bk,b3,b4,
    aZ,bC]at this;omega)
  ·exact⟨Or.inl rfl,h.1,h.2.2⟩
  ·exact⟨Or.inr rfl,h.1,h.2.2⟩
 ·rw[dS]at h
  have:=congrArg Fin.val (mL.symm.trans h.2.1);simp[eA,aS]at this;omega
 ·rw[dS]at h
  have:=congrArg Fin.val (mL.symm.trans h.2.1)
  simp only[eA,dk]at this
  split_ifs at this
  ·simp[aS]at this
  ·simp[bn]at this;omega
 ·rw[dS]at h
  have:=congrArg Fin.val (mL.symm.trans h.2.1);simp[eA,bt]at this;omega
lemma eV{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}(h:(af.au[cG]).ab c c')(hc:c.1=af.a5):
  (cG.1=2∧c'=(af.a6,c.2))∨
  (cG.1=3∧c'=(af.a5,Function.update c.2 af.bP (c.2 af.bP).succ)):=by
 have dJ:=af.dJ
 obtain⟨hi,dS⟩:=af.gX h (by simp[hc,a5]) (by simp[hc,a5])
 rw[dS]at h;rcases cG with⟨i,_⟩;dsimp only at hi h⊢
 interval_cases i
 all_goals
  simp only[bW,List.getElem_cons_zero,List.getElem_cons_succ]at h
  try(have:=congrArg Fin.val (hc.symm.trans h.1);simp only[eA,bt,a5,
   bn,bz,bF,bA,a6,bZ,b0,
   ck,a3,bB,aP,bk,b3,b4,
   aZ,bC]at this;omega)
 ·exact Or.inl ⟨rfl,Prod.ext h.2.1 h.2.2⟩
 ·exact Or.inr ⟨rfl,Prod.ext h.2.1 h.2.2⟩
lemma eL{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}(h:(af.au[cG]).ab c c')
  (Ch:af.ah≤c.1.1)(Ez:c.1.1<af.ah+17)
  (pH:c.1≠af.a5):
  (c.1=af.bn∧
    ((cG.1=5∧c'.1=af.bz∧(aA.gg af.a9).ab c.2 c'.2)∨
     (cG.1=7∧c'.1=af.bF∧(aA.aY af.a9).ab c.2 c'.2)))∨
  (c.1=af.bz∧cG.1=6∧c'.1=af.bn∧(aA.d2 af.bP).ab c.2 c'.2)∨
  (c.1=af.bF∧
    ((cG.1=8∧c'.1=af.bA∧(aA.gg af.bP).ab c.2 c'.2)∨
     (cG.1=10∧c'.1=af.a5∧(aA.aY af.bP).ab c.2 c'.2)))∨
  (c.1=af.bA∧cG.1=9∧c'.1=af.bF∧(aA.d2 af.a9).ab c.2 c'.2)∨
  (c.1=af.a6∧
    ((cG.1=11∧c'.1=af.bZ∧(aA.gg af.a9).ab c.2 c'.2)∨
     (cG.1=14∧c'.1=af.ck∧(aA.aY af.a9).ab c.2 c'.2)))∨
  (c.1=af.bZ∧cG.1=12∧c'.1=af.b0∧(aA.d2 af.b5).ab c.2 c'.2)∨
  (c.1=af.b0∧cG.1=13∧c'.1=af.a6∧(aA.d2 af.b5).ab c.2 c'.2)∨
  (c.1=af.ck∧cG.1=15∧c'.1=af.a3∧(aA.d2 af.b5).ab c.2 c'.2)∨
  (c.1=af.a3∧
    ((cG.1=16∧c'.1=af.bB∧(aA.gg af.b5).ab c.2 c'.2)∨
     (cG.1=18∧c'.1=af.aP∧(aA.aY af.b5).ab c.2 c'.2)))∨
  (c.1=af.bB∧cG.1=17∧c'.1=af.a3∧(aA.d2 af.a9).ab c.2 c'.2)∨
  (c.1=af.aP∧
    ((cG.1=19∧c'.1=af.bk∧(aA.gg af.bP).ab c.2 c'.2)∨
     (cG.1=20∧c'.1=af.bt af.ez∧(aA.aY af.bP).ab c.2 c'.2)))∨
  (c.1=af.bk∧
    ((cG.1=21∧c'.1=af.b3∧(aA.gg af.a9).ab c.2 c'.2)∨
     (cG.1=24∧c'.1=af.aZ∧(aA.aY af.a9).ab c.2 c'.2)))∨
  (c.1=af.b3∧cG.1=22∧c'.1=af.b4∧(aA.d2 af.b5).ab c.2 c'.2)∨
  (c.1=af.b4∧cG.1=23∧c'.1=af.bk∧(aA.d2 af.b5).ab c.2 c'.2)∨
  (c.1=af.aZ∧
    ((cG.1=25∧c'.1=af.bC∧(aA.gg af.b5).ab c.2 c'.2)∨
     (cG.1=27∧c'.1=af.aP∧(aA.aY af.b5).ab c.2 c'.2)))∨
  (c.1=af.bC∧cG.1=26∧c'.1=af.aZ∧(aA.d2 af.a9).ab c.2 c'.2):=by
 have dJ:=af.dJ
 obtain⟨hi,dS⟩:=af.gX h Ch Ez
 rw[dS]at h;rcases cG with⟨i,_⟩;dsimp only at hi h⊢
 interval_cases i<;>simp only[bW,List.getElem_cons_zero,List.getElem_cons_succ]at h
 ·exfalso;have:=congrArg Fin.val h.1;simp[bt]at this;omega
 ·exfalso;have:=congrArg Fin.val h.1;simp[bt]at this;omega
 ·exfalso;exact pH h.1
 ·exfalso;exact pH h.1
 ·exfalso;have:=congrArg Fin.val h.1;simp[eA]at this;omega
 ·exact Or.inl ⟨h.1,Or.inl ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inl ⟨h.1,Or.inr ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inl ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inr ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inl ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inr ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inl ⟨h.1,Or.inl ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inl ⟨h.1,Or.inr ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inl ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inr ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inl ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inr ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inl ⟨rfl,h.2.1,h.2.2⟩⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr ⟨h.1,rfl,h.2.1,h.2.2⟩
 ·exact Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<|
   Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inr<| Or.inl ⟨h.1,Or.inr ⟨rfl,h.2.1,h.2.2⟩⟩
lemma fv{R:ℕ}{r:Fin R}{x l6 l7:Fin R→RegVal}
  (h1:(aA.gg r).ab x l6)(h2:(aA.aY r).ab x l7):False:=by
 dsimp[aA.ab]at h1 h2
 rw[h2.1]at h1
 simp at h1
lemma wy (af : ag D) {i j : Fin af.au.length}
  {c c₁ c₂:af.d1}
  (h1:(af.au[i]).ab c c₁)
  (h2:(af.au[j]).ab c c₂)
  (pH:c.1≠af.a5)
  (AM:c.1≠af.bt af.cX):
  i=j:=by
 have dJ:=af.dJ
 by_cases h0:c.1.1=0
 ·have hc:c.1=af.eA:=Fin.ext h0
  exact Fin.ext ((af.gj h1 hc).1.trans (af.gj h2 hc).1.symm)
 ·by_cases uF:c.1.1<af.ah
  ·have hc:c.1=af.aS c.1.1 uF:=Fin.ext rfl
   rcases af.e9 (by omega) uF h1 hc with⟨hi,_,dV⟩ | ⟨hi,_,dV⟩<;>
   rcases af.e9 (by omega) uF h2 hc with⟨hj,_,gF⟩ | ⟨hj,_,gF⟩
   ·exact Fin.ext (hi.trans hj.symm)
   ·exact(fv dV gF).elim
   ·exact(fv gF dV).elim
   ·exact Fin.ext (hi.trans hj.symm)
  ·by_cases Da:c.1.1<af.ah+17
   ·have Hu := af.eL h1 (by omega) Da pH
    have Hv:=af.eL h2 (by omega) Da pH
    rcases Hu with
          ⟨iO,⟨kW,_,dV⟩ | ⟨kW,_,dV⟩⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,⟨kW,_,dV⟩ | ⟨kW,_,dV⟩⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,⟨kW,_,dV⟩ | ⟨kW,_,dV⟩⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,⟨kW,_,dV⟩ | ⟨kW,_,dV⟩⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,⟨kW,_,dV⟩ | ⟨kW,_,dV⟩⟩ |
          ⟨iO,⟨kW,_,dV⟩ | ⟨kW,_,dV⟩⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,kW,_,_⟩ |
          ⟨iO,⟨kW,_,dV⟩ | ⟨kW,_,dV⟩⟩ |
          ⟨iO,kW,_,_⟩
    all_goals
          rcases Hv with
           ⟨q9,⟨d8,_,gF⟩ | ⟨d8,_,gF⟩⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,⟨d8,_,gF⟩ | ⟨d8,_,gF⟩⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,⟨d8,_,gF⟩ | ⟨d8,_,gF⟩⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,⟨d8,_,gF⟩ | ⟨d8,_,gF⟩⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,⟨d8,_,gF⟩ | ⟨d8,_,gF⟩⟩ |
           ⟨q9,⟨d8,_,gF⟩ | ⟨d8,_,gF⟩⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,d8,_,_⟩ |
           ⟨q9,⟨d8,_,gF⟩ | ⟨d8,_,gF⟩⟩ |
           ⟨q9,d8,_,_⟩
          all_goals
           first
           | exact Fin.ext (kW.trans d8.symm)
           | exact(fv dV gF).elim
           | exact(fv gF dV).elim
           | (have := congrArg Fin.val (iO.symm.trans q9)
              simp[bn,bz,bF,bA,a6,bZ,
               b0,ck,a3,bB,aP,bk,
               b3,b4,aZ,bC]at this)
   ·have Fr:c.1.1-(af.ah+17)<af.bH:=by
          have:=c.1.2;unfold ao at this;omega
    let q:Fin af.bH:=⟨c.1.1-(af.ah+17),Fr⟩
    have hc:c.1=af.bt q:=Fin.ext (by simp[bt,q];omega)
    have Db:q≠af.cX:=fun hq=>AM (hc.trans (congrArg af.bt hq))
    rcases af.dL h1 hc with⟨hq,_,_⟩ | ⟨aK,kW,iI,_,mz⟩
    ·exact absurd hq Db
    rcases af.dL h2 hc with⟨hq,_,_⟩ | ⟨aR,d8,iV,_,mM⟩
    ·exact absurd hq Db
    have fD:aK=aR:=af.Gr aK aR (q,c.2) (iI,c₁.2) (iV,c₂.2) mz mM
    exact Fin.ext (by rw[kW,d8,fD])
lemma sZ{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}(h:(af.au[cG]).ab c c')
  (zE:af.ah+5≤c.1.1)(dj:c'.1≠af.eA):
  af.ah+5≤c'.1.1:=by
 have dJ:=af.dJ
 rcases af.er cG with⟨hi,dS⟩ | ⟨r',_,yB,⟨_,dS⟩ | ⟨_,dS⟩⟩ | ⟨j,_,dS⟩
 ·rw[dS]at h;rcases cG with⟨i,_⟩;dsimp only at hi h
  interval_cases i
  all_goals
   simp only[bW,List.getElem_cons_zero,List.getElem_cons_succ]at h
   try(exfalso;exact dj h.2.1)
   try(have:=congrArg Fin.val h.1;simp[eA,a5,bn,bz,
    bF,bA]at this;omega)
   try (have := congrArg Fin.val h.2.1
        simp[bt,a6,bZ,b0,ck,a3,bB,
         aP,bk,b3,b4,aZ,bC]at this
        omega)
 ·rw[dS]at h;have:=congrArg Fin.val h.1;simp[aS]at this;omega
 ·rw[dS]at h;have:=congrArg Fin.val h.1;simp[aS]at this;omega
 ·rw[dS]at h;have:=congrArg Fin.val h.2.1;simp[bt]at this;omega
lemma aT{af:ag D}{cG:Fin af.au.length}
  {c c':af.d1}(h:(af.au[cG]).ab c c')
  {k:ℕ}(hk:k<17)(hk4:k≠4)(hc:c.1.1=af.ah+k):
  (k=0→(c'.1=af.bz∧(aA.gg af.a9).ab c.2 c'.2)∨
       (c'.1=af.bF∧(aA.aY af.a9).ab c.2 c'.2))∧
  (k=1→c'.1=af.bn∧(aA.d2 af.bP).ab c.2 c'.2)∧
  (k=2→(c'.1=af.bA∧(aA.gg af.bP).ab c.2 c'.2)∨
       (c'.1=af.a5∧(aA.aY af.bP).ab c.2 c'.2))∧
  (k=3→c'.1=af.bF∧(aA.d2 af.a9).ab c.2 c'.2)∧
  (k=5→(c'.1=af.bZ∧(aA.gg af.a9).ab c.2 c'.2)∨
       (c'.1=af.ck∧(aA.aY af.a9).ab c.2 c'.2))∧
  (k=6→c'.1=af.b0∧(aA.d2 af.b5).ab c.2 c'.2)∧
  (k=7→c'.1=af.a6∧(aA.d2 af.b5).ab c.2 c'.2)∧
  (k=8→c'.1=af.a3∧(aA.d2 af.b5).ab c.2 c'.2)∧
  (k=9→(c'.1=af.bB∧(aA.gg af.b5).ab c.2 c'.2)∨
       (c'.1=af.aP∧(aA.aY af.b5).ab c.2 c'.2))∧
  (k=10→c'.1=af.a3∧(aA.d2 af.a9).ab c.2 c'.2)∧
  (k=11→(c'.1=af.bk∧(aA.gg af.bP).ab c.2 c'.2)∨
       (c'.1=af.bt af.ez∧(aA.aY af.bP).ab c.2 c'.2))∧
  (k=12→(c'.1=af.b3∧(aA.gg af.a9).ab c.2 c'.2)∨
       (c'.1=af.aZ∧(aA.aY af.a9).ab c.2 c'.2))∧
  (k=13→c'.1=af.b4∧(aA.d2 af.b5).ab c.2 c'.2)∧
  (k=14→c'.1=af.bk∧(aA.d2 af.b5).ab c.2 c'.2)∧
  (k=15→(c'.1=af.bC∧(aA.gg af.b5).ab c.2 c'.2)∨
       (c'.1=af.aP∧(aA.aY af.b5).ab c.2 c'.2))∧
  (k=16→c'.1=af.aZ∧(aA.d2 af.a9).ab c.2 c'.2):=by
 have pH:c.1≠af.a5:=fun Ci=>by
  have:=congrArg Fin.val Ci;simp[a5]at this;omega
 have hm:=af.eL h (by omega) (by omega) pH
 rcases hm with
  ⟨iO,⟨_,hd,ho⟩ | ⟨_,hd,ho⟩⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,⟨_,hd,ho⟩ | ⟨_,hd,ho⟩⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,⟨_,hd,ho⟩ | ⟨_,hd,ho⟩⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,⟨_,hd,ho⟩ | ⟨_,hd,ho⟩⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,⟨_,hd,ho⟩ | ⟨_,hd,ho⟩⟩ |
  ⟨iO,⟨_,hd,ho⟩ | ⟨_,hd,ho⟩⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,_,hd,ho⟩ |
  ⟨iO,⟨_,hd,ho⟩ | ⟨_,hd,ho⟩⟩ |
  ⟨iO,_,hd,ho⟩
 all_goals
  have zF:=congrArg Fin.val iO
  rw[hc]at zF
  simp only[bn,bz,bF,bA,a6,bZ,b0,
   ck,a3,bB,aP,bk,b3,b4,
   aZ,bC]at zF
  refine⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
   intro Hw
   first | exact Or.inl ⟨hd,ho⟩ | exact Or.inr ⟨hd,ho⟩ | exact⟨hd,ho⟩ | omega
lemma kJ{v:RegVal}{c n:ℕ}(h:v.dP=some (RegVal.ray c n)):
  v=RegVal.ray c (n+1):=by
 have:=RegVal.kd h
 rw[←this];rfl
def ay{af:ag D}(bQ:ca af.c0)(t:ℕ):af.d1:=
 bQ.dd t
lemma dw{af:ag D}(bQ:ca af.c0)(t:ℕ):
  (af.au[bQ.dc t]).ab (ay bQ t) (ay bQ (t+1)):=
 bQ.valid t
lemma qL{af:ag D}(bQ:ca af.c0)
  {r:ℕ}(rK:1≤r)(gS:r<af.ah)
  {t aE:ℕ}(ht:t<aE)
  (dE:(ay bQ t).1=af.aS r gS)
  (dx:(ay bQ aE).1=af.eA):
  ∃t' c,t<t'∧t'<aE∧
   (ay bQ t').1=af.dk r∧
   (ay bQ t').2 ⟨r,gS⟩=RegVal.ray c 0∧
   ∀j:Fin af.ah,j≠⟨r,gS⟩→(ay bQ t').2 j=(ay bQ t).2 j:=by
 have dJ:=af.dJ
 induction wz:aE-t using Nat.strong_induction_on generalizing t with
 | h d ih=>
  rcases af.e9 rK gS (dw bQ t) dE with⟨_,lr,fp⟩ | ⟨_,lr,fp⟩
  ·dsimp[aA.ab]at fp
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr
    have:=congrArg Fin.val lr;simp[eA,aS]at this;omega
   obtain⟨t',c,vP,qE,x1,Hx,jL⟩:=
    ih (aE-(t+1)) (by omega) sE lr rfl
   refine⟨t',c,by omega,qE,x1,Hx,fun j hj=> ?_⟩
   rw[jL j hj,fp.2 j hj]
  ·dsimp[aA.ab]at fp
   obtain⟨c,hc⟩:=RegVal.g3.mp fp.1
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr
    have:=congrArg Fin.val lr
    simp only[eA,dk]at this
    split_ifs at this<;>simp[aS,bn]at this;omega
   exact⟨t+1,c,by omega,sE,lr,by rw[fp.2,hc],fun j _=>by rw[fp.2]⟩
lemma pI{af:ag D}(bQ:ca af.c0)
  {r:ℕ}(rK:1≤r)(gS:r<af.ah)
  {t aE:ℕ}(ht:t<aE)
  (dE:(ay bQ t).1=af.aS r gS)
  (dx:(ay bQ aE).1=af.eA):
  ∃t',t<t'∧t'<aE∧
   (ay bQ t').1=af.bn∧
   (∀j:Fin af.ah,j.1<r→(ay bQ t').2 j=(ay bQ t).2 j)∧
   (∀j:Fin af.ah,r≤j.1→∃c,(ay bQ t').2 j=RegVal.ray c 0):=by
 induction Hy:af.ah-r generalizing r t with
 | zero=>omega
 | succ m ih=>
  obtain⟨t',c,vP,qE,x1,sC,jL⟩:=qL bQ rK gS ht dE dx
  by_cases dY:r+1<af.ah
  ·have tZ:(ay bQ t').1=af.aS (r+1) dY:=by
    rw[x1];simp[dk,dY]
   obtain⟨Hz,Fs,AN,Ft,ta,wC⟩:=
    ih (by omega) dY qE tZ (by omega)
   refine⟨Hz,by omega,AN,Ft,fun j hj=> ?_,fun j hj=> ?_⟩
   ·rw[ta j (by omega),jL j (fun h=>by have:=congrArg Fin.val h;dsimp at this;omega)]
   ·by_cases Fu:j.1=r
    ·have fD:j=⟨r,gS⟩:=Fin.ext Fu
     refine⟨c, ?_⟩
     rw[ta j (by omega),fD,sC]
    ·exact wC j (by omega)
  ·have tZ:(ay bQ t').1=af.bn:=by
    rw[x1];simp[dk,dY]
   refine⟨t',vP,qE,tZ,fun j hj=> ?_,fun j hj=> ?_⟩
   ·exact jL j (fun h=>by have:=congrArg Fin.val h;dsimp at this;omega)
   ·have fD:j=⟨r,gS⟩:=Fin.ext (by dsimp;have:=j.2;omega)
    exact⟨c,by rw[fD,sC]⟩
lemma ik{af:ag D}(bQ:ca af.c0)
  {st iP fi:Fin af.ao}{cY cB:Fin af.ah}
  (n3:cY≠cB)
  (AO:iP≠af.eA)(t4:fi≠af.eA)(wD:st≠af.eA)
  (Fv:∀{cG:Fin af.au.length} {c c':af.d1},
    (af.au[cG]).ab c c'→c.1=st→
    (c'.1=iP∧(aA.gg cY).ab c.2 c'.2)∨
    (c'.1=fi∧(aA.aY cY).ab c.2 c'.2))
  (AQ:∀{cG:Fin af.au.length} {c c':af.d1},
    (af.au[cG]).ab c c'→c.1=iP→
    c'.1=st∧(aA.d2 cB).ab c.2 c'.2)
  {t aE t5 m:ℕ}(ht:t<aE)
  (dE:(ay bQ t).1=st)
  (wE:(ay bQ t).2 cB=RegVal.ray t5 m)
  (dx:(ay bQ aE).1=af.eA):
  ∃k mN,t+2*k+1<aE∧
   (ay bQ t).2 cY=RegVal.ray mN k∧
   (ay bQ (t+2*k+1)).1=fi∧
   (ay bQ (t+2*k+1)).2 cY=RegVal.ray mN 0∧
   (ay bQ (t+2*k+1)).2 cB=RegVal.ray t5 (m+k)∧
   ∀j,j≠cY→j≠cB→(ay bQ (t+2*k+1)).2 j=(ay bQ t).2 j:=by
 induction wz:aE-t using Nat.strong_induction_on generalizing t m with
 | h d ih=>
  rcases Fv (dw bQ t) dE with⟨lr,dV⟩ | ⟨lr,dV⟩
  ·dsimp[aA.ab]at dV
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr;exact AO lr.symm
   obtain⟨yC,gF⟩:=AQ (dw bQ (t+1)) lr
   dsimp[aA.ab]at gF
   have Fp:t+2<aE:=by
    by_contra qB
    have bY:t+2=aE:=by omega
    rw[bY,dx]at yC;exact wD yC.symm
   have Dc:(ay bQ (t+2)).2 cB=RegVal.ray t5 (m+1):=by
    rw[gF,Function.update_self,dV.2 cB n3.symm,wE];rfl
   have wF:(ay bQ (t+2)).2 cY=(ay bQ (t+1)).2 cY:=by
    rw[gF,Function.update_of_ne n3]
   obtain⟨k',mN,ef,pJ,pK,wG,rL,jL⟩:=
    ih (aE-(t+2)) (by omega) Fp yC Dc rfl
   have q7:((ay bQ t).2 cY).dP=some (RegVal.ray mN k'):=by
    rw[dV.1,←wF,pJ]
   have dB:t+2*(k'+1)+1=t+2+2*k'+1:=by omega
   refine⟨k'+1,mN,by omega,kJ q7,
    by rw[dB];exact pK,
    by rw[dB];exact wG,
    by rw[dB,rL];congr 1;omega,
    fun j dT d8=>by rw[dB,jL j dT d8,gF,Function.update_of_ne d8,dV.2 j dT]⟩
  ·dsimp[aA.ab]at dV
   obtain⟨mN,tb⟩:=RegVal.g3.mp dV.1
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr;exact t4 lr.symm
   refine⟨0,mN,by omega,tb,lr,by rw[dV.2,tb],by rw[dV.2,wE];rfl,
    fun j _ _=>by rw[dV.2]⟩
lemma nc{af:ag D}(bQ:ca af.c0)
  {st vv vw fi:Fin af.ao}{cY cB:Fin af.ah}
  (n3:cY≠cB)
  (Fw:vv≠af.eA)(Fx:vw≠af.eA)(t4:fi≠af.eA)(wD:st≠af.eA)
  (Fv:∀{cG:Fin af.au.length} {c c':af.d1},
    (af.au[cG]).ab c c'→c.1=st→
    (c'.1=vv∧(aA.gg cY).ab c.2 c'.2)∨
    (c'.1=fi∧(aA.aY cY).ab c.2 c'.2))
  (hA:∀{cG:Fin af.au.length} {c c':af.d1},
    (af.au[cG]).ab c c'→c.1=vv→
    c'.1=vw∧(aA.d2 cB).ab c.2 c'.2)
  (hB:∀{cG:Fin af.au.length} {c c':af.d1},
    (af.au[cG]).ab c c'→c.1=vw→
    c'.1=st∧(aA.d2 cB).ab c.2 c'.2)
  {t aE t5 m:ℕ}(ht:t<aE)
  (dE:(ay bQ t).1=st)
  (wE:(ay bQ t).2 cB=RegVal.ray t5 m)
  (dx:(ay bQ aE).1=af.eA):
  ∃k mN,t+3*k+1<aE∧
   (ay bQ t).2 cY=RegVal.ray mN k∧
   (ay bQ (t+3*k+1)).1=fi∧
   (ay bQ (t+3*k+1)).2 cY=RegVal.ray mN 0∧
   (ay bQ (t+3*k+1)).2 cB=RegVal.ray t5 (m+2*k)∧
   ∀j,j≠cY→j≠cB→(ay bQ (t+3*k+1)).2 j=(ay bQ t).2 j:=by
 induction wz:aE-t using Nat.strong_induction_on generalizing t m with
 | h d ih=>
  rcases Fv (dw bQ t) dE with⟨lr,dV⟩ | ⟨lr,dV⟩
  ·dsimp[aA.ab]at dV
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr;exact Fw lr.symm
   obtain⟨yC,gF⟩:=hA (dw bQ (t+1)) lr
   dsimp[aA.ab]at gF
   have Fp:t+2<aE:=by
    by_contra qB
    have bY:t+2=aE:=by omega
    rw[bY,dx]at yC;exact Fx yC.symm
   obtain⟨Dd,yD⟩:=hB (dw bQ (t+2)) yC
   dsimp[aA.ab]at yD
   have HA:t+3<aE:=by
    by_contra qB
    have bY:t+3=aE:=by omega
    rw[bY,dx]at Dd;exact wD Dd.symm
   have De:(ay bQ (t+3)).2 cB=RegVal.ray t5 (m+2):=by
    rw[yD,Function.update_self,gF,Function.update_self,dV.2 cB n3.symm,wE];rfl
   have wH:(ay bQ (t+3)).2 cY=(ay bQ (t+1)).2 cY:=by
    rw[yD,Function.update_of_ne n3,gF,Function.update_of_ne n3]
   obtain⟨k',mN,ef,pJ,pK,wG,rL,jL⟩:=
    ih (aE-(t+3)) (by omega) HA Dd De rfl
   have q7:((ay bQ t).2 cY).dP=some (RegVal.ray mN k'):=by
    rw[dV.1,←wH,pJ]
   have dB:t+3*(k'+1)+1=t+3+3*k'+1:=by omega
   refine⟨k'+1,mN,by omega,kJ q7,
    by rw[dB];exact pK,
    by rw[dB];exact wG,
    by rw[dB,rL];congr 1;omega,
    fun j dT d8=>by
     rw[dB,jL j dT d8,yD,Function.update_of_ne d8,gF,
      Function.update_of_ne d8,dV.2 j dT]⟩
  ·dsimp[aA.ab]at dV
   obtain⟨mN,tb⟩:=RegVal.g3.mp dV.1
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr;exact t4 lr.symm
   refine⟨0,mN,by omega,tb,lr,by rw[dV.2,tb],by rw[dV.2,wE];rfl,
    fun j _ _=>by rw[dV.2]⟩
lemma t6{af:ag D}(bQ:ca af.c0)
  {t aE cV m:ℕ}(ht:t<aE)
  (dE:(ay bQ t).1=af.a5)
  (hV:(ay bQ t).2 af.bP=RegVal.ray cV m)
  (dx:(ay bQ aE).1=af.eA):
  ∃v,t+v+1<aE∧
   (ay bQ (t+v+1)).1=af.a6∧
   (ay bQ (t+v+1)).2 af.bP=RegVal.ray cV (m+v)∧
   ∀j,j≠af.bP→(ay bQ (t+v+1)).2 j=(ay bQ t).2 j:=by
 have dJ:=af.dJ
 induction wz:aE-t using Nat.strong_induction_on generalizing t m with
 | h d ih=>
  rcases af.eV (dw bQ t) dE with⟨_,iO⟩ | ⟨_,iO⟩
  ·have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    have:=congrArg (fun x:af.d1=>x.1.1) iO
    rw[bY,dx]at this;simp[eA,a6]at this
   refine⟨0,by omega,by rw[iO],by rw[iO,hV];rfl,fun j _=>by rw[iO]⟩
  ·have lr:(ay bQ (t+1)).1=af.a5:=by rw[iO]
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr
    have:=congrArg Fin.val lr;simp[eA,a5]at this
   have Fy:(ay bQ (t+1)).2 af.bP=RegVal.ray cV (m+1):=by
    rw[iO];dsimp;rw[Function.update_self,hV];rfl
   obtain⟨v',ef,pK,Df,jL⟩:=
    ih (aE-(t+1)) (by omega) sE lr Fy rfl
   have dB:t+(v'+1)+1=t+1+v'+1:=by omega
   refine⟨v'+1,by omega,
    by rw[dB];exact pK,
    by rw[dB,Df];congr 1;omega,
    fun j hj=>by rw[dB,jL j hj,iO];dsimp;rw[Function.update_of_ne hj]⟩
lemma rM{af:ag D}(bQ:ca af.c0)
  (aW:Fin af.ah→ℕ)
  {t aE x v:ℕ}(ht:t<aE)
  (dE:(ay bQ t).1=af.aP)
  (dx:(ay bQ aE).1=af.eA)
  (hA:(ay bQ t).2 af.a9=RegVal.ray (aW af.a9) x)
  (hV:(ay bQ t).2 af.bP=RegVal.ray (aW af.bP) v)
  (hT:(ay bQ t).2 af.b5=RegVal.ray (aW af.b5) 0)
  (zG:∀j:Fin af.ah,3≤j.1→(ay bQ t).2 j=RegVal.ray (aW j) 0):
  ∃t',t<t'∧t'<aE∧
   (ay bQ t').1=af.bt af.ez∧
   (ay bQ t').2=fun j=>RegVal.ray (aW j) (if j.1=0 then 2^v*x else 0):=by
 have dJ:=af.dJ
 induction v generalizing t x with
 | zero=>
  have Fz:=(aT (dw bQ t) (k:=11) (by omega) (by omega)
   (by simp[dE,aP])).2.2.2.2.2.2.2.2.2.2.1 rfl
  rcases Fz with⟨_,fp⟩ | ⟨lr,fp⟩
  ·dsimp[aA.ab]at fp
   rw[hV]at fp;simp[RegVal.dP]at fp
  ·dsimp[aA.ab]at fp
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr
    have:=congrArg Fin.val lr;simp[eA,bt]at this;omega
   refine⟨t+1,by omega,sE,lr, ?_⟩
   funext j
   rw[fp.2]
   by_cases ow:j.1=0
   ·have fD:j=af.a9:=Fin.ext ow
    subst fD;simpa[a9]using hA
   ·by_cases dT:j.1=1
    ·have fD:j=af.bP:=Fin.ext dT
     subst fD;simpa[bP,ow]using hV
    ·by_cases d8:j.1=2
     ·have fD:j=af.b5:=Fin.ext d8
      subst fD;simpa[b5,ow]using hT
     ·simpa[ow]using zG j (by omega)
 | succ v ih=>
  have Fz:=(aT (dw bQ t) (k:=11) (by omega) (by omega)
   (by simp[dE,aP])).2.2.2.2.2.2.2.2.2.2.1 rfl
  rcases Fz with⟨lr,dV⟩ | ⟨_,dV⟩
  ·dsimp[aA.ab]at dV
   have Fy:(ay bQ (t+1)).2 af.bP=RegVal.ray (aW af.bP) v:=by
    have hp:=dV.1
    rw[hV]at hp;simp[RegVal.dP]at hp;exact hp.symm
   have HB:(ay bQ (t+1)).2 af.a9=RegVal.ray (aW af.a9) x:=by
    rw[dV.2 af.a9 (by intro h;have:=congrArg Fin.val h;simp[a9,bP]at this),hA]
   have HC:(ay bQ (t+1)).2 af.b5=RegVal.ray (aW af.b5) 0:=by
    rw[dV.2 af.b5 (by intro h;have:=congrArg Fin.val h;simp[b5,bP]at this),hT]
   have AR:∀j:Fin af.ah,3≤j.1→(ay bQ (t+1)).2 j=RegVal.ray (aW j) 0:=by
    intro j hj
    rw[dV.2 j (by intro h;have:=congrArg Fin.val h;simp[bP]at this;omega),zG j hj]
   have sE:t+1<aE:=by
    by_contra qB
    have bY:t+1=aE:=by omega
    rw[bY,dx]at lr
    have:=congrArg Fin.val lr;simp[eA,bk]at this
   obtain⟨k1,GB,vP,yE,yC,HG,HI,zH⟩:=
    nc bQ
     (st:=af.bk) (vv:=af.b3) (vw:=af.b4) (fi:=af.aZ)
     (cY:=af.a9) (cB:=af.b5)
     (by intro h;have:=congrArg Fin.val h;simp[a9,b5]at this)
     (by intro h;have:=congrArg Fin.val h;simp[b3,eA]at this)
     (by intro h;have:=congrArg Fin.val h;simp[b4,eA]at this)
     (by intro h;have:=congrArg Fin.val h;simp[aZ,eA]at this)
     (by intro h;have:=congrArg Fin.val h;simp[bk,eA]at this)
     (fun hs hc=>(aT hs (k:=12) (by omega) (by omega) (by simp[hc,bk])).2.2.2.2.2.2.2.2.2.2.2.1 rfl)
     (fun hs hc=>(aT hs (k:=13) (by omega) (by omega) (by simp[hc,b3])).2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
     (fun hs hc=>(aT hs (k:=14) (by omega) (by omega) (by simp[hc,b4])).2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
     sE lr HC dx
   obtain⟨iO,Hl⟩:=RegVal.ray.inj (yE.symm.trans HB)
   subst iO;subst k1
   let t2:=t+1+3*x+1
   have FA:(ay bQ t2).2 af.b5=RegVal.ray (aW af.b5) (2*x):=by
    simpa[t2]using HI
   obtain⟨k2,GC,qE,yF,Dd,HJ,HK,zI⟩:=
    ik bQ
     (st:=af.aZ) (iP:=af.bC) (fi:=af.aP)
     (cY:=af.b5) (cB:=af.a9)
     (by intro h;have:=congrArg Fin.val h;simp[b5,a9]at this)
     (by intro h;have:=congrArg Fin.val h;simp[bC,eA]at this)
     (by intro h;have:=congrArg Fin.val h;simp[aP,eA]at this)
     (by intro h;have:=congrArg Fin.val h;simp[aZ,eA]at this)
     (fun hs hc=>(aT hs (k:=15) (by omega) (by omega) (by simp[hc,aZ])).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
     (fun hs hc=>(aT hs (k:=16) (by omega) (by omega) (by simp[hc,bC])).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl)
     vP yC HG dx
   obtain⟨q9,Gt⟩:=RegVal.ray.inj (yF.symm.trans FA)
   subst q9;subst Gt
   let t3:=t2+2*(2*x)+1
   have FB:(ay bQ t3).2 af.a9=RegVal.ray (aW af.a9) (2*x):=by
    simpa[t3]using HK
   have HL:(ay bQ t3).2 af.bP=RegVal.ray (aW af.bP) v:=by
    rw[zI af.bP (by intro h;have:=congrArg Fin.val h;simp[bP,b5]at this)
      (by intro h;have:=congrArg Fin.val h;simp[bP,a9]at this),
     zH af.bP (by intro h;have:=congrArg Fin.val h;simp[bP,a9]at this)
      (by intro h;have:=congrArg Fin.val h;simp[bP,b5]at this),Fy]
   have AS:∀j:Fin af.ah,3≤j.1→(ay bQ t3).2 j=RegVal.ray (aW j) 0:=by
    intro j hj
    rw[zI j (by intro h;have:=congrArg Fin.val h;simp[b5]at this;omega)
      (by intro h;have:=congrArg Fin.val h;simp[a9]at this;omega),
     zH j (by intro h;have:=congrArg Fin.val h;simp[a9]at this;omega)
      (by intro h;have:=congrArg Fin.val h;simp[b5]at this;omega),AR j hj]
   obtain⟨t',Fs,AN,pK,wI⟩:=ih qE Dd FB HL HJ AS
   refine⟨t',by omega,AN,pK, ?_⟩
   rw[wI]
   funext j
   by_cases ow:j.1=0
   ·simp only[ow,↓reduceIte]
    congr 1;rw[pow_succ];ring
   ·simp[ow]
  ·dsimp[aA.ab]at dV
   rw[hV]at dV;simp[RegVal.dP]at dV
lemma kX{af:ag D}(bQ:ca af.c0)
  (aW:Fin af.ah→ℕ){a t aE:ℕ}
  (ht:t<aE)
  (dE:(ay bQ t).1=af.bt af.ez)
  (t7:(ay bQ t).2=fun j=>RegVal.ray (aW j) (if j.1=0 then a else 0))
  (dx:(ay bQ aE).1=af.eA)
  (yG:∀s,t≤ s→s<aE→(ay bQ s).1≠af.eA):
  D (bc a)=true∧
  (ay bQ aE).2 af.a9=RegVal.ray (aW af.a9) a:=by
 have u7:∀s,t≤ s→s<aE→∃q:Fin af.bH,(ay bQ s).1=af.bt q:=by
  intro s mz mM
  induction s with
  | zero=>
   have:t=0:=by omega
   subst this;exact⟨af.ez,dE⟩
  | succ s ih=>
   by_cases Al:t=s+1
   ·subst Al;exact⟨af.ez,dE⟩
   ·obtain⟨q,hq⟩:=ih (by omega) (by omega)
    rcases af.dL (dw bQ s) hq with⟨_,_,iO⟩ | ⟨_,_,q',x1,_⟩
    ·exfalso;exact yG (s+1) (by omega) mM (by rw[iO])
    ·exact⟨q',x1⟩
 have ra:=af.n2 (dw bQ (aE-1)) (by
  have:aE-1+1=aE:=by omega
  rw[this];exact dx)
 have wJ:(ay bQ (aE-1)).1=af.bt af.cX:=ra.2.1
 have u8:(ay bQ aE).2=(ay bQ (aE-1)).2:=by
  have:=ra.2.2
  have bY:aE-1+1=aE:=by omega
  rw[bY]at this;exact this
 let cb:=(aE-1)-t
 have FC:∀i:Fin (cb+1),∃q:Fin af.bH,(ay bQ (t+i.1)).1=af.bt q:=
  fun i=>u7 (t+i.1) (by omega) (by omega)
 choose Cj yH using FC
 have pL:∀i:Fin cb,∃j:Fin af.ak.length,
   (af.ak[j]).ab (Cj i.castSucc,(ay bQ (t+i.1)).2)
     (Cj i.succ,(ay bQ (t+(i.1+1))).2):=by
  intro i
  have hv:=dw bQ (t+i.1)
  have Dg:(ay bQ (t+i.1)).1=af.bt (Cj i.castSucc):=yH i.castSucc
  rcases af.dL hv Dg with⟨_,_,iO⟩ | ⟨j,_,q',x1,hs⟩
  ·exfalso
   have:(ay bQ (t+i.1+1)).1=af.eA:=by rw[iO]
   exact yG (t+i.1+1) (by omega) (by omega) this
  ·have Dh:q'=Cj i.succ:=by
    have h1:af.bt q'=af.bt (Cj i.succ):=by
     have:=yH i.succ
     dsimp at this
     rw[←x1,←this]
     congr 2
    exact Fin.ext (by have:=congrArg Fin.val h1;simp[bt]at this;omega)
   subst Dh
   refine⟨j, ?_⟩
   simpa[Nat.add_assoc]using hs
 choose Di AT using pL
 let tc:Fin (cb+1)→Fin af.bH×(Fin af.ah→RegVal):=
  fun i=>(Cj i,(ay bQ (t+i.1)).2)
 have ox:tc 0=(af.ez,fun j=>RegVal.ray (aW j) (if j.1=0 then a else 0)):=by
  apply Prod.ext
  ·have h0:=yH 0
   simp only[Fin.val_zero,Nat.add_zero]at h0
   have:=congrArg Fin.val (dE.symm.trans h0)
   simp[bt]at this
   exact Fin.ext this.symm
  ·simpa[tc]using t7
 have wK:(tc (Fin.last cb)).1=af.cX:=by
  have hL:=yH (Fin.last cb)
  have dB:t+(Fin.last cb).1=aE-1:=by simp[cb];omega
  rw[dB]at hL
  have:=congrArg Fin.val (wJ.symm.trans hL)
  simp[bt]at this
  exact Fin.ext this.symm
 have wL:=af.sound aW a cb tc Di (fun i=>AT i) ox wK
 refine⟨wL.1, ?_⟩
 rw[u8]
 have dB:t+cb=aE-1:=by omega
 have hA:=wL.2
 dsimp[tc]at hA
 rw[dB]at hA
 exact hA
lemma pM{af:ag D}(bQ:ca af.c0)
  {rN aE:ℕ}(ht:rN<aE)
  (dE:(ay bQ rN).1=af.eA)
  (dx:(ay bQ aE).1=af.eA)
  (yG:∀s,rN<s→s<aE→(ay bQ s).1≠af.eA):
  ∃g7 a v:ℕ,
   (ay bQ rN).2 af.a9=RegVal.ray g7 a∧
   (ay bQ aE).2 af.a9=RegVal.ray g7 (cH a v)∧
   D (bc (cH a v))=true:=by
 have dJ:=af.dJ
 have h0:=(af.gj (dw bQ rN) dE).2
 have FD:rN+1<aE:=by
  by_contra qB
  have bY:rN+1=aE:=by omega
  have:=congrArg (fun x:af.d1=>x.1.1) h0
  rw[bY,dx]at this;simp[eA,aS]at this
 obtain⟨uG,AU,hlt_xa1_hi,AV,AW,AX⟩:=
  pI bQ (r:=1) (by omega) (by omega) FD (by rw[h0]) dx
 have AY:(ay bQ uG).2 af.a9=(ay bQ rN).2 af.a9:=by
  rw[AW af.a9 (by simp[a9]),h0]
 have u9:∀j:Fin af.ah,1≤j.1→∃c,(ay bQ uG).2 j=RegVal.ray c 0:=
  fun j hj=>AX j hj
 choose rO td using u9
 have AZ:(ay bQ uG).2 af.bP=RegVal.ray (rO af.bP (by simp[bP])) 0:=
  td af.bP (by simp[bP])
 obtain⟨a,g7,hlt_x1a,A0,A1,A2,A3,wM⟩:=
  ik bQ
   (st:=af.bn) (iP:=af.bz) (fi:=af.bF)
   (cY:=af.a9) (cB:=af.bP)
   (by intro h;have:=congrArg Fin.val h;simp[a9,bP]at this)
   (by intro h;have:=congrArg Fin.val h;simp[bz,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[bF,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[bn,eA]at this;omega)
   (fun hs hc=>(aT hs (k:=0) (by omega) (by omega) (by simp[hc,bn])).1 rfl)
   (fun hs hc=>(aT hs (k:=1) (by omega) (by omega) (by simp[hc,bz])).2.1 rfl)
   hlt_xa1_hi AV AZ dx
 let aW:Fin af.ah→ℕ:=fun j=>
  if h:1≤j.1 then rO j h else g7
 have zJ:aW af.a9=g7:=by simp[aW,a9]
 have lb:aW af.bP=rO af.bP (by simp[bP]):=by simp[aW,bP]
 have HM:(ay bQ rN).2 af.a9=RegVal.ray g7 a:=AY.symm.trans A0
 let uH:=uG+2*a+1
 obtain⟨HN,FE,A4,Dj,Dk,Dl,Dm,yI⟩:=
  ik bQ
   (st:=af.bF) (iP:=af.bA) (fi:=af.a5)
   (cY:=af.bP) (cB:=af.a9)
   (by intro h;have:=congrArg Fin.val h;simp[bP,a9]at this)
   (by intro h;have:=congrArg Fin.val h;simp[bA,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[a5,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[bF,eA]at this)
   (fun hs hc=>(aT hs (k:=2) (by omega) (by omega) (by simp[hc,bF])).2.2.1 rfl)
   (fun hs hc=>(aT hs (k:=3) (by omega) (by omega) (by simp[hc,bA])).2.2.2.1 rfl)
   hlt_x1a A1 A2 dx
 obtain⟨HO,hka⟩:=RegVal.ray.inj (Dj.symm.trans (by simpa[uH]using A3))
 subst HO;subst HN
 let yJ:=uH+2*a+1
 obtain⟨v,hlt_dbl1,yK,yL,rb⟩:=
  t6 bQ A4 Dk Dl dx
 let mO:=yJ+v+1
 have yM:(ay bQ mO).2 af.a9=RegVal.ray g7 a:=by
  rw[rb af.a9 (by intro h;have:=congrArg Fin.val h;simp[a9,bP]at this)]
  simpa[yJ]using Dm
 have hAux_dbl1:∀j:Fin af.ah,2≤j.1→(ay bQ mO).2 j=RegVal.ray (aW j) 0:=by
  intro j hj
  have tP:j≠af.a9:=fun h=>by have:=congrArg Fin.val h;simp[a9]at this;omega
  have x2:j≠af.bP:=fun h=>by have:=congrArg Fin.val h;simp[bP]at this;omega
  dsimp only[mO,yJ,uH]
  rw[rb j x2,yI j x2 tP,wM j tP x2]
  have dT:1≤j.1:=by omega
  simp only[aW,dT,↓reduceDIte]
  exact td j dT
 have yN:(ay bQ mO).2 af.b5=RegVal.ray (aW af.b5) 0:=
  hAux_dbl1 af.b5 (by simp[b5])
 obtain⟨FF,yO,Dn,wN,yP,yQ,yR,hoth_add1⟩:=
  nc bQ
   (st:=af.a6) (vv:=af.bZ) (vw:=af.b0) (fi:=af.ck)
   (cY:=af.a9) (cB:=af.b5)
   (by intro h;have:=congrArg Fin.val h;simp[a9,b5]at this)
   (by intro h;have:=congrArg Fin.val h;simp[bZ,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[b0,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[ck,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[a6,eA]at this)
   (fun hs hc=>(aT hs (k:=5) (by omega) (by omega) (by simp[hc,a6])).2.2.2.2.1 rfl)
   (fun hs hc=>(aT hs (k:=6) (by omega) (by omega) (by simp[hc,bZ])).2.2.2.2.2.1 rfl)
   (fun hs hc=>(aT hs (k:=7) (by omega) (by omega) (by simp[hc,b0])).2.2.2.2.2.2.1 rfl)
   hlt_dbl1 yK yN dx
 obtain⟨HP,HQ⟩:=RegVal.ray.inj (wN.symm.trans yM)
 subst yO;subst FF
 let mP:=mO+3*a+1
 obtain⟨t8,hop_bk1⟩:=
  (aT (dw bQ mP) (k:=8) (by omega) (by omega)
    (by simp[mP,mO,yJ,uH,yP,ck])).2.2.2.2.2.2.2.1 rfl
 dsimp[aA.ab]at hop_bk1
 have hlt_bk1:mP+1<aE:=by
  by_contra qB
  have bY:mP+1=aE:=by omega
  rw[bY,dx]at t8
  have:=congrArg Fin.val t8;simp[eA,a3]at this
 let wO:=mP+1
 have A5:(ay bQ wO).2 af.b5=RegVal.ray (aW af.b5) (2*a+1):=by
  rw[hop_bk1,Function.update_self]
  have:(ay bQ mP).2 af.b5=RegVal.ray (aW af.b5) (2*a):=by
   simpa[mP]using yR
  rw[this];rfl
 have A6:(ay bQ wO).2 af.a9=RegVal.ray g7 0:=by
  rw[hop_bk1,Function.update_of_ne (by intro h;have:=congrArg Fin.val h;simp[a9,b5]at this)]
  exact yQ
 obtain⟨FH,yS,A7,wP,Dp,Dq,Dr,uI⟩:=
  ik bQ
   (st:=af.a3) (iP:=af.bB) (fi:=af.aP)
   (cY:=af.b5) (cB:=af.a9)
   (by intro h;have:=congrArg Fin.val h;simp[b5,a9]at this)
   (by intro h;have:=congrArg Fin.val h;simp[bB,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[aP,eA]at this)
   (by intro h;have:=congrArg Fin.val h;simp[a3,eA]at this)
   (fun hs hc=>(aT hs (k:=9) (by omega) (by omega) (by simp[hc,a3])).2.2.2.2.2.2.2.2.1 rfl)
   (fun hs hc=>(aT hs (k:=10) (by omega) (by omega) (by simp[hc,bB])).2.2.2.2.2.2.2.2.2.1 rfl)
   hlt_bk1 t8 A6 dx
 obtain⟨HR,HS⟩:=RegVal.ray.inj (wP.symm.trans A5)
 subst yS;subst FH
 let yT:=wO+2*(2*a+1)+1
 have A8:(ay bQ yT).2 af.a9=RegVal.ray (aW af.a9) (2*a+1):=by
  rw[zJ];simpa[yT]using Dr
 have Ds:(ay bQ yT).2 af.bP=RegVal.ray (aW af.bP) v:=by
  rw[uI af.bP (by intro h;have:=congrArg Fin.val h;simp[bP,b5]at this)
    (by intro h;have:=congrArg Fin.val h;simp[bP,a9]at this),
   hop_bk1,Function.update_of_ne (by intro h;have:=congrArg Fin.val h;simp[bP,b5]at this),
   hoth_add1 af.bP (by intro h;have:=congrArg Fin.val h;simp[bP,a9]at this)
    (by intro h;have:=congrArg Fin.val h;simp[bP,b5]at this),lb]
  simpa[mO]using yL
 have wQ:∀j:Fin af.ah,3≤j.1→(ay bQ yT).2 j=RegVal.ray (aW j) 0:=by
  intro j hj
  have tP:j≠af.a9:=fun h=>by have:=congrArg Fin.val h;simp[a9]at this;omega
  have A9:j≠af.b5:=fun h=>by have:=congrArg Fin.val h;simp[b5]at this;omega
  rw[uI j A9 tP,hop_bk1,Function.update_of_ne A9,hoth_add1 j tP A9]
  exact hAux_dbl1 j (by omega)
 obtain⟨Dt,Ba,t9,Bb,vc⟩:=
  rM bQ aW A7 Dp dx A8 Ds Dq wQ
 have wR:∀s,Dt≤ s→s<aE→(ay bQ s).1≠af.eA:=
  fun s mz mM=>yG s (by omega) mM
 obtain⟨hD,wS⟩:=
  kX bQ aW t9 Bb
   (by simpa[cH]using vc) dx wR
 rw[zJ]at wS
 exact⟨g7,a,v,HM,wS,hD⟩
lemma nd{af:ag D}
  (rd:lX fun s=>D s=true)
  (Ck:gs fun s=>D s=true)
  (bQ:ca af.c0):
  ∃T:ℕ,∀t≥T,(ay bQ t).1≠af.eA:=by
 classical
 by_contra wT
 push Not at wT
 let rf:ℕ→ℕ:=fun n=>Nat.find (wT n)
 have vd:∀n,n≤rf n:=fun n=>(Nat.find_spec (wT n)).1
 have rg:∀n,(ay bQ (rf n)).1=af.eA:=fun n=>(Nat.find_spec (wT n)).2
 have hnextE_min:∀n s,n≤ s→s<rf n→(ay bQ s).1≠af.eA:=by
  intro n s mz mM dS
  exact Nat.find_min (wT n) mM ⟨mz,dS⟩
 let τ:ℕ→ℕ:=Nat.rec (rf 0) (fun _ te=>rf (te+1))
 have wU:∀k,(ay bQ (τ k)).1=af.eA:=by
  intro k;cases k with
  | zero=>exact rg 0
  | succ k=>exact rg (τ k+1)
 have Bc:∀k,τ k<τ (k+1):=fun k=>by
  have:=vd (τ k+1)
  change τ k<rf (τ k+1)
  omega
 have yU:∀k s,τ k<s→s<τ (k+1)→(ay bQ s).1≠af.eA:=
  fun k s mz mM=>hnextE_min (τ k+1) s (by omega) mM
 have Bd:∀k,∃g7 a v:ℕ,
   (ay bQ (τ k)).2 af.a9=RegVal.ray g7 a∧
   (ay bQ (τ (k+1))).2 af.a9=RegVal.ray g7 (cH a v)∧
   D (bc (cH a v))=true:=
  fun k=>pM bQ (Bc k) (wU k) (wU (k+1)) (yU k)
 choose HT lu Du yV Dv lv using Bd
 have uJ:∀k,lu (k+1)=cH (lu k) (Du k):=by
  intro k
  have h1:=(Dv k).symm.trans (yV (k+1))
  exact(RegVal.ray.inj h1).2.symm
 let pN:List ℕ:=bc (lu 0)
 let branch:ℕ→ℕ:=fun i=>
  if h:i<pN.length then pN[i]'h else Du (i-pN.length)
 have rP:∀m,bc (lu m)=
   List.ofFn (fun i:Fin (pN.length+m)=>branch i.1):=by
  intro m
  induction m with
  | zero=>
   apply List.ext_getElem
   ·simp[pN]
   ·intro i h1 h2
    simp[branch,pN]
  | succ m ih=>
   rw[uJ m,jT,ih]
   apply List.ext_getElem
   ·simp
   ·intro i h1 h2
    simp only[List.getElem_ofFn]
    by_cases hi:i<pN.length+m
    ·rw[List.getElem_append_left (by simp[hi])];simp
    ·have bY:i=pN.length+m:=by simp at h2;omega
     subst bY
     rw[List.getElem_append_right (by simp)]
     have kY:¬(pN.length+m<pN.length):=by omega
     simp[branch,kY]
 apply Ck
 refine⟨branch,fun d=> ?_⟩
 have c9:D (bc (lu (d+1)))=true:=by
  rw[uJ d];exact lv d
 rw[rP (d+1)]at c9
 refine rd _ _ ?_ c9
 refine⟨List.ofFn (fun i:Fin (pN.length+1)=>branch (d+i.1)), ?_⟩
 apply List.ext_getElem
 ·simp;omega
 ·intro i h1 h2
  simp only[List.getElem_ofFn]
  by_cases hi:i<d
  ·rw[List.getElem_append_left (by simp[hi])];simp
  ·rw[List.getElem_append_right (by simp;omega)]
   simp only[List.length_ofFn,List.getElem_ofFn]
   congr 1;omega
lemma eC{af:ag D}
  (rd:lX fun s=>D s=true)
  (Ck:gs fun s=>D s=true)
  (bQ:ca af.c0):
  ∃N:ℕ,∀t≥N,3≤(bQ.dc t).1:=by
 classical
 obtain⟨Be,zK⟩:=nd rd Ck bQ
 have zL:∀t≥Be,2≤(bQ.dc t).1:=by
  intro t ht
  by_contra ef
  have Ex:(bQ.dc t).1=0∨(bQ.dc t).1=1:=by omega
  have aN:(af.au[(bQ.dc t).1]'(bQ.dc t).2).ab (ay bQ t) (ay bQ (t+1)):=
   dw bQ t
  have ip:=af.cq (bQ.dc t).1 (by omega) (bQ.dc t).2
  have js:(ay bQ (t+1)).1=af.eA:=by
   rcases Ex with h0 | h1
   ·have dS:af.au[(bQ.dc t).1]'(bQ.dc t).2=⟨af.bt af.cX,af.eA, .d0⟩:=by
     rw[ip];simp[h0,bW]
    rw[dS]at aN;exact aN.2.1
   ·have dS:af.au[(bQ.dc t).1]'(bQ.dc t).2=⟨af.bt af.cX,af.eA, .d0⟩:=by
     rw[ip];simp[h1,bW]
    rw[dS]at aN;exact aN.2.1
  exact zK (t+1) (by omega) js
 by_cases h2:∃t≥Be,(bQ.dc t).1=2
 ·obtain⟨a2,Dw,wV⟩:=h2
  refine⟨a2+1,fun t ht=> ?_⟩
  have yr:=zL t (by omega)
  suffices FI:(bQ.dc t).1≠2 by omega
  have tf:af.ah+5≤(ay bQ (a2+1)).1.1:=by
   have aN:(af.au[(bQ.dc a2).1]'(bQ.dc a2).2).ab (ay bQ a2) (ay bQ (a2+1)):=
    dw bQ a2
   have ip:=af.cq (bQ.dc a2).1 (by omega) (bQ.dc a2).2
   have dS:af.au[(bQ.dc a2).1]'(bQ.dc a2).2=⟨af.a5,af.a6, .d0⟩:=by
    rw[ip];simp[wV,bW]
   rw[dS]at aN
   simp[aN.2.1,a6]
  have zE:∀s,a2+1≤ s→af.ah+5≤(ay bQ s).1.1:=by
   intro s hs
   induction s with
   | zero=>omega
   | succ s ih=>
    by_cases ip:s+1=a2+1
    ·rw[ip];exact tf
    ·exact sZ (dw bQ s) (ih (by omega)) (zK (s+1) (by omega))
  intro Bf
  have aN:(af.au[(bQ.dc t).1]'(bQ.dc t).2).ab (ay bQ t) (ay bQ (t+1)):=
   dw bQ t
  have ip:=af.cq (bQ.dc t).1 (by omega) (bQ.dc t).2
  have dS:af.au[(bQ.dc t).1]'(bQ.dc t).2=⟨af.a5,af.a6, .d0⟩:=by
   rw[ip];simp[Bf,bW]
  rw[dS]at aN
  have qB:=zE t ht
  have:=congrArg Fin.val aN.1
  simp[a5]at this;omega
 ·push Not at h2
  refine⟨Be,fun t ht=> ?_⟩
  have yr:=zL t ht
  have FI:=h2 t ht
  omega
end ag
lemma kZ{D:List ℕ→Bool}
  (rd:lX fun s=>D s=true)
  (Ck:gs fun s=>D s=true)
  (af:ag D):
  Countable (ca af.c0):=by
 classical
 let Cm:ca af.c0→ℕ:=
  fun r=>Nat.find (ag.eC rd Ck r)
 have Dx:∀(r:ca af.c0) (t:ℕ),Cm r≤t→3≤(r.dc t).1:=
  fun r=>Nat.find_spec (ag.eC rd Ck r)
 let oK:ca af.c0→ei af.c0×List (Fin af.c0.ak.length):=
  fun r=>(r.dd 0,List.ofFn (fun i:Fin (Cm r)=>r.dc i.1))
 have eU:Function.Injective oK:=by
  intro dI ey dS
  rcases Prod.mk.inj dS with⟨ox,zM⟩
  have gC:Cm dI=Cm ey:=by
   have:=congrArg List.length zM
   simpa using this
  have yW:∀t<Cm dI,dI.dc t=ey.dc t:=by
   intro t ht
   have gE:=congrArg (fun l:List (Fin af.c0.ak.length)=>l[t]?) zM
   simp[ht,←gC]at gE
   exact gE
  have oy:∀t,dI.dd t=ey.dd t→dI.dc t=ey.dc t:=by
   intro t ua
   by_cases ef:t<Cm dI
   ·exact yW t ef
   ·have hg1:3≤(dI.dc t).1:=Dx dI t (by omega)
    have GD:3≤(ey.dc t).1:=Dx ey t (by omega)
    have tQ:(af.au[dI.dc t]).ab (dI.dd t) (dI.dd (t+1)):=dI.valid t
    have rQ:(af.au[ey.dc t]).ab (dI.dd t) (ey.dd (t+1)):=by
     rw[ua];exact ey.valid t
    by_cases yX:(dI.dd t).1=af.bt af.cX
    ·rcases af.dL tQ yX with⟨_,Ex,_⟩ | ⟨j,_,_,_,hs⟩
     ·omega
     ·exfalso;exact af.mx _ (List.getElem_mem j.2) hs.1.symm
    ·by_cases FJ:(dI.dd t).1=af.a5
     ·rcases af.eV tQ FJ with⟨h2,_⟩ | ⟨HU,_⟩
      ·omega
      ·rcases af.eV rQ FJ with⟨h2,_⟩ | ⟨HV,_⟩
       ·omega
       ·exact Fin.ext (HU.trans HV.symm)
     ·exact af.wy tQ rQ FJ yX
  have zN:∀t:ℕ,dI.dd t=ey.dd t∧dI.dc t=ey.dc t:=by
   intro t
   induction t with
   | zero=>exact⟨ox,oy 0 ox⟩
   | succ t ih=>
    have ua:dI.dd (t+1)=ey.dd (t+1):=by
     have tQ:=dI.valid t
     have rQ:=ey.valid t
     have pO:af.c0.ak[dI.dc t]=af.c0.ak[ey.dc t]:=
      congrArg (fun a:Fin af.c0.ak.length=>af.c0.ak[a]) ih.2
     rw[←ih.1,←pO]at rQ
     exact d3.fI tQ rQ
    exact⟨ua,oy (t+1) ua⟩
  cases dI;cases ey
  congr 1
  ·funext t;exact(zN t).1
  ·funext t;exact(zN t).2
 exact Function.Injective.countable eU
namespace ag
structure bm(M:ai)(Bg FK:ei M)where
 cb:ℕ
 dd:Fin (cb+1)→ei M
 dc:Fin cb→Fin M.ak.length
 dE:dd 0=Bg
 dx:dd (Fin.last cb)=FK
 valid:∀i:Fin cb,(M.ak[dc i]).ab (dd i.castSucc) (dd i.succ)
namespace bm
def single{M:ai}{c₁ c₂:ei M}
  (cG:Fin M.ak.length)(h:(M.ak[cG]).ab c₁ c₂):
  bm M c₁ c₂ where
 cb:=1
 dd:=fun i=>if i.1=0 then c₁ else c₂
 dc:=fun _=>cG
 dE:=rfl
 dx:=rfl
 valid:=fun i=>by
  have hi:i.1=0:=by omega
  simpa[hi]using h
def trans{M:ai}{c₁ c₂ ub:ei M}
  (dZ:bm M c₁ c₂)(gG:bm M c₂ ub):bm M c₁ ub where
 cb:=dZ.cb+gG.cb
 dd:=fun i=>
  if h:i.1<dZ.cb then dZ.dd ⟨i.1,by omega⟩
  else gG.dd ⟨i.1-dZ.cb,by omega⟩
 dc:=fun i=>
  if h:i.1<dZ.cb then dZ.dc ⟨i.1,h⟩
  else gG.dc ⟨i.1-dZ.cb,by omega⟩
 dE := by
  by_cases h:0<dZ.cb
  ·simp only[Fin.val_zero,h,↓reduceDIte]
   exact dZ.dE
  ·have hl:dZ.cb=0:=by omega
   simp only[Fin.val_zero,h,↓reduceDIte,Nat.zero_sub]
   have HW:c₁=c₂:=dZ.dE.symm.trans (by
       have:(0:Fin (dZ.cb+1))=Fin.last dZ.cb:=Fin.ext (by simp[hl])
       rw[this];exact dZ.dx)
   exact gG.dE.trans HW.symm
 dx:=by
  have kY:¬(dZ.cb+gG.cb<dZ.cb):=by omega
  simp only[Fin.val_last,kY,↓reduceDIte,Nat.add_sub_cancel_left]
  exact gG.dx
 valid:=fun i=>by
  by_cases h1:i.1<dZ.cb
  ·simp only[h1,↓reduceDIte,Fin.val_castSucc,Fin.val_succ]
   by_cases h2:i.1+1<dZ.cb
   ·simp only[h2,↓reduceDIte]
    exact dZ.valid ⟨i.1,h1⟩
   ·simp only[h2,↓reduceDIte]
    have bY:i.1+1=dZ.cb:=by omega
    have kV:i.1+1-dZ.cb=0:=by omega
    have q9:gG.dd ⟨i.1+1-dZ.cb,by omega⟩=dZ.dd (Fin.last dZ.cb):=by
     have:(⟨i.1+1-dZ.cb,by omega⟩:Fin (gG.cb+1))=0:=Fin.ext kV
     rw[this,gG.dE,dZ.dx]
    rw[q9]
    have hs:=dZ.valid ⟨i.1,h1⟩
    have i8:(⟨i.1,h1⟩:Fin dZ.cb).succ=Fin.last dZ.cb:=Fin.ext (by simp[bY])
    rwa[i8]at hs
  ·have h2:¬(i.1+1<dZ.cb):=by omega
   simp only[h1,h2,↓reduceDIte,Fin.val_castSucc,Fin.val_succ]
   have hs:=gG.valid ⟨i.1-dZ.cb,by omega⟩
   have bY:i.1+1-dZ.cb=(i.1-dZ.cb)+1:=by omega
   simpa[bY]using hs
lemma pP{M:ai}{c₁ c₂ ub:ei M}
  (dZ:bm M c₁ c₂)(gG:bm M c₂ ub)(kU:0<gG.cb):
  (dZ.trans gG).dc ⟨dZ.cb+gG.cb-1,by simp[trans];omega⟩=
    gG.dc ⟨gG.cb-1,by omega⟩:=by
 simp only[trans]
 have kY:¬(dZ.cb+gG.cb-1<dZ.cb):=by omega
 simp only[kY,↓reduceDIte]
 congr 1;apply Fin.ext;dsimp;omega
end bm
def cQ{D}(af:ag D)(k:ℕ)(hk:k<28):
  Fin af.c0.ak.length:=
 ⟨k,by change k<af.au.length;rw[af.bw];omega⟩
lemma b7{D}(af:ag D)(k:ℕ)(hk:k<28)
  {c₁ c₂:af.d1}
  (h:(af.bW[k]'(by rw[af.ba];exact hk)).ab c₁ c₂):
  (af.c0.ak[af.cQ k hk]).ab c₁ c₂:=by
 change(af.au[k]'(by rw[af.bw];omega)).ab c₁ c₂
 rw[af.cq k hk];exact h
def aM{D}(af:ag D)(v:Fin af.ah→ℕ):
  Fin af.ah→RegVal:=
 fun r=>RegVal.ray 0 (v r)
def tg {D} (af : ag D)
  (r:ℕ)(rK:1≤r)(gS:r<af.ah)
  (v:Fin af.ah→ℕ):
  bm af.c0 (af.aS r gS,af.aM v)
   (af.dk r,af.aM (Function.update v ⟨r,gS⟩ 0)):=by
 let rr:Fin af.ah:=⟨r,gS⟩
 suffices∀(n:ℕ) (w:Fin af.ah→ℕ),w rr=n→
   bm af.c0 (af.aS r gS,af.aM w)
    (af.dk r,af.aM (Function.update w rr 0))from
  this (v rr) v rfl
 intro n
 induction n with
 | zero=>
  intro w hw
  let cG:Fin af.c0.ak.length:=
   ⟨28+2*(r-1)+1,by change _<af.au.length;rw[af.bw];omega⟩
  refine bm.single cG ?_
  change(af.au[cG.1]'cG.2).ab _ _
  have gE:af.au[cG.1]'cG.2=⟨af.aS r gS,af.dk r, .aY rr⟩:=by
   have h1:=af.eK cG.1 (by dsimp[cG];omega) (by dsimp[cG];omega) cG.2
   have h2:=af.f0 (2*(r-1)+1) (by rw[bd];omega)
   have h3:af.bD[cG.1-28]'(by rw[bd];dsimp[cG];omega)=
     af.bD[2*(r-1)+1]'(by rw[bd];omega):=by
    congr 1;dsimp[cG];omega
   rw[h1,h3,h2]
   have kb:(2*(r-1)+1)/2+1=r:=by omega
   simp[kb,rr]
  rw[gE]
  refine⟨rfl,rfl, ?_, ?_⟩
  ·simp[aM,hw,RegVal.dP]
  ·funext j;simp only[aM]
   by_cases hj:j=rr
   ·subst hj;simp[hw]
   ·simp[Function.update_of_ne hj]
 | succ n ih=>
  intro w hw
  let cG:Fin af.c0.ak.length:=
   ⟨28+2*(r-1),by change _<af.au.length;rw[af.bw];omega⟩
  let w':=Function.update w rr n
  have aN:(af.c0.ak[cG]).ab (af.aS r gS,af.aM w)
    (af.aS r gS,af.aM w'):=by
   change(af.au[cG.1]'cG.2).ab _ _
   have gE:af.au[cG.1]'cG.2=⟨af.aS r gS,af.aS r gS, .gg rr⟩:=by
    have h1:=af.eK cG.1 (by dsimp[cG];omega) (by dsimp[cG];omega) cG.2
    have h2:=af.f0 (2*(r-1)) (by rw[bd];omega)
    have h3:af.bD[cG.1-28]'(by rw[bd];dsimp[cG];omega)=
            af.bD[2*(r-1)]'(by rw[bd];omega):=by
     congr 1;dsimp[cG];omega
    rw[h1,h3,h2]
    have Dy:r-1+1=r:=by omega
    simp[rr,Dy]
   rw[gE]
   refine⟨rfl,rfl, ?_,fun j hj=> ?_⟩
   ·simp[aM,w',hw,RegVal.dP]
   ·simp[aM,w',Function.update_of_ne hj]
  have iA:=ih w' (by simp[w'])
  have wW:Function.update w' rr 0=Function.update w rr 0:=by simp[w']
  rw[wW]at iA
  exact(bm.single cG aN).trans iA
def rR{D}(af:ag D)
  (r:ℕ)(rK:1≤r)(gS:r<af.ah)
  (v:Fin af.ah→ℕ):
  bm af.c0 (af.aS r gS,af.aM v)
   (af.bn,af.aM (fun j=>if j.1<r then v j else 0)):=by
 suffices∀(m r:ℕ) (rK:1≤r) (gS:r<af.ah) (_:af.ah-r=m)
   (v:Fin af.ah→ℕ),
   bm af.c0 (af.aS r gS,af.aM v)
    (af.bn,af.aM (fun j=>if j.1<r then v j else 0))from
  this (af.ah-r) r rK gS rfl v
 intro m
 induction m with
 | zero=>intro r _ gS hm;omega
 | succ m ih=>
  intro r rK gS hm v
  let s1:=af.tg r rK gS v
  by_cases dY:r+1<af.ah
  ·have hq:af.dk r=af.aS (r+1) dY:=by simp[dk,dY]
   let HX:bm af.c0 (af.aS r gS,af.aM v)
     (af.aS (r+1) dY,af.aM (Function.update v ⟨r,gS⟩ 0)):=hq▸s1
   let s2:=ih (r+1) (by omega) dY (by omega) (Function.update v ⟨r,gS⟩ 0)
   have dS:(fun j:Fin af.ah=>if j.1<r+1 then Function.update v ⟨r,gS⟩ 0 j else 0)=
     (fun j:Fin af.ah=>if j.1<r then v j else 0):=by
    funext j
    by_cases hj:j.1<r
    ·have dT:j.1<r+1:=by omega
     have dj:j≠⟨r,gS⟩:=fun h=>by have:=congrArg Fin.val h;dsimp at this;omega
     simp[hj,dT,Function.update_of_ne dj]
    ·by_cases Fu:j.1=r
     ·have fD:j=⟨r,gS⟩:=Fin.ext Fu
      subst fD;simp
     ·have kY:¬(j.1<r+1):=by omega
      simp[hj,kY]
   rw[dS]at s2
   exact HX.trans s2
  ·have hq:af.dk r=af.bn:=by simp[dk,dY]
   have dS:Function.update v ⟨r,gS⟩ 0=(fun j:Fin af.ah=>if j.1<r then v j else 0):=by
    funext j
    by_cases hj:j.1<r
    ·have dj:j≠⟨r,gS⟩:=fun h=>by have:=congrArg Fin.val h;dsimp at this;omega
     simp[hj,Function.update_of_ne dj]
    ·have fD:j=⟨r,gS⟩:=Fin.ext (by dsimp;have:=j.2;omega)
     subst fD;simp
   rw[hq,dS]at s1
   exact s1
def o2{D}(af:ag D)
  {st iP fi:Fin af.ao}{cY cB:Fin af.ah}
  (dj:cY≠cB)
  (pQ wX nf:ℕ)(ng:pQ<28)(uK:wX<28)(mQ:nf<28)
  (Bh:af.bW[pQ]'(by rw[af.ba];exact ng)=⟨st,iP, .gg cY⟩)
  (AQ:af.bW[wX]'(by rw[af.ba];exact uK)=⟨iP,st, .d2 cB⟩)
  (wY:af.bW[nf]'(by rw[af.ba];exact mQ)=⟨st,fi, .aY cY⟩)
  (n:ℕ)(v:Fin af.ah→ℕ)(uc:v cY=n):
  bm af.c0 (st,af.aM v)
   (fi,af.aM (Function.update (Function.update v cY 0) cB (v cB+n))):=by
 induction n generalizing v with
 | zero=>
  refine bm.single (af.cQ nf mQ) (af.b7 nf mQ ?_)
  rw[wY]
  refine⟨rfl,rfl, ?_, ?_⟩
  ·simp[aM,uc,RegVal.dP]
  ·funext j;simp only[aM]
   by_cases dT:j=cB
   ·subst dT;simp
   ·by_cases d8:j=cY
    ·subst d8;simp[Function.update_of_ne dT,uc]
    ·simp[Function.update_of_ne dT,Function.update_of_ne d8]
 | succ n ih=>
  let v1:=Function.update v cY n
  let v2:=Function.update v1 cB (v cB+1)
  have mz:(af.c0.ak[af.cQ pQ ng]).ab (st,af.aM v) (iP,af.aM v1):=by
   refine af.b7 pQ ng ?_
   rw[Bh]
   refine⟨rfl,rfl, ?_,fun j hj=> ?_⟩
   ·simp[aM,v1,uc,RegVal.dP]
   ·simp[aM,v1,Function.update_of_ne hj]
  have mM:(af.c0.ak[af.cQ wX uK]).ab (iP,af.aM v1) (st,af.aM v2):=by
   refine af.b7 wX uK ?_
   rw[AQ]
   refine⟨rfl,rfl, ?_⟩
   funext j
   by_cases hj:j=cB
   ·subst hj;simp[aM,v2,v1,Function.update_of_ne dj.symm,RegVal.succ]
   ·simp[aM,v2,Function.update_of_ne hj]
  have wF:v2 cY=n:=by simp[v2,v1,Function.update_of_ne dj]
  let tail:=ih v2 wF
  have dS:Function.update (Function.update v2 cY 0) cB (v2 cB+n)=
    Function.update (Function.update v cY 0) cB (v cB+(n+1)):=by
   funext j
   by_cases dT:j=cB
   ·subst dT;simp[v2];omega
   ·by_cases d8:j=cY
    ·subst d8;simp[Function.update_of_ne dT]
    ·simp[v2,v1,Function.update_of_ne dT,Function.update_of_ne d8]
  rw[dS]at tail
  exact((bm.single (af.cQ pQ ng) mz).trans
   (bm.single (af.cQ wX uK) mM)).trans tail
def wZ{D}(af:ag D)
  {st vv vw fi:Fin af.ao}{cY cB:Fin af.ah}
  (dj:cY≠cB)
  (pQ th ti nf:ℕ)
  (ng:pQ<28)(rS:th<28)(rT:ti<28)(mQ:nf<28)
  (Bh:af.bW[pQ]'(by rw[af.ba];exact ng)=⟨st,vv, .gg cY⟩)
  (Dz:af.bW[th]'(by rw[af.ba];exact rS)=⟨vv,vw, .d2 cB⟩)
  (DA:af.bW[ti]'(by rw[af.ba];exact rT)=⟨vw,st, .d2 cB⟩)
  (wY:af.bW[nf]'(by rw[af.ba];exact mQ)=⟨st,fi, .aY cY⟩)
  (n:ℕ)(v:Fin af.ah→ℕ)(uc:v cY=n):
  bm af.c0 (st,af.aM v)
   (fi,af.aM (Function.update (Function.update v cY 0) cB (v cB+2*n))):=by
 induction n generalizing v with
 | zero=>
  refine bm.single (af.cQ nf mQ) (af.b7 nf mQ ?_)
  rw[wY]
  refine⟨rfl,rfl, ?_, ?_⟩
  ·simp[aM,uc,RegVal.dP]
  ·funext j;simp only[aM]
   by_cases dT:j=cB
   ·subst dT;simp
   ·by_cases d8:j=cY
    ·subst d8;simp[Function.update_of_ne dT,uc]
    ·simp[Function.update_of_ne dT,Function.update_of_ne d8]
 | succ n ih=>
  let v1:=Function.update v cY n
  let v2:=Function.update v1 cB (v cB+1)
  let v3:=Function.update v2 cB (v cB+2)
  have mz:(af.c0.ak[af.cQ pQ ng]).ab (st,af.aM v) (vv,af.aM v1):=by
   refine af.b7 pQ ng ?_
   rw[Bh]
   refine⟨rfl,rfl, ?_,fun j hj=> ?_⟩
   ·simp[aM,v1,uc,RegVal.dP]
   ·simp[aM,v1,Function.update_of_ne hj]
  have mM:(af.c0.ak[af.cQ th rS]).ab (vv,af.aM v1) (vw,af.aM v2):=by
   refine af.b7 th rS ?_
   rw[Dz]
   refine⟨rfl,rfl, ?_⟩
   funext j
   by_cases hj:j=cB
   ·subst hj;simp[aM,v2,v1,Function.update_of_ne dj.symm,RegVal.succ]
   ·simp[aM,v2,Function.update_of_ne hj]
  have w7:(af.c0.ak[af.cQ ti rT]).ab (vw,af.aM v2) (st,af.aM v3):=by
   refine af.b7 ti rT ?_
   rw[DA]
   refine⟨rfl,rfl, ?_⟩
   funext j
   by_cases hj:j=cB
   ·subst hj;simp[aM,v3,v2,RegVal.succ]
   ·simp[aM,v3,Function.update_of_ne hj]
  have wH:v3 cY=n:=by simp[v3,v2,v1,Function.update_of_ne dj]
  let tail:=ih v3 wH
  have dS:Function.update (Function.update v3 cY 0) cB (v3 cB+2*n)=
    Function.update (Function.update v cY 0) cB (v cB+2*(n+1)):=by
   funext j
   by_cases dT:j=cB
   ·subst dT;simp[v3];omega
   ·by_cases d8:j=cY
    ·subst d8;simp[Function.update_of_ne dT]
    ·simp[v3,v2,v1,Function.update_of_ne dT,Function.update_of_ne d8]
  rw[dS]at tail
  exact(((bm.single (af.cQ pQ ng) mz).trans
   (bm.single (af.cQ th rS) mM)).trans
   (bm.single (af.cQ ti rT) w7)).trans tail
def ve{D}(af:ag D)(val:ℕ)(v:Fin af.ah→ℕ):
  bm af.c0 (af.a5,af.aM v)
   (af.a6,af.aM (Function.update v af.bP (v af.bP+val))):=by
 induction val generalizing v with
 | zero=>
  refine bm.single (af.cQ 2 (by omega)) (af.b7 2 (by omega) ?_)
  refine⟨rfl,rfl, ?_⟩
  funext j;by_cases hj:j=af.bP<;>simp[aM,hj]
 | succ val ih=>
  let v1:=Function.update v af.bP (v af.bP+1)
  have hs:(af.c0.ak[af.cQ 3 (by omega)]).ab
    (af.a5,af.aM v) (af.a5,af.aM v1):=by
   refine af.b7 3 (by omega) ?_
   refine⟨rfl,rfl, ?_⟩
   funext j
   by_cases hj:j=af.bP
   ·subst hj;simp[aM,v1,RegVal.succ]
   ·simp[aM,v1,Function.update_of_ne hj]
  let tail:=ih v1
  have dS:Function.update v1 af.bP (v1 af.bP+val)=
    Function.update v af.bP (v af.bP+(val+1)):=by
   funext j
   by_cases hj:j=af.bP
   ·subst hj;simp[v1];omega
   ·simp[v1,Function.update_of_ne hj]
  rw[dS]at tail
  exact(bm.single (af.cQ 3 (by omega)) hs).trans tail
def cr{D}(af:ag D)(a v:ℕ):Fin af.ah→ℕ:=
 fun j=>if j.1=0 then a else if j.1=1 then v else 0
def tj{D}(af:ag D)(v x:ℕ):
  bm af.c0 (af.aP,af.aM (af.cr x v))
   (af.bt af.ez,af.aM (af.cr (2^v*x) 0)):=by
 have dJ:=af.dJ
 induction v generalizing x with
 | zero=>
  refine bm.single (af.cQ 20 (by omega)) (af.b7 20 (by omega) ?_)
  refine⟨rfl,rfl, ?_, ?_⟩
  ·simp[aM,cr,bP,RegVal.dP]
  ·funext j;simp[aM,cr]
 | succ v ih=>
  have mz:(af.c0.ak[af.cQ 19 (by omega)]).ab
    (af.aP,af.aM (af.cr x (v+1)))
    (af.bk,af.aM (af.cr x v)):=by
   refine af.b7 19 (by omega) ?_
   refine⟨rfl,rfl, ?_,fun j hj=> ?_⟩
   ·simp[aM,cr,bP,RegVal.dP]
   ·have dT:j.1≠1:=fun h=>hj (Fin.ext h)
    simp[aM,cr,dT]
  let FL:=af.wZ
   (st:=af.bk) (vv:=af.b3) (vw:=af.b4) (fi:=af.aZ)
   (cY:=af.a9) (cB:=af.b5)
   (by intro h;have:=congrArg Fin.val h;simp[a9,b5]at this)
   21 22 23 24 (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
   x (af.cr x v) (by simp[cr,a9])
  let w1:=Function.update (Function.update (af.cr x v) af.a9 0) af.b5 (af.cr x v af.b5+2*x)
  let GF:=af.o2
   (st:=af.aZ) (iP:=af.bC) (fi:=af.aP)
   (cY:=af.b5) (cB:=af.a9)
   (by intro h;have:=congrArg Fin.val h;simp[b5,a9]at this)
   25 26 27 (by omega) (by omega) (by omega) rfl rfl rfl
   (2*x) w1 (by simp[w1,cr,b5])
  have dS:Function.update (Function.update w1 af.b5 0) af.a9 (w1 af.a9+2*x)=
    af.cr (2*x) v:=by
   funext j
   by_cases ow:j.1=0
   ·have fD:j=af.a9:=Fin.ext ow
    subst fD;simp[w1,cr,a9,b5]
   ·have tP:j≠af.a9:=fun h=>ow (congrArg Fin.val h)
    by_cases d8:j.1=2
    ·have fD:j=af.b5:=Fin.ext d8
     rw[Function.update_of_ne tP,fD,Function.update_self]
     simp[cr,b5]
    ·have A9:j≠af.b5:=fun h=>d8 (congrArg Fin.val h)
     simp[w1,Function.update_of_ne tP,Function.update_of_ne A9,cr,ow]
  rw[dS]at GF
  let zO:=ih (2*x)
  have FM:2^v*(2*x)=2^(v+1)*x:=by rw[pow_succ];ring
  rw[FM]at zO
  exact((bm.single (af.cQ 19 (by omega)) mz).trans FL).trans (GF.trans zO)
private structure tk{D}(af:ag D)
  (a v:ℕ)(ly:Fin af.ah→ℕ)where
 gH:Fin af.ah→ℕ
 EA:bm af.c0 (af.eA,af.aM ly) (af.eA,af.aM gH)
 DB:gH af.a9=cH a v
 nh:0<EA.cb
 ni:EA.dc ⟨EA.cb-1,by omega⟩=af.cQ 0 (by omega)
private noncomputable def jx{D}(af:ag D)
  (a v:ℕ)(hD:D (bc (cH a v))=true)
  (ly:Fin af.ah→ℕ)(hA:ly af.a9=a):
  af.tk a v ly:=by
 have dJ:=af.dJ
 let s0:bm af.c0 (af.eA,af.aM ly) (af.aS 1 (by omega),af.aM ly):=
  bm.single (af.cQ 4 (by omega)) (af.b7 4 (by omega) ⟨rfl,rfl,rfl⟩)
 let s1:=af.rR 1 (by omega) (by omega) ly
 have FN:(fun j:Fin af.ah=>if j.1<1 then ly j else 0)=af.cr a 0:=by
  funext j
  by_cases ow:j.1=0
  ·have fD:j=af.a9:=Fin.ext ow
   rw[fD,hA];simp[cr,a9]
  ·have kY:¬(j.1<1):=by omega
   simp[kY,cr,ow]
 rw[FN]at s1
 let s2:=af.o2
  (st:=af.bn) (iP:=af.bz) (fi:=af.bF)
  (cY:=af.a9) (cB:=af.bP)
  (by intro h;have:=congrArg Fin.val h;simp[a9,bP]at this)
  5 6 7 (by omega) (by omega) (by omega) rfl rfl rfl
  a (af.cr a 0) (by simp[cr,a9])
 have FO:Function.update (Function.update (af.cr a 0) af.a9 0) af.bP
   (af.cr a 0 af.bP+a)=af.cr 0 a:=by
  funext j
  by_cases dT:j.1=1
  ·have fD:j=af.bP:=Fin.ext dT;subst fD;simp[cr,bP]
  ·have x2:j≠af.bP:=fun h=>dT (congrArg Fin.val h)
   by_cases ow:j.1=0
   ·have fD:j=af.a9:=Fin.ext ow
    rw[Function.update_of_ne x2,fD,Function.update_self];simp[cr,a9]
   ·have tP:j≠af.a9:=fun h=>ow (congrArg Fin.val h)
    simp[Function.update_of_ne x2,Function.update_of_ne tP,cr,ow,dT]
 rw[FO]at s2
 let s3:=af.o2
  (st:=af.bF) (iP:=af.bA) (fi:=af.a5)
  (cY:=af.bP) (cB:=af.a9)
  (by intro h;have:=congrArg Fin.val h;simp[bP,a9]at this)
  8 9 10 (by omega) (by omega) (by omega) rfl rfl rfl
  a (af.cr 0 a) (by simp[cr,bP])
 have FQ:Function.update (Function.update (af.cr 0 a) af.bP 0) af.a9
   (af.cr 0 a af.a9+a)=af.cr a 0:=by
  funext j
  by_cases ow:j.1=0
  ·have fD:j=af.a9:=Fin.ext ow;subst fD;simp[cr,a9]
  ·have tP:j≠af.a9:=fun h=>ow (congrArg Fin.val h)
   by_cases dT:j.1=1
   ·have fD:j=af.bP:=Fin.ext dT
    rw[Function.update_of_ne tP,fD,Function.update_self];simp[cr,bP]
   ·have x2:j≠af.bP:=fun h=>dT (congrArg Fin.val h)
    simp[Function.update_of_ne tP,Function.update_of_ne x2,cr,ow,dT]
 rw[FQ]at s3
 let s4:=af.ve v (af.cr a 0)
 have FR:Function.update (af.cr a 0) af.bP (af.cr a 0 af.bP+v)=
   af.cr a v:=by
  funext j
  by_cases dT:j.1=1
  ·have fD:j=af.bP:=Fin.ext dT;subst fD;simp[cr,bP]
  ·have x2:j≠af.bP:=fun h=>dT (congrArg Fin.val h)
   simp[Function.update_of_ne x2,cr,dT]
 rw[FR]at s4
 let s5:=af.wZ
  (st:=af.a6) (vv:=af.bZ) (vw:=af.b0) (fi:=af.ck)
  (cY:=af.a9) (cB:=af.b5)
  (by intro h;have:=congrArg Fin.val h;simp[a9,b5]at this)
  11 12 13 14 (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
  a (af.cr a v) (by simp[cr,a9])
 let w5:=Function.update (Function.update (af.cr a v) af.a9 0) af.b5
  (af.cr a v af.b5+2*a)
 let w6:=Function.update w5 af.b5 (2*a+1)
 let s6:bm af.c0 (af.ck,af.aM w5) (af.a3,af.aM w6):=
  bm.single (af.cQ 15 (by omega)) (af.b7 15 (by omega) ⟨rfl,rfl,by
   funext j
   by_cases hj:j=af.b5
   ·subst hj;simp[aM,w6,w5,cr,b5,RegVal.succ]
   ·simp[aM,w6,Function.update_of_ne hj]⟩)
 let s7:=af.o2
  (st:=af.a3) (iP:=af.bB) (fi:=af.aP)
  (cY:=af.b5) (cB:=af.a9)
  (by intro h;have:=congrArg Fin.val h;simp[b5,a9]at this)
  16 17 18 (by omega) (by omega) (by omega) rfl rfl rfl
  (2*a+1) w6 (by simp[w6])
 have FT:Function.update (Function.update w6 af.b5 0) af.a9 (w6 af.a9+(2*a+1))=
   af.cr (2*a+1) v:=by
  funext j
  by_cases ow:j.1=0
  ·have fD:j=af.a9:=Fin.ext ow
   subst fD;simp[w6,w5,cr,a9,b5]
  ·have tP:j≠af.a9:=fun h=>ow (congrArg Fin.val h)
   by_cases d8:j.1=2
   ·have fD:j=af.b5:=Fin.ext d8
    rw[Function.update_of_ne tP,fD,Function.update_self]
    simp[cr,b5]
   ·have A9:j≠af.b5:=fun h=>d8 (congrArg Fin.val h)
    simp[w6,w5,Function.update_of_ne tP,Function.update_of_ne A9,cr,ow]
 rw[FT]at s7
 let s8:=af.tj v (2*a+1)
 have ot:=af.m2 (cH a v) hD
 let dW:=Classical.choose ot
 let w8:=Classical.choose_spec ot
 let ct:=Classical.choose w8
 let w9:=Classical.choose_spec w8
 let ej:=Classical.choose w9
 have mR:=Classical.choose_spec w9
 let gH:Fin af.ah→ℕ:=fun r=>Classical.choose (mR.2.2.2.1 r)
 have oz:(ct (Fin.last dW)).2=af.aM gH:=by
  funext r;exact Classical.choose_spec (mR.2.2.2.1 r)
 have ud:gH af.a9=cH a v:=by
  have h1:af.aM gH af.a9=RegVal.ray 0 (cH a v):=by
   rw[←oz];exact mR.2.2.2.2
  exact(RegVal.ray.inj h1).2
 have xb:af.aM (af.cr (2^v*(2*a+1)) 0)=
   (fun r:Fin af.ah=>RegVal.ray 0 (if r.1=0 then cH a v else 0)):=by
  funext r
  by_cases vf:r.1=0<;>simp[aM,cr,cH,vf]
 let s9:bm af.c0
   (af.bt af.ez,af.aM (af.cr (2^v*(2*a+1)) 0))
   (af.bt af.cX,af.aM gH):=
  { cb := dW
    dd:=fun i=>(af.bt (ct i).1,(ct i).2)
    dc:=fun i=>⟨28+2*(af.ah-1)+(ej i).1,by
     change _<af.au.length;rw[af.bw];have:=(ej i).2;omega⟩
    dE:=by
     apply Prod.ext
     ·change af.bt (ct 0).1=af.bt af.ez
      congr 1;exact congrArg Prod.fst mR.2.1
     ·change(ct 0).2=af.aM (af.cr (2^v*(2*a+1)) 0)
      rw[xb];exact congrArg Prod.snd mR.2.1
    dx:=by
     apply Prod.ext
     ·dsimp;rw[mR.2.2.1]
     ·dsimp;exact oz
    valid:=fun i=>by
     change(af.au[28+2*(af.ah-1)+(ej i).1]'(by
      rw[af.bw];have:=(ej i).2;omega)).ab _ _
     have gE:=af.gD (28+2*(af.ah-1)+(ej i).1)
      (by omega) (by rw[af.bw];have:=(ej i).2;omega)
     dsimp only at gE⊢
     rw[gE]
     have hs:=mR.1 i
     have dB:28+2*(af.ah-1)+(ej i).1-(28+2*(af.ah-1))=
          (ej i).1:=by omega
     refine⟨?_, ?_, ?_⟩
     ·dsimp;congr 1;simpa[dB]using hs.1
     ·dsimp;congr 1;simpa[dB]using hs.2.1
     ·simpa[dB]using hs.2.2}
 let EB:bm af.c0 (af.bt af.cX,af.aM gH) (af.eA,af.aM gH):=
  bm.single (af.cQ 0 (by omega)) (af.b7 0 (by omega) ⟨rfl,rfl,rfl⟩)
 let uL:=((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9
 let zP:=uL.trans EB
 refine⟨gH,zP,ud,by simp[zP,bm.trans,EB,bm.single], ?_⟩
 exact bm.pP uL EB (by simp[EB,bm.single])
private noncomputable def qM{M:ai}
  (C:ℕ→ei M)
  (S:∀m,bm M (C m) (C (m+1)))
  (nh:∀m,0<(S m).cb):
  {r:ca M//∃pR:ℕ→ℕ,StrictMono pR∧
     ∀m,r.dc (pR m)=(S m).dc ⟨(S m).cb-1,by have:=nh m;omega⟩}:=by
 classical
 let bl:ℕ→ℕ:=Nat.rec 0 (fun m te=>te+(S m).cb)
 have d6:∀m,bl (m+1)=bl m+(S m).cb:=fun _=>rfl
 have vg:∀m,m≤bl m:=by
  intro m;induction m with
  | zero=>exact le_rfl
  | succ m ih=>rw[d6];have:=nh m;omega
 have tl:StrictMono bl:=by
  refine strictMono_nat_of_lt_succ (fun m=> ?_)
  rw[d6];have:=nh m;omega
 have o0:∀t:ℕ,∃m,t<bl (m+1):=
  fun t=>⟨t,by have:=vg (t+1);omega⟩
 let cu:ℕ→ℕ:=fun t=>Nat.find (o0 t)
 have uM:∀t,t<bl (cu t+1):=fun t=>Nat.find_spec (o0 t)
 have uN:∀t,bl (cu t)≤t:=by
  intro t
  cases hm:cu t with
  | zero=>exact Nat.zero_le _
  | succ m=>
   by_contra ef
   push Not at ef
   exact Nat.find_min (o0 t) (show m<cu t by omega) ef
 have hseg_unique:∀t m,bl m≤t→t<bl (m+1)→cu t=m:=by
  intro t m h1 h2
  have oq:cu t≤ m:=Nat.find_min' (o0 t) h2
  by_contra dj
  have ef:cu t+1≤ m:=by omega
  have hsm:bl (cu t+1)≤bl m:=tl.monotone ef
  have:=uM t
  omega
 have hidx_lt:∀t,t-bl (cu t)<(S (cu t)).cb:=by
  intro t
  have h1:=uN t
  have h2:=uM t
  rw[d6]at h2
  omega
 let r:ca M:=
  { dd := fun t => (S (cu t)).dd ⟨t - bl (cu t), Nat.lt_succ_of_lt (hidx_lt t)⟩
    dc:=fun t=>(S (cu t)).dc ⟨t-bl (cu t),hidx_lt t⟩
    valid:=fun t=>by
     have qB:bl (cu t)≤t:=uN t
     have hk:t-bl (cu t)<(S (cu t)).cb:=hidx_lt t
     have EC:=d6 (cu t)
     have hv:=(S (cu t)).valid ⟨t-bl (cu t),hk⟩
     by_cases fR:t+1<bl (cu t+1)
     ·have xc:cu (t+1)=cu t:=hseg_unique (t+1) (cu t) (by omega) fR
      have tn:(S (cu (t+1))).dd ⟨t+1-bl (cu (t+1)),Nat.lt_succ_of_lt (hidx_lt (t+1))⟩=
           (S (cu t)).dd ((⟨t-bl (cu t),hk⟩:Fin (S (cu t)).cb)).succ:=by
          generalize tp:(⟨t+1-bl (cu (t+1)),Nat.lt_succ_of_lt (hidx_lt (t+1))⟩:
           Fin ((S (cu (t+1))).cb+1))=tq
          have dA:tq.1=t+1-bl (cu (t+1)):=by rw[←tp]
          clear tp
          revert tq dA
          rw[xc]
          intro tq dA
          congr 1;apply Fin.ext;dsimp;omega
      rw[tn];exact hv
     ·have xd:t+1=bl (cu t+1):=by omega
      have xc:cu (t+1)=cu t+1:=
          hseg_unique (t+1) (cu t+1) (by omega)
           (by rw[xd,d6 (cu t+1)];have:=nh (cu t+1);omega)
      have tn:(S (cu (t+1))).dd ⟨t+1-bl (cu (t+1)),Nat.lt_succ_of_lt (hidx_lt (t+1))⟩=
           (S (cu t)).dd (Fin.last (S (cu t)).cb):=by
          generalize tp:(⟨t+1-bl (cu (t+1)),Nat.lt_succ_of_lt (hidx_lt (t+1))⟩:
           Fin ((S (cu (t+1))).cb+1))=tq
          have dA:tq.1=t+1-bl (cu (t+1)):=by rw[←tp]
          clear tp
          revert tq dA
          rw[xc]
          intro tq dA
          have h0:tq=0:=Fin.ext (by simp[dA,xd])
          rw[h0,(S (cu t+1)).dE,(S (cu t)).dx]
      have vh:(⟨t-bl (cu t),hk⟩:Fin (S (cu t)).cb).succ=
           Fin.last (S (cu t)).cb:=
          Fin.ext (by dsimp;omega)
      rw[tn,←vh]
      exact hv}
 refine⟨r,fun m=>bl (m+1)-1, ?_,fun m=> ?_⟩
 ·refine strictMono_nat_of_lt_succ (fun m=> ?_)
  have h1:=nh m;have h2:=nh (m+1)
  rw[d6 (m+1),d6 m];omega
 ·have hm:cu (bl (m+1)-1)=m:=by
   apply hseg_unique
   ·rw[d6];have:=nh m;omega
   ·rw[d6];have:=nh m;omega
  dsimp[r]
  generalize m0:(⟨bl (m+1)-1-bl (cu (bl (m+1)-1)),
    hidx_lt (bl (m+1)-1)⟩:Fin (S (cu (bl (m+1)-1))).cb)=Bi
  have dA:Bi.1=bl (m+1)-1-bl (cu (bl (m+1)-1)):=by
   rw[←m0]
  clear m0
  revert Bi dA
  rw[hm]
  intro Bi dA
  congr 1;apply Fin.ext;dsimp
  rw[dA,d6];have:=nh m;omega
end ag
lemma n4 {D : List ℕ → Bool}
  (yY:nU fun s=>D s=true)
  (af:ag D):
  ∃ue:(ℕ→Bool)→ca af.c0,
   Function.Injective (fun β=>(ue β).dc):=by
 classical
 rcases yY with⟨f,hf⟩
 let lu:ℕ→ℕ:=Nat.rec 0 (fun m te=>cH te (f m))
 have rP:∀m,bc (lu m)=List.ofFn (fun i:Fin m=>f i.1):=by
  intro m
  induction m with
  | zero=>simpa[lu]using pd
  | succ m ih=>
   show bc (cH (lu m) (f m))=List.ofFn (fun i:Fin (m+1)=>f i.1)
   rw[jT,ih]
   apply List.ext_getElem
   ·simp
   ·intro i h1 h2
    simp only[List.getElem_ofFn]
    by_cases hi:i< m
    ·rw[List.getElem_append_left (by simp[hi])];simp
    ·have bY:i=m:=by simp at h2;omega
     subst bY
     rw[List.getElem_append_right (by simp)];simp
 have lv:∀m,D (bc (cH (lu m) (f m)))=true:=by
  intro m
  have:cH (lu m) (f m)=lu (m+1):=rfl
  rw[this,rP (m+1)]
  exact hf (m+1)
 let kh:∀m:ℕ,{FU:Fin af.ah→ℕ//FU af.a9=lu m}:=
  Nat.rec ⟨fun _=>0,rfl⟩ fun m te=>
   let GG:=af.jx (lu m) (f m) (lv m) te.1 te.2
   ⟨GG.gH,GG.DB⟩
 let C:ℕ→ei af.c0:=fun m=>(af.eA,af.aM (kh m).1)
 let S:∀m,ag.bm af.c0 (C m) (C (m+1)):=fun m=>
  (af.jx (lu m) (f m) (lv m) (kh m).1 (kh m).2).EA
 have nh:∀m,0<(S m).cb:=fun m=>
  (af.jx (lu m) (f m) (lv m) (kh m).1 (kh m).2).nh
 have ni:∀m,(S m).dc ⟨(S m).cb-1,by have:=nh m;omega⟩=
   af.cQ 0 (by omega):=fun m=>
  (af.jx (lu m) (f m) (lv m) (kh m).1 (kh m).2).ni
 obtain⟨iY,pR,ts,pS⟩:=ag.qM C S nh
 let tu:Fin af.c0.ak.length:=af.cQ 0 (by omega)
 let yZ:Fin af.c0.ak.length:=af.cQ 1 (by omega)
 have Bj:af.c0.ak[yZ]=af.c0.ak[tu]:=by
  change af.au[1]'(by rw[af.bw];omega)=
   af.au[0]'(by rw[af.bw];omega)
  rw[af.cq 1 (by omega),af.cq 0 (by omega)]
  rfl
 let ue:(ℕ→Bool)→ca af.c0:=fun β=>
  { dd := iY.dd
    dc:=fun t=>
     if h:∃m,t=pR m then
      if β (Classical.choose h)then yZ else tu
     else
      iY.dc t
    valid:=fun t=>by
     split_ifs with h hβ
     ·have hm:=Classical.choose_spec h
      have ip:=iY.valid t
      have y1:iY.dc t=tu:=by
          rw[hm,pS,ni]
      have pO:af.c0.ak[tu]=af.c0.ak[iY.dc t]:=
          congrArg (fun a:Fin af.c0.ak.length=>af.c0.ak[a]) y1.symm
      rw[Bj,pO]
      exact ip
     ·have hm:=Classical.choose_spec h
      have ip:=iY.valid t
      have y1:iY.dc t=tu:=by
          rw[hm,pS,ni]
      have pO:af.c0.ak[tu]=af.c0.ak[iY.dc t]:=
          congrArg (fun a:Fin af.c0.ak.length=>af.c0.ak[a]) y1.symm
      rw[pO]
      exact ip
     ·exact iY.valid t}
 refine⟨ue,fun DC DD dS=> ?_⟩
 funext m
 have ED:=congrFun dS (pR m)
 have o0:∃k,pR m=pR k:=⟨m,rfl⟩
 have Ci:Classical.choose o0=m:=ts.injective (Classical.choose_spec o0).symm
 dsimp[ue]at ED
 simp only[o0,↓reduceDIte,Ci]at ED
 cases h1:DC m<;>cases h2:DD m
 ·rfl
 ·simp[h1,h2,tu,yZ,ag.cQ]at ED
 ·simp[h1,h2,tu,yZ,ag.cQ]at ED
 ·rfl
end ds
end
section
namespace ds
def aA.aJ{R:ℕ}:aA R→ℕ×ℕ
 | .d2 r=>(0,r.1)
 | .gg r=>(1,r.1)
 | .aY r=>(2,r.1)
 | .d0=>(3,0)
def ai.aJ(M:ai):ℕ×ℕ×List (ℕ×ℕ×ℕ×ℕ):=
 (M.bH,M.ah,
   M.ak.map fun a=>(a.fC.1,a.q3.1,a.op.aJ.1,a.op.aJ.2))
section a4
inductive cJ (Q:Type) (R:ℕ) where
 | halt
 | d0 (next:Q)
 | d2 (r:Fin R) (next:Q)
 | branch (r:Fin R) (GH:Q) (FV:Q)
structure a4(Q:Type)(R:ℕ)where
 pT:Q→cJ Q R
def a4.step{Q:Type}{R:ℕ}(M:a4 Q R)(c:Q×(Fin R→ℕ)):
  Option (Q×(Fin R→ℕ)):=
 match M.pT c.1 with
 | .halt=>none
 | .d0 q'=>some (q',c.2)
 | .d2 r q'=>some (q',Function.update c.2 r (c.2 r+1))
 | .branch r tv oA=>
  if c.2 r=0 then some (oA,c.2)
  else some (tv,Function.update c.2 r (c.2 r-1))
def aX{R:ℕ}(aW:Fin R→ℕ)(v:Fin R→ℕ):Fin R→RegVal:=
 fun r=>RegVal.ray (aW r) (v r)
def cJ.cv{Q:Type}{N R:ℕ}(e:Q≃Fin N)(fC:Fin N):
  cJ Q R→List (d3 N R)
 | .halt=>[]
 | .d0 q'=>[⟨fC,e q', .d0⟩]
 | .d2 r q'=>[⟨fC,e q', .d2 r⟩]
 | .branch r tv oA=>[⟨fC,e tv, .gg r⟩,⟨fC,e oA, .aY r⟩]
def a4.aQ{Q:Type}{N R:ℕ}(M:a4 Q R)(e:Q≃Fin N):
  List (d3 N R):=
 (List.finRange N).flatMap fun fC=>(M.pT (e.symm fC)).cv e fC
lemma ki{Q:Type}{N R:ℕ}(e:Q≃Fin N)(fC:Fin N)
  (Bk:cJ Q R){a:d3 N R}(ha:a∈Bk.cv e fC):
  a.fC=fC:=by
 cases Bk<;>simp[cJ.cv]at ha
 ·subst ha;rfl
 ·subst ha;rfl
 ·rcases ha with rfl | rfl<;>rfl
lemma rU{Q:Type}{N R:ℕ}(e:Q≃Fin N)(fC:Fin N)
  (Bk:cJ Q R)(i j:Fin (Bk.cv e fC).length)
  (c c₁ c₂:Fin N×(Fin R→RegVal))
  (h1:((Bk.cv e fC)[i]).ab c c₁)
  (h2:((Bk.cv e fC)[j]).ab c c₂):
  i=j:=by
 cases Bk with
 | halt=>exact Fin.elim0 (by simpa[cJ.cv]using i)
 | d0 q'=>
  have hi:i.1=0:=by have:=i.2;simp[cJ.cv]at this;omega
  have hj:j.1=0:=by have:=j.2;simp[cJ.cv]at this;omega
  exact Fin.ext (hi.trans hj.symm)
 | d2 r q'=>
  have hi:i.1=0:=by have:=i.2;simp[cJ.cv]at this;omega
  have hj:j.1=0:=by have:=j.2;simp[cJ.cv]at this;omega
  exact Fin.ext (hi.trans hj.symm)
 | branch r tv oA=>
  rcases i with⟨iv,Cn⟩
  rcases j with⟨jv,Cg⟩
  simp only[cJ.cv,List.length_cons,List.length_nil]at Cn Cg
  have hi:iv=0∨iv=1:=by omega
  have hj:jv=0∨jv=1:=by omega
  rcases hi with rfl | rfl<;>rcases hj with rfl | rfl
  ·rfl
  ·exfalso
   simp only[cJ.cv]at h1 h2
   dsimp[d3.ab,aA.ab]at h1 h2
   rw[h2.2.2.1]at h1;simp at h1
  ·exfalso
   simp only[cJ.cv]at h1 h2
   dsimp[d3.ab,aA.ab]at h1 h2
   rw[h1.2.2.1]at h2;simp at h2
  ·rfl
lemma oO{N R:ℕ}(L:List (Fin N))(rV:L.Nodup)
  (f:Fin N→List (d3 N R))
  (je:∀fC∈L,∀a∈f fC,a.fC=fC)
  (DE:∀fC∈L,∀(i j:Fin (f fC).length) (c c₁ c₂:Fin N×(Fin R→RegVal)),
    ((f fC)[i]).ab c c₁→((f fC)[j]).ab c c₂→i=j):
  ∀(i j:Fin (L.flatMap f).length) (c c₁ c₂:Fin N×(Fin R→RegVal)),
   ((L.flatMap f)[i]).ab c c₁→((L.flatMap f)[j]).ab c c₂→i=j:=by
 induction L with
 | nil=>
  intro i;exact Fin.elim0 (by simpa using i)
 | cons a t ih=>
  rw[List.nodup_cons]at rV
  intro i j c c₁ c₂ h1 h2
  have sY:(a::t).flatMap f=f a++t.flatMap f:=List.flatMap_cons
  have kW:i.1<(f a++t.flatMap f).length:=by rw[←sY];exact i.2
  have dT:j.1<(f a++t.flatMap f).length:=by rw[←sY];exact j.2
  have tQ:((f a++t.flatMap f)[i.1]'kW).ab c c₁:=by
   have dS:(f a++t.flatMap f)[i.1]'kW=((a::t).flatMap f)[i]:=by
    simp only[List.flatMap_cons];rfl
   rw[dS];exact h1
  have rQ:((f a++t.flatMap f)[j.1]'dT).ab c c₂:=by
   have dS:(f a++t.flatMap f)[j.1]'dT=((a::t).flatMap f)[j]:=by
    simp only[List.flatMap_cons];rfl
   rw[dS];exact h2
  by_cases EE:i.1<(f a).length<;>by_cases EG:j.1<(f a).length
  ·rw[List.getElem_append_left EE]at tQ
   rw[List.getElem_append_left EG]at rQ
   have dS:=DE a (by simp) ⟨i.1,EE⟩ ⟨j.1,EG⟩ c c₁ c₂ tQ rQ
   exact Fin.ext (by simpa using congrArg Fin.val dS)
  ·exfalso
   rw[List.getElem_append_left EE]at tQ
   rw[List.getElem_append_right (by omega)]at rQ
   have mz:c.1=a:=tQ.1.trans (je a (by simp) _ (List.getElem_mem EE))
   have c9:(t.flatMap f)[j.1-(f a).length]'(by rw[List.length_append]at dT;omega)∈
     t.flatMap f:=List.getElem_mem _
   rw[List.mem_flatMap]at c9
   rcases c9 with⟨b,y1,Am⟩
   have mM:c.1=b:=rQ.1.trans (je b (by simp[y1]) _ Am)
   have fL:a=b:=mz.symm.trans mM
   subst fL;exact rV.1 y1
  ·exfalso
   rw[List.getElem_append_right (by omega)]at tQ
   rw[List.getElem_append_left EG]at rQ
   have mM:c.1=a:=rQ.1.trans (je a (by simp) _ (List.getElem_mem EG))
   have c9:(t.flatMap f)[i.1-(f a).length]'(by rw[List.length_append]at kW;omega)∈
     t.flatMap f:=List.getElem_mem _
   rw[List.mem_flatMap]at c9
   rcases c9 with⟨b,y1,Am⟩
   have mz:c.1=b:=tQ.1.trans (je b (by simp[y1]) _ Am)
   have fL:a=b:=mM.symm.trans mz
   subst fL;exact rV.1 y1
  ·rw[List.getElem_append_right (by omega)]at tQ
   rw[List.getElem_append_right (by omega)]at rQ
   have Cn:i.1-(f a).length<(t.flatMap f).length:=by rw[List.length_append]at kW;omega
   have Cg:j.1-(f a).length<(t.flatMap f).length:=by rw[List.length_append]at dT;omega
   have dS:=ih rV.2
    (fun fC hs=>je fC (by simp[hs]))
    (fun fC hs=>DE fC (by simp[hs]))
    ⟨i.1-(f a).length,Cn⟩ ⟨j.1-(f a).length,Cg⟩ c c₁ c₂ tQ rQ
   have dA:=congrArg Fin.val dS
   dsimp at dA
   exact Fin.ext (by omega)
lemma a4.nj{Q:Type}{N R:ℕ}(M:a4 Q R)(e:Q≃Fin N):
  ∀(i j:Fin (M.aQ e).length) (c c₁ c₂:Fin N×(Fin R→RegVal)),
   ((M.aQ e)[i]).ab c c₁→((M.aQ e)[j]).ab c c₂→i=j:=
 oO (List.finRange N) (List.nodup_finRange N)
  (fun fC=>(M.pT (e.symm fC)).cv e fC)
  (fun fC _ _ ha=>ki e fC _ ha)
  (fun fC _=>rU e fC _)
lemma a4.lz{Q:Type}{N R:ℕ}(M:a4 Q R)(e:Q≃Fin N)
  {q:Q}(DF:M.pT q= .halt):
  ∀a∈M.aQ e,a.fC≠e q:=by
 intro a ha je
 unfold aQ at ha
 rw[List.mem_flatMap]at ha
 rcases ha with⟨fC,_,c9⟩
 have h1:a.fC=fC:=ki e fC _ c9
 have h2:fC=e q:=h1.symm.trans je
 subst h2
 simp[DF,cJ.cv]at c9
lemma a4.kj{Q:Type}{N R:ℕ}(M:a4 Q R)(e:Q≃Fin N)
  (aW:Fin R→ℕ){q q':Q}{v v':Fin R→ℕ}
  (aN:M.step (q,v)=some (q',v')):
  ∃cG:Fin (M.aQ e).length,
   ((M.aQ e)[cG]).ab (e q,aX aW v) (e q',aX aW v'):=by
 have o3:∀a:d3 N R,a∈(M.pT q).cv e (e q)→
   a.ab (e q,aX aW v) (e q',aX aW v')→
   ∃cG:Fin (M.aQ e).length,
    ((M.aQ e)[cG]).ab (e q,aX aW v) (e q',aX aW v'):=by
  intro a ha hv
  have EH:a∈M.aQ e:=by
   unfold aQ
   rw[List.mem_flatMap]
   refine⟨e q,List.mem_finRange _, ?_⟩
   simpa using ha
  rw[List.mem_iff_getElem]at EH
  rcases EH with⟨k,hk,gE⟩
  exact⟨⟨k,hk⟩,by simpa[gE]using hv⟩
 dsimp only[a4.step]at aN
 cases hp:M.pT q with
 | halt=>rw[hp]at aN;simp at aN
 | d0 pU=>
  rw[hp]at aN;simp at aN;rcases aN with⟨rfl,rfl⟩
  exact o3 ⟨e q,e pU, .d0⟩ (by simp[hp,cJ.cv]) ⟨rfl,rfl,rfl⟩
 | d2 r pU=>
  rw[hp]at aN;simp at aN;rcases aN with⟨rfl,rfl⟩
  refine o3 ⟨e q,e pU, .d2 r⟩ (by simp[hp,cJ.cv]) ⟨rfl,rfl, ?_⟩
  funext j
  by_cases hj:j=r
  ·subst hj;simp[aX,RegVal.succ]
  ·simp[aX,Function.update_of_ne hj]
 | branch r tv oA=>
  rw[hp]at aN
  by_cases hz:v r=0
  ·simp[hz]at aN;rcases aN with⟨rfl,rfl⟩
   refine o3 ⟨e q,e oA, .aY r⟩ (by simp[hp,cJ.cv]) ⟨rfl,rfl, ?_,rfl⟩
   simp[aX,hz,RegVal.dP]
  ·simp[hz]at aN;rcases aN with⟨rfl,rfl⟩
   refine o3 ⟨e q,e tv, .gg r⟩ (by simp[hp,cJ.cv]) ⟨rfl,rfl, ?_, ?_⟩
   ·obtain⟨m,hm⟩:∃m,v r=m+1:=⟨v r-1,by omega⟩
    simp[aX,hm,RegVal.dP]
   ·intro j hj;simp[aX,Function.update_of_ne hj]
lemma a4.gI{Q:Type}{N R:ℕ}(M:a4 Q R)(e:Q≃Fin N)
  (aW:Fin R→ℕ){q:Q}{v:Fin R→ℕ}{c':Fin N×(Fin R→RegVal)}
  {cG:Fin (M.aQ e).length}
  (hv:((M.aQ e)[cG]).ab (e q,aX aW v) c'):
  ∃q' v',M.step (q,v)=some (q',v')∧c'=(e q',aX aW v'):=by
 change((M.aQ e)[cG.1]'cG.2).ab _ _ at hv
 have ha:(M.aQ e)[cG.1]'cG.2∈(List.finRange N).flatMap
   (fun fC=>(M.pT (e.symm fC)).cv e fC):=List.getElem_mem cG.2
 rw[List.mem_flatMap]at ha
 rcases ha with⟨fC,_,c9⟩
 have je:fC=e q:=(ki e fC _ c9).symm.trans hv.1.symm
 subst je
 rw[Equiv.symm_apply_apply]at c9
 cases hp:M.pT q with
 | halt=>rw[hp]at c9;simp[cJ.cv]at c9
 | d0 pU=>
  rw[hp]at c9;simp[cJ.cv]at c9
  rw[c9]at hv
  refine⟨pU,v,by simp[a4.step,hp],Prod.ext hv.2.1 hv.2.2⟩
 | d2 r pU=>
  rw[hp]at c9;simp[cJ.cv]at c9
  rw[c9]at hv
  refine⟨pU,Function.update v r (v r+1),by simp[a4.step,hp],Prod.ext hv.2.1 ?_⟩
  rw[hv.2.2]
  funext j
  by_cases hj:j=r
  ·subst hj;simp[aX,RegVal.succ]
  ·simp[aX,Function.update_of_ne hj]
 | branch r tv oA=>
  rw[hp]at c9;simp[cJ.cv]at c9
  rcases c9 with dS | dS<;>rw[dS]at hv
  ·dsimp[d3.ab,aA.ab]at hv
   have HY:v r≠0:=by
    intro hz;simp[aX,hz,RegVal.dP]at hv
   obtain⟨m,hm⟩:∃m,v r=m+1:=⟨v r-1,by omega⟩
   refine⟨tv,Function.update v r (v r-1),by simp[a4.step,hp,HY],Prod.ext hv.2.1 ?_⟩
   funext j
   by_cases hj:j=r
   ·subst hj
    have Bl:=hv.2.2.1
    simp[aX,hm,RegVal.dP]at Bl
    simp[aX,hm,Bl]
   ·rw[hv.2.2.2 j hj];simp[aX,Function.update_of_ne hj]
  ·dsimp[d3.ab,aA.ab]at hv
   have hz:v r=0:=by
    cases HZ:v r with
    | zero=>rfl
    | succ m=>simp[aX,HZ,RegVal.dP]at hv
   exact⟨oA,v,by simp[a4.step,hp,hz],Prod.ext hv.2.1 hv.2.2.2⟩
lemma a4.pV{Q:Type}{N R:ℕ}(M:a4 Q R)(e:Q≃Fin N)
  (aW:Fin R→ℕ){g7 c₁:Q×(Fin R→ℕ)}
  (fX:StateTransition.Reaches M.step g7 c₁):
  ∃(cb:ℕ) (dd:Fin (cb+1)→Fin N×(Fin R→RegVal))
   (dc:Fin cb→Fin (M.aQ e).length),
   (∀i:Fin cb,((M.aQ e)[dc i]).ab (dd i.castSucc) (dd i.succ))∧
   dd 0=(e g7.1,aX aW g7.2)∧
   dd (Fin.last cb)=(e c₁.1,aX aW c₁.2):=by
 induction fX using Relation.ReflTransGen.head_induction_on with
 | refl=>
  exact⟨0,fun _=>(e c₁.1,aX aW c₁.2),fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,rfl,rfl⟩
 | @head a b fL _ ih=>
  rcases a with⟨qa,va⟩
  rcases b with⟨qb,vb⟩
  obtain⟨cG,aN⟩:=M.kj e aW fL
  obtain⟨cb,dd,dc,dA,h0,fR⟩:=ih
  refine⟨cb+1,
   fun i=>if h:i.1=0 then(e qa,aX aW va)else dd ⟨i.1-1,by omega⟩,
   fun i=>if h:i.1=0 then cG else dc ⟨i.1-1,by omega⟩,
   ?_,rfl, ?_⟩
  ·intro i
   by_cases hi:i.1=0
   ·simp only[hi,↓reduceDIte,Fin.val_castSucc,Fin.val_succ]
    have h1:¬(0+1=0):=by omega
    simp only[h1,↓reduceDIte,Nat.add_sub_cancel]
    have sI:(⟨0,by omega⟩:Fin (cb+1))=0:=Fin.ext rfl
    rw[sI,h0];exact aN
   ·have i8:¬(i.1+1=0):=by omega
    simp only[hi,i8,↓reduceDIte,Fin.val_castSucc,Fin.val_succ]
    have DG:(⟨i.1+1-1,by omega⟩:Fin (cb+1))=(⟨i.1-1,by omega⟩:Fin cb).succ:=
     Fin.ext (by dsimp;omega)
    have jc:(⟨i.1-1,by omega⟩:Fin (cb+1))=(⟨i.1-1,by omega⟩:Fin cb).castSucc:=
     Fin.ext rfl
    rw[DG,jc]
    exact dA ⟨i.1-1,by omega⟩
  ·have dj:¬(cb+1=0):=by omega
   simp only[Fin.val_last,dj,↓reduceDIte,Nat.add_sub_cancel]
   exact fR
lemma a4.qN{Q:Type}{N R:ℕ}(M:a4 Q R)(e:Q≃Fin N)
  (aW:Fin R→ℕ){g7 oB:Q×(Fin R→ℕ)}{q_target:Q}
  (fX:StateTransition.Reaches M.step g7 oB)
  (pW:M.pT oB.1= .halt)
  (xe:M.pT q_target= .halt)
  {cb:ℕ}{dd:Fin (cb+1)→Fin N×(Fin R→RegVal)}
  {dc:Fin cb→Fin (M.aQ e).length}
  (dA:∀i:Fin cb,((M.aQ e)[dc i]).ab (dd i.castSucc) (dd i.succ))
  (h0:dd 0=(e g7.1,aX aW g7.2))
  (fR:(dd (Fin.last cb)).1=e q_target):
  q_target=oB.1∧dd (Fin.last cb)=(e oB.1,aX aW oB.2):=by
 induction fX using Relation.ReflTransGen.head_induction_on generalizing cb with
 | refl=>
  cases cb with
  | zero=>
   have ua:dd (Fin.last 0)=(e oB.1,aX aW oB.2):=h0
   have hq:e oB.1=e q_target:=(congrArg Prod.fst ua).symm.trans fR
   exact⟨(e.injective hq).symm,ua⟩
  | succ Bm=>
   exfalso
   have DH:=dA 0
   rw[show(0:Fin (Bm+1)).castSucc=0 from rfl,h0]at DH
   obtain⟨q',v',hs,_⟩:=M.gI e aW DH
   simp[a4.step,pW]at hs
 | @head a b fL pX ih=>
  rcases a with⟨qa,va⟩
  rcases b with⟨qb,vb⟩
  cases cb with
  | zero=>
   exfalso
   have hq:e qa=e q_target:=(congrArg Prod.fst h0).symm.trans fR
   have H5:qa=q_target:=e.injective hq
   subst H5
   have:M.step (qa,va)=none:=by simp[a4.step,xe]
   rw[this]at fL;cases fL
  | succ Bm=>
   have DH:=dA 0
   rw[show(0:Fin (Bm+1)).castSucc=0 from rfl,h0]at DH
   obtain⟨q',v',hs,iO⟩:=M.gI e aW DH
   have dS:(q',v')=(qb,vb):=Option.some.inj (hs.symm.trans fL)
   rcases Prod.mk.inj dS with⟨rfl,rfl⟩
   exact ih
    (dd:=fun i=>dd i.succ)
    (dc:=fun i=>dc i.succ)
    (fun i=>dA i.succ)
    iO
    fR
end a4
section xf
open Turing Turing.PartrecToTM2
lemma n5:
  Partrec₂ (fun e a:ℕ=>(Nat.Partrec.Code.ofNatCode e).eval a):=by
 have h1:Computable (fun e:ℕ=>Nat.Partrec.Code.ofNatCode e):=by
  rw[←Nat.Partrec.Code.ofNatCode_eq]
  exact Computable.ofNat Nat.Partrec.Code
 exact Nat.Partrec.Code.eval_part.comp (h1.comp Computable.fst) Computable.snd
lemma f3:
  ∃c:Turing.ToPartrec.Code,∀e a:ℕ,
   c.eval [e,a]=pure<$>(Nat.Partrec.Code.ofNatCode e).eval a:=by
 have Bl:@Nat.Partrec' 2 (fun v=>(Nat.Partrec.Code.ofNatCode v.head).eval v.tail.head):=
  Nat.Partrec'.part_iff₂.mpr n5
 obtain⟨c,hc⟩:=Turing.ToPartrec.Code.exists_code Bl
 refine⟨c,fun e a=> ?_⟩
 have h:=hc ⟨[e,a],rfl⟩
 simpa[List.Vector.head,List.Vector.tail]using h
noncomputable def gJ:Turing.ToPartrec.Code:=
 Classical.choose f3
lemma qO(e a:ℕ):
  gJ.eval [e,a]=pure<$>(Nat.Partrec.Code.ofNatCode e).eval a:=
 Classical.choose_spec f3 e a
abbrev g8:=Turing.TM2.Stmt (fun _:K'=>Γ') Λ' (Option Γ')
abbrev j0:=Turing.TM2.Cfg (fun _:K'=>Γ') Λ' (Option Γ')
def fM(q:Λ'):g8:=PartrecToTM2.tr q
noncomputable def cd:Finset Λ':=
 PartrecToTM2.codeSupp gJ Cont'.halt
noncomputable def bE:Finset g8:=
 open scoped Classical in
 cd.biUnion fun q=>Turing.TM2.stmts₁ (fM q)
abbrev jf:={s:g8//s∈bE}
lemma fq:
  @Turing.TM2.Supports _ _ _ _ ⟨PartrecToTM2.trNormal gJ Cont'.halt⟩
   fM cd:=
 PartrecToTM2.tr_supports gJ Cont'.halt
lemma ed{q:Λ'}(hq:q∈cd):
  fM q∈bE:=by
 classical
 unfold bE
 rw[Finset.mem_biUnion]
 exact⟨q,hq,Turing.TM2.stmts₁_self⟩
lemma cf{dZ gG:g8}(c3:gG∈bE)
  (dt:dZ∈Turing.TM2.stmts₁ gG):dZ∈bE:=by
 classical
 unfold bE at c3⊢
 rw[Finset.mem_biUnion]at c3⊢
 rcases c3 with⟨q,hq,vZ⟩
 exact⟨q,hq,Turing.TM2.stmts₁_trans vZ dt⟩
lemma f4{s:g8}(hs:s∈bE):
  Turing.TM2.SupportsStmt cd s:=by
 classical
 unfold bE at hs
 rw[Finset.mem_biUnion]at hs
 rcases hs with⟨q,hq,x1⟩
 exact Turing.TM2.stmts₁_supportsStmt_mono x1 (fq.2 q hq)
noncomputable def gK:jf:=
 ⟨fM (PartrecToTM2.trNormal gJ Cont'.halt),
   ed fq.1⟩
end xf
section tw
open Turing Turing.PartrecToTM2
def cF:Γ'→ℕ
 | .consₗ=>1
 | .cons=>2
 | .bit0=>3
 | .bit1=>4
def et:Fin 5→Option Γ'
 | ⟨0,_⟩=>none
 | ⟨1,_⟩=>some .consₗ
 | ⟨2,_⟩=>some .cons
 | ⟨3,_⟩=>some .bit0
 | ⟨4,_⟩=>some .bit1
def aI:List Γ'→ℕ
 | []=>0
 | x::xs=>5*aI xs+cF x
lemma lA(x:Γ'):1≤cF x:=by cases x<;>decide
lemma g9(x:Γ'):cF x<5:=by cases x<;>decide
lemma nk(x:Γ'):
  et ⟨cF x,g9 x⟩=some x:=by
 cases x<;>rfl
lemma gL(L:List Γ'):aI L/5=aI L.tail:=by
 cases L with
 | nil=>rfl
 | cons x xs=>
  simp only[aI,List.tail_cons]
  have ef:=g9 x
  omega
lemma fw(L:List Γ'):
  et ⟨aI L% 5,Nat.mod_lt _ (by omega)⟩=L.head? :=by
 cases L with
 | nil=>rfl
 | cons x xs=>
  simp only[aI,List.head?_cons]
  have ef:=g9 x
  have fK:(5*aI xs+cF x)% 5=cF x:=by omega
  have m0:(⟨(5*aI xs+cF x)% 5,Nat.mod_lt _ (by omega)⟩:Fin 5)=
    ⟨cF x,ef⟩:=Fin.ext fK
  rw[m0,nk]
lemma oP{n:ℕ}(hn:0<n):
  trNat n=(if n% 2=0 then Γ'.bit0 else Γ'.bit1)::trNat (n/2):=by
 have jc:((n:Num):ℕ)=n:=by
  simp
 rcases vi:(n:Num)with _ | p
 ·rw[vi]at jc;simp[Num.cast_zero']at jc;omega
 ·have FW:(p:ℕ)=n:=by rw[←jc,vi];exact Num.cast_pos p
  cases p with
  | one=>
   have yo:n=1:=by rw[←FW];exact PosNum.cast_one'
   subst yo;simp[trNat,trNum,trPosNum]
  | bit0 q=>
   have CQ:n=2*(q:ℕ):=by
    rw[←FW,PosNum.cast_bit0];omega
   have fK:n% 2=0:=by omega
   have kb:n/2=(q:ℕ):=by omega
   simp only[trNat,vi,trNum,trPosNum,fK,↓reduceIte,kb]
   have xg:((q:ℕ):Num)=Num.pos q:=by
    rw[PosNum.cast_to_nat,PosNum.cast_to_num]
   rw[xg]
  | bit1 q=>
   have CQ:n=2*(q:ℕ)+1:=by
    rw[←FW,PosNum.cast_bit1];omega
   have fK:n% 2≠0:=by omega
   have kb:n/2=(q:ℕ):=by omega
   simp only[trNat,vi,trNum,trPosNum,fK,↓reduceIte,kb]
   have xg:((q:ℕ):Num)=Num.pos q:=by
    rw[PosNum.cast_to_nat,PosNum.cast_to_num]
   rw[xg]
end tw
section qP
open Turing Turing.PartrecToTM2
abbrev aa:ℕ:=8
def rA:Fin aa:=⟨0,by decide⟩
def bb:Fin aa:=⟨1,by decide⟩
def c4:Fin aa:=⟨2,by decide⟩
def rE:Fin aa:=⟨3,by decide⟩
def e7:Fin aa:=⟨4,by decide⟩
def ft:Fin aa:=⟨5,by decide⟩
def Bn:Fin aa:=⟨6,by decide⟩
def uf:Fin aa:=⟨7,by decide⟩
@[simp] lemma Bo:rA≠bb:=by decide
@[simp] lemma ug:bb≠rA:=by decide
@[simp] lemma y2:rA≠c4:=by decide
@[simp] lemma y3:c4≠rA:=by decide
@[simp] lemma xh:bb≠c4:=by decide
@[simp] lemma xi:c4≠bb:=by decide
@[simp] lemma DI:rA≠rE:=by decide
@[simp] lemma DJ:rE≠rA:=by decide
@[simp] lemma Bp:bb≠rE:=by decide
@[simp] lemma Bq:rE≠bb:=by decide
@[simp] lemma y4:c4≠rE:=by decide
@[simp] lemma y5:rE≠c4:=by decide
@[simp] lemma x3:e7≠bb:=by decide
@[simp] lemma x4:bb≠e7:=by decide
@[simp] lemma y6:ft≠bb:=by decide
@[simp] lemma y7:bb≠ft:=by decide
@[simp] lemma x5:e7≠ft:=by decide
@[simp] lemma x6:ft≠e7:=by decide
@[simp] lemma zQ:e7≠rA:=by decide
@[simp] lemma zR:rA≠e7:=by decide
@[simp] lemma vy:e7≠c4:=by decide
@[simp] lemma vz:c4≠e7:=by decide
@[simp] lemma zS:e7≠rE:=by decide
@[simp] lemma zT:rE≠e7:=by decide
@[simp] lemma xj:ft≠c4:=by decide
@[simp] lemma xk:c4≠ft:=by decide
@[simp] lemma Br:ft≠rE:=by decide
@[simp] lemma Bs:rE≠ft:=by decide
@[simp] lemma Bt:ft≠rA:=by decide
@[simp] lemma Bu:rA≠ft:=by decide
def aq:K'→Fin aa
 | .main=>e7
 | .rev=>ft
 | .aux=>Bn
 | .stack=>uf
lemma j1(k:K'):aq k≠bb:=by cases k<;>decide
def cN(dU:Bool):Fin aa:=
 if dU then rE else c4
lemma pY(dU:Bool):cN dU≠bb:=by cases dU<;>decide
lemma mS(dU:Bool)(k:K'):cN dU≠aq k:=by
 cases dU<;>cases k<;>decide
instance x7:Fintype K':=
 Fintype.ofEquiv (Fin 4)
  { toFun := fun i => match i with
     | ⟨0,_⟩=> .main | ⟨1,_⟩=> .rev | ⟨2,_⟩=> .aux | ⟨3,_⟩=> .stack
    invFun:=fun k=>match k with
     | .main=>⟨0,by decide⟩ | .rev=>⟨1,by decide⟩
     | .aux=>⟨2,by decide⟩ | .stack=>⟨3,by decide⟩
    left_inv:=fun i=>by fin_cases i<;>rfl
    right_inv:=fun k=>by cases k<;>rfl}
inductive mA where
 | ez
 | hh
 | fa (dU:Bool)
 | cP (dU:Bool)
 | i7
 | de (s:jf) (var:Option Γ')
 | cU
 | cX
 | kk
inductive kl where
 | cP (dU:Bool)
 | pZ (s:jf) (var:Option Γ')
 | lB (s:jf) (var:Option Γ')
 | cU
inductive jy where
 | main (q:mA)
 | iZ
 | hK
 | gq
 | jg
 | iB
 | bL (k:K') (x:Γ') (gY:mA) (step:Fin 6)
 | eg (k:K') (x:Γ') (gY:mA) (x8:Fin 4)
 | f5 (k:K') (gY:mA) (step:Fin 2)
 | bT (k:K') (dF:kl) (step:Fin 6)
 | fx (k:K') (dF:kl) (x8:Fin 5) (step:Fin 2)
 | bJ (dU:Bool) (step:Fin 4)
 | fj (dU:Bool) (x9:Bool) (step:Fin 2)
noncomputable instance vj:Fintype mA:=by
 classical
 let T:=Fin 6⊕Bool⊕Bool⊕(jf×Option Γ')
 refine Fintype.ofEquiv T
  { toFun := fun t => match t with
     | .inl ⟨0,_⟩=> .ez
     | .inl ⟨1,_⟩=> .hh
     | .inl ⟨2,_⟩=> .i7
     | .inl ⟨3,_⟩=> .cU
     | .inl ⟨4,_⟩=> .cX
     | .inl ⟨5,_⟩=> .kk
     | .inr (.inl b)=> .fa b
     | .inr (.inr (.inl b))=> .cP b
     | .inr (.inr (.inr (s,v)))=> .de s v
    invFun:=fun q=>match q with
     | .ez=> .inl ⟨0,by decide⟩
     | .hh=> .inl ⟨1,by decide⟩
     | .i7=> .inl ⟨2,by decide⟩
     | .cU=> .inl ⟨3,by decide⟩
     | .cX=> .inl ⟨4,by decide⟩
     | .kk=> .inl ⟨5,by decide⟩
     | .fa b=> .inr (.inl b)
     | .cP b=> .inr (.inr (.inl b))
     | .de s v=> .inr (.inr (.inr (s,v)))
    left_inv:=fun t=>by
     rcases t with i | b | b | ⟨s,v⟩
     ·fin_cases i<;>rfl
     ·rfl
     ·rfl
     ·rfl
    right_inv:=fun q=>by cases q<;>rfl}
noncomputable instance uh:Fintype kl:=by
 classical
 let T:=Unit⊕Bool⊕(jf×Option Γ')⊕(jf×Option Γ')
 refine Fintype.ofEquiv T
  { toFun := fun t => match t with
     | .inl ()=> .cU
     | .inr (.inl b)=> .cP b
     | .inr (.inr (.inl (s,v)))=> .pZ s v
     | .inr (.inr (.inr (s,v)))=> .lB s v
    invFun:=fun c=>match c with
     | .cU=> .inl ()
     | .cP b=> .inr (.inl b)
     | .pZ s v=> .inr (.inr (.inl (s,v)))
     | .lB s v=> .inr (.inr (.inr (s,v)))
    left_inv:=fun t=>by rcases t with⟨⟩ | b | ⟨s,v⟩ | ⟨s,v⟩<;>rfl
    right_inv:=fun c=>by cases c<;>rfl}
noncomputable instance vk:Fintype jy:=by
 classical
 let T:=
  mA⊕Fin 5⊕
  (K'×Γ'×mA×Fin 6)⊕
  (K'×Γ'×mA×Fin 4)⊕
  (K'×mA×Fin 2)⊕
  (K'×kl×Fin 6)⊕
  (K'×kl×Fin 5×Fin 2)⊕
  (Bool×Fin 4)⊕
  (Bool×Bool×Fin 2)
 refine Fintype.ofEquiv T
  { toFun := fun t => match t with
     | .inl q=> .main q
     | .inr (.inl ⟨0,_⟩)=> .iZ
     | .inr (.inl ⟨1,_⟩)=> .hK
     | .inr (.inl ⟨2,_⟩)=> .gq
     | .inr (.inl ⟨3,_⟩)=> .jg
     | .inr (.inl ⟨4,_⟩)=> .iB
     | .inr (.inr (.inl (k,x,r,s)))=> .bL k x r s
     | .inr (.inr (.inr (.inl (k,x,r,s))))=> .eg k x r s
     | .inr (.inr (.inr (.inr (.inl (k,r,s)))))=> .f5 k r s
     | .inr (.inr (.inr (.inr (.inr (.inl (k,c,s))))))=> .bT k c s
     | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k,c,rm,s)))))))=> .fx k c rm s
     | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b,s))))))))=> .bJ b s
     | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (b1,b2,s))))))))=> .fj b1 b2 s
    invFun:=fun q=>match q with
     | .main m=> .inl m
     | .iZ=> .inr (.inl ⟨0,by decide⟩)
     | .hK=> .inr (.inl ⟨1,by decide⟩)
     | .gq=> .inr (.inl ⟨2,by decide⟩)
     | .jg=> .inr (.inl ⟨3,by decide⟩)
     | .iB=> .inr (.inl ⟨4,by decide⟩)
     | .bL k x r s=> .inr (.inr (.inl (k,x,r,s)))
     | .eg k x r s=> .inr (.inr (.inr (.inl (k,x,r,s))))
     | .f5 k r s=> .inr (.inr (.inr (.inr (.inl (k,r,s)))))
     | .bT k c s=> .inr (.inr (.inr (.inr (.inr (.inl (k,c,s))))))
     | .fx k c rm s=> .inr (.inr (.inr (.inr (.inr (.inr (.inl (k,c,rm,s)))))))
     | .bJ b s=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b,s))))))))
     | .fj b1 b2 s=> .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (b1,b2,s))))))))
    left_inv:=fun t=>by
     rcases t with q | i | ⟨k,x,r,s⟩ | ⟨k,x,r,s⟩ | ⟨k,r,s⟩ |
      ⟨k,c,s⟩ | ⟨k,c,rm,s⟩ | ⟨b,s⟩ | ⟨b1,b2,s⟩
     ·rfl
     ·fin_cases i<;>rfl
     all_goals rfl
    right_inv:=fun q=>by cases q<;>rfl}
noncomputable def c1(dF:kl)(o:Option Γ'):jy:=
 match dF with
 | .cP dU=>
  match o with
  | none=>if dU then .main (.de gK none)else .main .i7
  | some x=> .bL .main x (.cP dU) ⟨0,by decide⟩
 | .pZ s var=>
  match hs:s.1 with
  | .pop _ f q=>
   have hq:q∈bE:=cf s.2 (by
    classical
    rw[hs,Turing.TM2.stmts₁]
    exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
   .main (.de ⟨q,hq⟩ (f var o))
  | _=> .main .kk
 | .lB s var=>
  match hs:s.1 with
  | .peek k f q=>
   have hq:q∈bE:=cf s.2 (by
    classical
    rw[hs,Turing.TM2.stmts₁]
    exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
   match o with
   | none=> .main (.de ⟨q,hq⟩ (f var none))
   | some x=> .bL k x (.de ⟨q,hq⟩ (f var (some x))) ⟨0,by decide⟩
  | _=> .main .kk
 | .cU=>
  match o with
  | some .bit1=> .main .cX
  | _=> .main .kk
noncomputable def aF:jy→cJ jy aa
 | .main .ez=> .d0 .iZ
 | .main .hh=> .d0 (.bL .main .cons (.fa false) ⟨0,by decide⟩)
 | .main (.fa dU)=> .d0 (.bJ dU ⟨0,by decide⟩)
 | .main (.cP dU)=> .d0 (.bT .rev (.cP dU) ⟨0,by decide⟩)
 | .main .i7=> .d0 (.bL .main .cons (.fa true) ⟨0,by decide⟩)
 | .main (.de s var)=>
  match hs:s.1 with
  | .push k f q=>
   have hq:q∈bE:=cf s.2 (by
    classical
    rw[hs,Turing.TM2.stmts₁]
    exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
   .d0 (.bL k (f var) (.de ⟨q,hq⟩ var) ⟨0,by decide⟩)
  | .pop k _ _=> .d0 (.bT k (.pZ s var) ⟨0,by decide⟩)
  | .peek k _ _=> .d0 (.bT k (.lB s var) ⟨0,by decide⟩)
  | .load f q=>
   have hq:q∈bE:=cf s.2 (by
    classical
    rw[hs,Turing.TM2.stmts₁]
    exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
   .d0 (.main (.de ⟨q,hq⟩ (f var)))
  | .branch p iI iV=>
   have tx:iI∈bE:=cf s.2 (by
    classical
    rw[hs,Turing.TM2.stmts₁]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))
   have rh:iV∈bE:=cf s.2 (by
    classical
    rw[hs,Turing.TM2.stmts₁]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))
   .d0 (.main (.de (if p var then⟨iI,tx⟩else⟨iV,rh⟩) var))
  | .goto f=>
   have Bv:Turing.TM2.SupportsStmt cd (.goto f:g8):=by
    rw[←hs];exact f4 s.2
   have c9:fM (f var)∈bE:=ed (Bv var)
   .d0 (.main (.de ⟨fM (f var),c9⟩ var))
  | .halt=> .d0 (.main .cU)
 | .main .cU=> .d0 (.bT .main .cU ⟨0,by decide⟩)
 | .main .cX=> .halt
 | .main .kk=> .halt
 | .iZ=> .branch rA .hK .jg
 | .hK=> .d2 bb .gq
 | .gq=> .d2 c4 .iZ
 | .jg=> .branch bb .iB (.main .hh)
 | .iB=> .d2 rA .jg
 | .bL k x gY ⟨0,_⟩=>
  .branch (aq k) (.bL k x gY ⟨1,by decide⟩)
   (.eg k x gY ⟨cF x-1,by have:=lA x;have:=g9 x;omega⟩)
 | .bL k x gY ⟨1,_⟩=> .d2 bb (.bL k x gY ⟨2,by decide⟩)
 | .bL k x gY ⟨2,_⟩=> .d2 bb (.bL k x gY ⟨3,by decide⟩)
 | .bL k x gY ⟨3,_⟩=> .d2 bb (.bL k x gY ⟨4,by decide⟩)
 | .bL k x gY ⟨4,_⟩=> .d2 bb (.bL k x gY ⟨5,by decide⟩)
 | .bL k x gY ⟨5,_⟩=> .d2 bb (.bL k x gY ⟨0,by decide⟩)
 | .eg k _ gY ⟨0,_⟩=> .d2 bb (.f5 k gY ⟨0,by decide⟩)
 | .eg k x gY ⟨1,_⟩=> .d2 bb (.eg k x gY ⟨0,by decide⟩)
 | .eg k x gY ⟨2,_⟩=> .d2 bb (.eg k x gY ⟨1,by decide⟩)
 | .eg k x gY ⟨3,_⟩=> .d2 bb (.eg k x gY ⟨2,by decide⟩)
 | .f5 k gY ⟨0,_⟩=> .branch bb (.f5 k gY ⟨1,by decide⟩) (.main gY)
 | .f5 k gY ⟨1,_⟩=> .d2 (aq k) (.f5 k gY ⟨0,by decide⟩)
 | .bT k dF ⟨0,_⟩=> .branch (aq k) (.bT k dF ⟨1,by decide⟩) (.fx k dF ⟨0,by decide⟩ ⟨0,by decide⟩)
 | .bT k dF ⟨1,_⟩=> .branch (aq k) (.bT k dF ⟨2,by decide⟩) (.fx k dF ⟨1,by decide⟩ ⟨0,by decide⟩)
 | .bT k dF ⟨2,_⟩=> .branch (aq k) (.bT k dF ⟨3,by decide⟩) (.fx k dF ⟨2,by decide⟩ ⟨0,by decide⟩)
 | .bT k dF ⟨3,_⟩=> .branch (aq k) (.bT k dF ⟨4,by decide⟩) (.fx k dF ⟨3,by decide⟩ ⟨0,by decide⟩)
 | .bT k dF ⟨4,_⟩=> .branch (aq k) (.bT k dF ⟨5,by decide⟩) (.fx k dF ⟨4,by decide⟩ ⟨0,by decide⟩)
 | .bT k dF ⟨5,_⟩=> .d2 bb (.bT k dF ⟨0,by decide⟩)
 | .fx k dF x8 ⟨0,_⟩=> .branch bb (.fx k dF x8 ⟨1,by decide⟩) (c1 dF (et x8))
 | .fx k dF x8 ⟨1,_⟩=> .d2 (aq k) (.fx k dF x8 ⟨0,by decide⟩)
 | .bJ dU ⟨0,_⟩=> .branch (cN dU) (.bJ dU ⟨1,by decide⟩) (.main (.cP dU))
 | .bJ dU ⟨1,_⟩=> .branch (cN dU) (.bJ dU ⟨2,by decide⟩) (.fj dU true ⟨0,by decide⟩)
 | .bJ dU ⟨2,_⟩=> .d2 bb (.bJ dU ⟨3,by decide⟩)
 | .bJ dU ⟨3,_⟩=> .branch (cN dU) (.bJ dU ⟨1,by decide⟩) (.fj dU false ⟨0,by decide⟩)
 | .fj dU x9 ⟨0,_⟩=>
  .branch bb (.fj dU x9 ⟨1,by decide⟩)
   (.bL .rev (if x9 then .bit1 else .bit0) (.fa dU) ⟨0,by decide⟩)
 | .fj dU x9 ⟨1,_⟩=> .d2 (cN dU) (.fj dU x9 ⟨0,by decide⟩)
noncomputable def al:a4 jy aa:=⟨aF⟩
abbrev dy (c₁ c₂:jy×(Fin aa→ℕ)):Prop:=
 StateTransition.Reaches al.step c₁ c₂
lemma ar{c₁ c₂ ub:jy×(Fin aa→ℕ)}
  (h1:al.step c₁=some c₂)(h2:dy c₂ ub):dy c₁ ub:=
 Relation.ReflTransGen.head h1 h2
lemma bj{c₁ c₂:jy×(Fin aa→ℕ)}
  (h1:al.step c₁=some c₂):dy c₁ c₂:=
 Relation.ReflTransGen.single h1
lemma il{q0 q1 vl:jy}{cY cB:Fin aa}
  (dj:cY≠cB)
  (h0:aF q0= .branch cY q1 vl)
  (h1:aF q1= .d2 cB q0)
  (n:ℕ)(v:Fin aa→ℕ)(hv:v cY=n):
  dy (q0,v) (vl,Function.update (Function.update v cY 0) cB (v cB+n)):=by
 induction n generalizing v with
 | zero=>
  refine bj ?_
  simp only[a4.step,al,h0,hv,↓reduceIte,Option.some.injEq,Prod.mk.injEq,true_and]
  funext j
  by_cases dT:j=cB
  ·subst dT;simp
  ·by_cases d8:j=cY
   ·subst d8;simp[Function.update_of_ne dT,hv]
   ·simp[Function.update_of_ne dT,Function.update_of_ne d8]
 | succ n ih=>
  let v1:=Function.update v cY n
  let v2:=Function.update v1 cB (v cB+1)
  have mz:al.step (q0,v)=some (q1,v1):=by
   simp[a4.step,al,h0,hv,v1]
  have mM:al.step (q1,v1)=some (q0,v2):=by
   simp[a4.step,al,h1,v2,v1,Function.update_of_ne dj.symm]
  have iA:=ih v2 (by simp[v2,v1,Function.update_of_ne dj])
  have dS:Function.update (Function.update v2 cY 0) cB (v2 cB+n)=
    Function.update (Function.update v cY 0) cB (v cB+(n+1)):=by
   funext j
   by_cases dT:j=cB
   ·subst dT;simp[v2];omega
   ·by_cases d8:j=cY
    ·subst d8;simp[Function.update_of_ne dT]
    ·simp[v2,v1,Function.update_of_ne dT,Function.update_of_ne d8]
  rw[dS]at iA
  exact ar mz (ar mM iA)
lemma qQ (v : Fin aa → ℕ)
  (k0:v bb=0)(DK:v c4=0):
  dy (.main .ez,v) (.main .hh,Function.update v c4 (v rA)):=by
 have Bw:∀(n:ℕ) (w:Fin aa→ℕ),w rA=n→
   dy (.iZ, w) (.jg,
    Function.update (Function.update (Function.update w rA 0) bb (w bb+n))
       c4 (w c4+n)):=by
  intro n
  induction n with
  | zero=>
   intro w hw
   refine bj ?_
   simp only[a4.step,al,aF,hw,↓reduceIte,Option.some.injEq,Prod.mk.injEq,true_and]
   funext j
   by_cases h1:j=c4
   ·subst h1;simp
   ·by_cases h2:j=bb
    ·subst h2;simp
    ·by_cases h3:j=rA
     ·subst h3;simp[hw]
     ·simp[Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
  | succ n ih=>
   intro w hw
   let w1:=Function.update w rA n
   let w2:=Function.update w1 bb (w bb+1)
   let w3:=Function.update w2 c4 (w c4+1)
   have mz:al.step (.iZ,w)=some (.hK,w1):=by
    simp[a4.step,al,aF,hw,w1]
   have mM:al.step (.hK,w1)=some (.gq,w2):=by
    simp[a4.step,al,aF,w2,w1]
   have w7:al.step (.gq,w2)=some (.iZ,w3):=by
    simp[a4.step,al,aF,w3,w2,w1]
   have iA:=ih w3 (by simp[w3,w2,w1])
   have dS:Function.update (Function.update (Function.update w3 rA 0) bb (w3 bb+n))
           c4 (w3 c4+n)=
          Function.update (Function.update (Function.update w rA 0) bb (w bb+(n+1)))
           c4 (w c4+(n+1)):=by
    funext j
    by_cases h1:j=c4
    ·subst h1;simp[w3];omega
    ·by_cases h2:j=bb
     ·subst h2;simp[w3,w2];omega
     ·by_cases h3:j=rA
      ·subst h3;simp
      ·simp[w3,w2,w1,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
   rw[dS]at iA
   exact ar mz (ar mM (ar w7 iA))
 have vm:al.step (.main .ez,v)=some (.iZ,v):=rfl
 let nn:=Function.update (Function.update (Function.update v rA 0) bb (v bb+v rA))
  c4 (v c4+v rA)
 have h1:=Bw (v rA) v rfl
 have h2:=il (q0:= .jg) (q1:= .iB) (vl:= .main .hh)
  (cY:=bb) (cB:=rA) ug rfl rfl (v rA) nn
  (by simp[nn,k0])
 have dx:Function.update (Function.update nn bb 0) rA (nn rA+v rA)=
   Function.update v c4 (v rA):=by
  funext j
  by_cases h1:j=rA
  ·subst h1;simp[nn]
  ·by_cases h2:j=bb
   ·subst h2;simp[k0]
   ·by_cases h3:j=c4
    ·subst h3;simp[nn,DK]
    ·simp[nn,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
 rw[dx]at h2
 exact ar vm (h1.trans h2)
lemma fN (k : K') (x : Γ') (gY : mA) (v : Fin aa → ℕ)
  (k0:v bb=0):
  dy (.bL k x gY ⟨0,by decide⟩,v)
   (.main gY,Function.update v (aq k) (5*v (aq k)+cF x)):=by
 have dj:=j1 k
 have pj:∀(n:ℕ) (w:Fin aa→ℕ),w (aq k)=n→
   dy (.bL k x gY ⟨0, by decide⟩, w)
    (.eg k x gY ⟨cF x-1,by have:=lA x;have:=g9 x;omega⟩,
       Function.update (Function.update w (aq k) 0) bb (w bb+5*n)):=by
  intro n
  induction n with
  | zero=>
   intro w hw
   refine bj ?_
   simp only[a4.step,al,aF,hw,↓reduceIte,Option.some.injEq,Prod.mk.injEq,true_and]
   funext j
   by_cases dT:j=bb
   ·subst dT;simp
   ·by_cases d8:j=aq k
    ·subst d8;simp[Function.update_of_ne dT,hw]
    ·simp[Function.update_of_ne dT,Function.update_of_ne d8]
  | succ n ih=>
   intro w hw
   let w0:=Function.update w (aq k) n
   let w1:=Function.update w0 bb (w bb+1)
   let w2:=Function.update w1 bb (w bb+2)
   let w3:=Function.update w2 bb (w bb+3)
   let w4:=Function.update w3 bb (w bb+4)
   let w5:=Function.update w4 bb (w bb+5)
   have vm:al.step (.bL k x gY ⟨0,by decide⟩,w)=
          some (.bL k x gY ⟨1,by decide⟩,w0):=by
    simp[a4.step,al,aF,hw,w0]
   have mz:al.step (.bL k x gY ⟨1,by decide⟩,w0)=
          some (.bL k x gY ⟨2,by decide⟩,w1):=by
    simp[a4.step,al,aF,w1,w0,Function.update_of_ne dj.symm]
   have mM:al.step (.bL k x gY ⟨2,by decide⟩,w1)=
          some (.bL k x gY ⟨3,by decide⟩,w2):=by
    simp[a4.step,al,aF,w2,w1]
   have w7:al.step (.bL k x gY ⟨3,by decide⟩,w2)=
          some (.bL k x gY ⟨4,by decide⟩,w3):=by
    simp[a4.step,al,aF,w3,w2]
   have FX:al.step (.bL k x gY ⟨4,by decide⟩,w3)=
          some (.bL k x gY ⟨5,by decide⟩,w4):=by
    simp[a4.step,al,aF,w4,w3]
   have DL:al.step (.bL k x gY ⟨5,by decide⟩,w4)=
          some (.bL k x gY ⟨0,by decide⟩,w5):=by
    simp[a4.step,al,aF,w5,w4]
   have iA:=ih w5 (by simp[w5,w4,w3,w2,w1,w0,Function.update_of_ne dj])
   have dS:Function.update (Function.update w5 (aq k) 0) bb (w5 bb+5*n)=
          Function.update (Function.update w (aq k) 0) bb (w bb+5*(n+1)):=by
    funext j
    by_cases dT:j=bb
    ·subst dT;simp[w5];omega
    ·by_cases d8:j=aq k
     ·subst d8;simp[Function.update_of_ne dT]
     ·simp[w5,w4,w3,w2,w1,w0,Function.update_of_ne dT,Function.update_of_ne d8]
   rw[dS]at iA
   exact ar vm (ar mz (ar mM
    (ar w7 (ar FX (ar DL iA)))))
 have ry:∀(w:Fin aa→ℕ),
   dy (.eg k x gY ⟨cF x-1,by have:=lA x;have:=g9 x;omega⟩,w)
    (.f5 k gY ⟨0,by decide⟩,Function.update w bb (w bb+cF x)):=by
  intro w
  cases x
  ·refine bj ?_
   simp[a4.step,al,aF,cF]
  ·refine ar (c₂:=(.eg k .cons gY ⟨0,by decide⟩,Function.update w bb (w bb+1))) ?_ ?_
   ·simp[a4.step,al,aF,cF]
   ·refine bj ?_
    simp[a4.step,al,aF,cF]
  ·refine ar (c₂:=(.eg k .bit0 gY ⟨1,by decide⟩,Function.update w bb (w bb+1))) ?_ ?_
   ·simp[a4.step,al,aF,cF]
   refine ar (c₂:=(.eg k .bit0 gY ⟨0,by decide⟩,Function.update w bb (w bb+2))) ?_ ?_
   ·simp[a4.step,al,aF]
   ·refine bj ?_
    simp[a4.step,al,aF,cF]
  ·refine ar (c₂:=(.eg k .bit1 gY ⟨2,by decide⟩,Function.update w bb (w bb+1))) ?_ ?_
   ·simp[a4.step,al,aF,cF]
   refine ar (c₂:=(.eg k .bit1 gY ⟨1,by decide⟩,Function.update w bb (w bb+2))) ?_ ?_
   ·simp[a4.step,al,aF]
   refine ar (c₂:=(.eg k .bit1 gY ⟨0,by decide⟩,Function.update w bb (w bb+3))) ?_ ?_
   ·simp[a4.step,al,aF]
   ·refine bj ?_
    simp[a4.step,al,aF,cF]
 let wA:=Function.update (Function.update v (aq k) 0) bb (v bb+5*v (aq k))
 let wB:=Function.update wA bb (wA bb+cF x)
 have h1:=pj (v (aq k)) v rfl
 have h2:=ry wA
 have h3:=il (q0:= .f5 k gY ⟨0,by decide⟩) (q1:= .f5 k gY ⟨1,by decide⟩)
  (vl:= .main gY) (cY:=bb) (cB:=aq k) dj.symm rfl rfl
  (5*v (aq k)+cF x) wB (by simp[wB,wA,k0])
 have dx:Function.update (Function.update wB bb 0) (aq k)
    (wB (aq k)+(5*v (aq k)+cF x))=
   Function.update v (aq k) (5*v (aq k)+cF x):=by
  funext j
  by_cases dT:j=aq k
  ·subst dT;simp[wB,wA,Function.update_of_ne dj]
  ·by_cases d8:j=bb
   ·subst d8;simp[Function.update_of_ne dT,k0]
   ·simp[wB,wA,Function.update_of_ne dT,Function.update_of_ne d8]
 rw[dx]at h3
 exact(h1.trans h2).trans h3
lemma iC (k : K') (dF : kl) (v : Fin aa → ℕ)
  (k0:v bb=0):
  dy (.bT k dF ⟨0, by decide⟩, v)
   (c1 dF (et ⟨v (aq k)% 5,Nat.mod_lt _ (by omega)⟩),
      Function.update v (aq k) (v (aq k)/5)):=by
 have dj:=j1 k
 have kb:∀(n:ℕ) (w:Fin aa→ℕ),w (aq k)=n→
   dy (.bT k dF ⟨0, by decide⟩, w)
    (.fx k dF ⟨n% 5,Nat.mod_lt _ (by omega)⟩ ⟨0,by decide⟩,
       Function.update (Function.update w (aq k) 0) bb (w bb+n/5)):=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
   intro w hw
   by_cases ef:n<5
   ·have DM:n/5=0:=Nat.div_eq_of_lt ef
    have xl:Function.update (Function.update w (aq k) 0) bb (w bb+n/5)=
           Function.update w (aq k) 0:=by
          funext j
          by_cases dT:j=bb
          ·subst dT;simp[DM,Function.update_of_ne dj.symm]
          ·simp[Function.update_of_ne dT]
    rw[xl]
    have Bx:n=0∨n=1∨n=2∨n=3∨n=4:=by omega
    rcases Bx with rfl | rfl | rfl | rfl | rfl
    ·refine bj ?_
     simp only[a4.step,al,aF,hw,↓reduceIte,Option.some.injEq,Prod.mk.injEq,true_and]
     funext j;by_cases hj:j=aq k<;>simp[hj,hw]
    ·refine ar (c₂:=(.bT k dF ⟨1,by decide⟩,Function.update w (aq k) 0)) ?_ ?_
     ·simp[a4.step,al,aF,hw]
     ·refine bj ?_
      simp[a4.step,al,aF]
    ·refine ar (c₂:=(.bT k dF ⟨1,by decide⟩,Function.update w (aq k) 1)) ?_ ?_
     ·simp[a4.step,al,aF,hw]
     refine ar (c₂:=(.bT k dF ⟨2,by decide⟩,Function.update w (aq k) 0)) ?_ ?_
     ·simp[a4.step,al,aF]
     ·refine bj ?_
      simp[a4.step,al,aF]
    ·refine ar (c₂:=(.bT k dF ⟨1,by decide⟩,Function.update w (aq k) 2)) ?_ ?_
     ·simp[a4.step,al,aF,hw]
     refine ar (c₂:=(.bT k dF ⟨2,by decide⟩,Function.update w (aq k) 1)) ?_ ?_
     ·simp[a4.step,al,aF]
     refine ar (c₂:=(.bT k dF ⟨3,by decide⟩,Function.update w (aq k) 0)) ?_ ?_
     ·simp[a4.step,al,aF]
     ·refine bj ?_
      simp[a4.step,al,aF]
    ·refine ar (c₂:=(.bT k dF ⟨1,by decide⟩,Function.update w (aq k) 3)) ?_ ?_
     ·simp[a4.step,al,aF,hw]
     refine ar (c₂:=(.bT k dF ⟨2,by decide⟩,Function.update w (aq k) 2)) ?_ ?_
     ·simp[a4.step,al,aF]
     refine ar (c₂:=(.bT k dF ⟨3,by decide⟩,Function.update w (aq k) 1)) ?_ ?_
     ·simp[a4.step,al,aF]
     refine ar (c₂:=(.bT k dF ⟨4,by decide⟩,Function.update w (aq k) 0)) ?_ ?_
     ·simp[a4.step,al,aF]
     ·refine bj ?_
      simp[a4.step,al,aF]
   ·obtain⟨m,rfl⟩:∃m,n=m+5:=⟨n-5,by omega⟩
    let w1:=Function.update w (aq k) (m+4)
    let w2:=Function.update w (aq k) (m+3)
    let w3:=Function.update w (aq k) (m+2)
    let w4:=Function.update w (aq k) (m+1)
    let w5:=Function.update w (aq k) m
    let w6:=Function.update w5 bb (w bb+1)
    have vm:al.step (.bT k dF ⟨0,by decide⟩,w)=some (.bT k dF ⟨1,by decide⟩,w1):=by
          simp[a4.step,al,aF,hw,w1]
    have mz:al.step (.bT k dF ⟨1,by decide⟩,w1)=some (.bT k dF ⟨2,by decide⟩,w2):=by
          simp[a4.step,al,aF,w1,w2]
    have mM:al.step (.bT k dF ⟨2,by decide⟩,w2)=some (.bT k dF ⟨3,by decide⟩,w3):=by
          simp[a4.step,al,aF,w2,w3]
    have w7:al.step (.bT k dF ⟨3,by decide⟩,w3)=some (.bT k dF ⟨4,by decide⟩,w4):=by
          simp[a4.step,al,aF,w3,w4]
    have FX:al.step (.bT k dF ⟨4,by decide⟩,w4)=some (.bT k dF ⟨5,by decide⟩,w5):=by
          simp[a4.step,al,aF,w4,w5]
    have DL:al.step (.bT k dF ⟨5,by decide⟩,w5)=some (.bT k dF ⟨0,by decide⟩,w6):=by
          simp[a4.step,al,aF,w6,w5,Function.update_of_ne dj.symm]
    have iA:=ih m (by omega) w6 (by simp[w6,w5,Function.update_of_ne dj])
    have fK:(m+5)% 5=m% 5:=by omega
    have DN:(m+5)/5=m/5+1:=by omega
    have m0:(⟨m% 5,Nat.mod_lt _ (by omega)⟩:Fin 5)=⟨(m+5)% 5,Nat.mod_lt _ (by omega)⟩:=
          Fin.ext fK.symm
    have xl:Function.update (Function.update w6 (aq k) 0) bb (w6 bb+m/5)=
           Function.update (Function.update w (aq k) 0) bb (w bb+(m+5)/5):=by
          funext j
          by_cases dT:j=bb
          ·subst dT;simp[w6,DN];omega
          ·by_cases d8:j=aq k
           ·subst d8;simp[Function.update_of_ne dT]
           ·simp[w6,w5,Function.update_of_ne dT,Function.update_of_ne d8]
    rw[m0,xl]at iA
    exact ar vm (ar mz (ar mM
          (ar w7 (ar FX (ar DL iA)))))
 let x8:Fin 5:=⟨v (aq k)% 5,Nat.mod_lt _ (by omega)⟩
 let nn:=Function.update (Function.update v (aq k) 0) bb (v bb+v (aq k)/5)
 have h1:=kb (v (aq k)) v rfl
 have h2:=il (q0:= .fx k dF x8 ⟨0,by decide⟩)
  (q1:= .fx k dF x8 ⟨1,by decide⟩)
  (vl:=c1 dF (et x8))
  (cY:=bb) (cB:=aq k) dj.symm rfl rfl
  (v (aq k)/5) nn (by simp[nn,k0])
 have dx:Function.update (Function.update nn bb 0) (aq k)
    (nn (aq k)+v (aq k)/5)=
   Function.update v (aq k) (v (aq k)/5):=by
  funext j
  by_cases dT:j=aq k
  ·subst dT;simp[nn,Function.update_of_ne dj]
  ·by_cases d8:j=bb
   ·subst d8;simp[Function.update_of_ne dT,k0]
   ·simp[nn,Function.update_of_ne dT,Function.update_of_ne d8]
 rw[dx]at h2
 exact h1.trans h2
lemma kK (dU : Bool) (n : ℕ) (np : List Γ') (v : Fin aa → ℕ)
  (hN:v (cN dU)=n)(ui:v ft=aI np)(k0:v bb=0):
  dy (.main (.fa dU), v)
   (.main (.cP dU),
      Function.update (Function.update v (cN dU) 0) ft
          (aI ((trNat n).reverse++np))):=by
 have jM:=pY dU
 have xm:cN dU≠ft:=mS dU .rev
 have DO:∀(m:ℕ) (w:Fin aa→ℕ),w (cN dU)=m→
   dy (.bJ dU ⟨1, by decide⟩, w)
    (.fj dU (decide (m% 2=0)) ⟨0,by decide⟩,
       Function.update (Function.update w (cN dU) 0) bb (w bb+(m+1)/2)):=by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih=>
   intro w hm
   cases m with
   | zero=>
    refine bj ?_
    simp only[a4.step,al,aF,hm,↓reduceIte,Option.some.injEq,Prod.mk.injEq]
    refine⟨rfl, ?_⟩
    funext j
    by_cases dT:j=bb
    ·subst dT;simp
    ·by_cases d8:j=cN dU
     ·subst d8;simp[Function.update_of_ne dT,hm]
     ·simp[Function.update_of_ne dT,Function.update_of_ne d8]
   | succ m'=>
    cases m' with
    | zero=>
          let w1:=Function.update w (cN dU) 0
          let w2:=Function.update w1 bb (w bb+1)
          have mz:al.step (.bJ dU ⟨1,by decide⟩,w)=some (.bJ dU ⟨2,by decide⟩,w1):=by
           simp[a4.step,al,aF,hm,w1]
          have mM:al.step (.bJ dU ⟨2,by decide⟩,w1)=some (.bJ dU ⟨3,by decide⟩,w2):=by
           simp[a4.step,al,aF,w2,w1,Function.update_of_ne jM.symm]
          have w7:al.step (.bJ dU ⟨3,by decide⟩,w2)=
            some (.fj dU false ⟨0,by decide⟩,w2):=by
           simp[a4.step,al,aF,w2,w1,Function.update_of_ne jM]
          exact ar mz (ar mM (bj (by simpa[w2,w1]using w7)))
    | succ By=>
          let w1:=Function.update w (cN dU) (By+1)
          let w2:=Function.update w1 bb (w bb+1)
          let w3:=Function.update w2 (cN dU) By
          have mz:al.step (.bJ dU ⟨1,by decide⟩,w)=some (.bJ dU ⟨2,by decide⟩,w1):=by
           simp[a4.step,al,aF,hm,w1]
          have mM:al.step (.bJ dU ⟨2,by decide⟩,w1)=some (.bJ dU ⟨3,by decide⟩,w2):=by
           simp[a4.step,al,aF,w2,w1,Function.update_of_ne jM.symm]
          have w7:al.step (.bJ dU ⟨3,by decide⟩,w2)=some (.bJ dU ⟨1,by decide⟩,w3):=by
           simp[a4.step,al,aF,w3,w2,w1,Function.update_of_ne jM]
          have iA:=ih By (by omega) w3 (by simp[w3])
          have y8:decide ((By+2)% 2=0)=decide (By% 2=0):=by
           simp
          have xl:Function.update (Function.update w3 (cN dU) 0) bb (w3 bb+(By+1)/2)=
            Function.update (Function.update w (cN dU) 0) bb (w bb+(By+2+1)/2):=by
           funext j
           by_cases dT:j=bb
           ·subst dT;simp[w3,w2,Function.update_of_ne jM.symm];omega
           ·by_cases d8:j=cN dU
            ·subst d8;simp[Function.update_of_ne dT]
            ·simp[w3,w2,w1,Function.update_of_ne dT,Function.update_of_ne d8]
          rw[←y8,xl]at iA
          exact ar mz (ar mM (ar w7 iA))
 induction n using Nat.strong_induction_on generalizing np v with
 | h n ih=>
  cases n with
  | zero=>
   have vm:al.step (.main (.fa dU),v)=some (.bJ dU ⟨0,by decide⟩,v):=rfl
   have mz:al.step (.bJ dU ⟨0,by decide⟩,v)=some (.main (.cP dU),v):=by
    simp[a4.step,al,aF,hN]
   have dS:Function.update (Function.update v (cN dU) 0) ft
           (aI ((trNat 0).reverse++np))=v:=by
    funext j
    by_cases dT:j=ft
    ·subst dT;simp[trNat_zero,ui]
    ·by_cases d8:j=cN dU
     ·subst d8;simp[Function.update_of_ne dT,hN]
     ·simp[Function.update_of_ne dT,Function.update_of_ne d8]
   rw[dS]
   exact ar vm (bj mz)
  | succ m=>
   have vm:al.step (.main (.fa dU),v)=some (.bJ dU ⟨0,by decide⟩,v):=rfl
   let v1:=Function.update v (cN dU) m
   have mz:al.step (.bJ dU ⟨0,by decide⟩,v)=some (.bJ dU ⟨1,by decide⟩,v1):=by
    simp[a4.step,al,aF,hN,v1]
   have h2:=DO m v1 (by simp[v1])
   let x9:Bool:=decide (m% 2=0)
   let y9:Γ':=if x9 then .bit1 else .bit0
   let v2:=Function.update (Function.update v1 (cN dU) 0) bb (v1 bb+(m+1)/2)
   have h3:=il (q0:= .fj dU x9 ⟨0,by decide⟩)
    (q1:= .fj dU x9 ⟨1,by decide⟩)
    (vl:= .bL .rev y9 (.fa dU) ⟨0,by decide⟩)
    (cY:=bb) (cB:=cN dU) jM.symm rfl rfl
    ((m+1)/2) v2 (by simp[v2,v1,Function.update_of_ne jM.symm,k0])
   let v3:=Function.update v (cN dU) ((m+1)/2)
   have DP:Function.update (Function.update v2 bb 0) (cN dU) (v2 (cN dU)+(m+1)/2)=v3:=by
    funext j
    by_cases dT:j=cN dU
    ·subst dT;simp[v2,v3,Function.update_of_ne jM]
    ·by_cases d8:j=bb
     ·subst d8;simp[v3,Function.update_of_ne dT,k0]
     ·simp[v2,v1,v3,Function.update_of_ne dT,Function.update_of_ne d8]
   rw[DP]at h3
   have h4:=fN .rev y9 (.fa dU) v3
    (by simp[v3,Function.update_of_ne jM.symm,k0])
   let v4:=Function.update v3 ft (aI (y9::np))
   have DQ:Function.update v3 (aq .rev) (5*v3 (aq .rev)+cF y9)=v4:=by
    simp[aq,v4,v3,Function.update_of_ne xm.symm,ui,aI]
   rw[DQ]at h4
   have h5:=ih ((m+1)/2) (by omega) (y9::np) v4
    (by simp[v4,v3,Function.update_of_ne xm])
    (by simp[v4])
    (by simp[v4,v3,Function.update_of_ne jM.symm,k0])
   have Bz:y9=(if(m+1)% 2=0 then Γ'.bit0 else Γ'.bit1):=by
    dsimp[y9,x9]
    by_cases y8:m% 2=0
    ·have dj:(m+1)% 2≠0:=by omega
     simp[y8,dj]
    ·have wx:(m+1)% 2=0:=by omega
     simp[y8,wx]
   have H6:(trNat (m+1)).reverse++np=(trNat ((m+1)/2)).reverse++(y9::np):=by
    rw[oP (by omega),←Bz]
    simp[List.reverse_cons]
   have dx:Function.update (Function.update v4 (cN dU) 0) ft
           (aI ((trNat ((m+1)/2)).reverse++(y9::np)))=
          Function.update (Function.update v (cN dU) 0) ft
           (aI ((trNat (m+1)).reverse++np)):=by
    rw[H6]
    funext j
    by_cases dT:j=ft
    ·subst dT;simp
    ·by_cases d8:j=cN dU
     ·subst d8;simp[Function.update_of_ne dT]
     ·simp[v4,v3,Function.update_of_ne dT,Function.update_of_ne d8]
   rw[dx]at h5
   exact ar vm (ar mz ((h2.trans h3).trans (h4.trans h5)))
lemma jz(dU:Bool)(np oC:List Γ')(v:Fin aa→ℕ)
  (ui:v ft=aI np)(zU:v e7=aI oC)(k0:v bb=0):
  dy (.main (.cP dU), v)
   (if dU then .main (.de gK none)else .main .i7,
      Function.update (Function.update v ft 0) e7 (aI (np.reverse++oC))):=by
 induction np generalizing oC v with
 | nil=>
  have vm:al.step (.main (.cP dU),v)=
    some (.bT .rev (.cP dU) ⟨0,by decide⟩,v):=rfl
  have h1:=iC .rev (.cP dU) v k0
  have rW:et ⟨v (aq .rev)% 5,Nat.mod_lt _ (by omega)⟩=none:=by
   simp[aq,ui,aI,et]
  have rX:v (aq .rev)/5=0:=by
   simp[aq,ui,aI]
  have dx:Function.update v (aq .rev) (v (aq .rev)/5)=
    Function.update (Function.update v ft 0) e7 (aI ([].reverse++oC)):=by
   rw[rX]
   funext j
   by_cases dT:j=e7
   ·subst dT;simp[aq,zU]
   ·by_cases d8:j=ft
    ·subst d8;simp[aq]
    ·simp[aq,Function.update_of_ne dT,Function.update_of_ne d8]
  rw[rW,dx]at h1
  exact ar vm (by simpa[c1]using h1)
 | cons x xs ih=>
  have vm:al.step (.main (.cP dU),v)=
    some (.bT .rev (.cP dU) ⟨0,by decide⟩,v):=rfl
  have h1:=iC .rev (.cP dU) v k0
  have rW:et ⟨v (aq .rev)% 5,Nat.mod_lt _ (by omega)⟩=some x:=by
   have h:=fw (x::xs)
   dsimp at h
   rw[←h]
   congr 1
   exact Fin.ext (by rw[show v (aq .rev)=aI (x::xs)from ui])
  have rX:v (aq .rev)/5=aI xs:=by
   rw[show v (aq .rev)=aI (x::xs)from ui]
   simpa using gL (x::xs)
  rw[rW,rX]at h1
  dsimp[c1]at h1
  let v1:=Function.update v ft (aI xs)
  have h2:=fN .main x (.cP dU) v1 (by simp[v1,k0])
  let v2:=Function.update v1 e7 (aI (x::oC))
  have DR:Function.update v1 (aq .main) (5*v1 (aq .main)+cF x)=v2:=by
   simp[aq,v2,v1,zU,aI]
  rw[DR]at h2
  have h3:=ih (x::oC) v2 (by simp[v2,v1]) (by simp[v2]) (by simp[v2,v1,k0])
  have dx:Function.update (Function.update v2 ft 0) e7 (aI (xs.reverse++(x::oC)))=
    Function.update (Function.update v ft 0) e7 (aI ((x::xs).reverse++oC)):=by
   simp only[List.reverse_cons,List.append_assoc,List.singleton_append]
   funext j
   by_cases dT:j=e7
   ·subst dT;simp
   ·by_cases d8:j=ft
    ·subst d8;simp
    ·simp[v2,v1,Function.update_of_ne dT,Function.update_of_ne d8]
  rw[dx]at h3
  exact ar vm ((h1.trans h2).trans h3)
def cI(a:ℕ)(stk:K'→List Γ'):Fin aa→ℕ:=
 fun r=>
  if r=rA then a
  else if r=e7 then aI (stk .main)
  else if r=ft then aI (stk .rev)
  else if r=Bn then aI (stk .aux)
  else if r=uf then aI (stk .stack)
  else 0
lemma vn(a:ℕ)(stk:K'→List Γ'):cI a stk rA=a:=rfl
lemma iD(a:ℕ)(stk:K'→List Γ'):cI a stk bb=0:=rfl
lemma dq(a:ℕ)(stk:K'→List Γ')(k:K'):
  cI a stk (aq k)=aI (stk k):=by
 cases k<;>rfl
lemma eT (a:ℕ)(stk:K'→List Γ')(k:K')(L:List Γ'):
  Function.update (cI a stk) (aq k) (aI L)=
   cI a (Function.update stk k L):=by
 funext r
 by_cases hr:r=aq k
 ·subst hr;simp[dq]
 ·rw[Function.update_of_ne hr]
  cases k<;>fin_cases r<;>first | exact absurd rfl hr | rfl
lemma rY(e a:ℕ):
  let v0:Fin aa→ℕ:=fun r=>if r=rA then a else if r=rE then e else 0
  dy (.main .ez, v0)
   (.main (.de gK none),
      cI a (K'.elim (PartrecToTM2.trList [e,a]) [] [] [])):=by
 intro v0
 have h1:=qQ v0 (by simp[v0]) (by simp[v0])
 let v1:=Function.update v0 c4 a
 have tQ:Function.update v0 c4 (v0 rA)=v1:=by simp[v0,v1]
 rw[tQ]at h1
 have mM:al.step (.main .hh,v1)=
   some (.bL .main .cons (.fa false) ⟨0,by decide⟩,v1):=rfl
 have h2:=fN .main .cons (.fa false) v1 (by simp[v1,v0])
 let v2:=Function.update v1 e7 (aI [.cons])
 have rQ:Function.update v1 (aq .main) (5*v1 (aq .main)+cF .cons)=v2:=by
  simp[aq,v2,v1,v0,aI]
 rw[rQ]at h2
 have h3:=kK false a [] v2 (by simp[cN,v2,v1]) (by simp[v2,v1,v0,aI])
  (by simp[v2,v1,v0])
 let v3:=Function.update (Function.update v2 c4 0) ft (aI (trNat a).reverse)
 have H7:Function.update (Function.update v2 (cN false) 0) ft
   (aI ((trNat a).reverse++[]))=v3:=by simp[cN,v3]
 rw[H7]at h3
 have h4:=jz false (trNat a).reverse [.cons] v3
  (by simp[v3]) (by simp[v3,v2]) (by simp[v3,v2,v1,v0])
 let v4:=Function.update (Function.update v3 ft 0) e7 (aI (trList [a]))
 have H8:Function.update (Function.update v3 ft 0) e7
   (aI ((trNat a).reverse.reverse++[.cons]))=v4:=by
  simp[v4,trList]
 simp only[Bool.false_eq_true,↓reduceIte,H8]at h4
 have DL:al.step (.main .i7,v4)=
   some (.bL .main .cons (.fa true) ⟨0,by decide⟩,v4):=rfl
 have h5:=fN .main .cons (.fa true) v4 (by simp[v4,v3,v2,v1,v0])
 let v5:=Function.update v4 e7 (aI (.cons::trList [a]))
 have H9:Function.update v4 (aq .main) (5*v4 (aq .main)+cF .cons)=v5:=by
  simp[aq,v5,v4,aI]
 rw[H9]at h5
 have h6:=kK true e [] v5
  (by simp[cN,v5,v4,v3,v2,v1,v0])
  (by simp[v5,v4,aI])
  (by simp[v5,v4,v3,v2,v1,v0])
 let v6:=Function.update (Function.update v5 rE 0) ft (aI (trNat e).reverse)
 have Ia:Function.update (Function.update v5 (cN true) 0) ft
   (aI ((trNat e).reverse++[]))=v6:=by simp[cN,v6]
 rw[Ia]at h6
 have h7:=jz true (trNat e).reverse (.cons::trList [a]) v6
  (by simp[v6]) (by simp[v6,v5]) (by simp[v6,v5,v4,v3,v2,v1,v0])
 have dx:Function.update (Function.update v6 ft 0) e7
    (aI ((trNat e).reverse.reverse++(.cons::trList [a])))=
   cI a (K'.elim (PartrecToTM2.trList [e,a]) [] [] []):=by
  funext r
  fin_cases r<;>simp[v6,v5,v4,v3,v2,v1,v0,cI,trList,aI,
   rA,c4,rE,e7,ft,Bn,uf]
 simp only[↓reduceIte,dx]at h7
 exact h1.trans (ar mM (h2.trans (h3.trans (h4.trans
  (ar DL (h5.trans (h6.trans h7)))))))
noncomputable def fE(c:j0)(hc:c.l∈Finset.insertNone cd):jy:=
 match hl:c.l with
 | none=> .main .cU
 | some q=>
  have hq:q∈cd:=Finset.some_mem_insertNone.mp (hl▸hc)
  .main (.de ⟨fM q,ed hq⟩ c.var)
lemma oQ (a : ℕ) (s : g8) (hs : s ∈ bE)
  (var:Option Γ')(stk:K'→List Γ'):
  let c':=Turing.TM2.stepAux s var stk
  ∃mL:c'.l∈Finset.insertNone cd,
   dy (.main (.de ⟨s,hs⟩ var),cI a stk)
    (fE c' mL,cI a c'.stk):=by
 induction s generalizing var stk with
 | push k f q ih=>
  have hq:q∈bE:=cf hs (by
   classical
   rw[Turing.TM2.stmts₁]
   exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
  have h0:al.step (.main (.de ⟨.push k f q,hs⟩ var),cI a stk)=
    some (.bL k (f var) (.de ⟨q,hq⟩ var) ⟨0,by decide⟩,cI a stk):=by
   simp[a4.step,al,aF]
  have h1:=fN k (f var) (.de ⟨q,hq⟩ var) (cI a stk) (iD a stk)
  have wW:Function.update (cI a stk) (aq k)
          (5*cI a stk (aq k)+cF (f var))=
    cI a (Function.update stk k (f var::stk k)):=by
   rw[dq,←aI,eT]
  rw[wW]at h1
  obtain⟨mL,h2⟩:=ih hq var (Function.update stk k (f var::stk k))
  exact⟨mL,ar h0 (h1.trans h2)⟩
 | pop k f q ih=>
  have hq:q∈bE:=cf hs (by
   classical
   rw[Turing.TM2.stmts₁]
   exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
  have h0:al.step (.main (.de ⟨.pop k f q,hs⟩ var),cI a stk)=
    some (.bT k (.pZ ⟨.pop k f q,hs⟩ var) ⟨0,by decide⟩,cI a stk):=by
   simp[a4.step,al,aF]
  have h1:=iC k (.pZ ⟨.pop k f q,hs⟩ var) (cI a stk) (iD a stk)
  have fK:et ⟨cI a stk (aq k)% 5,Nat.mod_lt _ (by omega)⟩=(stk k).head? :=by
   convert fw (stk k)using 2
   exact Fin.ext (by rw[dq])
  have kb:cI a stk (aq k)/5=aI (stk k).tail:=by
   rw[dq];exact gL (stk k)
  rw[fK,kb,eT]at h1
  have tz:c1 (.pZ ⟨.pop k f q,hs⟩ var) (stk k).head? =
    .main (.de ⟨q,hq⟩ (f var (stk k).head?)):=by
   simp[c1]
  rw[tz]at h1
  obtain⟨mL,h2⟩:=ih hq (f var (stk k).head?) (Function.update stk k (stk k).tail)
  exact⟨mL,ar h0 (h1.trans h2)⟩
 | peek k f q ih=>
  have hq:q∈bE:=cf hs (by
   classical
   rw[Turing.TM2.stmts₁]
   exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
  have h0:al.step (.main (.de ⟨.peek k f q,hs⟩ var),cI a stk)=
    some (.bT k (.lB ⟨.peek k f q,hs⟩ var) ⟨0,by decide⟩,cI a stk):=by
   simp[a4.step,al,aF]
  have h1:=iC k (.lB ⟨.peek k f q,hs⟩ var) (cI a stk) (iD a stk)
  have fK:et ⟨cI a stk (aq k)% 5,Nat.mod_lt _ (by omega)⟩=(stk k).head? :=by
   convert fw (stk k)using 2
   exact Fin.ext (by rw[dq])
  have kb:cI a stk (aq k)/5=aI (stk k).tail:=by
   rw[dq];exact gL (stk k)
  rw[fK,kb,eT]at h1
  cases ya:stk k with
  | nil=>
   have wW:Function.update stk k (stk k).tail=stk:=by
    rw[ya];simp[Function.update_eq_self_iff,ya]
   rw[wW]at h1
   have tz:c1 (.lB ⟨.peek k f q,hs⟩ var) (stk k).head? =
          .main (.de ⟨q,hq⟩ (f var none)):=by
    simp[c1,ya]
   rw[tz]at h1
   obtain⟨mL,h2⟩:=ih hq (f var none) stk
   refine⟨by simpa[Turing.TM2.stepAux,ya]using mL, ?_⟩
   have aN:=ar h0 (h1.trans h2)
   simpa[Turing.TM2.stepAux,ya]using aN
  | cons x xs=>
   have tz:c1 (.lB ⟨.peek k f q,hs⟩ var) (stk k).head? =
          .bL k x (.de ⟨q,hq⟩ (f var (some x))) ⟨0,by decide⟩:=by
    simp[c1,ya]
   rw[tz]at h1
   have h2:=fN k x (.de ⟨q,hq⟩ (f var (some x)))
    (cI a (Function.update stk k (stk k).tail)) (iD a _)
   have xo:Function.update (cI a (Function.update stk k (stk k).tail)) (aq k)
           (5*cI a (Function.update stk k (stk k).tail) (aq k)+cF x)=
          cI a stk:=by
    rw[dq,Function.update_self,ya,List.tail_cons,←aI,
          eT,Function.update_idem]
    congr 1;funext k'
    by_cases hk:k'=k
    ·subst hk;simp[ya]
    ·simp[Function.update_of_ne hk]
   rw[xo]at h2
   obtain⟨mL,h3⟩:=ih hq (f var (some x)) stk
   refine⟨by simpa[Turing.TM2.stepAux,ya]using mL, ?_⟩
   have aN:=ar h0 ((h1.trans h2).trans h3)
   simpa[Turing.TM2.stepAux,ya]using aN
 | load f q ih=>
  have hq:q∈bE:=cf hs (by
   classical
   rw[Turing.TM2.stmts₁]
   exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
  have h0:al.step (.main (.de ⟨.load f q,hs⟩ var),cI a stk)=
    some (.main (.de ⟨q,hq⟩ (f var)),cI a stk):=by
   simp[a4.step,al,aF]
  obtain⟨mL,h1⟩:=ih hq (f var) stk
  exact⟨mL,ar h0 h1⟩
 | branch p iI iV DS DT=>
  have tx:iI∈bE:=cf hs (by
   classical
   rw[Turing.TM2.stmts₁]
   exact Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))
  have rh:iV∈bE:=cf hs (by
   classical
   rw[Turing.TM2.stmts₁]
   exact Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))
  have h0:al.step (.main (.de ⟨.branch p iI iV,hs⟩ var),cI a stk)=
    some (.main (.de (if p var then⟨iI,tx⟩else⟨iV,rh⟩) var),cI a stk):=by
   simp[a4.step,al,aF]
  cases hp:p var
  ·simp only[hp,Bool.false_eq_true,↓reduceIte]at h0
   obtain⟨mL,h1⟩:=DT rh var stk
   exact⟨by simpa[Turing.TM2.stepAux,hp]using mL,
    by simpa[Turing.TM2.stepAux,hp]using ar h0 h1⟩
  ·simp only[hp,↓reduceIte]at h0
   obtain⟨mL,h1⟩:=DS tx var stk
   exact⟨by simpa[Turing.TM2.stepAux,hp]using mL,
    by simpa[Turing.TM2.stepAux,hp]using ar h0 h1⟩
 | goto f=>
  have Bv:Turing.TM2.SupportsStmt cd (.goto f):=f4 hs
  have c9:f var∈cd:=Bv var
  have mL:(Turing.TM2.stepAux (.goto f) var stk).l∈Finset.insertNone cd:=
   Finset.some_mem_insertNone.mpr c9
  refine⟨mL,bj ?_⟩
  simp[a4.step,al,aF,fE,Turing.TM2.stepAux]
 | halt=>
  have mL:(Turing.TM2.stepAux .halt var stk).l∈Finset.insertNone cd:=by
   simp[Turing.TM2.stepAux]
  refine⟨mL,bj ?_⟩
  simp[a4.step,al,aF,fE,Turing.TM2.stepAux]
lemma oR (a : ℕ) {c₁ c₂ : j0}
  (fX:StateTransition.Reaches (Turing.TM2.step fM) c₁ c₂)
  (lb:c₁.l∈Finset.insertNone cd):
  ∃os:c₂.l∈Finset.insertNone cd,
   dy (fE c₁ lb,cI a c₁.stk) (fE c₂ os,cI a c₂.stk):=by
 induction fX using Relation.ReflTransGen.head_induction_on with
 | refl=>exact⟨lb,Relation.ReflTransGen.refl⟩
 | @head x y q5 _ ih=>
  rcases x with⟨lx,vx,sx⟩
  cases lx with
  | none=>
   simp only[Turing.TM2.step,Option.mem_def]at q5
   cases q5
  | some q=>
   have hq:q∈cd:=Finset.some_mem_insertNone.mp lb
   have FY:y=Turing.TM2.stepAux (fM q) vx sx:=by
    simp only[Turing.TM2.step,Option.mem_def]at q5
    exact(Option.some.inj q5).symm
   subst FY
   obtain⟨hy,aN⟩:=oQ a (fM q) (ed hq) vx sx
   obtain⟨os,pX⟩:=ih hy
   have BA:fE ⟨some q,vx,sx⟩ lb=
          .main (.de ⟨fM q,ed hq⟩ vx):=by
    simp[fE]
   rw[BA]
   exact⟨os,aN.trans pX⟩
lemma gM(e a:ℕ)(b:Bool)
  (mB:(Nat.Partrec.Code.ofNatCode e).eval a=Part.some (if b then 1 else 0)):
  let v0:Fin aa→ℕ:=fun r=>if r=rA then a else if r=rE then e else 0
  ∃qR:Fin aa→ℕ,
   qR rA=a∧
   dy (.main .ez,v0) (if b then .main .cX else .main .kk,qR):=by
 intro v0
 have uO:=PartrecToTM2.tr_eval gJ [e,a]
 rw[qO,mB]at uO
 have c9:(PartrecToTM2.halt [if b then 1 else 0]:j0)∈
   StateTransition.eval (Turing.TM2.step fM) (PartrecToTM2.init gJ [e,a]:j0):=by
  change PartrecToTM2.halt [if b then 1 else 0]∈
   StateTransition.eval (Turing.TM2.step PartrecToTM2.tr) (PartrecToTM2.init gJ [e,a])
  rw[uO]
  simp only[Part.map_eq_map,Part.map_some,pure]
  exact Part.mem_some _
 obtain⟨xp,_⟩:=StateTransition.mem_eval.mp c9
 have DU:=rY e a
 let uP:j0:=PartrecToTM2.init gJ [e,a]
 let oD:j0:=PartrecToTM2.halt [if b then 1 else 0]
 have tA:uP.l∈Finset.insertNone cd:=
  Finset.some_mem_insertNone.mpr fq.1
 obtain⟨xq,BB⟩:=oR a (c₁:=uP) (c₂:=oD) xp tA
 have za:fE uP tA= .main (.de gK none):=by
  simp[fE,uP,PartrecToTM2.init,gK,fM]
 rw[za]at BB
 have zb:fE oD xq= .main .cU:=by
  simp[fE,oD,PartrecToTM2.halt]
 rw[zb]at BB
 let nq:=cI a oD.stk
 have DV:al.step (.main .cU,nq)=
   some (.bT .main .cU ⟨0,by decide⟩,nq):=rfl
 have DW:=iC .main .cU nq (iD a _)
 let qR:=Function.update nq (aq .main) (nq (aq .main)/5)
 have p0:qR rA=a:=by
  simp[qR,aq,nq,vn]
 have DX:c1 .cU
    (et ⟨nq (aq .main)% 5,Nat.mod_lt _ (by omega)⟩)=
   if b then .main .cX else .main .kk:=by
  have fK:et ⟨nq (aq .main)% 5,Nat.mod_lt _ (by omega)⟩=
    (oD.stk .main).head? :=by
   convert fw (oD.stk .main)using 2
   exact Fin.ext (by dsimp[nq];rw[dq])
  rw[fK]
  cases b
  ·simp[oD,PartrecToTM2.halt,trList,trNat_zero,c1]
  ·simp[oD,PartrecToTM2.halt,trList,trNat,trNum,trPosNum,c1]
 rw[DX]at DW
 exact⟨qR,p0,DU.trans (BB.trans (ar DV DW))⟩
noncomputable def aH:ℕ:=Fintype.card jy
lemma bf:0<aH:=by
 unfold aH
 exact Fintype.card_pos_iff.mpr ⟨.main .ez⟩
noncomputable def bg:jy≃Fin aH:=
 let e0:jy≃Fin aH:=Fintype.equivFin jy
 e0.trans (Equiv.swap (e0 (.main .ez)) ⟨0,bf⟩)
lemma eD:
  bg (.main .ez)=⟨0,bf⟩:=by
 dsimp only[bg]
 exact Equiv.swap_apply_left _ _
noncomputable def cx:Fin aH:=
 bg (.main .cX)
lemma mc:cx≠⟨0,bf⟩:=by
 intro h
 have:bg (.main .cX)=bg (.main .ez):=by
  rw[eD];exact h
 have dS:=bg.injective this
 cases dS
noncomputable def aV:List (d3 aH aa):=
 al.aQ bg
noncomputable def aC (e:ℕ):List (d3 (e+aH) aa):=
 ((List.finRange e).map fun i =>
   ⟨⟨i.1,by omega⟩,⟨i.1+1,by have:=bf;omega⟩, .d2 rE⟩)++
 (aV.map fun a=>
   ⟨⟨e+a.fC.1,by omega⟩,⟨e+a.q3.1,by omega⟩,a.op⟩)
lemma fF(e:ℕ):
  (aC e).length=e+aV.length:=by
 unfold aC
 simp
lemma c5(e i:ℕ)(hi:i<e)(h:i<(aC e).length):
  (aC e)[i]'h=
    ⟨⟨i,by omega⟩,⟨i+1,by have:=bf;omega⟩, .d2 rE⟩:=by
 simp only[aC]
 rw[List.getElem_append_left (by simp;exact hi)]
 simp
lemma c6(e i:ℕ)(qB:e≤ i)(h:i<(aC e).length):
  let m:Fin aV.length:=⟨i-e,by have:=fF e;omega⟩
  (aC e)[i]'h=
    ⟨⟨e+(aV[m]).fC.1,by omega⟩,
     ⟨e+(aV[m]).q3.1,by omega⟩,
     (aV[m]).op⟩:=by
 dsimp only
 simp only[aC]
 rw[List.getElem_append_right (by simp;exact qB)]
 simp
noncomputable def eu(e:ℕ):ai:=
 let bH:=e+aH
 let Q:=aa+17+bH
 let eA:Fin Q:=⟨0,by omega⟩
 let aS:(r:ℕ)→ r<aa→Fin Q:=fun r hr=>⟨r,by omega⟩
 let bn:Fin Q:=⟨aa+0,by omega⟩
 let bz:Fin Q:=⟨aa+1,by omega⟩
 let bF:Fin Q:=⟨aa+2,by omega⟩
 let bA:Fin Q:=⟨aa+3,by omega⟩
 let a5:Fin Q:=⟨aa+4,by omega⟩
 let a6:Fin Q:=⟨aa+5,by omega⟩
 let bZ:Fin Q:=⟨aa+6,by omega⟩
 let b0:Fin Q:=⟨aa+7,by omega⟩
 let ck:Fin Q:=⟨aa+8,by omega⟩
 let a3:Fin Q:=⟨aa+9,by omega⟩
 let bB:Fin Q:=⟨aa+10,by omega⟩
 let aP:Fin Q:=⟨aa+11,by omega⟩
 let bk:Fin Q:=⟨aa+12,by omega⟩
 let b3:Fin Q:=⟨aa+13,by omega⟩
 let b4:Fin Q:=⟨aa+14,by omega⟩
 let aZ:Fin Q:=⟨aa+15,by omega⟩
 let bC:Fin Q:=⟨aa+16,by omega⟩
 let bt:Fin bH→Fin Q:=fun q=>⟨aa+17+q.1,by omega⟩
 let nr:Fin bH:=⟨0,by have:=bf;omega⟩
 let ri:Fin bH:=⟨e+cx.1,by omega⟩
 let base:List (d3 Q aa):=
  [⟨bt ri,eA, .d0⟩,
   ⟨bt ri,eA, .d0⟩,
   ⟨a5,a6, .d0⟩,
   ⟨a5,a5, .d2 ⟨1,by decide⟩⟩,
   ⟨eA,aS 1 (by decide), .d0⟩,
   ⟨bn,bz, .gg ⟨0,by decide⟩⟩,
   ⟨bz,bn, .d2 ⟨1,by decide⟩⟩,
   ⟨bn,bF, .aY ⟨0,by decide⟩⟩,
   ⟨bF,bA, .gg ⟨1,by decide⟩⟩,
   ⟨bA,bF, .d2 ⟨0,by decide⟩⟩,
   ⟨bF,a5, .aY ⟨1,by decide⟩⟩,
   ⟨a6,bZ, .gg ⟨0,by decide⟩⟩,
   ⟨bZ,b0, .d2 ⟨2,by decide⟩⟩,
   ⟨b0,a6, .d2 ⟨2,by decide⟩⟩,
   ⟨a6,ck, .aY ⟨0,by decide⟩⟩,
   ⟨ck,a3, .d2 ⟨2,by decide⟩⟩,
   ⟨a3,bB, .gg ⟨2,by decide⟩⟩,
   ⟨bB,a3, .d2 ⟨0,by decide⟩⟩,
   ⟨a3,aP, .aY ⟨2,by decide⟩⟩,
   ⟨aP,bk, .gg ⟨1,by decide⟩⟩,
   ⟨aP,bt nr, .aY ⟨1,by decide⟩⟩,
   ⟨bk,b3, .gg ⟨0,by decide⟩⟩,
   ⟨b3,b4, .d2 ⟨2,by decide⟩⟩,
   ⟨b4,bk, .d2 ⟨2,by decide⟩⟩,
   ⟨bk,aZ, .aY ⟨0,by decide⟩⟩,
   ⟨aZ,bC, .gg ⟨2,by decide⟩⟩,
   ⟨bC,aZ, .d2 ⟨0,by decide⟩⟩,
   ⟨aZ,aP, .aY ⟨2,by decide⟩⟩]
 let Ib:List (d3 Q aa):=
  (List.finRange (aa-1)).flatMap fun i=>
    let r:ℕ:=i.1+1
    have hr:r<aa:=by omega
    let vK:Fin Q:=aS r hr
    let yg:Fin Q:=if h:r+1<aa then aS (r+1) h else bn
    [⟨vK,vK, .gg ⟨r,hr⟩⟩,⟨vK,yg, .aY ⟨r,hr⟩⟩]
 let BC:List (d3 Q aa):=
  (aC e).map fun a=>⟨bt a.fC,bt a.q3,a.op⟩
 { bH := Q
   ah:=aa
   ak:=base++Ib++BC}
lemma i0(e:ℕ):
  ∀a∈aC e,a.fC≠⟨e+cx.1,by omega⟩:=by
 intro a ha je
 unfold aC at ha
 rw[List.mem_append]at ha
 rcases ha with ka | xr
 ·rw[List.mem_map]at ka
  rcases ka with⟨i,_,rfl⟩
  have:=congrArg Fin.val je;dsimp at this;omega
 ·rw[List.mem_map]at xr
  rcases xr with⟨b,hb,rfl⟩
  have dA:=congrArg Fin.val je;dsimp at dA
  have DY:b.fC=cx:=Fin.ext (by omega)
  exact al.lz bg (q:= .main .cX) rfl b hb DY
lemma nt(e:ℕ):
  ∀(i j:Fin (aC e).length)
   (c c₁ c₂:Fin (e+aH)×(Fin aa→RegVal)),
   ((aC e)[i]).ab c c₁→
   ((aC e)[j]).ab c c₂→i=j:=by
 intro i j c c₁ c₂ h1 h2
 have yk:=fF e
 by_cases hi:i.1<e<;>by_cases hj:j.1<e
 ·have BD:(aC e)[i]=
    ⟨⟨i.1,by omega⟩,⟨i.1+1,by have:=bf;omega⟩, .d2 rE⟩:=
   c5 e i.1 hi i.2
  have BE:(aC e)[j]=
    ⟨⟨j.1,by omega⟩,⟨j.1+1,by have:=bf;omega⟩, .d2 rE⟩:=
   c5 e j.1 hj j.2
  rw[BD]at h1;rw[BE]at h2
  have:=congrArg Fin.val (h1.1.symm.trans h2.1);dsimp at this
  exact Fin.ext this
 ·have BD:=c5 e i.1 hi i.2
  have BE:=c6 e j.1 (by omega) j.2
  change((aC e)[i.1]'i.2).ab c c₁ at h1
  change((aC e)[j.1]'j.2).ab c c₂ at h2
  rw[BD]at h1;rw[BE]at h2
  have:=congrArg Fin.val (h1.1.symm.trans h2.1);dsimp at this;omega
 ·have BD:=c6 e i.1 (by omega) i.2
  have BE:=c5 e j.1 hj j.2
  change((aC e)[i.1]'i.2).ab c c₁ at h1
  change((aC e)[j.1]'j.2).ab c c₂ at h2
  rw[BD]at h1;rw[BE]at h2
  have:=congrArg Fin.val (h1.1.symm.trans h2.1);dsimp at this;omega
 ·let mi:Fin aV.length:=⟨i.1-e,by omega⟩
  let mj:Fin aV.length:=⟨j.1-e,by omega⟩
  have BD:=c6 e i.1 (by omega) i.2
  have BE:=c6 e j.1 (by omega) j.2
  change((aC e)[i.1]'i.2).ab c c₁ at h1
  change((aC e)[j.1]'j.2).ab c c₂ at h2
  rw[BD]at h1;rw[BE]at h2
  have je:(aV[mi]).fC=(aV[mj]).fC:=Fin.ext (by
   have:=congrArg Fin.val (h1.1.symm.trans h2.1)
   dsimp[mi,mj]at this⊢;omega)
  have BF:mi=mj:=al.nj bg mi mj
   ((aV[mi]).fC,c.2) ((aV[mi]).q3,c₁.2) ((aV[mj]).q3,c₂.2)
   ⟨rfl,rfl,h1.2.2⟩ ⟨je,rfl,h2.2.2⟩
  have dA:=congrArg Fin.val BF
  dsimp[mi,mj]at dA
  exact Fin.ext (by omega)
lemma km (e a : ℕ) (D : List ℕ → Bool)
  (mB:(Nat.Partrec.Code.ofNatCode e).eval a=Part.some (if D (bc a)then 1 else 0))
  (hD:D (bc a)=true):
  ∃(cb:ℕ) (dd:Fin (cb+1)→Fin (e+aH)×(Fin aa→RegVal))
   (dc:Fin cb→Fin (aC e).length),
   (∀i:Fin cb,((aC e)[dc i]).ab (dd i.castSucc) (dd i.succ))∧
   dd 0=(⟨0,by have:=bf;omega⟩,
      fun r=>RegVal.ray 0 (if r.1=0 then a else 0))∧
   (dd (Fin.last cb)).1=⟨e+cx.1,by omega⟩∧
   (∀r:Fin aa,∃n,(dd (Fin.last cb)).2 r=RegVal.ray 0 n)∧
   (dd (Fin.last cb)).2 ⟨0,by decide⟩=RegVal.ray 0 a:=by
 have BG:(Nat.Partrec.Code.ofNatCode e).eval a=Part.some (if true then 1 else 0):=by
  simpa[hD]using mB
 obtain⟨qR,p0,rZ⟩:=gM e a true BG
 simp only[↓reduceIte]at rZ
 obtain⟨dW,ct,ej,BH,nr,uj⟩:=
  al.pV bg (fun _=>0) rZ
 let jA:ℕ→Fin aa→ℕ:=
  fun k r=>if r=rA then a else if r=rE then k else 0
 let fG (c:Fin aH×(Fin aa→RegVal)):
   Fin (e+aH)×(Fin aa→RegVal):=
  (⟨e+c.1.1,by omega⟩,c.2)
 have Cp:(aC e).length=e+aV.length:=fF e
 have EI:aV.length=(al.aQ bg).length:=rfl
 refine⟨e+dW,
  fun i=>
   if h:i.1<e then(⟨i.1,by omega⟩,aX (fun _=>0) (jA i.1))
   else fG (ct ⟨i.1-e,by omega⟩),
  fun i=>
   if h:i.1<e then⟨i.1,by omega⟩
   else⟨e+(ej ⟨i.1-e,by omega⟩).1,by
    have:=(ej ⟨i.1-e,by omega⟩).2;omega⟩,
  ?_, ?_, ?_, ?_, ?_⟩
 ·intro i
  by_cases hi:i.1<e
  ·simp only[hi,↓reduceDIte,Fin.val_castSucc,Fin.val_succ]
   have gE:=c5 e i.1 hi (by omega)
   change((aC e)[i.1]'(by omega)).ab _ _
   rw[gE]
   by_cases kW:i.1+1<e
   ·simp only[kW,↓reduceDIte]
    refine⟨rfl,rfl, ?_⟩
    funext r
    by_cases hr:r=rE
    ·subst hr;simp[aX,jA,RegVal.succ]
    ·simp[aX,jA,hr]
   ·simp only[kW,↓reduceDIte]
    have bY:i.1+1=e:=by omega
    have ox:ct ⟨i.1+1-e,by omega⟩=ct 0:=
          congrArg ct (Fin.ext (by dsimp;omega))
    rw[ox,nr]
    refine⟨rfl,Fin.ext (by dsimp[fG];rw[eD];dsimp;omega), ?_⟩
    dsimp only[fG]
    funext r
    by_cases hr:r=rE
    ·subst hr;simp[aX,jA,RegVal.succ,bY]
    ·simp[aX,jA,hr]
  ·have kW:¬(i.1+1<e):=by omega
   simp only[hi,kW,↓reduceDIte,Fin.val_castSucc,Fin.val_succ]
   have hj:i.1-e<dW:=by omega
   have gE:=c6 e (e+(ej ⟨i.1-e,hj⟩).1) (by omega)
    (by have:=(ej ⟨i.1-e,hj⟩).2;omega)
   change((aC e)[e+(ej ⟨i.1-e,hj⟩).1]'(by
    have:=(ej ⟨i.1-e,hj⟩).2;omega)).ab _ _
   rw[gE]
   have hv:=BH ⟨i.1-e,hj⟩
   have tn:ct ⟨i.1-e,by omega⟩=ct (⟨i.1-e,hj⟩:Fin dW).castSucc:=
    congrArg ct (Fin.ext rfl)
   have DZ:ct ⟨i.1+1-e,by omega⟩=ct (⟨i.1-e,hj⟩:Fin dW).succ:=
    congrArg ct (Fin.ext (by dsimp;omega))
   let xt:Fin aV.length:=
    ⟨e+(ej ⟨i.1-e,hj⟩).1-e,by have:=(ej ⟨i.1-e,hj⟩).2;omega⟩
   have BI:xt=ej ⟨i.1-e,hj⟩:=Fin.ext (by dsimp[xt];omega)
   rw[tn,DZ]
   have pJ:(aV[xt]).fC=
          (al.aQ bg)[ej ⟨i.1-e,hj⟩].fC:=
    congrArg (fun cG:Fin aV.length=>(aV[cG]).fC) BI
   have BJ:(aV[xt]).q3=
          (al.aQ bg)[ej ⟨i.1-e,hj⟩].q3:=
    congrArg (fun cG:Fin aV.length=>(aV[cG]).q3) BI
   have D0:(aV[xt]).op=
          (al.aQ bg)[ej ⟨i.1-e,hj⟩].op:=
    congrArg (fun cG:Fin aV.length=>(aV[cG]).op) BI
   refine⟨Fin.ext (by dsimp only[fG];rw[pJ];exact congrArg (fun x:Fin aH=>e+x.1) hv.1),
    Fin.ext (by dsimp only[fG];rw[BJ];exact congrArg (fun x:Fin aH=>e+x.1) hv.2.1),
    by dsimp only[fG];rw[D0];exact hv.2.2⟩
 ·by_cases he:0<e
  ·simp only[Fin.val_zero,he,↓reduceDIte]
   apply Prod.ext
   ·exact Fin.ext rfl
   ·funext r
    by_cases vf:r.1=0
    ·have xu:r=rA:=Fin.ext vf;subst xu;simp[aX,jA,rA]
    ·have xu:r≠rA:=fun h=>vf (congrArg Fin.val h)
     simp[aX,jA,vf,xu]
  ·have EJ:e=0:=by omega
   simp only[Fin.val_zero,he,↓reduceDIte]
   have ox:ct ⟨0-e,by omega⟩=ct 0:=congrArg ct (Fin.ext (by simp))
   rw[ox,nr]
   apply Prod.ext
   ·apply Fin.ext;dsimp[fG];rw[eD];simp[EJ]
   ·dsimp only[fG]
    funext r
    by_cases vf:r.1=0
    ·have xu:r=rA:=Fin.ext vf;subst xu;simp[aX,rA]
    ·have xu:r≠rA:=fun h=>vf (congrArg Fin.val h)
     simp[aX,vf,xu,EJ]
 ·have kY:¬(e+dW<e):=by omega
  simp only[Fin.val_last,kY,↓reduceDIte]
  have fR:ct ⟨e+dW-e,by omega⟩=ct (Fin.last dW):=
   congrArg ct (Fin.ext (by dsimp;omega))
  rw[fR,uj];rfl
 ·intro r
  have kY:¬(e+dW<e):=by omega
  simp only[Fin.val_last,kY,↓reduceDIte]
  have fR:ct ⟨e+dW-e,by omega⟩=ct (Fin.last dW):=
   congrArg ct (Fin.ext (by dsimp;omega))
  rw[fR,uj]
  exact⟨qR r,rfl⟩
 ·have kY:¬(e+dW<e):=by omega
  simp only[Fin.val_last,kY,↓reduceDIte]
  have fR:ct ⟨e+dW-e,by omega⟩=ct (Fin.last dW):=
   congrArg ct (Fin.ext (by dsimp;omega))
  rw[fR,uj]
  change aX (fun _=>0) qR rA=RegVal.ray 0 a
  simp[aX,p0]
lemma md (e : ℕ) (D : List ℕ → Bool)
  (mB:∀a:ℕ,(Nat.Partrec.Code.ofNatCode e).eval a=
    Part.some (if D (bc a)then 1 else 0)):
  ∀(aW:Fin aa→ℕ) (a:ℕ) (cb:ℕ)
   (dd:Fin (cb+1)→Fin (e+aH)×(Fin aa→RegVal))
   (dc:Fin cb→Fin (aC e).length),
   (∀i:Fin cb,((aC e)[dc i]).ab (dd i.castSucc) (dd i.succ))→
   dd 0=(⟨0,by have:=bf;omega⟩,
      fun r=>RegVal.ray (aW r) (if r.1=0 then a else 0))→
   (dd (Fin.last cb)).1=⟨e+cx.1,by omega⟩→
   D (bc a)=true∧
   (dd (Fin.last cb)).2 ⟨0,by decide⟩=RegVal.ray (aW ⟨0,by decide⟩) a:=by
 intro aW a cb dd dc dA h0 fR
 have lC:∀(cG:Fin (aC e).length)
   (c₁ c₂:Fin (e+aH)×(Fin aa→RegVal)),
   ((aC e)[cG]).ab c₁ c₂→
   (c₁.1.1<e→c₂.1.1=c₁.1.1+1∧c₂.2=Function.update c₁.2 rE (c₁.2 rE).succ)∧
   (e≤c₁.1.1→∃m:Fin aV.length,
     ∃iI iV:Fin aH,
          c₁.1.1=e+iI.1∧c₂.1.1=e+iV.1∧
          (aV[m]).ab (iI,c₁.2) (iV,c₂.2)):=by
  intro cG c₁ c₂ hv
  have c9:(aC e)[cG]∈aC e:=List.getElem_mem cG.2
  unfold aC at c9
  rw[List.mem_append]at c9
  rcases c9 with Ci | GI
  ·rw[List.mem_map]at Ci
   rcases Ci with⟨k,_,dS⟩
   have sB:(⟨⟨k.1,by omega⟩,⟨k.1+1,by have:=bf;omega⟩, .d2 rE⟩:
          d3 (e+aH) aa).ab c₁ c₂:=dS▸hv
   constructor
   ·intro _
    have h1:=congrArg Fin.val sB.1
    have h2:=congrArg Fin.val sB.2.1
    dsimp at h1 h2
    exact⟨by omega,sB.2.2⟩
   ·intro qB
    have h1:=congrArg Fin.val sB.1;dsimp at h1;omega
  ·rw[List.mem_map]at GI
   rcases GI with⟨b,hb,dS⟩
   have sB:(⟨⟨e+b.fC.1,by omega⟩,⟨e+b.q3.1,by omega⟩,b.op⟩:
          d3 (e+aH) aa).ab c₁ c₂:=dS▸hv
   rw[List.mem_iff_getElem]at hb
   rcases hb with⟨m,hm,rfl⟩
   constructor
   ·intro ef
    have h1:=congrArg Fin.val sB.1;dsimp at h1;omega
   ·intro _
    have h1:=congrArg Fin.val sB.1
    have h2:=congrArg Fin.val sB.2.1
    dsimp at h1 h2
    exact⟨⟨m,hm⟩,(aV[m]'hm).fC,(aV[m]'hm).q3,h1,h2,rfl,rfl,sB.2.2⟩
 let jA:ℕ→Fin aa→ℕ:=
  fun k r=>if r=rA then a else if r=rE then k else 0
 have ka:∀k (hk:k≤e) (Ic:k≤cb),
   dd ⟨k,by omega⟩=(⟨k,by have:=bf;omega⟩,aX aW (jA k)):=by
  intro k hk Ic
  induction k with
  | zero=>
   have hz:(⟨0,by omega⟩:Fin (cb+1))=0:=Fin.ext rfl
   rw[hz,h0]
   apply Prod.ext
   ·exact Fin.ext rfl
   ·funext r
    by_cases vf:r.1=0
    ·have xu:r=rA:=Fin.ext vf;subst xu;simp[aX,jA,rA]
    ·have xu:r≠rA:=fun h=>vf (congrArg Fin.val h)
     simp[aX,jA,vf,xu]
  | succ k ih=>
   have vT:=ih (by omega) (by omega)
   have hv:=dA ⟨k,by omega⟩
   have jc:(⟨k,by omega⟩:Fin cb).castSucc=⟨k,by omega⟩:=Fin.ext rfl
   have i8:(⟨k,by omega⟩:Fin cb).succ=⟨k+1,by omega⟩:=Fin.ext rfl
   rw[jc,i8,vT]at hv
   obtain⟨h1,h2⟩:=(lC _ _ _ hv).1 (by dsimp;omega)
   apply Prod.ext
   ·exact Fin.ext (by dsimp at h1⊢;omega)
   ·rw[h2]
    funext r
    by_cases hr:r=rE
    ·subst hr;simp[aX,jA,RegVal.succ]
    ·simp[aX,jA,hr]
 have zV:e≤cb:=by
  by_contra ef
  have m0:=ka cb (by omega) le_rfl
  have GA:(⟨cb,by omega⟩:Fin (cb+1))=Fin.last cb:=Fin.ext rfl
  rw[GA]at m0
  have h1:=congrArg (fun x:Fin (e+aH)×(Fin aa→RegVal)=>x.1.1) m0
  rw[fR]at h1;dsimp at h1;omega
 let dW:=cb-e
 have zc:∀k:Fin (dW+1),e≤(dd ⟨e+k.1,by omega⟩).1.1:=by
  intro k
  induction k using Fin.induction with
  | zero=>
   have:=ka e le_rfl zV
   have h1:=congrArg (fun x:Fin (e+aH)×(Fin aa→RegVal)=>x.1.1) this
   simpa using h1.ge
  | succ k ih=>
   have hv:=dA ⟨e+k.1,by omega⟩
   have jc:(⟨e+k.1,by omega⟩:Fin cb).castSucc=⟨e+k.1,by omega⟩:=Fin.ext rfl
   have i8:(⟨e+k.1,by omega⟩:Fin cb).succ=⟨e+(k.1+1),by omega⟩:=
    Fin.ext (by dsimp;omega)
   rw[jc,i8]at hv
   obtain⟨_,_,iV,_,rh,_⟩:=(lC _ _ _ hv).2 ih
   change e≤(dd ⟨e+(k.1+1),by omega⟩).1.1
   omega
 let ct:Fin (dW+1)→Fin aH×(Fin aa→RegVal):=
  fun k=>(⟨(dd ⟨e+k.1,by omega⟩).1.1-e,by
   have:=(dd ⟨e+k.1,by omega⟩).1.2;have:=bf;omega⟩,
   (dd ⟨e+k.1,by omega⟩).2)
 have pL:∀k:Fin dW,∃m:Fin (al.aQ bg).length,
   ((al.aQ bg)[m]).ab (ct k.castSucc) (ct k.succ):=by
  intro k
  have hv:=dA ⟨e+k.1,by omega⟩
  have jc:(⟨e+k.1,by omega⟩:Fin cb).castSucc=⟨e+k.1,by omega⟩:=Fin.ext rfl
  have i8:(⟨e+k.1,by omega⟩:Fin cb).succ=⟨e+(k.1+1),by omega⟩:=
   Fin.ext (by dsimp;omega)
  rw[jc,i8]at hv
  obtain⟨m,iI,iV,tx,rh,FZ⟩:=(lC _ _ _ hv).2 (zc k.castSucc)
  refine⟨m, ?_⟩
  have F0:(ct k.castSucc).1=iI:=Fin.ext (by dsimp[ct];omega)
  have Bf:(ct k.succ).1=iV:=Fin.ext (by dsimp[ct];omega)
  exact⟨F0.trans FZ.1,Bf.trans FZ.2.1,FZ.2.2⟩
 choose ej zd using pL
 have D1:ct 0=(bg (.main .ez),aX aW (jA e)):=by
  have hc:=ka e le_rfl zV
  apply Prod.ext
  ·rw[eD]
   apply Fin.ext
   dsimp[ct]
   have h1:=congrArg (fun x:Fin (e+aH)×(Fin aa→RegVal)=>x.1.1) hc
   dsimp at h1;omega
  ·dsimp[ct]
   have h2:=congrArg Prod.snd hc
   simpa using h2
 have xv:(ct (Fin.last dW)).1=bg (.main .cX):=by
  apply Fin.ext
  dsimp[ct,cx]
  have dB:(⟨e+dW,by omega⟩:Fin (cb+1))=Fin.last cb:=Fin.ext (by dsimp[dW];omega)
  rw[dB,fR];dsimp[cx];omega
 obtain⟨qR,p0,rZ⟩:=gM e a (D (bc a)) (mB a)
 have pW:al.pT (if D (bc a)then .main .cX else .main .kk)= .halt:=by
  cases D (bc a)<;>rfl
 obtain⟨BK,ze⟩:=al.qN bg aW rZ pW rfl
  zd D1 xv
 have lv:D (bc a)=true:=by
  cases hD:D (bc a)
  ·simp[hD]at BK
  ·rfl
 refine⟨lv, ?_⟩
 have dB:(⟨e+dW,by omega⟩:Fin (cb+1))=Fin.last cb:=Fin.ext (by dsimp[dW];omega)
 have h2:=congrArg Prod.snd ze
 dsimp[ct]at h2
 rw[dB]at h2
 change(dd (Fin.last cb)).2 rA=RegVal.ray (aW rA) a
 rw[h2]
 simp[aX,p0]
end qP
lemma lD(e:ℕ)(D:List ℕ→Bool)
  (mB:∀a:ℕ,(Nat.Partrec.Code.ofNatCode e).eval a=
    Part.some (if D (bc a)then 1 else 0)):
  ∃af:ag D,eu e=af.c0:=by
 let af:ag D:=
  { ah := aa
    dJ:=by decide
    bH:=e+aH
    ez:=⟨0,by have:=bf;omega⟩
    cX:=⟨e+cx.1,by omega⟩
    pg:=by
     intro h
     have h1:=congrArg Fin.val h;dsimp at h1
     have h2:cx.1≠0:=fun hz=>mc (Fin.ext hz)
     omega
    ak:=aC e
    mx:=i0 e
    Gr:=nt e
    sound:=md e D mB
    m2:=fun a hD=>km e a D (mB a) hD}
 exact⟨af,rfl⟩
lemma i1:
  Primrec (fun e:ℕ=>(eu e).aJ):=by
 let C:ℕ:=aa+17
 let nv:ℕ→List (ℕ×ℕ×ℕ×ℕ):=fun e=>
  [(C+(e+cx.1),0,3,0),
   (C+(e+cx.1),0,3,0),
   (aa+4,aa+5,3,0),
   (aa+4,aa+4,0,1),
   (0,1,3,0),
   (aa+0,aa+1,1,0),
   (aa+1,aa+0,0,1),
   (aa+0,aa+2,2,0),
   (aa+2,aa+3,1,1),
   (aa+3,aa+2,0,0),
   (aa+2,aa+4,2,1),
   (aa+5,aa+6,1,0),
   (aa+6,aa+7,0,2),
   (aa+7,aa+5,0,2),
   (aa+5,aa+8,2,0),
   (aa+8,aa+9,0,2),
   (aa+9,aa+10,1,2),
   (aa+10,aa+9,0,0),
   (aa+9,aa+11,2,2),
   (aa+11,aa+12,1,1),
   (aa+11,C+0,2,1),
   (aa+12,aa+13,1,0),
   (aa+13,aa+14,0,2),
   (aa+14,aa+12,0,2),
   (aa+12,aa+15,2,0),
   (aa+15,aa+16,1,2),
   (aa+16,aa+15,0,0),
   (aa+15,aa+11,2,2)]
 let nx:List (ℕ×ℕ×ℕ×ℕ):=
  (List.finRange (aa-1)).flatMap fun i=>
    let r:ℕ:=i.1+1
    let yg:ℕ:=if r+1<aa then r+1 else aa+0
    [(r,r,1,r),(r,yg,2,r)]
 let lE:List (ℕ×ℕ×ℕ×ℕ):=
  aV.map fun a=>(a.fC.1,a.q3.1,a.op.aJ.1,a.op.aJ.2)
 let zW:ℕ→ℕ×ℕ×List (ℕ×ℕ×ℕ×ℕ):=fun e=>
  (C+(e+aH),aa,
    nv e++nx++
     ((List.range e).map fun i=>(C+i,C+(i+1),0,rE.1))++
     (lE.map fun t=>(C+(e+t.1),C+(e+t.2.1),t.2.2.1,t.2.2.2)))
 have dS:(fun e:ℕ=>(eu e).aJ)=zW:=by
  funext e
  dsimp only[ai.aJ,eu,zW]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  dsimp only
  unfold aC
  simp only[List.map_append,List.append_assoc]
  refine congrArg₂ (·++·) (by simp[nv,aA.aJ,C]) ?_
  refine congrArg₂ (·++·) ?_ (congrArg₂ (·++·) ?_ ?_)
  ·simp only[nx,List.map_flatMap]
   congr 1;funext i
   split_ifs<;>simp[aA.aJ]
  ·simp only[List.map_map]
   apply List.ext_getElem
   ·simp
   ·intro i h1 h2
    simp[aA.aJ,C]
  ·simp only[lE,List.map_map]
   apply List.map_congr_left
   intro a _
   simp[C]
 rw[dS]
 have zf:Primrec (fun e:ℕ=>C+(e+aH)):=
  Primrec.nat_add.comp (Primrec.const C) (Primrec.nat_add.comp Primrec.id (Primrec.const aH))
 have yX:Primrec (fun e:ℕ=>C+(e+cx.1)):=
  Primrec.nat_add.comp (Primrec.const C) (Primrec.nat_add.comp Primrec.id (Primrec.const cx.1))
 have rj:Primrec (fun e:ℕ=>(C+(e+cx.1),0,3,0)):=
  yX.pair (Primrec.const (0,3,0))
 have D3:Primrec nv:=by
  let xw:List (ℕ×ℕ×ℕ×ℕ):=
   [(aa+4,aa+5,3,0),
    (aa+4,aa+4,0,1),
    (0,1,3,0),
    (aa+0,aa+1,1,0),
    (aa+1,aa+0,0,1),
    (aa+0,aa+2,2,0),
    (aa+2,aa+3,1,1),
    (aa+3,aa+2,0,0),
    (aa+2,aa+4,2,1),
    (aa+5,aa+6,1,0),
    (aa+6,aa+7,0,2),
    (aa+7,aa+5,0,2),
    (aa+5,aa+8,2,0),
    (aa+8,aa+9,0,2),
    (aa+9,aa+10,1,2),
    (aa+10,aa+9,0,0),
    (aa+9,aa+11,2,2),
    (aa+11,aa+12,1,1),
    (aa+11,C+0,2,1),
    (aa+12,aa+13,1,0),
    (aa+13,aa+14,0,2),
    (aa+14,aa+12,0,2),
    (aa+12,aa+15,2,0),
    (aa+15,aa+16,1,2),
    (aa+16,aa+15,0,0),
    (aa+15,aa+11,2,2)]
  have hb:nv=fun e=>(C+(e+cx.1),0,3,0)::
    (C+(e+cx.1),0,3,0)::xw:=rfl
  rw[hb]
  exact Primrec.list_cons.comp rj (Primrec.list_cons.comp rj (Primrec.const xw))
 have BL:Primrec (fun e:ℕ=>(List.range e).map fun i=>(C+i,C+(i+1),0,rE.1)):=by
  refine Primrec.list_map Primrec.list_range ?_
  exact(Primrec.nat_add.comp (Primrec.const C) Primrec.snd).pair
   ((Primrec.nat_add.comp (Primrec.const C) (Primrec.succ.comp Primrec.snd)).pair
     (Primrec.const (0,rE.1)))
 have BM:Primrec (fun e:ℕ=>lE.map fun t=>(C+(e+t.1),C+(e+t.2.1),t.2.2.1,t.2.2.2)):=by
  refine Primrec.list_map (Primrec.const lE) ?_
  exact(Primrec.nat_add.comp (Primrec.const C)
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).pair
   ((Primrec.nat_add.comp (Primrec.const C)
      (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
     ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
       (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
 have zg:Primrec (fun e:ℕ=>
   nv e++nx++
    ((List.range e).map fun i=>(C+i,C+(i+1),0,rE.1))++
    (lE.map fun t=>(C+(e+t.1),C+(e+t.2.1),t.2.2.1,t.2.2.2))):=
  Primrec.list_append.comp
   (Primrec.list_append.comp
     (Primrec.list_append.comp D3 (Primrec.const nx))
     BL)
   BM
 exact zf.pair ((Primrec.const aa).pair zg)
lemma ny:Primrec b9:=by
 let step:Unit→List (ℕ×ℕ)→Option (ℕ×ℕ):=fun _ ih=>
  let n:=ih.length
  if n=0 then some (0,0)
  else if n% 2=0 then
   (ih[n/2]?).map fun p=>(p.1,p.2+1)
  else
   some (n/2,0)
 have aN:Primrec₂ step:=by
  have gC:Primrec (fun x:Unit×List (ℕ×ℕ)=>x.2.length):=
   Primrec.list_length.comp Primrec.snd
  have zX:Primrec (fun x:Unit×List (ℕ×ℕ)=>x.2.length/2):=
   Primrec.nat_div.comp gC (Primrec.const 2)
  have gE:Primrec (fun x:Unit×List (ℕ×ℕ)=>x.2[x.2.length/2]?):=
   Primrec.list_getElem?.comp Primrec.snd zX
  have sX:Primrec (fun x:Unit×List (ℕ×ℕ)=>
    (x.2[x.2.length/2]?).map fun p=>(p.1,p.2+1)):=
   Primrec.option_map gE
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
  have Ap:Primrec (fun x:Unit×List (ℕ×ℕ)=>some (x.2.length/2,0)):=
   Primrec.option_some.comp (zX.pair (Primrec.const 0))
  have vo:PrimrecPred (fun x:Unit×List (ℕ×ℕ)=>x.2.length% 2=0):=
   Primrec.eq.comp (Primrec.nat_mod.comp gC (Primrec.const 2)) (Primrec.const 0)
  have n6:PrimrecPred (fun x:Unit×List (ℕ×ℕ)=>x.2.length=0):=
   Primrec.eq.comp gC (Primrec.const 0)
  exact Primrec.ite n6 (Primrec.const (some (0,0)))
   (Primrec.ite vo sX Ap)
 have fB:=Primrec.nat_strong_rec (fun(_:Unit) n=>b9 n) aN fun _ n=>by
  cases n with
  | zero=>simp[step,b9]
  | succ m=>
   have dj:m+1≠0:=by omega
   simp only[step,List.length_map,List.length_range,dj,↓reduceIte]
   by_cases wx:(m+1)% 2=0
   ·have ef:(m+1)/2< m+1:=Nat.div_lt_self (by omega) (by omega)
    simp only[wx,↓reduceIte,List.getElem?_map,List.getElem?_range ef,Option.map_some]
    conv_rhs=>unfold b9
    simp[wx]
   ·simp only[wx,↓reduceIte]
    conv_rhs=>unfold b9
    simp[wx]
 exact fB.comp (Primrec.const ()) Primrec.id
lemma nA:Primrec bc:=by
 let step:Unit→List (List ℕ)→Option (List ℕ):=fun _ ih=>
  let n:=ih.length
  if n=0 then some []
  else
   let p:=b9 n
   (ih[p.1]?).map fun l=>l++[p.2]
 have aN:Primrec₂ step:=by
  have gC:Primrec (fun x:Unit×List (List ℕ)=>x.2.length):=
   Primrec.list_length.comp Primrec.snd
  have Al:Primrec (fun x:Unit×List (List ℕ)=>b9 x.2.length):=
   ny.comp gC
  have gE:Primrec (fun x:Unit×List (List ℕ)=>x.2[(b9 x.2.length).1]?):=
   Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp Al)
  have sX:Primrec (fun x:Unit×List (List ℕ)=>
    (x.2[(b9 x.2.length).1]?).map fun l=>l++[(b9 x.2.length).2]):=
   Primrec.option_map gE
    (Primrec.list_concat.comp Primrec.snd (Primrec.snd.comp (Al.comp Primrec.fst)))
  have n6:PrimrecPred (fun x:Unit×List (List ℕ)=>x.2.length=0):=
   Primrec.eq.comp gC (Primrec.const 0)
  exact Primrec.ite n6 (Primrec.const (some [])) sX
 have fB:=Primrec.nat_strong_rec (fun(_:Unit) n=>bc n) aN fun _ n=>by
  cases n with
  | zero=>simp[step,bc]
  | succ m=>
   have dj:m+1≠0:=by omega
   have ef:(b9 (m+1)).1< m+1:=jS (m+1) (by omega)
   simp only[step,List.length_map,List.length_range,dj,↓reduceIte,
    List.getElem?_map,List.getElem?_range ef,Option.map_some]
   conv_rhs=>unfold bc
 exact fB.comp (Primrec.const ()) Primrec.id
end ds
end
section
namespace aw
universe u
abbrev cW:Type:=ℕ×List (ℕ×ℕ)
def cW.jB(F:cW):SimpleGraph (Fin F.1):=
 SimpleGraph.fromRel fun i j=>(i.val,j.val)∈F.2
def cW.Connected(F:cW):Prop:=F.jB.Connected
def p3(C:List cW){V:Type*}(G:SimpleGraph V):Prop:=
 ∀F∈C,F.jB.Free G
def fb(C:List cW):Prop:=
 ∃(U:Type) (H:SimpleGraph U),Countable U∧p3 C H∧
  ∀(V:Type) [Countable V] (G:SimpleGraph V),p3 C G→Nonempty (G↪g H)
end aw
end
section
namespace aw
structure a8(L:List ℕ)(V:Type*)where
 rel:(j:Fin L.length)→Set (Fin (L.get j)→V)
 lF:∀j z,z∈rel j→Function.Injective z
abbrev aD:Type:=ℕ×List (ℕ×List ℕ)
def aD.eh(L:List ℕ)(A:aD):a8 L (Fin A.1) where
 rel j:={z | Function.Injective z∧(j.val,List.ofFn fun i=>(z i).val)∈A.2}
 lF:=fun _ _ h=>h.1
def a8.lG{L:List ℕ}{V W:Type*}(A:a8 L V)
  (B:a8 L W):Prop:=
 ∃h:V→W,Function.Injective h∧∀j z,z∈A.rel j→h∘z∈B.rel j
def a8.eW{L:List ℕ}{V:Type*}(A:a8 L V):SimpleGraph V:=
 SimpleGraph.fromRel fun x y=>∃j,∃z∈A.rel j,x∈Set.range z∧y∈Set.range z
def a8.kn{L:List ℕ}{V:Type*}(A:a8 L V):Prop:=
 ∃j,(A.rel j).Nonempty
def ko{L:List ℕ}(F:List aD){V:Type*}(Z:a8 L V):Prop:=
 ∀A∈F,¬(A.eh L).lG Z
def gZ(L:List ℕ)(F:List aD):Prop:=
 ∃(U:Type) (Z:a8 L U),Countable U∧ko F Z∧
  ∀(V:Type) [Countable V] (Y:a8 L V),ko F Y→Y.lG Z
end aw
end
section
namespace ds.ee
open aw
def iE(L:List ℕ):ℕ:=L.foldr max 0
def cK(L:List ℕ):ℕ:=
 10*(iE L+L.length+1)*(iE L+L.length+1)
def size(L:List ℕ):ℕ:=cK L+2
def wt(L:List ℕ)(j k:ℕ):ℕ:=
 if k<L.getD j 0-2 then k+1
 else if k=L.getD j 0-2 then L.getD j 0+j
 else cK L-((L.getD j 0-2)*(L.getD j 0-1)/2+(L.getD j 0+j))
def pre(L:List ℕ)(j k:ℕ):ℕ:=((List.range k).map (wt L j)).sum
def eM(n:ℕ):List (ℕ×ℕ):=
 (List.range n).flatMap fun a=>(List.range a).map fun b=>(b,a)
def aL(s m:ℕ):List (ℕ×ℕ):=
 (eM m).map fun p=>(s+p.1,s+p.2)
def dg(s m t n:ℕ):List (ℕ×ℕ):=
 (List.range m).flatMap fun a=>(List.range n).map fun b=>(s+a,t+b)
def r4(m:ℕ):cT:=
 (2*m-1,aL 0 m++aL (m-1) m,dg 0 1 (m-1) m)
def fu(m:ℕ):cT:=
 (2*m,aL 0 m++aL m m++[(0,m)],dg 0 m m m)
def n7(m:ℕ):cT:=
 (m+2,aL 0 m++[(0,m),(0,m+1)],(m,m+1)::dg m 2 0 m)
def lH(m:ℕ):cT:=
 (m+(m-1),aL 0 m++(List.range (m-1)).map (fun i=>(i,m+i)),
   dg m (m-1) 0 m)
def cC (m:ℕ):cT:=
 (2*m+2,
   aL 0 m++aL m m++
    [(0,2*m),(m,2*m+1),(2*m,2*m+1)],
   dg (2*m) 1 0 m++dg (2*m+1) 1 m m)
def bx(m:ℕ):cT:=
 (2*m+3,
   aL 0 m++aL m m++
    [(0,2*m),(m,2*m+1),(2*m,2*m+2),(2*m+1,2*m+2)],
   (2*m,2*m+1)::(dg (2*m) 1 0 m++dg (2*m+1) 1 m m))
def kp(L:List ℕ)(n:ℕ)(f:ℕ×List ℕ):Bool:=
 decide (f.1<L.length)&&(f.2.length==L.getD f.1 0)&&
  ga (fun i=>f.2.idxOf (aj f.2 i)==i) (List.range f.2.length)&&
  ga (fun x=>decide (x<n)) f.2
def cL(L:List ℕ)(A:aD):List (ℕ×List ℕ):=
 (A.2.flatMap fun f=>bif kp L A.1 f then[f]else[]).dedup
def kq(L:List ℕ)(s:ℕ)(f:ℕ×List ℕ):List (ℕ×ℕ):=
 (List.range (L.getD f.1 0)).flatMap fun k=>
   (List.range (wt L f.1 k)).map fun t=>(s+pre L f.1 k+t,aj f.2 k)
def i2(L:List ℕ)(n:ℕ)(fs:List (ℕ×List ℕ)):List (ℕ×ℕ):=
 (List.range fs.length).flatMap fun i=>
   aL (n+i*size L) (size L)++kq L (n+i*size L) (fs.getD i (0,[]))
def jC (L:List ℕ)(n:ℕ)(fs:List (ℕ×List ℕ)):List (ℕ×ℕ):=
 eM n++
  (List.range fs.length).flatMap fun i=>dg (n+i*size L) (size L) 0 n
def pattern(L:List ℕ)(A:aD):cT:=
 (A.1+(cL L A).length*size L,i2 L A.1 (cL L A),
   jC L A.1 (cL L A))
def eY(x:List ℕ×List aD):List cT:=
 [r4 (size x.1),fu (size x.1),n7 (size x.1),lH (size x.1),
  cC (size x.1),bx (size x.1)]++x.2.map (pattern x.1)
def bound(x:List ℕ×List aD):ℕ:=
 (x.2.map fun A=>A.1+(cL x.1 A).length*size x.1).foldr max (2*size x.1+3)
def kr(l:List (ℕ×ℕ)):List (List (ℕ×ℕ)):=
 l.foldr (fun a uE=>uE++uE.map fun s=>a::s) [[]]
def fO(E:List (ℕ×ℕ))(u v:ℕ):Bool:=
 bK (fun e=>e.1==u&&e.2==v) E
def expand(k:ℕ)(E:List (ℕ×ℕ))(S:List ℕ):List ℕ:=
 (List.range k).flatMap fun v=>
   bif bK (fun u=>u==v) S || bK (fun u=>fO E u v || fO E v u) S then
    [v]
   else[]
def reached(k:ℕ)(E:List (ℕ×ℕ))(n:ℕ):List ℕ:=
 (List.range n).foldl (fun S _=>expand k E S) [0]
def eF(k:ℕ)(E:List (ℕ×ℕ)):Bool:=
 decide (0<k)&&ga (fun v=>bK (fun u=>u==v) (reached k E k)) (List.range k)
def lZ(D:cT)(E:List (ℕ×ℕ))(f:List ℕ):Bool:=
 ga (fun e => (fO E (aj f e.1) (aj f e.2) ||
     fO E (aj f e.2) (aj f e.1))&&
     !(aj f e.1==aj f e.2)) D.2.1&&
  ga (fun p=> !(aj f p.1==aj f p.2)) D.2.2
def gN(x:List ℕ×List aD)(k:ℕ)(E:List (ℕ×ℕ)):Bool:=
 bK (fun D=>bK (fun f=>lZ D E f) (gB k D.1)) (eY x)
def ks (x:List ℕ×List aD):List aw.cW:=
 (List.range (bound x+1)).flatMap fun k=>
   (kr (eM k)).flatMap fun E=>
     bif eF k E&&gN x k E then[(k,E)]else[]
lemma j2:Primrec cK:=by
 have h1:Primrec iE:=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
   (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
     (Primrec.snd.comp Primrec.snd)).to₂
 have h2:Primrec fun L:List ℕ=>iE L+L.length+1:=
  Primrec.succ.comp (Primrec.nat_add.comp h1 Primrec.list_length)
 exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 10) h2) h2
lemma gO:Primrec size:=
 Primrec.nat_add.comp j2 (Primrec.const 2)
section Primrec
variable{α:Type*}[Primcodable α]
lemma p4{L:α→List ℕ}{j k:α→ℕ}(hL:Primrec L)(hj:Primrec j)
  (hk:Primrec k):Primrec fun a=>wt (L a) (j a) (k a):=by
 have hr:Primrec fun a=>(L a).getD (j a) 0:=(Primrec.list_getD 0).comp hL hj
 have gS:Primrec fun a=>(L a).getD (j a) 0-2:=
  Primrec.nat_sub.comp hr (Primrec.const 2)
 have rK:Primrec fun a=>(L a).getD (j a) 0-1:=
  Primrec.nat_sub.comp hr (Primrec.const 1)
 have EK:Primrec fun a=>(L a).getD (j a) 0+j a:=Primrec.nat_add.comp hr hj
 refine Primrec.ite (Primrec.nat_lt.comp hk gS) (Primrec.succ.comp hk) ?_
 refine Primrec.ite (Primrec.eq.comp hk gS) EK ?_
 exact Primrec.nat_sub.comp (j2.comp hL)
  (Primrec.nat_add.comp
    (Primrec.nat_div.comp (Primrec.nat_mul.comp gS rK) (Primrec.const 2)) EK)
lemma tB{L:α→List ℕ}{j k:α→ℕ}(hL:Primrec L)(hj:Primrec j)
  (hk:Primrec k):Primrec fun a=>pre (L a) (j a) (k a):=by
 have hm:Primrec fun a=>(List.range (k a)).map (wt (L a) (j a)):=
  Primrec.list_map (Primrec.list_range.comp hk)
   (p4 (hL.comp Primrec.fst) (hj.comp Primrec.fst) Primrec.snd).to₂
 exact Primrec.list_foldr hm (Primrec.const 0)
  (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).to₂
lemma gk{n:α→ℕ}(hn:Primrec n):
  Primrec fun a=>eM (n a):=by
 refine Primrec.list_flatMap (Primrec.list_range.comp hn) ?_
 exact(Primrec.list_map (Primrec.list_range.comp Primrec.snd)
  (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂
lemma bG{s m:α→ℕ}(hs:Primrec s)(hm:Primrec m):
  Primrec fun a=>aL (s a) (m a):=by
 refine Primrec.list_map (gk hm) ?_
 exact(Primrec.pair
  (Primrec.nat_add.comp (hs.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
  (Primrec.nat_add.comp (hs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
lemma cA{s m t n:α→ℕ}(hs:Primrec s)(hm:Primrec m)
  (ht:Primrec t)(hn:Primrec n):
  Primrec fun a=>dg (s a) (m a) (t a) (n a):=by
 refine Primrec.list_flatMap (Primrec.list_range.comp hm) ?_
 unfold Primrec₂
 refine Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
 exact(Primrec.pair
  (Primrec.nat_add.comp (hs.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp Primrec.fst))
  (Primrec.nat_add.comp (ht.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
lemma lI{L:α→List ℕ}{n:α→ℕ}{f:α→ℕ×List ℕ}(hL:Primrec L)
  (hn:Primrec n)(hf:Primrec f):Primrec fun a=>kp (L a) (n a) (f a):=by
 have h1:Primrec fun a=>(f a).1:=Primrec.fst.comp hf
 have h2:Primrec fun a=>(f a).2:=Primrec.snd.comp hf
 have ha:Primrec fun a=>decide ((f a).1<(L a).length):=
  (Primrec.nat_lt.comp h1 (Primrec.list_length.comp hL)).decide
 have hb:Primrec fun a=>(f a).2.length==(L a).getD (f a).1 0:=
  Primrec.beq.comp (Primrec.list_length.comp h2) ((Primrec.list_getD 0).comp hL h1)
 have hc:Primrec fun a=>
   ga (fun i=>(f a).2.idxOf (aj (f a).2 i)==i)
    (List.range (f a).2.length):=by
  refine fh (Primrec.list_range.comp (Primrec.list_length.comp h2)) ?_
  exact(Primrec.beq.comp
   (Primrec.list_idxOf.comp
     (aG.comp (h2.comp Primrec.fst) Primrec.snd)
     (h2.comp Primrec.fst))
   Primrec.snd).to₂
 have hd:Primrec fun a=>ga (fun x=>decide (x<n a)) (f a).2:=by
  refine fh h2 ?_
  exact((Primrec.nat_lt.comp Primrec.snd (hn.comp Primrec.fst)).decide).to₂
 exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp ha hb) hc) hd
lemma p5(l:List (ℕ×List ℕ)):
  l.dedup=l.foldr
   (fun a uE=>bif bK (fun b=>decide (b=a)) uE then uE else a::uE) []:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>
  have h:bK (fun b=>decide (b=a)) l.dedup=decide (a∈l.dedup):=by
   apply Bool.eq_iff_iff.mpr
   simp[ep]
  rw[List.foldr_cons,←ih,h]
  by_cases ha:a∈l.dedup
  ·rw[decide_eq_true ha,Bool.cond_true,List.dedup_cons_of_mem (List.mem_dedup.mp ha)]
  ·rw[decide_eq_false ha,Bool.cond_false,
    List.dedup_cons_of_notMem (mt List.mem_dedup.mpr ha)]
lemma mC{L:α→List ℕ}{A:α→aD}(hL:Primrec L)
  (hA:Primrec A):Primrec fun a=>cL (L a) (A a):=by
 have h1:Primrec fun a=>
   (A a).2.flatMap fun f=>bif kp (L a) (A a).1 f then[f]else[]:=by
  refine Primrec.list_flatMap (Primrec.snd.comp hA) ?_
  exact(Primrec.cond
   (lI (hL.comp Primrec.fst) (Primrec.fst.comp (hA.comp Primrec.fst))
     Primrec.snd)
   (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
   (Primrec.const [])).to₂
 simp only[cL,p5]
 refine Primrec.list_foldr
  (h:=fun _ p=>bif bK (fun b=>decide (b=p.1)) p.2 then p.2 else p.1::p.2)
  h1 (Primrec.const ([]:List (ℕ×List ℕ))) ?_
 unfold Primrec₂
 have ha:Primrec fun q:α×((ℕ×List ℕ)×List (ℕ×List ℕ))=>q.2.1:=
  Primrec.fst.comp Primrec.snd
 have vq:Primrec fun q:α×((ℕ×List ℕ)×List (ℕ×List ℕ))=>q.2.2:=
  Primrec.snd.comp Primrec.snd
 have c9:Primrec fun q:α×((ℕ×List ℕ)×List (ℕ×List ℕ))=>
   bK (fun b=>decide (b=q.2.1)) q.2.2:=by
  refine bo vq ?_
  exact((Primrec.eq.comp Primrec.snd (ha.comp Primrec.fst)).decide).to₂
 exact Primrec.cond c9 vq (Primrec.list_cons.comp ha vq)
lemma p6{L:α→List ℕ}{s:α→ℕ}{f:α→ℕ×List ℕ}(hL:Primrec L)
  (hs:Primrec s)(hf:Primrec f):Primrec fun a=>kq (L a) (s a) (f a):=by
 have h1:Primrec fun a=>(f a).1:=Primrec.fst.comp hf
 have h2:Primrec fun a=>(f a).2:=Primrec.snd.comp hf
 refine Primrec.list_flatMap
  (Primrec.list_range.comp ((Primrec.list_getD 0).comp hL h1)) ?_
 unfold Primrec₂
 refine Primrec.list_map (Primrec.list_range.comp
  (p4 (hL.comp Primrec.fst) (h1.comp Primrec.fst) Primrec.snd)) ?_
 have e:Primrec fun q:(α×ℕ)×ℕ=>q.1.1:=Primrec.fst.comp Primrec.fst
 have ek:Primrec fun q:(α×ℕ)×ℕ=>q.1.2:=Primrec.snd.comp Primrec.fst
 exact(Primrec.pair
  (Primrec.nat_add.comp
    (Primrec.nat_add.comp (hs.comp e) (tB (hL.comp e) (h1.comp e) ek))
    Primrec.snd)
  (aG.comp (h2.comp e) ek)).to₂
lemma lJ{L:α→List ℕ}{n:α→ℕ}{fs:α→List (ℕ×List ℕ)}
  (hL:Primrec L)(hn:Primrec n)(vA:Primrec fs):
  Primrec fun a=>i2 (L a) (n a) (fs a):=by
 refine Primrec.list_flatMap
  (Primrec.list_range.comp (Primrec.list_length.comp vA)) ?_
 have D4:Primrec fun q:α×ℕ=>size (L q.1):=
  gO.comp (hL.comp Primrec.fst)
 have hs:Primrec fun q:α×ℕ=>n q.1+q.2*size (L q.1):=
  Primrec.nat_add.comp (hn.comp Primrec.fst) (Primrec.nat_mul.comp Primrec.snd D4)
 exact(Primrec.list_append.comp (bG hs D4)
  (p6 (hL.comp Primrec.fst) hs
    ((Primrec.list_getD (0,[])).comp (vA.comp Primrec.fst) Primrec.snd))).to₂
lemma me{L:α→List ℕ}{n:α→ℕ}{fs:α→List (ℕ×List ℕ)}
  (hL:Primrec L)(hn:Primrec n)(vA:Primrec fs):
  Primrec fun a=>jC (L a) (n a) (fs a):=by
 refine Primrec.list_append.comp (gk hn) ?_
 refine Primrec.list_flatMap
  (Primrec.list_range.comp (Primrec.list_length.comp vA)) ?_
 have D4:Primrec fun q:α×ℕ=>size (L q.1):=
  gO.comp (hL.comp Primrec.fst)
 have hs:Primrec fun q:α×ℕ=>n q.1+q.2*size (L q.1):=
  Primrec.nat_add.comp (hn.comp Primrec.fst) (Primrec.nat_mul.comp Primrec.snd D4)
 exact(cA hs D4 (Primrec.const 0) (hn.comp Primrec.fst)).to₂
lemma oS{L:α→List ℕ}{A:α→aD}(hL:Primrec L)
  (hA:Primrec A):Primrec fun a=>pattern (L a) (A a):=by
 have hn:Primrec fun a=>(A a).1:=Primrec.fst.comp hA
 have vA:=mC hL hA
 exact Primrec.pair
  (Primrec.nat_add.comp hn
    (Primrec.nat_mul.comp (Primrec.list_length.comp vA) (gO.comp hL)))
  (Primrec.pair (lJ hL hn vA) (me hL hn vA))
end Primrec
lemma r5:Primrec r4:=by
 have h2:Primrec fun m:ℕ=>2*m:=Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
 have h1:Primrec fun m:ℕ=>m-1:=Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
 exact Primrec.pair (Primrec.nat_sub.comp h2 (Primrec.const 1))
  (Primrec.pair
    (Primrec.list_append.comp (bG (Primrec.const 0) Primrec.id)
      (bG h1 Primrec.id))
    (cA (Primrec.const 0) (Primrec.const 1) h1 Primrec.id))
lemma p7:Primrec fu:=by
 have h2:Primrec fun m:ℕ=>2*m:=Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
 exact Primrec.pair h2
  (Primrec.pair
    (Primrec.list_append.comp
      (Primrec.list_append.comp (bG (Primrec.const 0) Primrec.id)
        (bG Primrec.id Primrec.id))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.id)
        (Primrec.const [])))
    (cA (Primrec.const 0) Primrec.id Primrec.id Primrec.id))
lemma r6:Primrec n7:=by
 have h1:Primrec fun m:ℕ=>m+1:=Primrec.succ
 have h2:Primrec fun m:ℕ=>m+2:=Primrec.nat_add.comp Primrec.id (Primrec.const 2)
 exact Primrec.pair h2
  (Primrec.pair
    (Primrec.list_append.comp (bG (Primrec.const 0) Primrec.id)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.id)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h1) (Primrec.const []))))
    (Primrec.list_cons.comp (Primrec.pair Primrec.id h1)
      (cA Primrec.id (Primrec.const 2) (Primrec.const 0) Primrec.id)))
lemma qS:Primrec lH:=by
 have h1:Primrec fun m:ℕ=>m-1:=Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
 refine Primrec.pair (Primrec.nat_add.comp Primrec.id h1) (Primrec.pair ?_
  (cA Primrec.id h1 (Primrec.const 0) Primrec.id))
 refine Primrec.list_append.comp (bG (Primrec.const 0) Primrec.id) ?_
 exact Primrec.list_map (Primrec.list_range.comp h1)
  (Primrec.pair Primrec.snd (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂
lemma n8:Primrec cC:=by
 have h2:Primrec fun m:ℕ=>2*m:=Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
 have qC:Primrec fun m:ℕ=>2*m+1:=Primrec.succ.comp h2
 have D5:Primrec fun m:ℕ=>2*m+2:=Primrec.succ.comp qC
 refine Primrec.pair D5 (Primrec.pair ?_
  (Primrec.list_append.comp
    (cA h2 (Primrec.const 1) (Primrec.const 0) Primrec.id)
    (cA qC (Primrec.const 1) Primrec.id Primrec.id)))
 refine Primrec.list_append.comp
  (Primrec.list_append.comp (bG (Primrec.const 0) Primrec.id)
    (bG Primrec.id Primrec.id)) ?_
 exact Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h2)
  (Primrec.list_cons.comp (Primrec.pair Primrec.id qC)
    (Primrec.list_cons.comp (Primrec.pair h2 qC) (Primrec.const [])))
lemma nB:Primrec bx:=by
 have h2:Primrec fun m:ℕ=>2*m:=Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
 have qC:Primrec fun m:ℕ=>2*m+1:=Primrec.succ.comp h2
 have D5:Primrec fun m:ℕ=>2*m+2:=Primrec.succ.comp qC
 have Ie:Primrec fun m:ℕ=>2*m+3:=Primrec.succ.comp D5
 refine Primrec.pair Ie (Primrec.pair ?_
  (Primrec.list_cons.comp (Primrec.pair h2 qC)
    (Primrec.list_append.comp
      (cA h2 (Primrec.const 1) (Primrec.const 0) Primrec.id)
      (cA qC (Primrec.const 1) Primrec.id Primrec.id))))
 refine Primrec.list_append.comp
  (Primrec.list_append.comp (bG (Primrec.const 0) Primrec.id)
    (bG Primrec.id Primrec.id)) ?_
 exact Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h2)
  (Primrec.list_cons.comp (Primrec.pair Primrec.id qC)
    (Primrec.list_cons.comp (Primrec.pair h2 D5)
      (Primrec.list_cons.comp (Primrec.pair qC D5) (Primrec.const []))))
lemma n9:Primrec eY:=by
 have hm:Primrec fun x:List ℕ×List aD=>size x.1:=
  gO.comp Primrec.fst
 refine Primrec.list_append.comp ?_ ?_
 ·exact Primrec.list_cons.comp (r5.comp hm)
   (Primrec.list_cons.comp (p7.comp hm)
     (Primrec.list_cons.comp (r6.comp hm)
       (Primrec.list_cons.comp (qS.comp hm)
         (Primrec.list_cons.comp (n8.comp hm)
           (Primrec.list_cons.comp (nB.comp hm) (Primrec.const []))))))
 ·exact Primrec.list_map Primrec.snd
   (oS (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
lemma qT:Primrec bound:=by
 have hm:Primrec fun x:List ℕ×List aD=>size x.1:=
  gO.comp Primrec.fst
 have hl:Primrec fun x:List ℕ×List aD=>
   x.2.map fun A=>A.1+(cL x.1 A).length*size x.1:=by
  refine Primrec.list_map Primrec.snd ?_
  exact(Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
   (Primrec.nat_mul.comp
     (Primrec.list_length.comp
       (mC (Primrec.fst.comp Primrec.fst) Primrec.snd))
     (hm.comp Primrec.fst))).to₂
 exact Primrec.list_foldr hl
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) (Primrec.const 3))
  (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).to₂
lemma oT:Primrec kr:=by
 have F1:Primrec fun l:List (ℕ×ℕ)=>l:=Primrec.id
 refine Primrec.list_foldr
  (h:=fun(_:List (ℕ×ℕ)) p=>p.2++p.2.map fun s=>p.1::s)
  F1 (Primrec.const ([[]]:List (List (ℕ×ℕ)))) ?_
 unfold Primrec₂
 have vq:Primrec fun q:List (ℕ×ℕ)×((ℕ×ℕ)×List (List (ℕ×ℕ)))=>q.2.2:=
  Primrec.snd.comp Primrec.snd
 refine Primrec.list_append.comp vq (Primrec.list_map vq ?_)
 exact(Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  Primrec.snd).to₂
section r7
variable{α:Type*}[Primcodable α]
lemma gb{E:α→List (ℕ×ℕ)}{u v:α→ℕ}(hE:Primrec E)
  (hu:Primrec u)(hv:Primrec v):Primrec fun a=>fO (E a) (u a) (v a):=by
 refine bo hE ?_
 exact(Primrec.and.comp
  (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (hu.comp Primrec.fst))
  (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (hv.comp Primrec.fst))).to₂
lemma p8{k:α→ℕ}{E:α→List (ℕ×ℕ)}{S:α→List ℕ}(hk:Primrec k)
  (hE:Primrec E)(hS:Primrec S):Primrec fun a=>expand (k a) (E a) (S a):=by
 refine Primrec.list_flatMap (Primrec.list_range.comp hk) ?_
 unfold Primrec₂
 have hv:Primrec fun q:α×ℕ=>q.2:=Primrec.snd
 have h1:Primrec fun q:α×ℕ=>bK (fun u=>u==q.2) (S q.1):=by
  refine bo (hS.comp Primrec.fst) ?_
  exact(Primrec.beq.comp Primrec.snd (hv.comp Primrec.fst)).to₂
 have h2:Primrec fun q:α×ℕ=>
   bK (fun u=>fO (E q.1) u q.2 || fO (E q.1) q.2 u) (S q.1):=by
  refine bo (hS.comp Primrec.fst) ?_
  have eE:Primrec fun r:(α×ℕ)×ℕ=>E r.1.1:=
   hE.comp (Primrec.fst.comp Primrec.fst)
  have ev:Primrec fun r:(α×ℕ)×ℕ=>r.1.2:=hv.comp Primrec.fst
  exact(Primrec.or.comp (gb eE Primrec.snd ev)
   (gb eE ev Primrec.snd)).to₂
 exact Primrec.cond (Primrec.or.comp h1 h2) (Primrec.list_cons.comp hv (Primrec.const []))
  (Primrec.const [])
lemma mf{k:α→ℕ}{E:α→List (ℕ×ℕ)}(hk:Primrec k)
  (hE:Primrec E):Primrec fun a=>eF (k a) (E a):=by
 have hr:Primrec fun a=>reached (k a) (E a) (k a):=by
  unfold reached
  refine Primrec.list_foldl (h:=fun a p=>expand (k a) (E a) p.1)
   (Primrec.list_range.comp hk) (Primrec.const ([0]:List ℕ)) ?_
  unfold Primrec₂
  exact p8 (hk.comp Primrec.fst) (hE.comp Primrec.fst)
   (Primrec.fst.comp Primrec.snd)
 have h0:Primrec fun a=>decide (0<k a):=
  (Primrec.nat_lt.comp (Primrec.const 0) hk).decide
 have h1:Primrec fun a=>
   ga (fun v=>bK (fun u=>u==v) (reached (k a) (E a) (k a)))
    (List.range (k a)):=by
  refine fh (Primrec.list_range.comp hk) ?_
  unfold Primrec₂
  refine bo (hr.comp Primrec.fst) ?_
  exact(Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
 exact Primrec.and.comp h0 h1
lemma nC{D:α→cT}{E:α→List (ℕ×ℕ)}{f:α→List ℕ}
  (hD:Primrec D)(hE:Primrec E)(hf:Primrec f):
  Primrec fun a=>lZ (D a) (E a) (f a):=by
 have Cq:∀{i:α×(ℕ×ℕ)→ℕ},Primrec i→
   Primrec fun q:α×(ℕ×ℕ)=>aj (f q.1) (i q):=
  fun hi=>aG.comp (hf.comp Primrec.fst) hi
 have h1:=Cq (Primrec.fst.comp Primrec.snd)
 have h2:=Cq (Primrec.snd.comp Primrec.snd)
 have dj:Primrec fun q:α×(ℕ×ℕ)=>
   !(aj (f q.1) q.2.1==aj (f q.1) q.2.2):=
  Primrec.not.comp (Primrec.beq.comp h1 h2)
 refine Primrec.and.comp (fh (Primrec.fst.comp (Primrec.snd.comp hD)) ?_)
  (fh (Primrec.snd.comp (Primrec.snd.comp hD)) ?_)
 ·unfold Primrec₂
  have eE:Primrec fun q:α×(ℕ×ℕ)=>E q.1:=hE.comp Primrec.fst
  exact Primrec.and.comp
   (Primrec.or.comp (gb eE h1 h2) (gb eE h2 h1)) dj
 ·exact dj.to₂
end r7
lemma oa:Primrec fun q:(List ℕ×List aD)×(ℕ×List (ℕ×ℕ))=>
  gN q.1 q.2.1 q.2.2:=by
 refine bo (n9.comp Primrec.fst) ?_
 unfold Primrec₂
 refine bo
  (jZ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.fst.comp Primrec.snd)) ?_
 unfold Primrec₂
 exact nC (Primrec.snd.comp Primrec.fst)
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
lemma p9:Primrec ks:=by
 have ex:Primrec fun q:((List ℕ×List aD)×ℕ)×List (ℕ×ℕ)=>q.1.1:=
  Primrec.fst.comp Primrec.fst
 have ek:Primrec fun q:((List ℕ×List aD)×ℕ)×List (ℕ×ℕ)=>q.1.2:=
  Primrec.snd.comp Primrec.fst
 have ev:Primrec fun q:((List ℕ×List aD)×ℕ)×List (ℕ×ℕ)=>
   gN q.1.1 q.1.2 q.2:=by
  have h:=oa.comp (Primrec.pair ex (Primrec.pair ek Primrec.snd))
  exact h
 have h:Primrec fun q:((List ℕ×List aD)×ℕ)×List (ℕ×ℕ)=>
   bif eF q.1.2 q.2&&gN q.1.1 q.1.2 q.2 then[(q.1.2,q.2)]else[]:=
  Primrec.cond (Primrec.and.comp (mf ek Primrec.snd) ev)
   (Primrec.list_cons.comp (Primrec.pair ek Primrec.snd) (Primrec.const []))
   (Primrec.const [])
 have h':Primrec fun q:(List ℕ×List aD)×ℕ=>
   (kr (eM q.2)).flatMap fun E=>
     bif eF q.2 E&&gN q.1 q.2 E then[(q.2,E)]else[]:=
  Primrec.list_flatMap (oT.comp (gk Primrec.snd)) h.to₂
 exact Primrec.list_flatMap
  (Primrec.list_range.comp (Primrec.succ.comp qT)) h'.to₂
lemma nD:Computable ks:=p9.to_comp
def cD(D:cT){V:Type*}(G:SimpleGraph V)(φ:ℕ→V):Prop:=
 (∀e∈D.2.1,G.Adj (φ e.1) (φ e.2))∧∀p∈D.2.2,φ p.1≠φ p.2
lemma j3{k a b:ℕ}{es:List (ℕ×ℕ)}(ha:a<k)(hb:b<k):
  (aw.cW.jB (k,es)).Adj ⟨a,ha⟩ ⟨b,hb⟩↔
    a≠b∧((a,b)∈es∨(b,a)∈es):=by
 simp[aw.cW.jB,SimpleGraph.fromRel_adj]
lemma qc{f:List ℕ}{k u:ℕ}(hf:∀x∈f,x<k)(hu:u<f.length):
  aj f u<k:=by
 have h:aj f u=f[u]:=by simp[aj,hu]
 rw[h]
 exact hf _ (List.getElem_mem hu)
lemma mT (p:ℕ×ℕ→Bool)(l:List (ℕ×ℕ)):l.filter p∈kr l:=by
 induction l with
 | nil=>exact List.mem_singleton_self _
 | cons a l ih=>
  change _∈kr l++(kr l).map fun s=>a::s
  rw[List.filter_cons]
  split
  ·exact List.mem_append_right _ (List.mem_map_of_mem ih)
  ·exact List.mem_append_left _ ih
lemma oE{E:List (ℕ×ℕ)}{u v:ℕ}:fO E u v=true↔(u,v)∈E:=by
 simp only[fO,ep,Bool.and_eq_true,beq_iff_eq]
 constructor
 ·rintro⟨e,he,rfl,rfl⟩
  exact he
 ·exact fun h=>⟨_,h,rfl,rfl⟩
lemma kt{k v:ℕ}{E:List (ℕ×ℕ)}{S:List ℕ}:
  v∈expand k E S↔v<k∧(v∈S∨∃u∈S,(u,v)∈E∨(v,u)∈E):=by
 have h:(bK (fun u=>u==v) S ||
   bK (fun u=>fO E u v || fO E v u) S)=true↔
   v∈S∨∃u∈S,(u,v)∈E∨(v,u)∈E:=by
  simp only[Bool.or_eq_true,ep,beq_iff_eq,oE,exists_eq_right]
 rw[←h]
 simp only[expand,List.mem_flatMap,List.mem_range]
 constructor
 ·rintro⟨w,hw,hv⟩
  cases hc:bK (fun u=>u==w) S ||
   bK (fun u=>fO E u w || fO E w u) S
  ·simp[hc]at hv
  ·rw[hc,Bool.cond_true,List.mem_singleton]at hv
   subst hv
   exact⟨hw,hc⟩
 ·rintro⟨hv,hc⟩
  exact⟨v,hv,by simp[hc]⟩
lemma i3(k:ℕ)(E:List (ℕ×ℕ))(n:ℕ):
  reached k E (n+1)=expand k E (reached k E n):=by
 simp[reached,List.range_succ]
lemma kL (k : ℕ) (E : List (ℕ × ℕ)) :
  eF k E=true↔(aw.cW.jB (k,E)).Connected:=by
 have h:eF k E=true↔0<k∧∀v<k,v∈reached k E k:=by
  simp only[eF,Bool.and_eq_true,decide_eq_true_eq,iJ,
   ep,List.mem_range,beq_iff_eq,exists_eq_right]
 rw[h]
 constructor
 ·rintro ⟨hk, lq⟩
  have sound:∀n,∀v∈reached k E n,∀hv:v<k,
    (aw.cW.jB (k,E)).Reachable ⟨0,hk⟩ ⟨v,hv⟩:=by
   intro n
   induction n with
   | zero=>
    intro v hv _
    obtain rfl:v=0:=by simpa[reached]using hv
    exact SimpleGraph.Reachable.refl _
   | succ n ih=>
    intro v hv F2
    rw[i3]at hv
    obtain⟨_,hv | ⟨u,hu,bU⟩⟩:=kt.mp hv
    ·exact ih v hv F2
    ·have GJ:u<k:=by
          cases n with
          | zero=>
           obtain rfl:u=0:=by simpa[reached]using hu
           exact hk
          | succ n=>
           rw[i3]at hu
           exact(kt.mp hu).1
     rcases eq_or_ne u v with rfl | dj
     ·exact ih _ hu F2
     ·exact(ih u hu GJ).trans ((j3 GJ F2).mpr ⟨dj,bU⟩).reachable
  have fX:∀v:Fin k,
    (aw.cW.jB (k,E)).Reachable ⟨0,hk⟩ v:=
   fun v=>sound k v.val (lq _ v.2) v.2
  exact { preconnected := fun a b => (fX a).symm.trans (fX b)
          nonempty:=⟨⟨0,hk⟩⟩}
 ·intro hc
  have hk:0<k:=by
   obtain⟨v⟩:=hc.nonempty
   exact Fin.pos v
  have mono:∀n,∀v<k,v∈reached k E n→v∈reached k E (n+1):=by
   intro n v hv h
   rw[i3]
   exact kt.mpr ⟨hv,Or.inl h⟩
  have m2:∀(a b:Fin k) (p:(aw.cW.jB (k,E)).Walk a b),
    ∀n,a.val∈reached k E n→b.val∈reached k E (n+p.length):=by
   intro a b p
   induction p with
   | nil=>exact fun n h=>h
   | @cons a c b bU p ih=>
    intro n h
    have hc:c.val∈reached k E (n+1):=by
          rw[i3]
          exact kt.mpr ⟨c.2,Or.inr ⟨a.val,h,((j3 a.2 c.2).mp bU).2⟩⟩
    have:=ih (n+1) hc
    rwa[show n+1+p.length=n+(p.length+1) by omega]at this
  refine⟨hk,fun v hv=> ?_⟩
  obtain⟨p,hp⟩:=(hc.preconnected ⟨0,hk⟩ ⟨v,hv⟩).exists_isPath
  have gC:p.length<k:=by simpa using hp.length_lt
  have h1:=m2 _ _ p 0 (by simp[reached])
  rw[Nat.zero_add]at h1
  have up:∀d,v∈reached k E (p.length+d):=by
   intro d
   induction d with
   | zero=>exact h1
   | succ d ih=>exact mono _ v hv ih
  have:=up (k-p.length)
  rwa[Nat.add_sub_cancel' gC.le]at this
lemma mD{D:cT}{E:List (ℕ×ℕ)}{f:List ℕ}:
  lZ D E f=true↔
   (∀e∈D.2.1,((aj f e.1,aj f e.2)∈E∨
     (aj f e.2,aj f e.1)∈E)∧
       aj f e.1≠aj f e.2)∧
     ∀p∈D.2.2,aj f p.1≠aj f p.2:=by
 simp only[lZ,Bool.and_eq_true,iJ,Bool.or_eq_true,oE,
  Bool.not_eq_true',beq_eq_false_iff_ne]
lemma nE{x:List ℕ×List aD}{k:ℕ}{E:List (ℕ×ℕ)}
  (h:∀D∈eY x,mK.pG D∧0<D.1):
  gN x k E=true↔
   ∃D∈eY x,∃φ,cD D (aw.cW.jB (k,E)) φ:=by
 simp only[gN,ep,nb]
 refine exists_congr fun D=>and_congr_right fun hD=> ?_
 obtain⟨hv,h0⟩:=h D hD
 constructor
 ·rintro⟨f,⟨gC,ef⟩,hr⟩
  obtain⟨hE,hN⟩:=mD.mp hr
  have Cq:∀u<D.1,aj f u<k:=fun u hu=>
   qc ef (gC▸hu)
  have hk:0<k:=lt_of_le_of_lt (Nat.zero_le _) (Cq 0 h0)
  let ψ:ℕ→Fin k:=fun u=>if h:aj f u<k then⟨_,h⟩else⟨0,hk⟩
  have yb:∀u (hu:u<D.1),ψ u=⟨aj f u,Cq u hu⟩:=fun u hu=>
   dif_pos (Cq u hu)
  refine⟨ψ,fun e he=> ?_,fun p hp bY=> ?_⟩
  ·rw[yb _ (hv.1 e he).1,yb _ (hv.1 e he).2]
   exact(j3 _ _).mpr ⟨(hE e he).2,(hE e he).1⟩
  ·rw[yb _ (hv.2 p hp).1,yb _ (hv.2 p hp).2]at bY
   exact hN p hp (Fin.ext_iff.mp bY)
 ·rintro⟨φ,hE,hN⟩
  let f:List ℕ:=(List.range D.1).map fun u=>(φ u).val
  have gE:∀u<D.1,aj f u=(φ u).val:=by
   intro u hu
   simp[aj,f,hu]
  refine⟨f,⟨by simp[f],fun y hy=> ?_⟩,mD.mpr ⟨fun e he=> ?_,
   fun p hp=> ?_⟩⟩
  ·obtain⟨u,_,rfl⟩:=List.mem_map.mp hy
   exact(φ u).2
  ·rw[gE _ (hv.1 e he).1,gE _ (hv.1 e he).2]
   have bU:=(j3 (φ e.1).2 (φ e.2).2).mp (hE e he)
   exact⟨bU.2,bU.1⟩
  ·rw[gE _ (hv.2 p hp).1,gE _ (hv.2 p hp).2]
   exact fun h=>hN p hp (Fin.ext h)
lemma mU{x:List ℕ×List aD}{B:aw.cW}:
  B∈ks x↔∃k E,k≤bound x∧E∈kr (eM k)∧
   eF k E=true∧gN x k E=true∧(k,E)=B:=by
 simp only[ks,List.mem_flatMap,List.mem_range,Nat.lt_succ_iff]
 constructor
 ·rintro⟨k,hk,E,hE,h⟩
  cases hc:eF k E&&gN x k E
  ·simp[hc]at h
  ·rw[hc,Bool.cond_true,List.mem_singleton]at h
   rw[Bool.and_eq_true]at hc
   exact⟨k,E,hk,hE,hc.1,hc.2,h.symm⟩
 ·rintro⟨k,E,hk,hE,h1,h2,rfl⟩
  exact⟨k,hk,E,hE,by simp[h1,h2]⟩
def jh(D:cT)(a b:ℕ):Prop:=(a,b)∈D.2.1∨(b,a)∈D.2.1
end ds.ee
end
section
namespace ds.ee
open aw
lemma tC{L:List ℕ}{j:ℕ}(hj:j<L.length):L[j]≤ iE L:=by
 have h:∀l:List ℕ,∀x∈l,x≤l.foldr max 0:=by
  intro l
  induction l with
  | nil=>simp
  | cons a l ih=>
   intro x hx
   rcases List.mem_cons.mp hx with rfl | hx
   ·exact le_max_left _ _
   ·exact le_trans (ih x hx) (le_max_right _ _)
 exact h L _ (List.getElem_mem hj)
lemma c2(L:List ℕ):2≤ size L:=Nat.le_add_left _ _
lemma ob(L:List ℕ):9≤cK L:=by
 unfold cK
 have h:1≤ iE L+L.length+1:=Nat.succ_le_succ (Nat.zero_le _)
 calc 9≤10*1*1:=by omega
  _≤_:=Nat.mul_le_mul (Nat.mul_le_mul_left 10 h) h
section zh
variable{L:List ℕ}{j:ℕ}
lemma lK(hj:j<L.length):
  (L[j]-2)*(L[j]-1)/2+(L[j]+j)+(L[j]+j)<cK L:=by
 have h1:=tC hj
 have h2:(L[j]-2)*(L[j]-1)/2≤ iE L*iE L:=
  le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (by omega) (by omega))
 unfold cK
 nlinarith
lemma r8(hj:j<L.length):L.getD j 0=L[j]:=by
 simp[hj]
lemma qd(hj:j<L.length){k:ℕ}(hk:k<L[j]-2):wt L j k=k+1:=by
 simp only[wt,r8 hj,hk,ite_true]
lemma oc(hj:j<L.length):wt L j (L[j]-2)=L[j]+j:=by
 simp only[wt,r8 hj,lt_irrefl,ite_false,ite_true]
lemma r9(hj:j<L.length)(hr:2≤L[j]):
  wt L j (L[j]-1)=cK L-((L[j]-2)*(L[j]-1)/2+(L[j]+j)):=by
 have h1:¬L[j]-1<L[j]-2:=by omega
 have h2:¬L[j]-1=L[j]-2:=by omega
 simp only[wt,r8 hj,h1,h2,ite_false]
lemma sa(hj:j<L.length)(hr:2≤L[j]){k:ℕ}(hk:k<L[j]):
  1≤wt L j k:=by
 have zY:=lK hj
 rcases lt_trichotomy k (L[j]-2)with h | h | h
 ·rw[qd hj h]
  omega
 ·rw[h,oc hj]
  omega
 ·have uQ:k=L[j]-1:=by omega
  rw[uQ,r9 hj hr]
  omega
lemma qe(hj:j<L.length)(hr:2≤L[j]){k:ℕ}(hk:k+1<L[j]):
  wt L j k<wt L j (k+1):=by
 have zY:=lK hj
 rcases lt_trichotomy (k+1) (L[j]-2)with h | h | h
 ·rw[qd hj h,qd hj (by omega)]
  omega
 ·rw[h,oc hj,qd hj (by omega)]
  omega
 ·have h1:k+1=L[j]-1:=by omega
  have h2:k=L[j]-2:=by omega
  rw[h1,r9 hj hr,h2,oc hj]
  omega
lemma mE(hj:j<L.length)(hr:2≤L[j]):
  StrictMono fun k:Fin L[j]=>wt L j k:=by
 intro a b fL
 have h:∀d,∀a,a+d+1<L[j]→wt L j a<wt L j (a+d+1):=by
  intro d
  induction d with
  | zero=>exact fun a ha=>qe hj hr ha
  | succ d ih=>
   exact fun a ha=>lt_trans (ih a (by omega)) (qe hj hr (k:=a+d+1) ha)
 have qU:(a:ℕ)<b:=fL
 have hb:(b:ℕ)=a+(b-a-1)+1:=by omega
 have:=h (b-a-1) a (by have:=b.2;omega)
 rwa[←hb]at this
lemma ji(k:ℕ):pre L j (k+1)=pre L j k+wt L j k:=by
 simp[pre,List.range_succ]
lemma tD:Monotone (pre L j):=
 monotone_nat_of_le_succ fun k=>by
  rw[ji]
  exact Nat.le_add_right _ _
lemma oU(hj:j<L.length){k:ℕ}(hk:k≤L[j]-2):
  2*pre L j k=k*(k+1):=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  rw[ji,Nat.mul_add,ih (by omega),qd hj (by omega)]
  ring
lemma tE(hj:j<L.length)(hr:2≤L[j]):pre L j L[j]=cK L:=by
 have zY:=lK hj
 have h0:pre L j (L[j]-2)=(L[j]-2)*(L[j]-1)/2:=by
  have h:=oU (L:=L) hj (le_refl (L[j]-2))
  have h1:L[j]-2+1=L[j]-1:=by omega
  rw[h1]at h
  omega
 have h1:pre L j (L[j]-1)=pre L j (L[j]-2)+(L[j]+j):=by
  have h:L[j]-1=L[j]-2+1:=by omega
  rw[h,ji,oc hj]
 have h2:pre L j L[j]=pre L j (L[j]-1)+wt L j (L[j]-1):=by
  have h:L[j]=L[j]-1+1:=by omega
  conv_lhs=>arg 3;rw[h]
  rw[ji]
 rw[h2,h1,h0,r9 hj hr]
 omega
lemma mV(hj:j<L.length)(hr:2≤L[j]){k t:ℕ}(hk:k<L[j])
  (ht:t<wt L j k):pre L j k+t<cK L:=by
 have h:pre L j (k+1)≤pre L j L[j]:=tD hk
 rw[ji,tE hj hr]at h
 omega
lemma uk(hj:j<L.length)(hr:2≤L[j]):
  ∑k:Fin L[j],wt L j k=cK L:=by
 have h:∀n,∑k∈Finset.range n,wt L j k=pre L j n:=by
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>rw[Finset.sum_range_succ,ih,ji]
 rw[Fin.sum_univ_eq_sum_range (wt L j),h,tE hj hr]
lemma qf{k k' t t':ℕ}(ht:t<wt L j k)(Ig:t'<wt L j k')
  (h:pre L j k+t=pre L j k'+t'):k=k'∧t=t':=by
 have sA:∀a b s,s<wt L j a→a<b→pre L j a+s<pre L j b:=by
  intro a b s hs fL
  have h1:pre L j (a+1)≤pre L j b:=tD fL
  rw[ji]at h1
  omega
 rcases lt_trichotomy k k' with hk | hk | hk
 ·have:=sA k k' t ht hk
  omega
 ·subst hk
  exact⟨rfl,by omega⟩
 ·have:=sA k' k t' Ig hk
  omega
end zh
lemma vr{L:List ℕ}(hL:∀r∈L,2≤r){j j':Fin L.length}
  (e:Fin (L.get j)≃Fin (L.get j'))
  (he:∀k,wt L j' (e k)=wt L j k):j=j'∧∀k,(e k).val=k.val:=by
 have hr:∀i:Fin L.length,2≤L.get i:=fun i=>hL _ (List.get_mem L i)
 have lL:L.get j=L.get j':=by simpa using Fintype.card_congr e
 have qZ:StrictMono fun k=>(finCongr lL.symm) (e k):=by
  intro a b fL
  have h1:wt L j a<wt L j b:=mE j.2 (hr j) fL
  rw[←he a,←he b]at h1
  exact(mE j'.2 (hr j')).lt_iff_lt.mp h1
 have F3:Function.Bijective fun k=>(finCongr lL.symm) (e k):=
  (finCongr lL.symm).bijective.comp e.bijective
 have F1:StrictMono.orderIsoOfSurjective _ qZ F3.2=OrderIso.refl _:=
  Subsingleton.elim _ _
 have dA:∀k,(e k).val=k.val:=by
  intro k
  have:=DFunLike.congr_fun F1 k
  exact congrArg Fin.val this
 refine⟨?_,dA⟩
 have h2j:=hr j
 have h:=he ⟨L.get j-2,by omega⟩
 rw[dA]at h
 have h1:wt L j (L.get j-2)=L.get j+j.val:=oc j.2
 have h2:wt L j' (L.get j'-2)=L.get j'+j'.val:=oc j'.2
 have h3:wt L j' (L.get j-2)=L.get j'+j'.val:=by rw[lL];exact h2
 exact Fin.ext (by
  have h4:wt L j' (L.get j-2)=wt L j (L.get j-2):=h
  omega)
lemma jD{α β γ:Type*}[Finite β][Finite γ]{f:α→β}{g:α→γ}
  (hf:Function.Injective f)(hg:Function.Injective g)(h:Nat.card β=Nat.card γ):
  ∃e:β≃γ,∀a,e (f a)=g a:=by
 classical
 have:=Fintype.ofFinite β
 have:=Fintype.ofFinite γ
 have:=Finite.of_injective f hf
 let e1:Set.range f≃Set.range g:=
  (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
 have hc:Fintype.card ((Set.range f)ᶜ:Set β)=Fintype.card ((Set.range g)ᶜ:Set γ):=by
  rw[Fintype.card_compl_set,Fintype.card_compl_set,←Nat.card_eq_fintype_card,
   ←Nat.card_eq_fintype_card (α:=γ),h,Fintype.card_congr e1]
 let e2:=Fintype.equivOfCardEq hc
 refine⟨(Equiv.Set.sumCompl (Set.range f)).symm.trans
  ((e1.sumCongr e2).trans (Equiv.Set.sumCompl (Set.range g))),fun a=> ?_⟩
 have h1:(Equiv.Set.sumCompl (Set.range f)).symm (f a)=Sum.inl ⟨f a,a,rfl⟩:=
  Equiv.Set.sumCompl_symm_apply_of_mem _
 have h2:e1 ⟨f a,a,rfl⟩=⟨g a,a,rfl⟩:=by
  have:(⟨f a,a,rfl⟩:Set.range f)=Equiv.ofInjective f hf a:=rfl
  simp only[e1,Equiv.trans_apply,this,Equiv.symm_apply_apply]
  rfl
 simp[h1,h2]
open Classical in
noncomputable def k3{V:Type*}(G:SimpleGraph V)(Q:Finset V)(z:V):Finset V:=
 Q.filter fun x=>G.Adj z x
lemma eG{V:Type*}{G:SimpleGraph V}{Q:Finset V}{z x:V}:
  x∈k3 G Q z↔x∈Q∧G.Adj z x:=by
 classical
 exact Finset.mem_filter
def dR{V:Type*}(G:SimpleGraph V)(m:ℕ):Set V:=
 {z | ∃Q,G.IsNClique m Q∧z∉Q∧∃x∈Q,G.Adj z x}
def zZ{V:Type*}(L:List ℕ)(G:SimpleGraph V)(j:ℕ){r:ℕ}(Q:Finset V)
  (z:Fin r→V):Prop:=
 (∀k,z k∉Q)∧(∀k,(k3 G Q (z k)).card=wt L j k)∧
   ∀y∉Q,(∃x∈Q,G.Adj y x)→∃k,z k=y
def vs{V:Type*}(L:List ℕ)(G:SimpleGraph V):a8 L (dR G (size L)) where
 rel j:={z | Function.Injective z∧
  ∃Q,G.IsNClique (size L) Q∧zZ L G j Q fun k=>(z k).val}
 lF _ _ h:=h.1
structure nT{V:Type*}(L:List ℕ)(F:List aD)(G:SimpleGraph V):
  Prop where
 tF:∀Q Q',G.IsNClique (size L) Q→G.IsNClique (size L) Q'→Q≠Q'→
  Disjoint Q Q'
 sb:∀Q Q',G.IsNClique (size L) Q→G.IsNClique (size L) Q'→Q≠Q'→
  ∀x∈Q,∀y∈Q',¬G.Adj x y
 l0:∀Q,G.IsNClique (size L) Q→∀x∈Q,∀y y',y∉Q→y'∉Q→
  G.Adj x y→G.Adj x y'→y=y'
 se:∀Q,G.IsNClique (size L) Q→∀T⊆Q,(∀x∈T,∃y∉Q,G.Adj x y)→
  T.card≤cK L
 z0:∀z∈dR G (size L),∀z'∈dR G (size L),¬G.Adj z z'
 rk:∀v,∀z∈dR G (size L),∀z'∈dR G (size L),G.Adj v z→
  G.Adj v z'→z=z'
 sf:ko F (vs L G)
lemma gl{V:Type*}{G:SimpleGraph V}{m:ℕ}
  (hd:∀Q Q',G.IsNClique m Q→G.IsNClique m Q'→Q≠Q'→
    ∀x∈Q,∀y∈Q',¬G.Adj x y)
  {z:V}(hz:z∈dR G m){Q:Finset V}(hQ:G.IsNClique m Q):z∉Q:=by
 intro tG
 obtain⟨Q',sg,xx,x,hx,bU⟩:=hz
 exact hd Q Q' hQ sg (fun h=>xx (h▸tG)) z tG x hx bU
lemma oF{V:Type*}{L:List ℕ}{G:SimpleGraph V}{j:ℕ}(hj:j<L.length)
  (hr:2≤L[j])
  (hu:∀Q,G.IsNClique (size L) Q→∀x∈Q,∀y y',y∉Q→y'∉Q→
    G.Adj x y→G.Adj x y'→y=y')
  (hf:∀Q,G.IsNClique (size L) Q→∀T⊆Q,(∀x∈T,∃y∉Q,G.Adj x y)→
    T.card≤cK L)
  {Q:Finset V}(hQ:G.IsNClique (size L) Q){r:ℕ}(EK:r=L[j])(z:Fin r→V)
  (hz:Function.Injective z)(tG:∀k,z k∉Q)
  (oq:∀k:Fin r,wt L j k≤(k3 G Q (z k)).card):zZ L G j Q z:=by
 classical
 subst EK
 have D6:(↑(Finset.univ:Finset (Fin L[j])):Set (Fin L[j])).PairwiseDisjoint
   fun k=>k3 G Q (z k):=by
  intro a _ b _ fL
  refine Finset.disjoint_left.mpr fun x Cr z1=>fL (hz ?_)
  rw[eG]at Cr z1
  exact hu Q hQ x Cr.1 _ _ (tG a) (tG b) Cr.2.symm z1.2.symm
 let U:=Finset.univ.biUnion fun k=>k3 G Q (z k)
 have GK:U⊆Q:=by
  intro x hx
  obtain⟨k,_,hk⟩:=Finset.mem_biUnion.mp hx
  exact(eG.mp hk).1
 have F4:U.card=∑k,(k3 G Q (z k)).card:=Finset.card_biUnion D6
 have Ih:cK L≤∑k,(k3 G Q (z k)).card:=by
  rw[←uk hj hr]
  exact Finset.sum_le_sum fun k _=>oq k
 have gT:∀x∈U,∃y∉Q,G.Adj x y:=by
  intro x hx
  obtain⟨k,_,hk⟩:=Finset.mem_biUnion.mp hx
  exact⟨z k,tG k,(eG.mp hk).2.symm⟩
 have Ii:=hf Q hQ U GK gT
 refine⟨tG,fun k=> ?_,fun y hy ⟨x,GM,bU⟩=> ?_⟩
 ·have iU:∑k:Fin L[j],wt L j k=∑k,(k3 G Q (z k)).card:=by
   rw[uk hj hr]
   omega
  exact((Finset.sum_eq_sum_iff_of_le fun k _=>oq k).mp iU k (Finset.mem_univ k)).symm
 ·have F5:x∈U:=by
   by_contra F5
   have h:=hf Q hQ (insert x U) (Finset.insert_subset GM GK) (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    ·exact⟨y,hy,bU.symm⟩
    ·exact gT a ha)
   rw[Finset.card_insert_of_notMem F5]at h
   omega
  obtain⟨k,_,hk⟩:=Finset.mem_biUnion.mp F5
  exact⟨k,hu Q hQ x GM _ _ (tG k) hy (eG.mp hk).2.symm bU.symm⟩
lemma nT.qg{V W:Type*}{L:List ℕ}{F F':List aD}
  {G:SimpleGraph V}{H:SimpleGraph W}(hL:∀r∈L,2≤r)(_hG:nT L F G)
  (hH:nT L F' H)(f:G.Copy H):
  ∃g:dR G (size L)→dR H (size L),(∀y,(g y).val=f y.val)∧
   Function.Injective g∧∀j z,z∈(vs L G).rel j→ g∘z∈(vs L H).rel j:=by
 classical
 have z2:Function.Injective f:=f.injective
 have sh:∀Q,G.IsNClique (size L) Q→H.IsNClique (size L) (Q.image f):=by
  intro Q hQ
  refine⟨?_, ?_⟩
  ·intro a ha b hb fL
   obtain⟨a',zi,rfl⟩:=Finset.mem_image.mp ha
   obtain⟨b',si,rfl⟩:=Finset.mem_image.mp hb
   exact f.toHom.map_adj (hQ.isClique zi si fun h=>fL (h▸rfl))
  ·rw[Finset.card_image_of_injective _ z2,hQ.card_eq]
 have kY:∀(Q:Finset V) (z:V),z∉Q→f z∉Q.image f:=by
  intro Q z hz h
  obtain⟨a,ha,Ij⟩:=Finset.mem_image.mp h
  exact hz (f.injective Ij▸ha)
 have xy:∀z∈dR G (size L),f z∈dR H (size L):=by
  rintro z ⟨Q,hQ,tG,x,hx,bU⟩
  exact⟨Q.image f,sh Q hQ,kY Q z tG,f x,Finset.mem_image_of_mem f hx,
   f.toHom.map_adj bU⟩
 refine⟨fun z=>⟨f z.val,xy z.val z.2⟩,fun _=>rfl,fun a b h=> ?_,
  fun j z hz=> ?_⟩
 ·exact Subtype.ext (f.injective (congrArg Subtype.val h))
 ·obtain⟨eU,Q,hQ,tG,hm,_⟩:=hz
  have D7:Function.Injective fun k=>f (z k).val:=
   fun a b h=>eU (Subtype.ext (f.injective h))
  refine⟨fun a b h=>eU (Subtype.ext (f.injective (congrArg Subtype.val h))),
   Q.image f,sh Q hQ, ?_⟩
  refine oF j.2 (hL _ (List.get_mem L j)) hH.l0 hH.se (sh Q hQ) rfl _
   D7 (fun k=>kY Q _ (tG k)) fun k=> ?_
  change wt L j k≤(k3 H (Q.image f) (f (z k).val)).card
  rw[←hm k,←Finset.card_image_of_injective _ z2]
  refine Finset.card_le_card fun x hx=> ?_
  obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
  rw[eG]at ha⊢
  exact⟨Finset.mem_image_of_mem f ha.1,f.toHom.map_adj ha.2⟩
end ds.ee
end
section
namespace ds.ee
open aw
lemma dM{n:ℕ}{p:ℕ×ℕ}:p∈eM n↔p.1<p.2∧p.2<n:=by
 rcases p with⟨x,y⟩
 simp only[eM,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
 constructor
 ·rintro⟨a,ha,b,hb,rfl,rfl⟩
  exact⟨hb,ha⟩
 ·rintro⟨h1,h2⟩
  exact⟨y,h2,x,h1,rfl,rfl⟩
lemma ch{s m:ℕ}{p:ℕ×ℕ}:
  p∈aL s m↔∃a b,a<b∧b< m∧p=(s+a,s+b):=by
 simp only[aL,List.mem_map,dM]
 constructor
 ·rintro⟨q,⟨h1,h2⟩,rfl⟩
  exact⟨q.1,q.2,h1,h2,rfl⟩
 ·rintro⟨a,b,h1,h2,rfl⟩
  exact⟨(a,b),⟨h1,h2⟩,rfl⟩
lemma bh{s m t n:ℕ}{p:ℕ×ℕ}:
  p∈dg s m t n↔∃a< m,∃b<n,p=(s+a,t+b):=by
 simp only[dg,List.mem_flatMap,List.mem_map,List.mem_range,eq_comm]
lemma ku{L:List ℕ}{s:ℕ}{f:ℕ×List ℕ}{p:ℕ×ℕ}:
  p∈kq L s f↔∃k<L.getD f.1 0,∃t<wt L f.1 k,
   p=(s+pre L f.1 k+t,aj f.2 k):=by
 simp only[kq,List.mem_flatMap,List.mem_map,List.mem_range,eq_comm]
lemma d9{L:List ℕ}{n:ℕ}{fs:List (ℕ×List ℕ)}{p:ℕ×ℕ}:
  p∈i2 L n fs↔∃i<fs.length,
   p∈aL (n+i*size L) (size L)∨
    p∈kq L (n+i*size L) (fs.getD i (0,[])):=by
 simp only[i2,List.mem_flatMap,List.mem_range,List.mem_append]
lemma dX{L:List ℕ}{n:ℕ}{fs:List (ℕ×List ℕ)}{p:ℕ×ℕ}:
  p∈jC L n fs↔p∈eM n∨
   ∃i<fs.length,p∈dg (n+i*size L) (size L) 0 n:=by
 simp only[jC,List.mem_flatMap,List.mem_range,List.mem_append]
lemma kv{L:List ℕ}{n:ℕ}{f:ℕ×List ℕ}:
  kp L n f=true↔f.1<L.length∧f.2.length=L.getD f.1 0∧f.2.Nodup∧
   ∀x∈f.2,x<n:=by
 have hg:∀i (h:i<f.2.length),aj f.2 i=f.2[i]:=fun i h=>by
  simp[aj,h]
 have F6:(∀i<f.2.length,f.2.idxOf (aj f.2 i)=i)↔f.2.Nodup:=by
  constructor
  ·intro h
   refine List.nodup_iff_injective_get.mpr fun a b fL=>Fin.ext ?_
   have ha:=h a.1 a.2
   have hb:=h b.1 b.2
   rw[hg _ a.2]at ha
   rw[hg _ b.2]at hb
   rw[←ha,←hb]
   exact congrArg (fun x=>f.2.idxOf x) fL
  ·intro h i hi
   rw[hg i hi]
   exact h.idxOf_getElem i hi
 simp only[kp,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,iJ,
  List.mem_range,F6,and_assoc]
lemma l1{L:List ℕ}{A:aD}{f:ℕ×List ℕ}:
  f∈cL L A↔∃(j:Fin L.length) (z:Fin (L.get j)→Fin A.1),
   z∈(A.eh L).rel j∧f=(j.val,List.ofFn fun k=>(z k).val):=by
 have h:f∈cL L A↔f∈A.2∧kp L A.1 f=true:=by
  simp only[cL,List.mem_dedup,List.mem_flatMap]
  constructor
  ·rintro⟨g,hg,h⟩
   cases hv:kp L A.1 g
   ·simp[hv]at h
   ·simp only[hv,Bool.cond_true,List.mem_singleton]at h
    subst h
    exact⟨hg,hv⟩
  ·rintro⟨hf,hv⟩
   exact⟨f,hf,by simp[hv]⟩
 rw[h,kv]
 constructor
 ·rintro⟨hf,hj,gC,F6,ef⟩
  have D8:f.2.length=L.get ⟨f.1,hj⟩:=by simpa[hj]using gC
  let z:Fin (L.get ⟨f.1,hj⟩)→Fin A.1:=fun k=>
   ⟨f.2[k.val]'(by omega),ef _ (List.getElem_mem _)⟩
  have z3:(List.ofFn fun k=>(z k).val)=f.2:=by
   refine List.ext_getElem (by simp[D8]) fun i _ _=> ?_
   simp[z]
  refine⟨⟨f.1,hj⟩,z,⟨?_, ?_⟩, ?_⟩
  ·intro a b fL
   have:=congrArg Fin.val fL
   exact Fin.ext ((F6.getElem_inj_iff).mp this)
  ·change(f.1,List.ofFn fun k=>(z k).val)∈A.2
   rw[z3]
   exact hf
  ·change f=(f.1,List.ofFn fun k=>(z k).val)
   rw[z3]
 ·rintro⟨j,z,⟨eU,c9⟩,rfl⟩
  refine⟨c9,j.2,by simp, ?_, ?_⟩
  ·exact List.nodup_ofFn.mpr fun a b h=>eU (Fin.ext h)
  ·intro x hx
   obtain⟨k,rfl⟩:=List.mem_ofFn.mp hx
   exact(z k).2
lemma fP{r:ℕ}(g:Fin r→ℕ)(k:Fin r):
  aj (List.ofFn g) k.val=g k:=by
 simp[aj]
lemma cM{D:cT}{s m a:ℕ}(h:aL s m⊆D.2.1)(ha:a< m):
  Relation.ReflTransGen (jh D) (s+a) s:=by
 rcases Nat.eq_zero_or_pos a with rfl | kU
 ·exact Relation.ReflTransGen.refl
 ·refine Relation.ReflTransGen.single (Or.inr (h (ch.mpr ?_)))
  exact⟨0,a,kU,ha,by simp⟩
lemma i9{D:cT}{a b:ℕ}(h:Relation.ReflTransGen (jh D) a b):
  Relation.ReflTransGen (jh D) b a:=by
 induction h with
 | refl=>exact Relation.ReflTransGen.refl
 | tail _ Ik ih=>exact ih.head (Or.symm Ik)
structure mF(D:cT):Prop where
 valid:mK.pG D
 pos:0<D.1
 uR:∀u<D.1,Relation.ReflTransGen (jh D) u 0
 Il:D.2.1≠[]
lemma gm(s:ℕ){m:ℕ}(hm:2≤ m):aL s m≠[]:=
 List.ne_nil_of_mem (ch.mpr ⟨0,1,by omega,hm,rfl⟩)
lemma b8{s m n:ℕ}(h:s+m≤n):
  ∀e∈aL s m,e.1<n∧e.2<n:=by
 intro e he
 obtain⟨a,b,fL,hb,rfl⟩:=ch.mp he
 exact⟨by omega,by omega⟩
lemma cZ{s m t n N:ℕ}(hs:s+m≤N)(ht:t+n≤N):
  ∀e∈dg s m t n,e.1<N∧e.2<N:=by
 intro e he
 obtain⟨a,ha,b,hb,rfl⟩:=bh.mp he
 exact⟨by omega,by omega⟩
lemma um{m:ℕ}(hm:2≤ m):mF (r4 m):=by
 have h1:aL 0 m⊆(r4 m).2.1:=List.subset_append_left _ _
 have h2:aL (m-1) m⊆(r4 m).2.1:=List.subset_append_right _ _
 have hn:(r4 m).1=2*m-1:=rfl
 refine⟨⟨?_, ?_⟩,by omega,fun u hu=> ?_, ?_⟩
 ·intro e he
  rcases List.mem_append.mp he with he | he
  ·exact b8 (by omega) e he
  ·exact b8 (by omega) e he
 ·exact cZ (by omega) (by omega)
 ·rcases lt_or_ge u m with h | h
  ·have:=cM h1 h
   rwa[Nat.zero_add]at this
  ·have h3:=cM h2 (a:=u-(m-1)) (by omega)
   have h4:=cM h1 (a:=m-1) (by omega)
   rw[show m-1+(u-(m-1))=u by omega]at h3
   rw[Nat.zero_add]at h4
   exact h3.trans h4
 ·exact List.append_ne_nil_of_left_ne_nil (gm 0 hm) _
lemma sj{m:ℕ}(hm:2≤ m):mF (fu m):=by
 have h1:aL 0 m⊆(fu m).2.1:=by
  intro e he
  simp[fu,he]
 have h2:aL m m⊆(fu m).2.1:=by
  intro e he
  simp[fu,he]
 have h3:jh (fu m) m 0:=Or.inr (by simp[fu])
 have hn:(fu m).1=2*m:=rfl
 refine⟨⟨?_, ?_⟩,by omega,fun u hu=> ?_, ?_⟩
 ·intro e he
  simp only[fu,List.mem_append,List.mem_singleton]at he
  rcases he with(he | he) | rfl
  ·exact b8 (by omega) e he
  ·exact b8 (by omega) e he
  ·exact⟨by omega,by omega⟩
 ·exact cZ (by omega) (by omega)
 ·rcases lt_or_ge u m with h | h
  ·have:=cM h1 h
   rwa[Nat.zero_add]at this
  ·have h4:=cM h2 (a:=u-m) (by omega)
   rw[show m+(u-m)=u by omega]at h4
   exact h4.tail h3
 ·exact List.ne_nil_of_mem (h1 (ch.mpr ⟨0,1,by omega,hm,rfl⟩))
lemma uo{m:ℕ}(hm:2≤ m):mF (n7 m):=by
 have h1:aL 0 m⊆(n7 m).2.1:=List.subset_append_left _ _
 have hn:(n7 m).1=m+2:=rfl
 refine⟨⟨?_, ?_⟩,by omega,fun u hu=> ?_, ?_⟩
 ·intro e he
  simp only[n7,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]at he
  rcases he with he | rfl | rfl
  ·exact b8 (by omega) e he
  ·exact⟨by omega,by omega⟩
  ·exact⟨by omega,by omega⟩
 ·intro e he
  rcases List.mem_cons.mp he with rfl | he
  ·exact⟨by omega,by omega⟩
  ·exact cZ (by omega) (by omega) e he
 ·rcases lt_or_ge u m with h | h
  ·have:=cM h1 h
   rwa[Nat.zero_add]at this
  ·have h2:u=m∨u=m+1:=by omega
   refine Relation.ReflTransGen.single (Or.inr ?_)
   rcases h2 with rfl | rfl<;>simp[n7]
 ·exact List.append_ne_nil_of_left_ne_nil (gm 0 hm) _
lemma tH{m:ℕ}(hm:2≤ m):mF (lH m):=by
 have h1:aL 0 m⊆(lH m).2.1:=List.subset_append_left _ _
 have hn:(lH m).1=m+(m-1):=rfl
 refine⟨⟨?_, ?_⟩,by omega,fun u hu=> ?_, ?_⟩
 ·intro e he
  simp only[lH,List.mem_append,List.mem_map,List.mem_range]at he
  rcases he with he | ⟨i,hi,rfl⟩
  ·exact b8 (by omega) e he
  ·exact⟨by omega,by omega⟩
 ·exact cZ (by omega) (by omega)
 ·rcases lt_or_ge u m with h | h
  ·have:=cM h1 h
   rwa[Nat.zero_add]at this
  ·have h2:jh (lH m) u (u-m):=by
    refine Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨u-m, ?_, ?_⟩))
    ·exact List.mem_range.mpr (by omega)
    ·rw[show m+(u-m)=u by omega]
   have h3:=cM h1 (a:=u-m) (by omega)
   rw[Nat.zero_add]at h3
   exact h3.head h2
 ·exact List.append_ne_nil_of_left_ne_nil (gm 0 hm) _
lemma qh{m:ℕ}(hm:2≤ m):mF (cC m):=by
 have h1:aL 0 m⊆(cC m).2.1:=by
  intro e he
  simp[cC,he]
 have h2:aL m m⊆(cC m).2.1:=by
  intro e he
  simp[cC,he]
 have e1:jh (cC m) (2*m) 0:=Or.inr (by simp[cC])
 have e2:jh (cC m) m (2*m+1):=Or.inl (by simp[cC])
 have e3:jh (cC m) (2*m+1) (2*m):=Or.inr (by simp[cC])
 have r2:Relation.ReflTransGen (jh (cC m)) (2*m+1) 0:=
  (Relation.ReflTransGen.single e3).tail e1
 have hn:(cC m).1=2*m+2:=rfl
 refine⟨⟨?_, ?_⟩,by omega,fun u hu=> ?_, ?_⟩
 ·intro e he
  simp only[cC,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]at he
  rcases he with(he | he) | rfl | rfl | rfl
  ·exact b8 (by omega) e he
  ·exact b8 (by omega) e he
  ·exact⟨by omega,by omega⟩
  ·exact⟨by omega,by omega⟩
  ·exact⟨by omega,by omega⟩
 ·intro e he
  rcases List.mem_append.mp he with he | he
  ·exact cZ (by omega) (by omega) e he
  ·exact cZ (by omega) (by omega) e he
 ·rcases lt_or_ge u m with h | h
  ·have:=cM h1 h
   rwa[Nat.zero_add]at this
  ·rcases lt_or_ge u (2*m)with h' | h'
   ·have h4:=cM h2 (a:=u-m) (by omega)
    rw[show m+(u-m)=u by omega]at h4
    exact h4.trans (r2.head e2)
   ·have h5:u=2*m∨u=2*m+1:=by omega
    rcases h5 with rfl | rfl
    ·exact Relation.ReflTransGen.single e1
    ·exact r2
 ·exact List.ne_nil_of_mem (h1 (ch.mpr ⟨0,1,by omega,hm,rfl⟩))
lemma oV{m:ℕ}(hm:2≤ m):mF (bx m):=by
 have h1:aL 0 m⊆(bx m).2.1:=by
  intro e he
  simp[bx,he]
 have h2:aL m m⊆(bx m).2.1:=by
  intro e he
  simp[bx,he]
 have e1:jh (bx m) (2*m) 0:=Or.inr (by simp[bx])
 have e2:jh (bx m) m (2*m+1):=Or.inl (by simp[bx])
 have e3:jh (bx m) (2*m+2) (2*m):=Or.inr (by simp[bx])
 have e4:jh (bx m) (2*m+1) (2*m+2):=Or.inl (by simp[bx])
 have r3:Relation.ReflTransGen (jh (bx m)) (2*m+2) 0:=
  (Relation.ReflTransGen.single e3).tail e1
 have r2:Relation.ReflTransGen (jh (bx m)) (2*m+1) 0:=r3.head e4
 have hn:(bx m).1=2*m+3:=rfl
 refine⟨⟨?_, ?_⟩,by omega,fun u hu=> ?_, ?_⟩
 ·intro e he
  simp only[bx,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]at he
  rcases he with(he | he) | rfl | rfl | rfl | rfl
  ·exact b8 (by omega) e he
  ·exact b8 (by omega) e he
  ·exact⟨by omega,by omega⟩
  ·exact⟨by omega,by omega⟩
  ·exact⟨by omega,by omega⟩
  ·exact⟨by omega,by omega⟩
 ·intro e he
  rcases List.mem_cons.mp he with rfl | he
  ·exact⟨by omega,by omega⟩
  rcases List.mem_append.mp he with he | he
  ·exact cZ (by omega) (by omega) e he
  ·exact cZ (by omega) (by omega) e he
 ·rcases lt_or_ge u m with h | h
  ·have:=cM h1 h
   rwa[Nat.zero_add]at this
  ·rcases lt_or_ge u (2*m)with h' | h'
   ·have h4:=cM h2 (a:=u-m) (by omega)
    rw[show m+(u-m)=u by omega]at h4
    exact h4.trans (r2.head e2)
   ·have h5:u=2*m∨u=2*m+1∨u=2*m+2:=by omega
    rcases h5 with rfl | rfl | rfl
    ·exact Relation.ReflTransGen.single e1
    ·exact r2
    ·exact r3
 ·exact List.ne_nil_of_mem (h1 (ch.mpr ⟨0,1,by omega,hm,rfl⟩))
lemma jN{L:List ℕ}(hL:∀r∈L,2≤r){A:aD}
  (hc:(A.eh L).eW.Connected)(xA:(A.eh L).kn)(u:Fin A.1):
  ∃(j:Fin L.length) (z:Fin (L.get j)→Fin A.1),
   z∈(A.eh L).rel j∧u∈Set.range z:=by
 obtain⟨j,z,hz⟩:=xA
 have h2:2≤L.get j:=hL _ (List.get_mem L j)
 have dj:z ⟨0,by omega⟩≠z ⟨1,by omega⟩:=by
  intro h
  exact absurd (congrArg Fin.val (hz.1 h)) (Nat.zero_ne_one)
 have:∃v,v≠u:=by
  by_cases h:z ⟨0,by omega⟩=u
  ·exact⟨_,fun h'=>dj (h.trans h'.symm)⟩
  ·exact⟨_,h⟩
 obtain⟨v,hv⟩:=this
 obtain⟨w⟩:=hc.preconnected u v
 cases w with
 | nil=>exact absurd rfl hv
 | cons bU _=>
  obtain⟨_,h | h⟩:=bU
  ·obtain⟨j',z',o4,hu,_⟩:=h
   exact⟨j',z',o4,hu⟩
  ·obtain⟨j',z',o4,_,hu⟩:=h
   exact⟨j',z',o4,hu⟩
lemma qV{L:List ℕ}(hL:∀r∈L,2≤r){A:aD}
  (hc:(A.eh L).eW.Connected)(xA:(A.eh L).kn):
  mF (pattern L A):=by
 have hm:=c2 L
 have hn:0<A.1:=by
  obtain⟨v⟩:=hc.nonempty
  exact lt_of_le_of_lt (Nat.zero_le _) v.2
 have sm:∀i<(cL L A).length,
   A.1+i*size L+size L≤A.1+(cL L A).length*size L:=by
  intro i hi
  have:=Nat.mul_le_mul_right (size L) (Nat.succ_le_of_lt hi)
  rw[Nat.succ_mul]at this
  omega
 have uF:∀i<(cL L A).length,
   aL (A.1+i*size L) (size L)⊆(pattern L A).2.1:=
  fun i hi e he=>d9.mpr ⟨i,hi,Or.inl he⟩
 have Cs:∀i<(cL L A).length,
   kq L (A.1+i*size L) ((cL L A).getD i (0,[]))⊆(pattern L A).2.1:=
  fun i hi e he=>d9.mpr ⟨i,hi,Or.inr he⟩
 have sn:∀i<(cL L A).length,∃(j:Fin L.length)
   (z:Fin (L.get j)→Fin A.1),z∈(A.eh L).rel j∧
     (cL L A).getD i (0,[])=(j.val,List.ofFn fun k=>(z k).val):=by
  intro i hi
  have h:(cL L A).getD i (0,[])∈cL L A:=by
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
   exact List.getElem_mem hi
  exact l1.mp h
 have qi:∀i<(cL L A).length,∀(j:Fin L.length)
   (z:Fin (L.get j)→Fin A.1),
   (cL L A).getD i (0,[])=(j.val,List.ofFn fun k=>(z k).val)→
   ∀k:Fin (L.get j),Relation.ReflTransGen (jh (pattern L A))
    (A.1+i*size L) (z k).val:=by
  intro i hi j z bY k
  have hr:2≤L.get j:=hL _ (List.get_mem L j)
  have kU:0<wt L j k:=sa j.2 hr k.2
  have D9:jh (pattern L A) (A.1+i*size L+pre L j k+0) (z k).val:=by
   refine Or.inl (Cs i hi (ku.mpr ?_))
   rw[bY]
   refine⟨k,by simp,0,kU, ?_⟩
   change _=(_,aj (List.ofFn fun k=>(z k).val) k.val)
   rw[fP]
  have ef:pre L j k+0<size L:=
   lt_of_lt_of_le (mV j.2 hr k.2 kU) (Nat.le_add_right _ 2)
  have h:=cM (uF i hi) ef
  rw[←Nat.add_assoc]at h
  exact(i9 h).tail D9
 have qj:∀(j:Fin L.length) (z:Fin (L.get j)→Fin A.1),z∈(A.eh L).rel j→
   ∃i<(cL L A).length,
    (cL L A).getD i (0,[])=(j.val,List.ofFn fun k=>(z k).val):=by
  intro j z hz
  have h:(j.val,List.ofFn fun k=>(z k).val)∈cL L A:=
   l1.mpr ⟨j,z,hz,rfl⟩
  obtain⟨i,hi,F7⟩:=List.getElem_of_mem h
  exact⟨i,hi,by rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,F7];rfl⟩
 have aN:∀a b:Fin A.1,(A.eh L).eW.Adj a b→
   Relation.ReflTransGen (jh (pattern L A)) a.val b.val:=by
  intro a b fL
  have sA:∀a b:Fin A.1,(∃j,∃z∈(A.eh L).rel j,
    a∈Set.range z∧b∈Set.range z)→
    Relation.ReflTransGen (jh (pattern L A)) a.val b.val:=by
   rintro a b ⟨j,z,hz,⟨k,rfl⟩,⟨k',rfl⟩⟩
   obtain⟨i,hi,bY⟩:=qj j z hz
   exact(i9 (qi i hi j z bY k)).trans (qi i hi j z bY k')
  rcases fL.2 with h | h
  ·exact sA a b h
  ·exact i9 (sA b a h)
 have z4:∀u (hu:u<A.1),Relation.ReflTransGen (jh (pattern L A)) u 0:=by
  intro u hu
  obtain⟨w⟩:=hc.preconnected ⟨u,hu⟩ ⟨0,hn⟩
  have h:∀{a b:Fin A.1},(A.eh L).eW.Walk a b→
    Relation.ReflTransGen (jh (pattern L A)) a.val b.val:=by
   intro a b w
   induction w with
   | nil=>exact Relation.ReflTransGen.refl
   | cons bU _ ih=>exact(aN _ _ bU).trans ih
  exact h w
 have dj:0<(cL L A).length:=by
  obtain⟨j,z,hz⟩:=xA
  obtain⟨i,hi,_⟩:=qj j z hz
  omega
 have Gs:(pattern L A).1=A.1+(cL L A).length*size L:=rfl
 refine⟨⟨?_, ?_⟩,by omega,fun u hu=> ?_, ?_⟩
 ·intro e he
  obtain⟨i,hi,he | he⟩:=d9.mp he
  ·exact b8 (sm i hi) e he
  ·obtain⟨j,z,_,bY⟩:=sn i hi
   obtain⟨k,hk,t,ht,rfl⟩:=ku.mp he
   rw[bY]at hk ht⊢
   have uQ:k<L.get j:=by simpa using hk
   have hr:2≤L.get j:=hL _ (List.get_mem L j)
   have h1:pre L j.val k+t<size L:=
    lt_of_lt_of_le (mV j.2 hr uQ ht) (Nat.le_add_right _ 2)
   have h2:=sm i hi
   have h3:aj (List.ofFn fun k=>(z k).val) k=(z ⟨k,uQ⟩).val:=
    fP (fun k=>(z k).val) ⟨k,uQ⟩
   refine⟨?_, ?_⟩
   ·change A.1+i*size L+pre L j.val k+t<_
    omega
   ·change aj (List.ofFn fun k=>(z k).val) k<_
    rw[h3]
    have:=(z ⟨k,uQ⟩).2
    omega
 ·intro e he
  rcases dX.mp he with he | ⟨i,hi,he⟩
  ·have:=dM.mp he
   exact⟨by omega,by omega⟩
  ·have h2:=sm i hi
   exact cZ h2 (by omega) e he
 ·rcases lt_or_ge u A.1 with h | h
  ·exact z4 u h
  ·have GN:u-A.1<(cL L A).length*size L:=by omega
   have hi:(u-A.1)/size L<(cL L A).length:=
    Nat.div_lt_of_lt_mul (by rwa[Nat.mul_comm])
   have ha:(u-A.1)% size L<size L:=Nat.mod_lt _ (by omega)
   have Bw:A.1+(u-A.1)/size L*size L+(u-A.1)% size L=u:=by
    have:=Nat.div_add_mod (u-A.1) (size L)
    rw[Nat.mul_comm]at this
    omega
   have h1:=cM (uF _ hi) ha
   rw[Bw]at h1
   obtain⟨j,z,_,bY⟩:=sn _ hi
   have hr:2≤L.get j:=hL _ (List.get_mem L j)
   have h2:=qi _ hi j z bY ⟨0,by omega⟩
   exact h1.trans (h2.trans (z4 _ (z _).2))
 ·exact List.ne_nil_of_mem
   (uF 0 dj (ch.mpr ⟨0,1,by omega,hm,rfl⟩))
lemma ss (l:List ℕ)(d:ℕ):d≤l.foldr max d∧∀x∈l,x≤l.foldr max d:=by
 induction l with
 | nil=>simp
 | cons a l ih=>
  refine⟨le_trans ih.1 (le_max_right _ _),fun x hx=> ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  ·exact le_max_left _ _
  ·exact le_trans (ih.2 x hx) (le_max_right _ _)
lemma lM{L:List ℕ}(hL:∀r∈L,2≤r){F:List aD}
  (hF:∀A∈F,(A.eh L).eW.Connected∧(A.eh L).kn):
  ∀D∈eY (L,F),mF D∧D.1≤bound (L,F):=by
 intro D hD
 have hm:=c2 L
 have hb:=ss
  (F.map fun A=>A.1+(cL L A).length*size L) (2*size L+3)
 have rl:D.1≤2*size L+3→D.1≤bound (L,F):=fun h=>le_trans h hb.1
 simp only[eY,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
  List.mem_map]at hD
 rcases hD with(rfl | rfl | rfl | rfl | rfl | rfl) | ⟨A,hA,rfl⟩
 ·exact⟨um hm,rl (by change 2*size L-1≤_;omega)⟩
 ·exact⟨sj hm,rl (by change 2*size L≤_;omega)⟩
 ·exact⟨uo hm,rl (by change size L+2≤_;omega)⟩
 ·exact⟨tH hm,rl (by change size L+(size L-1)≤_;omega)⟩
 ·exact⟨qh hm,rl (by change 2*size L+2≤_;omega)⟩
 ·exact⟨oV hm,rl (le_refl (2*size L+3))⟩
 ·exact⟨qV hL (hF A hA).1 (hF A hA).2,hb.2 _ (List.mem_map.mpr ⟨A,hA,rfl⟩)⟩
lemma iK{x:List ℕ×List aD}
  (h:∀D∈eY x,mF D∧D.1≤bound x){V:Type*}(G:SimpleGraph V):
  p3 (ks x) G↔∀D∈eY x,¬∃φ,cD D G φ:=by
 classical
 have hv:∀D∈eY x,mK.pG D∧0<D.1:=fun D hD=>
  ⟨(h D hD).1.valid,(h D hD).1.pos⟩
 constructor
 ·rintro F8 D hD ⟨φ,hE,hN⟩
  obtain⟨sound,oq⟩:=h D hD
  let rn:Finset V:=(Finset.range D.1).image φ
  let e:rn≃Fin rn.card:=rn.equivFin
  have c9:∀u<D.1,φ u∈rn:=fun u hu=>
   Finset.mem_image_of_mem φ (Finset.mem_range.mpr hu)
  have hk:rn.card≤bound x:=
   le_trans (le_trans Finset.card_image_le (by simp)) oq
  let g:Fin rn.card→V:=fun c=>(e.symm c).val
  have Ea:Function.Injective g:=fun a b fL=>e.symm.injective (Subtype.ext fL)
  let E:=(eM rn.card).filter fun p=>
   if hp:p.1<rn.card∧p.2<rn.card then
    decide (G.Adj (g ⟨p.1,hp.1⟩) (g ⟨p.2,hp.2⟩))
   else false
  have bU:∀a b:Fin rn.card,
    (aw.cW.jB (rn.card,E)).Adj a b↔G.Adj (g a) (g b):=by
   have z5:∀a b:Fin rn.card,
     (a.val,b.val)∈E↔a.val<b.val∧G.Adj (g a) (g b):=by
    intro a b
    simp only[E,List.mem_filter,dM,a.2,b.2,and_self,dite_true,
     decide_eq_true_eq,Fin.eta,and_true]
   rintro⟨a,ha⟩ ⟨b,hb⟩
   rw[j3,z5 ⟨a,ha⟩ ⟨b,hb⟩,z5 ⟨b,hb⟩ ⟨a,ha⟩]
   constructor
   ·rintro⟨_,⟨_,h⟩ | ⟨_,h⟩⟩
    ·exact h
    ·exact h.symm
   ·intro h
    have dj:a≠b:=fun fL=>h.ne (by subst fL;rfl)
    rcases lt_or_gt_of_ne dj with ef | ef
    ·exact⟨dj,Or.inl ⟨ef,h⟩⟩
    ·exact⟨dj,Or.inr ⟨ef,h.symm⟩⟩
  have h0:0<rn.card:=Finset.card_pos.mpr ⟨_,c9 0 sound.pos⟩
  let ψ:ℕ→Fin rn.card:=fun u=>
   if hu:u<D.1 then e ⟨φ u,c9 u hu⟩else⟨0,h0⟩
  have yb:∀u<D.1,g (ψ u)=φ u:=by
   intro u hu
   simp only[g,ψ,dif_pos hu,Equiv.symm_apply_apply]
  have o7:cD D (aw.cW.jB (rn.card,E)) ψ:=by
   refine⟨fun a ha=> ?_,fun p hp bY=> ?_⟩
   ·rw[bU,yb _ (sound.valid.1 a ha).1,yb _ (sound.valid.1 a ha).2]
    exact hE a ha
   ·refine hN p hp ?_
    rw[←yb _ (sound.valid.2 p hp).1,←yb _ (sound.valid.2 p hp).2,bY]
  have Eb:∀c:Fin rn.card,∃u<D.1,ψ u=c:=by
   intro c
   obtain⟨u,hu,Im⟩:=Finset.mem_image.mp (e.symm c).2
   rw[Finset.mem_range]at hu
   refine⟨u,hu,Ea ?_⟩
   rw[yb u hu]
   exact Im
  have fX:∀u,Relation.ReflTransGen (jh D) u 0→u<D.1→
    (aw.cW.jB (rn.card,E)).Reachable (ψ u) (ψ 0):=by
   intro u hu
   induction hu using Relation.ReflTransGen.head_induction_on with
   | refl=>exact fun _=>SimpleGraph.Reachable.refl _
   | @head a b fL _ ih=>
    intro _
    rcases fL with fL | fL
    ·exact(o7.1 _ fL).reachable.trans (ih (sound.valid.1 _ fL).2)
    ·exact(o7.1 _ fL).reachable.symm.trans (ih (sound.valid.1 _ fL).1)
  have lq:∀c,(aw.cW.jB (rn.card,E)).Reachable c (ψ 0):=by
   intro c
   obtain⟨u,hu,rfl⟩:=Eb c
   exact fX u (sound.uR u hu) hu
  have xB:(aw.cW.jB (rn.card,E)).Connected:=
   { preconnected := fun a b => (lq a).trans (lq b).symm
     nonempty:=⟨ψ 0⟩}
  have hB:(rn.card,E)∈ks x:=
   mU.mpr ⟨_,E,hk,mT _ _,(kL _ _).mpr xB,
    (nE hv).mpr ⟨D,hD,ψ,o7⟩,rfl⟩
  exact F8 _ hB ⟨⟨⟨g,fun{a b} fL=>(bU a b).mp fL⟩,Ea⟩⟩
 ·intro EL B hB ou
  obtain⟨c⟩:=ou
  obtain⟨k,E,_,_,_,z6,rfl⟩:=mU.mp hB
  obtain⟨D,hD,ψ,hE,hN⟩:=(nE hv).mp z6
  exact EL D hD ⟨fun u=>c (ψ u),fun a ha=>c.toHom.map_adj (hE a ha),
   fun p hp bY=>hN p hp (c.injective bY)⟩
lemma od{x:List ℕ×List aD}
  (h:∀D∈eY x,mF D∧D.1≤bound x):
  ∀B∈ks x,B.Connected:=by
 intro B hB
 obtain⟨k,E,_,_,xB,z6,rfl⟩:=mU.mp hB
 exact(kL _ _).mp xB
end ds.ee
end
section
namespace ds.ee
open aw
section BN
variable{V:Type*}{G:SimpleGraph V}{m s:ℕ}{φ:ℕ→V}
lemma jj(h:∀e∈aL s m,G.Adj (φ e.1) (φ e.2)):
  Set.InjOn (fun a=>φ (s+a)) (Set.Iio m):=by
 intro a ha b hb fL
 by_contra dj
 rcases lt_or_gt_of_ne dj with ef | ef
 ·exact(h _ (ch.mpr ⟨a,b,ef,hb,rfl⟩)).ne fL
 ·exact(h _ (ch.mpr ⟨b,a,ef,ha,rfl⟩)).ne fL.symm
open Classical in
lemma cj(h:∀e∈aL s m,G.Adj (φ e.1) (φ e.2)):
  G.IsNClique m ((Finset.range m).image fun a=>φ (s+a)):=by
 refine⟨?_, ?_⟩
 ·intro x hx y hy q5
  obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
  obtain⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
  rw[Finset.mem_range]at ha hb
  rcases lt_trichotomy a b with ef | rfl | ef
  ·exact h _ (ch.mpr ⟨a,b,ef,hb,rfl⟩)
  ·exact absurd rfl q5
  ·exact(h _ (ch.mpr ⟨b,a,ef,ha,rfl⟩)).symm
 ·rw[Finset.card_image_of_injOn,Finset.card_range]
  rw[Finset.coe_range]
  exact jj h
lemma dN{Q:Finset V}(hQ:G.IsNClique m Q){f:ℕ→V}
  (hf:Set.InjOn f (Set.Iio m))(c9:∀a< m,f a∈Q)
  (GO:∀a< m,φ (s+a)=f a):
  ∀e∈aL s m,G.Adj (φ e.1) (φ e.2):=by
 intro e he
 obtain⟨a,b,fL,hb,rfl⟩:=ch.mp he
 have ha:a< m:=lt_trans fL hb
 change G.Adj (φ (s+a)) (φ (s+b))
 rw[GO a ha,GO b hb]
 exact hQ.isClique (c9 a ha) (c9 b hb) fun h=>fL.ne (hf ha hb h)
lemma d7{Q:Finset V}(hQ:G.IsNClique m Q){a:ℕ}(ha:a< m){x:V}
  (hx:x∈Q):∃f:ℕ→V,Set.InjOn f (Set.Iio m)∧(∀n< m,f n∈Q)∧f a=x:=by
 classical
 let e0:Fin m≃Q:=(Q.equivFinOfCardEq hQ.card_eq).symm
 let e:Fin m≃Q:=(Equiv.swap ⟨a,ha⟩ (e0.symm ⟨x,hx⟩)).trans e0
 let f:ℕ→V:=fun n=>if h:n< m then(e ⟨n,h⟩).val else x
 have hf:∀n (h:n< m),f n=(e ⟨n,h⟩).val:=fun n h=>dif_pos h
 refine⟨f,fun p hp q hq h=> ?_,fun n hn=> ?_, ?_⟩
 ·rw[hf p hp,hf q hq]at h
  exact congrArg Fin.val (e.injective (Subtype.ext h))
 ·rw[hf n hn]
  exact(e _).2
 ·rw[hf a ha]
  simp[e]
lemma oW{Q:Finset V}(hQ:G.IsNClique m Q){a b:ℕ}(ha:a< m)
  (hb:b< m)(fL:a≠b){x y:V}(hx:x∈Q)(hy:y∈Q)(q5:x≠y):
  ∃f:ℕ→V,Set.InjOn f (Set.Iio m)∧(∀n< m,f n∈Q)∧f a=x∧f b=y:=by
 classical
 obtain⟨g,hg,uS,GQ⟩:=d7 hQ ha hx
 have F9:(Finset.range m).image g=Q:=by
  refine Finset.eq_of_subset_of_card_le (fun z hz=> ?_) ?_
  ·obtain⟨n,hn,rfl⟩:=Finset.mem_image.mp hz
   exact uS n (Finset.mem_range.mp hn)
  ·rw[Finset.card_image_of_injOn (by rwa[Finset.coe_range]),Finset.card_range,
    hQ.card_eq]
 obtain⟨c,hc,GR⟩:=Finset.mem_image.mp (F9.symm▸hy)
 rw[Finset.mem_range]at hc
 have In:c≠a:=by
  intro h
  exact q5 (by rw[←GQ,←GR,h])
 have xC:∀n< m,Equiv.swap b c n< m:=by
  intro n hn
  rw[Equiv.swap_apply_def]
  split_ifs<;>assumption
 refine⟨fun n=>g (Equiv.swap b c n),fun p hp q hq h=> ?_,fun n hn=>uS _ (xC n hn),
  ?_, ?_⟩
 ·exact(Equiv.swap b c).injective (hg (xC p hp) (xC q hq) h)
 ·change g (Equiv.swap b c a)=x
  rw[Equiv.swap_apply_of_ne_of_ne fL In.symm,GQ]
 ·change g (Equiv.swap b c b)=y
  rw[Equiv.swap_apply_left,GR]
end BN
section Ec
variable{V:Type*}{G:SimpleGraph V}{L:List ℕ}
lemma lN(h:¬∃φ,cD (r4 (size L)) G φ)(Q Q':Finset V)
  (hQ:G.IsNClique (size L) Q)(sg:G.IsNClique (size L) Q')(dj:Q≠Q'):
  Disjoint Q Q':=by
 classical
 have hm:=c2 L
 by_contra hd
 obtain⟨v,hv,sB⟩:=Finset.not_disjoint_iff.mp hd
 have kV:¬Q⊆Q':=fun hs=>
  dj (Finset.eq_of_subset_of_card_le hs (by rw[hQ.card_eq,sg.card_eq]))
 obtain⟨w,hw,EM⟩:=Finset.not_subset.mp kV
 obtain⟨f,hf,sD,zj,uz⟩:=oW hQ (a:=0) (b:=size L-1) (by omega)
  (by omega) (by omega) hw hv (fun h=>EM (h▸sB))
 obtain⟨g,hg,uS,BO⟩:=d7 sg (a:=0) (by omega) sB
 let φ:ℕ→V:=fun n=>if n<size L then f n else g (n-(size L-1))
 have p1:∀a<size L,φ (0+a)=f a:=fun a ha=>by
  rw[Nat.zero_add]
  exact if_pos ha
 have p2:∀b<size L,φ (size L-1+b)=g b:=by
  intro b hb
  rcases Nat.eq_zero_or_pos b with rfl | kU
  ·have:size L-1<size L:=by omega
   simp only[φ,Nat.add_zero,this,ite_true,uz,BO]
  ·have h1:¬size L-1+b<size L:=by omega
   have h2:size L-1+b-(size L-1)=b:=by omega
   simp only[φ,h1,ite_false,h2]
 refine h ⟨φ,fun e he=> ?_,fun p hp=> ?_⟩
 ·rcases List.mem_append.mp he with he | he
  ·exact dN hQ hf sD p1 e he
  ·exact dN sg hg uS p2 e he
 ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
  have zk:a=0:=by omega
  subst zk
  change φ (0+0)≠φ (size L-1+b)
  rw[p1 0 (by omega),p2 b hb,zj]
  exact fun h=>EM (h▸uS b hb)
lemma lO(h:¬∃φ,cD (fu (size L)) G φ)
  (hd:∀Q Q',G.IsNClique (size L) Q→G.IsNClique (size L) Q'→Q≠Q'→Disjoint Q Q')
  (Q Q':Finset V)(hQ:G.IsNClique (size L) Q)(sg:G.IsNClique (size L) Q')
  (dj:Q≠Q')(x:V)(hx:x∈Q)(y:V)(hy:y∈Q'):¬G.Adj x y:=by
 intro bU
 have hm:=c2 L
 obtain⟨f,hf,sD,zj⟩:=d7 hQ (a:=0) (by omega) hx
 obtain⟨g,hg,uS,BO⟩:=d7 sg (a:=0) (by omega) hy
 let φ:ℕ→V:=fun n=>if n<size L then f n else g (n-size L)
 have p1:∀a<size L,φ (0+a)=f a:=fun a ha=>by
  rw[Nat.zero_add]
  exact if_pos ha
 have p2:∀b<size L,φ (size L+b)=g b:=by
  intro b _
  have h1:¬size L+b<size L:=by omega
  simp only[φ,h1,ite_false,Nat.add_sub_cancel_left]
 refine h ⟨φ,fun e he=> ?_,fun p hp=> ?_⟩
 ·simp only[fu,List.mem_append,List.mem_singleton]at he
  rcases he with(he | he) | rfl
  ·exact dN hQ hf sD p1 e he
  ·exact dN sg hg uS p2 e he
  ·have q1:=p1 0 (by omega)
   have q2:=p2 0 (by omega)
   rw[Nat.zero_add]at q1
   rw[Nat.add_zero]at q2
   change G.Adj (φ 0) (φ (size L))
   rw[q1,q2,zj,BO]
   exact bU
 ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
  change φ (0+a)≠φ (size L+b)
  rw[p1 a ha,p2 b hb]
  exact fun h=>Finset.disjoint_left.mp (hd Q Q' hQ sg dj) (sD a ha) (h▸uS b hb)
lemma k4(h:¬∃φ,cD (n7 (size L)) G φ)(Q:Finset V)
  (hQ:G.IsNClique (size L) Q)(x:V)(hx:x∈Q)(y y':V)(hy:y∉Q)(sW:y'∉Q)
  (h1:G.Adj x y)(h2:G.Adj x y'):y=y':=by
 by_contra dj
 have hm:=c2 L
 obtain⟨f,hf,sD,zj⟩:=d7 hQ (a:=0) (by omega) hx
 let φ:ℕ→V:=fun n=>if n<size L then f n else if n=size L then y else y'
 have p1:∀a<size L,φ (0+a)=f a:=fun a ha=>by
  rw[Nat.zero_add]
  exact if_pos ha
 have q0:φ 0=x:=by
  have:=p1 0 (by omega)
  rw[Nat.zero_add]at this
  rw[this,zj]
 have qy:φ (size L)=y:=by simp only[φ,lt_irrefl,ite_false,ite_true]
 have Ga:φ (size L+1)=y':=by
  have h3:¬size L+1<size L:=by omega
  have h4:¬size L+1=size L:=by omega
  simp only[φ,h3,h4,ite_false]
 refine h ⟨φ,fun e he=> ?_,fun p hp=> ?_⟩
 ·simp only[n7,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]at he
  rcases he with he | rfl | rfl
  ·exact dN hQ hf sD p1 e he
  ·change G.Adj (φ 0) (φ (size L))
   rwa[q0,qy]
  ·change G.Adj (φ 0) (φ (size L+1))
   rwa[q0,Ga]
 ·rcases List.mem_cons.mp hp with rfl | hp
  ·change φ (size L)≠φ (size L+1)
   rwa[qy,Ga]
  ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
   change φ (size L+a)≠φ (0+b)
   rw[p1 b hb]
   have zi:a=0∨a=1:=by omega
   rcases zi with rfl | rfl
   ·rw[Nat.add_zero,qy]
    exact fun h=>hy (h▸sD b hb)
   ·rw[Ga]
    exact fun h=>sW (h▸sD b hb)
lemma mg(h:¬∃φ,cD (lH (size L)) G φ)(Q:Finset V)
  (hQ:G.IsNClique (size L) Q)(T:Finset V)(hT:T⊆Q)
  (gT:∀x∈T,∃y∉Q,G.Adj x y):T.card≤cK L:=by
 classical
 by_contra lL
 have kM:size L=cK L+2:=rfl
 have Gb:(Q\T).card≤1:=by
  have:=Finset.card_sdiff_add_card_eq_card hT
  rw[hQ.card_eq]at this
  omega
 have hw:∃w∈Q,∀x∈Q,x≠w→x∈T:=by
  rcases (Q\T).eq_empty_or_nonempty with he | ⟨w,hw⟩
  ·obtain⟨w,hw⟩:Q.Nonempty:=Finset.card_pos.mp (by rw[hQ.card_eq];omega)
   exact⟨w,hw,fun x hx _=>Finset.sdiff_eq_empty_iff_subset.mp he hx⟩
  ·refine⟨w,(Finset.mem_sdiff.mp hw).1,fun x hx dj=> ?_⟩
   by_contra Io
   exact dj (Finset.card_le_one.mp Gb x (Finset.mem_sdiff.mpr ⟨hx,Io⟩) w hw)
 obtain⟨w,Ip,Iq⟩:=hw
 obtain⟨f,hf,sD,BP⟩:=d7 hQ (a:=size L-1) (by omega) Ip
 have GS:∀i<size L-1,f i∈T:=by
  intro i hi
  have Cn:i<size L:=by omega
  have fR:size L-1<size L:=by omega
  refine Iq _ (sD i Cn) fun h=> ?_
  have:=hf Cn fR (h.trans BP.symm)
  omega
 have o0:∀x,∃y,x∈T→y∉Q∧G.Adj x y:=by
  intro x
  by_cases hx:x∈T
  ·obtain⟨y,hy⟩:=gT x hx
   exact⟨y,fun _=>hy⟩
  ·exact⟨x,fun h=>absurd h hx⟩
 choose out fT using o0
 let φ:ℕ→V:=fun n=>if n<size L then f n else out (f (n-size L))
 have p1:∀a<size L,φ (0+a)=f a:=fun a ha=>by
  rw[Nat.zero_add]
  exact if_pos ha
 have p2:∀i,φ (size L+i)=out (f i):=by
  intro i
  have h1:¬size L+i<size L:=by omega
  simp only[φ,h1,ite_false,Nat.add_sub_cancel_left]
 refine h ⟨φ,fun e he=> ?_,fun p hp=> ?_⟩
 ·simp only[lH,List.mem_append,List.mem_map,List.mem_range]at he
  rcases he with he | ⟨i,hi,rfl⟩
  ·exact dN hQ hf sD p1 e he
  ·have q:=p1 i (by omega)
   rw[Nat.zero_add]at q
   change G.Adj (φ i) (φ (size L+i))
   rw[q,p2]
   exact(fT _ (GS i hi)).2
 ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
  change φ (size L+a)≠φ (0+b)
  rw[p1 b hb,p2]
  exact fun h=>(fT _ (GS a ha)).1 (h▸sD b hb)
lemma k5(h:¬∃φ,cD (cC (size L)) G φ)
  (z:V)(hz:z∈dR G (size L))(z':V)(o4:z'∈dR G (size L)):
  ¬G.Adj z z':=by
 intro bU
 have hm:=c2 L
 obtain⟨Q,hQ,tG,x,hx,yi⟩:=hz
 obtain⟨Q',sg,xx,x',Ed,BQ⟩:=o4
 obtain⟨f,hf,sD,zj⟩:=d7 hQ (a:=0) (by omega) hx
 obtain⟨g,hg,uS,BO⟩:=d7 sg (a:=0) (by omega) Ed
 let φ:ℕ→V:=fun n=>if n<size L then f n
  else if n<2*size L then g (n-size L)else if n=2*size L then z else z'
 have p1:∀a<size L,φ (0+a)=f a:=fun a ha=>by
  rw[Nat.zero_add]
  exact if_pos ha
 have p2:∀b<size L,φ (size L+b)=g b:=by
  intro b hb
  have h1:¬size L+b<size L:=by omega
  have h2:size L+b<2*size L:=by omega
  simp only[φ,h1,h2,ite_false,ite_true,Nat.add_sub_cancel_left]
 have q0:φ 0=x:=by
  have:=p1 0 (by omega)
  rw[Nat.zero_add]at this
  rw[this,zj]
 have qm:φ (size L)=x':=by
  have:=p2 0 (by omega)
  rw[Nat.add_zero]at this
  rw[this,BO]
 have qz:φ (2*size L)=z:=by
  have h1:¬2*size L<size L:=by omega
  simp only[φ,h1,lt_irrefl,ite_false,ite_true]
 have z7:φ (2*size L+1)=z':=by
  have h1:¬2*size L+1<size L:=by omega
  have h2:¬2*size L+1<2*size L:=by omega
  have h3:¬2*size L+1=2*size L:=by omega
  simp only[φ,h1,h2,h3,ite_false]
 refine h ⟨φ,fun e he=> ?_,fun p hp=> ?_⟩
 ·simp only[cC,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]at he
  rcases he with(he | he) | rfl | rfl | rfl
  ·exact dN hQ hf sD p1 e he
  ·exact dN sg hg uS p2 e he
  ·change G.Adj (φ 0) (φ (2*size L))
   rw[q0,qz]
   exact yi.symm
  ·change G.Adj (φ (size L)) (φ (2*size L+1))
   rw[qm,z7]
   exact BQ.symm
  ·change G.Adj (φ (2*size L)) (φ (2*size L+1))
   rwa[qz,z7]
 ·rcases List.mem_append.mp hp with hp | hp
  ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
   have zk:a=0:=by omega
   subst zk
   change φ (2*size L+0)≠φ (0+b)
   rw[Nat.add_zero,qz,p1 b hb]
   exact fun h=>tG (h▸sD b hb)
  ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
   have zk:a=0:=by omega
   subst zk
   change φ (2*size L+1+0)≠φ (size L+b)
   rw[Nat.add_zero,z7,p2 b hb]
   exact fun h=>xx (h▸uS b hb)
lemma jk(h:¬∃φ,cD (bx (size L)) G φ)
  (v z:V)(hz:z∈dR G (size L))(z':V)(o4:z'∈dR G (size L))
  (h1:G.Adj v z)(h2:G.Adj v z'):z=z':=by
 by_contra dj
 have hm:=c2 L
 obtain⟨Q,hQ,tG,x,hx,yi⟩:=hz
 obtain⟨Q',sg,xx,x',Ed,BQ⟩:=o4
 obtain⟨f,hf,sD,zj⟩:=d7 hQ (a:=0) (by omega) hx
 obtain⟨g,hg,uS,BO⟩:=d7 sg (a:=0) (by omega) Ed
 let φ:ℕ→V:=fun n=>if n<size L then f n
  else if n<2*size L then g (n-size L)
  else if n=2*size L then z else if n=2*size L+1 then z' else v
 have p1:∀a<size L,φ (0+a)=f a:=fun a ha=>by
  rw[Nat.zero_add]
  exact if_pos ha
 have p2:∀b<size L,φ (size L+b)=g b:=by
  intro b hb
  have h1:¬size L+b<size L:=by omega
  have h2:size L+b<2*size L:=by omega
  simp only[φ,h1,h2,ite_false,ite_true,Nat.add_sub_cancel_left]
 have q0:φ 0=x:=by
  have:=p1 0 (by omega)
  rw[Nat.zero_add]at this
  rw[this,zj]
 have qm:φ (size L)=x':=by
  have:=p2 0 (by omega)
  rw[Nat.add_zero]at this
  rw[this,BO]
 have qz:φ (2*size L)=z:=by
  have h1:¬2*size L<size L:=by omega
  simp only[φ,h1,lt_irrefl,ite_false,ite_true]
 have z7:φ (2*size L+1)=z':=by
  have h1:¬2*size L+1<size L:=by omega
  have h2:¬2*size L+1<2*size L:=by omega
  have h3:¬2*size L+1=2*size L:=by omega
  simp only[φ,h1,h2,h3,ite_false,ite_true]
 have qv:φ (2*size L+2)=v:=by
  have h1:¬2*size L+2<size L:=by omega
  have h2:¬2*size L+2<2*size L:=by omega
  have h3:¬2*size L+2=2*size L:=by omega
  have h4:¬2*size L+2=2*size L+1:=by omega
  simp only[φ,h1,h2,h3,h4,ite_false]
 refine h ⟨φ,fun e he=> ?_,fun p hp=> ?_⟩
 ·simp only[bx,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]at he
  rcases he with(he | he) | rfl | rfl | rfl | rfl
  ·exact dN hQ hf sD p1 e he
  ·exact dN sg hg uS p2 e he
  ·change G.Adj (φ 0) (φ (2*size L))
   rw[q0,qz]
   exact yi.symm
  ·change G.Adj (φ (size L)) (φ (2*size L+1))
   rw[qm,z7]
   exact BQ.symm
  ·change G.Adj (φ (2*size L)) (φ (2*size L+2))
   rw[qz,qv]
   exact h1.symm
  ·change G.Adj (φ (2*size L+1)) (φ (2*size L+2))
   rw[z7,qv]
   exact h2.symm
 ·rcases List.mem_cons.mp hp with rfl | hp
  ·change φ (2*size L)≠φ (2*size L+1)
   rwa[qz,z7]
  rcases List.mem_append.mp hp with hp | hp
  ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
   have zk:a=0:=by omega
   subst zk
   change φ (2*size L+0)≠φ (0+b)
   rw[Nat.add_zero,qz,p1 b hb]
   exact fun h=>tG (h▸sD b hb)
  ·obtain⟨a,ha,b,hb,rfl⟩:=bh.mp hp
   have zk:a=0:=by omega
   subst zk
   change φ (2*size L+1+0)≠φ (size L+b)
   rw[Nat.add_zero,z7,p2 b hb]
   exact fun h=>xx (h▸uS b hb)
lemma lP
  (hd:∀Q Q',G.IsNClique (size L) Q→G.IsNClique (size L) Q'→Q≠Q'→Disjoint Q Q'):
  ¬∃φ,cD (r4 (size L)) G φ:=by
 classical
 rintro⟨φ,hE,hN⟩
 have hm:=c2 L
 have h1:=cj (G:=G) (φ:=φ) (s:=0) (m:=size L)
  fun e he=>hE e (List.mem_append_left _ he)
 have h2:=cj (G:=G) (φ:=φ) (s:=size L-1) (m:=size L)
  fun e he=>hE e (List.mem_append_right _ he)
 refine Finset.not_disjoint_iff.mpr ⟨φ (size L-1), ?_, ?_⟩ (hd _ _ h1 h2 fun bY=> ?_)
 ·exact Finset.mem_image.mpr
   ⟨size L-1,Finset.mem_range.mpr (by omega),by rw[Nat.zero_add]⟩
 ·exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
 ·have h0:φ 0∈(Finset.range (size L)).image fun a=>φ (0+a):=
   Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
  rw[bY]at h0
  obtain⟨b,hb,si⟩:=Finset.mem_image.mp h0
  rw[Finset.mem_range]at hb
  exact hN (0,size L-1+b) (bh.mpr ⟨0,by omega,b,hb,rfl⟩) si.symm
lemma lQ
  (hd:∀Q Q',G.IsNClique (size L) Q→G.IsNClique (size L) Q'→Q≠Q'→
    ∀x∈Q,∀y∈Q',¬G.Adj x y):
  ¬∃φ,cD (fu (size L)) G φ:=by
 classical
 rintro⟨φ,hE,hN⟩
 have hm:=c2 L
 have h1:=cj (G:=G) (φ:=φ) (s:=0) (m:=size L)
  fun e he=>hE e (by simp[fu,he])
 have h2:=cj (G:=G) (φ:=φ) (s:=size L) (m:=size L)
  fun e he=>hE e (by simp[fu,he])
 have h0:φ 0∈(Finset.range (size L)).image fun a=>φ (0+a):=
  Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩
 refine hd _ _ h1 h2 (fun bY=> ?_) (φ 0) h0 (φ (size L))
  (Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩)
  (hE (0,size L) (by simp[fu]))
 rw[bY]at h0
 obtain⟨b,hb,si⟩:=Finset.mem_image.mp h0
 rw[Finset.mem_range]at hb
 refine hN (0,size L+b) (bh.mpr ⟨0,by omega,b,hb, ?_⟩) si.symm
 rw[Nat.zero_add]
lemma k6
  (hu:∀Q,G.IsNClique (size L) Q→∀x∈Q,∀y y',y∉Q→y'∉Q→
    G.Adj x y→G.Adj x y'→y=y'):
  ¬∃φ,cD (n7 (size L)) G φ:=by
 classical
 rintro⟨φ,hE,hN⟩
 have hm:=c2 L
 have h1:=cj (G:=G) (φ:=φ) (s:=0) (m:=size L)
  fun e he=>hE e (List.mem_append_left _ he)
 have gT:∀a<2,φ (size L+a)∉(Finset.range (size L)).image fun a=>φ (0+a):=by
  intro a ha h
  obtain⟨b,hb,si⟩:=Finset.mem_image.mp h
  rw[Finset.mem_range]at hb
  exact hN (size L+a,0+b) (List.mem_cons_of_mem _
   (bh.mpr ⟨a,ha,b,hb,rfl⟩)) si.symm
 refine hN (size L,size L+1) List.mem_cons_self ?_
 refine hu _ h1 (φ 0) (Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩) _ _
  (gT 0 (by omega)) (gT 1 (by omega)) (hE (0,size L) (by simp[n7]))
  (hE (0,size L+1) (by simp[n7]))
lemma mh
  (hf:∀Q,G.IsNClique (size L) Q→∀T⊆Q,(∀x∈T,∃y∉Q,G.Adj x y)→
    T.card≤cK L):
  ¬∃φ,cD (lH (size L)) G φ:=by
 classical
 rintro⟨φ,hE,hN⟩
 have kM:size L=cK L+2:=rfl
 have GU:∀e∈aL 0 (size L),G.Adj (φ e.1) (φ e.2):=
  fun e he=>hE e (List.mem_append_left _ he)
 have h1:=cj GU
 let T:=(Finset.range (size L-1)).image fun a=>φ (0+a)
 have hT:T.card=size L-1:=by
  rw[Finset.card_image_of_injOn,Finset.card_range]
  rw[Finset.coe_range]
  exact(jj GU).mono (Set.Iio_subset_Iio (by omega))
 have:=hf _ h1 T (Finset.image_subset_image (Finset.range_mono (by omega))) (by
  intro x hx
  obtain⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  rw[Finset.mem_range]at hi
  refine⟨φ (size L+i),fun h=> ?_, ?_⟩
  ·obtain⟨b,hb,si⟩:=Finset.mem_image.mp h
   rw[Finset.mem_range]at hb
   exact hN (size L+i,0+b) (bh.mpr ⟨i,hi,b,hb,rfl⟩) si.symm
  ·rw[Nat.zero_add]
   exact hE (i,size L+i) (List.mem_append_right _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))
 omega
lemma k7
  (hi:∀z∈dR G (size L),∀z'∈dR G (size L),¬G.Adj z z'):
  ¬∃φ,cD (cC (size L)) G φ:=by
 classical
 rintro⟨φ,hE,hN⟩
 have hm:=c2 L
 have h1:=cj (G:=G) (φ:=φ) (s:=0) (m:=size L)
  fun e he=>hE e (by simp[cC,he])
 have h2:=cj (G:=G) (φ:=φ) (s:=size L) (m:=size L)
  fun e he=>hE e (by simp[cC,he])
 have hz:φ (2*size L)∈dR G (size L):=by
  refine⟨_,h1,fun h=> ?_,φ 0,
   Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩,
   (hE (0,2*size L) (by simp[cC])).symm⟩
  obtain⟨b,hb,si⟩:=Finset.mem_image.mp h
  rw[Finset.mem_range]at hb
  exact hN (2*size L+0,0+b) (List.mem_append_left _
   (bh.mpr ⟨0,by omega,b,hb,rfl⟩)) si.symm
 have o4:φ (2*size L+1)∈dR G (size L):=by
  refine⟨_,h2,fun h=> ?_,φ (size L),
   Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩,
   (hE (size L,2*size L+1) (by simp[cC])).symm⟩
  obtain⟨b,hb,si⟩:=Finset.mem_image.mp h
  rw[Finset.mem_range]at hb
  exact hN (2*size L+1+0,size L+b) (List.mem_append_right _
   (bh.mpr ⟨0,by omega,b,hb,rfl⟩)) si.symm
 exact hi _ hz _ o4 (hE (2*size L,2*size L+1) (by simp[cC]))
lemma jl
  (hu:∀v,∀z∈dR G (size L),∀z'∈dR G (size L),G.Adj v z→
    G.Adj v z'→z=z'):
  ¬∃φ,cD (bx (size L)) G φ:=by
 classical
 rintro⟨φ,hE,hN⟩
 have hm:=c2 L
 have h1:=cj (G:=G) (φ:=φ) (s:=0) (m:=size L)
  fun e he=>hE e (by simp[bx,he])
 have h2:=cj (G:=G) (φ:=φ) (s:=size L) (m:=size L)
  fun e he=>hE e (by simp[bx,he])
 have hz:φ (2*size L)∈dR G (size L):=by
  refine⟨_,h1,fun h=> ?_,φ 0,
   Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩,
   (hE (0,2*size L) (by simp[bx])).symm⟩
  obtain⟨b,hb,si⟩:=Finset.mem_image.mp h
  rw[Finset.mem_range]at hb
  exact hN (2*size L+0,0+b) (List.mem_cons_of_mem _ (List.mem_append_left _
   (bh.mpr ⟨0,by omega,b,hb,rfl⟩))) si.symm
 have o4:φ (2*size L+1)∈dR G (size L):=by
  refine⟨_,h2,fun h=> ?_,φ (size L),
   Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩,
   (hE (size L,2*size L+1) (by simp[bx])).symm⟩
  obtain⟨b,hb,si⟩:=Finset.mem_image.mp h
  rw[Finset.mem_range]at hb
  exact hN (2*size L+1+0,size L+b) (List.mem_cons_of_mem _ (List.mem_append_right _
   (bh.mpr ⟨0,by omega,b,hb,rfl⟩))) si.symm
 refine hN (2*size L,2*size L+1) List.mem_cons_self ?_
 exact hu (φ (2*size L+2)) _ hz _ o4
  (hE (2*size L,2*size L+2) (by simp[bx])).symm
  (hE (2*size L+1,2*size L+2) (by simp[bx])).symm
end Ec
end ds.ee
end
section
namespace ds.ee
variable{X V W:Type*}
def mW(m:ℕ)(G:SimpleGraph V)(col:V→Option X):Prop:=
 G.CliqueFree m∧∀x Q,G.IsNClique (m-1) Q→∃v∈Q,col v≠some x
lemma jO{m:ℕ}{G:SimpleGraph V}{H:SimpleGraph W}(f:G↪g H)
  {Q:Finset V}(hQ:G.IsNClique m Q):H.IsNClique m (Q.map f.toEmbedding):=by
 refine⟨?_,by rw[Finset.card_map,hQ.card_eq]⟩
 intro a ha b hb fL
 obtain⟨a',zi,rfl⟩:=Finset.mem_map.mp ha
 obtain⟨b',si,rfl⟩:=Finset.mem_map.mp hb
 exact f.map_adj_iff.mpr (hQ.isClique zi si fun h=>fL (h▸rfl))
lemma mW.kx{m:ℕ}{G:SimpleGraph V}{H:SimpleGraph W}{col:V→Option X}
  {Ee:W→Option X}(f:G↪g H)(xD:∀v,Ee (f v)=col v)
  (h:mW m H Ee):mW m G col:=by
 refine⟨fun Q hQ=>h.1 _ (jO f hQ),fun x Q hQ=> ?_⟩
 obtain⟨w,hw,sJ⟩:=h.2 x _ (jO f hQ)
 obtain⟨v,hv,rfl⟩:=Finset.mem_map.mp hw
 exact⟨v,hv,fun hc=>sJ ((xD v).trans hc)⟩
abbrev oG (X:Type):ℕ→Type
 | 1=>Option X
 | 2=>Prop
 | _=>PUnit
section xE
variable{X:Type}
def encode(G:SimpleGraph V)(col:V→Option X):fU (oG X) V
 | 0,_=>PUnit.unit
 | 1,z=>col (z 0)
 | 2,z=>G.Adj (z 0) (z 1)
 | _+3,_=>PUnit.unit
def single(v:V):Fin 1↪V:=⟨fun _=>v,fun _ _ _=>Subsingleton.elim _ _⟩
def pair{u v:V}(h:u≠v):Fin 2↪V:=
 ⟨![u,v],by
   intro a b fL
   fin_cases a<;>fin_cases b<;>simp_all[eq_comm]⟩
def l2(S:fU (oG X) V):SimpleGraph V:=
 SimpleGraph.fromRel fun u v=>∃h:u≠v,S 2 (pair h)
def qk(S:fU (oG X) V)(v:V):Option X:=S 1 (single v)
lemma i4(G:SimpleGraph V)(col:V→Option X)(f:W↪V):
  (encode G col).comap f=encode (G.comap f) (fun w=>col (f w)):=by
 funext k z
 match k,z with
 | 0,_=>rfl
 | 1,_=>rfl
 | 2,_=>rfl
 | _+3,_=>rfl
lemma eH{S:fU (oG X) W}{G:SimpleGraph V}{col:V→Option X}
  (f:V↪W)(h:S.comap f=encode G col):
  (∀u v,(l2 S).Adj (f u) (f v)↔G.Adj u v)∧∀v,qk S (f v)=col v:=by
 have h2:∀u v (yc:f u≠f v),S 2 (pair yc)=G.Adj u v:=by
  intro u v yc
  have BR:u≠v:=fun e=>yc (e▸rfl)
  have h':=congrFun (congrFun h 2) (pair BR)
  have e:(pair BR).trans f=pair yc:=by
   ext i
   fin_cases i<;>rfl
  change S 2 ((pair BR).trans f)=G.Adj u v at h'
  rwa[e]at h'
 refine⟨fun u v=> ?_,fun v=> ?_⟩
 ·simp only[l2,SimpleGraph.fromRel_adj]
  constructor
  ·rintro⟨_,⟨yc,hs⟩ | ⟨Ir,hs⟩⟩
   ·rwa[h2 u v yc]at hs
   ·rw[h2 v u Ir]at hs
    exact hs.symm
  ·intro bU
   have dj:f u≠f v:=fun e=>bU.ne (f.injective e)
   exact⟨dj,Or.inl ⟨dj,by rwa[h2 u v dj]⟩⟩
 ·exact congrFun (congrFun h 1) (single v)
lemma zl{m gh ix k:ℕ}{tI:SimpleGraph (Fin k)}
  {g7:Fin k→Option X}{nF:SimpleGraph (Fin gh)}{c₁:Fin gh→Option X}
  {nG:SimpleGraph (Fin ix)}{c₂:Fin ix→Option X}(jr:Fin k↪Fin gh)
  (gf:Fin k↪Fin ix)(a₁:nF.comap jr=tI)(a₂:nG.comap gf=tI)
  (fe:∀a,c₁ (jr a)=g7 a)(fA:∀a,c₂ (gf a)=g7 a)(aE:mW m nF c₁)
  (a2:mW m nG c₂):
  ∃(n:ℕ) (G:SimpleGraph (Fin n)) (c:Fin n→Option X) (kT:Fin gh↪Fin n)
   (jQ:Fin ix↪Fin n),mW m G c∧G.comap kT=nF∧(∀x,c (kT x)=c₁ x)∧
      G.comap jQ=nG∧(∀y,c (jQ y)=c₂ y)∧jr.trans kT=gf.trans jQ:=by
 classical
 let R:={y:Fin ix//y∉Set.range gf}
 let T:=Fin gh⊕R
 let c3:Fin ix→T:=fun y=>
  if h:y∈Set.range gf then Sum.inl (jr h.choose)else Sum.inr ⟨y,h⟩
 have ql:∀a,c3 (gf a)=Sum.inl (jr a):=by
  intro a
  have h:gf a∈Set.range gf:=⟨a,rfl⟩
  have e:h.choose=a:=gf.injective h.choose_spec
  simp only[c3,dif_pos h,e]
 have qn:∀y (h:y∉Set.range gf),c3 y=Sum.inr ⟨y,h⟩:=fun y h=>dif_neg h
 have zm:Function.Injective c3:=by
  intro y y' h
  by_cases hy:y∈Set.range gf
  ·obtain⟨a,rfl⟩:=hy
   by_cases sW:y'∈Set.range gf
   ·obtain⟨a',rfl⟩:=sW
    rw[ql,ql]at h
    rw[jr.injective (Sum.inl_injective h)]
   ·rw[ql,qn _ sW]at h
    exact absurd h Sum.inl_ne_inr
  ·by_cases sW:y'∈Set.range gf
   ·obtain⟨a',rfl⟩:=sW
    rw[ql,qn _ hy]at h
    exact absurd h Sum.inr_ne_inl
   ·rw[qn _ hy,qn _ sW]at h
    exact congrArg Subtype.val (Sum.inr_injective h)
 let br:Fin gh↪T:=⟨Sum.inl,Sum.inl_injective⟩
 let cn:Fin ix↪T:=⟨c3,zm⟩
 let H:SimpleGraph T:=nF.map br⊔nG.map cn
 let c:T→Option X:=Sum.elim c₁ fun y=>c₂ y.val
 have lb:∀x,c (br x)=c₁ x:=fun _=>rfl
 have os:∀y,c (cn y)=c₂ y:=by
  intro y
  change c (c3 y)=c₂ y
  by_cases hy:y∈Set.range gf
  ·obtain⟨a,rfl⟩:=hy
   rw[ql,fA]
   exact fe a
  ·rw[qn _ hy]
   rfl
 have o5:∀x y,br x=cn y→∃a,x=jr a∧y=gf a:=by
  intro x y h
  by_cases hy:y∈Set.range gf
  ·obtain⟨a,rfl⟩:=hy
   exact⟨a,Sum.inl_injective (h.trans (ql a)),rfl⟩
  ·exact absurd (h.trans (qn _ hy)) Sum.inl_ne_inr
 have xF:∀a a',nF.Adj (jr a) (jr a')↔nG.Adj (gf a) (gf a'):=by
  intro a a'
  have mX:nF.Adj (jr a) (jr a')↔tI.Adj a a':=by rw[←a₁];rfl
  have k8:nG.Adj (gf a) (gf a')↔tI.Adj a a':=by rw[←a₂];rfl
  rw[mX,k8]
 have rF:∀x x',(nF.map br).Adj (br x) (br x')↔nF.Adj x x':=fun _ _=>
  SimpleGraph.map_adj_apply
 have ma:∀y y',(nG.map cn).Adj (cn y) (cn y')↔nG.Adj y y':=fun _ _=>
  SimpleGraph.map_adj_apply
 have dI:∀x x',H.Adj (br x) (br x')↔nF.Adj x x':=by
  intro x x'
  refine⟨fun h=> ?_,fun h=>Or.inl ((rF _ _).mpr h)⟩
  rcases h with h | h
  ·exact(rF _ _).mp h
  ·obtain⟨_,y,y',hy,e,e'⟩:=h
   obtain⟨a,rfl,rfl⟩:=o5 _ _ e.symm
   obtain⟨a',rfl,rfl⟩:=o5 _ _ e'.symm
   exact(xF a a').mpr hy
 have ey:∀y y',H.Adj (cn y) (cn y')↔nG.Adj y y':=by
  intro y y'
  refine⟨fun h=> ?_,fun h=>Or.inr ((ma _ _).mpr h)⟩
  rcases h with h | h
  ·obtain⟨_,x,x',hx,e,e'⟩:=h
   obtain⟨a,rfl,rfl⟩:=o5 _ _ e
   obtain⟨a',rfl,rfl⟩:=o5 _ _ e'
   exact(xF a a').mp hx
  ·exact(ma _ _).mp h
 have BS:∀t:T,t∈Set.range br∨t∈Set.range cn:=by
  rintro(x | y)
  ·exact Or.inl ⟨x,rfl⟩
  ·exact Or.inr ⟨y.val,qn _ y.2⟩
 have z8:∀Q:Finset T,H.IsClique Q→
   (∀t∈Q,t∈Set.range br)∨∀t∈Q,t∈Set.range cn:=by
  intro Q hQ
  by_contra h
  rw[not_or]at h
  obtain⟨h1,h2⟩:=h
  push Not at h1 h2
  obtain⟨u,hu,GV⟩:=h1
  obtain⟨v,hv,rQ⟩:=h2
  have yc:u≠v:=by
   intro e
   subst e
   exact(BS u).elim GV rQ
  rcases hQ hu hv yc with h | h
  ·obtain⟨_,x,x',_,e,_⟩:=h
   exact GV ⟨x,e⟩
  ·obtain⟨_,y,y',_,_,e'⟩:=h
   exact rQ ⟨y',e'⟩
 have qo:∀{n:ℕ} (G:SimpleGraph (Fin n)) (i:Fin n↪T),
   (∀x x',H.Adj (i x) (i x')↔G.Adj x x')→∀(s:ℕ) (Q:Finset T),H.IsNClique s Q→
     (∀t∈Q,t∈Set.range i)→G.IsNClique s (Q.preimage i i.injective.injOn):=by
  intro n G i hi s Q hQ ky
  refine⟨fun a ha b hb fL=> ?_, ?_⟩
  ·rw[Finset.coe_preimage]at ha hb
   exact(hi a b).mp (hQ.isClique ha hb fun e=>fL (i.injective e))
  ·rw[Finset.card_preimage,Finset.filter_true_of_mem ky,hQ.card_eq]
 have uT:mW m H c:=by
  refine⟨fun Q hQ=> ?_,fun x Q hQ=> ?_⟩
  ·rcases z8 Q hQ.isClique with h | h
   ·exact aE.1 _ (qo nF br dI _ Q hQ h)
   ·exact a2.1 _ (qo nG cn ey _ Q hQ h)
  ·rcases z8 Q hQ.isClique with h | h
   ·obtain⟨v,hv,GW⟩:=aE.2 x _ (qo nF br dI _ Q hQ h)
    rw[Finset.mem_preimage]at hv
    exact⟨br v,hv,by rwa[lb]⟩
   ·obtain⟨v,hv,GW⟩:=a2.2 x _ (qo nG cn ey _ Q hQ h)
    rw[Finset.mem_preimage]at hv
    exact⟨cn v,hv,by rwa[os]⟩
 let e:T≃Fin (Fintype.card T):=Fintype.equivFin T
 let E:H≃g H.map e.toEmbedding:=SimpleGraph.Iso.map e H
 have hE:∀s t,(H.map e.toEmbedding).Adj (e s) (e t)↔H.Adj s t:=fun s t=>
  E.map_adj_iff
 refine⟨Fintype.card T,H.map e.toEmbedding,fun t=>c (e.symm t),br.trans e.toEmbedding,
  cn.trans e.toEmbedding, ?_, ?_, ?_, ?_, ?_, ?_⟩
 ·refine mW.kx E.symm.toEmbedding (fun v=> ?_) uT
  rfl
 ·ext x x'
  exact(hE _ _).trans (dI x x')
 ·intro x
  change c (e.symm (e (br x)))=c₁ x
  rw[e.symm_apply_apply,lb]
 ·ext y y'
  exact(hE _ _).trans (ey y y')
 ·intro y
  change c (e.symm (e (cn y)))=c₂ y
  rw[e.symm_apply_apply,os]
 ·ext a:1
  change e (br (jr a))=e (cn (gf a))
  exact congrArg e (ql a).symm
lemma oX[Countable X]{m:ℕ}(hm:2≤ m):
  ∃(W:Type) (_:Countable W) (H:SimpleGraph W) (c:W→Option X),mW m H c∧
   ∀ (V : Type) [Countable V] (G : SimpleGraph V) (col : V → Option X), mW m G col →
      ∃e:G↪g H,∀v,c (e v)=col v:=by
 classical
 let 𝒜:Set (Σ n:ℕ,fU (oG X) (Fin n)):=
  {A | ∃(G:SimpleGraph (Fin A.1)) (col:Fin A.1→Option X),
   mW m G col∧A.2=encode G col}
 have c9:∀(n:ℕ) (G:SimpleGraph (Fin n)) (col:Fin n→Option X),mW m G col→
   (⟨n,encode G col⟩:Σ n:ℕ,fU (oG X) (Fin n))∈𝒜:=
  fun n G col h=>⟨G,col,h,rfl⟩
 have Ai:𝒜.Countable:=by
  refine Set.Countable.mono ?_ (Set.countable_range
   fun p:Σ n:ℕ,SimpleGraph (Fin n)×(Fin n→Option X)=>
    (⟨p.1,encode p.2.1 p.2.2⟩:Σ n:ℕ,fU (oG X) (Fin n)))
  rintro⟨n,S⟩ ⟨G,col,_,hS⟩
  exact⟨⟨n,G,col⟩,congrArg (Sigma.mk n) hS.symm⟩
 have vB:∀B∈𝒜,∀(n:ℕ) (f:Fin n↪Fin B.1),
   (⟨n,B.2.comap f⟩:Σ n:ℕ,fU (oG X) (Fin n))∈𝒜:=by
  rintro⟨k,S⟩ ⟨G,col,ht,hS⟩ n f
  change S=encode G col at hS
  rw[hS,i4]
  exact c9 _ _ _ (ht.kx (SimpleGraph.Embedding.comap f G) fun _=>rfl)
 have BT:mW m (⊥:SimpleGraph (Fin 0)) (fun _=>(none:Option X)):=by
  have h:∀s,0<s→∀Q:Finset (Fin 0),¬(⊥:SimpleGraph (Fin 0)).IsNClique s Q:=by
   intro s hs Q hQ
   have:=hQ.card_eq
   rw[Finset.eq_empty_of_isEmpty Q,Finset.card_empty]at this
   omega
  exact⟨fun Q hQ=>h m (by omega) Q hQ,fun _ Q hQ=>absurd hQ (h _ (by omega) Q)⟩
 have vC:∀A∈𝒜,∀B∈𝒜,A.1=0→B.1=0→A=B:=by
  rintro⟨a,S⟩ _ ⟨b,S'⟩ _ (rfl:a=0) (rfl:b=0)
  refine congrArg (Sigma.mk 0) ?_
  funext k z
  match k,z with
  | 0,_=>exact Subsingleton.elim (α:=PUnit) _ _
  | 1,z=>exact Fin.elim0 (z 0)
  | 2,z=>exact Fin.elim0 (z 0)
  | _+3,_=>exact Subsingleton.elim (α:=PUnit) _ _
 have EV:∀A∈𝒜,∀rp∈𝒜,∀rt∈𝒜,
   ∀(jr:Fin A.1↪Fin rp.1) (gf:Fin A.1↪Fin rt.1),
    rp.2.comap jr=A.2→ rt.2.comap gf=A.2→
       ∃D∈𝒜,∃(kT:Fin rp.1↪Fin D.1) (jQ:Fin rt.1↪Fin D.1),
        D.2.comap kT=rp.2∧D.2.comap jQ=rt.2∧jr.trans kT=gf.trans jQ:=by
  rintro⟨k,mI⟩ ⟨tI,g7,_,jR⟩ ⟨gh,oL⟩ ⟨nF,c₁,aE,dt⟩ ⟨ix,oM⟩ ⟨nG,c₂,a2,c3⟩ jr gf
   mX k8
  change mI=encode tI g7 at jR
  change oL=encode nF c₁ at dt
  change oM=encode nG c₂ at c3
  change oL.comap jr=mI at mX
  change oM.comap gf=mI at k8
  have sA:∀{n:ℕ} (G:SimpleGraph (Fin n)) (col:Fin n→Option X)
    (f:Fin k↪Fin n),(encode G col).comap f=encode tI g7→
      G.comap f=tI∧∀a,col (f a)=g7 a:=by
   intro n G col f h
   have h1:=eH (S:=encode G col) f h
   have h2:=eH (S:=encode G col) (G:=G) (col:=col)
    (Function.Embedding.refl _) rfl
   refine⟨?_,fun a=>(h2.2 (f a)).symm.trans (h1.2 a)⟩
   ext a b
   exact(h2.1 (f a) (f b)).symm.trans (h1.1 a b)
  rw[dt,jR]at mX
  rw[c3,jR]at k8
  obtain⟨a₁,fe⟩:=sA nF c₁ jr mX
  obtain⟨a₂,fA⟩:=sA nG c₂ gf k8
  obtain⟨n,G,c,kT,jQ,ht,AI,iI,AJ,iV,hg⟩:=
   zl jr gf a₁ a₂ fe fA aE a2
  refine⟨⟨n,encode G c⟩,c9 _ _ _ ht,kT,jQ, ?_, ?_,hg⟩
  ·change(encode G c).comap kT=oL
   rw[dt,i4,AI,funext iI]
  ·change(encode G c).comap jQ=oM
   rw[c3,i4,AJ,funext iV]
 obtain⟨W,hW,U,Gc,lR⟩:=
  fU.nS 𝒜 Ai vB ⟨_,c9 _ _ _ BT,rfl⟩ vC EV
 refine⟨W,hW,l2 U,qk U, ?_,fun V _ G col ht=> ?_⟩
 ·have m0:∀Q:Finset W,∃(n:ℕ) (f:Fin n↪W) (G:SimpleGraph (Fin n))
    (col:Fin n→Option X),mW m G col∧(∀u v,(l2 U).Adj (f u) (f v)↔
      G.Adj u v)∧(∀v,qk U (f v)=col v)∧∀w∈Q,w∈Set.range f:=by
   intro Q
   let f:Fin Q.card↪W:=Q.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
   obtain⟨G,col,ht,h⟩:=Gc _ f
   have h':=eH f h
   refine⟨_,f,G,col,ht,h'.1,h'.2,fun w hw=>⟨Q.equivFin ⟨w,hw⟩, ?_⟩⟩
   change(Q.equivFin.symm (Q.equivFin ⟨w,hw⟩)).val=w
   rw[Equiv.symm_apply_apply]
  have qo:∀{n:ℕ} (G:SimpleGraph (Fin n)) (f:Fin n↪W),
    (∀u v,(l2 U).Adj (f u) (f v)↔G.Adj u v)→∀(s:ℕ) (Q:Finset W),
      (l2 U).IsNClique s Q→(∀t∈Q,t∈Set.range f)→
        G.IsNClique s (Q.preimage f f.injective.injOn):=by
   intro n G f hf s Q hQ ky
   refine⟨fun a ha b hb fL=> ?_, ?_⟩
   ·rw[Finset.coe_preimage]at ha hb
    exact(hf a b).mp (hQ.isClique ha hb fun e=>fL (f.injective e))
   ·rw[Finset.card_preimage,Finset.filter_true_of_mem ky,hQ.card_eq]
  refine⟨fun Q hQ=> ?_,fun x Q hQ=> ?_⟩
  ·obtain⟨n,f,G,col,ht,bU,_,hr⟩:=m0 Q
   exact ht.1 _ (qo G f bU _ Q hQ hr)
  ·obtain⟨n,f,G,col,ht,bU,xD,hr⟩:=m0 Q
   obtain⟨v,hv,GW⟩:=ht.2 x _ (qo G f bU _ Q hQ hr)
   rw[Finset.mem_preimage]at hv
   exact⟨f v,hv,by rwa[xD]⟩
 ·obtain⟨e,he⟩:=lR V (encode G col) fun n f=>by
   rw[i4]
   exact c9 _ _ _ (ht.kx (SimpleGraph.Embedding.comap f G) fun _=>rfl)
  have h:=eH e he
  exact⟨⟨e,fun{u v}=>h.1 u v⟩,h.2⟩
end xE
end ds.ee
end
section
namespace ds.ee
open aw
lemma nH{L:List ℕ}{U V W:Type*}{A:a8 L U}{B:a8 L V}
  {C:a8 L W}(h:A.lG B)(h':B.lG C):A.lG C:=by
 obtain⟨f,hf,It⟩:=h
 obtain⟨g,hg,Iu⟩:=h'
 exact⟨g∘f,hg.comp hf,fun j z hz=>Iu j _ (It j z hz)⟩
lemma nI{δ γ:Type*}(k:δ→Option γ)(c:γ):
  Nonempty ({s:{d:δ//(k d).isSome}//(k s.val).get s.2=c}≃{d//k d=some c}):=by
 have h1:∀d,k d=some c→(k d).isSome:=fun d h=>by
  rw[h]
  rfl
 refine⟨⟨fun s=>⟨s.val.val, ?_⟩,
  fun d=>⟨⟨d.val,h1 _ d.2⟩,Option.some.inj ((Option.some_get _).trans d.2)⟩,
  fun _=>rfl,fun _=>rfl⟩⟩
 exact(Option.some_get s.val.2).symm.trans (congrArg some s.2)
lemma ml{α β γ:Type*}[Finite α][Finite β](f:α→Option γ)
  (g:β→Option γ)(h:Nat.card α=Nat.card β)
  (hc:∀c,Nat.card {a//f a=some c}=Nat.card {b//g b=some c}):
  ∃e:α≃β,∀a,g (e a)=f a:=by
 classical
 let S:={a:α//(f a).isSome}
 let T:={b:β//(g b).isSome}
 let p:S→γ:=fun s=>(f s.val).get s.2
 let q:T→γ:=fun t=>(g t.val).get t.2
 have BU:∀c,Nonempty ({s//p s=c}≃{t//q t=c}):=by
  intro c
  obtain⟨e1⟩:=nI f c
  obtain⟨e2⟩:=nI g c
  obtain⟨e3⟩:Nonempty ({a//f a=some c}≃{b//g b=some c}):=
   ⟨(Finite.equivFinOfCardEq (hc c)).trans (Finite.equivFin _).symm⟩
  exact⟨e1.trans (e3.trans e2.symm)⟩
 let e0:S≃T:=Equiv.ofFiberEquiv fun c=>Classical.choice (BU c)
 have EJ:∀s,q (e0 s)=p s:=fun s=>Equiv.ofFiberEquiv_map _ s
 obtain⟨e,he⟩:=jD (f:=(Subtype.val:S→α))
  (g:=fun s=>(e0 s).val) Subtype.val_injective
  (Subtype.val_injective.comp e0.injective) h
 have Ef:∀s:S,g (e s.val)=f s.val:=by
  intro s
  rw[he]
  have h1:g (e0 s).val=some (q (e0 s)):=(Option.some_get _).symm
  have h2:f s.val=some (p s):=(Option.some_get _).symm
  rw[h1,h2,EJ]
 refine⟨e,fun a=> ?_⟩
 cases ha:f a with
 | some c=>rw[Ef ⟨a,by simp[ha]⟩,ha]
 | none=>
  cases hb:g (e a)with
  | none=>rfl
  | some c=>
   obtain⟨s,hs⟩:=e0.surjective ⟨e a,by simp[hb]⟩
   have h1:e s.val=e a:=by rw[he,hs]
   have h2:=s.2
   rw[e.injective h1,ha]at h2
   exact absurd h2 (by simp)
lemma oe{X:Type*}(d:X→₀ ℕ){m:ℕ}(h:∑z∈d.support,d z≤ m):
  ∃qD:Fin m→Option X,∀z,Nat.card {a//qD a=some z}=d z:=by
 classical
 have lL:Fintype.card (Σ z:d.support,Fin (d z.val))≤Fintype.card (Fin m):=by
  rw[Fintype.card_sigma,Fintype.card_fin]
  simp only[Fintype.card_fin]
  rwa[Finset.sum_coe_sort d.support fun z=>d z]
 obtain⟨ι⟩:=Function.Embedding.nonempty_of_card_le lL
 let qD:Fin m→Option X:=fun a=>
  if h:a∈Set.range ι then some h.choose.1.val else none
 have su:∀s,qD (ι s)=some s.1.val:=by
  intro s
  have h:ι s∈Set.range ι:=⟨s,rfl⟩
  have e:h.choose=s:=ι.injective h.choose_spec
  simp only[qD,dif_pos h,e]
 have Eg:∀a z,qD a=some z→∃s,ι s=a∧s.1.val=z:=by
  intro a z ha
  by_cases hr:a∈Set.range ι
  ·obtain⟨s,rfl⟩:=hr
   rw[su]at ha
   exact⟨s,rfl,Option.some.inj ha⟩
  ·simp only[qD,dif_neg hr]at ha
   exact absurd ha (by simp)
 refine⟨qD,fun z=> ?_⟩
 by_cases hz:z∈d.support
 ·let k:Fin (d z)→{a//qD a=some z}:=fun t=>⟨ι ⟨⟨z,hz⟩,t⟩,su _⟩
  have hk:Function.Bijective k:=by
   refine⟨fun t t' h=> ?_,fun a=> ?_⟩
   ·have:=ι.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
   ·obtain⟨⟨⟨w,hw⟩,t⟩,hs,rfl⟩:=Eg a.val z a.2
    exact⟨t,Subtype.ext hs⟩
  rw[←Nat.card_eq_of_bijective k hk,Nat.card_fin]
 ·have:IsEmpty {a//qD a=some z}:=by
   refine⟨fun a=> ?_⟩
   obtain⟨s,_,hs⟩:=Eg a.val z a.2
   exact hz (hs▸s.1.2)
  rw[Nat.card_of_isEmpty,Finsupp.notMem_support_iff.mp hz]
section Eh
variable{L:List ℕ}{X:Type*}
noncomputable def hO(L:List ℕ)(j:Fin L.length)(z:Fin (L.get j)→X):X→₀ ℕ:=
 ∑k,Finsupp.single (z k) (wt L j k)
lemma eI{j:Fin L.length}{z:Fin (L.get j)→X}(hz:Function.Injective z)
  (k:Fin (L.get j)):hO L j z (z k)=wt L j k:=by
 classical
 rw[hO,Finsupp.finsetSum_apply,Finset.sum_eq_single k]
 ·exact Finsupp.single_eq_same
 ·intro b _ hb
  exact Finsupp.single_eq_of_ne fun h=>hb (hz h).symm
 ·exact fun h=>absurd (Finset.mem_univ k) h
lemma gP{j:Fin L.length}{z:Fin (L.get j)→X}{y:X}
  (hy:y∉Set.range z):hO L j z y=0:=by
 classical
 rw[hO,Finsupp.finsetSum_apply]
 exact Finset.sum_eq_zero fun k _=>Finsupp.single_eq_of_ne fun h=>hy ⟨k,h.symm⟩
lemma f1{j:Fin L.length}{z:Fin (L.get j)→X}{y:X}
  (hy:hO L j z y≠0):y∈Set.range z:=by
 by_contra h
 exact hy (gP h)
lemma gQ[DecidableEq X](hL:∀r∈L,2≤r){j:Fin L.length}
  {z:Fin (L.get j)→X}(hz:Function.Injective z):
  (hO L j z).support=Finset.univ.image z:=by
 ext y
 rw[Finsupp.mem_support_iff,Finset.mem_image]
 constructor
 ·intro h
  obtain⟨k,hk⟩:=f1 h
  exact⟨k,Finset.mem_univ k,hk⟩
 ·rintro⟨k,_,rfl⟩
  rw[eI hz]
  exact Nat.one_le_iff_ne_zero.mp (sa j.2 (hL _ (List.get_mem L j)) k.2)
lemma uq(hL:∀r∈L,2≤r){j:Fin L.length}{z:Fin (L.get j)→X}
  (hz:Function.Injective z):
  ∑y∈(hO L j z).support,hO L j z y=cK L:=by
 classical
 rw[gQ hL hz,Finset.sum_image fun a _ b _ h=>hz h]
 simp only[eI hz]
 exact uk j.2 (hL _ (List.get_mem L j))
lemma ur(hL:∀r∈L,2≤r){j j':Fin L.length}{z:Fin (L.get j)→X}
  {z':Fin (L.get j')→X}(hz:Function.Injective z)(o4:Function.Injective z')
  (h:hO L j z=hO L j' z'):
  ∃e:j=j',∀k,z k=z' (Fin.cast (congrArg L.get e) k):=by
 classical
 have ky:Set.range z=Set.range z':=by
  have h1:=gQ hL hz
  rw[h,gQ hL o4]at h1
  have h2:=congrArg (fun s:Finset X=>(s:Set X)) h1
  simpa using h2.symm
 let e:Fin (L.get j)≃Fin (L.get j'):=
  (Equiv.ofInjective z hz).trans
    ((Equiv.subtypeEquivRight fun x=>by rw[ky]).trans (Equiv.ofInjective z' o4).symm)
 have he:∀k,z' (e k)=z k:=by
  intro k
  simp only[e,Equiv.trans_apply]
  rw[Equiv.apply_ofInjective_symm o4]
  rfl
 have hw:∀k,wt L j' (e k)=wt L j k:=by
  intro k
  rw[←eI o4 (e k),←h,he k,eI hz]
 obtain⟨hj,hv⟩:=vr hL e hw
 subst hj
 refine⟨rfl,fun k=> ?_⟩
 rw[←he k]
 exact congrArg z' (Fin.ext (hv k))
end Eh
lemma Ei {L : List ℕ} (hL : ∀ r ∈ L, 2 ≤ r) {F : List aD} {X : Type}
  [Countable X](Z:a8 L X)(hZ:ko F Z):
  ∃(V:Type) (_:Countable V) (J:SimpleGraph V),nT L F J∧
   ∃E:X≃dR J (size L),(∀j z,E∘z∈(vs L J).rel j↔z∈Z.rel j)∧
      ∀(V':Type) [Countable V'] (G:SimpleGraph V'),nT L F G→
       ∀h:dR G (size L)→X,Function.Injective h→
          (∀j z,z∈(vs L G).rel j→h∘z∈Z.rel j)→
            ∃φ:G↪g J,∀y:dR G (size L),φ y.val=(E (h y)).val:=by
 classical
 have hm:=c2 L
 have kM:size L=cK L+2:=rfl
 have h9:=ob L
 obtain⟨W,hW,H,cw,uT,lR⟩:=oX (X:=X) (m:=size L) hm
 let o6:(X→₀ ℕ)→Prop:=fun d=>(∑z∈d.support,d z)≤cK L∧
  ∀(j:Fin L.length) (z:Fin (L.get j)→X),Function.Injective z→
   d=hO L j z→z∈Z.rel j
 let D:={d:X→₀ ℕ//o6 d}
 have Gd:∀d:D,∃qD:Fin (size L)→Option X,
   ∀z,Nat.card {a//qD a=some z}=d.val z:=
  fun d=>oe d.val (le_trans d.2.1 (by omega))
 choose qD su using Gd
 let xG:=X⊕(((D×ℕ)×Fin (size L))⊕W)
 let px:X→xG:=Sum.inl
 let pc:D×ℕ→Fin (size L)→xG:=fun c a=>Sum.inr (Sum.inl (c,a))
 let pw:W→xG:=fun w=>Sum.inr (Sum.inr w)
 let R:xG→xG→Prop:=fun u v=>
  match u,v with
  | Sum.inr (Sum.inl (c,_)),Sum.inr (Sum.inl (c',_))=>c=c'
  | Sum.inl z,Sum.inr (Sum.inl (c,a))=>qD c.1 a=some z
  | Sum.inr (Sum.inr w),Sum.inr (Sum.inr w')=>H.Adj w w'
  | Sum.inl z,Sum.inr (Sum.inr w)=>cw w=some z
  | _,_=>False
 let J:SimpleGraph xG:=SimpleGraph.fromRel R
 have EN:∀z z',¬J.Adj (px z) (px z'):=by
  intro z z' h
  rcases h.2 with h | h<;>exact h
 have xH:∀z c a,J.Adj (px z) (pc c a)↔qD c.1 a=some z:=by
  intro z c a
  constructor
  ·rintro⟨_,h | h⟩
   ·exact h
   ·exact False.elim h
  ·exact fun h=>⟨Sum.inl_ne_inr,Or.inl h⟩
 have EO:∀z w,J.Adj (px z) (pw w)↔cw w=some z:=by
  intro z w
  constructor
  ·rintro⟨_,h | h⟩
   ·exact h
   ·exact False.elim h
  ·exact fun h=>⟨Sum.inl_ne_inr,Or.inl h⟩
 have Ct:∀c a c' a',J.Adj (pc c a) (pc c' a')↔c=c'∧a≠a':=by
  intro c a c' a'
  constructor
  ·rintro⟨dj,h⟩
   have hc:c=c':=h.elim (fun h=>h) Eq.symm
   subst hc
   exact⟨rfl,fun e=>dj (e▸rfl)⟩
  ·rintro⟨rfl,h⟩
   refine⟨fun e=>h ?_,Or.inl rfl⟩
   exact congrArg Prod.snd (Sum.inl_injective (Sum.inr_injective e))
 have EP:∀c a w,¬J.Adj (pc c a) (pw w):=by
  intro c a w h
  rcases h.2 with h | h<;>exact h
 have GX:∀w w',J.Adj (pw w) (pw w')↔H.Adj w w':=by
  intro w w'
  constructor
  ·rintro⟨_,h | h⟩
   ·exact h
   ·exact H.symm.symm _ _ h
  ·exact fun h=>⟨fun e=>h.ne (Sum.inr_injective (Sum.inr_injective e)),Or.inl h⟩
 have og:∀v:xG,(∃z,v=px z)∨(∃c a,v=pc c a)∨∃w,v=pw w:=by
  rintro(z | ⟨c,a⟩ | w)
  ·exact Or.inl ⟨z,rfl⟩
  ·exact Or.inr (Or.inl ⟨c,a,rfl⟩)
  ·exact Or.inr (Or.inr ⟨w,rfl⟩)
 have sv:∀c a c' a',pc c a=pc c' a'→c=c'∧a=a':=by
  intro c a c' a' h
  exact Prod.mk.inj (Sum.inl_injective (Sum.inr_injective h))
 have BV:Function.Injective px:=fun _ _ h=>Sum.inl_injective h
 have qr:∀c a z,pc c a≠px z:=fun _ _ _=>Sum.inr_ne_inl
 let block:D×ℕ→Finset xG:=fun c=>Finset.univ.image (pc c)
 have da:∀c v,v∈block c↔∃a,pc c a=v:=by
  intro c v
  simp[block]
 have qs:∀c,(block c).card=size L:=by
  intro c
  rw[Finset.card_image_of_injective _ fun a b h=>(sv _ _ _ _ h).2,Finset.card_univ,
   Fintype.card_fin]
 have nJ:∀c,J.IsNClique (size L) (block c):=by
  intro c
  refine⟨fun u hu v hv yc=> ?_,qs c⟩
  obtain⟨a,rfl⟩:=(da c u).mp hu
  obtain⟨b,rfl⟩:=(da c v).mp hv
  exact(Ct _ _ _ _).mpr ⟨rfl,fun e=>yc (e▸rfl)⟩
 have notMem_block_px:∀c z,px z∉block c:=by
  intro c z h
  obtain⟨a,ha⟩:=(da _ _).mp h
  exact qr _ _ _ ha
 have gr:∀Q,J.IsNClique (size L) Q→∃c,Q=block c:=by
  intro Q hQ
  by_cases ou:∃c a,pc c a∈Q
  ·obtain⟨c,a0,h0⟩:=ou
   refine⟨c,Finset.eq_of_subset_of_card_le (fun x hx=> ?_)
    (by rw[qs,hQ.card_eq])⟩
   by_contra z1
   have Iv:pc c a0≠x:=fun e=>z1 (e▸(da _ _).mpr ⟨a0,rfl⟩)
   have xI:=hQ.isClique h0 hx Iv
   have E1:∃z,x=px z∧qD c.1 a0=some z:=by
    rcases og x with⟨z,rfl⟩ | ⟨c',a',rfl⟩ | ⟨w,rfl⟩
    ·exact⟨z,rfl,(xH _ _ _).mp xI.symm⟩
    ·obtain⟨rfl,_⟩:=(Ct _ _ _ _).mp xI
     exact absurd ((da _ _).mpr ⟨a',rfl⟩) z1
    ·exact absurd xI (EP _ _ _)
   obtain⟨z,rfl,hz⟩:=E1
   have pX:∀y∈Q.erase (px z),∃a,pc c a=y∧qD c.1 a=some z:=by
    intro y hy
    obtain⟨Cd,ER⟩:=Finset.mem_erase.mp hy
    have Iw:∃a,pc c a=y:=by
     by_cases ES:y=pc c a0
     ·exact⟨a0,ES.symm⟩
     have BW:=hQ.isClique h0 ER (Ne.symm ES)
     rcases og y with⟨z',rfl⟩ | ⟨c',a',rfl⟩ | ⟨w,rfl⟩
     ·have h1:=(xH _ _ _).mp BW.symm
      rw[hz]at h1
      exact absurd (congrArg px (Option.some.inj h1).symm) Cd
     ·obtain⟨rfl,_⟩:=(Ct _ _ _ _).mp BW
      exact⟨a',rfl⟩
     ·exact absurd BW (EP _ _ _)
    obtain⟨a,rfl⟩:=Iw
    exact⟨a,rfl,(xH _ _ _).mp (hQ.isClique hx ER (Ne.symm Cd))⟩
   have oq:(Q.erase (px z)).card≤Nat.card {a//qD c.1 a=some z}:=by
    rw[Nat.card_eq_fintype_card,Fintype.card_subtype]
    refine le_trans (Finset.card_le_card fun y hy=> ?_)
     (Finset.card_image_le (f:=pc c))
    obtain⟨a,rfl,ha⟩:=pX y hy
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩)
   rw[Finset.card_erase_of_mem hx,hQ.card_eq,su]at oq
   have Ix:z∈c.1.val.support:=Finsupp.mem_support_iff.mpr (by omega)
   have iU:c.1.val z≤∑y∈c.1.val.support,c.1.val y:=
    Finset.single_le_sum (fun _ _=>Nat.zero_le _) Ix
   have:=c.1.2.1
   omega
  ·exfalso
   have GY:∀(s:ℕ) (T:Finset xG),J.IsNClique s T→(∀v∈T,∃w,pw w=v)→
     ∃T':Finset W,H.IsNClique s T'∧∀w∈T',pw w∈T:=by
    intro s T hT lq
    have ET:Function.Injective pw:=fun _ _ h=>
     Sum.inr_injective (Sum.inr_injective h)
    refine⟨T.preimage pw ET.injOn,⟨fun a ha b hb fL=> ?_, ?_⟩,
     fun w hw=>Finset.mem_preimage.mp hw⟩
    ·rw[Finset.coe_preimage]at ha hb
     exact(GX a b).mp (hT.isClique ha hb fun e=>fL (ET e))
    ·rw[Finset.card_preimage,Finset.filter_true_of_mem,hT.card_eq]
     exact lq
   by_cases hx:∃z,px z∈Q
   ·obtain⟨z,hz⟩:=hx
    have pX:∀v∈Q.erase (px z),∃w,pw w=v∧cw w=some z:=by
     intro v hv
     obtain⟨Iy,GZ⟩:=Finset.mem_erase.mp hv
     have bU:=hQ.isClique hz GZ (Ne.symm Iy)
     rcases og v with⟨z',rfl⟩ | ⟨c,a,rfl⟩ | ⟨w,rfl⟩
     ·exact absurd bU (EN _ _)
     ·exact absurd ⟨c,a,GZ⟩ ou
     ·exact⟨w,rfl,(EO _ _).mp bU⟩
    have hE:J.IsNClique (size L-1) (Q.erase (px z)):=by
     refine⟨hQ.isClique.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)), ?_⟩
     rw[Finset.card_erase_of_mem hz,hQ.card_eq]
    obtain⟨T',Ge,c9⟩:=GY _ _ hE fun v hv=>by
     obtain⟨w,hw,_⟩:=pX v hv
     exact⟨w,hw⟩
    obtain⟨w,hw,Ar⟩:=uT.2 z T' Ge
    obtain⟨w',EM,G0⟩:=pX _ (c9 w hw)
    rw[Sum.inr_injective (Sum.inr_injective EM)]at G0
    exact Ar G0
   ·have lq:∀v∈Q,∃w,pw w=v:=by
     intro v hv
     rcases og v with⟨z,rfl⟩ | ⟨c,a,rfl⟩ | ⟨w,rfl⟩
     ·exact absurd ⟨z,hv⟩ hx
     ·exact absurd ⟨c,a,hv⟩ ou
     ·exact⟨w,rfl⟩
    obtain⟨T',Ge,_⟩:=GY _ _ hQ lq
    exact uT.1 T' Ge
 have blocks_ne:∀c c',block c≠block c'→c≠c':=fun c c' h e=>h (e▸rfl)
 have j4:∀c a y,y∉block c→J.Adj (pc c a) y→
   ∃z,y=px z∧qD c.1 a=some z:=by
  intro c a y hy bU
  rcases og y with⟨z,rfl⟩ | ⟨c',a',rfl⟩ | ⟨w,rfl⟩
  ·exact⟨z,rfl,(xH _ _ _).mp bU.symm⟩
  ·obtain⟨rfl,_⟩:=(Ct _ _ _ _).mp bU
   exact absurd ((da _ _).mpr ⟨a',rfl⟩) hy
  ·exact absurd bU (EP _ _ _)
 have oh:∀c z,(k3 J (block c) (px z)).card=c.1.val z:=by
  intro c z
  have h:k3 J (block c) (px z)=
    (Finset.univ.filter fun a=>qD c.1 a=some z).image (pc c):=by
   ext v
   rw[eG,da,Finset.mem_image]
   constructor
   ·rintro⟨⟨a,rfl⟩,bU⟩
    exact⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ a,(xH _ _ _).mp bU⟩,rfl⟩
   ·rintro⟨a,ha,rfl⟩
    exact⟨⟨a,rfl⟩,(xH _ _ _).mpr (Finset.mem_filter.mp ha).2⟩
  rw[h,Finset.card_image_of_injective _ fun a b h=>(sv _ _ _ _ h).2,
   ←Fintype.card_subtype,←Nat.card_eq_fintype_card,su]
 have qt:∀(c:D×ℕ) z,c.1.val z≠0→∃a,qD c.1 a=some z:=by
  intro c z h
  rw[←su]at h
  obtain⟨⟨a,ha⟩⟩:=(Nat.card_ne_zero.mp h).1
  exact⟨a,ha⟩
 have qu:∀z:X,o6 (Finsupp.single z 1):=by
  intro z
  refine⟨?_,fun j y hy h=> ?_⟩
  ·rw[Finsupp.support_single z (by omega:(1:ℕ)≠0),Finset.sum_singleton,
    Finsupp.single_eq_same]
   omega
  ·have h1:=congrArg (fun d:X→₀ ℕ=>d.support.card) h
   simp only[Finsupp.support_single z (by omega:(1:ℕ)≠0),Finset.card_singleton,
    gQ hL hy,Finset.card_image_of_injective _ hy,Finset.card_univ,
    Fintype.card_fin]at h1
   have:=hL _ (List.get_mem L j)
   omega
 have zn:∀z,px z∈dR J (size L):=by
  intro z
  let c:D×ℕ:=(⟨Finsupp.single z 1,qu z⟩,0)
  obtain⟨a,ha⟩:=qt c z (by simp[c])
  exact⟨block c,nJ c,notMem_block_px c z,pc c a,
   (da _ _).mpr ⟨a,rfl⟩,(xH _ _ _).mpr ha⟩
 have nK:∀y∈dR J (size L),∃z,y=px z:=by
  rintro y ⟨Q,hQ,ER,x,hx,bU⟩
  obtain⟨c,rfl⟩:=gr Q hQ
  obtain⟨a,rfl⟩:=(da _ _).mp hx
  obtain⟨z,hz,_⟩:=j4 c a y ER bU.symm
  exact⟨z,hz⟩
 let eX:X→dR J (size L):=fun z=>⟨px z,zn z⟩
 have xJ:Function.Injective eX:=fun a b h=>
  Sum.inl_injective (congrArg Subtype.val h)
 have zo:Function.Surjective eX:=by
  rintro⟨y,hy⟩
  obtain⟨z,rfl⟩:=nK y hy
  exact⟨z,rfl⟩
 let E:X≃dR J (size L):=Equiv.ofBijective eX ⟨xJ,zo⟩
 have xK:∃f:X→dR J (size L),f=eX∧
   ∀j z,z∈Z.rel j→f∘z∈(vs L J).rel j:=by
  refine⟨eX,rfl,fun j z hz=> ?_⟩
  have o4:Function.Injective z:=Z.lF j z hz
  have Iz:o6 (hO L j z):=by
   refine⟨(uq hL o4).le,fun j' y hy h=> ?_⟩
   obtain⟨e,he⟩:=ur hL o4 hy h
   subst e
   have:z=y:=funext fun k=>by simpa using he k
   rwa[←this]
  let c:D×ℕ:=(⟨hO L j z,Iz⟩,0)
  refine⟨xJ.comp o4,block c,nJ c,fun k=>notMem_block_px c _,
   fun k=> ?_,fun y hy o0=> ?_⟩
  ·change(k3 J (block c) (px (z k))).card=wt L j k
   rw[oh]
   exact eI o4 k
  ·obtain⟨x,hx,bU⟩:=o0
   obtain⟨a,rfl⟩:=(da _ _).mp hx
   obtain⟨y0,rfl,ha⟩:=j4 c a y hy bU.symm
   have h0:c.1.val y0≠0:=by
    rw[←su]
    exact Nat.card_ne_zero.mpr ⟨⟨⟨a,ha⟩⟩,inferInstance⟩
   obtain⟨k,hk⟩:=f1 h0
   exact⟨k,congrArg px hk⟩
 have tJ:∀j z,z∈(vs L J).rel j→E.symm∘z∈Z.rel j:=by
  intro j z hz
  obtain⟨Ej,Q,hQ,tG,pj,Ek⟩:=hz
  obtain⟨c,rfl⟩:=gr Q hQ
  have eU:Function.Injective (E.symm∘z):=E.symm.injective.comp Ej
  have dA:∀k,(z k).val=px (E.symm (z k)):=by
   intro k
   exact(congrArg Subtype.val (E.apply_symm_apply (z k))).symm
  refine c.1.2.2 j _ eU (Finsupp.ext fun y=> ?_)
  by_cases hy:y∈Set.range (E.symm∘z)
  ·obtain⟨k,rfl⟩:=hy
   rw[eI eU,←oh]
   change(k3 J (block c) (px (E.symm (z k)))).card=_
   rw[←dA]
   exact pj k
  ·rw[gP hy]
   by_contra h0
   obtain⟨a,ha⟩:=qt c y h0
   obtain⟨k,hk⟩:=Ek (px y) (notMem_block_px c y)
    ⟨pc c a,(da _ _).mpr ⟨a,rfl⟩,(xH _ _ _).mpr ha⟩
   refine hy ⟨k,BV ?_⟩
   exact(dA k).symm.trans hk
 have zq:nT L F J:=by
  refine⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·intro Q Q' hQ sg dj
   obtain⟨c,rfl⟩:=gr Q hQ
   obtain⟨c',rfl⟩:=gr Q' sg
   refine Finset.disjoint_left.mpr fun x hx Ed=>blocks_ne _ _ dj ?_
   obtain⟨a,rfl⟩:=(da _ _).mp hx
   obtain⟨a',h⟩:=(da _ _).mp Ed
   exact(sv _ _ _ _ h).1.symm
  ·intro Q Q' hQ sg dj x hx y hy bU
   obtain⟨c,rfl⟩:=gr Q hQ
   obtain⟨c',rfl⟩:=gr Q' sg
   obtain⟨a,rfl⟩:=(da _ _).mp hx
   obtain⟨a',rfl⟩:=(da _ _).mp hy
   exact blocks_ne _ _ dj ((Ct _ _ _ _).mp bU).1
  ·intro Q hQ x hx y y' hy sW h h'
   obtain⟨c,rfl⟩:=gr Q hQ
   obtain⟨a,rfl⟩:=(da _ _).mp hx
   obtain⟨z,rfl,hz⟩:=j4 c a y hy h
   obtain⟨z',rfl,o4⟩:=j4 c a y' sW h'
   rw[hz]at o4
   exact congrArg px (Option.some.inj o4)
  ·intro Q hQ T hT gT
   obtain⟨c,rfl⟩:=gr Q hQ
   have kV:T⊆c.1.val.support.biUnion fun z=>k3 J (block c) (px z):=by
    intro x hx
    obtain⟨y,hy,bU⟩:=gT x hx
    obtain⟨a,rfl⟩:=(da _ _).mp (hT hx)
    obtain⟨z,rfl,hz⟩:=j4 c a y hy bU
    refine Finset.mem_biUnion.mpr ⟨z,Finsupp.mem_support_iff.mpr ?_,
     eG.mpr ⟨hT hx,bU.symm⟩⟩
    rw[←su]
    exact Nat.card_ne_zero.mpr ⟨⟨⟨a,hz⟩⟩,inferInstance⟩
   refine le_trans (Finset.card_le_card kV) (le_trans Finset.card_biUnion_le ?_)
   simp only[oh]
   exact c.1.2.1
  ·intro y hy y' sW bU
   obtain⟨z,rfl⟩:=nK y hy
   obtain⟨z',rfl⟩:=nK y' sW
   exact EN _ _ bU
  ·intro v y hy y' sW h h'
   obtain⟨z,rfl⟩:=nK y hy
   obtain⟨z',rfl⟩:=nK y' sW
   refine congrArg px (Option.some.inj ?_)
   rcases og v with⟨x,rfl⟩ | ⟨c,a,rfl⟩ | ⟨w,rfl⟩
   ·exact absurd h (EN _ _)
   ·exact((xH _ _ _).mp h.symm).symm.trans ((xH _ _ _).mp h'.symm)
   ·exact((EO _ _).mp h.symm).symm.trans ((EO _ _).mp h'.symm)
  ·intro A hA h
   exact hZ A hA (nH h ⟨E.symm,E.symm.injective,tJ⟩)
 have BX:∀j z,E∘z∈(vs L J).rel j↔z∈Z.rel j:=by
  intro j z
  obtain⟨f,rfl,hf⟩:=xK
  refine⟨fun h=> ?_,fun h=>hf j z h⟩
  have h':=tJ j _ h
  have e:E.symm∘(E∘z)=z:=funext fun k=>E.symm_apply_apply (z k)
  rwa[e]at h'
 refine⟨xG,inferInstance,J,zq,E,BX,fun V' _ G hG h eU xL=> ?_⟩
 have end_notMem:∀y∈dR G (size L),∀Q,G.IsNClique (size L) Q→y∉Q:=
  fun y hy Q hQ=>gl hG.sb hy hQ
 let Cl:={Q:Finset V'//G.IsNClique (size L) Q}
 have zr:∀(Q:Cl) x,x∈Q.val→∀y∉Q.val,G.Adj x y→y∈dR G (size L):=
  fun Q x hx y hy bU=>⟨Q.val,Q.2,hy,x,hx,bU.symm⟩
 have BY:∀Q:Cl,∃uU:V'→Option X,∀x∈Q.val,∀z,
   uU x=some z↔∃y:dR G (size L),y.val∉Q.val∧G.Adj x y.val∧h y=z:=by
  intro Q
  let uU:V'→Option X:=fun x=>
   if e:∃y:dR G (size L),y.val∉Q.val∧G.Adj x y.val then some (h e.choose)
   else none
  refine⟨uU,fun x hx z=> ?_⟩
  by_cases e:∃y:dR G (size L),y.val∉Q.val∧G.Adj x y.val
  ·have hl:uU x=some (h e.choose):=dif_pos e
   rw[hl,Option.some.injEq]
   refine⟨fun hz=>⟨e.choose,e.choose_spec.1,e.choose_spec.2,hz⟩, ?_⟩
   rintro⟨y,hy,bU,rfl⟩
   exact congrArg h (Subtype.ext
    (hG.l0 Q.val Q.2 x hx _ _ e.choose_spec.1 hy e.choose_spec.2 bU))
  ·have hl:uU x=none:=dif_neg e
   rw[hl]
   refine⟨fun hz=>absurd hz (by simp), ?_⟩
   rintro⟨y,hy,bU,_⟩
   exact absurd ⟨y,hy,bU⟩ e
 choose uU uV using BY
 let dQ:Cl→X→₀ ℕ:=fun Q=>∑x∈Q.val,(uU Q x).elim 0 fun z=>Finsupp.single z 1
 have nL:∀Q z,dQ Q z=(Q.val.filter fun x=>uU Q x=some z).card:=by
  intro Q z
  rw[Finset.card_filter]
  simp only[dQ,Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _=> ?_
  cases hx:uU Q x with
  | none=>simp
  | some w=>simp[Finsupp.single_apply]
 have uW:∀(Q:Cl) (y:dR G (size L)),dQ Q (h y)=(k3 G Q.val y.val).card:=by
  intro Q y
  rw[nL]
  congr 1
  ext x
  rw[Finset.mem_filter,eG]
  refine and_congr_right fun hx=> ?_
  rw[uV Q x hx]
  constructor
  ·rintro⟨y',_,bU,e⟩
   rw[eU e]at bU
   exact bU.symm
  ·exact fun bU=>⟨y,end_notMem y.val y.2 _ Q.2,bU.symm,rfl⟩
 have BZ:∀Q z,dQ Q z≠0→
   ∃y:dR G (size L),h y=z∧∃x∈Q.val,G.Adj y.val x:=by
  intro Q z hz
  rw[nL]at hz
  obtain⟨x,hx⟩:=Finset.card_ne_zero.mp hz
  rw[Finset.mem_filter]at hx
  obtain⟨y,_,bU,e⟩:=(uV Q x hx.1 z).mp hx.2
  exact⟨y,e,x,hx.1,bU.symm⟩
 have B0:∀Q,∑z∈(dQ Q).support,dQ Q z≤cK L:=by
  intro Q
  let T:=Q.val.filter fun x=>(uU Q x).isSome
  have hT:T.card≤cK L:=by
   refine hG.se Q.val Q.2 T (Finset.filter_subset _ _) fun x hx=> ?_
   rw[Finset.mem_filter]at hx
   obtain⟨z,hz⟩:=Option.isSome_iff_exists.mp hx.2
   obtain⟨y,hy,bU,_⟩:=(uV Q x hx.1 z).mp hz
   exact⟨y.val,hy,bU⟩
  refine le_trans ?_ hT
  have BU:∀z,dQ Q z=(T.filter fun x=>uU Q x=some z).card:=by
   intro z
   rw[nL]
   congr 1
   ext x
   simp only[T,Finset.mem_filter]
   constructor
   ·rintro⟨hx,e⟩
    exact⟨⟨hx,by rw[e];rfl⟩,e⟩
   ·rintro⟨⟨hx,_⟩,e⟩
    exact⟨hx,e⟩
  simp only[BU]
  rw[←Finset.card_biUnion]
  ·exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _=>Finset.filter_subset _ _)
  ·intro a _ b _ fL
   refine Finset.disjoint_left.mpr fun x Cr z1=>fL ?_
   rw[Finset.mem_filter]at Cr z1
   exact Option.some.inj (Cr.2.symm.trans z1.2)
 have uu:∀Q,o6 (dQ Q):=by
  intro Q
  refine⟨B0 Q,fun j z hz e=> ?_⟩
  have hr:2≤L.get j:=hL _ (List.get_mem L j)
  have kU:∀k:Fin (L.get j),wt L j k≠0:=fun k=>
   Nat.one_le_iff_ne_zero.mp (sa j.2 hr k.2)
  have Gf:∀k,∃y:dR G (size L),h y=z k:=by
   intro k
   have:dQ Q (z k)≠0:=by
    rw[e,eI hz]
    exact kU k
   obtain⟨y,hy,_⟩:=BZ Q _ this
   exact⟨y,hy⟩
  choose y hy using Gf
  have El:Function.Injective y:=fun a b fL=>hz (by rw[←hy a,←hy b,fL])
  have c9:y∈(vs L G).rel j:=by
   refine⟨El,Q.val,Q.2,fun k=>end_notMem _ (y k).2 _ Q.2,fun k=> ?_,
    fun y0 ES o0=> ?_⟩
   ·rw[←uW,hy,e,eI hz]
   ·obtain⟨x,hx,bU⟩:=o0
    have h0:y0∈dR G (size L):=⟨Q.val,Q.2,ES,x,hx,bU⟩
    have:dQ Q (h ⟨y0,h0⟩)≠0:=by
     rw[uW]
     exact Finset.card_ne_zero.mpr ⟨x,eG.mpr ⟨hx,bU⟩⟩
    rw[e]at this
    obtain⟨k,hk⟩:=f1 this
    rw[←hy k]at hk
    exact⟨k,congrArg Subtype.val (eU hk)⟩
  have:=xL j y c9
  have ot:h∘y=z:=funext hy
  rwa[ot]at this
 obtain⟨Gg,vi⟩:∃Gg:Cl→ℕ,Function.Injective Gg:=
  Countable.exists_injective_nat Cl
 let cp:Cl→D×ℕ:=fun Q=>(⟨dQ Q,uu Q⟩,Gg Q)
 have xM:Function.Injective cp:=fun a b e=>vi (congrArg Prod.snd e)
 have Gh:∀Q:Cl,∃σ:{x//x∈Q.val}≃Fin (size L),
   ∀x,qD (cp Q).1 (σ x)=uU Q x.val:=by
  intro Q
  refine ml (fun x:{x//x∈Q.val}=>uU Q x.val) (qD (cp Q).1)
   ?_ fun z=> ?_
  ·rw[Nat.card_eq_fintype_card,Fintype.card_coe,Q.2.card_eq,Nat.card_fin]
  ·rw[su]
   change _=dQ Q z
   rw[nL,←Nat.card_eq_finsetCard]
   exact Nat.card_congr
    ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ Q.val)
      (fun x=>uU Q x=some z)).trans
      (Equiv.subtypeEquivRight fun x=>by rw[Finset.mem_filter]))
 choose σ Ew using Gh
 let oi:Set V':={v | v∉dR G (size L)∧∀Q:Cl,v∉Q.val}
 have xD:∃tK:oi→Option X,∀(v:oi) z,
   tK v=some z↔∃y:dR G (size L),G.Adj v.val y.val∧h y=z:=by
  let tK:oi→Option X:=fun v=>
   if e:∃y:dR G (size L),G.Adj v.val y.val then some (h e.choose)else none
  refine⟨tK,fun v z=> ?_⟩
  by_cases e:∃y:dR G (size L),G.Adj v.val y.val
  ·have hl:tK v=some (h e.choose):=dif_pos e
   rw[hl,Option.some.injEq]
   refine⟨fun hz=>⟨e.choose,e.choose_spec,hz⟩, ?_⟩
   rintro⟨y,bU,rfl⟩
   exact congrArg h (Subtype.ext
    (hG.rk v.val _ e.choose.2 _ y.2 e.choose_spec bU))
  ·have hl:tK v=none:=dif_neg e
   rw[hl]
   refine⟨fun hz=>absurd hz (by simp), ?_⟩
   rintro⟨y,bU,_⟩
   exact absurd ⟨y,bU⟩ e
 obtain⟨tK,xN⟩:=xD
 have uv:mW (size L) (G.induce oi) tK:=by
  have sX:∀(s:ℕ) (T:Finset oi),(G.induce oi).IsNClique s T→
    G.IsNClique s (T.map (Function.Embedding.subtype _)):=fun s T hT=>
   jO (SimpleGraph.Embedding.induce oi) hT
  refine⟨fun T hT=> ?_,fun x T hT=> ?_⟩
  ·have h1:=sX _ _ hT
   obtain⟨v,hv⟩:T.Nonempty:=Finset.card_pos.mp (by rw[hT.card_eq];omega)
   exact v.2.2 ⟨_,h1⟩ (Finset.mem_map_of_mem _ hv)
  ·by_contra lq
   push Not at lq
   obtain⟨v,hv⟩:T.Nonempty:=Finset.card_pos.mp (by rw[hT.card_eq];omega)
   obtain⟨y,_,hy⟩:=(xN v x).mp (lq v hv)
   have bU:∀u∈T.map (Function.Embedding.subtype _),G.Adj y.val u:=by
    intro u hu
    obtain⟨u',GN,rfl⟩:=Finset.mem_map.mp hu
    obtain⟨y',bU,sW⟩:=(xN u' x).mp (lq u' GN)
    rw[eU (sW.trans hy.symm)]at bU
    exact bU.symm
   have h1:=(sX _ _ hT).insert bU
   have h2:size L-1+1=size L:=by omega
   rw[h2]at h1
   exact v.2.2 ⟨_,h1⟩ (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hv))
 obtain⟨ε,IA⟩:=lR oi (G.induce oi) tK uv
 have sw:∀v:V',v∈dR G (size L)∨(∃Q:Cl,v∈Q.val)∨v∈oi:=by
  intro v
  by_cases h1:v∈dR G (size L)
  ·exact Or.inl h1
  by_cases h2:∃Q:Cl,v∈Q.val
  ·exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr ⟨h1,fun Q hv=>h2 ⟨Q,hv⟩⟩)
 let φ:V'→xG:=fun v=>
  if h1:v∈dR G (size L)then px (h ⟨v,h1⟩)
  else if h2:∃Q:Cl,v∈Q.val then
   pc (cp h2.choose) (σ h2.choose ⟨v,h2.choose_spec⟩)
  else pw (ε ⟨v,h1,fun Q hv=>h2 ⟨Q,hv⟩⟩)
 have xO:∀v (h1:v∈dR G (size L)),φ v=px (h ⟨v,h1⟩):=fun v h1=>dif_pos h1
 have yd:∀(Q:Cl) v (hv:v∈Q.val),φ v=pc (cp Q) (σ Q ⟨v,hv⟩):=by
  intro Q v hv
  have h1:v∉dR G (size L):=fun h1=>end_notMem v h1 _ Q.2 hv
  have h2:∃Q:Cl,v∈Q.val:=⟨Q,hv⟩
  have sA:∀(Q':Cl) (sB:v∈Q'.val),
    pc (cp Q') (σ Q' ⟨v,sB⟩)=pc (cp Q) (σ Q ⟨v,hv⟩):=by
   intro Q' sB
   have e:Q'=Q:=by
    by_contra dj
    exact Finset.disjoint_left.mp
     (hG.tF _ _ Q'.2 Q.2 fun e=>dj (Subtype.ext e)) sB hv
   subst e
   rfl
  simp only[φ,dif_neg h1,dif_pos h2]
  exact sA _ _
 have ye:∀v (hv:v∈oi),φ v=pw (ε ⟨v,hv⟩):=by
  intro v hv
  have h2:¬∃Q:Cl,v∈Q.val:=fun⟨Q,h⟩=>hv.2 Q h
  simp only[φ,dif_neg hv.1,dif_neg h2]
 have z9:∀u (hu:u∈dR G (size L)) (Q:Cl) v (hv:v∈Q.val),
   J.Adj (φ u) (φ v)↔G.Adj u v:=by
  intro u hu Q v hv
  rw[xO u hu,yd Q v hv,xH,Ew,uV Q v hv]
  constructor
  ·rintro⟨y,_,bU,e⟩
   rw[eU e]at bU
   exact bU.symm
  ·exact fun bU=>⟨⟨u,hu⟩,end_notMem u hu _ Q.2,bU.symm,rfl⟩
 have Aa:∀u (hu:u∈dR G (size L)) v (hv:v∈oi),
   J.Adj (φ u) (φ v)↔G.Adj u v:=by
  intro u hu v hv
  rw[xO u hu,ye v hv,EO,IA,xN]
  constructor
  ·rintro⟨y,bU,e⟩
   rw[eU e]at bU
   exact bU.symm
  ·exact fun bU=>⟨⟨u,hu⟩,bU.symm,rfl⟩
 have Ac:∀(Q:Cl) u (hu:u∈Q.val) v (hv:v∈oi),
   J.Adj (φ u) (φ v)↔G.Adj u v:=by
  intro Q u hu v hv
  rw[yd Q u hu,ye v hv]
  refine iff_of_false (EP _ _ _) fun bU=> ?_
  exact hv.1 (zr Q u hu v (hv.2 Q) bU)
 have B1:∀u v,J.Adj (φ u) (φ v)↔G.Adj u v:=by
  intro u v
  rcases sw u with hu | ⟨Q,hu⟩ | hu<;>rcases sw v with hv | ⟨Q',hv⟩ | hv
  ·rw[xO u hu,xO v hv]
   exact iff_of_false (EN _ _) (hG.z0 u hu v hv)
  ·exact z9 u hu Q' v hv
  ·exact Aa u hu v hv
  ·rw[J.adj_comm,G.adj_comm]
   exact z9 v hv Q u hu
  ·rw[yd Q u hu,yd Q' v hv,Ct]
   by_cases e:Q=Q'
   ·subst e
    constructor
    ·rintro⟨_,dj⟩
     exact Q.2.isClique hu hv fun e=>dj (by subst e;rfl)
    ·intro bU
     exact⟨rfl,fun e=>bU.ne (congrArg Subtype.val ((σ Q).injective e))⟩
   ·refine iff_of_false (fun h=>e (xM h.1)) ?_
    exact hG.sb _ _ Q.2 Q'.2 (fun h=>e (Subtype.ext h)) u hu v hv
  ·exact Ac Q u hu v hv
  ·rw[J.adj_comm,G.adj_comm]
   exact Aa v hv u hu
  ·rw[J.adj_comm,G.adj_comm]
   exact Ac Q' v hv u hu
  ·rw[ye u hu,ye v hv,GX]
   exact ε.map_adj_iff
 have B2:Function.Injective φ:=by
  intro u v e
  rcases sw u with hu | ⟨Q,hu⟩ | hu<;>rcases sw v with hv | ⟨Q',hv⟩ | hv
  ·rw[xO u hu,xO v hv]at e
   exact congrArg Subtype.val (eU (Sum.inl_injective e))
  ·rw[xO u hu,yd Q' v hv]at e
   exact absurd e.symm (qr _ _ _)
  ·rw[xO u hu,ye v hv]at e
   exact absurd e Sum.inl_ne_inr
  ·rw[yd Q u hu,xO v hv]at e
   exact absurd e (qr _ _ _)
  ·rw[yd Q u hu,yd Q' v hv]at e
   obtain⟨e1,e2⟩:=sv _ _ _ _ e
   have:=xM e1
   subst this
   exact congrArg Subtype.val ((σ Q).injective e2)
  ·rw[yd Q u hu,ye v hv]at e
   exact absurd (Sum.inr_injective e) Sum.inl_ne_inr
  ·rw[ye u hu,xO v hv]at e
   exact absurd e Sum.inr_ne_inl
  ·rw[ye u hu,yd Q' v hv]at e
   exact absurd (Sum.inr_injective e) Sum.inr_ne_inl
  ·rw[ye u hu,ye v hv]at e
   exact congrArg Subtype.val (ε.injective (Sum.inr_injective (Sum.inr_injective e)))
 exact⟨⟨⟨φ,B2⟩,fun{u v}=>B1 u v⟩,fun y=>xO y.val y.2⟩
end ds.ee
end
section
namespace ds.ee
open aw
lemma mm{L:List ℕ}(hL:∀r∈L,2≤r){F:List aD}
  (hF:∀A∈F,(A.eh L).eW.Connected∧(A.eh L).kn){V:Type*}
  (G:SimpleGraph V):
  (∀D∈eY (L,F),¬∃φ,cD D G φ)↔nT L F G:=by
 classical
 have hm:=c2 L
 have all:(∀D∈eY (L,F),¬∃φ,cD D G φ)↔
   (¬∃φ,cD (r4 (size L)) G φ)∧(¬∃φ,cD (fu (size L)) G φ)∧
   (¬∃φ,cD (n7 (size L)) G φ)∧(¬∃φ,cD (lH (size L)) G φ)∧
   (¬∃φ,cD (cC (size L)) G φ)∧
   (¬∃φ,cD (bx (size L)) G φ)∧
   ∀A∈F,¬∃φ,cD (pattern L A) G φ:=by
  simp only[eY,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,
   List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,and_assoc]
 have G1:(∀Q Q',G.IsNClique (size L) Q→G.IsNClique (size L) Q'→Q≠Q'→
    ∀x∈Q,∀y∈Q',¬G.Adj x y)→
   (∀Q,G.IsNClique (size L) Q→∀x∈Q,∀y y',y∉Q→y'∉Q→G.Adj x y→
     G.Adj x y'→y=y')→
   (∀Q,G.IsNClique (size L) Q→∀T⊆Q,(∀x∈T,∃y∉Q,G.Adj x y)→
     T.card≤cK L)→
   ∀A∈F,((∃φ,cD (pattern L A) G φ)↔(A.eh L).lG (vs L G)):=by
  intro EL hu hf A hA
  have sm:∀i<(cL L A).length,
    A.1+i*size L+size L≤A.1+(cL L A).length*size L:=by
   intro i hi
   have:=Nat.mul_le_mul_right (size L) (Nat.succ_le_of_lt hi)
   rw[Nat.succ_mul]at this
   omega
  have sn:∀i<(cL L A).length,∃(j:Fin L.length)
    (z:Fin (L.get j)→Fin A.1),z∈(A.eh L).rel j∧
      (cL L A).getD i (0,[])=(j.val,List.ofFn fun k=>(z k).val):=by
   intro i hi
   have h:(cL L A).getD i (0,[])∈cL L A:=by
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
   exact l1.mp h
  have qj:∀(j:Fin L.length) (z:Fin (L.get j)→Fin A.1),z∈(A.eh L).rel j→
    ∃i<(cL L A).length,
     (cL L A).getD i (0,[])=(j.val,List.ofFn fun k=>(z k).val):=by
   intro j z hz
   have h:(j.val,List.ofFn fun k=>(z k).val)∈cL L A:=
    l1.mpr ⟨j,z,hz,rfl⟩
   obtain⟨i,hi,F7⟩:=List.getElem_of_mem h
   exact⟨i,hi,by
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,F7];rfl⟩
  have qi:∀i (j:Fin L.length) (z:Fin (L.get j)→Fin A.1),
    (cL L A).getD i (0,[])=(j.val,List.ofFn fun k=>(z k).val)→
    ∀(k:Fin (L.get j)) t,t<wt L j k→
     (A.1+i*size L+pre L j k+t,(z k).val)∈
        kq L (A.1+i*size L) ((cL L A).getD i (0,[])):=by
   intro i j z bY k t ht
   rw[bY]
   refine ku.mpr ⟨k,by simp,t,ht, ?_⟩
   change _=(_,aj (List.ofFn fun k=>(z k).val) k.val)
   rw[fP]
  have vt:∀(j:Fin L.length) (k:Fin (L.get j)) t,t<wt L j k→
    pre L j k+t<size L:=fun j k t ht=>
   lt_of_lt_of_le (mV j.2 (hL _ (List.get_mem L j)) k.2 ht) (Nat.le_add_right _ 2)
  constructor
  ·rintro ⟨φ, hE, hN⟩
   have uF:∀i<(cL L A).length,
     ∀e∈aL (A.1+i*size L) (size L),G.Adj (φ e.1) (φ e.2):=
    fun i hi e he=>hE e (d9.mpr ⟨i,hi,Or.inl he⟩)
   have gT:∀i<(cL L A).length,∀u<A.1,
     φ u∉(Finset.range (size L)).image fun a=>φ (A.1+i*size L+a):=by
    intro i hi u hu h
    obtain⟨a,ha,zi⟩:=Finset.mem_image.mp h
    rw[Finset.mem_range]at ha
    refine hN (A.1+i*size L+a,0+u) (dX.mpr (Or.inr ⟨i,hi,
     bh.mpr ⟨a,ha,u,hu,rfl⟩⟩)) ?_
    rw[Nat.zero_add]
    exact zi
   have Cs:∀i<(cL L A).length,∀(j:Fin L.length)
     (z:Fin (L.get j)→Fin A.1),
     (cL L A).getD i (0,[])=(j.val,List.ofFn fun k=>(z k).val)→
     ∀(k:Fin (L.get j)) t,t<wt L j k→
      G.Adj (φ (A.1+i*size L+(pre L j k+t))) (φ (z k).val):=by
    intro i hi j z bY k t ht
    rw[←Nat.add_assoc]
    exact hE _ (d9.mpr ⟨i,hi,Or.inr (qi i j z bY k t ht)⟩)
   have xy:∀u<A.1,φ u∈dR G (size L):=by
    intro u hu
    obtain⟨j,z,hz,⟨k,hk⟩⟩:=jN hL (hF A hA).1 (hF A hA).2
     ⟨u,hu⟩
    obtain⟨i,hi,bY⟩:=qj j z hz
    have kU:0<wt L j k:=sa j.2 (hL _ (List.get_mem L j)) k.2
    have bU:=Cs i hi j z bY k 0 kU
    rw[hk]at bU
    exact⟨_,cj (uF i hi),gT i hi u hu,_,
     Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (vt j k 0 kU),rfl⟩,bU.symm⟩
   refine⟨fun u=>⟨φ u.val,xy u.val u.2⟩,fun a b h=> ?_,fun j z hz=> ?_⟩
   ·have h':φ a.val=φ b.val:=congrArg Subtype.val h
    rcases lt_trichotomy a.val b.val with ef | bY | ef
    ·exact absurd h' (hN (a.val,b.val)
      (dX.mpr (Or.inl (dM.mpr ⟨ef,b.2⟩))))
    ·exact Fin.ext bY
    ·exact absurd h'.symm (hN (b.val,a.val)
      (dX.mpr (Or.inl (dM.mpr ⟨ef,a.2⟩))))
   ·obtain⟨i,hi,bY⟩:=qj j z hz
    have eU:Function.Injective fun k=>φ (z k).val:=by
     intro a b h
     rcases lt_trichotomy (z a).val (z b).val with ef | he | ef
     ·exact absurd h (hN ((z a).val,(z b).val)
           (dX.mpr (Or.inl (dM.mpr ⟨ef,(z b).2⟩))))
     ·exact hz.1 (Fin.ext he)
     ·exact absurd h.symm (hN ((z b).val,(z a).val)
           (dX.mpr (Or.inl (dM.mpr ⟨ef,(z a).2⟩))))
    have hQ:=cj (uF i hi)
    refine⟨fun a b h=>eU (congrArg Subtype.val h),_,hQ, ?_⟩
    refine oF j.2 (hL _ (List.get_mem L j)) hu hf hQ rfl _ eU
     (fun k=>gT i hi _ (z k).2) fun k=> ?_
    change wt L j k≤(k3 G ((Finset.range (size L)).image
     fun a=>φ (A.1+i*size L+a)) (φ (z k).val)).card
    have lL:((Finset.range (wt L j k)).image
      fun t=>φ (A.1+i*size L+(pre L j k+t))).card=wt L j k:=by
     rw[Finset.card_image_of_injOn,Finset.card_range]
     intro a ha b hb h
     rw[Finset.coe_range]at ha hb
     have:=jj (uF i hi) (vt j k a ha) (vt j k b hb) h
     omega
    refine lL.symm.le.trans (Finset.card_le_card fun x hx=> ?_)
    obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hx
    rw[Finset.mem_range]at ht
    exact eG.mpr ⟨Finset.mem_image.mpr
     ⟨_,Finset.mem_range.mpr (vt j k t ht),rfl⟩,(Cs i hi j z bY k t ht).symm⟩
  ·rintro ⟨g, hg, xL⟩
   have o7:∀i<(cL L A).length,∃f:ℕ→V,∃Q:Finset V,
     G.IsNClique (size L) Q∧Set.InjOn f (Set.Iio (size L))∧(∀a<size L,f a∈Q)∧
     ∀p∈kq L (A.1+i*size L) ((cL L A).getD i (0,[])),
      ∃a<size L,p.1=A.1+i*size L+a∧
           ∃h:p.2<A.1,G.Adj (f a) (g ⟨p.2,h⟩).val:=by
    intro i hi
    obtain⟨j,z,hz,bY⟩:=sn i hi
    obtain⟨_,Q,hQ,_,pj,_⟩:=xL j z hz
    have hr:2≤L.get j:=hL _ (List.get_mem L j)
    have lL:∀k:Fin (L.get j),
      Nat.card (Fin (wt L j k))=Nat.card (k3 G Q (g (z k)).val):=by
     intro k
     rw[Nat.card_fin,Nat.card_eq_finsetCard]
     exact(pj k).symm
    let τ:∀k:Fin (L.get j),Fin (wt L j k)≃k3 G Q (g (z k)).val:=fun k=>
     Classical.choice (Finite.card_eq.mp (lL k))
    let α:=Σ k:Fin (L.get j),Fin (wt L j k)
    let IB:α→Fin (size L):=fun s=>⟨pre L j s.1+s.2,vt j s.1 s.2 s.2.2⟩
    let G3:α→Q:=fun s=>⟨(τ s.1 s.2).val,(eG.mp (τ s.1 s.2).2).1⟩
    have Gi:Function.Injective IB:=by
     rintro⟨k,t⟩ ⟨k',t'⟩ h
     have h':pre L j k+t.val=pre L j k'+t'.val:=congrArg Fin.val h
     obtain⟨h1,h2⟩:=qf t.2 t'.2 h'
     have hk:k=k':=Fin.ext h1
     subst hk
     have ht:t=t':=Fin.ext h2
     subst ht
     rfl
    have Gj:Function.Injective G3:=by
     rintro⟨k,t⟩ ⟨k',t'⟩ h
     have h':(τ k t).val=(τ k' t').val:=congrArg Subtype.val h
     have hk:k=k':=by
      by_contra dj
      have h1:=(eG.mp (τ k t).2)
      have h2:=(eG.mp (τ k' t').2)
      rw[←h']at h2
      have Cc:∀k,(g (z k)).val∉Q:=fun k=>
           gl EL (g (z k)).2 hQ
      have:=hu Q hQ _ h1.1 _ _ (Cc k) (Cc k') h1.2.symm h2.2.symm
      exact dj (hz.1 (hg (Subtype.ext this)))
     subst hk
     have ht:t=t':=(τ k).injective (Subtype.ext h')
     subst ht
     rfl
    obtain⟨e,he⟩:=jD Gi Gj (by
     rw[Nat.card_fin,Nat.card_eq_finsetCard,hQ.card_eq])
    let f:ℕ→V:=fun a=>
     if h:a<size L then(e ⟨a,h⟩).val else(g (z ⟨0,by omega⟩)).val
    have EU:∀a (h:a<size L),f a=(e ⟨a,h⟩).val:=fun a h=>dif_pos h
    refine⟨f,Q,hQ,fun a ha b hb h=> ?_,fun a ha=> ?_,fun p hp=> ?_⟩
    ·rw[EU a ha,EU b hb]at h
     exact congrArg Fin.val (e.injective (Subtype.ext h))
    ·rw[EU a ha]
     exact(e _).2
    ·rw[bY]at hp
     obtain⟨k,hk,t,ht,rfl⟩:=ku.mp hp
     have uQ:k<L.get j:=by simpa using hk
     have ef:=vt j ⟨k,uQ⟩ t ht
     have zs:aj (List.ofFn fun k=>(z k).val) k=(z ⟨k,uQ⟩).val:=
      fP (fun k=>(z k).val) ⟨k,uQ⟩
     refine⟨pre L j k+t,ef,Nat.add_assoc _ _ _, ?_⟩
     change∃h:aj (List.ofFn fun k=>(z k).val) k<A.1,
      G.Adj (f (pre L j k+t)) (g ⟨_,h⟩).val
     have qE:aj (List.ofFn fun k=>(z k).val) k<A.1:=by
      rw[zs]
      exact(z _).2
     refine⟨qE, ?_⟩
     have GD:(⟨_,qE⟩:Fin A.1)=z ⟨k,uQ⟩:=Fin.ext zs
     rw[GD,EU _ ef]
     have h1:e ⟨pre L j k+t,ef⟩=G3 ⟨⟨k,uQ⟩,⟨t,ht⟩⟩:=he ⟨⟨k,uQ⟩,⟨t,ht⟩⟩
     rw[h1]
     exact(eG.mp (τ ⟨k,uQ⟩ ⟨t,ht⟩).2).2.symm
   have hn:0<A.1:=by
    obtain⟨v⟩:=(hF A hA).1.nonempty
    exact lt_of_le_of_lt (Nat.zero_le _) v.2
   let x0:V:=(g ⟨0,hn⟩).val
   have B3:∀i,∃f:ℕ→V,i<(cL L A).length→∃Q:Finset V,
     G.IsNClique (size L) Q∧Set.InjOn f (Set.Iio (size L))∧(∀a<size L,f a∈Q)∧
     ∀p∈kq L (A.1+i*size L) ((cL L A).getD i (0,[])),
      ∃a<size L,p.1=A.1+i*size L+a∧
           ∃h:p.2<A.1,G.Adj (f a) (g ⟨p.2,h⟩).val:=by
    intro i
    by_cases hi:i<(cL L A).length
    ·obtain⟨f,hf⟩:=o7 i hi
     exact⟨f,fun _=>hf⟩
    ·exact⟨fun _=>x0,fun h=>absurd h hi⟩
   choose f vA using B3
   let φ:ℕ→V:=fun u=>
    if h:u<A.1 then(g ⟨u,h⟩).val
    else f ((u-A.1)/size L) ((u-A.1)% size L)
   have uX:∀u (h:u<A.1),φ u=(g ⟨u,h⟩).val:=fun u h=>dif_pos h
   have uw:∀i a,a<size L→φ (A.1+i*size L+a)=f i a:=by
    intro i a ha
    have h1:¬A.1+i*size L+a<A.1:=by omega
    have h2:A.1+i*size L+a-A.1=size L*i+a:=by
     rw[Nat.mul_comm (size L)]
     omega
    have h3:(size L*i+a)/size L=i:=by
     rw[Nat.mul_add_div (by omega),Nat.div_eq_of_lt ha,Nat.add_zero]
    have h4:(size L*i+a)% size L=a:=by
     rw[Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
    simp only[φ,dif_neg h1,h2,h3,h4]
   refine⟨φ,fun p hp=> ?_,fun p hp=> ?_⟩
   ·obtain⟨i,hi,hp | hp⟩:=d9.mp hp
    ·obtain⟨Q,hQ,eU,c9,_⟩:=vA i hi
     exact dN hQ eU c9 (fun a ha=>uw i a ha) p hp
    ·obtain⟨_,_,_,_,Cs⟩:=vA i hi
     obtain⟨a,ha,h1,h2,bU⟩:=Cs p hp
     rw[h1,uw i a ha,uX _ h2]
     exact bU
   ·rcases dX.mp hp with hp | ⟨i,hi,hp⟩
    ·obtain⟨h1,h2⟩:=dM.mp hp
     rw[uX _ (lt_trans h1 h2),uX _ h2]
     intro h
     have:=congrArg Fin.val (hg (Subtype.ext h))
     exact h1.ne this
    ·obtain⟨a,ha,u,G4,rfl⟩:=bh.mp hp
     obtain⟨Q,hQ,_,c9,_⟩:=vA i hi
     change φ (A.1+i*size L+a)≠φ (0+u)
     rw[Nat.zero_add,uw i a ha,uX u G4]
     exact fun h=>gl EL (g ⟨u,G4⟩).2 hQ (h▸c9 a ha)
 rw[all]
 constructor
 ·rintro⟨h1,h2,h3,h4,h5,h6,h7⟩
  have hd:=lN h1
  have dj:=lO h2 hd
  have hu:=k4 h3
  have hf:=mg h4
  exact⟨hd,dj,hu,hf,k5 h5,jk h6,
   fun A hA h=>h7 A hA ((G1 dj hu hf A hA).mpr h)⟩
 ·intro h
  exact⟨lP h.tF,lQ h.sb,
   k6 h.l0,mh h.se,
   k7 h.z0,jl h.rk,
   fun A hA hr=>h.sf A hA ((G1 h.sb h.l0 h.se A hA).mp hr)⟩
lemma fy{L:List ℕ}(hL:∀r∈L,2≤r){F:List aD}
  (hF:∀A∈F,(A.eh L).eW.Connected∧(A.eh L).kn){V:Type*}
  (G:SimpleGraph V):p3 (ks (L,F)) G↔nT L F G:=
 (iK (lM hL hF) G).trans (mm hL hF G)
end ds.ee
namespace aw
open ds.ee
lemma transfer:
  ∃xP:List ℕ×List aD→List cW,Computable xP∧
   ∀(L:List ℕ) (F:List aD),L≠[]→(∀r∈L,2≤r)→
    (∀A∈F,(A.eh L).eW.Connected∧(A.eh L).kn)→
    (∀B∈xP (L,F),B.Connected)∧
    (gZ L F↔fb (xP (L,F))):=by
 refine⟨ks,nD,fun L F _ hL hF=>⟨fun B hB=> ?_, ?_, ?_⟩⟩
 ·exact od (lM hL hF) B hB
 ·rintro⟨U,Z,hU,hZ,lR⟩
  obtain⟨V,hV,J,hJ,_,_,Ak⟩:=Ei hL Z hZ
  refine⟨V,J,hV,(fy hL hF J).mpr hJ,fun V' _ G hG=> ?_⟩
  have zq:=(fy hL hF G).mp hG
  obtain⟨h,eU,xL⟩:=lR _ (vs L G) zq.sf
  obtain⟨φ,_⟩:=Ak V' G zq h eU xL
  exact⟨φ⟩
 ·rintro⟨U,H,hU,hH,lR⟩
  have Ad:=(fy hL hF H).mp hH
  refine⟨dR H (size L),vs L H,inferInstance,Ad.sf,fun V _ Y hY=> ?_⟩
  obtain⟨W,hW,J,hJ,E,hE,_⟩:=Ei hL Y hY
  obtain⟨f⟩:=lR W J ((fy hL hF J).mpr hJ)
  obtain⟨g,_,hg,Em⟩:=hJ.qg hL Ad f.toCopy
  exact nH (B:=vs L J) ⟨E,E.injective,fun j z hz=>(hE j z).mpr hz⟩
   ⟨g,hg,Em⟩
end aw
end
section
namespace aw.xQ
open ds ds.ee
abbrev eN:Type:=ℕ×ℕ×ℕ×ℕ
abbrev dh:Type:=ℕ×ℕ×List eN
def dz(R:ℕ)(a:eN):ℕ:=if a.2.2.1<2 then R+3 else R+2
def bs (x:dh):List ℕ:=x.2.2.map (dz x.2.1)
def jm(R:ℕ)(a:eN)(k:ℕ):ℕ:=
 if k<2 then 0 else if k<R+2 then k-1 else a.2.2.2+1
def jE(a:eN)(b:Bool):ℕ:=cond b a.2.1 a.1
def iL(b:Bool):ℕ:=cond b 1 0
def kN(R:ℕ)(a:eN)(b:Bool)(r:ℕ):ℕ:=
 if b=true∧a.2.2.1<2∧a.2.2.2=r then R+2 else r+2
def iQ(R:ℕ)(a:eN):List (ℕ×ℕ):=
 if a.2.2.1=0 then[(a.2.2.2+2,R+2)]
 else if a.2.2.1=1 then[(R+2,a.2.2.2+2)]else[]
def nM{V:Type*}(R aK aR:ℕ)(a₁ a₂:eN)(j5 kz:ℕ→V):Prop:=
 (∃p<dz R a₁,∃q<dz R a₂,j5 p=kz q∧jm R a₁ p≠jm R a₂ q)∨
 (∃fe fA:Bool,j5 (iL fe)=kz (iL fA)∧
   (jE a₁ fe≠jE a₂ fA∨∃r<R,j5 (kN R a₁ fe r)≠kz (kN R a₂ fA r)))∨
 (j5 0=kz 0∧(aK≠aR∨∃p<dz R a₁,p<dz R a₂∧j5 p≠kz p))∨
 (a₁.2.2.2=a₂.2.2.2∧∃s∈iQ R a₁,∃t∈iQ R a₂,
   ¬(j5 s.1=kz t.1↔j5 s.2=kz t.2))∨
 (a₁.2.2.1=2∧a₁.2.2.2=a₂.2.2.2∧∃t∈iQ R a₂,j5 (a₁.2.2.2+2)=kz t.2)
def oj (R aK aR : ℕ) (a₁ a₂ : eN) (gu gv : List ℕ) : Bool :=
 bK (fun p => bK (fun q => (aj gu p == aj gv q) &&
     !(jm R a₁ p==jm R a₂ q)) (List.range (dz R a₂))) (List.range (dz R a₁)) ||
 bK (fun fe => bK (fun fA =>
     (aj gu (iL fe)==aj gv (iL fA))&&
     (!(jE a₁ fe == jE a₂ fA) ||
        bK (fun r=> !(aj gu (kN R a₁ fe r)==aj gv (kN R a₂ fA r)))
         (List.range R))) [false,true]) [false,true] ||
 ((aj gu 0 == aj gv 0) &&
   (!(aK==aR) ||
     bK (fun p=>decide (p<dz R a₂)&& !(aj gu p==aj gv p))
        (List.range (dz R a₁)))) ||
 ((a₁.2.2.2==a₂.2.2.2)&&bK (fun s=>bK (fun t=>
    !((aj gu s.1==aj gv t.1)==(aj gu s.2==aj gv t.2)))
    (iQ R a₂)) (iQ R a₁)) ||
 ((a₁.2.2.1 == 2) && (a₁.2.2.2 == a₂.2.2.2) &&
   bK (fun t=>aj gu (a₁.2.2.2+2)==aj gv t.2) (iQ R a₂))
lemma mY(R aK aR:ℕ)(a₁ a₂:eN)(gu gv:List ℕ):
  oj R aK aR a₁ a₂ gu gv=true↔
   nM R aK aR a₁ a₂ (aj gu) (aj gv):=by
 have sA:∀(p q:Prop) [Decidable p] [Decidable q],
   (!(decide p==decide q))=true↔¬(p↔q):=by
  intro p q _ _
  by_cases hp:p<;>by_cases hq:q<;>simp[hp,hq]
 have i8:∀s t:ℕ×ℕ,
   (!((aj gu s.1 == aj gv t.1) ==
       (aj gu s.2==aj gv t.2)))=true↔
     ¬(aj gu s.1=aj gv t.1↔aj gu s.2=aj gv t.2):=by
  intro s t
  exact sA _ _
 unfold oj nM
 simp only[Bool.or_eq_true,Bool.and_eq_true,ep,i8,or_assoc,and_assoc,
  List.mem_range,Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq,decide_eq_true_eq,
  List.mem_cons,List.not_mem_nil,or_false]
 have hb:∀P:Bool→Prop,(∃b,(b=false∨b=true)∧P b)↔∃b,P b:=by
  intro P
  exact exists_congr fun b=>by cases b<;>simp
 simp only[hb]
def hX(R:ℕ)(a:eN):Prop:=a.2.2.1<3→a.2.2.2<R
lemma i5(R:ℕ)(a:eN):2≤dz R a:=by
 unfold dz
 split<;>omega
lemma l3(R:ℕ)(a:eN)(b:Bool):iL b<dz R a:=by
 have:=i5 R a
 cases b<;>simp[iL]<;>omega
lemma tL{R r:ℕ}(a:eN)(b:Bool)(h:r<R):kN R a b r<dz R a:=by
 unfold kN dz
 split_ifs<;>omega
lemma f6{R:ℕ}{a:eN}(hw:hX R a){s:ℕ×ℕ}(hs:s∈iQ R a):
  s.1<dz R a∧s.2<dz R a:=by
 unfold iQ at hs
 unfold hX at hw
 unfold dz
 split_ifs at hs with h0 h1
 ·rw[List.mem_singleton]at hs
  subst hs
  have:=hw (by omega)
  simp only[h0]
  constructor<;>split_ifs<;>omega
 ·rw[List.mem_singleton]at hs
  subst hs
  have:=hw (by omega)
  simp only[h1]
  constructor<;>split_ifs<;>omega
 ·simp at hs
lemma nM.congr{V W:Type*}{R aK aR:ℕ}{a₁ a₂:eN}(dt:hX R a₁)
  (c3:hX R a₂){j5 kz:ℕ→V}{qH qI:ℕ→W}
  (h:∀p<dz R a₁,∀q<dz R a₂,j5 p=kz q↔qH p=qI q)
  (c:nM R aK aR a₁ a₂ j5 kz):nM R aK aR a₁ a₂ qH qI:=by
 have En:0<dz R a₁:=lt_of_lt_of_le Nat.two_pos (i5 R a₁)
 have Eo:0<dz R a₂:=lt_of_lt_of_le Nat.two_pos (i5 R a₂)
 rcases c with⟨p,hp,q,hq,he,dj⟩ | ⟨fe,fA,ht,hd⟩ | ⟨h0,hd⟩ | ⟨hr,s,hs,t,ht,hd⟩ |
  ⟨hk,hr,t,ht,he⟩
 ·exact Or.inl ⟨p,hp,q,hq,(h p hp q hq).mp he,dj⟩
 ·refine Or.inr (Or.inl ⟨fe,fA,(h _ (l3 _ _ _) _ (l3 _ _ _)).mp ht, ?_⟩)
  refine hd.imp_right fun⟨r,hr,dj⟩=>⟨r,hr,fun e=>dj ?_⟩
  exact(h _ (tL _ _ hr) _ (tL _ _ hr)).mpr e
 ·refine Or.inr (Or.inr (Or.inl ⟨(h 0 En 0 Eo).mp h0, ?_⟩))
  exact hd.imp_right fun⟨p,hp,Bl,dj⟩=>⟨p,hp,Bl,fun e=>dj ((h p hp p Bl).mpr e)⟩
 ·refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hr,s,hs,t,ht, ?_⟩)))
  rwa[←h _ (f6 dt hs).1 _ (f6 c3 ht).1,
   ←h _ (f6 dt hs).2 _ (f6 c3 ht).2]
 ·refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hk,hr,t,ht, ?_⟩)))
  have ef:a₁.2.2.2+2<dz R a₁:=by
   have:=dt (by omega)
   unfold dz
   split<;>omega
  exact(h _ ef _ (f6 c3 ht).2).mp he
def lS(x:dh)(j:ℕ):eN:=x.2.2.getD j (0,0,0,0)
def width(x:dh)(j:ℕ):ℕ:=dz x.2.1 (lS x j)
def gR(r:ℕ)(l:List ℕ):ℕ:=(l.flatMap fun v=>bif decide (r≤v)then[v]else[]).length
def aO(x:dh)(aK aR:ℕ)(l:List ℕ):aD:=
 (width x aK+gR (width x aK) l,[(aK,List.range (width x aK)),(aR,l)])
def fc(x:dh)(aK aR:ℕ)(l:List ℕ):Bool:=
 kp (bs x) (width x aK+gR (width x aK) l) (aR,l)&&
  oj x.2.1 aK aR (lS x aK) (lS x aR) (List.range (width x aK)) l
def dH (x : dh) : List aD :=
 (List.range x.2.2.length).flatMap fun aK=>
   (List.range x.2.2.length).flatMap fun aR=>
     (gB (width x aK+width x aR) (width x aR)).flatMap fun l=>
        bif fc x aK aR l then[aO x aK aR l]else[]
lemma fo{α:Type*}[Primcodable α]{R:α→ℕ}{a:α→eN}(hR:Primrec R)
  (ha:Primrec a):Primrec fun x=>dz (R x) (a x):=by
 have h:Primrec fun x=>(a x).2.2.1:=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha))
 exact Primrec.ite (Primrec.nat_lt.comp h (Primrec.const 2))
  (Primrec.nat_add.comp hR (Primrec.const 3)) (Primrec.nat_add.comp hR (Primrec.const 2))
lemma kO:Primrec bs:=by
 refine Primrec.list_map (Primrec.snd.comp Primrec.snd) ?_
 exact(fo (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
lemma f7{α:Type*}[Primcodable α]{x:α→dh}{j:α→ℕ}
  (hx:Primrec x)(hj:Primrec j):Primrec fun a=>width (x a) (j a):=
 fo (Primrec.fst.comp (Primrec.snd.comp hx))
  ((Primrec.list_getD (0,0,0,0)).comp (Primrec.snd.comp (Primrec.snd.comp hx)) hj)
lemma qW{α:Type*}[Primcodable α]{r:α→ℕ}{l:α→List ℕ}(hr:Primrec r)
  (hl:Primrec l):Primrec fun a=>gR (r a) (l a):=by
 refine Primrec.list_length.comp (Primrec.list_flatMap hl ?_)
 refine(Primrec.cond (Primrec.nat_le.comp (hr.comp Primrec.fst) Primrec.snd).decide
  (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])).to₂
lemma lT{α:Type*}[Primcodable α]{R k:α→ℕ}{a:α→eN}(hR:Primrec R)
  (ha:Primrec a)(hk:Primrec k):Primrec fun x=>jm (R x) (a x) (k x):=by
 have h:Primrec fun x=>(a x).2.2.2:=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
 exact Primrec.ite (Primrec.nat_lt.comp hk (Primrec.const 2)) (Primrec.const 0)
  (Primrec.ite (Primrec.nat_lt.comp hk (Primrec.nat_add.comp hR (Primrec.const 2)))
    (Primrec.nat_sub.comp hk (Primrec.const 1)) (Primrec.succ.comp h))
lemma kP{α:Type*}[Primcodable α]{a:α→eN}{b:α→Bool}
  (ha:Primrec a)(hb:Primrec b):Primrec fun x=>jE (a x) (b x):=
 Primrec.cond hb (Primrec.fst.comp (Primrec.snd.comp ha)) (Primrec.fst.comp ha)
lemma lU{α:Type*}[Primcodable α]{b:α→Bool}(hb:Primrec b):
  Primrec fun x=>iL (b x):=
 Primrec.cond hb (Primrec.const 1) (Primrec.const 0)
lemma mG{α:Type*}[Primcodable α]{R r:α→ℕ}{a:α→eN}{b:α→Bool}
  (hR:Primrec R)(ha:Primrec a)(hb:Primrec b)(hr:Primrec r):
  Primrec fun x=>kN (R x) (a x) (b x) (r x):=by
 have h1:Primrec fun x=>(a x).2.2.1:=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha))
 have h2:Primrec fun x=>(a x).2.2.2:=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
 exact Primrec.ite
  ((Primrec.eq.comp hb (Primrec.const true)).and
    ((Primrec.nat_lt.comp h1 (Primrec.const 2)).and (Primrec.eq.comp h2 hr)))
  (Primrec.nat_add.comp hR (Primrec.const 2)) (Primrec.nat_add.comp hr (Primrec.const 2))
lemma jP{α:Type*}[Primcodable α]{R:α→ℕ}{a:α→eN}(hR:Primrec R)
  (ha:Primrec a):Primrec fun x=>iQ (R x) (a x):=by
 have h1:Primrec fun x=>(a x).2.2.1:=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ha))
 have h2:Primrec fun x=>(a x).2.2.2+2:=
  Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha)))
   (Primrec.const 2)
 have h3:Primrec fun x=>R x+2:=Primrec.nat_add.comp hR (Primrec.const 2)
 exact Primrec.ite (Primrec.eq.comp h1 (Primrec.const 0))
  (Primrec.list_cons.comp (h2.pair h3) (Primrec.const []))
  (Primrec.ite (Primrec.eq.comp h1 (Primrec.const 1))
    (Primrec.list_cons.comp (h3.pair h2) (Primrec.const [])) (Primrec.const []))
abbrev aU:Type:=ℕ×ℕ×ℕ×eN×eN×List ℕ×List ℕ
abbrev aU.R (c:aU):ℕ:=c.1
abbrev aU.aK (c:aU):ℕ:=c.2.1
abbrev aU.aR (c:aU):ℕ:=c.2.2.1
abbrev aU.a₁ (c:aU):eN:=c.2.2.2.1
abbrev aU.a₂ (c:aU):eN:=c.2.2.2.2.1
abbrev aU.gu (c:aU):List ℕ:=c.2.2.2.2.2.1
abbrev aU.gv (c:aU):List ℕ:=c.2.2.2.2.2.2
lemma eZ:
  Primrec aU.R∧Primrec aU.aK∧Primrec aU.aR∧Primrec aU.a₁∧
   Primrec aU.a₂∧Primrec aU.gu∧Primrec aU.gv:=by
 have h1:Primrec fun c:aU=>c.2:=Primrec.snd
 have h2:Primrec fun c:aU=>c.2.2:=Primrec.snd.comp h1
 have h3:Primrec fun c:aU=>c.2.2.2:=Primrec.snd.comp h2
 have h4:Primrec fun c:aU=>c.2.2.2.2:=Primrec.snd.comp h3
 have h5:Primrec fun c:aU=>c.2.2.2.2.2:=Primrec.snd.comp h4
 exact⟨Primrec.fst,Primrec.fst.comp h1,Primrec.fst.comp h2,Primrec.fst.comp h3,
  Primrec.fst.comp h4,Primrec.fst.comp h5,Primrec.snd.comp h5⟩
lemma mn:Primrec fun c:aU=>
  bK (fun p=>bK (fun q=>(aj c.gu p==aj c.gv q)&&
   !(jm c.R c.a₁ p==jm c.R c.a₂ q)) (List.range (dz c.R c.a₂)))
   (List.range (dz c.R c.a₁)):=by
 obtain⟨hR,_,_,jF,j6,kQ,kR⟩:=eZ
 refine bo (Primrec.list_range.comp (fo hR jF)) ?_
 refine bo (Primrec.list_range.comp
  (fo (hR.comp Primrec.fst) (j6.comp Primrec.fst))) ?_
 have hc:Primrec fun y:(aU×ℕ)×ℕ=>y.1.1:=Primrec.fst.comp Primrec.fst
 have hp:Primrec fun y:(aU×ℕ)×ℕ=>y.1.2:=Primrec.snd.comp Primrec.fst
 exact Primrec.and.comp
  (Primrec.beq.comp (aG.comp (kQ.comp hc) hp)
    (aG.comp (kR.comp hc) Primrec.snd))
  (Primrec.not.comp (Primrec.beq.comp (lT (hR.comp hc) (jF.comp hc) hp)
    (lT (hR.comp hc) (j6.comp hc) Primrec.snd)))
lemma mo:Primrec fun c:aU=>
  bK (fun fe => bK (fun fA =>
   (aj c.gu (iL fe)==aj c.gv (iL fA))&&
   (!(jE c.a₁ fe == jE c.a₂ fA) ||
      bK (fun r=> !(aj c.gu (kN c.R c.a₁ fe r)==
       aj c.gv (kN c.R c.a₂ fA r))) (List.range c.R))) [false,true])
   [false,true]:=by
 obtain⟨hR,_,_,jF,j6,kQ,kR⟩:=eZ
 refine bo (Primrec.const [false,true]) ?_
 refine bo (Primrec.const [false,true]) ?_
 have hc:Primrec fun y:(aU×Bool)×Bool=>y.1.1:=Primrec.fst.comp Primrec.fst
 have xR:Primrec fun y:(aU×Bool)×Bool=>y.1.2:=Primrec.snd.comp Primrec.fst
 refine Primrec.and.comp
  (Primrec.beq.comp (aG.comp (kQ.comp hc) (lU xR))
    (aG.comp (kR.comp hc) (lU Primrec.snd)))
  (Primrec.or.comp
    (Primrec.not.comp (Primrec.beq.comp (kP (jF.comp hc) xR)
      (kP (j6.comp hc) Primrec.snd))) ?_)
 refine bo (Primrec.list_range.comp (hR.comp hc)) ?_
 have mL:Primrec fun y:((aU×Bool)×Bool)×ℕ=>y.1.1.1:=
  hc.comp Primrec.fst
 have B4:Primrec fun y:((aU×Bool)×Bool)×ℕ=>y.1.1.2:=
  xR.comp Primrec.fst
 have B5:Primrec fun y:((aU×Bool)×Bool)×ℕ=>y.1.2:=
  Primrec.snd.comp Primrec.fst
 exact Primrec.not.comp (Primrec.beq.comp
  (aG.comp (kQ.comp mL)
    (mG (hR.comp mL) (jF.comp mL) B4 Primrec.snd))
  (aG.comp (kR.comp mL)
    (mG (hR.comp mL) (j6.comp mL) B5 Primrec.snd)))
lemma k9:Primrec fun c:aU=>
  (aj c.gu 0==aj c.gv 0)&&
  (!(c.aK==c.aR) ||
    bK (fun p=>decide (p<dz c.R c.a₂)&&
      !(aj c.gu p==aj c.gv p)) (List.range (dz c.R c.a₁))):=by
 obtain⟨hR,g0,iF,jF,j6,kQ,kR⟩:=eZ
 refine Primrec.and.comp
  (Primrec.beq.comp (aG.comp kQ (Primrec.const 0))
    (aG.comp kR (Primrec.const 0)))
  (Primrec.or.comp (Primrec.not.comp (Primrec.beq.comp g0 iF)) ?_)
 refine bo (Primrec.list_range.comp (fo hR jF)) ?_
 exact Primrec.and.comp
  (Primrec.nat_lt.comp Primrec.snd
    (fo (hR.comp Primrec.fst) (j6.comp Primrec.fst))).decide
  (Primrec.not.comp (Primrec.beq.comp
    (aG.comp (kQ.comp Primrec.fst) Primrec.snd)
    (aG.comp (kR.comp Primrec.fst) Primrec.snd)))
lemma mq:Primrec fun c:aU=>
  (c.a₁.2.2.2==c.a₂.2.2.2)&&bK (fun s=>bK (fun t=>
    !((aj c.gu s.1 == aj c.gv t.1) ==
      (aj c.gu s.2==aj c.gv t.2))) (iQ c.R c.a₂)) (iQ c.R c.a₁):=by
 obtain⟨hR,_,_,jF,j6,kQ,kR⟩:=eZ
 have qX:∀{a:aU→eN},Primrec a→Primrec fun c=>(a c).2.2.2:=fun ha=>
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
 refine Primrec.and.comp (Primrec.beq.comp (qX jF) (qX j6)) ?_
 refine bo (jP hR jF) ?_
 refine bo (jP (hR.comp Primrec.fst) (j6.comp Primrec.fst)) ?_
 have hc:Primrec fun y:(aU×ℕ×ℕ)×ℕ×ℕ=>y.1.1:=Primrec.fst.comp Primrec.fst
 have hs:Primrec fun y:(aU×ℕ×ℕ)×ℕ×ℕ=>y.1.2:=Primrec.snd.comp Primrec.fst
 exact Primrec.not.comp (Primrec.beq.comp
  (Primrec.beq.comp (aG.comp (kQ.comp hc) (Primrec.fst.comp hs))
    (aG.comp (kR.comp hc) (Primrec.fst.comp Primrec.snd)))
  (Primrec.beq.comp (aG.comp (kQ.comp hc) (Primrec.snd.comp hs))
    (aG.comp (kR.comp hc) (Primrec.snd.comp Primrec.snd))))
lemma mr:Primrec fun c:aU=>
  (c.a₁.2.2.1==2)&&(c.a₁.2.2.2==c.a₂.2.2.2)&&
  bK (fun t=>aj c.gu (c.a₁.2.2.2+2)==aj c.gv t.2)
   (iQ c.R c.a₂):=by
 obtain⟨hR,_,_,jF,j6,kQ,kR⟩:=eZ
 have qX:∀{a:aU→eN},Primrec a→Primrec fun c=>(a c).2.2.2:=fun ha=>
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ha))
 have m7:Primrec fun c:aU=>c.a₁.2.2.1:=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp jF))
 refine Primrec.and.comp (Primrec.and.comp (Primrec.beq.comp m7 (Primrec.const 2))
  (Primrec.beq.comp (qX jF) (qX j6))) ?_
 refine bo (jP hR j6) ?_
 exact Primrec.beq.comp
  (aG.comp (kQ.comp Primrec.fst)
    (Primrec.nat_add.comp ((qX jF).comp Primrec.fst) (Primrec.const 2)))
  (aG.comp (kR.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
lemma qw:
  Primrec fun c:aU=>oj c.R c.aK c.aR c.a₁ c.a₂ c.gu c.gv:=
 Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp mn
  mo) k9) mq) mr
abbrev fQ:Type:=((dh×ℕ)×ℕ)×List ℕ
lemma gd:
  Primrec (fun z:fQ=>z.1.1.1)∧Primrec (fun z:fQ=>z.1.1.2)∧
   Primrec (fun z:fQ=>z.1.2)∧Primrec (fun z:fQ=>z.2):=by
 have h1:Primrec fun z:fQ=>z.1:=Primrec.fst
 have h2:Primrec fun z:fQ=>z.1.1:=Primrec.fst.comp h1
 exact⟨Primrec.fst.comp h2,Primrec.snd.comp h2,Primrec.snd.comp h1,Primrec.snd⟩
lemma j7:
  Primrec fun z:fQ=>width z.1.1.1 z.1.1.2+gR (width z.1.1.1 z.1.1.2) z.2:=by
 obtain⟨hx,g0,_,hl⟩:=gd
 have hw:=f7 hx g0
 exact Primrec.nat_add.comp hw (qW hw hl)
lemma mH{α:Type*}[Primcodable α]{x:α→dh}{j:α→ℕ}
  (hx:Primrec x)(hj:Primrec j):Primrec fun a=>lS (x a) (j a):=
 (Primrec.list_getD (0,0,0,0)).comp (Primrec.snd.comp (Primrec.snd.comp hx)) hj
lemma mv{α:Type*}[Primcodable α]{g:α→aU}(hg:Primrec g):
  Primrec fun a=>oj (g a).R (g a).aK (g a).aR (g a).a₁ (g a).a₂ (g a).gu (g a).gv:=
 qw.comp hg
lemma om:Primrec fun z:fQ=>
  kp (bs z.1.1.1)
   (width z.1.1.1 z.1.1.2+gR (width z.1.1.1 z.1.1.2) z.2) (z.1.2,z.2):=by
 obtain⟨hx,_,iF,hl⟩:=gd
 exact lI (kO.comp hx) j7 (iF.pair hl)
lemma nN:Primrec fun z:fQ=>
  oj z.1.1.1.2.1 z.1.1.2 z.1.2 (lS z.1.1.1 z.1.1.2) (lS z.1.1.1 z.1.2)
   (List.range (width z.1.1.1 z.1.1.2)) z.2:=by
 obtain⟨hx,g0,iF,hl⟩:=gd
 have ky:=Primrec.list_range.comp (f7 hx g0)
 have hR:Primrec fun z:fQ=>z.1.1.1.2.1:=
  Primrec.fst.comp (Primrec.snd.comp hx)
 have zs:Primrec fun z:fQ=>
   ((z.1.1.1.2.1, z.1.1.2, z.1.2, lS z.1.1.1 z.1.1.2,
     lS z.1.1.1 z.1.2,List.range (width z.1.1.1 z.1.1.2),z.2):aU):=
  hR.pair (g0.pair (iF.pair ((mH hx g0).pair
   ((mH hx iF).pair (ky.pair hl)))))
 have h:=mv zs
 exact h
lemma mZ:
  Primrec fun z:fQ=>fc z.1.1.1 z.1.1.2 z.1.2 z.2:=
 Primrec.and.comp om nN
lemma la:
  Primrec fun z:fQ=>aO z.1.1.1 z.1.1.2 z.1.2 z.2:=by
 obtain⟨hx,g0,iF,hl⟩:=gd
 have ky:=Primrec.list_range.comp (f7 hx g0)
 exact j7.pair (Primrec.list_cons.comp (g0.pair ky)
  (Primrec.list_cons.comp (iF.pair hl) (Primrec.const [])))
lemma lV:Primrec dH:=by
 have gC:Primrec fun x:dh=>x.2.2.length:=
  Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
 refine Primrec.list_flatMap (Primrec.list_range.comp gC) ?_
 refine Primrec.list_flatMap (Primrec.list_range.comp (gC.comp Primrec.fst)) ?_
 have hx:Primrec fun y:(dh×ℕ)×ℕ=>y.1.1:=Primrec.fst.comp Primrec.fst
 have g0:Primrec fun y:(dh×ℕ)×ℕ=>y.1.2:=Primrec.snd.comp Primrec.fst
 have vY:=f7 hx g0
 have uB:=f7 hx (Primrec.snd (α:=dh×ℕ) (β:=ℕ))
 refine Primrec.list_flatMap (jZ.comp (Primrec.nat_add.comp vY uB) uB) ?_
 exact(Primrec.cond mZ
  (Primrec.list_cons.comp la (Primrec.const []))
  (Primrec.const [])).to₂
lemma h8{x:dh}{A:aD}:
  A∈dH x↔∃aK<x.2.2.length,∃aR<x.2.2.length,∃l:List ℕ,
   l.length=width x aR∧(∀v∈l,v<width x aK+width x aR)∧
   fc x aK aR l=true∧A=aO x aK aR l:=by
 simp only[dH,List.mem_flatMap,List.mem_range,nb]
 have h:∀aK aR l,A∈(bif fc x aK aR l then[aO x aK aR l]else[])↔
   fc x aK aR l=true∧A=aO x aK aR l:=by
  intro aK aR l
  cases fc x aK aR l<;>simp
 simp only[h,and_assoc]
lemma tM(r:ℕ)(l:List ℕ):gR r l=(l.filter fun v=>decide (r≤v)).length:=by
 unfold gR
 congr 1
 induction l with
 | nil=>rfl
 | cons a l ih=>
  rw[List.flatMap_cons,ih]
  by_cases h:r≤a<;>simp[h]
lemma sy{r v:ℕ}{l:List ℕ}(hn:l.Nodup)(ef:∀u∈l,u<r+gR r l)
  (hr:r≤v)(hv:v<r+gR r l):v∈l:=by
 have kV:(l.filter fun u=>decide (r≤u)).toFinset⊆Finset.Ico r (r+gR r l):=by
  intro u hu
  rw[List.mem_toFinset,List.mem_filter,decide_eq_true_eq]at hu
  exact Finset.mem_Ico.mpr ⟨hu.2,ef u hu.1⟩
 have bY:=Finset.eq_of_subset_of_card_le kV (by
  rw[Nat.card_Ico,List.toFinset_card_of_nodup (hn.filter _),←tM]
  omega)
 have:v∈(l.filter fun u=>decide (r≤u)).toFinset:=by
  rw[bY]
  exact Finset.mem_Ico.mpr ⟨hr,hv⟩
 rw[List.mem_toFinset,List.mem_filter]at this
 exact this.1
def gV{V:Type*}{n:ℕ}(h:0<n)(t:Fin n→V)(k:ℕ):V:=t ⟨k% n,Nat.mod_lt _ h⟩
lemma gn{V:Type*}{n k:ℕ}(h:0<n)(t:Fin n→V)(hk:k<n):
  gV h t k=t ⟨k,hk⟩:=
 congrArg t (Fin.ext (Nat.mod_eq_of_lt hk))
section zt
variable(M:ai)
def fk(j:Fin M.ak.length):eN:=
 ((M.ak[j.1]).fC.1, (M.ak[j.1]).q3.1, (M.ak[j.1]).op.aJ.1,
   (M.ak[j.1]).op.aJ.2)
lemma ia:M.aJ.2.2.length=M.ak.length:=by
 simp[ai.aJ]
lemma ib(j:Fin M.ak.length):lS M.aJ j.1=fk M j:=by
 simp[lS,fk,ai.aJ,List.getD_eq_getElem?_getD]
lemma ew(j:Fin M.ak.length):hX M.ah (fk M j):=by
 unfold hX fk
 cases (M.ak[j.1]).op<;>simp[aA.aJ]
lemma fH(j:Fin M.ak.length):dz M.ah (fk M j)=an M j:=by
 unfold dz an fk
 cases (M.ak[j.1]).op<;>simp[aA.aJ,aA.cO]
lemma dG(j:Fin M.ak.length):width M.aJ j.1=an M j:=by
 unfold width
 rw[ib]
 exact fH M j
lemma di(j:Fin M.ak.length):0<an M j:=
 lt_of_lt_of_le Nat.two_pos (iH M j)
lemma oH(j:Fin M.ak.length)(k:Fin (an M j)):
  jm M.ah (fk M j) k.1=(cy M j k).elim 0 fun r=>r.1+1:=by
 unfold jm cy
 by_cases h0:k.1<2
 ·rw[if_pos h0,dif_pos h0]
  rfl
 ·rw[if_neg h0,dif_neg h0]
  by_cases h1:k.1<M.ah+2
  ·rw[if_pos h1,dif_pos h1]
   simp only[Option.elim]
   omega
  ·rw[if_neg h1,dif_neg h1]
   have hd:=el h1
   unfold fk
   cases h:(M.ak[j.1]).op<;>simp[h,aA.cO]at hd<;>
    simp[aA.aJ,aA.c7]
lemma jn(aK aR:Fin M.ak.length)(ir:Fin (an M aK))
  (g5:Fin (an M aR)):
  jm M.ah (fk M aK) ir.1=jm M.ah (fk M aR) g5.1↔
   cy M aK ir=cy M aR g5:=by
 rw[oH,oH]
 cases cy M aK ir<;>cases cy M aR g5<;>simp[Fin.val_inj]
lemma i6(j:Fin M.ak.length)(b:Bool):
  jE (fk M j) b=(gp M j b).1:=by
 cases b<;>rfl
lemma jG(j:Fin M.ak.length)(b:Bool):iL b=(iS M j b).1:=by
 cases b<;>rfl
lemma kA(j:Fin M.ak.length)(b:Bool)(r:Fin M.ah):
  kN M.ah (fk M j) b r.1=(cR M j b r).1:=by
 have je:(bV M j r).1=r.1+2:=Nat.add_comm _ _
 cases b
 ·simp[kN,cR,je]
 ·have h:((fk M j).2.2.1<2∧(fk M j).2.2.2=r.1)↔
    (M.ak[j.1]).op.c7=some r:=by
   unfold fk
   cases h:(M.ak[j.1]).op<;>simp[aA.aJ,aA.c7,Fin.val_inj]
  simp only[kN,true_and,h,cR,ite_true,bI]
  split_ifs
  ·rfl
  ·exact je.symm
lemma jo{j:Fin M.ak.length}{s:ℕ×ℕ}
  (hs:s∈iQ M.ah (fk M j)):
  ∃(r:Fin M.ah) (a b:Fin (an M j)),d4 M j r=some (a,b)∧
   (fk M j).2.2.2=r.1∧s=(a.1,b.1):=by
 have je:∀r,(bV M j r).1=r.1+2:=fun r=>Nat.add_comm _ _
 have js:∀r,(M.ak[j.1]).op.c7=some r→
   (bI M j r).1=M.ah+2:=by
  intro r h
  rw[bI,dif_pos h]
 unfold iQ fk at hs
 unfold d4 fk
 cases h:(M.ak[j.1]).op with
 | d2 r=>
  simp[h,aA.aJ]at hs
  subst hs
  refine⟨r,_,_,if_pos rfl,rfl, ?_⟩
  rw[je,js r (by rw[h];rfl)]
 | gg r=>
  simp[h,aA.aJ]at hs
  subst hs
  refine⟨r,_,_,if_pos rfl,rfl, ?_⟩
  rw[je,js r (by rw[h];rfl)]
 | aY r=>simp[h,aA.aJ]at hs
 | d0=>simp[h,aA.aJ]at hs
lemma dO{j:Fin M.ak.length}{r:Fin M.ah}
  {a b:Fin (an M j)}(h:d4 M j r=some (a,b)):
  (a.1,b.1)∈iQ M.ah (fk M j)∧(fk M j).2.2.2=r.1:=by
 have je:∀r,(bV M j r).1=r.1+2:=fun r=>Nat.add_comm _ _
 have js:∀r,(M.ak[j.1]).op.c7=some r→
   (bI M j r).1=M.ah+2:=by
  intro r h
  rw[bI,dif_pos h]
 unfold d4 at h
 unfold iQ fk
 cases fp:(M.ak[j.1]).op with
 | d2 r'=>
  simp[fp]at h
  obtain⟨rfl,rfl,rfl⟩:=h
  simp[aA.aJ,je,js r' (by rw[fp];rfl)]
 | gg r'=>
  simp[fp]at h
  obtain⟨rfl,rfl,rfl⟩:=h
  simp[aA.aJ,je,js r' (by rw[fp];rfl)]
 | aY r'=>simp[fp]at h
 | d0=>simp[fp]at h
lemma qx{j:Fin M.ak.length}{r:Fin M.ah}{a:Fin (an M j)}
  (h:g4 M j r=some a):
  (fk M j).2.2.1=2∧(fk M j).2.2.2=r.1∧a.1=r.1+2:=by
 unfold g4 at h
 unfold fk
 cases fp:(M.ak[j.1]).op<;>simp[fp]at h
 obtain⟨rfl,rfl⟩:=h
 exact⟨rfl,rfl,Nat.add_comm _ _⟩
lemma nO{j:Fin M.ak.length}(h:(fk M j).2.2.1=2):
  ∃(r:Fin M.ah) (a:Fin (an M j)),g4 M j r=some a∧
   (fk M j).2.2.2=r.1∧a.1=r.1+2:=by
 unfold fk at h⊢
 unfold g4
 cases fp:(M.ak[j.1]).op with
 | d2 r=>simp[fp,aA.aJ]at h
 | gg r=>simp[fp,aA.aJ]at h
 | aY r=>exact⟨r,_,if_pos rfl,rfl,Nat.add_comm _ _⟩
 | d0=>simp[fp,aA.aJ]at h
def ro{V:Type*}(S:a7 M V):Prop:=
 ∀(aK aR:Fin M.ak.length) (aE:Fin (an M aK)→V)
  (a2:Fin (an M aR)→V),S.dr aK aE→S.dr aR a2→
  ¬nM M.ah aK.1 aR.1 (fk M aK) (fk M aR)
     (gV (di M aK) aE) (gV (di M aR) a2)
lemma j8{V:Type*}{S:a7 M V}(h:ds.ea M S):
  ro M S:=by
 intro aK aR aE a2 dt c3 c
 obtain⟨m7,xS,zu,qX⟩:=h
 have nP:∀p,p<dz M.ah (fk M aK)→p<an M aK:=fun p hp=>by
  rwa[fH]at hp
 have Ae:∀p,p<dz M.ah (fk M aR)→p<an M aR:=fun p hp=>by
  rwa[fH]at hp
 have dZ:∀k:Fin (an M aK),gV (di M aK) aE k.1=aE k:=
  fun k=>gn _ _ k.2
 have gG:∀k:Fin (an M aR),gV (di M aR) a2 k.1=a2 k:=
  fun k=>gn _ _ k.2
 rcases c with⟨p,hp,q,hq,he,dj⟩ | ⟨fe,fA,ht,hd⟩ | ⟨h0,hd⟩ | ⟨hr,s,hs,t,ht,hd⟩ |
  ⟨hk,hr,t,ht,he⟩
 ·rw[dZ ⟨p,nP p hp⟩,gG ⟨q,Ae q hq⟩]at he
  exact dj ((jn M aK aR ⟨p,nP p hp⟩ ⟨q,Ae q hq⟩).mpr
   (m7 aK aR aE a2 _ _ dt c3 he))
 ·rw[jG M aK fe,dZ]at ht
  rw[jG M aR fA,gG]at ht
  obtain⟨B6,Ep⟩:=xS aK aR aE a2 fe fA dt c3 ht
  rcases hd with hd | ⟨r,hr,hd⟩
  ·rw[i6,i6]at hd
   exact hd (congrArg Fin.val B6)
  ·apply hd
   rw[kA M aK fe ⟨r,hr⟩,dZ,kA M aR fA ⟨r,hr⟩,gG]
   exact Ep ⟨r,hr⟩
 ·have j5:=dZ (bq M aK)
  have kz:=gG (bq M aR)
  change gV _ aE 0=aE (bq M aK)at j5
  change gV _ a2 0=a2 (bq M aR)at kz
  rw[j5,kz]at h0
  obtain⟨hj,bY⟩:=zu aK aR aE a2 dt c3 h0
  subst hj
  rcases hd with hd | ⟨p,hp,_,hd⟩
  ·exact hd rfl
  ·apply hd
   rw[dZ ⟨p,nP p hp⟩,gG ⟨p,nP p hp⟩]
   exact bY _
 ·obtain⟨r,a,b,fL,jw,rfl⟩:=jo M hs
  obtain⟨r',a',b',qU,jV,rfl⟩:=jo M ht
  have sC:r=r':=Fin.ext (by omega)
  subst sC
  have mX:S.eP r (aE a) (aE b):=⟨aK,aE,a,b,dt,fL,rfl,rfl⟩
  have k8:S.eP r (a2 a') (a2 b'):=⟨aR,a2,a',b',c3,qU,rfl,rfl⟩
  apply hd
  change gV _ aE a.1=gV _ a2 a'.1↔gV _ aE b.1=gV _ a2 b'.1
  rw[dZ,dZ,gG,gG]
  constructor
  ·intro e
   rw[←e]at k8
   exact(qX r).1 _ _ _ mX k8
  ·intro e
   rw[←e]at k8
   exact(qX r).2.1 _ _ _ mX k8
 ·obtain⟨r,a,ha,jw,F8⟩:=nO M hk
  obtain⟨r',a',b',qU,jV,rfl⟩:=jo M ht
  have sC:r=r':=Fin.ext (by omega)
  subst sC
  have mX:S.ju r (aE a):=⟨aK,aE,a,dt,ha,rfl⟩
  have k8:S.eP r (a2 a') (a2 b'):=⟨aR,a2,a',b',c3,qU,rfl,rfl⟩
  rw[jw,←F8,dZ]at he
  change aE a=gV _ a2 b'.1 at he
  rw[gG]at he
  rw[←he]at k8
  exact(qX r).2.2 _ _ mX k8
lemma j9{V:Type*}{S:a7 M V}(h:ro M S):
  ds.ea M S:=by
 have nP:∀(j:Fin M.ak.length) (k:Fin (an M j)),
   k.1<dz M.ah (fk M j):=fun j k=>by
  rw[fH]
  exact k.2
 have sl:∀(j:Fin M.ak.length) (t:Fin (an M j)→V) (k:Fin (an M j)),
   gV (di M j) t k.1=t k:=fun j t k=>gn _ _ k.2
 refine⟨?_, ?_, ?_,fun r=>⟨?_, ?_, ?_⟩⟩
 ·intro aK aR aE a2 ir g5 dt c3 he
  by_contra dj
  refine h aK aR aE a2 dt c3 (Or.inl ⟨ir.1,nP aK ir,g5.1,nP aR g5, ?_,fun e=> ?_⟩)
  ·rwa[sl,sl]
  ·exact dj ((jn M aK aR ir g5).mp e)
 ·intro aK aR aE a2 fe fA dt c3 he
  have ht:gV (di M aK) aE (iL fe)=
    gV (di M aR) a2 (iL fA):=by
   rw[jG M aK fe,sl,jG M aR fA,sl]
   exact he
  refine⟨?_,fun r=> ?_⟩
  ·by_contra dj
   refine h aK aR aE a2 dt c3 (Or.inr (Or.inl ⟨fe,fA,ht,Or.inl fun e=>dj ?_⟩))
   rw[i6,i6]at e
   exact Fin.ext e
  ·by_contra dj
   refine h aK aR aE a2 dt c3
    (Or.inr (Or.inl ⟨fe,fA,ht,Or.inr ⟨r.1,r.2,fun e=>dj ?_⟩⟩))
   rwa[kA,sl,kA,sl]at e
 ·intro aK aR aE a2 dt c3 he
  have h0:gV (di M aK) aE 0=gV (di M aR) a2 0:=by
   have j5:=sl aK aE (bq M aK)
   have kz:=sl aR a2 (bq M aR)
   change gV _ aE 0=aE (bq M aK)at j5
   change gV _ a2 0=a2 (bq M aR)at kz
   rw[j5,kz]
   exact he
  have hj:aK=aR:=by
   by_contra dj
   exact h aK aR aE a2 dt c3
    (Or.inr (Or.inr (Or.inl ⟨h0,Or.inl fun e=>dj (Fin.ext e)⟩)))
  subst hj
  refine⟨rfl,fun k=> ?_⟩
  by_contra dj
  refine h aK aK aE a2 dt c3
   (Or.inr (Or.inr (Or.inl ⟨h0,Or.inr ⟨k.1,nP aK k,nP aK k,fun e=>dj ?_⟩⟩)))
  rwa[sl,sl]at e
 ·rintro x l6 l7 ⟨aK,aE,a,b,dt,fL,rfl,rfl⟩ ⟨aR,a2,a',b',c3,qU,hx,rfl⟩
  obtain⟨rF,dI⟩:=dO M fL
  obtain⟨ma,ey⟩:=dO M qU
  by_contra dj
  refine h aK aR aE a2 dt c3
   (Or.inr (Or.inr (Or.inr (Or.inl ⟨dI.trans ey.symm,_,rF,_,ma,fun e=>dj ?_⟩))))
  change gV _ aE a.1=gV _ a2 a'.1↔gV _ aE b.1=gV _ a2 b'.1 at e
  rw[sl,sl,sl,sl]at e
  exact e.mp hx.symm
 ·rintro f2 gw y ⟨aK,aE,a,b,dt,fL,rfl,rfl⟩ ⟨aR,a2,a',b',c3,qU,rfl,hy⟩
  obtain⟨rF,dI⟩:=dO M fL
  obtain⟨ma,ey⟩:=dO M qU
  by_contra dj
  refine h aK aR aE a2 dt c3
   (Or.inr (Or.inr (Or.inr (Or.inl ⟨dI.trans ey.symm,_,rF,_,ma,fun e=>dj ?_⟩))))
  change gV _ aE a.1=gV _ a2 a'.1↔gV _ aE b.1=gV _ a2 b'.1 at e
  rw[sl,sl,sl,sl]at e
  exact e.mpr hy.symm
 ·rintro x y ⟨aK,aE,a,dt,ha,rfl⟩ ⟨aR,a2,a',b',c3,qU,rfl,hy⟩
  obtain⟨ir,dI,av⟩:=qx M ha
  obtain⟨ma,ey⟩:=dO M qU
  refine h aK aR aE a2 dt c3
   (Or.inr (Or.inr (Or.inr (Or.inr ⟨ir,dI.trans ey.symm,_,ma, ?_⟩))))
  rw[dI,←av,sl]
  change aE a=gV _ a2 b'.1
  rw[sl]
  exact hy.symm
def index(j:Fin M.ak.length):Fin (bs M.aJ).length:=
 ⟨j.1,by simp[bs,ia]⟩
def l4(i:Fin (bs M.aJ).length):Fin M.ak.length:=
 ⟨i.1,by
   have h:=i.2
   simpa[bs,ia]using h⟩
lemma db(i:Fin (bs M.aJ).length):
  (bs M.aJ).get i=an M (l4 M i):=by
 rw[←dG,List.get_eq_getElem]
 have h:i.1<M.aJ.2.2.length:=by
  have:=i.2
  simpa[bs]using this
 simp only[bs,List.getElem_map,width,lS,l4,List.getD_eq_getElem?_getD,
  List.getElem?_eq_getElem h,Option.getD_some]
def jq{V:Type*}(Z:a8 (bs M.aJ) V):a7 M V where
 dr j t:=(fun k=>t (k.cast (db M (index M j))))∈Z.rel (index M j)
 inj j t h:=by
  intro a b e
  have:=Z.lF (index M j) _ h
   (a₁:=a.cast (db M (index M j)).symm)
   (a₂:=b.cast (db M (index M j)).symm) e
  have h':=congrArg Fin.val this
  exact Fin.ext h'
def tN{V:Type*}(S:a7 M V):a8 (bs M.aJ) V where
 rel i:={z | S.dr (l4 M i) fun k=>z (k.cast (db M i).symm)}
 lF i z h:=by
  intro a b e
  have:=S.inj _ _ h (a₁:=a.cast (db M i)) (a₂:=b.cast (db M i)) e
  have h':=congrArg Fin.val this
  exact Fin.ext h'
lemma jH{V:Type*}(S:a7 M V):jq M (tN M S)=S:=by
 cases S
 rfl
lemma oI{V:Type*}(Z:a8 (bs M.aJ) V)
  (i:Fin (bs M.aJ).length)(z:Fin ((bs M.aJ).get i)→V):
  z∈Z.rel i↔(jq M Z).dr (l4 M i) fun k=>z (k.cast (db M i).symm):=by
 rfl
lemma vu{V W:Type*}{S:a7 M V}{Z:a8 (bs M.aJ) W}
  (e:eo M S (jq M Z)):(tN M S).lG Z:=
 ⟨e,e.toEmbedding.injective,fun i z hz=>by
   rw[oI]
   exact e.f8 _ _ hz⟩
lemma mw{V W:Type*}{Y:a8 (bs M.aJ) V}
  {Z:a8 (bs M.aJ) W}(h:Y.lG Z):
  Nonempty (eo M (jq M Y) (jq M Z)):=by
 obtain⟨f,hf,hm⟩:=h
 exact⟨⟨⟨f,hf⟩,fun j t ht=>hm _ _ ht⟩⟩
lemma g1{V:Type*}{Z:a8 (bs M.aJ) V}
  (hZ:aw.ko (dH M.aJ) Z):ds.ea M (jq M Z):=by
 classical
 apply j9
 intro aK aR aE a2 dt c3 c
 have gh:(List.ofFn aE).Nodup:=List.nodup_ofFn.mpr ((jq M Z).inj _ _ dt)
 have ix:(List.ofFn a2).Nodup:=List.nodup_ofFn.mpr ((jq M Z).inj _ _ c3)
 obtain⟨Af,qA⟩:∃e,e=(List.ofFn a2).filter fun v=>decide (v∉List.ofFn aE):=
  ⟨_,rfl⟩
 obtain⟨w,hw⟩:∃w,w=List.ofFn aE++Af:=⟨_,rfl⟩
 have nw:w.Nodup:=by
  rw[hw,List.nodup_append']
  refine⟨gh,qA▸ix.filter _,fun a ha hb=> ?_⟩
  rw[qA,List.mem_filter,decide_eq_true_eq]at hb
  exact hb.2 ha
 have ux:∀v∈List.ofFn a2,v∈w:=by
  intro v hv
  rw[hw,List.mem_append]
  by_cases h:v∈List.ofFn aE
  ·exact Or.inl h
  ·exact Or.inr (by rw[qA,List.mem_filter,decide_eq_true_eq];exact⟨hv,h⟩)
 obtain⟨l,hl⟩:∃l,l=(List.ofFn a2).map fun v=>w.idxOf v:=⟨_,rfl⟩
 have cb:l.length=an M aR:=by simp[hl]
 have Gk:∀(k:ℕ) (hk:k<an M aR),l[k]'(by omega)=w.idxOf (a2 ⟨k,hk⟩):=by
  intro k hk
  simp[hl]
 have nl:l.Nodup:=by
  rw[hl]
  refine ix.map_on fun a ha b _ e=> ?_
  exact(List.idxOf_inj (ux a ha)).mp e
 have B7:gR (an M aK) l=Af.length:=by
  have BX:∀v∈List.ofFn a2,
    decide (an M aK≤w.idxOf v)=decide (v∉List.ofFn aE):=by
   intro v _
   rw[decide_eq_decide,hw,List.idxOf_append]
   split_ifs with h
   ·have:=List.idxOf_lt_length_iff.mpr h
    rw[List.length_ofFn]at this
    exact⟨fun h'=>absurd h' (by omega),fun h'=>absurd h h'⟩
   ·exact⟨fun _=>h,fun _=>by rw[List.length_ofFn];omega⟩
  rw[tM,hl,List.filter_map,List.length_map,qA]
  exact congrArg List.length (List.filter_congr BX)
 have Er:w.length=an M aK+gR (an M aK) l:=by
  rw[B7,hw,List.length_append,List.length_ofFn]
 have Ag:∀v∈l,v<w.length:=by
  intro v hv
  rw[hl,List.mem_map]at hv
  obtain⟨u,hu,rfl⟩:=hv
  exact List.idxOf_lt_length_iff.mpr (ux u hu)
 have IC:w.length≤an M aK+an M aR:=by
  rw[hw,List.length_append,List.length_ofFn,qA]
  exact Nat.add_le_add_left (le_trans (List.length_filter_le _ _) (by simp)) _
 have xT:∀(k:ℕ) (hk:k<an M aK),w[k]? =some (aE ⟨k,hk⟩):=by
  intro k hk
  rw[hw,List.getElem?_append_left (by simpa using hk),
   List.getElem?_eq_getElem (by simpa using hk),List.getElem_ofFn]
 have xU:∀(k:ℕ) (hk:k<an M aR),
   w[l[k]'(by omega)]? =some (a2 ⟨k,hk⟩):=by
  intro k hk
  have hm:a2 ⟨k,hk⟩∈w:=ux _ (by rw[List.mem_ofFn];exact⟨_,rfl⟩)
  rw[Gk k hk,List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hm),
   List.getElem_idxOf]
 have dI:∀(k:ℕ),k<an M aK→aj (List.range (an M aK)) k=k:=by
  intro k hk
  simp[aj,hk]
 have ey:∀(k:ℕ) (hk:k<an M aR),aj l k=l[k]'(by omega):=by
  intro k hk
  simp[aj,cb,hk]
 have hc:nM M.ah aK.1 aR.1 (fk M aK) (fk M aR)
   (aj (List.range (an M aK))) (aj l):=by
  refine nM.congr (ew M aK) (ew M aR) (fun p hp q hq=> ?_) c
  rw[fH]at hp hq
  rw[gn _ _ hp,gn _ _ hq,dI p hp,ey q hq]
  have ID:l[q]'(by omega)<w.length:=Ag _ (List.getElem_mem _)
  have ET:p<w.length:=by omega
  have mX:=xT p hp
  have k8:=xU q hq
  rw[List.getElem?_eq_getElem ET,Option.some.injEq]at mX
  rw[List.getElem?_eq_getElem ID,Option.some.injEq]at k8
  rw[←mX,←k8]
  exact nw.getElem_inj_iff
 have hA:aO M.aJ aK.1 aR.1 l∈dH M.aJ:=by
  refine h8.mpr ⟨aK.1,by rw[ia];exact aK.2,aR.1,
   by rw[ia];exact aR.2,l,by rw[dG];exact cb,fun v hv=> ?_, ?_,rfl⟩
  ·rw[dG,dG]
   exact lt_of_lt_of_le (Ag v hv) IC
  ·rw[fc,Bool.and_eq_true,kv,mY,dG,ib,ib]
   have iF:aR.1<(bs M.aJ).length:=(index M aR).2
   refine⟨⟨iF, ?_,nl,fun v hv=>Er▸Ag v hv⟩,hc⟩
   rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem iF,Option.getD_some]
   change l.length=(bs M.aJ).get (index M aR)
   rw[db]
   exact cb
 apply hZ _ hA
 have kM:(aO M.aJ aK.1 aR.1 l).1=w.length:=by
  change width M.aJ aK.1+gR (width M.aJ aK.1) l=w.length
  rw[dG,Er]
 refine⟨fun u=>w[u.1]'(kM▸u.2),fun a b e=>Fin.ext (nw.getElem_inj_iff.mp e), ?_⟩
 intro i z hz
 obtain⟨_,hz⟩:=hz
 change(i.1,List.ofFn fun k=>(z k).1)∈
  [(aK.1,List.range (width M.aJ aK.1)),(aR.1,l)]at hz
 rw[dG,List.mem_cons,List.mem_singleton,Prod.mk.injEq,Prod.mk.injEq]at hz
 have case:∀(j:Fin M.ak.length) (t:Fin (an M j)→V),(jq M Z).dr j t→
   i.1=j.1→(∀(k:Fin ((bs M.aJ).get i)) (hk:k.1<an M j),
    w[(z k).1]? =some (t ⟨k.1,hk⟩))→
   (fun u=>w[u.1]'(kM▸u.2))∘z∈Z.rel i:=by
  intro j t ht EW gE
  have hu:l4 M i=j:=Fin.ext EW
  subst hu
  rw[oI]
  have bY:(fun k:Fin (an M (l4 M i))=>
    ((fun u=>w[u.1]'(kM▸u.2))∘z) (k.cast (db M i).symm))=t:=by
   funext k
   have:=gE (k.cast (db M i).symm) k.2
   have ef:(z (k.cast (db M i).symm)).1<w.length:=kM▸(z _).2
   rw[List.getElem?_eq_getElem ef,Option.some.injEq]at this
   exact this
  rw[bY]
  exact ht
 rcases hz with⟨hi,hz⟩ | ⟨hi,hz⟩
 ·refine case aK aE dt hi fun k hk=> ?_
  have:=congrArg (fun m:List ℕ=>m[k.1]?) hz
  simp only[List.getElem?_ofFn,k.2,dite_true,List.getElem?_range hk,Option.some.injEq]
   at this
  rw[this]
  exact xT k.1 hk
 ·refine case aR a2 c3 hi fun k hk=> ?_
  have:=congrArg (fun m:List ℕ=>m[k.1]?) hz
  simp only[List.getElem?_ofFn,k.2,dite_true]at this
  rw[List.getElem?_eq_getElem (show k.1<l.length by omega),Option.some.injEq]at this
  rw[this]
  exact xU k.1 hk
lemma g2{V:Type*}{Z:a8 (bs M.aJ) V}
  (hZ:ds.ea M (jq M Z)):aw.ko (dH M.aJ) Z:=by
 rintro A hA ⟨f,hf,hm⟩
 obtain⟨aK,g0,aR,iF,l,cb,_,Es,rfl⟩:=h8.mp hA
 rw[ia]at g0 iF
 obtain⟨br,rfl⟩:∃i:Fin M.ak.length,i.1=aK:=⟨⟨aK,g0⟩,rfl⟩
 obtain⟨cn,rfl⟩:∃i:Fin M.ak.length,i.1=aR:=⟨⟨aR,iF⟩,rfl⟩
 rw[fc,Bool.and_eq_true,kv,mY,dG,ib,ib]at Es
 obtain⟨⟨_,_,nl,Ag⟩,hc⟩:=Es
 rw[dG]at cb
 have kM:(aO M.aJ br.1 cn.1 l).1=
   an M br+gR (an M br) l:=by
  change width M.aJ br.1+gR (width M.aJ br.1) l=_
  rw[dG]
 have sA:∀(j:Fin M.ak.length) (m:List ℕ) (Aw:m.length=an M j),
   m.Nodup→(∀v∈m,v<an M br+gR (an M br) l)→
   (j.1,m)∈(aO M.aJ br.1 cn.1 l).2→
   ∃t:Fin (an M j)→V,(jq M Z).dr j t∧
    ∀(k:ℕ) (hk:k<an M j),
     ∃h:m[k]'(by omega)<(aO M.aJ br.1 cn.1 l).1,
        t ⟨k,hk⟩=f ⟨m[k]'(by omega),h⟩:=by
  intro j m Aw nm Gl c9
  have ef:∀(k:ℕ) (hk:k<an M j),
    m[k]'(by omega)<(aO M.aJ br.1 cn.1 l).1:=fun k hk=>
   kM▸Gl _ (List.getElem_mem _)
  have xV:(bs M.aJ).get (index M j)=an M j:=db M (index M j)
  let z:Fin ((bs M.aJ).get (index M j))→
    Fin (aO M.aJ br.1 cn.1 l).1:=fun k=>
   ⟨m[k.1]'(by omega),ef k.1 (by omega)⟩
  have hz:z∈((aO M.aJ br.1 cn.1 l).eh (bs M.aJ)).rel
    (index M j):=by
   refine⟨fun a b e=>Fin.ext (nm.getElem_inj_iff.mp (congrArg Fin.val e)), ?_⟩
   have z3:(List.ofFn fun k=>(z k).1)=m:=by
    refine List.ext_getElem (by rw[List.length_ofFn];omega) fun k dt c3=> ?_
    rw[List.getElem_ofFn]
   change(j.1,List.ofFn fun k=>(z k).1)∈(aO M.aJ br.1 cn.1 l).2
   rw[z3]
   exact c9
  refine⟨fun k=>f (z (k.cast xV.symm)),hm _ _ hz,fun k hk=>⟨ef k hk,rfl⟩⟩
 have tO:(aO M.aJ br.1 cn.1 l).2=
   [(br.1,List.range (an M br)),(cn.1,l)]:=by
  change[(br.1,List.range (width M.aJ br.1)),(cn.1,l)]=_
  rw[dG]
 obtain⟨aE,dt,mX⟩:=sA br (List.range (an M br)) List.length_range List.nodup_range
  (fun v hv=>by
    rw[List.mem_range]at hv
    omega) (by rw[tO];exact List.mem_cons_self)
 obtain⟨a2,c3,k8⟩:=sA cn l cb nl Ag
  (by rw[tO];exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
 refine j8 M hZ br cn aE a2 dt c3
  (nM.congr (ew M br) (ew M cn) (fun p hp q hq=> ?_) hc)
 rw[fH]at hp hq
 rw[gn _ _ hp,gn _ _ hq]
 obtain⟨fe,iI⟩:=mX p hp
 obtain⟨fA,iV⟩:=k8 q hq
 have dI:aj (List.range (an M br)) p=p:=by simp[aj,hp]
 have ey:aj l q=l[q]'(by omega):=by simp[aj,cb,hq]
 rw[iI,iV,dI,ey]
 simp only[List.getElem_range]
 constructor
 ·intro e
  exact congrArg f (Fin.ext e)
 ·intro e
  exact congrArg Fin.val (hf e)
lemma kB:
  ∀A∈dH M.aJ,(A.eh (bs M.aJ)).eW.Connected∧
   (A.eh (bs M.aJ)).kn:=by
 intro A hA
 obtain⟨aK,g0,aR,iF,l,cb,_,Es,rfl⟩:=h8.mp hA
 rw[ia]at g0 iF
 obtain⟨br,rfl⟩:∃i:Fin M.ak.length,i.1=aK:=⟨⟨aK,g0⟩,rfl⟩
 obtain⟨cn,rfl⟩:∃i:Fin M.ak.length,i.1=aR:=⟨⟨aR,iF⟩,rfl⟩
 rw[fc,Bool.and_eq_true,kv,mY,dG,ib,ib]at Es
 obtain⟨⟨_,_,nl,Ag⟩,hc⟩:=Es
 rw[dG]at cb
 have kM:(aO M.aJ br.1 cn.1 l).1=
   an M br+gR (an M br) l:=by
  change width M.aJ br.1+gR (width M.aJ br.1) l=_
  rw[dG]
 have tO:(aO M.aJ br.1 cn.1 l).2=
   [(br.1,List.range (an M br)),(cn.1,l)]:=by
  change[(br.1,List.range (width M.aJ br.1)),(cn.1,l)]=_
  rw[dG]
 have B8:=di M br
 have B9:=di M cn
 have block:∀(j:Fin M.ak.length) (m:List ℕ) (Aw:m.length=an M j),
   m.Nodup→(∀v∈m,v<an M br+gR (an M br) l)→
   (j.1,m)∈(aO M.aJ br.1 cn.1 l).2→
   ∃z∈((aO M.aJ br.1 cn.1 l).eh (bs M.aJ)).rel (index M j),
    ∀x:Fin (aO M.aJ br.1 cn.1 l).1,x.1∈m→x∈Set.range z:=by
  intro j m Aw nm Gl c9
  have xV:(bs M.aJ).get (index M j)=an M j:=db M (index M j)
  let z:Fin ((bs M.aJ).get (index M j))→
    Fin (aO M.aJ br.1 cn.1 l).1:=fun k=>
   ⟨m[k.1]'(by omega),kM▸Gl _ (List.getElem_mem _)⟩
  refine⟨z,⟨fun a b e=>Fin.ext (nm.getElem_inj_iff.mp (congrArg Fin.val e)), ?_⟩,
   fun x hx=> ?_⟩
  ·have z3:(List.ofFn fun k=>(z k).1)=m:=by
    refine List.ext_getElem (by rw[List.length_ofFn];omega) fun k dt c3=> ?_
    rw[List.getElem_ofFn]
   change(j.1,List.ofFn fun k=>(z k).1)∈(aO M.aJ br.1 cn.1 l).2
   rw[z3]
   exact c9
  ·obtain⟨k,hk,e⟩:=List.getElem_of_mem hx
   exact⟨⟨k,by omega⟩,Fin.ext e⟩
 obtain⟨j5,Ah,c₁⟩:=block br (List.range (an M br)) List.length_range List.nodup_range
  (fun v hv=>by
    rw[List.mem_range]at hv
    omega) (by rw[tO];exact List.mem_cons_self)
 obtain⟨kz,Et,c₂⟩:=block cn l cb nl Ag
  (by rw[tO];exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
 have Ca:∃v,v<an M br∧v∈l:=by
  have get:∀p<an M br,∀q<an M cn,
    aj (List.range (an M br)) p=aj l q→
    ∃v,v<an M br∧v∈l:=by
   intro p hp q hq e
   have dI:aj (List.range (an M br)) p=p:=by simp[aj,hp]
   have ey:aj l q=l[q]'(by omega):=by simp[aj,cb,hq]
   rw[dI,ey]at e
   exact⟨p,hp,e▸List.getElem_mem _⟩
  have a₁:dz M.ah (fk M br)=an M br:=fH M br
  have a₂:dz M.ah (fk M cn)=an M cn:=fH M cn
  have qH:=ew M br
  have qI:=ew M cn
  rcases hc with⟨p,hp,q,hq,he,_⟩ | ⟨fe,fA,ht,_⟩ | ⟨h0,_⟩ | ⟨_,s,hs,t,ht,hd⟩ |
   ⟨hk,_,t,ht,he⟩
  ·exact get p (a₁▸hp) q (a₂▸hq) he
  ·exact get _ (a₁▸l3 _ _ _) _ (a₂▸l3 _ _ _) ht
  ·exact get 0 B8 0 B9 h0
  ·by_contra dj
   refine hd ⟨fun e=> ?_,fun e=> ?_⟩
   ·exact absurd (get _ (a₁▸(f6 qH hs).1) _ (a₂▸(f6 qI ht).1) e) dj
   ·exact absurd (get _ (a₁▸(f6 qH hs).2) _ (a₂▸(f6 qI ht).2) e) dj
  ·have ef:(fk M br).2.2.2+2<an M br:=by
    have:=qH (by omega)
    rw[←a₁]
    unfold dz
    split<;>omega
   exact get _ ef _ (a₂▸(f6 qI ht).2) he
 obtain⟨v,sO,sP⟩:=Ca
 have hv:v<(aO M.aJ br.1 cn.1 l).1:=by omega
 refine⟨?_,index M br,j5,Ah⟩
 have G5:∀(i:Fin (bs M.aJ).length)
   (z:Fin ((bs M.aJ).get i)→Fin (aO M.aJ br.1 cn.1 l).1),
   z∈((aO M.aJ br.1 cn.1 l).eh (bs M.aJ)).rel i→
   ∀x y,x∈Set.range z→y∈Set.range z→
   ((aO M.aJ br.1 cn.1 l).eh (bs M.aJ)).eW.Reachable x y:=by
  intro i z hz x y hx hy
  by_cases h:x=y
  ·exact h▸SimpleGraph.Reachable.refl _
  ·exact SimpleGraph.Adj.reachable ⟨h,Or.inl ⟨i,z,hz,hx,hy⟩⟩
 have uR:∀x,((aO M.aJ br.1 cn.1 l).eh
   (bs M.aJ)).eW.Reachable ⟨v,hv⟩ x:=by
  intro x
  by_cases hx:x.1<an M br
  ·exact G5 _ j5 Ah _ _ (c₁ _ (List.mem_range.mpr sO)) (c₁ _ (List.mem_range.mpr hx))
  ·have IE:x.1∈l:=sy nl Ag (by omega) (kM▸x.2)
   exact G5 _ kz Et _ _ (c₂ _ sP) (c₂ _ IE)
 exact(SimpleGraph.connected_iff _).mpr ⟨fun x y=>(uR x).symm.trans (uR y),⟨⟨v,hv⟩⟩⟩
def oJ:Set (ℕ→Fin M.ak.length):=Set.range fun r:ca M=>r.dc
lemma lW:Countable (ca M)↔(oJ M).Countable:=by
 refine⟨fun _=>Set.countable_range _,fun h=> ?_⟩
 have:=h.to_subtype
 refine Function.Injective.countable
  (f:=fun r:ca M=>(r.dd 0,(⟨r.dc,r,rfl⟩:oJ M))) fun r s e=> ?_
 obtain⟨h0,ha⟩:=Prod.mk.inj e
 have zi:r.dc=s.dc:=congrArg Subtype.val ha
 have hc:∀t,r.dd t=s.dd t:=by
  intro t
  induction t with
  | zero=>exact h0
  | succ t ih=>
   have nZ:=r.valid t
   have m8:=s.valid t
   rw[←zi,←ih]at m8
   exact d3.fI nZ m8
 cases r
 cases s
 congr 1
 funext t
 exact hc t
lemma oY{U:Type*}{S:a7 M U}(hS:ds.ea M S)
  {r s:ca M}(e:eo M (dD M r) S)
  (f:eo M (dD M s) S)(h0:e (Sum.inl 0)=f (Sum.inl 0)):
  r.dc=s.dc:=by
 have hr:∀t,S.dr (r.dc t) (e∘gA M r t):=fun t=>
  e.f8 _ _ ⟨t,rfl,rfl⟩
 have hs:∀t,S.dr (s.dc t) (f∘gA M s t):=fun t=>
  f.f8 _ _ ⟨t,rfl,rfl⟩
 have xW:∀t,e (Sum.inl t)=f (Sum.inl t)→
   (e∘gA M r t) (bq M (r.dc t))=
     (f∘gA M s t) (bq M (s.dc t)):=by
  intro t h
  simpa only[Function.comp_apply,pE]using h
 have xS:∀t,e (Sum.inl t)=f (Sum.inl t):=by
  intro t
  induction t with
  | zero=>exact h0
  | succ t ih=>
   obtain⟨hj,vL⟩:=hS.2.2.1 _ _ _ _ (hr t) (hs t) (xW t ih)
   have h:=vL (cm M (r.dc t))
   have jc:(cm M (r.dc t)).cast (congrArg (an M) hj)=
     cm M (s.dc t):=Fin.ext rfl
   rw[jc]at h
   simpa only[Function.comp_apply,pF]using h
 funext t
 exact(hS.2.2.1 _ _ _ _ (hr t) (hs t) (xW t (xS t))).1
lemma jt:
  aw.gZ (bs M.aJ) (dH M.aJ)↔
   (oJ M).Countable:=by
 constructor
 ·rintro⟨U,Z,hU,hZ,lR⟩
  have hS:=g1 M hZ
  have choose:∀w:oJ M,∃r:ca M,r.dc=w.1:=fun w=>w.2
  choose bQ Eu using choose
  have Fq:∀w:oJ M,
    Nonempty (eo M (dD M (bQ w)) (jq M Z)):=by
   intro w
   have EH:aw.ko (dH M.aJ)
     (tN M (dD M (bQ w))):=
    g2 M (by
     rw[jH]
     exact iz M (bQ w))
   have:=mw M (lR _ _ EH)
   rwa[jH]at this
  have e:=fun w=>Classical.choice (Fq w)
  have:Countable (oJ M):=by
   refine Function.Injective.countable (f:=fun w=>e w (Sum.inl 0)) fun a b h=> ?_
   apply Subtype.ext
   rw[←Eu a,←Eu b]
   exact oY M hS (e a) (e b) h
  exact Set.countable_coe_iff.mp this
 ·intro h
  obtain⟨U,hU,S,hS,lR⟩:=
   iw M ((lW M).mpr h)
  refine⟨U,tN M S,hU,g2 M (by rwa[jH]),fun V _ Y hY=> ?_⟩
  obtain⟨e⟩:=lR V (jq M Y) (g1 M hY)
  have e':eo M (jq M Y) (jq M (tN M S)):=(jH M S).symm▸e
  obtain⟨f,hf,hm⟩:=vu M e'
  exact⟨f,hf,fun j z hz=>hm j z hz⟩
end zt
end aw.xQ
namespace aw
open ds aw.xQ
lemma oJ:
  ∃xP:ℕ×ℕ×List (ℕ×ℕ×ℕ×ℕ)→List cW,Computable xP∧
   ∀M:ai,M.ak≠[]→
    (∀B∈xP M.aJ,B.Connected)∧
    ((Set.range fun r : ca M => r.dc).Countable ↔
      aw.fb (xP M.aJ)):=by
 obtain⟨xP,hB,h⟩:=aw.transfer
 refine⟨fun x=>xP (bs x,xQ.dH x),
  hB.comp (kO.pair lV).to_comp,fun M hM=> ?_⟩
 have hL:bs M.aJ≠[]:=by
  simpa[bs,ai.aJ]using hM
 have hr:∀r∈bs M.aJ,2≤r:=by
  intro r hr
  obtain⟨a,_,rfl⟩:=List.mem_map.mp hr
  exact i5 _ _
 obtain⟨hc,ht⟩:=h _ _ hL hr (kB M)
 exact⟨hc,(jt M).symm.trans ht⟩
end aw
end
section
namespace aw
open ds Nat.Partrec
def iG(c:Code)(s:List ℕ):Bool:=
 s.all (·==0)&&(Code.evaln s.length c 0).isNone
lemma kC (c:Code)(s:List ℕ):
  iG c s=true↔(∀x∈s,x=0)∧(Code.evaln s.length c 0).isNone=true:=by
 simp[iG]
lemma oo:Primrec fun p:Code×List ℕ=>iG p.1 p.2:=by
 have h1:Primrec fun p:Code×List ℕ=>p.2.all (·==0):=by
  have:PrimrecPred fun p:Code×List ℕ=>∀x∈p.2,x=0:=
   (PrimrecPred.forall_mem_list (p:=fun x:ℕ=>x=0)
     (Primrec.eq.comp Primrec.id (Primrec.const 0))).comp
     (Primrec.snd (α:=Code) (β:=List ℕ))
  refine this.decide.of_eq fun p=> ?_
  rw[Bool.eq_iff_iff];simp
 have h2:Primrec fun p:Code×List ℕ=>(Code.evaln p.2.length p.1 0).isNone:=by
  have:=Primrec.option_isSome.comp (Code.primrec_evaln.comp
   (((Primrec.list_length.comp (Primrec.snd (α := Code) (β := List ℕ))).pair Primrec.fst).pair
     (Primrec.const 0)))
  refine(Primrec.not.comp this).of_eq fun p=> ?_
  cases Code.evaln p.2.length p.1 0<;>rfl
 exact Primrec.and.comp h1 h2
lemma qY(c:Code):lX fun s=>iG c s=true:=by
 intro s t G6 hs
 rw[kC]at hs⊢
 refine⟨fun x hx=>hs.1 x (G6.subset hx), ?_⟩
 rw[Option.isNone_iff_eq_none]at hs⊢
 by_contra h
 obtain⟨x,hx⟩:=Option.ne_none_iff_exists'.mp h
 have:=Code.evaln_mono G6.length_le (Option.mem_def.mpr hx)
 rw[Option.mem_def,hs.2]at this
 cases this
lemma kS(c:Code):
  (nU fun s=>iG c s=true)↔¬(c.eval 0).Dom:=by
 constructor
 ·rintro⟨f,hf⟩ hd
  obtain⟨k,hk⟩:=Code.evaln_complete.mp (Part.get_mem hd)
  have:=Option.isNone_iff_eq_none.mp ((kC _ _).mp (hf k)).2
  rw[List.length_ofFn]at this
  rw[Option.mem_def,this]at hk
  cases hk
 ·intro hd
  refine⟨fun _=>0,fun d=>(kC _ _).mpr ⟨by simp,Option.isNone_iff_eq_none.mpr ?_⟩⟩
  by_contra h
  obtain⟨x,hx⟩:=Option.ne_none_iff_exists'.mp h
  exact hd (Part.dom_iff_mem.mpr ⟨x,Code.evaln_sound (Option.mem_def.mpr hx)⟩)
lemma nQ:
  ∃Ev:Code→List cW,Computable Ev∧∀c,(∀F∈Ev c,F.Connected)∧
   (fb (Ev c)↔(c.eval 0).Dom):=by
 classical
 obtain⟨xP,hB,h⟩:=oJ
 have hp:Primrec fun a:ℕ=>
   if iG (Denumerable.ofNat Code a.unpair.1) (bc a.unpair.2)then 1 else 0:=by
  refine Primrec.ite ?_ (Primrec.const 1) (Primrec.const 0)
  exact Primrec.eq.comp (oo.comp
   (((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).pair
     (nA.comp (Primrec.snd.comp Primrec.unpair)))) (Primrec.const true)
 obtain⟨d,hd⟩:=Code.exists_code.mp (Partrec.nat_iff.mp hp.to_comp)
 let e:Code→ℕ:=fun c=>Encodable.encode (Code.curry d (Encodable.encode c))
 have he:Primrec e:=
  Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const d) Primrec.encode)
 refine⟨fun c=>xP (eu (e c)).aJ,
  hB.comp (i1.comp he).to_comp,fun c=> ?_⟩
 have mB:∀a:ℕ,(Code.ofNatCode (e c)).eval a=
   Part.some (if iG c (bc a)then 1 else 0):=by
  intro a
  have z3:Code.ofNatCode (e c)=Code.curry d (Encodable.encode c):=
   Denumerable.ofNat_encode (Code.curry d (Encodable.encode c))
  rw[z3,Code.eval_curry,hd]
  simp
 obtain⟨af,kV⟩:=lD (e c) (iG c) mB
 have dj:(eu (e c)).ak≠[]:=by
  rw[kV]
  refine List.ne_nil_of_length_pos ?_
  change 0<af.au.length
  rw[af.bw]
  omega
 obtain⟨Gm,ht⟩:=h _ dj
 refine⟨Gm,ht.symm.trans ?_⟩
 rw[kV]
 constructor
 ·intro hw
  by_contra hd
  obtain⟨ue,eU⟩:=n4 ((kS c).mpr hd) af
  have Gn:=hw.to_subtype
  have:Countable (ℕ→Bool):=
   Function.Injective.countable
    (f:=fun β=>(⟨(ue β).dc,ue β,rfl⟩:
      Set.range fun r:ca af.c0=>r.dc))
    fun a b fL=>eU (congrArg Subtype.val fL)
  obtain⟨g,hg⟩:=exists_surjective_nat (ℕ→Bool)
  obtain⟨n,hn⟩:=hg fun k=> !g k k
  have:=congrFun hn n
  cases hv:g n n<;>simp[hv]at this
 ·intro hd
  have:=kZ (qY c)
   (fun hb=>(kS c).mp hb hd) af
  exact Set.countable_range _
end aw
end
open OMA.S_wp_journal_of_combinatorial_theory in
lemma aw.kD{V:Type}(C:List GraphCode)(G:SimpleGraph V):
  isFree C G↔aw.p3 C G:=by
 refine forall₂_congr fun c _=>not_congr ⟨?_, ?_⟩
 ·rintro⟨f,hf⟩
  exact⟨⟨f,hf⟩⟩
 ·rintro⟨f⟩
  exact⟨f.toHom,f.injective⟩
open OMA.S_wp_journal_of_combinatorial_theory in
lemma aw.kE(C:List GraphCode):
  hasStrongUniversal C↔aw.fb C:=by
 constructor
 ·rintro⟨V,G,hV,hG,h⟩
  exact⟨V,G,hV,(aw.kD C G).mp hG,
   fun W hW H hH=>h W H hW ((aw.kD C H).mpr hH)⟩
 ·rintro⟨V,G,hV,hG,h⟩
  exact⟨V,G,hV,(aw.kD C G).mpr hG,
   fun W H hW hH=>h W H ((aw.kD C H).mp hH)⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_journal_of_combinatorial_theory.main) := by
  intro hC
  obtain⟨Ev,Go,h⟩:=aw.nQ
  refine ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨Ev,Go,fun c=> ?_⟩ hC)
  rw[aw.kE,(h c).2]
  exact(and_iff_right (h c).1).symm

