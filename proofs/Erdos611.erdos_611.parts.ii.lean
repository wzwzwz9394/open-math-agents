import FormalConjectures.ErdosProblems.«611»
/-
A port, not new mathematics: a flattened, shortened adaptation for Lean 4.33.1 of
https://github.com/dumbjack/erdos-611-lean at commit 353c9246c6dadfcf88c4e6b4f741c89c5c19cef6
(src/JSP496/R03_Closure.lean, theorem JSP496.R02_theta, and the src/JSP496 and src/OAI files it imports).
Author: the GitHub account dumbjack; the repository names no other author.
Released under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Sources that repository acknowledges:
- P. Erdős, T. Gallai, Zs. Tuza (1992, Discrete Math., 279-289); P. Erdős (1994, 1999); https://www.erdosproblems.com/611
- cited work of 21ybv and of Fischer et al.
- Cinna Davis, informal proofs (https://itsdavis.com), https://github.com/1337isnot1337/solved-conjectures at
  dadaaae8c4a91f953740c790566281c5850c27d4, results/erdos-611-clique-transversals (LINEAR-TRANSVERSALS.md, THRESHOLD.md)
- google-deepmind/formal-conjectures at 2c4d229408b25c2df6e2ac43e42d3b95bfbf8d8a,
  Copyright 2026 The Formal Conjectures Authors, Apache-2.0
- openai/math at d8a83e95f2784780115951f4e26343f0de305676 (the src/OAI files), Apache-2.0
- leanprover-community/mathlib4, Apache-2.0

Changes from the source: four library lemma names replaced by the ones in this Mathlib (if_pos, if_neg, dif_pos,
dif_neg), the local decidability instance declared directly, one unused ext attribute dropped, the files joined into one,
comments and declarations not needed for part ii removed, names, indentation and spacing shortened by script to fit the
size limit, and a last theorem added in the form of the target. The mathematics is unchanged. To read the proof, use the original repository.
-/
section
namespace aL
open scoped BigOperators
open Filter
def Indep {V:Type*} (G:SimpleGraph V) (S:Finset V):Prop:=
 ∀ u∈S,∀ v∈S,¬ G.Adj u v
def eM {V:Type*} (G:SimpleGraph V) (S:Finset V):Prop:=
 Indep G S∧∀ v:V,v∉S→∃ u∈S,G.Adj u v
def bR {V:Type*} (G:SimpleGraph V) (T:Finset V):Prop:=
 ∀ S:Finset V,eM G S→∃ v,v∈S∧v∈T
def aS {V:Type*} (G:SimpleGraph V) (r:ℝ):Prop:=
 ∀ S:Finset V,eM G S→ r≤(S.card:ℝ)
def bZ {V:Type*} (G:SimpleGraph V) (r:ℝ):Prop:=
 ∀ T:Finset V,bR G T→ r≤(T.card:ℝ)
def cw {V:Type*} (G:SimpleGraph V) (r:ℝ):Prop:=
 ∀ T:Finset V,bR G T→ r<(T.card:ℝ)
def bg {V:Type*} (G:SimpleGraph V) (s:ℕ):Prop:=
 ∃ col:V→Fin s,∀ u v,G.Adj u v→col u≠col v
noncomputable def cy {n:ℕ} (G:SimpleGraph (Fin n)) (p:ℝ):ℝ:=by
 classical
 exact ∑ T:Finset (Fin n),
  if bR G T then p ^ T.card*(1-p) ^ (n-T.card) else 0
structure a7 (b n:ℕ) where
 graph:SimpleGraph (Fin n)
 b3:Finset (Fin n)
 color:Fin n→Fin b
def a7.bb {b n:ℕ} (F:a7 b n) (j:Fin b):Finset (Fin n):=
 F.b3.filter fun v=>F.color v=j
def a7.a5 {b n:ℕ} (F:a7 b n) (j:Fin b):Finset (Fin n):=
 Finset.univ.filter fun v=>v∉F.b3∧F.color v=j
def a7.Valid {b n:ℕ} (F:a7 b n):Prop:=
 Indep F.graph F.b3∧
 (∀ j,Indep F.graph (F.a5 j))∧
 (∀ u v,u∉F.b3→v∈F.b3→F.graph.Adj u v→F.color u=F.color v)
noncomputable def a7.fi {b n:ℕ} (F:a7 b n)
  (I:Finset (Fin n)):Finset (Fin n):=by
 classical
 exact F.b3.filter fun v=>∃ u∈I,F.graph.Adj u v
def a7.cE {b n:ℕ} (F:a7 b n) (r:ℝ):Prop:=
 ∀ I:Finset (Fin n),Indep F.graph I→
  (∀ u∈I,u∉F.b3)→((F.fi I).card:ℝ)≤r
lemma jU {V:Type*} {G:SimpleGraph V} {T T':Finset V}
  (hT:bR G T) (k8:T⊆T'):bR G T':=by
 intro S hS
 obtain ⟨v,nD,vT⟩:=hT S hS
 exact ⟨v,nD,k8 vT⟩
lemma gJ {V:Type*} (G:SimpleGraph V) (S:Finset V):
  eM G S↔Indep G S∧∀ T:Finset V,Indep G T→S⊆T→T=S:=by
 classical
 constructor
 ·rintro ⟨hI,hD⟩
  refine ⟨hI,?_⟩
  intro T hT sY
  apply Finset.Subset.antisymm ?_ sY
  intro v hv
  by_contra nD
  obtain ⟨u,hu,lC⟩:=hD v nD
  exact hT u (sY hu) v hv lC
 ·rintro ⟨hI,hM⟩
  refine ⟨hI,?_⟩
  intro v hv
  by_contra h
  have hnot:∀ u∈S,¬ G.Adj u v:=fun u hu lC=>h ⟨u,hu,lC⟩
  have hi:Indep G (insert v S):=by
   intro u hu w hw
   rcases Finset.mem_insert.mp hu with rfl | m8
   ·rcases Finset.mem_insert.mp hw with rfl | Ee
    ·exact G.loopless.irrefl _
    ·exact fun k3=>hnot w Ee k3.symm
   ·rcases Finset.mem_insert.mp hw with rfl | Ee
    ·exact hnot u m8
    ·exact hI u m8 w Ee
  have he:=hM (insert v S) hi (Finset.subset_insert v S)
  exact hv (he ▸ Finset.mem_insert_self v S)
lemma e6 {V:Type*} {G:SimpleGraph V} {S:Finset V}
  (hS:eM G S) {v:V} (h:∀ u∈S,¬ G.Adj u v):v∈S:=by
 by_contra hv
 obtain ⟨u,hu,lC⟩:=hS.2 v hv
 exact h u hu lC
lemma bw {V W:Type*} (G:SimpleGraph V) (e:V ≃ W)
  (G':SimpleGraph W) (he:∀ u v,G'.Adj (e u) (e v)↔G.Adj u v)
  (S:Finset V):
  eM G S↔eM G' (S.map e.toEmbedding):=by
 constructor
 ·rintro ⟨hI,hD⟩
  refine ⟨?_,?_⟩
  ·intro x hx y hy l1
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hx
   obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hy
   exact hI u hu v hv ((he u v).mp l1)
  ·intro w hw
   have hv:e.symm w∉S:=fun h=>hw (Finset.mem_map.mpr ⟨e.symm w,h,by simp⟩)
   obtain ⟨u,hu,lC⟩:=hD (e.symm w) hv
   refine ⟨e u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
   simpa using (he u (e.symm w)).mpr lC
 ·rintro ⟨hI,hD⟩
  refine ⟨?_,?_⟩
  ·intro u hu v hv lC
   exact hI (e u) (Finset.mem_map.mpr ⟨u,hu,rfl⟩)
    (e v) (Finset.mem_map.mpr ⟨v,hv,rfl⟩) ((he u v).mpr lC)
  ·intro v hv
   have hw:e v∉S.map e.toEmbedding:=by
    intro h
    obtain ⟨u,hu,lC⟩:=Finset.mem_map.mp h
    exact hv (e.injective lC ▸ hu)
   obtain ⟨x,hx,Fz⟩:=hD (e v) hw
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hx
   exact ⟨u,hu,(he u v).mp Fz⟩
lemma c3 {J C A:Type*} (place:A→J) (color:A→C)
  (lN:A→Prop)
  (h:∀ x y,lN x→lN y→color x≠color y→place x=place y)
  (hm:∃ x y,lN x∧lN y∧color x≠color y):
  ∃ j:J,∀ x,lN x→place x=j:=by
 obtain ⟨x,y,hx,hy,l1⟩:=hm
 refine ⟨place x,?_⟩
 intro z hz
 by_cases ya:color z=color x
 ·have FF:color z≠color y:=by simpa [ya] using l1
  exact (h z y hz hy FF).trans (h x y hx hy l1).symm
 ·exact h z x hz hx ya
noncomputable def bG {r ao:ℕ} (B:Finset (Fin r))
  (y:Fin r→ZMod ao) (j:ZMod ao):Fin r→ZMod ao:=
 fun i=>if i∈B then y i+j else y i
lemma ij {r ao:ℕ} [NeZero ao] (B:Finset (Fin r))
  (y:Fin r→ZMod ao) (j j':ZMod ao):
  (Finset.univ.filter fun i:Fin r=>bG B y j i≠bG B y j' i)⊆B:=by
 intro i hi
 by_contra hn
 exact (Finset.mem_filter.mp hi).2 (by simp [bG,hn])
lemma fh {r ao:ℕ} [NeZero ao] (B:Finset (Fin r))
  (y:Fin r→ZMod ao) (i:Fin r) (hi:i∈B):
  Function.Bijective (fun j:ZMod ao=>bG B y j i):=by
 constructor
 ·intro a b hab
  simpa [bG,hi] using hab
 ·intro a
  refine ⟨a-y i,?_⟩
  simp only [bG,hi,ite_true]
  abel
lemma gS {r ao:ℕ} [NeZero ao] (B:Finset (Fin r))
  (j:ZMod ao):
  Function.Bijective (fun y:Fin r→ZMod ao=>bG B y j):=by
 constructor
 ·intro a b hab
  funext i
  have h:=congrFun hab i
  by_cases hi:i∈B
  ·simpa [bG,hi] using h
  ·simpa [bG,hi] using h
 ·intro y
  refine ⟨fun i=>if i∈B then y i-j else y i,?_⟩
  funext i
  by_cases hi:i∈B<;>simp [bG,hi]
lemma iY
  (h:∀ c:ℝ,0<c→c<1→
    ∃ (δ:ℝ) (s:ℕ),0<δ∧0<s∧
     ∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
      bg G s∧aS G (c*(n:ℝ))∧bZ G (δ*(n:ℝ))):
  ∃ (lam:ℝ) (s:ℕ),0<lam∧lam<1∧0<s∧
   ∀ᶠ m:ℕ in atTop,∃ H:SimpleGraph (Fin m),
    bg H s∧aS H (lam*(m:ℝ))∧bZ H (lam*(m:ℝ)):=by
 obtain ⟨δ,s,C5,hs,zV⟩:=h (1/2) (by norm_num) (by norm_num)
 refine ⟨min (1/2) δ,s,lt_min (by norm_num) C5,
  (min_le_left (1/2) δ).trans_lt (by norm_num),hs,?_⟩
 filter_upwards [zV] with m hm
 obtain ⟨H,hp,hi,ht⟩:=hm
 refine ⟨H,hp,?_,?_⟩
 ·intro S hS
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hi S hS)
 ·intro T hT
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans (ht T hT)
end aL
end
section
namespace aL
variable {n N:ℕ} (G:SimpleGraph (Fin n)) (G':SimpleGraph (Fin N))
variable (φ:Fin N→Fin n)
def ig (S:Finset (Fin n)):Finset (Fin N):=
 Finset.univ.filter fun v=>φ v∈S
lemma dJ (S:Finset (Fin n)) (v:Fin N):
  v∈ig φ S↔φ v∈S:=by
 simp [ig]
lemma jP (hs:Function.Surjective φ)
  (ha:∀ u v,G'.Adj u v↔G.Adj (φ u) (φ v))
  (I:Finset (Fin N)) (hI:eM G' I):
  eM G (I.image φ):=by
 classical
 refine ⟨?_,?_⟩
 ·intro a vE b lR hab
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp vE
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp lR
  exact hI.1 u hu v hv ((ha u v).mpr hab)
 ·intro a hnot
  obtain ⟨v,hv⟩:=hs a
  have xY:v∉I:=fun h=>hnot (Finset.mem_image.mpr ⟨v,h,hv⟩)
  obtain ⟨u,hu,lC⟩:=hI.2 v xY
  refine ⟨φ u,Finset.mem_image_of_mem φ hu,?_⟩
  simpa [hv] using (ha u v).mp lC
lemma kD (hs:Function.Surjective φ)
  (ha:∀ u v,G'.Adj u v↔G.Adj (φ u) (φ v))
  (S:Finset (Fin n)) (hS:eM G S):
  eM G' (ig φ S):=by
 refine ⟨?_,?_⟩
 ·intro u hu v hv lC
  exact hS.1 (φ u) ((dJ φ S u).mp hu)
   (φ v) ((dJ φ S v).mp hv) ((ha u v).mp lC)
 ·intro v hv
  have nD:φ v∉S:=fun h=>hv ((dJ φ S v).mpr h)
  obtain ⟨a,D6,k3⟩:=hS.2 (φ v) nD
  obtain ⟨u,hu⟩:=hs a
  refine ⟨u,(dJ φ S u).mpr (hu.symm ▸ D6),(ha u v).mpr ?_⟩
  simpa [hu] using k3
lemma iK (ha:∀ u v,G'.Adj u v↔G.Adj (φ u) (φ v))
  (I:Finset (Fin N)) (hI:eM G' I)
  (v:Fin N) (hv:φ v∈I.image φ):v∈I:=by
 classical
 by_contra hn
 obtain ⟨w,hw,Ho⟩:=Finset.mem_image.mp hv
 obtain ⟨u,hu,lC⟩:=hI.2 v hn
 have h':G.Adj (φ u) (φ w):=by
  rw [Ho]
  exact (ha u v).mp lC
 exact hI.1 u hu w hw ((ha u w).mpr h')
lemma jn (hs:Function.Surjective φ)
  (ha:∀ u v,G'.Adj u v↔G.Adj (φ u) (φ v))
  (T:Finset (Fin N)) (hT:bR G' T):
  bR G (T.image φ):=by
 intro S hS
 obtain ⟨v,hv,vT⟩:=hT (ig φ S) (kD G G' φ hs ha S hS)
 exact ⟨φ v,(dJ φ S v).mp hv,Finset.mem_image_of_mem φ vT⟩
lemma ie (hs:Function.Surjective φ)
  (ha:∀ u v,G'.Adj u v↔G.Adj (φ u) (φ v))
  (T:Finset (Fin n)) (hT:bR G T)
  (ψ:Fin n→Fin N) (BK:∀ x,φ (ψ x)=x):
  bR G' (T.image ψ):=by
 intro I hI
 obtain ⟨x,G1,sN⟩:=hT (I.image φ) (jP G G' φ hs ha I hI)
 refine ⟨ψ x,iK G G' φ ha I hI (ψ x) ?_,
  Finset.mem_image_of_mem ψ sN⟩
 simpa [BK x] using G1
lemma d4 (hs:Function.Surjective φ)
  (ha:∀ u v,G'.Adj u v↔G.Adj (φ u) (φ v)):
  (∀ r,aS G r→aS G' r)∧
  (∀ r,bZ G r↔bZ G' r)∧
  (∀ r,cw G r↔cw G' r)∧
  (∀ s,bg G s→bg G' s):=by
 classical
 have ⟨ψ,BK⟩:∃ ψ:Fin n→Fin N,∀ x,φ (ψ x)=x:=by
  choose ψ BK using hs; exact ⟨ψ,BK⟩
 refine ⟨?_,?_,?_,?_⟩
 ·intro r h I hI
  have hc:((I.image φ).card:ℝ)≤(I.card:ℝ):=by
   exact_mod_cast Finset.card_image_le
  exact (h _ (jP G G' φ hs ha I hI)).trans hc
 ·intro r
  constructor
  ·intro h T hT
   have hc:((T.image φ).card:ℝ)≤(T.card:ℝ):=by
    exact_mod_cast Finset.card_image_le
   exact (h _ (jn G G' φ hs ha T hT)).trans hc
  ·intro h T hT
   have hc:((T.image ψ).card:ℝ)≤(T.card:ℝ):=by
    exact_mod_cast Finset.card_image_le
   exact (h _ (ie G G' φ hs ha T hT ψ BK)).trans hc
 ·intro r
  constructor
  ·intro h T hT
   have hc:((T.image φ).card:ℝ)≤(T.card:ℝ):=by
    exact_mod_cast Finset.card_image_le
   exact (h _ (jn G G' φ hs ha T hT)).trans_le hc
  ·intro h T hT
   have hc:((T.image ψ).card:ℝ)≤(T.card:ℝ):=by
    exact_mod_cast Finset.card_image_le
   exact (h _ (ie G G' φ hs ha T hT ψ BK)).trans_le hc
 ·intro s h
  obtain ⟨col,nA⟩:=h
  exact ⟨col∘φ,fun u v lC=>nA _ _ ((ha u v).mp lC)⟩
def dz:SimpleGraph (Fin N) where
 Adj u v:=G.Adj (φ u) (φ v)
 symm:=⟨fun _ _ h=>h.symm⟩
 loopless:=⟨fun u h=>G.loopless.irrefl (φ u) h⟩
lemma e3 (hn:0<n) (hle:n≤N):
  ∃ G':SimpleGraph (Fin N),
   (∀ r,aS G r→aS G' r)∧
   (∀ r,bZ G r↔bZ G' r)∧
   (∀ r,cw G r↔cw G' r)∧
   (∀ s,bg G s→bg G' s):=by
 let φ:Fin N→Fin n:=fun i=>if h:i.val<n then ⟨i.val,h⟩ else ⟨0,hn⟩
 have hs:Function.Surjective φ:=by
  intro x
  refine ⟨⟨x.val,lt_of_lt_of_le x.isLt hle⟩,?_⟩
  simp [φ,x.isLt]
 exact ⟨dz G φ,d4 G (dz G φ) φ hs (fun _ _=>Iff.rfl)⟩
end aL
end
section
namespace aL
def cD (N k:ℕ) (ρ:ℝ) (E:Finset (Finset (Fin N))):Prop:=
 (∀ e∈E,e.card=k)∧
 (∀ e∈E,∀ f∈E,e≠f→(e∩f).card≤1)∧
 (¬ ∃ e∈E,∃ f∈E,∃ g∈E,
   e≠f∧f≠g∧g≠e∧
   ∃ x y z:Fin N,x≠y∧y≠z∧z≠x∧
    x∈e∧y∈e∧y∈f∧z∈f∧z∈g∧x∈g)∧
 (∀ U:Finset (Fin N),ρ*(N:ℝ)/2≤(U.card:ℝ)→
   2*N≤(E.filter fun e=>e⊆U).card)
lemma da {V:Type*} [DecidableEq V]
  (E:Finset (Finset V))
  (nE:∀ e∈E,∀ f∈E,e≠f→(e∩f).card≤1)
  {e f:Finset V} (he:e∈E) (hf:f∈E)
  {x y:V} (l1:x≠y)
  (mP:x∈e) (oq:y∈e) (MS:x∈f) (BI:y∈f):
  e=f:=by
 by_contra la
 have k8:({x,y}:Finset V)⊆e∩f:=by
  intro v hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  ·exact Finset.mem_inter.mpr ⟨mP,MS⟩
  ·exact Finset.mem_inter.mpr ⟨oq,BI⟩
 have lx:=Finset.card_le_card k8
 have xX:({x,y}:Finset V).card=2:=by simp [l1]
 have M7:=nE e he f hf la
 omega
lemma gA {N k:ℕ} {ρ:ℝ}
  (E:Finset (Finset (Fin N))) (hE:cD N k ρ E)
  (S:Finset (Fin N)) (hs:2≤S.card)
  (hp:∀ x∈S,∀ y∈S,x≠y→∃ e∈E,x∈e∧y∈e):
  ∃! e:Finset (Fin N),e∈E∧S⊆e:=by
 classical
 obtain ⟨x,hx,y,hy,l1⟩:=Finset.one_lt_card.mp (by omega:1<S.card)
 obtain ⟨e,he,mP,oq⟩:=hp x hx y hy l1
 have nE:=hE.2.1
 have sO:=hE.2.2.1
 have k8:S⊆e:=by
  intro z hz
  by_contra FC
  have ya:z≠x:=fun h=>FC (h ▸ mP)
  have FF:z≠y:=fun h=>FC (h ▸ oq)
  obtain ⟨f,hf,BI,F1⟩:=hp y hy z hz FF.symm
  obtain ⟨g,hg,F0,FV⟩:=hp z hz x hx ya
  have Ef:e≠f:=fun h=>FC (h.symm ▸ F1)
  have rJ:g≠e:=fun h=>FC (h ▸ F0)
  have wD:f≠g:=by
   intro h
   have KW:=da E nE he hg l1 mP oq FV (h ▸ BI)
   exact rJ KW.symm
  exact sO ⟨e,he,f,hf,g,hg,Ef,wD,rJ,x,y,z,l1,FF.symm,ya,
   mP,oq,BI,F1,F0,FV⟩
 refine ⟨e,⟨he,k8⟩,?_⟩
 intro f hf
 exact da E nE hf.1 he l1 (hf.2 hx) (hf.2 hy) mP oq
end aL
end
section
namespace aL
open scoped BigOperators
open Filter
def b4 (b:ℕ):ℕ→ℕ
 | 0=>1
 | k+1=>((b ^ 6) ^ k+(k+1) ^ 2-1)/(k+1) ^ 2
lemma gP (a q:ℕ) (hq:0<q):a≤((a+q-1)/q)*q:=by
 have h:=Nat.div_add_mod (a+q-1) q
 have hm:=Nat.mod_lt (a+q-1) hq
 rw [mul_comm] at h
 omega
lemma gO (a q:ℕ) (hq:0<q):((a+q-1)/q)*q<a+q:=by
 have h:=Nat.div_add_mod (a+q-1) q
 rw [mul_comm] at h
 omega
lemma cb (b k:ℕ):
  (b ^ 6) ^ k≤b4 b (k+1)*(k+1) ^ 2:=by
 simpa [b4] using gP ((b ^ 6) ^ k) ((k+1) ^ 2) (by positivity)
lemma f0 (b k:ℕ):
  b4 b (k+1)*(k+1) ^ 2<(b ^ 6) ^ k+(k+1) ^ 2:=by
 simpa [b4] using gO ((b ^ 6) ^ k) ((k+1) ^ 2) (by positivity)
lemma iR (b j:ℕ) (hb:1≤b):1≤b4 b j:=by
 cases j with
 | zero=>simp [b4]
 | succ k=>
  have h1:1≤(b ^ 6) ^ k:=one_le_pow₀ (one_le_pow₀ hb)
  have h2:(b ^ 6) ^ k≤b4 b (k+1)*(k+1) ^ 2:=cb b k
  by_contra h0
  have:b4 b (k+1)=0:=by omega
  simp [this] at h2
  omega
lemma ja (k:ℕ):(k+1) ^ 3≤64 ^ k:=by
 induction k with
 | zero=>norm_num
 | succ k ih=>
  have h1:(k+2)≤2*(k+1):=by omega
  calc (k+1+1) ^ 3≤(2*(k+1)) ^ 3:=Nat.pow_le_pow_left (by omega) 3
   _=8*(k+1) ^ 3:=by ring
   _≤64*(k+1) ^ 3:=by omega
   _≤64*64 ^ k:=Nat.mul_le_mul_left 64 ih
   _=64 ^ (k+1):=by ring
lemma iP (b j:ℕ) (hb:2≤b):j≤b4 b j:=by
 cases j with
 | zero=>simp [b4]
 | succ k=>
  have Jr:64≤b ^ 6:=by
   calc 64=2 ^ 6:=by norm_num
    _≤b ^ 6:=Nat.pow_le_pow_left hb 6
  have Fb:(k+1)*(k+1) ^ 2≤(b ^ 6) ^ k:=by
   calc (k+1)*(k+1) ^ 2=(k+1) ^ 3:=by ring
    _≤64 ^ k:=ja k
    _≤(b ^ 6) ^ k:=Nat.pow_le_pow_left Jr k
  have rJ:=cb b k
  exact Nat.le_of_mul_le_mul_right (Fb.trans rJ) (by positivity)
lemma jf (b j:ℕ) (hb:2≤b):max 1 j≤b4 b j:=
 max_le (iR b j (by omega)) (iP b j hb)
lemma gw (b k:ℕ):
  (b4 b (k+1):ℝ)≤
    (((b ^ 6:ℕ):ℝ) ^ k)/(((k+1:ℕ):ℝ) ^ 2)+1:=by
 have l8:(b4 b (k+1):ℝ)*(((k+1:ℕ):ℝ) ^ 2)<
   (((b ^ 6:ℕ):ℝ) ^ k)+(((k+1:ℕ):ℝ) ^ 2):=by
  exact_mod_cast f0 b k
 have lD:(0:ℝ)<(((k+1:ℕ):ℝ) ^ 2):=by positivity
 have IF:(b4 b (k+1):ℝ)<
   (((b ^ 6:ℕ):ℝ) ^ k)/(((k+1:ℕ):ℝ) ^ 2)+1:=by
  rw [div_add_one lD.ne',lt_div_iff₀ lD]
  exact l8
 exact IF.le
lemma gf (n:ℕ):
  ∑ j∈Finset.Icc 1 n,(1:ℝ)/((j:ℝ)*((j:ℝ)+1))=1-1/((n:ℝ)+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  have wz:Finset.Icc 1 (n+1)=insert (n+1) (Finset.Icc 1 n):=by
   ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
  rw [wz,Finset.sum_insert (by simp),ih]
  push_cast
  field_simp
  ring
lemma dF (n:ℕ):
  ∑ j∈Finset.Icc 1 n,(1:ℝ)/(((j+1:ℕ):ℝ) ^ 2)≤1:=by
 have h1:∑ j∈Finset.Icc 1 n,(1:ℝ)/(((j+1:ℕ):ℝ) ^ 2)≤
   ∑ j∈Finset.Icc 1 n,(1:ℝ)/((j:ℝ)*((j:ℝ)+1)):=by
  apply Finset.sum_le_sum
  intro j hj
  have NI:(1:ℝ)≤(j:ℝ):=by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have lD:(0:ℝ)<(j:ℝ)*((j:ℝ)+1):=by positivity
  apply one_div_le_one_div_of_le lD
  push_cast; nlinarith
 refine h1.trans ?_
 rw [gf]
 have:(0:ℝ)≤1/((n:ℝ)+1):=by positivity
 linarith
lemma ip (n:ℕ):
  ∑ j∈Finset.Icc 1 n,(1:ℝ)/((j:ℝ) ^ 2)≤2:=by
 cases n with
 | zero=>norm_num
 | succ n=>
  have l9:∑ j∈Finset.Icc 1 (n+1),(1:ℝ)/((j:ℝ) ^ 2)=
    1+∑ j∈Finset.Icc 1 n,(1:ℝ)/(((j+1:ℕ):ℝ) ^ 2):=by
   have wz:Finset.Icc 1 (n+1)=insert 1 ((Finset.Icc 1 n).image (·+1)):=by
    ext x
    simp only [Finset.mem_Icc,Finset.mem_insert,Finset.mem_image]
    constructor
    ·intro hx
     by_cases DV:x=1
     ·exact Or.inl DV
     ·exact Or.inr ⟨x-1,by omega,by omega⟩
    ·rintro (rfl | ⟨y,hy,rfl⟩)<;>omega
   rw [wz,Finset.sum_insert (by simp),Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
   norm_num
  rw [l9]
  linarith [dF n]
lemma fJ {D:ℝ} (hD:2≤D) (n:ℕ):
  ∑ j∈Finset.Icc 1 n,(1:ℝ)/D ^ j≤2/D:=by
 have rR:0<D:=by linarith
 have Km:(1-1/D)*∑ j∈Finset.Icc 1 n,(1:ℝ)/D ^ j=
   1/D-1/D ^ (n+1):=by
  induction n with
  | zero=>simp
  | succ n ih=>
   have wz:Finset.Icc 1 (n+1)=insert (n+1) (Finset.Icc 1 n):=by
    ext x; simp only [Finset.mem_Icc,Finset.mem_insert]; omega
   rw [wz,Finset.sum_insert (by simp),mul_add,ih]
   field_simp
   ring
 have C4:(1/2:ℝ)≤1-1/D:=by
  have:1/D≤1/2:=one_div_le_one_div_of_le (by norm_num) hD
  linarith
 have s8:0≤∑ j∈Finset.Icc 1 n,(1:ℝ)/D ^ j:=
  Finset.sum_nonneg fun _ _=>by positivity
 have h1:(1/2:ℝ)*∑ j∈Finset.Icc 1 n,(1:ℝ)/D ^ j≤1/D:=by
  have h2:(0:ℝ)≤1/D ^ (n+1):=by positivity
  nlinarith
 have:(2:ℝ)*(1/D)=2/D:=by ring
 linarith
lemma exp_one_lt_three:Real.exp 1<3:=by
 linarith [Real.exp_one_lt_d9]
lemma eg {b:ℕ} (hb:3≤b):Real.exp 1≤(b:ℝ):=by
 have:(3:ℝ)≤(b:ℝ):=by exact_mod_cast hb
 linarith [exp_one_lt_three]
structure aP (b:ℕ) (z:ℝ) where
 hb:1000≤b
 hz:(b:ℝ) ^ 100≤z
 h:ℕ
 R:ℕ
 j4:(b:ℝ) ^ 10*(((h+1:ℕ):ℝ) ^ 6)*(((b ^ 6:ℕ):ℝ) ^ h)≤z
 j9:z<(b:ℝ) ^ 10*(((h+2:ℕ):ℝ) ^ 6)*(((b ^ 6:ℕ):ℝ) ^ (h+1))
 j7:R=Nat.floor (z/(((b ^ 6:ℕ):ℝ) ^ h))
namespace aP
variable {b:ℕ} {z:ℝ} (P:aP b z)
def m:ℕ:=P.R*(b ^ 6) ^ P.h
def r (j:ℕ):ℕ:=P.R*(b ^ 6) ^ (P.h-j)
def K (j:ℕ):ℕ:=P.r j/(b*(j+1) ^ 2)
def dM (j:ℕ):ℕ:=P.r j/(b ^ 3*(j+1) ^ 5)
noncomputable def eZ (j:ℕ):ℝ:=(P.r j:ℝ)/((b:ℝ) ^ 3*((j+1:ℕ):ℝ) ^ 5)
def w (_:aP b z) (j:ℕ):ℕ:=b4 b j
def g:ℕ:=16*∑ j∈Finset.Icc 1 P.h,P.r j*P.w j
lemma fk:10≤P.h:=by
 by_contra l8
 have hle:P.h+1≤10:=by omega
 have lR:=P.hb
 have On:(11:ℝ) ^ 6≤(b:ℝ) ^ 30:=by
  have:(11:ℕ) ^ 6≤1000 ^ 3:=by norm_num
  have h1:(1000:ℕ) ^ 3≤1000 ^ 30:=Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have h2:(1000:ℕ) ^ 30≤b ^ 30:=Nat.pow_le_pow_left lR 30
  exact_mod_cast (this.trans h1).trans h2
 have KH:(b:ℝ) ^ 10*(((P.h+2:ℕ):ℝ) ^ 6)*(((b ^ 6:ℕ):ℝ) ^ (P.h+1))≤
   (b:ℝ) ^ 100:=by
  have ly:(((P.h+2:ℕ):ℝ) ^ 6)≤(11:ℝ) ^ 6:=by
   exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show P.h+2≤11 by omega)) 6
  have Ml:(1:ℝ)≤((b ^ 6:ℕ):ℝ):=by
   exact_mod_cast one_le_pow₀ (show 1≤b by omega)
  have Ix:(((b ^ 6:ℕ):ℝ) ^ (P.h+1))≤(((b ^ 6:ℕ):ℝ) ^ 10):=
   pow_le_pow_right₀ Ml hle
  calc (b : ℝ) ^ 10 * (((P.h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (P.h + 1))
    ≤(b:ℝ) ^ 10*(11:ℝ) ^ 6*(((b ^ 6:ℕ):ℝ) ^ 10):=by
        gcongr
   _ ≤ (b : ℝ) ^ 10 * (b : ℝ) ^ 30 * (b : ℝ) ^ 60 := by
        push_cast
        rw [show ((b:ℝ) ^ 6) ^ 10=(b:ℝ) ^ 60 by ring]
        gcongr
   _=(b:ℝ) ^ 100:=by ring
 linarith [P.j9,P.hz]
lemma jQ:(0:ℝ)<((b ^ 6:ℕ):ℝ) ^ P.h:=by
 have qO:0<b:=lt_of_lt_of_le (by norm_num) P.hb; positivity
lemma kN:b ^ 10*(P.h+1) ^ 6≤P.R:=by
 rw [P.j7]
 apply Nat.le_floor
 rw [le_div_iff₀ P.jQ]
 exact_mod_cast P.j4
lemma kX:P.R<b ^ 16*(P.h+2) ^ 6:=by
 rw [P.j7]
 apply (Nat.floor_lt ?_).mpr
 ·rw [div_lt_iff₀ P.jQ]
  calc z<(b:ℝ) ^ 10*(((P.h+2:ℕ):ℝ) ^ 6)*(((b ^ 6:ℕ):ℝ) ^ (P.h+1)):=P.j9
   _ = ((b ^ 16 * (P.h + 2) ^ 6 : ℕ) : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ P.h) := by
        push_cast; ring
 ·have qO:(0:ℝ)≤(b:ℝ) ^ 100:=by positivity
  exact div_nonneg (qO.trans P.hz) P.jQ.le
lemma kn:0<P.R:=by
 have qO:0<b:=lt_of_lt_of_le (by norm_num) P.hb
 exact lt_of_lt_of_le (Nat.mul_pos (pow_pos qO 10) (pow_pos (Nat.succ_pos P.h) 6)) P.kN
lemma m_pos:0<P.m:=by
 have qO:0<b:=lt_of_lt_of_le (by norm_num) P.hb
 exact Nat.mul_pos P.kn (pow_pos (pow_pos qO 6) P.h)
lemma kk:(P.m:ℝ)≤z:=by
 have h1:(P.R:ℝ)≤z/(((b ^ 6:ℕ):ℝ) ^ P.h):=by
  rw [P.j7]
  have qO:(0:ℝ)≤(b:ℝ) ^ 100:=by positivity
  exact Nat.floor_le (div_nonneg (qO.trans P.hz) P.jQ.le)
 have h2:=(le_div_iff₀ P.jQ).mp h1
 simpa [m,Nat.cast_mul,Nat.cast_pow] using h2
lemma kY:(1-1/(b:ℝ) ^ 10)*z≤(P.m:ℝ):=by
 have h1:z/(((b ^ 6:ℕ):ℝ) ^ P.h)-1<(P.R:ℝ):=by
  rw [P.j7]; exact Nat.sub_one_lt_floor _
 have rR:=P.jQ
 have h2:z-(((b ^ 6:ℕ):ℝ) ^ P.h)<(P.m:ℝ):=by
  have hmul:=mul_lt_mul_of_pos_right h1 rR
  have:(z/(((b ^ 6:ℕ):ℝ) ^ P.h)-1)*(((b ^ 6:ℕ):ℝ) ^ P.h)=
    z-(((b ^ 6:ℕ):ℝ) ^ P.h):=by field_simp
  rw [this] at hmul
  simpa [m,Nat.cast_mul,Nat.cast_pow] using hmul
 have r4:(0:ℝ)<(b:ℝ) ^ 10:=by have:=P.hb; positivity
 have h3:(b:ℝ) ^ 10*(((b ^ 6:ℕ):ℝ) ^ P.h)≤z:=by
  have Hs:(1:ℝ)≤(((P.h+1:ℕ):ℝ) ^ 6):=
   one_le_pow₀ (by exact_mod_cast Nat.succ_pos P.h)
  have Fi:(b:ℝ) ^ 10*1≤(b:ℝ) ^ 10*(((P.h+1:ℕ):ℝ) ^ 6):=
   mul_le_mul_of_nonneg_left Hs r4.le
  have JT:=mul_le_mul_of_nonneg_right Fi rR.le
  linarith [P.j4]
 have h4:(((b ^ 6:ℕ):ℝ) ^ P.h)≤z/(b:ℝ) ^ 10:=(le_div_iff₀' r4).mpr h3
 have h5:(1-1/(b:ℝ) ^ 10)*z=z-z/(b:ℝ) ^ 10:=by ring
 linarith
lemma jx:(P.h:ℝ)≤Real.log (P.m:ℝ):=by
 have EB:(0:ℝ)<(P.m:ℝ):=by exact_mod_cast P.m_pos
 rw [Real.le_log_iff_exp_le EB,show Real.exp (P.h:ℝ)=(Real.exp 1) ^ P.h by
  rw [← Real.exp_nat_mul,mul_one]]
 have he:Real.exp 1≤((b ^ 6:ℕ):ℝ):=by
  have:=P.hb
  calc Real.exp 1≤(b:ℝ):=eg (by omega)
   _ ≤ ((b ^ 6 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_self_pow (by norm_num:6≠0) b
 calc (Real.exp 1) ^ P.h ≤ (((b ^ 6 : ℕ) : ℝ) ^ P.h) :=
       pow_le_pow_left₀ (Real.exp_pos 1).le he P.h
  _ ≤ (P.m : ℝ) := by
       exact_mod_cast Nat.le_mul_of_pos_left _ P.kn
lemma r_zero:P.r 0=P.m:=rfl
lemma kH:P.r P.h=P.R:=by simp [r]
lemma c5 {j:ℕ} (hj:j≤P.h):P.r j*(b ^ 6) ^ j=P.m:=by
 simp only [r,m,mul_assoc,← pow_add,Nat.sub_add_cancel hj]
lemma jN {j:ℕ} (hj:j<P.h):P.r j=P.r (j+1)*b ^ 6:=by
 simp only [r,mul_assoc,← pow_succ,show P.h-(j+1)+1=P.h-j by omega]
lemma kC (j:ℕ):P.R≤P.r j:=by
 have qO:0<b:=lt_of_lt_of_le (by norm_num) P.hb
 exact Nat.le_mul_of_pos_right _ (pow_pos (pow_pos qO 6) _)
lemma r_pos (j:ℕ):0<P.r j:=lt_of_lt_of_le P.kn (P.kC j)
lemma kF {j:ℕ} (o1:j≤P.h):b ^ 9*(j+1) ^ 4≤P.K j:=by
 unfold K
 have pI:0<b*(j+1) ^ 2:=by have:=P.hb; positivity
 rw [Nat.le_div_iff_mul_le pI]
 calc b ^ 9*(j+1) ^ 4*(b*(j+1) ^ 2)=b ^ 10*(j+1) ^ 6:=by ring
  _≤b ^ 10*(P.h+1) ^ 6:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
  _≤P.R:=P.kN
  _≤P.r j:=P.kC j
lemma ic {j:ℕ} (o1:j≤P.h):16≤P.K j:=by
 have lR:=P.hb
 have h1:16≤b ^ 9*(j+1) ^ 4:=by
  have:1000≤b ^ 9:=le_trans lR (Nat.le_self_pow (by norm_num:9≠0) b)
  have:1≤(j+1) ^ 4:=one_le_pow₀ (by omega)
  nlinarith
 exact h1.trans (P.kF o1)
lemma jR {j:ℕ} (o1:j≤P.h):
  (P.r j:ℝ)/(2*(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2))≤(P.K j:ℝ):=by
 have lR:=P.hb
 set q:ℕ:=b*(j+1) ^ 2
 have hq:0<q:=by positivity
 have LK:=P.ic o1
 have hdiv:P.r j<(P.K j+1)*q:=by
  have:=Nat.div_add_mod (P.r j) q
  have:=Nat.mod_lt (P.r j) hq
  change P.r j<(P.r j/q+1)*q
  nlinarith
 have Nh:P.r j≤2*P.K j*q:=by nlinarith
 have HC:(0:ℝ)<2*(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2):=by positivity
 rw [div_le_iff₀ HC]
 have:(P.r j:ℝ)≤(2*P.K j*q:ℕ):=by exact_mod_cast Nh
 simp only [q,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at this
 linarith
lemma kp (j:ℕ):
  (P.K j:ℝ)≤(P.r j:ℝ)/((b:ℝ)*(((j+1:ℕ):ℝ) ^ 2)):=by
 have lR:=P.hb
 have pI:(0:ℝ)<(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2):=by positivity
 rw [le_div_iff₀ pI]
 have m0:P.K j*(b*(j+1) ^ 2)≤P.r j:=Nat.div_mul_le_self _ _
 exact_mod_cast m0
lemma jY (j:ℕ):(P.dM j:ℝ)≤P.eZ j:=by
 have lR:=P.hb
 unfold eZ dM
 have pI:(0:ℝ)<(b:ℝ) ^ 3*(((j+1:ℕ):ℝ) ^ 5):=by positivity
 rw [le_div_iff₀ pI]
 exact_mod_cast Nat.div_mul_le_self (P.r j) (b ^ 3*(j+1) ^ 5)
lemma iE (j:ℕ):P.eZ j<((P.dM j+1:ℕ):ℝ):=by
 have lR:=P.hb
 unfold eZ dM
 set q:=b ^ 3*(j+1) ^ 5
 have hq:0<q:=by positivity
 have pI:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq
 rw [div_lt_iff₀ (by simpa [q] using pI)]
 have m0:P.r j<(P.r j/q+1)*q:=by
  have:=Nat.div_add_mod (P.r j) q
  have:=Nat.mod_lt (P.r j) hq
  nlinarith
 have:(P.r j:ℝ)<((P.r j/q+1)*q:ℕ):=by exact_mod_cast m0
 simpa [q,Nat.cast_mul,Nat.cast_add,Nat.cast_pow] using this
lemma ib {j:ℕ} (o1:j≤P.h):
  (P.dM j:ℝ)/(P.K j:ℝ)≤2/((b:ℝ) ^ 2*(((j+1:ℕ):ℝ) ^ 3)):=by
 have lR:=P.hb
 have nP:(0:ℝ)<(P.K j:ℝ):=by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.ic o1)
 have Fl:(0:ℝ)<(P.r j:ℝ):=by exact_mod_cast P.r_pos j
 have HB:=P.jR o1
 have BN:=P.jY j
 unfold eZ at BN
 rw [div_le_iff₀ nP]
 have h1:(P.dM j:ℝ)≤(P.r j:ℝ)/((b:ℝ) ^ 3*(((j+1:ℕ):ℝ) ^ 5)):=BN
 have h2:(P.r j:ℝ)/((b:ℝ) ^ 3*(((j+1:ℕ):ℝ) ^ 5))=
   2/((b:ℝ) ^ 2*(((j+1:ℕ):ℝ) ^ 3))*
    ((P.r j:ℝ)/(2*(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2))):=by
  field_simp
 have h3:2/((b:ℝ) ^ 2*(((j+1:ℕ):ℝ) ^ 3))*
    ((P.r j:ℝ)/(2*(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2)))≤
   2/((b:ℝ) ^ 2*(((j+1:ℕ):ℝ) ^ 3))*(P.K j:ℝ):=
  mul_le_mul_of_nonneg_left HB (by positivity)
 linarith
lemma kA {j:ℕ} (o1:j≤P.h):P.dM j<P.K j:=by
 have lR:=P.hb
 have nP:(0:ℝ)<(P.K j:ℝ):=by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.ic o1)
 have h:=P.ib o1
 have l8:2/((b:ℝ) ^ 2*(((j+1:ℕ):ℝ) ^ 3))<1:=by
  rw [div_lt_one (by positivity)]
  have:(1000:ℝ)≤(b:ℝ):=by exact_mod_cast lR
  have:(1:ℝ)≤(((j+1:ℕ):ℝ) ^ 3):=one_le_pow₀ (by exact_mod_cast Nat.succ_pos j)
  nlinarith
 have:(P.dM j:ℝ)<(P.K j:ℝ):=(div_lt_one nP).mp (h.trans_lt l8)
 exact_mod_cast this
lemma ki {j:ℕ} (o1:j≤P.h):
  Real.exp 2*2 ^ 16*(P.r j:ℝ)/(P.K j:ℝ)*
   ((P.dM j:ℝ)/(P.K j:ℝ)) ^ 6≤1/4:=by
 have lR:=P.hb
 have nP:(0:ℝ)<(P.K j:ℝ):=by exact_mod_cast lt_of_lt_of_le (by norm_num) (P.ic o1)
 have Om:(P.r j:ℝ)/(P.K j:ℝ)≤2*(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2):=by
  have HB:=P.jR o1
  rw [div_le_iff₀ nP]
  rw [div_le_iff₀ (by positivity)] at HB
  linarith
 have Oc:=P.ib o1
 have yF:Real.exp 2≤9:=by
  have:Real.exp 2=Real.exp 1*Real.exp 1:=by rw [← Real.exp_add]; norm_num
  have he:=exp_one_lt_three
  have OC:=(Real.exp_pos 1).le
  nlinarith
 have lL:Real.exp 2*2 ^ 16*((P.r j:ℝ)/(P.K j:ℝ))*
    ((P.dM j:ℝ)/(P.K j:ℝ)) ^ 6≤
   9*2 ^ 16*(2*(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2))*
    (2/((b:ℝ) ^ 2*(((j+1:ℕ):ℝ) ^ 3))) ^ 6:=by
  gcongr
 have JU:9*2 ^ 16*(2*(b:ℝ)*(((j+1:ℕ):ℝ) ^ 2))*
    (2/((b:ℝ) ^ 2*(((j+1:ℕ):ℝ) ^ 3))) ^ 6=
   75497472/((b:ℝ) ^ 11*(((j+1:ℕ):ℝ) ^ 16)):=by
  field_simp; ring
 have uW:75497472/((b:ℝ) ^ 11*(((j+1:ℕ):ℝ) ^ 16))≤(1/4:ℝ):=by
  rw [div_le_iff₀ (by positivity)]
  have Mu:(1000:ℝ) ^ 11≤(b:ℝ) ^ 11:=
   pow_le_pow_left₀ (by norm_num) (by exact_mod_cast lR) 11
  have Mw:(1:ℝ)≤(((j+1:ℕ):ℝ) ^ 16):=
   one_le_pow₀ (by exact_mod_cast Nat.succ_pos j)
  nlinarith
 rw [mul_div_assoc]
 linarith
lemma k1:16*(P.m:ℝ)/(b:ℝ) ^ 6≤(P.g:ℝ):=by
 have lR:=P.hb
 have hh:=P.fk
 have mg:1∈Finset.Icc 1 P.h:=Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
 have nw:P.r 1*P.w 1≤∑ j∈Finset.Icc 1 P.h,P.r j*P.w j:=
  Finset.single_le_sum (f:=fun j=>P.r j*P.w j) (fun _ _=>Nat.zero_le _) mg
 have Im:P.w 1=1:=by simp [w,b4]
 have NN:P.r 1*b ^ 6=P.m:=by simpa using P.c5 (show 1≤P.h by omega)
 have hg:16*P.m≤P.g*b ^ 6:=by
  unfold g; rw [Im,mul_one] at nw
  calc 16*P.m=16*(P.r 1*b ^ 6):=by rw [NN]
   _≤16*((∑ j∈Finset.Icc 1 P.h,P.r j*P.w j)*b ^ 6):=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ nw)
   _=(16*∑ j∈Finset.Icc 1 P.h,P.r j*P.w j)*b ^ 6:=by ring
 rw [div_le_iff₀ (by positivity)]
 exact_mod_cast hg
lemma kW:(P.g:ℝ)≤64*(P.m:ℝ)/(b:ℝ) ^ 6:=by
 have lR:=P.hb
 set D:ℝ:=(b:ℝ) ^ 6
 have hD:2≤D:=by
  have:(1000:ℝ)≤(b:ℝ):=by exact_mod_cast lR
  have:(1000:ℝ) ^ 6≤D:=pow_le_pow_left₀ (by norm_num) this 6
  linarith
 have nw:∀ j∈Finset.Icc 1 P.h,
   (P.r j:ℝ)*(P.w j:ℝ)≤
     (P.m:ℝ)/D*(1/(j:ℝ) ^ 2)+(P.m:ℝ)*(1/D ^ j):=by
  intro j hj
  obtain ⟨NI,o1⟩:=Finset.mem_Icc.mp hj
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:j≠0)
  have hw:=gw b k
  have wA:(P.r (k+1):ℝ)*D ^ (k+1)=(P.m:ℝ):=by
   have:=P.c5 o1
   simpa [D,Nat.cast_mul,Nat.cast_pow] using congrArg (Nat.cast:ℕ→ℝ) this
  have NK:(P.r (k+1):ℝ)*D ^ k=(P.m:ℝ)/D:=by
   rw [eq_div_iff (by linarith)]
   rw [mul_assoc,← pow_succ]
   exact wA
  have Mc:(P.r (k+1):ℝ)=(P.m:ℝ)/D ^ (k+1):=by
   rw [eq_div_iff (by positivity)]
   exact wA
  have Ee:(P.w (k+1):ℝ)≤D ^ k/(((k+1:ℕ):ℝ) ^ 2)+1:=by
   simpa [w,D,Nat.cast_pow] using hw
  calc (P.r (k + 1) : ℝ) * (P.w (k + 1) : ℝ)
    ≤(P.r (k+1):ℝ)*(D ^ k/(((k+1:ℕ):ℝ) ^ 2)+1):=
        mul_le_mul_of_nonneg_left Ee (by positivity)
   _=((P.r (k+1):ℝ)*D ^ k)/(((k+1:ℕ):ℝ) ^ 2)+(P.r (k+1):ℝ):=by ring
   _ = (P.m : ℝ) / D * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) + (P.m : ℝ) * (1 / D ^ (k + 1)) := by
        rw [NK,Mc]; ring
 have hsum:(∑ j∈Finset.Icc 1 P.h,(P.r j:ℝ)*(P.w j:ℝ))≤4*(P.m:ℝ)/D:=by
  calc (∑ j ∈ Finset.Icc 1 P.h, (P.r j : ℝ) * (P.w j : ℝ))
    ≤∑ j∈Finset.Icc 1 P.h,
        ((P.m:ℝ)/D*(1/(j:ℝ) ^ 2)+(P.m:ℝ)*(1/D ^ j)):=
        Finset.sum_le_sum nw
   _ = (P.m : ℝ) / D * (∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / (j : ℝ) ^ 2) +
        (P.m:ℝ)*(∑ j∈Finset.Icc 1 P.h,(1:ℝ)/D ^ j):=by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
   _ ≤ (P.m : ℝ) / D * 2 + (P.m : ℝ) * (2 / D) := by
        have:=ip P.h
        have:=fJ hD P.h
        gcongr
   _=4*(P.m:ℝ)/D:=by ring
 have Bi:(P.g:ℝ)=16*∑ j∈Finset.Icc 1 P.h,(P.r j:ℝ)*(P.w j:ℝ):=by
  simp [g,Nat.cast_mul,Nat.cast_sum]
 rw [Bi]
 change 16*_≤64*(P.m:ℝ)/D
 have:16*(4*(P.m:ℝ)/D)=64*(P.m:ℝ)/D:=by ring
 linarith
lemma dy:
  ((∑ j∈Finset.Icc 1 P.h,P.K j*(b ^ 6) ^ j:ℕ):ℝ)≤(P.m:ℝ)/(b:ℝ):=by
 have lR:=P.hb
 rw [Nat.cast_sum]
 simp only [Nat.cast_mul,Nat.cast_pow (b ^ 6)]
 calc ∑ j∈Finset.Icc 1 P.h,(P.K j:ℝ)*(((b ^ 6:ℕ):ℝ) ^ j)
   ≤∑ j∈Finset.Icc 1 P.h,(P.m:ℝ)/(b:ℝ)*(1/(((j+1:ℕ):ℝ) ^ 2)):=by
       apply Finset.sum_le_sum
       intro j hj
       have o1:=(Finset.mem_Icc.mp hj).2
       have hK:=P.kp j
       have wA:(P.r j:ℝ)*(((b ^ 6:ℕ):ℝ) ^ j)=(P.m:ℝ):=by
        exact_mod_cast P.c5 o1
       calc (P.K j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)
         ≤(P.r j:ℝ)/((b:ℝ)*(((j+1:ℕ):ℝ) ^ 2))*(((b ^ 6:ℕ):ℝ) ^ j):=
             mul_le_mul_of_nonneg_right hK (by positivity)
        _ = ((P.r j : ℝ) * (((b ^ 6 : ℕ) : ℝ) ^ j)) / (b : ℝ) *
              (1/(((j+1:ℕ):ℝ) ^ 2)):=by ring
        _=(P.m:ℝ)/(b:ℝ)*(1/(((j+1:ℕ):ℝ) ^ 2)):=by rw [wA]
  _ = (P.m : ℝ) / (b : ℝ) * ∑ j ∈ Finset.Icc 1 P.h, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
       rw [← Finset.mul_sum]
  _ ≤ (P.m : ℝ) / (b : ℝ) * 1 := by
       exact mul_le_mul_of_nonneg_left (dF P.h) (by positivity)
  _=(P.m:ℝ)/(b:ℝ):=mul_one _
lemma fZ:
  (∑ j∈Finset.Icc 1 P.h,P.K j*(b ^ 6) ^ j)*b≤P.m:=by
 have lR:=P.hb
 have h:=(le_div_iff₀ (by positivity:(0:ℝ)<(b:ℝ))).mp P.dy
 exact_mod_cast h
lemma gU {j:ℕ} (hj:j<P.h):
  P.eZ (j+1)=(P.r j:ℝ)/((b:ℝ) ^ 9*(((j+2:ℕ):ℝ) ^ 5)):=by
 have lR:=P.hb
 have o9:(P.r j:ℝ)=(P.r (j+1):ℝ)*(b:ℝ) ^ 6:=by
  exact_mod_cast P.jN hj
 unfold eZ
 rw [o9,show j+1+1=j+2 by omega]
 field_simp
lemma eU {j:ℕ}:
  (2:ℝ) ^ 16*(1/(b:ℝ) ^ 39) ^ (8*P.w j)≤(1/(b:ℝ) ^ 39) ^ (P.w j):=by
 have lR:=P.hb
 have Im:1≤P.w j:=iR b j (by omega)
 have l9:(1/(b:ℝ) ^ 39) ^ (8*P.w j)=
   (1/(b:ℝ) ^ 39) ^ (7*P.w j)*(1/(b:ℝ) ^ 39) ^ (P.w j):=by
  rw [← pow_add,show 7*P.w j+P.w j=8*P.w j by omega]
 rw [l9,← mul_assoc]
 apply mul_le_of_le_one_left (by positivity)
 have h1:(1/(b:ℝ) ^ 39) ^ (7*P.w j)≤(1/(b:ℝ) ^ 39) ^ 1:=by
  apply pow_le_pow_of_le_one (by positivity) _ (by omega)
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by exact_mod_cast (show 1≤b by omega))
 have h2:(2:ℝ) ^ 16≤(b:ℝ) ^ 39:=by
  have:(1000:ℝ)≤(b:ℝ):=by exact_mod_cast lR
  have:(1000:ℝ) ^ 39≤(b:ℝ) ^ 39:=pow_le_pow_left₀ (by norm_num) this 39
  linarith [show (2:ℝ) ^ 16≤(1000:ℝ) ^ 39 by norm_num]
 have h3:(2:ℝ) ^ 16*(1/(b:ℝ) ^ 39)≤1:=by
  rw [mul_one_div,div_le_one (by positivity)]; exact h2
 nlinarith
lemma fH (P:aP b z) (k:ℕ):
  (1/(b:ℝ) ^ 39) ^ k≤Real.exp (-(k:ℝ)):=by
 have lR:=P.hb
 have h1:1/(b:ℝ) ^ 39≤Real.exp (-1):=by
  rw [Real.exp_neg,← one_div,one_div_le_one_div (by positivity) (Real.exp_pos 1)]
  exact (eg (b:=b) (by omega)).trans
   (by exact_mod_cast Nat.le_self_pow (by norm_num:39≠0) b)
 calc (1/(b:ℝ) ^ 39) ^ k≤(Real.exp (-1)) ^ k:=pow_le_pow_left₀ (by positivity) h1 k
  _=Real.exp (-(k:ℝ)):=by rw [← Real.exp_nat_mul]; ring_nf
lemma i8 (j:ℕ):
  Real.exp 1*(b:ℝ) ^ 9*(((j+2:ℕ):ℝ) ^ 5)*
   (1/(b:ℝ) ^ 39) ^ (P.w j)≤Real.exp (-(P.w j:ℝ)):=by
 have lR:=P.hb
 have q9:max 1 j≤P.w j:=jf b j (by omega)
 have Im:1≤P.w j:=le_trans (le_max_left _ _) q9
 have M9:j+2≤3*P.w j:=by omega
 have FO:(P.w j:ℝ) ^ 5≤(b:ℝ) ^ (5*P.w j):=by
  have Nx:(P.w j:ℝ)≤Real.exp (P.w j:ℝ):=by linarith [Real.add_one_le_exp (P.w j:ℝ)]
  have ND:Real.exp (P.w j:ℝ)≤(b:ℝ) ^ (P.w j):=by
   rw [show Real.exp (P.w j:ℝ)=(Real.exp 1) ^ P.w j by rw [← Real.exp_nat_mul,mul_one]]
   exact pow_le_pow_left₀ (Real.exp_pos 1).le (eg (by omega)) _
  calc (P.w j:ℝ) ^ 5≤((b:ℝ) ^ (P.w j)) ^ 5:=pow_le_pow_left₀ (by positivity) (Nx.trans ND) 5
   _=(b:ℝ) ^ (5*P.w j):=by rw [← pow_mul,mul_comm]
 have Kx:Real.exp (P.w j:ℝ)≤(b:ℝ) ^ (P.w j):=by
  rw [show Real.exp (P.w j:ℝ)=(Real.exp 1) ^ P.w j by rw [← Real.exp_nat_mul,mul_one]]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (eg (by omega)) _
 rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
 have h1:Real.exp 1≤3:=exp_one_lt_three.le
 have h2:(((j+2:ℕ):ℝ) ^ 5)≤243*(b:ℝ) ^ (5*P.w j):=by
  calc (((j + 2 : ℕ) : ℝ) ^ 5) ≤ (3 * (P.w j : ℝ)) ^ 5 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast M9) 5
   _=243*(P.w j:ℝ) ^ 5:=by ring
   _≤243*(b:ℝ) ^ (5*P.w j):=by linarith
 have M3:(729:ℝ)≤(b:ℝ):=by exact_mod_cast (show 729≤b by omega)
 have H7:Real.exp 1*(b:ℝ) ^ 9*(((j+2:ℕ):ℝ) ^ 5)*Real.exp (P.w j:ℝ)≤
   (b:ℝ) ^ (10+6*P.w j):=by
  calc Real.exp 1*(b:ℝ) ^ 9*(((j+2:ℕ):ℝ) ^ 5)*Real.exp (P.w j:ℝ)
    ≤3*(b:ℝ) ^ 9*(243*(b:ℝ) ^ (5*P.w j))*(b:ℝ) ^ (P.w j):=by gcongr
   _=729*(b:ℝ) ^ (9+6*P.w j):=by ring
   _≤(b:ℝ)*(b:ℝ) ^ (9+6*P.w j):=by gcongr
   _=(b:ℝ) ^ (10+6*P.w j):=by ring
 have o3:10+6*P.w j≤39*P.w j:=by omega
 have hpow:(b:ℝ) ^ (10+6*P.w j)≤(b:ℝ) ^ (39*P.w j):=
  pow_le_pow_right₀ (by exact_mod_cast (show 1≤b by omega)) o3
 have uE:(1/(b:ℝ) ^ 39) ^ (P.w j)=1/(b:ℝ) ^ (39*P.w j):=by
  rw [one_div_pow,← pow_mul]
 rw [uE,show ∀ a c d:ℝ,a*(1/c)*d=a*d/c by intros; ring,
  div_le_one (by positivity)]
 exact H7.trans hpow
lemma gR {j:ℕ} (hj:j<P.h):
  (P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7))≤P.eZ (j+1)*(P.w j:ℝ):=by
 have lR:=P.hb
 rw [P.gU hj]
 have OH:(P.m:ℝ)/((b:ℝ) ^ 6*(((P.h+2:ℕ):ℝ) ^ 2))≤(P.r j:ℝ)*(P.w j:ℝ):=by
  rw [div_le_iff₀ (by positivity)]
  cases j with
  | zero=>
   rw [P.r_zero]
   have NH:P.w 0=1:=rfl
   rw [NH,Nat.cast_one,mul_one]
   have qO:0<b:=by omega
   have:(1:ℝ)≤(b:ℝ) ^ 6*(((P.h+2:ℕ):ℝ) ^ 2):=by
    exact_mod_cast Nat.succ_le_of_lt (show 0<b ^ 6*(P.h+2) ^ 2 by positivity)
   nlinarith
  | succ k=>
   have hw:=cb b k
   have wA:=P.c5 (show k+1≤P.h by omega)
   have m0:P.m≤P.r (k+1)*P.w (k+1)*(b ^ 6*(k+1) ^ 2):=by
    rw [← wA]
    calc P.r (k+1)*(b ^ 6) ^ (k+1)
      =P.r (k+1)*(b ^ 6) ^ k*b ^ 6:=by ring
     _≤P.r (k+1)*(b4 b (k+1)*(k+1) ^ 2)*b ^ 6:=by gcongr
     _=P.r (k+1)*P.w (k+1)*(b ^ 6*(k+1) ^ 2):=by dsimp [w]; ring
   have vP:P.m≤P.r (k+1)*P.w (k+1)*(b ^ 6*(P.h+2) ^ 2):=
    m0.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
   exact_mod_cast vP
 have o1:(((j+2:ℕ):ℝ) ^ 5)≤(((P.h+2:ℕ):ℝ) ^ 5):=
  pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show j+2≤P.h+2 by omega)) 5
 calc (P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))
   = ((P.m : ℝ) / ((b : ℝ) ^ 6 * (((P.h + 2 : ℕ) : ℝ) ^ 2))) /
       ((b:ℝ) ^ 9*(((P.h+2:ℕ):ℝ) ^ 5)):=by ring
  _ ≤ ((P.r j : ℝ) * (P.w j : ℝ)) / ((b : ℝ) ^ 9 * (((j + 2 : ℕ) : ℝ) ^ 5)) := by
       gcongr
  _=(P.r j:ℝ)/((b:ℝ) ^ 9*(((j+2:ℕ):ℝ) ^ 5))*(P.w j:ℝ):=by ring
lemma kB:
  (P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8))≤(P.w P.h:ℝ):=by
 have lR:=P.hb
 have hh:=P.fk
 obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:P.h≠0)
 have hw:=cb b k
 change (b ^ 6) ^ k≤b4 b k.succ*k.succ ^ 2 at hw
 rw [← hk] at hw
 have m0:P.m≤P.R*P.w P.h*(b ^ 6*P.h ^ 2):=by
  unfold m
  conv_lhs=>rw [hk,pow_succ]
  calc P.R*((b ^ 6) ^ k*b ^ 6)
    =P.R*(b ^ 6) ^ k*b ^ 6:=by ring
   _≤P.R*(b4 b P.h*P.h ^ 2)*b ^ 6:=by
        gcongr
   _=P.R*P.w P.h*(b ^ 6*P.h ^ 2):=by dsimp [w]; ring
 have hR:=P.kX.le
 have vP:P.m≤P.w P.h*(b ^ 22*(P.h+2) ^ 8):=by
  calc P.m≤P.R*P.w P.h*(b ^ 6*P.h ^ 2):=m0
   _≤(b ^ 16*(P.h+2) ^ 6)*P.w P.h*(b ^ 6*(P.h+2) ^ 2):=by gcongr; omega
   _=P.w P.h*(b ^ 22*(P.h+2) ^ 8):=by ring
 rw [div_le_iff₀ (by positivity)]
 exact_mod_cast vP
lemma fU (h : ℕ) (hh : 10 ≤ h) : (h + 2) ^ 18 ≤ 1000 ^ h := by
 induction h with
 | zero=>omega
 | succ n ih=>
  by_cases hn:n=9
  ·subst hn
   calc (9 + 1 + 2) ^ 18 = (12 ^ 3) ^ 6 := by ring
    _≤1000 ^ 9:=by
         calc (12 ^ 3) ^ 6 = ((12 ^ 3) ^ 2) ^ 3 := by ring
          _ ≤ (1000 ^ 3) ^ 3 := by
               apply Nat.pow_le_pow_left; norm_num
          _=1000 ^ 9:=by ring
    _≤1000 ^ 10:=Nat.pow_le_pow_right (by norm_num) (by norm_num)
  ·have MT:=ih (by omega)
   have Nz:13 ^ 18≤1000*12 ^ 18:=by
    have h9:13 ^ 9≤30*12 ^ 9:=by
     have h3:13 ^ 3≤3*12 ^ 3:=by norm_num
     calc 13 ^ 9=(13 ^ 3) ^ 3:=by ring
      _≤(3*12 ^ 3) ^ 3:=Nat.pow_le_pow_left h3 3
      _=27*12 ^ 9:=by ring
      _≤30*12 ^ 9:=by omega
    calc 13 ^ 18=(13 ^ 9) ^ 2:=by ring
     _≤(30*12 ^ 9) ^ 2:=Nat.pow_le_pow_left h9 2
     _=900*12 ^ 18:=by ring
     _≤1000*12 ^ 18:=by omega
   have hmul:(n+1+2) ^ 18*12 ^ 18≤1000*(n+2) ^ 18*12 ^ 18:=by
    calc (n+1+2) ^ 18*12 ^ 18
      =((n+3)*12) ^ 18:=by ring
     _≤(13*(n+2)) ^ 18:=Nat.pow_le_pow_left (by omega) 18
     _=13 ^ 18*(n+2) ^ 18:=by ring
     _≤(1000*12 ^ 18)*(n+2) ^ 18:=Nat.mul_le_mul_right _ Nz
     _=1000*(n+2) ^ 18*12 ^ 18:=by ring
   have DA:(n+1+2) ^ 18≤1000*(n+2) ^ 18:=
    Nat.le_of_mul_le_mul_right hmul (by positivity)
   calc (n+1+2) ^ 18≤1000*(n+2) ^ 18:=DA
    _≤1000*1000 ^ n:=Nat.mul_le_mul_left 1000 MT
    _=1000 ^ (n+1):=by ring
lemma j8:
  (P.h:ℝ)*Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7)))+
    (P.R:ℝ)*Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8)))≤
    Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*(((P.h+2:ℕ):ℝ) ^ 12))):=by
 have lR:=P.hb
 have hh:=P.fk
 set X:ℝ:=(P.m:ℝ)/((b:ℝ) ^ 30*(((P.h+2:ℕ):ℝ) ^ 12))
 have Ot:2*X≤(P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7)):=by
  simp only [X]
  rw [show 2 * ((P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) =
    (P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7))*
      (2/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 5))) by field_simp]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one (by positivity)]
  have:(1000:ℝ)≤(b:ℝ) ^ 15:=by
   exact_mod_cast le_trans lR (Nat.le_self_pow (by norm_num:15≠0) b)
  have:(1:ℝ)≤(((P.h+2:ℕ):ℝ) ^ 5):=one_le_pow₀ (by exact_mod_cast (show 1≤P.h+2 by omega))
  nlinarith
 have OK:2*X≤(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8)):=by
  simp only [X]
  rw [show 2 * ((P.m : ℝ) / ((b : ℝ) ^ 30 * (((P.h + 2 : ℕ) : ℝ) ^ 12))) =
    (P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8))*
      (2/((b:ℝ) ^ 8*(((P.h+2:ℕ):ℝ) ^ 4))) by field_simp]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one (by positivity)]
  have:(1000:ℝ)≤(b:ℝ) ^ 8:=by
   exact_mod_cast le_trans lR (Nat.le_self_pow (by norm_num:8≠0) b)
  have:(1:ℝ)≤(((P.h+2:ℕ):ℝ) ^ 4):=one_le_pow₀ (by exact_mod_cast (show 1≤P.h+2 by omega))
  nlinarith
 have tg:(P.h+P.R)*(b ^ 30*(P.h+2) ^ 12)≤P.m:=by
  have hR:=P.kX.le
  have FQ:P.h≤b ^ 16*(P.h+2) ^ 6:=by
   have:P.h≤(P.h+2) ^ 6:=le_trans (by omega) (Nat.le_self_pow (by norm_num:6≠0) (P.h+2))
   have:1≤b ^ 16:=one_le_pow₀ (by omega)
   nlinarith
  have hsum:P.h+P.R≤2*b ^ 16*(P.h+2) ^ 6:=by linarith
  have Od:(P.h+2) ^ 18≤b ^ P.h:=
   (fU P.h hh).trans (Nat.pow_le_pow_left lR P.h)
  have hpow:2*b ^ 36*b ^ P.h≤(b ^ 6) ^ P.h:=by
   have Mp:2≤b:=by omega
   have Lr:37+P.h≤6*P.h:=by omega
   calc 2*b ^ 36*b ^ P.h≤b*b ^ 36*b ^ P.h:=by gcongr
    _=b ^ (37+P.h):=by ring
    _≤b ^ (6*P.h):=Nat.pow_le_pow_right (by omega) Lr
    _=(b ^ 6) ^ P.h:=by rw [pow_mul]
  calc (P.h + P.R) * (b ^ 30 * (P.h + 2) ^ 12)
    ≤(2*b ^ 16*(P.h+2) ^ 6)*(b ^ 30*(P.h+2) ^ 12):=Nat.mul_le_mul_right _ hsum
   _=b ^ 10*(2*b ^ 36*(P.h+2) ^ 18):=by ring
   _≤b ^ 10*(2*b ^ 36*b ^ P.h):=by gcongr
   _ ≤ (b ^ 10 * (P.h + 1) ^ 6) * (b ^ 6) ^ P.h := by
        have:1≤(P.h+1) ^ 6:=one_le_pow₀ (by omega)
        have h1:b ^ 10*(2*b ^ 36*b ^ P.h)≤b ^ 10*(b ^ 6) ^ P.h:=
         Nat.mul_le_mul_left _ hpow
        have h2:b ^ 10≤b ^ 10*(P.h+1) ^ 6:=Nat.le_mul_of_pos_right _ (by omega)
        exact h1.trans (Nat.mul_le_mul_right _ h2)
   _≤P.R*(b ^ 6) ^ P.h:=Nat.mul_le_mul_right _ P.kN
 have sn:(P.h:ℝ)+(P.R:ℝ)≤X:=by
  simp only [X]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast tg
 have B0:(P.h:ℝ)+(P.R:ℝ)≤Real.exp X:=by
  linarith [Real.add_one_le_exp X]
 have Fy:Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7)))≤
   Real.exp (-(2*X)):=by
  apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
 have EJ:Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8)))≤
   Real.exp (-(2*X)):=by
  apply Real.exp_le_exp.mpr; rw [neg_div]; linarith
 calc (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
       (P.R:ℝ)*Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8)))
   ≤((P.h:ℝ)+(P.R:ℝ))*Real.exp (-(2*X)):=by nlinarith
  _≤Real.exp X*Real.exp (-(2*X)):=mul_le_mul_of_nonneg_right B0 (Real.exp_pos _).le
  _=Real.exp (-X):=by rw [← Real.exp_add]; ring_nf
  _=Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*(((P.h+2:ℕ):ℝ) ^ 12))):=by
       simp only [X,neg_div]
end aP
noncomputable def e7 (b:ℕ) (z:ℝ) (hb:1000≤b) (hz:(b:ℝ) ^ 100≤z):
  aP b z:=by
 let N:ℕ:=Nat.floor z+2
 let pred:ℕ→Prop:=fun h=>
  (b:ℝ) ^ 10*(((h+1:ℕ):ℝ) ^ 6)*(((b ^ 6:ℕ):ℝ) ^ h)≤z
 classical
 let S:Finset ℕ:=(Finset.range N).filter pred
 have uM:0∈S:=by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
  simp only [pred,zero_add,Nat.cast_one,one_pow,mul_one,pow_zero]
  exact (pow_le_pow_right₀ (by exact_mod_cast (show 1≤b by omega)) (by norm_num:10≤100)).trans hz
 let h:=S.max' ⟨0,uM⟩
 have Az:h∈S:=Finset.max'_mem S ⟨0,uM⟩
 have j4:pred h:=(Finset.mem_filter.mp Az).2
 exact
  { hb := hb
    hz:=hz
    h:=h
    R:=Nat.floor (z/(((b ^ 6:ℕ):ℝ) ^ h))
    j4:=j4
    j9:=by
     by_contra hle
     push Not at hle
     have xu:h+1<2 ^ (h+1):=Nat.lt_two_pow_self
     have Lf:2≤b ^ 6:=by
      calc 2≤b:=by omega
       _≤b ^ 6:=Nat.le_self_pow (by norm_num:6≠0) b
     have EH:((h+1:ℕ):ℝ)≤z:=by
      calc ((h + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (h + 1) := by exact_mod_cast xu.le
       _ ≤ (((b ^ 6 : ℕ) : ℝ) ^ (h + 1)) :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast Lf) _
       _ ≤ (b : ℝ) ^ 10 * (((h + 2 : ℕ) : ℝ) ^ 6) * (((b ^ 6 : ℕ) : ℝ) ^ (h + 1)) := by
            apply le_mul_of_one_le_left (by positivity)
            have qO:0<b:=by omega
            exact_mod_cast Nat.succ_le_of_lt (show 0<b ^ 10*(h+2) ^ 6 by positivity)
       _≤z:=hle
     have BY:h+1<N:=by
      have:=Nat.le_floor EH
      omega
     have ET:h+1∈S:=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr BY,hle⟩
     have F3:=Finset.le_max' S (h+1) ET
     omega
    j7:=rfl }
end aL
end
section
open Filter
open scoped Asymptotics
namespace aL
def AllMaximalCliquesAtLeast {V:Type} (G:SimpleGraph V) (k:ℝ):Prop:=
 ∀ s∈G.cliqueSizes,k≤(s:ℝ)
noncomputable def cliqueThreshold (c:ℝ) (n:ℕ):ℕ:=
 sInf {k:ℕ | ∀ G:SimpleGraph (Fin n),AllMaximalCliquesAtLeast G (k:ℝ)→
  (G.cliqueTransversalNumber:ℝ)<(1-c)*(n:ℝ)}
def fI (_:ℝ) (n:ℕ):ℝ:=(n:ℝ)
def fS:Prop:=
 ∀ c:ℝ,0<c→c<1→
  (fun n ↦ (cliqueThreshold c n:ℝ)) =Θ[atTop] fI c
end aL
end
section
namespace aL
open Filter
open scoped Asymptotics
lemma ca {V:Type*} (G:SimpleGraph V) (S:Finset V):
  Indep G S↔Gᶜ.IsClique (S:Set V):=by
 rw [SimpleGraph.isClique_compl,SimpleGraph.isIndepSet_iff]
 constructor
 ·intro h a ha b hb _
  exact h a ha b hb
 ·intro h a ha b hb
  by_cases hab:a=b
  ·subst hab
   exact G.loopless.irrefl a
  ·exact h ha hb hab
lemma bC {V:Type*} (G:SimpleGraph V) (S:Finset V):
  eM G S↔Maximal (fun T:Finset V=>Gᶜ.IsClique (T:Set V)) S:=by
 rw [gJ]
 constructor
 ·rintro ⟨hI,hM⟩
  refine ⟨(ca G S).mp hI,?_⟩
  intro T hT sY
  exact (hM T ((ca G T).mpr hT) sY).le
 ·intro h
  refine ⟨(ca G S).mpr h.1,?_⟩
  intro T hT sY
  exact le_antisymm (h.2 ((ca G T).mp hT) sY) sY
lemma dR {n:ℕ} (G:SimpleGraph (Fin n)) (r:ℝ):
  aS G r↔AllMaximalCliquesAtLeast Gᶜ r:=by
 constructor
 ·intro h k hk
  obtain ⟨S,hS,rfl⟩:=hk
  exact h S ((bC G S).mpr hS)
 ·intro h S hS
  exact h S.card ⟨S,(bC G S).mp hS,rfl⟩
lemma c8 {n:ℕ} (G:SimpleGraph (Fin n)) (h2:aS G 2)
  (T:Finset (Fin n)):
  bR G T↔Gᶜ.IsCliqueTransversal T:=by
 constructor
 ·intro h S hS
  exact h S ((bC G S).mpr hS.1)
 ·intro h S hS
  have lx:2≤S.card:=by exact_mod_cast h2 S hS
  exact h S ⟨(bC G S).mp hS,lx⟩
lemma fj {n:ℕ} (G:SimpleGraph (Fin n)):
  (∃ T:Finset (Fin n),G.IsCliqueTransversal T∧T.card=G.cliqueTransversalNumber)∧
  ∀ T:Finset (Fin n),G.IsCliqueTransversal T→G.cliqueTransversalNumber≤T.card:=by
 classical
 let K:Set ℕ:={k | ∃ T:Finset (Fin n),G.IsCliqueTransversal T∧T.card=k}
 have HR:G.IsCliqueTransversal Finset.univ:=by
  intro S hS
  have hh:=hS.2
  obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega:0<S.card)
  exact ⟨v,hv,Finset.mem_univ v⟩
 have hn:K.Nonempty:=⟨n,Finset.univ,HR,by simp⟩
 change (∃ T:Finset (Fin n),G.IsCliqueTransversal T∧T.card=sInf K)∧
  ∀ T:Finset (Fin n),G.IsCliqueTransversal T→sInf K≤T.card
 exact ⟨Nat.sInf_mem hn,fun T hT=>Nat.sInf_le ⟨T,hT,rfl⟩⟩
lemma f9 {n:ℕ} (G:SimpleGraph (Fin n))
  (h2:aS G 2):
  (∀ r,aS G r↔AllMaximalCliquesAtLeast Gᶜ r)∧
  (∀ r,bZ G r↔r≤((Gᶜ).cliqueTransversalNumber:ℝ))∧
  (∀ r,cw G r↔r<((Gᶜ).cliqueTransversalNumber:ℝ)):=by
 obtain ⟨⟨T,hT,lx⟩,EY⟩:=fj Gᶜ
 have CL:=(c8 G h2 T).mpr hT
 refine ⟨dR G,?_,?_⟩
 ·intro r
  constructor
  ·intro h
   simpa [lx] using h T CL
  ·intro h U hU
   have hc:=EY U ((c8 G h2 U).mp hU)
   exact h.trans (by exact_mod_cast hc)
 ·intro r
  constructor
  ·intro h
   simpa [lx] using h T CL
  ·intro h U hU
   have hc:=EY U ((c8 G h2 U).mp hU)
   exact h.trans_le (by exact_mod_cast hc)
lemma es {n:ℕ} (G:SimpleGraph (Fin n)):
  ∃ k∈G.cliqueSizes,k≤n:=by
 classical
 let F:Finset (Finset (Fin n)):=Finset.univ.filter fun T=>G.IsClique (T:Set (Fin n))
 have hF:F.Nonempty:=⟨∅,by simp [F]⟩
 obtain ⟨S,NW,D8⟩:=Finset.exists_maximal hF
 refine ⟨S.card,⟨S,?_,rfl⟩,by simpa using Finset.card_le_univ S⟩
 refine ⟨(Finset.mem_filter.mp NW).2,?_⟩
 intro T hT sY
 exact D8 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩) sY
lemma ea (c:ℝ) (n:ℕ):
  cliqueThreshold c n≤n+1:=by
 apply Nat.sInf_le
 intro G hG
 obtain ⟨k,hk,Ic⟩:=es G
 have h:=hG k hk
 have h':(k:ℝ)≤(n:ℝ):=by exact_mod_cast Ic
 push_cast at h
 linarith
lemma dA
  (c ε:ℝ) (_hc:0<c) (_hc1:c<1) (_he:0<ε)
  (hw:∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
    AllMaximalCliquesAtLeast G (ε*(n:ℝ))∧
    (1-c)*(n:ℝ)<(G.cliqueTransversalNumber:ℝ)):
  ∀ᶠ n:ℕ in atTop,
   ε*(n:ℝ)<(cliqueThreshold c n:ℝ)∧cliqueThreshold c n≤n+1:=by
 filter_upwards [hw] with n h
 obtain ⟨G,hG,L3⟩:=h
 refine ⟨?_,ea c n⟩
 let K:Set ℕ:={k | ∀ H:SimpleGraph (Fin n),AllMaximalCliquesAtLeast H (k:ℝ)→
  (H.cliqueTransversalNumber:ℝ)<(1-c)*(n:ℝ)}
 have hK:K.Nonempty:=by
  refine ⟨n+1,?_⟩
  intro H hH
  obtain ⟨k,hk,Ic⟩:=es H
  have hu:=hH k hk
  have Ov:(k:ℝ)≤n:=by exact_mod_cast Ic
  push_cast at hu
  linarith
 have mg:=Nat.sInf_mem hK
 change cliqueThreshold c n∈K at mg
 by_contra hn
 have hl:=le_of_not_gt hn
 have D4:AllMaximalCliquesAtLeast G (cliqueThreshold c n:ℝ):=
  fun k hk=>hl.trans (hG k hk)
 exact (not_lt_of_ge L3.le) (mg G D4)
lemma iM
  (IG:∀ c:ℝ,0<c→c<1→
    ∃ ε:ℝ,0<ε∧∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
     aS G (ε*(n:ℝ))∧aS G 2∧cw G ((1-c)*(n:ℝ))):
  fS:=by
 intro c hc xw
 obtain ⟨ε,hε,zV⟩:=IG c hc xw
 have hw:∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
   AllMaximalCliquesAtLeast G (ε*(n:ℝ))∧
   (1-c)*(n:ℝ)<(G.cliqueTransversalNumber:ℝ):=by
  filter_upwards [zV] with n hn
  obtain ⟨G,qQ,h2,nZ⟩:=hn
  obtain ⟨Gh,_,KM⟩:=f9 G h2
  exact ⟨Gᶜ,(Gh _).mp qQ,(KM _).mp nZ⟩
 have hb:=dA c ε hc xw hε hw
 refine ⟨?_,?_⟩
 ·refine Asymptotics.isBigO_iff.mpr ⟨2,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hu:(cliqueThreshold c n:ℝ)≤(n:ℝ)+1:=by
   exact_mod_cast ea c n
  have Kt:(1:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  simp only [fI]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  linarith
 ·refine Asymptotics.isBigO_iff.mpr ⟨ε⁻¹,?_⟩
  filter_upwards [hb] with n hn
  simp only [fI]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hmul:ε*(n:ℝ)≤(cliqueThreshold c n:ℝ):=hn.1.le
  calc (n:ℝ)=ε⁻¹*(ε*(n:ℝ)):=by field_simp
   _≤ε⁻¹*(cliqueThreshold c n:ℝ):=mul_le_mul_of_nonneg_left hmul (by positivity)
end aL
end
section
namespace jZ
noncomputable section
universe u
namespace bs.aI
def ah {X:Type u} [Fintype X] [DecidableEq X]
  (p:ℝ) (W:Finset X):ℝ:=
 ∏ x,if x∈W then p else 1-p
def ar {X:Type u} [Fintype X] [DecidableEq X]
  (p:ℝ) (f:Finset X→ℝ):ℝ:=
 ∑ W,ah p W*f W
def af {X:Type u} [Fintype X] [DecidableEq X]
  (p:ℝ) (P:Finset X→Prop):ℝ:=by
 classical
 exact ∑ W,if P W then ah p W else 0
end bs.aI
end
end jZ
end
section
namespace jZ
noncomputable section
namespace bs.aI
structure ag (Ω:Type*) [Fintype Ω] where
 weight:Ω→ℝ
 nonneg:∀ ω,0≤weight ω
 total:∑ ω,weight ω=1
namespace ag
def an {Ω:Type*} [Fintype Ω] (μ:ag Ω) (f:Ω→ℝ):ℝ:=
 ∑ ω,μ.weight ω*f ω
def au {Ω:Type*} [Fintype Ω] (μ:ag Ω) (P:Ω→Prop):ℝ:=by
 classical
 exact ∑ ω,if P ω then μ.weight ω else 0
end ag
end bs.aI
end
end jZ
end
noncomputable local instance pd (a:Prop):Decidable a:=Classical.propDecidable a
section
namespace jZ
open scoped BigOperators
noncomputable section
namespace bs.aI
namespace ag
variable {Ω Γ:Type*} [Fintype Ω] [Fintype Γ]
@[simp] lemma cC (μ : ag Ω) (c : ℝ) :
  μ.an (fun _=>c)=c:=by
 rw [an,← Finset.sum_mul,μ.total,one_mul]
lemma f1 (μ:ag Ω) (f g:Ω→ℝ):
  μ.an (fun ω=>f ω+g ω)=μ.an f+μ.an g:=by
 simp [an,mul_add,Finset.sum_add_distrib]
lemma iU (μ:ag Ω) (f g:Ω→ℝ):
  μ.an (fun ω=>f ω-g ω)=μ.an f-μ.an g:=by
 simp [an,mul_sub,Finset.sum_sub_distrib]
lemma fB (μ:ag Ω) (c:ℝ) (f:Ω→ℝ):
  μ.an (fun ω=>c*f ω)=c*μ.an f:=by
 simp [an,Finset.mul_sum,mul_left_comm]
lemma dd (μ:ag Ω) {f g:Ω→ℝ} (wD:∀ ω,f ω≤g ω):
  μ.an f≤μ.an g:=
 Finset.sum_le_sum fun ω _=>mul_le_mul_of_nonneg_left (wD ω) (μ.nonneg ω)
lemma bP (μ:ag Ω) (P:Ω→Prop):
  μ.au P=μ.an (fun ω=>if P ω then 1 else 0):=by
 classical
 simp [au,an,mul_ite]
@[simp] lemma jO (μ:ag Ω):μ.au (fun _=>True)=1:=by
 simp [au,μ.total]
@[simp] lemma kM (μ:ag Ω):μ.au (fun _=>False)=0:=by
 simp [au]
lemma bD (μ:ag Ω) (P:Ω→Prop):0≤μ.au P:=by
 classical
 exact Finset.sum_nonneg fun ω _=>by split_ifs<;>simp [μ.nonneg]
lemma aO (μ:ag Ω) {P Q:Ω→Prop} (MV:∀ ω,P ω→Q ω):
  μ.au P≤μ.au Q:=by
 classical
 apply Finset.sum_le_sum
 intro ω _
 by_cases hp:P ω
 ·simp [hp,MV ω hp]
 ·by_cases hq:Q ω<;>simp [hp,hq,μ.nonneg ω]
lemma prob_le_one (μ:ag Ω) (P:Ω→Prop):μ.au P≤1:=by
 simpa using μ.aO (Q:=fun _=>True) (fun _ _=>trivial)
lemma kj (μ:ag Ω) (P:Ω→Prop):
  μ.au (fun ω=>¬ P ω)=1-μ.au P:=by
 classical
 have h:μ.au P+μ.au (fun ω=>¬ P ω)=1:=by
  rw [au,au,← Finset.sum_add_distrib,← μ.total]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hp:P ω<;>simp [hp]
 linarith
lemma e9 (μ:ag Ω) (P Q:Ω→Prop):
  μ.au (fun ω=>P ω∨Q ω)≤μ.au P+μ.au Q:=by
 classical
 rw [au,au,au,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro ω _
 by_cases hp:P ω<;>by_cases hq:Q ω<;>simp [hp,hq,μ.nonneg]
lemma gL (μ:ag Ω) (P:Ω→Prop) (f:Ω→ℝ)
  (hf:∀ ω,0≤f ω) (hP:∀ ω,P ω→1≤f ω):μ.au P≤μ.an f:=by
 classical
 rw [bP]
 apply μ.dd
 intro ω
 by_cases hp:P ω
 ·simpa [hp] using hP ω hp
 ·simpa [hp] using hf ω
lemma cm (μ:ag Ω) (f:Ω→ℝ)
  (hf:∀ ω,0≤f ω) {t:ℝ} (ht:0<t):
  μ.au (fun ω=>t≤f ω)≤μ.an f/t:=by
 have h:=μ.gL (fun ω=>t≤f ω) (fun ω=>t⁻¹*f ω)
  (fun ω=>mul_nonneg (inv_nonneg.mpr ht.le) (hf ω))
  (fun ω zQ=>by simpa [ht.ne'] using mul_le_mul_of_nonneg_left zQ (inv_nonneg.mpr ht.le))
 rw [fB] at h
 simpa [div_eq_mul_inv,mul_comm] using h
def prod (μ:ag Ω) (ν:ag Γ):ag (Ω×Γ) where
 weight ω:=μ.weight ω.1*ν.weight ω.2
 nonneg ω:=mul_nonneg (μ.nonneg _) (ν.nonneg _)
 total:=by
  simp only [Fintype.sum_prod_type,← Finset.mul_sum,ν.total,mul_one,μ.total]
@[simp] lemma kJ (μ : ag Ω) (ν : ag Γ) (ω : Ω) (γ : Γ) :
  (μ.prod ν).weight (ω,γ)=μ.weight ω*ν.weight γ:=rfl
def pi {ι:Type*} [Fintype ι] [DecidableEq ι] {A:ι→Type*} [∀ i,Fintype (A i)]
  (μ:∀ i,ag (A i)):ag (∀ i,A i):=by
 classical
 exact {
  weight:=fun ω=>∏ i,(μ i).weight (ω i)
  nonneg:=fun ω=>Finset.prod_nonneg fun i _=>(μ i).nonneg (ω i)
  total:=by
   rw [← Fintype.prod_sum (fun i a=>(μ i).weight a)]
   simp_rw [(μ _).total]
   simp }
@[simp] lemma ko {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  (μ:∀ i,ag (A i)) (ω:∀ i,A i):
  (pi μ).weight ω=∏ i,(μ i).weight (ω i):=rfl
def kG (μ:ag Ω) (n:ℕ):ag (Fin n→Ω):=pi (fun _:Fin n=>μ)
@[simp] lemma kP (μ : ag Ω) (n : ℕ) (ω : Fin n → Ω) :
  (kG μ n).weight ω=∏ i,μ.weight (ω i):=rfl
def uniform (Ω:Type*) [Fintype Ω] [Nonempty Ω]:ag Ω where
 weight _:=(Fintype.card Ω:ℝ)⁻¹
 nonneg _:=inv_nonneg.mpr (Nat.cast_nonneg _)
 total:=by
  have hN:(Fintype.card Ω:ℝ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hN]
lemma fY (Ω:Type*) [Fintype Ω] [Nonempty Ω] (P:Ω→Prop):
  (uniform Ω).au P=((Finset.univ.filter P).card:ℝ)/Fintype.card Ω:=by
 simp [au,uniform,← Finset.sum_filter,div_eq_mul_inv]
end ag
variable {X:Type*} [Fintype X] [DecidableEq X]
def i0:Finset X ≃ (X→Bool) where
 toFun W x:=decide (x∈W)
 invFun b:=Finset.univ.filter fun x=>b x=true
 left_inv W:=by ext x; simp
 right_inv b:=by
  funext x
  cases hb:b x<;>simp [hb]
lemma sum_finset_product (f:X→Bool→ℝ):
  (∑ W:Finset X,∏ x,f x (decide (x∈W)))=
    ∏ x,(f x true+f x false):=by
 calc
  (∑ W:Finset X,∏ x,f x (decide (x∈W)))=
    ∑ b:X→Bool,∏ x,f x (b x):=
    (i0 (X:=X)).sum_comp (fun b=>∏ x,f x (b x))
  _=_:=by rw [← Fintype.prod_sum f]; simp only [Fintype.sum_bool]
lemma bA (p:ℝ) (f:X→Bool→ℝ):
  ar p (fun W=>∏ x,f x (decide (x∈W)))=
   ∏ x,(p*f x true+(1-p)*f x false):=by
 unfold ar ah
 simp_rw [← Finset.prod_mul_distrib]
 simpa using sum_finset_product (fun x b=>(if b then p else 1-p)*f x b)
lemma fM {p:ℝ} (lq:0≤p) (ly:p≤1) (W:Finset X):
  0≤ah p W:=by
 apply Finset.prod_nonneg
 intro x _
 split_ifs<;>linarith
lemma dj (p:ℝ):∑ W:Finset X,ah p W=1:=by
 have hp:p+(1-p)=1:=by ring
 simpa [ar,hp] using
  bA p (fun (_:X) (_:Bool)=>1)
def aK (p:ℝ) (lq:0≤p) (ly:p≤1):ag (Finset X) where
 weight:=ah p
 nonneg:=fM lq ly
 total:=dj p
@[simp] lemma kd (p : ℝ) (lq : 0 ≤ p) (ly : p ≤ 1) (W : Finset X) :
  (aK p lq ly).weight W=ah p W:=rfl
@[simp] lemma jE (p : ℝ) (lq : 0 ≤ p) (ly : p ≤ 1)
  (f:Finset X→ℝ):
  (aK p lq ly).an f=ar p f:=rfl
@[simp] lemma kl (p : ℝ) (lq : 0 ≤ p) (ly : p ≤ 1)
  (P:Finset X→Prop):(aK p lq ly).au P=af p P:=rfl
lemma aN (p:ℝ) (P:Finset X→Prop):
  af p P=ar p (fun W=>if P W then 1 else 0):=by
 classical
 simp [af,ar,mul_ite]
lemma dr (A W:Finset X):
  (if A⊆W then (1:ℝ) else 0)=
    ∏ x,(if x∈A then (if x∈W then (1:ℝ) else 0) else 1):=by
 rw [Fintype.prod_ite_mem,Finset.prod_boole]
 rfl
lemma a6 (p:ℝ) (A:Finset X):
  af p (fun W=>A⊆W)=p ^ A.card:=by
 trans ar p (fun W=>
  ∏ x,(if x∈A then (if x∈W then (1:ℝ) else 0) else 1))
 ·unfold af ar
  apply Finset.sum_congr rfl
  intro W _
  dsimp only
  by_cases hs:A⊆W
  ·have hh:=(dr A W).symm
   simp only [if_pos hs] at hh
   rw [hh]
   simp [hs]
  ·have hh:=(dr A W).symm
   simp only [if_neg hs] at hh
   rw [hh]
   simp [hs]
 calc
  ar p (fun W=>
    ∏ x,(if x∈A then (if x∈W then (1:ℝ) else 0) else 1))=
    ∏ x,(p*(if x∈A then (1:ℝ) else 1)+
     (1-p)*(if x∈A then (0:ℝ) else 1)):=by
   simpa only [decide_eq_true_eq,Bool.true_eq,ite_true,Bool.false_eq_true,ite_false] using
    bA p
     (fun x b=>if x∈A then (if b then (1:ℝ) else 0) else 1)
  _=∏ x,(if x∈A then p else 1):=by
   apply Finset.prod_congr rfl
   intro x _
   by_cases hx:x∈A<;>simp [hx]
  _=p ^ A.card:=by rw [Fintype.prod_ite_mem]; simp
end bs.aI
end
end jZ
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
noncomputable section
lemma ax {Ω ι:Type*} [Fintype Ω]
  (μ:ag Ω) (S:Finset ι) (P:ι→Ω→Prop):
  μ.au (fun ω=>∃ i∈S,P i ω)≤∑ i∈S,μ.au (P i):=by
 induction S using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
  rw [Finset.sum_insert ha]
  have h1:μ.au (fun ω=>∃ i∈insert a s,P i ω)≤
    μ.au (fun ω=>P a ω∨∃ i∈s,P i ω):=
   μ.aO fun ω ⟨i,hi,Ka⟩=>by
    rcases Finset.mem_insert.mp hi with rfl | K2
    ·exact Or.inl Ka
    ·exact Or.inr ⟨i,K2,Ka⟩
  exact (h1.trans (μ.e9 _ _)).trans (add_le_add le_rfl ih)
lemma aU {Ω ι:Type*} [Fintype Ω] [Fintype ι]
  (μ:ag Ω) (P:ι→Ω→Prop):
  μ.au (fun ω=>∃ i,P i ω)≤∑ i,μ.au (P i):=by
 simpa using ax μ Finset.univ P
lemma aT {Ω:Type*} [Fintype Ω]
  (μ:ag Ω) {P:Ω→Prop} (h:μ.au P<1):
  ∃ ω:Ω,¬ P ω:=by
 by_contra mI
 push Not at mI
 have h1:μ.au P=1:=by
  rw [← μ.jO]
  exact le_antisymm (μ.aO fun _ _=>trivial) (μ.aO fun ω _=>mI ω)
 linarith
lemma dt {Ω:Type*} [Fintype Ω]
  (μ:ag Ω) {f:Ω→ℝ} {c:ℝ} (h:μ.an f≤c):
  ∃ ω:Ω,f ω≤c:=by
 by_contra mI
 push Not at mI
 have l8:μ.au (fun ω=>c<f ω)=1:=by
  have h1:=μ.aO (P:=fun _=>True) (Q:=fun ω=>c<f ω) (fun ω _=>mI ω)
  exact le_antisymm (μ.prob_le_one _) (by simpa using h1)
 have sI:c<μ.an f:=by
  have lD:0<μ.an (fun ω=>f ω-c):=by
   have la:∃ ω,0<μ.weight ω:=by
    by_contra h0
    push Not at h0
    have:∑ ω:Ω,μ.weight ω=0:=
     Finset.sum_eq_zero fun ω _=>le_antisymm (h0 ω) (μ.nonneg ω)
    linarith [μ.total]
   obtain ⟨yQ,Bh⟩:=la
   unfold ag.an
   exact Finset.sum_pos' (fun ω _=>mul_nonneg (μ.nonneg ω) (sub_nonneg.mpr (mI ω).le))
    ⟨yQ,Finset.mem_univ _,mul_pos Bh (sub_pos.mpr (mI yQ))⟩
  rw [μ.iU,μ.cC] at lD
  linarith
 linarith
lemma dZ {Ω ι:Type*} [Fintype Ω]
  (μ:ag Ω) (S:Finset ι) (f:ι→Ω→ℝ):
  μ.an (fun ω=>∑ i∈S,f i ω)=∑ i∈S,μ.an (f i):=by
 simp only [ag.an,Finset.mul_sum]
 exact Finset.sum_comm
lemma dX {ι:Type*} [Fintype ι] [DecidableEq ι]
  {A:ι→Type*} [∀ i,Fintype (A i)]
  (μ:∀ i,ag (A i)) (f:∀ i,A i→ℝ):
  (ag.pi μ).an (fun ω=>∏ i,f i (ω i))=
    ∏ i,(μ i).an (f i):=by
 simp only [ag.an,ag.ko,← Finset.prod_mul_distrib]
 exact (Fintype.prod_sum (fun i a=>(μ i).weight a*f i a)).symm
lemma bh {ι:Type*} [Fintype ι] [DecidableEq ι]
  {A:ι→Type*} [∀ i,Fintype (A i)]
  (μ:∀ i,ag (A i)) (S:Finset ι) (P:∀ i,A i→Prop):
  (ag.pi μ).au (fun ω=>∀ i∈S,P i (ω i))=
    ∏ i∈S,(μ i).au (P i):=by
 rw [(ag.pi μ).bP]
 have Bn:∀ ω:∀ i,A i,
   (if ∀ i∈S,P i (ω i) then (1:ℝ) else 0)=
     ∏ i:ι,if i∈S then (if P i (ω i) then (1:ℝ) else 0) else 1:=by
  intro ω
  rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_boole]
  by_cases h:∀ i∈S,P i (ω i)
  ·rw [if_pos h,if_pos]
   intro i hi
   exact h i (Finset.mem_filter.mp hi).2
  ·rw [if_neg h,if_neg]
   intro mI
   exact h fun i hi=>mI i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
 trans (ag.pi μ).an
   (fun ω=>∏ i:ι,if i∈S then (if P i (ω i) then (1:ℝ) else 0) else 1)
 ·unfold ag.an
  apply Finset.sum_congr rfl
  intro ω _; congr 1; dsimp only
  rw [← Bn ω]; congr 1
 rw [dX μ (fun i a=>if i∈S then (if P i a then (1:ℝ) else 0) else 1)]
 rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (·∈S)]
 have h1:∏ i∈Finset.univ.filter (·∈S),
   (μ i).an (fun a=>if i∈S then (if P i a then (1:ℝ) else 0) else 1)=
   ∏ i∈S,(μ i).au (P i):=by
  have L9:Finset.univ.filter (·∈S)=S:=by ext i; simp
  rw [L9]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [hi,ite_true,← ag.bP]
 have h2:∏ i∈Finset.univ.filter (fun x=>x∉S),
   (μ i).an (fun a=>if i∈S then (if P i a then (1:ℝ) else 0) else 1)=1:=by
  apply Finset.prod_eq_one
  intro i hi
  have K1:i∉S:=(Finset.mem_filter.mp hi).2
  simp only [K1,ite_false]
  exact (μ i).cC 1
 rw [h1,h2,mul_one]
lemma bH {Ω ι:Type*} [Fintype Ω] [DecidableEq ι]
  (μ:ag Ω) (S:Finset ι) (P:ι→Ω→Prop) (r:ℕ) (q:ℝ)
  (pT:∀ T∈S.powersetCard r,μ.au (fun ω=>∀ i∈T,P i ω)≤q):
  μ.au (fun ω=>r≤(S.filter fun i=>P i ω).card)≤(Nat.choose S.card r:ℝ)*q:=by
 have himp:∀ ω,r≤(S.filter fun i=>P i ω).card→
   ∃ T∈S.powersetCard r,∀ i∈T,P i ω:=by
  intro ω zQ
  obtain ⟨T,oe,mZ⟩:=Finset.exists_subset_card_eq zQ
  refine ⟨T,Finset.mem_powersetCard.mpr ⟨fun x hx=>(Finset.mem_filter.mp (oe hx)).1,mZ⟩,
   fun i hi=>(Finset.mem_filter.mp (oe hi)).2⟩
 calc μ.au (fun ω=>r≤(S.filter fun i=>P i ω).card)
   ≤μ.au (fun ω=>∃ T∈S.powersetCard r,∀ i∈T,P i ω):=μ.aO himp
  _≤∑ T∈S.powersetCard r,μ.au (fun ω=>∀ i∈T,P i ω):=
       ax μ _ _
  _≤∑ _T∈S.powersetCard r,q:=Finset.sum_le_sum pT
  _ = (Nat.choose S.card r : ℝ) * q := by
       rw [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul]
lemma aG {X:Type*} [Fintype X] [DecidableEq X]
  (p:ℝ) (W:Finset X):
  ah p W=p ^ W.card*(1-p) ^ (Fintype.card X-W.card):=by
 unfold ah
 rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
 have h1:(Finset.univ.filter (·∈W)).card=W.card:=by
  congr 1; ext x; simp
 have h2:(Finset.univ.filter (·∉W)).card=Fintype.card X-W.card:=by
  have:Finset.univ.filter (·∉W)=Finset.univ \ W:=by ext x; simp
  rw [this,Finset.card_sdiff_of_subset (Finset.subset_univ W),Finset.card_univ]
 rw [h1,h2]
lemma bI {n:ℕ} (G:SimpleGraph (Fin n)) (p:ℝ):
  cy G p=af p (bR G):=by
 unfold cy af
 apply Finset.sum_congr rfl
 intro T _
 rw [aG,Fintype.card_fin]
lemma cq {X:Type*} [Fintype X] [DecidableEq X]
  {p:ℝ} (lq:0≤p) (ly:p≤1) (A:Finset X):
  af p (fun W=>∃ x∈A,x∈W)≤(A.card:ℝ)*p:=by
 let μ:=aK (X:=X) p lq ly
 calc af p (fun W=>∃ x∈A,x∈W)
   =μ.au (fun W=>∃ x∈A,x∈W):=rfl
  _≤∑ x∈A,μ.au (fun W=>x∈W):=ax μ A _
  _=∑ _x∈A,p:=by
       apply Finset.sum_congr rfl
       intro x _
       simpa [μ] using a6 (X:=X) p {x}
  _=(A.card:ℝ)*p:=by simp
lemma one_sub_le_exp_neg (x:ℝ):1-x≤Real.exp (-x):=by
 linarith [Real.add_one_le_exp (-x)]
lemma cX (n k:ℕ) (hk:1≤k):
  (Nat.choose n k:ℝ)≤(Real.exp 1*(n:ℝ)/(k:ℝ)) ^ k:=by
 have D3:(0:ℝ)<(k:ℝ):=by exact_mod_cast hk
 have mV:(Nat.choose n k:ℝ)*(Nat.factorial k:ℝ)≤(n:ℝ) ^ k:=by
  exact_mod_cast (by
   rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
   exact Nat.descFactorial_le_pow n k)
 have x5:(0:ℝ)<(Nat.factorial k:ℝ):=by exact_mod_cast Nat.factorial_pos k
 have uR:(k:ℝ) ^ k/(Nat.factorial k:ℝ)≤Real.exp (k:ℝ):=
  Real.pow_div_factorial_le_exp (k:ℝ) D3.le k
 have Em:Real.exp (k:ℝ)=(Real.exp 1) ^ k:=by
  rw [← Real.exp_nat_mul,mul_one]
 rw [Em] at uR
 have h1:(Nat.choose n k:ℝ)≤(n:ℝ) ^ k/(Nat.factorial k:ℝ):=
  (le_div_iff₀ x5).mpr mV
 have h2:(n:ℝ) ^ k/(Nat.factorial k:ℝ)=
   ((k:ℝ) ^ k/(Nat.factorial k:ℝ))*((n:ℝ)/(k:ℝ)) ^ k:=by
  rw [div_pow]; field_simp
 calc (Nat.choose n k : ℝ)
   ≤((k:ℝ) ^ k/(Nat.factorial k:ℝ))*((n:ℝ)/(k:ℝ)) ^ k:=h2 ▸ h1
  _ ≤ (Real.exp 1) ^ k * ((n : ℝ) / (k : ℝ)) ^ k :=
       mul_le_mul_of_nonneg_right uR (by positivity)
  _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
       rw [← mul_pow,mul_div_assoc']
lemma choose_le_two_pow (n k:ℕ):(Nat.choose n k:ℝ)≤(2:ℝ) ^ n:=by
 exact_mod_cast (by
  calc Nat.choose n k≤∑ i∈Finset.range (n+1),Nat.choose n i:=by
        by_cases h:k≤n
        ·exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        ·simp [Nat.choose_eq_zero_of_lt (by omega:n<k)]
   _=2 ^ n:=Nat.sum_range_choose n)
lemma bT {α:Type*} [Fintype α] [DecidableEq α]
  (k:ℕ) (S:Finset α):
  ((Finset.univ.powersetCard k).filter fun T => S ⊆ T).card =
    if S.card≤k then Nat.choose (Fintype.card α-S.card) (k-S.card) else 0:=by
 by_cases FN:S.card≤k
 ·rw [if_pos FN]
  have lx:(Finset.univ \ S).card=Fintype.card α-S.card:=by
   rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ]
  rw [← lx,← Finset.card_powersetCard]
  apply Finset.card_bij (fun T _=>T \ S)
  ·intro T hT
   simp only [Finset.mem_filter,Finset.mem_powersetCard] at hT ⊢
   refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) subset_rfl,?_⟩
   rw [Finset.card_sdiff_of_subset hT.2,hT.1.2]
  ·intro ox Cq C2 BS heq
   have h1:S⊆ox:=(Finset.mem_filter.mp Cq).2
   have h2:S⊆C2:=(Finset.mem_filter.mp BS).2
   rw [← Finset.sdiff_union_of_subset h1,← Finset.sdiff_union_of_subset h2,heq]
  ·intro U hU
   simp only [Finset.mem_powersetCard] at hU
   refine ⟨U∪S,?_,?_⟩
   ·simp only [Finset.mem_filter,Finset.mem_powersetCard]
    have lg:Disjoint U S:=Finset.disjoint_left.mpr fun x hx=>
     (Finset.mem_sdiff.mp (hU.1 hx)).2
    refine ⟨⟨Finset.subset_univ _,?_⟩,Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint lg,hU.2]; omega
   ·ext x; simp only [Finset.mem_sdiff,Finset.mem_union]
    constructor
    ·rintro ⟨hx | hx,Mg⟩
     ·exact hx
     ·exact absurd hx Mg
    ·intro hx
     exact ⟨Or.inl hx,(Finset.mem_sdiff.mp (hU.1 hx)).2⟩
 ·rw [if_neg FN,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  intro T hT sY
  have hc:=Finset.card_le_card sY
  rw [(Finset.mem_powersetCard.mp hT).2] at hc
  omega
lemma cG (a N s : ℕ) (OO : a ≤ N) (hN : 0 < N) :
  (a.descFactorial s:ℝ)/(N.descFactorial s:ℝ)≤((a:ℝ)/(N:ℝ)) ^ s:=by
 induction s generalizing a N with
 | zero=>simp
 | succ s ih=>
  by_cases h1:N=1
  ·subst h1
   have h0:a=0∨a=1:=by omega
   rcases h0 with rfl | rfl
   ·simp [Nat.descFactorial_succ]
   ·cases s with
    | zero=>simp
    | succ s=>simp
  ·obtain ⟨N',rfl⟩:=Nat.exists_eq_succ_of_ne_zero hN.ne'
   have yh:0<N':=by omega
   cases a with
   | zero=>simp [Nat.descFactorial_succ]
   | succ a'=>
    have Dr:a'≤N':=by omega
    have lL:=ih a' N' Dr yh
    rw [Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ]
    have EZ:((a':ℝ)/(N':ℝ))≤(((a'+1:ℕ):ℝ)/((N'+1:ℕ):ℝ)):=by
     rw [div_le_div_iff₀ (by exact_mod_cast yh) (by positivity)]
     have hle:(a':ℝ)≤(N':ℝ):=by exact_mod_cast Dr
     push_cast; nlinarith
    have q5:(a'.descFactorial s:ℝ)/(N'.descFactorial s:ℝ)≤
      (((a'+1:ℕ):ℝ)/((N'+1:ℕ):ℝ)) ^ s:=
     lL.trans (pow_le_pow_left₀ (by positivity) EZ s)
    push_cast
    calc ((a' + 1 : ℝ) * (a'.descFactorial s : ℝ)) /
          ((N'+1:ℝ)*(N'.descFactorial s:ℝ))
      = ((a' + 1 : ℝ) / (N' + 1 : ℝ)) *
          ((a'.descFactorial s:ℝ)/(N'.descFactorial s:ℝ)):=by
          rw [mul_div_mul_comm]
     _ ≤ ((a' + 1 : ℝ) / (N' + 1 : ℝ)) * (((a' + 1 : ℝ) / (N' + 1 : ℝ)) ^ s) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa using q5
     _=((a'+1:ℝ)/(N'+1:ℝ)) ^ (s+1):=by ring
lemma ft (N k:ℕ) (S:Finset (Fin N))
  (hN:0<N) (hk:k≤N):
  (((Finset.univ.powersetCard k).filter fun T : Finset (Fin N) => S ⊆ T).card : ℝ) /
    (Nat.choose N k:ℝ)≤((k:ℝ)/(N:ℝ)) ^ S.card:=by
 rw [bT,Fintype.card_fin]
 split_ifs with FN
 ·have lD:(0:ℝ)<(Nat.choose N k:ℝ):=by
   exact_mod_cast Nat.choose_pos hk
  have JV:(Nat.choose N k:ℝ)*(Nat.factorial k:ℝ)=(N.descFactorial k:ℝ):=by
   exact_mod_cast (by rw [mul_comm,Nat.descFactorial_eq_factorial_mul_choose])
  have Iq:Nat.choose (N-S.card) (k-S.card)*N.descFactorial S.card=
    Nat.choose N k*k.descFactorial S.card:=by
   have h2:=Nat.choose_mul_factorial_mul_factorial hk
   have h3:=Nat.choose_mul_factorial_mul_factorial (show k-S.card≤N-S.card by omega)
   have h4:k.descFactorial S.card*(k-S.card).factorial=k.factorial:=by
    rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm S.card.factorial]
    exact Nat.choose_mul_factorial_mul_factorial FN
   have h5:N.descFactorial S.card*(N-S.card).factorial=N.factorial:=by
    rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm S.card.factorial]
    exact Nat.choose_mul_factorial_mul_factorial (show S.card≤N by omega)
   have h6:N-S.card-(k-S.card)=N-k:=by omega
   rw [h6] at h3
   have DM:0<(k-S.card).factorial*(N-k).factorial:=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
   have De:0<k.factorial:=Nat.factorial_pos k
   apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos DM De)
   calc Nat.choose (N-S.card) (k-S.card)*N.descFactorial S.card*
         ((k-S.card).factorial*(N-k).factorial*k.factorial)
     =(Nat.choose (N-S.card) (k-S.card)*(k-S.card).factorial*(N-k).factorial)*
         N.descFactorial S.card*k.factorial:=by ring
    _=(N-S.card).factorial*N.descFactorial S.card*k.factorial:=by rw [h3]
    _=N.factorial*k.factorial:=by rw [mul_comm (N-S.card).factorial,h5]
    _=(Nat.choose N k*k.factorial*(N-k).factorial)*k.factorial:=by rw [h2]
    _=Nat.choose N k*k.factorial*(N-k).factorial*
         (k.descFactorial S.card*(k-S.card).factorial):=by rw [h4]
    _=Nat.choose N k*k.descFactorial S.card*
         ((k-S.card).factorial*(N-k).factorial*k.factorial):=by ring
  have Av:(0:ℝ)<(N.descFactorial S.card:ℝ):=by
   exact_mod_cast Nat.descFactorial_pos.mpr (show S.card≤N by omega)
  have o9:(Nat.choose (N-S.card) (k-S.card):ℝ)/(Nat.choose N k:ℝ)=
    (k.descFactorial S.card:ℝ)/(N.descFactorial S.card:ℝ):=by
   rw [div_eq_div_iff lD.ne' Av.ne']
   exact_mod_cast (by linarith [Iq,mul_comm (Nat.choose N k) (k.descFactorial S.card)])
  rw [o9]
  exact cG k N S.card hk hN
 ·simp; positivity
lemma fG {N:ℕ} (hN:0<N) (s:ℕ) (hs:s≤N) (A:Finset (Fin N)):
  (((Finset.univ.powersetCard s).filter fun T : Finset (Fin N) => T ⊆ A).card : ℝ) /
    (Nat.choose N s:ℝ)≤((A.card:ℝ)/(N:ℝ)) ^ s:=by
 have uQ:(Finset.univ.powersetCard s).filter (fun T:Finset (Fin N)=>T⊆A)=
   A.powersetCard s:=by
  ext T; simp [Finset.mem_powersetCard,and_comm]
 rw [uQ,Finset.card_powersetCard]
 have lD:(0:ℝ)<(Nat.choose N s:ℝ):=by exact_mod_cast Nat.choose_pos hs
 have Jb:(0:ℝ)<(Nat.factorial s:ℝ):=by exact_mod_cast Nat.factorial_pos s
 have h1:(Nat.choose A.card s:ℝ)*(Nat.factorial s:ℝ)=(A.card.descFactorial s:ℝ):=by
  exact_mod_cast (by rw [mul_comm,Nat.descFactorial_eq_factorial_mul_choose])
 have h2:(Nat.choose N s:ℝ)*(Nat.factorial s:ℝ)=(N.descFactorial s:ℝ):=by
  exact_mod_cast (by rw [mul_comm,Nat.descFactorial_eq_factorial_mul_choose])
 have CA:(N.descFactorial s:ℝ)≠0:=
  (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs)).ne'
 have o9:(Nat.choose A.card s:ℝ)/(Nat.choose N s:ℝ)=
   (A.card.descFactorial s:ℝ)/(N.descFactorial s:ℝ):=by
  rw [div_eq_div_iff lD.ne' CA,← h1,← h2]; ring
 rw [o9]
 exact cG A.card N s (by simpa using Finset.card_le_univ A) hN
lemma fN {N : ℕ} (hN : 0 < N) (S A : Finset (Fin N)) :
  (ag.uniform (Equiv.Perm (Fin N))).au (fun π=>∀ x∈S,π x∈A)≤
    ((A.card:ℝ)/(N:ℝ)) ^ S.card:=by
 rw [ag.fY]
 let fiber:Finset (Fin N)→Finset (Equiv.Perm (Fin N)):=
  fun T=>Finset.univ.filter fun π=>S.image π=T
 have uQ:(Finset.univ.filter fun π:Equiv.Perm (Fin N)=>∀ x∈S,π x∈A)=
   (A.powersetCard S.card).biUnion fiber:=by
  ext π
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,
   Finset.mem_powersetCard,fiber]
  constructor
  ·intro h
   refine ⟨S.image π,⟨Finset.image_subset_iff.mpr h,Finset.card_image_of_injective S π.injective⟩,rfl⟩
  ·rintro ⟨T,⟨KX,_⟩,rfl⟩ x hx
   exact KX (Finset.mem_image_of_mem π hx)
 have lg:(A.powersetCard S.card:Set (Finset (Fin N))).PairwiseDisjoint fiber:=by
  intro ox _ C2 _ la
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro π h1 h2
  exact la ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
 have qK:∀ T∈Finset.univ.powersetCard S.card,
   (fiber T).card=S.card.factorial*(N-S.card).factorial:=by
  intro T hT
  have yT:T.card=S.card:=(Finset.mem_powersetCard.mp hT).2
  have IM:Fintype.card {x // x∈S}=Fintype.card {x // x∈T}:=by simp [yT]
  have uo:Fintype.card {x // x∉S}=N-S.card:=by
   rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
  have Bx:Fintype.card {x // x∉T}=N-S.card:=by
   rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe,yT]
  let e:{π:Equiv.Perm (Fin N) // S.image π=T} ≃
    ({x // x∈S} ≃ {x // x∈T})×({x // x∉S} ≃ {x // x∉T}):=
   { toFun := fun ⟨π, hπ⟩ =>
      ⟨{ toFun := fun ⟨x, hx⟩ => ⟨π x, hπ ▸ Finset.mem_image_of_mem π hx⟩
         invFun:=fun ⟨y,hy⟩=>⟨π.symm y,by
          rw [← hπ,Finset.mem_image] at hy
          obtain ⟨x,hx,rfl⟩:=hy; simpa using hx⟩
         left_inv:=fun ⟨x,_⟩=>by ext; simp
         right_inv:=fun ⟨y,_⟩=>by ext; simp },
       { toFun := fun ⟨x, hx⟩ => ⟨π x, by
          intro hy; rw [← hπ,Finset.mem_image] at hy
          obtain ⟨x',pg,H6⟩:=hy; exact hx (π.injective H6 ▸ pg)⟩
         invFun:=fun ⟨y,hy⟩=>⟨π.symm y,by
          intro hx; exact hy (hπ ▸ Finset.mem_image.mpr ⟨π.symm y,hx,by simp⟩)⟩
         left_inv:=fun ⟨x,_⟩=>by ext; simp
         right_inv:=fun ⟨y,_⟩=>by ext; simp }⟩
     invFun:=fun ⟨f,g⟩=>
      ⟨{ toFun := fun x => if hx : x ∈ S then (f ⟨x, hx⟩).1 else (g ⟨x, hx⟩).1
         invFun:=fun y=>if hy:y∈T then (f.symm ⟨y,hy⟩).1 else (g.symm ⟨y,hy⟩).1
         left_inv:=fun x=>by
          by_cases hx:x∈S
          ·simp [hx,(f ⟨x,hx⟩).2]
          ·simp [hx,(g ⟨x,hx⟩).2]
         right_inv:=fun y=>by
          by_cases hy:y∈T
          ·simp [hy,(f.symm ⟨y,hy⟩).2]
          ·simp [hy,(g.symm ⟨y,hy⟩).2] },
       by
        ext y
        simp only [Finset.mem_image,Equiv.coe_fn_mk]
        constructor
        ·rintro ⟨x,hx,rfl⟩; simp [hx,(f ⟨x,hx⟩).2]
        ·intro hy; exact ⟨(f.symm ⟨y,hy⟩).1,(f.symm ⟨y,hy⟩).2,by simp [(f.symm ⟨y,hy⟩).2]⟩⟩
     left_inv:=fun ⟨π,_⟩=>by
      ext x; by_cases hx:x∈S<;>simp
     right_inv:=fun ⟨f,g⟩=>by
      apply Prod.ext
      ·ext ⟨x,hx⟩; simp
      ·ext ⟨x,hx⟩; dsimp; simp [hx] }
  calc (fiber T).card = Fintype.card {π : Equiv.Perm (Fin N) // S.image π = T} := by
        simp [fiber,Fintype.card_subtype]
   _=Fintype.card ({x // x∈S} ≃ {x // x∈T})*
        Fintype.card ({x // x∉S} ≃ {x // x∉T}):=by
        rw [Fintype.card_congr e,Fintype.card_prod]
   _=S.card.factorial*(N-S.card).factorial:=by
        rw [Fintype.card_equiv (Fintype.equivOfCardEq IM),
          Fintype.card_equiv (Fintype.equivOfCardEq (uo.trans Bx.symm)),
          Fintype.card_coe,uo]
 have rp:(Finset.univ.filter fun π:Equiv.Perm (Fin N)=>∀ x∈S,π x∈A).card=
   ((A.powersetCard S.card).biUnion fiber).card:=congrArg Finset.card uQ
 suffices hsuff:(((A.powersetCard S.card).biUnion fiber).card:ℝ)/
   (Fintype.card (Equiv.Perm (Fin N)):ℝ)≤((A.card:ℝ)/(N:ℝ)) ^ S.card by
  refine le_trans ?_ hsuff
  apply le_of_eq
  congr 2; convert rp
 rw [Finset.card_biUnion lg]
 have hsum:∑ T∈A.powersetCard S.card,(fiber T).card=
   Nat.choose A.card S.card*(S.card.factorial*(N-S.card).factorial):=by
  rw [Finset.sum_congr rfl fun T hT=>qK T
   (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hT).2⟩)]
  rw [Finset.sum_const,Finset.card_powersetCard,smul_eq_mul]
 rw [hsum,Fintype.card_perm,Fintype.card_fin]
 have Kj:S.card≤N:=by simpa using Finset.card_le_univ S
 have mV:=Nat.choose_mul_factorial_mul_factorial Kj
 have Kk:(N.factorial:ℝ)=(Nat.choose N S.card:ℝ)*
   ((S.card.factorial*(N-S.card).factorial:ℕ):ℝ):=by
  exact_mod_cast (by rw [← mV,mul_assoc])
 push_cast at Kk ⊢
 have OM:(0:ℝ)<(S.card.factorial:ℝ)*((N-S.card).factorial:ℝ):=by
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
 have o9:((Nat.choose A.card S.card:ℝ)*
    ((S.card.factorial:ℝ)*((N-S.card).factorial:ℝ)))/(N.factorial:ℝ)=
   (Nat.choose A.card S.card:ℝ)/(Nat.choose N S.card:ℝ):=by
  rw [Kk]; field_simp
 rw [o9]
 have k8:=fG hN S.card Kj A
 have zg:((Finset.univ.powersetCard S.card).filter fun T:Finset (Fin N)=>T⊆A)=
   A.powersetCard S.card:=by ext T; simp [Finset.mem_powersetCard,and_comm]
 simpa [zg,Finset.card_powersetCard] using k8
lemma cu {X:Type*} [Fintype X] [DecidableEq X]
  {p:ℝ} (lq:0≤p) (ly:p≤1) (S:Finset X):
  af p (fun W=>((W∩S).card:ℝ)≤(S.card:ℝ)*p/2)≤
   Real.exp (-((S.card:ℝ)*p)/8):=by
 let μ:=aK (X:=X) p lq ly
 let m:ℝ:=(S.card:ℝ)*p
 let f:Finset X→ℝ:=fun W=>Real.exp (-(Real.log 2)*((W∩S).card:ℝ))
 have uD:∀ W,0≤f W:=fun _=>(Real.exp_pos _).le
 have g5:0<Real.exp (-(Real.log 2)*(m/2)):=Real.exp_pos _
 have pq:μ.au (fun W=>((W∩S).card:ℝ)≤ m/2)≤
   μ.an f/Real.exp (-(Real.log 2)*(m/2)):=by
  calc μ.au (fun W=>((W∩S).card:ℝ)≤ m/2)
    ≤μ.au (fun W=>Real.exp (-(Real.log 2)*(m/2))≤f W):=by
        apply μ.aO
        intro W hW
        apply Real.exp_le_exp.mpr
        have MB:0≤Real.log 2:=Real.log_nonneg (by norm_num)
        nlinarith
   _≤μ.an f/Real.exp (-(Real.log 2)*(m/2)):=
        μ.cm f uD g5
 have oX:∀ W,f W=∏ x:X,
   if x∈S then (if decide (x∈W) then (1/2:ℝ) else 1) else 1:=by
  intro W
  have hc:((W∩S).card:ℝ)=∑ x:X,if x∈S∧x∈W then (1:ℝ) else 0:=by
   simp [Finset.sum_boole,Finset.inter_comm]
   congr 1; ext x; simp
  simp only [f,hc,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro x _
  by_cases AR:x∈S<;>by_cases B5:x∈W<;>simp [AR,B5]
  rw [Real.exp_neg,Real.exp_log (by norm_num:(0:ℝ)<2)]
 have ri:μ.an f≤Real.exp (-m/2):=by
  change ar p f≤_
  rw [show f=(fun W=>∏ x:X,
    if x∈S then (if decide (x∈W) then (1/2:ℝ) else 1) else 1) by funext W; exact oX W]
  rw [bA p (fun x b=>if x∈S then (if b then (1/2:ℝ) else 1) else 1)]
  calc ∏ x:X,(p*(if x∈S then (1/2:ℝ) else 1)+
        (1-p)*(if x∈S then (1:ℝ) else 1))
    =∏ x:X,(if x∈S then 1-p/2 else 1):=by
        apply Finset.prod_congr rfl
        intro x _
        by_cases hx:x∈S<;>simp [hx]; ring
   _ = (1 - p / 2) ^ S.card := by
        rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one]
        congr 2; ext x; simp
   _ ≤ (Real.exp (-(p / 2))) ^ S.card :=
        pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg (p/2)) _
   _=Real.exp (-m/2):=by
        rw [← Real.exp_nat_mul]; congr 1; simp only [m]; ring
 have CP:Real.log 2≤3/4:=by linarith [Real.log_two_lt_d9]
 have y0:0≤ m:=mul_nonneg (Nat.cast_nonneg _) lq
 calc af p (fun W=>((W∩S).card:ℝ)≤ m/2)
   ≤μ.an f/Real.exp (-(Real.log 2)*(m/2)):=pq
  _≤Real.exp (-m/2)/Real.exp (-(Real.log 2)*(m/2)):=
       div_le_div_of_nonneg_right ri g5.le
  _=Real.exp (-m/2- -(Real.log 2)*(m/2)):=(Real.exp_sub _ _).symm
  _≤Real.exp (-m/8):=Real.exp_le_exp.mpr (by nlinarith)
end
end aL
end
section
namespace aL
open scoped BigOperators
open Filter jZ.bs.aI
noncomputable section
lemma fy {Ω:Type*} [Fintype Ω]
  (μ:ag Ω) {t:ℕ} {i j:Fin t} (hij:i≠j) (P:Ω→Ω→Prop):
  (ag.kG μ t).au (fun ω=>P (ω i) (ω j))≤
    μ.an (fun a=>μ.au (fun b=>P a b)):=by
 let S:Finset Ω:=Finset.univ
 calc (ag.kG μ t).au (fun ω => P (ω i) (ω j))
   ≤(ag.kG μ t).au (fun ω=>∃ a∈S,ω i=a∧P a (ω j)):=
       (ag.kG μ t).aO fun ω zQ=>⟨ω i,Finset.mem_univ _,rfl,zQ⟩
  _≤∑ a∈S,(ag.kG μ t).au (fun ω=>ω i=a∧P a (ω j)):=
       ax _ S _
  _=∑ a∈S,μ.weight a*μ.au (fun b=>P a b):=by
       apply Finset.sum_congr rfl
       intro a _
       let Q:Fin t→Ω→Prop:=fun k x=>
        if k=i then x=a else if k=j then P a x else True
       have heq:(ag.kG μ t).au (fun ω=>ω i=a∧P a (ω j))=
         (ag.pi (fun _:Fin t=>μ)).au (fun ω=>∀ k∈({i,j}:Finset (Fin t)),Q k (ω k)):=by
        unfold ag.kG ag.au
        apply Finset.sum_congr rfl
        intro ω _
        have s9:(ω i=a∧P a (ω j))↔∀ k∈({i,j}:Finset (Fin t)),Q k (ω k):=by
         simp [Q,hij.symm]
        split_ifs with h1 h2 h2
        ·rfl
        ·exact absurd (s9.mp h1) h2
        ·exact absurd (s9.mpr h2) h1
        ·rfl
       rw [heq,bh,Finset.prod_pair hij]
       have LH:μ.au (Q i)=μ.weight a:=by
        unfold ag.au
        simp [Q,Finset.sum_ite_eq']
       have MP:μ.au (Q j)=μ.au (fun b=>P a b):=by
        unfold ag.au
        simp [Q,hij.symm]
       rw [LH,MP]
lemma dB {d f r : ℕ} (hd : 0 < d) (Gz : f ≤ d)
  [la:Nonempty {B:Finset (Fin d) // B.card=f}]
  (A:Finset (Fin d)) (hA:A.card=f):
  (ag.uniform {B:Finset (Fin d) // B.card=f}).au (fun B=>r≤(A∩B.1).card)≤
    (Nat.choose f r:ℝ)*((f:ℝ)/(d:ℝ)) ^ r:=by
 let Ω:={B:Finset (Fin d) // B.card=f}
 have _:Nonempty Ω:=la
 have xK:Fintype.card Ω=Nat.choose d f:=by
  rw [show Fintype.card Ω=(Finset.univ.powersetCard f).card from
   Fintype.card_of_subtype (Finset.univ.powersetCard f)
    (fun B=>by simp [Finset.mem_powersetCard])]
  simp [Finset.card_powersetCard]
 have himp:∀ B:Ω,r≤(A∩B.1).card→
   ∃ U∈A.powersetCard r,U⊆B.1:=by
  intro B hB
  obtain ⟨U,yL,y9⟩:=Finset.exists_subset_card_eq hB
  exact ⟨U,Finset.mem_powersetCard.mpr ⟨yL.trans Finset.inter_subset_left,y9⟩,
   yL.trans Finset.inter_subset_right⟩
 change (ag.uniform Ω).au (fun B=>r≤(A∩B.1).card)≤_
 let qi:=ag.uniform Ω
 have h1:qi.au (fun B=>r≤(A∩B.1).card)≤
   qi.au (fun B=>∃ U∈A.powersetCard r,U⊆B.1):=qi.aO himp
 have h2:qi.au (fun B=>∃ U∈A.powersetCard r,U⊆B.1)≤
   ∑ U∈A.powersetCard r,qi.au (fun B=>U⊆B.1):=
  ax qi (A.powersetCard r) (fun U B=>U⊆B.1)
 have h3:∑ U∈A.powersetCard r,qi.au (fun B=>U⊆B.1)≤
   ∑ _U∈A.powersetCard r,((f:ℝ)/(d:ℝ)) ^ r:=by
    apply Finset.sum_le_sum
    intro U hU
    have MA:U.card=r:=(Finset.mem_powersetCard.mp hU).2
    dsimp only [qi]
    rw [ag.fY,xK]
    calc _=(((Finset.univ.powersetCard f).filter fun B:Finset (Fin d)=>U⊆B).card:ℝ)/
          (Nat.choose d f:ℝ):=by
            congr 1
            norm_cast
            apply Finset.card_bij (fun B _=>B.1)
            ·intro B hB; simp only [Finset.mem_filter,Finset.mem_powersetCard] at hB ⊢
             exact ⟨⟨Finset.subset_univ _,B.2⟩,hB.2⟩
            ·intro nh _ mE _ heq; exact Subtype.ext heq
            ·intro B hB; simp only [Finset.mem_filter,Finset.mem_powersetCard] at hB ⊢
             exact ⟨⟨B,hB.1.2⟩,⟨Finset.mem_univ _,hB.2⟩,rfl⟩
     _ ≤ ((f : ℝ) / (d : ℝ)) ^ r := by
           rw [← MA]
           exact ft d f U hd Gz
 have h4:∑ _U∈A.powersetCard r,((f:ℝ)/(d:ℝ)) ^ r=
   (Nat.choose f r:ℝ)*((f:ℝ)/(d:ℝ)) ^ r:=by
  rw [Finset.sum_const,Finset.card_powersetCard,hA,nsmul_eq_mul]
 linarith
lemma gk:
  ∀ᶠ b:ℕ in atTop,∀ᶠ z:ℝ in atTop,
   let L:ℕ:=b ^ 2
   let f:ℕ:=⌈(b:ℝ) ^ 4*z ^ 2⌉₊
   let d:ℕ:=L ^ 2*f
   let t:ℕ:=⌈Real.exp (z ^ 2)⌉₊
   ∃ S:Fin t→Finset (Fin d),
    (∀ i,(S i).card=f)∧
    (∀ i j,i≠j→((S i∩S j).card:ℝ)<(f:ℝ)/(4*(L:ℝ))):=by
 filter_upwards [eventually_ge_atTop (6:ℕ)] with b hb
 filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz
 intro L f d t
 have oE:(6:ℝ)≤(b:ℝ):=by exact_mod_cast hb
 have hL:36≤L:=by dsimp [L]; nlinarith
 have Kg:(36:ℝ)≤(L:ℝ):=by exact_mod_cast hL
 have uO:(0:ℝ)<(L:ℝ):=by linarith
 have sw:(b:ℝ) ^ 4*z ^ 2≤(f:ℝ):=Nat.le_ceil _
 have w3:(1:ℝ)≤(f:ℝ):=by
  have GR:(1:ℝ)≤(b:ℝ) ^ 4:=one_le_pow₀ (by linarith)
  have MY:(1:ℝ)≤z ^ 2:=by nlinarith
  nlinarith
 have Hz:0<f:=by exact_mod_cast w3
 have ur:0<d:=by dsimp [d]; positivity
 have Gz:f≤d:=by
  dsimp [d]
  exact Nat.le_mul_of_pos_left f (by positivity)
 let r:ℕ:=⌈(f:ℝ)/(4*(L:ℝ))⌉₊
 have yB:(f:ℝ)/(4*(L:ℝ))≤(r:ℝ):=Nat.le_ceil _
 have sD:(0:ℝ)<(r:ℝ):=lt_of_lt_of_le (by positivity) yB
 have z8:1≤r:=by exact_mod_cast sD
 have JZ:9*z ^ 2≤(r:ℝ):=by
  have GU:(L:ℝ)=(b:ℝ) ^ 2:=by dsimp [L]; push_cast; ring
  have h1:(b:ℝ) ^ 2*z ^ 2/4≤(f:ℝ)/(4*(L:ℝ)):=by
   rw [GU,div_le_div_iff₀ (by norm_num) (by positivity)]
   nlinarith [pow_nonneg (show (0:ℝ)≤b by linarith) 2]
  have td:(36:ℝ)≤(b:ℝ) ^ 2:=by nlinarith
  nlinarith
 let Ω:={B:Finset (Fin d) // B.card=f}
 have _:Nonempty {B:Finset (Fin d) // B.card=f}:=by
  obtain ⟨B,_,hB⟩:=Finset.exists_subset_card_eq
   (show f≤(Finset.univ:Finset (Fin d)).card by simpa)
  exact ⟨⟨B,hB⟩⟩
 have _:Nonempty Ω:=‹_›
 let μ:=ag.uniform Ω
 let ν:=ag.kG μ t
 have mG:(Real.exp 1*(f:ℝ)/(r:ℝ))*((f:ℝ)/(d:ℝ))≤Real.exp (-1):=by
  have NO:Real.exp 1<3:=lt_trans Real.exp_one_lt_d9 (by norm_num)
  have K8:(d:ℝ)=(L:ℝ) ^ 2*(f:ℝ):=by dsimp [d]; push_cast; ring
  have h1:(f:ℝ)/(r:ℝ)≤4*(L:ℝ):=by
   have hmul:(f:ℝ)≤(r:ℝ)*(4*(L:ℝ)):=(div_le_iff₀ (by positivity)).mp yB
   rw [div_le_iff₀ sD]
   linarith
  have h2:(f:ℝ)/(d:ℝ)=1/(L:ℝ) ^ 2:=by
   rw [K8]; field_simp
  have h3:(Real.exp 1*(f:ℝ)/(r:ℝ))*((f:ℝ)/(d:ℝ))≤
    Real.exp 1*(4*(L:ℝ))*(1/(L:ℝ) ^ 2):=by
   rw [h2,show Real.exp 1*(f:ℝ)/(r:ℝ)=Real.exp 1*((f:ℝ)/(r:ℝ)) by ring]
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le) (by positivity)
  have h4:Real.exp 1*(4*(L:ℝ))*(1/(L:ℝ) ^ 2)=4*Real.exp 1/(L:ℝ):=by
   field_simp
  have h5:4*Real.exp 1/(L:ℝ)≤1/3:=by
   rw [div_le_div_iff₀ uO (by norm_num)]
   linarith
  have h6:(1:ℝ)/3≤Real.exp (-1):=by
   rw [Real.exp_neg,one_div]
   exact inv_anti₀ (Real.exp_pos 1) NO.le
  linarith
 have p9:∀ i j:Fin t,i≠j→
   ν.au (fun S=>¬ ((S i).1∩(S j).1).card<(f:ℝ)/(4*(L:ℝ)))≤
    Real.exp (-9*z ^ 2):=by
  intro i j hij
  have Fd:ν.au (fun S=>¬ (((S i).1∩(S j).1).card:ℝ)<(f:ℝ)/(4*(L:ℝ)))≤
    ν.au (fun S=>r≤((S i).1∩(S j).1).card):=by
   apply ν.aO
   intro S hS
   exact Nat.ceil_le.mpr (le_of_not_gt hS)
  have lL:=fy μ hij (fun A B:Ω=>r≤(A.1∩B.1).card)
  have hq:(Nat.choose f r:ℝ)*((f:ℝ)/(d:ℝ)) ^ r≤Real.exp (-9*z ^ 2):=by
   calc (Nat.choose f r : ℝ) * ((f : ℝ) / (d : ℝ)) ^ r
     ≤(Real.exp 1*(f:ℝ)/(r:ℝ)) ^ r*((f:ℝ)/(d:ℝ)) ^ r:=
         mul_le_mul_of_nonneg_right (cX f r z8) (by positivity)
    _=((Real.exp 1*(f:ℝ)/(r:ℝ))*((f:ℝ)/(d:ℝ))) ^ r:=(mul_pow _ _ _).symm
    _≤(Real.exp (-1)) ^ r:=pow_le_pow_left₀ (by positivity) mG r
    _=Real.exp (-(r:ℝ)):=by rw [← Real.exp_nat_mul]; congr 1; ring
    _≤Real.exp (-9*z ^ 2):=Real.exp_le_exp.mpr (by linarith)
  calc ν.au (fun S=>¬ (((S i).1∩(S j).1).card:ℝ)<(f:ℝ)/(4*(L:ℝ)))
    ≤ν.au (fun S=>r≤((S i).1∩(S j).1).card):=Fd
   _≤μ.an (fun A=>μ.au (fun B=>r≤(A.1∩B.1).card)):=lL
   _≤μ.an (fun _=>Real.exp (-9*z ^ 2)):=by
        apply μ.dd
        intro A
        exact (dB ur Gz A.1 A.2).trans hq
   _=Real.exp (-9*z ^ 2):=μ.cC _
 let lQ:Finset (Fin t×Fin t):=Finset.univ.filter fun p=>p.1≠p.2
 have AH:ν.au (fun S=>∃ p∈lQ,
   ¬ (((S p.1).1∩(S p.2).1).card:ℝ)<(f:ℝ)/(4*(L:ℝ)))<1:=by
  have hsum:=ax ν lQ
   (fun p S=>¬ (((S p.1).1∩(S p.2).1).card:ℝ)<(f:ℝ)/(4*(L:ℝ)))
  have lx:(lQ.card:ℝ)≤(t:ℝ) ^ 2:=by
   exact_mod_cast (by
    calc lQ.card≤Fintype.card (Fin t×Fin t):=Finset.card_le_univ _
     _=t ^ 2:=by simp [sq])
  have oK:(t:ℝ)≤2*Real.exp (z ^ 2):=by
   have JK:(t:ℝ)<Real.exp (z ^ 2)+1:=Nat.ceil_lt_add_one (Real.exp_pos _).le
   have Kq:(1:ℝ)≤Real.exp (z ^ 2):=Real.one_le_exp (by positivity)
   linarith
  have wE:(t:ℝ) ^ 2≤4*Real.exp (2*z ^ 2):=by
   calc (t : ℝ) ^ 2 ≤ (2 * Real.exp (z ^ 2)) ^ 2 :=
         pow_le_pow_left₀ (Nat.cast_nonneg _) oK 2
    _=4*Real.exp (2*z ^ 2):=by rw [mul_pow,← Real.exp_nat_mul]; ring
  have yc:4*Real.exp (2*z ^ 2)*Real.exp (-9*z ^ 2)<1:=by
   rw [mul_assoc,← Real.exp_add]
   have Ao:(4:ℝ)≤z ^ 2:=by nlinarith
   have hle:Real.exp (2*z ^ 2+-9*z ^ 2)≤Real.exp (-2):=
    Real.exp_le_exp.mpr (by linarith)
   have EJ:(2:ℝ)<Real.exp 1:=lt_trans (by norm_num) Real.exp_one_gt_d9
   have Of:4*Real.exp (-2)<1:=by
    rw [Real.exp_neg,show Real.exp 2=(Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    have yW:(4:ℝ)<(Real.exp 1) ^ 2:=by nlinarith
    rw [mul_inv_lt_iff₀ (by positivity),one_mul]
    exact yW
   linarith
  calc ν.au (fun S=>∃ p∈lQ,
        ¬ (((S p.1).1∩(S p.2).1).card:ℝ)<(f:ℝ)/(4*(L:ℝ)))
    ≤∑ p∈lQ,ν.au (fun S=>
        ¬ (((S p.1).1∩(S p.2).1).card:ℝ)<(f:ℝ)/(4*(L:ℝ))):=hsum
   _≤∑ _p∈lQ,Real.exp (-9*z ^ 2):=
        Finset.sum_le_sum fun p hp=>p9 p.1 p.2 (Finset.mem_filter.mp hp).2
   _=(lQ.card:ℝ)*Real.exp (-9*z ^ 2):=by rw [Finset.sum_const,nsmul_eq_mul]
   _≤4*Real.exp (2*z ^ 2)*Real.exp (-9*z ^ 2):=
        mul_le_mul_of_nonneg_right (lx.trans wE) (Real.exp_pos _).le
   _<1:=yc
 obtain ⟨S,hS⟩:=aT ν AH
 refine ⟨fun i=>(S i).1,fun i=>(S i).2,fun i j hij=>?_⟩
 by_contra pS
 exact hS ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩,pS⟩
end
end aL
end
section
namespace aL
open scoped BigOperators
open Filter
structure ak where
 b:ℕ
 L:ℕ
 f:ℕ
 d:ℕ
 t:ℕ
 S:Fin t→Finset (Fin d)
 hb:4≤b
 hL:L=b ^ 2
 hf:0<f
 ho:∀ p,(S p).card=f
 jX:∀ p q,p≠q→4*L*(S p∩S q).card<f
namespace ak
variable (g:ak)
def Q:ℕ:=g.L*g.f
lemma cx:4*g.b≤g.L:=by
 rw [g.hL]
 have:=g.hb
 nlinarith
lemma iA:16≤g.L:=by
 have:=g.hb
 have:=g.cx
 omega
lemma jl:0<g.L:=by have:=g.iA; omega
lemma jS:0<g.Q:=Nat.mul_pos g.jl g.hf
instance kI:NeZero g.Q:=⟨g.jS.ne'⟩
abbrev Pt:=Fin g.d→ZMod g.Q
def M:ℕ:=g.Q ^ g.d
lemma ds:Fintype.card g.Pt=g.M:=by
 simp [Pt,M,ZMod.card]
lemma jB:0<g.M:=Nat.pow_pos g.jS
def jj (A:Finset (Fin g.d)):g.Pt:=
 fun r=>if r∈A then 1 else 0
def subsetSum (A:Finset (Fin g.d)) (x:g.Pt):ZMod g.Q:=
 ∑ r∈A,x r
def c6 (u:ZMod g.Q):ℕ:=u.val/g.f
lemma kb (u:ZMod g.Q):g.c6 u<g.L:=by
 rw [c6,Nat.div_lt_iff_lt_mul g.hf]
 have hu:u.val<g.Q:=u.val_lt
 simpa [Q] using hu
def bin (p:Fin g.t) (x:g.Pt):ℕ:=g.c6 (g.subsetSum (g.S p) x)
lemma ku (p:Fin g.t) (x:g.Pt):g.bin p x<g.L:=g.kb _
def cY (p:Fin g.t) (x:g.Pt):Fin g.L:=⟨g.bin p x,g.ku p x⟩
def fE (k:ℕ):Prop:=2*g.b+2≤k∧k≤g.L-2
lemma iQ (k:ℕ) (hk:g.fE k):k<g.L:=by
 have:=g.iA; rcases hk with ⟨_,_⟩; omega
def bm:ℕ:=g.L-2*g.b-3
noncomputable def dP:Finset (Fin g.L):=
 Finset.univ.filter fun k=>g.fE k.val
lemma i9:g.dP.card=g.bm:=by
 have h1:g.dP.card=(Finset.Icc (2*g.b+2) (g.L-2)).card:=by
  refine Finset.card_bij (fun k _=>k.val) ?_ ?_ ?_
  ·intro k hk
   rw [dP,Finset.mem_filter] at hk
   exact Finset.mem_Icc.mpr hk.2
  ·intro a _ b _ hab; exact Fin.ext hab
  ·intro n hn
   have wF:g.fE n:=Finset.mem_Icc.mp hn
   refine ⟨⟨n,g.iQ n wF⟩,?_,rfl⟩
   rw [dP,Finset.mem_filter]
   exact ⟨Finset.mem_univ _,wF⟩
 rw [h1,Nat.card_Icc,bm]
 have:=g.hb; have:=g.cx
 omega
def isBlock (p:Fin g.t) (x:g.Pt):Prop:=g.fE (g.bin p x)
noncomputable def blocks (p:Fin g.t):Finset g.Pt:=
 Finset.univ.filter fun x=>g.isBlock p x
def aa:ℕ:=(g.M/g.L)*g.bm
lemma fw (A:Finset (Fin g.d)) (x:g.Pt) {mn:Fin g.d} (qv:mn∈A)
  (δ:ZMod g.Q):
  g.subsetSum A (Function.update x mn (x mn+δ))=g.subsetSum A x+δ:=by
 unfold subsetSum
 rw [← Finset.add_sum_erase _ _ qv,← Finset.add_sum_erase A x qv]
 have Eb:∑ r∈A.erase mn,Function.update x mn (x mn+δ) r=
   ∑ r∈A.erase mn,x r:=by
  apply Finset.sum_congr rfl
  intro r hr
  exact Function.update_of_ne (Finset.ne_of_mem_erase hr) _ _
 rw [Eb,Function.update_self]
 ring
lemma hO (p:Fin g.t) (u:ZMod g.Q):
  (Finset.univ.filter fun x:g.Pt=>g.subsetSum (g.S p) x=u).card=
  (Finset.univ.filter fun x:g.Pt=>g.subsetSum (g.S p) x=0).card:=by
 have la:(g.S p).Nonempty:=Finset.card_pos.mp (by rw [g.ho p]; exact g.hf)
 obtain ⟨mn,qv⟩:=la
 refine Finset.card_bij (fun x _=>Function.update x mn (x mn-u)) ?_ ?_ ?_
 ·intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨Finset.mem_univ _,?_⟩
  rw [show x mn-u=x mn+(-u) by ring,g.fw _ _ qv,hx.2]
  ring
 ·intro x _ y _ l1
  funext r
  by_cases hr:r=mn
  ·subst hr
   have:=congrFun l1 r
   simp only [Function.update_self] at this
   exact sub_left_injective this
  ·have:=congrFun l1 r
   simpa [Function.update_of_ne hr] using this
 ·intro y hy
  rw [Finset.mem_filter] at hy
  refine ⟨Function.update y mn (y mn+u),?_,?_⟩
  ·rw [Finset.mem_filter]
   exact ⟨Finset.mem_univ _,by rw [g.fw _ _ qv,hy.2,zero_add]⟩
  ·funext r
   by_cases hr:r=mn
   ·subst hr; simp
   ·simp [Function.update_of_ne hr]
lemma eX (p:Fin g.t):
  (g.blocks p).card*g.L=g.M*g.bm:=by
 let fiber:ZMod g.Q→Finset g.Pt:=fun u=>
  Finset.univ.filter fun x:g.Pt=>g.subsetSum (g.S p) x=u
 have mT:∀ u,(fiber u).card=(fiber 0).card:=g.hO p
 have oT:∀ u v:ZMod g.Q,u≠v→Disjoint (fiber u) (fiber v):=by
  intro u v lC
  rw [Finset.disjoint_left]
  intro x Cg Fz
  rw [Finset.mem_filter] at Cg Fz
  exact lC (Cg.2.symm.trans Fz.2)
 have hM:g.M=g.Q*(fiber 0).card:=by
  rw [← g.ds]
  have l4:(Finset.univ:Finset g.Pt)=Finset.univ.biUnion fiber:=by
   ext x
   simp only [fiber,Finset.mem_univ,Finset.mem_biUnion,Finset.mem_filter,true_and,true_iff]
   exact ⟨g.subsetSum (g.S p) x,rfl⟩
  have lg:Set.PairwiseDisjoint (Finset.univ:Finset (ZMod g.Q)) fiber:=
   fun u _ v _ lC=>oT u v lC
  rw [← Finset.card_univ,l4,Finset.card_biUnion lg]
  simp only [mT,Finset.sum_const,Finset.card_univ,ZMod.card,smul_eq_mul]
 let pK:Finset (ZMod g.Q):=Finset.univ.filter fun u=>g.fE (g.c6 u)
 have xS:pK.card=g.bm*g.f:=by
  rw [← g.i9,← Fintype.card_fin g.f,← Finset.card_univ (α:=Fin g.f),
   ← Finset.card_product]
  refine Finset.card_bij
   (fun u _=>(⟨g.c6 u,g.kb u⟩,⟨u.val % g.f,Nat.mod_lt _ g.hf⟩)) ?_ ?_ ?_
  ·intro u hu
   rw [Finset.mem_filter] at hu
   refine Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩
   rw [dP,Finset.mem_filter]
   exact ⟨Finset.mem_univ _,hu.2⟩
  ·intro u₁ _ u₂ _ h
   have h1:u₁.val/g.f=u₂.val/g.f:=congrArg (fun x=>x.1.val) h
   have h2:u₁.val % g.f=u₂.val % g.f:=congrArg (fun x=>x.2.val) h
   apply ZMod.val_injective
   have e1:=Nat.div_add_mod u₁.val g.f
   have e2:=Nat.div_add_mod u₂.val g.f
   rw [h1,h2] at e1
   omega
  ·intro kr Md
   rcases kr with ⟨k,r⟩
   have hk:k∈g.dP:=(Finset.mem_product.mp Md).1
   rw [dP,Finset.mem_filter] at hk
   let n:ℕ:=g.f*k.val+r.val
   have hn:n<g.Q:=by
    dsimp [n,Q]
    have M5:k.val+1≤g.L:=k.isLt
    nlinarith [r.isLt,Nat.mul_le_mul_right g.f M5]
   have hdiv:n/g.f=k.val:=by
    dsimp [n]
    rw [Nat.mul_add_div g.hf,Nat.div_eq_of_lt r.isLt,add_zero]
   have xm:n % g.f=r.val:=by
    dsimp [n]
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt r.isLt]
   refine ⟨(n:ZMod g.Q),?_,?_⟩
   ·rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,by simpa [c6,ZMod.val_natCast_of_lt hn,hdiv] using hk.2⟩
   ·apply Prod.ext
    ·exact Fin.ext (by simp [c6,ZMod.val_natCast_of_lt hn,hdiv])
    ·exact Fin.ext (by simp [ZMod.val_natCast_of_lt hn,xm])
 have w8:(g.blocks p).card=pK.card*(fiber 0).card:=by
  have l4:g.blocks p=pK.biUnion fiber:=by
   ext x
   rw [blocks,Finset.mem_filter,Finset.mem_biUnion]
   constructor
   ·intro hx
    refine ⟨g.subsetSum (g.S p) x,?_,?_⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.2⟩
    ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
   ·rintro ⟨u,hu,Cg⟩
    rw [Finset.mem_filter] at hu Cg
    exact ⟨Finset.mem_univ _,by simpa [isBlock,bin,Cg.2] using hu.2⟩
  have lg:Set.PairwiseDisjoint (pK:Set (ZMod g.Q)) fiber:=
   fun u _ v _ lC=>oT u v lC
  rw [l4,Finset.card_biUnion lg]
  simp only [mT,Finset.sum_const,smul_eq_mul]
 set fc:=(fiber 0).card
 rw [w8,xS,hM]
 change g.bm*g.f*fc*g.L=g.L*g.f*fc*g.bm
 ring
lemma km (ht:0<g.t):g.L∣g.M:=by
 have hd:0<g.d:=by
  have la:(g.S ⟨0,ht⟩).Nonempty:=Finset.card_pos.mp (by rw [g.ho]; exact g.hf)
  exact Fin.pos la.choose
 obtain ⟨d',M1⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
 rw [M,M1,pow_succ,Q]
 exact ⟨g.f*(g.L*g.f) ^ d',by ring⟩
lemma cB (p:Fin g.t):(g.blocks p).card=g.aa:=by
 have zb:=g.km (Fin.pos p)
 apply Nat.eq_of_mul_eq_mul_right g.jl
 rw [g.eX p,aa,mul_right_comm,Nat.div_mul_cancel zb]
lemma eo (p:Fin g.t):
  (1-4/(g.b:ℝ))*(g.M:ℝ)≤((g.blocks p).card:ℝ):=by
 have oE:(4:ℝ)≤(g.b:ℝ):=by exact_mod_cast g.hb
 have r4:(0:ℝ)<(g.b:ℝ):=by linarith
 have uO:(0:ℝ)<(g.L:ℝ):=by exact_mod_cast g.jl
 have Kg:(g.L:ℝ)=(g.b:ℝ) ^ 2:=by rw [g.hL]; push_cast; ring
 have Gd:(g.L:ℝ)-4*(g.b:ℝ)≤(g.bm:ℝ):=by
  have h4:=g.cx
  have hb:=g.hb
  have m0:g.L-4*g.b≤g.bm:=by dsimp [bm]; omega
  have:=Nat.cast_le (α:=ℝ).mpr m0
  rwa [Nat.cast_sub h4,Nat.cast_mul,Nat.cast_ofNat] at this
 have heq:((g.blocks p).card:ℝ)*(g.L:ℝ)=(g.M:ℝ)*(g.bm:ℝ):=by
  exact_mod_cast g.eX p
 have hmul:(1-4/(g.b:ℝ))*(g.M:ℝ)*(g.L:ℝ)≤
   ((g.blocks p).card:ℝ)*(g.L:ℝ):=by
  rw [heq]
  have h1:(1-4/(g.b:ℝ))*(g.L:ℝ)=(g.L:ℝ)-4*(g.b:ℝ):=by
   rw [Kg]; field_simp
  calc (1 - 4 / (g.b : ℝ)) * (g.M : ℝ) * (g.L : ℝ)
    =(g.M:ℝ)*((1-4/(g.b:ℝ))*(g.L:ℝ)):=by ring
   _=(g.M:ℝ)*((g.L:ℝ)-4*(g.b:ℝ)):=by rw [h1]
   _ ≤ (g.M : ℝ) * (g.bm : ℝ) :=
        mul_le_mul_of_nonneg_left Gd (Nat.cast_nonneg _)
 exact le_of_mul_le_mul_right hmul uO
lemma jM (ht:0<g.t):0<g.aa:=by
 have zb:=g.km ht
 have hq:0<g.M/g.L:=Nat.div_pos (Nat.le_of_dvd g.jB zb) g.jl
 have hk:0<g.bm:=by
  dsimp [bm]; have:=g.hb; have:=g.cx; omega
 exact Nat.mul_pos hq hk
def a9 (p:Fin g.t) (x:g.Pt) (c:Fin g.b):g.Pt:=
 let shift:ℕ:=g.bin p x-2*(c.val+1)
 fun r=>x r-(shift:ZMod g.Q)*g.jj (g.S p) r
abbrev iH:=Fin g.b×g.Pt×Fin g.L
def bO (p:Fin g.t) (x:g.Pt) (c:Fin g.b):g.iH:=
 (c,g.a9 p x c,g.cY p x)
lemma iJ (A B:Finset (Fin g.d)):
  g.subsetSum B (g.jj A)=((A∩B).card:ZMod g.Q):=by
 unfold subsetSum jj
 rw [Finset.sum_boole]
 congr 1
 apply congrArg Finset.card
 ext r
 simp [and_comm]
lemma eW (p q:Fin g.t) (x:g.Pt) (c:Fin g.b):
  g.subsetSum (g.S q) (g.a9 p x c)=
   g.subsetSum (g.S q) x-
    ((g.bin p x-2*(c.val+1):ℕ):ZMod g.Q)*((g.S p∩g.S q).card:ZMod g.Q):=by
 unfold subsetSum a9
 simp only [Finset.sum_sub_distrib,← Finset.mul_sum]
 rw [show ∑ r∈g.S q,g.jj (g.S p) r=g.subsetSum (g.S q) (g.jj (g.S p)) from rfl,
  g.iJ]
lemma kc (p:Fin g.t) (x:g.Pt) (hx:g.isBlock p x) (c:Fin g.b):
  g.bin p (g.a9 p x c)=2*(c.val+1):=by
 unfold bin
 rw [g.eW,Finset.inter_self,g.ho p]
 set s:=g.subsetSum (g.S p) x
 set k:=s.val/g.f
 set rem:=s.val % g.f
 have EC:g.bin p x=k:=rfl
 rw [EC]
 have IT:2*(c.val+1)≤k:=by
  have:=hx.1; have:=c.isLt; omega
 have xg:rem<g.f:=Nat.mod_lt _ g.hf
 have hdiv:g.f*k+rem=s.val:=Nat.div_add_mod s.val g.f
 have rG:g.f*(2*(c.val+1))+rem<g.Q:=by
  have hQ:g.Q=g.L*g.f:=rfl
  have hle:2*(c.val+1)+1≤g.L:=by
   have:=c.isLt; have:=g.hb; have:=g.cx; omega
  nlinarith [Nat.mul_le_mul_right g.f hle]
 have hcast:s-((k-2*(c.val+1):ℕ):ZMod g.Q)*(g.f:ZMod g.Q)=
   ((g.f*(2*(c.val+1))+rem:ℕ):ZMod g.Q):=by
  apply sub_eq_iff_eq_add.mpr
  have m0:s.val=g.f*(2*(c.val+1))+rem+(k-2*(c.val+1))*g.f:=by
   have k8:(k-2*(c.val+1))*g.f+2*(c.val+1)*g.f=k*g.f:=by
    rw [← Nat.add_mul,Nat.sub_add_cancel IT]
   nlinarith
  conv_lhs=>rw [← ZMod.natCast_zmod_val s]
  rw [← Nat.cast_mul,← Nat.cast_add]
  exact congrArg (Nat.cast (R:=ZMod g.Q)) m0
 rw [hcast,c6,ZMod.val_natCast_of_lt rG,
  Nat.mul_add_div g.hf,Nat.div_eq_of_lt xg,add_zero]
lemma gV {p:Fin g.t} {x x':g.Pt} {c c':Fin g.b}
  (heq:g.bO p x c=g.bO p x' c'):c=c'∧x=x':=by
 have hc:c=c':=congrArg Prod.fst heq
 subst hc
 have hk:g.bin p x=g.bin p x':=congrArg (fun a=>a.2.2.val) heq
 have hy:g.a9 p x c=g.a9 p x' c:=congrArg (fun a=>a.2.1) heq
 refine ⟨rfl,?_⟩
 funext r
 have hr:=congrFun hy r
 simp only [a9,hk] at hr
 exact sub_left_injective hr
def bF (q:Fin g.t) (a:g.iH):Prop:=
 ∃ x:g.Pt,g.isBlock q x∧g.bO q x a.1=a
lemma cL {q:Fin g.t} {a:g.iH}
  (ha:g.bF q a):g.bin q a.2.1=2*(a.1.val+1):=by
 obtain ⟨x,hx,Ft⟩:=ha
 have hy:g.a9 q x a.1=a.2.1:=congrArg (fun z=>z.2.1) Ft
 rw [← hy]
 exact g.kc q x hx a.1
def cU (k₁ k₂:ℕ):Prop:=
 k₁<g.L∧k₂<g.L∧
  ((k₁+2≤k₂∧k₂+2≤k₁+g.L)∨(k₂+2≤k₁∧k₁+2≤k₂+g.L))
lemma eN {c₁ c₂:Fin g.b} (la:c₁≠c₂):
  g.cU (2*(c₁.val+1)) (2*(c₂.val+1)):=by
 have hb:=g.hb; have Oi:=g.cx
 have h1:=c₁.isLt; have h2:=c₂.isLt
 have hv:c₁.val≠c₂.val:=fun h=>la (Fin.ext h)
 refine ⟨by omega,by omega,?_⟩
 omega
lemma eR (c:Fin g.b) {k:ℕ} (hk:g.fE k):
  g.cU (2*(c.val+1)) k:=by
 have h1:=c.isLt
 have h2:=g.iQ k hk
 rcases hk with ⟨_,_⟩
 exact ⟨by omega,h2,Or.inl ⟨by omega,by omega⟩⟩
lemma gB (a b:ZMod g.Q):
  (a-b).val=if b.val≤a.val then a.val-b.val else g.Q+a.val-b.val:=by
 split_ifs with IC
 ·have heq:a-b=((a.val-b.val:ℕ):ZMod g.Q):=by
   rw [Nat.cast_sub IC,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [heq,ZMod.val_natCast_of_lt (by have:=a.val_lt; omega)]
 ·have heq:a-b=((g.Q+a.val-b.val:ℕ):ZMod g.Q):=by
   have hle:b.val≤g.Q+a.val:=by have:=b.val_lt; omega
   rw [Nat.cast_sub hle,Nat.cast_add,ZMod.natCast_self,zero_add,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [heq,ZMod.val_natCast_of_lt (by have:=a.val_lt; omega)]
lemma d3 {u v:ZMod g.Q}
  (oC:g.cU (g.c6 u) (g.c6 v)):
  g.f<(u-v).val∧g.f<(v-u).val:=by
 rcases oC with ⟨_,_,E0⟩
 have hf:=g.hf
 have hQ:g.Q=g.L*g.f:=rfl
 have JQ:g.c6 u*g.f≤u.val:=by
  rw [mul_comm]; exact Nat.mul_div_le u.val g.f
 have JP:u.val<(g.c6 u+1)*g.f:=by
  rw [mul_comm]; exact Nat.lt_mul_div_succ u.val hf
 have Je:g.c6 v*g.f≤v.val:=by
  rw [mul_comm]; exact Nat.mul_div_le v.val g.f
 have JS:v.val<(g.c6 v+1)*g.f:=by
  rw [mul_comm]; exact Nat.lt_mul_div_succ v.val hf
 rw [g.gB u v,g.gB v u]
 rcases E0 with ⟨Ej,D5⟩ | ⟨Ej,D5⟩
 ·have h1:u.val+g.f<v.val:=by nlinarith
  have h2:v.val+g.f<g.Q+u.val:=by nlinarith
  have CB:u.val<v.val:=by omega
  have hnot:¬ v.val≤u.val:=by omega
  simp only [hnot,CB.le,↓reduceIte]
  omega
 ·have h1:v.val+g.f<u.val:=by nlinarith
  have h2:u.val+g.f<g.Q+v.val:=by nlinarith
  have lC:v.val<u.val:=by omega
  have hnot:¬ u.val≤v.val:=by omega
  simp only [hnot,lC.le,↓reduceIte]
  omega
lemma ch {u v:ZMod g.Q} {δ:ℤ}
  (oC:g.cU (g.c6 u) (g.c6 v))
  (C5:δ.natAbs<g.f) (heq:u-v=(δ:ZMod g.Q)):False:=by
 have ⟨h1,h2⟩:=g.d3 oC
 have Jc:g.f≤g.Q:=Nat.le_mul_of_pos_left g.f g.jl
 rcases Int.natAbs_eq δ with lD | Gw
 ·have hcast:(δ:ZMod g.Q)=(δ.natAbs:ZMod g.Q):=by
   have:=congrArg (Int.cast (R:=ZMod g.Q)) lD
   simpa using this
  rw [heq,hcast,ZMod.val_natCast_of_lt (lt_of_lt_of_le C5 Jc)] at h1
  omega
 ·have hcast:-(δ:ZMod g.Q)=(δ.natAbs:ZMod g.Q):=by
   have:=congrArg (Int.cast (R:=ZMod g.Q)) Gw
   simp only [Int.cast_neg,Int.cast_natCast] at this
   rw [this,neg_neg]
  have CB:v-u=(δ.natAbs:ZMod g.Q):=by
   calc v-u=-(u-v):=by ring
    _=-(δ:ZMod g.Q):=by rw [heq]
    _=(δ.natAbs:ZMod g.Q):=hcast
  rw [CB,ZMod.val_natCast_of_lt (lt_of_lt_of_le C5 Jc)] at h2
  omega
lemma bX {p q:Fin g.t} (hpq:p≠q) (x:g.Pt) (c:Fin g.b):
  ∃ δ:ℤ,4*δ.natAbs<g.f∧
   g.subsetSum (g.S q) (g.a9 p x c)-g.subsetSum (g.S q) x=(δ:ZMod g.Q):=by
 let shift:ℕ:=g.bin p x-2*(c.val+1)
 refine ⟨-((shift*(g.S p∩g.S q).card:ℕ):ℤ),?_,?_⟩
 ·simp only [Int.natAbs_neg,Int.natAbs_natCast]
  have zP:shift≤g.L:=by
   have:=g.ku p x; dsimp [shift]; omega
  have h1:4*(shift*(g.S p∩g.S q).card)≤4*g.L*(g.S p∩g.S q).card:=by
   have:=Nat.mul_le_mul_right (g.S p∩g.S q).card zP
   linarith
  exact lt_of_le_of_lt h1 (g.jX p q hpq)
 ·rw [g.eW]
  push_cast
  ring
lemma bU {p q:Fin g.t} (hpq:p≠q) {x:g.Pt} {c:Fin g.b}
  (MM:g.isBlock q x) (LL:g.bF q (g.bO p x c)):False:=by
 obtain ⟨δ,C5,heq⟩:=g.bX hpq x c
 have KV:g.c6 (g.subsetSum (g.S q) (g.a9 p x c))=2*(c.val+1):=
  g.cL LL
 have oC:g.cU (g.c6 (g.subsetSum (g.S q) (g.a9 p x c)))
   (g.c6 (g.subsetSum (g.S q) x)):=by
  rw [KV]
  exact g.eR c MM
 exact g.ch oC (by omega) heq
lemma dY {p₁ p₂ q:Fin g.t} (h1:p₁≠q) (h2:p₂≠q)
  {x:g.Pt} {c₁ c₂:Fin g.b} (hc:c₁≠c₂)
  (IJ:g.bF q (g.bO p₁ x c₁))
  (Ii:g.bF q (g.bO p₂ x c₂)):False:=by
 obtain ⟨ve,F6,y5⟩:=g.bX h1 x c₁
 obtain ⟨δ₂,Ga,AJ⟩:=g.bX h2 x c₂
 have oI:g.subsetSum (g.S q) (g.a9 p₁ x c₁)-
   g.subsetSum (g.S q) (g.a9 p₂ x c₂)=((ve-δ₂:ℤ):ZMod g.Q):=by
  rw [Int.cast_sub,← y5,← AJ]; ring
 have ID:(ve-δ₂).natAbs<g.f:=by
  have K0:=Int.natAbs_sub_le ve δ₂
  omega
 have nK:g.c6 (g.subsetSum (g.S q) (g.a9 p₁ x c₁))=2*(c₁.val+1):=
  g.cL IJ
 have td:g.c6 (g.subsetSum (g.S q) (g.a9 p₂ x c₂))=2*(c₂.val+1):=
  g.cL Ii
 have oC:g.cU (g.c6 (g.subsetSum (g.S q) (g.a9 p₁ x c₁)))
   (g.c6 (g.subsetSum (g.S q) (g.a9 p₂ x c₂))):=by
  rw [nK,td]
  exact g.eN hc
 exact g.ch oC ID oI
abbrev aq (b lc:ℕ) (gc:Fin b→ℕ):=
 (Fin b×Fin lc) ⊕ (Σ c:Fin b,Fin (gc c))
def aq.color {b lc:ℕ} {gc:Fin b→ℕ}:aq b lc gc→Fin b
 | Sum.inl (c,_)=>c
 | Sum.inr ⟨c,_⟩=>c
def aD {b lc:ℕ} {gc:Fin b→ℕ} (H:SimpleGraph (aq b lc gc)):Prop:=
 (∀ c₁ i₁ c₂ i₂,¬ H.Adj (Sum.inl (c₁,i₁)) (Sum.inl (c₂,i₂)))∧
 (∀ c i₁ i₂,¬ H.Adj (Sum.inr ⟨c,i₁⟩) (Sum.inr ⟨c,i₂⟩))∧
 (∀ c₁ i₁ c₂ i₂,H.Adj (Sum.inl (c₁,i₁)) (Sum.inr ⟨c₂,i₂⟩)→c₁=c₂)
structure av (b lc:ℕ) (gc:Fin b→ℕ) where
 leaf:Fin b→Equiv.Perm (Fin lc)
 guard:(c:Fin b)→Equiv.Perm (Fin (gc c))
inductive al (lc:ℕ) (gc:Fin g.b→ℕ) where
 | leaf (x:g.Pt) (c:Fin g.b) (idx:Fin lc)
 | guard (c:Fin g.b) (y:g.Pt) (k:Fin g.L) (idx:Fin (gc c))
 deriving DecidableEq
def f3 (lc:ℕ) (gc:Fin g.b→ℕ):
  g.al lc gc ≃
   (g.Pt×Fin g.b×Fin lc) ⊕ (Σ c:Fin g.b,g.Pt×Fin g.L×Fin (gc c)) where
 toFun
  | .leaf x c idx=>Sum.inl (x,c,idx)
  | .guard c y k idx=>Sum.inr ⟨c,y,k,idx⟩
 invFun
  | Sum.inl (x,c,idx)=>.leaf x c idx
  | Sum.inr ⟨c,y,k,idx⟩=>.guard c y k idx
 left_inv v:=by cases v<;>rfl
 right_inv v:=by rcases v with ⟨x,c,idx⟩ | ⟨c,y,k,idx⟩<;>rfl
instance j3 (lc:ℕ) (gc:Fin g.b→ℕ):Fintype (g.al lc gc):=
 Fintype.ofEquiv _ (g.f3 lc gc).symm
lemma iT (lc:ℕ) (gc:Fin g.b→ℕ):
  Fintype.card (g.al lc gc)=
   g.M*(g.b*lc+g.L*∑ c:Fin g.b,gc c):=by
 rw [Fintype.card_congr (g.f3 lc gc),Fintype.card_sum,
  Fintype.card_prod,Fintype.card_prod,Fintype.card_sigma]
 simp only [Fintype.card_prod,Fintype.card_fin,g.ds]
 rw [show (∑ c:Fin g.b,g.M*(g.L*gc c))=g.M*(g.L*∑ c:Fin g.b,gc c) by
  rw [Finset.mul_sum,Finset.mul_sum]]
 ring
def aw {lc:ℕ} {gc:Fin g.b→ℕ} (p:Fin g.t) (x:g.Pt)
  (π:av g.b lc gc):aq g.b lc gc→ g.al lc gc
 | Sum.inl (c,idx)=>.leaf x c (π.leaf c idx)
 | Sum.inr ⟨c,idx⟩=>.guard c (g.a9 p x c) (g.cY p x) (π.guard c idx)
lemma c0 {lc:ℕ} {gc:Fin g.b→ℕ} (p:Fin g.t) (x:g.Pt)
  (π:av g.b lc gc):Function.Injective (g.aw p x π):=by
 rintro (⟨c₁,i₁⟩ | ⟨c₁,i₁⟩) (⟨c₂,i₂⟩ | ⟨c₂,i₂⟩) h
 ·simp only [aw,al.leaf.injEq] at h
  rcases h with ⟨_,rfl,hi⟩
  simp [(π.leaf c₁).injective hi]
 ·cases h
 ·cases h
 ·simp only [aw,al.guard.injEq] at h
  rcases h with ⟨rfl,_,_,hi⟩
  have K3:π.guard c₁ i₁=π.guard c₁ i₂:=eq_of_heq hi
  simp [(π.guard c₁).injective K3]
def inBlock {lc:ℕ} {gc:Fin g.b→ℕ} (p:Fin g.t) (x:g.Pt):g.al lc gc→Prop
 | .leaf x' _ _=>g.isBlock p x∧x'=x
 | .guard c y k _=>g.isBlock p x∧g.bO p x c=(c,y,k)
def bS {lc:ℕ} {gc:Fin g.b→ℕ} (p:Fin g.t):g.al lc gc→Prop
 | .leaf x _ _=>g.isBlock p x
 | .guard c y k _=>g.bF p (c,y,k)
lemma aV {lc:ℕ} {gc:Fin g.b→ℕ}
  (p:Fin g.t) (v:g.al lc gc):
  g.bS p v↔∃ x:g.Pt,g.inBlock p x v:=by
 cases v with
 | leaf x c idx=>simp [bS,inBlock]
 | guard c y k idx=>simp [bS,inBlock,bF]
lemma c7 {lc:ℕ} {gc:Fin g.b→ℕ} {p:Fin g.t} {x x':g.Pt}
  {v:g.al lc gc} (h:g.inBlock p x v) (h':g.inBlock p x' v):x=x':=by
 cases v with
 | leaf y c idx=>exact h.2.symm.trans h'.2
 | guard c y k idx=>exact (g.gV (h.2.trans h'.2.symm)).2
lemma aY {lc:ℕ} {gc:Fin g.b→ℕ} {p:Fin g.t} {x:g.Pt}
  (hx:g.isBlock p x) (π:av g.b lc gc) (w:aq g.b lc gc):
  g.inBlock p x (g.aw p x π w):=by
 rcases w with ⟨c,i⟩ | ⟨c,i⟩
 ·exact ⟨hx,rfl⟩
 ·exact ⟨hx,rfl⟩
lemma dv {lc:ℕ} {gc:Fin g.b→ℕ} {p:Fin g.t} {x:g.Pt}
  (π:av g.b lc gc) {v:g.al lc gc} (hv:g.inBlock p x v):
  ∃ w:aq g.b lc gc,g.aw p x π w=v:=by
 cases v with
 | leaf x' c idx=>
  rcases hv with ⟨_,rfl⟩
  exact ⟨Sum.inl (c,(π.leaf c).symm idx),by simp [aw]⟩
 | guard c y k idx=>
  rcases hv with ⟨_,l3⟩
  have hy:g.a9 p x c=y:=congrArg (fun a=>a.2.1) l3
  have hk:g.cY p x=k:=congrArg (fun a=>a.2.2) l3
  exact ⟨Sum.inr ⟨c,(π.guard c).symm idx⟩,by simp [aw,hy,hk]⟩
def kx {lc:ℕ} {gc:Fin g.b→ℕ} (H:SimpleGraph (aq g.b lc gc))
  (π:av g.b lc gc) (p:Fin g.t) (x:g.Pt) (u v:g.al lc gc):Prop:=
 g.isBlock p x∧∃ w₁ w₂:aq g.b lc gc,
  H.Adj w₁ w₂∧g.aw p x π w₁=u∧g.aw p x π w₂=v
def iI {lc:ℕ} {gc:Fin g.b→ℕ} (H:SimpleGraph (aq g.b lc gc))
  (π:Fin g.t→ g.Pt→av g.b lc gc):SimpleGraph (g.al lc gc) where
 Adj u v:=∃ p:Fin g.t,∃ x:g.Pt,g.kx H (π p x) p x u v
 symm:=⟨by
  rintro u v ⟨p,x,hx,w₁,w₂,k3,rfl,rfl⟩
  exact ⟨p,x,hx,w₂,w₁,k3.symm,rfl,rfl⟩⟩
 loopless:=⟨by
  rintro u ⟨p,x,_,w₁,w₂,k3,IH,Ng⟩
  have:w₁=w₂:=g.c0 p x (π p x) (IH.trans Ng.symm)
  subst this
  exact H.loopless.irrefl w₁ k3⟩
lemma fo {lc:ℕ} {gc:Fin g.b→ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  {q:Fin g.t} {x₁ lf:g.Pt} (lO:g.isBlock q x₁) (lS:g.isBlock q lf)
  (w₁ w₂:aq g.b lc gc):
  (g.iI H π).Adj (g.aw q x₁ (π q x₁) w₁) (g.aw q lf (π q lf) w₂)↔
    x₁=lf∧H.Adj w₁ w₂:=by
 constructor
 ·rintro ⟨p,x,BL,a₁,a₂,k3,lT,ml⟩
  have qW:g.bS q (g.aw p x (π p x) a₁):=by
   rw [lT]; exact (g.aV q _).mpr ⟨x₁,g.aY lO _ _⟩
  have oc:g.bS q (g.aw p x (π p x) a₂):=by
   rw [ml]; exact (g.aV q _).mpr ⟨lf,g.aY lS _ _⟩
  have hpq:p=q:=by
   by_contra la
   rcases a₁ with ⟨c₁,i₁⟩ | ⟨c₁,i₁⟩<;>rcases a₂ with ⟨c₂,i₂⟩ | ⟨c₂,i₂⟩
   ·exact hH.1 c₁ i₁ c₂ i₂ k3
   ·exact g.bU la qW oc
   ·exact g.bU la oc qW
   ·have hc:c₁≠c₂:=fun h=>by subst h; exact hH.2.1 c₁ i₁ i₂ k3
    exact g.dY la la hc qW oc
  subst hpq
  have Dc:g.inBlock p x (g.aw p x₁ (π p x₁) w₁):=by
   rw [← lT]; exact g.aY BL _ _
  have DL:g.inBlock p x (g.aw p lf (π p lf) w₂):=by
   rw [← ml]; exact g.aY BL _ _
  have C7:x=x₁:=g.c7 Dc (g.aY lO _ _)
  have EW:x=lf:=g.c7 DL (g.aY lS _ _)
  subst C7; subst EW
  have Ey:a₁=w₁:=g.c0 p x (π p x) lT
  have Fq:a₂=w₂:=g.c0 p x (π p x) ml
  subst Ey; subst Fq
  exact ⟨rfl,k3⟩
 ·rintro ⟨rfl,k3⟩
  exact ⟨q,x₁,lO,w₁,w₂,k3,rfl,rfl⟩
lemma gT:
  ∀ᶠ b:ℕ in atTop,∀ᶠ z:ℝ in atTop,
   ∃ g:ak,
    g.b=b∧g.L=b ^ 2∧
    g.f=⌈(b:ℝ) ^ 4*z ^ 2⌉₊∧
    g.d=g.L ^ 2*g.f∧
    g.t=⌈Real.exp (z ^ 2)⌉₊∧
    0<g.t:=by
 filter_upwards [gk,eventually_ge_atTop (4:ℕ)] with b xT hb
 filter_upwards [xT,eventually_ge_atTop (1:ℝ)] with z hz LD
 obtain ⟨S,ho,jX⟩:=hz
 have oE:(4:ℝ)≤(b:ℝ):=by exact_mod_cast hb
 have hf:0<⌈(b:ℝ) ^ 4*z ^ 2⌉₊:=Nat.ceil_pos.mpr (by positivity)
 have ht:0<⌈Real.exp (z ^ 2)⌉₊:=Nat.ceil_pos.mpr (Real.exp_pos _)
 have A2:(0:ℝ)<4*((b ^ 2:ℕ):ℝ):=by
  have:0<b ^ 2:=by positivity
  positivity
 refine ⟨⟨b,b ^ 2,⌈(b:ℝ) ^ 4*z ^ 2⌉₊,(b ^ 2) ^ 2*⌈(b:ℝ) ^ 4*z ^ 2⌉₊,
   ⌈Real.exp (z ^ 2)⌉₊,S,hb,rfl,hf,ho,fun p q hpq=>?_⟩,
  rfl,rfl,rfl,rfl,rfl,ht⟩
 have hR:=(lt_div_iff₀ A2).mp (jX p q hpq)
 have KT:((4*b ^ 2*(S p∩S q).card:ℕ):ℝ)<(⌈(b:ℝ) ^ 4*z ^ 2⌉₊:ℝ):=by
  push_cast at hR ⊢
  linarith
 exact_mod_cast KT
end ak
end aL
end
section
namespace aL
namespace ak
variable (g:ak)
def gx {lc:ℕ} {gc:Fin g.b→ℕ}:
  g.al lc gc→ g.al lc gc→Prop
 | .guard c₁ lI k₁ _,.guard c₂ lY k₂ _=>
   c₁≠c₂∧∃ p₁ p₂:Fin g.t,p₁≠p₂∧∃ x:g.Pt,
    g.isBlock p₁ x∧g.isBlock p₂ x∧
    g.bO p₁ x c₁=(c₁,lI,k₁)∧
    g.bO p₂ x c₂=(c₂,lY,k₂)
 | _,_=>False
lemma jJ {lc:ℕ} {gc:Fin g.b→ℕ} {u v:g.al lc gc}
  (h:g.gx u v):g.gx v u:=by
 cases u with
 | leaf _ _ _=>cases h
 | guard c₁ lI k₁ i₁=>
  cases v with
  | leaf _ _ _=>cases h
  | guard c₂ lY k₂ i₂=>
   rcases h with ⟨hc,p₁,p₂,hp,x,lO,lS,ny,p8⟩
   exact ⟨hc.symm,p₂,p₁,hp.symm,x,lS,lO,p8,ny⟩
lemma iX {lc:ℕ} {gc:Fin g.b→ℕ} (u:g.al lc gc):
  ¬ g.gx u u:=by
 cases u with
 | leaf _ _ _=>intro h; exact h
 | guard c y k i=>rintro ⟨hc,_⟩; exact hc rfl
lemma ec {lc:ℕ} {gc:Fin g.b→ℕ} {q:Fin g.t}
  {u v:g.al lc gc} (hu:g.bS q u) (hv:g.bS q v)
  (k3:g.gx u v):False:=by
 cases u with
 | leaf _ _ _=>cases k3
 | guard c₁ lI k₁ i₁=>
  cases v with
  | leaf _ _ _=>cases k3
  | guard c₂ lY k₂ i₂=>
   rcases k3 with ⟨hc,p₁,p₂,hp,x,lO,lS,ny,p8⟩
   have yN:g.bF q (g.bO p₁ x c₁):=ny.symm ▸ hu
   have yG:g.bF q (g.bO p₂ x c₂):=p8.symm ▸ hv
   by_cases h1:p₁=q
   ·subst h1
    exact g.bU hp.symm lO yG
   ·by_cases h2:p₂=q
    ·subst h2
     exact g.bU hp lS yN
    ·exact g.dY h1 h2 hc yN yG
def bQ {lc:ℕ} {gc:Fin g.b→ℕ} (H:SimpleGraph (aq g.b lc gc))
  (π:Fin g.t→ g.Pt→av g.b lc gc):SimpleGraph (g.al lc gc) where
 Adj u v:=(g.iI H π).Adj u v∨g.gx u v
 symm:=⟨fun _ _ h=>h.elim (fun h1=>Or.inl h1.symm) (fun h2=>Or.inr (g.jJ h2))⟩
 loopless:=⟨fun u h=>h.elim (fun h1=>(g.iI H π).loopless.irrefl u h1)
  (g.iX u)⟩
lemma dH {lc:ℕ} {gc:Fin g.b→ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  {q:Fin g.t} {x₁ lf:g.Pt} (lO:g.isBlock q x₁) (lS:g.isBlock q lf)
  (w₁ w₂:aq g.b lc gc):
  (g.bQ H π).Adj (g.aw q x₁ (π q x₁) w₁) (g.aw q lf (π q lf) w₂)↔
    x₁=lf∧H.Adj w₁ w₂:=by
 constructor
 ·rintro (mG | n7)
  ·exact (g.fo hH π lO lS w₁ w₂).mp mG
  ·have hu:g.bS q (g.aw q x₁ (π q x₁) w₁):=
    (g.aV q _).mpr ⟨x₁,g.aY lO _ _⟩
   have hv:g.bS q (g.aw q lf (π q lf) w₂):=
    (g.aV q _).mpr ⟨lf,g.aY lS _ _⟩
   exact (g.ec hu hv n7).elim
 ·intro h
  exact Or.inl ((g.fo hH π lO lS w₁ w₂).mpr h)
lemma dq {lc:ℕ} {gc:Fin g.b→ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  {q:Fin g.t} {x:g.Pt} (hx:g.isBlock q x) (w₁ w₂:aq g.b lc gc):
  (g.bQ H π).Adj (g.aw q x (π q x) w₁) (g.aw q x (π q x) w₂)↔
    H.Adj w₁ w₂:=by
 simpa using g.dH hH π hx hx w₁ w₂
lemma dL {lc:ℕ} {gc:Fin g.b→ℕ}
  (H:SimpleGraph (aq g.b lc gc))
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  {p₁ p₂:Fin g.t} (hp:p₁≠p₂) {x:g.Pt} (lO:g.isBlock p₁ x) (lS:g.isBlock p₂ x)
  {c₁ c₂:Fin g.b} (hc:c₁≠c₂) {lI lY:g.Pt} {k₁ k₂:Fin g.L}
  (ny:g.bO p₁ x c₁=(c₁,lI,k₁))
  (p8:g.bO p₂ x c₂=(c₂,lY,k₂))
  (i₁:Fin (gc c₁)) (i₂:Fin (gc c₂)):
  (g.bQ H π).Adj (.guard c₁ lI k₁ i₁) (.guard c₂ lY k₂ i₂):=
 Or.inr ⟨hc,p₁,p₂,hp,x,lO,lS,ny,p8⟩
def al.b9 {lc:ℕ} {gc:Fin g.b→ℕ}:g.al lc gc→Prop
 | .leaf _ _ _=>True
 | .guard _ _ _ _=>False
def al.color {lc:ℕ} {gc:Fin g.b→ℕ}:g.al lc gc→Fin g.b
 | .leaf _ c _=>c
 | .guard c _ _ _=>c
lemma dC {lc:ℕ} {gc:Fin g.b→ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  (x₁ lf:g.Pt) (c₁ c₂:Fin g.b) (i₁ i₂:Fin lc):
  ¬ (g.bQ H π).Adj (.leaf x₁ c₁ i₁) (.leaf lf c₂ i₂):=by
 rintro (⟨p,x,_,w₁,w₂,k3,lT,ml⟩ | n7)
 ·rcases w₁ with ⟨a₁,lv⟩ | ⟨a₁,lv⟩<;>rcases w₂ with ⟨a₂,lb⟩ | ⟨a₂,lb⟩
  ·exact hH.1 a₁ lv a₂ lb k3
  ·cases ml
  ·cases lT
  ·cases lT
 ·exact n7
lemma cV {lc:ℕ} {gc:Fin g.b→ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  (c:Fin g.b) (lI lY:g.Pt) (k₁ k₂:Fin g.L) (i₁ i₂:Fin (gc c)):
  ¬ (g.bQ H π).Adj (.guard c lI k₁ i₁) (.guard c lY k₂ i₂):=by
 rintro (⟨p,x,_,w₁,w₂,k3,lT,ml⟩ | ⟨hc,_⟩)
 ·rcases w₁ with ⟨a₁,lv⟩ | ⟨a₁,lv⟩<;>rcases w₂ with ⟨a₂,lb⟩ | ⟨a₂,lb⟩
  ·cases lT
  ·cases lT
  ·cases ml
  ·simp only [aw,al.guard.injEq] at lT ml
   rcases lT with ⟨rfl,_,_,_⟩
   rcases ml with ⟨rfl,_,_,_⟩
   exact hH.2.1 _ lv lb k3
 ·exact hc rfl
lemma bB {lc:ℕ} {gc:Fin g.b→ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  (x:g.Pt) (c:Fin g.b) (i:Fin lc)
  (c':Fin g.b) (y:g.Pt) (k:Fin g.L) (j:Fin (gc c')):
  (g.bQ H π).Adj (.leaf x c i) (.guard c' y k j)↔
    c=c'∧∃ p:Fin g.t,g.isBlock p x∧
     g.bO p x c'=(c',y,k)∧
     H.Adj (Sum.inl (c,(π p x).leaf c |>.symm i))
        (Sum.inr ⟨c',(π p x).guard c' |>.symm j⟩):=by
 constructor
 ·rintro (⟨p,x',BL,w₁,w₂,k3,lT,ml⟩ | n7)
  ·rcases w₁ with ⟨a₁,Ff⟩ | ⟨a₁,Ff⟩<;>rcases w₂ with ⟨a₂,A3⟩ | ⟨a₂,A3⟩
   ·cases ml
   ·simp only [aw,al.leaf.injEq] at lT
    simp only [aw,al.guard.injEq] at ml
    rcases lT with ⟨rfl,rfl,rfl⟩
    rcases ml with ⟨rfl,rfl,rfl,hj⟩
    have qN:(π p x').guard a₂ A3=j:=eq_of_heq hj
    subst qN
    exact ⟨hH.2.2 a₁ Ff a₂ A3 k3,p,BL,rfl,by simpa using k3⟩
   ·cases lT
   ·cases lT
  ·exact n7.elim
 ·rintro ⟨_,p,BL,l3,k3⟩
  have hy:g.a9 p x c'=y:=congrArg (fun a=>a.2.1) l3
  have hk:g.cY p x=k:=congrArg (fun a=>a.2.2) l3
  refine Or.inl ⟨p,x,BL,Sum.inl (c,((π p x).leaf c).symm i),
   Sum.inr ⟨c',((π p x).guard c').symm j⟩,k3,?_,?_⟩
  ·simp [aw]
  ·simp [aw,hy,hk]
lemma dN {lc:ℕ} {gc:Fin g.b→ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  {x:g.Pt} {c c':Fin g.b} {i:Fin lc} {y:g.Pt} {k:Fin g.L} {j:Fin (gc c')}
  (k3:(g.bQ H π).Adj (.leaf x c i) (.guard c' y k j)):c=c':=
 ((g.bB hH π x c i c' y k j).mp k3).1
end ak
end aL
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
open ak (aq aD)
def cS {b lc:ℕ} {gc:Fin b→ℕ}
  (H:SimpleGraph (aq b lc gc)) (r:ℝ):Prop:=
 ∀ I:Finset (aq b lc gc),Indep H I→
  (∀ u∈I,∃ c i,u=Sum.inr ⟨c,i⟩)→
  ((Finset.univ.filter fun ci : Fin b × Fin lc =>
    ∃ u∈I,H.Adj (Sum.inl ci) u).card:ℝ)≤r
namespace ak
variable (g:ak)
noncomputable def aW {lc:ℕ} {gc:Fin g.b→ℕ}
  (H:SimpleGraph (aq g.b lc gc))
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  (I:Finset (g.al lc gc)) (x:g.Pt):Finset (Fin g.b×Fin lc):=
 Finset.univ.filter fun ci=>∃ u∈I,(g.bQ H π).Adj (.leaf x ci.1 ci.2) u
lemma eb {lc : ℕ} {gc : Fin g.b → ℕ}
  {H:SimpleGraph (aq g.b lc gc)} (hH:aD H)
  {r:ℝ} (l6:cS H r)
  (π:Fin g.t→ g.Pt→av g.b lc gc)
  {I:Finset (g.al lc gc)}
  (hI:Indep (g.bQ H π) I)
  (sZ:∀ u∈I,¬ u.b9)
  (x:g.Pt):
  ((g.aW H π I x).card:ℝ)≤ max (lc:ℝ) r:=by
 let lN:Fin g.t×Fin g.b→Prop:=fun pc=>
  g.isBlock pc.1 x∧∃ j:Fin (gc pc.2),
   al.guard pc.2 (g.a9 pc.1 x pc.2) (g.cY pc.1 x) j∈I
 have EI:∀ a₁ a₂:Fin g.t×Fin g.b,
   lN a₁→lN a₂→a₁.2≠a₂.2→a₁.1=a₂.1:=by
  rintro ⟨p₁,c₁⟩ ⟨p₂,c₂⟩ ⟨lO,lv,vF⟩ ⟨lS,lb,uI⟩ hc
  by_contra hp
  exact hI _ vF _ uI
   (g.dL H π hp lO lS hc rfl rfl lv lb)
 by_cases pH:∃ a₁ a₂:Fin g.t×Fin g.b,lN a₁∧lN a₂∧a₁.2≠a₂.2
 ·obtain ⟨p₀,nq⟩:=c3 Prod.fst Prod.snd lN EI pH
  obtain ⟨a₁,_,ny,_,_⟩:=pH
  have Be:g.isBlock p₀ x:=by
   have:a₁.1=p₀:=nq a₁ ny
   exact this ▸ ny.1
  let yt:Finset (aq g.b lc gc):=
   Finset.univ.filter fun w=>
    (∃ c i,w=Sum.inr ⟨c,i⟩)∧g.aw p₀ x (π p₀ x) w∈I
  have qk:Indep H yt:=by
   intro w₁ uJ w₂ vN k3
   have h1:=(Finset.mem_filter.mp uJ).2.2
   have h2:=(Finset.mem_filter.mp vN).2.2
   exact hI _ h1 _ h2 ((g.dq hH π Be w₁ w₂).mpr k3)
  have qe:∀ w∈yt,∃ c i,w=Sum.inr ⟨c,i⟩:=
   fun w hw=>(Finset.mem_filter.mp hw).2.1
  let f:Fin g.b×Fin lc→Fin g.b×Fin lc:=fun ci=>
   (ci.1,((π p₀ x).leaf ci.1).symm ci.2)
  have rL:Function.Injective f:=by
   rintro ⟨c₁,i₁⟩ ⟨c₂,i₂⟩ heq
   simp only [f,Prod.mk.injEq] at heq
   rcases heq with ⟨rfl,hi⟩
   exact Prod.ext rfl (((π p₀ x).leaf c₁).symm.injective hi)
  have ov:(g.aW H π I x).card≤
    (Finset.univ.filter fun ci:Fin g.b×Fin lc=>∃ u∈yt,H.Adj (Sum.inl ci) u).card:=by
   refine Finset.card_le_card_of_injOn f (fun ci oW=>?_) (fun a _ b _ h=>rL h)
   rcases ci with ⟨c,i⟩
   rw [Finset.mem_coe,aW,Finset.mem_filter] at oW
   obtain ⟨u,pV,k3⟩:=oW.2
   cases u with
   | leaf _ _ _=>exact (sZ _ pV trivial).elim
   | guard c' y k j=>
    obtain ⟨rfl,p,wP,l3,EA⟩:=
     (g.bB hH π x c i c' y k j).mp k3
    have hy:g.a9 p x c=y:=congrArg (fun a=>a.2.1) l3
    have hk:g.cY p x=k:=congrArg (fun a=>a.2.2) l3
    subst hy; subst hk
    have F4:lN (p,c):=⟨wP,j,pV⟩
    have AD:p=p₀:=nq (p,c) F4
    subst AD
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     Sum.inr ⟨c,((π p x).guard c).symm j⟩,?_,EA⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨c,_,rfl⟩,?_⟩
    simpa [aw] using pV
  exact (Nat.cast_le.mpr ov).trans ((l6 yt qk qe).trans (le_max_right _ _))
 ·push Not at pH
  by_cases tO:∃ a₀:Fin g.t×Fin g.b,lN a₀
  ·obtain ⟨⟨p₀,m7⟩,Es⟩:=tO
   have k8:g.aW H π I x⊆
     (Finset.univ:Finset (Fin lc)).image (fun i=>(m7,i)):=by
    rintro ⟨c,i⟩ oW
    rw [aW,Finset.mem_filter] at oW
    obtain ⟨u,pV,k3⟩:=oW.2
    cases u with
    | leaf _ _ _=>exact (sZ _ pV trivial).elim
    | guard c' y k j=>
     obtain ⟨rfl,p,wP,l3,_⟩:=
      (g.bB hH π x c i c' y k j).mp k3
     have hy:g.a9 p x c=y:=congrArg (fun a=>a.2.1) l3
     have hk:g.cY p x=k:=congrArg (fun a=>a.2.2) l3
     subst hy; subst hk
     have Bj:c=m7:=pH (p,c) (p₀,m7) ⟨wP,j,pV⟩ Es
     subst Bj
     exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
   have ov:(g.aW H π I x).card≤lc:=by
    calc (g.aW H π I x).card
      ≤ ((Finset.univ : Finset (Fin lc)).image (fun i => (m7, i))).card :=
          Finset.card_le_card k8
     _≤(Finset.univ:Finset (Fin lc)).card:=Finset.card_image_le
     _=lc:=Fintype.card_fin lc
   exact (Nat.cast_le.mpr ov).trans (le_max_left _ _)
  ·push Not at tO
   have He:g.aW H π I x=∅:=by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨c,i⟩ oW
    rw [aW,Finset.mem_filter] at oW
    obtain ⟨u,pV,k3⟩:=oW.2
    cases u with
    | leaf _ _ _=>exact sZ _ pV trivial
    | guard c' y k j=>
     obtain ⟨rfl,p,wP,l3,_⟩:=
      (g.bB hH π x c i c' y k j).mp k3
     have hy:g.a9 p x c=y:=congrArg (fun a=>a.2.1) l3
     have hk:g.cY p x=k:=congrArg (fun a=>a.2.2) l3
     subst hy; subst hk
     exact tO (p,c) ⟨wP,j,pV⟩
   rw [He,Finset.card_empty,Nat.cast_zero]
   exact le_trans (Nat.cast_nonneg lc) (le_max_left _ _)
end ak
lemma en {b n lc:ℕ} {gc:Fin b→ℕ}
  (F:a7 b n) (hV:F.Valid)
  (yV:∀ j,(F.bb j).card=lc)
  (yZ:∀ j,(F.a5 j).card=gc j)
  {r:ℝ} (l6:F.cE r):
  ∃ (H:SimpleGraph (aq b lc gc)),
   aD H∧
   cS H r∧
   (∀ p:ℝ,af p (bR H)=cy F.graph p):=by
 let eL:∀ j:Fin b,Fin lc ≃ {v:Fin n // v∈F.bb j}:=fun j=>
  Fintype.equivOfCardEq (by simp [yV j])
 let eG:∀ j:Fin b,Fin (gc j) ≃ {v:Fin n // v∈F.a5 j}:=fun j=>
  Fintype.equivOfCardEq (by simp [yZ j])
 let e:aq b lc gc ≃ Fin n:=
  { toFun
     | Sum.inl (c,i)=>(eL c i).1
     | Sum.inr ⟨c,i⟩=>(eG c i).1
    invFun:=fun v=>
     if hv:v∈F.b3 then
      Sum.inl (F.color v,(eL (F.color v)).symm ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩)
     else
      Sum.inr ⟨F.color v,(eG (F.color v)).symm ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,rfl⟩⟩⟩
    left_inv:=by
     rintro (⟨c,i⟩ | ⟨c,i⟩)
     ·have hm:=Finset.mem_filter.mp (eL c i).2
      have hv:(eL c i).1∈F.b3:=hm.1
      have hc:F.color (eL c i).1=c:=hm.2
      simp only [hv,↓reduceDIte]
      have Hy:∀ (c':Fin b) (_:c'=c) (hp:(eL c i).1∈F.bb c'),
        (c',(eL c').symm ⟨(eL c i).1,hp⟩)=(c,i):=by
       rintro _ rfl hp; simp
      exact congrArg Sum.inl (Hy _ hc _)
     ·have hm:=Finset.mem_filter.mp (eG c i).2
      have hv:(eG c i).1∉F.b3:=hm.2.1
      have hc:F.color (eG c i).1=c:=hm.2.2
      simp only [hv,↓reduceDIte]
      have F5:∀ (c':Fin b) (_:c'=c) (hp:(eG c i).1∈F.a5 c'),
        (⟨c',(eG c').symm ⟨(eG c i).1,hp⟩⟩:Σ j,Fin (gc j))=⟨c,i⟩:=by
       rintro _ rfl hp; simp
      exact congrArg Sum.inr (F5 _ hc _)
    right_inv:=fun v=>by
     by_cases hv:v∈F.b3<;>simp [hv] }
 let H:SimpleGraph (aq b lc gc):=
  { Adj := fun u v => F.graph.Adj (e u) (e v)
    symm:=⟨fun _ _ h=>h.symm⟩
    loopless:=⟨fun u h=>F.graph.loopless.irrefl (e u) h⟩ }
 refine ⟨H,?_,?_,?_⟩
 ·refine ⟨?_,?_,?_⟩
  ·intro c₁ i₁ c₂ i₂ k3
   exact hV.1 _ (Finset.mem_filter.mp (eL c₁ i₁).2).1
    _ (Finset.mem_filter.mp (eL c₂ i₂).2).1 k3
  ·intro c i₁ i₂ k3
   exact hV.2.1 c _ (eG c i₁).2 _ (eG c i₂).2 k3
  ·intro c₁ i₁ c₂ i₂ k3
   have h1:=Finset.mem_filter.mp (eL c₁ i₁).2
   have h2:=Finset.mem_filter.mp (eG c₂ i₂).2
   exact (h1.2.symm.trans (hV.2.2 _ _ h2.2.1 h1.1 k3.symm).symm).trans h2.2.2
 ·intro I hI sZ
  let I':Finset (Fin n):=I.map e.toEmbedding
  have ts:Indep F.graph I':=by
   intro x hx y hy
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hx
   obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hy
   exact hI u hu v hv
  have tE:∀ x∈I',x∉F.b3:=by
   intro x hx
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hx
   obtain ⟨c,i,rfl⟩:=sZ u hu
   exact (Finset.mem_filter.mp (eG c i).2).2.1
  have lx:(Finset.univ.filter fun ci:Fin b×Fin lc=>
    ∃ u∈I,H.Adj (Sum.inl ci) u).card≤(F.fi I').card:=by
   refine Finset.card_le_card_of_injOn (fun ci=>e (Sum.inl ci)) (fun ci oW=>?_)
    (fun a _ b _ h=>by
      have:=e.injective h
      exact Sum.inl.inj this)
   rw [Finset.mem_coe,Finset.mem_filter] at oW
   obtain ⟨u,pV,k3⟩:=oW.2
   exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp (eL ci.1 ci.2).2).1,e u,Finset.mem_map_of_mem _ pV,k3.symm⟩)
  exact (Nat.cast_le.mpr lx).trans (l6 I' ts tE)
 ·intro p
  rw [bI]
  unfold af
  refine Finset.sum_equiv (Equiv.finsetCongr e) (fun _=>by simp) (fun T _=>?_)
  have pN:(Equiv.finsetCongr e T).card=T.card:=Finset.card_map _
  have pB:Fintype.card (aq b lc gc)=Fintype.card (Fin n):=Fintype.card_congr e
  have hw:ah p T=ah p (Equiv.finsetCongr e T):=by
   rw [aG,aG,pN,pB]
  have nM:bR H T↔bR F.graph (Equiv.finsetCongr e T):=by
   constructor
   ·intro hT S' wv
    let S:Finset (aq b lc gc):=S'.map e.symm.toEmbedding
    have hS:eM H S:=by
     refine (bw H e F.graph (fun _ _=>Iff.rfl) S).mpr ?_
     convert wv using 1
     ext x; simp [S]
    obtain ⟨u,nL,tL⟩:=hT S hS
    obtain ⟨x,q8,Lw⟩:=Finset.mem_map.mp nL
    have mP:e u=x:=by rw [← Lw]; simp
    exact ⟨x,q8,mP ▸ Finset.mem_map_of_mem e.toEmbedding tL⟩
   ·intro hT S hS
    have wv:eM F.graph (S.map e.toEmbedding):=
     (bw H e F.graph (fun _ _=>Iff.rfl) S).mp hS
    obtain ⟨x,q8,sN⟩:=hT _ wv
    obtain ⟨u,nL,rfl⟩:=Finset.mem_map.mp q8
    obtain ⟨v,vT,lC⟩:=Finset.mem_map.mp sN
    exact ⟨u,nL,e.injective lC ▸ vT⟩
  by_cases h:bR H T
  ·rw [if_pos h,if_pos (nM.mp h),hw]
  ·rw [if_neg h,if_neg (mt nM.mpr h)]
end aL
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
open ak (aq aD av)
noncomputable section
structure bW (g:ak) where
 pt:Fin g.t→Fin g.aa→ g.Pt
 isBlock:∀ p j,g.isBlock p (pt p j)
 inj:∀ p lv lb,pt p lv=pt p lb→lv=lb
 surj:∀ p x,g.isBlock p x→∃ j,pt p j=x
lemma ir (g:ak):Nonempty (bW g):=by
 have hex:∀ p:Fin g.t,∃ e:Fin g.aa ≃ {x:g.Pt // g.isBlock p x},True:=by
  intro p
  refine ⟨Fintype.equivOfCardEq ?_,trivial⟩
  rw [Fintype.card_fin,← g.cB p,Fintype.card_subtype]
  rfl
 choose e _ using hex
 refine ⟨⟨fun p j=>(e p j).1,fun p j=>(e p j).2,?_,?_⟩⟩
 ·intro p lv lb h
  exact (e p).injective (Subtype.ext h)
 ·intro p x hx
  exact ⟨(e p).symm ⟨x,hx⟩,congrArg Subtype.val ((e p).apply_symm_apply ⟨x,hx⟩)⟩
inductive cM (t a w:ℕ) where
 | priv (p:Fin t) (j:Fin a) (copy:Fin w)
 | sel (p:Fin t) (idx:Fin a) (copy:Fin w)
 deriving DecidableEq
def gD (t a w:ℕ):
  cM t a w ≃ (Fin t×Fin a×Fin w) ⊕ (Fin t×Fin a×Fin w) where
 toFun
  | .priv p j k=>Sum.inl (p,j,k)
  | .sel p i k=>Sum.inr (p,i,k)
 invFun
  | Sum.inl (p,j,k)=>.priv p j k
  | Sum.inr (p,i,k)=>.sel p i k
 left_inv nm:=by cases nm<;>rfl
 right_inv x:=by rcases x with ⟨p,j,k⟩ | ⟨p,i,k⟩<;>rfl
instance ka (t a w:ℕ):Fintype (cM t a w):=
 Fintype.ofEquiv _ (gD t a w).symm
lemma jh (t a w:ℕ):
  Fintype.card (cM t a w)=2*t*a*w:=by
 rw [Fintype.card_congr (gD t a w)]
 simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
 ring
abbrev ai (g:ak) (m gsz w:ℕ):=
 g.al m (fun _=>gsz) ⊕ (cM g.t g.aa w×Fin g.b)
def ai.b9 {g:ak} {m gsz w:ℕ}:ai g m gsz w→Prop
 | Sum.inl (.leaf _ _ _)=>True
 | _=>False
def ai.color {g:ak} {m gsz w:ℕ}:ai g m gsz w→Fin g.b
 | Sum.inl (.leaf _ c _)=>c
 | Sum.inl (.guard c _ _ _)=>c
 | Sum.inr (_,c)=>c
def fW {t a w:ℕ} (k7:SimpleGraph (Fin a)):
  cM t a w→cM t a w→Prop
 | .priv p₁ lv k₁,.priv p₂ lb k₂=>
   p₁≠p₂∨(lv=lb∧k₁≠k₂)∨k7.Adj lv lb
 | .sel p₁ i₁ k₁,.sel p₂ i₂ k₂=>
   (p₁,i₁,k₁)≠(p₂,i₂,k₂)
 | .sel p₁ _ _,.priv p₂ _ _=>p₁≠p₂
 | .priv p₁ _ _,.sel p₂ _ _=>p₁≠p₂
lemma iy {t a w:ℕ} {k7:SimpleGraph (Fin a)}
  {mA my:cM t a w} (h:fW k7 mA my):fW k7 my mA:=by
 cases mA<;>cases my
 ·rcases h with hp | ⟨hj,hk⟩ | ha
  ·exact Or.inl hp.symm
  ·exact Or.inr (Or.inl ⟨hj.symm,hk.symm⟩)
  ·exact Or.inr (Or.inr ha.symm)
 ·exact h.symm
 ·exact h.symm
 ·exact h.symm
def dS {g:ak} {m gsz w:ℕ}
  (idx:bW g) (k7:SimpleGraph (Fin g.aa))
  (v:g.al m (fun _=>gsz)):cM g.t g.aa w→Prop
 | .priv p j _=>∃ j':Fin g.aa,k7.Adj j j'∧g.inBlock p (idx.pt p j') v
 | .sel p _ _=>¬ g.bS p v
def fp {g:ak} {m gsz w:ℕ}
  (idx:bW g) (k7:SimpleGraph (Fin g.aa))
  (v:g.al m (fun _=>gsz)) (nc:cM g.t g.aa w×Fin g.b):Prop:=
 match v with
 | .leaf _ c _=>c=nc.2∧dS idx k7 v nc.1
 | .guard c _ _ _=>c≠nc.2∧dS idx k7 v nc.1
def bn {g:ak} {m gsz w:ℕ}
  (F:SimpleGraph (aq g.b m (fun _=>gsz)))
  (π:Fin g.t→ g.Pt→av g.b m (fun _=>gsz))
  (idx:bW g) (k7:SimpleGraph (Fin g.aa)):
  SimpleGraph (ai g m gsz w) where
 Adj u v:=match u,v with
  | Sum.inl a,Sum.inl b=>(g.bQ F π).Adj a b
  | Sum.inl a,Sum.inr b=>fp idx k7 a b
  | Sum.inr a,Sum.inl b=>fp idx k7 b a
  | Sum.inr (mA,c₁),Sum.inr (my,c₂)=>c₁≠c₂∧fW k7 mA my
 symm:=⟨by
  rintro (a | ⟨mA,c₁⟩) (b | ⟨my,c₂⟩) h
  ·exact h.symm
  ·exact h
  ·exact h
  ·exact ⟨h.1.symm,iy h.2⟩⟩
 loopless:=⟨by
  rintro (a | ⟨n,c⟩) h
  ·exact (g.bQ F π).loopless.irrefl a h
  ·exact h.1 rfl⟩
lemma fm {g : ak} {m gsz w : ℕ}
  {F:SimpleGraph (aq g.b m (fun _=>gsz))} (hF:aD F)
  (π:Fin g.t→ g.Pt→av g.b m (fun _=>gsz))
  (idx:bW g) (k7:SimpleGraph (Fin g.aa))
  {Cu:ℝ}
  (l6:∀ I:Finset (ai g m gsz w),Indep (bn F π idx k7) I→
    (∀ u∈I,¬ u.b9)→
    ((Finset.univ.filter fun u:ai g m gsz w=>
       u.b9∧∃ v∈I,(bn F π idx k7).Adj v u).card:ℝ)≤Cu):
  let N:ℕ:=Fintype.card (ai g m gsz w)
  ∃ LG:a7 g.b N,
   LG.Valid∧
   LG.b3.card=g.b*(m*g.M)∧
   (∀ j,(LG.bb j).card=m*g.M∧
     (LG.a5 j).card=g.L*g.M*gsz+2*g.t*g.aa*w)∧
   LG.cE Cu∧
   (∀ p:ℝ,cy LG.graph p=af p (bR (bn (w:=w) F π idx k7))):=by
 intro N
 let e:ai g m gsz w ≃ Fin N:=Fintype.equivFin (ai g m gsz w)
 let G:SimpleGraph (ai g m gsz w):=bn (w:=w) F π idx k7
 let LG:a7 g.b N:=
  { graph :=
     { Adj := fun u v => G.Adj (e.symm u) (e.symm v)
       symm:=⟨fun _ _ h=>h.symm⟩
       loopless:=⟨fun u h=>G.loopless.irrefl (e.symm u) h⟩ }
    b3:=Finset.univ.filter fun u=>(e.symm u).b9
    color:=fun u=>(e.symm u).color }
 have ll:∀ u:Fin N,u∈LG.b3↔(e.symm u).b9:=fun u=>by
  simp [LG]
 have tR:LG.Valid:=by
  refine ⟨?_,?_,?_⟩
  ·intro u hu v hv k3
   have tK:=(ll u).mp hu
   have r0:=(ll v).mp hv
   cases m8:e.symm u with
   | inr _=>rw [m8] at tK; exact tK
   | inl a=>
    cases a with
    | guard _ _ _ _=>rw [m8] at tK; exact tK
    | leaf x₁ c₁ i₁=>
     cases mB:e.symm v with
     | inr _=>rw [mB] at r0; exact r0
     | inl b=>
      cases b with
      | guard _ _ _ _=>rw [mB] at r0; exact r0
      | leaf lf c₂ i₂=>
       exact g.dC hF π x₁ lf c₁ c₂ i₁ i₂
        (by simpa [LG,G,bn,m8,mB] using k3)
  ·intro j u hu v hv k3
   rcases Finset.mem_filter.mp hu with ⟨_,qU,Cy⟩
   rcases Finset.mem_filter.mp hv with ⟨_,A4,x4⟩
   rw [ll] at qU A4
   cases m8:e.symm u with
   | inl a=>
    cases a with
    | leaf _ _ _=>exact qU (by simp [m8,ai.b9])
    | guard c₁ lI k₁ i₁=>
     have p5:c₁=j:=by simpa [LG,m8,ai.color] using Cy
     cases mB:e.symm v with
     | inl b=>
      cases b with
      | leaf _ _ _=>exact A4 (by simp [mB,ai.b9])
      | guard c₂ lY k₂ i₂=>
       have oo:c₂=j:=by simpa [LG,mB,ai.color] using x4
       have wD:(g.bQ F π).Adj (.guard c₁ lI k₁ i₁) (.guard c₂ lY k₂ i₂):=by
        simpa [LG,G,bn,m8,mB] using k3
       rw [p5,oo] at wD
       exact g.cV hF π j lI lY k₁ k₂ i₁ i₂ wD
     | inr nb=>
      have oo:nb.2=j:=by simpa [LG,mB,ai.color] using x4
      dsimp only [LG,G] at k3; rw [m8,mB] at k3; exact k3.1 (p5.trans oo.symm)
   | inr na=>
    have p5:na.2=j:=by simpa [LG,m8,ai.color] using Cy
    cases mB:e.symm v with
    | inl b=>
     cases b with
     | leaf _ _ _=>exact A4 (by simp [mB,ai.b9])
     | guard c₂ lY k₂ i₂=>
      have oo:c₂=j:=by simpa [LG,mB,ai.color] using x4
      dsimp only [LG,G] at k3; rw [m8,mB] at k3; exact k3.1 (oo.trans p5.symm)
    | inr nb=>
     have oo:nb.2=j:=by simpa [LG,mB,ai.color] using x4
     dsimp only [LG,G] at k3; rw [m8,mB] at k3; exact k3.1 (p5.trans oo.symm)
  ·intro u v qU r0 k3
   rw [ll] at qU r0
   cases mB:e.symm v with
   | inr _=>rw [mB] at r0; exact r0.elim
   | inl b=>
    cases b with
    | guard _ _ _ _=>rw [mB] at r0; exact r0.elim
    | leaf lf c₂ i₂=>
     cases m8:e.symm u with
     | inl a=>
      cases a with
      | leaf _ _ _=>exact (qU (by simp [m8,ai.b9])).elim
      | guard c₁ lI k₁ i₁=>
       have wD:(g.bQ F π).Adj (.leaf lf c₂ i₂) (.guard c₁ lI k₁ i₁):=
        (by simpa [LG,G,bn,m8,mB] using k3:
          (g.bQ F π).Adj _ _).symm
       simpa [LG,m8,mB,ai.color] using
        (g.dN hF π wD).symm
     | inr na=>
      dsimp only [LG,G] at k3; rw [m8,mB] at k3; simpa [LG,m8,mB,ai.color] using k3.1.symm
 have yV:∀ j:Fin g.b,(LG.bb j).card=m*g.M:=by
  intro j
  rw [show m*g.M=(Finset.univ:Finset (g.Pt×Fin m)).card by
   simp [Fintype.card_prod,g.ds,mul_comm]]
  refine (Finset.card_bij (fun xi _=>e (Sum.inl (.leaf xi.1 j xi.2))) ?_ ?_ ?_).symm
  ·intro xi _
   exact Finset.mem_filter.mpr ⟨(ll _).mpr (by simp [ai.b9]),
    by simp [LG,ai.color]⟩
  ·intro JY _ KJ _ h
   have h':=e.injective h
   injection h' with Bl
   injection Bl with hx _ hi
   exact Prod.ext hx hi
  ·intro u hu
   have hc:(e.symm u).color=j:=(Finset.mem_filter.mp hu).2
   have hl:(e.symm u).b9:=(ll u).mp (Finset.mem_filter.mp hu).1
   cases h:e.symm u with
   | inl a=>
    cases a with
    | leaf x c i=>
     have EU:c=j:=by simpa [h,ai.color] using hc
     refine ⟨(x,i),Finset.mem_univ _,?_⟩
     rw [← EU,← h]; exact e.apply_symm_apply u
    | guard _ _ _ _=>rw [h] at hl; exact hl.elim
   | inr _=>rw [h] at hl; exact hl.elim
 have pr:LG.b3.card=g.b*(m*g.M):=by
  have l4:LG.b3=Finset.univ.biUnion LG.bb:=by
   ext u
   simp [a7.bb]
  have lg:Set.PairwiseDisjoint (Finset.univ:Finset (Fin g.b)) LG.bb:=by
   intro lv _ lb _ la
   change Disjoint _ _
   rw [Finset.disjoint_left]
   intro u h₁ h₂
   exact la ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [l4,Finset.card_biUnion lg,Finset.sum_congr rfl fun j _=>yV j,
   Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 have yZ:∀ j:Fin g.b,
   (LG.a5 j).card=g.L*g.M*gsz+2*g.t*g.aa*w:=by
  intro j
  rw [show g.L*g.M*gsz+2*g.t*g.aa*w=
    (Finset.univ:Finset ((g.Pt×Fin g.L×Fin gsz) ⊕ cM g.t g.aa w)).card by
   simp only [Finset.card_univ,Fintype.card_sum,Fintype.card_prod,g.ds,
    Fintype.card_fin,jh]
   ring]
  let f:(g.Pt×Fin g.L×Fin gsz) ⊕ cM g.t g.aa w→Fin N:=
   fun x=>match x with
    | Sum.inl (y,k,i)=>e (Sum.inl (.guard j y k i))
    | Sum.inr nm=>e (Sum.inr (nm,j))
  refine (Finset.card_bij (fun x _=>f x) ?_ ?_ ?_).symm
  ·rintro (⟨y,k,i⟩ | nm) _
   ·refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,by simp [f,LG,ai.color]⟩
    intro hl; exact (by simpa [f,ai.b9] using (ll _).mp hl:False)
   ·refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,by simp [f,LG,ai.color]⟩
    intro hl; exact (by simpa [f,ai.b9] using (ll _).mp hl:False)
  ·rintro (⟨lI,k₁,i₁⟩ | KI) _ (⟨lY,k₂,i₂⟩ | Jp) _ h
   ·have h':=e.injective h; injection h' with Bl; injection Bl with _ hy hk hi
    subst hy; subst hk; subst hi; rfl
   ·exact nomatch e.injective h
   ·exact nomatch e.injective h
   ·have h':=e.injective h; injection h' with Bl; injection Bl with wy _; subst wy; rfl
  ·intro u hu
   rcases Finset.mem_filter.mp hu with ⟨_,qU,Cy⟩
   cases h:e.symm u with
   | inl a=>
    cases a with
    | guard c y k i=>
     have EU:c=j:=by simpa [LG,h,ai.color] using Cy
     refine ⟨Sum.inl (y,k,i),Finset.mem_univ _,?_⟩
     dsimp only [f]; rw [← EU,← h]; exact e.apply_symm_apply u
    | leaf _ _ _=>exact (qU ((ll u).mpr (by simp [h,ai.b9]))).elim
   | inr nc=>
    rcases nc with ⟨nm,c⟩
    have EU:c=j:=by simpa [LG,h,ai.color] using Cy
    refine ⟨Sum.inr nm,Finset.mem_univ _,?_⟩
    dsimp only [f]; rw [← EU,← h]; exact e.apply_symm_apply u
 refine ⟨LG,tR,pr,fun j=>⟨yV j,yZ j⟩,?_,?_⟩
 ·intro I hI sZ
  let I':Finset (ai g m gsz w):=I.map e.symm.toEmbedding
  have x6:Indep G I':=by
   intro x hx y hy
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hx
   obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hy
   exact hI u hu v hv
  have Bz:∀ x∈I',¬ x.b9:=by
   intro x hx
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hx
   exact fun hl=>sZ u hu ((ll u).mpr hl)
  have hle:(LG.fi I).card≤
    (Finset.univ.filter fun u:ai g m gsz w=>
      u.b9∧∃ v∈I',G.Adj v u).card:=by
   refine Finset.card_le_card_of_injOn (fun u=>e.symm u) (fun u hu=>?_)
    (fun a _ b _ h=>e.symm.injective h)
   rw [Finset.mem_coe,a7.fi,Finset.mem_filter] at hu
   obtain ⟨tK,v,xY,k3⟩:=hu
   exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(ll u).mp tK,e.symm v,Finset.mem_map_of_mem _ xY,k3⟩)
  exact (Nat.cast_le.mpr hle).trans (l6 I' x6 Bz)
 ·intro p
  rw [bI]
  unfold af
  refine Finset.sum_equiv (Equiv.finsetCongr e.symm) (fun _=>by simp) (fun T _=>?_)
  have pN:(Equiv.finsetCongr e.symm T).card=T.card:=Finset.card_map _
  have pB:Fintype.card (Fin N)=Fintype.card (ai g m gsz w):=
   Fintype.card_congr e.symm
  have hw:ah p T=ah p (Equiv.finsetCongr e.symm T):=by
   rw [aG,aG,pN,pB]
  have nM:bR LG.graph T↔bR G (Equiv.finsetCongr e.symm T):=by
   constructor
   ·intro hT S' wv
    let S:Finset (Fin N):=S'.map e.toEmbedding
    have hS:eM LG.graph S:=by
     refine (bw LG.graph e.symm G (fun _ _=>Iff.rfl) S).mpr ?_
     convert wv using 1
     ext x; simp [S]
    obtain ⟨u,nL,tL⟩:=hT S hS
    obtain ⟨x,q8,rfl⟩:=Finset.mem_map.mp nL
    refine ⟨x,q8,?_⟩
    simpa using Finset.mem_map_of_mem e.symm.toEmbedding tL
   ·intro hT S hS
    have wv:eM G (S.map e.symm.toEmbedding):=
     (bw LG.graph e.symm G (fun _ _=>Iff.rfl) S).mp hS
    obtain ⟨x,q8,sN⟩:=hT _ wv
    obtain ⟨u,nL,rfl⟩:=Finset.mem_map.mp q8
    exact ⟨u,nL,by
     obtain ⟨v,vT,lC⟩:=Finset.mem_map.mp sN
     exact e.symm.injective lC ▸ vT⟩
  by_cases h:bR LG.graph T
  ·rw [if_pos h,if_pos (nM.mp h),hw]
  ·rw [if_neg h,if_neg (mt nM.mpr h)]
end
end aL
end
section
namespace aL
open scoped BigOperators
open ak (aq aD av)
noncomputable section
lemma ff {n:ℕ} (hn:2≤n) (c:Fin n):∃ c':Fin n,c'≠c:=by
 by_cases h0:c.val=0
 ·refine ⟨⟨1,by omega⟩,fun h=>?_⟩
  have:=congrArg Fin.val h; dsimp at this; omega
 ·refine ⟨⟨0,by omega⟩,fun h=>?_⟩
  have:=congrArg Fin.val h; dsimp at this; omega
lemma dU (g:ak) (p:Fin g.t):
  ((Finset.univ \ g.blocks p).card:ℝ)≤4*(g.M:ℝ)/(g.b:ℝ):=by
 have k8:g.blocks p⊆Finset.univ:=Finset.subset_univ _
 rw [Finset.card_sdiff_of_subset k8,Finset.card_univ,g.ds]
 have hle:(g.blocks p).card≤g.M:=by simpa [g.ds] using Finset.card_le_univ (g.blocks p)
 rw [Nat.cast_sub hle]
 have rJ:=g.eo p
 linarith [show (1-4/(g.b:ℝ))*(g.M:ℝ)=(g.M:ℝ)-4*(g.M:ℝ)/(g.b:ℝ) by ring]
lemma f6 {g:ak} {m gsz w:ℕ}
  {F:SimpleGraph (aq g.b m (fun _=>gsz))} (hF:aD F)
  (r3:cS F (2*(m:ℝ)))
  (π:Fin g.t→ g.Pt→av g.b m (fun _=>gsz))
  (idx:bW g) (k7:SimpleGraph (Fin g.aa))
  (P:Finset (Fin g.aa))
  (o7:(1-2/(g.b:ℝ))*(g.aa:ℝ)≤(P.card:ℝ))
  (mL:∀ v∈P,∀ x y,x≠y→k7.Adj v x→k7.Adj v y→k7.Adj x y)
  (qE:∀ J:Finset (Fin g.aa),Indep k7 J→
    ((P.filter fun v => ∃ u ∈ J, k7.Adj u v).card : ℝ) ≤
      2*(g.aa:ℝ)/(g.b:ℝ))
  (I:Finset (ai g m gsz w)) (hI:Indep (bn F π idx k7) I)
  (ux:∀ u∈I,¬ u.b9):
  ((Finset.univ.filter fun u : ai g m gsz w =>
     u.b9∧∃ v∈I,(bn F π idx k7).Adj v u).card:ℝ)≤
    16*(m:ℝ)*(g.M:ℝ):=by
 have GR:4≤g.b:=g.hb
 have k6:(0:ℝ)<(g.b:ℝ):=by exact_mod_cast (by omega:0<g.b)
 have y0:0≤(m:ℝ):=Nat.cast_nonneg m
 let G:SimpleGraph (ai g m gsz w):=bn (w:=w) F π idx k7
 let ry:Finset (g.al m (fun _=>gsz)):=
  Finset.univ.filter fun v=>Sum.inl v∈I
 have xH:Indep (g.bQ F π) ry:=fun u hu v hv lC=>
  hI _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2 lC
 have zK:∀ v∈ry,¬ v.b9:=fun v hv hl=>by
  cases v with
  | leaf _ _ _=>exact ux _ (Finset.mem_filter.mp hv).2 trivial
  | guard _ _ _ _=>exact hl
 let qj:Finset ((Fin g.t×Fin g.aa×Fin w)×Fin g.b):=
  Finset.univ.filter fun z=>Sum.inr (.sel z.1.1 z.1.2.1 z.1.2.2,z.2)∈I
 let mD:Finset ((Fin g.t×Fin g.aa×Fin w)×Fin g.b):=
  Finset.univ.filter fun z=>Sum.inr (.priv z.1.1 z.1.2.1 z.1.2.2,z.2)∈I
 have Ek:∃ og:Finset g.Pt,
   (og.card:ℝ)≤4*(g.M:ℝ)/(g.b:ℝ)∧
   ∀ x:g.Pt,x∉og→∃ c:Fin g.b,
    ∀ z∈qj,¬ g.isBlock z.1.1 x→z.2=c:=by
  by_cases za:∃ l0 l5,l0∈qj∧l5∈qj∧l0.2≠l5.2
  ·obtain ⟨sm,A5⟩:=c3 Prod.fst Prod.snd (fun z=>z∈qj)
    (fun a b ha hb hc=>by
      by_contra la
      exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2 ⟨hc,la⟩)
    za
   refine ⟨Finset.univ \ g.blocks sm.1,dU g sm.1,fun x hx=>?_⟩
   have wc:g.isBlock sm.1 x:=by
    by_contra wF
    exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm=>wF (Finset.mem_filter.mp hm).2⟩)
   refine ⟨⟨0,by omega⟩,fun z hz wF=>?_⟩
   have hp:z.1.1=sm.1:=congrArg Prod.fst (A5 z hz)
   exact (wF (hp.symm ▸ wc)).elim
  ·refine ⟨∅,by simp; positivity,fun x _=>?_⟩
   by_cases hex:qj.Nonempty
   ·obtain ⟨mS,m5⟩:=hex
    refine ⟨mS.2,fun z hz _=>?_⟩
    by_contra hc
    exact za ⟨z,mS,hz,m5,hc⟩
   ·exact ⟨⟨0,by omega⟩,fun z hz _=>(hex ⟨z,hz⟩).elim⟩
 obtain ⟨og,xp,o5⟩:=Ek
 have vf:∃ m1:Finset g.Pt,
   (m1.card:ℝ)≤8*(g.M:ℝ)/(g.b:ℝ)∧
   ∀ x:g.Pt,x∉m1→∃ c:Fin g.b,
    ∀ z∈mD,(∃ j':Fin g.aa,k7.Adj z.1.2.1 j'∧idx.pt z.1.1 j'=x)→
     z.2=c:=by
  by_cases Bo:∃ l0 l5,l0∈mD∧l5∈mD∧l0.2≠l5.2
  ·obtain ⟨rb,C6⟩:=c3 (fun z=>z.1.1) Prod.snd (fun z=>z∈mD)
    (fun a b ha hb hc=>by
      by_contra I2
      exact hI _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
       ⟨hc,Or.inl I2⟩)
    Bo
   let yf:Finset (Fin g.aa×Fin w):=
    Finset.univ.filter fun jk=>
     ∃ c₁ c₂:Fin g.b,((rb,jk.1,jk.2),c₁)∈mD∧
      ((rb,jk.1,jk.2),c₂)∈mD∧c₁≠c₂
   let J:Finset (Fin g.aa):=yf.image Prod.fst
   have zi:Indep k7 J:=by
    intro lv vF lb uI k3
    obtain ⟨⟨Jz,k₁⟩,Du,rfl⟩:=Finset.mem_image.mp vF
    obtain ⟨⟨JG,k₂⟩,BX,rfl⟩:=Finset.mem_image.mp uI
    obtain ⟨c₁,c₂,h1,h2,nU⟩:=(Finset.mem_filter.mp Du).2
    obtain ⟨Ij,_,h3,_,_⟩:=(Finset.mem_filter.mp BX).2
    by_cases he:Ij=c₁
    ·exact hI _ (Finset.mem_filter.mp h2).2 _ (Finset.mem_filter.mp h3).2
      ⟨fun h=>nU (he ▸ h.symm),Or.inr (Or.inr k3)⟩
    ·exact hI _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h3).2
      ⟨fun h=>he h.symm,Or.inr (Or.inr k3)⟩
   let rm:Finset g.Pt:=Finset.univ \ g.blocks rb
   let oY:Finset g.Pt:=(Finset.univ \ P).image (idx.pt rb)
   let qh:Finset g.Pt:=(P.filter fun v=>∃ u∈J,k7.Adj u v).image (idx.pt rb)
   have dI:(g.aa:ℝ)≤(g.M:ℝ):=by
    rw [← g.cB rb,← g.ds]
    exact_mod_cast Finset.card_le_univ (g.blocks rb)
   have JN:(rm.card:ℝ)≤4*(g.M:ℝ)/(g.b:ℝ):=dU g rb
   have KK:(oY.card:ℝ)≤2*(g.M:ℝ)/(g.b:ℝ):=by
    have h1:oY.card≤(Finset.univ \ P).card:=Finset.card_image_le
    have h2:(Finset.univ \ P).card=g.aa-P.card:=by
     rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have Nq:P.card≤g.aa:=by simpa using Finset.card_le_univ P
    have h3:(oY.card:ℝ)≤(g.aa:ℝ)-(P.card:ℝ):=by
     have:=Nat.cast_le (α:=ℝ).mpr (h1.trans_eq h2)
     rwa [Nat.cast_sub Nq] at this
    have h4:2*(g.aa:ℝ)/(g.b:ℝ)≤2*(g.M:ℝ)/(g.b:ℝ):=
     div_le_div_of_nonneg_right (by linarith) k6.le
    linarith [show (1-2/(g.b:ℝ))*(g.aa:ℝ)=(g.aa:ℝ)-2*(g.aa:ℝ)/(g.b:ℝ) by ring]
   have JI:(qh.card:ℝ)≤2*(g.M:ℝ)/(g.b:ℝ):=by
    have h1:(qh.card:ℝ)≤((P.filter fun v=>∃ u∈J,k7.Adj u v).card:ℝ):=
     Nat.cast_le.mpr Finset.card_image_le
    have h2:=qE J zi
    have h3:2*(g.aa:ℝ)/(g.b:ℝ)≤2*(g.M:ℝ)/(g.b:ℝ):=
     div_le_div_of_nonneg_right (by linarith) k6.le
    linarith
   refine ⟨rm∪(oY∪qh),?_,fun x hx=>?_⟩
   ·have hu:((rm∪(oY∪qh)).card:ℝ)≤(rm.card:ℝ)+(oY.card:ℝ)+(qh.card:ℝ):=by
     have:(rm∪(oY∪qh)).card≤rm.card+(oY.card+qh.card):=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
     have:=Nat.cast_le (α:=ℝ).mpr this
     push_cast at this; linarith
    linarith [show 4*(g.M:ℝ)/(g.b:ℝ)+2*(g.M:ℝ)/(g.b:ℝ)+2*(g.M:ℝ)/(g.b:ℝ)=8*(g.M:ℝ)/(g.b:ℝ) by ring]
   ·have DV:x∉rm:=fun h=>hx (Finset.mem_union_left _ h)
    have IZ:x∉oY:=fun h=>hx (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have LO:x∉qh:=fun h=>hx (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    have wc:g.isBlock rb x:=by
     by_contra wF
     exact DV (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm=>wF (Finset.mem_filter.mp hm).2⟩)
    obtain ⟨v,rfl⟩:=idx.surj rb x wc
    have BC:v∈P:=by
     by_contra Lq
     exact IZ (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Lq⟩,rfl⟩)
    have Lk:∀ u∈J,¬ k7.Adj u v:=fun u Ll lC=>
     LO (Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨BC,u,Ll,lC⟩,rfl⟩)
    let xt:=mD.filter fun z=>
     ∃ j':Fin g.aa,k7.Adj z.1.2.1 j'∧idx.pt z.1.1 j'=idx.pt rb v
    by_cases Ft:xt.Nonempty
    ·obtain ⟨mS,m5⟩:=Ft
     rcases Finset.mem_filter.mp m5 with ⟨pC,y1,rd,zk⟩
     have nq:mS.1.1=rb:=C6 mS pC
     have Ce:y1=v:=idx.inj rb y1 v (by simpa [nq] using zk)
     rw [Ce] at rd
     refine ⟨mS.2,fun z hz ⟨j',qN,heq⟩=>?_⟩
     have Gn:z.1.1=rb:=C6 z hz
     have GO:j'=v:=idx.inj rb j' v (by simpa [Gn] using heq)
     rw [GO] at qN
     by_contra hc
     rcases z with ⟨⟨pz,jz,kz⟩,cz⟩
     rcases mS with ⟨⟨p₀,mz,k₀⟩,m7⟩
     dsimp at Gn nq qN rd hc
     subst Gn; subst nq
     by_cases wB:jz=mz
     ·subst wB
      by_cases Jn:kz=k₀
      ·subst Jn
       have HA:jz∈J:=Finset.mem_image.mpr
        ⟨(jz,kz),Finset.mem_filter.mpr ⟨Finset.mem_univ _,cz,m7,hz,pC,hc⟩,rfl⟩
       exact Lk jz HA qN
      ·exact hI _ (Finset.mem_filter.mp hz).2 _ (Finset.mem_filter.mp pC).2
        ⟨hc,Or.inr (Or.inl ⟨rfl,Jn⟩)⟩
     ·exact hI _ (Finset.mem_filter.mp hz).2 _ (Finset.mem_filter.mp pC).2
       ⟨hc,Or.inr (Or.inr (mL v BC jz mz wB qN.symm rd.symm))⟩
    ·refine ⟨⟨0,by omega⟩,fun z hz hex=>?_⟩
     exact (Ft ⟨z,Finset.mem_filter.mpr ⟨hz,hex⟩⟩).elim
  ·refine ⟨∅,by simp; positivity,fun x _=>?_⟩
   by_cases hex:mD.Nonempty
   ·obtain ⟨mS,m5⟩:=hex
    refine ⟨mS.2,fun z hz _=>?_⟩
    by_contra hc
    exact Bo ⟨z,mS,hz,m5,hc⟩
   ·exact ⟨⟨0,by omega⟩,fun z hz _=>(hex ⟨z,hz⟩).elim⟩
 obtain ⟨m1,wC,oy⟩:=vf
 let mQ:Finset g.Pt:=og∪m1
 have mN:(mQ.card:ℝ)≤12*(g.M:ℝ)/(g.b:ℝ):=by
  have h:=Nat.cast_le (α:=ℝ).mpr (Finset.card_union_le og m1)
  push_cast at h
  linarith [show 4*(g.M:ℝ)/(g.b:ℝ)+8*(g.M:ℝ)/(g.b:ℝ)=12*(g.M:ℝ)/(g.b:ℝ) by ring]
 let mj (x:g.Pt):Finset (Fin g.b×Fin m):=
  Finset.univ.filter fun ci=>∃ v∈I,G.Adj v (Sum.inl (.leaf x ci.1 ci.2))
 have xI:(Finset.univ.filter fun u:ai g m gsz w=>
   u.b9∧∃ v∈I,G.Adj v u).card=∑ x:g.Pt,(mj x).card:=by
  rw [← Finset.card_sigma]
  refine Finset.card_bij
   (fun u hu=>
     match h:u with
     | Sum.inl (.leaf x c i)=>⟨x,(c,i)⟩
     | Sum.inl (.guard _ _ _ _)=>
       False.elim (by have:=(Finset.mem_filter.mp hu).2.1; exact this)
     | Sum.inr _=>
       False.elim (by have:=(Finset.mem_filter.mp hu).2.1; exact this))
   ?_ ?_ ?_
  ·intro u hu
   rcases Finset.mem_filter.mp hu with ⟨_,tK,v,xY,k3⟩
   cases u with
   | inl a=>
    cases a with
    | leaf x c i=>
     exact Finset.mem_sigma.mpr ⟨Finset.mem_univ x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,xY,k3⟩⟩
    | guard _ _ _ _=>exact tK.elim
   | inr _=>exact tK.elim
  ·intro u₁ qz u₂ tY heq
   have yO:=(Finset.mem_filter.mp qz).2.1
   have yC:=(Finset.mem_filter.mp tY).2.1
   cases u₁ with
   | inl a=>
    cases a with
    | leaf x₁ c₁ i₁=>
     cases u₂ with
     | inl b=>
      cases b with
      | leaf lf c₂ i₂=>
       dsimp at heq
       have hx:x₁=lf:=congrArg Sigma.fst heq
       subst hx
       have oW:(c₁,i₁)=(c₂,i₂):=eq_of_heq (Sigma.mk.inj_iff.mp heq).2
       rw [Prod.mk.injEq] at oW
       rcases oW with ⟨rfl,rfl⟩
       rfl
      | guard _ _ _ _=>exact yC.elim
     | inr _=>exact yC.elim
    | guard _ _ _ _=>exact yO.elim
   | inr _=>exact yO.elim
  ·rintro ⟨x,⟨c,i⟩⟩ h
   have h':=(Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
   exact ⟨Sum.inl (.leaf x c i),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,trivial,h'⟩,rfl⟩
 have qw:∀ x:g.Pt,x∉mQ→((mj x).card:ℝ)≤4*(m:ℝ):=by
  intro x hx
  obtain ⟨cs,K9⟩:=o5 x (fun h=>hx (Finset.mem_union_left _ h))
  obtain ⟨cp,Mh⟩:=oy x (fun h=>hx (Finset.mem_union_right _ h))
  let Dg:=g.aW F π ry x
  let Ds:Finset (Fin g.b×Fin m):=Finset.univ.image fun i=>(cs,i)
  let Dp:Finset (Fin g.b×Fin m):=Finset.univ.image fun i=>(cp,i)
  have k8:mj x⊆Dg∪(Ds∪Dp):=by
   rintro ⟨c,i⟩ oW
   obtain ⟨v,xY,k3⟩:=(Finset.mem_filter.mp oW).2
   rcases v with gv | ⟨nm,cn⟩
   ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr
     ⟨Finset.mem_univ _,gv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xY⟩,k3.symm⟩)
   ·rcases k3 with ⟨Gv,qM⟩
    subst Gv
    cases nm with
    | sel p si sk=>
     have wF:¬ g.isBlock p x:=fun hb=>qM hb
     have Gc:c=cs:=K9 ((p,si,sk),c)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xY⟩) wF
     subst Gc
     exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    | priv p pj pk=>
     obtain ⟨j',qN,yU⟩:=qM
     have Gc:c=cp:=Mh ((p,pj,pk),c)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xY⟩) ⟨j',qN,yU.2.symm⟩
     subst Gc
     exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have Oj:(Dg.card:ℝ)≤2*(m:ℝ):=by
   have h:=g.eb hF r3 π xH zK x
   exact h.trans (max_le (by linarith) le_rfl)
  have M4:Ds.card≤ m:=(Finset.card_image_le).trans_eq (by simp)
  have Nr:Dp.card≤ m:=(Finset.card_image_le).trans_eq (by simp)
  have hc:(mj x).card≤Dg.card+(Ds.card+Dp.card):=
   (Finset.card_le_card k8).trans
     ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have Ky:((mj x).card:ℝ)≤(Dg.card:ℝ)+(Ds.card:ℝ)+(Dp.card:ℝ):=by
   have:=Nat.cast_le (α:=ℝ).mpr hc; push_cast at this; linarith
  have NU:(Ds.card:ℝ)≤(m:ℝ):=Nat.cast_le.mpr M4
  have MU:(Dp.card:ℝ)≤(m:ℝ):=Nat.cast_le.mpr Nr
  linarith
 have qS:∀ x:g.Pt,((mj x).card:ℝ)≤(g.b:ℝ)*(m:ℝ):=fun x=>by
  have:(mj x).card≤g.b*m:=by simpa using Finset.card_le_univ (mj x)
  exact_mod_cast this
 have l9:∑ x:g.Pt,((mj x).card:ℝ)=
   ∑ x∈mQ,((mj x).card:ℝ)+∑ x∈Finset.univ \ mQ,((mj x).card:ℝ):=by
  rw [← Finset.sum_union (Finset.disjoint_sdiff)]
  congr 1; ext x; by_cases hx:x∈mQ<;>simp [hx]
 rw [xI,Nat.cast_sum,l9]
 have FE:∑ x∈mQ,((mj x).card:ℝ)≤(mQ.card:ℝ)*((g.b:ℝ)*(m:ℝ)):=by
  calc _≤∑ _x∈mQ,((g.b:ℝ)*(m:ℝ)):=Finset.sum_le_sum fun x _=>qS x
   _=_:=by rw [Finset.sum_const,nsmul_eq_mul]
 have Jv:∑ x∈Finset.univ \ mQ,((mj x).card:ℝ)≤(g.M:ℝ)*(4*(m:ℝ)):=by
  calc _≤∑ _x∈Finset.univ \ mQ,(4*(m:ℝ)):=
        Finset.sum_le_sum fun x hx=>qw x (Finset.mem_sdiff.mp hx).2
   _=((Finset.univ \ mQ).card:ℝ)*(4*(m:ℝ)):=by rw [Finset.sum_const,nsmul_eq_mul]
   _ ≤ (g.M : ℝ) * (4 * (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        have:(Finset.univ \ mQ).card≤g.M:=by
         simpa [g.ds] using Finset.card_le_univ (Finset.univ \ mQ)
        exact_mod_cast this
 have CS:(mQ.card:ℝ)*((g.b:ℝ)*(m:ℝ))≤12*(m:ℝ)*(g.M:ℝ):=by
  calc _≤(12*(g.M:ℝ)/(g.b:ℝ))*((g.b:ℝ)*(m:ℝ)):=
        mul_le_mul_of_nonneg_right mN (by positivity)
   _=12*(m:ℝ)*(g.M:ℝ):=by field_simp
 linarith
lemma dQ {g:ak} {m gsz w:ℕ}
  {F:SimpleGraph (aq g.b m (fun _=>gsz))} (hF:aD F)
  (π:Fin g.t→ g.Pt→av g.b m (fun _=>gsz))
  (idx:bW g) (k7:SimpleGraph (Fin g.aa))
  (T:Finset (ai g m gsz w))
  (p:Fin g.t) (i₀:Fin g.aa) (k₀:Fin w)
  (GJ:∀ c:Fin g.b,(Sum.inr (.sel p i₀ k₀,c):ai g m gsz w)∉T)
  (J:Finset (Fin g.aa)) (hJ:eM k7 J)
  (vf:∀ j∈J,∃ k:Fin w,
    ∀ c:Fin g.b,(Sum.inr (.priv p j k,c):ai g m gsz w)∉T)
  (wc:∀ j∈J,∃ M:Finset (aq g.b m (fun _=>gsz)),
    eM F M∧∀ u∈M,
     (Sum.inl (g.aw p (idx.pt p j) (π p (idx.pt p j)) u):ai g m gsz w)∉T):
  ∃ S:Finset (ai g m gsz w),
   eM (bn F π idx k7) S∧Disjoint S T:=by
 have td:2≤g.b:=by have:=g.hb; omega
 choose Au GS using fun j:{j // j∈J}=>vf j.1 j.2
 choose Jt p7 sT using fun j:{j // j∈J}=>wc j.1 j.2
 let Fn:Finset (ai g m gsz w):=
  Finset.univ.image fun c:Fin g.b=>Sum.inr (.sel p i₀ k₀,c)
 let uT:Finset (ai g m gsz w):=
  Finset.univ.biUnion fun j:{j // j∈J}=>
   Finset.univ.image fun c:Fin g.b=>Sum.inr (.priv p j.1 (Au j),c)
 let uu:Finset (ai g m gsz w):=
  Finset.univ.biUnion fun j:{j // j∈J}=>
   (Jt j).image fun u=>Sum.inl (g.aw p (idx.pt p j.1) (π p (idx.pt p j.1)) u)
 let G:SimpleGraph (ai g m gsz w):=bn (w:=w) F π idx k7
 refine ⟨Fn∪(uT∪uu),⟨?_,?_⟩,?_⟩
 ·
  have MI:∀ a∈Fn,∀ b∈Fn,¬ G.Adj a b:=by
   intro a ha b hb k3
   obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp ha
   obtain ⟨c₂,_,rfl⟩:=Finset.mem_image.mp hb
   exact k3.2 rfl
  have Js:∀ a∈Fn,∀ b∈uT,¬ G.Adj a b:=by
   intro a ha b hb k3
   obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp ha
   obtain ⟨j,_,lR⟩:=Finset.mem_biUnion.mp hb
   obtain ⟨c₂,_,rfl⟩:=Finset.mem_image.mp lR
   exact k3.2 rfl
  have KA:∀ a∈Fn,∀ b∈uu,¬ G.Adj a b:=by
   intro a ha b hb k3
   obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp ha
   obtain ⟨j,_,lR⟩:=Finset.mem_biUnion.mp hb
   obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp lR
   have qc:g.bS p (g.aw p (idx.pt p j.1) (π p (idx.pt p j.1)) u):=
    (g.aV p _).mpr
      ⟨idx.pt p j.1,g.aY (idx.isBlock p j.1) _ u⟩
   cases wH:g.aw p (idx.pt p j.1) (π p (idx.pt p j.1)) u with
   | leaf x cv ix=>
    rw [wH] at qc k3; exact k3.2 qc
   | guard cv yv kv ix=>
    rw [wH] at qc k3; exact k3.2 qc
  have Na:∀ a∈uT,∀ b∈uT,¬ G.Adj a b:=by
   intro a ha b hb k3
   obtain ⟨lv,_,vE⟩:=Finset.mem_biUnion.mp ha
   obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp vE
   obtain ⟨lb,_,lR⟩:=Finset.mem_biUnion.mp hb
   obtain ⟨c₂,_,rfl⟩:=Finset.mem_image.mp lR
   rcases k3.2 with hp | ⟨hj,hk⟩ | KQ
   ·exact hp rfl
   ·have ej:lv=lb:=Subtype.ext hj
    subst ej; exact hk rfl
   ·exact hJ.1 lv.1 lv.2 lb.1 lb.2 KQ
  have JL:∀ a∈uT,∀ b∈uu,¬ G.Adj a b:=by
   intro a ha b hb k3
   obtain ⟨lv,_,vE⟩:=Finset.mem_biUnion.mp ha
   obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp vE
   obtain ⟨lb,_,lR⟩:=Finset.mem_biUnion.mp hb
   obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp lR
   have oc:=g.aY (idx.isBlock p lb.1) (π p (idx.pt p lb.1)) u
   have qM:∃ j',k7.Adj lv.1 j'∧
     g.inBlock p (idx.pt p j') (g.aw p (idx.pt p lb.1) (π p (idx.pt p lb.1)) u):=by
    cases wH:g.aw p (idx.pt p lb.1) (π p (idx.pt p lb.1)) u with
    | leaf _ _ _=>rw [wH] at k3; exact k3.2
    | guard _ _ _ _=>rw [wH] at k3; exact k3.2
   obtain ⟨j',qN,Ar⟩:=qM
   have GO:j'=lb.1:=idx.inj p j' lb.1 (g.c7 Ar oc)
   subst GO
   exact hJ.1 lv.1 lv.2 lb.1 lb.2 qN
  have Nu:∀ a∈uu,∀ b∈uu,¬ G.Adj a b:=by
   intro a ha b hb k3
   obtain ⟨lv,_,vE⟩:=Finset.mem_biUnion.mp ha
   obtain ⟨u₁,qz,rfl⟩:=Finset.mem_image.mp vE
   obtain ⟨lb,_,lR⟩:=Finset.mem_biUnion.mp hb
   obtain ⟨u₂,tY,rfl⟩:=Finset.mem_image.mp lR
   obtain ⟨C9,vZ⟩:=(g.dH hF π
    (idx.isBlock p lv.1) (idx.isBlock p lb.1) u₁ u₂).mp k3
   have ej:lv=lb:=Subtype.ext (idx.inj p lv.1 lb.1 C9)
   subst ej
   exact (p7 lv).1 u₁ qz u₂ tY vZ
  intro a ha b hb k3
  rcases Finset.mem_union.mp ha with D6 | GD
  ·rcases Finset.mem_union.mp hb with D9 | vv
   ·exact MI a D6 b D9 k3
   ·rcases Finset.mem_union.mp vv with Cw | CT
    ·exact Js a D6 b Cw k3
    ·exact KA a D6 b CT k3
  ·rcases Finset.mem_union.mp GD with GC | Ep
   ·rcases Finset.mem_union.mp hb with D9 | vv
    ·exact Js b D9 a GC k3.symm
    ·rcases Finset.mem_union.mp vv with Cw | CT
     ·exact Na a GC b Cw k3
     ·exact JL a GC b CT k3
   ·rcases Finset.mem_union.mp hb with D9 | vv
    ·exact KA b D9 a Ep k3.symm
    ·rcases Finset.mem_union.mp vv with Cw | CT
     ·exact JL b Cw a Ep k3.symm
     ·exact Nu a Ep b CT k3
 ·
  intro u hu
  rcases u with v | ⟨nm,c'⟩
  ·by_cases qc:g.bS p v
   ·obtain ⟨x,wV⟩:=(g.aV p v).mp qc
    have yK:g.isBlock p x:=by
     cases v with
     | leaf _ _ _=>exact wV.1
     | guard _ _ _ _=>exact wV.1
    obtain ⟨j',rfl⟩:=idx.surj p x yK
    by_cases tS:j'∈J
    ·let j:{j // j∈J}:=⟨j',tS⟩
     obtain ⟨w,nV⟩:=g.dv (π p (idx.pt p j')) wV
     have zL:w∉Jt j:=fun zs=>hu <|
      Finset.mem_union_right _ <| Finset.mem_union_right _ <|
       Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨w,zs,nV ▸ rfl⟩⟩
     obtain ⟨w',Ay,vZ⟩:=(p7 j).2 w zL
     refine ⟨Sum.inl (g.aw p (idx.pt p j') (π p (idx.pt p j')) w'),
      Finset.mem_union_right _ <| Finset.mem_union_right _ <|
       Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨w',Ay,rfl⟩⟩,?_⟩
     rw [← nV]
     exact (g.dq hF π yK w' w).mpr vZ
    ·obtain ⟨j,wG,Bv⟩:=hJ.2 j' tS
     let js:{j // j∈J}:=⟨j,wG⟩
     have qM:dS idx k7 v (.priv p j (Au js)):=⟨j',Bv,wV⟩
     cases v with
     | leaf xv cv iv=>
      exact ⟨Sum.inr (.priv p j (Au js),cv),
       Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        Finset.mem_biUnion.mpr ⟨js,Finset.mem_univ _,
         Finset.mem_image.mpr ⟨cv,Finset.mem_univ _,rfl⟩⟩,
       rfl,qM⟩
     | guard cv yv kv iv=>
      obtain ⟨c,hc⟩:=ff td cv
      exact ⟨Sum.inr (.priv p j (Au js),c),
       Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        Finset.mem_biUnion.mpr ⟨js,Finset.mem_univ _,
         Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩⟩,
       hc.symm,qM⟩
   ·cases v with
    | leaf xv cv iv=>
     exact ⟨Sum.inr (.sel p i₀ k₀,cv),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨cv,Finset.mem_univ _,rfl⟩),
      rfl,qc⟩
    | guard cv yv kv iv=>
     obtain ⟨c,hc⟩:=ff td cv
     exact ⟨Sum.inr (.sel p i₀ k₀,c),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩),
      hc.symm,qc⟩
  ·obtain ⟨c,hc⟩:=ff td c'
   cases nm with
   | sel p' i' k'=>
    have la:(p,i₀,k₀)≠(p',i',k'):=by
     intro heq
     rcases Prod.mk.inj heq with ⟨rfl,KP⟩
     rcases Prod.mk.inj KP with ⟨rfl,rfl⟩
     exact hu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c',Finset.mem_univ _,rfl⟩))
    exact ⟨Sum.inr (.sel p i₀ k₀,c),
     Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩),
     hc,la⟩
   | priv p' j' k'=>
    by_cases Fo:p=p'
    ·subst Fo
     by_cases tS:j'∈J
     ·let js:{j // j∈J}:=⟨j',tS⟩
      have xU:Au js≠k':=fun NV=>hu <|
       Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        Finset.mem_biUnion.mpr ⟨js,Finset.mem_univ _,
         Finset.mem_image.mpr ⟨c',Finset.mem_univ _,by simp [js,NV]⟩⟩
      exact ⟨Sum.inr (.priv p j' (Au js),c),
       Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        Finset.mem_biUnion.mpr ⟨js,Finset.mem_univ _,
         Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩⟩,
       hc,Or.inr (Or.inl ⟨rfl,xU⟩)⟩
     ·obtain ⟨j,wG,Bv⟩:=hJ.2 j' tS
      let js:{j // j∈J}:=⟨j,wG⟩
      exact ⟨Sum.inr (.priv p j (Au js),c),
       Finset.mem_union_right _ <| Finset.mem_union_left _ <|
        Finset.mem_biUnion.mpr ⟨js,Finset.mem_univ _,
         Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩⟩,
       hc,Or.inr (Or.inr Bv)⟩
    ·exact ⟨Sum.inr (.sel p i₀ k₀,c),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩),
      hc,Fo⟩
 ·
  rw [Finset.disjoint_union_left,Finset.disjoint_union_left]
  refine ⟨Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_,Finset.disjoint_left.mpr ?_⟩
  ·intro u hu
   obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hu
   exact GJ c
  ·intro u hu
   obtain ⟨j,_,m8⟩:=Finset.mem_biUnion.mp hu
   obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp m8
   exact GS j c
  ·intro u hu
   obtain ⟨j,_,m8⟩:=Finset.mem_biUnion.mp hu
   obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp m8
   exact sT j w hw
end
end aL
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
open ak (aq av al)
noncomputable section
lemma ed {ι:Type*} [Fintype ι] [DecidableEq ι]
  {A:ι→Type*} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] (ω:∀ i,A i):
  (ag.pi (fun i=>ag.uniform (A i))).weight ω=
    (ag.uniform (∀ i,A i)).weight ω:=by
 simp [ag.uniform,Fintype.card_pi]
lemma eO {ι:Type*} [Fintype ι] [DecidableEq ι]
  {A:ι→Type*} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (P:(∀ i,A i)→Prop):
  (ag.pi (fun i=>ag.uniform (A i))).au P=
    (ag.uniform (∀ i,A i)).au P:=by
 unfold ag.au
 apply Finset.sum_congr rfl
 intro ω _
 rw [ed]
lemma bJ {sE qd:Type*}
  [Fintype sE] [Nonempty sE] [Fintype qd] [Nonempty qd]
  (e:sE ≃ qd) (P:qd→Prop):
  (ag.uniform sE).au (fun ω=>P (e ω))=(ag.uniform qd).au P:=by
 unfold ag.au ag.uniform
 dsimp only
 rw [Fintype.card_congr e]
 exact Fintype.sum_equiv e _ _ (fun _=>rfl)
lemma prod_le_pow_card {ι:Type*} [DecidableEq ι] (T:Finset ι) (f:ι→ℝ) {q:ℝ}
  (h0:∀ i∈T,0≤f i) (hq:∀ i∈T,f i≤q):
  ∏ i∈T,f i≤q ^ T.card:=by
 induction T using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
  rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ']
  have tN:=h0 a (Finset.mem_insert_self a s)
  have Ks:=hq a (Finset.mem_insert_self a s)
  have hs:=ih (fun i hi=>h0 i (Finset.mem_insert_of_mem hi))
   (fun i hi=>hq i (Finset.mem_insert_of_mem hi))
  exact mul_le_mul Ks hs (Finset.prod_nonneg fun i hi=>h0 i (Finset.mem_insert_of_mem hi)) (tN.trans Ks)
lemma dV {Ω Γ:Type*} [Fintype Ω] [Fintype Γ]
  (μ:ag Ω) (ν:ag Γ) (P:Ω→Γ→Prop) {B:ℝ}
  (h:ν.an (fun γ=>μ.au (fun ω=>P ω γ))≤B):
  ∃ ω:Ω,ν.au (fun γ=>P ω γ)≤B:=by
 refine dt μ (f:=fun ω=>ν.au (fun γ=>P ω γ)) ?_
 refine le_trans (le_of_eq ?_) h
 simp only [ag.an,ag.au,Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro γ _
 apply Finset.sum_congr rfl
 intro ω _
 by_cases hp:P ω γ<;>simp [hp,mul_comm]
lemma ef {Ω Γ:Type*} [Fintype Ω] [Fintype Γ]
  (μ:ag Ω) (ν:ag Γ) (P:Ω→Γ→Prop)
  (ta:Γ→Prop) {nh mE:ℝ} (Kf:0≤ mE)
  (h1:ν.au ta≤nh)
  (h2:∀ γ,¬ ta γ→μ.au (fun ω=>P ω γ)≤ mE):
  ∃ ω:Ω,ν.au (fun γ=>P ω γ)≤nh+mE:=by
 apply dV μ ν P
 have hle:∀ γ,μ.au (fun ω=>P ω γ)≤(if ta γ then (1:ℝ) else 0)+mE:=by
  intro γ
  by_cases hb:ta γ
  ·rw [if_pos hb]
   linarith [μ.prob_le_one (fun ω=>P ω γ)]
  ·rw [if_neg hb,zero_add]
   exact h2 γ hb
 calc ν.an (fun γ=>μ.au (fun ω=>P ω γ))
   ≤ν.an (fun γ=>(if ta γ then (1:ℝ) else 0)+mE):=ν.dd hle
  _=ν.au ta+mE:=by
       rw [ν.f1,ν.cC,← ν.bP]
  _≤nh+mE:=by linarith
lemma fa {n:ℕ} {A C:Finset (Fin n)} (Gx:A.card≤C.card):
  ∃ σ:Equiv.Perm (Fin n),∀ x∈A,σ x∈C:=by
 obtain ⟨C',Bg,sh⟩:=Finset.exists_subset_card_eq Gx
 have Fy:Fintype.card {x // x∈A}=Fintype.card {x // x∈C'}:=by simp [sh]
 have EJ:Fintype.card {x // x∉A}=Fintype.card {x // x∉C'}:=by
  simp [Fintype.card_subtype_compl,sh]
 let f:=Fintype.equivOfCardEq Fy
 let g:=Fintype.equivOfCardEq EJ
 refine ⟨{
  toFun:=fun x=>if hx:x∈A then (f ⟨x,hx⟩).1 else (g ⟨x,hx⟩).1
  invFun:=fun y=>if hy:y∈C' then (f.symm ⟨y,hy⟩).1 else (g.symm ⟨y,hy⟩).1
  left_inv:=fun x=>by
   by_cases hx:x∈A
   ·simp [hx,(f ⟨x,hx⟩).2]
   ·simp [hx,(g ⟨x,hx⟩).2]
  right_inv:=fun y=>by
   by_cases hy:y∈C'
   ·simp [hy,(f.symm ⟨y,hy⟩).2]
   ·simp [hy,(g.symm ⟨y,hy⟩).2]
 },fun x hx=>by
  simp only [Equiv.coe_fn_mk,hx,↓reduceDIte]
  exact Bg (f ⟨x,hx⟩).2⟩
def aJ {ι:Type*} [Fintype ι] [DecidableEq ι] {N:ι→ℕ}
  (π:∀ i,Equiv.Perm (Fin (N i))) (A:Finset (Σ i,Fin (N i))):
  Finset (Σ i,Fin (N i)):=
 Finset.univ.filter fun x=>⟨x.1,π x.1 x.2⟩∈A
def aA {ι:Type*} [DecidableEq ι] {N:ι→ℕ} (A:Finset (Σ i,Fin (N i))) (i:ι):
  Finset (Fin (N i)):=
 Finset.univ.filter fun j=>⟨i,j⟩∈A
lemma fD {ι:Type*} [Fintype ι] [DecidableEq ι] {N:ι→ℕ}
  {E:Finset (Σ i,Fin (N i))→Prop}
  (hE:∀ S T,S⊆T→E S→E T)
  {A C:Finset (Σ i,Fin (N i))}
  (Gx:∀ i,(aA A i).card≤(aA C i).card):
  (ag.uniform (∀ i,Equiv.Perm (Fin (N i)))).au (fun π=>E (aJ π A))≤
    (ag.uniform (∀ i,Equiv.Perm (Fin (N i)))).au (fun π=>E (aJ π C)):=by
 choose σ hσ using fun i=>fa (Gx i)
 let ou:(∀ i,Equiv.Perm (Fin (N i))) ≃ (∀ i,Equiv.Perm (Fin (N i))):=
  { toFun := fun π i => (π i).trans (σ i).symm
    invFun:=fun π i=>(π i).trans (σ i)
    left_inv:=fun π=>by ext i j; simp
    right_inv:=fun π=>by ext i j; simp }
 rw [← bJ ou (fun π=>E (aJ π A))]
 apply ag.aO
 intro π hπ
 apply hE (aJ (ou π) A) (aJ π C) ?_ hπ
 rintro ⟨i,j⟩ hx
 rw [aJ,Finset.mem_filter] at hx ⊢
 refine ⟨Finset.mem_univ _,?_⟩
 have hm:(ou π i j)∈aA A i:=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.2⟩
 have K7:σ i (ou π i j)∈aA C i:=hσ i _ hm
 have mg:=(Finset.mem_filter.mp K7).2
 simpa [ou] using mg
lemma dm {ι:Type*} [Fintype ι] [DecidableEq ι]
  {N:ι→ℕ} {p:ℝ} (lq:0≤p) (ly:p≤1)
  {E:Finset (Σ i,Fin (N i))→Prop}
  (hE:∀ S T,S⊆T→E S→E T)
  (A:Finset (Σ i,Fin (N i))):
  af p (fun W:Finset (Σ i,Fin (N i))=>
    ∀ i,(aA A i).card≤(aA W i).card)*
   (ag.uniform (∀ i,Equiv.Perm (Fin (N i)))).au (fun π=>E (aJ π A))≤
   af p E:=by
 let μ:=ag.uniform (∀ i,Equiv.Perm (Fin (N i)))
 let ν:=aK (X:=Σ i,Fin (N i)) p lq ly
 have hinv:∀ π:∀ i,Equiv.Perm (Fin (N i)),
   ν.au (fun W=>E (aJ π W))=af p E:=by
  intro π
  let e:(Σ i,Fin (N i)) ≃ (Σ i,Fin (N i)):=
   { toFun := fun x => ⟨x.1, (π x.1).symm x.2⟩
     invFun:=fun x=>⟨x.1,π x.1 x.2⟩
     left_inv:=fun ⟨i,j⟩=>by simp
     right_inv:=fun ⟨i,j⟩=>by simp }
  change af p _=_
  unfold af
  refine Finset.sum_equiv (Equiv.finsetCongr e) (fun _=>by simp) (fun W _=>?_)
  have hw:ah p W=ah p (Equiv.finsetCongr e W):=by
   rw [aG,aG,Equiv.finsetCongr_apply,Finset.card_map]
  have heq:aJ π W=Equiv.finsetCongr e W:=by
   ext ⟨i,j⟩
   simp only [aJ,Finset.mem_filter,Finset.mem_univ,true_and,
    Equiv.finsetCongr_apply,Finset.mem_map,Equiv.toEmbedding_apply,e]
   constructor
   ·intro h; exact ⟨⟨i,π i j⟩,h,by simp⟩
   ·rintro ⟨⟨i',j'⟩,hm,h⟩
    simp only [Equiv.coe_fn_mk,Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl,hj⟩
    have qN:(π i').symm j'=j:=eq_of_heq hj
    rw [← qN]
    simpa using hm
  dsimp only
  simp only [heq,hw]
 have Ip:af p E=
   ν.an (fun W=>μ.au (fun π=>E (aJ π W))):=by
  calc af p E
    =μ.an (fun _=>af p E):=(μ.cC _).symm
   _=μ.an (fun π=>ν.au (fun W=>E (aJ π W))):=by
        apply Finset.sum_congr rfl; intro π _; dsimp only; rw [hinv π]
   _=ν.an (fun W=>μ.au (fun π=>E (aJ π W))):=by
        simp only [ag.an,ag.au,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro W _
        apply Finset.sum_congr rfl; intro π _
        by_cases h:E (aJ π W)<;>simp [h,mul_comm]
 rw [Ip]
 let c:=μ.au (fun π=>E (aJ π A))
 calc ν.au (fun W=>∀ i,(aA A i).card≤(aA W i).card)*c
   =ν.an (fun W=>
       c*(if ∀ i,(aA A i).card≤(aA W i).card then (1:ℝ) else 0)):=by
       rw [mul_comm,ν.bP,ν.fB]
       congr 1; unfold ag.an; apply Finset.sum_congr rfl; intro W _
       congr 1; by_cases h:∀ i,(aA A i).card≤(aA W i).card<;>simp [h]
  _≤ν.an (fun W=>μ.au (fun π=>E (aJ π W))):=by
       apply ν.dd
       intro W
       by_cases hW:∀ i,(aA A i).card≤(aA W i).card
       ·rw [if_pos hW,mul_one]
        exact fD hE hW
       ·rw [if_neg hW,mul_zero]
        exact μ.bD _
def aX {b lc:ℕ} {gc:Fin b→ℕ}
  (π:av b lc gc)
  (Lp:Fin b→Finset (Fin lc)) (Gp:∀ c:Fin b,Finset (Fin (gc c))):
  Finset (aq b lc gc):=
 Finset.univ.filter fun w=>match w with
  | Sum.inl (c,i)=>π.leaf c i∈Lp c
  | Sum.inr ⟨c,i⟩=>π.guard c i∈Gp c
lemma cH (g:ak) {lc:ℕ} {gc:Fin g.b→ℕ}
  (p:Fin g.t) (x:g.Pt) (π:av g.b lc gc)
  (T:Finset (g.al lc gc)):
  Finset.univ.filter (fun w=>g.aw p x π w∈T)=
   aX π
    (fun c=>Finset.univ.filter fun i=>al.leaf x c i∈T)
    (fun c=>Finset.univ.filter fun i=>
      al.guard c (g.a9 p x c) (g.cY p x) i∈T):=by
 ext w
 rw [aX,Finset.mem_filter,Finset.mem_filter]
 rcases w with ⟨c,i⟩ | ⟨c,i⟩<;>simp only [ak.aw,Finset.mem_filter,Finset.mem_univ,true_and]
def g7 (b lc:ℕ) (gc:Fin b→ℕ):Fin b ⊕ Fin b→ℕ
 | Sum.inl _=>lc
 | Sum.inr c=>gc c
def d6 (b lc:ℕ) (gc:Fin b→ℕ):
  aq b lc gc ≃ Σ s:Fin b ⊕ Fin b,Fin (g7 b lc gc s) where
 toFun
  | Sum.inl (c,i)=>⟨Sum.inl c,i⟩
  | Sum.inr ⟨c,i⟩=>⟨Sum.inr c,i⟩
 invFun
  | ⟨Sum.inl c,i⟩=>Sum.inl (c,i)
  | ⟨Sum.inr c,i⟩=>Sum.inr ⟨c,i⟩
 left_inv:=by rintro (⟨c,i⟩ | ⟨c,i⟩)<;>rfl
 right_inv:=by rintro ⟨_ | _,_⟩<;>rfl
def cI (b lc:ℕ) (gc:Fin b→ℕ):
  av b lc gc ≃ ∀ s:Fin b ⊕ Fin b,Equiv.Perm (Fin (g7 b lc gc s)) where
 toFun π
  | Sum.inl c=>π.leaf c
  | Sum.inr c=>π.guard c
 invFun f:=⟨fun c=>f (Sum.inl c),fun c=>f (Sum.inr c)⟩
 left_inv π:=by cases π; rfl
 right_inv f:=by funext s; cases s<;>rfl
instance j6 (b lc:ℕ) (gc:Fin b→ℕ):Fintype (av b lc gc):=
 Fintype.ofEquiv _ (cI b lc gc).symm
instance j0 (b lc:ℕ) (gc:Fin b→ℕ):Nonempty (av b lc gc):=
 ⟨⟨fun _=>Equiv.refl _,fun _=>Equiv.refl _⟩⟩
lemma dD {b lc : ℕ} {gc : Fin b → ℕ}
  (H:SimpleGraph (aq b lc gc))
  {p:ℝ} (lq:0≤p) (ly:p≤1)
  (Lp:Fin b→Finset (Fin lc)) (Gp:∀ c:Fin b,Finset (Fin (gc c)))
  (hL:∀ c,((Lp c).card:ℝ)<(lc:ℝ)*p/2)
  (hG:∀ c,((Gp c).card:ℝ)<(gc c:ℝ)*p/2)
  (nd:∑ _c:Fin b,Real.exp (-((lc:ℝ)*p)/8)+
       ∑ c:Fin b,Real.exp (-((gc c:ℝ)*p)/8)≤1/2):
  (ag.uniform (av b lc gc)).au (fun π=>bR H (aX π Lp Gp))≤
    2*af p (bR H):=by
 let N:=g7 b lc gc
 let eV:=d6 b lc gc
 let eP:=cI b lc gc
 let E:Finset (Σ s,Fin (N s))→Prop:=fun S=>bR H (S.map eV.symm.toEmbedding)
 have hE:∀ S T,S⊆T→E S→E T:=fun S T sY hS=>
  jU hS (Finset.map_subset_map.mpr sY)
 let A:Finset (Σ s,Fin (N s)):=
  Finset.univ.filter fun x=>match x with
   | ⟨Sum.inl c,i⟩=>i∈Lp c
   | ⟨Sum.inr c,i⟩=>i∈Gp c
 have wK:∀ s:Fin b ⊕ Fin b,((aA A s).card:ℝ)<(N s:ℝ)*p/2:=by
  rintro (c | c)
  ·have:aA A (Sum.inl c)=Lp c:=by ext i; simp [aA,A]; exact Iff.rfl
   rw [this]; exact hL c
  ·have:aA A (Sum.inr c)=Gp c:=by ext i; simp [aA,A]; exact Iff.rfl
   rw [this]; exact hG c
 have qt:∀ π:av b lc gc,
   bR H (aX π Lp Gp)↔E (aJ (eP π) A):=by
  intro π
  suffices h:aX π Lp Gp=(aJ (eP π) A).map eV.symm.toEmbedding by
   rw [h]
  ext (⟨c,i⟩ | ⟨c,i⟩)
  ·simp only [aX,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_map,Equiv.toEmbedding_apply,aJ,A,eV,d6,
    eP,cI]
   constructor
   ·intro h; exact ⟨⟨Sum.inl c,i⟩,h,rfl⟩
   ·rintro ⟨⟨c' | c',i'⟩,hm,heq⟩
    ·cases heq; exact hm
    ·cases heq
  ·simp only [aX,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_map,Equiv.toEmbedding_apply,aJ,A,eV,d6,
    eP,cI]
   constructor
   ·intro h; exact ⟨⟨Sum.inr c,i⟩,h,rfl⟩
   ·rintro ⟨⟨c' | c',i'⟩,hm,heq⟩
    ·cases heq
    ·cases heq; exact hm
 have vM:af p E=af p (bR H):=by
  unfold af
  refine Finset.sum_equiv (Equiv.finsetCongr eV.symm) (fun _=>by simp) (fun S _=>?_)
  have hw:ah p S=ah p (Equiv.finsetCongr eV.symm S):=by
   rw [aG,aG,Equiv.finsetCongr_apply,Finset.card_map,
    Fintype.card_congr eV]
  rw [hw]; rfl
 let ν:=aK (X:=Σ s,Fin (N s)) p lq ly
 have mf:1/2≤ν.au (fun W=>∀ s,(aA A s).card≤(aA W s).card):=by
  rw [show (fun W=>∀ s,(aA A s).card≤(aA W s).card)=
    (fun W=>¬ ∃ s,(aA W s).card<(aA A s).card) by
    funext W; simp [not_lt]]
  rw [ν.kj]
  have pS:ν.au (fun W=>∃ s,(aA W s).card<(aA A s).card)≤1/2:=by
   calc ν.au (fun W=>∃ s,(aA W s).card<(aA A s).card)
     ≤∑ s:Fin b ⊕ Fin b,ν.au (fun W=>(aA W s).card<(aA A s).card):=
         aU ν _
    _≤∑ s:Fin b ⊕ Fin b,Real.exp (-((N s:ℝ)*p)/8):=by
         apply Finset.sum_le_sum
         intro s _
         let Cs:Finset (Σ t,Fin (N t)):=
          Finset.univ.image (fun j:Fin (N s)=>(⟨s,j⟩:Σ t,Fin (N t)))
         have vH:Cs.card=N s:=by
          rw [Finset.card_image_of_injective _ (fun a b h=>by cases h; rfl),
           Finset.card_univ,Fintype.card_fin]
         have Aj:∀ W,(W∩Cs).card=(aA W s).card:=by
          intro W
          have heq:W∩Cs=(aA W s).image
            (fun j:Fin (N s)=>(⟨s,j⟩:Σ t,Fin (N t))):=by
           ext ⟨t,j⟩
           simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_univ,true_and,
            Cs,aA,Finset.mem_filter]
           constructor
           ·rintro ⟨hw,⟨j',qN⟩⟩
            cases qN
            exact ⟨j',hw,rfl⟩
           ·rintro ⟨j',hw,qN⟩
            cases qN
            exact ⟨hw,j',rfl⟩
          rw [heq,Finset.card_image_of_injective _ (fun a b h=>by cases h; rfl)]
         calc ν.au (fun W=>(aA W s).card<(aA A s).card)
           ≤af p (fun W=>((W∩Cs).card:ℝ)≤(Cs.card:ℝ)*p/2):=by
               apply ν.aO
               intro W hW
               rw [Aj W,vH]
               have Oo:((aA W s).card:ℝ)<((aA A s).card:ℝ):=
                Nat.cast_lt.mpr hW
               linarith [wK s]
          _≤Real.exp (-((Cs.card:ℝ)*p)/8):=
               cu lq ly Cs
          _=Real.exp (-((N s:ℝ)*p)/8):=by rw [vH]
    _=∑ c:Fin b,Real.exp (-((lc:ℝ)*p)/8)+
         ∑ c:Fin b,Real.exp (-((gc c:ℝ)*p)/8):=Fintype.sum_sum_type _
    _≤1/2:=nd
  linarith
 have Er:=dm lq ly hE A
 rw [vM] at Er
 have F8:1/2≤af p (fun W:Finset (Σ s,Fin (N s))=>
   ∀ i,(aA A i).card≤(aA W i).card):=mf
 have Ai:(ag.uniform (av b lc gc)).au (fun π=>bR H (aX π Lp Gp))=
   (ag.uniform (∀ s,Equiv.Perm (Fin (N s)))).au (fun π=>E (aJ π A)):=by
  rw [← bJ eP]
  unfold ag.au
  apply Finset.sum_congr rfl
  intro π _
  dsimp only
  by_cases h:bR H (aX π Lp Gp)
  ·rw [if_pos h,if_pos ((qt π).mp h)]
  ·rw [if_neg h,if_neg (mt (qt π).mpr h)]
 rw [Ai]
 have s8:0≤(ag.uniform (∀ s,Equiv.Perm (Fin (N s)))).au
   (fun π=>E (aJ π A)):=ag.bD _ _
 nlinarith
lemma cr {X:Type*} [Fintype X] [DecidableEq X]
  {p:ℝ} (lq:0≤p) (ly:p≤1) (S:Finset X):
  af p (fun W=>4*((S.card:ℝ)*p)≤((W∩S).card:ℝ))≤
   Real.exp (-((S.card:ℝ)*p)):=by
 let μ:=aK (X:=X) p lq ly
 let m:ℝ:=(S.card:ℝ)*p
 let f:Finset X→ℝ:=fun W=>Real.exp ((Real.log 2)*((W∩S).card:ℝ))
 have uD:∀ W,0≤f W:=fun _=>(Real.exp_pos _).le
 have g5:0<Real.exp ((Real.log 2)*(4*m)):=Real.exp_pos _
 have pq:μ.au (fun W=>4*m≤((W∩S).card:ℝ))≤
   μ.an f/Real.exp ((Real.log 2)*(4*m)):=by
  calc μ.au (fun W=>4*m≤((W∩S).card:ℝ))
    ≤μ.au (fun W=>Real.exp ((Real.log 2)*(4*m))≤f W):=by
        apply μ.aO
        intro W hW
        apply Real.exp_le_exp.mpr
        have MB:0≤Real.log 2:=Real.log_nonneg (by norm_num)
        nlinarith
   _≤μ.an f/Real.exp ((Real.log 2)*(4*m)):=
        μ.cm f uD g5
 have oX:∀ W,f W=∏ x:X,
   if x∈S then (if decide (x∈W) then (2:ℝ) else 1) else 1:=by
  intro W
  have hc:((W∩S).card:ℝ)=∑ x:X,if x∈S∧x∈W then (1:ℝ) else 0:=by
   simp [Finset.sum_boole]
   congr 1; ext x; simp [and_comm]
  simp only [f,hc,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro x _
  by_cases AR:x∈S<;>by_cases B5:x∈W<;>simp [AR,B5]
  rw [Real.exp_log (by norm_num:(0:ℝ)<2)]
 have ri:μ.an f≤Real.exp m:=by
  change ar p f≤_
  rw [show f=(fun W=>∏ x:X,
    if x∈S then (if decide (x∈W) then (2:ℝ) else 1) else 1) by funext W; exact oX W]
  rw [bA p (fun x b=>if x∈S then (if b then (2:ℝ) else 1) else 1)]
  calc ∏ x:X,(p*(if x∈S then (2:ℝ) else 1)+
        (1-p)*(if x∈S then (1:ℝ) else 1))
    =∏ x:X,(if x∈S then 1+p else 1):=by
        apply Finset.prod_congr rfl
        intro x _
        by_cases hx:x∈S<;>simp [hx]; ring
   _ = (1 + p) ^ S.card := by
        rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const_one,mul_one]
        congr 2; ext x; simp
   _ ≤ (Real.exp p) ^ S.card :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp p]) _
   _=Real.exp m:=by
        rw [← Real.exp_nat_mul]
 have CP:(1/2:ℝ)≤Real.log 2:=by linarith [Real.log_two_gt_d9]
 have y0:0≤ m:=mul_nonneg (Nat.cast_nonneg _) lq
 calc af p (fun W=>4*m≤((W∩S).card:ℝ))
   ≤μ.an f/Real.exp ((Real.log 2)*(4*m)):=pq
  _≤Real.exp m/Real.exp ((Real.log 2)*(4*m)):=
       div_le_div_of_nonneg_right ri g5.le
  _=Real.exp (m-(Real.log 2)*(4*m)):=(Real.exp_sub _ _).symm
  _≤Real.exp (-m):=Real.exp_le_exp.mpr (by nlinarith)
def cK {X:Type*} [Fintype X] [DecidableEq X] (A:Finset X):
  Finset X ≃ Finset {x:X // x∈A}×Finset {x:X // x∉A} where
 toFun W:=(Finset.univ.filter fun x=>x.1∈W,Finset.univ.filter fun x=>x.1∈W)
 invFun p:=p.1.image Subtype.val∪p.2.image Subtype.val
 left_inv W:=by
  ext x
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hx:x∈A
  ·constructor
   ·rintro (⟨⟨y,_⟩,hy,rfl⟩ | ⟨⟨y,FY⟩,_,rfl⟩)
    ·exact hy
    ·exact (FY hx).elim
   ·intro hw; exact Or.inl ⟨⟨x,hx⟩,hw,rfl⟩
  ·constructor
   ·rintro (⟨⟨y,hy⟩,_,rfl⟩ | ⟨⟨y,_⟩,hy,rfl⟩)
    ·exact (hx hy).elim
    ·exact hy
   ·intro hw; exact Or.inr ⟨⟨x,hx⟩,hw,rfl⟩
 right_inv p:=by
  apply Prod.ext
  ·ext ⟨x,hx⟩
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_image]
   constructor
   ·rintro (⟨⟨y,hy⟩,hm,heq⟩ | ⟨⟨y,FY⟩,_,heq⟩)
    ·dsimp at heq; subst heq; exact hm
    ·dsimp at heq; subst heq; exact (FY hx).elim
   ·intro hm; exact Or.inl ⟨⟨x,hx⟩,hm,rfl⟩
  ·ext ⟨x,hx⟩
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_image]
   constructor
   ·rintro (⟨⟨y,hy⟩,_,heq⟩ | ⟨⟨y,FY⟩,hm,heq⟩)
    ·dsimp at heq; subst heq; exact (hx hy).elim
    ·dsimp at heq; subst heq; exact hm
   ·intro hm; exact Or.inr ⟨⟨x,hx⟩,hm,rfl⟩
lemma dK {X:Type*} [Fintype X] [DecidableEq X]
  (p:ℝ) (A:Finset X) (P Q:Finset X→Prop)
  (hP:∀ W,P W↔P (W∩A))
  (hQ:∀ W,Q W↔Q (W \ A)):
  af p (fun W=>P W∧Q W)=
   af p P*af p Q:=by
 let e:=cK A
 let t4:Finset {x:X // x∈A}→Prop:=fun U=>P (U.image Subtype.val)
 let Q₂:Finset {x:X // x∉A}→Prop:=fun V=>Q (V.image Subtype.val)
 have tT:∀ W,P W↔t4 (e W).1:=by
  intro W
  rw [hP W]
  have:W∩A=(e W).1.image Subtype.val:=by
   ext x; simp only [Finset.mem_inter,Finset.mem_image,e,cK,
    Equiv.coe_fn_mk,Finset.mem_filter,Finset.mem_univ,true_and]
   constructor
   ·rintro ⟨hw,ha⟩; exact ⟨⟨x,ha⟩,hw,rfl⟩
   ·rintro ⟨⟨y,ha⟩,hw,rfl⟩; exact ⟨hw,ha⟩
  rw [this]
 have wX:∀ W,Q W↔Q₂ (e W).2:=by
  intro W
  rw [hQ W]
  have:W \ A=(e W).2.image Subtype.val:=by
   ext x; simp only [Finset.mem_sdiff,Finset.mem_image,e,cK,
    Equiv.coe_fn_mk,Finset.mem_filter,Finset.mem_univ,true_and]
   constructor
   ·rintro ⟨hw,ha⟩; exact ⟨⟨x,ha⟩,hw,rfl⟩
   ·rintro ⟨⟨y,ha⟩,hw,rfl⟩; exact ⟨hw,ha⟩
  rw [this]
 have GX:∀ W,ah p W=
   ah p (e W).1*ah p (e W).2:=by
  intro W
  unfold ah
  have h1:∏ x:{x:X // x∈A},(if x∈(e W).1 then p else 1-p)=
    ∏ x∈A,(if x∈W then p else 1-p):=by
   rw [← Finset.prod_coe_sort A]
   apply Finset.prod_congr rfl
   intro x _; simp [e,cK]
  have h2:∏ x:{x:X // x∉A},(if x∈(e W).2 then p else 1-p)=
    ∏ x∈Finset.univ.filter (·∉A),(if x∈W then p else 1-p):=by
   rw [← Finset.prod_coe_sort (Finset.univ.filter (·∉A))]
   refine Finset.prod_equiv
    { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun:=fun x=>⟨x.1,(Finset.mem_filter.mp x.2).2⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl } (fun _=>by simp) (fun x _=>?_)
   simp [e,cK]
  rw [h1,h2]
  have L4:Finset.univ.filter (·∈A)=A:=by ext x; simp
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (·∈A),L4]
 have hsum:∀ (vn:Finset {x:X // x∈A}→ℝ) (vs:Finset {x:X // x∉A}→ℝ),
   ∑ W:Finset X,ah p W*(vn (e W).1*vs (e W).2)=
    (∑ U,ah p U*vn U)*(∑ V,ah p V*vs V):=by
  intro vn vs
  rw [show (∑ W:Finset X,ah p W*(vn (e W).1*vs (e W).2))=
    ∑ uv:Finset {x:X // x∈A}×Finset {x:X // x∉A},
     (ah p uv.1*vn uv.1)*(ah p uv.2*vs uv.2) from
   Fintype.sum_equiv e _ _ (fun W=>by rw [GX W]; ring)]
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
 have ly:=hsum (fun U=>if t4 U then 1 else 0) (fun _=>1)
 have Ix:=hsum (fun _=>1) (fun V=>if Q₂ V then 1 else 0)
 have GF:=hsum (fun U=>if t4 U then 1 else 0) (fun V=>if Q₂ V then 1 else 0)
 simp only [mul_one,dj] at ly Ix
 have eP:af p P=∑ U,ah p U*(if t4 U then 1 else 0):=by
  rw [← ly,aN]; unfold ar
  apply Finset.sum_congr rfl; intro W _
  by_cases h:P W
  ·simp [h,(tT W).mp h]
  ·simp [h,mt (tT W).mpr h]
 have eQ:af p Q=∑ V,ah p V*(if Q₂ V then 1 else 0):=by
  rw [← one_mul (∑ V,_),← Ix,aN]; unfold ar
  apply Finset.sum_congr rfl; intro W _
  by_cases h:Q W
  ·simp [h,(wX W).mp h]
  ·simp [h,mt (wX W).mpr h]
 have NJ:af p (fun W=>P W∧Q W)=
   (∑ U,ah p U*(if t4 U then 1 else 0))*
   (∑ V,ah p V*(if Q₂ V then 1 else 0)):=by
  rw [← GF,aN]; unfold ar
  apply Finset.sum_congr rfl; intro W _
  by_cases h1:P W<;>by_cases h2:Q W
  ·simp [h1,h2,(tT W).mp h1,(wX W).mp h2]
  ·simp [h1,h2,mt (wX W).mpr h2]
  ·simp [h1,h2,mt (tT W).mpr h1]
  ·simp [h1,h2,mt (tT W).mpr h1]
 rw [NJ,eP,eQ]
lemma bt {X ι:Type*} [Fintype X] [DecidableEq X]
  [DecidableEq ι] (p:ℝ) (T:Finset ι) (supp:ι→Finset X)
  (P:ι→Finset X→Prop)
  (lg:(T:Set ι).PairwiseDisjoint supp)
  (o4:∀ i∈T,∀ W,P i W↔P i (W∩supp i)):
  af p (fun W=>∀ i∈T,P i W)=
   ∏ i∈T,af p (P i):=by
 induction T using Finset.induction_on with
 | empty=>
  simpa [af] using dj (X:=X) p
 | @insert a s ha ih=>
  rw [Finset.prod_insert ha]
  have xj:(s:Set ι).PairwiseDisjoint supp:=
   lg.subset (Finset.subset_insert a s)
  have rA:∀ i∈s,∀ W,P i W↔P i (W∩supp i):=
   fun i hi=>o4 i (Finset.mem_insert_of_mem hi)
  rw [← ih xj rA]
  have Ai:(fun W=>∀ i∈insert a s,P i W)=
    (fun W=>P a W∧∀ i∈s,P i W):=by
   funext W; exact propext (Finset.forall_mem_insert a s (fun i=>P i W))
  rw [Ai]
  refine dK p (supp a) (P a) (fun W=>∀ i∈s,P i W)
   (o4 a (Finset.mem_insert_self a s)) ?_
  intro W
  apply forall₂_congr
  intro i hi
  rw [rA i hi W,rA i hi (W \ supp a)]
  have DY:Disjoint (supp a) (supp i):=
   lg (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
    (fun h=>ha (h ▸ hi))
  have heq:(W \ supp a)∩supp i=W∩supp i:=by
   ext x
   simp only [Finset.mem_inter,Finset.mem_sdiff]
   exact ⟨fun ⟨⟨hw,_⟩,hi⟩=>⟨hw,hi⟩,
    fun ⟨hw,hi⟩=>⟨⟨hw,Finset.disjoint_right.mp DY hi⟩,hi⟩⟩
  rw [heq]
lemma a4 {X ι:Type*} [Fintype X] [DecidableEq X]
  [DecidableEq ι] {p:ℝ} (lq:0≤p) (ly:p≤1)
  (S:Finset ι) (supp:ι→Finset X) (P:ι→Finset X→Prop)
  (lg:(S:Set ι).PairwiseDisjoint supp)
  (o4:∀ i∈S,∀ W,P i W↔P i (W∩supp i))
  (r:ℕ) {q:ℝ} (oB:0≤q) (hq:∀ i∈S,af p (P i)≤q):
  af p (fun W=>r≤(S.filter fun i=>P i W).card)≤
   (2:ℝ) ^ S.card*q ^ r:=by
 let μ:=aK (X:=X) p lq ly
 have h1:=bH μ S P r (q ^ r) (fun T hT=>by
  obtain ⟨EK,yT⟩:=Finset.mem_powersetCard.mp hT
  change af p (fun W=>∀ i∈T,P i W)≤q ^ r
  rw [bt p T supp P (lg.subset EK)
   (fun i hi=>o4 i (EK hi)),← yT]
  exact prod_le_pow_card T (fun i=>af p (P i))
   (fun i _=>μ.bD (P i)) (fun i hi=>hq i (EK hi)))
 exact h1.trans (mul_le_mul_of_nonneg_right (choose_le_two_pow S.card r) (pow_nonneg oB r))
lemma cN {ι:Type*} [Fintype ι] [DecidableEq ι]
  {A:ι→Type*} [∀ i,Fintype (A i)]
  (μ:∀ i,ag (A i)) (S:Finset ι) (P:∀ i,A i→Prop) (r:ℕ)
  {q:ℝ} (oB:0≤q) (hq:∀ i∈S,(μ i).au (P i)≤q):
  (ag.pi μ).au (fun ω=>r≤(S.filter fun i=>P i (ω i)).card)≤
    (2:ℝ) ^ S.card*q ^ r:=by
 have h1:=bH (ag.pi μ) S (fun i ω=>P i (ω i)) r (q ^ r)
  (fun T hT=>by
    obtain ⟨EK,yT⟩:=Finset.mem_powersetCard.mp hT
    rw [bh μ T P,← yT]
    exact prod_le_pow_card T (fun i=>(μ i).au (P i))
     (fun i _=>(μ i).bD _) (fun i hi=>hq i (EK hi)))
 exact h1.trans (mul_le_mul_of_nonneg_right (choose_le_two_pow S.card r) (pow_nonneg oB r))
lemma cW {t:ℕ} (f:Fin t→ℕ) {D α:ℝ}
  (hD:0<D) (hsum:(∑ p:Fin t,(f p:ℝ))<α*D):
  ((Finset.univ.filter fun p:Fin t=>D≤(f p:ℝ)).card:ℝ)<α:=by
 have h1:((Finset.univ.filter fun p:Fin t=>D≤(f p:ℝ)).card:ℝ)*D≤
   ∑ p:Fin t,(f p:ℝ):=by
  calc _=∑ _p∈Finset.univ.filter (fun p:Fin t=>D≤(f p:ℝ)),D:=by
        simp
   _≤∑ p∈Finset.univ.filter (fun p:Fin t=>D≤(f p:ℝ)),(f p:ℝ):=
        Finset.sum_le_sum fun p hp=>(Finset.mem_filter.mp hp).2
   _≤∑ p:Fin t,(f p:ℝ):=
        Finset.sum_le_univ_sum_of_nonneg fun p=>Nat.cast_nonneg _
 nlinarith
lemma el {t:ℕ} (ht:0<t)
  {nh mE qL:Finset (Fin t)}
  (h1:(nh.card:ℝ)<(t:ℝ)/4)
  (h2:(mE.card:ℝ)<(t:ℝ)/4)
  (h3:(qL.card:ℝ)<(t:ℝ)/4):
  ∃ p:Fin t,p∉nh∧p∉mE∧p∉qL:=by
 have Ak:(0:ℝ)<(t:ℝ):=Nat.cast_pos.mpr ht
 have hu:((nh∪mE∪qL).card:ℝ)<(t:ℝ):=by
  have hc:(nh∪mE∪qL).card≤nh.card+mE.card+qL.card:=
   (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have Oe:((nh∪mE∪qL).card:ℝ)≤(nh.card:ℝ)+(mE.card:ℝ)+(qL.card:ℝ):=by
   exact_mod_cast hc
  linarith
 have l8:(nh∪mE∪qL).card<(Finset.univ:Finset (Fin t)).card:=by
  rw [Finset.card_univ,Fintype.card_fin]
  exact_mod_cast hu
 obtain ⟨p,_,hp⟩:=Finset.exists_mem_notMem_of_card_lt_card l8
 simp only [Finset.mem_union,not_or] at hp
 exact ⟨p,hp.1.1,hp.1.2,hp.2⟩
lemma gN {c:ℝ} (hc:0≤c) (r:ℝ):
  Real.exp (-c*(⌈r⌉₊:ℝ))≤Real.exp (-c*r):=
 Real.exp_le_exp.mpr (by nlinarith [Nat.le_ceil r])
end
end aL
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
open ak (aq aD av)
noncomputable section
lemma cZ {Ω:Type*} [Fintype Ω]
  (μ:ag Ω) (P Q:Ω→Prop):
  μ.au (fun ω=>P ω∨Q ω)≤μ.au P+μ.au Q:=by
 let f:Bool→Ω→Prop:=fun b ω=>if b then P ω else Q ω
 have k8:μ.au (fun ω=>P ω∨Q ω)≤μ.au (fun ω=>∃ b:Bool,f b ω):=
  μ.aO fun ω h=>by
   rcases h with hp | hq
   ·exact ⟨true,hp⟩
   ·exact ⟨false,hq⟩
 calc μ.au (fun ω=>P ω∨Q ω)
   ≤μ.au (fun ω=>∃ b:Bool,f b ω):=k8
  _≤∑ b:Bool,μ.au (f b):=aU μ f
  _=μ.au P+μ.au Q:=by simp [f]
lemma e4 {ι:Type*} [DecidableEq ι] (s:Finset ι) (f:ι→ℝ)
  (c:ℝ) (GI:∀ i∈s,0≤f i) (FW:∀ i∈s,f i≤c):
  ∏ i∈s,f i≤c ^ s.card:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
  rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ']
  have tN:=GI a (Finset.mem_insert_self a s)
  have Ki:=FW a (Finset.mem_insert_self a s)
  have Ln:0≤c:=tN.trans Ki
  exact mul_le_mul Ki
   (ih (fun i hi=>GI i (Finset.mem_insert_of_mem hi))
     (fun i hi=>FW i (Finset.mem_insert_of_mem hi)))
   (Finset.prod_nonneg fun i hi=>GI i (Finset.mem_insert_of_mem hi))
   Ln
lemma gu {Ω:Type*} [Fintype Ω] (μ:ag Ω):
  μ.au (fun _=>False)=0:=by
 simp [ag.au]
lemma dw {α β:Type*} [Fintype α] [Fintype β]
  (P:α→β→Prop):
  (Finset.univ.filter fun ab:α×β=>P ab.1 ab.2).card=
    ∑ a:α,(Finset.univ.filter fun b:β=>P a b).card:=by
 rw [← Finset.card_sigma]
 refine Finset.card_bij (fun ab _=>⟨ab.1,ab.2⟩) ?_ ?_ ?_
 ·intro ab hab
  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hab).2⟩⟩
 ·rintro ⟨a₁,Nf⟩ _ ⟨a₂,b₂⟩ _ h
  injection h with ha hb
  subst ha
  exact Prod.ext rfl hb
 ·rintro ⟨a,b⟩ h
  exact ⟨(a,b),Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2⟩,rfl⟩
def bc {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (x:g.Pt) (c:Fin g.b):Finset (Fin m):=
 Finset.univ.filter fun i=>Sum.inl (.leaf x c i)∈T
def a3 {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (p:Fin g.t) (x:g.Pt) (c:Fin g.b):
  Finset (Fin gsz):=
 Finset.univ.filter fun i=>
  Sum.inl (.guard c (g.a9 p x c) (g.cY p x) i)∈T
def a0 {g:ak} {m gsz w:ℕ} (p₀:ℝ)
  (T:Finset (ai g m gsz w)) (p:Fin g.t) (x:g.Pt):Prop:=
 (∃ c:Fin g.b,4*((m:ℝ)*p₀)≤((bc T x c).card:ℝ))∨
 (∃ c:Fin g.b,4*((gsz:ℝ)*p₀)≤((a3 T p x c).card:ℝ))
def ck {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (p:Fin g.t) (j:Fin g.aa) (k:Fin w):Prop:=
 ∃ c:Fin g.b,Sum.inr (.priv p j k,c)∈T
def ba {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (p:Fin g.t) (j:Fin g.aa):Prop:=
 ∀ k:Fin w,ck T p j k
def cA {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (p:Fin g.t) (ik:Fin g.aa×Fin w):Prop:=
 ∃ c:Fin g.b,Sum.inr (.sel p ik.1 ik.2,c)∈T
def bd {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (p:Fin g.t):Prop:=
 ∀ ik:Fin g.aa×Fin w,cA T p ik
def bV {g:ak} {m gsz w:ℕ}
  (F:SimpleGraph (aq g.b m (fun _=>gsz))) (p₀:ℝ)
  (T:Finset (ai g m gsz w)) (p:Fin g.t) (x:g.Pt)
  (σ:av g.b m (fun _=>gsz)):Prop:=
 ¬ a0 p₀ T p x∧
  bR F (aX σ (bc T x) (a3 T p x))
def dE (g:ak) (m gsz w:ℕ) (x:g.Pt) (c:Fin g.b):
  Finset (ai g m gsz w):=
 Finset.univ.image fun i:Fin m=>Sum.inl (.leaf x c i)
def dn (g:ak) (m gsz w:ℕ) (p:Fin g.t) (x:g.Pt) (c:Fin g.b):
  Finset (ai g m gsz w):=
 Finset.univ.image fun i:Fin gsz=>
  Sum.inl (.guard c (g.a9 p x c) (g.cY p x) i)
def fx (g:ak) (m gsz w:ℕ) (p:Fin g.t) (x:g.Pt):
  Finset (ai g m gsz w):=
 (Finset.univ.biUnion fun c:Fin g.b=>dE g m gsz w x c)∪
 (Finset.univ.biUnion fun c:Fin g.b=>dn g m gsz w p x c)
lemma iq (g:ak) (m gsz w:ℕ) (x:g.Pt) (c:Fin g.b):
  (dE g m gsz w x c).card=m:=by
 rw [dE,Finset.card_image_of_injective]
 ·simp
 ·intro i₁ i₂ h; injection h with h'; injection h'
lemma g6 (g:ak) (m gsz w:ℕ)
  (p:Fin g.t) (x:g.Pt) (c:Fin g.b):
  (dn g m gsz w p x c).card=gsz:=by
 rw [dn,Finset.card_image_of_injective]
 ·simp
 ·intro i₁ i₂ h; injection h with h'; injection h' with _ _ _ hi
lemma ee {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (x:g.Pt) (c:Fin g.b):
  (bc T x c).card=(T∩dE g m gsz w x c).card:=by
 refine Finset.card_bij (fun i _=>Sum.inl (.leaf x c i)) ?_ ?_ ?_
 ·intro i hi
  exact Finset.mem_inter.mpr
   ⟨(Finset.mem_filter.mp hi).2,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
 ·intro i₁ _ i₂ _ h; injection h with h'; injection h'
 ·intro u hu
  rcases Finset.mem_inter.mp hu with ⟨tL,nL⟩
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp nL
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,tL⟩,rfl⟩
lemma d7 {g:ak} {m gsz w:ℕ}
  (T:Finset (ai g m gsz w)) (p:Fin g.t) (x:g.Pt) (c:Fin g.b):
  (a3 T p x c).card=(T∩dn g m gsz w p x c).card:=by
 refine Finset.card_bij (fun i _=>Sum.inl (.guard c (g.a9 p x c) (g.cY p x) i))
  ?_ ?_ ?_
 ·intro i hi
  exact Finset.mem_inter.mpr
   ⟨(Finset.mem_filter.mp hi).2,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
 ·intro i₁ _ i₂ _ h; injection h with h'; injection h' with _ _ _ hi
 ·intro u hu
  rcases Finset.mem_inter.mp hu with ⟨tL,nL⟩
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp nL
  exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,tL⟩,rfl⟩
lemma eH {g:ak} {m gsz w:ℕ}
  {p₀:ℝ} (lq:0≤p₀) (ly:p₀≤1) (p:Fin g.t) (x:g.Pt):
  af p₀ (fun T:Finset (ai g m gsz w)=>a0 p₀ T p x)≤
   (g.b:ℝ)*Real.exp (-((m:ℝ)*p₀))+(g.b:ℝ)*Real.exp (-((gsz:ℝ)*p₀)):=by
 let μ:=aK (X:=ai g m gsz w) p₀ lq ly
 change μ.au (fun T=>a0 p₀ T p x)≤_
 refine (cZ μ _ _).trans (add_le_add ?_ ?_)
 ·refine (aU μ _).trans ?_
  calc ∑ c:Fin g.b,μ.au (fun T=>4*((m:ℝ)*p₀)≤((bc T x c).card:ℝ))
    ≤∑ _c:Fin g.b,Real.exp (-((m:ℝ)*p₀)):=by
        refine Finset.sum_le_sum fun c _=>?_
        have h:=cr lq ly (dE g m gsz w x c)
        rw [iq] at h
        refine (μ.aO fun T hT=>?_).trans h
        rwa [← ee]
   _=(g.b:ℝ)*Real.exp (-((m:ℝ)*p₀)):=by simp
 ·refine (aU μ _).trans ?_
  calc ∑ c:Fin g.b,μ.au (fun T=>4*((gsz:ℝ)*p₀)≤((a3 T p x c).card:ℝ))
    ≤∑ _c:Fin g.b,Real.exp (-((gsz:ℝ)*p₀)):=by
        refine Finset.sum_le_sum fun c _=>?_
        have h:=cr lq ly (dn g m gsz w p x c)
        rw [g6] at h
        refine (μ.aO fun T hT=>?_).trans h
        rwa [← d7]
   _=(g.b:ℝ)*Real.exp (-((gsz:ℝ)*p₀)):=by simp
lemma g0 {g:ak} {m gsz w:ℕ}
  (idx:bW g) (p:Fin g.t):
  ((Finset.univ : Finset (Fin g.aa)) : Set (Fin g.aa)).PairwiseDisjoint
    (fun j=>fx g m gsz w p (idx.pt p j)):=by
 intro lv _ lb _ la
 change Disjoint _ _
 rw [Finset.disjoint_left]
 intro u h₁ h₂
 rcases Finset.mem_union.mp h₁ with vR | vz
 ·obtain ⟨c₁,_,vR⟩:=Finset.mem_biUnion.mp vR
  obtain ⟨i₁,_,rfl⟩:=Finset.mem_image.mp vR
  rcases Finset.mem_union.mp h₂ with n8 | oi
  ·obtain ⟨c₂,_,n8⟩:=Finset.mem_biUnion.mp n8
   obtain ⟨i₂,_,heq⟩:=Finset.mem_image.mp n8
   injection heq with nj; injection nj with hx _ _
   exact la (idx.inj p lb lv hx).symm
  ·obtain ⟨c₂,_,oi⟩:=Finset.mem_biUnion.mp oi
   obtain ⟨i₂,_,heq⟩:=Finset.mem_image.mp oi
   injection heq with nj; cases nj
 ·obtain ⟨c₁,_,vz⟩:=Finset.mem_biUnion.mp vz
  obtain ⟨i₁,_,rfl⟩:=Finset.mem_image.mp vz
  rcases Finset.mem_union.mp h₂ with n8 | oi
  ·obtain ⟨c₂,_,n8⟩:=Finset.mem_biUnion.mp n8
   obtain ⟨i₂,_,heq⟩:=Finset.mem_image.mp n8
   injection heq with nj; cases nj
  ·obtain ⟨c₂,_,oi⟩:=Finset.mem_biUnion.mp oi
   obtain ⟨i₂,_,heq⟩:=Finset.mem_image.mp oi
   injection heq with nj; injection nj with hc hy hk _
   have LI:g.bO p (idx.pt p lb) c₂=g.bO p (idx.pt p lv) c₁:=
    Prod.ext hc (Prod.ext hy hk)
   exact la (idx.inj p lb lv (g.gV LI).2).symm
lemma f7 {g:ak} {m gsz w:ℕ}
  (p₀:ℝ) (p:Fin g.t) (x:g.Pt) (T:Finset (ai g m gsz w)):
  a0 p₀ T p x↔a0 p₀ (T∩fx g m gsz w p x) p x:=by
 have hL:∀ c,bc T x c=bc (T∩fx g m gsz w p x) x c:=by
  intro c; ext i
  simp only [bc,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,
   iff_self_and]
  intro _
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
   ⟨c,Finset.mem_univ c,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
 have hG:∀ c,a3 T p x c=a3 (T∩fx g m gsz w p x) p x c:=by
  intro c; ext i
  simp only [a3,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,
   iff_self_and]
  intro _
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
   ⟨c,Finset.mem_univ c,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
 simp only [a0,hL,hG]
lemma iz {g:ak} {m gsz w:ℕ}
  (idx:bW g) {p₀ qH:ℝ} (lq:0≤p₀) (ly:p₀≤1)
  (BA:(g.b:ℝ)*Real.exp (-((m:ℝ)*p₀))+
    (g.b:ℝ)*Real.exp (-((gsz:ℝ)*p₀))≤qH)
  (rH:ℕ):
  af p₀ (fun T:Finset (ai g m gsz w)=>
   ∃ p:Fin g.t,rH≤(Finset.univ.filter fun j:Fin g.aa=>
    a0 p₀ T p (idx.pt p j)).card)≤
   (g.t:ℝ)*(2:ℝ) ^ g.aa*qH ^ rH:=by
 have H3:0≤qH:=le_trans (by positivity) BA
 let μ:=aK (X:=ai g m gsz w) p₀ lq ly
 change μ.au _≤_
 calc μ.au _
   ≤∑ p:Fin g.t,μ.au (fun T=>
       rH≤(Finset.univ.filter fun j:Fin g.aa=>
        a0 p₀ T p (idx.pt p j)).card):=
       aU μ _
  _≤∑ _p:Fin g.t,(2:ℝ) ^ g.aa*qH ^ rH:=by
       refine Finset.sum_le_sum fun p _=>?_
       have h:=a4
        (X:=ai g m gsz w) lq ly Finset.univ
        (fun j=>fx g m gsz w p (idx.pt p j))
        (fun j T=>a0 p₀ T p (idx.pt p j))
        (by simpa using g0 (m:=m) (gsz:=gsz) (w:=w) idx p)
        (fun j _ T=>f7 p₀ p (idx.pt p j) T)
        rH H3 (fun j _=>(eH lq ly p (idx.pt p j)).trans BA)
       simpa [μ] using h
  _=(g.t:ℝ)*(2:ℝ) ^ g.aa*qH ^ rH:=by simp [mul_assoc]
lemma fA {g:ak} {m gsz w:ℕ}
  {p₀:ℝ} (lq:0≤p₀) (ly:p₀≤1) (xD:(g.b:ℝ)*p₀≤1/2)
  (rC:ℕ):
  af p₀ (fun T:Finset (ai g m gsz w)=>
   rC≤(Finset.univ.filter fun pj:Fin g.t×Fin g.aa=>
    ba T pj.1 pj.2).card)≤
   (2:ℝ) ^ (g.t*g.aa)*((1/2:ℝ) ^ w) ^ rC:=by
 let lA:Fin g.t→Fin g.aa→Fin w→Finset (ai g m gsz w):=
  fun p j k=>Finset.univ.image fun c:Fin g.b=>Sum.inr (.priv p j k,c)
 have mY:∀ p j k,
   af p₀ (fun T:Finset (ai g m gsz w)=>ck T p j k)≤
    1/2:=by
  intro p j k
  have h:=cq lq ly (lA p j k)
  have lx:(lA p j k).card=g.b:=by
   rw [Finset.card_image_of_injective]
   ·simp
   ·intro c₁ c₂ heq; injection heq with h'; exact (Prod.mk.inj h').2
  rw [lx] at h
  have xc:(fun T:Finset (ai g m gsz w)=>ck T p j k)=
    (fun T=>∃ x∈lA p j k,x∈T):=by
   funext T; apply propext
   constructor
   ·rintro ⟨c,hc⟩; exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ c),hc⟩
   ·rintro ⟨x,hx,sN⟩; obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hx; exact ⟨c,sN⟩
  rw [xc]
  exact h.trans xD
 have uC:∀ pj:Fin g.t×Fin g.aa,
   af p₀ (fun T:Finset (ai g m gsz w)=>
    ba T pj.1 pj.2)≤(1/2:ℝ) ^ w:=by
  rintro ⟨p,j⟩
  have h:=bt p₀ (Finset.univ:Finset (Fin w))
   (fun k=>lA p j k) (fun k T=>ck T p j k)
   (by
     intro k₁ _ k₂ _ la
     change Disjoint _ _; rw [Finset.disjoint_left]
     intro u h₁ h₂
     obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp h₁
     obtain ⟨c₂,_,heq⟩:=Finset.mem_image.mp h₂
     injection heq with h'
     have wy:=(Prod.mk.inj h').1
     injection wy with _ _ hk
     exact la hk.symm)
   (by
     intro k _ T
     simp only [ck,Finset.mem_inter]
     constructor
     ·rintro ⟨c,hc⟩; exact ⟨c,hc,Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
     ·rintro ⟨c,hc,_⟩; exact ⟨c,hc⟩)
  have xc:(fun T:Finset (ai g m gsz w)=>ba T p j)=
    (fun T=>∀ k∈(Finset.univ:Finset (Fin w)),ck T p j k):=by
   funext T; simp [ba]
  rw [xc,h]
  simpa using e4 Finset.univ
   (fun k=>af p₀ (fun T=>ck T p j k)) (1/2)
   (fun k _=>(aK p₀ lq ly).bD _)
   (fun k _=>mY p j k)
 let zy:Fin g.t×Fin g.aa→Finset (ai g m gsz w):=
  fun pj=>Finset.univ.biUnion fun k:Fin w=>lA pj.1 pj.2 k
 have h:=a4
  (X:=ai g m gsz w) lq ly
  (Finset.univ:Finset (Fin g.t×Fin g.aa))
  zy (fun pj T=>ba T pj.1 pj.2)
  (by
    rintro ⟨p₁,lv⟩ _ ⟨p₂,lb⟩ _ la
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro u h₁ h₂
    obtain ⟨k₁,_,h₁⟩:=Finset.mem_biUnion.mp h₁
    obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp h₁
    obtain ⟨k₂,_,h₂⟩:=Finset.mem_biUnion.mp h₂
    obtain ⟨c₂,_,heq⟩:=Finset.mem_image.mp h₂
    injection heq with h'
    have wy:=(Prod.mk.inj h').1
    injection wy with hp hj _
    exact la (Prod.ext hp.symm hj.symm))
  (by
    rintro ⟨p,j⟩ _ T
    simp only [ba,ck,Finset.mem_inter]
    constructor
    ·intro h k; obtain ⟨c,hc⟩:=h k
     exact ⟨c,hc,Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ k,
      Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
    ·intro h k; obtain ⟨c,hc,_⟩:=h k; exact ⟨c,hc⟩)
  rC (by positivity) (fun pj _=>uC pj)
 simpa [Fintype.card_prod] using h
lemma gr {g:ak} {m gsz w:ℕ}
  {p₀:ℝ} (lq:0≤p₀) (ly:p₀≤1) (xD:(g.b:ℝ)*p₀≤1/2)
  (rS:ℕ):
  af p₀ (fun T:Finset (ai g m gsz w)=>
   rS≤(Finset.univ.filter fun p:Fin g.t=>bd T p).card)≤
   (2:ℝ) ^ g.t*((1/2:ℝ) ^ (g.aa*w)) ^ rS:=by
 let lA:Fin g.t→Fin g.aa×Fin w→Finset (ai g m gsz w):=
  fun p ik=>Finset.univ.image fun c:Fin g.b=>Sum.inr (.sel p ik.1 ik.2,c)
 have mY:∀ p ik,
   af p₀ (fun T:Finset (ai g m gsz w)=>cA T p ik)≤
    1/2:=by
  intro p ik
  have h:=cq lq ly (lA p ik)
  have lx:(lA p ik).card=g.b:=by
   rw [Finset.card_image_of_injective]
   ·simp
   ·intro c₁ c₂ heq; injection heq with h'; exact (Prod.mk.inj h').2
  rw [lx] at h
  have xc:(fun T:Finset (ai g m gsz w)=>cA T p ik)=
    (fun T=>∃ x∈lA p ik,x∈T):=by
   funext T; apply propext
   constructor
   ·rintro ⟨c,hc⟩; exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ c),hc⟩
   ·rintro ⟨x,hx,sN⟩; obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hx; exact ⟨c,sN⟩
  rw [xc]
  exact h.trans xD
 have vm:∀ p:Fin g.t,
   af p₀ (fun T:Finset (ai g m gsz w)=>
    bd T p)≤(1/2:ℝ) ^ (g.aa*w):=by
  intro p
  have h:=bt p₀
   (Finset.univ:Finset (Fin g.aa×Fin w))
   (fun ik=>lA p ik) (fun ik T=>cA T p ik)
   (by
     rintro ⟨i₁,k₁⟩ _ ⟨i₂,k₂⟩ _ la
     change Disjoint _ _; rw [Finset.disjoint_left]
     intro u h₁ h₂
     obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp h₁
     obtain ⟨c₂,_,heq⟩:=Finset.mem_image.mp h₂
     injection heq with h'
     have wy:=(Prod.mk.inj h').1
     injection wy with _ hi hk
     exact la (Prod.ext hi.symm hk.symm))
   (by
     intro ik _ T
     simp only [cA,Finset.mem_inter]
     constructor
     ·rintro ⟨c,hc⟩; exact ⟨c,hc,Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩
     ·rintro ⟨c,hc,_⟩; exact ⟨c,hc⟩)
  have xc:(fun T:Finset (ai g m gsz w)=>bd T p)=
    (fun T=>∀ ik∈(Finset.univ:Finset (Fin g.aa×Fin w)),cA T p ik):=by
   funext T; simp [bd]
  rw [xc,h]
  simpa [Fintype.card_prod] using e4 Finset.univ
   (fun ik=>af p₀ (fun T=>cA T p ik)) (1/2)
   (fun ik _=>(aK p₀ lq ly).bD _)
   (fun ik _=>mY p ik)
 let A9:Fin g.t→Finset (ai g m gsz w):=
  fun p=>Finset.univ.biUnion fun ik:Fin g.aa×Fin w=>lA p ik
 have h:=a4
  (X:=ai g m gsz w) lq ly
  (Finset.univ:Finset (Fin g.t))
  A9 (fun p T=>bd T p)
  (by
    intro p₁ _ p₂ _ la
    change Disjoint _ _; rw [Finset.disjoint_left]
    intro u h₁ h₂
    obtain ⟨JM,_,h₁⟩:=Finset.mem_biUnion.mp h₁
    obtain ⟨c₁,_,rfl⟩:=Finset.mem_image.mp h₁
    obtain ⟨JJ,_,h₂⟩:=Finset.mem_biUnion.mp h₂
    obtain ⟨c₂,_,heq⟩:=Finset.mem_image.mp h₂
    injection heq with h'
    have wy:=(Prod.mk.inj h').1
    injection wy with hp _ _
    exact la hp.symm)
  (by
    intro p _ T
    simp only [bd,cA,Finset.mem_inter]
    constructor
    ·intro h ik; obtain ⟨c,hc⟩:=h ik
     exact ⟨c,hc,Finset.mem_biUnion.mpr ⟨ik,Finset.mem_univ ik,
      Finset.mem_image_of_mem _ (Finset.mem_univ c)⟩⟩
    ·intro h ik; obtain ⟨c,hc,_⟩:=h ik; exact ⟨c,hc⟩)
  rS (by positivity) (fun p _=>vm p)
 simpa using h
lemma fb {g:ak} {m gsz w:ℕ}
  (hm:0< m) (zf:0<gsz)
  (F:SimpleGraph (aq g.b m (fun _=>gsz)))
  (idx:bW g) {p qF:ℝ} (lq:0<p) (ly:p≤1)
  (BD:af p (bR F)≤qF)
  (nd:(g.b:ℝ)*Real.exp (-((m:ℝ)*p)/8)+
    (g.b:ℝ)*Real.exp (-((gsz:ℝ)*p)/8)≤1/2)
  (T:Finset (ai g m gsz w)) (rB:ℕ):
  (ag.pi (fun _:Fin g.t×Fin g.aa=>
    ag.uniform (av g.b m (fun _=>gsz)))).au
    (fun ω=>rB≤(Finset.univ.filter fun pj:Fin g.t×Fin g.aa=>
      bV F (p/16) T pj.1 (idx.pt pj.1 pj.2) (ω pj)).card)≤
    (2:ℝ) ^ (g.t*g.aa)*(2*qF) ^ rB:=by
 have Go:0≤qF:=le_trans ((aK p lq.le ly).bD _) BD
 have N6:(0:ℝ)<(m:ℝ):=Nat.cast_pos.mpr hm
 have DR:(0:ℝ)<(gsz:ℝ):=Nat.cast_pos.mpr zf
 have h:=cN
  (fun _:Fin g.t×Fin g.aa=>ag.uniform (av g.b m (fun _=>gsz)))
  (Finset.univ:Finset (Fin g.t×Fin g.aa))
  (fun pj σ=>bV F (p/16) T pj.1 (idx.pt pj.1 pj.2) σ)
  rB (q:=2*qF) (by positivity) ?_
 ·simpa [Fintype.card_prod] using h
 ·rintro ⟨q,j⟩ _
  let wW:=ag.uniform (av g.b m (fun _=>gsz))
  by_cases Gi:a0 (p/16) T q (idx.pt q j)
  ·have h0:wW.au (fun σ=>bV F (p/16) T q (idx.pt q j) σ)≤0:=by
    refine (wW.aO (Q:=fun _=>False) fun σ hσ=>hσ.1 Gi).trans_eq ?_
    exact gu wW
   linarith
  ·have hL:∀ c:Fin g.b,((bc T (idx.pt q j) c).card:ℝ)<(m:ℝ)*p/2:=by
    intro c
    have hnot:¬ (4*((m:ℝ)*(p/16))≤((bc T (idx.pt q j) c).card:ℝ)):=
     fun hc=>Gi (Or.inl ⟨c,hc⟩)
    have l8:((bc T (idx.pt q j) c).card:ℝ)<4*((m:ℝ)*(p/16)):=
     lt_of_not_ge hnot
    have Bo:0<(m:ℝ)*p:=mul_pos N6 lq
    linarith
   have hG:∀ c:Fin g.b,
     ((a3 T q (idx.pt q j) c).card:ℝ)<(gsz:ℝ)*p/2:=by
    intro c
    have hnot:¬ (4*((gsz:ℝ)*(p/16))≤
      ((a3 T q (idx.pt q j) c).card:ℝ)):=
     fun hc=>Gi (Or.inr ⟨c,hc⟩)
    have l8:((a3 T q (idx.pt q j) c).card:ℝ)<4*((gsz:ℝ)*(p/16)):=
     lt_of_not_ge hnot
    have Ou:0<(gsz:ℝ)*p:=mul_pos DR lq
    linarith
   have hb:=dD F lq.le ly
    (bc T (idx.pt q j)) (a3 T q (idx.pt q j))
    hL hG (by simpa [Finset.sum_const,nsmul_eq_mul] using nd)
   exact (wW.aO fun σ hσ=>hσ.2).trans (hb.trans (by linarith))
def b7 {g:ak} {m gsz:ℕ} (idx:bW g)
  (ω:Fin g.t×Fin g.aa→av g.b m (fun _=>gsz))
  (p:Fin g.t) (x:g.Pt):av g.b m (fun _=>gsz):=
 if hx:g.isBlock p x then
  ω (p,Classical.choose (idx.surj p x hx))
 else
  ⟨fun _=>1,fun _=>1⟩
lemma h7 {g:ak} {m gsz:ℕ} (idx:bW g)
  (ω:Fin g.t×Fin g.aa→av g.b m (fun _=>gsz))
  (p:Fin g.t) (j:Fin g.aa):
  b7 idx ω p (idx.pt p j)=ω (p,j):=by
 have hx:g.isBlock p (idx.pt p j):=idx.isBlock p j
 simp only [b7,hx,↓reduceDIte]
 have heq:Classical.choose (idx.surj p (idx.pt p j) hx)=j:=
  idx.inj p _ j (Classical.choose_spec (idx.surj p (idx.pt p j) hx))
 rw [heq]
lemma fK {g:ak} {m gsz w:ℕ}
  (ht:0<g.t) (hm:0< m) (zf:0<gsz)
  {F:SimpleGraph (aq g.b m (fun _=>gsz))} (hF:aD F)
  (idx:bW g) (k7:SimpleGraph (Fin g.aa))
  {Da p qH qF:ℝ} (OJ:0<Da) (nZ:cw k7 Da)
  (lq:0<p) (ly:p≤1) (xD:(g.b:ℝ)*(p/16)≤1/2)
  (BA:(g.b:ℝ)*Real.exp (-((m:ℝ)*(p/16)))+
    (g.b:ℝ)*Real.exp (-((gsz:ℝ)*(p/16)))≤qH)
  (BD:af p (bR F)≤qF)
  (nd:(g.b:ℝ)*Real.exp (-((m:ℝ)*p)/8)+
    (g.b:ℝ)*Real.exp (-((gsz:ℝ)*p)/8)≤1/2):
  ∃ π:Fin g.t→ g.Pt→av g.b m (fun _=>gsz),
   af (p/16) (bR (bn (w:=w) F π idx k7))≤
    (g.t:ℝ)*(2:ℝ) ^ g.aa*qH ^ ⌈Da/4⌉₊+
    (2:ℝ) ^ (g.t*g.aa)*((1/2:ℝ) ^ w) ^ ⌈(g.t:ℝ)*Da/16⌉₊+
    (2:ℝ) ^ g.t*((1/2:ℝ) ^ (g.aa*w)) ^ ⌈(g.t:ℝ)/4⌉₊+
    (2:ℝ) ^ (g.t*g.aa)*(2*qF) ^ ⌈(g.t:ℝ)*Da/16⌉₊:=by
 have pe:0≤p/16:=by linarith
 have pG:p/16≤1:=by linarith
 have Go:0≤qF:=le_trans ((aK p lq.le ly).bD _) BD
 let rH:=⌈Da/4⌉₊
 let rC:=⌈(g.t:ℝ)*Da/16⌉₊
 let rS:=⌈(g.t:ℝ)/4⌉₊
 let V:=ai g m gsz w
 let Ω:=Fin g.t×Fin g.aa→av g.b m (fun _=>gsz)
 let μ:ag Ω:=ag.pi fun _=>ag.uniform (av g.b m (fun _=>gsz))
 let ν:ag (Finset V):=aK (X:=V) (p/16) pe pG
 let E1:Finset V→Prop:=fun T=>
  ∃ q:Fin g.t,rH≤(Finset.univ.filter fun j:Fin g.aa=>
   a0 (p/16) T q (idx.pt q j)).card
 let E2:Finset V→Prop:=fun T=>
  rC≤(Finset.univ.filter fun pj:Fin g.t×Fin g.aa=>
   ba T pj.1 pj.2).card
 let E3:Finset V→Prop:=fun T=>
  rS≤(Finset.univ.filter fun q:Fin g.t=>bd T q).card
 let ta:Finset V→Prop:=fun T=>(E1 T∨E2 T)∨E3 T
 have GG:ν.au ta≤
   (g.t:ℝ)*(2:ℝ) ^ g.aa*qH ^ rH+
   (2:ℝ) ^ (g.t*g.aa)*((1/2:ℝ) ^ w) ^ rC+
   (2:ℝ) ^ g.t*((1/2:ℝ) ^ (g.aa*w)) ^ rS:=by
  refine (cZ ν (fun T=>E1 T∨E2 T) E3).trans ?_
  refine add_le_add ((cZ ν E1 E2).trans ?_) ?_
  ·exact add_le_add (iz idx pe pG BA rH)
    (fA pe pG xD rC)
  ·exact gr pe pG xD rS
 have C3:∀ T:Finset V,¬ ta T→
   μ.au (fun ω=>bR (bn (w:=w) F (b7 idx ω) idx k7) T)≤
    (2:ℝ) ^ (g.t*g.aa)*(2*qF) ^ rC:=by
  intro T uY
  have Kt:¬ E1 T:=fun h=>uY (Or.inl (Or.inl h))
  have KZ:¬ E2 T:=fun h=>uY (Or.inl (Or.inr h))
  have NL:¬ E3 T:=fun h=>uY (Or.inr h)
  refine (μ.aO fun ω uk=>?_).trans
   (fb hm zf F idx lq ly BD nd T rC)
  by_contra Mr
  have ME:((Finset.univ.filter fun pj:Fin g.t×Fin g.aa=>
    bV F (p/16) T pj.1 (idx.pt pj.1 pj.2) (ω pj)).card:ℝ)<
    (g.t:ℝ)*Da/16:=Nat.lt_ceil.mp (lt_of_not_ge Mr)
  have Mn:((Finset.univ.filter fun pj:Fin g.t×Fin g.aa=>
    ba T pj.1 pj.2).card:ℝ)<(g.t:ℝ)*Da/16:=
   Nat.lt_ceil.mp (lt_of_not_ge KZ)
  have Gk:((Finset.univ.filter fun q:Fin g.t=>bd T q).card:ℝ)<
    (g.t:ℝ)/4:=Nat.lt_ceil.mp (lt_of_not_ge NL)
  have Gh:((Finset.univ.filter fun q:Fin g.t=>
    Da/4≤((Finset.univ.filter fun j:Fin g.aa=>
     bV F (p/16) T q (idx.pt q j) (ω (q,j))).card:ℝ)).card:ℝ)<
    (g.t:ℝ)/4:=by
   refine cW _ (by linarith) ?_
   rw [← Nat.cast_sum,← dw]
   linarith
  have Kf:((Finset.univ.filter fun q:Fin g.t=>
    Da/4≤((Finset.univ.filter fun j:Fin g.aa=>
     ba T q j).card:ℝ)).card:ℝ)<(g.t:ℝ)/4:=by
   refine cW _ (by linarith) ?_
   rw [← Nat.cast_sum,← dw]
   linarith
  obtain ⟨lz,tl,M8,NZ⟩:=el ht Gh Kf Gk
  have uP:¬ bd T lz:=fun h=>
   NZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  simp only [bd,not_forall] at uP
  obtain ⟨⟨i₀,k₀⟩,zH⟩:=uP
  have xG:∀ c:Fin g.b,(Sum.inr (.sel lz i₀ k₀,c):V)∉T:=fun c hc=>
   zH ⟨c,hc⟩
  let Hp:Finset (Fin g.aa):=
   Finset.univ.filter fun j=>a0 (p/16) T lz (idx.pt lz j)
  let Np:Finset (Fin g.aa):=
   Finset.univ.filter fun j=>bV F (p/16) T lz (idx.pt lz j) (ω (lz,j))
  let Cp:Finset (Fin g.aa):=
   Finset.univ.filter fun j=>ba T lz j
  have GQ:(Hp.card:ℝ)<Da/4:=
   Nat.lt_ceil.mp (lt_of_not_ge fun h=>Kt ⟨lz,h⟩)
  have HG:(Np.card:ℝ)<Da/4:=
   lt_of_not_ge fun h=>tl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have GK:(Cp.card:ℝ)<Da/4:=
   lt_of_not_ge fun h=>M8 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  let U:Finset (Fin g.aa):=Hp∪(Np∪Cp)
  have CK:(U.card:ℝ)<Da:=by
   have hc:U.card≤Hp.card+(Np.card+Cp.card):=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
   have Ky:=Nat.cast_le (α:=ℝ).mpr hc
   push_cast at Ky
   linarith
  have r5:¬ bR k7 U:=fun h=>lt_asymm (nZ U h) CK
  simp only [bR,not_forall] at r5
  obtain ⟨J,hJ,y3⟩:=r5
  have pl:∀ j∈J,j∉U:=fun j wG Mb=>y3 ⟨j,wG,Mb⟩
  have uF:∀ j∈J,∃ k:Fin w,∀ c:Fin g.b,(Sum.inr (.priv lz j k,c):V)∉T:=by
   intro j wG
   have Kz:¬ ba T lz j:=fun hc=>
    pl j wG (Finset.mem_union_right _ (Finset.mem_union_right _
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)))
   simp only [ba,not_forall] at Kz
   obtain ⟨k,hk⟩:=Kz
   exact ⟨k,fun c hc=>hk ⟨c,hc⟩⟩
  have x3:∀ j∈J,∃ M:Finset (aq g.b m (fun _=>gsz)),
    eM F M∧∀ u∈M,
     (Sum.inl (g.aw lz (idx.pt lz j)
       (b7 idx ω lz (idx.pt lz j)) u):V)∉T:=by
   intro j wG
   have L7:¬ a0 (p/16) T lz (idx.pt lz j):=fun hc=>
    pl j wG (Finset.mem_union_left _
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩))
   have LV:¬ bV F (p/16) T lz (idx.pt lz j) (ω (lz,j)):=fun hc=>
    pl j wG (Finset.mem_union_right _ (Finset.mem_union_left _
     (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)))
   have G3:¬ bR F (aX (ω (lz,j))
     (bc T (idx.pt lz j)) (a3 T lz (idx.pt lz j))):=
    fun h=>LV ⟨L7,h⟩
   let qm:Finset (g.al m (fun _=>gsz)):=
    Finset.univ.filter fun v=>(Sum.inl v:V)∈T
   have Kd:=cH g lz (idx.pt lz j) (ω (lz,j)) qm
   have EN:(fun c=>Finset.univ.filter fun i=>
      ak.al.leaf (idx.pt lz j) c i∈qm)=
     bc T (idx.pt lz j):=by
    funext c; ext i; simp [qm,bc]
   have CD:(fun c=>Finset.univ.filter fun i=>
      ak.al.guard c (g.a9 lz (idx.pt lz j) c)
       (g.cY lz (idx.pt lz j)) i∈qm)=
     a3 T lz (idx.pt lz j):=by
    funext c; ext i; simp [qm,a3]
   rw [EN,CD] at Kd
   rw [← Kd] at G3
   simp only [bR,not_forall] at G3
   obtain ⟨M,zr,Aq⟩:=G3
   refine ⟨M,zr,fun u vY tL=>?_⟩
   rw [h7] at tL
   exact Aq ⟨u,vY,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,tL⟩⟩⟩
  obtain ⟨S,rE,ps⟩:=dQ hF (b7 idx ω)
   idx k7 T lz i₀ k₀ xG J hJ uF x3
  obtain ⟨v,nD,vT⟩:=uk S rE
  exact Finset.disjoint_left.mp ps nD vT
 obtain ⟨ω,zQ⟩:=ef μ ν
  (fun ω T=>bR (bn (w:=w) F (b7 idx ω) idx k7) T)
  ta (by positivity) GG C3
 exact ⟨b7 idx ω,zQ⟩
end
end aL
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
def dO (r K dM:ℕ) (L:Fin r→Finset (Fin K)):Prop:=
 (∀ i,(L i).card=16)∧
 ∀ A:Finset (Fin r),A.card≤dM→
  ∀ P:Fin r→Finset (Fin K),
   (∀ i∈A,P i⊆L i∧8≤(P i).card)→
   ∃ f:Fin r→Fin K,
    (∀ i∈A,f i∈P i)∧
    (∀ i∈A,∀ j∈A,f i=f j→i=j)
lemma ew (K t:ℕ) (hK:16≤K):
  ((Nat.choose t 8 * Nat.choose (K - 8) 8 : ℕ) : ℝ) / (Nat.choose K 16 : ℝ) =
    (Nat.choose 16 8:ℝ)*((t.descFactorial 8:ℝ)/(K.descFactorial 8:ℝ)):=by
 have t5:(0:ℝ)<(Nat.choose K 16:ℝ):=by exact_mod_cast Nat.choose_pos hK
 have yo:(0:ℝ)<(K.descFactorial 8:ℝ):=by
  exact_mod_cast Nat.descFactorial_pos.mpr (by omega:8≤K)
 have Hk:K.descFactorial 16=K.descFactorial 8*(K-8).descFactorial 8:=by
  have h1:K.descFactorial 16*(K-16).factorial=K.factorial:=by
   rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm (Nat.factorial 16)]
   exact Nat.choose_mul_factorial_mul_factorial hK
  have h2:K.descFactorial 8*(K-8).factorial=K.factorial:=by
   rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm (Nat.factorial 8)]
   exact Nat.choose_mul_factorial_mul_factorial (by omega:8≤K)
  have h3:(K-8).descFactorial 8*(K-16).factorial=(K-8).factorial:=by
   rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm (Nat.factorial 8)]
   have:=Nat.choose_mul_factorial_mul_factorial (show 8≤K-8 by omega)
   rwa [show K-8-8=K-16 by omega] at this
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (K-16))
  rw [h1,mul_assoc,h3,h2]
 let f8:=Nat.factorial 8
 let Fv:=Nat.factorial 16
 have Lb:f8*Nat.choose t 8=t.descFactorial 8:=
  (Nat.descFactorial_eq_factorial_mul_choose t 8).symm
 have IX:f8*Nat.choose (K-8) 8=(K-8).descFactorial 8:=
  (Nat.descFactorial_eq_factorial_mul_choose (K-8) 8).symm
 have B6:Fv*Nat.choose K 16=K.descFactorial 16:=
  (Nat.descFactorial_eq_factorial_mul_choose K 16).symm
 have G7:Nat.choose 16 8*f8*f8=Fv:=by
  simpa [f8,Fv] using Nat.choose_mul_factorial_mul_factorial (show 8≤16 by decide)
 have m0:Nat.choose t 8*Nat.choose (K-8) 8*K.descFactorial 8*(f8*f8)=
   Nat.choose 16 8*t.descFactorial 8*Nat.choose K 16*(f8*f8):=by
  calc Nat.choose t 8*Nat.choose (K-8) 8*K.descFactorial 8*(f8*f8)
    =(f8*Nat.choose t 8)*(f8*Nat.choose (K-8) 8)*K.descFactorial 8:=by ring
   _=t.descFactorial 8*(K-8).descFactorial 8*K.descFactorial 8:=by rw [Lb,IX]
   _=t.descFactorial 8*K.descFactorial 16:=by rw [Hk]; ring
   _=t.descFactorial 8*(Fv*Nat.choose K 16):=by rw [B6]
   _=t.descFactorial 8*((Nat.choose 16 8*f8*f8)*Nat.choose K 16):=by rw [G7]
   _=Nat.choose 16 8*t.descFactorial 8*Nat.choose K 16*(f8*f8):=by ring
 have Dq:Nat.choose t 8*Nat.choose (K-8) 8*K.descFactorial 8=
   Nat.choose 16 8*t.descFactorial 8*Nat.choose K 16:=
  Nat.eq_of_mul_eq_mul_right (by positivity) m0
 rw [mul_div_assoc',div_eq_div_iff t5.ne' yo.ne']
 exact_mod_cast Dq
lemma gK {K:ℕ} (hK:16≤K)
  [Nonempty {T:Finset (Fin K) // T.card=16}]
  (U:Finset (Fin K)):
  (ag.uniform {T:Finset (Fin K) // T.card=16}).au
    (fun T=>8≤(T.1∩U).card)≤
    (2:ℝ) ^ 16*((U.card:ℝ)/(K:ℝ)) ^ 8:=by
 rw [ag.fY]
 let qT:Finset (Finset (Fin K)):=Finset.univ.powersetCard 16
 have rl:Fintype.card {T:Finset (Fin K) // T.card=16}=Nat.choose K 16:=by
  have h1:Fintype.card {T:Finset (Fin K) // T.card=16}=qT.card:=by
   rw [Fintype.card_of_subtype qT]
   intro T; simp [qT,Finset.mem_powersetCard]
  rw [h1,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
 have tp:(Finset.univ.filter fun T:{T:Finset (Fin K) // T.card=16}=>
    8≤(T.1∩U).card).card=
   (qT.filter fun T=>8≤(T∩U).card).card:=by
  refine Finset.card_bij (fun T _=>T.1) ?_ ?_ ?_
  ·intro T hT
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,qT,Finset.mem_powersetCard] at hT ⊢
   exact ⟨⟨Finset.subset_univ _,T.2⟩,hT⟩
  ·intro a _ b _ hab; exact Subtype.ext hab
  ·intro T hT
   simp only [Finset.mem_filter,qT,Finset.mem_powersetCard] at hT
   exact ⟨⟨T,hT.1.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT.2⟩,rfl⟩
 have k8:(qT.filter fun T=>8≤(T∩U).card)⊆
   (U.powersetCard 8).biUnion (fun Q=>qT.filter fun T=>Q⊆T):=by
  intro T hT
  simp only [Finset.mem_filter] at hT
  obtain ⟨Q,yX,Ap⟩:=Finset.exists_subset_card_eq hT.2
  refine Finset.mem_biUnion.mpr ⟨Q,?_,?_⟩
  ·exact Finset.mem_powersetCard.mpr ⟨yX.trans Finset.inter_subset_right,Ap⟩
  ·exact Finset.mem_filter.mpr ⟨hT.1,yX.trans Finset.inter_subset_left⟩
 have Ag:(qT.filter fun T=>8≤(T∩U).card).card≤
   Nat.choose U.card 8*Nat.choose (K-8) 8:=by
  calc (qT.filter fun T => 8 ≤ (T ∩ U).card).card
    ≤ ((U.powersetCard 8).biUnion (fun Q => qT.filter fun T => Q ⊆ T)).card :=
        Finset.card_le_card k8
   _≤∑ Q∈U.powersetCard 8,(qT.filter fun T=>Q⊆T).card:=Finset.card_biUnion_le
   _=∑ _Q∈U.powersetCard 8,Nat.choose (K-8) 8:=by
        apply Finset.sum_congr rfl
        intro Q hQ
        have Nw:Q.card=8:=(Finset.mem_powersetCard.mp hQ).2
        have:=bT 16 Q
        simpa [qT,Nw,Fintype.card_fin] using this
   _=Nat.choose U.card 8*Nat.choose (K-8) 8:=by
        rw [Finset.sum_const,Finset.card_powersetCard,smul_eq_mul]
 have lD:(0:ℝ)<(Nat.choose K 16:ℝ):=by exact_mod_cast Nat.choose_pos hK
 rw [rl]
 suffices hs:((qT.filter fun T=>8≤(T∩U).card).card:ℝ)/(Nat.choose K 16:ℝ)≤
   (2:ℝ) ^ 16*((U.card:ℝ)/(K:ℝ)) ^ 8 by
  exact le_trans (le_of_eq (by congr 2; convert tp)) hs
 calc ((qT.filter fun T => 8 ≤ (T ∩ U).card).card : ℝ) / (Nat.choose K 16 : ℝ)
   ≤ ((Nat.choose U.card 8 * Nat.choose (K - 8) 8 : ℕ) : ℝ) / (Nat.choose K 16 : ℝ) :=
       div_le_div_of_nonneg_right (by exact_mod_cast Ag) lD.le
  _ = (Nat.choose 16 8 : ℝ) * ((U.card.descFactorial 8 : ℝ) / (K.descFactorial 8 : ℝ)) :=
       ew K U.card hK
  _ ≤ (2 : ℝ) ^ 16 * ((U.card : ℝ) / (K : ℝ)) ^ 8 := by
       apply mul_le_mul (choose_le_two_pow 16 8)
        (cG U.card K 8 (by simpa using Finset.card_le_univ U) (by omega))
        (by positivity) (by positivity)
lemma gY (n:ℕ):
  ∑ k∈Finset.range n,(1/4:ℝ) ^ (k+1)≤(1/3:ℝ):=by
 suffices h:∑ k∈Finset.range n,(1/4:ℝ) ^ (k+1)=(1/3:ℝ)*(1-(1/4:ℝ) ^ n) by
  rw [h]
  have:(0:ℝ)≤(1/4:ℝ) ^ n:=by positivity
  linarith
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [Finset.sum_range_succ,ih]; ring
lemma iV (r K dM : ℕ)
  (hK:16≤K) (LX:dM<K)
  (uW:(Real.exp 2)*2 ^ 16*(r:ℝ)/(K:ℝ)*
    ((dM:ℝ)/(K:ℝ)) ^ 6≤(1/4:ℝ)):
  ∃ L:Fin r→Finset (Fin K),dO r K dM L:=by
 let Cf:={T:Finset (Fin K) // T.card=16}
 obtain ⟨lr,_,z3⟩:=Finset.exists_subset_card_eq
  (s:=(Finset.univ:Finset (Fin K))) (by simpa using hK)
 have:Nonempty Cf:=⟨⟨lr,z3⟩⟩
 let EM:ag Cf:=ag.uniform Cf
 let μ:ag (Fin r→Cf):=ag.pi (fun _=>EM)
 let ta:(Fin r→Cf)→Prop:=fun L=>
  ∃ t∈Finset.range dM,
   ∃ B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
    ∃ U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
     ∀ i∈B,8≤((L i).1∩U).card
 have nP:(0:ℝ)<(K:ℝ):=by exact_mod_cast (show 0<K by omega)
 have AK:∀ t∈Finset.range dM,
   μ.au (fun L=>
    ∃ B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
     ∃ U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
      ∀ i∈B,8≤((L i).1∩U).card)≤(1/4:ℝ) ^ (t+1):=by
  intro t ht
  have ui:t+1≤dM:=Nat.succ_le_of_lt (Finset.mem_range.mp ht)
  have JO:(0:ℝ)<((t+1:ℕ):ℝ):=by positivity
  let lj:ℝ:=(2:ℝ) ^ 16*(((t+1:ℕ):ℝ)/(K:ℝ)) ^ 8
  have oh:μ.au (fun L=>
    ∃ B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
     ∃ U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
      ∀ i∈B,8≤((L i).1∩U).card)≤
    ∑ B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
     ∑ U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
      μ.au (fun L=>∀ i∈B,8≤((L i).1∩U).card):=by
   refine (ax μ _ _).trans ?_
   exact Finset.sum_le_sum fun B _=>ax μ _ _
  have DT:∀ B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
    ∀ U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
     μ.au (fun L=>∀ i∈B,8≤((L i).1∩U).card)≤lj ^ (t+1):=by
   intro B hB U hU
   have NY:B.card=t+1:=(Finset.mem_powersetCard.mp hB).2
   have Hc:U.card=t+1:=(Finset.mem_powersetCard.mp hU).2
   have Dn:=bh (fun _:Fin r=>EM) B
    (fun _ T=>8≤(T.1∩U).card)
   refine (le_of_eq (by convert Dn)).trans ?_
   calc ∏ _i∈B,EM.au (fun T=>8≤(T.1∩U).card)
     =(EM.au (fun T=>8≤(T.1∩U).card)) ^ B.card:=Finset.prod_const _
    _≤lj ^ B.card:=pow_le_pow_left₀ (EM.bD _)
         (by simpa [lj,Hc] using gK hK U) _
    _=∏ _i∈B,lj:=(Finset.prod_const _).symm
    _=lj ^ (t+1):=by rw [Finset.prod_const,NY]
  have hsum:∑ B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
     ∑ U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
      μ.au (fun L=>∀ i∈B,8≤((L i).1∩U).card)≤
    (Nat.choose r (t+1):ℝ)*(Nat.choose K (t+1):ℝ)*lj ^ (t+1):=by
   calc _≤∑ _B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
         ∑ _U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
          lj ^ (t+1):=
         Finset.sum_le_sum fun B hB=>Finset.sum_le_sum fun U hU=>DT B hB U hU
    _ = (Nat.choose r (t + 1) : ℝ) * (Nat.choose K (t + 1) : ℝ) * lj ^ (t + 1) := by
         simp [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,mul_assoc]
  have Gu:=cX r (t+1) (Nat.succ_pos t)
  have F9:=cX K (t+1) (Nat.succ_pos t)
  have mG:(Real.exp 1*(r:ℝ)/((t+1:ℕ):ℝ))*
     (Real.exp 1*(K:ℝ)/((t+1:ℕ):ℝ))*lj≤1/4:=by
   have heq:(Real.exp 1*(r:ℝ)/((t+1:ℕ):ℝ))*
      (Real.exp 1*(K:ℝ)/((t+1:ℕ):ℝ))*lj=
     (Real.exp 2)*2 ^ 16*(r:ℝ)/(K:ℝ)*
       (((t+1:ℕ):ℝ)/(K:ℝ)) ^ 6:=by
    have yF:Real.exp 1*Real.exp 1=Real.exp 2:=by
     rw [← Real.exp_add]; norm_num
    simp only [lj]
    field_simp
    rw [← yF]; ring
   rw [heq]
   have Ia:(((t+1:ℕ):ℝ)/(K:ℝ))≤((dM:ℝ)/(K:ℝ)):=
    div_le_div_of_nonneg_right (by exact_mod_cast ui) nP.le
   calc (Real.exp 2) * 2 ^ 16 * (r : ℝ) / (K : ℝ) *
          (((t+1:ℕ):ℝ)/(K:ℝ)) ^ 6
     ≤(Real.exp 2)*2 ^ 16*(r:ℝ)/(K:ℝ)*
         ((dM:ℝ)/(K:ℝ)) ^ 6:=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) Ia 6) (by positivity)
    _≤1/4:=uW
  calc μ.au _≤(Nat.choose r (t+1):ℝ)*(Nat.choose K (t+1):ℝ)*lj ^ (t+1):=
        oh.trans hsum
   _ ≤ (Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) ^ (t + 1) *
         (Real.exp 1*(K:ℝ)/((t+1:ℕ):ℝ)) ^ (t+1)*lj ^ (t+1):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul Gu F9 (by positivity) (by positivity)
   _ = ((Real.exp 1 * (r : ℝ) / ((t + 1 : ℕ) : ℝ)) *
         (Real.exp 1*(K:ℝ)/((t+1:ℕ):ℝ))*lj) ^ (t+1):=by
        rw [← mul_pow,← mul_pow]
   _≤(1/4:ℝ) ^ (t+1):=pow_le_pow_left₀ (by positivity) mG (t+1)
 have l8:μ.au ta<1:=by
  calc μ.au ta
    ≤∑ t∈Finset.range dM,μ.au (fun L=>
        ∃ B∈(Finset.univ:Finset (Fin r)).powersetCard (t+1),
         ∃ U∈(Finset.univ:Finset (Fin K)).powersetCard (t+1),
          ∀ i∈B,8≤((L i).1∩U).card):=ax μ _ _
   _≤∑ t∈Finset.range dM,(1/4:ℝ) ^ (t+1):=Finset.sum_le_sum AK
   _≤1/3:=gY dM
   _<1:=by norm_num
 obtain ⟨L,hL⟩:=aT μ l8
 refine ⟨fun i=>(L i).1,fun i=>(L i).2,?_⟩
 intro A Jh P hP
 have l2:∀ B⊆A,B.card≤(B.biUnion P).card:=by
  intro B JR
  by_contra hB
  push Not at hB
  have MZ:1≤B.card:=by omega
  have N8:B.card≤A.card:=Finset.card_le_card JR
  obtain ⟨t,ht⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:B.card≠0)
  have ui:t<dM:=by omega
  have Hn:(B.biUnion P).card≤t+1:=by omega
  have HW:t+1≤Fintype.card (Fin K):=by rw [Fintype.card_fin]; omega
  obtain ⟨U,Mj,Hc⟩:=Finset.exists_superset_card_eq Hn HW
  apply hL
  refine ⟨t,Finset.mem_range.mpr ui,B,
   Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,ht⟩,
   U,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Hc⟩,?_⟩
  intro i Kp
  have Ji:=JR Kp
  have k8:P i⊆(L i).1∩U:=Finset.subset_inter (hP i Ji).1
   ((Finset.subset_biUnion_of_mem P Kp).trans Mj)
  exact (hP i Ji).2.trans (Finset.card_le_card k8)
 obtain ⟨f,qI,CJ⟩:=
  (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i:{i // i∈A}=>P i.1)).mp <| by
    intro s
    have k8:s.image Subtype.val⊆A:=fun x hx=>by
     obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx; exact i.2
    have hle:=l2 (s.image Subtype.val) k8
    rw [Finset.card_image_of_injective s Subtype.val_injective] at hle
    refine hle.trans_eq (congrArg Finset.card ?_)
    ext x; simp
 refine ⟨fun i=>if hi:i∈A then f ⟨i,hi⟩ else ⟨0,by omega⟩,?_,?_⟩
 ·intro i hi; simp [hi,CJ ⟨i,hi⟩]
 ·intro i hi j hj hij
  simp only [hi,hj,↓reduceDIte] at hij
  exact congrArg Subtype.val (qI hij)
end aL
end
section
namespace aL
open scoped BigOperators
structure aj where
 D:ℕ
 h:ℕ
 R:ℕ
 hD:0<D
 hR:0<R
 K:ℕ→ℕ
 w:ℕ→ℕ
namespace aj
def m (F:aj):ℕ:=F.R*F.D ^ F.h
def r (F:aj) (j:ℕ):ℕ:=F.R*F.D ^ (F.h-j)
lemma m_pos (F:aj):0<F.m:=
 Nat.mul_pos F.hR (pow_pos F.hD F.h)
lemma r_pos (F:aj) (j:ℕ):0<F.r j:=
 Nat.mul_pos F.hR (pow_pos F.hD (F.h-j))
lemma r_zero (F:aj):F.r 0=F.m:=rfl
lemma kH (F:aj):F.r F.h=F.R:=by simp [r]
lemma c5 (F:aj) {j:ℕ} (hj:j≤F.h):F.r j*F.D ^ j=F.m:=by
 simp only [r,m,mul_assoc,← pow_add,Nat.sub_add_cancel hj]
lemma jW (F:aj) {j k:ℕ} (Oz:j≤k) (yP:k≤F.h):
  F.r j=F.r k*F.D ^ (k-j):=by
 simp only [r,mul_assoc,← pow_add,show F.h-k+(k-j)=F.h-j by omega]
lemma fu (h:ℕ) (f:ℕ→ℕ):
  (∑ j:Fin h,f (j.val+1))=∑ j∈Finset.Icc 1 h,f j:=by
 refine Finset.sum_bij (fun (j:Fin h) _=>j.val+1) ?_ ?_ ?_ ?_
 ·intro j _; exact Finset.mem_Icc.mpr ⟨by omega,j.isLt⟩
 ·intro a _ b _ hab; exact Fin.ext (by omega)
 ·intro y hy
  obtain ⟨OL,Ol⟩:=Finset.mem_Icc.mp hy
  exact ⟨⟨y-1,by omega⟩,Finset.mem_univ _,by dsimp; omega⟩
 ·intro _ _; rfl
def fL (F:aj):ℕ:=
 16*∑ j∈Finset.Icc 1 F.h,F.r j*F.w j
def bj {b:ℕ} {z:ℝ} (P:aP b z):aj where
 D:=b ^ 6
 h:=P.h
 R:=P.R
 hD:=pow_pos (lt_of_lt_of_le (by norm_num) P.hb) 6
 hR:=P.kn
 K:=P.K
 w:=P.w
@[simp] lemma kR {b:ℕ} {z:ℝ} (P:aP b z):(bj P).D=b ^ 6:=rfl
@[simp] lemma kO {b:ℕ} {z:ℝ} (P:aP b z):(bj P).h=P.h:=rfl
@[simp] lemma kT {b:ℕ} {z:ℝ} (P:aP b z):(bj P).R=P.R:=rfl
@[simp] lemma kL {b:ℕ} {z:ℝ} (P:aP b z):(bj P).m=P.m:=rfl
@[simp] lemma kS {b : ℕ} {z : ℝ} (P : aP b z) (j : ℕ) :
  (bj P).r j=P.r j:=rfl
@[simp] lemma kQ {b : ℕ} {z : ℝ} (P : aP b z) (j : ℕ) :
  (bj P).K j=P.K j:=rfl
@[simp] lemma kK {b : ℕ} {z : ℝ} (P : aP b z) (j : ℕ) :
  (bj P).w j=P.w j:=rfl
@[simp] lemma kg {b : ℕ} {z : ℝ} (P : aP b z) :
  (bj P).fL=P.g:=rfl
end aj
abbrev aE (F:aj):=(j:Fin (F.h+1))×Fin (F.r j.val)
def bx (F:aj) (ao:Fin F.m):aE F:=
 ⟨⟨0,Nat.succ_pos _⟩,ao⟩
def bf (F:aj) (j:Fin F.h) (x:Fin (F.r (j.val+1))):aE F:=
 ⟨⟨j.val+1,Nat.succ_lt_succ j.isLt⟩,x⟩
def kV (F:aj) (v:aE F) (k:ℕ) (FH:v.1.val≤k) (yP:k≤F.h):
  aE F:=
 ⟨⟨k, Nat.lt_succ_of_le yP⟩,
   ⟨v.2.val/F.D ^ (k-v.1.val),by
     have lD:0<F.D ^ (k-v.1.val):=pow_pos F.hD _
     rw [Nat.div_lt_iff_lt_mul lD,← F.jW FH yP]
     exact v.2.isLt⟩⟩
def cf (F:aj) (u v:aE F):Prop:=
 v.1.val≤u.1.val∧v.2.val/F.D ^ (u.1.val-v.1.val)=u.2.val
instance kh (F:aj) (u v:aE F):Decidable (cf F u v):=
 inferInstanceAs (Decidable (_∧_))
lemma jA (F:aj) (u:aE F):cf F u u:=by
 simp [cf]
lemma iS (F:aj) {u v w:aE F}
  (lC:cf F u v) (Cl:cf F v w):cf F u w:=by
 refine ⟨Cl.1.trans lC.1,?_⟩
 rw [← lC.2,← Cl.2,Nat.div_div_eq_div_mul,← pow_add,
  show v.1.val-w.1.val+(u.1.val-v.1.val)=u.1.val-w.1.val by have:=lC.1; have:=Cl.1; omega]
lemma ji (F:aj) {u v:aE F}
  (lC:cf F u v) (CB:cf F v u):u=v:=by
 rcases u with ⟨⟨i,hi⟩,x⟩
 rcases v with ⟨⟨j,hj⟩,y⟩
 have hij:i=j:=by simp [cf] at lC CB; omega
 subst hij
 simp [cf] at lC
 exact Sigma.ext rfl (heq_of_eq (Fin.ext lC.symm))
lemma iL (F:aj) (v:aE F) (k:ℕ) (FH:v.1.val≤k) (yP:k≤F.h):
  cf F (kV F v k FH yP) v:=
 ⟨FH,rfl⟩
lemma b0 (F:aj) {u1 u2 v:aE F}
  (h1:cf F u1 v) (h2:cf F u2 v) (oz:u1.1.val≤u2.1.val):
  cf F u2 u1:=by
 refine ⟨oz,?_⟩
 rw [← h1.2,Nat.div_div_eq_div_mul,← pow_add,
  show u1.1.val-v.1.val+(u2.1.val-u1.1.val)=u2.1.val-v.1.val by have:=h1.1; have:=h2.1; omega,h2.2]
lemma ek (F:aj) {u1 u2 v:aE F}
  (h1:cf F u1 v) (h2:cf F u2 v) (oz:u1.1=u2.1):u1=u2:=
 ji F
  (b0 F h2 h1 (by simp [oz]))
  (b0 F h1 h2 (by simp [oz]))
def Comparable (F:aj) (u v:aE F):Prop:=
 cf F u v∨cf F v u
lemma iZ (F:aj) {u v:aE F} (h:Comparable F u v):
  Comparable F v u:=h.symm
lemma df (F:aj) {u1 u2 v:aE F}
  (h1:cf F u1 v) (h2:cf F u2 v):Comparable F u1 u2:=by
 rcases le_total u1.1.val u2.1.val with hle | hle
 ·exact Or.inr (b0 F h1 h2 hle)
 ·exact Or.inl (b0 F h2 h1 hle)
def cO (F:aj) (u:aE F):Finset (Fin F.m):=
 Finset.univ.filter fun ao=>cf F u (bx F ao)
lemma cJ (F:aj) (u:aE F) (ao:Fin F.m):
  ao∈cO F u↔ao.val/F.D ^ u.1.val=u.2.val:=by
 simp [cO,cf,bx]
def jT (F:aj) (u:aE F):Fin F.m:=
 ⟨u.2.val*F.D ^ u.1.val,by
   have l8:=u.2.isLt
   have hmul:=Nat.mul_lt_mul_of_pos_right l8 (pow_pos F.hD u.1.val)
   rwa [F.c5 (Nat.lt_succ_iff.mp u.1.isLt)] at hmul⟩
lemma jD (F:aj) (u:aE F):jT F u∈cO F u:=by
 rw [cJ]
 exact Nat.mul_div_cancel _ (pow_pos F.hD u.1.val)
lemma iN (F:aj) (u:aE F):
  (cO F u).card=F.D ^ u.1.val:=by
 have lD:0<F.D ^ u.1.val:=pow_pos F.hD u.1.val
 have heq:(cO F u).card=(Finset.univ:Finset (Fin (F.D ^ u.1.val))).card:=by
  refine Finset.card_bij
   (fun ao _=>⟨ao.val % F.D ^ u.1.val,Nat.mod_lt _ lD⟩) ?_ ?_ ?_
  ·intro _ _; exact Finset.mem_univ _
  ·intro a ha b hb hab
   have vE:=(cJ F u a).mp ha
   have lR:=(cJ F u b).mp hb
   have xm:a.val % F.D ^ u.1.val=b.val % F.D ^ u.1.val:=by simpa using congrArg Fin.val hab
   have DY:=Nat.div_add_mod a.val (F.D ^ u.1.val)
   have LW:=Nat.div_add_mod b.val (F.D ^ u.1.val)
   exact Fin.ext (by rw [← DY,← LW,vE,lR,xm])
  ·intro t _
   have l8:u.2.val*F.D ^ u.1.val+t.val<F.m:=by
    have h1:(u.2.val+1)*F.D ^ u.1.val≤F.r u.1.val*F.D ^ u.1.val:=
     Nat.mul_le_mul_right _ u.2.isLt
    rw [F.c5 (Nat.lt_succ_iff.mp u.1.isLt),add_mul,one_mul] at h1
    omega
   refine ⟨⟨u.2.val*F.D ^ u.1.val+t.val,l8⟩,?_,?_⟩
   ·rw [cJ]
    dsimp; rw [mul_comm,Nat.mul_add_div lD,Nat.div_eq_of_lt t.isLt,add_zero]
   ·exact Fin.ext (by simp [Nat.mod_eq_of_lt t.isLt])
 simpa using heq
abbrev aB (F:aj):=
 (j:Fin F.h)→Fin (F.r (j.val+1))→Finset (Fin (F.K (j.val+1)))
structure Guard (F:aj) (L:aB F) where
 lvl:Fin F.h
 node:Fin (F.r (lvl.val+1))
 jL:Fin (F.K (lvl.val+1))
 kE:jL∈L lvl node
 copy:Fin (F.w (lvl.val+1))
def Guard.b8 {F:aj} {L:aB F} (q:Guard F L):aE F:=
 bf F q.lvl q.node
def Guard.b6 {F:aj} {L:aB F} (q:Guard F L) (ao:Fin F.m):Prop:=
 cf F q.b8 (bx F ao)
def Guard.equivSigma (F:aj) (L:aB F):
  Guard F L ≃
   Σ (j:Fin F.h) (x:Fin (F.r (j.val+1)))
    (_:{s:Fin (F.K (j.val+1)) // s∈L j x}),Fin (F.w (j.val+1)) where
 toFun q:=⟨q.lvl,q.node,⟨q.jL,q.kE⟩,q.copy⟩
 invFun t:=⟨t.1,t.2.1,t.2.2.1.1,t.2.2.1.2,t.2.2.2⟩
 left_inv q:=by cases q; rfl
 right_inv t:=by rcases t with ⟨j,x,⟨s,hs⟩,c⟩; rfl
noncomputable instance kq (F:aj) (L:aB F):
  Fintype (Guard F L):=
 Fintype.ofEquiv _ (Guard.equivSigma F L).symm
lemma jr (F:aj) (L:aB F)
  (hL:∀ j x,(L j x).card=16):
  Fintype.card (Guard F L)=F.fL:=by
 classical
 rw [Fintype.card_congr (Guard.equivSigma F L)]
 rw [Fintype.card_sigma]
 rw [aj.fL,← aj.fu,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j _
 rw [Fintype.card_sigma]
 have rv:∀ x:Fin (F.r (j.val+1)),
   Fintype.card (Σ _:{s:Fin (F.K (j.val+1)) // s∈L j x},Fin (F.w (j.val+1)))=
    16*F.w (j.val+1):=by
  intro x
  rw [Fintype.card_sigma]
  simp [hL j x]
 simp_rw [rv]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
 ring
abbrev aH (F:aj) (L:aB F):=Fin F.m ⊕ Guard F L
def aR (F:aj) (L:aB F):SimpleGraph (aH F L) where
 Adj u v:=
  match u,v with
  | Sum.inl _,Sum.inl _=>False
  | Sum.inl ao,Sum.inr q=>q.b6 ao
  | Sum.inr q,Sum.inl ao=>q.b6 ao
  | Sum.inr q1,Sum.inr q2=>
    q1≠q2∧(Comparable F q1.b8 q2.b8∨
     (q1.lvl=q2.lvl∧q1.jL.val=q2.jL.val))
 symm:=⟨fun u v h=>by
  cases u<;>cases v
  ·exact h
  ·exact h
  ·exact h
  ·exact ⟨h.1.symm,h.2.imp (iZ F) (fun hs=>⟨hs.1.symm,hs.2.symm⟩)⟩⟩
 loopless:=⟨fun u=>by cases u<;>simp⟩
def cT (F:aj) (L:aB F):Finset (aH F L):=
 Finset.univ.map ⟨Sum.inl,Sum.inl_injective⟩
@[simp] lemma b5 (F : aj) (L : aB F) (v : aH F L) :
  v∈cT F L↔∃ ao:Fin F.m,v=Sum.inl ao:=by
 simp [cT,eq_comm]
lemma jy (F:aj) (L:aB F):
  (cT F L).card=F.m:=by
 simp [cT]
lemma ga (F:aj) (L:aB F):
  Indep (aR F L) (cT F L):=by
 intro u hu v hv
 obtain ⟨ℓ1,rfl⟩:=(b5 F L u).mp hu
 obtain ⟨ℓ2,rfl⟩:=(b5 F L v).mp hv
 simp [aR]
lemma de (F:aj) (L:aB F) (ao:Fin F.m)
  {x y:aH F L} (l1:x≠y)
  (hx:(aR F L).Adj (Sum.inl ao) x)
  (hy:(aR F L).Adj (Sum.inl ao) y):
  (aR F L).Adj x y:=by
 cases x with
 | inl _=>cases hx
 | inr q1=>
  cases y with
  | inl _=>cases hy
  | inr q2=>
   refine ⟨fun h=>l1 (congrArg Sum.inr h),Or.inl ?_⟩
   exact df F hx hy
lemma du (F:aj) (L:aB F)
  (I:Finset (Guard F L))
  (hI:∀ q1∈I,∀ q2∈I,¬ (aR F L).Adj (Sum.inr q1) (Sum.inr q2)):
  (Finset.univ.filter fun ao:Fin F.m=>∃ q∈I,q.b6 ao).card≤
    ∑ j∈Finset.Icc 1 F.h,F.K j*F.D ^ j:=by
 classical
 let key:Guard F L→(j:Fin F.h)×Fin (F.K (j.val+1)):=fun q=>⟨q.lvl,q.jL⟩
 have uy:Set.InjOn key (I:Set (Guard F L)):=by
  intro q1 h1 q2 h2 Jd
  by_contra la
  have hl:q1.lvl=q2.lvl:=congrArg Sigma.fst Jd
  have hs:q1.jL.val=q2.jL.val:=by
   have:=congrArg (fun p:(j:Fin F.h)×Fin (F.K (j.val+1))=>p.2.val) Jd
   exact this
  exact hI q1 h1 q2 h2 ⟨la,Or.inr ⟨hl,hs⟩⟩
 have k8:(Finset.univ.filter fun ao:Fin F.m=>∃ q∈I,q.b6 ao)⊆
   I.biUnion (fun q=>cO F q.b8):=by
  intro ao md
  obtain ⟨q,K4,Nb⟩:=(Finset.mem_filter.mp md).2
  exact Finset.mem_biUnion.mpr ⟨q,K4,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nb⟩⟩
 let wt:((j:Fin F.h)×Fin (F.K (j.val+1)))→ℕ:=fun p=>F.D ^ (p.1.val+1)
 calc (Finset.univ.filter fun ao : Fin F.m => ∃ q ∈ I, q.b6 ao).card
   ≤(I.biUnion (fun q=>cO F q.b8)).card:=Finset.card_le_card k8
  _≤∑ q∈I,(cO F q.b8).card:=Finset.card_biUnion_le
  _=∑ q∈I,wt (key q):=by
       apply Finset.sum_congr rfl
       intro q _; exact iN F q.b8
  _=∑ p∈I.image key,wt p:=(Finset.sum_image uy).symm
  _≤∑ p:(j:Fin F.h)×Fin (F.K (j.val+1)),wt p:=
       Finset.sum_le_univ_sum_of_nonneg (fun _=>Nat.zero_le _)
  _=∑ j:Fin F.h,F.K (j.val+1)*F.D ^ (j.val+1):=by
       simp [wt,Fintype.sum_sigma,Finset.sum_const,smul_eq_mul]
  _=∑ j∈Finset.Icc 1 F.h,F.K j*F.D ^ j:=aj.fu F.h (fun j=>F.K j*F.D ^ j)
lemma eh (F:aj) (L:aB F)
  (I:Finset (aH F L)) (hI:Indep (aR F L) I):
  ((cT F L).filter fun v => ∃ u ∈ I, (aR F L).Adj u v).card ≤
    ∑ j∈Finset.Icc 1 F.h,F.K j*F.D ^ j:=by
 classical
 let Ig:Finset (Guard F L):=Finset.univ.filter fun q=>Sum.inr q∈I
 have sZ:∀ q1∈Ig,∀ q2∈Ig,¬ (aR F L).Adj (Sum.inr q1) (Sum.inr q2):=by
  intro q1 h1 q2 h2
  exact hI (Sum.inr q1) (Finset.mem_filter.mp h1).2 (Sum.inr q2) (Finset.mem_filter.mp h2).2
 have oj:((cT F L).filter fun v=>∃ u∈I,(aR F L).Adj u v).card≤
   (Finset.univ.filter fun ao:Fin F.m=>∃ q∈Ig,q.b6 ao).card:=by
  refine Finset.card_le_card_of_injOn
   (fun v=>match v with | Sum.inl ao=>ao | Sum.inr _=>⟨0,F.m_pos⟩) ?_ ?_
  ·intro v hv
   obtain ⟨Mq,u,pV,lC⟩:=Finset.mem_filter.mp hv
   obtain ⟨ao,rfl⟩:=(b5 F L v).mp Mq
   cases u with
   | inl _=>cases lC
   | inr q=>
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,pV⟩,lC⟩
  ·intro a ha b hb hab
   obtain ⟨ℓ1,rfl⟩:=(b5 F L a).mp (Finset.mem_filter.mp ha).1
   obtain ⟨ℓ2,rfl⟩:=(b5 F L b).mp (Finset.mem_filter.mp hb).1
   exact congrArg Sum.inl hab
 exact oj.trans (du F L Ig sZ)
end aL
end
section
namespace aL
open scoped BigOperators
abbrev dk (F:aj) (L:aB F) (b:ℕ):=aH F L×Fin b
def bq (F:aj) (L:aB F) (b:ℕ):SimpleGraph (dk F L b) where
 Adj u v:=
  match u.1,v.1 with
  | Sum.inl _,Sum.inl _=>False
  | Sum.inl ao,Sum.inr q=>q.b6 ao∧u.2=v.2
  | Sum.inr q,Sum.inl ao=>q.b6 ao∧u.2=v.2
  | Sum.inr q1,Sum.inr q2=>(aR F L).Adj (Sum.inr q1) (Sum.inr q2)∧u.2≠v.2
 symm:=⟨fun u v h=>by
  rcases u with ⟨u1,c1⟩; rcases v with ⟨v1,c2⟩
  cases u1<;>cases v1
  ·exact h
  ·exact ⟨h.1,h.2.symm⟩
  ·exact ⟨h.1,h.2.symm⟩
  ·exact ⟨((aR F L).adj_comm _ _).mp h.1,h.2.symm⟩⟩
 loopless:=⟨fun u=>by
  rcases u with ⟨u1,c1⟩
  cases u1<;>simp⟩
lemma gl (F:aj) (L:aB F) (b:ℕ)
  (l6:(∑ j∈Finset.Icc 1 F.h,F.K j*F.D ^ j)*b≤F.m)
  (I:Finset (dk F L b))
  (hI:Indep (bq F L b) I)
  (qG:∀ u∈I,∃ q:Guard F L,∃ c:Fin b,u=(Sum.inr q,c)):
  (Finset.univ.filter fun p:Fin F.m×Fin b=>
    ∃ u∈I,(bq F L b).Adj u (Sum.inl p.1,p.2)).card≤2*F.m:=by
 let me:Guard F L→Finset (Fin b):=
  fun q=>Finset.univ.filter fun c=>(Sum.inr q,c)∈I
 let rZ:Finset (Guard F L):=Finset.univ.filter fun q=>2≤(me q).card
 have ph:∀ q1∈rZ,∀ q2∈rZ,
   ¬ (aR F L).Adj (Sum.inr q1) (Sum.inr q2):=by
  intro q1 h1 q2 h2 k3
  have xw:2≤(me q1).card:=(Finset.mem_filter.mp h1).2
  have GA:2≤(me q2).card:=(Finset.mem_filter.mp h2).2
  obtain ⟨c1,Gb⟩:=Finset.card_pos.mp (by omega:0<(me q1).card)
  obtain ⟨c2,Gl,la⟩:=Finset.exists_mem_ne (by omega:1<(me q2).card) c1
  exact hI (Sum.inr q1,c1) (Finset.mem_filter.mp Gb).2
   (Sum.inr q2,c2) (Finset.mem_filter.mp Gl).2 ⟨k3,la.symm⟩
 let q0:Fin F.m→Finset (Fin b):=
  fun ao=>Finset.univ.filter fun c=>∃ u∈I,(bq F L b).Adj u (Sum.inl ao,c)
 let qP:Finset (Fin F.m):=Finset.univ.filter fun ao=>∃ q∈rZ,q.b6 ao
 have mN:qP.card*b≤F.m:=
  (Nat.mul_le_mul_right b (du F L rZ ph)).trans l6
 have v9:∀ ao:Fin F.m,ao∉qP→(q0 ao).card≤1:=by
  intro ao md
  by_contra yj
  obtain ⟨c1,xw,c2,GA,la⟩:=Finset.one_lt_card.mp (by omega:1<(q0 ao).card)
  obtain ⟨u1,AO,yA⟩:=(Finset.mem_filter.mp xw).2
  obtain ⟨u2,z0,y2⟩:=(Finset.mem_filter.mp GA).2
  obtain ⟨q1,d1,rfl⟩:=qG u1 AO
  obtain ⟨q2,d2,rfl⟩:=qG u2 z0
  have sy:q1.b6 ao:=yA.1
  have NQ:d1=c1:=yA.2
  have yb:q2.b6 ao:=y2.1
  have KY:d2=c2:=y2.2
  subst NQ; subst KY
  have HM:q1=q2:=by
   by_contra xl
   have hold:(aR F L).Adj (Sum.inr q1) (Sum.inr q2):=
    de F L ao (fun h=>xl (Sum.inr.inj h)) sy yb
   exact hI (Sum.inr q1,d1) AO (Sum.inr q2,d2) z0 ⟨hold,la⟩
  subst HM
  have IT:2≤(me q1).card:=Finset.one_lt_card.mpr
   ⟨d1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,AO⟩,
    d2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z0⟩,la⟩
  exact md (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q1,
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,IT⟩,sy⟩)
 have w7:(Finset.univ.filter fun p:Fin F.m×Fin b=>
   ∃ u∈I,(bq F L b).Adj u (Sum.inl p.1,p.2)).card=
   ∑ ao:Fin F.m,(q0 ao).card:=by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _=>⟨p.1,p.2⟩) ?_ ?_ ?_
  ·intro p hp
   exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩⟩
  ·intro p1 _ p2 _ h
   exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
  ·rintro ⟨ao,c⟩ hs
   refine ⟨(ao,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩,rfl⟩
 rw [w7]
 have yw:∀ ao:Fin F.m,(q0 ao).card≤1+if ao∈qP then b else 0:=by
  intro ao
  by_cases md:ao∈qP
  ·have:(q0 ao).card≤b:=by simpa using Finset.card_le_univ (q0 ao)
   simp [md]; omega
  ·simp [md,v9 ao md]
 calc ∑ ao:Fin F.m,(q0 ao).card
   ≤∑ ao:Fin F.m,(1+if ao∈qP then b else 0):=
       Finset.sum_le_sum fun ao _=>yw ao
  _ = (∑ _ℓ : Fin F.m, 1) + ∑ ao : Fin F.m, (if ao ∈ qP then b else 0) :=
       Finset.sum_add_distrib
  _=F.m+qP.card*b:=by simp
  _≤2*F.m:=by omega
lemma g9 (F:aj) (L:aB F) (b:ℕ) (hb:2≤b)
  (S:Finset (aH F L)) (hS:eM (aR F L) S):
  eM (bq F L b) (S ×ˢ (Finset.univ:Finset (Fin b))):=by
 refine ⟨?_,?_⟩
 ·intro u hu v hv k3
  have nL:u.1∈S:=(Finset.mem_product.mp hu).1
  have nD:v.1∈S:=(Finset.mem_product.mp hv).1
  have hold:(aR F L).Adj u.1 v.1:=by
   rcases u with ⟨u1,c1⟩; rcases v with ⟨v1,c2⟩
   cases u1<;>cases v1
   ·exact k3
   ·exact k3.1
   ·exact k3.1
   ·exact k3.1
  exact hS.1 u.1 nL v.1 nD hold
 ·rintro ⟨v,c⟩ x4
  have nD:v∉S:=fun h=>x4 (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩)
  obtain ⟨u,nL,k3⟩:=hS.2 v nD
  cases u with
  | inl ao=>
   cases v with
   | inl _=>cases k3
   | inr q=>
    exact ⟨(Sum.inl ao,c),Finset.mem_product.mpr ⟨nL,Finset.mem_univ _⟩,⟨k3,rfl⟩⟩
  | inr q1=>
   cases v with
   | inl ao=>
    exact ⟨(Sum.inr q1,c),Finset.mem_product.mpr ⟨nL,Finset.mem_univ _⟩,⟨k3,rfl⟩⟩
   | inr q2=>
    obtain ⟨c',_,la⟩:=Finset.exists_mem_ne (s:=(Finset.univ:Finset (Fin b)))
     (by simpa using (show 1<b by omega)) c
    exact ⟨(Sum.inr q1,c'),Finset.mem_product.mpr ⟨nL,Finset.mem_univ _⟩,⟨k3,la⟩⟩
noncomputable def cF {F:aj} {L:aB F} {b:ℕ}
  (T:Finset (dk F L b)):Finset (aH F L):=
 Finset.univ.filter fun v=>∃ c:Fin b,(v,c)∈T
lemma eI (F:aj) (L:aB F) (b:ℕ) (hb:2≤b)
  (T:Finset (dk F L b)) (hT:bR (bq F L b) T):
  bR (aR F L) (cF T):=by
 intro S hS
 obtain ⟨⟨v,c⟩,nD,vT⟩:=hT (S ×ˢ Finset.univ) (g9 F L b hb S hS)
 exact ⟨v,(Finset.mem_product.mp nD).1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,c,vT⟩⟩
noncomputable def iB (F:aj) (L:aB F) (b:ℕ):ℕ:=
 Fintype.card (dk F L b)
noncomputable def liftEquiv (F:aj) (L:aB F) (b:ℕ):
  dk F L b ≃ Fin (iB F L b):=
 Fintype.equivFin (dk F L b)
noncomputable def aC (F:aj) (L:aB F) (b:ℕ):
  a7 b (iB F L b):=
 let e:=liftEquiv F L b
 { graph :=
    { Adj := fun x y => (bq F L b).Adj (e.symm x) (e.symm y)
      symm:=⟨fun _ _ h=>((bq F L b).adj_comm _ _).mp h⟩
      loopless:=⟨fun x=>(bq F L b).loopless.irrefl (e.symm x)⟩ }
   b3:=Finset.univ.filter fun x=>(e.symm x).1.isLeft
   color:=fun x=>(e.symm x).2 }
lemma gH (F:aj) (L:aB F) (b:ℕ):
  (aC F L b).Valid:=by
 let e:=liftEquiv F L b
 refine ⟨?_,?_,?_⟩
 ·intro x hx y hy k3
  have ql:=(Finset.mem_filter.mp hx).2
  have r9:=(Finset.mem_filter.mp hy).2
  rcases pg:e.symm x with ⟨u1,c1⟩
  rcases tI:e.symm y with ⟨v1,c2⟩
  rw [pg] at ql; rw [tI] at r9
  cases u1<;>cases v1<;>simp at ql r9
  change (bq F L b).Adj (e.symm x) (e.symm y) at k3
  rw [pg,tI] at k3
  exact k3
 ·intro j x hx y hy k3
  have pg:=(Finset.mem_filter.mp hx).2
  have tI:=(Finset.mem_filter.mp hy).2
  have ql:¬ (e.symm x).1.isLeft:=by simpa [aC] using pg.1
  have r9:¬ (e.symm y).1.isLeft:=by simpa [aC] using tI.1
  have tM:(e.symm x).2=j:=pg.2
  have BB:(e.symm y).2=j:=tI.2
  rcases mP:e.symm x with ⟨u1,c1⟩
  rcases oq:e.symm y with ⟨v1,c2⟩
  rw [mP] at ql tM; rw [oq] at r9 BB
  cases u1<;>cases v1<;>simp at ql r9
  change (bq F L b).Adj (e.symm x) (e.symm y) at k3
  rw [mP,oq] at k3
  exact k3.2 (tM.trans BB.symm)
 ·intro u v hu hv k3
  have tK:¬ (e.symm u).1.isLeft:=by simpa [aC] using hu
  have r0:(e.symm v).1.isLeft:=by simpa [aC] using hv
  rcases Dk:e.symm u with ⟨u1,c1⟩
  rcases y7:e.symm v with ⟨v1,c2⟩
  rw [Dk] at tK; rw [y7] at r0
  cases u1<;>cases v1<;>simp at tK r0
  change (bq F L b).Adj (e.symm u) (e.symm v) at k3
  rw [Dk,y7] at k3
  simpa [aC,e,Dk,y7] using k3.2
lemma eK (F:aj) (L:aB F) (b:ℕ):
  (aC F L b).b3.card=b*F.m:=by
 let e:=liftEquiv F L b
 have vj:(aC F L b).b3.card=
   (Finset.univ:Finset (Fin F.m×Fin b)).card:=by
  refine Finset.card_bij
   (fun x _=>(match (e.symm x).1 with | Sum.inl ao=>ao | Sum.inr _=>⟨0,F.m_pos⟩,
     (e.symm x).2)) ?_ ?_ ?_
  ·intro _ _; exact Finset.mem_univ _
  ·intro x hx y hy l1
   have ql:(e.symm x).1.isLeft:=(Finset.mem_filter.mp hx).2
   have r9:(e.symm y).1.isLeft:=(Finset.mem_filter.mp hy).2
   rcases mP:e.symm x with ⟨u1,c1⟩
   rcases oq:e.symm y with ⟨v1,c2⟩
   rw [mP] at ql; rw [oq] at r9
   cases u1<;>cases v1<;>simp at ql r9
   simp only [mP,oq] at l1
   have h1:=congrArg Prod.fst l1
   have h2:=congrArg Prod.snd l1
   dsimp at h1 h2; subst h1; subst h2
   exact e.symm.injective (mP.trans oq.symm)
  ·rintro ⟨ao,c⟩ _
   refine ⟨e (Sum.inl ao,c),?_,?_⟩
   ·exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [e]⟩
   ·simp [e]
 rw [vj]; simp [mul_comm]
lemma d5 (F:aj) (L:aB F) (b:ℕ) (j:Fin b):
  ((aC F L b).bb j).card=F.m:=by
 let e:=liftEquiv F L b
 have vj:((aC F L b).bb j).card=(Finset.univ:Finset (Fin F.m)).card:=by
  refine Finset.card_bij
   (fun x _=>match (e.symm x).1 with | Sum.inl ao=>ao | Sum.inr _=>⟨0,F.m_pos⟩) ?_ ?_ ?_
  ·intro _ _; exact Finset.mem_univ _
  ·intro x hx y hy l1
   have pg:=Finset.mem_filter.mp hx
   have tI:=Finset.mem_filter.mp hy
   have ql:(e.symm x).1.isLeft:=(Finset.mem_filter.mp pg.1).2
   have r9:(e.symm y).1.isLeft:=(Finset.mem_filter.mp tI.1).2
   have tM:(e.symm x).2=j:=pg.2
   have BB:(e.symm y).2=j:=tI.2
   rcases mP:e.symm x with ⟨u1,c1⟩
   rcases oq:e.symm y with ⟨v1,c2⟩
   rw [mP] at ql tM; rw [oq] at r9 BB
   cases u1<;>cases v1<;>simp at ql r9
   simp only [mP,oq] at l1
   dsimp at l1 tM BB; subst l1
   exact e.symm.injective (by rw [mP,oq,tM,BB])
  ·intro ao _
   refine ⟨e (Sum.inl ao,j),?_,?_⟩
   ·refine Finset.mem_filter.mpr ⟨?_,by simp [aC,e]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [e]⟩
   ·simp [e]
 simpa using vj
lemma dW (F:aj) (L:aB F) (b:ℕ)
  (hL:∀ i x,(L i x).card=16) (j:Fin b):
  ((aC F L b).a5 j).card=F.fL:=by
 let e:=liftEquiv F L b
 have vj:((aC F L b).a5 j).card=
   (Finset.univ:Finset (Guard F L)).card:=by
  symm
  refine Finset.card_bij (fun q _=>e (Sum.inr q,j)) ?_ ?_ ?_
  ·intro q _
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [aC,e],
    by simp [aC,e]⟩
  ·intro q1 _ q2 _ h
   exact Sum.inr.inj (congrArg Prod.fst (e.injective h))
  ·intro x hx
   have En:¬ (e.symm x).1.isLeft:=by
    simpa [a7.a5,aC,e] using (Finset.mem_filter.mp hx).2.1
   have tM:(e.symm x).2=j:=(Finset.mem_filter.mp hx).2.2
   rcases mP:e.symm x with ⟨u1,c⟩
   rw [mP] at En tM
   cases u1 with
   | inl _=>simp at En
   | inr q=>
    refine ⟨q,Finset.mem_univ _,?_⟩
    dsimp at tM; exact e.symm.injective (by simp [e,mP,tM])
 rw [vj,Finset.card_univ,jr F L hL]
lemma e8 (F:aj) (L:aB F) (b:ℕ)
  (l6:(∑ j∈Finset.Icc 1 F.h,F.K j*F.D ^ j)*b≤F.m):
  (aC F L b).cE (2*(F.m:ℝ)):=by
 let e:=liftEquiv F L b
 intro I hI sZ
 let I':Finset (dk F L b):=I.map e.symm.toEmbedding
 have zN:Indep (bq F L b) I':=by
  intro u hu v hv k3
  obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hu
  obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hv
  exact hI x hx y hy k3
 have F7:∀ u∈I',∃ q:Guard F L,∃ c:Fin b,u=(Sum.inr q,c):=by
  intro u hu
  obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hu
  have En:¬ (e.symm x).1.isLeft:=by
   simpa [aC,e] using sZ x hx
  rcases mP:e.symm x with ⟨u1,c⟩
  rw [mP] at En
  cases u1 with
  | inl _=>simp at En
  | inr q=>exact ⟨q,c,rfl⟩
 have KH:=gl F L b l6 I' zN F7
 have lx:((aC F L b).fi I).card≤
   (Finset.univ.filter fun p:Fin F.m×Fin b=>
     ∃ u∈I',(bq F L b).Adj u (Sum.inl p.1,p.2)).card:=by
  refine Finset.card_le_card_of_injOn
   (fun x=>(match (e.symm x).1 with | Sum.inl ao=>ao | Sum.inr _=>⟨0,F.m_pos⟩,
     (e.symm x).2)) ?_ ?_
  ·intro x hx
   obtain ⟨La,u,pV,lC⟩:=Finset.mem_filter.mp hx
   have ql:(e.symm x).1.isLeft:=(Finset.mem_filter.mp La).2
   rcases mP:e.symm x with ⟨u1,c⟩
   rw [mP] at ql
   cases u1 with
   | inr _=>simp at ql
   | inl ao=>
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm u,
     Finset.mem_map.mpr ⟨u,pV,rfl⟩,?_⟩
    change (bq F L b).Adj (e.symm u) (e.symm x) at lC
    simpa [mP] using lC
  ·intro x hx y hy l1
   have ql:(e.symm x).1.isLeft:=(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
   have r9:(e.symm y).1.isLeft:=(Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
   rcases mP:e.symm x with ⟨u1,c1⟩
   rcases oq:e.symm y with ⟨v1,c2⟩
   rw [mP] at ql; rw [oq] at r9
   cases u1<;>cases v1<;>simp at ql r9
   simp only [mP,oq] at l1
   have h1:=congrArg Prod.fst l1
   have h2:=congrArg Prod.snd l1
   dsimp at h1 h2; subst h1; subst h2
   exact e.symm.injective (mP.trans oq.symm)
 exact_mod_cast lx.trans KH
lemma fQ (F:aj) (L:aB F) (b:ℕ)
  (T:Finset (Fin (iB F L b))):
  bR (aC F L b).graph T↔
   bR (bq F L b) (T.map (liftEquiv F L b).symm.toEmbedding):=by
 let e:=liftEquiv F L b
 have he:∀ u v,(aC F L b).graph.Adj (e u) (e v)↔(bq F L b).Adj u v:=by
  intro u v; simp [aC,e]
 constructor
 ·intro hT S hS
  obtain ⟨x,AR,sN⟩:=hT (S.map e.toEmbedding) ((bw _ e _ he S).mp hS)
  obtain ⟨u,nL,rfl⟩:=Finset.mem_map.mp AR
  exact ⟨u,nL,Finset.mem_map.mpr ⟨e u,sN,by simp [e]⟩⟩
 ·intro hT S hS
  let S':=S.map e.symm.toEmbedding
  have El:S'.map e.toEmbedding=S:=by ext x; simp [S']
  have wv:eM (bq F L b) S':=(bw _ e _ he S').mpr (by rwa [El])
  obtain ⟨u,IN,I4⟩:=hT S' wv
  obtain ⟨x,AR,rfl⟩:=Finset.mem_map.mp IN
  obtain ⟨y,Li,KU⟩:=Finset.mem_map.mp I4
  exact ⟨x,AR,e.symm.injective KU ▸ Li⟩
end aL
end
section
namespace aL
open scoped BigOperators
noncomputable def bk (F:aj) (L:aB F)
  (D:Finset (aH F L)) (j:Fin F.h) (x:Fin (F.r (j.val+1))):
  Finset (Fin (F.K (j.val+1))):=
 (L j x).filter fun s=>
   ∃ (hs:s∈L j x) (c:Fin (F.w (j.val+1))),Sum.inr ⟨j,x,s,hs,c⟩∉D
def aM (F:aj) (L:aB F)
  (D:Finset (aH F L)) (u:aE F):Prop:=
 if h0:u.1.val=0 then
  Sum.inl ⟨u.2.val,by simpa [h0,aj.r_zero] using u.2.isLt⟩∉D
 else
  8≤(bk F L D
   ⟨u.1.val-1,by have:=u.1.isLt; omega⟩
   ⟨u.2.val,by rw [Nat.sub_add_cancel (by omega)]; exact u.2.isLt⟩).card
lemma dG (F:aj) (L:aB F)
  (D:Finset (aH F L)) (ao:Fin F.m):
  aM F L D (bx F ao)↔Sum.inl ao∉D:=by
 simp [aM,bx]
lemma cQ (F:aj) (L:aB F)
  (D:Finset (aH F L)) (j:Fin F.h) (x:Fin (F.r (j.val+1))):
  aM F L D (bf F j x)↔8≤(bk F L D j x).card:=by
 simp [aM,bf]
def bK (F:aj) (L:aB F) (dM:ℕ→ℕ)
  (D:Finset (aH F L)):Prop:=
 (∀ u:aE F,u.1.val=F.h→aM F L D u)∧
 ∀ j:Fin F.h,
  (Finset.univ.filter fun x:Fin (F.r j.val)=>
    ¬ aM F L D ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,x⟩).card≤dM (j.val+1)
lemma jm (F:aj) (L:aB F) (dM:ℕ→ℕ)
  (D:Finset (aH F L))
  (l2:∀ j:Fin F.h,dO (F.r (j.val+1)) (F.K (j.val+1)) (dM (j.val+1)) (L j))
  (qY:bK F L dM D):
  ∃ S:Finset (aH F L),eM (aR F L) S∧∀ v∈S,v∉D:=by
 rcases qY with ⟨zT,uK⟩
 let tc:Finset (aE F):=Finset.univ.filter fun u=>
  aM F L D u∧0<u.1.val∧
   ∃ v:aE F,v.1.val+1=u.1.val∧cf F u v∧¬ aM F L D v
 let M:Finset (aE F):=tc.filter fun u=>∀ w∈tc,cf F w u→w=u
 have nS:M⊆tc:=Finset.filter_subset _ _
 have uG:∀ ao:Fin F.m,Sum.inl ao∈D→∃ u∈M,cf F u (bx F ao):=by
  intro ao uz
  let tf:Finset ℕ:=(Finset.range (F.h+1)).filter fun k=>
   ∃ hk:k≤F.h,aM F L D (kV F (bx F ao) k (Nat.zero_le _) hk)
  have xU:tf.Nonempty:=⟨F.h,Finset.mem_filter.mpr
   ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),le_rfl,zT _ rfl⟩⟩
  let k0:=tf.min' xU
  have wS:k0∈tf:=Finset.min'_mem tf xU
  obtain ⟨_,Hh,oR⟩:=Finset.mem_filter.mp wS
  have x7:0<k0:=by
   by_contra h0
   have GM:k0=0:=by omega
   have tN:aM F L D (kV F (bx F ao) 0 (Nat.zero_le _) (Nat.zero_le _)):=by
    simpa [GM] using oR
   have heq:kV F (bx F ao) 0 (Nat.zero_le _) (Nat.zero_le _)=bx F ao:=
    Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.div_one _)))
   rw [heq,dG] at tN
   exact tN uz
  let u0:=kV F (bx F ao) k0 (Nat.zero_le _) Hh
  let v0:=kV F (bx F ao) (k0-1) (Nat.zero_le _) (by omega)
  have Bu:¬ aM F L D v0:=by
   intro Ir
   have hm:k0-1∈tf:=Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,Ir⟩
   have hle:=Finset.min'_le tf (k0-1) hm
   omega
  have u6:u0∈tc:=by
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,oR,x7,v0,?_,?_,Bu⟩
   ·change k0-1+1=k0; omega
   ·exact b0 F (iL F _ _ _ _) (iL F _ _ _ _)
     (show k0-1≤k0 by omega)
  let above:Finset (aE F):=tc.filter fun w=>cf F w u0
  have tb:above.Nonempty:=⟨u0,Finset.mem_filter.mpr ⟨u6,jA F u0⟩⟩
  obtain ⟨w,Am,q9⟩:=Finset.exists_max_image above (fun w=>w.1.val) tb
  obtain ⟨ym,DK⟩:=Finset.mem_filter.mp Am
  refine ⟨w,Finset.mem_filter.mpr ⟨ym,?_⟩,iS F DK (iL F _ _ _ _)⟩
  intro w' va zY
  have z4:w'∈above:=Finset.mem_filter.mpr ⟨va,iS F zY DK⟩
  have hle:=q9 w' z4
  have rJ:=zY.1
  exact ek F zY (jA F w) (Fin.ext (by omega))
 have s0:∀ u1∈M,∀ u2∈M,u1≠u2→¬ Comparable F u1 u2:=by
  intro u1 h1 u2 h2 la hcomp
  rcases hcomp with Ld | LZ
  ·exact la ((Finset.mem_filter.mp h2).2 u1 (nS h1) Ld)
  ·exact la ((Finset.mem_filter.mp h1).2 u2 (nS h2) LZ).symm
 let slice:(j:Fin F.h)→Finset (Fin (F.r (j.val+1))):=
  fun j=>Finset.univ.filter fun x=>bf F j x∈M
 have pw:∀ (j:Fin F.h) (x:Fin (F.r (j.val+1))),x∈slice j→
   bk F L D j x⊆L j x∧8≤(bk F L D j x).card:=by
  intro j x hx
  have Lv:bf F j x∈tc:=nS (Finset.mem_filter.mp hx).2
  exact ⟨Finset.filter_subset _ _,
   (cQ F L D j x).mp (Finset.mem_filter.mp Lv).2.1⟩
 have pU:∀ j:Fin F.h,(slice j).card≤dM (j.val+1):=by
  intro j
  have yE:∀ x:Fin (F.r (j.val+1)),x∈slice j→
    ∃ y:Fin (F.r j.val),
     cf F (bf F j x) ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,y⟩∧
     ¬ aM F L D ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,y⟩:=by
   intro x hx
   obtain ⟨v,Ed,ti,GB⟩:=(Finset.mem_filter.mp (nS (Finset.mem_filter.mp hx).2)).2.2.2
   rcases v with ⟨⟨vl,r0⟩,vy⟩
   dsimp [bf] at Ed
   have:vl=j.val:=by omega
   subst this
   exact ⟨vy,ti,GB⟩
  refine le_trans ?_ (uK j)
  refine Finset.card_le_card_of_injOn
   (fun x=>if hx:x∈slice j then (yE x hx).choose else ⟨0,F.r_pos j.val⟩) ?_ ?_
  ·intro x hx
   have pg:x∈slice j:=hx
   simp only [pg,dite_true]
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(yE x pg).choose_spec.2⟩
  ·intro x1 DV x2 IZ heq
   have h1:x1∈slice j:=DV
   have h2:x2∈slice j:=IZ
   simp only [h1,h2,dite_true] at heq
   have LQ:=(yE x1 h1).choose_spec.1
   have JF:=(yE x2 h2).choose_spec.1
   rw [← heq] at JF
   have B9:=ek F LQ JF rfl
   exact eq_of_heq (Sigma.ext_iff.mp B9).2
 have nW:∀ j:Fin F.h,∃ f:Fin (F.r (j.val+1))→Fin (F.K (j.val+1)),
   (∀ x∈slice j,f x∈bk F L D j x)∧
   (∀ x1∈slice j,∀ x2∈slice j,f x1=f x2→x1=x2):=fun j=>
  (l2 j).2 (slice j) (pU j) (bk F L D j) (pw j)
 let mX:(j:Fin F.h)→Fin (F.r (j.val+1))→Fin (F.K (j.val+1)):=
  fun j=>(nW j).choose
 have ld:∀ (u:aE F),u∈M→
   ∃ q:Guard F L,q.b8=u∧q.jL=mX q.lvl q.node∧Sum.inr q∉D:=by
  intro u hu
  rcases u with ⟨⟨k,hk⟩,y⟩
  have lD:0<k:=(Finset.mem_filter.mp (nS hu)).2.2.1
  obtain ⟨k',rfl⟩:=Nat.exists_eq_succ_of_ne_zero lD.ne'
  let j:Fin F.h:=⟨k',by omega⟩
  let x:Fin (F.r (j.val+1)):=y
  have N2:x∈slice j:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
  have u5:mX j x∈bk F L D j x:=(nW j).choose_spec.1 x N2
  obtain ⟨hs,c,CZ⟩:=(Finset.mem_filter.mp u5).2
  exact ⟨⟨j,x,mX j x,hs,c⟩,rfl,rfl,CZ⟩
 let lM:{u:aE F // u∈M}→Guard F L:=
  fun u=>(ld u.1 u.2).choose
 let sH:Finset (Guard F L):=M.attach.image lM
 let mO:Finset (Fin F.m):=Finset.univ.filter fun ao=>
  ∀ u∈M,¬ cf F u (bx F ao)
 let S:Finset (aH F L):=
  mO.map ⟨Sum.inl,Sum.inl_injective⟩∪sH.map ⟨Sum.inr,Sum.inr_injective⟩
 have lX:∀ ao,Sum.inl ao∈S↔ao∈mO:=by intro ao; simp [S]
 have lF:∀ q,Sum.inr q∈S↔q∈sH:=by intro q; simp [S]
 refine ⟨S,⟨?_,?_⟩,?_⟩
 ·intro a ha b hb k3
  cases a with
  | inl ℓ1=>
   cases b with
   | inl _=>exact k3
   | inr q=>
    have md:=(lX ℓ1).mp ha
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ((lF q).mp hb)
    have HQ:=(ld u.1 u.2).choose_spec.1
    have l6:cf F u.1 (bx F ℓ1):=HQ ▸ k3
    exact (Finset.mem_filter.mp md).2 u.1 u.2 l6
  | inr q1=>
   cases b with
   | inl ℓ2=>
    have md:=(lX ℓ2).mp hb
    obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ((lF q1).mp ha)
    have HQ:=(ld u.1 u.2).choose_spec.1
    have l6:cf F u.1 (bx F ℓ2):=HQ ▸ k3
    exact (Finset.mem_filter.mp md).2 u.1 u.2 l6
   | inr q2=>
    obtain ⟨u1,_,rfl⟩:=Finset.mem_image.mp ((lF q1).mp ha)
    obtain ⟨u2,_,rfl⟩:=Finset.mem_image.mp ((lF q2).mp hb)
    rcases k3 with ⟨xl,hcomp | ⟨oz,kE⟩⟩
    ·have In:u1.1≠u2.1:=fun h=>xl (by
      have:u1=u2:=Subtype.ext h; rw [this])
     have tJ:=(ld u1.1 u1.2).choose_spec.1
     have wE:=(ld u2.1 u2.2).choose_spec.1
     rw [tJ,wE] at hcomp
     exact s0 u1.1 u1.2 u2.1 u2.2 In hcomp
    ·set g1:=lM u1
     set g2:=lM u2
     have tJ:g1.b8=u1.1:=(ld u1.1 u1.2).choose_spec.1
     have wE:g2.b8=u2.1:=(ld u2.1 u2.2).choose_spec.1
     have FE:g1.jL=mX g1.lvl g1.node:=(ld u1.1 u1.2).choose_spec.2.1
     have Jv:g2.jL=mX g2.lvl g2.node:=(ld u2.1 u2.2).choose_spec.2.1
     let FA:Fin (F.r (g1.lvl.val+1)):=⟨g2.node.val,by rw [oz]; exact g2.node.isLt⟩
     have HX:g1.node∈slice g1.lvl:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,show g1.b8∈M from tJ ▸ u1.2⟩
     have vb:bf F g1.lvl FA=g2.b8:=by
      rcases g1 with ⟨j1,n1,s1,CS,c1⟩
      rcases g2 with ⟨j2,n2,s2,Io,c2⟩
      dsimp at oz
      subst oz
      rfl
     have IV:FA∈slice g1.lvl:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [vb,wE]; exact u2.2⟩
     have vJ:mX g1.lvl g1.node=mX g1.lvl FA:=by
      apply Fin.ext
      rw [← FE,kE,Jv]
      rcases g1 with ⟨j1,n1,s1,CS,c1⟩
      rcases g2 with ⟨j2,n2,s2,Io,c2⟩
      dsimp at oz
      subst oz
      rfl
     have Ih:g1.node=FA:=(nW g1.lvl).choose_spec.2 _ HX _ IV vJ
     have o8:u1.1=u2.1:=by
      rw [← tJ,← wE,← vb,← Ih]; rfl
     exact xl (by have:u1=u2:=Subtype.ext o8; change lM u1=lM u2; rw [this])
 ·intro v nD
  cases v with
  | inl ao=>
   have hnot:ao∉mO:=fun h=>nD ((lX ao).mpr h)
   simp only [mO,Finset.mem_filter,Finset.mem_univ,true_and,not_forall,not_not] at hnot
   obtain ⟨u,vY,ti⟩:=hnot
   let q:=lM ⟨u,vY⟩
   refine ⟨Sum.inr q,(lF q).mpr (Finset.mem_image.mpr ⟨⟨u,vY⟩,Finset.mem_attach _ _,rfl⟩),?_⟩
   change cf F q.b8 (bx F ao)
   rwa [(ld u vY).choose_spec.1]
  | inr q=>
   let ao:=jT F q.b8
   have yy:q.b6 ao:=(Finset.mem_filter.mp (jD F q.b8)).2
   by_cases md:ao∈mO
   ·exact ⟨Sum.inl ao,(lX ao).mpr md,yy⟩
   ·simp only [mO,Finset.mem_filter,Finset.mem_univ,true_and,not_forall,not_not] at md
    obtain ⟨u,vY,ti⟩:=md
    let q':=lM ⟨u,vY⟩
    have Ea:Sum.inr q'∈S:=
     (lF q').mpr (Finset.mem_image.mpr ⟨⟨u,vY⟩,Finset.mem_attach _ _,rfl⟩)
    refine ⟨Sum.inr q',Ea,fun heq=>nD (heq ▸ Ea),Or.inl ?_⟩
    rw [(ld u vY).choose_spec.1]
    exact df F ti yy
 ·intro v nD
  cases v with
  | inl ao=>
   have md:=(lX ao).mp nD
   intro uz
   obtain ⟨u,vY,ti⟩:=uG ao uz
   exact (Finset.mem_filter.mp md).2 u vY ti
  | inr q=>
   obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp ((lF q).mp nD)
   exact (ld u.1 u.2).choose_spec.2.2
lemma c4 (F:aj) (L:aB F) (dM:ℕ→ℕ)
  (D:Finset (aH F L))
  (l2:∀ j:Fin F.h,dO (F.r (j.val+1)) (F.K (j.val+1)) (dM (j.val+1)) (L j))
  (qY:bK F L dM D):
  ¬ bR (aR F L) D:=by
 intro nM
 obtain ⟨S,hS,lg⟩:=jm F L dM D l2 qY
 obtain ⟨v,nD,Ob⟩:=nM S hS
 exact lg v nD Ob
end aL
end
section
namespace aL
open scoped BigOperators
open Filter jZ.bs.aI
noncomputable section
lemma dg {X:Type*} [Fintype X] [DecidableEq X]
  {p:ℝ} (lq:0≤p) (ly:p≤1):
  ∑ W:Finset X,ah p W=1:=
 (aK (X:=X) p lq ly).total
lemma eJ {X Y:Type*} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] (e:X ≃ Y) (p:ℝ) (W:Finset X):
  ah p (W.map e.toEmbedding)=ah p W:=by
 rw [aG,aG,Finset.card_map,Fintype.card_congr e]
lemma eA {X Y:Type*} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y] (e:X ≃ Y) (p:ℝ) (E:Finset Y→Prop):
  af p E=af p (fun W=>E (W.map e.toEmbedding)):=by
 unfold af
 symm
 refine Finset.sum_bij (fun W _=>W.map e.toEmbedding) ?_ ?_ ?_ ?_
 ·intro _ _; exact Finset.mem_univ _
 ·intro W1 _ W2 _ h
  ext x
  simpa using Finset.ext_iff.mp h (e x)
 ·intro U _
  refine ⟨U.map e.symm.toEmbedding,Finset.mem_univ _,?_⟩
  ext y; simp
 ·intro W _
  dsimp only
  rw [eJ]
lemma gh {ι:Type*} [DecidableEq ι]
  (s:Finset ι) (f:ι→ℝ) (c:ℝ)
  (h0:∀ i∈s,0≤f i) (hle:∀ i∈s,f i≤c):
  ∏ i∈s,f i≤c ^ s.card:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>
  rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ']
  have tN:0≤f a:=h0 a (Finset.mem_insert_self a s)
  have Eo:f a≤c:=hle a (Finset.mem_insert_self a s)
  have HV:0≤∏ i∈s,f i:=
   Finset.prod_nonneg fun i hi=>h0 i (Finset.mem_insert_of_mem hi)
  have Gj:∏ i∈s,f i≤c ^ s.card:=
   ih (fun i hi=>h0 i (Finset.mem_insert_of_mem hi))
     (fun i hi=>hle i (Finset.mem_insert_of_mem hi))
  exact mul_le_mul Eo Gj HV (tN.trans Eo)
lemma di {X:Type*} [Fintype X] [DecidableEq X]
  {p:ℝ} (lq:0≤p) (ly:p≤1) (A:Finset X) (f g:Finset X→ℝ)
  (hf:∀ W,f W=f (W∩A)) (hg:∀ W,g W=g (W \ A)):
  ar p (fun W=>f W*g W)=
   ar p f*ar p g:=by
 let P1:={x:X // x∈A}
 let P2:={x:X // x∉A}
 let join:Finset P1×Finset P2→Finset X:=fun uv=>
  Finset.univ.filter fun x=>
   if hx:x∈A then (⟨x,hx⟩:P1)∈uv.1 else (⟨x,hx⟩:P2)∈uv.2
 have u4:∀ (U:Finset P1) (V:Finset P2),
   ah p (join (U,V))=ah p U*ah p V:=by
  intro U V
  unfold ah
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (·∈A)]
  congr 1
  ·symm
   refine Finset.prod_bij (fun (a:P1) _=>a.1) ?_ ?_ ?_ ?_
   ·intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.2⟩
   ·intro a1 _ a2 _ h; exact Subtype.ext h
   ·intro x hx; exact ⟨⟨x,(Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _,rfl⟩
   ·intro a _; simp [join,a.2]
  ·symm
   refine Finset.prod_bij (fun (b:P2) _=>b.1) ?_ ?_ ?_ ?_
   ·intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b.2⟩
   ·intro b1 _ b2 _ h; exact Subtype.ext h
   ·intro x hx; exact ⟨⟨x,(Finset.mem_filter.mp hx).2⟩,Finset.mem_univ _,rfl⟩
   ·intro b _; simp [join,b.2]
 have l9:∀ h:Finset X→ℝ,
   ar p h=
    ∑ U:Finset P1,∑ V:Finset P2,
     ah p U*ah p V*h (join (U,V)):=by
  intro h
  unfold ar
  rw [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij (fun uv _=>join uv) ?_ ?_ ?_ ?_
  ·intro _ _; exact Finset.mem_univ _
  ·rintro ⟨U1,V1⟩ _ ⟨U2,V2⟩ _ heq
   apply Prod.ext
   ·ext a; simpa [join,a.2] using Finset.ext_iff.mp heq a.1
   ·ext b; simpa [join,b.2] using Finset.ext_iff.mp heq b.1
  ·intro W _
   refine ⟨(Finset.univ.filter fun a : P1 => a.1 ∈ W,
            Finset.univ.filter fun b:P2=>b.1∈W),Finset.mem_univ _,?_⟩
   ext x; by_cases hx:x∈A<;>simp [join]
  ·rintro ⟨U,V⟩ _; rw [u4]
 let f':Finset P1→ℝ:=fun U=>f (join (U,∅))
 let g':Finset P2→ℝ:=fun V=>g (join (∅,V))
 have Fr:∀ U V,f (join (U,V))=f' U:=by
  intro U V
  dsimp only [f']
  rw [hf (join (U,V)),hf (join (U,∅))]
  congr 1; ext x; by_cases hx:x∈A<;>simp [join,hx]
 have DZ:∀ U V,g (join (U,V))=g' V:=by
  intro U V
  dsimp only [g']
  rw [hg (join (U,V)),hg (join (∅,V))]
  congr 1; ext x; by_cases hx:x∈A<;>simp [join,hx]
 rw [l9 (fun W=>f W*g W),l9 f,l9 g]
 simp_rw [Fr,DZ]
 have h1:∑ U:Finset P1,∑ V:Finset P2,ah p U*ah p V*f' U=
   ∑ U:Finset P1,ah p U*f' U:=by
  apply Finset.sum_congr rfl; intro U _
  have lL:∑ V:Finset P2,ah p U*ah p V*f' U=
    (ah p U*f' U)*∑ V:Finset P2,ah p V:=by
   rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun V _=>by ring
  rw [lL,dg (X:=P2) lq ly,mul_one]
 have h2:∑ U:Finset P1,∑ V:Finset P2,ah p U*ah p V*g' V=
   ∑ V:Finset P2,ah p V*g' V:=by
  have:∀ U:Finset P1,∑ V:Finset P2,ah p U*ah p V*g' V=
    ah p U*∑ V:Finset P2,ah p V*g' V:=by
   intro U; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro V _; ring
  simp_rw [this]
  rw [show (∑ U:Finset P1,ah p U*∑ V:Finset P2,ah p V*g' V)=
    (∑ U:Finset P1,ah p U)*∑ V:Finset P2,ah p V*g' V from
   (Finset.sum_mul _ _ _).symm,dg (X:=P1) lq ly,one_mul]
 rw [h1,h2,Finset.sum_mul]
 apply Finset.sum_congr rfl; intro U _
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl; intro V _
 ring
lemma g8 {X ι:Type*} [Fintype X] [DecidableEq X]
  [DecidableEq ι] {p:ℝ} (lq:0≤p) (ly:p≤1)
  (S:Finset ι) (B:ι→Finset X) (lg:(S:Set ι).PairwiseDisjoint B)
  (E:ι→Finset X→Prop)
  (o4:∀ i∈S,∀ W,E i W↔E i (W∩B i)):
  af p (fun W=>∀ i∈S,E i W)=
   ∏ i∈S,af p (E i):=by
 induction S using Finset.induction_on with
 | empty=>
  simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,Finset.prod_empty]
  exact (aK (X:=X) p lq ly).jO
 | @insert a s ha ih=>
  rw [Finset.prod_insert ha]
  have ye:(s:Set ι).PairwiseDisjoint B:=
   lg.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
  have qR:∀ i∈s,∀ W,E i W↔E i (W∩B i):=
   fun i hi=>o4 i (Finset.mem_insert_of_mem hi)
  let f:Finset X→ℝ:=fun W=>if E a W then 1 else 0
  let g:Finset X→ℝ:=fun W=>if ∀ i∈s,E i W then 1 else 0
  have hf:∀ W,f W=f (W∩B a):=by
   intro W; simp only [f,← o4 a (Finset.mem_insert_self a s) W]
  have hg:∀ W,g W=g (W \ B a):=by
   intro W; simp only [g]
   have s9:(∀ i∈s,E i W)↔(∀ i∈s,E i (W \ B a)):=by
    apply forall₂_congr; intro i hi
    rw [qR i hi W,qR i hi (W \ B a)]
    have DY:Disjoint (B i) (B a):=
     lg (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) (fun h=>ha (h ▸ hi))
    have heq:(W \ B a)∩B i=W∩B i:=by
     ext x; simp only [Finset.mem_inter,Finset.mem_sdiff]
     exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,Finset.disjoint_left.mp DY h.2⟩,h.2⟩⟩
    rw [heq]
   simp [s9]
  rw [aN (P:=fun W=>∀ i∈insert a s,E i W),
   aN (P:=E a),← ih ye qR,
   aN (P:=fun W=>∀ i∈s,E i W)]
  have CE:ar p (fun W=>if ∀ i∈insert a s,E i W then (1:ℝ) else 0)=
    ar p (fun W=>f W*g W):=by
   unfold ar
   apply Finset.sum_congr rfl; intro W _; congr 1
   simp only [f,g,Finset.mem_insert,forall_eq_or_imp]
   by_cases h1:E a W<;>by_cases h2:∀ i∈s,E i W<;>simp [h1,h2]
  have Dx:=di lq ly (B a) f g hf hg
  have Ms:ar p f=ar p (fun W=>if E a W then 1 else 0):=rfl
  have LU:ar p g=ar p (fun W=>if ∀ i∈s,E i W then 1 else 0):=rfl
  convert CE.trans (Dx.trans (by rw [Ms,LU]))
lemma dh {V C:Type*} [Fintype V] [Fintype C]
  [DecidableEq V] [DecidableEq C] {p:ℝ} (lq:0≤p) (ly:p≤1)
  (E:Finset V→Prop):
  af (X := V × C) p
      (fun W=>E (Finset.univ.filter fun v=>∃ c:C,(v,c)∈W))=
   af (X:=V) (1-(1-p) ^ Fintype.card C) E:=by
 let supp:(V→Finset C)→Finset V:=fun φ=>Finset.univ.filter fun v=>(φ v).Nonempty
 let toSet:(V→Finset C)→Finset (V×C):=fun φ=>Finset.univ.filter fun x=>x.2∈φ x.1
 have Mt:∀ φ:V→Finset C,
   ah p (toSet φ)=∏ v:V,ah p (φ v):=by
  intro φ
  unfold ah
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro v _
  apply Finset.prod_congr rfl; intro c _
  simp [toSet]
 have uB:∀ φ:V→Finset C,
   (Finset.univ.filter fun v=>∃ c:C,(v,c)∈toSet φ)=supp φ:=by
  intro φ; ext v
  simp only [supp,toSet,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl
 have wj:af (X:=V×C) p
    (fun W=>E (Finset.univ.filter fun v=>∃ c:C,(v,c)∈W))=
   ∑ φ:V→Finset C,if E (supp φ) then ∏ v:V,ah p (φ v) else 0:=by
  unfold af
  symm
  refine Finset.sum_bij (fun φ _=>toSet φ) ?_ ?_ ?_ ?_
  ·intro _ _; exact Finset.mem_univ _
  ·intro OB _ OE _ h
   funext v; ext c
   simpa [toSet] using Finset.ext_iff.mp h (v,c)
  ·intro W _
   refine ⟨fun v=>Finset.univ.filter fun c=>(v,c)∈W,Finset.mem_univ _,?_⟩
   ext ⟨v,c⟩; simp [toSet]
  ·intro φ _
   dsimp only
   simp only [uB,Mt]
 have zD:∀ D:Finset V,
   (∑ φ:V→Finset C,if supp φ=D then ∏ v:V,ah p (φ v) else 0)=
     ah (1-(1-p) ^ Fintype.card C) D:=by
  intro D
  have nw:∀ φ:V→Finset C,
    (if supp φ=D then ∏ v:V,ah p (φ v) else 0)=
      ∏ v:V,if ((φ v).Nonempty↔v∈D) then ah p (φ v) else 0:=by
   intro φ
   by_cases h:supp φ=D
   ·rw [if_pos h]
    apply Finset.prod_congr rfl; intro v _
    have hv:(φ v).Nonempty↔v∈D:=by rw [← h]; simp [supp]
    rw [if_pos hv]
   ·rw [if_neg h]
    have hex:∃ v:V,¬ ((φ v).Nonempty↔v∈D):=by
     by_contra mI; push Not at mI
     exact h (by ext v; simpa [supp] using mI v)
    obtain ⟨v0,N7⟩:=hex
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ v0) (if_neg N7)
  simp_rw [nw]
  rw [← Fintype.prod_sum (fun (v:V) (S:Finset C)=>
   if (S.Nonempty↔v∈D) then ah p S else 0)]
  show _=∏ v:V,if v∈D then (1-(1-p) ^ Fintype.card C) else 1-(1-(1-p) ^ Fintype.card C)
  apply Finset.prod_congr rfl; intro v _
  have pM:ah p (∅:Finset C)=(1-p) ^ Fintype.card C:=by
   rw [aG]; simp
  have ue:∑ S:Finset C,ah p S=1:=dg lq ly
  by_cases hv:v∈D
  ·rw [if_pos hv]
   have h1:∀ S:Finset C,
     (if (S.Nonempty↔v∈D) then ah p S else 0)=
       ah p S-(if S=∅ then ah p S else 0):=by
    intro S
    by_cases hS:S=∅
    ·simp [hS,hv]
    ·simp [hS,hv,Finset.nonempty_iff_ne_empty.mpr hS]
   rw [Finset.sum_congr rfl fun S _=>h1 S,Finset.sum_sub_distrib,ue,
    Finset.sum_ite_eq',if_pos (Finset.mem_univ _),pM]
  ·rw [if_neg hv]
   have h1:∀ S:Finset C,
     (if (S.Nonempty↔v∈D) then ah p S else 0)=
       if S=∅ then ah p S else 0:=by
    intro S
    by_cases hS:S=∅
    ·simp [hS,hv]
    ·simp [hS,hv,Finset.nonempty_iff_ne_empty.mpr hS]
   rw [Finset.sum_congr rfl fun S _=>h1 S,Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _),pM]
   ring
 rw [wj]
 have zI:∀ φ:V→Finset C,
   (if E (supp φ) then ∏ v:V,ah p (φ v) else 0)=
     ∑ D:Finset V,if E D then (if supp φ=D then ∏ v:V,ah p (φ v) else 0) else 0:=by
  intro φ
  rw [Finset.sum_eq_single (supp φ)]
  ·simp
  ·intro D _ la; simp [Ne.symm la]
  ·intro h; exact absurd (Finset.mem_univ _) h
 simp_rw [zI]
 rw [Finset.sum_comm]
 unfold af
 apply Finset.sum_congr rfl; intro D _
 by_cases Oa:E D<;>simp [Oa,zD D]
def db (F:aj) (L:aB F) (u:aE F):Finset (aH F L):=
 if h0:u.1.val=0 then
  {Sum.inl ⟨u.2.val,by simpa [h0,aj.r_zero] using u.2.isLt⟩}
 else
  Finset.univ.filter fun v=>∃ g:Guard F L,v=Sum.inr g∧g.b8=u
lemma g4 (F:aj) (L:aB F)
  {u1 u2:aE F} (la:u1≠u2):
  Disjoint (db F L u1) (db F L u2):=by
 rw [Finset.disjoint_left]
 intro v h1 h2
 unfold db at h1 h2
 by_cases z1:u1.1.val=0<;>by_cases z2:u2.1.val=0
 ·simp only [z1,z2,dite_true,Finset.mem_singleton] at h1 h2
  have tR:=congrArg Fin.val (Sum.inl.inj (h1.symm.trans h2))
  dsimp at tR
  rcases u1 with ⟨⟨i1,Ox⟩,x1⟩; rcases u2 with ⟨⟨i2,Oq⟩,x2⟩
  dsimp at z1 z2 tR; subst z1; subst z2
  exact la (Sigma.ext rfl (heq_of_eq (Fin.ext tR)))
 ·simp only [z1,z2,dite_true,dite_false,Finset.mem_singleton,Finset.mem_filter] at h1 h2
  obtain ⟨_,g,hg,_⟩:=h2
  exact Sum.inl_ne_inr (h1.symm.trans hg)
 ·simp only [z1,z2,dite_true,dite_false,Finset.mem_singleton,Finset.mem_filter] at h1 h2
  obtain ⟨_,g,hg,_⟩:=h1
  exact Sum.inl_ne_inr (h2.symm.trans hg)
 ·simp only [z1,z2,dite_false,Finset.mem_filter] at h1 h2
  obtain ⟨_,g1,IJ,tJ⟩:=h1
  obtain ⟨_,g2,Ii,wE⟩:=h2
  have:g1=g2:=Sum.inr.inj (IJ.symm.trans Ii)
  exact la (tJ.symm.trans (this ▸ wE))
lemma i6 (F:aj) (L:aB F)
  (u:aE F) (D:Finset (aH F L)):
  aM F L D u↔aM F L (D∩db F L u) u:=by
 rcases u with ⟨⟨k,hk⟩,x⟩
 cases k with
 | zero=>
  let ao:Fin F.m:=⟨x.val,x.isLt⟩
  have o8:(⟨⟨0,hk⟩,x⟩:aE F)=bx F ao:=rfl
  rw [o8,dG,dG]
  simp [db,bx]
 | succ k'=>
  let j:Fin F.h:=⟨k',by omega⟩
  let x':Fin (F.r (j.val+1)):=⟨x.val,x.isLt⟩
  have o8:(⟨⟨k'+1,hk⟩,x⟩:aE F)=bf F j x':=rfl
  rw [o8,cQ,cQ]
  have u5:bk F L (D∩db F L (bf F j x')) j x'=
    bk F L D j x':=by
   ext s
   simp only [bk,Finset.mem_filter,Finset.mem_inter]
   apply and_congr_right; intro _
   apply exists_congr; intro Nk
   apply exists_congr; intro c
   have mg:(Sum.inr ⟨j,x',s,Nk,c⟩:aH F L)∈db F L (bf F j x'):=by
    unfold db
    rw [dif_neg (by dsimp [bf]; omega)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,rfl,rfl⟩
   simp [mg]
  rw [u5]
lemma e5 (F:aj) (L:aB F)
  (hL:∀ j x,(L j x).card=16) (_hw0:F.w 0=1)
  {q:ℝ} (oB:0≤q) (tl:q≤1) (u:aE F):
  af (X:=aH F L) q (fun D=>¬ aM F L D u)≤
   (if u.1.val=0 then q else (2:ℝ) ^ 16*q ^ (8*F.w u.1.val)):=by
 let μ:=aK (X:=aH F L) q oB tl
 rcases u with ⟨⟨k,hk⟩,x⟩
 cases k with
 | zero=>
  dsimp only
  rw [if_pos rfl]
  let ao:Fin F.m:=⟨x.val,x.isLt⟩
  have o8:(⟨⟨0,hk⟩,x⟩:aE F)=bx F ao:=rfl
  rw [o8]
  have s9:∀ D:Finset (aH F L),
    ¬ aM F L D (bx F ao)↔({Sum.inl ao}:Finset (aH F L))⊆D:=by
   intro D; simp [dG]
  have heq:af q (fun D=>¬ aM F L D (bx F ao))=
    af q (fun D=>({Sum.inl ao}:Finset (aH F L))⊆D):=
   Finset.sum_congr rfl fun D _=>by simp [s9 D]
  rw [heq,a6 q {Sum.inl ao}]
  simp
 | succ k'=>
  dsimp only
  rw [if_neg (by omega:¬ k'+1=0)]
  let j:Fin F.h:=⟨k',by omega⟩
  let x':Fin (F.r (j.val+1)):=⟨x.val,x.isLt⟩
  have o8:(⟨⟨k'+1,hk⟩,x⟩:aE F)=bf F j x':=rfl
  rw [o8]
  let rK:Fin (F.K (j.val+1))→Finset (aH F L)→Prop:=fun s D=>
   ∀ (hs:s∈L j x') (c:Fin (F.w (j.val+1))),Sum.inr ⟨j,x',s,hs,c⟩∈D
  have himp:∀ D,¬ aM F L D (bf F j x')→
    8≤((L j x').filter fun s=>rK s D).card:=by
   intro D qM
   rw [cQ] at qM
   have l4:(bk F L D j x').card+((L j x').filter fun s=>rK s D).card=16:=by
    rw [← hL j x',← Finset.card_union_of_disjoint]
    ·congr 1; ext s
     simp only [Finset.mem_union,bk,Finset.mem_filter,rK]
     constructor
     ·rintro (⟨h,_⟩ | ⟨h,_⟩)<;>exact h
     ·intro hs
      by_cases hc:∃ c:Fin (F.w (j.val+1)),Sum.inr ⟨j,x',s,hs,c⟩∉D
      ·exact Or.inl ⟨hs,hs,hc⟩
      ·push Not at hc; exact Or.inr ⟨hs,fun _ c=>hc c⟩
    ·rw [Finset.disjoint_left]; intro s h1 h2
     obtain ⟨hs,c,hc⟩:=(Finset.mem_filter.mp h1).2
     exact hc ((Finset.mem_filter.mp h2).2 hs c)
   omega
  have pT:∀ T∈(L j x').powersetCard 8,
    μ.au (fun D=>∀ s∈T,rK s D)≤q ^ (8*F.w (k'+1)):=by
   intro T hT
   obtain ⟨oe,mZ⟩:=Finset.mem_powersetCard.mp hT
   let IE:{s:Fin (F.K (j.val+1)) // s∈T}×Fin (F.w (j.val+1))→aH F L:=
    fun p=>Sum.inr ⟨j,x',p.1.1,oe p.1.2,p.2⟩
   have vK:Function.Injective IE:=by
    rintro ⟨⟨s1,_⟩,c1⟩ ⟨⟨s2,_⟩,c2⟩ heq
    simp only [IE,Sum.inr.injEq,Guard.mk.injEq] at heq
    obtain ⟨_,_,hs,hc⟩:=heq
    exact Prod.ext (Subtype.ext (eq_of_heq hs)) (eq_of_heq hc)
   let GT:Finset (aH F L):=(T.attach ×ˢ Finset.univ).image IE
   have vi:GT.card=8*F.w (k'+1):=by
    rw [Finset.card_image_of_injective _ vK,Finset.card_product,
     Finset.card_attach,mZ,Finset.card_univ,Fintype.card_fin]
   have k8:∀ D,(∀ s∈T,rK s D)→GT⊆D:=by
    intro D hD v hv
    obtain ⟨⟨⟨s,Kc⟩,c⟩,_,rfl⟩:=Finset.mem_image.mp hv
    exact hD s Kc (oe Kc) c
   calc μ.au (fun D=>∀ s∈T,rK s D)
     ≤μ.au (fun D=>GT⊆D):=μ.aO k8
    _=q ^ GT.card:=a6 q GT
    _=q ^ (8*F.w (k'+1)):=by rw [vi]
  have hbound:=bH μ (L j x') rK 8 (q ^ (8*F.w (k'+1))) pT
  calc af q (fun D=>¬ aM F L D (bf F j x'))
    ≤(Nat.choose (L j x').card 8:ℝ)*q ^ (8*F.w (k'+1)):=
        (μ.aO fun D hD=>by convert himp D hD).trans hbound
   _ ≤ (2 : ℝ) ^ 16 * q ^ (8 * F.w (k' + 1)) := by
        rw [hL j x']
        exact mul_le_mul_of_nonneg_right (choose_le_two_pow 16 8) (pow_nonneg oB _)
lemma i4 {b:ℕ} {z:ℝ} (P:aP b z)
  (L:aB (aj.bj P))
  (hL:∀ j x,(L j x).card=16)
  {q:ℝ} (oB:0≤q) (hq:q≤1/(b:ℝ) ^ 39) (tl:q≤1)
  (j:Fin (aj.bj P).h):
  af (X := aH (aj.bj P) L) q
      (fun D=>¬ (Finset.univ.filter fun x:Fin ((aj.bj P).r j.val)=>
        ¬ aM (aj.bj P) L D ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,x⟩).card≤
         P.dM (j.val+1))≤
   Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7))):=by
 let F:=aj.bj P
 have lR:=P.hb
 let μ:=aK (X:=aH F L) q oB tl
 set t:ℕ:=P.dM (j.val+1)+1
 have tJ:1≤t:=Nat.succ_pos _
 let E:Fin (F.r j.val)→Finset (aH F L)→Prop:=
  fun x D=>¬ aM F L D ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,x⟩
 have A0:∀ x:Fin (F.r j.val),
   af q (E x)≤(1/(b:ℝ) ^ 39) ^ (P.w j.val):=by
  intro x
  have h0:=e5 F L hL rfl oB tl ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,x⟩
  by_cases Gt:j.val=0
  ·dsimp only at h0; rw [if_pos Gt] at h0
   rw [Gt]; simpa [aP.w,b4] using h0.trans hq
  ·dsimp only at h0; rw [if_neg Gt] at h0
   refine h0.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ oB hq _) (by positivity)).trans ?_)
   exact P.eU
 have pT:∀ T∈(Finset.univ:Finset (Fin (F.r j.val))).powersetCard t,
   μ.au (fun D=>∀ x∈T,E x D)≤((1/(b:ℝ) ^ 39) ^ (P.w j.val)) ^ t:=by
  intro T hT
  have mZ:T.card=t:=(Finset.mem_powersetCard.mp hT).2
  let B:Fin (F.r j.val)→Finset (aH F L):=
   fun x=>db F L ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,x⟩
  have lg:(T:Set (Fin (F.r j.val))).PairwiseDisjoint B:=by
   intro x1 _ x2 _ la
   exact g4 F L fun h=>la (eq_of_heq (Sigma.ext_iff.mp h).2)
  have o4:∀ x∈T,∀ D,E x D↔E x (D∩B x):=fun x _ D=>
   not_congr (i6 F L _ D)
  rw [show μ.au (fun D=>∀ x∈T,E x D)=∏ x∈T,af q (E x) from
   g8 oB tl T B lg E o4]
  rw [← mZ]
  exact gh T _ _ (fun x _=>μ.bD (E x)) (fun x _=>A0 x)
 have qg:=bH μ Finset.univ E t _ pT
 have oh:μ.au (fun D=>¬ (Finset.univ.filter fun x=>E x D).card≤P.dM (j.val+1))≤
   (Nat.choose (P.r j.val) t:ℝ)*((1/(b:ℝ) ^ 39) ^ (P.w j.val)) ^ t:=by
  have oj:(Finset.univ:Finset (Fin (F.r j.val))).card=P.r j.val:=Fintype.card_fin _
  rw [oj] at qg
  refine (μ.aO fun D hD=>?_).trans qg
  have rJ:t≤(Finset.univ.filter fun x=>E x D).card:=by omega
  convert rJ
 have pF:0<P.eZ (j.val+1):=by
  unfold aP.eZ
  have:(0:ℝ)<(P.r (j.val+1):ℝ):=by exact_mod_cast P.r_pos _
  positivity
 have yp:P.eZ (j.val+1)<(t:ℝ):=P.iE (j.val+1)
 have mG:Real.exp 1*(P.r j.val:ℝ)/(t:ℝ)*(1/(b:ℝ) ^ 39) ^ (P.w j.val)≤
   Real.exp (-(P.w j.val:ℝ)):=by
  have hdiv:Real.exp 1*(P.r j.val:ℝ)/(t:ℝ)≤
    Real.exp 1*(P.r j.val:ℝ)/P.eZ (j.val+1):=
   div_le_div_of_nonneg_left (by positivity) pF yp.le
  have o9:Real.exp 1*(P.r j.val:ℝ)/P.eZ (j.val+1)=
    Real.exp 1*(b:ℝ) ^ 9*(((j.val+2:ℕ):ℝ) ^ 5):=by
   rw [P.gU j.isLt]
   have Fl:(P.r j.val:ℝ)≠0:=(Nat.cast_pos.mpr (P.r_pos j.val)).ne'
   field_simp
  rw [o9] at hdiv
  exact (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans (P.i8 j.val)
 calc μ.au (fun D=>¬ (Finset.univ.filter fun x=>E x D).card≤P.dM (j.val+1))
   ≤(Real.exp 1*(P.r j.val:ℝ)/(t:ℝ)) ^ t*((1/(b:ℝ) ^ 39) ^ (P.w j.val)) ^ t:=
       oh.trans (mul_le_mul_of_nonneg_right (cX (P.r j.val) t tJ) (by positivity))
  _ = (Real.exp 1 * (P.r j.val : ℝ) / (t : ℝ) * (1 / (b : ℝ) ^ 39) ^ (P.w j.val)) ^ t :=
       (mul_pow _ _ t).symm
  _≤(Real.exp (-(P.w j.val:ℝ))) ^ t:=pow_le_pow_left₀ (by positivity) mG t
  _=Real.exp (-((t:ℝ)*(P.w j.val:ℝ))):=by rw [← Real.exp_nat_mul]; ring_nf
  _≤Real.exp (-(P.eZ (j.val+1)*(P.w j.val:ℝ))):=by
       apply Real.exp_le_exp.mpr
       have:0≤(P.w j.val:ℝ):=Nat.cast_nonneg _
       nlinarith
  _≤Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7))):=by
       apply Real.exp_le_exp.mpr; rw [neg_div]; linarith [P.gR j.isLt]
lemma il {b : ℕ} {z : ℝ} (P : aP b z)
  (L:aB (aj.bj P))
  (hL:∀ j x,(L j x).card=16)
  {q:ℝ} (oB:0≤q) (hq:q≤1/(b:ℝ) ^ 39):
  af (X := aH (aj.bj P) L) q
      (fun D=>¬ bK (aj.bj P) L P.dM D)≤
   Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*((P.h:ℝ)+2) ^ 12)):=by
 let F:=aj.bj P
 have lR:=P.hb
 have vC:1/(b:ℝ) ^ 39≤1:=by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by exact_mod_cast (show 1≤b by omega))
 have tl:q≤1:=hq.trans vC
 let μ:=aK (X:=aH F L) q oB tl
 have Dz:μ.au (fun D=>¬ ∀ u:aE F,u.1.val=F.h→aM F L D u)≤
   (P.R:ℝ)*Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8))):=by
  have himp:∀ D,(¬ ∀ u:aE F,u.1.val=F.h→aM F L D u)→
    ∃ x:Fin (F.r F.h),¬ aM F L D ⟨⟨F.h,Nat.lt_succ_self _⟩,x⟩:=by
   intro D hD; push Not at hD
   obtain ⟨⟨⟨k,hk⟩,x⟩,yP,qM⟩:=hD
   dsimp at yP; subst yP; exact ⟨x,qM⟩
  have h1:=P.fk
  calc μ.au (fun D=>¬ ∀ u:aE F,u.1.val=F.h→aM F L D u)
    ≤μ.au (fun D=>∃ x:Fin (F.r F.h),¬ aM F L D ⟨⟨F.h,Nat.lt_succ_self _⟩,x⟩):=
        μ.aO himp
   _≤∑ x:Fin (F.r F.h),μ.au (fun D=>¬ aM F L D ⟨⟨F.h,Nat.lt_succ_self _⟩,x⟩):=
        aU μ _
   _≤∑ _x:Fin (F.r F.h),
        Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8))):=by
        apply Finset.sum_le_sum; intro x _
        have hn:=e5 F L hL rfl oB tl ⟨⟨F.h,Nat.lt_succ_self _⟩,x⟩
        dsimp only at hn; rw [if_neg (show F.h≠0 by dsimp [F]; omega)] at hn
        calc af q (fun D=>¬ aM F L D ⟨⟨F.h,Nat.lt_succ_self _⟩,x⟩)
          ≤(2:ℝ) ^ 16*(1/(b:ℝ) ^ 39) ^ (8*P.w P.h):=
              hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ oB hq _) (by positivity))
         _≤(1/(b:ℝ) ^ 39) ^ (P.w P.h):=P.eU
         _≤Real.exp (-(P.w P.h:ℝ)):=P.fH (P.w P.h)
         _≤Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8))):=by
              apply Real.exp_le_exp.mpr; rw [neg_div]; linarith [P.kB]
   _ = (P.R : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 22 * (((P.h + 2 : ℕ) : ℝ) ^ 8))) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,aj.kH]; rfl
 let mK:Fin F.h→Finset (aH F L)→Prop:=fun j D=>
  ¬ (Finset.univ.filter fun x:Fin (F.r j.val)=>
   ¬ aM F L D ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,x⟩).card≤P.dM (j.val+1)
 have qa:μ.au (fun D=>∃ j:Fin F.h,mK j D)≤
   (P.h:ℝ)*Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7))):=by
  calc μ.au (fun D=>∃ j:Fin F.h,mK j D)
    ≤∑ j:Fin F.h,μ.au (mK j):=aU μ mK
   _≤∑ _j:Fin F.h,Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 15*(((P.h+2:ℕ):ℝ) ^ 7))):=
        Finset.sum_le_sum fun j _=>i4 P L hL oB hq tl j
   _ = (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl
 have uj:∀ D,¬ bK F L P.dM D→
   (∃ j:Fin F.h,mK j D)∨(¬ ∀ u:aE F,u.1.val=F.h→aM F L D u):=by
  intro D hD; unfold bK at hD
  by_cases hr:∀ u:aE F,u.1.val=F.h→aM F L D u
  ·left; push Not at hD; obtain ⟨j,hj⟩:=hD hr; exact ⟨j,by dsimp [mK]; omega⟩
  ·exact Or.inr hr
 calc af q (fun D=>¬ bK F L P.dM D)
   ≤μ.au (fun D=>(∃ j:Fin F.h,mK j D)∨
       (¬ ∀ u:aE F,u.1.val=F.h→aM F L D u)):=μ.aO uj
  _≤μ.au (fun D=>∃ j:Fin F.h,mK j D)+
       μ.au (fun D=>¬ ∀ u:aE F,u.1.val=F.h→aM F L D u):=
       μ.e9 _ _
  _ ≤ (P.h : ℝ) * Real.exp (-(P.m : ℝ) / ((b : ℝ) ^ 15 * (((P.h + 2 : ℕ) : ℝ) ^ 7))) +
        (P.R:ℝ)*Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 22*(((P.h+2:ℕ):ℝ) ^ 8))):=
       add_le_add qa Dz
  _≤Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*(((P.h+2:ℕ):ℝ) ^ 12))):=P.j8
  _=Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*((P.h:ℝ)+2) ^ 12)):=by push_cast; rfl
lemma dT {b:ℕ} {z:ℝ} (P:aP b z):
  ∃ L:aB (aj.bj P),
   ∀ j:Fin P.h,dO (P.r (j.val+1)) (P.K (j.val+1)) (P.dM (j.val+1)) (L j):=by
 have hex:∀ j:Fin P.h,∃ Lj,
   dO (P.r (j.val+1)) (P.K (j.val+1)) (P.dM (j.val+1)) Lj:=fun j=>
  iV (P.r (j.val+1)) (P.K (j.val+1)) (P.dM (j.val+1))
   (P.ic j.isLt) (P.kA j.isLt) (P.ki j.isLt)
 exact ⟨fun j=>(hex j).choose,fun j=>(hex j).choose_spec⟩
lemma je:
  ∀ᶠ b:ℕ in atTop,∀ z:ℝ,(b:ℝ)^100≤z→
   ∃ (m h g n:ℕ) (F:a7 b n),
    (1-1/(b:ℝ)^10)*z≤(m:ℝ)∧(m:ℝ)≤z∧
    10≤h∧(h:ℝ)≤Real.log m∧
    16*(m:ℝ)/(b:ℝ)^6≤(g:ℝ)∧
    (g:ℝ)≤64*(m:ℝ)/(b:ℝ)^6∧
    F.b3.card=b*m∧
    (∀ j,(F.bb j).card=m∧(F.a5 j).card=g)∧
    F.Valid∧F.cE (2*(m:ℝ))∧
    cy F.graph (1/(b:ℝ)^40)≤
     Real.exp (-(m:ℝ)/((b:ℝ)^30*((h:ℝ)+2)^12)):=by
 rw [Filter.eventually_atTop]
 refine ⟨1000,fun b hb z hz=>?_⟩
 let P:=e7 b z hb hz
 let FS:=aj.bj P
 obtain ⟨L,l2⟩:=dT P
 have sW:∀ j x,(L j x).card=16:=fun j=>(l2 j).1
 refine ⟨P.m,P.h,P.g,iB FS L b,aC FS L b,
  P.kY,P.kk,P.fk,P.jx,P.k1,P.kW,
  eK FS L b,
  fun j=>⟨d5 FS L b j,dW FS L b sW j⟩,
  gH FS L b,
  e8 FS L b P.fZ,?_⟩
 set p:ℝ:=1/(b:ℝ) ^ 40
 have r4:(0:ℝ)<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
 have lq:0≤p:=by positivity
 have ly:p≤1:=by
  simp only [p]; rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by exact_mod_cast (show 1≤b by omega))
 set q:ℝ:=1-(1-p) ^ b
 have oB:0≤q:=by
  simp only [q]
  linarith [pow_le_one₀ (by linarith:0≤1-p) (by linarith:1-p≤1) (n:=b)]
 have Fm:q≤1/(b:ℝ) ^ 39:=by
  have Ko:1-(b:ℝ)*p≤(1-p) ^ b:=by
   have h:=one_add_mul_le_pow (by linarith:(-2:ℝ)≤-p) b
   rwa [show (1:ℝ)+-p=1-p by ring,show (1:ℝ)+(b:ℝ)*-p=1-(b:ℝ)*p by ring] at h
  have xD:(b:ℝ)*p=1/(b:ℝ) ^ 39:=by simp only [p]; field_simp
  simp only [q]; linarith
 rw [bI,eA (liftEquiv FS L b)]
 have DF:∀ W:Finset (dk FS L b),
   bR (aC FS L b).graph (W.map (liftEquiv FS L b).toEmbedding)→
    ¬ bK FS L P.dM (cF W):=by
  intro W hW
  have Kh:bR (bq FS L b) W:=by
   have h:=(fQ FS L b (W.map (liftEquiv FS L b).toEmbedding)).mp hW
   have heq:(W.map (liftEquiv FS L b).toEmbedding).map (liftEquiv FS L b).symm.toEmbedding=W:=by
    ext x; simp
   rwa [heq] at h
  exact fun qY=>c4 FS L P.dM (cF W) l2 qY
   (eI FS L b (by omega) W Kh)
 have Cx:af (X:=dk FS L b) p
    (fun W=>¬ bK FS L P.dM (cF W))=
   af (X:=aH FS L) q (fun D=>¬ bK FS L P.dM D):=by
  have h:=dh (V:=aH FS L) (C:=Fin b) lq ly
   (fun D=>¬ bK FS L P.dM D)
  rw [Fintype.card_fin] at h
  refine (Finset.sum_congr rfl fun W _=>?_).trans (h.trans (Finset.sum_congr rfl fun D _=>?_))
  ·have H5:cF W=Finset.univ.filter fun v=>∃ c:Fin b,(v,c)∈W:=by
    ext v; simp [cF]
   dsimp only
   simp only [H5]
   convert rfl
  ·convert rfl
 calc af p
       (fun W=>bR (aC FS L b).graph (W.map (liftEquiv FS L b).toEmbedding))
   ≤af p (fun W=>¬ bK FS L P.dM (cF W)):=
       (aK p lq ly).aO DF
  _=af (X:=aH FS L) q (fun D=>¬ bK FS L P.dM D):=Cx
  _≤Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*((P.h:ℝ)+2) ^ 12)):=
       il P L sW oB Fm
end
end aL
end
section
namespace aL
open Filter jZ.bs.aI
open scoped BigOperators Classical
noncomputable section
lemma gQ {b a m h t:ℕ}
  (hb:1000≤b) (ha:10≤a)
  (ma:0< m) (nH:(m:ℝ)≤(a:ℝ)) (m4:(a:ℝ)/2≤(m:ℝ))
  (I6:10≤h) (zW:(h:ℝ)≤Real.log (m:ℝ))
  (hpow:(1/(b:ℝ) ^ 39) ^ t≤Real.exp (-(m:ℝ)/((b:ℝ) ^ 30*((h:ℝ)+2) ^ 12))):
  (1/(8*(39*Real.log (b:ℝ))*(b:ℝ) ^ 30*(2:ℝ) ^ 12))*
    (a:ℝ)/(Real.log (a:ℝ)) ^ 12<(t:ℝ):=by
 have k6:(0:ℝ)<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
 have pA:(1:ℝ)<(b:ℝ):=by exact_mod_cast (show 1<b by omega)
 have pF:(0:ℝ)<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
 have zv:(1:ℝ)<(a:ℝ):=by exact_mod_cast (show 1<a by omega)
 have r7:(0:ℝ)<(m:ℝ):=by exact_mod_cast ma
 have uX:0<Real.log (b:ℝ):=Real.log_pos pA
 have I7:0<Real.log (a:ℝ):=Real.log_pos zv
 set q:ℝ:=1/(b:ℝ) ^ 39
 have jd:0<q:=by positivity
 have oJ:Real.log (q ^ t)≤-(m:ℝ)/((b:ℝ) ^ 30*((h:ℝ)+2) ^ 12):=by
  have h1:=Real.log_le_log (pow_pos jd t) hpow
  rwa [Real.log_exp] at h1
 have Ch:Real.log q=-(39*Real.log (b:ℝ)):=by
  simp only [q,one_div,Real.log_inv,Real.log_pow]
  push_cast; ring
 rw [Real.log_pow,Ch] at oJ
 have nE:(m:ℝ)/((b:ℝ) ^ 30*((h:ℝ)+2) ^ 12)≤
   (t:ℝ)*(39*Real.log (b:ℝ)):=by
  rw [neg_div] at oJ
  linarith
 have Cv:(h:ℝ)≤Real.log (a:ℝ):=zW.trans (Real.log_le_log r7 nH)
 have rk:(h:ℝ)+2≤2*Real.log (a:ℝ):=by
  have:(10:ℝ)≤(h:ℝ):=by exact_mod_cast I6
  linarith
 have A7:((h:ℝ)+2) ^ 12≤(2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12:=by
  calc ((h : ℝ) + 2) ^ 12 ≤ (2 * Real.log (a : ℝ)) ^ 12 :=
        pow_le_pow_left₀ (by positivity) rk 12
   _=(2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12:=mul_pow _ _ _
 have s5:0<(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12:=by positivity
 have tw:0<(b:ℝ) ^ 30*((2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12):=by positivity
 have wT:(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12≤
   (b:ℝ) ^ 30*((2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12):=
  mul_le_mul_of_nonneg_left A7 (by positivity)
 have NA:(a:ℝ)/2/((b:ℝ) ^ 30*((2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12))≤
   (t:ℝ)*(39*Real.log (b:ℝ)):=by
  calc (a : ℝ) / 2 / ((b : ℝ) ^ 30 * ((2 : ℝ) ^ 12 * (Real.log (a : ℝ)) ^ 12))
    ≤(m:ℝ)/((b:ℝ) ^ 30*((2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12)):=
        div_le_div_of_nonneg_right m4 tw.le
   _ ≤ (m : ℝ) / ((b : ℝ) ^ 30 * ((h : ℝ) + 2) ^ 12) :=
        div_le_div_of_nonneg_left r7.le s5 wT
   _≤(t:ℝ)*(39*Real.log (b:ℝ)):=nE
 have Oy:0<39*Real.log (b:ℝ):=by positivity
 have sI:
   (1/(8*(39*Real.log (b:ℝ))*(b:ℝ) ^ 30*(2:ℝ) ^ 12))*
     (a:ℝ)/(Real.log (a:ℝ)) ^ 12*(39*Real.log (b:ℝ))<
   (a:ℝ)/2/((b:ℝ) ^ 30*((2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12)):=by
  have oI:
    (a:ℝ)/2/((b:ℝ) ^ 30*((2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12))-
    (1/(8*(39*Real.log (b:ℝ))*(b:ℝ) ^ 30*(2:ℝ) ^ 12))*
      (a:ℝ)/(Real.log (a:ℝ)) ^ 12*(39*Real.log (b:ℝ))=
    3*(a:ℝ)/(8*(b:ℝ) ^ 30*(2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12):=by
   field_simp
   ring
  have BG:0<3*(a:ℝ)/(8*(b:ℝ) ^ 30*(2:ℝ) ^ 12*(Real.log (a:ℝ)) ^ 12):=by
   positivity
  linarith
 nlinarith
lemma gE {b:ℕ} {z:ℝ} (P:aP b z)
  (L:aB (aj.bj P))
  (l2:∀ j:Fin P.h,dO (P.r (j.val+1)) (P.K (j.val+1)) (P.dM (j.val+1)) (L j))
  (T:Finset (aH (aj.bj P) L))
  (hT:bR (aR (aj.bj P) L) T):
  (1/(b:ℝ) ^ 39) ^ T.card≤
    Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*((P.h:ℝ)+2) ^ 12)):=by
 let FS:=aj.bj P
 have lR:=P.hb
 have sW:∀ j x,(L j x).card=16:=fun j=>(l2 j).1
 set q:ℝ:=1/(b:ℝ) ^ 39
 have oB:0≤q:=by positivity
 have tl:q≤1:=by
  simp only [q]
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by exact_mod_cast (show 1≤b by omega))
 let μ:=aK (X:=aH FS L) q oB tl
 have xb:q ^ T.card=af (X:=aH FS L) q (fun D=>T⊆D):=
  (a6 (X:=aH FS L) q T).symm
 have himp:∀ D:Finset (aH FS L),T⊆D→¬ bK FS L P.dM D:=fun D Mk qY=>
  c4 FS L P.dM D l2 qY (jU hT Mk)
 calc q ^ T.card
   =μ.au (fun D=>T⊆D):=xb
  _≤μ.au (fun D=>¬ bK FS L P.dM D):=μ.aO himp
  _≤Real.exp (-(P.m:ℝ)/((b:ℝ) ^ 30*((P.h:ℝ)+2) ^ 12)):=
       il P L sW oB le_rfl
lemma iW {V W:Type*} (G:SimpleGraph V) (e:V ≃ W)
  (G':SimpleGraph W) (he:∀ u v,G'.Adj (e u) (e v)↔G.Adj u v)
  (T:Finset W) (hT:bR G' T):
  bR G (T.map e.symm.toEmbedding):=by
 intro S hS
 have wv:eM G' (S.map e.toEmbedding):=(bw G e G' he S).mp hS
 obtain ⟨w,No,Me⟩:=hT (S.map e.toEmbedding) wv
 obtain ⟨v,nD,rfl⟩:=Finset.mem_map.mp No
 exact ⟨v,nD,Finset.mem_map.mpr ⟨e v,Me,by simp⟩⟩
lemma i5:
  ∀ᶠ b:ℕ in atTop,∃ κ:ℝ,0<κ∧
   ∀ᶠ a:ℕ in atTop,∃ (H:SimpleGraph (Fin a)) (P:Finset (Fin a)),
    Indep H P∧(1-2/(b:ℝ))*(a:ℝ)≤(P.card:ℝ)∧
    (∀ v∈P,∀ x y,x≠y→H.Adj v x→H.Adj v y→H.Adj x y)∧
    (∀ I:Finset (Fin a),Indep H I→
      ((P.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ) ≤
        2*(a:ℝ)/(b:ℝ))∧
    cw H (κ*(a:ℝ)/(Real.log a)^12):=by
 rw [Filter.eventually_atTop]
 refine ⟨1000,fun b hb=>?_⟩
 have k6:(0:ℝ)<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
 have pA:(1:ℝ)<(b:ℝ):=by exact_mod_cast (show 1<b by omega)
 have uX:0<Real.log (b:ℝ):=Real.log_pos pA
 let κ:ℝ:=1/(8*(39*Real.log (b:ℝ))*(b:ℝ) ^ 30*(2:ℝ) ^ 12)
 refine ⟨κ,by positivity,?_⟩
 rw [Filter.eventually_atTop]
 refine ⟨Nat.ceil (2*(b:ℝ) ^ 100)+10,fun a ha=>?_⟩
 have H4:10≤a:=by omega
 have J7:2*(b:ℝ) ^ 100≤(a:ℝ):=by
  have h1:(Nat.ceil (2*(b:ℝ) ^ 100):ℝ)≤(a:ℝ):=by exact_mod_cast (show Nat.ceil (2*(b:ℝ) ^ 100)≤a by omega)
  exact (Nat.le_ceil _).trans h1
 have vh:1/(b:ℝ)≤1/2:=by
  rw [one_div_le_one_div k6 (by norm_num)]
  exact_mod_cast (show 2≤b by omega)
 set z:ℝ:=(1-1/(b:ℝ))*(a:ℝ)
 have zC:(a:ℝ)/2≤z:=by
  simp only [z]; nlinarith
 have xW:z≤(a:ℝ):=by
  simp only [z]
  have:0≤1/(b:ℝ):=by positivity
  nlinarith
 have hz:(b:ℝ) ^ 100≤z:=by linarith
 let P:=e7 b z hb hz
 let FS:=aj.bj P
 obtain ⟨L,l2⟩:=dT P
 have sW:∀ j x,(L j x).card=16:=fun j=>(l2 j).1
 have nH:(P.m:ℝ)≤(a:ℝ):=P.kk.trans xW
 have N9:(1-2/(b:ℝ))*(a:ℝ)≤(P.m:ℝ):=by
  have Gs:1/(b:ℝ) ^ 10≤1/(b:ℝ):=by
   rw [one_div_le_one_div (by positivity) k6]
   exact le_self_pow₀ pA.le (by norm_num)
  have mV:1-2/(b:ℝ)≤(1-1/(b:ℝ) ^ 10)*(1-1/(b:ℝ)):=by
   have yJ:0≤(1/(b:ℝ) ^ 10)*(1/(b:ℝ)):=by positivity
   have uR:(1-1/(b:ℝ) ^ 10)*(1-1/(b:ℝ))=
     1-1/(b:ℝ)-1/(b:ℝ) ^ 10+(1/(b:ℝ) ^ 10)*(1/(b:ℝ)):=by ring
   have Mp:2/(b:ℝ)=2*(1/(b:ℝ)):=by ring
   linarith
  calc (1 - 2 / (b : ℝ)) * (a : ℝ)
    ≤(1-1/(b:ℝ) ^ 10)*(1-1/(b:ℝ))*(a:ℝ):=
        mul_le_mul_of_nonneg_right mV (Nat.cast_nonneg a)
   _=(1-1/(b:ℝ) ^ 10)*z:=by simp only [z]; ring
   _≤(P.m:ℝ):=P.kY
 have m4:(a:ℝ)/2≤(P.m:ℝ):=by
  have h2:2/(b:ℝ)≤1/2:=by
   rw [div_le_div_iff₀ k6 (by norm_num)]
   have:(4:ℝ)≤(b:ℝ):=by exact_mod_cast (show 4≤b by omega)
   linarith
  nlinarith [Nat.cast_nonneg (α:=ℝ) a]
 let n0:ℕ:=Fintype.card (aH FS L)
 have AM:n0=P.m+P.g:=by
  simp only [n0,Fintype.card_sum,Fintype.card_fin,jr FS L sW]
  rfl
 have zw:n0≤a:=by
  have Jr:(64:ℝ)≤(b:ℝ) ^ 5:=by
   have:(64:ℕ)≤1000 ^ 5:=by norm_num
   exact_mod_cast this.trans (Nat.pow_le_pow_left hb 5)
  have Jq:(P.g:ℝ)≤(P.m:ℝ)/(b:ℝ):=by
   calc (P.g : ℝ) ≤ 64 * (P.m : ℝ) / (b : ℝ) ^ 6 := P.kW
    _ ≤ (b : ℝ) ^ 5 * (P.m : ℝ) / (b : ℝ) ^ 6 := by
         gcongr
    _=(P.m:ℝ)/(b:ℝ):=by field_simp
  have hsum:(P.m:ℝ)+(P.g:ℝ)≤(a:ℝ):=by
   have h1:(P.m:ℝ)+(P.g:ℝ)≤(P.m:ℝ)*(1+1/(b:ℝ)):=by
    rw [mul_add,mul_one,mul_one_div]; linarith
   have h2:(P.m:ℝ)*(1+1/(b:ℝ))≤z*(1+1/(b:ℝ)):=
    mul_le_mul_of_nonneg_right P.kk (by positivity)
   have h3:z*(1+1/(b:ℝ))≤(a:ℝ):=by
    simp only [z]
    have yW:0≤(1/(b:ℝ)) ^ 2:=by positivity
    nlinarith [Nat.cast_nonneg (α:=ℝ) a]
   linarith
  have:(n0:ℝ)≤(a:ℝ):=by rw [AM,Nat.cast_add]; exact hsum
  exact_mod_cast this
 let e:aH FS L ≃ Fin n0:=Fintype.equivFin (aH FS L)
 let G0:SimpleGraph (Fin n0):=
  { Adj := fun x y => (aR FS L).Adj (e.symm x) (e.symm y)
    symm:=⟨fun _ _ h=>(aR FS L).adj_comm _ _ |>.mp h⟩
    loopless:=⟨fun x h=>(aR FS L).loopless.irrefl _ h⟩ }
 let wb:aH FS L:=Sum.inl ⟨0,P.m_pos⟩
 let v0:Fin n0:=e wb
 let φ:Fin a→Fin n0:=fun i=>if h:i.val<n0 then ⟨i.val,h⟩ else v0
 let emb:Fin n0→Fin a:=fun x=>⟨x.val,lt_of_lt_of_le x.isLt zw⟩
 have mv:∀ x:Fin n0,φ (emb x)=x:=fun x=>by
  simp [φ,emb,x.isLt]
 have ob:Function.Surjective φ:=fun x=>⟨emb x,mv x⟩
 have u7:Function.Injective emb:=fun x y l1=>by
  apply Fin.ext
  exact congrArg (Fin.val:Fin a→ℕ) l1
 let H:SimpleGraph (Fin a):=dz G0 φ
 let vu:Finset (Fin a):=(cT FS L).image (fun v=>emb (e v))
 refine ⟨H,vu,?_,?_,?_,?_,?_⟩
 ·intro u hu v hv lC
  obtain ⟨u',m8,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨v',mB,rfl⟩:=Finset.mem_image.mp hv
  have HP:(aR FS L).Adj u' v':=by
   simpa [H,dz,G0,mv] using lC
  exact ga FS L u' m8 v' mB HP
 ·have lx:vu.card=P.m:=by
   change ((cT FS L).image (emb∘e)).card=P.m
   rw [Finset.card_image_of_injective _ (u7.comp e.injective),jy]
   rfl
  rwa [lx]
 ·intro v hv x y l1 Dd Lg
  obtain ⟨v',mB,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨ao,rfl⟩:=(b5 FS L v').mp mB
  have pg:(aR FS L).Adj (Sum.inl ao) (e.symm (φ x)):=by
   simpa [H,dz,G0,mv] using Dd
  have tI:(aR FS L).Adj (Sum.inl ao) (e.symm (φ y)):=by
   simpa [H,dz,G0,mv] using Lg
  have D0:φ x≠v0:=by
   intro h
   rw [h] at pg
   simp [v0,wb,aR] at pg
  have B2:φ y≠v0:=by
   intro h
   rw [h] at tI
   simp [v0,wb,aR] at tI
  have CV:x.val<n0:=by
   by_contra l8
   exact D0 (by simp [φ,l8])
  have DO:y.val<n0:=by
   by_contra l8
   exact B2 (by simp [φ,l8])
  have Bd:φ x≠φ y:=by
   intro h
   apply l1
   ext
   have:=congrArg Fin.val h
   simpa [φ,CV,DO] using this
  have Bw:e.symm (φ x)≠e.symm (φ y):=fun h=>Bd (e.symm.injective h)
  exact de FS L ao Bw pg tI
 ·intro I hI
  let f:Fin a→aH FS L:=fun x=>e.symm (φ x)
  let I':Finset (aH FS L):=I.image f
  have zN:Indep (aR FS L) I':=by
   intro u hu v hv lC
   obtain ⟨u0,Ns,rfl⟩:=Finset.mem_image.mp hu
   obtain ⟨N4,Gr,rfl⟩:=Finset.mem_image.mp hv
   exact hI u0 Ns N4 Gr lC
  have xM:
    (vu.filter fun v=>∃ u∈I,H.Adj u v).card≤
      ((cT FS L).filter fun v'=>∃ u'∈I',(aR FS L).Adj u' v').card:=by
   refine Finset.card_le_card_of_injOn f ?_ ?_
   ·intro v hv
    rcases Finset.mem_filter.mp hv with ⟨BC,u,pV,lC⟩
    obtain ⟨v',mB,rfl⟩:=Finset.mem_image.mp BC
    have FM:f (emb (e v'))=v':=by simp [f,mv]
    refine Finset.mem_filter.mpr ⟨by rw [FM]; exact mB,f u,Finset.mem_image_of_mem f pV,?_⟩
    rw [FM]
    simpa [f,H,dz,G0,mv] using lC
   ·intro v1 Ma v2 MQ heq
    obtain ⟨w1,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp Ma).1
    obtain ⟨w2,_,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp MQ).1
    have hw:w1=w2:=by simpa [f,mv] using heq
    rw [hw]
  have l6:=eh FS L I' zN
  have rf:(((vu.filter fun v=>∃ u∈I,H.Adj u v).card:ℕ):ℝ)≤
    ((∑ j∈Finset.Icc 1 P.h,P.K j*(b ^ 6) ^ j:ℕ):ℝ):=by
   exact_mod_cast xM.trans l6
  calc ((vu.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ)
    ≤(P.m:ℝ)/(b:ℝ):=rf.trans P.dy
   _≤(a:ℝ)/(b:ℝ):=div_le_div_of_nonneg_right nH k6.le
   _≤2*(a:ℝ)/(b:ℝ):=by
        have:(a:ℝ)≤2*(a:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) a]
        exact div_le_div_of_nonneg_right this k6.le
 ·refine ((d4 G0 H φ ob (fun _ _=>Iff.rfl)).2.2.1 _).mp ?_
  intro T hT
  have o0:∀ u v:aH FS L,G0.Adj (e u) (e v)↔(aR FS L).Adj u v:=by
   intro u v; simp [G0]
  let T':Finset (aH FS L):=T.map e.symm.toEmbedding
  have GZ:bR (aR FS L) T':=iW (aR FS L) e G0 o0 T hT
  have hpow:=gE P L l2 T' GZ
  rw [Finset.card_map] at hpow
  exact gQ hb H4 P.m_pos nH m4 P.fk P.jx hpow
end
end aL
end
section
namespace aL
open Filter
open scoped BigOperators
open jZ.bs.aI
noncomputable section
lemma ep {x:ℝ} (hx:0≤x) (k:ℕ):
  x ^ k/(Nat.factorial k:ℝ)≤Real.exp x:=by
 have hsum:=Real.sum_le_exp_of_nonneg hx (k+1)
 have mg:k∈Finset.range (k+1):=Finset.mem_range.mpr (Nat.lt_succ_self k)
 exact (Finset.single_le_sum (f:=fun i=>x ^ i/(Nat.factorial i:ℝ))
  (fun i _=>by positivity) mg).trans hsum
lemma eY {x:ℝ} (hx:0≤x):x ^ 2/2≤Real.exp x:=by
 simpa [Nat.factorial] using ep hx 2
lemma fF {x:ℝ} (hx:0≤x):x ^ 4/24≤Real.exp x:=by
 simpa [Nat.factorial] using ep hx 4
lemma eE:(2:ℝ)≤Real.exp 1:=by
 linarith [Real.add_one_le_exp (1:ℝ)]
lemma gC (n:ℕ):(2:ℝ) ^ n≤Real.exp (n:ℝ):=by
 calc (2:ℝ) ^ n≤(Real.exp 1) ^ n:=pow_le_pow_left₀ (by norm_num) eE n
  _=Real.exp (n:ℝ):=by rw [← Real.exp_nat_mul,mul_one]
lemma gz:(1/2:ℝ)≤Real.exp (-(1/2:ℝ)):=by
 linarith [Real.add_one_le_exp (-(1/2:ℝ))]
lemma d8 (u r:ℕ):
  ((1/2:ℝ) ^ u) ^ r≤Real.exp (-((u:ℝ)*(r:ℝ))/2):=by
 rw [← pow_mul]
 calc (1 / 2 : ℝ) ^ (u * r)
   ≤(Real.exp (-(1/2:ℝ))) ^ (u*r):=
       pow_le_pow_left₀ (by norm_num) gz (u*r)
  _=Real.exp (((u*r:ℕ):ℝ)*(-(1/2:ℝ))):=by rw [← Real.exp_nat_mul]
  _=Real.exp (-((u:ℝ)*(r:ℝ))/2):=by push_cast; ring_nf
lemma d9 {c:ℝ} (hc:0≤c) (r:ℝ):
  (Real.exp (-c)) ^ ⌈r⌉₊≤Real.exp (-c*r):=by
 rw [← Real.exp_nat_mul]
 exact Real.exp_le_exp.mpr (by nlinarith only [hc,Nat.le_ceil r])
lemma ju (n:ℕ):(n:ℝ)≤(2:ℝ) ^ n:=by
 exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
set_option maxHeartbeats 400000 in
lemma jw {b : ℕ} (hb : 100 ≤ b)
  (g:ak) (zz:g.b=b) (wI:g.L=b ^ 2) (k9:0<g.t)
  {X v κ η:ℝ} (cd:0<X) (kt:v=Real.log (Real.log X))
  (KG:24≤v) (Iy:0<κ) (_hη:0<η)
  {m h gsz nF:ℕ} (pW:a7 b nF)
  (rO:(1-1/(b:ℝ) ^ 10)*(X/(g.M:ℝ))≤(m:ℝ))
  (rP:(m:ℝ)≤X/(g.M:ℝ))
  (_hh_hi:(h:ℝ)≤Real.log (m:ℝ))
  (sj:16*(m:ℝ)/(b:ℝ) ^ 6≤(gsz:ℝ))
  (vL:(gsz:ℝ)≤64*(m:ℝ)/(b:ℝ) ^ 6)
  (DE:∀ j,(pW.bb j).card=m)
  (Di:∀ j,(pW.a5 j).card=gsz)
  (hF_val:pW.Valid) (q6:pW.cE (2*(m:ℝ)))
  (rg:cy pW.graph (1/(b:ℝ) ^ 40)≤
    Real.exp (-(m:ℝ)/((b:ℝ) ^ 30*((h:ℝ)+2) ^ 12)))
  (k7:SimpleGraph (Fin g.aa)) (P:Finset (Fin g.aa))
  (o7:(1-2/(b:ℝ))*(g.aa:ℝ)≤(P.card:ℝ))
  (mL:∀ u∈P,∀ x y,x≠y→k7.Adj u x→k7.Adj u y→k7.Adj x y)
  (qE:∀ J:Finset (Fin g.aa),Indep k7 J→
    ((P.filter fun u => ∃ s ∈ J, k7.Adj s u).card : ℝ) ≤
      2*(g.aa:ℝ)/(b:ℝ))
  (nZ:cw k7 (κ*(g.aa:ℝ)/(Real.log (g.aa:ℝ)) ^ 12))
  (pE:(2:ℝ)*(b:ℝ) ^ 46*Real.log (4*(b:ℝ))≤(m:ℝ))
  (rV:2*(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12≤(m:ℝ))
  (EE:2*(b:ℝ) ^ 6*(g.t:ℝ)≤(m:ℝ))
  (CQ:32*(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12≤(g.t:ℝ))
  (ni:0<Real.log (g.aa:ℝ))
  (nR:κ≤(Real.log (g.aa:ℝ)) ^ 12)
  (Jf:128*(b:ℝ) ^ 46*η*X/v ^ 36≤
    (m:ℝ)*(κ*(g.aa:ℝ)/(Real.log (g.aa:ℝ)) ^ 12))
  (sn:2+2*(g.t:ℝ)*(g.M:ℝ)≤η*X/v ^ 36):
  ∃ (n A : ℕ) (F : a7 b n),
   F.Valid∧F.b3.card=A∧
   (1-1/(b:ℝ) ^ 10)*(b:ℝ)*X≤(A:ℝ)∧
   (A:ℝ)≤(b:ℝ)*X∧
   (∀ j,(F.bb j).card*b=A∧
     (1/(b:ℝ) ^ 6)*X≤((F.bb j).card:ℝ)∧
     (1/(b:ℝ) ^ 6)*X≤((F.a5 j).card:ℝ)∧
     ((F.a5 j).card:ℝ)≤66*X/(b:ℝ) ^ 4)∧
   F.cE (16*(A:ℝ)/(b:ℝ))∧
   cy F.graph ((1/(b:ℝ) ^ 40)/16)≤
    Real.exp (-η*X/(Real.log (Real.log X)) ^ 36):=by
 subst zz
 subst kt
 set v:=Real.log (Real.log X)
 have oE:(100:ℝ)≤(g.b:ℝ):=by exact_mod_cast hb
 have k6:(0:ℝ)<(g.b:ℝ):=by linarith
 have nK:(1:ℝ)≤(g.b:ℝ):=by linarith
 have et:0<v:=by linarith
 have ln:0<g.M:=g.jB
 have tH:(0:ℝ)<(g.M:ℝ):=Nat.cast_pos.mpr ln
 have Ak:(0:ℝ)<(g.t:ℝ):=Nat.cast_pos.mpr k9
 have pF:0<g.aa:=g.jM k9
 have LJ:(0:ℝ)<(g.aa:ℝ):=Nat.cast_pos.mpr pF
 have dI:(g.aa:ℝ)≤(g.M:ℝ):=by
  let p0:Fin g.t:=⟨0,k9⟩
  rw [← g.cB p0,← g.ds]
  exact_mod_cast Finset.card_le_univ (g.blocks p0)
 have nv:g.aa≤g.M:=by exact_mod_cast dI
 have sJ:(0:ℝ)<(m:ℝ):=by
  have:(0:ℝ)<2*(g.b:ℝ) ^ 6*(g.t:ℝ):=by positivity
  linarith
 have ma:0< m:=by exact_mod_cast sJ
 have tz:(0:ℝ)<(gsz:ℝ):=by
  have:(0:ℝ)<16*(m:ℝ)/(g.b:ℝ) ^ 6:=by positivity
  linarith
 have tW:0<gsz:=by exact_mod_cast tz
 have oM:(gsz:ℝ)≤(m:ℝ):=by
  have Hf:(64:ℝ)≤(g.b:ℝ) ^ 6:=by
   calc (64:ℝ)≤(g.b:ℝ) ^ 1:=by linarith only [oE]
    _≤(g.b:ℝ) ^ 6:=pow_le_pow_right₀ nK (by norm_num)
  have h1:64*(m:ℝ)/(g.b:ℝ) ^ 6≤(m:ℝ):=by
   rw [div_le_iff₀ (by positivity)]; nlinarith only [Hf,sJ]
  linarith
 have Bk:(m:ℝ)*(g.M:ℝ)≤X:=(le_div_iff₀ tH).mp rP
 have v5:(1-1/(g.b:ℝ) ^ 10)*X≤(m:ℝ)*(g.M:ℝ):=by
  have h:=(div_le_iff₀ tH).mp (by
   calc (1-1/(g.b:ℝ) ^ 10)*X/(g.M:ℝ)
     =(1-1/(g.b:ℝ) ^ 10)*(X/(g.M:ℝ)):=by ring
    _≤(m:ℝ):=rO)
  linarith
 have At:(2:ℝ)≤(g.b:ℝ) ^ 10:=by
  calc (2:ℝ)≤(g.b:ℝ) ^ 1:=by linarith
   _≤(g.b:ℝ) ^ 10:=pow_le_pow_right₀ nK (by norm_num)
 have vc:X/2≤(m:ℝ)*(g.M:ℝ):=by
  have hinv:1/(g.b:ℝ) ^ 10≤1/2:=
   one_div_le_one_div_of_le (by norm_num) At
  nlinarith only [v5,hinv,cd]
 let w:ℕ:=⌊(m:ℝ)/((g.b:ℝ) ^ 6*(g.t:ℝ))⌋₊
 have DB:(2:ℝ)≤(m:ℝ)/((g.b:ℝ) ^ 6*(g.t:ℝ)):=by
  rw [le_div_iff₀ (by positivity)]; linarith
 have CM:(w:ℝ)≤(m:ℝ)/((g.b:ℝ) ^ 6*(g.t:ℝ)):=
  Nat.floor_le (by positivity)
 have DH:(m:ℝ)/(2*(g.b:ℝ) ^ 6*(g.t:ℝ))≤(w:ℝ):=by
  have l8:=Nat.lt_floor_add_one ((m:ℝ)/((g.b:ℝ) ^ 6*(g.t:ℝ)))
  change (m:ℝ)/((g.b:ℝ) ^ 6*(g.t:ℝ))<(w:ℝ)+1 at l8
  have C4:(m:ℝ)/(2*(g.b:ℝ) ^ 6*(g.t:ℝ))=
    ((m:ℝ)/((g.b:ℝ) ^ 6*(g.t:ℝ)))/2:=by ring
  linarith
 have vw:(m:ℝ)/(2*(g.b:ℝ) ^ 6)≤(w:ℝ)*(g.t:ℝ):=by
  have:=mul_le_mul_of_nonneg_right DH Ak.le
  calc (m:ℝ)/(2*(g.b:ℝ) ^ 6)
    =(m:ℝ)/(2*(g.b:ℝ) ^ 6*(g.t:ℝ))*(g.t:ℝ):=by field_simp
   _≤(w:ℝ)*(g.t:ℝ):=this
 have zm:(g.t:ℝ)*(w:ℝ)≤(m:ℝ)/(g.b:ℝ) ^ 6:=by
  have:=mul_le_mul_of_nonneg_right CM Ak.le
  calc (g.t:ℝ)*(w:ℝ)=(w:ℝ)*(g.t:ℝ):=mul_comm _ _
   _≤(m:ℝ)/((g.b:ℝ) ^ 6*(g.t:ℝ))*(g.t:ℝ):=this
   _=(m:ℝ)/(g.b:ℝ) ^ 6:=by field_simp
 obtain ⟨zF,nn,tD,sU⟩:=
  en (gc:=fun _=>gsz) pW hF_val DE Di q6
 obtain ⟨idx⟩:=ir g
 set p:ℝ:=1/(g.b:ℝ) ^ 40
 have lq:0<p:=by positivity
 have ly:p≤1:=by
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ nK
 have xD:(g.b:ℝ)*(p/16)≤1/2:=by
  have ED:(g.b:ℝ)≤(g.b:ℝ) ^ 40:=by
   simpa using pow_le_pow_right₀ nK (show 1≤40 by norm_num)
  have BJ:(g.b:ℝ)*p≤1:=by
   rw [show (g.b:ℝ)*p=(g.b:ℝ)/(g.b:ℝ) ^ 40 by ring,div_le_one (by positivity)]
   exact ED
  linarith
 have sL:(m:ℝ)/(g.b:ℝ) ^ 46≤(gsz:ℝ)*(p/16):=by
  calc (m:ℝ)/(g.b:ℝ) ^ 46
    =(16*(m:ℝ)/(g.b:ℝ) ^ 6)*(p/16):=by simp only [p]; ring
   _≤(gsz:ℝ)*(p/16):=mul_le_mul_of_nonneg_right sj (by positivity)
 have sf:(0:ℝ)<4*(g.b:ℝ):=by positivity
 have nd:(g.b:ℝ)*Real.exp (-((m:ℝ)*p)/8)+
   (g.b:ℝ)*Real.exp (-((gsz:ℝ)*p)/8)≤1/2:=by
  have h1:Real.exp (-((m:ℝ)*p)/8)≤Real.exp (-((gsz:ℝ)*p)/8):=
   Real.exp_le_exp.mpr (by nlinarith only [oM,lq])
  have h2:Real.log (4*(g.b:ℝ))≤(gsz:ℝ)*p/8:=by
   have ha:(m:ℝ)/(g.b:ℝ) ^ 46≤(gsz:ℝ)*p/8:=by
    have:(0:ℝ)≤(gsz:ℝ)*p:=by positivity
    linarith only [sL,this]
   have lR:Real.log (4*(g.b:ℝ))≤(m:ℝ)/(g.b:ℝ) ^ 46:=by
    rw [le_div_iff₀ (by positivity)]
    have Mv:0≤Real.log (4*(g.b:ℝ)):=Real.log_nonneg (by linarith only [oE])
    nlinarith only [pE,Mv,show (0:ℝ)≤(g.b:ℝ) ^ 46 by positivity]
   linarith
  have h3:Real.exp (-((gsz:ℝ)*p)/8)≤1/(4*(g.b:ℝ)):=by
   calc Real.exp (-((gsz:ℝ)*p)/8)
     ≤Real.exp (-Real.log (4*(g.b:ℝ))):=Real.exp_le_exp.mpr (by linarith)
    _=(Real.exp (Real.log (4*(g.b:ℝ))))⁻¹:=Real.exp_neg _
    _=1/(4*(g.b:ℝ)):=by rw [Real.exp_log sf,one_div]
  calc (g.b:ℝ)*Real.exp (-((m:ℝ)*p)/8)+
         (g.b:ℝ)*Real.exp (-((gsz:ℝ)*p)/8)
    ≤2*(g.b:ℝ)*Real.exp (-((gsz:ℝ)*p)/8):=by nlinarith only [h1,k6]
   _≤2*(g.b:ℝ)*(1/(4*(g.b:ℝ))):=by nlinarith only [h3,k6]
   _=1/2:=by field_simp; norm_num
 set qH:ℝ:=Real.exp (-(m:ℝ)/(2*(g.b:ℝ) ^ 46))
 have BA:(g.b:ℝ)*Real.exp (-((m:ℝ)*(p/16)))+
   (g.b:ℝ)*Real.exp (-((gsz:ℝ)*(p/16)))≤qH:=by
  have h1:Real.exp (-((m:ℝ)*(p/16)))≤Real.exp (-((gsz:ℝ)*(p/16))):=
   Real.exp_le_exp.mpr (by nlinarith only [oM,lq])
  have h2:2*(g.b:ℝ)≤Real.exp ((m:ℝ)/(2*(g.b:ℝ) ^ 46)):=by
   calc 2*(g.b:ℝ)≤4*(g.b:ℝ):=by linarith
    _=Real.exp (Real.log (4*(g.b:ℝ))):=(Real.exp_log sf).symm
    _≤Real.exp ((m:ℝ)/(2*(g.b:ℝ) ^ 46)):=by
         apply Real.exp_le_exp.mpr
         rw [le_div_iff₀ (by positivity)]; linarith
  have h3:Real.exp (-((gsz:ℝ)*(p/16)))≤Real.exp (-(m:ℝ)/(g.b:ℝ) ^ 46):=
   Real.exp_le_exp.mpr (by linarith only [sL,show -(m:ℝ)/(g.b:ℝ) ^ 46=-((m:ℝ)/(g.b:ℝ) ^ 46) by ring])
  calc (g.b : ℝ) * Real.exp (-((m : ℝ) * (p / 16))) +
         (g.b:ℝ)*Real.exp (-((gsz:ℝ)*(p/16)))
    ≤(2*(g.b:ℝ))*Real.exp (-(m:ℝ)/(g.b:ℝ) ^ 46):=by nlinarith only [h1,h3,k6]
   _≤Real.exp ((m:ℝ)/(2*(g.b:ℝ) ^ 46))*Real.exp (-(m:ℝ)/(g.b:ℝ) ^ 46):=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
   _=qH:=by rw [← Real.exp_add]; congr 1; ring
 set qF:ℝ:=Real.exp (-(m:ℝ)/((g.b:ℝ) ^ 30*((h:ℝ)+2) ^ 12))
 have BD:af p (bR zF)≤qF:=by
  rw [sU p]; exact rg
 set Da:ℝ:=κ*(g.aa:ℝ)/(Real.log (g.aa:ℝ)) ^ 12
 have pv:0<Da:=by positivity
 obtain ⟨π,hπ⟩:=fK (w:=w) k9 ma tW nn idx k7
  pv nZ lq ly xD BA BD nd
 have l6:∀ I:Finset (ai g m gsz w),Indep (bn (w:=w) zF π idx k7) I→
   (∀ u∈I,¬ u.b9)→
   ((Finset.univ.filter fun u : ai g m gsz w =>
      u.b9∧∃ s∈I,(bn (w:=w) zF π idx k7).Adj s u).card:ℝ)≤
     16*(m:ℝ)*(g.M:ℝ):=fun I hI ux=>
  f6 nn tD π idx k7 P o7 mL qE I hI ux
 obtain ⟨LG,wY,qV,t3,xq,w9⟩:=
  fm nn π idx k7 l6
 refine ⟨Fintype.card (ai g m gsz w),g.b*(m*g.M),LG,wY,qV,
  ?_,?_,?_,?_,?_⟩
 ·push_cast; nlinarith only [v5,k6]
 ·push_cast; nlinarith only [Bk,k6]
 ·intro j
  obtain ⟨Kl,Kn⟩:=t3 j
  refine ⟨by rw [Kl]; ring,?_,?_,?_⟩
  ·rw [Kl]; push_cast
   have Hf:(2:ℝ)≤(g.b:ℝ) ^ 6:=by
    calc (2:ℝ)≤(g.b:ℝ) ^ 1:=by linarith
     _≤(g.b:ℝ) ^ 6:=pow_le_pow_right₀ nK (by norm_num)
   have:1/(g.b:ℝ) ^ 6≤1/2:=one_div_le_one_div_of_le (by norm_num) Hf
   nlinarith only [vc,this,cd]
  ·rw [Kn]; push_cast; rw [wI]; push_cast
   have h1:16*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4≤
     (g.b:ℝ) ^ 2*(g.M:ℝ)*(gsz:ℝ):=by
    calc 16*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4
      =(g.b:ℝ) ^ 2*(g.M:ℝ)*(16*(m:ℝ)/(g.b:ℝ) ^ 6):=by field_simp
     _ ≤ (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ) :=
          mul_le_mul_of_nonneg_left sj (by positivity)
   have h2:(1/(g.b:ℝ) ^ 6)*X≤8*X/(g.b:ℝ) ^ 4:=by
    rw [show (1/(g.b:ℝ) ^ 6)*X=X/(g.b:ℝ) ^ 6 by ring,
     div_le_div_iff₀ (by positivity) (by positivity)]
    have td:(1:ℝ)≤8*(g.b:ℝ) ^ 2:=by nlinarith only [oE]
    nlinarith only [td,show (0:ℝ)≤X*(g.b:ℝ) ^ 4 by positivity,
     show 8*X*(g.b:ℝ) ^ 6=(8*(g.b:ℝ) ^ 2)*(X*(g.b:ℝ) ^ 4) by ring]
   have h3:8*X/(g.b:ℝ) ^ 4≤16*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4:=by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
   have h4:(0:ℝ)≤2*(g.t:ℝ)*(g.aa:ℝ)*(w:ℝ):=by positivity
   linarith
  ·rw [Kn]; push_cast; rw [wI]; push_cast
   have h1:(g.b:ℝ) ^ 2*(g.M:ℝ)*(gsz:ℝ)≤
     64*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4:=by
    calc (g.b : ℝ) ^ 2 * (g.M : ℝ) * (gsz : ℝ)
      ≤(g.b:ℝ) ^ 2*(g.M:ℝ)*(64*(m:ℝ)/(g.b:ℝ) ^ 6):=
          mul_le_mul_of_nonneg_left vL (by positivity)
     _=64*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4:=by field_simp
   have h2:2*(g.t:ℝ)*(g.aa:ℝ)*(w:ℝ)≤
     2*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4:=by
    calc 2*(g.t:ℝ)*(g.aa:ℝ)*(w:ℝ)
      =2*(g.aa:ℝ)*((g.t:ℝ)*(w:ℝ)):=by ring
     _≤2*(g.M:ℝ)*((m:ℝ)/(g.b:ℝ) ^ 6):=mul_le_mul (by linarith only [dI]) zm (by positivity) (by positivity)
     _=2*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 6:=by ring
     _≤2*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4:=by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact pow_le_pow_right₀ nK (by norm_num)
   have h3:66*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4≤66*X/(g.b:ℝ) ^ 4:=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
   linarith [show 64*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4+
     2*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4=
     66*((m:ℝ)*(g.M:ℝ))/(g.b:ℝ) ^ 4 by ring]
 ·convert xq using 1
  push_cast; field_simp
 ·
  rw [w9 (p/16)]
  refine hπ.trans ?_
  set E:ℝ:=(m:ℝ)*Da/(64*(g.b:ℝ) ^ 46)
  have Cd:2*η*X/v ^ 36≤E:=by
   rw [show E=(m:ℝ)*Da/(64*(g.b:ℝ) ^ 46) by rfl,
    le_div_iff₀ (by positivity)]
   linarith [show 2*η*X/v ^ 36*(64*(g.b:ℝ) ^ 46)=
    128*(g.b:ℝ) ^ 46*η*X/v ^ 36 by ring]
  have J5:0≤E:=by positivity
  have lU:(g.t:ℝ)*(2:ℝ) ^ g.aa≤Real.exp (2*(g.t:ℝ)*(g.M:ℝ))∧
    (2:ℝ) ^ (g.t*g.aa)≤Real.exp (2*(g.t:ℝ)*(g.M:ℝ))∧
    (2:ℝ) ^ g.t≤Real.exp (2*(g.t:ℝ)*(g.M:ℝ)):=by
   have zl:g.t*g.aa≤g.t*g.M:=Nat.mul_le_mul_left g.t nv
   have H8:g.t*g.aa≤2*g.t*g.M:=by rw [mul_assoc]; exact zl.trans (by omega)
   have h1:g.t+g.aa≤2*g.t*g.M:=by
    have:g.t≤g.t*g.M:=Nat.le_mul_of_pos_right g.t ln
    have:g.aa≤g.t*g.M:=
     nv.trans (Nat.le_mul_of_pos_left g.M k9)
    rw [mul_assoc]; omega
   have h2:g.t≤2*g.t*g.M:=by
    have:g.t≤g.t*g.M:=Nat.le_mul_of_pos_right g.t ln
    rw [mul_assoc]; omega
   have hpow:∀ k:ℕ,k≤2*g.t*g.M→(2:ℝ) ^ k≤Real.exp (2*(g.t:ℝ)*(g.M:ℝ)):=by
    intro k hk
    calc (2:ℝ) ^ k≤(2:ℝ) ^ (2*g.t*g.M):=pow_le_pow_right₀ (by norm_num) hk
     _≤Real.exp ((2*g.t*g.M:ℕ):ℝ):=gC _
     _=Real.exp (2*(g.t:ℝ)*(g.M:ℝ)):=by push_cast; rfl
   refine ⟨?_,hpow _ H8,hpow _ h2⟩
   calc (g.t : ℝ) * (2 : ℝ) ^ g.aa
     ≤(2:ℝ) ^ g.t*(2:ℝ) ^ g.aa:=
         mul_le_mul_of_nonneg_right (ju g.t) (by positivity)
    _=(2:ℝ) ^ (g.t+g.aa):=(pow_add 2 g.t g.aa).symm
    _≤Real.exp (2*(g.t:ℝ)*(g.M:ℝ)):=hpow _ h1
  have tJ:qH ^ ⌈Da/4⌉₊≤Real.exp (-E):=by
   have h1:=d9 (c:=(m:ℝ)/(2*(g.b:ℝ) ^ 46)) (by positivity) (Da/4)
   have hq:qH=Real.exp (-((m:ℝ)/(2*(g.b:ℝ) ^ 46))):=by simp only [qH]; ring_nf
   rw [hq]
   refine h1.trans (Real.exp_le_exp.mpr ?_)
   have:0≤(m:ℝ)*Da/(g.b:ℝ) ^ 46:=by positivity
   linarith [show -((m:ℝ)/(2*(g.b:ℝ) ^ 46))*(Da/4)=
     -(1/8:ℝ)*((m:ℝ)*Da/(g.b:ℝ) ^ 46) by ring,
    show -E=-(1/64:ℝ)*((m:ℝ)*Da/(g.b:ℝ) ^ 46) by ring]
  have wE:((1/2:ℝ) ^ w) ^ ⌈(g.t:ℝ)*Da/16⌉₊≤Real.exp (-E):=by
   refine (d8 w _).trans (Real.exp_le_exp.mpr ?_)
   have GV:=Nat.le_ceil ((g.t:ℝ)*Da/16)
   have ED:(1:ℝ)≤(g.b:ℝ) ^ 40:=one_le_pow₀ nK
   have KF:(m:ℝ)*Da/(64*(g.b:ℝ) ^ 46)≤(m:ℝ)*Da/(64*(g.b:ℝ) ^ 6):=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
     (by linarith only [pow_le_pow_right₀ nK (show 6≤46 by norm_num)])
   have KR:(m:ℝ)*Da/(64*(g.b:ℝ) ^ 6)≤
     (w:ℝ)*((⌈(g.t:ℝ)*Da/16⌉₊:ℕ):ℝ)/2:=by
    have h1:(m:ℝ)/(2*(g.b:ℝ) ^ 6)*Da/32≤
      (w:ℝ)*(g.t:ℝ)*Da/32:=by nlinarith only [vw,pv]
    have h2:(w:ℝ)*(g.t:ℝ)*Da/32=
      (w:ℝ)*((g.t:ℝ)*Da/16)/2:=by ring
    have h3:(w:ℝ)*((g.t:ℝ)*Da/16)/2≤
      (w:ℝ)*((⌈(g.t:ℝ)*Da/16⌉₊:ℕ):ℝ)/2:=by nlinarith only [GV,Nat.cast_nonneg (α:=ℝ) w]
    linarith [show (m:ℝ)*Da/(64*(g.b:ℝ) ^ 6)=
     (m:ℝ)/(2*(g.b:ℝ) ^ 6)*Da/32 by ring]
   linarith
  have NB:((1/2:ℝ) ^ (g.aa*w)) ^ ⌈(g.t:ℝ)/4⌉₊≤Real.exp (-E):=by
   refine (d8 (g.aa*w) _).trans (Real.exp_le_exp.mpr ?_)
   have GV:=Nat.le_ceil ((g.t:ℝ)/4)
   have vk:Da≤(g.aa:ℝ):=by
    rw [show Da=κ*(g.aa:ℝ)/(Real.log (g.aa:ℝ)) ^ 12 by rfl,
     div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left nR LJ.le |> fun h=>by linarith only [h]
   have h1:(m:ℝ)*Da/(16*(g.b:ℝ) ^ 6)≤
     ((g.aa*w:ℕ):ℝ)*((⌈(g.t:ℝ)/4⌉₊:ℕ):ℝ)/2:=by
    push_cast
    have ha:(m:ℝ)/(2*(g.b:ℝ) ^ 6)*Da/8≤
      (g.aa:ℝ)*((w:ℝ)*(g.t:ℝ))/8:=by
     have L5:=mul_le_mul vw vk pv.le (by positivity)
     linarith only [L5]
    have lR:(g.aa:ℝ)*(w:ℝ)*((g.t:ℝ)/4)/2≤
      (g.aa:ℝ)*(w:ℝ)*((⌈(g.t:ℝ)/4⌉₊:ℕ):ℝ)/2:=by nlinarith only [GV,show (0:ℝ)≤(g.aa:ℝ)*(w:ℝ) by positivity]
    linarith [show (m:ℝ)*Da/(16*(g.b:ℝ) ^ 6)=
     (m:ℝ)/(2*(g.b:ℝ) ^ 6)*Da/8 by ring]
   have h2:E≤(m:ℝ)*Da/(16*(g.b:ℝ) ^ 6):=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by
     have hp:=pow_le_pow_right₀ nK (show 6≤46 by norm_num)
     have s8:(0:ℝ)≤(g.b:ℝ) ^ 6:=by positivity
     linarith only [hp,s8])
   linarith
  have My:(2*qF) ^ ⌈(g.t:ℝ)*Da/16⌉₊≤Real.exp (-E):=by
   set D:ℝ:=(g.b:ℝ) ^ 30*((h:ℝ)+2) ^ 12
   have Hj:0<D:=by positivity
   have GW:2*qF≤Real.exp (-((m:ℝ)/(2*D))):=by
    have HJ:(2:ℝ)≤Real.exp ((m:ℝ)/(2*D)):=
     eE.trans (Real.exp_le_exp.mpr (by rw [le_div_iff₀ (by positivity)]; linarith))
    calc 2*qF≤Real.exp ((m:ℝ)/(2*D))*Real.exp (-(m:ℝ)/D):=
          mul_le_mul_of_nonneg_right HJ (Real.exp_pos _).le
     _=Real.exp (-((m:ℝ)/(2*D))):=by rw [← Real.exp_add]; congr 1; ring
   have hpow:=pow_le_pow_left₀ (by positivity) GW ⌈(g.t:ℝ)*Da/16⌉₊
   refine hpow.trans ((d9 (by positivity) _).trans (Real.exp_le_exp.mpr ?_))
   have Bc:(m:ℝ)*Da≤(m:ℝ)*(g.t:ℝ)*Da/(32*D):=by
    rw [le_div_iff₀ (by positivity)]
    have CI:32*D≤(g.t:ℝ):=by dsimp only [D]; rwa [← mul_assoc]
    have hmul:=mul_le_mul_of_nonneg_left CI (show (0:ℝ)≤(m:ℝ)*Da by positivity)
    linarith only [hmul]
   have Iu:E≤(m:ℝ)*Da:=by
    rw [show E=(m:ℝ)*Da/(64*(g.b:ℝ) ^ 46) by rfl,div_le_iff₀ (by positivity)]
    have Eu:(1:ℝ)≤(g.b:ℝ) ^ 46:=one_le_pow₀ nK
    have KF:(0:ℝ)≤(m:ℝ)*Da:=by positivity
    nlinarith only [Eu,KF]
   have nj:-((m:ℝ)/(2*D))*((g.t:ℝ)*Da/16)=
    -((m:ℝ)*(g.t:ℝ)*Da/(32*D)):=by ring
   linarith only [Bc,Iu,nj]
  set P0:=Real.exp (2*(g.t:ℝ)*(g.M:ℝ))
  have o6:0≤P0:=(Real.exp_pos _).le
  have B1:(4:ℝ)≤Real.exp 2:=by
   calc (4:ℝ)=2 ^ 2:=by norm_num
    _≤Real.exp (2:ℕ):=gC 2
    _=Real.exp 2:=by norm_num
  calc (g.t : ℝ) * (2 : ℝ) ^ g.aa * qH ^ ⌈Da / 4⌉₊ +
        (2:ℝ) ^ (g.t*g.aa)*((1/2:ℝ) ^ w) ^ ⌈(g.t:ℝ)*Da/16⌉₊+
        (2:ℝ) ^ g.t*((1/2:ℝ) ^ (g.aa*w)) ^ ⌈(g.t:ℝ)/4⌉₊+
        (2:ℝ) ^ (g.t*g.aa)*(2*qF) ^ ⌈(g.t:ℝ)*Da/16⌉₊
    ≤P0*Real.exp (-E)+P0*Real.exp (-E)+P0*Real.exp (-E)+P0*Real.exp (-E):=by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        ·exact mul_le_mul lU.1 tJ (by positivity) o6
        ·exact mul_le_mul lU.2.1 wE (by positivity) o6
        ·exact mul_le_mul lU.2.2 NB (by positivity) o6
        ·exact mul_le_mul lU.2.1 My (by positivity) o6
   _=4*(P0*Real.exp (-E)):=by ring
   _≤Real.exp 2*(Real.exp (2*(g.t:ℝ)*(g.M:ℝ))*Real.exp (-E)):=
        mul_le_mul_of_nonneg_right B1 (by positivity)
   _=Real.exp (2+2*(g.t:ℝ)*(g.M:ℝ)-E):=by
        rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
   _≤Real.exp (-η*X/v ^ 36):=by
        apply Real.exp_le_exp.mpr
        linarith only [sn,Cd,show -η*X/v ^ 36=-(η*X/v ^ 36) by ring,
         show 2*η*X/v ^ 36=2*(η*X/v ^ 36) by ring]
set_option maxHeartbeats 400000 in
lemma gg
  (IW:∀ᶠ b:ℕ in atTop,∀ z:ℝ,(b:ℝ) ^ 100≤z→
    ∃ (m h g n:ℕ) (F:a7 b n),
     (1-1/(b:ℝ) ^ 10)*z≤(m:ℝ)∧(m:ℝ)≤z∧
     10≤h∧(h:ℝ)≤Real.log (m:ℝ)∧
     16*(m:ℝ)/(b:ℝ) ^ 6≤(g:ℝ)∧
     (g:ℝ)≤64*(m:ℝ)/(b:ℝ) ^ 6∧
     F.b3.card=b*m∧
     (∀ j,(F.bb j).card=m∧(F.a5 j).card=g)∧
     F.Valid∧F.cE (2*(m:ℝ))∧
     cy F.graph (1/(b:ℝ) ^ 40)≤
      Real.exp (-(m:ℝ)/((b:ℝ) ^ 30*((h:ℝ)+2) ^ 12)))
  (Hr:∀ᶠ b:ℕ in atTop,∃ κ:ℝ,0<κ∧
    ∀ᶠ a:ℕ in atTop,∃ (H:SimpleGraph (Fin a)) (P:Finset (Fin a)),
     Indep H P∧(1-2/(b:ℝ))*(a:ℝ)≤(P.card:ℝ)∧
     (∀ v∈P,∀ x y,x≠y→H.Adj v x→H.Adj v y→H.Adj x y)∧
     (∀ I:Finset (Fin a),Indep H I→
       ((P.filter fun v => ∃ u ∈ I, H.Adj u v).card : ℝ) ≤
         2*(a:ℝ)/(b:ℝ))∧
     cw H (κ*(a:ℝ)/(Real.log (a:ℝ)) ^ 12)):
  ∀ᶠ b:ℕ in atTop,
   ∃ k0 p0 η:ℝ,0<k0∧0<p0∧p0<1∧0<η∧
    ∀ᶠ X:ℝ in atTop,∃ (n A:ℕ) (F:a7 b n),
     F.Valid∧F.b3.card=A∧
     (1-1/(b:ℝ) ^ 10)*(b:ℝ)*X≤(A:ℝ)∧
     (A:ℝ)≤(b:ℝ)*X∧
     (∀ j,(F.bb j).card*b=A∧
       k0*X≤((F.bb j).card:ℝ)∧
       k0*X≤((F.a5 j).card:ℝ)∧
       ((F.a5 j).card:ℝ)≤66*X/(b:ℝ) ^ 4)∧
     F.cE (16*(A:ℝ)/(b:ℝ))∧
     cy F.graph p0≤Real.exp (-η*X/(Real.log (Real.log X)) ^ 36):=by
 filter_upwards [IW,Hr,ak.gT,eventually_ge_atTop (100:ℕ)]
  with b Et BV AQ hb
 obtain ⟨κ,Iy,Eh⟩:=BV
 obtain ⟨xN,BQ⟩:=Filter.eventually_atTop.mp Eh
 obtain ⟨Cz,Cr⟩:=Filter.eventually_atTop.mp AQ
 have oE:(100:ℝ)≤(b:ℝ):=by exact_mod_cast hb
 have k6:(0:ℝ)<(b:ℝ):=by linarith
 have nK:(1:ℝ)≤(b:ℝ):=by linarith
 let k0:ℝ:=1/(b:ℝ) ^ 6
 let p:ℝ:=1/(b:ℝ) ^ 40
 let p0:ℝ:=p/16
 let Fk:ℝ:=κ/(2*(3*(b:ℝ) ^ 9) ^ 12)
 let η:ℝ:=Fk/(256*(b:ℝ) ^ 46)
 have xV:0<p0:=by positivity
 have yl:p0<1:=by
  have:(1:ℝ)≤(b:ℝ) ^ 40:=one_le_pow₀ nK
  have ly:p≤1:=by rw [div_le_one (by positivity)]; exact this
  show p/16<1; linarith only [ly]
 have o2:0<η:=by positivity
 refine ⟨k0,p0,η,by positivity,xV,yl,o2,?_⟩
 rw [Filter.eventually_atTop]
 let vW:ℝ:=max (max (max Cz ((xN:ℝ)+10)) (max 400 (384*(b:ℝ) ^ 9)))
  (max (max (Real.exp κ+3) (4*max (Real.log (2*(b:ℝ) ^ 100)) 0+
    4*max (Real.log (4*(b:ℝ) ^ 46*Real.log (4*(b:ℝ)))) 0))
  (max (4*max (Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0+100)
    (4*max (Real.log (4/η)) 0+12+max (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0)))
 refine ⟨Real.exp (Real.exp vW),fun X hX=>?_⟩
 have cd:0<X:=lt_of_lt_of_le (Real.exp_pos _) hX
 have mJ:Real.exp vW≤Real.log X:=by
  rw [← Real.log_exp (Real.exp vW)]
  exact Real.log_le_log (Real.exp_pos _) hX
 have mh:0<Real.log X:=lt_of_lt_of_le (Real.exp_pos _) mJ
 let v:ℝ:=Real.log (Real.log X)
 have lP:vW≤v:=by
  rw [← Real.log_exp vW]
  exact Real.log_le_log (Real.exp_pos _) mJ
 have lZ:Real.exp v=Real.log X:=Real.exp_log mh
 have DS:Cz≤v:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
  (le_trans (le_max_left _ _) lP)
 have JC:(xN:ℝ)+10≤v:=le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
  (le_trans (le_max_left _ _) lP)
 have mC:400≤v:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
  (le_trans (le_max_left _ _) lP)
 have DD:384*(b:ℝ) ^ 9≤v:=le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
  (le_trans (le_max_left _ _) lP)
 have J6:Real.exp κ+3≤v:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
  (le_trans (le_max_right _ _) lP)
 have Jx:4*max (Real.log (2*(b:ℝ) ^ 100)) 0+
   4*max (Real.log (4*(b:ℝ) ^ 46*Real.log (4*(b:ℝ)))) 0≤v:=
  le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
   (le_trans (le_max_right _ _) lP)
 have BT:4*max (Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0+100≤v:=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
   (le_trans (le_max_right _ _) lP)
 have yH:4*max (Real.log (4/η)) 0+12+
   max (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0≤v:=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
   (le_trans (le_max_right _ _) lP)
 have et:0<v:=by linarith
 have nY:v≤Real.exp v:=by linarith [Real.add_one_le_exp v]
 obtain ⟨g,zz,wI,Dm,DU,yj,k9⟩:=Cr v DS
 have ln:0<g.M:=g.jB
 have tH:(0:ℝ)<(g.M:ℝ):=Nat.cast_pos.mpr ln
 have Ak:(0:ℝ)<(g.t:ℝ):=Nat.cast_pos.mpr k9
 have qb:(g.f:ℝ)≤(b:ℝ) ^ 5*v ^ 2:=by
  rw [Dm]
  have l8:=(Nat.ceil_lt_add_one (by positivity:(0:ℝ)≤(b:ℝ) ^ 4*v ^ 2)).le
  have h1:(1:ℝ)≤(b:ℝ) ^ 4*v ^ 2:=by
   have:(1:ℝ)≤(b:ℝ) ^ 4:=one_le_pow₀ nK
   nlinarith only [this,mC]
  have h2:2*((b:ℝ) ^ 4*v ^ 2)≤(b:ℝ) ^ 5*v ^ 2:=by
   rw [show (b:ℝ) ^ 5*v ^ 2=(b:ℝ)*((b:ℝ) ^ 4*v ^ 2) by ring]
   nlinarith only [oE,h1]
  linarith
 have sw:(b:ℝ) ^ 4*v ^ 2≤(g.f:ℝ):=by rw [Dm]; exact Nat.le_ceil _
 have tV:(g.Q:ℝ)≤v ^ 3:=by
  change ((g.L*g.f:ℕ):ℝ)≤v ^ 3
  push_cast; rw [wI]; push_cast
  have Lo:(b:ℝ) ^ 7≤v:=by
   have:(b:ℝ) ^ 7≤(b:ℝ) ^ 9:=pow_le_pow_right₀ nK (by norm_num)
   linarith
  calc (b : ℝ) ^ 2 * (g.f : ℝ) ≤ (b : ℝ) ^ 2 * ((b : ℝ) ^ 5 * v ^ 2) :=
        mul_le_mul_of_nonneg_left qb (by positivity)
   _=(b:ℝ) ^ 7*v ^ 2:=by ring
   _≤v*v ^ 2:=mul_le_mul_of_nonneg_right Lo (by positivity)
   _=v ^ 3:=by ring
 have wh:(0:ℝ)<(g.Q:ℝ):=Nat.cast_pos.mpr g.jS
 have uf:(g.d:ℝ)≤(b:ℝ) ^ 9*v ^ 2:=by
  rw [DU,wI]; push_cast
  calc ((b : ℝ) ^ 2) ^ 2 * (g.f : ℝ) ≤ (b : ℝ) ^ 4 * ((b : ℝ) ^ 5 * v ^ 2) := by
        rw [show ((b:ℝ) ^ 2) ^ 2=(b:ℝ) ^ 4 by ring]
        exact mul_le_mul_of_nonneg_left qb (by positivity)
   _=(b:ℝ) ^ 9*v ^ 2:=by ring
 have m6:Real.log (g.M:ℝ)≤3*(b:ℝ) ^ 9*v ^ 3:=by
  change Real.log ((g.Q ^ g.d:ℕ):ℝ)≤_
  rw [Nat.cast_pow,Real.log_pow]
  have wm:Real.log (g.Q:ℝ)≤3*v:=by
   calc Real.log (g.Q:ℝ)≤Real.log (v ^ 3):=Real.log_le_log wh tV
    _=(3:ℕ)*Real.log v:=Real.log_pow v 3
    _≤3*v:=by norm_num; linarith [Real.log_le_sub_one_of_pos et]
  have um:0≤Real.log (g.Q:ℝ):=Real.log_nonneg (by exact_mod_cast g.jS)
  calc (g.d:ℝ)*Real.log (g.Q:ℝ)
    ≤((b:ℝ) ^ 9*v ^ 2)*(3*v):=mul_le_mul uf wm um (by positivity)
   _=3*(b:ℝ) ^ 9*v ^ 3:=by ring
 have wu:Real.exp (v ^ 2)≤(g.t:ℝ):=by rw [yj]; exact Nat.le_ceil _
 have oK:(g.t:ℝ)≤Real.exp (2*v ^ 2):=by
  rw [yj]
  have h1:=(Nat.ceil_lt_add_one (Real.exp_pos (v ^ 2)).le).le
  have h2:(1:ℝ)≤Real.exp (v ^ 2):=Real.one_le_exp (by positivity)
  have h3:(2:ℝ)≤Real.exp (v ^ 2):=eE.trans (Real.exp_le_exp.mpr (by nlinarith only [mC]))
  calc (⌈Real.exp (v ^ 2)⌉₊:ℝ)≤2*Real.exp (v ^ 2):=by linarith
   _≤Real.exp (v ^ 2)*Real.exp (v ^ 2):=mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
   _=Real.exp (2*v ^ 2):=by rw [← Real.exp_add]; ring_nf
 have DC:Real.log (g.t:ℝ)≤(b:ℝ) ^ 9*v ^ 3:=by
  have h1:Real.log (g.t:ℝ)≤2*v ^ 2:=by
   rw [← Real.log_exp (2*v ^ 2)]
   exact Real.log_le_log Ak oK
  have h2:(2:ℝ)≤(b:ℝ) ^ 9:=by
   calc (2:ℝ)≤(b:ℝ) ^ 1:=by linarith
    _≤(b:ℝ) ^ 9:=pow_le_pow_right₀ nK (by norm_num)
  have h3:2*v ^ 2≤(b:ℝ) ^ 9*v ^ 2:=mul_le_mul_of_nonneg_right h2 (by positivity)
  have h4:(b:ℝ) ^ 9*v ^ 2≤(b:ℝ) ^ 9*v ^ 3:=by
   rw [show (b:ℝ) ^ 9*v ^ 3=(b:ℝ) ^ 9*v ^ 2*v by ring]
   nlinarith only [mC,show (0:ℝ)≤(b:ℝ) ^ 9*v ^ 2 by positivity]
  linarith
 have oV:Real.log ((g.M:ℝ)*(g.t:ℝ))≤Real.log X/4:=by
  rw [Real.log_mul tH.ne' Ak.ne',← lZ]
  have h1:4*(b:ℝ) ^ 9*v ^ 3≤v ^ 4/96:=by
   rw [le_div_iff₀ (by norm_num),show v ^ 4=v*v ^ 3 by ring]
   nlinarith only [DD,show (0:ℝ)≤v ^ 3 by positivity]
  have h2:=fF et.le
  linarith
 have ur:1≤g.d:=by
  rw [DU,wI]
  have:1≤g.f:=g.hf
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)
 have FZ:(g.Q:ℝ)≤(g.M:ℝ):=by
  change ((g.Q:ℕ):ℝ)≤((g.Q ^ g.d:ℕ):ℝ)
  exact_mod_cast Nat.le_self_pow (by omega:g.d≠0) g.Q
 have FU:2*v≤(g.M:ℝ):=by
  have J0:2*v≤(g.Q:ℝ):=by
   change 2*v≤((g.L*g.f:ℕ):ℝ)
   push_cast; rw [wI]; push_cast
   have GR:(1:ℝ)≤(b:ℝ) ^ 4:=one_le_pow₀ nK
   have FM:v ^ 2≤(g.f:ℝ):=by nlinarith only [sw,GR,mC]
   have td:(100:ℝ)≤(b:ℝ) ^ 2:=by nlinarith only [oE]
   nlinarith only [FM,td,mC]
  linarith
 have p6:(g.M:ℝ)/2≤(g.aa:ℝ):=by
  let DJ:Fin g.t:=⟨0,k9⟩
  have rJ:=g.eo DJ
  rw [g.cB DJ,zz] at rJ
  have hinv:4/(b:ℝ)≤1/2:=by rw [div_le_div_iff₀ k6 (by norm_num)]; linarith only [oE]
  nlinarith only [rJ,hinv,tH]
 have dI:(g.aa:ℝ)≤(g.M:ℝ):=by
  let DJ:Fin g.t:=⟨0,k9⟩
  rw [← g.cB DJ,← g.ds]
  exact_mod_cast Finset.card_le_univ (g.blocks DJ)
 have FL:v≤(g.aa:ℝ):=by linarith
 have uh:xN≤g.aa:=by
  exact_mod_cast (by linarith:(xN:ℝ)≤(g.aa:ℝ))
 have FB:(3:ℝ)≤(g.aa:ℝ):=by linarith
 have ni:0<Real.log (g.aa:ℝ):=Real.log_pos (by linarith)
 have vd:Real.log (g.aa:ℝ)≤3*(b:ℝ) ^ 9*v ^ 3:=
  (Real.log_le_log (by linarith) dI).trans m6
 have rn:Real.log X/2≤Real.log (X/(g.M:ℝ)):=by
  rw [Real.log_div cd.ne' tH.ne']
  have BM:Real.log (g.M:ℝ)≤Real.log X/4:=by
   have Dy:0≤Real.log (g.t:ℝ):=Real.log_nonneg (by exact_mod_cast k9)
   rw [Real.log_mul tH.ne' Ak.ne'] at oV
   linarith
  linarith
 have Br:2*(b:ℝ) ^ 100*(g.t:ℝ)≤X/(g.M:ℝ):=by
  rw [le_div_iff₀ tH]
  have h1:Real.log (2*(b:ℝ) ^ 100)≤Real.log X/4:=by
   rw [← lZ]
   have:4*max (Real.log (2*(b:ℝ) ^ 100)) 0≤v:=by
    have:0≤ max (Real.log (4*(b:ℝ) ^ 46*Real.log (4*(b:ℝ)))) 0:=le_max_right _ _
    linarith
   linarith [le_max_left (Real.log (2*(b:ℝ) ^ 100)) 0]
  have Aw:Real.log (2*(b:ℝ) ^ 100*(g.t:ℝ)*(g.M:ℝ))≤Real.log X:=by
   rw [show 2*(b:ℝ) ^ 100*(g.t:ℝ)*(g.M:ℝ)=
     (2*(b:ℝ) ^ 100)*((g.M:ℝ)*(g.t:ℝ)) by ring,
    Real.log_mul (by positivity) (by positivity)]
   linarith [mh]
  exact (Real.log_le_log_iff (by positivity) cd).mp Aw
 have wd:(b:ℝ) ^ 100≤X/(g.M:ℝ):=by
  have tJ:(1:ℝ)≤(g.t:ℝ):=by exact_mod_cast k9
  nlinarith only [Br,tJ,show (0:ℝ)<(b:ℝ) ^ 100 by positivity]
 obtain ⟨m,h,gsz,nF,pW,rO,rP,_,j9,sj,vL,_,
   hF_cols,hF_val,q6,rg⟩:=Et (X/(g.M:ℝ)) wd
 obtain ⟨k7,P,_,o7,mL,qE,nZ⟩:=BQ g.aa uh
 have At:(2:ℝ)≤(b:ℝ) ^ 10:=by
  calc (2:ℝ)≤(b:ℝ) ^ 1:=by linarith
   _≤(b:ℝ) ^ 10:=pow_le_pow_right₀ nK (by norm_num)
 have m4:X/(g.M:ℝ)/2≤(m:ℝ):=by
  have hinv:1/(b:ℝ) ^ 10≤1/2:=one_div_le_one_div_of_le (by norm_num) At
  nlinarith only [rO,hinv,show 0<X/(g.M:ℝ) by positivity]
 have EE:2*(b:ℝ) ^ 6*(g.t:ℝ)≤(m:ℝ):=by
  have G6:(2:ℝ)≤(b:ℝ) ^ 94:=by
   calc (2:ℝ)≤(b:ℝ) ^ 1:=by linarith
    _≤(b:ℝ) ^ 94:=pow_le_pow_right₀ nK (by norm_num)
  have:2*(b:ℝ) ^ 6*(g.t:ℝ)≤(b:ℝ) ^ 100*(g.t:ℝ):=by
   rw [show (b:ℝ) ^ 100*(g.t:ℝ)=(b:ℝ) ^ 94*((b:ℝ) ^ 6*(g.t:ℝ)) by ring]
   nlinarith only [G6,show (0:ℝ)<(b:ℝ) ^ 6*(g.t:ℝ) by positivity]
  linarith
 have ma:(0:ℝ)<(m:ℝ):=by linarith [show (0:ℝ)<2*(b:ℝ) ^ 6*(g.t:ℝ) by positivity]
 have Hv:Real.exp (Real.log X/2)/2≤(m:ℝ):=by
  have h1:Real.exp (Real.log X/2)≤X/(g.M:ℝ):=by
   rw [← Real.exp_log (show 0<X/(g.M:ℝ) by positivity)]
   exact Real.exp_le_exp.mpr rn
  linarith
 have zE:Real.log X/2≤Real.log (2*(m:ℝ)):=by
  rw [← Real.log_exp (Real.log X/2)]
  exact Real.log_le_log (Real.exp_pos _) (by linarith)
 have pE:2*(b:ℝ) ^ 46*Real.log (4*(b:ℝ))≤(m:ℝ):=by
  have lD:0<4*(b:ℝ) ^ 46*Real.log (4*(b:ℝ)):=by
   have:0<Real.log (4*(b:ℝ)):=Real.log_pos (by linarith)
   positivity
  have h1:Real.log (4*(b:ℝ) ^ 46*Real.log (4*(b:ℝ)))≤Real.log X/2:=by
   rw [← lZ]
   have:0≤ max (Real.log (2*(b:ℝ) ^ 100)) 0:=le_max_right _ _
   linarith [le_max_left (Real.log (4*(b:ℝ) ^ 46*Real.log (4*(b:ℝ)))) 0]
  have h2:4*(b:ℝ) ^ 46*Real.log (4*(b:ℝ))≤2*(m:ℝ):=
   (Real.log_le_log_iff lD (by positivity)).mp (h1.trans zE)
  linarith
 have rk:((h:ℝ)+2)≤2*Real.exp v:=by
  have Ck:(1:ℝ)≤(g.M:ℝ):=by exact_mod_cast ln
  have xC:(m:ℝ)≤X:=rP.trans (div_le_self cd.le Ck)
  have Kw:Real.log (m:ℝ)≤Real.exp v:=by
   rw [lZ]; exact Real.log_le_log ma xC
  linarith
 have sK:((h:ℝ)+2) ^ 12≤(2:ℝ) ^ 12*Real.exp (12*v):=by
  calc ((h:ℝ)+2) ^ 12≤(2*Real.exp v) ^ 12:=pow_le_pow_left₀ (by positivity) rk 12
   _=(2:ℝ) ^ 12*(Real.exp v) ^ 12:=mul_pow _ _ _
   _=(2:ℝ) ^ 12*Real.exp (12*v):=by rw [← Real.exp_nat_mul]; norm_num
 have Fw:12*v≤Real.exp v/4:=by
  have h:=eY et.le
  nlinarith only [h,mC]
 have rV:2*(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12≤(m:ℝ):=by
  have lD:0<4*(b:ℝ) ^ 30*(2:ℝ) ^ 12:=by positivity
  have h1:Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12)≤Real.exp v/4:=by
   have Mf:4*Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12)+100≤Real.exp v:=
    ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num)) le_rfl).trans BT).trans nY
   have h4:4*Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12)≤Real.exp v:=
    (le_add_of_nonneg_right (by norm_num)).trans Mf
   rw [le_div_iff₀ (by norm_num),mul_comm]; exact h4
  have h2:Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12)+12*v≤Real.log X/2:=by
   rw [← lZ]; linarith
  have h3:4*(b:ℝ) ^ 30*(2:ℝ) ^ 12*Real.exp (12*v)≤Real.exp (Real.log X/2):=by
   calc 4*(b:ℝ) ^ 30*(2:ℝ) ^ 12*Real.exp (12*v)
     =Real.exp (Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12))*Real.exp (12*v):=by
         rw [Real.exp_log lD]
    _=Real.exp (Real.log (4*(b:ℝ) ^ 30*(2:ℝ) ^ 12)+12*v):=(Real.exp_add _ _).symm
    _≤Real.exp (Real.log X/2):=Real.exp_le_exp.mpr h2
  have h4:4*(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12≤
    4*(b:ℝ) ^ 30*(2:ℝ) ^ 12*Real.exp (12*v):=by
   rw [show 4*(b:ℝ) ^ 30*(2:ℝ) ^ 12*Real.exp (12*v)=
    4*(b:ℝ) ^ 30*((2:ℝ) ^ 12*Real.exp (12*v)) by ring]
   exact mul_le_mul_of_nonneg_left sK (by positivity)
  linarith
 have CQ:32*(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12≤(g.t:ℝ):=by
  have lD:0<32*(b:ℝ) ^ 30*(2:ℝ) ^ 12:=by positivity
  have h1:12*v+Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)≤v ^ 2:=by
   have hc:12+Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)≤v:=by
    have tN:(0:ℝ)≤4*max (Real.log (4/η)) 0:=
     mul_nonneg (by norm_num) (le_max_right _ 0)
    have qO:=le_max_left (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0
    have lL:0+12+Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)≤
      4*max (Real.log (4/η)) 0+12+max (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0:=
     add_le_add (add_le_add tN le_rfl) qO
    rw [zero_add] at lL
    exact lL.trans yH
   nlinarith only [hc,mC]
  have h2:32*(b:ℝ) ^ 30*(2:ℝ) ^ 12*Real.exp (12*v)≤Real.exp (v ^ 2):=by
   calc _=Real.exp (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12))*Real.exp (12*v):=by
         rw [Real.exp_log lD]
    _=Real.exp (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)+12*v):=(Real.exp_add _ _).symm
    _≤Real.exp (v ^ 2):=Real.exp_le_exp.mpr (by linarith)
  calc 32*(b:ℝ) ^ 30*((h:ℝ)+2) ^ 12
    ≤32*(b:ℝ) ^ 30*((2:ℝ) ^ 12*Real.exp (12*v)):=
        mul_le_mul_of_nonneg_left sK (by positivity)
   _=32*(b:ℝ) ^ 30*(2:ℝ) ^ 12*Real.exp (12*v):=by ring
   _≤(g.t:ℝ):=h2.trans wu
 have nR:κ≤(Real.log (g.aa:ℝ)) ^ 12:=by
  have h1:κ≤Real.log (g.aa:ℝ):=by
   rw [← Real.log_exp κ]
   exact Real.log_le_log (Real.exp_pos κ) (by linarith)
  have h2:(1:ℝ)≤Real.log (g.aa:ℝ):=by
   rw [← Real.log_exp 1]
   exact Real.log_le_log (Real.exp_pos 1) (by
    have:=Real.exp_one_lt_d9; linarith)
  calc κ≤(Real.log (g.aa:ℝ)) ^ 1:=by simpa using h1
   _≤(Real.log (g.aa:ℝ)) ^ 12:=pow_le_pow_right₀ h2 (by norm_num)
 have Jf:128*(b:ℝ) ^ 46*η*X/v ^ 36≤
   (m:ℝ)*(κ*(g.aa:ℝ)/(Real.log (g.aa:ℝ)) ^ 12):=by
  have xx:(Real.log (g.aa:ℝ)) ^ 12≤(3*(b:ℝ) ^ 9) ^ 12*v ^ 36:=by
   calc (Real.log (g.aa:ℝ)) ^ 12
     ≤(3*(b:ℝ) ^ 9*v ^ 3) ^ 12:=pow_le_pow_left₀ ni.le vd 12
    _=(3*(b:ℝ) ^ 9) ^ 12*v ^ 36:=by ring
  have zR:Fk*(g.M:ℝ)/v ^ 36≤
    κ*(g.aa:ℝ)/(Real.log (g.aa:ℝ)) ^ 12:=by
   calc Fk*(g.M:ℝ)/v ^ 36
     =κ*((g.M:ℝ)/2)/((3*(b:ℝ) ^ 9) ^ 12*v ^ 36):=by simp only [Fk]; ring
    _≤κ*(g.aa:ℝ)/((3*(b:ℝ) ^ 9) ^ 12*v ^ 36):=
         div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p6 Iy.le) (by positivity)
    _≤κ*(g.aa:ℝ)/(Real.log (g.aa:ℝ)) ^ 12:=
         div_le_div_of_nonneg_left (by positivity) (by positivity) xx
  calc 128*(b:ℝ) ^ 46*η*X/v ^ 36
    =(X/(g.M:ℝ)/2)*(Fk*(g.M:ℝ)/v ^ 36):=by
        simp only [η]; field_simp; ring
   _ ≤ (m : ℝ) * (κ * (g.aa : ℝ) / (Real.log (g.aa : ℝ)) ^ 12) :=
        mul_le_mul m4 zR (by positivity) ma.le
 have sn:2+2*(g.t:ℝ)*(g.M:ℝ)≤η*X/v ^ 36:=by
  have h1:(1:ℝ)≤(g.t:ℝ)*(g.M:ℝ):=by
   have:(1:ℝ)≤(g.t:ℝ):=by exact_mod_cast k9
   have:(1:ℝ)≤(g.M:ℝ):=by exact_mod_cast ln
   exact one_le_mul_of_one_le_of_one_le ‹_› this
  have Gy:4*(g.t:ℝ)*(g.M:ℝ)*v ^ 36/η≤X:=by
   have x8:Real.log (4/η)≤Real.log X/4:=by
    rw [← lZ]
    have tN:4*Real.log (4/η)≤4*max (Real.log (4/η)) 0:=
     mul_le_mul_of_nonneg_left (le_max_left _ 0) (by norm_num)
    have qO:(0:ℝ)≤ max (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0:=le_max_right _ 0
    have lL:4*Real.log (4/η)+0+0≤
      4*max (Real.log (4/η)) 0+12+max (Real.log (32*(b:ℝ) ^ 30*(2:ℝ) ^ 12)) 0:=
     add_le_add (add_le_add tN (by norm_num)) qO
    rw [add_zero,add_zero] at lL
    have h4:4*Real.log (4/η)≤Real.exp v:=(lL.trans yH).trans nY
    linarith only [h4]
   have IP:Real.log (v ^ 36)≤Real.log X/4:=by
    rw [Real.log_pow,← lZ]
    have LA:Real.log v≤v:=by linarith only [Real.log_le_sub_one_of_pos et]
    have yW:=eY et.le
    push_cast
    nlinarith only [LA,yW,mC]
   have Aw:Real.log ((4/η)*((g.M:ℝ)*(g.t:ℝ))*v ^ 36)≤Real.log X:=by
    rw [Real.log_mul (by positivity) (by positivity),
     Real.log_mul (by positivity) (by positivity)]
    linarith only [x8,oV,IP,mh]
   have hex:=(Real.log_le_log_iff (by positivity) cd).mp Aw
   rwa [show (4/η)*((g.M:ℝ)*(g.t:ℝ))*v ^ 36=
    4*(g.t:ℝ)*(g.M:ℝ)*v ^ 36/η by ring] at hex
  have IB:4*(g.t:ℝ)*(g.M:ℝ)≤η*X/v ^ 36:=by
   rw [le_div_iff₀ (by positivity)]
   have h:=(div_le_iff₀ o2).mp Gy
   linarith only [h,mul_comm X η]
  linarith only [h1,IB]
 exact jw hb g zz wI k9 cd rfl (by linarith) Iy o2 pW
  rO rP j9 sj vL (fun j=>(hF_cols j).1) (fun j=>(hF_cols j).2)
  hF_val q6 rg k7 P o7 mL qE nZ
  pE rV EE CQ ni nR Jf sn
lemma jG:
  ∀ᶠ b:ℕ in atTop,
   ∃ k0 p0 η:ℝ,0<k0∧0<p0∧p0<1∧0<η∧
    ∀ᶠ X:ℝ in atTop,∃ (n A:ℕ) (F:a7 b n),
     F.Valid∧F.b3.card=A∧
     (1-1/(b:ℝ) ^ 10)*(b:ℝ)*X≤(A:ℝ)∧
     (A:ℝ)≤(b:ℝ)*X∧
     (∀ j,(F.bb j).card*b=A∧
       k0*X≤((F.bb j).card:ℝ)∧
       k0*X≤((F.a5 j).card:ℝ)∧
       ((F.a5 j).card:ℝ)≤66*X/(b:ℝ) ^ 4)∧
     F.cE (16*(A:ℝ)/(b:ℝ))∧
     cy F.graph p0≤Real.exp (-η*X/(Real.log (Real.log X)) ^ 36):=
 gg je i5
end
end aL
end
section
namespace aL
open scoped BigOperators
open Filter
open jZ.bs.aI
open ak (aq aD av al)
noncomputable section
def eT {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ}
  (p:Fin g.t) (x:g.Pt) (π:av g.b lc gc)
  (T:Finset (g.al lc gc)):Finset (aq g.b lc gc):=
 Finset.univ.filter fun w=>g.aw p x π w∈T
def ay {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ}
  (H:SimpleGraph (aq g.b lc gc))
  (p:Fin g.t) (x:g.Pt) (π:av g.b lc gc)
  (T:Finset (g.al lc gc)):Prop:=
 bR H (eT p x π T)
def aQ {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ}
  (p0:ℝ) (T:Finset (g.al lc gc)) (p:Fin g.t) (x:g.Pt):Prop:=
 (∃ c:Fin g.b,(lc:ℝ)*p0/4≤
   ((Finset.univ.filter fun i:Fin lc=>al.leaf x c i∈T).card:ℝ))∨
 (∃ c:Fin g.b,(gc c:ℝ)*p0/4≤
   ((Finset.univ.filter fun i : Fin (gc c) =>
     al.guard c (g.a9 p x c) (g.cY p x) i∈T).card:ℝ))
lemma gy {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ}
  {k0 p0 ξ X:ℝ} (ug:0<k0) (lq:0<p0) (hX:0<X)
  (yV:k0*X≤(lc:ℝ)) (yZ:∀ c,k0*X≤(gc c:ℝ))
  {T:Finset (g.al lc gc)} (hT:(T.card:ℝ)≤ξ*(g.M:ℝ)*X)
  (p:Fin g.t):
  (((g.blocks p).filter fun x => aQ p0 T p x).card : ℝ) ≤
    4*ξ*(g.M:ℝ)/(p0*k0):=by
 let S:=(g.blocks p).filter fun x=>aQ p0 T p x
 let slice:g.Pt→Finset (g.al lc gc):=fun x=>T.filter fun v=>g.inBlock p x v
 have lg:(S:Set g.Pt).PairwiseDisjoint slice:=by
  intro x₁ _ lf _ la
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v nt ot
  exact la (g.c7 (Finset.mem_filter.mp nt).2 (Finset.mem_filter.mp ot).2)
 have k8:S.biUnion slice⊆T:=by
  intro v hv
  obtain ⟨x,_,Dd⟩:=Finset.mem_biUnion.mp hv
  exact (Finset.mem_filter.mp Dd).1
 have tF:∑ x∈S,(slice x).card≤T.card:=by
  rw [← Finset.card_biUnion lg]
  exact Finset.card_le_card k8
 have om:∀ x∈S,k0*X*p0/4≤((slice x).card:ℝ):=by
  intro x hx
  have Bm:g.isBlock p x:=by
   have hm:=(Finset.mem_filter.mp hx).1
   simpa [ak.blocks] using hm
  have Jy:=(Finset.mem_filter.mp hx).2
  rcases Jy with ⟨c,hc⟩ | ⟨c,hc⟩
  ·let A:=Finset.univ.filter fun i:Fin lc=>al.leaf x c i∈T
   let f:Fin lc→ g.al lc gc:=fun i=>al.leaf x c i
   have qI:Function.Injective f:=fun i₁ i₂ h=>by
    cases h; rfl
   have vO:A.image f⊆slice x:=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,⟨Bm,rfl⟩⟩
   have As:A.card≤(slice x).card:=by
    rw [← Finset.card_image_of_injective A qI]
    exact Finset.card_le_card vO
   have DP:(A.card:ℝ)≤((slice x).card:ℝ):=Nat.cast_le.mpr As
   nlinarith
  ·let A:=Finset.univ.filter fun i:Fin (gc c)=>
    al.guard c (g.a9 p x c) (g.cY p x) i∈T
   let f:Fin (gc c)→ g.al lc gc:=fun i=>
    al.guard c (g.a9 p x c) (g.cY p x) i
   have qI:Function.Injective f:=fun i₁ i₂ h=>by
    simp only [f,al.guard.injEq] at h
    exact eq_of_heq h.2.2.2
   have vO:A.image f⊆slice x:=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2,⟨Bm,rfl⟩⟩
   have As:A.card≤(slice x).card:=by
    rw [← Finset.card_image_of_injective A qI]
    exact Finset.card_le_card vO
   have DP:(A.card:ℝ)≤((slice x).card:ℝ):=Nat.cast_le.mpr As
   have NX:=yZ c
   nlinarith
 have FI:(S.card:ℝ)*(k0*X*p0/4)≤(T.card:ℝ):=by
  calc (S.card:ℝ)*(k0*X*p0/4)
    =∑ _x∈S,(k0*X*p0/4):=by simp
   _≤∑ x∈S,((slice x).card:ℝ):=Finset.sum_le_sum om
   _≤(T.card:ℝ):=by exact_mod_cast tF
 have pI:0<p0*k0:=mul_pos lq ug
 rw [le_div_iff₀ pI]
 have Jl:0<X:=hX
 nlinarith
lemma f5 (g : ak) {lc : ℕ} {gc : Fin g.b → ℕ}
  (H:SimpleGraph (aq g.b lc gc))
  {k0 p0 ow ξ X:ℝ} (ug:0<k0) (lq:0<p0) (ly:p0≤1)
  (vU:0≤ow) (hX:0<X)
  (yV:k0*X≤(lc:ℝ)) (yZ:∀ c,k0*X≤(gc c:ℝ))
  (vA:2*af p0 (bR H)≤ow)
  (nd:∑ _c:Fin g.b,Real.exp (-((lc:ℝ)*p0)/8)+
       ∑ c:Fin g.b,Real.exp (-((gc c:ℝ)*p0)/8)≤1/2)
  (ao:ℕ) (md:0<ao)
  (B8:4*ξ*(g.M:ℝ)/(p0*k0)≤(g.aa:ℝ)/(8*(ao:ℝ) ^ 3))
  (AA:(2:ℝ) ^ (Fintype.card (g.al lc gc)+g.t*g.aa)*
    ow ^ ⌈(g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3)⌉₊<1):
  ∃ π:Fin g.t→ g.Pt→av g.b lc gc,
   ∀ T:Finset (g.al lc gc),(T.card:ℝ)≤ξ*(g.M:ℝ)*X→
    (g.t:ℝ)/2≤
      ((Finset.univ.filter fun p : Fin g.t =>
        (((g.blocks p).filter fun x => ay H p x (π p x) T).card : ℝ) ≤
          (g.aa:ℝ)/(4*(ao:ℝ) ^ 3)).card:ℝ):=by
 let Ω:=Fin g.t→ g.Pt→av g.b lc gc
 let μ:=ag.uniform Ω
 let lJ:ℕ:=⌈(g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3)⌉₊
 let qo:Finset (g.al lc gc)→Ω→Prop:=fun T π=>
  (T.card:ℝ)≤ξ*(g.M:ℝ)*X∧
    ¬ ((g.t : ℝ) / 2 ≤
     ((Finset.univ.filter fun p : Fin g.t =>
       (((g.blocks p).filter fun x => ay H p x (π p x) T).card : ℝ) ≤
         (g.aa:ℝ)/(4*(ao:ℝ) ^ 3)).card:ℝ))
 have w0:∀ T:Finset (g.al lc gc),
   μ.au (qo T)≤(2:ℝ) ^ (g.t*g.aa)*ow ^ lJ:=by
  intro T
  by_cases hT:(T.card:ℝ)≤ξ*(g.M:ℝ)*X
  ·let ys:Finset (Fin g.t×g.Pt):=
    Finset.univ.filter fun px=>g.isBlock px.1 px.2
   have q7:ys.card=g.t*g.aa:=by
    have heq:ys=Finset.univ.biUnion (fun p:Fin g.t=>(g.blocks p).image (Prod.mk p)):=by
     ext ⟨p,x⟩
     simp [ys,ak.blocks]
    rw [heq,Finset.card_biUnion]
    ·calc ∑ p:Fin g.t,((g.blocks p).image (Prod.mk p)).card
       =∑ p:Fin g.t,(g.blocks p).card:=by
           apply Finset.sum_congr rfl; intro p _
           exact Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2)
      _=∑ _p:Fin g.t,g.aa:=by
           apply Finset.sum_congr rfl; intro p _; exact g.cB p
      _=g.t*g.aa:=by simp
    ·intro p₁ _ p₂ _ la
     dsimp only [Function.onFun]
     rw [Finset.disjoint_left]
     intro px h₁ h₂
     obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp h₁
     obtain ⟨_,_,nj⟩:=Finset.mem_image.mp h₂
     exact la (Prod.mk.inj nj).1.symm
   let U:Finset (Fin g.t×g.Pt):=ys.filter fun px=>¬ aQ p0 T px.1 px.2
   have EV:U.card≤g.t*g.aa:=
    (Finset.card_filter_le _ _).trans q7.le
   let eC:Ω ≃ (Fin g.t×g.Pt→av g.b lc gc):=
    { toFun := fun π px => π px.1 px.2
      invFun:=fun f p x=>f (p,x)
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
   have sQ:∀ π:Ω,qo T π→
     lJ≤(U.filter fun px=>ay H px.1 px.2 (eC π px) T).card:=by
    intro π ⟨_,hnot⟩
    push Not at hnot
    let lu:=Finset.univ.filter fun p:Fin g.t=>
     (((g.blocks p).filter fun x => ay H p x (π p x) T).card : ℝ) ≤
       (g.aa:ℝ)/(4*(ao:ℝ) ^ 3)
    let m9:=Finset.univ.filter fun p:Fin g.t=>
     (g.aa:ℝ)/(4*(ao:ℝ) ^ 3)<
       (((g.blocks p).filter fun x=>ay H p x (π p x) T).card:ℝ)
    have x9:m9=Finset.univ.filter (fun p=>p∉lu):=by
     ext p; simp [m9,lu]
    have An:lu.card+m9.card=g.t:=by
     have:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin g.t)))
      (p:=fun p=>p∈lu)
     rw [← x9] at this
     simpa [lu] using this
    have FD:(g.t:ℝ)/2<(m9.card:ℝ):=by
     have:(lu.card:ℝ)+(m9.card:ℝ)=(g.t:ℝ):=by exact_mod_cast An
     linarith
    have ER:m9.biUnion (fun p=>
      ((g.blocks p).filter fun x =>
        ay H p x (π p x) T∧¬ aQ p0 T p x).image (Prod.mk p))⊆
      U.filter fun px=>ay H px.1 px.2 (eC π px) T:=by
     intro px wP
     obtain ⟨p,_,hx⟩:=Finset.mem_biUnion.mp wP
     obtain ⟨x,pg,rfl⟩:=Finset.mem_image.mp hx
     obtain ⟨Bm,uk,tX⟩:=Finset.mem_filter.mp pg
     have IK:g.isBlock p x:=by simpa [ak.blocks] using Bm
     exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,IK⟩,tX⟩,uk⟩
    have we:(∑ p∈m9,
      ((g.blocks p).filter fun x =>
        ay H p x (π p x) T∧¬ aQ p0 T p x).card)≤
      (U.filter fun px=>ay H px.1 px.2 (eC π px) T).card:=by
     calc _=∑ p∈m9,(((g.blocks p).filter fun x=>
           ay H p x (π p x) T∧¬ aQ p0 T p x).image (Prod.mk p)).card:=by
           apply Finset.sum_congr rfl; intro p _
           exact (Finset.card_image_of_injective _ (fun _ _ h=>(Prod.mk.inj h).2)).symm
      _ = (m9.biUnion _).card := by
           rw [Finset.card_biUnion]
           intro p₁ _ p₂ _ la
           dsimp only [Function.onFun]
           rw [Finset.disjoint_left]
           intro px h₁ h₂
           obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp h₁
           obtain ⟨_,_,nj⟩:=Finset.mem_image.mp h₂
           exact la (Prod.mk.inj nj).1.symm
      _≤_:=Finset.card_le_card ER
    have xF:∀ p∈m9,(g.aa:ℝ)/(8*(ao:ℝ) ^ 3)≤
      (((g.blocks p).filter fun x =>
        ay H p x (π p x) T∧¬ aQ p0 T p x).card:ℝ):=by
     intro p hp
     have yj:=(Finset.mem_filter.mp hp).2
     have Jy:(((g.blocks p).filter fun x=>aQ p0 T p x).card:ℝ)≤
       (g.aa:ℝ)/(8*(ao:ℝ) ^ 3):=
      (gy ug lq hX yV yZ hT p).trans B8
     have l6:((g.blocks p).filter fun x=>ay H p x (π p x) T)⊆
       ((g.blocks p).filter fun x=>aQ p0 T p x)∪
       ((g.blocks p).filter fun x =>
         ay H p x (π p x) T∧¬ aQ p0 T p x):=by
      intro x hx
      obtain ⟨Bm,uk⟩:=Finset.mem_filter.mp hx
      by_cases hm:aQ p0 T p x
      ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Bm,hm⟩)
      ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Bm,uk,hm⟩)
     have Hg:((g.blocks p).filter fun x=>ay H p x (π p x) T).card≤
       ((g.blocks p).filter fun x=>aQ p0 T p x).card+
       ((g.blocks p).filter fun x =>
         ay H p x (π p x) T∧¬ aQ p0 T p x).card:=
      (Finset.card_le_card l6).trans (Finset.card_union_le _ _)
     have JX:(((g.blocks p).filter fun x=>ay H p x (π p x) T).card:ℝ)≤
       (((g.blocks p).filter fun x=>aQ p0 T p x).card:ℝ)+
       (((g.blocks p).filter fun x =>
         ay H p x (π p x) T∧¬ aQ p0 T p x).card:ℝ):=by
      exact_mod_cast Hg
     have FR:(0:ℝ)<(ao:ℝ) ^ 3:=by positivity
     have:(g.aa:ℝ)/(4*(ao:ℝ) ^ 3)-(g.aa:ℝ)/(8*(ao:ℝ) ^ 3)=
       (g.aa:ℝ)/(8*(ao:ℝ) ^ 3):=by ring
     linarith
    have ue:(g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3)≤
      ((U.filter fun px=>ay H px.1 px.2 (eC π px) T).card:ℝ):=by
     have yx:0≤(g.aa:ℝ)/(8*(ao:ℝ) ^ 3):=by positivity
     have I8:(m9.card:ℝ)*((g.aa:ℝ)/(8*(ao:ℝ) ^ 3))≤
       ∑ p∈m9,(((g.blocks p).filter fun x=>
        ay H p x (π p x) T∧¬ aQ p0 T p x).card:ℝ):=by
      calc _=∑ _p∈m9,((g.aa:ℝ)/(8*(ao:ℝ) ^ 3)):=by simp
       _≤_:=Finset.sum_le_sum xF
     have BF:(∑ p∈m9,(((g.blocks p).filter fun x=>
        ay H p x (π p x) T∧¬ aQ p0 T p x).card:ℝ))≤
       ((U.filter fun px=>ay H px.1 px.2 (eC π px) T).card:ℝ):=by
      exact_mod_cast we
     have hmul:(g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3)=
       ((g.t:ℝ)/2)*((g.aa:ℝ)/(8*(ao:ℝ) ^ 3)):=by ring
     nlinarith
    exact Nat.ceil_le.mpr ue
   have uA:∀ px∈U,
     (ag.uniform (av g.b lc gc)).au
       (fun σ=>ay H px.1 px.2 σ T)≤ow:=by
    rintro ⟨p,x⟩ wP
    have tX:=(Finset.mem_filter.mp wP).2
    simp only [aQ,not_or,not_exists,not_le] at tX
    let Lp:Fin g.b→Finset (Fin lc):=
     fun c=>Finset.univ.filter fun i=>al.leaf x c i∈T
    let Gp:∀ c:Fin g.b,Finset (Fin (gc c)):=
     fun c=>Finset.univ.filter fun i=>
      al.guard c (g.a9 p x c) (g.cY p x) i∈T
    have xc:(fun σ:av g.b lc gc=>ay H p x σ T)=
      (fun σ=>bR H (aX σ Lp Gp)):=by
     funext σ
     simp only [ay,eT,cH,Lp,Gp]
    rw [xc]
    have Lu:∀ c,((Lp c).card:ℝ)<(lc:ℝ)*p0/2:=by
     intro c
     have h1:=tX.1 c
     have h2:0<(lc:ℝ)*p0:=mul_pos (lt_of_lt_of_le (mul_pos ug hX) yV) lq
     linarith
    have MD:∀ c,((Gp c).card:ℝ)<(gc c:ℝ)*p0/2:=by
     intro c
     have h1:=tX.2 c
     have h2:0<(gc c:ℝ)*p0:=mul_pos (lt_of_lt_of_le (mul_pos ug hX) (yZ c)) lq
     linarith
    exact (dD H lq.le ly Lp Gp Lu MD nd).trans vA
   calc μ.au (qo T)
     ≤μ.au (fun π=>lJ≤(U.filter fun px=>
         ay H px.1 px.2 (eC π px) T).card):=μ.aO sQ
    _ = (ag.uniform (Fin g.t × g.Pt → av g.b lc gc)).au
          (fun f=>lJ≤(U.filter fun px=>ay H px.1 px.2 (f px) T).card):=
         bJ eC
          (fun f=>lJ≤(U.filter fun px=>ay H px.1 px.2 (f px) T).card)
    _ = (ag.pi (fun _ : Fin g.t × g.Pt => ag.uniform (av g.b lc gc))).au
          (fun f=>lJ≤(U.filter fun px=>ay H px.1 px.2 (f px) T).card):=
         (eO _).symm
    _ ≤ (2 : ℝ) ^ U.card * ow ^ lJ :=
         cN _ U (fun px σ=>ay H px.1 px.2 σ T)
          lJ vU uA
    _ ≤ (2 : ℝ) ^ (g.t * g.aa) * ow ^ lJ := by
         apply mul_le_mul_of_nonneg_right _ (pow_nonneg vU _)
         exact pow_le_pow_right₀ (by norm_num) EV
  ·have pM:μ.au (qo T)=0:=le_antisymm
    (calc μ.au (qo T)≤μ.au (fun _=>False):=μ.aO (fun _ h=>hT h.1)
      _=0:=by simp [ag.au])
    (μ.bD _)
   rw [pM]
   positivity
 have yu:μ.au (fun π=>∃ T:Finset (g.al lc gc),qo T π)<1:=by
  calc μ.au (fun π=>∃ T:Finset (g.al lc gc),qo T π)
    ≤∑ T:Finset (g.al lc gc),μ.au (qo T):=aU μ _
   _≤∑ _T:Finset (g.al lc gc),(2:ℝ) ^ (g.t*g.aa)*ow ^ lJ:=
        Finset.sum_le_sum fun T _=>w0 T
   _ = (2 : ℝ) ^ Fintype.card (g.al lc gc) *
         ((2:ℝ) ^ (g.t*g.aa)*ow ^ lJ):=by
        simp [Fintype.card_finset]
   _ = (2 : ℝ) ^ (Fintype.card (g.al lc gc) + g.t * g.aa) * ow ^ lJ := by
        rw [pow_add,mul_assoc]
   _<1:=AA
 obtain ⟨π,hπ⟩:=aT μ yu
 refine ⟨π,fun T hT=>?_⟩
 by_contra pS
 exact hπ ⟨T,hT,pS⟩
lemma eB {z:ℝ} (hz:0≤z) (k:ℕ):
  z ^ k≤(Nat.factorial k:ℝ)*Real.exp z:=by
 have h:=Real.pow_div_factorial_le_exp z hz k
 have hf:(0:ℝ)<(Nat.factorial k:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos k)
 exact (div_le_iff₀ hf).mp h |>.trans_eq (mul_comm _ _)
lemma eS (C:ℝ) (_hC:0≤C):
  ∀ z:ℝ,max 1 (240*C+1)≤z→C*z ^ 4≤Real.exp z/2:=by
 intro z hz
 have LD:1≤z:=le_trans (le_max_left _ _) hz
 have Oh:240*C+1≤z:=le_trans (le_max_right _ _) hz
 have h5:=eB (by linarith:0≤z) 5
 have mV:(Nat.factorial 5:ℝ)=120:=by norm_num [Nat.factorial]
 rw [mV] at h5
 have OG:0≤z ^ 4:=by positivity
 have lL:z ^ 5=z*z ^ 4:=by ring
 nlinarith
lemma bE:
  ∀ z:ℝ,24≤z→z ^ 2≤Real.exp z/4:=by
 intro z hz
 have h3:=eB (by linarith:0≤z) 3
 have mV:(Nat.factorial 3:ℝ)=6:=by norm_num [Nat.factorial]
 rw [mV] at h3
 have Ao:0≤z ^ 2:=by positivity
 have lL:z ^ 3=z*z ^ 2:=by ring
 nlinarith
structure jq (b n:ℕ) where
 g:ak
 X:ℝ
 v:ℝ
 ao:ℕ
 r:ℕ
 d0:ℕ
 q:ℕ
 gs:g.b=b
 jV:ao=Nat.sqrt b
 dc:2≤ao
 gF:ao ^ 2≤b
 g5:0<g.t
 j5:X=(1-1/(b:ℝ))*(n:ℝ)/((b:ℝ)*(g.M:ℝ))
 kt:v=Real.log (Real.log X)
 ky:r=g.aa/ao
 kZ:d0=r/ao ^ 2
 k2:q=⌊(g.M:ℝ)*X/((b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r)⌋₊
 cd:0<X
 et:0<v
 eD:(g.M:ℝ)/2≤(g.aa:ℝ)
 fR:(1-4/(b:ℝ))*(g.M:ℝ)≤(g.aa:ℝ)
 dI:g.aa≤g.M
 fl:16*b*ao ^ 3≤g.aa
 gG:r*ao≤g.aa
 hZ:d0*ao ^ 2≤r
 hY:(g.aa:ℝ)/(4*(ao:ℝ) ^ 3)≤(d0:ℝ)
 jd:0<q
 jg:(g.M:ℝ)*X/2≤(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r*(q:ℝ)
 jv:(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r*(q:ℝ)≤(g.M:ℝ)*X
lemma i7:
  ∀ᶠ b:ℕ in atTop,
   1000≤b∧
   ∀ (k0 p0 η X0:ℝ),0<k0→0<p0→p0<1→0<η→
    let ao:=Nat.sqrt b
    let ξ:=min (p0*k0/(64*(ao:ℝ) ^ 3)) (1/(8*(b:ℝ) ^ 2*(ao:ℝ)))
    0<ξ∧
    ∀ᶠ n:ℕ in atTop,∃ sc:jq b n,
     X0≤ sc.X∧
     16≤ sc.X∧
     2*(b:ℝ)*Real.exp (-(k0*sc.X*p0)/8)≤1/2∧
     4*ξ*(sc.g.M:ℝ)/(p0*k0)≤(sc.g.aa:ℝ)/(8*(ao:ℝ) ^ 3)∧
     (∀ V:ℕ,(V:ℝ)≤(1+66/(b:ℝ) ^ 2)*(b:ℝ)*(sc.g.M:ℝ)*sc.X→
       (2:ℝ) ^ (V+sc.g.t*sc.g.aa)*
         (2*Real.exp (-η*sc.X/sc.v ^ 36)) ^
           ⌈(sc.g.t:ℝ)*(sc.g.aa:ℝ)/(16*(ao:ℝ) ^ 3)⌉₊<1):=by
 filter_upwards [ak.gT,eventually_ge_atTop (1000:ℕ)] with b xT hb
 refine ⟨hb,?_⟩
 intro k0 p0 η X0 ug lq ly hη
 dsimp only
 set ao:ℕ:=Nat.sqrt b with mH
 have dc:2≤ao:=by
  rw [mH]
  exact (Nat.le_sqrt).mpr (by omega)
 have gF:ao ^ 2≤b:=by
  rw [mH,sq]; exact Nat.sqrt_le b
 have k6:(0:ℝ)<(b:ℝ):=by exact_mod_cast (by omega:0<b)
 have lh:(0:ℝ)<(ao:ℝ):=by exact_mod_cast (by omega:0<ao)
 set ξ:ℝ:=min (p0*k0/(64*(ao:ℝ) ^ 3)) (1/(8*(b:ℝ) ^ 2*(ao:ℝ))) with Fx
 have nJ:0<ξ:=by
  apply lt_min<;>positivity
 refine ⟨nJ,?_⟩
 rw [Filter.eventually_atTop] at xT
 obtain ⟨vD,AI⟩:=xT
 let s6:ℝ:=(2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)/η+4/η+16
 obtain ⟨Z0,yr,xJ,t8,zO,tZ,BW⟩:
   ∃ Z0:ℝ,
    vD≤Z0∧100≤Z0∧
    max 1 (240*(4*(b:ℝ) ^ 14)+1)≤Z0∧
    37+s6≤Z0∧
    Real.log (max 16 (max X0 (32*(b:ℝ)/(k0*p0)+16)))≤Z0∧
    4*(b:ℝ)+100≤Z0:=by
  refine ⟨vD ⊔ 100 ⊔ max 1 (240*(4*(b:ℝ) ^ 14)+1) ⊔ (37+s6) ⊔
   Real.log (max 16 (max X0 (32*(b:ℝ)/(k0*p0)+16))) ⊔ (4*(b:ℝ)+100),
   ?_,?_,?_,?_,?_,?_⟩<;>simp
 let N0:ℕ:=⌈Real.exp (Real.exp (Real.exp Z0))⌉₊+1
 rw [Filter.eventually_atTop]
 refine ⟨N0,fun n hn=>?_⟩
 have KD:Real.exp (Real.exp (Real.exp Z0))≤(n:ℝ):=by
  have:(⌈Real.exp (Real.exp (Real.exp Z0))⌉₊:ℝ)≤(n:ℝ):=by exact_mod_cast (by omega:_≤n)
  exact (Nat.le_ceil _).trans this
 set z:ℝ:=Real.log (Real.log (Real.log (n:ℝ))) with zd
 have pQ:Real.exp (Real.exp Z0)≤Real.log (n:ℝ):=by
  rw [← Real.log_exp (Real.exp (Real.exp Z0))]
  exact Real.log_le_log (Real.exp_pos _) KD
 have tj:0<Real.log (n:ℝ):=lt_of_lt_of_le (Real.exp_pos _) pQ
 have sg:Real.exp Z0≤Real.log (Real.log (n:ℝ)):=by
  rw [← Real.log_exp (Real.exp Z0)]
  exact Real.log_le_log (Real.exp_pos _) pQ
 have u9:0<Real.log (Real.log (n:ℝ)):=lt_of_lt_of_le (Real.exp_pos _) sg
 have oN:Z0≤z:=by
  rw [zd,← Real.log_exp Z0]
  exact Real.log_le_log (Real.exp_pos _) sg
 have nk:100≤z:=xJ.trans oN
 have zh:vD≤z:=yr.trans oN
 have vo:Real.log (Real.log (n:ℝ))=Real.exp z:=(Real.exp_log u9).symm
 have w5:Real.log (n:ℝ)=Real.exp (Real.exp z):=by
  rw [← vo,Real.exp_log tj]
 obtain ⟨g,zz,wI,Dm,DU,yj,k9⟩:=AI z zh
 set X:ℝ:=(1-1/(b:ℝ))*(n:ℝ)/((b:ℝ)*(g.M:ℝ)) with pO
 set v:ℝ:=Real.log (Real.log X) with vQ
 have ln:(0:ℝ)<(g.M:ℝ):=Nat.cast_pos.mpr g.jB
 have lG:(1000:ℝ)≤(b:ℝ):=by exact_mod_cast hb
 have HY:(1/2:ℝ)≤1-1/(b:ℝ):=by
  rw [le_sub_iff_add_le]
  have:1/(b:ℝ)≤1/2:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  linarith
 have qb:(g.f:ℝ)≤2*(b:ℝ) ^ 4*z ^ 2:=by
  rw [Dm]
  have Dh:(1:ℝ)≤(b:ℝ) ^ 4:=one_le_pow₀ (by linarith only [lG])
  have Eu:(1:ℝ)≤z ^ 2:=one_le_pow₀ (by linarith only [nk])
  have h1:1≤(b:ℝ) ^ 4*z ^ 2:=one_le_mul_of_one_le_of_one_le Dh Eu
  linarith only [h1,(Nat.ceil_lt_add_one (by linarith only [h1]:0≤(b:ℝ) ^ 4*z ^ 2)).le]
 have Dt:(g.L:ℝ)=(b:ℝ) ^ 2:=by rw [wI]; push_cast; ring
 have tV:(g.Q:ℝ)≤2*(b:ℝ) ^ 6*z ^ 2:=by
  have hQ:(g.Q:ℝ)=(g.L:ℝ)*(g.f:ℝ):=by simp [ak.Q]
  rw [hQ,Dt]
  exact (mul_le_mul_of_nonneg_left qb (by positivity)).trans_eq (by ring)
 have uf:(g.d:ℝ)≤2*(b:ℝ) ^ 8*z ^ 2:=by
  have hd:(g.d:ℝ)=(g.L:ℝ) ^ 2*(g.f:ℝ):=by rw [DU]; push_cast; ring
  rw [hd,Dt]
  exact (mul_le_mul_of_nonneg_left qb (by positivity)).trans_eq (by ring)
 have m6:Real.log (g.M:ℝ)≤Real.exp z/2:=by
  have G8:(g.M:ℝ)=(g.Q:ℝ) ^ g.d:=by simp [ak.M]
  rw [G8,Real.log_pow]
  have wm:Real.log (g.Q:ℝ)≤(g.Q:ℝ):=
   (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr g.jS)).trans (by linarith)
  have yJ:(g.d:ℝ)*Real.log (g.Q:ℝ)≤4*(b:ℝ) ^ 14*z ^ 4:=by
   have Fc:0≤(g.d:ℝ):=Nat.cast_nonneg _
   have wh:0<(g.Q:ℝ):=Nat.cast_pos.mpr g.jS
   have h1:(g.d:ℝ)*Real.log (g.Q:ℝ)≤(g.d:ℝ)*(2*(b:ℝ) ^ 6*z ^ 2):=
    mul_le_mul_of_nonneg_left (wm.trans tV) Fc
   have h2:(g.d:ℝ)*(2*(b:ℝ) ^ 6*z ^ 2)≤
     (2*(b:ℝ) ^ 8*z ^ 2)*(2*(b:ℝ) ^ 6*z ^ 2):=
    mul_le_mul_of_nonneg_right uf (by positivity)
   linarith
  refine yJ.trans (eS (4*(b:ℝ) ^ 14) (by positivity) z ?_)
  exact t8.trans oN
 have ru:(0:ℝ)<(n:ℝ):=lt_of_lt_of_le (Real.exp_pos _) KD
 have cd:0<X:=by
  rw [pO]; positivity
 have lB:100≤Real.exp z:=by linarith only [nk,Real.add_one_le_exp z]
 have np:4*(b:ℝ)+100≤Real.exp z:=by
  have GH:4*(b:ℝ)+100≤z:=BW.trans oN
  linarith only [GH,Real.add_one_le_exp z]
 have mJ:Real.exp (Real.exp z)/2≤Real.log X:=by
  have DN:Real.log X=Real.log (1-1/(b:ℝ))+Real.log (n:ℝ)-
    Real.log (b:ℝ)-Real.log (g.M:ℝ):=by
   rw [pO,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by linarith) ru.ne',Real.log_mul k6.ne' ln.ne']
   ring
  rw [DN,w5]
  have sP:-(1:ℝ)≤Real.log (1-1/(b:ℝ)):=by
   have:Real.exp (-1)≤(1/2:ℝ):=by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.exp_one_gt_d9]
   rw [← Real.log_exp (-1)]
   exact Real.log_le_log (Real.exp_pos _) (this.trans HY)
  have uX:Real.log (b:ℝ)≤(b:ℝ):=
   (Real.log_le_sub_one_of_pos k6).trans (by linarith)
  have t6:=bE (Real.exp z) (by linarith only [lB])
  have Bq:Real.exp z≤(Real.exp z) ^ 2/4:=by nlinarith only [lB]
  linarith only [sP,uX,m6,t6,Bq,np,lB]
 have mW:Real.exp z≤Real.log X:=by
  have t6:=bE (Real.exp z) (by linarith only [lB])
  nlinarith only [mJ,t6,lB]
 have ra:Real.log (max 16 (max X0 (32*(b:ℝ)/(k0*p0)+16)))≤Real.log X:=by
  have Ae:Real.log (max 16 (max X0 (32*(b:ℝ)/(k0*p0)+16)))≤z:=tZ.trans oN
  linarith only [Ae,mW,Real.add_one_le_exp z]
 have rM:max 16 (max X0 (32*(b:ℝ)/(k0*p0)+16))≤X:=by
  have lD:0< max 16 (max X0 (32*(b:ℝ)/(k0*p0)+16)):=by positivity
  rw [← Real.exp_log lD,← Real.exp_log cd]
  exact Real.exp_le_exp.mpr ra
 have DI:16≤X:=(le_max_left _ _).trans rM
 have E4:X0≤X:=(le_max_left _ _).trans ((le_max_right _ _).trans rM)
 have pZ:32*(b:ℝ)/(k0*p0)+16≤X:=
  (le_max_right _ _).trans ((le_max_right _ _).trans rM)
 have xd:X≤(n:ℝ):=by
  rw [pO]
  have wQ:(0:ℝ)≤1/(b:ℝ):=by positivity
  have h1:(1-1/(b:ℝ))*(n:ℝ)≤(n:ℝ):=by nlinarith only [wQ,ru]
  have Ck:(1:ℝ)≤(g.M:ℝ):=by exact_mod_cast g.jB
  have h2:(1:ℝ)≤(b:ℝ)*(g.M:ℝ):=by nlinarith only [lG,Ck]
  exact (div_le_iff₀ (mul_pos k6 ln)).mpr (by nlinarith only [h1,h2,ru])
 have oG:1<Real.log X:=by linarith only [mW,lB]
 have mh:0<Real.log X:=by linarith only [oG]
 have et:0<v:=Real.log_pos oG
 have D1:v≤Real.exp z:=by
  rw [vQ,← vo]
  exact Real.log_le_log mh (Real.log_le_log cd xd)
 let qX:Fin g.t:=⟨0,k9⟩
 have fR:(1-4/(b:ℝ))*(g.M:ℝ)≤(g.aa:ℝ):=by
  have h:=g.eo qX
  rw [g.cB qX,zz] at h
  exact h
 have eD:(g.M:ℝ)/2≤(g.aa:ℝ):=by
  have MW:4/(b:ℝ)≤1/2:=
   (div_le_div_iff₀ k6 (by norm_num)).mpr (by linarith only [lG])
  have mV:(1/2:ℝ)*(g.M:ℝ)≤(1-4/(b:ℝ))*(g.M:ℝ):=
   mul_le_mul_of_nonneg_right (by linarith only [MW]) ln.le
  linarith only [mV,fR]
 have dI:g.aa≤g.M:=by
  rw [← g.cB qX]
  exact (Finset.card_le_univ _).trans_eq g.ds
 have fl:16*b*ao ^ 3≤g.aa:=by
  have lH:ao≤b:=by rw [mH]; exact Nat.sqrt_le_self b
  have xO:⌈(b:ℝ) ^ 4*z ^ 2⌉₊≤g.M:=by
   rw [← Dm]
   have Lx:g.f≤g.Q:=Nat.le_mul_of_pos_left g.f g.jl
   have Og:1≤g.d:=by rw [DU]; exact Nat.mul_pos (pow_pos g.jl 2) g.hf
   exact Lx.trans (Nat.le_self_pow (by omega) g.Q)
  have sw:32*(b:ℝ) ^ 4≤(g.M:ℝ):=by
   have Ao:(32:ℝ)≤z ^ 2:=by nlinarith only [nk]
   have h':(32:ℝ)*(b:ℝ) ^ 4≤(b:ℝ) ^ 4*z ^ 2:=
    (mul_le_mul_of_nonneg_left Ao (by positivity)).trans_eq' (by ring)
   have Bl:(b:ℝ) ^ 4*z ^ 2≤(⌈(b:ℝ) ^ 4*z ^ 2⌉₊:ℝ):=Nat.le_ceil _
   have Ge:(⌈(b:ℝ) ^ 4*z ^ 2⌉₊:ℝ)≤(g.M:ℝ):=by exact_mod_cast xO
   linarith only [h',Bl,Ge]
  have uq:(ao:ℝ) ^ 3≤(b:ℝ) ^ 3:=
   pow_le_pow_left₀ lh.le (by exact_mod_cast lH) 3
  have F2:(16*(b:ℝ)*(ao:ℝ) ^ 3)≤16*(b:ℝ) ^ 4:=
   (mul_le_mul_of_nonneg_left uq (by positivity)).trans_eq (by ring)
  have It:((16*b*ao ^ 3:ℕ):ℝ)≤(g.aa:ℝ):=by
   push_cast; linarith only [F2,sw,eD]
  exact_mod_cast It
 set r:ℕ:=g.aa/ao
 set d0:ℕ:=r/ao ^ 2
 have gG:r*ao≤g.aa:=Nat.div_mul_le_self _ _
 have hZ:d0*ao ^ 2≤r:=Nat.div_mul_le_self _ _
 have wR:d0=g.aa/ao ^ 3:=by
  rw [show d0=(g.aa/ao)/ao ^ 2 from rfl,Nat.div_div_eq_div_mul,← pow_succ']
 have hY:(g.aa:ℝ)/(4*(ao:ℝ) ^ 3)≤(d0:ℝ):=by
  rw [wR]
  have tG:0<ao ^ 3:=by positivity
  have hdiv:=Nat.div_add_mod g.aa (ao ^ 3)
  have xm:=Nat.mod_lt g.aa tG
  have h1:g.aa≤ao ^ 3*(g.aa/ao ^ 3)+ao ^ 3:=by omega
  have Ni:(g.aa:ℝ)≤(ao:ℝ) ^ 3*((g.aa/ao ^ 3:ℕ):ℝ)+(ao:ℝ) ^ 3:=by
   exact_mod_cast h1
  have MC:4*ao ^ 3≤g.aa:=le_trans (Nat.mul_le_mul_right _ (by omega:4≤16*b)) fl
  have IS:4*(ao:ℝ) ^ 3≤(g.aa:ℝ):=by exact_mod_cast MC
  rw [div_le_iff₀ (by positivity)]
  linarith only [Ni,IS]
 have wu:Real.exp (z ^ 2)≤(g.t:ℝ):=by rw [yj]; exact Nat.le_ceil _
 have oK:(g.t:ℝ)≤2*Real.exp (z ^ 2):=by
  rw [yj]
  have Fy:(1:ℝ)≤Real.exp (z ^ 2):=Real.one_le_exp (by positivity)
  linarith only [Fy,(Nat.ceil_lt_add_one (Real.exp_pos (z ^ 2)).le).le]
 have xr:r≤g.M:=(Nat.div_le_self _ _).trans dI
 have lH:(ao:ℝ)≤(b:ℝ):=by
  exact_mod_cast (show ao≤b by rw [mH]; exact Nat.sqrt_le_self b)
 have pP:(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r≤(g.M:ℝ)*X/2:=by
  have Ck:(1:ℝ)≤(g.M:ℝ):=by exact_mod_cast g.jB
  suffices hs:2*(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r≤X by
   nlinarith only [hs,Ck,cd]
  have t9:0<2*(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r:=by
   have:(0:ℝ)<(g.t:ℝ):=Nat.cast_pos.mpr k9
   positivity
  rw [← Real.exp_log t9,← Real.exp_log cd]
  apply Real.exp_le_exp.mpr
  have uH:Real.log (2*(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r)≤
    Real.log (4*(b:ℝ) ^ 3)+z ^ 2+(g.M:ℝ)*(b:ℝ):=by
   have oZ:(0:ℝ)<(g.t:ℝ):=Nat.cast_pos.mpr k9
   rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) oZ.ne',Real.log_pow]
   have h1:Real.log (2*(b:ℝ) ^ 2*(ao:ℝ))+Real.log (g.t:ℝ)≤
     Real.log (4*(b:ℝ) ^ 3)+z ^ 2:=by
    have Dh:2*(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)≤
      (4*(b:ℝ) ^ 3)*Real.exp (z ^ 2):=by
     have zU:(b:ℝ) ^ 2*(ao:ℝ)≤(b:ℝ) ^ 3:=
      (mul_le_mul_of_nonneg_left lH (by positivity)).trans_eq (by ring)
     have hp:2*((b:ℝ) ^ 2*(ao:ℝ))*(g.t:ℝ)≤
       (2*(b:ℝ) ^ 3)*(2*Real.exp (z ^ 2)):=
      mul_le_mul (by linarith only [zU]) oK oZ.le (by positivity)
     linarith only [hp]
    rw [← Real.log_mul (by positivity) oZ.ne',
     ← Real.log_exp (z ^ 2),← Real.log_mul (by positivity) (Real.exp_pos _).ne']
    exact Real.log_le_log (by positivity) Dh
   have h2:(r:ℝ)*Real.log (ao:ℝ)≤(g.M:ℝ)*(b:ℝ):=by
    have KS:(r:ℝ)≤(g.M:ℝ):=Nat.cast_le.mpr xr
    have B3:Real.log (ao:ℝ)≤(b:ℝ):=
     (Real.log_le_sub_one_of_pos lh).trans (by linarith only [lH])
    have v3:0≤Real.log (ao:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤ao))
    exact mul_le_mul KS B3 v3 ln.le
   linarith only [h1,h2]
  have AZ:(g.M:ℝ)≤Real.exp (Real.exp z/2):=by
   rw [← Real.exp_log ln]
   exact Real.exp_le_exp.mpr m6
  set u:ℝ:=Real.exp z/2
  have ub:2*(b:ℝ)+50≤u:=by simp only [u]; linarith only [np]
  have AF:4*(b:ℝ)≤Real.exp u:=by
   have h2:=eB (by linarith only [ub,lG]:0≤u) 2
   have mV:(Nat.factorial 2:ℝ)=2:=by norm_num [Nat.factorial]
   rw [mV] at h2
   nlinarith only [ub,lG,h2]
  have Aa:(g.M:ℝ)*(b:ℝ)≤Real.exp (Real.exp z)/4:=by
   have yW:Real.exp (Real.exp z)=Real.exp u*Real.exp u:=by
    rw [← Real.exp_add]; congr 1; simp only [u]; ring
   have N5:(g.M:ℝ)*(4*(b:ℝ))≤Real.exp u*Real.exp u:=
    mul_le_mul AZ AF (by positivity) (Real.exp_pos _).le
   linarith only [yW,N5]
  have tB:Real.log (4*(b:ℝ) ^ 3)+z ^ 2≤Real.exp (Real.exp z)/4:=by
   have Ie:Real.log (4*(b:ℝ) ^ 3)≤4*(b:ℝ):=by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    push_cast
    have Nj:Real.log 4≤4:=(Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have Nd:Real.log (b:ℝ)≤(b:ℝ):=(Real.log_le_sub_one_of_pos k6).trans (by linarith only [lG])
    linarith only [Nj,Nd,lG]
   have Ao:z ^ 2≤Real.exp z/4:=bE z (by linarith only [nk])
   have HS:Real.exp z≤Real.exp (Real.exp z)/8:=by
    have yW:=bE (Real.exp z) (by linarith only [lB])
    nlinarith only [yW,lB]
   linarith only [Ie,Ao,HS,np]
  linarith only [uH,Aa,tB,mJ]
 set q:ℕ:=⌊(g.M:ℝ)*X/((b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r)⌋₊
 set w6:ℝ:=(b:ℝ) ^ 2*(ao:ℝ)*(g.t:ℝ)*(ao:ℝ) ^ r
 have pL:0<w6:=by
  have:(0:ℝ)<(g.t:ℝ):=Nat.cast_pos.mpr k9
  positivity
 have sM:(2:ℝ)≤(g.M:ℝ)*X/w6:=by
  rw [le_div_iff₀ pL]; linarith only [pP]
 have jd:0<q:=Nat.floor_pos.mpr (by linarith only [sM])
 have jg:(g.M:ℝ)*X/2≤w6*(q:ℝ):=by
  have Ha:(g.M:ℝ)*X/w6-1<(q:ℝ):=Nat.sub_one_lt_floor _
  have xP:(g.M:ℝ)*X/w6/2≤(q:ℝ):=by linarith only [Ha,sM]
  have:=mul_le_mul_of_nonneg_left xP pL.le
  rw [show w6*((g.M:ℝ)*X/w6/2)=(g.M:ℝ)*X/2 by field_simp] at this
  exact this
 have jv:w6*(q:ℝ)≤(g.M:ℝ)*X:=by
  have Ha:(q:ℝ)≤(g.M:ℝ)*X/w6:=Nat.floor_le (by positivity)
  exact (le_div_iff₀' pL).mp Ha
 refine ⟨⟨g,X,v,ao,r,d0,q,zz,mH,dc,gF,k9,pO,vQ,
  rfl,rfl,rfl,cd,et,eD,fR,dI,fl,gG,
  hZ,hY,jd,jg,jv⟩,E4,DI,?_,?_,?_⟩
 ·
  have Mi:0<k0*p0:=mul_pos ug lq
  have wO:4*(b:ℝ)≤k0*X*p0/8:=by
   have h1:=(div_le_iff₀ Mi).mp (by linarith only [pZ]:32*(b:ℝ)/(k0*p0)≤X)
   have h2:X*(k0*p0)=k0*X*p0:=by ring
   linarith only [h1,h2]
  have h1:Real.exp (-(k0*X*p0)/8)≤1/(4*(b:ℝ)):=by
   rw [neg_div,Real.exp_neg,one_div]
   exact inv_anti₀ (by positivity) (by linarith only [wO,Real.add_one_le_exp (k0*X*p0/8)])
  calc 2*(b:ℝ)*Real.exp (-(k0*X*p0)/8)
    ≤2*(b:ℝ)*(1/(4*(b:ℝ))):=mul_le_mul_of_nonneg_left h1 (by positivity)
   _=1/2:=by field_simp; norm_num
 ·
  have HN:ξ≤p0*k0/(64*(ao:ℝ) ^ 3):=min_le_left _ _
  have Ny:0<p0*k0:=mul_pos lq ug
  have h1:4*ξ/(p0*k0)≤1/(16*(ao:ℝ) ^ 3):=by
   rw [div_le_iff₀ Ny]
   have heq:p0*k0/(64*(ao:ℝ) ^ 3)=(1/(16*(ao:ℝ) ^ 3))*(p0*k0)/4:=by ring
   linarith only [HN,heq]
  calc 4*ξ*(g.M:ℝ)/(p0*k0)
    =(4*ξ/(p0*k0))*(g.M:ℝ):=by ring
   _≤(1/(16*(ao:ℝ) ^ 3))*(g.M:ℝ):=mul_le_mul_of_nonneg_right h1 ln.le
   _ ≤ (g.aa : ℝ) / (8 * (ao : ℝ) ^ 3) := by
        have lD:(0:ℝ)<8*(ao:ℝ) ^ 3:=by positivity
        rw [show (1/(16*(ao:ℝ) ^ 3))*(g.M:ℝ)=((g.M:ℝ)/2)/(8*(ao:ℝ) ^ 3) by ring]
        exact div_le_div_of_nonneg_right eD lD.le
 ·
  intro V hV
  have qJ:0<v ^ 36:=pow_pos et 36
  have xL:v ^ 36≤Real.exp (36*z):=by
   calc v ^ 36≤(Real.exp z) ^ 36:=pow_le_pow_left₀ et.le D1 36
    _=Real.exp (36*z):=by rw [← Real.exp_nat_mul]; norm_num
  have Ec:37+s6≤z:=zO.trans oN
  have y8:0≤ s6:=by positivity
  have qB:s6*v ^ 36≤(g.t:ℝ):=by
   have oI:s6≤z ^ 2-36*z:=by nlinarith only [Ec,nk]
   have h1:s6*Real.exp (36*z)≤Real.exp (z ^ 2):=by
    calc s6*Real.exp (36*z)
      ≤Real.exp (z ^ 2-36*z)*Real.exp (36*z):=
          mul_le_mul_of_nonneg_right
           (by linarith only [oI,Real.add_one_le_exp (z ^ 2-36*z)])
           (Real.exp_pos _).le
     _=Real.exp (z ^ 2):=by rw [← Real.exp_add]; ring_nf
   exact (mul_le_mul_of_nonneg_left xL y8).trans (h1.trans wu)
  have sB:(g.t:ℝ)≤X:=by
   have Ao:=bE z (by linarith only [nk])
   have DW:z ^ 2+1≤Real.log X:=by linarith only [Ao,lB,mW]
   calc (g.t : ℝ) ≤ 2 * Real.exp (z ^ 2) := oK
    _≤Real.exp 1*Real.exp (z ^ 2):=
         mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_gt_d9]) (Real.exp_pos _).le
    _=Real.exp (z ^ 2+1):=by rw [← Real.exp_add]; ring_nf
    _≤Real.exp (Real.log X):=Real.exp_le_exp.mpr DW
    _=X:=Real.exp_log cd
  have tx:2*Real.exp (-η*X/v ^ 36)≤Real.exp (-η*X/(2*v ^ 36)):=by
   have h1:(2:ℝ)≤Real.exp (η*X/(2*v ^ 36)):=by
    have h4:4/η≤ s6:=by
     have s8:0≤(2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)/η:=by positivity
     change 4/η≤(2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)/η+4/η+16
     linarith only [s8]
    have E5:4≤η*s6:=(div_le_iff₀' hη).mp h4
    have LS:4*v ^ 36≤η*X:=by
     have ha:=mul_le_mul_of_nonneg_right E5 qJ.le
     have lR:=mul_le_mul_of_nonneg_left (qB.trans sB) hη.le
     linarith only [ha,lR]
    have I1:2≤η*X/(2*v ^ 36):=(le_div_iff₀ (by positivity)).mpr (by linarith only [LS])
    linarith only [I1,Real.add_one_le_exp (η*X/(2*v ^ 36))]
   calc 2*Real.exp (-η*X/v ^ 36)
     ≤Real.exp (η*X/(2*v ^ 36))*Real.exp (-η*X/v ^ 36):=
         mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _=Real.exp (-η*X/(2*v ^ 36)):=by
         rw [← Real.exp_add]; congr 1; field_simp; ring
  set lJ:ℕ:=⌈(g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3)⌉₊
  have zA:(V:ℝ)+(g.t:ℝ)*(g.aa:ℝ)≤(2*(b:ℝ)+1)*(g.M:ℝ)*X:=by
   have LF:66/(b:ℝ) ^ 2≤1:=
    (div_le_one (by positivity)).mpr (by nlinarith only [lG])
   have hV1:(V:ℝ)≤2*(b:ℝ)*(g.M:ℝ)*X:=by
    have s8:0≤(b:ℝ)*(g.M:ℝ)*X:=by positivity
    nlinarith only [hV,LF,s8]
   have G5:(g.aa:ℝ)≤(g.M:ℝ):=Nat.cast_le.mpr dI
   have KO:(g.t:ℝ)*(g.aa:ℝ)≤(g.M:ℝ)*X:=
    (mul_le_mul sB G5 (Nat.cast_nonneg _) cd.le).trans_eq (mul_comm _ _)
   linarith only [hV1,KO]
  have th:Real.log 2<1:=by linarith only [Real.log_two_lt_d9]
  have vq:(2:ℝ) ^ (V+g.t*g.aa)≤
    Real.exp ((2*(b:ℝ)+1)*(g.M:ℝ)*X*Real.log 2):=by
   have wj:(2:ℝ) ^ (V+g.t*g.aa)=
     Real.exp (((V+g.t*g.aa:ℕ):ℝ)*Real.log 2):=by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
   rw [wj]
   apply Real.exp_le_exp.mpr
   push_cast
   exact mul_le_mul_of_nonneg_right zA (Real.log_nonneg (by norm_num:(1:ℝ)≤2))
  have u3:(2*Real.exp (-η*X/v ^ 36)) ^ lJ≤
    Real.exp (-(η*X/(2*v ^ 36))*((g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3))):=by
   calc (2 * Real.exp (-η * X / v ^ 36)) ^ lJ
     ≤(Real.exp (-η*X/(2*v ^ 36))) ^ lJ:=
         pow_le_pow_left₀ (by positivity) tx lJ
    _=Real.exp (-(η*X/(2*v ^ 36))*(lJ:ℝ)):=by
         rw [← Real.exp_nat_mul]; congr 1; ring
    _≤Real.exp (-(η*X/(2*v ^ 36))*
         ((g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3))):=
         gN (by positivity) _
  calc (2 : ℝ) ^ (V + g.t * g.aa) * (2 * Real.exp (-η * X / v ^ 36)) ^ lJ
    ≤Real.exp ((2*(b:ℝ)+1)*(g.M:ℝ)*X*Real.log 2)*
        Real.exp (-(η*X/(2*v ^ 36))*
         ((g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3))):=
        mul_le_mul vq u3 (by positivity) (Real.exp_pos _).le
   _=Real.exp ((2*(b:ℝ)+1)*(g.M:ℝ)*X*Real.log 2-
        (η*X/(2*v ^ 36))*
          ((g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3))):=by
        rw [← Real.exp_add]; ring_nf
   _<Real.exp 0:=by
        apply Real.exp_lt_exp.mpr
        have v7:(2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)≤η*s6:=by
         have s8:0≤4/η:=by positivity
         have hle:(2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)/η≤ s6:=by
          change _≤(2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)/η+4/η+16
          linarith only [s8]
         exact (div_le_iff₀' hη).mp hle
        have Fa:(0:ℝ)≤(g.t:ℝ):=Nat.cast_nonneg _
        have A8:(g.t:ℝ)*(g.M:ℝ)/2≤(g.t:ℝ)*(g.aa:ℝ):=
         (mul_le_mul_of_nonneg_left eD Fa).trans_eq' (by ring)
        have u8:0<2*v ^ 36*(16*(ao:ℝ) ^ 3):=by positivity
        have nw:(2*(b:ℝ)+1)*(g.M:ℝ)*X≤
          (η*X/(2*v ^ 36))*((g.t:ℝ)*(g.aa:ℝ)/(16*(ao:ℝ) ^ 3)):=by
         rw [div_mul_div_comm,le_div_iff₀ u8]
         have h1:(2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)*v ^ 36≤η*(g.t:ℝ):=by
          have Dh:=mul_le_mul_of_nonneg_right v7 qJ.le
          have Eu:=mul_le_mul_of_nonneg_left qB hη.le
          linarith only [Dh,Eu,mul_assoc η s6 (v ^ 36)]
         have h2:=mul_le_mul_of_nonneg_right h1 (mul_pos (div_pos ln (by norm_num:(0:ℝ)<2)) cd).le
         have h3:=mul_le_mul_of_nonneg_left A8 (mul_pos hη cd).le
         have heqL:(2*(b:ℝ)+1)*(g.M:ℝ)*X*(2*v ^ 36*(16*(ao:ℝ) ^ 3))=
           (2*(b:ℝ)+1)*(64*(ao:ℝ) ^ 3)*v ^ 36*((g.M:ℝ)/2*X):=by ring
         have heqR:η*(g.t:ℝ)*((g.M:ℝ)/2*X)=
           η*X*((g.t:ℝ)*(g.M:ℝ)/2):=by ring
         linarith only [h2,h3,heqL,heqR]
        have x0:0<(2*(b:ℝ)+1)*(g.M:ℝ)*X:=by positivity
        nlinarith only [th,nw,x0]
   _=1:=Real.exp_zero
lemma gb
  (HU:∀ᶠ b:ℕ in atTop,
    ∃ k0 p0 η:ℝ,0<k0∧0<p0∧p0<1∧0<η∧
     ∀ᶠ X:ℝ in atTop,∃ (n A:ℕ) (F:a7 b n),
      F.Valid∧F.b3.card=A∧
      (1-1/(b:ℝ) ^ 10)*(b:ℝ)*X≤(A:ℝ)∧
      (A:ℝ)≤(b:ℝ)*X∧
      (∀ j,(F.bb j).card*b=A∧
        k0*X≤((F.bb j).card:ℝ)∧
        k0*X≤((F.a5 j).card:ℝ)∧
        ((F.a5 j).card:ℝ)≤66*X/(b:ℝ) ^ 4)∧
      F.cE (16*(A:ℝ)/(b:ℝ))∧
      cy F.graph p0≤Real.exp (-η*X/(Real.log (Real.log X)) ^ 36)):
  ∀ᶠ b:ℕ in atTop,
   1000≤b∧
   ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ 1 / (8 * (b : ℝ) ^ 2 * (Nat.sqrt b : ℝ)) ∧
    ∀ᶠ n:ℕ in atTop,
     ∃ (sc : jq b n) (lc : ℕ) (gc : Fin sc.g.b → ℕ)
      (H:SimpleGraph (aq sc.g.b lc gc))
      (π:Fin sc.g.t→sc.g.Pt→av sc.g.b lc gc),
      aD H∧
      (1-1/(b:ℝ) ^ 10)*(b:ℝ)*sc.X≤((b*lc:ℕ):ℝ)∧
      ((b*lc:ℕ):ℝ)≤(b:ℝ)*sc.X∧
      (∀ c,(gc c:ℝ)≤66*sc.X/(b:ℝ) ^ 4)∧
      cS H (16*(lc:ℝ))∧
      (Fintype.card (sc.g.al lc gc):ℝ)≤
        (1+66/(b:ℝ) ^ 2)*(b:ℝ)*(sc.g.M:ℝ)*sc.X∧
      (∀ T:Finset (sc.g.al lc gc),(T.card:ℝ)≤ξ*(sc.g.M:ℝ)*sc.X→
        (sc.g.t:ℝ)/2≤
          ((Finset.univ.filter fun p : Fin sc.g.t =>
            (((sc.g.blocks p).filter fun x => ay H p x (π p x) T).card : ℝ) ≤
              (sc.g.aa:ℝ)/(4*(sc.ao:ℝ) ^ 3)).card:ℝ)):=by
 filter_upwards [HU,i7] with b MG ⟨hb,Nl⟩
 obtain ⟨k0,p0,η,ug,lq,ly,hη,J9⟩:=MG
 rw [Filter.eventually_atTop] at J9
 obtain ⟨X0,Nc⟩:=J9
 obtain ⟨nJ,zV⟩:=Nl k0 p0 η X0 ug lq ly hη
 refine ⟨hb,_,nJ,min_le_right _ _,?_⟩
 filter_upwards [zV] with n ⟨sc,Hw,_,BZ,v8,s4⟩
 obtain ⟨m,A,F,Nv,OA,L8,NR,tq,r3,Jg⟩:=Nc sc.X Hw
 have k6:0<b:=by omega
 have wU:(0:ℝ)<(b:ℝ):=Nat.cast_pos.mpr k6
 let lc:ℕ:=(F.bb ⟨0,k6⟩).card
 have Ac:∀ j:Fin b,(F.bb j).card=lc:=by
  intro j
  have h1:=(tq j).1
  have h2:=(tq ⟨0,k6⟩).1
  exact Nat.eq_of_mul_eq_mul_right k6 (h1.trans h2.symm)
 have rQ:b*lc=A:=by
  rw [mul_comm]; exact (tq ⟨0,k6⟩).1
 let Mm:Fin b→ℕ:=fun j=>(F.a5 j).card
 have rf:16*(A:ℝ)/(b:ℝ)=16*(lc:ℝ):=by
  rw [← rQ]; push_cast; field_simp
 rw [rf] at r3
 obtain ⟨H0,HI,zu,xh⟩:=en F Nv Ac (fun _=>rfl) r3
 have rj:
   ∀ {b':ℕ} (heq:b'=b),
    ∃ (gc:Fin b'→ℕ) (H:SimpleGraph (aq b' lc gc)),
     aD H∧
     cS H (16*(lc:ℝ))∧
     (∀ p,af p (bR H)=cy F.graph p)∧
     (∀ c,k0*sc.X≤(gc c:ℝ)∧(gc c:ℝ)≤66*sc.X/(b:ℝ) ^ 4):=by
  rintro _ rfl
  exact ⟨Mm,H0,HI,zu,xh,fun j=>⟨(tq j).2.2.1,(tq j).2.2.2⟩⟩
 obtain ⟨gc,H,BH,vI,y4,rY⟩:=rj sc.gs
 have Bf:k0*sc.X≤(lc:ℝ):=(tq ⟨0,k6⟩).2.1
 have wk:∀ c,k0*sc.X≤(gc c:ℝ):=fun c=>(rY c).1
 have t7:∀ c,(gc c:ℝ)≤66*sc.X/(b:ℝ) ^ 4:=fun c=>(rY c).2
 have nI:(Fintype.card (sc.g.al lc gc):ℝ)≤
   (1+66/(b:ℝ) ^ 2)*(b:ℝ)*(sc.g.M:ℝ)*sc.X:=by
  rw [sc.g.iT,sc.g.hL]
  have HZ:(sc.g.b:ℝ)=(b:ℝ):=by exact_mod_cast sc.gs
  push_cast
  rw [HZ]
  have xB:∑ c:Fin sc.g.b,(gc c:ℝ)≤(b:ℝ)*(66*sc.X/(b:ℝ) ^ 4):=by
   calc ∑ c:Fin sc.g.b,(gc c:ℝ)
     ≤∑ _c:Fin sc.g.b,(66*sc.X/(b:ℝ) ^ 4):=Finset.sum_le_sum fun c _=>t7 c
    _=(sc.g.b:ℝ)*(66*sc.X/(b:ℝ) ^ 4):=by simp
    _=(b:ℝ)*(66*sc.X/(b:ℝ) ^ 4):=by rw [sc.gs]
  have E9:(b:ℝ)*(lc:ℝ)≤(b:ℝ)*sc.X:=by
   have:((b*lc:ℕ):ℝ)=(A:ℝ):=by exact_mod_cast rQ
   push_cast at this; linarith
  have yR:(b:ℝ) ^ 2*∑ c:Fin sc.g.b,(gc c:ℝ)≤
    (66/(b:ℝ) ^ 2)*(b:ℝ)*sc.X:=by
   calc (b : ℝ) ^ 2 * ∑ c : Fin sc.g.b, (gc c : ℝ)
     ≤(b:ℝ) ^ 2*((b:ℝ)*(66*sc.X/(b:ℝ) ^ 4)):=
         mul_le_mul_of_nonneg_left xB (by positivity)
    _=(66/(b:ℝ) ^ 2)*(b:ℝ)*sc.X:=by field_simp
  have J4:(0:ℝ)≤(sc.g.M:ℝ):=Nat.cast_nonneg _
  nlinarith
 have zt:∑ _c:Fin sc.g.b,Real.exp (-((lc:ℝ)*p0)/8)+
   ∑ c:Fin sc.g.b,Real.exp (-((gc c:ℝ)*p0)/8)≤1/2:=by
  have h1:∑ _c:Fin sc.g.b,Real.exp (-((lc:ℝ)*p0)/8)≤
    (b:ℝ)*Real.exp (-(k0*sc.X*p0)/8):=by
   simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,sc.gs]
   apply mul_le_mul_of_nonneg_left _ wU.le
   apply Real.exp_le_exp.mpr; nlinarith
  have h2:∑ c:Fin sc.g.b,Real.exp (-((gc c:ℝ)*p0)/8)≤
    (b:ℝ)*Real.exp (-(k0*sc.X*p0)/8):=by
   calc ∑ c:Fin sc.g.b,Real.exp (-((gc c:ℝ)*p0)/8)
     ≤∑ _c:Fin sc.g.b,Real.exp (-(k0*sc.X*p0)/8):=
         Finset.sum_le_sum fun c _=>Real.exp_le_exp.mpr (by have:=wk c; nlinarith)
    _=(b:ℝ)*Real.exp (-(k0*sc.X*p0)/8):=by simp [sc.gs]
  linarith
 have vA:2*af p0 (bR H)≤
   2*Real.exp (-η*sc.X/sc.v ^ 36):=by
  rw [y4 p0,sc.kt]; linarith
 obtain ⟨π,hπ⟩:=f5 sc.g H ug lq ly.le (by positivity) sc.cd
  Bf wk vA zt sc.ao (by have:=sc.dc; omega)
  (by rw [sc.jV]; exact v8)
  (by rw [sc.jV]; exact s4 (Fintype.card (sc.g.al lc gc)) nI)
 refine ⟨sc,lc,gc,H,π,BH,?_,?_,t7,vI,nI,hπ⟩
 ·rwa [rQ]
 ·rwa [rQ]
end
end aL
end
section
namespace aL
open scoped BigOperators
noncomputable section
abbrev Word (r ao:ℕ):=Fin r→ZMod ao
def hammingDist {r ao:ℕ} (w₁ w₂:Word r ao):ℕ:=
 (Finset.univ.filter fun i:Fin r=>w₁ i≠w₂ i).card
lemma iF {r ao:ℕ} (w₁ w₂:Word r ao):
  hammingDist w₁ w₂=hammingDist w₂ w₁:=by
 unfold hammingDist
 congr 1; ext i; simp [ne_comm]
structure bu (t r ao q:ℕ) where
 place:Fin t
 side:ZMod ao
 word:Word r ao
 copy:Fin q
 deriving DecidableEq
def gX (t r ao q:ℕ):
  bu t r ao q ≃ Fin t×ZMod ao×Word r ao×Fin q where
 toFun n:=(n.place,n.side,n.word,n.copy)
 invFun x:=⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
 left_inv _:=rfl
 right_inv _:=rfl
instance ke (t r ao q:ℕ) [NeZero ao]:Fintype (bu t r ao q):=
 Fintype.ofEquiv _ (gX t r ao q).symm
lemma jK (t r ao q:ℕ) [NeZero ao]:
  Fintype.card (bu t r ao q)=t*ao*ao ^ r*q:=by
 rw [Fintype.card_congr (gX t r ao q)]
 simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card,Word,Fintype.card_pi,
  Finset.prod_const,Finset.card_univ]
 ring
abbrev a8 (g:ak) (lc:ℕ) (gc:Fin g.b→ℕ) (r ao q:ℕ):=
 g.al lc gc ⊕ (bu g.t r ao q×Fin g.b)
structure cj (g:ak) (r ao:ℕ) where
 pt:Fin g.t→Fin r→ZMod ao→ g.Pt
 isBlock:∀ p i α,g.isBlock p (pt p i α)
 inj:∀ p i₁ n9 i₂ oP,pt p i₁ n9=pt p i₂ oP→i₁=i₂∧n9=oP
lemma gq (g:ak) (r ao:ℕ) [NeZero ao]
  (h:r*ao≤g.aa):Nonempty (cj g r ao):=by
 have hex:∀ p:Fin g.t,∃ f:Fin r×ZMod ao ↪ {x:g.Pt // g.isBlock p x},True:=by
  intro p
  have xw:Fintype.card (Fin r×ZMod ao)=r*ao:=by
   simp [Fintype.card_prod,ZMod.card]
  have GA:Fintype.card {x:g.Pt // g.isBlock p x}=g.aa:=by
   rw [← g.cB p,Fintype.card_subtype]; rfl
  have hle:Fintype.card (Fin r×ZMod ao)≤Fintype.card {x:g.Pt // g.isBlock p x}:=by
   omega
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le hle
  exact ⟨f,trivial⟩
 choose f _ using hex
 refine ⟨⟨fun p i α=>(f p (i,α)).1,fun p i α=>(f p (i,α)).2,?_⟩⟩
 intro p i₁ n9 i₂ oP heq
 have k8:f p (i₁,n9)=f p (i₂,oP):=Subtype.ext heq
 have hp:=(f p).injective k8
 exact ⟨congrArg Prod.fst hp,congrArg Prod.snd hp⟩
def fP {t r ao q:ℕ} (d0:ℕ) (mA my:bu t r ao q):Prop:=
 mA≠my∧¬ (mA.place=my.place∧mA.side≠my.side∧hammingDist mA.word my.word≤d0)
lemma iu {t r ao q:ℕ} {d0:ℕ} {mA my:bu t r ao q}
  (h:fP d0 mA my):fP d0 my mA:=by
 refine ⟨h.1.symm,?_⟩
 rintro ⟨hp,hs,hd⟩
 rw [iF] at hd
 exact h.2 ⟨hp.symm,hs.symm,hd⟩
def fX {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ} {r ao:ℕ}
  (grp:cj g r ao) (p:Fin g.t) (w:Word r ao) (v:g.al lc gc):Prop:=
 ∃ (i:Fin r) (α:ZMod ao),α≠w i∧g.inBlock p (grp.pt p i α) v
def dx {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ} {r ao q:ℕ}
  (grp:cj g r ao) (v:g.al lc gc) (nc:bu g.t r ao q×Fin g.b):
  Prop:=
 match v with
 | .leaf _ c _=>c=nc.2∧¬ fX grp nc.1.place nc.1.word v
 | .guard c _ _ _=>c≠nc.2∧¬ fX grp nc.1.place nc.1.word v
def aZ {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ} {r ao q:ℕ}
  (k4:SimpleGraph (g.al lc gc)) (grp:cj g r ao) (d0:ℕ):
  SimpleGraph (a8 g lc gc r ao q) where
 Adj u v:=match u,v with
  | Sum.inl a,Sum.inl b=>k4.Adj a b
  | Sum.inl a,Sum.inr b=>dx grp a b
  | Sum.inr a,Sum.inl b=>dx grp b a
  | Sum.inr (mA,c₁),Sum.inr (my,c₂)=>c₁≠c₂∧fP d0 mA my
 symm:=⟨by
  rintro (a | ⟨mA,c₁⟩) (b | ⟨my,c₂⟩) h
  ·exact h.symm
  ·exact h
  ·exact h
  ·exact ⟨h.1.symm,iu h.2⟩⟩
 loopless:=⟨by
  rintro (a | ⟨n,c⟩) h
  ·exact k4.loopless.irrefl a h
  ·exact h.1 rfl⟩
lemma fq {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ} {r ao q:ℕ}
  (k4:SimpleGraph (g.al lc gc)) (grp:cj g r ao) (d0:ℕ)
  (n5:∀ x₁ c₁ i₁ lf c₂ i₂,¬ k4.Adj (.leaf x₁ c₁ i₁) (.leaf lf c₂ i₂))
  (zc:∀ c lI k₁ i₁ lY k₂ i₂,¬ k4.Adj (.guard c lI k₁ i₁) (.guard c lY k₂ i₂)):
  bg (aZ k4 grp d0 (q:=q)) (g.b+1):=by
 let col:a8 g lc gc r ao q→Fin (g.b+1)
  | Sum.inl (.leaf _ _ _)=>0
  | Sum.inl (.guard c _ _ _)=>c.succ
  | Sum.inr (_,c)=>c.succ
 refine ⟨col,?_⟩
 rintro (a | ⟨mA,c₁⟩) (b | ⟨my,c₂⟩) h
 ·cases a with
  | leaf x₁ c₁ i₁=>
   cases b with
   | leaf lf c₂ i₂=>exact (n5 _ _ _ _ _ _ h).elim
   | guard c₂ lY k₂ i₂=>exact (Fin.succ_ne_zero c₂).symm
  | guard c₁ lI k₁ i₁=>
   cases b with
   | leaf lf c₂ i₂=>exact Fin.succ_ne_zero c₁
   | guard c₂ lY k₂ i₂=>
    intro heq
    have hc:c₁=c₂:=Fin.succ_injective _ heq
    subst hc
    exact zc _ _ _ _ _ _ _ h
 ·cases a with
  | leaf _ _ _=>exact (Fin.succ_ne_zero c₂).symm
  | guard c₁ _ _ _=>
   intro heq
   exact h.1 (Fin.succ_injective _ heq)
 ·cases b with
  | leaf _ _ _=>exact Fin.succ_ne_zero c₁
  | guard c₂ _ _ _=>
   intro heq
   exact h.1 (Fin.succ_injective _ heq).symm
 ·intro heq
  exact h.1 (Fin.succ_injective _ heq)
lemma f2 {m:ℕ} (hm:2≤ m) (c:Fin m):∃ c':Fin m,c'≠c:=by
 by_cases h0:c.val=0
 ·refine ⟨⟨1,by omega⟩,fun h=>?_⟩
  have:=congrArg Fin.val h; dsimp at this; omega
 ·refine ⟨⟨0,by omega⟩,fun h=>?_⟩
  have:=congrArg Fin.val h; dsimp at this; omega
lemma cP {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ}
  {r ao q:ℕ} {k4:SimpleGraph (g.al lc gc)}
  {grp:cj g r ao} {d0:ℕ}
  {S:Finset (a8 g lc gc r ao q)}
  (hS:eM (aZ k4 grp d0) S)
  (n5:∀ x₁ c₁ i₁ lf c₂ i₂,¬ k4.Adj (.leaf x₁ c₁ i₁) (.leaf lf c₂ i₂))
  (U:Finset g.Pt) (k:ℝ)
  (mf:∀ x∈U,
    ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
       ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card:ℝ)≤
      k):
  (U.card:ℝ)*((g.b:ℝ)*(lc:ℝ)-k)≤(S.card:ℝ):=by
 let keep (x:g.Pt):Finset (a8 g lc gc r ao q):=
  (Finset.univ.filter fun ci:Fin g.b×Fin lc=>
    ∀ u∈S,¬ (aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).image
    fun ci=>Sum.inl (.leaf x ci.1 ci.2)
 have k8:U.biUnion keep⊆S:=by
  intro v hv
  obtain ⟨x,_,Dd⟩:=Finset.mem_biUnion.mp hv
  obtain ⟨ci,oW,rfl⟩:=Finset.mem_image.mp Dd
  exact e6 hS (Finset.mem_filter.mp oW).2
 have lg:Set.PairwiseDisjoint (U:Set g.Pt) keep:=by
  intro x₁ _ lf _ la
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro v nt ot
  obtain ⟨Jo,_,rfl⟩:=Finset.mem_image.mp nt
  obtain ⟨Kr,_,heq⟩:=Finset.mem_image.mp ot
  simp only [Sum.inl.injEq,ak.al.leaf.injEq] at heq
  exact la heq.1.symm
 have rF:∀ x∈U,(g.b:ℝ)*(lc:ℝ)-k≤((keep x).card:ℝ):=by
  intro x hx
  have hinj:Function.Injective (fun ci:Fin g.b×Fin lc=>
    (Sum.inl (.leaf x ci.1 ci.2):a8 g lc gc r ao q)):=by
   intro a b hab
   simp only [Sum.inl.injEq,ak.al.leaf.injEq] at hab
   exact Prod.ext hab.2.1 hab.2.2
  rw [show (keep x).card=(Finset.univ.filter fun ci:Fin g.b×Fin lc=>
    ∀ u∈S,¬ (aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card from
   Finset.card_image_of_injective _ hinj]
  have hcomp:=Finset.card_filter_add_card_filter_not
   (s:=(Finset.univ:Finset (Fin g.b×Fin lc)))
   (p:=fun ci:Fin g.b×Fin lc=>
     ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)))
  have hnot:(Finset.univ.filter fun ci:Fin g.b×Fin lc=>
     ¬ ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)))=
    Finset.univ.filter fun ci:Fin g.b×Fin lc=>
     ∀ u∈S,¬ (aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)):=by
   ext ci; simp
  rw [hnot] at hcomp
  have ue:(Finset.univ:Finset (Fin g.b×Fin lc)).card=g.b*lc:=by simp
  rw [ue] at hcomp
  have HO:((Finset.univ.filter fun ci:Fin g.b×Fin lc=>
     ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card:ℝ)+
    ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
      ∀ u∈S,¬ (aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card:ℝ)=
    (g.b:ℝ)*(lc:ℝ):=by exact_mod_cast hcomp
  linarith [mf x hx]
 have _:=n5
 calc (U.card : ℝ) * ((g.b : ℝ) * (lc : ℝ) - k)
   =∑ _x∈U,((g.b:ℝ)*(lc:ℝ)-k):=by
       rw [Finset.sum_const,nsmul_eq_mul]
  _≤∑ x∈U,((keep x).card:ℝ):=Finset.sum_le_sum rF
  _ = ((U.biUnion keep).card : ℝ) := by
        rw [Finset.card_biUnion lg]; push_cast; rfl
  _≤(S.card:ℝ):=by exact_mod_cast Finset.card_le_card k8
lemma jF {g : ak} {lc : ℕ} {gc : Fin g.b → ℕ}
  {r ao q:ℕ} [NeZero ao]
  (k4:SimpleGraph (g.al lc gc)) (grp:cj g r ao) (d0:ℕ)
  (md:2≤ao) (Dj:16+ao≤g.b) (MJ:d0*ao ^ 2≤r) (CX:r*ao≤g.M)
  (n5:∀ x₁ c₁ i₁ lf c₂ i₂,¬ k4.Adj (.leaf x₁ c₁ i₁) (.leaf lf c₂ i₂))
  (l6:∀ I:Finset (g.al lc gc),Indep k4 I→
    (∀ v∈I,∀ x c i,v≠.leaf x c i)→
    ∀ x:g.Pt,
     ((Finset.univ.filter fun ci:Fin g.b×Fin lc=>
        ∃ u∈I,k4.Adj u (.leaf x ci.1 ci.2)).card:ℝ)≤16*(lc:ℝ)):
  aS (aZ k4 grp d0 (q:=q))
   (((r : ℝ) - (r : ℝ) / (ao : ℝ)) * ((ao : ℝ) - 1) *
     (1-(16+(ao:ℝ))/(g.b:ℝ))*((g.b:ℝ)*(lc:ℝ))):=by
 intro S hS
 have k6:(0:ℝ)<(g.b:ℝ):=by exact_mod_cast (by omega:0<g.b)
 have lh:(0:ℝ)<(ao:ℝ):=by exact_mod_cast (by omega:0<ao)
 have dc:(2:ℝ)≤(ao:ℝ):=by exact_mod_cast md
 have sa:(g.b:ℝ)*(lc:ℝ)-(16+(ao:ℝ))*(lc:ℝ)=
   (1-(16+(ao:ℝ))/(g.b:ℝ))*((g.b:ℝ)*(lc:ℝ)):=by
  field_simp
 have ss:0≤(g.b:ℝ)*(lc:ℝ)-(16+(ao:ℝ))*(lc:ℝ):=by
  have h1:(16+(ao:ℝ))≤(g.b:ℝ):=by exact_mod_cast Dj
  nlinarith [Nat.cast_nonneg (α:=ℝ) lc]
 let nG:Finset (g.al lc gc):=
  Finset.univ.filter fun v=>Sum.inl v∈S∧∀ x c i,v≠.leaf x c i
 have xQ:Indep k4 nG:=by
  intro u hu v hv lC
  exact hS.1 (Sum.inl u) (Finset.mem_filter.mp hu).2.1
   (Sum.inl v) (Finset.mem_filter.mp hv).2.1 lC
 have wZ:∀ v∈nG,∀ x c i,v≠.leaf x c i:=
  fun v hv=>(Finset.mem_filter.mp hv).2.2
 let lE:Finset (bu g.t r ao q×Fin g.b):=
  Finset.univ.filter fun z=>Sum.inr z∈S
 have n6:∀ (x:g.Pt) (C:Finset (Fin g.b)),C.card≤ao→
   (∀ (z:bu g.t r ao q×Fin g.b) (i:Fin lc),z∈lE→
     dx (gc:=gc) grp (.leaf x z.2 i) z→z.2∈C)→
   ((Finset.univ.filter fun ci : Fin g.b × Fin lc =>
      ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card:ℝ)≤
     (16+(ao:ℝ))*(lc:ℝ):=by
  intro x C hC IY
  let Dg:Finset (Fin g.b×Fin lc):=
   Finset.univ.filter fun ci=>∃ u∈nG,k4.Adj u (.leaf x ci.1 ci.2)
  let Dw:Finset (Fin g.b×Fin lc):=C ×ˢ (Finset.univ:Finset (Fin lc))
  have k8:(Finset.univ.filter fun ci:Fin g.b×Fin lc=>
    ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2)))⊆Dg∪Dw:=by
   intro ci oW
   obtain ⟨u,nL,k3⟩:=(Finset.mem_filter.mp oW).2
   rw [Finset.mem_union]
   rcases u with v | z
   ·left
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,?_,k3⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,nL,?_⟩
    rintro x' c' i' rfl
    exact n5 _ _ _ _ _ _ k3
   ·right
    have te:z∈lE:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,nL⟩
    rcases z with ⟨nm,cz⟩
    have G9:ci.1=cz:=k3.1
    subst G9
    exact Finset.mem_product.mpr ⟨IY (nm,ci.1) ci.2 te k3,Finset.mem_univ _⟩
  have Df:(Finset.univ.filter fun ci:Fin g.b×Fin lc=>
    ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card≤
    Dg.card+C.card*lc:=by
   calc _≤(Dg∪Dw).card:=Finset.card_le_card k8
    _≤Dg.card+Dw.card:=Finset.card_union_le _ _
    _=Dg.card+C.card*lc:=by simp [Dw,Finset.card_product]
  have Gg:((Finset.univ.filter fun ci:Fin g.b×Fin lc=>
    ∃ u∈S,(aZ k4 grp d0).Adj u (Sum.inl (.leaf x ci.1 ci.2))).card:ℝ)≤
    (Dg.card:ℝ)+(C.card:ℝ)*(lc:ℝ):=by exact_mod_cast Df
  have OF:(Dg.card:ℝ)≤16*(lc:ℝ):=l6 nG xQ wZ x
  have Os:(C.card:ℝ)≤(ao:ℝ):=by exact_mod_cast hC
  nlinarith [Nat.cast_nonneg (α:=ℝ) lc]
 have mF:(∀ x:g.Pt,∃ C:Finset (Fin g.b),C.card≤ao∧
   ∀ (z:bu g.t r ao q×Fin g.b) (i:Fin lc),z∈lE→
    dx (gc:=gc) grp (.leaf x z.2 i) z→z.2∈C)→
   ((r : ℝ) - (r : ℝ) / (ao : ℝ)) * ((ao : ℝ) - 1) *
     (1-(16+(ao:ℝ))/(g.b:ℝ))*((g.b:ℝ)*(lc:ℝ))≤(S.card:ℝ):=by
  intro mI
  have h1:=cP hS n5 Finset.univ ((16+(ao:ℝ))*(lc:ℝ))
   (fun x _=>by obtain ⟨C,hC,hw⟩:=mI x; exact n6 x C hC hw)
  rw [Finset.card_univ,g.ds] at h1
  have IA:((r:ℝ)-(r:ℝ)/(ao:ℝ))*((ao:ℝ)-1)≤(g.M:ℝ):=by
   have Iz:(r:ℝ)*(ao:ℝ)≤(g.M:ℝ):=by exact_mod_cast CX
   have FT:0≤(r:ℝ)/(ao:ℝ):=div_nonneg (Nat.cast_nonneg _) lh.le
   have KC:0≤(r:ℝ):=Nat.cast_nonneg _
   nlinarith
  rw [mul_assoc,← sa]
  exact (mul_le_mul_of_nonneg_right IA ss).trans h1
 by_cases hmulti_glob:∃ l0 l5:bu g.t r ao q×Fin g.b,
   l0∈lE∧l5∈lE∧l0.2≠l5.2
 ·
  obtain ⟨p₀,nq⟩:=c3
   (fun z:bu g.t r ao q×Fin g.b=>z.1.place)
   (fun z=>z.2)
   (fun z=>z∈lE)
   (fun l0 l5 h₁ h₂ hc=>by
     have qM:=hS.1 (Sum.inr l0) (Finset.mem_filter.mp h₁).2
      (Sum.inr l5) (Finset.mem_filter.mp h₂).2
     by_cases heq:l0.1=l5.1
     ·exact congrArg bu.place heq
     ·by_contra I2
      exact qM ⟨hc,heq,fun ⟨hp,_,_⟩=>I2 hp⟩)
   hmulti_glob
  let k5:Finset (ZMod ao):=
   Finset.univ.filter fun j=>
    ∃ l0 l5:bu g.t r ao q×Fin g.b,
     l0∈lE∧l0.1.side=j∧l5∈lE∧l5.1.side=j∧l0.2≠l5.2
  let lW:Finset (Fin g.b):=
   (lE.filter fun z=>z.1.side∉k5).image Prod.snd
  have nQ:lW.card≤ao:=by
   have om:∀ j:ZMod ao,j∉k5→
     ∃ c:Fin g.b,∀ z∈lE,z.1.side=j→z.2=c:=by
    intro j hj
    by_cases hex:∃ z∈lE,z.1.side=j
    ·obtain ⟨mS,m5,Eg⟩:=hex
     refine ⟨mS.2,fun z hz hs=>?_⟩
     by_contra hc
     exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,mS,hz,hs,m5,Eg,hc⟩)
    ·refine ⟨⟨0,by omega⟩,fun z hz hs=>(hex ⟨z,hz,hs⟩).elim⟩
   choose fc FW using fun j:{j:ZMod ao // j∉k5}=>om j.1 j.2
   have k8:lW⊆Finset.univ.image fc:=by
    intro c hc
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hc
    rcases Finset.mem_filter.mp hz with ⟨te,wL⟩
    exact Finset.mem_image.mpr ⟨⟨z.1.side,wL⟩,Finset.mem_univ _,(FW ⟨z.1.side,wL⟩ z te rfl).symm⟩
   calc lW.card≤(Finset.univ.image fc).card:=Finset.card_le_card k8
    _≤Fintype.card {j:ZMod ao // j∉k5}:=Finset.card_image_le
    _≤Fintype.card (ZMod ao):=Fintype.card_subtype_le _
    _=ao:=ZMod.card ao
  by_cases za:k5.Nonempty
  ·
   have rr:∀ j:{j:ZMod ao // j∈k5},
     ∃ nm:bu g.t r ao q,∀ z∈lE,z.1.side=j.1→z.1=nm:=by
    intro ⟨j,hj⟩
    obtain ⟨l0,l5,h₁,rX,h₂,sA,hc⟩:=(Finset.mem_filter.mp hj).2
    obtain ⟨nm,wy⟩:=c3
     (fun z:bu g.t r ao q×Fin g.b=>z.1)
     (fun z=>z.2)
     (fun z=>z∈lE∧z.1.side=j)
     (fun a b ⟨ha,NS⟩ ⟨hb,MX⟩ hab=>by
       have qM:=hS.1 (Sum.inr a) (Finset.mem_filter.mp ha).2
        (Sum.inr b) (Finset.mem_filter.mp hb).2
       by_contra la
       exact qM ⟨hab,la,fun ⟨_,y6,_⟩=>y6 (NS.trans MX.symm)⟩)
     ⟨l0,l5,⟨h₁,rX⟩,⟨h₂,sA⟩,hc⟩
    exact ⟨nm,fun z hz hs=>wy z ⟨hz,hs⟩⟩
   choose oA r8 using rr
   obtain ⟨mz,nx⟩:=za
   let w₀:Word r ao:=(oA ⟨mz,nx⟩).word
   have CN:∀ (j:ZMod ao) (hj:j∈k5),
     hammingDist (oA ⟨j,hj⟩).word w₀≤d0:=by
    intro j hj
    by_cases wB:j=mz
    ·subst wB
     simp [w₀,hammingDist]
    ·obtain ⟨l0,l5,h₁,rX,h₂,sA,nU⟩:=(Finset.mem_filter.mp nx).2
     obtain ⟨lI,_,yS,vB,_⟩:=(Finset.mem_filter.mp hj).2
     have e1:l0.1=oA ⟨mz,nx⟩:=r8 ⟨mz,nx⟩ l0 h₁ rX
     have e2:l5.1=oA ⟨mz,nx⟩:=r8 ⟨mz,nx⟩ l5 h₂ sA
     have ey:lI.1=oA ⟨j,hj⟩:=r8 ⟨j,hj⟩ lI yS vB
     have oL:∀ z∈lE,z.1=oA ⟨mz,nx⟩→z.1.side=mz→lI.2≠z.2→
       hammingDist (oA ⟨j,hj⟩).word w₀≤d0:=by
      intro z hz ez Ly MF
      have qM:=hS.1 (Sum.inr lI) (Finset.mem_filter.mp yS).2
       (Sum.inr z) (Finset.mem_filter.mp hz).2
      have la:lI.1≠z.1:=fun h=>wB (by rw [← vB,h,Ly])
      by_contra yj
      exact qM ⟨MF,la,fun ⟨_,_,hd⟩=>yj (by simpa [ey,ez,w₀] using hd)⟩
     by_cases J1:lI.2=l0.2
     ·exact oL l5 h₂ e2 sA (fun h=>nU (J1.symm.trans h))
     ·exact oL l0 h₁ e1 rX J1
   let lk:Finset (Fin r):=
    Finset.univ.filter fun i=>
     ∃ (j:ZMod ao) (hj:j∈k5),(oA ⟨j,hj⟩).word i≠w₀ i
   have mN:lk.card≤(ao-1)*d0:=by
    let diff (j:ZMod ao):Finset (Fin r):=
     if hj:j∈k5 then
      Finset.univ.filter fun i=>(oA ⟨j,hj⟩).word i≠w₀ i
     else ∅
    have k8:lk⊆(k5.erase mz).biUnion diff:=by
     intro i hi
     obtain ⟨j,hj,la⟩:=(Finset.mem_filter.mp hi).2
     have wB:j≠mz:=fun h=>by subst h; exact la rfl
     exact Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_erase.mpr ⟨wB,hj⟩,by
        simp only [diff,hj,↓reduceDIte,Finset.mem_filter,Finset.mem_univ,true_and]; exact la⟩
    calc lk.card≤((k5.erase mz).biUnion diff).card:=Finset.card_le_card k8
     _≤∑ j∈k5.erase mz,(diff j).card:=Finset.card_biUnion_le
     _≤∑ _j∈k5.erase mz,d0:=by
          apply Finset.sum_le_sum
          intro j hj
          have KE:=Finset.mem_of_mem_erase hj
          simp only [diff,KE,↓reduceDIte]
          exact CN j KE
     _=(k5.erase mz).card*d0:=by rw [Finset.sum_const,smul_eq_mul]
     _≤(ao-1)*d0:=by
           apply Nat.mul_le_mul_right
           have h1:(k5.erase mz).card=k5.card-1:=
            Finset.card_erase_of_mem nx
           have h2:k5.card≤ao:=by
            simpa [ZMod.card] using Finset.card_le_univ k5
           omega
   let ng:Finset (Fin r×ZMod ao):=
    (Finset.univ.filter fun i=>i∉lk).sigma
      (fun i=>Finset.univ.filter fun α:ZMod ao=>α≠w₀ i) |>.map
      ⟨fun x=>(x.1,x.2),fun a b h=>by
        cases a; cases b; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
   let U:Finset g.Pt:=ng.image fun ia=>grp.pt p₀ ia.1 ia.2
   have wJ:U.card=(r-lk.card)*(ao-1):=by
    rw [Finset.card_image_of_injective _ (fun a b h=>by
     have:=grp.inj p₀ a.1 a.2 b.1 b.2 h; exact Prod.ext this.1 this.2)]
    simp only [ng,Finset.card_map,Finset.card_sigma]
    have mT:∀ i:Fin r,(Finset.univ.filter fun α:ZMod ao=>α≠w₀ i).card=ao-1:=by
     intro i
     rw [show (Finset.univ.filter fun α:ZMod ao=>α≠w₀ i)=Finset.univ.erase (w₀ i) by
      ext α; simp]
     rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
    rw [Finset.sum_congr rfl fun i _=>mT i,Finset.sum_const,smul_eq_mul]
    congr 1
    rw [show (Finset.univ.filter fun i:Fin r=>i∉lk)=Finset.univ \ lk by
     ext i; simp,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
     Fintype.card_fin]
   have h1:=cP hS n5 U ((16+(ao:ℝ))*(lc:ℝ)) (by
    intro x hx
    obtain ⟨⟨i,α⟩,ze,rfl⟩:=Finset.mem_image.mp hx
    simp only [ng,Finset.mem_map,Finset.mem_sigma,Finset.mem_filter,
     Finset.mem_univ,true_and] at ze
    obtain ⟨⟨i',FK⟩,⟨w4,AW⟩,heq⟩:=ze
    have Ku:i'=i:=congrArg Prod.fst heq
    have Iw:FK=α:=congrArg Prod.snd heq
    subst i'; subst FK
    refine n6 (grp.pt p₀ i α) lW nQ ?_
    intro z idx te k3
    have LN:z.1.place=p₀:=nq z te
    have wx:z.1.side∉k5:=by
     intro IL
     have wL:z.1=oA ⟨z.1.side,IL⟩:=r8 ⟨z.1.side,IL⟩ z te rfl
     have I5:z.1.word i=w₀ i:=by
      rw [wL]
      by_contra la
      exact w4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.1.side,IL,la⟩)
     have pJ:fX (gc:=gc) grp z.1.place z.1.word (.leaf (grp.pt p₀ i α) z.2 idx):=by
      refine ⟨i,α,I5.symm ▸ AW,?_⟩
      rw [LN]
      exact ⟨grp.isBlock p₀ i α,rfl⟩
     exact k3.2 pJ
    exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨te,wx⟩,rfl⟩)
   have s3:lk.card≤r:=by simpa using Finset.card_le_univ lk
   have Cj:((r:ℝ)-(r:ℝ)/(ao:ℝ))*((ao:ℝ)-1)≤(U.card:ℝ):=by
    rw [wJ,Nat.cast_mul,Nat.cast_sub s3,Nat.cast_sub (by omega:1≤ao),
     Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have Nt:(d0:ℝ)*(ao:ℝ) ^ 2≤(r:ℝ):=by exact_mod_cast MJ
    have oE:(lk.card:ℝ)≤(ao:ℝ)*(d0:ℝ):=by
     have hle:lk.card≤ao*d0:=mN.trans (Nat.mul_le_mul_right d0 (by omega))
     exact_mod_cast hle
    have OI:(d0:ℝ)*(ao:ℝ)≤(r:ℝ)/(ao:ℝ):=by
     rw [le_div_iff₀ lh]; linarith
    linarith
   rw [mul_assoc,← sa]
   exact (mul_le_mul_of_nonneg_right Cj ss).trans h1
  ·
   apply mF
   intro x
   refine ⟨lW,nQ,fun z _ te _=>?_⟩
   have wx:z.1.side∉k5:=fun hm=>za ⟨z.1.side,hm⟩
   exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨te,wx⟩,rfl⟩
 ·
  apply mF
  intro x
  by_cases hex:lE.Nonempty
  ·obtain ⟨mS,m5⟩:=hex
   refine ⟨{mS.2},by simp; omega,fun z _ te _=>?_⟩
   simp only [Finset.mem_singleton]
   by_contra hc
   exact hmulti_glob ⟨z,mS,te,m5,hc⟩
  ·refine ⟨∅,by simp,fun z _ te _=>(hex ⟨z,te⟩).elim⟩
end
end aL
end
section
namespace aL
open scoped BigOperators
noncomputable section
def eu {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ} {r ao q:ℕ}
  (H:SimpleGraph (ak.aq g.b lc gc))
  (π:Fin g.t→ g.Pt→ak.av g.b lc gc)
  (P:Finset (a8 g lc gc r ao q)) (p:Fin g.t) (x:g.Pt):Prop:=
 ∀ M:Finset (ak.aq g.b lc gc),eM H M→
  ∃ w∈M,(Sum.inl (g.aw p x (π p x) w):a8 g lc gc r ao q)∈P
lemma er {α ι:Type*} [Fintype ι] [DecidableEq α]
  (P:Finset α) (F:ι→Finset α)
  (lg:∀ a b,a≠b→Disjoint (F a) (F b))
  (l8:P.card<Fintype.card ι):
  ∃ a:ι,Disjoint (F a) P:=by
 by_contra mI
 push Not at mI
 have oL:∀ a:ι,∃ x,x∈F a∧x∈P:=fun a=>Finset.not_disjoint_iff.mp (mI a)
 choose f hf using oL
 have hinj:Function.Injective f:=by
  intro a b hab
  by_contra la
  exact Finset.disjoint_left.mp (lg a b la) (hf a).1 (hab ▸ (hf b).1)
 have hle:(Finset.univ.image f).card≤P.card:=
  Finset.card_le_card fun x hx=>by
   obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hx
   exact (hf a).2
 rw [Finset.card_image_of_injective _ hinj,Finset.card_univ] at hle
 omega
lemma fC {g:ak} {lc:ℕ} {gc:Fin g.b→ℕ}
  {r ao q:ℕ} [NeZero ao]
  (H:SimpleGraph (ak.aq g.b lc gc))
  (π:Fin g.t→ g.Pt→ak.av g.b lc gc)
  (k4:SimpleGraph (g.al lc gc))
  (oC:∀ {p:Fin g.t} {x₁ lf:g.Pt},g.isBlock p x₁→ g.isBlock p lf→
    ∀ w₁ w₂:ak.aq g.b lc gc,
     k4.Adj (g.aw p x₁ (π p x₁) w₁) (g.aw p lf (π p lf) w₂)↔
      x₁=lf∧H.Adj w₁ w₂)
  (grp:cj g r ao) (d0:ℕ)
  (P:Finset (a8 g lc gc r ao q))
  (lu:Finset (Fin g.t))
  (mf:∀ p∈lu,
    (Finset.univ.filter fun i:Fin r=>
      ∃ α:ZMod ao,eu H π P p (grp.pt p i α)).card≤d0)
  (l8:P.card<lu.card*ao ^ r*q):
  ∃ S:Finset (a8 g lc gc r ao q),
   eM (aZ k4 grp d0) S∧Disjoint S P:=by
 have td:2≤g.b:=by have:=g.hb; omega
 let mQ (p:Fin g.t):Finset (Fin r):=
  Finset.univ.filter fun i:Fin r=>∃ α:ZMod ao,eu H π P p (grp.pt p i α)
 let mi (p:Fin g.t) (y:Word r ao) (k:Fin q) (j:ZMod ao):bu g.t r ao q:=
  ⟨p,j,bG (mQ p) y j,k⟩
 let mw (idx:{p:Fin g.t // p∈lu}×Word r ao×Fin q):
   Finset (a8 g lc gc r ao q):=
  (Finset.univ:Finset (ZMod ao×Fin g.b)).image fun jc=>
    Sum.inr (mi idx.1.1 idx.2.1 idx.2.2 jc.1,jc.2)
 have lg:∀ a b,a≠b→Disjoint (mw a) (mw b):=by
  rintro ⟨⟨p₁,_⟩,lI,k₁⟩ ⟨⟨p₂,_⟩,lY,k₂⟩ la
  rw [Finset.disjoint_left]
  intro v nt ot
  obtain ⟨⟨lv,c₁⟩,_,rfl⟩:=Finset.mem_image.mp nt
  obtain ⟨⟨lb,c₂⟩,_,heq⟩:=Finset.mem_image.mp ot
  simp only [Sum.inr.injEq,Prod.mk.injEq,mi,bu.mk.injEq] at heq
  rcases heq with ⟨⟨rfl,rfl,hw,rfl⟩,rfl⟩
  have hy:lI=lY:=(gS (mQ p₂) lb).1 hw.symm
  subst hy
  exact la rfl
 have s7:Fintype.card ({p:Fin g.t // p∈lu}×Word r ao×Fin q)=
   lu.card*ao ^ r*q:=by
  simp only [Fintype.card_prod,Fintype.card_coe,Word,Fintype.card_pi,ZMod.card,
   Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring
 obtain ⟨⟨⟨p,hp⟩,y,k⟩,nr⟩:=
  er P mw lg (s7.symm ▸ l8)
 let nm:ZMod ao→bu g.t r ao q:=mi p y k
 have CW:∀ (j:ZMod ao) (c:Fin g.b),
   (Sum.inr (nm j,c):a8 g lc gc r ao q)∉P:=fun j c=>
  Finset.disjoint_left.mp nr
   (Finset.mem_image.mpr ⟨(j,c),Finset.mem_univ _,rfl⟩)
 let l7:Finset (Fin r×ZMod ao):=
  Finset.univ.filter fun ia=>ia.1∉mQ p∧ia.2≠y ia.1
 have xZ:∀ ia:{ia:Fin r×ZMod ao // ia∈l7},
   ∃ M:Finset (ak.aq g.b lc gc),eM H M∧
    ∀ w∈M,(Sum.inl (g.aw p (grp.pt p ia.1.1 ia.1.2)
     (π p (grp.pt p ia.1.1 ia.1.2)) w):a8 g lc gc r ao q)∉P:=by
  rintro ⟨⟨i,α⟩,ze⟩
  have hi:i∉mQ p:=(Finset.mem_filter.mp ze).2.1
  have Ht:¬ eu H π P p (grp.pt p i α):=
   fun h=>hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,α,h⟩)
  unfold eu at Ht
  push Not at Ht
  exact Ht
 choose Ca oO rD using xZ
 let rU:Finset (a8 g lc gc r ao q):=mw (⟨p,hp⟩,y,k)
 let rh (ia:{ia:Fin r×ZMod ao // ia∈l7}):
   Finset (a8 g lc gc r ao q):=
  (Ca ia).image fun w=>
    Sum.inl (g.aw p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w)
 let sx:Finset (a8 g lc gc r ao q):=Finset.univ.biUnion rh
 refine ⟨rU∪sx,⟨?_,?_⟩,?_⟩
 ·
  have zS:∀ u∈rU,∀ v∈rU,¬ (aZ k4 grp d0).Adj u v:=by
   intro u hu v hv k3
   obtain ⟨⟨lv,c₁⟩,_,rfl⟩:=Finset.mem_image.mp hu
   obtain ⟨⟨lb,c₂⟩,_,rfl⟩:=Finset.mem_image.mp hv
   rcases k3 with ⟨_,la,hnot⟩
   by_cases wB:lv=lb
   ·subst wB; exact la rfl
   ·apply hnot
    refine ⟨rfl,wB,?_⟩
    exact (Finset.card_le_card (ij (mQ p) y lv lb)).trans (mf p hp)
  have zo:∀ u∈sx,∀ v∈sx,¬ (aZ k4 grp d0).Adj u v:=by
   intro u hu v hv k3
   obtain ⟨oF,_,qz⟩:=Finset.mem_biUnion.mp hu
   obtain ⟨pR,_,ot⟩:=Finset.mem_biUnion.mp hv
   obtain ⟨w₁,uJ,rfl⟩:=Finset.mem_image.mp qz
   obtain ⟨w₂,vN,rfl⟩:=Finset.mem_image.mp ot
   obtain ⟨C9,vx⟩:=(oC (grp.isBlock p oF.1.1 oF.1.2)
    (grp.isBlock p pR.1.1 pR.1.2) w₁ w₂).mp k3
   have ⟨ei,Lh⟩:=grp.inj p oF.1.1 oF.1.2 pR.1.1 pR.1.2 C9
   have N1:oF=pR:=Subtype.ext (Prod.ext ei Lh)
   subst N1
   exact (oO oF).1 w₁ uJ w₂ vN vx
  have se:∀ u∈rU,∀ v∈sx,¬ (aZ k4 grp d0).Adj u v:=by
   intro u hu v hv k3
   obtain ⟨⟨j,c⟩,_,rfl⟩:=Finset.mem_image.mp hu
   obtain ⟨ia,_,mB⟩:=Finset.mem_biUnion.mp hv
   obtain ⟨w,_,rfl⟩:=Finset.mem_image.mp mB
   have ze:=(Finset.mem_filter.mp ia.2).2
   have pJ:fX grp p (bG (mQ p) y j)
     (g.aw p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w):=by
    refine ⟨ia.1.1,ia.1.2,?_,
     g.aY (grp.isBlock p ia.1.1 ia.1.2) _ w⟩
    simpa [bG,ze.1] using ze.2
   cases wH:g.aw p (grp.pt p ia.1.1 ia.1.2) (π p (grp.pt p ia.1.1 ia.1.2)) w with
   | leaf x cv idx=>
    rw [wH] at pJ
    exact (by simpa [aZ,wH,dx,mi] using k3:
     cv=c∧¬ fX grp p (bG (mQ p) y j) (.leaf x cv idx)).2 pJ
   | guard cv yv kv idx=>
    rw [wH] at pJ
    exact (by simpa [aZ,wH,dx,mi] using k3:
     cv≠c∧¬ fX grp p (bG (mQ p) y j) (.guard cv yv kv idx)).2 pJ
  intro u hu v hv k3
  rcases Finset.mem_union.mp hu with JE | Kv<;>
   rcases Finset.mem_union.mp hv with Kb | JW
  ·exact zS u JE v Kb k3
  ·exact se u JE v JW k3
  ·exact se v Kb u Kv k3.symm
  ·exact zo u Kv v JW k3
 ·
  intro u hu
  rcases u with v | ⟨FX,c'⟩
  ·by_cases pJ:∃ (i:Fin r) (α:ZMod ao),
     i∉mQ p∧α≠y i∧g.inBlock p (grp.pt p i α) v
   ·obtain ⟨i,α,hi,yq,yU⟩:=pJ
    let ia:{ia:Fin r×ZMod ao // ia∈l7}:=
     ⟨(i,α),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,yq⟩⟩
    obtain ⟨w,nV⟩:=g.dv (π p (grp.pt p i α)) yU
    have xA:w∉Ca ia:=fun zs=>hu <| Finset.mem_union_right _ <|
     Finset.mem_biUnion.mpr ⟨ia,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨w,zs,nV ▸ rfl⟩⟩
    obtain ⟨w',Ay,vx⟩:=(oO ia).2 w xA
    refine ⟨Sum.inl (g.aw p (grp.pt p i α) (π p (grp.pt p i α)) w'),
     Finset.mem_union_right _ <| Finset.mem_biUnion.mpr ⟨ia,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨w',Ay,rfl⟩⟩,?_⟩
    rw [← nV]
    exact (oC (grp.isBlock p i α) (grp.isBlock p i α) w' w).mpr ⟨rfl,vx⟩
   ·have I0:∃ j:ZMod ao,¬ fX grp p (bG (mQ p) y j) v:=by
     by_cases hbad_v:∃ (i:Fin r) (α:ZMod ao),i∈mQ p∧g.inBlock p (grp.pt p i α) v
     ·obtain ⟨i,α,hi,yU⟩:=hbad_v
      obtain ⟨j,hj⟩:=(fh (mQ p) y i hi).2 α
      refine ⟨j,?_⟩
      rintro ⟨i',FK,la,Ar⟩
      have C9:=g.c7 yU Ar
      obtain ⟨rfl,rfl⟩:=grp.inj p i α i' FK C9
      exact la hj.symm
     ·refine ⟨0,?_⟩
      rintro ⟨i,α,la,yU⟩
      have hi:i∉mQ p:=fun NM=>hbad_v ⟨i,α,NM,yU⟩
      have yq:α≠y i:=by simpa [bG,hi] using la
      exact pJ ⟨i,α,hi,yq,yU⟩
    obtain ⟨j,hj⟩:=I0
    cases v with
    | leaf x cv idx=>
     exact ⟨Sum.inr (nm j,cv),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j,cv),Finset.mem_univ _,rfl⟩),
      rfl,hj⟩
    | guard cv yv kv idx=>
     obtain ⟨c,hc⟩:=f2 td cv
     exact ⟨Sum.inr (nm j,c),
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j,c),Finset.mem_univ _,rfl⟩),
      hc.symm,hj⟩
  ·obtain ⟨c,hc⟩:=f2 td c'
   by_cases Fo:FX.place=p
   ·refine ⟨Sum.inr (nm FX.side,c),
     Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(FX.side,c),Finset.mem_univ _,rfl⟩),
     hc,?_,?_⟩
    ·intro heq
     apply hu
     refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(FX.side,c'),Finset.mem_univ _,?_⟩)
     exact congrArg Sum.inr (Prod.ext heq rfl)
    ·rintro ⟨_,y6,_⟩
     exact y6 rfl
   ·refine ⟨Sum.inr (nm 0,c),
     Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0,c),Finset.mem_univ _,rfl⟩),
     hc,fun heq=>Fo (congrArg bu.place heq).symm,
     fun ⟨Hi,_,_⟩=>Fo Hi.symm⟩
 ·
  rw [Finset.disjoint_union_left]
  refine ⟨nr,Finset.disjoint_left.mpr ?_⟩
  intro v hv
  obtain ⟨ia,_,mB⟩:=Finset.mem_biUnion.mp hv
  obtain ⟨w,zs,rfl⟩:=Finset.mem_image.mp mB
  exact rD ia w zs
end
end aL
end
section
namespace aL
open Filter
open scoped BigOperators
noncomputable section
lemma bo {x y:ℝ} (hx:0≤x) (hy:0≤y):
  1-(x+y)≤(1-x)*(1-y):=by
 nlinarith only [mul_nonneg hx hy]
lemma gZ {α β:Type*} {G:SimpleGraph β} {s:ℕ}
  (e:α ≃ β) (h:bg G s):bg (G.comap e) s:=by
 obtain ⟨col,nA⟩:=h
 exact ⟨col∘e,fun u v lC=>nA (e u) (e v) lC⟩
lemma gW {α β:Type*} [DecidableEq α] [DecidableEq β]
  {G:SimpleGraph β} (e:α ≃ β) (S:Finset α):
  eM (G.comap e) S↔eM G (S.map e.toEmbedding):=by
 constructor
 ·rintro ⟨hI,hM⟩
  refine ⟨?_,?_⟩
  ·intro a ha b hb hab
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
   obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hb
   exact hI u hu v hv hab
  ·intro b hb
   have hu:e.symm b∉S:=fun h=>
    hb (Finset.mem_map.mpr ⟨e.symm b,h,by simp⟩)
   obtain ⟨v,hv,EG⟩:=hM (e.symm b) hu
   refine ⟨e v,Finset.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
   simpa using EG
 ·rintro ⟨hI,hM⟩
  refine ⟨?_,?_⟩
  ·intro u hu v hv lC
   exact hI (e u) (Finset.mem_map_of_mem _ hu) (e v) (Finset.mem_map_of_mem _ hv) lC
  ·intro u hu
   have LM:e u∉S.map e.toEmbedding:=fun h=>by
    obtain ⟨v,hv,y7⟩:=Finset.mem_map.mp h
    exact hu (e.injective y7 ▸ hv)
   obtain ⟨b,hb,Nn⟩:=hM (e u) LM
   obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hb
   exact ⟨v,hv,Nn⟩
lemma jo {α β:Type*} {G:SimpleGraph β} {r:ℝ}
  (e:α ≃ β) (h:aS G r):aS (G.comap e) r:=by
 intro S hS
 have hm:eM G (S.map e.toEmbedding):=(gW e S).mp hS
 simpa [Finset.card_map] using h _ hm
lemma jb {α β:Type*} {G:SimpleGraph β} {r:ℝ}
  (e:α ≃ β) (h:bZ G r):bZ (G.comap e) r:=by
 intro T hT
 have GZ:bR G (T.map e.toEmbedding):=by
  intro S hS
  have Il:eM (G.comap e) (S.map e.symm.toEmbedding):=by
   rw [gW]
   convert hS using 1
   ext b; simp
  obtain ⟨u,hu,tL⟩:=hT _ Il
  obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hu
  exact ⟨b,hb,Finset.mem_map.mpr ⟨e.symm b,tL,by simp⟩⟩
 simpa [Finset.card_map] using h _ GZ
lemma jH {b ao M a r lc n:ℕ} {X c:ℝ}
  (hb:1000≤b) (dc:2≤ao) (gF:ao ^ 2≤b)
  (hc:0<c) (n4:c≤1-100/(ao:ℝ))
  (ln:0<M) (cd:0<X)
  (j5:X=(1-1/(b:ℝ))*(n:ℝ)/((b:ℝ)*(M:ℝ)))
  (ky:r=a/ao)
  (wM:(1-4/(b:ℝ))*(M:ℝ)≤(a:ℝ))
  (fl:16*b*ao ^ 3≤a)
  (E9:(1-1/(b:ℝ) ^ 10)*(b:ℝ)*X≤((b*lc:ℕ):ℝ)):
  c*(n:ℝ)≤
   ((r : ℝ) - (r : ℝ) / (ao : ℝ)) * ((ao : ℝ) - 1) *
     (1-(16+(ao:ℝ))/(b:ℝ))*((b:ℝ)*(lc:ℝ)):=by
 have oE:(1000:ℝ)≤(b:ℝ):=by exact_mod_cast hb
 have k6:(0:ℝ)<(b:ℝ):=by linarith only [oE]
 have nK:(1:ℝ)≤(b:ℝ):=by linarith only [oE]
 have su:(2:ℝ)≤(ao:ℝ):=by exact_mod_cast dc
 have lh:(0:ℝ)<(ao:ℝ):=by linarith only [su]
 have tH:(0:ℝ)<(M:ℝ):=Nat.cast_pos.mpr ln
 have mc:(ao:ℝ) ^ 2≤(b:ℝ):=by exact_mod_cast gF
 have lH:(ao:ℝ)≤(b:ℝ):=by nlinarith only [su,mc]
 have ud:1/(b:ℝ)≤1/(ao:ℝ):=
  one_div_le_one_div_of_le lh lH
 have uc:1/(b:ℝ) ^ 10≤1/(ao:ℝ):=
  (one_div_le_one_div_of_le k6 (by
    simpa using pow_le_pow_right₀ nK (show 1≤10 by norm_num))).trans ud
 have rz:(ao:ℝ)/(b:ℝ)≤1/(ao:ℝ):=by
  rw [div_le_div_iff₀ k6 lh,one_mul,← sq]; exact mc
 have wq:1/(ao:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) su
 have zM:a<r*ao+ao:=by
  rw [ky,mul_comm]; exact Nat.lt_mul_div_succ a (by omega)
 have ro:ao ^ 2≤a:=by
  have:1≤16*b*ao:=Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc ao ^ 2=1*ao ^ 2:=(one_mul _).symm
   _≤(16*b*ao)*ao ^ 2:=Nat.mul_le_mul_right _ this
   _=16*b*ao ^ 3:=by ring
   _≤a:=fl
 have qn:(ao:ℝ) ^ 2≤(a:ℝ):=by exact_mod_cast ro
 have wg:(1-1/(ao:ℝ))*(a:ℝ)≤(r:ℝ)*(ao:ℝ):=by
  have h1:(a:ℝ)-(ao:ℝ)≤(r:ℝ)*(ao:ℝ):=by
   have:(a:ℝ)≤(r:ℝ)*(ao:ℝ)+(ao:ℝ):=by exact_mod_cast zM.le
   linarith only [this]
  have h2:(ao:ℝ)≤(a:ℝ)/(ao:ℝ):=by
   rw [le_div_iff₀ lh,← sq]; exact qn
  linarith only [h1,h2,show (1-1/(ao:ℝ))*(a:ℝ)=(a:ℝ)-(a:ℝ)/(ao:ℝ) by ring]
 have AU:((r:ℝ)-(r:ℝ)/(ao:ℝ))*((ao:ℝ)-1)=
   (r:ℝ)*(ao:ℝ)*(1-1/(ao:ℝ)) ^ 2:=by
  field_simp
 have Ez:1-3/(ao:ℝ)≤(1-1/(ao:ℝ))*(1-1/(ao:ℝ)) ^ 2:=by
  have h1:=bo (x:=1/(ao:ℝ)) (y:=1/(ao:ℝ))
   (by positivity) (by positivity)
  have h2:1-2/(ao:ℝ)≤(1-1/(ao:ℝ)) ^ 2:=by
   rw [sq]; linarith only [h1,show 1/(ao:ℝ)+1/(ao:ℝ)=2/(ao:ℝ) by ring]
  have h3:=bo (x:=1/(ao:ℝ)) (y:=2/(ao:ℝ))
   (by positivity) (by positivity)
  have h4:(1-1/(ao:ℝ))*(1-2/(ao:ℝ))≤
    (1-1/(ao:ℝ))*(1-1/(ao:ℝ)) ^ 2:=
   mul_le_mul_of_nonneg_left h2 (by linarith only [wq])
  linarith only [h3,h4,show 1/(ao:ℝ)+2/(ao:ℝ)=3/(ao:ℝ) by ring]
 have yx:(0:ℝ)≤(a:ℝ):=Nat.cast_nonneg a
 have rt:0≤1-(16+(ao:ℝ))/(b:ℝ):=by
  rw [sub_nonneg,div_le_one k6]
  have F2:(16:ℝ)≤(b:ℝ)/2:=by linarith only [oE]
  have tu:(ao:ℝ)≤(b:ℝ)/2:=by nlinarith only [su,mc]
  linarith only [F2,tu]
 have qf:0≤1-100/(ao:ℝ):=by linarith only [hc,n4]
 have sX:(1-3/(ao:ℝ))*(1-4/(b:ℝ))*(M:ℝ)≤
   ((r:ℝ)-(r:ℝ)/(ao:ℝ))*((ao:ℝ)-1):=by
  rw [AU]
  have k8:(1-3/(ao:ℝ))*(a:ℝ)≤(r:ℝ)*(ao:ℝ)*(1-1/(ao:ℝ)) ^ 2:=by
   calc (1 - 3 / (ao : ℝ)) * (a : ℝ)
     ≤ ((1 - 1 / (ao : ℝ)) * (1 - 1 / (ao : ℝ)) ^ 2) * (a : ℝ) :=
         mul_le_mul_of_nonneg_right Ez yx
    _=(1-1/(ao:ℝ))*(a:ℝ)*(1-1/(ao:ℝ)) ^ 2:=by ring
    _ ≤ (r : ℝ) * (ao : ℝ) * (1 - 1 / (ao : ℝ)) ^ 2 :=
         mul_le_mul_of_nonneg_right wg (sq_nonneg _)
  have Ev:1-100/(ao:ℝ)≤1-3/(ao:ℝ):=by
   have:3/(ao:ℝ)≤100/(ao:ℝ):=
    div_le_div_of_nonneg_right (by norm_num) lh.le
   linarith only [this]
  calc (1 - 3 / (ao : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ)
    =(1-3/(ao:ℝ))*((1-4/(b:ℝ))*(M:ℝ)):=by ring
   _ ≤ (1 - 3 / (ao : ℝ)) * (a : ℝ) :=
        mul_le_mul_of_nonneg_left wM (by linarith only [qf,Ev])
   _≤(r:ℝ)*(ao:ℝ)*(1-1/(ao:ℝ)) ^ 2:=k8
 have A1:(b:ℝ)*(M:ℝ)*X=(1-1/(b:ℝ))*(n:ℝ):=by
  rw [j5]; field_simp
 have Bp:0≤1-4/(b:ℝ):=by
  rw [sub_nonneg,div_le_one k6]; linarith only [oE]
 have rW:0≤1-1/(b:ℝ) ^ 10:=by
  rw [sub_nonneg,div_le_one (by positivity)]; exact one_le_pow₀ nK
 have Al:0≤1-1/(b:ℝ):=by
  rw [sub_nonneg,div_le_one k6]; exact nK
 have DQ:(1-1/(b:ℝ) ^ 10)*(b:ℝ)*X≤(b:ℝ)*(lc:ℝ):=by
  simpa [Nat.cast_mul] using E9
 have Fs:0≤1-3/(ao:ℝ):=by
  have:3/(ao:ℝ)≤100/(ao:ℝ):=div_le_div_of_nonneg_right (by norm_num) lh.le
  linarith only [qf,this]
 have vg:c≤(1-3/(ao:ℝ))*(1-4/(b:ℝ))*
   (1-(16+(ao:ℝ))/(b:ℝ))*(1-1/(b:ℝ) ^ 10)*(1-1/(b:ℝ)):=by
  have p1:=bo (x:=3/(ao:ℝ)) (y:=4/(b:ℝ))
   (by positivity) (by positivity)
  have p2:=(bo (x:=3/(ao:ℝ)+4/(b:ℝ))
    (y:=(16+(ao:ℝ))/(b:ℝ)) (by positivity) (by positivity)).trans
   (mul_le_mul_of_nonneg_right p1 rt)
  have p3:=(bo
    (x:=3/(ao:ℝ)+4/(b:ℝ)+(16+(ao:ℝ))/(b:ℝ))
    (y:=1/(b:ℝ) ^ 10) (by positivity) (by positivity)).trans
   (mul_le_mul_of_nonneg_right p2 rW)
  have p4:=(bo
    (x:=3/(ao:ℝ)+4/(b:ℝ)+(16+(ao:ℝ))/(b:ℝ)+1/(b:ℝ) ^ 10)
    (y:=1/(b:ℝ)) (by positivity) (by positivity)).trans
   (mul_le_mul_of_nonneg_right p3 Al)
  have hsum:3/(ao:ℝ)+4/(b:ℝ)+(16+(ao:ℝ))/(b:ℝ)+
    1/(b:ℝ) ^ 10+1/(b:ℝ)≤100/(ao:ℝ):=by
   have heq:(16+(ao:ℝ))/(b:ℝ)=16/(b:ℝ)+(ao:ℝ)/(b:ℝ):=add_div _ _ _
   rw [heq]
   linarith only [ud,uc,rz,lh,
    show 4/(b:ℝ)=4*(1/(b:ℝ)) by ring,
    show 16/(b:ℝ)=16*(1/(b:ℝ)) by ring,
    show 3/(ao:ℝ)=3*(1/(ao:ℝ)) by ring,
    show 100/(ao:ℝ)=100*(1/(ao:ℝ)) by ring,
    show (0:ℝ)≤1/(ao:ℝ) by positivity]
  linarith only [n4,hsum,p4]
 have h1:(1-3/(ao:ℝ))*(1-4/(b:ℝ))*(M:ℝ)*
    (1-(16+(ao:ℝ))/(b:ℝ))≤
   ((r:ℝ)-(r:ℝ)/(ao:ℝ))*((ao:ℝ)-1)*(1-(16+(ao:ℝ))/(b:ℝ)):=
  mul_le_mul_of_nonneg_right sX rt
 have h2:(1-3/(ao:ℝ))*(1-4/(b:ℝ))*(1-(16+(ao:ℝ))/(b:ℝ))*
    (1-1/(b:ℝ) ^ 10)*((b:ℝ)*(M:ℝ)*X)≤
   ((r : ℝ) - (r : ℝ) / (ao : ℝ)) * ((ao : ℝ) - 1) *
     (1-(16+(ao:ℝ))/(b:ℝ))*((b:ℝ)*(lc:ℝ)):=by
  have wj:(1-3/(ao:ℝ))*(1-4/(b:ℝ))*(1-(16+(ao:ℝ))/(b:ℝ))*
     (1-1/(b:ℝ) ^ 10)*((b:ℝ)*(M:ℝ)*X)=
    ((1 - 3 / (ao : ℝ)) * (1 - 4 / (b : ℝ)) * (M : ℝ) * (1 - (16 + (ao : ℝ)) / (b : ℝ))) *
      ((1-1/(b:ℝ) ^ 10)*(b:ℝ)*X):=by ring
  rw [wj]
  exact mul_le_mul h1 DQ (mul_nonneg (mul_nonneg rW k6.le) cd.le)
   ((mul_nonneg (mul_nonneg (mul_nonneg Fs Bp) tH.le) rt).trans h1)
 rw [A1] at h2
 calc c*(n:ℝ)
   ≤ ((1 - 3 / (ao : ℝ)) * (1 - 4 / (b : ℝ)) * (1 - (16 + (ao : ℝ)) / (b : ℝ)) *
       (1-1/(b:ℝ) ^ 10)*(1-1/(b:ℝ)))*(n:ℝ):=
       mul_le_mul_of_nonneg_right vg (Nat.cast_nonneg n)
  _=(1-3/(ao:ℝ))*(1-4/(b:ℝ))*(1-(16+(ao:ℝ))/(b:ℝ))*
        (1-1/(b:ℝ) ^ 10)*((1-1/(b:ℝ))*(n:ℝ)):=by ring
  _≤_:=h2
lemma iO:
  ∀ c:ℝ,0<c→c<1→
   ∃ (δ:ℝ) (s:ℕ),0<δ∧0<s∧
    ∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
     bg G s∧aS G (c*(n:ℝ))∧bZ G (δ*(n:ℝ)):=by
 intro c hc xw
 let I3:ℕ:=max 1000 ((⌈100/(1-c)⌉₊+1) ^ 2)
 have GY:=(gb jG).and (eventually_ge_atTop I3)
 obtain ⟨b,⟨vG,ξ,nJ,_,ES⟩,Bs⟩:=Filter.Eventually.exists GY
 have oE:(1000:ℝ)≤(b:ℝ):=by exact_mod_cast vG
 have k6:(0:ℝ)<(b:ℝ):=by linarith only [oE]
 have FJ:0<1-1/(b:ℝ):=by
  have:1/(b:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) (by linarith only [oE])
  linarith only [this]
 let δ:ℝ:=min (ξ*(1-1/(b:ℝ))/(b:ℝ)) ((1-1/(b:ℝ))/(8*(b:ℝ) ^ 4))
 have xo:0<δ:=lt_min (by positivity) (by positivity)
 have Dv:⌈100/(1-c)⌉₊+1≤Nat.sqrt b:=
  Nat.le_sqrt'.mpr ((le_max_right _ _).trans Bs)
 have tk:(0:ℝ)<(Nat.sqrt b:ℝ):=by exact_mod_cast (by omega:0<Nat.sqrt b)
 have n4:c≤1-100/(Nat.sqrt b:ℝ):=by
  have h1:100/(1-c)≤(Nat.sqrt b:ℝ):=
   (Nat.le_ceil _).trans (by exact_mod_cast (by omega:⌈100/(1-c)⌉₊≤Nat.sqrt b))
  have h2:100≤(Nat.sqrt b:ℝ)*(1-c):=(div_le_iff₀ (by linarith only [xw])).mp h1
  have h3:100/(Nat.sqrt b:ℝ)≤1-c:=(div_le_iff₀ tk).mpr (by linarith only [h2])
  linarith only [h3]
 refine ⟨δ,b+1,xo,Nat.succ_pos b,?_⟩
 filter_upwards [ES] with n ⟨sc,lc,gc,H,π,BH,yi,_,_,vI,nI,hπ⟩
 have:NeZero sc.ao:=⟨by have:=sc.dc; omega⟩
 obtain ⟨grp⟩:=gq sc.g sc.r sc.ao sc.gG
 let k4:=sc.g.bQ H π
 let r6:=aZ k4 grp sc.d0 (q:=sc.q)
 let nX:ℕ:=Fintype.card (a8 sc.g lc gc sc.r sc.ao sc.q)
 have ln:0<sc.g.M:=sc.g.jB
 have tH:(0:ℝ)<(sc.g.M:ℝ):=Nat.cast_pos.mpr ln
 have lh:(0:ℝ)<(sc.ao:ℝ):=Nat.cast_pos.mpr (by have:=sc.dc; omega)
 have mc:(sc.ao:ℝ) ^ 2≤(b:ℝ):=by exact_mod_cast sc.gF
 have lH:(sc.ao:ℝ)≤(b:ℝ):=by
  have:(2:ℝ)≤(sc.ao:ℝ):=by exact_mod_cast sc.dc
  nlinarith only [this,mc]
 have A1:(b:ℝ)*(sc.g.M:ℝ)*sc.X=(1-1/(b:ℝ))*(n:ℝ):=by
  rw [sc.j5]; field_simp
 have Ju:(sc.g.M:ℝ)*sc.X=(1-1/(b:ℝ))*(n:ℝ)/(b:ℝ):=by
  rw [sc.j5]; field_simp
 have nN:nX=Fintype.card (sc.g.al lc gc)+
   sc.g.b*sc.ao*sc.g.t*sc.ao ^ sc.r*sc.q:=by
  simp only [nX,Fintype.card_sum,Fintype.card_prod,jK,
   Fintype.card_fin]
  ring
 have AG:0<nX:=by
  rw [nN,sc.gs]
  have h1:0<b*sc.ao*sc.g.t*sc.ao ^ sc.r*sc.q:=by
   have:=sc.g5; have:=sc.dc; have:=sc.jd; positivity
  omega
 have Ei:nX≤n:=by
  suffices h:(nX:ℝ)≤(n:ℝ) by exact_mod_cast h
  rw [nN,sc.gs]; push_cast
  have By:(b:ℝ)*(sc.ao:ℝ)*(sc.g.t:ℝ)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ)≤
    (sc.g.M:ℝ)*sc.X/(b:ℝ):=by
   rw [le_div_iff₀ k6]
   simpa [show (b:ℝ)*(sc.ao:ℝ)*(sc.g.t:ℝ)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ)*(b:ℝ)=
    (b:ℝ) ^ 2*(sc.ao:ℝ)*(sc.g.t:ℝ)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ) by ring]
    using sc.jv
  have hsum:(Fintype.card (sc.g.al lc gc):ℝ)+
     (b:ℝ)*(sc.ao:ℝ)*(sc.g.t:ℝ)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ)≤
    (1+67/(b:ℝ) ^ 2)*(1-1/(b:ℝ))*(n:ℝ):=by
   calc _≤(1+66/(b:ℝ) ^ 2)*(b:ℝ)*(sc.g.M:ℝ)*sc.X+
         (sc.g.M:ℝ)*sc.X/(b:ℝ):=add_le_add nI By
    _=(1+67/(b:ℝ) ^ 2)*((b:ℝ)*(sc.g.M:ℝ)*sc.X):=by field_simp; ring
    _=(1+67/(b:ℝ) ^ 2)*(1-1/(b:ℝ))*(n:ℝ):=by rw [A1]; ring
  have mV:(1+67/(b:ℝ) ^ 2)*(1-1/(b:ℝ))≤1:=by
   have oI:1-(1+67/(b:ℝ) ^ 2)*(1-1/(b:ℝ))=
     ((b:ℝ)*((b:ℝ)-67)+67)/(b:ℝ) ^ 3:=by field_simp; ring
   have s8:0≤((b:ℝ)*((b:ℝ)-67)+67)/(b:ℝ) ^ 3:=
    div_nonneg (by nlinarith only [oE]) (by positivity)
   linarith only [oI,s8]
  nlinarith only [hsum,mV,Nat.cast_nonneg (α:=ℝ) n]
 have oS:∀ x₁ c₁ i₁ lf c₂ i₂,¬ k4.Adj (.leaf x₁ c₁ i₁) (.leaf lf c₂ i₂):=
  fun x₁ c₁ i₁ lf c₂ i₂=>sc.g.dC BH π x₁ lf c₁ c₂ i₁ i₂
 have q4:∀ c lI k₁ i₁ lY k₂ i₂,¬ k4.Adj (.guard c lI k₁ i₁) (.guard c lY k₂ i₂):=
  fun c lI k₁ i₁ lY k₂ i₂=>sc.g.cV BH π c lI lY k₁ k₂ i₁ i₂
 have yg:bg r6 (b+1):=by
  obtain ⟨col,nA⟩:=fq k4 grp sc.d0 (q:=sc.q) oS q4
  exact ⟨fun v=>(col v).cast (congrArg Nat.succ sc.gs),
   fun u v lC heq=>nA u v lC (Fin.ext (by simpa using congrArg Fin.val heq))⟩
 have qy:=jF k4 grp sc.d0 (q:=sc.q) sc.dc
  (by
    rw [sc.gs]
    have:(sc.ao:ℝ)≤(b:ℝ)/2:=by
     have h2:(2:ℝ)≤(sc.ao:ℝ):=by exact_mod_cast sc.dc
     nlinarith only [h2,mc]
    exact_mod_cast (by linarith only [this,oE]:16+(sc.ao:ℝ)≤(b:ℝ)))
  sc.hZ (sc.gG.trans sc.dI)
  oS
  (by
    intro I hI ux x
    have sZ:∀ u∈I,¬ u.b9:=by
     intro u hu hl
     cases u with
     | leaf x' c' i'=>exact ux _ hu x' c' i' rfl
     | guard _ _ _ _=>exact hl
    have heq:(Finset.univ.filter fun ci:Fin sc.g.b×Fin lc=>
      ∃ u∈I,k4.Adj u (.leaf x ci.1 ci.2))=
      sc.g.aW H π I x:=by
     ext ci
     simp only [ak.aW,Finset.mem_filter,Finset.mem_univ,true_and,
      k4]
     exact exists_congr fun u=>and_congr_right fun _=>SimpleGraph.adj_comm _ _ _
    rw [heq]
    refine (sc.g.eb BH vI π hI sZ x).trans ?_
    rw [max_eq_right]
    linarith only [Nat.cast_nonneg (α:=ℝ) lc])
 have uS:aS r6 (c*(n:ℝ)):=by
  have LC:=jH vG sc.dc sc.gF hc
   (by rwa [sc.jV]:c≤1-100/(sc.ao:ℝ))
   ln sc.cd sc.j5 sc.ky
   (by simpa [sc.gs] using sc.fR) sc.fl yi
  rw [sc.gs] at qy
  exact fun S hS=>LC.trans (qy S hS)
 have uZ:bZ r6 (δ*(n:ℝ)):=by
  intro P hP
  by_contra l8
  push Not at l8
  let T:Finset (sc.g.al lc gc):=Finset.univ.filter fun v=>Sum.inl v∈P
  have xE:T.card≤P.card:=by
   have Hu:T.image (Sum.inl:sc.g.al lc gc→a8 sc.g lc gc sc.r sc.ao sc.q)⊆P:=by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
    exact (Finset.mem_filter.mp hv).2
   rw [← Finset.card_image_of_injective T (Sum.inl_injective (β:=bu sc.g.t sc.r sc.ao sc.q×Fin sc.g.b))]
   exact Finset.card_le_card Hu
  have Cn:(T.card:ℝ)≤ξ*(sc.g.M:ℝ)*sc.X:=by
   have GN:δ≤ξ*(1-1/(b:ℝ))/(b:ℝ):=min_le_left _ _
   have h1:(T.card:ℝ)≤(P.card:ℝ):=by exact_mod_cast xE
   have h2:δ*(n:ℝ)≤ξ*(1-1/(b:ℝ))/(b:ℝ)*(n:ℝ):=
    mul_le_mul_of_nonneg_right GN (Nat.cast_nonneg n)
   have h3:ξ*(1-1/(b:ℝ))/(b:ℝ)*(n:ℝ)=ξ*(sc.g.M:ℝ)*sc.X:=by
    rw [mul_assoc ξ,Ju]; ring
   linarith only [h1,l8,h2,h3]
  let lu:Finset (Fin sc.g.t):=Finset.univ.filter fun p:Fin sc.g.t=>
   (((sc.g.blocks p).filter fun x => ay H p x (π p x) T).card : ℝ) ≤
     (sc.g.aa:ℝ)/(4*(sc.ao:ℝ) ^ 3)
  have rI:(sc.g.t:ℝ)/2≤(lu.card:ℝ):=hπ T Cn
  have mf:∀ p∈lu,
    (Finset.univ.filter fun i:Fin sc.r=>
      ∃ α:ZMod sc.ao,eu H π P p (grp.pt p i α)).card≤ sc.d0:=by
   intro p hp
   let m2:=Finset.univ.filter fun i:Fin sc.r=>
    ∃ α:ZMod sc.ao,eu H π P p (grp.pt p i α)
   have oL:∀ i:{i:Fin sc.r // i∈m2},
     ∃ α:ZMod sc.ao,eu H π P p (grp.pt p i.1 α):=
    fun i=>(Finset.mem_filter.mp i.2).2
   choose Fu Hl using oL
   let f:{i:Fin sc.r // i∈m2}→sc.g.Pt:=fun i=>grp.pt p i.1 (Fu i)
   have rL:Function.Injective f:=fun i₁ i₂ heq=>
    Subtype.ext (grp.inj p i₁.1 (Fu i₁) i₂.1 (Fu i₂) heq).1
   have Ad:m2.attach.image f⊆
     (sc.g.blocks p).filter fun x=>ay H p x (π p x) T:=by
    intro x hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     grp.isBlock p i.1 (Fu i)⟩,?_⟩
    intro M hM
    obtain ⟨w,zs,MH⟩:=Hl i M hM
    exact ⟨w,zs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,MH⟩⟩⟩
   have pn:m2.card≤
     ((sc.g.blocks p).filter fun x=>ay H p x (π p x) T).card:=by
    calc m2.card=m2.attach.card:=Finset.card_attach.symm
     _=(m2.attach.image f).card:=(Finset.card_image_of_injective _ rL).symm
     _≤_:=Finset.card_le_card Ad
   have EP:(m2.card:ℝ)≤(sc.d0:ℝ):=
    (by exact_mod_cast pn:(m2.card:ℝ)≤_).trans
      ((Finset.mem_filter.mp hp).2.trans sc.hY)
   exact_mod_cast EP
  have tC:P.card<lu.card*sc.ao ^ sc.r*sc.q:=by
   suffices h:(P.card:ℝ)<(lu.card:ℝ)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ) by
    exact_mod_cast h
   have Hm:δ≤(1-1/(b:ℝ))/(8*(b:ℝ) ^ 4):=min_le_right _ _
   have oh:δ*(n:ℝ)≤(sc.g.M:ℝ)*sc.X/(8*(b:ℝ) ^ 3):=by
    calc δ*(n:ℝ)≤(1-1/(b:ℝ))/(8*(b:ℝ) ^ 4)*(n:ℝ):=
          mul_le_mul_of_nonneg_right Hm (Nat.cast_nonneg n)
     _=(sc.g.M:ℝ)*sc.X/(8*(b:ℝ) ^ 3):=by rw [Ju]; field_simp
   have q5:(sc.g.M:ℝ)*sc.X/(8*(b:ℝ) ^ 3)≤
     (sc.g.M:ℝ)*sc.X/(4*(b:ℝ) ^ 2*(sc.ao:ℝ)):=by
    apply div_le_div_of_nonneg_left (mul_nonneg tH.le sc.cd.le) (by positivity)
    nlinarith only [lH,lh,show (0:ℝ)<(b:ℝ) ^ 2 by positivity,
     show (b:ℝ) ^ 3=(b:ℝ) ^ 2*(b:ℝ) by ring]
   have z9:(sc.g.M:ℝ)*sc.X/(4*(b:ℝ) ^ 2*(sc.ao:ℝ))≤
     ((sc.g.t:ℝ)/2)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ):=by
    rw [div_le_iff₀ (by positivity)]
    linarith only [sc.jg,
     show (sc.g.t:ℝ)/2*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ)*
      (4*(b:ℝ) ^ 2*(sc.ao:ℝ))=
      4*((b:ℝ) ^ 2*(sc.ao:ℝ)*(sc.g.t:ℝ)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ)/2)
      by ring]
   have z7:((sc.g.t:ℝ)/2)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ)≤
     (lu.card:ℝ)*(sc.ao:ℝ) ^ sc.r*(sc.q:ℝ):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rI (by positivity))
     (by positivity)
   linarith only [l8,oh,q5,z9,z7]
  obtain ⟨S,rE,ps⟩:=fC H π k4
   (fun lO lS w₁ w₂=>sc.g.dH BH π lO lS w₁ w₂)
   grp sc.d0 P lu mf tC
  obtain ⟨v,nD,BC⟩:=hP S rE
  exact Finset.disjoint_left.mp ps nD BC
 let e:Fin nX ≃ a8 sc.g lc gc sc.r sc.ao sc.q:=(Fintype.equivFin _).symm
 let zn:SimpleGraph (Fin nX):=r6.comap e
 obtain ⟨G,AN,Bb,_,Ex⟩:=e3 zn AG Ei
 exact ⟨G,Ex _ (gZ e yg),
  AN _ (jo e uS),
  (Bb _).mp (jb e uZ)⟩
end
end aL
end
section
namespace aL
open scoped BigOperators
lemma eF {m s:ℕ} (H:SimpleGraph (Fin m))
  (JA:s≤ m) (Bo:bg H s):
  ∃ col:Fin m→Fin s,Function.Surjective col∧∀ u v,H.Adj u v→col u≠col v:=by
 obtain ⟨zX,wN⟩:=Bo
 suffices h:∀ d:ℕ,∀ col:Fin m→Fin s,
   (∀ u v,H.Adj u v→col u≠col v)→
   s-(Finset.univ.image col).card≤d→
   ∃ col':Fin m→Fin s,Function.Surjective col'∧∀ u v,H.Adj u v→col' u≠col' v by
  exact h s zX wN (Nat.sub_le _ _)
 intro d
 induction d with
 | zero=>
  intro col nA hd
  refine ⟨col,?_,nA⟩
  have lx:(Finset.univ.image col).card=(Finset.univ:Finset (Fin s)).card:=by
   have hle:(Finset.univ.image col).card≤ s:=by
    simpa using Finset.card_le_univ (Finset.univ.image col)
   rw [Finset.card_univ,Fintype.card_fin]; omega
  have heq:Finset.univ.image col=Finset.univ:=
   Finset.eq_of_subset_of_card_le (Finset.subset_univ _) lx.ge
  intro c
  have hc:c∈Finset.univ.image col:=heq ▸ Finset.mem_univ c
  obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hc
  exact ⟨v,rfl⟩
 | succ d ih=>
  intro col nA hd
  by_cases oH:Function.Surjective col
  ·exact ⟨col,oH,nA⟩
  ·have ⟨m7,sv⟩:∃ m7:Fin s,∀ v:Fin m,col v≠m7:=by
    unfold Function.Surjective at oH
    push Not at oH
    exact oH
   have AY:(Finset.univ.image col).card<(Finset.univ:Finset (Fin m)).card:=by
    have mg:m7∉Finset.univ.image col:=by
     simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists]
     exact sv
    have l8:(Finset.univ.image col).card<(Finset.univ:Finset (Fin s)).card:=
     Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun heq=>mg (heq ▸ Finset.mem_univ _))
    simp only [Finset.card_univ,Fintype.card_fin] at l8 ⊢
    omega
   obtain ⟨oa,_,Ik,_,IU,Ib⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to AY
    (fun v _=>Finset.mem_image_of_mem col (Finset.mem_univ v))
   let mq:Fin m→Fin s:=fun v=>if v=oa then m7 else col v
   have yk:∀ u v,H.Adj u v→mq u≠mq v:=by
    intro u v lC
    dsimp only [mq]
    by_cases hu:u=oa<;>by_cases hv:v=oa
    ·subst hu; subst hv; exact absurd lC (H.loopless.irrefl _)
    ·rw [if_pos hu,if_neg hv]; exact (sv v).symm
    ·rw [if_neg hu,if_pos hv]; exact sv u
    ·rw [if_neg hu,if_neg hv]; exact nA u v lC
   have k8:insert m7 (Finset.univ.image col)⊆Finset.univ.image mq:=by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    ·exact Finset.mem_image.mpr ⟨oa,Finset.mem_univ _,by simp [mq]⟩
    ·obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hc'
     by_cases hv:v=oa
     ·subst hv
      exact Finset.mem_image.mpr ⟨Ik,Finset.mem_univ _,by simp [mq,IU.symm,Ib]⟩
     ·exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by simp [mq,hv]⟩
   have sR:m7∉Finset.univ.image col:=by
    simp only [Finset.mem_image,Finset.mem_univ,true_and,not_exists]
    exact sv
   have Lm:(Finset.univ.image col).card+1≤(Finset.univ.image mq).card:=by
    simpa [Finset.card_insert_of_notMem sR] using Finset.card_le_card k8
   exact ih mq yk (by omega)
lemma iG {m s:ℕ} (H:SimpleGraph (Fin m))
  (JA:s≤ m) (Bo:bg H s):
  ∃ H':SimpleGraph (Fin s×Fin m),
   (∀ c x y,¬ H'.Adj (c,x) (c,y))∧
   (∀ r,aS H r→aS H' r)∧
   (∀ r,bZ H r→bZ H' r):=by
 obtain ⟨col,oH,nA⟩:=eF H JA Bo
 have l4:∀ c:Fin s,∃ f:Fin m→Fin m,
   (∀ x,col (f x)=c)∧(∀ v,col v=c→∃ x,f x=v):=by
  intro c
  obtain ⟨oD,qD⟩:=oH c
  refine ⟨fun x=>if col x=c then x else oD,?_,?_⟩
  ·intro x
   by_cases hx:col x=c
   ·simp [hx]
   ·simp [hx,qD]
  ·intro v hv
   exact ⟨v,by simp [hv]⟩
 choose f yY Ba using l4
 let φ:Fin s×Fin m→Fin m:=fun p=>f p.1 p.2
 have ob:Function.Surjective φ:=by
  intro v
  obtain ⟨x,hx⟩:=Ba (col v) v rfl
  exact ⟨(col v,x),hx⟩
 let e:Fin (s*m) ≃ Fin s×Fin m:=finProdFinEquiv.symm
 let φ₀:Fin (s*m)→Fin m:=φ∘e
 let nB:SimpleGraph (Fin (s*m)):=dz H φ₀
 let H':SimpleGraph (Fin s×Fin m):=
  { Adj := fun p q => H.Adj (φ p) (φ q)
    symm:=⟨fun _ _ h=>h.symm⟩
    loopless:=⟨fun p h=>H.loopless.irrefl (φ p) h⟩ }
 have CY:=d4 H nB φ₀ (ob.comp e.surjective) (fun _ _=>Iff.rfl)
 have o0:∀ u v,H'.Adj (e u) (e v)↔nB.Adj u v:=fun _ _=>Iff.rfl
 refine ⟨H',?_,?_,?_⟩
 ·intro c x y k3
  exact nA _ _ k3 ((yY c x).trans (yY c y).symm)
 ·intro r hr I hI
  let I₀:Finset (Fin (s*m)):=I.map e.symm.toEmbedding
  have Fp:I₀.map e.toEmbedding=I:=by
   ext p; simp [I₀]
  have m3:eM nB I₀:=(bw nB e H' o0 I₀).mpr (Fp ▸ hI)
  have hle:=CY.1 r hr I₀ m3
  have hc:I₀.card=I.card:=Finset.card_map _
  rwa [hc] at hle
 ·intro r hr T hT
  let lr:Finset (Fin (s*m)):=T.map e.symm.toEmbedding
  have qr:bR nB lr:=by
   intro S hS
   obtain ⟨p,K5,KL⟩:=hT (S.map e.toEmbedding) ((bw nB e H' o0 S).mp hS)
   obtain ⟨u,nL,rfl⟩:=Finset.mem_map.mp K5
   exact ⟨u,nL,Finset.mem_map.mpr ⟨e u,KL,by simp⟩⟩
  have hle:=(CY.2.1 r).mp hr lr qr
  have hc:lr.card=T.card:=Finset.card_map _
  rwa [hc] at hle
abbrev aF (s u:ℕ):=Fin s×(Fin 2×Fin u)
def c9 {s m:ℕ} (u:ℕ) (H':SimpleGraph (Fin s×Fin m)):
  SimpleGraph (aF s u×Fin m) where
 Adj a b:=
  H'.Adj (a.1.1,a.2) (b.1.1,b.2)∨
   ((a.1.1,a.2)=(b.1.1,b.2)∧a.1.2≠b.1.2)
 symm:=⟨fun _ _ h=>h.elim (fun h1=>Or.inl h1.symm)
  (fun ⟨h1,h2⟩=>Or.inr ⟨h1.symm,h2.symm⟩)⟩
 loopless:=⟨fun _ h=>h.elim (fun h1=>H'.loopless.irrefl _ h1) (fun ⟨_,h2⟩=>h2 rfl)⟩
lemma fe {s m u:ℕ} (H':SimpleGraph (Fin s×Fin m))
  (l4:∀ c x y,¬ H'.Adj (c,x) (c,y))
  (α:aF s u) (x y:Fin m):
  ¬ (c9 u H').Adj (α,x) (α,y):=by
 rintro (h1 | ⟨_,h2⟩)
 ·exact l4 α.1 x y h1
 ·exact h2 rfl
lemma gm {s m u:ℕ} (H':SimpleGraph (Fin s×Fin m)) (hu:0<u)
  (I:Finset (aF s u×Fin m)) (hI:eM (c9 u H') I):
  eM H' (I.image fun a=>(a.1.1,a.2)):=by
 refine ⟨?_,?_⟩
 ·intro p hp q hq hpq
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
  exact hI.1 a ha b hb (Or.inl hpq)
 ·intro p hp
  let a:aF s u×Fin m:=((p.1,(0,⟨0,hu⟩)),p.2)
  have ha:a∉I:=fun h=>hp (Finset.mem_image.mpr ⟨a,h,rfl⟩)
  obtain ⟨b,hb,IC⟩:=hI.2 a ha
  rcases IC with k3 | ⟨heq,_⟩
  ·exact ⟨(b.1.1,b.2),Finset.mem_image_of_mem _ hb,k3⟩
  ·exfalso; exact hp (Finset.mem_image.mpr ⟨b,hb,heq⟩)
lemma gd {s m u:ℕ} (H':SimpleGraph (Fin s×Fin m)) (hu:0<u)
  {r:ℝ} (hr:aS H' r):
  aS (c9 u H') r:=by
 intro I hI
 have hc:((I.image fun a=>(a.1.1,a.2)).card:ℝ)≤(I.card:ℝ):=by
  exact_mod_cast Finset.card_image_le
 exact (hr _ (gm H' hu I hI)).trans hc
lemma gn {s m u:ℕ} (H':SimpleGraph (Fin s×Fin m))
  (S:Finset (Fin s×Fin m)) (hS:eM H' S)
  (pick:Fin s×Fin m→Fin 2×Fin u):
  eM (c9 u H') (S.image fun v=>((v.1,pick v),v.2)):=by
 refine ⟨?_,?_⟩
 ·intro a ha b hb
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hb
  rintro (k3 | ⟨heq,la⟩)
  ·exact hS.1 v hv w hw k3
  ·have Cl:v=w:=Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
   subst Cl; exact la rfl
 ·intro a ha
  let v:Fin s×Fin m:=(a.1.1,a.2)
  by_cases hv:v∈S
  ·refine ⟨((v.1,pick v),v.2),Finset.mem_image_of_mem _ hv,Or.inr ⟨rfl,?_⟩⟩
   intro heq
   apply ha
   exact Finset.mem_image.mpr ⟨v,hv,Prod.ext (Prod.ext rfl heq) rfl⟩
  ·obtain ⟨w,hw,Ho⟩:=hS.2 v hv
   exact ⟨((w.1,pick w),w.2),Finset.mem_image_of_mem _ hw,Or.inl Ho⟩
end aL
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
def br {s m u:ℕ} (H':SimpleGraph (Fin s×Fin m))
  (W:aF s u→Finset (Fin m))
  (π:aF s u→Equiv.Perm (Fin m)):Prop:=
 ∃ I:Finset (aF s u×Fin m),
  eM (c9 u H') I∧
  (∀ a∈I,π a.1 a.2∈W a.1)∧
  ∃ a∈I,∃ b∈I,a.1≠b.1
lemma fv {s m u:ℕ} (H':SimpleGraph (Fin s×Fin m))
  (lam:ℝ) (qQ:aS H' (lam*(m:ℝ))) (nZ:bZ H' (lam*(m:ℝ)))
  (h2:2≤lam*(m:ℝ))
  (W:aF s u→Finset (Fin m))
  (π:aF s u→Equiv.Perm (Fin m))
  (pS:((Finset.univ.filter fun v:Fin s×Fin m=>
    ∃ h:Fin 2,∀ r:Fin u,π (v.1,(h,r)) v.2∉W (v.1,(h,r))).card:ℝ)<
    lam*(m:ℝ)):
  br H' W π:=by
 let mQ:Finset (Fin s×Fin m):=Finset.univ.filter fun v=>
  ∃ h:Fin 2,∀ r:Fin u,π (v.1,(h,r)) v.2∉W (v.1,(h,r))
 have po:¬ bR H' mQ:=fun hH=>not_le_of_gt pS (nZ mQ hH)
 unfold bR at po
 push Not at po
 obtain ⟨S,hS,zB⟩:=po
 have mf:∀ v∈S,∀ h:Fin 2,∃ r:Fin u,π (v.1,(h,r)) v.2∈W (v.1,(h,r)):=by
  intro v hv h
  have yM:v∉mQ:=fun EG=>zB v hv EG
  simp only [mQ,Finset.mem_filter,Finset.mem_univ,true_and,not_exists,not_forall,
   not_not] at yM
  exact yM h
 have BR:(2:ℝ)≤(S.card:ℝ):=h2.trans (qQ S hS)
 have ho:1<S.card:=by exact_mod_cast (by linarith:(1:ℝ)<(S.card:ℝ))
 obtain ⟨oD,qD,oa,nt,la⟩:=Finset.one_lt_card.mp ho
 let pick:Fin s×Fin m→Fin 2×Fin u:=fun v=>
  if hv:v∈S then
   if v=oD then (0,Classical.choose (mf v hv 0))
   else (1,Classical.choose (mf v hv 1))
  else (0,Classical.choose (mf oD qD 0))
 refine ⟨S.image fun v=>((v.1,pick v),v.2),gn H' S hS pick,?_,?_⟩
 ·intro a ha
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp ha
  dsimp only [pick]
  rw [dif_pos hv]
  by_cases J8:v=oD
  ·rw [if_pos J8]; exact Classical.choose_spec (mf v hv 0)
  ·rw [if_neg J8]; exact Classical.choose_spec (mf v hv 1)
 ·refine ⟨((oD.1,pick oD),oD.2),Finset.mem_image_of_mem _ qD,
   ((oa.1,pick oa),oa.2),Finset.mem_image_of_mem _ nt,?_⟩
  intro heq
  have Hd:pick oD=pick oa:=congrArg Prod.snd heq
  have h0:(pick oD).1=(0:Fin 2):=by simp [pick,qD]
  have h1:(pick oa).1=(1:Fin 2):=by simp [pick,nt,la.symm]
  have:(0:Fin 2)=1:=h0.symm.trans ((congrArg Prod.fst Hd).trans h1)
  exact absurd this (by decide)
lemma gp {s m u:ℕ} (lr ox:Finset (Fin s×Fin m)):
  ∑ α:aF s u,
   (((if α.2.1=0 then lr else ox).filter fun v=>v.1=α.1).image Prod.snd).card=
   u*(lr.card+ox.card):=by
 have rv:∀ (A:Finset (Fin s×Fin m)) (c:Fin s),
   ((A.filter fun v=>v.1=c).image Prod.snd).card=(A.filter fun v=>v.1=c).card:=by
  intro A c
  apply Finset.card_image_of_injOn
  intro a ha b hb hab
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
 have oQ:∀ A:Finset (Fin s×Fin m),
   ∑ c:Fin s,(A.filter fun v=>v.1=c).card=A.card:=by
  intro A
  have h:=Finset.sum_fiberwise_of_maps_to (s:=A) (t:=(Finset.univ:Finset (Fin s)))
   (g:=Prod.fst) (f:=fun _=>(1:ℕ)) (fun _ _=>Finset.mem_univ _)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at h; exact h
 simp_rw [rv]
 rw [Fintype.sum_prod_type]
 calc ∑ c:Fin s,∑ hr:Fin 2×Fin u,
       ((if hr.1=0 then lr else ox).filter fun v=>v.1=c).card
   =∑ c:Fin s,u*((lr.filter fun v=>v.1=c).card+
       (ox.filter fun v=>v.1=c).card):=by
       apply Finset.sum_congr rfl; intro c _
       rw [Fintype.sum_prod_type,Fin.sum_univ_two]
       simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
        ite_true,show (1:Fin 2)≠0 by decide,ite_false]
       ring
  _=u*(∑ c:Fin s,(lr.filter fun v=>v.1=c).card+
       ∑ c:Fin s,(ox.filter fun v=>v.1=c).card):=by
       rw [← Finset.mul_sum,Finset.sum_add_distrib]
  _=u*(lr.card+ox.card):=by rw [oQ lr,oQ ox]
lemma i3 (s : ℕ) (lam ρ : ℝ)
  (hs:0<s) (uw:0<lam) (nC:0<ρ) (AT:ρ<1):
  ∃ u:ℕ,0<u∧
   ∀ (m : ℕ), 2 ≤ lam * (m : ℝ) →
    ∀ (H':SimpleGraph (Fin s×Fin m)),
     aS H' (lam*(m:ℝ))→bZ H' (lam*(m:ℝ))→
     ∀ (W : aF s u → Finset (Fin m)),
      (∀ α,ρ*(m:ℝ)/2≤((W α).card:ℝ))→
      (ag.pi fun _:aF s u=>
        ag.uniform (Equiv.Perm (Fin m))).au
        (fun π=>¬ br H' W π)≤Real.exp (-(m:ℝ)):=by
 let _:=hs
 let u:ℕ:=max 1 ⌈(2*(s:ℝ)*Real.log 2+1)/(ρ*lam/2)⌉₊
 have IH:1≤u:=le_max_left _ _
 have qZ:0<ρ*lam/2:=by positivity
 have ub:2*(s:ℝ)*Real.log 2+1≤ρ*(u:ℝ)*lam/2:=by
  have h1:(2*(s:ℝ)*Real.log 2+1)/(ρ*lam/2)≤(u:ℝ):=
   (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have h2:=(div_le_iff₀ qZ).mp h1
  linarith
 refine ⟨u,IH,?_⟩
 intro m hm H' qQ nZ W hW
 have qA:(0:ℝ)<(m:ℝ):=by nlinarith
 have ma:0< m:=by exact_mod_cast qA
 let j:ℕ:=⌈lam*(m:ℝ)⌉₊
 have BU:lam*(m:ℝ)≤(j:ℝ):=Nat.le_ceil _
 let μ:=ag.pi fun _:aF s u=>ag.uniform (Equiv.Perm (Fin m))
 let wa:(aF s u→Equiv.Perm (Fin m))→Finset (Fin s×Fin m):=fun π=>
  Finset.univ.filter fun v=>∃ h:Fin 2,∀ r:Fin u,π (v.1,(h,r)) v.2∉W (v.1,(h,r))
 let lV:Finset (Fin s×Fin m)→Finset (Fin s×Fin m)→
   (aF s u→Equiv.Perm (Fin m))→Prop:=fun T lr π=>
  ∀ α:aF s u,
   ∀ x∈((if α.2.1=0 then lr else T \ lr).filter fun v=>v.1=α.1).image Prod.snd,
    π α x∈(W α)ᶜ
 have himp:∀ π,¬ br H' W π→
   ∃ T∈(Finset.univ:Finset (Fin s×Fin m)).powersetCard j,
    ∃ lr∈T.powerset,lV T lr π:=by
  intro π D7
  have B7:lam*(m:ℝ)≤((wa π).card:ℝ):=by
   by_contra l8; exact D7 (fv H' lam qQ nZ hm W π (lt_of_not_ge l8))
  have rJ:j≤(wa π).card:=Nat.ceil_le.mpr B7
  obtain ⟨T,oe,mZ⟩:=Finset.exists_subset_card_eq rJ
  let lr:Finset (Fin s×Fin m):=T.filter fun v=>
   ∀ r:Fin u,π (v.1,(0,r)) v.2∉W (v.1,(0,r))
  refine ⟨T,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,mZ⟩,
   lr,Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
  intro α x hx
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨Bt,x4⟩:=Finset.mem_filter.mp hv
  simp only [Finset.mem_compl]
  rcases α with ⟨m7,⟨b,mn⟩⟩
  dsimp only at Bt x4 ⊢
  subst x4
  fin_cases b
  ·simp only [Fin.zero_eta,ite_true,lr,Finset.mem_filter] at Bt
   exact Bt.2 mn
  ·simp only [Fin.mk_one,show (1:Fin 2)≠0 by decide,ite_false,
    Finset.mem_sdiff,lr,Finset.mem_filter] at Bt
   have EG:=(Finset.mem_filter.mp (oe Bt.1)).2
   obtain ⟨h,hh⟩:=EG
   fin_cases h
   ·exact absurd ⟨Bt.1,hh⟩ Bt.2
   ·exact hh mn
 have B4:∀ T∈(Finset.univ:Finset (Fin s×Fin m)).powersetCard j,
   ∀ lr∈T.powerset,μ.au (lV T lr)≤(1-ρ/2) ^ (u*j):=by
  intro T hT lr qr
  have yT:T.card=j:=(Finset.mem_powersetCard.mp hT).2
  have qs:lr⊆T:=Finset.mem_powerset.mp qr
  let Q:aF s u→Finset (Fin m):=fun α=>
   ((if α.2.1=0 then lr else T \ lr).filter fun v=>v.1=α.1).image Prod.snd
  have Dn:=bh
   (fun _:aF s u=>ag.uniform (Equiv.Perm (Fin m)))
   Finset.univ
   (fun α π=>∀ x∈Q α,π x∈(W α)ᶜ)
  have uU:μ.au (lV T lr)=
    ∏ α:aF s u,
     (ag.uniform (Equiv.Perm (Fin m))).au (fun π=>∀ x∈Q α,π x∈(W α)ᶜ):=by
   convert Dn using 1
   congr 1; funext π; simp [lV,Q]
  rw [uU]
  have BP:0≤1-ρ/2:=by linarith
  have n3:∀ S:Finset (aF s u),
    ∏ α∈S,(ag.uniform (Equiv.Perm (Fin m))).au
      (fun π=>∀ x∈Q α,π x∈(W α)ᶜ)≤
     (1-ρ/2) ^ (∑ α∈S,(Q α).card):=by
   intro S
   induction S using Finset.induction_on with
   | empty=>simp
   | @insert a S ha ih=>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,pow_add]
    have lL:(ag.uniform (Equiv.Perm (Fin m))).au
      (fun π=>∀ x∈Q a,π x∈(W a)ᶜ)≤(1-ρ/2) ^ (Q a).card:=by
     refine (fN ma (Q a) (W a)ᶜ).trans ?_
     apply pow_le_pow_left₀ (by positivity)
     have Gv:((W a)ᶜ).card=m-(W a).card:=by
      rw [Finset.card_compl,Fintype.card_fin]
     have Ci:(W a).card≤ m:=by simpa using Finset.card_le_univ (W a)
     rw [Gv,Nat.cast_sub Ci,div_le_iff₀ qA]
     linarith [hW a]
    exact mul_le_mul lL ih (Finset.prod_nonneg fun _ _=>ag.bD _ _)
     (pow_nonneg BP _)
  have zZ:∑ α:aF s u,(Q α).card=u*j:=by
   have:=gp (u:=u) lr (T \ lr)
   have sV:lr.card+(T \ lr).card=T.card:=by
    rw [Finset.card_sdiff_of_subset qs]
    have:=Finset.card_le_card qs; omega
   simpa [Q,sV,yT] using this
  simpa [zZ] using n3 Finset.univ
 have mr:μ.au (fun π=>¬ br H' W π)≤
   (Nat.choose (s*m) j:ℝ)*(2:ℝ) ^ j*(1-ρ/2) ^ (u*j):=by
  calc μ.au (fun π=>¬ br H' W π)
    ≤μ.au (fun π=>∃ T∈(Finset.univ:Finset (Fin s×Fin m)).powersetCard j,
        ∃ lr∈T.powerset,lV T lr π):=μ.aO himp
   _≤∑ T∈(Finset.univ:Finset (Fin s×Fin m)).powersetCard j,
        ∑ lr∈T.powerset,μ.au (lV T lr):=
        (ax μ _ _).trans
          (Finset.sum_le_sum fun T _=>ax μ _ _)
   _≤∑ T∈(Finset.univ:Finset (Fin s×Fin m)).powersetCard j,
        ∑ _T₀∈T.powerset,(1-ρ/2) ^ (u*j):=
        Finset.sum_le_sum fun T hT=>Finset.sum_le_sum fun lr qr=>B4 T hT lr qr
   _=∑ _T∈(Finset.univ:Finset (Fin s×Fin m)).powersetCard j,
        (2:ℝ) ^ j*(1-ρ/2) ^ (u*j):=by
        apply Finset.sum_congr rfl; intro T hT
        simp [Finset.sum_const,Finset.card_powerset,(Finset.mem_powersetCard.mp hT).2,
         nsmul_eq_mul]
   _ = (Nat.choose (s * m) j : ℝ) * (2 : ℝ) ^ j * (1 - ρ / 2) ^ (u * j) := by
        simp [Finset.sum_const,Finset.card_powersetCard,nsmul_eq_mul,mul_assoc]
 by_cases EO:j≤ s*m
 ·have yE:(Nat.choose (s*m) j:ℝ)≤(2:ℝ) ^ (s*m):=choose_le_two_pow (s*m) j
  have Lc:(2:ℝ) ^ j≤(2:ℝ) ^ (s*m):=pow_le_pow_right₀ (by norm_num) EO
  have uN:(1-ρ/2) ^ (u*j)≤Real.exp (-(ρ/2)*((u:ℝ)*(j:ℝ))):=by
   calc (1 - ρ / 2) ^ (u * j)
     ≤(Real.exp (-(ρ/2))) ^ (u*j):=
         pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg (ρ/2)) _
    _=Real.exp (-(ρ/2)*((u:ℝ)*(j:ℝ))):=by
         rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have zJ:(2:ℝ) ^ (s*m)*(2:ℝ) ^ (s*m)=
    Real.exp (2*(s:ℝ)*Real.log 2*(m:ℝ)):=by
   rw [← pow_add,← two_mul]
   conv_lhs=>rw [show (2:ℝ)=Real.exp (Real.log 2) from
    (Real.exp_log (by norm_num:(0:ℝ)<2)).symm,← Real.exp_nat_mul]
   push_cast; ring_nf
  have tv:(0:ℝ)≤ρ/2*(u:ℝ):=by positivity
  have o3:2*(s:ℝ)*Real.log 2*(m:ℝ)+-(ρ/2)*((u:ℝ)*(j:ℝ))≤
    -(m:ℝ):=by
   have h1:(ρ/2*(u:ℝ))*(lam*(m:ℝ))≤(ρ/2*(u:ℝ))*(j:ℝ):=
    mul_le_mul_of_nonneg_left BU tv
   nlinarith
  calc μ.au (fun π=>¬ br H' W π)
    ≤(2:ℝ) ^ (s*m)*(2:ℝ) ^ (s*m)*Real.exp (-(ρ/2)*((u:ℝ)*(j:ℝ))):=by
        refine mr.trans ?_
        exact mul_le_mul (mul_le_mul yE Lc (by positivity) (by positivity)) uN
         (pow_nonneg (by linarith) _) (by positivity)
   _=Real.exp (2*(s:ℝ)*Real.log 2*(m:ℝ)+-(ρ/2)*((u:ℝ)*(j:ℝ))):=by
        rw [zJ,← Real.exp_add]
   _≤Real.exp (-(m:ℝ)):=Real.exp_le_exp.mpr o3
 ·have hzero:Nat.choose (s*m) j=0:=Nat.choose_eq_zero_of_lt (lt_of_not_ge EO)
  rw [hzero] at mr
  simp only [Nat.cast_zero,zero_mul] at mr
  exact mr.trans (Real.exp_pos _).le
end aL
end
section
namespace aL
open scoped BigOperators
open jZ.bs.aI
lemma h8 (a b:ℕ):Nat.choose a b≤a ^ b:=by
 have h1:b.factorial*Nat.choose a b=a.descFactorial b:=
  (Nat.descFactorial_eq_factorial_mul_choose a b).symm
 have h2:a.descFactorial b≤a ^ b:=Nat.descFactorial_le_pow a b
 have h3:1≤b.factorial:=Nat.factorial_pos b
 nlinarith
lemma iD (a k:ℕ) (ha:2*k≤a):
  ((a:ℝ)/2) ^ k/(k.factorial:ℝ)≤(Nat.choose a k:ℝ):=by
 have m0:a ^ k≤2 ^ k*a.descFactorial k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
   have h1:=ih (by omega)
   rw [pow_succ,pow_succ,Nat.descFactorial_succ]
   have h2:a≤2*(a-k):=by omega
   calc a ^ k*a≤(2 ^ k*a.descFactorial k)*(2*(a-k)):=Nat.mul_le_mul h1 h2
    _=2 ^ k*2*((a-k)*a.descFactorial k):=by ring
 have JH:(a:ℝ) ^ k≤(2:ℝ) ^ k*(a.descFactorial k:ℝ):=by exact_mod_cast m0
 have Iq:(Nat.choose a k:ℝ)*(k.factorial:ℝ)=(a.descFactorial k:ℝ):=by
  exact_mod_cast (by rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose])
 have uL:(0:ℝ)<(k.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos k
 rw [div_le_iff₀ uL,Iq,div_pow,div_le_iff₀ (by positivity:(0:ℝ)<2 ^ k)]
 linarith
lemma gI {X:Type*} [Fintype X] [DecidableEq X]
  (p:ℝ) {a b:X} (hab:a≠b):
  af p (fun W=>a∈W∧b∈W)=p ^ 2:=by
 have h:=a6 (X:=X) p ({a,b}:Finset X)
 have hc:({a,b}:Finset X).card=2:=by simp [hab]
 rw [hc] at h
 convert h using 1
 congr 1; funext W; simp [Finset.insert_subset_iff]
lemma f4 {X:Type*} [Fintype X] [DecidableEq X]
  (p:ℝ) {a b c:X} (hab:a≠b) (Hq:b≠c) (BN:c≠a):
  af p (fun W=>a∈W∧b∈W∧c∈W)=p ^ 3:=by
 have h:=a6 (X:=X) p ({a,b,c}:Finset X)
 have hc:({a,b,c}:Finset X).card=3:=by simp [hab,Hq,BN.symm]
 rw [hc] at h
 convert h using 1
 congr 1; funext W; simp [Finset.insert_subset_iff]
lemma ct {Ω ι:Type*} [Fintype Ω]
  (μ:ag Ω) (S:Finset ι) (P:ι→Ω→Prop)
  [∀ ω,DecidablePred (fun i=>P i ω)]:
  μ.an (fun ω=>((S.filter fun i=>P i ω).card:ℝ))=
   ∑ i∈S,μ.au (P i):=by
 have h1:∀ ω,((S.filter fun i=>P i ω).card:ℝ)=
   ∑ i∈S,if P i ω then (1:ℝ) else 0:=by
  intro ω; simp [Finset.sum_boole]
 calc μ.an (fun ω=>((S.filter fun i=>P i ω).card:ℝ))
   =μ.an (fun ω=>∑ i∈S,if P i ω then (1:ℝ) else 0):=by
       unfold ag.an
       apply Finset.sum_congr rfl; intro ω _; congr 1
       exact (h1 ω).trans (by apply Finset.sum_congr rfl; intro i _; congr 1)
  _=∑ i∈S,μ.an (fun ω=>if P i ω then (1:ℝ) else 0):=
       dZ μ S _
  _=∑ i∈S,μ.au (P i):=by
       apply Finset.sum_congr rfl; intro i _
       rw [ag.bP]
       unfold ag.an
       apply Finset.sum_congr rfl; intro ω _; congr 1; dsimp only; congr 1
lemma bL (N k:ℕ) (hk:2≤k) {x y:Fin N} (l1:x≠y):
  (Finset.univ.filter fun e:{e:Finset (Fin N) // e.card=k}=>x∈e.1∧y∈e.1).card≤
    N ^ (k-2):=by
 have heq:(Finset.univ.filter fun e:{e:Finset (Fin N) // e.card=k}=>
    x∈e.1∧y∈e.1).card=
   ((Finset.univ.powersetCard k).filter fun e : Finset (Fin N) =>
     ({x,y}:Finset (Fin N))⊆e).card:=by
  refine Finset.card_bij (fun e _=>e.1) ?_ ?_ ?_
  ·intro e he
   simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,
    Finset.insert_subset_iff,Finset.singleton_subset_iff] at he ⊢
   exact ⟨⟨Finset.subset_univ _,e.2⟩,he⟩
  ·intro a _ b _ hab; exact Subtype.ext hab
  ·intro e he
   simp only [Finset.mem_filter,Finset.mem_powersetCard,
    Finset.insert_subset_iff,Finset.singleton_subset_iff] at he
   exact ⟨⟨e,he.1.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.2⟩,rfl⟩
 rw [heq,bT,Fintype.card_fin]
 have h2:({x,y}:Finset (Fin N)).card=2:=by simp [l1]
 rw [h2,if_pos hk]
 exact (h8 (N-2) (k-2)).trans (Nat.pow_le_pow_left (Nat.sub_le N 2) _)
lemma jt (N k:ℕ) (hk:2≤k):
  ((Finset.univ : Finset ({e : Finset (Fin N) // e.card = k} ×
     {e:Finset (Fin N) // e.card=k})).filter fun q=>
    q.1≠q.2∧2≤(q.1.1∩q.2.1).card).card≤N ^ (2*(k-1)):=by
 let X:={e:Finset (Fin N) // e.card=k}
 let mm:Fin N→Fin N→Finset X:=
  fun x y=>Finset.univ.filter fun e:X=>x∈e.1∧y∈e.1
 let box:Fin N×Fin N→Finset (X×X):=fun xy=>
  if xy.1≠xy.2 then mm xy.1 xy.2 ×ˢ mm xy.1 xy.2 else ∅
 have k8:((Finset.univ:Finset (X×X)).filter fun q=>
   q.1≠q.2∧2≤(q.1.1∩q.2.1).card)⊆Finset.univ.biUnion box:=by
  intro ⟨a,b⟩ h
  have h2:2≤(a.1∩b.1).card:=(Finset.mem_filter.mp h).2.2
  obtain ⟨x,hx,y,hy,l1⟩:=Finset.one_lt_card.mp (by omega:1<(a.1∩b.1).card)
  simp only [Finset.mem_inter] at hx hy
  refine Finset.mem_biUnion.mpr ⟨(x,y),Finset.mem_univ _,?_⟩
  dsimp only [box]
  rw [if_pos l1]
  exact Finset.mem_product.mpr
   ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.1,hy.1⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx.2,hy.2⟩⟩
 calc _≤(Finset.univ.biUnion box).card:=Finset.card_le_card k8
  _≤∑ xy:Fin N×Fin N,(box xy).card:=Finset.card_biUnion_le
  _≤∑ _xy:Fin N×Fin N,N ^ (k-2)*N ^ (k-2):=by
       apply Finset.sum_le_sum
       intro ⟨x,y⟩ _
       dsimp only [box]
       by_cases l1:x≠y
       ·rw [if_pos l1,Finset.card_product]
        have hc:=bL N k hk l1
        exact Nat.mul_le_mul hc hc
       ·rw [if_neg l1,Finset.card_empty]; exact Nat.zero_le _
  _=N ^ (2*(k-1)):=by
       simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        smul_eq_mul]
       rw [show N*N=N ^ 2 by ring,← pow_add,← pow_add]
       congr 1; omega
lemma jC (N k:ℕ) (hk:2≤k):
  ((Finset.univ : Finset ({e : Finset (Fin N) // e.card = k} ×
     {e:Finset (Fin N) // e.card=k}×
     {e:Finset (Fin N) // e.card=k})).filter fun t=>
    t.1≠t.2.1∧t.2.1≠t.2.2∧t.2.2≠t.1∧
    ∃ x y z:Fin N,x≠y∧y≠z∧z≠x∧
     x∈t.1.1∧y∈t.1.1∧y∈t.2.1.1∧z∈t.2.1.1∧
     z∈t.2.2.1∧x∈t.2.2.1).card≤N ^ (3*(k-1)):=by
 let X:={e:Finset (Fin N) // e.card=k}
 let mm:Fin N→Fin N→Finset X:=
  fun x y=>Finset.univ.filter fun e:X=>x∈e.1∧y∈e.1
 let box:Fin N×Fin N×Fin N→Finset (X×X×X):=fun u=>
  if u.1≠u.2.1∧u.2.1≠u.2.2∧u.2.2≠u.1 then
   mm u.1 u.2.1 ×ˢ (mm u.2.1 u.2.2 ×ˢ mm u.2.2 u.1)
  else ∅
 let nO:Finset (X×X×X):=Finset.univ.filter fun t=>
  t.1≠t.2.1∧t.2.1≠t.2.2∧t.2.2≠t.1∧
  ∃ x y z:Fin N,x≠y∧y≠z∧z≠x∧
   x∈t.1.1∧y∈t.1.1∧y∈t.2.1.1∧z∈t.2.1.1∧
   z∈t.2.2.1∧x∈t.2.2.1
 change nO.card≤_
 have k8:nO⊆Finset.univ.biUnion box:=by
  intro ⟨a,b,c⟩ h
  obtain ⟨_,_,_,x,y,z,l1,HT,ya,ML,KN,M0,GH,L6,tM⟩:=
   (Finset.mem_filter.mp h).2
  refine Finset.mem_biUnion.mpr ⟨(x,y,z),Finset.mem_univ _,?_⟩
  dsimp only [box]
  rw [if_pos ⟨l1,HT,ya⟩]
  exact Finset.mem_product.mpr
   ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ML,KN⟩,
    Finset.mem_product.mpr
     ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,M0,GH⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,L6,tM⟩⟩⟩
 calc nO.card≤(Finset.univ.biUnion box).card:=Finset.card_le_card k8
  _≤∑ u:Fin N×Fin N×Fin N,(box u).card:=Finset.card_biUnion_le
  _≤∑ _u:Fin N×Fin N×Fin N,N ^ (k-2)*(N ^ (k-2)*N ^ (k-2)):=by
       apply Finset.sum_le_sum
       intro ⟨x,y,z⟩ _
       dsimp only [box]
       by_cases tQ:x≠y∧y≠z∧z≠x
       ·rw [if_pos tQ,Finset.card_product,Finset.card_product]
        exact Nat.mul_le_mul (bL N k hk tQ.1)
         (Nat.mul_le_mul (bL N k hk tQ.2.1)
           (bL N k hk tQ.2.2))
       ·rw [if_neg tQ,Finset.card_empty]; exact Nat.zero_le _
  _=N ^ (3*(k-1)):=by
       simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
        smul_eq_mul]
       rw [show N*(N*N)=N ^ 3 by ring,← pow_add,← pow_add,← pow_add]
       congr 1; omega
lemma fT (N k:ℕ) (ρ D:ℝ)
  (hk:2≤k) (nC:0<ρ)
  (hD:D=32*(k.factorial:ℝ)/(ρ/4) ^ k)
  (yh:1≤N) (H9:D≤(N:ℝ))
  (Db:4*(k:ℝ)≤(N:ℝ)*ρ)
  (J2:3*(D ^ 2+D ^ 3)+1≤(N:ℝ)):
  ∃ E:Finset (Finset (Fin N)),cD N k ρ E:=by
 have rR:0<D:=by rw [hD]; positivity
 have ua:(0:ℝ)<(N:ℝ):=by exact_mod_cast yh
 have tU:(N:ℝ)≤(N:ℝ) ^ (k-1):=by
  calc (N:ℝ)=(N:ℝ) ^ 1:=(pow_one _).symm
   _≤(N:ℝ) ^ (k-1):=pow_le_pow_right₀ (by exact_mod_cast yh) (by omega)
 let p:ℝ:=D/(N:ℝ) ^ (k-1)
 have lq:0≤p:=by positivity
 have ly:p≤1:=(div_le_one (by positivity)).mpr (H9.trans tU)
 let X:={e:Finset (Fin N) // e.card=k}
 let μ:ag (Finset X):=aK p lq ly
 let od:Finset (X×X):=Finset.univ.filter fun q=>
  q.1≠q.2∧2≤(q.1.1∩q.2.1).card
 let nO:Finset (X×X×X):=Finset.univ.filter fun t=>
  t.1≠t.2.1∧t.2.1≠t.2.2∧t.2.2≠t.1∧
  ∃ x y z:Fin N,x≠y∧y≠z∧z≠x∧
   x∈t.1.1∧y∈t.1.1∧y∈t.2.1.1∧z∈t.2.1.1∧z∈t.2.2.1∧x∈t.2.2.1
 let mo:Finset (Finset (Fin N)):=Finset.univ.filter fun U=>
  ρ*(N:ℝ)/2≤(U.card:ℝ)
 let r2:Finset (Fin N)→Finset X:=fun U=>Finset.univ.filter fun e:X=>e.1⊆U
 let mM:Finset X→Prop:=fun W=>
  ∃ U∈mo,(W∩r2 U).card<16*N
 let os:Finset X→ℝ:=fun W=>((od.filter fun q=>q.1∈W∧q.2∈W).card:ℝ)
 let pY:Finset X→ℝ:=fun W=>
  ((nO.filter fun t=>t.1∈W∧t.2.1∈W∧t.2.2∈W).card:ℝ)
 let lK:Finset X→ℝ:=fun W=>os W+pY W
 have sS:μ.au mM≤2/5:=by
  have om:∀ U∈mo,
    μ.au (fun W=>(W∩r2 U).card<16*N)≤Real.exp (-4*(N:ℝ)):=by
   intro U hU
   have N3:ρ*(N:ℝ)/2≤(U.card:ℝ):=(Finset.mem_filter.mp hU).2
   have Ah:2*(k:ℝ)≤(U.card:ℝ):=by linarith
   have HK:2*k≤U.card:=by exact_mod_cast Ah
   have tn:(r2 U).card=Nat.choose U.card k:=by
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun e _=>e.1) ?_ ?_ ?_
    ·intro e he
     exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,e.2⟩
    ·intro a _ b _ hab; exact Subtype.ext hab
    ·intro e he
     have Ax:=Finset.mem_powersetCard.mp he
     exact ⟨⟨e,Ax.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ax.1⟩,rfl⟩
   have Jm:32*(N:ℝ)≤((r2 U).card:ℝ)*p:=by
    rw [tn]
    have yE:(ρ/4) ^ k*(N:ℝ) ^ k/(k.factorial:ℝ)≤(Nat.choose U.card k:ℝ):=by
     have h1:=iD U.card k HK
     have h2:(ρ/4)*(N:ℝ)≤(U.card:ℝ)/2:=by linarith
     calc (ρ / 4) ^ k * (N : ℝ) ^ k / (k.factorial : ℝ)
       =((ρ/4)*(N:ℝ)) ^ k/(k.factorial:ℝ):=by rw [mul_pow]
      _ ≤ ((U.card : ℝ) / 2) ^ k / (k.factorial : ℝ) :=
           div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 k) (by positivity)
      _≤(Nat.choose U.card k:ℝ):=h1
    have Nm:(N:ℝ) ^ k=(N:ℝ) ^ (k-1)*(N:ℝ):=by
     conv_lhs=>rw [show k=(k-1)+1 by omega,pow_succ]
    have heq:((ρ/4) ^ k*(N:ℝ) ^ k/(k.factorial:ℝ))*p=32*(N:ℝ):=by
     simp only [p,hD,Nm]
     have MN:(k.factorial:ℝ)≠0:=by positivity
     have M6:(ρ/4) ^ k≠0:=by positivity
     have Mz:(N:ℝ) ^ (k-1)≠0:=by positivity
     field_simp
    exact heq ▸ mul_le_mul_of_nonneg_right yE lq
   have vr:=cu (X:=X) lq ly (r2 U)
   calc μ.au (fun W=>(W∩r2 U).card<16*N)
     ≤af p (fun W=>
         ((W∩r2 U).card:ℝ)≤((r2 U).card:ℝ)*p/2):=by
         apply μ.aO
         intro W hW
         have Kh:((W∩r2 U).card:ℝ)<16*(N:ℝ):=by exact_mod_cast hW
         linarith
    _≤Real.exp (-(((r2 U).card:ℝ)*p)/8):=vr
    _≤Real.exp (-4*(N:ℝ)):=Real.exp_le_exp.mpr (by linarith)
  have mU:mo.card≤2 ^ N:=by
   calc mo.card≤(Finset.univ:Finset (Finset (Fin N))).card:=
         Finset.card_le_card (Finset.subset_univ _)
    _=2 ^ N:=by simp
  have mG:(2:ℝ)*Real.exp (-4)≤2/5:=by
   have LB:(5:ℝ)≤Real.exp 4:=by linarith [Real.add_one_le_exp (4:ℝ)]
   rw [Real.exp_neg,← div_eq_mul_inv]
   exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) LB
  calc μ.au mM
    ≤∑ U∈mo,μ.au (fun W=>(W∩r2 U).card<16*N):=
        ax μ mo _
   _≤∑ _U∈mo,Real.exp (-4*(N:ℝ)):=Finset.sum_le_sum om
   _=(mo.card:ℝ)*Real.exp (-4*(N:ℝ)):=by simp [nsmul_eq_mul]
   _ ≤ (2 : ℝ) ^ N * Real.exp (-4 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast mU) (Real.exp_pos _).le
   _ = ((2 : ℝ) * Real.exp (-4)) ^ N := by
        rw [mul_pow,← Real.exp_nat_mul]; congr 2; ring
   _≤(2/5:ℝ) ^ N:=pow_le_pow_left₀ (by positivity) mG N
   _≤(2/5:ℝ) ^ 1:=pow_le_pow_of_le_one (by norm_num) (by norm_num) yh
   _=2/5:=pow_one _
 have BO:μ.an os≤D ^ 2:=by
  have nE:=ct μ od (fun q W=>q.1∈W∧q.2∈W)
  have qC:od.card≤N ^ (2*(k-1)):=by
   convert jt N k hk
  calc μ.an os
    =∑ q∈od,μ.au (fun W=>q.1∈W∧q.2∈W):=by convert nE
   _=∑ _q∈od,p ^ 2:=by
        apply Finset.sum_congr rfl
        intro q hq
        exact gI p (Finset.mem_filter.mp hq).2.1
   _=(od.card:ℝ)*p ^ 2:=by simp [nsmul_eq_mul]
   _ ≤ ((N ^ (2 * (k - 1)) : ℕ) : ℝ) * p ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast qC) (by positivity)
   _=D ^ 2:=by
        simp only [p,Nat.cast_pow,div_pow,← pow_mul,mul_comm 2 (k-1)]
        have la:(N:ℝ) ^ ((k-1)*2)≠0:=by positivity
        field_simp
 have CF:μ.an pY≤D ^ 3:=by
  have nE:=ct μ nO
   (fun t W=>t.1∈W∧t.2.1∈W∧t.2.2∈W)
  have rx:nO.card≤N ^ (3*(k-1)):=by
   convert jC N k hk
  calc μ.an pY
    =∑ t∈nO,μ.au (fun W=>t.1∈W∧t.2.1∈W∧t.2.2∈W):=by convert nE
   _=∑ _t∈nO,p ^ 3:=by
        apply Finset.sum_congr rfl
        intro t ht
        have h:=(Finset.mem_filter.mp ht).2
        exact f4 p h.1 h.2.1 h.2.2.1
   _=(nO.card:ℝ)*p ^ 3:=by simp [nsmul_eq_mul]
   _ ≤ ((N ^ (3 * (k - 1)) : ℕ) : ℝ) * p ^ 3 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast rx) (by positivity)
   _=D ^ 3:=by
        simp only [p,Nat.cast_pow,div_pow,← pow_mul,mul_comm 3 (k-1)]
        have la:(N:ℝ) ^ ((k-1)*3)≠0:=by positivity
        field_simp
 have tA:μ.au (fun W=>(N:ℝ)≤lK W)≤1/2:=by
  have s8:∀ W,0≤lK W:=fun _=>by positivity
  have uR:μ.an lK≤D ^ 2+D ^ 3:=by
   have An:=μ.f1 os pY
   change μ.an (fun W=>os W+pY W)≤_
   rw [An]
   linarith
  calc μ.au (fun W=>(N:ℝ)≤lK W)
    ≤μ.an lK/(N:ℝ):=μ.cm lK s8 ua
   _≤(D ^ 2+D ^ 3)/(N:ℝ):=div_le_div_of_nonneg_right uR ua.le
   _≤1/2:=by rw [div_le_div_iff₀ ua (by norm_num)]; linarith
 have l8:μ.au (fun W=>mM W∨(N:ℝ)≤lK W)<1:=by
  calc μ.au (fun W=>mM W∨(N:ℝ)≤lK W)
    ≤μ.au mM+μ.au (fun W=>(N:ℝ)≤lK W):=μ.e9 _ _
   _≤2/5+1/2:=add_le_add sS tA
   _<1:=by norm_num
 obtain ⟨W,hW⟩:=aT μ l8
 push Not at hW
 rcases hW with ⟨yd,CR⟩
 let nf:=od.filter fun q=>q.1∈W∧q.2∈W
 let oU:=nO.filter fun t=>t.1∈W∧t.2.1∈W∧t.2.2∈W
 let EL:Finset X:=nf.image Prod.fst∪oU.image Prod.fst
 have BE:EL.card≤N:=by
  have zG:((nf.card+oU.card:ℕ):ℝ)<(N:ℝ):=by
   push_cast; exact CR
  have xk:nf.card+oU.card<N:=by exact_mod_cast zG
  calc EL.card≤(nf.image Prod.fst).card+(oU.image Prod.fst).card:=
        Finset.card_union_le _ _
   _≤nf.card+oU.card:=add_le_add Finset.card_image_le Finset.card_image_le
   _≤N:=xk.le
 let W':Finset X:=W \ EL
 let E:Finset (Finset (Fin N)):=W'.image Subtype.val
 refine ⟨E,?_,?_,?_,?_⟩
 ·intro e he
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp he
  exact a.2
 ·intro e he f hf Ef
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hf
  have hab:a≠b:=fun h=>Ef (congrArg Subtype.val h)
  by_contra h2
  have mg:(a,b)∈nf:=Finset.mem_filter.mpr
   ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,by dsimp only; omega⟩,
    (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp hb).1⟩
  exact (Finset.mem_sdiff.mp ha).2
   (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(a,b),mg,rfl⟩))
 ·rintro ⟨e,he,f,hf,g,hg,Ef,wD,rJ,x,y,z,l1,HT,ya,
   mP,oq,BI,F1,F0,FV⟩
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp he
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hf
  obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hg
  have hab:a≠b:=fun h=>Ef (congrArg Subtype.val h)
  have Hq:b≠c:=fun h=>wD (congrArg Subtype.val h)
  have BN:c≠a:=fun h=>rJ (congrArg Subtype.val h)
  have mg:(a,b,c)∈oU:=Finset.mem_filter.mpr
   ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab,Hq,BN,
     x,y,z,l1,HT,ya,mP,oq,BI,F1,F0,FV⟩,
    (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp hb).1,(Finset.mem_sdiff.mp hc).1⟩
  exact (Finset.mem_sdiff.mp ha).2
   (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b,c),mg,rfl⟩))
 ·intro U hU
  have Dl:U∈mo:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩
  have F2:16*N≤(W∩r2 U).card:=by
   by_contra Jj
   exact yd ⟨U,Dl,by omega⟩
  have k8:W∩r2 U⊆(W'.filter fun a=>a.1⊆U)∪EL:=by
   intro a ha
   by_cases I9:a∈EL
   ·exact Finset.mem_union_right _ I9
   ·simp only [Finset.mem_inter,r2,Finset.mem_filter,Finset.mem_univ,true_and] at ha
    exact Finset.mem_union_left _
     (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha.1,I9⟩,ha.2⟩)
  have NC:15*N≤(W'.filter fun a=>a.1⊆U).card:=by
   have hc:=(Finset.card_le_card k8).trans (Finset.card_union_le _ _)
   omega
  have heq:(E.filter fun e=>e⊆U).card=(W'.filter fun a=>a.1⊆U).card:=by
   symm
   refine Finset.card_bij (fun a _=>a.1) ?_ ?_ ?_
   ·intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_image_of_mem Subtype.val ha.1,ha.2⟩
   ·intro a _ b _ hab; exact Subtype.ext hab
   ·intro e he
    simp only [Finset.mem_filter,E,Finset.mem_image] at he
    obtain ⟨⟨a,ha,rfl⟩,MR⟩:=he
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,MR⟩,rfl⟩
  omega
lemma jI (k:ℕ) (ρ:ℝ) (hk:2≤k) (nC:0<ρ) (_hρ1:ρ<1):
  ∃ (N:ℕ) (E:Finset (Finset (Fin N))),0<N∧cD N k ρ E:=by
 let D:ℝ:=32*(k.factorial:ℝ)/(ρ/4) ^ k
 let N:ℕ:=max 1 (max ⌈D⌉₊ (max ⌈4*(k:ℝ)/ρ⌉₊ ⌈3*(D ^ 2+D ^ 3)+1⌉₊))
 have yh:1≤N:=le_max_left _ _
 have H9:D≤(N:ℝ):=(Nat.le_ceil D).trans
  (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
 have Db:4*(k:ℝ)≤(N:ℝ)*ρ:=(div_le_iff₀ nC).mp <|
  (Nat.le_ceil _).trans (Nat.cast_le.mpr
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
 have J2:3*(D ^ 2+D ^ 3)+1≤(N:ℝ):=(Nat.le_ceil _).trans
  (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
 obtain ⟨E,hE⟩:=fT N k ρ D hk nC rfl yh H9 Db J2
 exact ⟨N,E,yh,hE⟩
end aL
end
section
namespace aL
open Filter
open scoped BigOperators
open jZ.bs.aI
noncomputable section
def bY {ι : Type*} {N m : ℕ}
  (E:Finset (Finset (Fin N)))
  (role:∀ e:{e // e∈E},ι ≃ {p // p∈e.1})
  (L:SimpleGraph (ι×Fin m))
  (π:∀ _e:{e // e∈E},ι→Equiv.Perm (Fin m)):
  SimpleGraph (Fin N×Fin m) where
 Adj u v:=
  u.1≠v.1∧
  ((¬ ∃ e ∈ E, u.1 ∈ e ∧ v.1 ∈ e) ∨
    ∃ (e:{e // e∈E}) (hu:u.1∈e.1) (hv:v.1∈e.1),
     L.Adj ((role e).symm ⟨u.1,hu⟩,(π e ((role e).symm ⟨u.1,hu⟩)).symm u.2)
        ((role e).symm ⟨v.1,hv⟩,(π e ((role e).symm ⟨v.1,hv⟩)).symm v.2))
 symm:=⟨by
  intro u v ⟨la,h⟩
  refine ⟨la.symm,h.elim (fun xf=>Or.inl fun ⟨e,he,hv,hu⟩=>xf ⟨e,he,hu,hv⟩) ?_⟩
  rintro ⟨e,hu,hv,k3⟩
  exact Or.inr ⟨e,hv,hu,k3.symm⟩⟩
 loopless:=⟨fun _ ⟨la,_⟩=>la rfl⟩
def bl {ι:Type*} {N m:ℕ}
  {E:Finset (Finset (Fin N))}
  (role:∀ e:{e // e∈E},ι ≃ {p // p∈e.1})
  (π:∀ _e:{e // e∈E},ι→Equiv.Perm (Fin m))
  (e:{e // e∈E}):(ι×Fin m) ↪ (Fin N×Fin m) where
 toFun a:=((role e a.1).1,π e a.1 a.2)
 inj':=by
  rintro ⟨n9,x₁⟩ ⟨oP,lf⟩ h
  have yq:n9=oP:=(role e).injective (Subtype.ext (congrArg Prod.fst h))
  subst yq
  exact Prod.ext rfl ((π e n9).injective (by simpa using congrArg Prod.snd h))
@[simp] lemma ks {ι : Type*} {N m : ℕ}
  {E:Finset (Finset (Fin N))}
  (role:∀ e:{e // e∈E},ι ≃ {p // p∈e.1})
  (π:∀ _e:{e // e∈E},ι→Equiv.Perm (Fin m))
  (e:{e // e∈E}) (a:ι×Fin m):
  bl role π e a=((role e a.1).1,π e a.1 a.2):=rfl
lemma bz {ι:Type*} {N m:ℕ}
  {E:Finset (Finset (Fin N))}
  (nE:∀ e∈E,∀ f∈E,e≠f→(e∩f).card≤1)
  (role:∀ e:{e // e∈E},ι ≃ {p // p∈e.1})
  (L:SimpleGraph (ι×Fin m))
  (mT:∀ α x y,¬ L.Adj (α,x) (α,y))
  (π:∀ _e:{e // e∈E},ι→Equiv.Perm (Fin m))
  (e:{e // e∈E}) (a b:ι×Fin m):
  (bY E role L π).Adj (bl role π e a) (bl role π e b)↔L.Adj a b:=by
 by_cases yq:a.1=b.1
 ·rcases a with ⟨α,x⟩; rcases b with ⟨β,y⟩
  dsimp only at yq; subst yq
  constructor
  ·rintro ⟨la,_⟩; exact absurd rfl la
  ·intro h; exact absurd h (mT α x y)
 ·have la:(role e a.1).1≠(role e b.1).1:=
   fun h=>yq ((role e).injective (Subtype.ext h))
  have ha:(role e a.1).1∈e.1:=(role e a.1).2
  have hb:(role e b.1).1∈e.1:=(role e b.1).2
  constructor
  ·rintro ⟨_,xf | ⟨e',vE,lR,k3⟩⟩
   ·exact absurd ⟨e.1,e.2,ha,hb⟩ xf
   ·have AV:e'=e:=Subtype.ext (da E nE e'.2 e.2 la vE lR ha hb)
    subst AV
    simpa using k3
  ·intro k3
   refine ⟨la,Or.inr ⟨e,ha,hb,?_⟩⟩
   simpa using k3
lemma cR {ι:Type*} {N m k:ℕ} {ρ:ℝ}
  {E:Finset (Finset (Fin N))} (hE:cD N k ρ E)
  (role:∀ e:{e // e∈E},ι ≃ {p // p∈e.1})
  (L:SimpleGraph (ι×Fin m))
  (π:∀ _e:{e // e∈E},ι→Equiv.Perm (Fin m))
  (I:Finset (Fin N×Fin m)) (hI:Indep (bY E role L π) I)
  (hs:2≤(I.image Prod.fst).card):
  ∃! e:Finset (Fin N),e∈E∧I.image Prod.fst⊆e:=by
 refine gA E hE (I.image Prod.fst) hs ?_
 intro p hp q hq hpq
 obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
 obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hq
 by_contra xf
 exact hI u hu v hv ⟨hpq,Or.inl xf⟩
lemma fO {ι:Type*} [Fintype ι] {N m k:ℕ} {ρ r:ℝ}
  (hN:0<N) (hm:0< m)
  {E:Finset (Finset (Fin N))} (hE:cD N k ρ E)
  (role:∀ e:{e // e∈E},ι ≃ {p // p∈e.1})
  (L:SimpleGraph (ι×Fin m))
  (mT:∀ α x y,¬ L.Adj (α,x) (α,y))
  (LP:aS L r) (wA:r≤(m:ℝ))
  (π:∀ _e:{e // e∈E},ι→Equiv.Perm (Fin m)):
  aS (bY E role L π) r:=by
 intro I hI
 let S:=I.image Prod.fst
 by_cases hs:2≤S.card
 ·obtain ⟨IQ,⟨Ct,k8⟩,_⟩:=cR hE role L π I hI.1 hs
  let e:{e // e∈E}:=⟨IQ,Ct⟩
  let I₀:Finset (ι×Fin m):=Finset.univ.filter fun a=>bl role π e a∈I
  have lx:I₀.card=I.card:=by
   refine Finset.card_bij (fun a _=>bl role π e a) ?_ ?_ ?_
   ·intro a ha; exact (Finset.mem_filter.mp ha).2
   ·intro a _ b _ hab; exact (bl role π e).injective hab
   ·intro v hv
    have y7:v.1∈e.1:=k8 (Finset.mem_image_of_mem Prod.fst hv)
    let α:=(role e).symm ⟨v.1,y7⟩
    let x:=(π e α).symm v.2
    have heq:bl role π e (α,x)=v:=Prod.ext (by simp [α]) (by simp [x])
    exact ⟨(α,x),Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq ▸ hv⟩,heq⟩
  have m3:eM L I₀:=by
   refine ⟨?_,?_⟩
   ·intro a ha b hb hab
    exact hI.1 _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
     ((bz hE.2.1 role L mT π e a b).mpr hab)
   ·intro a ha
    have hv:bl role π e a∉I:=
     fun h=>ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨u,hu,L0⟩:=hI.2 _ hv
    have Dk:u.1∈e.1:=k8 (Finset.mem_image_of_mem Prod.fst hu)
    let α:=(role e).symm ⟨u.1,Dk⟩
    let x:=(π e α).symm u.2
    have heq:bl role π e (α,x)=u:=Prod.ext (by simp [α]) (by simp [x])
    refine ⟨(α,x),Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq ▸ hu⟩,?_⟩
    exact (bz hE.2.1 role L mT π e (α,x) a).mp (heq.symm ▸ L0)
  rw [← lx]; exact LP I₀ m3
 ·by_cases HV:S.card=0
  ·exfalso
   have rN:I=∅:=Finset.card_eq_zero.mp (by
    have:=Finset.card_eq_zero.mp HV
    simpa [S] using this)
   obtain ⟨u,hu,_⟩:=hI.2 (⟨0,hN⟩,⟨0,hm⟩) (by simp [rN])
   simp [rN] at hu
  ·have FE:S.card=1:=by omega
   obtain ⟨p,hp⟩:=Finset.card_eq_one.mp FE
   have mg:∀ x:Fin m,(p,x)∈I:=by
    intro x
    apply e6 hI
    intro u hu k3
    have K6:u.1=p:=by
     have:u.1∈S:=Finset.mem_image_of_mem Prod.fst hu
     simpa [hp] using this
    exact k3.1 K6
   have k8:(Finset.univ:Finset (Fin m)).map ⟨fun x=>(p,x),fun _ _ h=>
     congrArg Prod.snd h⟩⊆I:=by
    intro v hv
    obtain ⟨x,_,rfl⟩:=Finset.mem_map.mp hv
    exact mg x
   have hc:m≤I.card:=by
    simpa [Finset.card_map] using Finset.card_le_card k8
   exact wA.trans (by exact_mod_cast hc)
lemma gM {ι:Type*} {N m k:ℕ} {ρ:ℝ}
  {E:Finset (Finset (Fin N))} (hE:cD N k ρ E)
  (role:∀ e:{e // e∈E},ι ≃ {p // p∈e.1})
  (L:SimpleGraph (ι×Fin m))
  (mT:∀ α x y,¬ L.Adj (α,x) (α,y))
  (π:∀ _e:{e // e∈E},ι→Equiv.Perm (Fin m))
  (e:{e // e∈E}) (I₀:Finset (ι×Fin m)) (m3:eM L I₀)
  (xX:∃ a∈I₀,∃ b∈I₀,a.1≠b.1):
  eM (bY E role L π) (I₀.map (bl role π e)):=by
 refine ⟨?_,?_⟩
 ·intro u hu v hv lC
  obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hv
  exact m3.1 a ha b hb ((bz hE.2.1 role L mT π e a b).mp lC)
 ·rintro ⟨q,y⟩ Lz
  by_cases Ke:q∈e.1
  ·let α:=(role e).symm ⟨q,Ke⟩
   let x:=(π e α).symm y
   have heq:bl role π e (α,x)=(q,y):=Prod.ext (by simp [α]) (by simp [x])
   have hnot:(α,x)∉I₀:=fun h=>Lz (heq ▸ Finset.mem_map_of_mem _ h)
   obtain ⟨w,hw,LY⟩:=m3.2 (α,x) hnot
   exact ⟨bl role π e w,Finset.mem_map_of_mem _ hw,
    heq ▸ (bz hE.2.1 role L mT π e w (α,x)).mpr LY⟩
  ·by_contra xf
   push Not at xf
   have Bn:Indep (bY E role L π) (insert (q,y) (I₀.map (bl role π e))):=by
    intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl | m8
    ·rcases Finset.mem_insert.mp hv with rfl | mB
     ·exact (bY E role L π).loopless.irrefl _
     ·exact fun k3=>xf v mB k3.symm
    ·rcases Finset.mem_insert.mp hv with rfl | mB
     ·exact xf u m8
     ·obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp m8
      obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp mB
      exact fun k3=>m3.1 a ha b hb
       ((bz hE.2.1 role L mT π e a b).mp k3)
   obtain ⟨a,ha,b,hb,hab⟩:=xX
   let pa:=(role e a.1).1
   let pb:=(role e b.1).1
   have Fh:pa≠pb:=fun h=>hab ((role e).injective (Subtype.ext h))
   have sC:pa∈(insert (q,y) (I₀.map (bl role π e))).image Prod.fst:=
    Finset.mem_image.mpr ⟨bl role π e a,
     Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ha),rfl⟩
   have sb:pb∈(insert (q,y) (I₀.map (bl role π e))).image Prod.fst:=
    Finset.mem_image.mpr ⟨bl role π e b,
     Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hb),rfl⟩
   have AL:2≤((insert (q,y) (I₀.map (bl role π e))).image Prod.fst).card:=
    Finset.one_lt_card.mpr ⟨pa,sC,pb,sb,Fh⟩
   obtain ⟨e',⟨Ax,k8⟩,_⟩:=cR hE role L π _ Bn AL
   have AV:e'=e.1:=da E hE.2.1 Ax e.2 Fh
    (k8 sC) (k8 sb) (role e a.1).2 (role e b.1).2
   have z6:q∈(insert (q,y) (I₀.map (bl role π e))).image Prod.fst:=
    Finset.mem_image.mpr ⟨(q,y),Finset.mem_insert_self _ _,rfl⟩
   exact Ke (AV ▸ k8 z6)
lemma g3 {N m:ℕ} (hm:0< m) (ρ:ℝ) (nC:0<ρ)
  (W:Finset (Fin N×Fin m)) (hW:ρ*((N*m:ℕ):ℝ)≤(W.card:ℝ)):
  ρ*(N:ℝ)/2≤
   ((Finset.univ.filter fun p : Fin N =>
     ρ*(m:ℝ)/2≤(((W.filter fun v=>v.1=p).image Prod.snd).card:ℝ)).card:ℝ):=by
 let _:=nC
 let slice:Fin N→Finset (Fin m):=fun p=>(W.filter fun v=>v.1=p).image Prod.snd
 have hsum:∑ p:Fin N,(slice p).card=W.card:=by
  have lx:∀ p:Fin N,(slice p).card=(W.filter fun v=>v.1=p).card:=by
   intro p; apply Finset.card_image_of_injOn
   intro a ha b hb hab
   exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab
  simp_rw [lx]
  have h:=Finset.sum_fiberwise_of_maps_to (s:=W) (t:=(Finset.univ:Finset (Fin N)))
   (g:=Prod.fst) (f:=fun _=>(1:ℕ)) (fun _ _=>Finset.mem_univ _)
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at h; exact h
 let mR:Finset (Fin N):=Finset.univ.filter fun p=>ρ*(m:ℝ)/2≤((slice p).card:ℝ)
 by_contra l8
 push Not at l8
 have ma:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 have h1:∑ p∈mR,((slice p).card:ℝ)≤(mR.card:ℝ)*(m:ℝ):=by
  calc ∑ p∈mR,((slice p).card:ℝ)
    ≤∑ _p∈mR,(m:ℝ):=Finset.sum_le_sum fun p _=>by
        exact_mod_cast (by simpa using Finset.card_le_univ (slice p))
   _=(mR.card:ℝ)*(m:ℝ):=by simp [nsmul_eq_mul]
 have h2:∑ p∈mRᶜ,((slice p).card:ℝ)≤(N:ℝ)*(ρ*(m:ℝ)/2):=by
  have hc:mRᶜ.card≤N:=by simpa using Finset.card_le_univ mRᶜ
  calc ∑ p∈mRᶜ,((slice p).card:ℝ)
    ≤∑ _p∈mRᶜ,(ρ*(m:ℝ)/2):=Finset.sum_le_sum fun p hp=>by
        have Ja:p∉mR:=Finset.mem_compl.mp hp
        simp only [mR,Finset.mem_filter,Finset.mem_univ,true_and,not_le] at Ja
        exact Ja.le
   _=(mRᶜ.card:ℝ)*(ρ*(m:ℝ)/2):=by simp [nsmul_eq_mul]
   _ ≤ (N : ℝ) * (ρ * (m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
 have l9:(W.card:ℝ)=∑ p∈mR,((slice p).card:ℝ)+
   ∑ p∈mRᶜ,((slice p).card:ℝ):=by
  rw [← hsum,Nat.cast_sum,Finset.sum_add_sum_compl]
 have sI:(mR.card:ℝ)*(m:ℝ)<(ρ*(N:ℝ)/2)*(m:ℝ):=
  mul_lt_mul_of_pos_right l8 ma
 push_cast at hW
 linarith
lemma iC {s m N u k:ℕ} {lam ρ:ℝ}
  (hN:0<N) (hm:0< m) (hu:0<u) (nC:0<ρ) (yD:lam<1)
  (H':SimpleGraph (Fin s×Fin m))
  (l4:∀ c x y,¬ H'.Adj (c,x) (c,y))
  (qQ:aS H' (lam*(m:ℝ)))
  (q3:∀ W:aF s u→Finset (Fin m),
    (∀ α,ρ*(m:ℝ)/2≤((W α).card:ℝ))→
    (ag.pi fun _:aF s u=>ag.uniform (Equiv.Perm (Fin m))).au
      (fun π=>¬ br H' W π)≤Real.exp (-(m:ℝ)))
  (E:Finset (Finset (Fin N))) (hE:cD N k ρ E)
  (hk:Fintype.card (aF s u)=k):
  ∃ G:SimpleGraph (Fin (N*m)),
   aS G (lam*(m:ℝ))∧cw G ((1-ρ)*((N*m:ℕ):ℝ)):=by
 have vX:∀ e:{e // e∈E},Nonempty (aF s u ≃ {p // p∈e.1}):=by
  intro e
  apply Fintype.card_eq.mp
  rw [hk,Fintype.card_coe,hE.1 e.1 e.2]
 let role:∀ e:{e // e∈E},aF s u ≃ {p // p∈e.1}:=
  fun e=>Classical.choice (vX e)
 let L:=c9 u H'
 have mT:∀ α x y,¬ L.Adj (α,x) (α,y):=fe H' l4
 have DX:aS L (lam*(m:ℝ)):=gd H' hu qQ
 have wA:lam*(m:ℝ)≤(m:ℝ):=by
  have:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
  nlinarith
 let C8:=ag.pi fun _:aF s u=>ag.uniform (Equiv.Perm (Fin m))
 let μ:=ag.pi fun _:{e // e∈E}=>C8
 let mb:Finset (Finset (Fin N×Fin m)):=Finset.univ.filter fun W=>
  ρ*((N*m:ℕ):ℝ)≤(W.card:ℝ)
 let pD:Finset (Fin N×Fin m)→_→Prop:=fun W π=>
  ¬ ∃ I:Finset (Fin N×Fin m),eM (bY E role L π) I∧I⊆W
 have om:∀ W∈mb,μ.au (pD W)≤Real.exp (-2*((N*m:ℕ):ℝ)):=by
  intro W vt
  have hW:=(Finset.mem_filter.mp vt).2
  let slice:Fin N→Finset (Fin m):=fun p=>(W.filter fun v=>v.1=p).image Prod.snd
  let lu:Finset (Fin N):=Finset.univ.filter fun p=>ρ*(m:ℝ)/2≤((slice p).card:ℝ)
  have LR:ρ*(N:ℝ)/2≤(lu.card:ℝ):=g3 hm ρ nC W hW
  let mx:Finset {e // e∈E}:=Finset.univ.filter fun e=>e.1⊆lu
  have vV:2*N≤ mx.card:=by
   have ON:=hE.2.2.2 lu LR
   have heq:mx.card=(E.filter fun e=>e⊆lu).card:=by
    refine Finset.card_bij (fun e _=>e.1) ?_ ?_ ?_
    ·intro e he; exact Finset.mem_filter.mpr ⟨e.2,(Finset.mem_filter.mp he).2⟩
    ·intro a _ b _ hab; exact Subtype.ext hab
    ·intro e he
     have Ax:=Finset.mem_filter.mp he
     exact ⟨⟨e,Ax.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ax.2⟩,rfl⟩
   omega
  let We:{e // e∈E}→aF s u→Finset (Fin m):=fun e α=>slice (role e α).1
  have himp:∀ π,pD W π→∀ e∈mx,¬ br H' (We e) (π e):=by
   intro π pS e he Fe
   apply pS
   obtain ⟨I₀,m3,A6,xX⟩:=Fe
   refine ⟨I₀.map (bl role π e),gM hE role L mT π e I₀ m3 xX,?_⟩
   intro v hv
   obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hv
   have mg:π e a.1 a.2∈slice (role e a.1).1:=A6 a ha
   obtain ⟨w,hw,MK⟩:=Finset.mem_image.mp mg
   obtain ⟨MO,GX⟩:=Finset.mem_filter.mp hw
   have nV:w=bl role π e a:=Prod.ext GX MK
   exact nV ▸ MO
  have Dn:=bh (fun _:{e // e∈E}=>C8) mx
   (fun e AX=>¬ br H' (We e) AX)
  have n3:∀ S:Finset {e // e∈E},S⊆mx→
    ∏ e∈S,C8.au (fun AX=>¬ br H' (We e) AX)≤
     (Real.exp (-(m:ℝ))) ^ S.card:=by
   intro S hS
   induction S using Finset.induction_on with
   | empty=>simp
   | @insert a S ha ih=>
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ']
    have Ep:a∈mx:=hS (Finset.mem_insert_self a S)
    have lL:C8.au (fun AX=>¬ br H' (We a) AX)≤Real.exp (-(m:ℝ)):=by
     apply q3 (We a)
     intro α
     have DG:(role a α).1∈lu:=(Finset.mem_filter.mp Ep).2 (role a α).2
     exact (Finset.mem_filter.mp DG).2
    exact mul_le_mul lL (ih (fun x hx=>hS (Finset.mem_insert_of_mem hx)))
     (Finset.prod_nonneg fun _ _=>ag.bD _ _) (Real.exp_pos _).le
  calc μ.au (pD W)
    ≤μ.au (fun π=>∀ e∈mx,¬ br H' (We e) (π e)):=μ.aO himp
   _=∏ e∈mx,C8.au (fun AX=>¬ br H' (We e) AX):=by convert Dn
   _≤(Real.exp (-(m:ℝ))) ^ mx.card:=n3 mx subset_rfl
   _=Real.exp (-((mx.card:ℝ)*(m:ℝ))):=by
        rw [← Real.exp_nat_mul]; congr 1; ring
   _≤Real.exp (-2*((N*m:ℕ):ℝ)):=by
        apply Real.exp_le_exp.mpr
        have Mx:2*(N:ℝ)≤(mx.card:ℝ):=by exact_mod_cast vV
        push_cast
        have:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
        nlinarith
 have mU:mb.card≤2 ^ (N*m):=by
  calc mb.card≤(Finset.univ:Finset (Finset (Fin N×Fin m))).card:=
        Finset.card_le_card (Finset.subset_univ _)
   _=2 ^ (N*m):=by simp
 have mG:(2:ℝ)*Real.exp (-2)≤2/3:=by
  have EJ:(3:ℝ)≤Real.exp 2:=by linarith [Real.add_one_le_exp (2:ℝ)]
  rw [Real.exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) EJ
 have l8:μ.au (fun π=>∃ W∈mb,pD W π)<1:=by
  calc μ.au (fun π=>∃ W∈mb,pD W π)
    ≤∑ W∈mb,μ.au (pD W):=ax μ mb pD
   _≤∑ _W∈mb,Real.exp (-2*((N*m:ℕ):ℝ)):=Finset.sum_le_sum om
   _=(mb.card:ℝ)*Real.exp (-2*((N*m:ℕ):ℝ)):=by simp [nsmul_eq_mul]
   _ ≤ (2 : ℝ) ^ (N * m) * Real.exp (-2 * ((N * m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast mU) (Real.exp_pos _).le
   _ = ((2 : ℝ) * Real.exp (-2)) ^ (N * m) := by
        rw [mul_pow,← Real.exp_nat_mul]; congr 2; ring
   _≤(2/3:ℝ) ^ (N*m):=pow_le_pow_left₀ (by positivity) mG (N*m)
   _≤(2/3:ℝ) ^ 1:=pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_pos hN hm)
   _<1:=by norm_num
 obtain ⟨π,hπ⟩:=aT μ l8
 let nT:Fin (N*m) ≃ Fin N×Fin m:=finProdFinEquiv.symm
 let nB:=bY E role L π
 let G:SimpleGraph (Fin (N*m)):=
  { Adj := fun a b => nB.Adj (nT a) (nT b)
    symm:=⟨fun _ _ h=>h.symm⟩
    loopless:=⟨fun a h=>nB.loopless.irrefl (nT a) h⟩ }
 refine ⟨G,?_,?_⟩
 ·intro I hI
  have zN:eM nB (I.map nT.toEmbedding):=(bw G nT nB (fun _ _=>Iff.rfl) I).mp hI
  have hle:=fO hN hm hE role L mT DX wA π _ zN
  rwa [Finset.card_map] at hle
 ·intro T hT
  by_contra hle
  push Not at hle
  let T':Finset (Fin N×Fin m):=T.map nT.toEmbedding
  have Iv:T'.card=T.card:=Finset.card_map _
  let W:=T'ᶜ
  have Ow:(W.card:ℝ)=((N*m:ℕ):ℝ)-(T.card:ℝ):=by
   have h1:W.card=N*m-T.card:=by
    simp only [W,Finset.card_compl,Fintype.card_prod,Fintype.card_fin,Iv]
   have h2:T.card≤N*m:=by simpa using Finset.card_le_univ T
   rw [h1,Nat.cast_sub h2]
  have vt:W∈mb:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
  have sG:¬ pD W π:=fun hb=>hπ ⟨W,vt,hb⟩
  simp only [pD,not_not] at sG
  obtain ⟨I',zN,G4⟩:=sG
  let I:Finset (Fin (N*m)):=I'.map nT.symm.toEmbedding
  have Cc:I.map nT.toEmbedding=I':=by ext v; simp [I]
  have hI:eM G I:=(bw G nT nB (fun _ _=>Iff.rfl) I).mpr (Cc ▸ zN)
  obtain ⟨x,G1,sN⟩:=hT I hI
  have HL:nT x∈I':=Cc ▸ Finset.mem_map_of_mem _ G1
  have B5:nT x∈T'ᶜ:=G4 HL
  exact (Finset.mem_compl.mp B5) (Finset.mem_map_of_mem _ sN)
lemma gj
  (z5:∀ c:ℝ,0<c→c<1→
    ∃ (δ:ℝ) (s:ℕ),0<δ∧0<s∧
     ∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
      bg G s∧aS G (c*(n:ℝ))∧bZ G (δ*(n:ℝ))):
  ∀ c:ℝ,0<c→c<1→
   ∃ ε:ℝ,0<ε∧∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
    aS G (ε*(n:ℝ))∧aS G 2∧cw G ((1-c)*(n:ℝ)):=by
 obtain ⟨lam,s,uw,yD,hs,zV⟩:=iY z5
 obtain ⟨Cm,EX⟩:=Filter.eventually_atTop.mp zV
 intro c hc xw
 let ρ:ℝ:=c/2
 have nC:0<ρ:=by positivity
 have AT:ρ<1:=by dsimp only [ρ]; linarith
 obtain ⟨u,hu,q3⟩:=i3 s lam ρ hs uw nC AT
 let k:ℕ:=Fintype.card (aF s u)
 have Mo:2≤k:=by
  have:k=s*(2*u):=by simp [k]
  nlinarith
 obtain ⟨N,E,hN,hE⟩:=jI k ρ Mo nC AT
 have Fj:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN
 refine ⟨lam/(2*(N:ℝ)),by positivity,?_⟩
 let Af:ℕ:=max 1 (max Cm (max s ⌈2/lam⌉₊))
 let Gq:ℕ:=max (N*Af) (⌈2*(N:ℝ)/c⌉₊+1)
 filter_upwards [eventually_ge_atTop Gq] with n hn
 let m:ℕ:=n/N
 have Hx:N*Af≤n:=(le_max_left _ _).trans hn
 have rT:Af≤ m:=(Nat.le_div_iff_mul_le hN).mpr (by rwa [mul_comm])
 have KB:1≤ m:=(le_max_left _ _).trans rT
 have zq:Cm≤ m:=((le_max_left _ _).trans (le_max_right _ _)).trans rT
 have za:s≤ m:=((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans rT
 have sF:2≤lam*(m:ℝ):=by
  have h1:⌈2/lam⌉₊≤ m:=
   ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans rT
  have h2:2/lam≤(m:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast h1)
  exact ((div_le_iff₀ uw).mp h2).trans_eq (mul_comm _ _)
 obtain ⟨H,Hb,yI,Ew⟩:=EX m zq
 obtain ⟨H',l4,uV,zj⟩:=iG H za Hb
 obtain ⟨zn,qu,vS⟩:=iC hN KB hu nC yD H' l4
  (uV _ yI) (q3 m sF H' (uV _ yI) (zj _ Ew)) E hE rfl
 have xR:0<N*m:=Nat.mul_pos hN KB
 have zx:N*m≤n:=Nat.mul_div_le n N
 obtain ⟨G,qx,_,tP,_⟩:=e3 zn xR zx
 refine ⟨G,?_,qx 2 (fun S hS=>sF.trans (qu S hS)),?_⟩
 ·have Jw:(n:ℝ)≤2*(N:ℝ)*(m:ℝ):=by
   have l8:n<N*(m+1):=Nat.lt_mul_div_succ n hN
   have pn:n≤2*N*m:=by nlinarith
   exact_mod_cast pn
  have Gf:lam/(2*(N:ℝ))*(n:ℝ)≤lam*(m:ℝ):=by
   rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:(0:ℝ)<2*(N:ℝ))]
   nlinarith
  exact fun S hS=>Gf.trans (qx _ qu S hS)
 ·have pX:=(tP _).mp vS
  have AS:2*(N:ℝ)/c<(n:ℝ):=by
   have h1:⌈2*(N:ℝ)/c⌉₊+1≤n:=(le_max_right _ _).trans hn
   have h2:2*(N:ℝ)/c≤(⌈2*(N:ℝ)/c⌉₊:ℝ):=Nat.le_ceil _
   have h3:(⌈2*(N:ℝ)/c⌉₊:ℝ)+1≤(n:ℝ):=by exact_mod_cast h1
   linarith
  have OD:2*(N:ℝ)<(n:ℝ)*c:=(div_lt_iff₀ hc).mp AS
  have Gm:(n:ℝ)-(N:ℝ)<((N*m:ℕ):ℝ):=by
   have l8:n<N*m+N:=by
    simpa [mul_add,mul_one] using Nat.lt_mul_div_succ n hN
   have J3:(n:ℝ)<((N*m:ℕ):ℝ)+(N:ℝ):=by exact_mod_cast l8
   linarith
  have xe:(1-c)*(n:ℝ)≤(1-ρ)*((N*m:ℕ):ℝ):=by
   have BP:0≤1-ρ:=by dsimp only [ρ]; linarith
   have Jk:ρ=c/2:=rfl
   nlinarith
  exact fun T hT=>xe.trans_lt (pX T hT)
lemma iw
  (z5:∀ c:ℝ,0<c→c<1→
    ∃ (δ:ℝ) (s:ℕ),0<δ∧0<s∧
     ∀ᶠ n:ℕ in atTop,∃ G:SimpleGraph (Fin n),
      bg G s∧aS G (c*(n:ℝ))∧bZ G (δ*(n:ℝ))):
  fS:=
 iM (gj z5)
end
end aL
end
section
namespace aL
open Filter
open scoped Asymptotics
lemma kU:fS:=
 iw iO
end aL
end
def OMA.answer : ℝ → ℕ → ℝ := fun _ n ↦ (n : ℝ)
theorem OMA.solution : Erdos611.erdos_611.parts.ii.answer = OMA.answer → type_of% @Erdos611.erdos_611.parts.ii := by
  intro h
  rw [h]
  exact aL.kU
