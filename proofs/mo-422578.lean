import OMAStatements.S_mo_422578
import Mathlib.Logic.Basic

-- Problem: Set theory for category theory
-- Upstream: formal-conjectures statements/mo-422578.lean:0 (declaration OMA.S_mo_422578.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/422578 (Alec Rhea, CC BY-SA)
-- Background: Muller, Sets, Classes and Categories, and Lévy–Vaught (1961),
-- on the existence of finite grades. Here we collect all grades at once.
-- Crux: overspill the safe predicate Wide. Compare levels even when
-- regularity is unavailable on one side. Make two nested bounds before
-- separating the object class, so that class itself lies in the outer bound.

namespace OMA.S_mo_422578
universe u
variable {C : Type u} [Membership C C] {V a b c x y z d f g : C}

private theorem fullPow (h : SC V) (hx : x ∈ V) :
    ∃ p, p ∈ V ∧ PowCls x p :=
  h.savePow x hx (h.complete x hx)

private theorem nextFlat (hx : Flat x) (hp : PowCls x y) : Flat y :=
  fun t ht u hu => (hp u).2 (hx u ((hp t).1 ht u hu))

private theorem boxSub (hd : Box d) (hx : x ∈ d) (hy : Incl y x) : y ∈ d :=
  let ⟨p,hp,H⟩ := hd.2 x hx
  hd.1 p hp y ((H y).2 hy)

/-- The next powerclass is a subclass of the one in the box, so no extensionality is needed. -/
private theorem successor (hd : Box d) (hx : x ∈ d) (hp : PowCls x y) : y ∈ d :=
  let ⟨_,pm,H⟩ := hd.2 x hx
  boxSub hd pm fun t ht => (H t).2 ((hp t).1 ht)

/-- The intersection is a set by safe set existence, since V itself
is one of the classes being intersected. -/
private theorem smallBox (h : SC V) (ha : a ∈ V) :
    ∃ b, b ∈ V ∧ Box b ∧ a ∈ b :=
  let ⟨b,hb,e⟩ := h.saveHull a ha fun _ hz => hz V ⟨h.trans,fun _ => fullPow h⟩ ha
  ⟨b,hb,⟨fun t ht w hw => (e w).2 fun D H m => H.1 t ((e t).1 ht D H m) w hw,
    fun t ht => let ⟨p,_,P⟩ := fullPow h (h.trans b hb t ht);
      ⟨p,(e p).2 fun D H m => successor H ((e t).1 ht D H m) P,P⟩⟩,(e a).2 fun _ _ m => m⟩

private theorem adjoin (h : SC V) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ k, k ∈ V ∧ Extends (fun z => z = a ∨ z ∈ b) k :=
  h.saveInsert a b ha hb fun t ht => ht.elim (· ▸ ha) (h.trans b hb t)

private theorem stage (hx : Level x) :
    Flat x ∧ (∀ t, t ∈ x → ∀ u, Incl u t → u ∈ x) ∧
    ∀ t, t ∈ x → ∃ w, Level w ∧ w ∈ x ∧ Incl t w :=
  let ⟨A,H,m⟩ := hx
  let ⟨F,L,S⟩ := H x m
  ⟨F,L,fun t ht => let ⟨w,hw,q,i⟩ := S t ht; ⟨w,⟨A,H,hw⟩,q,i⟩⟩

/-- Only the first argument of comparison must be a set. -/
private theorem compareLevel (h : SC V) (hy : y ∈ V) (ly : Level y)
    (lx : Level x) (no : y ∉ x) : Incl x y :=
  of_not_not fun fail =>
  let ⟨b,hb,B⟩ := adjoin h hy hy
  let ⟨r,hr,⟨lr,_,lt,nr,nt⟩,mi⟩ := h.minBad b hb ⟨y,(B y).2 (.inl rfl),ly,x,lx,no,fail⟩
  let ⟨z,hz,nz⟩ := not_forall₂.1 nt
  let ⟨v,lv,hv,zv⟩ := (stage lt).2.2 z hz
  nr ((stage lt).2.1 v hv r fun u hu =>
    let ⟨w,lw,hw,uw⟩ := (stage lr).2.2 u hu
    (stage lv).2.1 w (of_not_not fun n => mi w hw ((B w).2 (.inr (((B r).1 hr).elim (· ▸ hw)
      fun e => (stage ly).1 r e w hw))) ⟨lw,v,lv,n,fun i =>
      nz ((stage lr).2.1 w hw z fun a ha => i a (zv a ha))⟩) u uw)

/-- By set induction on a box containing a: given small levels covering each member
of a minimal unranked set separately, collect all levels omitting at least one member.
Each is small by comparison. -/
private theorem cofinal (h : SC V) (ha : a ∈ V) :
    ∃ k, k ∈ V ∧ Level k ∧ a ∈ k :=
  let ⟨o,ho,O,ao⟩ := smallBox h ha
  of_not_not fun n =>
  let ⟨a,am,na,mi⟩ := h.minUnranked o ho ⟨a,ao,n⟩
  na <|
  let ⟨b,hb,B⟩ := h.saveLow a (h.trans o ho a am) fun y ⟨ly,t,ht,nt⟩ =>
    let ⟨k,hk,lk,tk⟩ := of_not_not (mi t ht (O.1 a am t ht))
    h.complete k hk y (compareLevel h hk lk ly fun m => nt ((stage ly).1 k m t tk))
  have old : Levels b := fun y hy =>
    let ⟨ly,t,ht,nt⟩ := (B y).1 hy
    let ⟨F,L,S⟩ := stage ly
    ⟨F,L,fun u hu => let ⟨w,lw,m,i⟩ := S u hu; ⟨w,(B w).2 ⟨lw,t,ht,fun e => nt (F w m t e)⟩,m,i⟩⟩
  let ⟨j,hj,J⟩ := h.saveJoin b hb fun t ⟨z,hz,i⟩ => h.complete z (h.trans b hb z hz) t i
  have flatJ : Flat j := fun t ht u hu =>
    let ⟨w,hw,tw⟩ := (J t).1 ht
    (J u).2 ⟨w,hw,(old w hw).1 u (tw u hu)⟩
  let ⟨p,hp,P⟩ := fullPow h hj
  let ⟨_,hm,M⟩ := adjoin h hj hb
  let ⟨n,_,N⟩ := adjoin h hp hm
  ⟨p,hp,⟨n,fun y hy => ((N y).1 hy).elim (fun e => e ▸ ⟨nextFlat flatJ P,
      fun t ht z i => (P z).2 fun u hu => (P t).1 ht u (i u hu),
      fun t ht => ⟨j,(N j).2 (.inr ((M j).2 (.inl rfl))),(P j).2 fun _ q => q,(P t).1 ht⟩⟩)
    fun ym => ((M y).1 ym).elim (fun e => e ▸ ⟨flatJ,
      fun t ht z i => let ⟨w,hw,tw⟩ := (J t).1 ht; (J z).2 ⟨w,hw,fun u hu => tw u (i u hu)⟩,
      fun t ht => let ⟨w,hw,tw⟩ := (J t).1 ht;
        ⟨w,(N w).2 (.inr ((M w).2 (.inr hw))),(J w).2 ⟨w,hw,fun _ q => q⟩,tw⟩⟩)
    fun yb => let ⟨F,L,S⟩ := old y yb;
      ⟨F,L,fun t ht => let ⟨w,hw,mw,i⟩ := S t ht; ⟨w,(N w).2 (.inr ((M w).2 (.inr hw))),mw,i⟩⟩,
    (N p).2 (.inl rfl)⟩,(P a).2 fun t ht =>
    let ⟨k,hk,lk,tk⟩ := of_not_not (mi t ht (O.1 a am t ht))
    let ⟨r,hr,R⟩ := adjoin h hk hk
    let ⟨u,hu,⟨lu,tu⟩,mu⟩ := h.minCover t r hr ⟨k,(R k).2 (.inl rfl),lk,tk⟩
    let ⟨w,lw,m,i⟩ := (stage lu).2.2 t tu
    (J t).2 ⟨w,(B w).2 ⟨lw,t,ht,fun e => mu w m ((R w).2 (.inr (((R u).1 hu).elim
      (· ▸ m) fun q => (stage lk).1 u q w m))) ⟨lw,e⟩⟩,i⟩⟩

private theorem collect {P : C → Prop} (sep : Sep P)
    (bound : ∀ z, P z → z ∈ b) : ∃ t, Extends P t ∧ Incl t b :=
  let ⟨t,H⟩ := sep b
  ⟨t,fun z => (H z).trans ⟨And.right,fun hz => ⟨bound z hz,hz⟩⟩,fun z hz => ((H z).1 hz).1⟩

private theorem probe {q : C} (p : Op x y q) (r : Op a b q) :
    a = x ∧ (b = x ∨ b = y) :=
  let ⟨s,_,S,T,Q⟩ := p
  let ⟨_,v,U,W,R⟩ := r
  ⟨((S a).1 (((R s).1 ((Q s).2 (.inl rfl))).elim (· ▸ (U a).2 (.inl rfl))
      (· ▸ (W a).2 (.inl rfl)))).elim id id,
    have m := (W b).2 (.inr rfl)
    ((Q v).1 ((R v).2 (.inr rfl))).elim (fun e => .inl (((S b).1 (e ▸ m)).elim id id))
      fun e => (T b).1 (e ▸ m)⟩

private theorem readOp {q : C} (p : Op x y q) (r : Op a b q) : a = x ∧ b = y :=
  let ⟨e,w⟩ := probe p r
  ⟨e,w.elim (fun v => (probe r p).2.elim (fun m => v.trans (m.trans e).symm) Eq.symm) id⟩

private theorem twoMem (P : PowCls c a) (hx : x ∈ c) (hy : y ∈ c)
    (T : Two x y z) : z ∈ a :=
  (P z).2 fun u hu => ((T u).1 hu).elim (· ▸ hx) (· ▸ hy)

private theorem makeTwo (h : SC V) (hx : x ∈ c) (hy : y ∈ c) :
    ∃ t, Two x y t :=
  let ⟨t,T,_⟩ := collect (h.sepTwo x y) (b := c) fun _ e => e.elim (· ▸ hx) (· ▸ hy)
  ⟨t,T⟩

private theorem opMem (P : PowCls c a) (R : PowCls a b) (hx : x ∈ c)
    (hy : y ∈ c) (O : Op x y z) : z ∈ b :=
  let ⟨_,_,S,T,Q⟩ := O
  twoMem R (twoMem P hx hx S) (twoMem P hx hy T) Q

private theorem makeOp (h : SC V) (P : PowCls c a) (hx : x ∈ c) (hy : y ∈ c) :
    ∃ t, Op x y t :=
  let ⟨s,S⟩ := makeTwo h hx hx
  let ⟨t,T⟩ := makeTwo h hx hy
  let ⟨q,Q⟩ := makeTwo h (twoMem P hx hx S) (twoMem P hx hy T)
  ⟨q,s,t,S,T,Q⟩

private theorem typing {w : C} (F : Maps x y f) (m : At f z w) :
    z ∈ x ∧ w ∈ y :=
  let ⟨q,hq,Q⟩ := m
  let ⟨_,_,ux,vy,R⟩ := F.1 q hq
  let ⟨e,j⟩ := readOp Q R
  ⟨e ▸ ux,j ▸ vy⟩

end OMA.S_mo_422578

open OMA.S_mo_422578 in
theorem OMA.solution : type_of% @OMA.S_mo_422578.main := by
  exact fun V h =>
  -- Two nested boxes, the inner one containing V.
  let ⟨x,⟨lx,b,d,B,D,xb,bd⟩,nx⟩ := not_forall₂.1 fun A =>
    let ⟨s,hs,S⟩ := h.saveWide A
    let ⟨k,hk,lk,sk⟩ := cofinal h hs
    let ⟨b,hb,B,kb⟩ := smallBox h hk
    let ⟨d,_,D,bd⟩ := smallBox h hb
    have kk := (stage lk).1 s sk k ((S k).2 ⟨lk,b,d,B,D,kb,bd⟩)
    let ⟨u,um,uu,mi⟩ := h.minSelf k hk ⟨k,kk,kk⟩
    mi u uu um uu
  have vb : V ∈ b := boxSub B xb fun t ht =>
    let ⟨k,hk,lk,tk⟩ := cofinal h ht
    (stage lx).1 k (of_not_not fun n => nx (h.complete k hk x (compareLevel h hk lk lx n))) t tk
  -- The iterate induction is internal: take the subcollection of transitive
  -- elements of b to get membership in b and transitivity at every grade at once.
  let ⟨f,F⟩ := h.sepFlat b
  have tr : ∀ t, Iter V t → t ∈ b ∧ Flat t := fun t ht =>
    (F t).1 (ht f ((F V).2 ⟨vb,h.trans⟩) fun x hx p hp =>
      let ⟨m,r⟩ := (F x).1 hx; (F p).2 ⟨successor B m hp,nextFlat r hp⟩)
  let ⟨G,E,I⟩ := collect h.sepGood fun z ⟨w,i,m⟩ => B.1 w (tr w i).1 z m
  let ⟨pv,_,P⟩ := B.2 V vb
  ⟨G,d,E,fun z hz t ht => let ⟨w,i,m⟩ := (E z).1 hz; (E t).2 ⟨w,i,(tr w i).2 z m t ht⟩,
    (E V).2 ⟨pv,fun _ h s => s V h _ P,(P V).2 fun _ m => m⟩,fun self =>
    let ⟨w,i,m⟩ := (E G).1 self
    let ⟨p,_,Q⟩ := B.2 w (tr w i).1
    let ⟨r,R⟩ := h.sepRussell G
    have no := fun e => ((R r).1 e).2 e
    no ((R r).2 ⟨(E r).2 ⟨p,fun a h s => s w (i a h s) _ Q,(Q r).2 fun z hz =>
      (tr w i).2 G m z ((R z).1 hz).1⟩,no⟩),D,boxSub D bd I,fun c cd F =>
  -- Arrows on a flat c in d: pairs lie two grades above c, graphs three,
  -- and the tagged arrows five.
  let ⟨a,ma,P⟩ := D.2 c cd
  let ⟨b,mb,Q⟩ := D.2 a ma
  let ⟨e,me,R⟩ := D.2 b mb
  let ⟨j,mj,S⟩ := D.2 e me
  let ⟨k,mk,T⟩ := D.2 j mj
  have be := fun x m => (R x).2 (nextFlat (nextFlat F P) Q x m)
  have tag : ∀ {x y f}, x ∈ c → y ∈ c → Maps x y f → f ∈ e := fun hx hy u =>
    (R _).2 fun q hq => let ⟨v,w,m,n,O⟩ := u.1 q hq; opMem P Q (F _ hx v m) (F _ hy w n) O
  let ⟨l,L,I⟩ := collect (h.sepArr c) fun t ⟨x,y,f,p,hx,hy,u,o,o'⟩ =>
    opMem S T (be p (opMem P Q hx hy o)) (tag hx hy u) o'
  ⟨⟨l,boxSub D mk I,L,fun x y f hx hy u =>
    let ⟨p,o⟩ := makeOp h P hx hy
    let ⟨t,o'⟩ := makeOp h S (be p (opMem P Q hx hy o)) (tag hx hy u)
    ⟨p,t,o,o',(L t).2 ⟨x,y,f,p,hx,hy,u,o,o'⟩⟩⟩,
  fun x hx =>
    let ⟨f,H,I⟩ := collect (h.sepId x) fun q ⟨u,ux,p⟩ => opMem P Q (F x hx u ux) (F x hx u ux) p
    ⟨f,boxSub D mb I,⟨fun q hq => let ⟨u,ux,o⟩ := (H q).1 hq; ⟨u,u,ux,ux,o⟩,fun u ux =>
      let ⟨p,o⟩ := makeOp h P (F x hx u ux) (F x hx u ux)
      ⟨u,⟨ux,p,(H p).2 ⟨u,ux,o⟩,o⟩,fun v ⟨_,q,hq,Q'⟩ =>
        let ⟨w,_,W⟩ := (H q).1 hq; let ⟨e,j⟩ := readOp W Q'; j.trans e.symm⟩⟩,H⟩,
  fun x y z f g hx _ hz fm gm =>
    let ⟨w,H,I⟩ := collect (h.sepComp f g) fun q ⟨t,u,v,tu,uv,o⟩ =>
      opMem P Q (F x hx t (typing fm tu).1) (F z hz v (typing gm uv).2) o
    ⟨w,boxSub D mb I,⟨fun q hq => let ⟨t,u,v,tu,uv,o⟩ := (H q).1 hq;
      ⟨t,v,(typing fm tu).1,(typing gm uv).2,o⟩,fun t tx =>
      let ⟨u,⟨uy,tu⟩,uf⟩ := fm.2 t tx
      let ⟨v,⟨vz,uv⟩,vg⟩ := gm.2 u uy
      let ⟨p,o⟩ := makeOp h P (F x hx t tx) (F z hz v vz)
      ⟨v,⟨vz,p,(H p).2 ⟨t,u,v,tu,uv,o⟩,o⟩,fun l ⟨lz,q,hq,O⟩ =>
        let ⟨_,u',_,tu',ul',o'⟩ := (H q).1 hq
        let ⟨e,j⟩ := readOp O o'
        vg l ⟨lz,uf u' ⟨(typing fm tu').2,e ▸ tu'⟩ ▸ j ▸ ul'⟩⟩⟩,H⟩⟩⟩
