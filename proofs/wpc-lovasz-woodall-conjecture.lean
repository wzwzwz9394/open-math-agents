import OMAStatements.S_wpc_lovasz_woodall_conjecture

/- Lovász–Woodall, Li, Liu & Ning, arXiv:2612.20768, Corollary 1.4.
   原证明与 Lean 源码作者为 Chengli Li、Feng Liu、Bo Ning。
   https://github.com/CNLCL0130/Lovasz-Woodall-Lean
   LW 部分移植并精简了作者的有限图证明，最后用 encode、decode 转换 Mathlib 的路。
   路的记录 Trc 包含顶点集 v、无向边的判定 e 和顶点数 size。
   每条匹配边任取一个方向存入列表，Same 同时识别两个方向。
   Good 要求未被圈覆盖的匹配边的两个端点均在圈外。 -/

namespace LW
variable {n:Nat}
abbrev V (n:Nat):=Fin n
abbrev Edge (n:Nat):=V n × V n
abbrev Reg (n:Nat):=V n → Prop
abbrev Rel (n:Nat):=V n → V n → Prop
def Same (e:Edge n) (a b:V n):Prop:=
  (e.1=a∧e.2=b)∨(e.1=b∧e.2=a)
lemma flip {e:Edge n} {a b:V n}:Same e a b↔Same e b a:=or_comm
def Apart (U W:Reg n):Prop:=∀x, U x → W x → False
lemma Apart.symm {U W:Reg n} (h:Apart U W):Apart W U:=
  fun x hx hy=>h x hy hx
structure Graph (n:Nat) where
  adj:Rel n
  sym:∀{x y}, adj x y → adj y x
  ir:∀x, ¬adj x x
structure Trc (n:Nat) where
  v:Reg n
  e:Edge n → Prop
  size:Nat
def point (a:V n):Trc n:=⟨(·=a), fun _=>False, 1⟩
def glue (P Q:Trc n) (u v:V n):Trc n:=
  ⟨fun x=>P.v x∨Q.v x, fun f=>P.e f∨Q.e f∨Same f u v, P.size + Q.size⟩
def close (P:Trc n) (a b:V n):Trc n:=
  {P with e:=fun f=>P.e f∨Same f a b}
inductive Path (R:Rel n):V n → V n → Trc n → Prop
| one (x):Path R x x (point x)
| join {a b c d P Q}:Path R a b P → Path R c d Q → 
    R b c → Apart P.v Q.v → Path R a d (glue P Q b c)
variable {R S:Rel n} {P Q C D:Trc n} {a b c d:V n} {f:Edge n}
lemma Path.ends (h:Path R a b P):P.v a∧P.v b:=by
  induction h with
  | one=>exact ⟨rfl,rfl⟩
  | join _ _ _ _ i j=>exact ⟨Or.inl i.1,Or.inr j.2⟩
lemma Path.size_pos (h:Path R a b P):0 < P.size:=by
  induction h with
  | one=>exact Nat.zero_lt_succ _
  | join _ _ _ _ i j=>simp only [glue];omega
lemma Path.size_two (h:Path R a b P) (hne:a≠b):2 ≤ P.size:=by
  cases h with
  | one=>exact False.elim (hne rfl)
  | join p q _ _=>
    have:=p.size_pos
    have:=q.size_pos
    simp only [glue]
    omega
lemma Path.inc (h:Path R a b P) (hf:P.e f):P.v f.1∧P.v f.2:=by
  induction h with
  | one=>exact False.elim hf
  | @join a b c d P Q p q _ _ i j=>
    change P.e f∨Q.e f∨Same f b c at hf
    rcases hf with h|h|⟨s,t⟩|⟨s,t⟩
    · exact ⟨Or.inl (i h).1, Or.inl (i h).2⟩
    · exact ⟨Or.inr (j h).1, Or.inr (j h).2⟩
    · rw [s,t];exact ⟨Or.inl p.ends.2, Or.inr q.ends.1⟩
    · rw [s,t];exact ⟨Or.inr q.ends.1, Or.inl p.ends.2⟩
lemma Path.mono (h:Path R a b P) (m:∀x y, R x y → S x y):
    Path S a b P:=by
  induction h with
  | one=>exact .one _
  | join _ _ e dis i j=>exact .join i j (m _ _ e) dis
def Cycle (R:Rel n) (C:Trc n):Prop:=
  ∃a b P, Path R a b P∧R b a∧3 ≤ P.size∧C=close P a b
lemma Cycle.inc (h:Cycle R C) (hf:C.e f):C.v f.1∧C.v f.2:=by
  obtain ⟨a,b,P,p,_,_,rfl⟩:=h
  change P.e f∨Same f a b at hf
  rcases hf with h|⟨s,t⟩|⟨s,t⟩
  · exact p.inc h
  · rw [s,t];exact p.ends
  · rw [s,t];exact p.ends.symm
lemma Cycle.mono (h:Cycle R C) (m:∀x y, R x y → S x y):
    Cycle S C:=by
  obtain ⟨a,b,P,p,e,l,rfl⟩:=h
  exact ⟨a,b,P,p.mono m,m _ _ e,l,rfl⟩
abbrev Mat (n:Nat):=List (Edge n)
variable {M:Mat n} {G:Graph n}
def IsMatching (G:Graph n) (M:Mat n):Prop:=
  (∀f∈M, G.adj f.1 f.2)∧M.Pairwise (fun e f=>
    e.1≠f.1∧e.1≠f.2∧e.2≠f.1∧e.2≠f.2)
def Connected (R:Rel n):Prop:=∀x y, ∃P, Path R x y P
def KConnected (G:Graph n) (k:Nat):Prop:=
  k < n∧∀X:List (V n), X.length < k → ∀x y, x∉X → y∉X → 
    ∃P, Path G.adj x y P∧∀z, P.v z → z∉X
def Minus (G:Graph n) (M:Mat n):Rel n:=
  fun a b=>G.adj a b∧∀f∈M, ¬Same f a b
structure Hyp (G:Graph n) (M:Mat n):Prop where
  pos:1 ≤ M.length
  conn:KConnected G M.length
  mat:IsMatching G M
  parity:M.length % 2=0∨Connected (Minus G M)
def Through (M:Mat n) (C:Trc n):=∀f∈M, C.e f
def Goal (G:Graph n) (M:Mat n):=∃C, Cycle G.adj C∧Through M C
def Good (M:Mat n) (C:Trc n):=
  ∀f∈M, C.e f∨(¬C.v f.1∧¬C.v f.2)
def Covers (M:Mat n) (C D:Trc n):=∀f∈M, C.e f∨D.e f
noncomputable section
open Classical
def score (C:Trc n):Mat n → Nat
  | []=>0
  | f::fs=>(if C.e f then 1 else 0) + score C fs
def Half (G:Graph n) (M:Mat n):=
  ∃C, Cycle G.adj C∧Good M C∧M.length ≤ 2 * score C M
lemma count_le (C:Trc n) (M:Mat n):score C M ≤ M.length:=by
  induction M with
  | nil=>exact Nat.le_refl 0
  | cons f fs ih=>simp only [score,List.length_cons];split <;> omega
lemma full_iff:score C M=M.length↔Through M C:=by
  induction M with
  | nil=>simp [score,Through]
  | cons f fs ih=>
    have:=count_le C fs
    rw [show Through (f::fs) C↔C.e f∧Through fs C by simp [Through], ← ih]
    simp only [score,List.length_cons]
    by_cases h:C.e f <;> simp [h] <;> omega
lemma Path.short (p:Path R a b P) (h:P.size ≤ 1):a=b:=by
  by_cases t:a=b
  · exact t
  · have:=p.size_two t
    omega
lemma Path.detour (p:Path R a b P) (ne:a≠b) (no:¬R a b):
    3 ≤ P.size:=by
  cases p with
  | one=>exact (ne rfl).elim
  | @join a b c d P Q u v e _=>
    have:=u.size_pos
    have:=v.size_pos
    simp only [glue]
    by_cases l:3 ≤ P.size + Q.size
    · exact l
    · have h:=u.short (by omega)
      have k:=v.short (by omega)
      subst b
      subst c
      exact (no e).elim
lemma one_case (h:Hyp G M) (k:M.length=1):Goal G M:=by
  obtain ⟨f,rfl⟩:=List.length_eq_one_iff.mp k
  have e:=h.mat.1 f (by simp)
  have conn:Connected (Minus G [f]):=h.parity.resolve_left (by simp)
  obtain ⟨P,p⟩:=conn f.1 f.2
  have ne:f.1≠f.2:=fun he=>G.ir f.2 (he ▸ e:G.adj f.2 f.2)
  have no:¬Minus G [f] f.1 f.2:=fun u=>u.2 f (by simp) (Or.inl ⟨rfl,rfl⟩)
  refine ⟨close P f.1 f.2,⟨_,_,_,p.mono (S:=G.adj) (fun _ _ t=>t.1),
    G.sym e,p.detour ne no,rfl⟩,?_⟩
  intro g hg
  obtain rfl:=List.mem_singleton.mp hg
  exact Or.inr (Or.inl ⟨rfl,rfl⟩)
lemma splice (p:Path G.adj a b P) (q:Path G.adj c d Q)
    (hp:3 ≤ P.size) (hq:3 ≤ Q.size) (dis:Apart P.v Q.v)
    (cross₁:G.adj b c) (cross₂:G.adj d a)
    (free₁:∀f∈M, ¬Same f a b) (free₂:∀f∈M, ¬Same f c d)
    (cov:Covers M (close P a b) (close Q c d)):Goal G M:=by
  refine ⟨close (glue P Q b c) a d,
    ⟨a,d,_,p.join q cross₁ dis,cross₂,by simp only [glue];omega,rfl⟩,?_⟩
  intro f hf
  have u:(P.e f∨Same f a b)∨(Q.e f∨Same f c d):=cov f hf
  rcases u with (u|u)|(u|u)
  · exact Or.inl (Or.inl u)
  · exact (free₁ f hf u).elim
  · exact Or.inl (Or.inr (Or.inl u))
  · exact (free₂ f hf u).elim
lemma attain {α:Type} (A:α → Prop) (s:α → Nat) (N:Nat)
    (bd:∀x, A x → s x ≤ N) (ex:∃x, A x):
    ∃x, A x∧∀y, A y → s y ≤ s x:=by
  induction N with
  | zero=>
    obtain ⟨x,h⟩:=ex
    exact ⟨x,h,fun y hy=>Nat.le_trans (bd y hy) (Nat.zero_le _)⟩
  | succ N ih=>
    by_cases e:∃x, A x∧s x=N+1
    · obtain ⟨x,h,l⟩:=e
      exact ⟨x,h,fun y hy=>l.symm ▸ bd y hy⟩
    · apply ih
      intro y hy
      have ne:s y≠N+1:=fun l=>e ⟨y,hy,l⟩
      have:=bd y hy
      omega
def Best (G:Graph n) (M:Mat n) (C:Trc n):=
  Cycle G.adj C∧Good M C∧M.length ≤ 2 * score C M∧
  ∀D, Cycle G.adj D → Good M D → score D M ≤ score C M
lemma best_exists (h:Half G M):∃C, Best G M C:=by
  obtain ⟨D,p,q,k⟩:=h
  obtain ⟨C,⟨u,v⟩,m⟩:=attain (fun C=>Cycle G.adj C∧Good M C)
    (fun C=>score C M) M.length (fun C _=>count_le C M) ⟨D,p,q⟩
  have:=m D ⟨p,q⟩
  exact ⟨C,u,v,by omega,fun _ r s=>m _ ⟨r,s⟩⟩
def Sub (G H:Graph n):Prop:=∀x y, G.adj x y → H.adj x y
variable {H:Graph n}
lemma Hyp.mono (h:Hyp G M) (m:Sub G H):Hyp H M:=by
  refine ⟨h.pos,⟨h.conn.1,?_⟩,⟨fun f hf=>m _ _ (h.mat.1 f hf),h.mat.2⟩,?_⟩
  · intro X k x y hx hy
    obtain ⟨P,p,t⟩:=h.conn.2 X k x y hx hy
    exact ⟨P,p.mono m,t⟩
  · refine h.parity.imp_right ?_
    intro t x y
    obtain ⟨P,p⟩:=t x y
    exact ⟨P,p.mono (fun _ _ e=>⟨m _ _ e.1,e.2⟩)⟩
lemma Half.mono (h:Half G M) (m:Sub G H):Half H M:=by
  obtain ⟨C,p,q,t⟩:=h
  exact ⟨C,p.mono m,q,t⟩
def pairs (n:Nat):List (Edge n):=
  (List.finRange n).flatMap fun x=>(List.finRange n).map fun y=>(x,y)
lemma inRange (x:V n):x∈List.finRange n:=by
  exact List.mem_iff_getElem.mpr ⟨x.val,by simp,by simp⟩
lemma all_pairs (x y:V n):(x,y)∈pairs n:=by
  exact List.mem_flatMap.mpr ⟨x,inRange x,
    List.mem_map.mpr ⟨y,inRange y,rfl⟩⟩
def weight (G:Graph n):List (Edge n) → Nat
  | []=>0
  | f::fs=>(if G.adj f.1 f.2 then 1 else 0) + weight G fs
lemma weight_le (G:Graph n) (L:List (Edge n)):weight G L ≤ L.length:=by
  induction L with
  | nil=>exact Nat.le_refl 0
  | cons f fs ih=>simp only [weight,List.length_cons];split <;> omega
lemma weight_sub (m:Sub G H) (L:List (Edge n)):
    weight G L ≤ weight H L∧
    (weight H L ≤ weight G L → ∀e∈L, H.adj e.1 e.2 → G.adj e.1 e.2):=by
  induction L with
  | nil=>simp [weight]
  | cons f fs ih=>
    obtain ⟨u,v⟩:=ih
    have t:=m f.1 f.2
    simp only [weight]
    have aux:(if G.adj f.1 f.2 then 1 else 0) ≤ (if H.adj f.1 f.2 then 1 else 0):=by
      by_cases h:G.adj f.1 f.2
      · simp [h,t h]
      · simp [h]
    refine ⟨by omega,?_⟩
    intro eq e he
    rcases List.mem_cons.mp he with rfl|h
    · intro a
      by_cases b:G.adj e.1 e.2
      · exact b
      · simp only [if_pos a,if_neg b] at eq
        omega
    · exact v (by omega) _ h
def Maximal (G:Graph n) (M:Mat n):=
  ¬Goal G M∧∀H:Graph n, Sub G H → ¬Goal H M → Sub H G
lemma maximal_exists (no:¬Goal G M):
    ∃H, Sub G H∧Maximal H M:=by
  obtain ⟨H,⟨m,b⟩,best⟩:=attain (fun H=>Sub G H∧¬Goal H M)
    (fun H=>weight H (pairs n)) (pairs n).length (fun H _=>weight_le H _)
      ⟨G,fun _ _ h=>h,no⟩
  refine ⟨H,m,b,?_⟩
  intro K s h x y
  have v:=best K ⟨fun a b t=>s a b (m a b t),h⟩
  exact (weight_sub s (pairs n)).2 v _ (all_pairs x y)
lemma Path.splitAtVertex (p:Path R a b P) (x:V n) (hx:P.v x):
    ∃U W, Path R a x U∧Path R x b W∧
      (∀z, U.v z → P.v z)∧(∀z, W.v z → P.v z)∧
      U.size + W.size=P.size + 1:=by
  induction p with
  | one a=>
    change x=a at hx
    subst x
    exact ⟨_,_,.one a,.one a,fun _ h=>h,fun _ h=>h,rfl⟩
  | @join a b c d P Q p q e dis i j=>
    change P.v x∨Q.v x at hx
    rcases hx with h|h
    · obtain ⟨U,W,u,w,s,t,l⟩:=i h
      have r:Apart W.v Q.v:=fun z h=>dis z (t z h)
      refine ⟨_,_,u,w.join q e r,fun z h=>Or.inl (s z h),?_,?_⟩
      · intro z hz
        exact Or.imp_left (t z) (show W.v z∨Q.v z from hz)
      · simp only [glue];omega
    · obtain ⟨U,W,u,w,s,t,l⟩:=j h
      have r:Apart P.v U.v:=fun z h k=>dis z h (s z k)
      refine ⟨_,_,p.join u e r,w,?_,fun z h=>Or.inr (t z h),?_⟩
      · intro z hz
        exact Or.imp_right (s z) (show P.v z∨U.v z from hz)
      · simp only [glue];omega
structure Colors (C:Trc n) where
  red:Reg n
  blue:Reg n
  apart:Apart red blue
  part:∀x, C.v x↔red x∨blue x
  left:∃x, red x
  right:∃y, blue y
def Link (R:Rel n) (C:Trc n) (col:Colors C):=
  ∃x y P, Path R x y P∧col.red x∧col.blue y∧
    ∀z, P.v z → C.v z → z=x∨z=y
lemma trim {a b:V n} {P:Trc n} (col:Colors C) (p:Path R a b P) (ha:col.red a)
    (hb:col.blue b):Link R C col:=by
  by_cases h:∀z, P.v z → C.v z → z=a∨z=b
  · exact ⟨a,b,P,p,ha,hb,h⟩
  · simp only [not_forall] at h
    obtain ⟨x,hx,hc,ne⟩:=h
    obtain ⟨U,W,u,w,_,_,l⟩:=p.splitAtVertex x hx
    have:=u.size_two (fun e=>ne (Or.inl e.symm))
    have:=w.size_two (fun e=>ne (Or.inr e))
    rcases (col.part x).mp hc with r|s
    · exact trim col w r hb
    · exact trim col u ha s
termination_by P.size
decreasing_by all_goals omega
lemma link_exists (col:Colors C) (conn:Connected R):Link R C col:=by
  obtain ⟨x,hx⟩:=col.left
  obtain ⟨y,hy⟩:=col.right
  obtain ⟨P,p⟩:=conn x y
  exact trim col p hx hy
lemma block_count {q r d total:Nat} (hr:2 ≤ r) (rd:r ≤ d) (dq:d ≤ q)
    (lo:r*(q+2-r) ≤ total) (hi:total ≤ 2*d+r*(q-d)):
    total=r*(q+2-r)∧(r=2∨d=r):=by
  have eq:2*d+r*(q-d)+(r-2)*(d-r)=r*(q+2-r):=by
    rw [Nat.sub_mul]
    have low:=Nat.mul_le_mul_right (d-r) hr
    simp only [Nat.mul_sub,Nat.mul_add,Nat.mul_two,Nat.two_mul] at low ⊢
    have:=Nat.mul_le_mul_left r rd
    have:=Nat.mul_le_mul_left r dq
    have:=Nat.mul_le_mul_right (d-r) hr
    have:=Nat.mul_le_mul_left 2 rd
    omega
  have z:(r-2)*(d-r)=0:=by omega
  rw [Nat.mul_eq_zero] at z
  omega
lemma retained_marks {q a b:Nat} (h:2 ≤ q)
    (u:q-1 ≤ a) (v:q-1 ≤ b) (t:a+b ≤ 2*(q-2)):False:=by omega
lemma missing (h:score C M + 1=M.length):
    ∃f∈M, ¬C.e f∧∀g∈M, ¬C.e g → g=f:=by
  induction M with
  | nil=>simp [score] at h
  | cons f fs ih=>
    simp only [score,List.length_cons] at h
    by_cases hf:C.e f
    · rw [if_pos hf] at h
      obtain ⟨e,he,ne,u⟩:=ih (by omega)
      refine ⟨e,List.mem_cons_of_mem _ he,ne,?_⟩
      intro g hg ng
      rcases List.mem_cons.mp hg with rfl|k
      · contradiction
      · exact u _ k ng
    · rw [if_neg hf] at h
      have cov:Through fs C:=full_iff.mp (by omega)
      refine ⟨f,by simp,hf,?_⟩
      intro g hg ng
      exact (List.mem_cons.mp hg).resolve_right (fun u=>ng (cov g u))
def plus (G:Graph n) (a b:V n) (ne:a≠b):Graph n where
  adj x y:=G.adj x y∨Same (a,b) x y
  sym:=fun h=>h.imp G.sym flip.mp
  ir:=by
    intro x h
    rcases h with h|⟨s,t⟩|⟨s,t⟩
    · exact G.ir x h
    · exact ne (s.trans t.symm)
    · exact ne (s.trans t.symm)
lemma Path.remove_new (ne:a≠b) (p:Path (plus G a b ne).adj c d P)
    (h:¬P.e (a,b)):Path G.adj c d P:=by
  induction p with
  | one=>exact .one _
  | join _ _ e dis i j=>
    exact .join (i (fun u=>h (Or.inl u))) (j (fun u=>h (Or.inr (Or.inl u))))
      (Or.resolve_right e (fun u=>h (Or.inr (Or.inr u)))) dis
lemma forced (mx:Maximal G M) (ne:a≠b) (no:¬G.adj a b):
    ∃C, Cycle (plus G a b ne).adj C∧Through M C∧C.e (a,b):=by
  have t:Goal (plus G a b ne) M:=by
    apply Classical.byContradiction
    intro h
    exact no (mx.2 _ (fun _ _ e=>Or.inl e) h a b (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  obtain ⟨C,cy,cov⟩:=t
  refine ⟨C,cy,cov,?_⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨x,y,P,p,e,l,rfl⟩:=cy
  have r:=p.remove_new ne (fun u=>miss (Or.inl u))
  have s:G.adj y x:=Or.resolve_right e (fun u=>miss (Or.inr (flip.mp u)))
  exact mx.1 ⟨_,⟨_,_,_,r,s,l,rfl⟩,cov⟩
def OnSegment (G:Graph n) (M:Mat n) (C:Trc n) (x y:V n):=
  C.v x∧C.v y∧∃P, Path (fun a b=>Minus G M a b∧C.e (a,b)) x y P
def Attach (G:Graph n) (M:Mat n) (C:Trc n) (x t:V n):=
  ∃y, OnSegment G M C x y∧G.adj t y
def TwoAttachments (G:Graph n) (M:Mat n) (C:Trc n) (x t:V n):=
  ∃y z, y≠z∧OnSegment G M C x y∧OnSegment G M C x z∧G.adj t y∧G.adj t z
lemma other_attachment {x t:V n} (h:TwoAttachments G M C x t):
    ∃y, y≠x∧OnSegment G M C x y∧G.adj t y:=by
  obtain ⟨y,z,ne,hy,hz,ey,ez⟩:=h
  by_cases l:y=x
  · subst y
    exact ⟨z,Ne.symm ne,hz,ez⟩
  · exact ⟨y,l,hy,ey⟩
structure Profile (G:Graph n) (M:Mat n) (C:Trc n) (f:Edge n) where
  col:Colors C
  balance:∃t, 0 < t∧score C M=2*t
  redSeg:∀x, col.red x↔Attach G M C x f.1
  blueSeg:∀x, col.blue x↔Attach G M C x f.2
  redTwo:∀x, col.red x → TwoAttachments G M C x f.1
  blueTwo:∀x, col.blue x → TwoAttachments G M C x f.2
  redNeighbors:∀x, C.v x → G.adj f.1 x → col.red x
  blueNeighbors:∀x, C.v x → G.adj f.2 x → col.blue x
  bridge:∀P, Path (Minus G [f]) f.1 f.2 P → ¬Apart P.v C.v
def SpliceData (G:Graph n) (M:Mat n):=
  ∃(a b c d:V n) (P Q:Trc n),
    Path G.adj a b P∧Path G.adj c d Q∧3 ≤ P.size∧3 ≤ Q.size∧
    Apart P.v Q.v∧G.adj b c∧G.adj d a∧
    (∀f∈M, ¬Same f a b)∧(∀f∈M, ¬Same f c d)∧
    Covers M (close P a b) (close Q c d)
lemma splice_data (h:SpliceData G M):Goal G M:=by
  obtain ⟨_,_,_,_,_,_,p,q,u,v,t,e,f,r,s,cov⟩:=h
  exact splice p q u v t e f r s cov
def ReduceToOne:Prop:=
  ∀{n} {G:Graph n} {M:Mat n} {C:Trc n}, Hyp G M → 
    3 ≤ M.length → Maximal G M → Best G M C → score C M + 1=M.length
def BridgeProfile:Prop:=
  ∀{n} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → 
    f∈M → ¬C.e f → (∀g∈M, ¬C.e g → g=f) → Nonempty (Profile G M C f)
structure Choice (G:Graph n) (M:Mat n) where
  cyc:Trc n
  edge:Edge n
  best:Best G M cyc
  single:score cyc M + 1=M.length
  inside:edge∈M
  missed:¬cyc.e edge
  pr:Profile G M cyc edge
def Choice.mixed (u:Choice G M):Nat:=
  let col:=u.pr.col
  score { u.cyc with e:=fun e=>u.cyc.e e∧
    ((col.red e.1∧col.blue e.2)∨(col.blue e.1∧col.red e.2)) } M
lemma Choice.bound (u:Choice G M):u.mixed ≤ M.length:=count_le _ _
def Shortest (u:Choice G M):Prop:=
  ∀C, Cycle G.adj C → Good M C → score C M + 1=M.length → u.cyc.size ≤ C.size
def Optimal (u:Choice G M):Prop:=
  Shortest u∧∀v:Choice G M, Shortest v → v.mixed ≤ u.mixed

-- 优先最小化圈长，再最大化双色匹配边的数量。
lemma choose_optimal (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (profile:BridgeProfile) (best:Best G M C) (one:score C M + 1=M.length):
    ∃u:Choice G M, Optimal u:=by
  let A:=fun D:Trc n=>Cycle G.adj D∧Good M D∧
    score D M + 1=M.length∧D.size ≤ C.size
  obtain ⟨D,⟨cy,gd,eq,bd⟩,minD⟩:=attain A (fun D=>C.size-D.size)
    C.size (fun _ _=>Nat.sub_le _ _) ⟨C,best.1,best.2.1,one,Nat.le_refl _⟩
  have same:score C M=score D M:=by omega
  have b:Best G M D:=⟨cy,gd,same ▸ best.2.2.1,
    fun E p q=>Nat.le_trans (best.2.2.2 E p q) (Nat.le_of_eq same)⟩
  obtain ⟨e,he,miss,uniq⟩:=missing eq
  obtain ⟨pr⟩:=profile h k mx b he miss uniq
  let u:Choice G M:=⟨D,e,b,eq,he,miss,pr⟩
  have su:Shortest u:=by
    intro E p q l
    change D.size ≤ E.size
    by_cases le:E.size ≤ C.size
    · have:=minD E ⟨p,q,l,le⟩
      omega
    · omega
  exact attain Shortest Choice.mixed M.length (fun v _=>v.bound) ⟨u,su⟩
def MarkedLink (G:Graph n) (M:Mat n) (u:Choice G M):=
  ∃x y P z w, Path (Minus G M) x y P∧u.pr.col.red x∧u.pr.col.blue y∧
    (∀t, P.v t → u.cyc.v t → t=x∨t=y)∧
    z≠x∧OnSegment G M u.cyc x z∧G.adj u.edge.1 z∧
    w≠y∧OnSegment G M u.cyc y w∧G.adj u.edge.2 w
lemma mark_link (u:Choice G M) (h:Link (Minus G M) u.cyc u.pr.col):
    MarkedLink G M u:=by
  obtain ⟨x,y,P,p,r,b,hp⟩:=h
  obtain ⟨z,nz,sz,ez⟩:=other_attachment (u.pr.redTwo x r)
  obtain ⟨w,nw,sw,ew⟩:=other_attachment (u.pr.blueTwo y b)
  exact ⟨x,y,P,z,w,p,r,b,hp,nz,sz,ez,nw,sw,ew⟩
def Exchange:Prop:=
  ∀{n} {G:Graph n} {M:Mat n}, Hyp G M → 3 ≤ M.length → 
    Maximal G M → ∀u:Choice G M, Optimal u → 
    Connected (Minus G M) → MarkedLink G M u → 
    Goal G M∨SpliceData G M
def Thm13:Prop:=
  ∀{n} {G:Graph n} {M:Mat n}, Hyp G M → 3 ≤ M.length → Half G M → Goal G M
def TwoEdgeCase:Prop:=
  ∀{n} {G:Graph n} {M:Mat n}, Hyp G M → M.length=2 → Goal G M
def LovaszWoodall:Prop:=
  ∀{n} {G:Graph n} {M:Mat n}, Hyp G M → Goal G M
lemma half_to_cycle (reduce:ReduceToOne) (profile:BridgeProfile)
    (exchange:Exchange):Thm13:=by
  intro n G M h k half
  apply Classical.byContradiction
  intro no
  obtain ⟨H,m,mx⟩:=maximal_exists no
  have hH:=h.mono m
  obtain ⟨C,best⟩:=best_exists (half.mono m)
  have l:=reduce hH k mx best
  obtain ⟨u,opt⟩:=choose_optimal hH k mx profile best l
  obtain ⟨t,_,eq⟩:=u.pr.balance
  have one:=u.single
  have conn:=hH.parity.resolve_left (by omega)
  have link:=link_exists u.pr.col conn
  exact mx.1 ((exchange hH k mx u opt conn (mark_link u link)).elim id splice_data)
end
end LW

namespace LW
variable {n:Nat} {G:Graph n} {P Q L:Trc n} {a b c d x y:V n}
lemma revP (p:Path G.adj a b P):Path G.adj b a P:=by
  induction p with
  | one=>exact .one _
  | @join a b c d U W p q e dis i j=>
    have eq:glue U W b c=glue W U c b:=by
      unfold glue
      congr 1
      · funext z
        exact propext or_comm
      · funext f
        rw [flip (e:=f) (a:=b) (b:=c), or_left_comm]
      · exact Nat.add_comm _ _
    rw [eq]
    exact .join j i (G.sym e) dis.symm
inductive Bypass (G:Graph n) (P Q:Trc n) (a c:V n):Prop
| edge:G.adj a c → Bypass G P Q a c
| via {x y:V n} {L:Trc n}:Path G.adj x y L → G.adj a x → G.adj y c → 
    Apart L.v P.v → Apart L.v Q.v → Bypass G P Q a c
def Joined (G:Graph n) (P Q:Trc n) (a c:V n) (T:Trc n):=
  (G.adj a c∧T=glue P Q a c)∨
  ∃x y L, Path G.adj x y L∧G.adj a x∧G.adj y c∧
    Apart L.v P.v∧Apart L.v Q.v∧T=glue (glue P L a x) Q y c
lemma rotate_keep (p:Path G.adj a b P) (q:Path G.adj c d Q)
    (dis:Apart P.v Q.v) (h:Bypass G P Q a c):
    ∃T, Path G.adj b d T∧(∀f, P.e f∨Q.e f → T.e f)∧
      (∀z, P.v z∨Q.v z → T.v z)∧Joined G P Q a c T:=by
  cases h with
  | edge e=>
    refine ⟨_,(revP p).join q e dis,?_,(fun _ h=>h),Or.inl ⟨e,rfl⟩⟩
    intro f hf
    exact Or.imp_right Or.inl hf
  | @via x y L r e t s u=>
    have v:Apart (glue P L a x).v Q.v:=by
      intro z hz hq
      exact Or.elim hz (fun hp=>dis z hp hq) (fun hl=>u z hl hq)
    refine ⟨_,((revP p).join r e s.symm).join q t v,?_,?_,Or.inr ⟨x,y,L,r,e,t,s,u,rfl⟩⟩
    · intro f hf
      exact Or.imp Or.inl Or.inl hf
    · intro z hz
      exact Or.imp_left Or.inl hz
namespace Hop
structure System (n:Nat) where
  piece:V n → Nat
  pos:V n → Nat
  pair:Nat → Prop
  next:Rel n
  seed:Bool → Reg n
variable {H:System n}
def Interior (H:System n) (U:Reg n) (v:V n):=
  ∃l r, U l∧U r∧H.piece l=H.piece v∧H.piece r=H.piece v∧
    H.pos l < H.pos r∧(H.pair (H.piece v)∨H.pos l < H.pos v∧H.pos v < H.pos r)
def Layer (H:System n) (s:Bool):Nat → Reg n
  | 0=>H.seed s
  | i+1=>fun u=>Layer H s i u∨∃v, Interior H (Layer H s i) v∧H.next u v
def Reached (H:System n) (s:Bool) (v:V n):=∃i, Layer H s i v
def First (H:System n) (s:Bool) (i:Nat) (u:V n):=
  Layer H s i u∧∀j, j < i → ¬Layer H s j u
lemma mono {i j:Nat} {s:Bool} (ij:i ≤ j) (h:Layer H s i a):
    Layer H s j a:=by
  induction ij with
  | refl=>exact h
  | step _ ih=>exact Or.inl ih
lemma first {s:Bool} {i:Nat} (h:Layer H s i a):
    ∃j, j ≤ i∧First H s j a:=by
  induction i with
  | zero=>exact ⟨0,by omega,h,by intro j hj;omega⟩
  | succ i ih=>
    by_cases u:Layer H s i a
    · obtain ⟨j,l,r⟩:=ih u
      exact ⟨j,by omega,r⟩
    · exact ⟨i+1,by omega,h,fun j l k=>u (mono (by omega) k)⟩
lemma origin {s:Bool} {i:Nat} (h:First H s (i+1) a):
    ∃v, Interior H (Layer H s i) v∧H.next a v:=by
  exact Or.resolve_left h.1 (h.2 i (by omega))
def Direct (H:System n) (x y:V n):=H.piece x=H.piece y∧x≠y
def Extra (H:System n) (x y:V n):=
  ∃z w, H.pair (H.piece x)∧Direct H x z∧
    ¬Reached H true z∧¬Reached H false z∧
    H.next z w∧H.piece x≠H.piece w∧Direct H w y
def Bad (H:System n) (x y:V n):=
  Direct H x y∨Extra H x y∨Extra H y x
def Failure (H:System n) (k:Nat):=
  ∃x y i j, Layer H true i x∧Layer H false j y∧Bad H x y∧i+j=k
lemma separate {i j:Nat} (small:∀k, k < i+1+j → ¬Failure H k)
    (u:Interior H (Layer H true i) a) (v:Layer H false j b):
    H.piece a≠H.piece b:=by
  intro eq
  obtain ⟨l,r,hl,hr,el,er,lt,_⟩:=u
  apply small (i+j) (by omega)
  by_cases ne:l=b
  · subst b
    exact ⟨r,l,i,j,hr,v,Or.inl ⟨er.trans (eq),fun e=>by subst r;omega⟩,rfl⟩
  · exact ⟨l,b,i,j,hl,v,Or.inl ⟨el.trans eq,ne⟩,rfl⟩
lemma pivot (p:V n → Nat) (s:Bool) (v:V n) (i:Nat)
    (has:∃w, H.piece w=H.piece v∧p w < p v∧Layer H s i w):
    ∃w j, H.piece w=H.piece v∧p w < p v∧j ≤ i∧First H s j w∧
      ∀z k, H.piece z=H.piece v → Layer H s k z → k < j → p v ≤ p z:=by
  induction i with
  | zero=>
    obtain ⟨w,e,t,h⟩:=has
    exact ⟨w,0,e,t,by omega,⟨h,by intro j hj;omega⟩,by intros;omega⟩
  | succ i ih=>
    by_cases old:∃w, H.piece w=H.piece v∧p w < p v∧Layer H s i w
    · obtain ⟨w,j,e,t,l,f,u⟩:=ih old
      exact ⟨w,j,e,t,by omega,f,u⟩
    obtain ⟨w,e,t,h⟩:=has
    refine ⟨w,i+1,e,t,by omega,⟨h,?_⟩,?_⟩
    · intro k lt m
      exact old ⟨w,e,t,mono (by omega) m⟩
    · intro z k eq m lt
      exact Nat.le_of_not_gt (fun g=>old ⟨z,eq,g,mono (by omega) m⟩)
def Footprint (H:System n) (D:Reg n):=
  ∀x y, D x → D y → x≠y → H.next x y
def Touch (H:System n) (D:Reg n) (s:Bool) (r:Nat):=
  (∀z, D z → H.seed s z)∨
    ∃k z, k < r∧D z∧Interior H (Layer H s k) z
abbrev Inv (n:Nat):=Bool → Nat → Nat → V n → V n → Trc n → Prop
variable {I:Inv n} {M:Mat n} {C:Trc n}
def State (G:Graph n) (H:System n) (I:Inv n) (s:Bool)
    (i j:Nat) (a b:V n) (P:Trc n):=
  Path G.adj a b P∧First H s i a∧First H (!s) j b∧I s i j a b P
def LocalCut (G:Graph n) (H:System n) (I:Inv n):=
  ∀s i j a b P, State G H I s (i+1) j a b P → 
    ∀v, Interior H (Layer H s i) v → H.next a v → 
    ∃w k U W, k ≤ i∧First H s k w∧Apart U.v W.v∧
      ((Path G.adj a w U∧Path G.adj v b W∧Bypass G U W a v)∨
       (Path G.adj v w U∧Path G.adj a b W∧Bypass G U W v a))∧
      ∀T, (Joined G U W a v T∨Joined G U W v a T) → Path G.adj w b T → (∀f, U.e f∨W.e f → T.e f) → 
        (∀z, U.v z∨W.v z → T.v z) → I s k j w b T
def SymInv (I:Inv n):=∀s i j a b P, I s i j a b P → I (!s) j i b a P
def Zero (G:Graph n) (H:System n) (I:Inv n):=
  ∃s a b P, State G H I s 0 0 a b P
lemma lower (cut:LocalCut G H I) {s:Bool} {i j:Nat}
    (h:State G H I s (i+1) j a b P):
    ∃w k T, k ≤ i∧State G H I s k j w b T:=by
  obtain ⟨v,u,e⟩:=origin h.2.1
  obtain ⟨w,k,U,W,l,f,dis,pieces,keep⟩:=cut _ _ _ _ _ _ h v u e
  rcases pieces with ⟨p,q,r⟩|⟨p,q,r⟩
  · obtain ⟨T,t,m,z,jt⟩:=rotate_keep p q dis r
    exact ⟨w,k,T,l,t,f,h.2.2.1,keep T (Or.inl jt) t m z⟩
  · obtain ⟨T,t,m,z,jt⟩:=rotate_keep p q dis r
    exact ⟨w,k,T,l,t,f,h.2.2.1,keep T (Or.inr jt) t m z⟩
lemma descent (cut:LocalCut G H I) (rev:SymInv I)
    {s:Bool} {i j:Nat} {a b:V n} {P:Trc n}
    (h:State G H I s i j a b P):Zero G H I:=by
  cases i with
  | succ i=>
    obtain ⟨w,k,T,le,t⟩:=lower cut h
    exact descent cut rev t
  | zero=>
    cases j with
    | zero=>exact ⟨_,_,_,_,h⟩
    | succ j=>
      have r:State G H I (!s) (j+1) 0 b a P:=
        ⟨revP h.1,h.2.2.1,by simp only [Bool.not_not];exact h.2.1,
          rev _ _ _ _ _ _ h.2.2.2⟩
      obtain ⟨w,k,T,le,t⟩:=lower cut r
      exact descent cut rev t
termination_by i+j
decreasing_by all_goals omega
def Start (G:Graph n) (H:System n) (I:Inv n):=
  ∀x y i j, First H true i x → First H false j y → Bad H x y → 
    (∀k, k < i+j → ¬Failure H k) → ∃P, State G H I true i j x y P
lemma start_min (init:Start G H I) {k:Nat} (fail:Failure H k):
    ∃i j a b P, State G H I true i j a b P:=by
  by_cases h:∃l, l < k∧Failure H l
  · obtain ⟨l,lt,f⟩:=h
    exact start_min init f
  have no:∀l, l < k → ¬Failure H l:=fun l t u=>h ⟨l,t,u⟩
  obtain ⟨a,b,i,j,p,q,bad,rfl⟩:=fail
  have u:First H true i a:=
    ⟨p,fun l t r=>no (l+j) (by omega) ⟨a,b,l,j,r,q,bad,rfl⟩⟩
  have v:First H false j b:=
    ⟨q,fun l t r=>no (i+l) (by omega) ⟨a,b,i,l,p,r,bad,rfl⟩⟩
  obtain ⟨P,t⟩:=init a b i j u v bad no
  exact ⟨i,j,a,b,P,t⟩
termination_by k
def Finish (G:Graph n) (H:System n) (I:Inv n) (M:Mat n) (C:Trc n):=
  ∀s a b P, State G H I s 0 0 a b P → 
    ∃x y Q, Path G.adj x y Q∧Apart P.v Q.v∧G.adj b x∧G.adj y a∧
      3 ≤ P.size + Q.size∧Good M (close (glue P Q b x) a y)∧
      score C M < score (close (glue P Q b x) a y) M
lemma hopping_of_local (best:Best G M C) (init:Start G H I)
    (cut:LocalCut G H I) (rev:SymInv I) (finish:Finish G H I M C)
    (u:Reached H true a) (v:Reached H false b):¬Bad H a b:=by
  intro bad
  obtain ⟨i,p⟩:=u
  obtain ⟨j,q⟩:=v
  obtain ⟨_,_,_,_,_,h⟩:=start_min init (k:=i+j) ⟨a,b,i,j,p,q,bad,rfl⟩
  obtain ⟨s,c,d,P,t⟩:=descent cut rev h
  obtain ⟨x,y,Q,r,sep,e,f,l,good,lt⟩:=finish _ _ _ _ t
  have cyc:Cycle G.adj (close (glue P Q d x) c y):=
    ⟨_,_,_,t.1.join r e sep,f,l,rfl⟩
  exact Nat.not_lt_of_ge (best.2.2.2 _ cyc good) lt
end Hop
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {f:Edge n} {a b c d x y z w:V n}
structure Ring (G:Graph n) (M:Mat n) where
  a:V n
  b:V n
  c:V n
  d:V n
  x:V n
  y:V n
  z:V n
  w:V n
  P:Trc n
  Q:Trc n
  U:Trc n
  W:Trc n
  p:Path G.adj a b P
  q:Path G.adj c d Q
  u:Path G.adj x y U
  t:Path G.adj z w W
  pq:Apart P.v Q.v
  pu:Apart P.v U.v
  pw:Apart P.v W.v
  qu:Apart Q.v U.v
  qw:Apart Q.v W.v
  uw:Apart U.v W.v
  bc:G.adj b c
  dx:G.adj d x
  yz:G.adj y z
  wa:G.adj w a
  cover:∀e∈M, P.e e∨Q.e e∨U.e e∨W.e e∨
    Same e b c∨Same e d x∨Same e y z∨Same e w a
lemma ring_cycle (r:Ring G M):Goal G M:=by
  have sep:Apart (glue r.P r.Q r.b r.c).v (glue r.U r.W r.y r.z).v:=by
    intro v h k
    rcases (show r.P.v v∨r.Q.v v from h) with i|i <;>
      rcases (show r.U.v v∨r.W.v v from k) with j|j
    · exact r.pu _ i j
    · exact r.pw _ i j
    · exact r.qu _ i j
    · exact r.qw _ i j
  have p:=(r.p.join r.q r.bc r.pq).join (r.u.join r.t r.yz r.uw) r.dx sep
  refine ⟨_,⟨_,_,_,p,r.wa,?_,rfl⟩,?_⟩
  · have:=r.p.size_pos
    have:=r.q.size_pos
    have:=r.u.size_pos
    simp only [glue];omega
  · intro e he
    rcases r.cover e he with l|l|l|l|l|l|l|l
    · exact Or.inl (Or.inl (Or.inl l))
    · exact Or.inl (Or.inl (Or.inr (Or.inl l)))
    · exact Or.inl (Or.inr (Or.inl (Or.inl l)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl l))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr l)))
    · exact Or.inl (Or.inr (Or.inr l))
    · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr l))))
    · exact Or.inr (flip.mp l)
structure Marks (n:Nat) where
  left:List (V n)
  right:List (V n)
  ln:left.Nodup
  rn:right.Nodup
  ll:left.length ≤ 2
  rl:right.length ≤ 2
lemma single_mark (l:List (V n)) (nd:l.Nodup) (all:∀x∈l, x=a):
    l.length ≤ 1:=by
  cases l with
  | nil=>simp
  | cons x xs=>
    cases xs with
    | nil=>simp
    | cons y ys=>
      have e:=(all x (by simp)).trans (all y (by simp)).symm
      subst y
      simp at nd
def Conflict (G:Graph n) (M:Mat n) (r:Marks n):=
  ∀x∈r.left, ∀y∈r.right, x≠y → Nonempty (Ring G M)
lemma mark_bound (no:¬Goal G M) (r:Marks n) (h:Conflict G M r):
    r.left.length + r.right.length ≤ 2:=by
  have eq:∀x∈r.left, ∀y∈r.right, x=y:=by
    intro x hx y hy
    apply Classical.byContradiction
    intro ne
    obtain ⟨t⟩:=h x hx y hy ne
    exact no (ring_cycle t)
  have l:=r.ll
  have k:=r.rl
  cases u:r.left with
  | nil=>simpa using k
  | cons x xs=>
    cases v:r.right with
    | nil=>simpa [u] using l
    | cons y ys=>
      have hx:x∈r.left:=by simp [u]
      have hy:y∈r.right:=by simp [v]
      have t:=single_mark _ r.ln (fun z hz=>eq z hz y hy)
      have s:=single_mark _ r.rn (fun z hz=>(eq x hx z hz).symm)
      rw [u] at t
      rw [v] at s
      omega
def tally (L:List (Marks n)) (side:Marks n → List (V n)):=
  (L.map fun r=>(side r).length).sum
lemma mark_sum (no:¬Goal G M) (L:List (Marks n))
    (h:∀r∈L, Conflict G M r):
    tally L Marks.left + tally L Marks.right ≤ 2*L.length:=by
  induction L with
  | nil=>simp [tally]
  | cons r rs ih=>
    have t:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    have u:=mark_bound no r (h r (by simp))
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons] at *
    omega
def Shared (G:Graph n) (f:Edge n):=∃x, G.adj f.1 x∧G.adj f.2 x
def IsBridge (G:Graph n) (C:Trc n) (f:Edge n):=
  ∀P, Path (Minus G [f]) f.1 f.2 P → ¬Apart P.v C.v
structure BridgeTally (G:Graph n) (f:Edge n) (q:Nat) where
  red:Nat
  blue:Nat
  other:Nat
  total:q=red + blue + other
  positive:0 < red
  redCut:q ≤ 2*red + other
  blueCut:q ≤ 2*blue + other
  common:0 < other → q=2*red + other → q=2*blue + other → Shared G f
lemma balanced {q:Nat} (t:BridgeTally G f q) (no:¬Shared G f):
    t.red=t.blue∧t.other=0∧q=2*t.red:=by
  have a:=t.total
  have b:=t.redCut
  have c:=t.blueCut
  have z:¬0 < t.other:=fun h=>no (t.common h (by omega) (by omega))
  omega
structure Segments (G:Graph n) (M:Mat n) (C:Trc n) (f:Edge n):Prop where
  block:IsBridge G C f∨Shared G f
  count:IsBridge G C f → Nonempty (BridgeTally G f (score C M))
  both:(∃x, Attach G M C x f.1)∧(∃y, Attach G M C y f.2)
  types:IsBridge G C f → ∀x, C.v x → 
    (Attach G M C x f.1∨Attach G M C x f.2)∧
    (Attach G M C x f.1 → Attach G M C x f.2 → Shared G f)∧
    (Attach G M C x f.1 → TwoAttachments G M C x f.1∨Shared G f)∧
    (Attach G M C x f.2 → TwoAttachments G M C x f.2∨Shared G f)
lemma segment_self (h:C.v x):OnSegment G M C x x:=⟨h,h,_,.one x⟩
lemma attach_on {t:V n} (h:Attach G M C x t):C.v x:=by
  obtain ⟨_,h,_⟩:=h
  exact h.1
lemma corollary47 (s:Segments G M C f) (no:¬Shared G f):
    Nonempty (Profile G M C f):=by
  obtain ⟨t⟩:=s.count (s.block.resolve_right no)
  have eq:=(balanced t no).2.2
  have types:=s.types (s.block.resolve_right no)
  let col:Colors C:={
    red:=fun x=>Attach G M C x f.1
    blue:=fun x=>Attach G M C x f.2
    apart:=fun x a b=>no ((types x (attach_on a)).2.1 a b)
    part:=fun x=>⟨fun hx=>(types x hx).1,fun h=>h.elim attach_on attach_on⟩
    left:=s.both.1
    right:=s.both.2 }
  exact ⟨⟨col,⟨t.red,t.positive,eq⟩,fun _=>Iff.rfl,fun _=>Iff.rfl,
    fun x h=>((types x (attach_on h)).2.2.1 h).resolve_right no,
    fun x h=>((types x (attach_on h)).2.2.2 h).resolve_right no,
    fun x h e=>⟨x,segment_self h,e⟩,fun x h e=>⟨x,segment_self h,e⟩,
    s.block.resolve_right no⟩⟩
def Distribution (L:List (Marks n)) (side:Marks n → List (V n)):=
  ∃singles doubles lost, L.length=singles + doubles + lost∧
    tally L side=singles + 2*doubles∧
    ((lost=0∧2 ≤ doubles)∨∃d, lost + 1=d∧d ≤ doubles)
lemma mark_lower {L:List (Marks n)} {side:Marks n → List (V n)}
    (dist:Distribution L side):L.length + 1 ≤ tally L side:=by
  obtain ⟨singles,doubles,lost,l,t,h⟩:=dist
  rcases h with h|⟨d,u,v⟩ <;> omega
def MarkWitness (G:Graph n) (M:Mat n) (q:Nat):=
  ∃L:List (Marks n), L.length=q-2∧(∀r∈L, Conflict G M r)∧
    Distribution L Marks.left∧Distribution L Marks.right
lemma no_common_of_witness (no:¬Goal G M) {q:Nat} (lo:2 ≤ q)
    (h:Shared G f → Nonempty (Ring G M)∨MarkWitness G M q):¬Shared G f:=by
  intro sh
  rcases h sh with r|⟨L,l,u,v,w⟩
  · obtain ⟨r⟩:=r
    exact no (ring_cycle r)
  · have:=mark_sum no L u
    rw [l] at this
    have a:=mark_lower v
    have b:=mark_lower w
    exact retained_marks lo (by omega:q-1 ≤ tally L Marks.left) (by omega:q-1 ≤ tally L Marks.right) this
def Structure45:Prop:=
  ∀{n} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → 
    f∈M → ¬C.e f → (∀g∈M, ¬C.e g → g=f) → Segments G M C f
def Comparison46:Prop:=
  ∀{n} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → 
    f∈M → ¬C.e f → (∀g∈M, ¬C.e g → g=f) → Segments G M C f → 
    Shared G f → Nonempty (Ring G M)∨MarkWitness G M (score C M)
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n}
  {u:Choice G M}
lemma one_missing_score (nd:M.Nodup) (m:f∈M) (miss:¬C.e f)
    (all:∀g∈M, g≠f → C.e g):score C M + 1=M.length:=by
  induction M with
  | nil=>simp at m
  | cons x xs ih=>
    obtain ⟨no,d⟩:=List.nodup_cons.mp nd
    rw [score,List.length_cons]
    by_cases h:x=f
    · subst x
      have h:Through xs C:=by
        intro g hg
        exact all g (by simp [hg]) (fun e=>no (e ▸ hg))
      rw [if_neg miss,full_iff.mpr h]
      omega
    · have t:=ih d ((List.mem_cons.mp m).resolve_left (Ne.symm h))
        (fun g hg=>all g (List.mem_cons_of_mem _ hg))
      rw [if_pos (all x (by simp) h)]
      omega
lemma matching_nd (h:IsMatching G M):M.Nodup:=
  h.2.imp (by intro a b t e;subst b;exact t.1 rfl)
lemma Choice.off (u:Choice G M):¬u.cyc.v u.edge.1∧¬u.cyc.v u.edge.2:=
  (u.best.2.1 _ u.inside).resolve_left u.missed
structure Tail (G:Graph n) (a f x s:V n) (excess:Nat) where
  atPos:Nat → V n
  zero:atPos 0=f
  one:atPos 1=x
  last:atPos (excess+1)=s
  second:∃i, i < excess+1∧G.adj a (atPos i)
lemma tail_tight {a b x s:V n} {k:Nat} (r:Tail G a b x s k) (h:k=0):
    s=x∧G.adj a b:=by
  subst k
  obtain ⟨i,lt,adj⟩:=r.second
  have z:i=0:=by omega
  rw [z,r.zero] at adj
  exact ⟨r.last.symm.trans r.one,adj⟩
structure Cut (u:Choice G M) (f:Edge n) where
  s:V n
  t:V n
  P:Trc n
  left:Nat
  right:Nat
  path:Path G.adj t s P
  part:∀v, P.v v → u.cyc.v v
  size:u.cyc.size=P.size + 2 + left + right
  inc:f∈M
  seen:u.cyc.e f
  excludes:¬P.v f.1∧¬P.v f.2
  kept:∀g∈M, g≠f → g≠u.edge → P.e g
  se:G.adj s u.edge.1
  et:G.adj u.edge.2 t
  x:V n
  y:V n
  tailL:Tail G u.edge.1 f.1 x s left
  tailR:Tail G u.edge.2 f.2 y t right
def Cut.newCycle (r:Cut u f):Trc n:=
  close (glue r.P (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2)
    r.s u.edge.1) r.t u.edge.2
lemma Cut.swap (r:Cut u f) (h:Hyp G M):
    Cycle G.adj r.newCycle∧Good M r.newCycle∧
    score r.newCycle M + 1=M.length∧¬r.newCycle.e f∧
    r.newCycle.size=r.P.size + 2:=by
  have e:=h.mat.1 u.edge u.inside
  have sep:Apart (point u.edge.1).v (point u.edge.2).v:=by
    intro z a b
    have eq:u.edge.1=u.edge.2:=Eq.trans (Eq.symm a) b
    rw [eq] at e
    exact G.ir _ e
  have q:=(Path.one _).join (.one _) e sep
  have dis:Apart r.P.v (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2).v:=by
    intro z hz t
    change z=u.edge.1∨z=u.edge.2 at t
    rcases t with eq|eq
    · exact u.off.1 (eq ▸ r.part z hz)
    · exact u.off.2 (eq ▸ r.part z hz)
  have cy:Cycle G.adj r.newCycle:=by
    exact ⟨_,_,_,r.path.join q r.se dis,r.et,by
      have:=r.path.size_pos
      simp only [glue,point];omega,rfl⟩
  have outside:∀z, u.cyc.v z → ¬r.P.v z → ¬r.newCycle.v z:=by
    intro z hz hp t
    change r.P.v z∨z=u.edge.1∨z=u.edge.2 at t
    rcases t with w|w|w
    · exact hp w
    · exact u.off.1 (w ▸ hz)
    · exact u.off.2 (w ▸ hz)
  have old:=u.best.1.inc r.seen
  have off:=And.intro (outside _ old.1 r.excludes.1) (outside _ old.2 r.excludes.2)
  have miss:¬r.newCycle.e f:=fun he=>off.1 (cy.inc he).1
  have keep:∀g∈M, g≠f → r.newCycle.e g:=by
    intro g hg ne
    by_cases eq:g=u.edge
    · subst g
      exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact Or.inl (Or.inl (r.kept g hg ne eq))
  have good:Good M r.newCycle:=by
    intro g hg
    by_cases eq:g=f
    · subst g;exact Or.inr off
    · exact Or.inl (keep g hg eq)
  exact ⟨cy,good,one_missing_score (matching_nd h.mat) r.inc miss keep,miss,rfl⟩
lemma switch48 (h:Hyp G M) (short:Shortest u) (r:Cut u f):
    r.s=r.x∧r.t=r.y∧G.adj u.edge.1 f.1∧G.adj u.edge.2 f.2∧
    G.adj u.edge.1 r.x∧G.adj u.edge.2 r.y∧r.newCycle.size=u.cyc.size∧
    ∀D, Cycle G.adj D → Good M D → score D M + 1=M.length → 
      r.newCycle.size ≤ D.size:=by
  obtain ⟨cy,g,k,_,l⟩:=r.swap h
  have m:=short _ cy g k
  have t:=r.size
  obtain ⟨a,e⟩:=tail_tight r.tailL (by omega)
  obtain ⟨b,d⟩:=tail_tight r.tailR (by omega)
  have same:r.newCycle.size=u.cyc.size:=by omega
  exact ⟨a,b,e,d,a ▸ G.sym r.se,b ▸ r.et,same,fun D p q w=>
    Nat.le_trans (Nat.le_of_eq same) (short D p q w)⟩
lemma switched_choice (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (short:Shortest u) (r:Cut u f):
    ∃v:Choice G M, v.cyc=r.newCycle∧v.edge=f∧Shortest v:=by
  obtain ⟨cy,g,l,miss,_⟩:=r.swap h
  have a:=u.single
  have eq:score u.cyc M=score r.newCycle M:=by omega
  have b:Best G M r.newCycle:=⟨cy,g,eq ▸ u.best.2.2.1,fun D p q=>
    Nat.le_trans (u.best.2.2.2 D p q) (Nat.le_of_eq eq)⟩
  obtain ⟨e,_,_,uniq⟩:=missing l
  have fe:=uniq f r.inc miss
  obtain ⟨pr⟩:=bp h k mx b r.inc miss (fun x i m=>(uniq x i m).trans fe.symm)
  exact ⟨⟨_,_,b,l,r.inc,miss,pr⟩,rfl,rfl,(switch48 h short r).2.2.2.2.2.2.2⟩
def Stable (G:Graph n) (M:Mat n) (d q:Nat) (before after:Prop):=
  (d=2∧∃i, (before↔2*i < q)∧(after↔2*i < q))∨
  (before → ¬after → Nonempty (Ring G M))
lemma stable_color {d q:Nat} {A B:Prop} (mx:Maximal G M)
    (h:Stable G M d q A B) (a:A):B:=by
  rcases h with ⟨_,i,p,t⟩|r
  · exact t.mpr (p.mp a)
  · apply Classical.byContradiction
    intro b
    obtain ⟨w⟩:=r a b
    exact mx.1 (ring_cycle w)
lemma local49 {v:Choice G M} {g:Edge n} (h:Hyp G M) (mx:Maximal G M)
    (short:Shortest v) (vf:v.edge=f) (r:Cut u g)
    (red:u.pr.col.red g.1) (blue:u.pr.col.blue g.2)
    (left:Stable G M u.mixed (score u.cyc M) (u.pr.col.red g.1) (v.pr.col.red g.1))
    (right:Stable G M u.mixed (score u.cyc M) (u.pr.col.blue g.2) (v.pr.col.blue g.2))
    (openG:v.pr.col.red g.1 → v.pr.col.blue g.2 → 
      ∃t:Cut v g, (r.x≠f.1 → r.x≠f.2 → t.x=r.x)∧
        (r.y≠f.1 → r.y≠f.2 → t.y=r.y)):
    (r.x≠f.1 → r.x≠f.2 → G.adj f.1 r.x)∧
    (r.y≠f.1 → r.y≠f.2 → G.adj f.2 r.y):=by
  obtain ⟨t,x,y⟩:=openG (stable_color mx left red) (stable_color mx right blue)
  obtain ⟨_,_,_,_,a,b,_⟩:=switch48 h short t
  rw [vf] at a b
  exact ⟨fun p q=>(x p q) ▸ a,fun p q=>(y p q) ▸ b⟩
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M N:Mat n} {u:Choice G M}
  {f g:Edge n} {C P Q:Trc n}
lemma path_flip_edge {a b x y:V n} {R:Rel n} (p:Path R x y P):
    P.e (a,b) → P.e (b,a):=by
  induction p with
  | one=>exact fun h=>False.elim h
  | @join x z w y U W r s _ _ i j=>
    intro h
    change U.e (a,b)∨W.e (a,b)∨Same (a,b) z w at h
    rcases h with h|h|⟨l,t⟩|⟨l,t⟩
    · exact Or.inl (i h)
    · exact Or.inr (Or.inl (j h))
    · exact Or.inr (Or.inr (Or.inr ⟨t,l⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t,l⟩))
def Represents (N M:Mat n):=∀f∈M, ∃g∈N, Same f g.1 g.2
lemma transfer (rep:Represents N M) (goal:Goal G N):Goal G M:=by
  obtain ⟨C,cy,cov⟩:=goal
  refine ⟨C,cy,?_⟩
  rintro ⟨a,b⟩ h
  obtain ⟨⟨x,y⟩,m,t⟩:=rep _ h
  change (a=x∧b=y)∨(a=y∧b=x) at t
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact cov _ m
  · obtain ⟨c,d,P,p,_,_,rfl⟩:=cy
    have e:P.e (b,a)∨Same (b,a) c d:=cov _ m
    rcases e with l|⟨l,k⟩|⟨l,k⟩
    · exact Or.inl (path_flip_edge p l)
    · exact Or.inr (Or.inr ⟨k,l⟩)
    · exact Or.inr (Or.inl ⟨k,l⟩)
structure WrongWay (u:Choice G M) (X F T:V n) where
  z:V n
  P:Trc n
  Q:Trc n
  p:Path G.adj X z P
  q:Path G.adj F T Q
  insideP:∀v, P.v v → u.cyc.v v
  insideQ:∀v, Q.v v → u.cyc.v v
  dis:Apart P.v Q.v
  wrong:G.adj z F
  retained:∀e∈M, e≠u.edge → P.e e∨Q.e e
lemma wrong_ring {a b X F T:V n} (h:Hyp G M)
    (order:Same u.edge a b) (tx:G.adj a T) (bx:G.adj b X)
    (r:WrongWay u X F T):Nonempty (Ring G M):=by
  have e:=h.mat.1 u.edge u.inside
  have ends:G.adj a b∧¬u.cyc.v a∧¬u.cyc.v b:=by
    rcases order with ⟨l,k⟩|⟨l,k⟩
    · subst a;subst b;exact ⟨e,u.off⟩
    · subst a;subst b;exact ⟨G.sym e,u.off.2,u.off.1⟩
  obtain ⟨ab,na,nb⟩:=ends
  have sep:∀(P:Trc n) (c:V n), (∀v, P.v v → u.cyc.v v) → 
        ¬u.cyc.v c → Apart P.v (point c).v:=by
    intro P c inside no z hz eq
    change z=c at eq
    subst c
    exact no (inside z hz)
  have dis:Apart (point a).v (point b).v:=by
    intro z t v
    have eq:a=b:=Eq.trans (Eq.symm t) v
    rw [eq] at ab
    exact G.ir _ ab
  refine ⟨⟨X,r.z,F,T,a,a,b,b,r.P,r.Q,point a,point b,r.p,r.q,.one _,.one _,
    r.dis,sep _ _ r.insideP na,sep _ _ r.insideP nb,sep _ _ r.insideQ na,
    sep _ _ r.insideQ nb,dis,r.wrong,G.sym tx,ab,bx,?_⟩⟩
  intro g hg
  by_cases eq:g=u.edge
  · subst g
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl order))))))
  · exact Or.imp_right Or.inl (r.retained g hg eq)
def ColorData (u:Choice G M) (X F T:V n) (before after:Prop):=
  (u.mixed=2∧∃i, (before↔2*i < score u.cyc M)∧
     (after↔2*i < score u.cyc M))∨
  (before → ¬after → Nonempty (WrongWay u X F T))
lemma stabilize {a b X F T:V n} {A B:Prop} (h:Hyp G M)
    (order:Same u.edge a b) (tx:G.adj a T) (bx:G.adj b X)
    (cd:ColorData u X F T A B):Stable G M u.mixed (score u.cyc M) A B:=by
  rcases cd with t|t
  · exact Or.inl t
  right
  intro z l
  obtain ⟨w⟩:=t z l
  exact wrong_ring h order tx bx w
structure PairOrder (r:Cut u f) (t:Cut u g):Prop where
  red:u.pr.col.red g.1
  blue:u.pr.col.blue g.2
  after:∀v:Choice G M, v.cyc=r.newCycle → v.edge=f → Shortest v → 
    ColorData u r.y f.2 g.1 (u.pr.col.red g.1) (v.pr.col.red g.1)∧
    ColorData u r.x f.1 g.2 (u.pr.col.blue g.2) (v.pr.col.blue g.2)∧
    (v.pr.col.red g.1 → v.pr.col.blue g.2 → 
      ∃t':Cut v g, (t.x≠f.1 → t.x≠f.2 → t'.x=t.x)∧
        (t.y≠f.1 → t.y≠f.2 → t'.y=t.y))
lemma cross (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (short:Shortest u) {r:Cut u f} {t:Cut u g}
    (order:PairOrder r t):t.x≠f.1 → t.x≠f.2 → G.adj f.1 t.x:=by
  obtain ⟨v,eq,ve,s⟩:=switched_choice h k mx bp short r
  obtain ⟨l,b,o⟩:=order.after v eq ve s
  obtain ⟨_,_,_,_,ax,byy,_⟩:=switch48 h short r
  obtain ⟨_,_,ag,bg,_⟩:=switch48 h short t
  have left:=stabilize h (Or.inl ⟨rfl,rfl⟩) ag byy l
  have right:=stabilize h (Or.inr ⟨rfl,rfl⟩) bg ax b
  exact (local49 h mx s ve t order.red order.blue left right o).1
structure TwoArcs (u:Choice G M) where
  f:Edge n
  g:Edge n
  r:Cut u f
  t:Cut u g
  fg:PairOrder r t
  gf:PairOrder t r
  y:V n
  alt:y=t.x∨y=u.edge.1
  P:Trc n
  Q:Trc n
  p:Path G.adj r.x f.1 P
  q:Path G.adj y g.1 Q
  lp:3 ≤ P.size
  lq:3 ≤ Q.size
  dis:Apart P.v Q.v
  ep:P.v f.2
  eq:Q.v g.2
  freeP:∀e∈M, ¬Same e r.x f.1
  freeQ:∀e∈M, ¬Same e y g.1
  cover:Covers M (close P r.x f.1) (close Q y g.1)
def ArcConstruction:Prop:=
  ∀{n} {G:Graph n} {M:Mat n}, Hyp G M → 3 ≤ M.length → 
    Maximal G M → ∀u:Choice G M, Optimal u → Connected (Minus G M) → 
    MarkedLink G M u → Nonempty (Ring G M)∨
    ∃N:Mat n, Represents N M∧Hyp G N∧3 ≤ N.length∧Maximal G N∧
      ∃v:Choice G N, Optimal v∧Nonempty (TwoArcs v)
def HopReady {n:Nat} (G:Graph n) (M:Mat n) (C:Trc n):=
  ∀(H:Hop.System n) (I:Hop.Inv n), Hop.Start G H I → Hop.LocalCut G H I → 
    Hop.SymInv I → Hop.Finish G H I M C → ∀a b,
    Hop.Reached H true a → Hop.Reached H false b → ¬Hop.Bad H a b
lemma ready (best:Best G M C):HopReady G M C:=by
  intro H I i c s f a b p q
  exact Hop.hopping_of_local best i c s f p q
def RemainingReduction:Prop:=
  ∀{n} {G:Graph n} {M:Mat n} {C:Trc n}, Hyp G M → 
    3 ≤ M.length → Maximal G M → Best G M C → HopReady G M C → 
    score C M + 1=M.length
end LW

namespace LW
variable {n:Nat} {G:Graph n} {a b c d x y:V n} {P Q:Trc n}
lemma propagate (F:Reg n) (step:∀u v, G.adj u v → F u → F v)
    (p:Path G.adj a b P) (h:F a):F b:=by
  induction p with
  | one=>exact h
  | join _ _ e _ i j=>exact j (step _ _ e (i h))
lemma fork (p:Path G.adj a b P) (hx:P.v x):
    ∃U W, Path G.adj a x U∧Path G.adj b x W∧
    (∀z, U.v z → P.v z)∧(∀z, W.v z → P.v z)∧
    ∀z, U.v z → W.v z → z=x:=by
  induction p with
  | one a=>
    change x=a at hx
    subst x
    exact ⟨_,_,.one a,.one a,fun _ h=>h,fun _ h=>h,fun _ h _=>h⟩
  | @join a b c d P Q p q e dis i j=>
    change P.v x∨Q.v x at hx
    rcases hx with h|h
    · obtain ⟨U,W,u,w,s,t,l⟩:=i h
      have r:Apart Q.v W.v:=fun z h k=>dis z (t z k) h
      refine ⟨_,_,u,(revP q).join w (G.sym e) r,fun z h=>Or.inl (s z h),?_,?_⟩
      · intro z hz
        exact Or.elim hz Or.inr (fun k=>Or.inl (t z k))
      · intro z hz hh
        exact Or.elim hh (fun k=>(dis z (s z hz) k).elim) (l z hz)
    · obtain ⟨U,W,u,w,s,t,l⟩:=j h
      have r:Apart P.v U.v:=fun z h k=>dis z h (s z k)
      refine ⟨_,_,p.join u e r,w,?_,fun z h=>Or.inr (t z h),?_⟩
      · intro z hz
        exact Or.elim hz Or.inl (fun k=>Or.inr (s z k))
      · intro z hz hh
        exact Or.elim hz (fun k=>(dis z k (t z hh)).elim) (fun k=>l z k hh)
def Avoid (G:Graph n) (a v:V n) (Q:Trc n):=
  ∃R, Path G.adj a v R∧Apart R.v Q.v
lemma Avoid.step (h:Avoid G a x Q) (e:G.adj x y) (no:¬Q.v y):
    Avoid G a y Q:=by
  obtain ⟨R,r,s⟩:=h
  by_cases hy:R.v y
  · obtain ⟨U,_,p,_,sub,_⟩:=r.splitAtVertex y hy
    exact ⟨_,p,fun z h=>s z (sub z h)⟩
  have d:Apart R.v (point y).v:=by
    intro z hz he
    exact hy ((show z=y from he) ▸ hz)
  refine ⟨_,r.join (.one y) e d,?_⟩
  intro z h k
  exact Or.elim h (fun l=>s z l k) (fun l=>no ((show z=y from l) ▸ k))
lemma arm (p:Path G.adj a x P) (dis:∀z, P.v z → Q.v z → z=x)
    (hv:P.v y) (ne:y≠x):Avoid G a y Q:=by
  obtain ⟨U,W,u,w,s,_,l⟩:=fork p hv
  refine ⟨_,u,?_⟩
  intro z hz hq
  have eq:=dis z (s z hz) hq
  subst z
  exact ne (l x hz w.ends.1).symm
lemma eitherArm (conn:KConnected G 2)
    (p:Path G.adj a x P) (q:Path G.adj b x Q)
    (dis:∀z, P.v z → Q.v z → z=x) (ab:a≠b) (ne:y≠x):
    Avoid G a y Q∨Avoid G b y P:=by
  let F:Reg n:=fun v=>Avoid G a v Q∨Avoid G b v P
  have init:∃z, z≠x∧F z:=by
    by_cases ax:a=x
    · exact ⟨b,by exact fun e=>ab (ax.trans e.symm),Or.inr (arm q (fun z u v=>dis z v u) q.ends.1 (by exact fun e=>ab (ax.trans e.symm)))⟩
    exact ⟨a,ax,Or.inl (arm p dis p.ends.1 ax)⟩
  obtain ⟨z,zx,hz⟩:=init
  obtain ⟨T,t,out⟩:=conn.2 [x] (by simp) z y (by simp [zx]) (by simp [ne])
  have go:∀{i j R}, Path G.adj i j R → (∀v, R.v v → v∉[x]) → F i → F j:=by
    intro i j R r
    induction r with
    | one=>exact fun _ h=>h
    | @join i u v j U V l r e _ ih jh=>
      intro h hi
      apply jh (fun w hw=>h w (Or.inr hw))
      have vx:v≠x:=by simpa using h v (Or.inr r.ends.1)
      by_cases vp:P.v v
      · exact Or.inl (arm p dis vp vx)
      by_cases vq:Q.v v
      · exact Or.inr (arm q (fun z t s=>dis z s t) vq vx)
      exact Or.imp (fun k=>Avoid.step k e vq) (fun k=>Avoid.step k e vp)
        (ih (fun w hw=>h w (Or.inl hw)) hi)
  exact go t out hz
def OnRoute (G:Graph n) (a b x:V n):=∃T, Path G.adj a b T∧T.v x
lemma forceEdge (conn:KConnected G 2) (ab:a≠b)
    (h:OnRoute G a b x) (e:G.adj x y):
    ∃T, Path G.adj a b T∧T.e (x,y):=by
  obtain ⟨T,t,hx⟩:=h
  obtain ⟨U,W,p,q,_,_,s⟩:=fork t hx
  have ne:y≠x:=by intro he;subst y;exact G.ir _ e
  rcases eitherArm conn p q s ab ne with ⟨R,r,d⟩|⟨R,r,d⟩
  · exact ⟨_,r.join (revP q) (G.sym e) d,Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))⟩
  · exact ⟨_,p.join (revP r) e d.symm,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩
lemma path_through_edge (conn:KConnected G 2) (ab:a≠b) (e:G.adj x y):
    ∃T, Path G.adj a b T∧T.e (x,y):=by
  obtain ⟨P,p,_⟩:=conn.2 [] (by simp) a b (by simp) (by simp)
  obtain ⟨Q,q,_⟩:=conn.2 [] (by simp) a x (by simp) (by simp)
  have step:∀u v, G.adj u v → OnRoute G a b u → OnRoute G a b v:=by
    intro u v uv hu
    obtain ⟨R,r,hr⟩:=forceEdge conn ab hu uv
    exact ⟨_,r,(r.inc hr).2⟩
  exact forceEdge conn ab (propagate _ step q ⟨_,p,p.ends.1⟩) e

-- 两条匹配边的情形，经过第二条边的路用第一条边闭合。
lemma two_case_closed:TwoEdgeCase:=by
  intro n G M h k
  match M with
  | [f,g]=>
    have hf:=h.mat.1 f (by simp)
    have hg:=h.mat.1 g (by simp)
    have ab:f.1≠f.2:=fun eq=>G.ir _ (eq ▸ hf:G.adj f.2 f.2)
    have ds:=h.mat.2
    simp at ds
    have co:=h.conn
    rw [k] at co
    obtain ⟨P,p,hit⟩:=path_through_edge co ab hg
    have size:3 ≤ P.size:=by
      obtain ⟨U,W,u,w,s,t,l⟩:=p.splitAtVertex g.1 (p.inc hit).1
      have:=u.size_two ds.1
      have:=w.size_two (Ne.symm ds.2.2.1)
      omega
    refine ⟨_,⟨_,_,_,p,G.sym hf,size,rfl⟩,?_⟩
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inl hit
  | []=>contradiction
  | [_]=>simp at k
  | _::_::_::_=>simp at k
end LW
namespace LW.Hop
variable {n:Nat} {G:Graph n} {H:System n} {I:Inv n}
  {a b:V n} {P:Trc n} {s:Bool} {i j:Nat}
def CutV4 (G:Graph n) (H:System n) (I:Inv n):=
  ∀s i j a b P, State G H I s (i+1) j a b P → 
    ∀v, Interior H (Layer H s i) v → H.next a v → 
    ∃w k U W, H.piece w=H.piece v∧k ≤ i∧First H s k w∧Apart U.v W.v∧
      ((Path G.adj a w U∧Path G.adj v b W∧Bypass G U W a v)∨
       (Path G.adj v w U∧Path G.adj a b W∧Bypass G U W v a))∧
      ∀T, (Joined G U W a v T∨Joined G U W v a T) → Path G.adj w b T → (∀f, U.e f∨W.e f → T.e f) → 
        (∀z, U.v z∨W.v z → T.v z) → I s k j w b T
def SeedsOK (H:System n):=
  (∀x, H.seed true x → ¬H.pair (H.piece x))∧
  (∀x y, H.seed true x → H.seed false y → ¬H.pair (H.piece x) → ¬Direct H x y)
def Fresh (H:System n) (s:Bool) (a b:V n):=
  ¬H.seed (!s) a∨¬H.seed s b
lemma no_direct_seed (h:SeedsOK H) (x:H.seed true a)
    (y:H.seed false b):¬Direct H a b:=h.2 _ _ x y (h.1 _ x)
lemma fresh_initial (h:SeedsOK H) (x:H.seed true a)
    (y:H.seed false b) (bad:Bad H a b):Fresh H true a b:=by
  rcases bad with d|⟨_,_,r,_⟩|⟨_,_,r,_⟩
  · exact (no_direct_seed h x y d).elim
  · exact (h.1 a x r).elim
  · exact Or.inr (fun t=>h.1 b t r)
def MinimalBound (H:System n) (m:Nat):=
  ∀k, k < m → ¬Failure H k
lemma pivot_fresh {w v:V n}
    (mn:MinimalBound H (i+1+j)) (u:Interior H (Layer H s i) v)
    (eq:H.piece w=H.piece v):¬H.seed (!s) w:=by
  intro seed
  obtain ⟨l,r,hl,hr,el,er,lt,_⟩:=u
  have d:∃t, Layer H s i t∧Direct H t w:=by
    by_cases e:l=w
    · subst w
      exact ⟨r,hr,er.trans eq.symm,fun k=>by subst r;omega⟩
    exact ⟨l,hl,el.trans eq.symm,e⟩
  obtain ⟨t,ht,ep,ne⟩:=d
  cases s
  · exact mn (0+i) (by omega) ⟨w,t,0,i,seed,ht,Or.inl ⟨ep.symm,ne.symm⟩,rfl⟩
  · exact mn (i+0) (by omega) ⟨t,w,i,0,ht,seed,Or.inl ⟨ep,ne⟩,rfl⟩
lemma step_v4 (cut:CutV4 G H I) (mn:MinimalBound H (i+1+j))
    (h:State G H I s (i+1) j a b P):
    ∃w k T, k ≤ i∧State G H I s k j w b T∧¬H.seed (!s) w:=by
  obtain ⟨v,u,e⟩:=origin h.2.1
  obtain ⟨w,k,U,W,eq,l,f,dis,pieces,keep⟩:=cut _ _ _ _ _ _ h v u e
  have fresh:=pivot_fresh mn u eq
  rcases pieces with ⟨p,q,r⟩|⟨p,q,r⟩
  · obtain ⟨T,t,m,z,jt⟩:=rotate_keep p q dis r
    exact ⟨w,k,T,l,⟨t,f,h.2.2.1,keep T (Or.inl jt) t m z⟩,fresh⟩
  · obtain ⟨T,t,m,z,jt⟩:=rotate_keep p q dis r
    exact ⟨w,k,T,l,⟨t,f,h.2.2.1,keep T (Or.inr jt) t m z⟩,fresh⟩
lemma descend_v4 (cut:CutV4 G H I) (rev:SymInv I)
    {s:Bool} {i j:Nat} {a b:V n} {P:Trc n}
    (mn:MinimalBound H (i+j)) (h:State G H I s i j a b P)
    (init:i+j=0 → Fresh H s a b):
    ∃x y T, State G H I true 0 0 x y T∧Fresh H true x y:=by
  cases i with
  | succ i=>
    obtain ⟨w,k,T,l,t,f⟩:=step_v4 cut mn h
    exact descend_v4 cut rev (fun z hz=>mn z (by omega)) t (fun _=>Or.inl f)
  | zero=>
    cases j with
    | zero=>
      have ff:=init rfl
      cases s
      · exact ⟨b,a,P,⟨revP h.1,h.2.2.1,h.2.1,rev _ _ _ _ _ _ h.2.2.2⟩,Or.symm ff⟩
      exact ⟨_,_,_,h,ff⟩
    | succ j=>
      have r:State G H I (!s) (j+1) 0 b a P:=
        ⟨revP h.1,h.2.2.1,by simp only [Bool.not_not];exact h.2.1,
          rev _ _ _ _ _ _ h.2.2.2⟩
      obtain ⟨w,k,T,l,t,f⟩:=step_v4 cut (fun z hz=>mn z (by omega)) r
      exact descend_v4 cut rev (fun z hz=>mn z (by omega)) t (fun _=>Or.inl f)
termination_by i+j
decreasing_by all_goals omega
lemma failure_path (ok:SeedsOK H) (start:Start G H I)
    (cut:CutV4 G H I) (rev:SymInv I) {k:Nat} (fail:Failure H k):
    ∃x y T, State G H I true 0 0 x y T∧Fresh H true x y:=by
  by_cases h:∃l, l < k∧Failure H l
  · obtain ⟨l,lt,f⟩:=h
    exact failure_path ok start cut rev f
  have no:MinimalBound H k:=fun l t u=>h ⟨l,t,u⟩
  obtain ⟨a,b,i,j,p,q,bad,rfl⟩:=fail
  have u:First H true i a:=
    ⟨p,fun l t r=>no (l+j) (by omega) ⟨a,b,l,j,r,q,bad,rfl⟩⟩
  have v:First H false j b:=
    ⟨q,fun l t r=>no (i+l) (by omega) ⟨a,b,i,l,p,r,bad,rfl⟩⟩
  obtain ⟨P,t⟩:=start a b i j u v bad no
  apply descend_v4 cut rev no t
  intro zero
  have hi:i=0:=by omega
  have hj:j=0:=by omega
  subst i;subst j
  exact fresh_initial ok p q bad
termination_by k
def Payload (ban:Reg n) (required extra:Mat n) (P:Trc n):=
  Apart P.v ban∧Through required P∧
  ∀e∈extra, P.v e.1∨P.v e.2 → P.e e
def NoPath (G:Graph n) (H:System n) (ban:Reg n)
    (required extra:Mat n):=
  ∀x y T, H.seed true x → H.seed false y → Fresh H true x y → 
    Path G.adj x y T → ¬Payload ban required extra T
end LW.Hop

namespace LW
variable {n:Nat} {G:Graph n} {H:Hop.System n} {I:Hop.Inv n}
  {x y a b:V n} {P Q:Trc n} {M R:Mat n} {W:Reg n}
def ThroughBlock (G:Graph n) (H:Hop.System n) (W:Reg n) (e:Edge n):=
  ∀x y, H.seed true x → H.seed false y → x≠y → 
    ∃a b P, Path G.adj a b P∧(∀z, P.v z → W z)∧
      G.adj x a∧G.adj b y∧P.e e
end LW

namespace LW
variable {n:Nat} {G:Graph n} {H:Hop.System n} {W U V:Reg n}
  {x y t s:LW.V n} {P:Trc n} {e:Edge n}
inductive Arm (G:Graph n) (U:Reg n) (x t:LW.V n):Prop
| direct:G.adj x t → Arm G U x t
| via {a b L}:G.adj x a → Path G.adj a b L → G.adj b t → 
    (∀z, L.v z → U z) → Arm G U x t
lemma Arm.prepend (arm:Arm G U x t) (p:Path G.adj t s P)
    (sep:Apart U P.v):
    ∃a Q, G.adj x a∧Path G.adj a s Q∧
      (∀z, Q.v z → U z∨P.v z)∧(∀f, P.e f → Q.e f):=by
  cases arm with
  | direct h=>exact ⟨t,P,h,p,fun _ h=>Or.inr h,fun _ h=>h⟩
  | @via a b L h l bt sub=>
    have dis:Apart L.v P.v:=fun z hz=>sep z (sub _ hz)
    exact ⟨a,_,h,l.join p bt dis,fun z hz=>Or.imp_left (sub z) hz,
      fun _ hf=>Or.inr (Or.inl hf)⟩
lemma glue_block (l:Arm G U x t) (r:Arm G V y s)
    (p:Path G.adj t s P) (hit:P.e e)
    (uv:Apart U V) (up:Apart U P.v) (vp:Apart V P.v)
    (sub:∀z, U z∨V z∨P.v z → W z):
    ∃a b T, Path G.adj a b T∧(∀z, T.v z → W z)∧
      G.adj x a∧G.adj b y∧T.e e:=by
  obtain ⟨a,Q,xa,q,qs,qe⟩:=l.prepend p up
  have vq:Apart V Q.v:=by
    intro z hv hq
    exact (qs z hq).elim (fun hu=>uv z hu hv) (vp z hv)
  obtain ⟨b,T,yb,w,ws,we⟩:=r.prepend (revP q) vq
  refine ⟨a,b,T,revP w,?_,xa,G.sym yb,we e (qe e hit)⟩
  intro z hz
  apply sub
  rcases ws z hz with h|h
  · exact Or.inr (Or.inl h)
  exact Or.imp_right Or.inr (qs z h)
structure BlockMap (G:Graph n) (W:Reg n) (m:Nat) where
  B:Graph m
  map:LW.V m → LW.V n
  inj:∀i j, map i=map j → i=j
  inside:∀i, W (map i)
  edge:∀i j, B.adj i j → G.adj (map i) (map j)
variable {m:Nat}
lemma BlockMap.lift (L:BlockMap G W m) {i j:LW.V m} {T:Trc m}
    (p:Path L.B.adj i j T):
    ∃Q, Path G.adj (L.map i) (L.map j) Q∧
      (∀z, Q.v z → ∃k, T.v k∧L.map k=z)∧
      ∀a b, T.e (a,b) → Q.e (L.map a,L.map b):=by
  induction p with
  | one i=>
    refine ⟨_,.one _,fun z h=>⟨i,rfl,Eq.symm h⟩,?_⟩
    exact fun _ _ h=>False.elim h
  | @join i j k l P Q p q e dis ih jh=>
    obtain ⟨A,r,rv,re⟩:=ih
    obtain ⟨B,s,sv,se⟩:=jh
    have sep:Apart A.v B.v:=by
      intro z u v
      obtain ⟨c,hc,ec⟩:=rv z u
      obtain ⟨d,hd,ed⟩:=sv z v
      have:=L.inj c d (ec.trans ed.symm)
      subst d
      exact dis c hc hd
    refine ⟨_,r.join s (L.edge j k e) sep,?_,?_⟩
    · intro z hz
      rcases (show A.v z∨B.v z from hz) with h|h
      · obtain ⟨c,hc,ec⟩:=rv z h
        exact ⟨c,Or.inl hc,ec⟩
      obtain ⟨c,hc,ec⟩:=sv z h
      exact ⟨c,Or.inr hc,ec⟩
    · intro a b h
      change P.e (a,b)∨Q.e (a,b)∨(a=j∧b=k)∨(a=k∧b=j) at h
      rcases h with h|h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (re _ _ h)
      · exact Or.inr (Or.inl (se _ _ h))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n}
lemma uniform {α:Type} (L:List α) (F:α → Nat) (b:Nat)
    (lo:∀x∈L, b ≤ F x):
    L.length*b ≤ (L.map F).sum∧
      ((L.map F).sum ≤ L.length*b → ∀x∈L, F x=b):=by
  induction L with
  | nil=>simp
  | cons a L ih=>
    obtain ⟨h,e⟩:=ih (fun x t=>lo x (List.mem_cons_of_mem _ t))
    have ha:=lo a (by simp)
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro eq x hx
    rcases List.mem_cons.mp hx with rfl|t
    · omega
    · exact e (by omega) _ t
lemma clique45 (G:Graph n) (L:List (V n)) (F:V n → Nat) (q d:Nat)
    (hr:2 ≤ L.length) (rd:L.length ≤ d) (dq:d ≤ q)
    (boundary:∀x∈L, ∀B:List (V n), B.Nodup → 
      (∀y∈B, y∈L∧¬G.adj x y) → q+1+B.length ≤ F x + L.length)
    (marks:(L.map F).sum ≤ 2*d+L.length*(q-d)):
    (∀x∈L, F x=q+2-L.length)∧
    (∀x∈L, ∀y∈L, x≠y → G.adj x y)∧(L.length=2∨d=L.length):=by
  have lo:∀x∈L, q+2-L.length ≤ F x:=by
    intro x hx
    have h:=boundary x hx [x] (by simp) (by simpa using And.intro hx (G.ir x))
    simp only [List.length_cons,List.length_nil] at h
    omega
  obtain ⟨lower,eq⟩:=uniform L F _ lo
  obtain ⟨total,alt⟩:=block_count hr rd dq lower marks
  have tight:=eq (Nat.le_of_eq total)
  refine ⟨tight,?_,alt⟩
  intro x hx y hy ne
  apply Classical.byContradiction
  intro no
  have h:=boundary x hx [x,y] (by simp [ne]) (by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,G.ir _⟩
    · exact ⟨hy,no⟩)
  simp only [List.length_cons,List.length_nil] at h
  have:=tight x hx
  omega
def Omits (G:Graph n) (M:Mat n) (f:Edge n) (C:Trc n):=
  Cycle G.adj C∧Good M C∧¬C.e f∧∀g∈M, ¬C.e g → g=f
def FixedMin (G:Graph n) (M:Mat n) (f:Edge n) (C:Trc n):=
  ∀D, Omits G M f D → C.size ≤ D.size
lemma fixed_min (h:Omits G M f C) (b:Best G M C):
    ∃D, Omits G M f D∧Best G M D∧FixedMin G M f D:=by
  obtain ⟨D,⟨o,l⟩,m⟩:=attain (fun T=>Omits G M f T∧T.size ≤ C.size)
    (fun T=>C.size-T.size) C.size (fun _ _=>Nat.sub_le _ _) ⟨C,h,Nat.le_refl _⟩
  have same:∀g∈M, C.e g↔D.e g:=by
    intro g mem
    constructor
    · intro hc
      apply Classical.byContradiction
      intro hd
      exact h.2.2.1 ((o.2.2.2 g mem hd) ▸ hc)
    · intro hd
      apply Classical.byContradiction
      intro hc
      exact o.2.2.1 ((h.2.2.2 g mem hc) ▸ hd)
  have scores:∀L:Mat n, (∀g∈L, C.e g↔D.e g) → score C L=score D L:=by
    intro L
    induction L with
    | nil=>intro;rfl
    | cons g L ih=>
      intro hs
      obtain ht:=hs g (by simp)
      by_cases yes:C.e g <;> simp [score,← ht,yes,ih (fun t ht=>hs t (List.mem_cons_of_mem _ ht))]
  have eq:=scores M same
  refine ⟨D,o,⟨o.1,o.2.1,by rw [← eq];exact b.2.2.1,?_⟩,?_⟩
  · rw [← eq];exact b.2.2.2
  · intro E he
    by_cases le:E.size ≤ C.size
    · have:=m E ⟨he,le⟩
      omega
    omega
def ShortComparison46:Prop:=
  ∀{n} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → f∈M → 
    Omits G M f C → FixedMin G M f C → Segments G M C f → 
    Shared G f → Nonempty (Ring G M)∨MarkWitness G M (score C M)
lemma bridge_v4 (s:Structure45) (comp:ShortComparison46):BridgeProfile:=by
  intro n G M C f h k mx b m miss uniq
  obtain ⟨D,o,t,l⟩:=fixed_min (f:=f) ⟨b.1,b.2.1,miss,uniq⟩ b
  have seg:=s h k mx t m o.2.2.1 o.2.2.2
  have half:=t.2.2.1
  have no:=no_common_of_witness mx.1 (by omega:2 ≤ score D M)
    (comp h k mx t m o l seg)
  exact corollary47 (s h k mx b m miss uniq) no
lemma small_v4 (h:Hyp G M) (k:M.length ≤ 2):Goal G M:=by
  have:=h.pos
  by_cases e:M.length=1
  · exact one_case h e
  exact two_case_closed h (by omega)
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {a b c d x y:V n}
  {P Q C:Trc n} {f:Edge n}
lemma glue_assoc (A B D:Trc n) (u v w z:V n):
    glue (glue A B u v) D w z=glue A (glue B D w z) u v:=by
  unfold glue
  congr 1
  · funext i;exact propext or_assoc
  · funext i;simp only [or_assoc,or_left_comm,or_comm]
  · exact Nat.add_assoc _ _ _
lemma peel (h:Path G.adj a b P):
    (a=b∧P=point a)∨
    ∃z T, Path G.adj z b T∧G.adj a z∧¬T.v a∧P=glue (point a) T a z:=by
  induction h with
  | one=>exact Or.inl ⟨rfl,rfl⟩
  | @join a b c d P Q p q e dis i _=>
    right
    rcases i with ⟨rfl,rfl⟩|⟨z,T,t,az,na,rfl⟩
    · exact ⟨_,_,q,e,dis _ rfl,rfl⟩
    · have sep:Apart T.v Q.v:=fun x u=>dis x (Or.inr u)
      exact ⟨_,_,t.join q e sep,az,fun h=>Or.elim h na (dis _ (Or.inl rfl)),
        glue_assoc _ _ _ _ _ _ _⟩
lemma splitEdge (p:Path G.adj a b P) (e:P.e f):
    ∃x y U W, Same f x y∧Path G.adj a x U∧Path G.adj y b W∧
      Apart U.v W.v∧P=glue U W x y:=by
  induction p with
  | one=>exact False.elim e
  | @join a b c d P Q p q bc dis i j=>
    change P.e f∨Q.e f∨Same f b c at e
    rcases e with e|e|e
    · obtain ⟨x,y,U,W,o,u,w,s,rfl⟩:=i e
      have r:Apart W.v Q.v:=fun z h=>dis z (Or.inr h)
      exact ⟨_,_,_,_,o,u,w.join q bc r,fun z h v=>
        Or.elim v (s _ h) (dis _ (Or.inl h)),glue_assoc _ _ _ _ _ _ _⟩
    · obtain ⟨x,y,U,W,o,u,w,s,rfl⟩:=j e
      have r:Apart P.v U.v:=fun z h k=>dis z h (Or.inl k)
      exact ⟨_,_,_,_,o,p.join u bc r,w,fun z h v=>
        Or.elim h (fun l=>dis z l (Or.inr v)) (fun l=>s z l v),
        (glue_assoc _ _ _ _ _ _ _).symm⟩
    · exact ⟨_,_,_,_,e,p,q,dis,rfl⟩
lemma openEdge (cy:Cycle G.adj C) (hit:C.e f):
    ∃T, Path G.adj f.1 f.2 T∧C=close T f.1 f.2:=by
  have orient:∀{u v T}, Same f u v → Path G.adj u v T → C=close T u v → 
      ∃R, Path G.adj f.1 f.2 R∧C=close R f.1 f.2:=by
    intro u v T o p eq
    rcases o with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r];exact ⟨_,p,eq⟩
    rw [l,r,eq]
    refine ⟨_,revP p,?_⟩
    unfold close;congr 1;funext e;exact propext (or_congr Iff.rfl flip)
  obtain ⟨a,b,P,p,ba,_,rfl⟩:=cy
  rcases (show P.e f∨Same f a b from hit) with h|h
  · obtain ⟨x,y,U,W,o,u,w,s,rfl⟩:=splitEdge p h
    apply orient o ((revP u).join (revP w) (G.sym ba) s)
    unfold close glue
    congr 1
    funext e
    simp only [or_assoc,or_comm,or_left_comm]
  exact orient h p rfl
def Free (M:Mat n) (a b:V n):=∀e∈M, ¬Same e a b
def WalkIn (M:Mat n) (P:Trc n) (a b:V n):=
  ∀S:Reg n, S a → (∀x y, S x → P.e (x,y) → Free M x y → S y) → S b
lemma WalkIn.symm (h:WalkIn M P a b) (p:Path G.adj x y P):WalkIn M P b a:=by
  intro S hb step
  apply Classical.byContradiction
  intro ha
  exact h (fun z=>¬S z) ha (fun i j hi e fr hj=>
    hi (step j i hj (path_flip_edge p e) (fun f hf u=>fr _ hf (flip.mp u)))) hb
lemma segWalk (h:OnSegment G M C x y) (eq:C=close P a b)
    (m:(a,b)∈M):WalkIn M P x y:=by
  obtain ⟨xx,yy,T,t⟩:=h;clear xx yy
  subst C
  intro S hx step
  induction t with
  | one=>exact hx
  | @join u v w z A B l r e dis i j=>
    apply j
    apply step v w (i hx) _ e.1.2
    rcases (show P.e (v,w)∨Same (v,w) a b from e.2) with h|⟨h,k⟩|⟨h,k⟩
    · exact h
    · exact (e.1.2 _ m (Or.inl ⟨h.symm,k.symm⟩)).elim
    · exact (e.1.2 _ m (Or.inr ⟨k.symm,h.symm⟩)).elim
lemma barrier (p:Path G.adj a b P) (mf:f∈M) (hit:P.e f):
    ¬WalkIn M P a b:=by
  obtain ⟨x,y,U,W,o,u,w,s,rfl⟩:=splitEdge p hit
  intro h
  apply s b _ w.ends.2
  apply h U.v u.ends.1
  intro i j hi e fr
  rcases (show U.e (i,j)∨W.e (i,j)∨Same (i,j) x y from e)
    with e|e|⟨l,r⟩|⟨l,r⟩
  · exact (u.inc e).2
  · exact (s _ hi (w.inc e).1).elim
  · exact (fr _ mf (by rw [show i=x from l,show j=y from r];exact o)).elim
  · exact (fr _ mf (by rw [show i=y from l,show j=x from r];exact flip.mp o)).elim
lemma tailWalk (p:Path G.adj c b Q) (na:¬Q.v a)
    (h:WalkIn M (glue (point a) Q a c) x y) (ny:y≠a):
    WalkIn M Q (if x=a then c else x) y:=by
  intro S hS step
  have start:(x=a∧S c)∨(x≠a∧S x):=by
    split at hS
    · exact Or.inl ⟨by assumption,hS⟩
    · exact Or.inr ⟨by assumption,hS⟩
  have hy:=h (fun z=>(z=a∧S c)∨(z≠a∧S z)) start (by
    intro i j hi e fr
    change (False∨Q.e (i,j)∨(i=a∧j=c)∨(i=c∧j=a)) at e
    have ca:c≠a:=fun eq=>na (eq ▸ p.ends.1)
    rcases e with e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    · have ni:i≠a:=fun eq=>na (eq ▸ (show Q.v i from (p.inc e).1))
      have nj:j≠a:=fun eq=>na (eq ▸ (show Q.v j from (p.inc e).2))
      exact Or.inr ⟨nj,step i j (hi.resolve_left (fun h=>ni h.1)).2 e fr⟩
    · exact Or.inr ⟨ca,(hi.resolve_right (fun h=>h.1 rfl)).2⟩
    · exact Or.inl ⟨rfl,(hi.resolve_left (fun h=>ca h.1)).2⟩)
  exact (hy.resolve_left (fun h=>ny h.1)).2
lemma shave {a b x:V n} {P:Trc n} (p:Path G.adj a b P) (h:WalkIn M P a x)
    (mf:f∈M) (hit:P.e f):
    ∃T, Path G.adj x b T∧(∀v, T.v v → P.v v)∧
      (∀g, T.e g → P.e g)∧
      (∀g∈M, P.e g → T.e g)∧
      (∀y, WalkIn M P b y → WalkIn M T b y)∧
      T.size ≤ P.size∧(x=a → T=P)∧
      (x≠a → ¬T.v a∧T.size < P.size∧
        (P.size=T.size + 1 → P.e (a,x)∧G.adj a x∧
        (∀z, P.v z → z≠a → T.v z)∧
        (∀i j, P.e (i,j) → i≠a → j≠a → T.e (i,j)))):=by
  by_cases xa:x=a
  · subst x
    exact ⟨_,p,fun _ t=>t,fun _ t=>t,fun _ _ t=>t,fun _ t=>t,Nat.le_refl _,fun _=>rfl,fun e=>(e rfl).elim⟩
  rcases peel p with ⟨_,eq⟩|⟨z,Q,q,az,na,rfl⟩
  · rw [eq] at hit;exact False.elim hit
  have fr:Free M a z:=by
    apply Classical.byContradiction
    intro no
    apply xa
    apply h (fun v=>v=a) rfl
    intro i j eq e t
    subst i
    change False∨Q.e (a,j)∨(a=a∧j=z)∨(a=z∧j=a) at e
    rcases e with e|e|⟨_,rfl⟩|⟨_,eq⟩
    · contradiction
    · exact (na (q.inc e).1).elim
    · exact (no t).elim
    · exact eq
  have keep:∀g∈M, (glue (point a) Q a z).e g → Q.e g:=by
    intro g mg u
    exact (Or.resolve_left u (fun h=>h)).resolve_right (fr g mg)
  have w:=tailWalk q na h xa
  simp only [if_pos rfl] at w
  have dec:Q.size < (glue (point a) Q a z).size:=by simp [glue,point,Nat.add_comm]
  obtain ⟨T,t,sub,es,k,r,l,same,d⟩:=shave q w mf (keep _ mf hit)
  refine ⟨T,t,fun v hv=>Or.inr (sub v hv),fun g u=>Or.inr (Or.inl (es g u)),fun g mg e=>k _ mg (keep g mg e),?_,
    by simp only [glue,point];omega,fun e=>(xa e).elim,fun _=>⟨fun e=>na (sub _ e),
    by simp only [glue,point];omega,?_⟩⟩
  · intro y hy
    have ya:y≠a:=by
      intro eq;subst y;exact barrier p mf hit (hy.symm p)
    have ba:b≠a:=fun eq=>na (eq ▸ q.ends.2)
    apply r
    simpa only [if_neg ba] using tailWalk q na hy ya
  · intro eq
    simp only [glue,point] at eq
    have xz:x=z:=Classical.byContradiction fun ne=>
      Nat.not_lt_of_ge (by omega) (d ne).2.1
    subst x
    have tq:T=Q:=by
      -- In the equal-size case the tail lost no vertices.
      exact same rfl
    subst T
    refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),az,?_,?_⟩
    · intro i hi ne
      exact Or.resolve_left hi ne
    · intro i j h ni nj
      exact (Or.resolve_left h (fun z=>z)).resolve_right (fun o=>
        o.elim (fun t=>ni t.1) (fun t=>nj t.2))
termination_by P.size
decreasing_by subst_vars;assumption
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P:Trc n} {f g:Edge n}
  {u:Choice G M} {a b x y:V n}
lemma same_mat (h:IsMatching G M) (mf:f∈M) (mg:g∈M)
    (o:Same g f.1 f.2):g=f:=by
  induction M with
  | nil=>simp at mf
  | cons e L ih=>
    obtain ⟨d,r⟩:=List.pairwise_cons.mp h.2
    rcases List.mem_cons.mp mf with rfl|l <;> rcases List.mem_cons.mp mg with rfl|t
    · rfl
    · have z:=d g t
      exact o.elim (fun k=>(z.1 k.1.symm).elim) (fun k=>(z.2.2.1 k.1.symm).elim)
    · have z:=d f l
      exact o.elim (fun k=>(z.1 k.1).elim) (fun k=>(z.2.1 k.1).elim)
    · exact ih ⟨fun i hi=>h.1 i (List.mem_cons_of_mem _ hi),r⟩ l t
lemma only_one (nd:M.Nodup) (h:∀g∈M, C.e g → g=f):score C M ≤ 1:=by
  induction M with
  | nil=>exact Nat.zero_le _
  | cons g L ih=>
    obtain ⟨ne,d⟩:=List.nodup_cons.mp nd
    have t:∀z∈L, C.e z → z=f:=fun z hz=>h z (List.mem_cons_of_mem _ hz)
    rw [score]
    split
    · have eq:=h g (by simp) (by assumption)
      have zero:∀S:Mat n, (∀e∈S, ¬C.e e) → score C S=0:=by
        intro S
        induction S with
        | nil=>exact fun _=>rfl
        | cons e S k=>
          intro hs
          rw [score,if_neg (hs _ (by simp)),k (fun w hw=>hs w (List.mem_cons_of_mem _ hw))]
      rw [zero L (fun e he ce=>ne (((t e he ce).trans eq.symm) ▸ he))]
    · exact Nat.zero_add _ ▸ ih d t
lemma path_unique (p:Path G.adj a b P) (h:P.e (a,x)) (k:P.e (a,y)):x=y:=by
  rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,az,na,rfl⟩
  · exact False.elim h
  have uniq:∀t, (glue (point a) Q a z).e (a,t) → t=z:=by
    intro t hit
    change False∨Q.e (a,t)∨(a=a∧t=z)∨(a=z∧t=a) at hit
    rcases hit with e|e|e|e
    · contradiction
    · exact (na (q.inc e).1).elim
    · exact e.2
    · exact e.2.trans e.1
  exact (uniq _ h).trans (uniq _ k).symm
structure CoreCut (u:Choice G M) (f:Edge n) where
  s:V n
  t:V n
  P:Trc n
  left:Nat
  right:Nat
  path:Path G.adj t s P
  part:∀v, P.v v → u.cyc.v v
  size:u.cyc.size=P.size + 2 + left + right
  inc:f∈M
  seen:u.cyc.e f
  excludes:¬P.v f.1∧¬P.v f.2
  kept:∀g∈M, g≠f → g≠u.edge → P.e g
  se:G.adj s u.edge.1
  et:G.adj u.edge.2 t
def CoreCut.newCycle (r:CoreCut u f):Trc n:=
  close (glue r.P (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2)
    r.s u.edge.1) r.t u.edge.2
lemma CoreCut.swap (r:CoreCut u f) (h:Hyp G M):
    Cycle G.adj r.newCycle∧Good M r.newCycle∧
    score r.newCycle M + 1=M.length∧¬r.newCycle.e f∧
    r.newCycle.size=r.P.size + 2:=by
  have e:=h.mat.1 u.edge u.inside
  have sep:Apart (point u.edge.1).v (point u.edge.2).v:=by
    intro z a b
    have eq:u.edge.1=u.edge.2:=Eq.trans (Eq.symm a) b
    rw [eq] at e
    exact G.ir _ e
  have q:=(Path.one _).join (.one _) e sep
  have dis:Apart r.P.v (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2).v:=by
    intro z hz t
    change z=u.edge.1∨z=u.edge.2 at t
    rcases t with eq|eq
    · exact u.off.1 (eq ▸ r.part z hz)
    · exact u.off.2 (eq ▸ r.part z hz)
  have cy:Cycle G.adj r.newCycle:=by
    exact ⟨_,_,_,r.path.join q r.se dis,r.et,by
      have:=r.path.size_pos
      simp only [glue,point];omega,rfl⟩
  have outside:∀z, u.cyc.v z → ¬r.P.v z → ¬r.newCycle.v z:=by
    intro z hz hp t
    change r.P.v z∨z=u.edge.1∨z=u.edge.2 at t
    rcases t with w|w|w
    · exact hp w
    · exact u.off.1 (w ▸ hz)
    · exact u.off.2 (w ▸ hz)
  have old:=u.best.1.inc r.seen
  have off:=And.intro (outside _ old.1 r.excludes.1) (outside _ old.2 r.excludes.2)
  have miss:¬r.newCycle.e f:=fun he=>off.1 (cy.inc he).1
  have keep:∀g∈M, g≠f → r.newCycle.e g:=by
    intro g hg ne
    by_cases eq:g=u.edge
    · subst g
      exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
    · exact Or.inl (Or.inl (r.kept g hg ne eq))
  have good:Good M r.newCycle:=by
    intro g hg
    by_cases eq:g=f
    · subst g;exact Or.inr off
    · exact Or.inl (keep g hg eq)
  exact ⟨cy,good,one_missing_score (matching_nd h.mat) r.inc miss keep,miss,rfl⟩
def EndHit (G:Graph n) (M:Mat n) (C:Trc n) (a t s:V n):=
  s≠a∧OnSegment G M C a s∧G.adj t s
lemma tight_switch (h:Hyp G M) (k:3 ≤ M.length) (minim:Shortest u)
    (mf:f∈M) (seen:u.cyc.e f) (p:Path G.adj f.1 f.2 P)
    (eq:u.cyc=close P f.1 f.2)
    (l:EndHit G M u.cyc f.1 u.edge.1 x) (r:EndHit G M u.cyc f.2 u.edge.2 y):
    ∃D:CoreCut u f, D.s=x∧D.t=y∧D.left=0∧D.right=0∧
      P.e (f.1,x)∧P.e (f.2,y)∧
      (∀z, P.v z → z≠f.1 → z≠f.2 → D.P.v z)∧
      (∀i j, P.e (i,j) → i≠f.1 → j≠f.1 → i≠f.2 → j≠f.2 → D.P.e (i,j))∧(∀i, D.P.e i → P.e i):=by
  have many:=u.single
  have other:∃g∈M, P.e g:=by
    apply Classical.byContradiction
    intro no
    have le:score u.cyc M ≤ 1:=by
      apply only_one (f:=f) (matching_nd h.mat)
      intro g mg hit
      rw [eq] at hit
      exact same_mat h.mat mf mg (Or.resolve_left hit (fun pg=>no ⟨g,mg,pg⟩))
    omega
  obtain ⟨g,mg,hg⟩:=other
  have wx:=segWalk l.2.1 eq mf
  have wy:=segWalk r.2.1 eq mf
  obtain ⟨Q,q,sub,es,keep,reach,_,_,d⟩:=shave p wx mg hg
  obtain ⟨na,lt,e⟩:=d l.1
  obtain ⟨T,t,sub',es',keep',_,_,_,d'⟩:=shave (revP q) (reach y wy) mg (keep _ mg hg)
  obtain ⟨nb,lt',e'⟩:=d' r.1
  have sz:u.cyc.size=P.size:=by rw [eq];rfl
  have inc:∀v, T.v v → u.cyc.v v:=by
    rw [eq];exact fun v hv=>sub v (sub' v hv)
  have kept:∀i∈M, i≠f → i≠u.edge → T.e i:=by
    intro i mi ni nu
    apply keep' _ mi
    apply keep _ mi
    have hit:u.cyc.e i:=by
      obtain ⟨z,_,_,uniq⟩:=missing u.single
      exact Classical.byContradiction (fun no=>
        nu ((uniq _ mi no).trans (uniq _ u.inside u.missed).symm))
    rw [eq] at hit
    exact Or.resolve_right hit (fun o=>ni (same_mat h.mat mf mi o))
  let D:CoreCut u f:=⟨x,y,T,P.size-Q.size-1,Q.size-T.size-1,t,inc,by omega,
    mf,seen,⟨fun z=>na (sub' _ z),nb⟩,kept,G.sym l.2.2,r.2.2⟩
  obtain ⟨cy,good,one,_,order⟩:=D.swap h
  have bound:=minim _ cy good one
  rw [order] at bound
  change u.cyc.size ≤ T.size + 2 at bound
  obtain ⟨he,_,vs,eds⟩:=e (by omega)
  obtain ⟨he',_,vs',eds'⟩:=e' (by omega)
  exact ⟨D,rfl,rfl,by show P.size-Q.size-1=0;omega,
    by show Q.size-T.size-1=0;omega,he,es _ he',
    fun z hz i j=>vs' z (vs z hz i) j,
    (fun i j a b c=>eds' i j (eds i j a b c)),fun i hi=>es i (es' i hi)⟩
lemma force_end {t:V n} (p:Path G.adj a b P)
    (two:TwoAttachments G M C a t)
    (all:∀s, EndHit G M C a t s → P.e (a,s)):G.adj t a:=by
  obtain ⟨v,w,ne,hv,hw,ev,ew⟩:=two
  by_cases av:v=a
  · exact av ▸ ev
  by_cases aw:w=a
  · exact aw ▸ ew
  exact (ne (path_unique p (all v ⟨av,hv,ev⟩) (all w ⟨aw,hw,ew⟩))).elim
def shortTail (e:G.adj a b) (x:V n):Tail G a b x x 0:=
  ⟨fun i=>if i=0 then b else x,rfl,rfl,rfl,⟨0,by decide,e⟩⟩
lemma extract_cut (h:Hyp G M) (k:3 ≤ M.length) (minim:Shortest u)
    (mf:f∈M) (seen:u.cyc.e f) (red:u.pr.col.red f.1)
    (blue:u.pr.col.blue f.2):
    ∃D:Cut u f, u.cyc.e (f.1,D.x)∧u.cyc.e (f.2,D.y)∧
      D.x≠f.2∧D.y≠f.1∧
      (∀z, u.cyc.v z → z≠f.1 → z≠f.2 → D.P.v z)∧
      (∀i j, u.cyc.e (i,j) → i≠f.1 → j≠f.1 → i≠f.2 → j≠f.2 → D.P.e (i,j))∧(∀i, D.P.e i → u.cyc.e i):=by
  obtain ⟨P,p,eq⟩:=openEdge u.best.1 seen
  have left:=u.pr.redTwo _ red
  have right:=u.pr.blueTwo _ blue
  obtain ⟨s,ns,ss,es⟩:=other_attachment left
  obtain ⟨t,nt,st,et⟩:=other_attachment right
  have ls:EndHit G M u.cyc f.1 u.edge.1 s:=⟨ns,ss,es⟩
  have rt:EndHit G M u.cyc f.2 u.edge.2 t:=⟨nt,st,et⟩
  have main:=fun x y=>@tight_switch _ _ _ P f u x y h k minim mf seen p eq
  have af:G.adj u.edge.1 f.1:=by
    apply force_end p left
    intro z hz
    obtain ⟨_,_,_,_,_,hit,_⟩:=main z t hz rt
    exact hit
  have bf:G.adj u.edge.2 f.2:=by
    apply force_end (revP p) right
    intro z hz
    obtain ⟨_,_,_,_,_,_,hit,_⟩:=main s z ls hz
    exact hit
  obtain ⟨B,l,r,l0,r0,hs,ht,vs,eds,back⟩:=main s t ls rt
  have size:=B.size
  rw [l0,r0] at size
  let D:Cut u f:=⟨s,t,B.P,0,0,by rw [← l,← r];exact B.path,B.part,size,mf,seen,
    B.excludes,B.kept,G.sym es,et,s,t,shortTail af s,shortTail bf t⟩
  refine ⟨D,by rw [eq];exact Or.inl hs,by rw [eq];exact Or.inl ht,?_,?_,?_⟩
  · intro et
    exact B.excludes.2 (et ▸ D.path.ends.2)
  · intro es
    exact B.excludes.1 (es ▸ D.path.ends.1)
  · constructor
    · rw [eq];exact vs
    · refine ⟨?_,by rw [eq];exact fun i h=>Or.inl (back _ h)⟩
      intro i j he ni nj mi mj
      rw [eq] at he
      exact eds i j (Or.resolve_right he (fun o=>
        o.elim (fun t=>ni t.1) (fun t=>mi t.1))) ni nj mi mj
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q:Trc n} {f g:Edge n}
  {u v:Choice G M} {a b x y:V n}
def ExactCut (D:Cut u f):=
  u.cyc.e (f.1,D.x)∧u.cyc.e (f.2,D.y)∧D.x≠f.2∧D.y≠f.1∧
  (∀z, u.cyc.v z → z≠f.1 → z≠f.2 → D.P.v z)∧
  (∀i j, u.cyc.e (i,j) → i≠f.1 → j≠f.1 → i≠f.2 → j≠f.2 → D.P.e (i,j))∧(∀i, D.P.e i → u.cyc.e i)
def MixedAt (u:Choice G M) (f:Edge n):=
  f∈M∧u.cyc.e f∧u.pr.col.red f.1∧u.pr.col.blue f.2
lemma lemma48 (h:Hyp G M) (k:3 ≤ M.length) (s:Shortest u)
    (m:MixedAt u f):
    ∃D:Cut u f, ExactCut D∧G.adj u.edge.1 f.1∧G.adj u.edge.2 f.2∧
    G.adj u.edge.1 D.x∧G.adj u.edge.2 D.y∧Cycle G.adj D.newCycle∧
    Good M D.newCycle∧¬D.newCycle.e f∧score D.newCycle M + 1=M.length∧
    D.newCycle.size=u.cyc.size∧
    ∀E, Cycle G.adj E → Good M E → score E M + 1=M.length → D.newCycle.size ≤ E.size:=by
  obtain ⟨D,d⟩:=extract_cut h k s m.1 m.2.1 m.2.2.1 m.2.2.2
  obtain ⟨_,_,af,bf,ax,by',sz,mi⟩:=switch48 h s D
  obtain ⟨cy,gd,one,no,_⟩:=D.swap h
  exact ⟨D,d,af,bf,ax,by',cy,gd,no,one,sz,mi⟩
lemma only_other (cy:Cycle G.adj C) (ab:C.e (a,b))
    (ax:C.e (a,x)) (ay:C.e (a,y)) (nx:x≠b) (ny:y≠b):x=y:=by
  obtain ⟨T,t,eq⟩:=openEdge cy ab
  rw [eq] at ax ay
  exact path_unique t (Or.resolve_right ax (fun o=>
    o.elim (fun h=>nx h.2) (fun h=>nx (h.2.trans h.1))))
    (Or.resolve_right ay (fun o=>
    o.elim (fun h=>ny h.2) (fun h=>ny (h.2.trans h.1))))
lemma reverse_cycle (cy:Cycle G.adj C) (hit:C.e (x,y)):C.e (y,x):=by
  obtain ⟨T,t,eq⟩:=openEdge cy hit
  rw [eq];exact Or.inr (Or.inr ⟨rfl,rfl⟩)
lemma disjoint_matching (h:IsMatching G M) (mf:f∈M) (mg:g∈M)
    (ne:g≠f):g.1≠f.1∧g.1≠f.2∧g.2≠f.1∧g.2≠f.2:=by
  induction M with
  | nil=>simp at mf
  | cons e L ih=>
    obtain ⟨d,r⟩:=List.pairwise_cons.mp h.2
    rcases List.mem_cons.mp mf with rfl|l <;> rcases List.mem_cons.mp mg with rfl|t
    · exact (ne rfl).elim
    · obtain ⟨i,j,k,m⟩:=d g t
      exact ⟨i.symm,k.symm,j.symm,m.symm⟩
    · exact d f l
    · exact ih ⟨fun i hi=>h.1 i (List.mem_cons_of_mem _ hi),r⟩ l t
lemma survives (h:Hyp G M) (k:3 ≤ M.length) (s:Shortest v)
    {r:Cut u f} {t:Cut u g} (hr:ExactCut r) (ht:ExactCut t)
    (eq:v.cyc=r.newCycle) (_ve:v.edge=f) (ne:g≠f)
    (red:v.pr.col.red g.1) (blue:v.pr.col.blue g.2):
    ∃t':Cut v g, (t.x≠f.1 → t.x≠f.2 → t'.x=t.x)∧
      (t.y≠f.1 → t.y≠f.2 → t'.y=t.y):=by
  have seen:v.cyc.e g:=by
    rw [eq]
    exact Or.inl (Or.inl (r.kept _ t.inc ne (fun e=>u.missed (e ▸ t.seen))))
  obtain ⟨w,l,j,nx,ny,_⟩:=extract_cut h k s t.inc seen red blue
  obtain ⟨a,b,c,d⟩:=disjoint_matching h.mat r.inc t.inc ne
  have keep:=hr.2.2.2.2.2.1
  refine ⟨w,?_,?_⟩
  · intro i j'
    apply only_other v.best.1 (show v.cyc.e (g.1,g.2) from seen) l _ nx ht.2.2.1
    rw [eq];exact Or.inl (Or.inl (keep _ _ ht.1 a i b j'))
  · intro i j'
    apply only_other v.best.1 (reverse_cycle v.best.1 (show v.cyc.e (g.1,g.2) from seen))
      j _ ny ht.2.2.2.1
    rw [eq];exact Or.inl (Or.inl (keep _ _ ht.2.1 c i d j'))
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n} {f g:Edge n}
  {u v:Choice G M} {a b x y z t:V n}
lemma path_adj (p:Path G.adj a b P) (e:P.e (x,y)):G.adj x y:=by
  induction p with
  | one=>exact False.elim e
  | @join a b c d A B _ _ bc _ i j=>
    change A.e (x,y)∨B.e (x,y)∨(x=b∧y=c)∨(x=c∧y=b) at e
    rcases e with e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact i e
    · exact j e
    · exact bc
    · exact G.sym bc
lemma cy_adj (cy:Cycle G.adj C) (e:C.e (x,y)):G.adj x y:=by
  obtain ⟨a,b,P,p,ba,_,rfl⟩:=cy
  change P.e (x,y)∨(x=a∧y=b)∨(x=b∧y=a) at e
  rcases e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact path_adj p e
  · exact G.sym ba
  · exact ba
lemma along (p:Path G.adj a b P) (sub:∀e, P.e e → C.e e)
    (none:∀e∈M, ¬P.e e):
    Path (fun i j=>Minus G M i j∧C.e (i,j)) a b P:=by
  induction p with
  | one=>exact .one _
  | @join a b c d A B p q bc dis i j=>
    refine .join (i (fun e h=>sub e (Or.inl h)) (fun e he h=>none e he (Or.inl h)))
      (j (fun e h=>sub e (Or.inr (Or.inl h))) (fun e he h=>none e he (Or.inr (Or.inl h))))
      ⟨⟨bc,fun e he t=>none e he (Or.inr (Or.inr t))⟩,
      sub _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))⟩ dis
lemma localize (p:Path G.adj x t U) (mg:g∈M) (hit:U.e g)
    (hz:OnSegment G M C t z)
    (gate:∀i j, U.v i → C.e (i,j) → Free M i j → U.e (i,j)∨i=x):
    WalkIn M U t z:=by
  let A:Reg n:=fun i=>WalkIn M U t i
  have sub:∀i, A i → U.v i:=
    fun i h=>h U.v p.ends.2 (fun _ _ _ e _=>(p.inc e).2)
  have move:∀i j, A i → C.e (i,j) → Free M i j → A j:=by
    intro i j ai e fr
    rcases gate i j (sub i ai) e fr with h|h
    · exact fun S hs step=>step _ _ (ai S hs step) h fr
    · subst i;exact (barrier (revP p) mg hit ai).elim
  obtain ⟨_,_,T,q⟩:=hz
  have prop:∀{i j L}, Path (fun i j=>Minus G M i j∧C.e (i,j)) i j L → A i → A j:=by
    intro i j L r
    induction r with
    | one=>exact id
    | join _ _ e _ i j=>exact fun k=>j (move _ _ (i k) e.2 e.1.2)
  exact prop q (fun _ h _=>h)
lemma wrong_side {X Y T S F K B:V n}
    (p:Path G.adj X T U) (q:Path G.adj S Y W) (dis:Apart U.v W.v)
    (inside:∀i, U.v i∨W.v i → u.cyc.v i)
    (sub:∀i, U.e i → u.cyc.e i)
    (old:¬Attach G M u.cyc T B) (bx:G.adj B X)
    (new:TwoAttachments G M C T F)
    (gate:∀i j, U.v i → C.e (i,j) → Free M i j → U.e (i,j)∨i=X)
    (kf:G.adj K F) (yk:G.adj Y K) (ts:G.adj T S)
    (inK:u.cyc.v K) (inF:u.cyc.v F)
    (ko:¬U.v K∧¬W.v K) (fo:¬U.v F∧¬W.v F)
    (cov:∀i∈M, i≠u.edge → U.e i∨W.e i∨Same i T S∨Same i K F):
    Nonempty (WrongWay u X F T):=by
  have has:∃i∈M, U.e i:=by
    apply Classical.byContradiction
    intro no
    exact old ⟨X,⟨inside _ (Or.inl p.ends.2),inside _ (Or.inl p.ends.1),_,
      along (revP p) sub (fun e m h=>no ⟨e,m,h⟩)⟩,bx⟩
  obtain ⟨g,mg,hg⟩:=has
  obtain ⟨z,ne,sz,fz⟩:=other_attachment new
  obtain ⟨R,r,part,_,keep,_,_,_,cut⟩:=
    shave (revP p) (localize p mg hg sz gate) mg hg
  have nt:=(cut ne).1
  have sep:Apart (point T).v W.v:=by
    intro i hi wi
    exact dis T p.ends.2 ((show i=T from hi) ▸ wi)
  have kfsep:Apart (point K).v (point F).v:=by
    intro i h l
    have eq:K=F:=Eq.trans (Eq.symm h) l
    exact G.ir F (eq ▸ kf)
  have join:Apart (glue (point T) W T S).v (glue (point K) (point F) K F).v:=by
    intro i hi hv
    rcases (show i=K∨i=F from hv) with rfl|rfl
    · exact Or.elim hi (fun e=>ko.1 ((show _=T from e).symm ▸ p.ends.2)) ko.2
    · exact Or.elim hi (fun e=>fo.1 ((show _=T from e).symm ▸ p.ends.2)) fo.2
  have w:=((Path.one T).join q ts sep).join
    ((Path.one K).join (.one F) kf kfsep) yk join
  refine ⟨⟨z,_,_,revP r,revP w,fun i h=>inside _ (Or.inl (part i h)),
    ?_,?_,G.sym fz,?_⟩⟩
  · intro i hi
    change (i=T∨W.v i)∨i=K∨i=F at hi
    rcases hi with (rfl|h)|rfl|rfl
    · exact inside _ (Or.inl p.ends.2)
    · exact inside _ (Or.inr h)
    · exact inK
    · exact inF
  · intro i ri hi
    change (i=T∨W.v i)∨i=K∨i=F at hi
    rcases hi with (rfl|h)|rfl|rfl
    · exact nt ri
    · exact dis _ (part _ ri) h
    · exact ko.1 (part _ ri)
    · exact fo.1 (part _ ri)
  · intro i mi ni
    rcases cov i mi ni with h|h|h|h
    · exact Or.inl (keep _ mi h)
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))
def Parallel (r:Cut u f) (g:Edge n):=
  ∃U W, Path G.adj r.t g.1 U∧Path G.adj g.2 r.s W∧
    Apart U.v W.v∧r.P=glue U W g.1 g.2
lemma gate_side {T S X Y A B:V n}
    (dis:Apart U.v W.v) (other:Path G.adj S Y W) (na:¬U.v A) (nb:¬U.v B)
    (m:g∈M) (o:Same g T S)
    (edges:∀e, C.e e → U.e e∨W.e e∨Same e T S∨Same e A B∨
      Same e Y A∨Same e X B):
    ∀i j, U.v i → C.e (i,j) → Free M i j → U.e (i,j)∨i=X:=by
  intro i j hi he fr
  rcases edges _ he with h|h|h|h|h|h
  · exact Or.inl h
  · exact (dis i hi (other.inc h).1).elim
  · rcases (show (i=T∧j=S)∨(i=S∧j=T) from h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (fr _ m o).elim
    · exact (fr _ m (flip.mp o)).elim
  · rcases (show (i=A∧j=B)∨(i=B∧j=A) from h) with e|e
    · exact (na (e.1 ▸ hi)).elim
    · exact (nb (e.1 ▸ hi)).elim
  · rcases (show (i=Y∧j=A)∨(i=A∧j=Y) from h) with e|e
    · exact (dis Y (e.1 ▸ hi) other.ends.2).elim
    · exact (na (e.1 ▸ hi)).elim
  · rcases (show (i=X∧j=B)∨(i=B∧j=X) from h) with e|e
    · exact Or.inr e.1
    · exact (nb (e.1 ▸ hi)).elim
lemma parallel_data (h:Hyp G M) (s:Shortest u)
    {r:Cut u f} (hr:ExactCut r)
    (mg:MixedAt u g) (ord:Parallel r g)
    (eq:v.cyc=r.newCycle) (ve:v.edge=f):
    ColorData u r.y f.2 g.1 (u.pr.col.red g.1) (v.pr.col.red g.1)∧
    ColorData u r.x f.1 g.2 (u.pr.col.blue g.2) (v.pr.col.blue g.2):=by
  obtain ⟨U,W,p,q,dis,split⟩:=ord
  obtain ⟨sx,ty,_,_,ax,by',_⟩:=switch48 h s r
  have inP:∀z, U.v z∨W.v z → u.cyc.v z:=by
    intro z hz;apply r.part;rw [split];exact hz
  have sub:∀i, U.e i∨W.e i → u.cyc.e i:=by
    intro i hi
    apply hr.2.2.2.2.2.2
    rw [split]
    exact Or.imp_right Or.inl hi
  have off:∀z, ¬r.P.v z → ¬U.v z∧¬W.v z:=by
    rw [split];exact fun _ no=>⟨fun e=>no (Or.inl e),fun e=>no (Or.inr e)⟩
  have extL:=off _ r.excludes.1
  have extR:=off _ r.excludes.2
  have oa:¬r.P.v u.edge.1:=fun z=>u.off.1 (r.part _ z)
  have ob:¬r.P.v u.edge.2:=fun z=>u.off.2 (r.part _ z)
  have cov:∀i∈M, i≠u.edge → U.e i∨W.e i∨Same i g.1 g.2∨Same i f.1 f.2:=by
    intro i mi ne
    by_cases e:i=f
    · subst i;exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have hi:=r.kept _ mi e ne
    rw [split] at hi
    exact Or.imp_right (Or.imp_right Or.inl) hi
  have edges:∀i, v.cyc.e i → U.e i∨W.e i∨Same i g.1 g.2∨
      Same i u.edge.1 u.edge.2∨Same i r.s u.edge.1∨Same i r.t u.edge.2:=by
    rw [eq]
    intro i hi
    change (r.P.e i∨(False∨False∨Same i u.edge.1 u.edge.2)∨
      Same i r.s u.edge.1)∨Same i r.t u.edge.2 at hi
    rw [split] at hi
    simp only [glue,or_assoc,false_or] at hi
    exact hi
  have seen:v.cyc.e g:=by
    rw [eq];apply Or.inl;apply Or.inl;rw [split]
    exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have ef:=u.best.1.inc r.seen
  have fg:=h.mat.1 _ r.inc
  have gg:=h.mat.1 _ mg.1
  have adjx:=cy_adj u.best.1 hr.1
  have adjy:=cy_adj u.best.1 hr.2.1
  rw [← sx] at adjx ax
  rw [← ty] at adjy by'
  constructor
  · right
    intro red no
    have wrong:=v.pr.blueTwo _ (((v.pr.col.part _).mp (v.best.1.inc seen).1).resolve_left no)
    rw [ve] at wrong
    have ban:¬Attach G M u.cyc g.1 u.edge.2:=
      fun t=>u.pr.col.apart _ red ((u.pr.blueSeg _).mpr t)
    rw [← ty]
    exact wrong_side p q dis inP (fun i e=>sub i (Or.inl e)) ban by' wrong
      (gate_side dis q (off _ oa).1 (off _ ob).1 mg.1 (Or.inl ⟨rfl,rfl⟩) edges)
      fg (G.sym adjx) gg ef.1 ef.2 extL extR cov
  · right
    intro blue no
    have wrong:=v.pr.redTwo _ (((v.pr.col.part _).mp (v.best.1.inc seen).2).resolve_right no)
    rw [ve] at wrong
    have ban:¬Attach G M u.cyc g.2 u.edge.1:=
      fun t=>u.pr.col.apart _ ((u.pr.redSeg _).mpr t) blue
    rw [← sx]
    apply wrong_side (revP q) (revP p) dis.symm
      (fun z hz=>inP z hz.symm) (fun i e=>sub _ (Or.inr e)) ban ax wrong _
      (G.sym fg) (G.sym adjy) (G.sym gg) ef.2 ef.1 extR.symm extL.symm
    · intro i mi ne
      rcases cov i mi ne with a|a|a|a
      · exact Or.inr (Or.inl a)
      · exact Or.inl a
      · exact Or.inr (Or.inr (Or.inl (flip.mp a)))
      · exact Or.inr (Or.inr (Or.inr (flip.mp a)))
    · apply gate_side dis.symm (revP p) (off _ ob).2 (off _ oa).2 mg.1
        (Or.inr ⟨rfl,rfl⟩)
      intro i hi
      rcases edges i hi with e|e|e|e|e|e
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl (flip.mp e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (flip.mp e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {f g:Edge n}
  {u v:Choice G M}
def changes:Bool → List Bool → Nat
| _, []=>0
| a, b::L=>(if a=b then 0 else 1) + changes b L
def reds:List Bool → Nat
| []=>0
| b::L=>(if b then 1 else 0) + reds L
def RunAt (d q i:Nat) (A:Prop):=
  ∃L:List Bool, L.length=q∧2*reds L=q∧1 + changes true L=d∧
    (A↔L[i]?=some true)
def Aligned (u v:Choice G M) (A B:Prop):=
  ∃i, RunAt u.mixed (score u.cyc M) i A∧RunAt v.mixed (score v.cyc M) i B
def Arrangement (r:Cut u f) (g:Edge n):=
  Parallel r g∨
  (u.mixed=2∧∀v:Choice G M, v.cyc=r.newCycle → v.edge=f → Shortest v → 
    v.pr.col.red g.1∧v.pr.col.blue g.2)
lemma derive_order (h:Hyp G M) (k:3 ≤ M.length) (opt:Optimal u)
    {r:Cut u f} {t:Cut u g} (hr:ExactCut r) (ht:ExactCut t)
    (mg:MixedAt u g) (ne:g≠f) (order:Arrangement r g):PairOrder r t:=by
  refine ⟨mg.2.2.1,mg.2.2.2,?_⟩
  intro v eq ve sv
  refine ⟨?_,?_,survives h k sv hr ht eq ve ne⟩
  · rcases order with p|⟨d,w⟩
    · exact (parallel_data h opt.1 hr mg p eq ve).1
    exact Or.inr (fun _ no=>(no (w v eq ve sv).1).elim)
  · rcases order with p|⟨d,w⟩
    · exact (parallel_data h opt.1 hr mg p eq ve).2
    exact Or.inr (fun _ no=>(no (w v eq ve sv).2).elim)
lemma lemma49 (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (opt:Optimal u) (mf:MixedAt u f) (mg:MixedAt u g)
    (ne:g≠f)
    (order:∀r:Cut u f, ExactCut r → Arrangement r g):
    ∃t:Cut u g, ExactCut t∧G.adj f.1 u.edge.1∧G.adj f.2 u.edge.2∧
      (t.x≠f.1 → t.x≠f.2 → G.adj f.1 t.x)∧
      (t.y≠f.1 → t.y≠f.2 → G.adj f.2 t.y):=by
  obtain ⟨r,hr,a,b,ax,by',_⟩:=lemma48 h k opt.1 mf
  obtain ⟨t,ht,ag,bg,_⟩:=lemma48 h k opt.1 mg
  have o:=derive_order h k opt hr ht mg ne (order r hr)
  obtain ⟨v,eq,ve,s⟩:=switched_choice h k mx bp opt.1 r
  obtain ⟨l,c,w⟩:=o.after v eq ve s
  exact ⟨t,ht,G.sym a,G.sym b,local49 h mx s ve t o.red o.blue
    (stabilize h (Or.inl ⟨rfl,rfl⟩) ag by' l)
    (stabilize h (Or.inr ⟨rfl,rfl⟩) bg ax c) w⟩
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n}
  {u:Choice G M} {a b:V n}
def Orient (σ:Edge n → Edge n):=∀e, σ e=e∨σ e=e.swap
variable {σ:Edge n → Edge n}
lemma Orient.minus (o:Orient σ) (G:Graph n) (M:Mat n):
    Minus G (M.map σ)=Minus G M:=by
  funext x y
  apply propext
  have eq:∀e, Same (σ e) x y↔Same e x y:=by
    intro e
    rcases o e with h|h
    · rw [h]
    rw [h];simp only [Same,Prod.fst_swap,Prod.snd_swap,and_comm,or_comm]
  simp only [Minus,List.forall_mem_map,eq]
lemma Orient.hyp (o:Orient σ) (h:Hyp G M):Hyp G (M.map σ):=by
  refine ⟨by simpa using h.pos,by simpa using h.conn,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨g,mg,rfl⟩:=List.mem_map.mp he
    rcases o g with r|r
    · rw [r];exact h.mat.1 _ mg
    · rw [r];exact G.sym (h.mat.1 _ mg)
  · rw [List.pairwise_map]
    apply h.mat.2.imp
    intro i j d
    rcases o i with r|r <;> rcases o j with t|t <;>
      rw [r,t] <;> (try simp only [Prod.fst_swap,Prod.snd_swap]) <;>
      exact ⟨by simp_all,by simp_all,by simp_all,by simp_all⟩
  · rw [o.minus,List.length_map];exact h.parity
lemma Orient.edge (o:Orient σ) (c:Cycle G.adj C) (e:Edge n):
    C.e (σ e)↔C.e e:=by
  rcases o e with h|h
  · rw [h]
  rw [h]
  exact ⟨fun t=>reverse_cycle c (x:=e.2) (y:=e.1) t,
    fun t=>reverse_cycle c (x:=e.1) (y:=e.2) t⟩
lemma Orient.good (o:Orient σ) (c:Cycle G.adj C) (M:Mat n):
    Good (M.map σ) C↔Good M C:=by
  unfold Good
  rw [List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  rw [o.edge c]
  rcases o e with h|h
  · rw [h]
  · rw [h];simp only [Prod.fst_swap,Prod.snd_swap,and_comm]
lemma Orient.scoreEq (o:Orient σ) (c:Cycle G.adj C) (M:Mat n):
    score C (M.map σ)=score C M:=by
  induction M with
  | nil=>rfl
  | cons f L ih=>
    rw [List.map_cons,score,score,ih]
    by_cases t:C.e f
    · rw [if_pos t,if_pos ((o.edge c _).mpr t)]
    · rw [if_neg t,if_neg (fun k=>t ((o.edge c _).mp k))]
def Orient.choice (o:Orient σ) (u:Choice G M) (fix:σ u.edge=u.edge):
    Choice G (M.map σ) where
  cyc:=u.cyc
  edge:=u.edge
  best:=by
    refine ⟨u.best.1,(o.good u.best.1 _).mpr u.best.2.1,?_,?_⟩
    · rw [List.length_map,o.scoreEq u.best.1];exact u.best.2.2.1
    · intro D cy gd
      rw [o.scoreEq cy,o.scoreEq u.best.1]
      exact u.best.2.2.2 _ cy ((o.good cy _).mp gd)
  single:=by rw [List.length_map,o.scoreEq u.best.1];exact u.single
  inside:=List.mem_map.mpr ⟨_,u.inside,fix⟩
  missed:=u.missed
  pr:=by
    refine ⟨u.pr.col,by rw [o.scoreEq u.best.1];exact u.pr.balance,?_,?_,?_,?_,
      u.pr.redNeighbors,u.pr.blueNeighbors,u.pr.bridge⟩
    · simp only [Attach,OnSegment,o.minus];exact u.pr.redSeg
    · simp only [Attach,OnSegment,o.minus];exact u.pr.blueSeg
    · simp only [TwoAttachments,OnSegment,o.minus];exact u.pr.redTwo
    · simp only [TwoAttachments,OnSegment,o.minus];exact u.pr.blueTwo
lemma Orient.short (o:Orient σ) (fix:σ u.edge=u.edge) (s:Shortest u):
    Shortest (o.choice u fix):=by
  intro E c gd k
  rw [List.length_map,o.scoreEq c] at k
  exact s _ c ((o.good c _).mp gd) k
lemma switch_any (h:Hyp G M) (k:3 ≤ M.length) (s:Shortest u)
    (m:f∈M) (seen:u.cyc.e f) (o:Same f a b)
    (red:u.pr.col.red a) (blue:u.pr.col.blue b):
    G.adj u.edge.1 a∧G.adj u.edge.2 b∧
    ∃x y D, u.cyc.e (a,x)∧u.cyc.e (b,y)∧x≠b∧y≠a∧
      G.adj u.edge.1 x∧G.adj u.edge.2 y∧Cycle G.adj D∧Good M D∧
      ¬D.e f∧score D M + 1=M.length∧D.size=u.cyc.size∧
      (∀z, D.v z↔(u.cyc.v z∧z≠a∧z≠b)∨z=u.edge.1∨z=u.edge.2)∧
      (∀i j, u.cyc.e (i,j) → i≠a → j≠a → i≠b → j≠b → D.e (i,j))∧
      D.e (x,u.edge.1)∧D.e (u.edge.1,u.edge.2)∧D.e (u.edge.2,y):=by
  let σ:Edge n → Edge n:=fun e=>if e=f then (a,b) else e
  have orient:Orient σ:=by
    intro e
    unfold σ
    split
    · subst e
      rcases o with ⟨l,r⟩|⟨l,r⟩
      · exact Or.inl (Prod.ext l.symm r.symm)
      exact Or.inr (Prod.ext r.symm l.symm)
    · exact Or.inl rfl
  have sf:σ f=(a,b):=by simp [σ]
  have fix:σ u.edge=u.edge:=
    if_neg (fun (he:u.edge=f)=>u.missed (he.symm ▸ seen))
  let v:=orient.choice u fix
  have mv:MixedAt v (a,b):=⟨List.mem_map.mpr ⟨_,m,sf⟩,
    sf ▸ ((orient.edge u.best.1 _).mpr seen),red,blue⟩
  obtain ⟨r,exactR,ea,eb,ex,ey,cy,gd,miss,one,sz,_⟩:=
    lemma48 (orient.hyp h) (by simpa using k) (orient.short fix s) mv
  rw [orient.scoreEq cy,List.length_map] at one
  obtain ⟨ax,by',nx,ny,part,ed,_⟩:=exactR
  refine ⟨ea,eb,r.x,r.y,r.newCycle,ax,by',nx,ny,ex,ey,cy,
    (orient.good cy M).mp gd,fun z=>miss (Eq.mp (congrArg r.newCycle.e sf) ((orient.edge cy f).mpr z)),one,sz,?_,?_,?_⟩
  · intro z
    change (r.P.v z∨z=u.edge.1∨z=u.edge.2)↔_
    apply or_congr _ Iff.rfl
    exact ⟨fun t=>⟨r.part z t,fun e=>r.excludes.1 (e ▸ t),
      fun e=>r.excludes.2 (e ▸ t)⟩,fun t=>part z t.1 t.2.1 t.2.2⟩
  · exact fun i j he l m n p=>Or.inl (Or.inl (ed i j he l m n p))
  · obtain ⟨sx,ty,_⟩:=switch48 (orient.hyp h) (orient.short fix s) r
    rw [← sx,← ty]
    exact ⟨Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),
      Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))),
      Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {a b c d x y:V n}
  {P Q C:Trc n} {f:Edge n}
lemma peel_rel {R:Rel n} (h:Path R a b P):
    (a=b∧P=point a)∨
    ∃z T, Path R z b T∧R a z∧¬T.v a∧P=glue (point a) T a z:=by
  induction h with
  | one=>exact Or.inl ⟨rfl,rfl⟩
  | @join a b c d P Q p q e dis i _=>
    right
    rcases i with ⟨rfl,rfl⟩|⟨z,T,t,az,na,rfl⟩
    · exact ⟨_,_,q,e,dis _ rfl,rfl⟩
    · have sep:Apart T.v Q.v:=fun x u=>dis x (Or.inr u)
      exact ⟨_,_,t.join q e sep,az,fun h=>Or.elim h na (dis _ (Or.inl rfl)),
        glue_assoc _ _ _ _ _ _ _⟩
lemma walk_without {R:Rel n} (p:Path R a b Q)
    (sub:∀i j, R i j → (close P x y).e (i,j)∧Free M i j)
    (no:¬Q.v x):WalkIn M P a b:=by
  intro S ha step
  induction p with
  | one=>exact ha
  | @join i j k l U W p q e _ left right=>
    apply right (fun h=>no (Or.inr h))
    have u:=left (fun h=>no (Or.inl h)) ha
    obtain ⟨h,fr⟩:=sub _ _ e
    apply step j k u _ fr
    refine Or.resolve_right h ?_
    intro o
    rcases (show (j=x∧k=y)∨(j=y∧k=x) from o) with h|h
    · exact no (Or.inl (h.1 ▸ p.ends.2))
    exact no (Or.inr (h.2 ▸ q.ends.1))
lemma complement_segment (cy:Cycle G.adj C) (hit:C.e f) (mf:f∈M)
    (seg:OnSegment G M C a b) (ne:b≠a):
    ∃R, Path G.adj b a R∧(∀z, R.v z → C.v z)∧
      (∀i∈M, C.e i → R.e i):=by
  obtain ⟨_,_,T,t⟩:=seg
  rcases peel_rel t with ⟨e,_⟩|⟨z,Q,q,edge,na,_⟩
  · exact (ne e.symm).elim
  obtain ⟨P,p,eq⟩:=openEdge cy edge.2
  change Path G.adj a z P at p
  change C=close P a z at eq
  have w:WalkIn M P z b:=by
    apply walk_without (y:=z) q _ na
    intro i j h
    rw [← eq]
    exact ⟨h.2,h.1.2⟩
  have all:∀i∈M, C.e i → P.e i:=by
    rw [eq]
    exact fun i mi h=>Or.resolve_right h (edge.1.2 _ mi)
  obtain ⟨R,r,sub,_,keep,_⟩:=shave (revP p) w mf (all _ mf hit)
  exact ⟨R,r,by rw [eq];exact sub,fun i mi h=>keep i mi (all i mi h)⟩
variable {u:Choice G M}
lemma Choice.some_hit (u:Choice G M) (k:3 ≤ M.length):
    ∃f∈M, u.cyc.e f:=by
  apply Classical.byContradiction
  intro h
  have l:=u.single
  have z:∀L:Mat n, (∀i∈L, ¬u.cyc.e i) → score u.cyc L=0:=by
    intro L
    induction L with
    | nil=>intro;rfl
    | cons e L ih=>
      intro he
      rw [score,if_neg (he _ (by simp)),ih (fun i hi=>he i (List.mem_cons_of_mem _ hi))]
  have:=z M (fun i mi e=>h ⟨i,mi,e⟩)
  omega
lemma Choice.rest (u:Choice G M) (i:Edge n) (mi:i∈M)
    (ne:i≠u.edge):u.cyc.e i:=by
  obtain ⟨_,_,_,uniq⟩:=missing u.single
  exact Classical.byContradiction fun no=>
    ne ((uniq _ mi no).trans (uniq _ u.inside u.missed).symm)
lemma complement_choice (u:Choice G M) (k:3 ≤ M.length)
    (seg:OnSegment G M u.cyc a b) (ne:b≠a):
    ∃R, Path G.adj b a R∧(∀z, R.v z → u.cyc.v z)∧
      (∀i∈M, i≠u.edge → R.e i):=by
  obtain ⟨_,mf,hf⟩:=u.some_hit k
  obtain ⟨R,r,s,t⟩:=complement_segment u.best.1 hf mf seg ne
  exact ⟨R,r,s,fun i mi ni=>t _ mi (u.rest _ mi ni)⟩
lemma no_opposite (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (order:Same u.edge x y) (p:Path G.adj a x P)
    (inter:∀z, P.v z → u.cyc.v z → z=a) (ny:¬P.v y)
    (two:TwoAttachments G M u.cyc a y):False:=by
  obtain ⟨b,ne,seg,by'⟩:=other_attachment two
  obtain ⟨T,t,sub,keep⟩:=complement_choice u k seg ne
  have edge:=h.mat.1 u.edge u.inside
  have ends:G.adj x y∧¬u.cyc.v x∧¬u.cyc.v y:=by
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · subst x;subst y;exact ⟨edge,u.off⟩
    · subst x;subst y;exact ⟨G.sym edge,u.off.2,u.off.1⟩
  rcases peel p with ⟨rfl,_⟩|⟨c,Q,q,ac,na,rfl⟩
  · exact ends.2.1 seg.1
  have sep:Apart T.v Q.v:=by
    intro z zt zq
    have eq:=inter z (Or.inr zq) (sub _ zt)
    exact na (eq ▸ zq)
  have sep':Apart (glue T Q a c).v (point y).v:=by
    intro z hz e
    change z=y at e
    subst z
    exact Or.elim hz (fun l=>ends.2.2 (sub _ l)) (fun l=>ny (Or.inr l))
  have r:=(t.join q ac sep).join (.one y) ends.1 sep'
  apply mx.1
  refine ⟨_,⟨_,_,_,r,by',?_,rfl⟩,?_⟩
  · have:=t.size_two ne
    simp only [glue,point];omega
  intro i mi
  by_cases ni:i=u.edge
  · subst i;exact Or.inl (Or.inr (Or.inr order))
  exact Or.inl (Or.inl (Or.inl (keep i mi ni)))
def without (G:Graph n) (M:Mat n):Graph n where
  adj:=Minus G M
  sym:=fun e=>⟨G.sym e.1,fun i mi he=>e.2 i mi (flip.mp he)⟩
  ir:=fun x e=>G.ir x e.1
lemma bridge_avoid (p:Path (Minus G M) a x P)
    (order:Same u.edge x y) (inter:∀z, P.v z → u.cyc.v z → z=a):
    ¬P.v y:=by
  intro hy
  have no:¬u.cyc.v y∧¬u.cyc.v x:=by
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · subst x;subst y;exact u.off.symm
    · subst x;subst y;exact u.off
  obtain ⟨U,W,t,w,_,sub,sep⟩:=fork (G:=without G M) p hy
  have out:Apart W.v u.cyc.v:=by
    intro z hz hc
    have eq:=inter z (sub _ hz) hc
    subst z
    have e:=sep a t.ends.1 hz
    exact no.1 (e ▸ hc)
  have r:Path (Minus G [u.edge]) x y W:=by
    apply w.mono
    intro i j e
    exact ⟨e.1,fun f mf=>by simp at mf;subst f;exact e.2 _ u.inside⟩
  rcases order with ⟨l,k⟩|⟨l,k⟩
  · subst x;subst y;exact u.pr.bridge W r out
  · subst x;subst y
    exact u.pr.bridge W (revP (G:=without G [u.edge]) r) out
lemma clean_end (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (p:Path (Minus G M) a b P)
    (inter:∀z, P.v z → u.cyc.v z → z=a∨z=b)
    (order:Same u.edge x y) (two:TwoAttachments G M u.cyc a y):
    ¬P.v x:=by
  intro hx
  obtain ⟨U,W,t,w,sub,_,sep⟩:=fork (G:=without G M) p hx
  have inner:∀z, U.v z → u.cyc.v z → z=a:=by
    intro z hz hc
    rcases inter z (sub _ hz) hc with he|he
    · exact he
    subst z
    have e:=sep b hz w.ends.1
    subst b
    rcases order with ⟨l,r⟩|⟨l,r⟩
    · exact (u.off.1 (l.symm ▸ hc)).elim
    · exact (u.off.2 (r.symm ▸ hc)).elim
  exact no_opposite h k mx order (t.mono (fun _ _ e=>e.1))
    inner (bridge_avoid t order inner) two
lemma bypass_contra (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (s:Shortest u) (p:Path (Minus G M) a b P)
    (red:u.pr.col.red a) (blue:u.pr.col.blue b)
    (inter:∀z, P.v z → u.cyc.v z → z=a∨z=b)
    (off:¬P.v u.edge.1∧¬P.v u.edge.2)
    (mf:f∈M) (seen:u.cyc.e f) (o:Same f a b):False:=by
  obtain ⟨_,_,_,_,D,_,_,_,_,_,_,cy,gd,miss,one,_,vert,_⟩:=
    switch_any h k s mf seen o red blue
  have same:score D M=score u.cyc M:=Nat.add_right_cancel (one.trans u.single.symm)
  have best:Best G M D:=
    ⟨cy,gd,by rw [same];exact u.best.2.2.1,by rw [same];exact u.best.2.2.2⟩
  obtain ⟨_,_,_,uniq⟩:=missing one
  obtain ⟨pr⟩:=bp h k mx best mf miss
    (fun i mi ni=>(uniq i mi ni).trans (uniq _ mf miss).symm)
  have q:Path (Minus G [f]) a b P:=by
    apply p.mono
    intro i j e
    exact ⟨e.1,fun l ml=>by simp at ml;subst l;exact e.2 _ mf⟩
  have out:Apart P.v D.v:=by
    intro z hz dz
    rcases (vert z).mp dz with ⟨c,i,j⟩|e|e
    · exact (inter _ hz c).elim i j
    · exact off.1 (e ▸ hz)
    · exact off.2 (e ▸ hz)
  rcases o with ⟨l,r⟩|⟨l,r⟩
  · subst a;subst b;exact pr.bridge P q out
  · subst a;subst b;exact pr.bridge P (revP (G:=without G [f]) q) out
lemma clean_link (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (s:Shortest u) (p:Path (Minus G M) a b P)
    (red:u.pr.col.red a) (blue:u.pr.col.blue b)
    (inter:∀z, P.v z → u.cyc.v z → z=a∨z=b):
    (¬P.v u.edge.1∧¬P.v u.edge.2)∧¬u.cyc.e (a,b):=by
  have off:¬P.v u.edge.1∧¬P.v u.edge.2:=
    ⟨clean_end h k mx (revP (G:=without G M) p) (fun z a b=>(inter z a b).symm)
      (Or.inl ⟨rfl,rfl⟩) (u.pr.blueTwo _ blue),
    clean_end h k mx p inter (Or.inr ⟨rfl,rfl⟩) (u.pr.redTwo _ red)⟩
  refine ⟨off,?_⟩
  intro hit
  have ab:=cy_adj u.best.1 hit
  have free:Free M a b:=by
    intro e me o
    have seen:u.cyc.e e:=by
      rcases o with ⟨l,r⟩|⟨l,r⟩
      · exact (show (a,b)=e from Prod.ext l.symm r.symm) ▸ hit
      · exact Eq.mp (congrArg u.cyc.e (show (b,a)=e from Prod.ext l.symm r.symm))
          (reverse_cycle u.best.1 hit)
    exact bypass_contra h k mx bp s p red blue inter off me seen o
  obtain ⟨z,seg,ez⟩:=(u.pr.blueSeg _).mp blue
  obtain ⟨hb,hz,Q,q⟩:=seg
  have ha:=(u.best.1.inc hit).1
  by_cases aq:Q.v a
  · obtain ⟨_,T,_,t,_⟩:=q.splitAtVertex a aq
    exact u.pr.col.apart _ red ((u.pr.blueSeg _).mpr ⟨z,⟨ha,hz,T,t⟩,ez⟩)
  have sep:Apart (point a).v Q.v:=fun i hi hq=>aq ((show i=a from hi) ▸ hq)
  exact u.pr.col.apart _ red ((u.pr.blueSeg _).mpr
    ⟨z,⟨ha,hz,_,(Path.one a).join q ⟨⟨ab,free⟩,hit⟩ sep⟩,ez⟩)
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C D:Trc n}
  {f g:Edge n} {u:Choice G M} {x y:V n}
lemma other_incident (cy:Cycle G.adj C) (hit:C.e f):
    ∃z, C.e (f.1,z)∧z≠f.2:=by
  obtain ⟨T,t,eq⟩:=openEdge cy hit
  have sz:3 ≤ T.size:=by
    have hs:3 ≤ C.size:=by
      obtain ⟨_,_,_,_,_,le,rfl⟩:=cy
      exact le
    rw [eq] at hs;exact hs
  rcases peel t with ⟨_,rfl⟩|⟨z,Q,q,_,_,rfl⟩
  · exact (by simp [point] at sz)
  refine ⟨z,by rw [eq];exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))),?_⟩
  intro e
  rcases peel q with ⟨_,rfl⟩|⟨w,W,p,_,no,_⟩
  · simp [glue,point] at sz
  exact no (e.symm ▸ p.ends.2)
lemma incident_free (h:Hyp G M) (mf:f∈M) (ne:x≠f.2):Free M x f.1:=by
  intro e me o
  by_cases ef:e=f
  · subst e
    rcases o with ⟨l,r⟩|⟨_,r⟩
    · have ed:=h.mat.1 _ mf
      exact G.ir _ (r ▸ ed:G.adj f.1 f.1)
    · exact ne r.symm
  obtain ⟨a,_,b,_⟩:=disjoint_matching h.mat mf me ef
  exact o.elim (fun z=>b z.2) (fun z=>a z.1)
lemma open_other (cy:Cycle G.adj C) (m:C.e f) (e:C.e (f.1,x)):
    ∃P, Path G.adj x f.1 P∧3 ≤ P.size∧P.v f.2∧C=close P x f.1:=by
  obtain ⟨P,p,eq⟩:=openEdge cy (reverse_cycle cy e)
  have z:=(cy.inc m).2
  have len:3 ≤ C.size:=by
    obtain ⟨_,_,_,_,_,le,rfl⟩:=cy
    exact le
  rw [eq] at z len
  exact ⟨_,p,len,z,eq⟩
structure PairCycles (u:Choice G M) where
  C:Trc n
  D:Trc n
  left:Cycle G.adj C
  right:Cycle G.adj D
  dis:Apart C.v D.v
  cov:Covers M C D
  f:Edge n
  g:Edge n
  mf:MixedAt u f
  mg:MixedAt u g
  cf:C.e f
  dg:D.e g
  oldL:∀z, C.e (f.1,z) → z≠f.2 → u.cyc.e (f.1,z)
  oldR:∀z, D.e (g.1,z) → z≠g.2 → u.cyc.e (g.1,z)∨z=u.edge.1
  fg:∀r:Cut u f, ExactCut r → Arrangement r g
  gf:∀t:Cut u g, ExactCut t → Arrangement t f
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {u:Choice G M} {a b x y z w:V n} {f:Edge n}
lemma blue_step (u:Choice G M) (hx:u.pr.col.blue x) (e:u.cyc.e (x,y))
    (fr:Free M x y):u.pr.col.blue y:=by
  obtain ⟨z,⟨_,hz,T,t⟩,ez⟩:=(u.pr.blueSeg _).mp hx
  have hy:=(u.best.1.inc e).2
  apply (u.pr.blueSeg _).mpr
  by_cases yt:T.v y
  · obtain ⟨_,R,_,r,_⟩:=t.splitAtVertex y yt
    exact ⟨z,⟨hy,hz,R,r⟩,ez⟩
  have sep:Apart (point y).v T.v:=fun i hi h=>yt ((show i=y from hi) ▸ h)
  exact ⟨z,⟨hy,hz,_,(Path.one y).join t
    ⟨⟨G.sym (cy_adj u.best.1 e),fun i mi o=>fr i mi (flip.mp o)⟩,
      reverse_cycle u.best.1 e⟩ sep⟩,ez⟩
abbrev SegRel (u:Choice G M):Rel n:=fun i j=>Minus G M i j∧u.cyc.e (i,j)
lemma blue_path (u:Choice G M) (p:Path (SegRel u) x y P)
    (hx:u.pr.col.blue x):∀i, P.v i → u.pr.col.blue i:=by
  induction p with
  | one=>exact fun _ e=>(show _=_ from e).symm ▸ hx
  | join p q e _ l r=>
    have hb:=blue_step u (l hx _ p.ends.2) e.2 e.1.2
    exact fun i hi=>Or.elim hi (l hx i) (r hb i)
noncomputable section
open Classical
def protectedList (u:Choice G M):Mat n:=
  M ++ (pairs n).filter (fun e=>decide (u.pr.col.blue e.1∧u.pr.col.blue e.2))
lemma protect (u:Choice G M) (red:u.pr.col.red a)
    (seg:OnSegment G M u.cyc a b):OnSegment G (protectedList u) u.cyc a b:=by
  obtain ⟨ha,hb,T,t⟩:=seg
  have none:∀i, T.v i → ¬u.pr.col.blue i:=by
    intro i hi h
    obtain ⟨R,_,r,_⟩:=t.splitAtVertex i hi
    have rev:Path (SegRel u) i a R:=by
      let H:Graph n:=⟨SegRel u,fun h=>
        ⟨⟨G.sym h.1.1,fun e m o=>h.1.2 _ m (flip.mp o)⟩,reverse_cycle u.best.1 h.2⟩,
        fun v h=>G.ir v h.1.1⟩
      exact revP (G:=H) r
    exact u.pr.col.apart _ red (blue_path u rev h a r.ends.1)
  refine ⟨ha,hb,T,?_⟩
  have aux:∀{i j L}, Path (SegRel u) i j L → (∀z, L.v z → ¬u.pr.col.blue z) → 
      Path (fun v w=>Minus G (protectedList u) v w∧u.cyc.e (v,w)) i j L:=by
    intro i j L q
    induction q with
    | one=>intro;exact .one _
    | @join i j r s A B l k e _ left right=>
      intro no
      refine .join (left (fun _ h=>no _ (Or.inl h))) (right (fun _ h=>no _ (Or.inr h)))
        ⟨⟨e.1.1,?_⟩,e.2⟩ (by assumption)
      intro f mf o
      rcases List.mem_append.mp mf with h|h
      · exact e.1.2 _ h o
      have blue:u.pr.col.blue f.1∧u.pr.col.blue f.2:=
        of_decide_eq_true (List.mem_filter.mp h).2
      apply no j (Or.inl l.ends.2)
      rcases o with ⟨eq,_⟩|⟨_,eq⟩
      · exact eq ▸ blue.1
      · exact eq ▸ blue.2
  exact aux t none
end
lemma complement_full (cy:Cycle G.adj C) (hit:C.e f) (mf:f∈M)
    (seg:OnSegment G M C a b) (ne:b≠a):
    ∃R, Path G.adj b a R∧(∀z, R.v z → C.v z)∧
      (∀i∈M, C.e i → R.e i)∧(∀i, R.e i → C.e i):=by
  obtain ⟨_,_,T,t⟩:=seg
  rcases peel_rel t with ⟨e,_⟩|⟨z,Q,q,edge,na,_⟩
  · exact (ne e.symm).elim
  obtain ⟨P,p,eq⟩:=openEdge cy edge.2
  change Path G.adj a z P at p
  change C=close P a z at eq
  have w:WalkIn M P z b:=by
    apply walk_without (y:=z) q _ na
    intro i j h
    rw [← eq]
    exact ⟨h.2,h.1.2⟩
  have all:∀i∈M, C.e i → P.e i:=by
    rw [eq]
    exact fun i mi h=>Or.resolve_right h (edge.1.2 _ mi)
  obtain ⟨R,r,sub,es,keep,_⟩:=shave (revP p) w mf (all _ mf hit)
  exact ⟨R,r,by rw [eq];exact sub,fun i mi h=>keep i mi (all i mi h),by rw [eq];exact fun i h=>Or.inl (es i h)⟩
lemma red_cut (h:3 ≤ M.length) (red:u.pr.col.red a)
    (seg:OnSegment G M u.cyc a b) (ne:b≠a):
    ∃R, Path G.adj b a R∧(∀z, R.v z → u.cyc.v z)∧
      (∀i, R.e i → u.cyc.e i)∧
      (∀i∈M, i≠u.edge → R.e i)∧
      (∀i j, u.pr.col.blue i → SegRel u i j → R.e (i,j)):=by
  classical
  obtain ⟨g,m,hit⟩:=u.some_hit h
  have incl:∀e∈M, e∈protectedList u:=fun _ t=>List.mem_append.mpr (Or.inl t)
  obtain ⟨R,r,s,all,es⟩:=complement_full u.best.1 hit (incl g m) (protect u red seg) ne
  refine ⟨R,r,s,es,fun i mi ni=>all i (incl _ mi) (u.rest _ mi ni),?_⟩
  intro i j bi e
  exact all (i,j) (List.mem_append.mpr (Or.inr (List.mem_filter.mpr
    ⟨all_pairs _ _,decide_eq_true ⟨bi,blue_step u bi e.2 e.1.2⟩⟩))) e.2
lemma split_at_oriented (p:Path G.adj a b P) (e:P.e (x,y)):
    ∃i j U W, ((i=a∧j=b)∨(i=b∧j=a))∧Path G.adj i x U∧
      Path G.adj y j W∧Apart U.v W.v∧P=glue U W x y:=by
  obtain ⟨l,r,U,W,o,t,v,sep,eq⟩:=splitEdge p e
  rcases (show (x=l∧y=r)∨(x=r∧y=l) from o) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,_,_,Or.inl ⟨rfl,rfl⟩,t,v,sep,eq⟩
  refine ⟨_,_,_,_,Or.inr ⟨rfl,rfl⟩,revP v,revP t,sep.symm,?_⟩
  rw [eq];unfold glue;congr 1
  · funext z;exact propext or_comm
  · funext f;rw [flip (e:=f) (a:=y) (b:=x), or_left_comm]
  · exact Nat.add_comm _ _
lemma inside_walk {a:V n} (p:Path G.adj x b W) (d:Apart U.v W.v) (uz:Path G.adj a z U)
    (tp:Path (SegRel u) x y Q) (avoid:¬Q.v z) (blue:u.pr.col.blue x)
    (keep:∀i j, u.pr.col.blue i → SegRel u i j → (glue U W z x).e (i,j)):
    WalkIn M W x y:=by
  have go:∀{i j T}, Path (SegRel u) i j T → ¬T.v z → u.pr.col.blue i → W.v i → 
      W.v j∧WalkIn M W i j:=by
    intro i j T t
    induction t with
    | one=>exact fun _ _ h=>⟨h,fun _ a _=>a⟩
    | @join a b c e R S r s bc _ left right=>
      intro no h i
      obtain ⟨wb,l⟩:=left (fun k=>no (Or.inl k)) h i
      have bb:=blue_path u r h _ r.ends.2
      have edge:W.e (b,c):=by
        have E:=keep b c bb bc
        change U.e (b,c)∨W.e (b,c)∨(b=z∧c=x)∨(b=x∧c=z) at E
        rcases E with t|t|t|t
        · exact (d b (uz.inc t).1 wb).elim
        · exact t
        · exact (no (Or.inl (t.1 ▸ r.ends.2))).elim
        · exact (no (Or.inr (t.2 ▸ s.ends.1))).elim
      obtain ⟨we,v⟩:=right (fun k=>no (Or.inr k)) (blue_step u bb bc.2 bc.1.2) (p.inc edge).2
      exact ⟨we,fun A ha st=>v A (st _ _ (l A ha st) edge bc.1.2) st⟩
  exact (go tp avoid blue p.ends.1).2
structure ArcPair (u:Choice G M) (a b x y:V n) where
  L:Trc n
  R:Trc n
  l:Path G.adj a x L
  r:Path G.adj y b R
  dis:Apart L.v R.v
  sub:∀i, L.v i∨R.v i → u.cyc.v i
  edges:∀e, L.e e∨R.e e → u.cyc.e e
  keep:∀i∈M, i≠u.edge → L.e i∨R.e i
lemma cut_twice (k:3 ≤ M.length) (red:u.pr.col.red a) (red':u.pr.col.red b)
    (blue:u.pr.col.blue x) (seg:OnSegment G M u.cyc a b) (ne:b≠a)
    (seg':OnSegment G M u.cyc x y) (ne':y≠x):
    Nonempty (ArcPair u a b x y)∨Nonempty (ArcPair u b a x y):=by
  obtain ⟨R,r,sub,es,all,keep⟩:=red_cut k red seg ne
  obtain ⟨_,_,D,d⟩:=seg'
  rcases peel_rel d with ⟨e,_⟩|⟨z,Q,q,xz,nx,_⟩
  · exact (ne' e.symm).elim
  obtain ⟨i,j,U,W,ord,p,t,dis,eq⟩:=split_at_oriented r (keep _ _ blue xz)
  subst R
  have rj:u.pr.col.red j:=ord.elim (fun l=>l.2.symm ▸ red) (fun l=>l.2.symm ▸ red')
  have bz:=blue_step u blue xz.2 xz.1.2
  have hit:∃g∈M, W.e g:=by
    apply Classical.byContradiction
    intro no
    have zt:Path (SegRel u) z j W:=
      along t (fun i h=>es i (Or.inr (Or.inl h))) (fun i mi e=>no ⟨i,mi,e⟩)
    exact u.pr.col.apart _ rj (blue_path u zt bz _ t.ends.2)
  obtain ⟨g,m,hg⟩:=hit
  have walk:=inside_walk t dis p q nx bz keep
  obtain ⟨T,s,st,et,kt,_⟩:=shave t walk m hg
  have arcs:Nonempty (ArcPair u i j x y):=by
    refine ⟨⟨U,T,p,s,fun v h l=>dis v h (st _ l),
      fun v hv=>sub v (Or.imp_right (st _) hv),?_,?_⟩⟩
    · intro e he
      exact es e (Or.imp_right (fun l=>Or.inl (et e l)) he)
    · intro e me neq
      rcases (show U.e e∨W.e e∨Same e x z from all e me neq) with l|l|l
      · exact Or.inl l
      · exact Or.inr (kt e me l)
      exact (xz.1.2 _ me l).elim
  rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inr arcs
  exact Or.inl arcs
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {P Q R:Trc n}
  {u:Choice G M} {a b x y z:V n}
lemma extend_to (p:Path G.adj a x P) (q:Path G.adj x b Q)
    (ne:x≠b) (avoid:∀i, P.v i → Q.v i → i=x∨i=b):
    ∃t T, Path G.adj a t T∧G.adj t b∧P.size ≤ T.size∧
      (∀i, T.v i → P.v i∨(Q.v i∧i≠b∧i≠x))∧
      (∀e, P.e e → T.e e)∧(∀i j, (close T t b).e (i,j) → 
        P.e (i,j)∨Q.v i):=by
  rcases peel q with ⟨h,_⟩|⟨v,V,r,xv,nx,rfl⟩
  · exact (ne h).elim
  rcases peel (revP r) with ⟨e,_⟩|⟨w,W,s,bw,nb,eq⟩
  · subst v
    refine ⟨_,_,p,xv,Nat.le_refl _,fun _ h=>Or.inl h,fun _ h=>h,?_⟩
    intro i j h
    rcases (show P.e (i,j)∨(i=x∧j=b)∨(i=b∧j=x) from h) with l|l|l
    · exact Or.inl l
    · exact Or.inr (Or.inl l.1)
    · exact Or.inr (Or.inr (l.1.symm ▸ r.ends.2))
  have sub:∀i, W.v i → V.v i:=by rw [eq];exact fun i h=>Or.inr h
  have sep:Apart P.v W.v:=by
    intro i h k
    rcases avoid i h (Or.inr (sub i k)) with e|e
    · exact nx (e ▸ sub i k)
    exact nb (e ▸ k)
  refine ⟨_,_,p.join (revP s) xv sep,G.sym bw,Nat.le_add_right _ _,?_,
    fun _ h=>Or.inl h,?_⟩
  · intro i h
    exact Or.imp_right (fun l=>⟨Or.inr (sub i l),fun e=>nb (e ▸ l),
      fun e=>nx (e ▸ sub i l)⟩) h
  · intro i j h
    change (P.e (i,j)∨W.e (i,j)∨(i=x∧j=v)∨(i=v∧j=x))∨
      (i=w∧j=b)∨(i=b∧j=w) at h
    rcases h with (l|l|l|l)|l|l
    · exact Or.inl l
    · exact Or.inr (Or.inr (sub i (s.inc l).1))
    · exact Or.inr (Or.inl l.1)
    · exact Or.inr (Or.inr (l.1.symm ▸ r.ends.1))
    · exact Or.inr (Or.inr (l.1.symm ▸ sub w s.ends.1))
    · exact Or.inr (Or.inr (l.1.symm ▸ r.ends.2))
def Clean (u:Choice G M) (a x:V n) (P:Trc n):=
  Path G.adj x a P∧x≠a∧¬P.v u.edge.1∧¬P.v u.edge.2∧
  ¬u.cyc.e (a,x)∧∀i, P.v i → u.cyc.v i → i=x∨i=a
def insertEdge (u:Choice G M) (R:Trc n) (b y:V n):=
  close (glue R (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2) b u.edge.1)
    y u.edge.2
lemma insert_ok (h:Hyp G M) (r:Path G.adj y b R)
    (oa:¬R.v u.edge.1) (ob:¬R.v u.edge.2)
    (l:G.adj u.edge.1 b) (s:G.adj u.edge.2 y):
    Cycle G.adj (insertEdge u R b y)∧(insertEdge u R b y).e u.edge:=by
  have e:=h.mat.1 _ u.inside
  have sep:Apart (point u.edge.1).v (point u.edge.2).v:=by
    intro i p q
    have eq:u.edge.1=u.edge.2:=Eq.trans (Eq.symm p) q
    exact G.ir _ (eq ▸ e:G.adj u.edge.2 u.edge.2)
  have d:Apart R.v (glue (point u.edge.1) (point u.edge.2) u.edge.1 u.edge.2).v:=by
    intro i hi h
    rcases (show i=u.edge.1∨i=u.edge.2 from h) with rfl|rfl <;> contradiction
  refine ⟨⟨_,_,_,r.join ((Path.one _).join (.one _) e sep) (G.sym l) d,s,?_,rfl⟩,
    Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))⟩
  have:=r.size_pos
  simp only [glue,point];omega
lemma direct_close (h:Hyp G M) (c:Clean u a x P)
    (A:ArcPair u b a x y) (l:G.adj u.edge.1 b) (s:G.adj u.edge.2 y):
    Goal G M:=by
  obtain ⟨t,T,p,e,_,sub,keep,_⟩:=extend_to A.l c.1 c.2.1
    (fun i hi hv=>c.2.2.2.2.2 i hv (A.sub i (Or.inl hi)))
  have sep:Apart T.v A.R.v:=by
    intro i hi hr
    rcases sub i hi with hl|⟨hp,n,m⟩
    · exact A.dis _ hl hr
    exact (c.2.2.2.2.2 i hp (A.sub i (Or.inr hr))).elim m n
  have r:=A.r.join (revP p) (G.sym e) sep.symm
  have out:∀i, (glue A.R T a t).v i → u.cyc.v i∨P.v i:=by
    intro i hi
    rcases (show A.R.v i∨T.v i from hi) with z|z
    · exact Or.inl (A.sub _ (Or.inr z))
    exact (sub _ z).imp (fun l=>A.sub _ (Or.inl l)) And.left
  obtain ⟨cy,hit⟩:=insert_ok h r
    (fun z=>(out _ z).elim u.off.1 c.2.2.1) (fun z=>(out _ z).elim u.off.2 c.2.2.2.1) l s
  refine ⟨_,cy,?_⟩
  intro i mi
  by_cases he:i=u.edge
  · exact he.symm ▸ hit
  exact Or.inl (Or.inl ((A.keep _ mi he).elim (fun z=>Or.inr (Or.inl (keep _ z))) Or.inl))
structure SplitResult (u:Choice G M) (a b x y:V n) where
  arcs:ArcPair u a b x y
  C:Trc n
  D:Trc n
  cy:Cycle G.adj C
  dy:Cycle G.adj D
  dis:Apart C.v D.v
  cov:Covers M C D
  left:∀i, arcs.L.e i → C.e i
  right:∀i, arcs.R.e i → D.e i
  oldL:∀i j, C.e (i,j) → u.cyc.v i → i≠a → i≠x → u.cyc.e (i,j)
  oldR:∀i j, D.e (i,j) → u.cyc.v i → u.cyc.e (i,j)∨
      (i=b∧j=u.edge.1)∨(i=y∧j=u.edge.2)
lemma split_close (h:Hyp G M) (c:Clean u a x P)
    (A:ArcPair u a b x y) (l:G.adj u.edge.1 b) (s:G.adj u.edge.2 y):
    Nonempty (SplitResult u a b x y):=by
  obtain ⟨t,T,p,e,len,sub,keep,old⟩:=extend_to A.l c.1 c.2.1
    (fun i hi hv=>c.2.2.2.2.2 i hv (A.sub i (Or.inl hi)))
  have long:3 ≤ A.L.size:=by
    rcases peel A.l with ⟨eq,_⟩|⟨z,Z,q,_,_,eq⟩
    · exact (c.2.1 eq.symm).elim
    have nz:z≠x:=by
      intro h
      apply c.2.2.2.2.1
      apply A.edges _ (Or.inl _)
      rw [eq,h]
      exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have:=q.size_two nz
    rw [eq];simp only [glue,point];omega
  have cy:Cycle G.adj (close T t a):=
    ⟨_,_,_,revP p,G.sym e,Nat.le_trans long len,rfl⟩
  obtain ⟨dy,hit⟩:=insert_ok h A.r
    (fun z=>u.off.1 (A.sub _ (Or.inr z))) (fun z=>u.off.2 (A.sub _ (Or.inr z))) l s
  refine ⟨⟨A,_,_,cy,dy,?_,?_,fun i hi=>Or.inl (keep _ hi),
    fun i hi=>Or.inl (Or.inl hi),?_,?_⟩⟩
  · intro i hi hv
    change A.R.v i∨i=u.edge.1∨i=u.edge.2 at hv
    rcases sub i hi with hl|⟨hp,n,m⟩
    · rcases hv with r|r|r
      · exact A.dis i hl r
      · exact u.off.1 (r ▸ A.sub i (Or.inl hl))
      · exact u.off.2 (r ▸ A.sub i (Or.inl hl))
    · rcases hv with r|r|r
      · exact (c.2.2.2.2.2 _ hp (A.sub _ (Or.inr r))).elim m n
      · exact c.2.2.1 (r ▸ hp)
      · exact c.2.2.2.1 (r ▸ hp)
  · intro i mi
    by_cases eq:i=u.edge
    · subst i;exact Or.inr hit
    exact (A.keep _ mi eq).imp (fun z=>Or.inl (keep _ z)) (fun z=>Or.inl (Or.inl z))
  · intro i j he vi ni mi
    exact A.edges _ (Or.inl ((old i j he).resolve_right
      (fun z=>(c.2.2.2.2.2 i z vi).elim mi ni)))
  · intro i j he vi
    change (A.R.e (i,j)∨(False∨False∨(i=u.edge.1∧j=u.edge.2)∨
      (i=u.edge.2∧j=u.edge.1))∨(i=b∧j=u.edge.1)∨(i=u.edge.1∧j=b))∨
      (i=y∧j=u.edge.2)∨(i=u.edge.2∧j=y) at he
    have n1:i≠u.edge.1:=fun t=>u.off.1 (t ▸ vi)
    have n2:i≠u.edge.2:=fun t=>u.off.2 (t ▸ vi)
    rcases he with (z|(z|z|z|z)|z|z)|z|z
    · exact Or.inl (A.edges _ (Or.inr z))
    · contradiction
    · contradiction
    · exact (n1 z.1).elim
    · exact (n2 z.1).elim
    · exact Or.inr (Or.inl z)
    · exact (n1 z.1).elim
    · exact Or.inr (Or.inr z)
    · exact (n2 z.1).elim
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {u:Choice G M}
  {σ:Edge n → Edge n}
lemma Orient.cover (o:Orient σ) (M:Mat n):
    Represents (M.map σ) M∧Represents M (M.map σ):=by
  constructor
  · intro e me
    refine ⟨σ e,List.mem_map.mpr ⟨_,me,rfl⟩,?_⟩
    rcases o e with h|h
    · rw [h];exact Or.inl ⟨rfl,rfl⟩
    rw [h];exact Or.inr ⟨rfl,rfl⟩
  · intro e me
    obtain ⟨f,mf,rfl⟩:=List.mem_map.mp me
    refine ⟨f,mf,?_⟩
    rcases o f with h|h
    · rw [h];exact Or.inl ⟨rfl,rfl⟩
    rw [h];exact Or.inr ⟨rfl,rfl⟩
lemma Orient.max (o:Orient σ) (mx:Maximal G M):Maximal G (M.map σ):=
  ⟨fun h=>mx.1 (transfer (o.cover M).1 h),
    fun H sub no=>mx.2 H sub (fun h=>no (transfer (o.cover M).2 h))⟩
lemma Orient.mixed_eq (o:Orient σ) (fix:σ u.edge=u.edge):
    (o.choice u fix).mixed=u.mixed:=by
  let D:Trc n:={u.cyc with e:=fun e=>u.cyc.e e∧
    ((u.pr.col.red e.1∧u.pr.col.blue e.2)∨(u.pr.col.blue e.1∧u.pr.col.red e.2))}
  have iff:∀e, D.e (σ e)↔D.e e:=by
    intro e
    unfold D
    simp only [o.edge u.best.1]
    rcases o e with h|h
    · rw [h]
    rw [h]
    simp only [Prod.fst_swap,Prod.snd_swap,and_comm,or_comm]
  have eq:∀L, score D (L.map σ)=score D L:=by
    intro L
    induction L with
    | nil=>rfl
    | cons e L ih=>
      rw [List.map_cons,score,score,ih]
      by_cases m:D.e e
      · rw [if_pos m,if_pos ((iff _).mpr m)]
      rw [if_neg m,if_neg (fun t=>m ((iff _).mp t))]
  exact eq M
def Normal (u:Choice G M):=
  ∀f∈M, u.cyc.e f → ¬(u.pr.col.blue f.1∧u.pr.col.red f.2)
lemma normalized (h:Hyp G M) (mx:Maximal G M) (s:Shortest u):
    ∃N:Mat n, Represents N M∧Hyp G N∧Maximal G N∧N.length=M.length∧
    ∃v:Choice G N, Optimal v∧Normal v:=by
  classical
  let A:=fun w:Σ K:Mat n, Choice G K=>
    Represents w.1 M∧Hyp G w.1∧Maximal G w.1∧w.1.length=M.length∧Shortest w.2
  have self:Represents M M:=fun e me=>⟨e,me,Or.inl ⟨rfl,rfl⟩⟩
  obtain ⟨⟨K,w⟩,⟨r,b,m,l,t⟩,top⟩:=attain A (fun w=>w.2.mixed) M.length
    (fun z hz=>Nat.le_trans z.2.bound (Nat.le_of_eq hz.2.2.2.1))
    ⟨⟨M,u⟩,self,h,mx,rfl,s⟩
  let σ:Edge n → Edge n:=fun e=>
    if w.cyc.e e∧w.pr.col.blue e.1∧w.pr.col.red e.2 then e.swap else e
  have o:Orient σ:=by
    intro e;unfold σ;split
    · exact Or.inr rfl
    exact Or.inl rfl
  have fix:σ w.edge=w.edge:=by simp [σ,w.missed]
  have rep:Represents (K.map σ) M:=by
    intro e me
    obtain ⟨f,mf,of'⟩:=r e me
    refine ⟨σ f,List.mem_map.mpr ⟨_,mf,rfl⟩,?_⟩
    rcases o f with h|h
    · rw [h];exact of'
    rw [h];exact flip.mp of'
  have len:(K.map σ).length=M.length:=by rw [List.length_map];exact l
  refine ⟨_,rep,o.hyp b,o.max m,len,o.choice w fix,⟨o.short fix t,?_⟩,?_⟩
  · intro v sv
    rw [o.mixed_eq]
    exact top ⟨_,v⟩ ⟨rep,o.hyp b,o.max m,len,sv⟩
  · intro e me
    obtain ⟨f,mf,rfl⟩:=List.mem_map.mp me
    change w.cyc.e (σ f) → ¬(w.pr.col.blue (σ f).1∧w.pr.col.red (σ f).2)
    rw [o.edge w.best.1]
    intro seen pair
    unfold σ at pair
    split at pair
    · rename_i hk
      exact w.pr.col.apart _ hk.2.2 pair.1
    · rename_i hk;exact hk ⟨seen,pair⟩
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C D:Trc n}
  {f g:Edge n} {u:Choice G M} {a b x y:V n}
def NeighbourCross (G:Graph n) (C:Trc n) (f g:Edge n) (c:V n):=
  ∀z, z≠g.2 → z≠f.1 → z≠f.2 → C.e (g.1,z)∨z=c → G.adj f.1 z
lemma both_cross (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (opt:Optimal u) (mf:MixedAt u f) (mg:MixedAt u g)
    (ne:g≠f) (order:∀r:Cut u f, ExactCut r → Arrangement r g):
    NeighbourCross G u.cyc f g u.edge.1∧
    NeighbourCross G u.cyc f.swap g.swap u.edge.2:=by
  obtain ⟨t,ht,af,bf,l,r⟩:=lemma49 h k mx bp opt mf mg ne order
  constructor
  · intro z nz i j e
    rcases e with e|e
    · have eq:=only_other u.best.1 (show u.cyc.e (g.1,g.2) from mg.2.1) e ht.1 nz ht.2.2.1
      subst z;exact l i j
    subst z;exact af
  · intro z nz i j e
    rcases e with e|e
    · have eq:=only_other u.best.1 (reverse_cycle u.best.1 (show u.cyc.e (g.1,g.2) from mg.2.1))
        e ht.2.1 nz ht.2.2.2.1
      subst z;exact r j i
    subst z;exact bf
lemma splice_neighbours (cy:Cycle G.adj C) (dy:Cycle G.adj D)
    (sep:Apart C.v D.v) (cov:Covers M C D)
    (cf:C.e f) (dg:D.e g)
    (lf:∀z, z≠f.2 → Free M z f.1) (rg:∀z, z≠g.2 → Free M z g.1)
    (one:∀z, C.e (f.1,z) → z≠f.2 → z≠g.1 → z≠g.2 → G.adj g.1 z)
    (two:∀z, D.e (g.1,z) → z≠g.2 → z≠f.1 → z≠f.2 → G.adj f.1 z):
    Goal G M:=by
  obtain ⟨i,hi,ni⟩:=other_incident cy cf
  obtain ⟨j,hj,nj⟩:=other_incident dy dg
  have vi:C.v i:=(cy.inc hi).2
  have vj:D.v j:=(dy.inc hj).2
  have gx:=one i hi ni (fun e=>sep _ (e ▸ vi) (dy.inc dg).1)
    (fun e=>sep _ (e ▸ vi) (dy.inc dg).2)
  have fy:=two j hj nj (fun e=>sep _ (cy.inc cf).1 (e ▸ vj))
    (fun e=>sep _ (cy.inc cf).2 (e ▸ vj))
  obtain ⟨P,p,lp,_,cp⟩:=open_other cy cf hi
  obtain ⟨Q,q,lq,_,dq⟩:=open_other dy dg hj
  rw [cp,dq] at sep cov
  exact splice p q lp lq sep fy gx (lf _ ni) (rg _ nj) cov
lemma free_flip (h:Hyp G M) (mf:f∈M) (z:V n) (ne:z≠f.1):
    Free M z f.2:=by
  intro e me o
  by_cases ef:e=f
  · subst e
    rcases o with ⟨l,_⟩|⟨l,_⟩
    · exact ne l.symm
    have ed:=h.mat.1 _ mf
    exact G.ir _ (l ▸ ed:G.adj f.2 f.2)
  obtain ⟨_,a,_,b⟩:=disjoint_matching h.mat mf me ef
  exact o.elim (fun z=>b z.2) (fun z=>a z.1)
lemma splice_selected (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (opt:Optimal u) (S:SplitResult u a b x y)
    (ra:u.pr.col.red a) (rb:u.pr.col.red b)
    (bx:u.pr.col.blue x) (by':u.pr.col.blue y) (nx:¬u.cyc.e (a,x))
    (mf:MixedAt u f) (mg:MixedAt u g) (lf:S.arcs.L.e f) (rg:S.arcs.R.e g)
    (fg:∀r:Cut u f, ExactCut r → Arrangement r g)
    (gf:∀t:Cut u g, ExactCut t → Arrangement t f):Goal G M:=by
  have cf:=S.left f lf
  have dg:=S.right g rg
  have ne:g≠f:=by
    intro eq;subst g
    exact S.dis _ (S.cy.inc cf).1 (S.dy.inc dg).1
  obtain ⟨l,r⟩:=both_cross h k mx bp opt mf mg ne fg
  obtain ⟨l',r'⟩:=both_cross h k mx bp opt mg mf ne.symm gf
  by_cases hfa:f.1=a
  · have fx:f.2≠x:=by
      intro e
      exact nx (Eq.mp (congrArg u.cyc.e (show f=(a,x) from Prod.ext hfa e)) mf.2.1)
    have fa:f.2≠a:=fun e=>u.pr.col.apart _ ra (e ▸ mf.2.2.2)
    have gb:g.2≠b:=fun e=>u.pr.col.apart _ rb (e ▸ mg.2.2.2)
    apply splice_neighbours (f:=f.swap) (g:=g.swap) S.cy S.dy S.dis S.cov
      (reverse_cycle S.cy (show S.C.e (f.1,f.2) from cf))
      (reverse_cycle S.dy (show S.D.e (g.1,g.2) from dg))
      (free_flip h mf.1) (free_flip h mg.1)
    · intro z e n i j
      exact r' _ n i j (Or.inl (S.oldL _ _ e (u.best.1.inc mf.2.1).2 fa fx))
    · intro z e n i j
      apply r _ n i j
      rcases S.oldR _ _ e (u.best.1.inc mg.2.1).2 with t|t|t
      · exact Or.inl t
      · exact (gb t.1).elim
      · exact Or.inr t.2
  · have fx:f.1≠x:=fun e=>u.pr.col.apart _ (e ▸ mf.2.2.1) bx
    have gy:g.1≠y:=fun e=>u.pr.col.apart _ (e ▸ mg.2.2.1) by'
    apply splice_neighbours S.cy S.dy S.dis S.cov cf dg
      (fun _=>incident_free h mf.1) (fun _=>incident_free h mg.1)
    · intro z e n i j
      exact l' _ n i j (Or.inl (S.oldL _ _ e (u.best.1.inc mf.2.1).1 hfa fx))
    · intro z e n i j
      apply l _ n i j
      rcases S.oldR _ _ e (u.best.1.inc mg.2.1).1 with t|t|t
      · exact Or.inl t
      · exact Or.inr t.2
      · exact (gy t.1).elim
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q:Trc n}
  {f g:Edge n} {u:Choice G M} {a b x y:V n}
def Across (C:Trc n) (f g:Edge n) (a b:V n):=
  ∀S:Reg n, (∀i j, C.e (i,j) → ¬Same f i j → ¬Same g i j → (S i↔S j)) → 
    (S a↔S b)
lemma Across.sym (p:Across C f g a b):Across C f g b a:=
  fun S h=>(p S h).symm
lemma Across.flipEdges (p:Across C f g a b):Across C g f a b:=
  fun S h=>p S (fun i j hit l r=>h i j hit r l)
lemma Across.join (p:Across C f g a x) (q:Across C f g x b):Across C f g a b:=
  fun S h=>(p S h).trans (q S h)
lemma segment_cross (seg:OnSegment G M C a b) (mf:f∈M) (mg:g∈M):
    Across C f g a b:=by
  obtain ⟨ha,hb,T,p⟩:=seg
  clear ha hb
  intro S h
  induction p with
  | one=>exact Iff.rfl
  | join _ _ e _ i j=>exact i.trans ((h _ _ e.2 (e.1.2 _ mf) (e.1.2 _ mg)).trans j)
lemma connected_parallel (h:Hyp G M) (s:Shortest u) {r:Cut u f}
    (hr:ExactCut r) (mg:MixedAt u g) (ne:g≠f)
    (reach:Across u.cyc f g f.2 g.1):Parallel r g:=by
  have hg:=r.kept g mg.1 ne (fun e=>u.missed (e ▸ mg.2.1))
  obtain ⟨i,j,U,W,o,p,q,d,eq⟩:=splitEdge r.path hg
  rcases o with ⟨l,k⟩|⟨l,k⟩
  · subst i;subst j;exact ⟨_,_,p,q,d,eq⟩
  exfalso
  subst i;subst j
  obtain ⟨sx,ty,_⟩:=switch48 h s r
  have outside:=r.excludes
  rw [eq] at outside
  have na:¬U.v f.1:=fun m=>outside.1 (Or.inl m)
  have nb:¬W.v f.2:=fun m=>outside.2 (Or.inr m)
  have ab:f.1≠f.2:=fun e=>
    G.ir _ (e ▸ h.mat.1 _ r.inc:G.adj f.2 f.2)
  let S:Reg n:=fun z=>U.v z∨z=f.2
  have neg:∀z, W.v z → ¬S z:=by
    intro z hz t
    exact t.elim (fun v=>d z v hz) (fun e=>nb (e ▸ hz))
  apply neg _ q.ends.1
  apply (reach S ?_).mp (Or.inr rfl)
  intro v w hit nf ng
  have atEnd:∀z t, u.cyc.e (z,t) → ¬Same f z t → (z=f.1∨z=f.2) → (S z↔S t):=by
    intro z t e no e'
    rcases e' with l|l <;> subst z
    · have other:=only_other u.best.1 (show u.cyc.e (f.1,f.2) from r.seen)
        e hr.1 (fun u=>no (Or.inl ⟨rfl,u.symm⟩)) hr.2.2.1
      rw [other,← sx]
      exact iff_of_false (fun l=>l.elim na ab) (neg _ q.ends.2)
    · have other:=only_other u.best.1
        (reverse_cycle u.best.1 (show u.cyc.e (f.1,f.2) from r.seen)) e hr.2.1
        (fun u=>no (Or.inr ⟨u.symm,rfl⟩)) hr.2.2.2.1
      rw [other,← ty]
      exact iff_of_true (Or.inr rfl) (Or.inl p.ends.1)
  by_cases ev:v=f.1∨v=f.2
  · exact atEnd _ _ hit nf ev
  by_cases ew:w=f.1∨w=f.2
  · exact (atEnd _ _ (reverse_cycle u.best.1 hit) (fun l=>nf (flip.mp l)) ew).symm
  have t:=hr.2.2.2.2.2.1 v w hit (fun l=>ev (Or.inl l)) (fun l=>ew (Or.inl l))
    (fun l=>ev (Or.inr l)) (fun l=>ew (Or.inr l))
  rw [eq] at t
  change U.e (v,w)∨W.e (v,w)∨(v=g.2∧w=g.1)∨(v=g.1∧w=g.2) at t
  rcases t with m|m|m|m
  · exact iff_of_true (Or.inl (p.inc m).1) (Or.inl (p.inc m).2)
  · exact iff_of_false (neg _ (q.inc m).1) (neg _ (q.inc m).2)
  · exact (ng (Or.inr ⟨m.2.symm,m.1.symm⟩)).elim
  · exact (ng (Or.inl ⟨m.1.symm,m.2.symm⟩)).elim
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {P Q:Trc n}
  {f g:Edge n} {u:Choice G M} {a b x y:V n}
def Forward (u:Choice G M) (a b:V n) (P:Trc n) (f:Edge n):=
  MixedAt u f∧∃U W, Path G.adj a f.1 U∧Path G.adj f.2 b W∧
    Apart U.v W.v∧P=glue U W f.1 f.2
lemma Forward.hit (r:Forward u a b P f):P.e f:=by
  obtain ⟨_,_,_,_,_,_,rfl⟩:=r
  exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
lemma Forward.append (r:Forward u a b P f) (q:Path G.adj x y Q)
    (e:G.adj b x) (d:Apart P.v Q.v):Forward u a y (glue P Q b x) f:=by
  obtain ⟨m,U,W,p,w,s,rfl⟩:=r
  exact ⟨m,U,_,p,w.join q e (fun z h=>d z (Or.inr h)),
    fun z h k=>Or.elim k (s z h) (d z (Or.inl h)),glue_assoc _ _ _ _ _ _ _⟩
lemma Forward.prepend (r:Forward u x y Q f) (p:Path G.adj a b P)
    (e:G.adj b x) (d:Apart P.v Q.v):Forward u a y (glue P Q b x) f:=by
  obtain ⟨m,U,W,t,w,s,rfl⟩:=r
  exact ⟨m,_,W,p.join t e (fun z h k=>d z h (Or.inl k)),w,
    fun z h k=>Or.elim h (fun l=>d z l (Or.inr k)) (fun l=>s z l k),
    (glue_assoc _ _ _ _ _ _ _).symm⟩
lemma glue_rev (P Q:Trc n) (a b:V n):glue P Q a b=glue Q P b a:=by
  unfold glue;congr 1
  · funext z;exact propext or_comm
  · funext f;rw [flip (e:=f) (a:=a) (b:=b),or_left_comm]
  · exact Nat.add_comm _ _
lemma find_forward (normal:Normal u) (p:Path G.adj a b P)
    (sub:∀z, P.v z → u.cyc.v z) (edges:∀e, P.e e → u.cyc.e e)
    (red:u.pr.col.red a) (blue:u.pr.col.blue b):∃f, Forward u a b P f:=by
  induction p with
  | one=>exact (u.pr.col.apart _ red blue).elim
  | @join a b c d A B l r bc dis i j=>
    by_cases bl:u.pr.col.blue b
    · obtain ⟨f,h⟩:=i (fun z h=>sub _ (Or.inl h)) (fun z h=>edges _ (Or.inl h)) red bl
      exact ⟨_,h.append r bc dis⟩
    by_cases rc:u.pr.col.red c
    · obtain ⟨f,h⟩:=j (fun z h=>sub _ (Or.inr h))
        (fun z h=>edges _ (Or.inr (Or.inl h))) rc blue
      exact ⟨_,h.prepend l bc dis⟩
    have rb:=((u.pr.col.part _).mp (sub _ (Or.inl l.ends.2))).resolve_right bl
    have cb:=((u.pr.col.part _).mp (sub _ (Or.inr r.ends.1))).resolve_left rc
    have e:u.cyc.e (b,c):=edges _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have m:(b,c)∈M:=by
      apply Classical.byContradiction
      intro no
      apply bl
      apply blue_step u cb (reverse_cycle u.best.1 e)
      intro g mg h
      rcases h with ⟨z,t⟩|⟨z,t⟩
      · exact normal g mg (Eq.mp (congrArg u.cyc.e (Prod.ext z t).symm) (reverse_cycle u.best.1 e))
          ⟨z.symm ▸ cb,t.symm ▸ rb⟩
      exact no (Eq.mp (congrArg (fun o=>o∈M) (Prod.ext z t)) mg)
    exact ⟨(b,c),⟨m,e,rb,cb⟩,_,_,l,r,dis,rfl⟩
lemma backward_of_second (h:Hyp G M) (normal:Normal u) (t:Forward u a b P f)
    (sub:∀z, P.v z → u.cyc.v z) (edges:∀e, P.e e → u.cyc.e e)
    (mg:MixedAt u g) (pg:P.e g) (ne:g≠f):∃e, Forward u b a P e:=by
  obtain ⟨mf,U,W,p,q,d,rfl⟩:=t
  have tail:∀{i j L}, Path G.adj i j L → (∀z, L.v z → (glue U W f.1 f.2).v z) → 
      (∀e, L.e e → (glue U W f.1 f.2).e e) → 
      u.pr.col.red j → u.pr.col.blue i → ∃e, Forward u j i L e:=
    fun r s t h k=>find_forward normal (revP r)
      (fun z hz=>sub z (s _ hz)) (fun e he=>edges _ (t _ he)) h k
  have adj:=h.mat.1 f mf.1
  rw [glue_rev]
  rcases (show U.e g∨W.e g∨Same g f.1 f.2 from pg) with hit|hit|o
  · obtain ⟨i,j,A,B,ord,l,r,s,eq⟩:=splitEdge p hit
    have lft:∃e, Forward u f.1 a U e:=by
      rcases ord with ⟨l1,l2⟩|⟨l1,l2⟩
      · have bj:u.pr.col.blue j:=l2 ▸ mg.2.2.2
        subst U
        obtain ⟨e,w⟩:=tail r (fun z k=>Or.inl (Or.inr k))
          (fun z k=>Or.inl (Or.inr (Or.inl k))) mf.2.2.1 bj
        rw [glue_rev]
        have ij:u.cyc.e (i,j):=edges _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
        exact ⟨_,w.append (revP l) (G.sym (cy_adj u.best.1 ij)) s.symm⟩
      · subst i;subst j;subst U
        rw [glue_rev]
        exact ⟨_,mg,_,_,revP r,revP l,s.symm,rfl⟩
    obtain ⟨e,w⟩:=lft
    exact ⟨_,w.prepend (revP q) (G.sym adj) d.symm⟩
  · obtain ⟨i,j,A,B,ord,l,r,s,eq⟩:=splitEdge q hit
    have rgt:∃e, Forward u b f.2 W e:=by
      rcases ord with ⟨l1,l2⟩|⟨l1,l2⟩
      · have ri:u.pr.col.red i:=l1 ▸ mg.2.2.1
        subst W
        obtain ⟨e,w⟩:=tail l (fun z k=>Or.inr (Or.inl k))
          (fun z k=>Or.inr (Or.inl (Or.inl k))) ri mf.2.2.2
        rw [glue_rev]
        have ij:u.cyc.e (i,j):=
          edges _ (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
        exact ⟨_,w.prepend (revP r) (G.sym (cy_adj u.best.1 ij)) s.symm⟩
      · subst i;subst j;subst W
        rw [glue_rev]
        exact ⟨_,mg,_,_,revP r,revP l,s.symm,rfl⟩
    obtain ⟨e,w⟩:=rgt
    exact ⟨_,w.append (revP p) (G.sym adj) d.symm⟩
  exact (ne (same_mat h.mat mf.1 mg.1 o)).elim
lemma outside_cross (p:Path G.adj a b P) (edges:∀e, P.e e → u.cyc.e e)
    (nf:¬P.e f) (ng:¬P.e g):Across u.cyc f g a b:=by
  intro S step
  induction p with
  | one=>exact Iff.rfl
  | @join a b c d A B l r e dis i j=>
    have left:=i (fun _ t=>edges _ (Or.inl t)) (fun t=>nf (Or.inl t)) (fun t=>ng (Or.inl t))
    have right:=j (fun _ t=>edges _ (Or.inr (Or.inl t)))
      (fun t=>nf (Or.inr (Or.inl t))) (fun t=>ng (Or.inr (Or.inl t)))
    exact left.trans ((step b c (edges _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
      (fun t=>nf (Or.inr (Or.inr t))) (fun t=>ng (Or.inr (Or.inr t)))).trans right)
lemma Forward.parts (r:Forward u a b P f) (edges:∀e, P.e e → u.cyc.e e)
    (ng:¬P.e g):Across u.cyc f g a f.1∧Across u.cyc f g f.2 b:=by
  obtain ⟨_,U,W,p,q,d,rfl⟩:=r
  exact ⟨outside_cross p (fun e t=>edges _ (Or.inl t))
    (fun h=>d _ (p.inc h).2 q.ends.1) (fun h=>ng (Or.inl h)),
    outside_cross q (fun e t=>edges _ (Or.inr (Or.inl t)))
    (fun h=>d _ p.ends.2 (q.inc h).1) (fun h=>ng (Or.inr (Or.inl h)))⟩
lemma two_way (l:Forward u a x P f) (r:Forward u y b Q g)
    (p:Path G.adj a x P) (q:Path G.adj y b Q) (dis:Apart P.v Q.v)
    (es:∀i, P.e i∨Q.e i → u.cyc.e i)
    (ab:OnSegment G M u.cyc a b) (xy:OnSegment G M u.cyc x y):
    Across u.cyc f g f.2 g.1∧Across u.cyc g f g.2 f.1:=by
  obtain ⟨s,t⟩:=l.parts (g:=g) (fun i he=>es _ (Or.inl he))
    (fun e=>dis _ (p.inc e).1 (q.inc r.hit).1)
  obtain ⟨v,w⟩:=r.parts (g:=f) (fun i he=>es _ (Or.inr he))
    (fun e=>dis _ (p.inc l.hit).1 (q.inc e).1)
  exact ⟨(t.join (segment_cross xy l.1.1 r.1.1)).join v.flipEdges,
    (w.join (segment_cross ab r.1.1 l.1.1).sym).join s.flipEdges⟩
lemma exactly_two {f g:Edge n} (ne:f≠g) (C:Trc n)
    (nd:M.Nodup) (mf:f∈M) (mg:g∈M)
    (all:∀i∈M, C.e i↔i=f∨i=g):score C M=2:=by
  classical
  have count:∀L:Mat n, L.Nodup → (∀i∈L, C.e i↔i=f∨i=g) → 
      score C L=(if f∈L then 1 else 0) + (if g∈L then 1 else 0):=by
    intro L
    induction L with
    | nil=>simp [score]
    | cons z L ih=>
      intro d t
      obtain ⟨no,h⟩:=List.nodup_cons.mp d
      rw [score,ih h (fun i hi=>t _ (List.mem_cons_of_mem _ hi))]
      have w:=t z (by simp)
      by_cases a:z=f
      · subst z
        simp [w,ne.symm,no]
      by_cases b:z=g
      · subst z
        simp [w,ne,no,Nat.add_comm]
      simp [w,a,b,Ne.symm a,Ne.symm b]
  simpa [mf,mg] using count M nd all
def Chosen (A:ArcPair u a b x y):=
  ∃f g, MixedAt u f∧MixedAt u g∧A.L.e f∧A.R.e g∧
    (u.mixed=2∨Across u.cyc f g f.2 g.1∧Across u.cyc g f g.2 f.1)
lemma reverse_seg (t:OnSegment G M u.cyc a b):OnSegment G M u.cyc b a:=by
  let H:Graph n:=⟨SegRel u,fun h=>
    ⟨⟨G.sym h.1.1,fun e m o=>h.1.2 _ m (flip.mp o)⟩,reverse_cycle u.best.1 h.2⟩,
    fun v h=>G.ir v h.1.1⟩
  obtain ⟨ha,hb,P,p⟩:=t
  exact ⟨hb,ha,_,revP (G:=H) p⟩
lemma choose_pair (h:Hyp G M) (normal:Normal u) (A:ArcPair u a b x y)
    (ra:u.pr.col.red a) (rb:u.pr.col.red b)
    (bx:u.pr.col.blue x) (by':u.pr.col.blue y)
    (ab:OnSegment G M u.cyc a b) (xy:OnSegment G M u.cyc x y):Chosen A:=by
  have vl:=fun i hi=>A.sub i (Or.inl hi)
  have vr:=fun i hi=>A.sub i (Or.inr hi)
  have el:=fun i hi=>A.edges i (Or.inl hi)
  have er:=fun i hi=>A.edges i (Or.inr hi)
  obtain ⟨f,l⟩:=find_forward normal A.l vl el ra bx
  obtain ⟨g,r⟩:=find_forward normal (revP A.r) vr er rb by'
  by_cases extra:∃i, MixedAt u i∧i≠f∧i≠g
  · obtain ⟨i,m,ni,nj⟩:=extra
    rcases A.keep i m.1 (fun e=>u.missed (e ▸ m.2.1)) with hit|hit
    · obtain ⟨e,q⟩:=backward_of_second h normal l vl el m hit ni
      obtain ⟨c,d⟩:=two_way r q (revP A.r) (revP A.l) A.dis.symm
        (fun i t=>A.edges _ t.symm) (by exact reverse_seg ab) (by exact reverse_seg xy)
      exact ⟨_,_,q.1,r.1,q.hit,r.hit,Or.inr ⟨d,c⟩⟩
    obtain ⟨e,q⟩:=backward_of_second h normal r vr er m hit nj
    exact ⟨_,_,l.1,q.1,l.hit,q.hit,Or.inr (two_way l q A.l A.r A.dis A.edges ab xy)⟩
  refine ⟨_,_,l.1,r.1,l.hit,r.hit,Or.inl ?_⟩
  have ne:f≠g:=by
    intro eq;subst g;exact A.dis _ (A.l.inc l.hit).1 (A.r.inc r.hit).1
  unfold Choice.mixed
  apply exactly_two ne _ (matching_nd h.mat) l.1.1 r.1.1
  intro i mi
  constructor
  · rintro ⟨hit,col⟩
    have m:MixedAt u i:=⟨mi,hit,col.resolve_right (normal i mi hit)⟩
    by_cases eq:i=f
    · exact Or.inl eq
    exact Or.inr (Classical.byContradiction fun no=>extra ⟨_,m,eq,no⟩)
  · rintro (eq|eq)
    · subst i;exact ⟨l.1.2.1,Or.inl l.1.2.2⟩
    subst i;exact ⟨r.1.2.1,Or.inl r.1.2.2⟩
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {P Q:Trc n}
  {f g:Edge n} {u v:Choice G M} {a b x y:V n}
noncomputable section
open Classical
def ink (R:Reg n) (x:V n):=if R x then 1 else 0
def mass (u:Choice G M) (f:Edge n):=
  if f=u.edge then 1 else ink u.pr.col.red f.1 + ink u.pr.col.red f.2
end
def BalancedEnds (u:Choice G M):=(M.map (mass u)).sum=M.length
def Change (u:Choice G M) (g:Edge n):=
  u.cyc.e g∧((u.pr.col.red g.1∧u.pr.col.blue g.2)∨
    (u.pr.col.blue g.1∧u.pr.col.red g.2))
lemma MixedAt.change (m:MixedAt u f):Change u f:=⟨m.2.1,Or.inl m.2.2⟩
lemma strict_sum {α:Type} {F H:α → Nat} (L:List α)
    (le:∀i∈L, F i ≤ H i):
    (L.map F).sum ≤ (L.map H).sum∧
    ((L.map F).sum=(L.map H).sum → ∀i∈L, F i=H i):=by
  induction L with
  | nil=>simp
  | cons i L ih=>
    obtain ⟨d,e⟩:=ih (fun z h=>le z (List.mem_cons_of_mem _ h))
    have l:=le i (by simp)
    simp only [List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro eq z hz
    rcases List.mem_cons.mp hz with rfl|h
    · omega
    exact e (by omega) z h
open Classical
lemma score_mono {C D:Trc n} (m:∀i∈M, C.e i → D.e i):
    score C M ≤ score D M∧(score C M=score D M → ∀i∈M, D.e i → C.e i):=by
  induction M with
  | nil=>simp [score]
  | cons i L ih=>
    obtain ⟨d,e⟩:=ih (fun z h=>m z (List.mem_cons_of_mem _ h))
    have l:=m i (by simp)
    rw [score,score]
    have cl:(if C.e i then 1 else 0) ≤ (if D.e i then 1 else 0):=by
      split <;> split <;> first | omega | contradiction | exact absurd (l (by assumption)) (by assumption)
    refine ⟨by omega,?_⟩
    intro eq z hz h
    rcases List.mem_cons.mp hz with rfl|t
    · apply Classical.byContradiction
      intro no
      rw [if_pos h,if_neg no] at eq
      omega
    exact e (by omega) z t h
lemma only_changes (h:Hyp G M) (small:u.mixed ≤ 2)
    (mf:f∈M) (mg:g∈M) (ne:g≠f)
    (cf:Change u f) (cg:Change u g):
    ∀i∈M, Change u i → i=f∨i=g:=by
  let C:={u.cyc with e:=fun i=>i=f∨i=g}
  let D:={u.cyc with e:=Change u}
  have eq:score C M=2:=exactly_two ne.symm C (matching_nd h.mat) mf mg (fun _ _=>Iff.rfl)
  have le:score D M ≤ 2:=small
  have sub:∀i∈M, C.e i → D.e i:=by
    intro i mi hi
    rcases (show i=f∨i=g from hi) with rfl|rfl <;> assumption
  obtain ⟨l,e⟩:=score_mono sub
  exact e (by omega)
lemma constant_on (u:Choice G M) (p:Path G.adj a b P)
    (es:∀i, P.e i → u.cyc.e i) (vs:∀z, P.v z → u.cyc.v z)
    (none:∀i∈M, P.e i → ¬Change u i):
    ∀z, P.v z → (u.pr.col.blue a↔u.pr.col.blue z):=by
  induction p with
  | one=>intro z h;rw [show z=_ from h]
  | @join a b c d U W l r e dis i j=>
    have left:=i (fun _ h=>es _ (Or.inl h)) (fun _ h=>vs _ (Or.inl h))
      (fun _ m h=>none _ m (Or.inl h))
    have right:=j (fun _ h=>es _ (Or.inr (Or.inl h))) (fun _ h=>vs _ (Or.inr h))
      (fun _ m h=>none _ m (Or.inr (Or.inl h)))
    have bc:u.cyc.e (b,c):=es _ (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have same:u.pr.col.blue b↔u.pr.col.blue c:=by
      by_cases fr:Free M b c
      · exact ⟨fun h=>blue_step u h bc fr,fun h=>blue_step u h (reverse_cycle u.best.1 bc)
          (fun i m t=>fr i m (flip.mp t))⟩
      have mem:∃i∈M, Same i b c:=by
        apply Classical.byContradiction
        exact fun no=>fr (fun i m t=>no ⟨i,m,t⟩)
      obtain ⟨z,m,t⟩:=mem
      have no:=none z m (Or.inr (Or.inr t))
      have ez:=es _ (Or.inr (Or.inr t))
      have rb:=(u.pr.col.part _).mp (vs b (Or.inl l.ends.2))
      have rc:=(u.pr.col.part _).mp (vs c (Or.inr r.ends.1))
      constructor
      · intro hb
        apply Classical.byContradiction
        intro nc
        have hc:=rc.resolve_right nc
        apply no;refine ⟨ez,?_⟩
        rcases t with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t]
        · exact Or.inr ⟨hb,hc⟩
        exact Or.inl ⟨hc,hb⟩
      · intro hc
        apply Classical.byContradiction
        intro nb
        have hb:=rb.resolve_right nb
        apply no;refine ⟨ez,?_⟩
        rcases t with ⟨s,t⟩|⟨s,t⟩ <;> rw [s,t]
        · exact Or.inl ⟨hb,hc⟩
        exact Or.inr ⟨hc,hb⟩
    intro z hz
    exact Or.elim hz (left z) (fun h=>((left b l.ends.2).trans same).trans (right z h))
lemma mass_one (m:MixedAt u f):mass u f=1:=by
  have no:=u.pr.col.apart f.2
  have nr:¬u.pr.col.red f.2:=fun r=>no r m.2.2.2
  simp [mass,ink,m.2.2.1,nr]
lemma mass_order (u v:Choice G M) (i:Edge n)
    (no:i≠u.edge) (no':i≠v.edge)
    (le:∀z, z=i.1∨z=i.2 → u.pr.col.red z → v.pr.col.red z):
    mass u i ≤ mass v i:=by
  have step:∀z, z=i.1∨z=i.2 → ink u.pr.col.red z ≤ ink v.pr.col.red z:=by
    intro z t
    by_cases r:u.pr.col.red z
    · simp [ink,r,le z t r]
    simp [ink,r]
  rw [mass,mass,if_neg no,if_neg no']
  exact Nat.add_le_add (step _ (Or.inl rfl)) (step _ (Or.inr rfl))
lemma mass_rigid (bu:BalancedEnds u) (bv:BalancedEnds v)
    (mv:MixedAt u v.edge) (mu:MixedAt v u.edge)
    (mg:MixedAt u g) (ne:g≠v.edge)
    (comp:(∀i∈M, i≠u.edge → i≠v.edge → mass u i ≤ mass v i)∨
      (∀i∈M, i≠u.edge → i≠v.edge → mass v i ≤ mass u i))
    (one:v.pr.col.red g.1∨v.pr.col.blue g.2):
    v.pr.col.red g.1∧v.pr.col.blue g.2:=by
  have e1:mass u u.edge=mass v u.edge:=by rw [mass_one mu];simp [mass]
  have e2:mass u v.edge=mass v v.edge:=by rw [mass_one mv];simp [mass]
  have eq:(M.map (mass u)).sum=(M.map (mass v)).sum:=bu.trans bv.symm
  have me:mass u g=mass v g:=by
    rcases comp with l|l
    · apply (strict_sum (F:=mass u) (H:=mass v) M _).2 eq g mg.1
      intro i mi
      by_cases a:i=u.edge
      · subst i;exact Nat.le_of_eq e1
      by_cases b:i=v.edge
      · subst i;exact Nat.le_of_eq e2
      exact l _ mi a b
    · symm
      apply (strict_sum (F:=mass v) (H:=mass u) M _).2 eq.symm g mg.1
      intro i mi
      by_cases a:i=u.edge
      · subst i;exact Nat.le_of_eq e1.symm
      by_cases b:i=v.edge
      · subst i;exact Nat.le_of_eq e2.symm
      exact l _ mi a b
  rw [mass_one mg,mass,if_neg ne] at me
  rcases one with r|b
  · refine ⟨r,?_⟩
    apply ((v.pr.col.part _).mp (v.best.1.inc (v.rest _ mg.1 ne)).2).resolve_left
    intro r2
    simp [ink,r,r2] at me
  · refine ⟨?_,b⟩
    have no:¬v.pr.col.red g.2:=fun h=>v.pr.col.apart _ h b
    exact Classical.byContradiction fun n=>by simp [ink,no,n] at me
lemma two_preserve (h:Hyp G M) (opt:Optimal u) (bu:BalancedEnds u)
    (bv:BalancedEnds v) (d:u.mixed=2) (mf:MixedAt u f) (mg:MixedAt u g)
    (ne:g≠f) {r:Cut u f} (hr:ExactCut r)
    (eq:v.cyc=r.newCycle) (ve:v.edge=f) (sv:Shortest v)
    (opp:¬Parallel r g):v.pr.col.red g.1∧v.pr.col.blue g.2:=by
  obtain ⟨sx,ty,af,bf,_⟩:=switch48 h opt.1 r
  have e:v.cyc.e u.edge:=by rw [eq];exact Or.inl (Or.inr
    (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))
  have mu:MixedAt v u.edge:=⟨u.inside,e,
    v.pr.redNeighbors _ (v.best.1.inc e).1 (by rw [ve];exact G.sym af),
    v.pr.blueNeighbors _ (v.best.1.inc e).2 (by rw [ve];exact G.sym bf)⟩
  have vm:∀i, r.P.e i → v.cyc.e i:=by
    rw [eq];exact fun _ t=>Or.inl (Or.inl t)
  have vs:∀i, r.P.v i → v.cyc.v i:=by
    rw [eq];exact fun _ t=>Or.inl t
  have noU:¬r.P.v u.edge.1:=fun z=>u.off.1 (r.part _ z)
  have nf:=r.excludes.1
  have us:=r.part
  have ue:=hr.2.2.2.2.2.2
  have gr:=r.kept g mg.1 ne (fun t=>u.missed (t ▸ mg.2.1))
  have redS:v.pr.col.red r.s:=v.pr.redNeighbors _ (vs _ r.path.ends.2)
    (by rw [ve,sx];exact cy_adj u.best.1 hr.1)
  have blueT:v.pr.col.blue r.t:=v.pr.blueNeighbors _ (vs _ r.path.ends.1)
    (by rw [ve,ty];exact cy_adj u.best.1 hr.2.1)
  have cut:∃U W, Path G.adj r.t g.2 U∧Path G.adj g.1 r.s W∧
      Apart U.v W.v∧r.P=glue U W g.2 g.1:=by
    obtain ⟨i,j,U,W,o,p,q,sep,sp⟩:=splitEdge r.path gr
    rcases o with ⟨l,k⟩|⟨l,k⟩ <;> subst i <;> subst j
    · exact (opp ⟨_,_,p,q,sep,sp⟩).elim
    exact ⟨_,_,p,q,sep,sp⟩
  obtain ⟨U,W,p,q,sep,sp⟩:=cut
  have inL:∀i, U.v i → r.P.v i:=by rw [sp];exact fun _ t=>Or.inl t
  have inR:∀i, W.v i → r.P.v i:=by rw [sp];exact fun _ t=>Or.inr t
  have eL:∀i, U.e i → r.P.e i:=by rw [sp];exact fun _ t=>Or.inl t
  have eR:∀i, W.e i → r.P.e i:=by rw [sp];exact fun _ t=>Or.inr (Or.inl t)
  have only:=only_changes h (Nat.le_of_eq d) mf.1 mg.1 ne mf.change mg.change
  have oldL:=constant_on u (revP p) (fun i z=>ue _ (eL _ z))
    (fun i z=>us _ (inL _ z)) (by
      intro i mi hit c
      rcases only i mi c with a|a <;> subst i
      · exact nf (inL _ (p.inc hit).1)
      exact sep _ (p.inc hit).1 q.ends.1)
  have oldR:=constant_on u q (fun i z=>ue _ (eR _ z))
    (fun i z=>us _ (inR _ z)) (by
      intro i mi hit c
      rcases only i mi c with a|a <;> subst i
      · exact nf (inR _ (q.inc hit).1)
      exact sep _ p.ends.2 (q.inc hit).2)
  have either:(∀i∈M, U.e i → ¬Change v i)∨(∀i∈M, W.e i → ¬Change v i):=by
    by_cases has:∃i∈M, U.e i∧Change v i
    · obtain ⟨i,mi,hi,ci⟩:=has
      have ni:i≠u.edge:=by intro e;subst i;exact noU (inL _ (p.inc hi).1)
      have uniq:=only_changes h (Nat.le_trans (opt.2 v sv) (Nat.le_of_eq d))
        u.inside mi ni mu.change ci
      right
      intro j mj hj cj
      rcases uniq j mj cj with a|a <;> subst j
      · exact noU (inR _ (q.inc hj).1)
      exact sep _ (p.inc hi).1 (q.inc hj).1
    exact Or.inl (fun i mi hi ci=>has ⟨i,mi,hi,ci⟩)
  have mem:∀i∈M, i≠u.edge → i≠v.edge → 
      ∀z, z=i.1∨z=i.2 → U.v z∨W.v z:=by
    intro i mi no nf z hz
    have m:=r.path.inc (r.kept _ mi (by rw [ve] at nf;exact nf) no)
    rw [sp] at m
    rcases hz with rfl|rfl
    · exact m.1
    exact m.2
  apply mass_rigid bu bv (by rw [ve];exact mf) mu mg (by rw [ve];exact ne)
  · rcases either with l|l
    · have same:=constant_on v p (fun i z=>vm _ (eL _ z)) (fun i z=>vs _ (inL _ z)) l
      right
      intro i mi nu nv
      apply mass_order _ _ _ nv nu
      intro z hz red
      rcases mem i mi nu nv z hz with a|a
      · exact (v.pr.col.apart _ red ((same z a).mp blueT)).elim
      exact ((u.pr.col.part _).mp (us _ (inR _ a))).resolve_right
        (fun b=>u.pr.col.apart _ mg.2.2.1 ((oldR z a).mpr b))
    · have same:=constant_on v (revP q) (fun i z=>vm _ (eR _ z))
        (fun i z=>vs _ (inR _ z)) l
      left
      intro i mi nu nv
      apply mass_order _ _ _ nu nv
      intro z hz red
      rcases mem i mi nu nv z hz with a|a
      · exact (u.pr.col.apart _ red ((oldL z a).mp mg.2.2.2)).elim
      exact ((v.pr.col.part _).mp (vs _ (inR _ a))).resolve_right
        (fun b=>v.pr.col.apart _ redS ((same z a).mpr b))
  · rcases either with l|l
    · have same:=constant_on v p (fun i z=>vm _ (eL _ z)) (fun i z=>vs _ (inL _ z)) l
      exact Or.inr ((same _ p.ends.2).mp blueT)
    · have same:=constant_on v (revP q) (fun i z=>vm _ (eR _ z))
        (fun i z=>vs _ (inR _ z)) l
      exact Or.inl (((v.pr.col.part _).mp (vs _ (inR _ q.ends.1))).resolve_right
        (fun b=>v.pr.col.apart _ redS ((same _ q.ends.1).mpr b)))
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {P:Trc n}
  {f g:Edge n} {u v:Choice G M} {a b x y:V n}
noncomputable def endpointCount (u:Choice G M) (R:Reg n) (i:Edge n):=
  if i=u.edge then 0 else ink R i.1 + ink R i.2
def EqualEnds (u:Choice G M):=
  (M.map (endpointCount u u.pr.col.red)).sum=
    (M.map (endpointCount u u.pr.col.blue)).sum
lemma mass_balanced (eq:EqualEnds u):BalancedEnds u:=by
  have col:∀z, u.cyc.v z → ink u.pr.col.red z + ink u.pr.col.blue z=1:=by
    intro z hz
    rcases (u.pr.col.part z).mp hz with l|l
    · have no:¬u.pr.col.blue z:=u.pr.col.apart z l
      simp [ink,l,no]
    · have no:¬u.pr.col.red z:=fun t=>u.pr.col.apart z t l
      simp [ink,l,no]
  have all:∀L:Mat n, (∀i∈L, i∈M) → 
      2*(L.map (mass u)).sum + (L.map (endpointCount u u.pr.col.blue)).sum=
      2*L.length + (L.map (endpointCount u u.pr.col.red)).sum:=by
    intro L
    induction L with
    | nil=>simp
    | cons e L ih=>
      intro sub
      have t:=ih (fun z hz=>sub _ (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      by_cases m:e=u.edge
      · simp only [mass,endpointCount,m,if_true];omega
      have v:=u.best.1.inc (u.rest _ (sub e (by simp)) m)
      have:=col _ v.1
      have:=col _ v.2
      simp only [mass,endpointCount,if_neg m];omega
  have:=all M (fun _ h=>h)
  unfold EqualEnds at eq
  unfold BalancedEnds
  omega
def EndpointBalance:Prop:=
  ∀{n} {G:Graph n} {M:Mat n}, Hyp G M → 3 ≤ M.length → 
    Maximal G M → ∀u:Choice G M, Shortest u → EqualEnds u
lemma arrange_selected (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (count:EndpointBalance) (opt:Optimal u)
    (mf:MixedAt u f) (mg:MixedAt u g) (ne:g≠f)
    (choice:u.mixed=2∨Across u.cyc f g f.2 g.1)
    (r:Cut u f) (hr:ExactCut r):Arrangement r g:=by
  by_cases p:Parallel r g
  · exact Or.inl p
  have d:=choice.resolve_right (fun c=>p (connected_parallel h opt.1 hr mg ne c))
  right
  refine ⟨d,?_⟩
  intro v eq ve sv
  exact two_preserve h opt (mass_balanced (count h k mx u opt.1))
    (mass_balanced (count h k mx v sv)) d mf mg ne hr eq ve sv p

-- 交换匹配边并拼接路径，得到覆盖整个匹配的圈。
lemma finish_normal (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (bp:BridgeProfile) (count:EndpointBalance) (opt:Optimal u) (norm:Normal u)
    (link:MarkedLink G M u):Goal G M:=by
  obtain ⟨a,x,P,b,y,p,ra,bx,inter,nb,ab,l,ny,xy,r⟩:=link
  have rb:=u.pr.redNeighbors b ab.2.1 l
  have by':=u.pr.blueNeighbors y xy.2.1 r
  obtain ⟨off,nx⟩:=clean_link h k mx bp opt.1 p ra bx inter
  have ne:x≠a:=fun e=>u.pr.col.apart _ ra (e ▸ bx)
  have clean:Clean u a x P:=⟨revP (p.mono (S:=G.adj) (fun _ _ e=>e.1)),ne,
    off.1,off.2,nx,fun _ l c=>(inter _ l c).symm⟩
  rcases cut_twice k ra rb bx ab nb xy ny with aa|aa
  · obtain ⟨A⟩:=aa
    obtain ⟨S⟩:=split_close h clean A l r
    obtain ⟨f,g,mf,mg,lf,rg,dir⟩:=choose_pair h norm S.arcs ra rb bx by' ab xy
    have ng:g≠f:=by
      intro eq;subst g
      exact S.arcs.dis _ (S.arcs.l.inc lf).1 (S.arcs.r.inc rg).1
    exact splice_selected h k mx bp opt S ra rb bx by' nx mf mg lf rg
      (arrange_selected h k mx count opt mf mg ng (dir.imp_right And.left))
      (arrange_selected h k mx count opt mg mf ng.symm (dir.imp_right And.right))
  obtain ⟨A⟩:=aa
  exact direct_close h clean A l r
lemma exchange_from_balance (bp:BridgeProfile) (count:EndpointBalance):Exchange:=by
  intro n G M h k mx u opt _ _
  obtain ⟨N,rep,hN,mN,l,v,best,norm⟩:=normalized h mx opt.1
  have kn:3 ≤ N.length:=by omega
  obtain ⟨j,_,eq⟩:=v.pr.balance
  have one:=v.single
  have conn:=hN.parity.resolve_left (by omega)
  exact Or.inl (transfer rep (finish_normal hN kn mN bp count best norm
    (mark_link v (link_exists v.pr.col conn))))
lemma main_partial (red:RemainingReduction) (s:Structure45)
    (comp:ShortComparison46) (ends:EndpointBalance):Thm13:=by
  have bp:BridgeProfile:=bridge_v4 s comp
  intro n₀ G₀ M₀ h₀
  refine half_to_cycle ?_ bp (exchange_from_balance bp ends) h₀
  intro n G M C h k mx b
  exact red h k mx b (ready b)
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {u:Choice G M}
  {C:Trc n} {e:Edge n} {H:Hop.System n} {I:Hop.Inv n}
  {W:Reg n} {x y:V n}
def usedEnds (e:Edge n) (L:Mat n):List (V n):=
  L.flatMap (fun f=>if f=e then [] else [f.1,f.2])
def pairsEnds (L:List (Edge n)):List (V n):=L.flatMap (fun f=>[f.1,f.2])
lemma sum_perm {l r:List Nat} (p:l.Perm r):l.sum=r.sum:=by
  induction p with
  | nil=>rfl
  | cons _ _ ih=>simp only [List.sum_cons,ih]
  | swap=>simp only [List.sum_cons];omega
  | trans _ _ i j=>exact i.trans j
lemma sum_cat (l r:List Nat):(l++r).sum=l.sum+r.sum:=by
  induction l with
  | nil=>simp
  | cons _ _ ih=>simp only [List.cons_append,List.sum_cons,ih];omega
lemma sum_used (u:Choice G M) (R:Reg n) (L:Mat n):
    (L.map (endpointCount u R)).sum=((usedEnds u.edge L).map (ink R)).sum:=by
  induction L with
  | nil=>rfl
  | cons i L ih=>
    simp only [usedEnds,List.flatMap_cons,List.map_cons,List.sum_cons,List.map_append,
      sum_cat] at *
    by_cases eq:i=u.edge
    · simp [endpointCount,eq,ih]
    simp [endpointCount,eq,ih]
lemma sum_pair (R:Reg n) (L:Mat n)
    (all:∀e∈L, R e.1∧R e.2):
    ((pairsEnds L).map (ink R)).sum=2*L.length:=by
  induction L with
  | nil=>rfl
  | cons i L ih=>
    have t:=ih (fun e m=>all _ (List.mem_cons_of_mem _ m))
    have hi:=all i (by simp)
    simp only [pairsEnds,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,List.length_cons] at *
    have a:ink R i.1=1:=by simp [ink,hi.1]
    have b:ink R i.2=1:=by simp [ink,hi.2]
    omega
lemma sum_other (R:Reg n) (L:Mat n)
    (all:∀e∈L, ¬R e.1∧¬R e.2):
    ((pairsEnds L).map (ink R)).sum=0:=by
  induction L with
  | nil=>rfl
  | cons i L ih=>
    have t:=ih (fun e m=>all _ (List.mem_cons_of_mem _ m))
    have hi:=all i (by simp)
    simp only [pairsEnds,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons] at *
    have a:ink R i.1=0:=by simp [ink,hi.1]
    have b:ink R i.2=0:=by simp [ink,hi.2]
    omega
structure Inventory (u:Choice G M) where
  R:Mat n
  B:Mat n
  partition:(usedEnds u.edge M).Perm (pairsEnds R ++ pairsEnds B)
  red:∀i∈R, u.pr.col.red i.1∧u.pr.col.red i.2
  blue:∀i∈B, u.pr.col.blue i.1∧u.pr.col.blue i.2
  total:R.length + B.length=score u.cyc M
structure Frontier (G:Graph n) (budget:Nat) where
  side:Reg n
  source:V n
  target:V n
  border:List (V n)
  small:border.length ≤ budget
  src:side source
  dst:¬side target
  freeS:source∉border
  freeT:target∉border
  closed:∀i j, side i → G.adj i j → j∉border → side j
lemma frontier_bound {k b:Nat} (conn:KConnected G k) (t:Frontier G b):
    k ≤ b:=by
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨T,p,avoid⟩:=conn.2 t.border (Nat.lt_of_le_of_lt t.small gt)
    t.source t.target t.freeS t.freeT
  have aux:∀{i j U}, Path G.adj i j U → (∀z, U.v z → z∉t.border) → 
      t.side i → t.side j:=by
    intro i j U r
    induction r with
    | one=>exact fun _ s=>s
    | join _ q e _ l r=>
      intro h s
      exact r (fun _ hv=>h _ (Or.inr hv))
        (t.closed _ _ (l (fun _ hv=>h _ (Or.inl hv)) s) e (h _ (Or.inr q.ends.1)))
  exact t.dst (aux p avoid t.src)
lemma ends_of_frontiers (h:Hyp G M) (t:Inventory u)
    (l:Frontier G (2*t.R.length+1)) (r:Frontier G (2*t.B.length+1)):EqualEnds u:=by
  have bl:=frontier_bound h.conn l
  have br:=frontier_bound h.conn r
  have tot:=t.total
  have one:=u.single
  have same:t.R.length=t.B.length:=by omega
  unfold EqualEnds
  rw [sum_used,sum_used,sum_perm (t.partition.map (ink u.pr.col.red)),
    sum_perm (t.partition.map (ink u.pr.col.blue)),List.map_append,List.map_append,
    sum_cat,sum_cat,sum_pair _ _ t.red,sum_pair _ _ t.blue]
  have left:∀i∈t.B, ¬u.pr.col.red i.1∧¬u.pr.col.red i.2:=
    fun i m=>⟨fun z=>u.pr.col.apart _ z (t.blue i m).1,
      fun z=>u.pr.col.apart _ z (t.blue i m).2⟩
  have right:∀i∈t.R, ¬u.pr.col.blue i.1∧¬u.pr.col.blue i.2:=
    fun i m=>⟨u.pr.col.apart _ (t.red i m).1,u.pr.col.apart _ (t.red i m).2⟩
  rw [sum_other _ _ left,sum_other _ _ right,same,Nat.zero_add,Nat.add_zero]
def GeometricCuts:Prop:=
  ∀{n} {G:Graph n} {M:Mat n}, Hyp G M → 3 ≤ M.length → 
    Maximal G M → ∀u:Choice G M, Shortest u → 
    ∃t:Inventory u, Nonempty (Frontier G (2*t.R.length+1))∧
      Nonempty (Frontier G (2*t.B.length+1))
end LW

namespace LW
variable {n:Nat} {G:Graph n} {P Q:Trc n} {x y s:V n}
  {X B F:List (V n)} {M:Mat n}
lemma successor_bound (p:Path G.adj y x P) (nd:X.Nodup) (last:x∉X)
    (sub:∀w∈X, P.v w)
    (step:∀w∈X, ∀v U W, Path G.adj y w U → Path G.adj v x W → 
      G.adj w v → Apart U.v W.v → P=glue U W w v → v∈B):
    X.length ≤ B.length:=by
  induction fuel:P.size using Nat.strongRecOn generalizing P X B y with
  | ind m ih=>
  rcases peel p with ⟨rfl,rfl⟩|⟨z,T,t,e,off,rfl⟩
  · cases X with
    | nil=>simp
    | cons w L=>
      have h:w=y:=sub w (by simp)
      exact (last (by simp [h])).elim
  have sub':∀w∈X.erase y, T.v w:=by
    intro w hw
    exact Or.resolve_left (sub w (List.mem_of_mem_erase hw))
      (fun eq=>(nd.not_mem_erase (a:=y)) ((show w=y from eq) ▸ hw))
  let D:=if y∈X then B.erase z else B
  have recB:(X.erase y).length ≤ D.length:=by
    apply ih T.size (by simp [glue,point] at fuel;omega) (B:=D) t (nd.erase y)
      (fun h=>last (List.mem_of_mem_erase h)) sub' _ rfl
    ·
      intro w hw v U W u r a dis eq
      subst T
      have sep:Apart (point y).v U.v:=by
        intro i hi h
        exact off (Or.inl ((show i=y from hi) ▸ h))
      have sep':Apart (glue (point y) U y z).v W.v:=by
        intro i hi h
        rcases (show i=y∨U.v i from hi) with rfl|l
        · exact off (Or.inr h)
        exact dis _ l h
      have hb:=step w (List.mem_of_mem_erase hw) v _ W
        ((Path.one _).join u e sep) r a sep' (glue_assoc _ _ _ _ _ _ _).symm
      have ne:v≠z:=fun eq=>dis _ (eq.symm ▸ u.ends.1) r.ends.1
      simp only [D];split
      · exact (List.mem_erase_of_ne ne).mpr hb
      exact hb
  by_cases h:y∈X
  · have hz:=step y h z _ _ (.one y) t e (by
      intro i hi;exact (show i=y from hi).symm ▸ off) rfl
    have pos:=List.length_pos_of_mem hz
    simp only [D,if_pos h,List.length_erase_of_mem h,List.length_erase_of_mem hz] at recB
    omega
  simpa only [D,if_neg h,List.erase_of_not_mem h] using recB
def Adjusted (G:Graph n) (P:Trc n) (X F:List (V n)) (s y:V n):=
  ∃v Q, Path G.adj y v Q∧v≠y∧G.adj s v∧(v∈F∨v∈X)∧
    (∀i, Q.v i → P.v i∨i∈X)∧
    ∀f, P.e f → f.1∉X → f.2∉X → Q.e f
lemma adjust36 (p:Path G.adj y x P) (ne:x≠y) (fx:x∈F)
    (nx:x∉X) (ny:y∉X) (nd:X.Nodup)
    (complete:∀w∈X, ∀v∈F, G.adj w v) (sx:∀w∈X, G.adj s w)
    (locality:∀w∈X, ∀v, P.v v → G.adj w v → v∈F∨v∈X)
    (cover:∀v∈F, ¬G.adj s v → v∈B) (small:B.length ≤ X.length):
    Adjusted G P X F s y:=by
  apply Classical.byContradiction
  intro no
  have bx:x∈B:=cover x fx (fun a=>no
    ⟨_,_,p,ne,a,.inl fx,fun _ h=>.inl h,fun _ h _ _=>h⟩)
  have sub:∀w∈X, P.v w:=by
    intro w hw
    apply Classical.byContradiction
    intro off
    have sep:Apart P.v (point w).v:=by
      intro i hi eq;exact off ((show i=w from eq) ▸ hi)
    apply no
    refine ⟨w,_,p.join (.one w) (G.sym (complete w hw x fx)) sep,
      fun eq=>ny (eq ▸ hw),sx _ hw,.inr hw,?_,fun _ h _ _=>.inl h⟩
    intro i hi
    exact Or.imp_right (fun eq=>(show i=w from eq).symm ▸ hw) hi
  have l:=successor_bound (B:=B.erase x) p nd nx sub (by
    intro w hw v U W u r e dis eq
    subst P
    have keep:∀f, (glue U W w v).e f → f.1∉X → f.2∉X → U.e f∨W.e f:=by
      intro f h h₁ h₂
      rcases (show U.e f∨W.e f∨Same f w v from h) with a|a|⟨a,_⟩|⟨_,a⟩
      · exact .inl a
      · exact .inr a
      · exact (h₁ (a.symm ▸ hw)).elim
      · exact (h₂ (a.symm ▸ hw)).elim
    have vx:v≠x:=by
      intro eq
      subst v
      rcases peel r with ⟨_,rfl⟩|⟨_,_,t,_,off,_⟩
      · apply no
        refine ⟨w,U,u,fun eq=>ny (eq ▸ hw),sx _ hw,.inr hw,
          fun _ h=>.inl (.inl h),?_⟩
        intro f hf a b
        exact (keep f hf a b).resolve_right (fun h=>h)
      exact off t.ends.2
    have m:=locality w hw v (.inr r.ends.1) e
    have ns:¬G.adj s v:=by
      intro a
      apply no
      refine ⟨v,_,u.join (revP r) (complete _ hw _ fx) dis,
        fun eq=>dis _ (eq.symm ▸ u.ends.1) r.ends.1,a,m,fun _ h=>.inl h,?_⟩
      intro f hf b c
      exact (keep f hf b c).imp_right Or.inl
    exact (List.mem_erase_of_ne vx).mpr (cover _ (m.resolve_right (fun h=>ns (sx _ h))) ns))
  rw [List.length_erase_of_mem bx] at l
  have:=List.length_pos_of_mem bx
  omega
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {s y z:V n}
  {X F:List (V n)} {f:Edge n}
lemma deficit_set {Y:List (V n)} (h:KConnected G M.length) (size:F.length+Y.length ≤ M.length)
    (sz:s≠z) (miss:¬G.adj s z) (outside:z∉X) (zy:z∉Y)
    (ns:s∉X) (sy:s∉Y)
    (near:∀v, G.adj s v → v∈X∨v∈F∨v∈Y):
    ∃B:List (V n), (∀v∈F, ¬G.adj s v → v∈B)∧B.length ≤ X.length:=by
  classical
  let N:=F.filter (fun v=>decide (G.adj s v))
  let B:=F.filter (fun v=>!decide (G.adj s v))
  refine ⟨B,fun v hv no=>by simp [B,hv,no],?_⟩
  have eq:N.length+B.length=F.length:=by
    unfold N B
    clear size near
    induction F with
    | nil=>simp
    | cons w L ih=>
      by_cases a:G.adj s w <;> simp [List.filter_cons,a] <;> omega
  apply Nat.le_of_not_gt
  intro lt
  let D:=Y ++ (X ++ N)
  have small:D.length < M.length:=by simp only [D,List.length_cons,List.length_append];omega
  obtain ⟨P,p,avoid⟩:=h.2 D small s z (by simp [D,N,sy,ns,G.ir])
    (by simp [D,N,zy,outside,miss])
  rcases peel p with ⟨a,_⟩|⟨v,T,t,e,_,rfl⟩
  · exact sz a
  apply avoid v (Or.inr t.ends.1)
  simp only [D,List.mem_append,N,List.mem_filter,decide_eq_true_eq]
  rcases near v e with a|a|a
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨a,e⟩)
  exact .inl a
lemma cut_deficit (h:KConnected G M.length) (size:F.length+1 ≤ M.length)
    (sz:s≠z) (miss:¬G.adj s z) (outside:z∉X) (zy:z≠y)
    (ns:s∉X) (sy:s≠y)
    (near:∀v, G.adj s v → v∈X∨v∈F∨v=y):
    ∃B:List (V n), (∀v∈F, ¬G.adj s v → v∈B)∧B.length ≤ X.length:=by
  exact deficit_set (Y:=[y]) h size sz miss outside (by simp [zy]) ns (by simp [sy])
    (fun v a=>(near v a).imp_right (Or.imp_right (by simp)))
lemma forced_tail (mx:Maximal G M) (mat:IsMatching G M)
    (mf:f∈M) (orient:Same f s y) (sz:s≠z) (miss:¬G.adj s z):
    ∃T, Path G.adj y z T∧¬T.v s∧∀g∈M, g≠f → T.e g:=by
  obtain ⟨C,cy,cov,hit⟩:=forced mx sz miss
  obtain ⟨P,p,rfl⟩:=openEdge cy hit
  change Path _ s z P at p
  rcases peel p with ⟨eq,_⟩|⟨w,T,t,sw,off,rfl⟩
  · exact (sz eq).elim
  have free:∀g∈M, ¬Same g s z:=by
    intro g m a
    have adj:=mat.1 g m
    rcases a with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at adj;exact miss adj
    rw [l,r] at adj;exact miss (G.sym adj)
  have edge:∀g∈M, T.e g∨Same g s w:=by
    intro g mg
    have a:(glue (point s) T s w).e g∨Same g s z:=cov g mg
    exact Or.resolve_left (a.resolve_right (free _ mg)) (fun h=>h)
  have sy:G.adj s y:=by
    have adj:=mat.1 f mf
    rcases orient with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at adj;exact adj
    rw [l,r] at adj;exact G.sym adj
  have wy:w=y:=by
    rcases edge f mf with a|a
    · have b:=t.inc a
      rcases orient with ⟨l,_⟩|⟨_,l⟩
      · exact (off (l ▸ b.1)).elim
      exact (off (l ▸ b.2)).elim
    rcases a with ⟨l,r⟩|⟨l,r⟩ <;> rcases orient with ⟨i,j⟩|⟨i,j⟩
    · exact r.symm.trans j
    · exact (G.ir s ((i.symm.trans l) ▸ sy)).elim
    · exact (G.ir s ((j.symm.trans r) ▸ sy)).elim
    · exact l.symm.trans i
  subst w
  refine ⟨T,t.remove_new sz (fun a=>off (t.inc a).1),off,?_⟩
  intro g mg ne
  apply (edge g mg).resolve_right
  intro o
  apply ne
  apply same_mat mat mf mg
  rcases orient with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r];exact o
  rw [l,r];exact flip.mp o
lemma frontier_complete (h:Hyp G M) (mx:Maximal G M)
    (mf:f∈M) (orient:Same f s y) (size:F.length+1 ≤ M.length)
    (nd:X.Nodup) (away:∀g∈M, g.1∉X∧g.2∉X)
    (dis:∀z∈F, z∉X) (sf:s∉F)
    (complete:∀w∈X, ∀v∈F, G.adj w v) (sx:∀w∈X, G.adj s w)
    (locality:∀w∈X, ∀v, G.adj w v → v=s∨v∈F∨v∈X)
    (near:∀v, G.adj s v → v∈X∨v∈F∨v=y):
    ∀z∈F, G.adj s z:=by
  intro z hz
  apply Classical.byContradiction
  intro miss
  have sz:s≠z:=fun eq=>sf (eq.symm ▸ hz)
  have sy:G.adj s y:=by
    have a:=h.mat.1 f mf
    rcases orient with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at a;exact a
    rw [l,r] at a;exact G.sym a
  have zy:z≠y:=fun eq=>miss (eq.symm ▸ sy)
  have ns:s∉X:=fun hs=>G.ir s (sx _ hs)
  have ny:y∉X:=by
    have d:=away f mf
    rcases orient with ⟨_,l⟩|⟨l,_⟩
    · exact l ▸ d.2
    exact l ▸ d.1
  obtain ⟨B,cover,small⟩:=cut_deficit h.conn size sz miss (dis _ hz) zy ns
    (fun eq=>G.ir s (eq.symm ▸ sy)) near
  obtain ⟨T,t,off,rest⟩:=forced_tail mx h.mat mf orient sz miss
  obtain ⟨v,Q,q,ne,a,_,sub,keep⟩:=adjust36 t zy hz (dis _ hz) ny nd complete sx
    (fun w hw i hi e=>(locality w hw i e).resolve_left (fun eq=>off (eq ▸ hi))) cover small
  have sep:Apart (point s).v Q.v:=by
    intro i eq hi
    exact (sub s ((show i=s from eq) ▸ hi)).elim off ns
  apply mx.1
  refine ⟨_,⟨_,_,_,(Path.one s).join q sy sep,G.sym a,?_,rfl⟩,?_⟩
  · have:=q.size_two ne.symm
    simp only [point,glue];omega
  intro g mg
  by_cases eq:g=f
  · subst g;exact Or.inl (Or.inr (Or.inr orient))
  exact Or.inl (Or.inr (Or.inl (keep g (rest _ mg eq) (away _ mg).1 (away _ mg).2)))
end LW
namespace LW.Fan
variable {n:Nat} {G:Graph n} {R L:List (V n)} {x a b:V n}
  {T:V n → V n} {D:Reg n} {E:Rel n}
lemma fin_nd (n:Nat):(List.finRange n).Nodup:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · simp
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun h e=>h (Fin.succ_inj.mp e)) ih
lemma remove_all (A B:List (V n)) (nd:A.Nodup) (sub:∀i∈A, i∈B):
    ∃C:List (V n), C.length + A.length ≤ B.length∧
      (∀i∈C, i∉A)∧(∀i∈B, i∉A → i∈C):=by
  induction A generalizing B with
  | nil=>exact ⟨B,by simp,by simp,by simp⟩
  | cons i A ih=>
    obtain ⟨ni,nd'⟩:=List.nodup_cons.mp nd
    have m:=sub i (by simp)
    obtain ⟨C,l,d,c⟩:=ih (B.erase i) nd' (by
      intro j mj
      exact (List.mem_erase_of_ne (show j≠i from fun e=>ni (e ▸ mj))).mpr
        (sub _ (List.mem_cons_of_mem _ mj)))
    refine ⟨C.filter (· !=i),?_,?_,?_⟩
    · have:=List.length_pos_of_mem m
      rw [List.length_erase_of_mem m] at l
      have:=List.length_filter_le (· !=i) C
      simp only [List.length_cons];omega
    · intro j mj t
      simp at mj
      rcases List.mem_cons.mp t with eq|u
      · exact mj.2 eq
      exact d _ mj.1 u
    intro j mj t
    simp only [List.mem_cons,not_or] at t
    simp only [List.mem_filter,bne_iff_ne]
    exact And.intro (c _ ((List.mem_erase_of_ne t.1).mpr mj) t.2) t.1
def Valid (E:Rel n) (x:V n) (D:Reg n) (T:V n → V n):=
  (∀i, D i → E i (T i))∧
  ∀i j, D i → D j → T i=T j → T i≠x → i=j
def change (T:V n → V n) (a b:V n):V n → V n:=fun i=>if i=a then b else T i
lemma extend (v:Valid E x D T) (e:E a b) (fresh:∀i, D i → T i=b → b=x):
    Valid E x (fun i=>i=a∨D i) (change T a b):=by
  constructor
  · intro i m
    unfold change;split
    · rename_i eq;exact eq.symm ▸ e
    exact v.1 _ (m.resolve_left (by assumption))
  intro i j mi mj eq ne
  unfold change at eq ne
  by_cases u:i=a <;> by_cases w:j=a
  · exact u.trans w.symm
  · simp only [if_pos u,if_neg w] at eq ne
    exact (ne (fresh _ (mj.resolve_left w) eq.symm)).elim
  · simp only [if_neg u,if_pos w] at eq ne
    exact (ne (eq.trans (fresh _ (mi.resolve_left u) eq))).elim
  simp only [if_neg u,if_neg w] at eq ne
  exact v.2 i j (mi.resolve_left u) (mj.resolve_left w) eq ne
inductive Moves (E:Rel n) (D:Reg n) (a:V n) (T:V n → V n):
    V n → (V n → V n) → Prop
  | init:Moves E D a T a T
  | shift {i j U}:Moves E D a T i U → D j → i≠j → E i (U j) → 
      Moves E D a T j (change U i (U j))
def vacancy (E:Rel n) (D:Reg n) (a:V n) (T:V n → V n) (i:V n):=
  ∃U, Moves E D a T i U
lemma moved {i:V n} {U:V n → V n} (p:Moves E D a T i U)
    (init:D a) (v:Valid E x (fun j=>D j∧j≠a) T):
    D i∧Valid E x (fun j=>D j∧j≠i) U∧
    (∀j, U j≠T j → vacancy E D a T j)∧
    (∀j, D j → j≠i → ∃k, D k∧k≠a∧U j=T k):=by
  induction p with
  | init=>exact ⟨init,v,fun _ e=>(e rfl).elim,fun j m n=>⟨j,m,n,rfl⟩⟩
  | @shift i j U p dj ne e ih=>
    obtain ⟨di,w,prev,im⟩:=ih
    have sub:Valid E x (fun k=>(D k∧k≠i)∧k≠j) U:=
      ⟨fun _ m=>w.1 _ m.1,fun _ _ m l=>w.2 _ _ m.1 l.1⟩
    have t:=extend sub e (by
      intro k m eq
      exact Classical.byContradiction (fun nx=>
        m.2 (w.2 k j m.1 ⟨dj,ne.symm⟩ eq (fun h=>nx (eq.symm.trans h)))))
    have incl:∀k, D k∧k≠j → k=i∨(D k∧k≠i)∧k≠j:=by
      intro k h;by_cases u:k=i
      · exact .inl u
      exact .inr ⟨⟨h.1,u⟩,h.2⟩
    refine ⟨dj,⟨fun k h=>t.1 k (incl _ h),fun k l h m=>t.2 k l (incl _ h) (incl _ m)⟩,?_,?_⟩
    · intro k h
      by_cases eq:k=i
      · subst k;exact ⟨_,p⟩
      exact prev k (by simpa [change,eq] using h)
    intro k dk _
    unfold change;split
    · exact im _ dj ne.symm
    exact im _ dk (by assumption)
lemma deficient (da:D a) (v:Valid E x (fun j=>D j∧j≠a) T)
    (no:¬∃U, Valid E x D U):
    ∃A B:List (V n), A.Nodup∧a∈A∧(∀i∈A, D i)∧B.length < A.length∧
      (∀i∈A, ∀j, E i j → j≠x∧j∈B):=by
  classical
  let A:=(List.finRange n).filter (fun i=>decide (vacancy E D a T i))
  have iffA:∀i, i∈A↔vacancy E D a T i:=by
    intro i;simp [A,inRange i]
  have ma:=(iffA a).mpr ⟨_,.init⟩
  refine ⟨A,(A.erase a).map T,List.Pairwise.filter _ (fin_nd n),ma,?_,?_,?_⟩
  · intro i m
    obtain ⟨U,p⟩:=(iffA i).mp m
    exact (moved p da v).1
  · have:=List.length_pos_of_mem ma
    rw [List.length_map,List.length_erase_of_mem ma];omega
  intro i m j e
  obtain ⟨U,p⟩:=(iffA i).mp m
  obtain ⟨di,w,prev,im⟩:=moved p da v
  have blocked:¬(∀k, D k∧k≠i → U k=j → j=x):=by
    intro fresh
    have u:=extend w e fresh
    have incl:∀k, D k → k=i∨D k∧k≠i:=
      fun k dk=>(Classical.em (k=i)).imp_right (fun z=>⟨dk,z⟩)
    exact no ⟨_,fun k h=>u.1 k (incl _ h),fun k l h t=>u.2 k l (incl _ h) (incl _ t)⟩
  refine ⟨fun eq=>blocked (fun _ _ _=>eq),?_⟩
  apply Classical.byContradiction
  intro miss
  apply blocked
  rintro k ⟨dk,ne⟩ rfl
  obtain ⟨r,dr,ra,h⟩:=im k dk ne
  have vr:vacancy E D a T r:=by
    by_cases eq:U r=T r
    · by_cases ri:r=i
      · subst r;exact ⟨_,p⟩
      exact ⟨_,.shift p dr (Ne.symm ri) (by rw [eq,← h];exact e)⟩
    exact prev _ eq
  exact (miss (List.mem_map.mpr ⟨r,(List.mem_erase_of_ne ra).mpr ((iffA _).mpr vr),h.symm⟩)).elim
def Next (G:Graph n) (R:List (V n)):Rel n:=
  fun i j=>j∉R∧(i=j∨G.adj i j)
lemma route (h:KConnected G R.length) (out:x∉R)
    (l:List (V n)) (nd:l.Nodup) (nx:x∉l):
    ∃T, Valid (Next G R) x (fun i=>i∈l) T:=by
  induction l with
  | nil=>exact ⟨id,fun _ m=>(List.not_mem_nil m).elim,fun _ _ m=>(List.not_mem_nil m).elim⟩
  | cons a l ih=>
    obtain ⟨na,d⟩:=List.nodup_cons.mp nd
    obtain ⟨T,v⟩:=ih d (fun m=>nx (List.mem_cons_of_mem _ m))
    apply Classical.byContradiction
    intro no
    have inc:∀i, i∈a::l∧i≠a → i∈l:=
      fun _ t=>(List.mem_cons.mp t.1).resolve_left t.2
    obtain ⟨A,B,dA,ma,sub,lt,closed⟩:=deficient (T:=T) (a:=a) (by simp)
      ⟨fun _ m=>v.1 _ (inc _ m),fun _ _ m j=>v.2 _ _ (inc _ m) (inc _ j)⟩ no
    obtain ⟨C,len,dis,keep⟩:=remove_all A (B++R) dA (by
      intro i mi
      apply List.mem_append.mpr
      by_cases r:i∈R
      · exact .inr r
      exact .inl (closed i mi i ⟨r,.inl rfl⟩).2)
    have small:C.length < R.length:=by rw [List.length_append] at len;omega
    have ax:x∉A:=fun m=>nx (sub x m)
    let S:=C.filter (· !=x)
    have sm:=Nat.lt_of_le_of_lt (List.length_filter_le (· !=x) C) small
    obtain ⟨P,p,off⟩:=h.2 S sm a x (by
      intro m;exact dis _ (List.mem_filter.mp m).1 ma) (by simp [S])
    have stay:∀{i j Q}, Path G.adj i j Q → (∀z, Q.v z → z∉S) → i∈A → j∈A:=by
      intro i j Q t
      induction t with
      | one=>exact fun _ u=>u
      | @join i b c j U W p q e _ left right=>
        intro avoid m
        have u:=left (fun _ k=>avoid _ (.inl k)) m
        apply right (fun _ k=>avoid _ (.inr k))
        by_cases r:c∈R
        · apply Classical.byContradiction
          intro t
          exact avoid c (.inr q.ends.1) (List.mem_filter.mpr
            ⟨keep c (List.mem_append.mpr (.inr r)) t,by simp;intro eq;exact out (eq ▸ r)⟩)
        obtain ⟨cx,w⟩:=closed b u c ⟨r,.inr e⟩
        apply Classical.byContradiction
        intro t
        exact avoid c (.inr q.ends.1) (List.mem_filter.mpr
          ⟨keep c (List.mem_append.mpr (.inl w)) t,by simp [cx]⟩)
    exact ax (stay p off ma)
lemma fan_map (h:KConnected G R.length) (out:x∉R):
    ∃T, Valid (Next G R) x (fun i=>i≠x) T:=by
  obtain ⟨T,v⟩:=route h out ((List.finRange n).erase x) ((fin_nd n).erase _)
    (fin_nd n).not_mem_erase
  have sub:∀i:V n, i≠x → i∈(List.finRange n).erase x:=
    fun i d=>(List.mem_erase_of_ne d).mpr (inRange _)
  exact ⟨T,fun i d=>v.1 i (sub _ d),fun i j u w=>v.2 i j (sub _ u) (sub _ w)⟩
end LW.Fan
namespace LW.Fan
variable {n:Nat} {G:Graph n} {R:List (V n)} {x r s v:V n}
  {T:V n → V n} {X:Reg n}
inductive Line (T:V n → V n) (x r:V n):V n → Prop
  | start:Line T x r r
  | step {v:V n}:Line T x r v → T v≠x → Line T x r (T v)
abbrev Routing (G:Graph n) (R:List (V n)) (x:V n) (T:V n → V n):=
  Valid (Next G R) x (fun i=>i≠x) T
lemma Line.off (l:Line T x r v) (mr:r∈R) (out:x∉R):v≠x:=by
  cases l with
  | start=>exact fun eq=>out (eq ▸ mr)
  | step _ h=>exact h
lemma Line.unique (t:Routing G R x T) (out:x∉R) (mr:r∈R) (ms:s∈R)
    (l:Line T x r v) (k:Line T x s v):r=s:=by
  induction l with
  | start=>
    cases k with
    | start=>rfl
    | step h _=>exact ((t.1 _ (h.off ms out)).1 mr).elim
  | @step i h ne ih=>
    generalize eq:T i=w at k
    cases k with
    | start=>exact ((t.1 _ (h.off mr out)).1 (eq.symm ▸ ms)).elim
    | step d _=>
      have a:=t.2 _ _ (h.off mr out) (d.off ms out) eq ne
      exact ih (a.symm ▸ d)
lemma Line.terminal (t:Routing G R x T) (out:x∉R) (mr:r∈R)
    (l:Line T x r v) (m:v∈R):v=r:=
  l.unique t out mr m .start |>.symm
lemma Line.reaches (t:Routing G R x T) (out:x∉R) (mr:r∈R):
    ∃v, Line T x r v∧T v=x:=by
  classical
  let A:=(List.finRange n).filter (fun i=>decide (Line T x r i))
  have mem:∀i, i∈A↔Line T x r i:=by intro i;simp [A,inRange i]
  have nd:A.Nodup:=List.Pairwise.filter _ (fin_nd n)
  have m:=(mem _).mpr .start
  apply Classical.byContradiction
  intro no
  have nt:(A.map T).Nodup:=by
    rw [List.Nodup,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ nd
    intro i j mi mj ne eq
    have h:=(mem _).mp mi
    exact ne (t.2 _ _ (h.off mr out) (((mem _).mp mj).off mr out) eq
      (fun z=>no ⟨i,h,z⟩))
  obtain ⟨B,b,_,_⟩:=remove_all (A.map T) (A.erase r) nt (by
    intro i mi
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp mi
    have l:=(mem _).mp hv
    have ne:T v≠r:=fun e=>(t.1 _ (l.off mr out)).1 (e.symm ▸ mr)
    exact (List.mem_erase_of_ne ne).mpr ((mem _).mpr (.step l (fun e=>no ⟨v,l,e⟩))))
  have:=List.length_pos_of_mem m
  rw [List.length_map,List.length_erase_of_mem m] at b
  omega
lemma Line.path (t:Routing G R x T) (out:x∉R) (mr:r∈R)
    (l:Line T x r v):
    ∃P, Path G.adj r v P∧∀i, P.v i → Line T x r i:=by
  induction l with
  | start=>exact ⟨_,.one _,fun i h=>(show i=r from h).symm ▸ Line.start⟩
  | @step i h ne ih=>
    obtain ⟨P,p,sub⟩:=ih
    by_cases m:P.v (T i)
    · obtain ⟨_,_,q,_,a,_⟩:=fork p m
      exact ⟨_,q,fun _ b=>sub _ (a _ b)⟩
    have e:=(t.1 _ (h.off mr out)).2.resolve_left (fun eq=>m (eq ▸ p.ends.2))
    refine ⟨_,p.join (.one _) e (fun v d eq=>m ((show v=T i from eq) ▸ d)),?_⟩
    intro v d
    exact Or.elim d (sub _) (fun eq=>(show v=T i from eq).symm ▸ Line.step h ne)
def Boundary (G:Graph n) (X:Reg n) (R:List (V n)):=
  (∀r∈R, ¬X r)∧∀i, X i → ∀j, G.adj i j → ¬X j → j∈R
structure System (G:Graph n) (x:V n) (R:List (V n)) (X:Reg n) where
  root:X x
  boundary:Boundary G X R
  color:V n → V n
  fix:∀r∈R, color r=r
  arm:∀r∈R, ∃v P, Path G.adj r v P∧G.adj v x∧
    (∀i, P.v i → i≠x∧color i=r∧(i=r∨X i))
lemma make (h:KConnected G R.length) (hx:X x) (bd:Boundary G X R):
    Nonempty (System G x R X):=by
  classical
  have out:x∉R:=fun m=>bd.1 _ m hx
  obtain ⟨T,t⟩:=fan_map h out
  let col:=fun v=>if m:∃r∈R, Line T x r v then Classical.choose m else v
  have eq:∀r∈R, ∀v, Line T x r v → col v=r:=by
    intro r mr v l
    have e:∃s∈R, Line T x s v:=⟨_,mr,l⟩
    simp only [col,dif_pos e]
    exact Line.unique t out (Classical.choose_spec e).1 mr (Classical.choose_spec e).2 l
  refine ⟨⟨hx,bd,col,fun r m=>eq _ m _ .start,?_⟩⟩
  intro r mr
  obtain ⟨v,l,e⟩:=Line.reaches t out mr
  obtain ⟨P,p,sub⟩:=l.path t out mr
  have vx:=l.off mr out
  have adj:G.adj v x:=by
    have a:=(t.1 v vx).2
    rw [e] at a;exact a.resolve_left vx
  have inside:∀i, P.v i → i=r∨X i:=by
    have aux:∀{a b Q}, Path G.adj a b Q → (∀j, Q.v j → Line T x r j) → 
        ¬Q.v r → X a → ∀j, Q.v j → X j:=by
      intro a b Q q
      induction q with
      | one=>intro _ _ m i h;exact (show i=_ from h).symm ▸ m
      | join u w uw _ left right=>
        intro sub' off ha i hi
        have s:=left (fun _ k=>sub' _ (.inl k)) (fun k=>off (.inl k)) ha
        have d:=s _ u.ends.2
        have j:=sub' _ (.inr w.ends.1)
        have k:=Classical.byContradiction (fun no=>
          off (.inr ((j.terminal t out mr (bd.2 _ d _ uw no)) ▸ w.ends.1)))
        exact Or.elim hi (s _) (right (fun _ m=>sub' _ (.inr m))
          (fun m=>off (.inr m)) k _)
    rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,_,off,rfl⟩
    · exact fun _ h=>.inl h
    have m:X v:=Classical.byContradiction (fun no=>
      off ((l.terminal t out mr (bd.2 _ hx _ (G.sym adj) no)) ▸ q.ends.2))
    exact fun i hi=>Or.imp_right (aux (revP q) (fun _ k=>sub _ (.inr k)) off m i) hi
  exact ⟨_,_,p,adj,fun i m=>⟨(sub _ m).off mr out,eq _ mr _ (sub _ m),inside _ m⟩⟩
end LW.Fan
namespace LW.Fan
variable {n:Nat} {G:Graph n} {R:List (V n)} {x r s v a b:V n}
  {P Q U W:Trc n} {X:Reg n} {M:Mat n}
def Outside (X:Reg n) (f:Edge n):=¬X f.1∧¬X f.2
def Anchored (X:Reg n) (P:Trc n) (a:V n):=
  ∃b, P.e (a,b)∧¬X b
lemma trim (F:System G x R X) (p:Path G.adj a b P)
    (st:a∈R∨X a) (ex:∃i, P.e i∧Outside X i):
    ∃s Q, Path G.adj s b Q∧s∈R∧Anchored X Q s∧
      (∀i, Q.v i → P.v i)∧(∀e, Q.e e → P.e e)∧
      (∀e, P.e e → Outside X e → Q.e e)∧
      ((∀i j, P.e (i,j) → F.color i≠F.color j → Q.e (i,j)) → F.color a=F.color s):=by
  induction fuel:P.size using Nat.strongRecOn generalizing P a with
  | ind m ih=>
  rcases peel p with ⟨_,rfl⟩|⟨c,T,t,e,na,rfl⟩
  · obtain ⟨_,h,_⟩:=ex;exact False.elim h
  by_cases good:¬X a∧¬X c
  · exact ⟨_,_,p,st.resolve_right good.1,⟨c,.inr (.inr (.inl ⟨rfl,rfl⟩)),good.2⟩,
      fun _ h=>h,fun _ h=>h,fun _ h _=>h,fun _=>rfl⟩
  have next:c∈R∨X c:=by
    by_cases d:X c
    · exact .inr d
    exact .inl (F.boundary.2 _ (Classical.byContradiction (fun h=>good ⟨h,d⟩)) _ e d)
  have carry:∀f, (glue (point a) T a c).e f → Outside X f → T.e f:=by
    intro f h o
    rcases (show False∨T.e f∨Same f a c from h) with h|h|⟨l,r⟩|⟨l,r⟩
    · contradiction
    · exact h
    · exact (good ⟨l ▸ o.1,r ▸ o.2⟩).elim
    exact (good ⟨r ▸ o.2,l ▸ o.1⟩).elim
  obtain ⟨f,h,o⟩:=ex
  obtain ⟨s,Q,q,ms,anchor,sub,k,l,d⟩:=ih T.size (by simp [glue,point] at fuel;omega)
    t next ⟨f,carry _ h o,o⟩ rfl
  refine ⟨_,_,q,ms,anchor,fun i m=>.inr (sub i m),fun i m=>.inr (.inl (k i m)),
    fun i m u=>l i (carry i m u) u,?_⟩
  intro keep
  have eq:F.color a=F.color c:=by
    apply Classical.byContradiction
    intro ne
    exact na (sub _ (q.inc (keep a c (.inr (.inr (.inl ⟨rfl,rfl⟩))) ne)).1)
  exact eq.trans (d (fun i j m=>keep i j (.inr (.inl m))))
lemma split_vertex (p:Path G.adj a b P) (m:P.v v) (ne:v≠b):
    ∃c U W, Path G.adj a v U∧Path G.adj c b W∧G.adj v c∧
      Apart U.v W.v∧P=glue U W v c:=by
  induction fuel:P.size using Nat.strongRecOn generalizing P a with
  | ind z ih=>
  rcases peel p with ⟨rfl,rfl⟩|⟨c,T,t,e,na,rfl⟩
  · exact (ne m).elim
  rcases (show v=a∨T.v v from m) with rfl|w
  · exact ⟨_,_,_,.one _,t,e,fun i j h=>na ((show i=v from j) ▸ h),rfl⟩
  obtain ⟨j,U,W,u,r,d,sep,rfl⟩:=ih T.size (by simp [glue,point] at fuel;omega) t w rfl
  have l:Apart (point a).v U.v:=by
    intro i k h;exact na (.inl ((show i=a from k) ▸ h))
  refine ⟨_,_,_,(Path.one a).join u e l,r,d,?_,(glue_assoc _ _ _ _ _ _ _).symm⟩
  intro i h k
  rcases (show i=a∨U.v i from h) with eq|m
  · exact na (.inr (eq ▸ k))
  exact sep i m k
inductive Link (G:Graph n) (P:Trc n) (c:V n → V n) (r b:V n):Prop
| direct:G.adj r b → Link G P c r b
| via {i j Q}:Path G.adj i j Q → G.adj r i → G.adj j b → 
    Apart Q.v P.v → (∀z, Q.v z → c z=r) → Link G P c r b
lemma contact (F:System G x R X) (mr:r∈R) (hx:P.v x):
    ∃v, P.v v∧(v=x∨(X v∧F.color v=r))∧Link G P F.color r v:=by
  obtain ⟨w,Q,q,e,sub⟩:=F.arm r mr
  rcases peel q with ⟨eq,_⟩|⟨i,T,t,ri,off,rfl⟩
  · subst w;exact ⟨_,hx,.inl rfl,.direct e⟩
  have aux:∀{i T}, Path G.adj i w T → G.adj r i → 
      (∀z, T.v z → X z∧F.color z=r) → 
      ∃v, P.v v∧(v=x∨(X v∧F.color v=r))∧Link G P F.color r v:=by
    intro a A u ra col
    by_cases pa:P.v a
    · exact ⟨_,pa,.inr (col _ u.ends.1),.direct ra⟩
    have first:∀{j k B}, Path G.adj j k B → ¬P.v j → ¬Apart B.v P.v → 
        ∃z v L, Path G.adj j z L∧G.adj z v∧P.v v∧B.v v∧
          (∀i, L.v i → B.v i)∧Apart L.v P.v:=by
      intro j k B l
      induction l with
      | one=>exact fun n h=>(h (fun z e m=>n ((show z=_ from e) ▸ m))).elim
      | @join d f g h U W s w fg sep left right=>
        intro nd m
        by_cases dis:Apart U.v P.v
        · by_cases pg:P.v g
          · exact ⟨_,_,_,s,fg,pg,.inr w.ends.1,fun _ t=>.inl t,dis⟩
          obtain ⟨z,v,L,p,e,pv,wv,k,b⟩:=right pg
            (fun t=>m (fun i l=>Or.elim l (dis _) (t _)))
          exact ⟨_,_,_,s.join p fg (fun i l a=>sep i l (k i a)),e,pv,.inr wv,
            fun i l=>Or.imp_right (k i) l,fun i l=>Or.elim l (dis _) (b _)⟩
        obtain ⟨z,v,L,p,e,pv,wv,k,b⟩:=left nd dis
        exact ⟨_,_,_,p,e,pv,.inl wv,fun i l=>.inl (k i l),b⟩
    by_cases dis:Apart A.v P.v
    · exact ⟨_,hx,.inl rfl,.via u ra e dis (fun z h=>(col z h).2)⟩
    obtain ⟨z,v,L,l,d,pv,av,k,b⟩:=first u pa dis
    exact ⟨_,pv,.inr (col _ av),.via l ra d b (fun i m=>(col i (k i m)).2)⟩
  exact aux t ri (fun z hz=>⟨(sub z (.inr hz)).2.2.resolve_left (fun eq=>off (eq ▸ hz)),
    (sub z (.inr hz)).2.1⟩)
end LW.Fan
namespace LW.Fan
variable {n:Nat} {G:Graph n} {R:List (V n)} {x r s v a b:V n}
  {P Q U W:Trc n} {X:Reg n} {M:Mat n}
def Candidate (G:Graph n) (X:Reg n) (M:Mat n)
    (R:List (V n)) (x:V n) (P:Trc n):=
  ∃r∈R, Path G.adj x r P∧Anchored X P r∧Through M P
def gone (c:V n → V n) (P:Trc n):Trc n:=
  {P with e:=fun i=>c i.1≠c i.2∧¬P.e i}
lemma optimal (F:System G x R X) (ex:∃P, Candidate G X M R x P):
    ∃P, Candidate G X M R x P∧∀Q, Candidate G X M R x Q → 
      (∀i j, Q.e (i,j) → F.color i≠F.color j → P.e (i,j)) → 
      (∀i j, P.e (i,j) → F.color i≠F.color j → Q.e (i,j)):=by
  obtain ⟨P,p,m⟩:=attain (Candidate G X M R x) (fun P=>score (gone F.color P) (pairs n))
    (pairs n).length (fun _ _=>count_le _ _) ex
  refine ⟨P,p,?_⟩
  intro Q q le i j h d
  obtain ⟨a,b⟩:=score_mono (M:=pairs n) (C:=gone F.color P) (D:=gone F.color Q)
    (fun e _ o=>⟨o.1,fun l=>o.2 (le e.1 e.2 l o.1)⟩)
  exact Classical.byContradiction (fun miss=>
    (b (Nat.le_antisymm a (m Q q)) (i,j) (all_pairs _ _) ⟨d,miss⟩).2 h)
lemma close_root (F:System G x R X) (mr:r∈R) (p:Path G.adj x r P)
    (anchor:Anchored X P r) (cov:Through M P)
    (l:Link G P F.color r x):Goal G M:=by
  have ne:x≠r:=fun eq=>F.boundary.1 r mr (eq ▸ F.root)
  have sz:=p.size_two ne
  cases l with
  | direct e=>
    refine ⟨_,⟨_,_,_,p,e,?_,rfl⟩,fun i m=>.inl (cov i m)⟩
    obtain ⟨z,h,nz⟩:=anchor
    rcases peel (revP p) with ⟨eq,_⟩|⟨b,T,t,_,_,rfl⟩
    · exact (ne eq.symm).elim
    have zb:=path_unique (revP p) h (y:=b) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    have:=t.size_two (fun eq=>nz ((zb.trans eq).symm ▸ F.root))
    simp only [glue,point];omega
  | via t e d sep _=>
    refine ⟨_,⟨_,_,_,p.join t e sep.symm,d,?_,rfl⟩,fun i m=>.inl (.inl (cov i m))⟩
    have:=t.size_pos
    simp only [glue];omega
lemma mono_same {f:Edge n} {c:V n → V n} (h:Same f a b)
    (e:c a=c b):c f.1=c f.2:=by
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r]
  · exact e
  exact e.symm
lemma reconnect (F:System G x R X) (mr:r∈R) (cv:F.color v=r)
    (l:Link G P F.color r v) (u:Path G.adj x v U) (q:Path G.adj s r Q)
    (sub:∀i, U.v i∨Q.v i → P.v i) (dis:Apart U.v Q.v):
    ∃T, Path G.adj x s T∧(∀e, U.e e∨Q.e e → T.e e)∧
    ∀i j, T.e (i,j) → F.color i≠F.color j → U.e (i,j)∨Q.e (i,j):=by
  have cr:=F.fix _ mr
  cases l with
  | direct e=>
    refine ⟨_,u.join (revP q) (G.sym e) dis,fun _ m=>Or.imp_right Or.inl m,?_⟩
    intro i j m d
    rcases (show U.e (i,j)∨Q.e (i,j)∨Same (i,j) v r from m) with h|h|h
    · exact .inl h
    · exact .inr h
    exact (d (mono_same h (cv.trans cr.symm))).elim
  | @via a b W w ra bv off col=>
    have d₁:Apart U.v W.v:=fun i m h=>off i h (sub _ (.inl m))
    have d₂:Apart (glue U W v b).v Q.v:=
      fun i m h=>Or.elim m (fun k=>dis i k h) (fun k=>off i k (sub _ (.inr h)))
    refine ⟨_,(u.join (revP w) (G.sym bv) d₁).join (revP q) (G.sym ra) d₂,
      fun _ m=>Or.imp Or.inl Or.inl m,?_⟩
    intro i j m d
    rcases (show (U.e (i,j)∨W.e (i,j)∨Same (i,j) v b)∨Q.e (i,j)∨
      Same (i,j) a r from m) with (h|h|h)|h|h
    · exact .inl h
    · exact (d ((col _ (w.inc h).1).trans (col _ (w.inc h).2).symm)).elim
    · exact (d (mono_same h (cv.trans (col _ w.ends.2).symm))).elim
    · exact .inr h
    exact (d (mono_same h ((col _ w.ends.1).trans cr.symm))).elim
lemma fan_rotation (F:System G x R X) (free:∀i∈M, Outside X i)
    (ex:∃P, Candidate G X M R x P):Goal G M:=by
  obtain ⟨P,⟨r,mr,p,anchor,cov⟩,opt⟩:=optimal F ex
  obtain ⟨v,mv,a,l⟩:=contact F mr p.ends.1
  rcases a with rfl|⟨xv,cv⟩
  · exact close_root F mr p anchor cov l
  have vr:v≠r:=fun eq=>F.boundary.1 _ mr (eq ▸ xv)
  obtain ⟨c,U,W,u,w,e,d,rfl⟩:=split_vertex p mv vr
  obtain ⟨z,rz,nz⟩:=anchor
  have zW:W.e (r,z):=by
    rcases (show U.e (r,z)∨W.e (r,z)∨(r=v∧z=c)∨(r=c∧z=v) from rz) with h|h|h|h
    · exact (d _ (u.inc h).1 w.ends.2).elim
    · exact h
    · exact (vr h.1.symm).elim
    exact (nz (h.2.symm ▸ xv)).elim
  have st:c∈R∨X c:=(Classical.em (X c)).symm.imp_left (F.boundary.2 v xv c e)
  obtain ⟨s,Q,q,ms,anc,sub,edges,keep,hue⟩:=trim F w st
    ⟨_,zW,F.boundary.1 _ mr,nz⟩
  obtain ⟨T,t,carry,mono⟩:=reconnect F mr cv l u q
    (fun i h=>Or.imp_right (sub i) h) (fun i h k=>d i h (sub _ k))
  have candidate:Candidate G X M R x T:=by
    refine ⟨_,ms,t,?_,?_⟩
    · obtain ⟨j,a,b⟩:=anc
      exact ⟨_,carry _ (.inr a),b⟩
    intro f m
    apply carry
    rcases (show U.e f∨W.e f∨Same f v c from cov f m) with h|h|⟨h,_⟩|⟨_,h⟩
    · exact .inl h
    · exact .inr (keep f h (free f m))
    · exact ((free f m).1 (h.symm ▸ xv)).elim
    exact ((free f m).2 (h.symm ▸ xv)).elim
  have back:=opt T candidate (fun i j h ne=>
    Or.imp_right (fun m=>Or.inl (edges _ m)) (mono i j h ne))
  have vc:F.color v=F.color c:=by
    apply Classical.byContradiction
    intro ne
    rcases mono v c (back v c (.inr (.inr (.inl ⟨rfl,rfl⟩))) ne) ne with h|h
    · exact d _ (u.inc h).2 w.ends.1
    exact d _ u.ends.2 (sub _ (q.inc h).1)
  have cs:=hue (by
    intro i j m ne
    exact (mono i j (back _ _ (.inr (.inl m)) ne) ne).resolve_left
      (fun k=>d _ (u.inc k).1 (w.inc m).1))
  have rs:r=s:=cv.symm.trans (vc.trans (cs.trans (F.fix s ms)))
  obtain ⟨o,h,_⟩:=anc
  subst s
  rcases peel q with ⟨_,rfl⟩|⟨_,_,k,_,no,_⟩
  · exact False.elim h
  exact (no k.ends.2).elim
lemma start_path (h:Hyp G M) (mx:Maximal G M) (ne:x≠a) (na:¬G.adj x a)
    (free:∀i∈M, Outside X i) (hx:X x):
    ∃P, Path G.adj x a P∧Through M P:=by
  obtain ⟨C,cy,cov,hit⟩:=forced mx ne na
  obtain ⟨P,p,rfl⟩:=openEdge cy hit
  change Path _ x a P at p
  have carry:Through M P:=by
    intro i mi
    apply Or.resolve_right (cov i mi)
    rintro (⟨l,_⟩|⟨_,l⟩)
    · exact (free i mi).1 (l.symm ▸ hx)
    exact (free i mi).2 (l.symm ▸ hx)
  refine ⟨P,p.remove_new ne ?_,carry⟩
  intro edge
  rcases peel p with ⟨eq,_⟩|⟨b,T,t,_,off,rfl⟩
  · exact ne eq
  have ab:=path_unique p edge (y:=b) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  subst b
  obtain ⟨i,mi⟩:=List.exists_mem_of_length_pos h.pos
  have it:T.e i:=by
    rcases (show False∨T.e i∨Same i x a from carry i mi) with k|k|⟨k,_⟩|⟨_,k⟩
    · contradiction
    · exact k
    · exact ((free i mi).1 (k.symm ▸ hx)).elim
    exact ((free i mi).2 (k.symm ▸ hx)).elim
  rcases peel t with ⟨_,rfl⟩|⟨_,_,k,_,no,_⟩
  · exact False.elim it
  exact no k.ends.2
lemma saturation (h:Hyp G M) (mx:Maximal G M) (size:R.length ≤ M.length)
    (bd:Boundary G X R) (free:∀i∈M, Outside X i)
    (hx:X x) (ha:a∈R∨X a) (ne:x≠a):G.adj x a:=by
  apply Classical.byContradiction
  intro na
  have conn:KConnected G R.length:=
    ⟨Nat.lt_of_le_of_lt size h.conn.1,fun L l=>h.conn.2 L (Nat.lt_of_lt_of_le l size)⟩
  obtain ⟨F⟩:=make conn hx bd
  obtain ⟨P,p,cov⟩:=start_path h mx ne na free hx
  obtain ⟨i,mi⟩:=List.exists_mem_of_length_pos h.pos
  obtain ⟨s,Q,q,ms,anc,_,_,k,_⟩:=trim F (revP p) ha ⟨_,cov i mi,free _ mi⟩
  exact mx.1 (fan_rotation F free ⟨_,s,ms,revP q,anc,fun j m=>k j (cov j m) (free _ m)⟩)
end LW.Fan
namespace LW.Fan
variable {n:Nat} {G:Graph n} {M:Mat n} {X U F:List (V n)}
lemma complete_to (h:Hyp G M) (mx:Maximal G M)
    (size:U.length+F.length ≤ M.length)
    (free:∀i∈M, i.1∉X∧i.2∉X)
    (out:∀i∈U, i∉X) (dis:∀i∈F, i∉X)
    (loc:∀i∈X, ∀j, G.adj i j → j∈U∨j∈F∨j∈X):
    ∀i∈X, ∀j, j∈U∨j∈F → G.adj i j:=by
  intro i mi j mj
  have bd:Boundary G (fun z=>z∈X) (U++F):=
    ⟨fun _ m=>(List.mem_append.mp m).elim (out _) (dis _),
      fun a m b e no=>List.mem_append.mpr ((loc a m b e).imp_right (fun v=>v.resolve_right no))⟩
  have len:(U++F).length ≤ M.length:=by simpa using size
  exact saturation h mx len bd free mi (.inl (List.mem_append.mpr mj))
    (fun eq=>bd.1 j (List.mem_append.mpr mj) (eq ▸ mi))
end LW.Fan

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C D P:Trc n}
  {x y s t a b:V n} {f g e:Edge n} {Z:Reg n}
open Classical
lemma score_reorder (T:Trc n) {L:Mat n} (p:M.Perm L):
    score T M=score T L:=by
  induction p with
  | nil=>rfl
  | cons _ _ ih=>simp only [score,ih]
  | swap=>simp only [score];omega
  | trans _ _ i j=>exact i.trans j
lemma gain_one (nd:M.Nodup) (me:e∈M) (ce:C.e e)
    (mf:f∈M) (mg:g∈M) (fg:g≠f)
    (cf:¬C.e f) (cg:¬C.e g) (df:D.e f) (dg:D.e g)
    (keep:∀i∈M, i≠e → C.e i → D.e i):score C M < score D M:=by
  letI:BEq (Edge n):=instBEqOfDecidableEq
  have fe:f≠e:=fun eq=>cf (eq.symm ▸ ce)
  have ge:g≠e:=fun eq=>cg (eq.symm ▸ ce)
  have p:=List.perm_cons_erase me
  have q:=List.perm_cons_erase ((List.mem_erase_of_ne fe).mpr mf)
  have r:=List.perm_cons_erase ((List.mem_erase_of_ne fg).mpr
    ((List.mem_erase_of_ne ge).mpr mg))
  have perm:=p.trans ((q.trans (r.cons f)).cons e)
  have le:=(score_mono (C:=C) (D:=D) (M:=((M.erase e).erase f).erase g) (by
    intro i mi
    have m:=List.mem_of_mem_erase (List.mem_of_mem_erase mi)
    exact keep _ (List.mem_of_mem_erase m) (fun eq=>nd.not_mem_erase (eq ▸ m)))).1
  rw [score_reorder C perm,score_reorder D perm]
  simp only [score,if_neg cf,if_neg cg,if_pos ce,if_pos df,if_pos dg]
  omega
structure Side44 (G:Graph n) (M:Mat n) (Z:Reg n) (s:V n) where
  X:List (V n)
  F:List (V n)
  Y:List (V n)
  size:F.length + Y.length ≤ M.length
  nd:X.Nodup
  src:Z s
  other:s∉Y
  inside:∀i∈Y, Z i
  out:∀i∈X, ¬Z i
  outer:∀i∈F, ¬Z i
  free:∀i∈M, i.1∉X∧i.2∉X
  dis:∀i∈F, i∉X
  U:List (V n)
  budget:U.length + F.length ≤ M.length
  member:s∈U
  zone:∀i∈U, Z i
  loc:∀w∈X, ∀v, G.adj w v → v∈U∨v∈F∨v∈X
  near:∀v, G.adj s v → v∈X∨v∈F∨v∈Y
lemma Side44.move (A:Side44 G M Z s) (h:Hyp G M) (mx:Maximal G M)
    (p:Path G.adj y x P) (ne:x≠y) (off:Apart P.v Z)
    (fx:x∈A.F) (ny:y∉A.X):
    ∃v Q, Path G.adj y v Q∧v≠y∧G.adj s v∧(v∈A.F∨v∈A.X)∧
      Apart Q.v Z∧(∀i, Q.v i → P.v i∨i∈A.X)∧
      ∀i∈M, P.e i → Q.e i:=by
  by_cases a:G.adj s x
  · exact ⟨_,_,p,ne,a,.inl fx,off,fun _ m=>.inl m,fun _ _ m=>m⟩
  have nx:=off _ p.ends.2
  obtain ⟨B,c,l⟩:=deficit_set (s:=s) (z:=x) h.conn A.size (fun eq=>nx (eq ▸ A.src)) a
    (A.dis _ fx) (fun m=>nx (A.inside _ m)) (fun m=>A.out _ m A.src) A.other A.near
  have all:=Fan.complete_to h mx A.budget A.free
    (fun i u m=>A.out i m (A.zone _ u)) A.dis A.loc
  obtain ⟨v,Q,q,nv,sv,m,sub,k⟩:=adjust36 p ne fx (A.dis _ fx) ny A.nd
    (fun i m j b=>all i m j (.inr b)) (fun i m=>G.sym (all i m s (.inl A.member)))
    (fun w hw i hi e=>(A.loc w hw i e).resolve_left (fun u=>off _ hi (A.zone _ u))) c l
  exact ⟨_,_,q,nv,sv,m,fun i hi=>(sub i hi).elim (off _) (A.out _),sub,
    fun i mi pi=>k i pi (A.free _ mi).1 (A.free _ mi).2⟩
def Across44 (A:Side44 G M Z s) (B:Side44 G M Z t):=
  ∀v∈A.F, v∉B.X
lemma move_twice (A:Side44 G M Z s) (B:Side44 G M Z t) (h:Hyp G M) (mx:Maximal G M)
    (p:Path G.adj y x P) (ne:x≠y) (off:Apart P.v Z)
    (fx:x∈A.F) (fy:y∈B.F) (ab:Across44 A B) (ba:Across44 B A)
    (dis:∀v∈A.X, v∉B.X):
    ∃u v Q, Path G.adj v u Q∧u≠v∧G.adj s u∧G.adj t v∧Apart Q.v Z∧
      (∀i∈M, (Q.v i.1 → P.v i.1)∧(Q.v i.2 → P.v i.2))∧
      ∀i∈M, P.e i → Q.e i:=by
  obtain ⟨u,R,r,uy,su,m,d,l,k⟩:=A.move h mx p ne off fx (ba _ fy)
  obtain ⟨v,Q,q,vu,tv,_,d',l',k'⟩:=B.move h mx (revP r) uy.symm d fy
    (m.elim (ab _) (dis _))
  refine ⟨_,_,_,revP q,vu.symm,su,tv,d',?_,fun i mi a=>k' i mi (k i mi a)⟩
  intro i mi
  exact ⟨fun a=>(l _ ((l' _ a).resolve_right (B.free _ mi).1)).resolve_right (A.free _ mi).1,
    fun a=>(l _ ((l' _ a).resolve_right (B.free _ mi).2)).resolve_right (A.free _ mi).2⟩
lemma matching_path (mat:IsMatching G M) (mf:f∈M) (fa:Same f s a):
    ∃T, Path G.adj s a T∧T.e f∧∀v, T.v v → v=f.1∨v=f.2:=by
  have adj:G.adj s a:=by
    have e:=mat.1 _ mf
    rcases fa with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r] at e;exact e
    rw [l,r] at e;exact G.sym e
  have dis:Apart (point s).v (point a).v:=by
    intro i hi hj
    have eq:=(show i=s from hi).symm.trans (show i=a from hj)
    exact G.ir a (eq ▸ adj)
  refine ⟨_,(Path.one s).join (.one a) adj dis,.inr (.inr fa),?_⟩
  intro v hv
  change v=s∨v=a at hv
  rcases fa with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r];exact hv
  rw [l,r];exact hv.symm
lemma avoid_other (mat:IsMatching G M) (mf:f∈M) (mg:g∈M) (ne:g≠f)
    (sub:∀v, P.v v → v=f.1∨v=f.2):¬P.v g.1∧¬P.v g.2:=by
  obtain ⟨l,r,u,w⟩:=disjoint_matching mat mf mg ne
  exact ⟨fun m=>(sub _ m).elim l r,fun m=>(sub _ m).elim u w⟩
lemma pair_path (mat:IsMatching G M) (mf:f∈M) (mg:g∈M) (ne:g≠f)
    (fa:Same f s a) (gb:Same g b t) (cross:G.adj a b)
    (zf:Z f.1∧Z f.2) (zg:Z g.1∧Z g.2):
    ∃T, Path G.adj s t T∧T.e f∧T.e g∧(∀v, T.v v → Z v)∧Good M T:=by
  obtain ⟨U,u,uf,l⟩:=matching_path mat mf fa
  obtain ⟨W,w,wg,r⟩:=matching_path mat mg gb
  have dis:Apart U.v W.v:=by
    intro i hi hj
    have d:=avoid_other mat mf mg ne l
    rcases r i hj with eq|eq
    · exact d.1 (eq ▸ hi)
    exact d.2 (eq ▸ hi)
  refine ⟨_,u.join w cross dis,.inl uf,.inr (.inl wg),?_,?_⟩
  · intro i hi
    rcases (show U.v i∨W.v i from hi) with m|m
    · rcases l _ m with eq|eq
      · exact eq.symm ▸ zf.1
      exact eq.symm ▸ zf.2
    rcases r _ m with eq|eq
    · exact eq.symm ▸ zg.1
    exact eq.symm ▸ zg.2
  intro i mi
  by_cases e:i=f
  · subst i;exact .inl (.inl uf)
  by_cases d:i=g
  · subst i;exact .inl (.inr (.inl wg))
  have k:=avoid_other mat mf mi e l
  have j:=avoid_other mat mg mi d r
  exact .inr ⟨fun m=>Or.elim m k.1 j.1,fun m=>Or.elim m k.2 j.2⟩
structure Layout44 (G:Graph n) (M:Mat n) (C:Trc n) where
  Z:Reg n
  s:V n
  t:V n
  a:V n
  b:V n
  x:V n
  y:V n
  A:Side44 G M Z s
  B:Side44 G M Z t
  ab:Across44 A B
  ba:Across44 B A
  dis:∀v∈A.X, v∉B.X
  fx:x∈A.F
  fy:y∈B.F
  ne:x≠y
  f:Edge n
  g:Edge n
  e:Edge n
  mf:f∈M
  mg:g∈M
  me:e∈M
  fg:g≠f
  fa:Same f s a
  gb:Same g b t
  cross:G.adj a b
  zf:Z f.1∧Z f.2
  zg:Z g.1∧Z g.2
  off:Apart C.v Z
  ce:C.e e
  P:Trc n
  p:Path G.adj y x P
  sub:∀i, P.v i → C.v i
  skip:¬P.v e.1∧¬P.v e.2
  keep:∀i∈M, i≠e → C.e i → P.e i
lemma no_layout_positive (h:Hyp G M) (mx:Maximal G M) (cyc:Cycle G.adj C) (goodC:Good M C)
    (best:∀D, Cycle G.adj D → Good M D → score D M ≤ score C M) (L:Layout44 G M C):False:=by
  obtain ⟨u,v,Q,q,uv,su,tv,sep,sub,k⟩:=move_twice L.A L.B h mx L.p L.ne
    (fun i m=>L.off i (L.sub i m)) L.fx L.fy L.ab L.ba L.dis
  obtain ⟨T,r,rf,rg,z,good⟩:=pair_path h.mat L.mf L.mg L.fg L.fa L.gb L.cross L.zf L.zg
  have dis:Apart Q.v T.v:=fun i m j=>sep i m (z i j)
  let D:=close (glue Q T u L.s) v L.t
  have cy:Cycle G.adj D:=by
    refine ⟨_,_,_,q.join r (G.sym su) dis,tv,?_,rfl⟩
    have:=q.size_two uv.symm
    have:=r.size_pos
    simp only [glue];omega
  have carry:∀i∈M, i≠L.e → C.e i → D.e i:=
    fun i m d c=>.inl (.inl (k i m (L.keep i m d c)))
  have gd:Good M D:=by
    intro i mi
    rcases good i mi with l|l
    · exact .inl (.inl (.inr (.inl l)))
    have absent:(¬L.P.v i.1∧¬L.P.v i.2)∨D.e i:=by
      by_cases d:i=L.e
      · subst i;exact .inl L.skip
      rcases goodC i mi with c|c
      · exact .inr (carry i mi d c)
      exact .inl ⟨fun m=>c.1 (L.sub _ m),fun m=>c.2 (L.sub _ m)⟩
    rcases absent with j|j
    · exact .inr ⟨fun m=>Or.elim m (fun p=>j.1 ((sub i mi).1 p)) l.1,
        fun m=>Or.elim m (fun p=>j.2 ((sub i mi).2 p)) l.2⟩
    exact .inl j
  have gt:=gain_one (D:=D) (matching_nd h.mat) L.me L.ce L.mf L.mg L.fg
    (fun m=>L.off _ (cyc.inc m).1 L.zf.1) (fun m=>L.off _ (cyc.inc m).1 L.zg.1)
    (.inl (.inr (.inl rf))) (.inl (.inr (.inl rg))) carry
  exact Nat.not_lt_of_ge (best D cy gd) gt
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {a b x y z:V n} {f g:Edge n} {H K:Reg n}
lemma trim_free (p:Path G.adj a b P) (h:WalkIn M P a x):
    ∃T, Path G.adj x b T∧(∀v, T.v v → P.v v)∧(∀i∈M, P.e i → T.e i):=by
  by_cases hit:∃i∈M, P.e i
  · obtain ⟨i,m,e⟩:=hit
    obtain ⟨T,t,l,_,k,_⟩:=shave p h m e
    exact ⟨_,t,l,k⟩
  have vx:P.v x:=h P.v p.ends.1 (fun _ _ _ e _=>(p.inc e).2)
  obtain ⟨_,_,_,r,_,sub,_⟩:=fork p vx
  exact ⟨_,revP r,sub,fun i m e=>(hit ⟨i,m,e⟩).elim⟩
def AlongFree (M:Mat n) (P:Trc n):Rel n:=
  fun i j=>P.e (i,j)∧Free M i j
lemma tail_free (l:Path G.adj a x U) (r:Path G.adj z b W)
    (d:Apart U.v W.v) (q:Path (AlongFree M (glue U W x z)) z y Q)
    (avoid:¬Q.v x):WalkIn M W z y:=by
  have aux:∀{i j T}, Path (AlongFree M (glue U W x z)) i j T → 
      ¬T.v x → W.v i → W.v j∧WalkIn M W i j:=by
    intro i j T t
    induction t with
    | one=>exact fun _ h=>⟨h,fun _ a _=>a⟩
    | @join i j k m A B p s e _ left right=>
      intro no hi
      obtain ⟨wj,w⟩:=left (fun h=>no (.inl h)) hi
      have edge:W.e (j,k):=by
        have E:U.e (j,k)∨W.e (j,k)∨(j=x∧k=z)∨(j=z∧k=x):=e.1
        rcases E with h|h|h|h
        · exact (d j (l.inc h).1 wj).elim
        · exact h
        · exact (no (.inl (h.1 ▸ p.ends.2))).elim
        exact (no (.inr (h.2 ▸ s.ends.1))).elim
      obtain ⟨v,h⟩:=right (fun u=>no (.inr u)) (r.inc edge).2
      exact ⟨v,fun S start step=>h S (step _ _ (w S start step) edge e.2) step⟩
  exact (aux q avoid r.ends.1).2
lemma split_marks (p:Path G.adj a b P) (q:Path (AlongFree M P) x y Q)
    (ne:x≠y):
    ∃i j L R, ((i=a∧j=b)∨(i=b∧j=a))∧Path G.adj i x L∧
      Path G.adj y j R∧Apart L.v R.v∧(∀v, L.v v∨R.v v → P.v v)∧
      ∀e∈M, P.e e → L.e e∨R.e e:=by
  rcases peel_rel q with ⟨eq,_⟩|⟨z,V',t,h,no,_⟩
  · exact (ne eq).elim
  obtain ⟨i,j,U,W,ord,l,r,d,eq⟩:=split_at_oriented p (x:=x) (y:=z) h.1
  subst P
  obtain ⟨R,s,sub,k⟩:=trim_free r (tail_free l r d t no)
  refine ⟨_,_,_,_,ord,l,s,fun v m a=>d v m (sub _ a),
    fun v m=>m.imp_right (sub _),?_⟩
  intro e me pe
  rcases (show U.e e∨W.e e∨Same e x z from pe) with a|a|a
  · exact .inl a
  · exact .inr (k _ me a)
  exact (h.2 _ me a).elim
def Access46 (G:Graph n) (H:Reg n) (f:Edge n) (x j:V n):=
  ∃c d T, Path G.adj c d T∧(∀i, T.v i → H i)∧T.e f∧G.adj x c∧G.adj d j
lemma retained_ring (p:Path G.adj a b P) (ph:Apart P.v H) (pk:Apart P.v K)
    (hk:Apart H K) (cover:∀e∈M, P.e e∨e=f∨e=g)
    (q:Path (AlongFree M P) x y Q) (ne:x≠y)
    (left:∀j, j=a∨j=b → Access46 G H f x j)
    (right:∀i, i=a∨i=b → Access46 G K g y i):Nonempty (Ring G M):=by
  obtain ⟨i,j,L,R,ord,l,r,lr,sub,keep⟩:=split_marks p q ne
  obtain ⟨c,d,T,t,ht,tf,xc,dj⟩:=left j (ord.elim (fun o=>.inr o.2) (fun o=>.inl o.2))
  obtain ⟨u,v,S,s,ks,sg,yu,vi⟩:=right i (ord.elim (fun o=>.inl o.1) (fun o=>.inr o.1))
  refine ⟨⟨i,x,c,d,j,y,u,v,L,T,R,S,l,t,revP r,s,
    fun w m h=>ph w (sub _ (.inl m)) (ht _ h),lr,
    fun w m h=>pk w (sub _ (.inl m)) (ks _ h),
    fun w h m=>ph w (sub _ (.inr m)) (ht _ h),
    fun w h m=>hk w (ht _ h) (ks _ m),
    fun w m h=>pk w (sub _ (.inr m)) (ks _ h),xc,dj,yu,vi,?_⟩⟩
  intro e me
  rcases cover _ me with m|rfl|rfl
  · exact (keep _ me m).imp_right (fun h=>.inr (.inl h))
  · exact .inr (.inl tf)
  exact .inr (.inr (.inr (.inl sg)))
structure ComparisonData (G:Graph n) (M:Mat n) (q:Nat) where
  a:V n
  b:V n
  P:Trc n
  H:Reg n
  K:Reg n
  f:Edge n
  g:Edge n
  p:Path G.adj a b P
  ph:Apart P.v H
  pk:Apart P.v K
  hk:Apart H K
  cover:∀e∈M, P.e e∨e=f∨e=g
  L:List (Marks n)
  size:L.length=q-2
  dl:Distribution L Marks.left
  dr:Distribution L Marks.right
  left:∀r∈L, ∀x∈r.left, ∀j, j=a∨j=b → Access46 G H f x j
  right:∀r∈L, ∀y∈r.right, ∀i, i=a∨i=b → Access46 G K g y i
  along:∀r∈L, ∀x∈r.left, ∀y∈r.right, x≠y → ∃Q, Path (AlongFree M P) x y Q
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q:Trc n}
  {x y z a b:V n} {f:Edge n} {u:Choice G M}
lemma path_chain (p:Path G.adj x y P) (q:Path G.adj y z Q):
    ∃T, Path G.adj x z T:=by
  apply propagate (fun v=>∃T, Path G.adj x v T) _ q ⟨_,p⟩
  intro i j e m
  obtain ⟨T,t⟩:=m
  by_cases h:T.v j
  · obtain ⟨_,_,r,_⟩:=fork t h
    exact ⟨_,r⟩
  exact ⟨_,t.join (.one j) e (fun v hv eq=>h ((show v=j from eq) ▸ hv))⟩
lemma segment_chain (cy:Cycle G.adj C) (l:OnSegment G M C x a)
    (r:OnSegment G M C x b):OnSegment G M C a b:=by
  let D:Graph n:={
    adj:=fun i j=>Minus G M i j∧C.e (i,j)
    sym:=fun h=>⟨⟨G.sym h.1.1,fun e m o=>h.1.2 _ m (flip.mp o)⟩,reverse_cycle cy h.2⟩
    ir:=fun i h=>G.ir i h.1.1 }
  obtain ⟨_,ha,_,p⟩:=l
  obtain ⟨_,hb,_,q⟩:=r
  exact ⟨ha,hb,path_chain (G:=D) (revP (G:=D) p) q⟩
lemma separated45 (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (best:Best G M C) (mf:f∈M) (o:Omits G M f C) (no:¬Shared G f):
    Apart (fun i=>Attach G M C i f.1) (fun i=>Attach G M C i f.2):=by
  rintro i ⟨a,l,fa⟩ ⟨b,r,fb⟩
  have ne:b≠a:=fun eq=>no ⟨_,fa,eq ▸ fb⟩
  have hit:∃g∈M, C.e g:=by
    apply Classical.byContradiction
    intro nh
    have sm:=only_one (f:=f) (C:=C) (matching_nd h.mat)
      (fun i mi hi=>(nh ⟨i,mi,hi⟩).elim)
    have:=best.2.2.1
    omega
  obtain ⟨g,mg,cg⟩:=hit
  obtain ⟨R,t,sub,keep⟩:=complement_segment best.1 cg mg (segment_chain best.1 l r) ne
  obtain ⟨T,p,pf,v⟩:=matching_path h.mat mf (show Same f f.1 f.2 from .inl ⟨rfl,rfl⟩)
  have off:=(o.2.1 f mf).resolve_left o.2.2.1
  have dis:Apart R.v T.v:=by
    intro z m j
    rcases v z j with eq|eq
    · exact off.1 (eq ▸ sub z m)
    exact off.2 (eq ▸ sub z m)
  apply mx.1
  refine ⟨_,⟨_,_,_,t.join p (G.sym fa) dis,fb,?_,rfl⟩,?_⟩
  · have:=t.size_two ne
    have:=p.size_pos
    simp only [glue];omega
  intro j mj
  by_cases c:C.e j
  · exact .inl (.inl (keep _ mj c))
  exact .inl (.inr (.inl ((o.2.2.2 _ mj c).symm ▸ pf)))
structure Border45 (G:Graph n) (M:Mat n) (s t:V n) where
  X:List (V n)
  F:List (V n)
  nd:X.Nodup
  away:∀i∈M, i.1∉X∧i.2∉X
  dis:∀z∈F, z∉X
  sf:s∉F
  loc:∀w∈X, ∀v, G.adj w v → v=s∨v∈F∨v∈X
  near:∀v, G.adj s v → v∈X∨v∈F∨v=t
  outside:∃z, z≠s∧z≠t∧z∉X∧z∉F
lemma Border45.adj (A:Border45 G M a b) (h:Hyp G M) (mx:Maximal G M)
    (na:a∉A.X) (size:A.F.length+1 ≤ M.length):
    (∀w∈A.X, ∀v∈A.F, G.adj w v)∧(∀w∈A.X, G.adj a w):=by
  have c:=Fan.complete_to (U:=[a]) (F:=A.F) h mx (by simp;omega) A.away
    (by simpa using na) A.dis (by simpa using A.loc)
  exact ⟨fun i m j d=>c i m j (.inr d),fun i m=>G.sym (c i m a (.inl (by simp)))⟩
lemma Border45.cut (A:Border45 G M a b) (ne:a≠b):Nonempty (Frontier G (A.F.length+1)):=by
  obtain ⟨z,za,zb,zx,zf⟩:=A.outside
  refine ⟨⟨fun v=>v=a∨v∈A.X,a,z,b::A.F,Nat.le_refl _,.inl rfl,
    fun m=>m.elim za zx,by simp [ne,A.sf],by simp [zb,zf],?_⟩⟩
  intro i j hi e hj
  have nb:j≠b:=fun eq=>hj (by simp [eq])
  have nf:j∉A.F:=fun m=>hj (List.mem_cons_of_mem _ m)
  rcases hi with rfl|m
  · exact .inr ((A.near j e).resolve_right (fun l=>l.elim nf nb))
  exact (A.loc _ m j e).imp_right (fun l=>l.resolve_left nf)
def Twin (G:Graph n) (M:Mat n) (C:Trc n) (F:List (V n)) (v:V n):=
  ∃i∈F, ∃j∈F, i≠j∧OnSegment G M C v i∧OnSegment G M C v j
structure Borders45 (G:Graph n) (M:Mat n) (C:Trc n) (f:Edge n) where
  bridge:IsBridge G C f
  A:Border45 G M f.1 f.2
  D:Border45 G M f.2 f.1
  R:Mat n
  B:Mat n
  S:Nat
  total:R.length+B.length+S=score C M
  l:A.F.length ≤ 2*R.length+S
  r:D.F.length ≤ 2*B.length+S
  singleton:0 < S → ∃v∈A.F, v∈D.F
  partition:S=0 → (usedEnds f M).Perm (pairsEnds R ++ pairsEnds B)
  red:∀i∈R, Twin G M C A.F i.1∧Twin G M C A.F i.2
  blue:∀i∈B, Twin G M C D.F i.1∧Twin G M C D.F i.2
  all:S=0 → ∀v, C.v v → Twin G M C A.F v∨Twin G M C D.F v
lemma Borders45.count (L:Borders45 G M C f) (h:Hyp G M) (mx:Maximal G M)
    (mf:f∈M) (one:score C M + 1=M.length) (no:¬Shared G f):
    L.S=0∧L.R.length=L.B.length∧
    (∀i∈L.A.F, G.adj f.1 i)∧(∀i∈L.D.F, G.adj f.2 i):=by
  have ne:f.1≠f.2:=fun eq=>G.ir f.2 (eq ▸ h.mat.1 _ mf)
  obtain ⟨p⟩:=L.A.cut ne
  obtain ⟨q⟩:=L.D.cut ne.symm
  have:=frontier_bound h.conn p
  have:=frontier_bound h.conn q
  have:=L.total
  have:=L.l
  have:=L.r
  obtain ⟨ac,asx⟩:=L.A.adj h mx (L.A.away _ mf).1 (by omega)
  obtain ⟨dc,dsx⟩:=L.D.adj h mx (L.D.away _ mf).2 (by omega)
  have l:=frontier_complete h mx mf (s:=f.1) (y:=f.2) (.inl ⟨rfl,rfl⟩)
    (F:=L.A.F) (by omega) L.A.nd L.A.away L.A.dis L.A.sf ac asx L.A.loc L.A.near
  have r:=frontier_complete h mx mf (s:=f.2) (y:=f.1) (.inr ⟨rfl,rfl⟩)
    (F:=L.D.F) (by omega) L.D.nd L.D.away L.D.dis L.D.sf dc dsx L.D.loc L.D.near
  refine ⟨?_,by omega,l,r⟩
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨v,a,b⟩:=L.singleton pos
  exact no ⟨_,l v a,r v b⟩
lemma twin_adj {F:List (V n)} (adj:∀i∈F, G.adj a i) (m:Twin G M C F x):
    TwoAttachments G M C x a∧Attach G M C x a:=by
  obtain ⟨i,hi,j,hj,ne,l,r⟩:=m
  exact ⟨⟨_,_,ne,l,r,adj _ hi,adj _ hj⟩,⟨_,l,adj _ hi⟩⟩
lemma Borders45.segments (L:Borders45 G M C f) (h:Hyp G M) (k:3 ≤ M.length)
    (mx:Maximal G M) (best:Best G M C) (mf:f∈M) (o:Omits G M f C)
    (no:¬Shared G f):Segments G M C f:=by
  have one:=one_missing_score (matching_nd h.mat) mf o.2.2.1
    (fun i m d=>Classical.byContradiction (fun n=>d (o.2.2.2 i m n)))
  obtain ⟨z,eq,l,r⟩:=L.count h mx mf one no
  have tot:=L.total
  have pr:0 < L.R.length:=by omega
  have pb:0 < L.B.length:=by omega
  have sep:=separated45 h k mx best mf o no
  refine ⟨.inl L.bridge,fun _=>⟨⟨L.R.length,L.B.length,0,by omega,pr,by omega,
    by omega,fun h=>by omega⟩⟩,⟨?_,?_⟩,?_⟩
  · obtain ⟨i,m⟩:=List.exists_mem_of_length_pos pr
    exact ⟨_,(twin_adj l (L.red i m).1).2⟩
  · obtain ⟨i,m⟩:=List.exists_mem_of_length_pos pb
    exact ⟨_,(twin_adj r (L.blue i m).1).2⟩
  intro _ v hv
  rcases L.all z v hv with m|m
  · obtain ⟨t,a⟩:=twin_adj l m
    exact ⟨.inl a,fun i j=>(sep v i j).elim,fun _=>.inl t,fun j=>(sep v a j).elim⟩
  obtain ⟨t,a⟩:=twin_adj r m
  exact ⟨.inr a,fun i j=>(sep v i j).elim,fun i=>(sep v i a).elim,fun _=>.inl t⟩
lemma border_balance (L:Borders45 G M u.cyc u.edge) (h:Hyp G M)
    (mx:Maximal G M) (no:¬Shared G u.edge):EqualEnds u:=by
  obtain ⟨z,_,l,r⟩:=L.count h mx u.inside u.single no
  let t:Inventory u:={
    R:=L.R
    B:=L.B
    partition:=L.partition z
    red:=fun i m=>⟨(u.pr.redSeg _).mpr (twin_adj l (L.red i m).1).2,
      (u.pr.redSeg _).mpr (twin_adj l (L.red i m).2).2⟩
    blue:=fun i m=>⟨(u.pr.blueSeg _).mpr (twin_adj r (L.blue i m).1).2,
      (u.pr.blueSeg _).mpr (twin_adj r (L.blue i m).2).2⟩
    total:=by have:=L.total;omega }
  have ne:u.edge.1≠u.edge.2:=by
    have a:=h.mat.1 _ u.inside
    intro eq;rw [eq] at a;exact G.ir _ a
  obtain ⟨p⟩:=L.A.cut ne
  obtain ⟨q⟩:=L.D.cut ne.symm
  have:=L.l
  have:=L.r
  exact ends_of_frontiers h t {p with small:=by change _ ≤ 2*L.R.length+1;have:=p.small;omega}
    {q with small:=by change _ ≤ 2*L.B.length+1;have:=q.small;omega}
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n}
def BorderGeometry:Prop:=
  ∀{n} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n},
    Hyp G M → 3 ≤ M.length → Maximal G M → Best G M C → f∈M → 
    Omits G M f C → ¬Shared G f → Nonempty (Borders45 G M C f)
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M L N:Mat n}
  {f g:Edge n} {a b:V n} {P:Trc n}
def EndOf (e:Edge n) (v:V n):=v=e.1∨v=e.2
def SupportedBy (L:Mat n) (v:V n):=∃i∈L, EndOf i v
end LW
namespace LW.HopOne
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {a b c d t v x y:V n} {A B:Reg n} {f:Edge n}
def Street (M:Mat n) (C:Trc n) (e:Edge n):=
  C.e e∧Free M e.1 e.2
lemma Street.flip' (cy:Cycle G.adj C) (h:Street M C (a,b)):Street M C (b,a):=
  ⟨reverse_cycle cy h.1,fun _ m e=>h.2 _ m (flip.mp e)⟩
def Band (G:Graph n) (M:Mat n) (C:Trc n) (A:Reg n) (e:Edge n):=
  ∃a b P, A a∧A b∧Path G.adj a b P∧(∀f, P.e f → Street M C f)∧P.e e
def Intact (G:Graph n) (M:Mat n) (C:Trc n) (A:Reg n) (P:Trc n):=
  ∀e, Band G M C A e → P.e e
lemma Band.mono (h:Band G M C A f) (m:∀z, A z → B z):Band G M C B f:=by
  obtain ⟨i,j,P,a,b,p,s,e⟩:=h
  exact ⟨_,_,_,m _ a,m _ b,p,s,e⟩
lemma Band.street (h:Band G M C A f):Street M C f:=by
  obtain ⟨_,_,_,_,_,_,s,e⟩:=h
  exact s _ e
lemma Band.flip' (h:Band G M C A (a,b)):Band G M C A (b,a):=by
  obtain ⟨i,j,P,l,r,p,s,e⟩:=h
  exact ⟨_,_,_,l,r,p,s,path_flip_edge p e⟩
def Inner (G:Graph n) (M:Mat n) (C:Trc n) (A:Reg n) (v:V n):=
  ∃a b, a≠b∧Band G M C A (v,a)∧Band G M C A (v,b)
lemma Inner.mono (h:Inner G M C A v) (m:∀z, A z → B z):
    Inner G M C B v:=by
  obtain ⟨i,j,d,l,r⟩:=h
  exact ⟨i,j,d,l.mono m,r.mono m⟩
lemma Inner.not_end (p:Path G.adj a b P) (k:Intact G M C A P):
    ¬Inner G M C A a:=by
  rintro ⟨i,j,d,l,r⟩
  exact d (path_unique p (k _ l) (k _ r))
lemma Inner.cross (u:Path G.adj a t U) (w:Path G.adj v b W)
    (dis:Apart U.v W.v) (k:Intact G M C A (glue U W t v))
    (h:Inner G M C A v):Band G M C A (t,v):=by
  obtain ⟨i,j,d,l,r⟩:=h
  have step:∀i, Band G M C A (v,i) → W.e (v,i)∨Band G M C A (t,v):=by
    intro z hz
    rcases (show U.e (v,z)∨W.e (v,z)∨(v=t∧z=v)∨(v=v∧z=t) from k _ hz)
      with e|e|e|e
    · exact (dis _ (u.inc e).1 w.ends.1).elim
    · exact .inl e
    · exact (dis _ (e.1.symm ▸ u.ends.2) w.ends.1).elim
    exact .inr (e.2 ▸ hz.flip')
  rcases step i l with p|p
  · exact (step j r).resolve_left (fun q=>d (path_unique w p q))
  exact p
def Zone (M:Mat n) (C U:Trc n) (t i:V n):=
  ∀S:Reg n, S t → (∀j k, S j → U.e (j,k) → Street M C (j,k) → S k) → S i
lemma root:Zone M C U t t:=fun _ h _=>h
lemma Zone.step (h:Zone M C U t a) (e:U.e (a,b)) (s:Street M C (a,b)):
    Zone M C U t b:=fun S l r=>r _ _ (h S l r) e s
lemma Zone.inU (h:Zone M C U t a) (u:Path G.adj x t U):U.v a:=
  h U.v u.ends.2 (fun _ _ _ e _=>(u.inc e).2)
lemma Zone.seg (h:Zone M C U t a) (cy:Cycle G.adj C) (ct:C.v t):
    OnSegment G M C t a:=by
  apply h (fun i=>OnSegment G M C t i) (segment_self ct)
  intro j k hj _ e
  have jk:OnSegment G M C j k:=by
    have d:Apart (point j).v (point k).v:=by
      intro i l r
      have eq:=(show i=j from l).symm.trans (show i=k from r)
      have a:=cy_adj cy e.1
      exact G.ir k (eq ▸ a)
    exact ⟨(cy.inc e.1).1,(cy.inc e.1).2,_,(Path.one j).join (.one k)
      ⟨⟨cy_adj cy e.1,e.2⟩,e.1⟩ d⟩
  exact segment_chain cy (segment_chain cy hj (segment_self ct)) jk
lemma band_end (u:Path G.adj a t U) (w:Path G.adj v b W)
    (d:Apart U.v W.v) (keep:Intact G M C A (glue U W t v))
    (p:Band G M C A (x,y)) (z:Zone M C U t x):
    ∃i, Zone M C U t i∧A i:=by
  obtain ⟨l,r,Q,hl,hr,q,sub,e⟩:=p
  have follow:∀i j, Zone M C U t i → Q.e (i,j) → Zone M C U t j∨j=v:=by
    intro i j h edge
    have m:=keep _ ⟨_,_,_,hl,hr,q,sub,edge⟩
    rcases (show U.e (i,j)∨W.e (i,j)∨(i=t∧j=v)∨(i=v∧j=t) from m)
      with k|k|k|k
    · exact .inl (h.step k (sub _ edge))
    · exact (d _ (h.inU u) (w.inc k).1).elim
    · exact .inr k.2
    exact (d _ (h.inU u) (k.1.symm ▸ w.ends.1)).elim
  have travel:∀{i j T}, Path G.adj i j T → (∀f, T.e f → Q.e f) → 
      Zone M C U t i∨i=v → Zone M C U t j∨T.v v:=by
    intro i j T h
    induction h with
    | one=>exact fun _ m=>m.imp_right Eq.symm
    | @join i j k m L R p s _ _ left right=>
      intro inc start
      rcases left (fun _ e=>inc _ (.inl e)) start with h|h
      · have step:=follow j k h (inc _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))
        exact (right (fun _ e=>inc _ (.inr (.inl e))) step).imp_right Or.inr
      exact .inr (.inl h)
  obtain ⟨i,j,L,R,o,h,k,sep,rfl⟩:=splitEdge q e
  have yz:=follow _ _ z e
  have mem:(Zone M C U t i∨i=v)∧(Zone M C U t j∨j=v):=by
    rcases (show (x=i∧y=j)∨(x=j∧y=i) from o) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨.inl z,yz⟩
    exact ⟨yz,.inl z⟩
  rcases travel (revP h) (fun _ m=>.inl m) mem.1 with lz|lv
  · exact ⟨_,lz,hl⟩
  exact ⟨_,(travel k (fun _ m=>.inr (.inl m)) mem.2).resolve_right (sep _ lv),hr⟩
end LW.HopOne
namespace LW.HopOne
open Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {a b t v x y:V n} {A B D:Reg n} {f:Edge n}
def Separated (G:Graph n) (M:Mat n) (C:Trc n) (A B:Reg n):=
  ∀i j, A i → B j → OnSegment G M C i j → i=j
lemma seg_sym (cy:Cycle G.adj C) (s:OnSegment G M C x y):
    OnSegment G M C y x:=segment_chain cy s (segment_self s.1)
lemma Separated.sym (h:Separated G M C A B) (cy:Cycle G.adj C):
    Separated G M C B A:=fun _ _ u w s=>(h _ _ w u (seg_sym cy s)).symm
lemma Separated.sub (h:Separated G M C A B) {L R:Reg n}
    (l:∀i, L i → A i) (r:∀j, R j → B j):Separated G M C L R:=
  fun _ _ u w=>h _ _ (l _ u) (r _ w)
lemma Band.ends (cy:Cycle G.adj C) (h:Band G M C A (x,y)):
    ∃i j, i≠j∧A i∧A j∧OnSegment G M C x i∧OnSegment G M C x j:=by
  obtain ⟨i,j,P,mi,mj,p,sub,hit⟩:=h
  have ne:i≠j:=by
    intro eq;subst j
    rcases peel p with ⟨_,rfl⟩|⟨_,_,q,_,o,_⟩
    · exact False.elim hit
    exact o q.ends.2
  have cx:=(cy.inc (sub _ hit).1).1
  have go:∀{a b T}, Path G.adj a b T → (∀e, T.e e → P.e e) → 
      C.v b → OnSegment G M C b a:=by
    intro a b T t m cb
    have ca:C.v a:=by
      rcases peel t with ⟨rfl,_⟩|⟨c,V,q,_,_,rfl⟩
      · exact cb
      exact (cy.inc (sub (a,c) (m _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))).1).1
    exact seg_sym cy ⟨ca,cb,_,along t (fun f h=>(sub _ (m _ h)).1)
      (fun f mf h=>(sub _ (m _ h)).2 f mf (.inl ⟨rfl,rfl⟩))⟩
  obtain ⟨c,d,L,R,o,z,s,_,rfl⟩:=split_at_oriented p hit
  have left:=go z (fun _ m=>.inl m) cx
  have right:=go (revP (s)) (fun _ m=>.inr (.inl m)) (cy.inc (sub _ hit).1).2
  have xy:OnSegment G M C x y:=by
    have e:=sub _ hit
    have sep:Apart (point x).v (point y).v:=by
      intro k l m
      have eq:=(show k=x from l).symm.trans (show k=y from m)
      have adj:=cy_adj cy e.1
      exact G.ir y (eq ▸ adj)
    exact ⟨cx,(cy.inc e.1).2,_,(Path.one _).join (.one _)
      ⟨⟨cy_adj cy e.1,e.2⟩,e.1⟩ sep⟩
  have xd:=segment_chain cy (seg_sym cy xy) right
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,ne,mi,mj,left,xd⟩
  exact ⟨_,_,ne,mi,mj,xd,left⟩
lemma Band.excludes (cy:Cycle G.adj C) (h:Band G M C A (t,v))
    (sep:Separated G M C A B) (s:OnSegment G M C t x):¬B x:=by
  intro m
  obtain ⟨i,j,ne,l,r,p,q⟩:=h.ends cy
  exact ne ((sep _ _ l m (segment_chain cy p s)).trans
    (sep _ _ r m (segment_chain cy q s)).symm)
def Protect (G:Graph n) (M:Mat n) (C:Trc n) (A B:Reg n)
    (e:Edge n):=(e∈M∧C.e e)∨Band G M C A e∨Band G M C B e
noncomputable def locks (G:Graph n) (M:Mat n) (C:Trc n) (A B:Reg n):=
  (pairs n).filter (fun e=>decide (Protect G M C A B e))
lemma locked:f∈locks G M C A B↔Protect G M C A B f:=by
  simp [locks,all_pairs f.1 f.2]
lemma unlocked (s:Street M C (x,y)) (l:¬Band G M C A (x,y))
    (r:¬Band G M C B (x,y)):Free (locks G M C A B) x y:=by
  intro e m o
  rcases locked.mp m with h|h|h
  · exact s.2 e h.1 o
  · rcases o with ⟨p,q⟩|⟨p,q⟩
    · exact l ((Prod.ext p q:e=(x,y)) ▸ h)
    exact l ((show Band G M C A (y,x) from (Prod.ext p q:e=(y,x)) ▸ h).flip')
  rcases o with ⟨p,q⟩|⟨p,q⟩
  · exact r ((Prod.ext p q:e=(x,y)) ▸ h)
  exact r ((show Band G M C B (y,x) from (Prod.ext p q:e=(y,x)) ▸ h).flip')
lemma cut_zone (cy:Cycle G.adj C) (u:Path G.adj a t U) (w:Path G.adj v b W)
    (d:Apart U.v W.v) (intact:Intact G M C A (glue U W t v))
    (cross:Band G M C A (t,v)) (sep:Separated G M C A B)
    (lower:∀i, D i → A i) (none:∀i, Zone M C U t i → ¬D i)
    (z:Zone M C U t x):
    ∃L, Path G.adj a x L∧(∀i, L.v i → U.v i)∧
      ∀e, Protect G M C D B e → (glue U W t v).e e → L.e e∨W.e e:=by
  have free:∀i j, Zone M C U t i → Street M C (i,j) → 
      Free (locks G M C D B) i j:=by
    intro i j zi st
    apply unlocked st
    · intro h
      obtain ⟨k,m,l⟩:=band_end u w d (A:=D) (fun e o=>intact e (o.mono lower)) h zi
      exact none k m l
    intro h
    have ct:=(cy.inc cross.street.1).1
    obtain ⟨l,_,_,ml,_,s,_⟩:=h.ends cy
    exact cross.excludes cy sep (segment_chain cy (seg_sym cy (zi.seg cy ct)) s) ml
  have reach:WalkIn (locks G M C D B) U t x:=by
    intro S ht step
    exact (z (fun i=>Zone M C U t i∧S i) ⟨root,ht⟩
      (fun i j m e s=>⟨m.1.step e s,step _ _ m.2 e (free _ _ m.1 s)⟩)).2
  obtain ⟨L,l,sub,k⟩:=trim_free (revP u) reach
  refine ⟨_,revP l,sub,?_⟩
  intro e p edge
  rcases (show U.e e∨W.e e∨Same e t v from edge) with h|h|h
  · exact .inl (k _ (locked.mpr p) h)
  · exact .inr h
  exact (free _ _ root cross.street e (locked.mpr p) h).elim
end LW.HopOne
namespace LW.HopOne
variable {n:Nat} {a b i j v t z:V n} {P Q U W:Trc n}
  {A B D:Reg n} {k m l:Nat}
structure Board (n:Nat) where
  G:Graph n
  M:Mat n
  C:Trc n
  ban:Reg n
  cy:Cycle G.adj C
  off:Apart C.v ban
namespace Board
variable (H:Board n)
def Out (z:V n):=¬H.C.v z∧¬H.ban z
def dead:Graph n where
  adj i j:=H.G.adj i j∧H.Out i∧H.Out j
  sym:=fun h=>⟨H.G.sym h.1,h.2.2,h.2.1⟩
  ir:=fun i h=>H.G.ir i h.1
def Touch (z a:V n):=
  H.Out z∧∃i Q, Path H.dead.adj z i Q∧H.G.adj i a
def Jump (a b:V n):=H.G.adj a b∨∃z, H.Touch z a∧H.Touch z b
def mid (A:Reg n):=Inner H.G H.M H.C A
def layer (A:Reg n):Nat → Reg n
  | 0=>A
  | k+1=>fun a=>layer A k a∨H.C.v a∧∃v, H.mid (layer A k) v∧H.Jump a v
def prev (A:Reg n):Nat → Reg n
  | 0=>fun _=>False
  | k+1=>H.layer A k
def Exact (A:Reg n) (k:Nat) (a:V n):=
  H.layer A k a∧¬H.prev A k a
def Safe (A B:Reg n) (z:V n):=
  ¬H.ban z∧∀v, H.Touch z v → ¬H.mid A v∧¬H.mid B v
def Sound (A B:Reg n) (P:Trc n):=
  (∀f, Protect H.G H.M H.C A B f → P.e f)∧(∀z, P.v z → H.Safe A B z)
variable {H}
lemma layer_mono (le:k ≤ l) (h:H.layer A k a):H.layer A l a:=by
  induction le with
  | refl=>exact h
  | step _ ih=>exact .inl ih
lemma prev_layer (h:H.prev A k a):H.layer A k a:=by
  cases k with
  | zero=>exact False.elim h
  | succ=>exact .inl h
lemma find_min (ex:∃a, D a∧H.layer A k a):
    ∃a l, D a∧l ≤ k∧H.Exact A l a∧∀i, D i → ¬H.prev A l i:=by
  induction k with
  | zero=>
    obtain ⟨a,d,m⟩:=ex
    exact ⟨a,0,d,by omega,⟨m,fun e=>e⟩,fun _ _ e=>e⟩
  | succ k ih=>
    by_cases e:∃a, D a∧H.layer A k a
    · obtain ⟨a,l,h,u,m,n⟩:=ih e
      exact ⟨a,l,h,by omega,m,n⟩
    obtain ⟨a,d,m⟩:=ex
    exact ⟨a,k+1,d,by omega,⟨m,fun t=>e ⟨_,d,t⟩⟩,fun _ h t=>e ⟨_,h,t⟩⟩
lemma layer_cyc (start:∀z, A z → H.C.v z) (m:H.layer A k a):H.C.v a:=by
  induction k with
  | zero=>exact start _ m
  | succ _ ih=>exact Or.elim m ih And.left
lemma mid_cyc (m:H.mid A a):H.C.v a:=by
  obtain ⟨_,_,_,l,_⟩:=m
  exact (H.cy.inc l.street.1).1
lemma mid_mono (h:H.mid A a) (s:∀i, A i → B i):H.mid B a:=
  Inner.mono h s
lemma Sound.swap (h:H.Sound A B P):H.Sound B A P:=
  ⟨fun f q=>h.1 f (Or.imp_right Or.symm q),
    fun i m=>⟨(h.2 i m).1,fun v t=>((h.2 i m).2 v t).symm⟩⟩
lemma Sound.down (h:H.Sound A B P) (l:∀i, D i → A i):H.Sound D B P:=
  ⟨fun f q=>h.1 f (Or.imp_right (Or.imp_left (fun e=>Band.mono e l)) q),
    fun i m=>⟨(h.2 i m).1,fun v t=>
      ⟨fun d=>((h.2 i m).2 v t).1 (mid_mono d l),((h.2 i m).2 v t).2⟩⟩⟩
lemma Sound.intact (h:H.Sound A B P):Intact H.G H.M H.C A P:=
  fun f p=>h.1 f (.inr (.inl p))
lemma touch_path (l:H.Touch z a) (r:H.Touch z b):
    ∃i j Q, Path H.G.adj i j Q∧H.G.adj a i∧H.G.adj j b∧
      ∀t, Q.v t → H.Touch t a∧H.Touch t b:=by
  obtain ⟨out,i,U,u,ia⟩:=l
  obtain ⟨_,j,W,w,jb⟩:=r
  obtain ⟨Q,q⟩:=path_chain (revP u) w
  have oi:=propagate (G:=H.dead) H.Out (fun _ _ e _=>e.2.2) u out
  refine ⟨_,_,_,q.mono (fun _ _ h=>h.1),H.G.sym ia,jb,?_⟩
  intro t mt
  obtain ⟨P,R,p,s,_⟩:=fork q mt
  have ot:=propagate (G:=H.dead) H.Out (fun _ _ e _=>e.2.2) p oi
  exact ⟨⟨ot,_,_,revP p,ia⟩,⟨ot,_,_,revP s,jb⟩⟩
lemma rotate (u:Path H.G.adj a t U) (w:Path H.G.adj v b W)
    (dis:Apart U.v W.v) (jump:H.Jump a v)
    (good:∀i, H.Touch i a → H.Touch i v → ¬U.v i∧¬W.v i∧H.Safe A B i):
    ∃T, Path H.G.adj t b T∧(∀f, U.e f∨W.e f → T.e f)∧
      ∀i, T.v i → U.v i∨W.v i∨H.Safe A B i:=by
  rcases jump with e|⟨z,l,r⟩
  · exact ⟨_,(revP u).join w e dis,
      fun f m=>Or.imp_right Or.inl m,fun i m=>Or.imp_right Or.inl m⟩
  obtain ⟨i,j,Q,q,ai,jv,touch⟩:=touch_path l r
  have ok:=fun y m=>good y (touch y m).1 (touch y m).2
  have uq:Apart U.v Q.v:=fun y m h=>(ok y h).1 m
  have d:Apart (glue U Q a i).v W.v:=
    fun y h m=>Or.elim h (fun t=>dis y t m) (fun t=>(ok y t).2.1 m)
  refine ⟨_,((revP u).join q ai uq).join w jv d,fun _ m=>Or.imp Or.inl Or.inl m,?_⟩
  intro y h
  exact Or.elim h (fun m=>Or.elim m Or.inl (fun k=>.inr (.inr (ok y k).2.2)))
    (fun m=>.inr (.inl m))
end Board
end LW.HopOne
namespace LW.HopOne.Board
variable {n:Nat} {H:Board n} {a b v:V n} {P:Trc n} {A B:Reg n} {k m:Nat}
lemma promote (ca:H.C.v a) (z:H.Jump a v) (u:H.mid (H.prev A k) v):
    H.layer A k a:=by
  cases k with
  | zero=>
    obtain ⟨_,_,_,l,_⟩:=u
    obtain ⟨_,_,_,h,_⟩:=l
    exact False.elim h
  | succ k=>exact .inr ⟨ca,v,u,z⟩
lemma lower_end (p:Path H.G.adj a b P) (ma:H.Exact A (k+1) a)
    (sep:Separated H.G H.M H.C (H.layer A k) (H.layer B m))
    (sound:H.Sound (H.layer A k) (H.prev B m) P):
    ∃t l T, l ≤ k∧H.Exact A l t∧Path H.G.adj t b T∧H.Sound (H.prev A l) (H.prev B m) T:=by
  obtain ⟨ca,v,hv,jump⟩:=Or.resolve_left ma.1 ma.2
  have hit:P.v v:=by
    obtain ⟨_,_,_,h,_⟩:=hv
    exact (p.inc (sound.intact _ h)).1
  have va:v≠a:=fun eq=>Inner.not_end p sound.intact (eq ▸ hv)
  obtain ⟨z,W,U,r,u,_,dis,eq⟩:=Fan.split_vertex (revP p) hit va
  rw [glue_rev] at eq
  subst P
  have w:=revP r
  have q:=revP u
  have cross:=Inner.cross q w dis.symm sound.intact hv
  have witnesses:=band_end q w dis.symm sound.intact cross root
  obtain ⟨t,l,zt,le,mt,minimal⟩:=find_min witnesses
  have sub:∀i, H.prev A l i → H.layer A k i:=fun _ h=>layer_mono le (prev_layer h)
  have sep':=sep.sub (fun _ h=>h) (fun _ h=>prev_layer h)
  obtain ⟨L,lp,ls,keep⟩:=cut_zone H.cy q w dis.symm sound.intact cross sep' sub minimal zt
  have safe:∀i, H.Touch i a → H.Touch i v → 
      ¬L.v i∧¬W.v i∧H.Safe (H.prev A l) (H.prev B m) i:=by
    intro i ia iv
    have off:¬(glue U W z v).v i:=fun e=>((sound.2 i e).2 v iv).1 hv
    refine ⟨fun h=>off (.inl (ls i h)),fun h=>off (.inr h),ia.1.2,?_⟩
    intro j ij
    constructor
    · intro mid
      have early:H.layer A l a:=promote ca (.inr ⟨i,ia,ij⟩) mid
      exact ma.2 (layer_mono le early)
    intro mid
    have opposite:H.layer B m v:=promote (mid_cyc hv) (.inr ⟨i,iv,ij⟩) mid
    have cv:=(H.cy.inc cross.street.1).2
    exact cross.flip'.excludes H.cy sep (segment_self cv) opposite
  obtain ⟨T,path,carry,s⟩:=rotate lp w (fun i m u=>dis _ u (ls i m)) jump safe
  have down:=sound.down sub
  refine ⟨_,_,_,le,mt,path,fun e m=>carry e (keep e m (down.1 e m)),?_⟩
  intro i h
  rcases s i h with t|t|t
  · exact down.2 i (.inl (ls i t))
  · exact down.2 i (.inr t)
  exact t
def PathFound (H:Board n) (A B:Reg n):=
  ∃a b P, A a∧B b∧Path H.G.adj a b P∧Apart P.v H.ban∧
    ∀i∈H.M, H.C.e i → P.e i
lemma PathFound.swap (h:H.PathFound A B):H.PathFound B A:=by
  obtain ⟨a,b,P,l,r,p,d,c⟩:=h
  exact ⟨_,_,_,r,l,revP p,d,c⟩
lemma descend (p:Path H.G.adj a b P) (ma:H.Exact A k a) (mb:H.Exact B m b)
    (l:Separated H.G H.M H.C (H.prev A k) (H.layer B m))
    (r:Separated H.G H.M H.C (H.layer A k) (H.prev B m))
    (sound:H.Sound (H.prev A k) (H.prev B m) P):H.PathFound A B:=by
  induction fuel:k+m using Nat.strongRecOn generalizing k m A B a b P with
  | ind z ih=>
  cases k with
  | succ k=>
    obtain ⟨t,j,T,le,mt,q,s⟩:=lower_end p ma l sound
    exact ih (j+m) (by omega) q mt mb
      (l.sub (fun _ h=>layer_mono le (prev_layer h)) (fun _ h=>h))
      (r.sub (fun _ h=>layer_mono (by omega:j ≤ k+1) h) (fun _ h=>h)) s rfl
  | zero=>
    cases m with
    | zero=>
      exact ⟨_,_,_,ma.1,mb.1,p,fun i h=>(sound.2 i h).1,
        fun i mi e=>sound.1 i (.inl ⟨mi,e⟩)⟩
    | succ m=>
      obtain ⟨t,j,T,le,mt,q,s⟩:=lower_end (revP p) mb (r.sym H.cy) sound.swap
      exact PathFound.swap (ih (j+0) (by omega) q mt ma
        ((r.sym H.cy).sub (fun _ h=>layer_mono le (prev_layer h)) (fun _ h=>h))
        ((l.sym H.cy).sub (fun _ h=>layer_mono (by omega:j ≤ m+1) h) (fun _ h=>h)) s rfl)
end LW.HopOne.Board
namespace LW.HopOne.Board
variable {n:Nat} {H:Board n} {a b v:V n} {P:Trc n} {A B:Reg n} {k m:Nat}
lemma initial_arc (ma:H.Exact A k a) (mb:H.Exact B m b)
    (l:Separated H.G H.M H.C (H.prev A k) (H.layer B m))
    (r:Separated H.G H.M H.C (H.layer A k) (H.prev B m))
    (seg:OnSegment H.G H.M H.C a b) (ne:a≠b)
    (nonempty:∃i∈H.M, H.C.e i):
    ∃T, Path H.G.adj a b T∧H.Sound (H.prev A k) (H.prev B m) T:=by
  let L:=locks H.G H.M H.C (H.prev A k) (H.prev B m)
  have step:∀i j, OnSegment H.G H.M H.C a i → Street H.M H.C (i,j) → 
      Free L i j:=by
    intro i j s t
    apply unlocked t
    · intro h
      exact h.excludes H.cy l (segment_chain H.cy s seg) mb.1
    intro h
    exact h.excludes H.cy (r.sym H.cy) (seg_sym H.cy s) ma.1
  have s':OnSegment H.G L H.C a b:=by
    obtain ⟨ca,cb,Q,q⟩:=seg
    refine ⟨ca,cb,Q,?_⟩
    have go:∀{i j D}, Path (fun x y=>Minus H.G H.M x y∧H.C.e (x,y)) i j D → 
        OnSegment H.G H.M H.C a i → 
        Path (fun x y=>Minus H.G L x y∧H.C.e (x,y)) i j D∧OnSegment H.G H.M H.C a j:=by
      intro i j D t
      induction t with
      | one=>exact fun h=>⟨.one _,h⟩
      | @join i x y j U W u w e d left right=>
        intro s
        obtain ⟨p,h⟩:=left s
        have xy:OnSegment H.G H.M H.C x y:=by
          have dis:Apart (point x).v (point y).v:=by
            intro z l r
            have eq:=(show z=x from l).symm.trans (show z=y from r)
            exact d _ (eq ▸ u.ends.2) w.ends.1
          exact ⟨h.2.1,(H.cy.inc e.2).2,_,(Path.one x).join (.one y) e dis⟩
        obtain ⟨t,b⟩:=right (segment_chain H.cy (seg_sym H.cy h) xy)
        exact ⟨p.join t ⟨⟨e.1.1,step x y h ⟨e.2,e.1.2⟩⟩,e.2⟩ d,b⟩
    exact (go q (segment_self ca)).1
  obtain ⟨i,mi,hit⟩:=nonempty
  have guard:i∈L:=locked.mpr (.inl ⟨mi,hit⟩)
  obtain ⟨T,t,sub,cover⟩:=complement_segment H.cy hit guard s' ne.symm
  refine ⟨_,revP t,?_,?_⟩
  · intro e h
    apply cover _ (locked.mpr h)
    rcases h with h|h|h
    · exact h.2
    · exact h.street.1
    exact h.street.1
  intro z m
  exact ⟨H.off _ (sub _ m),fun _ t=>(t.1.1 (sub _ m)).elim⟩
lemma hopping (no:¬H.PathFound A B) (nonempty:∃i∈H.M, H.C.e i) (k m:Nat):
    Separated H.G H.M H.C (H.layer A k) (H.layer B m):=by
  induction fuel:k+m using Nat.strongRecOn generalizing k m with
  | ind z ih=>
  have l:Separated H.G H.M H.C (H.prev A k) (H.layer B m):=by
    cases k with
    | zero=>exact fun _ _ h=>False.elim h
    | succ k=>exact ih (k+m) (by omega) k m rfl
  have r:Separated H.G H.M H.C (H.layer A k) (H.prev B m):=by
    cases m with
    | zero=>exact fun _ _ _ h=>False.elim h
    | succ m=>exact ih (k+m) (by omega) k m rfl
  intro a b ma mb seg
  apply Classical.byContradiction
  intro ne
  have ea:H.Exact A k a:=⟨ma,fun h=>ne (l _ _ h mb seg)⟩
  have eb:H.Exact B m b:=⟨mb,fun h=>ne (r _ _ ma h seg)⟩
  obtain ⟨T,p,s⟩:=initial_arc ea eb l r seg ne nonempty
  exact no (descend p ea eb l r s)
def reach (H:Board n) (A:Reg n) (v:V n):=∃i, H.layer A i v
lemma separation (no:¬H.PathFound A B) (nonempty:∃i∈H.M, H.C.e i):
    Separated H.G H.M H.C (H.reach A) (H.reach B):=by
  rintro a b ⟨k,ma⟩ ⟨m,mb⟩
  exact hopping no nonempty k m a b ma mb
end LW.HopOne.Board
namespace LW.Block
open Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q:Trc n}
  {a b x y z i j:V n} {D E:Reg n} {f:Edge n}
noncomputable def enum (D:Reg n):=(List.finRange n).filter (fun i=>decide (D i))
@[simp] theorem mem:x∈enum D↔D x:=by simp [enum,inRange x]
lemma nd (D:Reg n):(enum D).Nodup:=List.Pairwise.filter _ (Fan.fin_nd n)
lemma length_le {L R:List (V n)} (d:L.Nodup) (s:∀i∈L, i∈R):L.length ≤ R.length:=by
  obtain ⟨_,h,_⟩:=Fan.remove_all _ _ d s;omega
def Join (G:Graph n) (D:Reg n) (f:Edge n) (x y:V n):=
  ∃P, Path G.adj x y P∧(∀i, P.v i → D i)∧P.e f
lemma Join.symm (h:Join G D f x y):Join G D f y x:=by
  obtain ⟨_,p,d,e⟩:=h;exact ⟨_,revP p,d,e⟩
structure Core (G:Graph n) (C:Trc n) (f:Edge n) (D:Reg n):Prop where
  off:Apart D C.v
  left:D f.1
  right:D f.2
  join:∀x y, D x → D y → x≠y → Join G D f x y
def MaxCore (G:Graph n) (C:Trc n) (f:Edge n) (D:Reg n):=
  Core G C f D∧∀E, Core G C f E → (∀i, D i → E i) → ∀i, E i → D i
lemma maximal (adj:G.adj f.1 f.2) (l:¬C.v f.1) (r:¬C.v f.2):
    ∃D, MaxCore G C f D:=by
  have ex:Core G C f (EndOf f):=by
    refine ⟨fun _ m h=>m.elim (fun e=>l (e ▸ h)) (fun e=>r (e ▸ h)),.inl rfl,.inr rfl,?_⟩
    intro x y a b ne
    have dis:Apart (point x).v (point y).v:=
      fun i e h=>ne ((show i=x from e).symm.trans (show i=y from h))
    have o:Same f x y:=by
      rcases a with i|i <;> rcases b with j|j
      · exact (ne (i.trans j.symm)).elim
      · exact .inl ⟨i.symm,j.symm⟩
      · exact .inr ⟨j.symm,i.symm⟩
      exact (ne (i.trans j.symm)).elim
    have xy:G.adj x y:=by
      rcases o with ⟨i,j⟩|⟨i,j⟩ <;> rw [i,j] at adj
      · exact adj
      exact G.sym adj
    exact ⟨_,(Path.one _).join (.one _) xy dis,fun i h=>Or.elim h
      (fun e=>(show i=x from e).symm ▸ a) (fun e=>(show i=y from e).symm ▸ b),.inr (.inr o)⟩
  obtain ⟨D,d,top⟩:=attain (Core G C f) (fun D=>(enum D).length) n
    (fun D _=>by simpa [enum] using List.length_filter_le (fun i=>decide (D i)) (List.finRange n))
    ⟨_,ex⟩
  refine ⟨_,d,?_⟩
  intro E e inc i hi
  apply Classical.byContradiction
  intro no
  have s:∀j∈i::enum D, j∈enum E:=by
    intro j m
    rw [mem]
    rcases List.mem_cons.mp m with rfl|m
    · exact hi
    exact inc _ (mem.mp m)
  have le:=length_le (List.nodup_cons.mpr ⟨fun h=>no (mem.mp h),nd D⟩) s
  have:=top E e
  simp only [List.length_cons] at le
  omega
lemma spread (p:Path G.adj a b P) (mx:P.v x) (my':P.v y) (ne:x≠y):
    ∃i j U W, ((i=a∧j=b)∨(i=b∧j=a))∧Path G.adj x i U∧Path G.adj y j W∧
      Apart U.v W.v∧(∀z, U.v z∨W.v z → P.v z):=by
  have go:∀{a b P}, Path G.adj a b P → P.v x → P.v y → x≠b → 
      ∃i j U W, ((i=a∧j=b)∨(i=b∧j=a))∧Path G.adj x i U∧Path G.adj y j W∧
      Apart U.v W.v∧(∀z, U.v z∨W.v z → P.v z):=by
    intro a b P p hx hy xb
    obtain ⟨c,U,W,u,w,e,d,rfl⟩:=Fan.split_vertex p hx xb
    rcases (show U.v y∨W.v y from hy) with m|m
    · obtain ⟨z,L,T,l,t,j,s,rfl⟩:=Fan.split_vertex u m ne.symm
      have dis:Apart T.v W.v:=fun i h=>d _ (.inr h)
      refine ⟨_,_,_,_,.inr ⟨rfl,rfl⟩,(Path.one x).join w e
        (fun i eq h=>dis _ ((show i=x from eq).symm ▸ t.ends.2) h),revP l,?_,?_⟩
      · intro i h k
        exact Or.elim h (fun eq=>s i k ((show i=x from eq).symm ▸ t.ends.2))
          (d i (.inl k))
      intro i h
      exact h.elim (fun m=>Or.imp_left (fun eq=>Or.inr
        ((show i=x from eq).symm ▸ t.ends.2)) m) (fun k=>.inl (.inl k))
    obtain ⟨_,_,_,t,_,sub,_⟩:=fork w m
    exact ⟨_,_,_,_,.inl ⟨rfl,rfl⟩,revP u,revP t,
      fun i h k=>d _ h (sub _ k),fun i h=>h.imp_right (sub _)⟩
  by_cases xb:x=b
  · have xa:x≠a:=by
      intro xa
      subst b;subst a
      rcases peel p with ⟨_,rfl⟩|⟨_,_,t,_,off,_⟩
      · exact ne (show y=x from my').symm
      exact off t.ends.2
    obtain ⟨i,j,U,W,o,u,w,d,s⟩:=go (revP p) mx my' xa
    exact ⟨_,_,_,_,o.symm,u,w,d,s⟩
  exact go p mx my' xb
lemma ear (h:MaxCore G C f D) (da:D a) (db:D b) (ne:a≠b)
    (ax:G.adj a x) (yb:G.adj y b) (p:Path G.adj x y P)
    (off:Apart P.v D) (avoid:Apart P.v C.v):False:=by
  let E:Reg n:=fun i=>D i∨P.v i
  have one:∀i j, P.v i → D j → Join G E f i j:=by
    intro i j mi dj
    obtain ⟨U,W,u,w,l,r,_⟩:=fork p mi
    have go:∀{t z Q}, D t → t≠j → Path G.adj z i Q → G.adj z t → 
        (∀v, Q.v v → P.v v) → Join G E f i j:=by
      intro t z Q dt tj q e sub
      obtain ⟨T,t,s,k⟩:=h.1.join _ _ dt dj tj
      exact ⟨_,(revP q).join t e (fun v m g=>off _ (sub _ m) (s _ g)),
        fun v m=>Or.elim m (fun a=>.inr (sub _ a)) (fun a=>.inl (s _ a)),.inr (.inl k)⟩
    by_cases eq:a=j
    · exact go db (fun m=>ne (eq.trans m.symm)) w yb r
    exact go da eq u (G.sym ax) l
  have ext:Core G C f E:=by
    refine ⟨fun i m=>Or.elim m (h.1.off i) (avoid i),.inl h.1.left,.inl h.1.right,?_⟩
    intro i j m l ij
    rcases m with m|m <;> rcases l with l|l
    · obtain ⟨_,q,s,k⟩:=h.1.join i j m l ij
      exact ⟨_,q,fun _ e=>.inl (s _ e),k⟩
    · exact (one j i l m).symm
    · exact one i j m l
    obtain ⟨c,d,U,W,o,u,w,sep,sub⟩:=spread p m l ij
    obtain ⟨r,s,dr,ds,rs,cr,sd⟩:∃r s, D r∧D s∧r≠s∧G.adj c r∧G.adj s d:=by
      rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨_,_,da,db,ne,G.sym ax,G.sym yb⟩
      exact ⟨_,_,db,da,ne.symm,yb,ax⟩
    obtain ⟨T,q,su,k⟩:=h.1.join _ _ dr ds rs
    have a₁:Apart U.v T.v:=fun z g e=>off _ (sub _ (.inl g)) (su _ e)
    have a₂:Apart (glue U T c r).v W.v:=fun z g e=>
      Or.elim g (fun v=>sep _ v e) (fun v=>off _ (sub _ (.inr e)) (su _ v))
    refine ⟨_,(u.join q cr a₁).join (revP w) sd a₂,?_,.inl (.inr (.inl k))⟩
    intro z g
    exact Or.elim g (fun m=>Or.elim m (fun v=>.inr (sub _ (.inl v)))
      (fun v=>.inl (su _ v))) (fun v=>.inr (sub _ (.inr v)))
  exact off _ p.ends.1 (h.2 E ext (fun _ m=>.inl m) _ (.inr p.ends.1))
end LW.Block
namespace LW.HopOne.Board
variable {n:Nat} {H:Board n} {a z b:V n} {A:Reg n}
lemma touch_near (out:H.Out z) (e:H.G.adj z a):H.Touch z a:=
  ⟨out,z,_,.one _,e⟩
lemma touch_extend (t:H.Touch z a) (o:H.Out b) (e:H.G.adj b z):
    H.Touch b a:=by
  obtain ⟨m,i,Q,q,adj⟩:=t
  have bz:H.dead.adj b z:=⟨e,o,m⟩
  have dis:Apart (point b).v (point z).v:=by
    intro i l r
    exact H.dead.ir z (((show i=b from l).symm.trans (show i=z from r)) ▸ bz)
  obtain ⟨_,p⟩:=path_chain ((Path.one _).join (.one _) bz dis) q
  exact ⟨o,_,_,p,adj⟩
lemma touch_arm (h:H.Touch z a) (e:H.G.adj b z):
    Arm H.G (fun i=>H.Touch i a) b a:=by
  obtain ⟨out,i,Q,q,adj⟩:=h
  refine .via e (q.mono (fun _ _ m=>m.1)) adj ?_
  intro v m
  obtain ⟨_,_,l,r,_⟩:=fork q m
  exact ⟨propagate (G:=H.dead) H.Out (fun _ _ h _=>h.2.2) l out,_,_,revP r,adj⟩
lemma closed (ca:H.C.v a) (j:H.Jump a b) (m:H.mid (H.reach A) b):
    H.reach A a:=by
  have band:∀e, Band H.G H.M H.C (H.reach A) e → ∃k, Band H.G H.M H.C (H.layer A k) e:=by
    rintro e ⟨i,t,P,⟨k,l⟩,⟨w,r⟩,p,s,h⟩
    exact ⟨k+w,_,_,_,layer_mono (Nat.le_add_right k w) l,layer_mono (Nat.le_add_left w k) r,p,s,h⟩
  obtain ⟨i,t,ne,l,r⟩:=m
  obtain ⟨u,x⟩:=band _ l
  obtain ⟨w,y⟩:=band _ r
  have z:H.mid (H.layer A (u+w)) b:=
    ⟨_,_,ne,x.mono (fun _=>layer_mono (Nat.le_add_right u w)),
      y.mono (fun _=>layer_mono (Nat.le_add_left w u))⟩
  exact ⟨u+w+1,.inr ⟨ca,b,z,j⟩⟩
end LW.HopOne.Board
namespace LW.Block
open HopOne
variable {n:Nat} {G:Graph n} {M:Mat n} {C:Trc n} {D:Reg n}
  {a b x y z:V n} {f:Edge n}
structure Scene (n:Nat) where
  G:Graph n
  M:Mat n
  C:Trc n
  f:Edge n
  D:Reg n
  h:Hyp G M
  k:3 ≤ M.length
  mx:Maximal G M
  best:Best G M C
  mf:f∈M
  o:Omits G M f C
  core:MaxCore G C f D
namespace Scene
variable (S:Scene n)
def aux:Board n:=⟨S.G,S.M,S.C,S.D,S.o.1,S.core.1.off.symm⟩
def wing (a:V n):=fun z=>S.aux.Touch z a
def whole:=fun z=>S.D z∨∃a, S.D a∧S.wing a z
def board:Board n:=
  ⟨S.G,S.M,S.C,S.whole,S.o.1,fun z h q=>q.elim (S.core.1.off.symm _ h)
    (fun m=>by obtain ⟨_,_,w⟩:=m;exact w.1.1 h)⟩
def seed (a:V n):=fun i=>S.C.v i∧(S.G.adj a i∨∃z, S.wing a z∧S.G.adj z i)
def marks (a:V n):=S.board.reach (S.seed a)
def inside (a:V n):=S.board.mid (S.marks a)
def rim (a:V n):=fun i=>S.marks a i∧¬S.inside a i
def area (a:V n):=fun i=>S.wing a i∨S.inside a i∨∃z, S.inside a z∧S.board.Touch i z
lemma one:score S.C S.M + 1=S.M.length:=
  one_missing_score (matching_nd S.h.mat) S.mf S.o.2.2.1
    (fun i m d=>Classical.byContradiction (fun no=>d (S.o.2.2.2 i m no)))
lemma hit:∃i∈S.M, S.C.e i:=by
  apply Classical.byContradiction
  intro no
  have sm:=only_one (f:=S.f) (C:=S.C) (matching_nd S.h.mat)
    (fun i mi ci=>(no ⟨i,mi,ci⟩).elim)
  have:=S.k
  have:=S.one
  omega
variable {S}
lemma distinct (da:S.D a) (db:S.D b) (ne:a≠b):
    Apart (S.wing a) (S.wing b):=by
  intro i h k
  obtain ⟨u,v,P,p,au,vb,t⟩:=Board.touch_path h k
  exact ear S.core da db ne au vb p (fun _ m=>(t _ m).1.1.2) (fun _ m=>(t _ m).1.1.1)
lemma arm (h:S.seed a x):Arm S.G (S.wing a) x a:=by
  rcases h.2 with e|⟨z,m,e⟩
  · exact .direct (S.G.sym e)
  exact Board.touch_arm m (S.G.sym e)
lemma no_path (da:S.D a) (db:S.D b) (ne:a≠b):
    ¬S.board.PathFound (S.seed a) (S.seed b):=by
  rintro ⟨x,y,Q,s,t,q,off,cov⟩
  obtain ⟨T,p,sub,hit⟩:=S.core.1.join _ _ da db ne
  obtain ⟨i,j,P,l,w,xi,jy,e⟩:=glue_block (W:=S.whole) (arm s) (arm t) p hit
    (distinct da db ne) (fun _ h k=>h.1.2 (sub _ k)) (fun _ h k=>h.1.2 (sub _ k))
    (by
      intro z m
      rcases m with h|h|h
      · exact .inr ⟨a,da,h⟩
      · exact .inr ⟨b,db,h⟩
      exact .inl (sub _ h))
  have dis:Apart Q.v P.v:=fun i h m=>off i h (w i m)
  have ij:i≠j:=by
    intro eq;subst j
    rcases peel l with ⟨_,rfl⟩|⟨_,_,r,_,no,_⟩
    · exact False.elim e
    exact no r.ends.2
  apply S.mx.1
  refine ⟨_,⟨_,_,_,q.join (revP l) (S.G.sym jy) dis,S.G.sym xi,?_,rfl⟩,?_⟩
  · have:=q.size_pos
    have:=l.size_two ij
    simp only [glue];omega
  intro g m
  by_cases u:S.C.e g
  · exact .inl (.inl (cov g m u))
  exact .inl (.inr (.inl ((S.o.2.2.2 g m u).symm ▸ e)))
lemma separate (da:S.D a) (db:S.D b) (ne:a≠b):
    Separated S.G S.M S.C (S.marks a) (S.marks b):=
  Board.separation (no_path da db ne) S.hit
lemma marked (m:S.marks a x):S.C.v x:=by
  obtain ⟨_,h⟩:=m
  exact Board.layer_cyc (fun _ m=>m.1) h
lemma init (m:S.seed a x):S.marks a x:=⟨0,m⟩
lemma exclude (da:S.D a) (db:S.D b) (i:S.inside a x) (m:S.marks b x):b=a:=by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,_,l,_⟩:=i
  exact l.excludes S.o.1 (separate da db (Ne.symm ne)) (segment_self (marked m)) m
end Scene
end LW.Block
namespace LW.Block.Scene
open HopOne
variable {n:Nat} {S:Scene n} {a b x y z:V n} {g:Edge n}
lemma not_core (m:S.area a x):¬S.D x:=by
  rcases m with w|i|⟨_,_,t⟩
  · exact w.1.2
  · exact fun d=>S.core.1.off _ d (Board.mid_cyc i)
  exact fun d=>t.1.2 (.inl d)
lemma disjoint:Apart (S.area a) (S.rim a):=by
  rintro i (w|u|⟨v,_,h⟩) ⟨m,t⟩
  · exact w.1.1 (marked m)
  · exact t u
  exact h.1.1 (marked m)
lemma free_mid (m:S.inside a x) (e:S.C.e (x,y)):Free S.M x y:=by
  obtain ⟨i,j,ne,l,r⟩:=m
  obtain ⟨P,p,eq⟩:=openEdge S.o.1 e
  change Path S.G.adj x y P at p
  change S.C=close P x y at eq
  have prop:∀i, Street S.M S.C (x,i) → P.e (x,i)∨i=y:=by
    intro i h
    have hit:=h.1
    rw [eq] at hit
    rcases (show P.e (x,i)∨(x=x∧i=y)∨(x=y∧i=x) from hit) with h|h|h
    · exact .inl h
    · exact .inr h.2
    exact .inr (h.2.trans h.1)
  rcases prop _ l.street with h|h
  · rcases prop _ r.street with t|t
    · exact (ne (path_unique p h t)).elim
    exact t ▸ r.street.2
  exact h ▸ l.street.2
lemma away (mg:g∈S.M):¬S.area a g.1∧¬S.area a g.2:=by
  by_cases e:S.C.e g
  · have inc:=S.o.1.inc e
    have aux:∀i j, S.C.v i → S.C.e (i,j) → Same g i j → ¬S.area a i:=by
      rintro i j m t o (w|u|⟨v,_,h⟩)
      · exact w.1.1 m
      · exact free_mid u t g mg o
      exact h.1.1 m
    exact ⟨aux _ _ inc.1 e (.inl ⟨rfl,rfl⟩),
      aux _ _ inc.2 (reverse_cycle S.o.1 (show S.C.e (g.1,g.2) from e)) (.inr ⟨rfl,rfl⟩)⟩
  have eq:=S.o.2.2.2 g mg e
  subst g
  exact ⟨fun m=>not_core m S.core.1.left,fun m=>not_core m S.core.1.right⟩
lemma classify (m:S.marks a x):S.rim a x∨S.area a x:=by
  by_cases u:S.inside a x
  · exact .inr (.inr (.inl u))
  exact .inl ⟨m,u⟩
lemma near (S:Scene n) (e:S.G.adj a y):S.D y∨S.rim a y∨S.area a y:=by
  by_cases d:S.D y
  · exact .inl d
  by_cases c:S.C.v y
  · exact .inr (classify (init ⟨c,.inl e⟩))
  exact .inr (.inr (.inl (Board.touch_near (H:=S.aux) ⟨c,d⟩ (S.G.sym e))))
lemma out_closed (o:S.board.Out x) (e:S.G.adj x y) (ny:¬S.C.v y):
    S.board.Out y:=by
  refine ⟨ny,?_⟩
  have dx:¬S.D x:=fun h=>o.2 (.inl h)
  rintro (d|⟨b,db,w⟩)
  · exact o.2 (.inr ⟨y,d,Board.touch_near (H:=S.aux) ⟨o.1,dx⟩ e⟩)
  exact o.2 (.inr ⟨b,db,Board.touch_extend w ⟨o.1,dx⟩ e⟩)
lemma loc (da:S.D a) (m:S.area a x) (e:S.G.adj x y):
    y=a∨S.rim a y∨S.area a y:=by
  rcases m with w|i|⟨z,i,t⟩
  · by_cases c:S.C.v y
    · exact .inr (classify (init ⟨c,.inr ⟨_,w,e⟩⟩))
    by_cases d:S.D y
    · left
      apply Classical.byContradiction
      intro ne
      exact distinct d da ne _ (Board.touch_near (H:=S.aux) w.1 e) w
    exact .inr (.inr (.inl (Board.touch_extend w ⟨c,d⟩ (S.G.sym e))))
  · have cx:S.C.v x:=Board.mid_cyc i
    by_cases cy:S.C.v y
    · exact .inr (classify (Board.closed (H:=S.board) cy (.inl (S.G.sym e)) i))
    by_cases h:S.whole y
    · rcases h with d|⟨b,db,u⟩
      · exact .inl (exclude da d i (init ⟨cx,.inl (S.G.sym e)⟩))
      have ba:=exclude da db i (init ⟨cx,.inr ⟨_,u,S.G.sym e⟩⟩)
      exact .inr (.inr (.inl (ba ▸ u)))
    exact .inr (.inr (.inr (.inr ⟨_,i,Board.touch_near ⟨cy,h⟩ (S.G.sym e)⟩)))
  by_cases cy:S.C.v y
  · exact .inr (classify (Board.closed (H:=S.board) cy
      (.inr ⟨x,Board.touch_near t.1 e,t⟩) i))
  exact .inr (.inr (.inr (.inr ⟨_,i,Board.touch_extend t (out_closed t.1 e cy) (S.G.sym e)⟩)))
lemma saturate (da:S.D a) (size:(enum (S.rim a)).length + 1 ≤ S.M.length):
    ∀i, S.area a i → ∀j, j=a∨S.rim a j∨S.area a j → i≠j → S.G.adj i j:=by
  have bd:Fan.Boundary S.G (S.area a) (a::enum (S.rim a)):=by
    constructor
    · intro i u m
      rcases List.mem_cons.mp u with rfl|l
      · exact not_core m da
      exact disjoint i m (mem.mp l)
    intro i m j e h
    simp only [List.mem_cons,mem]
    exact (loc da m e).imp_right (fun l=>l.resolve_right h)
  intro i m j e d
  apply Fan.saturation S.h S.mx (by simpa using size:(a::enum (S.rim a)).length ≤ S.M.length)
    bd (fun _ mg=>away mg) m _ d
  simp only [List.mem_cons,mem,or_assoc]
  exact e
end LW.Block.Scene
namespace LW.Block
variable {n:Nat} {G:Graph n} {M:Mat n} {f g:Edge n} {x a:V n}
lemma used_mem:x∈usedEnds f M↔∃i∈M, i≠f∧EndOf i x:=by
  simp only [usedEnds,List.mem_flatMap]
  apply exists_congr
  intro i
  by_cases h:i=f <;> simp [h,EndOf]
lemma used_nd (m:IsMatching G M) (f:Edge n):(usedEnds f M).Nodup:=by
  induction M with
  | nil=>simp [usedEnds]
  | cons e L ih=>
    obtain ⟨dis,d⟩:=List.pairwise_cons.mp m.2
    have t:=ih ⟨fun _ h=>m.1 _ (List.mem_cons_of_mem _ h),d⟩
    have eq:usedEnds f (e::L)=(if e=f then [] else [e.1,e.2]) ++ usedEnds f L:=rfl
    rw [eq]
    split
    · exact t
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons]
    have ne:e.1≠e.2:=by
      have adj:=m.1 e (by simp)
      intro eq;rw [eq] at adj;exact G.ir _ adj
    refine ⟨fun h=>?_,?_,t⟩
    · obtain ⟨i,mi,_,o⟩:=used_mem.mp (h.resolve_left ne)
      exact o.elim (dis i mi).1 (dis i mi).2.1
    intro h
    obtain ⟨i,mi,_,o⟩:=used_mem.mp h
    exact o.elim (dis i mi).2.2.1 (dis i mi).2.2.2
lemma used_len (d:M.Nodup) (mf:f∈M):
    (usedEnds f M).length + 2=2*M.length:=by
  have none:∀L:Mat n, f∉L → (usedEnds f L).length=2*L.length:=by
    intro L
    induction L with
    | nil=>simp [usedEnds]
    | cons e L ih=>
      intro h
      simp at h
      have z:=ih h.2
      have eq:usedEnds f (e::L)=(if e=f then [] else [e.1,e.2]) ++ usedEnds f L:=rfl
      rw [eq,if_neg (Ne.symm h.1)]
      simp only [List.length_append,List.length_cons,List.length_nil];omega
  induction M with
  | nil=>simp at mf
  | cons e L ih=>
    obtain ⟨n,d⟩:=List.nodup_cons.mp d
    have eq:usedEnds f (e::L)=(if e=f then [] else [e.1,e.2]) ++ usedEnds f L:=rfl
    rw [eq]
    by_cases t:e=f
    · subst e;simp [none L n];omega
    have:=ih d ((List.mem_cons.mp mf).resolve_left (Ne.symm t))
    rw [if_neg t];simp only [List.length_append,List.length_cons,List.length_nil];omega
namespace Scene
variable {S:Scene n}
lemma terminals (m:x∈usedEnds S.f S.M):
    S.C.v x∧∀a, ¬S.area a x:=by
  obtain ⟨i,mi,ne,o⟩:=used_mem.mp m
  have hit:S.C.e i:=Classical.byContradiction (fun no=>ne (S.o.2.2.2 _ mi no))
  have p:=S.o.1.inc hit
  rcases o with rfl|rfl
  · exact ⟨p.1,fun _=>(away mi).1⟩
  exact ⟨p.2,fun _=>(away mi).2⟩
lemma unused (S:Scene n) (L:List (V n)) (small:L.length < S.M.length):
    ∃x, S.C.v x∧(∀a, ¬S.area a x)∧x∉L:=by
  apply Classical.byContradiction
  intro no
  have len:=used_len (matching_nd S.h.mat) S.mf
  have le:=length_le (used_nd S.h.mat S.f) (R:=L) (by
    intro i m
    obtain ⟨v,t⟩:=terminals (S:=S) m
    exact Classical.byContradiction (fun h=>no ⟨_,v,t,h⟩))
  have:=S.k
  omega
lemma separator (S:Scene n) (L:List (V n)) (Y:Reg n) (start:Y x)
    (nx:x∉L) (inside:∀v, Y v → S.D v∨∃i, S.area i v)
    (closed:∀v w, Y v → S.G.adj v w → w∉L → Y w):S.M.length ≤ L.length:=by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨i,vi,off,free⟩:=S.unused L lt
  exact Nat.not_le_of_gt lt (frontier_bound S.h.conn
    ⟨Y,x,i,L,Nat.le_refl _,start,fun m=>(inside i m).elim (fun d=>S.core.1.off i d vi)
      (fun e=>by obtain ⟨a,h⟩:=e;exact off a h),nx,free,closed⟩)
lemma bound (da:S.D a) (B:List (V n)) (ndB:B.Nodup)
    (sub:∀y∈B, y∈enum S.D∧¬S.G.adj a y):
    score S.C S.M + 1 + B.length ≤ (enum (S.rim a)).length + (enum S.D).length:=by
  obtain ⟨L,len,_,keep⟩:=Fan.remove_all B (enum S.D) ndB (fun _ m=>(sub _ m).1)
  let J:=L.filter (· !=a)
  let Y:=fun i=>i=a∨S.area a i
  have na:a∉J ++ enum (S.rim a):=by
    have r:¬S.rim a a:=fun m=>S.core.1.off _ da (marked m.1)
    simp [J,r]
  have cut:=S.separator (J ++ enum (S.rim a)) Y (x:=a) (.inl rfl) na
    (fun i m=>m.elim (fun e=>.inl (e.symm ▸ da)) (fun e=>.inr ⟨_,e⟩)) (by
      intro i j m e t
      simp only [J,List.mem_append,List.mem_filter,bne_iff_ne,mem,not_or] at t
      rcases m with rfl|m
      · rcases S.near e with d|r|h
        · have k:=keep j (mem.mpr d) (fun b=>(sub _ b).2 e)
          exact .inl (Classical.byContradiction (fun h=>t.1 ⟨k,h⟩))
        · exact (t.2 r).elim
        exact .inr h
      exact (loc da m e).imp_right (fun h=>h.resolve_left t.2))
  have le:J.length ≤ L.length:=List.length_filter_le _ _
  rw [List.length_append] at cut
  have:=S.one
  omega
lemma area_bound (da:S.D a) (m:S.area a x):
    S.M.length ≤ (enum (S.rim a)).length+1:=by
  have nx:x∉a::enum (S.rim a):=by
    simp only [List.mem_cons,mem,not_or]
    exact ⟨fun e=>not_core m (e.symm ▸ da),disjoint _ m⟩
  exact S.separator _ _ m nx (fun _ h=>.inr ⟨_,h⟩) (by
    intro i j h e n
    simp only [List.mem_cons,mem,not_or] at n
    exact ((loc da h e).resolve_left n.1).resolve_left n.2)
lemma cover_core (S:Scene n) (L N:List (V n)) (small:L.length+N.length < S.M.length)
    (sub:∀i∈N, S.C.v i)
    (cover:∀a, S.D a → a∉L → ∀i, S.rim a i → i∈N):
    ∀a, S.D a → a∈L:=by
  intro a da
  apply Classical.byContradiction
  intro na
  let Y:=fun i=>∃t, S.D t∧t∉L∧(i=t∨S.area t i)
  have cut:=S.separator (L++N) Y (x:=a) ⟨_,da,na,.inl rfl⟩
    (fun m=>(List.mem_append.mp m).elim na (fun h=>S.core.1.off _ da (sub _ h)))
    (by
      rintro i ⟨t,d,_,m⟩
      exact m.elim (fun eq=>.inl (eq.symm ▸ d)) (fun m=>.inr ⟨_,m⟩)) (by
      rintro i j ⟨t,d,nt,m⟩ e no
      simp only [List.mem_append,not_or] at no
      have nr:¬S.rim t j:=fun h=>no.2 (cover _ d nt _ h)
      rcases m with rfl|m
      · rcases S.near e with v|v|v
        · exact ⟨_,v,no.1,.inl rfl⟩
        · exact (nr v).elim
        exact ⟨_,d,nt,.inr v⟩
      exact ⟨_,d,nt,(loc d m e).imp_right (fun h=>h.resolve_left nr)⟩)
  rw [List.length_append] at cut
  omega
end Scene
end LW.Block
namespace LW.Block
open HopOne Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q:Trc n}
  {a b c d x y:V n} {f:Edge n} {D:Reg n}
lemma perm_of_inclusion {L R:List (V n)} (h:L.Nodup)
    (sub:∀i∈L, i∈R) (len:R.length ≤ L.length):L.Perm R:=by
  induction L generalizing R with
  | nil=>
    have:R.length=0:=by simpa using len
    rw [List.eq_nil_of_length_eq_zero this]
  | cons i L ih=>
    obtain ⟨off,nd⟩:=List.nodup_cons.mp h
    have m:=sub _ (List.mem_cons_self ..)
    have p:=ih (R:=R.erase i) nd (by
      intro j mj
      exact (List.mem_erase_of_ne (show j≠i from fun e=>off (e ▸ mj))).mpr
        (sub _ (List.mem_cons_of_mem _ mj))) (by
      rw [List.length_erase_of_mem m];simp only [List.length_cons] at len;omega)
    exact (p.cons i).trans (List.perm_cons_erase m).symm
structure Row (G:Graph n) (M:Mat n) (C:Trc n) where
  a:V n
  b:V n
  P:Trc n
  p:Path G.adj a b P
  inside:∀i, P.v i → C.v i
  street:∀i, P.e i → Street M C i
def Row.ends (r:Row G M C):=(r.a,r.b)
def ends (L:List (Row G M C)):=pairsEnds (L.map Row.ends)
lemma ends_len (L:List (Row G M C)):(ends L).length=2*L.length:=by
  induction L with
  | nil=>simp [ends,pairsEnds]
  | cons r L ih=>
    change (r.a::r.b::ends L).length=_
    simp only [List.length_cons];omega
lemma ends_append (L K:List (Row G M C)):ends (L++K)=ends L ++ ends K:=by
  simp [ends,pairsEnds]
lemma score_cut (u:Path G.adj a b P) (w:Path G.adj c d Q) (off:Apart P.v Q.v)
    (mf:f∈M) (o:Same f b c):
    score P M + score Q M < score (glue P Q b c) M:=by
  have bound:∀L, score P L + score Q L ≤ score (glue P Q b c) L∧
      (f∈L → score P L + score Q L < score (glue P Q b c) L):=by
    intro L
    induction L with
    | nil=>simp [score]
    | cons e L ih=>
      have le:(if P.e e then 1 else 0) + (if Q.e e then 1 else 0) ≤ 
          if (glue P Q b c).e e then 1 else 0:=by
        by_cases m:P.e e
        · have t:¬Q.e e:=fun k=>off _ (u.inc m).1 (w.inc k).1
          simp [m,t,glue]
        by_cases t:Q.e e <;> simp [glue,m,t]
      simp only [score,List.mem_cons]
      refine ⟨by omega,?_⟩
      rintro (rfl|m)
      · have t:¬P.e f:=by
          intro m
          rcases o with ⟨_,r⟩|⟨r,_⟩
          · exact off _ (r ▸ (u.inc m).2) w.ends.1
          exact off _ (r ▸ (u.inc m).1) w.ends.1
        have s:¬Q.e f:=by
          intro m
          rcases o with ⟨l,_⟩|⟨_,l⟩
          · exact off _ u.ends.2 (l ▸ (w.inc m).1)
          exact off _ u.ends.2 (l ▸ (w.inc m).2)
        have e:(glue P Q b c).e f:=.inr (.inr o)
        rw [if_neg t,if_neg s,if_pos e];omega
      have:=ih.2 m;omega
  exact (bound M).2 mf
lemma path_rows (p:Path G.adj a b P) (sub:∀i, P.v i → C.v i)
    (edge:∀i, P.e i → C.e i):
    ∃L:List (Row G M C), L.length ≤ score P M+1∧(∀i, P.v i → ∃r∈L, r.P.v i)∧
      a∈ends L∧b∈ends L∧∀i∈M, P.e i → i.1∈ends L∧i.2∈ends L:=by
  induction fuel:P.size using Nat.strongRecOn generalizing P a b with
  | ind z ih=>
  by_cases hit:∃f∈M, P.e f
  · obtain ⟨f,mf,hf⟩:=hit
    obtain ⟨x,y,U,W,o,u,w,d,rfl⟩:=splitEdge p hf
    have:=u.size_pos
    have:=w.size_pos
    simp only [glue] at fuel
    obtain ⟨L,l,cl,al,xl,el⟩:=ih U.size (by omega) u (fun _ m=>sub _ (.inl m))
      (fun _ m=>edge _ (.inl m)) rfl
    obtain ⟨R,r,cr,yr,br,er⟩:=ih W.size (by omega) w (fun _ m=>sub _ (.inr m))
      (fun _ m=>edge _ (.inr (.inl m))) rfl
    refine ⟨L++R,?_,?_,?_⟩
    · have:=score_cut u w d mf o
      rw [List.length_append];omega
    · intro i m
      rcases (show U.v i∨W.v i from m) with m|m
      · obtain ⟨s,h,t⟩:=cl _ m
        exact ⟨_,List.mem_append.mpr (.inl h),t⟩
      obtain ⟨s,h,t⟩:=cr _ m
      exact ⟨_,List.mem_append.mpr (.inr h),t⟩
    simp only [ends_append,List.mem_append]
    refine ⟨.inl al,.inr br,?_⟩
    intro i mi e
    rcases (show U.e i∨W.e i∨Same i x y from e) with m|m|⟨s,t⟩|⟨s,t⟩
    · exact ⟨.inl (el _ mi m).1,.inl (el _ mi m).2⟩
    · exact ⟨.inr (er _ mi m).1,.inr (er _ mi m).2⟩
    · rw [s,t];exact ⟨.inl xl,.inr yr⟩
    rw [s,t];exact ⟨.inr yr,.inl xl⟩
  have no:∀i, P.e i → Street M C i:=by
    intro i e
    refine ⟨edge _ e,?_⟩
    intro f mf o
    apply hit
    rcases o with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨_,mf,(Prod.ext l r:f=i).symm ▸ e⟩
    refine ⟨f,mf,?_⟩
    rw [show f=(i.2,i.1) from Prod.ext l r]
    exact path_flip_edge p (show P.e (i.1,i.2) from e)
  let t:Row G M C:=⟨a,b,P,p,sub,no⟩
  exact ⟨[t],by simp,fun i m=>⟨t,by simp,m⟩,List.mem_cons_self ..,
    List.mem_cons_of_mem _ (List.mem_cons_self ..),fun _ m k=>(hit ⟨_,m,k⟩).elim⟩
lemma rows (S:Scene n):
    ∃L:List (Row S.G S.M S.C), L.length=score S.C S.M∧
      (∀i, S.C.v i → ∃r∈L, r.P.v i)∧(usedEnds S.f S.M).Perm (ends L):=by
  obtain ⟨g,mg,hit⟩:=S.hit
  obtain ⟨T,p,eq⟩:=openEdge S.o.1 hit
  have sz:3 ≤ T.size:=by
    have s:3 ≤ S.C.size:=by obtain ⟨_,_,_,_,_,l,e⟩:=S.o.1;rw [e];exact l
    rw [eq] at s;exact s
  have nt:¬T.e g:=by
    intro e
    rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,_,_,rfl⟩
    · contradiction
    have t:=path_unique p (show (glue (point g.1) Q g.1 z).e (g.1,g.2) from e)
      (y:=z) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    subst z
    rcases peel q with ⟨_,rfl⟩|⟨_,_,t,_,no,_⟩
    · simp [glue,point] at sz
    exact no t.ends.2
  have sub:∀i, T.e i → S.C.e i:=by rw [eq];exact fun _ h=>.inl h
  obtain ⟨le,strict⟩:=score_mono (M:=S.M) (fun i _=>sub i)
  have lt:score T S.M < score S.C S.M:=
    Nat.lt_of_le_of_ne le (fun e=>nt (strict e g mg hit))
  obtain ⟨L,l,c,a,b,k⟩:=path_rows p (C:=S.C) (by rw [eq];exact fun _ m=>m) sub
  have inc:∀i∈usedEnds S.f S.M, i∈ends L:=by
    intro i m
    obtain ⟨e,me,ne,h⟩:=used_mem.mp m
    have he:S.C.e e:=Classical.byContradiction (fun n=>ne (S.o.2.2.2 e me n))
    rw [eq] at he
    have both:e.1∈ends L∧e.2∈ends L:=by
      rcases (show T.e e∨Same e g.1 g.2 from he) with z|⟨u,v⟩|⟨u,v⟩
      · exact k _ me z
      · rw [u,v];exact ⟨a,b⟩
      rw [u,v];exact ⟨b,a⟩
    exact h.elim (fun t=>t.symm ▸ both.1) (fun t=>t.symm ▸ both.2)
  have:=used_len (matching_nd S.h.mat) S.mf
  have:=S.one
  have:=ends_len L
  have perm:=perm_of_inclusion (used_nd S.h.mat S.f) inc (by omega)
  have:=perm.length_eq
  exact ⟨L,by omega,fun i m=>c i (by rw [eq] at m;exact m),perm⟩
end LW.Block
namespace LW.Block
open HopOne Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q:Trc n}
  {a b x y:V n} {D:Reg n} {S:Scene n}
lemma start_restrict {R:Rel n} (p:Path R a b P) (vx:P.v x):
    ∃T, Path R a x T:=by
  have aux:∀{a b x} {P:Trc n}, Path R a b P → P.v x → 
      ∃T, Path R a x T∧∀i, T.v i → P.v i:=by
    intro a b x P p m
    induction p with
    | one=>
      have eq:x=_:=m
      subst x;exact ⟨_,.one _,fun _ h=>h⟩
    | join p q e d l r=>
      rcases (show _∨_ from m) with h|h
      · obtain ⟨_,u,s⟩:=l h
        exact ⟨_,u,fun _ m=>.inl (s _ m)⟩
      obtain ⟨_,u,s⟩:=r h
      exact ⟨_,p.join u e (fun i m h=>d i m (s _ h)),fun i m=>Or.imp_right (s i) m⟩
  obtain ⟨_,t,_⟩:=aux p vx
  exact ⟨_,t⟩
lemma Row.seg (r:Row G M C) (cy:Cycle G.adj C)
    (i:r.P.v x) (j:r.P.v y):OnSegment G M C x y:=by
  have p:=along (M:=M) r.p (fun _ e=>(r.street _ e).1)
    (fun f m h=>(r.street _ h).2 f m (.inl ⟨rfl,rfl⟩))
  exact segment_chain (x:=r.a) cy
    ⟨r.inside _ r.p.ends.1,r.inside _ i,start_restrict p i⟩
    ⟨r.inside _ r.p.ends.1,r.inside _ j,start_restrict p j⟩
lemma clip (p:Path G.adj a b P) (m:P.v x) (dx:D x):
    ∃i T, Path G.adj i b T∧D i∧T.v i∧
      (∀e, T.e e → P.e e)∧(∀z, T.v z → P.v z)∧
      (∀z, P.v z → D z → T.v z):=by
  induction fuel:P.size using Nat.strongRecOn generalizing P a with
  | ind k ih=>
  by_cases da:D a
  · exact ⟨_,_,p,da,p.ends.1,fun _ t=>t,fun _ t=>t,fun _ t _=>t⟩
  rcases peel p with ⟨_,rfl⟩|⟨c,T,t,_,_,rfl⟩
  · exact (da ((show x=a from m) ▸ dx)).elim
  have inc:∀z, (glue (point a) T a c).v z → D z → T.v z:=
    fun z h d=>Or.resolve_left h (fun e=>da ((show z=a from e) ▸ d))
  obtain ⟨i,W,w,d,v,l,s,u⟩:=ih T.size (by simp [glue,point] at fuel;omega) t (inc _ m dx) rfl
  exact ⟨_,_,w,d,v,fun e h=>.inr (.inl (l _ h)),fun z h=>.inr (s z h),
    fun z h dz=>u _ (inc z h dz) dz⟩
lemma internal (p:Path G.adj a b P) (hx:P.v x) (xa:x≠a) (xb:x≠b):
    ∃i j, i≠j∧P.e (x,i)∧P.e (x,j):=by
  obtain ⟨j,U,W,u,w,_,sep,rfl⟩:=Fan.split_vertex p hx xb
  rcases peel (revP u) with ⟨e,_⟩|⟨i,T,t,_,_,rfl⟩
  · exact (xa e).elim
  exact ⟨i,j,fun e=>sep _ (.inr t.ends.1) (e.symm ▸ w.ends.1),
    .inl (.inr (.inr (.inl ⟨rfl,rfl⟩))),.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
def Double (S:Scene n) (a:V n) (r:Row S.G S.M S.C):=
  ∃x y, x≠y∧r.P.v x∧r.P.v y∧S.rim a x∧S.rim a y
def Big (S:Scene n) (r:Row S.G S.M S.C):=∃a, S.D a∧Double S a r
lemma two_rims (r:Row S.G S.M S.C) (m:r.P.v x) (dx:S.rim a x):
    ∃i j, r.P.v i∧r.P.v j∧S.rim a i∧S.rim a j∧
      ∀z, r.P.v z → S.rim a z → z=i∨z=j:=by
  obtain ⟨i,T,t,hi,vi,e,u,s⟩:=clip r.p m dx
  obtain ⟨j,Q,q,hj,vj,l,w,d⟩:=clip (revP t) vi hi
  refine ⟨_,_,u _ vi,u _ (w _ vj),hi,hj,?_⟩
  intro z vz hz
  by_cases zi:z=i
  · exact .inl zi
  right
  apply Classical.byContradiction
  intro zj
  obtain ⟨b,c,ne,h,k⟩:=internal q (d _ (s _ vz hz) hz) zj zi
  have st:∀f, Q.e f → Street S.M S.C f:=fun f g=>r.street _ (e _ (l _ g))
  exact hz.2 ⟨b,c,ne,⟨_,_,_,hj.1,hi.1,q,st,h⟩,⟨_,_,_,hj.1,hi.1,q,st,k⟩⟩
lemma Double.unique {r:Row S.G S.M S.C} (d:Double S a r)
    (da:S.D a) (db:S.D b) (v:r.P.v x) (m:S.rim b x):b=a:=by
  obtain ⟨i,j,ne,l,u,t,w⟩:=d
  apply Classical.byContradiction
  intro h
  have sep:=Scene.separate da db (Ne.symm h)
  exact ne ((sep _ _ t.1 m.1 (r.seg S.o.1 l v)).trans (sep _ _ w.1 m.1 (r.seg S.o.1 u v)).symm)
lemma Double.twin {r:Row S.G S.M S.C} (d:Double S a r)
    (v:r.P.v x):Twin S.G S.M S.C (enum (S.rim a)) x:=by
  obtain ⟨i,j,ne,l,u,t,w⟩:=d
  exact ⟨i,mem.mpr t,j,mem.mpr w,ne,r.seg S.o.1 v l,r.seg S.o.1 v u⟩
lemma single_rim {r:Row S.G S.M S.C} (d:¬Big S r)
    (da:S.D a) (db:S.D b) (v:r.P.v x) (m:S.rim a x)
    (w:r.P.v y) (l:S.rim b y):x=y:=by
  by_cases e:a=b
  · subst b
    exact Classical.byContradiction (fun ne=>d ⟨_,da,_,_,ne,v,w,m,l⟩)
  exact Scene.separate da db e _ _ m.1 l.1 (r.seg S.o.1 v w)
end LW.Block
namespace LW.Block
open Classical
variable {n:Nat} {S:Scene n} {a x:V n}
abbrev Cell (S:Scene n):=Row S.G S.M S.C
structure Allocation (S:Scene n) (L:List (Cell S)) where
  names:List (V n)
  common:List (V n)
  charge:V n → List (V n)
  size:names.length + common.length=L.length
  small:((enum S.D).map (fun i=>(charge i).length)).sum ≤ 2*names.length
  valid:∀i∈common, S.C.v i
  named:∀a, a∉names → charge a=[]
  cover:∀r∈L, ∀a, S.D a → ∀x, r.P.v x → S.rim a x → x∈charge a ++ common
  single:∀r∈L, ¬Big S r → ∃i∈common, r.P.v i
  occurrence:∀i∈names, ∃r∈L, Double S i r
  times:∀i, (charge i).length=2*(names.filter (·==i)).length
  full:common=[] → ∀r∈L, Big S r
lemma add_two (L:List (V n)) (nd:L.Nodup) (F:V n → List (V n)) (a u v:V n):
    (L.map (fun i=>(if i=a then u::v::F i else F i).length)).sum ≤ 
      (L.map (fun i=>(F i).length)).sum + (if a∈L then 2 else 0):=by
  induction L with
  | nil=>simp
  | cons i L ih=>
    obtain ⟨ni,d⟩:=List.nodup_cons.mp nd
    have h:=ih d
    by_cases m:i=a
    · subst i
      simp only [List.map_cons,List.sum_cons,if_pos rfl,List.length_cons,List.mem_cons,
        true_or,if_true,if_neg ni] at h ⊢
      omega
    simp only [List.map_cons,List.sum_cons,if_neg m,List.mem_cons,Ne.symm m,false_or];omega
lemma allocate (S:Scene n) (L:List (Cell S)):Nonempty (Allocation S L):=by
  induction L with
  | nil=>
    refine ⟨⟨[],[],fun _=>[],rfl,?_,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
    generalize enum S.D=J
    induction J with
    | nil=>simp
    | cons i J ih=>simpa using ih
  | cons r L ih=>
    obtain ⟨T⟩:=ih
    have sz:=T.size
    by_cases b:Big S r
    · have big:=b
      obtain ⟨a,da,d⟩:=b
      have double:=d
      obtain ⟨u,v,_,vu,_,hu,_⟩:=d
      obtain ⟨i,j,_,_,_,_,cover⟩:=two_rims r vu hu
      let F:=fun y=>if y=a then i::j::T.charge y else T.charge y
      refine ⟨⟨a::T.names,T.common,F,by simp only [List.length_cons];omega,?_,T.valid,?_,?_,?_,?_,?_,?_⟩⟩
      · have le:=add_two _ (nd S.D) T.charge a i j
        rw [if_pos (mem.mpr da)] at le
        have:=T.small
        simp only [F,List.length_cons]
        omega
      · intro y ny
        simp only [List.mem_cons,not_or] at ny
        simp [F,ny.1,T.named _ ny.2]
      · intro q m y dy z vz hz
        rcases List.mem_cons.mp m with rfl|m
        · have eq:=Double.unique double da dy vz hz
          subst y
          rcases cover z vz hz with h|h <;> simp [F,h]
        have k:=T.cover _ m _ dy z vz hz
        by_cases h:y=a
        · subst y
          simp only [F,if_pos rfl,List.cons_append,List.mem_cons]
          exact .inr (.inr k)
        simpa [F,h] using k
      · intro q m n
        exact T.single q ((List.mem_cons.mp m).resolve_left (fun eq=>n (eq.symm ▸ big))) n
      · intro y m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,by simp,double⟩
        obtain ⟨q,u,z⟩:=T.occurrence _ m
        exact ⟨_,List.mem_cons_of_mem _ u,z⟩
      · intro y
        by_cases e:y=a
        · subst y;simp [F,T.times];omega
        simp [F,e,Ne.symm e,T.times]
      intro e q m
      exact (List.mem_cons.mp m).elim (fun eq=>eq.symm ▸ big) (T.full e q)
    have single:∃z, r.P.v z∧∀a, S.D a → ∀i, r.P.v i → S.rim a i → i=z:=by
      by_cases h:∃a i, S.D a∧r.P.v i∧S.rim a i
      · obtain ⟨a,i,da,vi,mi⟩:=h
        exact ⟨_,vi,fun _ d _ w m=>single_rim b d da w m vi mi⟩
      exact ⟨_,r.p.ends.1,fun _ d _ w m=>(h ⟨_,_,d,w,m⟩).elim⟩
    obtain ⟨z,cz,c⟩:=single
    refine ⟨⟨T.names,z::T.common,T.charge,by simp only [List.length_cons];omega,
      T.small,?_,T.named,?_,?_,?_,T.times,by simp⟩⟩
    · intro i m;exact (List.mem_cons.mp m).elim (fun eq=>eq.symm ▸ r.inside _ cz) (T.valid _)
    · intro q m a da i vi mi
      rw [List.mem_append,List.mem_cons]
      rcases List.mem_cons.mp m with rfl|m
      · exact .inr (.inl (c _ da _ vi mi))
      exact (List.mem_append.mp (T.cover q m _ da _ vi mi)).imp_right Or.inr
    · intro q m n
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨z,by simp,cz⟩
      obtain ⟨i,l,h⟩:=T.single q m n
      exact ⟨_,List.mem_cons_of_mem _ l,h⟩
    intro y m
    obtain ⟨q,u,d⟩:=T.occurrence _ m
    exact ⟨_,List.mem_cons_of_mem _ u,d⟩
lemma sum_offset (L:List (V n)) (F:V n → List (V n)) (K:List (V n)):
    (L.map (fun i=>(F i ++ K).length)).sum=
      (L.map (fun i=>(F i).length)).sum + L.length*K.length:=by
  induction L with
  | nil=>simp
  | cons i L ih=>
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,List.length_append] at *
    omega
namespace Scene
lemma ne (S:Scene n):S.f.1≠S.f.2:=by
  have e:=S.h.mat.1 _ S.mf
  intro h;rw [h] at e;exact S.G.ir _ e
lemma two (S:Scene n):2 ≤ (enum S.D).length:=by
  have l:=length_le (L:=[S.f.1,S.f.2]) (R:=enum S.D) (by simp [S.ne])
    (by simp [S.core.1.left,S.core.1.right])
  exact l
structure Tight (S:Scene n) (L:List (Cell S)) (T:Allocation S L):Prop where
  size:∀a, S.D a → (enum (S.rim a)).length=score S.C S.M + 2 - (enum S.D).length
  clique:∀i j, S.D i → S.D j → i≠j → S.G.adj i j
  perm:∀a, S.D a → (enum (S.rim a)).Perm (T.charge a ++ T.common)
  names:∀a, S.D a → a∈T.names
  count:(enum S.D).length=2∨T.names.length=(enum S.D).length
lemma tight {L:List (Cell S)} (T:Allocation S L) (len:L.length=score S.C S.M)
    (all:∀i, S.C.v i → ∃r∈L, r.P.v i):Tight S L T:=by
  let J:=enum S.D
  let F:=fun a=>(enum (S.rim a)).length
  let K:=fun a=>(T.charge a ++ T.common).length
  have sz:=T.size
  have one:=S.one
  have names:=S.cover_core T.names T.common (by omega) T.valid (by
    intro a da n i h
    obtain ⟨r,m,v⟩:=all _ (marked h.1)
    have k:=T.cover r m a da i v h
    simpa [T.named _ n] using k)
  have rd:J.length ≤ T.names.length:=length_le (nd S.D) (fun i m=>names i (mem.mp m))
  have inc:∀a∈J, ∀i∈enum (S.rim a), i∈T.charge a ++ T.common:=by
    intro a da i m
    obtain ⟨r,k,v⟩:=all _ (marked (mem.mp m).1)
    exact T.cover r k _ (mem.mp da) _ v (mem.mp m)
  obtain ⟨le,eq⟩:=strict_sum (F:=F) (H:=K) J (fun i m=>length_le (nd _) (inc i m))
  have up:(J.map K).sum ≤ 2*T.names.length + J.length*(score S.C S.M-T.names.length):=by
    unfold K
    rw [sum_offset,show score S.C S.M-T.names.length=T.common.length by omega]
    exact Nat.add_le_add_right T.small _
  have h:=S.two
  obtain ⟨sizes,adj,counts⟩:=clique45 S.G J F _ _ h rd (by omega)
    (fun _ m=>bound (mem.mp m)) (Nat.le_trans le up)
  have lo:=(uniform J F (score S.C S.M+2-J.length)
    (fun i m=>Nat.le_of_eq (sizes i m).symm)).1
  have lim:=(block_count h rd (by omega) lo (Nat.le_trans le up)).1
  have equal:(J.map F).sum=(J.map K).sum:=by
    rw [lim] at le ⊢
    exact Nat.le_antisymm le (Nat.le_trans up (by
      rcases counts with c|c
      · change J.length=2 at c
        rw [c]
        omega
      rw [c]
      have l:J.length ≤ score S.C S.M:=by omega
      have t:score S.C S.M + 2 - J.length=score S.C S.M - J.length + 2:=by omega
      rw [t,Nat.mul_add,Nat.mul_comm 2,Nat.add_comm]))
  exact ⟨fun i m=>sizes _ (mem.mpr m),fun _ _ i j=>adj _ (mem.mpr i) _ (mem.mpr j),
    fun i m=>perm_of_inclusion (nd _) (inc _ (mem.mpr m)) (Nat.le_of_eq (eq equal _ (mem.mpr m)).symm),
    names,counts⟩
end Scene
end LW.Block
namespace LW.Block.Scene
open Classical HopOne
variable {n:Nat} {S:Scene n} {a b x:V n} {L:List (Cell S)} {T:Allocation S L}
def Pair (S:Scene n) (a b:V n):=S.D a∧S.D b∧a≠b∧∀z, S.D z → z=a∨z=b
lemma Pair.flip (p:S.Pair a b):S.Pair b a:=
  ⟨p.2.1,p.1,p.2.2.1.symm,fun i m=>(p.2.2.2 i m).symm⟩
lemma Pair.length (p:S.Pair a b):(enum S.D).length=2:=
  Nat.le_antisymm (length_le (R:=[a,b]) (nd S.D)
    (fun i m=>by simpa using p.2.2.2 i (mem.mp m))) S.two
lemma Tight.pair (t:Tight S L T) (no:¬Shared S.G S.f):S.Pair S.f.1 S.f.2:=by
  refine ⟨S.core.1.left,S.core.1.right,S.ne,?_⟩
  intro i m
  by_cases l:i=S.f.1
  · exact .inl l
  right
  exact Classical.byContradiction (fun r=>
    no ⟨i,t.clique _ _ S.core.1.left m (Ne.symm l),t.clique _ _ S.core.1.right m (Ne.symm r)⟩)
lemma bridge (p:S.Pair S.f.1 S.f.2):IsBridge S.G S.C S.f:=by
  intro P path avoid
  let Y:=fun i=>i=S.f.1∨S.wing S.f.1 i
  have go:∀{i j Q}, Path (Minus S.G [S.f]) i j Q → Apart Q.v S.C.v → Y i → Y j:=by
    intro i j Q q
    induction q with
    | one=>exact fun _ h=>h
    | @join i u v j U W l r e _ left right=>
      intro off h
      have t:=left (fun _ m=>off _ (.inl m)) h
      apply right (fun _ m=>off _ (.inr m))
      have nv:=off _ (.inr r.ends.1)
      by_cases d:S.D v
      · rcases p.2.2.2 v d with eq|eq
        · exact .inl eq
        rcases t with t|t
        · exact (e.2 _ (List.mem_singleton.mpr rfl) (.inl ⟨t.symm,eq.symm⟩)).elim
        have w:=Board.touch_near (H:=S.aux) (a:=v) t.1 e.1
        exact (distinct p.1 p.2.1 p.2.2.1 _ t (eq ▸ w)).elim
      right
      rcases t with eq|t
      · exact Board.touch_near (H:=S.aux) ⟨nv,d⟩ (eq ▸ S.G.sym e.1)
      exact Board.touch_extend t ⟨nv,d⟩ (S.G.sym e.1)
  exact (go path avoid (.inl rfl)).elim (Ne.symm S.ne) (fun t=>t.1.2 p.2.1)
lemma Tight.border (t:Tight S L T) (p:S.Pair a b):
    ∃B:Border45 S.G S.M a b, B.F=enum (S.rim a)∧B.X=enum (S.area a):=by
  have size:=t.size a p.1
  have:=p.length
  have:=S.one
  obtain ⟨z,cz,nz,k⟩:=S.unused (enum (S.rim a)) (by omega)
  refine ⟨⟨enum (S.area a),enum (S.rim a),nd _,?_,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i mi;simpa using (away (S:=S) (a:=a) mi)
  · exact fun i m h=>disjoint _ (mem.mp h) (mem.mp m)
  · exact fun h=>S.core.1.off _ p.1 (marked (mem.mp h).1)
  · intro w m v e
    simp only [mem]
    exact loc p.1 (mem.mp m) e
  · intro i e
    simp only [mem]
    rcases S.near e with d|d|d
    · rcases p.2.2.2 i d with eq|eq
      · exact (S.G.ir a (eq ▸ e)).elim
      exact .inr (.inr eq)
    · exact .inr (.inl d)
    exact .inl d
  exact ⟨z,fun eq=>S.core.1.off _ p.1 (eq ▸ cz),fun eq=>S.core.1.off _ p.2.1 (eq ▸ cz),
    fun m=>nz _ (mem.mp m),k⟩
lemma Tight.rim_adj (t:Tight S L T) (p:S.Pair a b) (o:Same S.f a b)
    (m:S.rim a x):S.G.adj a x:=by
  have size:=t.size a p.1
  have:=p.length
  have:=S.one
  obtain ⟨B,eq,_⟩:=t.border p
  have na:a∉B.X:=by
    have r:=B.away _ S.mf
    rcases o with ⟨l,_⟩|⟨_,l⟩
    · exact l ▸ r.1
    exact l ▸ r.2
  have len:B.F.length + 1 ≤ S.M.length:=by rw [eq];omega
  obtain ⟨ac,sx⟩:=B.adj S.h S.mx na len
  exact frontier_complete S.h S.mx S.mf o len B.nd B.away B.dis B.sf ac sx B.loc B.near x
    (by rw [eq];exact mem.mpr m)
lemma Tight.no_single (t:Tight S L T) (no:¬Shared S.G S.f):T.common=[]:=by
  have p:=t.pair no
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i mi
  have m:∀a, S.D a → S.rim a i:=fun a d=>
    mem.mp ((t.perm a d).mem_iff.mpr (List.mem_append.mpr (.inr mi)))
  exact no ⟨i,t.rim_adj p (.inl ⟨rfl,rfl⟩) (m _ p.1),
    t.rim_adj p.flip (.inr ⟨rfl,rfl⟩) (m _ p.2.1)⟩
lemma divide (p:S.Pair a b) (full:∀r∈L, Big S r):
    ∃R B, L.Perm (R++B)∧(∀r∈R, Double S a r)∧(∀r∈B, Double S b r):=by
  induction L with
  | nil=>exact ⟨[],[],List.Perm.refl _,by simp,by simp⟩
  | cons r L ih=>
    obtain ⟨R,B,h,m,k⟩:=ih (fun _ z=>full _ (List.mem_cons_of_mem _ z))
    obtain ⟨c,d,u⟩:=full r (by simp)
    rcases p.2.2.2 _ d with eq|eq
    · exact ⟨r::R,B,h.cons r,by simpa using And.intro (eq ▸ u:Double S a r) m,k⟩
    exact ⟨R,r::B,(h.cons r).trans List.perm_middle.symm,m,
      by simpa using And.intro (eq ▸ u:Double S b r) k⟩
lemma rim_budget
    (cover:∀i, S.rim a i → ∃r∈L, r.P.v i):
    (enum (S.rim a)).length ≤ 2*L.length:=by
  have aux:∀K:List (Cell S), ∃U:List (V n), U.length ≤ 2*K.length∧
      ∀r∈K, ∀i, r.P.v i → S.rim a i → i∈U:=by
    intro K
    induction K with
    | nil=>exact ⟨[],by simp,by simp⟩
    | cons r K ih=>
      obtain ⟨U,u,m⟩:=ih
      by_cases h:∃i, r.P.v i∧S.rim a i
      · obtain ⟨i,l,b⟩:=h
        obtain ⟨x,y,_,_,_,_,all⟩:=two_rims r l b
        refine ⟨x::y::U,by simp only [List.length_cons];omega,?_⟩
        intro t e j z k
        rcases List.mem_cons.mp e with rfl|w
        · exact (all _ z k).elim (fun eq=>by simp [eq]) (fun eq=>by simp [eq])
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (m _ w j z k))
      refine ⟨U,by simp only [List.length_cons];omega,?_⟩
      intro t e j z k
      rcases List.mem_cons.mp e with rfl|w
      · exact (h ⟨_,z,k⟩).elim
      exact m _ w j z k
  obtain ⟨U,u,h⟩:=aux L
  apply Nat.le_trans _ u
  apply length_le (nd _)
  intro i m
  obtain ⟨r,k,z⟩:=cover i (mem.mp m)
  exact h _ k i z (mem.mp m)
lemma make_borders (S:Scene n) (no:¬Shared S.G S.f):
    Nonempty (Borders45 S.G S.M S.C S.f):=by
  obtain ⟨L,len,all,perm⟩:=rows S
  obtain ⟨T⟩:=allocate S L
  have t:=tight T len all
  have p:=t.pair no
  obtain ⟨R,B,h,r,b⟩:=divide p (T.full (t.no_single no))
  obtain ⟨A,ae,_⟩:=t.border p
  obtain ⟨D,de,_⟩:=t.border p.flip
  have split:∀i, S.C.v i → (∃u∈R, u.P.v i)∨(∃u∈B, u.P.v i):=by
    intro i v
    obtain ⟨u,m,k⟩:=all i v
    exact (List.mem_append.mp (h.mem_iff.mp m)).elim
      (fun j=>.inl ⟨_,j,k⟩) (fun j=>.inr ⟨_,j,k⟩)
  refine ⟨⟨bridge p,A,D,R.map Row.ends,B.map Row.ends,0,?_,?_,?_,by simp,?_,?_,?_,?_⟩⟩
  · have:=h.length_eq
    simp only [List.length_append] at this
    simp only [List.length_map];omega
  · rw [ae,List.length_map,Nat.add_zero]
    apply rim_budget
    intro i m
    apply (split i (marked m.1)).resolve_right
    rintro ⟨u,j,k⟩
    exact S.ne ((b _ j).unique p.2.1 p.1 k m)
  · rw [de,List.length_map,Nat.add_zero]
    apply rim_budget
    intro i m
    apply (split i (marked m.1)).resolve_left
    rintro ⟨u,j,k⟩
    exact S.ne ((r _ j).unique p.1 p.2.1 k m).symm
  · intro _
    change (usedEnds S.f S.M).Perm (ends R ++ ends B)
    rw [← ends_append]
    exact perm.trans ((h.map Row.ends).flatMap_right _)
  · intro i m
    obtain ⟨u,j,rfl⟩:=List.mem_map.mp m
    rw [ae]
    exact ⟨(r _ j).twin u.p.ends.1,(r _ j).twin u.p.ends.2⟩
  · intro i m
    obtain ⟨u,j,rfl⟩:=List.mem_map.mp m
    rw [de]
    exact ⟨(b _ j).twin u.p.ends.1,(b _ j).twin u.p.ends.2⟩
  intro _ i v
  rw [ae,de]
  rcases split i v with ⟨u,j,k⟩|⟨u,j,k⟩
  · exact .inl ((r _ j).twin k)
  exact .inr ((b _ j).twin k)
end LW.Block.Scene

namespace LW
lemma border_verified:BorderGeometry:=by
  intro n G M C f h k mx b mf o no
  obtain ⟨l,r⟩:=(o.2.1 f mf).resolve_left o.2.2.1
  obtain ⟨D,d⟩:=Block.maximal (h.mat.1 _ mf) l r
  exact Block.Scene.make_borders ⟨G,M,C,f,D,h,k,mx,b,mf,o,d⟩ no
end LW

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C:Trc n} {f:Edge n}
  {a b x:V n}
lemma shared_on_cycle (br:IsBridge G C f) (off:¬C.v f.1∧¬C.v f.2)
    (e:G.adj f.1 x) (d:G.adj f.2 x) (adj:G.adj f.1 f.2):C.v x:=by
  have l:f.1≠x:=fun eq=>G.ir x (eq ▸ e)
  have r:f.2≠x:=fun eq=>G.ir x (eq ▸ d)
  have ne:f.1≠f.2:=fun eq=>G.ir f.2 (eq ▸ adj)
  have p:Minus G [f] f.1 x:=by
    refine ⟨e,?_⟩
    intro i m;rw [List.mem_singleton.mp m]
    exact fun h=>h.elim (fun j=>r j.2) (fun j=>l j.1)
  have q:Minus G [f] x f.2:=by
    refine ⟨G.sym d,?_⟩
    intro i m;rw [List.mem_singleton.mp m]
    exact fun h=>h.elim (fun j=>l j.1) (fun j=>r j.2)
  have s:Apart (point f.1).v (point x).v:=
    fun i m k=>l ((show i=f.1 from m).symm.trans (show i=x from k))
  have t:Apart (glue (point f.1) (point x) f.1 x).v (point f.2).v:=by
    intro i m k
    have eq:i=f.2:=k
    subst i
    exact Or.elim m (Ne.symm ne) r
  apply Classical.byContradiction
  intro no
  apply br _ (((Path.one _).join (.one _) p s).join (.one _) q t)
  intro i m h
  rcases (show (i=f.1∨i=x)∨i=f.2 from m) with (eq|eq)|eq
  · exact off.1 (eq ▸ h)
  · exact no (eq ▸ h)
  exact off.2 (eq ▸ h)
lemma endpoint_verified:EndpointBalance:=by
  intro n G M h k mx u _
  have no:¬Shared G u.edge:=by
    rintro ⟨x,l,r⟩
    have m:=shared_on_cycle u.pr.bridge u.off l r (h.mat.1 _ u.inside)
    exact u.pr.col.apart x (u.pr.redNeighbors x m l) (u.pr.blueNeighbors x m r)
  obtain ⟨L⟩:=border_verified h k mx u.best u.inside
    ⟨u.best.1,u.best.2.1,u.missed,fun i m e=>
      Classical.byContradiction (fun d=>e (u.rest i m d))⟩ no
  exact border_balance L h mx no
namespace Block.Scene
open HopOne Classical
variable {S:Scene n} {L:List (Cell S)} {T:Allocation S L}
lemma Tight.bridge_pair (t:Tight S L T) (br:IsBridge S.G S.C S.f):
    S.Pair S.f.1 S.f.2:=by
  refine ⟨S.core.1.left,S.core.1.right,S.ne,?_⟩
  intro z m
  by_cases l:z=S.f.1
  · exact .inl l
  right
  apply Classical.byContradiction
  intro r
  exact S.core.1.off z m (shared_on_cycle br ((S.o.2.1 S.f S.mf).resolve_left S.o.2.2.1)
    (t.clique _ _ S.core.1.left m (Ne.symm l)) (t.clique _ _ S.core.1.right m (Ne.symm r))
    (S.h.mat.1 _ S.mf))
lemma Tight.empty (t:Tight S L T) (many:3 ≤ (enum S.D).length)
    (da:S.D a) (m:S.area a x):False:=by
  have:=t.size a da
  have:=S.one
  have:=S.k
  have:=area_bound da m
  omega
lemma Tight.seed_only (t:Tight S L T) (many:3 ≤ (enum S.D).length)
    (da:S.D a) (m:S.marks a x):S.G.adj a x:=by
  obtain ⟨k,m⟩:=m
  have e:S.seed a x:=by
    induction k with
    | zero=>exact m
    | succ k ih=>
      rcases (show S.board.layer (S.seed a) k x∨S.C.v x∧
          ∃v, S.board.mid (S.board.layer (S.seed a) k) v∧S.board.Jump x v from m)
          with h|⟨_,v,u,_⟩
      · exact ih h
      have l:S.inside a v:=Board.mid_mono u (fun _ h=>⟨_,h⟩)
      exact (t.empty many da (x:=v) (.inr (.inl l))).elim
  rcases e.2 with d|⟨z,w,_⟩
  · exact d
  exact (t.empty many da (x:=z) (.inl w)).elim
lemma Tight.pair_of_two (two:(enum S.D).length=2):S.Pair S.f.1 S.f.2:=by
  have h:=perm_of_inclusion (L:=[S.f.1,S.f.2]) (R:=enum S.D)
    (by simp [S.ne]) (by simp [S.core.1.left,S.core.1.right]) (by simp [two])
  exact ⟨S.core.1.left,S.core.1.right,S.ne,fun i m=>by simpa using h.mem_iff.mpr (mem.mpr m)⟩
lemma Tight.adj (t:Tight S L T) (da:S.D a) (m:S.rim a x):S.G.adj a x:=by
  by_cases k:3 ≤ (enum S.D).length
  · exact t.seed_only k da m.1
  have:=S.two
  have p:=Tight.pair_of_two (S:=S) (by omega)
  rcases p.2.2.2 a da with eq|eq
  · subst a;exact t.rim_adj p (.inl ⟨rfl,rfl⟩) m
  subst a;exact t.rim_adj p.flip (.inr ⟨rfl,rfl⟩) m
lemma Tight.attached (t:Tight S L T) (da:S.D a):∃x, Attach S.G S.M S.C x a:=by
  obtain ⟨r,_,i,j,_,_,_,m,_⟩:=T.occurrence a (t.names a da)
  exact ⟨i,i,segment_self (marked m.1),t.adj da m⟩
lemma Tight.tally (t:Tight S L T) (br:IsBridge S.G S.C S.f):
    Nonempty (BridgeTally S.G S.f (score S.C S.M)):=by
  have p:=t.bridge_pair br
  let d:=(T.names.filter (·==S.f.1)).length
  have pos:0 < d:=List.length_pos_of_mem (a:=S.f.1) (by simp [t.names _ p.1])
  have h:=(t.perm _ p.1).length_eq
  rw [t.size _ p.1,p.length,List.length_append,T.times] at h
  have eq:score S.C S.M=2*d+T.common.length:=by unfold d;omega
  refine ⟨⟨d,d,T.common.length,by omega,pos,by omega,by omega,?_⟩⟩
  intro l _ _
  obtain ⟨i,m⟩:=List.exists_mem_of_length_pos l
  have r:∀a, S.D a → S.rim a i:=fun a da=>
    mem.mp ((t.perm a da).mem_iff.mpr (List.mem_append.mpr (.inr m)))
  exact ⟨_,t.adj p.1 (r _ p.1),t.adj p.2.1 (r _ p.2.1)⟩
lemma scene_segments (S:Scene n):Segments S.G S.M S.C S.f:=by
  by_cases no:¬Shared S.G S.f
  · obtain ⟨B⟩:=S.make_borders no
    exact B.segments S.h S.k S.mx S.best S.mf S.o no
  have sh:=Classical.byContradiction no
  obtain ⟨L,len,all,_⟩:=rows S
  obtain ⟨T⟩:=allocate S L
  have t:=tight T len all
  refine ⟨.inr sh,t.tally,⟨t.attached S.core.1.left,t.attached S.core.1.right⟩,?_⟩
  intro br x hx
  refine ⟨?_,fun _ _=>sh,fun _=>.inr sh,fun _=>.inr sh⟩
  have p:=t.bridge_pair br
  obtain ⟨r,m,v⟩:=all x hx
  by_cases big:Big S r
  · obtain ⟨a,d,i,_,_,vi,_,z,_⟩:=big
    have h:Attach S.G S.M S.C x a:=⟨i,r.seg S.o.1 v vi,t.adj d z⟩
    rcases p.2.2.2 _ d with e|e <;> subst a
    · exact .inl h
    exact .inr h
  obtain ⟨i,l,vi⟩:=T.single r m big
  have z:=(t.perm _ p.1).mem_iff.mpr (List.mem_append.mpr (.inr l))
  exact .inl ⟨i,r.seg S.o.1 v vi,t.adj p.1 (mem.mp z)⟩
end Block.Scene

-- 引理 4.5 给出唯一遗漏边两端在圈上的邻接结构。
lemma structure_verified:Structure45:=by
  intro n G M C f h k mx b mf m u
  obtain ⟨l,r⟩:=(b.2.1 f mf).resolve_left m
  obtain ⟨D,d⟩:=Block.maximal (h.mat.1 _ mf) l r
  exact Block.Scene.scene_segments ⟨G,M,C,f,D,h,k,mx,b,mf,⟨b.1,b.2.1,m,u⟩,d⟩
lemma main_reduced (red:RemainingReduction) (comp:ShortComparison46):Thm13:=
  main_partial red structure_verified comp endpoint_verified
end LW
namespace LW.Block
open HopOne Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {a b x y z w:V n} {f g:Edge n}
lemma cross_free (u:Path G.adj a w U) (t:Path G.adj x b W)
    (off:Apart U.v W.v) (h:WalkIn M (glue U W w x) a y) (my:W.v y):
    WalkIn M U a w∧Free M w x:=by
  have aux:∀A:Reg n, A a → 
      (∀i j, A i → U.e (i,j) → Free M i j → A j) → A w∧Free M w x:=by
    intro A aa step
    have r:=h (fun i=>(U.v i∧A i)∨(A w∧Free M w x)) (.inl ⟨u.ends.1,aa⟩) (by
      rintro i j (⟨vi,ai⟩|e) ed fr
      · rcases (show U.e (i,j)∨W.e (i,j)∨(i=w∧j=x)∨(i=x∧j=w) from ed)
          with l|l|⟨rfl,rfl⟩|⟨rfl,_⟩
        · exact .inl ⟨(u.inc l).2,step _ _ ai l fr⟩
        · exact (off i vi (t.inc l).1).elim
        · exact .inr ⟨ai,fr⟩
        exact (off _ vi t.ends.1).elim
      exact .inr e)
    exact r.resolve_left (fun k=>off _ k.1 my)
  exact ⟨fun A aa step=>(aux A aa step).1,(aux U.v u.ends.1 (fun _ _ _ e _=>(u.inc e).2)).2⟩
lemma cut_head (p:Path G.adj a b P) (h:WalkIn M P a x) (ne:x≠a)
    (mf:f∈M) (hit:P.e f):
    ∃w U W, Path G.adj a w U∧Path G.adj x b W∧Apart U.v W.v∧
      P=glue U W w x∧WalkIn M U a w∧Free M w x∧
      (∀i∈M, P.e i → W.e i)∧(∀y, WalkIn M P b y → WalkIn M W b y):=by
  have m:=h P.v p.ends.1 (fun _ _ _ e _=>(p.inc e).2)
  obtain ⟨w,W,U,t,u,_,d,rfl⟩:=Fan.split_vertex (revP p) m ne
  have eq:glue W U x w=glue U W w x:=by
    unfold glue
    congr 1
    · funext i;exact propext or_comm
    · funext i;exact propext (by rw [show Same i x w↔Same i w x from flip];exact (or_congr Iff.rfl or_comm).trans (by simp only [or_assoc, or_comm, or_left_comm]))
    exact Nat.add_comm _ _
  rw [eq] at h hit ⊢
  have off:Apart U.v W.v:=fun i m k=>d i k m
  have l:=revP u
  have r:=revP t
  obtain ⟨walk,fr⟩:=cross_free l r off h t.ends.2
  have keep:∀i∈M, (glue U W w x).e i → W.e i:=by
    intro i mi e
    exact (Or.resolve_left e (fun k=>barrier l mi k walk)).resolve_right (fr i mi)
  refine ⟨_,_,_,l,r,off,rfl,walk,fr,keep,?_⟩
  intro y hy
  intro A init step
  have z:=hy (fun i=>W.v i∧A i∧WalkIn M W b i)
    ⟨t.ends.1,init,fun _ m _=>m⟩ (by
    rintro i j ⟨vi,ai,wi⟩ e f'
    rcases (show U.e (i,j)∨W.e (i,j)∨(i=w∧j=x)∨(i=x∧j=w) from e)
      with l'|l'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (d _ vi (l.inc l').1).elim
    · exact ⟨(t.inc l').2,step _ _ ai l' f',fun B m s=>s _ _ (wi B m s) l' f'⟩
    · exact (d _ vi l.ends.2).elim
    exact (barrier t mf (keep _ mf hit) wi).elim)
  exact z.2.1
structure Gap (G:Graph n) (M:Mat n) (C:Trc n) (a x:V n) where
  w:V n
  U:Trc n
  p:Path G.adj a w U
  walk:WalkIn M U a w
  sub:∀i, U.v i → C.v i
  edge:∀i, U.e i → C.e i
  link:C.e (w,x)
  free:Free M w x
  out:¬U.v x
lemma Gap.seg (d:Gap G M C a x) (cy:Cycle G.adj C) {i} (m:d.U.v i):
    OnSegment G M C x i:=by
  have s:∀j, d.U.e j → Street M C j:=by
    intro j e
    refine ⟨d.edge _ e,?_⟩
    intro f mf same
    apply barrier d.p mf _ d.walk
    rcases same with ⟨l,r⟩|⟨l,r⟩
    · rw [Prod.ext l r];exact e
    rw [show f=(j.2,j.1) from Prod.ext l r]
    obtain ⟨i,k,_,_,o,_,_,_,eq⟩:=splitEdge d.p e
    rw [eq];exact .inr (.inr (o.elim (fun m=>.inr ⟨m.2,m.1⟩) (fun m=>.inl ⟨m.2,m.1⟩)))
  let r:Row G M C:=⟨a,d.w,d.U,d.p,d.sub,s⟩
  have l:OnSegment G M C d.w x:=by
    have e:=cy.inc d.link
    have h:Apart (point d.w).v (point x).v:=fun z u v=>
      d.out (Eq.mp (congrArg d.U.v (show d.w=x from Eq.trans (Eq.symm u) v)) d.p.ends.2)
    exact ⟨e.1,e.2,_,(Path.one _).join (.one _) ⟨⟨cy_adj cy d.link,d.free⟩,d.link⟩ h⟩
  exact segment_chain cy l (r.seg cy d.p.ends.2 m)
namespace Scene
variable {S:Scene n}
structure Strip (S:Scene n) (g:Edge n) (x y:V n) where
  mg:g∈S.M
  seen:S.C.e g
  l:Gap S.G S.M S.C g.1 x
  r:Gap S.G S.M S.C g.2 y
  P:Trc n
  p:Path S.G.adj x y P
  sub:∀i, P.v i → S.C.v i
  edge:∀i, P.e i → S.C.e i
  kept:∀i∈S.M, i≠g → i≠S.f → P.e i
  left:Apart l.U.v P.v
  right:Apart r.U.v P.v
  dis:Apart l.U.v r.U.v
  all:∀i, S.C.v i → l.U.v i∨r.U.v i∨P.v i
  size:S.C.size=l.U.size + r.U.size + P.size
lemma strip (mg:g∈S.M) (hit:S.C.e g)
    (sx:OnSegment S.G S.M S.C g.1 x) (sy:OnSegment S.G S.M S.C g.2 y)
    (nx:x≠g.1) (ny:y≠g.2):Nonempty (Strip S g x y):=by
  obtain ⟨P,p,eq⟩:=openEdge S.o.1 hit
  have many:∃f∈S.M, P.e f:=by
    apply Classical.byContradiction
    intro no
    have le:score S.C S.M ≤ 1:=by
      apply only_one (f:=g) (matching_nd S.h.mat)
      intro i m e
      rw [eq] at e
      exact same_mat S.h.mat mg m (Or.resolve_left e (fun v=>no ⟨i,m,v⟩))
    have:=S.k;have:=S.one;omega
  obtain ⟨f,mf,hf⟩:=many
  obtain ⟨w,U,W,u,t,d,rfl,h,fr,k,reach⟩:=cut_head p (segWalk sx eq mg) nx mf hf
  obtain ⟨z,V,T,v,s,e,rfl,h',fr',k',_⟩:=
    cut_head (revP t) (reach y (segWalk sy eq mg)) ny mf (k _ mf hf)
  have ed:∀i, (glue U (glue V T z y) w x).e i → S.C.e i:=by
    rw [eq];exact fun _ m=>.inl m
  have vs:∀i, (glue U (glue V T z y) w x).v i → S.C.v i:=by
    rw [eq];exact fun _ m=>m
  let l:Gap S.G S.M S.C g.1 x:=
    ⟨_,_,u,h,fun _ m=>vs _ (.inl m),fun _ m=>ed _ (.inl m),
     ed _ (.inr (.inr (.inl ⟨rfl,rfl⟩))),fr,fun m=>d _ m t.ends.1⟩
  let r:Gap S.G S.M S.C g.2 y:=
    ⟨_,_,v,h',fun _ m=>vs _ (.inr (.inl m)),fun _ m=>ed _ (.inr (.inl (.inl m))),
     ed _ (.inr (.inl (.inr (.inr (.inl ⟨rfl,rfl⟩))))),fr',fun m=>e _ m s.ends.1⟩
  refine ⟨⟨mg,hit,l,r,_,revP s,fun _ m=>vs _ (.inr (.inr m)),
    fun _ m=>ed _ (.inr (.inl (.inr (.inl m)))),?_,fun _ m j=>d _ m (.inr j),e,
    fun _ m j=>d _ m (.inl j),?_,?_⟩⟩
  · intro i mi ni nf
    apply k' _ mi
    apply k _ mi
    have a:S.C.e i:=Classical.byContradiction (fun n=>nf (S.o.2.2.2 i mi n))
    rw [eq] at a
    exact Or.resolve_right a (fun o=>ni (same_mat S.h.mat mg mi o))
  · intro i m;rw [eq] at m;exact m
  exact (congrArg Trc.size eq).trans (Nat.add_assoc _ _ _).symm
end Scene
end LW.Block
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b:V n} {P:Trc n}
lemma rebase (mg:g∈S.M) (cy:Cycle S.G.adj P) (off:¬P.v g.1∧¬P.v g.2)
    (keep:∀i∈S.M, i≠g → P.e i):
    Best S.G S.M P∧Omits S.G S.M g P:=by
  have no:¬P.e g:=fun e=>off.1 (cy.inc e).1
  have good:Good S.M P:=by
    intro i mi
    by_cases e:i=g
    · subst i;exact .inr off
    exact .inl (keep i mi e)
  have eq:=one_missing_score (matching_nd S.h.mat) mg no keep
  have:=S.one;have:=S.k
  exact ⟨⟨cy,good,by omega,fun D c d=>by have:=S.best.2.2.2 D c d;omega⟩,
    cy,good,no,fun i m e=>Classical.byContradiction (fun h=>e (keep _ m h))⟩
structure Swap (d:Strip S g x y) (a b:V n) where
  Q:Trc n
  q:Path S.G.adj a b Q
  sub:∀i, Q.v i → S.D i
  hit:Q.e S.f
  xa:S.G.adj x a
  by':S.G.adj b y
  E:Reg n
  core:MaxCore S.G (close (glue d.P Q y b) x a) g E
  best:Best S.G S.M (close (glue d.P Q y b) x a)
  om:Omits S.G S.M g (close (glue d.P Q y b) x a)
variable {d:Strip S g x y}
def Swap.scene (r:Swap d a b):Scene n:=
  ⟨S.G,S.M,close (glue d.P r.Q y b) x a,g,r.E,S.h,S.k,S.mx,r.best,d.mg,r.om,r.core⟩
lemma Strip.swap (d:Strip S g x y) (da:S.D a) (db:S.D b)
    (ne:a≠b) (ax:S.G.adj a x) (by':S.G.adj b y):Nonempty (Swap d a b):=by
  obtain ⟨Q,q,sub,hit⟩:=S.core.1.join a b da db ne
  have sep:Apart d.P.v Q.v:=fun i m h=>S.core.1.off _ (sub _ h) (d.sub _ m)
  let C:=close (glue d.P Q y b) x a
  have cy:Cycle S.G.adj C:=by
    refine ⟨_,_,_,d.p.join (revP q) (S.G.sym by') sep,ax,?_,rfl⟩
    have:=d.p.size_pos;have:=q.size_two ne
    change 3 ≤ d.P.size + Q.size;omega
  have out:∀i, S.C.v i → ¬d.P.v i → ¬C.v i:=
    fun i h m z=>Or.elim z m (fun k=>S.core.1.off _ (sub _ k) h)
  have l:=out _ (S.o.1.inc d.seen).1 (d.left _ d.l.p.ends.1)
  have r:=out _ (S.o.1.inc d.seen).2 (d.right _ d.r.p.ends.1)
  have keep:∀i∈S.M, i≠g → C.e i:=by
    intro i m ne
    by_cases e:i=S.f
    · subst i;exact .inl (.inr (.inl hit))
    exact .inl (.inl (d.kept _ m ne e))
  obtain ⟨best,o⟩:=rebase (S:=S) d.mg cy ⟨l,r⟩ keep
  obtain ⟨E,h⟩:=maximal (S.h.mat.1 _ d.mg) l r
  exact ⟨⟨_,q,sub,hit,S.G.sym ax,by',_,h,best,o⟩⟩
lemma Swap.off_left (r:Swap d a b):Apart d.l.U.v r.scene.C.v:=
  fun i h t=>Or.elim t (d.left i h) (fun m=>S.core.1.off _ (r.sub _ m) (d.l.sub _ h))
lemma Swap.off_right (r:Swap d a b):Apart d.r.U.v r.scene.C.v:=
  fun i h t=>Or.elim t (d.right i h) (fun m=>S.core.1.off _ (r.sub _ m) (d.r.sub _ h))
lemma Swap.common_path (r:Swap d a b):
    Apart d.P.v S.D∧Apart d.P.v r.E∧∀i∈S.M, d.P.e i∨i=S.f∨i=g:=by
  refine ⟨fun _ m h=>S.core.1.off _ h (d.sub _ m),
    fun _ m h=>r.core.1.off _ h (.inl m),?_⟩
  intro i m
  by_cases f:i=S.f
  · exact .inr (.inl f)
  by_cases e:i=g
  · exact .inr (.inr e)
  exact .inl (d.kept _ m e f)
lemma select_tight (S:Scene n):∃L, ∃T:Allocation S L, Tight S L T:=by
  obtain ⟨L,len,all,_⟩:=rows S
  obtain ⟨T⟩:=allocate S L
  exact ⟨_,_,tight T len all⟩
lemma gap_label {u i:V n} (l:Gap S.G S.M S.C u x)
    (da:S.D a) (ax:S.G.adj a x) (db:S.D b) (bi:S.G.adj b i)
    (v:l.U.v i):a=b:=by
  apply Classical.byContradiction
  intro ne
  have eq:=separate da db ne x i
    (init ⟨(S.o.1.inc l.link).2,.inl ax⟩) (init ⟨l.sub _ v,.inl bi⟩) (l.seg S.o.1 v)
  exact l.out (eq.symm ▸ v)
lemma carry {G:Graph n} {A B:Reg n} (p:Path G.adj a b P)
    (sub:∀i, P.v i → A i) (start:B a)
    (step:∀i j, A i → A j → G.adj i j → B i → B j):B b:=by
  induction p with
  | one=>exact start
  | join l r e _ ih jh=>
    exact jh (fun _ m=>sub _ (.inr m))
      (step _ _ (sub _ (.inl l.ends.2)) (sub _ (.inr r.ends.1)) e
        (ih (fun _ m=>sub _ (.inl m)) start))
lemma Swap.disjoint (r:Swap d a b):Apart S.D r.E:=by
  intro i di ei
  have out:∀j, r.E j → ¬r.Q.v j:=fun j v m=>r.core.1.off _ v (.inr m)
  have many:3 ≤ (enum S.D).length:=by
    have:=S.two
    apply Classical.byContradiction
    intro no
    have p:=Tight.pair_of_two (S:=S) (by omega)
    exact out i ei ((p.2.2.2 i di).elim
      (fun eq=>eq.symm ▸ (r.q.inc r.hit).1) (fun eq=>eq.symm ▸ (r.q.inc r.hit).2))
  obtain ⟨L,T,t⟩:=select_tight S
  have step:∀u v, r.E u → r.E v → S.G.adj u v → S.D u → S.D v:=by
    intro u v eu ev e du
    rcases S.near e with dv|m|h
    · exact dv
    · rcases d.all v (marked m.1) with l|k|z
      · have eq:=gap_label d.l (r.sub _ r.q.ends.1) (S.G.sym r.xa) du e l
        exact (out _ eu (eq ▸ r.q.ends.1)).elim
      · have eq:=gap_label d.r (r.sub _ r.q.ends.2) r.by' du e k
        exact (out _ eu (eq ▸ r.q.ends.2)).elim
      exact (r.core.1.off _ ev (.inl z)).elim
    exact (t.empty many du h).elim
  have ne:i≠g.1:=fun e=>S.core.1.off _ (e ▸ di) (S.o.1.inc d.seen).1
  obtain ⟨_,p,s,_⟩:=r.core.1.join _ _ ei r.core.1.left ne
  exact S.core.1.off _ (carry (B:=S.D) p s di step) (S.o.1.inc d.seen).1
end LW.Block.Scene
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b u v:V n} {P U W:Trc n}
  {d:Strip S g x y}
lemma Strip.lower (d:Strip S g x y) (min:FixedMin S.G S.M S.f S.C)
    (l:Path S.G.adj g.1 u U) (r:Path S.G.adj g.2 v W)
    (ls:∀i, U.v i → d.l.U.v i) (rs:∀i, W.v i → d.r.U.v i)
    (p:Path S.G.adj a b P) (sub:∀i, P.v i → d.P.v i)
    (e:S.G.adj u a) (h:S.G.adj v b)
    (keep:∀i∈S.M, d.P.e i → P.e i):S.C.size ≤ U.size + W.size + P.size:=by
  have sep:Apart U.v W.v:=fun _ i j=>d.dis _ (ls _ i) (rs _ j)
  have q:=(revP l).join r (S.h.mat.1 _ d.mg) sep
  have off:Apart (glue U W g.1 g.2).v P.v:=fun _ i j=>
    Or.elim i (fun k=>d.left _ (ls _ k) (sub _ j)) (fun k=>d.right _ (rs _ k) (sub _ j))
  let C:=close (glue (glue U W g.1 g.2) P v b) u a
  have cy:Cycle S.G.adj C:=by
    refine ⟨_,_,_,q.join (revP p) h off,S.G.sym e,?_,rfl⟩
    have:=l.size_pos;have:=r.size_pos;have:=p.size_pos
    simp only [glue];omega
  have inc:∀i, C.v i → S.C.v i:=by
    intro i m
    rcases (show (U.v i∨W.v i)∨P.v i from m) with (k|k)|k
    · exact d.l.sub _ (ls _ k)
    · exact d.r.sub _ (rs _ k)
    exact d.sub _ (sub _ k)
  have z:=(S.o.2.1 _ S.mf).resolve_left S.o.2.2.1
  have o:¬C.v S.f.1∧¬C.v S.f.2:=⟨fun m=>z.1 (inc _ m),fun m=>z.2 (inc _ m)⟩
  have kt:∀i∈S.M, i≠S.f → C.e i:=by
    intro i m nf
    by_cases t:i=g
    · subst i;exact .inl (.inl (.inr (.inr (.inl ⟨rfl,rfl⟩))))
    exact .inl (.inr (.inl (keep _ m (d.kept _ m t nf))))
  exact min C (rebase (S:=S) S.mf cy o kt).2
lemma Strip.left_short (d:Strip S g x y) (min:FixedMin S.G S.M S.f S.C)
    (e:S.G.adj g.1 x):g.1=d.l.w:=by
  have t:=d.lower min (.one _) d.r.p (fun i m=>(show i=g.1 from m).symm ▸ d.l.p.ends.1)
    (fun _ m=>m) d.p (fun _ m=>m) e (cy_adj S.o.1 d.r.link) (fun _ _ h=>h)
  have:=d.size
  simp only [point] at t
  exact d.l.p.short (by omega)
lemma Strip.right_short (d:Strip S g x y) (min:FixedMin S.G S.M S.f S.C)
    (e:S.G.adj g.2 y):g.2=d.r.w:=by
  have t:=d.lower min d.l.p (.one _) (fun _ m=>m)
    (fun i m=>(show i=g.2 from m).symm ▸ d.r.p.ends.1)
    d.p (fun _ m=>m) (cy_adj S.o.1 d.l.link) e (fun _ _ h=>h)
  have:=d.size
  simp only [point] at t
  exact d.r.p.short (by omega)
lemma adjacent_mark (da:S.D a) (m:S.marks a x):S.G.adj a x:=by
  obtain ⟨L,T,t⟩:=select_tight S
  by_cases h:S.inside a x
  · have z:=t.size _ da
    have:=S.one;have:=S.two;have:=S.k
    have ne:x≠a:=fun e=>S.core.1.off _ da (e ▸ marked m)
    exact S.G.sym (saturate da (by omega) x (.inr (.inl h)) a (.inl rfl) ne)
  exact t.adj da ⟨m,h⟩
lemma gap_in_core (l:Gap S.G S.M P u x) (o:Apart l.U.v S.C.v)
    (du:S.D u) (dv:S.D v) (ne:u≠v) (nv:¬l.U.v v)
    (cx:S.C.v x) (e:S.G.adj l.w x) (short:S.G.adj u x → u=l.w):S.D l.w:=by
  by_cases h:S.D l.w
  · exact h
  obtain ⟨L,T,t⟩:=select_tight S
  have step:∀i j, l.U.v i → l.U.v j → S.G.adj i j → S.D i → S.D j∨S.area i j:=by
    intro i j _ m a _
    rcases S.near a with d|r|k
    · exact .inl d
    · exact (o _ m (marked r.1)).elim
    exact .inr k
  have small:(enum S.D).length=2:=by
    have:=S.two
    apply Classical.byContradiction
    intro no
    exact h (carry (B:=S.D) l.p (fun _ m=>m) du (fun i j s z e d=>
      (step _ _ s z e d).resolve_right (fun m=>t.empty (by omega) d m)))
  have pair:∀i, S.D i → i=u∨i=v:=by
    have p:=perm_of_inclusion (L:=[u,v]) (R:=enum S.D)
      (by simp [ne]) (by simp [du,dv]) (by simp [small])
    exact fun i m=>by simpa using p.mem_iff.mpr (mem.mpr m)
  have w:l.w=u∨S.area u l.w:=by
    apply carry (B:=fun i=>i=u∨S.area u i) l.p (fun _ m=>m) (.inl rfl)
    rintro i j s z a (rfl|m)
    · exact (step _ _ s z a du).imp_left (fun d=>(pair _ d).resolve_right (fun eq=>nv (eq ▸ z)))
    rcases loc du m a with e|r|k
    · exact .inl e
    · exact (o _ z (marked r.1)).elim
    exact .inr k
  have ar:=w.resolve_left (fun k=>h (k.symm ▸ du))
  have m:S.marks u x:=by
    rcases loc du ar e with eq|r|k
    · exact (S.core.1.off _ du (eq ▸ cx)).elim
    · exact r.1
    rcases k with wing|mid|⟨_,_,c⟩
    · exact (wing.1.1 cx).elim
    · exact init ⟨cx,.inl (S.G.sym (saturate du (by have:=t.size _ du;have:=S.one;have:=S.k;omega)
        x (.inr (.inl mid)) u (.inl rfl) (fun eq=>S.core.1.off _ du (eq ▸ cx))))⟩
    exact (c.1.1 cx).elim
  exact (short (adjacent_mark du m)) ▸ du
lemma Swap.ends (r:Swap d a b) (min:FixedMin S.G S.M S.f S.C):
    r.E d.l.w∧r.E d.r.w:=by
  have ne:g.1≠g.2:=fun e=>S.G.ir _ (e ▸ S.h.mat.1 _ d.mg)
  exact ⟨gap_in_core (S:=r.scene) d.l r.off_left r.core.1.left r.core.1.right ne
    (fun m=>d.dis _ m d.r.p.ends.1) (.inl d.p.ends.1) (cy_adj S.o.1 d.l.link) (d.left_short min),
    gap_in_core (S:=r.scene) d.r r.off_right r.core.1.right r.core.1.left ne.symm
    (d.dis _ d.l.p.ends.1) (.inl d.p.ends.2) (cy_adj S.o.1 d.r.link) (d.right_short min)⟩
lemma Strip.hit (d:Strip S g x y):∃f∈S.M, d.P.e f:=by
  apply Classical.byContradiction
  intro no
  have le:score S.C S.M ≤ 1:=by
    apply only_one (f:=g) (matching_nd S.h.mat)
    intro i m e
    apply Classical.byContradiction
    intro ne
    exact no ⟨i,m,d.kept _ m ne (fun eq=>S.o.2.2.1 (eq ▸ e))⟩
  have:=S.k;have:=S.one;omega
lemma Strip.chord_left (d:Strip S g x y) (min:FixedMin S.G S.M S.f S.C)
    (e:S.G.adj d.l.w u) (w:WalkIn S.M d.P x u):u=x:=by
  obtain ⟨i,m,h⟩:=d.hit
  obtain ⟨T,t,sub,_,k,_,_,_,dec⟩:=shave d.p w m h
  have l:=d.lower min d.l.p d.r.p (fun _ m=>m) (fun _ m=>m)
    t sub e (cy_adj S.o.1 d.r.link) k
  have:=d.size
  exact Classical.byContradiction fun ne=>by have:=(dec ne).2.1;omega
lemma Strip.chord_right (d:Strip S g x y) (min:FixedMin S.G S.M S.f S.C)
    (e:S.G.adj d.r.w u) (w:WalkIn S.M d.P y u):u=y:=by
  obtain ⟨i,m,h⟩:=d.hit
  obtain ⟨T,t,sub,_,k,_,_,_,dec⟩:=shave (revP d.p) w m h
  have l:=d.lower min d.l.p d.r.p (fun _ m=>m) (fun _ m=>m)
    (revP t) sub (cy_adj S.o.1 d.l.link) e k
  have:=d.size
  exact Classical.byContradiction fun ne=>by have:=(dec ne).2.1;omega
end LW.Block.Scene
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b u v:V n} {P Q:Trc n}
  {d:Strip S g x y}
def Common (S:Scene n) (x:V n):=S.C.v x∧∀a, S.D a → S.G.adj a x
lemma other (S:Scene n) (a:V n):∃b, S.D b∧b≠a:=by
  by_cases e:S.f.1=a
  · exact ⟨_,S.core.1.right,fun k=>S.ne (e.trans k.symm)⟩
  exact ⟨_,S.core.1.left,e⟩
lemma Common.only (h:S.Common x) (da:S.D a) (e:S.G.adj a y)
    (s:OnSegment S.G S.M S.C x y):x=y:=by
  obtain ⟨b,m,ne⟩:=S.other a
  exact separate m da ne _ _ (init ⟨h.1,.inl (h.2 b m)⟩) (init ⟨s.2.1,.inl e⟩) s
lemma common_of_unique (da:S.D a) (cx:S.C.v x) (ax:S.G.adj a x)
    (only:∀i, S.G.adj a i → OnSegment S.G S.M S.C x i → i=x):S.Common x:=by
  obtain ⟨L,len,all,_⟩:=rows S
  obtain ⟨T⟩:=allocate S L
  have t:=tight T len all
  obtain ⟨r,m,v⟩:=all x cx
  by_cases big:Big S r
  · obtain ⟨b,db,i,j,ne,l,k,p,q⟩:=big
    have eq:b=a:=by
      apply Classical.byContradiction
      intro e
      have s:=separate da db (Ne.symm e)
      have z:S.marks a x:=init ⟨cx,.inl ax⟩
      exact ne ((s _ _ z p.1 (r.seg S.o.1 v l)).symm.trans (s _ _ z q.1 (r.seg S.o.1 v k)))
    subst b
    exact (ne ((only _ (t.adj da p) (r.seg S.o.1 v l)).trans
      (only _ (t.adj da q) (r.seg S.o.1 v k)).symm)).elim
  obtain ⟨i,h,vi⟩:=T.single r m big
  have z:∀b, S.D b → S.G.adj b i:=fun b db=>
    t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr h))))
  exact ⟨cx,only i (z a da) (r.seg S.o.1 v vi) ▸ z⟩
lemma seg_ind {G:Graph n} {C:Trc n} {M:Mat n} {A:Reg n}
    (s:OnSegment G M C x y) (start:A x)
    (step:∀i j, A i → C.e (i,j) → Free M i j → A j):A y:=by
  obtain ⟨cx,cy,_,p⟩:=s;clear cx cy
  induction p with
  | one=>exact start
  | join _ _ e _ l r=>exact r (step _ _ (l start) e.2 e.1.2)
lemma seg_parts {G:Graph n} {C:Trc n} {M:Mat n} {f:Edge n}
    (p:Path G.adj x y P) (q:Path G.adj a b Q) (off:Apart P.v Q.v)
    (mf:f∈M) (mg:g∈M) (hp:P.e f) (hq:Q.e g)
    (edges:∀i, C.e i → P.e i∨Q.e i∨Same i x a∨Same i y b)
    (s:OnSegment G M C x u):WalkIn M P x u∨WalkIn M Q a u:=by
  apply seg_ind (A:=fun i=>WalkIn M P x i∨WalkIn M Q a i) s (.inl (fun _ h _=>h))
  intro i j h e fr
  have l:WalkIn M P x i → P.v i:=fun z=>z P.v p.ends.1 (fun _ _ _ m _=>(p.inc m).2)
  have r:WalkIn M Q a i → Q.v i:=fun z=>z Q.v q.ends.1 (fun _ _ _ m _=>(q.inc m).2)
  rcases edges _ e with k|k|(⟨ij,jj⟩|⟨ij,jj⟩)|(⟨ij,jj⟩|⟨ij,jj⟩)
  · have w:=h.resolve_right (fun z=>off _ (p.inc k).1 (r z))
    exact .inl (fun A m t=>t _ _ (w A m t) k fr)
  · have w:=h.resolve_left (fun z=>off _ (l z) (q.inc k).1)
    exact .inr (fun A m t=>t _ _ (w A m t) k fr)
  · exact .inr (fun A m _=>(show j=a from jj).symm ▸ m)
  · exact .inl (fun A m _=>(show j=x from jj).symm ▸ m)
  · change i=y at ij;subst i
    exact (barrier p mf hp (h.resolve_right (fun z=>off _ p.ends.2 (r z)))).elim
  change i=b at ij;subst i
  exact (barrier q mg hq (h.resolve_left (fun z=>off _ (l z) q.ends.2))).elim
lemma Swap.left_common (r:Swap d a b) (min:FixedMin S.G S.M S.f S.C)
    (h:S.Common x):r.scene.Common x:=by
  have w:=(r.ends min).1
  apply common_of_unique (S:=r.scene) w (.inl d.p.ends.1) (cy_adj S.o.1 d.l.link)
  intro i e s
  obtain ⟨f,m,hf⟩:=d.hit
  have off:Apart d.P.v r.Q.v:=fun _ v k=>S.core.1.off _ (r.sub _ k) (d.sub _ v)
  rcases seg_parts d.p r.q off m S.mf hf r.hit (fun _ e=>by
      rcases e with (l|l|l)|l
      · exact .inl l
      · exact .inr (.inl l)
      · exact .inr (.inr (.inr l))
      exact .inr (.inr (.inl l))) s with z|z
  · exact d.chord_left min e z
  have qi:=z r.Q.v r.q.ends.1 (fun _ _ _ k _=>(r.q.inc k).2)
  have eq:=h.only (r.sub _ qi) (S.G.sym e) (d.l.seg S.o.1 d.l.p.ends.2)
  exact (d.l.out (Eq.mp (congrArg d.l.U.v eq.symm) d.l.p.ends.2)).elim
lemma Swap.right_common (r:Swap d a b) (min:FixedMin S.G S.M S.f S.C)
    (h:S.Common y):r.scene.Common y:=by
  have w:=(r.ends min).2
  apply common_of_unique (S:=r.scene) w (.inl d.p.ends.2) (cy_adj S.o.1 d.r.link)
  intro i e s
  obtain ⟨f,m,hf⟩:=d.hit
  have off:Apart d.P.v r.Q.v:=fun _ v k=>S.core.1.off _ (r.sub _ k) (d.sub _ v)
  rcases seg_parts (revP d.p) (revP r.q) off m S.mf hf r.hit (fun _ e=>by
      rcases e with (l|l|l)|l
      · exact .inl l
      · exact .inr (.inl l)
      · exact .inr (.inr (.inl l))
      exact .inr (.inr (.inr l))) s with z|z
  · exact d.chord_right min e z
  have qi:=z r.Q.v r.q.ends.2 (fun _ _ _ k _=>(r.q.inc k).2)
  have eq:=h.only (r.sub _ qi) (S.G.sym e) (d.r.seg S.o.1 d.r.p.ends.2)
  exact (d.r.out (Eq.mp (congrArg d.r.U.v eq.symm) d.r.p.ends.2)).elim
end LW.Block.Scene
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {x y a b i j:V n}
def Mark (S:Scene n) (i:V n):=∃a, S.D a∧S.rim a i
def Reserve (S:Scene n) (x y i:V n):=
  S.Mark i∧¬OnSegment S.G S.M S.C y i∧
    ∀z, z=x∨z=y → Access46 S.G S.D S.f i z
lemma private_mark (da:S.D a):
    ∃i, S.rim a i∧∀b, S.D b → S.G.adj b i → b=a:=by
  obtain ⟨L,T,t⟩:=select_tight S
  obtain ⟨r,_,i,j,ne,vi,vj,m,k⟩:=T.occurrence a (t.names _ da)
  refine ⟨i,m,?_⟩
  intro b db e
  apply Classical.byContradiction
  intro h
  exact ne (separate db da h _ _ (init ⟨marked m.1,.inl e⟩) k.1 (r.seg S.o.1 vi vj))
lemma access_of (da:S.D a) (db:S.D b) (ne:a≠b)
    (m:S.rim a i) (e:S.G.adj b x):Access46 S.G S.D S.f i x:=by
  obtain ⟨P,p,h,k⟩:=S.core.1.join _ _ da db ne
  exact ⟨_,_,_,p,h,k,S.G.sym (adjacent_mark da m.1),e⟩
lemma reserve_of (cx:S.Common x) (da:S.D a) (m:S.rim a i)
    (db:S.D b) (ne:a≠b) (e:S.G.adj b y) (cy:S.C.v y) (d:i≠y):
    S.Reserve x y i:=by
  refine ⟨⟨_,da,m⟩,fun s=>d (separate da db ne _ _ m.1 (init ⟨cy,.inl e⟩)
    (seg_sym S.o.1 s)),?_⟩
  rintro z (rfl|rfl)
  · exact access_of da db ne m (cx.2 _ db)
  exact access_of da db ne m e
lemma add_private {A:Reg n} (K L:List (V n)) (dk:K.Nodup) (dl:L.Nodup)
    (sub:∀i∈K, A i) (good:∀a∈L, S.D a∧
      ∀i, S.rim a i → (∀b, S.D b → S.G.adj b i → b=a) → A i)
    (dis:∀i∈K, ∀a∈L, S.rim a i → (∀b, S.D b → S.G.adj b i → b=a) → False):
    K.length + L.length ≤ (enum A).length:=by
  induction L generalizing K with
  | nil=>simpa using length_le dk (R:=enum A) (fun i m=>mem.mpr (sub _ m))
  | cons a L ih=>
    obtain ⟨na,nd⟩:=List.nodup_cons.mp dl
    obtain ⟨da,h⟩:=good _ (List.mem_cons_self ..)
    obtain ⟨i,r,z⟩:=private_mark da
    have ni:i∉K:=fun m=>dis _ m _ (List.mem_cons_self ..) r z
    have aux:=ih (i::K) (List.nodup_cons.mpr ⟨ni,dk⟩) nd (by
      intro j m
      rcases List.mem_cons.mp m with rfl|k
      · exact h _ r z
      exact sub _ k) (fun _ m=>good _ (List.mem_cons_of_mem _ m)) (by
        intro j m b v u p
        rcases List.mem_cons.mp m with rfl|k
        · exact na ((p _ da (adjacent_mark da r.1)).symm ▸ v)
        exact dis _ k _ (List.mem_cons_of_mem _ v) u p)
    simp only [List.length_cons] at aux ⊢
    omega
lemma reserve_lower (cx:S.Common x) (cy:S.C.v y) (db:S.D b) (e:S.G.adj b y):
    score S.C S.M ≤ (enum (S.Reserve x y)).length:=by
  obtain ⟨a,da,ne⟩:=S.other b
  obtain ⟨L,T,t⟩:=select_tight S
  let J:=(enum S.D).erase a
  let K:=enum (S.rim a)
  have len:J.length=(enum S.D).length-1:=List.length_erase_of_mem (mem.mpr da)
  have j:∀c∈J, S.D c∧c≠a:=by
    intro c m
    exact ⟨mem.mp (List.mem_of_mem_erase m),fun h=>(nd S.D).not_mem_erase (h ▸ m)⟩
  have z:b∈J:=(List.mem_erase_of_ne ne.symm).mpr (mem.mpr db)
  have size:K.length=score S.C S.M + 2 - (enum S.D).length:=t.size _ da
  have:=S.two
  by_cases hy:y∈K
  · have ay:=adjacent_mark da (mem.mp hy).1
    have h:(K.erase y).length + J.length ≤ (enum (S.Reserve x y)).length:=by
      apply add_private (S:=S) _ _ ((nd _).erase _) ((nd _).erase _)
      · intro i m
        exact reserve_of cx da (mem.mp (List.mem_of_mem_erase m)) db ne e cy
          (fun eq=>(nd _).not_mem_erase (eq ▸ m))
      · intro c m
        obtain ⟨dc,n⟩:=j _ m
        exact ⟨dc,fun i r p=>reserve_of cx dc r da n ay cy
          (fun eq=>n (p _ da (eq.symm ▸ ay)).symm)⟩
      intro i m c l _ p
      exact (j _ l).2 (p _ da (adjacent_mark da (mem.mp (List.mem_of_mem_erase m)).1)).symm
    rw [List.length_erase_of_mem hy] at h
    omega
  have h:K.length + (J.erase b).length ≤ (enum (S.Reserve x y)).length:=by
    apply add_private (S:=S) _ _ (nd _) (((nd _).erase _).erase _)
    · intro i m
      exact reserve_of cx da (mem.mp m) db ne e cy (fun eq=>hy (eq ▸ m))
    · intro c m
      have dc:=(j _ (List.mem_of_mem_erase m)).1
      have n:c≠b:=fun eq=>((nd S.D).erase a).not_mem_erase (eq ▸ m)
      exact ⟨dc,fun i r p=>reserve_of cx dc r db n e cy
        (fun eq=>n (p _ db (eq.symm ▸ e)).symm)⟩
    intro i m c l _ p
    exact (j _ (List.mem_of_mem_erase l)).2 (p _ da (adjacent_mark da (mem.mp m).1)).symm
  rw [List.length_erase_of_mem z] at h
  omega
end LW.Block.Scene
namespace LW.Block
open HopOne Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {P C:Trc n} {x y a b i j:V n}
  {A B:Reg n} {S:Scene n} {g:Edge n}
def Row.lift (r:Row G M P) (sub:∀i, P.v i → C.v i) (e:∀i, P.e i → C.e i):
    Row G M C:=⟨_,_,_,r.p,fun _ m=>sub _ (r.inside _ m),
      fun _ m=>⟨e _ (r.street _ m).1,(r.street _ m).2⟩⟩
lemma Row.connect (r:Row G M P) (p:Path G.adj a b P) (u:r.P.v i) (v:r.P.v j):
    ∃Q, Path (AlongFree M P) i j Q:=by
  let D:Graph n:={
    adj:=AlongFree M P
    sym:=by
      intro i j h
      obtain ⟨x,y,U,W,o,_,_,_,eq⟩:=splitEdge p h.1
      refine ⟨?_,fun _ m e=>h.2 _ m (flip.mp e)⟩
      rw [eq]
      exact .inr (.inr (o.elim (fun m=>.inr ⟨m.2,m.1⟩) (fun m=>.inl ⟨m.2,m.1⟩)))
    ir:=fun i h=>G.ir i (path_adj p h.1) }
  have t:Path D.adj r.a r.b r.P:=(along (M:=M) r.p (fun _ e=>(r.street _ e).1)
    (fun f m h=>(r.street _ h).2 f m (.inl ⟨rfl,rfl⟩))).mono (fun _ _ h=>⟨h.2,h.1.2⟩)
  obtain ⟨_,l⟩:=start_restrict t u
  obtain ⟨_,k⟩:=start_restrict t v
  exact path_chain (G:=D) (revP l) k
namespace Scene
variable {d:Strip S g x y}
lemma Strip.fewer (d:Strip S g x y):score d.P S.M + 1 ≤ score S.C S.M:=by
  have ng:¬d.P.e g:=fun e=>d.left _ d.l.p.ends.1 (d.p.inc e).1
  have nf:¬d.P.e S.f:=fun e=>S.o.2.2.1 (d.edge _ e)
  have l:=count_le d.P S.M
  have:=S.one
  have lt:score d.P S.M≠S.M.length:=fun e=>ng (full_iff.mp e _ d.mg)
  have ne:score d.P S.M + 1≠S.M.length:=by
    intro e
    obtain ⟨_,_,_,h⟩:=missing e
    exact S.o.2.2.1 (((h _ d.mg ng).trans (h _ S.mf nf).symm) ▸ d.seen)
  omega
lemma row_capacity (r:Row S.G S.M S.C) (h:∀i, A i → S.Mark i):
    ∃L:List (V n), L.length ≤ 2∧∀i, r.P.v i → A i → i∈L:=by
  by_cases m:∃i, r.P.v i∧A i
  · obtain ⟨i,v,t⟩:=m
    obtain ⟨a,da,k⟩:=h _ t
    obtain ⟨j,l,_,_,_,_,all⟩:=two_rims r v k
    refine ⟨[j,l],by simp,?_⟩
    intro z w u
    obtain ⟨b,db,e⟩:=h _ u
    by_cases eq:a=b
    · subst b;simpa using all _ w e
    have zz:=separate da db eq _ _ k.1 e.1 (r.seg S.o.1 v w)
    subst z;simpa using all _ v k
  exact ⟨[],by simp,fun i v t=>(m ⟨i,v,t⟩).elim⟩
def Limited (r:Row G M P) (A B:Reg n):=
  ∃L R:List (V n), L.length + R.length ≤ 2∧
    (∀i, r.P.v i → A i → i∈L)∧(∀i, r.P.v i → B i → i∈R)
lemma combine (r:Row G M P)
    (l:∃L:List (V n), L.length ≤ 2∧∀i, r.P.v i → A i → i∈L)
    (k:∃L:List (V n), L.length ≤ 2∧∀i, r.P.v i → B i → i∈L)
    (eq:∀i j, r.P.v i → r.P.v j → A i → B j → i=j):Limited r A B:=by
  by_cases h:∃i, r.P.v i∧A i
  · obtain ⟨i,v,t⟩:=h
    by_cases u:∃j, r.P.v j∧B j
    · obtain ⟨j,w,z⟩:=u
      exact ⟨[j],[i],by simp,fun _ m a=>List.mem_singleton.mpr (eq _ _ m w a z),
        fun _ m b=>List.mem_singleton.mpr (eq _ _ v m t b).symm⟩
    obtain ⟨L,h,a⟩:=l
    exact ⟨L,[],by simpa using h,a,fun _ m b=>(u ⟨_,m,b⟩).elim⟩
  obtain ⟨R,u,b⟩:=k
  exact ⟨[],R,by simpa using u,fun _ m a=>(h ⟨_,m,a⟩).elim,b⟩
lemma capacity (L:List (Row G M P)) (small:∀r∈L, Limited r A B)
    (empty:∀r∈L, r.P.v y → ∀i, r.P.v i → ¬A i∧¬B i):
    ∃U W:List (V n), U.length + W.length ≤ 2*L.length∧
      ((∃r∈L, r.P.v y) → U.length + W.length < 2*L.length)∧
      ∀r∈L, ∀i, r.P.v i → (A i → i∈U)∧(B i → i∈W):=by
  induction L with
  | nil=>exact ⟨[],[],by simp⟩
  | cons r L ih=>
    obtain ⟨U,W,le,lt,h⟩:=ih (fun _ m=>small _ (List.mem_cons_of_mem _ m))
      (fun _ m=>empty _ (List.mem_cons_of_mem _ m))
    by_cases v:r.P.v y
    · refine ⟨U,W,by simp only [List.length_cons];omega,fun _=>by simp only [List.length_cons];omega,?_⟩
      intro j m i w
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨a,b⟩:=empty _ (List.mem_cons_self ..) v _ w
        exact ⟨fun e=>(a e).elim,fun e=>(b e).elim⟩
      exact h _ m _ w
    obtain ⟨D,E,t,d,e⟩:=small _ (List.mem_cons_self ..)
    refine ⟨D++U,E++W,by simp only [List.length_append,List.length_cons];omega,?_,?_⟩
    · rintro ⟨j,m,w⟩
      have:=lt ⟨j,(List.mem_cons.mp m).resolve_left (fun eq=>v (eq ▸ w)),w⟩
      simp only [List.length_append,List.length_cons];omega
    intro j m i w
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨fun a=>List.mem_append.mpr (.inl (d _ w a)),fun b=>List.mem_append.mpr (.inl (e _ w b))⟩
    exact ⟨fun a=>List.mem_append.mpr (.inr ((h _ m _ w).1 a)),
      fun b=>List.mem_append.mpr (.inr ((h _ m _ w).2 b))⟩
end Scene
end LW.Block
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b u v i j:V n} {P:Trc n}
  {d:Strip S g x y}
lemma no_cross (du:S.D u) (c:S.C.v x):Free S.M x u:=by
  intro f m o
  rcases S.o.2.1 f m with e|z
  · have t:=S.o.1.inc e
    exact S.core.1.off _ du (o.elim (fun h=>h.2 ▸ t.2) (fun h=>h.1 ▸ t.1))
  exact o.elim (fun h=>z.1 (h.1.symm ▸ c)) (fun h=>z.2 (h.2.symm ▸ c))
lemma extend_gap {G:Graph n} {M:Mat n} {C:Trc n}
    (p:Path G.adj a b P) (e:G.adj x a) (off:¬P.v x)
    (f:Free M x a) (link:C.e (x,a)) (cy:Cycle G.adj C)
    (sub:∀i, P.e i → C.e i) (none:∀i∈M, ¬P.e i) (m:P.v u):
    OnSegment G M C x u:=by
  have l:=(along p sub none)
  have h:=(Path.one _).join l (b:=x) ⟨⟨e,f⟩,link⟩
    (fun j v k=>off ((show j=x from v) ▸ k))
  have t:C.v u:=by
    obtain ⟨_,q⟩:=start_restrict h (.inr m)
    have aux:∀{i j Q}, Path (fun i j=>Minus G M i j∧C.e (i,j)) i j Q → C.v i → C.v j:=by
      intro i j Q z
      induction z with
      | one=>exact id
      | join _ _ a _ _ r=>exact fun _=>r (cy.inc a.2).2
    exact aux q (cy.inc link).1
  exact ⟨(cy.inc link).1,t,start_restrict h (.inr m)⟩
def Covered (S:Scene n) (P:Trc n) (x y:V n):=
  ∀i, S.C.v i → P.v i∨OnSegment S.G S.M S.C x i∨OnSegment S.G S.M S.C y i
lemma Strip.covered (d:Strip S g x y):S.Covered d.P x y:=by
  intro i m
  rcases d.all _ m with l|r|z
  · exact .inr (.inl (d.l.seg S.o.1 l))
  · exact .inr (.inr (d.r.seg S.o.1 r))
  exact .inl z
lemma Swap.covered (r:Swap d a b):r.scene.Covered d.P x y:=by
  have only:∀i∈S.M, r.Q.e i → i=S.f:=by
    intro i m e
    exact S.o.2.2.2 i m (fun k=>S.core.1.off _ (r.sub _ (r.q.inc e).1) (S.o.1.inc k).1)
  have sep:=r.common_path.1
  have fx:=no_cross (r.sub _ r.q.ends.1) (d.sub _ d.p.ends.1)
  have fy:=no_cross (r.sub _ r.q.ends.2) (d.sub _ d.p.ends.2)
  intro i m
  rcases (show d.P.v i∨r.Q.v i from m) with z|z
  · exact .inl z
  right
  have cy:=r.om.1
  have l:r.scene.C.e (x,a):=.inr (.inl ⟨rfl,rfl⟩)
  have k:r.scene.C.e (y,b):=.inl (.inr (.inr (.inl ⟨rfl,rfl⟩)))
  have ed:∀j, r.Q.e j → r.scene.C.e j:=fun _ e=>.inl (.inr (.inl e))
  have nx:¬r.Q.v x:=fun v=>sep _ d.p.ends.1 (r.sub _ v)
  have ny:¬r.Q.v y:=fun v=>sep _ d.p.ends.2 (r.sub _ v)
  obtain ⟨s,t,U,W,o,p,q,dis,eq⟩:=splitEdge r.q r.hit
  rw [eq] at only z ed nx ny
  rcases (show U.v i∨W.v i from z) with h|h
  · left
    apply extend_gap p r.xa (fun v=>nx (.inl v)) fx l cy (fun _ v=>ed _ (.inl v)) _ h
    intro j m e
    have same:Same j s t:=(only j m (.inl e)).symm ▸ o
    exact dis _ (same.elim (fun h=>h.2 ▸ (p.inc e).2) (fun h=>h.1 ▸ (p.inc e).1)) q.ends.1
  right
  apply extend_gap (revP q) (S.G.sym r.by') (fun v=>ny (.inr v)) fy k cy
    (fun _ v=>ed _ (.inr (.inl v))) _ h
  intro j m e
  have same:Same j s t:=(only j m (.inr (.inl e))).symm ▸ o
  exact dis _ p.ends.2 (same.elim (fun h=>h.1 ▸ (q.inc e).1) (fun h=>h.2 ▸ (q.inc e).2))
lemma reserve_path (h:S.Covered P x y) (cx:S.Common x) (px:P.v x)
    (m:S.Reserve x y i):P.v i:=by
  obtain ⟨a,da,r⟩:=m.1
  rcases h _ (marked r.1) with v|v|v
  · exact v
  · exact cx.only da (adjacent_mark da r.1) v ▸ px
  exact (m.2.1 v).elim
lemma Covered.flip (h:S.Covered P x y):S.Covered P y x:=
  fun i m=>(h _ m).imp_right Or.symm
lemma Swap.compare (r:Swap d a b) (cu:S.Common u) (cu':r.scene.Common u)
    (ord:(u=x∧v=y)∨(u=y∧v=x))
    (l:∃t, S.D t∧S.G.adj t v)
    (k:∃t, r.E t∧S.G.adj t v):False:=by
  let A:=S.Reserve u v
  let B:=r.scene.Reserve u v
  have sub:∀i, d.P.v i → r.scene.C.v i:=fun _ m=>.inl m
  have ed:∀i, d.P.e i → r.scene.C.e i:=fun _ m=>.inl (.inl m)
  have pv:d.P.v v:=ord.elim (fun e=>e.2.symm ▸ d.p.ends.2) (fun e=>e.2.symm ▸ d.p.ends.1)
  have pu:d.P.v u:=ord.elim (fun e=>e.1.symm ▸ d.p.ends.1) (fun e=>e.1.symm ▸ d.p.ends.2)
  obtain ⟨t,dt,tv⟩:=l
  obtain ⟨s,ds,sv⟩:=k
  have lo:score S.C S.M ≤ (enum A).length:=reserve_lower cu (d.sub _ pv) dt tv
  have ro:score r.scene.C r.scene.M ≤ (enum B).length:=reserve_lower cu' (sub _ pv) ds sv
  have size:score r.scene.C r.scene.M + 1=S.M.length:=r.scene.one
  have cv:S.Covered d.P u v∧r.scene.Covered d.P u v:=by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨d.covered,r.covered⟩
    exact ⟨d.covered.flip,r.covered.flip⟩
  have ends:∀j, j=x∨j=y → j=u∨j=v:=by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun _ m=>m
    exact fun _ m=>m.symm
  obtain ⟨L,len,all,_⟩:=path_rows (M:=S.M) d.p (fun _ m=>m) (fun _ m=>m)
  have small:∀z∈L, Limited z A B:=by
    intro z _
    apply combine z (row_capacity (S:=S) (z.lift d.sub d.edge) (A:=A) (fun _ m=>m.1))
      (row_capacity (S:=r.scene) (z.lift sub ed) (A:=B) (fun _ m=>m.1))
    intro i j vi vj mi mj
    apply Classical.byContradiction
    intro ne
    obtain ⟨_,p⟩:=z.connect d.p vi vj
    obtain ⟨h⟩:=retained_ring d.p r.common_path.1 r.common_path.2.1 r.disjoint
      r.common_path.2.2 p ne (fun _ e=>mi.2.2 _ (ends _ e)) (fun _ e=>mj.2.2 _ (ends _ e))
    exact S.mx.1 (ring_cycle h)
  have empty:∀z∈L, z.P.v v → ∀i, z.P.v i → ¬A i∧¬B i:=by
    intro z _ hv i m
    exact ⟨fun h=>h.2.1 ((z.lift d.sub d.edge).seg S.o.1 hv m),
      fun h=>h.2.1 ((z.lift sub ed).seg r.om.1 hv m)⟩
  obtain ⟨U,W,_,lt,h⟩:=capacity L small empty
  have lt':=lt (all _ pv)
  have la:(enum A).length ≤ U.length:=by
    apply length_le (nd _)
    intro i m
    obtain ⟨z,hz,t⟩:=all i (reserve_path cv.1 cu pu (mem.mp m))
    exact (h _ hz _ t).1 (mem.mp m)
  have lb:(enum B).length ≤ W.length:=by
    apply length_le (nd _)
    intro i m
    obtain ⟨z,hz,t⟩:=all i (reserve_path cv.2 cu' pu (mem.mp m))
    exact (h _ hz _ t).2 (mem.mp m)
  have:=S.one;have:=d.fewer
  omega
lemma Swap.no_common (r:Swap d a b) (min:FixedMin S.G S.M S.f S.C):
    ¬S.Common x∧¬S.Common y:=by
  obtain ⟨l,k⟩:=r.ends min
  exact ⟨fun h=>r.compare h (r.left_common min h) (.inl ⟨rfl,rfl⟩)
    ⟨_,r.sub _ r.q.ends.2,r.by'⟩ ⟨_,k,cy_adj S.o.1 d.r.link⟩,
    fun h=>r.compare h (r.right_common min h) (.inr ⟨rfl,rfl⟩)
    ⟨_,r.sub _ r.q.ends.1,S.G.sym r.xa⟩ ⟨_,l,cy_adj S.o.1 d.l.link⟩⟩
end LW.Block.Scene
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b u v i j:V n}
def Has (S:Scene n) (x:V n):=∃i, OnSegment S.G S.M S.C x i∧S.Common i
noncomputable def weight (S:Scene n) (x:V n):=
  if S.Common x then 0 else if S.Has x then 2 else 1
lemma Has.move (h:S.Has x) (s:OnSegment S.G S.M S.C x y):S.Has y:=by
  obtain ⟨_,m,t⟩:=h
  exact ⟨_,segment_chain S.o.1 s m,t⟩
lemma Common.has (h:S.Common x):S.Has x:=⟨_,segment_self h.1,h⟩
lemma row_sum (L:List (Cell S)) (nd:(ends L).Nodup):
    2*L.length ≤ ((ends L).map S.weight).sum:=by
  induction L with
  | nil=>simp [ends,pairsEnds]
  | cons r L ih=>
    change (r.a::r.b::ends L).Nodup at nd
    obtain ⟨n,m⟩:=List.nodup_cons.mp nd
    have ne:r.a≠r.b:=fun e=>n (List.mem_cons.mpr (.inl e))
    have t:=ih (List.nodup_cons.mp m).2
    have s:=r.seg S.o.1 r.p.ends.1 r.p.ends.2
    have l:2 ≤ S.weight r.a + S.weight r.b:=by
      by_cases a:S.Common r.a
      · have b:¬S.Common r.b:=fun h=>ne (a.only S.core.1.left (h.2 _ S.core.1.left) s)
        simp [weight,a,b,a.has.move s]
      by_cases b:S.Common r.b
      · simp [weight,a,b,b.has.move (seg_sym S.o.1 s)]
      simp only [weight,if_neg a,if_neg b];split <;> split <;> omega
    change 2*(L.length+1) ≤ S.weight r.a + (S.weight r.b + ((ends L).map S.weight).sum)
    omega
lemma edge_sum (F:V n → Nat) (g:Edge n) (M:Mat n)
    (le:∀i∈M, i≠g → F i.1 + F i.2 ≤ 2):
    ((usedEnds g M).map F).sum ≤ (usedEnds g M).length∧
      (((usedEnds g M).map F).sum=(usedEnds g M).length → 
        ∀i∈M, i≠g → F i.1 + F i.2=2):=by
  induction M with
  | nil=>simp [usedEnds]
  | cons i M ih=>
    obtain ⟨l,h⟩:=ih (fun j m=>le _ (List.mem_cons_of_mem _ m))
    by_cases e:i=g
    · subst i
      simp only [usedEnds,List.flatMap_cons,if_pos rfl,List.nil_append] at *
      refine ⟨l,?_⟩
      intro eq j m n
      exact h eq _ ((List.mem_cons.mp m).resolve_left n) n
    have t:=le _ (List.mem_cons_self ..) e
    have eq:usedEnds g (i::M)=i.1::i.2::usedEnds g M:=by simp [usedEnds,e]
    rw [eq];simp only [List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨by omega,?_⟩
    intro s j m n
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact h (by omega) j m n
lemma port (cx:S.C.v x) (no:¬S.Common x):
    ∃i a, i≠x∧OnSegment S.G S.M S.C x i∧S.D a∧S.G.adj a i:=by
  obtain ⟨L,len,all,_⟩:=rows S
  obtain ⟨T⟩:=allocate S L
  have t:=tight T len all
  obtain ⟨r,m,v⟩:=all x cx
  by_cases big:Big S r
  · obtain ⟨a,d,i,j,ne,l,k,p,q⟩:=big
    by_cases h:i=x
    · exact ⟨j,a,fun e=>ne (h.trans e.symm),r.seg S.o.1 v k,d,t.adj d q⟩
    exact ⟨i,a,h,r.seg S.o.1 v l,d,t.adj d p⟩
  obtain ⟨i,h,vi⟩:=T.single r m big
  have z:S.Common i:=⟨T.valid _ h,fun b db=>
    t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr h))))⟩
  exact ⟨i,_,fun e=>no (e ▸ z),r.seg S.o.1 v vi,S.core.1.left,z.2 _ S.core.1.left⟩
lemma cannot (min:FixedMin S.G S.M S.f S.C) (mg:g∈S.M) (e:S.C.e g)
    (l:¬S.Common g.1) (r:¬S.Common g.2):¬S.Has g.1∧¬S.Has g.2:=by
  obtain ⟨x,a,nx,sx,da,ax⟩:=port (S.o.1.inc e).1 l
  obtain ⟨y,b,ny,sy,db,by'⟩:=port (S.o.1.inc e).2 r
  obtain ⟨d⟩:=strip mg e sx sy nx ny
  constructor
  · rintro ⟨i,s,h⟩
    have eq:=h.only da ax (segment_chain S.o.1 s sx)
    subst i
    obtain ⟨c,dc,n⟩:=S.other b
    obtain ⟨t⟩:=d.swap dc db n (h.2 _ dc) by'
    exact (t.no_common min).1 h
  rintro ⟨i,s,h⟩
  have eq:=h.only db by' (segment_chain S.o.1 s sy)
  subst i
  obtain ⟨c,dc,n⟩:=S.other a
  obtain ⟨t⟩:=d.swap da dc n.symm ax (h.2 _ dc)
  exact (t.no_common min).2 h
lemma edge_has (min:FixedMin S.G S.M S.f S.C) (mg:g∈S.M) (e:S.C.e g):
    S.Has g.1↔S.Has g.2:=by
  have bound:∀i∈S.M, i≠S.f → S.weight i.1 + S.weight i.2 ≤ 2:=by
    intro i m n
    have z:S.C.e i:=Classical.byContradiction (fun h=>n (S.o.2.2.2 _ m h))
    by_cases l:S.Common i.1
    · simp only [weight,if_pos l];split <;> simp <;> split <;> omega
    by_cases r:S.Common i.2
    · simp only [weight,if_neg l,if_pos r];split <;> omega
    obtain ⟨a,b⟩:=cannot min m z l r
    simp [weight,l,r,a,b]
  obtain ⟨L,len,_,p⟩:=rows S
  have lo:=row_sum (S:=S) L (p.nodup_iff.mp (used_nd S.h.mat _))
  obtain ⟨le,h⟩:=edge_sum _ _ _ bound
  rw [← sum_perm (p.map S.weight)] at lo
  have eq:=p.length_eq.trans (ends_len L)
  have w:=h (by omega) g mg (fun z=>S.o.2.2.1 (z ▸ e))
  by_cases l:S.Common g.1
  · exact iff_of_true l.has (by
      apply Classical.byContradiction;intro n
      have r:¬S.Common g.2:=fun t=>n t.has
      simp [weight,l,r,n] at w)
  by_cases r:S.Common g.2
  · exact iff_of_true (by
      apply Classical.byContradiction;intro n
      simp [weight,l,r,n] at w) r.has
  exact iff_of_false (cannot min mg e l r).1 (cannot min mg e l r).2
lemma no_common (min:FixedMin S.G S.M S.f S.C) (x:V n):¬S.Common x:=by
  intro h
  have step:∀i j, S.C.e (i,j) → (S.Has i↔S.Has j):=by
    intro i j e
    by_cases f:Free S.M i j
    · have t:=cy_adj S.o.1 e
      have v:=S.o.1.inc e
      have d:Apart (point i).v (point j).v:=fun z a b=>
        S.G.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
      have s:OnSegment S.G S.M S.C i j:=
        ⟨v.1,v.2,_,(Path.one _).join (.one _) ⟨⟨t,f⟩,e⟩ d⟩
      exact ⟨fun k=>k.move s,fun k=>k.move (seg_sym S.o.1 s)⟩
    have m:∃g∈S.M, Same g i j:=Classical.byContradiction
      (fun n=>f (fun g mg o=>n ⟨g,mg,o⟩))
    obtain ⟨g,mg,o⟩:=m
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact edge_has min mg e
    exact (edge_has min mg (reverse_cycle S.o.1 e)).symm
  have go:∀{a b P}, Path S.G.adj a b P → (∀f, P.e f → S.C.e f) → 
      ∀i, P.v i → (S.Has a↔S.Has i):=by
    intro a b P p
    induction p with
    | one=>intro e i m;rw [show i=_ from m]
    | @join a b c d U W l r _ _ ih jh=>
      intro sub i m
      have t:=ih (fun _ k=>sub _ (.inl k))
      rcases (show U.v i∨W.v i from m) with v|v
      · exact t _ v
      exact (t _ l.ends.2).trans ((step b c (sub _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))).trans
        (jh (fun _ k=>sub _ (.inr (.inl k))) _ v))
  obtain ⟨a,b,P,p,_,_,eq⟩:=S.o.1
  have all:∀i, S.C.v i → S.Has i:=by
    have t:=go p (by rw [eq];exact fun _ m=>.inl m)
    have v:=h.1;rw [eq] at v
    intro i m;rw [eq] at m
    exact (t _ m).mp ((t _ v).mpr h.has)
  obtain ⟨z,m,only⟩:=private_mark S.core.1.left
  obtain ⟨j,s,k⟩:=all z (marked m.1)
  have e:=k.only S.core.1.left (adjacent_mark S.core.1.left m.1) (seg_sym S.o.1 s)
  subst j
  exact S.ne (only _ S.core.1.right (k.2 _ S.core.1.right)).symm
lemma no_shared_two (min:FixedMin S.G S.M S.f S.C) (two:(enum S.D).length=2):
    ¬Shared S.G S.f:=by
  have p:=Tight.pair_of_two (S:=S) two
  rintro ⟨i,l,r⟩
  by_cases h:S.C.v i
  · exact no_common min i ⟨h,fun _ m=>(p.2.2.2 _ m).elim (fun e=>e.symm ▸ l) (fun e=>e.symm ▸ r)⟩
  have di:¬S.D i:=fun m=>(p.2.2.2 _ m).elim
    (fun e=>S.G.ir i (e ▸ l)) (fun e=>S.G.ir i (e ▸ r))
  have w:S.area S.f.1 i:=.inl (Board.touch_near (H:=S.aux) ⟨h,di⟩ (S.G.sym l))
  rcases loc p.1 w (S.G.sym r) with e|m|k
  · exact p.2.2.1 e.symm
  · exact S.core.1.off _ p.2.1 (marked m.1)
  exact not_core k p.2.1
end LW.Block.Scene
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b u v i j:V n}
  {d:Strip S g x y} {G:Graph n} {M:Mat n} {C P Q:Trc n}
def Middle (S:Scene n) (x y i:V n):=
  S.C.v i∧¬OnSegment S.G S.M S.C i x∧¬OnSegment S.G S.M S.C i y
lemma Middle.move (m:S.Middle x y i) (e:OnSegment S.G S.M S.C i j):
    S.Middle x y j:=
  ⟨e.2.1,fun h=>m.2.1 (segment_chain S.o.1 (seg_sym S.o.1 e) h),
    fun h=>m.2.2 (segment_chain S.o.1 (seg_sym S.o.1 e) h)⟩
lemma Middle.part (m:S.Middle x y i) (h:S.Covered P x y):P.v i:=
  (h _ m.1).resolve_right (fun t=>t.elim (fun l=>m.2.1 (seg_sym S.o.1 l))
    (fun l=>m.2.2 (seg_sym S.o.1 l)))
lemma path_internal (p:Path G.adj x y P) (cy:Cycle G.adj C)
    (sub:∀f, P.e f → C.e f) (v:P.v i) (nx:i≠x) (ny:i≠y)
    (e:C.e (i,j)):P.e (i,j):=by
  obtain ⟨a,b,ne,l,r⟩:=internal p v nx ny
  by_cases h:j=b
  · subst j;exact r
  rw [only_other cy (sub _ r) e (sub _ l) h ne];exact l
lemma one_step (cy:Cycle G.adj C) (e:C.e (i,j)) (f:Free M i j):
    OnSegment G M C i j:=by
  have v:=cy.inc e
  have t:=cy_adj cy e
  have off:Apart (point i).v (point j).v:=fun _ a b=>
    G.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
  exact ⟨v.1,v.2,_,(Path.one _).join (.one _) ⟨⟨t,f⟩,e⟩ off⟩
lemma Middle.transport (m:S.Middle x y i) (h:S.Covered P x y)
    (p:Path S.G.adj x y P) (sub:∀f, P.e f → S.C.e f)
    (cy:Cycle S.G.adj C) (vs:∀k, P.v k → C.v k) (es:∀f, P.e f → C.e f)
    (e:OnSegment S.G S.M C i j∨OnSegment S.G S.M S.C i j):
    OnSegment S.G S.M S.C i j∧OnSegment S.G S.M C i j∧
      ∃T, Path (AlongFree S.M P) i j T:=by
  let D:Graph n:={
    adj:=AlongFree S.M P
    sym:=fun a=>⟨path_flip_edge p a.1,fun _ t z=>a.2 _ t (flip.mp z)⟩
    ir:=fun k t=>S.G.ir _ (path_adj p t.1) }
  let A:Reg n:=fun k=>OnSegment S.G S.M S.C i k∧OnSegment S.G S.M C i k∧
    ∃T, Path D.adj i k T
  have step:∀k l, A k → (C.e (k,l)∨S.C.e (k,l)) → Free S.M k l → A l:=by
    rintro k l ⟨s,t,T,q⟩ z f
    have u:=m.move s
    have nx:k≠x:=fun eq=>u.2.1 (eq ▸ segment_self u.1)
    have ny:k≠y:=fun eq=>u.2.2 (eq ▸ segment_self u.1)
    have v:=u.part h
    have e:=z.elim (path_internal p cy es v nx ny) (path_internal p S.o.1 sub v nx ny)
    have a:D.adj k l:=⟨e,f⟩
    have off:Apart (point k).v (point l).v:=fun _ i j=>
      D.ir l ((show k=l from Eq.trans (Eq.symm i) j) ▸ a)
    exact ⟨segment_chain S.o.1 (seg_sym S.o.1 s) (one_step S.o.1 (sub _ e) f),
      segment_chain cy (seg_sym cy t) (one_step cy (es _ e) f),
      path_chain (G:=D) q ((Path.one _).join (.one _) a off)⟩
  have start:A i:=⟨segment_self m.1,segment_self (vs _ (m.part h)),_,.one _⟩
  exact e.elim (fun z=>seg_ind z start (fun _ _ k l=>step _ _ k (.inl l)))
    (fun z=>seg_ind z start (fun _ _ k l=>step _ _ k (.inr l)))
lemma Swap.middle (r:Swap d a b) (m:r.scene.Middle x y i):S.Middle x y i:=by
  have t:=fun j=>Middle.transport (j:=j) (S:=r.scene) m r.covered d.p (fun _ e=>.inl (.inl e))
    S.o.1 d.sub d.edge
  exact ⟨d.sub _ (m.part r.covered),fun h=>m.2.1 (t _ (.inl h)).1,
    fun h=>m.2.2 (t _ (.inl h)).1⟩
lemma Swap.back (r:Swap d a b) (m:S.Middle x y i):r.scene.Middle x y i:=by
  have t:=fun j=>Middle.transport (j:=j) m d.covered d.p d.edge r.om.1 (fun _ v=>.inl v)
    (fun _ e=>.inl (.inl e))
  exact ⟨.inl (m.part d.covered),fun h=>m.2.1 (t _ (.inl h)).1,
    fun h=>m.2.2 (t _ (.inl h)).1⟩
end LW.Block.Scene
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b u v i j:V n}
  {d:Strip S g x y}
structure Rigid (S:Scene n):Prop where
  min:FixedMin S.G S.M S.f S.C
  many:3 ≤ (enum S.D).length
lemma Rigid.rim (h:Rigid S) (da:S.D a) (cx:S.C.v x) (ax:S.G.adj a x):
    S.rim a x:=by
  obtain ⟨_,_,t⟩:=select_tight S
  exact ⟨init ⟨cx,.inl ax⟩,fun k=>t.empty h.many da (x:=x) (.inr (.inl k))⟩
lemma Rigid.two (h:Rigid S) (da:S.D a):
    ∃i j, i≠j∧S.rim a i∧S.rim a j∧OnSegment S.G S.M S.C i j∧
      ∀z, S.rim a z → z=i∨z=j:=by
  obtain ⟨L,len,all,_⟩:=rows S
  obtain ⟨T⟩:=allocate S L
  have t:=tight T len all
  have k:T.common=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    exact no_common h.min i ⟨T.valid _ m,fun b db=>
      t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr m))))⟩
  have size:=T.size
  rw [k,List.length_nil] at size
  have:=h.many
  have c:=t.count.resolve_left (by omega)
  obtain ⟨r,_,i,j,n,vi,vj,p,q⟩:=T.occurrence _ (t.names _ da)
  have z:=t.size _ da
  have w:=perm_of_inclusion (L:=[i,j]) (R:=enum (S.rim a)) (by simp [n])
    (by simp [p,q]) (by simp only [List.length_cons,List.length_nil];omega)
  exact ⟨_,_,n,p,q,r.seg S.o.1 vi vj,fun _ m=>by simpa using w.mem_iff.mpr (mem.mpr m)⟩
lemma Rigid.same (h:Rigid S) (da:S.D a) (l:S.rim a x) (k:S.rim a y):
    OnSegment S.G S.M S.C x y:=by
  obtain ⟨i,j,_,_,_,s,t⟩:=h.two da
  rcases t _ l with rfl|rfl <;> rcases t _ k with eq|eq <;> subst_vars
  all_goals first | exact s | exact seg_sym S.o.1 s | exact segment_self (marked l.1)
lemma Rigid.distinct (h:Rigid S) (mg:g∈S.M) (e:S.C.e g)
    (l:OnSegment S.G S.M S.C g.1 x) (r:OnSegment S.G S.M S.C g.2 y)
    (da:S.D a) (ax:S.G.adj a x) (by':S.G.adj b y):a≠b:=by
  intro eq;subst b
  have s:=h.same da (h.rim da l.2.1 ax) (h.rim da r.2.1 by')
  have seg:=segment_chain S.o.1 (segment_chain S.o.1 s (seg_sym S.o.1 l))
    (seg_sym S.o.1 r)
  obtain ⟨P,p,eq⟩:=openEdge S.o.1 e
  have w:=segWalk seg eq mg
  have le:score S.C S.M ≤ 1:=by
    apply only_one (f:=g) (matching_nd S.h.mat)
    intro i m t
    rw [eq] at t
    exact same_mat S.h.mat mg m (Or.resolve_left t (fun u=>barrier p m u w))
  have:=S.one;have:=S.k;omega
lemma double_at (m:S.C.v x) (no:¬S.Has x):
    ∃a i j, S.D a∧i≠j∧S.rim a i∧S.rim a j∧
      OnSegment S.G S.M S.C x i∧OnSegment S.G S.M S.C x j:=by
  obtain ⟨L,len,all,_⟩:=rows S
  obtain ⟨T⟩:=allocate S L
  have t:=tight T len all
  obtain ⟨r,h,v⟩:=all _ m
  by_cases z:Big S r
  · obtain ⟨a,d,i,j,ne,l,k,p,q⟩:=z
    exact ⟨_,_,_,d,ne,p,q,r.seg S.o.1 v l,r.seg S.o.1 v k⟩
  obtain ⟨i,u,w⟩:=T.single _ h z
  exact (no ⟨i,r.seg S.o.1 v w,T.valid _ u,fun b db=>
    t.adj db (mem.mp ((t.perm b db).mem_iff.mpr (List.mem_append.mpr (.inr u))))⟩).elim
lemma Rigid.double_at (h:Rigid S) (m:S.C.v x):
    ∃a i j, S.D a∧i≠j∧S.rim a i∧S.rim a j∧
      OnSegment S.G S.M S.C x i∧OnSegment S.G S.M S.C x j:=
  Scene.double_at m (fun ⟨_,_,k⟩=>no_common h.min _ k)
lemma Swap.exclude (r:Swap d a b) (h:Rigid S) (m:r.scene.Middle x y i)
    (z:∀j, j=x∨j=y → Access46 S.G r.E g i j):False:=by
  have old:=r.middle m
  obtain ⟨c,l,k,dc,ne,p,q,u,v⟩:=h.double_at old.1
  have ca:c≠a:=by
    intro e;subst c
    exact old.2.1 (segment_chain S.o.1 (seg_sym S.o.1 u)
      (h.same dc p (h.rim dc (d.sub _ d.p.ends.1) (S.G.sym r.xa))))
  have cb:c≠b:=by
    intro e;subst c
    exact old.2.2 (segment_chain S.o.1 (seg_sym S.o.1 u)
      (h.same dc p (h.rim dc (d.sub _ d.p.ends.2) r.by')))
  have aux:∀j, S.rim c j → OnSegment S.G S.M S.C i j → i=j:=by
    intro j mj s
    apply Classical.byContradiction
    intro n
    obtain ⟨_,t⟩:=(old.transport d.covered d.p d.edge r.om.1 (fun _ v=>.inl v)
      (fun _ e=>.inl (.inl e)) (.inr s)).2.2
    obtain ⟨R⟩:=retained_ring d.p r.common_path.2.1 r.common_path.1 r.disjoint.symm
      (fun _ t=>(r.common_path.2.2 _ t).imp_right Or.symm) t n z (by
        rintro j (rfl|rfl)
        · exact access_of dc (r.sub _ r.q.ends.1) ca mj (S.G.sym r.xa)
        exact access_of dc (r.sub _ r.q.ends.2) cb mj r.by')
    exact S.mx.1 (ring_cycle R)
  exact ne ((aux _ p u).symm.trans (aux _ q v))
lemma another (h:3 ≤ (enum S.D).length) (a b:V n):
    ∃c, S.D c∧c≠a∧c≠b:=by
  apply Classical.byContradiction
  intro no
  have t:=length_le (nd S.D) (R:=[a,b]) (by
    intro c m
    by_cases e:c=a
    · simp [e]
    have z:c=b:=Classical.byContradiction (fun v=>no ⟨_,mem.mp m,e,v⟩)
    simp [z])
  simp at t;omega
lemma twin_away (da:S.D a) (db:S.D b) (dc:S.D u) (ca:u≠a) (cb:u≠b)
    (ax:S.marks a x) (by':S.marks b y):
    ∃i j, i≠j∧S.Middle x y i∧S.rim u i∧S.rim u j∧OnSegment S.G S.M S.C i j:=by
  obtain ⟨_,T,t⟩:=select_tight S
  obtain ⟨r,_,i,j,ne,l,k,p,q⟩:=T.occurrence _ (t.names _ dc)
  have s:=r.seg S.o.1 l k
  have aux:∀v w, S.D v → u≠v → S.marks v w → ¬OnSegment S.G S.M S.C i w:=by
    intro v w dv n m e
    have z:=separate dc dv n
    exact ne ((z _ _ p.1 m e).trans (z _ _ q.1 m (segment_chain S.o.1 s e)).symm)
  exact ⟨_,_,ne,⟨marked p.1,aux _ _ da ca ax,aux _ _ db cb by'⟩,p,q,s⟩
lemma Swap.exact_ends (r:Swap d a b) (h:Rigid S):
    g.1=d.l.w∧g.2=d.r.w:=by
  obtain ⟨l,k⟩:=r.ends h.min
  have two:(enum r.scene.D).length=2:=by
    have:=r.scene.two
    apply Classical.byContradiction
    intro no
    obtain ⟨c,dc,n,m⟩:=another (S:=r.scene) (by omega) d.l.w d.r.w
    have ax:r.scene.marks d.l.w x:=init ⟨.inl d.p.ends.1,.inl (cy_adj S.o.1 d.l.link)⟩
    have by':r.scene.marks d.r.w y:=init ⟨.inl d.p.ends.2,.inl (cy_adj S.o.1 d.r.link)⟩
    obtain ⟨i,_,_,v,p,_,_⟩:=twin_away (S:=r.scene) l k dc n m ax by'
    apply r.exclude h v
    rintro z (rfl|rfl)
    · exact access_of (S:=r.scene) dc l n p (cy_adj S.o.1 d.l.link)
    exact access_of (S:=r.scene) dc k m p (cy_adj S.o.1 d.r.link)
  have pair:=Tight.pair_of_two two
  exact ⟨((pair.2.2.2 _ l).resolve_right (fun e=>
    d.dis _ d.l.p.ends.2 (Eq.mp (congrArg d.r.U.v e.symm) d.r.p.ends.1))).symm,
    ((pair.2.2.2 _ k).resolve_left (fun e=>
      d.dis _ (Eq.mp (congrArg d.l.U.v e.symm) d.l.p.ends.1) d.r.p.ends.2)).symm⟩
lemma Rigid.force (h:Rigid S) (mg:g∈S.M) (e:S.C.e g)
    (sx:OnSegment S.G S.M S.C g.1 x) (sy:OnSegment S.G S.M S.C g.2 y)
    (nx:x≠g.1) (ny:y≠g.2) (da:S.D a) (db:S.D b)
    (ax:S.G.adj a x) (by':S.G.adj b y):
    Street S.M S.C (g.1,x)∧Street S.M S.C (g.2,y):=by
  obtain ⟨d⟩:=strip mg e sx sy nx ny
  obtain ⟨r⟩:=d.swap da db (h.distinct mg e sx sy da ax by') ax by'
  obtain ⟨l,k⟩:=r.exact_ends h
  rw [l,k]
  exact ⟨⟨d.l.link,d.l.free⟩,⟨d.r.link,d.r.free⟩⟩
end LW.Block.Scene
namespace LW.Block.Scene
open HopOne Classical
variable {n:Nat} {S:Scene n} {g:Edge n} {x y a b u v i j:V n}
  {d:Strip S g x y}
lemma only_street (mg:g∈S.M) (e:S.C.e g) (m:EndOf g i)
    (l:Street S.M S.C (i,x)) (r:Street S.M S.C (i,y)):x=y:=by
  rcases m with eq|eq
  · subst i
    exact only_other S.o.1 e l.1 r.1 (fun z=>l.2 _ mg (.inl ⟨rfl,z.symm⟩))
      (fun z=>r.2 _ mg (.inl ⟨rfl,z.symm⟩))
  subst i
  exact only_other S.o.1 (reverse_cycle S.o.1 e) l.1 r.1
    (fun z=>l.2 _ mg (.inr ⟨z.symm,rfl⟩)) (fun z=>r.2 _ mg (.inr ⟨z.symm,rfl⟩))
lemma Rigid.terminal (h:Rigid S) (m:i∈usedEnds S.f S.M):S.Mark i:=by
  obtain ⟨g,mg,n,mi⟩:=used_mem.mp m
  have e:S.C.e g:=Classical.byContradiction (fun k=>n (S.o.2.2.2 _ mg k))
  have v:=S.o.1.inc e
  have ci:S.C.v i:=mi.elim (fun k=>k.symm ▸ v.1) (fun k=>k.symm ▸ v.2)
  have step:∀a x, S.D a → S.rim a x → OnSegment S.G S.M S.C i x → 
      x≠i → Street S.M S.C (i,x):=by
    intro a x da t s ne
    rcases mi with eq|eq
    · subst i
      obtain ⟨y,b,ny,sy,db,k⟩:=port v.2 (no_common h.min _)
      exact (h.force mg e s sy ne ny da db (adjacent_mark da t.1) k).1
    subst i
    obtain ⟨y,b,ny,sy,db,k⟩:=port v.1 (no_common h.min _)
    exact (h.force mg e sy s ny ne db da k (adjacent_mark da t.1)).2
  obtain ⟨a,x,y,da,ne,l,r,s,t⟩:=h.double_at ci
  by_cases p:x=i
  · exact ⟨_,da,p ▸ l⟩
  by_cases q:y=i
  · exact ⟨_,da,q ▸ r⟩
  exact (ne (only_street (S:=S) mg e mi (step _ _ da l s p) (step _ _ da r t q))).elim
lemma ends_at (L:List (Cell S)) (nd:(ends L).Nodup) (r:Cell S) (m:r∈L):
    r.a∈ends L∧r.b∈ends L∧r.a≠r.b:=by
  induction L with
  | nil=>simp at m
  | cons t L ih=>
    change (t.a::t.b::ends L).Nodup at nd
    change r.a∈t.a::t.b::ends L∧r.b∈t.a::t.b::ends L∧_
    obtain ⟨n,k⟩:=List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|z
    · exact ⟨by simp,by simp,fun e=>n (List.mem_cons.mpr (.inl e))⟩
    obtain ⟨a,b,h⟩:=ih (List.nodup_cons.mp k).2 z
    exact ⟨by simp [a],by simp [b],h⟩
lemma Rigid.all_marked (h:Rigid S) (ci:S.C.v i):S.Mark i:=by
  obtain ⟨L,_,all,p⟩:=rows S
  obtain ⟨r,m,v⟩:=all _ ci
  obtain ⟨l,k,ne⟩:=ends_at (S:=S) L (p.nodup_iff.mp (used_nd S.h.mat _)) r m
  have left:=h.terminal (p.mem_iff.mpr l)
  have right:=h.terminal (p.mem_iff.mpr k)
  by_cases x:i=r.a
  · exact x.symm ▸ left
  by_cases y:i=r.b
  · exact y.symm ▸ right
  obtain ⟨a,da,u⟩:=left
  obtain ⟨b,db,w⟩:=right
  have e:a=b:=Classical.byContradiction fun n=>
    ne (separate da db n _ _ u.1 w.1 (r.seg S.o.1 r.p.ends.1 r.p.ends.2))
  subst b
  obtain ⟨j,z,n,f,g⟩:=internal r.p v x y
  obtain ⟨_,_,t⟩:=select_tight S
  have s:S.inside a i:=
    ⟨_,_,n,⟨_,_,_,u.1,w.1,r.p,r.street,f⟩,⟨_,_,_,u.1,w.1,r.p,r.street,g⟩⟩
  exact (t.empty h.many da (x:=i) (.inr (.inl s))).elim
lemma Swap.access (r:Swap d a b) (h:Rigid S) (m:r.scene.Middle x y i):
    ∀j, j=x∨j=y → Access46 S.G S.D S.f i j:=by
  have old:=r.middle m
  obtain ⟨c,dc,p⟩:=h.all_marked old.1
  rintro j (rfl|rfl)
  · apply access_of dc (r.sub _ r.q.ends.1) _ p (S.G.sym r.xa)
    intro e;subst c
    exact old.2.1 (h.same dc p (h.rim dc (d.sub _ d.p.ends.1) (S.G.sym r.xa)))
  apply access_of dc (r.sub _ r.q.ends.2) _ p r.by'
  intro e;subst c
  exact old.2.2 (h.same dc p (h.rim dc (d.sub _ d.p.ends.2) r.by'))
end LW.Block.Scene

namespace LW
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {a b x y z i j:V n} {f g:Edge n} {H K:Reg n}
lemma ring_from_split (ph:Apart P.v H) (pk:Apart P.v K)
    (hk:Apart H K) (cover:∀e∈M, P.e e∨e=f∨e=g)
    (l:Path G.adj i x U) (r:Path G.adj y j W) (lr:Apart U.v W.v)
    (sub:∀v, U.v v∨W.v v → P.v v)
    (keep:∀e∈M, P.e e → U.e e∨W.e e)
    (left:Access46 G H f x j) (right:Access46 G K g y i):Nonempty (Ring G M):=by
  obtain ⟨c,d,T,t,ht,tf,xc,dj⟩:=left
  obtain ⟨u,v,S,s,ks,sg,yu,vi⟩:=right
  refine ⟨⟨i,x,c,d,j,y,u,v,U,T,W,S,l,t,revP r,s,
    fun w m h=>ph w (sub _ (.inl m)) (ht _ h),lr,
    fun w m h=>pk w (sub _ (.inl m)) (ks _ h),
    fun w h m=>ph w (sub _ (.inr m)) (ht _ h),
    fun w h m=>hk w (ht _ h) (ks _ m),
    fun w m h=>pk w (sub _ (.inr m)) (ks _ h),xc,dj,yu,vi,?_⟩⟩
  intro e me
  rcases cover _ me with m|rfl|rfl
  · exact (keep _ me m).imp_right (fun h=>.inr (.inl h))
  · exact .inr (.inl tf)
  exact .inr (.inr (.inr (.inl sg)))
lemma flexible_ring (p:Path G.adj a b P) (ph:Apart P.v H) (pk:Apart P.v K)
    (hk:Apart H K) (cover:∀e∈M, P.e e∨e=f∨e=g)
    (q:Path (AlongFree M P) x y Q) (ne:x≠y)
    (l:∀i, i=a∨i=b → Access46 G H f x i)
    (r:∀i, i=a∨i=b → Access46 G H f y i)
    (o:z=a∨z=b) (u:Access46 G K g x z) (v:Access46 G K g y z):
    Nonempty (Ring G M):=by
  obtain ⟨i,j,L,R,ord,t,s,d,sub,keep⟩:=split_marks p q ne
  have hi:=ord.elim (fun m=>Or.inl (b:=i=b) m.1) (fun m=>.inr m.1)
  have hj:=ord.elim (fun m=>Or.inr (a:=j=a) m.2) (fun m=>.inl m.2)
  have h:z=i∨z=j:=by
    rcases ord with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact o
    exact o.symm
  rcases h with e|e
  · subst z
    exact ring_from_split ph pk hk cover t s d sub keep (l _ hj) v
  subst z
  exact ring_from_split ph pk hk cover (revP s) (revP t) d.symm
    (fun _ h=>sub _ h.symm) (fun _ m e=>(keep _ m e).symm) (r _ hi) u
namespace Block.Scene
open HopOne Classical
variable {S:Scene n} {d:Strip S g x y}
lemma Swap.impossible (r:Swap d a b) (h:Rigid S):False:=by
  obtain ⟨c,dc,ca,cb⟩:=another h.many a b
  obtain ⟨i,_,_,m,_⟩:=twin_away (r.sub _ r.q.ends.1) (r.sub _ r.q.ends.2) dc ca cb
    (init ⟨d.sub _ d.p.ends.1,S.G.sym r.xa |> Or.inl⟩)
    (init ⟨d.sub _ d.p.ends.2,.inl r.by'⟩)
  have v:=r.back m
  obtain ⟨l,k⟩:=r.ends h.min
  have ne:d.l.w≠d.r.w:=fun e=>d.dis _ d.l.p.ends.2
    (Eq.mp (congrArg d.r.U.v e.symm) d.r.p.ends.2)
  have ax:S.G.adj d.l.w x:=cy_adj S.o.1 d.l.link
  have by':S.G.adj d.r.w y:=cy_adj S.o.1 d.r.link
  have no:¬r.scene.Has i:=by
    rintro ⟨j,s,w⟩
    have t:=v.move s
    apply r.exclude h t
    rintro z (rfl|rfl)
    · obtain ⟨_,p,u,e⟩:=r.core.1.join _ _ k l ne.symm
      exact ⟨_,_,_,p,u,e,S.G.sym (w.2 _ k),ax⟩
    obtain ⟨_,p,u,e⟩:=r.core.1.join _ _ l k ne
    exact ⟨_,_,_,p,u,e,S.G.sym (w.2 _ l),by'⟩
  obtain ⟨t,j,z,dt,n,p,q,s,u⟩:=double_at v.1 no
  have mj:=v.move s
  have mz:=v.move u
  have seg:=segment_chain r.om.1 s u
  obtain ⟨_,path⟩:=(mj.transport r.covered d.p (fun _ e=>.inl (.inl e))
    S.o.1 d.sub d.edge (.inr seg)).2.2
  have pair:∃w, (w=x∨w=y)∧Access46 S.G r.E g j w∧Access46 S.G r.E g z w:=by
    by_cases e:t=d.l.w
    · have o:t≠d.r.w:=e.symm ▸ ne
      exact ⟨_,.inr rfl,access_of dt k o p by',access_of dt k o q by'⟩
    exact ⟨_,.inl rfl,access_of dt l e p ax,access_of dt l e q ax⟩
  obtain ⟨_,ord,l',k'⟩:=pair
  obtain ⟨R⟩:=flexible_ring d.p r.common_path.1 r.common_path.2.1 r.disjoint
    r.common_path.2.2 path n (r.access h mj) (r.access h mz) ord l' k'
  exact S.mx.1 (ring_cycle R)
lemma Rigid.absurd (h:Rigid S):False:=by
  obtain ⟨g,m,e⟩:=S.hit
  obtain ⟨x,a,nx,sx,da,ax⟩:=port (S.o.1.inc e).1 (no_common h.min _)
  obtain ⟨y,b,ny,sy,db,by'⟩:=port (S.o.1.inc e).2 (no_common h.min _)
  obtain ⟨d⟩:=strip m e sx sy nx ny
  obtain ⟨r⟩:=d.swap da db (h.distinct m e sx sy da ax by') ax by'
  exact r.impossible h
lemma no_shared (min:FixedMin S.G S.M S.f S.C):¬Shared S.G S.f:=by
  by_cases many:3 ≤ (enum S.D).length
  · exact (Rigid.absurd ⟨min,many⟩).elim
  have:=S.two
  exact no_shared_two min (by omega)
end Block.Scene

-- 引理 4.6 排除最短圈上的公共邻点。
lemma short_verified:ShortComparison46:=by
  intro n G M C f h k mx b m o min _ sh
  obtain ⟨l,r⟩:=(o.2.1 f m).resolve_left o.2.2.1
  obtain ⟨D,d⟩:=Block.maximal (h.mat.1 _ m) l r
  exact (Block.Scene.no_shared (S:=⟨G,M,C,f,D,h,k,mx,b,m,o,d⟩) min sh).elim
lemma main_after_short (red:RemainingReduction):Thm13:=main_reduced red short_verified
end LW
namespace LW.HopOne
open Classical
variable {n:Nat} {a b x y z t v:V n} {A B D:Reg n} {P Q U W:Trc n}
  {k m l:Nat} {f g:Edge n}
structure Arena (n:Nat) extends Board n where
  E:Mat n
  sub:∀e∈E, e∈M
  mat:IsMatching G M
  out:∀e∈E, ban e.1∧ban e.2
  used:∃e∈M, C.e e
namespace Arena
variable (H:Arena n)
def pair (x y:V n):=∃f∈H.E, Same f x y
def base (x:V n):=H.C.v x∨∃y, H.pair x y
def unit (x y:V n):=OnSegment H.G H.M H.C x y∨H.pair x y
def active (A:Reg n) (x:V n):=H.mid A x∨A x∧∃y, H.pair x y∧A y
def atLevel (A:Reg n):Nat → Reg n
  | 0=>A
  | k+1=>fun a=>atLevel A k a∨H.base a∧∃v, H.active (atLevel A k) v∧H.Jump a v
def before (A:Reg n):Nat → Reg n
  | 0=>fun _=>False
  | k+1=>H.atLevel A k
def exactAt (A:Reg n) (k:Nat) (a:V n):=H.atLevel A k a∧¬H.before A k a
def finalSet (A:Reg n) (a:V n):=∃k, H.atLevel A k a
def sep (A B:Reg n):=∀i j, A i → B j → H.unit i j → i=j
def clearAt (x:V n) (B:Reg n):=¬B x∧∀y, H.unit x y → ¬B y
def allowed (A B:Reg n) (z:V n):=
  (H.base z∨H.Out z)∧(∀v, H.Touch z v → ¬H.active A v∧¬H.active B v)∧
  ∀w, H.pair z w → ¬(A z∧A w)∧¬(B z∧B w)
def soundAt (A B:Reg n) (P:Trc n):=
  Good H.E P∧(∀z, P.v z → H.allowed A B z)∧
  ((∀f, Protect H.G H.M H.C A B f → P.e f)∨Apart P.v H.C.v)
variable {H}
lemma pair_sym (e:H.pair x y):H.pair y x:=by
  obtain ⟨_,m,o⟩:=e;exact ⟨_,m,flip.mp o⟩
lemma pair_ban (e:H.pair x y):H.ban x:=by
  obtain ⟨_,m,o⟩:=e
  exact o.elim (fun k=>k.1 ▸ (H.out _ m).1) (fun k=>k.2 ▸ (H.out _ m).2)
lemma pair_adj (e:H.pair x y):H.G.adj x y:=by
  obtain ⟨_,m,o⟩:=e
  have z:=H.mat.1 _ (H.sub _ m)
  rcases o with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at z
  · exact z
  exact H.G.sym z
lemma incident (m:f∈H.E) (o:Same f x y) (l:g∈H.E) (u:EndOf g x):g=f:=by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b,c,d⟩:=disjoint_matching H.mat (H.sub _ m) (H.sub _ l) ne
  rcases o with ⟨rfl,_⟩|⟨_,rfl⟩ <;> rcases u with z|z <;> first
    | exact a z.symm
    | exact b z.symm
    | exact c z.symm
    | exact d z.symm
lemma pair_unique (e:H.pair x y) (d:H.pair x z):y=z:=by
  obtain ⟨f,m,o⟩:=e
  obtain ⟨g,l,t⟩:=d
  have eq:=incident (H:=H) m o l (t.elim (fun k=>.inl k.1.symm) (fun k=>.inr k.2.symm))
  subst g
  rcases o with ⟨u,v⟩|⟨u,v⟩ <;> rcases t with ⟨i,j⟩|⟨i,j⟩ <;> subst_vars <;> first | rfl | assumption | exact Eq.symm (by assumption)
lemma unit_sym (h:H.unit x y):H.unit y x:=h.imp (seg_sym H.cy) pair_sym
lemma sep_sym (s:H.sep A B):H.sep B A:=fun _ _ m k e=>(s _ _ k m (unit_sym e)).symm
lemma weak (s:H.sep A B):Separated H.G H.M H.C A B:=
  fun _ _ m k e=>s _ _ m k (.inl e)
lemma sep_sub (s:H.sep A B) {L R:Reg n}
    (l:∀i, L i → A i) (r:∀i, R i → B i):H.sep L R:=
  fun _ _ m k=>s _ _ (l _ m) (r _ k)
lemma active_base (e:H.active A x):H.base x:=by
  rcases e with k|⟨_,y,t,_⟩
  · exact .inl (Board.mid_cyc k)
  exact .inr ⟨_,t⟩
lemma clear (s:H.sep A B) (e:H.active A x):H.clearAt x B:=by
  rcases e with k|⟨l,y,t,r⟩
  · have c:=Board.mid_cyc k
    obtain ⟨_,_,_,p,_⟩:=k
    refine ⟨p.excludes H.cy (weak s) (segment_self c),?_⟩
    rintro i (u|u)
    · exact p.excludes H.cy (weak s) u
    exact (H.off _ c (pair_ban u)).elim
  have ne:x≠y:=by intro eq;subst y;exact H.G.ir x (pair_adj t)
  refine ⟨fun m=>ne (s _ _ r m (.inr (pair_sym t))).symm,?_⟩
  rintro i (u|u) m
  · exact H.off _ u.1 (pair_ban t)
  exact ne ((s _ _ l m (.inr u)).trans (pair_unique u t))
lemma active_mono (e:H.active A x) (l:∀i, A i → B i):H.active B x:=by
  rcases e with k|⟨p,y,o,q⟩
  · exact .inl (Board.mid_mono k l)
  exact .inr ⟨l _ p,_,o,l _ q⟩
lemma atLevel_mono (le:k ≤ l) (h:H.atLevel A k a):H.atLevel A l a:=by
  induction le with
  | refl=>exact h
  | step _ ih=>exact .inl ih
lemma before_atLevel (h:H.before A k a):H.atLevel A k a:=by
  cases k with
  | zero=>exact False.elim h
  | succ=>exact .inl h
lemma find_min (ex:∃a, D a∧H.atLevel A k a):
    ∃a l, D a∧l ≤ k∧H.exactAt A l a∧∀i, D i → ¬H.before A l i:=by
  induction k with
  | zero=>
    obtain ⟨a,d,m⟩:=ex
    exact ⟨a,0,d,by omega,⟨m,fun e=>e⟩,fun _ _ e=>e⟩
  | succ k ih=>
    by_cases e:∃a, D a∧H.atLevel A k a
    · obtain ⟨a,l,h,u,m,n⟩:=ih e
      exact ⟨a,l,h,by omega,m,n⟩
    obtain ⟨a,d,m⟩:=ex
    exact ⟨a,k+1,d,by omega,⟨m,fun t=>e ⟨_,d,t⟩⟩,fun _ h t=>e ⟨_,h,t⟩⟩
lemma allowed_down (e:H.allowed A B z) (l:∀i, D i → A i):H.allowed D B z:=
  ⟨e.1,fun i m=>⟨fun t=>(e.2.1 i m).1 (active_mono t l),(e.2.1 i m).2⟩,
    fun w p=>⟨fun t=>(e.2.2 w p).1 ⟨l _ t.1,l _ t.2⟩,(e.2.2 w p).2⟩⟩
lemma allowed_cyc (m:H.C.v z):H.allowed A B z:=
  ⟨.inl (.inl m),fun _ t=>(t.1.1 m).elim,fun _ p=>(H.off _ m (pair_ban p)).elim⟩
lemma sound_swap (h:H.soundAt A B P):H.soundAt B A P:=
  ⟨h.1,fun i m=>⟨(h.2.1 i m).1,fun _ t=>((h.2.1 i m).2.1 _ t).symm,
    fun _ p=>((h.2.1 i m).2.2 _ p).symm⟩,
    h.2.2.imp_left (fun k _ m=>k _ (m.imp_right Or.symm))⟩
lemma promote (ca:H.base a) (z:H.Jump a v) (u:H.active (H.before A k) v):
    H.atLevel A k a:=by
  cases k with
  | zero=>
    rcases u with h|h
    · obtain ⟨_,_,_,⟨_,_,_,m,_⟩,_⟩:=h;exact False.elim m
    exact False.elim h.1
  | succ k=>exact .inr ⟨ca,v,u,z⟩
lemma clean_jump (ma:H.exactAt A (k+1) a) (sep:H.sep (H.atLevel A k) (H.atLevel B m))
    (hv:H.active (H.atLevel A k) v) (le:l ≤ k) (ia:H.Touch z a) (iv:H.Touch z v):
    H.allowed (H.before A l) (H.before B m) z:=by
  have ca:=(Or.resolve_left ma.1 ma.2).1
  refine ⟨.inr ia.1,?_,fun _ e=>(ia.1.2 (pair_ban e)).elim⟩
  intro i t
  exact ⟨fun e=>ma.2 (atLevel_mono le (promote ca (.inr ⟨_,ia,t⟩) e)),
    fun e=>(clear sep hv).1 (promote (active_base hv) (.inr ⟨_,iv,t⟩) e)⟩
lemma avoid_extra (m:H.Out a) (e:f∈H.E):¬EndOf f a:=
  fun z=>z.elim (fun h=>m.2 (h.symm ▸ (H.out _ e).1)) (fun h=>m.2 (h.symm ▸ (H.out _ e).2))
lemma splice (u:Path H.G.adj a t U) (w:Path H.G.adj v b W)
    (dis:Apart U.v W.v) (jump:H.Jump a v)
    (good:∀i, H.Touch i a → H.Touch i v → ¬U.v i∧¬W.v i∧H.allowed A B i):
    ∃T, Path H.G.adj t b T∧(∀f, U.e f∨W.e f → T.e f)∧
      ∀i, T.v i → U.v i∨W.v i∨(H.Out i∧H.allowed A B i):=by
  rcases jump with e|⟨z,l,r⟩
  · exact ⟨_,(revP u).join w e dis,
      fun f m=>Or.imp_right Or.inl m,fun i m=>Or.imp_right Or.inl m⟩
  obtain ⟨i,j,Q,q,ai,jv,touch⟩:=Board.touch_path l r
  have ok:=fun y m=>good y (touch y m).1 (touch y m).2
  have uq:Apart U.v Q.v:=fun y m h=>(ok y h).1 m
  have d:Apart (glue U Q a i).v W.v:=
    fun y h m=>Or.elim h (fun t=>dis y t m) (fun t=>(ok y t).2.1 m)
  refine ⟨_,((revP u).join q ai uq).join w jv d,fun _ m=>Or.imp Or.inl Or.inl m,?_⟩
  intro y h
  exact Or.elim h (fun m=>Or.elim m Or.inl (fun k=>.inr (.inr ⟨(touch y k).1.1,(ok y k).2.2⟩)))
    (fun m=>.inr (.inl m))
end Arena
end LW.HopOne
namespace LW.HopOne
open Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {C P Q U W:Trc n}
  {a b t v x y:V n} {A B D:Reg n} {f:Edge n}
lemma cut_all (cy:Cycle G.adj C) (u:Path G.adj a t U) (w:Path G.adj v b W)
    (d:Apart U.v W.v) (intact:Intact G M C A (glue U W t v))
    (cross:Band G M C A (t,v)) (sep:Separated G M C A B)
    (lower:∀i, D i → A i) (none:∀i, Zone M C U t i → ¬D i)
    (z:Zone M C U t x):
    ∃L, Path G.adj a x L∧(∀i, L.v i → U.v i)∧
      ∀e, e∈M∨Protect G M C D B e → (glue U W t v).e e → L.e e∨W.e e:=by
  have free:∀i j, Zone M C U t i → Street M C (i,j) → 
      Free (M ++ locks G M C D B) i j:=by
    intro i j zi st
    intro e m
    rcases List.mem_append.mp m with h|h
    · exact st.2 _ h
    refine unlocked st ?_ ?_ _ h
    · intro h
      obtain ⟨k,m,l⟩:=band_end u w d (A:=D) (fun e o=>intact e (o.mono lower)) h zi
      exact none k m l
    intro h
    have ct:=(cy.inc cross.street.1).1
    obtain ⟨l,_,_,ml,_,s,_⟩:=h.ends cy
    exact cross.excludes cy sep (segment_chain cy (seg_sym cy (zi.seg cy ct)) s) ml
  have reach:WalkIn (M ++ locks G M C D B) U t x:=by
    intro S ht step
    exact (z (fun i=>Zone M C U t i∧S i) ⟨root,ht⟩
      (fun i j m e s=>⟨m.1.step e s,step _ _ m.2 e (free _ _ m.1 s)⟩)).2
  obtain ⟨L,l,sub,k⟩:=trim_free (revP u) reach
  refine ⟨_,revP l,sub,?_⟩
  intro e p edge
  have mem:e∈M ++ locks G M C D B:=List.mem_append.mpr (p.imp_right locked.mpr)
  rcases (show U.e e∨W.e e∨Same e t v from edge) with h|h|h
  · exact .inl (k _ mem h)
  · exact .inr h
  exact (free _ _ root cross.street e mem h).elim
end LW.HopOne
namespace LW.HopOne.Arena
variable {n:Nat} {H:Arena n} {a b x y z t v:V n} {A B D:Reg n}
  {P Q U W:Trc n} {k m l:Nat} {f g:Edge n}
lemma pivot (p:Path H.G.adj a b P) (hv:H.mid (H.atLevel A k) v)
    (sep:H.sep (H.atLevel A k) (H.atLevel B m))
    (intact:Intact H.G H.M H.C (H.atLevel A k) P):
    ∃t l L W, l ≤ k∧H.exactAt A l t∧¬H.atLevel B m t∧
      Path H.G.adj a t L∧Path H.G.adj v b W∧Apart L.v W.v∧
      (∀i, L.v i∨W.v i → P.v i)∧
      ∀e, e∈H.M∨Protect H.G H.M H.C (H.before A l) (H.before B m) e → 
        P.e e → L.e e∨W.e e:=by
  have hit:P.v v:=by
    obtain ⟨_,_,_,h,_⟩:=hv
    exact (p.inc (intact _ h)).1
  have va:v≠a:=fun eq=>Inner.not_end p intact (eq ▸ hv)
  obtain ⟨z,W,U,r,u,_,dis,eq⟩:=Fan.split_vertex (revP p) hit va
  rw [glue_rev] at eq
  subst P
  have w:=revP r
  have q:=revP u
  have cross:=Inner.cross q w dis.symm intact hv
  have witnesses:=band_end q w dis.symm intact cross root
  obtain ⟨t,l,zt,le,mt,minimal⟩:=find_min witnesses
  have sub:∀i, H.before A l i → H.atLevel A k i:=fun _ h=>atLevel_mono le (before_atLevel h)
  have sep':=(weak sep).sub (fun _ h=>h) (fun _ h=>before_atLevel h)
  obtain ⟨L,lp,ls,keep⟩:=cut_all H.cy q w dis.symm intact cross sep' sub minimal zt
  have clear:=cross.excludes H.cy (weak sep) (zt.seg H.cy (H.cy.inc cross.street.1).1)
  exact ⟨_,_,_,_,le,mt,clear,lp,w,fun _ i j=>dis _ j (ls _ i),
    fun _ h=>h.imp_left (ls _),keep⟩
lemma lower_used (p:Path H.G.adj a b P) (ma:H.exactAt A (k+1) a)
    (sep:H.sep (H.atLevel A k) (H.atLevel B m))
    (sound:H.soundAt (H.atLevel A k) (H.before B m) P)
    (v:V n) (hv:H.mid (H.atLevel A k) v) (jump:H.Jump a v)
    (prot:∀f, Protect H.G H.M H.C (H.atLevel A k) (H.before B m) f → P.e f):
    ∃t l T, l ≤ k∧H.exactAt A l t∧¬H.atLevel B m t∧
      Path H.G.adj t b T∧H.soundAt (H.before A l) (H.before B m) T:=by
  obtain ⟨t,l,L,W,le,mt,nt,u,w,d,sub,keep⟩:=
    pivot p hv sep (fun _ z=>prot _ (.inr (.inl z)))
  have inc:∀i, H.before A l i → H.atLevel A k i:=fun _ h=>atLevel_mono le (before_atLevel h)
  obtain ⟨T,q,kp,z⟩:=splice (A:=H.before A l) (B:=H.before B m) u w d jump (by
    intro i ia iv
    have off:¬P.v i:=fun e=>((sound.2.1 i e).2.1 v iv).1 (.inl hv)
    exact ⟨fun m=>off (sub _ (.inl m)),fun m=>off (sub _ (.inr m)),
      clean_jump ma sep (.inl hv) le ia iv⟩)
  refine ⟨_,_,_,le,mt,nt,q,?_,?_,.inl ?_⟩
  · intro e me
    rcases sound.1 _ me with h|h
    · exact .inl (kp _ (keep _ (.inl (H.sub _ me)) h))
    have no:∀i, T.v i → ¬EndOf e i:=by
      intro i vi
      rcases z _ vi with j|j|j
      · exact fun a=>a.elim (fun eq=>h.1 (eq ▸ sub _ (.inl j))) (fun eq=>h.2 (eq ▸ sub _ (.inl j)))
      · exact fun a=>a.elim (fun eq=>h.1 (eq ▸ sub _ (.inr j))) (fun eq=>h.2 (eq ▸ sub _ (.inr j)))
      exact avoid_extra j.1 me
    exact .inr ⟨fun k=>no _ k (.inl rfl),fun k=>no _ k (.inr rfl)⟩
  · intro i m
    rcases z _ m with j|j|j
    · exact allowed_down (sound.2.1 _ (sub _ (.inl j))) inc
    · exact allowed_down (sound.2.1 _ (sub _ (.inr j))) inc
    exact j.2
  intro e h
  exact kp _ (keep _ (.inr h) (prot _ (h.imp_right (Or.imp_left (fun j=>j.mono inc)))))
end LW.HopOne.Arena
namespace LW.HopOne.Arena
variable {n:Nat} {H:Arena n} {a b x y z t v:V n} {A B D:Reg n}
  {P Q U W:Trc n} {k m l:Nat} {f g:Edge n}
lemma combine (p:Path H.G.adj a t U) (w:Path H.G.adj v b W)
    (u:H.soundAt A B U) (r:H.soundAt A B W) (dis:Apart U.v W.v) (jump:H.Jump a v)
    (good:∀i, H.Touch i a → H.Touch i v → ¬U.v i∧¬W.v i∧H.allowed A B i):
    ∃T, Path H.G.adj t b T∧H.soundAt A B T:=by
  obtain ⟨T,q,kp,s⟩:=splice p w dis jump good
  refine ⟨_,q,?_,?_,?_⟩
  · intro e me
    rcases u.1 _ me with h|h
    · exact .inl (kp _ (.inl h))
    rcases r.1 _ me with d|d
    · exact .inl (kp _ (.inr d))
    have no:∀i, T.v i → ¬EndOf e i:=by
      intro i m
      rcases s i m with z|z|z
      · exact fun a=>a.elim (fun k=>h.1 (k ▸ z)) (fun k=>h.2 (k ▸ z))
      · exact fun a=>a.elim (fun k=>d.1 (k ▸ z)) (fun k=>d.2 (k ▸ z))
      exact avoid_extra z.1 me
    exact .inr ⟨fun z=>no _ z (.inl rfl),fun z=>no _ z (.inr rfl)⟩
  · intro i m
    exact (s i m).elim (u.2.1 i) (fun h=>h.elim (r.2.1 i) And.right)
  rcases u.2.2 with l|l
  · exact .inl (fun _ h=>kp _ (.inl (l _ h)))
  rcases r.2.2 with k|k
  · exact .inl (fun _ h=>kp _ (.inr (k _ h)))
  exact .inr (fun i m z=>(s i m).elim (fun v=>l _ v z)
    (fun t=>t.elim (fun v=>k _ v z) (fun v=>v.1.1 z)))
lemma sound_down (h:H.soundAt A B P) (sub:∀i, D i → A i):H.soundAt D B P:=
  ⟨h.1,fun _ m=>allowed_down (h.2.1 _ m) sub,h.2.2.imp_left (fun l _ e=>
    l _ (e.imp_right (Or.imp_left (fun j=>j.mono sub))))⟩
lemma from_base (h:H.base a):¬H.Out a:=by
  rintro ⟨c,b⟩
  rcases h with l|⟨_,e⟩
  · exact c l
  exact b (pair_ban e)
lemma pair_allowed (e:H.pair a b) (l:¬(A a∧A b)) (r:¬(B a∧B b)):
    H.allowed A B a:=by
  refine ⟨.inl (.inr ⟨_,e⟩),fun _ t=>(t.1.2 (pair_ban e)).elim,?_⟩
  intro i h
  rw [pair_unique h e]
  exact ⟨l,r⟩
lemma pair_block (e:H.pair a b) (l:¬(A a∧A b)) (r:¬(B a∧B b)):
    ∃Q, Path H.G.adj a b Q∧H.soundAt A B Q∧∀i, Q.v i → i=a∨i=b:=by
  obtain ⟨f,m,o⟩:=e
  have p:H.pair a b:=⟨_,m,o⟩
  obtain ⟨Q,q,h,s⟩:=matching_path H.mat (H.sub _ m) o
  have sub:∀i, Q.v i → i=a∨i=b:=by
    intro i v
    have z:=s _ v
    rcases o with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at z
    · exact z
    exact z.symm
  refine ⟨_,q,⟨?_,?_,.inr ?_⟩,sub⟩
  · intro g mg
    by_cases eq:g=f
    · exact .inl (eq.symm ▸ h)
    exact .inr (avoid_other H.mat (H.sub _ m) (H.sub _ mg) eq s)
  · intro i v
    rcases sub i v with rfl|rfl
    · exact pair_allowed p l r
    exact pair_allowed (pair_sym p) (fun z=>l z.symm) (fun z=>r z.symm)
  intro i v c
  exact H.off _ c ((sub i v).elim (fun eq=>eq.symm ▸ pair_ban p)
    (fun eq=>eq.symm ▸ pair_ban (pair_sym p)))
lemma lower_pair (p:Path H.G.adj a b P) (ma:H.exactAt A (k+1) a)
    (sep:H.sep (H.atLevel A k) (H.atLevel B m))
    (sound:H.soundAt (H.atLevel A k) (H.before B m) P)
    (hv:H.atLevel A k v) (e:H.pair v t) (ht:H.atLevel A k t) (jump:H.Jump a v):
    ∃z l T, l ≤ k∧H.exactAt A l z∧¬H.atLevel B m z∧
      Path H.G.adj z b T∧H.soundAt (H.before A l) (H.before B m) T:=by
  obtain ⟨_,l,rfl,le,mt,_⟩:=find_min (D:=fun i=>i=t) ⟨_,rfl,ht⟩
  have av:H.active (H.atLevel A k) v:=.inr ⟨hv,_,e,ht⟩
  have nt:=(clear sep av).2 _ (.inr e)
  obtain ⟨Q,q,h,s⟩:=pair_block (A:=H.before A l) (B:=H.before B m) e
    (fun k=>mt.2 k.2) (fun k=>nt (before_atLevel k.2))
  have sub:∀i, H.before A l i → H.atLevel A k i:=fun _ z=>atLevel_mono le (before_atLevel z)
  have d:Apart P.v Q.v:=by
    intro i m z
    rcases s i z with rfl|rfl
    · exact ((sound.2.1 _ m).2.2 _ e).1 ⟨hv,ht⟩
    exact ((sound.2.1 _ m).2.2 _ (pair_sym e)).1 ⟨ht,hv⟩
  have j:H.Jump v a:=jump.elim (fun e=>.inl (H.G.sym e))
    (fun ⟨i,u,w⟩=>.inr ⟨i,w,u⟩)
  obtain ⟨T,t',ok⟩:=combine q p h (sound_down sound sub) d.symm j (by
    intro i iv ia
    refine ⟨?_,fun z=>((sound.2.1 _ z).2.1 _ iv).1 av,clean_jump ma sep av le ia iv⟩
    intro z
    rcases s i z with rfl|rfl
    · exact iv.1.2 (pair_ban e)
    exact iv.1.2 (pair_ban (pair_sym e)))
  exact ⟨_,_,_,le,mt,nt,t',ok⟩
lemma sound_cycle (sub:∀i, P.v i → H.C.v i)
    (all:∀e, Protect H.G H.M H.C A B e → P.e e):H.soundAt A B P:=
  ⟨fun _ m=>.inr ⟨fun z=>H.off _ (sub _ z) (H.out _ m).1,
    fun z=>H.off _ (sub _ z) (H.out _ m).2⟩,fun _ m=>allowed_cyc (sub _ m),.inl all⟩
lemma lower_separate (p:Path H.G.adj a b P) (ma:H.exactAt A (k+1) a)
    (sep:H.sep (H.atLevel A k) (H.atLevel B m))
    (sound:H.soundAt (H.atLevel A k) (H.before B m) P)
    (hv:H.mid (H.atLevel A k) v) (jump:H.Jump a v) (dis:Apart P.v H.C.v):
    ∃t l T, l ≤ k∧H.exactAt A l t∧¬H.atLevel B m t∧
      Path H.G.adj t b T∧H.soundAt (H.before A l) (H.before B m) T:=by
  obtain ⟨f,mf,e⟩:=H.used
  obtain ⟨Q,q,eq⟩:=openEdge H.cy e
  have intact:Intact H.G H.M H.C (H.atLevel A k) Q:=by
    intro g z
    have k:=z.street.1
    rw [eq] at k
    exact Or.resolve_right k (fun o=>z.street.2 _ mf
      (o.elim (fun t=>.inl ⟨t.1.symm,t.2.symm⟩) (fun t=>.inr ⟨t.2.symm,t.1.symm⟩)))
  obtain ⟨t,l,L,W,le,mt,nt,u,w,d,s,keep⟩:=pivot q hv sep intact
  have inc:∀i, H.before A l i → H.atLevel A k i:=fun _ z=>atLevel_mono le (before_atLevel z)
  have arm:=(revP u).join (revP w) (H.mat.1 _ mf) d
  have sub:∀i, (glue L W f.1 f.2).v i → H.C.v i:=by
    rw [eq];exact s
  have guard:H.soundAt (H.before A l) (H.before B m) (glue L W f.1 f.2):=by
    apply sound_cycle sub
    intro i h
    have ci:H.C.e i:=h.elim And.right (fun z=>z.elim (fun t=>t.street.1) (fun t=>t.street.1))
    rw [eq] at ci
    rcases (show Q.e i∨Same i f.1 f.2 from ci) with r|r
    · exact (keep _ (.inr h) r).imp_right Or.inl
    exact .inr (.inr r)
  have j:H.Jump v a:=jump.elim (fun e=>.inl (H.G.sym e))
    (fun ⟨i,u,w⟩=>.inr ⟨i,w,u⟩)
  obtain ⟨T,t',ok⟩:=combine (revP arm) p guard (sound_down sound inc)
    (fun _ m h=>dis _ h (sub _ m)) j (by
      intro i iv ia
      exact ⟨fun z=>iv.1.1 (sub _ z),fun z=>((sound.2.1 _ z).2.1 _ iv).1 (.inl hv),
        clean_jump ma sep (.inl hv) le ia iv⟩)
  exact ⟨_,_,_,le,mt,nt,t',ok⟩
lemma lower (p:Path H.G.adj a b P) (ma:H.exactAt A (k+1) a)
    (sep:H.sep (H.atLevel A k) (H.atLevel B m))
    (sound:H.soundAt (H.atLevel A k) (H.before B m) P):
    ∃t l T, l ≤ k∧H.exactAt A l t∧¬H.atLevel B m t∧
      Path H.G.adj t b T∧H.soundAt (H.before A l) (H.before B m) T:=by
  obtain ⟨_,v,hv,j⟩:=Or.resolve_left ma.1 ma.2
  rcases hv with h|⟨l,_,e,r⟩
  · exact sound.2.2.elim (lower_used p ma sep sound v h j) (lower_separate p ma sep sound h j)
  exact lower_pair p ma sep sound l e r j
end LW.HopOne.Arena
namespace LW.HopOne.Arena
variable {n:Nat} {H:Arena n} {a b x y z t v:V n} {A B D:Reg n}
  {P Q U W:Trc n} {k m l:Nat} {f g:Edge n}
def Found (H:Arena n) (A B:Reg n):=
  ∃a b P, A a∧B b∧(¬B a∨¬A b)∧Path H.G.adj a b P∧Good H.E P∧
    (∀i, P.v i → H.base i∨H.Out i)∧∀e∈H.M, H.C.e e → P.e e
lemma descend (p:Path H.G.adj a b P) (ma:H.exactAt A k a) (mb:H.exactAt B m b)
    (l:H.sep (H.before A k) (H.atLevel B m)) (r:H.sep (H.atLevel A k) (H.before B m))
    (sound:H.soundAt (H.before A k) (H.before B m) P)
    (onC:∀i, A i → H.C.v i)
    (valid:k+m=0 → ¬B a∨¬A b):H.Found A B:=by
  induction fuel:k+m using Nat.strongRecOn generalizing k m a b P with
  | ind z ih=>
  cases k with
  | succ k=>
    obtain ⟨t,j,T,le,mt,nt,q,s⟩:=lower p ma l sound
    exact ih (j+m) (by omega) q mt mb
      (sep_sub l (fun _ h=>atLevel_mono le (before_atLevel h)) (fun _ h=>h))
      (sep_sub r (fun _ h=>atLevel_mono (by omega:j ≤ k+1) h) (fun _ h=>h))
      s (fun _=>.inl (fun u=>nt (atLevel_mono (Nat.zero_le m) u))) rfl
  | zero=>
    cases m with
    | succ m=>
      obtain ⟨t,j,T,le,mt,nt,q,s⟩:=lower (revP p) mb (sep_sym r) (sound_swap sound)
      exact ih (0+j) (by omega) (revP q) ma mt
        (sep_sub l (fun _ h=>h) (fun _ h=>atLevel_mono (by omega:j ≤ m+1) h))
        (sep_sub r (fun _ h=>h) (fun _ h=>atLevel_mono le (before_atLevel h)))
        (sound_swap s) (fun _=>.inr nt) rfl
    | zero=>
      have t:=sound.2.2.resolve_right (fun h=>h _ p.ends.1 (onC _ ma.1))
      exact ⟨_,_,_,ma.1,mb.1,valid rfl,p,sound.1,fun _ u=>(sound.2.1 _ u).1,
        fun _ m e=>t _ (.inl ⟨m,e⟩)⟩
lemma open_arc (ma:H.exactAt A k a) (mb:H.exactAt B m b)
    (l:Separated H.G H.M H.C (H.before A k) (H.atLevel B m))
    (r:Separated H.G H.M H.C (H.atLevel A k) (H.before B m))
    (seg:OnSegment H.G H.M H.C a b) (ne:a≠b)
    (nonempty:∃i∈H.M, H.C.e i):
    ∃T, Path H.G.adj a b T∧H.soundAt (H.before A k) (H.before B m) T:=by
  let L:=locks H.G H.M H.C (H.before A k) (H.before B m)
  have step:∀i j, OnSegment H.G H.M H.C a i → Street H.M H.C (i,j) → 
      Free L i j:=by
    intro i j s t
    apply unlocked t
    · intro h
      exact h.excludes H.cy l (segment_chain H.cy s seg) mb.1
    intro h
    exact h.excludes H.cy (r.sym H.cy) (seg_sym H.cy s) ma.1
  have s':OnSegment H.G L H.C a b:=by
    obtain ⟨ca,cb,Q,q⟩:=seg
    refine ⟨ca,cb,Q,?_⟩
    have go:∀{i j D}, Path (fun x y=>Minus H.G H.M x y∧H.C.e (x,y)) i j D → 
        OnSegment H.G H.M H.C a i → 
        Path (fun x y=>Minus H.G L x y∧H.C.e (x,y)) i j D∧OnSegment H.G H.M H.C a j:=by
      intro i j D t
      induction t with
      | one=>exact fun h=>⟨.one _,h⟩
      | @join i x y j U W u w e d left right=>
        intro s
        obtain ⟨p,h⟩:=left s
        have xy:OnSegment H.G H.M H.C x y:=by
          have dis:Apart (point x).v (point y).v:=by
            intro z l r
            have eq:=(show z=x from l).symm.trans (show z=y from r)
            exact d _ (eq ▸ u.ends.2) w.ends.1
          exact ⟨h.2.1,(H.cy.inc e.2).2,_,(Path.one x).join (.one y) e dis⟩
        obtain ⟨t,b⟩:=right (segment_chain H.cy (seg_sym H.cy h) xy)
        exact ⟨p.join t ⟨⟨e.1.1,step x y h ⟨e.2,e.1.2⟩⟩,e.2⟩ d,b⟩
    exact (go q (segment_self ca)).1
  obtain ⟨i,mi,hit⟩:=nonempty
  have guard:i∈L:=locked.mpr (.inl ⟨mi,hit⟩)
  obtain ⟨T,t,sub,cover⟩:=complement_segment H.cy hit guard s' ne.symm
  refine ⟨_,revP t,sound_cycle sub ?_⟩
  · intro e h
    apply cover _ (locked.mpr h)
    rcases h with h|h|h
    · exact h.2
    · exact h.street.1
    exact h.street.1
lemma initial (ma:H.exactAt A k a) (mb:H.exactAt B m b)
    (l:H.sep (H.before A k) (H.atLevel B m)) (r:H.sep (H.atLevel A k) (H.before B m))
    (e:H.unit a b) (ne:a≠b):
    ∃T, Path H.G.adj a b T∧H.soundAt (H.before A k) (H.before B m) T:=by
  rcases e with s|s
  · exact open_arc ma mb (weak l) (weak r) s ne H.used
  obtain ⟨T,t,h,_⟩:=pair_block (A:=H.before A k) (B:=H.before B m) s
    (fun h=>ma.2 h.1) (fun h=>mb.2 h.2)
  exact ⟨_,t,h⟩
lemma hopping (no:¬H.Found A B) (onC:∀i, A i → H.C.v i)
    (start:H.sep A B) (k m:Nat):H.sep (H.atLevel A k) (H.atLevel B m):=by
  induction fuel:k+m using Nat.strongRecOn generalizing k m with
  | ind z ih=>
  have l:H.sep (H.before A k) (H.atLevel B m):=by
    cases k with
    | zero=>exact fun _ _ h=>False.elim h
    | succ k=>exact ih (k+m) (by omega) k m rfl
  have r:H.sep (H.atLevel A k) (H.before B m):=by
    cases m with
    | zero=>exact fun _ _ _ h=>False.elim h
    | succ m=>exact ih (k+m) (by omega) k m rfl
  intro a b ma mb e
  apply Classical.byContradiction
  intro ne
  have ea:H.exactAt A k a:=⟨ma,fun h=>ne (l _ _ h mb e)⟩
  have eb:H.exactAt B m b:=⟨mb,fun h=>ne (r _ _ ma h e)⟩
  obtain ⟨T,p,s⟩:=initial ea eb l r e ne
  apply no (descend p ea eb l r s onC ?_)
  intro z
  obtain ⟨rfl,rfl⟩:=Nat.add_eq_zero_iff.mp z
  exact (ne (start _ _ ma mb e)).elim
lemma separation (no:¬H.Found A B) (onC:∀i, A i → H.C.v i)
    (start:H.sep A B):H.sep (H.finalSet A) (H.finalSet B):=by
  rintro i j ⟨k,m⟩ ⟨l,t⟩
  exact hopping no onC start k l i j m t
end LW.HopOne.Arena
namespace LW.HopOne.Arena
variable {n:Nat} {H:Arena n} {a b x y z t v:V n} {A B D:Reg n}
  {P Q U W:Trc n} {k m l:Nat} {f g:Edge n}
lemma minimal_arc (ma:∀i, OnSegment H.G H.M H.C a i → i≠a → ¬H.before B m i) (mb:H.exactAt B m b)
    (l:Separated H.G H.M H.C (H.before A k) (H.atLevel B m))
    (seg:OnSegment H.G H.M H.C a b) (ne:a≠b)
    (nonempty:∃i∈H.M, H.C.e i):
    ∃T, Path H.G.adj a b T∧(∀i, T.v i → H.C.v i)∧H.soundAt (H.before A k) (H.before B m) T:=by
  let L:=locks H.G H.M H.C (H.before A k) (H.before B m)
  have step:∀i j, OnSegment H.G H.M H.C a i → Street H.M H.C (i,j) → 
      Free L i j:=by
    intro i j s t
    apply unlocked t
    · intro h
      exact h.excludes H.cy l (segment_chain H.cy s seg) mb.1
    intro h
    obtain ⟨u,v,neq,p,q,z,w⟩:=h.ends H.cy
    by_cases e:u=a
    · exact ma _ (segment_chain H.cy (seg_sym H.cy s) w) (fun k=>neq (e.trans k.symm)) q
    exact ma _ (segment_chain H.cy (seg_sym H.cy s) z) e p
  have s':OnSegment H.G L H.C a b:=by
    obtain ⟨ca,cb,Q,q⟩:=seg
    refine ⟨ca,cb,Q,?_⟩
    have go:∀{i j D}, Path (fun x y=>Minus H.G H.M x y∧H.C.e (x,y)) i j D → 
        OnSegment H.G H.M H.C a i → 
        Path (fun x y=>Minus H.G L x y∧H.C.e (x,y)) i j D∧OnSegment H.G H.M H.C a j:=by
      intro i j D t
      induction t with
      | one=>exact fun h=>⟨.one _,h⟩
      | @join i x y j U W u w e d left right=>
        intro s
        obtain ⟨p,h⟩:=left s
        have xy:OnSegment H.G H.M H.C x y:=by
          have dis:Apart (point x).v (point y).v:=by
            intro z l r
            have eq:=(show z=x from l).symm.trans (show z=y from r)
            exact d _ (eq ▸ u.ends.2) w.ends.1
          exact ⟨h.2.1,(H.cy.inc e.2).2,_,(Path.one x).join (.one y) e dis⟩
        obtain ⟨t,b⟩:=right (segment_chain H.cy (seg_sym H.cy h) xy)
        exact ⟨p.join t ⟨⟨e.1.1,step x y h ⟨e.2,e.1.2⟩⟩,e.2⟩ d,b⟩
    exact (go q (segment_self ca)).1
  obtain ⟨i,mi,hit⟩:=nonempty
  have guard:i∈L:=locked.mpr (.inl ⟨mi,hit⟩)
  obtain ⟨T,t,sub,cover⟩:=complement_segment H.cy hit guard s' ne.symm
  refine ⟨_,revP t,sub,sound_cycle sub ?_⟩
  · intro e h
    apply cover _ (locked.mpr h)
    rcases h with h|h|h
    · exact h.2
    · exact h.street.1
    exact h.street.1
lemma level_final (h:H.before A k a):H.finalSet A a:=⟨_,before_atLevel h⟩
lemma fresh (p:H.pair x z) (na:¬H.finalSet A z) (nb:¬H.finalSet B z)
    (t:H.Touch v z):H.allowed (H.before A k) (H.before B m) v:=by
  refine ⟨.inr t.1,?_,fun _ e=>(t.1.2 (pair_ban e)).elim⟩
  intro i h
  have bz:H.base z:=.inr ⟨_,pair_sym p⟩
  exact ⟨fun a=>na ⟨_,promote bz (.inr ⟨_,t,h⟩) a⟩,fun b=>nb ⟨_,promote bz (.inr ⟨_,t,h⟩) b⟩⟩
lemma second_path (p:H.pair x z) (na:¬H.finalSet A z) (nb:¬H.finalSet B z)
    (s:H.sep (H.finalSet A) (H.finalSet B))
    (mx:H.exactAt A k x) (w:V n) (other:w≠x) (nw:w≠z) (j:H.Jump z w)
    (mb:H.finalSet B b) (e:H.unit w b) (ne:b≠w):
    ∃y m T, H.exactAt B m y∧Path H.G.adj x y T∧
      H.soundAt (H.before A k) (H.before B m) T:=by
  obtain ⟨l,lb⟩:=mb
  obtain ⟨y,m,⟨t,h⟩,_,my,minimum⟩:=
    find_min (D:=fun i=>H.unit w i∧i≠w) ⟨b,⟨e,ne⟩,lb⟩
  obtain ⟨U,u,ok,d⟩:=pair_block (A:=H.before A k) (B:=H.before B m) p
    (fun a=>na (level_final a.2)) (fun a=>nb (level_final a.2))
  have aux:∃W, Path H.G.adj w y W∧H.soundAt (H.before A k) (H.before B m) W∧
      (∀i, W.v i → i≠x∧i≠z∧H.base i):=by
    rcases t with cy|g
    · obtain ⟨W,r,inc,c⟩:=minimal_arc (A:=A) (k:=k) (fun _ e n=>minimum _ ⟨.inl e,n⟩)
        my (weak (sep_sub s (fun _ e=>level_final e) (fun _ e=>⟨_,e⟩))) cy (Ne.symm h) H.used
      refine ⟨_,r,c,fun i m=>⟨?_,?_,.inl (inc _ m)⟩⟩
      · exact fun eq=>H.off _ (eq ▸ inc _ m) (pair_ban p)
      exact fun eq=>H.off _ (eq ▸ inc _ m) (pair_ban (pair_sym p))
    have ny:y≠x:=by
      intro eq;subst y;exact nw (pair_unique (pair_sym g) p)
    have nz:y≠z:=by
      intro eq;subst y;exact other (pair_unique (pair_sym g) (pair_sym p))
    obtain ⟨W,r,c,sub⟩:=pair_block (A:=H.before A k) (B:=H.before B m) g
      (fun a=>h (s _ _ (level_final a.1) ⟨_,my.1⟩ (.inr g)).symm) (fun a=>my.2 a.2)
    refine ⟨_,r,c,?_⟩
    intro i m
    rcases sub i m with rfl|rfl
    · exact ⟨other,nw,.inr ⟨_,g⟩⟩
    exact ⟨ny,nz,.inr ⟨_,pair_sym g⟩⟩
  obtain ⟨W,r,c,sub⟩:=aux
  have off:Apart U.v W.v:=fun _ a b=>(d _ a).elim (sub _ b).1 (sub _ b).2.1
  obtain ⟨T,q,o⟩:=combine (revP u) r ok c off j (by
    intro i iz _
    refine ⟨?_,fun v=>from_base (sub _ v).2.2 iz.1,fresh p na nb iz⟩
    intro m
    rcases d _ m with rfl|rfl
    · exact iz.1.2 (pair_ban p)
    exact iz.1.2 (pair_ban (pair_sym p)))
  exact ⟨_,_,_,my,q,o⟩
lemma second (no:¬H.Found A B) (onC:∀i, A i → H.C.v i) (start:H.sep A B)
    (p:H.pair x z) (na:¬H.finalSet A z) (nb:¬H.finalSet B z)
    (w:V n) (other:w≠x) (nw:w≠z) (j:H.Jump z w)
    (e:H.unit w b) (ne:b≠w):
    ¬((H.finalSet A x∧H.finalSet B b)∨(H.finalSet B x∧H.finalSet A b)):=by
  have s:=separation no onC start
  have nx:¬A x:=fun a=>H.off _ (onC _ a) (pair_ban p)
  rintro (⟨⟨l,u⟩,v⟩|⟨⟨l,u⟩,v⟩)
  · obtain ⟨_,k,rfl,_,mx,_⟩:=find_min (D:=fun i=>i=x) ⟨_,rfl,u⟩
    obtain ⟨_,_,_,my,q,h⟩:=second_path p na nb s mx w other nw j v e ne
    apply no (descend q mx my (sep_sub s (fun _ z=>level_final z) (fun _ z=>⟨_,z⟩))
      (sep_sub s (fun _ z=>⟨_,z⟩) (fun _ z=>level_final z)) h onC ?_)
    intro z
    have eq:=(Nat.add_eq_zero_iff.mp z).1
    subst k;exact (nx mx.1).elim
  obtain ⟨_,_,rfl,_,mx,_⟩:=find_min (D:=fun i=>i=x) ⟨_,rfl,u⟩
  obtain ⟨_,_,_,my,q,h⟩:=second_path p nb na (sep_sym s) mx w other nw j v e ne
  exact no (descend (revP q) my mx (sep_sub s (fun _ z=>level_final z) (fun _ z=>⟨_,z⟩))
    (sep_sub s (fun _ z=>⟨_,z⟩) (fun _ z=>level_final z)) (sound_swap h) onC (fun _=>.inr nx))
end LW.HopOne.Arena
namespace LW.Multi
open Block Classical
variable {n:Nat} {a b c d u v x y z i:V n} {P Q L R:Reg n}
structure Pool (n:Nat) where
  D:Rel n
  J:Rel n
  sym:∀{a b}, D a b → D b a
  irr:∀a, ¬D a a
  uniq:∀{a b c}, D a b → D a c → b=c
  flip:∀{a b}, J a b → J b a
  link:∀{a b}, D a b → J a b
namespace Pool
variable (H:Pool n)
def node (x:V n):=∃y, H.D x y
inductive Alt:V n → V n → Reg n → Prop
| one {a b:V n}:H.D a b → Alt a b (fun i=>i=a∨i=b)
| join {a b c d:V n} {P Q:Reg n}:Alt a b P → Alt c d Q → H.J b c → Apart P Q → 
    Alt a d (fun i=>P i∨Q i)
def adj (x y:V n):=∃P, H.Alt x y P
def twins (x y:V n):=H.node y∧∀z, H.adj y z↔H.adj x z
def zone (x i:V n):=H.adj x i∨H.twins x i
def bad (x:V n):=H.node x∧∃i, H.node i∧¬H.zone x i
noncomputable def size (x:V n):=(enum (H.adj x)).length
variable {H}
lemma Alt.ends (p:H.Alt a b P):P a∧P b∧a≠b:=by
  induction p with
  | one e=>exact ⟨.inl rfl,.inr rfl,fun h=>H.irr _ (h ▸ e)⟩
  | join _ _ _ d l r=>
    exact ⟨.inl l.1,.inr r.2.1,fun e=>d _ (e ▸ l.1) r.2.1⟩
lemma Alt.rev (p:H.Alt a b P):H.Alt b a P:=by
  induction p with
  | @one a b e=>
    rw [show (fun i=>i=a∨i=b)=(fun i=>i=b∨i=a) from funext fun _=>propext or_comm]
    exact .one (H.sym e)
  | @join a b c d P Q _ _ e s l r=>
    rw [show (fun i=>P i∨Q i)=(fun i=>Q i∨P i) from funext fun _=>propext or_comm]
    exact .join r l (H.flip e) s.symm
lemma Alt.mate (p:H.Alt a b P) (m:P i):∃j, H.D i j∧P j:=by
  induction p with
  | one e=>
    rcases m with rfl|rfl
    · exact ⟨_,e,.inr rfl⟩
    exact ⟨_,H.sym e,.inl rfl⟩
  | join _ _ _ _ l r=>
    rcases m with k|k
    · obtain ⟨_,e,t⟩:=l k;exact ⟨_,e,.inl t⟩
    obtain ⟨_,e,t⟩:=r k;exact ⟨_,e,.inr t⟩
lemma Alt.closed (p:H.Alt a b P) (m:P x) (e:H.D x y):P y:=by
  obtain ⟨_,t,k⟩:=p.mate m
  exact H.uniq t e ▸ k
lemma Alt.split (p:H.Alt a b P) (m:P x):
    ∃y Q, (y=a∨y=b)∧H.Alt x y Q∧∀i, Q i → P i:=by
  induction p with
  | one e=>
    rcases m with rfl|rfl
    · exact ⟨_,_,.inr rfl,.one e,fun _ h=>h⟩
    exact ⟨_,_,.inl rfl,(Alt.one e).rev,fun _ h=>h⟩
  | @join a b c d U W p q e s l r=>
    rcases m with k|k
    · obtain ⟨_,_,h,t,z⟩:=l k
      rcases h with rfl|rfl
      · exact ⟨_,_,.inl rfl,t,fun _ m=>.inl (z _ m)⟩
      exact ⟨_,_,.inr rfl,t.join q e (fun _ m=>s _ (z _ m)),fun _ m=>m.imp_left (z _)⟩
    obtain ⟨_,_,h,t,z⟩:=r k
    rcases h with rfl|rfl
    · exact ⟨_,_,.inl rfl,(p.join t.rev e (fun _ m v=>s _ m (z _ v))).rev,
        fun _ m=>m.imp_right (z _)⟩
    exact ⟨_,_,.inr rfl,t,fun _ m=>.inr (z _ m)⟩
lemma Alt.meet (p:H.Alt a b P) (q:H.Alt x y Q) (h:¬Apart P Q):
    ∃z T, (z=x∨z=y)∧H.Alt a z T∧∀i, T i → P i∨Q i:=by
  induction p with
  | @one a b e=>
    have m:Q a:=by
      apply Classical.byContradiction;intro n;apply h
      rintro i (rfl|rfl) k
      · exact n k
      exact n (q.closed k (H.sym e))
    obtain ⟨_,_,z,t,l⟩:=q.split m
    exact ⟨_,_,z,t,fun _ m=>.inr (l _ m)⟩
  | @join a b c d U W p r e s l k=>
    by_cases m:Apart U Q
    · obtain ⟨_,_,z,t,v⟩:=k (fun g=>h (fun _ w i=>w.elim (fun j=>m _ j i) (fun j=>g _ j i)))
      have sep:=fun i u w=>(v i w).elim (s i u) (m i u)
      exact ⟨_,_,z,p.join t e sep,fun _ w=>w.elim (fun j=>.inl (.inl j))
        (fun j=>(v _ j).imp_left Or.inr)⟩
    obtain ⟨_,_,z,t,v⟩:=l m
    exact ⟨_,_,z,t,fun _ w=>(v _ w).imp_left Or.inl⟩
lemma adj_sym (m:H.adj x y):H.adj y x:=by
  obtain ⟨_,p⟩:=m;exact ⟨_,p.rev⟩
lemma adj_node (m:H.adj x y):H.node y:=by
  obtain ⟨_,p⟩:=m;obtain ⟨_,e,_⟩:=p.mate p.ends.2.1;exact ⟨_,e⟩
lemma no_loop (H:Pool n) (x:V n):¬H.adj x x:=fun ⟨_,p⟩=>p.ends.2.2 rfl
lemma edge (e:H.D x y):H.adj x y:=⟨_,.one e⟩
lemma exclusive (t:H.twins x y):¬H.adj x y:=fun h=>H.no_loop y ((t.2 y).mpr h)
lemma self (m:H.node x):H.twins x x:=⟨m,fun _=>Iff.rfl⟩
lemma private_side (p:H.twins a x) (q:H.twins a y):¬H.adj x y:=
  fun e=>exclusive q ((p.2 y).mp e)
lemma nesting (e:H.J x z) (m:H.adj a x) (no:¬H.adj a z):
    ∀y, H.adj z y → H.adj a y:=by
  rintro y ⟨Q,q⟩
  obtain ⟨P,p⟩:=m
  by_cases d:Apart P Q
  · exact ⟨_,p.join q e d⟩
  obtain ⟨_,_,h,t,_⟩:=p.meet q d
  exact h.elim (fun k=>(no ⟨_,k ▸ t⟩).elim) (fun k=>⟨_,k ▸ t⟩)
structure Least (H:Pool n) (x:V n):Prop where
  fail:H.bad x
  low:∀z, H.bad z → H.size x ≤ H.size z
lemma Least.eq (h:H.Least a) (m:H.node z) (sub:∀y, H.adj z y → H.adj a y):
    H.twins a z:=by
  by_cases f:H.bad z
  · have p:=perm_of_inclusion (nd (H.adj z)) (R:=enum (H.adj a))
      (fun i h=>mem.mpr (sub _ (mem.mp h))) (h.low z f)
    exact ⟨m,fun i=>by simpa using (p.mem_iff (a:=i))⟩
  have v:H.zone z a:=Classical.byContradiction (fun n=>f ⟨m,_,h.fail.1,n⟩)
  have e:=v.resolve_left (fun k=>H.no_loop a (sub _ k))
  exact ⟨m,fun i=>(e.2 i).symm⟩
lemma Least.closed (h:H.Least a) (u:H.adj a x) (m:H.node y) (j:H.J x y):
    H.zone a y:=by
  by_cases t:H.adj a y
  · exact .inl t
  exact .inr (h.eq m (nesting j u t))
lemma Least.paired (h:H.Least a) (m:H.zone a x) (e:H.D x y):H.zone a y:=
  m.elim (fun i=>h.closed i ⟨_,H.sym e⟩ (H.link e))
    (fun i=>.inl ((i.2 _).mp (edge e)))
lemma Least.internal (h:H.Least a) (t:H.twins a x) (p:H.Alt x y P):
    ∀i, P i → H.zone a i:=by
  have aux:∀{b c R}, H.Alt b c R → H.zone a b → 
      (∀i T, H.Alt b i T → (∀j, T j → R j) → H.adj a i) → ∀i, R i → H.zone a i:=by
    intro b c R u
    induction u with
    | one e=>
      rintro z _ i (rfl|rfl)
      · exact z
      exact h.paired z e
    | @join b i j c U W u v e d l r=>
      intro z pre k m
      rcases m with w|w
      · exact l z (fun _ _ p sub=>pre _ _ p (fun _ t=>.inl (sub _ t))) _ w
      have q:=h.closed (pre _ _ u (fun _ t=>.inl t)) (adj_node (adj_sym ⟨_,v⟩)) e
      exact r q (fun _ _ p s=>pre _ _ (u.join p e (fun _ m k=>d _ m (s _ k)))
        (fun _ m=>m.imp_right (s _))) _ w
  exact aux p (.inr t) (fun _ _ q _=>(t.2 _).mp ⟨_,q⟩)
lemma transfer {K:Pool n} (t:H.twins a x)
    (same:∀i j, K.D i j → H.D i j)
    (sub:∀i j, H.adj a i → K.J i j → H.J i j)
    (p:K.Alt x y P):H.Alt x y P:=by
  have aux:∀{b c R}, K.Alt b c R → 
      (∀i T, H.Alt b i T → (∀j, T j → R j) → H.adj a i) → H.Alt b c R:=by
    intro b c R u
    induction u with
    | one e=>exact fun _=>.one (same _ _ e)
    | @join b i j c U W u v e d l r=>
      intro pre
      have z:=l (fun _ _ p s=>pre _ _ p (fun _ t=>.inl (s _ t)))
      have k:=sub _ _ (pre _ _ z (fun _ t=>.inl t)) e
      have q:=r (fun _ _ p s=>pre _ _ (z.join p k (fun _ m w=>d _ m (s _ w)))
        (fun _ m=>m.imp_right (s _)))
      exact z.join q k d
  exact aux p (fun _ _ q _=>(t.2 _).mp ⟨_,q⟩)
lemma Least.outside (h:H.Least a):∃i j, H.D i j∧¬H.zone a i∧¬H.zone a j:=by
  obtain ⟨i,⟨j,e⟩,z⟩:=h.fail.2
  exact ⟨_,_,e,z,fun m=>z (h.paired m (H.sym e))⟩
end Pool
end LW.Multi
namespace LW.Multi
open Block HopOne Classical
variable {n:Nat} {a b c d u v x y z i:V n} {P Q L R:Trc n}
  {G:Graph n} {M:Mat n} {A B U:Reg n}
lemma restrict_good (good:Good M P) (sub:∀i, Q.v i → P.v i)
    (keep:∀e∈M, P.e e → Q.v e.1∨Q.v e.2 → Q.e e):Good M Q:=by
  intro e m
  rcases good _ m with h|h
  · by_cases k:Q.v e.1∨Q.v e.2
    · exact .inl (keep _ m h k)
    exact .inr ⟨fun z=>k (.inl z),fun z=>k (.inr z)⟩
  exact .inr ⟨fun v=>h.1 (sub _ v),fun v=>h.2 (sub _ v)⟩
lemma halves (p:Path G.adj a b P) (q:Path G.adj c d Q)
    (dis:Apart P.v Q.v) (h:Good M (glue P Q b c)) (off:¬SupportedBy M b):
    Good M P∧Good M Q:=by
  have free:∀e∈M, (glue P Q b c).e e → P.e e∨Q.e e:=by
    intro e m v
    rcases (show P.e e∨Q.e e∨Same e b c from v) with l|l|⟨l,_⟩|⟨_,l⟩
    · exact .inl l
    · exact .inr l
    · exact (off ⟨_,m,.inl l.symm⟩).elim
    exact (off ⟨_,m,.inr l.symm⟩).elim
  constructor
  · apply restrict_good h (fun _ m=>.inl m)
    intro e m t k
    exact (free e m t).resolve_right fun z=>
      k.elim (fun u=>dis _ u (q.inc z).1) (fun u=>dis _ u (q.inc z).2)
  apply restrict_good h (fun _ m=>.inr m)
  intro e m t k
  exact (free e m t).resolve_left fun z=>
    k.elim (dis _ (p.inc z).1) (dis _ (p.inc z).2)
lemma last_contact {a x:V n} {P:Trc n} (p:Path G.adj a b P) (good:Good M P)
    (off:∀i, P.v i → A i → ¬SupportedBy M i)
    (h:P.v x) (m:A x) (nb:¬A b):
    ∃i j Q, P.v i∧A i∧G.adj i j∧Path G.adj j b Q∧
      Good M Q∧Apart A Q.v∧∀v, Q.v v → P.v v:=by
  obtain ⟨j,U,W,l,r,e,d,rfl⟩:=Fan.split_vertex p h (show x≠b from fun t=>nb (t ▸ m))
  have w:=(halves l r d good (off _ (.inl l.ends.2) m)).2
  by_cases t:Apart A W.v
  · exact ⟨_,_,_,.inl l.ends.2,m,e,r,w,t,fun _ m=>.inr m⟩
  have ex:∃i, W.v i∧A i:=Classical.byContradiction
    (fun z=>t (fun _ a b=>z ⟨_,b,a⟩))
  obtain ⟨i,k,s⟩:=ex
  obtain ⟨z,b,Q,v,a,e,q,h,d,sub⟩:=last_contact r w (fun _ v=>off _ (.inr v)) k s nb
  exact ⟨_,_,_,.inr v,a,e,q,h,d,fun _ m=>.inr (sub _ m)⟩
termination_by P.size
decreasing_by subst_vars;simp only [glue];have:=l.size_pos;omega
lemma first_contact (p:Path G.adj a b P) (good:Good M P)
    (h:P.v x) (off:¬SupportedBy M x):
    ∃T, Path G.adj a x T∧Good M T∧∀i, T.v i → P.v i:=by
  by_cases e:x=b
  · subst x;exact ⟨_,p,good,fun _ m=>m⟩
  obtain ⟨_,_,_,l,r,_,d,rfl⟩:=Fan.split_vertex p h e
  exact ⟨_,l,(halves l r d good off).1,fun _ m=>.inl m⟩
lemma glue_good (p:Good M P) (q:Good M Q) (x y:V n):
    Good M (glue P Q x y):=by
  intro e m
  rcases p _ m with l|l
  · exact .inl (.inl l)
  rcases q _ m with r|r
  · exact .inl (.inr (.inl r))
  exact .inr ⟨fun v=>Or.elim v l.1 r.1,fun v=>Or.elim v l.2 r.2⟩
lemma meet_good (p:Path G.adj a b P) (q:Path G.adj c d Q)
    (gp:Good M P) (gq:Good M Q) (e:G.adj b c)
    (s:∀i, P.v i → Q.v i → ¬SupportedBy M i) (nd:¬P.v d):
    ∃T, Path G.adj a d T∧Good M T∧∀i, T.v i → P.v i∨Q.v i:=by
  by_cases sep:Apart P.v Q.v
  · exact ⟨_,p.join q e sep,glue_good gp gq _ _,fun _ m=>m⟩
  obtain ⟨i,k,w⟩:∃i, Q.v i∧P.v i:=
    Classical.byContradiction (fun no=>sep (fun _ v h=>no ⟨_,h,v⟩))
  obtain ⟨u,v,W,l,r,t,h,g,z,sub⟩:=last_contact q gq (fun _ m a=>s _ a m) k w nd
  obtain ⟨_,j,y,c⟩:=first_contact p gp r (s _ r l)
  exact ⟨_,j.join h t (fun _ m=>z _ (c _ m)),glue_good y g _ _,
    fun _ m=>Or.imp (c _) (sub _) m⟩
lemma extend_good (p:Path G.adj a b P) (good:Good M P) (nb:¬U b)
    (avoid:∀i, U i → ¬SupportedBy M i) (arm:Arm G U x a)
    (access:∀i j, U i → G.adj i j → Arm G U x j):
    ∃i T, G.adj x i∧Path G.adj i b T∧Good M T∧
      (∀j, T.v j → P.v j∨U j)∧
      (i=a∨U i∨∃u, U u∧G.adj u i)∧
      ((∀j, P.v j → T.v j)∨∃u v W, U u∧G.adj u v∧Path G.adj v b W∧
        ∀j, W.v j → T.v j):=by
  have aux:∀{c Q}, Path G.adj c b Q → Good M Q → Apart U Q.v → Arm G U x c → 
      ∃i T, G.adj x i∧Path G.adj i b T∧Good M T∧
        (∀j, T.v j → Q.v j∨U j)∧(i=c∨U i)∧∀j, Q.v j → T.v j:=by
    intro c Q q g d h
    cases h with
    | direct e=>exact ⟨_,_,e,q,g,fun _ m=>.inl m,.inl rfl,fun _ m=>m⟩
    | @via u v L e l vc s=>
      have z:Good M L:=fun _ me=>.inr
        ⟨fun t=>avoid _ (s _ t) ⟨_,me,.inl rfl⟩,fun t=>avoid _ (s _ t) ⟨_,me,.inr rfl⟩⟩
      exact ⟨_,_,e,l.join q vc (fun _ m=>d _ (s _ m)),glue_good z g _ _,
        fun _ m=>(Or.imp_left (s _) m).symm,.inr (s _ l.ends.1),fun _ m=>.inr m⟩
  by_cases t:Apart U P.v
  · obtain ⟨_,_,e,q,g,s,i,k⟩:=aux p good t arm
    exact ⟨_,_,e,q,g,s,i.imp_right Or.inl,.inl k⟩
  obtain ⟨i,k,w⟩:∃i, P.v i∧U i:=
    Classical.byContradiction (fun no=>t (fun _ v h=>no ⟨_,h,v⟩))
  obtain ⟨u,v,W,_,m,e,h,g,z,sub⟩:=last_contact p good (fun _ _=>avoid _) k w nb
  obtain ⟨_,_,f,q,y,s,i,l⟩:=aux h g z (access _ _ m e)
  exact ⟨_,_,f,q,y,fun _ m=>(s _ m).imp_left (sub _),
    i.elim (fun eq=>.inr (.inr ⟨_,m,eq.symm ▸ e⟩)) (fun t=>.inr (.inl t)),.inr ⟨_,_,_,m,e,h,l⟩⟩
end LW.Multi
namespace LW.Multi
open Block Classical
variable {n:Nat} {a b c d i j x y z u v:V n} {P Q:Trc n}
  {U A B:Reg n} {f g:Edge n} {G:Graph n} {M:Mat n}
structure Net (n:Nat) where
  G:Graph n
  N:Mat n
  Out:Reg n
  mat:IsMatching G N
  free:∀i, Out i → ¬SupportedBy N i
namespace Net
variable (H:Net n)
def Z:=SupportedBy H.N
def dead:Graph n where
  adj i j:=H.G.adj i j∧H.Out i∧H.Out j
  sym:=fun h=>⟨H.G.sym h.1,h.2.2,h.2.1⟩
  ir:=fun i h=>H.G.ir i h.1
def Touch (z a:V n):=H.Out z∧∃i Q, Path H.dead.adj z i Q∧H.G.adj i a
def Jump (a b:V n):=H.G.adj a b∨∃z, H.Touch z a∧H.Touch z b
def D (a b:V n):=∃e∈H.N, Same e a b
def fringe (A:Reg n) (i:V n):=∃a, A a∧H.Touch i a
def whole (A:Reg n) (i:V n):=A i∨H.fringe A i
variable {H:Net n}
lemma touch_near (out:H.Out z) (e:H.G.adj z a):H.Touch z a:=
  ⟨out,z,_,.one _,e⟩
lemma touch_extend (t:H.Touch z a) (o:H.Out b) (e:H.G.adj b z):
    H.Touch b a:=by
  obtain ⟨m,i,Q,q,adj⟩:=t
  have bz:H.dead.adj b z:=⟨e,o,m⟩
  have dis:Apart (point b).v (point z).v:=by
    intro i l r
    exact H.dead.ir z (((show i=b from l).symm.trans (show i=z from r)) ▸ bz)
  obtain ⟨_,p⟩:=path_chain ((Path.one _).join (.one _) bz dis) q
  exact ⟨o,_,_,p,adj⟩
lemma touch_arm (h:H.Touch z a) (e:H.G.adj b z):
    Arm H.G (fun i=>H.Touch i a) b a:=by
  obtain ⟨out,i,Q,q,adj⟩:=h
  refine .via e (q.mono (fun _ _ m=>m.1)) adj ?_
  intro v m
  obtain ⟨_,_,l,r,_⟩:=fork q m
  exact ⟨propagate (G:=H.dead) H.Out (fun _ _ h _=>h.2.2) l out,_,_,revP r,adj⟩
lemma touch_path (l:H.Touch z a) (r:H.Touch z b):
    ∃i j Q, Path H.G.adj i j Q∧H.G.adj a i∧H.G.adj j b∧
      ∀t, Q.v t → H.Touch t a∧H.Touch t b:=by
  obtain ⟨out,i,U,u,ia⟩:=l
  obtain ⟨_,j,W,w,jb⟩:=r
  obtain ⟨Q,q⟩:=path_chain (revP u) w
  have oi:=propagate (G:=H.dead) H.Out (fun _ _ e _=>e.2.2) u out
  refine ⟨_,_,_,q.mono (fun _ _ h=>h.1),H.G.sym ia,jb,?_⟩
  intro t mt
  obtain ⟨P,R,p,s,_⟩:=fork q mt
  have ot:=propagate (G:=H.dead) H.Out (fun _ _ e _=>e.2.2) p oi
  exact ⟨⟨ot,_,_,revP p,ia⟩,⟨ot,_,_,revP s,jb⟩⟩
lemma twin_touch (_t:H.Touch z a) (u:H.Touch z b) (v:H.Touch i a)
    (p:∃T, Path H.dead.adj i z T):H.Touch i b:=by
  obtain ⟨_,q⟩:=p
  obtain ⟨_,j,_,l,e⟩:=u
  obtain ⟨_,r⟩:=path_chain q l
  exact ⟨v.1,j,_,r,e⟩
lemma sym (e:H.Jump x y):H.Jump y x:=
  e.elim (fun t=>.inl (H.G.sym t)) (fun ⟨i,l,r⟩=>.inr ⟨i,r,l⟩)
lemma match_unique (m:f∈M) (l:g∈M) (h:IsMatching G M)
    (p:EndOf f x) (q:EndOf g x):g=f:=by
  apply Classical.byContradiction
  intro ne
  obtain ⟨a,b,c,d⟩:=disjoint_matching h m l ne
  rcases p with rfl|rfl <;> rcases q with e|e <;> first
    | exact a e.symm
    | exact b e.symm
    | exact c e.symm
    | exact d e.symm
lemma dsym (e:H.D a b):H.D b a:=by
  obtain ⟨_,m,o⟩:=e;exact ⟨_,m,flip.mp o⟩
lemma dz (e:H.D a b):H.Z a:=by
  obtain ⟨_,m,o⟩:=e;exact ⟨_,m,o.elim (fun k=>.inl k.1.symm) (fun k=>.inr k.2.symm)⟩
lemma dadj (e:H.D a b):H.G.adj a b:=by
  obtain ⟨_,m,o⟩:=e
  have z:=H.mat.1 _ m
  rcases o with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at z
  · exact z
  exact H.G.sym z
lemma du (e:H.D a b) (h:H.D a c):b=c:=by
  obtain ⟨f,m,o⟩:=e
  obtain ⟨g,l,t⟩:=h
  have eq:=match_unique (x:=a) m l H.mat
    (o.elim (fun k=>.inl k.1.symm) (fun k=>.inr k.2.symm))
    (t.elim (fun k=>.inl k.1.symm) (fun k=>.inr k.2.symm))
  subst g
  rcases o with ⟨u,v⟩|⟨u,v⟩ <;> rcases t with ⟨i,j⟩|⟨i,j⟩ <;> subst_vars <;>
    first | rfl | assumption | exact Eq.symm (by assumption)
def pool (H:Net n):Pool n:=
  ⟨H.D,H.Jump,fun e=>dsym e,fun i e=>H.G.ir _ (dadj e),fun e=>du e,
    fun e=>sym e,fun e=>.inl (dadj e)⟩
lemma node:H.pool.node a↔H.Z a:=by
  constructor
  · exact fun ⟨_,e⟩=>dz e
  rintro ⟨f,m,e⟩
  rcases e with rfl|rfl
  · exact ⟨_,_,m,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,_,m,.inr ⟨rfl,rfl⟩⟩
lemma cut {k:Nat} (conn:KConnected H.G k) (L:List (V n))
    (start:A a) (s:a∉L) (t:b∉L) (stop:¬A b)
    (_valid:∀i, A i → ¬H.Out i) (last:¬H.Out b)
    (bd:∀i j, A i → ¬H.Out j → H.Jump i j → j∉L → A j):k ≤ L.length:=by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨P,p,free⟩:=conn.2 _ lt a b s t
  have z:=Block.Scene.carry (A:=P.v) (B:=H.whole A) p (fun _ m=>m) (.inl start) (by
    intro i j _ v e h
    by_cases o:H.Out j
    · right
      rcases h with u|⟨x,m,r⟩
      · exact ⟨_,u,touch_near o (H.G.sym e)⟩
      exact ⟨_,m,touch_extend r o (H.G.sym e)⟩
    left
    rcases h with u|⟨x,m,r⟩
    · exact bd _ _ u o (.inl e) (free _ v)
    exact bd _ _ m o (.inr ⟨_,r,touch_near r.1 e⟩) (free _ v))
  rcases z with h|⟨_,_,r⟩
  · exact stop h
  exact last r.1
lemma edge_out (h:H.Z a):¬H.Out a:=fun v=>H.free _ v h
lemma branch (j:H.Jump x a):
    Arm H.G (fun i=>H.Touch i x∧H.Touch i a) x a:=by
  rcases j with e|⟨i,l,r⟩
  · exact .direct e
  obtain ⟨_,_,_,p,e,f,h⟩:=touch_path l r
  exact .via e p f h
lemma access (t:H.Touch i x∧H.Touch i a) (e:H.G.adj i j):
    Arm H.G (fun i=>H.Touch i x∧H.Touch i a) x j:=by
  obtain ⟨o,b,_,p,h⟩:=t.1
  refine .via (H.G.sym h) ((revP p).mono (fun _ _ k=>k.1)) e ?_
  intro z m
  obtain ⟨_,_,l,r,_⟩:=fork p m
  have u:H.Touch z x:=
    ⟨propagate (G:=H.dead) H.Out (fun _ _ k _=>k.2.2) l o,_,_,revP r,h⟩
  exact ⟨u,twin_touch t.1 t.2 u ⟨_,revP l⟩⟩
end Net
end LW.Multi
namespace LW.Multi.Net
open Block Classical
variable {n:Nat} {H:Net n} {a b c d i j x y z u v:V n} {P Q:Trc n}
  {U A B:Reg n} {f g:Edge n}
lemma extend (p:Path H.G.adj a b P) (good:Good H.N P)
    (j:H.Jump x a) (nb:¬(H.Touch b x∧H.Touch b a)):
    ∃i T, H.G.adj x i∧Path H.G.adj i b T∧Good H.N T∧
      (∀j, T.v j → P.v j∨(H.Touch j x∧H.Touch j a))∧
      ((∀j, P.v j → T.v j)∨∃u v W, (H.Touch u x∧H.Touch u a)∧
        H.G.adj u v∧Path H.G.adj v b W∧∀j, W.v j → T.v j):=
  by
    obtain ⟨_,_,e,q,g,s,_,r⟩:=extend_good p good nb (fun _ m=>H.free _ m.1.1) (branch j) (fun _ _=>access)
    exact ⟨_,_,e,q,g,s,r⟩
lemma lift_alt (h:H.pool.Alt a b A):
    ∃P, Path H.G.adj a b P∧Good H.N P∧∀i, P.v i → H.whole A i:=by
  induction h with
  | @one a b e=>
    obtain ⟨f,m,o⟩:=(show H.D a b from e)
    obtain ⟨_,p,k,s⟩:=matching_path H.mat m o
    refine ⟨_,p,?_,?_⟩
    · intro g l
      by_cases z:g=f
      · exact .inl (z.symm ▸ k)
      exact .inr (avoid_other H.mat m l z s)
    intro i v
    left
    have q:=s _ v
    rcases o with ⟨u,w⟩|⟨u,w⟩ <;> rw [u,w] at q
    · exact q
    exact q.symm
  | @join a b c d L R p q j dis l r=>
    obtain ⟨U,u,g,s⟩:=l
    obtain ⟨W,w,k,t⟩:=r
    have za:=node.mp (Pool.adj_node ⟨_,p.rev⟩)
    have zd:=node.mp (Pool.adj_node ⟨_,q⟩)
    obtain ⟨i,V,z,v,m,h,_⟩:=extend (revP u) g (sym j) (fun n=>edge_out za n.1.1)
    have loc:∀i, V.v i → H.whole L i:=by
      intro i a
      exact (h _ a).elim (s _) (fun z=>.inr ⟨_,p.ends.2.1,z.2⟩)
    have cross:∀i, V.v i → W.v i → ¬H.Z i:=by
      intro i x y n
      have no:∀D, ¬H.fringe D i:=fun _ ⟨_,_,r⟩=>edge_out n r.1
      exact dis _ ((loc _ x).resolve_right (no _)) ((t _ y).resolve_right (no _))
    have nd:¬V.v d:=fun e=>cross _ e w.ends.2 zd
    obtain ⟨_,o,h',inc⟩:=meet_good (revP v) w m k (H.G.sym z) cross nd
    refine ⟨_,o,h',?_⟩
    intro i mi
    rcases inc _ mi with x|x
    · rcases loc _ x with y|⟨_,y,f⟩
      · exact .inl (.inl y)
      exact .inr ⟨_,.inl y,f⟩
    rcases t _ x with y|⟨_,y,f⟩
    · exact .inl (.inr y)
    exact .inr ⟨_,.inr y,f⟩
lemma lift (h:H.pool.Alt a b A) (l:H.Jump x a) (r:H.Jump y b)
    (off:¬H.Jump x b):
    ∃i j T, Path H.G.adj i j T∧H.G.adj x i∧H.G.adj j y∧Good H.N T∧
      (∀z, T.v z → H.whole A z)∧∃f∈H.N, T.e f:=by
  obtain ⟨P,p,g,s⟩:=lift_alt h
  have zb:=node.mp (Pool.adj_node ⟨_,h⟩)
  obtain ⟨i,Q,xi,q,k,t,_⟩:=extend p g l (fun n=>edge_out zb n.1.1)
  have sub:∀z, Q.v z → H.whole A z:=fun z m=>
    (t _ m).elim (s _) (fun d=>.inr ⟨_,h.ends.1,d.2⟩)
  have out:∀z, Q.v z → ¬H.Z z → H.Out z:=by
    intro z m n
    rcases sub z m with j|⟨_,_,u⟩
    · obtain ⟨_,e,_⟩:=h.mate j;exact (n (dz e)).elim
    exact u.1
  have ix:∀z, H.Out z → H.G.adj x z → H.Touch z x:=fun _ o e=>touch_near o (H.G.sym e)
  have no:¬(H.Touch i y∧H.Touch i b):=
    fun w=>off (.inr ⟨_,ix _ w.1.1 xi,w.2⟩)
  obtain ⟨j,T,yj,rev,good,inc,rest⟩:=extend (revP q) k r no
  refine ⟨_,_,_,revP rev,xi,H.G.sym yj,good,fun _ m=>
    (inc _ m).elim (sub _) (fun d=>.inr ⟨_,h.ends.2.1,d.2⟩),?_⟩
  apply Classical.byContradiction
  intro none
  have nz:∀z, T.v z → ¬H.Z z:=by
    rintro z m ⟨f,l,d⟩
    have e:=(good f l).resolve_left (fun t=>none ⟨_,l,t⟩)
    exact d.elim (fun h=>e.1 (h ▸ m)) (fun h=>e.2 (h ▸ m))
  have outT:∀z, T.v z → H.Out z:=fun z m=>
    (inc _ m).elim (fun v=>out _ v (nz _ m)) (fun w=>w.1.1)
  rcases rest with m|⟨u,v,W,⟨_,tb⟩,e,w,d⟩
  · exact nz _ (m _ q.ends.2) zb
  have ov:=outT _ (d _ w.ends.1)
  have ib:=Block.Scene.carry (A:=T.v) (B:=fun z=>H.Touch z b) w d
    (touch_extend tb ov (H.G.sym e)) (fun _ _ _ m adj h=>touch_extend h (outT _ m) (H.G.sym adj))
  exact off (.inr ⟨_,ix _ ib.1 xi,ib⟩)
end LW.Multi.Net
namespace LW.Multi.Net
open Block Classical
variable {n:Nat} {H:Net n} {a b c d i j x y z u v:V n} {P Q:Trc n}
  {U A B R:Reg n} {f g:Edge n}
structure Channel (H:Net n) (x a:V n) (U:Reg n):Prop where
  both:∀i, U i → H.Touch i x∧H.Touch i a
  closed:∀i j, U i → H.Out j → H.G.adj i j → U j
  reach:Arm H.G U x a
lemma Channel.contain (l:H.Channel x a U) (m:U i) (p:Path H.dead.adj i j P):
    ∀z, P.v z → U z:=by
  intro z v
  obtain ⟨_,_,t,_,_⟩:=fork p v
  exact propagate (G:=H.dead) U (fun _ _ e h=>l.closed _ _ h e.2.2 e.1) t m
lemma Channel.access (l:H.Channel x a U) (m:U i) (e:H.G.adj i j):Arm H.G U x j:=by
  obtain ⟨_,_,_,p,k⟩:=(l.both _ m).1
  exact .via (H.G.sym k) ((revP p).mono (fun _ _ h=>h.1)) e (l.contain m p)
lemma channel (l:H.Jump x a):H.Channel x a (fun i=>H.Touch i x∧H.Touch i a):=
  ⟨fun _ v=>v,fun _ _ m o e=>⟨touch_extend m.1 o (H.G.sym e),touch_extend m.2 o (H.G.sym e)⟩,branch l⟩
lemma direct (e:H.G.adj x a):H.Channel x a (fun _=>False):=
  ⟨fun _ h=>h.elim,fun _ _ m=>m.elim,.direct e⟩
def component (H:Net n) (z i:V n):=H.Out i∧∃P, Path H.dead.adj z i P
lemma follows (m:H.component z i) (t:H.Touch z x):H.Touch i x:=by
  obtain ⟨o,_,p⟩:=m
  obtain ⟨_,_,_,q,e⟩:=t
  obtain ⟨_,k⟩:=path_chain (revP p) q
  exact ⟨o,_,_,k,e⟩
lemma extend_component (m:H.component z i) (o:H.Out j) (e:H.G.adj i j):
    H.component z j:=by
  obtain ⟨h,_,p⟩:=m
  have t:H.dead.adj i j:=⟨e,h,o⟩
  have d:Apart (point i).v (point j).v:=
    fun _ a b=>H.dead.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
  exact ⟨o,path_chain p ((Path.one _).join (.one _) t d)⟩
lemma via (l:H.Touch z x) (r:H.Touch z a):H.Channel x a (H.component z):=by
  refine ⟨fun _ m=>⟨follows m l,follows m r⟩,fun _ _=>extend_component,?_⟩
  obtain ⟨o,i,_,p,e⟩:=l
  obtain ⟨_,j,_,q,k⟩:=r
  obtain ⟨_,t⟩:=path_chain (revP p) q
  refine .via (H.G.sym e) (t.mono (fun _ _ h=>h.1)) k ?_
  intro v m
  obtain ⟨_,_,u,_,_⟩:=fork t m
  obtain ⟨_,s⟩:=path_chain p u
  exact ⟨propagate (G:=H.dead) H.Out (fun _ _ h _=>h.2.2) s o,_,s⟩
lemma lift_channels (h:H.pool.Alt a b A) (l:H.Channel x a U) (r:H.Channel y b R)
    (off:Apart U R):
    ∃i j T, Path H.G.adj i j T∧H.G.adj x i∧H.G.adj j y∧Good H.N T∧
      (∀z, T.v z → H.whole A z)∧∃f∈H.N, T.e f:=by
  obtain ⟨P,p,g,s⟩:=lift_alt h
  have zb:=node.mp (Pool.adj_node ⟨_,h⟩)
  have za:=node.mp (Pool.adj_node ⟨_,h.rev⟩)
  obtain ⟨i,Q,xi,q,k,t,start,_⟩:=extend_good p g (fun v=>edge_out zb (l.both _ v).1.1)
    (fun _ m=>H.free _ (l.both _ m).1.1) l.reach (fun _ _=>l.access)
  have sub:∀z, Q.v z → H.whole A z:=fun z m=>
    (t _ m).elim (s _) (fun d=>.inr ⟨_,h.ends.1,(l.both _ d).2⟩)
  have out:∀z, Q.v z → ¬H.Z z → H.Out z:=by
    intro z m n
    rcases sub z m with j|⟨_,_,u⟩
    · obtain ⟨_,e,_⟩:=h.mate j;exact (n (dz e)).elim
    exact u.1
  have no:¬R i:=by
    intro m
    have o:=(r.both _ m).1.1
    rcases start with eq|u|⟨z,w,e⟩
    · exact edge_out za (eq ▸ o)
    · exact off _ u m
    exact off _ (l.closed _ _ w o e) m
  obtain ⟨j,T,yj,rev,good,inc,_,rest⟩:=extend_good (revP q) k no
    (fun _ m=>H.free _ (r.both _ m).1.1) r.reach (fun _ _=>r.access)
  refine ⟨_,_,_,revP rev,xi,H.G.sym yj,good,fun _ m=>
    (inc _ m).elim (sub _) (fun d=>.inr ⟨_,h.ends.2.1,(r.both _ d).2⟩),?_⟩
  apply Classical.byContradiction
  intro none
  have nz:∀z, T.v z → ¬H.Z z:=by
    rintro z m ⟨f,l,d⟩
    have e:=(good f l).resolve_left (fun t=>none ⟨_,l,t⟩)
    exact d.elim (fun h=>e.1 (h ▸ m)) (fun h=>e.2 (h ▸ m))
  have outT:∀z, T.v z → H.Out z:=fun z m=>
    (inc _ m).elim (fun v=>out _ v (nz _ m)) (fun w=>(r.both _ w).1.1)
  rcases rest with m|⟨u,v,W,tb,e,w,d⟩
  · exact nz _ (m _ q.ends.2) zb
  exact no (Block.Scene.carry (A:=T.v) (B:=R) w d
    (r.closed _ _ tb (outT _ (d _ w.ends.1)) e)
    (fun _ _ _ m adj h=>r.closed _ _ h (outT _ m) adj))
end LW.Multi.Net
namespace LW.Multi
open Block Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {i x y a b:V n} {A B:Reg n}
noncomputable def card (A:Reg n):=(enum A).length
lemma card_le (A:Reg n):card A ≤ n:=by
  simpa [card,enum] using (List.length_filter_le (fun i=>decide (A i)) (List.finRange n))
lemma card_mono (s:∀i, A i → B i):card A ≤ card B:=
  length_le (nd _) (fun _ h=>mem.mpr (s _ (mem.mp h)))
lemma card_strict (s:∀i, A i → B i) (m:B x) (k:¬A x):card A < card B:=by
  apply Nat.lt_of_not_ge
  intro le
  have p:=perm_of_inclusion (nd A) (R:=enum B) (fun _ h=>mem.mpr (s _ (mem.mp h))) le
  exact k (mem.mp (p.mem_iff.mpr (mem.mpr m)))
lemma card_perm {L:List (V n)} (h:L.Nodup) (s:∀i, i∈L↔A i):card A=L.length:=
  Nat.le_antisymm (length_le (nd A) (fun _ m=>(s _).mpr (mem.mp m)))
    (length_le h (R:=enum A) (fun _ m=>mem.mpr ((s _).mp m)))
lemma card_union (h:Apart A B):card (fun i=>A i∨B i)=card A + card B:=by
  have d:(enum A ++ enum B).Nodup:=List.pairwise_append.mpr
    ⟨nd _,nd _,fun _ m _ t eq=>h _ (mem.mp m) (eq.symm ▸ mem.mp t)⟩
  exact (card_perm d (by simp)).trans (List.length_append)
lemma min_nat {α:Type} (Q:α → Prop) (w:α → Nat) (ex:∃x, Q x):
    ∃x, Q x∧∀y, Q y → w x ≤ w y:=by
  obtain ⟨x,m⟩:=ex
  obtain ⟨z,⟨q,l⟩,f⟩:=attain (fun y=>Q y∧w y ≤ w x) (fun y=>w x - w y)
    (w x) (fun _ _=>Nat.sub_le _ _) ⟨x,m,Nat.le_refl _⟩
  refine ⟨_,q,?_⟩
  intro y h
  by_cases e:w y ≤ w x
  · have:=f y ⟨h,e⟩;omega
  omega
lemma pairs_mem:i∈pairsEnds M↔SupportedBy M i:=by
  simp [pairsEnds,SupportedBy,EndOf]
lemma pairs_size (M:Mat n):(pairsEnds M).length=2*M.length:=by
  induction M with
  | nil=>rfl
  | cons f L ih=>
    change (f.1::f.2::pairsEnds L).length=_
    simp only [List.length_cons];omega
lemma pairs_nd (m:IsMatching G M):(pairsEnds M).Nodup:=by
  induction M with
  | nil=>simp [pairsEnds]
  | cons e L ih=>
    obtain ⟨dis,d⟩:=List.pairwise_cons.mp m.2
    have t:=ih ⟨fun _ h=>m.1 _ (List.mem_cons_of_mem _ h),d⟩
    change (e.1::e.2::pairsEnds L).Nodup
    simp only [List.nodup_cons,List.mem_cons]
    have ne:e.1≠e.2:=by
      have adj:=m.1 e (by simp)
      intro eq;rw [eq] at adj;exact G.ir _ adj
    refine ⟨fun h=>?_,?_,t⟩
    · obtain ⟨i,mi,o⟩:=pairs_mem.mp (h.resolve_left ne)
      exact o.elim (dis i mi).1 (dis i mi).2.1
    intro h
    obtain ⟨i,mi,o⟩:=pairs_mem.mp h
    exact o.elim (dis i mi).2.2.1 (dis i mi).2.2.2
namespace Net
variable {H:Net n}
lemma zcard (H:Net n):card H.Z=2*H.N.length:=
  (card_perm (pairs_nd H.mat) (fun _=>pairs_mem)).trans (pairs_size _)
lemma degree {k:Nat} (conn:KConnected H.G k) (many:k < card H.Z)
    (h:¬H.Out a) (L:List (V n)) (no:a∉L)
    (inc:∀i, ¬H.Out i → H.Jump a i → i≠a → i∈L):k ≤ L.length:=by
  apply Nat.le_of_not_gt
  intro lt
  have ex:∃b, H.Z b∧b∉a::L:=by
    apply Classical.byContradiction
    intro v
    have t:card H.Z ≤ (a::L).length:=length_le (nd _) (fun i m=>
      Classical.byContradiction (fun n=>v ⟨i,mem.mp m,n⟩))
    simp only [List.length_cons] at t
    omega
  obtain ⟨b,z,v⟩:=ex
  simp only [List.mem_cons,not_or] at v
  exact Nat.not_le_of_gt lt (cut (H:=H) (A:=fun i=>i=a) conn L rfl no v.2 v.1
    (fun _ e=>e.symm ▸ h) (edge_out z) (by
      rintro i j rfl o m t
      exact Classical.byContradiction (fun n=>t (inc _ o m n))))
lemma independent_size (sub:∀i, A i → H.Z i) (ind:∀i j, A i → A j → ¬H.D i j):
    card A ≤ H.N.length∧(card A=H.N.length → ∀i j, H.D i j → A i∨A j):=by
  let pick:=fun e:Edge n=>if A e.1 then e.1 else e.2
  have c:∀i∈enum A, i∈H.N.map pick:=by
    intro i m
    have t:=mem.mp m
    obtain ⟨e,me,d⟩:=sub _ t
    refine List.mem_map.mpr ⟨e,me,?_⟩
    rcases d with rfl|rfl
    · simp [pick,t]
    have no:¬A e.1:=fun q=>ind _ _ q t ⟨_,me,.inl ⟨rfl,rfl⟩⟩
    simp [pick,no]
  have le:=length_le (nd _) c
  rw [List.length_map] at le
  refine ⟨le,?_⟩
  intro eq i j d
  have p:=perm_of_inclusion (nd _) c (by rw [List.length_map];exact Nat.le_of_eq eq.symm)
  obtain ⟨e,m,h⟩:=d
  have t:=mem.mp (p.mem_iff.mpr (List.mem_map.mpr ⟨_,m,rfl⟩))
  have w:A e.1∨A e.2:=by
    by_cases k:A e.1
    · exact .inl k
    exact .inr (by simpa [pick,k] using t)
  rcases h with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at w
  · exact w
  exact w.symm
end Net
end LW.Multi
namespace LW.Multi.Net
open Block Pool Classical
variable {n:Nat} {H:Net n} {a b c d i j x y z u v:V n} {P Q:Trc n}
  {U A B R:Reg n} {f g:Edge n}
lemma two_steps (l:H.D a x) (r:H.D b y) (ne:a≠b) (off:¬H.D a b)
    (e:H.Jump x y):H.pool.adj a b:=by
  have d:Apart (fun i=>i=a∨i=x) (fun i=>i=y∨i=b):=by
    rintro i (rfl|rfl) (eq|eq)
    · exact off (eq.symm ▸ dsym r)
    · exact ne eq
    · subst y;exact ne (du (dsym l) (dsym r))
    exact off (eq ▸ l)
  exact ⟨_,(Alt.one (H:=H.pool) l).join (.one (dsym r)) e d⟩
lemma twin_size (H:Net n) (a:V n):
    card (H.pool.twins a) ≤ H.N.length∧(card (H.pool.twins a)=H.N.length → 
      ∀i j, H.D i j → H.pool.twins a i∨H.pool.twins a j):=
  independent_size (fun _ t=>node.mp t.1)
    (fun _ _ p q e=>private_side p q (edge (H:=H.pool) e))
lemma twin_mates (l:H.D a x) (r:H.D b y) (p:H.pool.twins i a) (q:H.pool.twins i b)
    (ne:x≠y):¬H.Jump x y:=
  fun e=>private_side p q (two_steps l r
    (fun eq=>ne (du (eq ▸ l) r))
    (fun d=>private_side p q (edge (H:=H.pool) d)) e)
lemma minimal_closed (_h:H.pool.node a)
    (least:∀z, H.pool.node z → H.pool.size a ≤ H.pool.size z)
    (m:H.pool.adj a x) (z:H.pool.node y) (e:H.Jump x y):H.pool.zone a y:=by
  by_cases t:H.pool.adj a y
  · exact .inl t
  have sub:=nesting (H:=H.pool) e m t
  have p:=perm_of_inclusion (nd (H.pool.adj y)) (R:=enum (H.pool.adj a))
    (fun i h=>mem.mpr (sub _ (mem.mp h))) (least y z)
  exact .inr ⟨z,fun i=>by simpa using (p.mem_iff (a:=i))⟩
lemma nonmate (conn:KConnected H.G H.N.length) (k:2 ≤ H.N.length)
    (all:∀i, ¬H.Out i → H.Z i):
    ∃x y, H.pool.adj x y∧H.Jump x y∧¬H.D x y:=by
  apply Classical.byContradiction
  intro no
  have rule:∀i j, H.pool.adj i j → H.Jump i j → H.D i j:=
    fun _ _ t u=>Classical.byContradiction (fun h=>no ⟨_,_,t,u,h⟩)
  obtain ⟨f,m⟩:=List.exists_mem_of_length_pos (show 0 < H.N.length by omega)
  obtain ⟨a,na,least⟩:=min_nat H.pool.node H.pool.size ⟨f.1,f.2,f,m,.inl ⟨rfl,rfl⟩⟩
  let S:=H.pool.adj a
  let T:=H.pool.twins a
  have z:H.N.length < card H.Z:=by rw [zcard];omega
  have cover:∀i, H.Z i → S i∨T i:=by
    intro i h
    by_cases e:card T=H.N.length
    · obtain ⟨j,d⟩:=node.mpr h
      rcases (H.twin_size a).2 e _ _ d with l|l
      · exact .inr l
      exact .inl ((l.2 _).mp (edge (H:=H.pool) (dsym d)))
    apply Classical.byContradiction
    intro ni
    obtain ⟨b,d⟩:=id na
    have t:=edge (H:=H.pool) d
    have cut':=cut (H:=H) (A:=S) conn (enum T) t
      (fun u=>exclusive (mem.mp u) t) (fun u=>ni (.inr (mem.mp u))) (fun u=>ni (.inl u))
      (fun _ v=>edge_out (node.mp (adj_node v))) (edge_out h)
      (fun _ _ m out j n=>(minimal_closed na least m (node.mpr (all _ out)) j).resolve_right
        (fun l=>n (mem.mpr l)))
    exact e (Nat.le_antisymm (H.twin_size a).1 cut')
  obtain ⟨b,d⟩:=id na
  have t:=edge (H:=H.pool) d
  have nt:¬T b:=fun h=>exclusive h t
  have sa:T a:=self na
  have eq:card T=H.N.length:=by
    have deg:=degree (H:=H) (a:=a) conn z (edge_out (node.mp na)) (b::(enum T).erase a)
      (by simp [show a≠b from fun e=>H.pool.irr _ (e ▸ d),(nd T).not_mem_erase])
      (by
        intro i v e n
        rcases cover i (all _ v) with l|l
        · exact List.mem_cons.mpr (.inl (du (rule _ _ l e) d))
        exact List.mem_cons.mpr (.inr ((List.mem_erase_of_ne n).mpr (mem.mpr l))))
    rw [List.length_cons,List.length_erase_of_mem (mem.mpr sa)] at deg
    have pos:=List.length_pos_of_mem (mem.mpr sa)
    exact Nat.le_antisymm (H.twin_size a).1 (by unfold card;omega)
  have deg:=degree (H:=H) (a:=b) conn z (edge_out (node.mp (adj_node t))) [a]
    (by simp [show b≠a from fun e=>H.pool.irr _ (e ▸ d)]) (by
      intro i v e n
      by_cases hi:T i
      · have l:=rule i b ((hi.2 _).mpr t) (sym e)
        exact List.mem_singleton.mpr (du (dsym l) (dsym d))
      obtain ⟨j,r⟩:=node.mpr (all _ v)
      have w:=((H.twin_size a).2 eq _ _ r).resolve_left hi
      exact (twin_mates (H:=H) d (dsym r) sa w n.symm e).elim)
  simp at deg;omega
end LW.Multi.Net
namespace LW.Multi
open Block Classical
variable {n:Nat} {H:Net n} {G:Graph n} {M:Mat n} {P Q:Trc n} {a b x y:V n}
def Positive (G:Graph n) (M:Mat n):=
  ∃C, Cycle G.adj C∧Good M C∧∃f∈M, C.e f
lemma close_good (p:Path G.adj a b P) (e:G.adj b a) (g:Good M P)
    (l:3 ≤ P.size) (z:SupportedBy M b):Positive G M:=by
  obtain ⟨f,m,t⟩:=z
  have k:=(g f m).resolve_right (fun v=>t.elim (fun h=>v.1 (h ▸ p.ends.2))
    (fun h=>v.2 (h ▸ p.ends.2)))
  exact ⟨_,⟨_,_,_,p,e,l,rfl⟩,fun _ u=>(g _ u).imp_left Or.inl,_,m,.inl k⟩
lemma Net.direct_cycle (p:Path H.G.adj a b P) (g:Good H.N P)
    (e:H.G.adj b a) (z:H.Z b) (no:¬H.D a b):Positive H.G H.N:=by
  apply close_good p e g _ z
  obtain ⟨f,m,t⟩:=z
  have k:=(g f m).resolve_right (fun v=>t.elim (fun h=>v.1 (h ▸ p.ends.2))
    (fun h=>v.2 (h ▸ p.ends.2)))
  obtain ⟨x,y,U,W,o,u,w,_,rfl⟩:=splitEdge p k
  have:=u.size_pos;have:=w.size_pos
  change 3 ≤ U.size + W.size
  apply Classical.byContradiction;intro n
  have l:=u.short (by omega)
  have r:=w.short (by omega)
  exact no ⟨_,m,l.symm ▸ r ▸ o⟩
lemma Net.close_out (p:Path H.G.adj a b P) (g:Good H.N P) (z:H.Z b)
    (q:Path H.G.adj x y Q) (sub:∀i, Q.v i → H.Out i)
    (d:Apart Q.v P.v) (e:H.G.adj b x) (t:H.G.adj y a):Positive H.G H.N:=by
  have h:Good H.N Q:=fun _ m=>.inr
    ⟨fun v=>H.free _ (sub _ v) ⟨_,m,.inl rfl⟩,fun v=>H.free _ (sub _ v) ⟨_,m,.inr rfl⟩⟩
  exact Net.direct_cycle (H:=H) (q.join p t d) (glue_good h g _ _) e z
    (fun o=>H.free _ (sub _ q.ends.1) (dz o))
lemma Net.jump_cycle (p:Path H.G.adj a b P) (g:Good H.N P)
    (e:H.Jump a b) (z:H.Z b) (no:¬H.D a b):Positive H.G H.N:=by
  rcases e with t|⟨i,l,r⟩
  · exact direct_cycle p g (H.G.sym t) z no
  by_cases d:Apart (fun j=>H.Touch j b) P.v
  · obtain ⟨_,_,_,q,u,v,h⟩:=touch_path r l
    exact close_out p g z q (fun _ m=>(h _ m).1.1) (fun _ m=>d _ (h _ m).1) u v
  obtain ⟨j,m,h⟩:∃j, P.v j∧H.Touch j b:=
    Classical.byContradiction (fun n=>d (fun _ l r=>n ⟨_,r,l⟩))
  obtain ⟨u,v,W,_,t,uv,w,k,sep,_⟩:=last_contact p g (A:=fun j=>H.Touch j b)
    (fun _ _ v=>H.free _ v.1) m h (fun t=>edge_out z t.1)
  obtain ⟨o,_,L,q,e⟩:=t
  have all:∀j, L.v j → H.Touch j b:=by
    intro j v
    obtain ⟨_,_,p,r,_⟩:=fork q v
    exact ⟨propagate (G:=H.dead) H.Out (fun _ _ h _=>h.2.2) p o,_,_,revP r,e⟩
  exact close_out w k z ((revP q).mono (fun _ _ e=>e.1))
    (fun _ m=>(all _ m).1) (fun _ m=>sep _ (all _ m)) (H.G.sym e) uv

-- 构造至少覆盖一条匹配边的好圈。
lemma first_cycle (h:Hyp G M) (k:2 ≤ M.length):Positive G M:=by
  let H:Net n:=⟨G,M,fun i=>¬SupportedBy M i,h.mat,fun _ m=>m⟩
  obtain ⟨x,y,⟨_,p⟩,j,ne⟩:=Net.nonmate (H:=H) h.conn k (fun _ e=>Classical.byContradiction e)
  obtain ⟨_,q,g,_⟩:=Net.lift_alt p
  exact H.jump_cycle q g j (Net.node.mp (Pool.adj_node ⟨_,p⟩)) ne
lemma first_best (h:Hyp G M) (k:2 ≤ M.length):
    ∃C, Cycle G.adj C∧Good M C∧(∃f∈M, C.e f)∧
      ∀D, Cycle G.adj D → Good M D → score D M ≤ score C M:=by
  obtain ⟨C,p,g,f,m,e⟩:=first_cycle h k
  obtain ⟨D,⟨q,u⟩,opt⟩:=attain (fun T=>Cycle G.adj T∧Good M T)
    (fun T=>score T M) M.length (fun _ _=>count_le _ _) ⟨C,p,g⟩
  refine ⟨D,q,u,?_,fun _ c s=>opt _ ⟨c,s⟩⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨le,t⟩:=score_mono (C:=D) (D:=C) (M:=M) (fun i l k=>(no ⟨i,l,k⟩).elim)
  exact no ⟨_,m,t (Nat.le_antisymm le (opt _ ⟨p,g⟩)) _ m e⟩
end LW.Multi
namespace LW.Multi
open Block HopOne Classical
variable {n:Nat} {G:Graph n} {M:Mat n} {x y z a b:V n} {f:Edge n} {C P:Trc n}
lemma filter_mat (m:IsMatching G M) (p:Edge n → Bool):IsMatching G (M.filter p):=
  ⟨fun _ h=>m.1 _ (List.mem_filter.mp h).1,List.Pairwise.filter _ m.2⟩
noncomputable def missed (M:Mat n) (C:Trc n):=M.filter (fun e=>decide (¬C.e e))
noncomputable def seen (M:Mat n) (C:Trc n):=M.filter (fun e=>decide (C.e e))
@[simp] theorem mem_missed:f∈missed M C↔f∈M∧¬C.e f:=by simp [missed]
@[simp] theorem mem_seen:f∈seen M C↔f∈M∧C.e f:=by simp [seen]
lemma partition (M:Mat n) (C:Trc n):
    (seen M C).length=score C M∧(missed M C).length+score C M=M.length:=by
  induction M with
  | nil=>simp [seen,missed,score]
  | cons e L ih=>
    by_cases h:C.e e <;> simp [seen,missed,score,h] at * <;> omega
structure Context (n:Nat) where
  G:Graph n
  M:Mat n
  N:Mat n
  h:Hyp G M
  mx:Maximal G M
  k:3 ≤ M.length
  many:2 ≤ N.length
  mat:IsMatching G N
namespace Context
variable (F:Context n)
abbrev q:=F.M.length - F.N.length
def Z:=SupportedBy F.N
def net (C:Trc n):Net n:=
  ⟨F.G,F.N,fun i=>¬C.v i∧¬F.Z i,F.mat,fun _ h=>h.2⟩
structure Top (C:Trc n):Prop where
  cy:Cycle F.G.adj C
  good:Good F.M C
  rest:missed F.M C=F.N
  used:∃e∈F.M, C.e e
  best:∀D, Cycle F.G.adj D → Good F.M D → score D F.M ≤ score C F.M
variable {F}
lemma Top.miss (t:F.Top C):f∈F.N↔f∈F.M∧¬C.e f:=
  t.rest ▸ mem_missed
lemma Top.score_eq (t:F.Top C):score C F.M=F.q:=by
  have z:=(partition F.M C).2
  rw [t.rest] at z;unfold q;omega
lemma Top.count (t:F.Top C):F.N.length+F.q=F.M.length:=by
  have z:=(partition F.M C).2;rw [t.rest,t.score_eq] at z;exact z
lemma Top.pos (t:F.Top C):1 ≤ F.q:=by
  obtain ⟨_,m,e⟩:=t.used
  have l:=List.length_pos_of_mem (mem_seen.mpr ⟨m,e⟩)
  rw [(partition F.M C).1,t.score_eq] at l;exact l
lemma Top.off (t:F.Top C):Apart C.v F.Z:=by
  rintro i v ⟨f,m,h⟩
  obtain ⟨l,k⟩:=t.miss.mp m
  have z:=(t.good f l).resolve_left k
  exact h.elim (fun e=>z.1 (e ▸ v)) (fun e=>z.2 (e ▸ v))
lemma Top.replace (t:F.Top C) (cy:Cycle F.G.adj P) (off:Apart P.v F.Z)
    (keep:∀i∈F.M, C.e i → P.e i):F.Top P:=by
  have eq:∀i∈F.M, C.e i↔P.e i:=by
    intro i m
    refine ⟨keep _ m,fun e=>Classical.byContradiction ?_⟩
    exact fun z=>off _ (cy.inc e).1 ⟨_,t.miss.mpr ⟨m,z⟩,.inl rfl⟩
  have s:=Nat.le_antisymm (score_mono (M:=F.M) (fun i m=>(eq i m).mp)).1
    (score_mono (M:=F.M) (fun i m=>(eq i m).mpr)).1
  obtain ⟨_,m,z⟩:=t.used
  refine ⟨cy,?_,?_,⟨_,m,keep _ m z⟩,fun _ c d=>s ▸ t.best _ c d⟩
  · intro i m
    by_cases v:C.e i
    · exact .inl (keep _ m v)
    have u:=t.miss.mpr ⟨m,v⟩
    exact .inr ⟨fun a=>off _ a ⟨_,u,.inl rfl⟩,fun a=>off _ a ⟨_,u,.inr rfl⟩⟩
  rw [← t.rest]
  apply List.filter_congr
  intro i m;simp [eq _ m]
lemma Top.gain (t:F.Top C) (cy:Cycle F.G.adj P) (good:Good F.N P)
    (keep:∀i∈F.M, C.e i → P.e i) (m:f∈F.N) (e:P.e f):False:=by
  have g:Good F.M P:=by
    intro i h
    by_cases v:C.e i
    · exact .inl (keep _ h v)
    exact good _ (t.miss.mpr ⟨h,v⟩)
  have l:=t.best _ cy g
  obtain ⟨a,b⟩:=score_mono keep
  obtain ⟨u,v⟩:=t.miss.mp m
  exact v (b (Nat.le_antisymm a l) _ u e)
lemma Top.rows (h:F.Top C):
    ∃L:List (Row F.G F.M C), L.length=score C F.M∧
      (∀i, C.v i → ∃r∈L, r.P.v i)∧(pairsEnds (seen F.M C)).Perm (ends L):=by
  obtain ⟨g,mg,hit⟩:=h.used
  obtain ⟨T,p,eq⟩:=openEdge h.cy hit
  have sz:3 ≤ T.size:=by
    have s:3 ≤ C.size:=by obtain ⟨_,_,_,_,_,l,e⟩:=h.cy;rw [e];exact l
    rw [eq] at s;exact s
  have nt:¬T.e g:=by
    intro e
    rcases peel p with ⟨_,rfl⟩|⟨z,Q,q,_,_,rfl⟩
    · contradiction
    have t:=path_unique p (show (glue (point g.1) Q g.1 z).e (g.1,g.2) from e)
      (y:=z) (.inr (.inr (.inl ⟨rfl,rfl⟩)))
    subst z
    rcases peel q with ⟨_,rfl⟩|⟨_,_,t,_,no,_⟩
    · simp [glue,point] at sz
    exact no t.ends.2
  have sub:∀i, T.e i → C.e i:=by rw [eq];exact fun _ h=>.inl h
  obtain ⟨le,strict⟩:=score_mono (M:=F.M) (fun i _=>sub i)
  have lt:score T F.M < score C F.M:=
    Nat.lt_of_le_of_ne le (fun e=>nt (strict e g mg hit))
  obtain ⟨L,l,c,a,b,k⟩:=path_rows p (C:=C) (by rw [eq];exact fun _ m=>m) sub
  have inc:∀i∈pairsEnds (seen F.M C), i∈ends L:=by
    intro i m
    obtain ⟨e,d,h⟩:=pairs_mem.mp m
    obtain ⟨me,he⟩:=mem_seen.mp d
    rw [eq] at he
    have both:e.1∈ends L∧e.2∈ends L:=by
      rcases (show T.e e∨Same e g.1 g.2 from he) with z|⟨u,v⟩|⟨u,v⟩
      · exact k _ me z
      · rw [u,v];exact ⟨a,b⟩
      rw [u,v];exact ⟨b,a⟩
    exact h.elim (fun t=>t.symm ▸ both.1) (fun t=>t.symm ▸ both.2)
  have:=pairs_size (seen F.M C)
  have:=(partition F.M C).1
  have:=ends_len L
  have perm:=perm_of_inclusion (L:=pairsEnds (seen F.M C)) (pairs_nd (filter_mat F.h.mat (fun e=>decide (C.e e)))) inc (by omega)
  have:=perm.length_eq
  exact ⟨L,by omega,fun i m=>c i (by rw [eq] at m;exact m),perm⟩
end Context
end LW.Multi
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
def Reaches (F:Context n) (C:Trc n) (A:Reg n) (x:V n):=
  ∃a, A a∧(F.net C).Jump x a
structure Linked (F:Context n) (C:Trc n) (A B:Reg n):Prop where
  top:F.Top C
  left:∀a, A a → F.Z a
  right:∀b, B b → F.Z b
  apart:Apart A B
  conn:∀a b, A a → B b → ∃R, (F.net C).pool.Alt a b R∧∀i, R i → A i∨B i
lemma Linked.swap (h:F.Linked C A B):F.Linked C B A:=by
  refine ⟨h.top,h.right,h.left,h.apart.symm,?_⟩
  intro b a l r
  obtain ⟨_,p,s⟩:=h.conn _ _ r l
  exact ⟨_,p.rev,fun _ m=>(s _ m).symm⟩
lemma Top.no_join (t:F.Top C) (p:Path F.G.adj x y P) (q:Path F.G.adj a b Q)
    (dis:Apart P.v Q.v) (px:Good F.N P) (qx:Good F.N Q)
    (keep:∀i∈F.M, C.e i → P.e i)
    (xa:F.G.adj x a) (by':F.G.adj b y) (mf:f∈F.N) (hit:Q.e f):False:=by
  have ne:a≠b:=by
    intro eq;subst b
    rcases peel q with ⟨_,rfl⟩|⟨_,_,r,_,no,_⟩
    · exact False.elim hit
    exact no r.ends.2
  have cy:Cycle F.G.adj (close (glue P Q y b) x a):=by
    refine ⟨_,_,_,p.join (revP q) (F.G.sym by') dis,F.G.sym xa,?_,rfl⟩
    have:=p.size_pos;have:=q.size_two ne;simp only [glue];omega
  exact t.gain cy (fun _ m=>(glue_good px qx y b _ m).imp_left Or.inl)
    (fun _ m e=>.inl (.inl (keep _ m e))) mf (.inl (.inr (.inl hit)))
lemma Linked.intersect (h:F.Linked C A B) (l:A a) (r:B b)
    (s:OnSegment F.G F.M C x y) (ne:x≠y)
    (u:(F.net C).Channel x a U) (v:(F.net C).Channel y b W):
    ∃i, U i∧W i:=by
  apply Classical.byContradiction
  intro no
  obtain ⟨R,alt,sub⟩:=h.conn _ _ l r
  obtain ⟨_,_,_,q,xa,by',good,inc,_,m,e⟩:=
    Net.lift_channels alt u v (fun _ a b=>no ⟨_,a,b⟩)
  obtain ⟨_,mg,hit⟩:=h.top.used
  obtain ⟨_,p,ps,k⟩:=complement_segment h.top.cy hit mg s ne.symm
  apply h.top.no_join (revP p) q _ _ good k xa by' m e
  · intro i z t
    rcases inc _ t with d|⟨_,_,w⟩
    · exact h.top.off _ (ps _ z) ((sub _ d).elim (h.left _) (h.right _))
    exact w.1.1 (ps _ z)
  intro g mg
  exact .inr ⟨fun z=>h.top.off _ (ps _ z) ⟨_,mg,.inl rfl⟩,
    fun z=>h.top.off _ (ps _ z) ⟨_,mg,.inr rfl⟩⟩
lemma Linked.contact (h:F.Linked C A B) (l:A a) (r:B b)
    (s:OnSegment F.G F.M C x y) (ne:x≠y)
    (u:(F.net C).Jump x a) (v:(F.net C).Jump y b):
    ∃i, (F.net C).Touch i x∧(F.net C).Touch i y∧(F.net C).Touch i a∧
      (F.net C).Touch i b∧∀j, OnSegment F.G F.M C x j → 
        F.Reaches C (fun k=>A k∨B k) j → (F.net C).Touch i j:=by
  obtain ⟨i,⟨ix,ia⟩,iy,ib⟩:=h.intersect l r s ne (Net.channel u) (Net.channel v)
  refine ⟨_,ix,iy,ia,ib,?_⟩
  rintro j q ⟨t,m,e⟩
  by_cases jx:j=x
  · subst j;exact ix
  by_cases jy:j=y
  · subst j;exact iy
  have aux:∃w, (F.net C).component i w∧(F.net C).Touch w j:=by
    rcases m with k|k
    · obtain ⟨w,⟨d,_⟩,p⟩:=h.intersect k r (segment_chain h.top.cy q s) jy
        (Net.channel e) (Net.via iy ib)
      exact ⟨_,p,d⟩
    obtain ⟨w,p,d,_⟩:=h.intersect l k q (Ne.symm jx) (Net.via ix ia) (Net.channel e)
    exact ⟨_,p,d⟩
  obtain ⟨_,⟨_,_,p⟩,m⟩:=aux
  exact Net.follows ⟨ix.1,_,revP p⟩ m
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
lemma trim_before {a:V n} {P:Trc n} (h:F.Top C) (p:Path F.G.adj a x P)
    (sub:∀i, P.e i → C.e i) (s:OnSegment F.G F.M C x a)
    (w:WalkIn F.M P a y) (m:A y):
    ∃b T, Path F.G.adj b x T∧A b∧OnSegment F.G F.M C x b∧
      (∀z, T.v z → P.v z)∧(∀i∈F.M, P.e i → T.e i)∧
      ∀z, P.v z → A z → T.v z:=by
  by_cases v:A a
  · exact ⟨_,_,p,v,s,fun _ m=>m,fun _ _ m=>m,fun _ t _=>t⟩
  have ne:y≠a:=fun e=>v (e ▸ m)
  rcases peel p with ⟨_,rfl⟩|⟨c,Q,q,e,na,rfl⟩
  · exact (ne (w (point a).v rfl (fun _ _ _ e _=>False.elim e))).elim
  have fr:Free F.M a c:=by
    apply Classical.byContradiction
    intro no
    apply ne
    apply w (fun z=>z=a) rfl
    intro i j t u f
    subst i
    rcases (show False∨Q.e (a,j)∨(a=a∧j=c)∨(a=c∧j=a) from u)
      with l|l|⟨_,rfl⟩|⟨_,k⟩
    · exact l.elim
    · exact (na (q.inc l).1).elim
    · exact (no f).elim
    exact k
  have z:=tailWalk q na w ne
  simp only [if_pos rfl] at z
  have k:=Scene.one_step h.cy (sub (a,c) (.inr (.inr (.inl ⟨rfl,rfl⟩)))) fr
  obtain ⟨_,_,t,l,r,i,g,u⟩:=trim_before h q (fun _ e=>sub _ (.inr (.inl e)))
    (segment_chain h.cy (seg_sym h.cy s) k) z m
  refine ⟨_,_,t,l,r,fun _ m=>.inr (i _ m),?_,?_⟩
  · intro j mj e
    exact g _ mj ((Or.resolve_left e (fun h=>h)).resolve_right (fr _ mj))
  intro b t m
  exact u _ (Or.resolve_left t (fun eq=>v ((show b=a from eq) ▸ m))) m
termination_by P.size
decreasing_by subst_vars;simp [glue,point]
lemma first_on (h:F.Top C) (s:OnSegment F.G F.M C x y) (ne:x≠y) (m:A y):
    ∃b T, Path F.G.adj b x T∧A b∧OnSegment F.G F.M C x b∧
      (∀z, T.v z → C.v z)∧(∀i∈F.M, C.e i → T.e i)∧
      ∀z, C.v z → A z → T.v z:=by
  obtain ⟨_,_,_,p⟩:=s
  rcases peel_rel p with ⟨e,_⟩|⟨z,Q,q,edge,na,_⟩
  · exact (ne e).elim
  obtain ⟨P,t,eq⟩:=openEdge h.cy edge.2
  change C=close P x z at eq
  have w:WalkIn F.M P z y:=walk_without (y:=z) q (by
    intro i j k;rw [← eq];exact ⟨k.2,k.1.2⟩) na
  obtain ⟨b,T,u,d,s,v,k,r⟩:=trim_before h (revP t)
    (by rw [eq];exact fun _ e=>.inl e) (Scene.one_step h.cy edge.2 edge.1.2) w m
  refine ⟨_,_,u,d,s,by rw [eq];exact v,?_,by rw [eq];exact r⟩
  intro i mi e
  rw [eq] at e
  exact k _ mi (Or.resolve_right e (edge.1.2 _ mi))
structure Change (F:Context n) (C P:Trc n) (A B:Reg n):Prop where
  top:F.Top P
  less:∀a z, (F.net P).Touch z a → A a∨B a → (F.net C).Touch z a
  drop:∃z, P.v z∧(F.net C).fringe A z
lemma Linked.change (h:F.Linked C A B) (s:OnSegment F.G F.M C x y)
    (ne:x≠y) (l:F.Reaches C A x) (r:F.Reaches C B y):
    ∃P, F.Change C P A B:=by
  obtain ⟨a,u,j⟩:=l
  obtain ⟨b,v,k⟩:=r
  obtain ⟨z,zx,zy,za,zb,all⟩:=h.contact u v s ne j k
  let D:Reg n:=fun i=>A i∨B i
  obtain ⟨w,T,t,m,sw,sub,keep,safe⟩:=first_on h.top s ne
    (A:=F.Reaches C D) ⟨b,.inr v,k⟩
  have zw:=all _ sw m
  obtain ⟨o,i,U,p,xi⟩:=zx
  obtain ⟨_,j,W,q,jw⟩:=zw
  obtain ⟨R,r⟩:=path_chain (revP p) q
  have vi:=propagate (G:=(F.net C).dead) (F.net C).Out (fun _ _ e _=>e.2.2) p o
  have outside:∀i, R.v i → (F.net C).Out i:=by
    intro y m
    obtain ⟨_,_,s,_,_⟩:=fork r m
    exact propagate (G:=(F.net C).dead) (F.net C).Out (fun _ _ e _=>e.2.2) s vi
  let P:=close (glue T R x i) w j
  have dis:Apart T.v R.v:=fun _ m k=>(outside _ k).1 (sub _ m)
  have cy:Cycle F.G.adj P:=by
    refine ⟨_,_,_,t.join (r.mono (fun _ _ e=>e.1)) (F.G.sym xi) dis,jw,?_,rfl⟩
    obtain ⟨f,m,e⟩:=h.top.used
    have ne:w≠x:=by
      intro eq;subst x
      have hit:=keep _ m e
      rcases peel t with ⟨_,rfl⟩|⟨_,_,p,_,n,_⟩
      · exact False.elim hit
      exact n p.ends.2
    have:=t.size_two ne;have:=r.size_pos;simp only [glue];omega
  have off:Apart P.v F.Z:=fun _ m t=>Or.elim m (fun k=>h.top.off _ (sub _ k) t)
    (fun k=>(outside _ k).2 t)
  have top:=h.top.replace cy off (fun _ m e=>.inl (.inl (keep _ m e)))
  refine ⟨P,top,?_,⟨i,.inr r.ends.1,a,u,Net.follows ⟨vi,_,p⟩ za⟩⟩
  intro a z hit da
  obtain ⟨oz,l,L,path,e⟩:=hit
  have old:(F.net C).Out l:=by
    have ol:=propagate (G:=(F.net P).dead) (F.net P).Out (fun _ _ e _=>e.2.2) path oz
    exact ⟨fun c=>ol.1 (.inl (safe _ c ⟨a,da,.inl e⟩)),ol.2⟩
  have step:∀i j, (F.net P).dead.adj i j → (F.net C).Touch i a → (F.net C).Touch j a:=by
    intro i j e m
    have out:(F.net C).Out j:=
      ⟨fun c=>e.2.2.1 (.inl (safe _ c ⟨a,da,.inr ⟨_,Net.touch_near m.1 e.1,m⟩⟩)),e.2.2.2⟩
    exact Net.touch_extend m out (F.G.sym e.1)
  exact propagate (G:=(F.net P).dead) (fun i=>(F.net C).Touch i a) step
    (revP path) (Net.touch_near old e)
lemma Change.jump (h:F.Change C P A B) (m:A a∨B a) (e:(F.net P).Jump a b):
    (F.net C).Jump a b:=by
  rcases e with l|⟨z,p,q⟩
  · exact .inl l
  obtain ⟨o,i,Q,t,ib⟩:=q
  have step:∀j, Q.v j → (F.net P).Touch j a:=by
    intro j v
    obtain ⟨_,_,r,_,_⟩:=fork t v
    exact Net.follows ⟨propagate (G:=(F.net P).dead) (F.net P).Out (fun _ _ e _=>e.2.2) r o,_,r⟩ p
  have ia:=h.less _ _ (step i t.ends.2) m
  exact .inr ⟨_,ia,Net.touch_near ia.1 ib⟩
lemma Change.smaller (h:F.Change C P A B) (inc:∀i, A i → U i)
    (sub:∀i, U i → A i∨B i):
    card ((F.net P).fringe U) < card ((F.net C).fringe U):=by
  obtain ⟨z,m,a,d,r⟩:=h.drop
  apply card_strict _ (show (F.net C).fringe U z from ⟨_,inc _ d,r⟩)
  · rintro ⟨_,_,p⟩;exact p.1.1 m
  rintro i ⟨b,x,t⟩
  exact ⟨_,x,h.less _ _ t (sub _ x)⟩
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
def union (A B:Reg n):=fun i=>A i∨B i
def inside (F:Context n) (C:Trc n):=fun i=>C.v i∨F.Z i
def stable (F:Context n) (C:Trc n) (A B:Reg n):=
  ∀x y, F.Reaches C A x → F.Reaches C B y → OnSegment F.G F.M C x y → x=y
structure Division (F:Context n) (C:Trc n) (A B:Reg n):Prop extends F.Linked C A B where
  one:∃i, A i
  two:∃i, B i
  paired:∀i j, union A B i → (F.net C).D i j → union A B j
  quiet:∀i j, A i → F.Z j → (F.net C).Jump i j → union A B j
  start:F.stable C A B
namespace Division
variable (h:F.Division C A B)
include h
lemma zone (m:union A B x):F.Z x:=m.elim (h.left _) (h.right _)
lemma outside (m:C.v x):¬union A B x:=fun t=>h.top.off _ m (h.zone t)
noncomputable def extra (_h:F.Division C A B):=
  F.N.filter (fun f=>decide (¬union A B f.1))
@[simp] theorem extra_mem:f∈h.extra↔f∈F.N∧¬union A B f.1:=by simp [extra]
lemma extra_off (m:f∈h.extra):¬union A B f.1∧¬union A B f.2:=by
  obtain ⟨e,t⟩:=h.extra_mem.mp m
  exact ⟨t,fun k=>t (h.paired _ _ k ⟨_,e,.inr ⟨rfl,rfl⟩⟩)⟩
lemma extra_vertex:SupportedBy h.extra x↔F.Z x∧¬union A B x:=by
  constructor
  · rintro ⟨f,m,d⟩
    have e:=h.extra_off m
    exact ⟨⟨_,(h.extra_mem.mp m).1,d⟩,d.elim (fun k=>k.symm ▸ e.1) (fun k=>k.symm ▸ e.2)⟩
  rintro ⟨⟨f,m,d⟩,u⟩
  refine ⟨_,h.extra_mem.mpr ⟨m,?_⟩,d⟩
  rcases d with rfl|rfl
  · exact u
  exact fun k=>u (h.paired _ _ k ⟨_,m,.inl ⟨rfl,rfl⟩⟩)
lemma budget:card A + card B + 2*F.q + 2*h.extra.length=2*F.M.length:=by
  have t:F.Z=union (union A B) (SupportedBy h.extra):=by
    funext i;apply propext
    constructor
    · intro z
      by_cases m:union A B i
      · exact .inl m
      exact .inr (h.extra_vertex.mpr ⟨z,m⟩)
    exact fun m=>m.elim (h.zone) (fun k=>(h.extra_vertex.mp k).1)
  have d:Apart (union A B) (SupportedBy h.extra):=fun _ m k=>(h.extra_vertex.mp k).2 m
  have l:=card_union d
  change card (union (union A B) (SupportedBy h.extra))=card (union A B) + _ at l
  have e:IsMatching F.G h.extra:=filter_mat F.mat _
  have l':card (union A B)=card A+card B:=card_union h.apart
  have c:=card_perm (A:=SupportedBy h.extra) (pairs_nd e) (fun _=>pairs_mem)
  rw [← t,l',c,pairs_size] at l
  have z:card F.Z=2*F.N.length:=(F.net C).zcard
  have:=h.top.count
  omega
noncomputable def arena (h:F.Division C A B):Arena n where
  G:=F.G
  M:=F.M
  C:=C
  ban:=fun i=>F.Z i∨(F.net C).fringe (union A B) i
  cy:=h.top.cy
  off:=by
    rintro i m (z|⟨_,_,t⟩)
    · exact h.top.off _ m z
    exact t.1.1 m
  E:=h.extra
  sub:=fun _ m=>(h.top.miss.mp (h.extra_mem.mp m).1).1
  mat:=F.h.mat
  out:=fun _ m=>⟨.inl ⟨_,(h.extra_mem.mp m).1,.inl rfl⟩,
    .inl ⟨_,(h.extra_mem.mp m).1,.inr rfl⟩⟩
  used:=h.top.used
lemma base:h.arena.base i↔F.inside C i∧¬union A B i:=by
  constructor
  · rintro (c|⟨j,f,m,d⟩)
    · exact ⟨.inl c,h.outside c⟩
    have k:=h.extra_vertex.mp ⟨_,m,d.elim (fun e=>.inl e.1.symm) (fun e=>.inr e.2.symm)⟩
    exact ⟨.inr k.1,k.2⟩
  rintro ⟨c|z,n⟩
  · exact .inl c
  obtain ⟨f,m,d⟩:=h.extra_vertex.mpr ⟨z,n⟩
  rcases d with rfl|rfl
  · exact .inr ⟨_,_,m,.inl ⟨rfl,rfl⟩⟩
  exact .inr ⟨_,_,m,.inr ⟨rfl,rfl⟩⟩
noncomputable def seed (h:F.Division C A B) (U:Reg n):=
  fun i=>h.arena.base i∧F.Reaches C U i
lemma seed_cyc:∀i, h.seed A i → C.v i:=by
  rintro i ⟨v,a,m,j⟩
  obtain ⟨z,t⟩:=h.base.mp v
  exact z.resolve_right (fun u=>t (h.quiet _ _ m u (Net.sym j)))
lemma initial:h.arena.sep (h.seed A) (h.seed B):=by
  rintro i j l r (s|p)
  · exact h.start _ _ l.2 r.2 s
  exact (h.arena.off _ (h.seed_cyc i l) (Arena.pair_ban p)).elim
lemma clean (m:h.arena.base i∨h.arena.Out i):
    ¬(F.net C).whole (union A B) i:=by
  rcases m with k|k
  · obtain ⟨v,o⟩:=h.base.mp k
    rintro (z|⟨_,_,t⟩)
    · exact o z
    exact v.elim t.1.1 t.1.2
  rintro (z|z)
  · exact k.2 (.inl (h.zone z))
  exact k.2 (.inr z)
lemma full (g:Good h.extra P) (safe:∀i, P.v i → h.arena.base i∨h.arena.Out i):
    Good F.N P:=by
  intro f m
  by_cases z:union A B f.1
  · have w:=h.paired _ _ z ⟨_,m,.inl ⟨rfl,rfl⟩⟩
    exact .inr ⟨fun v=>h.clean (safe _ v) (.inl z),fun v=>h.clean (safe _ v) (.inl w)⟩
  exact g _ (h.extra_mem.mpr ⟨m,z⟩)
lemma no_found:¬h.arena.Found (h.seed A) (h.seed B):=by
  rintro ⟨x,y,P,⟨cx,a,l,j⟩,⟨cy,b,r,k⟩,no,p,g,safe,keep⟩
  obtain ⟨R,t,sub⟩:=h.conn _ _ l r
  have d:Apart (fun i=>(F.net C).Touch i x∧(F.net C).Touch i a)
      (fun i=>(F.net C).Touch i y∧(F.net C).Touch i b):=by
    intro i m n
    exact no.elim (fun u=>u ⟨cx,b,r,.inr ⟨_,m.1,n.2⟩⟩)
      (fun u=>u ⟨cy,a,l,.inr ⟨_,n.1,m.2⟩⟩)
  obtain ⟨_,_,_,q,xa,by',good,inc,_,m,e⟩:=
    Net.lift_channels t (Net.channel j) (Net.channel k) d
  apply h.top.no_join p q _ (h.full g safe) good keep xa by' m e
  intro i v w
  apply h.clean (safe _ v)
  rcases inc _ w with z|⟨_,z,u⟩
  · exact .inl (sub _ z)
  exact .inr ⟨_,sub _ z,u⟩
noncomputable def marks (h:F.Division C A B) (U:Reg n):=h.arena.finalSet (h.seed U)
lemma separation:h.arena.sep (h.marks A) (h.marks B):=
  Arena.separation h.no_found h.seed_cyc h.initial
end Division
end LW.Multi.Context
namespace LW.HopOne.Arena
variable {n:Nat} {H:Arena n} {a b:V n} {A:Reg n}
lemma closed (ca:H.base a) (j:H.Jump a b) (m:H.active (H.finalSet A) b):
    H.finalSet A a:=by
  rcases m with m|⟨⟨k,l⟩,y,p,⟨w,r⟩⟩
  · have band:∀e, Band H.G H.M H.C (H.finalSet A) e → ∃k, Band H.G H.M H.C (H.atLevel A k) e:=by
      rintro e ⟨i,t,P,⟨k,l⟩,⟨w,r⟩,p,s,h⟩
      exact ⟨k+w,_,_,_,atLevel_mono (Nat.le_add_right k w) l,atLevel_mono (Nat.le_add_left w k) r,p,s,h⟩
    obtain ⟨i,t,ne,l,r⟩:=m
    obtain ⟨u,x⟩:=band _ l
    obtain ⟨w,y⟩:=band _ r
    have z:H.mid (H.atLevel A (u+w)) b:=
      ⟨_,_,ne,x.mono (fun _=>atLevel_mono (Nat.le_add_right u w)),
        y.mono (fun _=>atLevel_mono (Nat.le_add_left w u))⟩
    exact ⟨u+w+1,.inr ⟨ca,b,.inl z,j⟩⟩
  exact ⟨k+w+1,.inr ⟨ca,b,.inr ⟨atLevel_mono (Nat.le_add_right k w) l,y,p,
    atLevel_mono (Nat.le_add_left w k) r⟩,j⟩⟩
end LW.HopOne.Arena
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
namespace Division
variable (h:F.Division C A B)
include h
noncomputable def middle (h:F.Division C A B) (U:Reg n):=h.arena.active (h.marks U)
noncomputable def rim (h:F.Division C A B) (U:Reg n):=fun i=>h.marks U i∧¬h.middle U i
lemma mark_base (m:h.marks U x):h.arena.base x:=by
  obtain ⟨k,m⟩:=m
  induction k with
  | zero=>exact m.1
  | succ k ih=>exact m.elim ih And.left
lemma lift_touch (t:(F.net C).Touch z a) (o:¬(F.net C).fringe (union A B) z):
    h.arena.Touch z a:=by
  obtain ⟨m,i,Q,p,e⟩:=t
  have lift:∀{u v R}, Path (F.net C).dead.adj u v R → h.arena.Out u → 
      Path h.arena.dead.adj u v R∧h.arena.Out v:=by
    intro u v R q
    induction q with
    | one=>exact fun k=>⟨.one _,k⟩
    | @join _ b c _ _ _ l r edge dis ih jh=>
      intro k
      obtain ⟨l',mb⟩:=ih k
      have mc:h.arena.Out c:=by
        refine ⟨edge.2.2.1,?_⟩
        rintro (z'|⟨w,t',u⟩)
        · exact edge.2.2.2 z'
        exact mb.2 (.inr ⟨_,t',Net.touch_extend u edge.2.1 edge.1⟩)
      obtain ⟨r',md⟩:=jh mc
      exact ⟨l'.join r' ⟨edge.1,mb,mc⟩ dis,md⟩
  have oz:h.arena.Out z:=⟨m.1,fun k=>k.elim m.2 o⟩
  exact ⟨oz,i,Q,(lift p oz).1,e⟩
lemma close_jump (cover:∀a, union A B a → U a∨W a)
    (s:h.arena.sep (h.marks U) (h.marks W)) (m:h.middle U x)
    (v:h.arena.base y) (j:(F.net C).Jump y x):h.marks U y:=by
  rcases j with e|⟨z,t,u⟩
  · exact Arena.closed v (.inl e) m
  by_cases l:(F.net C).fringe (union A B) z
  · obtain ⟨a,k,w⟩:=l
    rcases cover a k with b|b
    · exact ⟨0,v,a,b,.inr ⟨_,t,w⟩⟩
    exact ((Arena.clear s m).1 ⟨0,Arena.active_base m,a,b,.inr ⟨_,u,w⟩⟩).elim
  exact Arena.closed v (.inr ⟨_,h.lift_touch t l,h.lift_touch u l⟩) m
lemma inside_iff:F.inside C i↔¬(F.net C).Out i:=by
  change C.v i∨F.Z i↔¬(¬C.v i∧¬F.Z i)
  exact ⟨fun k u=>k.elim u.1 u.2,fun k=>by by_cases c:C.v i;exact .inl c;exact .inr (byContradiction (fun z=>k ⟨c,z⟩))⟩
end Division
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
namespace Division
variable (h:F.Division C A B)
include h
omit h in
lemma row_ne (L:List (Row F.G F.M C)) (nd:(ends L).Nodup)
    (r:Row F.G F.M C) (m:r∈L):r.a≠r.b:=by
  induction L with
  | nil=>simp at m
  | cons t L ih=>
    change (t.a::t.b::ends L).Nodup at nd
    obtain ⟨n,k⟩:=List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|z
    · exact fun e=>n (List.mem_cons.mpr (.inl e))
    exact ih (List.nodup_cons.mp k).2 z
lemma other (m:h.arena.base x):∃y, h.arena.base y∧h.arena.unit x y∧x≠y:=by
  rcases m with c|⟨y,p⟩
  · obtain ⟨L,_,s,t⟩:=h.top.rows
    obtain ⟨r,m,v⟩:=s _ c
    have ne:=row_ne (F:=F) L (t.nodup_iff.mp (pairs_nd (filter_mat F.h.mat _))) r m
    by_cases e:x=r.a
    · exact ⟨_,.inl (r.inside _ r.p.ends.2),.inl (r.seg h.top.cy v r.p.ends.2),e.symm ▸ ne⟩
    exact ⟨_,.inl (r.inside _ r.p.ends.1),.inl (r.seg h.top.cy v r.p.ends.1),e⟩
  exact ⟨_,.inr ⟨_,Arena.pair_sym p⟩,.inr p,fun e=>F.G.ir _ (e ▸ Arena.pair_adj p)⟩
lemma gap (s:h.arena.sep (h.marks U) (h.marks W)) (m:h.marks W x):
    ∃y, h.arena.base y∧¬h.marks U y∧¬h.middle U y:=by
  obtain ⟨y,v,u,ne⟩:=h.other (h.mark_base m)
  exact ⟨_,v,fun k=>ne (s _ _ k m (Arena.unit_sym u)).symm,
    fun k=>(Arena.clear s k).2 _ (Arena.unit_sym u) m⟩
def Live (h:F.Division C A B) (U:Reg n):=∃x, h.seed U x
lemma lower (eq:∀i, union A B i↔U i∨W i)
    (ap:Apart U W) (u:∃a, U a) (live:h.Live W)
    (s:h.arena.sep (h.marks U) (h.marks W)):
    F.M.length ≤ card W + card (h.rim U):=by
  obtain ⟨a,ua⟩:=u
  obtain ⟨x,m⟩:=live
  obtain ⟨b,v,l,r⟩:=h.gap s (x:=x) ⟨0,m⟩
  have az:∀i, U i → union A B i:=fun i t=>(eq i).mpr (.inl t)
  have sub:∀i, union U (h.middle U) i → ¬(F.net C).Out i:=
    fun i t=>h.inside_iff.mp (t.elim (fun k=>.inr (h.zone (az _ k)))
      (fun k=>(h.base.mp (Arena.active_base k)).1))
  let L:=enum W ++ enum (h.rim U)
  have avoid:∀i, i∉L↔¬W i∧¬h.rim U i:=by
    intro i;simp [L,mem]
  have st:a∉L:=(avoid a).mpr ⟨ap _ ua,fun k=>(h.base.mp (h.mark_base k.1)).2 (az _ ua)⟩
  have en:b∉L:=(avoid b).mpr ⟨fun k=>(h.base.mp v).2 ((eq b).mpr (.inr k)),fun k=>l k.1⟩
  have no:¬union U (h.middle U) b:=fun t=>t.elim (fun k=>(h.base.mp v).2 (az _ k)) r
  suffices F.M.length ≤ L.length by simpa [L,card] using this
  apply Net.cut (H:=F.net C) F.h.conn L (.inl ua) st en no sub (h.inside_iff.mp (h.base.mp v).1)
  intro i j t w k off
  obtain ⟨nw,nr⟩:=(avoid j).mp off
  by_cases z:union A B j
  · exact .inl (((eq _).mp z).resolve_right nw)
  have base:=h.base.mpr ⟨h.inside_iff.mpr w,z⟩
  have mj:h.marks U j:=t.elim (fun e=>⟨0,base,_,e,Net.sym k⟩)
    (fun e=>h.close_jump (fun i=>(eq i).mp) s e base (Net.sym k))
  exact .inr (byContradiction (fun e=>nr ⟨mj,e⟩))
lemma dormant (eq:∀i, union A B i↔U i∨W i)
    (ap:Apart U W) (u:∃a, U a) (no:¬h.Live U):F.M.length ≤ card W:=by
  obtain ⟨a,m⟩:=u
  obtain ⟨f,_,e⟩:=h.top.used
  obtain ⟨P,p,t⟩:=openEdge h.top.cy e
  have c:C.v f.1:=by rw [t];exact p.ends.1
  have n:=h.outside c
  apply Net.cut (H:=F.net C) F.h.conn (enum W) m (fun k=>ap _ m (mem.mp k))
    (fun k=>n ((eq _).mpr (.inr (mem.mp k)))) (fun k=>n ((eq _).mpr (.inl k)))
    (fun i k=>h.inside_iff.mp (.inr (h.zone ((eq _).mpr (.inl k))))) (h.inside_iff.mp (.inl c))
  intro i j l r k off
  by_cases z:union A B j
  · exact ((eq _).mp z).resolve_right (fun w=>off (mem.mpr w))
  exact (no ⟨_,h.base.mpr ⟨h.inside_iff.mpr r,z⟩,_,l,Net.sym k⟩).elim
end Division
end LW.Multi.Context
namespace LW.Multi
open Block Classical
variable {n:Nat} {A B U W:Reg n} {x y:V n}
def both (A B:Reg n):=fun i=>A i∧B i
noncomputable def cost (A U:Reg n):=card (both A U)
noncomputable def tally (A:Reg n) (L:List (Reg n)):=(L.map (cost A)).sum
lemma small (h:∀i, A i → i=x∨i=y):card A ≤ 2:=
  length_le (R:=[x,y]) (nd _) (fun i m=>by simpa using h i (mem.mp m))
lemma tiny (h:∀i, A i → i=x):card A ≤ 1:=
  length_le (R:=[x]) (nd _) (fun i m=>by simpa using h i (mem.mp m))
lemma empty (h:∀i, ¬A i):card A=0:=
  card_perm (L:=[]) (by simp) (fun i=>by simp [h i])
lemma at_least (m:A x):1 ≤ card A:=
  length_le (L:=[x]) (R:=enum A) (by simp) (by simpa using mem.mpr m)
lemma positive (m:1 ≤ card A):∃x, A x:=by
  apply byContradiction
  intro no
  have:=empty (A:=A) (fun i k=>no ⟨_,k⟩)
  omega
lemma two (m:2 ≤ card A):∃x y, x≠y∧A x∧A y:=by
  obtain ⟨x,l⟩:=positive (A:=A) (by omega)
  apply byContradiction
  intro no
  have:=tiny (A:=A) (x:=x) (fun i k=>byContradiction (fun e=>no ⟨_,_,e,k,l⟩))
  omega
lemma tally_le (L:List (Reg n)) (sub:∀i, A i → ∃U∈L, U i):card A ≤ tally A L:=by
  let K:=L.flatMap (fun U=>enum (both A U))
  have c:card A ≤ K.length:=by
    apply length_le (nd _)
    intro i m
    obtain ⟨U,h,v⟩:=sub i (mem.mp m)
    exact List.mem_flatMap.mpr ⟨U,h,mem.mpr ⟨mem.mp m,v⟩⟩
  dsimp only [K] at c
  rw [List.length_flatMap] at c
  exact c
lemma cap (L:List (Reg n)) (b:Nat) (h:∀U∈L, cost A U + cost B U ≤ b):
    tally A L + tally B L ≤ b*L.length∧(b*L.length ≤ tally A L + tally B L → 
      ∀U∈L, cost A U + cost B U=b):=by
  induction L with
  | nil=>simp [tally]
  | cons t L ih=>
    have p:=h t (by simp)
    obtain ⟨k,e⟩:=ih (fun U m=>h U (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,Nat.mul_succ,tally,List.map_cons,List.sum_cons] at *
    refine ⟨by omega,?_⟩
    intro l U m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact e (by omega) U m
lemma single_cap (L:List (Reg n)) (h:∀U∈L, cost A U ≤ 1):tally A L ≤ L.length:=by
  induction L with
  | nil=>simp [tally]
  | cons t L ih=>
    have p:=h t (by simp)
    have k:=ih (fun U m=>h U (List.mem_cons_of_mem _ m))
    simp only [List.length_cons,tally,List.map_cons,List.sum_cons] at *
    omega
end LW.Multi
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
namespace Division
variable (h:F.Division C A B)
include h
noncomputable def pieces (h:F.Division C A B) (L:List (Row F.G F.M C)):=
  L.map (fun r=>r.P.v) ++ h.extra.map EndOf
lemma cover (L:List (Row F.G F.M C)) (s:∀i, C.v i → ∃r∈L, r.P.v i)
    (m:h.arena.base x):∃U∈h.pieces L, U x:=by
  obtain ⟨v,k⟩:=h.base.mp m
  rcases v with c|z
  · obtain ⟨r,l,p⟩:=s _ c
    exact ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨r,l,rfl⟩),p⟩
  obtain ⟨f,l,o⟩:=h.extra_vertex.mpr ⟨z,k⟩
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨f,l,rfl⟩),o⟩
lemma row_cap (r:Row F.G F.M C):cost (h.rim U) r.P.v ≤ 2:=by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨x,dx,m⟩:=positive (A:=both (h.rim U) r.P.v) (by unfold cost at lt;omega)
  obtain ⟨i,T,t,hi,vi,e,u,s⟩:=clip r.p m dx
  obtain ⟨j,Q,q,hj,vj,l,w,d⟩:=clip (revP t) vi hi
  apply Nat.not_le_of_gt lt
  apply small (x:=i) (y:=j)
  rintro z ⟨hz,vz⟩
  by_cases zi:z=i
  · exact .inl zi
  right
  apply byContradiction
  intro zj
  obtain ⟨b,c,ne,h',k⟩:=internal q (d _ (s _ vz hz) hz) zj zi
  have st:∀f, Q.e f → Street F.M C f:=fun f g=>r.street _ (e _ (l _ g))
  exact hz.2 (.inl ⟨b,c,ne,⟨_,_,_,hj.1,hi.1,q,st,h'⟩,⟨_,_,_,hj.1,hi.1,q,st,k⟩⟩)
lemma pair_cap (m:f∈h.extra):cost (h.rim U) (EndOf f) ≤ 1:=by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨x,y,ne,⟨l,u⟩,r,v⟩:=Multi.two (A:=both (h.rim U) (EndOf f)) lt
  apply l.2
  right
  refine ⟨l.1,y,⟨_,m,?_⟩,r.1⟩
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | contradiction | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
lemma joint (r:Row F.G F.M C):cost (h.rim A) r.P.v + cost (h.rim B) r.P.v ≤ 2:=by
  have la:=h.row_cap (U:=A) r
  have lb:=h.row_cap (U:=B) r
  by_cases a:cost (h.rim A) r.P.v=0
  · omega
  by_cases b:cost (h.rim B) r.P.v=0
  · omega
  unfold cost at *
  obtain ⟨x,l,u⟩:=positive (A:=both (h.rim A) r.P.v) (by omega)
  obtain ⟨y,k,v⟩:=positive (A:=both (h.rim B) r.P.v) (by omega)
  have a':=tiny (A:=both (h.rim A) r.P.v) (x:=y)
    (fun _ t=>h.separation _ _ t.1.1 k.1 (.inl (r.seg h.top.cy t.2 v)))
  have b':=tiny (A:=both (h.rim B) r.P.v) (x:=x)
    (fun _ t=>(h.separation _ _ l.1 t.1.1 (.inl (r.seg h.top.cy u t.2))).symm)
  omega
structure Tight (h:F.Division C A B) (L:List (Row F.G F.M C)):Prop where
  left:card B + card (h.rim A)=F.M.length
  right:card A + card (h.rim B)=F.M.length
  sumA:card (h.rim A)=tally (h.rim A) (h.pieces L)
  sumB:card (h.rim B)=tally (h.rim B) (h.pieces L)
  each:∀U∈h.pieces L, cost (h.rim A) U + cost (h.rim B) U=2
lemma tight (a:h.Live A) (b:h.Live B)
    (L:List (Row F.G F.M C)) (len:L.length=score C F.M)
    (s:∀i, C.v i → ∃r∈L, r.P.v i):h.Tight L:=by
  have l:=h.lower (fun _=>Iff.rfl) h.apart h.one b h.separation
  have r:=h.lower (U:=B) (W:=A) (fun _=>or_comm) (fun i m k=>h.apart i k m)
    h.two a (Arena.sep_sym h.separation)
  have ta:=tally_le (A:=h.rim A) (h.pieces L) (fun _ m=>h.cover L s (h.mark_base m.1))
  have tb:=tally_le (A:=h.rim B) (h.pieces L) (fun _ m=>h.cover L s (h.mark_base m.1))
  have e:(h.pieces L).length=F.q+h.extra.length:=by simp [pieces,len,h.top.score_eq]
  obtain ⟨le,eq⟩:=cap (A:=h.rim A) (B:=h.rim B) (h.pieces L) 2 (by
    intro U m
    rcases List.mem_append.mp m with k|k <;> obtain ⟨t,v,rfl⟩:=List.mem_map.mp k
    · exact h.joint t
    have:=h.pair_cap (U:=A) v
    have:=h.pair_cap (U:=B) v
    omega)
  have:=h.budget
  exact ⟨by omega,by omega,by omega,by omega,eq (by omega)⟩
end Division
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
namespace Division
variable (h:F.Division C A B)
include h
variable {L:List (Row F.G F.M C)}
lemma piece_unit (m:U∈h.pieces L) (u:U x) (v:U y) (ne:x≠y):
    h.arena.unit x y:=by
  rcases List.mem_append.mp m with k|k <;> obtain ⟨t,w,rfl⟩:=List.mem_map.mp k
  · exact .inl (t.seg h.top.cy u v)
  refine .inr ⟨_,w,?_⟩
  rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | contradiction | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
lemma twin_pair (t:h.Tight L) (m:f∈h.extra):
    ∃x z, h.arena.pair x z∧h.marks A x∧h.marks B x∧¬h.marks A z∧¬h.marks B z:=by
  have e:=t.each (EndOf f) (List.mem_append_right _ (List.mem_map.mpr ⟨f,m,rfl⟩))
  have a:=h.pair_cap (U:=A) m
  have b:=h.pair_cap (U:=B) m
  unfold cost at *
  obtain ⟨x,l,u⟩:=positive (A:=both (h.rim A) (EndOf f)) (by omega)
  obtain ⟨y,r,v⟩:=positive (A:=both (h.rim B) (EndOf f)) (by omega)
  have eq:x=y:=by
    apply byContradiction
    intro ne
    exact ne (h.separation _ _ l.1 r.1 (h.piece_unit (L:=L) (U:=EndOf f)
      (List.mem_append_right _ (List.mem_map.mpr ⟨f,m,rfl⟩)) u v ne))
  subst y
  have ex:∃z, h.arena.pair x z:=by
    rcases u with rfl|rfl
    · exact ⟨_,_,m,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,m,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨z,p⟩:=ex
  exact ⟨_,_,p,l.1,r.1,fun k=>l.2 (.inr ⟨l.1,_,p,k⟩),fun k=>r.2 (.inr ⟨r.1,_,p,k⟩)⟩
lemma no_extra (a:h.Live A) (b:h.Live B) (m:f∈h.extra):False:=by
  obtain ⟨L,len,s,_⟩:=h.top.rows
  have t:=h.tight a b L len s
  obtain ⟨x,z,p,l,r,na,nb⟩:=h.twin_pair t m
  have v:h.arena.base z:=.inr ⟨_,Arena.pair_sym p⟩
  have ban:∀i, union A B i → ¬(F.net C).Jump z i:=by
    rintro i (u|u) j
    · exact na ⟨0,v,_,u,j⟩
    exact nb ⟨0,v,_,u,j⟩
  let D:=fun i=>F.inside C i∧(F.net C).Jump z i∧i≠z
  have sub:∀i, D i → h.arena.base i:=
    fun _ d=>h.base.mpr ⟨d.1,fun k=>ban _ k d.2.1⟩
  have jump:∀i, D i → h.arena.Jump z i:=by
    rintro i ⟨_,e|⟨w,u,k⟩,_⟩
    · exact .inl e
    have o:¬(F.net C).fringe (union A B) w:=by
      rintro ⟨_,g,d⟩
      exact ban _ g (.inr ⟨_,u,d⟩)
    exact .inr ⟨_,h.lift_touch u o,h.lift_touch k o⟩
  have unique:∀i, D i → ∀j, h.arena.unit i j → h.marks A j∨h.marks B j → i=j:=by
    intro i d j u w
    by_cases e:i=x
    · subst i
      exact w.elim (fun k=>(h.separation _ _ k r (Arena.unit_sym u)).symm)
        (fun k=>h.separation _ _ l k u)
    apply byContradiction
    intro ne
    exact Arena.second h.no_found h.seed_cyc h.initial p na nb _ e d.2.2 (jump _ d) u (Ne.symm ne)
      (w.elim (fun k=>.inr ⟨r,k⟩) (fun k=>.inl ⟨l,k⟩))
  have le:=single_cap (A:=D) (h.pieces L) (by
    intro U mu
    have e:=t.each _ mu
    unfold cost at e
    have ex:∃j, U j∧(h.marks A j∨h.marks B j):=by
      by_cases k:1 ≤ card (both (h.rim A) U)
      · obtain ⟨_,w,o⟩:=positive k
        exact ⟨_,o,.inl w.1⟩
      obtain ⟨_,w,o⟩:=positive (A:=both (h.rim B) U) (by omega)
      exact ⟨_,o,.inr w.1⟩
    obtain ⟨j,u,w⟩:=ex
    apply tiny (x:=j)
    rintro i ⟨d,o⟩
    exact byContradiction (fun ne=>ne (unique i d j (h.piece_unit mu o u ne) w)))
  have lo:=tally_le (A:=D) (h.pieces L) (fun _ d=>h.cover L s (sub _ d))
  obtain ⟨i,ai⟩:=h.one
  have zi:z≠i:=fun e=>(h.base.mp v).2 (.inl (e.symm ▸ ai))
  have deg:F.M.length ≤ card D:=by
    apply Net.cut (H:=F.net C) (A:=fun j=>j=z) F.h.conn (enum D) (a:=z) (b:=i) rfl
      (fun k=>(mem.mp k).2.2 rfl) (fun k=>ban i (.inl ai) (mem.mp k).2.1) (Ne.symm zi)
      (by rintro _ rfl;exact h.inside_iff.mp (h.base.mp v).1) (h.inside_iff.mp (.inr (h.left i ai)))
    rintro _ j rfl w k o
    exact byContradiction (fun ne=>o (mem.mpr ⟨h.inside_iff.mpr w,k,ne⟩))
  have e:(h.pieces L).length=F.q+h.extra.length:=by simp [pieces,len,h.top.score_eq]
  have:=h.budget
  have:=at_least ai
  omega
end Division
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
abbrev pool (F:Context n) (C:Trc n):=(F.net C).pool
lemma bad_split (t:F.Top C) (l:(F.pool C).Least a):
    F.Linked C ((F.pool C).adj a) ((F.pool C).twins a):=by
  refine ⟨t,fun _ m=>Net.node.mp (adj_node m),fun _ m=>Net.node.mp m.1,
    fun _ m k=>exclusive k m,?_⟩
  intro i j u v
  obtain ⟨R,p⟩:=(v.2 i).mpr u
  exact ⟨_,p.rev,l.internal v p⟩
lemma still_bad {H:Pool n} (m:H.node a) (e:H.D i j)
    (l:¬H.adj a i) (r:¬H.adj a j):H.bad a:=by
  exact ⟨m,i,⟨_,e⟩,fun k=>r (((k.resolve_left l).2 j).mp (edge e))⟩
lemma no_bad_split (l:(F.pool C).Least a)
    (h:F.Division C ((F.pool C).adj a) ((F.pool C).twins a)):False:=by
  let H:=F.pool C
  obtain ⟨i,j,d,u,v⟩:=l.outside
  have lt:F.N.length < F.M.length:=by have:=h.top.count;have:=h.top.pos;omega
  have la:h.Live (H.adj a):=by
    apply byContradiction
    intro no
    exact Nat.not_le_of_gt lt (Nat.le_trans (h.dormant (fun _=>Iff.rfl) h.apart h.one no)
      ((F.net C).twin_size a).1)
  have lb:h.Live (H.twins a):=by
    apply byContradiction
    intro no
    have big:F.M.length ≤ card (H.adj a):=
      h.dormant (U:=H.twins a) (W:=H.adj a) (fun _=>or_comm) h.apart.symm h.two no
    have closed:∀x y, H.zone a x → H.node y → H.J x y → H.zone a y:=by
      rintro x y (m|m) k e
      · exact l.closed m k e
      exact byContradiction (fun o=>no ⟨_,h.base.mpr ⟨.inr (Net.node.mp k),o⟩,_,m,H.flip e⟩)
    have prop:∀{x y R}, H.Alt x y R → H.zone a x → H.zone a y:=by
      intro x y R p
      induction p with
      | one e=>exact fun m=>l.paired m e
      | join _ q e _ ih jh=>exact fun m=>jh (closed _ _ (ih m) (adj_node (adj_sym ⟨_,q⟩)) e)
    have off:∀y, H.adj i y → ¬H.zone a y:=fun _ ⟨_,p⟩ k=>u (prop p.rev k)
    obtain ⟨b,g⟩:=l.fail.1
    have bi:=still_bad (H:=H) (a:=i) ⟨_,d⟩ g
      (fun e=>off _ e (.inr (self l.fail.1))) (fun e=>off _ e (.inl (edge g)))
    have le:card (H.adj a) ≤ card (H.adj i):=l.low _ bi
    have dis:Apart (H.adj a) (H.adj i):=fun _ m k=>off _ k (.inl m)
    have t:=card_mono (A:=union (H.adj a) (H.adj i)) (B:=(F.net C).Z)
      (fun _ y=>y.elim (fun k=>Net.node.mp (adj_node k)) (fun k=>Net.node.mp (adj_node k)))
    have e:card (union (H.adj a) (H.adj i))=_:=card_union dis
    rw [e,Net.zcard] at t
    change _ ≤ 2*F.N.length at t
    omega
  have z:=(h.extra_vertex (x:=i)).mpr ⟨Net.dz (H:=F.net C) d,u⟩
  obtain ⟨_,m,_⟩:=z
  exact h.no_extra la lb m
lemma least_stable (t:F.Top C) (l:(F.pool C).Least a)
    (low:∀P, F.Top P → (F.pool P).bad a → (F.pool C).size a ≤ (F.pool P).size a)
    (least:∀P, F.Top P → (F.pool P).bad a → (F.pool P).size a=(F.pool C).size a → 
      card ((F.net C).fringe ((F.pool C).adj a)) ≤ card ((F.net P).fringe ((F.pool P).adj a))):
    F.stable C ((F.pool C).adj a) ((F.pool C).twins a):=by
  intro x y u v s
  apply byContradiction
  intro ne
  obtain ⟨P,g⟩:=(bad_split t l).change s ne u v
  have sub:∀i, (F.pool P).adj a i → (F.pool C).adj a i:=by
    rintro i ⟨_,p⟩
    exact ⟨_,Pool.transfer (K:=F.pool P) (self l.fail.1) (fun _ _ m=>m) (fun _ _ k=>g.jump (.inl k)) p⟩
  obtain ⟨i,j,d,r,w⟩:=l.outside
  have b:=still_bad (H:=F.pool P) (a:=a) l.fail.1 d
    (fun e=>r (.inl (sub _ e))) (fun e=>w (.inl (sub _ e)))
  have k:=low _ g.top b
  have eq:(F.pool P).adj a=(F.pool C).adj a:=by
    funext z
    apply propext
    have e:=perm_of_inclusion (nd ((F.pool P).adj a)) (R:=enum ((F.pool C).adj a))
      (fun _ m=>mem.mpr (sub _ (mem.mp m))) k
    simpa using (e.mem_iff (a:=z))
  have le:=least _ g.top b (by unfold size;rw [eq])
  rw [eq] at le
  exact Nat.not_le_of_gt (g.smaller (U:=(F.pool C).adj a) (fun _ m=>m) (fun _ m=>.inl m)) le
lemma multipartite (t:F.Top C) (m:(F.pool C).node a) (k:(F.pool C).node i):
    (F.pool C).zone a i:=by
  apply byContradiction
  intro no
  let D:=fun x:Trc n × V n=>F.Top x.1∧(F.pool x.1).bad x.2
  let w:=fun x:Trc n × V n=>(F.pool x.1).size x.2
  let f:=fun x:Trc n × V n=>card ((F.net x.1).fringe ((F.pool x.1).adj x.2))
  obtain ⟨x,g,lo⟩:=min_nat D w ⟨(C,a),t,m,i,k,no⟩
  obtain ⟨⟨P,b⟩,⟨⟨p,h⟩,e⟩,low⟩:=min_nat (fun y=>D y∧w y=w x) f ⟨x,g,rfl⟩
  have small:∀Q j, F.Top Q → (F.pool Q).bad j → (F.pool P).size b ≤ (F.pool Q).size j:=
    fun Q j u v=>Nat.le_trans (Nat.le_of_eq e) (lo (Q,j) ⟨u,v⟩)
  have l:(F.pool P).Least b:=⟨h,fun j=>small _ j p⟩
  have s:=least_stable p l (fun Q=>small Q b)
    (fun Q u v eq=>low (Q,b) ⟨⟨u,v⟩,eq.trans e⟩)
  obtain ⟨j,d⟩:=l.fail.1
  exact no_bad_split l ⟨bad_split p l,⟨_,edge d⟩,⟨_,self l.fail.1⟩,
    fun _ _ u v=>l.paired u v,fun _ _ u v=>l.closed u (Net.node.mpr v),s⟩
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
structure Fixed (F:Context n) (C:Trc n):Prop extends F.Top C where
  low:∀P, F.Top P → card ((F.net C).fringe F.Z) ≤ card ((F.net P).fringe F.Z)
def part (F:Context n) (C:Trc n) (a:V n):=(F.pool C).twins a
def rest (F:Context n) (A:Reg n):=fun i=>F.Z i∧¬A i
def ports (F:Context n) (C:Trc n) (A:Reg n):=fun i=>C.v i∧F.Reaches C A i
namespace Fixed
variable (t:F.Fixed C)
include t
lemma cross (u:F.Z a) (v:F.Z b) (o:¬F.part C a b):(F.pool C).adj a b:=
  (multipartite t.toTop (Net.node.mpr u) (Net.node.mpr v)).resolve_right o
lemma divide (left:∀i, A i → F.Z i)
    (one:∃i, A i) (two:∃i, F.rest A i)
    (full:∀i j, A i → F.part C i j → A j):F.Division C A (F.rest A):=by
  have z:∀i, F.Z i → union A (F.rest A) i:=fun i m=>or_iff_not_imp_left.mpr (fun k=>⟨m,k⟩)
  have h:F.Linked C A (F.rest A):=by
    refine ⟨t.toTop,left,fun _ m=>m.1,fun _ m k=>k.2 m,?_⟩
    intro i j u v
    obtain ⟨R,p⟩:=t.cross (left i u) v.1 (fun k=>v.2 (full _ _ u k))
    refine ⟨_,p,?_⟩
    intro x m
    obtain ⟨_,d,_⟩:=p.mate m
    exact z _ (Net.dz (H:=F.net C) d)
  refine ⟨h,one,two,fun _ _ _ e=>z _ (Net.dz (Net.dsym e)),fun _ _ _ k _=>z _ k,?_⟩
  intro i j u v s
  apply byContradiction
  intro ne
  obtain ⟨P,g⟩:=h.change s ne u v
  exact Nat.not_le_of_gt (g.smaller left z) (t.low _ g.top)
omit t in
lemma part_sub (m:F.part C a i):F.Z i:=Net.node.mp m.1
omit t in
lemma refl (m:F.Z a):F.part C a a:=self (Net.node.mpr m)
omit t in
lemma trans (m:F.part C a i) (l:F.part C i j):F.part C a j:=
  ⟨l.1,fun z=>(l.2 z).trans (m.2 z)⟩
omit t in
lemma inverse (z:F.Z a) (m:F.part C a i):F.part C i a:=
  ⟨Net.node.mpr z,fun j=>(m.2 j).symm⟩
lemma split (m:F.Z a):F.Division C (F.part C a) (F.rest (F.part C a)):=by
  obtain ⟨b,e⟩:=(Net.node (H:=F.net C)).mpr m
  exact t.divide (fun _=>part_sub) ⟨_,refl m⟩
    ⟨_,Net.dz (Net.dsym (H:=F.net C) e),fun k=>exclusive k (edge e)⟩ (fun _ _=>trans)
end Fixed
namespace Division
variable (h:F.Division C A (F.rest A))
include h
lemma allZ (m:F.Z x):union A (F.rest A) x:=or_iff_not_imp_left.mpr (fun k=>⟨m,k⟩)
lemma none:h.extra=[]:=by
  cases e:h.extra with
  | nil=>rfl
  | cons f L=>
    have m:f∈h.extra:=by simp [e]
    exact ((h.extra_off m).1 (h.allZ ⟨_,(h.extra_mem.mp m).1,.inl rfl⟩)).elim
lemma cyclic (v:h.arena.base i):C.v i:=
  (h.base.mp v).1.resolve_right (fun k=>(h.base.mp v).2 (h.allZ k))
lemma seed_eq:h.seed U=F.ports C U:=by
  funext i;exact propext ⟨fun m=>⟨h.cyclic m.1,m.2⟩,fun m=>⟨.inl m.1,m.2⟩⟩
lemma split_count:card A + card (F.rest A)=2*F.N.length:=by
  have b:=h.budget;rw [h.none,List.length_nil] at b
  have:=h.top.count
  omega
lemma live_rest (le:card A ≤ F.N.length):h.Live (F.rest A):=by
  apply byContradiction
  intro no
  have:=h.dormant (U:=F.rest A) (W:=A) (fun _=>or_comm) h.apart.symm h.two no
  have:=h.top.pos;have:=h.top.count;omega
lemma rim_count (a:h.Live A) (le:card A ≤ F.N.length):
    card (h.rim A) + F.N.length=F.q + card A:=by
  obtain ⟨L,len,s,_⟩:=h.top.rows
  have:=(h.tight a (h.live_rest le) L len s).left
  have:=h.split_count
  have:=h.top.count;omega
lemma no_pair (m:h.arena.pair x y):False:=by
  obtain ⟨f,v,_⟩:=m
  change f∈h.extra at v;simp [h.none] at v
lemma no_mid (a:h.Live A) (lt:card A < F.N.length) (m:h.middle A x):False:=by
  obtain ⟨b,v⟩:=h.two
  have cyc:∀i, h.middle A i → C.v i:=fun _ k=>h.cyclic (Arena.active_base k)
  have deg:F.M.length ≤ (enum A ++ enum (h.rim A)).length:=by
    apply Net.cut (H:=F.net C) F.h.conn _ m _ _ (fun k=>h.top.off _ (cyc _ k) v.1)
      (fun i k=>h.inside_iff.mp (.inl (cyc i k))) (h.inside_iff.mp (.inr v.1))
    · intro i j u w e off
      simp only [List.mem_append,mem,not_or] at off
      rcases h.inside_iff.mpr w with c|z
      · have k:=h.close_jump (fun _ k=>k) h.separation u (.inl c) (Net.sym e)
        exact byContradiction (fun l=>off.2 ⟨k,l⟩)
      exact ((Arena.clear h.separation u).1 ⟨0,Arena.active_base u,j,⟨z,off.1⟩,e⟩).elim
    · simp only [List.mem_append,mem,not_or]
      exact ⟨fun k=>h.top.off _ (cyc _ m) (h.left _ k),fun k=>k.2 m⟩
    simp only [List.mem_append,mem,not_or]
    exact ⟨v.2,fun k=>h.top.off _ (h.cyclic (h.mark_base k.1)) v.1⟩
  rw [List.length_append] at deg
  change F.M.length ≤ card A + card (h.rim A) at deg
  have:=h.rim_count a (Nat.le_of_lt lt)
  have:=h.top.count;omega
end Division
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
namespace Division
variable (h:F.Division C A (F.rest A))
include h
lemma cold (lt:card A < F.N.length) (x:V n):¬h.middle A x:=by
  by_cases a:h.Live A
  · exact h.no_mid a lt
  have no:∀i, ¬h.marks A i:=by
    rintro i ⟨k,m⟩
    induction k generalizing i with
    | zero=>exact a ⟨_,m⟩
    | succ k ih=>
      rcases m with u|⟨_,j,u,_⟩
      · exact ih i u
      rcases u with ⟨_,_,_,⟨_,_,_,l,_⟩,_⟩|u
      · exact ih _ l
      exact ih _ u.1
  rintro (⟨_,_,_,⟨_,_,_,l,_⟩,_⟩|u)
  · exact no _ l
  exact no _ u.1
lemma marked (m:F.ports C U x):h.marks U x:=⟨0,.inl m.1,m.2⟩
lemma unheated (no:∀i, ¬h.middle U i):h.rim U=F.ports C U:=by
  funext x;apply propext
  refine ⟨?_,fun k=>⟨h.marked k,no _⟩⟩
  rintro ⟨⟨k,m⟩,_⟩
  induction k with
  | zero=>exact ⟨h.cyclic m.1,m.2⟩
  | succ k ih=>
    rcases m with u|⟨_,j,u,_⟩
    · exact ih u
    exact (no _ (Arena.active_mono u (fun _ l=>⟨_,l⟩))).elim
lemma contact_count (lt:card A < F.N.length) (a:∃x, F.ports C A x):
    card (F.ports C A) + F.N.length=F.q + card A:=by
  rw [← h.unheated (h.cold lt)]
  exact h.rim_count (by unfold Live;rw [h.seed_eq];exact a) (Nat.le_of_lt lt)
lemma ports_sep (l:F.ports C A x) (r:F.ports C (F.rest A) y)
    (s:OnSegment F.G F.M C x y):x=y:=
  h.separation _ _ (h.marked l) (h.marked r) (.inl s)
lemma no_inner (lt:card A < F.N.length) (i:V n):
    ¬Inner F.G F.M C (F.ports C A) i:=
  fun k=>h.cold lt _ (.inl (Board.mid_mono (H:=h.arena.toBoard) k (fun _=>h.marked)))
end Division
namespace Fixed
variable (t:F.Fixed C)
include t
lemma many_ports (a:F.Z x):
    ∃i j, i≠j∧F.ports C F.Z i∧F.ports C F.Z j∧OnSegment F.G F.M C i j:=by
  apply byContradiction
  intro no
  obtain ⟨L,len,s,p⟩:=t.rows
  have unique:∀r∈L, ∀i j, r.P.v i → r.P.v j → F.ports C F.Z i → F.ports C F.Z j → i=j:=
    fun r _ _ _ u v m k=>byContradiction (fun e=>no ⟨_,_,e,m,k,r.seg t.cy u v⟩)
  let K:=L.map (fun r=>r.P.v)
  have le:=single_cap (A:=F.ports C F.Z) K (by
    intro U m
    obtain ⟨r,k,rfl⟩:=List.mem_map.mp m
    apply Nat.le_of_not_gt
    intro lt
    obtain ⟨i,j,e,⟨l,u⟩,w,v⟩:=Multi.two (A:=both (F.ports C F.Z) r.P.v) lt
    exact e (unique _ k _ _ u v l w))
  have lo:=tally_le (A:=F.ports C F.Z) K (by
    intro i m
    obtain ⟨r,k,v⟩:=s _ m.1
    exact ⟨_,List.mem_map.mpr ⟨_,k,rfl⟩,v⟩)
  have e:K.length=F.q:=by simp [K,len,t.score_eq]
  have ex:∃y, C.v y∧¬F.ports C F.Z y:=by
    apply byContradiction
    intro n
    have pos:=t.pos
    obtain ⟨r,k⟩:=List.exists_mem_of_ne_nil (l:=L) (by intro h;rw [h,List.length_nil,t.score_eq] at len;omega)
    have all:∀i, r.P.v i → F.ports C F.Z i:=
      fun i m=>byContradiction (fun v=>n ⟨_,r.inside _ m,v⟩)
    exact Division.row_ne (F:=F) L (p.nodup_iff.mp (pairs_nd (filter_mat F.h.mat _))) _ k
      (unique _ k _ _ r.p.ends.1 r.p.ends.2 (all _ r.p.ends.1) (all _ r.p.ends.2))
  obtain ⟨y,c,o⟩:=ex
  have d:F.M.length ≤ card (F.ports C F.Z):=by
    apply Net.cut (H:=F.net C) F.h.conn (enum (F.ports C F.Z)) a
      (fun k=>t.off _ (mem.mp k).1 a) (fun k=>o (mem.mp k)) (t.off _ c)
      (fun _ k=>Net.edge_out (H:=F.net C) k) (fun u=>u.1 c)
    intro i j m w g off
    exact byContradiction (fun k=>off (mem.mpr ⟨byContradiction (fun r=>w ⟨r,k⟩),_,m,Net.sym g⟩))
  have:=t.count;have:=F.many;omega
lemma max_part (z:F.Z x):∃a, F.Z a∧∀b, F.Z b → card (F.part C b) ≤ card (F.part C a):=
  attain F.Z (fun i=>card (F.part C i)) n (fun _ _=>card_le _) ⟨_,z⟩
lemma heavy (z:F.Z a) (maxi:∀b, F.Z b → card (F.part C b) ≤ card (F.part C a)):
    F.N.length < F.q + card (F.part C a):=by
  obtain ⟨i,_,_,⟨m,b,k,j⟩,_⟩:=t.many_ports z
  by_cases l:card (F.part C b) < F.N.length
  · have:=(t.split k).contact_count l ⟨_,m,b,refl k,j⟩
    have:=at_least (A:=F.ports C (F.part C b)) (x:=i) ⟨m,b,refl k,j⟩
    have:=maxi _ k
    omega
  have:=maxi _ k;have:=t.pos;omega
end Fixed
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
lemma inner_union (t:F.Top C) (s:Separated F.G F.M C A B)
    (l:∀i, ¬Inner F.G F.M C A i) (r:∀i, ¬Inner F.G F.M C B i):
    ∀i, ¬Inner F.G F.M C (union A B) i:=by
  have split:∀x y, Band F.G F.M C (union A B) (x,y) → 
      Band F.G F.M C A (x,y)∨Band F.G F.M C B (x,y):=by
    rintro x y ⟨u,v,P,m,k,p,sub,e⟩
    have ne:u≠v:=by
      intro eq;subst v
      rcases peel p with ⟨_,rfl⟩|⟨_,_,w,_,o,_⟩
      · exact False.elim e
      exact o w.ends.2
    have cy:=(t.cy.inc (sub _ e).1).1
    have seg:OnSegment F.G F.M C u v:=by
      obtain ⟨z,Q,q,_,_,eq⟩:=(peel p).resolve_left (fun k=>ne k.1)
      have cu:C.v u:=(t.cy.inc (sub (u,z) (by rw [eq];exact .inr (.inr (.inl ⟨rfl,rfl⟩)))).1).1
      obtain ⟨w,R,d,_,_,eq'⟩:=(peel (revP p)).resolve_left (fun k=>ne k.1.symm)
      have cv:C.v v:=(t.cy.inc (sub (v,w) (by rw [eq'];exact .inr (.inr (.inl ⟨rfl,rfl⟩)))).1).1
      exact ⟨cu,cv,_,along p (fun _ h=>(sub _ h).1) (fun f g h=>(sub _ h).2 f g (.inl ⟨rfl,rfl⟩))⟩
    rcases m with m|m <;> rcases k with k|k
    · exact .inl ⟨_,_,_,m,k,p,sub,e⟩
    · exact (ne (s _ _ m k seg)).elim
    · exact (ne (s _ _ k m (seg_sym t.cy seg)).symm).elim
    exact .inr ⟨_,_,_,m,k,p,sub,e⟩
  have off:∀x y z, Band F.G F.M C A (x,y) → Band F.G F.M C B (x,z) → False:=by
    intro x y z m k
    obtain ⟨_,_,_,v,_,q,_⟩:=k.ends t.cy
    exact m.excludes t.cy s q v
  rintro i ⟨x,y,ne,h,k⟩
  rcases split _ _ h with u|u <;> rcases split _ _ k with v|v
  · exact l _ ⟨_,_,ne,u,v⟩
  · exact off _ _ _ u v
  · exact off _ _ _ v u
  exact r _ ⟨_,_,ne,u,v⟩
namespace Division
variable (h:F.Division C A (F.rest A))
include h
lemma flat (no:∀i, ¬Inner F.G F.M C (F.ports C A) i):
    h.rim A=F.ports C A:=by
  have sub:∀i, h.marks A i → F.ports C A i:=by
    rintro i ⟨k,m⟩
    induction k generalizing i with
    | zero=>exact ⟨h.cyclic m.1,m.2⟩
    | succ k ih=>
      rcases m with u|⟨_,j,u,_⟩
      · exact ih _ u
      rcases Arena.active_mono u ih with l|⟨_,_,p,_⟩
      · exact (no _ l).elim
      exact (h.no_pair p).elim
  apply h.unheated
  intro i m
  rcases Arena.active_mono m sub with l|⟨_,_,p,_⟩
  · exact no _ l
  exact h.no_pair p
end Division
namespace Fixed
variable (t:F.Fixed C)
include t
lemma live_big (z:F.Z a) (e:F.N.length < F.q + card (F.part C a)):
    ∃x, F.ports C (F.part C a) x:=by
  have h:=t.split z
  suffices h.Live (F.part C a) by unfold Division.Live at this;rw [h.seed_eq] at this;exact this
  apply byContradiction
  intro no
  have:=h.dormant (fun _=>Iff.rfl) h.apart h.one no
  have:=h.split_count;have:=t.count;omega
lemma large (z:F.Z a) (maxi:∀b, F.Z b → card (F.part C b) ≤ card (F.part C a)):
    2 ≤ card (F.part C a):=by
  apply Nat.le_of_not_gt
  intro lt
  have one:∀i, F.Z i → card (F.part C i)=1:=by
    intro i m
    have:=at_least (A:=F.part C i) (x:=i) (refl m)
    have:=maxi _ m;omega
  have p:=F.many
  obtain ⟨x,y,ne,⟨u,i,mi,g⟩,⟨v,j,mj,k⟩,s⟩:=t.many_ports z
  let U:=F.part C i
  have h:=t.split mi
  have ji:U j:=byContradiction (fun o=>ne (h.ports_sep ⟨u,_,refl mi,g⟩ ⟨v,j,⟨mj,o⟩,k⟩ s))
  obtain ⟨b,mb⟩:=h.two
  let W:=F.part C b
  have w:=t.split mb.1
  have dis:Apart U W:=fun _ m l=>mb.2 (trans m (inverse mb.1 l))
  have su:card U=1:=one _ mi
  have sw:card W=1:=one _ mb.1
  have size:card (union U W)=2:=by
    have e:card (union U W)=_:=card_union dis
    omega
  have ex:∃j, F.rest (union U W) j:=by
    apply byContradiction
    intro no
    have le:=card_mono (A:=(F.net C).Z) (B:=union U W)
      (fun j m=>byContradiction (fun k=>no ⟨_,m,k⟩))
    rw [Net.zcard] at le
    change 2*F.N.length ≤ _ at le;omega
  have d:=t.divide (A:=union U W) (fun _ m=>m.elim (h.left _) (w.left _))
    ⟨i,.inl (refl mi)⟩ ex (fun _ _ m l=>m.imp (fun k=>trans k l) (fun k=>trans k l))
  have sep:Separated F.G F.M C (F.ports C U) (F.ports C W):=by
    rintro _ _ l ⟨c,b',m,e⟩ q
    exact h.ports_sep l ⟨c,_,⟨w.left _ m,fun r=>dis _ r m⟩,e⟩ q
  have eq:F.ports C (union U W)=union (F.ports C U) (F.ports C W):=by
    funext j;apply propext
    constructor
    · rintro ⟨c,y,l|l,e⟩
      · exact .inl ⟨c,_,l,e⟩
      exact .inr ⟨c,_,l,e⟩
    rintro (⟨c,_,l,e⟩|⟨c,_,l,e⟩)
    · exact ⟨c,_,.inl l,e⟩
    exact ⟨c,_,.inr l,e⟩
  have flat:=d.flat (by
    rw [eq];exact inner_union t.toTop sep (h.no_inner (by change card U < _;omega))
      (w.no_inner (by change card W < _;omega)))
  have count:=d.rim_count (by
    unfold Division.Live;rw [d.seed_eq];exact ⟨x,u,i,.inl (refl mi),g⟩) (by omega)
  rw [flat,eq] at count
  have big:=t.heavy z maxi
  have cnt:=w.contact_count (by change card W < _;omega)
    (t.live_big mb.1 (by rw [one _ mb.1];rw [one _ z] at big;omega))
  change card (F.ports C W) + F.N.length=F.q + card W at cnt
  have ax:F.ports C U x:=⟨u,_,refl mi,g⟩
  have ay:F.ports C U y:=⟨v,_,ji,k⟩
  have nx:¬F.ports C W x:=fun k=>ne (sep _ _ ay k (seg_sym t.cy s)).symm
  have ny:¬F.ports C W y:=fun k=>ne (sep _ _ ax k s)
  let R:=fun i=>F.ports C W i∨i=x
  have l:=card_strict (A:=F.ports C W) (B:=R) (fun _ m=>.inl m) (.inr rfl) nx
  have r:=card_strict (A:=R) (B:=union (F.ports C U) (F.ports C W))
    (fun _ m=>m.elim Or.inr (fun e=>.inl (e.symm ▸ ax))) (.inl ay)
    (fun m=>m.elim ny (Ne.symm ne))
  omega
end Fixed
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
def mates (F:Context n) (C:Trc n) (A:Reg n):=
  fun i=>∃j, A j∧(F.net C).D j i
lemma mate_sub (m:F.mates C A i):F.Z i:=by
  obtain ⟨_,_,d⟩:=m
  exact Net.dz (Net.dsym d)
lemma mate_le (sub:∀i, A i → F.Z i):card A ≤ card (F.mates C A):=by
  let f:=fun i=>if m:F.mates C A i then choose m else i
  have l:card A ≤ ((enum (F.mates C A)).map f).length:=by
    apply length_le (nd _)
    intro i m
    obtain ⟨y,p⟩:=(Net.node (H:=F.net C)).mpr (sub _ (mem.mp m))
    have z:F.mates C A y:=⟨_,mem.mp m,p⟩
    refine List.mem_map.mpr ⟨y,mem.mpr z,?_⟩
    simp only [f,dif_pos z]
    exact Net.du (Net.dsym (choose_spec z).2) (Net.dsym p)
  rw [List.length_map] at l;exact l
lemma mate_card (sub:∀i, A i → F.Z i):card (F.mates C A)=card A:=by
  apply Nat.le_antisymm _ (mate_le sub)
  apply Nat.le_trans (mate_le (C:=C) (A:=F.mates C A) (fun _=>mate_sub))
  apply card_mono
  rintro i ⟨j,⟨x,m,d⟩,e⟩
  exact Net.du (Net.dsym d) e ▸ m
lemma complement (sub:∀i, A i → F.Z i):card A + card (F.rest A)=2*F.N.length:=by
  have eq:union A (F.rest A)=(F.net ⟨fun _=>False,fun _=>False,0⟩).Z:=by
    funext i
    apply propext
    exact ⟨fun k=>k.elim (sub _) And.left,fun m=>or_iff_not_imp_left.mpr (fun k=>⟨m,k⟩)⟩
  have k:card (union A (F.rest A))=_:=card_union (A:=A) (B:=F.rest A) (fun _ u m=>m.2 u)
  rw [eq,Net.zcard] at k
  exact k.symm
lemma independent (m:F.mates C (F.part C a) i) (l:F.mates C (F.part C a) j)
    (ne:i≠j):¬(F.net C).Jump i j:=by
  obtain ⟨_,p,d⟩:=m
  obtain ⟨_,q,e⟩:=l
  exact Net.twin_mates d e p q ne
lemma mate_off:Apart (F.part C a) (F.mates C (F.part C a)):=by
  rintro x m ⟨_,l,d⟩
  exact private_side l m (edge d)
namespace Fixed
variable (t:F.Fixed C)
include t
lemma mate_bound (z:F.Z a) (maxi:∀b, F.Z b → card (F.part C b) ≤ card (F.part C a))
    (m:F.mates C (F.part C a) y) (lt:card (F.part C y) < F.N.length):
    card (F.part C y)=card (F.part C a)∧
    ∀i, F.rest (F.mates C (F.part C a)) i → (F.net C).Jump y i:=by
  let Y:=F.mates C (F.part C a)
  let P:=F.ports C (F.part C y)
  let R:=fun i=>F.rest Y i∧(F.net C).Jump y i
  have my:=mate_sub m
  have cy:card Y=card (F.part C a):=mate_card (fun _=>part_sub)
  have size:card Y + card (F.rest Y)=2*F.N.length:=complement (fun _=>mate_sub)
  have large:=t.large z maxi
  have ex:∃b, Y b∧b≠y:=by
    apply byContradiction
    intro no
    have:=tiny (A:=Y) (x:=y) (fun b k=>byContradiction (fun e=>no ⟨b,k,e⟩))
    omega
  obtain ⟨b,u,e⟩:=ex
  have out:∀b, Y b → b∉enum R ++ enum P:=by
    intro i k
    simp only [List.mem_append,mem,not_or]
    exact ⟨fun v=>v.1.2 k,fun v=>t.off _ v.1 (mate_sub k)⟩
  have deg:F.M.length ≤ (enum R ++ enum P).length:=by
    apply Net.cut (H:=F.net C) (A:=fun i=>i=y) F.h.conn _ (a:=y) rfl (out _ m) (out _ u) e
      (by rintro _ rfl;exact Net.edge_out (H:=F.net C) my) (Net.edge_out (H:=F.net C) (mate_sub u))
    rintro _ j rfl k g o
    apply byContradiction
    intro ne
    apply o
    simp only [List.mem_append,mem]
    by_cases h:F.Z j
    · exact .inl ⟨⟨h,fun l=>independent m l (Ne.symm ne) g⟩,g⟩
    exact .inr ⟨byContradiction (fun r=>k ⟨r,h⟩),_,refl my,Net.sym g⟩
  rw [List.length_append] at deg
  change F.M.length ≤ card R + card P at deg
  have sub:∀i, R i → F.rest Y i:=fun _ k=>k.1
  have:=card_mono sub
  have:=t.count
  have:=t.heavy z maxi
  have:=maxi _ my
  have cp:card P + F.N.length=F.q + card (F.part C y):=by
    apply (t.split my).contact_count lt
    exact positive (A:=P) (by omega)
  refine ⟨by omega,?_⟩
  intro i v
  apply byContradiction
  intro no
  have:=card_strict sub v (fun k=>no k.2)
  omega
end Fixed
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c d x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
namespace Fixed
variable (t:F.Fixed C)
include t
lemma max_eq (z:F.Z a) (maxi:∀b, F.Z b → card (F.part C b) ≤ card (F.part C a)):
    card (F.part C a)=F.N.length:=by
  let A:=F.part C a
  let Y:=F.mates C A
  have le:card A ≤ F.N.length:=((F.net C).twin_size a).1
  apply byContradiction
  intro no
  have lt:card A < F.N.length:=Nat.lt_of_le_of_ne le no
  have cy:card Y=card A:=mate_card (fun _=>part_sub)
  have all:∀i, Y i → ∀j, F.rest Y j → (F.net C).Jump i j:=by
    intro i m
    exact (t.mate_bound z maxi m (Nat.lt_of_le_of_lt (maxi _ (mate_sub m)) lt)).2
  have ex:∃i, F.Z i∧¬union A Y i:=by
    apply byContradiction
    intro no
    have l:=card_mono (A:=(F.net C).Z) (B:=union A Y)
      (fun i m=>byContradiction (fun k=>no ⟨_,m,k⟩))
    rw [Net.zcard] at l
    change 2*F.N.length ≤ _ at l
    have e:card (union A Y)=card A+card Y:=card_union mate_off
    omega
  obtain ⟨u,mu,off⟩:=ex
  obtain ⟨v,d⟩:=(Net.node (H:=F.net C)).mpr mu
  have ov:¬union A Y v:=by
    rintro (k|⟨_,k,g⟩)
    · exact off (.inr ⟨_,k,Net.dsym (H:=F.net C) d⟩)
    exact off (.inl (Net.du (Net.dsym g) (Net.dsym (H:=F.net C) d) ▸ k))
  obtain ⟨i,j,ne,mi,mj⟩:=Multi.two (A:=A) (t.large z maxi)
  obtain ⟨x,dx⟩:=(Net.node (H:=F.net C)).mpr (part_sub mi)
  obtain ⟨y,dy⟩:=(Net.node (H:=F.net C)).mpr (part_sub mj)
  have mx:Y x:=⟨_,mi,dx⟩
  have my:Y y:=⟨_,mj,dy⟩
  have xu:=all _ mx _ ⟨mu,fun k=>off (.inr k)⟩
  have yv:=all _ my _ ⟨Net.dz (Net.dsym (H:=F.net C) d),fun k=>ov (.inr k)⟩
  have sep:Apart (fun w=>w=i∨w=x) (fun w=>w=u∨w=v):=by
    rintro w (rfl|rfl) (rfl|rfl)
    · exact off (.inl mi)
    · exact ov (.inl mi)
    · exact off (.inr mx)
    exact ov (.inr mx)
  have dis:Apart (fun w=>(w=i∨w=x)∨w=u∨w=v) (fun w=>w=y∨w=j):=by
    rintro w ((rfl|rfl)|rfl|rfl) (rfl|rfl)
    · exact mate_off _ mi my
    · exact ne rfl
    · exact ne (Net.du (Net.dsym (H:=F.net C) dx) (Net.dsym (H:=F.net C) dy))
    · exact mate_off _ mj mx
    · exact off (.inr my)
    · exact off (.inl mj)
    · exact ov (.inr my)
    exact ov (.inl mj)
  exact private_side mi mj ⟨_,((Alt.one dx).join (.one d) xu sep).join
    (.one (Net.dsym (H:=F.net C) dy)) (Net.sym yv) dis⟩
lemma bipartite (z:F.Z a) (maxi:∀b, F.Z b → card (F.part C b) ≤ card (F.part C a)):
    ∃b, F.Z b∧F.rest (F.part C a)=F.part C b∧card (F.part C a)=F.N.length:=by
  have p:=t.max_eq z maxi
  obtain ⟨b,d⟩:=(Net.node (H:=F.net C)).mpr z
  have mb:=Net.dz (Net.dsym (H:=F.net C) d)
  have cb:card (F.part C b)=F.N.length:=by
    by_cases lt:card (F.part C b) < F.N.length
    · exact (t.mate_bound z maxi ⟨a,refl z,d⟩ lt).1.trans p
    have:=maxi _ mb;omega
  have sub:∀i, F.part C b i → F.rest (F.part C a) i:=
    fun i k=>⟨part_sub k,fun m=>exclusive (trans m (inverse mb k)) (edge d)⟩
  have e:=(t.split z).split_count
  refine ⟨_,mb,?_,p⟩
  funext i;apply propext
  exact ⟨fun k=>byContradiction (fun no=>by have:=card_strict sub k no;omega),sub i⟩
end Fixed
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
def Quiet (F:Context n) (C:Trc n) (A:Reg n):=
  ∀i j, A i → A j → i≠j → ¬(F.net C).Jump i j
structure Duel (F:Context n) (C:Trc n) (A:Reg n):Prop extends F.Division C A (F.rest A) where
  fixed:F.Fixed C
  sz:card A=F.N.length
  ia:F.Quiet C A
  ib:F.Quiet C (F.rest A)
lemma Fixed.quiet (t:F.Fixed C) (s:card (F.part C a)=F.N.length):
    F.Quiet C (F.rest (F.part C a)):=by
  have sub:∀i, F.rest (F.part C a) i → F.mates C (F.part C a) i:=by
    intro i m
    obtain ⟨j,e⟩:=(Net.node (H:=F.net C)).mpr m.1
    exact ⟨_,(((F.net C).twin_size a).2 s _ _ e).resolve_left m.2,Net.dsym (H:=F.net C) e⟩
  exact fun _ _ m k=>independent (sub _ m) (sub _ k)
lemma Fixed.duel (t:F.Fixed C):∃A, F.Duel C A:=by
  obtain ⟨f,m⟩:=List.exists_mem_of_length_pos (show 0<F.N.length by have:=F.many;omega)
  obtain ⟨a,z,maxi⟩:=t.max_part (x:=f.1) ⟨_,m,.inl rfl⟩
  obtain ⟨b,v,e,p⟩:=t.bipartite z maxi
  have h:=t.split z
  have q:=h.split_count;rw [e,p] at q
  have r:=t.quiet (a:=b) (by omega)
  have sub:∀i, F.part C a i → F.rest (F.part C b) i:=
    fun _ u=>⟨Fixed.part_sub u,fun w=>h.apart _ u (e.symm ▸ w)⟩
  exact ⟨_,h,t,p,fun _ _ l k=>r _ _ (sub _ l) (sub _ k),t.quiet p⟩
def twin (F:Context n) (C:Trc n) (U:Reg n) (x:V n):=
  ∃i j, i≠j∧U i∧U j∧OnSegment F.G F.M C x i∧OnSegment F.G F.M C x j
def shared (F:Context n) (C:Trc n) (U W:Reg n) (x:V n):=
  ∃i, OnSegment F.G F.M C x i∧U i∧W i
structure Picture (F:Context n) (C:Trc n) (U W:Reg n):Prop where
  t:F.Top C
  sep:Separated F.G F.M C U W
  left:∀i, U i → C.v i
  right:∀i, W i → C.v i
  lsize:card U=F.q
  rsize:card W=F.q
  rich:∀i, C.v i → F.twin C U i∨F.twin C W i∨F.shared C U W i
  some:∃i, F.twin C U i∨F.twin C W i
namespace Duel
variable (d:F.Duel C A)
include d
lemma sizeB:card (F.rest A)=F.N.length:=by have:=d.split_count;have:=d.sz;omega
lemma liveA:d.Live A:=by
  apply byContradiction
  intro no
  have:=d.dormant (fun _=>Iff.rfl) d.apart d.one no
  have:=d.sizeB;have:=d.top.count;have:=d.top.pos;omega
lemma liveB:d.Live (F.rest A):=d.live_rest (Nat.le_of_eq d.sz)
noncomputable abbrev R (d:F.Duel C A):=d.rim A
noncomputable abbrev S (d:F.Duel C A):=d.rim (F.rest A)
lemma rich (c:C.v i):F.twin C d.R i∨F.twin C d.S i∨F.shared C d.R d.S i:=by
  obtain ⟨L,len,s,_⟩:=d.top.rows
  obtain ⟨r,m,v⟩:=s i c
  have w:=(d.tight d.liveA d.liveB L len s).each r.P.v
    (List.mem_append_left _ (List.mem_map.mpr ⟨r,m,rfl⟩))
  change cost d.R _ + cost d.S _=2 at w
  unfold cost at w
  by_cases a:2 ≤ card (both d.R r.P.v)
  · obtain ⟨_,_,e,⟨l,u⟩,k,t⟩:=Multi.two a
    exact .inl ⟨_,_,e,l,k,r.seg d.top.cy v u,r.seg d.top.cy v t⟩
  by_cases b:2 ≤ card (both d.S r.P.v)
  · obtain ⟨_,_,e,⟨l,u⟩,k,t⟩:=Multi.two b
    exact .inr (.inl ⟨_,_,e,l,k,r.seg d.top.cy v u,r.seg d.top.cy v t⟩)
  obtain ⟨x,l,u⟩:=positive (A:=both d.R r.P.v) (by omega)
  obtain ⟨y,k,t⟩:=positive (A:=both d.S r.P.v) (by omega)
  have e:=d.separation _ _ l.1 k.1 (.inl (r.seg d.top.cy u t))
  subst y
  exact .inr (.inr ⟨_,r.seg d.top.cy v u,l,k⟩)
lemma picture:F.Picture C d.R d.S:=by
  obtain ⟨L,len,s,_⟩:=d.top.rows
  have w:=d.tight d.liveA d.liveB L len s
  have p:=w.left;have q:=w.right
  have:=d.sz;have:=d.sizeB;have:=d.top.count
  refine ⟨d.top,fun _ _ m k u=>d.separation _ _ m.1 k.1 (.inl u),
    fun _ m=>d.cyclic (d.mark_base m.1),fun _ m=>d.cyclic (d.mark_base m.1),
    ?_,?_,fun _=>d.rich,?_⟩
  · change card (d.rim A)=_;omega
  · change card (d.rim (F.rest A))=_;omega
  obtain ⟨a,ma⟩:=d.one
  obtain ⟨x,y,ne,⟨u,i,mi,g⟩,⟨v,j,mj,k⟩,e⟩:=d.fixed.many_ports (d.left _ ma)
  refine ⟨x,?_⟩
  rcases d.rich u with l|r|⟨z,o,l,r⟩
  · exact .inl l
  · exact .inr r
  have aux:∀i, F.ports C F.Z i → OnSegment F.G F.M C i z → i=z:=by
    rintro i ⟨c,j,b,h⟩ t
    rcases d.allZ b with b|b
    · exact d.separation _ _ (d.marked ⟨c,_,b,h⟩) r.1 (.inl t)
    exact (d.separation _ _ l.1 (d.marked ⟨c,_,b,h⟩) (.inl (seg_sym d.top.cy t))).symm
  exact (ne ((aux _ ⟨u,_,mi,g⟩ o).trans (aux _ ⟨v,_,mj,k⟩ (segment_chain d.top.cy e o)).symm)).elim
end Duel
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
lemma twin.off (m:F.twin C U x) (t:F.Top C) (s:Separated F.G F.M C U W)
    (v:OnSegment F.G F.M C x y):¬W y:=by
  obtain ⟨i,j,e,l,r,p,q⟩:=m
  intro k
  exact e ((s _ _ l k (segment_chain t.cy p v)).trans (s _ _ r k (segment_chain t.cy q v)).symm)
lemma twin.move (m:F.twin C U x) (t:F.Top C) (s:OnSegment F.G F.M C x y):F.twin C U y:=by
  obtain ⟨i,j,e,l,r,p,q⟩:=m
  exact ⟨_,_,e,l,r,segment_chain t.cy s p,segment_chain t.cy s q⟩
def pick (F:Context n) (C:Trc n) (U:Reg n) (x:V n):=
  ∃i, U i∧OnSegment F.G F.M C x i∧i≠x
lemma twin.pick (m:F.twin C U x):F.pick C U x:=by
  obtain ⟨i,j,e,l,r,p,q⟩:=m
  by_cases u:i=x
  · exact ⟨_,r,q,fun k=>e (u.trans k.symm)⟩
  exact ⟨_,l,p,u⟩
noncomputable def wt (F:Context n) (C:Trc n) (U W:Reg n) (x:V n):=
  (if F.pick C U x then 1 else 0) + (if F.pick C W x then 1 else 0)
namespace Picture
variable (p:F.Picture C U W)
include p
lemma swap:F.Picture C W U:=by
  refine ⟨p.t,fun _ _ r l s=>(p.sep _ _ l r (seg_sym p.t.cy s)).symm,
    p.right,p.left,p.rsize,p.lsize,?_,?_⟩
  · intro i m
    rcases p.rich _ m with l|r|⟨j,s,l,r⟩
    · exact .inr (.inl l)
    · exact .inl r
    exact .inr (.inr ⟨_,s,r,l⟩)
  obtain ⟨i,m⟩:=p.some;exact ⟨_,m.symm⟩
lemma private_count (u:F.twin C U x):card (both U W) + 2 ≤ F.q:=by
  obtain ⟨i,j,e,l,r,a,b⟩:=u
  have s:F.twin C U x:=⟨_,_,e,l,r,a,b⟩
  have ni:=s.off p.t p.sep a
  have nj:=s.off p.t p.sep b
  let D:=fun z=>both U W z∨z=i
  have:=card_strict (A:=both U W) (B:=D) (fun _ m=>.inl m) (.inr rfl) (fun m=>ni m.2)
  have:=card_strict (A:=D) (B:=U) (fun _ m=>m.elim And.left (fun h=>h.symm ▸ l)) r
    (fun m=>m.elim (fun k=>nj k.2) (Ne.symm e))
  have:=p.lsize
  omega
lemma common_count:card (both U W)+2 ≤ F.q:=by
  obtain ⟨_,m|m⟩:=p.some
  · exact p.private_count m
  have e:both U W=both W U:=by funext i;exact propext and_comm
  rw [e];exact p.swap.private_count m
lemma only (c:C.v x):F.twin C U x↔F.pick C U x∧¬F.pick C W x:=by
  constructor
  · intro k
    exact ⟨k.pick,fun ⟨_,w,v,_⟩=>k.off p.t p.sep v w⟩
  rintro ⟨⟨i,m,s,ne⟩,no⟩
  rcases p.rich x c with l|r|⟨j,q,_,w⟩
  · exact l
  · exact (no r.pick).elim
  exact (no ⟨_,w,q,fun e=>ne ((p.sep _ _ m w (segment_chain p.t.cy s q)).trans e)⟩).elim
lemma row_weight (s:OnSegment F.G F.M C x y) (ne:x≠y):
    2 ≤ F.wt C U W x + F.wt C U W y:=by
  rcases p.rich x s.1 with l|r|⟨i,q,u,w⟩
  · simp only [wt,if_pos l.pick,if_pos (l.move p.t s).pick];omega
  · simp only [wt,if_pos r.pick,if_pos (r.move p.t s).pick];omega
  by_cases e:i=x
  · have n:i≠y:=e.symm ▸ ne
    have a:F.pick C U y:=⟨_,u,segment_chain p.t.cy s q,n⟩
    have b:F.pick C W y:=⟨_,w,segment_chain p.t.cy s q,n⟩
    simp only [wt,if_pos a,if_pos b];omega
  have a:F.pick C U x:=⟨_,u,q,e⟩
  have b:F.pick C W x:=⟨_,w,q,e⟩
  simp only [wt,if_pos a,if_pos b];omega
lemma row_sum (L:List (Row F.G F.M C)) (nd:(ends L).Nodup):
    2*L.length ≤ ((ends L).map (F.wt C U W)).sum:=by
  induction L with
  | nil=>simp [ends,pairsEnds]
  | cons r L ih=>
    have ne:=Division.row_ne (F:=F) _ nd r (by simp)
    change (r.a::r.b::ends L).Nodup at nd
    have t:=ih (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    have l:=p.row_weight (r.seg p.t.cy r.p.ends.1 r.p.ends.2) ne
    change 2*(L.length+1) ≤ F.wt C U W r.a + (F.wt C U W r.b + ((ends L).map (F.wt C U W)).sum)
    omega
end Picture
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
lemma pairs_bound (w:V n → Nat) (L:Mat n)
    (le:∀i∈L, w i.1 + w i.2 ≤ 2):
    ((pairsEnds L).map w).sum ≤ (pairsEnds L).length∧
      ((pairsEnds L).length ≤ ((pairsEnds L).map w).sum → 
        ∀i∈L, w i.1 + w i.2=2):=by
  induction L with
  | nil=>simp [pairsEnds]
  | cons i L ih=>
    obtain ⟨l,h⟩:=ih (fun j m=>le _ (List.mem_cons_of_mem _ m))
    have t:=le _ (List.mem_cons_self ..)
    rw [show pairsEnds (i::L)=i.1::i.2::pairsEnds L from rfl]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    refine ⟨by omega,?_⟩
    intro s j m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact h (by omega) j m
def Opposite (F:Context n) (C:Trc n) (U W:Reg n):=
  ∃g∈F.M, C.e g∧((F.pick C U g.1∧F.pick C W g.2)∨(F.pick C W g.1∧F.pick C U g.2))
namespace Picture
variable (p:F.Picture C U W)
include p
lemma invariant (no:¬F.Opposite C U W) (m:f∈F.M) (e:C.e f):
    F.twin C U f.1↔F.twin C U f.2:=by
  have bound:∀i∈seen F.M C, F.wt C U W i.1 + F.wt C U W i.2 ≤ 2:=by
    intro i k
    obtain ⟨l,r⟩:=mem_seen.mp k
    have n:¬(F.pick C U i.1∧F.pick C W i.2)∨False:=
      .inl (fun t=>no ⟨_,l,r,.inl t⟩)
    have n':¬(F.pick C W i.1∧F.pick C U i.2):=fun t=>no ⟨_,l,r,.inr t⟩
    unfold wt
    split <;> split <;> split <;> split <;> first
      | omega
      | exact (n' ⟨by assumption,by assumption⟩).elim
      | exact ((n.resolve_right id) ⟨by assumption,by assumption⟩).elim
  obtain ⟨L,_,_,q⟩:=p.t.rows
  have lo:=p.row_sum L (q.nodup_iff.mp (pairs_nd (filter_mat F.h.mat _)))
  rw [← sum_perm (q.map (F.wt C U W))] at lo
  have len:=q.length_eq.trans (ends_len L)
  have h:=(pairs_bound _ _ bound).2 (by omega) f (mem_seen.mpr ⟨m,e⟩)
  rw [p.only (p.t.cy.inc e).1,p.only (p.t.cy.inc e).2]
  constructor
  · rintro ⟨a,b⟩
    have k:¬F.pick C W f.2:=fun t=>no ⟨_,m,e,.inl ⟨a,t⟩⟩
    exact ⟨byContradiction (fun l=>by simp [wt,a,b,k,l] at h),k⟩
  rintro ⟨a,b⟩
  have k:¬F.pick C W f.1:=fun t=>no ⟨_,m,e,.inr ⟨t,a⟩⟩
  exact ⟨byContradiction (fun l=>by simp [wt,a,b,k,l] at h),k⟩
lemma force (h:F.twin C U x):F.Opposite C U W:=by
  apply byContradiction
  intro no
  have step:∀i j, C.e (i,j) → (F.twin C U i↔F.twin C U j):=by
    intro i j e
    by_cases f:Free F.M i j
    · have t:=cy_adj p.t.cy e
      have v:=p.t.cy.inc e
      have d:Apart (point i).v (point j).v:=fun z a b=>
        F.G.ir j ((show i=j from Eq.trans (Eq.symm a) b) ▸ t)
      have s:OnSegment F.G F.M C i j:=
        ⟨v.1,v.2,_,(Path.one _).join (.one _) ⟨⟨t,f⟩,e⟩ d⟩
      exact ⟨fun k=>k.move p.t s,fun k=>k.move p.t (seg_sym p.t.cy s)⟩
    obtain ⟨g,mg,o⟩:∃g∈F.M, Same g i j:=byContradiction
      (fun n=>f (fun g mg o=>n ⟨g,mg,o⟩))
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p.invariant no mg e
    exact (p.invariant no mg (reverse_cycle p.t.cy e)).symm
  have xcy:C.v x:=by obtain ⟨_,_,_,_,_,s,_⟩:=h;exact s.1
  have go:∀{a b P}, Path F.G.adj a b P → (∀f, P.e f → C.e f) → 
      ∀i, P.v i → (F.twin C U a↔F.twin C U i):=by
    intro a b P p
    induction p with
    | one=>intro e i m;rw [show i=_ from m]
    | @join a b c d U W l r _ _ ih jh=>
      intro sub i m
      have t:=ih (fun _ k=>sub _ (.inl k))
      rcases (show U.v i∨W.v i from m) with v|v
      · exact t _ v
      exact (t _ l.ends.2).trans ((step b c (sub _ (.inr (.inr (.inl ⟨rfl,rfl⟩))))).trans
        (jh (fun _ k=>sub _ (.inr (.inl k))) _ v))
  obtain ⟨a,b,P,path,_,_,eq⟩:=p.t.cy
  have all:∀i, C.v i → F.twin C U i:=by
    have t:=go path (by rw [eq];exact fun _ m=>.inl m)
    have v:=xcy;rw [eq] at v
    intro i m;rw [eq] at m
    exact (t _ m).mp ((t _ v).mpr h)
  have pos:=p.t.pos
  have:=p.rsize
  obtain ⟨i,k⟩:=positive (A:=W) (by omega)
  exact (all i (p.right i k)).off p.t p.sep (segment_self (p.right i k)) k
lemma opposite:F.Opposite C U W:=by
  obtain ⟨_,h|h⟩:=p.some
  · exact p.force h
  obtain ⟨g,m,e,k⟩:=p.swap.force h
  exact ⟨_,m,e,k.symm⟩
end Picture
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
namespace Duel
variable (d:F.Duel C A)
include d
lemma no_mixed (ma:A a) (mb:F.rest A b) (l:(F.net C).Touch z a)
    (r:(F.net C).Touch z b):False:=by
  let L:=a::b::enum (both d.R d.S)
  have lt:L.length < F.M.length:=by
    have:=d.picture.common_count
    have:=d.top.count;have:=F.many
    change card (both d.R d.S)+1+1 < _
    omega
  have ex:∃i, A i∧i≠a:=by
    apply byContradiction;intro no
    have:=tiny (A:=A) (x:=a) (fun i h=>byContradiction (fun e=>no ⟨i,h,e⟩))
    have:=d.sz;have:=F.many;omega
  obtain ⟨i,mi,ne⟩:=ex
  have oi:i∉L:=by
    simp only [L,List.mem_cons,mem,not_or]
    exact ⟨ne,fun e=>d.apart _ mi (e.symm ▸ mb),
      fun k=>d.top.off _ (d.picture.left _ k.1) (d.left _ mi)⟩
  have oz:z∉L:=by
    simp only [L,List.mem_cons,mem,not_or]
    exact ⟨fun e=>l.1.2 (e.symm ▸ d.left _ ma),fun e=>l.1.2 (e.symm ▸ mb.1),
      fun k=>l.1.1 (d.picture.left _ k.1)⟩
  obtain ⟨P,p,s⟩:=F.h.conn.2 _ lt z i oz oi
  let D:=fun j=>(F.net C).Touch j a∧(F.net C).Touch j b
  have t:=Scene.carry (A:=P.v) (B:=D) p (fun _ m=>m) ⟨l,r⟩ (by
    intro x y _ m e h
    have off:=s _ m
    simp only [L,List.mem_cons,mem,not_or] at off
    have u:=Net.touch_near (H:=F.net C) h.1.1 e
    have ja:(F.net C).Jump y a:=.inr ⟨_,u,h.1⟩
    have jb:(F.net C).Jump y b:=.inr ⟨_,u,h.2⟩
    have ny:¬F.Z y:=fun k=>(d.allZ k).elim
      (fun v=>d.ia _ _ v ma off.1 ja) (fun v=>d.ib _ _ v mb off.2.1 jb)
    have nc:¬C.v y:=by
      intro c
      have l':=d.marked (U:=A) (x:=y) ⟨c,_,ma,ja⟩
      have r':=d.marked (U:=F.rest A) (x:=y) ⟨c,_,mb,jb⟩
      exact off.2.2 ⟨⟨l',fun w=>(Arena.clear d.separation w).1 r'⟩,
        r',fun w=>(Arena.clear (Arena.sep_sym d.separation) w).1 l'⟩
    exact ⟨Net.touch_extend h.1 ⟨nc,ny⟩ (F.G.sym e),Net.touch_extend h.2 ⟨nc,ny⟩ (F.G.sym e)⟩)
  exact t.1.1.2 (d.left _ mi)
lemma mateA (m:A a) (p:(F.net C).D a b):F.rest A b:=
  ⟨Net.dz (Net.dsym p),fun k=>d.ia _ _ m k (fun e=>(F.net C).G.ir _ (e ▸ Net.dadj p)) (.inl (Net.dadj p))⟩
lemma mateB (m:F.rest A a) (p:(F.net C).D a b):A b:=
  (d.allZ (Net.dz (Net.dsym p))).resolve_right
    (fun k=>d.ib _ _ m k (fun e=>(F.net C).G.ir _ (e ▸ Net.dadj p)) (.inl (Net.dadj p)))
lemma crossing:∃a b, A a∧F.rest A b∧F.G.adj a b∧¬(F.net C).D a b:=by
  obtain ⟨a,ma⟩:=d.one
  obtain ⟨b,c,ne,mb,mc⟩:=Multi.two (A:=F.rest A) (by rw [d.sizeB];exact F.many)
  have ex:∃i, F.rest A i∧¬(F.net C).D a i:=by
    by_cases p:(F.net C).D a b
    · exact ⟨_,mc,fun k=>ne (Net.du p k)⟩
    exact ⟨_,mb,p⟩
  obtain ⟨i,mi,no⟩:=ex
  obtain ⟨R,p,_⟩:=d.conn _ _ ma mi
  cases p with
  | one e=>exact (no e).elim
  | @join _ x y _ P Q p q j s=>
    have nx:=(Pool.adj_node (H:=F.pool C) ⟨_,p⟩)
    have ny:=(Pool.adj_node (H:=F.pool C) ⟨_,q.rev⟩)
    have ne:x≠y:=fun e=>s _ p.ends.2.1 (e.symm ▸ q.ends.1)
    have off:¬(F.net C).D x y:=fun k=>s _ (p.closed p.ends.2.1 k) q.ends.1
    change (F.net C).Jump x y at j
    rcases d.allZ (Net.node.mp nx) with l|l <;> rcases d.allZ (Net.node.mp ny) with r|r
    · exact (d.ia _ _ l r ne j).elim
    · exact ⟨_,_,l,r,j.resolve_right (fun ⟨_,u,v⟩=>d.no_mixed l r u v),off⟩
    · exact ⟨_,_,r,l,F.G.sym (j.resolve_right (fun ⟨_,u,v⟩=>d.no_mixed r l v u)),
        fun k=>off (Net.dsym k)⟩
    exact (d.ib _ _ l r ne j).elim
end Duel
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
namespace Duel
variable (d:F.Duel C A)
include d
lemma free_mid (m:Inner F.G F.M C U x) (e:C.e (x,y)):Free F.M x y:=by
  obtain ⟨i,j,ne,l,r⟩:=m
  obtain ⟨P,p,eq⟩:=openEdge d.top.cy e
  change Path F.G.adj x y P at p
  change C=close P x y at eq
  have prop:∀i, Street F.M C (x,i) → P.e (x,i)∨i=y:=by
    intro i h
    have hit:=h.1
    rw [eq] at hit
    rcases (show P.e (x,i)∨(x=x∧i=y)∨(x=y∧i=x) from hit) with h|h|h
    · exact .inl h
    · exact .inr h.2
    exact .inr (h.2.trans h.1)
  rcases prop _ l.street with h|h
  · rcases prop _ r.street with t|t
    · exact (ne (path_unique p h t)).elim
    exact t ▸ r.street.2
  exact h ▸ l.street.2
noncomputable def land (d:F.Duel C A) (U:Reg n):=
  fun i=>d.middle U i∨(F.net C).fringe (union U (d.middle U)) i
lemma land_out (m:d.land U i):¬F.Z i:=by
  rcases m with k|⟨_,_,t⟩
  · exact d.top.off _ (d.cyclic (Arena.active_base k))
  exact t.1.2
lemma land_free (mf:f∈F.M):¬d.land U f.1∧¬d.land U f.2:=by
  by_cases e:C.e f
  · have inc:=d.top.cy.inc e
    have aux:∀i j, C.v i → C.e (i,j) → Same f i j → ¬d.land U i:=by
      rintro i j m t o (u|⟨v,_,h⟩)
      · rcases u with l|⟨_,_,p,_⟩
        · exact d.free_mid l t f mf o
        exact d.no_pair p
      exact h.1.1 m
    exact ⟨aux _ _ inc.1 e (.inl ⟨rfl,rfl⟩),
      aux _ _ inc.2 (reverse_cycle d.top.cy (show C.e (f.1,f.2) from e)) (.inr ⟨rfl,rfl⟩)⟩
  have k:=d.top.miss.mpr ⟨mf,e⟩
  exact ⟨fun m=>d.land_out m ⟨_,k,.inl rfl⟩,fun m=>d.land_out m ⟨_,k,.inr rfl⟩⟩
lemma rim_off (m:d.rim U i):¬d.land U i:=by
  rintro (k|⟨_,_,t⟩)
  · exact m.2 k
  exact t.1.1 (d.cyclic (d.mark_base m.1))
lemma across (s:d.arena.sep (d.marks U) (d.marks W)) (m:d.rim U i):¬d.land W i:=by
  rintro (k|⟨_,_,t⟩)
  · exact (Arena.clear (Arena.sep_sym s) k).1 m.1
  exact t.1.1 (d.cyclic (d.mark_base m.1))
lemma divided (s:d.arena.sep (d.marks U) (d.marks W))
    (m:d.middle U i) (k:d.middle W i):False:=by
  rcases k with ⟨_,_,_,l,_⟩|k
  · obtain ⟨_,_,_,t,_,u,_⟩:=Band.ends d.top.cy l
    exact (Arena.clear s m).2 _ (.inl u) t
  exact (Arena.clear s m).1 k.1
lemma closedA (m:d.middle A x) (c:C.v y) (e:(F.net C).Jump y x):d.marks A y:=
  d.close_jump (fun _ k=>k) d.separation m (.inl c) e
lemma disjoint:Apart (d.land A) (d.land (F.rest A)):=by
  rintro i (m|⟨x,u,l⟩) (k|⟨y,v,r⟩)
  · exact d.divided d.separation m k
  · exact r.1.1 (d.cyclic (Arena.active_base m))
  · exact l.1.1 (d.cyclic (Arena.active_base k))
  rcases u with u|u <;> rcases v with v|v
  · exact d.no_mixed u v l r
  · exact (Arena.clear (Arena.sep_sym d.separation) v).1
      ⟨0,Arena.active_base v,_,u,.inr ⟨_,r,l⟩⟩
  · exact (Arena.clear d.separation u).1 ⟨0,Arena.active_base u,_,v,.inr ⟨_,l,r⟩⟩
  exact (Arena.clear (Arena.sep_sym d.separation) v).1
    (d.closedA u (d.cyclic (Arena.active_base v)) (.inr ⟨_,r,l⟩))
end Duel
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
namespace Duel
variable (d:F.Duel C A)
include d
lemma classify (m:d.marks U i):d.land U i∨d.rim U i:=by
  by_cases k:d.middle U i
  · exact .inl (.inl k)
  exact .inr ⟨m,k⟩
structure Face (d:F.Duel C A) (U W:Reg n):Prop where
  part:∀i, union A (F.rest A) i↔U i∨W i
  ap:Apart U W
  quiet:F.Quiet C U
  mix:∀i j z, U i → W j → (F.net C).Touch z i → (F.net C).Touch z j → False
  sep:d.arena.sep (d.marks U) (d.marks W)
  su:card U=F.N.length
  sw:card W=F.N.length
  rim:card (d.rim U)=F.q
lemma forward:d.Face A (F.rest A):=
  ⟨fun _=>Iff.rfl,d.apart,d.ia,fun _ _ _=>d.no_mixed,d.separation,d.sz,d.sizeB,d.picture.lsize⟩
lemma backward:d.Face (F.rest A) A:=
  ⟨fun _=>or_comm,d.apart.symm,d.ib,fun _ _ _ m k l r=>d.no_mixed k m r l,
    Arena.sep_sym d.separation,d.sizeB,d.sz,d.picture.rsize⟩
variable {d} (h:d.Face U W)
include h
lemma Face.loc (m:d.land U x) (e:F.G.adj x y):U y∨d.rim U y∨d.land U y:=by
  by_cases out:(F.net C).Out y
  · right;right;right
    rcases m with k|⟨a,u,t⟩
    · exact ⟨_,.inr k,Net.touch_near out (F.G.sym e)⟩
    exact ⟨_,u,Net.touch_extend t out (F.G.sym e)⟩
  by_cases u:U y
  · exact .inl u
  right
  have source:∃a, union U (d.middle U) a∧(F.net C).Jump y a∧(U a → ¬W y):=by
    rcases m with k|⟨a,v,t⟩
    · exact ⟨_,.inr k,.inl (F.G.sym e),fun l=>
        (d.land_out (U:=U) (.inl k) (d.zone ((h.part _).mpr (.inl l)))).elim⟩
    have r:=Net.touch_near (H:=F.net C) t.1 e
    exact ⟨_,v,.inr ⟨_,r,t⟩,fun l w=>h.mix _ _ _ l w t r⟩
  obtain ⟨a,v,k,n⟩:=source
  rcases d.inside_iff.mpr out with c|z
  · apply Or.symm
    apply d.classify
    rcases v with p|p
    · exact ⟨0,.inl c,_,p,k⟩
    exact d.close_jump (fun i=>(h.part i).mp) h.sep p (.inl c) k
  have w:=((h.part _).mp (d.allZ z)).resolve_left u
  rcases v with p|p
  · exact (n p w).elim
  exact ((Arena.clear h.sep p).1 ⟨0,Arena.active_base p,_,w,Net.sym k⟩).elim
lemma Face.near (m:U x) (e:F.G.adj x y):d.land U y∨d.rim U y∨W y:=by
  by_cases z:F.Z y
  · exact .inr (.inr (((h.part _).mp (d.allZ z)).resolve_left (fun k=>
      h.quiet _ _ m k (fun g=>F.G.ir _ (g ▸ e)) (.inl e))))
  by_cases c:C.v y
  · exact (d.classify (U:=U) (i:=y) ⟨0,.inl c,_,m,.inl (F.G.sym e)⟩).imp_right Or.inl
  exact .inl (.inr ⟨_,.inl m,Net.touch_near (H:=F.net C) ⟨c,z⟩ (F.G.sym e)⟩)
noncomputable def Face.side (h:d.Face U W) (m:U x):Side44 F.G F.M F.Z x where
  X:=enum (d.land U)
  F:=enum (d.rim U)
  Y:=enum W
  size:=by
    change card (d.rim U)+card W ≤ _
    rw [h.rim,h.sw,Nat.add_comm,d.top.count]
  nd:=nd _
  src:=d.zone ((h.part _).mpr (.inl m))
  other:=fun k=>h.ap _ m (mem.mp k)
  inside:=fun _ k=>d.zone ((h.part _).mpr (.inr (mem.mp k)))
  out:=fun _ k=>d.land_out (mem.mp k)
  outer:=fun _ k=>d.top.off _ (d.cyclic (d.mark_base (mem.mp k).1))
  free:=fun _ k=>⟨fun w=>(d.land_free (U:=U) k).1 (mem.mp w),
    fun w=>(d.land_free (U:=U) k).2 (mem.mp w)⟩
  dis:=fun _ k w=>d.rim_off (mem.mp k) (mem.mp w)
  U:=enum U
  budget:=by
    change card U + card (d.rim U) ≤ _
    rw [h.su,h.rim,d.top.count]
  member:=mem.mpr m
  zone:=fun _ k=>d.zone ((h.part _).mpr (.inl (mem.mp k)))
  loc:=by simp only [mem];exact fun _ k _=>h.loc k
  near:=by simp only [mem];exact fun _=>h.near m
end Duel
end LW.Multi.Context
namespace LW.Multi.Context
open Block HopOne Classical
variable {n:Nat} {F:Context n} {a b c x y z i j:V n}
  {A B U W:Reg n} {C P Q:Trc n} {f:Edge n}
open Pool
structure Arc (F:Context n) (C:Trc n) (U W:Reg n) where
  x:V n
  y:V n
  e:Edge n
  P:Trc n
  fx:U x
  fy:W y
  ne:x≠y
  me:e∈F.M
  ce:C.e e
  p:Path F.G.adj y x P
  sub:∀i, P.v i → C.v i
  skip:¬P.v e.1∧¬P.v e.2
  keep:∀i∈F.M, i≠e → C.e i → P.e i
lemma make_arc (t:F.Top C) (q:2 ≤ F.q) (m:f∈F.M) (e:C.e f)
    (a:F.pick C U f.1) (b:F.pick C W f.2):Nonempty (F.Arc C U W):=by
  obtain ⟨x,mx,sx,nx⟩:=a
  obtain ⟨y,my,sy,ny⟩:=b
  obtain ⟨P,p,eq⟩:=openEdge t.cy e
  have many:∃g∈F.M, P.e g:=by
    apply byContradiction
    intro no
    have le:score C F.M ≤ 1:=by
      apply only_one (f:=f) (matching_nd F.h.mat)
      intro i mi k
      rw [eq] at k
      exact same_mat F.h.mat m mi (Or.resolve_left k (fun v=>no ⟨i,mi,v⟩))
    rw [t.score_eq] at le;omega
  obtain ⟨g,mg,hg⟩:=many
  obtain ⟨w,L,R,l,r,d,rfl,_,_,k,reach⟩:=cut_head p (segWalk sx eq m) nx mg hg
  obtain ⟨z,V,T,v,s,o,rfl,_,_,k',_⟩:=
    cut_head (revP r) (reach y (segWalk sy eq m)) ny mg (k _ mg hg)
  have ne:x≠y:=by
    intro h;subst y
    rcases peel s with ⟨_,rfl⟩|⟨_,_,u,_,n,_⟩
    · exact False.elim (k' _ mg (k _ mg hg))
    exact n u.ends.2
  refine ⟨⟨x,y,f,T,mx,my,ne,m,e,s,?_,⟨fun h=>d _ l.ends.1 (.inr h),fun h=>o _ v.ends.1 h⟩,?_⟩⟩
  · intro i u;rw [eq];exact .inr (.inr u)
  intro i mi ni h
  apply k' _ mi
  apply k _ mi
  rw [eq] at h
  exact Or.resolve_right h (fun w=>ni (same_mat F.h.mat m mi w))
lemma Picture.arc (p:F.Picture C U W):Nonempty (F.Arc C U W):=by
  have q:2 ≤ F.q:=by have:=p.common_count;omega
  obtain ⟨_,m,e,l|l⟩:=p.opposite
  · exact make_arc p.t q m e l.1 l.2
  obtain ⟨w⟩:=make_arc p.t q m e l.1 l.2
  exact ⟨⟨_,_,_,_,w.fy,w.fx,Ne.symm w.ne,w.me,w.ce,revP w.p,w.sub,w.skip,w.keep⟩⟩
lemma Duel.layout (d:F.Duel C A):Nonempty (Layout44 F.G F.M C):=by
  obtain ⟨w⟩:=d.picture.arc
  obtain ⟨b,a,mb,ma,e,no⟩:=d.crossing
  obtain ⟨t,l⟩:=(Net.node (H:=F.net C)).mpr (d.left _ mb)
  obtain ⟨s,r⟩:=(Net.node (H:=F.net C)).mpr ma.1
  have ms:=d.mateB ma r
  have mt:=d.mateA mb l
  obtain ⟨f,mf,fa⟩:=Net.dsym (H:=F.net C) r
  obtain ⟨g,mg,gb⟩:=(show (F.net C).D b t from l)
  have ne:g≠f:=by
    intro k;subst g
    apply no
    refine ⟨f,mf,?_⟩
    rcases fa with ⟨u,v⟩|⟨u,v⟩ <;> rcases gb with ⟨i,j⟩|⟨i,j⟩
    · exact .inl ⟨i,v⟩
    · exact (F.G.ir _ ((j.symm.trans v) ▸ e)).elim
    · exact (F.G.ir _ ((i.symm.trans u) ▸ e)).elim
    exact .inr ⟨u,j⟩
  refine ⟨⟨F.Z,s,t,a,b,w.x,w.y,d.forward.side ms,d.backward.side mt,?_,?_,?_,
    mem.mpr w.fx,mem.mpr w.fy,w.ne,f,g,w.e,(d.top.miss.mp mf).1,(d.top.miss.mp mg).1,
    w.me,ne,fa,gb,F.G.sym e,⟨⟨_,mf,.inl rfl⟩,⟨_,mf,.inr rfl⟩⟩,
    ⟨⟨_,mg,.inl rfl⟩,⟨_,mg,.inr rfl⟩⟩,d.top.off,w.ce,w.P,w.p,w.sub,w.skip,w.keep⟩⟩
  · exact fun _ k h=>d.across d.separation (mem.mp k) (mem.mp h)
  · exact fun _ k h=>d.across (Arena.sep_sym d.separation) (mem.mp k) (mem.mp h)
  exact fun _ k h=>d.disjoint _ (mem.mp k) (mem.mp h)
end LW.Multi.Context

namespace LW
open Classical Multi
variable {n:Nat} {G:Graph n} {M:Mat n} {C:Trc n}
lemma Multi.Context.impossible {F:Context n} (t:F.Top C):False:=by
  obtain ⟨P,u,lo⟩:=min_nat F.Top (fun D=>card ((F.net D).fringe F.Z)) ⟨_,t⟩
  have k:F.Fixed P:=⟨u,lo⟩
  obtain ⟨_,d⟩:=k.duel
  obtain ⟨w⟩:=d.layout
  exact no_layout_positive F.h F.mx u.cy u.good u.best w

-- 若漏掉至少两条匹配边，利用交替路与割的计数导出矛盾。
lemma positive_reduction (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M)
    (cy:Cycle G.adj C) (good:Good M C) (used:∃e∈M, C.e e)
    (opt:∀D, Cycle G.adj D → Good M D → score D M ≤ score C M):
    score C M + 1=M.length:=by
  have ex:∃e∈M, ¬C.e e:=by
    apply byContradiction
    intro no
    exact mx.1 ⟨_,cy,fun e m=>byContradiction (fun v=>no ⟨_,m,v⟩)⟩
  obtain ⟨e,m,v⟩:=ex
  have pos:=List.length_pos_of_mem (mem_missed.mpr ⟨m,v⟩)
  have eq:=(partition M C).2
  by_cases many:2 ≤ (missed M C).length
  · let F:Context n:=⟨G,M,missed M C,h,mx,k,many,filter_mat h.mat _⟩
    exact (Context.impossible (F:=F) (C:=C) ⟨cy,good,rfl,used,opt⟩).elim
  omega
lemma remaining_verified:RemainingReduction:=by
  intro n G M C h k mx b _
  apply positive_reduction h k mx b.1 b.2.1 _ b.2.2.2
  have:=b.2.2.1
  have:=(partition M C).1
  obtain ⟨e,t⟩:=List.exists_mem_of_length_pos (show 0 < (seen M C).length by omega)
  exact ⟨_,mem_seen.mp t⟩
lemma main_verified:Thm13:=main_after_short remaining_verified
lemma maximal_half (h:Hyp G M) (k:3 ≤ M.length) (mx:Maximal G M):Half G M:=by
  obtain ⟨C,cy,good,u,opt⟩:=first_best h (by omega)
  have:=positive_reduction h k mx cy good u opt
  exact ⟨_,cy,good,by omega⟩

-- 对极大的反例，取至少含一条匹配边的最优好圈。它只漏一条边，因而满足半数界。
lemma direct_verified : LovaszWoodall := by
  intro n G M h
  by_cases k : 3 ≤ M.length
  · by_contra no
    obtain ⟨H,sub,mx⟩ := maximal_exists no
    have t := h.mono sub
    exact mx.1 (main_verified t k (maximal_half t k mx))
  exact small_v4 h (by omega)
end LW

namespace LW
open SimpleGraph OMA.S_wpc_lovasz_woodall_conjecture
variable {n : ℕ} {α β : Type}

-- 把诱导子图或删边图中的简单路逐步接到单点上。
lemma encode {H : SimpleGraph β} {R : Rel n} (f : β → Fin n)
    (inj : Function.Injective f) (edge : ∀ {u v}, H.Adj u v → R (f u) (f v))
    {u v} (p : H.Walk u v) (hp : p.IsPath) :
    ∃ P, Path R (f u) (f v) P ∧ ∀ i, P.v i → ∃ x ∈ p.support, f x = i := by
  induction p with
  | nil => exact ⟨_,.one _,fun i hi => ⟨_,by simp,Eq.symm hi⟩⟩
  | @cons a b c h p ih =>
    obtain ⟨t,m⟩ := (Walk.cons_isPath_iff _ _).mp hp
    obtain ⟨P,r,s⟩ := ih t
    refine ⟨_,Path.join (.one _) r (edge h) ?_,?_⟩
    · intro i (hi : i = f a) j
      obtain ⟨x,hx,e⟩ := s i j
      exact m (inj (e.trans hi) ▸ hx)
    · intro i hi
      rcases hi with e|l
      · exact ⟨a,by simp,Eq.symm e⟩
      obtain ⟨x,hx,k⟩ := s _ l
      exact ⟨x,by simp [hx],k⟩

variable (g : SimpleGraph α) (e : Fin n ≃ α)
def model : LW.Graph n :=
  ⟨fun a b => g.Adj (e a) (e b), fun h => h.symm, fun _ h => h.ne rfl⟩

lemma sameEdge {a b : Fin n} {f : Edge n} (h : Same f a b) :
    s(e f.1,e f.2) = s(e a,e b) := by
  rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v]
  exact Sym2.eq_swap

-- 两段顶点不交的路由一条边连接，支撑列表恰为两段支撑的拼接。
lemma decode {a b P} (p : Path (model g e).adj a b P) :
    ∃ w : g.Walk (e a) (e b), w.IsPath ∧ w.length + 1 = P.size ∧
      (∀ x ∈ w.support, P.v (e.symm x)) ∧
      ∀ f, P.e f → s(e f.1,e f.2) ∈ w.edges := by
  induction p with
  | one x =>
    refine ⟨.nil,by simp, rfl,?_,fun _ h => False.elim h⟩
    simp [point]
  | @join a b c d P Q _ _ h dis i j =>
    obtain ⟨w,p,l,m,k⟩ := i
    obtain ⟨v,q,r,t,u⟩ := j
    change g.Adj (e b) (e c) at h
    refine ⟨w.append (.cons h v),?_,?_,?_,?_⟩
    · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
      exact List.nodup_append'.mpr ⟨p.support_nodup,q.support_nodup,
        fun x hx hy => dis _ (m _ hx) (t _ hy)⟩
    · simp only [Walk.length_append,Walk.length_cons,glue]
      omega
    · simp only [Walk.support_append,Walk.support_cons,List.tail_cons,List.mem_append]
      exact fun x hx => hx.imp (m x) (t x)
    · simp only [Walk.edges_append,Walk.edges_cons,List.mem_append,List.mem_cons]
      intro f hf
      rcases hf with a|b|c
      · exact .inl (k _ a)
      · exact .inr (.inr (u _ b))
      exact .inr (.inl (sameEdge e c))
end LW

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_wpc_lovasz_woodall_conjecture.main := by
  intro α _ _ G k hk hG L hL size parity
  let n := Fintype.card α
  let e : Fin n ≃ α := (Fintype.equivFin α).symm
  let F := LW.model G e
  let pick := fun z : Sym2 α => (e.symm z.out.1,e.symm z.out.2)
  let M := L.toList.map pick
  have rep (z : Sym2 α) : s(e (pick z).1,e (pick z).2) = z := by
    simp only [pick,Equiv.apply_symm_apply]
    exact z.out_eq
  have mem (z : Sym2 α) (hz : z ∈ L) : pick z ∈ M :=
    List.mem_map.mpr ⟨z,Finset.mem_toList.mpr hz,rfl⟩
  have len : M.length = k := by simp [M,size]
  have mat : LW.IsMatching F M := by
    constructor
    · intro f hf
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
      change s(e (pick z).1,e (pick z).2) ∈ G.edgeSet
      rw [rep]
      exact hL.1 (Finset.mem_toList.mp hz)
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ L.nodup_toList
      intro z w hz hw ne
      have sep := hL.2 z (Finset.mem_toList.mp hz) w (Finset.mem_toList.mp hw) ne
      have d : ∀ a ∈ z, ∀ b ∈ w, e.symm a ≠ e.symm b :=
        fun a ha b hb eq => sep a ha (e.symm.injective eq ▸ hb)
      have l := d _ (Sym2.out_fst_mem z)
      have r := d _ (Sym2.out_snd_mem z)
      exact ⟨l _ (Sym2.out_fst_mem w),l _ (Sym2.out_snd_mem w),
        r _ (Sym2.out_fst_mem w),r _ (Sym2.out_snd_mem w)⟩
  have conn : LW.KConnected F k := by
    refine ⟨hG.1,?_⟩
    intro X hX x y hx hy
    let S := (X.map e).toFinset
    have lt : S.card < k := lt_of_le_of_lt (List.toFinset_card_le (X.map e)) (by simpa using hX)
    let U := ((S : Set α)ᶜ)
    have ok (i) (hi : i ∉ X) : e i ∈ U := by
      change e i ∉ S
      simpa [S] using hi
    obtain ⟨p,t⟩ := (hG.2 S lt).exists_isPath ⟨_,ok x hx⟩ ⟨_,ok y hy⟩
    let f := fun a : U => e.symm a.val
    have mapAdj : ∀ {a b : U}, (G.induce U).Adj a b → F.adj (f a) (f b) := by
      intro a b h
      change G.Adj (e (e.symm a.val)) (e (e.symm b.val))
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact h
    obtain ⟨P,r,m⟩ := LW.encode f (e.symm.injective.comp Subtype.val_injective) mapAdj p t
    refine ⟨P,by simpa [f] using r,?_⟩
    intro i hi h
    obtain ⟨a,_,rfl⟩ := m i hi
    exact a.property (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,e.apply_symm_apply _⟩))
  have par : k % 2 = 0 ∨ LW.Connected (LW.Minus F M) := by
    rcases parity with ⟨m,rfl⟩|c
    · left; omega
    right
    intro x y
    obtain ⟨p,t⟩ := c.exists_isPath (e x) (e y)
    have edge : ∀ {a b}, (G.deleteEdges L).Adj a b → LW.Minus F M (e.symm a) (e.symm b) := by
      intro a b h
      obtain ⟨j,d⟩ := SimpleGraph.deleteEdges_adj.mp h
      refine ⟨?_,?_⟩
      · change G.Adj (e (e.symm a)) (e (e.symm b))
        simpa using j
      intro f hf bad
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
      have eq := (rep z).symm.trans (LW.sameEdge e bad)
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at eq
      exact d (eq ▸ Finset.mem_toList.mp hz)
    obtain ⟨P,r,_⟩ := LW.encode e.symm e.symm.injective edge p t
    exact ⟨P,by simpa using r⟩
  have hyp : LW.Hyp F M := ⟨by omega,len.symm ▸ conn,mat,len.symm ▸ par⟩
  obtain ⟨C,⟨a,b,P,p,h,l,rfl⟩,cov⟩ := LW.direct_verified hyp
  obtain ⟨w,t,u,_,v⟩ := LW.decode G e p
  change G.Adj (e b) (e a) at h
  refine ⟨e b,.cons h w,Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,?_⟩,?_⟩
  · rw [Walk.tail_cons]
    exact (Walk.isPath_copy w _ _).mpr t
  · rw [Walk.length_cons,u]; exact l
  intro z hz
  rw [Walk.edges_cons,List.mem_cons]
  rcases cov _ (mem z hz) with m|m
  · exact .inr (rep z ▸ v _ m)
  exact .inl ((rep z).symm.trans ((LW.sameEdge e m).trans Sym2.eq_swap))
