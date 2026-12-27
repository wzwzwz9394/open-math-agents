import FormalConjectures.ErdosProblems.«813»
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae1f5bf8125e632578238cc315982277e8cd7635/proofs/Erdos813.erdos_813.variants.upper.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae1f5bf8125e632578238cc315982277e8cd7635/proofs/Erdos813.erdos_813.variants.lower.lean
/-!
Erdős 813, upper bound. Single-file adaptation of Abhigita Kalaiyarasan's
Lean813 v2 formalization (d6beb3d, developed by GPT agents under her direction).
Source and verification record https://erdosproblemaday.com/submission/228abt
The mathematical result and original Lean proof are hers.
The proof combines two random lifts of ternary word graphs, removing edges to
exclude K₄ and the Moser spindle. The complement gives the claimed bound.
-/

-- Graph
section
namespace E8.Graph
universe u v w
variable {V:Type u} {W:Type v} {I:Type w}
variable {E T F U:V→ V→ Prop}
structure Good (E T:V→ V→ Prop):Prop where
 symm: ∀ {i j},E i j→ E j i
 irref: ∀ {i},E i i→ False
 refl: ∀ i,T i i
 tips: ∀ {a b x y},E a b→ E a x→ E b x→ E a y→ E b y→ T x y
 avoid: ∀ {x y z},E y z→ T y x→ T z x→ False
structure Avoids (E:V→ V→ Prop):Prop where
 symm: ∀ {i j},E i j→ E j i
 four: ∀ {a b c d},E a b→ E a c→ E a d→ E b c→ E b d→ E c d→ False
 spindle: ∀ {x y z a b c d},E a b→ E a x→ E b x→ E a y→ E b y→
   E c d→ E c x→ E d x→ E c z→ E d z→ E y z→ False
lemma Good.avoids (g:Good E T):Avoids E where
 symm:=g.symm
 four:=by
   intro a b c d ab ac ad bc bd cd
   exact g.avoid cd (g.tips ab ac bc ad bd) (g.refl d)
 spindle:=by
   intro x y z a b c d ab ax bx ay by' cd cx dx cz dz yz
   exact g.avoid yz (g.tips ab ay by' ax bx) (g.tips cd cz dz cx dx)
lemma Good.pull (g:Good E T) (f:W→ V):
   Good (fun x y=>E (f x) (f y)) (fun x y=>T (f x) (f y)) where
 symm:=fun h=>g.symm h
 irref:=fun h=>g.irref h
 refl:=fun x=>g.refl (f x)
 tips:=fun ab ax bx ay by'=>g.tips ab ax bx ay by'
 avoid:=fun yz yx zx=>g.avoid yz yx zx
variable {S:I→ V→ Prop} {A B:I→ V→ V→ Prop}
structure Blocks (S:I→ V→ Prop) (A B:I→ V→ V→ Prop):Prop where
 localGood: ∀ i,Good (A i) (B i)
 edgeInside: ∀ {i x y},A i x y→ S i x∧S i y
 tipInside: ∀ {i x y},x≠ y→ B i x y→ S i x∧S i y
 unique: ∀ {i j x y},x≠ y→ S i x→ S i y→ S j x→ S j y→ j=i
 triangle: ∀ {i j k x y z},x≠ y→ x≠ z→ y≠ z→
   S i x→ S i y→ S j x→ S j z→ S k y→ S k z→ j=i∧k=i
def Join (A:I→ V→ V→ Prop) (x y:V):Prop:= ∃ i,A i x y
def Tips (B:I→ V→ V→ Prop) (x y:V):Prop:=x=y∨Join B x y
lemma Good.ne (g:Good E T) {i j:V} (h:E i j):i≠ j:=by
 intro hij
 subst j
 exact g.irref h
lemma Blocks.core (g:Blocks S A B) {i:I} {x y z:V}
   (xy:A i x y) (xz:Join A x z) (yz:Join A y z):A i x z∧A i y z:=by
 obtain ⟨j,hx⟩:=xz
 obtain ⟨k,hy⟩:=yz
 obtain ⟨hix,hiy⟩:=g.edgeInside xy
 obtain ⟨hjx,hjz⟩:=g.edgeInside hx
 obtain ⟨hky,hkz⟩:=g.edgeInside hy
 obtain ⟨rfl,rfl⟩:=g.triangle ((g.localGood i).ne xy)
   ((g.localGood j).ne hx) ((g.localGood k).ne hy) hix hiy hjx hjz hky hkz
 exact ⟨hx,hy⟩
lemma Blocks.tipPair (g:Blocks S A B) {i:I} {x y:V}
   (hx:S i x) (hy:S i y) (h:Tips B x y):B i x y:=by
 by_cases xy:x=y
 · subst y
   exact (g.localGood i).refl x
 · obtain ⟨j,hj⟩:=Or.resolve_left h xy
   obtain ⟨jx,jy⟩:=g.tipInside xy hj
   have hij:=g.unique xy hx hy jx jy
   exact hij ▸ hj
lemma Blocks.good (g:Blocks S A B):Good (Join A) (Tips B) where
 symm:=by
   intro x y h
   obtain ⟨i,hi⟩:=h
   exact ⟨i,(g.localGood i).symm hi⟩
 irref:=by
   intro x h
   obtain ⟨i,hi⟩:=h
   exact (g.localGood i).irref hi
 refl:=fun _=>Or.inl rfl
 tips:=by
   intro a b x y h ax bx ay by'
   obtain ⟨i,ab⟩:=h
   obtain ⟨ax',bx'⟩:=g.core ab ax bx
   obtain ⟨ay',by''⟩:=g.core ab ay by'
   exact Or.inr ⟨i,(g.localGood i).tips ab ax' bx' ay' by''⟩
 avoid:=by
   intro z x y h xz yz
   obtain ⟨i,xy⟩:=h
   obtain ⟨ix,iy⟩:=g.edgeInside xy
   have iz:S i z:=by
     by_cases hx:x=z
     · exact hx ▸ ix
     by_cases hy:y=z
     · exact hy ▸ iy
     obtain ⟨j,hj⟩:=Or.resolve_left xz hx
     obtain ⟨k,hk⟩:=Or.resolve_left yz hy
     obtain ⟨jx,jz⟩:=g.tipInside hx hj
     obtain ⟨ky,kz⟩:=g.tipInside hy hk
     have hji:=(g.triangle ((g.localGood i).ne xy) hx hy ix iy jx jz ky kz).1
     exact hji ▸ jz
   exact (g.localGood i).avoid xy (g.tipPair ix iz xz) (g.tipPair iy iz yz)
structure Keep (E T F U:V→ V→ Prop) (x y:V):Prop where
 edge:E x y
 otherWedge: ∀ {z},F x z→ F y z→ False
 otherSquare: ∀ {z},U x z→ U y z→ False
 mixedLeft: ∀ {z},T x z→ U y z→ False
 mixedRight: ∀ {z},T y z→ U x z→ False
def Overlay (E T F U:V→ V→ Prop) (x y:V):Prop:=
 Keep E T F U x y∨Keep F U E T x y
def Combined (T U:V→ V→ Prop) (x y:V):Prop:=T x y∨U x y
lemma Keep.flip (g:Good E T) {x y:V} (h:Keep E T F U x y):
   Keep E T F U y x where
 edge:=g.symm h.edge
 otherWedge:=fun hx hy=>h.otherWedge hy hx
 otherSquare:=fun hx hy=>h.otherSquare hy hx
 mixedLeft:=h.mixedRight
 mixedRight:=h.mixedLeft
lemma Keep.mono (g:Good E T) {x y z:V} (xy:Keep E T F U x y)
   (xz:Overlay E T F U x z) (yz:Overlay E T F U y z):E x z∧E y z:=by
 cases xz with
 | inl a=>
   cases yz with
   | inl b=>exact ⟨a.edge,b.edge⟩
   | inr b=>exact False.elim (b.otherWedge (g.symm xy.edge) (g.symm a.edge))
 | inr a=>
   cases yz with
   | inl b=>exact False.elim (a.otherWedge xy.edge (g.symm b.edge))
   | inr b=>exact False.elim (xy.otherWedge a.edge b.edge)
lemma Keep.diamond (g:Good E T) {x y z w:V} (xy:Keep E T F U x y)
   (xz:Overlay E T F U x z) (yz:Overlay E T F U y z)
   (xw:Overlay E T F U x w) (yw:Overlay E T F U y w):T z w:=by
 obtain ⟨a,b⟩:=xy.mono g xz yz
 obtain ⟨c,d⟩:=xy.mono g xw yw
 exact g.tips xy.edge a b c d
lemma Keep.safe (g:Good E T) {x y z:V} (xy:Keep E T F U x y)
   (xz:Combined T U x z) (yz:Combined T U y z):False:=by
 cases xz with
 | inl a=>
   cases yz with
   | inl b=>exact g.avoid xy.edge a b
   | inr b=>exact xy.mixedLeft a b
 | inr a=>
   cases yz with
   | inl b=>exact xy.mixedRight b a
   | inr b=>exact xy.otherSquare a b
lemma overlay_good (g:Good E T) (h:Good F U):
   Good (Overlay E T F U) (Combined T U) where
 symm:=by
   intro x y xy
   exact Or.elim xy (fun a=>Or.inl (a.flip g)) (fun b=>Or.inr (b.flip h))
 irref:=by
   intro x xx
   exact Or.elim xx (fun a=>g.irref a.edge) (fun b=>h.irref b.edge)
 refl:=fun x=>Or.inl (g.refl x)
 tips:=by
   intro x y z w xy xz yz xw yw
   cases xy with
   | inl a=>exact Or.inl (a.diamond g xz yz xw yw)
   | inr a=>exact Or.inr (a.diamond h (Or.symm xz) (Or.symm yz) (Or.symm xw) (Or.symm yw))
 avoid:=by
   intro z x y xy xz yz
   cases xy with
   | inl a=>exact a.safe g xz yz
   | inr a=>exact a.safe h (Or.symm xz) (Or.symm yz)
end E8.Graph
end

-- Ternary
section
namespace E8.Tern
open Classical
abbrev Letter:=Fin 3
def Word:Nat→ Type
 | 0=>Unit
 | n+1=>Letter× Word n
def same (i j:Letter):=if i=j then 1 else 0
def agree:{n:Nat}→ Word n→ Word n→ Nat
 | 0,_,_=>0
 | n+1,x,y=>same x.1 y.1+agree (n:=n) x.2 y.2
@[simp] theorem agree_cons {n:Nat} (x y:Word (n+1)):
   agree x y=same x.1 y.1+agree (n:=n) x.2 y.2:=by rfl
lemma z1 {n:Nat} (x:Word n):agree x x=n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [agree_cons,ih]
   simp [same,Nat.add_comm]
lemma z2 {n:Nat} (x y:Word n):agree x y=agree y x:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [agree_cons,agree_cons y x,ih]
   simp [same,eq_comm]
lemma y144 (a b x y:Letter):
   1≤ same a b+same a x+same b x+same a y+same b y+same x y:=by
 revert a b x y
 decide
lemma z4 (x y z:Letter):
   same y x+same z x≤1+same y z:=by
 revert x y z
 decide
lemma z5 {n:Nat} (a b x y:Word n):
   n≤ agree a b+agree a x+agree b x+agree a y+agree b y+agree x y:=by
 induction n with
 | zero=>exact Nat.zero_le _
 | succ n ih=>
   simp only [agree_cons]
   have h:=ih a.2 b.2 x.2 y.2
   have h':=y144 a.1 b.1 x.1 y.1
   omega
lemma z6 {n:Nat} (x y z:Word n):
   agree y x+agree z x≤ n+agree y z:=by
 induction n with
 | zero=>exact Nat.le_refl _
 | succ n ih=>
   simp only [agree_cons]
   have h:=ih x.2 y.2 z.2
   have h':=z4 x.1 y.1 z.1
   omega
def Edge {n:Nat} (k:Nat) (x y:Word n):Prop:=agree x y≤ k
def Tip {n:Nat} (k:Nat) (x y:Word n):Prop:=n≤ agree x y+5*k
lemma good {n k:Nat} (h:11*k< n):
   Graph.Good (Edge (n:=n) k) (Tip (n:=n) k) where
 symm:=by intro x y he; unfold Edge at*; rwa [z2]
 irref:=by intro x he; unfold Edge at he; rw [z1] at he; omega
 refl:=by intro x; unfold Tip; rw [z1]; omega
 tips:=by
   intro a b x y ab ax bx ay by'
   unfold Edge at*
   unfold Tip
   have ht:=z5 a b x y
   omega
 avoid:=by
   intro x y z e u v
   unfold Edge at e
   unfold Tip at u v
   have hc:=z6 x y z
   omega
end E8.Tern
end

-- Agreement
section
namespace E8.Tern
lemma sum_two {x y k:Nat} (hx:16*x≤17*k) (hy:16*y≤17*k)
   (hxy:x*y≤ k*k):272*(x+y)≤545*k:=by
 by_cases hk:k=0
 · omega
 have hn:16*x*(17*k)+16*y*(17*k)≤(17*k)*(17*k)+16*x*(16*y):=by
   obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le hx
   obtain ⟨e,he⟩:=Nat.exists_eq_add_of_le hy
   have H:16*x*(17*k)+16*y*(17*k)+d*e=(17*k)*(17*k)+16*x*(16*y):=by
     calc
       _=16*x*(16*y+e)+16*y*(16*x+d)+d*e:=by rw [← hd, ← he]
       _=(16*x+d)*(16*y+e)+16*x*(16*y):=by grind
       _=_:=by rw [← hd, ← he]
   omega
 have hh:272*(x+y)*k≤545*k*k:=by
   calc
     _=16*x*(17*k)+16*y*(17*k):=by grind
     _≤_:=hn
     _=289*(k*k)+256*(x*y):=by grind
     _≤545*k*k:=by rw [Nat.mul_assoc]; omega
 exact Nat.le_of_mul_le_mul_right hh (by omega)
lemma quad {a b c d h k:Nat} (hac:h*a*c≤ k) (hbd:h*b*d≤ k)
   (had:16*(h*a*d)≤17*k) (hbc:16*(h*b*c)≤17*k):
   272*(h*(a+b)*(c+d))≤1089*k:=by
 have hp:h*a*d*(h*b*c)≤ k*k:=by
   rw [show h*a*d*(h*b*c)=h*a*c*(h*b*d) by ac_rfl]
   exact Nat.mul_le_mul hac hbd
 have hs:=sum_two had hbc hp
 rw [show h*(a+b)*(c+d)=h*a*c+h*b*d+(h*a*d+h*b*c) by grind]
 omega
def avg (v:Letter) (a:Letter→ Nat):=
 (a v+a (v+1))+(a v+a (v+2))+30*(a (v+1)+a (v+2))
lemma y139 (v:Letter) (a:Letter→ Nat):
   avg v a=2*a v+31*(a (v+1)+a (v+2)):=by unfold avg; omega
lemma avg_mul (v:Letter) (a:Letter→ Nat) (k:Nat):
   avg v (fun i=>a i*k)=avg v a*k:=by unfold avg; grind
lemma mul_avg (v:Letter) (a:Letter→ Nat) (k:Nat):
   avg v (fun i=>k*a i)=k*avg v a:=by unfold avg; grind
lemma avg_le {a:Letter→ Nat} {k:Nat}
   (h: ∀ i j,i≠ j→ a i+a j≤ k) (v:Letter):avg v a≤32*k:=by
 have hd: ∀ i:Letter,i≠ i+1∧i≠ i+2∧i+1≠ i+2:=by decide
 obtain ⟨h₁,h₂,h₃⟩:=hd v
 have h₁':=h _ _ h₁
 have h₂':=h _ _ h₂
 have h₃':=h _ _ h₃
 unfold avg
 omega
lemma z8 (a b:Letter→ Nat) (v:Letter) {h k:Nat}
   (hoff: ∀ i j,i≠ j→ h*a i*b j≤ k)
   (hall: ∀ i j,16*(h*a i*b j)≤17*k):
   1088*(h*avg v a*avg v b)≤1089*4096*k:=by
 have hp (i j:Letter) (hij:i≠ j) (u w:Letter) (huw:u≠ w):
     272*(h*(a i+a j)*(b u+b w))≤1089*k:=by
   by_cases hm:i≠ u∧j≠ w
   · exact quad (hoff i u hm.1) (hoff j w hm.2) (hall i w) (hall j u)
   · rw [Nat.add_comm (b u) (b w)]
     have h':i≠ w∧j≠ u:=by grind
     exact quad (hoff i w h'.1) (hoff j u h'.2) (hall i u) (hall j w)
 have hp' (i j:Letter) (hij:i≠ j):
     272*(h*(a i+a j))*avg v b≤32*(1089*k):=by
   rw [← mul_avg]
   apply avg_le
   intro u w huw
   rw [← Nat.mul_add,Nat.mul_assoc 272]
   exact hp i j hij u w huw
 have hfinal:avg v a*(272*h*avg v b)≤32*(32*(1089*k)):=by
   rw [← avg_mul]
   apply avg_le
   intro i j hij
   rw [← Nat.add_mul]
   rw [show (a i+a j)*(272*h*avg v b)=272*(h*(a i+a j))*avg v b by ac_rfl]
   exact hp' i j hij
 rw [show avg v a*(272*h*avg v b)=272*(h*avg v a*avg v b) by ac_rfl] at hfinal
 omega
open Classical
noncomputable def mass:{n:Nat}→ Word n→(Word n→ Prop)→ Nat
 | 0,_,A=>if A () then 1 else 0
 | n+1,v,A=>avg v.1 (fun i=>mass (n:=n) v.2 (fun x=>A (i,x)))
set_option maxHeartbeats 800000 in
lemma y143 {n:Nat} (v:Word n) (A B:Word n→ Prop) (r:Nat)
   (hp: ∀ x y,A x→ B y→ r≤ agree x y):
   (1088^n*17^r)*mass v A*mass v B≤(1089*4096)^n*16^r:=by
 induction n generalizing r with
 | zero=>
   by_cases ha:A ()
   · by_cases hb:B ()
     · have hr:=hp () () ha hb
       have he:r=0:=Nat.eq_zero_of_le_zero hr
       simp [mass,ha,hb,he]
     · simp [mass,hb]
   · simp [mass,ha]
 | succ n ih=>
   let a (i:Letter):=mass (n:=n) v.2 (fun x=>A (i,x))
   let b (i:Letter):=mass (n:=n) v.2 (fun x=>B (i,x))
   have off (i j:Letter) (hij:i≠ j):
       (1088^n*17^r)*a i*b j≤(1089*4096)^n*16^r:=by
     apply ih v.2 (fun x=>A (i,x)) (fun y=>B (j,y)) r
     intro x y hx hy
     have hh:=hp (i,x) (j,y) hx hy
     change r≤ same i j+agree x y at hh
     simpa [same,hij] using hh
   have all (i j:Letter):
       16*((1088^n*17^r)*a i*b j)≤17*((1089*4096)^n*16^r):=by
     cases r with
     | zero=>
       have ht:(1088^n*17^0)*a i*b j≤(1089*4096)^n*16^0:=
         ih v.2 (fun x=>A (i,x)) (fun y=>B (j,y)) 0 (fun _ _ _ _=>Nat.zero_le _)
       omega
     | succ r=>
       have ht:(1088^n*17^r)*a i*b j≤(1089*4096)^n*16^r:=by
         apply ih v.2 (fun x=>A (i,x)) (fun y=>B (j,y)) r
         intro x y hx hy
         have hh:=hp (i,x) (j,y) hx hy
         have hs:same i j≤1:=by unfold same; split<;> omega
         change r+1≤ same i j+agree x y at hh
         omega
       rw [Nat.pow_succ,Nat.pow_succ 16]
       have hl:=Nat.mul_le_mul_left (16*17) ht
       calc
         _=(16*17)*((1088^n*17^r)*a i*b j):=by ring
         _≤_:=hl
         _=_:=by ring
   have hh:=z8 a b v.1 off all
   change (1088^(n+1)*17^r)*avg v.1 a*avg v.1 b≤(1089*4096)^(n+1)*16^r
   rw [Nat.pow_succ,Nat.pow_succ (1089*4096)]
   calc
     _=1088*((1088^n*17^r)*avg v.1 a*avg v.1 b):=by ac_rfl
     _≤_:=hh
     _=_:=by ac_rfl
end E8.Tern
end

-- TernaryBounds
section
namespace E8.Tern
open Classical Finset
instance wordFintype (n:ℕ):Fintype (Word n):=by
 induction n with
 | zero=>exact inferInstanceAs (Fintype Unit)
 | succ n ih=>exact inferInstanceAs (Fintype (Letter× Word n))
lemma z10 (n:ℕ):Fintype.card (Word n)=3^n:=by
 induction n with
 | zero=>
   change Fintype.card Unit=3^0
   simp
 | succ n ih=>
   change Fintype.card (Letter× Word n)=_
   rw [Fintype.card_prod,ih,pow_succ']
   simp [Letter]
lemma z11 {n:ℕ} (f:Word (n+1)→ℕ):
   (∑ x,f x)= ∑ i:Letter, ∑ y:Word n,f (i,y):=by
 exact Fintype.sum_prod_type (fun x:Letter× Word n=>f x)
lemma z12 (c:Letter) (f:Letter→ℕ):
   (∑ i,f i)=f c+f (c+1)+f (c+2):=by
 rw [Fin.sum_univ_three]
 fin_cases c
 · change f 0+f 1+f 2=f 0+f 1+f 2; rfl
 · change f 0+f 1+f 2=f 1+f 2+f 0; omega
 · change f 0+f 1+f 2=f 2+f 0+f 1; omega
lemma z13 {n:ℕ} (x y:Word n):agree x y≤ n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [agree_cons]
   have h:=ih x.2 y.2
   have hh:same x.1 y.1≤1:=by unfold same; split<;> omega
   omega
def wt (n k:ℕ):ℕ:=2^k*31^(n-k)
lemma wt_cons {n:ℕ} (v:Word (n+1)) (i:Letter) (x:Word n):
   wt (n+1) (agree (n:=n+1) v (i,x))=
   (if v.1=i then 2 else 31)*wt n (agree v.2 x):=by
 change wt (n+1) (same v.1 i+agree v.2 x)=_
 have hx:=z13 v.2 x
 unfold wt same
 split
 · rw [show n+1 - (1+agree v.2 x)=n - agree v.2 x by omega,pow_add]
   ring
 · rw [zero_add,show n+1-agree v.2 x=n-agree v.2 x+1 by omega,pow_succ]
   ring
lemma z14 {n:ℕ} (v:Word n) (A:Word n→ Prop):
   mass v A= ∑ x,if A x then wt n (agree v x) else 0:=by
 induction n with
 | zero=>
   change (if A () then 1 else 0)= ∑ x:Unit,if A x then wt 0 (agree v x) else 0
   simp [wt,agree]
 | succ n ih=>
   rw [z11]
   let f:Letter→ℕ:=fun i=>mass (n:=n) v.2 (fun x=>A (i,x))
   change avg v.1 f=_
   have hd: ∀ i:Letter,i≠ i+1∧i≠ i+2:=by decide
   calc
     _= ∑ i:Letter,(if v.1=i then 2 else 31)*f i:=by
       rw [z12 v.1,y139]
       simp [ (hd v.1).1,(hd v.1).2]
       ring
     _=_:=by
       apply Finset.sum_congr rfl
       intro i _
       dsimp only [f]
       rw [ih,Finset.mul_sum]
       apply Finset.sum_congr rfl
       intro x _
       rw [wt_cons,mul_ite,mul_zero]
lemma z15 {n:ℕ} (v:Word (n+1)) (f:ℕ→ℕ):
   (∑ x,f (agree v x))=
   (∑ x:Word n,f (1+agree v.2 x))+2* ∑ x:Word n,f (agree v.2 x):=by
 rw [z11,z12 v.1]
 have hd: ∀ i:Letter,i≠ i+1∧i≠ i+2:=by decide
 have ha (i:Letter) (x:Word n):
     agree (n:=n+1) v (i,x)=same v.1 i+agree v.2 x:=rfl
 simp [ha,same,(hd v.1).1,(hd v.1).2]
 omega
lemma z16 {n:ℕ} (v:Word n) (k:ℕ):
   (∑ x,if agree v x=k then (1:ℕ) else 0)=n.choose k*2^(n-k):=by
 induction n generalizing k with
 | zero=>
   change (∑ x:Unit,if agree v x=k then (1:ℕ) else 0)=_
   cases k<;> simp [agree,Nat.choose]
 | succ n ih=>
   rw [z15 v (fun j=>if j=k then 1 else 0)]
   cases k with
   | zero=>
     simp only [Nat.one_add,Nat.succ_ne_zero, ↓reduceIte,Finset.sum_const_zero,zero_add]
     rw [ih]
     simp [pow_succ']
   | succ k=>
     simp only [Nat.one_add,Nat.succ.injEq]
     rw [ih,ih,Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub]
     by_cases hk:n< k+1
     · rw [Nat.choose_eq_zero_of_lt hk]
       simp
     · rw [show n-k=(n-(k+1))+1 by omega,pow_succ]
       ring
lemma z17 {n:ℕ} (v:Word n) (f:ℕ→ℕ):
   (∑ x,f (agree v x))=
     ∑ i∈ range (n+1),n.choose i*2^(n-i)*f i:=by
 calc
   _= ∑ x, ∑ i∈ range (n+1),(if agree v x=i then 1 else 0)*f i:=by
     apply Finset.sum_congr rfl
     intro x _
     simp [ite_mul,Nat.lt_succ_of_le (z13 v x)]
   _=_:=by
     rw [Finset.sum_comm]
     apply Finset.sum_congr rfl
     intro i _
     rw [← Finset.sum_mul,z16]
def degree (n k:ℕ):=
 ∑ i∈ range (n+1),n.choose i*2^(n-i)*(if i≤ k then 1 else 0)
noncomputable def y81 {n:ℕ} (v:Word n) (k:ℕ):Finset (Word n):=
 univ.filter (fun x=>agree v x≤ k)
lemma z18 {n:ℕ} (v:Word n) (k:ℕ):
   (y81 v k).card=degree n k:=by
 have h:=z17 v (fun i=>if i≤ k then 1 else 0)
 simpa [y81,degree] using h
lemma z19 {n i k:ℕ} (hi:i≤ k) (hin:i≤ n):
   n.choose i*2^(n-i)≤ degree n k:=by
 unfold degree
 have h:=Finset.single_le_sum (f:=fun j=>n.choose j*2^(n-j)*
     (if j≤ k then 1 else 0)) (fun _ _=>Nat.zero_le _)
   (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
 simpa [hi] using h
lemma z20 (n k:ℕ):2^n≤ degree n k:=by
 simpa using (z19 (Nat.zero_le k) (Nat.zero_le n))
def term (n i:ℕ):=n.choose i*2^i*62^(n-i)
lemma z21 {n i:ℕ} (hi:i< n):
   term n (i+1)*(31*(i+1))=term n i*(n-i):=by
 unfold term
 rw [show n-i=n-(i+1)+1 by omega,pow_succ 62,pow_succ 2]
 calc
   _=n.choose (i+1)*(i+1)*(2^i*(62^(n-(i+1))*62)):=by ring
   _=_:=by rw [Nat.choose_succ_right_eq,show n-i=n-(i+1)+1 by omega]; ring
lemma z22 {n i k:ℕ} (hn:n=32*k) (hi:i≤ n):
   term n i≤ term n k:=by
 rcases Nat.le_total i k with hlo | hhi
 · induction hlo using Nat.decreasingInduction with
   | self=>exact Nat.le_refl _
   | of_succ j hj ih=>
     have hjn:j< n:=by omega
     apply Nat.le_trans _ (ih (by omega))
     apply Nat.le_of_mul_le_mul_right _ (show 0<31*(j+1) by omega)
     rw [z21 hjn]
     exact Nat.mul_le_mul_left _ (by omega)
 · induction i,hhi using Nat.le_induction with
   | base=>exact Nat.le_refl _
   | succ j hj ih=>
     apply Nat.le_trans _ (ih (by omega))
     apply Nat.le_of_mul_le_mul_right _ (show 0<31*(j+1) by omega)
     rw [z21 (show j< n by omega)]
     exact Nat.mul_le_mul_left _ (by omega)
lemma z23 {n k:ℕ} (hn:n=32*k):
   64^n≤(n+1)*degree n k*wt n k:=by
 calc
   64^n=(2+62)^n:=rfl
   _= ∑ i∈ range (n+1),term n i:=by
     rw [add_pow]
     apply Finset.sum_congr rfl
     intro i _
     unfold term
     rw [Nat.cast_id]
     ring
   _≤ ∑ _∈ range (n+1),term n k:=
     Finset.sum_le_sum (fun _ hi=>z22 hn (Nat.le_of_lt_succ (mem_range.mp hi)))
   _=(n+1)*(n.choose k*2^(n-k))*wt n k:=by
     unfold term wt
     rw [sum_const,card_range,smul_eq_mul,show (62:ℕ)=2*31 by rfl,mul_pow]
     ring
   _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (z19 (Nat.le_refl _) (by omega)))
lemma z24 {n i k:ℕ} (hi:i≤ k) (hk:k≤ n):
   wt n k≤ wt n i:=by
 unfold wt
 calc
   _=2^i*2^(k-i)*31^(n-k):=by rw [← pow_add,Nat.add_sub_of_le hi]
   _≤2^i*31^(k-i)*31^(n-k):=
     Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
   _=_:=by rw [Nat.mul_assoc, ← pow_add,show k-i+(n-k)=n-i by omega]
lemma y101 {n k:ℕ} (v:Word n) (A:Finset (Word n)) (hk:k≤ n)
   (hA: ∀ x∈ A,Edge k v x):
   A.card*wt n k≤ mass v (fun x=>x∈ A):=by
 rw [z14]
 calc
   _= ∑ x:Word n,if x∈ A then wt n k else 0:=by simp
   _≤_:=by
     apply Finset.sum_le_sum
     intro x _
     by_cases hx:x∈ A
     · simpa [hx] using (z24 (hA x hx) hk)
     · simp [hx]
lemma y115 {n k:ℕ} (hn:n=32*k)
   (v:Word n) (A:Finset (Word n))
   (hA: ∀ x∈ A,Edge k v x)
   (hind: ∀ x∈ A, ∀ y∈ A,x≠ y→ ¬ Edge k x y):
   (1088^n*17^k)*A.card^2≤
     (1089^n*16^k)*((n+1)*degree n k)^2:=by
 have ha (x y:Word n) (hx:x∈ A) (hy:y∈ A):k≤ agree x y:=by
   by_cases h:x=y
   · subst y
     rw [z1]
     omega
   · have h':=hind x hx y hy h
     unfold Edge at h'
     omega
 have hu:=y143 v (fun x=>x∈ A) (fun x=>x∈ A) k ha
 have hl:=y101 v A (by omega) hA
 have hd:=z23 hn
 apply Nat.le_of_mul_le_mul_right _ (show 0<(wt n k)^2 by unfold wt; positivity)
 calc
   _=(1088^n*17^k)*(A.card*wt n k)*(A.card*wt n k):=by ring
   _≤_:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hl
   _≤_:=hu
   _=(1089^n*16^k)*(64^n)^2:=by rw [mul_pow,pow_right_comm 64 n 2]; ring
   _≤(1089^n*16^k)*((n+1)*degree n k*wt n k)^2:=
     Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
   _=_:=by ring
lemma z27 {n k:ℕ} (hn:n=32*k)
   (v:Word n) (A:Finset (Word n))
   (hA: ∀ x∈ A,Edge k v x)
   (hind: ∀ x∈ A, ∀ y∈ A,x≠ y→ ¬ Edge k x y):
   101^k*A.card≤100^k*((n+1)*degree n k):=by
 have hc:101^2*(1089^32*16)≤100^2*(1088^32*17):=by decide
 have h:=y115 hn v A hA hind
 subst n
 rw [pow_mul 1088,pow_mul 1089, ← mul_pow (1088^32), ← mul_pow (1089^32)] at h
 apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
 apply Nat.le_of_mul_le_mul_left _ (show 0<(1089^32*16)^k by positivity)
 calc
   _=(101^2*(1089^32*16))^k*A.card^2:=by
     rw [mul_pow (101^k),pow_right_comm 101 k 2,mul_pow (101^2)]
     ring
   _≤(100^2*(1088^32*17))^k*A.card^2:=
     Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)
   _=(100^2)^k*((1088^32*17)^k*A.card^2):=by rw [mul_pow,mul_assoc]
   _≤_:=Nat.mul_le_mul_left _ h
   _=_:=by
     rw [mul_pow (100^k),pow_right_comm 100 k 2]
     ring
lemma z28 (k:ℕ) (h:2000000≤ k):
   (32*k+1)*100100^k≤101000^k:=by
 let B (i:ℕ):=1000000+8000*i+16*i^2
 have hb (i:ℕ):B i*100100^i≤1000000*101000^i:=by
   induction i with
   | zero=>simp [B]
   | succ i ih=>
     have hp:B (i+1)*100100≤ B i*101000:=by
       dsimp only [B]
       nlinarith
     rw [pow_succ 100100,pow_succ 101000]
     calc
       _=B (i+1)*100100*100100^i:=by ring
       _≤_:=Nat.mul_le_mul_right _ hp
       _=B i*100100^i*101000:=by ring
       _≤_:=Nat.mul_le_mul_right _ ih
       _=_:=by ring
 have hl:1000000*(32*k+1)≤ B k:=by
   dsimp only [B]
   nlinarith [Nat.mul_le_mul_right k h]
 apply Nat.le_of_mul_le_mul_left _ (show 0<1000000 by decide)
 rw [← mul_assoc]
 exact (Nat.mul_le_mul_right _ hl).trans (hb k)
lemma z29 {n k:ℕ} (hn:n=32*k) (hk:2000000≤ k)
   (v:Word n) (A:Finset (Word n))
   (hA: ∀ x∈ A,Edge k v x)
   (hind: ∀ x∈ A, ∀ y∈ A,x≠ y→ ¬ Edge k x y):
   1001^k*A.card≤1000^k*degree n k:=by
 have hp:=z27 hn v A hA hind
 have hm:=z28 k hk
 apply Nat.le_of_mul_le_mul_left _ (show 0<101^k by positivity)
 calc
   _=1001^k*(101^k*A.card):=by ring
   _≤_:=Nat.mul_le_mul_left _ hp
   _=(n+1)*100100^k*degree n k:=by
     rw [show (100100:ℕ)=1001*100 by rfl,mul_pow]
     ring
   _≤101000^k*degree n k:=Nat.mul_le_mul_right _ (by simpa only [hn] using hm)
   _=_:=by rw [show (101000:ℕ)=101*1000 by rfl,mul_pow]; ring
noncomputable def tips {n:ℕ} (v:Word n) (k:ℕ):Finset (Word n):=
 univ.filter (fun x=>n≤ agree v x+5*k)
@[simp] theorem z30 {n k:ℕ} {v x:Word n}:
   x∈ y81 v k↔ Edge k v x:=by simp [y81,Edge]
@[simp] theorem z31 {n k:ℕ} {v x:Word n}:
   x∈ tips v k↔ Tip k v x:=by simp [tips,Tip]
lemma z32 {n:ℕ} (v:Word n):
   (∑ x,16^(agree v x))=18^n:=by
 induction n with
 | zero=>
   change (∑ x:Unit,16^(agree v x))=_
   simp [agree]
 | succ n ih=>
   rw [z15 v (fun j=>16^j)]
   simp only [pow_add,pow_one, ← Finset.mul_sum,ih]
   ring
lemma z33 {n k:ℕ} (hn:n=32*k) (v:Word n):
   1001^k*(tips v k).card≤1000^k*degree n k:=by
 have hw:(tips v k).card*16^(27*k)≤18^n:=by
   calc
     _= ∑ x:Word n,if x∈ tips v k then 16^(27*k) else 0:=by simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
     _≤ ∑ x,16^agree v x:=by
       apply Finset.sum_le_sum
       intro x _
       split
       next h=>
         have hm:=z31.mp h
         unfold Tip at hm
         exact Nat.pow_le_pow_right (by decide) (by omega)
       next=>exact Nat.zero_le _
     _=_:=z32 v
 have hc:1001*18^32≤1000*2^32*16^27:=by decide
 apply Nat.le_of_mul_le_mul_right _ (show 0<16^(27*k) by positivity)
 calc
   _=1001^k*((tips v k).card*16^(27*k)):=by ring
   _≤_:=Nat.mul_le_mul_left _ hw
   _=(1001*18^32)^k:=by rw [hn,pow_mul 18,mul_pow]
   _≤(1000*2^32*16^27)^k:=Nat.pow_le_pow_left hc _
   _=(1000^k*2^n)*16^(27*k):=by rw [hn,pow_mul 2,pow_mul 16,mul_pow,mul_pow]
   _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (z20 _ _))
end E8.Tern
end

-- Mixed
section
namespace E8.Mixed
open Classical
variable {α β γ:Type}
def total:List α→(α→ Nat)→ Nat
 | [],_=>0
 | x::xs,f=>f x+total xs f
@[simp] theorem total_nil (f:α→ Nat):total [] f=0:=rfl
@[simp] theorem total_cons (x:α) (xs:List α) (f:α→ Nat):
   total (x::xs) f=f x+total xs f:=rfl
lemma mono (xs:List α) {f g:α→ Nat} (h: ∀ i∈ xs,f i≤ g i):
   total xs f≤ total xs g:=by
 induction xs with
 | nil=>exact Nat.le_refl _
 | cons i xs ih=>
   exact Nat.add_le_add (h i (by simp))
     (ih fun j hj=>h j (List.mem_cons_of_mem _ hj))
lemma congr (xs:List α) {f g:α→ Nat} (h: ∀ i∈ xs,f i=g i):
   total xs f=total xs g:=
 Nat.le_antisymm (mono xs fun i hi=>Nat.le_of_eq (h i hi)) (mono xs fun i hi=>Nat.le_of_eq (h i hi).symm)
lemma y77 (xs:List α) (f:α→ Nat) {i:α} (hi:i∈ xs):
   f i≤ total xs f:=by
 induction xs with
 | nil=>simp at hi
 | cons j ys ih=>
   rcases List.mem_cons.mp hi with rfl | hj
   · exact Nat.le_add_right _ _
   · exact Nat.le_trans (ih hj) (Nat.le_add_left _ _)
lemma const (xs:List α) (n:Nat):
   total xs (fun _=>n)=xs.length*n:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>simp [ih,Nat.add_mul,Nat.add_comm]
lemma z34 (xs:List α) (f g:α→ Nat):
   total xs (fun i=>f i+g i)=total xs f+total xs g:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>
   simp only [total_cons,ih]
   omega
lemma z35 (xs:List α) (a:Nat) (f:α→ Nat):
   a*total xs f=total xs (fun i=>a*f i):=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp [Nat.mul_add,ih]
lemma z36 (xs:List α) (f:α→ Nat) (a:Nat):
   total xs f*a=total xs (fun i=>f i*a):=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp [Nat.add_mul,ih]
lemma swap (xs:List α) (ys:List β) (f:α→β→ Nat):
   total xs (fun x=>total ys (f x))=
   total ys (fun y=>total xs (fun x=>f x y)):=by
 induction xs with
 | nil=>simp [const]
 | cons x xs ih=>simp only [total_cons,ih,z34]
lemma y121 (xs:List α) (ys:List β) (f:α→ Nat) (g:β→ Nat):
   total xs f*total ys g=total xs (fun x=>total ys (fun y=>f x*g y)):=by
 rw [z36]
 exact congr xs fun i _=>z35 ys (f i) g
lemma z37 (xs:List α) (ys:List β) (zs:List γ)
   (f:α→β→γ→ Nat):
   total xs (fun x=>total ys (fun y=>total zs (f x y)))=
   total zs (fun z=>total xs (fun x=>total ys (fun y=>f x y z))):=by
 calc
   _=total xs (fun x=>total zs (fun z=>total ys (fun y=>f x y z))):=
     congr xs fun x _=>swap ys zs (f x)
   _=_:=swap xs zs (fun x z=>total ys (fun y=>f x y z))
noncomputable def bit (p:Prop):Nat:=if p then 1 else 0
noncomputable def count (xs:List α) (p:α→ Prop):Nat:=
 total xs (fun i=>bit (p i))
@[simp] theorem z38 {p:Prop} (hp:p):bit p=1:=by simp [bit,hp]
@[simp] theorem z39 {p:Prop} (hp: ¬p):bit p=0:=by simp [bit,hp]
lemma y138 (p q:Prop):bit (p∧q)=bit p*bit q:=by
 by_cases hp:p<;> simp [hp,bit]
lemma z40 (xs:List α) (p:α→ Prop):
   bit (∃ i∈ xs,p i)≤ count xs p:=by
 by_cases h: ∃ i∈ xs,p i
 · rw [z38 h]
   obtain ⟨i,hi,hpi⟩:=h
   simpa only [z38 hpi,count] using y77 xs (fun x=>bit (p x)) hi
 · rw [z39 h]
   exact Nat.zero_le _
lemma z41 (vertices:List α) (left:List β) (right:List γ)
   (p:α→β→ Prop) (q:α→γ→ Prop):
   total left (fun y=>count right (fun z=>
     ∃ x∈ vertices,p x y∧q x z))≤
   total vertices (fun x=>count left (p x)*count right (q x)):=by
 calc
   _≤ total left (fun y=>total right (fun z=>
         count vertices (fun x=>p x y∧q x z))):=
     mono left fun y _=>mono right fun z _=>z40 vertices _
   _=total vertices (fun x=>total left (fun y=>
         total right (fun z=>bit (p x y∧q x z)))):=
     z37 left right vertices (fun y z x=>bit (p x y∧q x z))
   _=_:=by
     apply congr vertices
     intro x _
     simp only [count,y121,y138]
def levels:Nat→ List Nat
 | 0=>[]
 | t+1=>2^t::levels t
@[simp] theorem z42 (t:Nat):(levels t).length=t:=by
 induction t with
 | zero=>rfl
 | succ t ih=>simp [levels,ih]
def y14 (a u:Nat):Prop:=u≤ a∧a<2*u
lemma z43 {a t:Nat} (ha:0< a) (ht:a<2^t):
   ∃ u∈ levels t,y14 a u:=by
 induction t with
 | zero=>simp at ht; omega
 | succ t ih=>
   rw [levels]
   by_cases h:a<2^t
   · obtain ⟨u,hu,h'⟩:=ih h
     exact ⟨u,List.mem_cons_of_mem _ hu,h'⟩
   · rw [Nat.pow_succ,Nat.mul_comm] at ht
     exact ⟨2^t,by simp,Nat.le_of_not_lt h,ht⟩
lemma z44 {a t:Nat} (ht:a<2^t):
   a≤ total (levels t) (fun u=>2*u*bit (y14 a u)):=by
 by_cases ha:a=0
 · exact ha ▸ Nat.zero_le _
 obtain ⟨u,hu,h⟩:=z43 (Nat.pos_of_ne_zero ha) ht
 apply Nat.le_trans _ (y77 _ _ hu)
 simp only [z38 h,Nat.mul_one]
 exact Nat.le_of_lt h.2
noncomputable def rectangle (xs:List α) (a b:α→ Nat) (u v:Nat):Nat:=
 count xs (fun x=>y14 (a x) u∧y14 (b x) v)
lemma z45 (xs:List α) (a b:α→ Nat) (t:Nat)
   (ha: ∀ x∈ xs,a x<2^t) (hb: ∀ x∈ xs,b x<2^t):
   total xs (fun x=>a x*b x)≤
   total (levels t) (fun u=>total (levels t) (fun v=>
     4*u*v*rectangle xs a b u v)):=by
 have he (x:α) (hx:x∈ xs):
     a x*b x≤ total (levels t) (fun u=>total (levels t) (fun v=>
     4*u*v*bit (y14 (a x) u∧y14 (b x) v))):=by
   refine Nat.le_trans (Nat.mul_le_mul (z44 (ha x hx)) (z44 (hb x hx))) ?_
   rw [y121]
   apply mono
   intro u _
   apply mono
   intro v _
   rw [y138]
   apply Nat.le_of_eq
   change _=(2*2)*u*v*_
   ac_rfl
 calc
   _≤ total xs (fun x=>total (levels t) (fun u=>total (levels t) (fun v=>
     4*u*v*bit (y14 (a x) u∧y14 (b x) v)))):=mono xs he
   _=total (levels t) (fun u=>total (levels t) (fun v=>total xs (fun x=>
     4*u*v*bit (y14 (a x) u∧y14 (b x) v)))):=
     (z37 (levels t) (levels t) xs (fun u v x=>
       4*u*v*bit (y14 (a x) u∧y14 (b x) v))).symm
   _=_:=by simp only [rectangle,count,z35]
lemma z46 (vertices:List α) (left:List β) (right:List γ)
   (p:α→β→ Prop) (q:α→γ→ Prop) (t B:Nat)
   (ha: ∀ x∈ vertices,count left (p x)<2^t)
   (hb: ∀ x∈ vertices,count right (q x)<2^t)
   (hrect: ∀ u∈ levels t, ∀ v∈ levels t,
     4*u*v*rectangle vertices
       (fun x=>count left (p x)) (fun x=>count right (q x)) u v≤ B):
   total left (fun y=>count right (fun z=>
     ∃ x∈ vertices,p x y∧q x z))≤ t*(t*B):=by
 apply Nat.le_trans (z41 vertices left right p q)
 apply Nat.le_trans (z45 vertices _ _ t ha hb)
 have he:total (levels t) (fun _=>total (levels t) (fun _=>B))=t*(t*B):=
   by simp only [const,z42]
 rw [← he]
 exact mono _ fun u hu=>mono _ fun v hv=>hrect u hu v hv
lemma z47 (a b:Nat):a*b+a*b≤ a*a+b*b:=by
 rcases Nat.le_total a b with h | h
 · have h₁:=Nat.mul_le_mul_left (b-a) h
   rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at h₁
   have h₂:=Nat.mul_le_mul_left a h
   have h₃:=Nat.mul_le_mul_right b h
   omega
 · have h₁:=Nat.mul_le_mul_left (a-b) h
   rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm b a] at h₁
   have h₂:=Nat.mul_le_mul_left a h
   have h₃:=Nat.mul_le_mul_right b h
   omega
lemma cauchy (xs:List α) (f:α→ Nat):
   total xs f*total xs f≤ xs.length*total xs (fun x=>f x*f x):=by
 have h:total xs (fun x=>total xs (fun y=>f x*f y+f x*f y))≤
          total xs (fun x=>total xs (fun y=>f x*f x+f y*f y)):=
   mono xs fun x _=>mono xs fun y _=>z47 _ _
 simp only [z34,const, ← z35, ← z36] at h
 omega
lemma z48 (xs:List α) (i:α) (hn:xs.Nodup):
   count xs (fun j=>i=j)≤1:=by
 induction xs with
 | nil=>exact Nat.zero_le _
 | cons j ys ih=>
   obtain ⟨hj,hy⟩:=List.nodup_cons.mp hn
   by_cases h:i=j
   · subst j
     have hz:total ys (fun y=>bit (i=y))=0:=by
       calc
         _=total ys (fun _=>0):=by
           apply congr
           intro y hmem
           exact z39 fun he=>hj (he.symm ▸ hmem)
         _=0:=by simp [const]
     rw [count,total_cons,hz,z38 (Eq.refl i)]

   · simp only [count,total_cons,z39 h,Nat.zero_add]
     exact ih hy
noncomputable def rowSize (cols:List β) (p:α→β→ Prop) (i:α):Nat:=
 count cols (p i)
def y74 (rows:List α) (cols:List β) (p:α→β→ Prop) (C:Nat):Prop:=
 ∀ i∈ rows, ∀ j∈ rows,i≠ j→ count cols (fun x=>p i x∧p j x)≤ C
lemma z49 (rows:List α) (cols:List β) (p:α→β→ Prop):
   total cols (fun x=>count rows (fun i=>p i x))=
   total rows (rowSize cols p):=
 swap cols rows (fun x i=>bit (p i x))
lemma z50 (rows:List α) (cols:List β) (p:α→β→ Prop)
   (C:Nat) (hn:rows.Nodup) (hc:y74 rows cols p C):
   total cols (fun x=>count rows (fun i=>p i x)*count rows (fun i=>p i x))≤
   total rows (rowSize cols p)+rows.length*(rows.length*C):=by
 have hstep (i:α) (hi:i∈ rows):
     total rows (fun j=>count cols (fun x=>p i x∧p j x))≤
     rowSize cols p i+rows.length*C:=by
   calc
     _≤ total rows (fun j=>bit (i=j)*rowSize cols p i+C):=by
       apply mono
       intro j hj
       by_cases he:i=j
       · subst j
         simp [bit,rowSize,count]
       · rw [z39 he,Nat.zero_mul,Nat.zero_add]
         exact hc i hi j hj he
     _=count rows (fun j=>i=j)*rowSize cols p i+rows.length*C:=by
       rw [z34,const,count,z36]
     _≤_:=Nat.add_le_add_right
       (by simpa only [Nat.one_mul] using
         Nat.mul_le_mul_right (rowSize cols p i) (z48 rows i hn)) _
 calc
   _=total rows (fun i=>total rows (fun j=>
       count cols (fun x=>p i x∧p j x))):=by
     simp only [count,y121,y138]
     exact (z37 rows rows cols (fun i j x=>bit (p i x)*bit (p j x))).symm
   _≤ total rows (fun i=>rowSize cols p i+rows.length*C):=mono rows hstep
   _=_:=by rw [z34,const]
lemma z51 {L C k t M:Nat}
   (ht:2*L*C≤ t*t) (hk:k*t≤ M)
   (hm:M*M≤ L*(M+k*(k*C))):M≤2*L:=by
 have hc:2*(L*(k*(k*C)))≤ M*M:=by
   calc
     _=(k*k)*(2*L*C):=by ac_rfl
     _≤(k*k)*(t*t):=Nat.mul_le_mul_left _ ht
     _=(k*t)*(k*t):=by ac_rfl
     _≤ M*M:=Nat.mul_le_mul hk hk
 have hquad:M*M≤(2*L)*M:=by
   rw [Nat.mul_add] at hm
   rw [Nat.mul_assoc]
   omega
 by_cases h:M=0
 · omega
 exact Nat.le_of_mul_le_mul_right hquad (Nat.pos_of_ne_zero h)
lemma z52 (rows:List α) (cols:List β) (p:α→β→ Prop)
   (C t:Nat) (hn:rows.Nodup) (hc:y74 rows cols p C)
   (ht:2*cols.length*C≤ t*t)
   (hl: ∀ i∈ rows,t≤ rowSize cols p i):
   total rows (rowSize cols p)≤2*cols.length:=by
 have hk:rows.length*t≤ total rows (rowSize cols p):=by
   rw [← const]
   exact mono rows hl
 apply z51 ht hk
 have h:=cauchy cols (fun x=>count rows (fun i=>p i x))
 rw [z49] at h
 exact Nat.le_trans h (Nat.mul_le_mul_left _ (z50 rows cols p C hn hc))
def above (rows:List α) (f:α→ Nat) (t:Nat):List α:=
 rows.filter (fun i=>decide (t≤ f i))
lemma z53 {rows:List α} {f:α→ Nat} {t:Nat} {i:α}:
   i∈ above rows f t↔ i∈ rows∧t≤ f i:=by
 simp [above]
lemma z54 (rows:List α) (f:α→ Nat) (t:Nat) (g:α→ Nat):
   total rows (fun i=>bit (t≤ f i)*g i)=total (above rows f t) g:=by
 induction rows with
 | nil=>rfl
 | cons i rows ih=>
   rw [total_cons,ih]
   by_cases h:t≤ f i<;> simp [h,above,bit]
lemma z55 (rows:List α) (f:α→ Nat) (t:Nat):
   count rows (fun i=>t≤ f i)=(above rows f t).length:=by
 simpa only [count,Nat.mul_one,const] using z54 rows f t (fun _=>1)
lemma z56 (rows:List α) (cols:List β) (p:α→β→ Prop)
   (C t:Nat) (hn:rows.Nodup) (hc:y74 rows cols p C)
   (ht:2*cols.length*C≤ t*t):
   total (above rows (rowSize cols p) t) (rowSize cols p)≤2*cols.length:=by
 apply z52 _ _ p C t (List.filter_sublist.nodup hn) _ ht
 · exact fun _ hi=>(z53.mp hi).2
 · exact fun i hi j hj=>hc i (z53.mp hi).1 j (z53.mp hj).1
lemma z57 (rows:List α) (cols:List β) (p:α→β→ Prop)
   (C t:Nat) (hn:rows.Nodup) (hc:y74 rows cols p C)
   (ht:2*cols.length*C≤ t*t):
   count rows (fun i=>t≤ rowSize cols p i)*t≤2*cols.length:=by
 rw [z55, ← const]
 exact Nat.le_trans (mono _ (fun _ hi=>(z53.mp hi).2))
   (z56 rows cols p C t hn hc ht)
noncomputable def trunc (m z:Nat):Nat:=
 bit (2≤ z)*(min m z*min m z)
lemma z58 (m z:Nat):
   trunc (m+1) z≤ trunc m z+2*(m+1)*bit (m+1≤ z):=by
 by_cases h:m+1≤ z
 · by_cases hz:2≤ z
   · simp only [trunc,z38 h,z38 hz,Nat.one_mul,Nat.mul_one,
       Nat.min_eq_left h,Nat.min_eq_left (show m≤ z by omega)]
     rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
     omega
   · simp [trunc,bit,hz]
 · have h₁:z≤ m:=by omega
   have h₂:z≤ m+1:=by omega
   simp [trunc,Nat.min_eq_right h₁,Nat.min_eq_right h₂]
lemma z59 (rows:List α) (f:α→ Nat) (m S P t:Nat)
   (hs:count rows (fun i=>2≤ f i)≤ S)
   (hp: ∀ x:Nat,m< x→ count rows (fun i=>x≤ f i)*x≤ P):
   total rows (fun i=>trunc t (f i))≤ S*(m*m)+2*t*P:=by
 have start (u:Nat) (hu:u≤ m):
     total rows (fun i=>trunc u (f i))≤ S*(m*m)+2*u*P:=by
   calc
     _≤ total rows (fun i=>bit (2≤ f i)*(m*m)):=by
       apply mono
       intro i _
       have hh:min u (f i)≤ m:=by omega
       exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh)
     _=count rows (fun i=>2≤ f i)*(m*m):=by rw [count,z36]
     _≤ S*(m*m):=Nat.mul_le_mul_right _ hs
     _≤_:=Nat.le_add_right _ _
 induction t with
 | zero=>exact start _ (Nat.zero_le _)
 | succ t ih=>
   by_cases h:t+1≤ m
   · exact start _ h
   · have htail:=Nat.mul_le_mul_left 2 (hp (t+1) (by omega))
     calc
       _≤ total rows (fun i=>trunc t (f i)+
           2*(t+1)*bit (t+1≤ f i)):=mono rows fun i _=>z58 t (f i)
       _=total rows (fun i=>trunc t (f i))+
           2*(count rows (fun i=>t+1≤ f i)*(t+1)):=by
         rw [z34, ← z35,count,Nat.mul_assoc]
         congr 2
         exact Nat.mul_comm _ _
       _≤ S*(m*m)+2*t*P+2*P:=Nat.add_le_add ih htail
       _=_:=by rw [Nat.mul_add 2 t 1,Nat.add_mul,Nat.mul_one,Nat.add_assoc]
lemma z60 (rows:List α) (cols:List β) (p:α→β→ Prop)
   (C t m S P Z:Nat) (hn:rows.Nodup) (hc:y74 rows cols p C)
   (ht:2*cols.length*C≤ t*t)
   (hs:count rows (fun i=>2≤ rowSize cols p i)≤ S)
   (hp: ∀ x:Nat,m< x→ count rows (fun i=>x≤ rowSize cols p i)*x≤ P)
   (hz: ∀ i∈ rows,rowSize cols p i≤ Z):
   total rows (fun i=>bit (2≤ rowSize cols p i)*
     (rowSize cols p i*rowSize cols p i))≤
   S*(m*m)+2*t*P+2*cols.length*Z:=by
 let f:=rowSize cols p
 have one (i:α) (hi:i∈ rows):
     bit (2≤ f i)*(f i*f i)≤
     trunc t (f i)+bit (t≤ f i)*(f i*Z):=by
   by_cases h:t≤ f i
   · rw [z38 h,Nat.one_mul]
     by_cases hh:2≤ f i
     · rw [z38 hh,Nat.one_mul]
       exact Nat.le_trans (Nat.mul_le_mul_left _ (hz i hi)) (Nat.le_add_left _ _)
     · rw [z39 hh,Nat.zero_mul]
       exact Nat.zero_le _
   · have ht':f i≤ t:=by omega
     simp only [trunc,Nat.min_eq_right ht',z39 h,Nat.zero_mul,Nat.add_zero,
       Nat.le_refl]
 apply Nat.le_trans (mono rows one)
 rw [z34,z54, ← z36]
 exact Nat.add_le_add (z59 rows f m S P t hs hp)
   (Nat.mul_le_mul_right Z (z56 rows cols p C t hn hc ht))
lemma z61 (cols:List β) (p:β→ Prop) {y z:β}
   (hy:y∈ cols) (hz:z∈ cols) (hyz:y≠ z) (hpy:p y) (hpz:p z):
   2≤ count cols p:=by
 induction cols with
 | nil=>simp at hy
 | cons x cols ih=>
   rw [count,total_cons]
   rcases List.mem_cons.mp hy with hy' | hyt<;>
     rcases List.mem_cons.mp hz with hz' | hzt
   · exact False.elim (hyz (hy'.trans hz'.symm))
   · subst x
     have hh:=y77 cols (fun i=>bit (p i)) hzt
     rw [z38 hpz] at hh
     rw [z38 hpy]
     omega
   · subst x
     have hh:=y77 cols (fun i=>bit (p i)) hyt
     rw [z38 hpy] at hh
     rw [z38 hpz]
     omega
   · exact Nat.le_trans (ih hyt hzt) (Nat.le_add_left _ _)
lemma z62 (rows:List α) (cols:List β) (p:α→β→ Prop):
   total cols (fun y=>count cols (fun z=>
       y≠ z∧ ∃ i∈ rows,p i y∧p i z))≤
   total rows (fun i=>bit (2≤ rowSize cols p i)*
     (rowSize cols p i*rowSize cols p i)):=by
 have one (y:β) (hy:y∈ cols) (z:β) (hz:z∈ cols):
     bit (y≠ z∧ ∃ i∈ rows,p i y∧p i z)≤
     total rows (fun i=>bit (2≤ rowSize cols p i)*
       (bit (p i y)*bit (p i z))):=by
   by_cases h:y≠ z∧ ∃ i∈ rows,p i y∧p i z
   · rw [z38 h]
     obtain ⟨hne,i,hi,hiy,hiz⟩:=h
     have hcount:2≤ rowSize cols p i:=z61 cols (p i) hy hz hne hiy hiz
     apply Nat.le_trans _ (y77 _ _ hi)
     rw [z38 hcount,z38 hiy,z38 hiz]

   · rw [z39 h]
     exact Nat.zero_le _
 calc
   _≤ total cols (fun y=>total cols (fun z=>total rows (fun i=>
         bit (2≤ rowSize cols p i)*(bit (p i y)*bit (p i z))))):=
     mono cols fun y hy=>mono cols fun z hz=>one y hy z hz
   _=total rows (fun i=>total cols (fun y=>total cols (fun z=>
         bit (2≤ rowSize cols p i)*(bit (p i y)*bit (p i z))))):=
     z37 cols cols rows (fun y z i=>
       bit (2≤ rowSize cols p i)*(bit (p i y)*bit (p i z)))
   _=_:=by
     apply congr
     intro i _
     unfold rowSize count
     rw [y121,z35]
     exact congr _ fun y _=>(z35 cols _ _).symm
lemma z63 (rows:List α) (cols:List β) (p:α→β→ Prop)
   (C t m S P Z:Nat) (hn:rows.Nodup) (hc:y74 rows cols p C)
   (ht:2*cols.length*C≤ t*t)
   (hs:count rows (fun i=>2≤ rowSize cols p i)≤ S)
   (hp: ∀ x:Nat,m< x→ count rows (fun i=>x≤ rowSize cols p i)*x≤ P)
   (hz: ∀ i∈ rows,rowSize cols p i≤ Z):
   total cols (fun y=>count cols (fun z=>
       y≠ z∧ ∃ i∈ rows,p i y∧p i z))≤
   S*(m*m)+2*t*P+2*cols.length*Z:=
 Nat.le_trans (z62 rows cols p)
   (z60 rows cols p C t m S P Z hn hc ht hs hp hz)
structure Scales where
 M:Nat
 N:Nat
 C:Nat
 L:Nat
 D:Nat
 g:Nat
 H:Nat
 U:Nat
 V:Nat
 Q:Nat
 r:Nat
 Mpos:0< M
 cut:U*V≤ H
structure Side (s:Scales) (u X:Nat):Prop where
 basic:u*X≤ s.L*s.D
 cap:u≤ s.r*s.D
 intermediate:s.V< u→ u*X≤ s.Q*s.L
 high:s.U< u→ u*X≤4*s.L
structure Rect (s:Scales) (X Y I:Nat):Prop where
 capX:I≤ s.r*X
 capY:I≤ s.r*Y
 tail:s.M*I≤ s.C*(s.N*X*Y+s.M*s.g*min s.L (X+Y))
def budget (s:Scales):Nat:=
 4*(s.C*(s.N*(s.L*s.D)*(s.L*s.D)+
           s.M*s.g*(s.H*s.L+8*s.L*(s.r*s.D)))+
      s.M*s.r*s.U*(s.Q*s.L))
lemma y130 (s:Scales) {u v X Y I:Nat}
   (hu:Side s u X) (hv:Side s v Y) (hr:Rect s X Y I):
   s.M*(4*u*v*I)≤ budget s:=by
 unfold budget
 rw [show s.M*(4*u*v*I)=4*(u*v*(s.M*I)) by ac_rfl]
 apply Nat.mul_le_mul_left
 have main (h:u*v*min s.L (X+Y)≤ s.H*s.L+8*s.L*(s.r*s.D)):
     u*v*(s.M*I)≤ s.C*(s.N*(s.L*s.D)*(s.L*s.D)+
       s.M*s.g*(s.H*s.L+8*s.L*(s.r*s.D))):=by
   calc
     _≤ u*v*(s.C*(s.N*X*Y+s.M*s.g*min s.L (X+Y))):=
       Nat.mul_le_mul_left _ hr.tail
     _=s.C*(s.N*(u*X)*(v*Y)+
           s.M*s.g*(u*v*min s.L (X+Y))):=by
         rw [Nat.mul_left_comm (u*v) s.C,Nat.mul_add (u*v)]
         congr 2<;> ac_rfl
     _≤_:=Nat.mul_le_mul_left _ (Nat.add_le_add
       (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu.basic) hv.basic) (Nat.mul_le_mul_left _ h))
 by_cases hsmall:u*v≤ s.H
 · have hh:=Nat.mul_le_mul hsmall (Nat.min_le_left s.L (X+Y))
   exact Nat.le_trans (main (Nat.le_trans hh (Nat.le_add_right _ _))) (Nat.le_add_right _ _)
 by_cases hmu:u≤ s.U
 · have hmv:s.V< v:=Nat.lt_of_not_ge fun h=>
     hsmall (Nat.le_trans (Nat.mul_le_mul hmu h) s.cut)
   apply Nat.le_trans _ (Nat.le_add_left _ _)
   calc
     _≤ u*v*(s.M*(s.r*Y)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr.capY)
     _=s.M*s.r*u*(v*Y):=by ac_rfl
     _≤_:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hmu) (hv.intermediate hmv)
 by_cases hmv:v≤ s.U
 · have hmu':s.V< u:=Nat.lt_of_not_ge fun h=>hsmall (by
     rw [Nat.mul_comm u v]
     exact Nat.le_trans (Nat.mul_le_mul hmv h) s.cut)
   apply Nat.le_trans _ (Nat.le_add_left _ _)
   calc
     _≤ u*v*(s.M*(s.r*X)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr.capX)
     _=s.M*s.r*v*(u*X):=by ac_rfl
     _≤_:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hmv) (hu.intermediate hmu')
 apply Nat.le_trans _ (Nat.le_add_right _ _)
 apply main
 apply Nat.le_trans _ (Nat.le_add_left _ _)
 calc
   _≤ u*v*(X+Y):=Nat.mul_le_mul_left _ (Nat.min_le_right _ _)
   _=(u*X)*v+(v*Y)*u:=by rw [Nat.mul_add]; congr 1<;> ac_rfl
   _≤4*s.L*(s.r*s.D)+4*s.L*(s.r*s.D):=
     Nat.add_le_add (Nat.mul_le_mul (hu.high (Nat.lt_of_not_ge hmu)) hv.cap)
       (Nat.mul_le_mul (hv.high (Nat.lt_of_not_ge hmv)) hu.cap)
   _=_:=by
     change _=(4+4)*s.L*(s.r*s.D)
     rw [Nat.add_mul,Nat.add_mul]
lemma y114 (s:Scales) (vertices:List α) (left:List β)
   (right:List γ) (p:α→β→ Prop) (q:α→γ→ Prop) (t:Nat)
   (ha: ∀ x∈ vertices,count left (p x)<2^t)
   (hb: ∀ x∈ vertices,count right (q x)<2^t)
   (hrect: ∀ u∈ levels t, ∀ v∈ levels t,
     let I:=rectangle vertices (fun x=>count left (p x)) (fun x=>count right (q x)) u v
     I≠0→ ∃ X Y,Side s u X∧Side s v Y∧Rect s X Y I):
   total left (fun y=>count right (fun z=>
     ∃ x∈ vertices,p x y∧q x z))≤ t*(t*(budget s / s.M)):=by
 apply z46 vertices left right p q t _ ha hb
 intro u hu v hv
 let I:=rectangle vertices (fun x=>count left (p x)) (fun x=>count right (q x)) u v
 change 4*u*v*I≤_
 by_cases h:I=0
 · simp [h]
 obtain ⟨X,Y,hx,hy,hi⟩:=hrect u hu v hv h
 rw [Nat.le_div_iff_mul_le s.Mpos,Nat.mul_comm]
 exact y130 s hx hy hi
lemma z66 (xs:List α) {p q:α→ Prop}
   (h: ∀ i∈ xs,p i→ q i):count xs p≤ count xs q:=by
 apply mono
 intro i hi
 by_cases hp:p i
 · rw [z38 hp,z38 (h i hi hp)]

 · rw [z39 hp]
   exact Nat.zero_le _
lemma z67 {xs:List α} {p:α→ Prop} (h:count xs p≠0):
   ∃ x∈ xs,p x:=by
 by_cases hh: ∃ x∈ xs,p x
 · exact hh
 · apply False.elim
   apply h
   calc
     _=total xs (fun _=>0):=
       congr xs fun i hi=>z39 (fun hp=>hh ⟨i,hi,hp⟩)
     _=0:=by simp [const]
lemma markov (xs:List α) (f:α→ Nat) (u:Nat):
   u*count xs (fun i=>y14 (f i) u)≤ total xs f:=by
 rw [count,z35]
 apply mono
 intro i _
 by_cases h:y14 (f i) u
 · rw [z38 h,Nat.mul_one]
   exact h.1
 · simp [bit,h]
noncomputable def z392 (cols:List β) (p:α→β→ Prop) (weight:β→ Nat)
   (i:α):Nat:=total cols (fun x=>bit (p i x)*weight x)
lemma z68 (cols:List β) (p:α→β→ Prop) (weight:β→ Nat)
   (r:Nat) (h: ∀ j∈ cols,weight j≤ r) (i:α):
   z392 cols p weight i≤ r*rowSize cols p i:=by
 rw [Nat.mul_comm,rowSize,count,z36]
 exact mono cols fun j hj=>Nat.mul_le_mul_left _ (h j hj)
lemma z69 (rows:List α) (cols:List β) (p:α→β→ Prop)
   (weight:β→ Nat) (D:Nat) (h: ∀ x∈ cols,count rows (fun i=>p i x)≤ D):
   total rows (z392 cols p weight)≤ total cols weight*D:=by
 calc
   _=total cols (fun x=>total rows (fun i=>bit (p i x)*weight x)):=
     swap rows cols (fun i x=>bit (p i x)*weight x)
   _≤ total cols (fun x=>weight x*D):=by
     apply mono
     intro x hx
     rw [← z36,Nat.mul_comm (weight x)]
     exact Nat.mul_le_mul_right _ (h x hx)
   _=_:=(z36 _ _ _).symm
def y117 (u d:Nat):Nat:=(u+d - 1) / d
lemma z70 (u d:Nat) (hd:0< d):u≤ d*y117 u d:=by
 have h:=Nat.div_add_mod (u+d-1) d
 have h':=Nat.mod_lt (u+d-1) hd
 unfold y117
 omega
lemma z71 {u d z:Nat} (hd:0< d) (hu:u≤ d*z):
   y117 u d≤ z:=by
 rw [y117,Nat.div_le_iff_le_mul hd,Nat.mul_comm z]
 omega
structure Incidence (s:Scales) (rows:List α) (cols:List β)
   (p:α→β→ Prop) (weight:β→ Nat) (K m A w:Nat):Prop where
 rowMax: ∀ i∈ rows,rowSize cols p i≤ s.D
 colMax: ∀ j∈ cols,count rows (fun i=>p i j)≤ s.D
 distinct:rows.Nodup
 overlap:y74 rows cols p K
 totalBound:total cols weight≤ s.L
 low: ∀ j∈ cols,w≤ weight j
 high: ∀ j∈ cols,weight j≤2*w
 cap: ∀ j∈ cols,weight j≤ s.r
 pos:0< w
 width:w≤ s.r
 tail: ∀ x:Nat,m< x→ count rows (fun i=>x≤ rowSize cols p i)*x≤ A*cols.length
 cutLow:2*s.r*m≤ s.V
 cutHigh:8*s.r*s.L*K≤ s.U*s.U
 loss:2*A≤ s.Q
lemma y119 (s:Scales) (rows:List α) (cols:List β)
   (p:α→β→ Prop) (weight:β→ Nat) {K m A w:Nat}
   (h:Incidence s rows cols p weight K m A w) (u:Nat)
   (hex: ∃ i∈ rows,y14 (z392 cols p weight i) u):
   Side s u (count rows (fun i=>y14 (z392 cols p weight i) u)):=by
 let X:=count rows (fun i=>y14 (z392 cols p weight i) u)
 have hc:w*cols.length≤ s.L:=by
   rw [Nat.mul_comm, ← const]
   exact Nat.le_trans (mono cols h.low) h.totalBound
 let t:=y117 u (2*w)
 have hpos:0<2*w:=Nat.mul_pos (by decide) h.pos
 have hu:u≤(2*w)*t:=z70 _ _ hpos
 have hx:X≤ count rows (fun i=>t≤ rowSize cols p i):=by
   apply z66
   intro i _ hi
   exact z71 hpos
     (Nat.le_trans hi.1 (z68 cols p weight _ h.high i))
 refine ⟨?_, ?_, ?_, ?_⟩
 · exact Nat.le_trans (markov rows _ _)
     (Nat.le_trans (z69 rows cols p weight _ h.colMax)
       (Nat.mul_le_mul_right _ h.totalBound))
 · obtain ⟨i,hi,hmem⟩:=hex
   exact Nat.le_trans hmem.1 (Nat.le_trans (z68 cols p weight _ h.cap i)
     (Nat.mul_le_mul_left _ (h.rowMax i hi)))
 · intro hm
   have htm:m< t:=by
     apply Nat.lt_of_not_ge
     intro htm
     have hh:=Nat.le_trans hu
       (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.width) htm) h.cutLow)
     exact Nat.not_lt_of_ge hh hm
   calc
     u*X≤(2*w)*t*count rows (fun i=>t≤ rowSize cols p i):=Nat.mul_le_mul hu hx
     _=2*w*(count rows (fun i=>t≤ rowSize cols p i)*t):=by ac_rfl
     _≤2*w*(A*cols.length):=Nat.mul_le_mul_left _ (h.tail t htm)
     _=(2*A)*(w*cols.length):=by ac_rfl
     _≤_:=Nat.mul_le_mul h.loss hc
 · intro hlarge
   have ht:2*cols.length*K≤ t*t:=by
     apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hpos hpos)
     calc
       _=8*w*(w*cols.length)*K:=by
         change _=(2*2*2)*w*(w*cols.length)*K
         ac_rfl
       _≤8*s.r*s.L*K:=
         Nat.mul_le_mul_right K (Nat.mul_le_mul (Nat.mul_le_mul_left _ h.width) hc)
       _≤ s.U*s.U:=h.cutHigh
       _≤(2*w*t)*(2*w*t):=
         Nat.mul_self_le_mul_self (Nat.le_trans (Nat.le_of_lt hlarge) hu)
       _=_:=by ac_rfl
   calc
     u*X≤(2*w)*t*count rows (fun i=>t≤ rowSize cols p i):=Nat.mul_le_mul hu hx
     _=2*w*(count rows (fun i=>t≤ rowSize cols p i)*t):=by ac_rfl
     _≤2*w*(2*cols.length):=
       Nat.mul_le_mul_left _ (z57 rows cols p K t h.distinct h.overlap ht)
     _=4*(w*cols.length):=by
       change _=(2*2)*(w*cols.length)
       ac_rfl
     _≤_:=Nat.mul_le_mul_left _ hc
noncomputable def multp (xs:List α) (π:α→β) (i:β):Nat:=
 count xs (fun x=>π x=i)
lemma z73 (xs:List α) (labels:List β) (π:α→β)
   (hn:labels.Nodup) (hs: ∀ x∈ xs,π x∈ labels) (f:β→ Prop):
   count xs (fun x=>f (π x))=
   total labels (fun i=>bit (f i)*multp xs π i):=by
 have one (x:α) (hx:x∈ xs):
     bit (f (π x))=total labels (fun i=>bit (f i)*bit (π x=i)):=by
   have hu:=z48 labels (π x) hn
   have hl:=y77 labels (fun i=>bit (π x=i)) (hs x hx)
   rw [z38 (Eq.refl _)] at hl
   have he:count labels (fun i=>π x=i)=1:=Nat.le_antisymm hu hl
   calc
     _=bit (f (π x))*count labels (fun i=>π x=i):=by rw [he,Nat.mul_one]
     _=_:=by
       rw [count,z35]
       apply congr
       intro i _
       by_cases h:π x=i
       · rw [h]
       · simp [bit,h]
 calc
   _=total xs (fun x=>total labels (fun i=>
         bit (f i)*bit (π x=i))):=congr xs one
   _=total labels (fun i=>total xs (fun x=>
         bit (f i)*bit (π x=i))):=
     swap xs labels (fun x i=>bit (f i)*bit (π x=i))
   _=_:=by simp only [multp,count,z35]
lemma z74 (xs:List α) (labels:List β) (π:α→β)
   (hn:labels.Nodup) (hs: ∀ x∈ xs,π x∈ labels) (r:Nat)
   (hr: ∀ i∈ labels,multp xs π i≤ r) (f:β→ Prop):
   count xs (fun x=>f (π x))≤ r*count labels f:=by
 rw [z73 xs labels π hn hs f,Nat.mul_comm,count,z36]
 exact mono labels fun i hi=>Nat.mul_le_mul_left _ (hr i hi)
lemma z75 (xs:List α) (p:α→ Prop):count xs p≤ xs.length:=by
 have h:count xs p≤ total xs (fun _=>1):=by
   apply mono
   intro x _
   by_cases h:p x<;> simp [h,bit]
 simpa only [const,Nat.mul_one] using h
structure Lift (s:Scales) (xs S:List α) (ι:Type) where
 rows:List ι
 support:List ι
 proj:α→ι
 rel:ι→ι→ Prop
 K:Nat
 m:Nat
 A:Nat
 w:Nat
 projected: ∀ x∈ xs,proj x∈ rows
 occupied: ∀ y∈ S,proj y∈ support
 supportDistinct:support.Nodup
 z265: ∀ i∈ rows,multp xs proj i≤ s.r
 base:Incidence s rows support rel (multp S proj) K m A w
namespace Lift
variable {s:Scales} {xs S:List α}
noncomputable def levelWeight (a:Lift s xs S β) (i:β):Nat:=
 z392 a.support a.rel (multp S a.proj) i
noncomputable def size (a:Lift s xs S β) (u:Nat):Nat:=
 count a.rows (fun i=>y14 (a.levelWeight i) u)
def witness (a:Lift s xs S β) (x y:α):Prop:=a.rel (a.proj x) (a.proj y)
lemma z76 (a:Lift s xs S β) (x:α):
   count S (a.witness x)=a.levelWeight (a.proj x):=
 z73 S a.support a.proj a.supportDistinct a.occupied (a.rel (a.proj x))
lemma z77 (a:Lift s xs S β) (u:Nat):
   count xs (fun x=>y14 (count S (a.witness x)) u)≤ s.r*a.size u:=by
 simp only [z76]
 exact z74 xs a.rows a.proj a.base.distinct a.projected _ a.z265
   (fun i=>y14 (a.levelWeight i) u)
lemma z78 (a:Lift s xs S β) (u:Nat) {x:α} (hx:x∈ xs)
   (hu:y14 (count S (a.witness x)) u):Side s u (a.size u):=by
 rw [z76] at hu
 exact y119 s a.rows a.support a.rel _ a.base u
   ⟨a.proj x,a.projected x hx,hu⟩
noncomputable def joint (a:Lift s xs S β) (b:Lift s xs S γ) (u v:Nat):Nat:=
 rectangle xs (fun x=>count S (a.witness x)) (fun x=>count S (b.witness x)) u v
def RectangleTail (a:Lift s xs S β) (b:Lift s xs S γ) (t:Nat):Prop:=
 ∀ u∈ levels t, ∀ v∈ levels t,
   s.M*a.joint b u v≤ s.C*(s.N*a.size u*b.size v+
     s.M*s.g*min s.L (a.size u+b.size v))
lemma z79 (a:Lift s xs S β) (b:Lift s xs S γ) (t:Nat)
   (ht:S.length<2^t) (hrect:RectangleTail a b t):
   total S (fun y=>count S (fun z=>
     ∃ x∈ xs,a.witness x y∧b.witness x z))≤ t*(t*(budget s / s.M)):=by
 apply y114 s xs S S a.witness b.witness t
 · exact fun x _=>Nat.lt_of_le_of_lt (z75 S _) ht
 · exact fun x _=>Nat.lt_of_le_of_lt (z75 S _) ht
 intro u hu v hv I hn
 obtain ⟨x,hx,hxu,hxv⟩:=z67 hn
 refine ⟨a.size u,b.size v,a.z78 u hx hxu,b.z78 v hx hxv,
   ?_, ?_,hrect u hu v hv⟩
 · exact Nat.le_trans (z66 xs (fun _ _ h=>h.1)) (a.z77 u)
 · exact Nat.le_trans (z66 xs (fun _ _ h=>h.2)) (b.z77 v)
end Lift
end E8.Mixed
end

-- Representatives
section
namespace E8.Reps
open Classical E8.Mixed
variable {X L M:Type}
lemma z80 (xs:List X) (a:X→ L):
   ∃ ys:List X,ys.Sublist xs∧(ys.map a).Nodup∧xs.map a⊆ ys.map a:=by
 induction xs with
 | nil=>exact ⟨[],.refl _,by simp,fun _ h=>h⟩
 | cons x xs ih=>
   obtain ⟨ys,hy,hn,hc⟩:=ih
   by_cases h:a x∈ ys.map a
   · refine ⟨ys,hy.cons x,hn,?_⟩
     intro i hi
     rcases List.mem_cons.mp hi with rfl | hi'
     · exact h
     · exact hc hi'
   · refine ⟨x::ys,hy.cons_cons x,List.nodup_cons.mpr ⟨h,hn⟩,?_⟩
     intro i hi
     rcases List.mem_cons.mp hi with rfl | hi'
     · exact List.mem_cons_self
     · exact List.mem_cons_of_mem _ (hc hi')
def Rich (xs:List X) (a:X→ L):Prop:=
 ∃ labels:List L,labels.Nodup∧labels⊆ xs.map a∧xs.length≤4*labels.length
lemma z81 {xs:List X} {a:X→ L} (h:Rich xs a):
   ∃ ys:List X,ys.Sublist xs∧(ys.map a).Nodup∧xs.length≤4*ys.length:=by
 obtain ⟨labels,hn,hs,hle⟩:=h
 obtain ⟨ys,hy,hnd,hc⟩:=z80 xs a
 have hh:=hn.length_le_of_subset (show labels⊆ ys.map a from fun _ hi=>hc (hs hi))
 rw [List.length_map] at hh
 exact ⟨ys,hy,hnd,Nat.le_trans hle (Nat.mul_le_mul_left 4 hh)⟩
noncomputable def select (xs:List X) (p:X→ Prop):List X:=
 xs.filter fun x=>decide (p x)
lemma z82 {xs:List X} {p:X→ Prop} {x:X}:
   x∈ select xs p↔ x∈ xs∧p x:=by simp [select]
lemma z83 (xs:List X) (p:X→ Prop):
   (select xs p).length=count xs p:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   change (List.filter _ _).length=bit (p x)+count xs p
   rw [← ih]
   by_cases h:p x<;> simp [select,h,bit,Nat.add_comm]
lemma z84 (xs:List X) (p q:X→ Prop):
   count (select xs p) q=count xs (fun x=>p x∧q x):=by
 rw [← z83, ← z83]
 simp only [select,List.filter_filter]
 congr 2
 funext x
 by_cases hp:p x<;> by_cases hq:q x<;> simp [hp,hq]
lemma z85 {xs ys:List X} (h:ys.Sublist xs) (p:X→ Prop):
   count ys p≤ count xs p:=by
 rw [← z83, ← z83]
 exact (h.filter _).length_le
lemma z86 {xs:List X} {b:X→ M} {i:M} (h:i∈ xs.map b):
   0< multp xs b i:=by
 obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
 have hh:=y77 xs (fun y=>bit (b y=b x)) hx
 rw [z38 rfl] at hh
 exact hh
lemma z87 (xs:List X) (f:X→ Nat) (h:0< xs.length):
   ∃ m∈ xs, ∀ x∈ xs,f x≤ f m:=by
 cases hmax:(xs.map f).max? with
 | none=>
   have he:=List.max?_eq_none_iff.mp hmax
   have hl:=congrArg List.length he
   simp only [List.length_map,List.length_nil] at hl
   omega
 | some m=>
   obtain ⟨hm,hb⟩:=List.max?_eq_some_iff.mp hmax
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hm
   exact ⟨x,hx,fun y hy=>hb _ (List.mem_map.mpr ⟨y,hy,rfl⟩)⟩
noncomputable def band (xs:List X) (b:X→ M) (w:Nat):List X:=
 select xs (fun x=>y14 (multp xs b (b x)) w)
lemma z88 {xs:List X} {b:X→ M} {w:Nat} {i:M}
   (hi:i∈(band xs b w).map b):
   multp (band xs b w) b i=multp xs b i∧
   y14 (multp xs b i) w:=by
 obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hi
 have h:=(z82.mp hx).2
 refine ⟨?_,h⟩
 unfold multp band
 rw [z84]
 apply Mixed.congr
 intro y _
 by_cases e:b y=b x
 · simp [e,h]
 · simp [e]
lemma z89 (xs:List X) (b:X→ M) (t:Nat)
   (ht:0< t) (hcap: ∀ i∈ xs.map b,multp xs b i<2^t):
   ∃ w∈ levels t,xs.length≤ t*(band xs b w).length:=by
 obtain ⟨w,hw,hmax⟩:=z87 (levels t)
   (fun u=>(band xs b u).length) (by rwa [z42])
 refine ⟨w,hw,?_⟩
 calc
   xs.length=total xs (fun _=>1):=by simp [const]
   _≤ total xs (fun x=>count (levels t)
       (fun u=>y14 (multp xs b (b x)) u)):=by
     apply mono
     intro x hx
     have hm:b x∈ xs.map b:=List.mem_map.mpr ⟨x,hx,rfl⟩
     obtain ⟨u,hu,hr⟩:=z43 (z86 hm) (hcap _ hm)
     have hh:=y77 (levels t) (fun v=>bit (y14 (multp xs b (b x)) v)) hu
     rw [z38 hr] at hh
     exact hh
   _=total (levels t) (fun u=>(band xs b u).length):=by
     simp only [band,z83,count]
     exact swap xs (levels t) _
   _≤ total (levels t) (fun _=>(band xs b w).length):=mono (levels t) hmax
   _=_:=by rw [const,z42]
structure Slice (xs ys:List X) (a:X→ L) (b:X→ M) (t r w:Nat):Prop where
 sub:ys.Sublist xs
 distinct:(ys.map a).Nodup
 mass:xs.length≤4*(t*ys.length)
 level:w∈ levels t
 positive:0< w
 width:w≤ r
 regular: ∀ j∈ ys.map b,y14 (multp ys b j) w
 cap: ∀ j∈ ys.map b,multp ys b j≤ r
lemma extract {xs:List X} {a:X→ L} (b:X→ M) {t r:Nat}
   (hxs:0< xs.length) (ha:Rich xs a)
   (hb: ∀ i∈ xs.map b,multp xs b i≤ r)
   (ht:0< t) (hr:r<2^t):
   ∃ ys w,Slice xs ys a b t r w:=by
 obtain ⟨zs,hz,hnd,hsize⟩:=z81 ha
 have hcap: ∀ i∈ zs.map b,multp zs b i≤ r:=by
   intro i hi
   exact Nat.le_trans (z85 hz _) (hb i ((hz.map b).subset hi))
 obtain ⟨w,hw,hm⟩:=z89 zs b t ht
   (fun i hi=>Nat.lt_of_le_of_lt (hcap i hi) hr)
 let ys:=band zs b w
 have hsub:ys.Sublist zs:=List.filter_sublist
 have mass:=Nat.le_trans hsize (Nat.mul_le_mul_left 4 hm)
 have hy:0<(ys.map b).length:=by
   rw [List.length_map]
   apply Nat.lt_of_not_ge
   intro h
   have he:(band zs b w).length=0:=Nat.eq_zero_of_le_zero h
   rw [he,Nat.mul_zero,Nat.mul_zero] at mass
   exact Nat.not_lt_of_ge mass hxs
 obtain ⟨i,hi⟩:=List.exists_mem_of_length_pos hy
 have hit:=(z88 hi).2
 have pos:0< w:=by have:=hit.2; omega
 have width:=Nat.le_trans hit.1 (hcap i ((hsub.map b).subset hi))
 refine ⟨ys,w,hsub.trans hz,(hsub.map a).nodup hnd,mass,hw,pos,width,?_,?_⟩
 · intro j hj
   obtain ⟨he,hb'⟩:=z88 hj
   exact he.symm ▸ hb'
 · intro j hj
   exact Nat.le_trans (z85 hsub _) (hcap j ((hsub.map b).subset hj))
end E8.Reps
end

-- Pruning
section
namespace E8.Pruning
variable {V:Type u} {I:Type v}
def y140 (P:I→ V→ Prop) (i:I) (x y:V):Prop:=
 ∃ j,j≠ i∧P j x∧P j y
def Retained (P:I→ V→ Prop) (i:I):Prop:=
 ∀ ⦃x y⦄,x≠ y→ P i x→ P i y→
   ¬ (y140 P i x y∨ ∃ z,y140 P i x z∧y140 P i z y)
def y132 (P:I→ V→ Prop) (x y:V):Prop:=
 ∃ i,Retained P i∧P i x∧P i y
lemma z90 {P:I→ V→ Prop} {i j:I} {x y:V}
   (hxy:x≠ y) (hi:Retained P i) (hix:P i x) (hiy:P i y)
   (hjx:P j x) (hjy:P j y):j=i:=by
 apply Classical.byContradiction
 intro hn
 exact hi hxy hix hiy (Or.inl ⟨j,hn,hjx,hjy⟩)
lemma z91 {P:I→ V→ Prop} {i:I} {x y z:V}
   (hxy:x≠ y) (hi:Retained P i) (hx:P i x) (hy:P i y)
   (hxz:y132 P x z) (hzy:y132 P z y):P i z:=by
 classical
 apply Classical.byContradiction
 intro hz
 obtain ⟨j,_,hjx,hjz⟩:=hxz
 obtain ⟨k,_,hkz,hky⟩:=hzy
 have hji:j≠ i:=fun h=>hz (h ▸ hjz)
 have hki:k≠ i:=fun h=>hz (h ▸ hkz)
 exact hi hxy hx hy (Or.inr ⟨z,⟨j,hji,hjx,hjz⟩,⟨k,hki,hkz,hky⟩⟩)
lemma z92 {P:I→ V→ Prop} {i j k:I} {x y z:V}
   (hxy:x≠ y) (hxz:x≠ z) (hyz:y≠ z)
   (hi:Retained P i) (hj:Retained P j) (hk:Retained P k)
   (hix:P i x) (hiy:P i y) (hjx:P j x) (hjz:P j z)
   (hky:P k y) (hkz:P k z):j=i∧k=i:=by
 have hz:P i z:=
   z91 hxy hi hix hiy ⟨j,hj,hjx,hjz⟩ ⟨k,hk,hkz,hky⟩
 exact ⟨z90 hxz hi hix hz hjx hjz,
   z90 hyz hi hiy hz hky hkz⟩
variable (P:I→ V→ Prop) (E T:I→ V→ V→ Prop)
def Edge (x y:V):Prop:= ∃ i,Retained P i∧E i x y
def Tip (x y:V):Prop:=x=y∨ ∃ i,Retained P i∧T i x y
end E8.Pruning
end

-- Construction
section
namespace E8.Constr
open E8 E8.Graph Pruning
universe u v w a b
variable {V:Type u} {I:Type v}
lemma z93
   (P:I→ V→ Prop) (E T:I→ V→ V→ Prop)
   (localGood: ∀ i,Good (E i) (T i))
   (es: ∀ ⦃i x y⦄,E i x y→ P i x∧P i y)
   (ts: ∀ ⦃i x y⦄,x≠ y→ T i x y→ P i x∧P i y):
   Good (Edge P E) (Tip P T):=by
 let R:={i:I // Retained P i}
 let blocks:Blocks (fun i:R=>P i.val) (fun i=>E i.val) (fun i=>T i.val):={
   localGood:=fun i=>localGood i.val
   edgeInside:=fun h=>es h
   tipInside:=fun ne h=>ts ne h
   unique:=by
     intro i j x y hxy hix hiy hjx hjy
     exact Subtype.ext (z90 hxy i.property hix hiy hjx hjy)
   triangle:=by
     intro i j k x y z hxy hxz hyz hix hiy hjx hjz hky hkz
     obtain ⟨hj,hk⟩:=
       z92 hxy hxz hyz i.property j.property k.property hix hiy hjx hjz hky hkz
     exact ⟨Subtype.ext hj,Subtype.ext hk⟩ }
 let edgeEq (x y:V):Join (fun i:R=>E i.val) x y↔ Edge P E x y:=
   ⟨fun ⟨i,h⟩=>⟨i.val,i.property,h⟩,fun ⟨i,h,h'⟩=>⟨⟨i,h⟩,h'⟩⟩
 let tipEq (x y:V):Tips (fun i:R=>T i.val) x y↔ Tip P T x y:=
   or_congr Iff.rfl
     ⟨fun ⟨i,h⟩=>⟨i.val,i.property,h⟩,fun ⟨i,h,h'⟩=>⟨⟨i,h⟩,h'⟩⟩
 let g:=blocks.good
 exact
   { symm:=fun h=>(edgeEq _ _).mp (g.symm ((edgeEq _ _).mpr h))
     irref:=fun h=>g.irref ((edgeEq _ _).mpr h)
     refl:=fun x=>(tipEq _ _).mp (g.refl x)
     tips:=fun ab ax bx ay by'=>(tipEq _ _).mp
       (g.tips ((edgeEq _ _).mpr ab) ((edgeEq _ _).mpr ax) ((edgeEq _ _).mpr bx)
         ((edgeEq _ _).mpr ay) ((edgeEq _ _).mpr by'))
     avoid:=fun e t t'=>
       g.avoid ((edgeEq _ _).mpr e) ((tipEq _ _).mpr t) ((tipEq _ _).mpr t') }
variable {X:Type w} {L:Type a} {M:Type b}
end E8.Constr
end

-- Seven
section
namespace E8.Graph
universe u
variable {V:Type u} {E T:V→ V→ Prop}
private structure Forced (E:V→ V→ Prop) extends Avoids E where
 tri: ∀ {i j k},i≠ j→ i≠ k→ j≠ k→ E i j∨E i k∨E j k
section
variable (g:Forced E)
private theorem split3 {p q r:Prop} (h:p∨q∨r) (a:p→ False) (b:q→ False) (d:r→ False):False:=Or.elim h a (fun w=>Or.elim w b d)
include g
lemma c0 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(ef:E e f)(df:E d f)(ck:E c k)(cd:E c d)(bk:E b k)(be:E b e)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri DE DK EK) (fun de=>g.four ad ae af de df ef) (fun dk=>g.spindle ck (g.symm bc) (g.symm bk) cd (g.symm dk) ae ab (g.symm be) af ef df) (fun ek=>g.spindle bk bc (g.symm ck) be (g.symm ek) ad ac (g.symm cd) af df ef)
lemma c1 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(BK:b≠ k)(BE:b≠ e)(dk:E d k)(cf:E c f)(ce:E c e)(bf:E b f)(bd:E b d)(bc:E b c)(ak:E a k)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BE BK EK) (fun be=>g.four ab ac ae bc be ce) (fun bk=>g.four ab ad ak bd bk dk) (fun ek=>c0 g DF EF (Ne.symm DE) dk ek cf ce bf bd bc ak ad ae ac ab)
lemma c2 {a b c d e f k:V}(FK:f≠ k)(AK:a≠ k)(AF:a≠ f)(ef:E e f)(dk:E d k)(cf:E c f)(ce:E c e)(bk:E b k)(bd:E b d)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>g.four ac ae af ce cf ef) (fun ak=>g.four ab ad ak bd bk dk) (fun fk=>g.spindle ce (g.symm ac) (g.symm ae) cf ef bd (g.symm ab) (g.symm ad) bk dk fk)
lemma c3 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(BK:b≠ k)(BF:b≠ f)(AK:a≠ k)(AE:a≠ e)(df:E d f)(ck:E c k)(ce:E c e)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AE AK EK) (fun ae=>g.four ab ac ae bc be ce) (fun ak=>c1 g (Ne.symm FK) (Ne.symm EK) DE DK BF BK df ce ck be bd bc af ak ad ac ab) (fun ek=>c2 g (Ne.symm FK) BF BK ek df ck ce af ad be bd bc (g.symm ab))
lemma c4 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(AK:a≠ k)(AE:a≠ e)(de:E d e)(cf:E c f)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>c3 g EK FK DK DF AK AE BK BF de ck cf af ad ac be bd bc (g.symm ab)) (fun dk=>c3 g FK EK CK CE BK BF AK AE cf dk de be bc bd af ac ad ab)
lemma c5 {a b c d e f k:V}(FK:f≠ k)(DF:d≠ f)(CK:c≠ k)(CF:c≠ f)(CD:c≠ d)(ef:E e f)(dk:E d k)(ce:E c e)(bk:E b k)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CF DF) (fun cd=>g.four ab ac ad bc bd cd) (fun cf=>g.four ac ae af ce cf ef) (fun df=>c0 g CK FK (Ne.symm CF) ce (g.symm ef) dk df bk bc bd ae ac af ad ab)
lemma c6 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CD:c≠ d)(fk:E f k)(ce:E c e)(be:E b e)(bd:E b d)(bc:E b c)(ak:E a k)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CF DF) (fun cd=>g.four ab ac ad bc bd cd) (fun cf=>c1 g DK DE (Ne.symm EF) (Ne.symm DF) CK CD fk be bd ce cf (g.symm bc) ak ad af ab ac) (fun df=>c5 g (Ne.symm EK) CK DE DK (Ne.symm CD) fk ce df be bc bd ak af ac ad ab)
lemma c7 {a b c d e f k:V}(DK:d≠ k)(CK:c≠ k)(CD:c≠ d)(fk:E f k)(df:E d f)(de:E d e)(ce:E c e)(bk:E b k)(bf:E b f)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ac ad ae cd ce de) (fun ck=>g.spindle ae ac (g.symm ce) ad (g.symm de) bk bc (g.symm ck) bf (g.symm fk) df) (fun dk=>g.spindle fk (g.symm bf) (g.symm bk) (g.symm df) (g.symm dk) ac ab (g.symm bc) ae ce de)
lemma c8 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(fk:E f k)(de:E d e)(cd:E c d)(bk:E b k)(bf:E b f)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CE CF EF) (fun ce=>g.four ac ad ae cd ce de) (fun cf=>c2 g (Ne.symm EK) CE CK fk de bk bf ae ad cf cd (g.symm bc) (g.symm ac)) (fun ef=>c7 g EK CK CE fk ef (g.symm de) cd bk bf bc ad ae ac ab)
lemma c9 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(AK:a≠ k)(AD:a≠ d)(ef:E e f)(cd:E c d)(bk:E b k)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AD AK DK) (fun ad=>g.four ab ac ad bc bd cd) (fun ak=>c6 g DF DE (Ne.symm FK) (Ne.symm EK) (Ne.symm DK) CF CE CK ef cd bd bk bc af ae ak ac ab) (fun dk=>c8 g (Ne.symm FK) (Ne.symm EK) CF CE CK ef dk cd af ae ac bk bd bc (g.symm ab))
lemma c10 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(CF:c≠ f)(CE:c≠ e)(BF:b≠ f)(BE:b≠ e)(df:E d f)(de:E d e)(ck:E c k)(bk:E b k)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BE BF EF) (fun be=>c5 g FK CF EK EF (Ne.symm CE) df ck (g.symm de) bk bc be af ad ac ae ab) (fun bf=>c5 g EK CE FK (Ne.symm EF) (Ne.symm CF) de ck (g.symm df) bk bc bf ae ad ac af ab) (fun ef=>g.four ad ae af de df ef)
lemma c11 {a b c d e f k:V}(DK:d≠ k)(CK:c≠ k)(CD:c≠ d)(fk:E f k)(ek:E e k)(de:E d e)(cf:E c f)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>g.spindle bd (g.symm ab) (g.symm ad) be de cf (g.symm ac) (g.symm af) ck fk ek) (fun dk=>g.spindle ac ab (g.symm bc) af cf de (g.symm bd) (g.symm be) dk ek fk)
lemma c12 {a b c d e f k:V}(FK:f≠ k)(CK:c≠ k)(CF:c≠ f)(BK:b≠ k)(BF:b≠ f)(ek:E e k)(ef:E e f)(dk:E d k)(cd:E c d)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BF BK FK) (fun bf=>c11 g CK FK (Ne.symm CF) ek dk cd (g.symm ef) bd bc bf ae ac af ab) (fun bk=>c7 g (Ne.symm FK) CF CK ef (g.symm ek) (g.symm dk) cd af ae ac bd bk bc (g.symm ab)) (fun fk=>g.spindle bc (g.symm ab) (g.symm ac) bd cd ef (g.symm ae) (g.symm af) ek fk dk)
lemma c13 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(CK:c≠ k)(CE:c≠ e)(BK:b≠ k)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(dk:E d k)(de:E d e)(cf:E c f)(bf:E b f)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>g.four ab ac af bc bf cf) (fun ak=>c10 g (Ne.symm FK) EF EK CK CE BK BE dk de cf bf bc ak ae ad ac ab) (fun fk=>c12 g EK CK CE BK BE dk de fk cf bf bc ae ad ac ab)
lemma c14 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AD:a≠ d)(ef:E e f)(cd:E c d)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BE BK EK) (fun be=>c4 g FK DK CK CF EK (Ne.symm DE) (Ne.symm CE) BK BF AK AD cd ef bd bc be af ac ae ab) (fun bk=>c9 g FK EK DK DF DE CK CF CE AK AD ef cd bk bd bc af ae ac ab) (fun ek=>c13 g DK FK (Ne.symm DF) CK CF BK BF AK AD ek ef cd bd bc af ae ac ab)
lemma c15 {a b c d e f k:V}(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(fk:E f k)(ek:E e k)(dk:E d k)(ce:E c e)(cd:E c d)(bf:E b f)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri DE DF EF) (fun de=>g.spindle ab ac bc af bf de (g.symm cd) (g.symm ce) dk ek fk) (fun df=>g.spindle ac ab (g.symm bc) ae ce df (g.symm bd) (g.symm bf) dk fk ek) (fun ef=>g.spindle bc (g.symm ab) (g.symm ac) bd cd ef (g.symm ae) (g.symm af) ek fk dk)
lemma c16 {a b c d e f k:V}(FK:f≠ k)(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(AK:a≠ k)(AF:a≠ f)(ek:E e k)(dk:E d k)(cf:E c f)(cd:E c d)(bf:E b f)(be:E b e)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>g.four ab ac af bc bf cf) (fun ak=>c0 g EF DF DE ek dk cf cd bf be bc ak ae ad ac ab) (fun fk=>c15 g DE (Ne.symm EF) (Ne.symm DF) ek dk fk cd cf be bf bc ae ad ac ab)
lemma c17 {a b c d e f k:V}(FK:f≠ k)(DK:d≠ k)(DF:d≠ f)(AK:a≠ k)(AF:a≠ f)(ek:E e k)(de:E d e)(ck:E c k)(cf:E c f)(bf:E b f)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>g.four ab ac af bc bf cf) (fun ak=>c0 g DF (Ne.symm FK) (Ne.symm DK) de (g.symm ek) cf ck bf bd bc ae ad ak ac ab) (fun fk=>g.spindle ad ab (g.symm bd) ae de cf (g.symm bc) (g.symm bf) ck fk ek)
lemma c18 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CD:c≠ d)(AK:a≠ k)(AF:a≠ f)(ef:E e f)(df:E d f)(ce:E c e)(bk:E b k)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>c16 g (Ne.symm FK) DK EK (Ne.symm DE) AF AK df ef ck ce bk bd bc ad ae ac ab) (fun dk=>c17 g (Ne.symm FK) CF CK AF AK ef ce df dk bk bc bd ae ac ad ab)
lemma c19 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(fk:E f k)(dk:E d k)(cd:E c d)(bf:E b f)(be:E b e)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CE CF EF) (fun ce=>g.four ab ac ae bc be ce) (fun cf=>c16 g EK DE (Ne.symm EF) (Ne.symm DF) CK CE dk fk be bf ae ad ab cd cf (g.symm bc) (g.symm ac)) (fun ef=>c11 g EK CK CE dk fk ef cd bf be bc ad ae ac ab)
lemma c20 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(ef:E e f)(df:E d f)(cd:E c d)(bd:E b d)(bc:E b c)(ak:E a k)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BE BK EK) (fun be=>c18 g FK DK EK (Ne.symm DE) CK CF CE BK BF df ef cd ak ae ac bd be bc (g.symm ab)) (fun bk=>c19 g (Ne.symm FK) (Ne.symm EK) DE DK CF CE CK ef df cd ae ak ac bk bd bc (g.symm ab)) (fun ek=>c12 g (Ne.symm FK) CF CK BF BK ef ek df cd bd bc ak ae ac ab)
lemma c21 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(ef:E e f)(de:E d e)(cf:E c f)(bd:E b d)(bc:E b c)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>c20 g EK FK DK DF BK BE BF AK AE AF (g.symm ef) de bd ad ab ck cf (g.symm bc) (g.symm ac)) (fun dk=>c20 g FK EK CK CE BK BF BE AK AF AE ef cf bc ac ab dk de (g.symm bd) (g.symm ad))
lemma c22 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(AD:a≠ d)(ef:E e f)(cd:E c d)(bd:E b d)(bc:E b c)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AD AF DF) (fun ad=>g.four ab ac ad bc bd cd) (fun af=>c14 g FK EK DK DF DE CK CF CE BK BF BE AK AD ef cd bd bc af ae ac ab) (fun df=>c21 g EK FK DK DE AK AF AD CK CE CF BK BE BF (g.symm ef) df ae cd (g.symm ac) bd (g.symm ab) bc)
lemma c23 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(ef:E e f)(bd:E b d)(bc:E b c)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>g.four ab ac ad bc bd cd) (fun ce=>c22 g FK EK DK DF DE BK BF BE AK AF AE CK CF CD ef bd ad ab ce (g.symm bc) (g.symm ac)) (fun de=>c22 g FK EK CK CF CE BK BF BE AK AF AE DK DF (Ne.symm CD) ef bc ac ab de (g.symm bd) (g.symm ad))
lemma c24 {a b c d e:V}(DE:d≠ e)(CE:c≠ e)(CD:c≠ d)(be:E b e)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>g.four ab ac ad bc bd cd) (fun ce=>g.four ab ac ae bc be ce) (fun de=>g.four ab ad ae bd be de)
lemma c25 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(dk:E d k)(df:E d f)(de:E d e)(ck:E c k)(ce:E c e)(bk:E b k)(bf:E b f)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri EF EK FK) (fun ef=>g.four ad ae af de df ef) (fun ek=>g.spindle af ab (g.symm bf) ad (g.symm df) ck (g.symm bc) (g.symm bk) ce (g.symm ek) de) (fun fk=>g.spindle fk (g.symm bf) (g.symm bk) (g.symm df) (g.symm dk) ac ab (g.symm bc) ae ce de)
lemma c26 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(BK:b≠ k)(BF:b≠ f)(ef:E e f)(df:E d f)(ck:E c k)(ce:E c e)(be:E b e)(bd:E b d)(bc:E b c)(ak:E a k)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BF BK FK) (fun bf=>g.four ab ad af bd bf df) (fun bk=>g.four ab ac ak bc bk ck) (fun fk=>c25 g DE (Ne.symm EK) (Ne.symm DK) (g.symm ef) (g.symm df) fk ce ck be bd bc ad ak af ac ab)
lemma c27 {a b c d e f k:V}(EK:e≠ k)(AK:a≠ k)(AE:a≠ e)(ef:E e f)(dk:E d k)(ck:E c k)(cd:E c d)(bf:E b f)(be:E b e)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AE AK EK) (fun ae=>g.four ab ae af be bf ef) (fun ak=>g.four ac ad ak cd ck dk) (fun ek=>g.spindle bf (g.symm ab) (g.symm af) be (g.symm ef) cd (g.symm ac) (g.symm ad) ck dk ek)
lemma c28 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(BK:b≠ k)(BF:b≠ f)(AK:a≠ k)(AD:a≠ d)(ef:E e f)(df:E d f)(ck:E c k)(cd:E c d)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AD AK DK) (fun ad=>g.four ab ac ad bc bd cd) (fun ak=>c26 g FK DK EK (Ne.symm DE) BK BF df ef ck cd bd be bc ak af ae ac ab) (fun dk=>c27 g FK BK BF (g.symm ef) dk ck cd ae af be bd bc (g.symm ab))
lemma c29 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(AK:a≠ k)(AE:a≠ e)(ef:E e f)(de:E d e)(cf:E c f)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>c28 g EK DK FK (Ne.symm DF) AK AE BK BF de (g.symm ef) ck cf ad af ac be bd bc (g.symm ab)) (fun dk=>c28 g FK CK EK (Ne.symm CE) BK BF AK AE cf ef dk de bc be bd af ac ad ab)
lemma c30 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(BK:b≠ k)(BF:b≠ f)(BC:b≠ c)(AK:a≠ k)(AE:a≠ e)(ef:E e f)(ce:E c e)(cd:E c d)(be:E b e)(bd:E b d)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BC BF CF) (fun bc=>g.four ab ac ad bc bd cd) (fun bf=>c29 g CK EK FK (Ne.symm CF) DK DE DF BK BC AK AE (g.symm ce) (g.symm ef) (g.symm cd) be bf bd ac af ad ab) (fun cf=>c29 g BK EK FK (Ne.symm BF) DK DE DF CK (Ne.symm BC) AK AE (g.symm be) (g.symm ef) (g.symm bd) ce cf cd ab af ad ac)
lemma c31 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CF:c≠ f)(CD:c≠ d)(BK:b≠ k)(BE:b≠ e)(AK:a≠ k)(AE:a≠ e)(AB:a≠ b)(de:E d e)(ce:E c e)(bf:E b f)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c):False:=
 split3 (g.tri AB AE BE) (fun ab=>c24 g DF CF CD bf bd bc af ad ac ab) (fun ae=>c30 g FK BK EK EF (Ne.symm BE) DK DF CK CF CD AK AB bf (g.symm bd) de (g.symm bc) ce af ae ad ac) (fun be=>c30 g FK AK EK EF (Ne.symm AE) DK DF CK CF CD BK (Ne.symm AB) af (g.symm ad) de (g.symm ac) ce bf be bd bc)
lemma c32 {a b c d e f k:V}(FK:f≠ k)(DK:d≠ k)(CK:c≠ k)(CF:c≠ f)(CD:c≠ d)(AK:a≠ k)(AF:a≠ f)(ek:E e k)(df:E d f)(ce:E c e)(bf:E b f)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>c2 g (Ne.symm FK) AF AK ek df ck ce bf bd ae ad ac ab) (fun dk=>c17 g FK CK CF AK AF ek ce dk df bf bc bd ae ac ad ab)
lemma c33 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(fk:E f k)(ef:E e f)(de:E d e)(cf:E c f)(bk:E b k)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>g.spindle ad ab (g.symm bd) ae de ck (g.symm bc) (g.symm bk) cf (g.symm fk) ef) (fun dk=>c15 g (Ne.symm CE) (Ne.symm CK) (Ne.symm EK) cf ef (g.symm fk) de dk bc bk bd ac ae ad ab)
lemma c34 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(CK:c≠ k)(CE:c≠ e)(BK:b≠ k)(BD:b≠ d)(BC:b≠ c)(fk:E f k)(de:E d e)(cf:E c f)(cd:E c d)(bf:E b f)(be:E b e)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BD BK DK) (fun bd=>g.four ab ad ae bd be de) (fun bk=>c7 g CK EK (Ne.symm CE) fk cf cd (g.symm de) bk bf be ad ac ae ab) (fun dk=>c33 g BK EK CK (Ne.symm BC) CE fk bf (g.symm be) cf dk de (g.symm cd) ab ae ac ad)
lemma c35 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(CK:c≠ k)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(dk:E d k)(de:E d e)(cf:E c f)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BE BF EF) (fun be=>c32 g FK CK EK EF (Ne.symm CE) BK BF dk cf (g.symm de) af ac ae bd bc be (g.symm ab)) (fun bf=>g.four ab ac af bc bf cf) (fun ef=>c34 g CK FK EK (Ne.symm CE) BK BF BE dk (g.symm cf) (g.symm de) ef bd bc ac af ae ab)
lemma c36 {a b c d e f k:V}(DK:d≠ k)(BK:b≠ k)(BD:b≠ d)(fk:E f k)(de:E d e)(ce:E c e)(cd:E c d)(bf:E b f)(be:E b e)(bc:E b c)(ak:E a k)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BD BK DK) (fun bd=>g.four ab ac ad bc bd cd) (fun bk=>g.four ab af ak bf bk fk) (fun dk=>g.spindle ce (g.symm bc) (g.symm be) cd (g.symm de) af ab (g.symm bf) ak fk dk)
lemma c37 {a b c d e f k:V}(DE:d≠ e)(CE:c≠ e)(CD:c≠ d)(ek:E e k)(ef:E e f)(df:E d f)(ck:E c k)(bk:E b k)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>g.four ab ac ad bc bd cd) (fun ce=>g.spindle ck (g.symm bc) (g.symm bk) ce (g.symm ek) ad ab (g.symm bd) af df ef) (fun de=>g.four ad ae af de df ef)
lemma c38 {a b c d e f k:V}(DK:d≠ k)(CK:c≠ k)(BK:b≠ k)(BD:b≠ d)(BC:b≠ c)(fk:E f k)(de:E d e)(ce:E c e)(cd:E c d)(bf:E b f)(be:E b e)(ak:E a k)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BC BK CK) (fun bc=>c36 g DK BK BD fk de ce cd bf be bc ak af ad ac ab) (fun bk=>g.four ab af ak bf bk fk) (fun ck=>c37 g (Ne.symm BK) (Ne.symm BD) DK be bf (g.symm fk) de ce ck cd af ab ak ad ac)
lemma c39 {a b c d e f k:V}(EK:e≠ k)(AK:a≠ k)(AE:a≠ e)(fk:E f k)(dk:E d k)(de:E d e)(cf:E c f)(ce:E c e)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AE AK EK) (fun ae=>g.four ab ac ae bc be ce) (fun ak=>g.spindle be bc (g.symm ce) bd (g.symm de) af ac (g.symm cf) ak fk dk) (fun ek=>g.spindle ac ab (g.symm bc) af cf de (g.symm bd) (g.symm be) dk ek fk)
lemma c40 {a b c d e f k:V}(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(fk:E f k)(ek:E e k)(cf:E c f)(cd:E c d)(bk:E b k)(be:E b e)(bd:E b d)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri DE DF EF) (fun de=>g.spindle ac ad cd af cf be bd (g.symm de) bk ek fk) (fun df=>g.four ac ad af cd cf df) (fun ef=>g.spindle ad ab (g.symm bd) ac (g.symm cd) ek (g.symm be) (g.symm bk) ef (g.symm fk) cf)
lemma c41 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(fk:E f k)(de:E d e)(cf:E c f)(bk:E b k)(be:E b e)(bd:E b d)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c):False:=
 split3 (g.tri CD CK DK) (fun cd=>c39 g EK CK CE fk bk be af ae de (g.symm bd) (g.symm ad) cf (g.symm ac) cd) (fun ck=>g.spindle de (g.symm ad) (g.symm ae) (g.symm bd) (g.symm be) cf (g.symm ac) (g.symm af) ck fk bk) (fun dk=>c40 g CK EK (Ne.symm CE) (g.symm fk) cf bk be af ac ae dk de (g.symm bd) (g.symm ad))
lemma c42 {a b c d e f k:V}(EF:e≠ f)(DK:d≠ k)(CF:c≠ f)(CE:c≠ e)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AD:a≠ d)(fk:E f k)(ek:E e k)(de:E d e)(cd:E c d)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AD AK DK) (fun ad=>g.four ab ac ad bc bd cd) (fun ak=>c38 g CF BF EF (Ne.symm CE) (Ne.symm BE) (g.symm fk) cd bd bc ek (g.symm de) af ak ac ab ae) (fun dk=>c41 g CF BF EF (Ne.symm CE) (Ne.symm BE) (g.symm fk) bc ek af ac ab dk (g.symm cd) (g.symm bd) de)
lemma c43 {a b c d f:V}(DF:d≠ f)(CF:c≠ f)(CD:c≠ d)(bf:E b f)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CF DF) (fun cd=>g.four ab ac ad bc bd cd) (fun cf=>g.four ab ac af bc bf cf) (fun df=>g.four ab ad af bd bf df)
lemma c44 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(AK:a≠ k)(AE:a≠ e)(dk:E d k)(df:E d f)(de:E d e)(ck:E c k)(ce:E c e)(bf:E b f)(be:E b e)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AE AK EK) (fun ae=>g.four ab ac ae bc be ce) (fun ak=>c25 g (Ne.symm EF) (Ne.symm EK) (Ne.symm FK) de df dk ce ck be bf bc af ak ad ac ab) (fun ek=>g.spindle af ab (g.symm bf) ad (g.symm df) ce (g.symm bc) (g.symm be) ck ek dk)
lemma c45 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(ck:E c k)(cf:E c f)(ce:E c e)(cd:E c d)(bf:E b f)(be:E b e)(bd:E b d)(ak:E a k)(ae:E a e)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri DE DF EF) (fun de=>g.four ab ad ae bd be de) (fun df=>c44 g FK EK EF DK DE ck cf ce ak ae bf be (g.symm ab) df (g.symm cd) (g.symm ad) (g.symm bd)) (fun ef=>c44 g FK DK DF EK (Ne.symm DE) ck cf cd ak ad bf bd (g.symm ab) ef (g.symm ce) (g.symm ae) (g.symm be))
lemma c46 {a b c d e f k:V}(FK:f≠ k)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(BK:b≠ k)(BF:b≠ f)(BC:b≠ c)(AE:a≠ e)(AD:a≠ d)(ef:E e f)(dk:E d k)(ce:E c e)(cd:E c d)(be:E b e)(bd:E b d)(ak:E a k)(af:E a f)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AD AE DE) (fun ad=>c43 g CK BK BC dk (g.symm cd) (g.symm bd) ak ac ab ad) (fun ae=>c43 g CF BF BC ef (g.symm ce) (g.symm be) af ac ab ae) (fun de=>c45 g FK CK CF BK BF BC ak af ac ab ef (g.symm ce) (g.symm be) dk (g.symm cd) (g.symm bd) de)
lemma c47 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(AK:a≠ k)(AC:a≠ c)(fk:E f k)(ce:E c e)(cd:E c d)(bk:E b k)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri DE DK EK) (fun de=>c42 g BF CK EF (Ne.symm BE) DF (Ne.symm BD) AK AC fk bk (g.symm bc) (g.symm ce) (g.symm cd) de af ab ae ad) (fun dk=>c46 g (Ne.symm EF) CK DE DF BE BF BD AK AC (g.symm fk) ce dk (g.symm cd) bk bc ae af ad ab) (fun ek=>c46 g (Ne.symm DF) CK (Ne.symm DE) EF BD BF BE AK AC (g.symm fk) cd ek (g.symm ce) bk bc ad af ae ab)
lemma c48 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(dk:E d k)(df:E d f)(cd:E c d)(bf:E b f)(be:E b e)(bc:E b c)(ak:E a k)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CE CF EF) (fun ce=>g.four ab ac ae bc be ce) (fun cf=>c17 g EK FK (Ne.symm EF) CK CE dk (g.symm df) ak ae be bf (g.symm ab) cd cf (g.symm ac) (g.symm bc)) (fun ef=>c33 g FK EK CK CF CE dk (g.symm df) ef cd ak ae ac bf be bc (g.symm ab))
lemma c49 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(CD:c≠ d)(BD:b≠ d)(BC:b≠ c)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(df:E d f)(de:E d e)(ck:E c k)(ce:E c e)(bk:E b k)(bf:E b f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BC BD CD) (fun bc=>c48 g EF (Ne.symm FK) (Ne.symm EK) AF AE AK df de ad ce ck (g.symm ac) bf bk (g.symm ab) bc) (fun bd=>c48 g EK FK (Ne.symm EF) AK AE AF ck ce ac de df (g.symm ad) bk bf (g.symm ab) bd) (fun cd=>c48 g FK EK EF AK AF AE bk bf ab df de (g.symm ad) ck ce (g.symm ac) cd)
lemma c50 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CF:c≠ f)(BK:b≠ k)(BF:b≠ f)(BC:b≠ c)(AK:a≠ k)(AE:a≠ e)(AD:a≠ d)(ef:E e f)(ck:E c k)(cd:E c d)(be:E b e)(bd:E b d)(af:E a f)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BF BK FK) (fun bf=>c35 g EK DK DE FK (Ne.symm DF) AK AE AD ck cd (g.symm ef) ac af be bd bf (g.symm ab)) (fun bk=>c47 g (Ne.symm FK) (Ne.symm EK) DF DE DK CF AE AK AD BF BC ef ck cd af ac be bk bd (g.symm ab)) (fun fk=>c49 g (Ne.symm DE) (Ne.symm DK) (Ne.symm EK) CF BF BC AD AE AK (g.symm ef) fk cd ck bd be af ac ab)
lemma c51 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AD:a≠ d)(AC:a≠ c)(de:E d e)(cf:E c f)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ab:E a b):False:=
 split3 (g.tri CE CK EK) (fun ce=>c31 g FK DK DF EK EF BK BF BE CK CD AK AD AC (g.symm de) bd cf ce (g.symm bc) af ae ab) (fun ck=>c50 g DK EK FK (Ne.symm DF) (Ne.symm EF) CD AK AD AC BK BE BF (g.symm de) ck cf ae af bd bc (g.symm ab)) (fun ek=>c50 g FK CK DK DF (Ne.symm CD) EF BK BF BE AK AC AD cf ek (g.symm de) bc bd af ae ab)
lemma c52 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(BC:b≠ c)(AK:a≠ k)(AF:a≠ f)(AD:a≠ d)(ef:E e f)(cd:E c d)(bd:E b d)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BC BF CF) (fun bc=>c22 g FK EK DK DF DE CK CF CE BK BF BE AK AF AD ef cd bd bc ae ac ab) (fun bf=>c51 g CK EK (Ne.symm CE) FK (Ne.symm CF) DK DE DF BK BC BE AK AF AD (g.symm ef) (g.symm cd) bf bd ac ae ab) (fun cf=>c51 g BK EK (Ne.symm BE) FK (Ne.symm BF) DK DE DF CK (Ne.symm BC) CE AK AF AD (g.symm ef) (g.symm bd) cf cd ab ae ac)
lemma c53 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(AB:a≠ b)(ef:E e f)(bd:E b d)(bc:E b c)(ad:E a d)(ac:E a c):False:=
 split3 (g.tri AB AE BE) (fun ab=>c23 g FK EK DK DF DE CK CF CE CD BK BF BE AK AF AE ef bd bc ad ac ab) (fun ae=>c52 g FK EK BK BF BE DK DF DE CK CF CE CD AK AF AB ef (g.symm bd) (g.symm bc) ae ad ac) (fun be=>c52 g FK EK AK AF AE DK DF DE CK CF CE CD BK BF (Ne.symm AB) ef (g.symm ad) (g.symm ac) be bd bc)
lemma c54 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(dk:E d k)(de:E d e)(ck:E c k)(cf:E c f)(bf:E b f)(be:E b e)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri EF EK FK) (fun ef=>g.four ab ae af be bf ef) (fun ek=>g.spindle bf (g.symm ab) (g.symm af) bc (g.symm cf) de (g.symm ad) (g.symm ae) dk ek ck) (fun fk=>g.spindle ae ab (g.symm be) ad (g.symm de) cf (g.symm bc) (g.symm bf) ck fk dk)
lemma c55 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(CK:c≠ k)(CD:c≠ d)(df:E d f)(de:E d e)(cf:E c f)(ce:E c e)(bk:E b k)(be:E b e)(bc:E b c)(ak:E a k)(af:E a f)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>c54 g FK EK EF bk be ak af df de (g.symm ad) cf ce (g.symm bc) cd) (fun ck=>c40 g (Ne.symm EF) (Ne.symm EK) (Ne.symm FK) (g.symm de) (g.symm df) ce ck ad af ak be bk bc (g.symm ab)) (fun dk=>c40 g EF (Ne.symm FK) (Ne.symm EK) (g.symm cf) (g.symm ce) df dk bc be bk af ak ad ab)
lemma c56 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DE:d≠ e)(CF:c≠ f)(CE:c≠ e)(df:E d f)(ck:E c k)(cd:E c d)(bf:E b f)(be:E b e)(bd:E b d)(ak:E a k)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri EF EK FK) (fun ef=>c7 g DK EK (Ne.symm DE) ck (g.symm cd) df ef ak ac ae bf bd be (g.symm ab)) (fun ek=>c7 g CF EF (Ne.symm CE) df cd ck ek bf bd be ak ac ae ab) (fun fk=>c55 g CE (Ne.symm EF) (Ne.symm CF) (Ne.symm EK) DE DK (g.symm ck) (g.symm fk) (g.symm cd) df be bf bd ae ac ak ab)
lemma c57 {a b c d e f k:V}(FK:f≠ k)(AK:a≠ k)(AF:a≠ f)(ef:E e f)(df:E d f)(de:E d e)(ck:E c k)(bk:E b k)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>g.four ad ae af de df ef) (fun ak=>g.four ab ac ak bc bk ck) (fun fk=>g.spindle de (g.symm ad) (g.symm ae) df ef bc (g.symm ab) (g.symm ac) bk ck fk)
lemma c58 {a b c d e f k:V}(FK:f≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(ek:E e k)(cf:E c f)(ce:E c e)(cd:E c d)(bk:E b k)(be:E b e)(bd:E b d)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri DE DF EF) (fun de=>c57 g (Ne.symm FK) DF DK bk ek (g.symm be) cf af ac (g.symm bd) de (g.symm cd) (g.symm ad)) (fun df=>g.four ac ad af cd cf df) (fun ef=>c54 g FK DK DF bk bd ek ef cf cd ce af ad ab ac)
lemma c59 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(CF:c≠ f)(CE:c≠ e)(dk:E d k)(ck:E c k)(cd:E c d)(bf:E b f)(be:E b e)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri CE CF EF) (fun ce=>c58 g FK DF EK EF (Ne.symm DE) dk af ad ae ck cd ce bf be (g.symm ab) bc) (fun cf=>c58 g EK DE FK (Ne.symm EF) (Ne.symm DF) dk ae ad af ck cd cf be bf (g.symm ab) bc) (fun ef=>g.four ab ae af be bf ef)
lemma c60 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(BK:b≠ k)(BE:b≠ e)(BC:b≠ c)(df:E d f)(ce:E c e)(cd:E c d)(bf:E b f)(bd:E b d)(ak:E a k)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BC BK CK) (fun bc=>c3 g FK EK DK DE CK CF BK BE df ak ae ce cd (g.symm ac) bf bd (g.symm ab) bc) (fun bk=>c56 g (Ne.symm EF) (Ne.symm EK) (Ne.symm FK) DE DK CF CK df ce cd bf bk bd ae ak ac ab) (fun ck=>c59 g (Ne.symm FK) EF EK BK BE DK DE bf df (g.symm bd) ck ce cd ak ae ab ac)
lemma c61 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CF:c≠ f)(BK:b≠ k)(BE:b≠ e)(BD:b≠ d)(AK:a≠ k)(AE:a≠ e)(AC:a≠ c)(de:E d e)(ce:E c e)(cd:E c d)(bf:E b f)(bc:E b c)(af:E a f)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri AC AK CK) (fun ac=>c4 g FK EK DK DF BK BE BD CK CF AK AE de bf ce cd (g.symm bc) af ad ab ac) (fun ak=>c60 g EK FK (Ne.symm EF) CK CF BK BE DK DF (Ne.symm BD) ce bf bc de (g.symm cd) ak af ab ad) (fun ck=>c60 g FK EK EF AK AE DK DF BK BE BD af de (g.symm ad) bf (g.symm ab) ck ce cd (g.symm bc))
lemma c62 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(AD:a≠ d)(ef:E e f)(df:E d f)(bd:E b d)(bc:E b c)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>c21 g EK FK DK DE AK AF AD CK CE CF BK BE BF (g.symm ef) df ae cd (g.symm ac) bd (g.symm ab) bc) (fun ce=>c21 g DK FK EK (Ne.symm DE) BK BF BE CK CD CF AK AD AF (g.symm df) ef bd ce (g.symm bc) ae ab ac) (fun de=>c61 g CK FK (Ne.symm CF) EK (Ne.symm CE) DK (Ne.symm CD) BK BF BE AK AF AD ef df de bc bd ac ae ab)
lemma c63 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(BK:b≠ k)(BE:b≠ e)(BC:b≠ c)(AK:a≠ k)(AD:a≠ d)(AC:a≠ c)(AB:a≠ b)(ce:E c e)(cd:E c d)(bf:E b f)(bd:E b d)(af:E a f)(ae:E a e):False:=
 split3 (g.tri AB AC BC) (fun ab=>c62 g CK EK DK DE FK (Ne.symm CF) (Ne.symm EF) (Ne.symm DF) BK BC BE AK AC AD (g.symm ce) (g.symm cd) bd bf ae af ab) (fun ac=>c62 g BK FK DK DF EK (Ne.symm BE) EF (Ne.symm DE) CK (Ne.symm BC) CF AK AB AD (g.symm bf) (g.symm bd) cd ce af ae ac) (fun bc=>c62 g AK FK EK EF DK (Ne.symm AD) DF DE CK (Ne.symm AC) CF BK (Ne.symm AB) BE (g.symm af) (g.symm ae) ce cd bf bd bc)
lemma c64 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(fk:E f k)(de:E d e)(cf:E c f)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BE BF EF) (fun be=>g.four ab ad ae bd be de) (fun bf=>c32 g EK DK CK CE CD BK BE fk de cf ae ad ac bf bd bc (g.symm ab)) (fun ef=>c34 g BK DK EK (Ne.symm BE) CK CD CE fk (g.symm bd) ef (g.symm de) cf (g.symm bc) ab ad ae ac)
lemma c65 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BE:b≠ e)(fk:E f k)(ef:E e f)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>g.four ab ac ad bc bd cd) (fun ce=>c64 g DK DF BK EK (Ne.symm DE) (Ne.symm BE) CK CF CD fk bd ef (g.symm bc) ce ad ab ae ac) (fun de=>c64 g CK CF BK EK (Ne.symm CE) (Ne.symm BE) DK DF (Ne.symm CD) fk bc ef (g.symm bd) de ac ab ae ad)
lemma c66 {a b c d f:V}(DF:d≠ f)(CF:c≠ f)(CD:c≠ d)(bf:E b f)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CF DF) (fun cd=>g.four ab ac ad bc bd cd) (fun cf=>g.four ab ac af bc bf cf) (fun df=>g.four ab ad af bd bf df)
lemma c67 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DF:d≠ f)(CF:c≠ f)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(fk:E f k)(de:E d e)(ck:E c k)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CF DF) (fun cd=>g.four ab ac ad bc bd cd) (fun cf=>c5 g EK (Ne.symm EF) BK BE BF de fk bd ck cf (g.symm bc) ae ad af ab ac) (fun df=>c66 g (Ne.symm EF) BE BF de df (g.symm bd) ae af ab ad)
lemma c68 {a b c d e f k:V}(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BF:b≠ f)(BE:b≠ e)(fk:E f k)(ek:E e k)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>g.four ab ac ad bc bd cd) (fun ce=>c67 g DK DF BF EF (Ne.symm BE) CK CF CD fk bd ek (g.symm bc) ce af ad ab ae ac) (fun de=>c67 g CK CF BF EF (Ne.symm BE) DK DF (Ne.symm CD) fk bc ek (g.symm bd) de af ac ab ae ad)
lemma c69 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(dk:E d k)(cd:E c d)(bk:E b k)(bf:E b f)(be:E b e)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c):False:=
 split3 (g.tri DE DF EF) (fun de=>c45 g (Ne.symm FK) EF EK CF CK CE bf bk be bc dk de (g.symm cd) af ae ac ad) (fun df=>c45 g (Ne.symm EK) (Ne.symm EF) FK CE CK CF be bk bf bc dk df (g.symm cd) ae af ac ad) (fun ef=>c41 g FK EK CK CF CE dk ef cd bk bf be ad af ae ac)
lemma c70 {a b c d e f k:V}(FK:f≠ k)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CF:c≠ f)(BK:b≠ k)(BF:b≠ f)(ek:E e k)(ef:E e f)(de:E d e)(cd:E c d)(bd:E b d)(bc:E b c)(ak:E a k)(af:E a f)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BF BK FK) (fun bf=>c33 g DK CK FK (Ne.symm DF) (Ne.symm CF) ek de cd (g.symm ef) ak ac af bd bc bf (g.symm ab)) (fun bk=>c33 g DF CF (Ne.symm FK) (Ne.symm DK) (Ne.symm CK) ef de cd (g.symm ek) af ac ak bd bc bk (g.symm ab)) (fun fk=>g.spindle bc (g.symm ab) (g.symm ac) bd cd fk (g.symm af) (g.symm ak) (g.symm ef) (g.symm ek) de)
lemma c71 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(BE:b≠ e)(BD:b≠ d)(ce:E c e)(cd:E c d)(bk:E b k)(bf:E b f)(bc:E b c)(ak:E a k)(af:E a f)(ae:E a e)(ad:E a d):False:=
 split3 (g.tri BD BE DE) (fun bd=>c69 g (Ne.symm EK) (Ne.symm EF) FK CK CF DE DK DF ce (g.symm cd) ae ak af ad bk bf bc bd) (fun be=>c69 g (Ne.symm DK) (Ne.symm DF) FK CK CF (Ne.symm DE) EK EF cd (g.symm ce) ad ak af ae bk bf bc be) (fun de=>c70 g FK CK CF EK EF DK DF bk bf (g.symm bc) (g.symm ce) (g.symm cd) de ak af ae ad)
lemma c72 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(BC:b≠ c)(AK:a≠ k)(AF:a≠ f)(ef:E e f)(df:E d f)(ck:E c k)(bk:E b k)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>c68 g BC EK (Ne.symm CE) (Ne.symm BE) DK (Ne.symm CD) (Ne.symm BD) DE (Ne.symm CF) (Ne.symm BF) ck bk (g.symm ef) (g.symm df) ac ab ae ad af) (fun ak=>c68 g DE CF CE CD BF BE BD BC (Ne.symm EK) (Ne.symm DK) ef df (g.symm ck) (g.symm bk) ae ad ac ab ak) (fun fk=>c71 g DE CE CD BE BD BC (Ne.symm EK) (Ne.symm DK) (Ne.symm CF) (Ne.symm BF) (g.symm ck) (g.symm bk) (g.symm ef) (g.symm df) fk ae ad ac ab)
lemma c73 {a b c d e f k:V}(EF:e≠ f)(DK:d≠ k)(CK:c≠ k)(CD:c≠ d)(BF:b≠ f)(BE:b≠ e)(AF:a≠ f)(AE:a≠ e)(fk:E f k)(ek:E e k)(de:E d e)(cf:E c f)(bd:E b d)(bc:E b c)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>g.four ab ac ad bc bd cd) (fun ck=>c12 g (Ne.symm EF) BE BF AE AF (g.symm ek) (g.symm fk) de bd ad ab cf ck (g.symm bc) (g.symm ac)) (fun dk=>c12 g EF BF BE AF AE (g.symm fk) (g.symm ek) cf bc ac ab de dk (g.symm bd) (g.symm ad))
lemma c74 {a b c d e f k:V}(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(AK:a≠ k)(AB:a≠ b)(fk:E f k)(ek:E e k)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c):False:=
 split3 (g.tri CD CK DK) (fun cd=>c73 g EF BK AK AB DF DE CF CE fk ek be af (g.symm bd) (g.symm ad) (g.symm bc) (g.symm ac) cd) (fun ck=>c49 g (Ne.symm DF) (Ne.symm DE) EF BK AK AB CD CF CE (g.symm fk) (g.symm ek) bd be ad af ck (g.symm bc) (g.symm ac)) (fun dk=>c49 g (Ne.symm CF) (Ne.symm CE) EF BK AK AB (Ne.symm CD) DF DE (g.symm fk) (g.symm ek) bc be ac af dk (g.symm bd) (g.symm ad))
lemma c75 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CF:c≠ f)(CD:c≠ d)(BK:b≠ k)(BE:b≠ e)(BD:b≠ d)(BC:b≠ c)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(fk:E f k)(de:E d e)(ce:E c e)(bf:E b f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AE AK EK) (fun ae=>c65 g BK DK DF (Ne.symm BD) CK CF (Ne.symm BC) CD EK (Ne.symm BE) fk bf (g.symm de) (g.symm ce) ab ad ac ae) (fun ak=>c72 g EF DF CF CD (Ne.symm EK) (Ne.symm DK) (Ne.symm CK) BE BD BC BK AF AE de ce (g.symm fk) bf ad ac ak ab) (fun ek=>c74 g (Ne.symm BK) DF (Ne.symm BD) DK CF (Ne.symm BC) CK CD EF AF AE bf (g.symm fk) ek (g.symm de) (g.symm ce) ab ad ac)
lemma c76 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DF:d≠ f)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(AK:a≠ k)(AE:a≠ e)(fk:E f k)(de:E d e)(ck:E c k)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CF DF) (fun cd=>g.four ab ac ad bc bd cd) (fun cf=>c2 g (Ne.symm EK) AE AK fk de ck cf be bd af ad ac ab) (fun df=>c16 g EK CE (Ne.symm EF) (Ne.symm CF) AK AE ck fk de df be bc bd ac af ad ab)
lemma c77 {a b c d e f k:V}(FK:f≠ k)(CF:c≠ f)(BK:b≠ k)(BF:b≠ f)(BC:b≠ c)(ek:E e k)(df:E d f)(ck:E c k)(ce:E c e)(be:E b e)(bd:E b d)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BC BF CF) (fun bc=>c2 g (Ne.symm FK) BF BK ek df ck ce af ad be bd bc (g.symm ab)) (fun bf=>g.four ab ad af bd bf df) (fun cf=>c7 g BK FK (Ne.symm BF) ek be bd (g.symm df) ck ce cf ad ab af ac)
lemma c78 {a b c d e f k:V}(FK:f≠ k)(EF:e≠ f)(DK:d≠ k)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BD:b≠ d)(ek:E e k)(df:E d f)(de:E d e)(ck:E c k)(be:E b e)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BD BK DK) (fun bd=>c16 g FK CF EF (Ne.symm CE) BK BF ck ek df de af ac ad bc be bd (g.symm ab)) (fun bk=>c7 g EF CF CE df (g.symm de) ek ck af ad ac bk be bc (g.symm ab)) (fun dk=>c55 g BF (Ne.symm FK) (Ne.symm BK) CF EF (Ne.symm CE) (g.symm bc) ck (g.symm be) ek df dk de af ab ac ad)
lemma c79 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(CF:c≠ f)(BK:b≠ k)(BE:b≠ e)(BD:b≠ d)(AF:a≠ f)(AE:a≠ e)(AC:a≠ c)(fk:E f k)(de:E d e)(ce:E c e)(cd:E c d)(bf:E b f)(bc:E b c)(ak:E a k)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri AC AF CF) (fun ac=>c76 g EF EK DK BK BE BD AF AE (g.symm fk) de bf ce cd (g.symm bc) ak ad ab ac) (fun af=>c77 g (Ne.symm EK) DK BE BK BD ce fk de (g.symm cd) bc bf ak af ad ab) (fun cf=>c78 g EK AE DK (Ne.symm EF) (Ne.symm AF) BK BE BD ak de (g.symm ad) fk (g.symm ab) bf ce cd cf (g.symm bc))
lemma c80 {a b c d e f k:V}(EK:e≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BE:b≠ e)(AF:a≠ f)(AD:a≠ d)(fk:E f k)(ef:E e f)(dk:E d k)(bd:E b d)(bc:E b c)(ae:E a e)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>c73 g (Ne.symm EK) DF AF AD CE CK BE BK ef (g.symm fk) dk ae cd (g.symm ac) bd (g.symm ab) bc) (fun ce=>c73 g (Ne.symm DF) EK BK BE CD CF AD AF dk fk ef bd ce (g.symm bc) ae ab ac) (fun de=>c79 g CK CF BK AF EK (Ne.symm CE) (Ne.symm BE) DF (Ne.symm CD) (Ne.symm AD) fk bc ac ab ef (g.symm ae) dk (g.symm bd) de)
lemma c81 {a b c d e f:V}(EF:e≠ f)(BF:b≠ f)(BE:b≠ e)(df:E d f)(de:E d e)(ce:E c e)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BE BF EF) (fun be=>g.four ab ac ae bc be ce) (fun bf=>g.four ab ad af bd bf df) (fun ef=>g.four ad ae af de df ef)
lemma c82 {a b c d e f k:V}(FK:f≠ k)(AK:a≠ k)(AF:a≠ f)(ek:E e k)(df:E d f)(cf:E c f)(cd:E c d)(bk:E b k)(be:E b e)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>g.four ac ad af cd cf df) (fun ak=>g.four ab ae ak be bk ek) (fun fk=>g.spindle cd (g.symm ac) (g.symm ad) cf df be (g.symm ab) (g.symm ae) bk ek fk)
lemma c83 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(BK:b≠ k)(BF:b≠ f)(AK:a≠ k)(AE:a≠ e)(dk:E d k)(de:E d e)(ck:E c k)(cf:E c f)(be:E b e)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AE AK EK) (fun ae=>g.four ab ad ae bd be de) (fun ak=>c81 g (Ne.symm FK) BF BK cf ck dk bc bd af ak ac ad ab) (fun ek=>c82 g (Ne.symm FK) BF BK cf ek dk de af ac bc be bd (g.symm ab))
lemma c84 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CF:c≠ f)(CD:c≠ d)(AK:a≠ k)(AE:a≠ e)(fk:E f k)(ef:E e f)(de:E d e)(ce:E c e)(bk:E b k)(bd:E b d)(bc:E b c)(af:E a f)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CF DF) (fun cd=>g.four ab ac ad bc bd cd) (fun cf=>c83 g DK EK CK CD AK AE fk (g.symm ef) bk bd ce cf (g.symm bc) ad af ab ac) (fun df=>c83 g CK EK DK (Ne.symm CD) AK AE fk (g.symm ef) bk bc de df (g.symm bd) ac af ab ad)
lemma c85 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(DE:d≠ e)(CF:c≠ f)(BF:b≠ f)(BC:b≠ c)(fk:E f k)(ef:E e f)(df:E d f)(ck:E c k)(cd:E c d)(bk:E b k)(be:E b e)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BC BF CF) (fun bc=>c15 g DE (Ne.symm EK) (Ne.symm DK) ef df (g.symm fk) cd ck be bk bc ae ad ac ab) (fun bf=>c40 g DK EK (Ne.symm DE) (g.symm ck) (g.symm cd) fk (g.symm ef) ac ad ae bk be bf (g.symm ab)) (fun cf=>c40 g EK DK DE (g.symm bk) (g.symm be) fk (g.symm df) ab ae ad ck cd cf (g.symm ac))
lemma c86 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DF:d≠ f)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BD:b≠ d)(ef:E e f)(dk:E d k)(de:E d e)(cd:E c d)(be:E b e)(bc:E b c)(ak:E a k)(af:E a f)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BF BK FK) (fun bf=>c33 g EK FK CK CE CF dk (g.symm de) (g.symm ef) cd ak af ac be bf bc (g.symm ab)) (fun bk=>c84 g DF (Ne.symm FK) (Ne.symm EK) CF CE CK BF BD ef de (g.symm dk) cd af ak ac be bk bc (g.symm ab)) (fun fk=>c85 g CE (Ne.symm EK) (Ne.symm CK) (Ne.symm DF) BD BF de cd (g.symm dk) (g.symm ef) fk be bc ac ak af ab)
lemma c87 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(AK:a≠ k)(AF:a≠ f)(ef:E e f)(dk:E d k)(cf:E c f)(bk:E b k)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AF AK FK) (fun af=>c67 g EK (Ne.symm DE) (Ne.symm DF) BD BF CK CD CE dk (g.symm ef) bk cf (g.symm bc) ad ae af ab ac) (fun ak=>c67 g DF DE (Ne.symm EK) CE CK BF BE BD ef (g.symm dk) cf bk bc ae ad ak ac ab) (fun fk=>c86 g DE (Ne.symm EK) (Ne.symm DF) CE CD CK BE BD BF (g.symm dk) (g.symm ef) fk cf bk bc ae ad ac ab)
lemma c88 {a b c d e f k:V}(EK:e≠ k)(DF:d≠ f)(CK:c≠ k)(CE:c≠ e)(BF:b≠ f)(BD:b≠ d)(fk:E f k)(ef:E e f)(dk:E d k)(cd:E c d)(be:E b e)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BD BF DF) (fun bd=>g.four ab ac ad bc bd cd) (fun bf=>c11 g EK CK CE dk fk ef cd bf be bc ad ae ac ab) (fun df=>c7 g EK CK CE fk ef (g.symm be) (g.symm bc) dk df (g.symm cd) ab ae ac ad)
lemma c89 {a b c d e f k:V}(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BE:b≠ e)(BD:b≠ d)(fk:E f k)(ek:E e k)(cd:E c d)(bf:E b f)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri BD BE DE) (fun bd=>g.four ab ac ad bc bd cd) (fun be=>c76 g DK DF CF EF (Ne.symm DE) (Ne.symm CE) BK BD fk cd ek ad ac ae bf bc be (g.symm ab)) (fun de=>c88 g BK EF DK (Ne.symm BD) CF CE fk bf ek de (g.symm bc) cd ab ae ad ac)
lemma c90 {a b c d e f k:V}(FK:f≠ k)(DE:d≠ e)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(AK:a≠ k)(AF:a≠ f)(ek:E e k)(ef:E e f)(df:E d f)(ck:E c k)(bd:E b d)(bc:E b c)(ae:E a e)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>g.four ab ac ad bc bd cd) (fun ce=>c17 g (Ne.symm FK) BF BK AF AK df bd ef ek ck (g.symm bc) ce ad ab ae ac) (fun de=>c17 g FK BK BF AK AF ck bc ek ef df (g.symm bd) de ac ab ae ad)
lemma c91 {a b c d e f k:V}(EK:e≠ k)(DK:d≠ k)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(ef:E e f)(df:E d f)(de:E d e)(cf:E c f)(bk:E b k)(bd:E b d)(bc:E b c)(ak:E a k)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri CD CK DK) (fun cd=>c27 g EK CK CE ef ak bk (g.symm ab) df de cf (g.symm ac) (g.symm bc) cd) (fun ck=>g.four ab ac ak bc bk ck) (fun dk=>c40 g (Ne.symm CE) (Ne.symm CK) (Ne.symm EK) cf ef ac ak df de dk bc bk (g.symm ab) bd)
lemma c92 {a b c d e f k:V}(EF:e≠ f)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(BK:b≠ k)(AK:a≠ k)(AC:a≠ c)(AB:a≠ b)(fk:E f k)(ek:E e k)(ce:E c e)(cd:E c d)(bf:E b f)(bd:E b d)(bc:E b c)(af:E a f)(ae:E a e)(ad:E a d):False:=
 split3 (g.tri DE DF EF) (fun de=>c33 g BK CK AK AB AC fk bf (g.symm bc) af ek (g.symm ce) (g.symm ae) (g.symm bd) (g.symm cd) (g.symm ad) de) (fun df=>c33 g CK BK AK AC AB ek ce bc ae fk (g.symm bf) (g.symm af) (g.symm cd) (g.symm bd) (g.symm ad) df) (fun ef=>c91 g CK BK AK AC AB cd bd bc ad fk (g.symm bf) (g.symm af) ek (g.symm ae) ef)
lemma c93 {a b c d e f k:V}(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(CK:c≠ k)(CD:c≠ d)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(fk:E f k)(df:E d f)(de:E d e)(ce:E c e)(bk:E b k)(bc:E b c)(ad:E a d)(ac:E a c)(ab:E a b):False:=
 split3 (g.tri AE AK EK) (fun ae=>c88 g BF DK EF (Ne.symm BE) CK CD (g.symm fk) bk df (g.symm de) (g.symm bc) ce ab ad ae ac) (fun ak=>c90 g (Ne.symm EF) (Ne.symm DK) CD CK BE BF AE AF de df (g.symm fk) ce bk bc ad ak ac ab) (fun ek=>c92 g (Ne.symm DK) CD CK BF AF EF (Ne.symm BE) (Ne.symm AE) df (g.symm fk) bk bc ad ac ab (g.symm de) ek (g.symm ce))
lemma c94 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DF:d≠ f)(DE:d≠ e)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BD:b≠ d)(AK:a≠ k)(AE:a≠ e)(AC:a≠ c)(ef:E e f)(dk:E d k)(ck:E c k)(be:E b e)(bc:E b c)(af:E a f)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri AC AE CE) (fun ac=>c87 g (Ne.symm EK) DE FK (Ne.symm DF) CE CD CF BK BD BF AE AK dk (g.symm ef) ck be bc ad af ac ab) (fun ae=>c89 g (Ne.symm CD) FK (Ne.symm CF) (Ne.symm DF) (Ne.symm CE) (Ne.symm DE) BK BD BF ck dk ef bc be ad af ae ab) (fun ce=>c93 g FK (Ne.symm DF) AK EK (Ne.symm AE) CD CF BK BD BF dk ad af ef ck ce (g.symm ab) be bc)
lemma c95 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CE:c≠ e)(BF:b≠ f)(BD:b≠ d)(BC:b≠ c)(AE:a≠ e)(AD:a≠ d)(AC:a≠ c)(AB:a≠ b)(de:E d e)(cf:E c f)(cd:E c d)(bk:E b k)(be:E b e)(ak:E a k)(af:E a f):False:=
 split3 (g.tri AB AC BC) (fun ab=>c80 g (Ne.symm DF) (Ne.symm CE) EF (Ne.symm DK) (Ne.symm CK) (Ne.symm FK) (Ne.symm EK) BD BF AC AE cd (g.symm cf) (g.symm de) be bk af ak ab) (fun ac=>c80 g (Ne.symm EK) (Ne.symm BD) DK (Ne.symm EF) (Ne.symm BF) FK (Ne.symm DF) CE CK AB AD be (g.symm bk) de cd cf ak af ac) (fun bc=>c94 g (Ne.symm AE) (Ne.symm AD) (Ne.symm EK) (Ne.symm DK) (Ne.symm EF) (Ne.symm DF) FK (Ne.symm AC) CE CK (Ne.symm AB) BD BF de (g.symm ak) (g.symm af) cd cf be bk bc)
lemma c96 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(AK:a≠ k)(AF:a≠ f)(AD:a≠ d)(AB:a≠ b)(ef:E e f)(dk:E d k)(bd:E b d)(bc:E b c)(ae:E a e)(ac:E a c):False:=
 split3 (g.tri CF CK FK) (fun cf=>c75 g EK (Ne.symm DE) FK (Ne.symm DF) AK AD AF BK BE BF (Ne.symm AB) CK CD CE dk (g.symm ef) ae bd cf (g.symm ac) (g.symm bc)) (fun ck=>c75 g DF DE (Ne.symm FK) (Ne.symm EK) BF BE BK AF AD AK AB CF CE CD ef (g.symm dk) bd ae ck (g.symm bc) (g.symm ac)) (fun fk=>c95 g (Ne.symm CE) (Ne.symm CD) DE (Ne.symm CK) (Ne.symm EK) (Ne.symm CF) (Ne.symm DF) BE BK BF AD AK AF AB (g.symm dk) (g.symm ef) fk bc bd ac ae)
lemma c97 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(CK:c≠ k)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(AC:a≠ c)(de:E d e)(cf:E c f)(bc:E b c)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri EF EK FK) (fun ef=>c63 g BK DK (Ne.symm BD) FK (Ne.symm BF) (Ne.symm DF) EK (Ne.symm BE) CK CD CE AK AF AE AC (g.symm de) ef (g.symm bc) cf ab ad) (fun ek=>c96 g FK CK EF (Ne.symm CE) AK AF AC AE DK DF (Ne.symm CD) BK BF BE BD cf ek de (g.symm ad) bc (g.symm ab)) (fun fk=>c96 g EK DK (Ne.symm EF) (Ne.symm DF) BK BE BD BF CK CE CD AK AE AF AC de fk cf (g.symm bc) ad ab)
lemma c98 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(AC:a≠ c)(ef:E e f)(bc:E b c)(ad:E a d)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>c53 g FK EK DK DF DE BK BF BE BD CK CF CE AK AF AE AC ef cd (g.symm bc) ad ab) (fun ce=>c97 g FK DK DF AK AF EK (Ne.symm DE) (Ne.symm AE) CK CF CD (Ne.symm AC) BK BF BD BE ad ef ce (g.symm ab) bc) (fun de=>c97 g FK CK CF BK BF EK (Ne.symm CE) (Ne.symm BE) DK DF (Ne.symm CD) (Ne.symm BD) AK AF AC AE bc ef de ab ad)
lemma c99 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(BK:b≠ k)(BF:b≠ f)(BD:b≠ d)(BC:b≠ c)(AK:a≠ k)(AE:a≠ e)(AD:a≠ d)(AC:a≠ c)(AB:a≠ b)(cd:E c d)(be:E b e)(af:E a f):False:=
 split3 (g.tri AB AC BC) (fun ab=>c98 g DK CK FK (Ne.symm DF) (Ne.symm CF) EK (Ne.symm DE) (Ne.symm CE) EF BK BD BC BF AK AD AC AE cd be af ab) (fun ac=>c98 g EK BK FK (Ne.symm EF) (Ne.symm BF) DK DE (Ne.symm BD) DF CK CE (Ne.symm BC) CF AK AE AB AD be cd af ac) (fun bc=>c98 g FK AK EK EF (Ne.symm AE) DK DF (Ne.symm AD) DE CK CF (Ne.symm AC) CE BK BF (Ne.symm AB) BD af cd be bc)
lemma c100 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(AC:a≠ c)(AB:a≠ b)(bc:E b c)(ad:E a d):False:=
 split3 (g.tri EF EK FK) (fun ef=>c99 g DK CK CD FK (Ne.symm DF) (Ne.symm CF) EK (Ne.symm DE) (Ne.symm CE) BK BD BF BE AK AC AF AE AB ef bc ad) (fun ek=>c99 g DF CF CD (Ne.symm FK) (Ne.symm DK) (Ne.symm CK) EF (Ne.symm DE) (Ne.symm CE) BF BD BK BE AF AC AK AE AB ek bc ad) (fun fk=>c99 g DE CE CD (Ne.symm EK) (Ne.symm DK) (Ne.symm CK) (Ne.symm EF) (Ne.symm DF) (Ne.symm CF) BE BD BK BF AE AC AK AF AB fk bc ad)
lemma c101 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(BC:b≠ c)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(AD:a≠ d)(AC:a≠ c)(ab:E a b):False:=
 split3 (g.tri CD CE DE) (fun cd=>c100 g FK EK EF BK BF BE DK DF DE (Ne.symm BD) CK CF CE (Ne.symm BC) AK AF AE AD AC cd ab) (fun ce=>c100 g FK DK DF BK BF BD EK EF (Ne.symm DE) (Ne.symm BE) CK CF CD (Ne.symm BC) AK AF AD AE AC ce ab) (fun de=>c100 g FK CK CF BK BF BC EK EF (Ne.symm CE) (Ne.symm BE) DK DF (Ne.symm CD) (Ne.symm BD) AK AF AC AE AD de ab)
lemma c102 {a b c d e f k:V}(FK:f≠ k)(EK:e≠ k)(EF:e≠ f)(DK:d≠ k)(DF:d≠ f)(DE:d≠ e)(CK:c≠ k)(CF:c≠ f)(CE:c≠ e)(CD:c≠ d)(BK:b≠ k)(BF:b≠ f)(BE:b≠ e)(BD:b≠ d)(BC:b≠ c)(AK:a≠ k)(AF:a≠ f)(AE:a≠ e)(AD:a≠ d)(AC:a≠ c)(AB:a≠ b):False:=
 split3 (g.tri AB AC BC) (fun ab=>c101 g FK EK EF DK DF DE CK CF CE CD BK BF BE BD BC AK AF AE AD AC ab) (fun ac=>c101 g FK EK EF DK DF DE BK BF BE BD CK CF CE CD (Ne.symm BC) AK AF AE AD AB ac) (fun bc=>c101 g FK EK EF DK DF DE AK AF AE AD CK CF CE CD (Ne.symm AC) BK BF BE BD (Ne.symm AB) bc)
end
lemma Avoids.seven (g:Avoids E) (f:Fin 7→ V):
   ∃ i j k:Fin 7,i≠ j∧i≠ k∧j≠ k∧ ¬ E (f i) (f j)∧
     ¬ E (f i) (f k)∧ ¬ E (f j) (f k):=by
 apply Classical.byContradiction
 intro h
 let R:Fin 7→ Fin 7→ Prop:=fun i j=>E (f i) (f j)
 have q:Forced R:=by
   refine { symm:= ?_,four:= ?_,spindle:= ?_,tri:= ?_ }
   · intro i j ij
     exact g.symm ij
   · intro a b c d ab ac ad bc bd cd
     exact g.four ab ac ad bc bd cd
   · intro x y z a b c d ab ax bx ay by' cd cx dx cz dz yz
     exact g.spindle ab ax bx ay by' cd cx dx cz dz yz
   · intro i j k ij ik jk
     by_cases a:E (f i) (f j)
     · exact Or.inl a
     by_cases b:E (f i) (f k)
     · exact Or.inr (Or.inl b)
     by_cases c:E (f j) (f k)
     · exact Or.inr (Or.inr c)
     exact False.elim (h ⟨i,j,k,ij,ik,jk,a,b,c⟩)
 exact c102 q
   (show (5:Fin 7)≠6 by decide) (show (4:Fin 7)≠6 by decide) (show (4:Fin 7)≠5 by decide)
   (show (3:Fin 7)≠6 by decide) (show (3:Fin 7)≠5 by decide) (show (3:Fin 7)≠4 by decide)
   (show (2:Fin 7)≠6 by decide) (show (2:Fin 7)≠5 by decide) (show (2:Fin 7)≠4 by decide)
   (show (2:Fin 7)≠3 by decide) (show (1:Fin 7)≠6 by decide) (show (1:Fin 7)≠5 by decide)
   (show (1:Fin 7)≠4 by decide) (show (1:Fin 7)≠3 by decide) (show (1:Fin 7)≠2 by decide)
   (show (0:Fin 7)≠6 by decide) (show (0:Fin 7)≠5 by decide) (show (0:Fin 7)≠4 by decide)
   (show (0:Fin 7)≠3 by decide) (show (0:Fin 7)≠2 by decide) (show (0:Fin 7)≠1 by decide)
lemma seven (g:Good E T) (f:Fin 7→ V):
   ∃ i j k:Fin 7,i≠ j∧i≠ k∧j≠ k∧ ¬ E (f i) (f j)∧
     ¬ E (f i) (f k)∧ ¬ E (f j) (f k):=
 g.avoids.seven f
end E8.Graph
end

-- Injections
section
namespace E8.Constr
open E8.Graph E8.Pruning
universe u v w z u' v' w'
variable {P:Type u} {L:Type v} {I:Type w} {X:Type z}
def rangeP (f:P→ L) (x:L):Prop:= ∃ i,f i=x
def paint (f:P→ L) (E:P→ P→ Prop) (x y:L):Prop:=
 ∃ i j,f i=x∧f j=y∧E i j
def paintTip (f:P→ L) (T:P→ P→ Prop) (x y:L):Prop:=
 x=y∨paint f T x y
lemma z94 {f:P→ L} {E:P→ P→ Prop} {x y:L}
   (h:paint f E x y):rangeP f x∧rangeP f y:=by
 obtain ⟨i,j,hi,hj,_⟩:=h
 exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
lemma z95 {f:P→ L} {T:P→ P→ Prop} {x y:L}
   (hne:x≠ y) (h:paintTip f T x y):rangeP f x∧rangeP f y:=
 z94 (Or.resolve_left h hne)
lemma z96 {f:P→ L} (hf: ∀ {i j},f i=f j→ i=j)
   {E:P→ P→ Prop} {x y:P}:paint f E (f x) (f y)↔ E x y:=by
 constructor
 · rintro ⟨i,j,hi,hj,e⟩
   obtain rfl:=hf hi
   obtain rfl:=hf hj
   exact e
 · exact fun h=>⟨x,y,rfl,rfl,h⟩
lemma z97 {f:P→ L} (hf: ∀ {i j},f i=f j→ i=j)
   {E T:P→ P→ Prop} (g:Good E T) {x y:P}:
   paintTip f T (f x) (f y)↔ T x y:=by
 constructor
 · rintro (he | h)
   · exact (hf he) ▸ g.refl x
   · exact (z96 hf).mp h
 · exact fun h=>Or.inr ((z96 hf).mpr h)
lemma z98 {f:P→ L} (hf: ∀ {i j},f i=f j→ i=j)
   {E T:P→ P→ Prop} (g:Good E T):Good (paint f E) (paintTip f T) where
 symm:=by
   rintro _ _ ⟨i,j,hi,hj,ij⟩
   exact ⟨j,i,hj,hi,g.symm ij⟩
 irref:=by
   rintro _ ⟨i,j,hi,hj,ij⟩
   exact g.ne ij (hf (hi.trans hj.symm))
 refl:=fun _=>Or.inl rfl
 tips:=by
   rintro a b x y ⟨i,j,rfl,rfl,ij⟩ ax bx ay by'
   obtain ⟨k,rfl⟩:=(z94 ax).2
   obtain ⟨l,rfl⟩:=(z94 ay).2
   exact (z97 hf g).mpr (g.tips ij ((z96 hf).mp ax)
     ((z96 hf).mp bx) ((z96 hf).mp ay) ((z96 hf).mp by'))
 avoid:=by
   rintro x y z ⟨i,j,rfl,rfl,ij⟩ yx zx
   have mem:rangeP f x:=by
     rcases yx with h | h
     · exact ⟨i,h⟩
     · exact (z94 h).2
   obtain ⟨k,rfl⟩:=mem
   exact g.avoid ij ((z97 hf g).mp yx) ((z97 hf g).mp zx)
structure Sheet (P:Type u) (L:Type v) (I:Type w) (X:Type z) where
 edge:P→ P→ Prop
 tip:P→ P→ Prop
 good:Good edge tip
 slot:I→ P→ L
 injective: ∀ i, ∀ {a b},slot i a=slot i b→ a=b
 label:X→ L
namespace Sheet
variable (s:Sheet P L I X)
def support (i:I):=rangeP (s.slot i)
def blockEdge (i:I):=paint (s.slot i) s.edge
def blockTip (i:I):=paintTip (s.slot i) s.tip
def baseEdge:=Edge s.support s.blockEdge
def baseTip:=Tip s.support s.blockTip
def candidate (x y:X):=s.baseEdge (s.label x) (s.label y)
def partner (x y:X):=s.baseTip (s.label x) (s.label y)
lemma z99:Good s.baseEdge s.baseTip:=
 z93 s.support s.blockEdge s.blockTip
   (fun i=>z98 (s.injective i) s.good)
   (by intro i x y h; exact z94 h)
   (by intro i x y hne h; exact z95 hne h)
variable {Q:Type u'} {M:Type v'} {J:Type w'} (t:Sheet Q M J X)
def finalEdge:=Overlay s.candidate s.partner t.candidate t.partner
def finalTip:=Combined s.partner t.partner
end Sheet
end E8.Constr
end

-- Spoil
section
namespace E8.Spoil
universe u v w z
variable {I:Type u} {L:Type v} {X:Type w} {B:Type z}
noncomputable def tally {α:Type u} (q:α→ Prop):List α→ Nat:=by
 classical
 exact fun xs=>(xs.filter fun x=>decide (q x)).length
@[simp] theorem tally_nil (q:I→ Prop):tally q []=0:=by
 simp [tally]
lemma z100 {q:I→ Prop} {a:I} (xs:List I) (h:q a):
   tally q (a::xs)=tally q xs+1:=by
 classical
 simp [tally,h]
lemma z101 {q:I→ Prop} {a:I} (xs:List I) (h: ¬ q a):
   tally q (a::xs)=tally q xs:=by
 classical
 simp [tally,h]
lemma z102 {q r:I→ Prop} (xs:List I)
   (h: ∀ a,q a→ r a):tally q xs≤ tally r xs:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>
   by_cases hq:q a
   · rw [z100 xs hq,z100 xs (h a hq)]
     exact Nat.succ_le_succ ih
   · rw [z101 xs hq]
     by_cases hr:r a
     · rw [z100 xs hr]
       exact Nat.le.step ih
     · rwa [z101 xs hr]
lemma z103 (q r:I→ Prop) (xs:List I):
   tally (fun a=>q a∨r a) xs≤ tally q xs+tally r xs:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>
   by_cases hq:q a<;> by_cases hr:r a<;>
     simp only [tally,List.filter_cons,hq,hr,decide_true,decide_false,
       true_or,false_or,List.length_cons,Bool.false_eq_true,ite_true,ite_false] at* <;>
     omega
lemma z104 {P:Type v} (xs:List I) (ps:List P)
   (q:P→ I→ Prop) (K:Nat)
   (h: ∀ p∈ ps,tally (q p) xs≤ K):
   tally (fun a=>∃ p∈ ps,q p a) xs≤ ps.length*K:=by
 induction ps with
 | nil=>simp [tally]
 | cons p ps ih=>
   have hp:=h p (by simp)
   have ht:=ih (fun p' hp'=>h p' (List.mem_cons_of_mem _ hp'))
   have hf:=z102 (q:=fun a=>∃ j∈ p::ps,q j a)
       (r:=fun a=>q p a∨ ∃ j∈ ps,q j a) xs (by
     rintro a ⟨j,hj,hjq⟩
     rcases List.mem_cons.mp hj with rfl | hj'
     · exact Or.inl hjq
     · exact Or.inr ⟨j,hj',hjq⟩)
   have hh:=Nat.le_trans hf (z103 _ _ _)
   rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
   exact Nat.le_trans hh (Nat.add_le_add hp ht)
def Separates (ps:List (I→ Prop)):Prop:=
 ∀ a b c:I, ∃ P∈ ps,P a∧(a≠ b→ ¬ P b)∧(a≠ c→ ¬ P c)
lemma Separates.zero {ps:List (I→ Prop)} (h:Separates ps) (a:I):
   ∃ P∈ ps,P a:=by
 obtain ⟨P,hp,ha,_⟩:=h a a a
 exact ⟨P,hp,ha⟩
lemma Separates.one {ps:List (I→ Prop)} (h:Separates ps)
   {a b:I} (hab:b≠ a): ∃ P∈ ps,P a∧ ¬ P b:=by
 obtain ⟨P,hp,ha,hb,_⟩:=h a b a
 exact ⟨P,hp,ha,hb (Ne.symm hab)⟩
structure Frame (I:Type u) (L:Type v) (X:Type w) (B:Type z) where
 label:X→ L
 other:X→ B
 owns:I→ L→ Prop
 edge:I→ L→ L→ Prop
 tip:I→ L→ L→ Prop
 otherEdge:B→ B→ Prop
 otherTip:B→ B→ Prop
 edge_ne: ∀ {i a b},edge i a b→ a≠ b
 tip_owns: ∀ {i a b},tip i a b→ owns i b
 edge_not_tip: ∀ {i a b},edge i a b→ ¬ tip i a b
 edge_not_tip_rev: ∀ {i a b},edge i a b→ ¬ tip i b a
namespace Frame
variable (F:Frame I L X B)
def pair (W:I→ Prop) (a b:L):Prop:=
 ∃ i,W i∧a≠ b∧F.owns i a∧F.owns i b
def close (W:I→ Prop) (a b:L):Prop:=
 F.pair W a b∨ ∃ c,F.pair W a c∧F.pair W c b
lemma z105 {W:I→ Prop} {a b:L} (h:F.close W a b):
   F.close W b a:=by
 have swap: ∀ {x y},F.pair W x y→ F.pair W y x:=by
   rintro x y ⟨i,hi,hxy,hx,hy⟩
   exact ⟨i,hi,Ne.symm hxy,hy,hx⟩
 rcases h with hab | ⟨c,hac,hcb⟩
 · exact Or.inl (swap hab)
 · exact Or.inr ⟨c,swap hcb,swap hac⟩
def discarded (i:I):Prop:=
 ∃ a b,a≠ b∧F.owns i a∧F.owns i b∧F.close (fun j=>j≠ i) a b
def tips (W:I→ Prop) (a b:L):Prop:=
 a=b∨ ∃ i,W i∧F.tip i a b
def opposite (y z:X):Prop:=
 (∃ h,F.otherEdge (F.other y) h∧F.otherEdge (F.other z) h)∨
 (∃ h,F.otherTip (F.other y) h∧F.otherTip (F.other z) h)
def mixed (W:I→ Prop) (y z:X):Prop:=
 ∃ x,F.tips W (F.label y) (F.label x)∧F.otherTip (F.other z) (F.other x)
def deleted (y z:X):Prop:=
 F.opposite y z∨F.mixed (fun i=>¬ F.discarded i) y z∨
   F.mixed (fun i=>¬ F.discarded i) z y
def survives (y z:X):Prop:=
 (∃ i, ¬ F.discarded i∧F.edge i (F.label y) (F.label z))∧ ¬ F.deleted y z
def hitPair (S:X→ Prop) (i:I) (y z:X):Prop:=
 S y∧S z∧F.edge i (F.label y) (F.label z)∧
 ∀ x,S x→ F.owns i (F.label x)→ x=y∨x=z
def hit (S:X→ Prop) (i:I):Prop:= ∃ y z,F.hitPair S i y z
def marked (P:I→ Prop) (y z:X):Prop:=
 F.close (fun i=>¬ P i) (F.label y) (F.label z)∨F.opposite y z∨
 F.mixed (fun i=>¬ P i) y z∨F.mixed (fun i=>¬ P i) z y
def outside (a:L) (y z:X):Prop:=a≠ F.label y∧a≠ F.label z
def badSupport (P:I→ Prop) (i:I) (y z:X):Prop:=
 ∃ a b,a≠ b∧F.owns i a∧F.owns i b∧
   (F.outside a y z∨F.outside b y z)∧F.close (fun j=>¬ P j) a b
def third (i:I) (y z:X):Prop:=
 ∃ x,F.owns i (F.label x)∧F.outside (F.label x) y z∧
   (F.otherTip (F.other y) (F.other x)∨F.otherTip (F.other z) (F.other x))
def spoiled (S:X→ Prop) (P:I→ Prop) (i:I):Prop:=
 P i∧ ∃ y z,F.hitPair S i y z∧
   (F.marked P y z∨F.badSupport P i y z∨F.third i y z)
variable {F} {ps:List (I→ Prop)} {i:I} {S:X→ Prop} {y z:X}
lemma z106 (sep:Separates ps) {a b:L}
   (h:F.close (fun j=>j≠ i) a b):
   ∃ P∈ ps,P i∧F.close (fun j=>¬ P j) a b:=by
 rcases h with ⟨j,hj,hm⟩ | ⟨c,⟨j,hj,hm⟩,⟨k,hk,hn⟩⟩
 · obtain ⟨P,hp,hi,hnj⟩:=sep.one hj
   exact ⟨P,hp,hi,Or.inl ⟨j,hnj,hm⟩⟩
 · obtain ⟨P,hp,hi,hnj,hnk⟩:=sep i j k
   exact ⟨P,hp,hi,Or.inr ⟨c,⟨j,hnj (Ne.symm hj),hm⟩,
     ⟨k,hnk (Ne.symm hk),hn⟩⟩⟩
lemma z107 (sep:Separates ps) (h:F.hitPair S i y z)
   (hd:F.discarded i): ∃ P∈ ps,F.spoiled S P i:=by
 obtain ⟨a,b,hab,ha,hb,hc⟩:=hd
 obtain ⟨P,hp,hi,hcl⟩:=z106 sep hc
 refine ⟨P,hp,hi,y,z,h, ?_⟩
 by_cases ho:F.outside a y z∨F.outside b y z
 · exact Or.inr (Or.inl ⟨a,b,hab,ha,hb,ho,hcl⟩)
 · left
   left
   have ep: ∀ u, ¬ F.outside u y z→ u=F.label y∨u=F.label z:=by
     intro u hu
     by_cases hy:u=F.label y
     · exact Or.inl hy
     · exact Or.inr (Classical.byContradiction fun hz=>hu ⟨hy,hz⟩)
   rcases ep a (fun ho'=>ho (Or.inl ho')) with rfl | rfl<;>
     rcases ep b (fun ho'=>ho (Or.inr ho')) with rfl | rfl
   · exact False.elim (hab rfl)
   · exact hcl
   · exact F.z105 hcl
   · exact False.elim (hab rfl)
lemma z108 (sep:Separates ps)
   (ht: ¬ F.tip i (F.label y) (F.label z))
   (hm:F.mixed (fun j=>¬ F.discarded j) y z):
   ∃ P∈ ps,P i∧(F.mixed (fun j=>¬ P j) y z∨F.third i y z):=by
 obtain ⟨x,htx,hbx⟩:=hm
 by_cases he:F.label y=F.label x
 · obtain ⟨P,hp,hi⟩:=sep.zero i
   exact ⟨P,hp,hi,Or.inl ⟨x,Or.inl he,hbx⟩⟩
 rcases htx with he' | ⟨j,_,hj⟩
 · exact False.elim (he he')
 by_cases hji:j=i
 · subst j
   have hz:F.label x≠ F.label z:=fun eq=>ht (eq ▸ hj)
   obtain ⟨P,hp,hi⟩:=sep.zero i
   exact ⟨P,hp,hi,Or.inr ⟨x,F.tip_owns hj,⟨Ne.symm he,hz⟩,Or.inr hbx⟩⟩
 · obtain ⟨P,hp,hi,hnj⟩:=sep.one hji
   exact ⟨P,hp,hi,Or.inl ⟨x,Or.inr ⟨j,hnj,hj⟩,hbx⟩⟩
lemma z109 (sep:Separates ps) (h:F.hitPair S i y z)
   (hd:F.deleted y z): ∃ P∈ ps,F.spoiled S P i:=by
 rcases hd with hop | hmix | hmix
 · obtain ⟨P,hp,hi⟩:=sep.zero i
   exact ⟨P,hp,hi,y,z,h,Or.inl (Or.inr (Or.inl hop))⟩
 · obtain ⟨P,hp,hi,hm⟩:=z108 sep (F.edge_not_tip h.2.2.1) hmix
   refine ⟨P,hp,hi,y,z,h, ?_⟩
   rcases hm with hm | ht
   · exact Or.inl (Or.inr (Or.inr (Or.inl hm)))
   · exact Or.inr (Or.inr ht)
 · obtain ⟨P,hp,hi,hm⟩:=z108 sep (F.edge_not_tip_rev h.2.2.1) hmix
   refine ⟨P,hp,hi,y,z,h, ?_⟩
   rcases hm with hm | ⟨x,hx,⟨hz,hy⟩,hbx⟩
   · exact Or.inl (Or.inr (Or.inr (Or.inr hm)))
   · exact Or.inr (Or.inr ⟨x,hx,⟨hy,hz⟩,Or.symm hbx⟩)
lemma z110 (sep:Separates ps)
   (hind: ∀ a b,S a→ S b→ ¬ F.survives a b)
   (hh:F.hit S i): ∃ P∈ ps,F.spoiled S P i:=by
 obtain ⟨y,z,h⟩:=hh
 by_cases hd:F.discarded i
 · exact z107 sep h hd
 · have hdel:F.deleted y z:=Classical.byContradiction fun hn=>
     hind y z h.1 h.2.1 ⟨⟨i,hd,h.2.2.1⟩,hn⟩
   exact z109 sep h hdel
lemma z111 (sep:Separates ps)
   (hind: ∀ a b,S a→ S b→ ¬ F.survives a b)
   (indices:List I) (K:Nat)
   (hsp: ∀ P∈ ps,tally (F.spoiled S P) indices≤ K):
   tally (F.hit S) indices≤ ps.length*K:=
 Nat.le_trans (z102 indices (fun _=>z110 sep hind))
   (z104 indices ps (F.spoiled S) K hsp)
lemma z112 (sep:Separates ps)
   (indices:List I) (K:Nat)
   (hsp: ∀ P∈ ps,tally (F.spoiled S P) indices≤ K)
   (hh:ps.length*K< tally (F.hit S) indices):
   ∃ a b,S a∧S b∧F.survives a b:=by
 apply Classical.byContradiction
 intro hn
 have hind: ∀ a b,S a→ S b→ ¬ F.survives a b:=
   fun a b ha hb he=>hn ⟨a,b,ha,hb,he⟩
 exact Nat.not_lt_of_ge (z111 sep hind indices K hsp) hh
end Frame
end E8.Spoil
namespace E8.Spoil
universe u v
variable {I:Type u} {J:Type v}
lemma z113 (q:I→ Prop) (xs ys:List I):
   tally q (xs++ys)=tally q xs+tally q ys:=by
 simp [tally]
lemma z114 (q:J→ Prop) (f:I→ J) (xs:List I):
   tally q (xs.map f)=tally (fun x=>q (f x)) xs:=by
 classical
 simp only [tally,List.filter_map,List.length_map,Function.comp_def]
lemma z115 (q:I→ Prop) (xs:List I):
   tally q xs+tally (fun a=>¬ q a) xs=xs.length:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
   rw [List.length_cons]
   by_cases h:q x
   · rw [z100 xs h,z101 (q:=fun a=>¬ q a) xs (fun hn=>hn h)]
     omega
   · rw [z101 xs h,z100 (q:=fun a=>¬ q a) xs h]
     omega
def total (xs:List I) (f:I→ Nat):Nat:=(xs.map f).sum
@[simp] theorem total_nil (f:I→ Nat):total [] f=0:=rfl
@[simp] theorem total_cons (x:I) (xs:List I) (f:I→ Nat):
   total (x::xs) f=f x+total xs f:=by simp [total]
lemma z34 (xs:List I) (f g:I→ Nat):
   total xs (fun x=>f x+g x)=total xs f+total xs g:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
   simp only [total_cons,ih]
   omega
lemma z36 (xs:List I) (f:I→ Nat) (k:Nat):
   total xs (fun x=>k*f x)=k*total xs f:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>simp only [total_cons,ih,Nat.mul_add]
lemma z116 (xs:List I) (k:Nat):
   total xs (fun _=>k)=xs.length*k:=by
 simp [total,List.map_const']
lemma z117 (xs:List I) (f g:I→ Nat)
   (h: ∀ i∈ xs,f i≤ g i):total xs f≤ total xs g:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
   rw [total_cons,total_cons]
   exact Nat.add_le_add (h x (by simp)) (ih fun i hi=>h i (List.mem_cons_of_mem _ hi))
lemma z118 (xs:List I) (q:I→ Prop) [DecidablePred q]:
   total xs (fun i=>if q i then 1 else 0)=tally q xs:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
   by_cases hx:q x
   · rw [total_cons,ih,z100 xs hx,if_pos hx,Nat.add_comm]
   · rw [total_cons,ih,z101 xs hx,if_neg hx,Nat.zero_add]
lemma z119 (xs:List I) (ys:List J) (f:I→ J→ Nat):
   total xs (fun i=>total ys (f i))=total ys (fun j=>total xs (fun i=>f i j)):=by
 induction xs with
 | nil=>simp only [total_nil,z116,Nat.mul_zero]
 | cons x xs ih=>
   simp only [total_cons,z34,ih]
lemma z120 (xs:List I) (ys:List J) (q:I→ J→ Prop):
   total xs (fun i=>tally (q i) ys)=total ys (fun j=>tally (fun i=>q i j) xs):=by
 classical
 simp only [← z118]
 exact z119 xs ys (fun i j=>if q i j then 1 else 0)
lemma z121 (xs:List I) (f:I→ Nat) (k:Nat)
   (hx:0< xs.length) (h:total xs f≤ xs.length*k):
   ∃ i∈ xs,f i≤ k:=by
 apply Classical.byContradiction
 intro hn
 have hh:xs.length*(k+1)≤ total xs f:=by
   rw [← z116]
   apply z117
   exact fun i hi=>Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun h'=>hn ⟨i,hi,h'⟩))
 rw [Nat.mul_succ] at hh
 omega
namespace Separator
noncomputable def toggle (i:I) (p:I→ Prop):I→ Prop:=by
 classical
 exact fun j=>if i=j then ¬ p j else p j
@[simp] theorem toggle_self (i:I) (p:I→ Prop):toggle i p i↔ ¬ p i:=by
 simp [toggle]
lemma z122 {i j:I} (h:i≠ j) (p:I→ Prop):toggle i p j↔ p j:=by
 simp [toggle,h]
lemma z123 (i:I) (p:I→ Prop):toggle i (toggle i p)=p:=by
 funext j
 by_cases h:i=j
 · subst j
   simp
 · simp [toggle,h]
lemma z124 (i j:I) (p:I→ Prop):
   toggle i (toggle j p)=toggle j (toggle i p):=by
 funext k
 by_cases hi:i=k<;> by_cases hj:j=k<;> simp [toggle,hi,hj]
noncomputable def coins:List I→ List (I→ Prop)
 | []=>[fun _=>False]
 | i::is=>coins is++(coins is).map (toggle i)
lemma z125 (is:List I):0<(coins is).length:=by
 induction is with
 | nil=>simp [coins]
 | cons i is ih=>
   rw [coins,List.length_append,List.length_map]
   omega
lemma fair (is:List I) {i:I} (hi:i∈ is) (q:(I→ Prop)→ Prop):
   tally (fun p=>q (toggle i p)) (coins is)=tally q (coins is):=by
 induction is generalizing q with
 | nil=>simp at hi
 | cons j is ih=>
   rw [coins,z113,z113,z114,z114]
   rcases List.mem_cons.mp hi with rfl | hi'
   · simp only [z123,Nat.add_comm]
   · rw [ih hi' q]
     have he:(fun p=>q (toggle i (toggle j p)))=
         (fun p=>q (toggle j (toggle i p))):=by
       funext p
       rw [z124]
     rw [he,ih hi' (fun p=>q (toggle j p))]
lemma z126 (is:List I) {i:I} (hi:i∈ is)
   (q q':(I→ Prop)→ Prop)
   (h: ∀ p,q p→ q' p∨q' (toggle i p)):
   tally q (coins is)≤2*tally q' (coins is):=by
 have h₁:=z102 (q:=q) (r:=fun p=>q' p∨q' (toggle i p))
   (coins is) h
 have h₂:=Nat.le_trans h₁ (z103 _ _ _)
 rw [fair is hi q'] at h₂
 rw [Nat.two_mul]
 exact h₂
def ok (t:I× I× I) (P:I→ Prop):Prop:=
 P t.1∧(t.1≠ t.2.1→ ¬ P t.2.1)∧(t.1≠ t.2.2→ ¬ P t.2.2)
lemma eighth (is:List I) (hI: ∀ i,i∈ is) (t:I× I× I):
   (coins is).length≤8*tally (ok t) (coins is):=by
 obtain ⟨a,b,c⟩:=t
 have h₁:=z126 is (hI a) (fun _=>True) (fun P=>P a) (by
   intro P _
   by_cases ha:P a
   · exact Or.inl ha
   · exact Or.inr ((toggle_self a P).mpr ha))
 have h₂:=z126 is (hI b) (fun P=>P a)
     (fun P=>P a∧(a≠ b→ ¬ P b)) (by
   intro P ha
   by_cases h:a≠ b∧P b
   · exact Or.inr ⟨(z122 (Ne.symm h.1) P).mpr ha,
       fun _ h'=>(toggle_self b P).mp h' h.2⟩
   · exact Or.inl ⟨ha,fun hab hb=>h ⟨hab,hb⟩⟩)
 have h₃:=z126 is (hI c) (fun P=>P a∧(a≠ b→ ¬ P b))
     (ok (a,b,c)) (by
   rintro P ⟨ha,hb⟩
   by_cases h:a≠ c∧P c
   · right
     refine ⟨(z122 (Ne.symm h.1) P).mpr ha, ?_,
       fun _ h'=>(toggle_self c P).mp h' h.2⟩
     intro hab h'
     have hcb:c≠ b:=fun he=>hb hab (he ▸ h.2)
     exact hb hab ((z122 hcb P).mp h')
   · exact Or.inl ⟨ha,hb,fun hac hc=>h ⟨hac,hc⟩⟩)
 have hx:tally (fun _=>True) (coins is)=(coins is).length:=by simp [tally]
 rw [hx] at h₁
 omega
lemma shrink (is:List I) (hI: ∀ i,i∈ is) (ts:List (I× I× I)):
   ∃ P:I→ Prop,8*tally (fun t=>¬ ok t P) ts≤7*ts.length:=by
 have hle:total ts (fun t=>8*tally (fun P=>¬ ok t P) (coins is))≤
     total ts (fun _=>7*(coins is).length):=by
   apply z117
   intro t _
   have hf:=eighth is hI t
   have hc:=z115 (ok t) (coins is)
   omega
 rw [z36,z120 ts (coins is) (fun t P=>¬ ok t P),z116,
     ← z36] at hle
 rw [Nat.mul_left_comm,Nat.mul_comm ts.length, ← Nat.mul_assoc,
     Nat.mul_comm 7,Nat.mul_assoc] at hle
 obtain ⟨P,_,hP⟩:=z121 _ _ _ (z125 is) hle
 exact ⟨P,hP⟩
lemma cover (is:List I) (hI: ∀ i,i∈ is) (r:Nat) (ts:List (I× I× I))
   (hs:ts.length*7^r<8^r):
   ∃ ps:List (I→ Prop),ps.length=r∧ ∀ t∈ ts, ∃ P∈ ps,ok t P:=by
 classical
 induction r generalizing ts with
 | zero=>
   refine ⟨[],rfl, ?_⟩
   intro t ht
   have hpos:=List.length_pos_of_mem ht
   simp only [Nat.pow_zero,Nat.mul_one] at hs
   omega
 | succ r ih=>
   obtain ⟨P,hp⟩:=shrink is hI ts
   let bad:=ts.filter (fun t=>@decide (¬ ok t P) (Classical.propDecidable _))
   have hb:8*bad.length≤7*ts.length:=hp
   have hsmall:bad.length*7^r<8^r:=by
     apply Nat.lt_of_mul_lt_mul_left (a:=8)
     rw [← Nat.mul_assoc]
     have hmul:=Nat.mul_le_mul_right (7^r) hb
     apply Nat.lt_of_le_of_lt hmul
     rw [Nat.pow_succ,Nat.pow_succ] at hs
     simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hs
   obtain ⟨ps,hlen,hcov⟩:=ih bad hsmall
   refine ⟨P::ps,by rw [List.length_cons,hlen], ?_⟩
   intro t ht
   by_cases ho:ok t P
   · exact ⟨P,by simp,ho⟩
   · obtain ⟨Q,hQ,hQt⟩:=hcov t (by simp [bad,ht,ho])
     exact ⟨Q,List.mem_cons_of_mem _ hQ,hQt⟩
def triples (is:List I):List (I× I× I):=
 is.flatMap fun a=>is.flatMap fun b=>is.map fun c=>(a,b,c)
lemma z127 (is:List I):(triples is).length=is.length^3:=by
 simp only [triples,List.length_flatMap,List.length_map,List.map_const',
   List.sum_replicate_nat]
 simp [Nat.pow_succ,Nat.mul_assoc]
end Separator
lemma z128 (is:List I) (hI: ∀ i,i∈ is) (r:Nat)
   (hs:is.length^3*7^r<8^r):
   ∃ ps:List (I→ Prop),ps.length=r∧Separates ps:=by
 obtain ⟨ps,hlen,hcov⟩:=Separator.cover is hI r (Separator.triples is)
   (by rwa [Separator.z127])
 refine ⟨ps,hlen, ?_⟩
 intro a b c
 exact hcov (a,b,c) (List.mem_flatMap.mpr ⟨a,hI a,List.mem_flatMap.mpr
   ⟨b,hI b,List.mem_map.mpr ⟨c,hI c,rfl⟩⟩⟩)
lemma z129 (t r:Nat) (hs:t^3*7^r<8^r):
   ∃ ps:List (Fin t→ Prop),ps.length=r∧Separates ps:=
 z128 (List.finRange t) List.mem_finRange r (by simpa using hs)
end E8.Spoil
namespace E8.Spoil
lemma z130 (t:Nat):
   ∃ ps:List (Fin t→ Prop),ps.length=16*(t.log2+1)∧Separates ps:=by
 apply z129
 have ht:t<2^(t.log2+1):=by
   by_cases h:t=0
   · subst t
     exact Nat.pow_pos (by decide)
   · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
 have hc:2^3*7^16<8^16:=by decide
 calc
   _≤(2^(t.log2+1))^3*7^(16*(t.log2+1)):=
     Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt ht) 3)
   _=(2^3*7^16)^(t.log2+1):=by
     rw [Nat.pow_right_comm,Nat.pow_mul,Nat.mul_pow]
   _<(8^16)^(t.log2+1):=Nat.pow_lt_pow_left hc (Nat.succ_ne_zero _)
   _=_:=(Nat.pow_mul _ _ _).symm
end E8.Spoil
end

-- Align
section
namespace E8
universe u v w
structure Family (I:Type u) (L:Type v) (X:Type w) where
 label:X→ L
 owns:I→ L→ Prop
 edge:I→ L→ L→ Prop
 tip:I→ L→ L→ Prop
 good: ∀ i,Graph.Good (edge i) (tip i)
 edgeInside: ∀ ⦃i x y⦄,edge i x y→ owns i x∧owns i y
 tipInside: ∀ ⦃i x y⦄,x≠ y→ tip i x y→ owns i x∧owns i y
namespace Family
variable {I:Type u} {L:Type v} {X:Type w}
def edges (A:Family I L X):=Pruning.Edge A.owns A.edge
def tips (A:Family I L X):=Pruning.Tip A.owns A.tip
def lifted (A:Family I L X) (x y:X):=A.edges (A.label x) (A.label y)
def liftedTips (A:Family I L X) (x y:X):=A.tips (A.label x) (A.label y)
lemma z99 (A:Family I L X):Graph.Good A.edges A.tips:=
 Constr.z93 A.owns A.edge A.tip A.good A.edgeInside A.tipInside
def combined (A B:Family I L X):=
 Graph.Overlay A.lifted A.liftedTips B.lifted B.liftedTips
lemma z131 (A B:Family I L X):
   Graph.Good (A.combined B) (Graph.Combined A.liftedTips B.liftedTips):=
 Graph.overlay_good (A.z99.pull A.label) (B.z99.pull B.label)
def frame (A B:Family I L X):Spoil.Frame I L X L where
 label:=A.label
 other:=B.label
 owns:=A.owns
 edge:=A.edge
 tip:=fun i x y=>x≠ y∧A.tip i x y
 otherEdge:=B.edges
 otherTip:=B.tips
 edge_ne:=fun {i _ _} h=>(A.good i).ne h
 tip_owns:=fun h=>(A.tipInside h.1 h.2).2
 edge_not_tip:=fun {i _ _} e h=>(A.good i).avoid e h.2 ((A.good i).refl _)
 edge_not_tip_rev:=fun {i _ _} e h=>(A.good i).avoid e ((A.good i).refl _) h.2
lemma z132 (A B:Family I L X) (i:I):
   Pruning.Retained A.owns i↔ ¬ (A.frame B).discarded i:=by
 constructor
 · intro h
   rintro ⟨x,y,hxy,hx,hy,hclose⟩
   apply h hxy hx hy
   rcases hclose with ⟨j,hj,_,hjx,hjy⟩ | ⟨z,⟨j,hj,_,hjx,hjz⟩,⟨k,hk,_,hkz,hky⟩⟩
   · exact Or.inl ⟨j,hj,hjx,hjy⟩
   · exact Or.inr ⟨z,⟨j,hj,hjx,hjz⟩,⟨k,hk,hkz,hky⟩⟩
 · intro h x y hxy hx hy hclose
   apply h
   refine ⟨x,y,hxy,hx,hy,?_⟩
   rcases hclose with ⟨j,hj,hjx,hjy⟩ | ⟨z,⟨j,hj,hjx,hjz⟩,⟨k,hk,hkz,hky⟩⟩
   · exact Or.inl ⟨j,hj,hxy,hjx,hjy⟩
   · by_cases hxz:x=z
     · subst z
       exact Or.inl ⟨k,hk,hxy,hkz,hky⟩
     by_cases hzy:z=y
     · subst z
       exact Or.inl ⟨j,hj,hxy,hjx,hjz⟩
     exact Or.inr ⟨z,⟨j,hj,hxz,hjx,hjz⟩,⟨k,hk,hzy,hkz,hky⟩⟩
lemma z133 (A B:Family I L X) (x y:L):
   A.tips x y↔(A.frame B).tips (fun i=>¬ (A.frame B).discarded i) x y:=by
 constructor
 · rintro (h | ⟨i,hi,ht⟩)
   · exact Or.inl h
   by_cases h:x=y
   · exact Or.inl h
   exact Or.inr ⟨i,(A.z132 B i).mp hi,h,ht⟩
 · rintro (h | ⟨i,hi,_,ht⟩)
   · exact Or.inl h
   exact Or.inr ⟨i,(A.z132 B i).mpr hi,ht⟩
lemma kept {A B:Family I L X} {x y:X} (h:(A.frame B).survives x y):
   Graph.Keep A.lifted A.liftedTips B.lifted B.liftedTips x y:=by
 obtain ⟨⟨i,hi,he⟩,hdel⟩:=h
 refine ⟨⟨i,(A.z132 B i).mpr hi,he⟩,?_,?_,?_,?_⟩
 · intro z ex ey
   exact hdel (Or.inl (Or.inl ⟨B.label z,ex,ey⟩))
 · intro z tx ty
   exact hdel (Or.inl (Or.inr ⟨B.label z,tx,ty⟩))
 · intro z tx ty
   exact hdel (Or.inr (Or.inl ⟨z,(A.z133 B _ _).mp tx,ty⟩))
 · intro z ty tx
   exact hdel (Or.inr (Or.inr ⟨z,(A.z133 B _ _).mp ty,tx⟩))
def excess (A B:Family I L X) (indices:List I) (ps:List (I→ Prop))
   (S:X→ Prop):Prop:=
 ∃ (R:X→ Prop) (K:Nat),(∀ x,R x→ S x)∧
   (∀ p∈ ps,Spoil.tally ((A.frame B).spoiled R p) indices≤ K)∧
   ps.length*K< Spoil.tally ((A.frame B).hit R) indices
end Family
end E8
end

-- SheetFrame
section
namespace E8
open E8.Graph Spoil
universe u v w z u'
variable {P:Type u} {L:Type v} {I:Type w} {X:Type z}
namespace Family
variable (A B:Family I L X)
def survivor (x y:X):Prop:=
 (A.frame B).survives x y∨(B.frame A).survives x y
lemma z134 {x y:X} (h:A.survivor B x y):A.combined B x y:=
 Or.elim h (fun a=>Or.inl (kept a)) (fun b=>Or.inr (kept b))
lemma z135 {x y:X} (h:(A.frame B).survives x y):
   (A.frame B).survives y x:=by
 obtain ⟨⟨i,hi,hxy⟩,hn⟩:=h
 refine ⟨⟨i,hi,(A.good i).symm hxy⟩, ?_⟩
 rintro ((⟨a,ya,xa⟩ | ⟨a,ya,xa⟩) | zy | yz)
 · exact hn (Or.inl (Or.inl ⟨a,xa,ya⟩))
 · exact hn (Or.inl (Or.inr ⟨a,xa,ya⟩))
 · exact hn (Or.inr (Or.inr zy))
 · exact hn (Or.inr (Or.inl yz))
lemma z136:
   Good (A.survivor B) (Combined A.liftedTips B.liftedTips) where
 symm:=fun h=>Or.elim h (fun e=>Or.inl (A.z135 B e))
   (fun e=>Or.inr (B.z135 A e))
 irref:=fun e=>(A.z131 B).irref (A.z134 B e)
 refl:=(A.z131 B).refl
 tips:=fun ab ax bx ay by'=>(A.z131 B).tips
   (A.z134 B ab) (A.z134 B ax)
   (A.z134 B bx) (A.z134 B ay)
   (A.z134 B by')
 avoid:=fun yz=>(A.z131 B).avoid (A.z134 B yz)
lemma z137 {A B:Family I L X}
   {indices:List I} {ps:List (I→ Prop)} {S:X→ Prop}
   (sep:Separates ps) (h:A.excess B indices ps S):
   ∃ x y,S x∧S y∧(A.frame B).survives x y:=by
 obtain ⟨R,K,hsub,hsp,hh⟩:=h
 obtain ⟨x,y,hx,hy,hxy⟩:=Frame.z112 sep indices K hsp hh
 exact ⟨x,y,hsub x hx,hsub y hy,hxy⟩
lemma z138 {A B:Family I L X}
   {indices:List I} {ps:List (I→ Prop)} {S:X→ Prop} (sep:Separates ps)
   (h:A.excess B indices ps S∨B.excess A indices ps S):
   ∃ x y,S x∧S y∧A.survivor B x y:=by
 rcases h with h | h
 · obtain ⟨x,y,hx,hy,hxy⟩:=z137 sep h
   exact ⟨x,y,hx,hy,Or.inl hxy⟩
 · obtain ⟨x,y,hx,hy,hxy⟩:=z137 sep h
   exact ⟨x,y,hx,hy,Or.inr hxy⟩
end Family
namespace Constr.Sheet
variable (s:Sheet P L I X)
variable {Q:Type u'} (t:Sheet Q L I X)
def family:Family I L X where
 label:=s.label
 owns:=s.support
 edge:=s.blockEdge
 tip:=s.blockTip
 good i:=z98 (s.injective i) s.good
 edgeInside:=by intro i x y h; exact z94 h
 tipInside:=by intro i x y hne h; exact z95 hne h
end Constr.Sheet
end E8
end

-- Link
section
namespace E8.Link
open E8.Mixed E8.Reps E8.Pruning E8.Constr
variable {X L I P Q:Type}
lemma z139 (xs:List X) (ys:List L) (p:X→ Prop)
   (q:L→ X→ Prop) (H:Nat)
   (hc: ∀ x∈ xs,p x→ ∃ y∈ ys,q y x)
   (hm: ∀ y∈ ys,count xs (q y)≤ H):
   count xs p≤ ys.length*H:=by
 calc
   _≤ count xs (fun x=>∃ y∈ ys,q y x):=z66 xs hc
   _≤ total xs (fun x=>count ys (fun y=>q y x)):=
     mono xs fun x _=>z40 ys _
   _=total ys (fun y=>count xs (q y)):=swap xs ys (fun x y=>bit (q y x))
   _≤ total ys (fun _=>H):=mono ys hm
   _=_:=const ys _
lemma z140 (xs:List X) (ls:List L) (a:X→ L) (p:L→ Prop)
   (r cut:Nat) (hn:ls.Nodup) (hs: ∀ x∈ xs,a x∈ ls)
   (hcap: ∀ i∈ ls,multp xs a i≤ r):
   count xs (fun x=>p (a x))≤
     count ls (fun j=>p j∧cut< multp xs a j)*r+count ls p*cut:=by
 rw [z73 xs ls a hn hs p]
 unfold count
 rw [z36,z36, ← z34]
 apply mono
 intro i hi
 by_cases hp:p i
 · by_cases hh:cut< multp xs a i
   · simp [bit,hp,hh]
     exact Nat.le_trans (hcap i hi) (Nat.le_add_right _ _)
   · simpa [bit,hp,hh] using Nat.le_of_not_gt hh
 · simp [bit,hp]
def y149 (A B:Family I L X) (cut:Nat):Prop:=
 ∀ i j,A.edges i j→ ∀ Y Z:List X,Y.Nodup→ Z.Nodup→
   (∀ y∈ Y,A.label y=i)→(∀ z∈ Z,A.label z=j)→
   cut< Y.length→ cut< Z.length→
   ∃ y∈ Y, ∃ z∈ Z,(A.frame B).survives y z
def Independent (edge:X→ X→ Prop) (xs:List X):Prop:=
 ∀ x∈ xs, ∀ y∈ xs, ¬ edge x y
def LocalBound (E:P→ P→ Prop) (points:List P) (H:Nat):Prop:=
 ∀ v:P, ∀ C:P→ Prop,(∀ i j,C i→ C j→ ¬ E i j)→
   count points (fun x=>E v x∧C x)≤ H
lemma z141 (s:Sheet P L I X) (ls:List L) (points:List P)
   (C:L→ Prop) (v:L) (H:Nat)
   (hn:ls.Nodup) (hp: ∀ x,x∈ points)
   (hind: ∀ a b,C a→ C b→ ¬ s.baseEdge a b)
   (hlocal:LocalBound s.edge points H)
   {i:I} (hr:Retained s.support i) (hv:s.support i v):
   count ls (fun j=>s.blockEdge i v j∧C j)≤ H:=by
 obtain ⟨p,rfl⟩:=hv
 let U:=select ls (fun j=>s.blockEdge i (s.slot i p) j∧C j)
 let D:=fun x=>C (s.slot i x)
 let W:=select points (fun x=>s.edge p x∧D x)
 have hD: ∀ a b,D a→ D b→ ¬ s.edge a b:=by
   intro a b ha hb e
   exact hind _ _ ha hb ⟨i,hr,⟨a,b,rfl,rfl,e⟩⟩
 have hc:U⊆ W.map (s.slot i):=by
   intro j hj
   obtain ⟨_,he,hj'⟩:=z82.mp hj
   obtain ⟨y,hy⟩:=(z94 he).2
   subst j
   exact List.mem_map.mpr ⟨y,z82.mpr
     ⟨hp y,(z96 (s.injective i)).mp he,hj'⟩,rfl⟩
 have hu:U.Nodup:=(show U.Sublist ls from List.filter_sublist).nodup hn
 have hle:=hu.length_le_of_subset hc
 rw [List.length_map] at hle
 rw [← z83]
 exact Nat.le_trans hle (by rw [z83]; exact hlocal p D hD)
lemma z142 (s:Sheet P L I X) (ls:List L) (points:List P)
   (indices:List I) (C:L→ Prop) (v:L) (H load:Nat)
   (hn:ls.Nodup) (hp: ∀ x,x∈ points) (hi: ∀ i,i∈ indices)
   (hind: ∀ a b,C a→ C b→ ¬ s.baseEdge a b)
   (hlocal:LocalBound s.edge points H)
   (hload:count indices (fun i=>s.support i v)≤ load):
   count ls (fun j=>s.baseEdge v j∧C j)≤ load*H:=by
 let js:=select indices (fun i=>Retained s.support i∧s.support i v)
 have hjs:js.length≤ load:=by
   rw [z83]
   exact Nat.le_trans (z66 indices (fun _ _ h=>h.2)) hload
 apply Nat.le_trans _ (Nat.mul_le_mul_right H hjs)
 apply z139 ls js _ (fun i j=>s.blockEdge i v j∧C j) H
 · rintro j _ ⟨⟨i,hr,e⟩,hj⟩
   exact ⟨i,z82.mpr ⟨hi i,hr,(z94 e).1⟩,e,hj⟩
 · intro i hm
   obtain ⟨_,hr,hv⟩:=z82.mp hm
   exact z141 s ls points C v H hn hp hind hlocal hr hv
end E8.Link
end

-- TernaryTransport
section
namespace E8.Tern
open Classical Finset
def bound (n k:ℕ):=(1000^k*degree n k) / 1001^k
lemma z143 (n k:ℕ):
   1001^k*bound n k≤1000^k*degree n k:=by
 rw [Nat.mul_comm]
 exact Nat.div_mul_le_self _ _
lemma z144 {n k c:ℕ} (h:1001^k*c≤1000^k*degree n k):
   c≤ bound n k:=by
 apply (Nat.le_div_iff_mul_le (show 0<1001^k by positivity)).mpr
 rwa [Nat.mul_comm]
structure Block (s d H:ℕ) where
 edge:Fin s→ Fin s→ Prop
 tip:Fin s→ Fin s→ Prop
 good:Graph.Good edge tip
 degree_eq: ∀ i,(Finset.univ.filter (edge i)).card=d
 tip_le: ∀ i,(Finset.univ.filter (tip i)).card≤ H
 localBound: ∀ points:List (Fin s),points.Nodup→ Link.LocalBound edge points H
lemma z145 {s n:ℕ} (e:Fin s ≃ Word n) (p:Word n→ Prop):
   (Finset.univ.filter (fun x=>p (e x))).card=(Finset.univ.filter p).card:=by
 let A:=univ.filter (fun x=>p (e x))
 have hm:A.map e.toEmbedding=univ.filter p:=by
   ext x
   simp only [A,mem_map,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply]
   constructor
   · rintro ⟨i,h,rfl⟩
     exact h
   · intro h
     exact ⟨e.symm x,by simpa using h,e.apply_symm_apply x⟩
 rw [← hm,card_map]
lemma z146 {s n k:ℕ} (hn:n=32*k) (hk:2000000≤ k)
   (e:Fin s ≃ Word n) (points:List (Fin s)) (hp:points.Nodup):
   Link.LocalBound (fun x y=>Edge k (e x) (e y)) points (bound n k):=by
 intro v C hind
 let P (x:Fin s):=Edge k (e v) (e x)∧C x
 let xs:=Reps.select points P
 have hsub:xs.Sublist points:=List.filter_sublist
 let A:=xs.toFinset.map e.toEmbedding
 have ha (x:Word n) (hx:x∈ A): ∃ i,P i∧e i=x:=by
   obtain ⟨i,hi,he⟩:=Finset.mem_map.mp hx
   exact ⟨i,(Reps.z82.mp (List.mem_toFinset.mp hi)).2,he⟩
 have hsize:A.card=Mixed.count points P:=by
   unfold A
   rw [card_map,List.toFinset_card_of_nodup (hsub.nodup hp)]
   exact Reps.z83 points P
 change Mixed.count points P≤_
 rw [← hsize]
 apply z144
 apply z29 hn hk (e v) A
 · intro x hx
   obtain ⟨i,hi,rfl⟩:=ha x hx
   exact hi.1
 · intro x hx y hy _
   obtain ⟨i,hi,rfl⟩:=ha x hx
   obtain ⟨j,hj,rfl⟩:=ha y hy
   exact hind i j hi.2 hj.2
noncomputable def on_fin {s n k:ℕ} (hs:s=3^n) (hn:n=32*k)
   (hk:2000000≤ k):Block s (degree n k) (bound n k):=by
 let e:Fin s ≃ Word n:=(Fintype.equivFinOfCardEq ((z10 n).trans hs.symm)).symm
 refine ⟨(fun i j=>Edge k (e i) (e j)),(fun i j=>Tip k (e i) (e j)),
   (good (n:=n) (k:=k) (by omega)).pull e, ?_, ?_,z146 hn hk e⟩
 · intro v
   rw [z145 e (Edge k (e v))]
   have h:univ.filter (Edge k (e v))=y81 (e v) k:=by ext; simp
   rw [h,z18]
 · intro v
   rw [z145 e (Tip k (e v))]
   have h:univ.filter (Tip k (e v))=tips (e v) k:=by ext; simp
   rw [h]
   exact z144 (z33 hn (e v))
end E8.Tern
end

-- TernaryScale
section
namespace E8.TernaryScale
lemma z147 {k:ℕ} {N:ℝ} (hN₁:(3:ℝ)^(320000*k)≤ N)
   (hN₂:N≤(3:ℝ)^(320000*(k+1))):
   (3:ℝ)^(32*k)≤ N^(1/10000:ℝ)∧
   N^(1/10000:ℝ)≤(3:ℝ)^32*(3:ℝ)^(32*k):=by
 have res (j:ℕ):
     ((3:ℝ)^(320000*j))^(1/10000:ℝ)=(3:ℝ)^(32*j):=by
   rw [← Real.rpow_natCast (3:ℝ) (320000*j), ← Real.rpow_mul (by norm_num),
     ← Real.rpow_natCast (3:ℝ) (32*j)]
   congr 1
   push_cast
   ring
 exact ⟨by
   rw [← res k]
   exact Real.rpow_le_rpow (by positivity) hN₁ (by norm_num),
   by
   calc
     _≤((3:ℝ)^(320000*(k+1)))^(1 / 10000:ℝ):=
       Real.rpow_le_rpow (le_trans (by positivity) hN₁) hN₂ (by norm_num)
     _=(3:ℝ)^(32*(k+1)):=res (k+1)
     _=_:=by rw [Nat.mul_succ,pow_add,mul_comm]⟩
lemma saving {k:ℕ} {N:ℝ} (hk:1≤ k)
   (hN₀:0≤ N) (hN:N≤(3:ℝ)^(320000*(k+1))):
   N^(4/10^11:ℝ)≤(1001/1000:ℝ)^k:=by
 have hk':(1:ℝ)≤(k:ℝ):=by exact_mod_cast hk
 have hBern:(2:ℝ)≤(1001/1000:ℝ)^(1000:ℕ):=by
   calc
     (2:ℝ)=1+(1000:ℕ)*(1/1000:ℝ):=by norm_num
     _≤(1+(1/1000:ℝ))^(1000:ℕ):=
       one_add_mul_le_pow (by norm_num) 1000
     _=_:=congrArg (fun x:ℝ=>x^(1000:ℕ)) (by norm_num)
 have h3:(3:ℝ)≤(1001/1000:ℝ)^(2000:ℕ):=by
   calc
     (3:ℝ)≤2^2:=by norm_num
     _≤((1001/1000:ℝ)^(1000:ℕ))^(2:ℕ):=
       pow_le_pow_left₀ (by norm_num) hBern _
     _=_:=by rw [← pow_mul]
 calc
   _≤((3:ℝ)^(320000*(k+1)))^(4/10^11:ℝ):=
     Real.rpow_le_rpow hN₀ hN (by norm_num)
   _=(3:ℝ)^(((320000*(k+1):ℕ):ℝ)*(4/10^11:ℝ)):=by
     rw [← Real.rpow_natCast (3:ℝ) (320000*(k+1)), ← Real.rpow_mul (by norm_num)]
   _≤(3:ℝ)^((k:ℝ)/2000):=by
     apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
     push_cast
     linarith
   _≤((1001/1000:ℝ)^(2000:ℕ))^((k:ℝ)/2000):=
     Real.rpow_le_rpow (by norm_num) h3 (by positivity)
   _=_:=by
     rw [← Real.rpow_natCast (1001/1000:ℝ) 2000, ← Real.rpow_mul (by norm_num),
         ← Real.rpow_natCast (1001/1000:ℝ) k]
     congr 1
     push_cast
     ring
lemma z148 {N j:ℕ} (hN:(3:ℕ)^(320000*j)≤ N):
   ∃ k:ℕ,j≤ k∧(3:ℝ)^(320000*k)≤(N:ℝ)∧
     (N:ℝ)≤(3:ℝ)^(320000*(k+1)):=by
 let base:ℕ:=3^320000
 let k:=Nat.log base N
 have hb:1< base:=by
   exact one_lt_pow₀ (by decide:(1:ℕ)<3) (by decide)
 have hN0:N≠0:=(lt_of_lt_of_le (Nat.pow_pos (by decide)) hN).ne'
 have hj:base^j≤ N:=by simpa only [base,pow_mul] using hN
 have hl:(3:ℕ)^(320000*k)≤ N:=by
   rw [pow_mul]
   exact Nat.pow_log_le_self base hN0
 have hu:N≤(3:ℕ)^(320000*(k+1)):=by
   rw [pow_mul]
   exact (Nat.lt_pow_succ_log_self hb N).le
 exact ⟨k,Nat.le_log_of_pow_le hb hj,by exact_mod_cast hl,by exact_mod_cast hu⟩
end E8.TernaryScale
end

-- TernaryBlock
section
namespace E8.Tern
open Filter
lemma z149 (n k:ℕ):degree n k≤3^n:=by
 obtain ⟨v⟩:Nonempty (Word n):=Fintype.card_pos_iff.mp
   (by rw [z10]; positivity)
 rw [← z18 v, ← z10 n]
 exact Finset.card_le_univ _
lemma z150 {n k:ℕ} {N:ℝ} (hk:1≤ k)
   (hN₀:0< N) (hN:N≤(3:ℝ)^(320000*(k+1))):
   (bound n k:ℝ)≤(degree n k:ℝ)*N^(-(4/10^11):ℝ):=by
 have h:=TernaryScale.saving hk hN₀.le hN
 have hb:(1001:ℝ)^k*(bound n k:ℝ)≤(1000:ℝ)^k*(degree n k:ℝ):=by
   exact_mod_cast z143 n k
 rw [Real.rpow_neg hN₀.le, ← div_eq_mul_inv]
 apply (le_div_iff₀ (Real.rpow_pos_of_pos hN₀ _)).mpr
 calc
   _≤(bound n k:ℝ)*(1001/1000:ℝ)^k:=
     mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
   _≤_:=by
     rw [div_pow, ← mul_div_assoc]
     apply (div_le_iff₀ (by positivity)).mpr
     rw [mul_comm (bound n k:ℝ),mul_comm (degree n k:ℝ)]
     exact hb
def y142 (N:ℕ):Prop:=
 ∃ s d H:ℕ,Nonempty (Block s d H)∧1≤ d∧d≤ s∧
   (s:ℝ)≤(N:ℝ)^(1/10000:ℝ)∧
   (N:ℝ)^(1/10000:ℝ)≤(3:ℝ)^32*(s:ℝ)∧
   (H:ℝ)≤(d:ℝ)*(N:ℝ)^(-(4/10^11):ℝ)
lemma z151 {N j:ℕ} (hj:2000000≤ j) (hN:(3:ℕ)^(320000*j)≤ N):
   y142 N:=by
 obtain ⟨k,hk,h₁,h₂⟩:=TernaryScale.z148 hN
 obtain ⟨hl,hu⟩:=TernaryScale.z147 h₁ h₂
 have hn:(0:ℝ)<(N:ℝ):=lt_of_lt_of_le (by positivity) h₁
 refine ⟨3^(32*k),degree (32*k) k,bound (32*k) k,
   ⟨on_fin rfl rfl (hj.trans hk)⟩, ?_,z149 _ _, ?_, ?_, ?_⟩
 · exact Nat.le_trans (Nat.pow_pos (by decide)) (z20 _ _)
 · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hl
 · simpa only [Nat.cast_pow,Nat.cast_ofNat] using hu
 · exact z150 (by omega) hn h₂
lemma z152: ∀ᶠ N:ℕ in atTop,y142 N:=
 (eventually_ge_atTop ((3:ℕ)^(320000*2000000))).mono
   fun _ h=>z151 (Nat.le_refl 2000000) h
end E8.Tern
end

-- TernarySymm
section
namespace E8.Tern
open Filter Finset
open scoped Classical
variable {s d H:ℕ}
noncomputable def Block.symmetrize (B:Block s d H):Block s d H where
 edge:=B.edge
 tip i j:=B.tip i j∧B.tip j i
 good:=
   { symm:=B.good.symm
     irref:=B.good.irref
     refl:=fun i=>⟨B.good.refl i,B.good.refl i⟩
     tips:=fun ab ax bx ay by'=>
       ⟨B.good.tips ab ax bx ay by',B.good.tips ab ay by' ax bx⟩
     avoid:=fun e t u=>B.good.avoid e t.1 u.1 }
 degree_eq:=B.degree_eq
 tip_le:=by
   intro i
   apply le_trans ?_ (B.tip_le i)
   apply card_le_card
   intro j h
   simp only [mem_filter,mem_univ,true_and] at h ⊢
   exact h.1
 localBound:=B.localBound
lemma Block.z153 (B:Block s d H):
   ∀ i j,B.symmetrize.tip i j↔ B.symmetrize.tip j i:=
 fun _ _=>and_comm
def y106 (N:ℕ):Prop:=
 ∃ (s d H:ℕ) (B:Block s d H),(∀ i j,B.tip i j↔ B.tip j i)∧
   1≤ d∧d≤ s∧(s:ℝ)≤(N:ℝ)^(1/10000:ℝ)∧
   (N:ℝ)^(1/10000:ℝ)≤(3:ℝ)^32*(s:ℝ)∧
   (H:ℝ)≤(d:ℝ)*(N:ℝ)^(-(4/10^11):ℝ)
lemma z154: ∀ᶠ N:ℕ in atTop,y106 N:=
 z152.mono fun _ h=>by
   obtain ⟨s,d,H,⟨B⟩,h⟩:=h
   exact ⟨s,d,H,B.symmetrize,B.z153,h⟩
end E8.Tern
end

-- Union
section
namespace E8.Union
open scoped BigOperators
lemma z155
   {Ω I:Type*} [DecidableEq Ω] (space:Finset Ω) (indices:Finset I)
   (bad:I→ Finset Ω)
   (hbudget:(∑ i∈ indices,(bad i).card)< space.card):
   ∃ ω∈ space, ∀ i∈ indices,ω∉ bad i:=by
 classical
 have hc:(indices.biUnion bad).card< space.card:=
   Finset.card_biUnion_le.trans_lt hbudget
 obtain ⟨ω,hω,hnot⟩:=Finset.exists_mem_notMem_of_card_lt_card hc
 exact ⟨ω,hω,fun i hi hbad=>hnot (Finset.mem_biUnion.mpr ⟨i,hi,hbad⟩)⟩
end E8.Union
end

-- Budget
section
noncomputable section
open scoped Classical
namespace E8.Bgt
abbrev Vert (q:ℕ):=Fin (q^10)
abbrev Lab (q:ℕ):=Fin (q^9)
abbrev Side (q t:ℕ):=Family (Fin t) (Lab q) (Vert q)
abbrev Split (t:ℕ):=Fin t→ Prop
def ordR (q:ℕ):ℝ:=((q^10:ℕ):ℝ)
def target (q:ℕ):ℝ:=ordR q^(1 / 2 - 5 / 10^14:ℝ)
def size (q:ℕ):= ⌈target q⌉₊
def rate (q:ℕ):ℝ:=ordR q^(-1 / 2+1 / 10^13:ℝ)
def width (q:ℕ):ℝ:=3*q*ordR q^(-1 / 10^11:ℝ)
def logsq (q:ℕ):ℝ:=(Real.log (ordR q))^2
variable {q t:ℕ}
def weight (R:Finset (Vert q)):ℝ:=(R.card:ℝ)^2*rate q
def count (A:Side q t) (S:Finset (Vert q)) (i:Lab q):=
 (S.filter fun x=>A.label x=i).card
def y30 (A:Side q t) (S:Finset (Vert q)):Prop:=
 ∃ i j,A.edges i j∧width q<(count A S i:ℝ)∧width q<(count A S j:ℝ)
def y22 (A B:Side q t):Prop:=
 ∀ S:Finset (Vert q),S.card=size q→ y30 A S→
   ∃ x∈ S, ∃ y∈ S,(A.frame B).survives x y
def rep (A B:Side q t) (R:Finset (Vert q)):Prop:=
 R.Nonempty∧(size q:ℝ) / (8*Real.log (ordR q))≤(R.card:ℝ)∧
 R.card≤ size q∧Set.InjOn A.label (R:Set (Vert q))∧
 ∃ j:ℕ,2^j≤ q∧ ∀ x∈ R,
   2^j≤ count B R (B.label x)∧count B R (B.label x)<2*2^j
def pass (A B:Side q t) (R:Finset (Vert q)) (P:Split t):Prop:=
 (∀ i:Lab q,
   ((Finset.univ.filter fun j=>(A.frame B).pair (fun l=>¬ P l) i j).card:ℝ)
     ≤ ordR q^(401 / 1000:ℝ))∧
 (∀ i:Lab q,((Finset.univ.filter fun j=>B.tips i j).card:ℝ)
     ≤ ordR q^(2 / 5 - 2 / 10^11:ℝ))∧
 (((R×ˢ R).filter fun z=>z.1≠ z.2∧(A.frame B).marked P z.1 z.2).card:ℝ)
   ≤2*(R.card:ℝ)^2*ordR q^(-1 / 10^14:ℝ)
def y120 (A B:Side q t) (ps:List (Split t)) (S:Finset (Vert q)):Prop:=
 ∃ R⊆ S,rep A B R∧ ∀ P∈ ps,pass A B R P
def y104 (A B:Side q t) (ps:List (Split t)):Prop:=
 ∀ S:Finset (Vert q),S.card=size q→ ¬ y30 A S→ ¬ y30 B S→
   y120 A B ps S∨y120 B A ps S
def many (A B:Side q t):Prop:=
 ∀ R,rep A B R→ weight R / 32≤
   (Spoil.tally ((A.frame B).hit (fun x=>x∈ R)) (List.finRange t):ℝ)
def few (A B:Side q t) (ps:List (Split t)):Prop:=
 ∀ R,rep A B R→ ∀ P∈ ps,pass A B R P→
   (Spoil.tally ((A.frame B).spoiled (fun x=>x∈ R) P) (List.finRange t):ℝ)
     ≤ weight R / logsq q
lemma gap {l h:ℕ} {W D:ℝ} (hW:0< W) (hD:32*(l:ℝ)< D)
   (hh:W / 32≤(h:ℝ)):l* ⌊W / D⌋₊ < h:=by
 have hd:0< D:=lt_of_le_of_lt (by positivity) hD
 have hk:(⌊W / D⌋₊ :ℝ)≤ W / D:=Nat.floor_le (by positivity)
 have hc:(l:ℝ)*(W / D)< W / 32:=by
   rw [← mul_div_assoc,div_lt_div_iff₀ hd (by norm_num)]
   calc
     (l:ℝ)*W*32=(32*l)*W:=by ring
     _< D*W:=mul_lt_mul_of_pos_right hD hW
     _=W*D:=mul_comm _ _
 have hx:=lt_of_le_of_lt (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg l)) (hc.trans_le hh)
 exact_mod_cast hx
lemma excess {A B:Side q t} {ps:List (Split t)} {S:Finset (Vert q)}
   (hq:0< q) (hg:32*(ps.length:ℝ)< logsq q)
   (hm:many A B) (hf:few A B ps) (hs:y120 A B ps S):
   A.excess B (List.finRange t) ps (fun x=>x∈ S):=by
 obtain ⟨R,hRS,hr,ht⟩:=hs
 refine ⟨(fun x=>x∈ R), ⌊weight R / logsq q⌋₊,(fun _ hx=>hRS hx), ?_, ?_⟩
 · intro P hP
   exact Nat.le_floor (hf R hr P hP (ht P hP))
 · have hn:=Finset.card_pos.mpr hr.1
   have hw:0< weight R:=by unfold weight rate ordR; positivity
   exact gap hw hg (hm R hr)
inductive Check
 | crossA | crossB | select | hitsA | hitsB | spoiledA | spoiledB
 deriving DecidableEq
def checks:Finset Check:=
 {.crossA, .crossB, .select, .hitsA, .hitsB, .spoiledA, .spoiledB}
lemma z156 (i:Check):i∈ checks:=by
 cases i<;> simp [checks]
def test (A B:Side q t) (ps:List (Split t)):Check→ Prop
 | .crossA=>y22 A B
 | .crossB=>y22 B A
 | .select=>y104 A B ps
 | .hitsA=>many A B
 | .hitsB=>many B A
 | .spoiledA=>few A B ps
 | .spoiledB=>few B A ps
lemma z157 {A B:Side q t} {ps:List (Split t)}
   (hq:0< q) (hg:32*(ps.length:ℝ)< logsq q) (sep:Spoil.Separates ps)
   (ht: ∀ i,test A B ps i) (S:Finset (Vert q)) (hS:S.card=size q):
   ∃ x∈ S, ∃ y∈ S,A.survivor B x y:=by
 by_cases ha:y30 A S
 · obtain ⟨x,hx,y,hy,he⟩:=(show y22 A B from ht .crossA) S hS ha
   exact ⟨x,hx,y,hy,Or.inl he⟩
 by_cases hb:y30 B S
 · obtain ⟨x,hx,y,hy,he⟩:=(show y22 B A from ht .crossB) S hS hb
   exact ⟨x,hx,y,hy,Or.inr he⟩
 have hs:=(show y104 A B ps from ht .select) S hS ha hb
 have hd:A.excess B (List.finRange t) ps (fun x=>x∈ S)∨
     B.excess A (List.finRange t) ps (fun x=>x∈ S):=by
   rcases hs with hs | hs
   · exact Or.inl (excess hq hg (ht .hitsA) (ht .spoiledA) hs)
   · exact Or.inr (excess hq hg (ht .hitsB) (ht .spoiledB) hs)
 obtain ⟨x,y,hx,hy,he⟩:=Family.z138 sep hd
 exact ⟨x,hx,y,hy,he⟩
def y68 {Ω:Type*} (space:Finset Ω) (a b:Ω→ Side q t)
   (ps:List (Split t)):ℕ:=
 ∑ i∈ checks,(space.filter fun ω=>¬ test (a ω) (b ω) ps i).card
lemma z158 {Ω:Type*} {space:Finset Ω} {a b:Ω→ Side q t}
   {ps:List (Split t)} (hb:y68 space a b ps< space.card):
   ∃ ω∈ space, ∀ i:Check,test (a ω) (b ω) ps i:=by
 let bad (i:Check):=space.filter fun ω=>¬ test (a ω) (b ω) ps i
 obtain ⟨ω,hω,hgood⟩:=Union.z155 space checks bad hb
 refine ⟨ω,hω,fun i=>Classical.byContradiction fun hi=>?_⟩
 exact hgood i (z156 _) (Finset.mem_filter.mpr ⟨hω,hi⟩)
lemma z159 (hlog:3000< Real.log (ordR q)) (ht:t≤(q^10)^2):
   32*((16*(t.log2+1):ℕ):ℝ)< logsq q:=by
 have hb:(t.log2:ℝ)≤4*Real.log (ordR q):=by
   by_cases hz:t=0
   · subst t
     have hzero:(0:ℕ).log2=0:=by decide
     rw [hzero,Nat.cast_zero]
     linarith
   have hh:(2:ℝ)^t.log2≤(ordR q)^2:=by
     unfold ordR
     exact_mod_cast (Nat.log2_self_le hz).trans ht
   have hh':=Real.log_le_log (by positivity) hh
   rw [Real.log_pow,Real.log_pow] at hh'
   norm_num at hh'
   have h2:(1 / 2:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
   linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t.log2)]
 unfold logsq
 push_cast
 nlinarith [sq_nonneg (Real.log (ordR q) - 3000)]
end E8.Bgt
end
end

-- Asymptotic
section
namespace E8.Asymp
open Filter Asymptotics
open scoped Topology
lemma z160 {a b k C:ℝ} (hab:a< b) (hC:0< C):
   ∀ᶠ n:ℕ in atTop,
     C*(Real.log (n:ℝ))^k*(n:ℝ)^a≤(n:ℝ)^b:=by
 have H:=(isLittleO_log_rpow_rpow_atTop k (sub_pos.mpr hab)).comp_tendsto
   tendsto_natCast_atTop_atTop
 have hbnd:=(H.def (show 0<1 / C from one_div_pos.mpr hC))
 filter_upwards [hbnd,eventually_ge_atTop (1:ℕ)] with n hn hn1
 have hpos:0<(n:ℝ):=by exact_mod_cast (show 0< n from hn1)
 have hone:1≤(n:ℝ):=by exact_mod_cast hn1
 have hlog:0≤ Real.log (n:ℝ):=Real.log_nonneg hone
 change ‖Real.log (n:ℝ)^k‖ ≤(1 / C)* ‖(n:ℝ)^(b - a)‖ at hn
 rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
   Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)] at hn
 have hc:C*Real.log (n:ℝ)^k≤(n:ℝ)^(b - a):=by
   have hc':=mul_le_mul_of_nonneg_left hn hC.le
   rw [← mul_assoc,mul_one_div_cancel hC.ne',one_mul] at hc'
   exact hc'
 calc
   _≤(n:ℝ)^(b - a)*(n:ℝ)^a:=
     mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hpos.le _)
   _=_:=by rw [← Real.rpow_add hpos,sub_add_cancel]
end E8.Asymp
end

-- TrialCount
section
namespace E8.Tern.Block
open E8.Bgt Finset
open scoped Classical
noncomputable section
def lengths (q:ℕ):=
 (range (size q+1)).filter (fun L:ℕ=>(size q:ℝ) / (8*Real.log (ordR q))≤(L:ℝ))
end
end E8.Tern.Block
namespace E8.Bgt
open Filter
noncomputable def injM (q s d:ℕ):ℝ:=
 ((q^9:ℕ):ℝ)^2*rate q / ((s:ℝ)*(d:ℝ))
noncomputable def nBlk (q s d:ℕ):ℕ:=
 ⌊injM q s d⌋₊
lemma z161 {q:ℕ} (hq:0< q):1≤ ordR q:=by
 unfold ordR
 exact_mod_cast Nat.one_le_pow 10 q hq
lemma z162 (q:ℕ):
   ((q^9:ℕ):ℝ)=ordR q^(9 / 10:ℝ):=by
 unfold ordR
 simp only [Nat.cast_pow]
 rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
 norm_num [Real.rpow_natCast]
lemma z163 (q:ℕ):(q:ℝ)=ordR q^(1 / 10:ℝ):=by
 unfold ordR
 simp only [Nat.cast_pow]
 rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
 norm_num
lemma z164 {q:ℕ} (hq:0< q):
   target q*rate q=ordR q^(5 / 10^14:ℝ):=by
 unfold target rate
 rw [← Real.rpow_add (zero_lt_one.trans_le (z161 hq))]
 norm_num
lemma z165 {q:ℕ} (hq:0< q):
   ((q^9:ℕ):ℝ)^2*rate q=ordR q^(13 / 10+1 / 10^13:ℝ):=by
 unfold rate
 rw [z162, ← Real.rpow_mul_natCast (zero_le_one.trans (z161 hq)),
   ← Real.rpow_add (zero_lt_one.trans_le (z161 hq))]
 norm_num
lemma z166:Tendsto ordR atTop atTop:=by
 apply tendsto_natCast_atTop_atTop.comp
   (show Tendsto (fun q:ℕ=>q^10) atTop atTop from
    tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id)
lemma z167 (C:ℝ): ∀ᶠ q:ℕ in atTop,C< ordR q:=
 z166.eventually (eventually_gt_atTop C)
lemma z168 {q s:ℕ} (hq:0< q)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ)):
   s≤ q^9:=by
 rw [← Nat.cast_le (α:=ℝ),z162]
 exact hs.trans (Real.rpow_le_rpow_of_exponent_le (z161 hq) (by norm_num))
lemma z169 {q s d:ℕ} (hq:0< q) (hd:0< d) (hds:d≤ s)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ)):
   ordR q≤ injM q s d:=by
 have hn:=z161 hq
 have hspos:0< s:=hd.trans_le hds
 have hp:=Real.rpow_nonneg (zero_le_one.trans hn) (1 / 10000:ℝ)
 have hc:(d:ℝ)≤(s:ℝ):=Nat.cast_le.mpr hds
 unfold injM
 refine (le_div_iff₀ (by positivity)).mpr ?_
 calc
   ordR q*((s:ℝ)*d)≤ ordR q*(ordR q^(1 / 10000:ℝ)*
     ordR q^(1 / 10000:ℝ)):=
     mul_le_mul_of_nonneg_left (mul_le_mul hs (hc.trans hs) (by positivity) hp) (by
       exact zero_le_one.trans hn)
   _=ordR q^(1+2 / 10000:ℝ):=by
     conv_lhs=>arg 1; rw [← Real.rpow_one (ordR q)]
     rw [← Real.rpow_add (zero_lt_one.trans_le hn), ← Real.rpow_add (zero_lt_one.trans_le hn)]
     norm_num
   _≤ ordR q^(13 / 10+1 / 10^13:ℝ):=
     Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
   _=_:=(z165 hq).symm
lemma z170 {q s d:ℕ} (hq:0< q) (hs:0< s) (hd:0< d):
   injM q s d≤(ordR q)^2:=by
 have hn:=z161 hq
 have hsd:(1:ℝ)≤(s:ℝ)*d:=
   one_le_mul_of_one_le_of_one_le (by exact_mod_cast hs) (by exact_mod_cast hd)
 apply (div_le_iff₀ (by positivity)).mpr
 rw [z165 hq]
 have he:ordR q^(13 / 10+1 / 10^(13:ℕ):ℝ)≤ ordR q^(2:ℝ):=
   Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
 rw [show (2:ℝ)=((2:ℕ):ℝ) from rfl,Real.rpow_natCast] at he
 exact he.trans (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hn) _) hsd)
lemma z171 {q s d:ℕ} (hq:0< q) (hs:0< s) (hd:0< d):
   nBlk q s d≤(q^10)^2:=by
 have h:=(Nat.floor_le (show 0≤ injM q s d by
   unfold injM rate ordR; positivity)).trans (z170 hq hs hd)
 unfold nBlk ordR at*
 exact_mod_cast h
lemma z172 (q s d:ℕ):
   (nBlk q s d:ℝ)*(s:ℝ)*(d:ℝ)≤
     ((q^9:ℕ):ℝ)^2*rate q:=by
 by_cases h:s=0∨d=0
 · rcases h with rfl | rfl<;> simp only [Nat.cast_zero,mul_zero,zero_mul]<;> unfold rate ordR<;> positivity
 push Not at h
 have hd:0<(s:ℝ)*(d:ℝ):=by
   have hs':=Nat.pos_of_ne_zero h.1
   have hd':=Nat.pos_of_ne_zero h.2
   positivity
 rw [mul_assoc, ← le_div_iff₀ hd]
 exact Nat.floor_le (show 0≤ injM q s d by unfold injM rate ordR; positivity)
lemma z173 {q s d:ℕ} (h:2≤ injM q s d):
   injM q s d / 2≤(nBlk q s d:ℝ):=by
 unfold nBlk
 have h':=Nat.sub_one_lt_floor (injM q s d)
 linarith
lemma z174 {q L:ℕ} (hL:L∈ Tern.Block.lengths q):L≤ size q:=by
 have h:=Finset.mem_range.mp (Finset.mem_filter.mp hL).1
 omega
lemma z175 {q L:ℕ} (hq:0< q) (hlog:0< Real.log (ordR q))
   (hL:L∈ Tern.Block.lengths q):
   (ordR q^(5 / 10^14:ℝ)) / (8*Real.log (ordR q))≤
     (L:ℝ)*rate q:=by
 rw [← z164 hq,mul_comm,mul_div_assoc,mul_comm (rate q)]
 have hsize':=Nat.le_ceil (target q)
 have hlen:=(Finset.mem_filter.mp hL).2
 have hden:0≤8*Real.log (ordR q):=by positivity
 have hr:0≤ rate q:=by unfold rate; exact Real.rpow_nonneg (zero_le_one.trans (z161 hq)) _
 exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hsize' hden).trans hlen) hr
lemma z176 (C k:ℝ) (hC:0< C):
   ∀ᶠ q:ℕ in atTop, ∀ L∈ Tern.Block.lengths q,
     C*Real.log (ordR q)^k≤(L:ℝ)*rate q:=by
 have hlog: ∀ᶠ q:ℕ in atTop,1< Real.log (ordR q):=
   (Real.tendsto_log_atTop.comp z166).eventually (eventually_gt_atTop 1)
 have hh:=(Asymp.z160 (a:=0) (b:=5 / 10^14) (k:=k+1)
   (C:=8*C) (by norm_num) (by positivity))
 have hnat:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 have hh':=hnat.eventually hh
 filter_upwards [hh',eventually_gt_atTop (0:ℕ),hlog] with q hk hq hlogq L hL
 have hp:0< Real.log (ordR q):=zero_lt_one.trans hlogq
 refine le_trans ?_ (z175 hq hp hL)
 rw [le_div_iff₀ (by positivity)]
 change 8*C*Real.log (ordR q)^(k+1)*(ordR q)^(0:ℝ)≤
   (ordR q)^(5 / 10^14:ℝ) at hk
 rw [Real.rpow_zero,mul_one,Real.rpow_add hp,Real.rpow_one] at hk
 refine le_trans (le_of_eq ?_) hk; ring
end E8.Bgt
end

-- Base
section
namespace E8.Base
variable {α β:Type}
def total:List α→(α→ Nat)→ Nat
 | [],_=>0
 | x::xs,f=>f x+total xs f
@[simp] theorem total_nil (f:α→ Nat):total [] f=0:=rfl
@[simp] theorem total_cons (x:α) (xs:List α) (f:α→ Nat):
   total (x::xs) f=f x+total xs f:=rfl
lemma z177 {xs:List α} {f g:α→ Nat}
   (h: ∀ x∈ xs,f x=g x):total xs f=total xs g:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>
   rw [total_cons,total_cons,h a (by simp)]
   rw [ih (fun x hx=>h x (by simp [hx]))]
lemma z117 {xs:List α} {f g:α→ Nat}
   (h: ∀ x∈ xs,f x≤ g x):total xs f≤ total xs g:=by
 induction xs with
 | nil=>exact Nat.le_refl _
 | cons a xs ih=>
   exact Nat.add_le_add (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])))
lemma z178 {xs:List α} (f:α→ Nat) {x:α}
   (hx:x∈ xs):f x≤ total xs f:=by
 induction xs with
 | nil=>simp at hx
 | cons a xs ih=>
   rcases List.mem_cons.mp hx with rfl | hx
   · exact Nat.le_add_right _ _
   · exact Nat.le_trans (ih hx) (Nat.le_add_left _ _)
@[simp] theorem z116 (xs:List α) (c:Nat):
   total xs (fun _=>c)=xs.length*c:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>simp [ih,Nat.add_mul,Nat.add_comm]
lemma z34 (xs:List α) (f g:α→ Nat):
   total xs (fun a=>f a+g a)=total xs f+total xs g:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>simp only [total_cons,ih]; omega
lemma z36 (xs:List α) (f:α→ Nat) (c:Nat):
   total xs (fun a=>f a*c)=total xs f*c:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>simp only [total_cons,ih,Nat.add_mul]
lemma z119 (xs:List α) (ys:List β) (f:α→β→ Nat):
   total xs (fun x=>total ys (f x))=
   total ys (fun y=>total xs (fun x=>f x y)):=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>
   simp only [total_cons,ih]
   symm
   exact z34 ys (f a) (fun y=>total xs (fun x=>f x y))
lemma z179 (xs ys:List α) (f:α→ Nat):
   total (xs++ys) f=total xs f+total ys f:=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>simp [ih,Nat.add_assoc]
lemma z180 (xs:List α) (p:α→β) (f:β→ Nat):
   total (xs.map p) f=total xs (fun x=>f (p x)):=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>simp [ih]
lemma z181 (xs:List α) (p:α→ List β) (f:β→ Nat):
   total (xs.flatMap p) f=total xs (fun x=>total (p x) f):=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>simp [z179,ih]
def words (xs:List α):Nat→ List (List α)
 | 0=>[[]]
 | n+1=>xs.flatMap (fun x=>(words xs n).map (x:: ·))
@[simp] theorem z182 {xs w:List α} {n:Nat}:
   w∈ words xs n↔ w.length=n∧ ∀ x∈ w,x∈ xs:=by
 induction n generalizing w with
 | zero=>cases w<;> simp [words]
 | succ n ih=>
   cases w with
   | nil=>simp [words]
   | cons a w=>simp [words,ih,and_assoc,and_left_comm,and_comm]
def y88 (m s:Nat):List (List (Fin m)):=
 (words (List.finRange m) s).filter fun w=>decide w.Nodup
@[simp] theorem z183 {m s:Nat} {w:List (Fin m)}:
   w∈ y88 m s↔ w.length=s∧w.Nodup:=by
 simp [y88,List.mem_finRange]
def cover {m:Nat} (s:Nat) (A:List (Fin m)):Nat:=
 total (y88 m s) (fun w=>if A⊆ w then 1 else 0)
def swap [DecidableEq α] (i j x:α):α:=
 if x=i then j else if x=j then i else x
lemma z184 (xs:List α) (P:α→ Prop) [DecidablePred P]:
   total xs (fun x=>if P x then 1 else 0)=
   (xs.filter fun x=>decide (P x)).length:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>
   by_cases h:P a<;> simp [h,ih,Nat.add_comm]
def y127 {m:Nat} (A:List (Fin m)):List (Fin m):=
 (List.finRange m).filter fun i=>!decide (i∈ A)
@[simp] theorem z185 {m:Nat} {A:List (Fin m)} {i:Fin m}:
   i∈ y127 A↔ i∉ A:=by simp [y127]
@[simp] theorem z186 (m s:Nat):cover (m:=m) s []=(y88 m s).length:=by
 simp [cover]
def y5 (P:α→ Bool) (xs:List α):Nat:=
 total xs (fun x=>if P x then 1 else 0)
def y21 (P:α→ Bool) (xs:List α):Nat:=y5 (fun x=>!P x) xs
@[simp] theorem z187 (P:α→ Bool):y5 P []=0:=rfl
@[simp] theorem z188 (P:α→ Bool) (x:α) (xs:List α):
   y5 P (x::xs)=(if P x then 1 else 0)+y5 P xs:=rfl
lemma z189 (P:α→ Bool) (xs:List α):
   y5 P xs+y21 P xs=xs.length:=by
 unfold y21
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   cases h:P x<;> simp only [z188,h,Bool.not_true,Bool.not_false,
     Bool.false_eq_true, ↓reduceIte,List.length_cons]<;> omega
def weight (P:α→ Bool) (a b:Nat) (w:List α):Nat:=
 a^y5 P w*b^y21 P w
lemma z190 (P:α→ Bool) (a b:Nat) (w:List α) (x:α):
   weight P a b (x::w)=weight P a b w*(if P x then a else b):=by
 cases h:P x<;>
   simp [weight,y21,h,Nat.pow_add]<;> ring
lemma z191 (P:α→ Bool) (a b:Nat) (Ω:List α):
   total Ω (fun x=>if P x then a else b)=
     y5 P Ω*a+y21 P Ω*b:=by
 unfold y21
 induction Ω with
 | nil=>simp
 | cons x xs ih=>
   cases h:P x<;> simp [h,ih,Nat.add_mul]<;> omega
lemma moment (P:α→ Bool) (a b:Nat) (Ω:List α) (n:Nat):
   total (words Ω n) (weight P a b)=
     (y5 P Ω*a+y21 P Ω*b)^n:=by
 induction n with
 | zero=>simp [words,weight,y21]
 | succ n ih=>
   rw [words,z181,Nat.pow_succ]
   calc
     _=total Ω (fun x=>(if P x then a else b)*
         (y5 P Ω*a+y21 P Ω*b)^n):=by
       apply z177
       intro x _
       rw [z180]
       simp only [z190,z36,ih]
       exact Nat.mul_comm _ _
     _=_:=by
       rw [z36,z191,Nat.mul_comm]
lemma markov (xs:List α) (P:α→ Bool) (f:α→ Nat) (k:Nat)
   (h: ∀ x∈ xs,P x=true→ k≤ f x):
   y5 P xs*k≤ total xs f:=by
 unfold y5
 rw [← z36]
 apply z117
 intro x hx
 cases he:P x with
 | false=>simp
 | true=>simpa using h x hx he
lemma z192 {a b k i n:Nat} (hab:b≤ a) (hk:k≤ i) (hi:i≤ n):
   a^k*b^(n - k)≤ a^i*b^(n - i):=by
 rw [show n-k=(i-k)+(n-i) by omega,Nat.pow_add]
 calc
   _≤ a^k*(a^(i - k)*b^(n - i)):=
     Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _))
   _=_:=by rw [← Nat.mul_assoc, ← Nat.pow_add,show k+(i-k)=i by omega]
lemma z193 (Ω:List α) (P:α→ Bool) {a b:Nat} (hab:b≤ a) (n k:Nat):
   y5 (fun w=>decide (k≤ y5 P w)) (words Ω n)*
       (a^k*b^(n - k))≤
     (y5 P Ω*a+y21 P Ω*b)^n:=by
 rw [← moment]
 apply markov
 intro w hw h
 have he:=(z189 P w).trans (z182.mp hw).1
 unfold weight
 rw [show y21 P w=n - y5 P w by omega]
 exact z192 hab (of_decide_eq_true h) (by omega)
lemma z194 (Ω:List α) (P:α→ Bool) {a b:Nat} (hab:b≤ a) (n k:Nat) (hk:k≤ n):
   y5 (fun w=>decide (y5 P w≤ k)) (words Ω n)*
       (a^(n - k)*b^k)≤
     (y5 P Ω*b+y21 P Ω*a)^n:=by
 · rw [← moment]
   apply markov
   intro w hw h
   have hc:=of_decide_eq_true h
   have he:=(z189 P w).trans (z182.mp hw).1
   unfold weight
   rw [Nat.mul_comm (b^y5 P w),
     show y5 P w=n - y21 P w by omega]
   have hm:=z192 (n:=n) (k:=n-k) (i:=y21 P w) hab
     (by omega) (by omega)
   rw [show n - (n-k)=k by omega] at hm
   exact hm
def uses (a b:α→β) (i:β) (x:α):Prop:=a x=i∨b x=i
def collision (a b:α→β) (x y:α):Prop:=
 uses a b (a x) y∨uses a b (b x) y
lemma z195 {a b:α→β} {x y:α}:
   collision a b x y→ collision a b y x:=by
 unfold collision uses
 grind
lemma z196 (L:List α) (a b:α→β):
   ∃ G:List α,G.Sublist L∧G.Pairwise (fun x y=>¬ collision a b x y)∧
       ∀ x∈ L, ∃ y∈ G,collision a b y x:=by
 classical
 induction L with
 | nil=>exact ⟨[],List.Sublist.refl [],by simp⟩
 | cons x L ih=>
   obtain ⟨G,hG,hp,hc⟩:=ih
   by_cases h: ∃ y∈ G,collision a b y x
   · refine ⟨G,hG.cons x,hp, ?_⟩
     intro z hz
     rcases List.mem_cons.mp hz with rfl | hz
     · exact h
     · exact hc z hz
   · refine ⟨x::G,hG.cons_cons x,List.pairwise_cons.mpr ⟨?_,hp⟩, ?_⟩
     · exact fun y hy e=>h ⟨y,hy,z195 e⟩
     · intro z hz
       rcases List.mem_cons.mp hz with rfl | hz
       · exact ⟨_,List.mem_cons_self,Or.inl (Or.inl rfl)⟩
       · obtain ⟨y,hy,he⟩:=hc z hz
         exact ⟨y,List.mem_cons_of_mem _ hy,he⟩
lemma z197 (L:List α) (G:List β) (f:β→α→ Nat) (k s:Nat)
   (hcover: ∀ x∈ L,k≤ total G (fun y=>f y x))
   (hload: ∀ y∈ G,total L (f y)≤ s):
   L.length*k≤ G.length*s:=by
 calc
   _=total L (fun _=>k):=(z116 L k).symm
   _≤ total L (fun x=>total G (fun y=>f y x)):=z117 hcover
   _=total G (fun y=>total L (f y)):=(z119 G L f).symm
   _≤ total G (fun _=>s):=z117 hload
   _=_:=z116 G s
def y118 [DecidableEq β] (L:List α) (a b:α→β) (i:β):Nat:=
 total L (fun x=>if a x=i∨b x=i then 1 else 0)
lemma z198 [DecidableEq β] (L:List α) (a b:α→β) (s:Nat)
   (hload: ∀ i,y118 L a b i≤ s):
   ∃ G:List α,G.Sublist L∧G.Pairwise (fun x y=>¬ collision a b x y)∧
       L.length≤ G.length*(2*s):=by
 obtain ⟨G,hg,hp,hc⟩:=z196 L a b
 refine ⟨G,hg,hp, ?_⟩
 let f:=fun (i:β) (x:α)=>if a x=i∨b x=i then 1 else 0
 have hh (i:β) (x:α) (h:uses a b i x):f i x=1:=if_pos h
 rw [← Nat.mul_one L.length]
 apply z197 L G (fun y x=>f (a y) x+f (b y) x) 1 (2*s)
 · intro x hx
   obtain ⟨y,hy,he⟩:=hc x hx
   apply Nat.le_trans _ (z178 (fun y=>f (a y) x+f (b y) x) hy)
   rcases he with he | he
   · rw [hh _ _ he]; omega
   · rw [hh _ _ he]; omega
 · intro y _
   rw [z34,Nat.two_mul]
   exact Nat.add_le_add (hload (a y)) (hload (b y))
lemma z199 [DecidableEq β] (L:List α) (hn:L.Nodup)
   (a b:α→β) (supp:β→ List α) (s:Nat)
   (hs: ∀ i,(supp i).length≤ s)
   (hw: ∀ x∈ L,x∈ supp (a x)∧x∈ supp (b x)):
   ∀ i,y118 L a b i≤ s:=by
 intro i
 unfold y118
 rw [z184]
 apply Nat.le_trans _ (hs i)
 apply List.Nodup.length_le_of_subset (List.Nodup.sublist List.filter_sublist hn)
 intro x hx
 obtain ⟨h,p⟩:=List.mem_filter.mp hx
 rcases of_decide_eq_true p with h' | h'
 · rw [← h']; exact (hw x h).1
 · rw [← h']; exact (hw x h).2
end E8.Base
end

-- Conditional
section
namespace E8.Cond
open E8.Base
open E8.Spoil (Frame tally z102 z104 z114 z113
                   z100 z101)
variable {I A L X B R:Type}
lemma z200 {xs:List A} {p q:A→ Prop}
   (h: ∀ a∈ xs,p a↔ q a):tally p xs=tally q xs:=by
 classical
 unfold tally
 congr 1
 apply List.filter_congr
 intro a ha
 simp [h a ha]
lemma z201 (p:A→ Prop) [DecidablePred p] (xs:List A):
   tally p xs=total xs (fun x=>if p x then 1 else 0):=by
 induction xs with
 | nil=>simp
 | cons a xs ih=>
   by_cases h:p a
   · rw [z100 xs h,total_cons,ih,if_pos h,Nat.add_comm]
   · rw [z101 xs h,total_cons,ih,if_neg h,Nat.zero_add]
lemma z202 (xs:List I) (f:I→ List A) (p:A→ Prop):
   tally p (xs.flatMap f)=total xs (fun i=>tally p (f i)):=by
 classical
 simp only [z201,z181]
lemma z203 (p:A→ Bool) (xs:List A):
   tally (fun x=>p x=true) xs=y5 p xs:=by
 rw [z201]
 rfl
lemma z204 (p:A→ Prop) [DecidablePred p] (xs:List A):
   y5 (fun x=>decide (p x)) xs=tally p xs:=by
 rw [← z203]
 exact z200 (fun _ _=>by simp)
lemma z205 (p:A→ Prop) (q:A→ Prop) [DecidablePred q] (xs:List A):
   tally p (xs.filter fun x=>decide (q x))=tally (fun a=>q a∧p a) xs:=by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
   by_cases h:q x<;> by_cases hp:p x<;>
     simp only [tally,List.filter_cons,h,hp,decide_true,decide_false,true_and,
       false_and,List.length_cons,Bool.false_eq_true,ite_true,ite_false] at* <;>
     omega
lemma z206 (xs:List A) (ts:List R) (q:R→ A→ Prop)
   (w M:Nat) (h: ∀ t∈ ts,tally (q t) xs*w≤ M):
   tally (fun x=>∃ t∈ ts,q t x) xs*w≤ ts.length*M:=by
 by_cases hw:w=0
 · simp [hw]
 have hw':0< w:=Nat.pos_of_ne_zero hw
 have hc:=z104 xs ts q (M / w)
   (fun t ht=>(Nat.le_div_iff_mul_le hw').mpr (h t ht))
 have hm:=Nat.mul_le_mul_right w hc
 rw [Nat.mul_assoc] at hm
 exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.div_mul_le_self M w))
section Drawing
variable [DecidableEq I]
def put (f:I→ A) (i:I) (x:A) (j:I):=if j=i then x else f j
lemma z207 {i j:I} (h:i≠ j) (f:I→ A) (x y:A):
   put (put f i x) j y=put (put f j y) i x:=by
 funext k
 by_cases hk:k=i
 · subst k
   simp [put,h]
 · simp [put,hk]
def draw (Ω:List A):List I→(I→ A)→ List (I→ A)
 | [],f=>[f]
 | i::is,f=>Ω.flatMap fun x=>draw Ω is (put f i x)
lemma z208 (Ω:List A) (is:List I) (f:I→ A):
   (draw Ω is f).length=Ω.length^is.length:=by
 induction is generalizing f with
 | nil=>simp [draw]
 | cons i is ih=>
   simp only [draw,List.length_flatMap,ih,List.map_const',List.sum_replicate_nat]
   rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
lemma z209 {Ω:List A} {is:List I} {f g:I→ A}
   (hg:g∈ draw Ω is f) {i:I} (hi:i∉ is):g i=f i:=by
 induction is generalizing f with
 | nil=>
   simp [draw] at hg
   rw [hg]
 | cons j is ih=>
   rw [draw] at hg
   obtain ⟨x,_,h⟩:=List.mem_flatMap.mp hg
   have hij:i≠ j:=fun he=>hi (List.mem_cons.mpr (Or.inl he))
   exact (ih h (fun hm=>hi (List.mem_cons_of_mem j hm))).trans
     (show put f j x i=f i by simp [put,hij])
lemma z210 (Ω:List A) {is js:List I} (hp:is.Perm js)
   (hn:is.Nodup) (f:I→ A) (q:(I→ A)→ Nat):
   total (draw Ω is f) q=total (draw Ω js f) q:=by
 induction hp generalizing f with
 | nil=>rfl
 | cons i hp ih=>
   rw [draw,draw,z181,z181]
   exact z177 (fun x _=>ih (List.nodup_cons.mp hn).2 (put f i x))
 | swap i j is=>
   have hji:j≠ i:=fun e=>(List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl e))
   simp only [draw,z181]
   rw [z119 Ω Ω (fun x y=>total (draw Ω is (put (put f j x) i y)) q)]
   exact z177 (fun y _=>z177 (fun x _=>by rw [z207 hji]))
 | trans p q' ih₁ ih₂=>exact (ih₁ hn f).trans (ih₂ (p.nodup hn) f)
lemma z211 (Ω:List A) (ws ps:List I)
   (f:I→ A) (q:(I→ A)→ Nat):
   total (draw Ω (ws++ps) f) q=
     total (draw Ω ws f) (fun w=>total (draw Ω ps w) q):=by
 induction ws generalizing f with
 | nil=>simp [draw]
 | cons i ws ih=>
   rw [List.cons_append,draw,draw,z181,z181]
   exact z177 (fun x _=>ih (put f i x))
lemma expose (Ω:List A) {is ws ps:List I}
   (h:(ws++ps).Perm is) (hn:is.Nodup)
   (f:I→ A) (q:(I→ A)→ Prop):
   tally q (draw Ω is f)=
     total (draw Ω ws f) (fun w=>tally q (draw Ω ps w)):=by
 classical
 simp only [z201]
 rw [z210 Ω h.symm hn,z211]
lemma z212 (Ω:List A) (is:List I) (hn:is.Nodup)
   (f:I→ A) (q:A→ Prop) (tail:Nat→ Prop):
   tally (fun g=>tail (tally (fun i=>q (g i)) is)) (draw Ω is f)=
     tally (fun w=>tail (tally q w)) (words Ω is.length):=by
 induction is generalizing f tail with
 | nil=>by_cases h:tail 0<;> simp [draw,words,tally,h]
 | cons i is ih=>
   have hi:=(List.nodup_cons.mp hn).1
   have hn':=(List.nodup_cons.mp hn).2
   rw [draw,List.length_cons,words,z202,z202]
   apply z177
   intro x _
   rw [z114]
   by_cases hx:q x
   · simp only [z100 _ hx]
     rw [← ih hn' (put f i x) (fun n=>tail (n+1))]
     apply z200
     intro g hg
     have he:q (g i):=by rw [z209 hg hi]; simpa [put] using hx
     rw [z100 is he]
   · simp only [z101 _ hx]
     rw [← ih hn' (put f i x) tail]
     apply z200
     intro g hg
     have he: ¬ q (g i):=by rw [z209 hg hi]; simpa [put] using hx
     rw [z101 is he]
lemma z213 (Ω:List A) (is:List I) (hn:is.Nodup)
   (f:I→ A) (q:A→ Prop) {a b:Nat} (hab:b≤ a) (k:Nat):
   tally (fun g=>k≤ tally (fun i=>q (g i)) is) (draw Ω is f)*
     (a^k*b^(is.length - k))≤
     (tally q Ω*a+tally (fun x=>¬ q x) Ω*b)^is.length:=by
 classical
 rw [z212 Ω is hn f q (fun n=>k≤ n)]
 have he:=z193 Ω (fun x=>decide (q x)) hab is.length k
 have hf:y21 (fun x=>decide (q x)) Ω=tally (fun x=>¬ q x) Ω:=by
   unfold y21
   rw [← z203]
   exact z200 (fun x _=>by simp)
 simp only [hf,z204] at he
 exact he
lemma z214 (Ω:List A) (is:List I) (hn:is.Nodup)
   (f:I→ A) (q:A→ Prop) {a b:Nat} (hab:b≤ a) (k:Nat)
   (hk:k≤ is.length):
   tally (fun g=>tally (fun i=>q (g i)) is≤ k) (draw Ω is f)*
     (a^(is.length - k)*b^k)≤
     (tally q Ω*b+tally (fun x=>¬ q x) Ω*a)^is.length:=by
 classical
 rw [z212 Ω is hn f q (fun n=>n≤ k)]
 have he:=z194 Ω (fun x=>decide (q x)) hab is.length k hk
 have hf:y21 (fun x=>decide (q x)) Ω=tally (fun x=>¬ q x) Ω:=by
   unfold y21
   rw [← z203]
   exact z200 (fun x _=>by simp)
 simp only [hf,z204] at he
 exact he
end Drawing
end E8.Cond
namespace E8.Spoil.Frame
variable {I A L X B:Type} (F:Frame A L X B)
def sample (f:I→ A):Frame I L X B where
 label:=F.label
 other:=F.other
 owns i:=F.owns (f i)
 edge i:=F.edge (f i)
 tip i:=F.tip (f i)
 otherEdge:=F.otherEdge
 otherTip:=F.otherTip
 edge_ne:=F.edge_ne
 tip_owns:=F.tip_owns
 edge_not_tip:=F.edge_not_tip
 edge_not_tip_rev:=F.edge_not_tip_rev
def trial (w:I→ A) (P:I→ Prop) (S:X→ Prop) (x:A):Prop:=
 ∃ y z,F.hitPair S x y z∧
   ((F.sample w).marked P y z∨
   (∃ a b,a≠ b∧F.owns x a∧F.owns x b∧
     (F.outside a y z∨F.outside b y z)∧
     (F.sample w).close (fun j=>¬ P j) a b)∨F.third x y z)
variable {P:I→ Prop} {g w:I→ A}
lemma z215 (hw: ∀ i, ¬ P i→ g i=w i):
   (F.sample g).close (fun i=>¬ P i)=(F.sample w).close (fun i=>¬ P i):=by
 have hp:(F.sample g).pair (fun i=>¬ P i)=(F.sample w).pair (fun i=>¬ P i):=by
   funext a b
   apply propext
   apply exists_congr
   intro i
   by_cases h: ¬ P i
   · simp [sample,hw i h]
   · simp [h]
 funext a b
 simp only [close,hp]
lemma z216 (hw: ∀ i, ¬ P i→ g i=w i):
   (F.sample g).marked P=(F.sample w).marked P:=by
 have ht:(F.sample g).tips (fun i=>¬ P i)=(F.sample w).tips (fun i=>¬ P i):=by
   funext a b
   apply propext
   apply or_congr_right
   apply exists_congr
   intro i
   by_cases h: ¬ P i
   · simp [sample,hw i h]
   · simp [h]
 funext y z
 simp only [marked,mixed,F.z215 hw,ht]
 rfl
lemma z217 (hw: ∀ i, ¬ P i→ g i=w i) (S:X→ Prop) (i:I):
   (F.sample g).spoiled S P i↔ P i∧F.trial w P S (g i):=by
 simp only [spoiled,badSupport,F.z216 hw,F.z215 hw]
 rfl
end E8.Spoil.Frame
namespace E8.Cond
open E8.Base
open E8.Spoil (Frame tally z102 z104 z114 z113
                   z100 z101)
variable {I A L X B:Type}
noncomputable def y1 (is:List I) (P:I→ Prop):List I:=by
 classical
 exact is.filter fun i=>decide (P i)
noncomputable def y38 (is:List I) (P:I→ Prop):List I:=by
 classical
 exact is.filter fun i=>!(decide (P i))
noncomputable def mask (P:I→ Prop) (f g:I→ A):I→ A:=by
 classical
 exact fun i=>if P i then f i else g i
lemma z218 (is:List I) (P:I→ Prop):
   (y38 is P++y1 is P).Perm is:=
 List.perm_append_comm.trans (List.filter_append_perm _ _)
lemma z219 (is:List I) (P:I→ Prop) (hn:is.Nodup):
   (y1 is P).Nodup:=hn.sublist List.filter_sublist
variable [DecidableEq I]
lemma z220 {Ω:List A} {is:List I} {P:I→ Prop} {w g:I→ A}
   (hg:g∈ draw Ω (y1 is P) w): ∀ i, ¬ P i→ g i=w i:=by
 intro i hi
 exact z209 hg (by simp [y1,hi])
lemma z221 {Ω:List A} {is:List I} {P:I→ Prop} {f w g:I→ A}
   (hw:w∈ draw Ω (y38 is P) f) (hg:g∈ draw Ω (y1 is P) w):
   mask P f g=w:=by
 funext i
 by_cases hi:P i
 · have hh:w i=f i:=z209 hw (by simp [y38,hi])
   simp [mask,hi,hh]
 · simp [mask,hi,z220 hg i hi]
lemma z222 (F:Frame A L X B) {Ω:List A} {is:List I}
   {P:I→ Prop} {w g:I→ A} (hg:g∈ draw Ω (y1 is P) w)
   (S:X→ Prop):
   tally ((F.sample g).spoiled S P) is=
     tally (fun i=>F.trial w P S (g i)) (y1 is P):=by
 classical
 unfold y1
 rw [z205]
 exact z200 (fun i _=>F.z217 (z220 hg) S i)
lemma z223 (Ω:List A) (q:A→ Prop) {a b H:Nat} (hab:b≤ a)
   (h:tally q Ω≤ H):
   tally q Ω*a+tally (fun x=>¬ q x) Ω*b≤
     Ω.length*b+H*(a - b):=by
 have hc:=E8.Spoil.z115 q Ω
 have ht:=Nat.mul_le_mul_right (a - b) h
 have he:tally q Ω*a=tally q Ω*b+tally q Ω*(a - b):=by
   rw [← Nat.mul_add,Nat.add_sub_of_le hab]
 rw [← hc,Nat.add_mul,he]
 omega
lemma z224 (Ω:List A) (q:A→ Prop) {a b H:Nat} (hab:b≤ a)
   (h:H≤ tally q Ω):
   tally q Ω*b+tally (fun x=>¬ q x) Ω*a≤
     Ω.length*a - H*(a - b):=by
 have hc:=E8.Spoil.z115 q Ω
 have ht:=Nat.mul_le_mul_right (a - b) h
 have he:tally q Ω*a=tally q Ω*b+tally q Ω*(a - b):=by
   rw [← Nat.mul_add,Nat.add_sub_of_le hab]
 rw [← hc,Nat.add_mul,he]
 omega
lemma z225 (F:Frame A L X B) (Ω:List A) (is:List I)
   (hn:is.Nodup) (f:I→ A) (sets:List (X→ Prop))
   {a b:Nat} (hab:b≤ a) (k H:Nat) (hk:k≤ is.length)
   (h: ∀ S∈ sets,H≤ tally (F.hit S) Ω):
   tally (fun g=>∃ S∈ sets,tally ((F.sample g).hit S) is≤ k) (draw Ω is f)*
     (a^(is.length - k)*b^k)≤
     sets.length*(Ω.length*a - H*(a - b))^is.length:=by
 apply z206 _ sets (fun S g=>tally ((F.sample g).hit S) is≤ k)
 intro S hs
 exact Nat.le_trans (z214 Ω is hn f (F.hit S) hab k hk)
   (Nat.pow_le_pow_left (z224 Ω (F.hit S) hab (h S hs)) _)
lemma z226 (F:Frame A L X B) (Ω:List A) (is:List I)
   (hn:is.Nodup) (P:I→ Prop) (f w:I→ A)
   (hw:w∈ draw Ω (y38 is P) f)
   (sets:List (X→ Prop)) (pass:(I→ A)→(X→ Prop)→ Prop)
   {a b:Nat} (hab:b≤ a) (k H:Nat)
   (h: ∀ S∈ sets,pass w S→ tally (F.trial w P S) Ω≤ H):
   tally (fun g=>∃ S∈ sets,pass (mask P f g) S∧
     k≤ tally ((F.sample g).spoiled S P) is) (draw Ω (y1 is P) w)*
     (a^k*b^((y1 is P).length - k))≤
     sets.length*(Ω.length*b+H*(a - b))^(y1 is P).length:=by
 apply z206 _ sets (fun S g=>pass (mask P f g) S∧
   k≤ tally ((F.sample g).spoiled S P) is)
 intro S hs
 by_cases hp:pass w S
 · have he:tally (fun g=>pass (mask P f g) S∧
       k≤ tally ((F.sample g).spoiled S P) is) (draw Ω (y1 is P) w)=
       tally (fun g=>k≤ tally (fun i=>F.trial w P S (g i)) (y1 is P))
         (draw Ω (y1 is P) w):=by
     apply z200
     intro g hg
     rw [z221 hw hg,z222 F hg S]
     simp only [hp,true_and]
   rw [he]
   exact Nat.le_trans (z213 Ω _ (z219 is P hn) w
     (F.trial w P S) hab k)
     (Nat.pow_le_pow_left (z223 Ω _ hab (h S hs hp)) _)
 · have hzero:tally (fun g=>pass (mask P f g) S∧
       k≤ tally ((F.sample g).spoiled S P) is) (draw Ω (y1 is P) w)=
       tally (fun _=>False) (draw Ω (y1 is P) w):=by
     apply z200
     intro g hg
     simp only [z221 hw hg,hp,false_and]
   rw [hzero]
   have he: ∀ xs:List (I→ A),tally (fun _=>False) xs=0:=by
     intro xs
     induction xs with
     | nil=>simp
     | cons x xs ih=>rw [z101 xs (fun h=>h),ih]
   rw [he,Nat.zero_mul]
   exact Nat.zero_le _
lemma z227 (F:Frame A L X B) (Ω:List A) (is:List I)
   (hn:is.Nodup) (P:I→ Prop) (f:I→ A)
   (sets:List (X→ Prop)) (pass:(I→ A)→(X→ Prop)→ Prop)
   {a b:Nat} (hab:b≤ a) (k H:Nat)
   (h: ∀ w∈ draw Ω (y38 is P) f, ∀ S∈ sets,pass w S→
     tally (F.trial w P S) Ω≤ H):
   tally (fun g=>∃ S∈ sets,pass (mask P f g) S∧
     k≤ tally ((F.sample g).spoiled S P) is) (draw Ω is f)*
     (a^k*b^((y1 is P).length - k))≤
     Ω.length^(y38 is P).length*
       (sets.length*(Ω.length*b+H*(a - b))^(y1 is P).length):=by
 rw [expose Ω (z218 is P) hn, ← z36,
     ← z208 Ω (y38 is P) f, ← z116]
 apply z117
 intro w hw
 exact z226 F Ω is hn P f w hw sets pass hab k H (h w hw)
end E8.Cond
end

-- Slots
section
namespace E8.Slots
open Finset
variable {α:Type*} [DecidableEq α]
def good (Ω:Finset (Equiv.Perm α)) (A Y:Finset α):Finset (Equiv.Perm α):=
 Ω.filter fun σ=>∀ x∈ A,σ x∈ Y
@[simp] theorem z228 {Ω:Finset (Equiv.Perm α)} {A Y:Finset α} {σ:Equiv.Perm α}:
   σ∈ good Ω A Y↔σ∈Ω∧ ∀ x∈ A,σ x∈ Y:=by
 simp [good]
def Stable (Ω:Finset (Equiv.Perm α)) (U:Finset α):Prop:=
 ∀ i∈ U, ∀ j∈ U, ∀ σ∈Ω,(Equiv.swap i j).trans σ∈Ω
lemma z229 {Ω:Finset (Equiv.Perm α)} {U A Y:Finset α}
   (h:Stable Ω U) {i j:α} (hi:i∈ U \ A) (hj:j∈ U \ A)
   {σ:Equiv.Perm α} (hσ:σ∈ good Ω (insert i A) Y):
   (Equiv.swap i j).trans σ∈ good Ω (insert j A) Y:=by
 obtain ⟨hiU,hiA⟩:=mem_sdiff.mp hi
 obtain ⟨hjU,hjA⟩:=mem_sdiff.mp hj
 obtain ⟨hΩ,hs⟩:=z228.mp hσ
 refine z228.mpr ⟨h i hiU j hjU σ hΩ, ?_⟩
 intro x hx
 rcases mem_insert.mp hx with rfl | hx
 · simpa using hs i (mem_insert_self _ _)
 · have hxi:x≠ i:=fun e=>hiA (e ▸ hx)
   have hxj:x≠ j:=fun e=>hjA (e ▸ hx)
   simpa [Equiv.swap_apply_of_ne_of_ne hxi hxj] using hs x (mem_insert_of_mem hx)
lemma z230 {Ω:Finset (Equiv.Perm α)} {U A:Finset α}
   (h:Stable Ω U) {i j:α} (hi:i∈ U \ A) (hj:j∈ U \ A) (Y:Finset α):
   (good Ω (insert i A) Y).card=(good Ω (insert j A) Y).card:=by
 refine card_bij' (fun σ _=>(Equiv.swap i j).trans σ)
   (fun σ _=>(Equiv.swap j i).trans σ)
   (fun _ hσ=>z229 h hi hj hσ) (fun _ hσ=>z229 h hj hi hσ) ?_ ?_
 · intro σ _
   ext x
   simp [Equiv.swap_comm j i]
 · intro σ _
   ext x
   simp [Equiv.swap_comm j i]
lemma z231 {U A Y:Finset α} (hA:A⊆ U) (σ:Equiv.Perm α)
   (hσ: ∀ x∈ A,σ x∈ Y):
   ((U \ A).filter (fun x=>σ x∈ Y)).card≤ Y.card - A.card:=by
 have he:(U \ A).filter (fun x=>σ x∈ Y)=
     (U.filter (fun x=>σ x∈ Y)) \ A:=by
   ext x
   simp [and_assoc,and_left_comm,and_comm]
 have hs:A⊆ U.filter (fun x=>σ x∈ Y):=
   fun x hx=>mem_filter.mpr ⟨hA hx,hσ x hx⟩
 rw [he,card_sdiff_of_subset hs]
 apply Nat.sub_le_sub_right
 exact card_le_card_of_injOn σ (fun _ hx=>(mem_filter.mp hx).2) σ.injective.injOn
lemma z232 {Ω:Finset (Equiv.Perm α)} {U A:Finset α}
   (h:Stable Ω U) (hA:A⊆ U) {i:α} (hi:i∈ U \ A) (Y:Finset α):
   (U.card - A.card)*(good Ω (insert i A) Y).card≤
   (good Ω A Y).card*(Y.card - A.card):=by
 have hs (x:α):good Ω (insert x A) Y=
     (good Ω A Y).filter (fun σ=>σ x∈ Y):=by
   ext σ
   simp [and_comm,and_left_comm]
 calc
   _= ∑ x∈ U \ A,(good Ω (insert x A) Y).card:=by
     rw [← card_sdiff_of_subset hA]
     exact (sum_const_nat fun x hx=>z230 h hx hi Y).symm
   _= ∑ x∈ U \ A, ∑ σ∈ good Ω A Y,if σ x∈ Y then 1 else 0:=by
     apply sum_congr rfl
     intro x _
     rw [hs,card_eq_sum_ones,sum_filter]
   _= ∑ σ∈ good Ω A Y, ∑ x∈ U \ A,if σ x∈ Y then 1 else 0:=sum_comm
   _≤ ∑ _σ∈ good Ω A Y,(Y.card - A.card):=by
     apply sum_le_sum
     intro σ hσ
     rw [← sum_filter, ← card_eq_sum_ones]
     exact z231 hA σ (z228.mp hσ).2
   _=_:=sum_const_nat (fun _ _=>rfl)
lemma z233 {Ω:Finset (Equiv.Perm α)} {U A:Finset α}
   (h:Stable Ω U) (hA:A⊆ U) (Y:Finset α):
   U.card^A.card*(good Ω A Y).card≤ Y.card^A.card*Ω.card:=by
 by_cases hY:U.card≤ Y.card
 · exact Nat.mul_le_mul (Nat.pow_le_pow_left hY _) (card_filter_le _ _)
 induction A using Finset.induction_on with
 | empty=>simp [good]
 | @insert i A hi ih=>
   obtain ⟨hiU,hAU⟩:=insert_subset_iff.mp hA
   have hg:=z232 h hAU (i:=i) (mem_sdiff.mpr ⟨hiU,hi⟩) Y
   have hlt:A.card< U.card:=
     card_lt_card ((ssubset_iff_of_subset hAU).mpr ⟨i,hiU,hi⟩)
   have hdec:U.card*(Y.card - A.card)≤(U.card - A.card)*Y.card:=by
     rw [Nat.mul_sub,Nat.sub_mul]
     exact Nat.sub_le_sub_left (by rw [Nat.mul_comm A.card]; exact Nat.mul_le_mul_right _ (by omega)) _
   have hstep:U.card*(good Ω (insert i A) Y).card≤
       Y.card*(good Ω A Y).card:=by
     apply Nat.le_of_mul_le_mul_left _ (show 0< U.card - A.card by omega)
     calc
       _=U.card*((U.card - A.card)*(good Ω (insert i A) Y).card):=by ac_rfl
       _≤ U.card*((good Ω A Y).card*(Y.card - A.card)):=Nat.mul_le_mul_left _ hg
       _=U.card*(Y.card - A.card)*(good Ω A Y).card:=by ac_rfl
       _≤(U.card - A.card)*Y.card*(good Ω A Y).card:=Nat.mul_le_mul_right _ hdec
       _=_:=by ac_rfl
   rw [card_insert_of_notMem hi,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
   calc
     _≤ U.card^A.card*(Y.card*(good Ω A Y).card):=Nat.mul_le_mul_left _ hstep
     _=Y.card*(U.card^A.card*(good Ω A Y).card):=by ac_rfl
     _≤ Y.card*(Y.card^A.card*Ω.card):=Nat.mul_le_mul_left _ (ih hAU)
     _=_:=by ac_rfl
lemma z234 {Ω:Finset (Equiv.Perm α)} {U X:Finset α}
   (h:Stable Ω U) (hX:X⊆ U) (Y:Finset α) (t:ℕ):
   U.card^t*(Ω.filter fun σ=>t≤(X.filter fun x=>σ x∈ Y).card).card≤
     X.card.choose t*Y.card^t*Ω.card:=by
 classical
 have hs:(Ω.filter fun σ=>t≤(X.filter fun x=>σ x∈ Y).card)⊆
     (X.powersetCard t).biUnion (fun A=>good Ω A Y):=by
   intro σ hσ
   obtain ⟨hΩ,ht⟩:=mem_filter.mp hσ
   obtain ⟨A,ha,hc⟩:=exists_subset_card_eq ht
   refine mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨?_,hc⟩,z228.mpr ⟨hΩ, ?_⟩⟩
   · exact fun _ hx=>(mem_filter.mp (ha hx)).1
   · exact fun _ hx=>(mem_filter.mp (ha hx)).2
 calc
   _≤ U.card^t*(∑ A∈ X.powersetCard t,(good Ω A Y).card):=
     Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
   _= ∑ A∈ X.powersetCard t,U.card^t*(good Ω A Y).card:=mul_sum _ _ _
   _≤ ∑ _A∈ X.powersetCard t,Y.card^t*Ω.card:=by
     apply sum_le_sum
     intro A ha
     obtain ⟨hsub,hsize⟩:=mem_powersetCard.mp ha
     rw [← hsize]
     exact z233 h (hsub.trans hX) Y
   _=_:=by rw [sum_const_nat (fun _ _=>rfl),card_powersetCard,Nat.mul_assoc]
variable [Fintype α]
lemma z235 (X Y:Finset α) (t:ℕ):
   (Fintype.card α)^t*
       ((Finset.univ:Finset (Equiv.Perm α)).filter fun σ=>
         t≤(X.filter fun x=>σ x∈ Y).card).card≤
     X.card.choose t*Y.card^t*Fintype.card (Equiv.Perm α):=by
 simpa only [card_univ] using
   z234 (Ω:=(univ:Finset (Equiv.Perm α)))
     (U:=univ) (X:=X) (fun _ _ _ _ _ _=>mem_univ _) (subset_univ _) Y t
def y42 (E:Finset α) (ρ:α→α):Finset (Equiv.Perm α):=
 univ.filter fun σ=>∀ x∈ E,σ x=ρ x
lemma z236 (E:Finset α) (ρ:α→α):
   Stable (y42 E ρ) (univ \ E):=by
 intro i hi j hj σ hσ
 obtain ⟨_,hi⟩:=mem_sdiff.mp hi
 obtain ⟨_,hj⟩:=mem_sdiff.mp hj
 refine mem_filter.mpr ⟨mem_univ _, ?_⟩
 intro x hx
 have hxi:x≠ i:=fun e=>hi (e ▸ hx)
 have hxj:x≠ j:=fun e=>hj (e ▸ hx)
 simpa [Equiv.swap_apply_of_ne_of_ne hxi hxj] using (mem_filter.mp hσ).2 x hx
lemma z237 (E:Finset α) (ρ:α→α) (X Y:Finset α) (t:ℕ)
   (hX:Disjoint X E):
   (Fintype.card α - E.card)^t*
       ((y42 E ρ).filter fun σ=>t≤(X.filter fun x=>σ x∈ Y).card).card≤
     X.card.choose t*Y.card^t*(y42 E ρ).card:=by
 have hs:X⊆ univ \ E:=
   fun x hx=>mem_sdiff.mpr ⟨mem_univ _,fun he=>disjoint_left.mp hX hx he⟩
 simpa only [card_sdiff_of_subset (subset_univ E),card_univ] using
   z234 (z236 E ρ) hs Y t
def slots {m:ℕ} (r:ℕ) (X:Finset (Fin m)):Finset (Fin m× Fin r):=
 X×ˢ univ
@[simp] theorem z238 {m r:ℕ} (X:Finset (Fin m)):
   (slots r X).card=X.card*r:=by simp [slots]
@[simp] theorem z239 {m r:ℕ} {X:Finset (Fin m)} {x:Fin m× Fin r}:
   x∈ slots r X↔ x.1∈ X:=by simp [slots]
def rectangle {m r:ℕ} (X Y:Finset (Fin m)) (σ:Equiv.Perm (Fin m× Fin r)):ℕ:=
 ((slots r X).filter fun x=>(σ x).1∈ Y).card
lemma z240 {m:ℕ} (r:ℕ) (X Y:Finset (Fin m)) (t:ℕ):
   (m*r)^t*
       ((univ:Finset (Equiv.Perm (Fin m× Fin r))).filter fun σ=>
         t≤ rectangle X Y σ).card≤
     (X.card*r).choose t*(Y.card*r)^t*Fintype.card (Equiv.Perm (Fin m× Fin r)):=by
 have he (σ:Equiv.Perm (Fin m× Fin r)):
     ((slots r X).filter fun x=>σ x∈ slots r Y).card=rectangle X Y σ:=by
   unfold rectangle
   congr 1
   ext x
   simp
 simpa only [he,Fintype.card_prod,Fintype.card_fin,z238] using
   z235 (slots r X) (slots r Y) t
lemma z74 {m r:ℕ} (σ:Equiv.Perm (Fin m× Fin r))
   (X:Finset (Fin m)):
   ((univ:Finset (Fin m× Fin r)).filter fun x=>(σ x).1∈ X).card=X.card*r:=by
 rw [← z238]
 refine card_bij' (fun x _=>σ x) (fun y _=>σ.symm y) ?_ ?_ ?_ ?_
 · intro x hx
   exact z239.mpr (mem_filter.mp hx).2
 · intro y hy
   simpa using z239.mp hy
 · intro x _
   exact σ.symm_apply_apply x
 · intro y _
   exact σ.apply_symm_apply y
lemma z241 {m r:ℕ} (σ:Equiv.Perm (Fin m× Fin r)) (i:Fin m):
   ((univ:Finset (Fin m× Fin r)).filter fun x=>(σ x).1=i).card=r:=by
 have he:((univ:Finset (Fin m× Fin r)).filter fun x=>(σ x).1=i)=
     (univ.filter fun x=>(σ x).1∈({i}:Finset (Fin m))):=by ext x; simp
 rw [he,z74]
 simp
end E8.Slots
end

-- Trial
section
namespace E8.Trial
open Finset
open E8.Slots
variable {α β γ:Type} [DecidableEq α]
lemma z242 (s:Finset α) (T:Finset β) (events:β→ Finset α)
   (w M:ℕ) (h: ∀ x∈ s, ∃ t∈ T,x∈ events t)
   (hb: ∀ t∈ T,w*(events t).card≤ M):
   w*s.card≤ T.card*M:=by
 have hs:s⊆ T.biUnion events:=fun x hx=>mem_biUnion.mpr (h x hx)
 calc
   _≤ w* ∑ t∈ T,(events t).card:=
     Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
   _= ∑ t∈ T,w*(events t).card:=mul_sum _ _ _
   _≤ ∑ _t∈ T,M:=sum_le_sum hb
   _=_:=sum_const_nat (fun _ _=>rfl)
lemma z243 {Ω:Finset (Equiv.Perm α)} {U:Finset α}
   (hs:Stable Ω U) (C:Equiv.Perm α→ Finset α)
   (hf: ∀ i∈ U, ∀ j∈ U, ∀ σ∈Ω,C ((Equiv.swap i j).trans σ)=C σ)
   (D:ℕ) (hD: ∀ σ∈Ω,(C σ).card≤ D) {i:α} (hi:i∈ U):
   U.card*(Ω.filter (fun σ=>σ i∈ C σ)).card≤ D*Ω.card:=by
 have he (j:α) (hj:j∈ U):
     (Ω.filter (fun σ=>σ j∈ C σ)).card=
       (Ω.filter (fun σ=>σ i∈ C σ)).card:=by
   refine card_bij' (fun σ _=>(Equiv.swap j i).trans σ)
     (fun σ _=>(Equiv.swap i j).trans σ) ?_ ?_ ?_ ?_
   · intro σ hσ
     obtain ⟨hΩ,hx⟩:=mem_filter.mp hσ
     refine mem_filter.mpr ⟨hs j hj i hi σ hΩ, ?_⟩
     rw [hf j hj i hi σ hΩ]
     simpa using hx
   · intro σ hσ
     obtain ⟨hΩ,hx⟩:=mem_filter.mp hσ
     refine mem_filter.mpr ⟨hs i hi j hj σ hΩ, ?_⟩
     rw [hf i hi j hj σ hΩ]
     simpa using hx
   · intro σ _
     ext x
     simp [Equiv.swap_comm j i]
   · intro σ _
     ext x
     simp [Equiv.swap_comm j i]
 calc
   _= ∑ j∈ U,(Ω.filter (fun σ=>σ j∈ C σ)).card:=
     (sum_const_nat he).symm
   _= ∑ σ∈Ω,(U.filter fun j=>σ j∈ C σ).card:=by
     simp only [card_filter]
     exact sum_comm
   _≤ ∑ _σ∈Ω,D:=by
     apply sum_le_sum
     intro σ hσ
     exact (card_le_card_of_injOn σ (fun _ hx=>(mem_filter.mp hx).2)
       σ.injective.injOn).trans (hD σ hσ)
   _=_:=by rw [sum_const_nat (fun _ _=>rfl),Nat.mul_comm]
variable [Fintype α]
def pins (e:α×α) (a b:α):Finset (Equiv.Perm α):=
 good univ {e.1,e.2} {a,b}
lemma z244 {e:α×α} {a b:α} {σ:Equiv.Perm α}
   (ha:σ e.1=a) (hb:σ e.2=b):σ∈ pins e a b:=by
 apply z228.mpr
 refine ⟨mem_univ _, ?_⟩
 intro i hi
 simp at hi
 rcases hi with rfl | rfl<;> simp [ha,hb]
lemma z245 {e:α×α} (he:e.1≠ e.2) (a b:α):
   Fintype.card α^2*(pins e a b).card≤4*Fintype.card (Equiv.Perm α):=by
 have hh:=z233 (Ω:=(univ:Finset (Equiv.Perm α)))
   (U:=univ) (A:={e.1,e.2}) (fun _ _ _ _ _ _=>mem_univ _) (subset_univ _) {a,b}
 rw [card_pair he,card_univ,card_univ] at hh
 have hc:({a,b}:Finset α).card≤2:=by
   simpa using card_insert_le a ({b}:Finset α)
 exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc 2))
lemma z246 {e:α×α} {a b:α} {A:Finset α}
   (h₁:e.1∈ A) (h₂:e.2∈ A):Stable (pins e a b) (univ \ A):=by
 intro i hi j hj σ hσ
 refine z228.mpr ⟨mem_univ _, ?_⟩
 intro u hu
 have hu':u∈ A:=by
   rcases mem_insert.mp hu with rfl | hu
   · exact h₁
   · exact (mem_singleton.mp hu).symm ▸ h₂
 have hui:u≠ i:=fun h=>(mem_sdiff.mp hi).2 (h ▸ hu')
 have huj:u≠ j:=fun h=>(mem_sdiff.mp hj).2 (h ▸ hu')
 simpa [Equiv.swap_apply_of_ne_of_ne hui huj] using (z228.mp hσ).2 _ hu
lemma z247 (e:α×α) (a b:α) (C:α→ Finset α)
   (D:ℕ) (hD: ∀ x,(C x).card≤ D) (i j:α):
   (Fintype.card α - 3)*
     ((pins e a b).filter fun σ=>i≠ e.1∧i≠ e.2∧i≠ j∧σ i∈ C (σ j)).card≤
       D*(pins e a b).card:=by
 by_cases hf:i≠ e.1∧i≠ e.2∧i≠ j
 · let U:Finset α:=univ \ {j,e.1,e.2}
   have hu:Fintype.card α - 3≤ U.card:=by
     unfold U
     rw [card_sdiff_of_subset (subset_univ _),card_univ]
     apply Nat.sub_le_sub_left
     have h:=card_insert_le j ({e.1,e.2}:Finset α)
     have h':=card_insert_le e.1 ({e.2}:Finset α)
     rw [card_singleton] at h'
     omega
   have hi:i∈ U:=by simp [U,hf.1,hf.2.1,hf.2.2]
   have hs:Stable (pins e a b) U:=z246 (by simp) (by simp)
   have hh:=z243 hs (fun σ=>C (σ j)) (by
     intro x hx y hy σ _
     have hjx:j≠ x:=fun he=>(mem_sdiff.mp hx).2 (by simp [← he])
     have hjy:j≠ y:=fun he=>(mem_sdiff.mp hy).2 (by simp [← he])
     simp [Equiv.swap_apply_of_ne_of_ne hjx hjy]) D (fun σ _=>hD (σ j)) hi
   refine Nat.le_trans ?_ hh
   exact Nat.mul_le_mul hu (card_le_card fun σ hσ=>
     mem_filter.mpr ⟨(mem_filter.mp hσ).1,(mem_filter.mp hσ).2.2.2.2⟩)
 · have hh: ∀ σ:Equiv.Perm α, ¬ (i≠ e.1∧i≠ e.2∧i≠ j∧σ i∈ C (σ j)):=
     fun _ h=>hf ⟨h.1,h.2.1,h.2.2.1⟩
   simp [hh]
lemma z248 (e:α×α) (a b:α) (Y:Finset α)
   (D:ℕ) (hD:Y.card≤ D) (i:α):
   (Fintype.card α - 3)*
     ((pins e a b).filter fun σ=>i≠ e.1∧i≠ e.2∧σ i∈ Y).card≤
       D*(pins e a b).card:=by
 by_cases hf:i≠ e.1∧i≠ e.2
 · have hh:=z247 e a b (fun _=>Y) D (fun _=>hD) i e.1
   refine Nat.le_trans ?_ hh
   apply Nat.mul_le_mul_left
   apply card_le_card
   intro σ hσ
   exact mem_filter.mpr ⟨(mem_filter.mp hσ).1,hf.1,hf.2,hf.1,(mem_filter.mp hσ).2.2.2⟩
 · have hh: ∀ σ:Equiv.Perm α, ¬ (i≠ e.1∧i≠ e.2∧σ i∈ Y):=
     fun _ h=>hf ⟨h.1,h.2.1⟩
   simp [hh]
lemma z249 (e:α×α) (a b:α) (P:Finset α) (C:α→ Finset α)
   (Y:Finset α) (D T:ℕ) (hD: ∀ x,(C x).card≤ D) (hT:Y.card≤ T):
   (Fintype.card α - 3)*
     ((pins e a b).filter fun σ=>
       (∃ i∈ P, ∃ j∈ P,i≠ e.1∧i≠ e.2∧i≠ j∧σ i∈ C (σ j))∨
       (∃ i∈ P,i≠ e.1∧i≠ e.2∧σ i∈ Y)).card≤
     (P.card^2*D+P.card*T)*(pins e a b).card:=by
 let Z:=pins e a b
 let p:=fun ij:α×α=>Z.filter fun σ=>
   ij.1≠ e.1∧ij.1≠ e.2∧ij.1≠ ij.2∧σ ij.1∈ C (σ ij.2)
 let q:=fun i:α=>Z.filter fun σ=>i≠ e.1∧i≠ e.2∧σ i∈ Y
 let U:=(P×ˢ P).biUnion p
 let V:=P.biUnion q
 have hb:(Fintype.card α - 3)*U.card≤
     (P×ˢ P).card*(D*Z.card):=
   z242 U (P×ˢ P) p _ _ (fun _ hx=>mem_biUnion.mp hx)
     (fun ij _=>z247 e a b C D hD ij.1 ij.2)
 have hc:(Fintype.card α - 3)*V.card≤ P.card*(T*Z.card):=
   z242 V P q _ _ (fun _ hx=>mem_biUnion.mp hx)
     (fun i _=>z248 e a b Y T hT i)
 rw [card_product] at hb
 rw [Nat.add_mul,Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc P.card T]
 refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ?_ (card_union_le U V))) ?_
 · apply card_le_card
   intro σ hσ
   obtain ⟨hΩ,hσ'⟩:=mem_filter.mp hσ
   rcases hσ' with ⟨i,hi,j,hj,hij⟩ | ⟨i,hi,hij⟩
   · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
       ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr ⟨hΩ,hij⟩⟩))
   · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
       ⟨i,hi,mem_filter.mpr ⟨hΩ,hij⟩⟩))
 · rw [Nat.mul_add]
   exact Nat.add_le_add hb hc
end E8.Trial
end

-- TrialSum
section
namespace E8.Trial
open E8.Spoil (Frame tally)
open Finset
open scoped Classical
variable {α X B I:Type} [DecidableEq α]
lemma z250 (s:Finset α) (p:α→ Prop) [DecidablePred p]:
   tally p s.toList=(s.filter p).card:=by
 unfold tally
 rw [← List.toFinset_card_of_nodup (s.nodup_toList.sublist List.filter_sublist),
   List.toFinset_filter,toList_toFinset]
 simp
variable [Fintype α]
lemma z251 (F:Frame (Equiv.Perm α) α X B) (w:I→ Equiv.Perm α)
   (Q:I→ Prop) (R:Finset X) (P:Finset α) (E:Finset (α×α))
   (hE: ∀ e∈ E,e.1≠ e.2)
   (hedge: ∀ σ a b,F.edge σ a b→ ∃ e∈ E,σ e.1=a∧σ e.2=b)
   (howns: ∀ σ a,F.owns σ a→ ∃ i∈ P,σ i=a)
   (M:Finset (X× X))
   (hM: ∀ y∈ R, ∀ z∈ R,y≠ z→(F.sample w).marked Q y z→(y,z)∈ M)
   (C:α→ Finset α)
   (hC: ∀ a b,(F.sample w).close (fun j=>¬ Q j) a b→ b∈ C a)
   (Y:X→ X→ Finset α)
   (hY: ∀ y∈ R, ∀ z∈ R, ∀ x,
     F.otherTip (F.other y) (F.other x)∨F.otherTip (F.other z) (F.other x)→
       F.label x∈ Y y z)
   (D T:ℕ) (hD: ∀ a,(C a).card≤ D)
   (hT: ∀ y∈ R, ∀ z∈ R,(Y y z).card≤ T):
   (Fintype.card α^2*(Fintype.card α - 3))*
     tally (F.trial w Q (fun x=>x∈ R)) (univ:Finset (Equiv.Perm α)).toList≤
   (M.card*E.card)*((Fintype.card α - 3)*(4*Fintype.card (Equiv.Perm α)))+
   (R.card*R.card*E.card)*
     ((P.card^2*D+P.card*T)*(4*Fintype.card (Equiv.Perm α))):=by
 let pair:=fun t:(X× X)×(α×α)=>pins t.2 (F.label t.1.1) (F.label t.1.2)
 let extra:=fun t:(X× X)×(α×α)=>(pair t).filter fun σ=>
   (∃ i∈ P, ∃ j∈ P,i≠ t.2.1∧i≠ t.2.2∧i≠ j∧σ i∈ C (σ j))∨
   (∃ i∈ P,i≠ t.2.1∧i≠ t.2.2∧σ i∈ Y t.1.1 t.1.2)
 let m:=Fintype.card α
 let A:=(M×ˢ E).biUnion pair
 let Z:=((R×ˢ R)×ˢ E).biUnion extra
 have ha:m^2*(m - 3)*A.card≤
     (M×ˢ E).card*((m - 3)*(4*Fintype.card (Equiv.Perm α))):=by
   refine z242 A _ pair _ _ (fun σ hσ=>mem_biUnion.mp hσ) ?_
   intro t ht
   rw [Nat.mul_comm (m^2),Nat.mul_assoc]
   exact Nat.mul_le_mul_left _ (z245 (hE t.2 (mem_product.mp ht).2) _ _)
 have hz:m^2*(m - 3)*Z.card≤
     ((R×ˢ R)×ˢ E).card*((P.card^2*D+P.card*T)*
       (4*Fintype.card (Equiv.Perm α))):=by
   refine z242 Z _ extra _ _ (fun σ hσ=>mem_biUnion.mp hσ) ?_
   intro t ht
   obtain ⟨hyz,he⟩:=mem_product.mp ht
   obtain ⟨hy,hzz⟩:=mem_product.mp hyz
   have hh:=z249 t.2 (F.label t.1.1) (F.label t.1.2)
     P C (Y t.1.1 t.1.2) D T hD (hT _ hy _ hzz)
   rw [Nat.mul_assoc]
   refine (Nat.mul_le_mul_left _ hh).trans ?_
   rw [Nat.mul_left_comm]
   exact Nat.mul_le_mul_left _ (z245 (hE _ he) _ _)
 rw [card_product] at ha
 rw [card_product,card_product] at hz
 rw [z250]
 refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans ?_ (card_union_le A Z))) ?_
 · apply card_le_card
   intro σ hσ
   obtain ⟨y,z,⟨hy,hz',hed,_⟩,hf⟩:=(mem_filter.mp hσ).2
   obtain ⟨e,he,hey,hez⟩:=hedge _ _ _ hed
   have pin:σ∈ pair ((y,z),e):=z244 hey hez
   have hne:y≠ z:=fun heq=>F.edge_ne hed (congrArg F.label heq)
   have hpos: ∀ i,F.outside (σ i) y z→ i≠ e.1∧i≠ e.2:=
     fun i ho=>⟨fun h=>ho.1 ((congrArg σ h).trans hey),
       fun h=>ho.2 ((congrArg σ h).trans hez)⟩
   rcases hf with hm | hf
   · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
       ⟨((y,z),e),mem_product.mpr ⟨hM _ hy _ hz' hne hm,he⟩,pin⟩))
   refine mem_union.mpr (Or.inr (mem_biUnion.mpr
     ⟨((y,z),e),mem_product.mpr ⟨mem_product.mpr ⟨hy,hz'⟩,he⟩,
      mem_filter.mpr ⟨pin,?_⟩⟩))
   rcases hf with ⟨a,b,hab,hao,hbo,ho,hcl⟩ | ⟨x,hxo,hout,hop⟩
   · obtain ⟨i,hi,rfl⟩:=howns _ _ hao
     obtain ⟨j,hj,rfl⟩:=howns _ _ hbo
     have hij:i≠ j:=fun h=>hab (congrArg σ h)
     left
     rcases ho with ho | ho
     · exact ⟨i,hi,j,hj,(hpos i ho).1,(hpos i ho).2,
         hij,hC _ _ ((F.sample w).z105 hcl)⟩
     · exact ⟨j,hj,i,hi,(hpos j ho).1,(hpos j ho).2,Ne.symm hij,hC _ _ hcl⟩
   · obtain ⟨i,hi,heq⟩:=howns _ _ hxo
     have hp:=hpos i (heq.symm ▸ hout)
     exact Or.inr ⟨i,hi,hp.1,hp.2,heq.symm ▸ hY _ hy _ hz' x hop⟩
 · rw [Nat.mul_add]
   exact Nat.add_le_add ha hz
end E8.Trial
end

-- Hits
section
namespace E8.Hits
open E8.Slots Finset
variable {α:Type*} [DecidableEq α] [Fintype α]
abbrev y12 (α:Type*) [Fintype α] [DecidableEq α]:Finset (Equiv.Perm α):=
 univ
lemma z252:Stable (y12 α) univ:=
 fun _ _ _ _ _ _=>mem_univ _
lemma z253 (Y:Finset α) (σ:Equiv.Perm α):
   (univ.filter fun x=>σ x∈ Y).card=Y.card:=by
 refine card_bij' (fun x _=>σ x) (fun y _=>σ.symm y) ?_ ?_ ?_ ?_
 · intro x hx
   exact (mem_filter.mp hx).2
 · intro y hy
   simpa using hy
 · intro x _
   exact σ.symm_apply_apply x
 · intro y _
   exact σ.apply_symm_apply y
lemma z254 {A Y:Finset α} (σ:Equiv.Perm α)
   (hσ: ∀ x∈ A,σ x∈ Y):
   ((univ \ A).filter (fun x=>σ x∈ Y)).card=Y.card - A.card:=by
 have he:(univ \ A).filter (fun x=>σ x∈ Y)=
     (univ.filter (fun x=>σ x∈ Y)) \ A:=by
   ext x
   simp [and_comm]
 have hs:A⊆ univ.filter (fun x=>σ x∈ Y):=
   fun x hx=>mem_filter.mpr ⟨mem_univ _,hσ x hx⟩
 rw [he,card_sdiff_of_subset hs,z253]
lemma z255 {A:Finset α} {i:α} (hi:i∉ A) (Y:Finset α):
   (Fintype.card α - A.card)*(good (y12 α) (insert i A) Y).card=
   (good (y12 α) A Y).card*(Y.card - A.card):=by
 have hi':i∈ univ \ A:=mem_sdiff.mpr ⟨mem_univ _,hi⟩
 have hs (x:α):good (y12 α) (insert x A) Y=
     (good (y12 α) A Y).filter (fun σ=>σ x∈ Y):=by
   ext σ
   simp [and_comm]
 calc
   _= ∑ x∈ univ \ A,(good (y12 α) (insert x A) Y).card:=by
     have hh:=sum_const_nat (s:=univ \ A)
       (f:=fun x=>(good (y12 α) (insert x A) Y).card)
       (fun _ hx=>z230 z252 hx hi' Y)
     rw [card_sdiff_of_subset (subset_univ A),card_univ] at hh
     exact hh.symm
   _= ∑ x∈ univ \ A, ∑ σ∈ good (y12 α) A Y,if σ x∈ Y then 1 else 0:=by
     apply sum_congr rfl
     intro x _
     rw [hs,card_eq_sum_ones,sum_filter]
   _= ∑ σ∈ good (y12 α) A Y, ∑ x∈ univ \ A,if σ x∈ Y then 1 else 0:=sum_comm
   _=_:=by
     apply sum_const_nat
     intro σ hσ
     rw [← sum_filter, ← card_eq_sum_ones]
     exact z254 σ (z228.mp hσ).2
lemma z256 (a:α) (Y:Finset α):
   Fintype.card α*(good (y12 α) {a} Y).card=
     Fintype.card (Equiv.Perm α)*Y.card:=by
 simpa [good,y12] using z255 (A:= ∅) (i:=a) (by simp) Y
lemma z257 {a b:α} (hne:a≠ b) (Y:Finset α):
   Fintype.card α*(Fintype.card α - 1)*(good (y12 α) {a,b} Y).card=
     Fintype.card (Equiv.Perm α)*Y.card*(Y.card - 1):=by
 have h:=z255 (A:={b}) (i:=a) (by simpa) Y
 rw [card_singleton] at h
 rw [Nat.mul_assoc,h, ← Nat.mul_assoc,z256]
def y29 (P A U:Finset α):Finset (Equiv.Perm α):=
 (y12 α).filter fun σ=>(P.filter fun x=>σ x∈ U)=A
lemma z258 {P A:Finset α} (ha:A⊆ P) (U:Finset α):
   (good (y12 α) A U).card*
       ((Fintype.card α - A.card) - (P.card - A.card)*(U.card - A.card))≤
     (Fintype.card α - A.card)*(y29 P A U).card:=by
 let B:=(P \ A).biUnion fun z=>good (y12 α) (insert z A) U
 have sub:good (y12 α) A U⊆ y29 P A U∪B:=by
   intro σ hσ
   obtain ⟨hΩ,hs⟩:=z228.mp hσ
   by_cases h:(P.filter fun x=>σ x∈ U)=A
   · exact mem_union_left _ (mem_filter.mpr ⟨hΩ,h⟩)
   have hsub:A⊆ P.filter (fun x=>σ x∈ U):=
     fun x hx=>mem_filter.mpr ⟨ha hx,hs x hx⟩
   obtain ⟨z,hz,hza⟩:=(ssubset_iff_of_subset hsub).mp
     ((ssubset_iff_subset_ne).mpr ⟨hsub,Ne.symm h⟩)
   obtain ⟨hzP,hzu⟩:=mem_filter.mp hz
   refine mem_union_right _ (mem_biUnion.mpr
     ⟨z,mem_sdiff.mpr ⟨hzP,hza⟩,z228.mpr ⟨hΩ, ?_⟩⟩)
   intro x hx
   rcases mem_insert.mp hx with rfl | hx
   · exact hzu
   exact hs x hx
 have huv:=(card_le_card sub).trans (card_union_le _ _)
 have hc:(Fintype.card α - A.card)*B.card≤
     (P.card - A.card)*((good (y12 α) A U).card*(U.card - A.card)):=by
   calc
     _≤(Fintype.card α - A.card)*
         ∑ z∈ P \ A,(good (y12 α) (insert z A) U).card:=
       Nat.mul_le_mul_left _ card_biUnion_le
     _=_:=by
       rw [mul_sum, ← card_sdiff_of_subset ha]
       exact sum_const_nat (fun z hz=>z255 (mem_sdiff.mp hz).2 U)
 rw [Nat.mul_sub,Nat.mul_comm _ (Fintype.card α - A.card)]
 have he:=Nat.mul_le_mul_left (Fintype.card α - A.card) huv
 rw [Nat.mul_add] at he
 rw [show (P.card - A.card)*((good (y12 α) A U).card*(U.card - A.card))=
     (good (y12 α) A U).card*((P.card - A.card)*(U.card - A.card)) by ac_rfl] at hc
 omega
def hitSet (P:Finset α) (E:Finset (α×α)) (U:Finset α):Finset (Equiv.Perm α):=
 E.biUnion fun e=>y29 P {e.1,e.2} U
def valid (P:Finset α) (E:Finset (α×α)):Prop:=
 ∀ e∈ E,e.1∈ P∧e.2∈ P∧e.1≠ e.2
@[simp] theorem z259 {σ:Equiv.Perm α} {P A U:Finset α}:
   σ∈ y29 P A U↔(P.filter fun x=>σ x∈ U)=A:=by
 simp [y29,y12]
lemma z260 {P:Finset α} {E:Finset (α×α)} (hv:valid P E)
   (U:Finset α) (σ:Equiv.Perm α):
   (E.filter fun e=>σ∈ y29 P {e.1,e.2} U).card≤2:=by
 by_cases h:σ∈ hitSet P E U
 · obtain ⟨e,he,hs⟩:=mem_biUnion.mp h
   have hu:(E.filter fun f=>σ∈ y29 P {f.1,f.2} U)⊆{e,e.swap}:=by
     intro f hf
     obtain ⟨hfe,hfs⟩:=mem_filter.mp hf
     have hh:=(z259.mp hfs).symm.trans (z259.mp hs)
     have ha:f.1∈({e.1,e.2}:Finset α):=hh ▸ mem_insert_self _ _
     have hb:f.2∈({e.1,e.2}:Finset α):=by rw [← hh]; simp
     simp only [mem_insert,mem_singleton] at ha hb ⊢
     have hn:=(hv f hfe).2.2
     rcases ha with ha | ha<;> rcases hb with hb | hb
     · exact False.elim (hn (ha.trans hb.symm))
     · exact Or.inl (Prod.ext ha hb)
     · exact Or.inr (Prod.ext ha hb)
     · exact False.elim (hn (ha.trans hb.symm))
   exact (card_le_card hu).trans (card_le_two)
 · have he:(E.filter fun e=>σ∈ y29 P {e.1,e.2} U)= ∅ :=by
     apply eq_empty_of_forall_notMem
     intro e he
     exact h (mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)
   rw [he]; simp
lemma z261 {P:Finset α} {E:Finset (α×α)} (hv:valid P E)
   (U:Finset α):
   ∑ e∈ E,(y29 P {e.1,e.2} U).card≤(hitSet P E U).card*2:=by
 have he (e:α×α) (he:e∈ E):
     y29 P {e.1,e.2} U=
     (hitSet P E U).filter (fun σ=>σ∈ y29 P {e.1,e.2} U):=by
   ext σ
   exact ⟨fun h=>mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,h⟩,h⟩,
     fun h=>(mem_filter.mp h).2⟩
 calc
   _= ∑ e∈ E, ∑ σ∈ hitSet P E U,if σ∈ y29 P {e.1,e.2} U then 1 else 0:=by
     apply sum_congr rfl
     intro e he'
     rw [← sum_filter, ← card_eq_sum_ones, ← he e he']
   _= ∑ σ∈ hitSet P E U, ∑ e∈ E,if σ∈ y29 P {e.1,e.2} U then 1 else 0:=
     sum_comm
   _≤ ∑ _σ∈ hitSet P E U,2:=by
     apply sum_le_sum
     intro σ _
     rw [← sum_filter, ← card_eq_sum_ones]
     exact z260 hv U σ
   _=_:=sum_const_nat (fun _ _=>rfl)
lemma z262 {P:Finset α} {E:Finset (α×α)} (hv:valid P E)
   (U:Finset α) {e:α×α} (he:e∈ E):
   (Fintype.card (Equiv.Perm α)*U.card*(U.card - 1))*
       ((Fintype.card α - 2) - (P.card - 2)*(U.card - 2))≤
   Fintype.card α*(Fintype.card α - 1)*(Fintype.card α - 2)*
       (y29 P {e.1,e.2} U).card:=by
 obtain ⟨ha,hb,hn⟩:=hv e he
 have h':({e.1,e.2}:Finset α)⊆ P:=insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩
 have h:=z258 h' U
 rw [card_pair hn] at h
 rw [← z257 hn U,Nat.mul_assoc _ (good (y12 α) {e.1,e.2} U).card,
   Nat.mul_assoc _ (Fintype.card α - 2)]
 exact Nat.mul_le_mul_left _ h
lemma z263 {P:Finset α} {E:Finset (α×α)} (hv:valid P E)
   (U:Finset α):
   E.card*((Fintype.card (Equiv.Perm α)*U.card*(U.card - 1))*
     ((Fintype.card α - 2) - (P.card - 2)*(U.card - 2)))≤
   Fintype.card α*(Fintype.card α - 1)*(Fintype.card α - 2)*
       ((hitSet P E U).card*2):=by
 calc
   _= ∑ _e∈ E,(Fintype.card (Equiv.Perm α)*U.card*(U.card - 1))*
         ((Fintype.card α - 2) - (P.card - 2)*(U.card - 2)):=
     (sum_const_nat (fun _ _=>rfl)).symm
   _≤ ∑ e∈ E,Fintype.card α*(Fintype.card α - 1)*(Fintype.card α - 2)*
         (y29 P {e.1,e.2} U).card:=sum_le_sum (fun _ he=>z262 hv U he)
   _≤_:=by
     rw [← mul_sum]
     exact Nat.mul_le_mul_left _ (z261 hv U)
end E8.Hits
end

-- Sample
section
noncomputable section
open scoped Classical
namespace E8.Bgt
structure Source (q s:ℕ) where
 fits:s≤ q^9
 edge:Fin s→ Fin s→ Prop
 tip:Fin s→ Fin s→ Prop
 good:Graph.Good edge tip
abbrev Draw (q t:ℕ):=
 (Fin t→ Equiv.Perm (Lab q))×(Vert q ≃ Lab q× Fin q)
abbrev Sample (q t:ℕ):=Draw q t× Draw q t
variable {q t s:ℕ}
lemma z264 (q t:ℕ):0< Fintype.card (Sample q t):=by
 let e:Vert q ≃ Lab q× Fin q:=
   Fintype.equivOfCardEq (by simp [Vert,Lab,show q^10=q^9*q by rw [pow_succ]])
 let d:Draw q t:=(fun _=>Equiv.refl _,e)
 exact Fintype.card_pos_iff.mpr ⟨(d,d)⟩
def sheet (H:Source q s) (d:Draw q t):
   Constr.Sheet (Fin s) (Lab q) (Fin t) (Vert q) where
 edge:=H.edge
 tip:=H.tip
 good:=H.good
 slot:=fun i a=>d.1 i (Fin.castLEEmb H.fits a)
 injective:=fun i _ _ h=>(Fin.castLEEmb H.fits).injective ((d.1 i).injective h)
 label:=fun x=>(d.2 x).1
lemma z265 (H:Source q s) (d:Draw q t) (i:Lab q):
   count (sheet H d).family Finset.univ i=q:=by
 change (Finset.univ.filter fun x=>(d.2 x).1=i).card=q
 calc
   _=(Finset.univ:Finset (Fin q)).card:=by
     refine Finset.card_bij' (fun x _=>(d.2 x).2)
       (fun k _=>d.2.symm (i,k)) (fun _ _=>Finset.mem_univ _) ?_ ?_ ?_
     · intro k _
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
     · intro x hx
       have h:=(Finset.mem_filter.mp hx).2
       rw [← h,Prod.mk.eta,d.2.symm_apply_apply]
     · intro k _
       simp
   _=q:=by simp
def rare (H:Source q s) (ps:List (Split t)) (i:Check):Prop:=
 8*(Finset.univ.filter fun ω:Sample q t=>
   ¬ test (sheet H ω.1).family (sheet H ω.2).family ps i).card≤
   Fintype.card (Sample q t)
lemma z266:checks.card=7:=by decide
lemma z267 {H:Source q s} {ps:List (Split t)}
   (h: ∀ i,rare H ps i):
   y68 (Finset.univ:Finset (Sample q t))
     (fun ω=>(sheet H ω.1).family) (fun ω=>(sheet H ω.2).family) ps
     < Fintype.card (Sample q t):=by
 let f (i:Check):=(Finset.univ.filter fun ω:Sample q t=>
   ¬ test (sheet H ω.1).family (sheet H ω.2).family ps i).card
 have hb:8*(∑ i∈ checks,f i)≤7*Fintype.card (Sample q t):=by
   calc
     _= ∑ i∈ checks,8*f i:=Finset.mul_sum _ _ _
     _≤ ∑ _i∈ checks,Fintype.card (Sample q t):=Finset.sum_le_sum (fun i _=>h i)
     _=7*Fintype.card (Sample q t):=by simp [z266]
 change (∑ i∈ checks,f i)< Fintype.card (Sample q t)
 have hp:=z264 q t
 omega
lemma z268 {Ω Δ:Type*} [Fintype Ω] [Fintype Δ]
   (e:Δ ≃ Ω) (a b:Ω→ Side q t) (ps:List (Split t)):
   y68 Finset.univ (fun d=>a (e d)) (fun d=>b (e d)) ps=
     y68 Finset.univ a b ps:=by
 apply Finset.sum_congr rfl
 intro i _
 refine Finset.card_bij' (fun d _=>e d) (fun ω _=>e.symm ω) ?_ ?_
   (fun d _=>e.symm_apply_apply d) (fun ω _=>e.apply_symm_apply ω)
 · intro d hd
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩
 · intro ω hω
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hω).2⟩
end E8.Bgt
end
end

-- TernaryHits
section
namespace E8.Tern.Block
open Classical Finset
variable {s d H:ℕ} {L:Type}
def positions (e:Fin s ↪ L):Finset L:=univ.map e
noncomputable def arcs (B:Block s d H) (e:Fin s ↪ L):Finset (L× L):=
 ((univ×ˢ univ).filter (fun ij:Fin s× Fin s=>B.edge ij.1 ij.2)).map (e.prodMap e)
lemma z269 (e:Fin s ↪ L):(positions e).card=s:=by
 simp [positions]
lemma z270 (B:Block s d H) (e:Fin s ↪ L):
   (B.arcs e).card=s*d:=by
 unfold arcs
 rw [card_map,card_filter,sum_product]
 have h (x:Fin s):(∑ y:Fin s,if B.edge x y then 1 else 0)=d:=by
   simpa only [card_filter] using B.degree_eq x
 simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
lemma valid (B:Block s d H) (e:Fin s ↪ L):
   Hits.valid (positions e) (B.arcs e):=by
 intro z hz
 obtain ⟨⟨a,b⟩,hab,rfl⟩:=Finset.mem_map.mp hz
 have hedge:B.edge a b:=(mem_filter.mp hab).2
 exact ⟨mem_map.mpr ⟨a,mem_univ _,rfl⟩,mem_map.mpr ⟨b,mem_univ _,rfl⟩,
   e.injective.ne (B.good.ne hedge)⟩
lemma z263 [DecidableEq L] [Fintype L] (B:Block s d H) (e:Fin s ↪ L) (U:Finset L):
   (s*d)*((Fintype.card (Equiv.Perm L)*U.card*(U.card - 1))*
     ((Fintype.card L - 2) - (s - 2)*(U.card - 2)))≤
   Fintype.card L*(Fintype.card L - 1)*(Fintype.card L - 2)*
       ((Hits.hitSet (positions e) (B.arcs e) U).card*2):=by
 simpa only [z269,z270] using Hits.z263 (B.valid e) U
open E8.Bgt
variable {q t:ℕ}
def source (B:Block s d H) (h:s≤ q^9):Source q s:=
 ⟨h,B.edge,B.tip,B.good⟩
lemma z271 (B:Block s d H) (h:s≤ q^9) (a:Draw q t) (b:Side q t)
   (i:Fin t) (R:Finset (Vert q))
   (hr:Set.InjOn (sheet (B.source h) a).label (R:Set (Vert q)))
   (hit:a.1 i∈ Hits.hitSet (positions (Fin.castLEEmb h)) (B.arcs (Fin.castLEEmb h))
      (R.image (sheet (B.source h) a).label)):
   ((sheet (B.source h) a).family.frame b).hit (fun x=>x∈ R) i:=by
 let e:=Fin.castLEEmb h
 let label:=(sheet (B.source h) a).label
 obtain ⟨z,hz,hh⟩:=Finset.mem_biUnion.mp hit
 obtain ⟨⟨j,k⟩,hjk,rfl⟩:=Finset.mem_map.mp hz
 have hedge:B.edge j k:=(mem_filter.mp hjk).2
 have he:(positions e).filter (fun w=>a.1 i w∈ R.image label)={e j,e k}:=
   Hits.z259.mp hh
 have hj:e j∈(positions e).filter (fun w=>a.1 i w∈ R.image label):=by
   rw [he]; simp
 have hk:e k∈(positions e).filter (fun w=>a.1 i w∈ R.image label):=by
   rw [he]; simp
 obtain ⟨y,hy,hyi⟩:=mem_image.mp (mem_filter.mp hj).2
 obtain ⟨z,hz,hzi⟩:=mem_image.mp (mem_filter.mp hk).2
 refine ⟨y,z,hy,hz,⟨j,k,hyi.symm,hzi.symm,hedge⟩,?_⟩
 intro x hx hx'
 obtain ⟨l,hl⟩:=hx'
 change a.1 i (e l)=label x at hl
 have hmem:e l∈(positions e).filter (fun w=>a.1 i w∈ R.image label):=
   mem_filter.mpr ⟨mem_map.mpr ⟨l,mem_univ _,rfl⟩,mem_image.mpr ⟨x,hx,hl.symm⟩⟩
 rw [he,mem_insert,mem_singleton] at hmem
 rcases hmem with hmem | hmem
 · rw [hmem] at hl
   exact Or.inl (hr hx hy (hl.symm.trans hyi.symm))
 · rw [hmem] at hl
   exact Or.inr (hr hx hz (hl.symm.trans hzi.symm))
end E8.Tern.Block
end

-- TrialArithmetic
section
namespace E8.Trial
open E8.Spoil (Frame tally)
open Finset
open scoped Classical
variable {α X B I:Type} [DecidableEq α] [Fintype α] [Fintype B] [Fintype X]
lemma z272 (F:Frame I α X B) (Q:I→ Prop) (d t r:ℕ)
   (hd: ∀ i,(univ.filter fun j=>F.pair (fun l=>¬ Q l) i j).card≤ d)
   (ht: ∀ i,(univ.filter fun j=>F.otherTip i j).card≤ t)
   (hr: ∀ i,(univ.filter fun x=>F.other x=i).card≤ r):
   (∃ C:α→ Finset α,(∀ a b,F.close (fun j=>¬ Q j) a b→ b∈ C a)∧
       ∀ a,(C a).card≤ d+d*d)∧
   (∃ Y:X→ X→ Finset α,(∀ y z x,
     F.otherTip (F.other y) (F.other x)∨F.otherTip (F.other z) (F.other x)→
       F.label x∈ Y y z)∧ ∀ y z,(Y y z).card≤(t+t)*r):=by
 let N:=fun i=>univ.filter fun j=>F.pair (fun l=>¬ Q l) i j
 let T:=fun i=>univ.filter fun j=>F.otherTip i j
 let Y:=fun i=>univ.filter fun x=>F.other x=i
 constructor
 · refine ⟨fun a=>N a∪(N a).biUnion N, ?_, ?_⟩
   · intro a b h
     rcases h with h | ⟨c,ha,hb⟩
     · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩))
     · exact mem_union.mpr (Or.inr (mem_biUnion.mpr
         ⟨c,mem_filter.mpr ⟨mem_univ _,ha⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩))
   · intro a
     exact (card_union_le _ _).trans (Nat.add_le_add (hd a)
       ((card_biUnion_le_card_mul (N a) N d (fun i _=>hd i)).trans
         (Nat.mul_le_mul_right d (hd a))))
 · refine ⟨fun y z=>((T (F.other y)∪T (F.other z)).biUnion Y).image F.label, ?_, ?_⟩
   · intro y z x h
     refine mem_image.mpr ⟨x,mem_biUnion.mpr ⟨F.other x,mem_union.mpr ?_,
       mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,rfl⟩
     exact Or.imp (fun h=>mem_filter.mpr ⟨mem_univ _,h⟩)
       (fun h=>mem_filter.mpr ⟨mem_univ _,h⟩) h
   · intro y z
     exact card_image_le.trans
       ((card_biUnion_le_card_mul _ Y r (fun i _=>hr i)).trans
         (Nat.mul_le_mul_right r ((card_union_le _ _).trans
           (Nat.add_le_add (ht _) (ht _)))))
end E8.Trial
namespace E8.Tern.Block
open E8.Bgt
open E8.Constr E8.Spoil
open Finset
open scoped Classical
noncomputable section
variable {q t s d H:ℕ}
abbrev MapQ (q:ℕ):=Vert q ≃ Lab q× Fin q
def catalog (B:Block s d H) (h:s≤ q^9) (a:MapQ q) (b:Side q t):
   Frame (Equiv.Perm (Lab q)) (Lab q) (Vert q) (Lab q):=
 let slot:=fun σ:Equiv.Perm (Lab q)=>fun i=>σ (Fin.castLEEmb h i)
 have hg: ∀ σ,Graph.Good (paint (slot σ) B.edge) (paintTip (slot σ) B.tip):=
   fun σ=>z98 (fun he=>(Fin.castLEEmb h).injective (σ.injective he)) B.good
 { label:=fun x=>(a x).1
   other:=b.label
   owns:=fun σ=>rangeP (slot σ)
   edge:=fun σ=>paint (slot σ) B.edge
   tip:=fun σ i j=>i≠ j∧paintTip (slot σ) B.tip i j
   otherEdge:=b.edges
   otherTip:=b.tips
   edge_ne:=fun {σ _ _} e=>(hg σ).ne e
   tip_owns:=fun u=>(z95 u.1 u.2).2
   edge_not_tip:=fun {σ _ _} e u=>(hg σ).avoid e u.2 ((hg σ).refl _)
   edge_not_tip_rev:=fun {σ _ _} e u=>(hg σ).avoid e ((hg σ).refl _) u.2 }
lemma z273 (B:Block s d H) (h:s≤ q^9) (a:Draw q t) (b:Side q t):
   (B.catalog h a.2 b).sample a.1=(sheet (B.source h) a).family.frame b:=rfl
def y136 (q L:ℕ):= ⌊2*(L:ℝ)^2*ordR q^(-1 / 10^14:ℝ)⌋₊
def rowCap (q:ℕ):= ⌊ordR q^(401 / 1000:ℝ)⌋₊
def tipCap (q:ℕ):= ⌊ordR q^(2 / 5 - 2 / 10^11:ℝ)⌋₊
def y141 (q s d L:ℕ):=
 let m:=q^9
 let c:=rowCap q
 let r:=tipCap q
 let K:=Fintype.card (Equiv.Perm (Lab q))
 (y136 q L*(s*d))*((m-3)*(4*K))+
   (L*L*(s*d))*((s^2*(c+c*c)+s*((r+r)*q))*(4*K))
lemma z274 (B:Block s d H) (h:s≤ q^9) (a b:Draw q t)
   (Q:Split t) (R:Finset (Vert q))
   (passR:pass (sheet (B.source h) a).family (sheet (B.source h) b).family R Q):
   (q^9)^2*(q^9-3)*
     tally ((B.catalog h a.2 (sheet (B.source h) b).family).trial a.1 Q
       (fun x=>x∈ R)) (univ:Finset (Equiv.Perm (Lab q))).toList≤
     y141 q s d R.card:=by
 let F:=B.catalog h a.2 (sheet (B.source h) b).family
 let M:=(R×ˢ R).filter fun z=>z.1≠ z.2∧(F.sample a.1).marked Q z.1 z.2
 have hm:M.card≤ y136 q R.card:=Nat.le_floor passR.2.2
 obtain ⟨⟨C,hC,hD⟩,Y,hY,hT⟩:=
   E8.Trial.z272 (F.sample a.1) Q (rowCap q) (tipCap q) q
     (fun i=>Nat.le_floor (passR.1 i)) (fun i=>Nat.le_floor (passR.2.1 i))
     (fun i=>by
       apply Nat.le_of_eq
       refine Eq.trans ?_ (z265 (B.source h) b i)
       unfold count
       congr 1
       ext x
       simp only [mem_filter]
       rfl)
 let e:=Fin.castLEEmb h
 have he: ∀ σ x y,F.edge σ x y→ ∃ j∈ B.arcs e,σ j.1=x∧σ j.2=y:=by
   rintro σ x y ⟨i,j,hi,hj,hij⟩
   refine ⟨(e i,e j), ?_,hi,hj⟩
   exact mem_map.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,hij⟩,rfl⟩
 have ho: ∀ σ x,F.owns σ x→ ∃ i∈ positions e,σ i=x:=by
   rintro σ x ⟨i,hi⟩
   exact ⟨e i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,hi⟩
 have hc:=E8.Trial.z251 F a.1 Q R (positions e) (B.arcs e)
   (fun ij hij=>(B.valid e ij hij).2.2) he ho M
   (fun y hy z hz hne hmk=>mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,hne,hmk⟩)
   C hC Y (fun y _ z _=>hY y z) _ _ hD (fun y _ z _=>hT y z)
 rw [z269,z270,show Fintype.card (Lab q)=q^9 by simp [Lab]] at hc
 exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
   (Nat.mul_le_mul_right (s*d) hm)) _)
end
end E8.Tern.Block
namespace E8.Cond
open E8.Spoil (Frame tally)
open Finset
open scoped Classical
variable {I A:Type} [DecidableEq I]
lemma z275 (Ω:List A) (is:List I) (f g:I→ A)
   (hΩ: ∀ a,a∈Ω) (h: ∀ j,j∉ is→ g j=f j):
   g∈ draw Ω is f:=by
 induction is generalizing f with
 | nil=>
   have he:g=f:=funext (fun j=>h j (by simp))
   simp [draw,he]
 | cons i is ih=>
   rw [draw]
   refine List.mem_flatMap.mpr ⟨g i,hΩ _,ih _ ?_⟩
   intro j hj
   by_cases hji:j=i
   · simp [put,hji]
   · simp [put,hji,h j (by simp [hji,hj])]
lemma z276 {t:ℕ} [Fintype A] (f:Fin t→ A)
   (p:(Fin t→ A)→ Prop) [DecidablePred p]:
   tally p (draw (univ:Finset A).toList (List.finRange t) f)=
     (univ.filter p).card:=by
 let ys:=draw (univ:Finset A).toList (List.finRange t) f
 have hp:(univ:Finset (Fin t→ A)).toList.Perm ys:=by
   refine List.Subperm.perm_of_length_le (List.subperm_of_subset (nodup_toList _) ?_) ?_
   · intro g _
     exact z275 _ _ _ _ (by simp) (by simp)
   · simp [ys,z208]
 rw [← E8.Trial.z250]
 exact ((hp.filter _).length_eq).symm
end E8.Cond
namespace E8.Tern.Block
open E8.Bgt E8.Cond E8.Spoil
open Finset
open scoped Classical
noncomputable section
variable {q t s d H:ℕ}
abbrev Blocks (q t:ℕ):=Fin t→ Equiv.Perm (Lab q)
abbrev y10 (q:ℕ):=Fintype.card (Equiv.Perm (Lab q))
lemma z277 (B:Block s d H) (h:s≤ q^9) (a:MapQ q) (b:Side q t)
   (P:Split t) (f g:Blocks q t) (R:Finset (Vert q))
   (ok:pass (sheet (B.source h) (g,a)).family b R P):
   pass (sheet (B.source h) (mask P f g,a)).family b R P:=by
 let F:=B.catalog h a b
 have hw: ∀ i, ¬ P i→ mask P f g i=g i:=by
   intro i hi
   simp [mask,hi]
 have hp:(F.sample (mask P f g)).pair (fun i=>¬ P i)=
     (F.sample g).pair (fun i=>¬ P i):=by
   funext x y
   apply propext
   apply exists_congr
   intro i
   by_cases hi:P i
   · simp [hi]
   · simp [Frame.sample,hw i hi]
 unfold E8.Bgt.pass
 rw [← z273 B h (mask P f g,a) b]
 unfold F at hp
 simp only [hp,(B.catalog h a b).z216 hw]
 exact ok
def y96 (q s d L:ℕ):=y141 q s d L / ((q^9)^2*(q^9 - 3))
lemma z278 (B:Block s d H) (h:s≤ q^9)
   (hq:3< q^9) (a b:Draw q t) (Q:Split t) (R:Finset (Vert q))
   (passR:pass (sheet (B.source h) a).family (sheet (B.source h) b).family R Q):
   tally ((B.catalog h a.2 (sheet (B.source h) b).family).trial a.1 Q
       (fun x=>x∈ R)) (univ:Finset (Equiv.Perm (Lab q))).toList≤
     y96 q s d R.card:=by
 apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))).mpr
 rw [Nat.mul_comm]
 exact B.z274 h a b Q R passR
def spoilOver (B:Block s d H) (h:s≤ q^9) (a:MapQ q)
   (b:Draw q t) (Q:Split t) (L k:ℕ) (g:Blocks q t):Prop:=
 ∃ R:Finset (Vert q),R.card=L∧
   pass (sheet (B.source h) (g,a)).family (sheet (B.source h) b).family R Q∧
   k≤ tally (((sheet (B.source h) (g,a)).family.frame (sheet (B.source h) b).family).spoiled
     (fun x=>x∈ R) Q) (List.finRange t)
lemma z279 (B:Block s d H) (h:s≤ q^9) (hq:3< q^9)
   (a:MapQ q) (b:Draw q t) (Q:Split t) (L k u v:ℕ) (hu:v≤ u):
   (univ.filter (B.spoilOver h a b Q L k)).card*
     (u^k*v^((y1 (List.finRange t) Q).length - k))≤
     (y10 q)^(y38 (List.finRange t) Q).length*
       ((q^10)^L*(y10 q*v+y96 q s d L*(u-v))^
         (y1 (List.finRange t) Q).length):=by
 let Ω:=(univ:Finset (Equiv.Perm (Lab q))).toList
 let indices:=List.finRange t
 let f:Blocks q t:=fun _=>Equiv.refl _
 let b':=(sheet (B.source h) b).family
 let F:=B.catalog h a b'
 let sets:=((univ:Finset (Vert q)).powersetCard L).toList.map
   (fun R=>fun x=>x∈ R)
 let useSet:=fun w:Blocks q t=>fun S:Vert q→ Prop=>
   ∃ R:Finset (Vert q),R.card=L∧S=(fun x=>x∈ R)∧
     pass (sheet (B.source h) (w,a)).family b' R Q
 have htrial: ∀ w∈ draw Ω (y38 indices Q) f, ∀ S∈ sets,useSet w S→
     tally (F.trial w Q S) Ω≤ y96 q s d L:=by
   rintro w _ S _ ⟨R,hr,rfl,hpass⟩
   rw [← hr]
   exact B.z278 h hq (w,a) b Q R hpass
 have hm:=z227 F Ω indices (List.nodup_finRange _) Q f sets
   useSet hu k _ htrial
 have hs:sets.length≤(q^10)^L:=by
   simp only [sets,List.length_map,length_toList,card_powersetCard,
     card_univ,Vert,Fintype.card_fin]
   exact Nat.choose_le_pow _ _
 have ho:Ω.length=y10 q:=by simp [Ω,y10]
 rw [← z276 f]
 refine Nat.le_trans ?_ (Nat.le_trans hm ?_)
 · apply Nat.mul_le_mul_right
   apply z102
   rintro g ⟨R,hr,hpass,hk⟩
   have hmR:R∈((univ:Finset (Vert q)).powersetCard L).toList:=by
     exact mem_toList.mpr (mem_powersetCard.mpr ⟨subset_univ _,hr⟩)
   exact ⟨(fun x=>x∈ R),List.mem_map.mpr ⟨R,hmR,rfl⟩,
     ⟨R,hr,rfl,B.z277 h a b' Q f g R hpass⟩,hk⟩
 · rw [ho]
   exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs)
end
end E8.Tern.Block
namespace E8.Tern.Block
open E8.Bgt E8.Cond E8.Spoil
open Finset
open scoped Classical
noncomputable section
variable {q t s d H:ℕ}
def spLim (q L:ℕ):= ⌊(L:ℝ)^2*rate q / logsq q⌋₊ +1
def y44 (q s d:ℕ) (ps:List (Split t)):Prop:=
 ∀ Q∈ ps, ∀ L∈ lengths q, ∃ u v:ℕ,v≤ u∧0< v∧
   let l:=(y1 (List.finRange t) Q).length
   let r:=(y38 (List.finRange t) Q).length
   let k:=spLim q L
   (8*(ps.length*(size q+1)))*
     (y10 q^r*((q^10)^L*(y10 q*v+y96 q s d L*(u-v))^l))≤
     y10 q^t*(u^k*v^(l-k))
lemma z280 (B:Block s d H) (h:s≤ q^9) (hq:3< q^9)
   (ps:List (Split t)) (ha:y44 q s d ps) (a:MapQ q) (b:Draw q t):
   8*(univ.filter (fun g:Blocks q t=>
     ¬ few (sheet (B.source h) (g,a)).family (sheet (B.source h) b).family ps)).card≤
       Fintype.card (Blocks q t):=by
 let Z:=ps.toFinset×ˢ lengths q
 let M:=ps.length*(size q+1)
 have hz:Z.card≤ M:=by
   rw [show Z=ps.toFinset×ˢ lengths q from rfl,card_product]
   exact Nat.mul_le_mul (List.toFinset_card_le _)
     ((card_filter_le _ _).trans (Nat.le_of_eq (card_range _)))
 let f:=fun z:Split t×ℕ=>univ.filter (B.spoilOver h a b z.1 z.2 (spLim q z.2))
 have he: ∀ z∈ Z,(8*M)*(f z).card≤ y10 q^t:=by
   intro z hZ
   obtain ⟨hQ,hL⟩:=mem_product.mp hZ
   obtain ⟨u,v,hu,hv,ht⟩:=ha z.1 (List.mem_toFinset.mp hQ) z.2 hL
   have hu':=Nat.lt_of_lt_of_le hv hu
   have hb:=B.z279 h hq a b z.1 z.2 (spLim q z.2) u v hu
   apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n:=spLim q z.2) hu')
     (Nat.pow_pos (n:=(y1 (List.finRange t) z.1).length - spLim q z.2) hv))
   rw [Nat.mul_assoc]
   exact (Nat.mul_le_mul_left (8*M) hb).trans ht
 have hall:=E8.Trial.z242 (univ.filter (fun g:Blocks q t=>
     ¬ few (sheet (B.source h) (g,a)).family (sheet (B.source h) b).family ps))
     Z f (8*M) (y10 q^t) (by
       intro g hg
       apply Classical.byContradiction
       intro hnone
       apply (mem_filter.mp hg).2
       intro R hr Q hQ hp
       by_contra hn
       have hL:R.card∈ lengths q:=
         mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr.2.2.1),hr.2.1⟩
       apply hnone
       refine ⟨(Q,R.card),mem_product.mpr ⟨List.mem_toFinset.mpr hQ,hL⟩,
         mem_filter.mpr ⟨mem_univ _,R,rfl,hp, ?_⟩⟩
       have hw:0≤ weight R / logsq q:=by
         unfold weight rate ordR logsq
         positivity
       exact Nat.succ_le_of_lt ((Nat.floor_lt hw).mpr (lt_of_not_ge hn))) he
 rw [show Fintype.card (Blocks q t)=y10 q^t by
   simp [Blocks,y10]]
 by_cases hm:M=0
 · have hempty:ps=[]:=by
     have hh:ps.length=0:=(Nat.mul_eq_zero.mp hm).resolve_right (Nat.succ_ne_zero _)
     simpa using hh
   subst ps
   simp [few]
 · have hhh:=hall.trans (Nat.mul_le_mul_right _ hz)
   rw [Nat.mul_comm 8 M,Nat.mul_assoc] at hhh
   exact Nat.le_of_mul_le_mul_left hhh (Nat.pos_of_ne_zero hm)
lemma z281 (p:Draw q t→ Draw q t→ Prop)
   (h: ∀ (a:MapQ q) (b:Draw q t),8*
     (univ.filter (fun g:Blocks q t=>¬ p (g,a) b)).card≤ Fintype.card (Blocks q t)):
   8*(univ.filter (fun ω:Sample q t=>¬ p ω.1 ω.2)).card≤ Fintype.card (Sample q t):=by
 rw [card_filter,Fintype.sum_prod_type,sum_comm,mul_sum]
 have h₁ (b:Draw q t):8*(∑ a:Draw q t,if ¬ p a b then 1 else 0)≤
     Fintype.card (Draw q t):=by
   rw [Fintype.sum_prod_type,sum_comm,mul_sum]
   calc
     _≤ ∑ _a:MapQ q,Fintype.card (Blocks q t):=by
       apply sum_le_sum
       intro a _
       have hh:=h a b
       rw [card_filter] at hh
       exact hh
     _=Fintype.card (Draw q t):=by
       rw [sum_const_nat (fun _ _=>rfl),card_univ,Fintype.card_prod,Nat.mul_comm]
 calc
   _≤ ∑ _b:Draw q t,Fintype.card (Draw q t):=sum_le_sum (fun b _=>h₁ b)
   _=_:=by rw [sum_const_nat (fun _ _=>rfl),card_univ]; simp only [Sample,Fintype.card_prod]
lemma z282 (B:Block s d H) (h:s≤ q^9) (hq:3< q^9)
   (ps:List (Split t)) (ha:y44 q s d ps):
   rare (B.source h) ps .spoiledA∧rare (B.source h) ps .spoiledB:=by
 let p:=fun a b:Draw q t=>
   few (sheet (B.source h) a).family (sheet (B.source h) b).family ps
 have hh:=z281 p (B.z280 h hq ps ha)
 refine ⟨hh, ?_⟩
 change 8*(univ.filter fun ω:Sample q t=>¬ p ω.2 ω.1).card≤_
 rw [card_filter,Fintype.sum_prod_type,sum_comm]
 rw [card_filter,Fintype.sum_prod_type] at hh
 exact hh
end
end E8.Tern.Block
namespace E8.Tern.Block
open E8.Bgt E8.Cond E8.Spoil
open Finset
open scoped Classical
noncomputable section
variable {q t s d H:ℕ}
def y62 (q s d L:ℕ):=
 let m:=q^9
 (s*d*(y10 q*L*(L-1)*(m-2 - (s-2)*(L-2)))) /
   (m*(m-1)*(m-2)*2)
lemma one_hit (B:Block s d H) (h:s≤ q^9) (a:MapQ q) (b:Side q t)
   (R:Finset (Vert q)) (hin:Set.InjOn (fun x=>(a x).1) (R:Set (Vert q))):
   y62 q s d R.card≤
     tally ((B.catalog h a b).hit (fun x=>x∈ R)) (univ:Finset (Equiv.Perm (Lab q))).toList:=by
 let e:=Fin.castLEEmb h
 let U:=R.image fun x=>(a x).1
 have hc:U.card=R.card:=card_image_of_injOn hin
 have he:=B.z263 e U
 rw [hc,show Fintype.card (Lab q)=q^9 by simp [Lab]] at he
 rw [E8.Trial.z250]
 apply Nat.div_le_of_le_mul
 refine he.trans ?_
 rw [Nat.mul_assoc _ 2,Nat.mul_comm 2]
 apply Nat.mul_le_mul_left
 apply Nat.mul_le_mul_right
 apply card_le_card
 intro σ hσ
 let a':Draw q 1:=(fun _=>σ,a)
 exact mem_filter.mpr ⟨mem_univ _,B.z271 h a' (sheet (B.source h) a').family
   0 R hin hσ⟩
def under (B:Block s d H) (h:s≤ q^9) (a:MapQ q)
   (b:Draw q t) (L k:ℕ) (g:Blocks q t):Prop:=
 ∃ R:Finset (Vert q),R.card=L∧Set.InjOn (fun x=>(a x).1) (R:Set (Vert q))∧
   tally (((sheet (B.source h) (g,a)).family.frame (sheet (B.source h) b).family).hit
     (fun x=>x∈ R)) (List.finRange t)≤ k
lemma z283 (B:Block s d H) (h:s≤ q^9)
   (a:MapQ q) (b:Draw q t) (L k u v:ℕ) (hu:v≤ u) (hk:k≤ t):
   (univ.filter (B.under h a b L k)).card*(u^(t-k)*v^k)≤
     (q^10)^L*(y10 q*u - y62 q s d L*(u-v))^t:=by
 let Ω:=(univ:Finset (Equiv.Perm (Lab q))).toList
 let f:Blocks q t:=fun _=>Equiv.refl _
 let b':=(sheet (B.source h) b).family
 let F:=B.catalog h a b'
 let allSets:=(univ:Finset (Vert q)).powersetCard L
 let query:=allSets.filter fun R:Finset (Vert q)=>Set.InjOn (fun x=>(a x).1) (R:Set (Vert q))
 let sets:=query.toList.map (fun R=>fun x=>x∈ R)
 have hc: ∀ S∈ sets,y62 q s d L≤ tally (F.hit S) Ω:=by
   intro S hs
   obtain ⟨R,hr,rfl⟩:=List.mem_map.mp hs
   obtain ⟨hR,hin⟩:=mem_filter.mp (mem_toList.mp hr)
   rw [← (mem_powersetCard.mp hR).2]
   exact B.one_hit h a b' R hin
 have hm:=z225 F Ω (List.finRange t) (List.nodup_finRange _) f
   sets hu k _ (by simpa using hk) hc
 rw [List.length_finRange,show Ω.length=y10 q by simp [Ω,y10]] at hm
 have hs:sets.length≤(q^10)^L:=by
   rw [show sets.length=query.card by simp [sets]]
   refine (card_filter_le _ _).trans ?_
   simp only [allSets,card_powersetCard,card_univ,Vert,Fintype.card_fin]
   exact Nat.choose_le_pow _ _
 rw [← z276 f]
 refine Nat.le_trans ?_ (Nat.le_trans hm (Nat.mul_le_mul_right _ hs))
 apply Nat.mul_le_mul_right
 apply z102
 rintro g ⟨R,hr,hin,hk'⟩
 have hmR:R∈ query.toList:=
   mem_toList.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hr⟩,hin⟩)
 exact ⟨(fun x=>x∈ R),List.mem_map.mpr ⟨R,hmR,rfl⟩,hk'⟩
def y43 (q L:ℕ):= ⌊(L:ℝ)^2*rate q / 32⌋₊
def y57 (q s d t:ℕ):Prop:=
 ∀ L∈ lengths q, ∃ u v:ℕ,v≤ u∧0< v∧
   let k:=y43 q L
   k≤ t∧
   8*(size q+1)*((q^10)^L*(y10 q*u - y62 q s d L*(u-v))^t)
     ≤ y10 q^t*(u^(t-k)*v^k)
lemma z284 (B:Block s d H) (h:s≤ q^9)
   (ha:y57 q s d t) (a:MapQ q) (b:Draw q t):
   8*(univ.filter (fun g:Blocks q t=>
     ¬ many (sheet (B.source h) (g,a)).family (sheet (B.source h) b).family)).card≤
       Fintype.card (Blocks q t):=by
 let M:=size q+1
 let f:=fun L=>univ.filter (B.under h a b L (y43 q L))
 have hz:(lengths q).card≤ M:=
   (card_filter_le _ _).trans (Nat.le_of_eq (card_range _))
 have he: ∀ L∈ lengths q,(8*M)*(f L).card≤ y10 q^t:=by
   intro L hL
   obtain ⟨u,v,hu,hv,hk,ht⟩:=ha L hL
   have hu':=Nat.lt_of_lt_of_le hv hu
   have hb:=B.z283 h a b L (y43 q L) u v hu hk
   apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n:=t-y43 q L) hu')
     (Nat.pow_pos (n:=y43 q L) hv))
   rw [Nat.mul_assoc]
   exact (Nat.mul_le_mul_left (8*M) hb).trans ht
 have hall:=E8.Trial.z242 (univ.filter (fun g:Blocks q t=>
     ¬ many (sheet (B.source h) (g,a)).family (sheet (B.source h) b).family))
     (lengths q) f (8*M) (y10 q^t) (by
       intro g hg
       apply Classical.byContradiction
       intro hnone
       apply (mem_filter.mp hg).2
       intro R hr
       by_contra hn
       have hL:R.card∈ lengths q:=
         mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr.2.2.1),hr.2.1⟩
       exact hnone ⟨R.card,hL,mem_filter.mpr ⟨mem_univ _,R,rfl,hr.2.2.2.1,
         Nat.le_floor (le_of_lt (lt_of_not_ge hn))⟩⟩) he
 rw [show Fintype.card (Blocks q t)=y10 q^t by simp [Blocks,y10]]
 have hhh:=hall.trans (Nat.mul_le_mul_right _ hz)
 rw [Nat.mul_comm 8 M,Nat.mul_assoc] at hhh
 exact Nat.le_of_mul_le_mul_left hhh (Nat.succ_pos _)
lemma z285 (B:Block s d H) (h:s≤ q^9)
   (ps:List (Split t)) (ha:y57 q s d t):
   rare (B.source h) ps .hitsA∧rare (B.source h) ps .hitsB:=by
 let p:=fun a b:Draw q t=>
   many (sheet (B.source h) a).family (sheet (B.source h) b).family
 have hh:=z281 p (B.z284 h ha)
 refine ⟨hh, ?_⟩
 change 8*(univ.filter fun ω:Sample q t=>¬ p ω.2 ω.1).card≤_
 rw [card_filter,Fintype.sum_prod_type,sum_comm]
 rw [card_filter,Fintype.sum_prod_type] at hh
 exact hh
end
end E8.Tern.Block
end

-- HitAsymptotic
section
namespace E8.Tern.Block
open E8.Bgt Filter Real
open scoped Classical
noncomputable section
lemma z286 {N M K t k L U:ℕ} (hN:0< N) (hM:0< M) (hK:0< K)
   (ht:0< t) (hk:k≤ t)
   (hexp:Real.log (8*(M:ℝ))+(L:ℝ)*Real.log (N:ℝ)+(3/4:ℝ)*k
     ≤(U:ℝ)*t / (2*(K:ℝ))):
   8*M*(N^L*(2*K-U)^t)≤ K^t*2^(t-k):=by
 by_cases hu:U≤2*K
 · have hK':(0:ℝ)< K:=by exact_mod_cast hK
   have hu':(U:ℝ)≤2*K:=by exact_mod_cast hu
   have hN':(0:ℝ)< N:=by exact_mod_cast hN
   let x:=(U:ℝ)/(2*(K:ℝ))
   have hx:0≤1 - x:=by unfold x; apply sub_nonneg.mpr; rw [div_le_one]; exact hu'; positivity
   have hm:(1 - x)^t≤ exp (-(x*(t:ℝ))):=by
     calc
       _≤ exp (-x)^t:=pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp (-x)]) _
       _=_:=by rw [← Real.exp_nat_mul]; congr 1; ring
   have ht2:(2:ℝ)^k≤ exp ((3/4:ℝ)*(k:ℝ)):=by
     calc
       _=exp ((k:ℝ)*Real.log 2):=by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
       _≤_:=Real.exp_le_exp.mpr (by
         rw [mul_comm (k:ℝ)]
         exact mul_le_mul_of_nonneg_right
           (Real.log_two_lt_d9.le.trans (by norm_num)) (Nat.cast_nonneg _))
   have hw:(8*(M:ℝ))*((N:ℝ)^L*(2:ℝ)^k*(1-x)^t)≤1:=by
     calc
       _≤(8*M:ℝ)*((N:ℝ)^L*exp ((3/4:ℝ)*(k:ℝ))*exp (-(x*(t:ℝ)))):=by gcongr
       _=exp ((log (8*(M:ℝ))+(L:ℝ)*log (N:ℝ)+(3/4:ℝ)*k) - x*(t:ℝ)):=by
         rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_add,
           Real.exp_log (by positivity:0<8*(M:ℝ)),Real.exp_nat_mul,Real.exp_log hN']
         ring
       _≤_:=by
         rw [← Real.exp_zero,Real.exp_le_exp]
         unfold x
         have he:(U:ℝ) / (2*K)*t=(U:ℝ)*t/(2*K):=by ring
         linarith
   have he:(2*(K:ℝ)-(U:ℝ))^t=(K:ℝ)^t*2^(t-k)*2^k*(1-x)^t:=by
     rw [show 2*(K:ℝ)-(U:ℝ)=(K:ℝ)*2*(1-x) by
       unfold x
       field_simp]
     rw [mul_pow,mul_pow,mul_assoc ((K:ℝ)^t) (2^(t-k)) (2^k),
       ← pow_add,Nat.sub_add_cancel hk]
   have hr:8*(M:ℝ)*((N:ℝ)^L*(2*(K:ℝ)-(U:ℝ))^t)≤
       (K:ℝ)^t*2^(t-k):=by
     rw [he]
     calc
       _=((K:ℝ)^t*2^(t-k))*(8*(M:ℝ)*((N:ℝ)^L*(2:ℝ)^k*(1-x)^t)):=by ring
       _≤_:=mul_le_of_le_one_right (by positivity) hw
   exact_mod_cast hr
 · have he:2*K-U=0:=by omega
   rw [he,zero_pow ht.ne']
   omega
lemma z287 {m:ℕ} (hm:4≤ m):m^2≤ m.factorial:=by
 induction m,hm using Nat.le_induction with
 | base=>decide
 | succ n hn ih=>
   rw [Nat.factorial_succ]
   have h:n+1≤ n^2:=by nlinarith
   simpa only [pow_two] using (Nat.mul_le_mul_left (n+1) (h.trans ih))
lemma z288 {m K s d L:ℕ}
   (hm:4≤ m) (hK:m^2≤ K) (hs:1≤ s) (hd:1≤ d)
   (hL:4≤ L) (hsmall:8*s*L≤ m):
   let U:=(s*d*(K*L*(L-1)*(m-2 - (s-2)*(L-2)))) / (m*(m-1)*(m-2)*2)
   ((s:ℝ)*d*(L:ℝ)^2) / (8*(m:ℝ)^2)≤(U:ℝ)/(K:ℝ):=by
 dsimp only
 let num:=s*d*(K*L*(L-1)*(m-2 - (s-2)*(L-2)))
 let den:=m*(m-1)*(m-2)*2
 have hden:0< den:=by
   unfold den
   exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by decide)
 have hmpos:0< m:=by omega
 have hKpos:0< K:=(Nat.pow_pos hmpos).trans_le hK
 have hsub:(s-2)*(L-2)≤ s*L:=
   Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
 rw [Nat.mul_assoc] at hsmall
 have hres:3*(m-2)≤4*(m-2 - (s-2)*(L-2)):=by omega
 have hrR:(3/4:ℝ)*((m-2:ℕ):ℝ)≤((m-2-(s-2)*(L-2):ℕ):ℝ):=by
   have hr:(3:ℝ)*((m-2:ℕ):ℝ)≤(4:ℝ)*((m-2-(s-2)*(L-2):ℕ):ℝ):=by
     exact_mod_cast hres
   linarith
 have hL':(2/3:ℝ)*(L:ℝ)≤((L-1:ℕ):ℝ):=by
   rw [Nat.cast_sub (by omega)]
   have hh:(4:ℝ)≤ L:=by exact_mod_cast hL
   push_cast
   linarith
 let Q:ℝ:=((s:ℝ)*d*K*(L:ℝ)^2) / (4*(m:ℝ)^2)
 have hNum:
     (s:ℝ)*d*(K*L*((2/3:ℝ)*L)*((3/4:ℝ)*((m-2:ℕ):ℝ)))≤(num:ℝ):=by
   dsimp only [num]
   push_cast only [Nat.cast_mul]
   gcongr
 have hden':(den:ℝ)≤(m:ℝ)^2*((m-2:ℕ):ℝ)*2:=by
   dsimp only [den]
   push_cast only [Nat.cast_mul,Nat.cast_ofNat]
   have hw:((m-1:ℕ):ℝ)≤(m:ℝ):=by exact_mod_cast (Nat.sub_le m 1)
   rw [pow_two]
   gcongr
 have hQ:Q≤(num:ℝ)/(den:ℝ):=by
   apply (le_div_iff₀ (by exact_mod_cast hden)).mpr
   calc
     _≤ Q*((m:ℝ)^2*((m-2:ℕ):ℝ)*2):=mul_le_mul_of_nonneg_left hden' (by dsimp only [Q]; positivity)
     _=_:=by
       dsimp only [Q]
       field_simp
     _≤_:=hNum
 have hround:=Nat.lt_mul_div_succ num hden
 have hCast:(num:ℝ)<(den:ℝ)*(((num/den:ℕ):ℝ)+1):=by exact_mod_cast hround
 have hfloor:Q<((num/den:ℕ):ℝ)+1:=
   hQ.trans_lt ((div_lt_iff₀ (by exact_mod_cast hden)).mpr
     (by simpa only [mul_comm] using hCast))
 have hbig:2≤ Q:=by
   have hs':(1:ℝ)≤ s:=by exact_mod_cast hs
   have hd':(1:ℝ)≤ d:=by exact_mod_cast hd
   have hL':(4:ℝ)≤ L:=by exact_mod_cast hL
   have hK':(m:ℝ)^2≤ K:=by exact_mod_cast hK
   dsimp only [Q]
   apply (le_div_iff₀ (by positivity)).mpr
   calc
     _≤1*1*((m:ℝ)^2)*(4:ℝ)^2:=by nlinarith [sq_nonneg (m:ℝ)]
     _≤_:=by gcongr
 apply (le_div_iff₀ (by exact_mod_cast hKpos)).mpr
 change (((s:ℝ)*d*(L:ℝ)^2) / (8*(m:ℝ)^2))*K≤((num/den:ℕ):ℝ)
 rw [show (((s:ℝ)*d*(L:ℝ)^2) / (8*(m:ℝ)^2))*K=Q/2 by dsimp only [Q]; ring]
 linarith
lemma z289 {q:ℕ} (hm:4≤ q^9):(q^9)^2≤ y10 q:=by
 unfold y10
 rw [Fintype.card_perm,show Fintype.card (Lab q)=q^9 by simp [Lab]]
 exact z287 hm
lemma z290 {q s d:ℕ} (hq:0< q) (hd:1≤ d) (hds:d≤ s)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ))
   (hN:24≤ ordR q) (hm:4≤ q^9)
   (hsize:(size q:ℝ)≤2*ordR q)
   (hsmall: ∀ L∈ lengths q,8*s*L≤ q^9)
   (hlen: ∀ L∈ lengths q,4≤ L)
   (hlp: ∀ L∈ lengths q,256*Real.log (ordR q)≤(L:ℝ)*rate q):
   y57 q s d (nBlk q s d):=by
 intro L hL
 let t:=nBlk q s d
 let U:=y62 q s d L
 let K:=y10 q
 let k:=y43 q L
 let W:=(L:ℝ)^2*rate q
 let N:=ordR q
 let m:=((q^9:ℕ):ℝ)
 let M:=size q+1
 have hp:0< rate q:=Real.rpow_pos_of_pos (by linarith [hN]) _
 have hmpos:0< m:=by dsimp only [m]; exact_mod_cast (show 0< q^9 by omega)
 have hKpos:0< K:=(Nat.pow_pos (show 0< q^9 by omega)).trans_le (z289 hm)
 have hK':(0:ℝ)< K:=by exact_mod_cast hKpos
 have htlo:injM q s d / 2≤(t:ℝ):=
   z173 ((show 2≤ ordR q by linarith).trans (z169 hq hd hds hs))
 have htpos:0< t:=by
   have H:=(show 0< ordR q / 2 by linarith).trans_le
     ((div_le_div_of_nonneg_right (z169 hq hd hds hs) (by norm_num)).trans htlo)
   exact_mod_cast H
 have hspos:0< s:=hd.trans hds
 have hsd0:0<(s:ℝ)*d:=by positivity
 have hr:((s:ℝ)*d*(L:ℝ)^2)/(8*m^2)≤(U:ℝ)/(K:ℝ):=
   z288 hm (z289 hm) (hd.trans hds) hd (hlen L hL) (hsmall L hL)
 have hμ:W/16≤(U:ℝ)*(t:ℝ)/(K:ℝ):=by
   calc
     _=(((s:ℝ)*d*(L:ℝ)^2)/(8*m^2))*(injM q s d / 2):=by
       dsimp only [W,injM,m]
       field_simp
       ring
     _≤((U:ℝ)/(K:ℝ))*(t:ℝ):=
       mul_le_mul hr htlo (by dsimp only [injM]; positivity) (by positivity)
     _=_:=by ring
 have hW:W≤ injM q s d:=by
   unfold injM
   apply (le_div_iff₀ hsd0).mpr
   have hSm:(s:ℝ)*(L:ℝ)≤ m:=by
     have hh:(8:ℝ)*(s:ℝ)*(L:ℝ)≤ m:=by dsimp only [m]; exact_mod_cast hsmall L hL
     nlinarith
   have hD:(d:ℝ)≤ s:=by exact_mod_cast hds
   have hDs:(s:ℝ)*d*(L:ℝ)^2≤ m^2:=by
     calc
       _≤((s:ℝ)*s)*(L:ℝ)^2:=by gcongr
       _=((s:ℝ)*(L:ℝ))^2:=by ring
       _≤_:=pow_le_pow_left₀ (by positivity) hSm _
   dsimp only [W]
   calc
     _=((s:ℝ)*d*(L:ℝ)^2)*rate q:=by ring
     _≤_:=mul_le_mul_of_nonneg_right hDs hp.le
 have hkreal:(k:ℝ)≤ W/32:=Nat.floor_le (by positivity)
 have hkt':(k:ℝ)≤(t:ℝ):=by
   nlinarith [hW,htlo,hkreal,show 0≤ W by positivity]
 have hkt:k≤ t:=by exact_mod_cast hkt'
 have hlogpos:0≤ log N:=Real.log_nonneg (by dsimp only [N]; linarith)
 have hlogM:log (8*(M:ℝ))≤2*log N:=by
   rw [← show log (N^2)=2*log N by simpa only [Nat.cast_ofNat] using (Real.log_pow N 2)]
   apply Real.log_le_log (by positivity)
   dsimp only [M,N]
   push_cast
   nlinarith [mul_nonneg (sub_nonneg.mpr hN) (show 0≤ ordR q by linarith)]
 have hLogL:2*(L:ℝ)*log N≤ W/128:=by
   have h:=mul_le_mul_of_nonneg_left (hlp L hL) (show 0≤(L:ℝ) by positivity)
   dsimp only [W,N]
   nlinarith
 have hL4:(4:ℝ)≤ L:=by exact_mod_cast hlen L hL
 have hc:log (8*(M:ℝ))+(L:ℝ)*log N≤ W/128:=by
   nlinarith [mul_nonneg (sub_nonneg.mpr (show (2:ℝ)≤ L by linarith)) hlogpos]
 refine ⟨2,1,by decide,by decide,hkt,?_⟩
 have hn:0< q^10:=Nat.pow_pos hq
 have hh:log (8*(M:ℝ))+(L:ℝ)*log (q^10:ℕ)+(3/4:ℝ)*k
   ≤(U:ℝ)*t/(2*(K:ℝ)):=by
   change log (8*(M:ℝ))+(L:ℝ)*log N+(3/4:ℝ)*k≤_
   have he:(U:ℝ)*t/(2*(K:ℝ))=((U:ℝ)*t/K)/2:=by ring
   rw [he]
   linarith
 change 8*M*((q^10)^L*(K*2-U*(2-1))^t)≤ K^t*(2^(t-k)*1^k)
 simpa only [Nat.mul_comm 2 K,Nat.reduceSub,one_pow,mul_one] using
   (z286 (N:=q^10) (M:=M) (K:=K) (U:=U) (t:=t) (k:=k) (L:=L)
     hn (Nat.succ_pos _) hKpos htpos hkt hh)
lemma z291 {q:ℕ} (hq:0< q):
   (size q:ℝ)≤2*ordR q^(1/2:ℝ):=by
 have hn:=z161 hq
 have ht:target q≤ ordR q^(1/2:ℝ):=
   Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
 have hc:(size q:ℝ)< target q+1:=Nat.ceil_lt_add_one
   (Real.rpow_nonneg (zero_le_one.trans hn) _)
 have ho:1≤ ordR q^(1/2:ℝ):=Real.one_le_rpow hn (by norm_num)
 linarith
lemma z292:
   ∀ᶠ q:ℕ in atTop, ∀ s d:ℕ,1≤ d→ d≤ s→
     (s:ℝ)≤ ordR q^(1/10000:ℝ)→
     y57 q s d (nBlk q s d):=by
 have hhq: ∀ᶠ q:ℕ in atTop,4≤ q:=eventually_ge_atTop 4
 have hhN: ∀ᶠ q:ℕ in atTop,24< ordR q:=z167 24
 have hhlog: ∀ᶠ q:ℕ in atTop,1< Real.log (ordR q):=
   (Real.tendsto_log_atTop.comp z166).eventually (eventually_gt_atTop 1)
 have hhc₀:=Asymp.z160 (a:=5001/10000) (b:=9/10)
   (k:=0) (C:=16) (by norm_num) (by norm_num)
 have hnat:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 have hhc:=hnat.eventually hhc₀
 have hhl:=z176 256 1 (by norm_num)
 filter_upwards [hhq,hhN,hhlog,hhc,hhl] with q Hq HN Hlog Hcost Hlen
 intro s d hd hds hs
 have hq:0< q:=by omega
 have hn:=z161 hq
 have hn':=zero_lt_one.trans_le hn
 have hsize:=z291 hq
 have hsize':(size q:ℝ)≤2*ordR q:=by
   refine hsize.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num:(0:ℝ)≤2))
   calc
     _≤ ordR q^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
     _=_:=Real.rpow_one _
 have hlogL: ∀ L∈ lengths q,256*Real.log (ordR q)≤(L:ℝ)*rate q:=by
   intro L hL
   simpa only [Real.rpow_one] using Hlen L hL
 have hlen: ∀ L∈ lengths q,4≤ L:=by
   intro L hL
   have hu:rate q≤1:=Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
   have h:=(hlogL L hL).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
   have hh:(4:ℝ)≤ L:=by linarith
   exact_mod_cast hh
 have hcost:16*ordR q^(5001/10000:ℝ)≤ ordR q^(9/10:ℝ):=by
   simpa only [Real.rpow_zero,mul_one,ordR] using Hcost
 have hsmall: ∀ L∈ lengths q,8*s*L≤ q^9:=by
   intro L hL
   have hL':=(show (L:ℝ)≤ size q by exact_mod_cast z174 hL).trans hsize
   have H:(8:ℝ)*(s:ℝ)*L≤((q^9:ℕ):ℝ):=by
     calc
       _≤8*(ordR q^(1/10000:ℝ))*(2*(ordR q^(1/2:ℝ))):=by gcongr
       _=16*ordR q^(5001/10000:ℝ):=by
         rw [show (5001/10000:ℝ)=1/10000+1/2 by norm_num,Real.rpow_add hn']
         ring
       _≤_:=hcost.trans_eq (z162 q).symm
   exact_mod_cast H
 exact z290 hq hd hds hs HN.le
   (Hq.trans (Nat.le_self_pow (by decide:9≠0) q)) hsize' hsmall hlen hlogL
lemma z293:
   ∀ᶠ q:ℕ in atTop, ∀ {s d H:ℕ} (B:Block s d H) (h:s≤ q^9),
     1≤ d→ d≤ s→(s:ℝ)≤ ordR q^(1/10000:ℝ)→
     ∀ ps:List (Split (nBlk q s d)),
       rare (B.source h) ps .hitsA∧rare (B.source h) ps .hitsB:=
 z292.mono fun _ h=>by
   intro s d H B hfit hd hds hs ps
   exact z285 B hfit ps (h s d hd hds hs)
end
end E8.Tern.Block
end

-- SpoilArithmetic
section
namespace E8.Tern.Block
open Filter E8.Bgt E8.Cond
open scoped Classical
noncomputable section
lemma z294 {A N K H t l w L k:ℕ}
   (hA:A≤ N^8) (hN:1< N) (hK:0< K) (hL:0< L)
   (ht:w+l=t)
   (hsets:36*(L:ℝ)*Real.log (N:ℝ)≤ k)
   (hmean:4*(t:ℝ)*(H:ℝ)≤(K:ℝ)*k):
   A*(K^w*(N^L*(K+H)^l))≤ K^t*2^k:=by
 have hn:1<(N:ℝ):=by exact_mod_cast hN
 have hnp:0<(N:ℝ):=lt_trans zero_lt_one hn
 have hkp:0<(K:ℝ):=by exact_mod_cast hK
 have hln:0≤ Real.log (N:ℝ):=Real.log_nonneg hn.le
 have hull:1≤(L:ℝ):=by exact_mod_cast hL
 have he:(A:ℝ)*(N:ℝ)^L≤ Real.exp ((k:ℝ) / 4):=by
   calc
     _≤(N:ℝ)^8*(N:ℝ)^L:=
       mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
     _=Real.exp (↑(8+L)*Real.log (N:ℝ)):=by
       rw [← pow_add,Real.exp_nat_mul,Real.exp_log hnp]
     _≤_:=by
       apply Real.exp_le_exp.mpr
       push_cast
       have haux:=mul_le_mul_of_nonneg_right
         (show (8:ℝ)+L≤9*L by linarith) hln
       linarith
 have hm:((K:ℝ)+H)^l≤(K:ℝ)^l*Real.exp ((k:ℝ) / 4):=by
   have hh:(K:ℝ)+(H:ℝ)≤ K*Real.exp ((H:ℝ) / K):=by
     have hh':=mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((H:ℝ) / K)) hkp.le
     rwa [mul_add,mul_div_cancel₀ _ hkp.ne',mul_one,add_comm] at hh'
   calc
     _≤((K:ℝ)*Real.exp ((H:ℝ) / K))^l:=
       pow_le_pow_left₀ (by positivity) hh l
     _=(K:ℝ)^l*Real.exp (↑l*((H:ℝ) / K)):=by rw [mul_pow,Real.exp_nat_mul]
     _≤_:=by
       apply mul_le_mul_of_nonneg_left _ (by positivity)
       apply Real.exp_le_exp.mpr
       rw [← mul_div_assoc]
       apply (div_le_div_iff₀ hkp (by norm_num:(0:ℝ)<4)).mpr
       have hlt:(l:ℝ)≤ t:=by exact_mod_cast (show l≤ t by omega)
       have haux:=mul_le_mul_of_nonneg_right hlt (Nat.cast_nonneg H:(0:ℝ)≤ H)
       linarith
 have hbase:Real.exp ((k:ℝ)/4)*Real.exp ((k:ℝ)/4)≤(2:ℝ)^k:=by
   rw [← Real.exp_add, ← Real.exp_log (by norm_num:(0:ℝ)<2), ← Real.exp_nat_mul]
   apply Real.exp_le_exp.mpr
   have hh:=mul_le_mul_of_nonneg_left (show 1/2≤ Real.log 2 by
     linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg k:(0:ℝ)≤ k)
   linarith
 have hr:(A:ℝ)*((K:ℝ)^w*((N:ℝ)^L*((K:ℝ)+H)^l))≤
     (K:ℝ)^t*2^k:=by
   calc
     _=(K:ℝ)^w*(((A:ℝ)*(N:ℝ)^L)*((K:ℝ)+H)^l):=by ring
     _≤(K:ℝ)^w*(Real.exp ((k:ℝ)/4)*
         ((K:ℝ)^l*Real.exp ((k:ℝ)/4))):=
       mul_le_mul_of_nonneg_left (mul_le_mul he hm (by positivity) (by positivity)) (by positivity)
     _=(K:ℝ)^t*(Real.exp ((k:ℝ)/4)*Real.exp ((k:ℝ)/4)):=by
       rw [← ht,pow_add]
       ring
     _≤_:=mul_le_mul_of_nonneg_left hbase (by positivity)
 exact_mod_cast hr
lemma z295 {m K s d c z q L M:ℕ} {G:ℝ} (hm:6≤ m)
   (hG:0≤ G) (hM:(M:ℝ)≤2*(L:ℝ)^2*G)
   (he:(s:ℝ)^2*((c:ℝ)+c*c)+s*(((z:ℝ)+z)*q)≤4*(m:ℝ)*G):
   (m:ℝ)^2*(↑(((M*(s*d))*((m-3)*(4*K))+
     (L*L*(s*d))*((s^2*(c+c*c)+s*((z+z)*q))*(4*K))) /
       (m^2*(m-3)):ℕ):ℝ)≤
     48*(K:ℝ)*s*d*(L:ℝ)^2*G:=by
 let T:=(M*(s*d))*((m-3)*(4*K))+
     (L*L*(s*d))*((s^2*(c+c*c)+s*((z+z)*q))*(4*K))
 have hpos:(0:ℝ)<((m-3:ℕ):ℝ):=by exact_mod_cast (show 0< m-3 by omega)
 have hc:(m:ℝ)≤2*((m-3:ℕ):ℝ):=by exact_mod_cast (show m≤2*(m-3) by omega)
 have hd:(↑(T / (m^2*(m-3)):ℕ):ℝ)*((m:ℝ)^2*((m-3:ℕ):ℝ))≤(T:ℝ):=by
   exact_mod_cast Nat.div_mul_le_self T (m^2*(m-3))
 have he':(s:ℝ)^2*((c:ℝ)+c*c)+s*(((z:ℝ)+z)*q)≤
     4*(2*((m-3:ℕ):ℝ))*G:=
   he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hG)
 apply le_of_mul_le_mul_right _ hpos
 calc
   _=(↑(T / (m^2*(m-3)):ℕ):ℝ)*((m:ℝ)^2*((m-3:ℕ):ℝ)):=by
     unfold T
     ring
   _≤(T:ℝ):=hd
   _≤(2*(L:ℝ)^2*G*((s:ℝ)*d))*(((m-3:ℕ):ℝ)*(4*K))+
         ((L:ℝ)*L*((s:ℝ)*d))*((4*(2*((m-3:ℕ):ℝ))*G)*(4*K)):=by
     unfold T
     simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
     exact add_le_add
       (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity))
       (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he' (by positivity)) (by positivity))
   _≤_:=by
     have hh:0≤(K:ℝ)*s*d*(L:ℝ)^2*G*((m-3:ℕ):ℝ):=by positivity
     linarith
lemma z296 {q s:ℕ} (hq:0< q)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ)):
   (s:ℝ)^2*((rowCap q:ℝ)+(rowCap q:ℝ)*rowCap q)+
     s*(((tipCap q:ℝ)+tipCap q)*q)≤
     4*((q^9:ℕ):ℝ)*ordR q^(-1 / 10^14:ℝ):=by
 let N:=ordR q
 have hn:1≤ N:=z161 hq
 have hp:0< N:=zero_lt_one.trans_le hn
 let S:=N^(1 / 10000:ℝ)
 let C:=N^(401 / 1000:ℝ)
 let T:=N^(2/5 - 2/10^11:ℝ)
 let G:=N^(-1 / 10^14:ℝ)
 let m:=((q^9:ℕ):ℝ)
 have hc:(rowCap q:ℝ)≤ C:=Nat.floor_le (Real.rpow_nonneg hp.le _)
 have ht:(tipCap q:ℝ)≤ T:=Nat.floor_le (Real.rpow_nonneg hp.le _)
 have he:1≤ C:=Real.one_le_rpow hn (by norm_num)
 have hcp:0≤ C:=zero_le_one.trans he
 have ht':0≤ T:=Real.rpow_nonneg hp.le _
 have hs':0≤ S:=Real.rpow_nonneg hp.le _
 have h₁:S*S*(C*C)≤ m*G:=by
   unfold m S C G N
   rw [z162, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp,
     ← Real.rpow_add hp]
   exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
 have h₂:S*T*(q:ℝ)≤ m*G:=by
   unfold m S T G N
   rw [z162,z163, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_add hp]
   exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
 have hr:(rowCap q:ℝ)+(rowCap q:ℝ)*rowCap q≤ C*C+C*C:=
   add_le_add (hc.trans (le_mul_of_one_le_right hcp he)) (mul_le_mul hc hc (by positivity) hcp)
 have h₃:(s:ℝ)^2*((rowCap q:ℝ)+(rowCap q:ℝ)*rowCap q)≤2*(m*G):=by
   calc
     _≤ S^2*(C*C+C*C):=
       mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2) hr (by positivity) (sq_nonneg _)
     _=2*(S*S*(C*C)):=by ring
     _≤_:=mul_le_mul_of_nonneg_left h₁ (by norm_num)
 have h₄:(s:ℝ)*(((tipCap q:ℝ)+tipCap q)*q)≤2*(m*G):=by
   calc
     _≤ S*((T+T)*(q:ℝ)):=
       mul_le_mul hs (mul_le_mul_of_nonneg_right (add_le_add ht ht) (by positivity))
         (by positivity) hs'
     _=2*(S*T*(q:ℝ)):=by ring
     _≤_:=mul_le_mul_of_nonneg_left h₂ (by norm_num)
 refine (add_le_add h₃ h₄).trans ?_
 change 2*(m*G)+2*(m*G)≤4*m*G
 exact le_of_eq (by ring)
lemma z297 {q s:ℕ} (d L:ℕ) (hq:6≤ q^9)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ)):
   ((q^9:ℕ):ℝ)^2*(y96 q s d L:ℝ)≤
   48*(y10 q:ℝ)*s*d*(L:ℝ)^2*ordR q^(-1/10^14:ℝ):=by
 have hqp:0< q:=by
   by_contra hn
   have hz:q=0:=by omega
   simp [hz] at hq
 have hG:=Real.rpow_nonneg (zero_le_one.trans (z161 hqp)) (-1/10^14:ℝ)
 have hM:(y136 q L:ℝ)≤2*(L:ℝ)^2*ordR q^(-1/10^14:ℝ):=
   Nat.floor_le (by positivity)
 exact z295 (K:=y10 q) (d:=d) hq hG hM (z296 hqp hs)
lemma z298 {q s:ℕ} (d L:ℕ) (hq:6≤ q^9)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ))
   (hlog:0< Real.log (ordR q))
   (hslack:192*logsq q*ordR q^(-1 / 10^14:ℝ)≤1):
   4*(nBlk q s d:ℝ)*(y96 q s d L:ℝ)≤
     (y10 q:ℝ)*(spLim q L:ℝ):=by
 let m:=((q^9:ℕ):ℝ)
 let K:=(y10 q:ℝ)
 let H:=(y96 q s d L:ℝ)
 let t:=(nBlk q s d:ℝ)
 let G:=ordR q^(-1 / 10^14:ℝ)
 have hm:0< m:=Nat.cast_pos.mpr (show 0< q^9 by omega)
 have hK:0≤ K:=Nat.cast_nonneg _
 have ht:0≤ t:=Nat.cast_nonneg _
 have hg:0≤ G:=Real.rpow_nonneg (by unfold ordR; positivity) _
 have hr:0≤ rate q:=by unfold rate ordR; positivity
 have hc:4*t*H≤192*K*(L:ℝ)^2*rate q*G:=by
   apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
   calc
     _=4*t*(m^2*H):=by ring
     _≤4*t*(48*K*(s:ℝ)*d*(L:ℝ)^2*G):=
       mul_le_mul_of_nonneg_left (z297 d L hq hs) (by positivity)
     _=(192*K*(L:ℝ)^2*G)*(t*s*d):=by ring
     _≤(192*K*(L:ℝ)^2*G)*(m^2*rate q):=
       mul_le_mul_of_nonneg_left (z172 q s d) (by positivity)
     _=_:=by ring
 have hp:0< logsq q:=sq_pos_of_pos hlog
 have hth:(L:ℝ)^2*rate q / logsq q≤(spLim q L:ℝ):=by
   unfold spLim
   rw [Nat.cast_add,Nat.cast_one]
   exact (Nat.lt_floor_add_one _).le
 refine hc.trans ?_
 calc
   _=K*((L:ℝ)^2*rate q*(192*G)):=by ring
   _≤ K*((L:ℝ)^2*rate q / logsq q):=by
     apply mul_le_mul_of_nonneg_left _ hK
     apply (le_div_iff₀ hp).mpr
     calc
       _=(L:ℝ)^2*rate q*(192*logsq q*G):=by ring
       _≤_:=mul_le_of_le_one_right (by positivity) hslack
   _≤_:=mul_le_mul_of_nonneg_left hth hK
lemma z299:
   ∀ᶠ q:ℕ in atTop,192*logsq q*ordR q^(-1 / 10^14:ℝ)≤1:=by
 have hh:=Asymp.z160 (a:= -1/10^14) (b:=0)
   (k:=(2:ℕ)) (C:=192) (by norm_num) (by norm_num)
 have hnat:Tendsto (fun q:ℕ=>q^10) atTop atTop:=tendsto_pow_atTop (by decide)
 filter_upwards [hnat.eventually hh] with q hq
 rw [Real.rpow_zero,Real.rpow_natCast] at hq
 exact hq
lemma z300 {q L:ℕ}
   (hlog:0< Real.log (ordR q))
   (hp:64*Real.log (ordR q)^3≤(L:ℝ)*rate q):
   36*(L:ℝ)*Real.log (ordR q)≤(spLim q L:ℝ):=by
 have hth:(L:ℝ)^2*rate q / logsq q≤(spLim q L:ℝ):=by
   unfold spLim
   rw [Nat.cast_add,Nat.cast_one]
   exact (Nat.lt_floor_add_one _).le
 refine le_trans ?_ hth
 apply (le_div_iff₀ (sq_pos_of_pos hlog)).mpr
 have hh:=mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg L:(0:ℝ)≤ L)
 have hx:0≤(L:ℝ)*Real.log (ordR q)^3:=by positivity
 linarith
lemma z301 {N k t:ℕ} (hn:4≤ N) (hk:k≤ N) (ht:t≤ N^2):
   8*(16*(t.log2+1)*(k+1))≤ N^8:=by
 have hn₂:1≤ N^2:=Nat.one_le_pow 2 N (by omega)
 have hc:512≤ N^5:=Nat.le_trans (show 512≤(4:ℕ)^5 by decide)
   (Nat.pow_le_pow_left hn 5)
 have hl:=(Nat.log2_le_self t).trans ht
 calc
   _≤8*(16*(2*N^2)*(2*N)):=
     Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
   _=512*N^3:=by ring
   _≤ N^5*N^3:=Nat.mul_le_mul_right _ hc
   _=N^8:=(Nat.pow_add N 5 3).symm
lemma z302 {q s d:ℕ} (hq:6≤ q)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ)) (hs₀:0< s) (hd₀:0< d)
   (hslack:192*logsq q*ordR q^(-1 / 10^14:ℝ)≤1)
   (hlp: ∀ L∈ lengths q,64*Real.log (ordR q)^3≤(L:ℝ)*rate q)
   (ps:List (Split (nBlk q s d))) (hps:ps.length=16*((nBlk q s d).log2+1)):
   y44 q s d ps:=by
 have hn:=hq.trans (Nat.le_self_pow (by decide:10≠0) q)
 have hm:=hq.trans (Nat.le_self_pow (by decide:9≠0) q)
 have hn':1< ordR q:=by
   unfold ordR
   exact_mod_cast (show 1< q^10 by omega)
 have hlog:=Real.log_pos hn'
 have hk:size q≤ q^10:=by
   apply Nat.ceil_le.mpr
   exact (Real.rpow_le_rpow_of_exponent_le hn'.le
     (show 1/2 - 5 / 10^14≤(1:ℝ) by norm_num)).trans (le_of_eq (Real.rpow_one _))
 have hA:8*(ps.length*(size q+1))≤(q^10)^8:=by
   rw [hps]
   exact z301 (by omega) hk (z171 (by omega) hs₀ hd₀)
 intro Q _ L hL
 have hp:=hlp L hL
 have hl:0< L:=by
   by_contra hl'
   have hz:L=0:=by omega
   rw [hz,Nat.cast_zero,zero_mul] at hp
   exact (not_le_of_gt (by positivity)) hp
 have hlen:=(z218 (List.finRange (nBlk q s d)) Q).length_eq
 rw [List.length_append,List.length_finRange] at hlen
 have hK:0< y10 q:=Fintype.card_pos
 refine ⟨2,1,by decide,by decide,?_⟩
 simp only [show (2:ℕ) - 1=1 from rfl,Nat.mul_one,one_pow]
 exact z294 hA (by omega) hK hl hlen (z300 hlog hp) (z298 d L hm hs hlog hslack)
lemma z303:
   ∀ᶠ q:ℕ in atTop, ∀ s d:ℕ,0< s→0< d→
     (s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     ∀ ps:List (Split (nBlk q s d)),
       ps.length=16*((nBlk q s d).log2+1)→ y44 q s d ps:=by
 have hl:=z176 64 (↑(3:ℕ)) (by norm_num)
 filter_upwards [eventually_ge_atTop (6:ℕ),z299,hl] with q hq hsl hp s d hs hd hS ps hps
 simp only [Real.rpow_natCast] at hp
 exact z302 hq hS hs hd hsl hp ps hps
lemma z304:
   ∀ᶠ q:ℕ in atTop, ∀ s d H:ℕ, ∀ B:Block s d H,0< s→0< d→
     (s:ℝ)≤ ordR q^(1 / 10000:ℝ)→ ∀ h:s≤ q^9,
     ∀ ps:List (Split (nBlk q s d)),
       ps.length=16*((nBlk q s d).log2+1)→
       rare (B.source h) ps .spoiledA∧rare (B.source h) ps .spoiledB:=by
 filter_upwards [eventually_ge_atTop (6:ℕ),z303] with
   q hq ha s d H B hs hd hS h ps hps
 have hm:=hq.trans (Nat.le_self_pow (by decide:9≠0) q)
 exact B.z282 h (by omega) ps (ha s d hs hd hS ps hps)
end
end E8.Tern.Block
end

-- Order
section
namespace E8
lemma y133 (n:Nat):
   ∃ q:Nat,n≤ q^10∧q^10≤1024*n:=by
 induction n with
 | zero=>exact ⟨0,by decide,by decide⟩
 | succ n ih=>
   obtain ⟨q,hq,hu⟩:=ih
   by_cases h:n+1≤ q^10
   · exact ⟨q,h,Nat.le_trans hu (Nat.mul_le_mul_left 1024 (Nat.le_succ n))⟩
   have e:q^10=n:=by omega
   refine ⟨q+1, ?_, ?_⟩
   · rw [← e]
     exact Nat.pow_lt_pow_left (Nat.lt_succ_self q) (by decide)
   · by_cases eq:q=0
     · subst q
       rw [Nat.zero_add,Nat.one_pow]
       omega
     · calc
         (q+1)^10≤(2*q)^10:=Nat.pow_le_pow_left (by omega) _
         _=1024*n:=by rw [Nat.mul_pow,e]
         _≤1024*(n+1):=Nat.mul_le_mul_left 1024 (Nat.le_succ n)
lemma y108 {n q₀:Nat} (h:q₀^10≤ n):
   ∃ q:Nat,q₀≤ q∧n≤ q^10∧q^10≤1024*n:=by
 obtain ⟨q,hn,hq⟩:=y133 n
 refine ⟨q,Nat.le_of_not_gt (fun hl=>?_),hn,hq⟩
 exact Nat.not_lt_of_ge (Nat.le_trans h hn) (Nat.pow_lt_pow_left hl (by decide))
end E8
end

-- Bridge
section
open Filter Asymptotics Erdos813
namespace E8
lemma y95 {n m:ℕ} (f:Fin n ↪ Fin m)
   {G:SimpleGraph (Fin m)} (hG:EverySevenHasTriangle G):
   EverySevenHasTriangle (G.comap f):=by
 intro s hs
 obtain ⟨t,hts,ht⟩:=hG (s.map f) (by simpa using hs)
 obtain ⟨u,hus,rfl⟩:=Finset.subset_map_iff.mp hts
 refine ⟨u,hus, ?_,by simpa using ht.card_eq⟩
 intro x hx y hy hxy
 exact ht.isClique (Finset.mem_map_of_mem f hx) (Finset.mem_map_of_mem f hy)
   (f.injective.ne hxy)
lemma y99 {n m:ℕ} (f:Fin n ↪ Fin m)
   (G:SimpleGraph (Fin m)):
   (G.comap f).cliqueNum≤ G.cliqueNum:=by
 obtain ⟨s,hs⟩:=(G.comap f).exists_isNClique_cliqueNum
 have hc:G.IsClique (s.map f:Finset (Fin m)):=by
   intro x hx y hy hxy
   obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp hx
   obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hy
   exact hs.isClique hu hv (fun he=>hxy (congrArg f he))
 calc
   (G.comap f).cliqueNum=s.card:=hs.card_eq.symm
   _=(s.map f).card:=(Finset.card_map f).symm
   _≤ G.cliqueNum:=hc.card_le_cliqueNum
lemma y83 {n:ℕ} (G:SimpleGraph (Fin n))
   (hG:EverySevenHasTriangle G):h n≤ G.cliqueNum:=by
 unfold Erdos813.h
 exact Nat.sInf_le (show G.cliqueNum∈
   {k:ℕ | ∃ H:SimpleGraph (Fin n),EverySevenHasTriangle H∧H.cliqueNum=k}
   from ⟨G,hG,rfl⟩)
lemma y145:Monotone Erdos813.h:=by
 intro n m hnm
 let W:={k:ℕ | ∃ G:SimpleGraph (Fin m),EverySevenHasTriangle G∧G.cliqueNum=k}
 have hw:W.Nonempty:=⟨_, ⊤,everySevenHasTriangle_top m,rfl⟩
 obtain ⟨G,hG,e⟩:=Nat.sInf_mem hw
 change h n≤ sInf W
 rw [← e]
 exact (y83 _ (y95 (Fin.castLEEmb hnm) hG)).trans
   (y99 _ _)
lemma y53 {n:ℕ} {G:SimpleGraph (Fin n)}
   {T:Fin n→ Fin n→ Prop} (good:Graph.Good G.Adj T):
   EverySevenHasTriangle Gᶜ:=by
 intro s hs
 let f:=s.orderEmbOfFin hs
 obtain ⟨i,j,k,hij,hik,hjk,ij,ik,jk⟩:=Graph.seven good f
 refine ⟨{f i,f j,f k}, ?_,SimpleGraph.is3Clique_triple_iff.mpr ?_⟩
 · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
   exact ⟨s.orderEmbOfFin_mem hs i,s.orderEmbOfFin_mem hs j,s.orderEmbOfFin_mem hs k⟩
 · exact ⟨(G.compl_adj _ _).mpr ⟨f.injective.ne hij,ij⟩,
     (G.compl_adj _ _).mpr ⟨f.injective.ne hik,ik⟩,
     (G.compl_adj _ _).mpr ⟨f.injective.ne hjk,jk⟩⟩
lemma y84 {n:ℕ} {G:SimpleGraph (Fin n)}
   {T:Fin n→ Fin n→ Prop} (good:Graph.Good G.Adj T):h n≤ G.indepNum:=by
 simpa only [SimpleGraph.cliqueNum_compl] using
   y83 Gᶜ (y53 good)
lemma y110 {n:ℕ} (G:SimpleGraph (Fin n)) (x:ℝ)
   (hits: ∀ s:Finset (Fin n),s.card= ⌈x⌉₊ → ∃ i∈ s, ∃ j∈ s,G.Adj i j):
   (G.indepNum:ℝ)< x:=by
 apply Nat.lt_ceil.mp
 by_contra! hle
 obtain ⟨s,hs⟩:=G.exists_isNIndepSet_indepNum
 obtain ⟨u,hus,hu⟩:=Finset.exists_subset_card_eq
   (show ⌈x⌉₊ ≤ s.card by rw [hs.card_eq]; exact hle)
 obtain ⟨i,hi,j,hj,hij⟩:=hits u hu
 exact hs.isIndepSet (hus hi) (hus hj) hij.ne hij
def y125 {V:Type*} {E T:V→ V→ Prop} (g:Graph.Good E T):
   SimpleGraph V where
 Adj:=E
 symm:=⟨fun _ _ h=>g.symm h⟩
 loopless:=⟨fun _ h=>g.irref h⟩
lemma y103 {a b:ℝ} (ha:0≤ a) (hab:a< b)
   (H: ∀ᶠ q:ℕ in atTop,(h (q^10):ℝ)≤((q^10:ℕ):ℝ)^a):
   ∀ᶠ n:ℕ in atTop,(h n:ℝ)≤(n:ℝ)^b:=by
 obtain ⟨q₀,hq₀⟩:=eventually_atTop.1 H
 have ht:Tendsto (fun n:ℕ=>(n:ℝ)^(b - a)) atTop atTop:=
   (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
 filter_upwards [eventually_ge_atTop (q₀^10),eventually_ge_atTop (1:ℕ),
   ht.eventually (eventually_ge_atTop ((1024:ℝ)^a))] with n hn hn1 hAbs
 obtain ⟨q,hq,hnq,hu⟩:=y108 hn
 have hnpos:0<(n:ℝ):=by exact_mod_cast (show 0< n from hn1)
 have hc:((q^10:ℕ):ℝ)≤1024*(n:ℝ):=by exact_mod_cast hu
 calc
   (h n:ℝ)≤(h (q^10):ℝ):=by exact_mod_cast y145 hnq
   _≤((q^10:ℕ):ℝ)^a:=hq₀ q hq
   _≤(1024*(n:ℝ))^a:=Real.rpow_le_rpow (by positivity) hc ha
   _=(1024:ℝ)^a*(n:ℝ)^a:=Real.mul_rpow (by norm_num) hnpos.le
   _≤(n:ℝ)^(b-a)*(n:ℝ)^a:=
     mul_le_mul_of_nonneg_right hAbs (Real.rpow_nonneg hnpos.le _)
   _=(n:ℝ)^b:=by rw [← Real.rpow_add hnpos,sub_add_cancel]
def TenthConstruction:Prop:=
 ∀ᶠ q:ℕ in atTop, ∃ (G:SimpleGraph (Fin (q^10))) (T:Fin (q^10)→ Fin (q^10)→ Prop),
   Graph.Good G.Adj T∧
   (G.indepNum:ℝ)≤((q^10:ℕ):ℝ)^(1 / 2 - 5 / 10^14:ℝ)
lemma y49 (H:TenthConstruction):
   ∀ᶠ n:ℕ in atTop,(h n:ℝ)≤(n:ℝ)^(1 / 2 - 1 / 10^14:ℝ):=by
 apply y103 (a:=1 / 2 - 5 / 10^14) (by norm_num) (by norm_num)
 filter_upwards [H] with q hq
 obtain ⟨G,T,g,hsmall⟩:=hq
 exact le_trans (Nat.cast_le.mpr (y84 g)) hsmall
lemma y76 (H:TenthConstruction):
   ∃ c₂>(0:ℝ),(fun n:ℕ ↦ (h n:ℝ))=O[atTop]
     (fun n:ℕ ↦ (n:ℝ)^(1 / 2 - c₂:ℝ)):=by
 refine ⟨1 / 10^14,by norm_num,Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩⟩
 filter_upwards [y49 H] with n hn
 rw [Real.norm_of_nonneg (by positivity:0≤(h n:ℝ)),one_mul,
   Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
 exact hn
end E8
end

-- Assembly
section
open Filter Asymptotics Erdos813
namespace E8.Bgt
noncomputable section
structure Trial (q t s:ℕ) where
 a:Constr.Sheet (Fin s) (Lab q) (Fin t) (Vert q)
 b:Constr.Sheet (Fin s) (Lab q) (Fin t) (Vert q)
 edge_eq:a.edge=b.edge
 tip_eq:a.tip=b.tip
 balancedA: ∀ i,count a.family Finset.univ i=q
 balancedB: ∀ i,count b.family Finset.univ i=q
def y64 (q:ℕ):Prop:=
 ∃ (t s:ℕ),t≤(q^10)^2∧
 ∀ ps:List (Split t),ps.length=16*(t.log2+1)→ Spoil.Separates ps→
   ∃ (m:ℕ) (trial:Fin m→ Trial q t s),
     y68 Finset.univ (fun ω=>(trial ω).a.family)
       (fun ω=>(trial ω).b.family) ps< m
lemma y123 {q:ℕ} (hq:0< q) (hlog:3000< Real.log (ordR q))
   (ok:y64 q):
   ∃ (G:SimpleGraph (Fin (q^10))) (T:Fin (q^10)→ Fin (q^10)→ Prop),
     Graph.Good G.Adj T∧(G.indepNum:ℝ)≤ target q:=by
 obtain ⟨t,s,ht,hu⟩:=ok
 obtain ⟨ps,hlen,hsep⟩:=Spoil.z130 t
 obtain ⟨m,trial,hb⟩:=hu ps hlen hsep
 have hcard:(Finset.univ:Finset (Fin m)).card=m:=by simp
 have hb':=lt_of_lt_of_eq hb hcard.symm
 obtain ⟨ω,_,hp⟩:=z158 hb'
 let A:=(trial ω).a.family
 let B:=(trial ω).b.family
 have hg:32*(ps.length:ℝ)< logsq q:=by
   rw [hlen]
   exact z159 hlog ht
 let g:=A.z136 B
 let G:=y125 g
 refine ⟨G,Graph.Combined A.liftedTips B.liftedTips,g, ?_⟩
 apply le_of_lt
 exact y110 G (target q)
   (fun S hS=>z157 (A:=A) (B:=B) hq hg hsep hp S hS)
lemma y109 (hb: ∀ᶠ q:ℕ in atTop,y64 q):
   TenthConstruction:=by
 have horder:Tendsto ordR atTop atTop:=by
   apply tendsto_natCast_atTop_atTop.comp
     (show Tendsto (fun q:ℕ=>q^10) atTop atTop from
       tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id)
 have hl:=(Real.tendsto_log_atTop.comp horder).eventually
   (eventually_gt_atTop (3000:ℝ))
 filter_upwards [hb,eventually_gt_atTop (0:ℕ),hl] with q hq hpos hlog
 exact y123 hpos hlog hq
lemma y112 (hb: ∀ᶠ q:ℕ in atTop,y64 q):
   ∃ c₂>(0:ℝ),(fun n:ℕ ↦ (h n:ℝ))=O[atTop]
     (fun n:ℕ ↦ (n:ℝ)^(1 / 2 - c₂:ℝ)):=
 y76 (y109 hb)
end
end E8.Bgt
end

-- Uniform
section
open Filter Asymptotics Erdos813
namespace E8.Bgt
def y126 {q t s:ℕ} (H:Source q s) (ω:Sample q t):Trial q t s where
 a:=sheet H ω.1
 b:=sheet H ω.2
 edge_eq:=rfl
 tip_eq:=rfl
 balancedA:=z265 H ω.1
 balancedB:=z265 H ω.2
def y40 (q:ℕ):Prop:=
 ∃ (s t:ℕ) (H:Source q s),t≤(q^10)^2∧
 ∀ ps:List (Split t),ps.length=16*(t.log2+1)→ Spoil.Separates ps→
   ∀ i,rare H ps i
lemma y73 {q:ℕ} (h:y40 q):y64 q:=by
 obtain ⟨s,t,H,ht,hu⟩:=h
 refine ⟨t,s,ht,?_⟩
 intro ps hlen sep
 let e:=(Fintype.equivFin (Sample q t)).symm
 refine ⟨Fintype.card (Sample q t),fun i=>y126 H (e i), ?_⟩
 have he:=z268 e
   (fun ω=>(sheet H ω.1).family) (fun ω=>(sheet H ω.2).family) ps
 exact he.trans_lt (z267 (hu ps hlen sep))
lemma y107 (hU: ∀ᶠ q:ℕ in atTop,y40 q):
   ∃ c₂>(0:ℝ),(fun n:ℕ ↦ (h n:ℝ))=O[atTop]
     (fun n:ℕ ↦ (n:ℝ)^(1 / 2 - c₂:ℝ)):=
 y112 (hU.mono fun _ h=>y73 h)
end E8.Bgt
end

-- Pipeline
section
namespace E8.Bgt
open Filter Asymptotics Erdos813
def y56 (q:ℕ):Prop:=
 ∀ (s d H:ℕ) (B:Tern.Block s d H) (h:s≤ q^9),
   (∀ i j,B.tip i j↔ B.tip j i)→
   1≤ d→ d≤ s→
   (s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
   ordR q^(1 / 10000:ℝ)≤(3:ℝ)^32*(s:ℝ)→
   (H:ℝ)≤(d:ℝ)*ordR q^(-4 / 10^11:ℝ)→
   ∀ ps:List (Split (nBlk q s d)),
     rare (B.source h) ps .crossA∧rare (B.source h) ps .crossB∧
       rare (B.source h) ps .select
set_option maxHeartbeats 650000 in
lemma y47 (hp: ∀ᶠ q:ℕ in atTop,y56 q):
   ∀ᶠ q:ℕ in atTop,y40 q:=by
 have hn:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 have hb:=hn.eventually Tern.z154
 filter_upwards [hp,hb,Tern.Block.z293,
   Tern.Block.z304,eventually_gt_atTop (0:ℕ)] with
     q h hp' hits spoils hq
 obtain ⟨s,d,H,B,htip,hd,hds,hs,hs',hcap⟩:=hp'
 change (s:ℝ)≤ ordR q^(1 / 10000:ℝ) at hs
 have hfit:=z168 hq hs
 let t:=nBlk q s d
 refine ⟨s,t,B.source hfit,z171 hq (hd.trans hds) hd,?_⟩
 intro ps hlen _
 have hcap':(H:ℝ)≤(d:ℝ)*ordR q^(-4 / 10^11:ℝ):=by
   simpa only [neg_div,ordR] using hcap
 obtain ⟨ha,hb,hc⟩:=h s d H B hfit htip hd hds hs hs' hcap' ps
 obtain ⟨hh₁,hh₂⟩:=hits B hfit hd hds hs ps
 obtain ⟨hs₁,hs₂⟩:=spoils s d H B (hd.trans hds) hd hs hfit ps hlen
 intro i
 cases i with
 | crossA=>exact ha
 | crossB=>exact hb
 | select=>exact hc
 | hitsA=>exact hh₁
 | hitsB=>exact hh₂
 | spoiledA=>exact hs₁
 | spoiledB=>exact hs₂
end E8.Bgt
namespace E8.Tern.Block
open E8.Bgt
end E8.Tern.Block
end

-- Extraction
section
namespace E8.Bgt
open E8.Reps
open scoped Classical
variable {q t:ℕ}
lemma z325 {A:Side q t} {xs:List (Vert q)} (hx:xs.Nodup) (i:Lab q):
   count A xs.toFinset i=Mixed.multp xs A.label i:=by
 let p:=fun x=>A.label x=i
 have hn:(select xs p).Nodup:=(show (select xs p).Sublist xs from List.filter_sublist).nodup hx
 have he:xs.toFinset.filter p=(select xs p).toFinset:=by
   ext x
   simp [z82]
 unfold count
 rw [he,List.toFinset_card_of_nodup hn,z83]
 rfl
lemma z326 (A:Side q t) (S:Finset (Vert q)) (i:Lab q):
   Mixed.multp S.toList A.label i=count A S i:=by
 rw [← z325 (A:=A) S.nodup_toList i,Finset.toList_toFinset]
lemma z327 {A:Side q t} {S:Finset (Vert q)}
   (h:S.card≤4*(S.image A.label).card):
   Rich S.toList A.label:=by
 refine ⟨(S.image A.label).toList,Finset.nodup_toList _,?_,?_⟩
 · intro j hj
   simpa only [Finset.mem_toList,Finset.mem_image,List.mem_map] using hj
 · simpa only [Finset.length_toList] using h
lemma z328 {w m:ℕ} (h:w∈ Mixed.levels m):
   ∃ j:ℕ,w=2^j:=by
 induction m with
 | zero=>simp [Mixed.levels] at h
 | succ m ih=>
   rcases List.mem_cons.mp h with e | e
   · exact ⟨m,e⟩
   · exact ih e
lemma z329 (hq:0< q) (hl:3000< Real.log (ordR q)):
   ((q.log2+1:ℕ):ℝ)≤2*Real.log (ordR q):=by
 have hpow:(2:ℝ)^q.log2≤(q:ℝ):=by exact_mod_cast Nat.log2_self_le hq.ne'
 have hg:=Real.log_le_log (by positivity) hpow
 rw [Real.log_pow] at hg
 have hval:Real.log (ordR q)=10*Real.log q:=by
   unfold ordR
   rw [Nat.cast_pow,Real.log_pow]
   norm_num
 have h2:(1 / 2:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
 push_cast
 linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q.log2)]
lemma z330 {A B:Side q t} {S:Finset (Vert q)} {ys:List (Vert q)} {w:ℕ}
   (hq:0< q) (hl:3000< Real.log (ordR q))
   (hS:S.card=size q) (hpos:0< S.card)
   (sl:Slice S.toList ys A.label B.label (q.log2+1) q w):
   ys.toFinset⊆ S∧rep A B ys.toFinset:=by
 have hsub:ys.toFinset⊆ S:=
   fun _ hi=>Finset.mem_toList.mp (sl.sub.subset (List.mem_toFinset.mp hi))
 have hn:ys.Nodup:=sl.sub.nodup S.nodup_toList
 have len:=List.toFinset_card_of_nodup hn
 have mass:=sl.mass
 rw [Finset.length_toList,← len] at mass
 have hne:0< ys.toFinset.card:=by
   by_contra! h
   rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero,Nat.mul_zero] at mass
   omega
 refine ⟨hsub,Finset.card_pos.mp hne,?_,(Finset.card_le_card hsub).trans_eq hS,?_,?_⟩
 · rw [div_le_iff₀ (by linarith:0<8*Real.log (ordR q))]
   rw [← hS]
   calc
     _≤4*(((q.log2+1:ℕ):ℝ)*(ys.toFinset.card:ℝ)):=by exact_mod_cast mass
     _≤4*((2*Real.log (ordR q))*(ys.toFinset.card:ℝ)):=
       mul_le_mul_of_nonneg_left
         (mul_le_mul_of_nonneg_right (z329 hq hl) (by positivity)) (by norm_num)
     _=_:=by ring
 · apply Finset.card_image_iff.mp
   have he:ys.toFinset.image A.label=(ys.map A.label).toFinset:=by
     ext i
     simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
   rw [he,List.toFinset_card_of_nodup sl.distinct,List.length_map,len]
 · obtain ⟨j,rfl⟩:=z328 sl.level
   refine ⟨j,sl.width,?_⟩
   intro x hx
   rw [z325 hn]
   exact sl.regular _ (List.mem_map.mpr ⟨x,List.mem_toFinset.mp hx,rfl⟩)
lemma z331 {A B:Side q t} {S:Finset (Vert q)}
   (hq:0< q) (hl:3000< Real.log (ordR q))
   (hS:S.card=size q) (hlarge:S.card≤4*(S.image A.label).card)
   (hb: ∀ i,count B Finset.univ i=q):
   ∃ R⊆ S,rep A B R:=by
 have hpos:0< S.card:=by
   rw [hS]
   apply Nat.ceil_pos.mpr
   unfold target ordR
   positivity
 have hcap: ∀ i∈ S.toList.map B.label,Mixed.multp S.toList B.label i≤ q:=by
   intro i _
   rw [z326]
   apply le_trans _ (hb i).le
   exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
 obtain ⟨ys,w,sl⟩:=extract B.label
   (by simpa only [Finset.length_toList] using hpos)
   (z327 (A:=A) hlarge) hcap (Nat.succ_pos _) Nat.lt_log2_self
 exact ⟨_,z330 (A:=A) (B:=B) hq hl hS hpos sl⟩
def y45 (A B:Side q t):Prop:=
 ∀ C D:Finset (Lab q),4*C.card< size q→4*D.card< size q→
   (Finset.univ.filter fun x=>A.label x∈ C∧B.label x∈ D).card< size q
lemma z332 {A B:Side q t} {S:Finset (Vert q)}
   (hS:S.card=size q) (h:y45 A B):
   S.card≤4*(S.image A.label).card∨S.card≤4*(S.image B.label).card:=by
 by_contra! hfail
 have hlt:=h _ _ (hfail.1.trans_eq hS) (hfail.2.trans_eq hS)
 have hsub:S⊆ Finset.univ.filter
     (fun x=>A.label x∈ S.image A.label∧B.label x∈ S.image B.label):=
   fun x hx=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,
     Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩
 exact (not_lt_of_ge ((Finset.card_le_card hsub).trans' hS.symm.le)) hlt
def y92 (A B:Side q t) (ps:List (Split t)):Prop:=
 ∀ (S:Finset (Vert q)),S.card=size q→ ¬ y30 A S→ ¬ y30 B S→
   ∀ R⊆ S,rep A B R→ ∀ P∈ ps,pass A B R P
lemma z333 {A B:Side q t} {ps:List (Split t)}
   (hq:0< q) (hl:3000< Real.log (ordR q))
   (ha: ∀ i,count A Finset.univ i=q) (hb: ∀ i,count B Finset.univ i=q)
   (hc:y45 A B)
   (h1:y92 A B ps) (h2:y92 B A ps):y104 A B ps:=by
 intro S hs nA nB
 rcases z332 hs hc with h | h
 · obtain ⟨R,hr,hr'⟩:=z331 (A:=A) (B:=B) hq hl hs h hb
   exact Or.inl ⟨R,hr,hr',h1 S hs nA nB R hr hr'⟩
 · obtain ⟨R,hr,hr'⟩:=z331 (A:=B) (B:=A) hq hl hs h ha
   exact Or.inr ⟨R,hr,hr',h2 S hs nB nA R hr hr'⟩
end E8.Bgt
end

-- Scale
section
namespace E8.Rect
lemma z334 (n k:Nat):k^k*n.choose k≤(4*n)^k:=by
 have hk:k^k≤ k.factorial*4^k:=by
   calc
     _≤(2*k+1-k)^k:=Nat.pow_le_pow_left (by omega) _
     _≤(2*k).descFactorial k:=Nat.pow_sub_le_descFactorial _ _
     _=k.factorial*(2*k).choose k:=Nat.descFactorial_eq_factorial_mul_choose _ _
     _≤ k.factorial*2^(2*k):=Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
     _=_:=by rw [Nat.pow_mul]
 calc
   _≤ k.factorial*4^k*n.choose k:=Nat.mul_le_mul_right _ hk
   _=4^k*(k.factorial*n.choose k):=by ac_rfl
   _=4^k*n.descFactorial k:=by rw [Nat.descFactorial_eq_factorial_mul_choose]
   _≤4^k*n^k:=Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
   _=(4*n)^k:=(Nat.mul_pow _ _ _).symm
lemma z335 {n x y k bad space:Nat} (hn:0< n) (hk:0< k)
   (hmean:8*x*y≤ k*n)
   (h:n^k*bad≤ x.choose k*y^k*space):
   2^k*bad≤ space:=by
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k) (Nat.mul_pos hk hn))
 calc
   _=2^k*k^k*(n^k*bad):=by simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
   _≤2^k*k^k*(x.choose k*y^k*space):=Nat.mul_le_mul_left _ h
   _=2^k*(k^k*x.choose k)*y^k*space:=by ac_rfl
   _≤2^k*(4*x)^k*y^k*space:=
     Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (z334 x k)))
   _=(8*x*y)^k*space:=by
     rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_assoc 2 4 x]
   _≤_:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmean _)
end E8.Rect
end

-- Rectangles
section
open Classical
namespace E8.Rect
open E8.Mixed
variable {α β Ω:Type} {m r:Nat}
abbrev Slot (m r:Nat):=Fin m× Fin r
abbrev Perm (m r:Nat):=Equiv.Perm (Slot m r)
abbrev Label (m:Nat):=Finset (Fin m)
structure Compatible (s:Scales) (m r:Nat):Prop where
 N:s.N=m*r
 M:s.M=m*m
 large:8≤ s.C
 domain:0< m*r
 log:m*m≤2^s.g
 positive:0< s.L
def bad (s:Scales) (r:Nat) (X Y:Label m) (cost:Nat):Finset (Perm m r):=
 Finset.univ.filter fun σ=>
   s.C*(s.N*X.card*Y.card+s.M*s.g*cost)< s.M*Slots.rectangle X Y σ
def penalty (s:Scales):Nat:=(2^s.g)^7
lemma z336 (s:Scales) (hs:Compatible s m r) (X Y:Label m)
   (c:Nat) (hc:0< c):
   (2^s.g)^c*penalty s*(bad s r X Y c).card≤ Fintype.card (Perm m r):=by
 let T:=s.C*(s.N*X.card*Y.card+s.M*s.g*c)
 let k:=T / s.M+1
 have hp:0< k:=Nat.succ_pos _
 have ht:T< k*s.M:=
   (Nat.div_lt_iff_lt_mul s.Mpos).mp (Nat.lt_succ_self _)
 have hc':8*(s.N*X.card*Y.card+s.M*s.g*c)≤ k*s.M:=
   Nat.le_trans (Nat.mul_le_mul_right _ hs.large) (Nat.le_of_lt ht)
 rw [Nat.mul_add] at hc'
 have hu:8*(X.card*r)*(Y.card*r)≤ k*(m*r):=by
   apply Nat.le_of_mul_le_mul_right _ s.Mpos
   calc
     _=8*(s.N*X.card*Y.card)*(m*r):=by
       rw [hs.N,hs.M]
       ac_rfl
     _≤ k*s.M*(m*r):=Nat.mul_le_mul_right _
       (Nat.le_trans (Nat.le_add_right _ _) hc')
     _=_:=by ac_rfl
 have hL:s.g*(c+7)≤ k:=by
   apply Nat.le_of_mul_le_mul_right _ s.Mpos
   calc
     _≤ s.g*(8*c)*s.M:=
       Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
     _=8*(s.M*s.g*c):=by ac_rfl
     _≤_:=Nat.le_trans (Nat.le_add_left _ _) hc'
 have hpw:(2^s.g)^c*penalty s≤2^k:=by
   rw [penalty, ← Nat.pow_add, ← Nat.pow_mul]
   exact Nat.pow_le_pow_right (by decide) hL
 have hset:bad s r X Y c⊆(Finset.univ:Finset (Perm m r)).filter
     (fun σ=>k≤ Slots.rectangle X Y σ):=by
   intro σ hσ
   obtain ⟨hω,hfail⟩:=Finset.mem_filter.mp hσ
   refine Finset.mem_filter.mpr ⟨hω, ?_⟩
   change T / s.M< Slots.rectangle X Y σ
   rw [Nat.div_lt_iff_lt_mul s.Mpos,Nat.mul_comm]
   exact hfail
 exact Nat.le_trans (Nat.mul_le_mul hpw (Finset.card_le_card hset))
   (z335 hs.domain hp hu (Slots.z240 r X Y k))
lemma z337 [DecidableEq Ω] (indices:Finset α) (f:α→ Finset Ω) (D A:Nat)
   (h: ∀ i∈ indices,D*(f i).card≤ A):
   D*(indices.biUnion f).card≤ indices.card*A:=by
 calc
   _≤ D* ∑ i∈ indices,(f i).card:=Nat.mul_le_mul_left _ Finset.card_biUnion_le
   _= ∑ i∈ indices,D*(f i).card:=Finset.mul_sum _ _ _
   _≤ ∑ _i∈ indices,A:=Finset.sum_le_sum h
   _=_:=Finset.sum_const_nat (fun _ _=>rfl)
lemma z338 [DecidableEq Ω] (indices:Finset α) (f:α→ Finset Ω) (K D A:Nat)
   (hp:0< K) (hK:indices.card≤ K)
   (h: ∀ i∈ indices,K*D*(f i).card≤ A):
   D*(indices.biUnion f).card≤ A:=by
 apply Nat.le_of_mul_le_mul_left _ hp
 rw [← Nat.mul_assoc]
 exact Nat.le_trans (z337 indices f _ _ h) (Nat.mul_le_mul_right _ hK)
def fixedSizes (m x y:Nat):Finset (Label m× Label m):=
 Finset.univ.powersetCard x×ˢ Finset.univ.powersetCard y
def y105 (s:Scales) (m r x y:Nat):Finset (Perm m r):=
 (fixedSizes m x y).biUnion fun A=>bad s r A.1 A.2 (x+y)
lemma z339 (s:Scales) (hs:Compatible s m r) (x y:Nat):
   penalty s*(y105 s m r x y).card≤ Fintype.card (Perm m r):=by
 have hm:m≤2^s.g:=by
   have hm:0< m:=Nat.pos_of_mul_pos_right hs.domain
   exact Nat.le_trans (Nat.le_mul_of_pos_right _ hm) hs.log
 have hh:(fixedSizes m x y).card≤(2^s.g)^(x+y):=by
   rw [fixedSizes,Finset.card_product,Finset.card_powersetCard,Finset.card_powersetCard,
       Finset.card_univ,Fintype.card_fin,Nat.pow_add]
   exact Nat.mul_le_mul (Nat.le_trans (Nat.choose_le_pow m x) (Nat.pow_le_pow_left hm x))
     (Nat.le_trans (Nat.choose_le_pow m y) (Nat.pow_le_pow_left hm y))
 apply z338 _ _ _ _ _ (Nat.pow_pos (Nat.pow_pos (by decide))) hh
 intro A hA
 by_cases hc:0< x+y
 · exact z336 s hs A.1 A.2 _ hc
 · have hx:x=0:=by omega
   have hX:A.1= ∅ :=by
     exact Finset.card_eq_zero.mp
       ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hA).1).2.trans hx)
   have he:bad s r A.1 A.2 (x+y)= ∅ :=by
     ext σ
     simp [bad,hX,Slots.rectangle,Slots.slots]
   rw [he,Finset.card_empty,Nat.mul_zero]
   exact Nat.zero_le _
def badAll (s:Scales) (m r:Nat):Finset (Perm m r):=
 (Finset.range (m+1)×ˢ Finset.range (m+1)).biUnion fun z=>y105 s m r z.1 z.2
lemma z340 (s:Scales) (hs:Compatible s m r):
   penalty s*(badAll s m r).card≤(m+1)*(m+1)*Fintype.card (Perm m r):=by
 simpa only [badAll,Finset.card_product,Finset.card_range] using
   z337 (Finset.range (m+1)×ˢ Finset.range (m+1))
     (fun z=>y105 s m r z.1 z.2) (penalty s) (Fintype.card (Perm m r))
     (fun _ _=>z339 s hs _ _)
lemma z341 (s:Scales) (σ:Perm m r) (hσ:σ∉ badAll s m r) (X Y:Label m):
   s.M*Slots.rectangle X Y σ≤
   s.C*(s.N*X.card*Y.card+s.M*s.g*(X.card+Y.card)):=by
 apply Nat.le_of_not_gt
 intro h
 have hx:X.card≤ m:=by simpa using Finset.card_le_univ X
 have hy:Y.card≤ m:=by simpa using Finset.card_le_univ Y
 apply hσ
 refine Finset.mem_biUnion.mpr ⟨(X.card,Y.card),Finset.mem_product.mpr ⟨
   Finset.mem_range.mpr (Nat.lt_succ_of_le hx),
   Finset.mem_range.mpr (Nat.lt_succ_of_le hy)⟩, ?_⟩
 refine Finset.mem_biUnion.mpr ⟨(X,Y),Finset.mem_product.mpr ⟨
   Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩,
   Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩, ?_⟩
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
noncomputable def dyad (p:Fin m→ Fin m→ Prop) (labels:List (Fin m)) (u:Nat):
   Label m:=
 Finset.univ.filter fun i=>y14 (count labels (p i)) u
abbrev Words (m n:Nat):=(Fin n→ Fin m)×(Fin n→ Fin m)
noncomputable def y148 (s:Scales) (r:Nat) (p q:Fin m→ Fin m→ Prop)
   (u v:Nat):Finset (Perm m r):=
 (Finset.univ:Finset (Words m s.L)).biUnion fun z=>
   bad s r (dyad p (List.ofFn z.1) u) (dyad q (List.ofFn z.2) v) s.L
lemma z342 (s:Scales) (hs:Compatible s m r) (p q:Fin m→ Fin m→ Prop)
   (u v:Nat):
   penalty s*(y148 s r p q u v).card≤ Fintype.card (Perm m r):=by
 have hh:(Finset.univ:Finset (Words m s.L)).card≤(2^s.g)^s.L:=by
   rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,
       Fintype.card_fin,Fintype.card_fin, ← Nat.mul_pow]
   exact Nat.pow_le_pow_left hs.log _
 apply z338 _ _ _ _ _ (Nat.pow_pos (Nat.pow_pos (by decide))) hh
 exact fun _ _=>z336 s hs _ _ _ hs.positive
noncomputable def y124 (s:Scales) (r:Nat) (p q:Fin m→ Fin m→ Prop)
   (t:Nat):Finset (Perm m r):=
 ((levels t).toFinset×ˢ (levels t).toFinset).biUnion fun z=>
   y148 s r p q z.1 z.2
lemma z343 (s:Scales) (hs:Compatible s m r) (p q:Fin m→ Fin m→ Prop)
   (t:Nat):
   penalty s*(y124 s r p q t).card≤ t*t*Fintype.card (Perm m r):=by
 have hlen:(levels t).toFinset.card≤ t:=by
   simpa using List.toFinset_card_le (levels t)
 calc
   _≤((levels t).toFinset×ˢ (levels t).toFinset).card*Fintype.card (Perm m r):=
     z337 _ _ _ _ (fun _ _=>z342 s hs p q _ _)
   _≤_:=by
     rw [Finset.card_product]
     exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hlen hlen)
lemma z344 {n:Nat} (xs:List α) (h:xs.length=n):
   ∃ f:Fin n→α,List.ofFn f=xs:=by
 subst n
 exact ⟨xs.get,List.ofFn_get _⟩
lemma z345 (s:Scales) (p q:Fin m→ Fin m→ Prop) (t:Nat)
   (σ:Perm m r) (hσ:σ∉ y124 s r p q t)
   (A B:List (Fin m)) (ha:A.length=s.L) (hb:B.length=s.L)
   (u:Nat) (hu:u∈ levels t) (v:Nat) (hv:v∈ levels t):
   s.M*Slots.rectangle (dyad p A u) (dyad q B v) σ≤
   s.C*(s.N*(dyad p A u).card*(dyad q B v).card+s.M*s.g*s.L):=by
 obtain ⟨a,rfl⟩:=z344 A ha
 obtain ⟨b,rfl⟩:=z344 B hb
 apply Nat.le_of_not_gt
 intro h
 apply hσ
 refine Finset.mem_biUnion.mpr ⟨(u,v),Finset.mem_product.mpr ⟨
   List.mem_toFinset.mpr hu,List.mem_toFinset.mpr hv⟩, ?_⟩
 refine Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_univ _, ?_⟩
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
noncomputable def exceptions (s:Scales) (r:Nat) (p q:Fin m→ Fin m→ Prop)
   (t:Nat):Finset (Perm m r):=
 badAll s m r∪y124 s r p q t
lemma z346 (s:Scales) (hs:Compatible s m r)
   (p q:Fin m→ Fin m→ Prop) (t:Nat):
   penalty s*(exceptions s r p q t).card≤
   ((m+1)*(m+1)+t*t)*Fintype.card (Perm m r):=by
 apply Nat.le_trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))
 rw [Nat.mul_add,Nat.add_mul]
 exact Nat.add_le_add (z340 s hs) (z343 s hs p q t)
lemma z347 (s:Scales) (p q:Fin m→ Fin m→ Prop) (t:Nat)
   (σ:Perm m r) (hσ:σ∉ exceptions s r p q t)
   (A B:List (Fin m)) (ha:A.length=s.L) (hb:B.length=s.L)
   (u:Nat) (hu:u∈ levels t) (v:Nat) (hv:v∈ levels t):
   let X:=dyad p A u
   let Y:=dyad q B v
   s.M*Slots.rectangle X Y σ≤
   s.C*(s.N*X.card*Y.card+s.M*s.g*min s.L (X.card+Y.card)):=by
 intro X Y
 by_cases h:s.L≤ X.card+Y.card
 · rw [Nat.min_eq_left h]
   exact z345 s p q t σ (fun hm=>hσ (Finset.mem_union.mpr (Or.inr hm)))
     A B ha hb u hu v hv
 · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]
   exact z341 s σ (fun hm=>hσ (Finset.mem_union.mpr (Or.inl hm))) X Y
end E8.Rect
end

-- ProjectionSelect
section
namespace E8.Bgt
open Classical
open scoped BigOperators
open E8.Rect (Slot Perm)
noncomputable section
variable {q t s:Nat}
def y32 (a b:Vert q ≃ Slot (q^9) q):Perm (q^9) q:=a.symm.trans b
lemma z348 (a b:Vert q ≃ Slot (q^9) q) (X Y:Finset (Lab q)):
   (Finset.univ.filter fun x=>(a x).1∈ X∧(b x).1∈ Y).card=
     Slots.rectangle X Y (y32 a b):=by
 let h:=(Finset.univ.filter fun x=>(a x).1∈ X∧(b x).1∈ Y)
 rw [← Finset.card_map a.toEmbedding (s:=h)]
 congr 1
 ext z
 constructor
 · intro hm
   obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hm
   unfold h at hx
   obtain ⟨hl,hr⟩:=(Finset.mem_filter.mp hx).2
   exact Finset.mem_filter.mpr ⟨Slots.z239.mpr hl,by simpa [y32] using hr⟩
 · intro hz
   refine Finset.mem_map.mpr ⟨a.symm z, ?_,a.apply_symm_apply z⟩
   obtain ⟨hl,hr⟩:=Finset.mem_filter.mp hz
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using Slots.z239.mp hl,hr⟩
def y36 (q k d:Nat):Finset (Perm (q^9) q):=
 (Rect.fixedSizes (q^9) d d).biUnion fun A=>
   Finset.univ.filter fun σ=>k≤ Slots.rectangle A.1 A.2 σ
lemma y147 {α:Type} [Fintype α] (X:Finset α) {d:Nat} (h:X.card≤ d)
   (hu:d≤ Fintype.card α): ∃ Y:Finset α,X⊆ Y∧Y.card=d:=by
 rw [← Finset.card_univ] at hu
 obtain ⟨Y,hY,_,hc⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ X) h hu
 exact ⟨Y,hY,hc⟩
lemma z349 {m r:Nat} {X X' Y Y':Finset (Fin m)} (σ:Perm m r)
   (hX:X⊆ X') (hY:Y⊆ Y'):
   Slots.rectangle X Y σ≤ Slots.rectangle X' Y' σ:=by
 apply Finset.card_le_card
 intro x hx
 have hh:=Finset.mem_filter.mp hx
 exact Finset.mem_filter.mpr ⟨Slots.z239.mpr (hX (Slots.z239.mp hh.1)),hY hh.2⟩
lemma z350 (H:Source q s) (a b:Draw q t)
   (hm:size q / 4≤ q^9)
   (hp:y32 a.2 b.2∉ y36 q (size q) (size q / 4)):
   y45 (sheet H a).family (sheet H b).family:=by
 intro X Y hx hy
 have hX:X.card≤ size q / 4:=(Nat.le_div_iff_mul_le (by decide)).mpr
   (by simpa only [Nat.mul_comm] using Nat.le_of_lt hx)
 have hY:Y.card≤ size q / 4:=(Nat.le_div_iff_mul_le (by decide)).mpr
   (by simpa only [Nat.mul_comm] using Nat.le_of_lt hy)
 have hm':size q / 4≤ Fintype.card (Lab q):=by simpa using hm
 obtain ⟨X',hXX,hXs⟩:=y147 X hX hm'
 obtain ⟨Y',hYY,hYs⟩:=y147 Y hY hm'
 apply Nat.lt_of_not_ge
 intro hfail
 change size q≤(Finset.univ.filter (fun x=>(a.2 x).1∈ X∧(b.2 x).1∈ Y)).card at hfail
 rw [z348] at hfail
 apply hp
 exact Finset.mem_biUnion.mpr ⟨(X',Y'),Finset.mem_product.mpr ⟨
   Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hXs⟩,
   Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hYs⟩⟩,
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfail.trans (z349 _ hXX hYY)⟩⟩
lemma z351 {q k d:Nat} (hq:0< q) (hk:0< k)
   (hk':k≤ q^5) (hd:4*d≤ k) (X Y:Finset (Lab q))
   (hX:X.card=d) (hY:Y.card=d):
   (q^3)^k*((Finset.univ:Finset (Perm (q^9) q)).filter
     fun σ=>k≤ Slots.rectangle X Y σ).card≤ Fintype.card (Perm (q^9) q):=by
 let bad:=((Finset.univ:Finset (Perm (q^9) q)).filter
     fun σ=>k≤ Slots.rectangle X Y σ).card
 let total:=Fintype.card (Perm (q^9) q)
 have he:q^9*q=q^10:=rfl
 have H:=Slots.z240 q X Y k
 rw [hX,hY,he] at H
 have hmean:q^3*(4*(d*q))*(d*q)≤ k*q^10:=by
   calc
     _=(4*d)*d*q^5:=by rw [show q^5=q^3*q*q by ring]; ring
     _≤ k*(q^5/4)*q^5:=by
       apply Nat.mul_le_mul_right
       exact Nat.mul_le_mul hd ((Nat.le_div_iff_mul_le (by decide)).mpr
         (by rw [Nat.mul_comm]; exact hd.trans hk'))
     _≤ k*q^5*q^5:=by
       exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
     _=_:=by ring
 refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (a:=k*q^10) (n:=k) (Nat.mul_pos hk (Nat.pow_pos hq)))
 change (k*q^10)^k*((q^3)^k*bad)≤(k*q^10)^k*total
 calc
   _=(q^3)^k*k^k*((q^10)^k*bad):=by rw [Nat.mul_pow]; ring
   _≤(q^3)^k*k^k*((d*q).choose k*(d*q)^k*total):=
     Nat.mul_le_mul_left _ H
   _=(q^3)^k*(k^k*(d*q).choose k)*(d*q)^k*total:=by ring
   _≤(q^3)^k*(4*(d*q))^k*(d*q)^k*total:=
     Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
       (Nat.mul_le_mul_left _ (Rect.z334 (d*q) k)))
   _=(q^3*(4*(d*q))*(d*q))^k*total:=by simp only [Nat.mul_pow]
   _≤_:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmean _)
lemma z352 {q d:Nat} (hq:400≤ q) (hd:q^4≤5*d):
   (Rect.fixedSizes (q^9) d d).card≤ q^(11*d):=by
 have hqp:0< q:=by omega
 have hq4:0< q^4:=Nat.pow_pos hqp
 have hdpos:0< d:=by omega
 have h400:400*q^10≤ q^11:=by
   have:=Nat.mul_le_mul_right (q^10) hq
   simpa [pow_succ,Nat.mul_comm] using this
 have hnum:4*q^9≤20*(d*q^5):=by
   have hh:=Nat.mul_le_mul_left (4*q^5) hd
   nlinarith only [hh,show 4*q^5*q^4=4*q^9 by ring,
     show 4*q^5*(5*d)=20*(d*q^5) by ring]
 have hnd:((4*q^9)*(4*q^9))≤(d*d)*q^11:=by
   calc
     _≤(20*(d*q^5))*(20*(d*q^5)):=Nat.mul_le_mul hnum hnum
     _=(d*d)*(400*q^10):=by ring
     _≤_:=Nat.mul_le_mul_left _ h400
 simp only [Rect.fixedSizes,Finset.card_product,Finset.card_powersetCard,
   Finset.card_univ,Fintype.card_fin]
 refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n:=d) (Nat.mul_pos hdpos hdpos))
 calc
   _=(d^d*(q^9).choose d)*(d^d*(q^9).choose d):=by rw [Nat.mul_pow]; ac_rfl
   _≤(4*q^9)^d*(4*q^9)^d:=Nat.mul_le_mul
     (Rect.z334 (q^9) d) (Rect.z334 (q^9) d)
   _=((4*q^9)*(4*q^9))^d:=(Nat.mul_pow _ _ _).symm
   _≤((d*d)*q^11)^d:=Nat.pow_le_pow_left hnd _
   _=_:=by rw [Nat.mul_pow,Nat.pow_mul]
lemma z353 {q k:Nat} (hq:400≤ q) (hk:q^4≤ k)
   (hk':k≤ q^5):
   q^2*(y36 q k (k/4)).card≤ Fintype.card (Perm (q^9) q):=by
 let d:=k/4
 let Ω:=Fintype.card (Perm (q^9) q)
 have hqp:0< q:=by omega
 have hq4:400≤ q^4:=by
   exact hq.trans (by simpa using
     (Nat.pow_le_pow_right (n:=q) hqp (i:=1) (j:=4) (by decide)))
 have hb:4*d≤ k:=by simpa [d,Nat.mul_comm] using Nat.div_mul_le_self k 4
 have h5:q^4≤5*d:=by
   omega
 have hBudget:q^(11*d)*q^2≤(q^3)^k:=by
   rw [← Nat.pow_add, ← Nat.pow_mul]
   exact Nat.pow_le_pow_right hqp (by omega)
 apply Rect.z338 _ _ _ _ _ (Nat.pow_pos hqp) (z352 hq h5)
 intro A hA
 obtain ⟨hA,hB⟩:=Finset.mem_product.mp hA
 exact Nat.le_trans (Nat.mul_le_mul_right _ hBudget)
   (z351 hqp (by omega) hk' hb A.1 A.2
     (Finset.mem_powersetCard.mp hA).2 (Finset.mem_powersetCard.mp hB).2)
lemma z354 {q:Nat} (a:ℝ):ordR q^a=(q:ℝ)^(10*a):=by
 unfold ordR
 rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
 norm_num
lemma z355 {q:Nat} (hq:1≤ q):q^4≤ size q∧size q≤ q^5:=by
 have hqr:(1:ℝ)≤ q:=by exact_mod_cast hq
 have hlo:(q:ℝ)^(4:Nat)≤ target q:=by
   rw [target,z354, ← Real.rpow_natCast (q:ℝ)]
   exact Real.rpow_le_rpow_of_exponent_le hqr (by norm_num)
 have hhi:target q≤(q:ℝ)^(5:Nat):=by
   rw [target,z354]
   exact (Real.rpow_le_rpow_of_exponent_le hqr
     (show (10:ℝ)*(1/2 - 5/10^14)≤(5:Nat) by norm_num)).trans_eq
       (Real.rpow_natCast (q:ℝ) 5)
 refine ⟨?_, ?_⟩
 · have hh:=hlo.trans (Nat.le_ceil (target q))
   exact_mod_cast hh
 · apply Nat.ceil_le.mpr
   exact_mod_cast hhi
lemma z356 (H:Source q s) (a b:Draw q t) (hq:400≤ q)
   (h:y32 a.2 b.2∉ y36 q (size q) (size q/4)):
   y45 (sheet H a).family (sheet H b).family:=by
 apply z350 H a b _ h
 exact (Nat.div_le_self _ _).trans ((z355 (by omega:1≤ q)).2.trans
   (Nat.pow_le_pow_right (by omega) (by decide)))
lemma z357 {q:Nat} (hq:400≤ q):
   q^2*(y36 q (size q) (size q/4)).card≤ Fintype.card (Perm (q^9) q):=
 z353 hq (z355 (by omega:1≤ q)).1 (z355 (by omega:1≤ q)).2
end
end E8.Bgt
end

-- SelectScales
section
namespace E8.Bgt
open Classical E8.Mixed
noncomputable section
def y9:ℝ:=2 / 5 - 2 / 10^11
def y19:ℝ:=1 / 10^14
def y8:ℝ:=1 / 10^13
def tipCut (q:Nat):Nat:= ⌊ordR q^y9⌋₊
def y0 (q:Nat):Nat:= ⌊ordR q^(5/1000:ℝ)⌋₊
def y59 (q:Nat):Nat:= ⌈ordR q^(1/1000:ℝ)⌉₊
def uCut (q:Nat):Nat:= ⌈ordR q^(35/100:ℝ)⌉₊
def vCut (q:Nat):Nat:= ⌈ordR q^(12/100:ℝ)⌉₊
def y87 (q:Nat):Nat:=((q^9)*(q^9)).log2+1
def dyDep (q:Nat):Nat:=(q^10).log2+1
def y2 {q:Nat} (hq:0< q) (L:Nat):Mixed.Scales where
 M:=(q^9)*(q^9)
 N:=q^10
 C:=8
 L:=L
 D:=tipCut q
 g:=y87 q
 H:=uCut q*vCut q
 U:=uCut q
 V:=vCut q
 Q:=2*y59 q
 r:=q
 Mpos:=Nat.mul_pos (Nat.pow_pos hq) (Nat.pow_pos hq)
 cut:=Nat.le_refl _
lemma z358 {q L:Nat} (hq:0< q) (hL:0< L):
   Rect.Compatible (y2 hq L) (q^9) q:=
 ⟨rfl,rfl,Nat.le_refl _,Nat.mul_pos (Nat.pow_pos hq) hq,Nat.le_of_lt Nat.lt_log2_self,hL⟩
end
end E8.Bgt
end

-- SelectArithmetic
section
namespace E8.Bgt
open Filter E8.Asymp
open scoped Topology
noncomputable section
def y54 (q:Nat):ℝ:=ordR q^(38/100:ℝ)
def y18 (q:Nat):ℝ:=5*ordR q^(-9/1000:ℝ)
def repMin (q:Nat):ℝ:=ordR q^(1/2 - y8)
lemma z359 {p:ℕ→ Prop} (h: ∀ᶠ n:ℕ in atTop,p n):
   ∀ᶠ q:ℕ in atTop,p (q^10):=by
 obtain ⟨k,hk⟩:=eventually_atTop.mp h
 filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (1:Nat)] with q hq hq1
 apply hk _ (hq.trans _)
 simpa using Nat.pow_le_pow_right (n:=q) (Nat.pos_of_ne_zero (by omega))
   (i:=1) (j:=10) (by decide)
lemma z360:
   ∀ᶠ q:ℕ in atTop,3000< Real.log (ordR q):=by
 exact z359 (p:=fun n=>3000< Real.log (n:ℝ))
   ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 3000)
lemma z361 {a b k C:ℝ} (hab:a< b) (hC:0< C):
   ∀ᶠ q:ℕ in atTop,C*(Real.log (ordR q))^k*ordR q^a≤ ordR q^b:=
 z359 (z160 hab hC)
lemma z362 {a b C:ℝ} (hab:a< b) (hC:0< C):
   ∀ᶠ q:ℕ in atTop,C*ordR q^a≤ ordR q^b:=by
 simpa only [Real.rpow_zero,mul_one] using z361 (k:=0) hab hC
lemma z363 {q:Nat} (hq:1≤ q):1≤ ordR q:=by
 unfold ordR
 exact_mod_cast Nat.one_le_pow 10 q (by omega:0< q)
lemma z364 {q:Nat} (hq:1≤ q):0< ordR q:=
 zero_lt_one.trans_le (z363 hq)
lemma z365 {q:Nat}:(q:ℝ)=ordR q^(1/10:ℝ):=by
 rw [z354]
 norm_num
lemma z366 {q:Nat}:((q^9:Nat):ℝ)=ordR q^(9/10:ℝ):=by
 rw [z354,Nat.cast_pow, ← Real.rpow_natCast (q:ℝ)]
 norm_num
lemma z367 {x:ℝ} (hx:1≤ x):(⌈x⌉₊ :ℝ)≤2*x:=by
 have hh:=Nat.ceil_lt_add_one ((zero_le_one:(0:ℝ)≤1).trans hx)
 linarith
lemma z368 {x a b:ℝ} (hx:0< x):
   x^a*x^b=x^(a+b):=
 (Real.rpow_add hx a b).symm
lemma z369 {x a b c:ℝ} (hx:0< x):
   x^a*x^b*x^c=x^(a+b+c):=by rw [← Real.rpow_add hx, ← Real.rpow_add hx]
lemma z370:
   ∀ᶠ q:ℕ in atTop,repMin q≤(size q:ℝ)/(8*Real.log (ordR q)):=by
 have h:=z361 (a:=1/2-y8) (b:=1/2-5/10^14) (C:=8) (k:=1)
   (by norm_num [y8]) (by norm_num)
 filter_upwards [h,z360] with q h hlog
 rw [repMin,le_div_iff₀ (by linarith:0<8*Real.log (ordR q))]
 rw [Real.rpow_one] at h
 exact (by simpa only [mul_comm,target] using h:_≤ target q).trans (Nat.le_ceil _)
lemma z371 {q:Nat} (hq:1≤ q) (hl:3000< Real.log (ordR q)):
   (y87 q:ℝ)≤4*Real.log (ordR q):=by
 let m:=q^9*q^9
 have hp:(0:ℕ)< m:=Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
 have hlm:(2:ℝ)^m.log2≤(m:ℝ):=by exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hp)
 have lh:=Real.log_le_log (by positivity) hlm
 have hlogm:Real.log (m:ℝ)=18*Real.log (q:ℝ):=by
   simp only [m,Nat.cast_mul,Nat.cast_pow,Real.log_mul
     (show (q:ℝ)^9≠0 by positivity) (show (q:ℝ)^9≠0 by positivity),Real.log_pow]
   ring
 have hqlog:Real.log (ordR q)=10*Real.log (q:ℝ):=by
   rw [ordR,Nat.cast_pow,Real.log_pow]
   norm_num
 have h₂:(1 / 2:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
 rw [Real.log_pow,hlogm] at lh
 simp only [y87,Nat.cast_add,Nat.cast_one, ← show m=q^9*q^9 from rfl,hqlog]
 linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m.log2)]
lemma z372 {q:Nat} (hq:1≤ q) (hl:3000< Real.log (ordR q)):
   (dyDep q:ℝ)≤3*Real.log (ordR q):=by
 have hp:(0:ℕ)< q^10:=Nat.pow_pos (by omega)
 have hh:(2:ℝ)^(q^10).log2≤ ordR q:=by
   unfold ordR
   exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hp)
 have hl':=Real.log_le_log (by positivity) hh
 rw [Real.log_pow] at hl'
 have h₂:(1 / 2:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
 simp only [dyDep,Nat.cast_add,Nat.cast_one]
 linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (q^10).log2)]
lemma z373 {q L:Nat} (hq:1≤ q)
   (hL:(L:ℝ)≤ ordR q^(1/2:ℝ))
   (hr:repMin q≤(L:ℝ)) {ell:Nat}
   (hsize:(L:ℝ) / q≤ ell) (hele:ell≤ L):
   y54 q≤(ell:ℝ)∧(ell:ℝ)≤ ordR q^(1/2:ℝ):=by
 have hpos:=z364 hq
 have hq':=z363 hq
 have hn:=Real.rpow_le_rpow_of_exponent_le hq'
   (show (38/100:ℝ)+1/10≤1/2-y8 by norm_num [y8])
 have hs:y54 q*q≤(L:ℝ):=by
   rw [z365,y54,z368 hpos]
   exact hn.trans hr
 have hv:y54 q≤(L:ℝ)/q:=
   (le_div_iff₀ (show (0:ℝ)< q by exact_mod_cast (show 0< q by omega))).mpr hs
 exact ⟨hv.trans hsize,(by exact_mod_cast hele:(ell:ℝ)≤ L).trans hL⟩
def y33 (q ell:Nat):Nat:= ⌈(ell:ℝ)*ordR q^(-1/100:ℝ)⌉₊
def y65 (q ell:Nat):Nat:= ⌊(ell:ℝ)^2*ordR q^(-35/1000:ℝ)⌋₊
def commonFloor (q:Nat):Nat:=y0 q
def y23 (q:Nat):Nat:= ⌊ordR q^(401/1000:ℝ)⌋₊
lemma z374 {N a:ℝ} (hN:0≤ N):(⌊N^a⌋₊ :ℝ)≤ N^a:=
 Nat.floor_le (Real.rpow_nonneg hN _)
lemma z375 {q ell:Nat}:
   (y65 q ell:ℝ)≤(ell:ℝ)^2*ordR q^(-35/1000:ℝ):=by
 apply Nat.floor_le
 unfold ordR
 positivity
lemma z376 {q ell:Nat} (hq:1≤ q)
   (hel:y54 q≤(ell:ℝ)):
   (y33 q ell:ℝ)≤2*(ell:ℝ)*ordR q^(-1/100:ℝ):=by
 have ht:=mul_le_mul_of_nonneg_right hel (Real.rpow_nonneg (z364 hq).le (-1/100:ℝ))
 have he:(1:ℝ)≤(ell:ℝ)*ordR q^(-1/100:ℝ):=by
   apply le_trans (b:=y54 q*ordR q^(-1/100:ℝ)) _ ht
   rw [y54,z368 (z364 hq)]
   exact Real.one_le_rpow (z363 hq) (by norm_num)
 rw [y33,mul_assoc]
 exact z367 he
lemma z377 {q ell:Nat} (hq:1≤ q) (hl:y54 q≤(ell:ℝ))
   (hsmall:2*ordR q^(25/1000:ℝ)≤ y54 q):
   2*ell*y0 q≤ y33 q ell*y33 q ell:=by
 let N:=ordR q
 have hN:0< N:=z364 hq
 have hcap:(y0 q:ℝ)≤ N^(5/1000:ℝ):=z374 hN.le
 have hceil:(ell:ℝ)*N^(-1/100:ℝ)≤(y33 q ell:ℝ):=Nat.le_ceil _
 have hsmall':2*N^(25/1000:ℝ)≤(ell:ℝ):=hsmall.trans hl
 have hh:(2:ℝ)*(ell:ℝ)*(y0 q:ℝ)≤(y33 q ell:ℝ)*(y33 q ell:ℝ):=by
   calc
     _≤2*(ell:ℝ)*N^(5/1000:ℝ):=by gcongr
     _=((2:ℝ)*N^(25/1000:ℝ))*((ell:ℝ)*N^(-1/50:ℝ)):=by
       calc
         _=2*(ell:ℝ)*(N^(25/1000:ℝ)*N^(-1/50:ℝ)):=by
           rw [z368 hN]; norm_num
         _=_:=by ring
     _≤(ell:ℝ)*((ell:ℝ)*N^(-1/50:ℝ)):=by gcongr
     _=((ell:ℝ)*N^(-1/100:ℝ))*((ell:ℝ)*N^(-1/100:ℝ)):=by
       calc
         _=(ell:ℝ)*(ell:ℝ)*(N^(-1/100:ℝ)*N^(-1/100:ℝ)):=by
           rw [z368 hN]; ring_nf
         _=_:=by ring
     _≤_:=by gcongr
 exact_mod_cast hh
lemma z378 {q ell P Z:Nat} (hq:1≤ q) (hl:y54 q≤(ell:ℝ))
   (hP:(P:ℝ)≤(ell:ℝ)*ordR q^(1/1000:ℝ)):
   ((y65 q ell*(y0 q*y0 q)+2*y33 q ell*P+2*ell*Z:Nat):ℝ)
     ≤(ell:ℝ)^2*y18 q+2*(ell:ℝ)*Z:=by
 let N:=ordR q
 have hp:0< N:=z364 hq
 have hcap:(y0 q:ℝ)≤ N^(5/1000:ℝ):=z374 hp.le
 have hs:(y65 q ell:ℝ)*((y0 q:ℝ)*(y0 q:ℝ))
      ≤(ell:ℝ)^2*N^(-25/1000:ℝ):=by
   calc
     _≤((ell:ℝ)^2*N^(-35/1000:ℝ))*(N^(5/1000:ℝ)*N^(5/1000:ℝ)):=by
       gcongr
       exact z375
     _=_:=by rw [mul_assoc, ← mul_assoc (N^(-35/1000:ℝ)),z369 hp]; norm_num
 have ht:2*(y33 q ell:ℝ)*(P:ℝ)≤4*(ell:ℝ)^2*N^(-9/1000:ℝ):=by
   calc
     _≤2*(2*(ell:ℝ)*N^(-1/100:ℝ))*((ell:ℝ)*N^(1/1000:ℝ)):=by
       gcongr
       exact z376 hq hl
     _=4*(ell:ℝ)^2*(N^(-1/100:ℝ)*N^(1/1000:ℝ)):=by ring
     _=_:=by rw [z368 hp]; norm_num
 have hm:=Real.rpow_le_rpow_of_exponent_le (z363 hq)
   (show (-25/1000:ℝ)≤ -9/1000 by norm_num)
 push_cast
 unfold y18
 have hh:=hs.trans (mul_le_mul_of_nonneg_left hm (by positivity:0≤(ell:ℝ)^2))
 linarith
def y7 (q:Nat):ℝ:=ordR q^(-y19)
def y6 (q:Nat):ℝ:=ordR q^(-1/(3*10^11):ℝ)
def y46 (q:Nat):ℝ:=ordR q^(-1/(2*10^11):ℝ)
structure SelNum (q:Nat):Prop where
 qLarge:400≤ q
 logLarge:3000< Real.log (ordR q)
 rep:repMin q≤(size q:ℝ)/(8*Real.log (ordR q))
 small:2*ordR q^(25/1000:ℝ)≤ y54 q
 close1:6*y18 q≤ y7 q
 close2:12*ordR q^(401/1000:ℝ)≤ repMin q*y7 q
 close3:6≤ repMin q*y7 q
 other1:24*(q:ℝ)≤ repMin q*y7 q
 other2:48*y18 q≤ y7 q
 other3:96*y6 q≤ y7 q
 link:16*Real.log (ordR q)*y46 q≤ y6 q
 tip:ordR q^y9*q≤ repMin q*y6 q
 cutLow:2*(q:ℝ)*ordR q^(5/1000:ℝ)≤ ordR q^(12/100:ℝ)
 cutHigh:8*(q:ℝ)*ordR q^(1/2:ℝ)*ordR q^(5/1000:ℝ)
   ≤(ordR q^(35/100:ℝ))*(ordR q^(35/100:ℝ))
 mixed:100000*(Real.log (ordR q))^(3:ℝ)*ordR q^(-1/10^11:ℝ)
   ≤ ordR q^(-y19)
lemma z379: ∀ᶠ q:Nat in atTop,SelNum q:=by
 have E₁:=z362 (a:=25/1000) (b:=38/100) (C:=2)
   (by norm_num) (by norm_num)
 have E₂:=z362 (a:= -9/1000) (b:= -y19) (C:=30)
   (by norm_num [y19]) (by norm_num)
 have E₃:=z362 (a:=401/1000) (b:=1/2-y8+ -y19) (C:=12)
   (by norm_num [y8,y19]) (by norm_num)
 have E₄:=z362 (a:=0) (b:=1/2-y8+ -y19) (C:=6)
   (by norm_num [y8,y19]) (by norm_num)
 have E₅:=z362 (a:=1/10) (b:=1/2-y8+ -y19) (C:=24)
   (by norm_num [y8,y19]) (by norm_num)
 have E₆:=z362 (a:= -9/1000) (b:= -y19) (C:=240)
   (by norm_num [y19]) (by norm_num)
 have E₇:=z362 (a:= -1/(3*10^11)) (b:= -y19) (C:=96)
   (by norm_num [y19]) (by norm_num)
 have E₈:=z361 (a:= -1/(2*10^11)) (b:= -1/(3*10^11)) (C:=16) (k:=1)
   (by norm_num) (by norm_num)
 have E₉:=z362 (a:=1/10+5/1000) (b:=12/100) (C:=2)
   (by norm_num) (by norm_num)
 have E₁₀:=z362 (a:=1/10+1/2+5/1000) (b:=35/100+35/100) (C:=8)
   (by norm_num) (by norm_num)
 have E₁₁:=z361 (a:= -1/10^11) (b:= -y19) (C:=100000) (k:=3)
   (by norm_num [y19]) (by norm_num)
 filter_upwards [eventually_ge_atTop (400:Nat),z360,z370,
   E₁,E₂,E₃,E₄,E₅,E₆,E₇,E₈,E₉,E₁₀,E₁₁]
     with q hq hlog hrep e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
 have hq1:1≤ q:=by omega
 have hp:=z364 hq1
 refine ⟨hq,hlog,hrep,e1,?_,?_,?_,?_,?_,e7,?_,?_,?_,?_,e11⟩
 · unfold y18 y7; linarith
 · rw [repMin,y7,← Real.rpow_add hp]; exact e3
 · rw [repMin,y7,← Real.rpow_add hp]
   simpa only [Real.rpow_zero,mul_one] using e4
 · rw [z365,repMin,y7,← Real.rpow_add hp]; exact e5
 · unfold y18 y7; linarith
 · simpa only [y46,y6,Real.rpow_one] using e8
 · rw [z365,y9,repMin,y6,
     ← Real.rpow_add hp, ← Real.rpow_add hp]
   apply Real.rpow_le_rpow_of_exponent_le (z363 hq1)
   norm_num [y8]
 · rw [z365,mul_assoc,← Real.rpow_add hp]; exact e9
 · rw [z365,← Real.rpow_add hp,mul_assoc 8, ← Real.rpow_add hp,
     mul_assoc 8, ← Real.rpow_add hp]
   exact e10
lemma z380 {q:Nat} (hq:1≤ q):
   (size q:ℝ)≤ ordR q^(1/2:ℝ):=by
 rw [z354]
 have h:=(z355 hq).2
 rw [show (10:ℝ)*(1/2)=((5:Nat):ℝ) by norm_num,Real.rpow_natCast]
 exact_mod_cast h
lemma z381 {q ell:Nat} (h:SelNum q)
   (hL:repMin q≤(ell:ℝ)):
   (ell:ℝ)+(ell:ℝ)^2*y18 q+2*(ell:ℝ)*ordR q^(401/1000:ℝ)
     ≤(ell:ℝ)^2*y7 q / 2:=by
 have hz:0≤ y7 q:=by unfold y7 ordR; positivity
 have h₁:=mul_le_mul_of_nonneg_left h.close1 (by positivity:0≤(ell:ℝ)^2)
 have h₂:=mul_le_mul_of_nonneg_left (h.close2.trans (mul_le_mul_of_nonneg_right hL hz))
   (by positivity:0≤(ell:ℝ))
 have h₃:=mul_le_mul_of_nonneg_left (h.close3.trans (mul_le_mul_of_nonneg_right hL hz))
   (by positivity:0≤(ell:ℝ))
 linarith only [h₁,h₂,h₃]
lemma z382 {q L:Nat} (h:SelNum q)
   (hL:repMin q≤(L:ℝ)):
   4*(L:ℝ)*q+8*(L:ℝ)^2*(y18 q+2*y6 q)
     ≤(L:ℝ)^2*y7 q / 2:=by
 have hz:0≤ y7 q:=by unfold y7 ordR; positivity
 have h₁:=mul_le_mul_of_nonneg_left (h.other1.trans (mul_le_mul_of_nonneg_right hL hz))
   (by positivity:0≤(L:ℝ))
 have h₂:=mul_le_mul_of_nonneg_left h.other2 (by positivity:0≤(L:ℝ)^2)
 have h₃:=mul_le_mul_of_nonneg_left h.other3 (by positivity:0≤(L:ℝ)^2)
 linarith only [h₁,h₂,h₃]
end
end E8.Bgt
end

-- MarkControls
section
namespace E8.Bgt
open scoped Classical
noncomputable section
variable {q t:ℕ}
def y11 (A:Side q t) (i j:Lab q):Prop:=
 ∃ l,i≠ j∧A.owns l i∧A.owns l j
def y24 (A:Side q t) (y z:Vert q):Prop:=
 y11 A (A.label y) (A.label z)∨ ∃ u,
   y11 A (A.label y) u∧y11 A u (A.label z)
def oTip (A:Side q t) (i j:Lab q):Prop:=
 i=j∨ ∃ l,A.tip l i j
def y15 (A B:Side q t) (y z:Vert q):Prop:=
 ∃ x,oTip A (A.label y) (A.label x)∧oTip B (B.label z) (B.label x)
lemma z383 {A B:Side q t} {P:Split t} {i j:Lab q}
   (h:(A.frame B).pair P i j):y11 A i j:=by
 obtain ⟨l,_,h⟩:=h
 exact ⟨l,h⟩
lemma z384 {A B:Side q t} {P:Split t} {y z:Vert q}
   (h:(A.frame B).close P (A.label y) (A.label z)):y24 A y z:=by
 rcases h with e | ⟨u,h1,h2⟩
 · exact Or.inl (z383 e)
 · exact Or.inr ⟨u,z383 h1,z383 h2⟩
lemma z385 {A B:Side q t} {P:Split t} {y z:Vert q}
   (h:(A.frame B).mixed P y z):y15 A B y z:=by
 obtain ⟨x,h1,h2⟩:=h
 refine ⟨x,?_,?_⟩
 · rcases h1 with e | ⟨l,_,_,hl⟩
   · exact Or.inl e
   · exact Or.inr ⟨l,hl⟩
 · rcases h2 with e | ⟨l,_,hl⟩
   · exact Or.inl e
   · exact Or.inr ⟨l,hl⟩
def events (R:Finset (Vert q)) (p:Vert q→ Vert q→ Prop):=
 (R×ˢ R).filter fun z=>z.1≠ z.2∧p z.1 z.2
lemma z386 (A B:Side q t) (R:Finset (Vert q)) (P:Split t):
   (events R ((A.frame B).marked P)).card≤
     (events R (y24 A)).card+(events R (A.frame B).opposite).card+
     (events R (y15 A B)).card+
     (events R (fun y z=>y15 A B z y)).card:=by
 let E:=events R (y24 A)
 let F:=events R (A.frame B).opposite
 let G:=events R (y15 A B)
 let H:=events R (fun y z=>y15 A B z y)
 have incl:events R ((A.frame B).marked P)⊆ E∪F∪G∪H:=by
   intro x hx
   obtain ⟨hx',hne,h⟩:=Finset.mem_filter.mp hx
   simp only [Finset.mem_union]
   rcases h with h | h | h | h
   · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr
       ⟨hx',hne,z384 h⟩)))
   · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx',hne,h⟩)))
   · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hx',hne,z385 h⟩))
   · exact Or.inr (Finset.mem_filter.mpr ⟨hx',hne,z385 h⟩)
 have h1:=Finset.card_union_le E F
 have h2:=Finset.card_union_le (E∪F) G
 have h3:=Finset.card_union_le (E∪F∪G) H
 exact (Finset.card_le_card incl).trans (h3.trans
   (Nat.add_le_add_right (h2.trans (Nat.add_le_add_right h1 _)) _))
lemma z387 (R:Finset (Vert q)) (p:Vert q→ Vert q→ Prop):
   (events R (fun y z=>p z y)).card=(events R p).card:=by
 refine Finset.card_bij' (fun z _=>z.swap) (fun z _=>z.swap) ?_ ?_ ?_ ?_
 · rintro ⟨a,b⟩ h
   obtain ⟨hab,hne,hp⟩:=Finset.mem_filter.mp h
   obtain ⟨ha,hb⟩:=Finset.mem_product.mp hab
   exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hne.symm,hp⟩
 · rintro ⟨a,b⟩ h
   obtain ⟨hab,hne,hp⟩:=Finset.mem_filter.mp h
   obtain ⟨ha,hb⟩:=Finset.mem_product.mp hab
   exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,hne.symm,hp⟩
 · intro x _; rfl
 · intro x _; rfl
def y26 (R:Finset (Vert q)):ℝ:=
 (R.card:ℝ)^2*ordR q^(-1 / 10^14:ℝ) / 2
structure MarkControls (A B:Side q t):Prop where
 degree: ∀ i:Lab q,
   ((Finset.univ.filter (y11 A i)).card:ℝ)≤ ordR q^(401 / 1000:ℝ)
 tip: ∀ i:Lab q,
   ((Finset.univ.filter (B.tips i)).card:ℝ)≤ ordR q^(2/5 - 2/10^11:ℝ)
 close: ∀ R,rep A B R→((events R (y24 A)).card:ℝ)≤ y26 R
 other: ∀ S,S.card=size q→ ¬ y30 B S→
   ∀ R⊆ S,rep A B R→((events R (A.frame B).opposite).card:ℝ)≤ y26 R
 mixed: ∀ R,rep A B R→((events R (y15 A B)).card:ℝ)≤ y26 R
lemma z388 {A B:Side q t} (h:MarkControls A B) (ps:List (Split t)):
   y92 A B ps:=by
 intro S hs _ hb R hr hR P _
 refine ⟨?_,h.tip,?_⟩
 · intro i
   apply le_trans _ (h.degree i)
   apply Nat.cast_le.mpr
   apply Finset.card_le_card
   intro j hj
   obtain ⟨hj,hpair⟩:=Finset.mem_filter.mp hj
   exact Finset.mem_filter.mpr ⟨hj,z383 hpair⟩
 · change ((events R ((A.frame B).marked P)).card:ℝ)≤_
   have hh:=z386 A B R P
   rw [z387 R (y15 A B)] at hh
   have hc:=(Nat.cast_le (α:=ℝ)).mpr hh
   push_cast at hc
   have h1:=h.close R hR
   have h2:=h.other S hs hb R hr hR
   have h3:=h.mixed R hR
   unfold y26 at h1 h2 h3
   linarith
end
end E8.Bgt
end

-- Marked
section
namespace E8.Marked
open E8.Mixed
open E8.Spoil (Frame)
variable {I A B X:Type}
noncomputable def pairs (xs:List X) (p:X→ X→ Prop):Nat:=
 total xs (fun x=>count xs (p x))
lemma z389 (xs:List X) (p:X→ X→ Prop):
   pairs xs (fun x y=>p y x)=pairs xs p:=
 swap xs xs (fun x y=>bit (p y x))
lemma z390 (xs:List X) {p q:X→ X→ Prop}
   (h: ∀ x y,p x y→ q x y):pairs xs p≤ pairs xs q:=
 mono xs fun x _=>z66 xs fun y _=>h x y
lemma z391 (xs:List X) (p q:X→ X→ Prop):
   pairs xs (fun x y=>p x y∨q x y)≤ pairs xs p+pairs xs q:=by
 unfold pairs count
 rw [← z34]
 apply mono
 intro x _
 rw [← z34]
 apply mono
 intro y _
 by_cases h:p x y<;> by_cases k:q x y<;> simp [bit,h,k]
lemma z392 (xs:List X) (cols:List B) (π:X→ B) (w:Nat)
   (hn:cols.Nodup) (hs: ∀ x∈ xs,π x∈ cols)
   (hw: ∀ i∈ cols,multp xs π i≤ w)
   (p:B→ B→ Prop):
   pairs xs (fun x y=>p (π x) (π y))≤ w*(w*pairs cols p):=by
 calc
   _≤ total xs (fun x=>w*count cols (p (π x))):=
     mono xs fun x _=>z74 xs cols π hn hs w hw (p (π x))
   _=w*total cols (fun j=>count xs (fun x=>p (π x) j)):=by
     rw [← z35]
     exact congrArg (w* ·) (swap xs cols (fun x j=>bit (p (π x) j)))
   _≤ w*total cols (fun j=>w*count cols (fun i=>p i j)):=
     Nat.mul_le_mul_left _ (mono cols fun j _=>
       z74 xs cols π hn hs w hw (fun i=>p i j))
   _=_:=by
     rw [← z35]
     exact congrArg (w* ·) (congrArg (w* ·) (z389 cols p))
def Common (rows:List A) (p:A→ B→ Prop) (i j:B):Prop:=
 ∃ h∈ rows,p h i∧p h j
def Profile (rows:List A) (cols:List B) (p:A→ B→ Prop) (K:Nat):Prop:=
 ∃ C t m S P Z:Nat,rows.Nodup∧y74 rows cols p C∧
   2*cols.length*C≤ t*t∧
   count rows (fun i=>2≤ rowSize cols p i)≤ S∧
   (∀ x:Nat,m< x→ count rows (fun i=>x≤ rowSize cols p i)*x≤ P)∧
   (∀ i∈ rows,rowSize cols p i≤ Z)∧
   S*(m*m)+2*t*P+2*cols.length*Z≤ K
lemma z393 (xs:List X) (rows:List A) (cols:List B) (π:X→ B)
   (w:Nat) (hn:cols.Nodup) (hs: ∀ x∈ xs,π x∈ cols)
   (hw: ∀ i∈ cols,multp xs π i≤ w)
   {p:A→ B→ Prop} {K:Nat} (h:Profile rows cols p K):
   pairs xs (fun x y=>Common rows p (π x) (π y))≤ xs.length*w+w*(w*K):=by
 obtain ⟨C,t,m,S,P,Z,hr,hc,ht,hS,hP,hZ,hbudget⟩:=h
 let rel:=fun i j=>i≠ j∧Common rows p i j
 have he:pairs xs (fun x y=>π x=π y)≤ xs.length*w:=by
   rw [← const]
   apply mono
   intro x hx
   apply Nat.le_trans _ (hw _ (hs x hx))
   exact z66 xs fun y _ hy=>hy.symm
 have hrel:pairs cols rel≤ K:=
   Nat.le_trans (z63 rows cols p C t m S P Z hr hc ht hS hP hZ) hbudget
 calc
   _≤ pairs xs (fun x y=>π x=π y∨rel (π x) (π y)):=
     z390 xs fun _ _ hxy=>Classical.or_iff_not_imp_left.mpr fun hne=>⟨hne,hxy⟩
   _≤ pairs xs (fun x y=>π x=π y)+pairs xs (fun x y=>rel (π x) (π y)):=
     z391 _ _ _
   _≤_:=Nat.add_le_add he
     (Nat.le_trans (z392 xs cols π w hn hs hw rel)
       (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrel)))
def Support (F:Frame I A X B) (h i:A):Prop:=
 h=i∨ ∃ l,F.owns l h∧F.owns l i
end E8.Marked
end

-- RectangleBridge
section
namespace E8.Rect
open Classical E8.Mixed
variable {α β:Type} {m r:Nat} {s:Scales}
lemma z396 (S:List α) (π:α→β) (p:β→ Prop):
   count (S.map π) p=count S (fun x=>p (π x)):=by
 induction S with
 | nil=>rfl
 | cons x S ih=>
   unfold count at*
   simp only [List.map_cons,total_cons,ih]
lemma z397 (xs:List α) (f:α→ Prop) [DecidablePred f]:
   count xs f=(xs.filter fun x=>decide (f x)).length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>
   unfold count at*
   by_cases h:f x
   · simp only [total_cons,z38 h,ih,List.filter_cons,decide_eq_true h,
       ↓reduceIte,List.length_cons,Nat.add_comm]
   · simp only [total_cons,z39 h,ih,List.filter_cons,decide_eq_false h,
       Bool.false_eq_true, ↓reduceIte,Nat.zero_add]
lemma z398 [DecidableEq α] (X:Finset α) (f:α→ Prop) [DecidablePred f]:
   count X.toList f=(X.filter f).card:=by
 rw [z397]
 have h:=List.filter_toFinset X.toList f
 rw [Finset.toList_toFinset] at h
 rw [h,List.toFinset_card_of_nodup (List.filter_sublist.nodup X.nodup_toList)]
noncomputable abbrev allRows (m:Nat):List (Fin m):=(Finset.univ:Finset (Fin m)).toList
noncomputable abbrev allSlots (m r:Nat):List (Slot m r):=(Finset.univ:Finset (Slot m r)).toList
variable {S:List (Slot m r)}
end E8.Rect
end

-- SelectRows
section
namespace E8.Bgt
open Classical E8.Mixed
noncomputable section
variable {q t:Nat}
def oSup (A:Side q t) (i j:Lab q):Prop:=
 i=j∨y11 A i j
lemma z403 (A:Side q t):Std.Symm (oSup A):=by
 constructor
 intro i j h
 rcases h with e | ⟨l,hne,hi,hj⟩
 · exact Or.inl e.symm
 · exact Or.inr ⟨l,hne.symm,hj,hi⟩
lemma z404 (A:Side q t) {i j:Lab q} (h:A.edges i j):
   oSup A i j:=by
 rcases h with ⟨l,_,hl⟩
 exact Or.inr ⟨l,(A.good l).ne hl,(A.edgeInside hl).1,(A.edgeInside hl).2⟩
lemma z405 (A:Side q t) {i j:Lab q} (h:oTip A i j):
   oSup A i j:=by
 rcases h with h | ⟨l,hl⟩
 · exact Or.inl h
 by_cases h:i=j
 · exact Or.inl h
 · exact Or.inr ⟨l,h,(A.tipInside h hl).1,(A.tipInside h hl).2⟩
lemma z406 (A:Side q t) {i j:Lab q} (h:A.tips i j):
   oTip A i j:=by
 rcases h with e | ⟨l,_,hl⟩
 · exact Or.inl e
 · exact Or.inr ⟨l,hl⟩
def y25 (q ell:Nat):Prop:=
 y54 q≤(ell:ℝ)∧(ell:ℝ)≤ ordR q^(1/2:ℝ)
def y93 (A:Side q t) (U:Finset (Lab q)) (i:Lab q):Nat:=
 (U.filter (oSup A i)).card
structure SelRows (A:Side q t):Prop where
 degree: ∀ i,y93 A Finset.univ i≤ y23 q
 codegree: ∀ i j,i≠ j→
   (Finset.univ.filter fun k=>oSup A i k∧oSup A j k).card≤ y0 q
 low: ∀ U,y25 q U.card→
   (Finset.univ.filter fun i=>2≤ y93 A U i).card≤ y65 q U.card
 high: ∀ U,y25 q U.card→ ∀ x:Nat,y0 q< x→
   ((Finset.univ.filter fun i=>x≤ y93 A U i).card:ℝ)*(x:ℝ)≤
     (U.card:ℝ)*ordR q^(1/1000:ℝ)
 tip: ∀ i,(Finset.univ.filter (oTip A i)).card≤ tipCut q
 tipRev: ∀ i,(Finset.univ.filter fun j=>oTip A j i).card≤ tipCut q
lemma z407 (U:Finset (Lab q)) (J:Lab q→ Lab q→ Prop) (i:Lab q):
   rowSize U.toList J i=(U.filter (J i)).card:=
 Rect.z398 U _
lemma z408 (A:Side q t) (U:Finset (Lab q)) (J:Lab q→ Lab q→ Prop)
   (hJ: ∀ i j,J i j→ oSup A i j) (i:Lab q):
   rowSize U.toList J i≤ y93 A U i:=by
 rw [z407]
 exact Finset.card_le_card (fun j hj=>by
   obtain ⟨hj,hij⟩:=Finset.mem_filter.mp hj
   exact Finset.mem_filter.mpr ⟨hj,hJ i j hij⟩)
lemma z409 (A:Side q t) (hA:SelRows A) (U:Finset (Lab q))
   (J:Lab q→ Lab q→ Prop) (hJ: ∀ i j,J i j→ oSup A i j) (i:Lab q):
   rowSize U.toList J i≤ y23 q:=by
 refine (z408 A U J hJ i).trans ?_
 exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans (hA.degree i)
lemma z410 (A:Side q t) (hA:SelRows A) (U:Finset (Lab q))
   (J:Lab q→ Lab q→ Prop) (hJ: ∀ i j,J i j→ oSup A i j):
   y74 (Rect.allRows (q^9)) U.toList J (y0 q):=by
 intro i _ j _ hne
 rw [Rect.z398 U]
 exact (Finset.card_le_card (fun k hk=>by
   obtain ⟨_,hi,hj⟩:=Finset.mem_filter.mp hk
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hJ i k hi,hJ j k hj⟩)).trans
     (hA.codegree i j hne)
lemma z411 (A:Side q t) (hA:SelRows A) (U:Finset (Lab q))
   (hu:y25 q U.card) (J:Lab q→ Lab q→ Prop)
   (hJ: ∀ i j,J i j→ oSup A i j) (x:Nat) (hx:y0 q< x):
   ((Mixed.count (Rect.allRows (q^9)) (fun i=>x≤ rowSize U.toList J i):Nat):ℝ)
     *(x:ℝ)≤(U.card:ℝ)*ordR q^(1/1000:ℝ):=by
 have hc:Mixed.count (Rect.allRows (q^9)) (fun i=>x≤ rowSize U.toList J i)
     ≤(Finset.univ.filter fun i=>x≤ y93 A U i).card:=by
   rw [Rect.z398 (Finset.univ:Finset (Lab q))]
   exact Finset.card_le_card (fun i hi=>by
     obtain ⟨_,hh⟩:=Finset.mem_filter.mp hi
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.trans (z408 A U J hJ i)⟩)
 exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg x)).trans
   (hA.high U hu x hx)
lemma z412 (A:Side q t) (hA:SelRows A) (U:Finset (Lab q))
   (hu:y25 q U.card) (num:SelNum q) (J:Lab q→ Lab q→ Prop)
   (hJ: ∀ i j,J i j→ oSup A i j)
   (Z:Nat) (hZ: ∀ i,rowSize U.toList J i≤ Z):
   ∃ K:Nat,Marked.Profile (Rect.allRows (q^9)) U.toList J K∧
     (K:ℝ)≤(U.card:ℝ)^2*y18 q+2*(U.card:ℝ)*(Z:ℝ):=by
 let L:=U.card
 let P:= ⌊(L:ℝ)*ordR q^(1/1000:ℝ)⌋₊
 let G:=Rect.allRows (q^9)
 have PP:(P:ℝ)≤(L:ℝ)*ordR q^(1/1000:ℝ):=by
   exact Nat.floor_le (by unfold ordR; positivity)
 have hq:1≤ q:=by have:=num.qLarge; omega
 refine ⟨y65 q L*(y0 q*y0 q)+2*y33 q L*P+2*L*Z, ?_, ?_⟩
 · refine ⟨y0 q,y33 q L,y0 q,y65 q L,P,Z,
     Finset.nodup_toList _,z410 A hA U J hJ,?_,?_,?_,fun i _=>hZ i,?_⟩
   · rw [Finset.length_toList]
     exact z377 hq hu.1 num.small
   · rw [Rect.z398 (Finset.univ:Finset (Lab q))]
     exact (Finset.card_le_card (fun i hi=>by
       obtain ⟨_,hh⟩:=Finset.mem_filter.mp hi
       exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.trans (z408 A U J hJ i)⟩)).trans
       (hA.low U hu)
   · intro x hx
     apply Nat.le_floor
     push_cast
     exact z411 A hA U hu J hJ x hx
   · simp [L]
 · exact z378 hq hu.1 PP
end
end E8.Bgt
end

-- SelectMixedArithmetic
section
namespace E8.Bgt
open Classical
noncomputable section
lemma mixCuts {q L:Nat} (h:SelNum q) (hL:(L:ℝ)≤ ordR q^(1/2:ℝ)):
   2*q*y0 q≤ vCut q∧8*q*L*y0 q≤ uCut q*uCut q:=by
 have hp:=z364 (q:=q) (by have:=h.qLarge; omega)
 have hc:(y0 q:ℝ)≤ ordR q^(5/1000:ℝ):=z374 hp.le
 constructor
 · have hh:2*(q:ℝ)*(y0 q:ℝ)≤(vCut q:ℝ):=by
     calc
       _≤2*(q:ℝ)*ordR q^(5/1000:ℝ):=by gcongr
       _≤_:=h.cutLow.trans (Nat.le_ceil _)
   exact_mod_cast hh
 · have hh:8*(q:ℝ)*(L:ℝ)*(y0 q:ℝ)≤(uCut q:ℝ)*(uCut q:ℝ):=by
     calc
       _≤8*(q:ℝ)*ordR q^(1/2:ℝ)*ordR q^(5/1000:ℝ):=by gcongr
       _≤_:=h.cutHigh.trans (mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _)
         (Real.rpow_nonneg hp.le _) (Nat.cast_nonneg _))
   exact_mod_cast hh
lemma z414 {q L:Nat} (h:SelNum q) (hq:0< q)
   (hL:repMin q≤(L:ℝ)):
   (↑(dyDep q*(dyDep q*
     (Mixed.budget (y2 hq L) / (y2 hq L).M)) ):ℝ)≤
     (L:ℝ)^2*y7 q / 2:=by
 let N:=ordR q
 let A:=N^(-1/10^11:ℝ)
 let ell:ℝ:=L
 let m:ℝ:=((q^9:Nat):ℝ)*((q^9:Nat):ℝ)
 let g:=Real.log N
 let d:ℝ:=tipCut q
 let v:ℝ:=vCut q
 let u:ℝ:=uCut q
 let p:ℝ:=2*y59 q
 let tt:ℝ:=dyDep q
 have hq1:1≤ q:=by omega
 have hp:0< N:=z364 hq1
 have hN:1≤ N:=z363 hq1
 have hm:0< m:=by dsimp [m]; positivity
 have hell:0≤ ell:=by dsimp [ell]; positivity
 have hg:1≤ g:=by dsimp [g,N]; linarith [h.logLarge]
 have hA:0≤ A:=Real.rpow_nonneg hp.le _
 have E:m=N^(9/5:ℝ):=by
   unfold m
   rw [z366, ← Real.rpow_add hp]
   congr 1
   norm_num
 have hD:d≤ N^y9:=z374 hp.le
 have hU:u≤2*N^(35/100:ℝ):=z367 (Real.one_le_rpow hN (by norm_num))
 have hV:v≤2*N^(12/100:ℝ):=z367 (Real.one_le_rpow hN (by norm_num))
 have hP:p≤4*N^(1/1000:ℝ):=by
   have hh:(y59 q:ℝ)≤2*N^(1/1000:ℝ):=
     z367 (Real.one_le_rpow hN (by norm_num))
   dsimp [p]
   linarith only [hh]
 have hG:(y87 q:ℝ)≤4*g:=z371 hq1 h.logLarge
 have hT:tt≤3*g:=z372 hq1 h.logLarge
 have hmain:N*d*d≤ m*A:=by
   calc
     _≤ N*(N^y9)*(N^y9):=by gcongr
     _=N^(1+y9+y9):=by
       conv_lhs=>lhs; lhs; rw [← Real.rpow_one N]
       exact z369 hp
     _≤ N^(9/5+(-1/10^11):ℝ):=
       Real.rpow_le_rpow_of_exponent_le hN (by norm_num [y9])
     _=_:=by rw [Real.rpow_add hp, ← E]
 have hlA (x:ℝ) (hx:x≤1/2-y8+(-1/10^11)):N^x≤ ell*A:=by
   calc
     _≤ N^(1/2-y8+(-1/10^11)):=Real.rpow_le_rpow_of_exponent_le hN hx
     _=N^(1/2-y8)*A:=Real.rpow_add hp (1/2-y8) (-1/10^11:ℝ)
     _≤_:=mul_le_mul_of_nonneg_right hL hA
 have huv:u*v≤4*(ell*A):=by
   calc
     _≤(2*N^(35/100:ℝ))*(2*N^(12/100:ℝ)):=by gcongr
     _=4*(N^(35/100:ℝ)*N^(12/100:ℝ)):=by ring
     _≤_:=by
       rw [z368 hp]
       exact mul_le_mul_of_nonneg_left (hlA _ (by norm_num [y8])) (by norm_num)
 have hqd:(q:ℝ)*d≤ ell*A:=by
   calc
     _≤ N^(1/10:ℝ)*N^y9:=by rw [← z365]; gcongr
     _=N^(1/10+y9):=z368 hp
     _≤_:=hlA _ (by norm_num [y8,y9])
 have hqup:(q:ℝ)*u*p≤8*(ell*A):=by
   calc
     _≤ N^(1/10:ℝ)*(2*N^(35/100:ℝ))*(4*N^(1/1000:ℝ)):=by
       rw [← z365]
       gcongr
     _=8*(N^(1/10:ℝ)*N^(35/100:ℝ)*N^(1/1000:ℝ)):=by ring
     _≤_:=by
       rw [z369 hp]
       exact mul_le_mul_of_nonneg_left (hlA _ (by norm_num [y8])) (by norm_num)
 have hraw:(Mixed.budget (y2 hq L):ℝ)≤ m*(2000*ell^2*g*A):=by
   simp only [Mixed.budget,y2,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
   change 4*(8*(N*(ell*d)*(ell*d)+m*(y87 q:ℝ)*
     (u*v*ell+8*ell*((q:ℝ)*d)))+m*(q:ℝ)*u*(p*ell))≤_
   have hmain':N*(ell*d)*(ell*d)≤ m*A*(ell^2):=by
     rw [show N*(ell*d)*(ell*d)=N*d*d*(ell^2) by ring]
     exact mul_le_mul_of_nonneg_right hmain (by positivity)
   have hsum:u*v*ell+8*ell*((q:ℝ)*d)≤12*(ell^2*A):=by
     have hh:=add_le_add (mul_le_mul_of_nonneg_right huv hell)
       (mul_le_mul_of_nonneg_left hqd (by positivity:0≤8*ell))
     linear_combination hh
   have hextra:m*(q:ℝ)*u*(p*ell)≤ m*(8*(ell*A))*ell:=by
     rw [show m*(q:ℝ)*u*(p*ell)=m*((q:ℝ)*u*p)*ell by ring]
     exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqup hm.le) hell
   have hc:0≤ u*v*ell+8*ell*((q:ℝ)*d):=by dsimp [u,v,d,ell]; positivity
   have hc':0≤(y87 q:ℝ):=Nat.cast_nonneg _
   have hg':0≤ g:=by linarith
   have hsum':=mul_le_mul (mul_le_mul_of_nonneg_left hG hm.le) hsum hc (by positivity:0≤ m*(4*g))
   have hfactor:=mul_le_mul_of_nonneg_left hg
     (show 0≤64*m*ell^2*A by positivity)
   have hmon:0≤ m*ell^2*g*A:=by positivity
   nlinarith only [hmain',hsum',hextra,hfactor,hmon]
 have hdiv:((Mixed.budget (y2 hq L)/(y2 hq L).M:Nat):ℝ)≤
     2000*ell^2*g*A:=by
   have hb:=Nat.div_mul_le_self (Mixed.budget (y2 hq L)) (y2 hq L).M
   have hc:((Mixed.budget (y2 hq L)/(y2 hq L).M:Nat):ℝ)*m≤
       (Mixed.budget (y2 hq L):ℝ):=by
     simpa only [m,y2,Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr hb
   apply le_of_mul_le_mul_right _ hm
   exact hc.trans (by rw [mul_comm]; exact hraw)
 push_cast
 change tt*(tt*((Mixed.budget (y2 hq L)/(y2 hq L).M:Nat):ℝ))≤_
 calc
   _≤(3*g)*((3*g)*(2000*ell^2*g*A)):=by gcongr
   _=(ell^2 / 2)*(36000*(g^3)*A):=by ring
   _≤(ell^2 / 2)*(100000*(g^3)*A):=by (gcongr; norm_num)
   _≤_:=by
     have hfinal:100000*(g^3)*A≤ y7 q:=by
       dsimp [g,A,y7,N]
       rw [← Real.rpow_natCast]
       exact h.mixed
     have hu:=mul_le_mul_of_nonneg_left hfinal (show 0≤ ell^2 / 2 by positivity)
     nlinarith only [hu]
end
end E8.Bgt
end

-- Wedge
section
namespace E8.Wedge
open Mixed Marked Bgt Finset
open scoped Classical
noncomputable section
variable {q t:ℕ}
def labels (R:Finset (Vert q)) (π:Vert q→ Lab q):List (Lab q):=
 (R.image π).toList
def rows (q:ℕ):List (Lab q):=(univ:Finset (Lab q)).toList
def support (A:Side q t) (i j:Lab q):Prop:=
 i=j∨y11 A i j
@[simp] theorem z415 (R:Finset (Vert q)) (π:Vert q→ Lab q):
   (labels R π).Nodup:=nodup_toList _
@[simp] theorem z416 (q:ℕ):(rows q).Nodup:=nodup_toList _
@[simp] theorem z417 {R:Finset (Vert q)} {π:Vert q→ Lab q} {i:Lab q}:
   i∈ labels R π↔ ∃ x∈ R,π x=i:=by
 simp only [labels,mem_toList,mem_image]
@[simp] theorem z418 (i:Lab q):i∈ rows q:=
 mem_toList.mpr (mem_univ i)
lemma z419 {α:Type} (R:Finset α) (f:α→ℕ):
   total R.toList f= ∑ x∈ R,f x:=by
 have he (xs:List α):total xs f=(xs.map f).sum:=by
   induction xs with
   | nil=>rfl
   | cons x xs ih=>simp only [total_cons,List.map_cons,List.sum_cons,ih]
 rw [he]
 change (R.toList.map f).sum=(R.val.map f).sum
 rw [← Finset.coe_toList]
 rfl
lemma z420 (R:Finset (Vert q)) (p:Vert q→ Vert q→ Prop):
   ((R×ˢ R).filter (fun z=>p z.1 z.2)).card=pairs R.toList p:=by
 rw [card_filter,sum_product]
 simp only [pairs,Mixed.count,z419,bit]
lemma z421 (R:Finset (Vert q)) (p:Vert q→ Vert q→ Prop):
   (events R p).card≤ pairs R.toList p:=by
 rw [← z420]
 exact card_le_card (fun _ hz=>
   mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩)
lemma z423 {A:Side q t} {R:Finset (Vert q)}
   (hi:Set.InjOn A.label (R:Set (Vert q))) (i:Lab q):
   multp R.toList A.label i≤1:=by
 rw [z326]
 apply Finset.card_le_one.mpr
 intro x hx y hy
 exact hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
   ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
lemma z424 {A:Side q t} {i j:Lab q} (h:y11 A i j):
   y11 A j i:=by
 obtain ⟨l,hij,hi,hj⟩:=h
 exact ⟨l,hij.symm,hj,hi⟩
lemma z425 {A:Side q t} {R:Finset (Vert q)} {K:ℕ}
   (hr:Set.InjOn A.label (R:Set (Vert q)))
   (hw:Profile (rows q) (labels R A.label) (support A) K):
   (events R (y24 A)).card≤ R.card+K:=by
 have hs: ∀ x∈ R.toList,A.label x∈ labels R A.label:=
   fun x hx=>z417.mpr ⟨x,mem_toList.mp hx,rfl⟩
 have h:=z393 R.toList (rows q) (labels R A.label) A.label 1 (z415 _ _)
   hs (fun j _=>z423 hr j) hw
 simp only [Finset.length_toList,Nat.one_mul,Nat.mul_one] at h
 apply (z421 _ _).trans ((z390 _ ?_).trans h)
 intro x y he
 rcases he with he | ⟨u,h₁,h₂⟩
 · exact ⟨A.label x,z418 _,Or.inl rfl,Or.inr he⟩
 · exact ⟨u,z418 _,Or.inr (z424 h₁),Or.inr h₂⟩
lemma z426 {A B:Side q t} {R:Finset (Vert q)} {w KE KT:ℕ}
   (hcap: ∀ y∈ R,count B R (B.label y)≤2*w)
   (hE:Profile (rows q) (labels R B.label) (fun i j=>B.edges j i) KE)
   (hT:Profile (rows q) (labels R B.label) (fun i j=>B.tips j i) KT):
   (events R (A.frame B).opposite).card≤2*(R.card*(2*w))+(2*w)^2*(KE+KT):=by
 have hs: ∀ x∈ R.toList,B.label x∈ labels R B.label:=
   fun x hx=>z417.mpr ⟨x,mem_toList.mp hx,rfl⟩
 have hc: ∀ i∈ labels R B.label,multp R.toList B.label i≤2*w:=by
   intro i hi
   obtain ⟨x,hx,rfl⟩:=z417.mp hi
   rw [z326]
   exact hcap x hx
 let E y z:= ∃ i,B.edges (B.label y) i∧B.edges (B.label z) i
 let T y z:= ∃ i,B.tips (B.label y) i∧B.tips (B.label z) i
 have hEE:=z393 R.toList (rows q) (labels R B.label) B.label (2*w) (z415 _ _) hs hc hE
 have hTT:=z393 R.toList (rows q) (labels R B.label) B.label (2*w) (z415 _ _) hs hc hT
 have h₁:pairs R.toList E≤ R.toList.length*(2*w)+(2*w)*((2*w)*KE):=
   (z390 _ (by rintro x y ⟨i,hx,hy⟩; exact ⟨i,z418 _,hx,hy⟩)).trans hEE
 have h₂:pairs R.toList T≤ R.toList.length*(2*w)+(2*w)*((2*w)*KT):=
   (z390 _ (by rintro x y ⟨i,hx,hy⟩; exact ⟨i,z418 _,hx,hy⟩)).trans hTT
 calc
   _≤ pairs R.toList (fun x y=>E x y∨T x y):=z421 _ _
   _≤_:=z391 _ _ _
   _≤_:=Nat.add_le_add h₁ h₂
   _=_:=by rw [Finset.length_toList]; ring
lemma z427 {A B:Side q t} {R:Finset (Vert q)} {j KE KT:ℕ}
   (hcap: ∀ y∈ R,count B R (B.label y)<2*2^j)
   (hE:Profile (rows q) (labels R B.label) (fun i j=>B.edges j i) KE)
   (hT:Profile (rows q) (labels R B.label) (fun i j=>B.tips j i) KT):
   (events R (A.frame B).opposite).card≤2*(R.card*(2*2^j))+(2*2^j)^2*(KE+KT):=
 z426 (fun y hy=>(hcap y hy).le) hE hT
lemma z428 {A:Side q t} {R:Finset (Vert q)} {r:ℕ}
   (hcap: ∀ i,count A R i≤ r):
   R.card≤ r*(labels R A.label).length∧(labels R A.label).length≤ R.card:=by
 refine ⟨?_,by simpa only [labels,length_toList] using (card_image_le (s:=R) (f:=A.label))⟩
 unfold labels
 rw [Finset.length_toList]
 have h: ∑ i∈ R.image A.label,count A R i=R.card:=by
   simp only [Bgt.count,sum_card_fiberwise_eq_card_filter]
   apply congrArg Finset.card
   ext x
   simp only [mem_filter,mem_image]
   exact ⟨fun h=>h.1,fun hx=>⟨hx,x,hx,rfl⟩⟩
 rw [← h,Nat.mul_comm]
 exact (Finset.sum_le_sum (fun i _=>hcap i)).trans_eq (by simp)
end
end E8.Wedge
end

-- Transport
section
namespace E8.Trsp
open scoped Classical
variable {A B C I:Type*} [Fintype A] [Fintype B] [Fintype C]
noncomputable def bad (P:A→ Prop):Finset A:=Finset.univ.filter P
@[simp] theorem mem_bad (P:A→ Prop) (a:A):a∈ bad P↔ P a:=by
 simp [bad]
lemma z429 (e:A ≃ B) (P:B→ Prop):
   (bad (fun a=>P (e a))).card=(bad P).card:=by
 refine Finset.card_bij' (fun a _=>e a) (fun b _=>e.symm b) ?_ ?_ ?_ ?_
 · simp
 · intro b hb
   simpa using hb
 · simp
 · simp
lemma z430 (P:A→ B→ Prop):
   (bad (fun x:A× B=>P x.1 x.2)).card=
     ∑ a:A,(bad (P a)).card:=by
 let S:=bad (fun x:A× B=>P x.1 x.2)
 rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=Finset.univ)
   (fun _ _=>Finset.mem_univ _)]
 refine Finset.sum_congr rfl fun a _=>?_
 refine Finset.card_bij' (fun x _=>x.2) (fun b _=>(a,b)) ?_ ?_ ?_ ?_
 · intro x hx
   simp only [Finset.mem_filter,mem_bad] at hx
   rw [← hx.2]
   simpa using hx.1
 · intro b hb
   simpa using hb
 · intro x hx
   simp only [Finset.mem_filter] at hx
   exact Prod.ext hx.2.symm rfl
 · simp
lemma z431 (P:A→ Prop):
   (bad (fun x:A× B=>P x.1)).card=(bad P).card*Fintype.card B:=by
 have he:bad (fun x:A× B=>P x.1)=(bad P)×ˢ (Finset.univ:Finset B):=by
   ext x; simp
 rw [he,Finset.card_product,Finset.card_univ]
lemma z432 (G:A→ Prop) (P:A→ B→ Prop) {D E K:ℕ}
   (houter:D*(bad (fun a=>¬ G a)).card≤ E*Fintype.card A)
   (hinner: ∀ a,G a→ D*(bad (P a)).card≤ K*Fintype.card B):
   D*(bad (fun x:A× B=>P x.1 x.2)).card≤(E+K)*Fintype.card (A× B):=by
 let P' (a:A) (b:B):=G a∧P a b
 let S:=bad (fun x:A× B=>¬ G x.1)
 let T:=bad (fun x:A× B=>P' x.1 x.2)
 have hc:(bad (fun x:A× B=>P x.1 x.2)).card≤ S.card+T.card:=by
   refine (Finset.card_le_card ?_).trans (Finset.card_union_le S T)
   intro x hx
   rw [mem_bad] at hx
   simp only [S,T,Finset.mem_union,mem_bad,P']
   by_cases h:G x.1<;> simp [h,hx]
 have hs:D*S.card≤ E*Fintype.card (A× B):=by
   dsimp only [S]
   rw [z431 (fun a:A=>¬ G a),Fintype.card_prod, ← Nat.mul_assoc, ← Nat.mul_assoc]
   exact Nat.mul_le_mul_right _ houter
 have hi: ∀ a,D*(bad (P' a)).card≤ K*Fintype.card B:=by
   intro a
   by_cases h:G a
   · simpa [P',h] using hinner a h
   · simp [P',h,bad]
 have ht:D*T.card≤ K*Fintype.card (A× B):=by
   dsimp only [T]
   rw [z430,Finset.mul_sum,Fintype.card_prod]
   refine (Finset.sum_le_sum (fun a _=>hi a)).trans_eq ?_
   simp [Nat.mul_left_comm]
 exact (Nat.mul_le_mul_left D hc).trans (by rw [Nat.mul_add,Nat.add_mul]; exact Nat.add_le_add hs ht)
lemma z433 (e:A ≃ B) (P:B→ Prop) {D E:ℕ}
   (h:D*(bad (fun a=>P (e a))).card≤ E*Fintype.card A):
   D*(bad P).card≤ E*Fintype.card B:=by
 rwa [z429,Fintype.card_congr e] at h
lemma z434 [Fintype I] (P:I→ A→ Prop) {D E:ℕ}
   (h: ∀ i,D*(bad (P i)).card≤ E*Fintype.card A):
   D*(bad (fun a=>∃ i,P i a)).card≤(Fintype.card I*E)*Fintype.card A:=by
 have hc:(bad (fun a=>∃ i,P i a)).card≤ ∑ i:I,(bad (P i)).card:=by
   have he:bad (fun a=>∃ i,P i a)=Finset.univ.biUnion (fun i=>bad (P i)):=by
     ext a; simp
   rw [he]
   exact Finset.card_biUnion_le
 refine (Nat.mul_le_mul_left D hc).trans ?_
 rw [Finset.mul_sum]
 exact (Finset.sum_le_sum (fun i _=>h i)).trans_eq (by simp [Nat.mul_assoc])
end E8.Trsp
end

-- ProjectionTransport
section
namespace E8.Bgt
open scoped Classical
abbrev BDraw (q t:ℕ):=Fin t→ Equiv.Perm (Lab q)
abbrev y4 (q:ℕ):=Vert q ≃ Lab q× Fin q
abbrev y3 (q:ℕ):=Equiv.Perm (Lab q× Fin q)
abbrev y55 (q t:ℕ):=(BDraw q t× BDraw q t)× y4 q
def y51 (q t:ℕ):y55 q t× y3 q ≃ Sample q t where
 toFun x:=((x.1.1.1,x.1.2),(x.1.1.2,x.1.2.trans x.2))
 invFun x:=(((x.1.1,x.2.1),x.1.2),x.1.2.symm.trans x.2.2)
 left_inv x:=by ext<;> simp
 right_inv x:=by ext<;> simp
@[simp] theorem z435 {q t:ℕ} (x:y55 q t× y3 q):
   (y51 q t x).1.1=x.1.1.1:=rfl
@[simp] theorem z436 {q t:ℕ} (x:y55 q t× y3 q):
   (y51 q t x).2.1=x.1.1.2:=rfl
@[simp] theorem z437 {q t:ℕ} (x:y55 q t× y3 q)
   (v:Vert q):(y51 q t x).1.2 v=x.1.2 v:=rfl
@[simp] theorem z438 {q t:ℕ} (x:y55 q t× y3 q)
   (v:Vert q):(y51 q t x).2.2 v=x.2 (x.1.2 v):=rfl
lemma z439 {q t D E K:ℕ} (G:y55 q t→ Prop) (P:Sample q t→ Prop)
   (houter:D*(Trsp.bad (fun a=>¬ G a)).card≤ E*Fintype.card (y55 q t))
   (hinner: ∀ a,G a→ D*(Trsp.bad fun p=>P (y51 q t (a,p))).card≤
       K*Fintype.card (y3 q)):
   D*(Trsp.bad P).card≤(E+K)*Fintype.card (Sample q t):=
 Trsp.z433 (y51 q t) P
   (Trsp.z432 G (fun a p=>P (y51 q t (a,p))) houter hinner)
lemma z440 {q t D E F:ℕ} (G H:BDraw q t→ Prop)
   (hG:D*(Trsp.bad (fun a=>¬ G a)).card≤ E*Fintype.card (BDraw q t))
   (hH:D*(Trsp.bad (fun a=>¬ H a)).card≤ F*Fintype.card (BDraw q t)):
   D*(Trsp.bad (fun a:y55 q t=>¬ (G a.1.1∧H a.1.2))).card≤
     (E+F)*Fintype.card (y55 q t):=by
 let ba:=Trsp.bad (fun a:BDraw q t× BDraw q t=>¬ G a.1)
 let bb:=Trsp.bad (fun a:BDraw q t× BDraw q t=>¬ H a.2)
 have he:Trsp.bad (fun a:BDraw q t× BDraw q t=>¬ (G a.1∧H a.2))=
     ba∪bb:=by
   ext a; simp only [Trsp.mem_bad,Finset.mem_union,ba,bb]; tauto
 have hba:ba.card=(Trsp.bad (fun a=>¬ G a)).card*Fintype.card (BDraw q t):=
   Trsp.z431 (fun a=>¬ G a)
 have hbb:bb.card=(Trsp.bad (fun a=>¬ H a)).card*Fintype.card (BDraw q t):=
   (Trsp.z429 (Equiv.prodComm _ _) (fun a:BDraw q t× BDraw q t=>¬ H a.2)).symm.trans
     (Trsp.z431 (fun a=>¬ H a))
 have hb:D*(Trsp.bad (fun a:BDraw q t× BDraw q t=>¬ (G a.1∧H a.2))).card≤
       (E+F)*Fintype.card (BDraw q t× BDraw q t):=by
   rw [he,Fintype.card_prod]
   refine (Nat.mul_le_mul_left D (Finset.card_union_le ba bb)).trans ?_
   rw [hba,hbb,Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,Nat.add_mul]
   rw [Nat.add_mul]
   exact Nat.add_le_add (Nat.mul_le_mul_right _ hG) (Nat.mul_le_mul_right _ hH)
 rw [Trsp.z431 (fun a:BDraw q t× BDraw q t=>¬ (G a.1∧H a.2)),
   Fintype.card_prod, ← Nat.mul_assoc, ← Nat.mul_assoc]
 exact Nat.mul_le_mul_right _ hb
end E8.Bgt
end

-- JointRectangles
section
namespace E8.Bgt
open Classical E8.Rect E8.Mixed
noncomputable section
def y13 (q:ℕ) (lengths:Finset ℕ) (scale:ℕ→ Scales)
   (a b:Lab q→ Lab q→ Prop):Finset (y3 q):=
 lengths.biUnion fun L=>exceptions (scale L) q a b (dyDep q)
lemma z442 {q:ℕ} (hq:2≤ q) {scale:Scales}
   (h:Compatible scale (q^9) q):
   (q*q)*(q^10+1)*((q^9+1)*(q^9+1)+dyDep q*dyDep q)≤
     penalty scale:=by
 have hp:0< q:=by omega
 have hm:q^9≤ q^10:=Nat.pow_le_pow_right hp (by decide)
 have hw:q^10+1≤ q^11:=by
   calc
     _≤ q^10*2:=by rw [Nat.mul_two]; have hpos:0< q^10:=Nat.pow_pos hp; omega
     _≤ q^10*q:=Nat.mul_le_mul_left _ hq
     _=q^11:=(Nat.pow_succ q 10).symm
 have hk:dyDep q≤ q^11:=by
   unfold dyDep
   exact Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self _) 1) hw
 have hb:(q^9*q^9)^7≤ penalty scale:=Nat.pow_le_pow_left h.log _
 have hs:(q^9+1)*(q^9+1)+dyDep q*dyDep q≤ q^23:=by
   have hsum:=Nat.add_le_add
     (Nat.mul_le_mul (Nat.le_trans (Nat.add_le_add_right hm 1) hw) (Nat.le_trans (Nat.add_le_add_right hm 1) hw))
     (Nat.mul_le_mul hk hk)
   refine hsum.trans ?_
   calc
     _=q^22*2:=by rw [← Nat.pow_add,Nat.mul_two]
     _≤ q^22*q:=Nat.mul_le_mul_left _ hq
     _=q^23:=(Nat.pow_succ q 22).symm
 calc
   _≤(q*q)*q^11*q^23:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) hs
   _=q^36:=by
     conv_lhs=>lhs; lhs; rw [← Nat.pow_two]
     rw [← Nat.pow_add, ← Nat.pow_add]
   _≤(q^9*q^9)^7:=by
     rw [← Nat.pow_add, ← Nat.pow_mul]
     exact Nat.pow_le_pow_right hp (by decide)
   _≤_:=hb
lemma z443 {q:ℕ} (hq:2≤ q)
   (lengths:Finset ℕ) (hlen:lengths.card≤ q^10+1) (scale:ℕ→ Scales)
   (h: ∀ L∈ lengths,Compatible (scale L) (q^9) q)
   (a b:Lab q→ Lab q→ Prop):
   q^2*(y13 q lengths scale a b).card≤ Fintype.card (y3 q):=by
 let E:=(q^9+1)*(q^9+1)+dyDep q*dyDep q
 have hE:0< E:=by unfold E; exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _
 let M:=q^10+1
 have hm:0< M:=Nat.succ_pos _
 let A:=Fintype.card (y3 q)
 let f:=fun L=>exceptions (scale L) q a b (dyDep q)
 have bound: ∀ L∈ lengths,M*(q^2)*(f L).card≤ A:=by
   intro L hL
   apply Nat.le_of_mul_le_mul_left _ hE
   calc
     _=(q*q*M*E)*(f L).card:=by rw [Nat.pow_two]; ac_rfl
     _≤ penalty (scale L)*(f L).card:=
       Nat.mul_le_mul_right _ (z442 hq (h L hL))
     _≤_:=z346 (scale L) (h L hL) a b _
 exact z338 lengths f M _ _ hm hlen bound
lemma z444 {q:ℕ} (hq:2≤ q)
   (lengths:Finset ℕ) (hlen:lengths.card≤ q^10+1) (scale:ℕ→ Scales)
   (h: ∀ L∈ lengths,Compatible (scale L) (q^9) q)
   (a b:Lab q→ Lab q→ Prop):
   q^2*(Trsp.bad (fun σ:y3 q=>σ.symm∈ y13 q lengths scale b a)).card
     ≤ Fintype.card (y3 q):=by
 let e:y3 q ≃ y3 q:=⟨Equiv.symm,Equiv.symm,
   fun x=>x.symm_symm,fun x=>x.symm_symm⟩
 have hh:Trsp.bad (fun σ:y3 q=>σ∈ y13 q lengths scale b a)=
     y13 q lengths scale b a:=by ext σ; simp
 rw [show (fun σ:y3 q=>σ.symm∈ y13 q lengths scale b a)=
   (fun σ=>e σ∈ y13 q lengths scale b a) from rfl,Trsp.z429,hh]
 exact z443 hq lengths hlen scale h b a
end
end E8.Bgt
end

-- JointSelect
section
namespace E8.Bgt
open Classical E8.Rect
noncomputable section
def y31 {q t s:ℕ} (H:Source q s) (f:BDraw q t)
   (i j:Lab q):Prop:=
 i=j∨ ∃ l,Constr.paintTip (fun k=>f l (Fin.castLEEmb H.fits k)) H.tip i j
@[simp] theorem z446 {q t s:ℕ} (H:Source q s) (a:Draw q t):
   y31 H a.1=oTip (sheet H a).family:=rfl
@[simp] theorem z447 {q:ℕ} (a:y4 q) (σ:y3 q):
   y32 a (a.trans σ)=σ:=by
 apply Equiv.ext
 intro x
 simp [y32]
@[simp] theorem z448 {q:ℕ} (a:y4 q) (σ:y3 q):
   y32 (a.trans σ) a=σ.symm:=by
 apply Equiv.ext
 intro x
 simp [y32]
def y85 (q:ℕ):=(Finset.range (size q+1)).erase 0
def y66 {q t s:ℕ} (H:Source q s) (hq:0< q)
   (f g:BDraw q t):Finset (y3 q):=
 y13 q (y85 q) (y2 hq)
   (y31 H f) (y31 H g)
lemma z449 {q t s:ℕ} (H:Source q s) (hq:0< q)
   (f g:BDraw q t) {σ:y3 q} (h:σ∉ y66 H hq f g)
   {L:ℕ} (hL:0< L) (hsize:L≤ size q):
   σ∉ exceptions (y2 hq L) q (y31 H f) (y31 H g) (dyDep q):=by
 intro hf
 exact h (Finset.mem_biUnion.mpr ⟨L,Finset.mem_erase.mpr ⟨hL.ne',Finset.mem_range.mpr (by omega)⟩,hf⟩)
lemma z450 {q:ℕ} (hq:0< q):
   (y85 q).card≤ q^10+1:=by
 refine (Finset.card_erase_le).trans ((Finset.card_range _).trans_le ?_)
 exact Nat.add_le_add_right ((z355 hq).2.trans (Nat.pow_le_pow_right hq (by decide))) _
lemma z451 {q t s:ℕ} (H:Source q s) (hq:2≤ q) (f g:BDraw q t):
   q^2*(y66 H (show 0< q by omega) f g).card≤ Fintype.card (y3 q):=
 z443 hq _ (z450 (by omega)) _
   (fun L hL=>z358 (by omega) (Nat.pos_of_ne_zero (Finset.mem_erase.mp hL).1)) _ _
lemma z452 {q t s:ℕ} (H:Source q s) (hq:2≤ q) (f g:BDraw q t):
   q^2*(Trsp.bad (fun σ:y3 q=>σ.symm∈
     y66 H (show 0< q by omega) g f)).card≤ Fintype.card (y3 q):=
 z444 hq _ (z450 (by omega)) _
   (fun L hL=>z358 (by omega) (Nat.pos_of_ne_zero (Finset.mem_erase.mp hL).1)) _ _
lemma z453 {q t s:ℕ} (H:Source q s)
   (hq:400≤ q) (hlog:3000< Real.log (ordR q)) (ps:List (Split t))
   (a:y55 q t) (σ:y3 q)
   (hproj:σ∉ y36 q (size q) (size q / 4))
   (hcontrols:MarkControls (sheet H (a.1.1,a.2)).family (sheet H (a.1.2,a.2.trans σ)).family)
   (hcontrols':MarkControls (sheet H (a.1.2,a.2.trans σ)).family (sheet H (a.1.1,a.2)).family):
   test (sheet H (y51 q t (a,σ)).1).family
     (sheet H (y51 q t (a,σ)).2).family ps .select:=by
 have hc:=z356 H (a.1.1,a.2) (a.1.2,a.2.trans σ) hq
   (by simpa only [z447] using hproj)
 exact z333 (by omega) hlog (z265 H _) (z265 H _) hc
   (z388 hcontrols ps) (z388 hcontrols' ps)
lemma z454 {q t s:ℕ} (H:Source q s)
   (hq:400≤ q) (hlog:3000< Real.log (ordR q))
   (G:BDraw q t→ Prop) (E:ℕ)
   (hg:q^2*(Trsp.bad (fun a=>¬ G a)).card≤ E*Fintype.card (BDraw q t))
   (hScale:8*(E+E+3)≤ q^2)
   (complete: ∀ a:y55 q t,G a.1.1→ G a.1.2→ ∀ σ:y3 q,
     σ∉ y66 H (show 0< q by omega) a.1.1 a.1.2→
     σ.symm∉ y66 H (show 0< q by omega) a.1.2 a.1.1→
     let A:=(sheet H (y51 q t (a,σ)).1).family
     let B:=(sheet H (y51 q t (a,σ)).2).family
     MarkControls A B∧MarkControls B A)
   (ps:List (Split t)):rare H ps .select:=by
 let G':=fun a:y55 q t=>G a.1.1∧G a.1.2
 let P:=fun ω:Sample q t=>¬ test (sheet H ω.1).family (sheet H ω.2).family ps .select
 have h:=z439 G' P (z440 G G hg hg) (K:=3) ?_
 · unfold rare
   have he:(Trsp.bad P).card=
       (Finset.univ.filter fun ω:Sample q t=>
         ¬ test (sheet H ω.1).family (sheet H ω.2).family ps .select).card:=by
     congr 1
     ext ω
     simp only [Trsp.mem_bad,Finset.mem_filter,Finset.mem_univ,true_and,P]
   rw [← he]
   apply Nat.le_of_mul_le_mul_left _ (show 0< E+E+3 by omega)
   rw [← Nat.mul_assoc,Nat.mul_comm (E+E+3) 8]
   exact (Nat.mul_le_mul_right _ hScale).trans h
 · intro a ha
   let C₁:=y36 q (size q) (size q / 4)
   let C₂:=y66 H (show 0< q by omega) a.1.1 a.1.2
   let C₃:=Trsp.bad (fun σ:y3 q=>σ.symm∈
     y66 H (show 0< q by omega) a.1.2 a.1.1)
   have hsub:Trsp.bad (fun p=>P (y51 q t (a,p)))⊆ C₁∪C₂∪C₃:=by
     intro σ hσ
     by_contra hn
     simp only [Finset.mem_union,not_or] at hn
     have hbad₃:=fun he=>hn.2 (Trsp.mem_bad _ _ |>.mpr he)
     obtain ⟨hAB,hBA⟩:=complete a ha.1 ha.2 σ hn.1.2 hbad₃
     exact (Trsp.mem_bad _ _ |>.mp hσ)
       (z453 H hq hlog ps a σ hn.1.1 hAB hBA)
   calc
     _≤ q^2*((C₁∪C₂)∪C₃).card:=
       Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
     _≤ q^2*(C₁.card+C₂.card+C₃.card):=
       Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans
         (Nat.add_le_add_right (Finset.card_union_le _ _) _))
     _≤_:=by
       rw [Nat.mul_add,Nat.mul_add]
       have h1:=z357 hq
       have h2:=z451 H (show 2≤ q by omega) a.1.1 a.1.2
       have h3:=z452 H (show 2≤ q by omega) a.1.1 a.1.2
       rw [show (3:ℕ)*Fintype.card (y3 q)=Fintype.card (y3 q)+
         Fintype.card (y3 q)+Fintype.card (y3 q) by omega]
       exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
end
end E8.Bgt
end

-- SelectLift
section
namespace E8.Bgt
open Classical E8.Mixed
noncomputable section
variable {q t s:Nat}
private theorem z455 (H:Source q s) (a:Draw q t)
   (htip: ∀ i j,H.tip i j↔ H.tip j i) (v w:Lab q):
   oTip (sheet H a).family v w↔ oTip (sheet H a).family w v:=by
 have move (v w:Lab q):oTip (sheet H a).family v w→
     oTip (sheet H a).family w v:=by
   rintro (e | ⟨l,e | ⟨i,j,hi,hj,he⟩⟩)
   · exact Or.inl e.symm
   · exact Or.inr ⟨l,Or.inl e.symm⟩
   · exact Or.inr ⟨l,Or.inr ⟨j,i,hj,hi,(htip i j).mp he⟩⟩
 exact ⟨move v w,move w v⟩
lemma y146 {A B:Side q t} {R:Finset (Vert q)} (num:SelNum q)
   (hR:rep A B R):repMin q≤(R.card:ℝ):=
 num.rep.trans hR.2.1
lemma z456 {A:Side q t} {R:Finset (Vert q)}
   (hA: ∀ i,count A Finset.univ i=q) (i:Lab q):
   count A R i≤ q:=
 (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ R))).trans_eq (hA i)
lemma z457 {A B:Side q t} {R:Finset (Vert q)}
   (num:SelNum q) (hR:rep A B R) {F:Side q t}
   (cap: ∀ i,count F R i≤ q):
   y25 q (R.image F.label).card:=by
 have hq:1≤ q:=by have:=num.qLarge; omega
 obtain ⟨hl,hu⟩:=Wedge.z428 cap
 rw [Wedge.labels,Finset.length_toList] at hl hu
 have hl':(R.card:ℝ)/q≤(R.image F.label).card:=by
   apply (div_le_iff₀ (show (0:ℝ)< q by exact_mod_cast (show 0< q by omega))).mpr
   rw [mul_comm]
   exact_mod_cast hl
 exact z373 hq ((by exact_mod_cast hR.2.2.1:(R.card:ℝ)≤ size q).trans
   (z380 hq)) (y146 num hR) hl' hu
lemma z458 {A:Side q t} (R:Finset (Vert q)):
   total (R.image A.label).toList (multp R.toList A.label)=R.card:=by
 have h:=z73 R.toList (R.image A.label).toList A.label (Finset.nodup_toList _)
   (fun x hx=>Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_toList.mp hx)))
   (fun _=>True)
 simp only [z38 True.intro,Nat.one_mul] at h
 rw [← h,Rect.z398 R]
 simp
lemma z459 (A:Side q t) (hA:SelRows A) (U:Finset (Lab q)) (i:Lab q):
   rowSize U.toList (oTip A) i≤ tipCut q:=by
 rw [z407]
 exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U))).trans (hA.tip i)
lemma z460 {A:Side q t} {R:Finset (Vert q)} {w:Nat}
   (num:SelNum q) (hq:0< q) (hA:SelRows A)
   (hwin:y25 q (R.image A.label).card) (hL:(R.card:ℝ)≤ ordR q^(1/2:ℝ))
   (hw:0< w) (hwq:w≤ q) (hb: ∀ j,count A R j≤ q)
   (hl: ∀ j∈ R.image A.label,w≤ count A R j)
   (hh: ∀ j∈ R.image A.label,count A R j≤2*w):
   Incidence (y2 hq R.card) (Rect.allRows (q^9)) (R.image A.label).toList
     (oTip A) (multp R.toList A.label) (y0 q) (y0 q) (y59 q) w:=by
 let U:=R.image A.label
 have hcut:=mixCuts num hL
 refine ⟨?_,?_,Finset.nodup_toList _,z410 A hA U _ (fun i j=>z405 A),
   ?_,?_,?_,?_,hw,hwq,?_,hcut.1,hcut.2,Nat.le_refl _⟩
 · intro i _
   exact z459 A hA U i
 · intro j _
   rw [Rect.z398 (Finset.univ:Finset (Lab q))]
   exact hA.tipRev _
 · rw [z458]
   exact Nat.le_refl _
 · intro i hi
   rw [z326]
   exact hl i (Finset.mem_toList.mp hi)
 · intro i hi
   rw [z326]
   exact hh i (Finset.mem_toList.mp hi)
 · intro i _
   rw [z326]
   exact hb _
 · intro x hx
   rw [Finset.length_toList]
   have h:=z411 A hA U hwin (oTip A) (fun i j=>z405 A) x hx
   have hc:ordR q^(1/1000:ℝ)≤(y59 q:ℝ):=Nat.le_ceil _
   have hh:=h.trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg U.card))
   rw [mul_comm (U.card:ℝ)] at hh
   exact_mod_cast hh
def y128 {A:Side q t} {R:Finset (Vert q)} {w:Nat}
   {hq:0< q}
   (bal: ∀ i,count A Finset.univ i=q)
   (h:Incidence (y2 hq R.card) (Rect.allRows (q^9)) (R.image A.label).toList
     (oTip A) (multp R.toList A.label) (y0 q) (y0 q) (y59 q) w):
   Lift (y2 hq R.card) (Finset.univ:Finset (Vert q)).toList R.toList (Lab q) where
 rows:=Rect.allRows (q^9)
 support:=(R.image A.label).toList
 proj:=A.label
 rel:=oTip A
 K:=y0 q
 m:=y0 q
 A:=y59 q
 w:=w
 projected:=fun _ _=>Finset.mem_toList.mpr (Finset.mem_univ _)
 occupied:=fun _ hx=>Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_toList.mp hx))
 supportDistinct:=Finset.nodup_toList _
 z265:=fun i _=>(z326 A Finset.univ i).trans_le (bal i).le
 base:=h
lemma z461 {R:Finset (Vert q)} {hq:0< q}
   (a:Lift (y2 hq R.card) (Finset.univ:Finset (Vert q)).toList R.toList (Lab q))
   (har:a.rows=Rect.allRows (q^9)) (u:Nat):
   (Rect.dyad a.rel (R.toList.map a.proj) u).card=a.size u:=by
 unfold Lift.size
 rw [har,Rect.z398 (Finset.univ:Finset (Lab q))]
 unfold Rect.dyad
 congr 1
 ext i
 simp only [Finset.mem_filter,Rect.z396]
 rw [z73 R.toList a.support a.proj a.supportDistinct a.occupied (a.rel i)]
 rfl
lemma z462 {R:Finset (Vert q)} {hq:0< q}
   (a b:Lift (y2 hq R.card) (Finset.univ:Finset (Vert q)).toList R.toList (Lab q))
   (π ρ:y4 q) (ha: ∀ x,a.proj x=(π x).1) (hb: ∀ x,b.proj x=(ρ x).1)
   (u v:Nat):
   a.joint b u v=Slots.rectangle (Rect.dyad a.rel (R.toList.map a.proj) u)
     (Rect.dyad b.rel (R.toList.map b.proj) v) (y32 π ρ):=by
 rw [← z348]
 unfold Lift.joint Mixed.rectangle
 rw [Rect.z398 (Finset.univ:Finset (Vert q))]
 congr 1
 ext x
 simp only [Finset.mem_filter,Rect.dyad,Finset.mem_univ,true_and,
   Rect.z396]
 unfold Lift.witness
 rw [ha x,hb x]
lemma z463 {R:Finset (Vert q)} {hq:0< q}
   (a b:Lift (y2 hq R.card) (Finset.univ:Finset (Vert q)).toList R.toList (Lab q))
   (π ρ:y4 q) (ha: ∀ x,a.proj x=(π x).1) (hb: ∀ x,b.proj x=(ρ x).1)
   (har:a.rows=Rect.allRows (q^9)) (hbr:b.rows=Rect.allRows (q^9))
   (hgood:y32 π ρ∉ Rect.exceptions (y2 hq R.card) q a.rel b.rel (dyDep q)):
   Lift.RectangleTail a b (dyDep q):=by
 intro u hu v hv
 have hh:=Rect.z347 (y2 hq R.card) a.rel b.rel (dyDep q)
   (y32 π ρ) hgood (R.toList.map a.proj) (R.toList.map b.proj) (by simp [y2]) (by simp [y2]) u hu v hv
 dsimp only at hh
 rw [← z462 a b π ρ ha hb u v,z461 a har u,z461 b hbr v] at hh
 exact hh
lemma z464 (H:Source q s) (a b:Draw q t) {R:Finset (Vert q)}
   (num:SelNum q) (hq:0< q) (hsym: ∀ i j,H.tip i j↔ H.tip j i)
   (hR:rep (sheet H a).family (sheet H b).family R)
   (f g:Nat)
   (ha:Incidence (y2 hq R.card) (Rect.allRows (q^9))
     (R.image (sheet H a).family.label).toList
     (oTip (sheet H a).family) (multp R.toList (sheet H a).family.label)
     (y0 q) (y0 q) (y59 q) f)
   (hb:Incidence (y2 hq R.card) (Rect.allRows (q^9))
     (R.image (sheet H b).family.label).toList
     (oTip (sheet H b).family) (multp R.toList (sheet H b).family.label)
     (y0 q) (y0 q) (y59 q) g)
   (hgood:y32 a.2 b.2∉ y66 H hq a.1 b.1):
   ((events R (y15 (sheet H a).family (sheet H b).family)).card:ℝ)≤ y26 R:=by
 let L:=R.card
 let a':=y128 (z265 H a) ha
 let b':=y128 (z265 H b) hb
 have hp:0< L:=R.card_pos.mpr hR.1
 have hr:R.toList.length<2^dyDep q:=by
   rw [Finset.length_toList]
   refine lt_of_le_of_lt (Finset.card_le_univ R) ?_
   simpa [dyDep] using (Nat.lt_log2_self (n:=q^10))
 have hg:=z449 H hq a.1 b.1 hgood hp hR.2.2.1
 have hTail:=z463 a' b' a.2 b.2 (fun _=>rfl) (fun _=>rfl) rfl rfl hg
 have hmix:=Lift.z79 a' b' (dyDep q) hr hTail
 have hw:Marked.pairs R.toList (y15 (sheet H a).family (sheet H b).family)≤
     dyDep q*(dyDep q*(Mixed.budget (y2 hq R.card)/(y2 hq R.card).M)):=by
   refine le_trans (Marked.z390 _ ?_) hmix
   intro x y he
   obtain ⟨z,hx,hy⟩:=he
   exact ⟨z,Finset.mem_toList.mpr (Finset.mem_univ _),
     (z455 H a hsym _ _).mp hx,(z455 H b hsym _ _).mp hy⟩
 have hcount:=(Wedge.z421 R _).trans hw
 apply (Nat.cast_le.mpr hcount).trans
 simpa only [y26,y7,y19,neg_div] using z414 num hq (y146 num hR)
lemma z465 (H:Source q s) (a b:Draw q t) {R:Finset (Vert q)}
   (num:SelNum q) (hq:0< q) (hsym: ∀ i j,H.tip i j↔ H.tip j i)
   (hA:SelRows (sheet H a).family) (hB:SelRows (sheet H b).family)
   (hR:rep (sheet H a).family (sheet H b).family R)
   (hgood:y32 a.2 b.2∉ y66 H hq a.1 b.1):
   ((events R (y15 (sheet H a).family (sheet H b).family)).card:ℝ)≤ y26 R:=by
 let A:=(sheet H a).family
 let B:=(sheet H b).family
 have balA:=z265 H a
 have balB:=z265 H b
 have capA: ∀ i,count A R i≤ q:=z456 balA
 have capB: ∀ i,count B R i≤ q:=z456 balB
 have hwA:=z457 num hR capA
 have hwB:=z457 num hR capB
 have hL:(R.card:ℝ)≤ ordR q^(1/2:ℝ):=
   (Nat.cast_le.mpr hR.2.2.1).trans (z380 hq)
 obtain ⟨j,hj,hjreg⟩:=hR.2.2.2.2
 have hAp (i:Lab q) (hi:i∈ R.image A.label):1≤ count A R i:=by
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hi
   exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩)
 have hAh (i:Lab q) (_hi:i∈ R.image A.label):count A R i≤2*1:=by
   rw [← z326]
   exact (Wedge.z423 hR.2.2.2.1 i).trans (by decide)
 have hbp (i:Lab q) (hi:i∈ R.image B.label):2^j≤ count B R i:=by
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hi
   exact (hjreg x hx).1
 have hbh (i:Lab q) (hi:i∈ R.image B.label):count B R i≤2*2^j:=by
   obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hi
   exact (hjreg x hx).2.le
 exact z464 H a b num hq hsym hR 1 (2^j)
   (z460 num hq hA hwA hL Nat.zero_lt_one hq capA hAp hAh)
   (z460 num hq hB hwB hL (Nat.pow_pos (by decide)) hj capB hbp hbh) hgood
end
end E8.Bgt
end

-- BaseLaw
section
namespace E8.RandB
open Finset
open scoped Classical
noncomputable section
variable {I Ω:Type} [Fintype I] [Fintype Ω]
def y27 (S:Finset I) (P:I→Ω→ Prop):Finset (I→Ω):=
 univ.filter fun f=>∀ i∈ S,P i (f i)
def event (P:Ω→ Prop):Finset Ω:=univ.filter P
@[simp] theorem mem_event {P:Ω→ Prop} {x:Ω}:x∈ event P↔ P x:=by
 simp [event]
lemma z466 (S:Finset I) (P:I→Ω→ Prop):
   (y27 S P).card=
     (∏ i∈ S,(event (P i)).card)*(Fintype.card Ω)^(Fintype.card I - S.card):=by
 let f:I→ Finset Ω:=fun i=>if i∈ S then event (P i) else univ
 have he:y27 S P=Fintype.piFinset f:=by
   ext x
   simp only [y27,event,mem_filter,mem_univ,true_and,Fintype.mem_piFinset,f]
   constructor
   · intro hx i
     by_cases h:i∈ S<;> simp [h,hx]
   · intro hx i hi
     have h:=hx i
     simp [hi] at h
     exact h
 rw [he,Fintype.card_piFinset]
 simp only [f,apply_ite card,card_univ,prod_ite,filter_mem_eq_inter,
   univ_inter,prod_const]
 have h:(univ.filter fun i=>i∉ S)=univ \ S:=by ext i; simp
 rw [h,card_sdiff_of_subset (subset_univ S),card_univ]
lemma z467 (S:Finset I) (P:I→Ω→ Prop) (den num:ℕ)
   (h: ∀ i∈ S,den*(event (P i)).card≤ num*Fintype.card Ω):
   den^S.card*(y27 S P).card≤
     num^S.card*Fintype.card (I→Ω):=by
 rw [z466, ← Nat.mul_assoc, ← prod_const (s:=S) den, ← prod_mul_distrib]
 calc
   _≤(∏ _i∈ S,num*Fintype.card Ω)*
         Fintype.card Ω^(Fintype.card I - S.card):=
     Nat.mul_le_mul_right _ (Finset.prod_le_prod (fun _ _=>Nat.zero_le _) h)
   _=_:=by
     rw [prod_const,Nat.mul_pow,Nat.mul_assoc, ← Nat.pow_add,
       Nat.add_sub_of_le (card_le_univ S),Fintype.card_pi]
     simp
def count (P:Ω→ Prop) (f:I→Ω):ℕ:=
 (univ.filter fun i=>P (f i)).card
lemma z468 (P:Ω→ Prop) (k num den:ℕ)
   (hP:den*(event P).card≤ num*Fintype.card Ω):
   den^k*(event fun f:I→Ω=>k≤ count P f).card≤
     (Fintype.card I).choose k*num^k*Fintype.card (I→Ω):=by
 let T:=(univ:Finset I).powersetCard k
 rw [← card_univ (α:=I), ← card_powersetCard,Nat.mul_assoc]
 refine E8.Trial.z242 _ T (fun S=>y27 S (fun _=>P))
   _ _ ?_ ?_
 · intro f hf
   have hf':k≤ count P f:=(mem_event (P:=fun f:I→Ω=>k≤ count P f)).mp hf
   obtain ⟨S,hs,hk⟩:=exists_subset_card_eq hf'
   refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,hk⟩,
     mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
   exact fun i hi=>(mem_filter.mp (hs hi)).2
 · intro S hS
   have hk:=(mem_powersetCard.mp hS).2
   rw [← hk]
   exact z467 _ _ den num (fun _ _=>hP)
lemma z469 (P:Ω→ Prop) (k:ℕ):
   2^k*(event fun f:I→Ω=>k≤ count P f).card≤
     (Fintype.card Ω+(event P).card)^Fintype.card I:=by
 let Z:Finset (I→Ω):=event fun f=>k≤ count P f
 have he (f:I→Ω):2^count P f= ∏ i:I,if P (f i) then 2 else 1:=by
   rw [prod_ite,prod_const]
   simp [count]
 calc
   _= ∑ _f∈ Z,2^k:=(Nat.mul_comm _ _).trans (sum_const_nat (fun _ _=>rfl)).symm
   _≤ ∑ f∈ Z,2^count P f:=
     sum_le_sum (fun f hf=>Nat.pow_le_pow_right (by decide)
       ((mem_event (P:=fun f:I→Ω=>k≤ count P f)).mp hf))
   _≤ ∑ f:I→Ω,2^count P f:=sum_le_sum_of_subset (subset_univ _)
   _= ∏ _i:I, ∑ x:Ω,if P x then 2 else 1:=by
     simp only [he]
     exact (Fintype.prod_sum (fun (_:I) (x:Ω)=>if P x then (2:ℕ) else 1)).symm
   _=_:=by
     rw [prod_const,card_univ]
     congr 1
     rw [sum_ite]
     have h:=calc
       (∑ _x∈ event P,(2:ℕ))=2*(event P).card:=by simp [Nat.mul_comm]
       _=(event P).card+(event P).card:=Nat.two_mul _
     have h':(univ.filter (fun x:Ω=>¬ P x)).card=
         Fintype.card Ω - (event P).card:=by
       rw [show (univ.filter (fun x:Ω=>¬ P x))=univ \ (event P) by
         ext x; simp [event]]
       rw [card_sdiff_of_subset (subset_univ _),card_univ]
     change (∑ _x∈ event P,(2:ℕ))+ ∑ _x∈ univ.filter (fun x:Ω=>¬ P x),1=_
     rw [h,sum_const_nat (fun _ _=>rfl),Nat.mul_one,h']
     have hc:(event P).card≤ Fintype.card Ω:=card_le_univ _
     omega
lemma z470 (P:Ω→ Prop) (k:ℕ) (μ:ℝ)
   (hΩ:0< Fintype.card Ω)
   (hμ:(Fintype.card I:ℝ)*(event P).card / Fintype.card Ω≤μ)
   (hk:2*μ≤(k:ℝ)):
   ((event fun f:I→Ω=>k≤ count P f).card:ℝ)≤
     (Fintype.card (I→Ω):ℝ)*Real.exp (-(μ / 4)):=by
 let b:=((event fun f:I→Ω=>k≤ count P f).card:ℝ)
 let A:=(Fintype.card Ω:ℝ)
 let p:=(event P).card / A
 have hA:0< A:=by dsimp [A]; exact_mod_cast hΩ
 have hp:0≤ p:=by positivity
 have hb:(2:ℝ)^k*b≤(A+(event P).card)^Fintype.card I:=by
   dsimp [A,b]
   exact_mod_cast z469 (I:=I) P k
 have hs:A+(event P).card=A*(1+p):=by
   dsimp [p]
   field_simp
 rw [hs,mul_pow] at hb
 have he:(1+p)^Fintype.card I≤ Real.exp μ:=by
   calc
     _≤(Real.exp p)^Fintype.card I:=pow_le_pow_left₀ (by positivity)
       (by simpa [add_comm] using Real.add_one_le_exp p) _
     _=Real.exp ((Fintype.card I:ℝ)*p):=(Real.exp_nat_mul _ _).symm
     _≤_:=Real.exp_le_exp.mpr (by dsimp [p,A]; rwa [← mul_div_assoc])
 have hk':(k:ℝ)*Real.log 2≥5 / 4*μ:=by
   have hlog:(5/8:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
   nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]
 have h2:(2:ℝ)^k=Real.exp ((k:ℝ)*Real.log 2):=by
   rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ)<2)]
 have hcard:(Fintype.card (I→Ω):ℝ)=A^Fintype.card I:=by
   rw [Fintype.card_pi,prod_const,card_univ,Nat.cast_pow]
 have hu:b*Real.exp ((k:ℝ)*Real.log 2)≤ A^Fintype.card I*Real.exp μ:=by
   rw [← h2,mul_comm b]
   exact hb.trans (mul_le_mul_of_nonneg_left he (by positivity))
 change b≤(Fintype.card (I→Ω):ℝ)*Real.exp (-(μ / 4))
 rw [hcard]
 apply le_of_mul_le_mul_right _ (Real.exp_pos ((k:ℝ)*Real.log 2))
 refine hu.trans ?_
 rw [mul_assoc, ← Real.exp_add]
 exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
end
end E8.RandB
end

-- RandomBase
section
namespace E8.RandB
open Finset
open scoped Classical
noncomputable section
variable {α I:Type} [Fintype I]
def supp (P:Finset α) (σ:Equiv.Perm α):Finset α:=P.image σ
@[simp] theorem z471 (P:Finset α) (σ:Equiv.Perm α):
   (supp P σ).card=P.card:=card_image_of_injective P σ.injective
@[simp] theorem z472 {P:Finset α} {σ:Equiv.Perm α} {a:α}:
   a∈ supp P σ↔σ.symm a∈ P:=by
 constructor
 · intro h
   obtain ⟨x,hx,he⟩:=mem_image.mp h
   rw [← he,σ.symm_apply_apply]
   exact hx
 · intro h
   exact mem_image.mpr ⟨σ.symm a,h,σ.apply_symm_apply a⟩
def y58 (P:Finset α) (a:α):Equiv.Perm α→ Prop:=fun σ=>a∈ supp P σ
def y16 (P:Finset α) (a b:α):Equiv.Perm α→ Prop:=
 fun σ=>a∈ supp P σ∧b∈ supp P σ
variable [Fintype α] in
lemma z473 (Q:Equiv.Perm α→ Prop):
   (event fun σ:Equiv.Perm α=>Q σ.symm).card=(event Q).card:=by
 refine card_bij' (fun σ _=>σ.symm) (fun σ _=>σ.symm) ?_ ?_ ?_ ?_
 · intro σ h
   exact mem_event.mpr ((mem_event (P:=fun σ:Equiv.Perm α=>Q σ.symm)).mp h)
 · intro σ h
   exact mem_event.mpr (by simpa using (mem_event (P:=Q)).mp h)
 · intro σ _
   simp
 · intro σ _
   simp
variable [Fintype α] in
lemma z474 (P:Finset α) (a:α):
   Fintype.card α*(event (y58 P a)).card=
     P.card*Fintype.card (Equiv.Perm α):=by
 have he:event (y58 P a)=event (fun σ:Equiv.Perm α=>σ.symm a∈ P):=by
   ext σ
   simp [y58]
 have hg:event (fun σ:Equiv.Perm α=>σ a∈ P)=Slots.good univ {a} P:=by
   ext σ
   simp
 rw [he,z473 (fun σ:Equiv.Perm α=>σ a∈ P),hg,Nat.mul_comm P.card]
 exact Hits.z256 a P
variable [Fintype α] in
lemma z475 (P:Finset α) {a b:α} (hne:a≠ b):
   (Fintype.card α)^2*(event (y16 P a b)).card≤
     P.card^2*Fintype.card (Equiv.Perm α):=by
 have he:event (y16 P a b)=
     event (fun σ:Equiv.Perm α=>σ.symm a∈ P∧σ.symm b∈ P):=by
   ext σ
   simp [y16]
 have hg:event (fun σ:Equiv.Perm α=>σ a∈ P∧σ b∈ P)=
     Slots.good univ {a,b} P:=by
   ext σ
   simp [or_imp,forall_and]
 rw [he,z473 (fun σ:Equiv.Perm α=>σ a∈ P∧σ b∈ P),hg]
 simpa only [card_pair hne,card_univ] using
   Slots.z233 (Ω:=(univ:Finset (Equiv.Perm α))) (U:=univ)
     (A:={a,b}) Hits.z252 (subset_univ _) P
def load (P:Finset α) (p:I→ Equiv.Perm α) (a:α):ℕ:=count (y58 P a) p
def through (P:Finset α) (p:I→ Equiv.Perm α) (a:α):Finset I:=
 univ.filter fun k=>a∈ supp P (p k)
@[simp] theorem z476 (P:Finset α) (p:I→ Equiv.Perm α) (a:α):
   (through P p a).card=load P p a:=by
 unfold through load count y58
 congr 1
 ext k
 simp
def supRow (P:Finset α) (p:I→ Equiv.Perm α) (a:α):Finset α:=
 insert a ((through P p a).biUnion fun k=>supp P (p k))
lemma z477 {P:Finset α} {p:I→ Equiv.Perm α} {a b:α}:
   b∈ supRow P p a↔ b=a∨ ∃ k,a∈ supp P (p k)∧b∈ supp P (p k):=by
 simp [supRow,through]
lemma z479 (P:Finset α) (p:I→ Equiv.Perm α) (a:α):
   (supRow P p a).card≤1+load P p a*P.card:=by
 calc
   _≤((through P p a).biUnion fun k=>supp P (p k)).card+1:=card_insert_le _ _
   _≤(∑ k∈ through P p a,(supp P (p k)).card)+1:=Nat.add_le_add_right card_biUnion_le _
   _=_:=by simp [Nat.add_comm]
def y113 (P:Finset α) (R:α→α→ Prop) (σ:Equiv.Perm α) (a:α):Finset α:=
 ((P.filter fun y=>R (σ.symm a) y).image σ)
def y78 (P:Finset α) (R:α→α→ Prop) (p:I→ Equiv.Perm α) (a:α):Finset α:=
 (through P p a).biUnion fun k=>y113 P R (p k) a
def tipRow (P:Finset α) (T:α→α→ Prop) (p:I→ Equiv.Perm α) (a:α):Finset α:=
 insert a (y78 P T p a)
lemma z480 {P:Finset α} {R:α→α→ Prop}
   {p:I→ Equiv.Perm α} {a b:α}:
   b∈ y78 P R p a↔
     ∃ k,(p k).symm a∈ P∧(p k).symm b∈ P∧R ((p k).symm a) ((p k).symm b):=by
 constructor
 · intro h
   obtain ⟨k,hk,hb⟩:=mem_biUnion.mp h
   obtain ⟨y,hy,he⟩:=mem_image.mp hb
   obtain ⟨hyP,hy'⟩:=mem_filter.mp hy
   refine ⟨k,z472.mp (mem_filter.mp hk).2, ?_, ?_⟩<;>
     rw [← he,Equiv.symm_apply_apply]
   · exact hyP
   · exact hy'
 · rintro ⟨k,ha,hb,hR⟩
   exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,z472.mpr ha⟩,
     mem_image.mpr ⟨(p k).symm b,mem_filter.mpr ⟨hb,hR⟩,(p k).apply_symm_apply _⟩⟩
lemma z481 (P:Finset α) (R:α→α→ Prop) (p:I→ Equiv.Perm α)
   (a:α) (d:ℕ) (h: ∀ x∈ P,(P.filter (R x)).card≤ d):
   (y78 P R p a).card≤ load P p a*d:=by
 calc
   _≤ ∑ k∈ through P p a,(y113 P R (p k) a).card:=card_biUnion_le
   _≤ ∑ _k∈ through P p a,d:=by
     exact sum_le_sum fun k hk=>card_image_le.trans (h _ (z472.mp (mem_filter.mp hk).2))
   _=_:=by rw [sum_const_nat (fun _ _=>rfl),z476]
lemma z482 (P:Finset α) (T:α→α→ Prop) (p:I→ Equiv.Perm α)
   (a:α) (d:ℕ) (h: ∀ x∈ P,(P.filter (T x)).card≤ d):
   (tipRow P T p a).card≤1+load P p a*d:=
 (card_insert_le _ _).trans (by simpa only [Nat.add_comm] using
   (Nat.add_le_add_left (z481 P T p a d h) 1))
variable [Fintype α]
lemma z484 (P:Finset α) (a:α) (hm:0< Fintype.card α):
   (Fintype.card I:ℝ)*(event (y58 P a)).card / Fintype.card (Equiv.Perm α)=
     Fintype.card I*P.card / Fintype.card α:=by
 have ha:0<(Fintype.card α:ℝ):=by exact_mod_cast hm
 have hb:0<(Fintype.card (Equiv.Perm α):ℝ):=by
   exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl α⟩
 have he:(Fintype.card α:ℝ)*(event (y58 P a)).card=
     P.card*(Fintype.card (Equiv.Perm α):ℝ):=by
   exact_mod_cast z474 P a
 rw [div_eq_div_iff (ne_of_gt hb) (ne_of_gt ha)]
 calc
   _=(Fintype.card I:ℝ)*((Fintype.card α:ℝ)*(event (y58 P a)).card):=by ring
   _=_:=by rw [he]; ring
lemma z485 (P:Finset α) (hm:0< Fintype.card α) (μ:ℝ)
   (hμ:(Fintype.card I:ℝ)*P.card / Fintype.card α≤μ):
   ((event fun p:I→ Equiv.Perm α=>∃ a:α,2*μ<(load P p a:ℝ)).card:ℝ)≤
     (Fintype.card (I→ Equiv.Perm α):ℝ)*Fintype.card α*Real.exp (-(μ / 4)):=by
 let Ω:=I→ Equiv.Perm α
 let B:α→ Finset Ω:=fun a=>event fun p=>2*μ<(load P p a:ℝ)
 let k:= ⌈2*μ⌉₊
 let D:=(Fintype.card Ω:ℝ)*Real.exp (-(μ/4))
 have hk:2*μ≤(k:ℝ):=Nat.le_ceil _
 have hb (a:α):((B a).card:ℝ)≤ D:=by
   apply le_trans _ (z470 (I:=I) (y58 P a) k μ
     (Fintype.card_pos_iff.mpr ⟨Equiv.refl α⟩) (by rwa [z484 P a hm]) hk)
   exact_mod_cast card_le_card (show B a⊆ event (fun p:Ω=>k≤ load P p a) from by
     intro p hp
     exact mem_event.mpr (Nat.ceil_le.mpr (((mem_event
       (P:=fun p:Ω=>2*μ<(load P p a:ℝ))).mp hp).le)))
 have hs:event (fun p:Ω=>∃ a:α,2*μ<(load P p a:ℝ))⊆ univ.biUnion B:=by
   intro p hp
   obtain ⟨a,ha⟩:=(mem_event
     (P:=fun p:Ω=>∃ a:α,2*μ<(load P p a:ℝ))).mp hp
   exact mem_biUnion.mpr ⟨a,mem_univ _,mem_event.mpr ha⟩
 calc
   _≤ ∑ a:α,((B a).card:ℝ):=by
     exact_mod_cast (card_le_card hs).trans card_biUnion_le
   _≤ ∑ _a:α,D:=sum_le_sum (fun a _=>hb a)
   _=_:=by simp only [sum_const,nsmul_eq_mul,card_univ,D]; ring
end
end E8.RandB
end

-- LinkBudget
section
namespace E8.Bgt
open E8.Constr E8.Mixed Filter
open scoped Classical
noncomputable section
def y61 {q t:ℕ} (A:Side q t) (S:Finset (Vert q)) (i:Lab q):=
 (S.filter fun x=>A.edges i (A.label x)).card
def y94 {q t:ℕ} (A:Side q t) (i:Lab q):=
 (Finset.univ.filter (A.edges i)).card
def y34 {q t:ℕ} (A:Side q t) (i:Lab q):=
 (Finset.univ.filter fun k=>A.owns k i).card
lemma z487 {q t:ℕ} {A:Side q t} {R S:Finset (Vert q)}
   (h:R⊆ S) (i:Lab q):y61 A R i≤ y61 A S i:=
 Finset.card_le_card (Finset.filter_subset_filter _ h)
lemma z488 {q t s d cap:ℕ} (B:Tern.Block s d cap) (h:s≤ q^9)
   (a:Draw q t) (S:Finset (Vert q))
   (noHeavy: ¬ y30 (sheet (B.source h) a).family S) (v:Lab q):
   y61 (sheet (B.source h) a).family S v≤
     y34 (sheet (B.source h) a).family v*cap*q+
     y94 (sheet (B.source h) a).family v* ⌊width q⌋₊ :=by
 let s':=sheet (B.source h) a
 let A:=s'.family
 let ls:=(Finset.univ:Finset (Lab q)).toList
 let pts:=(Finset.univ:Finset (Fin s)).toList
 let ids:=(Finset.univ:Finset (Fin t)).toList
 let U:=S.toList
 let c:= ⌊width q⌋₊
 let C:=fun j=>c< multp U A.label j
 have hw:0≤ width q:=by unfold width ordR; positivity
 have hind: ∀ i j,C i→ C j→ ¬ s'.baseEdge i j:=by
   intro i j hi hj he
   apply noHeavy
   change ⌊width q⌋₊ < multp S.toList A.label i at hi
   change ⌊width q⌋₊ < multp S.toList A.label j at hj
   rw [z326 A S] at hi hj
   exact ⟨i,j,he,(Nat.floor_lt hw).mp hi,(Nat.floor_lt hw).mp hj⟩
 have hload:Mixed.count ids (fun k=>s'.support k v)=y34 A v:=by
   exact Rect.z398 Finset.univ _
 have hdeg:Mixed.count ls (s'.baseEdge v)=y94 A v:=by
   exact Rect.z398 Finset.univ _
 have hcap (j:Lab q) (_:j∈ ls):multp U A.label j≤ q:=by
   change multp S.toList A.label j≤ q
   rw [z326 A S]
   exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))).trans_eq
     (z265 (B.source h) a j)
 have h1:=Link.z140 U ls A.label (s'.baseEdge v) q c
   (Finset.nodup_toList _) (fun _ _=>Finset.mem_toList.mpr (Finset.mem_univ _)) hcap
 have h2:=Link.z142 s' ls pts ids C v cap (y34 A v) (Finset.nodup_toList _)
   (fun _=>Finset.mem_toList.mpr (Finset.mem_univ _))
   (fun _=>Finset.mem_toList.mpr (Finset.mem_univ _))
   hind (B.localBound pts (Finset.nodup_toList _)) hload.le
 rw [hdeg] at h1
 apply Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right q h2) _)
 have he:Mixed.count U (fun x=>s'.baseEdge v (A.label x))=y61 A S v:=
   Rect.z398 S _
 rw [← he]
 exact h1
lemma z489 {q t s d H:ℕ} (B:Tern.Block s d H) (h:s≤ q^9)
   (a:Draw q t) (v:Lab q):
   y94 (sheet (B.source h) a).family v≤ y34 (sheet (B.source h) a).family v*d:=by
 let s':=sheet (B.source h) a
 let C:=(Finset.univ:Finset (Fin t)).filter fun i=>s'.support i v
 let Y:=fun i:Fin t=>(Finset.univ:Finset (Lab q)).filter (s'.blockEdge i v)
 have incl:Finset.univ.filter (s'.baseEdge v)⊆ C.biUnion Y:=by
   intro w hw
   obtain ⟨i,hi,hb⟩:=(Finset.mem_filter.mp hw).2
   exact Finset.mem_biUnion.mpr ⟨i,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,(z94 hb).1⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
 have hc: ∀ i∈ C,(Y i).card≤ d:=by
   intro i hi
   obtain ⟨x,hx⟩:=(Finset.mem_filter.mp hi).2
   let W:=(Finset.univ:Finset (Fin s)).filter (B.edge x)
   have hsub:Y i⊆ W.image (s'.slot i):=by
     intro w hw
     obtain ⟨x',y,hx',hy,hxy⟩:=(Finset.mem_filter.mp hw).2
     have ex:x'=x:=s'.injective i (hx'.trans hx.symm)
     refine Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hy⟩
     exact ex ▸ hxy
   exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (B.degree_eq x))
 exact (Finset.card_le_card incl).trans (Finset.card_biUnion_le_card_mul _ _ _ hc)
lemma z490 {q t s d H:ℕ} (B:Tern.Block s d H) (h:s≤ q^9)
   (a:Draw q t) (S:Finset (Vert q))
   (noHeavy: ¬ y30 (sheet (B.source h) a).family S) (v:Lab q):
   y61 (sheet (B.source h) a).family S v≤
     y34 (sheet (B.source h) a).family v*H*q+
     y34 (sheet (B.source h) a).family v*d* ⌊width q⌋₊ :=
 (z488 B h a S noHeavy v).trans (Nat.add_le_add_left
   (Nat.mul_le_mul_right _ (z489 B h a v)) _)



lemma z491 {q:ℕ} (hq:0< q):
   (q:ℝ)*((q^9:ℕ):ℝ)*rate q=ordR q^(1 / 2+1 / 10^13:ℝ):=by
 have h:=zero_lt_one.trans_le (z161 hq)
 have qslot:(q:ℝ)=ordR q^(1 / 10:ℝ):=by
   rw [z354]
   norm_num
 have qlab:((q^9:ℕ):ℝ)=ordR q^(9 / 10:ℝ):=by
   rw [z354]
   push_cast
   norm_num [Real.rpow_natCast]
 rw [qslot,qlab, ← Real.rpow_add h]
 unfold rate
 rw [← Real.rpow_add h]
 norm_num
lemma z492 {q:ℕ} (hq:0< q) (C D:ℝ) (hC:0≤ C) (hD:0≤ D)
   {load cap d degree:ℕ} (hd:0< d)
   (hl:(load:ℝ)≤ C*((q^9:ℕ):ℝ)*rate q / (d:ℝ))
   (hc:(cap:ℝ)≤(d:ℝ)*ordR q^(-4 / 10^11:ℝ))
   (hg:(degree:ℝ)≤ D*((q^9:ℕ):ℝ)*rate q):
   ((load*cap*q+degree* ⌊width q⌋₊ :ℕ):ℝ)≤
     (C+3*D)*ordR q^(1 / 2+1 / 10^13 - 1 / 10^11:ℝ):=by
 have hn:=z161 hq
 have hp:=zero_lt_one.trans_le hn
 have hw:0≤ width q:=by unfold width ordR; positivity
 have hd':0<(d:ℝ):=by exact_mod_cast hd
 have hr:0≤ rate q:=by unfold rate; exact Real.rpow_nonneg hp.le _
 have hM:0≤((q^9:ℕ):ℝ):=Nat.cast_nonneg _
 have qnonneg:0≤(q:ℝ):=Nat.cast_nonneg _
 have hbeta:=Real.rpow_le_rpow_of_exponent_le hn
   (show (-4 / 10^11:ℝ)≤ -1 / 10^11 by norm_num)
 have hb:(load:ℝ)*cap*q≤ C*(((q:ℝ)*(↑(q^9:ℕ):ℝ))*rate q)*
     ordR q^(-1 / 10^11:ℝ):=by
   have hc':=hc.trans (mul_le_mul_of_nonneg_left hbeta hd'.le)
   calc
     _≤ C*(↑(q^9:ℕ):ℝ)*rate q / (d:ℝ)*
         ((d:ℝ)*ordR q^(-1 / 10^11:ℝ))*(q:ℝ):=
       mul_le_mul_of_nonneg_right (mul_le_mul hl hc' (Nat.cast_nonneg _)
         (div_nonneg (mul_nonneg (mul_nonneg hC hM) hr) hd'.le)) qnonneg
     _=_:=by field_simp
 have h':(degree:ℝ)*(⌊width q⌋₊ :ℝ)≤
     (3*D)*(((q:ℝ)*(↑(q^9:ℕ):ℝ))*rate q)*ordR q^(-1 / 10^11:ℝ):=by
   calc
     _≤ D*(↑(q^9:ℕ):ℝ)*rate q*width q:=
       mul_le_mul hg (Nat.floor_le hw) (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hD hM) hr)
     _=_:=by unfold width; ring
 push_cast
 refine (add_le_add hb h').trans_eq ?_
 rw [z491 hq]
 calc
   _=(C+3*D)*(ordR q^(1 / 2+1 / 10^13:ℝ)*
     ordR q^(-1 / 10^11:ℝ)):=by ring
   _=_:=by
     rw [← Real.rpow_add hp]
     congr 2
     ring
lemma z493 (C D:ℝ) (hC:0≤ C) (hD:0≤ D):
   ∀ᶠ q:ℕ in atTop, ∀ load cap d degree:ℕ,0< d→
     (load:ℝ)≤ C*((q^9:ℕ):ℝ)*rate q / (d:ℝ)→
     (cap:ℝ)≤(d:ℝ)*ordR q^(-4 / 10^11:ℝ)→
     (degree:ℝ)≤ D*((q^9:ℕ):ℝ)*rate q→
     ((load*cap*q+degree* ⌊width q⌋₊ :ℕ):ℝ)≤
       (size q:ℝ)*ordR q^(-1 / (2*10^11):ℝ):=by
 have hnat:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 have hpow:=Asymp.z160
   (a:=1 / 2+1 / 10^13 - 1 / 10^11) (b:=1 / 2 - 5 / 10^14 - 1 / (2*10^11))
   (k:=0) (C:=C+3*D+1) (by norm_num) (by positivity)
 filter_upwards [eventually_gt_atTop (0:ℕ),hnat.eventually hpow] with q hq hq' load cap d degree hd hl hc hg
 have hne:=zero_lt_one.trans_le (z161 hq)
 have hq'':(C+3*D+1)*ordR q^(1 / 2+1 / 10^13 - 1 / 10^11:ℝ)≤
     target q*ordR q^(-1 / (2*10^11):ℝ):=by
   unfold target
   rw [← Real.rpow_add hne]
   change (C+3*D+1)*Real.log (ordR q)^(0:ℝ)*
     ordR q^(1 / 2+1 / 10^13 - 1 / 10^11:ℝ)≤
     ordR q^(1 / 2 - 5 / 10^14 - 1 / (2*10^11):ℝ) at hq'
   rw [Real.rpow_zero,mul_one] at hq'
   simpa only [sub_eq_add_neg,neg_div] using hq'
 calc
   _≤_:=z492 hq C D hC hD hd hl hc hg
   _≤(C+3*D+1)*ordR q^(1 / 2+1 / 10^13 - 1 / 10^11:ℝ):=
     mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hne.le _)
   _≤_:=hq''
   _≤_:=mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.rpow_nonneg hne.le _)
lemma z494:
   ∀ᶠ q:ℕ in atTop, ∀ {t s d H:ℕ} (B:Tern.Block s d H) (h:s≤ q^9)
     (a:Draw q t),
     0< d→(H:ℝ)≤(d:ℝ)*ordR q^(-4 / 10^11:ℝ)→
     (∀ i,(y34 (sheet (B.source h) a).family i:ℝ)≤
       2*((q^9:ℕ):ℝ)*rate q / (d:ℝ))→
     ∀ S R:Finset (Vert q),R⊆ S→ ¬ y30 (sheet (B.source h) a).family S→
     ∀ v,(y61 (sheet (B.source h) a).family R v:ℝ)≤
       (size q:ℝ)*ordR q^(-1 / (2*10^11):ℝ):=by
 filter_upwards [z493 2 2 (by norm_num) (by norm_num)] with
   q hc t s d H B h a hd hH hl S R hsub hS v
 let A:=(sheet (B.source h) a).family
 let load:=y34 A v
 have hdeg:((load*d:ℕ):ℝ)≤2*((q^9:ℕ):ℝ)*rate q:=by
   rw [Nat.cast_mul]
   exact (le_div_iff₀ (by exact_mod_cast hd)).mp (hl v)
 have hlocal:=(z487 (A:=A) hsub v).trans (z490 B h a S hS v)
 exact (Nat.cast_le.mpr hlocal).trans (hc load H d (load*d) hd (hl v) hH hdeg)
end
end E8.Bgt
end

-- BaseBudgetGlue
section
namespace E8.RandB
open E8.Bgt
open scoped Classical
variable {A:Type} [Fintype A]
lemma z495 (p q:A→ Prop) {D E F:ℕ}
   (hp:D*(Trsp.bad (fun a=>¬ p a)).card≤ E*Fintype.card A)
   (hq:D*(Trsp.bad (fun a=>¬ q a)).card≤ F*Fintype.card A):
   D*(Trsp.bad (fun a=>¬ (p a∧q a))).card≤(E+F)*Fintype.card A:=by
 have he:Trsp.bad (fun a=>¬ (p a∧q a))=
     Trsp.bad (fun a=>¬ p a)∪Trsp.bad (fun a=>¬ q a):=by
   ext a
   simp only [Trsp.mem_bad,Finset.mem_union,not_and_or]
 rw [he,Nat.add_mul]
 refine (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans ?_
 rw [Nat.mul_add]
 exact Nat.add_le_add hp hq
end E8.RandB
end

-- SelectBase
section
namespace E8.Bgt
open scoped Classical
open Finset
noncomputable section
variable {q t s:ℕ}
def selPos (H:Source q s):Finset (Lab q):=
 (univ:Finset (Fin s)).map (Fin.castLEEmb H.fits)
@[simp] theorem z498 (H:Source q s):(selPos H).card=s:=by
 simp [selPos]
def y20 (H:Source q s) (i j:Lab q):Prop:=
 Constr.paint (Fin.castLEEmb H.fits) H.tip i j
private theorem z499 (H:Source q s) (p:BDraw q t) (l:Fin t)
   (a:Draw q t) (hp:a.1=p) (v:Lab q):
   (sheet H a).family.owns l v↔ v∈ RandB.supp (selPos H) (p l):=by
 subst p
 rw [RandB.z472]
 constructor
 · rintro ⟨i,hi⟩
   change a.1 l (Fin.castLEEmb H.fits i)=v at hi
   exact mem_map.mpr ⟨i,mem_univ _,by rw [← hi,Equiv.symm_apply_apply]⟩
 · rintro h
   obtain ⟨i,_,hi⟩:=mem_map.mp h
   exact ⟨i,(congrArg (a.1 l) hi).trans ((a.1 l).apply_symm_apply v)⟩
private theorem z500 (H:Source q s) {d:ℕ} (ht: ∀ i,(univ.filter (H.tip i)).card≤ d)
   {i:Lab q} (hi:i∈ selPos H):
   ((selPos H).filter (y20 H i)).card≤ d:=by
 obtain ⟨j,_,rfl⟩:=mem_map.mp hi
 let f:=Fin.castLEEmb H.fits
 have he:(selPos H).filter (y20 H (f j))=(univ.filter (H.tip j)).map f:=by
   ext x
   constructor
   · intro hx
     obtain ⟨hx',ht'⟩:=mem_filter.mp hx
     obtain ⟨k,_,rfl⟩:=mem_map.mp hx'
     refine mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
     exact (Constr.z96 (fun he=>f.injective he)).mp ht'
   · intro hx
     obtain ⟨k,hk,rfl⟩:=mem_map.mp hx
     exact mem_filter.mpr ⟨mem_map.mpr ⟨k,mem_univ _,rfl⟩,
       (Constr.z96 (fun he=>f.injective he)).mpr (mem_filter.mp hk).2⟩
 change ((selPos H).filter (y20 H (f j))).card≤_
 rw [he,card_map]
 exact ht j
lemma z501 (H:Source q s) (a:Draw q t) (v:Lab q):
   y34 (sheet H a).family v=RandB.load (selPos H) a.1 v:=by
 rw [← RandB.z476]
 unfold y34
 apply congrArg Finset.card
 ext i
 simp only [RandB.through,mem_filter,mem_univ,true_and]
 exact z499 H a.1 i a rfl v
lemma z502 (H:Source q s) (a:Draw q t) (v w:Lab q):
   oSup (sheet H a).family v w↔
     w∈ RandB.supRow (selPos H) a.1 v:=by
 rw [RandB.z477]
 constructor
 · rintro (rfl | ⟨i,_,hv,hw⟩)
   · exact Or.inl rfl
   · exact Or.inr ⟨i,(z499 H a.1 i a rfl v).mp hv,
       (z499 H a.1 i a rfl w).mp hw⟩
 · rintro (rfl | ⟨i,hv,hw⟩)
   · exact Or.inl rfl
   · by_cases h:v=w
     · exact Or.inl h
     · exact Or.inr ⟨i,h,(z499 H a.1 i a rfl v).mpr hv,
         (z499 H a.1 i a rfl w).mpr hw⟩
lemma z503 (H:Source q s) (a:Draw q t) (U:Finset (Lab q)) (v:Lab q):
   y93 (sheet H a).family U v=(U∩RandB.supRow (selPos H) a.1 v).card:=by
 unfold y93
 congr 1
 ext w
 simp only [mem_filter,mem_inter,z502]
lemma z504 (H:Source q s) (a:Draw q t) (v w:Lab q):
   oTip (sheet H a).family v w↔
     w∈ RandB.tipRow (selPos H) (y20 H) a.1 v:=by
 simp only [RandB.tipRow,mem_insert,RandB.z480]
 constructor
 · rintro (e | ⟨l,e | ⟨i,j,hi,hj,he⟩⟩)
   · exact Or.inl e.symm
   · exact Or.inl e.symm
   · change a.1 l (Fin.castLEEmb H.fits i)=v at hi
     change a.1 l (Fin.castLEEmb H.fits j)=w at hj
     exact Or.inr ⟨l,
       by rw [← hi,Equiv.symm_apply_apply]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩,
       by rw [← hj,Equiv.symm_apply_apply]; exact mem_map.mpr ⟨j,mem_univ _,rfl⟩,
       by rw [← hi,← hj,Equiv.symm_apply_apply,Equiv.symm_apply_apply]; exact ⟨i,j,rfl,rfl,he⟩⟩
 · rintro (e | ⟨l,_,_,i,j,hi,hj,he⟩)
   · exact Or.inl e.symm
   · exact Or.inr ⟨l,Or.inr ⟨i,j,congrArg (a.1 l) hi |>.trans ((a.1 l).apply_symm_apply v),
       congrArg (a.1 l) hj |>.trans ((a.1 l).apply_symm_apply w),he⟩⟩
lemma z505 (H:Source q s) (a:Draw q t)
   (htip: ∀ i j,H.tip i j↔ H.tip j i) (v w:Lab q):
   oTip (sheet H a).family v w↔ oTip (sheet H a).family w v:=by
 have move (v w:Lab q):oTip (sheet H a).family v w→
     oTip (sheet H a).family w v:=by
   rintro (e | ⟨l,e | ⟨i,j,hi,hj,he⟩⟩)
   · exact Or.inl e.symm
   · exact Or.inr ⟨l,Or.inl e.symm⟩
   · exact Or.inr ⟨l,Or.inr ⟨j,i,hj,hi,(htip i j).mp he⟩⟩
 exact ⟨move v w,move w v⟩
lemma z506 (H:Source q s) (a:Draw q t) (v w:Lab q):
   Finset.univ.filter (fun k=>oSup (sheet H a).family v k∧
      oSup (sheet H a).family w k)=
     RandB.supRow (selPos H) a.1 v∩RandB.supRow (selPos H) a.1 w:=by
 ext k
 simp only [mem_filter,mem_univ,true_and,mem_inter,z502]
lemma z507 (H:Source q s) (a:Draw q t)
   (htip: ∀ i j,H.tip i j↔ H.tip j i)
   (hdeg: ∀ v,(RandB.supRow (selPos H) a.1 v).card≤ y23 q)
   (hpair: ∀ v w,v≠ w→
     (RandB.supRow (selPos H) a.1 v∩RandB.supRow (selPos H) a.1 w).card
       ≤ y0 q)
   (hlow: ∀ U:Finset (Lab q),y25 q U.card→
     (Finset.univ.filter fun i=>2≤(U∩RandB.supRow (selPos H) a.1 i).card).card
       ≤ y65 q U.card)
   (hhigh: ∀ U:Finset (Lab q),y25 q U.card→ ∀ x:ℕ,y0 q< x→
     ((Finset.univ.filter fun i=>x≤(U∩RandB.supRow (selPos H) a.1 i).card).card:ℝ)
       *(x:ℝ)≤(U.card:ℝ)*ordR q^(1 / 1000:ℝ))
   (hT: ∀ v,(RandB.tipRow (selPos H) (y20 H) a.1 v).card≤ tipCut q):
   SelRows (sheet H a).family:=by
 refine ⟨?_,?_,?_,?_,?_,?_⟩
 · intro v
   simpa only [z503,univ_inter] using hdeg v
 · intro v w hne
   simpa only [z506] using hpair v w hne
 · intro U hU
   simpa only [z503] using hlow U hU
 · intro U hU x hx
   simpa only [z503] using hhigh U hU x hx
 · intro v
   have he:Finset.univ.filter (oTip (sheet H a).family v)=
       RandB.tipRow (selPos H) (y20 H) a.1 v:=by
     ext w
     simp only [mem_filter,mem_univ,true_and,z504]
   change (Finset.univ.filter (oTip (sheet H a).family v)).card≤_
   rw [he]
   exact hT v
 · intro v
   have he:Finset.univ.filter (fun w=>oTip (sheet H a).family w v)=
       RandB.tipRow (selPos H) (y20 H) a.1 v:=by
     ext w
     simp only [mem_filter,mem_univ,true_and]
     exact (z505 H a htip w v).trans (z504 H a v w)
   rw [he]
   exact hT v
structure SelCtrl {q t s:ℕ} (H:Source q s) (d:ℕ)
   (p:BDraw q t):Prop where
 load: ∀ i,(RandB.load (selPos H) p i:ℝ)≤
   2*((q^9:ℕ):ℝ)*rate q / (d:ℝ)
 intersections: ∀ i j,i≠ j→
   (RandB.supRow (selPos H) p i∩RandB.supRow (selPos H) p j).card
     ≤ y0 q
 low: ∀ U:Finset (Lab q),y25 q U.card→
   (Finset.univ.filter fun i=>2≤(U∩RandB.supRow (selPos H) p i).card).card
     ≤ y65 q U.card
 high: ∀ U:Finset (Lab q),y25 q U.card→ ∀ x:ℕ,y0 q< x→
   ((Finset.univ.filter fun i=>x≤(U∩RandB.supRow (selPos H) p i).card).card:ℝ)
     *(x:ℝ)≤(U.card:ℝ)*ordR q^(1 / 1000:ℝ)
lemma z508 {H:Source q s} {d:ℕ} {a:Draw q t}
   (good:SelCtrl H d a.1) (i:Lab q):
   (y34 (sheet H a).family i:ℝ)≤2*((q^9:ℕ):ℝ)*rate q / (d:ℝ):=by
 rw [z501]
 exact good.load i
lemma z509 {H:Source q s} {d:ℕ} {a:Draw q t}
   (good:SelCtrl H d a.1) (htip: ∀ i j,H.tip i j↔ H.tip j i)
   (hdeg: ∀ i,1+RandB.load (selPos H) a.1 i*s≤ y23 q)
   (D:ℕ) (hD: ∀ i,(univ.filter (H.tip i)).card≤ D)
   (htip': ∀ i,1+RandB.load (selPos H) a.1 i*D≤ tipCut q):
   SelRows (sheet H a).family:=
 z507 H a htip
   (fun i=>(RandB.z479 _ _ _).trans (by rw [z498]; exact hdeg i))
   good.intersections good.low good.high
   (fun i=>(RandB.z482 _ _ _ _ D (fun x hx=>
     z500 H hD hx)).trans (htip' i))
abbrev support (H:Source q s) (p:BDraw q t):=
 RandB.supRow (selPos H) p
def y71 (H:Source q s) (d:ℕ) (p:BDraw q t):Prop:=
 ∀ i,(RandB.load (selPos H) p i:ℝ)≤
   2*((q^9:ℕ):ℝ)*rate q / (d:ℝ)
def y17 (H:Source q s) (p:BDraw q t):Prop:=
 ∀ i j,i≠ j→(support H p i∩support H p j).card≤ y0 q
def y102 (H:Source q s) (p:BDraw q t):Prop:=
 ∀ U:Finset (Lab q),y25 q U.card→
   (Finset.univ.filter fun i=>2≤(U∩support H p i).card).card≤ y65 q U.card
def y89 (H:Source q s) (p:BDraw q t):Prop:=
 ∀ U:Finset (Lab q),y25 q U.card→ ∀ x:ℕ,y0 q< x→
   ((Finset.univ.filter fun i=>x≤(U∩support H p i).card).card:ℝ)
     *(x:ℝ)≤(U.card:ℝ)*ordR q^(1 / 1000:ℝ)
lemma z510 (H:Source q s) (d:ℕ) (p:BDraw q t)
   (hL:y71 H d p) (hI:y17 H p) (hlo:y102 H p) (hhi:y89 H p):
   SelCtrl H d p:=⟨hL,hI,hlo,hhi⟩
lemma z511 (H:Source q s) (d:ℕ)
   (hL:q^2*(Trsp.bad (fun p:BDraw q t=>¬ y71 H d p)).card≤
     Fintype.card (BDraw q t))
   (hI:q^2*(Trsp.bad (fun p:BDraw q t=>¬ y17 H p)).card≤
     Fintype.card (BDraw q t))
   (hLo:q^2*(Trsp.bad (fun p:BDraw q t=>¬ y102 H p)).card≤
     Fintype.card (BDraw q t))
   (hHi:q^2*(Trsp.bad (fun p:BDraw q t=>¬ y89 H p)).card≤
     Fintype.card (BDraw q t)):
   q^2*(Trsp.bad (fun p:BDraw q t=>¬ SelCtrl H d p)).card≤
     4*Fintype.card (BDraw q t):=by
 let G:=fun p:BDraw q t=>(y71 H d p∧y17 H p)∧(y102 H p∧y89 H p)
 have hc: ∀ p:BDraw q t,G p→ SelCtrl H d p:=
   fun p h=>z510 H d p h.1.1 h.1.2 h.2.1 h.2.2
 have hs:Trsp.bad (fun p:BDraw q t=>¬ SelCtrl H d p)⊆
     Trsp.bad (fun p=>¬ G p):=by
   intro p hp
   simp only [Trsp.mem_bad] at hp ⊢
   exact fun hg=>hp (hc p hg)
 have hp:=RandB.z495 (y71 H (t:=t) d) (y17 H)
   (D:=q^2) (E:=1) (F:=1) (by rwa [one_mul]) (by rwa [one_mul])
 have hr:=RandB.z495 (y102 H (t:=t)) (y89 H)
   (D:=q^2) (E:=1) (F:=1) (by rwa [one_mul]) (by rwa [one_mul])
 have h:=RandB.z495 _ _ hp hr
 exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans h
end
end E8.Bgt
end

-- LoadScale
section
namespace E8.RandB
open Filter Finset E8.Bgt
open scoped Classical
noncomputable section
lemma z512 {V:Type} [Fintype V] (n:ℕ) (i:Fintype (Fin n→ V)):
   @Fintype.card (Fin n→ V) i=Fintype.card V^n:=by
 refine Eq.trans ?_ (Fintype.card_pi_const V n)
 exact congrArg (fun T=>@Fintype.card (Fin n→ V) T) (Subsingleton.elim _ _)
lemma z513 {V:Type} (i j:Fintype V) (Q:V→ Prop):
   @event V i Q= @event V j Q:=by
 exact congrArg (fun e=>@event V e Q) (Subsingleton.elim _ _)
def loadMean (q d:ℕ):ℝ:=((q^9:ℕ):ℝ)*rate q / d
abbrev BDraw (q t:ℕ):=Fin t→ Equiv.Perm (Lab q)
def sourcePositions {q s:ℕ} (H:Source q s):Finset (Lab q):=
 Tern.Block.positions (Fin.castLEEmb H.fits)
@[simp] theorem z514 {q s:ℕ} (H:Source q s):
   (sourcePositions H).card=s:=Tern.Block.z269 _
def LoadGood {q s t:ℕ} (H:Source q s) (d:ℕ) (p:BDraw q t):Prop:=
 ∀ a,(load (sourcePositions H) p a:ℝ)≤2*loadMean q d
lemma z515 {q d:ℕ} (hq:0< q):
   loadMean q d=ordR q^(2/5+1/10^13:ℝ) / d:=by
 unfold loadMean rate
 rw [z162, ← Real.rpow_add (zero_lt_one.trans_le (z161 hq))]
 norm_num
lemma z516 {q s d:ℕ} (hq:0< q) (hs:(s:ℝ)≤ ordR q^(1/10000:ℝ))
   (hd:0< d) (hds:d≤ s):
   ordR q^(399/1000:ℝ)≤ loadMean q d:=by
 have hn:=z161 hq
 rw [z515 hq]
 apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
 calc
   _≤ ordR q^(399/1000:ℝ)*ordR q^(1/10000:ℝ):=
     mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hds).trans hs) (by positivity)
   _=ordR q^(399/1000+1/10000:ℝ):=(Real.rpow_add (zero_lt_one.trans_le hn) _ _).symm
   _≤_:=Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
lemma z517 {q s d:ℕ} (hq:0< q) (hd:0< d):
   (nBlk q s d:ℝ)*s / ((q^9:ℕ):ℝ)≤ loadMean q d:=by
 have hm:0<((q^9:ℕ):ℝ):=by positivity
 have hd':0<(d:ℝ):=by exact_mod_cast hd
 unfold loadMean
 have he:=z172 q s d
 apply (div_le_div_iff₀ hm hd').mpr
 refine he.trans (le_of_eq ?_); ring
lemma z518 {q s d:ℕ} (H:Source q s) (hq:0< q) (hd:0< d):
   ((event fun p:BDraw q (nBlk q s d)=>¬ LoadGood H d p).card:ℝ)
     ≤(Fintype.card (BDraw q (nBlk q s d)):ℝ)*(q^9:ℕ)*
       Real.exp (-(loadMean q d / 4)):=by
 let Ω:=BDraw q (nBlk q s d)
 let P:=sourcePositions H
 have eq:event (fun p:Ω=>¬ LoadGood H d p)=
     event (fun p:Ω=>∃ a:Lab q,2*loadMean q d<(load P p a:ℝ)):=by
   ext p
   simp only [mem_event,LoadGood,not_forall,not_le,P]
 rw [eq]
 have hm:0< Fintype.card (Lab q):=
   by simp only [Fintype.card_fin]; exact Nat.pow_pos hq
 have hh:(Fintype.card (Fin (nBlk q s d)):ℝ)*(sourcePositions H).card /
     Fintype.card (Lab q)≤ loadMean q d:=by
   simp only [Fintype.card_fin,z514]
   exact z517 (s:=s) hq hd
 have hb:=z485 (α:=Lab q) (I:=Fin (nBlk q s d)) P hm (loadMean q d) hh
 have hc:(Fintype.card (Lab q):ℝ)=((q^9:ℕ):ℝ):=by
   rw [Fintype.card_fin]
 rw [hc] at hb
 let t:=nBlk q s d
 let F:Fintype Ω:= @Pi.instFintype (Fin t) (fun _=>Equiv.Perm (Lab q))
   (instDecidableEqFin t) (Fin.fintype t)
   (fun _=>@Equiv.instFintype (Lab q) (Lab q) (instDecidableEqFin (q^9))
     (instDecidableEqFin (q^9)) (Fin.fintype (q^9)) (Fin.fintype (q^9)))
 rw [z513 (V:=Ω) _ F _] at hb
 rw [z512 (V:=Equiv.Perm (Lab q)) (nBlk q s d) _] at hb
 simp only [BDraw,Fintype.card_pi_const]
 exact hb
lemma z519:
   ∀ᶠ q:ℕ in atTop, ∀ s d (H:Source q s),
     0< d→ d≤ s→(s:ℝ)≤ ordR q^(1/10000:ℝ)→
     (100*q^2)*
     (event fun p:BDraw q (nBlk q s d)=>¬ LoadGood H d p).card≤
     Fintype.card (BDraw q (nBlk q s d)):=by
 have hpow:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 have hdom:=hpow.eventually
   (Asymp.z160 (a:=0) (b:=399/1000) (k:=1) (C:=16)
     (by norm_num) (by norm_num))
 filter_upwards [hdom,z167 100,eventually_gt_atTop (0:ℕ)] with q hdom hN hq
 intro s d H hd hds hs
 have hlo:=z516 hq hs hd hds
 change 16*Real.log (ordR q)^(1:ℝ)*ordR q^(0:ℝ)≤_ at hdom
 simp only [Real.rpow_zero,Real.rpow_one,mul_one] at hdom
 have hsmall:Real.exp (-(loadMean q d / 4))≤ ordR q^(-4:ℝ):=by
   rw [Real.rpow_def_of_pos (zero_lt_one.trans_le (z161 hq))]
   exact Real.exp_le_exp.mpr (by linarith [hdom.trans hlo])
 have hg:(100*(q:ℝ)^2)*((q^9:ℕ):ℝ)≤ ordR q^(4:ℝ):=by
   have hn:=z161 hq
   have hp:=zero_lt_one.trans_le hn
   have hqprod:(q:ℝ)^2*((q^9:ℕ):ℝ)=ordR q^(11/10:ℝ):=by
     rw [z162,z163 q, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
     congr 1; ring
   rw [mul_assoc,hqprod]
   calc
     _≤ ordR q*ordR q^(11/10:ℝ):=
       mul_le_mul_of_nonneg_right hN.le (by positivity)
     _=ordR q^(1+11/10:ℝ):=by rw [Real.rpow_add hp,Real.rpow_one]
     _≤ ordR q^(4:ℝ):=Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
 have he:(100*(q:ℝ)^2)*((q^9:ℕ):ℝ)*
     Real.exp (-(loadMean q d / 4))≤1:=by
   refine (mul_le_mul hg hsmall (by positivity) (by positivity)).trans_eq ?_
   rw [← Real.rpow_add (zero_lt_one.trans_le (z161 hq))]
   norm_num
 have hm:=mul_le_mul_of_nonneg_left (z518 H hq hd)
   (show (0:ℝ)≤100*(q:ℝ)^2 by positivity)
 have hs:(100*(q:ℝ)^2)*((event fun p:BDraw q (nBlk q s d)=>¬ LoadGood H d p).card:ℝ)≤
     (Fintype.card (BDraw q (nBlk q s d)):ℝ):=
   hm.trans (by
     convert mul_le_mul_of_nonneg_left he (Nat.cast_nonneg
       (Fintype.card (BDraw q (nBlk q s d)))) using 1<;> ring)
 exact_mod_cast hs
lemma z521:
   ∀ᶠ q:ℕ in atTop, ∀ s d h:ℕ,
     0< d→(s:ℝ)≤ ordR q^(1/10000:ℝ)→
     (h:ℝ)≤ d*ordR q^(-(4/10^11):ℝ)→
     (1+2*loadMean q d*s≤ ordR q^(401/1000:ℝ))∧
     (1+2*loadMean q d*h≤ ordR q^(2/5 - 2/10^11:ℝ)):=by
 have hn:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 have h1:=hn.eventually (Asymp.z160 (k:=0)
     (a:=2/5+1/10000+1/10^13) (b:=401/1000) (C:=3) (by norm_num) (by norm_num))
 have h2:=hn.eventually (Asymp.z160 (k:=0)
     (a:=2/5+1/10^13 - 4/10^11) (b:=2/5 - 2/10^11) (C:=3) (by norm_num) (by norm_num))
 filter_upwards [h1,h2,eventually_gt_atTop (0:ℕ)] with q h1 h2 hq s d h hd hs ht
 change 3*Real.log (ordR q)^(0:ℝ)*ordR q^_≤_ at h1 h2
 simp only [Real.rpow_zero,mul_one] at h1 h2
 have hN:=z161 hq
 have hN':=zero_lt_one.trans_le hN
 have hdR:(0:ℝ)< d:=by exact_mod_cast hd
 refine ⟨?_,?_⟩<;> rw [z515 hq]
 · have hh:ordR q^(2/5+1/10^13:ℝ) / d*(s:ℝ)≤
       ordR q^(2/5+1/10000+1/10^13:ℝ):=by
     calc
       _≤ ordR q^(2/5+1/10^13:ℝ)*(s:ℝ):=
         mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by exact_mod_cast hd))
           (by positivity)
       _≤ ordR q^(2/5+1/10^13:ℝ)*ordR q^(1/10000:ℝ):=
         mul_le_mul_of_nonneg_left hs (by positivity)
       _=_:=by rw [← Real.rpow_add hN']; congr 1; try ring
   have hu:1≤ ordR q^(2/5+1/10000+1/10^13:ℝ):=
     Real.one_le_rpow hN (by norm_num)
   exact (by nlinarith:1+2*(ordR q^(2/5+1/10^13:ℝ) / d)*s≤
     3*ordR q^(2/5+1/10000+1/10^13:ℝ)).trans h1
 · have hh:ordR q^(2/5+1/10^13:ℝ) / d*(h:ℝ)≤
       ordR q^(2/5+1/10^13 - 4/10^11:ℝ):=by
     calc
       _≤ ordR q^(2/5+1/10^13:ℝ) / d*
             (d*ordR q^(-(4/10^11):ℝ)):=
         mul_le_mul_of_nonneg_left ht (by positivity)
       _=ordR q^(2/5+1/10^13:ℝ)*ordR q^(-(4/10^11):ℝ):=by
         field_simp
       _=_:=by rw [← Real.rpow_add hN']; congr 1; try ring
   have hu:1≤ ordR q^(2/5+1/10^13 - 4/10^11:ℝ):=
     Real.one_le_rpow hN (by norm_num)
   exact (by nlinarith:1+2*(ordR q^(2/5+1/10^13:ℝ) / d)*h≤
     3*ordR q^(2/5+1/10^13 - 4/10^11:ℝ)).trans h2
end
end E8.RandB
end

-- SelectCaps
section
namespace E8.Bgt
open Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000 in
lemma z522:
   ∀ᶠ q:ℕ in atTop, ∀ {t s d H:ℕ} (B:Tern.Block s d H)
     (hfit:s≤ q^9) (a:Draw q t),
     (∀ i j,B.tip i j↔ B.tip j i)→
     0< d→(s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     (H:ℝ)≤(d:ℝ)*ordR q^(-4 / 10^11:ℝ)→
     SelCtrl (B.source hfit) d a.1→
     SelRows (sheet (B.source hfit) a).family:=by
 filter_upwards [RandB.z521] with
   q hCaps t s d H B hfit a htip hd hs hH good
 obtain ⟨hS,hT⟩:=hCaps s d H hd hs (by simpa only [neg_div] using hH)
 have hh (i:Lab q):
     (RandB.load (selPos (B.source hfit)) a.1 i:ℝ)≤
       2*RandB.loadMean q d:=by
   simpa only [RandB.loadMean,mul_div_assoc,mul_assoc] using good.load i
 refine z509 good htip ?_ H B.tip_le ?_
 · intro i
   unfold y23
   apply Nat.le_floor
   push_cast
   exact (add_le_add (show (1:ℝ)≤1 from le_rfl)
     (mul_le_mul_of_nonneg_right (hh i) (Nat.cast_nonneg s))).trans hS
 · intro i
   unfold tipCut y9
   apply Nat.le_floor
   push_cast
   exact (add_le_add (show (1:ℝ)≤1 from le_rfl)
     (mul_le_mul_of_nonneg_right (hh i) (Nat.cast_nonneg H))).trans hT
end
end E8.Bgt
end

-- DisjointBase
section
namespace E8.RandB
open Finset
open scoped Classical
noncomputable section
variable {C W I Ω:Type} [Fintype C] [Fintype W] [Fintype I] [Fintype Ω]
abbrev y90 (C:Type) [Fintype C] (k:ℕ):=
 ↥((univ:Finset C).powersetCard k)
def center {k:ℕ} (K:y90 C k):Fin k ≃ ↥K.val:=
 (Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,
   (Finset.mem_powersetCard.mp K.property).2]))
def y39 (k:ℕ) (R:C→ Bool→ W→Ω→ Prop) (f:I→Ω):Prop:=
 ∃ (K:y90 C k) (w:Fin k× Bool→ W) (u:Fin k× Bool→ I),
   Function.Injective u∧ ∀ z,R (center K z.1).val z.2 (w z) (f (u z))
lemma z523 {S:Finset I} {P:I→Ω→ Prop} {f:I→Ω}:
   f∈ y27 S P↔ ∀ i∈ S,P i (f i):=by
 simp [y27]
set_option maxHeartbeats 1000000 in
lemma z524 (k den num:ℕ) (R:C→ Bool→ W→Ω→ Prop)
   (hR: ∀ c v w,den*(event (R c v w)).card≤ num*Fintype.card Ω):
   den^(2*k)*(event (y39 k R:(I→Ω)→ Prop)).card≤
     ((Fintype.card C).choose k*(Fintype.card W*Fintype.card I)^(2*k))*
       (num^(2*k)*Fintype.card (I→Ω)):=by
 let T:=y90 C k×((Fin k× Bool→ W)×(Fin k× Bool→ I))
 let good (v:T):Finset (I→Ω):=
   event fun f=>Function.Injective v.2.2∧
     ∀ z,R (center v.1 z.1).val z.2 (v.2.1 z) (f (v.2.2 z))
 have hcard:(univ:Finset T).card=
     (Fintype.card C).choose k*(Fintype.card W*Fintype.card I)^(2*k):=by
   dsimp only [T]
   simp only [card_univ,Fintype.card_prod,Fintype.card_coe,card_powersetCard,
     Fintype.card_pi,prod_const,Fintype.card_fin,Fintype.card_bool]
   rw [Nat.mul_comm k 2,Nat.mul_pow]
 rw [← hcard]
 refine E8.Trial.z242 _ (univ:Finset T) good _ _ ?_ ?_
 · intro f hf
   obtain ⟨K,w,u,hu,hr⟩:=mem_event.mp hf
   exact ⟨(K,w,u),mem_univ _,mem_event.mpr ⟨hu,hr⟩⟩
 · intro v _
   by_cases h:Function.Injective v.2.2
   · let F:Finset I:=univ.image v.2.2
     let Q (i:I) (o:Ω):Prop:=
       ∃ z,v.2.2 z=i∧R (center v.1 z.1).val z.2 (v.2.1 z) o
     have hF:F.card=2*k:=by
       dsimp only [F]
       rw [card_image_of_injective _ h,card_univ,Fintype.card_prod]
       simp [Nat.mul_comm]
     have hQ (i:I) (hi:i∈ F):den*(event (Q i)).card≤ num*Fintype.card Ω:=by
       obtain ⟨z,_,hz⟩:=mem_image.mp hi
       have he:event (Q i)=event (R (center v.1 z.1).val z.2 (v.2.1 z)):=by
         ext o
         simp only [mem_event,Q]
         constructor
         · rintro ⟨z',hz',hr⟩
           rwa [h (hz'.trans hz.symm)] at hr
         · exact fun hzR=>⟨z,hz,hzR⟩
       rw [he]
       exact hR _ _ _
     have hsub:good v⊆ y27 F Q:=by
       intro f hf
       have hf': ∀ z,R (center v.1 z.1).val z.2 (v.2.1 z) (f (v.2.2 z)):=
         (mem_event.mp (show f∈ event _ from hf)).2
       apply z523.mpr
       intro i hi
       obtain ⟨z,_,hz⟩:=mem_image.mp hi
       exact ⟨z,hz,by rw [← hz]; exact hf' z⟩
     rw [← hF]
     exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans (z467 F Q den num hQ)
   · have he:good v= ∅ :=by
       ext f; simp [good,h]
     simp [he]
lemma z525 (k den num:ℕ) (R:C→ Bool→ W→Ω→ Prop)
   (hR: ∀ c v w,den*(event (R c v w)).card≤ num*Fintype.card Ω)
   (hk:0< k) (hd:0< den)
   (hm:8*Fintype.card C*((Fintype.card W*Fintype.card I)*num)^2≤
     k*den^2):
   2^k*(event (y39 k R:(I→Ω)→ Prop)).card≤ Fintype.card (I→Ω):=by
 let X:=(Fintype.card W*Fintype.card I)*num
 let B:=(event (y39 k R:(I→Ω)→ Prop)).card
 let A:=Fintype.card (I→Ω)
 have he:(den^2)^k*B≤(Fintype.card C).choose k*(X^2)^k*A:=by
   have h:=z524 (I:=I) k den num R hR
   rw [← Nat.pow_mul, ← Nat.pow_mul]
   dsimp only [B,X,A]
   rw [Nat.mul_pow]
   simpa only [Nat.mul_assoc] using h
 exact E8.Rect.z335 (Nat.pow_pos hd) hk hm he
lemma z526 {k:ℕ} (R:C→ Bool→ W→Ω→ Prop) (f:I→Ω)
   (L:List C) (hL:L.Nodup) (hk:k≤ L.length)
   (a:C→ Bool→ I) (w:C→ Bool→ W)
   (ha:Set.InjOn (fun z:C× Bool=>a z.1 z.2)
     {z | z.1∈ L})
   (hw: ∀ c∈ L, ∀ b,R c b (w c b) (f (a c b))):
   y39 k R f:=by
 obtain ⟨K,hKL,hK⟩:=Finset.exists_subset_card_eq
   (by simpa only [List.toFinset_card_of_nodup hL] using hk:
     k≤ L.toFinset.card)
 let K':y90 C k:=⟨K,mem_powersetCard.mpr ⟨subset_univ _,hK⟩⟩
 have hm (x:Fin k):(center K' x).val∈ L:=
   List.mem_toFinset.mp (hKL (center K' x).property)
 refine ⟨K',fun z=>w (center K' z.1).val z.2,
   fun z=>a (center K' z.1).val z.2, ?_, ?_⟩
 · intro x y hxy
   have e:((center K' x.1).val,x.2)=((center K' y.1).val,y.2):=
     ha (hm x.1) (hm y.1) hxy
   exact Prod.ext ((center K').injective (Subtype.ext (congrArg Prod.fst e)))
     (congrArg (fun z:C× Bool=>z.2) e)
 · intro z
   exact hw _ (hm z.1) _
def y28 (P:Finset C) (target:Bool→ W→ C)
   (c:C) (z:Bool) (w:W) (σ:Equiv.Perm C):Prop:=
 c≠ target z w∧y16 P c (target z w) σ
lemma z527 (P:Finset C) (target:Bool→ W→ C) (k:ℕ)
   (hk:0< k) (hm:0< Fintype.card C)
   (hmean:8*Fintype.card C*
     ((Fintype.card W*Fintype.card I)*P.card^2)^2≤ k*((Fintype.card C)^2)^2):
   2^k*(event (y39 k (y28 P target):(I→ Equiv.Perm C)→ Prop)).card≤
     Fintype.card (I→ Equiv.Perm C):=by
 apply z525 k _ _ _ _ hk (Nat.pow_pos hm) hmean
 intro c z w
 by_cases h:c=target z w
 · have he:event (y28 P target c z w)= ∅ :=by
     ext σ; simp [y28,h]
   simp [he]
 · have he:event (y28 P target c z w)=event (y16 P c (target z w)):=by
     ext σ; simp [y28,h]
   rw [he]
   exact z475 P h
end
end E8.RandB
end

-- PackedBase
section
namespace E8.RandB
open Finset
open scoped Classical
noncomputable section
variable {α I W:Type} [Fintype α] [Fintype I] [Fintype W]
omit [Fintype α] [Fintype I] in
lemma z528 {L:List α} {a b:α→ I}
   (h:L.Pairwise (fun x y=>¬ Base.collision a b x y))
   {x y:α} (hx:x∈ L) (hy:y∈ L) (hne:x≠ y):
   ¬ Base.collision a b x y:=by
 induction L with
 | nil=>simp at hx
 | cons c L ih=>
   obtain ⟨hc,hl⟩:=List.pairwise_cons.mp h
   rcases List.mem_cons.mp hx with hxc | hx
   · rcases List.mem_cons.mp hy with hyc | hy
     · exact (hne (hxc.trans hyc.symm)).elim
     · rw [hxc]; exact hc y hy
   · rcases List.mem_cons.mp hy with hyc | hy
     · rw [hyc]; exact fun hz=>hc x hx (Base.z195 hz)
     · exact ih hl hx hy
lemma z529 (P:Finset α) (p:I→ Equiv.Perm α)
   (L:Finset α) (R:α→ Bool→ W→ Equiv.Perm α→ Prop) (k:ℕ)
   (hr: ∀ c v w σ,R c v w σ→ c∈ supp P σ)
   (hh: ∀ c∈ L, ∃ (i j:I) (u v:W),i≠ j∧R c false u (p i)∧R c true v (p j))
   (hk:k*(2*P.card)< L.card):
   y39 k R p:=by
 by_cases hn:Nonempty I
 · classical
   have hW:Nonempty W:=by
     obtain ⟨c,hc⟩:=card_pos.mp (Nat.zero_lt_of_lt hk)
     obtain ⟨_,_,u,_,_⟩:=hh c hc
     exact ⟨u⟩
   let invalid:=fun c:α=>((Classical.choice hn:I),(Classical.choice hn:I),
       (Classical.choice hW:W),(Classical.choice hW:W))
   have s: ∀ c:α, ∃ (a:I× I× W× W),
       c∈ L→ a.1≠ a.2.1∧R c false a.2.2.1 (p a.1)∧R c true a.2.2.2 (p a.2.1):=by
     intro c
     by_cases h:c∈ L
     · obtain ⟨i,j,u,v,hp⟩:=hh c h
       exact ⟨(i,j,u,v),fun _=>hp⟩
     · exact ⟨invalid c,fun hc=>(h hc).elim⟩
   choose z hz using s
   let a:α→ I:=fun c=>(z c).1
   let b:α→ I:=fun c=>(z c).2.1
   have hload:=Base.z199 L.toList L.nodup_toList a b (fun i=>(supp P (p i)).toList)
     P.card (fun _=>by simp) (fun c hc=>by
       have h:=hz c (mem_toList.mp hc)
       exact ⟨mem_toList.mpr (hr _ _ _ _ h.2.1),mem_toList.mpr (hr _ _ _ _ h.2.2)⟩)
   obtain ⟨G,hG,hpair,hsize⟩:=Base.z198 L.toList a b P.card hload
   have hs:k≤ G.length:=by
     apply Nat.le_of_not_gt
     intro h
     have hh:=Nat.mul_le_mul_right (2*P.card) (Nat.le_of_lt h)
     rw [length_toList] at hsize
     omega
   let idx:α→ Bool→ I:=fun c e=>bif e then b c else a c
   let lab:α→ Bool→ W:=fun c e=>bif e then (z c).2.2.2 else (z c).2.2.1
   refine z526 R p G (hG.nodup L.nodup_toList) hs idx lab ?_ ?_
   · rintro ⟨c,e⟩ hc ⟨d,f⟩ hd h
     by_cases he:c=d
     · subst d
       have hd':=(hz c (mem_toList.mp (hG.subset hc))).1
       have hf:e=f:=by cases e<;> cases f<;> simp [idx,a,b,hd',Ne.symm hd'] at h ⊢
       exact Prod.ext rfl hf
     · have hno:=z528 hpair hc hd he
       exfalso
       apply hno
       unfold Base.collision Base.uses
       cases e<;> cases f<;> simp only [idx,Bool.cond_false,Bool.cond_true] at h<;> grind
   · intro c hc e
     have h:=hz c (mem_toList.mp (hG.subset hc))
     cases e
     · exact h.2.1
     · exact h.2.2
 · obtain ⟨c,hc⟩:=card_pos.mp (Nat.zero_lt_of_lt hk)
   obtain ⟨i,_,_,_,_⟩:=hh c hc
   exact (hn ⟨i⟩).elim
end
end E8.RandB
end

-- LowBaseScale
section
namespace E8.Bgt
open Filter
noncomputable section
def pairJ (q:ℕ):= ⌈ordR q^(1 / 1000:ℝ)⌉₊
def pairK (q:ℕ):= ⌈ordR q^(3 / 1000:ℝ)⌉₊
def lowK (q l:ℕ):= ⌈(l:ℝ)^2*ordR q^(-4 / 100:ℝ)⌉₊
structure PairScale (q s t:ℕ):Prop where
 h1:8*t*s^2≤ pairJ q*(q^9)^2
 h2:8*(q^9)*(t*s^2)^2≤ pairK q*((q^9)^2)^2
 size:(s:ℝ)*(pairJ q:ℝ)+2+2*(s:ℝ)*(pairK q:ℝ)≤
   ordR q^(5 / 1000:ℝ)
 prob1:2*q^2*(q^9)^2≤2^pairJ q
 prob2:2*q^2*(q^9)^2≤2^pairK q
structure LowScale (q s t l:ℕ):Prop where
 h1:8*t*s^2*l^2≤ lowK q l*(q^9)^2
 h2:8*(q^9)*(l*t*s^2)^2≤ lowK q l*((q^9)^2)^2
 size:(l:ℝ)+3*(s:ℝ)*(lowK q l:ℝ)≤
   (l:ℝ)^2*ordR q^(-35 / 1000:ℝ)
 prob:100*(q^10)^2*(q^9+1)*2*(q^9)^l≤2^lowK q l
private theorem z530 {a b C:ℝ} (hab:a< b) (hC:0< C):
   ∀ᶠ q:ℕ in atTop,C*ordR q^a≤ ordR q^b:=by
 have ht:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 filter_upwards [ht.eventually (Asymp.z160 (k:=0) hab hC)] with q h
 simp only [Real.rpow_zero,mul_one] at h
 exact h
private theorem z531:
   ∀ᶠ q:ℕ in atTop,32*Real.log (ordR q)≤ ordR q^(1 / 1000:ℝ):=by
 have ht:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 filter_upwards [ht.eventually (Asymp.z160
   (a:=0) (b:=1 / 1000) (k:=1) (C:=32) (by norm_num) (by norm_num))] with q h
 simp only [Real.rpow_one,Real.rpow_zero,mul_one] at h
 exact h
private theorem z532 {n e k:ℕ} (hn:0< n)
   (h:2*(e:ℝ)*Real.log n≤(k:ℝ)):n^e≤2^k:=by
 have ht:(1 / 2:ℝ)≤ Real.log 2:=by
   have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
   norm_num at hh
   linarith
 have h':(n:ℝ)^e≤(2:ℝ)^k:=by
   rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
   linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k)]
 exact_mod_cast h'
private theorem z533:
   ∀ᶠ q:ℕ in atTop, ∀ s d:ℕ,0< d→(s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     8*(nBlk q s d:ℝ)*(s:ℝ)^2≤
       ordR q^(-4 / 100:ℝ)*((q^9:ℕ):ℝ)^2∧
     8*((q^9:ℕ):ℝ)*((nBlk q s d:ℝ)*(s:ℝ)^2)^2≤
       ordR q^(-4 / 100:ℝ)*(((q^9:ℕ):ℝ)^2)^2:=by
 filter_upwards [eventually_gt_atTop (0:ℕ),
     z530 (a:= -4997 / 10000) (b:= -4 / 100) (C:=8) (by norm_num) (by norm_num),
     z530 (a:= -994 / 10000) (b:= -4 / 100) (C:=8) (by norm_num) (by norm_num)]
   with q hq h1 h2
 intro s d hd hs
 have hn:=z161 hq
 have hp:=zero_lt_one.trans_le hn
 have hdr:(1:ℝ)≤ d:=by exact_mod_cast hd
 have hd0:=le_mul_of_one_le_right
   (by positivity:0≤(nBlk q s d:ℝ)*(s:ℝ)) hdr
 have hd1:=hd0.trans (z172 q s d)
 have hD:(nBlk q s d:ℝ)*(s:ℝ)^2≤
     ((q^9:ℕ):ℝ)^2*ordR q^(-4997 / 10000:ℝ):=by
   rw [sq, ← mul_assoc]
   refine (mul_le_mul hd1 hs (by positivity) (by unfold rate; positivity)).trans ?_
   rw [mul_assoc,rate, ← Real.rpow_add hp]
   exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
     (by positivity)
 constructor
 · rw [mul_assoc]
   refine (mul_le_mul_of_nonneg_left hD (by norm_num:(0:ℝ)≤8)).trans ?_
   rw [mul_comm _ (ordR q^_), ← mul_assoc]
   exact mul_le_mul_of_nonneg_right h1 (by positivity)
 · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD 2)
     (by positivity:(0:ℝ)≤8*((q^9:ℕ):ℝ))).trans ?_
   have he:((q^9:ℕ):ℝ)*(ordR q^(-4997 / 10000:ℝ))^2=
       ordR q^(-994 / 10000:ℝ):=by
     rw [z162, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
     norm_num
   have hh:=mul_le_mul_of_nonneg_right h2
     (by positivity:(0:ℝ)≤(((q^9:ℕ):ℝ)^2)^2)
   rw [← he] at hh
   convert hh using 1
   ring
private theorem z534 {q s:ℕ} (hq:0< q)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ))
   (h8:8*ordR q^(31 / 10000:ℝ)≤ ordR q^(5 / 1000:ℝ)):
   (s:ℝ)*(pairJ q:ℝ)+2+2*(s:ℝ)*(pairK q:ℝ)≤
     ordR q^(5 / 1000:ℝ):=by
 have hn:=z161 hq
 have hp:=zero_lt_one.trans_le hn
 have h3:=Real.one_le_rpow hn (by norm_num:(0:ℝ)≤3 / 1000)
 have hc: ∀ a:ℝ,a≤3 / 1000→
     (⌈ordR q^a⌉₊ :ℝ)≤2*ordR q^(3 / 1000:ℝ):=by
   intro a ha
   have hu:=Nat.ceil_lt_add_one (Real.rpow_nonneg hp.le a)
   linarith [Real.rpow_le_rpow_of_exponent_le hn ha]
 have hm: ∀ x:ℝ,0≤ x→ x≤2*ordR q^(3 / 1000:ℝ)→
     (s:ℝ)*x≤2*ordR q^(31 / 10000:ℝ):=by
   intro x hx h
   refine (mul_le_mul hs h hx (by positivity)).trans ?_
   rw [mul_left_comm, ← Real.rpow_add hp]
   norm_num
 have hj:(s:ℝ)*(pairJ q:ℝ)≤2*ordR q^(31 / 10000:ℝ):=
   hm _ (by positivity) (hc (1 / 1000) (by norm_num))
 have hk:(s:ℝ)*(pairK q:ℝ)≤2*ordR q^(31 / 10000:ℝ):=
   hm _ (by positivity) (hc (3 / 1000) le_rfl)
 linarith [Real.one_le_rpow hn (by norm_num:(0:ℝ)≤31 / 10000)]
lemma z535:
   ∀ᶠ q:ℕ in atTop, ∀ s d:ℕ,0< d→(s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     PairScale q s (nBlk q s d):=by
 filter_upwards [z533,eventually_ge_atTop (2:ℕ),z531,
     z530 (a:=31 / 10000) (b:=5 / 1000) (C:=8) (by norm_num) (by norm_num)]
   with q hw hq hlog h8
 intro s d hd hs
 have hq0:0< q:=by omega
 have hn:=z161 hq0
 have hj:ordR q^(1 / 1000:ℝ)≤(pairJ q:ℝ):=Nat.le_ceil _
 have hk:ordR q^(1 / 1000:ℝ)≤(pairK q:ℝ):=
   (Real.rpow_le_rpow_of_exponent_le hn (by norm_num:(1 / 1000:ℝ)≤3 / 1000)).trans
     (Nat.le_ceil _)
 have ha:=Real.rpow_le_rpow_of_exponent_le hn (by norm_num:(-4 / 100:ℝ)≤1 / 1000)
 have hprob: ∀ k:ℕ,ordR q^(1 / 1000:ℝ)≤(k:ℝ)→
     2*q^2*(q^9)^2≤2^k:=by
   intro k hk'
   calc
     2*q^2*(q^9)^2≤ q^10*q^2*(q^9)^2:=
       Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hq.trans (Nat.le_self_pow (by decide) q)))
     _=(q^10)^3:=by ring
     _≤2^k:=z532 (pow_pos hq0 _) (by
       change 2*((3:ℕ):ℝ)*Real.log (ordR q)≤(k:ℝ)
       norm_num
       linarith [Real.log_nonneg hn])
 obtain ⟨h1,h2⟩:=hw s d hd hs
 refine ⟨?_, ?_,z534 hq0 hs h8,hprob _ hj,hprob _ hk⟩
 · have hh:=h1.trans (mul_le_mul_of_nonneg_right (ha.trans hj) (by positivity))
   exact_mod_cast hh
 · have hh:=h2.trans (mul_le_mul_of_nonneg_right (ha.trans hk) (by positivity))
   exact_mod_cast hh
private theorem z536 {q l:ℕ} (hq:0< q)
   (hl:ordR q^(38 / 100:ℝ)≤(l:ℝ)):
   1≤(l:ℝ)∧(l:ℝ)*ordR q^(1 / 1000:ℝ)≤
     (l:ℝ)^2*ordR q^(-4 / 100:ℝ):=by
 have hn:=z161 hq
 have hp:=zero_lt_one.trans_le hn
 refine ⟨(Real.one_le_rpow hn (by norm_num)).trans hl, ?_⟩
 rw [sq,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
 refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (by positivity))
 rw [← Real.rpow_add hp]
 exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
private theorem z537 {q l s:ℕ} (hq:0< q)
   (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ))
   (hl:ordR q^(38 / 100:ℝ)≤(l:ℝ))
   (h7:7*ordR q^(-399 / 10000:ℝ)≤ ordR q^(-35 / 1000:ℝ)):
   (l:ℝ)+3*(s:ℝ)*(lowK q l:ℝ)≤(l:ℝ)^2*ordR q^(-35 / 1000:ℝ):=by
 have hn:=z161 hq
 have hp:=zero_lt_one.trans_le hn
 obtain ⟨hl1,hl2⟩:=z536 hq hl
 have hl3:=(le_mul_of_one_le_right (Nat.cast_nonneg l)
   (Real.one_le_rpow hn (by norm_num:(0:ℝ)≤1 / 1000))).trans hl2
 have hk:(lowK q l:ℝ)≤2*((l:ℝ)^2*ordR q^(-4 / 100:ℝ)):=by
   unfold lowK
   have hu:=Nat.ceil_lt_add_one
     (by positivity:0≤(l:ℝ)^2*ordR q^(-4 / 100:ℝ))
   linarith
 have hsl:(s:ℝ)*(lowK q l:ℝ)≤
     2*((l:ℝ)^2*ordR q^(-399 / 10000:ℝ)):=by
   refine (mul_le_mul hs hk (by positivity) (by positivity)).trans ?_
   have he:ordR q^(1 / 10000:ℝ)*ordR q^(-4 / 100:ℝ)=
       ordR q^(-399 / 10000:ℝ):=by
     rw [← Real.rpow_add hp]
     norm_num
   rw [← he]
   exact le_of_eq (by ring)
 have hl4:=hl3.trans (mul_le_mul_of_nonneg_left
   (Real.rpow_le_rpow_of_exponent_le hn (by norm_num:(-4 / 100:ℝ)≤ -399 / 10000))
   (sq_nonneg _))
 linarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg (l:ℝ))]
private theorem z538 {q l:ℕ} (hq:400≤ q)
   (hl:ordR q^(38 / 100:ℝ)≤(l:ℝ))
   (hlog:32*Real.log (ordR q)≤ ordR q^(1 / 1000:ℝ)):
   100*(q^10)^2*(q^9+1)*2*(q^9)^l≤2^lowK q l:=by
 have hq0:0< q:=by omega
 have hn:=z161 hq0
 have hm:q^9≤ q^10:=Nat.pow_le_pow_right hq0 (by decide)
 have h1:1≤ q^10:=Nat.one_le_pow _ _ hq0
 have h4:400≤ q^10:=hq.trans (Nat.le_self_pow (by decide) q)
 obtain ⟨hl1,hl2⟩:=z536 hq0 hl
 have hh:(l:ℝ)*(32*Real.log (ordR q))≤(lowK q l:ℝ):=
   ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans hl2).trans (Nat.le_ceil _)
 have hln:=Real.log_nonneg hn
 calc
   100*(q^10)^2*(q^9+1)*2*(q^9)^l≤
       100*(q^10)^2*(2*q^10)*2*(q^10)^l:=by
     apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hm _)
     exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
   _=400*(q^10)^3*(q^10)^l:=by ring
   _≤ q^10*(q^10)^3*(q^10)^l:=
     Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
   _=(q^10)^(4+l):=by rw [pow_add]; ring
   _≤2^lowK q l:=z532 (pow_pos hq0 _) (by
     change 2*((4+l:ℕ):ℝ)*Real.log (ordR q)≤_
     push_cast
     linarith [mul_le_mul_of_nonneg_right hl1 hln])
lemma z539:
   ∀ᶠ q:ℕ in atTop, ∀ s d:ℕ,0< d→(s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     ∀ l:ℕ,ordR q^(38 / 100:ℝ)≤(l:ℝ)→
     LowScale q s (nBlk q s d) l:=by
 filter_upwards [z533,eventually_ge_atTop (400:ℕ),z531,
     z530 (a:= -399 / 10000) (b:= -35 / 1000) (C:=7) (by norm_num) (by norm_num)]
   with q hw hq hlog h7
 intro s d hd hs l hl
 have hq0:0< q:=by omega
 obtain ⟨h1,h2⟩:=hw s d hd hs
 have hk:(l:ℝ)^2*ordR q^(-4 / 100:ℝ)≤(lowK q l:ℝ):=Nat.le_ceil _
 refine ⟨?_, ?_,z537 hq0 hs hl h7,z538 hq hl hlog⟩
 · have hh:=mul_le_mul_of_nonneg_left h1 (sq_nonneg (l:ℝ))
   rw [← mul_assoc ((l:ℝ)^2) (ordR q^_)] at hh
   have hu:=mul_le_mul_of_nonneg_right hk (sq_nonneg ((q^9:ℕ):ℝ))
   have ht:8*(nBlk q s d:ℝ)*(s:ℝ)^2*(l:ℝ)^2≤
       (lowK q l:ℝ)*((q^9:ℕ):ℝ)^2:=by
     refine le_trans (le_of_eq ?_) (hh.trans hu)
     ring
   exact_mod_cast ht
 · have hh:=mul_le_mul_of_nonneg_left h2 (sq_nonneg (l:ℝ))
   have hu:=mul_le_mul_of_nonneg_right hk (sq_nonneg (((q^9:ℕ):ℝ)^2))
   have ht:8*((q^9:ℕ):ℝ)*((l:ℝ)*(nBlk q s d:ℝ)*(s:ℝ)^2)^2≤
       (lowK q l:ℝ)*(((q^9:ℕ):ℝ)^2)^2:=by
     rw [← mul_assoc ((l:ℝ)^2) (ordR q^_)] at hh
     refine le_trans (le_of_eq ?_) (hh.trans hu)
     ring
   exact_mod_cast ht
end
end E8.Bgt
end

-- RowBase
section
namespace E8.RandB
open Finset
open scoped Classical
noncomputable section
variable {α I:Type} [Fintype α] [Fintype I]
def rowsAtLeast (P:Finset α) (p:I→ Equiv.Perm α) (U:Finset α) (x:ℕ):Finset α:=
 univ.filter fun a=>x≤(supRow P p a∩U).card
def y69 (U W:Finset α) (P:Finset α) (σ:Equiv.Perm α):Prop:=
 ∃ a∈ W, ∃ b∈ U,a≠ b∧y16 P a b σ
lemma z540 (U W P:Finset α):
   (Fintype.card α)^2*(event (y69 U W P)).card≤
     (W.card*U.card*P.card^2)*Fintype.card (Equiv.Perm α):=by
 let T:=W×ˢ U
 let eb (e:α×α):=event (fun σ:Equiv.Perm α=>e.1≠ e.2∧y16 P e.1 e.2 σ)
 rw [← card_product,Nat.mul_assoc]
 refine E8.Trial.z242 _ T eb _ _ ?_ ?_
 · intro σ hσ
   obtain ⟨a,ha,b,hb,hn,hp⟩:=(mem_event (P:=y69 U W P)).mp hσ
   exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_event.mpr ⟨hn,hp⟩⟩
 · intro e _
   by_cases h:e.1=e.2
   · simp [eb,h,event]
   · have he:eb e=event (y16 P e.1 e.2):=by
       ext σ
       simp [eb,h]
     rw [he]
     exact z475 _ h
lemma z541 (P:Finset α) (p:I→ Equiv.Perm α) (U W:Finset α) (x:ℕ)
   (hx:2≤ x) (hW:W⊆ rowsAtLeast P p U x):
   W.card*x≤ count (y69 U W P) p*(2*P.card^2):=by
 let B:Finset I:=univ.filter fun i=>y69 U W P (p i)
 let seen (i:I) (a:α):Finset α:=U.filter fun b=>a≠ b∧y16 P a b (p i)
 let cells (i:I):Finset (α×α):=
   (W×ˢ U).filter fun z=>z.1≠ z.2∧y16 P z.1 z.2 (p i)
 have hc' (i:I):(cells i).card= ∑ a∈ W,(seen i a).card:=by
   simp only [cells,seen,card_filter,sum_product]
 have hc (i:I):(cells i).card≤ P.card^2:=by
   rw [Nat.pow_two, ← z471 P (p i), ← card_product]
   refine card_le_card ?_
   intro z hz
   rw [mem_product]
   exact (mem_filter.mp hz).2.2
 have hseen (a:α) (ha:a∈ W):
     x - 1≤ ∑ i∈ B,(seen i a).card:=by
   let C:=(supRow P p a∩U).erase a
   have hu:C.card≤ ∑ i∈ B,(seen i a).card:=by
     refine (card_le_card ?_).trans card_biUnion_le
     intro b hb
     obtain ⟨hn,hc⟩:=mem_erase.mp hb
     obtain ⟨hs,hU⟩:=mem_inter.mp hc
     obtain hm | ⟨i,hi,hb'⟩:=z477.mp hs
     · exact (hn hm).elim
     exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,a,ha,b,hU,hn.symm,hi,hb'⟩,
       mem_filter.mpr ⟨hU,hn.symm,hi,hb'⟩⟩
   have hc':(supRow P p a∩U).card - 1≤ C.card:=by
     by_cases h:a∈ supRow P p a∩U
     · exact (card_erase_of_mem h).symm.le
     · simp [C,erase_eq_of_notMem h]
   exact (Nat.sub_le_sub_right ((mem_filter.mp (hW ha)).2) 1).trans (hc'.trans hu)
 have he:W.card*(x-1)≤ count (y69 U W P) p*P.card^2:=by
   calc
     _= ∑ _a∈ W,(x-1):=(sum_const_nat (s:=W) (f:=fun _=>x-1) (fun _ _=>rfl)).symm
     _≤ ∑ a∈ W, ∑ i∈ B,(seen i a).card:=sum_le_sum (s:=W) (fun a ha=>hseen a ha)
     _= ∑ i∈ B,(cells i).card:=by rw [sum_comm]; simp only [hc']
     _≤ ∑ _i∈ B,P.card^2:=sum_le_sum (fun i _=>hc i)
     _=_:=sum_const_nat (fun _ _=>rfl)
 calc
   _≤ W.card*((x-1)+(x-1)):=Nat.mul_le_mul_left _ (by omega)
   _≤ count (y69 U W P) p*P.card^2+count (y69 U W P) p*P.card^2:=by
     rw [Nat.mul_add]
     exact Nat.add_le_add he he
   _=_:=by rw [Nat.two_mul,Nat.mul_add]
def y35 (s w x:ℕ):ℕ:=
 ⌈(w:ℝ)*x / (2*(s:ℝ)^2)⌉₊
lemma z542 (P U W:Finset α) (x:ℕ) (hm:0< Fintype.card α)
   (hx:2≤ x) (hP:0< P.card) (hW:0< W.card)
   (hmean:8*Fintype.card I*(W.card*U.card*P.card^2)≤
     y35 P.card W.card x*(Fintype.card α)^2):
   2^y35 P.card W.card x*
       (event (fun p:I→ Equiv.Perm α=>W⊆ rowsAtLeast P p U x)).card≤
     Fintype.card (I→ Equiv.Perm α):=by
 let k:=y35 P.card W.card x
 have hk:0< k:=by unfold k y35; exact Nat.ceil_pos.mpr (by positivity)
 have he:event (fun p:I→ Equiv.Perm α=>W⊆ rowsAtLeast P p U x)⊆
     event (fun p:I→ Equiv.Perm α=>k≤ count (y69 U W P) p):=by
   intro p hp
   have hh:=z541 P p U W x hx ((mem_event (P:=fun p:I→ Equiv.Perm α=>W⊆ rowsAtLeast P p U x)).mp hp)
   apply mem_event.mpr
   apply Nat.ceil_le.mpr
   exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hh)
 refine (Nat.mul_le_mul_left _ (card_le_card he)).trans ?_
 exact E8.Rect.z335 (Nat.pow_pos hm) hk hmean
   (z468 (I:=I) (y69 U W P) k _ _ (z540 U W P))
def y122 (P:Finset α) (l w x:ℕ):Finset (I→ Equiv.Perm α):=
 (((univ:Finset α).powersetCard l)×ˢ ((univ:Finset α).powersetCard w)).biUnion
   fun UW=>event (fun p=>UW.2⊆ rowsAtLeast P p UW.1 x)
lemma z543 (P:Finset α) (l w x:ℕ) (hm:0< Fintype.card α)
   (hx:2≤ x) (hP:0< P.card) (hw:0< w)
   (hmean:8*Fintype.card I*(w*l*P.card^2)≤
     y35 P.card w x*(Fintype.card α)^2):
   2^y35 P.card w x*(y122 (I:=I) P l w x).card≤
     (Fintype.card α)^(l+w)*Fintype.card (I→ Equiv.Perm α):=by
 let T:=((univ:Finset α).powersetCard l)×ˢ ((univ:Finset α).powersetCard w)
 have hcard:T.card≤(Fintype.card α)^(l+w):=by
   unfold T
   rw [card_product,card_powersetCard,card_powersetCard,card_univ,Nat.pow_add]
   exact Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
 refine (E8.Trial.z242 _ T _ _ _ (fun _ hx'=>mem_biUnion.mp hx') ?_).trans
   (Nat.mul_le_mul_right _ hcard)
 intro z hz
 have hzu:=(mem_powersetCard.mp (mem_product.mp hz).1).2
 have hzw:=(mem_powersetCard.mp (mem_product.mp hz).2).2
 rw [← hzw]
 exact z542 P z.1 z.2 x hm hx hP (by rwa [hzw]) (by rwa [hzu,hzw])
def y67 (P:Finset α) (admissible:ℕ→ℕ→ℕ→ Prop):Finset (I→ Equiv.Perm α):=
 (((range (Fintype.card α+1))×ˢ (range (Fintype.card α+1)))×ˢ
     (range (Fintype.card α+1))).biUnion fun z=>
   if admissible z.1.1 z.1.2 z.2 then y122 P z.1.1 z.1.2 z.2 else ∅
lemma z544 (P:Finset α) (admissible:ℕ→ℕ→ℕ→ Prop) (D:ℕ)
   (hm:0< Fintype.card α) (hP:0< P.card)
   (h: ∀ l w x,admissible l w x→
     2≤ x∧0< w∧
       8*Fintype.card I*(w*l*P.card^2)≤ y35 P.card w x*(Fintype.card α)^2∧
       D*(Fintype.card α)^(l+w)≤2^y35 P.card w x):
   D*(y67 (I:=I) P admissible).card≤
     (Fintype.card α+1)^3*Fintype.card (I→ Equiv.Perm α):=by
 let T:=((range (Fintype.card α+1))×ˢ (range (Fintype.card α+1)))×ˢ
     (range (Fintype.card α+1))
 have hC:T.card=(Fintype.card α+1)^3:=by simp [T,pow_succ]
 rw [← hC]
 refine E8.Trial.z242 _ T _ _ _ (fun _ hb=>mem_biUnion.mp hb) ?_
 intro z _
 by_cases ha:admissible z.1.1 z.1.2 z.2
 · rw [if_pos ha]
   obtain ⟨hx,hw,hμ,hD⟩:=h _ _ _ ha
   refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n:=z.1.1+z.1.2) hm)
   calc
     _=D*(Fintype.card α)^(z.1.1+z.1.2)*(y122 (I:=I) P z.1.1 z.1.2 z.2).card:=by ring
     _≤2^y35 P.card z.1.2 z.2*(y122 (I:=I) P z.1.1 z.1.2 z.2).card:=
       Nat.mul_le_mul_right _ hD
     _≤_:=z543 P _ _ _ hm hx hP hw hμ
 · simp [ha]
lemma z545 {P:Finset α} {admissible:ℕ→ℕ→ℕ→ Prop} {p:I→ Equiv.Perm α}
   (hp:p∉ y67 P admissible) (U:Finset α) (x:ℕ)
   (hx:x≤ Fintype.card α):
   ¬ admissible U.card (rowsAtLeast P p U x).card x:=by
 intro h
 let W:=rowsAtLeast P p U x
 apply hp
 refine mem_biUnion.mpr ⟨((U.card,W.card),x), ?_, ?_⟩
 · exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by simpa using Nat.lt_succ_of_le (card_le_univ U)),
     mem_range.mpr (by simpa using Nat.lt_succ_of_le (card_le_univ W))⟩,mem_range.mpr (Nat.lt_succ_of_le hx)⟩
 · rw [if_pos h]
   refine mem_biUnion.mpr ⟨(U,W),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
     mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,mem_event.mpr ?_⟩
   exact Subset.rfl
def twoIn (P U:Finset α) (σ:Equiv.Perm α):Prop:=
 2≤(supp P σ∩U).card
lemma z546 (P U:Finset α):
   (Fintype.card α)^2*(event (twoIn P U)).card≤
     (U.card^2*P.card^2)*Fintype.card (Equiv.Perm α):=by
 let T:=U×ˢ U
 let A (e:α×α):=event (fun σ:Equiv.Perm α=>e.1≠ e.2∧y16 P e.1 e.2 σ)
 rw [Nat.pow_two U.card, ← card_product,Nat.mul_assoc]
 refine E8.Trial.z242 _ T A _ _ ?_ ?_
 · intro σ hσ
   obtain ⟨a,ha,b,hb,hn⟩:=Finset.one_lt_card.mp ((mem_event (P:=twoIn P U)).mp hσ)
   obtain ⟨haP,haU⟩:=mem_inter.mp ha
   obtain ⟨hbP,hbU⟩:=mem_inter.mp hb
   exact ⟨(a,b),mem_product.mpr ⟨haU,hbU⟩,mem_event.mpr ⟨hn,haP,hbP⟩⟩
 · intro e _
   by_cases h:e.1=e.2
   · simp [A,h,event]
   · have he:A e=event (y16 P e.1 e.2):=by ext σ; simp [A,h]
     rw [he]
     exact z475 _ h
lemma z547 (P:Finset α) (p:I→ Equiv.Perm α) (U:Finset α) (k:ℕ)
   (hcount:count (twoIn P U) p< k)
   (hbad:U.card+3*P.card*k<(rowsAtLeast P p U 2).card):
   y39 k (fun c (_:Bool) (w: ↥U) σ=>c≠ w.val∧y16 P c w.val σ) p:=by
 let J:=univ.filter fun i=>twoIn P U (p i)
 let C:=U∪J.biUnion (fun i=>supp P (p i))
 let L:=rowsAtLeast P p U 2 \ C
 have hc:C.card≤ U.card+k*P.card:=by
   refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
   calc
     _≤ ∑ i∈ J,(supp P (p i)).card:=card_biUnion_le
     _=J.card*P.card:=by simp
     _≤ k*P.card:=Nat.mul_le_mul_right _ (Nat.le_of_lt hcount)
 have hl:k*(2*P.card)< L.card:=by
   unfold L
   rw [card_sdiff]
   have h:=(card_le_card (inter_subset_left:
     C∩rowsAtLeast P p U 2⊆ C)).trans hc
   rw [show 3*P.card*k=k*(2*P.card)+k*P.card by ring] at hbad
   omega
 refine z529 P p L
   (fun c (_:Bool) (w: ↥U) σ=>c≠ w.val∧y16 P c w.val σ) k
   (fun _ _ _ _ he=>he.2.1) ?_ hl
 intro c hc'
 obtain ⟨hrow,hC⟩:=mem_sdiff.mp hc'
 have hcU:c∉ U:=fun h=>hC (mem_union_left _ h)
 obtain ⟨a,ha,b,hb,hn⟩:=Finset.one_lt_card.mp (mem_filter.mp hrow).2
 obtain ⟨haRow,haU⟩:=mem_inter.mp ha
 obtain ⟨hbRow,hbU⟩:=mem_inter.mp hb
 have hca:c≠ a:=fun e=>hcU (e.symm ▸ haU)
 have hcb:c≠ b:=fun e=>hcU (e.symm ▸ hbU)
 obtain he | ⟨i,hic,hia⟩:=z477.mp haRow
 · exact (hca he.symm).elim
 obtain he | ⟨j,hjc,hjb⟩:=z477.mp hbRow
 · exact (hcb he.symm).elim
 have hij:i≠ j:=by
   intro he
   subst j
   have hi:i∈ J:=mem_filter.mpr ⟨mem_univ _,Finset.one_lt_card.mpr
     ⟨a,mem_inter.mpr ⟨hia,haU⟩,b,mem_inter.mpr ⟨hjb,hbU⟩,hn⟩⟩
   exact hC (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hic⟩))
 exact ⟨i,j,⟨a,haU⟩,⟨b,hbU⟩,hij,⟨hca,hic,hia⟩,⟨hcb,hjc,hjb⟩⟩
lemma z548 (P U:Finset α) (k:ℕ) (hk:0< k) (hm:0< Fintype.card α)
   (h1:8*Fintype.card I*(U.card^2*P.card^2)≤ k*(Fintype.card α)^2)
   (h2:8*Fintype.card α*((U.card*Fintype.card I)*P.card^2)^2≤
     k*((Fintype.card α)^2)^2):
   2^k*(event fun p:I→ Equiv.Perm α=>
     U.card+3*P.card*k<(rowsAtLeast P p U 2).card).card≤
       2*Fintype.card (I→ Equiv.Perm α):=by
 let A:=event (fun p:I→ Equiv.Perm α=>k≤ count (twoIn P U) p)
 let B:=event (y39 k (fun c (_:Bool) (w: ↥U) σ=>
   c≠ w.val∧y16 P c w.val σ):(I→ Equiv.Perm α)→ Prop)
 have hA:2^k*A.card≤ Fintype.card (I→ Equiv.Perm α):=
   E8.Rect.z335 (Nat.pow_pos hm) hk h1
     (z468 (I:=I) (twoIn P U) k _ _ (z546 P U))
 have hB:2^k*B.card≤ Fintype.card (I→ Equiv.Perm α):=by
   exact z527 (I:=I) P (fun _ (w: ↥U)=>w.val) k hk hm
     (by simpa only [Fintype.card_coe] using h2)
 have hs:(event fun p:I→ Equiv.Perm α=>
     U.card+3*P.card*k<(rowsAtLeast P p U 2).card)⊆ A∪B:=by
   intro p hp
   by_cases h:k≤ count (twoIn P U) p
   · exact mem_union_left _ (mem_event.mpr h)
   · apply mem_union_right _
     exact mem_event.mpr (z547 P p U k (Nat.lt_of_not_ge h)
       ((mem_event (P:=fun p:I→ Equiv.Perm α=>
         U.card+3*P.card*k<(rowsAtLeast P p U 2).card)).mp hp))
 refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le _ _))).trans ?_
 rw [Nat.mul_add,Nat.two_mul]
 exact Nat.add_le_add hA hB
def y86 (P:Finset α) (l k:ℕ):Finset (I→ Equiv.Perm α):=
 ((univ:Finset α).powersetCard l).biUnion fun U=>
   event fun p=>U.card+3*P.card*k<(rowsAtLeast P p U 2).card
lemma z537 (P:Finset α) (l k:ℕ) (hk:0< k) (hm:0< Fintype.card α)
   (h1:8*Fintype.card I*(l^2*P.card^2)≤ k*(Fintype.card α)^2)
   (h2:8*Fintype.card α*((l*Fintype.card I)*P.card^2)^2≤
     k*((Fintype.card α)^2)^2):
   2^k*(y86 (I:=I) P l k).card≤
     Fintype.card α^l*(2*Fintype.card (I→ Equiv.Perm α)):=by
 let T:=(univ:Finset α).powersetCard l
 have ht:T.card≤ Fintype.card α^l:=by
   unfold T
   rw [card_powersetCard,card_univ]
   exact Nat.choose_le_pow _ _
 refine (E8.Trial.z242 _ T _ _ _ (fun _ hz=>mem_biUnion.mp hz) ?_).trans
   (Nat.mul_le_mul_right _ ht)
 intro U hU
 have ht:=(mem_powersetCard.mp hU).2
 exact z548 P U k hk hm (by rwa [ht]) (by rwa [ht])
def y82 (P:Finset α) (admissible:ℕ→ Prop) (K:ℕ→ℕ):Finset (I→ Equiv.Perm α):=
 (range (Fintype.card α+1)).biUnion fun l=>
   if admissible l then y86 P l (K l) else ∅
lemma z549 (P:Finset α) (admissible:ℕ→ Prop) (K:ℕ→ℕ) (D:ℕ)
   (hm:0< Fintype.card α)
   (h: ∀ l,admissible l→
     0< K l∧
       8*Fintype.card I*(l^2*P.card^2)≤ K l*(Fintype.card α)^2∧
       8*Fintype.card α*((l*Fintype.card I)*P.card^2)^2≤ K l*((Fintype.card α)^2)^2∧
       D*2*Fintype.card α^l≤2^K l):
   D*(y82 (I:=I) P admissible K).card≤
     (Fintype.card α+1)*Fintype.card (I→ Equiv.Perm α):=by
 rw [← card_range (Fintype.card α+1)]
 refine E8.Trial.z242 _ _ _ _ _ (fun _ hb=>mem_biUnion.mp hb) ?_
 intro l _
 by_cases ha:admissible l
 · rw [if_pos ha]
   obtain ⟨hk,h1,h2,hD⟩:=h l ha
   refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by decide:0<2) (Nat.pow_pos (n:=l) hm))
   calc
     _=D*2*(Fintype.card α)^l*(y86 (I:=I) P l (K l)).card:=by ring
     _≤2^(K l)*(y86 (I:=I) P l (K l)).card:=Nat.mul_le_mul_right _ hD
     _≤_:=(z537 P l _ hk hm h1 h2).trans_eq (by ring)
 · simp [ha]
lemma z550 {P:Finset α} {admissible:ℕ→ Prop} {K:ℕ→ℕ} {p:I→ Equiv.Perm α}
   (hp:p∉ y82 P admissible K) (U:Finset α) (hU:admissible U.card):
   (rowsAtLeast P p U 2).card≤ U.card+3*P.card*K U.card:=by
 apply Nat.le_of_not_gt
 intro h
 apply hp
 refine mem_biUnion.mpr ⟨U.card,mem_range.mpr (Nat.lt_succ_of_le (card_le_univ U)), ?_⟩
 rw [if_pos hU]
 refine mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,mem_event.mpr h⟩
end
end E8.RandB
end

-- PairBase
section
namespace E8.RandB
open Finset
open scoped Classical
noncomputable section
variable {C I:Type} [Fintype C] [Fintype I]
def y41 (P:Finset C) (f:I→ Equiv.Perm C) (a b:C):Finset I:=
 univ.filter fun i=>y16 P a b (f i)
def y63 (P:Finset C) (f:I→ Equiv.Perm C) (a b:C):Finset C:=
 (y41 P f a b).biUnion fun i=>supp P (f i)
def y72 (P:Finset C) (f:I→ Equiv.Perm C) (a b:C):Finset C:=
 (supRow P f a∩supRow P f b) \ ({a,b}∪y63 P f a b)
omit [Fintype C] in
lemma z551 (P:Finset C) (f:I→ Equiv.Perm C) (a b:C):
   (y63 P f a b).card≤(y41 P f a b).card*P.card:=by
 unfold y63
 refine card_biUnion_le.trans_eq ?_
 simp only [supp,card_image_of_injective _ (Equiv.injective _),sum_const_nat]
lemma z552 (P:Finset C) (f:I→ Equiv.Perm C) (a b:C):
   (supRow P f a∩supRow P f b).card≤
     2+(y41 P f a b).card*P.card+(y72 P f a b).card:=by
 let S:=supRow P f a∩supRow P f b
 let T:=({a,b}:Finset C)∪y63 P f a b
 have hc:S⊆ T∪y72 P f a b:=by
   intro x hx
   by_cases h:x∈ T
   · exact mem_union_left _ h
   · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
 have htwo:({a,b}:Finset C).card≤2:=
   (card_insert_le _ _).trans (by simp)
 have hT:T.card≤2+(y41 P f a b).card*P.card:=
   (card_union_le _ _).trans (Nat.add_le_add htwo (z551 P f a b))
 exact ((card_le_card hc).trans (card_union_le _ _)).trans (Nat.add_le_add_right hT _)
def roots (a b:C) (v:Bool) (_:Unit):C:=if v then b else a
lemma z553 (P:Finset C) (f:I→ Equiv.Perm C) (a b:C) (k:ℕ)
   (hk:k*(2*P.card)<(y72 P f a b).card):
   y39 k (y28 P (roots a b)) f:=by
 apply z529 P f (y72 P f a b) (y28 P (roots a b)) k _ _ hk
 · intro c v w σ h
   exact h.2.1
 · intro c hc
   obtain ⟨hleft,hnot⟩:=mem_sdiff.mp hc
   obtain ⟨hA,hB⟩:=mem_inter.mp hleft
   have hca:c≠ a:=fun e=>hnot (mem_union_left _ (by simp [e]))
   have hcb:c≠ b:=fun e=>hnot (mem_union_left _ (by simp [e]))
   obtain ⟨i,hai,hci⟩:=(z477.mp hA).resolve_left hca
   obtain ⟨j,hbj,hcj⟩:=(z477.mp hB).resolve_left hcb
   have hne:i≠ j:=by
     intro h
     subst j
     apply hnot
     apply mem_union_right
     exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hai,hbj⟩,hci⟩
   refine ⟨i,j,(),(),hne,?_,?_⟩
   · exact ⟨hca,hci,hai⟩
   · exact ⟨hcb,hcj,hbj⟩
lemma z554 (P:Finset C) {a b:C} (h:a≠ b) (j:ℕ)
   (hj:0< j) (hm:0< Fintype.card C)
   (hmean:8*Fintype.card I*P.card^2≤ j*(Fintype.card C)^2):
   2^j*(event fun f:I→ Equiv.Perm C=>j≤(y41 P f a b).card).card≤
     Fintype.card (I→ Equiv.Perm C):=
 Rect.z335 (Nat.pow_pos hm) hj hmean
   (z468 (y16 P a b) j (P.card^2) ((Fintype.card C)^2) (z475 P h))
lemma z555 (P:Finset C) {j k cap D:ℕ} (hj:0< j) (hk:0< k)
   (hm:0< Fintype.card C)
   (hmean₁:8*Fintype.card I*P.card^2≤ j*(Fintype.card C)^2)
   (hmean₂:8*Fintype.card C*(Fintype.card I*P.card^2)^2≤ k*((Fintype.card C)^2)^2)
   (hcut:2+j*P.card+k*(2*P.card)≤ cap)
   (hscale₁:2*D*(Fintype.card C)^2≤2^j)
   (hscale₂:2*D*(Fintype.card C)^2≤2^k):
   D*(event fun f:I→ Equiv.Perm C=>∃ a b,a≠ b∧
       cap<(supRow P f a∩supRow P f b).card).card≤
     Fintype.card (I→ Equiv.Perm C):=by
 let S (v:C× C):=event (fun f:I→ Equiv.Perm C=>v.1≠ v.2∧
    cap<(supRow P f v.1∩supRow P f v.2).card)
 have hcover:(event fun f:I→ Equiv.Perm C=>∃ a b,a≠ b∧
     cap<(supRow P f a∩supRow P f b).card)=(univ:Finset (C× C)).biUnion S:=by
   ext f
   simp only [mem_event,mem_biUnion,mem_univ,true_and,S,Prod.exists]
 have hloc: ∀ v,(2*D*(Fintype.card C)^2)*(S v).card≤
     2*Fintype.card (I→ Equiv.Perm C):=by
   intro v
   by_cases hne:v.1=v.2
   · have he:S v= ∅ :=by ext f; simp [S,hne]
     simp [he]
   · let A:=event (fun f:I→ Equiv.Perm C=>j≤(y41 P f v.1 v.2).card)
     let B:=event (y39 k (y28 P (roots v.1 v.2)):(I→ Equiv.Perm C)→ Prop)
     have hs:S v⊆ A∪B:=by
       intro f hf
       by_cases h:j≤(y41 P f v.1 v.2).card
       · exact mem_union_left _ (mem_event.mpr h)
       · apply mem_union_right
         apply mem_event.mpr
         apply z553
         by_contra! hnew
         have htot:=z552 P f v.1 v.2
         have hb:=(Nat.add_le_add
             (Nat.add_le_add_left (Nat.mul_le_mul_right P.card (Nat.le_of_not_ge h)) 2)
             hnew).trans hcut
         exact (Nat.not_lt_of_ge (htot.trans hb)) (mem_event.mp hf).2
     have ha:=(Nat.mul_le_mul_right A.card hscale₁).trans
       (z554 P hne j hj hm hmean₁)
     have hb:=(Nat.mul_le_mul_right B.card hscale₂).trans
       (z527 (I:=I) P (roots v.1 v.2) k hk hm (by simpa using hmean₂))
     refine (Nat.mul_le_mul_left _ ((card_le_card hs).trans (card_union_le A B))).trans ?_
     rw [Nat.mul_add]
     conv_rhs=>rw [two_mul]
     exact Nat.add_le_add ha hb
 by_contra! h
 have hm':0<2*(Fintype.card C)^2:=by positivity
 have hb:(2*(Fintype.card C)^2)*
     (D*(event fun f:I→ Equiv.Perm C=>∃ a b,a≠ b∧
       cap<(supRow P f a∩supRow P f b).card).card)≤
       (2*(Fintype.card C)^2)*Fintype.card (I→ Equiv.Perm C):=by
   rw [hcover]
   calc
     _≤(2*D*(Fintype.card C)^2)* ∑ v:C× C,(S v).card:=by
       rw [← Nat.mul_assoc,show (2*(Fintype.card C)^2)*D=
         2*D*(Fintype.card C)^2 by ac_rfl]
       exact Nat.mul_le_mul_left _ card_biUnion_le
     _= ∑ v:C× C,(2*D*(Fintype.card C)^2)*(S v).card:=mul_sum _ _ _
     _≤ ∑ _v:C× C,2*Fintype.card (I→ Equiv.Perm C):=sum_le_sum (fun v _=>hloc v)
     _=_:=by simp [Fintype.card_prod,pow_two,Nat.mul_left_comm,Nat.mul_comm]
 exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left h hm')) hb
end
end E8.RandB
end

-- PairAsymptotic
section
namespace E8.RandB
open Filter E8.Bgt
open scoped Classical
noncomputable def pairBad {C I:Type} [Fintype C] [Fintype I] (P:Finset C) (cap:ℕ):
   Finset (I→ Equiv.Perm C):=
 event fun f=>∃ a b,a≠ b∧cap<(supRow P f a∩supRow P f b).card
private theorem z556 {V:Type} [Fintype V] (i:Fintype V) (Q:V→ Prop):
   @event V i Q=event Q:=
 congrArg (fun j=>@event V j Q) (Subsingleton.elim _ _)
private theorem z557 {V:Type} [Fintype V] (t:ℕ) (i:Fintype (Fin t→ V)):
   @Fintype.card (Fin t→ V) i=Fintype.card V^t:=by
 refine Eq.trans ?_ (Fintype.card_pi_const V t)
 exact congrArg (fun T=>@Fintype.card (Fin t→ V) T) (Subsingleton.elim _ _)
lemma z558 {m t j k cap D:ℕ} (P:Finset (Fin m))
   (hj:0< j) (hk:0< k) (hm:0< m)
   (hmean₁:8*t*P.card^2≤ j*m^2)
   (hmean₂:8*m*(t*P.card^2)^2≤ k*(m^2)^2)
   (hcut:2+j*P.card+k*(2*P.card)≤ cap)
   (hscale₁:2*D*m^2≤2^j)
   (hscale₂:2*D*m^2≤2^k):
   D*(pairBad (I:=Fin t) P cap).card≤ Fintype.card (Fin t→ Equiv.Perm (Fin m)):=by
 unfold pairBad
 have hb:=z555 (I:=Fin t) P (D:=D) (cap:=cap) hj hk
   (by simpa only [Fintype.card_fin] using hm)
   (by simpa only [Fintype.card_fin] using hmean₁)
   (by simpa only [Fintype.card_fin] using hmean₂)
   hcut (by simpa only [Fintype.card_fin] using hscale₁)
   (by simpa only [Fintype.card_fin] using hscale₂)
 rw [z556 (V:=Fin t→ Equiv.Perm (Fin m)) _ _] at hb
 rw [z557 t _] at hb
 simp only [Fintype.card_pi_const]
 exact hb
set_option maxHeartbeats 650000 in
lemma z559 {q s t:ℕ} (hq:0< q) (H:PairScale q s t)
   (P:Finset (Lab q)) (hP:P.card=s):
   q^2*(pairBad (I:=Fin t) P ⌊ordR q^(5/1000:ℝ)⌋₊).card≤
     Fintype.card (Fin t→ Equiv.Perm (Lab q)):=by
 obtain ⟨h1,h2,hsize,hp1,hp2⟩:=H
 have hn:0< ordR q:=lt_of_lt_of_le zero_lt_one (z161 hq)
 have hc:2+pairJ q*s+pairK q*(2*s)≤ ⌊ordR q^(5/1000:ℝ)⌋₊ :=by
   apply Nat.le_floor
   push_cast
   calc
     _=(s:ℝ)*(pairJ q:ℝ)+2+2*(s:ℝ)*(pairK q:ℝ):=by ring
     _≤_:=hsize
 have hj:0< pairJ q:=by unfold pairJ; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn _)
 have hk:0< pairK q:=by unfold pairK; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn _)
 have hc':2+pairJ q*P.card+pairK q*(2*P.card)≤
     ⌊ordR q^(5/1000:ℝ)⌋₊ :=by rw [hP]; exact hc
 change q^2*(pairBad (I:=Fin t) P _).card≤
   Fintype.card (Fin t→ Equiv.Perm (Fin (q^9)))
 exact z558 (t:=t) P hj hk (Nat.pow_pos hq)
   (hP.symm ▸ h1) (hP.symm ▸ h2) hc' hp1 hp2
lemma z560:
   ∀ᶠ q:ℕ in atTop, ∀ s d:ℕ,0< d→
     (s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     ∀ P:Finset (Lab q),P.card=s→
     q^2*(pairBad (I:=Fin (nBlk q s d)) P ⌊ordR q^(5/1000:ℝ)⌋₊).card≤
       Fintype.card (Fin (nBlk q s d)→ Equiv.Perm (Lab q)):=by
 filter_upwards [z535,eventually_gt_atTop (0:ℕ)] with q H hq
 exact fun s d hd hs P hP=>z559 hq (H s d hd hs) P hP
end E8.RandB
end

-- HighBaseScale
section
namespace E8.RandB
noncomputable def highK (s w x:ℕ):= ⌈(w:ℝ)*x / (2*(s:ℝ)^2)⌉₊
end E8.RandB
namespace E8.Bgt
open Filter E8.RandB
noncomputable section
structure HighScale (q s t l w x:ℕ):Prop where
 pos:0< highK s w x
 h1:8*t*(w*l*s^2)≤ highK s w x*(q^9)^2
 prob:100*q^2*(q^9+1)^3*(q^9)^(l+w)≤2^highK s w x
private theorem z561:
   ∀ᶠ q:ℕ in atTop,16*ordR q^(3 / 10000:ℝ)≤
     ordR q^(48 / 10000:ℝ)∧
     56*Real.log (ordR q)≤ ordR q^(8 / 10000:ℝ):=by
 have ht:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 filter_upwards [ht.eventually (Asymp.z160
     (a:=3 / 10000) (b:=48 / 10000) (k:=0) (C:=16) (by norm_num) (by norm_num)),
   ht.eventually (Asymp.z160
     (a:=0) (b:=8 / 10000) (k:=1) (C:=56) (by norm_num) (by norm_num))]
   with q ha hb
 simp only [Real.rpow_zero,Real.rpow_one,mul_one] at ha hb
 exact ⟨ha,hb⟩
private theorem z562 {q s l w x:ℕ} (hq:0< q)
   (hs:0< s) (hsize:(s:ℝ)≤ ordR q^(1 / 10000:ℝ))
   (hx: ⌊ordR q^(5 / 1000:ℝ)⌋₊ < x)
   (hwx:(l:ℝ)*ordR q^(1 / 1000:ℝ)<(w:ℝ)*x):
   (l:ℝ)*ordR q^(8 / 10000:ℝ)≤2*(highK s w x:ℝ)∧
   (w:ℝ)*ordR q^(48 / 10000:ℝ)≤2*(highK s w x:ℝ):=by
 have hn:=z161 hq
 have hp:=zero_lt_one.trans_le hn
 have hr:(w:ℝ)*x≤(highK s w x:ℝ)*(2*(s:ℝ)^2):=
   (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
 have he:(s:ℝ)^2≤ ordR q^(2 / 10000:ℝ):=by
   refine (pow_le_pow_left₀ (by positivity) hsize 2).trans ?_
   rw [← Real.rpow_mul_natCast hp.le]
   norm_num
 have hm:(w:ℝ)*x≤2*(highK s w x:ℝ)*ordR q^(2 / 10000:ℝ):=by
   rw [mul_left_comm _ (2:ℝ), ← mul_assoc] at hr
   exact hr.trans (mul_le_mul_of_nonneg_left he (by positivity))
 have h':ordR q^(5 / 1000:ℝ)<(x:ℝ):=
   lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hx)
 constructor
 · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (2 / 10000:ℝ))
   rw [mul_assoc, ← Real.rpow_add hp,show (8 / 10000+2 / 10000:ℝ)=1 / 1000 by norm_num]
   exact hwx.le.trans hm
 · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (2 / 10000:ℝ))
   rw [mul_assoc, ← Real.rpow_add hp,show (48 / 10000+2 / 10000:ℝ)=5 / 1000 by norm_num]
   exact (mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg w)).trans hm
private theorem z563 {q s d l w x:ℕ} (hq:0< q)
   (hd:0< d) (hs:(s:ℝ)≤ ordR q^(1 / 10000:ℝ))
   (hl:(l:ℝ)≤ ordR q^(1 / 2:ℝ))
   (ha:16*ordR q^(3 / 10000:ℝ)≤ ordR q^(48 / 10000:ℝ))
   (hb:(w:ℝ)*ordR q^(48 / 10000:ℝ)≤2*(highK s w x:ℝ)):
   8*nBlk q s d*(w*l*s^2)≤ highK s w x*(q^9)^2:=by
 have hn:=z161 hq
 have hp:=zero_lt_one.trans_le hn
 have hdr:(1:ℝ)≤ d:=by exact_mod_cast hd
 have hd0:=le_mul_of_one_le_right
   (by positivity:0≤(nBlk q s d:ℝ)*(s:ℝ)) hdr
 have hd1:=hd0.trans (z172 q s d)
 have hl':rate q*((l:ℝ)*s)≤ ordR q^(3 / 10000:ℝ):=by
   unfold rate
   refine (mul_le_mul_of_nonneg_left (mul_le_mul hl hs (by positivity) (by positivity))
     (by positivity)).trans ?_
   rw [← Real.rpow_add hp, ← Real.rpow_add hp]
   exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
 have h8:8*(w:ℝ)*(rate q*((l:ℝ)*s))≤(highK s w x:ℝ):=by
   have hu:=(mul_le_mul_of_nonneg_left hl' (by norm_num:(0:ℝ)≤16)).trans ha
   linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w)]
 have h:8*(nBlk q s d:ℝ)*((w:ℝ)*l*(s:ℝ)^2)≤
     (highK s w x:ℝ)*((q^9:ℕ):ℝ)^2:=by
   calc
     _=((nBlk q s d:ℝ)*(s:ℝ))*(8*w*((l:ℝ)*s)):=by ring
     _≤(((q^9:ℕ):ℝ)^2*rate q)*(8*w*((l:ℝ)*s)):=
       mul_le_mul_of_nonneg_right hd1 (by positivity)
     _=(8*(w:ℝ)*(rate q*((l:ℝ)*s)))*((q^9:ℕ):ℝ)^2:=by ring
     _≤_:=mul_le_mul_of_nonneg_right h8 (by positivity)
 exact_mod_cast h
private theorem z564 {q s l w x:ℕ} (hq:800≤ q) (hw:0< w)
   (hlog:56*Real.log (ordR q)≤ ordR q^(8 / 10000:ℝ))
   (hl':(l:ℝ)*ordR q^(8 / 10000:ℝ)≤2*(highK s w x:ℝ))
   (hw':(w:ℝ)*ordR q^(48 / 10000:ℝ)≤2*(highK s w x:ℝ)):
   100*q^2*(q^9+1)^3*(q^9)^(l+w)≤2^highK s w x:=by
 have hq0:0< q:=by omega
 have hn:=z161 hq0
 have hm:q^9≤ q^10:=Nat.pow_le_pow_right hq0 (by decide)
 have h1:1≤ q^9:=Nat.one_le_pow _ _ hq0
 have hln:=Real.log_nonneg hn
 have h2:(1 / 2:ℝ)≤ Real.log 2:=by
   have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
   norm_num at hh
   linarith
 have h3:=hlog.trans (Real.rpow_le_rpow_of_exponent_le hn
   (by norm_num:(8 / 10000:ℝ)≤48 / 10000))
 have hl4:=(mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg l)).trans hl'
 have hw4:=(mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg w)).trans hw'
 have hw1:(1:ℝ)≤(w:ℝ):=by exact_mod_cast hw
 have hend:(ordR q)^(3+(l+w))≤(2:ℝ)^highK s w x:=by
   have hp:=zero_lt_one.trans_le hn
   rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
   push_cast
   linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (highK s w x)),
     mul_le_mul_of_nonneg_right hw1 hln,mul_nonneg (Nat.cast_nonneg l) hln]
 calc
   100*q^2*(q^9+1)^3*(q^9)^(l+w)≤100*q^2*(2*q^9)^3*(q^10)^(l+w):=
     Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
       (Nat.pow_le_pow_left hm _)
   _=800*q^29*(q^10)^(l+w):=by ring
   _≤ q*q^29*(q^10)^(l+w):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq)
   _=(q^10)^(3+(l+w)):=by rw [pow_add]; ring
   _≤2^highK s w x:=by unfold ordR at hend; exact_mod_cast hend
lemma z565:
   ∀ᶠ q:ℕ in atTop, ∀ s d:ℕ,0< s→0< d→(s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     ∀ l w x:ℕ,(l:ℝ)≤ ordR q^(1 / 2:ℝ)→0< w→
       ⌊ordR q^(5 / 1000:ℝ)⌋₊ < x→
       (l:ℝ)*ordR q^(1 / 1000:ℝ)<(w:ℝ)*x→
       HighScale q s (nBlk q s d) l w x:=by
 filter_upwards [eventually_ge_atTop (800:ℕ),z561] with q hq h
 intro s d hs hd hsize l w x hl hw hx hwx
 have hq0:0< q:=by omega
 obtain ⟨hl',hw'⟩:=z562 hq0 hs hsize hx hwx
 have hx0:0< x:=by omega
 exact ⟨Nat.ceil_pos.mpr (by positivity),z563 hq0 hd hsize hl h.1 hw',
   z564 hq hw h.2 hl' hw'⟩
end
end E8.Bgt
end

-- RowScale
section
namespace E8.RandB
open E8.Bgt Filter Finset
open scoped Classical
noncomputable section
lemma z566 {V:Type} [Fintype V] (n:ℕ) (i:Fintype (Fin n→ V)):
   @Fintype.card (Fin n→ V) i=Fintype.card V^n:=by
 refine Eq.trans ?_ (Fintype.card_pi_const V n)
 exact congrArg (fun T=>@Fintype.card (Fin n→ V) T) (Subsingleton.elim _ _)
abbrev RowDraw (q t:ℕ):=Fin t→ Equiv.Perm (Lab q)
def y37 (q l:ℕ):Prop:=
 ordR q^(38/100:ℝ)≤(l:ℝ)∧(l:ℝ)≤ ordR q^(1/2:ℝ)
def lowGood {q t:ℕ} (P:Finset (Lab q)) (p:RowDraw q t):Prop:=
 ∀ U,y37 q U.card→
   ((rowsAtLeast P p U 2).card:ℝ)≤(U.card:ℝ)^2*ordR q^(-35/1000:ℝ)
def y48 (q l w x:ℕ):Prop:=
 y37 q l∧0< w∧ ⌊ordR q^(5/1000:ℝ)⌋₊ < x∧
   (l:ℝ)*ordR q^(1/1000:ℝ)<(w:ℝ)*(x:ℝ)
def highGood {q t:ℕ} (P:Finset (Lab q)) (p:RowDraw q t):Prop:=
 ∀ U,y37 q U.card→ ∀ x:ℕ, ⌊ordR q^(5/1000:ℝ)⌋₊ < x→
   ((rowsAtLeast P p U x).card:ℝ)*x≤(U.card:ℝ)*ordR q^(1/1000:ℝ)
lemma z568 {q s d:ℕ} (P:Finset (Lab q)) (hP:P.card=s)
   (p:RowDraw q (nBlk q s d))
   (h: ∀ l,y37 q l→ LowScale q s (nBlk q s d) l)
   (hp:p∉ y82 P (y37 q) (lowK q)):lowGood P p:=by
 intro U hU
 have hh:=z550 hp U hU
 have hc:((rowsAtLeast P p U 2).card:ℝ)≤
     (U.card:ℝ)+3*(P.card:ℝ)*(lowK q U.card:ℝ):=by exact_mod_cast hh
 rw [hP] at hc
 exact hc.trans (h _ hU).size
lemma z569 {q t:ℕ} (P:Finset (Lab q)) (p:RowDraw q t)
   (hp:p∉ y67 P (y48 q)):highGood P p:=by
 intro U hU x hx
 let W:=rowsAtLeast P p U x
 by_contra! h
 have hW:0< W.card:=by
   by_contra! hh
   rw [show W.card=0 by omega,Nat.cast_zero,zero_mul] at h
   exact (not_lt_of_ge (show 0≤(U.card:ℝ)*ordR q^(1 / 1000:ℝ) by
     unfold ordR; positivity)) h
 have hc:x≤ Fintype.card (Lab q):=by
   obtain ⟨w,hw⟩:=card_pos.mp hW
   have hh:=(mem_filter.mp hw).2
   exact hh.trans (card_le_univ _)
 exact (z545 hp U x hc) ⟨hU,hW,hx,h⟩
lemma z570:
   ∀ᶠ q:ℕ in atTop, ∀ s d (P:Finset (Lab q)),
     P.card=s→0< d→(s:ℝ)≤ ordR q^(1/10000:ℝ)→
     (100*q^2)*
       ((univ:Finset (RowDraw q (nBlk q s d))).filter (fun p=>¬ lowGood P p)).card≤
       Fintype.card (RowDraw q (nBlk q s d)):=by
 filter_upwards [z539,eventually_gt_atTop (0:ℕ)] with q hs hq
 intro s d P hP hd hs'
 let t:=nBlk q s d
 let m:=q^9
 let M:=(100*q^2)*(m+1)
 have hq':0< m:=Nat.pow_pos hq
 have hh (l:ℕ) (hl:y37 q l):=hs s d hd hs' l hl.1
 have hU:=z549 (I:=Fin t) P (y37 q) (lowK q) M (by simpa only [Fintype.card_fin] using hq') (by
   intro l hl
   have hc:=hh l hl
   simp only [Fintype.card_fin,hP]
   have hk:0< lowK q l:=by
     unfold lowK
     refine Nat.ceil_pos.mpr ?_
     have hl':0<(l:ℝ):=lt_of_lt_of_le (by unfold ordR; positivity) hl.1
     unfold ordR
     positivity
   refine ⟨hk, ?_,hc.h2, ?_⟩
   · convert hc.h1 using 1; ring
   · refine (Nat.le_trans ?_ hc.prob)
     have hq2:q^2≤(q^10)^2:=Nat.pow_le_pow_left (Nat.le_self_pow (by decide) q) _
     unfold M m
     exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
       (Nat.mul_le_mul_left _ hq2))))
 have he:((univ:Finset (RowDraw q t)).filter fun p=>¬ lowGood P p)⊆
     y82 P (y37 q) (lowK q):=by
   intro p hp
   by_contra! h
   exact (mem_filter.mp hp).2 (z568 P hP p hh h)
 apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
 calc
   _=M*((univ:Finset (RowDraw q t)).filter fun p=>¬ lowGood P p).card:=by
     change (m+1)*((100*q^2)*_)=M*_
     unfold M
     ac_rfl
   _≤ M*(y82 (I:=Fin t) P (y37 q) (lowK q)).card:=
     Nat.mul_le_mul_left _ (card_le_card he)
   _≤_:=by
     rw [z566 (V:=Equiv.Perm (Lab q)) t _] at hU
     simp only [Fintype.card_pi_const,RowDraw]
     simpa only [Fintype.card_fin,m,t] using hU
lemma z571:
   ∀ᶠ q:ℕ in atTop, ∀ s d (P:Finset (Lab q)),
     P.card=s→0< s→0< d→(s:ℝ)≤ ordR q^(1/10000:ℝ)→
     (100*q^2)*
       ((univ:Finset (RowDraw q (nBlk q s d))).filter (fun p=>¬ highGood P p)).card≤
       Fintype.card (RowDraw q (nBlk q s d)):=by
 filter_upwards [z565,eventually_gt_atTop (0:ℕ)] with q hs hq
 intro s d P hP hs₀ hd hs'
 let t:=nBlk q s d
 let m:=q^9
 let M:=(100*q^2)*(m+1)^3
 have hm:0< Fintype.card (Lab q):=by
   rw [Fintype.card_fin]; exact Nat.pow_pos hq
 have he:((univ:Finset (RowDraw q t)).filter fun p=>¬ highGood P p)⊆
     y67 P (y48 q):=by
   intro p hp
   by_contra! h
   exact (mem_filter.mp hp).2 (z569 P p h)
 have hU:=z544 (I:=Fin t) P (y48 q) M hm (hP.symm ▸ hs₀) (by
   intro l w x ht
   obtain ⟨hl,hw,hx,hr⟩:=ht
   have hh:=hs s d hs₀ hd hs' l w x hl.2 hw hx hr
   have ht:1≤ ⌊ordR q^(5/1000:ℝ)⌋₊ :=
     (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (z161 hq) (by norm_num))
   simp only [Fintype.card_fin,hP]
   exact ⟨by omega,hw,by simpa only [y35,highK] using hh.h1,
     by simpa only [M,m,y35,highK] using hh.prob⟩)
 apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.succ_pos m) (n:=3))
 calc
   _=M*((univ:Finset (RowDraw q t)).filter fun p=>¬ highGood P p).card:=by
     unfold M
     ac_rfl
   _≤ M*(y67 (I:=Fin t) P (y48 q)).card:=
     Nat.mul_le_mul_left _ (card_le_card he)
   _≤_:=by
     rw [z566 (V:=Equiv.Perm (Lab q)) t _] at hU
     simp only [Fintype.card_pi_const,RowDraw]
     simpa only [Fintype.card_fin,m,t] using hU
end
end E8.RandB
end

-- SelectRareBase
section
namespace E8.Bgt
open Filter
open scoped Classical
noncomputable section
variable {q t s:ℕ}
set_option maxHeartbeats 650000 in
private theorem z572 {q:ℕ} (a b:Finset (Lab q)):
   @Inter.inter _ (@Finset.instInter _ (fun x y:Lab q=>Classical.propDecidable (x=y))) a b=
     @Inter.inter _ (@Finset.instInter _ (instDecidableEqFin (q^9))) a b:=
 congrArg (fun i:DecidableEq (Lab q)=>@Inter.inter _ (@Finset.instInter _ i) a b)
   (Subsingleton.elim _ _)
set_option maxHeartbeats 650000 in
private theorem z573 {C I:Type} [Fintype C] [Fintype I]
   (P:Finset C) (cap:ℕ) (p:I→ Equiv.Perm C):
   p∈ RandB.pairBad P cap↔
   ∃ a b,a≠ b∧cap<(RandB.supRow P p a∩RandB.supRow P p b).card:=by
 unfold RandB.pairBad
 exact RandB.mem_event
set_option maxHeartbeats 650000 in
lemma z574 (H:Source q s)
   (ht:q^2*(RandB.pairBad (I:=Fin t) (selPos H) (y0 q)).card
     ≤ Fintype.card (BDraw q t)):
   q^2*(Trsp.bad (fun p:BDraw q t=>¬ y17 H p)).card≤
     Fintype.card (BDraw q t):=by
 have hs:Trsp.bad (fun p:BDraw q t=>¬ y17 H p)⊆
     RandB.pairBad (I:=Fin t) (selPos H) (y0 q):=by
   intro p hp
   rw [Trsp.mem_bad] at hp
   apply (z573 (selPos H) (y0 q) p).mpr
   unfold y17 at hp
   by_contra he
   apply hp
   intro i j hij
   exact Nat.le_of_not_gt fun h=>he ⟨i,j,hij,by
     simpa only [z572,support] using h⟩
 exact (Nat.mul_le_mul_left _ (Finset.card_le_card hs)).trans ht
set_option maxHeartbeats 650000 in
private theorem z575 {α:Type} (a b:Finset α)
   (dl dr:DecidableEq α):
   @Inter.inter (Finset α) (@Finset.instInter α dl) a b=
   @Inter.inter (Finset α) (@Finset.instInter α dr) b a:=by
 have e:dl=dr:=Subsingleton.elim _ _
 subst dr
 exact @Finset.inter_comm α dl a b
set_option maxHeartbeats 650000 in
lemma z576 (H:Source q s) (p:BDraw q t)
   (U:Finset (Lab q)) (x:ℕ):
   RandB.rowsAtLeast (selPos H) p U x=
     Finset.univ.filter (fun i=>x≤(U∩support H p i).card):=by
 ext i
 simp only [RandB.rowsAtLeast,Finset.mem_filter,Finset.mem_univ,true_and]
 apply Iff.of_eq
 apply congrArg (fun T:Finset (Lab q)=>x≤ T.card)
 exact z575 (RandB.supRow (selPos H) p i) U
   (Classical.decEq (Lab q)) (instDecidableEqFin (q^9))
set_option maxHeartbeats 650000 in
lemma z577 (H:Source q s) (p:BDraw q t)
   (h:RandB.lowGood (selPos H) p):y102 H p:=by
 intro U hU
 unfold y65
 apply Nat.le_floor
 rw [← z576]
 exact h U hU
set_option maxHeartbeats 650000 in
lemma z578 (H:Source q s) (p:BDraw q t)
   (h:RandB.highGood (selPos H) p):y89 H p:=by
 intro U hU x hx
 rw [← z576]
 exact h U hU x hx
set_option maxHeartbeats 650000 in
lemma z579 (H:Source q s) {D:ℕ}
   (ht:D*((Finset.univ:Finset (RandB.RowDraw q t)).filter
     (fun p=>¬ RandB.lowGood (selPos H) p)).card≤ Fintype.card (RandB.RowDraw q t)):
   D*(Trsp.bad (fun p:BDraw q t=>¬ y102 H p)).card≤ Fintype.card (BDraw q t):=by
 refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans ht
 intro p hp
 exact Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,fun h=>(Trsp.mem_bad _ _).mp hp (z577 H p h)⟩
set_option maxHeartbeats 650000 in
lemma z580 (H:Source q s) {D:ℕ}
   (ht:D*((Finset.univ:Finset (RandB.RowDraw q t)).filter
     (fun p=>¬ RandB.highGood (selPos H) p)).card≤ Fintype.card (RandB.RowDraw q t)):
   D*(Trsp.bad (fun p:BDraw q t=>¬ y89 H p)).card≤ Fintype.card (BDraw q t):=by
 refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans ht
 intro p hp
 exact Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,fun h=>(Trsp.mem_bad _ _).mp hp (z578 H p h)⟩
set_option maxHeartbeats 650000 in
lemma z581 {D E:ℕ} (hDE:D≤ E) {X:Type*} [Fintype X] (g:X→ Prop)
   (h:E*(Trsp.bad (fun x=>¬ g x)).card≤ Fintype.card X):
   D*(Trsp.bad (fun x=>¬ g x)).card≤ Fintype.card X:=
 (Nat.mul_le_mul_right _ hDE).trans h
set_option maxHeartbeats 650000 in
private theorem z582 {q s d t:ℕ} (H:Source q s)
   (ht:(100*q^2)*
     (RandB.event fun p:RandB.BDraw q t=>¬ RandB.LoadGood H d p).card≤
     Fintype.card (RandB.BDraw q t)):
   (100*q^2)*(Trsp.bad (fun p:BDraw q t=>¬ y71 H d p)).card≤
     Fintype.card (BDraw q t):=by
 have he:Trsp.bad (fun p:BDraw q t=>¬ y71 H d p)=
     RandB.event (fun p:RandB.BDraw q t=>¬ RandB.LoadGood H d p):=by
   ext p
   rw [Trsp.mem_bad,RandB.mem_event]
   simp only [RandB.LoadGood,RandB.loadMean,y71,selPos,RandB.sourcePositions,
     Tern.Block.positions,mul_div_assoc,mul_assoc]
 rw [he]
 rw [RandB.z513 (V:=BDraw q t) _ _ _,RandB.z512 (V:=Equiv.Perm (Lab q)) t _] at ht
 rw [RandB.z512 (V:=Equiv.Perm (Lab q)) t _]
 exact ht
set_option maxHeartbeats 650000 in
lemma z583:
   ∀ᶠ q:ℕ in atTop, ∀ {s d:ℕ} (H:Source q s),
     0< d→ d≤ s→(s:ℝ)≤ ordR q^(1 / 10000:ℝ)→
     q^2*(Trsp.bad (fun p:BDraw q (nBlk q s d)=>
       ¬ SelCtrl H d p)).card≤4*Fintype.card (BDraw q (nBlk q s d)):=by
 filter_upwards [RandB.z570,RandB.z571,
   RandB.z519,RandB.z560] with q dlo dhi dload dpair s d H hd hds hs
 have hw:q^2≤100*q^2:=by omega
 have hP:=z498 H
 apply z511
 · apply z581 hw
   exact z582 H (dload s d H hd hds hs)
 · exact z574 H (dpair s d hd hs _ hP)
 · apply z581 hw
   exact z579 H (dlo s d (selPos H) hP hd hs)
 · apply z581 hw
   exact z580 H (dhi s d (selPos H) hP (hd.trans_le hds) hd hs)
end
end E8.Bgt
end

-- MarkWedges
section
namespace E8.Wedge
open Bgt Finset Real
open scoped Classical
noncomputable section
variable {q t:ℕ}
lemma z584 {C:Side q t} {R:Finset (Vert q)} {w:ℕ}
   (hw: ∀ x∈ R,w≤ Bgt.count C R (C.label x)) (p:Lab q→ Prop):
   w*((R.image C.label).filter p).card≤(R.filter fun x=>p (C.label x)).card:=by
 let U:=R.image C.label
 have hm: ∀ i∈ U.toList,w≤ Mixed.multp R.toList C.label i:=by
   intro i hi
   obtain ⟨x,hx,rfl⟩:=mem_image.mp (mem_toList.mp hi)
   rw [z326]
   exact hw x hx
 rw [← Rect.z398 U p, ← Rect.z398 R (fun x=>p (C.label x))]
 rw [Mixed.z73 R.toList U.toList C.label (nodup_toList _)
   (fun x hx=>mem_toList.mpr (mem_image.mpr ⟨x,mem_toList.mp hx,rfl⟩)) p]
 change w*Mixed.total U.toList (fun i=>Mixed.bit (p i))≤_
 rw [Mixed.z35]
 exact Mixed.mono _ fun i hi=>by
   rw [Nat.mul_comm w]
   exact Nat.mul_le_mul_left _ (hm i hi)
lemma z456 {C:Side q t} (hbal: ∀ i,Bgt.count C Finset.univ i=q)
   (R:Finset (Vert q)) (i:Lab q):
   Bgt.count C R i≤ q:=by
 exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq (hbal i)
lemma y135 {A B:Side q t} {R:Finset (Vert q)} (num:SelNum q)
   (hr:rep A B R):repMin q≤(R.card:ℝ):=
 num.rep.trans hr.2.1
lemma z585 {A B C:Side q t} {R:Finset (Vert q)}
   (num:SelNum q) (hr:rep A B R)
   (hbal: ∀ i,Bgt.count C Finset.univ i=q):
   y25 q (R.image C.label).card:=by
 have hq:1≤ q:=(show 1≤400 by decide).trans num.qLarge
 obtain ⟨hl,hu⟩:=z428 (z456 hbal R)
 have he:(R.card:ℝ)≤(q:ℝ)*((R.image C.label).card:ℝ):=by
   rw [show (R.image C.label).card=(labels R C.label).length by simp [labels]]
   exact_mod_cast hl
 have hh:(R.card:ℝ)/(q:ℝ)≤((R.image C.label).card:ℝ):=by
   rw [div_le_iff₀ (show (0:ℝ)< q by exact_mod_cast hq),mul_comm]
   exact he
 refine z373 hq ?_ (y135 num hr) hh ?_
 · exact (Nat.cast_le.mpr hr.2.2.1).trans (z380 hq)
 · simpa only [labels,Finset.length_toList] using hu
lemma z586 {A B:Side q t} (num:SelNum q)
   (hA:SelRows A) (hbal: ∀ i,Bgt.count A Finset.univ i=q)
   (R:Finset (Vert q)) (hr:rep A B R):
   ((events R (y24 A)).card:ℝ)≤ y26 R:=by
 let U:=R.image A.label
 have hWin:=z585 (C:=A) num hr hbal
 have he:U.card=R.card:=card_image_of_injOn hr.2.2.2.1
 obtain ⟨K,hK,hs⟩:=z412 A hA U hWin num (oSup A)
   (fun _ _ h=>h) (y23 q)
   (z409 A hA U (oSup A) (fun _ _ h=>h))
 have hcast:((events R (y24 A)).card:ℝ)≤(R.card:ℝ)+(K:ℝ):=by
   exact_mod_cast z425 hr.2.2.2.1 hK
 rw [he] at hs
 have hDeg:(y23 q:ℝ)≤ ordR q^(401/1000:ℝ):=
   z374 (by unfold ordR; positivity)
 have hDeg':=mul_le_mul_of_nonneg_left hDeg (show 0≤2*(R.card:ℝ) by positivity)
 have hh:=z381 num (y135 num hr)
 have H:((events R (y24 A)).card:ℝ)≤(R.card:ℝ)^2*y7 q / 2:=by
   linarith only [hcast,hs,hDeg',hh]
 simpa only [y26,y7,y19,neg_div] using H
lemma z587 {A B:Side q t} (num:SelNum q)
   (hB:SelRows B) (hbal: ∀ i,Bgt.count B Finset.univ i=q)
   (R:Finset (Vert q)) (hr:rep A B R)
   (hlink: ∀ i:Lab q,((R.filter fun x=>B.edges i (B.label x)).card:ℝ)
     ≤(size q:ℝ)*y46 q):
   ((events R (A.frame B).opposite).card:ℝ)≤ y26 R:=by
 let U:=R.image B.label
 let L:ℝ:=R.card
 let ell:ℝ:=U.card
 obtain ⟨j,hjq,hj⟩:=hr.2.2.2.2
 let w:ℕ:=2^j
 let W:ℝ:=(w:ℝ)
 let E:=fun i j=>B.edges j i
 let T:=fun i j=>B.tips j i
 have hwq:W≤ q:=by dsimp only [W,w]; exact_mod_cast hjq
 have hwpos:0< W:=by dsimp only [W,w]; positivity
 have he0:0≤ ell:=by dsimp only [ell]; positivity
 have hL0:0≤ L:=by dsimp only [L]; positivity
 have hLw:W*ell≤ L:=by
   have hh:=z584 (C:=B) (R:=R) (w:=w) (fun x hx=>(hj x hx).1) (fun _=>True)
   dsimp only [L,ell,W]
   exact_mod_cast (show w*U.card≤ R.card by simpa only [filter_true] using hh)
 have hL2w:L≤2*W*ell:=by
   have hh:=(z428 (A:=B) (R:=R) (r:=2*w)
     (by
       intro i
       by_cases hi:i∈ U
       · obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
         exact (hj x hx).2.le
       · have hv:Bgt.count B R i=0:=by
           unfold Bgt.count
           rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
           intro x hx ex
           exact hi (mem_image.mpr ⟨x,hx,ex⟩)
         simp [hv])).1
   dsimp only [ell,L,W]
   exact_mod_cast (show R.card≤2*w*U.card by simpa only [labels,length_toList] using hh)
 have hLq:L≤(q:ℝ)*ell:=by
   have hh:=(z428 (z456 hbal R)).1
   dsimp only [ell,L]
   exact_mod_cast (show R.card≤ q*U.card by simpa only [labels,length_toList] using hh)
 have hLmin:repMin q≤ L:=y135 num hr
 have hWin:=z585 (C:=B) num hr hbal
 have hpow:0≤ y6 q:=by unfold y6 ordR; positivity
 have hhalf:0≤ y46 q:=by unfold y46 ordR; positivity
 have hZ:=mul_nonneg he0 hpow
 let Z:= ⌊ell*y6 q⌋₊
 have hZlo:(Z:ℝ)≤ ell*y6 q:=Nat.floor_le hZ
 have hE (i:Lab q):Mixed.rowSize U.toList E i≤ Z:=by
   have hh:=z584 (C:=B) (R:=R) (w:=w)
     (fun x hx=>(hj x hx).1) (E i)
   rw [← z407 U E i] at hh
   have hh':W*(Mixed.rowSize U.toList E i:ℝ)≤(size q:ℝ)*y46 q:=by
     have hh'':W*(Mixed.rowSize U.toList E i:ℝ)≤
         ((R.filter fun x=>E i (B.label x)).card:ℝ):=by
       dsimp only [W]; exact_mod_cast hh
     refine hh''.trans ?_
     let hsym:(R.filter fun x=>E i (B.label x))=
         R.filter (fun x=>B.edges i (B.label x)):=by
       ext x
       simp only [mem_filter,and_congr_right_iff]
       intro _
       exact ⟨B.z99.symm,B.z99.symm⟩
     rw [hsym]
     exact hlink i
   have hlogpos:0< log (ordR q):=by linarith [num.logLarge]
   have hsize:(size q:ℝ)≤(8*log (ordR q))*L:=by
     have:=(div_le_iff₀ (show 0<8*log (ordR q) by positivity)).mp hr.2.1
     simpa only [L,mul_comm] using this
   have h':(size q:ℝ)*y46 q≤ W*(ell*y6 q):=by
     calc
       _≤((8*log (ordR q))*L)*y46 q:=mul_le_mul_of_nonneg_right hsize hhalf
       _≤((8*log (ordR q))*(2*W*ell))*y46 q:=
         mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2w (by positivity)) hhalf
       _=(W*ell)*(16*log (ordR q)*y46 q):=by ring
       _≤_:=by
         simpa only [mul_assoc] using
           mul_le_mul_of_nonneg_left num.link (mul_nonneg hwpos.le he0)
   apply Nat.le_floor
   exact le_of_mul_le_mul_left (hh'.trans h') hwpos
 have hT (i:Lab q):Mixed.rowSize U.toList T i≤ tipCut q:=by
   rw [z407]
   exact (card_le_card fun z hz=>mem_filter.mpr
     ⟨mem_univ _,z406 B (mem_filter.mp hz).2⟩).trans (hB.tipRev i)
 have hTc:(tipCut q:ℝ)≤ ell*y6 q:=by
   apply le_of_mul_le_mul_right _ (show (0:ℝ)< q by have:=num.qLarge; exact_mod_cast (show 0< q by omega))
   calc
     _≤ ordR q^y9*q:=mul_le_mul_of_nonneg_right
       (z374 (by unfold ordR; positivity)) (Nat.cast_nonneg _)
     _≤ repMin q*y6 q:=num.tip
     _≤ L*y6 q:=mul_le_mul_of_nonneg_right hLmin hpow
     _≤((q:ℝ)*ell)*y6 q:=mul_le_mul_of_nonneg_right hLq hpow
     _=_:=by ring
 obtain ⟨KE,hKE,he⟩:=z412 B hB U hWin num E
   (fun i j h=>(z403 B).symm j i (z404 B h)) Z hE
 obtain ⟨KT,hKT,ht⟩:=z412 B hB U hWin num T
   (fun i j h=>(z403 B).symm j i (z405 B (z406 B h))) (tipCut q) hT
 have hsum:(KE:ℝ)+KT≤2*ell^2*(y18 q+2*y6 q):=by
   have H₁:=mul_le_mul_of_nonneg_left hZlo (show 0≤2*ell by positivity)
   have H₂:=mul_le_mul_of_nonneg_left hTc (show 0≤2*ell by positivity)
   change (KE:ℝ)≤ ell^2*y18 q+2*ell*Z at he
   change (KT:ℝ)≤ ell^2*y18 q+2*ell*(tipCut q:ℝ) at ht
   nlinarith only [H₁,H₂,he,ht]
 have hwedge:(2*W)^2*((KE:ℝ)+KT)≤8*L^2*(y18 q+2*y6 q):=by
   calc
     _≤(2*W)^2*(2*ell^2*(y18 q+2*y6 q)):=
       mul_le_mul_of_nonneg_left hsum (by positivity)
     _=8*(W*ell)^2*(y18 q+2*y6 q):=by ring
     _≤_:=by
       gcongr
       unfold y18 y6 ordR
       positivity
 have hdiag:2*(L*(2*W))≤4*L*q:=by
   calc
     _=4*L*W:=by ring
     _≤_:=mul_le_mul_of_nonneg_left hwq (by positivity)
 have hm:=(Nat.cast_le (α:=ℝ)).mpr (z427 (A:=A) (B:=B)
   (R:=R) (j:=j) (fun x hx=>(hj x hx).2) hKE hKT)
 push_cast at hm
 have hWW:W=(2:ℝ)^j:=by simp [W,w]
 rw [← hWW] at hm
 change _≤2*(L*(2*W))+(2*W)^2*((KE:ℝ)+KT) at hm
 have h:=hm.trans ((add_le_add hdiag hwedge).trans (z382 num hLmin))
 simpa only [y26,y7,y19,neg_div,L] using h
lemma z588 {A:Side q t} (hA:SelRows A) (i:Lab q):
   ((univ.filter (y11 A i)).card:ℝ)≤ ordR q^(401/1000:ℝ):=by
 have hsub:univ.filter (y11 A i)⊆ univ.filter (oSup A i):=by
   intro x h
   simp only [mem_filter,mem_univ,true_and] at h ⊢
   exact Or.inr h
 have h:(univ.filter (y11 A i)).card≤ y23 q:=
   (card_le_card hsub).trans (hA.degree i)
 exact ((Nat.cast_le (α:=ℝ)).mpr h).trans (z374 (by unfold ordR; positivity))
lemma z589 {B:Side q t} (hB:SelRows B) (i:Lab q):
   ((univ.filter (B.tips i)).card:ℝ)≤ ordR q^(2/5 - 2/10^11:ℝ):=by
 have h:(univ.filter (B.tips i)).card≤ tipCut q:=
   (card_le_card fun _ h=>
     mem_filter.mpr ⟨mem_univ _,z406 B (mem_filter.mp h).2⟩).trans (hB.tip i)
 exact ((Nat.cast_le (α:=ℝ)).mpr h).trans (z374 (by unfold ordR; positivity))
end
end E8.Wedge
end

-- SelectFinish
section
namespace E8.Bgt
open Classical Filter
noncomputable section
variable {q t s:Nat}
lemma z590 (H:Source q s) (a b:Draw q t)
   (num:SelNum q) (hq:0< q) (hsym: ∀ i j,H.tip i j↔ H.tip j i)
   (hA:SelRows (sheet H a).family) (hB:SelRows (sheet H b).family)
   (hgood:y32 a.2 b.2∉ y66 H hq a.1 b.1)
   (hlink: ∀ S R:Finset (Vert q),R⊆ S→ ¬ y30 (sheet H b).family S→
     ∀ v,(y61 (sheet H b).family R v:ℝ)≤(size q:ℝ)*y46 q):
   MarkControls (sheet H a).family (sheet H b).family:=by
 refine ⟨Wedge.z588 hA,Wedge.z589 hB, ?_, ?_, ?_⟩
 · intro R hR
   exact Wedge.z586 num hA (z265 H a) R hR
 · intro S _ hS' R hr hR
   exact Wedge.z587 num hB (z265 H b) R hR (hlink S R hr hS')
 · intro R hR
   exact z465 H a b num hq hsym hA hB hR hgood
lemma z591:
   ∀ᶠ q:Nat in atTop,
   ∀ {s d H:Nat} (B:Tern.Block s d H) (hfit:s≤ q^9),
     (∀ i j,B.tip i j↔ B.tip j i)→
     1≤ d→
     (s:ℝ)≤ ordR q^(1/10000:ℝ)→
     (H:ℝ)≤(d:ℝ)*ordR q^(-4/10^11:ℝ)→
     ∀ ps:List (Split (nBlk q s d)),
     q^2*(Trsp.bad (fun a:BDraw q (nBlk q s d)=>
       ¬ SelCtrl (B.source hfit) d a)).card≤
           4*Fintype.card (BDraw q (nBlk q s d))→
     rare (B.source hfit) ps .select:=by
 filter_upwards [z379,z522,z494]
   with q num hrows hlink s d H B hf hsym hd hs hH ps hcount
 let F:=B.source hf
 let G (a:BDraw q (nBlk q s d)):=SelCtrl F d a
 have hq:=num.qLarge
 have hp:0< q:=by omega
 have hScale:8*(4+4+3)≤ q^2:=
   (by decide:8*(4+4+3)≤400^2).trans (Nat.pow_le_pow_left hq _)
 apply z454 F hq num.logLarge G 4 hcount hScale _ ps
 intro act hga hgb σ hg₁ hg₂
 let a:=(act.1.1,act.2)
 let b:=(act.1.2,act.2.trans σ)
 have hA:=hrows B hf a hsym hd hs hH hga
 have hB:=hrows B hf b hsym hd hs hH hgb
 have haLink:=hlink B hf a hd hH (z508 hga)
 have hbLink:=hlink B hf b hd hH (z508 hgb)
 refine ⟨z590 F a b num hp hsym hA hB ?_ hbLink,
         z590 F b a num hp hsym hB hA ?_ haLink⟩
 · simpa only [a,b,z447] using hg₁
 · simpa only [a,b,z448] using hg₂
lemma y75:
   ∀ᶠ q:Nat in atTop,
   ∀ {s d H:Nat} (B:Tern.Block s d H) (hfit:s≤ q^9),
     (∀ i j,B.tip i j↔ B.tip j i)→
     1≤ d→ d≤ s→
     (s:ℝ)≤ ordR q^(1/10000:ℝ)→
     (H:ℝ)≤(d:ℝ)*ordR q^(-4/10^11:ℝ)→
     ∀ ps:List (Split (nBlk q s d)),rare (B.source hfit) ps .select:=by
 filter_upwards [z591,z583] with
   q hselect hbase s d H B hf hsym hd hds hs hH ps
 exact hselect B hf hsym hd hs hH ps (hbase (B.source hf) hd hds hs)
end
end E8.Bgt
end

-- AdaptiveSlots
section
namespace E8.Slots
open Finset
open scoped Classical
variable {α:Type*}
def y137 {α:Type*} {E:Finset α} (σ:Equiv.Perm α):E→α:=
 fun x=>σ x
lemma z593 (E:Finset α) (σ ρ:Equiv.Perm α):
   (y137 (E:=E) σ=y137 ρ)↔ ∀ x∈ E,σ x=ρ x where
 mp h x hx:=congrFun h ⟨x,hx⟩
 mpr h:=funext (fun x=>h x x.property)
variable [Fintype α] [DecidableEq α]
lemma z594 (E X:Finset α) (Y:Equiv.Perm α→ Finset α) (k D:ℕ)
   (hX:Disjoint X E) (hD: ∀ σ,(Y σ).card≤ D)
   (hinv: ∀ σ ρ,(∀ x∈ E,σ x=ρ x)→ Y σ=Y ρ):
   (Fintype.card α - E.card)^k*
     ((univ:Finset (Equiv.Perm α)).filter fun σ=>
       k≤(X.filter (fun x=>σ x∈ Y σ)).card).card≤
     X.card.choose k*D^k*Fintype.card (Equiv.Perm α):=by
 let Ω:Finset (Equiv.Perm α):=univ
 let S:=Ω.filter (fun σ=>k≤(X.filter fun x=>σ x∈ Y σ).card)
 let tag σ:=y137 (E:=E) σ
 let tags:=Ω.image tag
 have hc:S.card= ∑ a∈ tags,(S.filter fun σ=>tag σ=a).card:=
   card_eq_sum_card_fiberwise (f:=tag) (fun σ hσ=>mem_image.mpr
     ⟨σ,(mem_filter.mp hσ).1,rfl⟩)
 have hc':Ω.card= ∑ a∈ tags,(Ω.filter fun σ=>tag σ=a).card:=
   card_eq_sum_card_fiberwise (f:=tag) (fun σ hσ=>mem_image.mpr ⟨σ,hσ,rfl⟩)
 change _*S.card≤ X.card.choose k*D^k*Fintype.card (Equiv.Perm α)
 have hcard:Fintype.card (Equiv.Perm α)=Ω.card:=(card_univ (α:=Equiv.Perm α)).symm
 rw [hcard,hc,hc',mul_sum,mul_sum]
 apply sum_le_sum
 intro a ha
 obtain ⟨ρ,_,rfl⟩:=mem_image.mp ha
 have he:(Ω.filter fun σ=>tag σ=tag ρ)=y42 E ρ:=by
   ext σ
   simp only [Ω,y42,mem_filter,mem_univ,true_and,tag,z593]
 have hs:(S.filter fun σ=>tag σ=tag ρ)=
     (y42 E ρ).filter (fun σ=>k≤(X.filter fun x=>σ x∈ Y ρ).card):=by
   ext σ
   simp only [S,Ω,y42,mem_filter,mem_univ,true_and,tag,z593]
   constructor
   · rintro ⟨hh,h⟩
     exact ⟨h,by rw [← hinv σ ρ h]; exact hh⟩
   · rintro ⟨h,hh⟩
     exact ⟨by rw [hinv σ ρ h]; exact hh,h⟩
 rw [hs,he]
 exact (z237 E ρ X (Y ρ) k hX).trans
   (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hD ρ) k)))
lemma z595 (E X:Finset α) (Y:Equiv.Perm α→ Finset α) (k D:ℕ)
   (hX:Disjoint X E) (hD: ∀ σ,(Y σ).card≤ D)
   (hinv: ∀ σ ρ,(∀ x∈ E,σ x=ρ x)→ Y σ=Y ρ)
   (hk:0< k) (hn:E.card< Fintype.card α)
   (hmean:8*X.card*D≤ k*(Fintype.card α - E.card)):
   2^k*((univ:Finset (Equiv.Perm α)).filter fun σ=>
       k≤(X.filter (fun x=>σ x∈ Y σ)).card).card≤
     Fintype.card (Equiv.Perm α):=
 Rect.z335 (Nat.sub_pos_of_lt hn) hk hmean
   (z594 E X Y k D hX hD hinv)
end E8.Slots
end

-- y149
section
namespace E8.Bgt
open scoped Classical
noncomputable section
variable {q t:ℕ}
def y70 (A B:Side q t) (i:Lab q) (z:Vert q):Prop:=
 ∃ x,A.tips i (A.label x)∧B.tips (B.label z) (B.label x)
def whole (A:Side q t) (i:Lab q):=Finset.univ.filter fun x=>A.label x=i
def y129 (A B:Side q t):Prop:=
 ∀ i j,A.edges i j→
   (( (whole A j).filter (y70 A B i)).card:ℝ)≤ width q / 3∧
   ∀ y,A.label y=i→
     (((whole A j).filter ((A.frame B).opposite y)).card:ℝ)≤ width q / 3
lemma pick {V:Type} [DecidableEq V] (small large:Finset V)
   (hs:(small.card:ℝ)< large.card):
   ∃ x∈ large,x∉ small:=by
 by_contra! h
 have hh:large⊆ small:=fun x hx=>h x hx
 exact hs.not_ge (by exact_mod_cast Finset.card_le_card hh)
lemma z596 {A B:Side q t}
   (ctrl:y129 A B):y22 A B:=by
 intro S _ hs
 obtain ⟨i,j,hij,hi,hj⟩:=hs
 have hji:=A.z99.symm hij
 let Y:=S.filter fun y=>A.label y=i
 let Z:=S.filter fun z=>A.label z=j
 change width q<(Y.card:ℝ) at hi
 change width q<(Z.card:ℝ) at hj
 let W:=(whole A i).filter (y70 A B j)
 have hw:0≤ width q:=by unfold width ordR; positivity
 have hW:(W.card:ℝ)≤ width q / 3:=(ctrl j i hji).1
 obtain ⟨y,hy,hyw⟩:=pick W Y (by linarith)
 obtain ⟨hys,hyi⟩:=Finset.mem_filter.mp hy
 let U:=(whole A j).filter (y70 A B i)
 let V:=(whole A j).filter ((A.frame B).opposite y)
 have hU:(U.card:ℝ)≤ width q / 3:=(ctrl i j hij).1
 have hV:(V.card:ℝ)≤ width q / 3:=(ctrl i j hij).2 y hyi
 have huv:((U∪V).card:ℝ)≤ U.card+(V.card:ℝ):=by
   exact_mod_cast Finset.card_union_le U V
 obtain ⟨z,hz,hzuv⟩:=pick (U∪V) Z (by linarith)
 obtain ⟨hzs,hzj⟩:=Finset.mem_filter.mp hz
 have hy':y∈ whole A i:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyi⟩
 have hz':z∈ whole A j:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hzj⟩
 have he:A.edges (A.label y) (A.label z):=by rw [hyi,hzj]; exact hij
 obtain ⟨a,ha,hayz⟩:=he
 refine ⟨y,hys,z,hzs,⟨a,(A.z132 B a).mp ha,hayz⟩,?_⟩
 rintro (hop | ⟨x,htx,htz⟩ | ⟨x,htx,hty⟩)
 · exact hzuv (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hz',hop⟩)))
 · have hti:A.tips i (A.label x):=by rw [← hyi]; exact (A.z133 B _ _).mpr htx
   exact hzuv (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hz',x,hti,htz⟩)))
 · have htj:A.tips j (A.label x):=by rw [← hzj]; exact (A.z133 B _ _).mpr htx
   exact hyw (Finset.mem_filter.mpr ⟨hy',x,htj,hty⟩)
end
end E8.Bgt
end

-- CrossProbability
section
namespace E8.CrossP
open scoped Classical
open Finset E8.Bgt
open E8.Slots (slots z238 z239)
noncomputable section
variable {q t s:ℕ}
abbrev Slot (q:ℕ):=Lab q× Fin q
abbrev Perm (q:ℕ):=Equiv.Perm (Slot q)
def y60 (A:Side q t) (i j:Lab q):Prop:=
 i=j∨ ∃ l,A.owns l i∧A.owns l j
def near (A:Side q t) (i:Lab q):Finset (Lab q):=
 univ.filter (y60 A i)
def tipRow (A:Side q t) (i:Lab q):Finset (Lab q):=
 univ.filter (A.tips i)
def tipCol (A:Side q t) (i:Lab q):Finset (Lab q):=
 univ.filter (fun j=>A.tips j i)
lemma z597 {A:Side q t} {i j:Lab q} (h:y60 A i j):
   y60 A j i:=by
 rcases h with e | ⟨l,hi,hj⟩
 · exact Or.inl e.symm
 · exact Or.inr ⟨l,hj,hi⟩
lemma z598 {A:Side q t} {i j:Lab q} (h:A.edges i j):
   y60 A i j:=by
 obtain ⟨l,_,hl⟩:=h
 exact Or.inr ⟨l,A.edgeInside hl⟩
lemma z599 {A:Side q t} {i j:Lab q} (h:A.tips i j):
   y60 A i j:=by
 rcases h with e | ⟨l,_,ht⟩
 · exact Or.inl e
 · by_cases e:i=j
   · exact Or.inl e
   · exact Or.inr ⟨l,A.tipInside e ht⟩
structure Bounds (A B:Side q t) (D T:ℕ):Prop where
 nearB: ∀ i,(near B i).card≤ D
 tipA: ∀ i,(tipRow A i).card≤ T
 tipB: ∀ i,(tipCol B i).card≤ T
def y52 (B:Side q t) (π:Vert q ≃ Slot q):Side q t:=
 {B with label:=fun x=>(π x).1}
lemma z600 (q:ℕ):Fintype.card (Slot q)=q^10:=by
 simp [Slot,Lab,pow_succ' q 9,Nat.mul_comm q]
def fiber (q:ℕ) (j:Lab q):Finset (Slot q):=
 slots q {j}
@[simp] theorem z241 (q:ℕ) (j:Lab q):(fiber q j).card=q:=by
 simp [fiber]
@[simp] theorem mem_fiber {j:Lab q} {x:Slot q}:
   x∈ fiber q j↔ x.1=j:=by simp [fiber]
lemma z601 (A:Side q t) (π:Vert q ≃ Slot q)
   (hπ: ∀ x,A.label x=(π x).1) (j:Lab q) (p:Vert q→ Prop)
   (h:Slot q→ Prop) (he: ∀ x,p x↔ h (π x)):
   ((whole A j).filter p).card=((fiber q j).filter h).card:=by
 refine card_bij' (fun x _=>π x) (fun u _=>π.symm u) ?_ ?_ ?_ ?_
 · intro x hx
   obtain ⟨hx',hp⟩:=mem_filter.mp hx
   exact mem_filter.mpr ⟨mem_fiber.mpr ((hπ x).symm.trans (mem_filter.mp hx').2),(he x).mp hp⟩
 · intro u hu
   obtain ⟨hu',hp⟩:=mem_filter.mp hu
   refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(he _).mpr ?_⟩
   · rw [hπ,π.apply_symm_apply]
     exact mem_fiber.mp hu'
   · simpa only [π.apply_symm_apply] using hp
 · intro x _
   exact π.symm_apply_apply x
 · intro u _
   exact π.apply_symm_apply u
def y80 (B:Side q t) (x:Slot q):Finset (Slot q):=
 slots q ((near B x.1).biUnion (near B))
lemma z602 (B:Side q t) {D:ℕ} (hD: ∀ i,(near B i).card≤ D)
   (x:Slot q):
   (y80 B x).card≤ q*(D*D):=by
 rw [y80,z238,Nat.mul_comm]
 apply Nat.mul_le_mul_left
 exact (card_biUnion_le_card_mul _ _ _ (fun j _=>hD j)).trans
   (Nat.mul_le_mul_right _ (hD x.1))
lemma z603 {A B:Side q t} (π:Vert q ≃ Slot q) (σ:Perm q)
   {y z:Vert q} (h:(A.frame (y52 B (π.trans σ))).opposite y z):
   σ (π z)∈ y80 B (σ (π y)):=by
 apply z239.mpr
 rcases h with ⟨u,hy,hz⟩ | ⟨u,hy,hz⟩
 · exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,z598 hy⟩,
     mem_filter.mpr ⟨mem_univ _,z597 (z598 hz)⟩⟩
 · exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,z599 hy⟩,
     mem_filter.mpr ⟨mem_univ _,z597 (z599 hz)⟩⟩
def y98 (A:Side q t) (i:Lab q):Finset (Slot q):=
 slots q (tipRow A i)
def mixedY (B:Side q t) (E:Finset (Slot q)) (σ:Perm q):Finset (Slot q):=
 slots q (E.biUnion (fun x=>tipCol B (σ x).1))
lemma z604 (B:Side q t) {T:ℕ} (hT: ∀ i,(tipCol B i).card≤ T)
   (E:Finset (Slot q)) (σ:Perm q):
   (mixedY B E σ).card≤ q*(E.card*T):=by
 rw [mixedY,z238,Nat.mul_comm]
 exact Nat.mul_le_mul_left _ (card_biUnion_le_card_mul _ _ _ (fun u _=>hT (σ u).1))
lemma z605 (B:Side q t) (E:Finset (Slot q)) (σ ρ:Perm q)
   (h: ∀ x∈ E,σ x=ρ x):mixedY B E σ=mixedY B E ρ:=by
 unfold mixedY
 congr 1
 exact biUnion_congr rfl fun x hx=>congrArg (fun z:Slot q=>tipCol B z.1) (h x hx)
lemma z606 {A B:Side q t} {π:Vert q ≃ Slot q}
   (hπ: ∀ x,A.label x=(π x).1) (σ:Perm q)
   {i:Lab q} {z:Vert q} (h:y70 A (y52 B (π.trans σ)) i z):
   σ (π z)∈ mixedY B (y98 A i) σ:=by
 obtain ⟨x,hx,hz⟩:=h
 apply z239.mpr
 refine mem_biUnion.mpr ⟨π x,z239.mpr (mem_filter.mpr ⟨mem_univ _,?_⟩),
   mem_filter.mpr ⟨mem_univ _,hz⟩⟩
 rw [← hπ]
 exact hx
lemma z607 {A:Side q t} {i j:Lab q} (hij:A.edges i j):
   Disjoint (fiber q j) (y98 A i):=by
 apply disjoint_left.mpr
 intro x hx hE
 have ht:=(mem_filter.mp (z239.mp hE)).2
 rw [mem_fiber.mp hx] at ht
 exact A.z99.avoid hij ht (A.z99.refl j)
def thresh (q:ℕ):ℕ:= ⌊width q / 3⌋₊ +1
@[simp] theorem z608 (q:ℕ):0< thresh q:=by
 unfold thresh
 omega
lemma z609 {n:ℕ} (h:width q / 3<(n:ℝ)):thresh q≤ n:=by
 have hw:0≤ width q / 3:=by unfold width ordR; positivity
 have hh:(⌊width q / 3⌋₊ :ℝ)<(n:ℝ):=(Nat.floor_le hw).trans_lt h
 unfold thresh
 exact Nat.succ_le_of_lt (by exact_mod_cast hh)
structure Scales (q D T:ℕ):Prop where
 oppExpose:1< q^10
 tipExpose:q*T< q^10
 oppMean:8*q*(q*(D*D))≤ thresh q*(q^10 - 1)
 tipMean:8*q*(q*((q*T)*T))≤ thresh q*(q^10 - q*T)
 penalty:32*(q^10)^2≤2^(thresh q)
lemma z610 {A B:Side q t} {π:Vert q ≃ Slot q}
   (hπ: ∀ x,A.label x=(π x).1)
   {D T:ℕ} (hb:Bounds A B D T) (hsc:Scales q D T)
   (j:Lab q) (y:Vert q) (h:A.edges (A.label y) j):
   2^(thresh q)*(Trsp.bad (fun σ:Perm q=>
     thresh q≤((whole A j).filter ((A.frame (y52 B (π.trans σ))).opposite y)).card)).card
       ≤ Fintype.card (Perm q):=by
 let E:Finset (Slot q):={π y}
 let Y:=fun σ:Perm q=>y80 B (σ (π y))
 have hd:Disjoint (fiber q j) E:=by
   apply disjoint_left.mpr
   intro x hx he
   have eq:=mem_singleton.mp he
   subst x
   have e:=(hπ y).trans (mem_fiber.mp hx)
   exact A.z99.ne h e
 have hD: ∀ σ,(Y σ).card≤ q*(D*D):=fun σ=>z602 B hb.nearB _
 have hinv: ∀ σ ρ,(∀ x∈ E,σ x=ρ x)→ Y σ=Y ρ:=
   fun σ ρ hp=>congrArg (y80 B) (hp (π y) (mem_singleton_self _))
 have ht:=Slots.z595 E (fiber q j) Y (thresh q) (q*(D*D))
   hd hD hinv (z608 q) (by rw [z600]; simpa only [E,card_singleton] using hsc.oppExpose)
   (by rw [z241,z600]; simpa only [E,card_singleton] using hsc.oppMean)
 refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans ht
 intro σ hσ
 refine mem_filter.mpr ⟨mem_univ _,(Trsp.mem_bad _ _).mp hσ |>.trans ?_⟩
 rw [z601 A π hπ j _ (fun x=>(A.frame (y52 B (π.trans σ))).opposite y (π.symm x))
   (fun z=>by rw [π.symm_apply_apply])]
 apply card_le_card
 intro x hx
 obtain ⟨hx',hdel⟩:=mem_filter.mp hx
 have hy:=z603 π σ hdel
 rw [π.apply_symm_apply] at hy
 exact mem_filter.mpr ⟨hx',hy⟩
lemma z611 {A B:Side q t} {π:Vert q ≃ Slot q}
   (hπ: ∀ x,A.label x=(π x).1)
   {D T:ℕ} (hb:Bounds A B D T) (hsc:Scales q D T)
   (i j:Lab q) (h:A.edges i j):
   2^(thresh q)*(Trsp.bad (fun σ:Perm q=>
     thresh q≤((whole A j).filter (y70 A (y52 B (π.trans σ)) i)).card)).card
       ≤ Fintype.card (Perm q):=by
 let E:=y98 A i
 have hE:E.card≤ q*T:=by
   unfold E y98
   rw [z238,Nat.mul_comm]
   exact Nat.mul_le_mul_left _ (hb.tipA i)
 have ht:=Slots.z595 E (fiber q j) (mixedY B E) (thresh q)
   (q*((q*T)*T)) (z607 h)
   (fun σ=>(z604 B hb.tipB E σ).trans
     (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hE)))
   (z605 B E) (z608 q)
   (by rw [z600]; exact hE.trans_lt hsc.tipExpose)
   (by
     rw [z241,z600]
     exact hsc.tipMean.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hE _)))
 refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans ht
 intro σ hσ
 refine mem_filter.mpr ⟨mem_univ _,(Trsp.mem_bad _ _).mp hσ |>.trans ?_⟩
 rw [z601 A π hπ j _ (fun x=>y70 A (y52 B (π.trans σ)) i (π.symm x))
   (fun z=>by rw [π.symm_apply_apply])]
 apply card_le_card
 intro x hx
 obtain ⟨hx',hdel⟩:=mem_filter.mp hx
 have hy:=z606 hπ σ hdel
 rw [π.apply_symm_apply] at hy
 exact mem_filter.mpr ⟨hx',hy⟩
lemma z612 {A B:Side q t} {π:Vert q ≃ Slot q}
   (hπ: ∀ x,A.label x=(π x).1)
   {D T:ℕ} (hb:Bounds A B D T) (hsc:Scales q D T):
   16*(Trsp.bad (fun σ:Perm q=>¬ y22 A (y52 B (π.trans σ)))).card
     ≤ Fintype.card (Perm q):=by
 let I:=(Lab q× Lab q) ⊕ (Lab q× Vert q)
 let P (p:I) (σ:Perm q):Prop:=
   match p with
   | .inl (i,j)=>A.edges i j∧thresh q≤
       ((whole A j).filter (y70 A (y52 B (π.trans σ)) i)).card
   | .inr (j,y)=>A.edges (A.label y) j∧thresh q≤
       ((whole A j).filter ((A.frame (y52 B (π.trans σ))).opposite y)).card
 have hP (p:I):2^(thresh q)*(Trsp.bad (P p)).card≤ Fintype.card (Perm q):=by
   rcases p with ⟨i,j⟩ | ⟨j,y⟩
   · by_cases h:A.edges i j
     · simpa [P,h] using z611 hπ hb hsc i j h
     · simp [Trsp.bad,P,h]
   · by_cases h:A.edges (A.label y) j
     · simpa [P,h] using z610 hπ hb hsc j y h
     · simp [Trsp.bad,P,h]
 have hu:=Trsp.z434 P (E:=1) (fun p=>by simp only [one_mul]; exact hP p)
 rw [Nat.mul_one] at hu
 have hc:Fintype.card I≤2*(q^10)^2:=by
   rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
   simp only [Lab,Vert,Fintype.card_fin,Nat.pow_two]
   have hq:q^9≤ q^10:=by
     by_cases h:q=0
     · simp [h]
     · exact Nat.pow_le_pow_right (Nat.zero_lt_of_ne_zero h) (by decide)
   exact (Nat.add_le_add (Nat.mul_le_mul hq hq) (Nat.mul_le_mul_right _ hq)).trans_eq
     (by rw [Nat.two_mul])
 have hs:Trsp.bad (fun σ:Perm q=>¬ y22 A (y52 B (π.trans σ)))⊆
     Trsp.bad (fun σ:Perm q=>∃ p,P p σ):=by
   intro σ hh
   simp only [Trsp.mem_bad] at hh ⊢
   by_contra hn
   apply hh
   apply z596
   intro i j hij
   refine ⟨?_,?_⟩
   · apply le_of_not_gt
     intro hfail
     exact hn ⟨Sum.inl (i,j),hij,z609 hfail⟩
   · intro y hy
     apply le_of_not_gt
     intro hfail
     exact hn ⟨Sum.inr (j,y),hy.symm ▸ hij,z609 hfail⟩
 let a:=(Trsp.bad (fun σ:Perm q=>¬ y22 A (y52 B (π.trans σ)))).card
 have hh:(2*(q^10)^2)*(16*a)≤(2*(q^10)^2)*Fintype.card (Perm q):=by
   calc
     _=(32*(q^10)^2)*a:=by
       change ((2*(q^10)^2)*(16*a))=((2*16)*(q^10)^2)*a
       ac_rfl
     _≤2^(thresh q)*_:=Nat.mul_le_mul hsc.penalty (card_le_card hs)
     _≤_:=hu.trans (Nat.mul_le_mul_right _ hc)
 apply Nat.le_of_mul_le_mul_left hh
 have qpos:0< q:=by
   by_contra! h
   have e:q=0:=by omega
   have h':=hsc.oppExpose
   simp [e] at h'
 exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos qpos))
abbrev Blocks (q t:ℕ):=Fin t→ Equiv.Perm (Lab q)
abbrev y4 (q:ℕ):=Vert q ≃ Slot q
def y131 (q:ℕ):y4 q:=
 Fintype.equivOfCardEq (by rw [z600]; simp [Vert])
def base (H:Source q s) (b:Blocks q t):Side q t:=
 (sheet H (b,y131 q)).family
lemma z613 (H:Source q s) (b:Blocks q t) (π:y4 q):
   y52 (base H b) π=(sheet H (b,π)).family:=rfl
lemma z614 (H:Source q s) (a b:Blocks q t) (π₁ π₂:y4 q)
   (D T:ℕ):
   Bounds ((sheet H (a,π₁)).family) ((sheet H (b,π₂)).family) D T↔
     Bounds (base H a) (base H b) D T:=
 ⟨fun h=>⟨h.nearB,h.tipA,h.tipB⟩,fun h=>⟨h.nearB,h.tipA,h.tipB⟩⟩
def y91 (π:y4 q):Perm q ≃ y4 q where
 toFun:=fun σ=>π.trans σ
 invFun:=fun ρ=>π.symm.trans ρ
 left_inv:=fun σ=>Equiv.ext (fun x=>congrArg σ (π.apply_symm_apply x))
 right_inv:=fun ρ=>Equiv.ext (fun x=>congrArg ρ (π.symm_apply_apply x))
lemma z615 (H:Source q s) (a b:Blocks q t) (π:y4 q)
   {D T:ℕ} (hb:Bounds (base H a) (base H b) D T) (hsc:Scales q D T):
   16*(Trsp.bad (fun ρ:y4 q=>
     ¬ y22 (sheet H (a,π)).family (sheet H (b,ρ)).family)).card≤
     Fintype.card (y4 q):=by
 have hc:=z612 (π:=π) (B:=base H b) (A:=(sheet H (a,π)).family)
   (fun _=>rfl) ((z614 H a b π (y131 q) D T).mpr hb) hsc
 simp only [z613 H b] at hc
 let P (ρ:y4 q):= ¬ y22 (sheet H (a,π)).family (sheet H (b,ρ)).family
 change 16*(Trsp.bad P).card≤ Fintype.card (y4 q)
 rw [← Trsp.z429 (y91 π) P, ← Fintype.card_congr (y91 π)]
 exact hc
def y79 (H:Source q s) (D T:ℕ):Prop:=
 16*(Trsp.bad (fun ab:Blocks q t× Blocks q t=>
   ¬ Bounds (base H ab.1) (base H ab.2) D T)).card≤ Fintype.card (Blocks q t× Blocks q t)
abbrev Outer (q t:ℕ):=(Blocks q t× Blocks q t)× y4 q
def y134 (q t:ℕ):(Outer q t× y4 q) ≃ Sample q t where
 toFun:=fun z=>((z.1.1.1,z.1.2),(z.1.1.2,z.2))
 invFun:=fun z=>(((z.1.1,z.2.1),z.1.2),z.2.2)
 left_inv:=fun _=>rfl
 right_inv:=fun _=>rfl
lemma z616 (H:Source q s) (ps:List (Split t)):
   rare H ps .crossA↔8*(Trsp.bad (fun ω:Sample q t=>
     ¬ y22 (sheet H ω.1).family (sheet H ω.2).family)).card≤ Fintype.card (Sample q t):=by
 let P (ω:Sample q t):= ¬ y22 (sheet H ω.1).family (sheet H ω.2).family
 have he:(univ.filter (fun ω:Sample q t=>
     ¬ test (sheet H ω.1).family (sheet H ω.2).family ps .crossA))=Trsp.bad P:=by
   refine Finset.ext fun ω=>⟨?_,?_⟩
   · intro h
     exact (Trsp.mem_bad P ω).mpr (Finset.mem_filter.mp h).2
   · intro h
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Trsp.mem_bad P ω).mp h⟩
 unfold rare
 rw [he]
lemma z617 (H:Source q s) (ps:List (Split t)):
   rare H ps .crossB↔8*(Trsp.bad (fun ω:Sample q t=>
     ¬ y22 (sheet H ω.2).family (sheet H ω.1).family)).card≤ Fintype.card (Sample q t):=by
 let P (ω:Sample q t):= ¬ y22 (sheet H ω.2).family (sheet H ω.1).family
 have he:(univ.filter (fun ω:Sample q t=>
     ¬ test (sheet H ω.1).family (sheet H ω.2).family ps .crossB))=Trsp.bad P:=by
   refine Finset.ext fun ω=>⟨?_,?_⟩
   · intro h
     exact (Trsp.mem_bad P ω).mpr (Finset.mem_filter.mp h).2
   · intro h
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Trsp.mem_bad P ω).mp h⟩
 unfold rare
 rw [he]
lemma z618 (H:Source q s) (ps:List (Split t))
   {D T:ℕ} (hb:y79 (t:=t) H D T) (hsc:Scales q D T):
   rare H ps .crossA:=by
 let G (z:Outer q t):Prop:=Bounds (base H z.1.1) (base H z.1.2) D T
 have hg:16*(Trsp.bad (fun z:Outer q t=>¬ G z)).card≤
     1*Fintype.card (Outer q t):=by
   show 16*(Trsp.bad (fun z:(Blocks q t× Blocks q t)× y4 q=>
     ¬ Bounds (base H z.1.1) (base H z.1.2) D T)).card≤_
   rw [Trsp.z431 (B:=y4 q) (fun ab:Blocks q t× Blocks q t=>
     ¬ Bounds (base H ab.1) (base H ab.2) D T),Fintype.card_prod,one_mul,← Nat.mul_assoc]
   exact Nat.mul_le_mul_right _ hb
 have hp:=Trsp.z432 (K:=1) G (fun z ρ=>
   ¬ y22 (sheet H (z.1.1,z.2)).family (sheet H (z.1.2,ρ)).family)
   hg (fun z hz=>by simpa only [one_mul] using z615 H z.1.1 z.1.2 z.2 hz hsc)
 have he:=Trsp.z433 (y134 q t)
   (fun ω:Sample q t=>¬ y22 (sheet H ω.1).family (sheet H ω.2).family) hp
 apply (z616 H ps).mpr
 omega
lemma z619 (H:Source q s) (ps:List (Split t))
   {D T:ℕ} (hb:y79 (t:=t) H D T) (hsc:Scales q D T):
   rare H ps .crossB:=by
 have ha:=(z616 H ps).mp (z618 H ps hb hsc)
 have he:=Trsp.z429 (Equiv.prodComm (Draw q t) (Draw q t))
   (fun ω:Sample q t=>¬ y22 (sheet H ω.1).family (sheet H ω.2).family)
 change (Trsp.bad
   (fun ω:Sample q t=>¬ y22 (sheet H ω.2).family (sheet H ω.1).family)).card=_ at he
 apply (z617 H ps).mpr
 rwa [he]
end
end E8.CrossP
end

-- CrossBase
section
namespace E8.CrossP
open scoped Classical
open Finset E8.Bgt
noncomputable section
variable {q t s:ℕ}
def positions (H:Source q s):Finset (Lab q):=
 (univ:Finset (Fin s)).map (Fin.castLEEmb H.fits)
@[simp] theorem z269 (H:Source q s):(positions H).card=s:=by
 simp [positions]
lemma z499 (H:Source q s) (p:Blocks q t) (l:Fin t) (a:Lab q):
   (base H p).owns l a↔ a∈ RandB.supp (positions H) (p l):=by
 constructor
 · rintro ⟨i,hi⟩
   change p l (Fin.castLEEmb H.fits i)=a at hi
   apply RandB.z472.mpr
   rw [← hi,Equiv.symm_apply_apply]
   exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
 · rintro h
   obtain ⟨i,_,he⟩:=mem_map.mp (RandB.z472.mp h)
   exact ⟨i,(congrArg (p l) he).trans ((p l).apply_symm_apply a)⟩
lemma near_eq (H:Source q s) (p:Blocks q t) (a:Lab q):
   near (base H p) a=RandB.supRow (positions H) p a:=by
 ext b
 simp only [near,mem_filter,mem_univ,true_and,y60,RandB.z477]
 exact or_congr eq_comm (exists_congr fun l=>
   and_congr (z499 H p l a) (z499 H p l b))
lemma z620 (H:Source q s) (p:Blocks q t) (a:Lab q):
   (near (base H p) a).card≤1+RandB.load (positions H) p a*s:=by
 rw [near_eq]
 simpa only [z269] using RandB.z479 (positions H) p a
def y97 (H:Source q s) (i j:Lab q):Prop:=
 Constr.paint (Fin.castLEEmb H.fits) H.tip i j
lemma z500 (H:Source q s) {d:ℕ} (ht: ∀ i,(univ.filter (H.tip i)).card≤ d)
   {i:Lab q} (hi:i∈ positions H):
   ((positions H).filter (y97 H i)).card≤ d:=by
 obtain ⟨j,_,rfl⟩:=mem_map.mp hi
 let f:=Fin.castLEEmb H.fits
 have he:(positions H).filter (y97 H (f j))=(univ.filter (H.tip j)).map f:=by
   ext x
   constructor
   · intro hx
     obtain ⟨hx',ht'⟩:=mem_filter.mp hx
     obtain ⟨k,_,rfl⟩:=mem_map.mp hx'
     refine mem_map.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
     exact (Constr.z96 (fun he=>f.injective he)).mp ht'
   · intro hx
     obtain ⟨k,hk,rfl⟩:=mem_map.mp hx
     exact mem_filter.mpr ⟨mem_map.mpr ⟨k,mem_univ _,rfl⟩,
       (Constr.z96 (fun he=>f.injective he)).mpr (mem_filter.mp hk).2⟩
 change ((positions H).filter (y97 H (f j))).card≤_
 rw [he,card_map]
 exact ht j
lemma z621 (H:Source q s) (p:Blocks q t) (a:Lab q):
   tipRow (base H p) a⊆ RandB.tipRow (positions H) (y97 H) p a:=by
 intro b hb
 have h:=(mem_filter.mp hb).2
 change Pruning.Tip (base H p).owns (base H p).tip a b at h
 simp only [RandB.tipRow,mem_insert,RandB.z480]
 rcases h with e | ⟨l,_,e | ⟨i,j,hi,hj,ht⟩⟩
 · exact Or.inl e.symm
 · exact Or.inl e.symm
 · change p l (Fin.castLEEmb H.fits i)=a at hi
   change p l (Fin.castLEEmb H.fits j)=b at hj
   exact Or.inr ⟨l,by rw [← hi,Equiv.symm_apply_apply]; exact mem_map.mpr ⟨i,mem_univ _,rfl⟩,
     by rw [← hj,Equiv.symm_apply_apply]; exact mem_map.mpr ⟨j,mem_univ _,rfl⟩,
     by rw [← hi,← hj,Equiv.symm_apply_apply,Equiv.symm_apply_apply]; exact ⟨i,j,rfl,rfl,ht⟩⟩
lemma z622 (H:Source q s) (p:Blocks q t) (a:Lab q)
   (d:ℕ) (ht: ∀ i,(univ.filter (H.tip i)).card≤ d):
   (tipRow (base H p) a).card≤1+RandB.load (positions H) p a*d:=by
 exact (card_le_card (z621 H p a)).trans
   (RandB.z482 _ _ _ _ _ (fun x hx=>z500 H ht hx))
lemma z623 (H:Source q s) (p:Blocks q t)
   (hs: ∀ i j,H.tip i j→ H.tip j i) {a b:Lab q}:
   (base H p).tips a b→(base H p).tips b a:=by
 rintro (e | ⟨l,hl,e | ⟨i,j,hi,hj,ht⟩⟩)
 · exact Or.inl e.symm
 · exact Or.inr ⟨l,hl,Or.inl e.symm⟩
 · exact Or.inr ⟨l,hl,Or.inr ⟨j,i,hj,hi,hs i j ht⟩⟩
lemma z624 (H:Source q s) (p:Blocks q t)
   (hs: ∀ i j,H.tip i j→ H.tip j i) (a:Lab q):
   tipCol (base H p) a=tipRow (base H p) a:=by
 ext b
 simp only [tipCol,tipRow,mem_filter,mem_univ,true_and]
 exact ⟨z623 H p hs,z623 H p hs⟩
lemma z625 (H:Source q s) {D T:ℕ}
   (good:Blocks q t→ Prop)
   (hne: ∀ p,good p→ ∀ a,(near (base H p) a).card≤ D)
   (ht: ∀ p,good p→ ∀ a,(tipRow (base H p) a).card≤ T)
   (hs: ∀ i j,H.tip i j→ H.tip j i)
   (hr:32*(Trsp.bad (fun p=>¬ good p)).card≤ Fintype.card (Blocks q t)):
   y79 (t:=t) H D T:=by
 have hc: ∀ a,good a→
     32*(Trsp.bad (fun b=>¬ Bounds (base H a) (base H b) D T)).card≤
       1*Fintype.card (Blocks q t):=by
   intro a ha
   rw [one_mul]
   refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans hr
   intro b hb
   simp only [Trsp.mem_bad] at hb ⊢
   intro h
   exact hb ⟨hne b h,ht a ha,fun c=>by rw [z624 H b hs]; exact ht b h c⟩
 have hh:=Trsp.z432 good (fun a b=>
   ¬ Bounds (base H a) (base H b) D T) (by rwa [one_mul]:_≤1*_ ) hc
 unfold y79
 omega
end
end E8.CrossP
end

-- CrossScale
section
namespace E8.CrossP
open E8.Bgt Filter
noncomputable section
def y116 (q:ℕ):= ⌊ordR q^(401 / 1000:ℝ)⌋₊
def y100 (q:ℕ):= ⌊ordR q^(2/5 - 2/10^11:ℝ)⌋₊
lemma z626 (q:ℕ):(q:ℝ)=ordR q^(1 / 10:ℝ):=by
 unfold ordR
 simp only [Nat.cast_pow]
 rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
 norm_num
lemma z627:Tendsto ordR atTop atTop:=by
 apply tendsto_natCast_atTop_atTop.comp
   (show Tendsto (fun q:ℕ=>q^10) atTop atTop from
    tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id)
lemma z628 {q:ℕ} (h:0< ordR q):
   ordR q^(1 / 10 - 1 / 10^11:ℝ)<(thresh q:ℝ):=by
 have he:width q / 3=ordR q^(1 / 10 - 1 / 10^11:ℝ):=by
   unfold width
   rw [z626,mul_assoc,← Real.rpow_add h]
   rw [show (1/10:ℝ)+(-1/10^11)=1/10 - 1/10^11 by ring]
   ring
 unfold thresh
 rw [Nat.cast_add,Nat.cast_one,← he]
 exact Nat.lt_floor_add_one _
lemma scales {q D T:ℕ} (hN:32≤ ordR q)
   (hD:(D:ℝ)≤ ordR q^(401 / 1000:ℝ))
   (hT:(T:ℝ)≤ ordR q^(2/5 - 2/10^11:ℝ))
   (h1:16≤ ordR q^(98 / 1000 - 1 / 10^11:ℝ))
   (h2:16≤ ordR q^(3 / 10^11:ℝ))
   (h3:6*Real.log (ordR q)≤ ordR q^(1/10 - 1/10^11:ℝ)):
   Scales q D T:=by
 let N:=ordR q
 have hN0:0< N:=by dsimp [N]; linarith
 have hN1:1≤ N:=by dsimp [N]; linarith
 have hQ:(q:ℝ)=N^(1/10:ℝ):=z626 q
 have hk:N^(1/10 - 1/10^11:ℝ)<(thresh q:ℝ):=z628 hN0
 have hp:(q:ℝ)*(T:ℝ)≤ N / 2:=by
   have hsq:N^(1/2:ℝ)*N^(1/2:ℝ)=N:=by
     rw [← Real.rpow_add hN0]
     norm_num
   have hroot:2≤ N^(1/2:ℝ):=by
     rw [← Real.sqrt_eq_rpow]
     have hfour:(2:ℝ)^2≤ N:=by dsimp [N]; linarith
     exact (Real.le_sqrt (by norm_num) hN0.le).mpr hfour
   calc
     _≤ N^(1/10:ℝ)*N^(2/5 - 2/10^11:ℝ):=
       mul_le_mul hQ.le hT (Nat.cast_nonneg _) (by positivity)
     _=N^(1/2 - 2/10^11:ℝ):=by rw [← Real.rpow_add hN0]; congr 1; ring
     _≤ N^(1/2:ℝ):=Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
     _≤ N/2:=by
       apply (le_div_iff₀ (by norm_num)).mpr
       exact (mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hN0.le (1/2:ℝ))).trans_eq hsq
 have he:q*T< q^10:=by
   have h:(q:ℝ)*(T:ℝ)< N:=hp.trans_lt (by linarith [hN0])
   have h':(q:ℝ)*(T:ℝ)<((q^10:ℕ):ℝ):=h
   exact_mod_cast h'
 have ho:1< q^10:=by
   have h:1<((q^10:ℕ):ℝ):=by unfold ordR at hN; linarith
   exact_mod_cast h
 have hright:N^( (1/10 - 1/10^11)+1:ℝ) / 2≤(thresh q:ℝ)*(N/2):=by
   rw [Real.rpow_add hN0,Real.rpow_one,mul_div_assoc]
   exact mul_le_mul_of_nonneg_right hk.le (by positivity)
 have hnum1:8*(q:ℝ)*((q:ℝ)*((D:ℝ)*(D:ℝ)))≤(thresh q:ℝ)*(N/2):=by
   calc
     _≤8*(N^(1/10:ℝ)*(N^(1/10:ℝ)*
         (N^(401/1000:ℝ)*N^(401/1000:ℝ)))):=by
       rw [mul_assoc]
       exact mul_le_mul_of_nonneg_left
         (mul_le_mul hQ.le
           (mul_le_mul hQ.le (mul_le_mul hD hD (Nat.cast_nonneg _) (by positivity))
             (by positivity) (by positivity))
           (by positivity) (by positivity)) (by norm_num)
     _=8*N^(1002/1000:ℝ):=by
       rw [← Real.rpow_add hN0,← Real.rpow_add hN0,← Real.rpow_add hN0]
       congr 2; ring
     _≤ N^((1/10 - 1/10^11)+1:ℝ) / 2:=by
       refine (le_div_iff₀ (by norm_num)).mpr ?_
       have hN':=mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN0.le (1002/1000:ℝ))
       calc
         _=N^(1002/1000:ℝ)*16:=by ring
         _≤ N^(1002/1000:ℝ)*N^(98/1000 - 1/10^11:ℝ):=hN'
         _=_:=by rw [← Real.rpow_add hN0]; congr 1; ring
     _≤_:=hright
 have hnum2:8*(q:ℝ)*((q:ℝ)*(((q:ℝ)*(T:ℝ))*(T:ℝ)))≤(thresh q:ℝ)*(N/2):=by
   calc
     _≤8*(N^(1/10:ℝ)*(N^(1/10:ℝ)*
         ((N^(1/10:ℝ)*N^(2/5 - 2/10^11:ℝ))*N^(2/5 - 2/10^11:ℝ)))):=by
       rw [mul_assoc]
       apply mul_le_mul_of_nonneg_left _ (by norm_num)
       apply mul_le_mul hQ.le _ (by positivity) (by positivity)
       apply mul_le_mul hQ.le _ (by positivity) (by positivity)
       apply mul_le_mul _ hT (by positivity) (by positivity)
       exact mul_le_mul hQ.le hT (by positivity) (by positivity)
     _=8*N^(11/10 - 4/10^11:ℝ):=by
       repeat rw [← Real.rpow_add hN0]
       congr 2; ring
     _≤ N^((1/10 - 1/10^11)+1:ℝ) / 2:=by
       refine (le_div_iff₀ (by norm_num)).mpr ?_
       have hN':=mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le (11/10 - 4/10^11:ℝ))
       calc
         _=N^(11/10 - 4/10^11:ℝ)*16:=by ring
         _≤ N^(11/10 - 4/10^11:ℝ)*N^(3/10^11:ℝ):=hN'
         _=_:=by rw [← Real.rpow_add hN0]; congr 1; ring
     _≤_:=hright
 have hCast:(q:ℝ)^10=N:=by
   unfold N ordR
   exact (Nat.cast_pow q 10).symm
 refine ⟨ho,he,?_,?_,?_⟩
 · rw [← Nat.cast_le (α:=ℝ)]
   push_cast [Nat.cast_sub ho.le]
   rw [hCast]
   change 8*(q:ℝ)*((q:ℝ)*((D:ℝ)*(D:ℝ)))≤(thresh q:ℝ)*(N - 1)
   exact hnum1.trans (mul_le_mul_of_nonneg_left (by dsimp [N]; linarith) (Nat.cast_nonneg _))
 · rw [← Nat.cast_le (α:=ℝ)]
   push_cast [Nat.cast_sub he.le]
   rw [hCast]
   change 8*(q:ℝ)*((q:ℝ)*(((q:ℝ)*(T:ℝ))*(T:ℝ)))≤
     (thresh q:ℝ)*(N - (q:ℝ)*(T:ℝ))
   exact hnum2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
 · have hl:3*Real.log N≤(thresh q:ℝ)*Real.log 2:=by
     have hh:(1 / 2:ℝ)≤ Real.log 2:=by linarith [Real.log_two_gt_d9]
     exact (show 3*Real.log N≤(thresh q:ℝ)*(1/2:ℝ) by linarith).trans
       (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
   have hpen:N^3≤(2:ℝ)^(thresh q):=by
     apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
     rw [Real.log_pow,Real.log_pow]
     norm_num
     exact hl
   have hreal:32*N^2≤(2:ℝ)^(thresh q):=calc
     _≤ N*N^2:=mul_le_mul_of_nonneg_right hN (by positivity)
     _=N^3:=by ring
     _≤_:=hpen
   dsimp [N,ordR] at hreal
   exact_mod_cast hreal
lemma z629: ∀ᶠ q:ℕ in atTop,Scales q (y116 q) (y100 q):=by
 have h1:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<98/1000 - 1/10^11)).comp z627
 have h2:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<3/10^11)).comp z627
 have hlog:=Asymp.z160 (a:=0) (b:=1/10 - 1/10^11)
   (k:=1) (C:=6) (by norm_num) (by norm_num)
 have hn:Tendsto (fun q:ℕ=>q^10) atTop atTop:=
   tendsto_atTop_mono (fun q=>Nat.le_self_pow (by decide:10≠0) q) tendsto_id
 filter_upwards [z627.eventually (eventually_ge_atTop (32:ℝ)),
   h1.eventually (eventually_ge_atTop (16:ℝ)),h2.eventually (eventually_ge_atTop (16:ℝ)),
   hn.eventually hlog] with q hN hD hT h
 have hp:0< ordR q:=by linarith
 have drop:6*Real.log (ordR q)≤ ordR q^(1/10 - 1/10^11:ℝ):=by
   change 6*Real.log (ordR q)^(1:ℝ)*ordR q^(0:ℝ)≤_ at h
   simpa only [Real.rpow_one,Real.rpow_zero,mul_one,ordR] using h
 exact scales hN (Nat.floor_le (Real.rpow_nonneg hp.le _)) (Nat.floor_le (Real.rpow_nonneg hp.le _))
   hD hT drop
end
end E8.CrossP
end

-- CrossFinish
section
namespace E8.CrossP
open scoped Classical
open Finset E8.Bgt
noncomputable section
variable {q t s:ℕ}
lemma z630 (H:Source q s) (ps:List (Split t)) (d:ℕ) (μ:ℝ)
   (hSym: ∀ i j,H.tip i j→ H.tip j i)
   (hLocalTip: ∀ i,(univ.filter (H.tip i)).card≤ d)
   (hrare:32*(Trsp.bad (fun p:Blocks q t=>
     ¬ ∀ a,(RandB.load (positions H) p a:ℝ)≤2*μ)).card≤ Fintype.card (Blocks q t))
   (hD:1+2*μ*(s:ℝ)≤ ordR q^(401 / 1000:ℝ))
   (hT:1+2*μ*(d:ℝ)≤ ordR q^(2/5 - 2/10^11:ℝ))
   (hsc:Scales q (y116 q) (y100 q)):
   rare H ps .crossA∧rare H ps .crossB:=by
 let good (p:Blocks q t):= ∀ a,(RandB.load (positions H) p a:ℝ)≤2*μ
 have hc:y79 (t:=t) H (y116 q) (y100 q):=by
   apply z625 H good _ _ hSym hrare
   · intro p hp a
     apply Nat.le_floor
     calc
       _≤((1+RandB.load (positions H) p a*s:ℕ):ℝ):=
         Nat.cast_le.mpr (z620 H p a)
       _≤1+2*μ*(s:ℝ):=by
         push_cast
         exact add_le_add_right (mul_le_mul_of_nonneg_right (hp a) (Nat.cast_nonneg s)) 1
       _≤_:=hD
   · intro p hp a
     apply Nat.le_floor
     calc
       _≤((1+RandB.load (positions H) p a*d:ℕ):ℝ):=
         Nat.cast_le.mpr (z622 H p a d hLocalTip)
       _≤1+2*μ*(d:ℝ):=by
         push_cast
         exact add_le_add_right (mul_le_mul_of_nonneg_right (hp a) (Nat.cast_nonneg d)) 1
       _≤_:=hT
 exact ⟨z618 H ps hc hsc,z619 H ps hc hsc⟩
end
end E8.CrossP
end

-- CrossUniform
section
namespace E8.Tern.Block
open E8.Bgt E8.CrossP E8.RandB Filter
open scoped Classical
lemma eventually_rare_cross_both:
   ∀ᶠ q:ℕ in atTop, ∀ {s d H:ℕ} (B:Block s d H) (h:s≤ q^9),
     (∀ i j,B.tip i j↔ B.tip j i)→
     1≤ d→ d≤ s→(s:ℝ)≤ ordR q^(1/10000:ℝ)→
     (H:ℝ)≤(d:ℝ)*ordR q^(-4/10^11:ℝ)→
     ∀ ps:List (Split (nBlk q s d)),
       rare (B.source h) ps .crossA∧rare (B.source h) ps .crossB:=by
 filter_upwards [z629,z519,z521,
   eventually_gt_atTop (0:ℕ)] with q scales prob caps qpos
 intro s d H B hf symm hd hds hs hH ps
 let C:=B.source hf
 let t:=nBlk q s d
 let μ:=loadMean q d
 have hH':(H:ℝ)≤(d:ℝ)*ordR q^(-(4/10^11):ℝ):=by
   simpa only [neg_div] using hH
 have hc:=caps s d H hd hs hH'
 have he:Trsp.bad (fun p:Blocks q t=>
     ¬ ∀ a,(RandB.load (CrossP.positions C) p a:ℝ)≤2*μ)=
     RandB.event (fun p:Blocks q t=>¬ LoadGood C d p):=by
   refine Finset.ext fun p=>?_
   rw [Trsp.mem_bad,mem_event]
   rfl
 have hprob:=prob s d C hd hds hs
 have hcoef:32≤100*q^2:=
   (show 32≤100 by decide).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos qpos))
 apply z630 C ps H μ (fun i j=>(symm i j).mp) B.tip_le _ hc.1 hc.2 scales
 rw [he]
 exact (Nat.mul_le_mul_right _ hcoef).trans hprob
end E8.Tern.Block
end

-- Complete
section
namespace E8.Bgt
open Filter Asymptotics Erdos813
lemma y50: ∀ᶠ q:ℕ in atTop,y56 q:=by
 filter_upwards [Tern.Block.eventually_rare_cross_both,y75] with q cross select
 intro s d H B hf hsym hd hds hs hslow hcap ps
 obtain ⟨hA,hB⟩:=cross B hf hsym hd hds hs hcap ps
 exact ⟨hA,hB,select B hf hsym hd hds hs hcap ps⟩
lemma y111: ∀ᶠ q:ℕ in atTop,y40 q:=
 y47 y50
lemma complete_upper: ∃ c₂>(0:ℝ),
   (fun n:ℕ ↦ (h n:ℝ))=O[atTop]
     (fun n:ℕ ↦ (n:ℝ)^(1 / 2 - c₂:ℝ)):=
 y107 y111
end E8.Bgt
end


section
namespace E8Lower
open Finset Filter Asymptotics Erdos813 SimpleGraph
private abbrev FS (n:ℕ):=Finset (Fin n)
lemma complete_lower : ∃ c₁>(0:ℝ),
  (fun n:ℕ ↦ (n:ℝ)^(1 / 3 + c₁:ℝ))=O[atTop] (fun n ↦ (h n:ℝ)) := by
  classical
  have hfin (n k:ℕ) (hk:1 ≤ k) (ha:h n ≤ k ^ 2):n ≤ 1000 * k ^ 5:=by
    obtain ⟨H,h7H,hnum⟩:=Nat.sInf_mem (s:={m | ∃ H:SimpleGraph (Fin n),EverySevenHasTriangle H ∧ H.cliqueNum = m}) ⟨_,⊤,everySevenHasTriangle_top n,rfl⟩
    let G:=Hᶜ
    have h7 (S:FS n) (hc:S.card = 7):∃ t ⊆ S,t.card = 3 ∧ G.IsIndepSet (t:Set _) :=
      let ⟨t,ts,tc⟩:=h7H S hc; ⟨t,ts,tc.card_eq,by simpa [G] using tc.isClique⟩
    have ind (s:FS n) (si:G.IsIndepSet (s:Set _)):s.card ≤ k ^ 2 :=
      (show H.IsClique (s:Set _) by simpa [G] using si).card_le_cliqueNum.trans (hnum ▸ ha)
    have htri {a b c:Fin n} (ab:G.Adj a b) (ac:G.Adj a c) (bc:G.Adj b c):G.IsClique (({a,b,c}:FS n):Set _):=fun x hx y hy ne => by
      simp only [mem_coe,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first | contradiction | assumption | exact Adj.symm (by assumption)
    have h2cl {t A B:FS n} (ht:G.IsIndepSet (t:Set _)) (ac:G.IsClique (A:Set _)) (bc:G.IsClique (B:Set _)) (sub:t ⊆ A ∪ B):t.card ≤ 2:=by
      have ov {C:FS n} (hc:G.IsClique (C:Set _)):(t ∩ C).card ≤ 1 :=
        card_le_one.2 fun x hx y hy => not_not.1 fun ne => ht (mem_inter.1 hx).1 (mem_inter.1 hy).1 ne (hc (mem_inter.1 hx).2 (mem_inter.1 hy).2 ne)
      have:=(card_le_card (show t ⊆ t ∩ A ∪ t ∩ B from fun x hx => (mem_union.1 (sub hx)).elim (fun h => mem_union_left _ (mem_inter.2 ⟨hx,h⟩)) (fun h => mem_union_right _ (mem_inter.2 ⟨hx,h⟩)))).trans (card_union_le _ _)
      have:=ov ac; have:=ov bc; omega
    by_cases hQ:∃ Q:FS n,Q.card = 4 ∧ G.IsClique (Q:Set _)
    · obtain ⟨Q,qc,qg⟩:=hQ; let P:=(univ:FS n) \ Q; let nb (x:Fin n):=P.filter (G.Adj x)
      have low (x) (xp:x ∈ P):(nb x).card ≤ k ^ 2:=ind _ fun u hu w hw ne uw => by
        obtain ⟨up,xu⟩:=mem_filter.1 hu; obtain ⟨wp,xw⟩:=mem_filter.1 hw
        have hd:Disjoint Q {x,u,w}:=disjoint_right.2 fun y hy => by simp only [mem_insert,mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> exact (mem_sdiff.1 (by assumption)).2
        obtain ⟨t,ts,tc,ti⟩:=h7 (Q ∪ {x,u,w}) (by rw [card_union_of_disjoint hd,qc]; simp [xu.ne,xw.ne,ne])
        have:=h2cl ti qg (htri xu xw uw) ts; omega
      let I:=P.powerset.filter fun s:FS n => G.IsIndepSet (s:Set _)
      obtain ⟨S,hs,hm⟩:=exists_max_image I card ⟨∅,mem_filter.2 ⟨mem_powerset.2 (empty_subset _),by simp⟩⟩
      obtain ⟨sp,si⟩:=mem_filter.1 hs
      have sub:P ⊆ S.biUnion fun w => insert w (nb w):=fun x hx => not_not.1 fun no => by
        have xs:x ∉ S:=fun h => no (mem_biUnion.2 ⟨x,h,mem_insert_self _ _⟩)
        have aw (w) (hw:w ∈ S):¬G.Adj w x:=fun e => no (mem_biUnion.2 ⟨w,hw,mem_insert_of_mem (mem_filter.2 ⟨hx,e⟩)⟩)
        have:=hm (insert x S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx (mem_powerset.1 sp)),fun a ha b hb ne => by
          rcases mem_insert.1 ha with rfl | hA
          · exact fun e => aw _ ((mem_insert.1 hb).resolve_left ne.symm) e.symm
          · rcases mem_insert.1 hb with rfl | hB
            · exact aw _ hA
            · exact si hA hB ne⟩)
        rw [card_insert_of_notMem xs] at this; omega
      have pb:P.card ≤ k ^ 2 * (k ^ 2 + 1):=(card_le_card sub).trans <| card_biUnion_le.trans <|
        (sum_le_sum fun w hw => (card_insert_le _ _).trans (Nat.add_le_add_right (low w (mem_powerset.1 sp hw)) 1)).trans (by simpa using ind S si)
      have nc:P.card + Q.card = n:=by simpa [P] using card_sdiff_add_card_eq_card (subset_univ Q)
      have:=Nat.pow_le_pow_right hk (show 2 ≤ 5 by decide); have:=Nat.pow_le_pow_right hk (show 4 ≤ 5 by decide); have:=one_le_pow₀ (n:=5) hk; nlinarith
    · have cmn {v w:Fin n} (vw:G.Adj v w):G.IsIndepSet {u | G.Adj v u ∧ G.Adj w u}:=fun x ⟨vx,wx⟩ y ⟨vy,wy⟩ xy e =>
        hQ ⟨{v,w,x,y},by simp [vw.ne,vx.ne,vy.ne,wx.ne,wy.ne,xy],fun a ha b hb ne => by
          simp only [mem_coe,mem_insert,mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> first | contradiction | assumption | exact Adj.symm (by assumption)⟩
      have hit (v:Fin n):∃ Z:FS n,Z.card ≤ 3 * k ^ 2 + 1 ∧ ∀ u w z,G.Adj v u → G.Adj v w → G.Adj u w → G.Adj u z → G.Adj w z → u ∈ Z ∨ w ∈ Z ∨ z ∈ Z:=by
        let Anch (A:FS n):=A.card = 3 ∧ v ∉ A ∧ G.IsClique (A:Set _) ∧ ∃ z ∈ A,∀ u ∈ A,u ≠ z → G.Adj v u
        let C:=((univ:Finset (FS n)).filter Anch).powerset.filter fun M => ∀ A ∈ M,∀ B ∈ M,A ≠ B → Disjoint A B
        obtain ⟨M,hm,hmax⟩:=exists_max_image C card ⟨∅,mem_filter.2 ⟨mem_powerset.2 (empty_subset _),by simp⟩⟩
        obtain ⟨ms,md⟩:=mem_filter.1 hm; have allA (A) (hA:A ∈ M):Anch A:=(mem_filter.1 (mem_powerset.1 ms hA)).2
        let tip (A:FS n):=if h:A ∈ M then (allA A h).2.2.2.choose else v
        have pick (A) (h:A ∈ M):tip A ∈ A ∧ ∀ u ∈ A,u ≠ tip A → G.Adj v u:=by simpa only [tip,dif_pos h] using (allA A h).2.2.2.choose_spec
        have hmi:M.card ≤ k ^ 2:=by
          rw [← card_image_of_injOn (f:=tip) fun A ha B hb e => not_not.1 fun ne => disjoint_left.1 (md A ha B hb ne) (pick A ha).1 (e ▸ (pick B hb).1)]
          refine ind _ fun x hx y hy ne ab => ?_
          obtain ⟨A,ha,rfl⟩:=mem_image.1 hx; obtain ⟨B,hb,rfl⟩:=mem_image.1 hy; have haA:=allA A ha; have hbB:=allA B hb
          obtain ⟨t,ts,tc,ti⟩:=h7 (insert v (A ∪ B)) (by rw [card_insert_of_notMem (by simp [haA.2.1,hbB.2.1]),card_union_of_disjoint (md A ha B hb fun h => ne (congrArg tip h)),haA.1,hbB.1])
          have vt:v ∈ t:=not_not.1 fun hn => by have:=h2cl ti haA.2.2.1 hbB.2.2.1 fun u hu => (mem_insert.1 (ts hu)).resolve_left fun e => hn (e ▸ hu); omega
          have sub:t ⊆ {v,tip A,tip B}:=fun u hu => by
            rcases mem_insert.1 (ts hu) with rfl | hab
            · simp
            rcases mem_union.1 hab with hA | hB
            · by_cases e:u = tip A
              · simp [e]
              exact (ti vt hu ((pick A ha).2 u hA e).ne ((pick A ha).2 u hA e)).elim
            · by_cases e:u = tip B
              · simp [e]
              exact (ti vt hu ((pick B hb).2 u hB e).ne ((pick B hb).2 u hB e)).elim
          have eq:t = {v,tip A,tip B}:=eq_of_subset_of_card_le sub (by have:=card_insert_le v ({tip A,tip B}:FS n); have:=card_insert_le (tip A) ({tip B}:FS n); simp only [card_singleton] at *; omega)
          exact ti (by simp [eq]) (by simp [eq]) ab.ne ab
        let Z:=insert v (M.biUnion id)
        refine ⟨Z,?_,fun u w z vu vw uw uz wz => not_not.1 fun miss => ?_⟩
        · have ub:=card_biUnion_le (s:=M) (t:=id); have ue:(∑ A ∈ M,A.card) = M.card * 3:=sum_const_nat fun A h => (allA A h).1
          have:=card_insert_le v (M.biUnion id); change (M.biUnion id).card ≤ ∑ A ∈ M,A.card at ub; dsimp [Z]; omega
        · push Not at miss; obtain ⟨nu,nw,nz⟩:=miss; have vz:v ≠ z:=by rintro rfl; exact nz (mem_insert_self _ _)
          let a:FS n:={u,w,z}
          have aa:Anch a:=⟨by simp [a,uw.ne,uz.ne,wz.ne],by simp [a,vu.ne,vw.ne,vz],htri uw uz wz,z,by simp [a],
            fun x hx ne => by simp only [a,mem_insert,mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> first | assumption | contradiction⟩
          have disj (A) (ha:A ∈ M):Disjoint a A:=disjoint_left.2 fun x hx hA => by
            have xz:x ∈ Z:=mem_insert_of_mem (mem_biUnion.2 ⟨A,ha,hA⟩); simp only [a,mem_insert,mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> contradiction
          have am:a ∉ M:=fun ha => disjoint_left.1 (disj a ha) (by simp [a]:u ∈ a) (by simp [a])
          have:=hmax (insert a M) (mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_filter.2 ⟨mem_univ _,aa⟩) (mem_powerset.1 ms)),fun A hA B hB ne => by
            rcases mem_insert.1 hA with rfl | hA <;> rcases mem_insert.1 hB with rfl | hB
            · contradiction
            · exact disj _ hB
            · exact (disj _ hA).symm
            · exact md _ hA _ hB ne⟩)
          rw [card_insert_of_notMem am] at this; omega
      let rch (T S:FS n):=T.filter fun z => ∃ y ∈ S,G.Adj y z
      have prn (T:FS n) (d:ℕ):∃ X ⊆ T,T.card ≤ X.card + (d + 1) * k ^ 2 ∧ ∀ S ⊆ X,G.IsIndepSet (S:Set _) → d * S.card ≤ (rch X S).card:=by
        let F:=T.powerset.filter fun S:FS n => G.IsIndepSet (S:Set _) ∧ (rch T S).card ≤ d * S.card
        obtain ⟨B,hB,maxB⟩:=F.exists_max_image card ⟨∅,by simp [F,rch,isIndepSet_iff]⟩
        obtain ⟨bt,hbi,few⟩:=mem_filter.1 hB; have bT:=mem_powerset.1 bt; let X:=T \ (B ∪ rch T B)
        refine ⟨X,sdiff_subset,?_,fun S sx si => not_not.1 fun sm => ?_⟩
        · have:=card_le_card_sdiff_add_card (s:=T) (t:=B ∪ rch T B); have:=Nat.mul_le_mul_left d (ind B hbi); have:=card_union_le B (rch T B); dsimp [X]; nlinarith [ind B hbi]
        · push Not at sm
          have no (y) (hy:y ∈ S):y ∉ B ∧ y ∉ rch T B:=not_or.1 fun h => (mem_sdiff.1 (sx hy)).2 (mem_union.2 h)
          have cr {y z} (hy:y ∈ S) (hz:z ∈ B):¬G.Adj z y:=fun h => (no y hy).2 (mem_filter.2 ⟨sdiff_subset (sx hy),z,hz,h⟩)
          have iu:G.IsIndepSet ((B ∪ S:FS n):Set _):=fun y hy z hz ne => by
            rcases mem_union.1 hy with yb | ys <;> rcases mem_union.1 hz with zb | zs
            · exact hbi yb zb ne
            · exact cr zs yb
            · exact fun h => cr ys zb h.symm
            · exact si ys zs ne
          have sub:rch T (B ∪ S) ⊆ rch T B ∪ rch X S:=fun z hz => by
            obtain ⟨zt,y,hy,adj⟩:=mem_filter.1 hz
            by_cases old:z ∈ rch T B
            · exact mem_union_left _ old
            rcases mem_union.1 hy with yb | ys
            · exact (old (mem_filter.2 ⟨zt,y,yb,adj⟩)).elim
            exact mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨zt,fun e => (mem_union.1 e).elim (fun zb => cr ys zb adj.symm) old⟩,y,ys,adj⟩)
          have eqc:=card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => (no _ h2).1 h1)
          have cr':=(card_le_card sub).trans (card_union_le _ _)
          have mc:=maxB (B ∪ S) (mem_filter.2 ⟨mem_powerset.2 (union_subset bT (sx.trans sdiff_subset)),iu,by rw [eqc,mul_add]; omega⟩)
          rw [eqc] at mc; have:S.card = 0:=by omega
          simp [this] at sm
      have sng {T:FS n} {d:ℕ} (exp:∀ S ⊆ T,G.IsIndepSet (S:Set _) → d * S.card ≤ (rch T S).card) {v:Fin n} (hv:v ∈ T):d ≤ (T.filter (G.Adj v)).card:=by
        simpa [rch] using exp {v} (singleton_subset_iff.2 hv) (by simp [isIndepSet_iff])
      by_contra! big
      have p23:k ^ 2 ≤ k ^ 3:=Nat.pow_le_pow_right hk (by decide); have p25:k ^ 2 ≤ k ^ 5:=Nat.pow_le_pow_right hk (by decide)
      obtain ⟨Y,_,yL,yE⟩:=prn univ (100 * k ^ 3); rw [card_univ,Fintype.card_fin] at yL
      have half:n < 2 * Y.card:=by nlinarith only [yL,big,p25]
      choose X sub sz exp using fun u:Fin n => prn (univ.filter (G.Adj u)) (4 * k)
      have mX {u z} (h:z ∈ X u):G.Adj u z:=(mem_filter.1 (sub u h)).2
      have rich (u) (hu:u ∈ Y):90 * k ^ 3 ≤ (X u).card:=by
        have l:=(sng yE hu).trans (card_le_card (t:=univ.filter (G.Adj u)) fun z hz => mem_filter.2 ⟨mem_univ _,(mem_filter.1 hz).2⟩); nlinarith only [l,sz u,p23]
      obtain ⟨v,hv⟩:∃ v:Fin n,40 * k ^ 3 < (Y.filter fun u => v ∈ X u).card:=by
        by_contra! none
        have e:=card_mul_le_card_mul (r:=fun u v => v ∈ X u) (s:=Y) (t:=univ) (m:=90 * k ^ 3) (n:=40 * k ^ 3) (fun u hu => by simpa [bipartiteAbove] using rich u hu) fun v _ => none v
        rw [card_univ,Fintype.card_fin] at e; exact (Nat.mul_lt_mul_of_pos_right half (by positivity:0 < 40 * k ^ 3)).not_ge (le_trans (by nlinarith) e)
      let U:=Y.filter fun u => v ∈ X u; obtain ⟨Z,zS,cov⟩:=hit v; let S:=U \ Z; let D (u:Fin n):=(X u).filter (G.Adj v)
      have vat {u} (hu:u ∈ U):v ∈ X u:=(mem_filter.1 hu).2; have vu {u} (hu:u ∈ U):G.Adj v u:=(mX (vat hu)).symm
      have zc:Z.card ≤ 4 * k ^ 2:=by nlinarith [show 0 < k ^ 2 by positivity]
      have many (u) (hu:u ∈ S):3 * k ≤ (Z.filter (· ∈ D u)).card:=by
        obtain ⟨uU,uz⟩:=mem_sdiff.1 hu; have dL:4 * k ≤ (D u).card:=sng (exp u) (vat uU); let R:=D u \ Z
        have rx:R ⊆ X u:=fun w hw => (mem_filter.1 (mem_sdiff.1 hw).1).1
        have ri:G.IsIndepSet (R:Set _):=(cmn (vu uU)).mono fun w hw => show G.Adj v w ∧ G.Adj u w from ⟨(mem_filter.1 (mem_sdiff.1 hw).1).2,mX (rx hw)⟩
        have sh:=(exp u R rx ri).trans (card_le_card (t:=Z) fun z hz => by
          obtain ⟨zx,w,wr,wz⟩:=mem_filter.1 hz; exact ((cov u w z (vu uU) (mem_filter.1 (mem_sdiff.1 wr).1).2 (mX (rx wr)) (mX zx) wz).resolve_left uz).resolve_left (mem_sdiff.1 wr).2)
        have lr:R.card ≤ k:=by by_contra! h; have:=Nat.mul_lt_mul_of_pos_left h (show 0 < 4 * k by positivity); nlinarith only [this,sh,zc]
        have:=card_sdiff_add_card_inter (D u) Z; rw [show Z.filter (· ∈ D u) = D u ∩ Z by ext; simp [and_comm]]; dsimp [R] at lr; omega
      have few (w) (_:w ∈ Z):(S.filter fun u => w ∈ D u).card ≤ k ^ 2:=ind _ <| by
        by_cases vw:G.Adj v w
        · exact (cmn vw).mono fun u hu => show G.Adj v u ∧ G.Adj w u from let ⟨uS,wd⟩:=mem_filter.1 hu; ⟨vu (mem_sdiff.1 uS).1,(mX (mem_filter.1 wd).1).symm⟩
        · rw [show S.filter (fun u => w ∈ D u) = ∅ from eq_empty_iff_forall_notMem.2 fun u h => vw (mem_filter.1 (mem_filter.1 h).2).2]; simp [isIndepSet_iff]
      have edges:=card_mul_le_card_mul (r:=fun u w => w ∈ D u) (s:=S) (t:=Z) (m:=3 * k) (n:=k ^ 2) many few
      have su:U.card ≤ S.card + Z.card:=card_le_card_sdiff_add_card; change 40 * k ^ 3 < U.card at hv
      nlinarith only [Nat.mul_lt_mul_of_pos_right (show 30 * k ^ 3 < S.card by omega) (show 0 < 3 * k by positivity),edges,Nat.mul_le_mul_right (k ^ 2) zc,Nat.zero_le (k ^ 4)]
  refine ⟨1 / 15,by norm_num,isBigO_iff.2 ⟨1000,?_⟩⟩
  filter_upwards [eventually_gt_atTop 1000] with n hn
  have pos:0 < h n:=by by_contra! hz; have:=hfin n 1 (by decide) (by omega); norm_num at this; omega
  let k:=(h n).sqrt + 1; have hk:=hfin n k (by dsimp [k]; omega) (Nat.lt_succ_sqrt' _).le; have hs:=Nat.sqrt_pos.2 pos
  have ksq:k ^ 2 ≤ 4 * h n:=calc k ^ 2 ≤ (2 * (h n).sqrt) ^ 2:=by gcongr; dsimp [k]; omega
    _ = 4 * (h n).sqrt ^ 2:=by ring
    _ ≤ _:=Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
  have powNat:n ^ 2 ≤ (1000 * h n) ^ 5:=calc n ^ 2 ≤ (1000 * k ^ 5) ^ 2:=by gcongr
    _ = 1000000 * (k ^ 2) ^ 5:=by ring
    _ ≤ 1000000 * (4 * h n) ^ 5:=by gcongr
    _ ≤ (1000 * h n) ^ 5:=by ring_nf; omega
  change ‖(n:ℝ) ^ (1 / 3 + 1 / 15:ℝ)‖ ≤ 1000 * ‖(h n:ℝ)‖
  rw [show (1 / 3 + 1 / 15:ℝ) = 2 / 5 by norm_num,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) (z:=(5:ℝ)) (by norm_num)).1 <| by rw [← Real.rpow_mul (by positivity)]; norm_num; exact_mod_cast powNat
end E8Lower
end

theorem OMA.solution : type_of% @Erdos813.erdos_813.variants.erdos_hajnal := by
  obtain ⟨c₁, hc₁, hlow⟩ := E8Lower.complete_lower
  obtain ⟨c₂, hc₂, hup⟩ := E8.Bgt.complete_upper
  refine ⟨?_, ?_⟩
  · refine Asymptotics.IsBigO.trans ?_ hlow
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · refine Asymptotics.IsBigO.trans hup ?_
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
