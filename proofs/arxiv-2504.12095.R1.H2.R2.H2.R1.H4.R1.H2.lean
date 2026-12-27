import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1

-- Credit: @ArneDeutsch
/-!
# Projection through an auxiliary cubic graph

Replace edges outside the specified region with large-girth gadgets.
Minimizing over the resulting graphs confines all small dense subsets to
the region. Then a suitable perfect matching projects to the original graph.

Part of our proof of the cubic case of Conjecture 1.1 in
https://arxiv.org/abs/2504.12095. The local matching arguments use
adaptations of @bigdegenenergy's regular bipartite matching lemmas.
-/

-- CoreWalk
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} (G : SimpleGraph V) (S : Finset V)
def nbr (x : V) := S.filter (G.Adj x)
def darts := ∑ x ∈ S, (nbr G S x).card
variable {G S}
variable (G S)
variable {G S} {i : ℕ} {x y : V} {p : List V}
end Grove
end

-- Region
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {v w k : ℕ}
def ringIn (G : SimpleGraph V) (S : Finset V) (m : ℕ) :=
  3 ≤ m ∧ ∃ f : Fin m ↪ V, (∀ i, f i ∈ S) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j)
variable [Fintype V]
def boundary (G : SimpleGraph V) (S : Finset V) :=
  ∑ x ∈ S, ((nbr G univ x) \ S).card
lemma degree (reg : ∀ x, (G.neighborSet x).ncard = 3) (x : V) :
    (nbr G univ x).card = 3 := by
  have eq : (↑(nbr G univ x) : Set V) = G.neighborSet x := by
    ext; simp [nbr]
  rw [← Set.ncard_coe_finset,eq,reg]
lemma boundary_eq (reg : ∀ x, (G.neighborSet x).ncard = 3) (S : Finset V) :
    boundary G S + darts G S = 3*S.card := by
  unfold boundary darts
  rw [← sum_add_distrib]
  have e (x : V) : (nbr G univ x ∩ S) = nbr G S x := by
    ext; simp [nbr,and_comm]
  simp_rw [← e,card_sdiff_add_card_inter,degree reg]
  simp [mul_comm]
end Grove
end

-- Shores
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
def long (G : SimpleGraph V) (k : ℕ) :=
  ∀ (T : Finset V), ∀ m ≤ 2*k, ¬ ringIn G T m
variable {M a k t u x r z c g C : ℕ}
end Grove
end

-- Cover12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical
variable {V : Type} {G : SimpleGraph V} {A : Finset V} {x : V} {N : ℕ}
def Two (G : SimpleGraph V) (A : Finset V) (x : V) :=
  ∃ y ∈ A, ∃ z ∈ A, G.Adj x y ∧ G.Adj x z ∧ y ≠ z
lemma two : Two G A x ↔ 2 ≤ (nbr G A x).card := by
  rw [show 2 = 1+1 by rfl,Nat.succ_le_iff,Finset.one_lt_card]
  simp only [Two,nbr,mem_filter]
  constructor
  · rintro ⟨y,h,z,l,u,v,w⟩;exact ⟨y,⟨h,u⟩,z,⟨l,v⟩,w⟩
  rintro ⟨y,⟨h,u⟩,z,⟨l,v⟩,w⟩;exact ⟨y,h,z,l,u,v,w⟩
def Thin (G : SimpleGraph V) (N : ℕ) :=
  ∀ A : Finset V, A.card ≤ N → ∀ a : V,
    (∀ x ∈ A, x ≠ a → Two G A x) → ∀ x ∈ A, x = a
abbrev Lift (V : Type) := V × (V → V → Bool)
def flip (u v : V) (b : V → V → Bool) := fun i j =>
  if (u=i ∧ v=j) ∨ (u=j ∧ v=i) then !(b i j) else b i j
def cover (G : SimpleGraph V) : SimpleGraph (Lift V) where
  Adj p q := G.Adj p.1 q.1 ∧ q.2 = flip p.1 q.1 p.2
  symm := by
    constructor
    rintro ⟨u,b⟩ ⟨v,c⟩ ⟨e,h⟩
    change c = flip u v b at h
    subst c
    refine ⟨e.symm,?_⟩
    change b = flip v u (flip u v b)
    funext i j
    simp only [flip]
    split_ifs <;> simp_all <;> tauto
  loopless := ⟨fun _ h => h.1.ne rfl⟩
lemma coverThin (h : Thin G N) : Thin (cover G) (N+1) := by
  intro A size a hi x hx
  by_contra ne
  obtain ⟨y,hy,z,hz,e,g,d⟩ := hi x hx ne
  have lift {u v w : Lift V} (b : (cover G).Adj u v) (c : (cover G).Adj u w)
      (n : v ≠ w) : v.1 ≠ w.1 := by
    intro eq
    exact n (Prod.ext eq (b.2.trans ((congrArg (fun r => flip u.1 r u.2) eq).trans c.2.symm)))
  have inj : Set.InjOn Prod.fst (↑A : Set (Lift V)) := by
    by_contra fail
    have low : (A.image Prod.fst).card < A.card := lt_of_le_of_ne card_image_le (mt card_image_iff.mp fail)
    have all := h (A.image Prod.fst) (by omega) a.1 (by
      intro v hv va
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      obtain ⟨p,hp,q,hq,b,c,n⟩ := hi u hu (fun l => va (l ▸ rfl))
      exact ⟨_,mem_image_of_mem _ hp,_,mem_image_of_mem _ hq,b.1,c.1,lift b c n⟩)
    exact e.1.ne ((all _ (mem_image_of_mem _ hx)).trans (all _ (mem_image_of_mem _ hy)).symm)
  let bit (p : Lift V) := p.2 x.1 y.1
  have diff : bit x ≠ bit y := by
    unfold bit
    rw [e.2];simp [flip]
  let B := A.filter (fun p => bit p ≠ bit a)
  have changeBit {p q} (hp : p ∈ A) (hq : q ∈ A) (ed : (cover G).Adj p q)
      (k : bit p ≠ bit q) : (p=x ∧ q=y) ∨ (p=y ∧ q=x) := by
    by_cases b : (p.1=x.1 ∧ q.1=y.1) ∨ (p.1=y.1 ∧ q.1=x.1)
    · exact b.imp (fun t => ⟨inj hp hx t.1,inj hq hy t.2⟩) (fun t => ⟨inj hp hy t.1,inj hq hx t.2⟩)
    exact (k (by unfold bit; rw [ed.2];simp [flip,b])).elim
  obtain ⟨p,q,hp,hq,ep,cp⟩ : ∃ p q, p ∈ B ∧ q ∈ A ∧ bit q = bit a ∧
      ∀ u v, ((u=x ∧ v=y) ∨ (u=y ∧ v=x)) → u=p ∨ u=q := by
    by_cases l : bit y = bit a
    · exact ⟨x,y,mem_filter.mpr ⟨hx,l ▸ diff⟩,hy,l,by intros;tauto⟩
    have eq : bit x = bit a := by cases b : bit x <;> cases c : bit y <;> cases r : bit a <;> simp_all
    exact ⟨y,x,mem_filter.mpr ⟨hy,l⟩,hx,eq,by intros;tauto⟩
  have short : B.card ≤ N := by
    have lt := card_lt_card (show B ⊂ A from Finset.ssubset_iff_subset_ne.mpr
      ⟨filter_subset _ _,fun f => (mem_filter.mp (show q ∈ B by rw [f];exact hq)).2 ep⟩)
    omega
  have all := h (B.image Prod.fst) (card_image_le.trans short) p.1 (by
    intro u hu up
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hu
    obtain ⟨ra,rn⟩ := mem_filter.mp hr
    have stay (w) (m : w ∈ A) (ad : (cover G).Adj r w) : w ∈ B := by
      refine mem_filter.mpr ⟨m,fun eq => ?_⟩
      rcases cp _ _ (changeBit ra m ad (by rw [eq];exact rn)) with l|l
      · exact up (congrArg Prod.fst l)
      exact rn (l.symm ▸ ep)
    obtain ⟨u,mu,v,mv,b,c,n⟩ := hi r ra (fun eq => rn (congrArg bit eq))
    exact ⟨_,mem_image_of_mem _ (stay u mu b),_,mem_image_of_mem _ (stay v mv c),b.1,c.1,lift b c n⟩)
  obtain ⟨pa,pn⟩ := mem_filter.mp hp
  obtain ⟨u,mu,v,mv,b,c,n⟩ := hi p pa (fun eq => pn (congrArg bit eq))
  have outside (w) (m : w ∈ A) (ad : (cover G).Adj p w) : w=q := by
    have diff' : bit p ≠ bit w := fun eq => ad.1.ne (all _
      (mem_image_of_mem _ (show w ∈ B from mem_filter.mpr ⟨m,by rw [← eq];exact pn⟩))).symm
    have pq : p ≠ q := fun eq => pn (eq.symm ▸ ep)
    have h1 := changeBit pa m ad diff'
    have h2 := cp _ _ (show ((w=x ∧ p=y) ∨ (w=y ∧ p=x)) by tauto)
    exact h2.resolve_left ad.ne.symm
  exact n ((outside _ mu b).trans (outside _ mv c).symm)
def Cubic (G : SimpleGraph V) := ∀ x, (G.neighborSet x).ncard = 3
lemma cubicOf [Fintype V] (h : ∀ x, (nbr G univ x).card = 3) : Cubic G := by
  intro x
  have eq : G.neighborSet x = (↑(nbr G univ x) : Set V) := by ext; simp [nbr]
  rw [eq,Set.ncard_coe_finset,h]
lemma coverCubic [Fintype V] (r : Cubic G) : Cubic (cover G) := by
  apply cubicOf
  intro p
  rw [← Grove.degree r p.1]
  apply card_bij (fun q _ => q.1)
  · intro q h;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  · intro u hu v hv eq
    exact Prod.ext eq ((mem_filter.mp hu).2.2.trans
      ((congrArg (fun w => flip p.1 w p.2) eq).trans (mem_filter.mp hv).2.2.symm))
  · intro u hu
    exact ⟨(u,flip p.1 u p.2),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2,rfl⟩,rfl⟩
theorem auxiliary [Nonempty V] [Fintype V] (r : Cubic G) (c : G.Coloring (Fin 2)) (N : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (H : SimpleGraph T),
      Cubic H ∧ Nonempty (H.Coloring (Fin 2)) ∧ Thin H N ∧ Even (Fintype.card T) := by
  induction N with
  | zero =>
    refine ⟨Lift V,inferInstance,inferInstance,cover G,coverCubic r,
      ⟨Coloring.mk (fun p => c p.1) (fun h => c.valid h.1)⟩,?_,?_⟩
    · intro A h a _ x hx; have := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩);omega
    · simp only [Lift,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool]
      have h := Fintype.card_pos (α:=V)
      exact Even.mul_left (Even.pow_of_ne_zero (Even.pow_of_ne_zero even_two h.ne') h.ne') _
  | succ N ih =>
    obtain ⟨T,ft,nt,H,r,⟨c⟩,h,e⟩ := ih
    exact ⟨Lift T,inferInstance,inferInstance,cover H,coverCubic r,
      ⟨Coloring.mk (fun p => c p.1) (fun h => c.valid h.1)⟩,coverThin h,
      by simp only [Lift,Fintype.card_prod];exact e.mul_right _⟩
end Splice
end

-- Switch12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Sum
variable {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T} {u v : V} {p q : T}
def keep (G : SimpleGraph V) (u v x y : V) :=
  G.Adj x y ∧ ¬(x=u ∧ y=v) ∧ ¬(x=v ∧ y=u)
def splice (G : SimpleGraph V) (H : SimpleGraph T) (u v : V) (p q : T) : SimpleGraph (V ⊕ T) where
  Adj
    | .inl x, .inl y => keep G u v x y
    | .inr x, .inr y => keep H p q x y
    | .inl x, .inr y => (x=u ∧ y=p) ∨ (x=v ∧ y=q)
    | .inr y, .inl x => (x=u ∧ y=p) ∨ (x=v ∧ y=q)
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp only [keep] <;> first | exact id | (rw [adj_comm];tauto)
  loopless := by constructor; intro x; cases x <;> simp [keep]
lemma colors (c : G.Coloring (Fin 2)) (b : H.Coloring (Fin 2)) (uv : G.Adj u v) (pq : H.Adj p q) :
    Nonempty ((splice G H u v p q).Coloring (Fin 2)) := by
  let f (z : T) := if b z = b p then c v else c u
  have one : c u ≠ f p := by simpa [f] using c.valid uv
  have two : c v ≠ f q := by simpa [f,(b.valid pq).symm] using c.valid uv.symm
  refine ⟨Coloring.mk (Sum.elim c f) ?_⟩
  intro x y e
  cases x <;> cases y <;> simp only [splice,Sum.elim_inl,Sum.elim_inr] at e ⊢
  · exact c.valid e.1
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  · rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact Ne.symm (by assumption)
  · have := b.valid e.1
    have := c.valid uv
    unfold f;split_ifs <;> omega
lemma degreeSide {L : Type} [Fintype L] [Fintype V] {K : SimpleGraph L} (l : V ↪ L) (r : T ↪ L)
    (apart : ∀ a b, l a ≠ r b) (all : ∀ z, (∃ x, z=l x) ∨ (∃ y, z=r y))
    (inside : ∀ x y, K.Adj (l x) (l y) ↔ keep G u v x y)
    (across : ∀ x y, K.Adj (l x) (r y) ↔ (x=u ∧ y=p) ∨ (x=v ∧ y=q))
    (reg : Cubic G) (uv : G.Adj u v) (x : V) :
    (nbr K univ (l x)).card = 3 := by
  have ne := uv.ne
  have diff (a b) : r b ≠ l a := (apart a b).symm
  by_cases a : x = u
  · subst x
    have eq : nbr K univ (l u) = insert (r p) (((nbr G univ u).erase v).map l) := by
      ext z
      rcases all z with ⟨y,rfl⟩|⟨y,rfl⟩
      · simp [nbr,inside,keep,ne,apart,and_comm]
      · simp [nbr,across,ne,apart,diff,EmbeddingLike.apply_eq_iff_eq]
    rw [eq,card_insert_of_notMem (by simp [apart]),card_map,card_erase_add_one (by simp [nbr,uv])]
    exact degree reg _
  by_cases b : x = v
  · subst x
    have eq : nbr K univ (l v) = insert (r q) (((nbr G univ v).erase u).map l) := by
      ext z
      rcases all z with ⟨y,rfl⟩|⟨y,rfl⟩
      · simp [nbr,inside,keep,ne.symm,apart,and_comm]
      · simp [nbr,across,ne.symm,apart,diff,EmbeddingLike.apply_eq_iff_eq]
    rw [eq,card_insert_of_notMem (by simp [apart]),card_map,card_erase_add_one (by simp [nbr,uv.symm])]
    exact degree reg _
  have eq : nbr K univ (l x) = (nbr G univ x).map l := by
    ext z
    rcases all z with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp [nbr,inside,keep,across,a,b,apart]
  rw [eq,card_map];exact degree reg _
def left (V T : Type) : V ↪ V ⊕ T := ⟨inl,inl_injective⟩
def right (V T : Type) : T ↪ V ⊕ T := ⟨inr,inr_injective⟩
lemma regular [Fintype V] [Fintype T] (reg : Cubic G) (r : Cubic H) (uv : G.Adj u v) (pq : H.Adj p q) :
    Cubic (splice G H u v p q) := by
  apply cubicOf
  rintro (x|x)
  · exact degreeSide (p:=p) (q:=q) (left V T) (right V T) (fun _ _ => by simp [left,right])
      (by rintro (x|y);exact .inl ⟨x,rfl⟩;exact .inr ⟨y,rfl⟩)
      (fun _ _ => .rfl) (fun _ _ => .rfl) reg uv x
  exact degreeSide (p:=u) (q:=v) (right V T) (left V T) (fun _ _ => by simp [left,right])
    (by rintro (x|y);exact .inr ⟨x,rfl⟩;exact .inl ⟨y,rfl⟩)
    (fun _ _ => .rfl) (by intro a b; simp [splice,left,right,and_comm]) r pq x
end Splice
end

-- Dense12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Sum
variable {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T} {u v : V} {p q : T}
    {N : ℕ}
def Dense (G : SimpleGraph V) (A : Finset V) := ∀ x ∈ A, Two G A x
lemma confine [Fintype T] (thin : Thin H N) (uv : G.Adj u v) (pq : H.Adj p q)
    {A : Finset (V ⊕ T)} (small : A.card ≤ N) (den : Dense (splice G H u v p q) A) :
    ∀ x : T, inr x ∉ A := by
  let B := univ.filter (fun x : T => (inr x : V ⊕ T) ∈ A)
  have mem (x) : x ∈ B ↔ inr x ∈ A := by simp [B]
  have sz : B.card ≤ N := (card_le_card_of_injOn (Sum.inr (α:=V))
    (fun x h => (mem x).mp h) inr_injective.injOn).trans small
  have move (x) (hx : x ∈ B) :
      Two H B x ∨ (x=p ∧ q ∉ B) ∨ (x=q ∧ p ∉ B) := by
    obtain ⟨y,hy,z,hz,e,f,n⟩ := den _ ((mem x).mp hx)
    have ne := pq.ne
    cases y <;> cases z <;> simp only [splice,keep] at e f n
    · exfalso;rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases f with ⟨rfl,h⟩|⟨rfl,h⟩ <;> tauto
    · rename_i a b
      rcases e with ⟨_,rfl⟩|⟨_,rfl⟩
      · by_cases s : q ∈ B
        · exact .inl ⟨q,s,b,(mem _).mpr hz,pq,f.1,fun eq => f.2.1 ⟨rfl,eq.symm⟩⟩
        exact .inr (.inl ⟨rfl,s⟩)
      by_cases s : p ∈ B
      · exact .inl ⟨p,s,b,(mem _).mpr hz,pq.symm,f.1,fun eq => f.2.2 ⟨rfl,eq.symm⟩⟩
      exact .inr (.inr ⟨rfl,s⟩)
    · rename_i b a
      rcases f with ⟨_,rfl⟩|⟨_,rfl⟩
      · by_cases s : q ∈ B
        · exact .inl ⟨q,s,b,(mem _).mpr hy,pq,e.1,fun eq => e.2.1 ⟨rfl,eq.symm⟩⟩
        exact .inr (.inl ⟨rfl,s⟩)
      by_cases s : p ∈ B
      · exact .inl ⟨p,s,b,(mem _).mpr hy,pq.symm,e.1,fun eq => e.2.2 ⟨rfl,eq.symm⟩⟩
      exact .inr (.inr ⟨rfl,s⟩)
    · exact .inl ⟨_,(mem _).mpr hy,_,(mem _).mpr hz,e.1,f.1,fun h => n (congrArg _ h)⟩
  have uniq : ∃ a, ∀ x ∈ B, x=a := by
    by_cases h : p ∈ B
    · exact ⟨p,thin B sz p (by intro x m ne; have := move x m;tauto)⟩
    exact ⟨q,thin B sz q (by intro x m ne; have := move x m; grind)⟩
  obtain ⟨a,all⟩ := uniq
  intro x hx
  obtain ⟨y,hy,z,hz,e,f,n⟩ := den _ hx
  have only (w) (m : w ∈ A) (ed : (splice G H u v p q).Adj (inr x) w) :
      (w=inl u ∧ x=p) ∨ (w=inl v ∧ x=q) := by
    cases w with
    | inl t => simpa [splice] using ed
    | inr t => exact (ed.1.ne ((all x ((mem x).mpr hx)).trans (all t ((mem t).mpr m)).symm)).elim
  have := only y hy e
  have := only z hz f
  have := pq.ne
  grind
lemma pullDense [Fintype V] {L : Type} {K : SimpleGraph L} (l : V ↪ L)
    (back : ∀ x y, K.Adj (l x) (l y) → G.Adj x y)
    {A : Finset L} (den : Dense K A) (sub : ∀ z ∈ A, ∃ x, z = l x) :
    ∃ B, Dense G B ∧ A = B.map l := by
  let B := univ.filter (fun x => l x ∈ A)
  have mem (x) : x ∈ B ↔ l x ∈ A := by simp [B]
  refine ⟨B,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,e,f,n⟩ := den _ ((mem _).mp hx)
    obtain ⟨a,rfl⟩ := sub _ hy
    obtain ⟨b,rfl⟩ := sub _ hz
    exact ⟨_,(mem _).mpr hy,_,(mem _).mpr hz,back _ _ e,back _ _ f,fun h => n (congrArg l h)⟩
  ext z
  constructor
  · intro m
    obtain ⟨a,rfl⟩ := sub _ m
    exact mem_map.mpr ⟨a,(mem _).mpr m,rfl⟩
  intro h;obtain ⟨a,m,rfl⟩ := mem_map.mp h;exact (mem _).mp m
end Splice
end

-- Project12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Sum
variable {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T} {u v : V} {p q : T}
structure Mate (G : SimpleGraph V) (m : V → V) : Prop where
  adj : ∀ x, G.Adj x (m x)
  rev : ∀ x, m (m x) = x
lemma evenInside {m : V → V} (h : Mate G m) (A : Finset V)
    (cl : ∀ x ∈ A, m x ∈ A) : Even A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases empty : A = ∅
    · simp [empty]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
    have mx : m x ∈ A.erase x := mem_erase.mpr ⟨(h.adj x).ne.symm,cl x hx⟩
    have small := (erase_ssubset mx).trans (erase_ssubset hx)
    obtain ⟨k,e⟩ := ih _ small (by
      intro y hy
      obtain ⟨a,b⟩ := mem_erase.mp hy
      obtain ⟨c,d⟩ := mem_erase.mp b
      exact mem_erase.mpr ⟨fun eq => c ((h.rev _).symm.trans ((congrArg m eq).trans (h.rev _))),
        mem_erase.mpr ⟨fun eq => a ((h.rev _).symm.trans (congrArg m eq)),cl _ d⟩⟩)
    have := card_erase_add_one hx
    have := card_erase_add_one mx
    exact ⟨k+1,by omega⟩
lemma bothPorts [Fintype T] (even : Even (Fintype.card T)) (uv : G.Adj u v) (pq : H.Adj p q)
    {m} (h : Mate (splice G H u v p q) m) : m (inl u) = inr p ↔ m (inl v) = inr q := by
  let R := univ.map (right V T)
  have no (x) : (inl x : V ⊕ T) ∉ R := by simp [R,right]
  have yes (x) : (inr x : V ⊕ T) ∈ R := mem_map.mpr ⟨_,mem_univ x,rfl⟩
  let B := R.filter fun x => m x ∈ R
  have eb := evenInside h B (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [h.rev];exact (mem_filter.mp hx).1⟩)
  have rc : R.card = Fintype.card T := by rw [card_map,card_univ]
  have odd (x) (eq : R \ B = {x}) : False := by
    have s := card_sdiff_add_card_eq_card (show B ⊆ R from filter_subset _ _)
    rw [eq,card_singleton] at s
    obtain ⟨a,ha⟩ := even
    obtain ⟨b,hb⟩ := eb
    omega
  have rev (x y) (e : m x = y) : m y = x := by rw [← e,h.rev]
  have mem (x) : x ∈ R \ B ↔
      (x=inr p ∧ m (inl u)=inr p) ∨ (x=inr q ∧ m (inl v)=inr q) := by
    constructor
    · intro a
      obtain ⟨w,z⟩ := mem_sdiff.mp a
      have out : m x ∉ R := fun t => z (mem_filter.mpr ⟨w,t⟩)
      obtain ⟨y,_,rfl⟩ := mem_map.mp w
      change m (inr y) ∉ R at out
      have adj := h.adj (inr y)
      cases eq : m (inr y) with
      | inr b => exact (out (eq ▸ yes _)).elim
      | inl a =>
        rw [eq] at adj
        rcases adj with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl ⟨rfl,rev _ _ eq⟩
        exact .inr ⟨rfl,rev _ _ eq⟩
    rintro (⟨rfl,e⟩|⟨rfl,e⟩) <;> exact mem_sdiff.mpr ⟨yes _,fun k =>
      no _ ((rev _ _ e) ▸ (mem_filter.mp k).2)⟩
  constructor
  · intro l;by_contra r;exact odd (inr p) (by ext; simp [mem,l,r])
  intro r;by_contra l;exact odd (inr q) (by ext; simp [mem,l,r])
lemma project [Fintype T] (even : Even (Fintype.card T)) (uv : G.Adj u v) (pq : H.Adj p q)
    {m} (h : Mate (splice G H u v p q) m) :
    ∃ b, Mate G b ∧ ∀ x y, b x = y → x=u ∨ y=u ∨ m (inl x)=inl y := by
  let b (x) := Sum.elim id (fun z => if z=p then v else u) (m (inl x))
  have use (x y) (e : m (inl x)=inl y) : b x = y := by simp [b,e]
  have link := bothPorts even uv pq h
  have l (e : m (inl u) = inr p) : b u = v := by simp [b,e]
  have r (e : m (inl v) = inr q) : b v = u := by simp [b,e,pq.ne.symm]
  have fact (x) : G.Adj x (b x) ∧ b (b x) = x ∧ (x=u ∨ b x=u ∨ m (inl x)=inl (b x)) := by
    have ed := h.adj (inl x)
    cases e : m (inl x) with
    | inl y =>
      rw [e] at ed
      rw [use _ _ e]
      exact ⟨ed.1,use _ _ (by rw [← e,h.rev]),.inr (.inr rfl)⟩
    | inr z =>
      rw [e] at ed
      change (x=u ∧ z=p) ∨ (x=v ∧ z=q) at ed
      rcases ed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [l e];exact ⟨uv,r (link.mp e),.inl rfl⟩
      rw [r e];exact ⟨uv.symm,l (link.mpr e),.inr (.inl rfl)⟩
  exact ⟨b,⟨fun x => (fact x).1,fun x => (fact x).2.1⟩,fun x y eq => eq ▸ (fact x).2.2⟩
end Splice
end

-- Model12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Sum
variable {V T L : Type} {G : SimpleGraph V} {H : SimpleGraph T} {K : SimpleGraph L}
  {W : Finset V} {e : V ↪ T} {N : ℕ}
structure Model (G : SimpleGraph V) (W : Finset V) (H : SimpleGraph T) (e : V ↪ T) : Prop where
  reg : Cubic H
  col : Nonempty (H.Coloring (Fin 2))
  back : ∀ x y, H.Adj (e x) (e y) → G.Adj x y
  stay : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → H.Adj (e x) (e y)
  small : ∀ A : Finset T, A.card ≤ 2*W.card → Dense H A → ∀ z ∈ A, ∃ x, z = e x
  proj : ∀ m, Mate H m → ∃ b, Mate G b ∧ ∀ x ∈ W, ∀ y ∈ W, b x=y → m (e x)=e y
def locked (H : SimpleGraph T) (B : Finset T) :=
  ∀ A : Finset T, A.card ≤ 2*B.card → Dense H A → A ⊆ B
lemma Model.step [Fintype T] [Fintype L] (d : Model G W H e)
    (r : Cubic K) (col : K.Coloring (Fin 2)) (thin : Thin K (2*W.card)) (even : Even (Fintype.card L))
    {x y : V} (out : x ∉ W) (uv : H.Adj (e x) (e y)) {p q} (pq : K.Adj p q) :
    Model G W (splice H K (e x) (e y) p q) (e.trans (left T L)) := by
  obtain ⟨c⟩ := d.col
  refine ⟨regular d.reg r uv pq,colors c col uv pq,fun a b h => d.back a b h.1,?_,?_,?_⟩
  · intro a ha b hb adj
    exact ⟨d.stay a ha b hb adj,fun t => out (e.injective t.1 ▸ ha),fun t => out (e.injective t.2 ▸ hb)⟩
  · intro A size den z hz
    obtain ⟨B,h,rfl⟩ := pullDense (G:=H) (K:=splice H K (e x) (e y) p q) (left T L) (fun _ _ h => h.1) den (by
      rintro (t|l) m
      · exact ⟨t,rfl⟩
      exact (confine thin uv pq size den _ m).elim)
    rw [card_map] at size
    obtain ⟨t,mt,rfl⟩ := mem_map.mp hz
    obtain ⟨a,rfl⟩ := d.small _ size h t mt
    exact ⟨a,rfl⟩
  · intro m hm
    obtain ⟨b,hb,pr⟩ := project even uv pq hm
    obtain ⟨f,hf,old⟩ := d.proj b hb
    refine ⟨f,hf,fun a ha z hz eq => ?_⟩
    rcases pr _ _ (old a ha z hz eq) with j|j|j
    · exact (out (e.injective j ▸ ha)).elim
    · exact (out (e.injective j ▸ hz)).elim
    exact j
lemma minimize [Fintype V] [Nonempty V] (reg : Cubic G) (c : G.Coloring (Fin 2)) (W : Finset V) :
    ∃ (T : Type) (_ : Fintype T) (H : SimpleGraph T) (e : V ↪ T),
      Model G W H e ∧ locked H (W.map e) := by
  let size {T : Type} (H : SimpleGraph T) (e : V ↪ T) :=
    (univ : Finset (V × V)).filter fun a => H.Adj (e a.1) (e a.2)
  let P (n : ℕ) := ∃ (T : Type) (_ : Fintype T) (H : SimpleGraph T) (e : V ↪ T),
    Model G W H e ∧ (size H e).card = n
  have ex : ∃ n, P n := by
    refine ⟨_,V,inferInstance,G,Function.Embedding.refl V,⟨reg,⟨c⟩,fun _ _ => id,
      fun _ _ _ _ => id,fun _ _ _ x _ => ⟨x,rfl⟩,fun m h => ⟨m,h,fun _ _ _ _ => id⟩⟩,rfl⟩
  obtain ⟨T,ft,H,e,d,eq⟩ := Nat.find_spec ex
  refine ⟨T,ft,H,e,d,?_⟩
  intro A small den z hz
  rw [card_map] at small
  obtain ⟨x,rfl⟩ := d.small A small den _ hz
  by_contra fail
  have out : x ∉ W := fun m => fail (mem_map.mpr ⟨x,m,rfl⟩)
  obtain ⟨w,hw,_,_,uv,_⟩ := den _ hz
  obtain ⟨y,rfl⟩ := d.small A small den _ hw
  obtain ⟨L,fl,ne,K,r,⟨b⟩,th,ev⟩ := auxiliary reg c (2*W.card)
  obtain ⟨p⟩ := ne
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (nbr K univ p).card by rw [degree r];decide)
  have pq := (mem_filter.mp hq).2
  let J := splice H K (e x) (e y) p q
  let f := e.trans (left T L)
  have s : size J f ⊂ size H e := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun a m => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp m).2.1⟩,fun h => ?_⟩
    have old : (x,y) ∈ size H e := mem_filter.mpr ⟨mem_univ _,uv⟩
    rw [← h] at old
    exact (mem_filter.mp old).2.2.1 ⟨rfl,rfl⟩
  have low := Nat.find_min' ex (show P (size J f).card from
    ⟨_,inferInstance,J,f,d.step r b th ev out uv pq,rfl⟩)
  exact (card_lt_card s).not_ge (eq.trans_le low)
lemma move [Fintype T] [Fintype L] (d : Model G W H e) (l : locked H (W.map e))
    (f : T ≃ L) :
    ∃ J : SimpleGraph L, Model G W J (e.trans f.toEmbedding) ∧ locked J (W.map (e.trans f.toEmbedding)) := by
  let J : SimpleGraph L := {Adj := fun x y => H.Adj (f.symm x) (f.symm y)
                            symm := ⟨fun _ _ h => h.symm⟩
                            loopless := ⟨fun _ h => h.ne rfl⟩}
  have edge (x y) : J.Adj (f x) (f y) ↔ H.Adj x y := by simp [J]
  have reg : Cubic J := by
    apply cubicOf
    intro x
    obtain ⟨a,rfl⟩ := f.surjective x
    have eq : nbr J univ (f a) = (nbr H univ a).map f.toEmbedding := by
      ext z; obtain ⟨w,rfl⟩ := f.surjective z
      simp [nbr,edge]
    rw [eq,card_map,degree d.reg]
  obtain ⟨c⟩ := d.col
  have lock : locked J (W.map (e.trans f.toEmbedding)) := by
    intro A sm den
    obtain ⟨B,h,rfl⟩ := pullDense (G:=H) f.toEmbedding (fun _ _ => (edge _ _).mp) den
      (fun z _ => ⟨f.symm z,(f.apply_symm_apply _).symm⟩)
    rw [card_map,card_map] at sm
    rw [← Finset.map_map]
    exact map_subset_map.mpr (l B (by rwa [card_map]) h)
  refine ⟨J,⟨reg,⟨Coloring.mk (fun x => c (f.symm x)) (fun h => c.valid h)⟩,
    fun x y a => d.back _ _ ((edge _ _).mp a),fun _ a _ b h => (edge _ _).mpr (d.stay _ a _ b h),?_,?_⟩,lock⟩
  · intro A sm den z m
    obtain ⟨x,_,eq⟩ := mem_map.mp (lock A (by rwa [card_map]) den m)
    exact ⟨x,eq.symm⟩
  intro m hm
  let b := fun x => f.symm (m (f x))
  have hb : Mate H b := by
    constructor
    · intro x;apply (edge _ _).mp;simpa [b] using hm.adj (f x)
    intro x;simp [b,hm.rev]
  obtain ⟨g,hg,k⟩ := d.proj _ hb
  refine ⟨g,hg,fun x a y b' eq => ?_⟩
  exact f.symm_apply_eq.mp (k x a y b' eq)
end Splice
end

-- Result18
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def SplitFactor (G : SimpleGraph (Fin n)) :=
  ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected
end Canopy
end

-- RegionLift12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Canopy
variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {W : Finset (Fin n)} {S : Finset (Fin m)} {e : Fin n ↪ Fin m}
lemma ringDense (f : Fin k ↪ Fin m) (lo : 3 ≤ k)
    (adj : ∀ i j, i.val+1=j.val ∨ i.val+1=k ∧ j.val=0 → H.Adj (f i) (f j)) :
    Dense H (univ.map f) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  let a : Fin k := ⟨if i.val=0 then k-1 else i.val-1,by split <;> omega⟩
  let b : Fin k := ⟨if i.val+1=k then 0 else i.val+1,by split <;> omega⟩
  refine ⟨f a,mem_map.mpr ⟨a,mem_univ _,rfl⟩,f b,mem_map.mpr ⟨b,mem_univ _,rfl⟩,
    (adj a i ?_).symm,adj i b ?_,f.injective.ne ?_⟩
  · simp only [a];split <;> omega
  · simp only [b];split <;> omega
  · intro eq;have := congrArg Fin.val eq;simp only [a,b] at this;split_ifs at this <;> omega
lemma Model.price (d : Model G W H e) (reg : Cubic G) :
    boundary H (W.map e) = boundary G W := by
  have eq : darts H (W.map e) = darts G W := by
    unfold darts
    rw [sum_map]
    apply sum_congr rfl
    intro x hx
    have same : nbr H (W.map e) (e x) = (nbr G W x).map e := by
      ext z
      constructor
      · intro h
        obtain ⟨m,adj⟩ := mem_filter.mp h
        obtain ⟨y,hy,rfl⟩ := mem_map.mp m
        exact mem_map.mpr ⟨y,mem_filter.mpr ⟨hy,d.back _ _ adj⟩,rfl⟩
      intro h
      obtain ⟨y,b,rfl⟩ := mem_map.mp h
      obtain ⟨hy,adj⟩ := mem_filter.mp b
      exact mem_filter.mpr ⟨mem_map.mpr ⟨y,hy,rfl⟩,d.stay x hx y hy adj⟩
    rw [same,card_map]
  have z := boundary_eq d.reg (W.map e)
  rw [card_map,eq] at z
  have := boundary_eq reg W
  omega
end Splice
end

-- Close12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Fin n)}
lemma hit {x y : Fin n} (adj : G.Adj x y) : y ∈ nbr G univ x := mem_filter.mpr ⟨mem_univ _,adj⟩
lemma splitMate (reg : Cubic G) {A : Finset (Fin n)} (pos : A.Nonempty)
    (den : Dense G A) {m} (h : Mate G m) (off : ∀ x ∈ A, m x ∉ A) : SplitFactor G := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ y ≠ m x
      symm := ⟨fun x y a => ⟨a.1.symm,fun eq => a.2 ((h.rev _).symm.trans (congrArg m eq.symm))⟩⟩
      loopless := ⟨fun _ a => a.1.ne rfl⟩ }
  have deg (x) : (F.neighborSet x).ncard = 2 := by
    have eq : F.neighborSet x = G.neighborSet x \ {m x} := by ext; simp [F]
    rw [eq,Set.ncard_sdiff_singleton_of_mem (show m x ∈ G.neighborSet x from h.adj x),reg]
  have shut (x) (hx : x ∈ A) (y) (adj : F.Adj x y) : y ∈ A := by
    have inc : nbr G A x ⊆ nbr F univ x := by
      intro z hz
      obtain ⟨m',e⟩ := mem_filter.mp hz
      exact hit (G:=F) ⟨e,fun eq => off _ hx (eq ▸ m')⟩
    have eq : (nbr F univ x).card = 2 := by
      rw [← Set.ncard_coe_finset,show (↑(nbr F univ x) : Set (Fin n)) = F.neighborSet x by ext;simp [nbr],deg]
    have same := eq_of_subset_of_card_le inc (eq.trans_le (two.mp (den x hx)))
    exact (mem_filter.mp (show y ∈ nbr G A x by rw [same];exact hit adj)).1
  refine ⟨F,fun _ _ g => g.1,deg,?_⟩
  intro conn
  obtain ⟨x,hx⟩ := pos
  obtain ⟨p⟩ := conn.preconnected x (m x)
  have travel {u v} (w : F.Walk u v) (hu : u ∈ A) : v ∈ A := by
    induction w with
    | nil => exact hu
    | cons e t ih => exact ih (shut _ hu _ e)
  exact off _ hx (travel p hx)
end Splice
namespace Dozen
open SimpleGraph Grove Canopy
end Dozen
end

-- Transfer42
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Canopy
variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {W : Finset (Fin n)} {e : Fin n ↪ Fin m}
lemma Model.longer42 (d : Model G W H e) (l : locked H (W.map e))
    (sz : 165 ≤ W.card) (free : ∀ k ≤ 14, ¬ ringIn G W k) : long H 7 := by
  rintro A k le ⟨lo,f,_,adj⟩
  have sub := l _ (by rw [card_map,card_univ,Fintype.card_fin,card_map];omega) (ringDense f lo adj)
  have ex (i) : ∃ a ∈ W, e a = f i := mem_map.mp (sub (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  choose g h eq using ex
  have inj : Function.Injective g := fun i j t => f.injective
    ((eq i).symm.trans ((congrArg e t).trans (eq j)))
  apply free k le
  refine ⟨lo,⟨g,inj⟩,h,fun i j a => d.back (g i) (g j) ?_⟩
  rw [eq,eq];exact adj i j a
variable {S D B : Finset (Fin n)}
end Splice
end

open Finset SimpleGraph Grove Classical Splice in
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1.H2 := by
  intro n inst G col reg W sz bound free
  have de (k : ℕ) : (fun a b : Fin k => Classical.propDecidable (a = b)) = instDecidableEqFin k :=
    Subsingleton.elim _ _
  have cut : boundary G W ≤ 42 := by
    unfold boundary nbr
    rw [de]
    exact bound
  obtain ⟨T,ft,H,e,d,l⟩ := minimize reg col W
  let f := Fintype.equivFin T
  obtain ⟨J,a,b⟩ := move d l f
  let g := e.trans f.toEmbedding
  have large : 165 ≤ (W.map g).card := by rwa [card_map]
  have : NeZero (Fintype.card T) := ⟨by
    have t := card_le_univ (W.map g)
    rw [Fintype.card_fin] at t;omega⟩
  obtain ⟨c⟩ := a.col
  have price := (a.price reg).trans_le cut
  unfold boundary nbr at price
  rw [de] at price
  refine ⟨_,J,W.map g,this,⟨c⟩,a.reg,a.longer42 b sz free,b,large,price,?_⟩
  rintro ⟨S,sub,pos,den,m,ad,rev,off⟩
  have hm : Mate J m := ⟨ad,rev⟩
  change Dense J S at den
  obtain ⟨A,t,eq⟩ := pullDense g a.back den (by
    intro z hz
    obtain ⟨x,_,e⟩ := mem_map.mp (sub hz)
    exact ⟨x,e.symm⟩)
  rw [eq] at sub pos off
  have inside : A ⊆ W := map_subset_map.mp sub
  obtain ⟨r,hr,lift⟩ := a.proj _ hm
  refine splitMate reg (card_pos.mp (by simpa using card_pos.mpr pos)) t hr ?_
  intro x hx mem
  apply off (g x) (mem_map.mpr ⟨x,hx,rfl⟩)
  exact mem_map.mpr ⟨r x,mem,(lift x (inside hx) _ (inside mem) rfl).symm⟩
