import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1

-- Credit: @ArneDeutsch
/-!
# An eight-cycle without a grid gives two compatible families of traces

Reduce to two sets of matching traces on the four spokes and five links
between the shores. Separate the cases of five distinct link ends on both
shores and two links meeting on one shore. For distinct endpoints extract the additional
restrictions on the selected triples by patching across tight cuts. The Hall and boundary arguments concern actual shores. For context see Conjecture 1.1 at
https://arxiv.org/abs/2504.12095. The proof uses the degree identity
in @bigdegenenergy's reduction.
-/
namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {X Y Z W : Finset (Fin n)} {i : Fin 2}
structure Block (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i : Fin 2)
    (X Y : Finset (Fin n)) : Prop where
  size : Y.card = X.card + 2
  small : (X ∪ Y).card + 2 ≤ n
  row : ∀ x ∈ X, c x = i
  col : ∀ y ∈ Y, c y ≠ i
  adj : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y
  covers : ∀ y ∈ Y, ∃ x ∈ X, G.Adj x y
def Enough (G : SimpleGraph (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
    4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard
lemma enough (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : ∀ T : Finset (Fin n), 3 ≤ T.card → T.card + 3 ≤ n →
      5 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard) :
    Enough G := by
  have two (T : Finset (Fin n)) (size : T.card = 2) :
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard := by
    calc
      4 = ∑ _x ∈ T, (2 : ℕ) := by simp [size]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have sub : G.neighborSet x ∩ (T : Set (Fin n)) ⊆ (↑(T.erase x) : Set (Fin n)) :=
          fun _ h => Finset.mem_erase.mpr ⟨(show G.Adj _ _ from h.1).ne.symm,h.2⟩
        have d := Set.ncard_le_ncard sub
        rw [Set.ncard_coe_finset,Finset.card_erase_of_mem hx] at d
        have := parts G T x
        rw [reg] at this
        omega
  intro T a b
  by_cases h : T.card = 2
  · exact two T h
  by_cases k : T.card + 2 = n
  · rw [← flip_cut G T]
    exact two _ (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  exact le_trans (by decide : 4 ≤ 5) (big T (by omega) (by omega))
noncomputable def exits (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :=
  (Y ×ˢ Xᶜ).filter fun e => G.Adj e.1 e.2
lemma mem_exits {x y : Fin n} :
    (x,y) ∈ exits G X Y ↔ x ∈ Y ∧ y ∉ X ∧ G.Adj x y := by
  simp [exits,and_assoc]
lemma Block.six (s : Block G c i X Y) (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    (exits G X Y).card = 6 := by
  have h : (exits G X Y).card =
      ∑ x ∈ Y, (G.neighborSet x \ (X : Set (Fin n))).ncard := by
    unfold exits
    rw [Finset.card_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter,← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [and_comm]
  have e := partition_count reg X Y X (fun _ _ _ _ => Iff.rfl)
  rw [swap G Y X] at e
  have g : (∑ x ∈ X, (G.neighborSet x ∩ (Y : Set (Fin n))).ncard) = X.card * 3 := by
    calc
      _ = ∑ _x ∈ X, (3 : ℕ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Set.inter_eq_self_of_subset_left (show G.neighborSet x ⊆ (Y : Set (Fin n))
          from fun y hy => s.adj x hx y hy),reg]
      _ = _ := by simp
  rw [g,s.size] at e
  omega
lemma Block.matching (s : Block G c i X Y) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : Enough G) {a b : Fin n} (ha : a ∈ Y) (hb : b ∈ Y) (ab : a ≠ b) :
    ∃ f : X ≃ (↥(Y \ {a,b} : Finset (Fin n))), ∀ x, G.Adj x.val (f x).val := by
  let D := Y \ {a,b}
  have sub : ({a,b} : Finset (Fin n)) ⊆ Y := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have eq : D.card = X.card := by
    unfold D
    rw [Finset.card_sdiff_of_subset sub,Finset.card_pair ab,s.size]
    omega
  let R (x : X) (y : D) := G.Adj x.val y.val
  have hall (U : Finset X) : U.card ≤ (Finset.univ.filter fun y : D => ∃ x ∈ U, R x y).card := by
    by_cases non : U.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp non]
    let A := U.image (fun x => x.val)
    let T := Finset.univ.filter fun y : D => ∃ x ∈ U, R x y
    let B := T.image (fun y => y.val) ∪ {a,b}
    have ax : A ⊆ X := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.property
    have bys : B ⊆ Y := by
      refine Finset.union_subset ?_ sub
      intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_sdiff.mp z.property).1
    have all (x) (hx : x ∈ A) (y) (e : G.Adj x y) : y ∈ B := by
      by_cases hy : y ∈ ({a,b} : Finset (Fin n))
      · exact Finset.mem_union_right _ hy
      have yd : y ∈ D := Finset.mem_sdiff.mpr ⟨s.adj x (ax hx) y e,hy⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨y,yd⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,e⟩,rfl⟩)
    have g := gain c i reg big (fun x hx => s.row x (ax hx)) (fun y hy => s.col y (bys hy))
      all (non.image _) (le_trans (Nat.add_le_add_right
        (Finset.card_le_card (Finset.union_subset_union ax bys)) _) s.small)
    have ba : B.card ≤ T.card + 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_pair ab]
      exact Nat.add_le_add_right Finset.card_image_le _
    have ca : A.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    change U.card ≤ T.card
    omega
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,eq]⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
structure Split (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (X Y Z W S : Finset (Fin n)) : Prop where
  left : Block G c i X Y
  right : Block G c j Z W
  ne : i ≠ j
  apart : Disjoint (X ∪ Y) (Z ∪ W)
  outside : Disjoint ((X ∪ Y) ∪ (Z ∪ W)) S
  cover : (X ∪ Y) ∪ (Z ∪ W) ∪ S = Finset.univ
  away : ∀ x ∈ X ∪ Z, ∀ u ∈ S, ¬ G.Adj x u
lemma Split.symm (p : Split G c i j X Y Z W S) : Split G c j i Z W X Y S where
  left := p.right
  right := p.left
  ne := p.ne.symm
  apart := p.apart.symm
  outside := by rw [Finset.union_comm (Z ∪ W)]; exact p.outside
  cover := by rw [Finset.union_comm (Z ∪ W)]; exact p.cover
  away := by rw [Finset.union_comm Z X]; exact p.away
lemma Split.spoke (p : Split G c i j X Y Z W S) {a y}
    (ha : a ∈ S) (ca : c a = i) (e : G.Adj a y) (out : y ∉ S) : y ∈ Y := by
  have h : y ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := p.cover ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at h
  rcases h with ((hx|hy)|(hz|hw))|h
  · exact (p.away y (Finset.mem_union_left _ hx) a ha e.symm).elim
  · exact hy
  · exact (p.away y (Finset.mem_union_right _ hz) a ha e.symm).elim
  · have := p.right.col y hw
    have := p.ne
    have := c.valid e
    omega
  · contradiction
lemma Split.link (p : Split G c i j X Y Z W S) {x y}
    (h : (x,y) ∈ exits G X Y) (out : y ∉ S) : (y,x) ∈ exits G Z W := by
  obtain ⟨hx,ny,g⟩ := mem_exits.mp h
  refine mem_exits.mpr ⟨?_,fun u => Finset.disjoint_left.mp p.apart (Finset.mem_union_right _ hx) (Finset.mem_union_left _ u),g.symm⟩
  have all : y ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := p.cover ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at all
  have := p.ne
  have := c.valid g
  have := p.left.col x hx
  rcases all with ((h|h)|(h|h))|h
  · contradiction
  · have := p.left.col y h; omega
  · have := p.right.row y h; omega
  · exact h
  · contradiction
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
abbrev MapV (n : ℕ) := Fin n → Fin n
structure Loc (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) : Prop where
  adj : ∀ x ∈ D, G.Adj x (m x)
  rev : ∀ x ∈ D, m x ∈ D → m (m x) = x
def Apart (D : Finset (Fin n)) (m b : MapV n) := ∀ x ∈ D, m x ≠ b x
def Shut (D : Finset (Fin n)) (f : MapV n) (T : Fin n → Prop) :=
  ∀ x ∈ D, f x ∈ D → (T x ↔ T (f x))
def ClosedAt (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) (T : Fin n → Prop) :=
  ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → m x ≠ y → (T x ↔ T y)
variable {m b g : MapV n}
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {m b g : MapV n}
lemma chain (D : Finset (Fin n)) (f r : MapV n)
    (fr : ∀ x ∈ D, f x ∈ D → r (f x) = x)
    (rf : ∀ x ∈ D, r x ∈ D → f (r x) = x)
    (a) (ha : a ∈ D) (start : r a ∉ D) :
    ∃ (T : Fin n → Prop) (z : Fin n), Shut D f T ∧ Shut D r T ∧
      (∀ y ∈ D, r y ∉ D → (T y ↔ y = a)) ∧
      z ∈ D ∧ f z ∉ D ∧ (∀ y ∈ D, f y ∉ D → (T y ↔ y = z)) := by
  let T (x : Fin n) := ∀ U : Fin n → Prop, U a → (∀ y ∈ D, U y → f y ∈ D → U (f y)) → U x
  have ta : T a := fun _ h _ => h
  have step (y) (hy : y ∈ D) (ty : T y) (h : f y ∈ D) : T (f y) :=
    fun U h₀ s => s y hy (ty U h₀ s) h
  have prev (x) (tx : T x) : x = a ∨ (r x ∈ D ∧ T (r x)) := by
    have d := tx (fun y => T y ∧ (y = a ∨ (r y ∈ D ∧ T (r y))))
      ⟨ta,Or.inl rfl⟩ (fun y hy ty h => ⟨step y hy ty.1 h,Or.inr (by rw [fr y hy h]; exact ⟨hy,ty.1⟩)⟩)
    exact d.2
  have fs : Shut D f T := by
    intro x hx h
    refine ⟨fun tx => step x hx tx h,fun tx => ?_⟩
    have v := prev _ tx
    rw [fr x hx h] at v
    exact (v.resolve_left fun eq => start (by rw [← eq, fr x hx h]; exact hx)).2
  have rs : Shut D r T := by
    intro x hx h
    have d := fs _ h (by rw [rf x hx h]; exact hx)
    rw [rf x hx h] at d
    exact d.symm
  let A := D.filter T
  let B := A.filter (fun y => f y ∈ D)
  have ah : a ∈ A := Finset.mem_filter.mpr ⟨ha,ta⟩
  have eq : B.image f = A.erase a := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,hf⟩ := Finset.mem_filter.mp hy
      obtain ⟨yd,ty⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => start (by rw [← e,fr y yd hf];exact yd),
        Finset.mem_filter.mpr ⟨hf,step y yd ty hf⟩⟩
    · intro h
      obtain ⟨ne,yn⟩ := Finset.mem_erase.mp h
      obtain ⟨xd,tx⟩ := Finset.mem_filter.mp yn
      obtain ⟨rd,tr⟩ := (prev x tx).resolve_left ne
      exact Finset.mem_image.mpr ⟨r x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨rd,tr⟩,by rw [rf x xd rd];exact xd⟩,rf x xd rd⟩
  have left (x) (hx : x ∈ B) : r (f x) = x := by
    obtain ⟨d,h⟩ := Finset.mem_filter.mp hx
    exact fr x (Finset.mem_filter.mp d).1 h
  have card : (A \ B).card = 1 := by
    have g := congrArg Finset.card eq
    rw [Finset.card_image_of_injOn (fun x hx y hy e =>
      (left x hx).symm.trans ((congrArg r e).trans (left y hy))),Finset.card_erase_of_mem ah] at g
    rw [Finset.card_sdiff_of_subset (show B ⊆ A from Finset.filter_subset _ _)]
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨_,ah⟩)
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp card
  have mem (x) : (x ∈ D ∧ T x) ∧ f x ∉ D ↔ x = z := by
    have h : x ∈ A \ B ↔ x = z := by rw [hz]; exact Finset.mem_singleton
    simp [B,A] at h
    tauto
  obtain ⟨⟨zd,tz⟩,fz⟩ := (mem z).mpr rfl
  refine ⟨T,z,fs,rs,?_,zd,fz,?_⟩
  · intro y _ h
    exact ⟨fun ty => (prev y ty).resolve_right (fun k => h k.1),fun e => e.symm ▸ ta⟩
  · intro y hy h
    exact ⟨fun ty => (mem y).mp ⟨⟨hy,ty⟩,h⟩,fun e => e.symm ▸ tz⟩
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {m b g : MapV n}
structure Trio (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m b g : MapV n) : Prop where
  l : Loc G D m
  r : Loc G D b
  s : Loc G D g
  ab : Apart D m b
  ag : Apart D m g
  bg : Apart D b g
  all : ∀ x ∈ D, ∀ y, G.Adj x y → m x = y ∨ b x = y ∨ g x = y
lemma Trio.symm (h : Trio G D m b g) : Trio G D m g b :=
  ⟨h.l,h.s,h.r,h.ag,h.ab,fun x hx => (h.bg x hx).symm,
    fun x hx y a => (h.all x hx y a).imp_right Or.symm⟩
lemma Trio.next (h : Trio G D m b g) : Trio G D b m g :=
  ⟨h.r,h.l,h.s,fun x hx => (h.ab x hx).symm,h.bg,h.ag,
    fun x hx y a => by have := h.all x hx y a; tauto⟩
lemma Trio.closed (h : Trio G D m b g) {T} (s : Shut D b T) (t : Shut D g T) :
    ClosedAt G D m T := by
  intro x hx y hy a n
  rcases (h.all x hx y a).resolve_left n with rfl|rfl
  · exact s x hx hy
  · exact t x hx hy
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {m b g : MapV n}
def Good (G : SimpleGraph (Fin n)) :=
  ∀ F : SimpleGraph (Fin n), F ≤ G → (∀ v, (F.neighborSet v).ncard = 2) → F.Connected
structure Whole (G : SimpleGraph (Fin n)) (f : MapV n) : Prop where
  adj : ∀ x, G.Adj x (f x)
  rev : ∀ x, f (f x) = x
lemma Whole.residual (h : Whole G m) (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    ∃ F : SimpleGraph (Fin n),
      (∀ x y, F.Adj x y ↔ G.Adj x y ∧ m x ≠ y) ∧
      ∀ x, (F.neighborSet x).ncard = 2 := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ m x ≠ y
      symm := ⟨fun x y a => ⟨a.1.symm,fun eq => a.2 (by rw [← eq,h.rev])⟩⟩
      loopless := ⟨fun _ a => a.1.ne rfl⟩ }
  refine ⟨F,fun _ _ => Iff.rfl,?_⟩
  intro x
  have eq : F.neighborSet x = G.neighborSet x \ {m x} := by
    ext y
    exact and_congr_right fun _ => ne_comm
  rw [eq,Set.ncard_sdiff_singleton_of_mem (show m x ∈ G.neighborSet x from h.adj x),reg]
lemma Whole.constant (h : Whole G m) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ok : Good G) {T : Fin n → Prop}
    (cl : ∀ x y, G.Adj x y → m x ≠ y → (T x ↔ T y)) (a b) : T a ↔ T b := by
  obtain ⟨F,eq,d⟩ := h.residual reg
  have co := ok F (fun _ _ z => ((eq _ _).mp z).1) d
  obtain ⟨p⟩ := co a b
  induction p with
  | nil => exact Iff.rfl
  | cons e _ ih =>
    obtain ⟨h,n⟩ := (eq _ _).mp e
    exact (cl _ _ h n).trans ih
lemma pick (c : G.Coloring (Fin 2)) {F : SimpleGraph (Fin n)}
    (sub : F ≤ G) (reg : ∀ x, (F.neighborSet x).ncard = 2) :
    ∃ b g : MapV n, Whole F b ∧ Whole F g ∧ ∀ x, ∀ y, F.Adj x y → b x = y ∨ g x = y := by
  obtain ⟨s,t,bs⟩ := (show G.IsBipartite from ⟨c⟩).exists_isBipartiteWith
  have bf : F.IsBipartiteWith s t := ⟨bs.disjoint,fun _ _ e => bs.mem_of_adj (sub e)⟩
  obtain ⟨M,hm⟩ := exists_perfectMatching_of_regular_bipartite bf (by decide : 1 ≤ 2) reg
  have del := delete_matching_regular M hm reg
  let R : SimpleGraph (Fin n) :=
    { Adj := fun x y => F.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun k => h.2 k.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have rb : R.IsBipartiteWith s t := ⟨bf.disjoint,fun _ _ e => bf.mem_of_adj e.1⟩
  have rg : ∀ x, (R.neighborSet x).ncard = 1 := del.2.1
  obtain ⟨N,hn⟩ := exists_perfectMatching_of_regular_bipartite rb (by decide : 1 ≤ 1) rg
  rw [Subgraph.isPerfectMatching_iff] at hm hn
  let b := fun x => (hm x).choose
  let g := fun x => (hn x).choose
  have ba (x) : M.Adj x (b x) := (hm x).choose_spec.1
  have ga (x) : N.Adj x (g x) := (hn x).choose_spec.1
  refine ⟨b,g,⟨fun x => M.adj_sub (ba x),fun x => (hm _).unique (ba _) (ba x).symm⟩,
    ⟨fun x => (N.adj_sub (ga x)).1,fun x => (hn _).unique (ga _) (ga x).symm⟩,?_⟩
  intro x y e
  by_cases a : M.Adj x y
  · exact Or.inl ((hm x).unique (ba x) a)
  exact Or.inr ((Set.ncard_le_one (Set.toFinite _)).mp (rg x).le _ (N.adj_sub (ga x)) y ⟨e,a⟩)
lemma Whole.trio (h : Whole G m) (c : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset (Fin n))
    {l : MapV n} (agree : ∀ x ∈ D, m x = l x) :
    ∃ b g, Trio G D l b g := by
  obtain ⟨F,eq,d⟩ := h.residual reg
  have sub : F ≤ G := fun _ _ z => ((eq _ _).mp z).1
  obtain ⟨b,g,hb,hg,all⟩ := pick c sub d
  have dis (x) : b x ≠ g x := by
    intro e
    have le : F.neighborSet x ⊆ {g x} := by
      intro y a
      rcases all x y a with z|z
      · exact z.symm.trans e
      · exact z.symm
    have := Set.ncard_le_ncard le
    rw [d,Set.ncard_singleton] at this
    omega
  refine ⟨b,g,⟨fun x hx => by rw [← agree x hx];exact h.adj x,?_⟩,
    ⟨fun x _ => sub (hb.adj x),fun x _ _ => hb.rev x⟩,
    ⟨fun x _ => sub (hg.adj x),fun x _ _ => hg.rev x⟩,?_,?_,fun x _ => dis x,?_⟩
  · intro x hx y
    rw [← agree _ y,← agree _ hx,h.rev]
  · intro x hx; rw [← agree _ hx];exact ((eq _ _).mp (hb.adj x)).2
  · intro x hx; rw [← agree _ hx];exact ((eq _ _).mp (hg.adj x)).2
  · intro x hx y e
    rw [← agree _ hx]
    by_cases v : m x = y
    · exact Or.inl v
    exact Or.inr (all x y ((eq _ _).mpr ⟨e,v⟩))
end Hexagon

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n m : ℕ} {G : SimpleGraph (Fin n)}
def Round (G : SimpleGraph (Fin n)) (m : ℕ) :=
  3 ≤ m ∧ ∃ f : Fin m ↪ Fin n, ∀ i j, (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) →
    G.Adj (f i) (f j)
lemma shortest (hn : 30 ≤ n) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) :
    ∃ m, Round G m ∧ ∀ t, Round G t → m ≤ t := by
  have notTree : ¬ G.IsAcyclic := by
    intro ac
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨F,sub,d⟩ := tf.1
    have tree : G.IsTree := ⟨(tf.2 F sub d).mono sub, ac⟩
    obtain ⟨x,hx⟩ := tree.exists_vert_degree_one_of_nontrivial
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree,reg] at hx
    contradiction
  have ex : ∃ t, Round G t := by
    obtain ⟨a,w,h,eq⟩ := exists_girth_eq_length.mpr notTree
    have lo := three_le_girth notTree
    refine ⟨w.length,by omega,⟨fun i => w.getVert i.val,?_⟩,?_⟩
    · intro i j e
      exact Fin.ext (h.getVert_injOn' (show i.val ≤ w.length - 1 by omega)
        (show j.val ≤ w.length - 1 by omega) e)
    · intro i j ij
      change G.Adj (w.getVert i.val) (w.getVert j.val)
      have e := w.adj_getVert_succ i.isLt
      rcases ij with ij | ⟨u,v⟩
      · rwa [ij] at e
      · rw [u,w.getVert_length] at e
        simpa [v] using e
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ => Nat.find_min' ex⟩
lemma one_val [NeZero m] (lo : 3 ≤ m) : (1 : Fin m).val = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt (by omega)
lemma next [NeZero m] (lo : 3 ≤ m) (i : Fin m) :
    i.val + 1 = (i+1).val ∨ i.val + 1 = m ∧ (i+1).val = 0 := by
  rw [Fin.val_add,one_val lo]
  by_cases h : i.val + 1 < m
  · simp [Nat.mod_eq_of_lt h]
  · have eq : i.val + 1 = m := by omega
    simp [eq]
variable [NeZero m] {f : Fin m ↪ Fin n}
lemma close (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, Round G t → m ≤ t) (u : Fin m) (l : ℕ) (hl : 1 ≤ l) (le : l < m)
    (z : Fin n) (start : G.Adj z (f u)) (stop : G.Adj (f (u + ⟨l,le⟩)) z)
    (fresh : ∀ i : Fin m, i.val ≤ l → f (u+i) ≠ z) : m ≤ l + 2 := by
  let g (i : Fin (l+2)) := if hi : i.val ≤ l then f (u+⟨i.val,by omega⟩) else z
  apply minim
  refine ⟨by omega,⟨g,?_⟩,?_⟩
  · intro i j e
    unfold g at e
    split at e <;> split at e
    · exact Fin.ext (congrArg (@Fin.val m) (add_left_cancel (f.injective e)))
    · exact (fresh _ (by assumption) e).elim
    · exact (fresh _ (by assumption) e.symm).elim
    · exact Fin.ext (by omega)
  · intro i j h
    change G.Adj (g i) (g j)
    unfold g
    split <;> split
    · have eq : (⟨j.val,by omega⟩ : Fin m) = (⟨i.val,by omega⟩ : Fin m) + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt' (by simp; omega)]
        simp; omega
      rw [eq,← add_assoc]
      exact cyc _
    · have eq : i.val = l := by omega
      simpa only [eq] using stop
    · have eq : j.val = 0 := by omega
      rw [show (⟨j.val, by omega⟩ : Fin m) = 0 from Fin.ext eq,add_zero]; exact start
    · omega
omit [NeZero m] in
lemma gaps (i j : Fin m) (ne : i ≠ j) : (j-i).val + (i-j).val = m := by
  have work (a b : Fin m) (h : a.val < b.val) : (b-a).val + (a-b).val = m := by
    rw [Fin.sub_val_of_le (show a ≤ b from h.le),Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases lt_or_gt_of_ne ne with h|h
  · exact work i j h
  · rw [add_comm]; exact work j i h
lemma chord (lo : 3 ≤ m) (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, Round G t → m ≤ t) (i j : Fin m) (e : G.Adj (f i) (f j)) :
    f j = f (i+1) ∨ f j = f (i-1) := by
  have ne : i ≠ j := fun eq => e.ne (congrArg f eq)
  have hz : (j-i).val ≠ 0 := fun h => ne (sub_eq_zero.mp (Fin.ext h)).symm
  have val := one_val lo
  by_cases h : (j-i).val = 1
  · exact Or.inl (congrArg f ((sub_eq_iff_eq_add').mp (Fin.ext (h.trans val.symm))))
  have le : (j-i).val-1 < m := by omega
  have eq : i + (⟨(j-i).val-1,le⟩ : Fin m) + 1 = j := by
    rw [add_assoc,show (⟨(j-i).val-1,le⟩ : Fin m) + 1 = j-i by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (by simp; omega)]
      simp; omega,add_sub_cancel]
  have low := close cyc minim i _ (by omega) le (f j) e.symm
    (by simpa only [eq] using cyc (i + ⟨(j-i).val-1,le⟩)) (by
      intro r hr same
      have er : j-i = r := sub_eq_iff_eq_add'.mpr (f.injective same).symm
      have := congrArg Fin.val er
      omega)
  have := gaps i j ne
  have p : i-j ≠ 0 := sub_ne_zero.mpr ne
  have nz : (i-j).val ≠ 0 := fun a => p (Fin.ext a)
  have g : i-j = 1 := Fin.ext (by omega)
  exact Or.inr (congrArg f ((eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp g).symm)))
lemma spokes (lo : 5 ≤ m) (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, Round G t → m ≤ t) (i j : Fin m) {z : Fin n}
    (outside : ∀ r, f r ≠ z) (e : G.Adj z (f i)) (g : G.Adj z (f j)) : i = j := by
  by_contra ne
  have aux (a b : Fin m) (na : a ≠ b) (p : G.Adj z (f a)) (q : G.Adj z (f b)) :
      m ≤ (b-a).val+2 := by
    have hz : (b-a).val ≠ 0 := fun h => na (sub_eq_zero.mp (Fin.ext h)).symm
    exact close cyc minim a _ (by omega) (b-a).isLt z p (by simpa using q.symm)
      (fun r _ => outside _)
  have := aux i j ne e g
  have := aux j i (Ne.symm ne) g e
  have := gaps i j ne
  omega
lemma clean {S : Finset (Fin n)} (lo : 5 ≤ m) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (cyc : ∀ i, G.Adj (f i) (f (i+1))) (minim : ∀ t, Round G t → m ≤ t)
    (hs : S = Finset.univ.image f) :
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    (∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) := by
  have mem (i : Fin m) : f i ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  have out (x) (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard = 1 := by
    rw [hs] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have pair : G.neighborSet (f i) ∩ (S : Set (Fin n)) = {f (i+1),f (i-1)} := by
      ext y
      constructor
      · rintro ⟨e,hy⟩
        change y ∈ S at hy
        rw [hs] at hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        exact chord (by omega) cyc minim i j e
      · rintro (rfl | h)
        · exact ⟨cyc i,mem _⟩
        obtain rfl : y = f (i-1) := h
        exact ⟨by simpa using (cyc (i-1)).symm,mem _⟩
    have ne : ∀ i : Fin m, i+1 ≠ i-1 := by
      intro i e
      have u : i+1+1 = i := eq_sub_iff_add_eq.mp e
      have t : (1 : Fin m)+1 = 0 := by
        rw [add_assoc] at u
        exact add_left_cancel (u.trans (add_zero _).symm)
      have v := congrArg Fin.val t
      rw [Fin.val_add_one_of_lt' (by have := one_val (m := m) (by omega); omega),
        one_val (by omega),Fin.val_zero] at v
      omega
    have p := parts G S (f i)
    rw [pair, Set.ncard_pair (f.injective.ne (ne i)), reg] at p
    omega
  refine ⟨out,?_⟩
  intro x y z e g ey ez
  by_cases hx : x ∈ S
  · exact (Set.ncard_le_one (Set.toFinite _)).mp (out x hx).le
      y ⟨e,fun hy => ey (iff_of_true hx hy)⟩ z ⟨g,fun hz => ez (iff_of_true hx hz)⟩
  have hy : y ∈ S := Classical.byContradiction fun h => ey (iff_of_false hx h)
  have hz : z ∈ S := Classical.byContradiction fun h => ez (iff_of_false hx h)
  rw [hs] at hy hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  have eq := spokes lo cyc minim i j (z := x) (fun r eq => hx (eq ▸ mem r)) e g
  exact congrArg f eq
end Force

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
lemma exterior_count (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    :
    2 * (Sᶜ.filter (fun z => c z = i)).card + S.card = n ∧
    2 * (Sᶜ.filter (fun z => c z = i ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)).card + 2 * S.card = n := by
  let T := Sᶜ
  let A := T.filter fun z => c z = i
  let B := T.filter fun z => ¬ c z = i
  let d := fun x => (G.neighborSet x \ (T : Set (Fin n))).ncard
  have ha := partition_count reg T A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg T B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by have := c.valid e; omega
    simp [A,eq])
  rw [swap] at hb
  have tot : (∑ x ∈ A, d x) + (∑ x ∈ B, d x) = S.card := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold d T
    rw [flip_cut,Finset.sum_congr rfl out]
    simp
  have balance (P : Finset (Fin n)) (k : ℕ)
      (const : ∀ x ∈ P, (G.neighborSet x \ (P : Set (Fin n))).ncard = k)
      (small : k < 3) : 2 * (P.filter (fun z => c z = i)).card = P.card := by
    let A := P.filter fun z => c z = i
    let B := P.filter fun z => ¬ c z = i
    have ha := partition_count reg P A B (by
      intro x hx y e
      have eq : c x = i := (Finset.mem_filter.mp hx).2
      have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
      simp [B,ne])
    have hb := partition_count reg P B A (by
      intro x hx y e
      have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
      have eq : c y = i := by
        have := c.valid e
        omega
      simp [A,eq])
    rw [swap] at hb
    have cons (Q : Finset (Fin n)) (h : Q ⊆ P) :
        (∑ x ∈ Q, (G.neighborSet x \ (P : Set (Fin n))).ncard) = Q.card * k := by
      rw [Finset.sum_congr rfl (fun x hx => const x (h hx))]
      simp
    rw [cons _ (Finset.filter_subset _ P)] at ha hb
    have split : A.card + B.card = P.card := Finset.card_filter_add_card_filter_not ..
    unfold A B at ha hb split
    interval_cases k <;> omega
  have inside := balance S 1 out (by decide)
  have both := balance Finset.univ 0 (fun x _ => by simp) (by decide)
  have together : (S.filter (fun z => c z = i)).card + A.card =
      (Finset.univ.filter (fun z => c z = i)).card := by
    unfold A T
    rw [← Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_right),
      ← Finset.filter_union,Finset.union_compl]
  rw [Finset.card_univ,Fintype.card_fin] at both
  have ct : A.card + B.card + S.card = n := by
    rw [Finset.card_filter_add_card_filter_not,Finset.card_compl,Fintype.card_fin]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let free := fun x => ∀ y, G.Adj x y → y ∈ T
  have part := Finset.card_filter_add_card_filter_not (s := A) free
  have eq : (A.filter (fun x => ¬free x)).card = ∑ x ∈ A, d x := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have xt : x ∈ T := (Finset.mem_filter.mp hx).1
    split
    next h =>
      have atMost : d x ≤ 1 := by
        refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
        rintro a ⟨xa,na⟩ b ⟨xb,nb⟩
        exact indep xa xb (fun e => na (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
          (fun e => nb (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
      unfold free at h
      push Not at h
      obtain ⟨w,e,hw⟩ := h
      exact Nat.le_antisymm (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨e,hw⟩)) atMost
    next h =>
      have sub : G.neighborSet x ⊆ (T : Set (Fin n)) := not_not.mp h
      unfold d
      rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  change 2 * A.card + S.card = n ∧ 2 * (T.filter (fun z => c z = i ∧ free z)).card + 2 * S.card = n
  rw [← Finset.filter_filter]
  change 2 * A.card + S.card = n ∧ 2 * (A.filter free).card + 2 * S.card = n
  unfold d at *
  omega
end Force

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n : ℕ} {S X Z : Finset (Fin n)} {G : SimpleGraph (Fin n)}
def Away (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i : Fin 2)
    (S X : Finset (Fin n)) :=
  ∀ x ∈ X, x ∈ Sᶜ ∧ c x = i ∧ ∀ y, G.Adj x y → y ∈ Sᶜ
def Blocked (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (S : Finset (Fin n)) :=
  ∃ (i j : Fin 2) (X Z : Finset (Fin n)), i ≠ j ∧
    Away G c i S X ∧ Away G c j S Z ∧ X.Nonempty ∧ Z.Nonempty ∧
    (∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) ∧ n < 2 * (S.card + X.card + Z.card)
lemma blocked (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) (lo : 3 ≤ S.card)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) : Blocked G c S := by
  have counts (i) := exterior_count c i reg out indep
  have := (counts 0).2
  by_contra no
  apply no_extension reg tf (S := S) (by omega) (by omega)
  refine extend_cut ⟨c⟩ c indep ?_
  rintro T (rfl | rfl) i X Y one sub free keep
  · by_cases h : X.Nonempty
    · obtain ⟨x,hx⟩ := h
      have inc : G.neighborSet x ⊆ (T : Set (Fin n)) := fun y e => free x hx y e
      have p := out x (sub hx)
      rw [Set.sdiff_eq_empty.mpr inc,Set.ncard_empty] at p
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · by_contra! fail
    obtain ⟨j,hj⟩ := exists_ne i
    let R := fun k => Sᶜ.filter (fun z => c z = k ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)
    have bal (k) : 2 * (R k).card + 2 * S.card = n := (counts k).2
    have xi : X ⊆ R i := fun x hx => Finset.mem_filter.mpr ⟨sub hx,one x hx,free x hx⟩
    let Z := R j \ Y
    have low : (R j).card ≤ Z.card + Y.card := by
      have inc : R j ⊆ Z ∪ Y := by
        intro z hz
        by_cases h : z ∈ Y
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩)
      exact (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have high := Finset.card_le_card xi
    have := bal i
    have := bal j
    have prop (z) (hz : z ∈ Z) := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
    have rest (z) (hz : z ∈ Z) : ∀ w, G.Adj z w → w ∈ Sᶜ := (prop z hz).2.2
    have anti (x) (hx : x ∈ X) (z) (hz : z ∈ Z) : ¬ G.Adj x z :=
      fun e => (Finset.mem_sdiff.mp hz).2 (keep x hx z e (rest z hz))
    apply no
    exact ⟨i,j,X,Z,hj.symm,fun x hx => ⟨sub hx,one x hx,free x hx⟩,prop,
      Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),anti,by omega⟩
lemma surround (c : G.Coloring (Fin 2)) {i j : Fin 2}
    (ij : i ≠ j) (one : Away G c i S X) (other : Away G c j S Z)
    (anti : ∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) :
    ∃ Y : Finset (Fin n), Y.card + Z.card = (Sᶜ.filter fun v => c v = j).card ∧
      (∀ y ∈ Y, y ∈ Sᶜ ∧ c y = j ∧ y ∉ Z) ∧
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) := by
  let T := Sᶜ.filter fun v => c v = j
  have sub : Z ⊆ T := fun z hz => Finset.mem_filter.mpr ⟨(other z hz).1,(other z hz).2.1⟩
  refine ⟨T \ Z, Finset.card_sdiff_add_card_eq_card sub,?_,?_⟩
  · intro y hy
    obtain ⟨m,e⟩ := Finset.mem_sdiff.mp hy
    exact ⟨(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2,e⟩
  · intro x hx y e
    have := c.valid e
    have := (one x hx).2.1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨(one x hx).2.2 y e,by omega⟩,fun h => anti x hx y h e⟩
end Force

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n : ℕ} {S X Z : Finset (Fin n)} {G : SimpleGraph (Fin n)}
variable {c : G.Coloring (Fin 2)} {i j : Fin 2}
noncomputable def Room (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i : Fin 2)
    (S : Finset (Fin n)) : Finset (Fin n) :=
  Sᶜ.filter fun v => c v = i ∧ ∀ w, G.Adj v w → w ∈ Sᶜ
lemma room_iff : Away G c i S X ↔ X ⊆ Room G c i S :=
  ⟨fun h x hx => Finset.mem_filter.mpr (h x hx),
   fun h _ hx => Finset.mem_filter.mp (h hx)⟩
def FreePair (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S X Z : Finset (Fin n)) :=
  Away G c i S X ∧ Away G c j S Z ∧ ∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z
def Optimal (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S X Z : Finset (Fin n)) :=
  ∀ A B, FreePair G c i j S A B → A.card + B.card ≤ X.card + Z.card
def First (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S X Z : Finset (Fin n)) :=
  ∀ A B, FreePair G c i j S A B → A.card + B.card = X.card + Z.card → X.card ≤ A.card
lemma improve (h : Blocked G c S)
    (counts : ∀ a, 2 * (Room G c a S).card + 2 * S.card = n) :
    ∃ (i j : Fin 2) (X Z : Finset (Fin n)), i ≠ j ∧
      Away G c i S X ∧ Away G c j S Z ∧ X.Nonempty ∧ Z.Nonempty ∧
      (∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) ∧ n < 2 * (S.card + X.card + Z.card) ∧
      Optimal G c i j S X Z ∧ First G c i j S X Z := by
  obtain ⟨a,b,U,V,ab,u,v,_,_,anti,ge⟩ := h
  let choices := Finset.univ.filter (fun t : Finset (Fin n) × Finset (Fin n) =>
    FreePair G c a b S t.1 t.2)
  have incl (A B) (ok : FreePair G c a b S A B) : (A,B) ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩
  let score := fun t : Finset (Fin n) × Finset (Fin n) => t.1.card + t.2.card
  obtain ⟨p,hp,best⟩ := choices.exists_max_image score ⟨_,incl U V ⟨u,v,anti⟩⟩
  let ties := choices.filter (fun x => score x = score p)
  obtain ⟨⟨X,Z⟩,hz,fst⟩ := ties.exists_min_image (fun x => x.1.card)
    ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hz
  obtain ⟨hx,hz,sep⟩ := (Finset.mem_filter.mp mem).2
  have large := (best _ (incl U V ⟨u,v,anti⟩)).trans_eq eq.symm
  change U.card + V.card ≤ X.card + Z.card at large
  have xa := Finset.card_le_card (room_iff.mp hx)
  have zb := Finset.card_le_card (room_iff.mp hz)
  have := counts a
  have := counts b
  change X.card ≤ _ at xa
  change Z.card ≤ _ at zb
  refine ⟨a,b,X,Z,ab,hx,hz,Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),
    sep,by omega,fun A B ok => (best _ (incl A B ok)).trans_eq eq.symm,?_⟩
  intro A B ok he
  exact fst (A,B) (Finset.mem_filter.mpr ⟨incl A B ok,he.trans eq⟩)
noncomputable def Near (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (j : Fin 2)
    (S A : Finset (Fin n)) : Finset (Fin n) :=
  (Room G c j S).filter fun z => ∃ a ∈ A, G.Adj a z
lemma marginal (hx : Away G c i S X) (opt : Optimal G c i j S X Z)
    {A : Finset (Fin n)} (ax : A ⊆ X) :
    A.card + (Room G c j S).card ≤ (Near G c j S A).card + X.card + Z.card ∧
    (First G c i j S X Z → A ≠ X →
      A.card + (Room G c j S).card < (Near G c j S A).card + X.card + Z.card) := by
  let B := Room G c j S \ Near G c j S A
  have ok : FreePair G c i j S A B := by
    refine ⟨fun x h => hx x (ax h),room_iff.mpr Finset.sdiff_subset,?_⟩
    intro x h z hz g
    obtain ⟨m,o⟩ := Finset.mem_sdiff.mp hz
    exact o (Finset.mem_filter.mpr ⟨m,x,h,g⟩)
  have b : B.card + (Near G c j S A).card = (Room G c j S).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have := opt A B ok
  refine ⟨by omega,?_⟩
  intro first ne
  by_contra! h
  exact ne (Finset.eq_of_subset_of_card_le ax (first A B ok (by omega)))
end Force

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n : ℕ} {S X Z : Finset (Fin n)} {G : SimpleGraph (Fin n)}
variable {c : G.Coloring (Fin 2)} {i j : Fin 2}
theorem pivotAt (_hx : Away G c i S X) (hz : Away G c j S Z)
    (anti : ∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z)
    (loss : X.card + Z.card = (Room G c j S).card + 1)
    {x : Fin n} (mem : x ∈ X)
    (test : ∀ A ⊆ X, x ∉ A → A.card ≤ (Near G c j S A).card) :
    ∃ f : ↥(X.erase x) ≃ ↥(Room G c j S \ Z : Finset (Fin n)),
      ∀ a, G.Adj a.val (f a).val := by
  let L := X.erase x
  let R := Room G c j S \ Z
  have eq : L.card = R.card := by
    have := Finset.card_sdiff_add_card_eq_card (room_iff.mp hz)
    unfold L R
    rw [Finset.card_erase_of_mem mem]
    omega
  let edge (a : L) (b : R) := G.Adj a.val b.val
  have hall (U : Finset L) : U.card ≤ (Finset.univ.filter fun b : R => ∃ a ∈ U, edge a b).card := by
    let A := U.image (fun a => a.val)
    let T := Finset.univ.filter fun b : R => ∃ a ∈ U, edge a b
    have sub : A ⊆ L := by
      intro a h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact z.property
    have sx : A ⊆ X := sub.trans (Finset.erase_subset _ _)
    have low := test A sx fun h => Finset.notMem_erase x X (sub h)
    have nn : Near G c j S A ⊆ T.image (fun b => b.val) := by
      intro z h
      obtain ⟨r,a,ma,az⟩ := Finset.mem_filter.mp h
      have zr : z ∈ R := Finset.mem_sdiff.mpr ⟨r,fun zt => anti a (sx ma) z zt az⟩
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ma
      exact Finset.mem_image.mpr ⟨⟨z,zr⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,u,hu,az⟩,rfl⟩
    have bound : (Near G c j S A).card ≤ T.card :=
      (Finset.card_le_card nn).trans Finset.card_image_le
    have ca : A.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    change U.card ≤ T.card
    omega
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,eq]⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩
end Force

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n : ℕ} {S X Y Z W : Finset (Fin n)} {G : SimpleGraph (Fin n)}
noncomputable def cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard
structure Shore (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2))
    (i j : Fin 2) (S X Y : Finset (Fin n)) (d : ℕ) : Prop where
  away : Away G c i S X
  non : X.Nonempty
  other : ∀ y ∈ Y, y ∈ Sᶜ ∧ c y = j
  all : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y
  card : Y.card = X.card + d
  edges : cut G (X ∪ Y) = 3*d
def Division (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (S : Finset (Fin n)) :=
  ∃ (i j : Fin 2) (X Y Z W : Finset (Fin n)) (d : ℕ), i ≠ j ∧
    Shore G c i j S X Y d ∧ Shore G c j i S Z W d ∧
    Disjoint (X ∪ Y) (Z ∪ W) ∧ (X ∪ Y) ∪ (Z ∪ W) = Sᶜ ∧
    2 ≤ d ∧ 2*d < S.card ∧ S.card ≤ 6*d ∧
    n = S.card + 2*(X.card + Z.card + d) ∧
    Optimal G c i j S X Z ∧ First G c i j S X Z
lemma count_edges (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (one : ∀ x ∈ X, c x = i) (other : ∀ y ∈ Y, c y ≠ i)
    (all : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) :
    cut G (X ∪ Y) + 3*X.card = 3*Y.card := by
  have dj := Finset.disjoint_left.mpr
    (show ∀ ⦃x⦄, x ∈ X → x ∈ Y → False from fun x h k => other x k (one x h))
  have a := partition_count reg (X ∪ Y) X Y (by
    intro x hx y e
    exact iff_of_true (Finset.mem_union_right _ (all x hx y e)) (all x hx y e))
  have b := partition_count reg (X ∪ Y) Y X (by
    intro x hx y e
    have ne : y ∉ Y := by
      intro hy
      have := other x hx
      have := other y hy
      have := c.valid e
      omega
    simp [ne])
  rw [swap] at b
  have z : (∑ x ∈ X, (G.neighborSet x \ (↑(X ∪ Y) : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h : G.neighborSet x ⊆ (↑(X ∪ Y) : Set (Fin n)) :=
      fun y e => Finset.mem_union_right _ (all x hx y e)
    rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]
  unfold cut
  rw [Finset.sum_union dj]
  omega
lemma sum_cuts (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) (dj : Disjoint X Y) :
    cut G (X ∪ Y) ≤ cut G X + cut G Y := by
  unfold cut
  rw [Finset.sum_union dj]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun _ _ => Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))
  · exact Finset.sum_le_sum fun _ _ => Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right))
lemma divide (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) (lo : 3 ≤ S.card)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) : Division G c S := by
  obtain ⟨i,j,X,Z,ij,hx,hz,nx,nz,anti,lt,opt,first⟩ := improve (blocked c reg tf lo out indep)
    (fun a => (exterior_count c a reg out indep).2)
  obtain ⟨Y,ys,hy,xy⟩ := surround c ij hx hz anti
  obtain ⟨W,ws,hw,zw⟩ := surround c ij.symm hz hx (fun z k x h e => anti x h z k e.symm)
  have xc (x) (h : x ∈ X) := (hx x h).2.1
  have zc (z) (h : z ∈ Z) := (hz z h).2.1
  have yc (y) (h : y ∈ Y) : c y ≠ i := fun e => ij (e.symm.trans (hy y h).2.1)
  have wc (w) (h : w ∈ W) : c w ≠ j := fun e => ij ((hw w h).2.1.symm.trans e)
  have off : X ∪ Y ⊆ Sᶜ := Finset.union_subset
    (fun x h => (hx _ h).1) (fun y h => (hy _ h).1)
  have sp := Finset.card_le_card off
  rw [Finset.card_compl,Fintype.card_fin] at sp
  have size := Finset.card_le_univ S
  rw [Fintype.card_fin] at size
  have low := gain c i reg big xc yc xy nx (by omega)
  have bi := (exterior_count c i reg out indep).1
  have bj := (exterior_count c j reg out indep).1
  have lx := count_edges c i reg xc yc xy
  have lz := count_edges c j reg zc wc zw
  have dj : Disjoint (X ∪ Y) (Z ∪ W) := by
    refine Finset.disjoint_left.mpr ?_
    intro v h k
    rcases Finset.mem_union.mp h with a|a <;> rcases Finset.mem_union.mp k with b|b
    · exact ij ((xc v a).symm.trans (zc v b))
    · exact (hw v b).2.2 a
    · exact (hy v a).2.2 b
    · exact wc v b (hy v a).2.1
  have eq : X ∪ Y ∪ (Z ∪ W) = Sᶜ := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset off (Finset.union_subset
      (fun z h => (hz _ h).1) (fun w h => (hw _ h).1)))
    rw [Finset.card_union_of_disjoint dj,
      Finset.card_union_of_disjoint (show Disjoint X Y from
        Finset.disjoint_left.mpr fun _ a b => yc _ b (xc _ a)),
      Finset.card_union_of_disjoint (show Disjoint Z W from
        Finset.disjoint_left.mpr fun _ a b => wc _ b (zc _ a)),
      Finset.card_compl,Fintype.card_fin]
    omega
  have le := sum_cuts G _ _ dj
  rw [eq,show cut G Sᶜ = S.card from by
    unfold cut
    rw [flip_cut,Finset.sum_congr rfl out]
    simp] at le
  refine ⟨i,j,X,Y,Z,W,Y.card-X.card,ij,⟨hx,nx,fun y h => ⟨(hy y h).1,(hy y h).2.1⟩,
    xy,by omega,by omega⟩,⟨hz,nz,fun w h => ⟨(hw w h).1,(hw w h).2.1⟩,
    zw,by omega,by omega⟩,dj,eq,by omega,by omega,by omega,by omega,opt,first⟩
end Force

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)}
def Enough (G : SimpleGraph (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
    4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard
def Hex (G : SimpleGraph (Fin n)) :=
  ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i+1))
def ShortestSplit (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) :=
  ∃ (m : ℕ) (_ : NeZero m) (f : Fin m ↪ Fin n),
    8 ≤ m ∧ Even m ∧ (∀ t, Round G t → m ≤ t) ∧
    (∀ i, G.Adj (f i) (f (i+1))) ∧ Division G c (Finset.univ.image f)
theorem split_of_no_hex (hn : 30 ≤ n) (cong : n % 4 = 2) (c : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : Enough G) (no : ¬ Hex G) : ShortestSplit G c := by
  obtain ⟨m,⟨lo,f,cyc⟩,minimal⟩ := shortest hn reg tf
  have nz : NeZero m := ⟨by omega⟩
  have edges (i) := cyc i (i+1) (next lo i)
  have size : 5 ≤ m := by
    by_contra! h
    interval_cases m
    · have h₀ : c (f 0) ≠ c (f 1) := c.valid (edges 0)
      have h₁ : c (f 1) ≠ c (f 2) := c.valid (edges 1)
      have h₂ : c (f 2) ≠ c (f 0) := c.valid (edges 2)
      omega
    · have a : G.Adj (f 0) (f 1) := edges 0
      have b : G.Adj (f 2) (f 1) := (edges 1).symm
      have d : G.Adj (f 0) (f 3) := (edges 3).symm
      have e : G.Adj (f 2) (f 3) := edges 2
      exact f.injective.ne (by omega : (1 : Fin 4) ≠ 3)
        ((Set.ncard_le_one (Set.toFinite _)).mp
          (sq _ _ (f.injective.ne (by omega : (0 : Fin 4) ≠ 2))) _ ⟨a,b⟩ _ ⟨d,e⟩)
  let S := Finset.univ.image f
  have card : S.card = m := by
    unfold S
    rw [Finset.card_image_of_injective _ f.injective]
    simp
  obtain ⟨out,ind⟩ := clean size reg edges minimal (S := S) rfl
  have bal := (exterior_count c 0 reg out ind).1
  have ne : m ≠ 6 := by
    rintro rfl
    exact no ⟨f,edges⟩
  refine ⟨m,nz,f,by omega,?_,minimal,edges,divide c reg tf (S := S) (by omega) big out ind⟩
  exact ⟨m/2,by omega⟩
end Force

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}
variable {a : MapV n} {F : Finset (Fin n)} {t u v : Fin n} {i : Fin 2}
lemma balance (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (S : Finset (Fin n)) :
    let A := S.filter fun z => c z = i
    let B := S.filter fun z => ¬ c z = i
    (∑ x ∈ A, (G.neighborSet x \ (S : Set (Fin n))).ncard) + 3*B.card =
    (∑ x ∈ B, (G.neighborSet x \ (S : Set (Fin n))).ncard) + 3*A.card := by
  let A := S.filter fun z => c z = i
  let B := S.filter fun z => ¬ c z = i
  have ha := partition_count reg S A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg S B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by
      have := c.valid e
      omega
    simp [A,eq])
  rw [swap] at hb
  change (∑ x ∈ A, _) + 3*B.card = (∑ x ∈ B, _) + 3*A.card
  omega
lemma extend_two (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (big : Hexagon.Enough G)
    {p q r s : Fin n} (hp : c p = i) (hq : c q = i)
    (pr : G.Adj p r) (qs : G.Adj q s) (pq : p ≠ q) (rs : r ≠ s) :
    ∃ m, Whole G m ∧ m p = r ∧ m q = s := by
  let A := Finset.univ.filter fun z => c z = i
  let B := Finset.univ.filter fun z => ¬ c z = i
  let X := A \ {p,q}
  let D := B \ {r,s}
  have eq : A.card = B.card := by
    have := balance c i reg Finset.univ
    simpa [A,B,eq_comm] using this
  have hr : c r ≠ i := fun h => c.valid pr (hp.trans h.symm)
  have hs : c s ≠ i := fun h => c.valid qs (hq.trans h.symm)
  have aux : ({p,q} : Finset (Fin n)) ⊆ A :=
    Finset.insert_subset (by simp [A,hp]) (Finset.singleton_subset_iff.mpr (by simp [A,hq]))
  have card : X.card + 2 = A.card := by
    simpa [X,Finset.card_pair pq] using Finset.card_sdiff_add_card_eq_card aux
  have row (x) (hx : x ∈ X) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have col (y) (hy : y ∈ B) := (Finset.mem_filter.mp hy).2
  have block : Block G c i X B := by
    refine ⟨by omega,?_,row,col,?_,?_⟩
    · have h : A.card + B.card = n := by
        unfold A B
        rw [Finset.card_filter_add_card_filter_not,Finset.card_univ,Fintype.card_fin]
      have := Finset.card_union_le X B
      omega
    · intro x hx y g
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun d => c.valid g ((row x hx).trans d.symm)⟩
    · intro y hy
      have ne := col y hy
      by_contra! h
      have sub : G.neighborSet y ⊆ (↑({p,q} : Finset (Fin n)) : Set (Fin n)) := by
        intro x e
        have g : G.Adj x y := (show G.Adj y x from e).symm
        have := c.valid g
        by_contra no
        exact h x (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by omega⟩,no⟩) g
      have := Set.ncard_le_ncard sub
      rw [reg,Set.ncard_coe_finset,Finset.card_pair pq] at this
      omega
  obtain ⟨f,hf⟩ := block.matching reg big (a := r) (b := s)
    (by simp [B,hr]) (by simp [B,hs]) rs
  let m := fun x => if hx : x ∈ X then (f ⟨x,hx⟩).val else if hx : x ∈ D then
    (f.symm ⟨x,hx⟩).val else if x = p then r else if x = q then s else if x = r then p else q
  have dp : p ∉ D := by simp [D,B,hp]
  have dq : q ∉ D := by simp [D,B,hq]
  have mr : m r = p := by simp [m,X,D,A,hr,pr.ne.symm,show r ≠ q by grind]
  have ms : m s = q := by simp [m,X,D,A,hs,rs.symm,qs.ne.symm,show s ≠ p by grind]
  have mp : m p = r := by simp [m,dp,X]
  have mq : m q = s := by simp [m,dq,X,pq.symm]
  have left (x : X) : m x.val = (f x).val := by simp [m,x.property]
  have right (y : D) : m y.val = (f.symm y).val := by
    have no : y.val ∉ X := fun k => col _ (Finset.mem_sdiff.mp y.property).1 (row _ k)
    simp [m,no,y.property]
  have ok (x) : G.Adj x (m x) ∧ m (m x) = x := by
    by_cases h : x ∈ X
    · let u : X := ⟨x,h⟩
      rw [show m x = (f u).val from left u]
      exact ⟨hf u,(right (f u)).trans (congrArg Subtype.val (f.symm_apply_apply u))⟩
    by_cases k : x ∈ D
    · let u : D := ⟨x,k⟩
      rw [show m x = (f.symm u).val from right u]
      have e := (hf (f.symm u)).symm
      rw [f.apply_symm_apply] at e
      exact ⟨e,(left (f.symm u)).trans (congrArg Subtype.val (f.apply_symm_apply u))⟩
    have cases : x = p ∨ x = q ∨ x = r ∨ x = s := by
      simp only [X,D,A,B,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
        Finset.mem_filter,Finset.mem_univ] at h k
      tauto
    rcases cases with rfl|rfl|rfl|rfl
    · rw [mp,mr]; exact ⟨pr,rfl⟩
    · rw [mq,ms]; exact ⟨qs,rfl⟩
    · rw [mr,mp]; exact ⟨pr.symm,rfl⟩
    · rw [ms,mq]; exact ⟨qs.symm,rfl⟩
  exact ⟨m,⟨fun x => (ok x).1,fun x => (ok x).2⟩,mp,mq⟩
end Five

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}
variable {a : MapV n} {F : Finset (Fin n)} {t u v : Fin n} {i : Fin 2}
def SixCut (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 4 ≤ n →
    6 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard
end Five

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n : ℕ} {S X Y : Finset (Fin n)} {G : SimpleGraph (Fin n)}
variable {c : G.Coloring (Fin 2)} {i j : Fin 2} {d : ℕ}
lemma drop (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {x : Fin n} (hx : x ∈ S)
    (out : 2 ≤ (G.neighborSet x \ (S : Set (Fin n))).ncard) :
    cut G (S.erase x) + 1 ≤ cut G S := by
  let T := S.erase x
  have ds : T.card + 1 = S.card := Finset.card_erase_add_one hx
  have expand (A : Finset (Fin n)) :
      (∑ y ∈ S, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) =
      (∑ y ∈ T, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) +
        (G.neighborSet x ∩ (A : Set (Fin n))).ncard :=
    (Finset.sum_erase_add S _ hx).symm
  have ex : G.neighborSet x ∩ (T : Set (Fin n)) = G.neighborSet x ∩ (S : Set (Fin n)) := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, T, Finset.mem_erase, mem_neighborSet]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have h := partition_count reg S S S (fun _ _ _ _ => Iff.rfl)
  rw [expand S, swap G T S, expand T, ex] at h
  have := partition_count reg T T T (fun _ _ _ _ => Iff.rfl)
  have p := parts G S x
  rw [reg] at p
  unfold T at *
  unfold cut
  omega
lemma trim (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (T : Finset (Fin n)) (sub : T ⊆ S)
    (out : ∀ x ∈ T, 2 ≤ (G.neighborSet x \ (S : Set (Fin n))).ncard) :
    cut G (S \ T) + T.card ≤ cut G S := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp
  | @insert a T ha ih =>
    obtain ⟨mem,inc⟩ := Finset.insert_subset_iff.mp sub
    have d := drop reg mem (out _ (Finset.mem_insert_self _ _))
    have less : T ⊆ S.erase a := fun x h =>
      Finset.mem_erase.mpr ⟨fun eq => ha (eq ▸ h),inc h⟩
    have h := ih less (by
      intro x hx
      exact (out x (Finset.mem_insert_of_mem hx)).trans (Set.ncard_le_ncard
        (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr (Finset.erase_subset _ _)))))
    have eq : S \ insert a T = S.erase a \ T := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
      tauto
    rw [eq,Finset.card_insert_of_notMem ha]
    omega
theorem Shore.limit (s : Shore G c i j S X Y d) (ne : i ≠ j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (large : 4 ≤ S.card) (strong : Five.SixCut G)
    (T : Finset (Fin n)) (sub : T ⊆ X ∪ Y)
    (out : ∀ x ∈ T, 2 ≤ (G.neighborSet x \ (↑(X ∪ Y) : Set (Fin n))).ncard) :
    2*X.card + d ≤ T.card + 3 ∨ 6 + T.card ≤ 3*d := by
  have dj : Disjoint X Y := Finset.disjoint_left.mpr fun x a b =>
    ne ((s.away x a).2.1.symm.trans (s.other x b).2)
  have size := Finset.card_union_of_disjoint dj
  have card := s.card
  have le : X ∪ Y ⊆ Sᶜ := Finset.union_subset
    (fun x h => (s.away x h).1) (fun y h => (s.other y h).1)
  have sm := Finset.card_le_card le
  rw [Finset.card_compl,Fintype.card_fin] at sm
  have bound := Finset.card_sdiff_add_card_eq_card sub
  have down := trim reg T sub out
  rw [s.edges] at down
  by_cases k : 4 ≤ ((X ∪ Y) \ T).card
  · have lower : 6 ≤ cut G ((X ∪ Y) \ T) := strong _ k (by omega)
    omega
  omega
end Force

namespace Force
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut
variable {n m : ℕ} {G : SimpleGraph (Fin n)} [NeZero m] {f : Fin m ↪ Fin n}
lemma detour (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, Round G t → m ≤ t) (u v : Fin m) (ne : u ≠ v)
    {a b x : Fin n} (ua : G.Adj (f u) a) (ax : G.Adj a x)
    (xb : G.Adj x b) (bv : G.Adj b (f v)) (ab : a ≠ b)
    (fa : ∀ i, f i ≠ a) (fb : ∀ i, f i ≠ b) (fx : ∀ i, f i ≠ x) :
    m ≤ (v-u).val + 4 := by
  let l := (v-u).val
  have pos : 0 < l := Nat.pos_of_ne_zero fun eq =>
    ne (sub_eq_zero.mp (Fin.ext eq)).symm
  have bound : l < m := (v-u).isLt
  let g (i : Fin (l+4)) := if hi : i.val ≤ l then f (u+⟨i.val,by omega⟩)
    else if i.val = l+1 then b else if i.val = l+2 then x else a
  apply minim
  have e : f (u+⟨l,bound⟩) = f v := congrArg f (add_sub_cancel u v)
  have nx := ax.ne
  have ny := xb.ne
  refine ⟨by omega,⟨g,?_⟩,?_⟩
  · intro i j h
    by_cases hi : i.val ≤ l <;> by_cases hj : j.val ≤ l <;>
      simp only [g,hi,hj,↓reduceDIte] at h
    · exact Fin.ext (congrArg (@Fin.val m) (add_left_cancel (f.injective h)))
    · split_ifs at h <;> first | exact (fb _ h).elim | exact (fx _ h).elim | exact (fa _ h).elim
    · split_ifs at h <;> first | exact (fb _ h.symm).elim | exact (fx _ h.symm).elim | exact (fa _ h.symm).elim
    · split_ifs at h <;> first | contradiction | omega
  · intro i j h
    change G.Adj (g i) (g j)
    by_cases small : i.val < l
    · have ij : j.val = i.val+1 := by omega
      have ei : i.val ≤ l := by omega
      have ej : j.val ≤ l := by omega
      have eq : (⟨j.val,by omega⟩ : Fin m) = (⟨i.val,by omega⟩ : Fin m) + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt' (by simp; omega)]
        simp; omega
      simp only [g,dif_pos ei,dif_pos ej,eq,← add_assoc]
      exact cyc _
    by_cases il : i.val = l
    · have jl : j.val = l+1 := by omega
      simpa [g,il,jl,e] using bv.symm
    by_cases il' : i.val = l+1
    · have jl : j.val = l+2 := by omega
      simpa [g,il',jl] using xb.symm
    by_cases il'' : i.val = l+2
    · have jl : j.val = l+3 := by omega
      simpa [g,il'',jl] using ax.symm
    have il''' : i.val = l+3 := by omega
    have jl : j.val = 0 := by omega
    simpa [g,il''',jl] using ua.symm
end Force

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Block Split exits mem_exits Enough Good MapV Loc Shut ClosedAt Trio Whole chain)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
abbrev J := Fin 4
abbrev Near (a b : J) : Prop := a+b=0 ∨ a+b=3
lemma swapNear {a b} (h : Near a b) : Near b a := by
  unfold Near at *
  rwa [add_comm]
structure Ends (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) where
  spoke : J → Fin n
  link : Fin 2 → Fin n
  face : J → Fin n
  far : Fin 2 → Fin n
  sep : Function.Injective spoke
  unique : Function.Injective (fun j => (link j,far j))
  first : ∀ a, (spoke a,face a) ∈ exits G X Y
  second : ∀ j, (link j,far j) ∈ exits G X Y
  apart : ∀ a j, face a ≠ far j
lemma Ends.cover (s : Block G c i X Y) (e : Ends G X Y)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) {x y}
    (edge : (x,y) ∈ exits G X Y) :
    (∃ a, x = e.spoke a ∧ y = e.face a) ∨ ∃ j, x = e.link j ∧ y = e.far j := by
  let f : J ⊕ Fin 2 → Fin n × Fin n := Sum.elim (fun a => (e.spoke a,e.face a))
    (fun j => (e.link j,e.far j))
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (e.sep (congrArg Prod.fst h))
    · exact (e.apart a b (congrArg Prod.snd h)).elim
    · exact (e.apart b a (congrArg Prod.snd h.symm)).elim
    · exact congrArg Sum.inr (e.unique h)
  have eq : Finset.univ.image f = exits G X Y := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      cases a with
      | inl a => exact e.first a
      | inr j => exact e.second j
    · rw [Finset.card_image_of_injective _ inj,s.six reg,Finset.card_univ]
      simp [J]
  rw [← eq] at edge
  obtain ⟨a,_,h⟩ := Finset.mem_image.mp edge
  cases a with
  | inl a => exact Or.inl ⟨a,congrArg Prod.fst h.symm,congrArg Prod.snd h.symm⟩
  | inr j => exact Or.inr ⟨j,congrArg Prod.fst h.symm,congrArg Prod.snd h.symm⟩
structure Ring (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S : Finset (Fin n)) (A B : J → Fin n) : Prop where
  ma : ∀ a, A a ∈ S
  mb : ∀ b, B b ∈ S
  ca : ∀ a, c (A a) = i
  cb : ∀ b, c (B b) = j
  ia : Function.Injective A
  ib : Function.Injective B
  all : ∀ x ∈ S, (∃ a, x = A a) ∨ ∃ b, x = B b
  adj : ∀ a b, Near a b → G.Adj (A a) (B b)
def Ordered (f : Fin 8 ↪ Fin n) (A : J → Fin n) :=
  ∃ g : J → Fin 8, (∀ a, A a = f (g a)) ∧ ∀ a b, (g b-g a).val=4 → b=a+2
set_option maxHeartbeats 800000 in
lemma ring (c : G.Coloring (Fin 2)) (ij : i ≠ j) (f : Fin 8 ↪ Fin n)
    (cyc : ∀ u, G.Adj (f u) (f (u+1))) (hs : S = Finset.univ.image f) :
    ∃ A B, Ring G c i j S A B ∧ Ordered f A ∧ Ordered f B := by
  let l := fun (x : Fin 8) (a : J) => x + (⟨a.val,lt_trans a.isLt (by decide : 4 < 8)⟩ : Fin 8) * 2
  let r := fun (x : Fin 8) (a : J) => l x (-a) - 1
  have indices : ∀ x, Function.Injective (l x) ∧ Function.Injective (r x) ∧
      (∀ y : Fin 8, (∃ a, y = l x a) ∨ ∃ b, y = r x b) ∧
      ∀ a b, Near a b → l x a + 1 = r x b ∨ r x b + 1 = l x a := by
    unfold Function.Injective r l
    decide +kernel
  obtain ⟨x,hx⟩ : ∃ x, c (f x) = i := by
    by_cases h : c (f 0) = i
    · exact ⟨0,h⟩
    · have := c.valid (cyc 0)
      exact ⟨0+1,by omega⟩
  have col (u : Fin 8) : c (f (u+1+1)) = c (f u) := by
    have := c.valid (cyc u)
    have := c.valid (cyc (u+1))
    omega
  have ca (a : J) : c (f (l x a)) = i := by
    have hl : ∀ (u : Fin 8) (z : J), l u z = u ∨ l u z = u+1+1 ∨ l u z = u+1+1+1+1 ∨ l u z = u+1+1+1+1+1+1 := by
      unfold l
      decide
    rcases hl x a with h|h|h|h
    · rw [h,hx]
    · rw [h,col,hx]
    · rw [h,col,col,hx]
    · rw [h,col,col,col,hx]
  have cb (b : J) : c (f (r x b)) = j := by
    have := c.valid (cyc (l x (-b)-1))
    rw [sub_add_cancel,ca] at this
    unfold r
    omega
  have mem (k) : f k ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  obtain ⟨ia,ib,cover,edges⟩ := indices x
  refine ⟨fun a => f (l x a),fun b => f (r x b),⟨fun _ => mem _,fun _ => mem _,ca,cb,
    f.injective.comp ia,f.injective.comp ib,?_,?_⟩,⟨l x,fun _ => rfl,?_⟩,⟨r x,fun _ => rfl,?_⟩⟩
  · intro y hy
    rw [hs] at hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    rcases cover u with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact Or.inl ⟨_,congrArg f ha⟩
    · exact Or.inr ⟨_,congrArg f hb⟩
  · intro a b ab
    rcases edges a b ab with e|e
    · rw [← e]; exact cyc _
    · rw [← e]; exact (cyc _).symm

  · exact (by unfold l; decide +kernel : ∀ u a b, (l u b-l u a).val=4 → b=a+2) x
  · exact (by unfold r l; decide +kernel : ∀ u a b, (r u b-r u a).val=4 → b=a+2) x
lemma spokePairs (p : Split G c i j X Y Z W S) (A : J → Fin n)
    (mem : ∀ a, A a ∈ S) (col : ∀ a, c (A a) = i) (inj : Function.Injective A)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ u : J → Fin n, Function.Injective u ∧ ∀ a, (u a,A a) ∈ exits G X Y := by
  have ex (a) : ∃ y, G.Adj (A a) y ∧ y ∉ S := by
    have pos : (G.neighborSet (A a) \ (S : Set (Fin n))).Nonempty := by
      rw [← Set.ncard_pos,out _ (mem a)]
      decide
    exact pos
  choose u hu using ex
  refine ⟨u,?_,?_⟩
  · intro a b e
    have g := hu b
    rw [← e] at g
    apply inj
    exact indep (hu a).1.symm g.1.symm (fun h => (hu a).2 (h.mpr (mem a)))
      (fun h => g.2 (h.mpr (mem b)))
  · intro a
    refine mem_exits.mpr ⟨p.spoke (mem a) (col a) (hu a).1 (hu a).2,?_,(hu a).1.symm⟩
    exact fun h => Finset.disjoint_left.mp p.outside (Finset.mem_union_left _
      (Finset.mem_union_left _ h)) (mem a)
lemma extract (p : Split G c i j X Y Z W S) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {A B} (r : Ring G c i j S A B)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ (e : Ends G X Y) (d : Ends G Z W), e.face = A ∧ d.face = B ∧
      e.far = d.link ∧ d.far = e.link := by
  obtain ⟨u,iu,hu⟩ := spokePairs p A r.ma r.ca r.ia out indep
  obtain ⟨v,iv,hv⟩ := spokePairs p.symm B r.mb r.cb r.ib out indep
  let E := Finset.univ.image fun a => (u a,A a)
  have sub : E ⊆ exits G X Y := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact hu _
  have ce : E.card = 4 := by
    unfold E
    rw [Finset.card_image_of_injective _ (fun x y h => iu (congrArg Prod.fst h)),
      Finset.card_univ]
    simp [J]
  let T := exits G X Y \ E
  have ct : T.card = 2 := by
    unfold T
    rw [Finset.card_sdiff_of_subset sub,p.left.six reg,ce]
  let f : Fin 2 ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe,ct]; simp)
  let a := fun k => (f k).val.1
  let b := fun k => (f k).val.2
  have edge (k) : (a k,b k) ∈ exits G X Y := (Finset.mem_sdiff.mp (f k).property).1
  have bo (k) : b k ∉ S := by
    intro h
    obtain ⟨m,_,g⟩ := mem_exits.mp (edge k)
    have hca := p.left.col _ m
    have ne := c.valid g
    have ni := p.ne
    rcases r.all _ h with ⟨z,hz⟩ | ⟨z,hz⟩
    · have gu := (mem_exits.mp (hu z)).2.2
      have ua : u z ∉ S := fun hs => Finset.disjoint_left.mp p.outside
        (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_exits.mp (hu z)).1)) hs
      have aa : a k ∉ S := fun hs => Finset.disjoint_left.mp p.outside
        (Finset.mem_union_left _ (Finset.mem_union_right _ m)) hs
      rw [hz] at g
      have eq := indep gu.symm g.symm (fun d => ua (d.mp (r.ma z))) (fun d => aa (d.mp (r.ma z)))
      exact (Finset.mem_sdiff.mp (f k).property).2 (Finset.mem_image.mpr
        ⟨z,Finset.mem_univ _,Prod.ext eq hz.symm⟩)
    · have : c (b k) = j := hz ▸ r.cb z
      omega
  have edge' (k) := p.link (edge k) (bo k)
  have ao (k) : a k ∉ S := fun h => Finset.disjoint_left.mp p.outside
    (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_exits.mp (edge k)).1)) h
  have inj : Function.Injective (fun k => (a k,b k)) :=
    fun _ _ h => f.injective (Subtype.ext h)
  have rev : Function.Injective (fun k => (b k,a k)) :=
    fun _ _ h => inj (congrArg Prod.swap h)
  exact ⟨⟨u,a,A,b,iu,inj,hu,edge,fun z k h => bo k (h ▸ r.ma z)⟩,
    ⟨v,b,B,a,iv,rev,hv,edge',fun z k h => ao k (h ▸ r.mb z)⟩,rfl,rfl,rfl,rfl⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Block Split exits mem_exits Enough Good MapV Loc Shut ClosedAt Trio Whole chain)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
abbrev Port := Fin 2 ⊕ J
abbrev K : Fin 2 → Port := Sum.inl
abbrev A : J → Port := Sum.inr
def Ends.src (e : Ends G X Y) : Port → Fin n := Sum.elim e.link e.spoke
def Ends.dst (e : Ends G X Y) : Port → Fin n := Sum.elim e.far e.face
variable {e : Ends G X Y}
lemma Ends.port (e : Ends G X Y) (t) : (e.src t,e.dst t) ∈ exits G X Y := by
  cases t with
  | inl k => exact e.second k
  | inr a => exact e.first a
lemma Ends.inj {p q} (h : e.src p = e.src q) (g : e.dst p = e.dst q) : p = q := by
  cases p <;> cases q
  · exact congrArg K (e.unique (Prod.ext h g))
  · exact (e.apart _ _ g.symm).elim
  · exact (e.apart _ _ g).elim
  · exact congrArg A (e.sep h)
structure Tile (c : G.Coloring (Fin 2)) (i : Fin 2) (e : Ends G X Y) : Prop where
  s : Block G c i X Y
  reg : ∀ x, (G.neighborSet x).ncard = 3
  big : Enough G
lemma Tile.dis (u : Tile c i e) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun x hx hy => u.s.col x hy (u.s.row x hx)
lemma Tile.edge (u : Tile c i e) (t) :
    e.src t ∈ Y ∧ e.dst t ∉ X ∪ Y ∧ G.Adj (e.src t) (e.dst t) := by
  obtain ⟨h,a,g⟩ := mem_exits.mp (e.port t)
  refine ⟨h,?_,g⟩
  intro r
  rcases Finset.mem_union.mp r with z|z
  · contradiction
  · have := u.s.col _ h
    have := u.s.col _ z
    have := c.valid g
    omega
lemma Tile.flip (u : Tile c i e) {x y} (hx : x ∈ Y) (hy : y ∈ X ∪ Y)
    (g : G.Adj x y) : y ∈ X := by
  rcases Finset.mem_union.mp hy with v|v
  · exact v
  · have := u.s.col _ hx
    have := u.s.col _ v
    have := c.valid g
    omega
def onPort (e : Ends G X Y) (m : MapV n) (t : Port) := m (e.src t) = e.dst t
def Marks (e : Ends G X Y) (m : MapV n) (r : Port → Prop) :=
  ∀ t, onPort e m t ↔ r t
def two (j a : J) := fun t => t = A j ∨ t = A a
variable {m b g : MapV n}
lemma Tile.leave (u : Tile c i e) (hm : Loc G (X ∪ Y) m)
    {x} (hx : x ∈ X ∪ Y) (h : m x ∉ X ∪ Y) :
    ∃ t, x = e.src t ∧ m x = e.dst t := by
  have a := hm.adj x hx
  have hy : x ∈ Y := (Finset.mem_union.mp hx).resolve_left fun he =>
    h (Finset.mem_union_right _ (u.s.adj x he _ a))
  have o := mem_exits.mpr (show x ∈ Y ∧ m x ∉ X ∧ G.Adj x (m x) from
    ⟨hy,fun z => h (Finset.mem_union_left _ z),a⟩)
  rcases e.cover u.s u.reg o with ⟨i,h₁,h₂⟩|⟨j,h₁,h₂⟩
  · exact ⟨A i,h₁,h₂⟩
  · exact ⟨K j,h₁,h₂⟩
lemma Tile.start (u : Tile c i e) (k a : J) (ne : e.spoke k ≠ e.spoke a) :
    ∃ m, Loc G (X ∪ Y) m ∧ Marks e m (two k a) := by
  have l := u.edge (A k)
  have s := u.edge (A a)
  let r := e.src (A k)
  let z := e.src (A a)
  let B := Y \ {r,z}
  obtain ⟨f,hf⟩ := u.s.matching u.reg u.big l.1 s.1 ne
  let m := fun x => if hx : x ∈ X then (f ⟨x,hx⟩).val else
    if hb : x ∈ B then (f.symm ⟨x,hb⟩).val else if x = r then e.dst (A k) else e.dst (A a)
  have row (x : X) : m x.val = (f x).val := by simp [m,x.property]
  have col (y : B) : m y.val = (f.symm y).val := by
    have no := Finset.disjoint_right.mp u.dis (Finset.mem_sdiff.mp y.property).1
    simp [m,no,y.property]
  have rr : m r = e.dst (A k) := by
    have no : r ∉ X := Finset.disjoint_right.mp u.dis l.1
    simp [m,no,B]
  have zz : m z = e.dst (A a) := by
    have no : z ∉ X := Finset.disjoint_right.mp u.dis s.1
    simp [m,no,B,show z ≠ r from Ne.symm ne]
  have info (x) (hx : x ∈ X ∪ Y) :
      G.Adj x (m x) ∧ (m x ∈ X ∪ Y → m (m x) = x) ∧
      (m x ∉ X ∪ Y → x = r ∨ x = z) := by
    by_cases h : x ∈ X
    · let v : X := ⟨x,h⟩
      rw [show m x = (f v).val from row v]
      refine ⟨hf v,fun _ => ?_,fun d => (d (Finset.mem_union_right _
        (Finset.mem_sdiff.mp (f v).property).1)).elim⟩
      exact (col (f v)).trans (congrArg Subtype.val (f.symm_apply_apply v))
    by_cases h' : x ∈ B
    · let w : B := ⟨x,h'⟩
      rw [show m x = (f.symm w).val from col w]
      refine ⟨?_,fun _ => (row (f.symm w)).trans (congrArg Subtype.val (f.apply_symm_apply w)),
        fun d => (d (Finset.mem_union_left _ (f.symm w).property)).elim⟩
      have := (hf (f.symm w)).symm
      rw [f.apply_symm_apply] at this
      exact this
    have hz : x ∈ ({r,z} : Finset (Fin n)) := by
      by_contra hn
      exact h' (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left h,hn⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h₁|h₁
    · rw [h₁,rr]
      exact ⟨l.2.2,fun b => (l.2.1 b).elim,fun _ => Or.inl rfl⟩
    · rw [h₁,zz]
      exact ⟨s.2.2,fun b => (s.2.1 b).elim,fun _ => Or.inr rfl⟩
  refine ⟨m,⟨fun x hx => (info x hx).1,fun x hx => (info x hx).2.1⟩,?_⟩
  intro t
  constructor
  · intro h
    have ht := u.edge t
    unfold onPort at h
    rcases (info _ (Finset.mem_union_right _ ht.1)).2.2 (by rw [h]; exact ht.2.1) with v|v
    · exact Or.inl (Ends.inj v (h.symm.trans ((congrArg m v).trans rr)))
    · exact Or.inr (Ends.inj v (h.symm.trans ((congrArg m v).trans zz)))
  · rintro (rfl|rfl)
    · exact rr
    · exact zz
lemma Tile.flip' (u : Tile c i e) {x y} (hx : x ∈ X ∪ Y) (hy : y ∈ X ∪ Y)
    (a : G.Adj x y) : (x ∈ X ↔ y ∉ X) := by
  refine ⟨fun h => Finset.disjoint_right.mp u.dis (u.s.adj x h y a),fun h => ?_⟩
  exact u.flip ((Finset.mem_union.mp hy).resolve_left h) hx a.symm
lemma Tile.walk_Root9 (u : Tile c i e) (l : Loc G (X ∪ Y) b) (r : Loc G (X ∪ Y) g) :
    ∀ x ∈ X ∪ Y, (if x ∈ X then b x else g x) ∈ X ∪ Y →
      (fun z => if z ∈ X then g z else b z) (if x ∈ X then b x else g x) = x := by
  intro x hx h
  by_cases k : x ∈ X
  · rw [if_pos k] at h ⊢
    exact (if_neg ((u.flip' hx h (l.adj x hx)).mp k)).trans (l.rev x hx h)
  · rw [if_neg k] at h ⊢
    exact (if_pos (not_not.mp (mt (u.flip' hx h (r.adj x hx)).mpr k))).trans (r.rev x hx h)
lemma Tile.segment (u : Tile c i e) (l : Loc G (X ∪ Y) b) (r : Loc G (X ∪ Y) g)
    {t} (ht : onPort e b t) :
    ∃ (T : Fin n → Prop) (s : Port), Shut (X ∪ Y) b T ∧ Shut (X ∪ Y) g T ∧
      (∀ p, onPort e b p → (T (e.src p) ↔ p = t)) ∧ onPort e g s ∧
      ∀ p, onPort e g p → (T (e.src p) ↔ p = s) := by
  let f (x) := if x ∈ X then b x else g x
  let h (x) := if x ∈ X then g x else b x
  have mem (p) := Finset.mem_union_right X (u.edge p).1
  have nx (p) := Finset.disjoint_right.mp u.dis (u.edge p).1
  have eh (p) : h (e.src p) = b (e.src p) := if_neg (nx p)
  have ef (p) : f (e.src p) = g (e.src p) := if_neg (nx p)
  obtain ⟨T,z,fs,hs,first,zd,out,last⟩ :=
    chain (X ∪ Y) f h (u.walk_Root9 l r) (u.walk_Root9 r l) _ (mem t)
      (by rw [eh,show b _ = _ from ht]; exact (u.edge t).2.1)
  have no : z ∉ X := by
    intro hy
    apply out
    rw [show f z = b z from if_pos hy]
    exact Finset.mem_union_right _ (u.s.adj z hy _ (l.adj z zd))
  rw [show f z = g z from if_neg no] at out
  obtain ⟨s,rfl,gs⟩ := u.leave r zd out
  have imp (p q) (hp : onPort e g p) (hq : onPort e g q) (v : e.src p = e.src q) : p = q :=
    Ends.inj v (Eq.trans (Eq.symm hp) ((congrArg g v).trans hq))
  refine ⟨T,s,?_,?_,?_,gs,?_⟩
  · intro x hx hb
    by_cases k : x ∈ X
    · have eq : f x = b x := if_pos k
      rw [← eq] at hb ⊢
      exact fs x hx hb
    · have eq : h x = b x := if_neg k
      rw [← eq] at hb ⊢
      exact hs x hx hb
  · intro x hx hg
    by_cases k : x ∈ X
    · have eq : h x = g x := if_pos k
      rw [← eq] at hg ⊢
      exact hs x hx hg
    · have eq : f x = g x := if_neg k
      rw [← eq] at hg ⊢
      exact fs x hx hg
  · intro p hp
    have d := first _ (mem p) (by rw [eh,show b _ = _ from hp]; exact (u.edge p).2.1)
    exact d.trans ⟨fun v => Ends.inj v (Eq.trans (Eq.symm hp) ((congrArg b v).trans ht)),congrArg e.src⟩
  · intro p hp
    have d := last _ (mem p) (by rw [ef,show g _ = _ from hp]; exact (u.edge p).2.1)
    exact d.trans ⟨imp p s hp gs,congrArg e.src⟩
lemma Tile.chooseMark (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {t} (n : ¬ onPort e m t) :
    ∃ b' g', Trio G (X ∪ Y) m b' g' ∧ onPort e b' t := by
  have a := u.edge t
  rcases (h.all _ (Finset.mem_union_right _ a.1) _ a.2.2).resolve_left n with r|r
  · exact ⟨_,_,h,r⟩
  · exact ⟨_,_,h.symm,r⟩
def Route (G : SimpleGraph (Fin n)) {X Y} (e : Ends G X Y)
    (m : MapV n) (p q : Port) : Prop :=
  ∃ T : Fin n → Prop, ClosedAt G (X ∪ Y) m T ∧
    ∀ z, ¬ onPort e m z → (T (e.src z) ↔ z = p ∨ z = q)
lemma Tile.route (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {t} (ht : onPort e b t) :
    ∃ s, s ≠ t ∧ ¬ onPort e m s ∧ ¬ onPort e b s ∧ Route G e m t s := by
  obtain ⟨T,s,bs,gs,first,sg,last⟩ := u.segment h.r h.s ht
  have mem (p) := Finset.mem_union_right X (u.edge p).1
  have ns : ¬ onPort e b s := fun d => h.bg _ (mem s) (Eq.trans d (Eq.symm sg))
  refine ⟨s,fun v => ns (v.symm ▸ ht),fun d => h.ag _ (mem s) (Eq.trans d (Eq.symm sg)),
    ns,T,h.closed bs gs,?_⟩
  intro z nz
  constructor
  · intro a
    rcases (h.all _ (mem z) _ (u.edge z).2.2).resolve_left nz with f|f
    · exact Or.inl ((first z f).mp a)
    · exact Or.inr ((last z f).mp a)
  · rintro (rfl|rfl)
    · exact (first _ ht).mpr rfl
    · exact (last _ sg).mpr rfl
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Block Split exits mem_exits Enough Good MapV Loc Shut ClosedAt Trio Whole chain)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}
structure Frame (c : G.Coloring (Fin 2)) (i j : Fin 2) (S : Finset (Fin n))
    (e : Ends G X Y) (d : Ends G Z W) : Prop where
  part : Split G c i j X Y Z W S
  ring : Ring G c i j S e.face d.face
  ed : e.far = d.link
  de : d.far = e.link
  reg : ∀ x, (G.neighborSet x).ncard = 3
  big : Enough G
  good : Good G
lemma Frame.symm (h : Frame c i j S e d) : Frame c j i S d e where
  part := h.part.symm
  ring := ⟨h.ring.mb,h.ring.ma,h.ring.cb,h.ring.ca,h.ring.ib,h.ring.ia,
    fun x hx => (h.ring.all x hx).symm,fun _ _ g => (h.ring.adj _ _ (swapNear g)).symm⟩
  ed := h.de
  de := h.ed
  reg := h.reg
  big := h.big
  good := h.good
lemma Frame.tile (h : Frame c i j S e d) : Tile c i e := ⟨h.part.left,h.reg,h.big⟩
lemma Frame.cases (h : Frame c i j S e d) (x : Fin n) :
    x ∈ X ∪ Y ∨ x ∈ Z ∪ W ∨ (∃ a, x = e.face a) ∨ ∃ b, x = d.face b := by
  have hx : x ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := h.part.cover ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp hx with l|r
  · rcases Finset.mem_union.mp l with t|t
    · exact Or.inl t
    · exact Or.inr (Or.inl t)
  exact Or.inr (Or.inr (h.ring.all x r))
lemma Frame.ne (h : Frame c i j S e d) (a b) : e.face a ≠ d.face b := by
  intro k
  exact h.part.ne ((h.ring.ca a).symm.trans ((congrArg c k).trans (h.ring.cb b)))
lemma Frame.install (h : Frame c i j S e d) {α : Type}
    (l r : Fin n → α) (a b : J → α) :
    ∃ f : Fin n → α, (∀ x ∈ X ∪ Y, f x = l x) ∧ (∀ x ∈ Z ∪ W, f x = r x) ∧
      (∀ k, f (e.face k) = a k) ∧ (∀ k, f (d.face k) = b k) := by
  let f (x : Fin n) := if x ∈ X ∪ Y then l x else if x ∈ Z ∪ W then r x else
    if u : ∃ k, x = e.face k then a u.choose else
    if v : ∃ k, x = d.face k then b v.choose else l x
  have no (x) (hx : x ∈ S) : x ∉ X ∪ Y ∧ x ∉ Z ∪ W := by
    have := Finset.disjoint_right.mp h.part.outside hx
    simpa [not_or,and_assoc] using this
  refine ⟨f,fun x hx => if_pos hx,?_,?_,?_⟩
  · intro x hx
    unfold f
    rw [if_neg (Finset.disjoint_right.mp h.part.apart hx),if_pos hx]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.ma k)
    have z : ∃ j, e.face k = e.face j := ⟨k,rfl⟩
    unfold f
    rw [if_neg l',if_neg r',dif_pos z,← h.ring.ia z.choose_spec]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.mb k)
    have z : ∃ j, d.face k = d.face j := ⟨k,rfl⟩
    have v : ¬ ∃ j, d.face k = e.face j := fun ⟨j,w⟩ => h.ne j k w.symm
    unfold f
    rw [if_neg l',if_neg r',dif_neg v,dif_pos z,← h.ring.ib z.choose_spec]
lemma Frame.sp (h : Frame c i j S e d) (a) : e.spoke a ∈ X ∪ Y :=
  Finset.mem_union_right _ (h.tile.edge (A a)).1
lemma Frame.lk (h : Frame c i j S e d) (k) : e.link k ∈ X ∪ Y :=
  Finset.mem_union_right _ (h.tile.edge (K k)).1
lemma Frame.adj (h : Frame c i j S e d) (a) : G.Adj (e.face a) (e.spoke a) :=
  (h.tile.edge (A a)).2.2.symm
lemma Frame.notFace (h : Frame c i j S e d) (a b) : e.spoke a ≠ d.face b :=
  fun eq => Finset.disjoint_left.mp h.part.outside
    (Finset.mem_union_left _ (h.sp a)) (eq.symm ▸ h.ring.mb b)
lemma Frame.neighbors (h : Frame c i j S e d) (a) {x} (adj : G.Adj (e.face a) x) :
    x = e.spoke a ∨ ∃ b, Near a b ∧ x = d.face b := by
  obtain ⟨b,z,ba,za,zb⟩ : ∃ b z : J, Near a b ∧ Near a z ∧ z ≠ b :=
    (by decide : ∀ a : J, ∃ b z : J, Near a b ∧ Near a z ∧ z ≠ b) a
  have s : ({e.spoke a,d.face b,d.face z} : Set (Fin n)) ⊆ G.neighborSet (e.face a) := by
    rintro y (rfl|rfl|rfl)
    · exact h.adj a
    · exact h.ring.adj _ _ ba
    · exact h.ring.adj _ _ za
  have eq := Set.eq_of_subset_of_ncard_le s (by
    rw [h.reg,Set.ncard_eq_three.mpr ⟨_,_,_,h.notFace a b,h.notFace a z,
      h.ring.ib.ne zb.symm,rfl⟩])
  have mem : x ∈ ({e.spoke a,d.face b,d.face z} : Set (Fin n)) := eq.symm ▸
    (show x ∈ G.neighborSet (e.face a) from adj)
  rcases mem with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_,ba,rfl⟩
  · exact Or.inr ⟨_,za,rfl⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Block Split exits mem_exits Enough Good MapV Loc Shut ClosedAt Trio Whole chain)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}
variable {l r : Port → Prop} {p q : J → J}
structure Wire (l r : Port → Prop) (p q : J → J) : Prop where
  agree : ∀ k, l (K k) ↔ r (K k)
  fwd : ∀ a, ¬ l (A a) → Near a (p a) ∧ ¬ r (A (p a)) ∧ q (p a) = a
  back : ∀ a, ¬ r (A a) → Near a (q a) ∧ ¬ l (A (q a)) ∧ p (q a) = a
lemma Wire.symm (w : Wire l r p q) : Wire r l q p :=
  ⟨fun k => (w.agree k).symm,w.back,w.fwd⟩
structure Laid (e : Ends G X Y) (d : Ends G Z W) (m : MapV n)
    (l : Port → Prop) (p : J → J) (f : MapV n) : Prop where
  loc : Loc G (X ∪ Y) m
  mark : Marks e m l
  same : ∀ x ∈ X ∪ Y, f x = m x
  spoke : ∀ a, l (A a) → f (e.face a) = e.spoke a
  face : ∀ a, ¬ l (A a) → f (e.face a) = d.face (p a)
variable {f : MapV n}
lemma Laid.interior (u : Laid e d m l p f) (v : Laid d e b r q f)
    (h : Frame c i j S e d) (w : Wire l r p q)
    (x) (hx : x ∈ X ∪ Y) : G.Adj x (f x) ∧ f (f x) = x := by
  rw [u.same x hx]
  refine ⟨u.loc.adj x hx,?_⟩
  by_cases internal : m x ∈ X ∪ Y
  · rw [u.same _ internal,u.loc.rev x hx internal]
  obtain ⟨t,rfl,ht⟩ := h.tile.leave u.loc hx internal
  have a := (u.mark t).mp ht
  rw [ht]
  rcases t with k|k
  · have g := (v.mark (K k)).mpr ((w.agree k).mp a)
    change b (d.link k) = d.far k at g
    change f (e.far k) = e.link k
    rw [h.ed,v.same _ (h.symm.lk k),g,h.de]
  · exact u.spoke k a
lemma Laid.outer (u : Laid e d m l p f) (v : Laid d e b r q f)
    (h : Frame c i j S e d) (w : Wire l r p q) (a) :
    G.Adj (e.face a) (f (e.face a)) ∧ f (f (e.face a)) = e.face a := by
  by_cases k : l (A a)
  · rw [u.spoke a k,u.same _ (h.sp a)]
    exact ⟨h.adj a,(u.mark (A a)).mpr k⟩
  · obtain ⟨ne,no,rev⟩ := w.fwd a k
    rw [u.face a k,v.face _ no,rev]
    exact ⟨h.ring.adj _ _ ne,rfl⟩
lemma Frame.join (h : Frame c i j S e d) (w : Wire l r p q)
    (u : Loc G (X ∪ Y) m) (mu : Marks e m l)
    (v : Loc G (Z ∪ W) b) (mv : Marks d b r) :
    ∃ f, Whole G f ∧ Laid e d m l p f ∧ Laid d e b r q f := by
  obtain ⟨f,hm,hb,hp,hq⟩ := h.install m b
    (fun a => if l (A a) then e.spoke a else d.face (p a))
    (fun a => if r (A a) then d.spoke a else e.face (q a))
  have L : Laid e d m l p f := ⟨u,mu,hm,fun a k => (hp a).trans (if_pos k),
    fun a k => (hp a).trans (if_neg k)⟩
  have R : Laid d e b r q f := ⟨v,mv,hb,fun a k => (hq a).trans (if_pos k),
    fun a k => (hq a).trans (if_neg k)⟩
  have g (x) : G.Adj x (f x) ∧ f (f x) = x := by
    rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
    · exact L.interior R h w x a
    · exact R.interior L h.symm w.symm x a
    · exact L.outer R h w k
    · exact R.outer L h.symm w.symm k
  exact ⟨_,⟨fun x => (g x).1,fun x => (g x).2⟩,L,R⟩
variable {f : MapV n} {T U M : Fin n → Prop} {α β : J → Prop}
lemma Laid.clside (u : Laid e d m l p f) (h : Frame c i j S e d)
    (cl : ClosedAt G (X ∪ Y) m T)
    (gs : ∀ x ∈ X ∪ Y, M x = T x)
    (lk : ∀ k, ¬ l (K k) → (M (e.link k) ↔ M (e.far k)))
    (sp : ∀ a, ¬ l (A a) → (M (e.spoke a) ↔ M (e.face a)))
    (x) (hx : x ∈ X ∪ Y) (y) (a : G.Adj x y) (ne : f x ≠ y) : M x ↔ M y := by
  rw [u.same x hx] at ne
  by_cases hy : y ∈ X ∪ Y
  · rw [gs x hx,gs y hy]; exact cl x hx y hy a ne
  have v := (Finset.mem_union.mp hx).resolve_left fun b =>
    hy (Finset.mem_union_right _ (h.part.left.adj x b y a))
  have o := mem_exits.mpr (show x ∈ Y ∧ y ∉ X ∧ G.Adj x y from
    ⟨v,fun z => hy (Finset.mem_union_left _ z),a⟩)
  rcases e.cover h.part.left h.reg o with ⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
  · exact sp z (mt (u.mark (A z)).mpr ne)
  · exact lk z (mt (u.mark (K z)).mpr ne)
lemma Laid.clface (u : Laid e d m l p f) (h : Frame c i j S e d)
    (sp : ∀ a, ¬ l (A a) → (M (e.spoke a) ↔ M (e.face a)))
    (ring : ∀ a b, Near a b → (¬ l (A a) → p a ≠ b) → (M (e.face a) ↔ M (d.face b)))
    (a) (y) (v : G.Adj (e.face a) y) (ne : f (e.face a) ≠ y) : M (e.face a) ↔ M y := by
  rcases h.neighbors a v with rfl|⟨z,za,rfl⟩
  · exact (sp a (mt (u.spoke a) ne)).symm
  · exact ring a z za fun g k => ne ((u.face a g).trans (congrArg d.face k))
lemma Frame.constant (h : Frame c i j S e d) (w : Wire l r p q)
    (u : Loc G (X ∪ Y) m) (mu : Marks e m l) (v : Loc G (Z ∪ W) b) (mv : Marks d b r)
    (ct : ClosedAt G (X ∪ Y) m T) (cu : ClosedAt G (Z ∪ W) b U)
    (lk : ∀ k, ¬ l (K k) → (T (e.link k) ↔ U (d.link k)))
    (sa : ∀ a, ¬ l (A a) → (T (e.spoke a) ↔ α a))
    (sb : ∀ a, ¬ r (A a) → (U (d.spoke a) ↔ β a))
    (cycle : ∀ a b, Near a b → (¬ l (A a) → p a ≠ b) → (α a ↔ β b)) (z z') :
    α z ↔ β z' := by
  obtain ⟨f,hf,L,R⟩ := h.join w u mu v mv
  obtain ⟨M,ml,mr,ma,mb⟩ := h.install T U α β
  have ls (a) (no : ¬ l (A a)) : M (e.spoke a) ↔ M (e.face a) := by
    rw [ml _ (h.sp a),ma];exact sa a no
  have rs (a) (no : ¬ r (A a)) : M (d.spoke a) ↔ M (d.face a) := by
    rw [mr _ (h.symm.sp a),mb];exact sb a no
  have ll (k) (no : ¬ l (K k)) : M (e.link k) ↔ M (e.far k) := by
    rw [h.ed,ml _ (h.lk k),mr _ (h.symm.lk k)];exact lk k no
  have rr (k) (no : ¬ r (K k)) : M (d.link k) ↔ M (d.far k) := by
    rw [h.de,mr _ (h.symm.lk k),ml _ (h.lk k)]
    exact (lk k (mt (w.agree k).mp no)).symm
  have lr (a b) (ne : Near a b) (no : ¬ l (A a) → p a ≠ b) :
      M (e.face a) ↔ M (d.face b) := by rw [ma,mb]; exact cycle a b ne no
  have rl (a b) (ne : Near b a) (no : ¬ r (A b) → q b ≠ a) :
      M (d.face b) ↔ M (e.face a) := by
    refine (lr a b (swapNear ne) ?_).symm
    intro g e
    obtain ⟨_,m,t⟩ := w.fwd a g
    subst b
    exact no m t
  rw [← ma,← mb]
  apply hf.constant h.reg h.good
  intro x y g ne
  rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
  · exact L.clside h ct ml ll ls x a y g ne
  · exact R.clside h.symm cu mr rr rs x a y g ne
  · exact L.clface h ls lr k y g ne
  · exact R.clface h.symm rs (fun a b => rl b a) k y g ne
end Octagon

namespace Octagon
abbrev Bit := Fin 2
abbrev first (x : Bit) : J := ⟨x.val,by omega⟩
abbrev usePair (x : Bit) := two (first x+1) (first x+3)
abbrev auxPair (x : Bit) := two (if x=0 then 2 else 0) 3
def auxP (x : Bit) (a : J) : J :=
  if x=0 then (if a=0 then 0 else 1) else (if a=1 then 2 else 1)
def auxQ (x : Bit) (a : J) : J :=
  if x=0 then (if a=0 then 0 else 2) else (if a=2 then 1 else 3)
def auxLeft (x : Bit) (a : J) : Prop := a ≠ (if x=0 then 3 else 2)
def auxRight (x : Bit) (b : J) : Prop := b=3 ∨ b=(if x=0 then 2 else 0)
def crossP (x y : Bit) (a : J) : J := if x=y then -a else 3-a
def crossLeft (x y : Bit) (a : J) : Prop :=
  a=first x ∨ a=(if x=0 then (if y=0 then 1 else 3) else (if y=0 then 0 else 2))
def crossRight (x y : Bit) (b : J) : Prop :=
  b=(if x=0 ∧ y=0 then 2 else (if y=1 ∧ x=1 then 2 else 0)) ∨ b=(if y=0 then 3 else 1)
abbrev flipped (x y : Bit) : Prop := x=0 ∧ y=0
lemma auxWire (x : Bit) : Wire (usePair x) (auxPair x) (auxP x) (auxQ x) := by
  revert x
  intro x
  constructor <;> revert x <;> unfold usePair auxPair two <;> decide +kernel
lemma crossWire (x y : Bit) : Wire (usePair x) (usePair y) (crossP x y) (crossP y x) := by
  constructor <;> revert x y <;> unfold usePair two <;> decide +kernel
lemma auxData : ∀ x : Bit,
    first x+1 ≠ first x+3 ∧ (if x=0 then (2:J) else 0) ≠ 3 ∧
    ¬ usePair x (A (first x)) ∧
    (∀ a, ¬ usePair x (A a) → (a = first x ∨ a = first x+2) ∧ auxLeft x a) ∧
    (∀ b, ¬ auxPair x (A b) → ¬ auxRight x b) ∧
    (∀ a b, Near a b → (¬ usePair x (A a) → auxP x a ≠ b) →
      (auxLeft x a ↔ auxRight x b)) ∧
    auxLeft x 0 ∧ ¬ auxRight x 1 := by
  unfold usePair auxPair two auxLeft auxRight
  decide +kernel
lemma crossData : ∀ x y : Bit,
    (∀ a, ¬ usePair x (A a) → (crossLeft x y a ↔ a=first x)) ∧
    (∀ b, ¬ usePair y (A b) → (crossRight x y b ↔ ((b=first y) ↔ ¬ flipped x y))) ∧
    (∀ a b, Near a b → (¬ usePair x (A a) → crossP x y a ≠ b) →
      (crossLeft x y a ↔ crossRight x y b)) ∧
    crossLeft x y (first x) ∧ ¬ crossRight x y (if x=0 then (if y=0 then 0 else 2) else (if y=0 then 1 else 3)) := by
  unfold usePair two crossLeft crossRight flipped
  intro x y
  refine ⟨?_,?_,?_,?_,?_⟩ <;> revert x y <;> decide +kernel
lemma noK (x : Bit) (k) : ¬ usePair x (K k) := by simp [usePair,two,A,K]
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (MapV Loc ClosedAt Trio Whole)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {d : Ends G Z W}
def Choice (e : Ends G X Y) (x u : Bit) :=
  ∃ (m : MapV n) (T : Fin n → Prop), Loc G (X ∪ Y) m ∧ Marks e m (usePair x) ∧
    ClosedAt G (X ∪ Y) m T ∧ (∀ k, T (e.link k) ↔ k=u) ∧
    ∀ a, ¬ usePair x (A a) → (T (e.spoke a) ↔ a=first x)
lemma Frame.choice (h : Frame c i j S e d) (x : Bit) : ∃ u, Choice e x u := by
  obtain ⟨ne,ne',free,l,r,cyc,l0,r1⟩ := auxData x
  obtain ⟨m,loc,mk⟩ := h.tile.start _ _ (e.sep.ne ne)
  obtain ⟨q,loc',mk'⟩ := h.symm.tile.start _ _ (d.sep.ne ne')
  obtain ⟨f,w,lay,_⟩ := h.join (auxWire x) loc mk loc' mk'
  obtain ⟨b,g,tr⟩ := w.trio c h.reg _ lay.same
  obtain ⟨_,_,tr',hit⟩ := h.tile.chooseMark tr (mt (mk _).mp free)
  obtain ⟨s,ns,unused,_,T,cl,paths⟩ := h.tile.route tr' hit
  rcases s with u|a
  · refine ⟨u,m,T,loc,mk,cl,?_,?_⟩
    · intro k
      have := paths (K k) (mt (mk _).mp (noK x k))
      simpa [Ends.src,K,A] using this
    · intro p g
      have := paths (A p) (mt (mk _).mp g)
      simpa [Ends.src,K,A] using this
  · have right : ClosedAt G (Z ∪ W) q (fun _ => False) := by
      intro _ _ _ _ _ _
      exact Iff.rfl
    have eq := h.constant (auxWire x) loc mk loc' mk' cl right
      (α:=auxLeft x) (β:=auxRight x) (by
        intro k g
        have := paths (K k) (mt (mk _).mp g)
        simpa [Ends.src,K,A] using this) (by
        intro p g
        obtain ⟨l₁,l₂⟩ := l p g
        have used := paths (A p) (mt (mk _).mp g)
        have ha : a ≠ first x := fun v => ns (congrArg A v)
        have fa : ¬ usePair x (A a) := mt (mk _).mpr unused
        have av := (l a fa).1.resolve_left ha
        refine iff_of_true (used.mpr ?_) l₂
        exact l₁.imp (congrArg A) (fun v => congrArg A (v.trans av.symm))) (by
        intro p g
        exact iff_of_false id (r p g)) cyc 0 1
    exact (r1 (eq.mp l0)).elim
lemma Frame.parity (h : Frame c i j S e d) {x y u v : Bit}
    (l : Choice e x u) (r : Choice d y v) : u=v ↔ flipped x y := by
  obtain ⟨m,T,a,mk,cl,lk,sp⟩ := l
  obtain ⟨q,U,b,mk',cr,rk,rp⟩ := r
  obtain ⟨hl,hr,cyc,pos,neg⟩ := crossData x y
  by_contra bad
  let V := fun t => U t ↔ ¬ flipped x y
  have closed : ClosedAt G (Z ∪ W) q V := by
    intro s hs t ht adj ne
    exact iff_congr (cr _ hs _ ht adj ne) Iff.rfl
  have align (k : Bit) : T (e.link k) ↔ V (d.link k) := by
    unfold V
    rw [lk,rk]
    by_cases f : flipped x y
    · have hne : u ≠ v := fun eq => bad (iff_of_true eq f)
      have e := (by decide : ∀ a b k : Bit, a ≠ b → (k=a ↔ k≠b)) u v k hne
      tauto
    · have he : u = v := by
        by_contra hne
        exact bad (iff_of_false hne f)
      rw [he]; tauto
  have eq := h.constant (crossWire x y) a mk b mk' cl closed
    (fun k _ => align k) (fun p g => (sp p g).trans (hl p g).symm)
    (fun p g => (iff_congr (rp p g) Iff.rfl).trans (hr p g).symm) cyc (first x) (if x=0 then (if y=0 then 0 else 2) else (if y=0 then 1 else 3))
  exact neg (eq.mp pos)
theorem Frame.impossible (h : Frame c i j S e d) : False := by
  obtain ⟨a,A⟩ := h.choice 0
  obtain ⟨b,B⟩ := h.choice 1
  obtain ⟨c,C⟩ := h.symm.choice 0
  obtain ⟨d,D⟩ := h.symm.choice 1
  have eq := (h.parity A C).mpr (by decide)
  have x := mt (h.parity A D).mp (by decide)
  have y := mt (h.parity B C).mp (by decide)
  have z := mt (h.parity B D).mp (by decide)
  exact (by decide : ∀ a b c d : Bit, a=c → a≠d → b≠c → b≠d → False) a b c d eq x y z
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Block Split Enough Good)
open Force (Shore Round ShortestSplit Optimal First)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
lemma block_of_two (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : Enough G) (s : Shore G c i j S X Y 2) (ne : i ≠ j)
    (size : 2 ≤ S.card) : Block G c i X Y := by
  have sm : (X ∪ Y).card + 2 ≤ n := by
    have le : X ∪ Y ⊆ Sᶜ := Finset.union_subset
      (fun x hx => (s.away x hx).1) (fun y hy => (s.other y hy).1)
    have h := Finset.card_le_card le
    rw [Finset.card_compl,Fintype.card_fin] at h
    have k := Finset.card_le_univ S
    rw [Fintype.card_fin] at k
    omega
  have row (x) (hx : x ∈ X) := (s.away x hx).2.1
  have col (y) (hy : y ∈ Y) : c y ≠ i := ne.symm ∘ ((s.other y hy).2.symm.trans ·)
  refine ⟨s.card,sm,row,col,s.all,?_⟩
  intro y hy
  by_contra miss
  have small := (Nat.add_le_add_right
    (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl X)
      (Finset.erase_subset y Y))) 2).trans sm
  have g := gain (V:=Y.erase y) c i reg big row (fun u hu => col u (Finset.mem_of_mem_erase hu))
    (fun x hx u adj => Finset.mem_erase.mpr
      ⟨fun e => miss ⟨x,hx,e ▸ adj⟩,s.all x hx u adj⟩) s.non small
  have := s.card
  have := Finset.card_erase_add_one hy
  omega
theorem noTwo (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G) (good : Good G)
    (f : Fin 8 ↪ Fin n) (cyc : ∀ x, G.Adj (f x) (f (x+1)))
    (minim : ∀ t, Round G t → 8 ≤ t)
    (hs : S = Finset.univ.image f)
    (ne : i ≠ j) (l : Shore G c i j S X Y 2) (r : Shore G c j i S Z W 2)
    (dis : Disjoint (X ∪ Y) (Z ∪ W)) (cov : (X ∪ Y) ∪ (Z ∪ W) = Sᶜ) : False := by
  have size : 2 ≤ S.card := by
    rw [hs,Finset.card_image_of_injective _ f.injective]; simp
  have p : Split G c i j X Y Z W S := by
    refine ⟨block_of_two reg big l ne size,block_of_two reg big r ne.symm size,
      ne,dis,by rw [cov]; exact Finset.disjoint_left.mpr fun _ h => Finset.mem_compl.mp h,by rw [cov]; ext; simp;tauto,?_⟩
    intro x hx z hz a
    rcases Finset.mem_union.mp hx with k|k
    · exact Finset.mem_compl.mp ((l.away x k).2.2 z a) hz
    · exact Finset.mem_compl.mp ((r.away x k).2.2 z a) hz
  obtain ⟨A,B,q,_⟩ := ring c ne f cyc hs
  obtain ⟨out,ind⟩ := Force.clean (by decide) reg cyc minim hs
  obtain ⟨e,d,rfl,rfl,ed,de⟩ := extract p reg q out ind
  exact Frame.impossible (show Frame c i j S e d from ⟨p,q,ed,de,reg,big,good⟩)
def Three (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) : Prop :=
  ∃ (f : Fin 8 ↪ Fin n) (i j : Fin 2) (X Y Z W : Finset (Fin n)),
    let S := Finset.univ.image f
    (∀ x, G.Adj (f x) (f (x+1))) ∧ (∀ t, Round G t → 8 ≤ t) ∧ i ≠ j ∧
    Shore G c i j S X Y 3 ∧ Shore G c j i S Z W 3 ∧
    Disjoint (X ∪ Y) (Z ∪ W) ∧ (X ∪ Y) ∪ (Z ∪ W) = Sᶜ ∧
    n = 14 + 2*(X.card+Z.card) ∧ Optimal G c i j S X Z ∧ First G c i j S X Z
theorem three (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G) (good : Good G)
    (sh : ShortestSplit G c) (eight : Round G 8) : Three G c := by
  obtain ⟨k,inst,f,lo,_,minim,cyc,i,j,X,Y,Z,W,d,ij,l,r,dis,cov,low,hi,_,size,opt,tie⟩ := sh
  have eq := Nat.le_antisymm (minim 8 eight) lo
  subst k
  rw [Finset.card_image_of_injective _ f.injective,Finset.card_univ,Fintype.card_fin] at hi size
  have v : d=2 ∨ d=3 := by omega
  rcases v with rfl|rfl
  · exact (noTwo reg big good f cyc minim rfl ij l r dis cov).elim
  exact ⟨f,i,j,X,Y,Z,W,cyc,minim,ij,l,r,dis,cov,by omega,opt,tie⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Force (Shore Round Optimal First)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2} {F P : J → Fin n}
structure Panel (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S X Y : Finset (Fin n)) (F P : J → Fin n) : Prop where
  shore : Shore G c i j S X Y 3
  ne : i ≠ j
  sz : S.card = 8
  face : ∀ a, F a ∈ S
  col : ∀ a, c (F a) = i
  src : ∀ a, P a ∈ Y
  sep : Function.Injective P
  adj : ∀ a, G.Adj (F a) (P a)
  opposite : ∀ x ∈ X, ∀ a b, G.Adj x (P a) → G.Adj x (P b) → a ≠ b → b=a+2
def attached (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) (v : Fin n) : Prop :=
  2 ≤ (G.neighborSet v \ (↑(X ∪ Y) : Set (Fin n))).ncard
noncomputable def feet (P : J → Fin n) := Finset.univ.image P
lemma Panel.four (h : Panel c i j S X Y F P) : (feet P).card = 4 := by
  rw [feet,Finset.card_image_of_injective _ h.sep,Finset.card_univ]; rfl
lemma Panel.sub (h : Panel c i j S X Y F P) : feet P ⊆ Y := by
  intro u hu
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
  exact h.src a
lemma Panel.small (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (strong : Five.SixCut G)
    (full : ∀ a, attached G X Y (P a)) : X.card ≤ 2 := by
  have b := h.shore.limit h.ne reg (by rw [h.sz];decide) strong
    (feet P) (h.sub.trans Finset.subset_union_right) (by
      intro u hu
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
      exact full a)
  rw [h.four] at b
  omega
lemma Panel.atMostTwo (h : Panel c i j S X Y F P) {x} (hx : x ∈ X) :
    (G.neighborSet x ∩ (feet P : Set (Fin n))).ncard ≤ 2 := by
  by_cases ex : ∃ a, G.Adj x (P a)
  · obtain ⟨a,ha⟩ := ex
    have incl : G.neighborSet x ∩ (feet P : Set (Fin n)) ⊆ {P a,P (a+2)} := by
      rintro y ⟨xy,hy⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      by_cases eq : a=b
      · exact Or.inl (congrArg P eq.symm)
      exact Or.inr (congrArg P (h.opposite x hx _ _ ha xy eq))
    exact (Set.ncard_le_ncard incl).trans (Set.ncard_pair (h.sep.ne (show a ≠ a+2 from (by decide : ∀ a : J, a ≠ a+2) a))).le
  · have eq : G.neighborSet x ∩ (feet P : Set (Fin n)) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff,Set.mem_empty_iff_false,iff_false]
      rintro ⟨xy,hy⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      exact ex ⟨_,xy⟩
    rw [eq, Set.ncard_empty]; decide
lemma Panel.structure_small (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (small : X.card ≤ 2) :
    X.card = 2 ∧ ∃ (x y z : Fin n), x ≠ y ∧ X = {x,y} ∧ z ∈ Y ∧ z ∉ feet P ∧
      G.Adj x z ∧ G.Adj y z ∧ G.Adj x (P 0) ∧ G.Adj x (P 2) ∧
      G.Adj y (P 1) ∧ G.Adj y (P 3) := by
  have four := h.four
  have card := h.shore.card
  have sub := h.sub
  have left := Finset.card_sdiff_add_card_eq_card sub
  have meet (x) (hx : x ∈ X) : ∃ z ∈ Y \ feet P, G.Adj x z := by
    by_contra! no
    have e : G.neighborSet x ⊆ (feet P : Set (Fin n)) := by
      intro z xz
      by_contra bad
      exact no z (Finset.mem_sdiff.mpr ⟨h.shore.all _ hx _ xz,bad⟩) xz
    have le := h.atMostTwo hx
    rw [Set.inter_eq_self_of_subset_left e,reg] at le
    contradiction
  obtain ⟨v,hv⟩ := h.shore.non
  obtain ⟨z,hz,_⟩ := meet v hv
  have pos := Finset.card_pos.mpr (show (Y \ feet P).Nonempty from ⟨_,hz⟩)
  have size : X.card=2 := by omega
  have unique : ∀ a ∈ X, G.Adj a z := by
    intro a ha
    obtain ⟨w,hw,aw⟩ := meet a ha
    rwa [← Finset.card_le_one.mp (show (Y \ feet P).card ≤ 1 by omega) w hw z hz]
  obtain ⟨zy,zout⟩ := Finset.mem_sdiff.mp hz
  have fresh (a) : P a ≠ z := fun eq => zout (eq ▸ Finset.mem_image_of_mem P (Finset.mem_univ _))
  have useEvery (a) : ∃ x ∈ X, G.Adj x (P a) := by
    by_contra! bad
    obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp size
    have bound : G.neighborSet x ∪ G.neighborSet y ⊆ (↑(Y.erase (P a)) : Set (Fin n)) := by
      rintro w (hw|hw)
      · have hx : x ∈ X := by simp [eq]
        exact Finset.mem_erase.mpr ⟨fun g => bad x hx (g ▸ hw),h.shore.all _ hx _ hw⟩
      · have hy : y ∈ X := by simp [eq]
        exact Finset.mem_erase.mpr ⟨fun g => bad y hy (g ▸ hw),h.shore.all _ hy _ hw⟩
    have u := Set.ncard_le_ncard bound
    rw [Set.ncard_coe_finset,Finset.card_erase_of_mem (h.src a)] at u
    have vv := Set.ncard_union_add_ncard_inter (G.neighborSet x) (G.neighborSet y)
    rw [reg,reg] at vv
    have := sq x y xy
    omega
  obtain ⟨x,hx,x0⟩ := useEvery 0
  obtain ⟨y,hy,y1⟩ := useEvery 1
  have xy : x ≠ y := by
    intro e
    have := h.opposite x hx 0 1 x0 (e.symm ▸ y1) (by decide)
    contradiction
  have eq : X = {x,y} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (by rw [size,Finset.card_pair xy])).symm
  refine ⟨size,x,y,z,xy,eq,zy,zout,unique x hx,unique y hy,x0,?_,y1,?_⟩
  · obtain ⟨u,hu,hu'⟩ := useEvery 2
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hu'
    have := h.opposite _ hy 1 2 y1 hu' (by decide)
    contradiction
  · obtain ⟨u,hu,hu'⟩ := useEvery 3
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl
    · have := h.opposite _ hx 0 3 x0 hu' (by decide)
      contradiction
    exact hu'
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Force (Shore Round Optimal First)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
lemma Ring.reverse (r : Ring G c i j S F B) : Ring G c j i S B F :=
  ⟨r.mb,r.ma,r.cb,r.ca,r.ib,r.ia,fun _ h => (r.all _ h).symm,
    fun _ _ adj => (r.adj _ _ (swapNear adj)).symm⟩
lemma Ring.panel (r : Ring G c i j S F B) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (l : Shore G c i j S X Y 3) (right : Shore G c j i S Z W 3)
    (ij : i ≠ j) (cover : (X ∪ Y) ∪ (Z ∪ W) = Sᶜ)
    {f : Fin 8 ↪ Fin n} (cyc : ∀ a, G.Adj (f a) (f (a+1)))
    (minim : ∀ t, Round G t → 8 ≤ t) (hs : S = Finset.univ.image f)
    (order : Ordered f F) : ∃ P, Panel c i j S X Y F P := by
  obtain ⟨out,ind⟩ := Force.clean (by decide) reg cyc minim hs
  have ex (a) : ∃ y ∈ Y, G.Adj (F a) y := by
    obtain ⟨y,e,off⟩ := (Set.ncard_pos (Set.toFinite _)).mp (show 0 < (G.neighborSet (F a) \ (S : Set (Fin n))).ncard by
      rw [out _ (r.ma a)]; decide)
    have mem : y ∈ (X ∪ Y) ∪ (Z ∪ W) := by rw [cover]; exact Finset.mem_compl.mpr off
    refine ⟨y,?_,e⟩
    have ne := (c.valid e).symm
    rw [r.ca] at ne
    simp only [Finset.mem_union] at mem
    rcases mem with (x|u)|(z|w)
    · exact (ne (l.away _ x).2.1).elim
    · exact u
    · exact (Finset.mem_compl.mp ((right.away _ z).2.2 _ (G.adj_symm e)) (r.ma a)).elim
    · exact (ne (right.other _ w).2).elim
  choose P hP adj using ex
  have far (a) := Finset.mem_compl.mp (l.other _ (hP a)).1
  have sep : Function.Injective P := by
    intro a b eq
    have g := adj b
    rw [← eq] at g
    exact r.ia (ind (adj a).symm g.symm (fun h => far a (h.mpr (r.ma a)))
      (fun h => far a (h.mpr (r.ma b))))
  refine ⟨P,l,ij,by rw [hs,Finset.card_image_of_injective _ f.injective]; simp,
    r.ma,r.ca,hP,sep,adj,?_⟩
  intro x hx a b xa xb ne
  obtain ⟨p,hp,ord⟩ := order
  have ip : Function.Injective p := fun u v h => r.ia ((hp u).trans ((congrArg f h).trans (hp v).symm))
  have mem (u) : f u ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  have avoid (a u) : f u ≠ P a := fun e => far a (e ▸ mem u)
  have outer (u) : f u ≠ x := fun e => Finset.mem_compl.mp (l.away _ hx).1 (e ▸ mem u)
  have step (a) : G.Adj (f (p a)) (P a) := by rw [← hp]; exact adj a
  have left := Force.detour cyc minim _ _ (ip.ne ne) (step a) xa.symm xb (step b).symm
    (sep.ne ne) (avoid a) (avoid b) outer
  have rt := Force.detour cyc minim _ _ (ip.ne ne.symm) (step b) xb.symm xa (step a).symm
    (sep.ne ne.symm) (avoid b) (avoid a) outer
  have := Force.gaps _ _ (ip.ne ne)
  exact ord a b (by omega)
structure Model (c : G.Coloring (Fin 2)) (i j : Fin 2) (S X Y Z W : Finset (Fin n))
    (F B P Q : J → Fin n) : Prop where
  ring : Ring G c i j S F B
  l : Panel c i j S X Y F P
  r : Panel c j i S Z W B Q
  dis : Disjoint (X ∪ Y) (Z ∪ W)
  cover : (X ∪ Y) ∪ (Z ∪ W) = Sᶜ
lemma Model.reverse (m : Model c i j S X Y Z W F B P Q) :
    Model c j i S Z W X Y B F Q P :=
  ⟨m.ring.reverse,m.r,m.l,m.dis.symm,by rw [Finset.union_comm];exact m.cover⟩
lemma present (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (h : Three G c) :
    ∃ i j S X Y Z W F B P Q, Model c i j S X Y Z W F B P Q ∧
      Optimal G c i j S X Z ∧ First G c i j S X Z := by
  obtain ⟨f,i,j,X,Y,Z,W,cyc,minim,ij,l,r,dis,cov,_,opt,tie⟩ := h
  obtain ⟨F,B,ring,lf,rb⟩ := ring c ij f cyc rfl
  obtain ⟨P,p⟩ := ring.panel reg l r ij cov cyc minim rfl lf
  obtain ⟨Q,q⟩ := ring.reverse.panel reg r l ij.symm ((Finset.union_comm _ _).trans cov)
    cyc minim rfl rb
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,⟨ring,p,q,dis,cov⟩,opt,tie⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
abbrev Side := Fin 3
abbrev Cell := Side × Side
abbrev Pole := Side ⊕ Side
structure Grid (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (r : Pole → Fin n) (p : Cell → Fin n) : Prop where
  ne : i ≠ j
  ir : Function.Injective r
  ip : Function.Injective p
  cr : ∀ a, c (r a) = i
  cp : ∀ a, c (p a) = j
  inc : ∀ a b, G.Adj (r (.inl a)) (p (a,b)) ∧ G.Adj (r (.inr b)) (p (a,b))
def HasGrid (c : G.Coloring (Fin 2)) := ∃ i j r p, Grid c i j r p
private def poles_Root9 : Pole → J ⊕ Bool := Sum.elim
  (fun a => if a=0 then .inl 0 else if a=1 then .inl 2 else .inr true)
  (fun a => if a=0 then .inl 1 else if a=1 then .inl 3 else .inr false)
private def cells_Root9 (u : Cell) : J ⊕ Option J :=
  if u.1=0 then
    if u.2=0 then .inl 3 else if u.2=1 then .inl 0 else .inr (some 0)
  else if u.1=1 then
    if u.2=0 then .inl 2 else if u.2=1 then .inl 1 else .inr (some 2)
  else if u.2=0 then .inr (some 1) else if u.2=1 then .inr (some 3) else .inr none
private lemma ipoles_Root9 : Function.Injective poles_Root9 := by unfold Function.Injective; decide +kernel
private lemma icells_Root9 : Function.Injective cells_Root9 := by unfold Function.Injective; decide +kernel
set_option maxHeartbeats 600000 in
lemma Model.grid (m : Model c i j S X Y Z W F B P Q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (sm : X.card ≤ 2) : HasGrid c := by
  obtain ⟨_,x,y,z,xy,eq,zy,zout,xz,yz,x0,x2,y1,y3⟩ := m.l.structure_small reg sq sm
  have hx := m.l.shore.away x (by simp [eq])
  have hy := m.l.shore.away y (by simp [eq])
  have hz := m.l.shore.other z zy
  let r : J ⊕ Bool → Fin n := Sum.elim F (fun a => if a then y else x)
  let p : J ⊕ Option J → Fin n := Sum.elim B (fun a => a.elim z P)
  have ofr (b : Bool) : r (.inr b) ∈ Sᶜ ∧ c (r (.inr b)) = i := by
    cases b
    · exact ⟨hx.1,hx.2.1⟩
    · exact ⟨hy.1,hy.2.1⟩
  have ofp (b : Option J) : p (.inr b) ∈ Sᶜ ∧ c (p (.inr b)) = j := by
    cases b
    · exact hz
    · exact m.l.shore.other _ (m.l.src _)
  have sep (a : J) : P a ≠ z :=
    fun e => zout (e ▸ Finset.mem_image_of_mem P (Finset.mem_univ _))
  have ir : Function.Injective r := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (m.ring.ia e)
    · exact (Finset.mem_compl.mp (ofr b).1 (e ▸ (show r (.inl a) ∈ S from m.ring.ma a))).elim
    · exact (Finset.mem_compl.mp (ofr a).1 (e.symm ▸ (show r (.inl b) ∈ S from m.ring.ma b))).elim
    cases a <;> cases b
    · rfl
    · exact (xy e).elim
    · exact (xy e.symm).elim
    · rfl
  have ip : Function.Injective p := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (m.ring.ib e)
    · exact (Finset.mem_compl.mp (ofp b).1 (e ▸ (show p (.inl a) ∈ S from m.ring.mb a))).elim
    · exact (Finset.mem_compl.mp (ofp a).1 (e.symm ▸ (show p (.inl b) ∈ S from m.ring.mb b))).elim
    cases a <;> cases b
    · rfl
    · exact (sep _ e.symm).elim
    · exact (sep _ e).elim
    · exact congrArg Sum.inr (congrArg some (m.l.sep e))
  refine ⟨i,j,r ∘ poles_Root9,p ∘ cells_Root9,m.l.ne,ir.comp ipoles_Root9,ip.comp icells_Root9,?_,?_,?_⟩
  · intro a
    change c (r (poles_Root9 a)) = i
    cases poles_Root9 a
    · exact m.ring.ca _
    · exact (ofr _).2
  · intro a
    change c (p (cells_Root9 a)) = j
    cases cells_Root9 a
    · exact m.ring.cb _
    · exact (ofp _).2
  intro a b
  fin_cases a <;> fin_cases b
  · exact ⟨m.ring.adj 0 3 (by decide),m.ring.adj 1 3 (by decide)⟩
  · exact ⟨m.ring.adj 0 0 (by decide),m.ring.adj 3 0 (by decide)⟩
  · exact ⟨m.l.adj 0,x0⟩
  · exact ⟨m.ring.adj 2 2 (by decide),m.ring.adj 1 2 (by decide)⟩
  · exact ⟨m.ring.adj 2 1 (by decide),m.ring.adj 3 1 (by decide)⟩
  · exact ⟨m.l.adj 2,x2⟩
  · exact ⟨y1,m.l.adj 1⟩
  · exact ⟨y3,m.l.adj 3⟩
  · exact ⟨yz,xz⟩
lemma Model.alternative (m : Model c i j S X Y Z W F B P Q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (strong : Five.SixCut G) :
    HasGrid c ∨ (∃ a, ¬ attached G X Y (P a)) ∧ (∃ b, ¬ attached G Z W (Q b)) := by
  by_cases left : ∀ a, attached G X Y (P a)
  · exact Or.inl (m.grid reg sq (m.l.small reg strong left))
  by_cases right : ∀ b, attached G Z W (Q b)
  · exact Or.inl (m.reverse.grid reg sq (m.r.small reg strong right))
  exact Or.inr ⟨not_forall.mp left,not_forall.mp right⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Force (Room Optimal First)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
lemma Model.occurs (m : Model c i j S X Y Z W F B P Q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {u v} (hu : u ∈ S) (hv : v ∈ Y) (adj : G.Adj u v) : ∃ a, v = P a ∧ u = F a := by
  have far := Finset.mem_compl.mp (m.l.shore.other _ hv).1
  rcases m.ring.all _ hu with ⟨a,rfl⟩|⟨b,rfl⟩
  · obtain ⟨b,z,ba,za,zb⟩ : ∃ b z : J, Near a b ∧ Near a z ∧ z ≠ b :=
      (by decide : ∀ a : J, ∃ b z : J, Near a b ∧ Near a z ∧ z ≠ b) a
    have ne (t) : P a ≠ B t := fun e => Finset.mem_compl.mp
      (m.l.shore.other _ (m.l.src a)).1 (e.symm ▸ m.ring.mb _)
    have sub : ({P a,B b,B z} : Set (Fin n)) ⊆ G.neighborSet (F a) := by
      rintro y (rfl|rfl|rfl)
      · exact m.l.adj _
      · exact m.ring.adj _ _ ba
      · exact m.ring.adj _ _ za
    have eq := Set.eq_of_subset_of_ncard_le sub (by
      rw [reg,Set.ncard_eq_three.mpr ⟨_,_,_,ne b,ne z,m.ring.ib.ne zb.symm,rfl⟩])
    have e : v ∈ ({P a,B b,B z} : Set (Fin n)) := eq.symm ▸
      (show v ∈ G.neighborSet (F a) from adj)
    rcases e with rfl|rfl|rfl
    · exact ⟨_,rfl,rfl⟩
    · exact (far (m.ring.mb _)).elim
    · exact (far (m.ring.mb _)).elim
  · exact (c.valid adj ((m.ring.cb _).trans (m.l.shore.other _ hv).2.symm)).elim
lemma Model.outside (m : Model c i j S X Y Z W F B P Q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {u v} (hu : u ∈ S) (hv : v ∈ Y) (adj : G.Adj u v) : v ∈ feet P := by
  obtain ⟨a,rfl,_⟩ := m.occurs reg hu hv adj
  exact Finset.mem_image_of_mem P (Finset.mem_univ _)
lemma Model.room (m : Model c i j S X Y Z W F B P Q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    Room G c j S \ Z = Y \ feet P := by
  ext v
  constructor
  · intro h
    obtain ⟨mem,nz⟩ := Finset.mem_sdiff.mp h
    obtain ⟨ov,jv,fr⟩ := Finset.mem_filter.mp mem
    have hv : v ∈ Y := by
      rw [← m.cover,Finset.mem_union,Finset.mem_union,Finset.mem_union] at ov
      rcases ov with (x|u)|(z|w)
      · exact (m.l.ne ((m.l.shore.away _ x).2.1.symm.trans jv)).elim
      · exact u
      · exact (nz z).elim
      · exact (m.l.ne ((m.r.shore.other _ w).2.symm.trans jv)).elim
    refine Finset.mem_sdiff.mpr ⟨hv,?_⟩
    intro hp
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_compl.mp (fr _ (m.l.adj a).symm) (m.l.face _)
  · intro h
    obtain ⟨hv,off⟩ := Finset.mem_sdiff.mp h
    obtain ⟨ov,jv⟩ := m.l.shore.other _ hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ov,jv,?_⟩,?_⟩
    · exact fun _ e => Finset.mem_compl.mpr (fun k => off (m.outside reg k hv e.symm))
    exact fun k => Finset.disjoint_left.mp m.dis (Finset.mem_union_right _ hv) (Finset.mem_union_left _ k)
def Flexible (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) (P : J → Fin n) :=
  ∀ x ∈ X, ∃ f : ↥(X.erase x) ≃ ↥(Y \ feet P : Finset (Fin n)),
    ∀ a, G.Adj a.val (f a).val
lemma Model.flexible (m : Model c i j S X Y Z W F B P Q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (opt : Optimal G c i j S X Z) (first : First G c i j S X Z) : Flexible G X Y P := by
  have anti (x) (hx : x ∈ X) (z) (hz : z ∈ Z) (e : G.Adj x z) : False :=
    Finset.disjoint_left.mp m.dis (Finset.mem_union_right _ (m.l.shore.all _ hx _ e))
      (Finset.mem_union_left _ hz)
  have size := Finset.card_sdiff_add_card_eq_card (Force.room_iff.mp m.r.shore.away)
  rw [m.room reg] at size
  have := Finset.card_sdiff_add_card_eq_card m.l.sub
  have := m.l.four
  have := m.l.shore.card
  intro x hx
  rw [← m.room reg]
  have loss : X.card + Z.card = (Room G c j S).card + 1 := by omega
  apply Force.pivotAt m.l.shore.away m.r.shore.away anti loss hx
  intro U ux off
  have ne : U ≠ X := fun e => off (e.symm ▸ hx)
  have := (Force.marginal m.l.shore.away opt ux).2 first ne
  omega
lemma Panel.not_shared (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (flex : Flexible G X Y P) :
    ∀ y ∈ Y \ feet P, ¬ attached G X Y y := by
  intro y hy heavy
  have aux (x) (hx : x ∈ X) : ∃ z ∈ X, z ≠ x ∧ G.Adj y z := by
    obtain ⟨f,adj⟩ := flex x hx
    let u : ↥(Y \ feet P : Finset (Fin n)) := ⟨y,hy⟩
    have e := adj (f.symm u)
    rw [f.apply_symm_apply] at e
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp (f.symm u).property
    exact ⟨_,mem,ne,e.symm⟩
  obtain ⟨v,hv⟩ := h.shore.non
  obtain ⟨x,hx,_,a⟩ := aux v hv
  obtain ⟨z,hz,zx,b⟩ := aux x hx
  have sub : ({z,x} : Set (Fin n)) ⊆ G.neighborSet y ∩ (↑(X ∪ Y) : Set (Fin n)) := by
    rintro u (rfl|rfl)
    · exact ⟨b,Finset.mem_union_left _ hz⟩
    · exact ⟨a,Finset.mem_union_left _ hx⟩
  have low := Set.ncard_le_ncard sub
  rw [Set.ncard_pair zx] at low
  have cnt := parts G (X ∪ Y) y
  rw [reg] at cnt
  unfold attached at heavy
  omega
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
lemma Panel.dis (h : Panel c i j S X Y F P) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun x a b =>
    h.ne ((h.shore.away x a).2.1.symm.trans (h.shore.other x b).2)
lemma Panel.avoid (h : Panel c i j S X Y F P) (a) : F a ∉ X ∪ Y := by
  intro mem
  rcases Finset.mem_union.mp mem with x|y
  · exact Finset.mem_compl.mp (h.shore.away _ x).1 (h.face _)
  · exact Finset.mem_compl.mp (h.shore.other _ y).1 (h.face _)
lemma Panel.internal (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {a} (free : ¬ attached G X Y (P a)) :
    ∃ x ∈ X, G.Adj x (P a) := by
  by_contra! hno
  have far : G.neighborSet (P a) \ (↑(X ∪ Y) : Set (Fin n)) = G.neighborSet (P a) := by
    refine Set.Subset.antisymm Set.sdiff_subset (fun x hx => ⟨hx,?_⟩)
    intro mem
    have e : G.Adj (P a) x := hx
    rcases Finset.mem_union.mp mem with hx|hy
    · exact hno x hx e.symm
    · exact c.valid e ((h.shore.other _ (h.src a)).2.trans (h.shore.other _ hy).2.symm)
  unfold attached at free
  rw [far,reg] at free
  omega
def SelectExcept (X Y : Finset (Fin n)) (F P : J → Fin n) (a : J) (m : MapV n) :=
  ∀ y ∈ X ∪ Y, ∀ z ∉ X ∪ Y, m y = z ↔ ∃ b, b ≠ a ∧ y = P b ∧ z = F b
lemma Panel.matchingAt (h : Panel c i j S X Y F P)
    {a x} (hx : x ∈ X) (flex : ∃ f : ↥(X.erase x) ≃ ↥(Y \ feet P : Finset (Fin n)),
      ∀ a, G.Adj a.val (f a).val) (inside : G.Adj x (P a)) :
    ∃ m, Loc G (X ∪ Y) m ∧ SelectExcept X Y F P a m ∧ m x = P a := by
  obtain ⟨f,adj⟩ := flex
  let L := X.erase x
  let R := Y \ feet P
  let m := fun u => if l : u ∈ L then (f ⟨u,l⟩).val else
    if r : u ∈ R then (f.symm ⟨u,r⟩).val else
    if u=x then P a else if u=P a then x else
    if p : ∃ b, P b = u then F p.choose else u
  have ls (z) (l : z ∈ L) := Finset.mem_of_mem_erase l
  have rs (z) (r : z ∈ R) := (Finset.mem_sdiff.mp r).1
  have cx : x ∉ Y := Finset.disjoint_left.mp h.dis hx
  have off (b) : P b ∉ X := Finset.disjoint_right.mp h.dis (h.src b)
  have pl (b) : P b ∉ L := fun e => off b (ls _ e)
  have pr (b) : P b ∉ R := fun e =>
    (Finset.mem_sdiff.mp e).2 (Finset.mem_image_of_mem P (Finset.mem_univ _))
  have px (b) : P b ≠ x := fun e => off b (e.symm ▸ hx)
  have mx : m x = P a := by
    have xr : x ∉ R := fun e => cx (rs _ e)
    simp [m,L,xr]
  have ma : m (P a) = x := by simp [m,pl,pr,px]
  have mb (b) (ba : b ≠ a) : m (P b) = F b := by
    have k : ∃ t, P t = P b := ⟨_,rfl⟩
    simp [m,pl,pr,px,h.sep.ne ba,k,h.sep k.choose_spec]
  have row (v : L) : m v.val = (f v).val := by simp [m,v.property]
  have col (u : R) : m u.val = (f.symm u).val := by
    have nl : u.val ∉ L := fun e => Finset.disjoint_left.mp h.dis (ls _ e) (rs _ u.property)
    simp [m,nl,u.property]
  have info (u) (hu : u ∈ X ∪ Y) :
      G.Adj u (m u) ∧ (m u ∈ X ∪ Y → m (m u) = u) ∧
      (m u ∉ X ∪ Y → ∃ b, b ≠ a ∧ u = P b ∧ m u = F b) := by
    by_cases l : u ∈ L
    · let v : L := ⟨u,l⟩
      rw [show m u = (f v).val from row v]
      exact ⟨adj v,fun _ => (col (f v)).trans (congrArg Subtype.val (f.symm_apply_apply v)),
        fun e => (e (Finset.mem_union_right _ (rs _ (f v).property))).elim⟩
    by_cases r : u ∈ R
    · let v : R := ⟨u,r⟩
      rw [show m u = (f.symm v).val from col v]
      refine ⟨?_,fun _ => (row (f.symm v)).trans (congrArg Subtype.val (f.apply_symm_apply v)),
        fun e => (e (Finset.mem_union_left _ (ls _ (f.symm v).property))).elim⟩
      have := (adj (f.symm v)).symm
      rw [f.apply_symm_apply] at this
      exact this
    rcases Finset.mem_union.mp hu with ux|uy
    · have eq : u = x := Classical.byContradiction fun ne => l (Finset.mem_erase.mpr ⟨ne,ux⟩)
      rw [eq,mx]
      exact ⟨inside,fun _ => ma,fun e => (e (Finset.mem_union_right _ (h.src _))).elim⟩
    have mem : u ∈ feet P := Classical.byContradiction fun v => r (Finset.mem_sdiff.mpr ⟨uy,v⟩)
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp mem
    by_cases eq : b = a
    · rw [eq,ma]
      exact ⟨inside.symm,fun _ => mx,fun e => (e (Finset.mem_union_left _ hx)).elim⟩
    rw [mb b eq]
    exact ⟨(h.adj b).symm,fun e => (h.avoid b e).elim,fun _ => ⟨b,eq,rfl,rfl⟩⟩
  refine ⟨m,⟨fun x hx => (info x hx).1,fun x hx => (info x hx).2.1⟩,?_,mx⟩
  intro u hu v hv
  constructor
  · rintro rfl
    exact (info u hu).2.2 hv
  · rintro ⟨b,ne,rfl,rfl⟩
    exact mb b ne
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {i j : Fin 2} {r : Pole → Fin n} {p q : Cell → Fin n}
def NoHex (G : SimpleGraph (Fin n)) :=
  ¬ ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i+1))
set_option maxHeartbeats 600000 in
lemma noSix (c : G.Coloring (Fin 2)) (nh : NoHex G)
    {v a x w y d} (va : G.Adj v a) (ax : G.Adj a x) (xw : G.Adj x w)
    (wy : G.Adj w y) (yd : G.Adj y d) (dv : G.Adj d v)
    (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (aw : a ≠ w) (ad : a ≠ d) (wd : w ≠ d) : False := by
  have nva := va.ne
  have nxa := ax.ne.symm
  have nxw := xw.ne
  have nyw := wy.ne.symm
  have nyd := yd.ne
  have nvd := dv.ne.symm
  have vw : v ≠ w := fun e => by
    have := c.valid va
    have := c.valid ax
    have := c.valid xw
    subst_vars
    omega
  have xd : x ≠ d := fun e => by
    have := c.valid xw
    have := c.valid wy
    have := c.valid yd
    subst_vars
    omega
  have ya : y ≠ a := fun e => by
    have := c.valid yd
    have := c.valid dv
    have := c.valid va
    subst_vars
    omega
  let f : Fin 6 → Fin n := fun i =>
    if i=0 then v else if i=1 then a else if i=2 then x else
    if i=3 then w else if i=4 then y else d
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, vx, vy, xy, aw, ad, wd, Ne.symm vx, Ne.symm vy, Ne.symm xy,
        Ne.symm aw, Ne.symm ad, Ne.symm wd,nva,vw,nvd,nxa,nxw,xd,ya,nyw,nyd,
        nva.symm,vw.symm,nvd.symm,nxa.symm,nxw.symm,xd.symm,ya.symm,nyw.symm,nyd.symm]
  apply nh
  refine ⟨⟨f,inj⟩,?_⟩
  intro i
  fin_cases i
  · exact va
  · exact ax
  · exact xw
  · exact wy
  · exact yd
  · exact dv
def line : Pole → Side → Cell :=
  Sum.elim (fun a b => (a,b)) (fun b a => (a,b))
lemma Grid.branch (h : Grid c i j r p) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {z y} (e : G.Adj (r z) y) : ∃ t, y = p (line z t) := by
  have step (t) : G.Adj (r z) (p (line z t)) := by
    cases z with
    | inl a => exact (h.inc a t).1
    | inr b => exact (h.inc t b).2
  have inj : Function.Injective (line z) := by
    cases z with
    | inl a => exact fun _ _ e => congrArg Prod.snd e
    | inr b => exact fun _ _ e => congrArg Prod.fst e
  have sub : (↑(Finset.univ.image (p ∘ line z)) : Set (Fin n)) ⊆ G.neighborSet (r z) := by
    intro u hu
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
    exact step t
  have eq := Set.eq_of_subset_of_ncard_le sub (by
    rw [reg,Set.ncard_coe_finset,Finset.card_image_of_injective _ (h.ip.comp inj),
      Finset.card_univ,Fintype.card_fin])
  obtain ⟨t,_,ty⟩ := Finset.mem_image.mp (eq.symm ▸ (show y ∈ G.neighborSet (r z) from e) :
    y ∈ (↑(Finset.univ.image (p ∘ line z)) : Set (Fin n)))
  exact ⟨_,ty.symm⟩
lemma Grid.exit (h : Grid c i j r p) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (t : Cell) : ∃ y, G.Adj (p t) y ∧ c y = i ∧ (∀ a, r a ≠ y) ∧
      ∀ z, G.Adj (p t) z → z = y ∨ z = r (.inl t.1) ∨ z = r (.inr t.2) := by
  obtain ⟨a,b⟩ := t
  have pair : ({r (.inl a),r (.inr b)} : Set (Fin n)) ⊆ G.neighborSet (p (a,b)) := by
    rintro u (rfl|rfl)
    · exact (h.inc a b).1.symm
    · exact (h.inc a b).2.symm
  have cnt := Set.ncard_sdiff pair
  rw [reg,Set.ncard_pair (h.ir.ne (by simp))] at cnt
  obtain ⟨y,eq⟩ := Set.ncard_eq_one.mp cnt
  have mem := (Set.ext_iff.mp eq y).mpr rfl
  have e : G.Adj (p (a,b)) y := mem.1
  have yi : c y = i := by
    have := c.valid e
    rw [h.cp] at this
    have := h.ne
    omega
  have ne (u) (hy : r u = y) : False := by
    obtain ⟨t,ht⟩ := h.branch reg (show G.Adj (r u) (p (a,b)) by rw [hy]; exact e.symm)
    have ca := h.ip ht
    apply mem.2
    cases u with
    | inl l => exact Or.inl (hy.symm.trans (congrArg (fun w => r (.inl w)) (congrArg Prod.fst ca).symm))
    | inr l => exact Or.inr (hy.symm.trans (congrArg (fun w => r (.inr w)) (congrArg Prod.snd ca).symm))
  refine ⟨y,e,yi,ne,?_⟩
  intro z ez
  by_cases used : z ∈ ({r (.inl a),r (.inr b)} : Set (Fin n))
  · exact Or.inr used
  exact Or.inl ((Set.ext_iff.mp eq z).mp ⟨ez,used⟩)
structure Exterior (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (r : Pole → Fin n) (p q : Cell → Fin n) : Prop extends Grid c i j r p where
  iq : Function.Injective q
  cq : ∀ a, c (q a) = i
  fresh : ∀ a t, r a ≠ q t
  tip : ∀ t, G.Adj (p t) (q t)
  all : ∀ t z, G.Adj (p t) z → z = q t ∨ z = r (.inl t.1) ∨ z = r (.inr t.2)
lemma Grid.outer (h : Grid c i j r p) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) (nh : NoHex G) :
    ∃ q, Exterior c i j r p q := by
  choose q tip cq fresh all using h.exit reg
  refine ⟨q,h,?_,cq,fun a t => fresh t a,tip,all⟩
  rintro ⟨a,b⟩ ⟨u,v⟩ e
  have x := tip (a,b)
  have y := tip (u,v)
  rw [← e] at y
  have aux (w : Pole) (l : G.Adj (r w) (p (a,b))) (s : G.Adj (r w) (p (u,v))) :
      (a,b) = (u,v) :=
    h.ip ((Set.ncard_le_one (Set.toFinite _)).mp (sq _ _ (fresh (a,b) w)) _
      ⟨l,x.symm⟩ _ ⟨s,y.symm⟩)
  by_cases au : a=u
  · subst u
    exact aux (.inl a) (h.inc a b).1 (h.inc a v).1
  by_cases bv : b=v
  · subst v
    exact aux (.inr b) (h.inc a b).2 (h.inc u b).2
  exact (noSix c nh x.symm (h.inc a b).1.symm (h.inc a v).1
    (h.inc a v).2.symm (h.inc u v).2 y
    (fresh _ _).symm (fresh _ _).symm (h.ir.ne (by simp))
    (h.ip.ne (fun k => bv (congrArg Prod.snd k)))
    (h.ip.ne (fun k => au (congrArg Prod.fst k)))
    (h.ip.ne (fun k => au (congrArg Prod.fst k)))).elim
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {m b g : MapV n}
lemma balanced {α : Type} [Fintype α] (w : α → α → ℕ)
    (sym : ∀ x y, w x y = w y x) (total : ∀ x, ∑ y, w x y = 2) :
    ∃ f : α ≃ α, ∀ x, w x (f x) ≠ 0 := by
  let rel (x y) := w x y ≠ 0
  have hall (U : Finset α) : U.card ≤ (Finset.univ.filter fun y => ∃ x ∈ U, rel x y).card := by
    let V := Finset.univ.filter fun y => ∃ x ∈ U, rel x y
    have row (x) (hx : x ∈ U) : ∑ y ∈ V, w x y = 2 := by
      rw [← total x]
      refine Finset.sum_subset (Finset.subset_univ V) ?_
      intro y _ off
      exact Classical.byContradiction fun k => off (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x,hx,k⟩)
    have col (y) : ∑ x ∈ U, w x y ≤ 2 := by
      simp_rw [fun x => sym x y]
      rw [← total y]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (by intros;omega)
    have le : U.card * 2 ≤ V.card * 2 := calc
      _ = ∑ _x ∈ U, 2 := by simp
      _ = ∑ x ∈ U, ∑ y ∈ V, w x y := Finset.sum_congr rfl fun x hx => (row x hx).symm
      _ = ∑ y ∈ V, ∑ x ∈ U, w x y := Finset.sum_comm
      _ ≤ ∑ _y ∈ V, 2 := Finset.sum_le_sum fun y _ => col y
      _ = _ := by simp
    change U.card ≤ V.card
    omega
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),hf⟩
noncomputable def foldBack (D : Finset (Fin n)) (x : D) (y : Fin n) : D :=
  if h : y ∈ D then ⟨y,h⟩ else x
def freeEdge (G : SimpleGraph (Fin n)) (m : MapV n) (x y : Fin n) := G.Adj x y ∧ m x ≠ y
lemma reverseFree (h : Loc G D m) {x y} (hx : x ∈ D) (hy : y ∈ D)
    (e : freeEdge G m x y) : freeEdge G m y x := by
  refine ⟨e.1.symm,fun eq => e.2 ?_⟩
  have := h.rev y hy (eq.symm ▸ hx)
  rwa [eq] at this
lemma countFree (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (h : Loc G D m) (x : D) :
    (Finset.univ.filter fun y => freeEdge G m x.val y).card = 2 := by
  have eq : (↑(Finset.univ.filter fun y => freeEdge G m x.val y) : Set (Fin n)) =
      G.neighborSet x.val \ {m x.val} := by
    ext y
    simp [freeEdge,ne_comm]
  rw [← Set.ncard_coe_finset,eq,
    Set.ncard_sdiff_singleton_of_mem (show m x.val ∈ G.neighborSet x.val from h.adj x x.property),
    reg]
lemma residualPermutation (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (h : Loc G D m) : ∃ f : ↥D ≃ ↥D,
    ∀ x, ∃ y, freeEdge G m x.val y ∧ foldBack D x y = f x := by
  let w (x y : D) : ℕ := ∑ z : Fin n,
    if freeEdge G m x.val z ∧ foldBack D x z = y then 1 else 0
  have dist (x y : D) (ne : x ≠ y) :
      w x y = if freeEdge G m x.val y.val then 1 else 0 := by
    have fold (z) : foldBack D x z = y ↔ z = y.val := by
      constructor
      · intro e
        unfold foldBack at e
        split at e
        · exact congrArg Subtype.val e
        · exact (ne e).elim
      · rintro rfl
        simp [foldBack,y.property]
    unfold w
    simp_rw [fold]
    rw [Finset.sum_eq_single y.val]
    · simp
    · intro z _ ne
      simp [ne]
    · simp
  have sym (x y) : w x y = w y x := by
    by_cases ne : x = y
    · rw [ne]
    rw [dist x y ne,dist y x (Ne.symm ne)]
    exact if_congr ⟨reverseFree h x.property y.property,reverseFree h y.property x.property⟩ rfl rfl
  have total (x : D) : ∑ y : D, w x y = 2 := by
    unfold w
    rw [Finset.sum_comm]
    have aux (z) : (∑ y : D, if freeEdge G m x.val z ∧ foldBack D x z = y then 1 else 0) =
        if freeEdge G m x.val z then 1 else 0 := by
      by_cases fr : freeEdge G m x.val z <;> simp [fr]
    simp_rw [aux]
    rw [← Finset.sum_filter]
    simpa using countFree reg h x
  obtain ⟨f,hf⟩ := balanced w sym total
  refine ⟨f,fun x => ?_⟩
  by_contra! no
  apply hf x
  refine Finset.sum_eq_zero fun y _ => if_neg ?_
  exact fun e => no y e.1 e.2
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Trio Apart)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {m b g : MapV n}
lemma internal_of_fold {x y : D} {v} (h : foldBack D x v = y) (ne : x ≠ y) :
    v = y.val := by
  unfold foldBack at h
  split at h
  · exact congrArg Subtype.val h
  · exact (ne h).elim
lemma reverseFold (h : Loc G D m) {x y : D}
    (e : ∃ v, freeEdge G m x.val v ∧ foldBack D x v = y) :
    ∃ v, freeEdge G m y.val v ∧ foldBack D y v = x := by
  by_cases ne : x = y
  · subst y
    exact e
  obtain ⟨v,a,b⟩ := e
  rw [internal_of_fold b ne] at a
  exact ⟨_,reverseFree h x.property y.property a,by simp [foldBack,x.property]⟩
lemma another (c : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (h : Loc G D m) : ∃ b, Loc G D b ∧ Apart D m b := by
  obtain ⟨f,w⟩ := residualPermutation reg h
  let t (x : D) : D := if c x.val=0 then f x else f.symm x
  have step (x : D) : ∃ v, freeEdge G m x.val v ∧ foldBack D x v = t x := by
    unfold t
    split
    · exact w x
    have := reverseFold h (w (f.symm x))
    rwa [f.apply_symm_apply] at this
  choose v a b using step
  have rev (x : D) : t (t x) = x := by
    by_cases ne : x = t x
    · exact (congrArg t ne).symm.trans ne.symm
    have col := c.valid (a x).1
    rw [internal_of_fold (b x) ne] at col
    change (if c (t x).val=0 then f (t x) else f.symm (t x)) = x
    split <;> unfold t <;> split
    · omega
    · exact f.apply_symm_apply _
    · exact f.symm_apply_apply _
    · omega
  let l (x : Fin n) := if hx : x ∈ D then v ⟨x,hx⟩ else x
  have eq (x : D) : l x.val = v x := by simp [l,x.property]
  have ok (x) (hx : x ∈ D) : freeEdge G m x (l x) := by
    rw [eq ⟨x,hx⟩]
    exact a ⟨x,hx⟩
  refine ⟨l,⟨fun x hx => (ok x hx).1,?_⟩,fun x hx => (ok x hx).2⟩
  intro x hx mem
  let u : D := ⟨x,hx⟩
  let z : D := ⟨l x,mem⟩
  have uz : t u = z := by
    rw [← b,← eq]
    simp [foldBack,u,z,mem]
  have zu : t z = u := by rw [← uz,rev]
  have ne : z ≠ u := fun e => (ok x hx).1.ne (congrArg Subtype.val e.symm)
  exact (eq z).trans (internal_of_fold ((b z).trans zu) ne)
lemma localTrio (c : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (h : Loc G D m) : ∃ b g, Trio G D m b g := by
  obtain ⟨b,hb,ab⟩ := another c reg h
  have ex (x : D) : ∃ y, freeEdge G m x.val y ∧ b x.val ≠ y ∧
      ∀ z, freeEdge G m x.val z → b x.val ≠ z → z = y := by
    let V := Finset.univ.filter fun y => freeEdge G m x.val y
    have mem : b x.val ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hb.adj x x.property,ab x x.property⟩
    have sz : (V.erase (b x.val)).card = 1 := by
      rw [Finset.card_erase_of_mem mem,show V.card = 2 from countFree reg h x]
    obtain ⟨y,eq⟩ := Finset.card_eq_one.mp sz
    have k : y ∈ V.erase (b x.val) := by rw [eq];simp
    obtain ⟨ne,my⟩ := Finset.mem_erase.mp k
    refine ⟨y,(Finset.mem_filter.mp my).2,ne.symm,?_⟩
    intro z e p
    have mz := Finset.mem_erase.mpr (show z ≠ b x.val ∧ z ∈ V from
      ⟨p.symm,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩)
    rwa [eq,Finset.mem_singleton] at mz
  choose u eu nu uniq using ex
  let g (x) := if hx : x ∈ D then u ⟨x,hx⟩ else x
  have ok (x) (hx : x ∈ D) :
      freeEdge G m x (g x) ∧ b x ≠ g x ∧ ∀ z, freeEdge G m x z → b x ≠ z → z = g x := by
    rw [show g x = u ⟨x,hx⟩ from dif_pos hx]
    exact ⟨eu ⟨x,hx⟩,nu ⟨x,hx⟩,uniq ⟨x,hx⟩⟩
  refine ⟨b,g,h,hb,⟨fun x hx => (ok x hx).1.1,?_⟩,ab,
    fun x hx => (ok x hx).1.2,fun x hx => (ok x hx).2.1,?_⟩
  · intro x hx mem
    have e := reverseFree h hx mem (ok x hx).1
    have f := reverseFree hb hx mem ⟨(ok x hx).1.1,(ok x hx).2.1⟩
    exact ((ok _ mem).2.2 x e f.2).symm
  · intro x hx y xy
    by_cases eq : m x = y
    · exact Or.inl eq
    by_cases p : b x = y
    · exact Or.inr (Or.inl p)
    exact Or.inr (Or.inr ((ok x hx).2.2 _ ⟨xy,eq⟩ p).symm)
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Trio Apart Shut ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {m b g : MapV n}
variable {c : G.Coloring (Fin 2)} {i : Fin 2} {α : Type}
private lemma track_Root9 (D : Finset (Fin n)) (f r : MapV n)
    (fr : ∀ x ∈ D, f x ∈ D → r (f x) = x)
    (rf : ∀ x ∈ D, r x ∈ D → f (r x) = x)
    (a) (ha : a ∈ D) (start : r a ∉ D) :
    ∃ (T : Fin n → Prop) (z : Fin n), Shut D f T ∧ Shut D r T ∧
      (∀ y ∈ D, r y ∉ D → (T y ↔ y = a)) ∧
      z ∈ D ∧ f z ∉ D ∧ (∀ U, Shut D f U → (U a ↔ U z)) ∧ (∀ y ∈ D, f y ∉ D → (T y ↔ y = z)) := by
  let T (x : Fin n) := ∀ U : Fin n → Prop, U a → (∀ y ∈ D, U y → f y ∈ D → U (f y)) → U x
  have ta : T a := fun _ h _ => h
  have step (y) (hy : y ∈ D) (ty : T y) (h : f y ∈ D) : T (f y) :=
    fun U h₀ s => s y hy (ty U h₀ s) h
  have prev (x) (tx : T x) : x = a ∨ (r x ∈ D ∧ T (r x)) := by
    have d := tx (fun y => T y ∧ (y = a ∨ (r y ∈ D ∧ T (r y))))
      ⟨ta,Or.inl rfl⟩ (fun y hy ty h => ⟨step y hy ty.1 h,Or.inr (by rw [fr y hy h]; exact ⟨hy,ty.1⟩)⟩)
    exact d.2
  have fs : Shut D f T := by
    intro x hx h
    refine ⟨fun tx => step x hx tx h,fun tx => ?_⟩
    have v := prev _ tx
    rw [fr x hx h] at v
    exact (v.resolve_left fun eq => start (by rw [← eq, fr x hx h]; exact hx)).2
  have rs : Shut D r T := by
    intro x hx h
    have d := fs _ h (by rw [rf x hx h]; exact hx)
    rw [rf x hx h] at d
    exact d.symm
  let A := D.filter T
  let B := A.filter (fun y => f y ∈ D)
  have ah : a ∈ A := Finset.mem_filter.mpr ⟨ha,ta⟩
  have eq : B.image f = A.erase a := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,hf⟩ := Finset.mem_filter.mp hy
      obtain ⟨yd,ty⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => start (by rw [← e,fr y yd hf];exact yd),
        Finset.mem_filter.mpr ⟨hf,step y yd ty hf⟩⟩
    · intro h
      obtain ⟨ne,yn⟩ := Finset.mem_erase.mp h
      obtain ⟨xd,tx⟩ := Finset.mem_filter.mp yn
      obtain ⟨rd,tr⟩ := (prev x tx).resolve_left ne
      exact Finset.mem_image.mpr ⟨r x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨rd,tr⟩,by rw [rf x xd rd];exact xd⟩,rf x xd rd⟩
  have left (x) (hx : x ∈ B) : r (f x) = x := by
    obtain ⟨d,h⟩ := Finset.mem_filter.mp hx
    exact fr x (Finset.mem_filter.mp d).1 h
  have card : (A \ B).card = 1 := by
    have g := congrArg Finset.card eq
    rw [Finset.card_image_of_injOn (fun x hx y hy e =>
      (left x hx).symm.trans ((congrArg r e).trans (left y hy))),Finset.card_erase_of_mem ah] at g
    rw [Finset.card_sdiff_of_subset (show B ⊆ A from Finset.filter_subset _ _)]
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨_,ah⟩)
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp card
  have mem (x) : (x ∈ D ∧ T x) ∧ f x ∉ D ↔ x = z := by
    have h : x ∈ A \ B ↔ x = z := by rw [hz]; exact Finset.mem_singleton
    simp [B,A] at h
    tauto
  obtain ⟨⟨zd,tz⟩,fz⟩ := (mem z).mpr rfl
  refine ⟨T,z,fs,rs,?_,zd,fz,?_,?_⟩
  · intro y _ h
    exact ⟨fun ty => (prev y ty).resolve_right (fun k => h k.1),fun e => e.symm ▸ ta⟩
  · intro U u
    exact ⟨fun k => tz U k (fun y hy v w => (u y hy w).mp v),
      fun k => Classical.byContradiction fun bad =>
        tz (fun x => ¬ U x) bad (fun y hy v w => mt (u y hy w).mpr v) k⟩
  · intro y hy h
    exact ⟨fun ty => (mem y).mp ⟨⟨hy,ty⟩,h⟩,fun e => e.symm ▸ tz⟩
structure Bank (c : G.Coloring (Fin 2)) (i : Fin 2) (D : Finset (Fin n))
    (s t : α → Fin n) : Prop where
  mem : ∀ a, s a ∈ D
  out : ∀ a, t a ∉ D
  tip : ∀ a, G.Adj (s a) (t a)
  col : ∀ a, c (s a) = i
  inj : ∀ a b, s a = s b → t a = t b → a = b
  cover : ∀ x ∈ D, ∀ y ∉ D, G.Adj x y → ∃ a, x = s a ∧ y = t a
variable {s t : α → Fin n}
def Mark (s t : α → Fin n) (m : MapV n) (a : α) := m (s a) = t a
def Joined (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) (x y : Fin n) :=
  ∀ T, ClosedAt G D m T → (T x ↔ T y)
def Paired (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (s t : α → Fin n)
    (m : MapV n) (a u : α) := a ≠ u ∧ ¬ Mark s t m a ∧ ¬ Mark s t m u ∧ Joined G D m (s a) (s u)
lemma Bank.unique (d : Bank c i D s t) {a z} (ha : Mark s t m a) (hz : Mark s t m z)
    (eq : s a = s z) : a = z :=
  d.inj a z eq (Eq.trans (Eq.symm ha) ((congrArg m eq).trans hz))
private noncomputable def turn (c : G.Coloring (Fin 2)) (i : Fin 2) (b g : MapV n) (x) :=
  if c x=i then g x else b x
private lemma walk_Root9 (c : G.Coloring (Fin 2)) (i : Fin 2) (l : Loc G D b) (r : Loc G D g) :
    ∀ x ∈ D, turn c i b g x ∈ D → turn c i g b (turn c i b g x) = x := by
  intro x hx h
  unfold turn at *
  split at h <;> rename_i eq
  · have ne := c.valid (r.adj x hx)
    rw [if_pos eq,if_neg (show c (g x) ≠ i by omega)]
    exact r.rev x hx h
  · have ne := c.valid (l.adj x hx)
    rw [if_neg eq,if_pos (show c (b x) = i by omega)]
    exact l.rev x hx h
lemma Bank.segment (d : Bank c i D s t) (h : Trio G D m b g)
    {a} (ha : Mark s t b a) :
    ∃ z, Mark s t g z ∧ Paired G D s t m a z ∧
      ∀ p, Paired G D s t m a p → p=z := by
  let f := turn c i b g
  let r := turn c i g b
  have er (p) : r (s p) = b (s p) := if_pos (d.col p)
  have ef (p) : f (s p) = g (s p) := if_pos (d.col p)
  obtain ⟨T,y,fs,rs,first,yd,out,connected,last⟩ :=
    track_Root9 D f r (walk_Root9 c i h.r h.s) (walk_Root9 c i h.s h.r) _ (d.mem a)
      (by rw [er,show b _ = _ from ha]; exact d.out _)
  have edge : G.Adj y (f y) := by
    unfold f turn
    split
    · exact h.s.adj _ yd
    · exact h.r.adj _ yd
  obtain ⟨z,rfl,eq⟩ := d.cover _ yd _ out edge
  have gz : Mark s t g z := (ef z).symm.trans eq
  have na : ¬ Mark s t m a := fun e => h.ab _ (d.mem _) (Eq.trans e (Eq.symm ha))
  have nz : ¬ Mark s t m z := fun e => h.ag _ (d.mem _) (Eq.trans e (Eq.symm gz))
  have az : a ≠ z := by
    rintro rfl
    exact h.bg _ (d.mem _) (Eq.trans ha (Eq.symm gz))
  have conn : Joined G D m (s a) (s z) := by
    intro U k
    apply connected U
    intro x hx mem
    unfold f turn at *
    split at mem <;> rename_i hq
    · rw [if_pos hq]
      exact k _ hx _ mem (h.s.adj _ hx) (h.ag _ hx)
    · rw [if_neg hq]
      exact k _ hx _ mem (h.r.adj _ hx) (h.ab _ hx)
  have closed : ClosedAt G D m T := by
    apply h.closed
    · intro x hx mem
      by_cases k : c x=i
      · exact rs x hx (by rwa [show r x = b x from if_pos k]) |>.trans
          (by rw [show r x = b x from if_pos k])
      · exact fs x hx (by rwa [show f x = b x from if_neg k]) |>.trans
          (by rw [show f x = b x from if_neg k])
    · intro x hx mem
      by_cases k : c x=i
      · exact fs x hx (by rwa [show f x = g x from if_pos k]) |>.trans
          (by rw [show f x = g x from if_pos k])
      · exact rs x hx (by rwa [show r x = g x from if_neg k]) |>.trans
          (by rw [show r x = g x from if_neg k])
  refine ⟨z,gz,⟨az,na,nz,conn⟩,?_⟩
  rintro p ⟨ap,_,np,hp⟩
  have ta := (first _ (d.mem a) (by rw [er,show b _ = _ from ha];exact d.out _)).mpr rfl
  have tp := (hp T closed).mp ta
  rcases (h.all _ (d.mem p) _ (d.tip p)).resolve_left np with l|l
  · have e := (first _ (d.mem p) (by rw [er,l];exact d.out _)).mp tp
    exact (ap (d.unique ha l e.symm)).elim
  have e := (last _ (d.mem p) (by rw [ef,l];exact d.out _)).mp tp
  exact d.unique l gz e
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Trio Apart Shut ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {m b g : MapV n}
variable {c : G.Coloring (Fin 2)} {i : Fin 2} {α : Type} {s t : α → Fin n}
private lemma changeColors_Root9 (h : Trio G D m b g) {T} (cl : ClosedAt G D m T) :
    Trio G D m (fun x => if T x then b x else g x) (fun x => if T x then g x else b x) := by
  have make {b g} (h : Trio G D m b g) :
      Loc G D (fun x => if T x then b x else g x) := by
    constructor
    · intro x hx
      split
      · exact h.r.adj x hx
      · exact h.s.adj x hx
    · intro x hx d
      by_cases a : T x
      · rw [if_pos a] at d ⊢
        rw [if_pos ((cl x hx _ d (h.r.adj x hx) (h.ab x hx)).mp a),h.r.rev x hx d]
      · rw [if_neg a] at d ⊢
        rw [if_neg (mt (cl x hx _ d (h.s.adj x hx) (h.ag x hx)).mpr a),h.s.rev x hx d]
  refine ⟨h.l,make h,make h.symm,?_,?_,?_,?_⟩
  · intro x hx; dsimp only; split <;> first | exact h.ab x hx | exact h.ag x hx
  · intro x hx; dsimp only; split <;> first | exact h.ab x hx | exact h.ag x hx
  · intro x hx; dsimp only; split <;> first | exact h.bg x hx | exact (h.bg x hx).symm
  · intro x hx y a
    have := h.all x hx y a
    split <;> tauto
lemma Bank.pair (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (h : Loc G D m) {a} (ha : ¬ Mark s t m a) :
    ∃! z, Paired G D s t m a z := by
  obtain ⟨b,g,k⟩ := localTrio c reg h
  rcases (k.all _ (d.mem a) _ (d.tip a)).resolve_left ha with l|l
  · obtain ⟨z,_,p,u⟩ := d.segment k l
    exact ⟨z,p,u⟩
  obtain ⟨z,_,p,u⟩ := d.segment k.symm l
  exact ⟨z,p,u⟩
lemma zero
    {a z} (ne : a ≠ z) (same : s a = s z) (ha : ¬ Mark s t m a) (hz : ¬ Mark s t m z) :
    Paired G D s t m a z := by
  refine ⟨ne,ha,hz,fun _ _ => ?_⟩
  rw [same]
lemma pairedSymm {a z} (p : Paired G D s t m a z) : Paired G D s t m z a :=
  ⟨p.1.symm,p.2.2.1,p.2.1,fun U k => (p.2.2.2 U k).symm⟩
def Divides (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (s t : α → Fin n)
    (m : MapV n) (R : α → Prop) : Prop :=
  (∀ a, Mark s t m a → ¬ R a) ∧
  ∀ a z, Paired G D s t m a z → (R a ↔ ¬ R z)
lemma Bank.divides (d : Bank c i D s t) (h : Trio G D m b g) :
    Divides G D s t m (Mark s t b) := by
  have ab (a) (ha : Mark s t m a) (hb : Mark s t b a) :=
    h.ab _ (d.mem a) (Eq.trans ha (Eq.symm hb))
  have bg (a) (ha : Mark s t b a) (hb : Mark s t g a) :=
    h.bg _ (d.mem a) (Eq.trans ha (Eq.symm hb))
  refine ⟨ab,fun a z p => ⟨?_,?_⟩⟩
  · intro l
    obtain ⟨v,hv,_,uniq⟩ := d.segment h l
    rw [uniq z p]
    exact fun k => bg v k hv
  · intro l
    have gg := ((h.all _ (d.mem z) _ (d.tip z)).resolve_left p.2.2.1).resolve_left l
    obtain ⟨v,hv,_,uniq⟩ := d.segment h.symm gg
    rw [uniq a (pairedSymm p)]
    exact hv
lemma Bank.recolor (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (hm : Loc G D m) {R : α → Prop} (dR : Divides G D s t m R) :
    ∃ b g, Trio G D m b g ∧ (∀ a, Mark s t b a ↔ R a) ∧ Divides G D s t b (Mark s t m) := by
  obtain ⟨b,g,h⟩ := localTrio c reg hm
  let T (x) := ∃ a, Mark s t b a ∧ R a ∧ Joined G D m (s a) x
  have cl : ClosedAt G D m T := by
    intro x hx y hy adj ne
    constructor
    · rintro ⟨a,ma,ra,u⟩
      exact ⟨a,ma,ra,fun U k => (u U k).trans (k x hx y hy adj ne)⟩
    · rintro ⟨a,ma,ra,u⟩
      exact ⟨a,ma,ra,fun U k => (u U k).trans (k x hx y hy adj ne).symm⟩
  have tb (a) (ma : Mark s t b a) : T (s a) ↔ R a := by
    constructor
    · rintro ⟨u,mu,ru,w⟩
      by_cases ua : u=a
      · exact ua ▸ ru
      have off (x) (mx : Mark s t b x) : ¬ Mark s t m x :=
        fun e => (d.divides h).1 x e mx
      exact (((d.divides h).2 u a ⟨ua,off u mu,off a ma,w⟩).mp mu ma).elim
    · exact fun ra => ⟨a,ma,ra,fun _ _ => Iff.rfl⟩
  have tg (a) (ma : Mark s t g a) : T (s a) ↔ ¬ R a := by
    obtain ⟨v,mv,p,_⟩ := d.segment h.symm ma
    exact (p.2.2.2 T cl).trans ((tb v mv).trans (dR.2 v a (pairedSymm p)))
  have flipped := changeColors_Root9 h cl
  refine ⟨_,_,flipped,?_,d.divides flipped.next⟩
  intro a
  by_cases used : Mark s t m a
  · exact iff_of_false ((d.divides flipped).1 a used) (dR.1 a used)
  have both (ba : Mark s t b a) (ga : Mark s t g a) :=
    h.bg _ (d.mem a) (Eq.trans ba (Eq.symm ga))
  rcases (h.all _ (d.mem a) _ (d.tip a)).resolve_left used with ba|ga
  · have nt : ¬ Mark s t g a := both ba
    simp only [Mark] at nt ⊢
    rw [tb a ba]
    split <;> tauto
  · have nt : ¬ Mark s t b a := fun e => both e ga
    simp only [Mark] at nt ⊢
    rw [tg a ga]
    split <;> tauto
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {m b g : MapV n}
variable {c : G.Coloring (Fin 2)} {i : Fin 2} {α : Type} [Fintype α] {s t : α → Fin n}
noncomputable def count (s t : α → Fin n) (m : MapV n) :=
  (Finset.univ.filter (Mark s t m)).card
lemma Bank.le (d : Bank c i D s t) (h : Trio G D m b g) : count s t b ≤ count s t g := by
  let L := Finset.univ.filter (Mark s t b)
  let R := Finset.univ.filter (Mark s t g)
  have ex (a : L) : ∃ z : R, Paired G D s t m a.val z.val := by
    obtain ⟨z,gz,p,_⟩ := d.segment h (Finset.mem_filter.mp a.property).2
    exact ⟨⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,gz⟩⟩,p⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y e
    have py := pairedSymm (hf y)
    rw [← e] at py
    obtain ⟨z,_,_,uniq⟩ := d.segment h.symm (Finset.mem_filter.mp (f x).property).2
    exact Subtype.ext ((uniq _ (pairedSymm (hf x))).trans (uniq _ py).symm)
  have bound := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,Fintype.card_coe] at bound
lemma Bank.triple (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (nine : Fintype.card α = 9) (hm : Loc G D m) : count s t m = 3 := by
  obtain ⟨b,g,h⟩ := localTrio c reg hm
  let num (k : MapV n) (a : α) : ℕ := if Mark s t k a then 1 else 0
  have cnt (k) : count s t k = ∑ a, num k a := Finset.card_filter _ _
  have one (a) : num m a + num b a + num g a = 1 := by
    have ab := (d.divides h).1 a
    have ag := (d.divides h.symm).1 a
    have bg := (d.divides h.next.symm).1 a
    have all : Mark s t m a ∨ Mark s t b a ∨ Mark s t g a := h.all _ (d.mem _) _ (d.tip _)
    unfold num
    split_ifs <;> first | decide | tauto
  have total : count s t m + count s t b + count s t g = 9 := by
    rw [cnt,cnt,cnt,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp [one,nine]
  have := d.le h
  have := d.le h.symm
  have := d.le h.next
  have := d.le h.next.symm
  omega
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W D : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
abbrev FiveIndex := Fin 5
abbrev Nine := J ⊕ FiveIndex
abbrev label (A : J → Fin n) (L : FiveIndex → Fin n) := Sum.elim A L
noncomputable def boundary (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :=
  (D ×ˢ Dᶜ).filter (fun z => G.Adj z.1 z.2)
lemma crosses {x y} : (x,y) ∈ boundary G D ↔ x ∈ D ∧ y ∉ D ∧ G.Adj x y := by
  simp [boundary,and_assoc]
lemma Panel.nine (h : Panel c i j S X Y F P) : (boundary G (X ∪ Y)).card = 9 := by
  rw [← show Force.cut G (X ∪ Y) = 9 from h.shore.edges]
  unfold boundary Force.cut
  rw [Finset.card_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter,← Set.ncard_coe_finset]
  congr 1
  ext z
  simp [and_comm]
lemma Panel.bank (h : Panel c i j S X Y F P)
    {A L : FiveIndex → Fin n} (mem : ∀ k, A k ∈ Y)
    (out : ∀ k, L k ∉ X ∪ Y) (adj : ∀ k, G.Adj (A k) (L k))
    (fresh : ∀ k, L k ∉ S) (inj : Function.Injective fun k => (A k,L k)) :
    Bank c j (X ∪ Y) (label P A) (label F L) := by
  have one (u) : label P A u ∈ Y := by cases u;exact h.src _;exact mem _
  have two (u) : label F L u ∉ X ∪ Y := by cases u;exact h.avoid _;exact out _
  have three (u) : G.Adj (label P A u) (label F L u) := by cases u;exact (h.adj _).symm;exact adj _
  let f := fun u => (label P A u,label F L u)
  have unique : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (h.sep (congrArg Prod.fst e))
    · have eq : F a = L b := congrArg Prod.snd e
      exact (fresh b (eq ▸ h.face _)).elim
    · have eq : F b = L a := congrArg Prod.snd e.symm
      exact (fresh a (eq ▸ h.face _)).elim
    · exact congrArg Sum.inr (inj e)
  have eq : Finset.univ.image f = boundary G (X ∪ Y) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
      exact crosses.mpr ⟨Finset.mem_union_right _ (one k),two k,three k⟩
    rw [h.nine,Finset.card_image_of_injective _ unique,Finset.card_univ,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin]
  refine ⟨fun u => Finset.mem_union_right _ (one u),two,three,fun u => (h.shore.other _ (one u)).2,
    fun _ _ e g => unique (Prod.ext e g),?_⟩
  intro x hx y hy e
  have a := crosses.mpr (show x ∈ X ∪ Y ∧ y ∉ X ∪ Y ∧ G.Adj x y from ⟨hx,hy,e⟩)
  rw [← eq] at a
  obtain ⟨u,_,d⟩ := Finset.mem_image.mp a
  exact ⟨u,congrArg Prod.fst d.symm,congrArg Prod.snd d.symm⟩
lemma Model.network (m : Model c i j S X Y Z W F B P Q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    ∃ (A L : FiveIndex → Fin n),
      Bank c j (X ∪ Y) (label P A) (label F L) ∧ Bank c i (Z ∪ W) (label Q L) (label B A) ∧
      (∀ k, A k ∈ Y ∧ L k ∈ W) := by
  let E := Finset.univ.image fun a => (P a,F a)
  have fe : E ⊆ boundary G (X ∪ Y) := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact crosses.mpr ⟨Finset.mem_union_right _ (m.l.src a),m.l.avoid a,(m.l.adj a).symm⟩
  have ce : E.card = 4 := by
    unfold E
    rw [Finset.card_image_of_injective _ (fun x y h => m.l.sep (congrArg Prod.fst h)),
      Finset.card_univ,Fintype.card_fin]
  let T := boundary G (X ∪ Y) \ E
  have ct : T.card = 5 := by
    unfold T
    rw [Finset.card_sdiff_of_subset fe,m.l.nine,ce]
  let f : FiveIndex ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe,ct,Fintype.card_fin])
  let A := fun k => (f k).val.1
  let L := fun k => (f k).val.2
  have edge (k) : (A k,L k) ∈ boundary G (X ∪ Y) := (Finset.mem_sdiff.mp (f k).property).1
  have src (k) : A k ∈ Y := by
    obtain ⟨a,b,e⟩ := crosses.mp (edge k)
    exact (Finset.mem_union.mp a).resolve_left fun x =>
      b (Finset.mem_union_right _ (m.l.shore.all _ x _ e))
  have dst (k) : L k ∈ W := by
    obtain ⟨a,b,e⟩ := crosses.mp (edge k)
    have no : L k ∉ S := by
      intro h
      obtain ⟨u,p,q⟩ := m.occurs reg h (src k) e.symm
      exact (Finset.mem_sdiff.mp (f k).property).2 (Finset.mem_image.mpr
        ⟨u,Finset.mem_univ _,Prod.ext p.symm q.symm⟩)
    have v := Finset.mem_compl.mpr no
    rw [← m.cover,Finset.mem_union] at v
    exact (Finset.mem_union.mp (v.resolve_left b)).resolve_left fun z =>
      Finset.disjoint_left.mp m.dis a (Finset.mem_union_right _ (m.r.shore.all _ z _ e.symm))
  have adj (k) := (crosses.mp (edge k)).2.2
  have inj : Function.Injective (fun k => (A k,L k)) :=
    fun _ _ h => f.injective (Subtype.ext h)
  exact ⟨A,L,m.l.bank src (fun k => (crosses.mp (edge k)).2.1) adj
    (fun k => Finset.mem_compl.mp (m.r.shore.other _ (dst k)).1) inj,
    m.r.bank dst (fun k => Finset.disjoint_left.mp m.dis (crosses.mp (edge k)).1)
      (fun k => (adj k).symm) (fun k => Finset.mem_compl.mp (m.l.shore.other _ (src k)).1)
      (fun _ _ h => inj (congrArg Prod.swap h)),fun k => ⟨src k,dst k⟩⟩
noncomputable def exterior (r : Pole → Fin n) (p : Cell → Fin n) :=
  (Finset.univ.image r ∪ Finset.univ.image p)ᶜ
lemma Exterior.bank {r : Pole → Fin n} {p q : Cell → Fin n} (h : Exterior c i j r p q)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    Bank c i (exterior r p) q p := by
  have mem (a) : q a ∈ exterior r p := by
    apply Finset.mem_compl.mpr
    intro m
    rcases Finset.mem_union.mp m with l|l
    · obtain ⟨u,_,e⟩ := Finset.mem_image.mp l
      exact h.fresh u a e
    · obtain ⟨u,_,e⟩ := Finset.mem_image.mp l
      exact h.ne ((h.cq a).symm.trans ((congrArg c e.symm).trans (h.cp u)))
  have off (a) : p a ∉ exterior r p := fun l => Finset.mem_compl.mp l
    (Finset.mem_union_right _ (Finset.mem_image_of_mem p (Finset.mem_univ a)))
  have far (a) : r a ∉ exterior r p := fun l => Finset.mem_compl.mp l
    (Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ a)))
  refine ⟨mem,off,fun a => (h.tip a).symm,h.cq,fun _ _ e _ => h.iq e,?_⟩
  intro x hx y hy e
  unfold exterior at hy
  rw [Finset.mem_compl,not_not,Finset.mem_union] at hy
  rcases hy with l|l
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp l
    obtain ⟨t,rfl⟩ := h.toGrid.branch reg e.symm
    exact (off _ hx).elim
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp l
  rcases h.all a _ e.symm with eq|rfl|rfl
  · exact ⟨_,eq,rfl⟩
  · exact (far _ hx).elim
  · exact (far _ hx).elim
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole)
open Force (Optimal First Round ShortestSplit)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W D : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
lemma Bank.extend {α : Type} {s t : α → Fin n} (d : Bank c i D s t)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {x y} (src : s x ≠ s y) (dst : t x ≠ t y) :
    ∃ m, Whole G m ∧ Loc G D m ∧ Mark s t m x ∧ Mark s t m y := by
  obtain ⟨m,h,u,v⟩ :=
    Five.extend_two c i reg big (d.col x) (d.col y) (d.tip x) (d.tip y) src dst
  exact ⟨m,h,⟨fun z _ => h.adj z,fun z _ _ => h.rev z⟩,u,v⟩
lemma Bank.heavy {α : Type} {s t : α → Fin n} (d : Bank c i (X ∪ Y) s t)
    {x y} (ne : x ≠ y) (eq : s x = s y) : attached G X Y (s x) := by
  have far : t x ≠ t y := fun h => ne (d.inj _ _ eq h)
  have sub : ({t x,t y} : Set (Fin n)) ⊆ G.neighborSet (s x) \ (↑(X ∪ Y) : Set (Fin n)) := by
    rintro u (rfl|rfl)
    · exact ⟨d.tip x,d.out x⟩
    · exact ⟨by rw [eq]; exact d.tip y,d.out y⟩
  have bound := Set.ncard_le_ncard sub
  rw [Set.ncard_pair far] at bound
  exact bound
def GridCase (c : G.Coloring (Fin 2)) : Prop :=
  ∃ i j r p q, Exterior c i j r p q ∧ Bank c i (exterior r p) q p ∧
    ∀ a b, a ≠ b → ∃ m, Whole G m ∧ Loc G (exterior r p) m ∧ Mark q p m a ∧ Mark q p m b
structure Network (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S X Y Z W : Finset (Fin n)) (F B P Q : J → Fin n) (A L : FiveIndex → Fin n) : Prop
    extends Model c i j S X Y Z W F B P Q where
  opt : Optimal G c i j S X Z
  tie : First G c i j S X Z
  left : Bank c j (X ∪ Y) (label P A) (label F L)
  right : Bank c i (Z ∪ W) (label Q L) (label B A)
  links : ∀ k, A k ∈ Y ∧ L k ∈ W
  flex : Flexible G X Y P
  shared : ∀ k u, k ≠ u → A k = A u → ∃ a, A k = P a
  pin : ∃ a, (∀ k, P a ≠ A k) ∧ ∃ m, Loc G (X ∪ Y) m ∧
    ∀ z, Mark (label P A) (label F L) m z ↔ ∃ b, b ≠ a ∧ z = .inl b
  free : ∃ b, ∀ k, Q b ≠ L k
def OpenCase (c : G.Coloring (Fin 2)) : Prop :=
  ∃ i j S X Y Z W F B P Q A L, Network c i j S X Y Z W F B P Q A L
theorem reduce (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (good : Good G) (strong : Five.SixCut G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) (nh : NoHex G)
    (sh : ShortestSplit G c) (eight : Round G 8) : GridCase c ∨ OpenCase c := by
  obtain ⟨i,j,S,X,Y,Z,W,F,B,P,Q,h,opt,tie⟩ := present reg (three reg big good sh eight)
  rcases h.alternative reg sq strong with ⟨k,l,r,p,g⟩|⟨⟨a,ha⟩,b,hb⟩
  · obtain ⟨q,d⟩ := g.outer reg sq nh
    have e := d.bank reg
    exact Or.inl ⟨_,_,_,_,_,d,e,fun _ _ ne => e.extend reg big (d.iq.ne ne) (d.ip.ne ne)⟩
  obtain ⟨A,L,u,v,links⟩ := h.network reg
  have flex := h.flexible reg opt tie
  refine Or.inr ⟨i,j,S,X,Y,Z,W,F,B,P,Q,A,L,h,opt,tie,u,v,links,flex,?_,?_,?_⟩
  · intro k z ne eq
    have heavy : attached G X Y (A k) := u.heavy
      (show (Sum.inr k : Nine) ≠ .inr z from fun e => ne (Sum.inr.inj e)) eq
    have mem : A k ∈ feet P := Classical.byContradiction fun no =>
      h.l.not_shared reg flex _ (Finset.mem_sdiff.mpr ⟨(links k).1,no⟩) heavy
    obtain ⟨a,_,e⟩ := Finset.mem_image.mp mem
    exact ⟨a,e.symm⟩
  · obtain ⟨x,hx,xp⟩ := h.l.internal reg ha
    obtain ⟨m,loc,sel,_⟩ := h.l.matchingAt hx (flex _ hx) xp
    refine ⟨a,fun k e => ha (u.heavy (show (Sum.inl a : Nine) ≠ .inr k by simp) e),m,loc,?_⟩
    intro z
    constructor
    · intro mz
      obtain ⟨p,ne,s,t⟩ := (sel _ (u.mem z) _ (u.out z)).mp mz
      exact ⟨p,ne,u.inj _ _ s t⟩
    · rintro ⟨p,ne,rfl⟩
      exact (sel _ (u.mem (.inl p)) _ (u.out (.inl p))).mpr ⟨p,ne,rfl,rfl⟩
  · exact ⟨b,fun k e => hb (v.heavy (show (Sum.inl b : Nine) ≠ .inr k by simp) e)⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y : Finset (Fin n)} {i j : Fin 2} {F P : J → Fin n}
lemma Panel.augment (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {a b} (ha : a ∈ Y) (hb : b ∈ Y) (ne : a ≠ b) :
    ∃ f : ↥(insert a X) ≃ ↥(Y \ {a,b} : Finset (Fin n)), ∀ z,
      if z.val=a then ∃ w ∉ X ∪ Y, G.Adj (f z).val w else G.Adj z.val (f z).val := by
  let L := insert a X
  let R := Y \ {a,b}
  have nx := Finset.disjoint_right.mp h.dis ha
  have pair : ({a,b} : Finset (Fin n)) ⊆ Y :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have size : L.card = R.card := by
    unfold L R
    rw [Finset.card_insert_of_notMem nx, Finset.card_sdiff_of_subset pair,
      Finset.card_pair ne,h.shore.card]
    omega
  have sm : (X ∪ Y).card + 2 ≤ n := by
    have le : X ∪ Y ⊆ Sᶜ := Finset.union_subset
      (fun x hx => (h.shore.away x hx).1) (fun y hy => (h.shore.other y hy).1)
    have bound := Finset.card_le_card le
    rw [Finset.card_compl,Fintype.card_fin,h.sz] at bound
    have p := Finset.card_le_univ S
    rw [h.sz,Fintype.card_fin] at p
    omega
  let edge (z : L) (y : R) :=
    if z.val=a then ∃ w ∉ X ∪ Y, G.Adj y.val w else G.Adj z.val y.val
  have hall (U : Finset L) : U.card ≤ (Finset.univ.filter fun y : R => ∃ z ∈ U, edge z y).card := by
    let V := Finset.univ.filter fun y : R => ∃ z ∈ U, edge z y
    let A := U.image Subtype.val
    let B := V.image Subtype.val
    have al : A ⊆ L := by
      intro u hu
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hu
      exact z.property
    have br : B ⊆ R := by
      intro u hu
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hu
      exact z.property
    have ca : A.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    have cb : B.card = V.card := Finset.card_image_of_injective _ Subtype.val_injective
    have reach (x) (hx : x ∈ A) (y) (hy : y ∈ R)
        (e : if x=a then ∃ w ∉ X ∪ Y, G.Adj y w else G.Adj x y) : y ∈ B := by
      obtain ⟨z,mz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨⟨y,hy⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,mz,e⟩,rfl⟩
    change U.card ≤ V.card
    by_cases has : a ∈ A
    · have low : (R \ B).card ≤ (L \ A).card := by
        by_cases non : (R \ B).Nonempty
        · have ly (y) (hy : y ∈ R \ B) := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
          have row (x) (hx : x ∈ L \ A) : x ∈ X := by
            obtain ⟨l,r⟩ := Finset.mem_sdiff.mp hx
            exact (Finset.mem_insert.mp l).resolve_left (fun e => r (e.symm ▸ has))
          have support (y) (hy : y ∈ R \ B) (x) (e : G.Adj y x) : x ∈ L \ A := by
            obtain ⟨hyr,out⟩ := Finset.mem_sdiff.mp hy
            have xy : x ∈ X ∪ Y := Classical.byContradiction fun miss =>
              out (reach _ has _ hyr (by rw [if_pos rfl]; exact ⟨x,miss,e⟩))
            have vx := (Finset.mem_union.mp xy).resolve_right (fun k =>
              c.valid e ((h.shore.other _ (ly _ hy)).2.trans (h.shore.other _ k).2.symm))
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem vx,fun k => out (reach _ k _ hyr ?_)⟩
            rw [if_neg (show x ≠ a from fun eq => nx (eq ▸ vx))]
            exact e.symm
          have s : (R \ B) ∪ (L \ A) ⊆ X ∪ Y := Finset.union_subset
            (fun _ z => Finset.mem_union_right _ (ly _ z)) (fun _ z => Finset.mem_union_left _ (row _ z))
          have k := gain c j reg big (fun _ z => (h.shore.other _ (ly _ z)).2)
            (fun _ z eq => h.ne ((h.shore.away _ (row _ z)).2.1.symm.trans eq)) support non
            ((Nat.add_le_add_right (Finset.card_le_card s) 2).trans sm)
          omega
        · simp [Finset.not_nonempty_iff_eq_empty.mp non]
      have := Finset.card_sdiff_add_card_eq_card br
      have := Finset.card_sdiff_add_card_eq_card al
      omega
    · by_cases non : A.Nonempty
      · have row (x) (hx : x ∈ A) : x ∈ X :=
          (Finset.mem_insert.mp (al hx)).resolve_left fun e => has (e ▸ hx)
        have cols : B ∪ {a,b} ⊆ Y := Finset.union_subset (br.trans Finset.sdiff_subset) pair
        have support (x) (hx : x ∈ A) (y) (e : G.Adj x y) : y ∈ B ∪ {a,b} := by
          by_cases p : y ∈ ({a,b} : Finset (Fin n))
          · exact Finset.mem_union_right _ p
          refine Finset.mem_union_left _ (reach _ hx _ (Finset.mem_sdiff.mpr
            ⟨h.shore.all _ (row _ hx) _ e,p⟩) ?_)
          rwa [if_neg (show x ≠ a from fun eq => has (eq ▸ hx))]
        have s := Finset.union_subset_union (show A ⊆ X from fun _ z => row _ z) cols
        have k := gain c i reg big (fun _ z => (h.shore.away _ (row _ z)).2.1)
          (fun _ z eq => h.ne (eq.symm.trans (h.shore.other _ (cols z)).2)) support non
          ((Nat.add_le_add_right (Finset.card_le_card s) 2).trans sm)
        have bound := Finset.card_union_le B ({a,b} : Finset (Fin n))
        rw [Finset.card_pair ne] at bound
        omega
      rw [← ca, Finset.not_nonempty_iff_eq_empty.mp non]
      simp
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,size]⟩),hf⟩
lemma Panel.extend (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {a b u v} (ha : a ∈ Y) (hb : b ∈ Y) (ne : a ≠ b)
    (au : G.Adj a u) (bv : G.Adj b v) (ou : u ∉ X ∪ Y) (ov : v ∉ X ∪ Y) :
    ∃ m, Loc G (X ∪ Y) m ∧ m a = u ∧ m b = v := by
  obtain ⟨f,adj⟩ := h.augment reg big ha hb ne
  let L := insert a X
  let R := Y \ {a,b}
  let l : L := ⟨a,Finset.mem_insert_self _ _⟩
  have g := adj l
  rw [if_pos (show l.val=a from rfl)] at g
  obtain ⟨w,off,e⟩ := g
  let m := fun x => if hx : x ∈ X then (f ⟨x,Finset.mem_insert_of_mem hx⟩).val else
    if r : x ∈ R then
      if (f.symm ⟨x,r⟩).val=a then w else (f.symm ⟨x,r⟩).val
    else if x=a then u else v
  have row (z : L) (za : z.val ≠ a) : G.Adj z.val (m z.val) ∧ m z.val = (f z).val := by
    have mem := (Finset.mem_insert.mp z.property).resolve_left za
    have p := adj z
    rw [if_neg za] at p
    have eq : m z.val = (f z).val := by simp [m,mem]
    exact ⟨by rw [eq]; exact p,eq⟩
  have col (y : R) : m y.val = if (f.symm y).val=a then w else (f.symm y).val := by
    have no := Finset.disjoint_right.mp h.dis (Finset.mem_sdiff.mp y.property).1
    simp [m,no,y.property]
  have ma : m a = u := by simp [m,R,Finset.disjoint_right.mp h.dis ha]
  have mb : m b = v := by simp [m,R,Finset.disjoint_right.mp h.dis hb,ne.symm]
  have ok (x) (hx : x ∈ X ∪ Y) : G.Adj x (m x) ∧ (m x ∈ X ∪ Y → m (m x) = x) := by
    by_cases hX : x ∈ X
    · let z : L := ⟨x,Finset.mem_insert_of_mem hX⟩
      have za : z.val ≠ a := fun e => Finset.disjoint_right.mp h.dis ha (e ▸ (show z.val ∈ X from hX))
      refine ⟨(row z za).1,fun _ => ?_⟩
      change m (m z.val) = z.val
      rw [(row z za).2,col,f.symm_apply_apply,if_neg za]
    by_cases hr : x ∈ R
    · let y : R := ⟨x,hr⟩
      change G.Adj y.val (m y.val) ∧ (m y.val ∈ X ∪ Y → m (m y.val) = y.val)
      rw [col]
      split
      · rename_i eq
        have eq' : l = f.symm y := Subtype.ext eq.symm
        rw [eq',f.apply_symm_apply] at e
        exact ⟨e,fun k => (off k).elim⟩
      · rename_i p
        obtain ⟨step,eq⟩ := row (f.symm y) p
        rw [f.apply_symm_apply] at eq
        rw [eq] at step
        exact ⟨step.symm,fun _ => eq⟩
    have mem : x ∈ ({a,b} : Finset (Fin n)) := Classical.byContradiction fun k =>
      hr (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left hX,k⟩)
    rw [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with rfl|rfl
    · rw [ma]
      exact ⟨au,fun k => (ou k).elim⟩
    · rw [mb]
      exact ⟨bv,fun k => (ov k).elim⟩
  exact ⟨m,⟨fun _ h => (ok _ h).1,fun _ h => (ok _ h).2⟩,ma,mb⟩
end Octagon

namespace Octagon
open SimpleGraph Classical Finset
open Hexagon (Loc MapV Trio Shut)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {m b : MapV n}
variable {c : G.Coloring (Fin 2)} {i : Fin 2} {α : Type} {s t : α → Fin n}
lemma Bank.exchange (d : Bank c i D s t) (hm : Loc G D m) (hb : Loc G D b)
    {a} (ma : Mark s t m a) (ba : ¬ Mark s t b a) :
    ∃ z, Mark s t b z ∧ ¬ Mark s t m z ∧ ∃ k, Loc G D k ∧
      ∀ p, Mark s t k p ↔ p = z ∨ (p ≠ a ∧ Mark s t m p) := by
  let turn (u v : MapV n) := fun x => if c x = i then v x else u x
  have inv {u v} (hu : Loc G D u) (hv : Loc G D v) (x) (hx : x ∈ D)
      (w : turn u v x ∈ D) : turn v u (turn u v x) = x := by
    unfold turn at *
    split at w <;> rename_i eq
    · have ne := c.valid (hv.adj x hx)
      rw [if_pos eq,if_neg (show c (v x) ≠ i by omega)]
      exact hv.rev x hx w
    · have ne := c.valid (hu.adj x hx)
      rw [if_neg eq,if_pos (show c (u x) = i by omega)]
      exact hu.rev x hx w
  have out {u p} (h : Mark s t u p) : turn b u (s p) ∉ D := by
    rw [show turn b u (s p) = u (s p) from if_pos (d.col p),show u _ = _ from h]
    exact d.out _
  obtain ⟨T,y,f,r,first,hy,off,last⟩ :=
    Hexagon.chain D _ _ (inv hm hb) (inv hb hm) _ (d.mem _) (out ma)
  have edge : G.Adj y (turn m b y) := by
    unfold turn
    split
    · exact hb.adj _ hy
    · exact hm.adj _ hy
  obtain ⟨z,rfl,eq⟩ := d.cover _ hy _ off edge
  have bz : Mark s t b z := Eq.trans (Eq.symm (show turn m b (s z) = b (s z) from if_pos (d.col z))) eq
  have tz := (last _ hy off).mpr rfl
  have ft {p} (h : Mark s t m p) : T (s p) ↔ p = a :=
    (first _ (d.mem p) (out h)).trans ⟨d.unique h ma,fun e => congrArg s e⟩
  have lt {p} (h : Mark s t b p) : T (s p) ↔ p = z := by
    have q : turn m b (s p) ∉ D := by
      rw [show turn m b (s p) = b (s p) from if_pos (d.col p),show b _ = _ from h]
      exact d.out _
    exact (last _ (d.mem p) q).trans ⟨d.unique h bz,fun e => congrArg s e⟩
  have mz : ¬ Mark s t m z := fun h => ba ((ft h).mp tz ▸ bz)
  have shut {u v} (p : Shut D (turn u v) T) (q : Shut D (turn v u) T) : Shut D v T := by
    intro x hx mem
    by_cases test : c x = i
    · rw [← show turn u v x = v x from if_pos test] at mem ⊢
      exact p x hx mem
    rw [← show turn v u x = v x from if_neg test] at mem ⊢
    exact q x hx mem
  let k := fun x => if T x then b x else m x
  refine ⟨z,bz,mz,k,⟨?_,?_⟩,?_⟩
  · intro x hx
    unfold k
    split
    · exact hb.adj _ hx
    · exact hm.adj _ hx
  · intro x hx mem
    unfold k at *
    by_cases h : T x
    · rw [if_pos h] at mem ⊢
      rw [if_pos ((shut f r x hx mem).mp h),hb.rev x hx mem]
    rw [if_neg h] at mem ⊢
    rw [if_neg (mt (shut r f x hx mem).mpr h),hm.rev x hx mem]
  · intro p
    have kb : Mark s t k p ↔ if T (s p) then Mark s t b p else Mark s t m p := by
      unfold Mark k; split <;> simp
    rw [kb]
    split <;> rename_i h
    · exact ⟨fun g => .inl ((lt g).mp h),fun e => e.elim (fun l => l.symm ▸ bz)
        (fun l => (l.1 ((ft l.2).mp h)).elim)⟩
    exact ⟨fun g => .inr ⟨mt (ft g).mpr h,g⟩,fun e =>
      (e.resolve_left (mt (fun l => show T (s p) from l.symm ▸ tz) h)).2⟩
variable [Fintype α]
lemma Bank.seven (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (nine : Fintype.card α = 9) (hm : Loc G D m) (U : Finset α) (sz : 7 ≤ U.card) :
    ∃ k, Loc G D k ∧ count s t k = 3 ∧ ∀ x, Mark s t k x → x ∈ U := by
  obtain ⟨b,g,h⟩ := localTrio c reg hm
  by_contra fail
  have pick {k} (hk : Loc G D k) : ∃ x ∈ Uᶜ, Mark s t k x := by
    by_contra! no
    exact fail ⟨k,hk,d.triple reg nine hk,fun x a =>
      Classical.byContradiction fun p => no x (mem_compl.mpr p) a⟩
  obtain ⟨x,hx,a⟩ := pick hm
  obtain ⟨y,hy,l⟩ := pick h.r
  obtain ⟨z,hz,r⟩ := pick h.s
  have xy : x ≠ y := by rintro rfl; exact h.ab _ (d.mem _) (Eq.trans a (Eq.symm l))
  have xz : x ≠ z := by rintro rfl; exact h.ag _ (d.mem _) (Eq.trans a (Eq.symm r))
  have yz : y ≠ z := by rintro rfl; exact h.bg _ (d.mem _) (Eq.trans l (Eq.symm r))
  have sub : ({x,y,z} : Finset α) ⊆ Uᶜ := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have bound := card_le_card sub
  rw [card_compl,show ({x,y,z} : Finset α).card = 3 by simp [xy,xz,yz]] at bound
  omega
lemma Bank.closure (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (nine : Fintype.card α = 9) (hm : Loc G D m) (hb : Loc G D b)
    {u v x y : α} (hu : Mark s t m u) (hv : Mark s t m v)
    (sel : ∀ p, Mark s t b p → p = u ∨ p = x ∨ p = y) :
    ∃ k, Loc G D k ∧ Mark s t k u ∧ Mark s t k v ∧ (Mark s t k x ∨ Mark s t k y) := by
  obtain ⟨a,ma,au,av⟩ : ∃ a, Mark s t m a ∧ a ≠ u ∧ a ≠ v := by
    by_contra! h
    have sub : univ.filter (Mark s t m) ⊆ ({u,v} : Finset α) := by
      intro p hp
      rw [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (h p (mem_filter.mp hp).2)
    have bound := card_le_card sub
    have size := d.triple reg nine hm
    unfold count at size
    have := card_insert_le u ({v} : Finset α)
    rw [card_singleton] at this
    omega
  by_cases ba : Mark s t b a
  · exact ⟨m,hm,hu,hv,((sel _ ba).resolve_left au).imp (fun (e : a = x) => e ▸ ma) (fun (e : a = y) => e ▸ ma)⟩
  obtain ⟨z,bz,mz,k,hk,e⟩ := d.exchange hm hb ma ba
  have pick := (sel _ bz).resolve_left (fun f => mz (f.symm ▸ hu))
  have g : Mark s t k z := (e _).mpr (.inl rfl)
  exact ⟨k,hk,(e _).mpr (.inr ⟨au.symm,hu⟩),(e _).mpr (.inr ⟨av.symm,hv⟩),
    pick.imp (fun (l : z = x) => l ▸ g) (fun (l : z = y) => l ▸ g)⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good Whole ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W D : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
variable {A L : FiveIndex → Fin n} {m b f : MapV n}
structure Harness (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S X Y Z W : Finset (Fin n)) (F B P Q : J → Fin n) (A L : FiveIndex → Fin n) : Prop
    extends Model c i j S X Y Z W F B P Q where
  left : Bank c j (X ∪ Y) (label P A) (label F L)
  right : Bank c i (Z ∪ W) (label Q L) (label B A)
  reg : ∀ x, (G.neighborSet x).ncard = 3
lemma Harness.flip (h : Harness c i j S X Y Z W F B P Q A L) :
    Harness c j i S Z W X Y B F Q P L A := ⟨h.toModel.reverse,h.right,h.left,h.reg⟩
lemma Harness.cases (h : Harness c i j S X Y Z W F B P Q A L) (x : Fin n) :
    x ∈ X ∪ Y ∨ x ∈ Z ∪ W ∨ (∃ a, x = F a) ∨ ∃ b, x = B b := by
  by_cases hx : x ∈ S
  · exact Or.inr (Or.inr (h.ring.all x hx))
  have mem := Finset.mem_compl.mpr hx
  rw [← h.cover] at mem
  exact Or.imp_right Or.inl (Finset.mem_union.mp mem)
lemma Harness.ne (h : Harness c i j S X Y Z W F B P Q A L) (a b) : F a ≠ B b := by
  intro k
  exact h.l.ne ((h.ring.ca a).symm.trans ((congrArg c k).trans (h.ring.cb b)))
lemma Harness.install (h : Harness c i j S X Y Z W F B P Q A L) {α : Type}
    (l r : Fin n → α) (a b : J → α) :
    ∃ f : Fin n → α, (∀ x ∈ X ∪ Y, f x = l x) ∧ (∀ x ∈ Z ∪ W, f x = r x) ∧
      (∀ k, f (F k) = a k) ∧ (∀ k, f (B k) = b k) := by
  let f (x : Fin n) := if x ∈ X ∪ Y then l x else if x ∈ Z ∪ W then r x else
    if u : ∃ k, x = F k then a u.choose else
    if v : ∃ k, x = B k then b v.choose else l x
  have no (x) (hx : x ∈ S) : x ∉ X ∪ Y ∧ x ∉ Z ∪ W := by
    have := Finset.disjoint_right.mp (show Disjoint ((X ∪ Y) ∪ (Z ∪ W)) S by
      rw [h.cover]; exact disjoint_compl_left) hx
    simpa [not_or,and_assoc] using this
  refine ⟨f,fun x hx => if_pos hx,?_,?_,?_⟩
  · intro x hx
    unfold f
    rw [if_neg (Finset.disjoint_right.mp h.dis hx),if_pos hx]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.ma k)
    have z : ∃ j, F k = F j := ⟨k,rfl⟩
    unfold f
    rw [if_neg l',if_neg r',dif_pos z,← h.ring.ia z.choose_spec]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.mb k)
    have z : ∃ j, B k = B j := ⟨k,rfl⟩
    have v : ¬ ∃ j, B k = F j := fun ⟨j,w⟩ => h.ne j k w.symm
    unfold f
    rw [if_neg l',if_neg r',dif_neg v,dif_pos z,← h.ring.ib z.choose_spec]
lemma Harness.sp (h : Harness c i j S X Y Z W F B P Q A L) (a) : P a ∈ X ∪ Y :=
  h.left.mem (.inl a)
lemma Harness.lk (h : Harness c i j S X Y Z W F B P Q A L) (a) : A a ∈ X ∪ Y :=
  h.left.mem (.inr a)
lemma Harness.notFace (h : Harness c i j S X Y Z W F B P Q A L) (a b) : P a ≠ B b :=
  fun eq => Finset.mem_compl.mp (h.l.shore.other _ (h.l.src a)).1 (eq.symm ▸ h.ring.mb b)
lemma Harness.neighbors (h : Harness c i j S X Y Z W F B P Q A L) (a) {x} (adj : G.Adj (F a) x) :
    x = P a ∨ ∃ b, Near a b ∧ x = B b := by
  obtain ⟨b,z,ba,za,zb⟩ : ∃ b z : J, Near a b ∧ Near a z ∧ z ≠ b :=
    (by decide : ∀ a : J, ∃ b z : J, Near a b ∧ Near a z ∧ z ≠ b) a
  have s : ({P a,B b,B z} : Set (Fin n)) ⊆ G.neighborSet (F a) := by
    rintro y (rfl|rfl|rfl)
    · exact h.l.adj a
    · exact h.ring.adj _ _ ba
    · exact h.ring.adj _ _ za
  have eq := Set.eq_of_subset_of_ncard_le s (by
    rw [h.reg,Set.ncard_eq_three.mpr ⟨_,_,_,h.notFace a b,h.notFace a z,
      h.ring.ib.ne zb.symm,rfl⟩])
  have mem : x ∈ ({P a,B b,B z} : Set (Fin n)) := eq.symm ▸
    (show x ∈ G.neighborSet (F a) from adj)
  rcases mem with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_,ba,rfl⟩
  · exact Or.inr ⟨_,za,rfl⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good Whole ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W D : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
variable {A L : FiveIndex → Fin n} {m b f : MapV n}
variable {l r : Nine → Prop} {p q : J → J}
def Tagged (P : J → Fin n) (A : FiveIndex → Fin n) (F : J → Fin n)
    (L : FiveIndex → Fin n) (m : MapV n) (l : Nine → Prop) :=
  ∀ z, Mark (label P A) (label F L) m z ↔ l z
structure Wiring (l r : Nine → Prop) (p q : J → J) : Prop where
  agree : ∀ k, l (.inr k) ↔ r (.inr k)
  fwd : ∀ a, ¬ l (.inl a) → Near a (p a) ∧ ¬ r (.inl (p a)) ∧ q (p a) = a
  back : ∀ a, ¬ r (.inl a) → Near a (q a) ∧ ¬ l (.inl (q a)) ∧ p (q a) = a
lemma Wiring.symm (w : Wiring l r p q) : Wiring r l q p :=
  ⟨fun k => (w.agree k).symm,w.back,w.fwd⟩
structure Arranged (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n))
    (F B P : J → Fin n) (A L : FiveIndex → Fin n) (m : MapV n)
    (l : Nine → Prop) (p : J → J) (f : MapV n) : Prop where
  loc : Loc G (X ∪ Y) m
  mark : Tagged P A F L m l
  same : ∀ x ∈ X ∪ Y, f x = m x
  spoke : ∀ a, l (.inl a) → f (F a) = P a
  face : ∀ a, ¬ l (.inl a) → f (F a) = B (p a)
lemma Arranged.interior (u : Arranged G X Y F B P A L m l p f) (v : Arranged G Z W B F Q L A b r q f)
    (h : Harness c i j S X Y Z W F B P Q A L) (w : Wiring l r p q)
    (x) (hx : x ∈ X ∪ Y) : G.Adj x (f x) ∧ f (f x) = x := by
  rw [u.same x hx]
  refine ⟨u.loc.adj x hx,?_⟩
  by_cases internal : m x ∈ X ∪ Y
  · rw [u.same _ internal,u.loc.rev x hx internal]
  obtain ⟨t,rfl,ht⟩ := h.left.cover x hx _ internal (u.loc.adj x hx)
  have a := (u.mark t).mp ht
  rw [ht]
  rcases t with k|k
  · exact u.spoke k a
  · have g := (v.mark (.inr k)).mpr ((w.agree k).mp a)
    exact (v.same _ (h.flip.lk k)).trans g
lemma Arranged.outer (u : Arranged G X Y F B P A L m l p f) (v : Arranged G Z W B F Q L A b r q f)
    (h : Harness c i j S X Y Z W F B P Q A L) (w : Wiring l r p q) (a) :
    G.Adj (F a) (f (F a)) ∧ f (f (F a)) = F a := by
  by_cases k : l (.inl a)
  · rw [u.spoke a k,u.same _ (h.sp a)]
    exact ⟨h.l.adj a,(u.mark (.inl a)).mpr k⟩
  · obtain ⟨ne,no,rev⟩ := w.fwd a k
    rw [u.face a k,v.face _ no,rev]
    exact ⟨h.ring.adj _ _ ne,rfl⟩
lemma Harness.join (h : Harness c i j S X Y Z W F B P Q A L) (w : Wiring l r p q)
    (u : Loc G (X ∪ Y) m) (mu : Tagged P A F L m l)
    (v : Loc G (Z ∪ W) b) (mv : Tagged Q L B A b r) :
    ∃ f, Whole G f ∧ Arranged G X Y F B P A L m l p f ∧ Arranged G Z W B F Q L A b r q f := by
  obtain ⟨f,hm,hb,hp,hq⟩ := h.install m b
    (fun a => if l (.inl a) then P a else B (p a))
    (fun a => if r (.inl a) then Q a else F (q a))
  have LL : Arranged G X Y F B P A L m l p f := ⟨u,mu,hm,fun a k => (hp a).trans (if_pos k),
    fun a k => (hp a).trans (if_neg k)⟩
  have R : Arranged G Z W B F Q L A b r q f := ⟨v,mv,hb,fun a k => (hq a).trans (if_pos k),
    fun a k => (hq a).trans (if_neg k)⟩
  have g (x) : G.Adj x (f x) ∧ f (f x) = x := by
    rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
    · exact LL.interior R h w x a
    · exact R.interior LL h.flip w.symm x a
    · exact LL.outer R h w k
    · exact R.outer LL h.flip w.symm k
  exact ⟨_,⟨fun x => (g x).1,fun x => (g x).2⟩,LL,R⟩
variable {T U M : Fin n → Prop} {α β : J → Prop}
lemma Arranged.clside (u : Arranged G X Y F B P A L m l p f) (h : Harness c i j S X Y Z W F B P Q A L)
    (cl : ClosedAt G (X ∪ Y) m T)
    (gs : ∀ x ∈ X ∪ Y, M x = T x)
    (lk : ∀ k, ¬ l (.inr k) → (M (A k) ↔ M (L k)))
    (sp : ∀ a, ¬ l (.inl a) → (M (P a) ↔ M (F a)))
    (x) (hx : x ∈ X ∪ Y) (y) (a : G.Adj x y) (ne : f x ≠ y) : M x ↔ M y := by
  rw [u.same x hx] at ne
  by_cases hy : y ∈ X ∪ Y
  · rw [gs x hx,gs y hy]; exact cl x hx y hy a ne
  obtain ⟨t,rfl,rfl⟩ := h.left.cover x hx y hy a
  rcases t with z|z
  · exact sp z (mt (u.mark (.inl z)).mpr ne)
  · exact lk z (mt (u.mark (.inr z)).mpr ne)
lemma Arranged.clface (u : Arranged G X Y F B P A L m l p f) (h : Harness c i j S X Y Z W F B P Q A L)
    (sp : ∀ a, ¬ l (.inl a) → (M (P a) ↔ M (F a)))
    (ring : ∀ a b, Near a b → (¬ l (.inl a) → p a ≠ b) → (M (F a) ↔ M (B b)))
    (a) (y) (v : G.Adj (F a) y) (ne : f (F a) ≠ y) : M (F a) ↔ M y := by
  rcases h.neighbors a v with rfl|⟨z,za,rfl⟩
  · exact (sp a (mt (u.spoke a) ne)).symm
  · exact ring a z za fun g k => ne ((u.face a g).trans (congrArg B k))
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good Whole ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W D : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
variable {A L : FiveIndex → Fin n} {m b : MapV n}
variable {s t : Nine → Fin n} {p q : J → J}
structure Trace where
  use : Nine → Prop
  pair : Nine → Nine → Prop
def trace (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (s t : Nine → Fin n) (m : MapV n) :
    Trace := ⟨Mark s t m,Paired G D s t m⟩
def Trace.steady (l : Trace) (U : Nine → Prop) := ∀ a z, l.pair a z → (U a ↔ U z)
lemma liftSteady {U : Nine → Prop} (hu : (trace G D s t m).steady U) :
    ∃ T, ClosedAt G D m T ∧ ∀ a, ¬ Mark s t m a → (T (s a) ↔ U a) := by
  let T (x) := ∃ a, ¬ Mark s t m a ∧ U a ∧ Joined G D m (s a) x
  refine ⟨T,?_,?_⟩
  · intro x hx y hy adj ne
    constructor
    · rintro ⟨a,ma,ra,u⟩
      exact ⟨a,ma,ra,fun H k => (u H k).trans (k x hx y hy adj ne)⟩
    · rintro ⟨a,ma,ra,u⟩
      exact ⟨a,ma,ra,fun H k => (u H k).trans (k x hx y hy adj ne).symm⟩
  · intro a ha
    constructor
    · rintro ⟨z,hz,uz,j⟩
      by_cases e : z = a
      · exact e ▸ uz
      exact (hu z a ⟨e,hz,ha,j⟩).mp uz
    · exact fun ua => ⟨a,ha,ua,fun _ _ => Iff.rfl⟩
def Coherent (l r : Trace) := ∀ (p q : J → J), Wiring l.use r.use p q →
  ∀ (α β : J → Prop) (γ : FiveIndex → Prop),
    l.steady (Sum.elim α γ) → r.steady (Sum.elim β γ) →
    (∀ a b, Near a b → (¬ l.use (.inl a) → p a ≠ b) → (α a ↔ β b)) →
    (∀ a b, α a ↔ β b) ∧ (∀ k, ¬ l.use (.inr k) → (α 0 ↔ γ k))
theorem Harness.coherent (h : Harness c i j S X Y Z W F B P Q A L)
    (good : Good G) (u : Loc G (X ∪ Y) m) (v : Loc G (Z ∪ W) b) :
    Coherent (trace G (X ∪ Y) (label P A) (label F L) m)
      (trace G (Z ∪ W) (label Q L) (label B A) b) := by
  intro p q w α β γ left right cycle
  let l := Mark (label P A) (label F L) m
  let r := Mark (label Q L) (label B A) b
  change Wiring l r p q at w
  obtain ⟨f,hf,H,R⟩ := h.join w u (fun _ => Iff.rfl) v (fun _ => Iff.rfl)
  obtain ⟨T,ct,tl⟩ := liftSteady left
  obtain ⟨U,cu,ur⟩ := liftSteady right
  obtain ⟨M,ml,mr,ma,mb⟩ := h.install T U α β
  have ls (a) (no : ¬ l (.inl a)) : M (P a) ↔ M (F a) := by
    rw [ml _ (h.sp a),ma];exact tl _ no
  have rs (a) (no : ¬ r (.inl a)) : M (Q a) ↔ M (B a) := by
    rw [mr _ (h.flip.sp a),mb];exact ur _ no
  have ll (k) (no : ¬ l (.inr k)) : M (A k) ↔ M (L k) := by
    rw [ml _ (h.lk k),mr _ (h.flip.lk k)]
    exact (tl _ no).trans (ur _ (mt (w.agree k).mpr no)).symm
  have rr (k) (no : ¬ r (.inr k)) : M (L k) ↔ M (A k) :=
    (ll k (mt (w.agree k).mp no)).symm
  have lr (a z) (ne : Near a z) (no : ¬ l (.inl a) → p a ≠ z) :
      M (F a) ↔ M (B z) := by rw [ma,mb]; exact cycle a z ne no
  have rl (a z) (ne : Near z a) (no : ¬ r (.inl a) → q a ≠ z) :
      M (B a) ↔ M (F z) := by
    refine (lr z a ne ?_).symm
    intro g e
    obtain ⟨_,m',t'⟩ := w.fwd z g
    subst a
    exact no m' t'
  have same : ∀ a z, M a ↔ M z := by
    apply hf.constant h.reg good
    intro x y g ne
    rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
    · exact H.clside h ct ml ll ls x a y g ne
    · exact R.clside h.flip cu mr rr rs x a y g ne
    · exact H.clface h ls lr k y g ne
    · exact R.clface h.flip rs (fun a z near => rl a z (swapNear near)) k y g ne
  constructor
  · intro a z
    rw [← ma,← mb]
    exact same _ _
  · intro k no
    rw [← ma]
    apply (same _ (A k)).trans
    rw [ml _ (h.lk k)]
    exact tl _ no
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y D : Finset (Fin n)} {i j : Fin 2} {F P : J → Fin n}
variable {s t : Nine → Fin n} {m b : MapV n}
structure Book where
  same : Nine → Nine → Prop
  has : Trace → Prop
def Book.feasible (b : Book) (U : Nine → Prop) := ∃ l, b.has l ∧ l.use = U
def Trace.divides (l : Trace) (U : Nine → Prop) :=
  (∀ a, l.use a → ¬ U a) ∧ ∀ a z, l.pair a z → (U a ↔ ¬ U z)
structure Legal (d : Book) : Prop where
  equiv : Equivalence d.same
  cubic : ∀ a, (Finset.univ.filter (d.same a)).card ≤ 3
  distinct : ∀ a z, d.same (.inl a) (.inl z) → a = z
  size : ∀ l, d.has l → (Finset.univ.filter l.use).card = 3
  pairing : ∀ l, d.has l → ∀ a, ¬ l.use a → ∃! z, l.pair a z
  endpoints : ∀ l, d.has l → ∀ a z, l.pair a z →
    a ≠ z ∧ ¬ l.use a ∧ ¬ l.use z ∧ l.pair z a
  zero : ∀ l, d.has l → ∀ a z, a ≠ z → d.same a z → ¬ l.use a → ¬ l.use z → l.pair a z
  apart : ∀ l, d.has l → ∀ a z, d.same a z → l.use a → l.use z → a = z
  extend : ∀ a z, ¬ d.same a z → ∃ l, d.has l ∧ l.use a ∧ l.use z
  seven : ∀ U : Finset Nine, 7 ≤ U.card → ∃ l, d.has l ∧ ∀ a, l.use a → a ∈ U
  exchange : ∀ u v x y, ¬ d.same u v →
    (∃ l, d.has l ∧ ∀ a, l.use a → a = u ∨ a = x ∨ a = y) →
    ∃ r, d.has r ∧ r.use u ∧ r.use v ∧ (r.use x ∨ r.use y)
  change : ∀ l, d.has l → ∀ U, l.divides U →
    ∃ r, d.has r ∧ r.use = U ∧ r.divides l.use
def book (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (s t : Nine → Fin n) : Book :=
  ⟨fun a z => s a = s z, fun l => ∃ m, Loc G D m ∧ trace G D s t m = l⟩
lemma Bank.cubic (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (a : Nine) : (Finset.univ.filter ((book G D s t).same a)).card ≤ 3 := by
  let R := Finset.univ.filter ((book G D s t).same a)
  have eq (z) (hz : z ∈ R) : s a = s z := (Finset.mem_filter.mp hz).2
  have sub : (↑(R.image t) : Set (Fin n)) ⊆ G.neighborSet (s a) := by
    intro x h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    rw [eq z hz]
    exact d.tip _
  have bound := Set.ncard_le_ncard sub
  rw [reg,Set.ncard_coe_finset,Finset.card_image_of_injOn
    (fun z hz y hy e => d.inj z y ((eq z hz).symm.trans (eq y hy)) e)] at bound
  exact bound
theorem Panel.legal (h : Panel c i j S X Y F P)
    (d : Bank c j (X ∪ Y) s t) (sp : ∀ a, s (.inl a) = P a)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G) :
    Legal (book G (X ∪ Y) s t) := by
  have nine : Fintype.card Nine = 9 := by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have distinct (a z) (e : s (.inl a) = s (.inl z)) : a = z :=
    h.sep ((sp a).symm.trans (e.trans (sp z)))
  have mem (a) : s a ∈ Y := (Finset.mem_union.mp (d.mem a)).resolve_left fun x =>
    h.ne ((h.shore.away _ x).2.1.symm.trans (d.col a))
  have ext (a z) (ne : s a ≠ s z) :=
    h.extend reg big (mem a) (mem z) ne (d.tip a) (d.tip z) (d.out a) (d.out z)
  refine ⟨⟨fun _ => rfl,fun e => Eq.symm e,fun e f => Eq.trans e f⟩,
    d.cubic reg,distinct,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨m,hm,rfl⟩
    exact d.triple reg nine hm
  · rintro _ ⟨m,hm,rfl⟩ a ha
    exact d.pair reg hm ha
  · rintro _ ⟨m,hm,rfl⟩ a z p
    exact ⟨p.1,p.2.1,p.2.2.1,pairedSymm p⟩
  · rintro _ ⟨m,hm,rfl⟩ a z ne e ha hz
    exact zero ne e ha hz
  · rintro _ ⟨m,hm,rfl⟩ a z e ha hz
    exact d.unique ha hz e
  · intro a z ne
    obtain ⟨m,hm,ha,hz⟩ := ext a z ne
    exact ⟨_,⟨m,hm,rfl⟩,ha,hz⟩
  · intro U sz
    obtain ⟨m,hm,_⟩ := ext (.inl 0) (.inl 1) (fun e => absurd (distinct 0 1 e) (by decide))
    obtain ⟨k,hk,_,sub⟩ := d.seven reg nine hm U sz
    exact ⟨_,⟨k,hk,rfl⟩,sub⟩
  · rintro u v x y ne ⟨_,⟨b,hb,rfl⟩,sel⟩
    obtain ⟨m,hm,hu,hv⟩ := ext u v ne
    obtain ⟨k,hk,ku,kv,pick⟩ := d.closure reg nine hm hb hu hv sel
    exact ⟨_,⟨k,hk,rfl⟩,ku,kv,pick⟩
  · rintro _ ⟨m,hm,rfl⟩ U sel
    obtain ⟨b,g,tr,e,r⟩ := d.recolor reg hm sel
    exact ⟨_,⟨b,tr.r,rfl⟩,funext (fun z => propext (e z)),r⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
variable {A L : FiveIndex → Fin n}
lemma Harness.off (h : Harness c i j S X Y Z W F B P Q A L)
    {x} (hx : x ∈ X ∪ Y) {y} (hy : y ∈ S) : x ≠ y :=
  fun e => Finset.mem_compl.mp (h.cover ▸ Finset.mem_union_left (Z ∪ W) hx) (e.symm ▸ hy)
lemma Harness.tip (h : Harness c i j S X Y Z W F B P Q A L)
    (x) : G.Adj (A x) (L x) := h.left.tip (.inr x)
lemma Harness.simple (h : Harness c i j S X Y Z W F B P Q A L)
    {x y} (e : A x = A y) (f : L x = L y) : x = y :=
  Sum.inr.inj (h.left.inj (.inr x) (.inr y) e f)
lemma Harness.detour (h : Harness c i j S X Y Z W F B P Q A L)
    (nh : NoHex G) {x y} (ne : x ≠ y) (e : A x = A y)
    {a b} (ea : L x = Q a) (eb : L y = Q b) : b = a + 2 := by
  have ab : a ≠ b := by
    rintro rfl
    exact ne (h.simple e (ea.trans eb.symm))
  by_contra op
  obtain ⟨z,za,zb⟩ :=
    (by decide : ∀ a b : J, a ≠ b → b ≠ a + 2 → ∃ z, Near z a ∧ Near z b) a b ab op
  have a1 := h.tip x
  have b1 := h.tip y
  rw [ea] at a1
  rw [eb,← e] at b1
  exact noSix c nh (h.r.adj a) a1.symm b1 (h.r.adj b).symm
    (h.ring.adj z b zb).symm (h.ring.adj z a za)
    (h.off (h.lk x) (h.ring.mb a)).symm (h.ring.ib.ne ab)
    (h.off (h.lk x) (h.ring.mb b)) (h.r.sep.ne ab)
    (h.flip.off (h.flip.sp a) (h.ring.ma z)) (h.flip.off (h.flip.sp b) (h.ring.ma z))
lemma Harness.shortcut (h : Harness c i j S X Y Z W F B P Q A L)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) (nh : NoHex G)
    {x a b} (ea : A x = P a) (eb : L x = Q b) : False := by
  have link := h.tip x
  rw [ea,eb] at link
  by_cases near : Near a b
  · have eq := (Set.ncard_le_one (Set.toFinite _)).mp
      (sq _ _ (h.flip.off (h.flip.sp b) (h.ring.ma a)).symm) (P a)
      ⟨h.l.adj a,link.symm⟩ (B b) ⟨h.ring.adj _ _ near,(h.r.adj b).symm⟩
    exact h.notFace a b eq
  obtain ⟨z,w,az,wz,wb,aw,zb⟩ :=
    (by decide : ∀ a b : J, ¬ Near a b →
      ∃ z w, Near a z ∧ Near w z ∧ Near w b ∧ a ≠ w ∧ z ≠ b) a b near
  exact noSix c nh (h.ring.adj a z az) (h.ring.adj w z wz).symm (h.ring.adj w b wb)
    (h.r.adj b) link.symm (h.l.adj a).symm
    (h.ring.ia.ne aw) (h.flip.off (h.flip.sp b) (h.ring.ma a)).symm
    (h.flip.off (h.flip.sp b) (h.ring.ma w)).symm (h.ring.ib.ne zb)
    (h.notFace a z).symm (h.notFace a b).symm
lemma Harness.pivot (h : Harness c i j S X Y Z W F B P Q A L)
    (flex : Flexible G X Y P) (a : J) (k : FiveIndex)
    (one : ∀ u, P a = A u → u = k) :
    (book G (X ∪ Y) (label P A) (label F L)).feasible
      (fun z => ∃ b, b ≠ a ∧ z = .inl b) := by
  have can : ∃ x ∈ X, G.Adj x (P a) := by
    by_contra! no
    have sub : G.neighborSet (P a) ⊆ ({F a,L k} : Set (Fin n)) := by
      intro y hy
      have off : y ∉ X ∪ Y := by
        intro mem
        rcases Finset.mem_union.mp mem with l|r
        · exact no y l (G.adj_symm hy)
        exact c.valid hy ((h.l.shore.other _ (h.l.src a)).2.trans (h.l.shore.other _ r).2.symm)
      obtain ⟨z,e,d⟩ := h.left.cover _ (h.sp a) _ off hy
      rcases z with b|b
      · exact Or.inl (d.trans (congrArg F (h.l.sep e).symm))
      · exact Or.inr (d.trans (congrArg L (one b e)))
    have bound := Set.ncard_le_ncard sub
    rw [h.reg,Set.ncard_pair (h.flip.off (h.flip.lk k) (h.ring.ma a)).symm] at bound
    omega
  obtain ⟨x,hx,xp⟩ := can
  obtain ⟨m,loc,sel,_⟩ := h.l.matchingAt hx (flex _ hx) xp
  refine ⟨_,⟨m,loc,rfl⟩,funext fun z => propext ?_⟩
  constructor
  · intro mz
    obtain ⟨p,ne,s,t⟩ := (sel _ (h.left.mem z) _ (h.left.out z)).mp mz
    exact ⟨p,ne,h.left.inj _ _ s t⟩
  · rintro ⟨p,ne,rfl⟩
    exact (sel _ (h.left.mem (.inl p)) _ (h.left.out (.inl p))).mpr ⟨p,ne,rfl,rfl⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Enough Good)
def FreeSpoke (d : Book) (a : J) : Prop := ∀ k, ¬ d.same (.inl a) (.inr k)
def Between (d e : Book) : Prop := ∀ (x y : FiveIndex), x ≠ y →
  d.same (.inr x) (.inr y) → ∀ (a b : J),
  e.same (.inr x) (.inl a) → e.same (.inr y) (.inl b) → b = a + 2
structure Compatible (d e : Book) : Prop where
  left : Legal d
  right : Legal e
  simple : ∀ x y, d.same (.inr x) (.inr y) → e.same (.inr x) (.inr y) → x = y
  shortcut : ∀ x a b, d.same (.inr x) (.inl a) → ¬ e.same (.inr x) (.inl b)
  detour : Between d e
  reverse : Between e d
  shared : ∀ x y, x ≠ y → d.same (.inr x) (.inr y) → ∃ a, d.same (.inr x) (.inl a)
  pivot : ∀ a k, (∀ u, d.same (.inl a) (.inr u) → u = k) →
    d.feasible (fun z => ∃ b, b ≠ a ∧ z = .inl b)
  pin : ∃ a, FreeSpoke d a ∧ d.feasible (fun z => ∃ b, b ≠ a ∧ z = .inl b)
  free : ∃ b, FreeSpoke e b
  glue : ∀ l r, d.has l → e.has r → Coherent l r
theorem Network.compatible {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
    {i j S X Y Z W F B P Q A L}
    (N : Network c i j S X Y Z W F B P Q A L)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (good : Good G) (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (nh : NoHex G) : Compatible (book G (X ∪ Y) (label P A) (label F L))
      (book G (Z ∪ W) (label Q L) (label B A)) := by
  have h : Harness c i j S X Y Z W F B P Q A L :=
    ⟨N.toModel,N.left,N.right,reg⟩
  refine ⟨N.l.legal h.left (fun _ => rfl) reg big,
    N.r.legal h.right (fun _ => rfl) reg big,
    fun _ _ e f => h.simple e f,
    fun _ _ _ a b => h.shortcut sq nh a b,
    fun _ _ ne eq _ _ a b => h.detour nh ne eq a b,
    fun _ _ ne eq _ _ a b => h.flip.detour nh ne eq a b,
    N.shared,h.pivot N.flex,?_,N.free,?_⟩
  · obtain ⟨a,no,m,loc,tag⟩ := N.pin
    exact ⟨a,no,_,⟨m,loc,rfl⟩,funext fun z => propext (tag z)⟩
  · rintro _ _ ⟨m,hm,rfl⟩ ⟨b,hb,rfl⟩
    exact h.coherent good hm hb
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
section
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
variable {A L : FiveIndex → Fin n}

/-- When deleting all four feet costs exactly one match, the intersection
of the deficient sets is deficient and meets every pair of feet by an edge. -/
lemma Harness.twoChoices (h : Harness c i j S X Y Z W F B P Q A L)
    (big : Enough G) (opt : Force.Optimal G c i j S X Z)
    (a b : J) (ab : a ≠ b) :
    ∃ p, (p = a ∨ p = b) ∧ (book G (X ∪ Y) (label P A) (label F L)).feasible
      (fun z => ∃ k, k ≠ p ∧ z = .inl k) := by
  let R := Force.Room G c j S
  let N := Force.Near G c j S
  have room : R \ Z = Y \ feet P := h.toModel.room h.reg
  have anti (x) (hx : x ∈ X) (z) (hz : z ∈ Z) (e : G.Adj x z) : False :=
    Finset.disjoint_left.mp h.dis (Finset.mem_union_right _ (h.l.shore.all _ hx _ e))
      (Finset.mem_union_left _ hz)
  have size := Finset.card_sdiff_add_card_eq_card (Force.room_iff.mp h.r.shore.away)
  change (R \ Z).card + Z.card = R.card at size
  have loss : X.card + Z.card = R.card + 1 := by
    rw [room] at size
    have := Finset.card_sdiff_add_card_eq_card h.l.sub
    have := h.l.four
    have := h.l.shore.card
    omega
  have sub {U} (us : U ⊆ X) : N U ⊆ R \ Z := by
    intro z hz
    obtain ⟨r,u,hu,e⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨r, fun t => anti u (us hu) z t e⟩
  let sets := X.powerset.filter fun U => (N U).card < U.card
  have full : X ∈ sets := by
    have := Finset.card_le_card (sub (Finset.Subset.refl X))
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl X),by omega⟩
  obtain ⟨U,hu,minimal⟩ := sets.exists_min_image Finset.card ⟨X,full⟩
  obtain ⟨us,bad⟩ := Finset.mem_filter.mp hu
  have ux := Finset.mem_powerset.mp us
  have non : U.Nonempty := Finset.card_pos.mp (by omega)
  have key (V : Finset (Fin n)) (vx : V ⊆ X) (badV : (N V).card < V.card) : U ⊆ V := by
    have sup : N (U ∪ V) ⊆ N U ∪ N V := by
      intro z hz
      obtain ⟨r,u,m,e⟩ := Finset.mem_filter.mp hz
      rcases Finset.mem_union.mp m with t|t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨r,u,t,e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨r,u,t,e⟩)
    have inf : N (U ∩ V) ⊆ N U ∩ N V := by
      intro z hz
      obtain ⟨r,u,m,e⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨r,u,(Finset.mem_inter.mp m).1,e⟩,
        Finset.mem_filter.mpr ⟨r,u,(Finset.mem_inter.mp m).2,e⟩⟩
    have low := (Force.marginal h.l.shore.away opt (Finset.union_subset ux vx)).1
    change (U ∪ V).card + R.card ≤ (N (U ∪ V)).card + X.card + Z.card at low
    have d : (N (U ∩ V)).card < (U ∩ V).card := by
      have := Finset.card_le_card sup
      have := Finset.card_le_card inf
      have := Finset.card_union_add_card_inter U V
      have := Finset.card_union_add_card_inter (N U) (N V)
      omega
    have eq : U ∩ V = U := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (minimal _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.inter_subset_left.trans ux),d⟩))
    exact Finset.inter_eq_left.mp eq
  have can : ∃ p, (p = a ∨ p = b) ∧ ∃ x ∈ U, G.Adj x (P p) := by
    by_contra! no
    let T := feet P \ {P a,P b}
    have cardT : T.card = 2 := by
      have pair : ({P a,P b} : Finset (Fin n)) ⊆ feet P :=
        Finset.insert_subset (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      unfold T
      rw [Finset.card_sdiff_of_subset pair,Finset.card_pair (h.l.sep.ne ab),h.l.four]
    have ny : N U ∪ T ⊆ Y := by
      have s := sub ux
      rw [room] at s
      exact Finset.union_subset (s.trans Finset.sdiff_subset) (Finset.sdiff_subset.trans h.l.sub)
    have adj (x) (hx : x ∈ U) (y) (e : G.Adj x y) : y ∈ N U ∪ T := by
      by_cases q : y ∈ feet P
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨q,?_⟩)
        simp only [Finset.mem_insert,Finset.mem_singleton]
        rintro (rfl|rfl)
        · exact no a (Or.inl rfl) x hx e
        · exact no b (Or.inr rfl) x hx e
      have t : y ∈ Y \ feet P := Finset.mem_sdiff.mpr ⟨h.l.shore.all _ (ux hx) _ e,q⟩
      rw [← room] at t
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp t).1,x,hx,e⟩)
    have sm : (X ∪ Y).card + 2 ≤ n := by
      have le : X ∪ Y ⊆ Sᶜ := Finset.union_subset
        (fun x hx => (h.l.shore.away x hx).1) (fun y hy => (h.l.shore.other y hy).1)
      have bound := Finset.card_le_card le
      rw [Finset.card_compl,Fintype.card_fin,h.l.sz] at bound
      have p := Finset.card_le_univ S
      rw [h.l.sz,Fintype.card_fin] at p
      omega
    have bound := gain c i h.reg big (fun _ z => (h.l.shore.away _ (ux z)).2.1)
      (fun _ z eq => h.l.ne (eq.symm.trans (h.l.shore.other _ (ny z)).2)) adj non
      ((Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset_union ux ny)) 2).trans sm)
    have := Finset.card_union_le (N U) T
    omega
  obtain ⟨p,hp,x,hx,xp⟩ := can
  have f := Force.pivotAt h.l.shore.away h.r.shore.away anti loss (ux hx) (by
    intro V vx no
    exact le_of_not_gt fun badV => no (key V vx badV hx))
  rw [room] at f
  obtain ⟨m,loc,sel,_⟩ := h.l.matchingAt (ux hx) f xp
  refine ⟨p,hp,_,⟨m,loc,rfl⟩,funext fun z => propext ?_⟩
  constructor
  · intro mz
    obtain ⟨u,ne,s,t⟩ := (sel _ (h.left.mem z) _ (h.left.out z)).mp mz
    exact ⟨u,ne,h.left.inj _ _ s t⟩
  · rintro ⟨u,ne,rfl⟩
    exact (sel _ (h.left.mem (.inl u)) _ (h.left.out (.inl u))).mpr ⟨u,ne,rfl,rfl⟩
def Many (d : Book) := ∀ a b : J, a ≠ b →
    ∃ p, (p = a ∨ p = b) ∧ d.feasible (fun z => ∃ k, k ≠ p ∧ z = .inl k)
lemma Network.both (N : Network c i j S X Y Z W F B P Q A L)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G) :
    Many (book G (X ∪ Y) (label P A) (label F L)) ∧
    Many (book G (Z ∪ W) (label Q L) (label B A)) := by
  have h : Harness c i j S X Y Z W F B P Q A L := ⟨N.toModel,N.left,N.right,reg⟩
  refine ⟨h.twoChoices big N.opt,h.flip.twoChoices big ?_⟩
  rintro T U ⟨t,u,q⟩
  rw [Nat.add_comm T.card,Nat.add_comm Z.card]
  exact N.opt U T ⟨u,t,fun x hx z hz e => q z hz x hx e.symm⟩
end
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W U V D T : Finset (Fin n)} {i j : Fin 2} {F P B Q : J → Fin n}
variable {A L : FiveIndex → Fin n}

structure Tight (G : SimpleGraph (Fin n)) (X Y U V : Finset (Fin n)) : Prop where
  left : U ⊆ X
  right : V ⊆ Y
  non : U.Nonempty
  adj : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V
  surplus : V.card = U.card + 2

lemma Panel.space (h : Panel c i j S X Y F P) : (X ∪ Y).card + 4 ≤ n := by
  have le : X ∪ Y ⊆ Sᶜ := Finset.union_subset
    (fun x hx => (h.shore.away x hx).1) (fun y hy => (h.shore.other y hy).1)
  have bound := Finset.card_le_card le
  rw [Finset.card_compl,Fintype.card_fin,h.sz] at bound
  have p := Finset.card_le_univ S
  rw [h.sz,Fintype.card_fin] at p
  omega

lemma Panel.grow (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (ux : U ⊆ X) (vy : V ⊆ Y) (ne : U.Nonempty)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V) : U.card + 2 ≤ V.card := by
  have := h.space
  have := Finset.card_le_card (Finset.union_subset_union ux vy)
  exact gain c i reg big (fun _ z => (h.shore.away _ (ux z)).2.1)
    (fun _ z eq => h.ne (eq.symm.trans (h.shore.other _ (vy z)).2)) all ne (by omega)

lemma Tight.join (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (u : Tight G X Y U V) (w : Tight G X Y Z W) {a b} (ab : a ≠ b)
    (va : a ∈ V) (vb : b ∈ V) (wa : a ∈ W) (wb : b ∈ W) :
    Tight G X Y (U ∪ Z) (V ∪ W) := by
  have ux := Finset.union_subset u.left w.left
  have vy := Finset.union_subset u.right w.right
  have non : (U ∪ Z).Nonempty := u.non.mono Finset.subset_union_left
  have all (x) (hx : x ∈ U ∪ Z) (y) (e : G.Adj x y) : y ∈ V ∪ W := by
    rcases Finset.mem_union.mp hx with l|r
    · exact Finset.mem_union_left _ (u.adj _ l _ e)
    · exact Finset.mem_union_right _ (w.adj _ r _ e)
  have low : (U ∩ Z).card + 2 ≤ (V ∩ W).card := by
    by_cases nz : (U ∩ Z).Nonempty
    · apply h.grow reg big (Finset.inter_subset_left.trans u.left)
        (Finset.inter_subset_left.trans u.right) nz
      intro x hx y e
      exact Finset.mem_inter.mpr ⟨u.adj _ (Finset.mem_inter.mp hx).1 _ e,
        w.adj _ (Finset.mem_inter.mp hx).2 _ e⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp nz, Finset.card_empty,zero_add]
    have pair : ({a,b} : Finset (Fin n)) ⊆ V ∩ W := Finset.insert_subset
      (Finset.mem_inter.mpr ⟨va,wa⟩) (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨vb,wb⟩))
    exact (Finset.card_pair ab).symm.le.trans (Finset.card_le_card pair)
  refine ⟨ux,vy,non,all,?_⟩
  have := h.grow reg big ux vy non all
  have := u.surplus
  have := w.surplus
  have := Finset.card_union_add_card_inter U Z
  have := Finset.card_union_add_card_inter V W
  omega

lemma boundary_size (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :
    (boundary G D).card = Force.cut G D := by
  unfold boundary Force.cut
  rw [Finset.card_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter,← Set.ncard_coe_finset]
  congr 1
  ext z
  simp [and_comm]

lemma balance (G : SimpleGraph (Fin n)) (_dt : T ⊆ D) {E : Finset (Fin n × Fin n)}
    (et : E ⊆ boundary G T) (ed : E ⊆ boundary G D) :
    Force.cut G (D \ T) + 2*E.card ≤ Force.cut G D + Force.cut G T := by
  have sub : boundary G (D \ T) ⊆ (boundary G D \ E) ∪
      (boundary G T \ E).image Prod.swap := by
    rintro ⟨x,y⟩ hx
    obtain ⟨m,o,e⟩ := crosses.mp hx
    obtain ⟨xd,xt⟩ := Finset.mem_sdiff.mp m
    by_cases ty : y ∈ T
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(y,x),Finset.mem_sdiff.mpr
        ⟨crosses.mpr ⟨ty,xt,e.symm⟩,fun z => (crosses.mp (ed z)).2.1 xd⟩,rfl⟩
    apply Finset.mem_union_left
    exact Finset.mem_sdiff.mpr ⟨crosses.mpr ⟨xd,fun z => o (Finset.mem_sdiff.mpr ⟨z,ty⟩),e⟩,
      fun z => xt (crosses.mp (et z)).1⟩
  have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have q : ((boundary G T \ E).image Prod.swap).card ≤ (boundary G T \ E).card :=
    Finset.card_image_le
  have := Finset.card_sdiff_add_card_eq_card et
  have := Finset.card_sdiff_add_card_eq_card ed
  rw [← boundary_size,← boundary_size,← boundary_size]
  omega

lemma Tight.cut (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (u : Tight G X Y U V) :
    Force.cut G (U ∪ V) = 6 := by
  have := Force.count_edges c i reg (fun _ z => (h.shore.away _ (u.left z)).2.1)
    (fun _ z eq => h.ne (eq.symm.trans (h.shore.other _ (u.right z)).2)) u.adj
  have := u.surplus
  omega

lemma Panel.labels (h : Panel c i j S X Y F P)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    (inj : Function.Injective A) (V : Finset (Fin n))
    (K : Finset Nine) (vk : ∀ z, z ∈ K ↔ label P A z ∈ V) :
    let a := (Finset.univ.filter fun p => P p ∈ V).card
    let b := (Finset.univ.filter fun k => A k ∈ V).card
    a + b ≤ K.card ∧ a + 5 ≤ K.card + (Y \ V).card := by
    intro a b'
    let I := Finset.univ.filter fun a => A a ∈ V
    let J' := Finset.univ.filter fun p => P p ∈ V
    have sub : J'.image (Sum.inl : J → Nine) ∪ I.image (Sum.inr : FiveIndex → Nine) ⊆ K := by
      intro z hz
      apply (vk _).mpr
      rcases Finset.mem_union.mp hz with q|q
      · obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp q
        exact (Finset.mem_filter.mp m).2
      · obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp q
        exact (Finset.mem_filter.mp m).2
    have dis : Disjoint (J'.image (Sum.inl : J → Nine)) (I.image (Sum.inr : FiveIndex → Nine)) := by
      apply Finset.disjoint_left.mpr
      intro z a b
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp a
      obtain ⟨q,_,e⟩ := Finset.mem_image.mp b
      cases e
    have t := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective] at t
    have sk : Iᶜ.image A ⊆ Y \ V := by
      intro v m
      obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp m
      have ay : A a ∈ Y := by
        have r := Finset.mem_union.mp (d.mem (.inr a))
        exact r.resolve_left fun l => h.ne ((h.shore.away _ l).2.1.symm.trans (d.col _))
      exact Finset.mem_sdiff.mpr ⟨ay,fun z => Finset.mem_compl.mp ma
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)⟩
    have b := Finset.card_le_card sk
    rw [Finset.card_image_of_injective _ inj,Finset.card_compl,Fintype.card_fin] at b
    change J'.card + I.card ≤ K.card ∧ J'.card + 5 ≤ K.card + (Y \ V).card
    exact ⟨t,by omega⟩

lemma Tight.few (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (strong : Five.SixCut G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    (inj : Function.Injective A) (u : Tight G X Y U V)
    (K : Finset Nine) (vk : ∀ z, z ∈ K ↔ label P A z ∈ V)
    (three : 3 ≤ (Finset.univ.filter fun p => P p ∈ V).card) : K.card ≤ 4 := by
  by_contra! ki
  let D := X ∪ Y
  let T := U ∪ V
  have dt : T ⊆ D := Finset.union_subset_union u.left u.right
  let f (z : Nine) := (label P A z,label F L z)
  let E := K.image f
  have size : E.card = K.card := Finset.card_image_of_injective _ (fun x y e =>
    d.inj x y (congrArg Prod.fst e) (congrArg Prod.snd e))
  have ed : E ⊆ boundary G D := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact crosses.mpr ⟨d.mem z,d.out z,d.tip z⟩
  have et : E ⊆ boundary G T := by
    intro q hq
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp hq
    exact crosses.mpr ⟨Finset.mem_union_right _ ((vk _).mp m),fun y => d.out z (dt y),d.tip z⟩
  have t6 : Force.cut G T = 6 := u.cut h reg
  have t9 : Force.cut G D = 9 := h.shore.edges
  have six : (boundary G T).card = 6 := (boundary_size G T).trans t6
  have cap := Finset.card_le_card et

  have low := (h.labels d inj V K vk).2
  have bal := balance G dt et ed
  have small : (D \ T).card ≤ 3 := by
    by_contra! large
    have := h.space
    have := Finset.card_le_card (show D \ T ⊆ X ∪ Y from Finset.sdiff_subset)
    have k : 6 ≤ Force.cut G (D \ T) := strong _ large (by omega)
    omega
  have dim : (D \ T).card + 1 = 2 * (Y \ V).card := by
    have a := Finset.card_sdiff_add_card_eq_card dt
    have b := Finset.card_sdiff_add_card_eq_card u.right
    have dj := h.dis.mono u.left u.right
    have deq : D.card = X.card + Y.card := Finset.card_union_of_disjoint h.dis
    have teq : T.card = U.card + V.card := Finset.card_union_of_disjoint dj
    rw [deq,teq] at a
    have := h.shore.card
    have := u.surplus
    omega
  have eq : E = boundary G T := Finset.eq_of_subset_of_card_le et (by omega)
  have someX : (X \ U).Nonempty := by
    have := h.shore.card
    have := u.surplus
    have := Finset.card_sdiff_add_card_eq_card u.right
    have := Finset.card_sdiff_add_card_eq_card u.left
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := someX
  obtain ⟨xx,xu⟩ := Finset.mem_sdiff.mp hx
  have off : x ∉ T := fun m => Finset.disjoint_left.mp h.dis xx
    (u.right ((Finset.mem_union.mp m).resolve_left xu))
  have sub : G.neighborSet x ⊆ (↑(Y \ V) : Set (Fin n)) := by
    intro y e
    refine Finset.mem_sdiff.mpr ⟨h.shore.all x xx y e,?_⟩
    intro yv
    have m : (y,x) ∈ boundary G T := crosses.mpr ⟨Finset.mem_union_right _ yv,off,G.adj_symm e⟩
    rw [← eq] at m
    exact (crosses.mp (ed m)).2.1 (Finset.mem_union_left _ xx)
  have := Set.ncard_le_ncard sub
  rw [reg,Set.ncard_coe_finset] at this
  omega


lemma Panel.hall3 (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {H : Finset (Fin n)} (hy : H ⊆ Y) (three : H.card = 3)
    (avoid : ∀ U V, Tight G X Y U V → ¬ H ⊆ V) :
    ∃ f : ↥X ≃ ↥(Y \ H : Finset (Fin n)), ∀ z, G.Adj z.val (f z).val := by
  let R := Y \ H
  let edge (x : X) (y : R) := G.Adj x.val y.val
  have hall (B : Finset X) : B.card ≤ (Finset.univ.filter fun y : R => ∃ x ∈ B, edge x y).card := by
    let C := Finset.univ.filter fun y : R => ∃ x ∈ B, edge x y
    change B.card ≤ C.card
    by_contra! less
    let M := B.image Subtype.val
    let N := Y.filter fun y => ∃ x ∈ M, G.Adj x y
    have bm : M.card = B.card := Finset.card_image_of_injective _ Subtype.val_injective
    have mx : M ⊆ X := by
      intro x hx
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
      exact x.property
    have yn : N ⊆ Y := Finset.filter_subset _ _
    have non : M.Nonempty := Finset.card_pos.mp (by omega)
    have all (x) (hx : x ∈ M) (y) (e : G.Adj x y) : y ∈ N :=
      Finset.mem_filter.mpr ⟨h.shore.all _ (mx hx) _ e,x,hx,e⟩
    have sub : N \ H ⊆ C.image Subtype.val := by
      intro y hy'
      obtain ⟨m,o⟩ := Finset.mem_sdiff.mp hy'
      obtain ⟨q,x,hx,e⟩ := Finset.mem_filter.mp m
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨⟨y,Finset.mem_sdiff.mpr ⟨q,o⟩⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,z,hz,e⟩,rfl⟩
    have small : (N \ H).card ≤ C.card := (Finset.card_le_card sub).trans Finset.card_image_le
    have bound := h.grow reg big mx yn non all
    have dn := Finset.card_sdiff_add_card_inter N H
    have := Finset.card_le_card (show N ∩ H ⊆ H from Finset.inter_subset_right)
    have eq : N ∩ H = H := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact avoid M N ⟨mx,yn,non,all,by omega⟩ (Finset.inter_eq_right.mp eq)
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective edge).mp hall
  have size : X.card = R.card := by
    unfold R
    rw [Finset.card_sdiff_of_subset hy,h.shore.card,three,Nat.add_sub_cancel]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,size]⟩),hf⟩

lemma Panel.hit (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {s t : Nine → Fin n} (d : Bank c j (X ∪ Y) s t)
    {K : Finset Nine} (three : K.card = 3) (inj : Set.InjOn s K)
    (no : ¬ (book G (X ∪ Y) s t).feasible (fun z => z ∈ K)) :
    ∃ U V, Tight G X Y U V ∧ ∀ z ∈ K, s z ∈ V := by
  by_contra neg
  have sy (z) : s z ∈ Y := (Finset.mem_union.mp (d.mem z)).resolve_left fun l =>
    h.ne ((h.shore.away _ l).2.1.symm.trans (d.col _))
  let H := K.image s
  have hy : H ⊆ Y := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    exact sy z
  have sz : H.card = 3 := (Finset.card_image_of_injOn inj).trans three
  obtain ⟨f,g⟩ := h.hall3 reg big hy sz fun U V u m =>
    neg ⟨U,V,u,fun z hz => m (Finset.mem_image_of_mem s hz)⟩
  let R := Y \ H
  let m := fun x => if hx : x ∈ X then (f ⟨x,hx⟩).val else
    if hr : x ∈ R then (f.symm ⟨x,hr⟩).val else
    if p : x ∈ H then t (Finset.mem_image.mp p).choose else x
  have row (z : X) : m z.val = (f z).val := by simp [m,z.property]
  have col (z : R) : m z.val = (f.symm z).val := by
    have off := Finset.disjoint_right.mp h.dis (Finset.mem_sdiff.mp z.property).1
    simp [m,off,z.property]
  have sel (z) (k : z ∈ K) : m (s z) = t z := by
    have p : s z ∈ H := Finset.mem_image_of_mem s k
    have off : s z ∉ R := fun q => (Finset.mem_sdiff.mp q).2 p
    have eq := (Finset.mem_image.mp p).choose_spec
    have e : (Finset.mem_image.mp p).choose = z := inj eq.1 k eq.2
    simp [m,Finset.disjoint_right.mp h.dis (sy z),off,p,e]
  have loc : Loc G (X ∪ Y) m := by
    suffices ok : ∀ x ∈ X ∪ Y, G.Adj x (m x) ∧ (m x ∈ X ∪ Y → m (m x) = x) from
      ⟨fun x hx => (ok _ hx).1,fun x hx => (ok _ hx).2⟩
    intro x hx
    by_cases q : x ∈ X
    · let z : X := ⟨x,q⟩
      rw [show m x = (f z).val from row z]
      exact ⟨g z,fun _ => (col (f z)).trans (congrArg Subtype.val (f.symm_apply_apply z))⟩
    by_cases p : x ∈ H
    · obtain ⟨z,k,rfl⟩ := Finset.mem_image.mp p
      rw [sel z k]
      exact ⟨d.tip z,fun l => (d.out z l).elim⟩
    let z : R := ⟨x,Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left q,p⟩⟩
    rw [show m x = (f.symm z).val from col z]
    have e := (g (f.symm z)).symm
    rw [f.apply_symm_apply] at e
    exact ⟨e,fun _ => (row (f.symm z)).trans (congrArg Subtype.val (f.apply_symm_apply z))⟩
  have eq : K = Finset.univ.filter (Mark s t m) :=
    Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,sel z hz⟩)
      ((d.triple reg (by decide) loc).le.trans three.symm.le)
  apply no
  refine ⟨_,⟨m,loc,rfl⟩,funext fun z => propext ?_⟩
  change Mark s t m z ↔ z ∈ K
  rw [eq,Finset.mem_filter]
  exact ⟨fun e => ⟨Finset.mem_univ _,e⟩,fun e => e.2⟩

def single (d : Book) (a : J) (x y : FiveIndex) :=
  d.feasible (fun z => z ∈ ({.inl a,.inr x,.inr y} : Finset Nine))

lemma Panel.singleHit (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    {x y : FiveIndex} (ne : A x ≠ A y) {a : J}
    (no : ¬ single (book G (X ∪ Y) (label P A) (label F L)) a x y)
    (px : P a ≠ A x) (py : P a ≠ A y) :
    ∃ U V, Tight G X Y U V ∧ A x ∈ V ∧ A y ∈ V ∧ P a ∈ V := by
  let K : Finset Nine := {.inl a,.inr x,.inr y}
  have xy : x ≠ y := fun e => ne (congrArg A e)
  have size : K.card = 3 := by simp [K,xy]
  have inj : Set.InjOn (label P A) K := by
    apply Finset.card_image_iff.mp
    rw [size]
    simp [K,label,px,py,ne]
  obtain ⟨U,V,u,v⟩ := h.hit reg big d size inj no
  exact ⟨U,V,u,v (.inr x) (by simp [K]),v (.inr y) (by simp [K]),v (.inl a) (by simp [K])⟩

lemma Panel.span (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    {x y : FiveIndex} (ne : A x ≠ A y) :
    let M := fun a => ¬ single (book G (X ∪ Y) (label P A) (label F L)) a x y
    (∀ a, M a → P a = A x ∨ P a = A y) ∨
    ∃ U V, Tight G X Y U V ∧ A x ∈ V ∧ A y ∈ V ∧ ∀ a, M a → P a ∈ V := by
  intro M
  by_cases q : ∀ a, M a → P a = A x ∨ P a = A y
  · exact Or.inl q
  push Not at q
  obtain ⟨a,no,px,py⟩ := q
  obtain ⟨U,V,u,vx,vy,_⟩ := h.singleHit reg big d ne no px py
  let sets := Finset.univ.filter fun W => ∃ T, Tight G X Y T W ∧ A x ∈ W ∧ A y ∈ W
  obtain ⟨W,hw,maxi⟩ := sets.exists_max_image Finset.card ⟨V,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,U,u,vx,vy⟩⟩
  obtain ⟨T,w,wx,wy⟩ := (Finset.mem_filter.mp hw).2
  refine Or.inr ⟨T,W,w,wx,wy,?_⟩
  intro p hp
  by_cases l : P p = A x
  · rwa [l]
  by_cases r : P p = A y
  · rwa [r]
  obtain ⟨C,D',c',dx,dy,m⟩ := h.singleHit reg big d ne hp l r
  have cap := maxi (W ∪ D') (Finset.mem_filter.mpr ⟨Finset.mem_univ _,T ∪ C,
    w.join h reg big c' ne wx wy dx dy,Finset.mem_union_left _ wx,Finset.mem_union_left _ wy⟩)
  have eq : W = W ∪ D' := Finset.eq_of_subset_of_card_le Finset.subset_union_left cap
  rw [eq]
  exact Finset.mem_union_right _ m

lemma Panel.twoSingles (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (strong : Five.SixCut G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    (inj : Function.Injective A) (x y : FiveIndex) (xy : x ≠ y) :
    2 ≤ (Finset.univ.filter fun a =>
      single (book G (X ∪ Y) (label P A) (label F L)) a x y).card := by
  let ok := fun a => single (book G (X ∪ Y) (label P A) (label F L)) a x y
  let M := Finset.univ.filter fun a => ¬ ok a
  have sum : (Finset.univ.filter ok).card + M.card = 4 := by
    rw [show M = Finset.univ.filter (fun a => ¬ ok a) from rfl,Finset.card_filter_add_card_filter_not]
    rfl
  change 2 ≤ (Finset.univ.filter ok).card
  by_contra! less
  have ne := inj.ne xy
  rcases h.span reg big d ne with nod|⟨U,V,u,vx,vy,all⟩
  · have sub : M.image P ⊆ {A x,A y} := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
      simpa only [Finset.mem_insert,Finset.mem_singleton] using nod p (Finset.mem_filter.mp hp).2
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ h.sep,Finset.card_pair ne] at this
    omega
  let K := Finset.univ.filter fun z => label P A z ∈ V
  have hit (z) : z ∈ K ↔ label P A z ∈ V := by simp [K]
  have sub : M ⊆ Finset.univ.filter (fun a => P a ∈ V) := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,all a (Finset.mem_filter.mp ha).2⟩
  have := Finset.card_le_card sub
  have cap := u.few h reg strong d inj K hit (by omega)
  let R := M.image (Sum.inl : J → Nine)
  have size : R.card = M.card := Finset.card_image_of_injective _ Sum.inl_injective
  have sk : insert (.inr x) (insert (.inr y) R) ⊆ K := by
    refine Finset.insert_subset ((hit _).mpr vx) (Finset.insert_subset ((hit _).mpr vy) ?_)
    intro z hz
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hz
    exact (hit _).mpr (all a (Finset.mem_filter.mp ma).2)
  have far (z : FiveIndex) : (.inr z : Nine) ∉ R := by simp [R]
  have b := Finset.card_le_card sk
  rw [Finset.card_insert_of_notMem (by simp [xy,far]),Finset.card_insert_of_notMem (far y)] at b
  omega
lemma Tight.star (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (strong : Five.SixCut G)
    (u : Tight G X Y U V) {z} (vz : z ∈ V) (hot : attached G X Y z) :
    ∃ x ∈ X, ∀ y ∈ V, G.Adj x y := by
  let T := U ∪ V
  have dt : T ⊆ X ∪ Y := Finset.union_subset_union u.left u.right
  have zt : z ∈ T := Finset.mem_union_right _ vz
  have out : 2 ≤ (G.neighborSet z \ (T : Set (Fin n))).ncard :=
    le_trans hot (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr dt)))
  have dro := Force.drop reg zt out
  have six : Force.cut G T = 6 := u.cut h reg
  have sm : (T.erase z).card < 4 := by
    by_contra! lg
    have := h.space
    have := Finset.card_le_card ((Finset.erase_subset z T).trans dt)
    have k : 6 ≤ Force.cut G (T.erase z) := strong _ lg (by omega)
    omega
  have size : T.card = U.card + V.card := Finset.card_union_of_disjoint (h.dis.mono u.left u.right)
  have := u.surplus
  have := Finset.card_erase_add_one zt
  have := Finset.card_pos.mpr u.non
  obtain ⟨x,hx⟩ := u.non
  have eq : G.neighborSet x = (V : Set (Fin n)) := Set.eq_of_subset_of_ncard_le
    (fun y e => u.adj _ hx y e) (by rw [Set.ncard_coe_finset,reg]; omega)
  exact ⟨x,u.left hx,fun y hy => show y ∈ G.neighborSet x by rwa [eq]⟩

lemma Panel.oppositeStar (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (strong : Five.SixCut G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    {a b : J} {x y : FiveIndex} (ab : a ≠ b) (ne : A x ≠ A y)
    (ax : P a = A x) (by' : P b ≠ A y)
    (no : ¬ single (book G (X ∪ Y) (label P A) (label F L)) b x y) :
    b = a + 2 ∧ ∃ w ∈ X, G.Adj w (P a) ∧ G.Adj w (P b) ∧ G.Adj w (A y) := by
  have bx : P b ≠ A x := by rw [← ax]; exact h.sep.ne ab.symm
  obtain ⟨U,V,u,vx,vy,vb⟩ := h.singleHit reg big d ne no bx by'
  have va : P a ∈ V := ax.symm ▸ vx
  have hot : attached G X Y (P a) :=
    d.heavy (show (.inl a : Nine) ≠ .inr x by simp) ax
  obtain ⟨w,wx,t⟩ := u.star h reg strong va hot
  exact ⟨h.opposite w wx _ _ (t _ va) (t _ vb) ab,w,wx,t _ va,t _ vb,t _ vy⟩

lemma Panel.twoStars (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (strong : Five.SixCut G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    (inj : Function.Injective A) (free : ∃ a, ∀ k, P a ≠ A k)
    (ux : U ⊆ X) (vy : V ⊆ Y) (cu : U.card = 2) (cv : V.card = 5)
    (adj : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    (all : ∀ p, P p ∈ V) (links : 3 ≤ (Finset.univ.filter fun k => A k ∈ V).card) : False := by
  let K := Finset.univ.filter fun z => label P A z ∈ V
  have vk (z) : z ∈ K ↔ label P A z ∈ V := by simp [K]
  let D := X ∪ Y
  let T := U ∪ V
  have dt : T ⊆ D := Finset.union_subset_union ux vy
  let f (z : Nine) := (label P A z,label F L z)
  let E := K.image f
  have size : E.card = K.card := Finset.card_image_of_injective _ (fun x y e =>
    d.inj x y (congrArg Prod.fst e) (congrArg Prod.snd e))
  have ed : E ⊆ boundary G D := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hq
    exact crosses.mpr ⟨d.mem z,d.out z,d.tip z⟩
  have et : E ⊆ boundary G T := by
    intro q hq
    obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp hq
    exact crosses.mpr ⟨Finset.mem_union_right _ ((vk _).mp m),fun y => d.out z (dt y),d.tip z⟩
  have t9 : Force.cut G D = 9 := h.shore.edges
  have t9' : Force.cut G T = 9 := by
    have := Force.count_edges c i reg (fun _ z => (h.shore.away _ (ux z)).2.1)
      (fun _ z eq => h.ne (eq.symm.trans (h.shore.other _ (vy z)).2)) adj
    unfold T
    omega
  have five : 6 ≤ Y.card := by
    obtain ⟨a,no⟩ := free
    have sub : Finset.univ.image A ⊆ Y.erase (P a) := by
      intro v m
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp m
      refine Finset.mem_erase.mpr ⟨(no k).symm,?_⟩
      exact (Finset.mem_union.mp (d.mem (.inr k))).resolve_left fun l =>
        h.ne ((h.shore.away _ l).2.1.symm.trans (d.col _))
    have b := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at b
    have := Finset.card_erase_add_one (h.src a)
    omega
  have dim : (D \ T).card = 2 * (Y \ V).card := by
    have a := Finset.card_sdiff_add_card_eq_card dt
    have b := Finset.card_sdiff_add_card_eq_card vy
    have deq : D.card = X.card + Y.card := Finset.card_union_of_disjoint h.dis
    have teq : T.card = U.card + V.card := Finset.card_union_of_disjoint (h.dis.mono ux vy)
    rw [deq,teq] at a
    have := h.shore.card
    omega
  have bal := balance G dt et ed
  have four : (Finset.univ.filter fun p => P p ∈ V).card = 4 := by simp [all,J]
  obtain ⟨b,l⟩ := h.labels d inj V K vk
  have := Finset.card_sdiff_add_card_eq_card vy
  have := h.space
  have := Finset.card_le_card (show D \ T ⊆ X ∪ Y from Finset.sdiff_subset)
  have cut : 4 ≤ Force.cut G (D \ T) := big _ (by omega) (by omega)
  have cut' : 6 ≤ Force.cut G (D \ T) := strong _ (by omega) (by omega)
  omega
def Meets (d : Book) (a : J) (x : FiveIndex) := d.same (.inl a) (.inr x)
def Separate (d : Book) := ∀ x y, d.same (.inr x) (.inr y) → x = y
def Unused (d : Book) (z : FiveIndex) := ∀ a, ¬ Meets d a z

/-- Constraints on traces when the five links have distinct source vertices. -/
structure Sparse (d : Book) : Prop where
  two : ∀ x y, x ≠ y → 2 ≤ (Finset.univ.filter fun a => single d a x y).card
  line : ∀ x y z a b, x ≠ y → a ≠ b → Meets d a z → ¬single d a x y → ¬single d b x y →
    ((Meets d a x ∨ Meets d a y) ∧ (Meets d b x ∨ Meets d b y)) ∨
    (b = a+2 ∧ (Meets d a x ∨ Meets d a y ∨ Meets d b x ∨ Meets d b y))
  stars : ∀ x y z a b, x ≠ y → x ≠ z → y ≠ z → a ≠ b → b ≠ a+2 →
    Meets d a x → Meets d b y → Unused d z →
    ¬single d (a+2) x z → ¬single d (b+2) y z → False

lemma Panel.missingLine (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (strong : Five.SixCut G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    {a b : J} {x y z : FiveIndex} (ab : a ≠ b) (ne : A x ≠ A y)
    (az : P a = A z)
    (na : ¬ single (book G (X ∪ Y) (label P A) (label F L)) a x y)
    (nb : ¬ single (book G (X ∪ Y) (label P A) (label F L)) b x y) :
    ((P a = A x ∨ P a = A y) ∧ (P b = A x ∨ P b = A y)) ∨
    (b = a+2 ∧ (P a = A x ∨ P a = A y ∨ P b = A x ∨ P b = A y)) := by
  rcases h.span reg big d ne with l|⟨U,V,u,vx,vy,t⟩
  · exact Or.inl ⟨l _ na,l _ nb⟩
  have hot : attached G X Y (P a) :=
    d.heavy (show (.inl a : Nine) ≠ .inr z by simp) az
  obtain ⟨w,wx,s⟩ := u.star h reg strong (t a na) hot
  refine Or.inr ⟨h.opposite w wx _ _ (s _ (t a na)) (s _ (t b nb)) ab,?_⟩
  by_contra! no
  obtain ⟨ax,ay,bx,by'⟩ := no
  have sub : ({P a,P b,A x,A y} : Finset (Fin n)) ⊆ V :=
    Finset.insert_subset (t a na) (Finset.insert_subset (t b nb)
      (Finset.insert_subset vx (Finset.singleton_subset_iff.mpr vy)))
  have bound := Set.ncard_le_ncard (show (↑({P a,P b,A x,A y} : Finset (Fin n)) :
    Set (Fin n)) ⊆ G.neighborSet w from fun _ m => s _ (sub m))
  rw [Set.ncard_coe_finset,reg] at bound
  simp [h.sep.ne ab,ax,ay,bx,by',ne] at bound

lemma Panel.sparse (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (strong : Five.SixCut G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    (free : ∃ a, ∀ k, P a ≠ A k)
    (sep : Separate (book G (X ∪ Y) (label P A) (label F L))) :
    Sparse (book G (X ∪ Y) (label P A) (label F L)) := by
  have inj : Function.Injective A := fun _ _ e => sep _ _ e
  refine ⟨h.twoSingles reg big strong d inj,?_,?_⟩
  · exact fun _ _ _ _ _ xy ab az p q => h.missingLine reg big strong d ab (inj.ne xy) az p q
  intro x y z a b xy xz yz ab diff ax by' off no no'
  change P a = A x at ax
  change P b = A y at by'
  change ∀ t, P t ≠ A z at off
  have shift : ∀ k : J, k ≠ k+2 := by decide
  obtain ⟨_,u,ux,ua,ua',uz⟩ := h.oppositeStar reg big strong d (shift a) (inj.ne xz) ax (off _) no
  obtain ⟨_,v,vx,vb,vb',vz⟩ := h.oppositeStar reg big strong d (shift b) (inj.ne yz) by' (off _) no'
  have uv : u ≠ v := by
    intro e
    subst v
    exact diff (h.opposite u ux _ _ ua vb ab)
  let T := insert (A z) (feet P)
  have zy : A z ∈ Y := h.shore.all _ ux _ uz
  have sf (t) : P t ∈ T := Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have outside : A z ∉ feet P := by
    intro m
    obtain ⟨t,_,e⟩ := Finset.mem_image.mp m
    exact off t e
  apply h.twoStars (U:={u,v}) (V:=T) reg big strong d inj free
    (Finset.insert_subset ux (Finset.singleton_subset_iff.mpr vx))
    (Finset.insert_subset zy h.sub) (Finset.card_pair uv) (by
      unfold T; rw [Finset.card_insert_of_notMem outside,h.four]) _ sf
  · have sx : A x ∈ T := ax ▸ sf a
    have sy : A y ∈ T := by' ▸ sf b
    have sub : ({x,y,z} : Finset FiveIndex) ⊆ Finset.univ.filter (fun k => A k ∈ T) := by
      intro k m
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact sx
      · exact sy
      · exact Finset.mem_insert_self _ _
    have bound := Finset.card_le_card sub
    simpa [xy,xz,yz] using bound
  · have aux (w : Fin n) (k : J) (l : G.Adj w (P k)) (r : G.Adj w (P (k+2))) (m : G.Adj w (A z)) :
        ∀ t, G.Adj w t → t ∈ T := by
      have sub : (↑({P k,P (k+2),A z} : Finset (Fin n)) : Set (Fin n)) ⊆ G.neighborSet w := by
        intro t q
        simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at q
        rcases q with rfl|rfl|rfl
        · exact l
        · exact r
        · exact m
      have eq := Set.eq_of_subset_of_ncard_le sub (by
        rw [reg,Set.ncard_coe_finset];simp [h.sep.ne (shift k),off])
      intro t e
      have q := (show t ∈ G.neighborSet w from e)
      rw [← eq,Finset.mem_coe,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at q
      rcases q with rfl|rfl|rfl
      · exact sf _
      · exact sf _
      · exact Finset.mem_insert_self _ _
    intro w m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl
    · exact aux _ _ ua ua' uz
    · exact aux _ _ vb vb' vz

end Octagon

namespace Octagon
open SimpleGraph Classical
open Hexagon (Loc MapV ClosedAt)

def Trace.reindex (l : Trace) (f : Equiv.Perm Nine) : Trace :=
  ⟨fun z => l.use (f z), fun z w => l.pair (f z) (f w)⟩

/-- Transposing two labels attached to the same vertex preserves all traces. -/
def Swap (d : Book) : Prop :=
  ∀ a b, d.same a b → ∀ l, d.has l → d.has (l.reindex (Equiv.swap a b))

variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {i : Fin 2} {D : Finset (Fin n)} {s t : Nine → Fin n}

lemma Bank.reindex (h : Bank c i D s t) (f : Equiv.Perm Nine) (hs : ∀ a, s (f a) = s a)
    (l : Trace) (hl : (book G D s t).has l) :
    (book G D s t).has (l.reindex f) := by
  obtain ⟨m,hm,rfl⟩ := hl
  let W (x) := ∃ a, s a = x ∧ m x = t a
  let b : MapV n := fun x => if p : W x then t (f.symm p.choose) else m x
  have inside (x y) (hy : y ∈ D) : b x = y ↔ m x = y := by
    by_cases p : W x
    · have h1 : t (f.symm p.choose) ≠ y := fun e => h.out _ (e.symm ▸ hy)
      have h2 : m x ≠ y := by
        intro e
        apply h.out p.choose
        rw [← p.choose_spec.2,e]
        exact hy
      simp [b,p,h1,h2]
    · simp [b,p]
  have loc : Loc G D b := by
    constructor
    · intro x hx
      by_cases p : W x
      · have eq : s (f.symm p.choose) = x := by
          rw [← hs (f.symm p.choose), f.apply_symm_apply]
          exact p.choose_spec.1
        rw [show b x = t (f.symm p.choose) from dif_pos p]
        exact (congrArg (fun u => G.Adj u (t (f.symm p.choose))) eq).mp (h.tip (f.symm p.choose))
      · rw [show b x = m x from dif_neg p]
        exact hm.adj x hx
    · intro x hx hy
      have eq := (inside x (b x) hy).mp rfl
      apply (inside _ _ hx).mpr
      rw [← eq]
      exact hm.rev x hx (eq.symm ▸ hy)
  have mark (z) : Mark s t b z ↔ Mark s t m (f z) := by
    unfold Mark
    rw [hs]
    by_cases p : W (s z)
    · rw [show b (s z) = t (f.symm p.choose) from dif_pos p]
      have ez : s (f.symm p.choose) = s z := by
        rw [← hs (f.symm p.choose), f.apply_symm_apply]
        exact p.choose_spec.1
      constructor
      · intro e
        have eq := h.inj _ _ ez e
        have e' : p.choose = f z := (f.apply_symm_apply p.choose).symm.trans (congrArg f eq)
        exact p.choose_spec.2.trans (congrArg t e')
      · intro e
        have eq := h.inj p.choose (f z) (p.choose_spec.1.trans (hs z).symm)
          (p.choose_spec.2.symm.trans e)
        rw [eq,f.symm_apply_apply]
    · rw [show b (s z) = m (s z) from dif_neg p]
      exact iff_of_false (fun e => p ⟨z,rfl,e⟩) (fun e => p ⟨f z,hs z,e⟩)
  have closed (T) : ClosedAt G D b T ↔ ClosedAt G D m T := by
    constructor
    · exact fun hb x hx y hy e ne => hb x hx y hy e (mt (inside _ _ hy).mp ne)
    · exact fun hm x hx y hy e ne => hm x hx y hy e (mt (inside _ _ hy).mpr ne)
  have joined (x y) : Joined G D b x y ↔ Joined G D m x y :=
    ⟨fun r T u => r T ((closed T).mpr u), fun r T u => r T ((closed T).mp u)⟩
  refine ⟨b,loc,?_⟩
  have ne (z w) : f z ≠ f w ↔ z ≠ w :=
    ⟨fun h e => h (congrArg f e), fun h e => h (f.injective e)⟩
  have pair (z w) : Paired G D s t b z w ↔ Paired G D s t m (f z) (f w) := by
    simp only [Paired,mark,joined,hs,ne]
  exact congrArg₂ Trace.mk (funext fun z => propext (mark z))
    (funext fun z => funext fun w => propext (pair z w))

theorem Bank.swap (h : Bank c i D s t) : Swap (book G D s t) := by
  intro a b same l hl
  refine h.reindex _ ?_ l hl
  change s a = s b at same
  intro z
  by_cases za : z = a
  · subst z
    simpa using same.symm
  by_cases zb : z = b
  · subst z
    simpa using same
  rw [Equiv.swap_apply_of_ne_of_ne za zb]

end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y D : Finset (Fin n)} {i j : Fin 2} {F P : J → Fin n}
variable {s t : Nine → Fin n} {m b : MapV n}
lemma arrangeFive {l : Trace} {d : Book} (legal : Legal d) (hl : d.has l) (a : J)
    (sel : ∀ z, l.use z ↔ ∃ b, b ≠ a ∧ z = .inl b) :
    ∃ f : Equiv.Perm FiveIndex, l.pair (.inl a) (.inr (f 0)) ∧
      l.pair (.inr (f 1)) (.inr (f 2)) ∧ l.pair (.inr (f 3)) (.inr (f 4)) := by
  have off : ¬ l.use (.inl a) := by simp [sel]
  have lk (k : FiveIndex) : ¬ l.use (.inr k) := by simp [sel]
  obtain ⟨z,p0,uq⟩ := legal.pairing l hl _ off
  obtain ⟨x,rfl⟩ : ∃ x, z = Sum.inr x := by
    rcases z with w|w
    · have h := legal.endpoints l hl _ _ p0
      exact (h.2.2.1 ((sel _).mpr ⟨w,fun e => h.1 (congrArg Sum.inl e.symm),rfl⟩)).elim
    exact ⟨_,rfl⟩
  have next (y) (yx : y ≠ x) : ∃ z, l.pair (.inr y) (.inr z) ∧ z ≠ y ∧ z ≠ x := by
    obtain ⟨z,p,_⟩ := legal.pairing l hl _ (lk y)
    obtain ⟨ne,_,hz,r⟩ := legal.endpoints l hl _ _ p
    rcases z with w|w
    · by_cases eq : w=a
      · subst w; exact (yx (Sum.inr.inj (uq _ r))).elim
      exact (hz ((sel _).mpr ⟨w,eq,rfl⟩)).elim
    refine ⟨w,p,fun e => ne (congrArg Sum.inr e.symm),?_⟩
    rintro rfl
    have eq := (legal.pairing l hl _ (lk w)).unique r (legal.endpoints l hl _ _ p0).2.2.2
    cases eq
  obtain ⟨y,yx⟩ := (by decide : ∀ x : FiveIndex, ∃ y, y ≠ x) x
  obtain ⟨z,p1,zy,zx⟩ := next y yx
  obtain ⟨u,ux,uy,uz⟩ := (by decide : ∀ x y z : FiveIndex, ∃ u, u ≠ x ∧ u ≠ y ∧ u ≠ z) x y z
  obtain ⟨v,p2,vu,vx⟩ := next u ux
  have vy : v ≠ y := by
    rintro rfl
    exact uz (Sum.inr.inj ((legal.pairing l hl _ (lk v)).unique (legal.endpoints l hl _ _ p2).2.2.2 p1))
  have vz : v ≠ z := by
    rintro rfl
    exact uy (Sum.inr.inj ((legal.pairing l hl _ (lk v)).unique
      (legal.endpoints l hl _ _ p2).2.2.2 (legal.endpoints l hl _ _ p1).2.2.2))
  let f (k : FiveIndex) := if k = 0 then x else if k = 1 then y else
    if k = 2 then z else if k = 3 then u else v
  have inj : Function.Injective f := by
    intro k j eq
    fin_cases k <;> fin_cases j <;> simp [f] at eq ⊢ <;> solve
      | contradiction
      | exact absurd eq.symm (by assumption)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),p0,p1,p2⟩
end Octagon

namespace Octagon
open Classical
def light (d : Book) (i : J) (x y : FiveIndex) :=
  ∃ (l : Trace) (p q : FiveIndex), d.has l ∧
    (∀ a, l.use a ↔ ∃ b, b ≠ i ∧ a = .inl b) ∧
    l.pair (.inr x) (.inr p) ∧ l.pair (.inr y) (.inr q) ∧
    x ≠ p ∧ x ≠ y ∧ x ≠ q ∧ p ≠ y ∧ p ≠ q ∧ y ≠ q

def Occurs (d : Book) (U V : Nine → Prop) :=
  ∃ l, d.has l ∧ l.use = U ∧ l.divides V
def Rest (U V : Nine → Prop) (a : Nine) := ¬ U a ∧ ¬ V a

variable {d : Book} {l : Trace} {U V : Nine → Prop} {a b c : Nine}
lemma Legal.flipOcc (h : Legal d) (x : Occurs d U V) : Occurs d V U := by
  obtain ⟨l,m,rfl,t⟩ := x
  exact h.change _ m _ t

lemma Legal.restOcc (h : Legal d) (x : Occurs d U V) : Occurs d U (Rest U V) := by
  obtain ⟨l,m,rfl,t⟩ := x
  refine ⟨l,m,rfl,fun _ e z => z.1 e,?_⟩
  intro a b ab
  obtain ⟨_,u,v,_⟩ := h.endpoints _ m _ _ ab
  simp [Rest,u,v,t.2 a b ab]

lemma Legal.turn (h : Legal d) (hl : d.has l) (p : l.pair a b) : l.pair b a :=
  (h.endpoints _ hl _ _ p).2.2.2
lemma Legal.only (h : Legal d) (hl : d.has l) (p : l.pair a b) (q : l.pair a c) : b = c :=
  (h.pairing _ hl _ (h.endpoints _ hl _ _ p).2.1).unique p q

def spokes (i : J) (z : Nine) := ∃ b, b ≠ i ∧ z = .inl b
def select (i : J) (x y : FiveIndex) (z : Nine) :=
  z = .inl i ∨ z = .inr x ∨ z = .inr y

lemma Legal.light_iff (h : Legal d) (i : J) {x y : FiveIndex} (xy : x ≠ y) :
    light d i x y ↔ Occurs d (spokes i) (select i x y) := by
  constructor
  · rintro ⟨t,p,q,ht,sel,xp,yq,px,_,xq,py,pq,yq'⟩
    have pin : t.use = spokes i := funext fun z => propext (sel z)
    refine ⟨t,ht,pin,?_,?_⟩
    · rintro z hz
      obtain ⟨k,ki,rfl⟩ := (sel _).mp hz
      simp [select,ki]
    have left {u v} (uv : t.pair u v) (a : select i x y u) (b : select i x y v) : False := by
      have ex {z} (e : t.pair (.inr x) z) : ¬select i x y z := by
        rw [h.only ht e xp]; simp [select,px.symm,py]
      have ey {z} (e : t.pair (.inr y) z) : ¬select i x y z := by
        rw [h.only ht e yq]; simp [select,xq.symm,yq'.symm]
      rcases a with rfl|rfl|rfl
      · rcases b with rfl|rfl|rfl
        · exact (h.endpoints _ ht _ _ uv).1 rfl
        · exact ex (h.turn ht uv) (Or.inl rfl)
        exact ey (h.turn ht uv) (Or.inl rfl)
      · exact ex uv b
      exact ey uv b
    have outside {u v} (uv : t.pair u v) (a : ¬select i x y u) (b : ¬select i x y v) :
        ∃ s, u = .inr s ∧ s ≠ x ∧ s ≠ p ∧ s ≠ y ∧ s ≠ q := by
      rcases u with w|w
      · exact ((h.endpoints _ ht _ _ uv).2.1 ((sel _).mpr
          ⟨w,fun e => a (Or.inl (congrArg Sum.inl e)),rfl⟩)).elim
      refine ⟨w,rfl,fun e => a (Or.inr (Or.inl (congrArg Sum.inr e))),?_,
        fun e => a (Or.inr (Or.inr (congrArg Sum.inr e))),?_⟩
      · rintro rfl
        exact b (Or.inr (Or.inl (h.only ht uv (h.turn ht xp))))
      rintro rfl
      exact b (Or.inr (Or.inr (h.only ht uv (h.turn ht yq))))
    intro u v uv
    refine ⟨left uv,fun bv => ?_⟩
    by_contra au
    obtain ⟨s,rfl,sx,sp,sy,sq⟩ := outside uv au bv
    obtain ⟨r,rfl,rx,rp,ry,rq⟩ := outside (h.turn ht uv) bv au
    have sr : s ≠ r := fun e => (h.endpoints _ ht _ _ uv).1 (congrArg Sum.inr e)
    have bound := Finset.card_le_univ ({s,r,x,p,y,q} : Finset FiveIndex)
    simp [sr,sx,sp,sy,sq,rx,rp,ry,rq,px,xy,xq,py,pq,yq',FiveIndex] at bound
  rintro ⟨t,ht,sel,split⟩
  have other {k : FiveIndex} (m : select i x y (.inr k)) :
      ∃ s, t.pair (.inr k) (.inr s) ∧ s ≠ x ∧ s ≠ y := by
    obtain ⟨z,e,_⟩ := h.pairing _ ht (.inr k) (by simp [sel,spokes])
    have no := (split.2 _ _ e).mp m
    rcases z with w|w
    · have unused := (h.endpoints _ ht _ _ e).2.2.1
      rw [sel] at unused
      exact (unused ⟨w,fun eq => no (Or.inl (congrArg Sum.inl eq)),rfl⟩).elim
    exact ⟨w,e,fun a => no (Or.inr (Or.inl (congrArg Sum.inr a))),
      fun a => no (Or.inr (Or.inr (congrArg Sum.inr a)))⟩
  obtain ⟨p,xp,px,py⟩ := other (k:=x) (Or.inr (Or.inl rfl))
  obtain ⟨q,yq,qx,qy⟩ := other (k:=y) (Or.inr (Or.inr rfl))
  refine ⟨t,p,q,ht,fun z => by rw [sel];rfl,xp,yq,px.symm,xy,qx.symm,py,?_,qy.symm⟩
  rintro rfl
  exact xy (Sum.inr.inj (h.only ht (h.turn ht xp) (h.turn ht yq)))
namespace Rank
open Finset
def Triple (d : Book) (a b c : Nine) :=
  ∃ l, d.has l ∧ ∀ z, l.use z → z = a ∨ z = b ∨ z = c
def On (d : Book) (a b c : Nine) := ¬ Triple d a b c
variable {d : Book} {l : Trace} {a b c x y z : Nine}

lemma triple (h : Legal d) (t : Triple d a b c) :
    ∃ l, d.has l ∧ l.use = fun z => z ∈ ({a,b,c} : Finset Nine) := by
  obtain ⟨l,m,t⟩ := t
  have sub : univ.filter l.use ⊆ ({a,b,c} : Finset Nine) := by
    intro w e
    simpa using t w (mem_filter.mp e).2
  have le : ({a,b,c} : Finset Nine).card ≤ (univ.filter l.use).card := by
    rw [h.size l m]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (by simp)) 1)
  have e := eq_of_subset_of_card_le sub le
  exact ⟨l,m,funext fun w => propext (by simp [← e])⟩

lemma through (h : Legal d) (m : d.has l) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u : l.use a) (v : l.use b) (w : l.use c) : Triple d a b c := by
  have sub : ({a,b,c} : Finset Nine) ⊆ univ.filter l.use := by
    simp [insert_subset_iff, u,v,w]
  have e := eq_of_subset_of_card_le sub (by simp [ab,ac,bc,h.size l m])
  refine ⟨l,m,fun t ht => ?_⟩
  have mem : t ∈ ({a,b,c} : Finset Nine) := by rw [e];simp [ht]
  simpa using mem

lemma On.flip (t : On d a b c) : On d b a c := by
  rintro ⟨l,m,u⟩
  exact t ⟨l,m,fun z hz => by have := u z hz; tauto⟩
lemma On.move (t : On d a b c) : On d a c b := by
  rintro ⟨l,m,u⟩
  exact t ⟨l,m,fun z hz => by have := u z hz; tauto⟩

lemma On.slide (p : On d a b x) (q : On d a b y) (h : Legal d)
    (ab : ¬d.same a b) : On d a x y := by
  rintro t
  obtain ⟨l,m,u,v,w⟩ := h.exchange a b x y ab t
  have off (r : Nine) (e : l.use r) (s : On d a b r) : r = a ∨ r = b := by
    by_contra! no
    exact s (through h m (fun w => ab (w ▸ h.equiv.refl a)) no.1.symm no.2.symm u v e)
  rcases w with w|w
  · rcases off _ w p with rfl|rfl
    · obtain ⟨r,o,s⟩ := t
      exact q ⟨r,o,fun z hz => by have t := s z hz; clear * - t; tauto⟩
    · exact q t
  rcases off _ w q with rfl|rfl
  · obtain ⟨r,o,s⟩ := t
    exact p ⟨r,o,fun z hz => by have t := s z hz; clear * - t; tauto⟩
  exact p.move t

lemma On.join (p : On d a b x) (q : On d a b y) (r : On d a b z) (h : Legal d)
    (ab : ¬d.same a b) : On d x y z := by
  by_cases ax : d.same a x
  · have bx : ¬ d.same b x := fun bx => ab (h.equiv.trans ax (h.equiv.symm bx))
    have ba : ¬ d.same b a := fun e => ab (h.equiv.symm e)
    exact (p.flip.slide q.flip h ba).flip.slide (p.flip.slide r.flip h ba).flip h
      (fun e => bx (h.equiv.symm e))
  exact (p.slide q h ab).flip.slide (p.slide r h ab).flip h (fun e => ax (h.equiv.symm e))

lemma On.self (h : Legal d) (a b : Nine) : On d a b a := by
  rintro t
  obtain ⟨l,m,s⟩ := triple h t
  have n := h.size _ m
  have sub : univ.filter l.use ⊆ ({a,b} : Finset Nine) := by
    intro w e
    have z := (mem_filter.mp e).2
    simp [s] at z
    simpa [or_comm] using z
  have f := (card_le_card sub).trans (card_insert_le _ _)
  simp [n] at f

lemma outside (h : Legal d) (ab : ¬ d.same a b) (m : d.has l) :
    ∃ x y, l.pair x y ∧ ¬ On d a b x ∧ ¬ On d a b y := by
  by_contra neg
  let f := Fintype.equivFin Nine
  let S := fun u => On d a b u ∧ ∃ v, l.pair u v ∧ (On d a b v → f u < f v)
  have cut : l.divides S := by
    refine ⟨fun z hz o => ?_,fun u v e => ?_⟩
    · obtain ⟨_,w,r,_⟩ := o
      exact (h.endpoints _ m _ _ r).2.1 hz
    have ne := f.injective.ne (h.endpoints _ m _ _ e).1
    have su : S u ↔ On d a b u ∧ (On d a b v → f u < f v) := by
      exact ⟨fun ⟨p,w,r,k⟩ => ⟨p,h.only m r e ▸ k⟩,fun ⟨p,k⟩ => ⟨p,v,e,k⟩⟩
    have sv : S v ↔ On d a b v ∧ (On d a b u → f v < f u) := by
      exact ⟨fun ⟨p,w,r,k⟩ => ⟨p,h.only m r (h.turn m e) ▸ k⟩,
        fun ⟨p,k⟩ => ⟨p,u,h.turn m e,k⟩⟩
    rw [su,sv]
    have some : On d a b u ∨ On d a b v := by
      by_contra! no
      exact neg ⟨u,v,e,no⟩
    by_cases U : On d a b u
    · by_cases V : On d a b v
      · simp [U,V,le_iff_lt_or_eq,ne]
      simp [U,V]
    simp [U,some.resolve_left U]
  obtain ⟨r,mr,s,_⟩ := h.change _ m _ cut
  obtain ⟨x,y,z,xy,xz,yz,E⟩ := card_eq_three.mp (h.size r mr)
  have M (w) (i : w ∈ ({x,y,z} : Finset Nine)) : r.use w := (mem_filter.mp (E.symm ▸ i)).2
  have on (w) (i : w ∈ ({x,y,z} : Finset Nine)) : On d a b w := by
    have su : S w := s ▸ M w i
    exact su.1
  exact ((on x (by simp)).join (on y (by simp)) (on z (by simp)) h ab)
    (through h mr xy xz yz (M x (by simp)) (M y (by simp)) (M z (by simp)))
end Rank

namespace Rank
open Finset
variable {d : Book} {l : Trace} {i j k v : J} {a b c u w x : FiveIndex}

lemma missing (h : Legal d) : ¬ single d i a b ↔ On d (.inr a) (.inr b) (.inl i) := by
  constructor
  · intro no t
    obtain ⟨l,m,s⟩ := triple h t
    apply no
    refine ⟨l,m,?_⟩
    rw [s]
    funext z
    apply propext
    simp only [mem_insert, mem_singleton]
    tauto
  rintro no ⟨l,m,s⟩
  apply no
  refine ⟨l,m,fun z hz => ?_⟩
  simp only [s,mem_insert,mem_singleton] at hz
  tauto

lemma anchor (h : Legal d) (sep : Separate d) (ab : a ≠ b)
    (u : ¬single d i a b) (v : ¬single d j a b) :
    On d (.inl i) (.inl j) (.inr a) ∧ On d (.inl i) (.inl j) (.inr b) := by
  have ne : ¬ d.same (.inr a) (.inr b) := fun r => ab (sep _ _ r)
  have f := (missing h).mp u
  have g := (missing h).mp v
  exact ⟨f.join g (.self h _ _) h ne, f.join g (On.self h _ _).flip h ne⟩

lemma common (h : Legal d) (sep : Separate d) (ab : a ≠ b)
    (u : ¬single d i a b) (v : ¬single d j a b)
    (p : ¬single d i a c)
    (r : single d j a c) : Meets d i a := by
  by_contra no
  have ne : ¬ d.same (.inr a) (.inl i) := fun e => no (h.equiv.symm e)
  have f := ((missing h).mp u).slide ((missing h).mp v) h (fun e => ab (sep _ _ e))
  have g := ((missing h).mp p).move
  exact ((missing h).mpr (g.slide f h ne)) r

lemma complete (h : Legal d) (ij : i ≠ j) (p : On d (.inl i) (.inl j) (.inr a))
    (q : On d (.inl i) (.inl j) (.inr b)) :
    ¬single d i a b ∧ ¬single d j a b := by
  have ne : ¬ d.same (.inl i) (.inl j) := fun r => ij (h.distinct _ _ r)
  exact ⟨(missing h).mpr (p.join q (.self h _ _) h ne),
    (missing h).mpr (p.join q (On.self h _ _).flip h ne)⟩

lemma size (h : Legal d) (sep : Separate d) (law : Sparse d) (ab : a ≠ b) :
    (univ.filter (On d (.inr a) (.inr b))).card ≤ 5 := by
  let L := On d (.inr a) (.inr b)
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (law.two a b ab)
  have no (z : J) (e : single d z a b) : ¬L (.inl z) :=
    fun m => (missing h).mpr m e
  have far : ¬ d.same (.inl i) (.inl j) := fun r => ij (h.distinct _ _ r)
  obtain ⟨l,m,ei,ej⟩ := h.extend _ _ far
  obtain ⟨x,y,p,nx,ny⟩ := outside h (show ¬ d.same (.inr a) (.inr b) from
    fun e => ab (sep _ _ e)) m
  have ni := no _ (mem_filter.mp hi).2
  have nj := no _ (mem_filter.mp hj).2
  have sub : ({x,y,.inl i,.inl j} : Finset Nine) ⊆ (univ.filter L)ᶜ := by
    simp [insert_subset_iff,ni,nj,show ¬L x from nx,show ¬L y from ny]
  obtain ⟨xy,u,v,_⟩ := h.endpoints _ m _ _ p
  have xi : x ≠ .inl i := fun e => u (e.symm ▸ ei)
  have xj : x ≠ .inl j := fun e => u (e.symm ▸ ej)
  have yi : y ≠ .inl i := fun e => v (e.symm ▸ ei)
  have yj : y ≠ .inl j := fun e => v (e.symm ▸ ej)
  have count := card_le_card sub
  rw [card_compl] at count
  simp [xy,xi,xj,yi,yj,ij,Nine,J,FiveIndex] at count
  change (univ.filter L).card ≤ 5
  omega

lemma unequal (h : Legal d) (sep : Separate d) (law : Sparse d)
    (ij : i ≠ j) (ab : a ≠ b) (ac : a ≠ c) (au : a ≠ u) (bc : b ≠ c) (bu : b ≠ u)
    (cu : c ≠ u) (p : ¬single d i a b) (q : ¬single d j a b)
    (r : ¬single d i c u) (s : ¬single d j c u) : False := by
  have ok : ¬d.same (.inl i) (.inl j) := fun e => ij (h.distinct _ _ e)
  obtain ⟨x,y⟩ := anchor h sep ab p q
  obtain ⟨z,w⟩ := anchor h sep cu r s
  have f := (missing h).mp p
  have g := (missing h).mp q
  have m := x.join y z h ok
  have n := x.join y w h ok
  have e := On.self h (.inr a) (.inr b)
  have t := (On.self h (.inr b) (.inr a)).flip
  have sub : ({.inl i,.inl j,.inr a,.inr b,.inr c,.inr u} : Finset Nine) ⊆
      univ.filter (On d (.inr a) (.inr b)) := by
    simp [insert_subset_iff,f,g,m,n,e,t]
  have count := (card_le_card sub).trans (size h sep law ab)
  simp [ij,ab,ac,au,bc,bu,cu] at count

lemma forcePair (h : Legal d) (sep : Separate d) (ab : a ≠ b)
    (p : ¬ single d i a b) (q : ¬ single d j a b) (m : d.has l)
    {X Y : Nine} (cov : ∀ t : Nine,
      t = .inl i ∨ t = .inl j ∨ t = .inr a ∨ t = .inr b ∨ l.use t ∨ t = X ∨ t = Y) :
    l.pair X Y := by
  have far : ¬d.same (.inr a) (.inr b) := fun e => ab (sep _ _ e)
  obtain ⟨z,t,g,u,v⟩ := outside h far m
  have hit {y : Nine} (e : ¬l.use y) (f : ¬ On d (.inr a) (.inr b) y) : y = X ∨ y = Y := by
    rcases cov y with rfl|rfl|rfl|rfl|x|x
    · exact (f ((missing h).mp p)).elim
    · exact (f ((missing h).mp q)).elim
    · exact (f (.self h _ _)).elim
    · exact (f (On.self h _ _).flip).elim
    · exact (e x).elim
    exact x
  have k := h.endpoints _ m _ _ g
  rcases hit k.2.1 u with rfl|rfl <;> rcases hit k.2.2.1 v with rfl|rfl
  · exact (k.1 rfl).elim
  · exact g
  · exact h.turn m g
  exact (k.1 rfl).elim

lemma fixed (h : Legal d) (sep : Separate d)
    (ij : i ≠ j) (ik : i ≠ k) (iv : i ≠ v) (jk : j ≠ k) (jv : j ≠ v) (kv : k ≠ v)
    (ab : a ≠ b) (ac : a ≠ c) (au : a ≠ u) (aw : a ≠ w)
    (bc : b ≠ c) (bu : b ≠ u) (bw : b ≠ w) (cu : c ≠ u) (cw : c ≠ w) (uw : u ≠ w)
    (p : ¬ single d i a b) (q : ¬ single d j a b)
    (m : d.has l) (sel : l.use = select k c u) : l.pair (.inl v) (.inr w) := by
  apply forcePair h sep ab p q m
  rintro (t|t)
  · by_contra! no
    simp [sel,select] at no
    have := card_le_univ ({t,i,j,k,v} : Finset J)
    obtain ⟨a1,a2,a3,a4⟩ := no
    simp [a1,a2,a3,a4,ij,ik,iv,jk,jv,kv,J] at this
  by_contra! no
  simp [sel,select] at no
  have := card_le_univ ({t,a,b,c,u,w} : Finset FiveIndex)
  obtain ⟨a1,a2,⟨a3,a4⟩,a6⟩ := no
  simp [a1,a2,a3,a4,a6,ab,ac,au,aw,bc,bu,bw,cu,cw,uw,FiveIndex] at this

lemma transfer (h : Legal d) (sep : Separate d)
    (ij : i ≠ j) (ik : i ≠ k) (iv : i ≠ v) (jk : j ≠ k) (jv : j ≠ v) (kv : k ≠ v)
    (ab : a ≠ b) (ac : a ≠ c) (au : a ≠ u) (aw : a ≠ w)
    (bc : b ≠ c) (bu : b ≠ u) (bw : b ≠ w) (cu : c ≠ u) (cw : c ≠ w) (uw : u ≠ w)
    (p : ¬ single d i a b) (q : ¬ single d j a b) :
    ¬ Occurs d (select k c u) (select v a w) := by
  rintro ⟨l,m,sel,t⟩
  have yes := fixed h sep ij ik iv jk jv kv ab ac au aw bc bu bw cu cw uw p q m sel
  exact (t.2 _ _ yes).mp (.inl rfl) (.inr (.inr rfl))
end Rank


namespace Slots
variable {d : Book} {l : Trace} {i j : J} {a b c u : FiveIndex}

def unselected (x y : FiveIndex) (t : Nine) := ∃ k, k ≠ x ∧ k ≠ y ∧ t = .inr k

lemma off (i : J) (a b : FiveIndex) :
    Rest (spokes i) (select i a b) = unselected a b := by
  funext z
  rcases z with t|t <;> simp [Rest,spokes,select,unselected]

lemma on (i : J) (a b : FiveIndex) :
    Rest (spokes i) (unselected a b) = select i a b := by
  funext z
  rcases z with t|t <;> simp [Rest,spokes,select,unselected]
  tauto

lemma support (h : Legal d) (ab : a ≠ b) :
    light d i a b ↔ Occurs d (unselected a b) (spokes i) := by
  rw [h.light_iff i ab]
  constructor
  · intro o
    have t := h.restOcc o
    rw [off] at t
    exact h.flipOcc t
  intro o
  have t := h.restOcc (h.flipOcc o)
  rw [on] at t
  exact t

lemma available (h : Legal d) (ab : a ≠ b) (p : light d i a b) : single d i a b := by
  obtain ⟨l,m,e,_⟩ := h.flipOcc ((h.light_iff _ ab).mp p)
  exact ⟨l,m,by rw [e]; funext z; simp [select]⟩

lemma rematch (h : Legal d) (m : d.has l) (f : l.use = unselected a b)
    (s : l.divides (spokes i)) :
    ∃ j, j ≠ i ∧ l.pair (.inl i) (.inl j) ∧ l.divides (spokes j) := by
  obtain ⟨z,p,_⟩ := h.pairing _ m (.inl i) (by simp [f,unselected])
  obtain ⟨j,ji,rfl⟩ := show spokes i z from by
    by_contra v
    simpa [spokes] using (s.2 _ _ p).mpr v
  refine ⟨j,ji,p,?_,?_⟩
  · intro x u
    rw [f] at u
    obtain ⟨r,_,_,rfl⟩ := u
    simp [spokes]
  have changeAt {x : Nine} (u : x ≠ .inl i) (v : x ≠ .inl j) :
      spokes j x ↔ spokes i x := by
    rcases x with k|k
    · have a : k ≠ i := fun e => u (congrArg Sum.inl e)
      have b : k ≠ j := fun e => v (congrArg Sum.inl e)
      simp [spokes,a,b]
    simp [spokes]
  have same {x y : Nine} (q : l.pair x y) (u : x ≠ .inl i) (v : x ≠ .inl j) :
      y ≠ .inl i ∧ y ≠ .inl j := by
    constructor
    · rintro rfl
      exact v (h.only m (h.turn m q) p)
    rintro rfl
    exact u (h.only m (h.turn m q) (h.turn m p))
  intro x y q
  by_cases u : x = .inl i
  · subst x
    rw [h.only m q p]
    simp [spokes,ji.symm]
  by_cases v : x = .inl j
  · subst x
    rw [h.only m q (h.turn m p)]
    simp [spokes,ji.symm]
  obtain ⟨g,k⟩ := same q u v
  rw [changeAt u v,changeAt g k]
  exact s.2 x y q

lemma two (h : Legal d) (ab : a ≠ b) (p : light d i a b) :
    ∃ j, j ≠ i ∧ light d j a b := by
  obtain ⟨l,m,f,s⟩ := (support h ab).mp p
  obtain ⟨j,ne,_,q⟩ := rematch h m f s
  exact ⟨j,ne,(support h ab).mpr ⟨l,m,f,q⟩⟩

def row (d : Book) (i j : J) (a b c u : FiveIndex) :=
  Occurs d (select i a b) (select j c u)

lemma transpose (h : Legal d) :
    row d i j a b c u ↔ row d j i c u a b := ⟨h.flipOcc,h.flipOcc⟩

lemma rowOff (ab : row d i j a b c u) : i ≠ j ∧ a ≠ c ∧ a ≠ u ∧ b ≠ c ∧ b ≠ u := by
  obtain ⟨l,_,f,s⟩ := ab
  have no := s.1
  rw [f] at no
  exact ⟨fun e => no _ (Or.inl rfl) (Or.inl (congrArg Sum.inl e)),
    fun e => no _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl (congrArg Sum.inr e))),
    fun e => no _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (congrArg Sum.inr e))),
    fun e => no _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl (congrArg Sum.inr e))),
    fun e => no _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (congrArg Sum.inr e)))⟩
end Slots

end Octagon
namespace Octagon
open SimpleGraph Classical Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)}
variable {P : J → Fin n} {A : FiveIndex → Fin n}

/-- Two tight neighborhoods with a common labelled neighbor cannot together
contain all four spokes and three different link endpoints. -/
lemma contacts (grow : ∀ {U V}, U ⊆ X → V ⊆ Y → U.Nonempty →
    (∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V) → U.card + 2 ≤ V.card)
    (thin : ∀ {U V t}, Tight G X Y U V → t ∈ V →
      2 ≤ (G.neighborSet t \ (↑(U ∪ V) : Set (Fin n))).ncard → U.card = 1)
    (six : ∀ {U V}, Tight G X Y U V → (∀ p, P p ∈ V) →
      3 ≤ (univ.filter fun k => A k ∈ V).card → False)
    (stars : ∀ {U V}, U ⊆ X → V ⊆ Y → U.card = 2 → V.card = 5 →
      (∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V) → (∀ p, P p ∈ V) →
      3 ≤ (univ.filter fun k => A k ∈ V).card → False)
    (dis : Disjoint X Y) {U V W Z : Finset (Fin n)} (a : Tight G X Y U V) (b : Tight G X Y W Z)
    {t r} (tv : t ∈ V) (tz : t ∈ Z) (tr : G.Adj t r) (rr : r ∉ X ∪ Y)
    (sp : ∀ p, P p ∈ V ∪ Z) (links : 3 ≤ (univ.filter fun k => A k ∈ V ∪ Z).card) : False := by
  have ux := Finset.union_subset a.left b.left
  have vy := Finset.union_subset a.right b.right
  have nz : (U ∪ W).Nonempty := a.non.mono subset_union_left
  have adj (x) (hx : x ∈ U ∪ W) (y) (e : G.Adj x y) : y ∈ V ∪ Z := by
    rcases mem_union.mp hx with l|m
    · exact mem_union_left _ (a.adj _ l _ e)
    exact mem_union_right _ (b.adj _ m _ e)
  have notT : (U ∪ W).card + 3 ≤ (V ∪ Z).card := by
    have := grow ux vy nz adj
    by_contra! h
    exact six ⟨ux,vy,nz,adj,by omega⟩ sp links
  have small : (V ∩ Z).card ≤ (U ∩ W).card + 1 := by
    have := a.surplus
    have := b.surplus
    have := card_union_add_card_inter U W
    have := card_union_add_card_inter V Z
    omega
  have off : Disjoint U W := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra h
    have e := grow (inter_subset_left.trans a.left) (inter_subset_left.trans a.right)
      (nonempty_iff_ne_empty.mpr h) (fun x hx y q =>
        mem_inter.mpr ⟨a.adj _ (mem_inter.mp hx).1 _ q,b.adj _ (mem_inter.mp hx).2 _ q⟩)
    omega
  have one {I J K M} (i : Tight G X Y I J) (k : Tight G X Y K M)
      (dk : Disjoint I K) (j : t ∈ J) (m : t ∈ M) : I.card = 1 := by
    have ex : ∃ w ∈ K, G.Adj w t := by
      by_contra! no
      have := grow k.left ((erase_subset t M).trans k.right) k.non
        (fun x hx y e => mem_erase.mpr ⟨fun h => no x hx (h ▸ e),k.adj _ hx _ e⟩)
      have := card_erase_add_one m
      have := k.surplus
      omega
    obtain ⟨w,hw,q⟩ := ex
    have wr : w ≠ r := fun e => rr (mem_union_left _ (e ▸ k.left hw))
    have sub : (↑({w,r} : Finset (Fin n)) : Set (Fin n)) ⊆
        G.neighborSet t \ (↑(I ∪ J) : Set (Fin n)) := by
      intro z e
      simp only [mem_coe,mem_insert,mem_singleton] at e
      rcases e with rfl|rfl
      · exact ⟨q.symm,fun l => (mem_union.mp l).elim
          (fun h => disjoint_left.mp dk h hw) (fun h => disjoint_left.mp dis (k.left hw) (i.right h))⟩
      exact ⟨tr,fun h => rr (union_subset_union i.left i.right h)⟩
    exact thin i j (by simpa [wr] using Set.ncard_le_ncard sub)
  have cu : (U ∪ W).card = 2 := by
    rw [card_union_of_disjoint off,one a b off tv tz,one b a off.symm tz tv]
  have cv : (V ∪ Z).card = 5 := by
    have := a.surplus
    have := b.surplus
    have := card_union_add_card_inter V Z
    have := card_pos.mpr (show (V ∩ Z).Nonempty from ⟨t,mem_inter.mpr ⟨tv,tz⟩⟩)
    have := one a b off tv tz
    have := one b a off.symm tz tv
    omega
  exact stars ux vy cu cv adj sp links

lemma intersect_of_span {ok : J → FiveIndex → FiveIndex → Prop}
    (inj : Function.Injective P)
    (wide : ∀ x y, x ≠ y → 2 ≤ (univ.filter fun k => ok k x y).card)
    (safe : ∀ k x y, x ≠ y → ok k x y → P k ≠ A x)
    (span : ∀ x y, x ≠ y →
      (∀ a, ¬ok a x y → P a = A x ∨ P a = A y) ∨
      ∃ U V, Tight G X Y U V ∧ A x ∈ V ∧ A y ∈ V ∧ ∀ a, ¬ok a x y → P a ∈ V)
    (narrow : ∀ {U V W Z}, Tight G X Y U V → Tight G X Y W Z →
      ∀ x, A x ∈ V → A x ∈ Z → (∀ p, P p ∈ V ∪ Z) →
      3 ≤ (univ.filter fun k => A k ∈ V ∪ Z).card → False)
    (x y z : FiveIndex) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ k, ok k x y ∧ ok k x z := by
  by_contra! no
  have two {a b} (xa : x ≠ a) (xb : x ≠ b) (bad : ∀ k, ok k x a → ¬ok k x b) :
      ∃ U V, Tight G X Y U V ∧ A x ∈ V ∧ A a ∈ V ∧ ∀ k, ¬ok k x a → P k ∈ V := by
    rcases span x a xa with h|h
    · let F := univ.filter fun k => ok k x b
      have ea (k) (m : k ∈ F) : P k = A a := by
        have q := (mem_filter.mp m).2
        exact (h _ (fun u => bad _ u q)).resolve_left (safe _ _ _ xb q)
      have small : F.card ≤ 1 := card_le_one.mpr (fun k hk j hj => inj ((ea k hk).trans (ea j hj).symm))
      exact (Nat.not_succ_le_self 1 (le_trans (wide _ _ xb) small)).elim
    exact h
  obtain ⟨U,V,a,vx,vy,t⟩ := two xy xz no
  obtain ⟨W,Z,b,zx,zz,u⟩ := two xz xy (fun k i j => no k j i)
  apply narrow a b x vx zx
  · intro p
    by_cases q : ok p x y
    · exact mem_union_right _ (u _ (no p q))
    exact mem_union_left _ (t _ q)
  have incl : ({x,y,z} : Finset FiveIndex) ⊆ univ.filter fun k => A k ∈ V ∪ Z := by
    intro k q
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at q
    rcases q with rfl|rfl|rfl
    · exact mem_union_left _ vx
    · exact mem_union_left _ vy
    exact mem_union_right _ zz
  simpa [xy,xz,yz] using card_le_card incl

end Octagon


namespace Octagon
open SimpleGraph Classical Finset
open Hexagon (Enough)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y : Finset (Fin n)} {i j : Fin 2} {F P : J → Fin n} {A L : FiveIndex → Fin n}

def Contact (d : Book) := ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
  ∃ k, single d k x y ∧ single d k x z

lemma Panel.contact (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (strong : Five.SixCut G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    (free : ∃ a, ∀ k, P a ≠ A k)
    (sep : Separate (book G (X ∪ Y) (label P A) (label F L)))
    (law : Legal (book G (X ∪ Y) (label P A) (label F L))) :
    Contact (book G (X ∪ Y) (label P A) (label F L)) := by
  have inj : Function.Injective A := fun _ _ e => sep _ _ e
  apply intersect_of_span (G:=G) (X:=X) (Y:=Y) (A:=A) h.sep
    (h.twoSingles reg big strong d inj) _
    (fun _ _ xy => h.span reg big d (inj.ne xy))
  · intro U V W Z a b x tv tz sp links
    apply contacts (G:=G) (P:=P) (A:=A) (fun {_ _} => h.grow reg big) _ _
      (fun {_ _} => h.twoStars reg big strong d inj free) h.dis a b tv tz
      (d.tip (.inr x)) (d.out (.inr x)) sp links
    · intro I J t w tj out
      have sub := union_subset_union w.left w.right
      have drop := Force.drop reg (mem_union_right I tj) out
      have sm : ((I ∪ J).erase t).card < 4 := by
        by_contra! lg
        have := h.space
        have := card_le_card ((erase_subset t _).trans sub)
        have cut : 6 ≤ Force.cut G ((I ∪ J).erase t) := strong _ lg (by omega)
        have := w.cut h reg
        omega
      have := card_union_of_disjoint (h.dis.mono w.left w.right)
      have := w.surplus
      have := card_erase_add_one (mem_union_right I tj)
      have := card_pos.mpr w.non
      omega
    intro I B w all many
    let K := univ.filter fun k => label P A k ∈ B
    have mem (k) : k ∈ K ↔ label P A k ∈ B := by simp [K]
    have four : (univ.filter fun a => P a ∈ B).card = 4 := by simp [all,J]
    have u := w.few h reg strong d inj K mem (by omega)
    have v := (h.labels d inj B K mem).1
    omega
  intro k x y _ s e
  obtain ⟨l,m,u⟩ := s
  have eq := law.apart _ m (.inl k) (.inr x) e (by simp [u]) (by simp [u])
  cases eq
end Octagon

namespace Octagon.Patch
open SimpleGraph Classical Finset Hexagon
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D T : Finset (Fin n)}
variable {m b g r u v : MapV n} {B : Fin n → Fin n → Prop}

def Cross (B : Fin n → Fin n → Prop) (T : Finset (Fin n)) (m : MapV n) (x : Fin n) :=
  x ∈ T ∧ B x (m x) ∧ m x ∉ T

structure Packet (G : SimpleGraph (Fin n)) (B : Fin n → Fin n → Prop) (D T : Finset (Fin n))
    (m b g : MapV n) : Prop where
  good : Trio G D m b g
  red : ∀ x, ¬ Cross B T m x
  blue : ∀ x y, Cross B T b x → Cross B T b y → x = y
  green : ∀ x y, Cross B T g x → Cross B T g y → x = y

def Lines (B : Fin n → Fin n → Prop) (T : Finset (Fin n)) (m b : MapV n) :=
  ∀ x ∈ T, ∀ y, B x y → y ∉ T → (m x = y ↔ b x = y)

lemma compatible (p : Packet G B D T m b g) (q : Packet G B D T r u v)
    (sub : T ⊆ D) :
    Lines B T m r ∧
    ((Lines B T b u ∧ Lines B T g v) ∨ (Lines B T b v ∧ Lines B T g u)) := by
  have nr {x y} (hx : x ∈ T) (hy : B x y) (ny : y ∉ T) : m x ≠ y ∧ r x ≠ y := by
    constructor
    · rintro rfl
      exact p.red x ⟨hx,hy,ny⟩
    rintro rfl
    exact q.red x ⟨hx,hy,ny⟩
  have balance {b g u v} (a : Trio G D m b g) (d : Trio G D r u v)
      (w : Lines B T b u) : Lines B T g v := by
    intro x hx y hy ny
    obtain ⟨hm,hr⟩ := nr hx hy ny
    have e := w x hx y hy ny
    have dx := sub hx
    constructor
    · rintro rfl
      exact ((d.all x dx _ (a.s.adj x dx)).resolve_left hr).resolve_left
        (fun l => a.bg x dx (e.mpr l))
    rintro rfl
    exact ((a.all x dx _ (d.s.adj x dx)).resolve_left hm).resolve_left
      (fun l => d.bg x dx (e.mp l))
  refine ⟨fun _ h _ j k => iff_of_false (nr h j k).1 (nr h j k).2,?_⟩
  by_cases a : ∃ x, Cross B T b x ∧ b x = u x
  · obtain ⟨x,h,e⟩ := a
    have t : Cross B T u x := ⟨h.1,e ▸ h.2.1,e ▸ h.2.2⟩
    have w : Lines B T b u := by
      intro y hy z hz nz
      constructor
      · rintro rfl
        have := p.blue x y h ⟨hy,hz,nz⟩
        exact this ▸ e.symm
      rintro rfl
      have := q.blue x y t ⟨hy,hz,nz⟩
      exact this ▸ e
    exact .inl ⟨w,balance p.good q.good w⟩
  by_cases a' : ∃ x, Cross B T g x ∧ g x = v x
  · obtain ⟨x,h,e⟩ := a'
    have t : Cross B T v x := ⟨h.1,e ▸ h.2.1,e ▸ h.2.2⟩
    have w : Lines B T g v := by
      intro y hy z hz nz
      constructor
      · rintro rfl
        have := p.green x y h ⟨hy,hz,nz⟩
        exact this ▸ e.symm
      rintro rfl
      have := q.green x y t ⟨hy,hz,nz⟩
      exact this ▸ e
    exact .inl ⟨balance p.good.symm q.good.symm w,w⟩
  have w : Lines B T b v := by
    intro x hx y hy ny
    obtain ⟨hm,hr⟩ := nr hx hy ny
    have dx := sub hx
    constructor
    · rintro rfl
      exact ((q.good.all x dx _ (p.good.r.adj x dx)).resolve_left hr).resolve_left
        (fun e => a ⟨x,⟨hx,hy,ny⟩,e.symm⟩)
    rintro rfl
    exact ((p.good.all x dx _ (q.good.s.adj x dx)).resolve_left hm).resolve_right
      (fun e => a' ⟨x,⟨hx,e.symm ▸ hy,e.symm ▸ ny⟩,e⟩)
  exact .inr ⟨w,balance p.good q.good.symm w⟩

def sew (T : Finset (Fin n)) (m r : MapV n) (x : Fin n) := if x ∈ T then m x else r x

lemma sewLoc (allow : ∀ x y, y ∈ D → B x y) (a : Loc G D m) (d : Loc G D r) (s : Lines B T m r) :
    Loc G D (sew T m r) := by
  refine ⟨?_,?_⟩
  · intro x hx
    unfold sew
    split
    · exact a.adj x hx
    exact d.adj x hx
  intro x hx
  by_cases t : x ∈ T
  · simp only [sew,if_pos t]
    intro h
    split
    · exact a.rev x hx h
    next ny =>
      have e := (s x t (m x) (allow _ _ h) ny).mp rfl
      rw [← e]
      exact d.rev _ hx (e.symm ▸ h)
  simp only [sew,if_neg t]
  intro h
  split
  next y => exact (s _ y _ (allow _ _ hx) t).mpr (d.rev _ hx h)
  exact d.rev x hx h

lemma sewTrio (allow : ∀ x y, y ∈ D → B x y) (a : Trio G D m b g) (d : Trio G D r u v)
    (s : Lines B T m r) (w : Lines B T b u) (z : Lines B T g v) :
    Trio G D (sew T m r) (sew T b u) (sew T g v) := by
  refine ⟨sewLoc allow a.l d.l s,sewLoc allow a.r d.r w,sewLoc allow a.s d.s z,?_,?_,?_,?_⟩
  · intro x h
    by_cases t : x ∈ T <;> simp only [sew,t,if_true,if_false]
    · exact a.ab x h
    exact d.ab x h
  · intro x h
    by_cases t : x ∈ T <;> simp only [sew,t,if_true,if_false]
    · exact a.ag x h
    exact d.ag x h
  · intro x h
    by_cases t : x ∈ T <;> simp only [sew,t,if_true,if_false]
    · exact a.bg x h
    exact d.bg x h
  intro x h
  by_cases t : x ∈ T <;> simp only [sew,t,if_true,if_false]
  · exact a.all x h
  exact d.all x h

end Octagon.Patch

namespace Octagon.Patch
open SimpleGraph Classical Finset Hexagon
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D T : Finset (Fin n)}
variable {m b g r u v : MapV n} {B : Fin n → Fin n → Prop}
variable {c : G.Coloring (Fin 2)} {i : Fin 2} {s t : Nine → Fin n}

structure Zone (G : SimpleGraph (Fin n)) (D T : Finset (Fin n)) : Prop where
  sub : T ⊆ D
  limit : ∀ m, Loc G D m → ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
    m x ∉ T → m y ∉ T → m z ∉ T → x = y ∨ x = z ∨ y = z

lemma zone {U V : Finset (Fin n)} (sub : U ∪ V ⊆ D)
    (ad : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V) (size : V.card = U.card + 2) :
    Zone G D (U ∪ V) := by
  refine ⟨sub,?_⟩
  intro m h x hx y hy z hz ex ey ez
  let R := V \ U.image m
  have sz : R.card = 2 := by
    have rev (w) (a : w ∈ U) : m (m w) = w := by
      have d := sub (mem_union_left V a)
      exact h.rev w d (sub (mem_union_right U (ad w a _ (h.adj w d))))
    have mem : U.image m ⊆ V := by
      intro w hw
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hw
      exact ad k hk _ (h.adj k (sub (mem_union_left _ hk)))
    have eq := card_sdiff_add_card_eq_card mem
    rw [card_image_of_injOn (fun a ha b hb e =>
      (rev a ha).symm.trans ((congrArg m e).trans (rev b hb)))] at eq
    unfold R
    omega
  have exit (w) (hw : w ∈ U ∪ V) (o : m w ∉ U ∪ V) : w ∈ R := by
    refine mem_sdiff.mpr ⟨(mem_union.mp hw).resolve_left (fun a =>
      o (mem_union_right U (ad w a _ (h.adj w (sub hw))))),?_⟩
    intro k
    obtain ⟨a,ha,e⟩ := mem_image.mp k
    have r := h.rev a (sub (mem_union_left V ha)) (sub (e.symm ▸ hw))
    exact o (mem_union_left V ((e ▸ r : m w = a).symm ▸ ha))
  have inc : ({x,y,z} : Finset (Fin n)) ⊆ R := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact exit _ hx ex
    · exact exit _ hy ey
    exact exit _ hz ez
  by_contra! h
  have := card_le_card inc
  obtain ⟨a,b,c⟩ := h
  simp [a,b,c,sz] at this

def Twice (K A : Nine → Prop) : Prop := ∃ x y, K x ∧ K y ∧ A x ∧ A y ∧ x ≠ y
def Once (K A : Nine → Prop) : Prop := ∃ x, K x ∧ A x

structure Ready (K A B : Nine → Prop) : Prop where
  two : Twice K A
  one : Once K B
  other : Once K (fun a => ¬ A a ∧ ¬ B a)

def allow (s t : Nine → Fin n) (K : Nine → Prop) (x y : Fin n) :=
  ∀ a, K a → x = s a → y ≠ t a

lemma Zone.packet {K : Nine → Prop} (ki : ∀ a, K a → s a ∈ T) (z : Zone G D T) (d : Bank c i D s t) (h : Trio G D m b g)
    (w : Ready K (Mark s t m) (Mark s t b)) : Packet G (allow s t K) D T m b g := by
  have exit {f a} (e : Mark s t f a) : f (s a) ∉ T := fun h =>
    d.out a (e ▸ z.sub h)
  have unique {f} (hf : Loc G D f) (j : Once K (Mark s t f)) :
      ∀ x y, Cross (allow s t K) T f x → Cross (allow s t K) T f y → x = y := by
    obtain ⟨a,ha,e⟩ := j
    intro x y u v
    have eq := z.limit _ hf x u.1 y v.1 _ (ki _ ha) u.2.2 v.2.2 (exit e)
    have no {k} (p : Cross (allow s t K) T f k) : k ≠ s a := by
      rintro rfl
      exact p.2.1 _ ha rfl e
    exact eq.resolve_right (fun k => k.elim (no u) (no v))
  refine ⟨h,?_,unique h.r w.one,unique h.s ?_⟩
  · intro x a
    obtain ⟨u,v,hu,hv,eu,ev,ne⟩ := w.two
    have eq := z.limit _ h.l x a.1 _ (ki _ hu) _ (ki _ hv) a.2.2 (exit eu) (exit ev)
    rcases eq with e|e|e
    · exact a.2.1 _ hu e (Eq.trans (congrArg m e) eu)
    · exact a.2.1 _ hv e (Eq.trans (congrArg m e) ev)
    exact ne (d.inj u v e (Eq.trans (Eq.symm eu) (Eq.trans (congrArg m e) ev)))
  obtain ⟨a,hx,u,v⟩ := w.other
  exact ⟨a,hx,((h.all _ (d.mem a) _ (d.tip a)).resolve_left u).resolve_left v⟩

end Octagon.Patch

namespace Octagon.Patch
open SimpleGraph Classical Finset Hexagon
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D T : Finset (Fin n)}
variable {m b g r u v : MapV n} {B : Fin n → Fin n → Prop}
variable {c : G.Coloring (Fin 2)} {i : Fin 2} {s t : Nine → Fin n}

structure Barrier (d : Book) (K : Nine → Prop) : Prop where
  bound : ∀ l, d.has l → ∀ x y z, K x → K y → K z → l.use x → l.use y →
    l.use z → x = y ∨ x = z ∨ y = z
  patch : ∀ l r A B, d.has l → d.has r → l.divides A → r.divides B →
    Ready K l.use A → Ready K r.use B → ∃ w, d.has w ∧
      (∀ a, w.use a ↔ (K a ∧ l.use a) ∨ (¬ K a ∧ r.use a)) ∧
      ∃ C, w.divides C ∧ ∀ a, ¬ K a → (C a ↔ B a)

lemma Zone.barrier {K : Nine → Prop} (ki : ∀ a, K a → s a ∈ T) (z : Zone G D T) (d : Bank c i D s t)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    Barrier (book G D s t) K := by
  constructor
  · rintro _ ⟨m,h,rfl⟩ x y k hx hy hk ex ey ek
    have out (a) (e : Mark s t m a) : m (s a) ∉ T := fun h =>
      d.out a (e ▸ z.sub h)
    have inj (a b) (e : Mark s t m a) (f : Mark s t m b) (q : s a = s b) : a = b :=
      d.inj a b q (Eq.trans (Eq.symm e) (Eq.trans (congrArg m q) f))
    exact (z.limit _ h _ (ki _ hx) _ (ki _ hy) _ (ki _ hk) (out x ex) (out y ey) (out k ek)).imp
      (inj x y ex ey) (Or.imp (inj x k ex ek) (inj y k ey ek))
  rintro _ _ A B ⟨m,h,rfl⟩ ⟨r,k,rfl⟩ a b p q
  obtain ⟨u,v,huv,eq,_⟩ := d.recolor reg h a
  obtain ⟨w,f,hwf,eq',_⟩ := d.recolor reg k b
  rw [← show Mark s t u = A from funext (fun x => propext (eq x))] at p
  rw [← show Mark s t w = B from funext (fun x => propext (eq' x))] at q
  obtain ⟨red,e⟩ := compatible (z.packet ki d huv p) (z.packet ki d hwf q) z.sub
  have inside (x y) (hy : y ∈ D) : allow s t K x y := by
    rintro a _ _ rfl
    exact d.out a hy
  have same {m r} (l : Lines (allow s t K) T m r) (a : Nine) (na : ¬ K a) :
      Mark s t (sew T m r) a ↔ Mark s t r a := by
    unfold Mark sew
    split
    next ha =>
      exact l _ ha _ (fun b hb q e => na ((d.inj a b q e).symm ▸ hb))
        (fun h => d.out a (z.sub h))
    exact Iff.rfl
  refine ⟨_,⟨_,sewLoc inside h k red,rfl⟩,?_,?_⟩
  · intro a
    by_cases h : K a
    · simp [trace,Mark,sew,h,ki a h]
    simpa [trace,h] using same red a h
  have finish {x y} (l : Lines (allow s t K) T x w) (e : Trio G D (sew T m r) (sew T x w) y) :
      ∃ C, (trace G D s t (sew T m r)).divides C ∧ ∀ a, ¬ K a → (C a ↔ B a) := by
    exact ⟨_,d.divides e,fun a na => (same l _ na).trans (eq' a)⟩
  rcases e with ⟨l,j⟩|⟨l,j⟩
  · exact finish l (sewTrio inside huv hwf red l j)
  exact finish j (sewTrio inside huv.symm hwf red j l)

end Octagon.Patch

namespace Octagon.Patch
open Classical Finset
variable {d : Book} {l : Trace} {i j k v : J} {a b c u : FiveIndex} {K : Nine → Prop}

lemma prefer (h : Legal d) (m : d.has l) (f : Nine → ℕ) :
    ∃ U, l.divides U ∧ ∀ x y, l.pair x y → U x → f x ≤ f y := by
  let e := Fintype.equivFin Nine
  let win (x y) := f x < f y ∨ f x = f y ∧ e x < e y
  let U (x) := ∃ y, l.pair x y ∧ win x y
  have eq {x y} (p : l.pair x y) : U x ↔ win x y :=
    ⟨fun ⟨_,q,o⟩ => h.only m q p ▸ o,fun o => ⟨y,p,o⟩⟩
  refine ⟨U,⟨?_,?_⟩,?_⟩
  · rintro x hx ⟨y,q,_⟩
    exact (h.endpoints _ m _ _ q).2.1 hx
  · intro x y p
    have ne := e.injective.ne (h.endpoints _ m _ _ p).1
    rw [eq p,eq (h.turn m p)]
    unfold win
    omega
  intro x y u v
  exact ((eq u).mp v).elim Nat.le_of_lt (fun q => q.1.le)

lemma orient (h : Legal d) (m : d.has l) {x y : Nine} (ne : x ≠ y)
    (nx : ¬ l.use x) (ny : ¬ l.use y) :
    ∃ U, l.divides U ∧ U x ∧ ¬ U y := by
  obtain ⟨U,o,f⟩ := prefer h m (fun u => if u = x then 0 else if u = y then 2 else 1)
  obtain ⟨a,p,_⟩ := h.pairing _ m _ nx
  obtain ⟨b,q,_⟩ := h.pairing _ m _ ny
  refine ⟨U,o,(o.2 _ _ p).mpr ?_,?_⟩
  · intro k
    have := f _ _ (h.turn m p) k
    simp [(h.endpoints _ m _ _ p).1.symm] at this
    split at this <;> omega
  intro k
  have := f _ _ q k
  simp [ne.symm,(h.endpoints _ m _ _ q).1.symm] at this
  split at this <;> omega

def four (i j : J) (a b : FiveIndex) (x : Nine) :=
  x = .inl i ∨ x = .inl j ∨ x = .inr a ∨ x = .inr b

lemma getTwo (h : Legal d) (m : d.has l) (o : l.divides K) {U : Nine → Prop}
    (priority : ∀ x y, l.pair x y → K x → U y → U x)
    {x y z : Nine} (ux : U x) (uy : U y) (uz : U z) (nx : ¬l.use x) (ny : ¬l.use y)
    (nz : ¬l.use z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Twice U K := by
  have choose (a) (ha : U a) (na : ¬ l.use a) : ∃ t, U t ∧ K t ∧ (a = t ∨ l.pair a t) := by
    obtain ⟨b,p,_⟩ := h.pairing _ m _ na
    by_cases v : K a
    · exact ⟨a,ha,v,.inl rfl⟩
    have k := (o.2 _ _ (h.turn m p)).mpr v
    exact ⟨b,priority b a (h.turn m p) k ha,k,.inr p⟩
  obtain ⟨a,ua,ka,p⟩ := choose x ux nx
  obtain ⟨b,ub,kb,q⟩ := choose y uy ny
  obtain ⟨c,uc,kc,r⟩ := choose z uz nz
  by_cases e : a = b
  · subst b
    by_cases t : a = c
    · subst c
      have clash {u v} (uv : u ≠ v) (p : l.pair u a) (q : l.pair v a) : False :=
        uv (h.only m (h.turn m p) (h.turn m q))
      have f : l.pair x a := p.resolve_left fun v =>
        clash yz (q.resolve_left (fun w => xy (v.trans w.symm)))
          (r.resolve_left (fun w => xz (v.trans w.symm)))
      have v := q.resolve_right (fun k => clash xy f k)
      have w := r.resolve_right (fun k => clash xz f k)
      exact (yz (v.trans w.symm)).elim
    exact ⟨a,c,ua,uc,ka,kc,t⟩
  exact ⟨a,b,ua,ub,ka,kb,e⟩
end Octagon.Patch

namespace Octagon.Patch
open Classical Finset
variable {d : Book} {l : Trace} {i j k v : J} {a b c u : FiveIndex} {K : Nine → Prop}

lemma size3 (h : Legal d) (m : d.has l) (x y z : Nine) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) (u : l.use x) (v : l.use y) (w : l.use z) :
    ∀ t, l.use t ↔ t = x ∨ t = y ∨ t = z := by
  have sub : ({x,y,z} : Finset Nine) ⊆ univ.filter l.use := by
    simp [insert_subset_iff,u,v,w]
  have eq := eq_of_subset_of_card_le sub (by simp [h.size l m,xy,xz,yz])
  intro t
  have r : t ∈ ({x,y,z} : Finset Nine) ↔ t ∈ univ.filter l.use := by rw [eq]
  simpa using r.symm

lemma color (h : Legal d) (z : Barrier d K) (m : d.has l) (two : Twice K l.use)
    {x y w : Nine} (kx : K x) (ky : K y) (kw : K w) (xy : x ≠ y) (xw : x ≠ w)
    (yw : y ≠ w) : Once K (fun a => ¬ l.use a) ∧ ∃ t, ¬ K t ∧ l.use t ∧
      ∀ a, ¬ K a → (l.use a ↔ a = t) := by
  constructor
  · by_contra! no
    have e (a) (k : K a) : l.use a := by
      by_contra v
      exact no ⟨a,k,v⟩
    exact (z.bound l m x y w kx ky kw (e _ kx) (e _ ky) (e _ kw)).elim xy
      (fun p => p.elim xw yw)
  obtain ⟨a,b,ka,kb,u,v,ne⟩ := two
  have ex : ∃ t, l.use t ∧ t ≠ a ∧ t ≠ b := by
    by_contra! no
    have sub : univ.filter l.use ⊆ ({a,b} : Finset Nine) := by
      intro t ht
      by_cases e : t = a
      · simp [e]
      simp [no t (mem_filter.mp ht).2 e]
    have := card_le_card sub
    simp [h.size _ m,ne] at this
  obtain ⟨t,mt,ta,tb⟩ := ex
  have nt : ¬ K t := fun k =>
    (z.bound _ m t a b k ka kb mt u v).elim ta (fun e => e.elim tb ne)
  refine ⟨t,nt,mt,?_⟩
  intro r nr
  have na : r ≠ a := fun e => nr (e.symm ▸ ka)
  have nb : r ≠ b := fun e => nr (e.symm ▸ kb)
  simp [size3 h m t a b ta tb ne mt u v,na,nb]

lemma initial (h : Legal d) (z : Barrier d (four i j a b)) (ij : i ≠ j)
    (ab : a ≠ b) (ac : a ≠ c) (au : a ≠ u) (bc : b ≠ c) (bu : b ≠ u) (cu : c ≠ u)
    (hit : single d i c u) :
    ∃ r k, d.has r ∧ r.divides (select i c u) ∧ Ready (four i j a b) r.use (select i c u) ∧
    ¬ four i j a b (.inl k) ∧ ∀ t, ¬ four i j a b t → (r.use t ↔ t = .inl k) := by
  obtain ⟨l,m,e⟩ := hit
  have sel : l.use = select i c u := by rw [e]; funext t; simp [select]
  let K := four i j a b
  let f (x : Nine) := if K x then (0 : ℕ) else Sum.elim (fun _ => 1) (fun _ => 2) x
  obtain ⟨U,div,prio⟩ := prefer h m f
  obtain ⟨r,o,s,t⟩ := h.change _ m _ div
  rw [sel] at t
  have jK : K (.inl j) := by simp [K,four]
  have aK : K (.inr a) := by simp [K,four]
  have bK : K (.inr b) := by simp [K,four]
  have two : Twice K r.use := by
    rw [s]
    apply getTwo h m div _ jK aK bK
    · simp [sel,select,ij.symm]
    · simp [sel,select,ac,au]
    · simp [sel,select,bc,bu]
    · simp
    · simp
    · simp [ab]
    intro x y w v u
    by_contra n
    have := prio x y w v
    cases x <;> simp [f,n,u] at this
  obtain ⟨⟨w,kw,nw⟩,v,nv,hv,eq⟩ := color h z o two jK aK bK (by simp) (by simp) (by simp [ab])
  have other : Once K (fun t => ¬ r.use t ∧ ¬ select i c u t) := by
    by_cases q : select i c u w
    · by_contra no
      have force (x : Nine) (kx : K x) (nx : ¬ select i c u x) : r.use x := by
        by_contra e
        exact no ⟨x,kx,e,nx⟩
      have eq := z.bound _ o _ _ _ jK aK bK (force _ jK (by simp [select,ij.symm]))
        (force _ aK (by simp [select,ac,au])) (force _ bK (by simp [select,bc,bu]))
      simp [ab] at eq
    exact ⟨w,kw,nw,q⟩
  cases v with
  | inl k =>
    exact ⟨r,k,o,t,⟨two,⟨.inl i,by simp [four],.inl rfl⟩,other⟩,nv,eq⟩
  | inr v =>
    rw [s] at hv
    have unused := fun x (hx : U x) (o : l.use x) => div.1 x o hx
    obtain ⟨w,p,_⟩ := h.pairing _ m _ (unused _ hv)
    have le := prio _ _ p hv
    have nq := (h.endpoints _ m _ _ p).2.2.1
    have vw := (h.endpoints _ m _ _ p).1
    have vv := unused _ hv
    cases w with
    | inl w => simp [f,show ¬ K (.inr v) from nv] at le; split at le <;> omega
    | inr w =>
      have nk : ¬ K (.inr w) := by
        intro e
        simp [f,show ¬ K (.inr v) from nv,e] at le
      simp [sel,select,four,K] at vv nq vw nv nk
      have max := card_le_univ ({v,w,a,b,c,u} : Finset FiveIndex)
      simp [vv,nq,vw,nv,nk,ab,ac,au,bc,bu,cu,FiveIndex] at max
end Octagon.Patch

namespace Octagon.Patch
open Classical Finset
variable {d : Book} {l : Trace} {i j k v : J} {a b c u : FiveIndex} {K : Nine → Prop}

def Entry (d : Book) (i j : J) (a b c u : FiveIndex) :=
  ∃ k v, k ≠ i ∧ k ≠ j ∧ (v = i ∨ v = j) ∧ Occurs d (select k a b) (select v c u)

lemma available (law : Sparse d) (p : ¬ single d i a b) (q : ¬ single d j a b)
    (ij : i ≠ j) (ab : a ≠ b) (ki : k ≠ i) (kj : k ≠ j) : single d k a b := by
  by_contra v
  let R := univ.filter (fun t => single d t a b)
  have no : Disjoint ({k,i,j} : Finset J) R := by
    simp [R,v,p,q]
  have max := card_le_univ (({k,i,j} : Finset J) ∪ R)
  have min : 2 ≤ R.card := law.two a b ab
  rw [card_union_of_disjoint no] at max
  simp [ij,ki,kj,J] at max
  omega

lemma derive (h : Legal d) (law : Sparse d)
    (z : Barrier d (four i j a b)) (ij : i ≠ j)
    (ab : a ≠ b) (ac : a ≠ c) (au : a ≠ u) (bc : b ≠ c) (bu : b ≠ u) (cu : c ≠ u)
    (p : ¬ single d i a b) (q : ¬ single d j a b) (hit : single d i c u) :
    Entry d i j a b c u := by
  obtain ⟨r,k,o,t,ready,nk,e⟩ := initial h z ij ab ac au bc bu cu hit
  have ne := nk
  simp [four] at ne
  obtain ⟨l,m,s⟩ := available law p q ij ab ne.1 ne.2
  obtain ⟨A,div,ai,aj⟩ := orient h m (show (.inl i : Nine) ≠ .inl j by simp [ij])
    (by simp [s,Ne.symm ne.1]) (by simp [s,Ne.symm ne.2])
  have rd : Ready (four i j a b) l.use A := by
    refine ⟨⟨.inr a,.inr b,?_,?_,?_,?_,?_⟩,⟨.inl i,?_,ai⟩,⟨.inl j,?_,?_,aj⟩⟩ <;>
      simp [four,s,ab,Ne.symm ne.2]
  obtain ⟨w,mw,red,C,blue,out⟩ := z.patch l r A _ m o div t rd ready
  have eq : w.use = select k a b := by
    funext x
    apply propext
    rw [red]
    by_cases v : four i j a b x
    · have n : x ≠ .inl k := fun e => nk (e ▸ v)
      simp [s,v,select,n]
    have vx := v
    simp [four] at vx
    simp [v,e _ v,select,vx.2.2.1,vx.2.2.2]
  obtain ⟨f,mf,sf,_⟩ := h.change _ mw _ blue
  have nc : ¬ four i j a b (.inr c) := by simp [four,ac.symm,bc.symm]
  have nu : ¬ four i j a b (.inr u) := by simp [four,au.symm,bu.symm]
  have fc : f.use (.inr c) := sf.symm ▸ (out _ nc).mpr (.inr (.inl rfl))
  have fu : f.use (.inr u) := sf.symm ▸ (out _ nu).mpr (.inr (.inr rfl))
  have ex : ∃ v, (v = i ∨ v = j) ∧ f.use (.inl v) := by
    by_contra! no
    have sub : univ.filter f.use ⊆ ({.inr c,.inr u} : Finset Nine) := by
      intro x hx
      have g := (mem_filter.mp hx).2
      have cx : C x := sf ▸ g
      by_cases v : four i j a b x
      · rcases v with rfl|rfl|rfl|rfl
        · exact (no i (.inl rfl) g).elim
        · exact (no j (.inr rfl) g).elim
        · exact (blue.1 _ (by simp [eq,select]) cx).elim
        exact (blue.1 _ (by simp [eq,select]) cx).elim
      have n : x ≠ .inl i := fun e => v (.inl e)
      simpa using ((out _ v).mp cx).resolve_left n
    have := card_le_card sub
    simp [h.size _ mf,cu] at this
  obtain ⟨v,mv,hv⟩ := ex
  have bc : C = select v c u := by
    rw [← sf]
    exact funext fun x => propext (size3 h mf (.inl v) (.inr c) (.inr u)
      (by simp) (by simp) (by simp [cu]) hv fc fu x)
  exact ⟨k,v,ne.1,ne.2,mv,w,mw,eq,bc ▸ blue⟩

def Patches (d : Book) := ∀ i j a b, i ≠ j → a ≠ b → ¬single d i a b → ¬single d j a b →
  Barrier d (four i j a b)

lemma entry (h : Legal d) (sep : Separate d) (law : Sparse d) (z : Patches d)
    (ij : i ≠ j) (ab : a ≠ b) (ac : a ≠ c) (au : a ≠ u)
    (bc : b ≠ c) (bu : b ≠ u) (cu : c ≠ u)
    (p : ¬ single d i a b) (q : ¬ single d j a b) : Entry d i j a b c u := by
  by_cases hit : single d i c u
  · exact derive h law (z i j a b ij ab p q) ij ab ac au bc bu cu p q hit
  have yes : single d j c u := by
    by_contra no
    exact Rank.unequal h sep law ij ab ac au bc bu cu p q hit no
  obtain ⟨k,v,kj,ki,e,t⟩ := derive h law (z j i a b ij.symm ab q p)
    ij.symm ab ac au bc bu cu q p yes
  exact ⟨k,v,ki,kj,e.symm,t⟩
end Octagon.Patch


namespace Octagon
open SimpleGraph Classical Finset Patch
open Hexagon (Enough)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y : Finset (Fin n)} {i j : Fin 2} {F P : J → Fin n} {A L : FiveIndex → Fin n}

lemma Panel.patches (h : Panel c i j S X Y F P)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (d : Bank c j (X ∪ Y) (label P A) (label F L))
    (sep : Separate (book G (X ∪ Y) (label P A) (label F L))) :
    Patches (book G (X ∪ Y) (label P A) (label F L)) := by
  intro k v a b _ ab p q
  have ne : A a ≠ A b := fun e => ab (sep a b e)
  rcases h.span reg big d ne with w|⟨U,V,t,u,r,w⟩
  · have sub : ∅ ∪ ({A a,A b} : Finset (Fin n)) ⊆ X ∪ Y := by
      simp [insert_subset_iff,show A a ∈ X ∪ Y from d.mem (.inr a),
        show A b ∈ X ∪ Y from d.mem (.inr b)]
    have z := zone (G:=G) sub (by simp) (by simp [ne])
    apply z.barrier _ d reg
    intro x e
    rcases e with rfl|rfl|rfl|rfl
    · simpa [label] using w k p
    · simpa [label] using w v q
    · simp [label]
    simp [label]
  have z := zone (union_subset_union t.left t.right) t.adj t.surplus
  apply z.barrier _ d reg
  intro x e
  apply mem_union_right
  rcases e with rfl|rfl|rfl|rfl
  · exact w k p
  · exact w v q
  · exact u
  exact r
end Octagon

namespace Octagon
open Classical Finset
def tracesOf (d : Book) (u : Nine → Prop) (p : Nine → Nine → Prop) := d.has ⟨u,p⟩
lemma used (d : Book) (i : J) (x y : FiveIndex) :
    (∃ p, tracesOf d (select i x y) p) ↔ single d i x y := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨⟨_,p⟩,h,by funext z; simp [select]⟩
  rintro ⟨⟨u,p⟩,h,e⟩
  change u = _ at e
  have v : u = select i x y := by rw [e]; funext z; simp [select]
  clear e; subst u
  exact ⟨p,h⟩
lemma emit {d : Book} (h : Legal d) (sep : Separate d) (law : Sparse d)
    (link : Contact d) (z : Patch.Patches d) (many : Many d) :
    let A i x y := ∃ p, tracesOf d (select i x y) p
    let F x y := univ.filter (fun i => A i x y)
    ((∀ x y,x≠y → 2 ≤ #(F x y)) ∧
    (∀ x y z,x≠y → x≠z → y≠z → ∃ i,A i x y ∧ A i x z) ∧
    ∀ x y z w,x≠y → z≠w → x≠z → x≠w → y≠z → y≠w → #(F x y)=2 →
      (∃ i j p, ¬A j x y ∧ tracesOf d (select i x y) p ∧
       (Trace.mk (select i x y) p).divides (select j z w)) ∧
      ∀ i j p t,A i x y → A j x y → tracesOf d (select i z w) p →
        (Trace.mk (select i z w) p).divides (select j x t) → t≠x → t=y) ∧
    (∀ u p,tracesOf d u p → #(univ.filter u)=3 ∧ (∀ i,¬u i → ∃! j,p i j) ∧
      (∀ i j,p i j → i≠j ∧ ¬u i ∧ ¬u j ∧ p j i) ∧
      ∀ v,(Trace.mk u p).divides v → ∃ q,tracesOf d v q ∧ (Trace.mk v q).divides u) ∧
    ∀ i j:J,i≠j → ∃ k,(k=i ∨ k=j) ∧ ∃ p,tracesOf d (spokes k) p := by
  dsimp only
  simp only [used]
  refine ⟨⟨law.two,link,?_⟩,?_,?_⟩
  · intro a b c u ab cu ac au bc bu two
    let S := univ.filter (fun i => single d i a b)
    have card : Sᶜ.card = 2 := by rw [card_compl,two]; decide
    obtain ⟨i,j,ij,r⟩ := card_eq_two.mp card
    have mem (k) : ¬ single d k a b ↔ k = i ∨ k = j := by
      simpa [S] using (show k ∈ Sᶜ ↔ k = i ∨ k = j by rw [r];simp)
    have p := (mem i).mpr (.inl rfl)
    have q := (mem j).mpr (.inr rfl)
    constructor
    · obtain ⟨k,v,_,_,e,⟨_,t⟩,m,s,l⟩ := Patch.entry h sep law z ij ab ac au bc bu cu p q
      change _ = select k a b at s
      cases s
      exact ⟨k,v,t,(mem v).mpr e,m,l⟩
    intro k v t w ks vs m l wa
    have o : Slots.row d k v c u a w := ⟨⟨_,t⟩,m,rfl,l⟩
    obtain ⟨kv,_,cw,_,uw⟩ := Slots.rowOff o
    by_contra wb
    exact Rank.transfer h sep ij (fun e => p (e ▸ ks)) (fun e => p (e ▸ vs))
      (fun e => q (e ▸ ks)) (fun e => q (e ▸ vs)) kv ab ac au wa.symm bc bu (Ne.symm wb) cu cw uw p q o
  · intro u p m
    refine ⟨h.size _ m,h.pairing _ m,fun i j => h.endpoints _ m i j,?_⟩
    intro v t
    obtain ⟨⟨v',p'⟩,e,w,l⟩ := h.change _ m _ t
    change v' = _ at w
    subst v'
    exact ⟨p',e,l⟩
  intro i j ij
  obtain ⟨k,a,⟨u,p⟩,m,w⟩ := many _ _ ij
  change u = _ at w
  subst u
  exact ⟨k,a,p,m⟩
end Octagon
namespace Octagon
def RepeatedLaw := ∀ d e : Book, Compatible d e → Many d → Many e →
  Swap d → Swap e → ¬ (Separate d ∧ Separate e) → False
end Octagon
namespace Octagon
open Classical
namespace Collapse
structure Valid (l : Trace) : Prop where
  size : (Finset.univ.filter l.use).card = 3
  pairing : ∀ a, ¬ l.use a → ∃! z, l.pair a z
  endpoints : ∀ a z, l.pair a z → a ≠ z ∧ ¬ l.use a ∧ ¬ l.use z ∧ l.pair z a

/-- In a trace using neither repeated label, the collapsed pair is isolated. -/
def Joins (x y : FiveIndex) (l r : Trace) := ∀ (p q : J → J), Wiring l.use r.use p q →
  ∀ (α β : J → Prop) (γ : FiveIndex → Prop),
    l.steady (Sum.elim α γ) → r.steady (Sum.elim β γ) →
    (∀ a b, Near a b → (¬ l.use (.inl a) → p a ≠ b) → (α a ↔ β b)) →
    (∀ a b, α a ↔ β b) ∧ (∀ k, ¬ l.use (.inr k) →
      (k ≠ x ∧ k ≠ y ∨ l.use (.inr x) ∨ l.use (.inr y)) → (α 0 ↔ γ k))

structure Shore (x y : FiveIndex) (S : Trace → Prop) : Prop where
  valid : ∀ l, S l → Valid l
  single : ∀ l, S l → ¬ (l.use (.inr x) ∧ l.use (.inr y))
  linked : ∀ l, S l → ¬l.use (.inr x) → ¬l.use (.inr y) → l.pair (.inr x) (.inr y)
  swap : ∀ l, S l → S (l.reindex (Equiv.swap (.inr x) (.inr y)))
  change : ∀ l, S l → ∀ U, l.divides U → ∃ r, S r ∧ r.use = U ∧ r.divides l.use
  many : ∀ a b : J, a ≠ b → ∃ p, (p = a ∨ p = b) ∧
    ∃ l, S l ∧ l.use = fun z => ∃ k, k ≠ p ∧ z = .inl k

def NoEight := ∀ S T : Trace → Prop, Shore 3 4 S → Shore 3 4 T →
    (∀ l r, S l → T r → Joins 3 4 l r) → False

variable {l r : Trace} {a b c : Nine} {S T : Trace → Prop} {U : Nine → Prop} {x y : FiveIndex}

lemma Valid.only (h : Valid l) (p : l.pair a b) (q : l.pair a c) : b = c :=
  (h.pairing _ (h.endpoints _ _ p).2.1).unique p q

lemma Valid.turn (h : Valid l) (p : l.pair a b) : l.pair b a :=
  (h.endpoints _ _ p).2.2.2

lemma Valid.rename (h : Valid l) (f : Equiv.Perm Nine) : Valid (l.reindex f) := by
  constructor
  · rw [← h.size]
    apply Finset.card_equiv (s:=Finset.univ.filter (l.reindex f).use) (t:=Finset.univ.filter l.use) f
    intro z; rw [Finset.mem_filter,Finset.mem_filter];simp only [Finset.mem_univ,Trace.reindex]
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := h.pairing (f a) ha
    refine ⟨f.symm b, ?_, ?_⟩
    · simpa [Trace.reindex] using hb
    intro c p
    exact f.injective ((hb' _ p).trans (f.apply_symm_apply _).symm)
  intro a b p
  obtain ⟨n,u,v,w⟩ := h.endpoints (f a) (f b) p
  exact ⟨fun e => n (congrArg f e),u,v,w⟩

lemma divides_rename (d : l.divides U) (f : Equiv.Perm Nine) :
    (l.reindex f).divides (U ∘ f) :=
  ⟨fun _ => d.1 _,fun _ _ => d.2 _ _⟩

lemma twice (l : Trace) (f : Equiv.Perm Nine) : (l.reindex f).reindex f.symm = l := by
  simp [Trace.reindex]

lemma twice_swap (l : Trace) (a b : Nine) :
    (l.reindex (Equiv.swap a b)).reindex (Equiv.swap a b) = l := by
  simpa using twice l (Equiv.swap a b)

lemma fixed (eq : U a ↔ U b) : U ∘ Equiv.swap a b = U := by
  funext k
  by_cases e : k = a
  · subst k; simpa using propext eq.symm
  by_cases e' : k = b
  · subst k; simpa using propext eq
  simp [Equiv.swap_apply_of_ne_of_ne e e']

structure Base (S : Trace → Prop) : Prop where
  valid : ∀ l, S l → Valid l
  change : ∀ l, S l → ∀ U, l.divides U → ∃ r, S r ∧ r.use = U ∧ r.divides l.use
  many : ∀ a b : J, a ≠ b → ∃ p, (p = a ∨ p = b) ∧
    ∃ l, S l ∧ l.use = fun z => ∃ k, k ≠ p ∧ z = .inl k

lemma base {d : Book} (hd : Legal d) (m : Many d) : Base d.has :=
  ⟨fun l hl => ⟨hd.size l hl,hd.pairing l hl,hd.endpoints l hl⟩,hd.change,m⟩

def rename (S : Trace → Prop) (f : Equiv.Perm Nine) (l : Trace) :=
  S (l.reindex f.symm)

lemma Base.rename_change (h : Base S) (f : Equiv.Perm Nine) (s : rename S f l) (d : l.divides U) :
    ∃ r, rename S f r ∧ r.use = U ∧ r.divides l.use := by
  obtain ⟨r,hr,u,v⟩ := h.change _ s _ (divides_rename d f.symm)
  refine ⟨r.reindex f,?_,?_,?_⟩
  · simpa [rename,twice] using hr
  · funext a
    simp [Trace.reindex,u]
  simpa [Trace.reindex,Function.comp_def] using divides_rename v f

def orbit (a b : Nine) (S : Trace → Prop) (l : Trace) := S l ∨ S (l.reindex (Equiv.swap a b))

lemma Base.orbit' (h : Base S) (a b : Nine) : Base (orbit a b S) := by
  constructor
  · rintro l (p|p)
    · exact h.valid _ p
    simpa [twice_swap] using (h.valid _ p).rename (Equiv.swap a b)
  · rintro l (p|p) U d
    · obtain ⟨r,hr,u,v⟩ := h.change _ p _ d
      exact ⟨r,Or.inl hr,u,v⟩
    obtain ⟨r,hr,u,v⟩ := h.rename_change (Equiv.swap a b) (by simpa [rename] using p) d
    exact ⟨r,Or.inr (by simpa [rename] using hr),u,v⟩
  intro i j ij
  obtain ⟨k,q,l,t,v⟩ := h.many i j ij
  exact ⟨k,q,l,Or.inl t,v⟩

def ClosedSwap (a b : Nine) (S : Trace → Prop) :=
  ∀ l, S l → S (l.reindex (Equiv.swap a b))

lemma orbit_swap (a b : Nine) (S : Trace → Prop) : ClosedSwap a b (orbit a b S) := by
  rintro l (h|h)
  · exact Or.inr (by simpa [twice_swap] using h)
  exact Or.inl h

/-- In the unmarked case transpose a with the mate of b. This makes a,b a pair
and joins their former partners. A marked trace already has the desired form. -/
def Packed (a b : Nine) (S : Trace → Prop) (l : Trace) :=
  (S l ∧ (l.use a ∨ l.use b) ∧ ¬(l.use a ∧ l.use b)) ∨
    ∃ r t, S r ∧ ¬r.use a ∧ ¬r.use b ∧ r.pair b t ∧ l = r.reindex (Equiv.swap a t)

lemma reuse (h : Valid r) (ha : ¬r.use a) (bt : r.pair b c) :
    (r.reindex (Equiv.swap a c)).use = r.use :=
  fixed (iff_of_false ha (h.endpoints _ _ bt).2.2.1)

lemma linked (h : Valid r) (ab : a ≠ b) (bt : r.pair b c) :
    (r.reindex (Equiv.swap a c)).pair a b := by
  have bc := (h.endpoints _ _ bt).1
  simpa only [Trace.reindex,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ab.symm bc]
    using h.turn bt

lemma Valid.swap_fixed (h : Valid l) (p : l.pair a b) :
    l.reindex (Equiv.swap a b) = l := by
  have step (i j) (q : l.pair i j) :
      l.pair (Equiv.swap a b i) (Equiv.swap a b j) := by
    by_cases ia : i = a
    · subst i; rw [h.only q p];simpa using h.turn p
    by_cases ib : i = b
    · subst i; rw [h.only q (h.turn p)];simpa using p
    have ja : j ≠ a := by rintro rfl; exact ib (h.only (h.turn q) p)
    have jb : j ≠ b := by rintro rfl; exact ia (h.only (h.turn q) (h.turn p))
    rwa [Equiv.swap_apply_of_ne_of_ne ia ib,Equiv.swap_apply_of_ne_of_ne ja jb]
  have e := h.endpoints _ _ p
  have u := fixed (iff_of_false e.2.1 e.2.2.1)
  have w : (fun i j => l.pair (Equiv.swap a b i) (Equiv.swap a b j)) = l.pair := by
    funext i j
    exact propext ⟨fun q => by simpa using step _ _ q,step i j⟩
  exact congrArg₂ Trace.mk u w

lemma pack_valid (h : Base S) (p : Packed a b S l) : Valid l := by
  rcases p with ⟨s,_⟩|⟨r,t,s,_,_,_,rfl⟩
  · exact h.valid _ s
  exact (h.valid _ s).rename _

lemma pack_swap (h : Base S) (g : ClosedSwap a b S) (ab : a ≠ b) :
    ClosedSwap a b (Packed a b S) := by
  intro l p
  rcases p with ⟨s,one,two⟩|⟨r,t,s,ha,hb,bt,rfl⟩
  · left
    refine ⟨g _ s,?_⟩
    simpa [Trace.reindex,or_comm,and_comm] using And.intro one two
  have e := ((h.valid _ s).rename _).swap_fixed (linked (h.valid _ s) ab bt)
  rw [e]
  exact Or.inr ⟨r,t,s,ha,hb,bt,rfl⟩

lemma pack_old (h : Base S) (s : S l) (ha : ¬l.use a) (hb : ¬l.use b) :
    ∃ r, Packed a b S r ∧ r.use = l.use ∧
      ∀ V, l.divides V → (V a ↔ ¬V b) → r.divides V := by
  have g := h.valid _ s
  obtain ⟨t,bt,_⟩ := g.pairing b hb
  refine ⟨_,Or.inr ⟨l,t,s,ha,hb,bt,rfl⟩,reuse g ha bt,?_⟩
  intro V d ab
  have eq := d.2 _ _ bt
  have f : V a ↔ V t := by tauto
  simpa only [fixed f] using divides_rename d (Equiv.swap a t)

/-- To lift a splitting to the original trace choose the order of the repeated labels. -/
lemma pack_back (h : Base S) (g : ClosedSwap a b S) (ab : a ≠ b)
    (s : S r) (ha : ¬r.use a) (hb : ¬r.use b) (bt : r.pair b c)
    (d : (r.reindex (Equiv.swap a c)).divides U) :
    ∃ t, S t ∧ t.use = r.use ∧ t.divides U := by
  have v := h.valid _ s
  have sep := d.2 _ _ (linked v ab bt)
  have e : r.divides (U ∘ Equiv.swap a c) := by
    simpa only [twice_swap] using divides_rename d (Equiv.swap a c)
  by_cases k : U a ↔ U c
  · exact ⟨r,s,rfl,by rw [fixed k] at e; exact e⟩
  have bc : U b ↔ U c := by tauto
  have bc' : (U ∘ Equiv.swap a b) a ↔ (U ∘ Equiv.swap a b) c := by
    have ca : c ≠ a := by rintro rfl; exact k Iff.rfl
    simpa [Equiv.swap_apply_of_ne_of_ne ca (v.endpoints _ _ bt).1.symm] using bc
  have d' := divides_rename d (Equiv.swap a b)
  rw [(v.rename _).swap_fixed (linked v ab bt)] at d'
  have e' : r.divides (U ∘ Equiv.swap a b) := by
    simpa only [twice_swap,fixed bc'] using divides_rename d' (Equiv.swap a c)
  exact ⟨_,g _ s,fixed (iff_of_false ha hb),by simpa [Function.comp_def] using divides_rename e' (Equiv.swap a b)⟩

lemma pack_change (h : Base S) (g : ClosedSwap a b S) (ab : a ≠ b)
    (p : Packed a b S l) (d : l.divides U) :
    ∃ r, Packed a b S r ∧ r.use = U ∧ r.divides l.use := by
  rcases p with ⟨hl,one,two⟩|⟨r,t,s,ha,hb,bt,rfl⟩
  · obtain ⟨r,hr,u,v⟩ := h.change _ hl U d
    by_cases keep : r.use a ∨ r.use b
    · refine ⟨r,Or.inl ⟨hr,keep,?_⟩,u,v⟩
      rw [u]
      exact fun q => one.elim (fun e => d.1 a e q.1) (fun e => d.1 b e q.2)
    obtain ⟨r',hr',eq,w⟩ := pack_old h hr (not_or.mp keep).1 (not_or.mp keep).2
    exact ⟨r',hr',eq.trans u,w _ v (by tauto)⟩
  obtain ⟨k,hk,u,v⟩ := pack_back h g ab s ha hb bt d
  obtain ⟨w,hw,q,e⟩ := h.change _ hk U v
  have sep := d.2 _ _ (linked (h.valid _ s) ab bt)
  rw [u, ← reuse (h.valid _ s) ha bt] at e
  exact ⟨w,Or.inl ⟨hw,by rw [q];tauto⟩,q,e⟩

lemma pack_shore (h : Base S) (g : ClosedSwap (.inr x) (.inr y) S) (xy : x ≠ y) :
    Shore x y (Packed (.inr x) (.inr y) S) := by
  have ab : (.inr x : Nine) ≠ .inr y := fun e => xy (Sum.inr.inj e)
  refine ⟨fun _ => pack_valid h,?_,?_,pack_swap h g ab,fun _ p _ => pack_change h g ab p,?_⟩
  · rintro l (⟨_,_,u⟩|⟨r,t,s,ha,_,bt,rfl⟩)
    · exact u
    rw [reuse (h.valid _ s) ha bt]
    exact fun z => ha z.1
  · rintro l (⟨_,u,_⟩|⟨r,t,s,_,_,bt,rfl⟩) i j
    · exact (u.elim i j).elim
    exact linked (h.valid _ s) ab bt
  intro i j ij
  obtain ⟨k,q,l,t,v⟩ := h.many i j ij
  obtain ⟨r,hr,e,_⟩ := pack_old (a:=.inr x) (b:=.inr y) h t (by simp [v]) (by simp [v])
  exact ⟨k,q,r,hr,e.trans v⟩

lemma patch (h : Valid l) (p : l.pair a b) {V : Nine → Prop} (d : l.steady U)
    (same : ∀ z, z ≠ a → z ≠ b → (V z ↔ U z)) (eq : V a ↔ V b) : l.steady V := by
  intro i j ij
  by_cases ia : i = a
  · subst i; rw [h.only ij p]; exact eq
  by_cases ib : i = b
  · subst i; rw [h.only ij (h.turn p)]; exact eq.symm
  have ja : j ≠ a := by rintro rfl; exact ib (h.only (h.turn ij) p)
  have jb : j ≠ b := by rintro rfl; exact ia (h.only (h.turn ij) (h.turn p))
  exact (same i ia ib).trans ((d _ _ ij).trans (same j ja jb).symm)

/-- Restore the suppressed path by copying the color of its endpoint to both repeated labels. -/
lemma patch_right (h : Valid r) (ab : a ≠ b) (p : r.pair b c) {V : Nine → Prop}
    (d : (r.reindex (Equiv.swap a c)).steady U)
    (same : ∀ z, z ≠ a → z ≠ b → (V z ↔ U z)) (va : V a ↔ U c) (vb : V b ↔ U c) :
    r.steady V := by
  have bc := (h.endpoints _ _ p).1
  have f : (r.reindex (Equiv.swap a c)).steady (V ∘ Equiv.swap a c) := by
    refine patch (h.rename _) (linked h ab p) d ?_ ?_
    · intro z za zb
      by_cases zc : z = c
      · subst z; simpa using va
      simpa [Equiv.swap_apply_of_ne_of_ne za zc] using same z za zb
    simp only [Function.comp_apply, Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne ab.symm bc]
    by_cases ca : c = a
    · subst c; exact va.trans vb.symm
    exact (same _ ca bc.symm).trans vb.symm
  intro i j ij
  have g : (r.reindex (Equiv.swap a c)).pair (Equiv.swap a c i) (Equiv.swap a c j) := by
    simpa [Trace.reindex] using ij
  simpa using f _ _ g

def Twin (x y : FiveIndex) (S : Trace → Prop) : Prop :=
  ∀ l, S l → (¬(l.use (.inr x) ∧ l.use (.inr y))) ∧
    (¬l.use (.inr x) → ¬l.use (.inr y) → l.pair (.inr x) (.inr y))

lemma preserved (h : Base S) (f : Twin x y S) (g : ClosedSwap (.inr x) (.inr y) S)
    : Shore x y S := by
  refine ⟨h.valid,fun _ p => (f _ p).1,fun _ p => (f _ p).2,g,?_,h.many⟩
  intro l hl U d
  exact h.change _ hl U d

lemma pack_joins (h : Base S) (k : Base T) (xy : x ≠ y) (f : Twin x y S)
    (co : ∀ l r, S l → T r → Coherent l r)
    (hl : S l) (hr : Packed (.inr x) (.inr y) T r) : Joins x y l r := by
  rcases hr with ⟨s,_⟩|⟨u,t,s,ha,hb,bt,rfl⟩
  · intro p q w α β γ v z c
    obtain ⟨m,n⟩ := co _ _ hl s p q w α β γ v z c
    exact ⟨m,fun i j _ => n i j⟩
  intro p q w α β γ v z c
  have hu := k.valid _ s
  rw [reuse hu ha bt] at w
  have na := mt (w.agree x).mp ha
  have nb := mt (w.agree y).mp hb
  let C := Sum.elim β γ t
  let δ : FiveIndex → Prop := fun i => if i = x ∨ i = y then C else γ i
  have same (F : J → Prop) (i : Nine) (ix : i ≠ .inr x) (iy : i ≠ .inr y) :
      Sum.elim F δ i ↔ Sum.elim F γ i := by
    cases i with
    | inl a => rfl
    | inr i =>
      have e : i ≠ x := fun t => ix (congrArg Sum.inr t)
      have e' : i ≠ y := fun t => iy (congrArg Sum.inr t)
      simp [δ,e,e']
  have ab : (.inr x : Nine) ≠ .inr y := fun e => xy (Sum.inr.inj e)
  obtain ⟨m,n⟩ := co _ _ hl s p q w α β δ
    (patch (h.valid _ hl) ((f _ hl).2 na nb) v (same α) (by simp [δ]))
    (patch_right hu ab bt z (same β) (by simp [δ,C]) (by simp [δ,C])) c
  refine ⟨m,?_⟩
  rintro i j (⟨ix,iy⟩|e|e)
  · simpa [δ,ix,iy] using n i j
  · exact (na e).elim
  exact (nb e).elim

abbrev lift (e : Equiv.Perm FiveIndex) := Equiv.sumCongr (Equiv.refl J) e

lemma lift_swap (x y : FiveIndex) : lift (Equiv.swap x y) =
    Equiv.swap (.inr x : Nine) (.inr y) := by
  ext i
  cases i with
  | inl a => simp [lift,Equiv.swap_apply_def]
  | inr b => simp [lift,Equiv.swap_apply_def]

lemma coherent_rename (c : Coherent l r) (e : Equiv.Perm FiveIndex) :
    Coherent (l.reindex (lift e)) (r.reindex (lift e)) := by
  intro p q w α β γ v z ok
  have w' : Wiring l.use r.use p q := by
    refine ⟨?_,w.fwd,w.back⟩
    intro k
    simpa [Trace.reindex,lift] using w.agree (e.symm k)
  have st (u : Trace) (f : J → Prop) (s : (u.reindex (lift e)).steady (Sum.elim f γ)) :
      u.steady (Sum.elim f (γ ∘ e.symm)) := by
    intro i j ij
    have d : (u.reindex (lift e)).pair (lift e.symm i) (lift e.symm j) := by
      change u.pair (lift e ((lift e).symm i)) (lift e ((lift e).symm j))
      simpa only [Equiv.apply_symm_apply] using ij
    have h := s _ _ d
    cases i <;> cases j <;> exact h
  obtain ⟨m,n⟩ := c p q w' α β (γ ∘ e.symm) (st _ _ v) (st _ _ z) ok
  refine ⟨m,fun i j => ?_⟩
  simpa using n (e i) j

lemma coherent_reverse (c : Coherent l r) : Coherent r l := by
  intro p q w α β γ v z ok
  have align : ∀ a b, Near a b → (¬ l.use (.inl a) → q a ≠ b) → (β a ↔ α b) := by
    intro a b ab free
    apply Iff.symm
    apply ok b a (by unfold Near; rw [(by decide : ∀ i j : J, i + j = j + i) b a]; exact ab)
    intro ub k
    obtain ⟨_,tk,eq⟩ := w.fwd b ub
    rw [k] at tk eq
    exact free tk eq
  obtain ⟨m,n⟩ := c q p w.symm β α γ z v align
  exact ⟨fun i j => (m j i).symm,
    fun k t => (m 0 0).symm.trans (n k (mt (w.agree _).mpr t))⟩

lemma coherent_orbit (f : ClosedSwap (.inr x) (.inr y) S)
    (co : ∀ l r, S l → T r → Coherent l r)
    (hl : S l) (hr : orbit (.inr x) (.inr y) T r) : Coherent l r := by
  rcases hr with a|a
  · exact co _ _ hl a
  simpa only [lift_swap,twice_swap] using coherent_rename (co _ _ (f _ hl) a) (Equiv.swap x y)

lemma twice' (l : Trace) (f : Equiv.Perm Nine) : (l.reindex f.symm).reindex f = l :=
  twice l f.symm
lemma base_rename (h : Base S) (e : Equiv.Perm FiveIndex) : Base (rename S (lift e)) := by
  refine ⟨?_,fun _ s _ d => h.rename_change _ s d,?_⟩
  · intro l s
    have v := (h.valid _ s).rename (lift e)
    rw [twice'] at v
    exact v
  intro i j ij
  obtain ⟨k,q,l,t,v⟩ := h.many i j ij
  refine ⟨k,q,l.reindex (lift e),by simpa only [rename,twice] using t,?_⟩
  funext z; cases z <;> simp [Trace.reindex,v,lift]

lemma coherent_both (co : ∀ l r, S l → T r → Coherent l r)
    (e : Equiv.Perm FiveIndex) (hl : rename S (lift e) l)
    (hr : rename T (lift e) r) : Coherent l r := by
  have v := coherent_rename (co _ _ hl hr) e
  simpa only [twice'] using v

lemma swap_rename {f : Equiv.Perm Nine} (g : ClosedSwap (f a) (f b) S) :
    ClosedSwap a b (rename S f) := by
  intro l s
  have move (k : Nine) : Equiv.swap a b (f.symm k) =
      f.symm (Equiv.swap (f a) (f b) k) := by
    simpa using f.symm.injective.swap_apply (f a) (f b) k
  have eq : (l.reindex (Equiv.swap a b)).reindex f.symm =
      (l.reindex f.symm).reindex (Equiv.swap (f a) (f b)) := by
    simp only [Trace.reindex,move]
  show S ((l.reindex (Equiv.swap a b)).reindex f.symm)
  rw [eq]
  exact g _ s

lemma twin_rename (e : Equiv.Perm FiveIndex) (f : Twin (e x) (e y) S) :
    Twin x y (rename S (lift e)) := by
  intro l p
  have z := f _ p
  simpa [Trace.reindex,lift] using z

lemma order (xy : x ≠ y) : ∃ e : Equiv.Perm FiveIndex, e 3 = x ∧ e 4 = y := by
  let f := Equiv.swap 3 x
  have eq : f 3 = x := Equiv.swap_apply_left _ _
  have aux : 3 ≠ f.symm y := fun h => xy (eq.symm.trans ((congrArg f h).trans (f.apply_symm_apply _)))
  refine ⟨(Equiv.swap 4 (f.symm y)).trans f,?_,?_⟩
  · simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (3:FiveIndex) ≠ 4) aux]
      using eq
  simp

lemma main (small : NoEight) {d e : Book} (hd : Legal d) (he : Legal e) (md : Many d)
    (me : Many e) (sw : Swap d) (co : ∀ l r, d.has l → e.has r → Coherent l r)
    (xy : x ≠ y) (same : d.same (.inr x) (.inr y)) : False := by
  obtain ⟨f,xf,yf⟩ := order xy
  have g : ClosedSwap (.inr x) (.inr y) d.has := sw _ _ same
  have twin : Twin x y d.has :=
    fun l s => ⟨fun p => xy (Sum.inr.inj (hd.apart _ s _ _ same p.1 p.2)),
      hd.zero _ s _ _ (fun h => xy (Sum.inr.inj h)) same⟩
  have g' : ClosedSwap (.inr 3) (.inr 4) (rename d.has (lift f)) := by
    apply swap_rename
    change ClosedSwap (.inr (f 3)) (.inr (f 4)) d.has
    rw [xf,yf]; exact g
  have twin' : Twin 3 4 (rename d.has (lift f)) :=
    twin_rename _ (by rw [xf,yf];exact twin)
  have D := base_rename (base hd md) f
  have E := (base_rename (base he me) f).orbit' (.inr 3) (.inr 4)
  refine small _ _ (preserved D twin' g') (pack_shore E (orbit_swap _ _ _) (by decide))
    (fun l r s t => pack_joins D E (by decide) twin' (fun l r hl hr => ?_) s t)
  exact coherent_orbit g' (fun _ _ => coherent_both co f) hl hr

theorem repeated (small : NoEight) : RepeatedLaw := by
  intro d e compat md me sd se n
  apply n
  constructor
  · intro x y p
    by_contra xy
    exact main small compat.left compat.right md me sd compat.glue xy p
  intro x y p
  by_contra xy
  exact main small compat.right compat.left me md se
    (fun _ _ a b => coherent_reverse (compat.glue _ _ b a)) xy p

end Collapse
end Octagon

namespace Octagon.Collapse
open Classical
abbrev Family := (Nine → Prop) → (Nine → Nine → Prop) → Prop
def Holds (s : Family) (l : Trace) := s l.use l.pair

def Conditions (s : Family) :=
  (∀ u p, s u p → (Finset.univ.filter u).card = 3 ∧ (∀ i,¬u i → ∃! j,p i j) ∧
   (∀ i j,p i j → i≠j ∧ ¬u i ∧ ¬u j ∧ p j i) ∧ ¬(u (.inr 3) ∧ u (.inr 4)) ∧
   (¬u (.inr 3) → ¬u (.inr 4) → p (.inr 3) (.inr 4)) ∧
   (let f := Equiv.swap (Sum.inr 3 : Nine) (.inr 4)
    s (u ∘ f) (fun i j => p (f i) (f j))) ∧
   ∀ v, (Trace.mk u p).divides v → ∃ q, s v q ∧ (Trace.mk v q).divides u) ∧
   ∀ i j : J, i ≠ j → ∃ k, (k=i ∨ k=j) ∧ ∃ p, s (fun z => ∃ r, r≠k ∧ z=.inl r) p
lemma fromSystem {s : Family} (h : Conditions s) : Shore 3 4 (Holds s) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro l t
    obtain ⟨a,b,c,_⟩ := h.1 _ _ t
    exact ⟨a,b,c⟩
  · exact fun _ t => (h.1 _ _ t).2.2.2.1
  · exact fun _ t => (h.1 _ _ t).2.2.2.2.1
  · exact fun _ t => (h.1 _ _ t).2.2.2.2.2.1
  · intro l t v d
    obtain ⟨q,a,b⟩ := (h.1 _ _ t).2.2.2.2.2.2 v d
    exact ⟨⟨v,q⟩,a,rfl,b⟩
  intro i j ij
  obtain ⟨k,w,p,z⟩ := h.2 i j ij
  exact ⟨k,w,⟨_,p⟩,z,rfl⟩
lemma toSystem {S : Trace → Prop} (d : Shore 3 4 S) :
    Conditions (fun u p => S ⟨u,p⟩) := by
  constructor
  · intro u p s
    have t := d.valid _ s
    refine ⟨t.size,t.pairing,t.endpoints,d.single _ s,d.linked _ s,d.swap _ s,?_⟩
    intro v div
    obtain ⟨⟨_,q⟩,a,e,b⟩ := d.change _ s v div
    change _ = v at e
    subst v
    exact ⟨q,a,b⟩
  intro i j neq
  obtain ⟨k,w,⟨u,p⟩,s,e⟩ := d.many _ _ neq
  refine ⟨k,w,p,?_⟩
  change u = _ at e
  subst u
  exact s

theorem represented : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 ↔ NoEight := by
  constructor
  · intro no S T hs ht join
    apply no
    refine ⟨_,_,toSystem hs,toSystem ht,?_⟩
    intro u p v q s t eq g h a b
    exact join _ _ s t g h ⟨eq,a,b⟩
  intro no
  rintro ⟨s,t,hs,ht,c⟩
  apply no _ _ (fromSystem hs) (fromSystem ht)
  intro l r sl tr p q w
  exact c _ _ _ _ sl tr w.agree p q w.fwd w.back
end Octagon.Collapse

open Octagon
theorem OMA.solution :
  OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n G size md bip reg tf sq bound no cycle
  have big := fun S => bound S 3 (by decide) (by decide)
  have cut := fun S => bound S 4 (by decide) (by decide)
  obtain ⟨col⟩ := bip
  have good : Hexagon.Good G := by
    intro F sub d
    apply tf.2 F sub
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact d x
  have enough := Hexagon.enough reg big
  have sh := Force.split_of_no_hex size md col reg tf sq enough no
  obtain ⟨f,cyc⟩ := cycle
  have ring : Force.Round G 8 := by
    refine ⟨by decide,f,?_⟩
    intro i j ij
    have wrap := Force.next (by decide : 3 ≤ 8) i
    have e : i+1 = j := by apply Fin.ext; omega
    rw [← e]
    exact cyc i
  rcases Octagon.reduce reg enough good cut sq no sh ring with grid|o
  · obtain ⟨i,j,r,p,q,h,_⟩ := grid
    exact Or.inl ⟨col,i,j,⟨r,h.ir⟩,⟨p,h.ip⟩,h.ne,h.cr,h.cp,h.inc⟩
  obtain ⟨i,j,S,X,Y,Z,W,F,B,P,Q,A,L,N⟩ := o
  have law := N.compatible reg enough good sq no
  obtain ⟨left,right⟩ := N.both reg enough
  by_cases distinct : Separate (book G (X ∪ Y) (label P A) (label F L)) ∧
      Separate (book G (Z ∪ W) (label Q L) (label B A))
  · obtain ⟨a,free,_⟩ := N.pin
    have d := N.l.sparse reg enough cut N.left ⟨a,free⟩ distinct.1
    have e := N.r.sparse reg enough cut N.right N.free distinct.2
    have s := emit law.left distinct.1 d
      (N.l.contact reg enough cut N.left ⟨a,free⟩ distinct.1 law.left)
      (N.l.patches reg enough N.left distinct.1) left
    have t := emit law.right distinct.2 e
      (N.r.contact reg enough cut N.right N.free distinct.2 law.right)
      (N.r.patches reg enough N.right distinct.2) right
    refine Or.inr ⟨False, tracesOf _,tracesOf _,⟨fun _ => s.1,?_,s.2.2⟩,⟨fun _ => t.1,?_,t.2.2⟩,?_⟩
    · intro u p m
      obtain ⟨x,y,z,h⟩ := s.2.1 u p m
      exact ⟨x,y,z,False.elim,h⟩
    · intro u p m
      obtain ⟨x,y,z,h⟩ := t.2.1 u p m
      exact ⟨x,y,z,False.elim,h⟩
    intro u p v q m n eq g h l r α β γ k j y
    obtain ⟨a,b⟩ := law.glue _ _ m n g h ⟨eq,l,r⟩ α β γ k j y
    exact ⟨a,fun i w _ => b i w⟩
  by_cases avoid : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2
  · have repeated := Collapse.repeated (Collapse.represented.mp avoid)
    exact (repeated _ _ law left right N.left.swap N.right.swap distinct).elim
  unfold OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 at avoid
  obtain ⟨s,t,hs,ht,c⟩ := Classical.byContradiction avoid
  refine Or.inr ⟨True,s,t,⟨fun no => (no trivial).elim,?_,hs.2⟩,
    ⟨fun no => (no trivial).elim,?_,ht.2⟩,?_⟩
  · intro u p m
    obtain ⟨x,y,z,a,b,d,e⟩ := hs.1 u p m
    exact ⟨x,y,z,fun _ => ⟨a,b,d⟩,e⟩
  · intro u p m
    obtain ⟨x,y,z,a,b,d,e⟩ := ht.1 u p m
    exact ⟨x,y,z,fun _ => ⟨a,b,d⟩,e⟩
  intro u p v q m n eq g h l r α β γ k j y
  obtain ⟨a,b⟩ := c u p v q m n eq g h l r α β γ k j y
  exact ⟨a,fun i w z => b i w (z.resolve_left fun no => no trivial)⟩
