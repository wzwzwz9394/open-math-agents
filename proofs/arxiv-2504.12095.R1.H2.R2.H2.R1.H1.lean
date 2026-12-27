import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1

-- Credit: @ArneDeutsch
/-!
# Five-edge cuts with two large shores

Use expansion and Hall to prescribe two edges of a perfect matching.
Three disjoint matchings then constrain the paths crossing either
shore. Joining incompatible paths yields a disconnected 2-factor.

The perfect matching lemmas build on @bigdegenenergy's parity proof.
For context see Conjecture 1.1 in https://arxiv.org/abs/2504.12095.
-/

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {D X Y : Finset (Fin n)} {i : Fin 2}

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

lemma ClosedAt.neg {T} (h : ClosedAt G D m T) :
    ClosedAt G D m (fun x => ¬ T x) :=
  fun x hx y hy a k => not_congr (h x hx y hy a k)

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

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}

lemma walk (b g : MapV n) (l : Whole G b) (r : Whole G g) (c : G.Coloring (Fin 2))
    (i : Fin 2) (x) :
    (fun z => if c z = i then g z else b z) (if c x = i then b x else g x) = x := by
  by_cases k : c x = i
  · have ne := c.valid (l.adj x)
    rw [if_pos k]
    exact (if_neg (show c (b x) ≠ i by omega)).trans (l.rev x)
  · have ne := c.valid (r.adj x)
    rw [if_neg k]
    exact (if_pos (show c (g x) = i by omega)).trans (r.rev x)

def Out (S : Finset (Fin n)) (b : MapV n) (x : Fin n) := x ∈ S ∧ b x ∉ S

/-- Isolate the path starting at the blue edge at a majority vertex.
It ends at another majority vertex on a green edge, provided every
blue crossing vertex has the majority color. -/
lemma isolate (c : G.Coloring (Fin 2)) (i : Fin 2)
    (l : Whole G b) (r : Whole G g) {x} (start : Out S b x)
    (blue : ∀ y, Out S b y → y = x) (col : c x = i) :
    ∃ (T : Fin n → Prop) (z : Fin n), Shut S b T ∧ Shut S g T ∧ T x ∧
      Out S g z ∧ c z = i ∧ ∀ y, Out S g y → (T y ↔ y = z) := by
  let f y := if c y = i then g y else b y
  let h y := if c y = i then b y else g y
  have hx : h x ∉ S := by simpa [h,col] using start.2
  obtain ⟨T,z,fs,hs,first,zd,out,last⟩ :=
    chain S f h (fun y _ _ => walk _ _ r l c i y) (fun y _ _ => walk _ _ l r c i y)
      x start.1 hx
  have cz : c z = i := by
    by_contra v
    have := blue z ⟨zd,by simpa [f,v] using out⟩
    exact v (this ▸ col)
  have shut (u : MapV n) (e : ∀ y, u y = f y ∨ u y = h y) : Shut S u T := by
    intro y hy k
    rcases e y with a|a
    · rw [a] at k ⊢
      exact fs y hy k
    · rw [a] at k ⊢
      exact hs y hy k
  refine ⟨T,z,shut b (fun y => by by_cases w : c y = i <;> simp [f,h,w]),
    shut g (fun y => by by_cases w : c y = i <;> simp [f,h,w]),
    (first _ start.1 hx).mpr rfl,⟨zd,by simpa [f,cz] using out⟩,cz,?_⟩
  intro y hy
  by_cases k : c y = i
  · exact last y hy.1 (by simpa [f,k] using hy.2)
  rw [first y hy.1 (by simpa [h,k] using hy.2)]
  exact iff_of_false (fun eq => k (eq.symm ▸ col)) (fun eq => k (eq.symm ▸ cz))

end Five

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}
variable {a : MapV n} {F : Finset (Fin n)} {t u v : Fin n} {i : Fin 2}

structure Border (G : SimpleGraph (Fin n)) (S F : Finset (Fin n)) (a : MapV n) : Prop where
  src : F ⊆ S
  dst : ∀ x ∈ F, a x ∉ S
  adj : ∀ x ∈ F, G.Adj x (a x)
  all : ∀ x ∈ S, ∀ y, y ∉ S → G.Adj x y → x ∈ F ∧ a x = y
  inj : Set.InjOn a F

def Single (F : Finset (Fin n)) (a m : MapV n) (t : Fin n) :=
  ∀ x ∈ F, m x = a x ↔ x = t

def Side (G : SimpleGraph (Fin n)) (S F : Finset (Fin n)) (a : MapV n) (t v z : Fin n) :=
  ∃ (m : MapV n) (T : Fin n → Prop), Whole G m ∧ Single F a m t ∧
    ClosedAt G S m T ∧ ∀ x ∈ F, x ≠ t → (T x ↔ x = v ∨ x = z)

lemma Border.out (e : Border G S F a) (l : Whole G m)
    (x : Fin n) (ox : Out S m x) : x ∈ F ∧ m x = a x :=
  (e.all x ox.1 _ ox.2 (l.adj x)).imp_right Eq.symm

lemma Border.side (e : Border G S F a) (c : G.Coloring (Fin 2)) (size : F.card = 5) (m₀ : t ∈ F) (tv : t ≠ v)
    (mu : u ∈ F) (mv : v ∈ F) (tu : t ≠ u)
    (maj : ∀ x ∈ F, x ≠ v → c x = i) (min : c v ≠ i) (uv : u ≠ v)
    (l : Whole G m) (r : Whole G b) (s : Whole G g)
    (red : Single F a m t) (blue : Single F a b u)
    (tr : Trio G Finset.univ m b g) :
    ∃ z ∈ F, z ≠ t ∧ z ≠ v ∧ z ≠ u ∧ Side G S F a t v z := by
  have bu := (blue _ mu).mpr rfl
  have start : Out S b u := ⟨e.src mu,by rw [bu];exact e.dst _ mu⟩
  have only (x) (ox : Out S b x) : x = u := by
    obtain ⟨h,p⟩ := e.out r x ox
    exact (blue x h).mp p
  obtain ⟨T,w,bs,gs,hit,wo,cw,mark⟩ := isolate c i r s start only (maj u mu uv)
  obtain ⟨mw,gw⟩ := e.out s w wo
  have wt : w ≠ t := fun k => tr.ag w (Finset.mem_univ _)
    (((red w mw).mpr k).trans gw.symm)
  have wu : w ≠ u := fun k => tr.bg w (Finset.mem_univ _)
    (((blue w mw).mpr k).trans gw.symm)
  have wv : w ≠ v := fun k => min (k ▸ cw)
  have cl : ClosedAt G S m T := by
    intro x h y hy f ne
    rcases (tr.all x (Finset.mem_univ _) y f).resolve_left ne with rfl|rfl
    · exact bs x h hy
    · exact gs x h hy
  have spec (x) (h : x ∈ F) (ne : x ≠ t) : T x ↔ x = u ∨ x = w := by
    by_cases k : x = u
    · subst x; exact iff_of_true hit (Or.inl rfl)
    have gg := ((tr.all x (Finset.mem_univ _) _ (e.adj x h)).resolve_left
      (mt (red x h).mp ne)).resolve_left (mt (blue x h).mp k)
    rw [mark _ ⟨e.src h,by rw [gg]; exact e.dst _ h⟩,or_iff_right k]
  let R := ((F.erase t).erase u).erase w
  have h₁ : u ∈ F.erase t := Finset.mem_erase.mpr ⟨tu.symm,mu⟩
  have h₂ : w ∈ (F.erase t).erase u := Finset.mem_erase.mpr ⟨wu,Finset.mem_erase.mpr ⟨wt,mw⟩⟩
  have h₃ : v ∈ R := by simp [R,wv.symm,uv.symm,tv.symm,mv]
  have two : R.card = 2 := by
    unfold R
    rw [Finset.card_erase_of_mem h₂,Finset.card_erase_of_mem h₁,Finset.card_erase_of_mem m₀,size]
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (R.erase v).card by
    rw [Finset.card_erase_of_mem h₃,two]; decide)
  obtain ⟨zv,zr⟩ := Finset.mem_erase.mp hz
  have pair : ({v,z} : Finset (Fin n)) = R := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset h₃ (Finset.singleton_subset_iff.mpr zr)) (by rw [Finset.card_pair zv.symm,two])
  have tmp := zr
  simp only [R,Finset.mem_erase] at tmp
  refine ⟨z,tmp.2.2.2,tmp.2.2.1,zv,tmp.2.1,m,fun x => ¬ T x,l,red,cl.neg,?_⟩
  intro x h ne
  have eq := Finset.ext_iff.mp pair x
  simp only [R,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton,h] at eq
  change ¬ T x ↔ _
  rw [spec x h ne]
  tauto

end Five

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}
variable {a : MapV n} {F : Finset (Fin n)} {t u v : Fin n} {i : Fin 2}

lemma overlap {α : Type} {D : Finset α} (size : D.card = 3)
    {P Q : α → Prop}
    (l : ∀ x ∈ D, ∃ y ∈ D, y ≠ x ∧ P y)
    (r : ∀ x ∈ D, ∃ y ∈ D, y ≠ x ∧ Q y) :
    ∃ y ∈ D, P y ∧ Q y := by
  have two (T : α → Prop) (h : ∀ x ∈ D, ∃ y ∈ D, y ≠ x ∧ T y) :
      2 ≤ (D.filter T).card := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    obtain ⟨u,hu,_,p⟩ := h x hx
    obtain ⟨v,hv,ne,q⟩ := h u hu
    have inc : ({v,u} : Finset α) ⊆ D.filter T :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨hv,q⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hu,p⟩))
    simpa [Finset.card_pair ne] using Finset.card_le_card inc
  by_contra! no
  have dj : Disjoint (D.filter P) (D.filter Q) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h g
    obtain ⟨mem,t⟩ := Finset.mem_filter.mp h
    exact no x mem t (Finset.mem_filter.mp g).2
  have le := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset P D) (Finset.filter_subset Q D))
  rw [Finset.card_union_of_disjoint dj] at le
  have := two P l
  have := two Q r
  omega

variable {z : Fin n} {d : MapV n}

lemma clash (e : Border G S F a) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (good : Good G) (inv : ∀ x ∈ F, d (a x) = x)
    (mv : v ∈ F) (vt : v ≠ t) (mu : u ∈ F) (ut : u ≠ t) (uv : u ≠ v) (uz : u ≠ z)
    (mz : z ∈ F) (m₀ : t ∈ F)
    (l : Side G S F a t v z)
    (r : Side G Sᶜ (F.image a) d (a t) (a v) (a z)) : False := by
  obtain ⟨p,L,lp,sel,cl,sig⟩ := l
  obtain ⟨q,R,rq,sel',cr,sig'⟩ := r
  have right (x) (hx : x ∈ F) : q (a x) = x ↔ x = t := by
    have h := sel' _ (Finset.mem_image_of_mem a hx)
    rw [inv x hx] at h
    exact h.trans ⟨fun f => e.inj hx m₀ f,congrArg a⟩
  have cross (x) (hx : x ∈ S) (y) (hy : y ∉ S) (g : G.Adj x y) :
      (p x = y ↔ q y = x) ∧ (p x ≠ y → (L x ↔ R y)) := by
    obtain ⟨h,rfl⟩ := e.all x hx y hy g
    refine ⟨(sel x h).trans (right x h).symm,fun ne => ?_⟩
    have nt := mt (sel x h).mpr ne
    rw [sig x h nt,sig' _ (Finset.mem_image_of_mem a h) (fun eq => nt (e.inj h m₀ eq))]
    exact or_congr ⟨congrArg a,fun he => e.inj h mv he⟩ ⟨congrArg a,fun he => e.inj h mz he⟩
  let f := fun x => if x ∈ S then p x else q x
  let T := fun x => if x ∈ S then L x else R x
  have wh : Whole G f := by
    constructor
    · intro x
      unfold f
      split
      · exact lp.adj x
      · exact rq.adj x
    · intro x
      by_cases h : x ∈ S
      · rw [show f x = p x from if_pos h]
        by_cases k : p x ∈ S
        · exact (if_pos k).trans (lp.rev x)
        exact (if_neg k).trans ((cross _ h _ k (lp.adj x)).1.mp rfl)
      · rw [show f x = q x from if_neg h]
        by_cases k : q x ∈ S
        · exact (if_pos k).trans ((cross _ k _ h (rq.adj x).symm).1.mpr rfl)
        exact (if_neg k).trans (rq.rev x)
  have shut (x y) (g : G.Adj x y) (ne : f x ≠ y) : T x ↔ T y := by
    unfold f at ne
    unfold T
    by_cases h : x ∈ S <;> by_cases k : y ∈ S <;> simp only [h,k,if_true,if_false] at ne ⊢
    · exact cl _ h _ k g ne
    · exact (cross _ h _ k g).2 ne
    · have a := cross _ k _ h g.symm
      exact (a.2 (mt a.1.mp ne)).symm
    · exact cr _ (Finset.mem_compl.mpr h) _ (Finset.mem_compl.mpr k) g ne
  have eq := wh.constant reg good shut v u
  unfold T at eq
  rw [if_pos (e.src mv),if_pos (e.src mu),sig v mv vt,sig u mu ut] at eq
  exact (eq.mp (Or.inl rfl)).elim uv uz

end Five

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

structure Layout (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2))
    (S F : Finset (Fin n)) (a : MapV n) (i : Fin 2) (v : Fin n) : Prop where
  edge : Border G S F a
  size : F.card = 5
  mem : v ∈ F
  min : c v ≠ i
  maj : ∀ x ∈ F, x ≠ v → c x = i
  bal : (S.filter fun x => c x = i).card = (S.filter fun x => ¬ c x = i).card + 1

variable {p q : Fin n}

lemma Layout.cross (e : Layout G c S F a i v) (l : Whole G m) :
    ∃ x ∈ F, x ≠ v ∧ m x = a x := by
  let A := S.filter fun x => c x = i
  let B := S.filter fun x => ¬ c x = i
  by_contra! h
  have sub : A.image m ⊆ B := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s,col⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_,fun eq => c.valid (l.adj x) (col.trans eq.symm)⟩
    by_contra no
    obtain ⟨xF,g⟩ := e.edge.out l x ⟨s,no⟩
    exact h _ xF (fun k => e.min (k ▸ col)) g
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (Function.Involutive.injective l.rev)] at bound
  have card : A.card = B.card + 1 := e.bal
  omega

lemma Layout.third (e : Layout G c S F a i v) (l : Whole G m)
    (hp : p ∈ F) (hq : q ∈ F) (pv : p ≠ v) (qv : q ≠ v) (pq : p ≠ q)
    (pm : m p = a p) (qm : m q = a q) : m v = a v := by
  let A := S.filter fun x => c x = i
  let B := S.filter fun x => ¬ c x = i
  by_contra h
  have sub : B.image m ⊆ A \ {p,q} := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨s,col⟩ := Finset.mem_filter.mp hx
    have d := c.valid (l.adj x)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_,by omega⟩,?_⟩
    · by_contra no
      obtain ⟨xF,g⟩ := e.edge.out l x ⟨s,no⟩
      have xv : x = v := not_not.mp (fun k => col (e.maj _ xF k))
      exact h (xv ▸ g)
    · have eq := l.rev x
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (g|g)
      · rw [g,pm] at eq
        exact e.edge.dst _ hp (eq.symm ▸ s)
      · rw [g,qm] at eq
        exact e.edge.dst _ hq (eq.symm ▸ s)
  have both : ({p,q} : Finset (Fin n)) ⊆ A := Finset.insert_subset
    (Finset.mem_filter.mpr ⟨e.edge.src hp,e.maj _ hp pv⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨e.edge.src hq,e.maj _ hq qv⟩))
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (Function.Involutive.injective l.rev),
    Finset.card_sdiff_of_subset both,Finset.card_pair pq] at bound
  have card : A.card = B.card + 1 := e.bal
  have pos : 2 ≤ A.card := by simpa [Finset.card_pair pq] using Finset.card_le_card both
  omega

lemma full (l : Trio G Finset.univ m b g) : Whole G m :=
  ⟨fun x => l.l.adj x (Finset.mem_univ _),
   fun x => l.l.rev x (Finset.mem_univ _) (Finset.mem_univ _)⟩

lemma Layout.pair (e : Layout G c S F a i v)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (big : Hexagon.Enough G)
    (h₀ : t ∈ F) (hu : u ∈ F) (tv : t ≠ v) (uv : u ≠ v) (tu : t ≠ u) :
    ∃ m b g, Trio G Finset.univ m b g ∧ Single F a m t ∧ Single F a b u := by
  let D := ((F.erase t).erase u).erase v
  have cu : u ∈ F.erase t := Finset.mem_erase.mpr ⟨tu.symm,hu⟩
  have cv : v ∈ (F.erase t).erase u := by simp [tv.symm,uv.symm,e.mem]
  have two : D.card = 2 := by
    unfold D
    rw [Finset.card_erase_of_mem cv,Finset.card_erase_of_mem cu,Finset.card_erase_of_mem h₀,e.size]
  obtain ⟨p,q,pq,eq⟩ := Finset.card_eq_two.mp two
  have info (x) : x = p ∨ x = q ↔ x ≠ v ∧ x ≠ u ∧ x ≠ t ∧ x ∈ F := by
    have := Finset.ext_iff.mp eq x
    simpa only [D,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton] using this.symm
  obtain ⟨pv,_,_,hp⟩ := (info p).mp (Or.inl rfl)
  obtain ⟨qv,_,_,hq⟩ := (info q).mp (Or.inr rfl)
  obtain ⟨r,l,pr,qr⟩ := extend_two c i reg big (e.maj p hp pv) (e.maj q hq qv)
    (e.edge.adj p hp) (e.edge.adj q hq) pq (fun eq => pq (e.edge.inj hp hq eq))
  have vr := e.third l hp hq pv qv pq pr qr
  obtain ⟨b,g,tr⟩ := l.trio c reg Finset.univ (l := r) (fun _ _ => rfl)
  have use {f : MapV n} (w : Whole G f) (diff : Apart Finset.univ r f) :
      Single F a f t ∨ Single F a f u := by
    have forbid (x) (hx : x ∈ F) (m : f x = a x) : x = t ∨ x = u := by
      have no : r x ≠ a x := fun s => diff x (Finset.mem_univ _) (s.trans m.symm)
      by_contra! h
      by_cases k : x = v
      · exact no (k.symm ▸ vr)
      rcases (info x).mpr ⟨k,h.2,h.1,hx⟩ with rfl|rfl <;> contradiction
    obtain ⟨x,hx,xv,mx⟩ := e.cross w
    have one : Single F a f x := by
      intro y hy
      refine ⟨fun my => ?_,fun eq => eq.symm ▸ mx⟩
      have yv : y ≠ v := by rcases forbid y hy my with rfl|rfl <;> assumption
      by_contra ne
      exact diff v (Finset.mem_univ _) (vr.trans (e.third w hy hx yv xv ne my mx).symm)
    rcases forbid x hx mx with rfl|rfl
    · exact Or.inl one
    · exact Or.inr one
  rcases use (full tr.next) tr.ab with h|h <;>
    rcases use (full tr.symm.next) tr.ag with k|k
  · exact (tr.bg _ (Finset.mem_univ _) (((h _ h₀).mpr rfl).trans ((k _ h₀).mpr rfl).symm)).elim
  · exact ⟨_,_,_,tr.next.symm,h,k⟩
  · exact ⟨_,_,_,tr.symm.next.symm,k,h⟩
  · exact (tr.bg _ (Finset.mem_univ _) (((h _ hu).mpr rfl).trans ((k _ hu).mpr rfl).symm)).elim

end Five

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}
variable {a : MapV n} {F : Finset (Fin n)} {t u v : Fin n} {i : Fin 2}
variable {d : MapV n}

lemma reflect_single (e : Border G S F a) (inv : ∀ x ∈ F, d (a x) = x)
    (hv : v ∈ F) (l : Whole G m) (s : Single F a m v) :
    Single (F.image a) d m (a v) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  rw [inv x hx,← (show m x = a x ↔ m (a x) = x from
    ⟨fun g => by rw [← g,l.rev],fun g => (congrArg m g.symm).trans (l.rev _)⟩),s x hx]
  exact ⟨congrArg a,fun he => e.inj hx hv he⟩

lemma Layout.impossible (e : Layout G c S F a i v)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (big : Hexagon.Enough G) (good : Good G)
    (rev : Border G Sᶜ (F.image a) d) (inv : ∀ x ∈ F, d (a x) = x) : False := by
  obtain ⟨t,tm⟩ := Finset.card_pos.mp (show 0 < (F.erase v).card by
    rw [Finset.card_erase_of_mem e.mem,e.size]; decide)
  obtain ⟨tv,tf⟩ := Finset.mem_erase.mp tm
  let D := (F.erase v).erase t
  have card : D.card = 3 := by
    unfold D
    rw [Finset.card_erase_of_mem tm,Finset.card_erase_of_mem e.mem,e.size]
  let L z := Side G S F a t v z
  let R z := Side G Sᶜ (F.image a) d (a t) (a v) (a z)
  have both (u) (hu : u ∈ D) :
      (∃ z ∈ D, z ≠ u ∧ L z) ∧ (∃ z ∈ D, z ≠ u ∧ R z) := by
    obtain ⟨ut,h⟩ := Finset.mem_erase.mp hu
    obtain ⟨uv,uf⟩ := Finset.mem_erase.mp h
    obtain ⟨m,b,g,tr,red,blue⟩ := e.pair reg big tf uf tv uv ut.symm
    have lm := full tr
    have lb := full tr.next
    have lg := full tr.symm.next
    constructor
    · obtain ⟨z,f,zt,zv,zu,k⟩ := e.edge.side c e.size tf tv uf e.mem ut.symm e.maj e.min
        uv lm lb lg red blue tr
      exact ⟨z,Finset.mem_erase.mpr ⟨zt,Finset.mem_erase.mpr ⟨zv,f⟩⟩,zu,k⟩
    · have eq : (F.image a).card = 5 := (Finset.card_image_of_injOn e.edge.inj).trans e.size
      have at' := Finset.mem_image_of_mem a tf
      have au := Finset.mem_image_of_mem a uf
      have av := Finset.mem_image_of_mem a e.mem
      have same (x) (hx : x ∈ F) (ne : x ≠ v) : c (a x) = c v := by
        have := c.valid (e.edge.adj _ hx)
        have := e.maj x hx ne
        have := e.min
        omega
      have maj (y) (hy : y ∈ F.image a) (ne : y ≠ a v) : c y = c v := by
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        exact same x hx (fun z => ne (congrArg a z))
      obtain ⟨w,f,wt,wv,wu,k⟩ := rev.side c eq at' (fun g => tv (e.edge.inj tf e.mem g))
        au av (fun g => ut (e.edge.inj uf tf g.symm)) maj (c.valid (e.edge.adj _ e.mem)).symm
        (fun g => uv (e.edge.inj uf e.mem g)) lm lb lg
        (reflect_single e.edge inv tf lm red) (reflect_single e.edge inv uf lb blue) tr
      obtain ⟨z,zf,rfl⟩ := Finset.mem_image.mp f
      exact ⟨z,Finset.mem_erase.mpr ⟨fun k => wt (congrArg a k),Finset.mem_erase.mpr
        ⟨fun k => wv (congrArg a k),zf⟩⟩,fun k => wu (congrArg a k),k⟩
  obtain ⟨z,zd,l,r⟩ := overlap card (P := L) (Q := R)
    (fun x hx => (both x hx).1) (fun x hx => (both x hx).2)
  obtain ⟨u,ud⟩ := Finset.card_pos.mp (show 0 < (D.erase z).card by
    rw [Finset.card_erase_of_mem zd,card]; decide)
  obtain ⟨uz,um⟩ := Finset.mem_erase.mp ud
  obtain ⟨ut,h⟩ := Finset.mem_erase.mp um
  obtain ⟨uv,uf⟩ := Finset.mem_erase.mp h
  exact clash e.edge reg good inv e.mem tv.symm uf ut uv uz
    (Finset.mem_erase.mp (Finset.mem_erase.mp zd).2).2 tf l r

end Five

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}
variable {a : MapV n} {F : Finset (Fin n)} {t u v : Fin n} {i : Fin 2}
lemma unique_five (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 3 ≤ T.card → T.card + 3 ≤ n →
      5 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 4 ≤ S.card) (st : S.card + 4 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 5)
    {x : Fin n} (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1 := by
  let T := S.erase x
  have ds : T.card + 1 = S.card := Finset.card_erase_add_one hx
  have low := big T (by omega) (by omega)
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
  omega

lemma border (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (ind : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ (F : Finset (Fin n)) (a d : MapV n),
      Border G S F a ∧ Border G Sᶜ (F.image a) d ∧ ∀ x ∈ F, d (a x) = x := by
  let flips (x y) := G.Adj x y ∧ ¬ (x ∈ S ↔ y ∈ S)
  have ex (x) : ∃ y, ∀ z, flips x z → y = z := by
    by_cases h : ∃ z, flips x z
    · obtain ⟨z,g,hz⟩ := h
      exact ⟨z,fun w hw => ind g hw.1 hz hw.2⟩
    exact ⟨x,fun z k => (h ⟨z,k⟩).elim⟩
  choose a ha using ex
  let F := S.filter fun x => ∃ y, flips x y
  have info (x) (hx : x ∈ F) : x ∈ S ∧ a x ∉ S ∧ G.Adj x (a x) ∧ a (a x) = x := by
    obtain ⟨h,y,hy⟩ := Finset.mem_filter.mp hx
    rw [ha x y hy]
    exact ⟨h,fun k => hy.2 (iff_of_true h k),hy.1,ha y x ⟨hy.1.symm,fun eq => hy.2 eq.symm⟩⟩
  have inv (x) (hx : x ∈ F) := (info x hx).2.2.2
  have all (x) (h : x ∈ S) (y) (k : y ∉ S) (g : G.Adj x y) : x ∈ F ∧ a x = y := by
    have u : flips x y := ⟨g,fun eq => k (eq.mp h)⟩
    exact ⟨Finset.mem_filter.mpr ⟨h,y,u⟩,ha _ _ u⟩
  have rev (y) (h : y ∈ F.image a) :
      y ∈ Sᶜ ∧ a y ∉ Sᶜ ∧ G.Adj y (a y) ∧ a (a y) = y := by
    obtain ⟨x,k,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨m,o,g,e⟩ := info x k
    rw [e]
    exact ⟨Finset.mem_compl.mpr o,fun b => Finset.mem_compl.mp b m,g.symm,rfl⟩
  refine ⟨F,a,a,⟨fun x k => (info x k).1,fun x k => (info x k).2.1,
    fun x k => (info x k).2.2.1,all,fun x h y k eq =>
      (inv x h).symm.trans ((congrArg a eq).trans (inv y k))⟩,
    ⟨fun y h => (rev y h).1,fun y h => (rev y h).2.1,fun y h => (rev y h).2.2.1,?_,
    fun x h y k eq => (rev x h).2.2.2.symm.trans ((congrArg a eq).trans (rev y k).2.2.2)⟩,inv⟩
  intro x h y k g
  obtain ⟨hy,rfl⟩ := all y (by simpa using k) x (Finset.mem_compl.mp h) g.symm
  exact ⟨Finset.mem_image_of_mem a hy,inv y hy⟩

lemma Border.sum (e : Border G S F a) (T : Finset (Fin n)) (sub : T ⊆ S) :
    (∑ x ∈ T, (G.neighborSet x \ (S : Set (Fin n))).ncard) = (T ∩ F).card := by
  have eq : T ∩ F = T.filter (· ∈ F) := by ext; simp
  rw [eq,Finset.card_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  split
  next h =>
    have one : G.neighborSet x \ (S : Set (Fin n)) = {a x} := by
      ext y
      exact ⟨fun p => (e.all x (sub hx) y p.2 p.1).2.symm,fun p => by
        obtain rfl : y = a x := p
        exact ⟨e.adj x h,e.dst x h⟩⟩
    rw [one,Set.ncard_singleton]
  next h =>
    have inc : G.neighborSet x ⊆ (S : Set (Fin n)) :=
      fun y g => not_not.mp fun no => h (e.all _ (sub hx) _ no g).1
    rw [Set.sdiff_eq_empty.mpr inc,Set.ncard_empty]

end Five

namespace Five
open SimpleGraph OMA.S_arxiv_2504_12095 Classical FourCut Hexagon
variable {n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {m b g : MapV n}
variable {a : MapV n} {F : Finset (Fin n)} {t u v : Fin n} {i : Fin 2}
lemma independent_five (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 3 ≤ T.card → T.card + 3 ≤ n →
      5 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 4 ≤ S.card) (st : S.card + 4 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 5)
    {x y z} (e : G.Adj x y) (f : G.Adj x z)
    (ey : ¬ (x ∈ S ↔ y ∈ S)) (ez : ¬ (x ∈ S ↔ z ∈ S)) : y = z := by
  by_cases hx : x ∈ S
  · have u := unique_five reg big sz st hc hx
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y ⟨e,fun hy => ey (iff_of_true hx hy)⟩
      z ⟨f,fun hz => ez (iff_of_true hx hz)⟩
  · have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have u := unique_five reg big (S := Sᶜ) (by omega) (by omega)
      ((flip_cut G S).trans hc) (Finset.mem_compl.mpr hx)
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y
      ⟨e,fun hy => ey (iff_of_false hx (Finset.mem_compl.mp hy))⟩ z
      ⟨f,fun hz => ez (iff_of_false hx (Finset.mem_compl.mp hz))⟩

lemma Border.layout (e : Border G S F a) (c : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (size : F.card = 5) :
    ∃ i v, Layout G c S F a i v := by
  have bal (j : Fin 2) :
      (F.filter fun x => c x = j).card + 3*(S.filter fun x => ¬ c x = j).card =
      (F.filter fun x => ¬ c x = j).card + 3*(S.filter fun x => c x = j).card := by
    have h := balance c j reg S
    dsimp only at h
    have eq (p : Fin n → Prop) [DecidablePred p] : S.filter p ∩ F = F.filter p := by
      ext x
      simp only [Finset.mem_inter,Finset.mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨e.src h.1,h.2⟩,h.1⟩⟩
    rw [e.sum _ (Finset.filter_subset _ _),e.sum _ (Finset.filter_subset _ _),eq,eq] at h
    exact h
  have ex : ∃ j : Fin 2, (F.filter fun x => ¬ c x = j).card = 1 := by
    have := bal 0
    have := Finset.card_filter_add_card_filter_not (s := F) (fun x => c x = 0)
    by_cases h : (F.filter fun x => ¬ c x = 0).card = 1
    · exact ⟨0,h⟩
    refine ⟨1,?_⟩
    rw [show (F.filter fun x => ¬ c x = 1) = (F.filter fun x => c x = 0) by
      ext x; simp only [Finset.mem_filter]; exact and_congr_right (fun _ => by omega)]
    omega
  obtain ⟨j,h⟩ := ex
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
  obtain ⟨mem,ne⟩ := Finset.mem_filter.mp (show v ∈ F.filter (fun x => ¬ c x = j)
    by rw [hv]; exact Finset.mem_singleton_self v)
  refine ⟨j,v,e,size,mem,ne,?_,?_⟩
  · intro x hx xv
    by_contra no
    have mx : x ∈ F.filter (fun y => ¬ c y = j) := Finset.mem_filter.mpr ⟨hx,no⟩
    rw [hv] at mx
    exact xv (Finset.mem_singleton.mp mx)
  · have := bal j
    have := Finset.card_filter_add_card_filter_not (s := F) (fun x => c x = j)
    omega

def SixCut (G : SimpleGraph (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), 4 ≤ S.card → S.card + 4 ≤ n →
    6 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard

theorem six_cut (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) (big : Hexagon.Enough G) : SixCut G := by
  have strong := FourCut.strong_cut bip reg tf big
  intro S sz st
  have low := strong S (by omega) (by omega)
  by_contra! h
  have hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 5 := by omega
  obtain ⟨F,a,d,e,r,inv⟩ := border G S (independent_five reg strong sz st hc)
  have size := e.sum S (Finset.Subset.refl _)
  rw [hc,Finset.inter_eq_right.mpr e.src] at size
  obtain ⟨c⟩ := bip
  obtain ⟨i,v,u⟩ := e.layout c reg size.symm
  apply u.impossible reg big _ r inv
  intro H sub deg
  have rd : H.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact deg x
  exact tf.2 H sub (by convert rd)

end Five

theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1.H1 := by
  intro n G bip reg tf big
  exact Five.six_cut bip reg tf big
