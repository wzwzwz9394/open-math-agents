import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1

-- Credit: @ArneDeutsch
/-!
# Excluding a subdivided utility graph

The six branch vertices and nine subdivision vertices determine an exterior.
Record the three matching edges leaving the exterior and the pairing of the
other six ports. Classify compatible pairings and compare the signs of four
completions. This is the grid case in the proof of Conjecture 1.1 of
https://arxiv.org/abs/2504.12095. The proof uses the cut identities and
degree identity in the ancestor reductions, including @bigdegenenergy's work.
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
end Hexagon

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

namespace Octagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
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
lemma Bank.triple_Root9 (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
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
variable {S X Y Z W D : Finset (Fin n)} {i j : Fin 2}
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
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W D : Finset (Fin n)} {i j : Fin 2}
lemma Bank.extend {α : Type} {s t : α → Fin n} (d : Bank c i D s t)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {x y} (src : s x ≠ s y) (dst : t x ≠ t y) :
    ∃ m, Whole G m ∧ Loc G D m ∧ Mark s t m x ∧ Mark s t m y := by
  obtain ⟨m,h,u,v⟩ :=
    Five.extend_two c i reg big (d.col x) (d.col y) (d.tip x) (d.tip y) src dst
  exact ⟨m,h,⟨fun z _ => h.adj z,fun z _ _ => h.rev z⟩,u,v⟩
def GridCase (c : G.Coloring (Fin 2)) : Prop :=
  ∃ i j r p q, Exterior c i j r p q ∧ Bank c i (exterior r p) q p ∧
    ∀ a b, a ≠ b → ∃ m, Whole G m ∧ Loc G (exterior r p) m ∧ Mark q p m a ∧ Mark q p m b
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
    have size := d.triple_Root9 reg nine hm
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
open Hexagon (Loc MapV Enough Good Whole Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {D : Finset (Fin n)} {i : Fin 2} {α : Type}
variable {s t : α → Fin n} {m b g r u : MapV n}
def Active (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) : Prop :=
  ∃ f, Whole G f ∧ ∀ x ∈ D, f x = m x
private lemma apartStep_Root9 (h : Trio G D m b g) (k : Trio G D m r u)
    {x y} (hx : x ∈ D) (hy : y ∈ D) (xy : G.Adj x y)
    (ne : m x ≠ y) (diff : b x ≠ r x) : b y ≠ r y := by
  intro eq
  rcases (h.all x hx _ xy).resolve_left ne with e|e
  · have byx : b y = x := by rw [← e]; exact h.r.rev _ hx (e.symm ▸ hy)
    rw [eq] at byx
    have ryx := k.r.rev _ hy (by rw [byx];exact hx)
    rw [byx] at ryx
    exact diff (e.trans ryx.symm)
  have ex := ((h.all x hx _ (k.r.adj x hx)).resolve_left (k.ab x hx)).resolve_left diff
  have rxy := ex.symm.trans e
  have ryx : r y = x := by rw [← rxy]; exact k.r.rev _ hx (rxy.symm ▸ hy)
  rw [← eq] at ryx
  have byx := h.r.rev _ hy (by rw [ryx];exact hx)
  rw [ryx] at byx
  exact diff (byx.trans rxy.symm)
theorem Bank.partner [Nonempty α] (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (good : Good G) (act : Active G D m) (h : Trio G D m b g) (k : Trio G D m r u)
    (same : ∀ a, Mark s t b a ↔ Mark s t r a) (x) (hx : x ∈ D) : b x = r x := by
  obtain ⟨f,hf,agree⟩ := act
  let T (v) := v ∈ D ∧ b v ≠ r v
  have step (v w) (adj : G.Adj v w) (ne : f v ≠ w) (tv : T v) : T w := by
    obtain ⟨hv,diff⟩ := tv
    rw [agree _ hv] at ne
    by_cases hw : w ∈ D
    · exact ⟨hw,apartStep_Root9 h k hv hw adj ne diff⟩
    obtain ⟨a,rfl,rfl⟩ := d.cover v hv w hw adj
    rcases (h.all _ hv _ adj).resolve_left ne with e|e
    · exact (diff (e.trans ((same a).mp e).symm)).elim
    have ex := ((h.all _ hv _ (k.r.adj _ hv)).resolve_left (k.ab _ hv)).resolve_left diff
    have rxy := ex.symm.trans e
    exact (diff (((same a).mpr rxy).trans rxy.symm)).elim
  have stable (v w) (adj : G.Adj v w) (ne : f v ≠ w) : T v ↔ T w :=
    ⟨step _ _ adj ne,step _ _ adj.symm (fun e => ne (by rw [← e,hf.rev]))⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  by_contra diff
  exact d.out a (((hf.constant reg good stable x (t a)).mp ⟨hx,diff⟩).1)
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {D : Finset (Fin n)} {i : Fin 2} {α : Type}
variable {s t : α → Fin n} {m b g r u : MapV n} {A B : α → Prop}
private def canon_Root9 (D : Finset (Fin n)) (b : MapV n) : MapV n :=
  fun x => if x ∈ D then b x else x
private lemma normalized_Root9 (h : Trio G D m b g) : Trio G D m (canon_Root9 D b) g := by
  refine ⟨h.l,⟨?_,?_⟩,h.s,?_,h.ag,?_,?_⟩
  · intro x hx; rw [canon_Root9,if_pos hx];exact h.r.adj _ hx
  · intro x hx hy
    rw [canon_Root9,if_pos hx] at hy
    simp only [canon_Root9,if_pos hx,if_pos hy]
    exact h.r.rev _ hx hy
  · intro x hx; rw [canon_Root9,if_pos hx];exact h.ab _ hx
  · intro x hx; rw [canon_Root9,if_pos hx];exact h.bg _ hx
  · intro x hx; rw [canon_Root9,if_pos hx];exact h.all _ hx
abbrev Splitters (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (s t : α → Fin n) (A B : α → Prop) :=
  {m : MapV n // Loc G D m ∧ (∀ x ∉ D, m x = x) ∧ Mark s t m = A ∧ Divides G D s t m B}
def Extends (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (s t : α → Fin n)
    (A : α → Prop) := ∀ m, Loc G D m → Mark s t m = A → Active G D m
lemma Bank.other (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (M : Splitters G D s t A B) :
    ∃ R : Splitters G D s t B A, ∃ g, Trio G D M.val R.val g := by
  obtain ⟨b,g,h,e,_⟩ := d.recolor reg M.property.1 M.property.2.2.2
  have tr := normalized_Root9 h
  have slots : Mark s t (canon_Root9 D b) = B := by
    funext a
    unfold Mark
    rw [canon_Root9,if_pos (d.mem a)]
    exact propext (e _)
  have div : Divides G D s t (canon_Root9 D b) A := by
    rw [← M.property.2.2.1]
    exact d.divides tr.next
  exact ⟨⟨_,tr.r,fun x hx => if_neg hx,slots,div⟩,g,tr⟩
lemma Bank.split_le [Nonempty α] (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (good : Good G) (ext : Extends G D s t B) :
    Fintype.card (Splitters G D s t A B) ≤ Fintype.card (Splitters G D s t B A) := by
  choose R g tr using fun M : Splitters G D s t A B => d.other reg M
  refine Fintype.card_le_of_injective R ?_
  intro m b eq
  have h := (tr m).next
  have k := (tr b).next
  rw [← eq] at k
  have act := ext _ (R m).property.1 (R m).property.2.2.1
  have same (a) : Mark s t m.val a ↔ Mark s t b.val a := by
    rw [m.property.2.2.1,b.property.2.2.1]
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ D
  · exact d.partner reg good act h k same x hx
  exact (m.property.2.1 _ hx).trans (b.property.2.1 _ hx).symm
theorem Bank.balance [Nonempty α] (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (good : Good G) (a : Extends G D s t A) (b : Extends G D s t B) :
    Nat.card (Splitters G D s t A B) = Nat.card (Splitters G D s t B A) :=
  by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; exact le_antisymm (d.split_le reg good b) (d.split_le reg good a)
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {m : MapV n} {A B : Cell → Prop} {f : Pole → Cell}
structure Assignment (A : Cell → Prop) (f : Pole → Cell) : Prop where
  inj : Function.Injective f
  line : ∀ a, ∃ t, f a = Octagon.line a t
  holes : ∀ z, A z ↔ ¬ ∃ a, f a = z
def Valid (A : Cell → Prop) := ∃ f, Assignment A f
lemma Exterior.points (_h : Exterior c i j r p q) (x) :
    x ∈ exterior r p ∨ (∃ a, x = r a) ∨ ∃ z, x = p z := by
  by_cases hx : x ∈ exterior r p
  · exact Or.inl hx
  rw [exterior,Finset.mem_compl,not_not,Finset.mem_union] at hx
  rcases hx with l|l
  · obtain ⟨a,_,eq⟩ := Finset.mem_image.mp l
    exact Or.inr (Or.inl ⟨a,eq.symm⟩)
  obtain ⟨z,_,eq⟩ := Finset.mem_image.mp l
  exact Or.inr (Or.inr ⟨z,eq.symm⟩)
lemma Exterior.place (h : Exterior c i j r p q) {α : Type}
    (m : Fin n → α) (u : Pole → α) (v : Cell → α) :
    ∃ g : Fin n → α, (∀ x ∈ exterior r p, g x = m x) ∧
      (∀ a, g (r a) = u a) ∧ (∀ z, g (p z) = v z) := by
  let g (x) := if e : ∃ a, r a = x then u e.choose else
    if w : ∃ z, p z = x then v w.choose else m x
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    simp [exterior] at hx
    unfold g
    rw [dif_neg (by simpa using hx.1),dif_neg (by simpa using hx.2)]
  · intro a
    have e : ∃ b, r b = r a := ⟨a,rfl⟩
    unfold g; rw [dif_pos e,h.ir e.choose_spec]
  · intro z
    have fail : ¬ ∃ a, r a = p z := by
      rintro ⟨a,e⟩
      exact h.ne ((h.cr a).symm.trans ((congrArg c e).trans (h.cp z)))
    have e : ∃ b, p b = p z := ⟨z,rfl⟩
    unfold g; rw [dif_neg fail,dif_pos e,h.ip e.choose_spec]
lemma Exterior.complete (h : Exterior c i j r p q)
    (d : Bank c i (exterior r p) q p) (u : Assignment A f)
    (hm : Loc G (exterior r p) m) (sel : Mark q p m = A) :
    ∃ g, Whole G g ∧ (∀ x ∈ exterior r p, g x = m x) ∧
      (∀ a, g (r a) = p (f a)) ∧ (∀ z, A z → g (p z) = q z) := by
  let v (z) := if e : ∃ a, f a = z then r e.choose else q z
  obtain ⟨g,out,pol,cell⟩ := h.place m (p ∘ f) v
  have paired (a) : g (p (f a)) = r a := by
    have e : ∃ b, f b = f a := ⟨a,rfl⟩
    rw [cell]; unfold v; rw [dif_pos e,u.inj e.choose_spec]
  have free (z) (e : A z) : g (p z) = q z := by
    rw [cell]; unfold v; rw [dif_neg ((u.holes z).mp e)]
  have touch (a) : G.Adj (r a) (p (f a)) := by
    obtain ⟨t,w⟩ := u.line a
    rw [w]
    rcases a with b|b
    · exact (h.inc b t).1
    exact (h.inc t b).2
  have info (x) : G.Adj x (g x) ∧ g (g x) = x := by
    rcases h.points x with l|⟨a,rfl⟩|⟨z,rfl⟩
    · rw [out x l]
      refine ⟨hm.adj _ l,?_⟩
      by_cases inside : m x ∈ exterior r p
      · rw [out _ inside,hm.rev _ l inside]
      obtain ⟨z,rfl,e⟩ := d.cover x l _ inside (hm.adj _ l)
      have az : A z := by rw [← sel]; exact e
      rw [e,free _ az]
    · rw [pol]
      exact ⟨touch _,paired _⟩
    · by_cases az : A z
      · rw [free _ az,out _ (d.mem z)]
        rw [← sel] at az
        exact ⟨h.tip _,az⟩
      obtain ⟨a,rfl⟩ := not_not.mp (mt (u.holes z).mpr az)
      rw [paired,pol]
      exact ⟨(touch _).symm,rfl⟩
  exact ⟨g,⟨fun x => (info x).1,fun x => (info x).2⟩,out,pol,free⟩
lemma Exterior.extendsAt (h : Exterior c i j r p q)
    (d : Bank c i (exterior r p) q p) (ok : Valid A) :
    Extends G (exterior r p) q p A := by
  intro m hm sel
  obtain ⟨g,hg,out,_⟩ := h.complete d ok.choose_spec hm sel
  exact ⟨g,hg,out⟩
theorem Exterior.balance (h : Exterior c i j r p q) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (good : Good G) (a : Valid A) (b : Valid B) :
    Nat.card (Splitters G (exterior r p) q p A B) =
    Nat.card (Splitters G (exterior r p) q p B A) :=
  by exact (h.bank reg).balance (A:=A) (B:=B) reg good (h.extendsAt (h.bank reg) a) (h.extendsAt (h.bank reg) b)
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole Trio ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {m : MapV n} {A B : Cell → Prop} {f : Pole → Cell}
def Allowed (A : Cell → Prop) (R : Cell → Cell → Prop) :=
  ∀ f, Assignment A f → ∀ (u : Pole → Prop) (v : Cell → Prop),
    (∀ a z, R a z → (v a ↔ v z)) →
    (∀ a t, f a ≠ line a t → (u a ↔ v (line a t))) →
    ∀ x y, v x ↔ v y
private lemma colors_Root9 {D : Finset (Fin n)} {s t : Cell → Fin n} {U : Cell → Prop} (hu : ∀ a z, Paired G D s t m a z → (U a ↔ U z)) :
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
theorem Exterior.allowed (h : Exterior c i j r p q) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (good : Good G) (hm : Loc G (exterior r p) m) (sel : Mark q p m = A) :
    Allowed A (Paired G (exterior r p) q p m) := by
  intro f w u v fixed interior x y
  have d := h.bank reg
  obtain ⟨g,hg,out,pol,free⟩ := h.complete d w hm sel
  obtain ⟨T,cl,tag⟩ := colors_Root9 fixed
  obtain ⟨M,mo,mr,mp⟩ := h.place T u v
  have rev (a b) (off : g a ≠ b) : g b ≠ a := fun e => off (by rw [← e,hg.rev])
  have cross (z) (ne : g (p z) ≠ q z) : M (p z) ↔ M (q z) := by
    rw [mp,mo _ (d.mem z)]
    exact (tag z (fun e => ne (free z (by rw [← sel];exact e)))).symm
  have stem (a t) (ne : g (r a) ≠ p (line a t)) : M (r a) ↔ M (p (line a t)) := by
    rw [mr,mp]
    exact interior a t (fun e => ne ((pol a).trans (congrArg p e)))
  have closed (a b) (adj : G.Adj a b) (ne : g a ≠ b) : M a ↔ M b := by
    rcases h.points a with ea|⟨a,rfl⟩|⟨z,rfl⟩
    · by_cases eb : b ∈ exterior r p
      · rw [mo _ ea,mo _ eb]
        exact cl _ ea _ eb adj (fun e => ne ((out _ ea).trans e))
      obtain ⟨z,rfl,rfl⟩ := d.cover _ ea _ eb adj
      exact (cross z (rev _ _ ne)).symm
    · obtain ⟨t,rfl⟩ := h.toGrid.branch reg adj
      exact stem _ t ne
    rcases h.all z b adj with rfl|rfl|rfl
    · exact cross z ne
    · exact (stem (.inl z.1) z.2 (rev _ _ ne)).symm
    · exact (stem (.inr z.2) z.1 (rev _ _ ne)).symm
  rw [← mp,← mp y]
  exact hg.constant reg good closed _ _
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {m : MapV n} {A B : Cell → Prop}
abbrev Relation9 := Cell → Cell → Prop
def Matches (A : Cell → Prop) (R : Relation9) :=
  (∀ a, ¬ A a → ∃! z, R a z) ∧
  ∀ a z, R a z → a ≠ z ∧ ¬ A a ∧ ¬ A z ∧ R z a
def Separates (A B : Cell → Prop) (R : Relation9) :=
  (∀ a, A a → ¬ B a) ∧ ∀ a z, R a z → (B a ↔ ¬ B z)
abbrev Fiber9 (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n)
    (A : Cell → Prop) (R : Relation9) :=
  {m : MapV n // Loc G (exterior r p) m ∧ (∀ x ∉ exterior r p, m x = x) ∧
    Mark q p m = A ∧ Paired G (exterior r p) q p m = R}
noncomputable def weight9 (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n)
    (A : Cell → Prop) (R : Relation9) := Nat.card (Fiber9 G r p q A R)
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {m : MapV n} {A : Cell → Prop}
abbrev cellOf (a : ℕ) : Cell := (⟨a / 3 % 3, Nat.mod_lt _ (by decide)⟩,⟨a % 3, Nat.mod_lt _ (by decide)⟩)
abbrev tri (u v z : Cell) : Cell → Prop := fun a => a=u ∨ a=v ∨ a=z
abbrev tripleOf (k : ℕ) := tri (cellOf (k/100)) (cellOf (k/10%10)) (cellOf (k%10))
abbrev Candidates (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n)
    (A : Cell → Prop) :=
  {m : MapV n // Loc G (exterior r p) m ∧ (∀ x ∉ exterior r p, m x = x) ∧ Mark q p m = A}
noncomputable def total (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n)
    (a : ℕ) := Nat.card (Candidates G r p q (tripleOf a))
structure Ground (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (r : Pole → Fin n) (p q : Cell → Fin n) : Prop extends Exterior c i j r p q where
  d : Bank c i (exterior r p) q p
  free : ∀ a b, a ≠ b → ∃ m, Whole G m ∧ Loc G (exterior r p) m ∧ Mark q p m a ∧ Mark q p m b
  reg : ∀ v, (G.neighborSet v).ncard = 3
  good : Good G
lemma Ground.active (h : Ground c i j r p q) (a : ℕ) :
    total G r p q a ≠ 0 ↔
      ∃ m, Loc G (exterior r p) m ∧ Mark q p m = tripleOf a := by
  rw [total,← Nat.pos_iff_ne_zero,Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨m,hm,_,e⟩,_⟩
    exact ⟨m,hm,e⟩
  rintro ⟨m,hm,e⟩
  refine ⟨?_,inferInstance⟩
  let D := exterior r p
  let k (x) := if x ∈ D then m x else x
  have on (x) (hx : x ∈ D) : k x = m x := if_pos hx
  refine ⟨k,⟨fun x hx => by rw [on _ hx];exact hm.adj _ hx,?_⟩,
    fun x hx => if_neg hx,?_⟩
  · intro x hx hy
    rw [on _ hx] at hy ⊢
    rw [on _ hy,hm.rev _ hx hy]
  · funext z
    rw [← e,Mark,Mark,on _ (h.d.mem z)]
lemma Ground.exactly (h : Ground c i j r p q) (hm : Loc G (exterior r p) m)
    {u v z : Cell} (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z)
    (a : Mark q p m u) (b : Mark q p m v) (d : Mark q p m z) :
    Mark q p m = tri u v z := by
  let S := Finset.univ.filter (Mark q p m)
  have size : S.card = 3 := h.d.triple_Root9 h.reg (by simp [Cell,Side]) hm
  have sub : ({u,v,z} : Finset Cell) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by rcases hw with rfl|rfl|rfl <;> assumption⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [size];simp [uv,uz,vz])
  funext w
  have mem := Finset.ext_iff.mp eq w
  simpa [S,tri] using propext mem.symm
lemma Ground.cover (h : Ground c i j r p q) (u v : Cell) (uv : u ≠ v) :
    ∃ z, z ≠ u ∧ z ≠ v ∧ ∃ m, Loc G (exterior r p) m ∧ Mark q p m = tri u v z := by
  obtain ⟨m,_,hm,a,b⟩ := h.free _ _ uv
  obtain ⟨z,d,zu,zv⟩ : ∃ z, Mark q p m z ∧ z ≠ u ∧ z ≠ v := by
    by_contra! no
    have sub : Finset.univ.filter (Mark q p m) ⊆ ({u,v} : Finset Cell) := by
      intro w hw
      rw [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (no _ (Finset.mem_filter.mp hw).2)
    have bound := Finset.card_le_card sub
    rw [Finset.card_pair uv] at bound
    have sz := h.d.triple_Root9 h.reg (by simp [Cell,Side]) hm
    unfold count at sz
    omega
  exact ⟨z,zu,zv,m,hm,h.exactly hm uv zu.symm zv.symm a b d⟩
lemma Ground.forbid (h : Ground c i j r p q)
    (u v x y : Cell) (uv : u ≠ v) (ux : u ≠ x) (uy : u ≠ y) (vx : v ≠ x) (vy : v ≠ y)
    (a b z : ℕ) (ea : tripleOf a = tri u v x) (eb : tripleOf b = tri u v y)
    (ez : tripleOf z = tri u x y) :
    total G r p q a = 0 → total G r p q b = 0 → total G r p q z = 0 := by
  intro za zb
  by_contra nz
  obtain ⟨g,hg,e⟩ := (h.active _).mp nz
  obtain ⟨m,_,hm,mu,mv⟩ := h.free _ _ uv
  obtain ⟨k,hk,ku,kv,choice⟩ := h.d.closure h.reg (by simp [Cell,Side]) hm hg mu mv
    (x:=x) (y:=y) (by rw [e,ez];exact fun _ p => p)
  rcases choice with kx|ky
  · exact (h.active _).mpr ⟨k,hk,(h.exactly hk uv ux vx ku kv kx).trans ea.symm⟩ za
  exact (h.active _).mpr ⟨k,hk,(h.exactly hk uv uy vy ku kv ky).trans eb.symm⟩ zb
end Octagon

namespace GridChain
structure Equations (w t : ℕ → ℕ) : Prop where
  row34152678 : w 34152678 = w 257013846
  row68152437 : w 68152437 = w 257013846
  row134072856 : w 134072856 = w 257013846
  row168023547 : w 168023547 = w 257013846
  row128053746 : w 128053746 = w 34152678
  row567081423 : w 567081423 = w 34152678
  row123074658 : w 123074658 = w 68152437
  row457021638 : w 457021638 = w 68152437
  row58123647 : w 58123647 = w 134072856
  row267031548 : w 267031548 = w 134072856
  row37124856 : w 37124856 = w 168023547
  row245081367 : w 245081367 = w 168023547
  row47152368 : w 47152368 = w 128053746
  row356081724 : w 356081724 = w 128053746
  row13274658 : w 13274658 = w 567081423
  row248061735 : w 248061735 = w 567081423
  row56172834 : w 56172834 = w 123074658
  row478031526 : w 478031526 = w 123074658
  row18253467 : w 18253467 = w 457021638
  row236041578 : w 236041578 = w 457021638
  row167042538 : w 167042538 = w 58123647
  row14235768 : w 14235768 = w 267031548
  row358071624 : w 358071624 = w 267031548
  row145062738 : w 145062738 = w 37124856
  row268041357 : w 268041357 = w 37124856
  row378051426 : w 378051426 = w 245081367
  row126034578 : w 126034578 = w 47152368
  row358012746 : w 358012746 = w 47152368
  row27134658 : w 27134658 = w 356081724
  row148032567 : w 148032567 = w 356081724
  row256071834 : w 256071834 = w 13274658
  row478051623 : w 478051623 = w 13274658
  row15263847 : w 15263847 = w 248061735
  row367041825 : w 367041825 = w 248061735
  row124083657 : w 124083657 = w 56172834
  row378041625 : w 378041625 = w 56172834
  row25183746 : w 25183746 = w 478031526
  row136082745 : w 136082745 = w 478031526
  row356071248 : w 356071248 = w 18253467
  row17243856 : w 17243856 = w 236041578
  row458061327 : w 458061327 = w 236041578
  row35182746 : w 35182746 = w 167042538
  row248013756 : w 248013756 = w 167042538
  row378061245 : w 378061245 = w 14235768
  row46152378 : w 46152378 = w 358071624
  row127053648 : w 127053648 = w 358071624
  row78132546 : w 78132546 = w 145062738
  row236014758 : w 236014758 = w 145062738
  row15273648 : w 15273648 = w 268041357
  row46172835 : w 46172835 = w 378051426
  row125073648 : w 125073648 = w 378051426
  row58132467 : w 58132467 = w 126034578
  row167052348 : w 167052348 = w 358012746
  row145082637 : w 145082637 = w 27134658
  row368041257 : w 368041257 = w 27134658
  row26153847 : w 26153847 = w 148032567
  row26183745 : w 26183745 = w 478051623
  row346081257 : w 346081257 = w 15263847
  row58162734 : w 58162734 = w 367041825
  row37182645 : w 37182645 = w 124083657
  row145072368 : w 145072368 = w 378041625
  row167082435 : w 167082435 = w 25183746
  row348061527 : w 348061527 = w 25183746
  row178052346 : w 178052346 = w 356071248
  row235041867 : w 235041867 = w 17243856
  row468031527 : w 468031527 = w 17243856
  row37142568 : w 37142568 = w 458061327
  row126053847 : w 126053847 = w 458061327
  row126043758 : w 126043758 = w 35182746
  row478021356 : w 478021356 = w 35182746
  row67182345 : w 67182345 = w 248013756
  row25134867 : w 25134867 = w 378061245
  row128073456 : w 128073456 = w 46152378
  row38142567 : w 38142567 = w 127053648
  row124053768 : w 124053768 = w 78132546
  row45162837 : w 45162837 = w 236014758
  row238061745 : w 238061745 = w 15273648
  row123084756 : w 123084756 = w 46172835
  row38162745 : w 38162745 = w 125073648
  row346071528 : w 346071528 = w 58132467
  row38124657 : w 38124657 = w 167052348
  row245061837 : w 245061837 = w 167052348
  row67132548 : w 67132548 = w 145082637
  row15283467 : w 15283467 = w 368041257
  row458071623 : w 458071623 = w 26153847
  row348012567 : w 348012567 = w 26183745
  row27143568 : w 27143568 = w 346081257
  row158042367 : w 158042367 = w 346081257
  row123064578 : w 123064578 = w 58162734
  row467021538 : w 467021538 = w 58162734
  row468021735 : w 468021735 = w 37182645
  row267013458 : w 267013458 = w 145072368
  row45123678 : w 45123678 = w 167082435
  row256031478 : w 256031478 = w 348061527
  row256013748 : w 256013748 = w 178052346
  row78123645 : w 78123645 = w 235041867
  row25163847 : w 25163847 = w 468031527
  row236071845 : w 236071845 = w 478021356
  row348051726 : w 348051726 = w 67182345
  row168032457 : w 168032457 = w 25134867
  row45172638 : w 45172638 = w 128073456
  row567012834 : w 567012834 = w 124053768
  row567031824 : w 567031824 = w 238061745
  row18234756 : w 18234756 = w 346071528
  row257031468 : w 257031468 = w 346071528
  row78142356 : w 78142356 = w 245061837
  row136024758 : w 136024758 = w 245061837
  row158023647 : w 158023647 = w 67132548
  row267051438 : w 267051438 = w 458071623
  row136052478 : w 136052478 = w 27143568
  row47182635 : w 47182635 = w 123064578
  row18243657 : w 18243657 = w 467021538
  row257081634 : w 257081634 = w 468021735
  row148023756 : w 148023756 = w 267013458
  row148072635 : w 148072635 = w 25163847
  row47123658 : w 47123658 = w 168032457
  row158023467 : w 158023467 = w 47123568
  row236014578 : w 236014578 = w 47123568
  row136024578 : w 136052478 + w 136082745 + w 136024578 = w 47152368 + w 47182635 + w 47123568
  row256013478 : w 256013748 + w 256031478 + w 256013478 = w 47123658 + w 47152368 + w 47123568
  row37124568 : w 37124856 + w 37142568 + w 37124568 = w 158023647 + w 158042367 + w 158023467
  row58123467 : w 58132467 + w 58162734 + w 58123467 = w 236041578 + w 236071845 + w 236014578
  row148023567 : w 148023756 + w 148032567 + w 148023567 = w 236014758 + w 236041578 + w 236014578
  row257013468 : w 257013846 + w 257031468 + w 257013468 = w 136024758 + w 136052478 + w 136024578
  row38124567 : w 38124657 + w 38162745 + w 38124567 = w 256013748 + w 256071834 + w 256013478
  row126034758 : w 126034758 = w 45172836
  row378061425 : w 378061425 = w 45172836
  row123064758 : w 123074658 + w 123084756 + w 123064758 = w 45162837 + w 45172638 + w 45172836
  row267031458 : w 267013458 + w 267031548 + w 267031458 = w 45123678 + w 45162837 + w 45172836
  row78142536 : w 78132546 + w 78142356 + w 78142536 = w 126043758 + w 126053847 + w 126034758
  row348061725 : w 348012567 + w 348061527 + w 348061725 = w 126034578 + w 126043758 + w 126034758
  row15283647 : w 15273648 + w 15283467 + w 15283647 = w 378041625 + w 378061245 + w 378061425
  row567031428 : w 567012834 + w 567031824 + w 567031428 = w 123064578 + w 123074658 + w 123064758
  row18253647 : w 18234756 + w 18243657 + w 18253647 = w 267031548 + w 267051438 + w 267031458
  total015 : t 15 = w 15263847 + w 15273648 + w 15283467 + w 15283647
  total018 : t 18 = w 18234756 + w 18243657 + w 18253467 + w 18253647
  total037 : t 37 = w 37124856 + w 37142568 + w 37182645 + w 37124568
  total038 : t 38 = w 38124657 + w 38142567 + w 38162745 + w 38124567
  total045 : t 45 = w 45123678 + w 45162837 + w 45172638 + w 45172836
  total047 : t 47 = w 47123658 + w 47152368 + w 47182635 + w 47123568
  total058 : t 58 = w 58123647 + w 58132467 + w 58162734 + w 58123467
  total078 : t 78 = w 78123645 + w 78132546 + w 78142356 + w 78142536
  total123 : t 123 = w 123064578 + w 123074658 + w 123084756 + w 123064758
  total136 : t 136 = w 136024758 + w 136052478 + w 136082745 + w 136024578
  total148 : t 148 = w 148023756 + w 148032567 + w 148072635 + w 148023567
  total257 : t 257 = w 257013846 + w 257031468 + w 257081634 + w 257013468
  total348 : t 348 = w 348012567 + w 348051726 + w 348061527 + w 348061725
  total567 : t 567 = w 567012834 + w 567031824 + w 567081423 + w 567031428
  p048 : w 48123567 + w 48123756 + w 48152367 + w 48172356 = w 136024758 + w 136052478 + w 136024578
  q048 : w 48152736 + w 48162537 + w 48162735 + w 48172536 = w 123064578 + w 123074658 + w 123064758
  total048 : t 48 = (w 48123567 + w 48123756 + w 48152367 + w 48172356) + (w 48152736 + w 48162537 + w 48162735 + w 48172536)
  p057 : w 57123468 + w 57123846 + w 57132468 + w 57132846 = w 148023756 + w 148032567 + w 148023567
  q057 : w 57142638 + w 57142836 + w 57182436 + w 57182634 = w 123064578 + w 123084756 + w 123064758
  total057 : t 57 = (w 57123468 + w 57123846 + w 57132468 + w 57132846) + (w 57142638 + w 57142836 + w 57182436 + w 57182634)
structure Covers (t : ℕ → ℕ) : Prop where
  cover03 : t 13 ≠ 0 ∨ t 23 ≠ 0 ∨ t 34 ≠ 0 ∨ t 35 ≠ 0 ∨ t 36 ≠ 0 ∨ t 37 ≠ 0 ∨ t 38 ≠ 0
  forbid03to078 : t 37 = 0 → t 38 = 0 → t 78 = 0
  forbid03to034 : t 37 = 0 → t 47 = 0 → t 34 = 0
  forbid03to048 : t 47 = 0 → t 78 = 0 → t 48 = 0
  forbid03to035 : t 38 = 0 → t 58 = 0 → t 35 = 0
  forbid03to057 : t 58 = 0 → t 78 = 0 → t 57 = 0
  forbid03to014 : t 48 = 0 → t 148 = 0 → t 14 = 0
  forbid03to025 : t 57 = 0 → t 257 = 0 → t 25 = 0
  forbid03to013 : t 14 = 0 → t 34 = 0 → t 13 = 0
  forbid03to023 : t 25 = 0 → t 35 = 0 → t 23 = 0
  forbid03to036 : t 13 = 0 → t 136 = 0 → t 36 = 0
  cover01 : t 12 ≠ 0 ∨ t 13 ≠ 0 ∨ t 14 ≠ 0 ∨ t 15 ≠ 0 ∨ t 16 ≠ 0 ∨ t 17 ≠ 0 ∨ t 18 ≠ 0
  forbid01to058 : t 15 = 0 → t 18 = 0 → t 58 = 0
  forbid01to014 : t 15 = 0 → t 45 = 0 → t 14 = 0
  forbid01to048 : t 45 = 0 → t 58 = 0 → t 48 = 0
  forbid01to017 : t 18 = 0 → t 78 = 0 → t 17 = 0
  forbid01to057 : t 58 = 0 → t 78 = 0 → t 57 = 0
  forbid01to157 : t 15 = 0 → t 17 = 0 → t 157 = 0
  forbid01to034 : t 48 = 0 → t 348 = 0 → t 34 = 0
  forbid01to056 : t 57 = 0 → t 567 = 0 → t 56 = 0
  forbid01to156 : t 157 = 0 → t 567 = 0 → t 156 = 0
  forbid01to016 : t 56 = 0 → t 156 = 0 → t 16 = 0
  forbid01to013 : t 14 = 0 → t 34 = 0 → t 13 = 0
  forbid01to012 : t 13 = 0 → t 123 = 0 → t 12 = 0
structure Data (w t : ℕ → ℕ) : Prop extends Equations w t, Covers t where
  cross : t 48 * t 57 ≤ t 58 * t 47 + t 78 * t 45
  budgetx : w 257013846 ≤ w 148023567 + w 136024578
  budgety : w 567031824 ≤ w 348061725 + w 123064758
private lemma triple_Root9 (a x : ℕ) : a+a+a+x = 3*a+x := by omega
private lemma diagonal_Root9 (a x y : ℕ) : a+a+x+(a+a+y) = 4*a+x+y := by omega
private lemma finalBound_Root9 (a x y : ℕ) (u : 0 < 3*a+x) (v : 0 < 3*a+y)
    (one : a ≤ x+x) (two : a ≤ y+y)
    (cross : (4*a+x+y)*(4*a+x+y) ≤ (3*a+x)*(3*a+x)+(3*a+y)*(3*a+y)) : False := by
  have bd : a*(x+y) + x*y ≤ a*a := by nlinarith
  have ge := Nat.mul_le_mul_left a (show a ≤ x+y by omega)
  have := Nat.mul_pos (show 0 < x by omega) (show 0 < y by omega)
  omega
set_option maxHeartbeats 1600000 in
theorem impossible {w t : ℕ → ℕ} (h : Data w t) : False := by
  have s257013846 : w 257013846 = w 257013846 := rfl
  have s34152678 : w 34152678 = w 257013846 := h.row34152678.trans s257013846
  have s68152437 : w 68152437 = w 257013846 := h.row68152437.trans s257013846
  have s134072856 : w 134072856 = w 257013846 := h.row134072856.trans s257013846
  have s168023547 : w 168023547 = w 257013846 := h.row168023547.trans s257013846
  have s128053746 : w 128053746 = w 257013846 := h.row128053746.trans s34152678
  have s567081423 : w 567081423 = w 257013846 := h.row567081423.trans s34152678
  have s123074658 : w 123074658 = w 257013846 := h.row123074658.trans s68152437
  have s457021638 : w 457021638 = w 257013846 := h.row457021638.trans s68152437
  have s58123647 : w 58123647 = w 257013846 := h.row58123647.trans s134072856
  have s267031548 : w 267031548 = w 257013846 := h.row267031548.trans s134072856
  have s37124856 : w 37124856 = w 257013846 := h.row37124856.trans s168023547
  have s245081367 : w 245081367 = w 257013846 := h.row245081367.trans s168023547
  have s47152368 : w 47152368 = w 257013846 := h.row47152368.trans s128053746
  have s356081724 : w 356081724 = w 257013846 := h.row356081724.trans s128053746
  have s13274658 : w 13274658 = w 257013846 := h.row13274658.trans s567081423
  have s248061735 : w 248061735 = w 257013846 := h.row248061735.trans s567081423
  have s56172834 : w 56172834 = w 257013846 := h.row56172834.trans s123074658
  have s478031526 : w 478031526 = w 257013846 := h.row478031526.trans s123074658
  have s18253467 : w 18253467 = w 257013846 := h.row18253467.trans s457021638
  have s236041578 : w 236041578 = w 257013846 := h.row236041578.trans s457021638
  have s167042538 : w 167042538 = w 257013846 := h.row167042538.trans s58123647
  have s14235768 : w 14235768 = w 257013846 := h.row14235768.trans s267031548
  have s358071624 : w 358071624 = w 257013846 := h.row358071624.trans s267031548
  have s145062738 : w 145062738 = w 257013846 := h.row145062738.trans s37124856
  have s268041357 : w 268041357 = w 257013846 := h.row268041357.trans s37124856
  have s378051426 : w 378051426 = w 257013846 := h.row378051426.trans s245081367
  have s126034578 : w 126034578 = w 257013846 := h.row126034578.trans s47152368
  have s358012746 : w 358012746 = w 257013846 := h.row358012746.trans s47152368
  have s27134658 : w 27134658 = w 257013846 := h.row27134658.trans s356081724
  have s148032567 : w 148032567 = w 257013846 := h.row148032567.trans s356081724
  have s256071834 : w 256071834 = w 257013846 := h.row256071834.trans s13274658
  have s478051623 : w 478051623 = w 257013846 := h.row478051623.trans s13274658
  have s15263847 : w 15263847 = w 257013846 := h.row15263847.trans s248061735
  have s367041825 : w 367041825 = w 257013846 := h.row367041825.trans s248061735
  have s124083657 : w 124083657 = w 257013846 := h.row124083657.trans s56172834
  have s378041625 : w 378041625 = w 257013846 := h.row378041625.trans s56172834
  have s25183746 : w 25183746 = w 257013846 := h.row25183746.trans s478031526
  have s136082745 : w 136082745 = w 257013846 := h.row136082745.trans s478031526
  have s356071248 : w 356071248 = w 257013846 := h.row356071248.trans s18253467
  have s17243856 : w 17243856 = w 257013846 := h.row17243856.trans s236041578
  have s458061327 : w 458061327 = w 257013846 := h.row458061327.trans s236041578
  have s35182746 : w 35182746 = w 257013846 := h.row35182746.trans s167042538
  have s248013756 : w 248013756 = w 257013846 := h.row248013756.trans s167042538
  have s378061245 : w 378061245 = w 257013846 := h.row378061245.trans s14235768
  have s46152378 : w 46152378 = w 257013846 := h.row46152378.trans s358071624
  have s127053648 : w 127053648 = w 257013846 := h.row127053648.trans s358071624
  have s78132546 : w 78132546 = w 257013846 := h.row78132546.trans s145062738
  have s236014758 : w 236014758 = w 257013846 := h.row236014758.trans s145062738
  have s15273648 : w 15273648 = w 257013846 := h.row15273648.trans s268041357
  have s46172835 : w 46172835 = w 257013846 := h.row46172835.trans s378051426
  have s125073648 : w 125073648 = w 257013846 := h.row125073648.trans s378051426
  have s58132467 : w 58132467 = w 257013846 := h.row58132467.trans s126034578
  have s167052348 : w 167052348 = w 257013846 := h.row167052348.trans s358012746
  have s145082637 : w 145082637 = w 257013846 := h.row145082637.trans s27134658
  have s368041257 : w 368041257 = w 257013846 := h.row368041257.trans s27134658
  have s26153847 : w 26153847 = w 257013846 := h.row26153847.trans s148032567
  have s26183745 : w 26183745 = w 257013846 := h.row26183745.trans s478051623
  have s346081257 : w 346081257 = w 257013846 := h.row346081257.trans s15263847
  have s58162734 : w 58162734 = w 257013846 := h.row58162734.trans s367041825
  have s37182645 : w 37182645 = w 257013846 := h.row37182645.trans s124083657
  have s145072368 : w 145072368 = w 257013846 := h.row145072368.trans s378041625
  have s167082435 : w 167082435 = w 257013846 := h.row167082435.trans s25183746
  have s348061527 : w 348061527 = w 257013846 := h.row348061527.trans s25183746
  have s178052346 : w 178052346 = w 257013846 := h.row178052346.trans s356071248
  have s235041867 : w 235041867 = w 257013846 := h.row235041867.trans s17243856
  have s468031527 : w 468031527 = w 257013846 := h.row468031527.trans s17243856
  have s37142568 : w 37142568 = w 257013846 := h.row37142568.trans s458061327
  have s126053847 : w 126053847 = w 257013846 := h.row126053847.trans s458061327
  have s126043758 : w 126043758 = w 257013846 := h.row126043758.trans s35182746
  have s478021356 : w 478021356 = w 257013846 := h.row478021356.trans s35182746
  have s67182345 : w 67182345 = w 257013846 := h.row67182345.trans s248013756
  have s25134867 : w 25134867 = w 257013846 := h.row25134867.trans s378061245
  have s128073456 : w 128073456 = w 257013846 := h.row128073456.trans s46152378
  have s38142567 : w 38142567 = w 257013846 := h.row38142567.trans s127053648
  have s124053768 : w 124053768 = w 257013846 := h.row124053768.trans s78132546
  have s45162837 : w 45162837 = w 257013846 := h.row45162837.trans s236014758
  have s238061745 : w 238061745 = w 257013846 := h.row238061745.trans s15273648
  have s123084756 : w 123084756 = w 257013846 := h.row123084756.trans s46172835
  have s38162745 : w 38162745 = w 257013846 := h.row38162745.trans s125073648
  have s346071528 : w 346071528 = w 257013846 := h.row346071528.trans s58132467
  have s38124657 : w 38124657 = w 257013846 := h.row38124657.trans s167052348
  have s245061837 : w 245061837 = w 257013846 := h.row245061837.trans s167052348
  have s67132548 : w 67132548 = w 257013846 := h.row67132548.trans s145082637
  have s15283467 : w 15283467 = w 257013846 := h.row15283467.trans s368041257
  have s458071623 : w 458071623 = w 257013846 := h.row458071623.trans s26153847
  have s348012567 : w 348012567 = w 257013846 := h.row348012567.trans s26183745
  have s27143568 : w 27143568 = w 257013846 := h.row27143568.trans s346081257
  have s158042367 : w 158042367 = w 257013846 := h.row158042367.trans s346081257
  have s123064578 : w 123064578 = w 257013846 := h.row123064578.trans s58162734
  have s467021538 : w 467021538 = w 257013846 := h.row467021538.trans s58162734
  have s468021735 : w 468021735 = w 257013846 := h.row468021735.trans s37182645
  have s267013458 : w 267013458 = w 257013846 := h.row267013458.trans s145072368
  have s45123678 : w 45123678 = w 257013846 := h.row45123678.trans s167082435
  have s256031478 : w 256031478 = w 257013846 := h.row256031478.trans s348061527
  have s256013748 : w 256013748 = w 257013846 := h.row256013748.trans s178052346
  have s78123645 : w 78123645 = w 257013846 := h.row78123645.trans s235041867
  have s25163847 : w 25163847 = w 257013846 := h.row25163847.trans s468031527
  have s236071845 : w 236071845 = w 257013846 := h.row236071845.trans s478021356
  have s348051726 : w 348051726 = w 257013846 := h.row348051726.trans s67182345
  have s168032457 : w 168032457 = w 257013846 := h.row168032457.trans s25134867
  have s45172638 : w 45172638 = w 257013846 := h.row45172638.trans s128073456
  have s567012834 : w 567012834 = w 257013846 := h.row567012834.trans s124053768
  have s567031824 : w 567031824 = w 257013846 := h.row567031824.trans s238061745
  have s18234756 : w 18234756 = w 257013846 := h.row18234756.trans s346071528
  have s257031468 : w 257031468 = w 257013846 := h.row257031468.trans s346071528
  have s78142356 : w 78142356 = w 257013846 := h.row78142356.trans s245061837
  have s136024758 : w 136024758 = w 257013846 := h.row136024758.trans s245061837
  have s158023647 : w 158023647 = w 257013846 := h.row158023647.trans s67132548
  have s267051438 : w 267051438 = w 257013846 := h.row267051438.trans s458071623
  have s136052478 : w 136052478 = w 257013846 := h.row136052478.trans s27143568
  have s47182635 : w 47182635 = w 257013846 := h.row47182635.trans s123064578
  have s18243657 : w 18243657 = w 257013846 := h.row18243657.trans s467021538
  have s257081634 : w 257081634 = w 257013846 := h.row257081634.trans s468021735
  have s148023756 : w 148023756 = w 257013846 := h.row148023756.trans s267013458
  have s148072635 : w 148072635 = w 257013846 := h.row148072635.trans s25163847
  have s47123658 : w 47123658 = w 257013846 := h.row47123658.trans s168032457
  have s47123568 : w 47123568 = w 47123568 := rfl
  have s158023467 : w 158023467 = w 47123568 := h.row158023467.trans s47123568
  have s236014578 : w 236014578 = w 47123568 := h.row236014578.trans s47123568
  have s136024578 : w 136024578 = w 47123568 := by
    have e := h.row136024578
    rw [s136052478, s136082745, s47152368, s47182635] at e
    exact (Nat.add_left_cancel e).trans s47123568
  have s256013478 : w 256013478 = w 47123568 := by
    have e := h.row256013478
    rw [s256013748, s256031478, s47123658, s47152368] at e
    exact (Nat.add_left_cancel e).trans s47123568
  have s37124568 : w 37124568 = w 47123568 := by
    have e := h.row37124568
    rw [s37124856, s37142568, s158023647, s158042367] at e
    exact (Nat.add_left_cancel e).trans s158023467
  have s58123467 : w 58123467 = w 47123568 := by
    have e := h.row58123467
    rw [s58132467, s58162734, s236041578, s236071845] at e
    exact (Nat.add_left_cancel e).trans s236014578
  have s148023567 : w 148023567 = w 47123568 := by
    have e := h.row148023567
    rw [s148023756, s148032567, s236014758, s236041578] at e
    exact (Nat.add_left_cancel e).trans s236014578
  have s257013468 : w 257013468 = w 47123568 := by
    have e := h.row257013468
    rw [s257031468, s136024758, s136052478] at e
    exact (Nat.add_left_cancel e).trans s136024578
  have s38124567 : w 38124567 = w 47123568 := by
    have e := h.row38124567
    rw [s38124657, s38162745, s256013748, s256071834] at e
    exact (Nat.add_left_cancel e).trans s256013478
  have s45172836 : w 45172836 = w 45172836 := rfl
  have s126034758 : w 126034758 = w 45172836 := h.row126034758.trans s45172836
  have s378061425 : w 378061425 = w 45172836 := h.row378061425.trans s45172836
  have s123064758 : w 123064758 = w 45172836 := by
    have e := h.row123064758
    rw [s123074658, s123084756, s45162837, s45172638] at e
    exact (Nat.add_left_cancel e).trans s45172836
  have s267031458 : w 267031458 = w 45172836 := by
    have e := h.row267031458
    rw [s267013458, s267031548, s45123678, s45162837] at e
    exact (Nat.add_left_cancel e).trans s45172836
  have s78142536 : w 78142536 = w 45172836 := by
    have e := h.row78142536
    rw [s78132546, s78142356, s126043758, s126053847] at e
    exact (Nat.add_left_cancel e).trans s126034758
  have s348061725 : w 348061725 = w 45172836 := by
    have e := h.row348061725
    rw [s348012567, s348061527, s126034578, s126043758] at e
    exact (Nat.add_left_cancel e).trans s126034758
  have s15283647 : w 15283647 = w 45172836 := by
    have e := h.row15283647
    rw [s15273648, s15283467, s378041625, s378061245] at e
    exact (Nat.add_left_cancel e).trans s378061425
  have s567031428 : w 567031428 = w 45172836 := by
    have e := h.row567031428
    rw [s567012834, s567031824, s123064578, s123074658] at e
    exact (Nat.add_left_cancel e).trans s123064758
  have s18253647 : w 18253647 = w 45172836 := by
    have e := h.row18253647
    rw [s18234756, s18243657, s267031548, s267051438] at e
    exact (Nat.add_left_cancel e).trans s267031458
  have total015 : t 15 = 3 * w 257013846 + w 45172836 := by
    rw [h.total015, s15263847, s15273648, s15283467, s15283647]
    exact triple_Root9 _ _
  have total018 : t 18 = 3 * w 257013846 + w 45172836 := by
    rw [h.total018, s18234756, s18243657, s18253467, s18253647]
    exact triple_Root9 _ _
  have total037 : t 37 = 3 * w 257013846 + w 47123568 := by
    rw [h.total037, s37124856, s37142568, s37182645, s37124568]
    exact triple_Root9 _ _
  have total038 : t 38 = 3 * w 257013846 + w 47123568 := by
    rw [h.total038, s38124657, s38142567, s38162745, s38124567]
    exact triple_Root9 _ _
  have total045 : t 45 = 3 * w 257013846 + w 45172836 := by
    rw [h.total045, s45123678, s45162837, s45172638]
    exact triple_Root9 _ _
  have total047 : t 47 = 3 * w 257013846 + w 47123568 := by
    rw [h.total047, s47123658, s47152368, s47182635]
    exact triple_Root9 _ _
  have total058 : t 58 = 3 * w 257013846 + w 47123568 := by
    rw [h.total058, s58123647, s58132467, s58162734, s58123467]
    exact triple_Root9 _ _
  have total078 : t 78 = 3 * w 257013846 + w 45172836 := by
    rw [h.total078, s78123645, s78132546, s78142356, s78142536]
    exact triple_Root9 _ _
  have total123 : t 123 = 3 * w 257013846 + w 45172836 := by
    rw [h.total123, s123064578, s123074658, s123084756, s123064758]
    exact triple_Root9 _ _
  have total136 : t 136 = 3 * w 257013846 + w 47123568 := by
    rw [h.total136, s136024758, s136052478, s136082745, s136024578]
    exact triple_Root9 _ _
  have total148 : t 148 = 3 * w 257013846 + w 47123568 := by
    rw [h.total148, s148023756, s148032567, s148072635, s148023567]
    exact triple_Root9 _ _
  have total257 : t 257 = 3 * w 257013846 + w 47123568 := by
    rw [h.total257, s257031468, s257081634, s257013468]
    exact triple_Root9 _ _
  have total348 : t 348 = 3 * w 257013846 + w 45172836 := by
    rw [h.total348, s348012567, s348051726, s348061527, s348061725]
    exact triple_Root9 _ _
  have total567 : t 567 = 3 * w 257013846 + w 45172836 := by
    rw [h.total567, s567012834, s567031824, s567081423, s567031428]
    exact triple_Root9 _ _
  have total048 : t 48 = 4 * w 257013846 + w 47123568 + w 45172836 := by
    rw [h.total048, h.p048, h.q048]
    rw [s136024578, s136024758, s136052478, s123064578, s123064758, s123074658]
    exact diagonal_Root9 _ _ _
  have total057 : t 57 = 4 * w 257013846 + w 47123568 + w 45172836 := by
    rw [h.total057, h.p057, h.q057]
    rw [s148023567, s148023756, s148032567, s123064578, s123064758, s123084756]
    exact diagonal_Root9 _ _ _
  have pos03 : 0 < 3 * w 257013846 + w 47123568 := by
    apply Nat.pos_of_ne_zero
    intro eq
    have z037 := total037.trans eq
    have z038 := total038.trans eq
    have z047 := total047.trans eq
    have z058 := total058.trans eq
    have z136 := total136.trans eq
    have z148 := total148.trans eq
    have z257 := total257.trans eq
    have z078 := h.forbid03to078 z037 z038
    have z034 := h.forbid03to034 z037 z047
    have z048 := h.forbid03to048 z047 z078
    have z035 := h.forbid03to035 z038 z058
    have z057 := h.forbid03to057 z058 z078
    have z014 := h.forbid03to014 z048 z148
    have z025 := h.forbid03to025 z057 z257
    have z013 := h.forbid03to013 z014 z034
    have z023 := h.forbid03to023 z025 z035
    have z036 := h.forbid03to036 z013 z136
    have bad := h.cover03
    simp only [z013, z023, z034, z035, z036, z037, z038, ne_eq, not_true_eq_false, or_self] at bad
  have pos01 : 0 < 3 * w 257013846 + w 45172836 := by
    apply Nat.pos_of_ne_zero
    intro eq
    have z015 := total015.trans eq
    have z018 := total018.trans eq
    have z045 := total045.trans eq
    have z078 := total078.trans eq
    have z123 := total123.trans eq
    have z348 := total348.trans eq
    have z567 := total567.trans eq
    have z058 := h.forbid01to058 z015 z018
    have z014 := h.forbid01to014 z015 z045
    have z048 := h.forbid01to048 z045 z058
    have z017 := h.forbid01to017 z018 z078
    have z057 := h.forbid01to057 z058 z078
    have z157 := h.forbid01to157 z015 z017
    have z034 := h.forbid01to034 z048 z348
    have z056 := h.forbid01to056 z057 z567
    have z156 := h.forbid01to156 z157 z567
    have z016 := h.forbid01to016 z056 z156
    have z013 := h.forbid01to013 z014 z034
    have z012 := h.forbid01to012 z013 z123
    have bad := h.cover01
    simp only [z012, z013, z014, z015, z016, z017, z018, ne_eq, not_true_eq_false, or_self] at bad
  have limx := h.budgetx
  rw [s148023567, s136024578] at limx
  have limy := h.budgety
  rw [s567031824, s348061725, s123064758] at limy
  have cross := h.cross
  rw [total048,total057,total058,total047,total078,total045] at cross
  exact finalBound_Root9 _ _ _ pos03 pos01 limx limy cross
end GridChain

namespace Octagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
private lemma transport_Root9 {a : ℕ} (u v z : Cell)
    (e : ∀ w, tripleOf a w ↔ tri u v z w) : tripleOf a = tri u v z :=
  funext fun w => propext (e w)
set_option maxHeartbeats 1600000 in
theorem Ground.covers (h : Ground c i j r p q) : GridChain.Covers (total G r p q) := by
  constructor
  · obtain ⟨z,a,b,m,hm,sel⟩ := h.cover (cellOf 0) (cellOf 3) (by decide)
    have pick := (by decide +kernel : ∀ z : Cell, z ≠ cellOf 0 → z ≠ cellOf 3 →
      z = cellOf 1 ∨ z = cellOf 2 ∨ z = cellOf 4 ∨ z = cellOf 5 ∨ z = cellOf 6 ∨ z = cellOf 7 ∨ z = cellOf 8) z a b
    rcases pick with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left; exact (h.active 13).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; left; exact (h.active 23).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; left; exact (h.active 34).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; left; exact (h.active 35).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; right; left; exact (h.active 36).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; right; right; left; exact (h.active 37).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; right; right; right; exact (h.active 38).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
  · exact h.forbid (cellOf 0) (cellOf 3) (cellOf 7) (cellOf 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      37 38 78
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 7) (cellOf 3) (cellOf 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      37 47 34
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 7) (cellOf 4) (cellOf 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      47 78 48
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 8) (cellOf 3) (cellOf 5) (by decide) (by decide) (by decide) (by decide) (by decide)
      38 58 35
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 8) (cellOf 5) (cellOf 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      58 78 57
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 4) (cellOf 8) (cellOf 0) (cellOf 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      48 148 14
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 5) (cellOf 7) (cellOf 0) (cellOf 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      57 257 25
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 4) (cellOf 1) (cellOf 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      14 34 13
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 5) (cellOf 2) (cellOf 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      25 35 23
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 3) (cellOf 1) (cellOf 0) (cellOf 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      13 136 36
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · obtain ⟨z,a,b,m,hm,sel⟩ := h.cover (cellOf 0) (cellOf 1) (by decide)
    have pick := (by decide +kernel : ∀ z : Cell, z ≠ cellOf 0 → z ≠ cellOf 1 →
      z = cellOf 2 ∨ z = cellOf 3 ∨ z = cellOf 4 ∨ z = cellOf 5 ∨ z = cellOf 6 ∨ z = cellOf 7 ∨ z = cellOf 8) z a b
    rcases pick with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left; exact (h.active 12).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; left; exact (h.active 13).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; left; exact (h.active 14).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; left; exact (h.active 15).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; right; left; exact (h.active 16).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; right; right; left; exact (h.active 17).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
    · right; right; right; right; right; right; exact (h.active 18).mpr ⟨m,hm,sel.trans (transport_Root9 _ _ _ (by decide +kernel)).symm⟩
  · exact h.forbid (cellOf 0) (cellOf 1) (cellOf 5) (cellOf 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      15 18 58
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 5) (cellOf 1) (cellOf 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      15 45 14
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 5) (cellOf 4) (cellOf 8) (by decide) (by decide) (by decide) (by decide) (by decide)
      45 58 48
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 8) (cellOf 1) (cellOf 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      18 78 17
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 8) (cellOf 5) (cellOf 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      58 78 57
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 1) (cellOf 0) (cellOf 5) (cellOf 7) (by decide) (by decide) (by decide) (by decide) (by decide)
      15 17 157
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 4) (cellOf 8) (cellOf 0) (cellOf 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      48 348 34
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 5) (cellOf 7) (cellOf 0) (cellOf 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      57 567 56
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 5) (cellOf 7) (cellOf 1) (cellOf 6) (by decide) (by decide) (by decide) (by decide) (by decide)
      157 567 156
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 6) (cellOf 5) (cellOf 0) (cellOf 1) (by decide) (by decide) (by decide) (by decide) (by decide)
      56 156 16
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 0) (cellOf 4) (cellOf 1) (cellOf 3) (by decide) (by decide) (by decide) (by decide) (by decide)
      14 34 13
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
  · exact h.forbid (cellOf 1) (cellOf 3) (cellOf 0) (cellOf 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      13 123 12
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
      (transport_Root9 _ _ _ (by decide +kernel))
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole Trio Shut)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {m b : MapV n} {D : Finset (Fin n)} {a : Fin n}
def BlockAt (D : Finset (Fin n)) (m b : MapV n) (a x : Fin n) :=
  ∀ T, Shut D m T → Shut D b T → (T a ↔ T x)
lemma stay : Shut D m (BlockAt D m b a) ∧ Shut D b (BlockAt D m b a) := by
  constructor
  · intro x hx mem
    exact ⟨fun h T l r => (h T l r).trans (l x hx mem),
      fun h T l r => (h T l r).trans (l x hx mem).symm⟩
  · intro x hx mem
    exact ⟨fun h T l r => (h T l r).trans (r x hx mem),
      fun h T l r => (h T l r).trans (r x hx mem).symm⟩
noncomputable def toggle (D : Finset (Fin n)) (a : Fin n) (m b : MapV n) :=
  fun x => if BlockAt D m b a x then b x else m x
lemma swapBlock (x) : BlockAt D b m a x ↔ BlockAt D m b a x :=
  ⟨fun h T l r => h T r l,fun h T l r => h T r l⟩
lemma toggleLoc (hm : Loc G D m) (hb : Loc G D b) (a) : Loc G D (toggle D a m b) := by
  obtain ⟨l,r⟩ := stay (D:=D) (m:=m) (b:=b) (a:=a)
  constructor
  · intro x hx
    unfold toggle;split
    · exact hb.adj _ hx
    exact hm.adj _ hx
  intro x hx hy
  unfold toggle at *
  by_cases h : BlockAt D m b a x
  · rw [if_pos h] at hy ⊢
    rw [if_pos ((r _ hx hy).mp h),hb.rev _ hx hy]
  rw [if_neg h] at hy ⊢
  rw [if_neg (mt (l _ hx hy).mpr h),hm.rev _ hx hy]
lemma toggleShut {T : Fin n → Prop} :
    (Shut D (toggle D a m b) T ∧ Shut D (toggle D a b m) T) ↔
      (Shut D m T ∧ Shut D b T) := by
  constructor
  · rintro ⟨u,v⟩
    constructor
    · intro x hx mem
      by_cases h : BlockAt D m b a x
      · rw [← show toggle D a b m x = m x from if_pos ((swapBlock x).mpr h)] at mem ⊢
        exact v _ hx mem
      rw [← show toggle D a m b x = m x from if_neg h] at mem ⊢
      exact u _ hx mem
    · intro x hx mem
      by_cases h : BlockAt D m b a x
      · rw [← show toggle D a m b x = b x from if_pos h] at mem ⊢
        exact u _ hx mem
      rw [← show toggle D a b m x = b x from if_neg (mt (swapBlock x).mp h)] at mem ⊢
      exact v _ hx mem
  · rintro ⟨u,v⟩
    constructor
    · intro x hx mem
      unfold toggle at *
      split at mem <;> rename_i hm
      · rw [if_pos hm];exact v _ hx mem
      rw [if_neg hm];exact u _ hx mem
    · intro x hx mem
      unfold toggle at *
      split at mem <;> rename_i hm
      · rw [if_pos hm];exact u _ hx mem
      rw [if_neg hm];exact v _ hx mem
lemma twice (D : Finset (Fin n)) (a) (m b : MapV n) :
    toggle D a (toggle D a m b) (toggle D a b m) = m := by
  funext x
  have eq : BlockAt D (toggle D a m b) (toggle D a b m) a x ↔ BlockAt D m b a x := by
    constructor
    · intro h T u v
      exact h T (toggleShut.mpr ⟨u,v⟩).1 (toggleShut.mpr ⟨u,v⟩).2
    intro h T u v
    exact h T (toggleShut.mp ⟨u,v⟩).1 (toggleShut.mp ⟨u,v⟩).2
  rw [show toggle D a (toggle D a m b) (toggle D a b m) x =
    (if BlockAt D (toggle D a m b) (toggle D a b m) a x then toggle D a b m x else toggle D a m b x)
    from rfl,eq]
  split <;> rename_i h
  · exact if_pos ((swapBlock x).mpr h)
  exact if_neg h
end Octagon

namespace Octagon
open SimpleGraph Classical Finset
open Hexagon (Loc MapV Trio Shut)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)} {m b : MapV n}
variable {c : G.Coloring (Fin 2)} {i : Fin 2} {s t : Cell → Fin n}
lemma Bank.toggleMarks (d : Bank c i D s t) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (hm : Loc G D m) (hb : Loc G D b) {a} (ma : Mark s t m a) (ba : ¬ Mark s t b a) :
    ∃ z, Mark s t b z ∧ ¬ Mark s t m z ∧
      (∀ w, Mark s t (toggle D (s a) m b) w ↔ w = z ∨ (w ≠ a ∧ Mark s t m w)) ∧
      (∀ w, Mark s t (toggle D (s a) b m) w ↔ w = a ∨ (w ≠ z ∧ Mark s t b w)) := by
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
  have start : BlockAt D m b (s a) (s a) := fun _ _ _ => Iff.rfl
  have sub (x) (l : BlockAt D m b (s a) x) : T x :=
    (l T (shut r f) (shut f r)).mp ((ft ma).mpr rfl)
  have old {w} (mw : Mark s t m w) : BlockAt D m b (s a) (s w) ↔ w = a :=
    ⟨fun g => (ft mw).mp (sub _ g),fun e => e.symm ▸ start⟩
  have finish : BlockAt D m b (s a) (s z) := by
    by_contra miss
    let l := toggle D (s a) m b
    have incl : univ.filter (Mark s t l) ⊆ (univ.filter (Mark s t m)).erase a := by
      intro w hw
      have dw := (mem_filter.mp hw).2
      unfold Mark l toggle at dw
      split at dw <;> rename_i inside
      · exact (miss (((lt dw).mp (sub _ inside)) ▸ inside)).elim
      exact mem_erase.mpr ⟨mt (old dw).mpr inside,mem_filter.mpr ⟨mem_univ _,dw⟩⟩
    have nine : Fintype.card Cell = 9 := by simp [Cell,Side]
    have x := d.triple_Root9 reg nine (toggleLoc hm hb (s a))
    have y := d.triple_Root9 reg nine hm
    have bound := card_le_card incl
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,ma⟩)] at bound
    change count s t l ≤ count s t m - 1 at bound
    change count s t l = 3 at x
    omega
  have new {w} (bw : Mark s t b w) : BlockAt D m b (s a) (s w) ↔ w = z :=
    ⟨fun g => (lt bw).mp (sub _ g),fun e => e.symm ▸ finish⟩
  refine ⟨z,bz,mz,?_,?_⟩
  · intro w
    unfold Mark toggle
    split <;> rename_i l
    · exact ⟨fun e => .inl ((new e).mp l),fun e => e.elim (fun h => h.symm ▸ bz)
        (fun h => (h.1 ((old h.2).mp l)).elim)⟩
    exact ⟨fun e => .inr ⟨mt (old e).mpr l,e⟩,fun e =>
      (e.resolve_left (mt (fun h => show BlockAt D m b (s a) (s w) from h.symm ▸ finish) l)).2⟩
  · intro w
    unfold Mark toggle
    rw [swapBlock]
    split <;> rename_i l
    · exact ⟨fun e => .inl ((old e).mp l),fun e => e.elim (fun h => h.symm ▸ ma)
        (fun h => (h.1 ((new h.2).mp l)).elim)⟩
    exact ⟨fun e => .inr ⟨mt (new e).mpr l,e⟩,fun e =>
      (e.resolve_left (mt (fun h => show BlockAt D m b (s a) (s w) from h.symm ▸ start) l)).2⟩
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
abbrev Bag (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n) (k : ℕ) :=
  Candidates G r p q (tripleOf k)
private lemma pickSwap_Root9 (h : Ground c i j r p q)
    (m : Bag G r p q 48) (b : Bag G r p q 57)
    (a := q (cellOf 4)) (e : a = q (cellOf 4) := by rfl) :
    (∃ (l : Bag G r p q 58), ∃ k : Bag G r p q 47,
      toggle (exterior r p) a l.val k.val = m.val ∧ toggle (exterior r p) a k.val l.val = b.val) ∨
    (∃ (l : Bag G r p q 78), ∃ k : Bag G r p q 45,
      toggle (exterior r p) a l.val k.val = m.val ∧ toggle (exterior r p) a k.val l.val = b.val) := by
  subst a
  obtain ⟨m,hm,om,sm⟩ := m
  obtain ⟨b,hb,ob,sb⟩ := b
  have ma : Mark q p m (cellOf 4) := by rw [sm]; decide
  have ba : ¬ Mark q p b (cellOf 4) := by rw [sb]; decide
  obtain ⟨z,bz,mz,l,k⟩ := h.d.toggleMarks h.reg hm hb ma ba
  rw [sb] at bz
  rw [sm] at mz
  have sel := (by decide +kernel : ∀ z, tripleOf 57 z → ¬ tripleOf 48 z →
    z = cellOf 5 ∨ z = cellOf 7) z bz mz
  have ml := toggleLoc hm hb (q (cellOf 4))
  have bl := toggleLoc hb hm (q (cellOf 4))
  have ol (x) (hx : x ∉ exterior r p) :
      toggle (exterior r p) (q (cellOf 4)) m b x = x := by simp [toggle,om x hx,ob x hx]
  have ok (x) (hx : x ∉ exterior r p) :
      toggle (exterior r p) (q (cellOf 4)) b m x = x := by simp [toggle,om x hx,ob x hx]
  simp only [sm] at l
  simp only [sb] at k
  rcases sel with rfl|rfl
  · left
    refine ⟨⟨_,ml,ol,?_⟩,⟨_,bl,ok,?_⟩,twice _ _ _ _,twice _ _ _ _⟩
    · funext w; apply propext; apply (l w).trans; revert w; decide +kernel
    · funext w; apply propext; apply (k w).trans; revert w; decide +kernel
  right
  refine ⟨⟨_,ml,ol,?_⟩,⟨_,bl,ok,?_⟩,twice _ _ _ _,twice _ _ _ _⟩
  · funext w; apply propext; apply (l w).trans; revert w; decide +kernel
  · funext w; apply propext; apply (k w).trans; revert w; decide +kernel
theorem Ground.cross (h : Ground c i j r p q) :
    total G r p q 48 * total G r p q 57 ≤
      total G r p q 58 * total G r p q 47 + total G r p q 78 * total G r p q 45 := by
  let C := Bag G r p q
  let I := C 48 × C 57
  let O := (C 58 × C 47) ⊕ (C 78 × C 45)
  let recover := fun m b : MapV n =>
    (toggle (exterior r p) (q (cellOf 4)) m b,toggle (exterior r p) (q (cellOf 4)) b m)
  let back : O → MapV n × MapV n := Sum.elim (fun x => recover x.1.val x.2.val)
    (fun x => recover x.1.val x.2.val)
  have pick (x : I) : ∃ w : O, back w = (x.1.val,x.2.val) := by
    rcases pickSwap_Root9 h x.1 x.2 with ⟨l,k,a,b⟩|⟨l,k,a,b⟩
    · exact ⟨.inl (l,k),Prod.ext a b⟩
    exact ⟨.inr (l,k),Prod.ext a b⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro x y e
    have eq := (hf x).symm.trans ((congrArg back e).trans (hf y))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (Subtype.ext (congrArg Prod.snd eq))
  have le : Nat.card I ≤ Nat.card O := Nat.card_le_card_of_injective f inj
  unfold I O at le
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_prod] at le
  exact le
end Octagon

namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Enough Good Whole Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
def edgeOf (a : ℕ) (u v : Cell) :=
  (u = cellOf (a/10%10) ∧ v = cellOf (a%10)) ∨
  (v = cellOf (a/10%10) ∧ u = cellOf (a%10))
def relationOf (a : ℕ) : Relation9 :=
  fun u v => edgeOf (a/10000) u v ∨ edgeOf (a/100) u v ∨ edgeOf a u v
noncomputable def stateCount (G : SimpleGraph (Fin n)) (r : Pole → Fin n)
    (p q : Cell → Fin n) (a : ℕ) :=
  weight9 G r p q (tripleOf (a/1000000)) (relationOf a)
def Budgets (w : ℕ → ℕ) :=
  w 257013846 ≤ w 148023567 + w 136024578 ∧
  w 567031824 ≤ w 348061725 + w 123064758
theorem Ground.impossible (h : Ground c i j r p q)
    (equations : GridChain.Equations (stateCount G r p q) (total G r p q))
    (bounds : Budgets (stateCount G r p q)) : False :=
  GridChain.impossible ⟨equations,h.covers,h.cross,bounds.1,bounds.2⟩
def Grids (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → (Pole → Fin n) →
    (Cell → Fin n) → (Cell → Fin n) → Prop) : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
    {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}, Ground c i j r p q → P G r p q
def TableGoal := Grids fun G r p q => GridChain.Equations (stateCount G r p q) (total G r p q)
def SignGoal := Grids fun G r p q => Budgets (stateCount G r p q)
theorem no_grid (table : TableGoal) (sign : SignGoal)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (good : Good G) (grid : GridCase c) : False := by
  obtain ⟨i,j,r,p,q,h,d,free⟩ := grid
  have g : Ground c i j r p q := ⟨h,d,free,reg,good⟩
  exact g.impossible (table g) (sign g)
end Octagon

-- FullGrid
namespace Octagon
open Classical
variable {A : Cell → Prop} {R : Relation9} {a b c d e f g : Cell}
def Env6 (A : Cell → Prop) (a b c d e f : Cell) :=
  ∀ x, ¬ A x ↔ x=a ∨ x=b ∨ x=c ∨ x=d ∨ x=e ∨ x=f
def Perm6 (R : Relation9) (a b c d e f : Cell) :=
  R a b ∧ R c d ∧ R e f
def Parts (R : Relation9) (s : List Cell) :=
  ∀ x ∈ s, ∃ y ∈ s, R x y
lemma Matches.less (h : Matches A R) {s t : List Cell} (parts : Parts R s)
    (ab : R a b) (na : a ∉ t) (nb : b ∉ t)
    (sub : ∀ x, x ∈ s ↔ x = a ∨ x = b ∨ x ∈ t) : Parts R t := by
  intro x hx
  obtain ⟨y,hy,e⟩ := parts _ ((sub _).mpr (.inr (.inr hx)))
  refine ⟨y,?_,e⟩
  rcases (sub y).mp hy with rfl|rfl|ok
  · have eq := (h.1 _ (h.2 _ _ e).2.2.1).unique (h.2 _ _ e).2.2.2 ab
    exact (nb (eq ▸ hx)).elim
  · have eq := (h.1 _ (h.2 _ _ e).2.2.1).unique (h.2 _ _ e).2.2.2 (h.2 _ _ ab).2.2.2
    exact (na (eq ▸ hx)).elim
  exact ok
lemma Matches.lastPair (h : Matches A R) (parts : Parts R [a,b]) : R a b := by
  obtain ⟨y,hy,e⟩ := parts a (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl
  · exact ((h.2 _ _ e).1 rfl).elim
  exact e
lemma Matches.four (h : Matches A R) (parts : Parts R [a,b,c,d])
    (nodup : [a,b,c,d].Nodup) :
    (R a b ∧ R c d) ∨ (R a c ∧ R b d) ∨ (R a d ∧ R b c) := by
  obtain ⟨y,hy,e⟩ := parts a (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
  simp at nodup
  rcases hy with rfl|rfl|rfl|rfl
  · exact ((h.2 _ _ e).1 rfl).elim
  · exact .inl ⟨e,h.lastPair (h.less parts e (by simp;tauto) (by simp;tauto) (by simp))⟩
  · exact .inr (.inl ⟨e,h.lastPair (h.less parts e (by simp;tauto) (by simp;grind)
      (by intro x;simp;tauto))⟩)
  · exact .inr (.inr ⟨e,h.lastPair (h.less parts e (by simp;tauto) (by simp;grind)
      (by intro x;simp;tauto))⟩)
def FourPatterns (R : Relation9) (a b c d e f : Cell) :=
  Perm6 R a c b e d f ∨ Perm6 R a d b e c f ∨
  Perm6 R a d b f c e ∨ Perm6 R a e b d c f
def ExtraPatterns (R : Relation9) (a b c d e f : Cell) :=
  Perm6 R a c b f d e ∨ Perm6 R a e b c d f ∨
  Perm6 R a f b c d e ∨ Perm6 R a f b d c e
set_option maxHeartbeats 1000000 in
lemma Matches.eight (h : Matches A R) (env : Env6 A a b c d e f)
    (nodup : [a,b,c,d,e,f].Nodup)
    (ab : ¬ R a b) (cd : ¬ R c d) (ef : ¬ R e f) :
    FourPatterns R a b c d e f ∨ ExtraPatterns R a b c d e f := by
  have parts : Parts R [a,b,c,d,e,f] := by
    intro x hx
    simp at hx
    obtain ⟨y,p,_⟩ := h.1 _ ((env x).mpr hx)
    exact ⟨y,by simpa using (env y).mp (h.2 _ _ p).2.2.1,p⟩
  obtain ⟨y,hy,l⟩ := parts a (by simp)
  simp at nodup hy
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((h.2 _ _ l).1 rfl).elim
  · exact (ab l).elim
  · have q : Parts R [b,d,e,f] :=
      h.less parts l (by simp;grind) (by simp;grind) (by intro x;simp;tauto)
    rcases h.four q (by simp;grind) with ⟨_,r⟩|⟨u,v⟩|⟨u,v⟩
    · exact (ef r).elim
    · exact .inl (.inl ⟨l,u,v⟩)
    exact .inr (.inl ⟨l,u,v⟩)
  · have q : Parts R [b,c,e,f] :=
      h.less parts l (by simp;grind) (by simp;grind) (by intro x;simp;tauto)
    rcases h.four q (by simp;grind) with ⟨_,r⟩|⟨u,v⟩|⟨u,v⟩
    · exact (ef r).elim
    · exact .inl (.inr (.inl ⟨l,u,v⟩))
    exact .inl (.inr (.inr (.inl ⟨l,u,v⟩)))
  · have q : Parts R [b,c,d,f] :=
      h.less parts l (by simp;grind) (by simp;grind) (by intro x;simp;tauto)
    rcases h.four q (by simp;grind) with ⟨u,v⟩|⟨u,v⟩|⟨_,r⟩
    · exact .inr (.inr (.inl ⟨l,u,v⟩))
    · exact .inl (.inr (.inr (.inr ⟨l,u,v⟩)))
    exact (cd r).elim
  have q : Parts R [b,c,d,e] :=
    h.less parts l (by simp;grind) (by simp;grind) (by intro x;simp;tauto)
  rcases h.four q (by simp;grind) with ⟨u,v⟩|⟨u,v⟩|⟨_,r⟩
  · exact .inr (.inr (.inr (.inl ⟨l,u,v⟩)))
  · exact .inr (.inr (.inr (.inr ⟨l,u,v⟩)))
  exact (cd r).elim
end Octagon
namespace Octagon
variable {A : Cell → Prop} {R : Relation9} {a b c d e f g : Cell}
def poleN : Pole → ℕ := Sum.elim (fun a => a.val) (fun b => 3+b.val)
def occupy (k : ℕ) (u : Pole) := cellOf (k / 10^(5-poleN u) % 10)
def marked (k x : ℕ) := k / 2^x % 2 = 1
abbrev CellFlag (k : ℕ) (a : Cell) := marked k (3*a.1.val+a.2.val)
abbrev PoleFlag (k : ℕ) (u : Pole) := marked k (poleN u)
lemma certify (k j : ℕ)
    (inj : ∀ a b, occupy j a = occupy j b → a = b)
    (inc : ∀ a, ∃ t, occupy j a = line a t)
    (hol : ∀ z, tripleOf k z ↔ ¬ ∃ a, occupy j a = z) :
    Assignment (tripleOf k) (occupy j) := ⟨fun _ _ => inj _ _,inc,hol⟩
lemma Matches.reverse (h : Matches A R) (ab : R a b) : R b a := (h.2 _ _ ab).2.2.2
lemma Matches.stop (h : Matches A R) (ok : Allowed A R) {s}
    (asg : Assignment A s) (a b : Cell) (v u : ℕ)
    (hit : ∀ z, ¬ A z → (CellFlag v z ↔ z = a ∨ z = b))
    (cross : ∀ i w, s i ≠ line i w → (PoleFlag u i ↔ CellFlag v (line i w)))
    (yes : CellFlag v a) (no : ∃ z, ¬ CellFlag v z) : ¬ R a b := by
  intro ab
  have transmit (x y : Cell) (xy : R x y) (hx : CellFlag v x) : CellFlag v y := by
    obtain ⟨_,nx,ny,_⟩ := h.2 _ _ xy
    apply (hit y ny).mpr
    rcases (hit x nx).mp hx with rfl|rfl
    · exact .inr ((h.1 _ nx).unique xy ab)
    exact .inl ((h.1 _ nx).unique xy (h.reverse ab))
  obtain ⟨z,hz⟩ := no
  exact hz ((ok _ asg (PoleFlag u) (CellFlag v)
    (fun x y p => ⟨transmit _ _ p,transmit _ _ (h.reverse p)⟩) cross a z).mp yes)
def tripKeys (k : ℕ) (R : Relation9) :=
  Perm6 R (cellOf (k/10000/10%10)) (cellOf (k/10000%10))
    (cellOf (k/100/10%10)) (cellOf (k/100%10)) (cellOf (k/10%10)) (cellOf (k%10))
lemma ofEdges (k : ℕ) (s : tripKeys k R)
    (rev : ∀ x y, R x y → R y x) (x y) (e : relationOf k x y) : R x y := by
  unfold tripKeys Perm6 at s
  unfold relationOf edgeOf at e
  rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact s.1
  · exact rev _ _ s.1
  · exact s.2.1
  · exact rev _ _ s.2.1
  · exact s.2.2
  exact rev _ _ s.2.2
lemma Matches.code (h : Matches A R) (k : ℕ)
    (cover : ∀ z, ¬ A z → ∃ w, relationOf k z w)
    (s : tripKeys k R) : R = relationOf k := by
  have back := ofEdges k s (fun _ _ e => h.reverse e)
  funext x y
  apply propext
  refine ⟨fun xy => ?_,back _ _⟩
  have nx := (h.2 _ _ xy).2.1
  obtain ⟨z,xz⟩ := cover x nx
  rw [(h.1 _ nx).unique xy (back _ _ xz)]
  exact xz
def CoverList (a : ℕ) (l : List ℕ) :=
  ∀ R, Matches (tripleOf a) R → Allowed (tripleOf a) R → ∃ k ∈ l, R = relationOf k
end Octagon
namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {a k : ℕ} {P : Relation9 → Prop} {L : List ℕ}
abbrev Blocks9 (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n)
    (a : ℕ) (P : Relation9 → Prop) :=
  {m : MapV n // Loc G (exterior r p) m ∧ (∀ x ∉ exterior r p, m x = x) ∧
    Mark q p m = tripleOf a ∧ P (Paired G (exterior r p) q p m)}
noncomputable def mass (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n)
    (a : ℕ) (P : Relation9 → Prop) := Nat.card (Blocks9 G r p q a P)
lemma extractOne (tag : k/1000000 = a) (ok : P (relationOf k)) :
    mass G r p q a P = stateCount G r p q k +
      mass G r p q a (fun R => P R ∧ R ≠ relationOf k) := by
  let I := Fiber9 G r p q (tripleOf a) (relationOf k)
  let J := Blocks9 G r p q a (fun R => P R ∧ R ≠ relationOf k)
  let f : I ⊕ J → Blocks9 G r p q a P :=
    Sum.elim (fun x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1,
      x.property.2.2.2.symm ▸ ok⟩)
      (fun x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1,x.property.2.2.2.1⟩)
  have both (x : I) (y : J) (e : x.val = y.val) : False :=
    y.property.2.2.2.2 (e ▸ x.property.2.2.2)
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : Blocks9 G r p q a P => z.val) e))
    · exact (both x y (congrArg (fun z : Blocks9 G r p q a P => z.val) e)).elim
    · exact (both y x (congrArg (fun z : Blocks9 G r p q a P => z.val) e.symm)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : Blocks9 G r p q a P => z.val) e))
  have sur : Function.Surjective f := by
    rintro ⟨m,hm,off,use,prop⟩
    by_cases e : Paired G (exterior r p) q p m = relationOf k
    · exact ⟨.inl ⟨m,hm,off,use,e⟩,rfl⟩
    exact ⟨.inr ⟨m,hm,off,use,prop,e⟩,rfl⟩
  rw [stateCount,tag]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm.trans Nat.card_sum
structure Resolved (a : ℕ) (P : Relation9 → Prop) (L : List ℕ) : Prop where
  diff : L.Pairwise fun k j => relationOf k ≠ relationOf j
  ok : ∀ k ∈ L, k/1000000 = a ∧ P (relationOf k)
  all : ∀ R, Matches (tripleOf a) R → Allowed (tripleOf a) R → P R → ∃ k ∈ L, R = relationOf k
lemma Resolved.tail (d : Resolved a P (k::L)) :
    Resolved a (fun R => P R ∧ R ≠ relationOf k) L := by
  obtain ⟨ne,rest⟩ := List.pairwise_cons.mp d.diff
  refine ⟨rest,fun j hj => ?_,fun R h g x => ?_⟩
  · have l := d.ok j (List.mem_cons_of_mem k hj)
    exact ⟨l.1,l.2,(ne _ hj).symm⟩
  obtain ⟨j,hj,e⟩ := d.all _ h g x.1
  rcases List.mem_cons.mp hj with rfl|u
  · exact (x.2 e).elim
  exact ⟨j,u,e⟩
def addKeys (w : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | k::l => w k + addKeys w l
theorem Ground.massEq (h : Ground c i j r p q) (d : Resolved a P L) :
    mass G r p q a P = addKeys (stateCount G r p q) L := by
  induction L generalizing P with
  | nil =>
    rw [addKeys,mass]
    by_contra nz
    obtain ⟨⟨⟨m,hm,off,e,z⟩⟩,_⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero nz)
    have paired : Matches (tripleOf a) (Paired G (exterior r p) q p m) := by
      rw [← e]
      exact ⟨fun _ l => h.d.pair h.reg hm l,fun _ _ el =>
        ⟨el.1,el.2.1,el.2.2.1,pairedSymm el⟩⟩
    obtain ⟨_,empty,_⟩ := d.all _ paired (h.toExterior.allowed h.reg h.good hm e) z
    cases empty
  | cons k L ih =>
    have ok := d.ok k (List.mem_cons_self ..)
    rw [addKeys,extractOne ok.1 ok.2,ih d.tail]
end Octagon
namespace Octagon
open SimpleGraph FourCut
open Hexagon (Loc MapV)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {a b k : ℕ} {P : Relation9 → Prop} {L K : List ℕ}
lemma own (k : ℕ) : tripKeys k (relationOf k) :=
  ⟨.inl (.inl ⟨rfl,rfl⟩),.inr (.inl (.inl ⟨rfl,rfl⟩)),.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
abbrev SplitKey (b k : ℕ) :=
  tripKeys k (fun x y => tripleOf b x ↔ ¬ tripleOf b y)
lemma splitKey_iff (dis : ∀ x, tripleOf a x → ¬ tripleOf b x) :
    SplitKey b k ↔ Separates (tripleOf a) (tripleOf b) (relationOf k) := by
  constructor
  · intro l
    exact ⟨dis,ofEdges k l (fun _ _ e => by tauto)⟩
  intro l
  obtain ⟨x,y,z⟩ := own k
  exact ⟨l.2 _ _ x,l.2 _ _ y,l.2 _ _ z⟩
def Different (L : List ℕ) := L.Pairwise fun k j => ¬ tripKeys k (relationOf j)
lemma Different.diff (d : Different L) : L.Pairwise fun k j => relationOf k ≠ relationOf j := by
  apply List.Pairwise.imp _ d
  intro k j ne e
  exact ne (e ▸ own k)
lemma splitRow (catalog : CoverList a K) (dif : Different L)
    (dis : ∀ x, tripleOf a x → ¬ tripleOf b x)
    (given : ∀ k ∈ L, k/1000000 = a ∧ SplitKey b k)
    (cover : ∀ k ∈ K, SplitKey b k → k ∈ L) :
    Resolved a (Separates (tripleOf a) (tripleOf b)) L := by
  refine ⟨dif.diff,fun j hj => ⟨(given _ hj).1,(splitKey_iff dis).mp (given _ hj).2⟩,?_⟩
  intro R h ok split
  obtain ⟨k,hk,rfl⟩ := catalog R h ok
  exact ⟨k,cover _ hk ((splitKey_iff dis).mpr split),rfl⟩
lemma allRow (catalog : CoverList a K) (dif : Different L)
    (tag : ∀ k ∈ L, k/1000000 = a) (cover : ∀ k ∈ K, k ∈ L) :
    Resolved a (fun _ => True) L := by
  refine ⟨dif.diff,fun j hj => ⟨tag _ hj,trivial⟩,?_⟩
  intro R h ok _
  obtain ⟨k,hk,rfl⟩ := catalog R h ok
  exact ⟨k,cover _ hk,rfl⟩
lemma Ground.collect (h : Ground c i j r p q) (e : Resolved a (fun _ => True) L) :
    total G r p q a = addKeys (stateCount G r p q) L := by
  rw [← h.massEq e,total,mass]
  apply Nat.card_congr
  exact ⟨fun x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2,trivial⟩,
    fun x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩,
    fun _ => rfl,fun _ => rfl⟩
lemma Ground.collectSplit (h : Ground c i j r p q)
    (e : Resolved a (Separates (tripleOf a) (tripleOf b)) L) :
    Nat.card (Splitters G (exterior r p) q p (tripleOf a) (tripleOf b)) =
      addKeys (stateCount G r p q) L := by
  rw [← h.massEq e,mass]
  have ok (x : MapV n) (eq : Mark q p x = tripleOf a) :
      Divides G (exterior r p) q p x (tripleOf b) ↔
      Separates (tripleOf a) (tripleOf b) (Paired G (exterior r p) q p x) := by
    rw [← eq]; exact Iff.rfl
  apply Nat.card_congr
  exact ⟨fun x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1,
      (ok _ x.property.2.2.1).mp x.property.2.2.2⟩,
    fun x => ⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1,
      (ok _ x.property.2.2.1).mpr x.property.2.2.2⟩,
    fun _ => rfl,fun _ => rfl⟩
theorem Ground.equate (h : Ground c i j r p q)
    (va : Valid (tripleOf a)) (vb : Valid (tripleOf b))
    (l : Resolved a (Separates (tripleOf a) (tripleOf b)) L)
    (k : Resolved b (Separates (tripleOf b) (tripleOf a)) K) :
    addKeys (stateCount G r p q) L = addKeys (stateCount G r p q) K :=
  (h.collectSplit l).symm.trans ((h.toExterior.balance h.reg h.good va vb).trans (h.collectSplit k))
end Octagon
namespace Octagon
instance (k : ℕ) (u v : Cell) : Decidable (relationOf k u v) := by
  unfold relationOf edgeOf
  infer_instance
instance (k j : ℕ) : Decidable (tripKeys k (relationOf j)) := by
  unfold tripKeys Perm6
  infer_instance
lemma firstDifferent {k} {L : List ℕ} (a : ∀ j ∈ L, ¬ tripKeys k (relationOf j))
    (b : Different L) : Different (k::L) := List.pairwise_cons.mpr ⟨a,b⟩
lemma noKeys : Different [] := .nil
end Octagon
namespace Octagon
set_option maxHeartbeats 2000000 in
theorem catalog013 : Valid (tripleOf 13) ∧ CoverList 13 [13245678,13264857,13274658,13274856] := by
  have m0 : Assignment (tripleOf 13) (occupy 248675) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 13) (occupy 257648) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 2) (cellOf 8) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 7) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 5) 59 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 8) (cellOf 6) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 7) (cellOf 4) 155 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 13) (cellOf 2) (cellOf 8) (cellOf 6) (cellOf 7) (cellOf 4) (cellOf 5) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨13264857,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨13274856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨13274658,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨13245678,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog014 : Valid (tripleOf 14) ∧ CoverList 14 [14235768,14263758,14263857,14273856] := by
  have m0 : Assignment (tripleOf 14) (occupy 238675) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 14) (occupy 256378) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 2) (cellOf 8) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 6) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 3) (cellOf 5) 59 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 8) (cellOf 7) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 6) (cellOf 3) 91 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 14) (cellOf 2) (cellOf 8) (cellOf 7) (cellOf 6) (cellOf 3) (cellOf 5) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨14273856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨14263857,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨14263758,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨14235768,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog015 : Valid (tripleOf 15) ∧ CoverList 15 [15263847,15273648,15283467,15283647] := by
  have m0 : Assignment (tripleOf 15) (occupy 237648) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 15) (occupy 246378) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 2) (cellOf 4) 52 34 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 8) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 3) 139 25 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 4) (cellOf 6) 83 25 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 7) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 2) (cellOf 3) 44 34 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 15) (cellOf 2) (cellOf 4) (cellOf 6) (cellOf 8) (cellOf 7) (cellOf 3) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨15263847,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨15283647,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨15283467,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨15273648,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog017 : Valid (tripleOf 17) ∧ CoverList 17 [17234658,17234856,17243856,17263548] := by
  have m0 : Assignment (tripleOf 17) (occupy 238645) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 17) (occupy 256348) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 2) (cellOf 8) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 3) 203 29 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 5) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 8) (cellOf 6) 451 29 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 3) (cellOf 4) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 17) (cellOf 2) (cellOf 8) (cellOf 6) (cellOf 3) (cellOf 4) (cellOf 5) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨17263548,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨17234856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨17234658,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨17243856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog018 : Valid (tripleOf 18) ∧ CoverList 18 [18234756,18243657,18253467,18253647] := by
  have m0 : Assignment (tripleOf 18) (occupy 237645) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 18) (occupy 246375) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 2) (cellOf 6) 324 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 5) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 3) (cellOf 7) 139 25 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 4) 83 25 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 5) (cellOf 3) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 2) (cellOf 7) 388 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 18) (cellOf 2) (cellOf 6) (cellOf 4) (cellOf 5) (cellOf 3) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨18243657,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨18253647,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨18253467,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨18234756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog025 : Valid (tripleOf 25) ∧ CoverList 25 [25134867,25163748,25163847,25183746] := by
  have m0 : Assignment (tripleOf 25) (occupy 137648) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 25) (occupy 146378) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 6) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 3) (cellOf 4) 61 43 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 7) (cellOf 8) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 6) (cellOf 3) 109 43 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 4) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 25) (cellOf 1) (cellOf 7) (cellOf 8) (cellOf 6) (cellOf 3) (cellOf 4) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨25183746,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨25163748,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨25163847,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨25134867,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog026 : Valid (tripleOf 26) ∧ CoverList 26 [26134857,26153748,26153847,26183745] := by
  have m0 : Assignment (tripleOf 26) (occupy 148375) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 26) (occupy 157348) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 4) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 5) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 7) 453 45 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 4) (cellOf 3) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 5) (cellOf 8) 357 45 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 26) (cellOf 1) (cellOf 4) (cellOf 3) (cellOf 5) (cellOf 8) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨26134857,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨26153748,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨26153847,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨26183745,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog027 : Valid (tripleOf 27) ∧ CoverList 27 [27134658,27143568,27143658,27153648] := by
  have m0 : Assignment (tripleOf 27) (occupy 138645) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 27) (occupy 156348) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 6) 194 20 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 4) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 3) (cellOf 8) 269 41 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 5) 101 41 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 4) (cellOf 3) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 8) 386 20 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 27) (cellOf 1) (cellOf 6) (cellOf 5) (cellOf 4) (cellOf 3) (cellOf 8) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨27153648,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨27143658,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨27143568,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨27134658,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog034 : Valid (tripleOf 34) ∧ CoverList 34 [34152678,34162857,34182657,34182756] := by
  have m0 : Assignment (tripleOf 34) (occupy 158672) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 34) (occupy 257618) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 2) 31 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 8) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 6) (cellOf 7) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 6) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 7) 155 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 34) (cellOf 1) (cellOf 2) (cellOf 5) (cellOf 8) (cellOf 6) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨34152678,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨34182657,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨34182756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨34162857,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog035 : Valid (tripleOf 35) ∧ CoverList 35 [35162478,35162748,35172648,35182746] := by
  have m0 : Assignment (tripleOf 35) (occupy 148672) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 35) (occupy 247618) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 4) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 6) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 2) 301 43 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 4) (cellOf 7) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 6) (cellOf 8) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 2) 47 43 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 35) (cellOf 1) (cellOf 4) (cellOf 7) (cellOf 6) (cellOf 8) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨35172648,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨35162748,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨35162478,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨35182746,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog037 : Valid (tripleOf 37) ∧ CoverList 37 [37124568,37124856,37142568,37182645] := by
  have m0 : Assignment (tripleOf 37) (occupy 158642) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 37) (occupy 248615) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 6) 194 20 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 2) 29 11 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 5) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 4) 208 20 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 8) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 5) 43 11 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 37) (cellOf 1) (cellOf 6) (cellOf 4) (cellOf 2) (cellOf 8) (cellOf 5) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨37142568,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨37124568,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨37124856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨37182645,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog038 : Valid (tripleOf 38) ∧ CoverList 38 [38124567,38124657,38142567,38162745] := by
  have m0 : Assignment (tripleOf 38) (occupy 157642) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 38) (occupy 247615) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 2) 29 11 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 6) (cellOf 5) 352 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 7) (cellOf 4) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 6) 324 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 5) 43 11 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 38) (cellOf 1) (cellOf 7) (cellOf 4) (cellOf 2) (cellOf 6) (cellOf 5) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨38142567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨38124567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨38124657,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨38162745,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
end Octagon
namespace Octagon
set_option maxHeartbeats 2000000 in
theorem catalog045 : Valid (tripleOf 45) ∧ CoverList 45 [45123678,45162837,45172638,45172836] := by
  have m0 : Assignment (tripleOf 45) (occupy 138672) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 45) (occupy 237618) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 8) 306 50 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 7) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 2) (cellOf 3) 13 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 8) (cellOf 6) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 7) (cellOf 2) 180 50 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 3) 11 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 45) (cellOf 1) (cellOf 8) (cellOf 6) (cellOf 7) (cellOf 2) (cellOf 3) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨45162837,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨45172836,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨45172638,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨45123678,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog046 : Valid (tripleOf 46) ∧ CoverList 46 [46123578,46123857,46152378,46172835] := by
  have m0 : Assignment (tripleOf 46) (occupy 158372) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 46) (occupy 257318) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 3) 26 18 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 2) 197 13 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 8) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 7) 152 18 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 8) 323 13 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 46) (cellOf 1) (cellOf 3) (cellOf 7) (cellOf 2) (cellOf 5) (cellOf 8) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨46172835,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨46123578,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨46123857,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨46152378,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog047 : Valid (tripleOf 47) ∧ CoverList 47 [47123568,47123658,47152368,47182635] := by
  have m0 : Assignment (tripleOf 47) (occupy 238615) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 47) (occupy 256318) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 3) 11 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 2) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 6) 240 22 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 8) 408 22 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 6) 67 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 47) (cellOf 1) (cellOf 3) (cellOf 8) (cellOf 2) (cellOf 5) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨47182635,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨47123568,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨47123658,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨47152368,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog048 : Valid (tripleOf 48) ∧ CoverList 48 [48123567,48123756,48152367,48152736,48162537,48162735,48172356,48172536] := by
  have m0 : Assignment (tripleOf 48) (occupy 156372) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 3) 26 18 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 2) (cellOf 6) 69 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 7) 416 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 48) (cellOf 1) (cellOf 3) (cellOf 2) (cellOf 6) (cellOf 5) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨48123567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨48162735,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨48162537,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨48152736,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨48123756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨48152367,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨48172356,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨48172536,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
set_option maxHeartbeats 2000000 in
theorem catalog056 : Valid (tripleOf 56) ∧ CoverList 56 [56123478,56123748,56132478,56172834] := by
  have m0 : Assignment (tripleOf 56) (occupy 148372) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 56) (occupy 247318) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 4) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 2) 197 13 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 3) (cellOf 8) 296 34 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 4) (cellOf 7) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 3) 44 34 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 8) 323 13 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 56) (cellOf 1) (cellOf 4) (cellOf 7) (cellOf 2) (cellOf 3) (cellOf 8) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨56172834,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨56123478,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨56123748,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨56132478,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog057 : Valid (tripleOf 57) ∧ CoverList 57 [57123468,57123846,57132468,57132846,57142638,57142836,57182436,57182634] := by
  have m0 : Assignment (tripleOf 57) (occupy 138642) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 6) 194 20 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 2) (cellOf 3) 13 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 8) 304 34 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 57) (cellOf 1) (cellOf 6) (cellOf 2) (cellOf 3) (cellOf 4) (cellOf 8) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨57123846,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨57132846,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨57132468,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨57142836,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨57123468,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨57142638,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨57182634,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨57182436,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
set_option maxHeartbeats 2000000 in
theorem catalog058 : Valid (tripleOf 58) ∧ CoverList 58 [58123467,58123647,58132467,58162734] := by
  have m0 : Assignment (tripleOf 58) (occupy 137642) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 58) (occupy 146372) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 2) 13 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 6) (cellOf 4) 368 38 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 7) (cellOf 3) 424 38 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 6) 69 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 4) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 58) (cellOf 1) (cellOf 7) (cellOf 3) (cellOf 2) (cellOf 6) (cellOf 4) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨58132467,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨58123467,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨58123647,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨58162734,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog067 : Valid (tripleOf 67) ∧ CoverList 67 [67132548,67152348,67152438,67182345] := by
  have m0 : Assignment (tripleOf 67) (occupy 158342) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 67) (occupy 248315) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 2) 199 29 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 5) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 3) (cellOf 4) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 8) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 5) (cellOf 3) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 4) 211 29 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 67) (cellOf 1) (cellOf 2) (cellOf 8) (cellOf 5) (cellOf 3) (cellOf 4) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨67182345,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨67152348,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨67152438,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨67132548,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog068 : Valid (tripleOf 68) ∧ CoverList 68 [68132457,68132745,68142357,68152437] := by
  have m0 : Assignment (tripleOf 68) (occupy 157342) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 68) (occupy 247315) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 3) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 2) 357 45 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 7) (cellOf 4) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 3) (cellOf 5) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 2) 327 45 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 68) (cellOf 1) (cellOf 7) (cellOf 4) (cellOf 3) (cellOf 5) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨68142357,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨68132457,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨68132745,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨68152437,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog078 : Valid (tripleOf 78) ∧ CoverList 78 [78123645,78132546,78142356,78142536] := by
  have m0 : Assignment (tripleOf 78) (occupy 156342) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 78) (occupy 246315) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 1) (cellOf 5) 418 52 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 4) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 2) (cellOf 6) 69 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 5) (cellOf 3) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 4) (cellOf 2) 404 52 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 1) (cellOf 6) 67 9 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 78) (cellOf 1) (cellOf 5) (cellOf 3) (cellOf 4) (cellOf 2) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨78132546,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨78142536,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨78142356,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨78123645,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog123 : Valid (tripleOf 123) ∧ CoverList 123 [123064578,123064758,123074658,123084756] := by
  have m0 : Assignment (tripleOf 123) (occupy 48675) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 123) (occupy 57648) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 5) 41 10 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 6) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 4) 278 49 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 5) (cellOf 7) 166 49 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 6) (cellOf 8) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 4) 25 10 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 123) (cellOf 0) (cellOf 5) (cellOf 7) (cellOf 6) (cellOf 8) (cellOf 4) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨123074658,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨123064758,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨123064578,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨123084756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog124 : Valid (tripleOf 124) ∧ CoverList 124 [124053768,124073856,124083657,124083756] := by
  have m0 : Assignment (tripleOf 124) (occupy 38675) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 124) (occupy 56378) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 8) 310 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 6) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 5) 62 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 7) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 124) (cellOf 0) (cellOf 3) (cellOf 5) (cellOf 8) (cellOf 7) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨124053768,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨124083756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨124083657,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨124073856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
end Octagon
namespace Octagon
set_option maxHeartbeats 2000000 in
theorem catalog125 : Valid (tripleOf 125) ∧ CoverList 125 [125043867,125073648,125073846,125083746] := by
  have m0 : Assignment (tripleOf 125) (occupy 37648) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 125) (occupy 46378) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 7) 182 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 6) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 4) 62 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 7) (cellOf 8) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 125) (cellOf 0) (cellOf 3) (cellOf 4) (cellOf 7) (cellOf 8) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨125043867,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨125073846,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨125073648,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨125083746,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog126 : Valid (tripleOf 126) ∧ CoverList 126 [126034578,126034758,126043758,126053847] := by
  have m0 : Assignment (tripleOf 126) (occupy 48375) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 126) (occupy 57348) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 7) 193 12 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 3) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 8) 278 49 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 7) (cellOf 5) 166 49 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 3) (cellOf 4) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 8) 321 12 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 126) (cellOf 0) (cellOf 7) (cellOf 5) (cellOf 3) (cellOf 4) (cellOf 8) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨126053847,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨126034758,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨126034578,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨126043758,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog127 : Valid (tripleOf 127) ∧ CoverList 127 [127043856,127053648,127053846,127083546] := by
  have m0 : Assignment (tripleOf 127) (occupy 38645) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 127) (occupy 56348) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 5) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 6) 454 53 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 4) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 5) (cellOf 8) 422 53 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 127) (cellOf 0) (cellOf 3) (cellOf 4) (cellOf 5) (cellOf 8) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨127043856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨127053846,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨127053648,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨127083546,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog128 : Valid (tripleOf 128) ∧ CoverList 128 [128043657,128043756,128053746,128073456] := by
  have m0 : Assignment (tripleOf 128) (occupy 37645) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 128) (occupy 46375) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 4) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 6) 454 53 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 5) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 4) (cellOf 7) 406 53 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 128) (cellOf 0) (cellOf 3) (cellOf 5) (cellOf 4) (cellOf 7) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨128053746,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨128043756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨128043657,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨128073456,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog134 : Valid (tripleOf 134) ∧ CoverList 134 [134052768,134072856,134082657,134082756] := by
  have m0 : Assignment (tripleOf 134) (occupy 58672) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 134) (occupy 256078) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 2) 31 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 8) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 6) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 7) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 6) 91 27 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 134) (cellOf 0) (cellOf 2) (cellOf 5) (cellOf 8) (cellOf 7) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨134052768,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨134082756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨134082657,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨134072856,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog136 : Valid (tripleOf 136) ∧ CoverList 136 [136024578,136024758,136052478,136082745] := by
  have m0 : Assignment (tripleOf 136) (occupy 248075) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 136) (occupy 257048) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 4) 19 17 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 2) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 7) 232 14 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 4) (cellOf 8) 344 14 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 7) 131 17 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 136) (cellOf 0) (cellOf 4) (cellOf 8) (cellOf 2) (cellOf 5) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨136082745,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨136024578,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨136024758,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨136052478,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog145 : Valid (tripleOf 145) ∧ CoverList 145 [145062738,145072368,145072638,145082637] := by
  have m0 : Assignment (tripleOf 145) (occupy 38672) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 145) (occupy 236078) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 7) 192 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 2) 310 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 6) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 7) (cellOf 8) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 2) 55 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 145) (cellOf 0) (cellOf 3) (cellOf 6) (cellOf 7) (cellOf 8) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨145062738,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨145072638,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨145072368,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨145082637,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog148 : Valid (tripleOf 148) ∧ CoverList 148 [148023567,148023756,148032567,148072635] := by
  have m0 : Assignment (tripleOf 148) (occupy 56372) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 148) (occupy 236075) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 2) 30 19 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 5) 416 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 3) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 7) 388 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 5) 51 19 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 148) (cellOf 0) (cellOf 6) (cellOf 3) (cellOf 2) (cellOf 7) (cellOf 5) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨148032567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨148023567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨148023756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨148072635,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog158 : Valid (tripleOf 158) ∧ CoverList 158 [158023467,158023647,158042367,158072634] := by
  have m0 : Assignment (tripleOf 158) (occupy 37642) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 158) (occupy 46372) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 2) 134 17 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 6) 368 38 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 7) 424 38 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 2) (cellOf 4) 22 17 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 158) (cellOf 0) (cellOf 3) (cellOf 7) (cellOf 2) (cellOf 4) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨158072634,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨158023467,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨158023647,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨158042367,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog167 : Valid (tripleOf 167) ∧ CoverList 167 [167042538,167052348,167052438,167082435] := by
  have m0 : Assignment (tripleOf 167) (occupy 58342) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 167) (occupy 238045) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 2) 199 29 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 5) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 3) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 8) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 5) (cellOf 4) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 3) 203 29 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 167) (cellOf 0) (cellOf 2) (cellOf 8) (cellOf 5) (cellOf 4) (cellOf 3) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨167082435,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨167052438,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨167052348,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨167042538,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog168 : Valid (tripleOf 168) ∧ CoverList 168 [168023547,168032457,168032547,168042537] := by
  have m0 : Assignment (tripleOf 168) (occupy 57342) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 168) (occupy 237045) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 5) 353 44 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 3) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 2) (cellOf 7) 134 17 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 5) (cellOf 4) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 3) (cellOf 2) 332 44 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 7) 131 17 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 168) (cellOf 0) (cellOf 5) (cellOf 4) (cellOf 3) (cellOf 2) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨168042537,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨168032547,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨168032457,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨168023547,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog178 : Valid (tripleOf 178) ∧ CoverList 178 [178032456,178042356,178042635,178052346] := by
  have m0 : Assignment (tripleOf 178) (occupy 56342) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 178) (occupy 236045) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 4) 24 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 2) 422 53 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 3) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 4) (cellOf 5) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 2) 391 53 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 178) (cellOf 0) (cellOf 6) (cellOf 3) (cellOf 4) (cellOf 5) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨178032456,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨178042356,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨178042635,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨178052346,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
end Octagon
namespace Octagon
set_option maxHeartbeats 2000000 in
theorem catalog235 : Valid (tripleOf 235) ∧ CoverList 235 [235041867,235071648,235071846,235081746] := by
  have m0 : Assignment (tripleOf 235) (occupy 47618) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 235) (occupy 146078) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 1) 47 43 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 7) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 6) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 1) (cellOf 4) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 7) (cellOf 8) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 6) 109 43 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 235) (cellOf 0) (cellOf 1) (cellOf 4) (cellOf 7) (cellOf 8) (cellOf 6) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨235041867,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨235071846,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨235071648,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨235081746,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog236 : Valid (tripleOf 236) ∧ CoverList 236 [236014578,236014758,236041578,236071845] := by
  have m0 : Assignment (tripleOf 236) (occupy 148075) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 236) (occupy 157048) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 8) 261 33 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 1) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 5) 232 14 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 8) (cellOf 4) 344 14 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 5) 37 33 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 236) (cellOf 0) (cellOf 8) (cellOf 4) (cellOf 1) (cellOf 7) (cellOf 5) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨236041578,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨236014578,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨236014758,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨236071845,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog238 : Valid (tripleOf 238) ∧ CoverList 238 [238014567,238014657,238041567,238061745] := by
  have m0 : Assignment (tripleOf 238) (occupy 47615) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 238) (occupy 146075) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 5) 41 10 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 1) 326 37 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 7) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 5) (cellOf 6) 104 10 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 1) (cellOf 4) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 7) 389 37 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 238) (cellOf 0) (cellOf 5) (cellOf 6) (cellOf 1) (cellOf 4) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨238061745,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨238014567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨238014657,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨238041567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog245 : Valid (tripleOf 245) ∧ CoverList 245 [245061837,245071638,245081367,245081637] := by
  have m0 : Assignment (tripleOf 245) (occupy 37618) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 245) (occupy 136078) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 8) 320 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 1) 182 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 6) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 7) 384 4 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 55 51 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 245) (cellOf 0) (cellOf 3) (cellOf 6) (cellOf 8) (cellOf 7) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨245061837,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨245081637,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨245081367,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨245071638,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog248 : Valid (tripleOf 248) ∧ CoverList 248 [248013567,248013756,248051367,248061735] := by
  have m0 : Assignment (tripleOf 248) (occupy 37615) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 248) (occupy 136075) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 1) 326 37 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 7) 176 18 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 6) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 1) (cellOf 5) 50 18 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 7) 389 37 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 248) (cellOf 0) (cellOf 3) (cellOf 6) (cellOf 1) (cellOf 5) (cellOf 7) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨248061735,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨248013567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,c⟩⟩
  · exact ⟨248013756,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨248051367,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog256 : Valid (tripleOf 256) ∧ CoverList 256 [256013478,256013748,256031478,256071834] := by
  have m0 : Assignment (tripleOf 256) (occupy 47318) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 256) (occupy 137048) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 8) 321 12 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 1) 46 35 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 4) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 8) (cellOf 3) 328 12 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 4) 53 35 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 256) (cellOf 0) (cellOf 8) (cellOf 3) (cellOf 1) (cellOf 7) (cellOf 4) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨256031478,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨256013478,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨256013748,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨256071834,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog257 : Valid (tripleOf 257) ∧ CoverList 257 [257013468,257013846,257031468,257081634] := by
  have m0 : Assignment (tripleOf 257) (occupy 46318) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 257) (occupy 136048) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 1) 46 35 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 8) (cellOf 4) 400 20 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 3) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 1) (cellOf 8) 386 20 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 4) 53 35 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 257) (cellOf 0) (cellOf 6) (cellOf 3) (cellOf 1) (cellOf 8) (cellOf 4) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨257031468,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨257013468,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,b⟩⟩
  · exact ⟨257013846,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,c,h.reverse b⟩⟩
  · exact ⟨257081634,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog267 : Valid (tripleOf 267) ∧ CoverList 267 [267013458,267031458,267031548,267051438] := by
  have m0 : Assignment (tripleOf 267) (occupy 48315) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 267) (occupy 138045) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 4) 209 28 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 3) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 1) (cellOf 8) 262 33 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 4) (cellOf 5) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 3) (cellOf 1) 202 28 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 8) 261 33 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 267) (cellOf 0) (cellOf 4) (cellOf 5) (cellOf 3) (cellOf 1) (cellOf 8) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨267051438,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨267031458,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨267031548,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨267013458,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog268 : Valid (tripleOf 268) ∧ CoverList 268 [268041357,268041537,268051437,268071534] := by
  have m0 : Assignment (tripleOf 268) (occupy 47315) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 268) (occupy 137045) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 1) 327 45 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 4) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 3) 40 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 1) (cellOf 7) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 4) (cellOf 5) 48 2 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 3) 333 45 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 268) (cellOf 0) (cellOf 1) (cellOf 7) (cellOf 4) (cellOf 5) (cellOf 3) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨268071534,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨268041537,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨268041357,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact ⟨268051437,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,b,h.reverse c⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog346 : Valid (tripleOf 346) ∧ CoverList 346 [346051827,346071528,346081257,346081527] := by
  have m0 : Assignment (tripleOf 346) (occupy 158072) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 346) (occupy 257018) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 8) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 1) 218 30 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 5) 36 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 7) 472 30 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 346) (cellOf 0) (cellOf 2) (cellOf 5) (cellOf 8) (cellOf 7) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨346051827,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨346081527,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨346081257,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨346071528,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog348 : Valid (tripleOf 348) ∧ CoverList 348 [348012567,348051726,348061527,348061725] := by
  have m0 : Assignment (tripleOf 348) (occupy 57612) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 348) (occupy 156072) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 7) 153 26 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 6) 352 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 1) (cellOf 2) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 7) (cellOf 5) 416 36 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 6) (cellOf 1) 90 26 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 348) (cellOf 0) (cellOf 7) (cellOf 5) (cellOf 6) (cellOf 1) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨348051726,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨348061725,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨348061527,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨348012567,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog356 : Valid (tripleOf 356) ∧ CoverList 356 [356041827,356071248,356071824,356081724] := by
  have m0 : Assignment (tripleOf 356) (occupy 148072) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 356) (occupy 247018) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 7) 488 46 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 1) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 8) 364 46 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 7) (cellOf 4) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 356) (cellOf 0) (cellOf 2) (cellOf 8) (cellOf 7) (cellOf 4) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨356081724,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨356071824,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨356071248,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨356041827,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
end Octagon
namespace Octagon
set_option maxHeartbeats 2000000 in
theorem catalog358 : Valid (tripleOf 358) ∧ CoverList 358 [358012746,358041627,358041726,358071624] := by
  have m0 : Assignment (tripleOf 358) (occupy 47612) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 358) (occupy 146072) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 6) 361 46 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 4) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 1) (cellOf 2) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 7) 488 46 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 4) (cellOf 1) 18 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 358) (cellOf 0) (cellOf 6) (cellOf 7) (cellOf 4) (cellOf 1) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨358071624,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨358041627,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨358041726,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨358012746,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog367 : Valid (tripleOf 367) ∧ CoverList 367 [367041825,367051248,367051824,367081524] := by
  have m0 : Assignment (tripleOf 367) (occupy 158042) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 367) (occupy 248015) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 5) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 4) (cellOf 1) 218 30 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 8) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 5) (cellOf 4) 248 30 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 367) (cellOf 0) (cellOf 2) (cellOf 8) (cellOf 5) (cellOf 4) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨367081524,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨367051824,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨367051248,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨367041825,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog368 : Valid (tripleOf 368) ∧ CoverList 368 [368041257,368041527,368051427,368071524] := by
  have m0 : Assignment (tripleOf 368) (occupy 157042) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 368) (occupy 247015) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 4) 376 46 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 7) (cellOf 1) 130 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 5) 364 46 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 4) (cellOf 7) 144 16 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 368) (cellOf 0) (cellOf 2) (cellOf 5) (cellOf 4) (cellOf 7) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨368051427,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨368041527,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨368041257,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨368071524,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog378 : Valid (tripleOf 378) ∧ CoverList 378 [378041625,378051426,378061245,378061425] := by
  have m0 : Assignment (tripleOf 378) (occupy 156042) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 378) (occupy 246015) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 4) (cellOf 6) 88 10 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 5) (cellOf 1) 418 52 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 2) (cellOf 4) 404 52 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 6) (cellOf 5) 104 10 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 378) (cellOf 0) (cellOf 2) (cellOf 4) (cellOf 6) (cellOf 5) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨378041625,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨378061425,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact ⟨378061245,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,c⟩⟩
  · exact ⟨378051426,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog457 : Valid (tripleOf 457) ∧ CoverList 457 [457021638,457061823,457081326,457081623] := by
  have m0 : Assignment (tripleOf 457) (occupy 38612) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 457) (occupy 236018) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 8) 496 54 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 2) (cellOf 1) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 6) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 2) 436 54 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 457) (cellOf 0) (cellOf 3) (cellOf 6) (cellOf 8) (cellOf 2) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨457061823,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨457081623,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨457081326,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨457021638,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog458 : Valid (tripleOf 458) ∧ CoverList 458 [458012637,458061327,458071326,458071623] := by
  have m0 : Assignment (tripleOf 458) (occupy 37612) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 458) (occupy 136072) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 9 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 6) (cellOf 7) 496 54 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 1) (cellOf 2) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 6) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 7) (cellOf 1) 434 54 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 458) (cellOf 0) (cellOf 3) (cellOf 6) (cellOf 7) (cellOf 1) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨458061327,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨458071326,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨458071623,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨458012637,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog467 : Valid (tripleOf 467) ∧ CoverList 467 [467021538,467051823,467081325,467081523] := by
  have m0 : Assignment (tripleOf 467) (occupy 58312) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 467) (occupy 238015) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 3) 217 30 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 5) (cellOf 8) 288 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 2) (cellOf 1) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 3) (cellOf 5) 248 30 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 8) (cellOf 2) 260 32 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 467) (cellOf 0) (cellOf 3) (cellOf 5) (cellOf 8) (cellOf 2) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨467051823,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨467081523,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨467081325,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨467021538,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog468 : Valid (tripleOf 468) ∧ CoverList 468 [468021735,468031527,468031725,468071325] := by
  have m0 : Assignment (tripleOf 468) (occupy 57312) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 468) (occupy 237015) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 5) 353 44 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 7) (cellOf 3) 152 18 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 2) (cellOf 1) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 5) (cellOf 7) 176 18 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 3) (cellOf 2) 332 44 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 468) (cellOf 0) (cellOf 5) (cellOf 7) (cellOf 3) (cellOf 2) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨468071325,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨468031725,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨468031527,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨468021735,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog478 : Valid (tripleOf 478) ∧ CoverList 478 [478021356,478031526,478051326,478051623] := by
  have m0 : Assignment (tripleOf 478) (occupy 56312) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 478) (occupy 236015) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 6) 65 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 3) (cellOf 5) 440 54 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 2) (cellOf 1) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 6) (cellOf 3) 72 8 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 5) (cellOf 2) 436 54 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 1) 3 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 478) (cellOf 0) (cellOf 6) (cellOf 3) (cellOf 5) (cellOf 2) (cellOf 1) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨478031526,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨478051326,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨478051623,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨478021356,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
set_option maxHeartbeats 2000000 in
theorem catalog567 : Valid (tripleOf 567) ∧ CoverList 567 [567012834,567031428,567031824,567081423] := by
  have m0 : Assignment (tripleOf 567) (occupy 48312) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have m1 : Assignment (tripleOf 567) (occupy 138042) := certify _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨⟨_,m0⟩,?_⟩
  intro R h ok
  have z0 := h.stop ok m0 (cellOf 0) (cellOf 4) 209 28 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z1 := h.stop ok m0 (cellOf 8) (cellOf 3) 296 34 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z2 := h.stop ok m0 (cellOf 1) (cellOf 2) 6 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z3 := h.stop ok m1 (cellOf 4) (cellOf 8) 304 34 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z4 := h.stop ok m1 (cellOf 3) (cellOf 1) 202 28 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have z5 := h.stop ok m1 (cellOf 0) (cellOf 2) 5 1 (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag PoleFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel) (by unfold CellFlag marked; decide +kernel)
  have env : Env6 (tripleOf 567) (cellOf 0) (cellOf 4) (cellOf 8) (cellOf 3) (cellOf 1) (cellOf 2) := (by unfold Env6; decide +kernel)
  rcases h.eight env (by decide +kernel) z0 z1 z2 with
    (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)|(⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨567081423,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨567031428,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse b,h.reverse c⟩⟩
  · exact ⟨567031824,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact ⟨567012834,by decide,h.code _ (by unfold relationOf edgeOf; decide +kernel) ⟨a,h.reverse c,h.reverse b⟩⟩
  · exact (z4 c).elim
  · exact (z3 b).elim
  · exact (z5 a).elim
  · exact (z5 a).elim
end Octagon
namespace Octagon
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
theorem claimrow34152678 (h : Ground c i j r p q) : stateCount G r p q 34152678 = stateCount G r p q 257013846 := by
  have l : Resolved 34 (Separates (tripleOf 34) (tripleOf 257)) [34152678] :=
    splitRow catalog034.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 257 (Separates (tripleOf 257) (tripleOf 34)) [257013846] :=
    splitRow catalog257.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog034.1 catalog257.1 l k
theorem claimrow68152437 (h : Ground c i j r p q) : stateCount G r p q 68152437 = stateCount G r p q 257013846 := by
  have l : Resolved 68 (Separates (tripleOf 68) (tripleOf 257)) [68152437] :=
    splitRow catalog068.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 257 (Separates (tripleOf 257) (tripleOf 68)) [257013846] :=
    splitRow catalog257.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog068.1 catalog257.1 l k
theorem claimrow134072856 (h : Ground c i j r p q) : stateCount G r p q 134072856 = stateCount G r p q 257013846 := by
  have l : Resolved 134 (Separates (tripleOf 134) (tripleOf 257)) [134072856] :=
    splitRow catalog134.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 257 (Separates (tripleOf 257) (tripleOf 134)) [257013846] :=
    splitRow catalog257.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog134.1 catalog257.1 l k
theorem claimrow168023547 (h : Ground c i j r p q) : stateCount G r p q 168023547 = stateCount G r p q 257013846 := by
  have l : Resolved 168 (Separates (tripleOf 168) (tripleOf 257)) [168023547] :=
    splitRow catalog168.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 257 (Separates (tripleOf 257) (tripleOf 168)) [257013846] :=
    splitRow catalog257.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog168.1 catalog257.1 l k
theorem claimrow128053746 (h : Ground c i j r p q) : stateCount G r p q 128053746 = stateCount G r p q 34152678 := by
  have l : Resolved 128 (Separates (tripleOf 128) (tripleOf 34)) [128053746] :=
    splitRow catalog128.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 34 (Separates (tripleOf 34) (tripleOf 128)) [34152678] :=
    splitRow catalog034.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog128.1 catalog034.1 l k
theorem claimrow567081423 (h : Ground c i j r p q) : stateCount G r p q 567081423 = stateCount G r p q 34152678 := by
  have l : Resolved 567 (Separates (tripleOf 567) (tripleOf 34)) [567081423] :=
    splitRow catalog567.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 34 (Separates (tripleOf 34) (tripleOf 567)) [34152678] :=
    splitRow catalog034.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog567.1 catalog034.1 l k
theorem claimrow123074658 (h : Ground c i j r p q) : stateCount G r p q 123074658 = stateCount G r p q 68152437 := by
  have l : Resolved 123 (Separates (tripleOf 123) (tripleOf 68)) [123074658] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 68 (Separates (tripleOf 68) (tripleOf 123)) [68152437] :=
    splitRow catalog068.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog123.1 catalog068.1 l k
theorem claimrow457021638 (h : Ground c i j r p q) : stateCount G r p q 457021638 = stateCount G r p q 68152437 := by
  have l : Resolved 457 (Separates (tripleOf 457) (tripleOf 68)) [457021638] :=
    splitRow catalog457.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 68 (Separates (tripleOf 68) (tripleOf 457)) [68152437] :=
    splitRow catalog068.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog457.1 catalog068.1 l k
theorem claimrow58123647 (h : Ground c i j r p q) : stateCount G r p q 58123647 = stateCount G r p q 134072856 := by
  have l : Resolved 58 (Separates (tripleOf 58) (tripleOf 134)) [58123647] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 134 (Separates (tripleOf 134) (tripleOf 58)) [134072856] :=
    splitRow catalog134.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog058.1 catalog134.1 l k
theorem claimrow267031548 (h : Ground c i j r p q) : stateCount G r p q 267031548 = stateCount G r p q 134072856 := by
  have l : Resolved 267 (Separates (tripleOf 267) (tripleOf 134)) [267031548] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 134 (Separates (tripleOf 134) (tripleOf 267)) [134072856] :=
    splitRow catalog134.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog267.1 catalog134.1 l k
theorem claimrow37124856 (h : Ground c i j r p q) : stateCount G r p q 37124856 = stateCount G r p q 168023547 := by
  have l : Resolved 37 (Separates (tripleOf 37) (tripleOf 168)) [37124856] :=
    splitRow catalog037.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 168 (Separates (tripleOf 168) (tripleOf 37)) [168023547] :=
    splitRow catalog168.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog037.1 catalog168.1 l k
theorem claimrow245081367 (h : Ground c i j r p q) : stateCount G r p q 245081367 = stateCount G r p q 168023547 := by
  have l : Resolved 245 (Separates (tripleOf 245) (tripleOf 168)) [245081367] :=
    splitRow catalog245.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 168 (Separates (tripleOf 168) (tripleOf 245)) [168023547] :=
    splitRow catalog168.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog245.1 catalog168.1 l k
theorem claimrow47152368 (h : Ground c i j r p q) : stateCount G r p q 47152368 = stateCount G r p q 128053746 := by
  have l : Resolved 47 (Separates (tripleOf 47) (tripleOf 128)) [47152368] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 128 (Separates (tripleOf 128) (tripleOf 47)) [128053746] :=
    splitRow catalog128.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog047.1 catalog128.1 l k
theorem claimrow356081724 (h : Ground c i j r p q) : stateCount G r p q 356081724 = stateCount G r p q 128053746 := by
  have l : Resolved 356 (Separates (tripleOf 356) (tripleOf 128)) [356081724] :=
    splitRow catalog356.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 128 (Separates (tripleOf 128) (tripleOf 356)) [128053746] :=
    splitRow catalog128.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog356.1 catalog128.1 l k
theorem claimrow13274658 (h : Ground c i j r p q) : stateCount G r p q 13274658 = stateCount G r p q 567081423 := by
  have l : Resolved 13 (Separates (tripleOf 13) (tripleOf 567)) [13274658] :=
    splitRow catalog013.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 567 (Separates (tripleOf 567) (tripleOf 13)) [567081423] :=
    splitRow catalog567.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog013.1 catalog567.1 l k
theorem claimrow248061735 (h : Ground c i j r p q) : stateCount G r p q 248061735 = stateCount G r p q 567081423 := by
  have l : Resolved 248 (Separates (tripleOf 248) (tripleOf 567)) [248061735] :=
    splitRow catalog248.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 567 (Separates (tripleOf 567) (tripleOf 248)) [567081423] :=
    splitRow catalog567.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog248.1 catalog567.1 l k
theorem claimrow56172834 (h : Ground c i j r p q) : stateCount G r p q 56172834 = stateCount G r p q 123074658 := by
  have l : Resolved 56 (Separates (tripleOf 56) (tripleOf 123)) [56172834] :=
    splitRow catalog056.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 123 (Separates (tripleOf 123) (tripleOf 56)) [123074658] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog056.1 catalog123.1 l k
theorem claimrow478031526 (h : Ground c i j r p q) : stateCount G r p q 478031526 = stateCount G r p q 123074658 := by
  have l : Resolved 478 (Separates (tripleOf 478) (tripleOf 123)) [478031526] :=
    splitRow catalog478.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 123 (Separates (tripleOf 123) (tripleOf 478)) [123074658] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog478.1 catalog123.1 l k
theorem claimrow18253467 (h : Ground c i j r p q) : stateCount G r p q 18253467 = stateCount G r p q 457021638 := by
  have l : Resolved 18 (Separates (tripleOf 18) (tripleOf 457)) [18253467] :=
    splitRow catalog018.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 457 (Separates (tripleOf 457) (tripleOf 18)) [457021638] :=
    splitRow catalog457.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog018.1 catalog457.1 l k
theorem claimrow236041578 (h : Ground c i j r p q) : stateCount G r p q 236041578 = stateCount G r p q 457021638 := by
  have l : Resolved 236 (Separates (tripleOf 236) (tripleOf 457)) [236041578] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 457 (Separates (tripleOf 457) (tripleOf 236)) [457021638] :=
    splitRow catalog457.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog236.1 catalog457.1 l k
theorem claimrow167042538 (h : Ground c i j r p q) : stateCount G r p q 167042538 = stateCount G r p q 58123647 := by
  have l : Resolved 167 (Separates (tripleOf 167) (tripleOf 58)) [167042538] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 58 (Separates (tripleOf 58) (tripleOf 167)) [58123647] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog167.1 catalog058.1 l k
theorem claimrow14235768 (h : Ground c i j r p q) : stateCount G r p q 14235768 = stateCount G r p q 267031548 := by
  have l : Resolved 14 (Separates (tripleOf 14) (tripleOf 267)) [14235768] :=
    splitRow catalog014.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 267 (Separates (tripleOf 267) (tripleOf 14)) [267031548] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog014.1 catalog267.1 l k
end Octagon
namespace Octagon
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
theorem claimrow358071624 (h : Ground c i j r p q) : stateCount G r p q 358071624 = stateCount G r p q 267031548 := by
  have l : Resolved 358 (Separates (tripleOf 358) (tripleOf 267)) [358071624] :=
    splitRow catalog358.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 267 (Separates (tripleOf 267) (tripleOf 358)) [267031548] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog358.1 catalog267.1 l k
theorem claimrow145062738 (h : Ground c i j r p q) : stateCount G r p q 145062738 = stateCount G r p q 37124856 := by
  have l : Resolved 145 (Separates (tripleOf 145) (tripleOf 37)) [145062738] :=
    splitRow catalog145.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 37 (Separates (tripleOf 37) (tripleOf 145)) [37124856] :=
    splitRow catalog037.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog145.1 catalog037.1 l k
theorem claimrow268041357 (h : Ground c i j r p q) : stateCount G r p q 268041357 = stateCount G r p q 37124856 := by
  have l : Resolved 268 (Separates (tripleOf 268) (tripleOf 37)) [268041357] :=
    splitRow catalog268.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 37 (Separates (tripleOf 37) (tripleOf 268)) [37124856] :=
    splitRow catalog037.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog268.1 catalog037.1 l k
theorem claimrow378051426 (h : Ground c i j r p q) : stateCount G r p q 378051426 = stateCount G r p q 245081367 := by
  have l : Resolved 378 (Separates (tripleOf 378) (tripleOf 245)) [378051426] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 245 (Separates (tripleOf 245) (tripleOf 378)) [245081367] :=
    splitRow catalog245.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog378.1 catalog245.1 l k
theorem claimrow126034578 (h : Ground c i j r p q) : stateCount G r p q 126034578 = stateCount G r p q 47152368 := by
  have l : Resolved 126 (Separates (tripleOf 126) (tripleOf 47)) [126034578] :=
    splitRow catalog126.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 47 (Separates (tripleOf 47) (tripleOf 126)) [47152368] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog126.1 catalog047.1 l k
theorem claimrow358012746 (h : Ground c i j r p q) : stateCount G r p q 358012746 = stateCount G r p q 47152368 := by
  have l : Resolved 358 (Separates (tripleOf 358) (tripleOf 47)) [358012746] :=
    splitRow catalog358.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 47 (Separates (tripleOf 47) (tripleOf 358)) [47152368] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog358.1 catalog047.1 l k
theorem claimrow27134658 (h : Ground c i j r p q) : stateCount G r p q 27134658 = stateCount G r p q 356081724 := by
  have l : Resolved 27 (Separates (tripleOf 27) (tripleOf 356)) [27134658] :=
    splitRow catalog027.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 356 (Separates (tripleOf 356) (tripleOf 27)) [356081724] :=
    splitRow catalog356.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog027.1 catalog356.1 l k
theorem claimrow148032567 (h : Ground c i j r p q) : stateCount G r p q 148032567 = stateCount G r p q 356081724 := by
  have l : Resolved 148 (Separates (tripleOf 148) (tripleOf 356)) [148032567] :=
    splitRow catalog148.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 356 (Separates (tripleOf 356) (tripleOf 148)) [356081724] :=
    splitRow catalog356.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog148.1 catalog356.1 l k
theorem claimrow256071834 (h : Ground c i j r p q) : stateCount G r p q 256071834 = stateCount G r p q 13274658 := by
  have l : Resolved 256 (Separates (tripleOf 256) (tripleOf 13)) [256071834] :=
    splitRow catalog256.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 13 (Separates (tripleOf 13) (tripleOf 256)) [13274658] :=
    splitRow catalog013.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog256.1 catalog013.1 l k
theorem claimrow478051623 (h : Ground c i j r p q) : stateCount G r p q 478051623 = stateCount G r p q 13274658 := by
  have l : Resolved 478 (Separates (tripleOf 478) (tripleOf 13)) [478051623] :=
    splitRow catalog478.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 13 (Separates (tripleOf 13) (tripleOf 478)) [13274658] :=
    splitRow catalog013.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog478.1 catalog013.1 l k
theorem claimrow15263847 (h : Ground c i j r p q) : stateCount G r p q 15263847 = stateCount G r p q 248061735 := by
  have l : Resolved 15 (Separates (tripleOf 15) (tripleOf 248)) [15263847] :=
    splitRow catalog015.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 248 (Separates (tripleOf 248) (tripleOf 15)) [248061735] :=
    splitRow catalog248.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog015.1 catalog248.1 l k
theorem claimrow367041825 (h : Ground c i j r p q) : stateCount G r p q 367041825 = stateCount G r p q 248061735 := by
  have l : Resolved 367 (Separates (tripleOf 367) (tripleOf 248)) [367041825] :=
    splitRow catalog367.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 248 (Separates (tripleOf 248) (tripleOf 367)) [248061735] :=
    splitRow catalog248.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog367.1 catalog248.1 l k
theorem claimrow124083657 (h : Ground c i j r p q) : stateCount G r p q 124083657 = stateCount G r p q 56172834 := by
  have l : Resolved 124 (Separates (tripleOf 124) (tripleOf 56)) [124083657] :=
    splitRow catalog124.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 56 (Separates (tripleOf 56) (tripleOf 124)) [56172834] :=
    splitRow catalog056.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog124.1 catalog056.1 l k
theorem claimrow378041625 (h : Ground c i j r p q) : stateCount G r p q 378041625 = stateCount G r p q 56172834 := by
  have l : Resolved 378 (Separates (tripleOf 378) (tripleOf 56)) [378041625] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 56 (Separates (tripleOf 56) (tripleOf 378)) [56172834] :=
    splitRow catalog056.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog378.1 catalog056.1 l k
theorem claimrow25183746 (h : Ground c i j r p q) : stateCount G r p q 25183746 = stateCount G r p q 478031526 := by
  have l : Resolved 25 (Separates (tripleOf 25) (tripleOf 478)) [25183746] :=
    splitRow catalog025.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 478 (Separates (tripleOf 478) (tripleOf 25)) [478031526] :=
    splitRow catalog478.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog025.1 catalog478.1 l k
theorem claimrow136082745 (h : Ground c i j r p q) : stateCount G r p q 136082745 = stateCount G r p q 478031526 := by
  have l : Resolved 136 (Separates (tripleOf 136) (tripleOf 478)) [136082745] :=
    splitRow catalog136.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 478 (Separates (tripleOf 478) (tripleOf 136)) [478031526] :=
    splitRow catalog478.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog136.1 catalog478.1 l k
theorem claimrow356071248 (h : Ground c i j r p q) : stateCount G r p q 356071248 = stateCount G r p q 18253467 := by
  have l : Resolved 356 (Separates (tripleOf 356) (tripleOf 18)) [356071248] :=
    splitRow catalog356.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 18 (Separates (tripleOf 18) (tripleOf 356)) [18253467] :=
    splitRow catalog018.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog356.1 catalog018.1 l k
theorem claimrow17243856 (h : Ground c i j r p q) : stateCount G r p q 17243856 = stateCount G r p q 236041578 := by
  have l : Resolved 17 (Separates (tripleOf 17) (tripleOf 236)) [17243856] :=
    splitRow catalog017.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 236 (Separates (tripleOf 236) (tripleOf 17)) [236041578] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog017.1 catalog236.1 l k
theorem claimrow458061327 (h : Ground c i j r p q) : stateCount G r p q 458061327 = stateCount G r p q 236041578 := by
  have l : Resolved 458 (Separates (tripleOf 458) (tripleOf 236)) [458061327] :=
    splitRow catalog458.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 236 (Separates (tripleOf 236) (tripleOf 458)) [236041578] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog458.1 catalog236.1 l k
theorem claimrow35182746 (h : Ground c i j r p q) : stateCount G r p q 35182746 = stateCount G r p q 167042538 := by
  have l : Resolved 35 (Separates (tripleOf 35) (tripleOf 167)) [35182746] :=
    splitRow catalog035.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 167 (Separates (tripleOf 167) (tripleOf 35)) [167042538] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog035.1 catalog167.1 l k
theorem claimrow248013756 (h : Ground c i j r p q) : stateCount G r p q 248013756 = stateCount G r p q 167042538 := by
  have l : Resolved 248 (Separates (tripleOf 248) (tripleOf 167)) [248013756] :=
    splitRow catalog248.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 167 (Separates (tripleOf 167) (tripleOf 248)) [167042538] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog248.1 catalog167.1 l k
theorem claimrow378061245 (h : Ground c i j r p q) : stateCount G r p q 378061245 = stateCount G r p q 14235768 := by
  have l : Resolved 378 (Separates (tripleOf 378) (tripleOf 14)) [378061245] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 14 (Separates (tripleOf 14) (tripleOf 378)) [14235768] :=
    splitRow catalog014.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog378.1 catalog014.1 l k
end Octagon
namespace Octagon
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
theorem claimrow46152378 (h : Ground c i j r p q) : stateCount G r p q 46152378 = stateCount G r p q 358071624 := by
  have l : Resolved 46 (Separates (tripleOf 46) (tripleOf 358)) [46152378] :=
    splitRow catalog046.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 358 (Separates (tripleOf 358) (tripleOf 46)) [358071624] :=
    splitRow catalog358.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog046.1 catalog358.1 l k
theorem claimrow127053648 (h : Ground c i j r p q) : stateCount G r p q 127053648 = stateCount G r p q 358071624 := by
  have l : Resolved 127 (Separates (tripleOf 127) (tripleOf 358)) [127053648] :=
    splitRow catalog127.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 358 (Separates (tripleOf 358) (tripleOf 127)) [358071624] :=
    splitRow catalog358.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog127.1 catalog358.1 l k
theorem claimrow78132546 (h : Ground c i j r p q) : stateCount G r p q 78132546 = stateCount G r p q 145062738 := by
  have l : Resolved 78 (Separates (tripleOf 78) (tripleOf 145)) [78132546] :=
    splitRow catalog078.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 145 (Separates (tripleOf 145) (tripleOf 78)) [145062738] :=
    splitRow catalog145.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog078.1 catalog145.1 l k
theorem claimrow236014758 (h : Ground c i j r p q) : stateCount G r p q 236014758 = stateCount G r p q 145062738 := by
  have l : Resolved 236 (Separates (tripleOf 236) (tripleOf 145)) [236014758] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 145 (Separates (tripleOf 145) (tripleOf 236)) [145062738] :=
    splitRow catalog145.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog236.1 catalog145.1 l k
theorem claimrow15273648 (h : Ground c i j r p q) : stateCount G r p q 15273648 = stateCount G r p q 268041357 := by
  have l : Resolved 15 (Separates (tripleOf 15) (tripleOf 268)) [15273648] :=
    splitRow catalog015.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 268 (Separates (tripleOf 268) (tripleOf 15)) [268041357] :=
    splitRow catalog268.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog015.1 catalog268.1 l k
theorem claimrow46172835 (h : Ground c i j r p q) : stateCount G r p q 46172835 = stateCount G r p q 378051426 := by
  have l : Resolved 46 (Separates (tripleOf 46) (tripleOf 378)) [46172835] :=
    splitRow catalog046.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 378 (Separates (tripleOf 378) (tripleOf 46)) [378051426] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog046.1 catalog378.1 l k
theorem claimrow125073648 (h : Ground c i j r p q) : stateCount G r p q 125073648 = stateCount G r p q 378051426 := by
  have l : Resolved 125 (Separates (tripleOf 125) (tripleOf 378)) [125073648] :=
    splitRow catalog125.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 378 (Separates (tripleOf 378) (tripleOf 125)) [378051426] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog125.1 catalog378.1 l k
theorem claimrow58132467 (h : Ground c i j r p q) : stateCount G r p q 58132467 = stateCount G r p q 126034578 := by
  have l : Resolved 58 (Separates (tripleOf 58) (tripleOf 126)) [58132467] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 126 (Separates (tripleOf 126) (tripleOf 58)) [126034578] :=
    splitRow catalog126.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog058.1 catalog126.1 l k
theorem claimrow167052348 (h : Ground c i j r p q) : stateCount G r p q 167052348 = stateCount G r p q 358012746 := by
  have l : Resolved 167 (Separates (tripleOf 167) (tripleOf 358)) [167052348] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 358 (Separates (tripleOf 358) (tripleOf 167)) [358012746] :=
    splitRow catalog358.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog167.1 catalog358.1 l k
theorem claimrow145082637 (h : Ground c i j r p q) : stateCount G r p q 145082637 = stateCount G r p q 27134658 := by
  have l : Resolved 145 (Separates (tripleOf 145) (tripleOf 27)) [145082637] :=
    splitRow catalog145.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 27 (Separates (tripleOf 27) (tripleOf 145)) [27134658] :=
    splitRow catalog027.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog145.1 catalog027.1 l k
theorem claimrow368041257 (h : Ground c i j r p q) : stateCount G r p q 368041257 = stateCount G r p q 27134658 := by
  have l : Resolved 368 (Separates (tripleOf 368) (tripleOf 27)) [368041257] :=
    splitRow catalog368.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 27 (Separates (tripleOf 27) (tripleOf 368)) [27134658] :=
    splitRow catalog027.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog368.1 catalog027.1 l k
theorem claimrow26153847 (h : Ground c i j r p q) : stateCount G r p q 26153847 = stateCount G r p q 148032567 := by
  have l : Resolved 26 (Separates (tripleOf 26) (tripleOf 148)) [26153847] :=
    splitRow catalog026.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 148 (Separates (tripleOf 148) (tripleOf 26)) [148032567] :=
    splitRow catalog148.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog026.1 catalog148.1 l k
theorem claimrow26183745 (h : Ground c i j r p q) : stateCount G r p q 26183745 = stateCount G r p q 478051623 := by
  have l : Resolved 26 (Separates (tripleOf 26) (tripleOf 478)) [26183745] :=
    splitRow catalog026.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 478 (Separates (tripleOf 478) (tripleOf 26)) [478051623] :=
    splitRow catalog478.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog026.1 catalog478.1 l k
theorem claimrow346081257 (h : Ground c i j r p q) : stateCount G r p q 346081257 = stateCount G r p q 15263847 := by
  have l : Resolved 346 (Separates (tripleOf 346) (tripleOf 15)) [346081257] :=
    splitRow catalog346.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 15 (Separates (tripleOf 15) (tripleOf 346)) [15263847] :=
    splitRow catalog015.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog346.1 catalog015.1 l k
theorem claimrow58162734 (h : Ground c i j r p q) : stateCount G r p q 58162734 = stateCount G r p q 367041825 := by
  have l : Resolved 58 (Separates (tripleOf 58) (tripleOf 367)) [58162734] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 367 (Separates (tripleOf 367) (tripleOf 58)) [367041825] :=
    splitRow catalog367.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog058.1 catalog367.1 l k
theorem claimrow37182645 (h : Ground c i j r p q) : stateCount G r p q 37182645 = stateCount G r p q 124083657 := by
  have l : Resolved 37 (Separates (tripleOf 37) (tripleOf 124)) [37182645] :=
    splitRow catalog037.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 124 (Separates (tripleOf 124) (tripleOf 37)) [124083657] :=
    splitRow catalog124.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog037.1 catalog124.1 l k
theorem claimrow145072368 (h : Ground c i j r p q) : stateCount G r p q 145072368 = stateCount G r p q 378041625 := by
  have l : Resolved 145 (Separates (tripleOf 145) (tripleOf 378)) [145072368] :=
    splitRow catalog145.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 378 (Separates (tripleOf 378) (tripleOf 145)) [378041625] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog145.1 catalog378.1 l k
theorem claimrow167082435 (h : Ground c i j r p q) : stateCount G r p q 167082435 = stateCount G r p q 25183746 := by
  have l : Resolved 167 (Separates (tripleOf 167) (tripleOf 25)) [167082435] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 25 (Separates (tripleOf 25) (tripleOf 167)) [25183746] :=
    splitRow catalog025.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog167.1 catalog025.1 l k
theorem claimrow348061527 (h : Ground c i j r p q) : stateCount G r p q 348061527 = stateCount G r p q 25183746 := by
  have l : Resolved 348 (Separates (tripleOf 348) (tripleOf 25)) [348061527] :=
    splitRow catalog348.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 25 (Separates (tripleOf 25) (tripleOf 348)) [25183746] :=
    splitRow catalog025.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog348.1 catalog025.1 l k
theorem claimrow178052346 (h : Ground c i j r p q) : stateCount G r p q 178052346 = stateCount G r p q 356071248 := by
  have l : Resolved 178 (Separates (tripleOf 178) (tripleOf 356)) [178052346] :=
    splitRow catalog178.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 356 (Separates (tripleOf 356) (tripleOf 178)) [356071248] :=
    splitRow catalog356.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog178.1 catalog356.1 l k
theorem claimrow235041867 (h : Ground c i j r p q) : stateCount G r p q 235041867 = stateCount G r p q 17243856 := by
  have l : Resolved 235 (Separates (tripleOf 235) (tripleOf 17)) [235041867] :=
    splitRow catalog235.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 17 (Separates (tripleOf 17) (tripleOf 235)) [17243856] :=
    splitRow catalog017.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog235.1 catalog017.1 l k
theorem claimrow468031527 (h : Ground c i j r p q) : stateCount G r p q 468031527 = stateCount G r p q 17243856 := by
  have l : Resolved 468 (Separates (tripleOf 468) (tripleOf 17)) [468031527] :=
    splitRow catalog468.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 17 (Separates (tripleOf 17) (tripleOf 468)) [17243856] :=
    splitRow catalog017.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog468.1 catalog017.1 l k
end Octagon
namespace Octagon
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
theorem claimrow37142568 (h : Ground c i j r p q) : stateCount G r p q 37142568 = stateCount G r p q 458061327 := by
  have l : Resolved 37 (Separates (tripleOf 37) (tripleOf 458)) [37142568] :=
    splitRow catalog037.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 458 (Separates (tripleOf 458) (tripleOf 37)) [458061327] :=
    splitRow catalog458.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog037.1 catalog458.1 l k
theorem claimrow126053847 (h : Ground c i j r p q) : stateCount G r p q 126053847 = stateCount G r p q 458061327 := by
  have l : Resolved 126 (Separates (tripleOf 126) (tripleOf 458)) [126053847] :=
    splitRow catalog126.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 458 (Separates (tripleOf 458) (tripleOf 126)) [458061327] :=
    splitRow catalog458.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog126.1 catalog458.1 l k
theorem claimrow126043758 (h : Ground c i j r p q) : stateCount G r p q 126043758 = stateCount G r p q 35182746 := by
  have l : Resolved 126 (Separates (tripleOf 126) (tripleOf 35)) [126043758] :=
    splitRow catalog126.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 35 (Separates (tripleOf 35) (tripleOf 126)) [35182746] :=
    splitRow catalog035.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog126.1 catalog035.1 l k
theorem claimrow478021356 (h : Ground c i j r p q) : stateCount G r p q 478021356 = stateCount G r p q 35182746 := by
  have l : Resolved 478 (Separates (tripleOf 478) (tripleOf 35)) [478021356] :=
    splitRow catalog478.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 35 (Separates (tripleOf 35) (tripleOf 478)) [35182746] :=
    splitRow catalog035.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog478.1 catalog035.1 l k
theorem claimrow67182345 (h : Ground c i j r p q) : stateCount G r p q 67182345 = stateCount G r p q 248013756 := by
  have l : Resolved 67 (Separates (tripleOf 67) (tripleOf 248)) [67182345] :=
    splitRow catalog067.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 248 (Separates (tripleOf 248) (tripleOf 67)) [248013756] :=
    splitRow catalog248.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog067.1 catalog248.1 l k
theorem claimrow25134867 (h : Ground c i j r p q) : stateCount G r p q 25134867 = stateCount G r p q 378061245 := by
  have l : Resolved 25 (Separates (tripleOf 25) (tripleOf 378)) [25134867] :=
    splitRow catalog025.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 378 (Separates (tripleOf 378) (tripleOf 25)) [378061245] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog025.1 catalog378.1 l k
theorem claimrow128073456 (h : Ground c i j r p q) : stateCount G r p q 128073456 = stateCount G r p q 46152378 := by
  have l : Resolved 128 (Separates (tripleOf 128) (tripleOf 46)) [128073456] :=
    splitRow catalog128.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 46 (Separates (tripleOf 46) (tripleOf 128)) [46152378] :=
    splitRow catalog046.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog128.1 catalog046.1 l k
theorem claimrow38142567 (h : Ground c i j r p q) : stateCount G r p q 38142567 = stateCount G r p q 127053648 := by
  have l : Resolved 38 (Separates (tripleOf 38) (tripleOf 127)) [38142567] :=
    splitRow catalog038.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 127 (Separates (tripleOf 127) (tripleOf 38)) [127053648] :=
    splitRow catalog127.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog038.1 catalog127.1 l k
theorem claimrow124053768 (h : Ground c i j r p q) : stateCount G r p q 124053768 = stateCount G r p q 78132546 := by
  have l : Resolved 124 (Separates (tripleOf 124) (tripleOf 78)) [124053768] :=
    splitRow catalog124.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 78 (Separates (tripleOf 78) (tripleOf 124)) [78132546] :=
    splitRow catalog078.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog124.1 catalog078.1 l k
theorem claimrow45162837 (h : Ground c i j r p q) : stateCount G r p q 45162837 = stateCount G r p q 236014758 := by
  have l : Resolved 45 (Separates (tripleOf 45) (tripleOf 236)) [45162837] :=
    splitRow catalog045.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 236 (Separates (tripleOf 236) (tripleOf 45)) [236014758] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog045.1 catalog236.1 l k
theorem claimrow238061745 (h : Ground c i j r p q) : stateCount G r p q 238061745 = stateCount G r p q 15273648 := by
  have l : Resolved 238 (Separates (tripleOf 238) (tripleOf 15)) [238061745] :=
    splitRow catalog238.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 15 (Separates (tripleOf 15) (tripleOf 238)) [15273648] :=
    splitRow catalog015.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog238.1 catalog015.1 l k
theorem claimrow123084756 (h : Ground c i j r p q) : stateCount G r p q 123084756 = stateCount G r p q 46172835 := by
  have l : Resolved 123 (Separates (tripleOf 123) (tripleOf 46)) [123084756] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 46 (Separates (tripleOf 46) (tripleOf 123)) [46172835] :=
    splitRow catalog046.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog123.1 catalog046.1 l k
theorem claimrow38162745 (h : Ground c i j r p q) : stateCount G r p q 38162745 = stateCount G r p q 125073648 := by
  have l : Resolved 38 (Separates (tripleOf 38) (tripleOf 125)) [38162745] :=
    splitRow catalog038.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 125 (Separates (tripleOf 125) (tripleOf 38)) [125073648] :=
    splitRow catalog125.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog038.1 catalog125.1 l k
theorem claimrow346071528 (h : Ground c i j r p q) : stateCount G r p q 346071528 = stateCount G r p q 58132467 := by
  have l : Resolved 346 (Separates (tripleOf 346) (tripleOf 58)) [346071528] :=
    splitRow catalog346.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 58 (Separates (tripleOf 58) (tripleOf 346)) [58132467] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog346.1 catalog058.1 l k
theorem claimrow38124657 (h : Ground c i j r p q) : stateCount G r p q 38124657 = stateCount G r p q 167052348 := by
  have l : Resolved 38 (Separates (tripleOf 38) (tripleOf 167)) [38124657] :=
    splitRow catalog038.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 167 (Separates (tripleOf 167) (tripleOf 38)) [167052348] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog038.1 catalog167.1 l k
theorem claimrow245061837 (h : Ground c i j r p q) : stateCount G r p q 245061837 = stateCount G r p q 167052348 := by
  have l : Resolved 245 (Separates (tripleOf 245) (tripleOf 167)) [245061837] :=
    splitRow catalog245.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 167 (Separates (tripleOf 167) (tripleOf 245)) [167052348] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog245.1 catalog167.1 l k
theorem claimrow67132548 (h : Ground c i j r p q) : stateCount G r p q 67132548 = stateCount G r p q 145082637 := by
  have l : Resolved 67 (Separates (tripleOf 67) (tripleOf 145)) [67132548] :=
    splitRow catalog067.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 145 (Separates (tripleOf 145) (tripleOf 67)) [145082637] :=
    splitRow catalog145.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog067.1 catalog145.1 l k
theorem claimrow15283467 (h : Ground c i j r p q) : stateCount G r p q 15283467 = stateCount G r p q 368041257 := by
  have l : Resolved 15 (Separates (tripleOf 15) (tripleOf 368)) [15283467] :=
    splitRow catalog015.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 368 (Separates (tripleOf 368) (tripleOf 15)) [368041257] :=
    splitRow catalog368.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog015.1 catalog368.1 l k
theorem claimrow458071623 (h : Ground c i j r p q) : stateCount G r p q 458071623 = stateCount G r p q 26153847 := by
  have l : Resolved 458 (Separates (tripleOf 458) (tripleOf 26)) [458071623] :=
    splitRow catalog458.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 26 (Separates (tripleOf 26) (tripleOf 458)) [26153847] :=
    splitRow catalog026.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog458.1 catalog026.1 l k
theorem claimrow348012567 (h : Ground c i j r p q) : stateCount G r p q 348012567 = stateCount G r p q 26183745 := by
  have l : Resolved 348 (Separates (tripleOf 348) (tripleOf 26)) [348012567] :=
    splitRow catalog348.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 26 (Separates (tripleOf 26) (tripleOf 348)) [26183745] :=
    splitRow catalog026.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog348.1 catalog026.1 l k
theorem claimrow27143568 (h : Ground c i j r p q) : stateCount G r p q 27143568 = stateCount G r p q 346081257 := by
  have l : Resolved 27 (Separates (tripleOf 27) (tripleOf 346)) [27143568] :=
    splitRow catalog027.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 346 (Separates (tripleOf 346) (tripleOf 27)) [346081257] :=
    splitRow catalog346.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog027.1 catalog346.1 l k
theorem claimrow158042367 (h : Ground c i j r p q) : stateCount G r p q 158042367 = stateCount G r p q 346081257 := by
  have l : Resolved 158 (Separates (tripleOf 158) (tripleOf 346)) [158042367] :=
    splitRow catalog158.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 346 (Separates (tripleOf 346) (tripleOf 158)) [346081257] :=
    splitRow catalog346.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog158.1 catalog346.1 l k
end Octagon
namespace Octagon
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
theorem claimrow123064578 (h : Ground c i j r p q) : stateCount G r p q 123064578 = stateCount G r p q 58162734 := by
  have l : Resolved 123 (Separates (tripleOf 123) (tripleOf 58)) [123064578] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 58 (Separates (tripleOf 58) (tripleOf 123)) [58162734] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog123.1 catalog058.1 l k
theorem claimrow467021538 (h : Ground c i j r p q) : stateCount G r p q 467021538 = stateCount G r p q 58162734 := by
  have l : Resolved 467 (Separates (tripleOf 467) (tripleOf 58)) [467021538] :=
    splitRow catalog467.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 58 (Separates (tripleOf 58) (tripleOf 467)) [58162734] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog467.1 catalog058.1 l k
theorem claimrow468021735 (h : Ground c i j r p q) : stateCount G r p q 468021735 = stateCount G r p q 37182645 := by
  have l : Resolved 468 (Separates (tripleOf 468) (tripleOf 37)) [468021735] :=
    splitRow catalog468.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 37 (Separates (tripleOf 37) (tripleOf 468)) [37182645] :=
    splitRow catalog037.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog468.1 catalog037.1 l k
theorem claimrow267013458 (h : Ground c i j r p q) : stateCount G r p q 267013458 = stateCount G r p q 145072368 := by
  have l : Resolved 267 (Separates (tripleOf 267) (tripleOf 145)) [267013458] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 145 (Separates (tripleOf 145) (tripleOf 267)) [145072368] :=
    splitRow catalog145.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog267.1 catalog145.1 l k
theorem claimrow45123678 (h : Ground c i j r p q) : stateCount G r p q 45123678 = stateCount G r p q 167082435 := by
  have l : Resolved 45 (Separates (tripleOf 45) (tripleOf 167)) [45123678] :=
    splitRow catalog045.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 167 (Separates (tripleOf 167) (tripleOf 45)) [167082435] :=
    splitRow catalog167.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog045.1 catalog167.1 l k
theorem claimrow256031478 (h : Ground c i j r p q) : stateCount G r p q 256031478 = stateCount G r p q 348061527 := by
  have l : Resolved 256 (Separates (tripleOf 256) (tripleOf 348)) [256031478] :=
    splitRow catalog256.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 348 (Separates (tripleOf 348) (tripleOf 256)) [348061527] :=
    splitRow catalog348.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog256.1 catalog348.1 l k
theorem claimrow256013748 (h : Ground c i j r p q) : stateCount G r p q 256013748 = stateCount G r p q 178052346 := by
  have l : Resolved 256 (Separates (tripleOf 256) (tripleOf 178)) [256013748] :=
    splitRow catalog256.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 178 (Separates (tripleOf 178) (tripleOf 256)) [178052346] :=
    splitRow catalog178.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog256.1 catalog178.1 l k
theorem claimrow78123645 (h : Ground c i j r p q) : stateCount G r p q 78123645 = stateCount G r p q 235041867 := by
  have l : Resolved 78 (Separates (tripleOf 78) (tripleOf 235)) [78123645] :=
    splitRow catalog078.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 235 (Separates (tripleOf 235) (tripleOf 78)) [235041867] :=
    splitRow catalog235.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog078.1 catalog235.1 l k
theorem claimrow25163847 (h : Ground c i j r p q) : stateCount G r p q 25163847 = stateCount G r p q 468031527 := by
  have l : Resolved 25 (Separates (tripleOf 25) (tripleOf 468)) [25163847] :=
    splitRow catalog025.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 468 (Separates (tripleOf 468) (tripleOf 25)) [468031527] :=
    splitRow catalog468.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog025.1 catalog468.1 l k
theorem claimrow236071845 (h : Ground c i j r p q) : stateCount G r p q 236071845 = stateCount G r p q 478021356 := by
  have l : Resolved 236 (Separates (tripleOf 236) (tripleOf 478)) [236071845] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 478 (Separates (tripleOf 478) (tripleOf 236)) [478021356] :=
    splitRow catalog478.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog236.1 catalog478.1 l k
theorem claimrow348051726 (h : Ground c i j r p q) : stateCount G r p q 348051726 = stateCount G r p q 67182345 := by
  have l : Resolved 348 (Separates (tripleOf 348) (tripleOf 67)) [348051726] :=
    splitRow catalog348.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 67 (Separates (tripleOf 67) (tripleOf 348)) [67182345] :=
    splitRow catalog067.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog348.1 catalog067.1 l k
theorem claimrow168032457 (h : Ground c i j r p q) : stateCount G r p q 168032457 = stateCount G r p q 25134867 := by
  have l : Resolved 168 (Separates (tripleOf 168) (tripleOf 25)) [168032457] :=
    splitRow catalog168.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 25 (Separates (tripleOf 25) (tripleOf 168)) [25134867] :=
    splitRow catalog025.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog168.1 catalog025.1 l k
theorem claimrow45172638 (h : Ground c i j r p q) : stateCount G r p q 45172638 = stateCount G r p q 128073456 := by
  have l : Resolved 45 (Separates (tripleOf 45) (tripleOf 128)) [45172638] :=
    splitRow catalog045.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 128 (Separates (tripleOf 128) (tripleOf 45)) [128073456] :=
    splitRow catalog128.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog045.1 catalog128.1 l k
theorem claimrow567012834 (h : Ground c i j r p q) : stateCount G r p q 567012834 = stateCount G r p q 124053768 := by
  have l : Resolved 567 (Separates (tripleOf 567) (tripleOf 124)) [567012834] :=
    splitRow catalog567.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 124 (Separates (tripleOf 124) (tripleOf 567)) [124053768] :=
    splitRow catalog124.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog567.1 catalog124.1 l k
theorem claimrow567031824 (h : Ground c i j r p q) : stateCount G r p q 567031824 = stateCount G r p q 238061745 := by
  have l : Resolved 567 (Separates (tripleOf 567) (tripleOf 238)) [567031824] :=
    splitRow catalog567.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 238 (Separates (tripleOf 238) (tripleOf 567)) [238061745] :=
    splitRow catalog238.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog567.1 catalog238.1 l k
theorem claimrow18234756 (h : Ground c i j r p q) : stateCount G r p q 18234756 = stateCount G r p q 346071528 := by
  have l : Resolved 18 (Separates (tripleOf 18) (tripleOf 346)) [18234756] :=
    splitRow catalog018.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 346 (Separates (tripleOf 346) (tripleOf 18)) [346071528] :=
    splitRow catalog346.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog018.1 catalog346.1 l k
theorem claimrow257031468 (h : Ground c i j r p q) : stateCount G r p q 257031468 = stateCount G r p q 346071528 := by
  have l : Resolved 257 (Separates (tripleOf 257) (tripleOf 346)) [257031468] :=
    splitRow catalog257.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 346 (Separates (tripleOf 346) (tripleOf 257)) [346071528] :=
    splitRow catalog346.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog257.1 catalog346.1 l k
theorem claimrow78142356 (h : Ground c i j r p q) : stateCount G r p q 78142356 = stateCount G r p q 245061837 := by
  have l : Resolved 78 (Separates (tripleOf 78) (tripleOf 245)) [78142356] :=
    splitRow catalog078.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 245 (Separates (tripleOf 245) (tripleOf 78)) [245061837] :=
    splitRow catalog245.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog078.1 catalog245.1 l k
theorem claimrow136024758 (h : Ground c i j r p q) : stateCount G r p q 136024758 = stateCount G r p q 245061837 := by
  have l : Resolved 136 (Separates (tripleOf 136) (tripleOf 245)) [136024758] :=
    splitRow catalog136.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 245 (Separates (tripleOf 245) (tripleOf 136)) [245061837] :=
    splitRow catalog245.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog136.1 catalog245.1 l k
theorem claimrow158023647 (h : Ground c i j r p q) : stateCount G r p q 158023647 = stateCount G r p q 67132548 := by
  have l : Resolved 158 (Separates (tripleOf 158) (tripleOf 67)) [158023647] :=
    splitRow catalog158.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 67 (Separates (tripleOf 67) (tripleOf 158)) [67132548] :=
    splitRow catalog067.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog158.1 catalog067.1 l k
theorem claimrow267051438 (h : Ground c i j r p q) : stateCount G r p q 267051438 = stateCount G r p q 458071623 := by
  have l : Resolved 267 (Separates (tripleOf 267) (tripleOf 458)) [267051438] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 458 (Separates (tripleOf 458) (tripleOf 267)) [458071623] :=
    splitRow catalog458.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog267.1 catalog458.1 l k
theorem claimrow136052478 (h : Ground c i j r p q) : stateCount G r p q 136052478 = stateCount G r p q 27143568 := by
  have l : Resolved 136 (Separates (tripleOf 136) (tripleOf 27)) [136052478] :=
    splitRow catalog136.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 27 (Separates (tripleOf 27) (tripleOf 136)) [27143568] :=
    splitRow catalog027.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog136.1 catalog027.1 l k
end Octagon
namespace Octagon
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
theorem claimrow47182635 (h : Ground c i j r p q) : stateCount G r p q 47182635 = stateCount G r p q 123064578 := by
  have l : Resolved 47 (Separates (tripleOf 47) (tripleOf 123)) [47182635] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 123 (Separates (tripleOf 123) (tripleOf 47)) [123064578] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog047.1 catalog123.1 l k
theorem claimrow18243657 (h : Ground c i j r p q) : stateCount G r p q 18243657 = stateCount G r p q 467021538 := by
  have l : Resolved 18 (Separates (tripleOf 18) (tripleOf 467)) [18243657] :=
    splitRow catalog018.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 467 (Separates (tripleOf 467) (tripleOf 18)) [467021538] :=
    splitRow catalog467.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog018.1 catalog467.1 l k
theorem claimrow257081634 (h : Ground c i j r p q) : stateCount G r p q 257081634 = stateCount G r p q 468021735 := by
  have l : Resolved 257 (Separates (tripleOf 257) (tripleOf 468)) [257081634] :=
    splitRow catalog257.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 468 (Separates (tripleOf 468) (tripleOf 257)) [468021735] :=
    splitRow catalog468.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog257.1 catalog468.1 l k
theorem claimrow148023756 (h : Ground c i j r p q) : stateCount G r p q 148023756 = stateCount G r p q 267013458 := by
  have l : Resolved 148 (Separates (tripleOf 148) (tripleOf 267)) [148023756] :=
    splitRow catalog148.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 267 (Separates (tripleOf 267) (tripleOf 148)) [267013458] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog148.1 catalog267.1 l k
theorem claimrow148072635 (h : Ground c i j r p q) : stateCount G r p q 148072635 = stateCount G r p q 25163847 := by
  have l : Resolved 148 (Separates (tripleOf 148) (tripleOf 25)) [148072635] :=
    splitRow catalog148.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 25 (Separates (tripleOf 25) (tripleOf 148)) [25163847] :=
    splitRow catalog025.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog148.1 catalog025.1 l k
theorem claimrow47123658 (h : Ground c i j r p q) : stateCount G r p q 47123658 = stateCount G r p q 168032457 := by
  have l : Resolved 47 (Separates (tripleOf 47) (tripleOf 168)) [47123658] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 168 (Separates (tripleOf 168) (tripleOf 47)) [168032457] :=
    splitRow catalog168.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog047.1 catalog168.1 l k
theorem claimrow158023467 (h : Ground c i j r p q) : stateCount G r p q 158023467 = stateCount G r p q 47123568 := by
  have l : Resolved 158 (Separates (tripleOf 158) (tripleOf 47)) [158023467] :=
    splitRow catalog158.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 47 (Separates (tripleOf 47) (tripleOf 158)) [47123568] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog158.1 catalog047.1 l k
theorem claimrow236014578 (h : Ground c i j r p q) : stateCount G r p q 236014578 = stateCount G r p q 47123568 := by
  have l : Resolved 236 (Separates (tripleOf 236) (tripleOf 47)) [236014578] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 47 (Separates (tripleOf 47) (tripleOf 236)) [47123568] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog236.1 catalog047.1 l k
theorem claimrow136024578 (h : Ground c i j r p q) : stateCount G r p q 136052478 + stateCount G r p q 136082745 + stateCount G r p q 136024578 = stateCount G r p q 47152368 + stateCount G r p q 47182635 + stateCount G r p q 47123568 := by
  have l : Resolved 136 (Separates (tripleOf 136) (tripleOf 47)) [136052478,136082745,136024578] :=
    splitRow catalog136.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 47 (Separates (tripleOf 47) (tripleOf 136)) [47152368,47182635,47123568] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog136.1 catalog047.1 l k
theorem claimrow256013478 (h : Ground c i j r p q) : stateCount G r p q 256013748 + stateCount G r p q 256031478 + stateCount G r p q 256013478 = stateCount G r p q 47123658 + stateCount G r p q 47152368 + stateCount G r p q 47123568 := by
  have l : Resolved 256 (Separates (tripleOf 256) (tripleOf 47)) [256013748,256031478,256013478] :=
    splitRow catalog256.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 47 (Separates (tripleOf 47) (tripleOf 256)) [47123658,47152368,47123568] :=
    splitRow catalog047.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog256.1 catalog047.1 l k
theorem claimrow37124568 (h : Ground c i j r p q) : stateCount G r p q 37124856 + stateCount G r p q 37142568 + stateCount G r p q 37124568 = stateCount G r p q 158023647 + stateCount G r p q 158042367 + stateCount G r p q 158023467 := by
  have l : Resolved 37 (Separates (tripleOf 37) (tripleOf 158)) [37124856,37142568,37124568] :=
    splitRow catalog037.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 158 (Separates (tripleOf 158) (tripleOf 37)) [158023647,158042367,158023467] :=
    splitRow catalog158.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog037.1 catalog158.1 l k
theorem claimrow58123467 (h : Ground c i j r p q) : stateCount G r p q 58132467 + stateCount G r p q 58162734 + stateCount G r p q 58123467 = stateCount G r p q 236041578 + stateCount G r p q 236071845 + stateCount G r p q 236014578 := by
  have l : Resolved 58 (Separates (tripleOf 58) (tripleOf 236)) [58132467,58162734,58123467] :=
    splitRow catalog058.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 236 (Separates (tripleOf 236) (tripleOf 58)) [236041578,236071845,236014578] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog058.1 catalog236.1 l k
theorem claimrow148023567 (h : Ground c i j r p q) : stateCount G r p q 148023756 + stateCount G r p q 148032567 + stateCount G r p q 148023567 = stateCount G r p q 236014758 + stateCount G r p q 236041578 + stateCount G r p q 236014578 := by
  have l : Resolved 148 (Separates (tripleOf 148) (tripleOf 236)) [148023756,148032567,148023567] :=
    splitRow catalog148.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 236 (Separates (tripleOf 236) (tripleOf 148)) [236014758,236041578,236014578] :=
    splitRow catalog236.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog148.1 catalog236.1 l k
theorem claimrow257013468 (h : Ground c i j r p q) : stateCount G r p q 257013846 + stateCount G r p q 257031468 + stateCount G r p q 257013468 = stateCount G r p q 136024758 + stateCount G r p q 136052478 + stateCount G r p q 136024578 := by
  have l : Resolved 257 (Separates (tripleOf 257) (tripleOf 136)) [257013846,257031468,257013468] :=
    splitRow catalog257.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 136 (Separates (tripleOf 136) (tripleOf 257)) [136024758,136052478,136024578] :=
    splitRow catalog136.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog257.1 catalog136.1 l k
theorem claimrow38124567 (h : Ground c i j r p q) : stateCount G r p q 38124657 + stateCount G r p q 38162745 + stateCount G r p q 38124567 = stateCount G r p q 256013748 + stateCount G r p q 256071834 + stateCount G r p q 256013478 := by
  have l : Resolved 38 (Separates (tripleOf 38) (tripleOf 256)) [38124657,38162745,38124567] :=
    splitRow catalog038.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 256 (Separates (tripleOf 256) (tripleOf 38)) [256013748,256071834,256013478] :=
    splitRow catalog256.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog038.1 catalog256.1 l k
theorem claimrow126034758 (h : Ground c i j r p q) : stateCount G r p q 126034758 = stateCount G r p q 45172836 := by
  have l : Resolved 126 (Separates (tripleOf 126) (tripleOf 45)) [126034758] :=
    splitRow catalog126.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 45 (Separates (tripleOf 45) (tripleOf 126)) [45172836] :=
    splitRow catalog045.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog126.1 catalog045.1 l k
theorem claimrow378061425 (h : Ground c i j r p q) : stateCount G r p q 378061425 = stateCount G r p q 45172836 := by
  have l : Resolved 378 (Separates (tripleOf 378) (tripleOf 45)) [378061425] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 45 (Separates (tripleOf 45) (tripleOf 378)) [45172836] :=
    splitRow catalog045.2 (firstDifferent (by decide +kernel) (noKeys)) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog378.1 catalog045.1 l k
theorem claimrow123064758 (h : Ground c i j r p q) : stateCount G r p q 123074658 + stateCount G r p q 123084756 + stateCount G r p q 123064758 = stateCount G r p q 45162837 + stateCount G r p q 45172638 + stateCount G r p q 45172836 := by
  have l : Resolved 123 (Separates (tripleOf 123) (tripleOf 45)) [123074658,123084756,123064758] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 45 (Separates (tripleOf 45) (tripleOf 123)) [45162837,45172638,45172836] :=
    splitRow catalog045.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog123.1 catalog045.1 l k
theorem claimrow267031458 (h : Ground c i j r p q) : stateCount G r p q 267013458 + stateCount G r p q 267031548 + stateCount G r p q 267031458 = stateCount G r p q 45123678 + stateCount G r p q 45162837 + stateCount G r p q 45172836 := by
  have l : Resolved 267 (Separates (tripleOf 267) (tripleOf 45)) [267013458,267031548,267031458] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 45 (Separates (tripleOf 45) (tripleOf 267)) [45123678,45162837,45172836] :=
    splitRow catalog045.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog267.1 catalog045.1 l k
theorem claimrow78142536 (h : Ground c i j r p q) : stateCount G r p q 78132546 + stateCount G r p q 78142356 + stateCount G r p q 78142536 = stateCount G r p q 126043758 + stateCount G r p q 126053847 + stateCount G r p q 126034758 := by
  have l : Resolved 78 (Separates (tripleOf 78) (tripleOf 126)) [78132546,78142356,78142536] :=
    splitRow catalog078.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 126 (Separates (tripleOf 126) (tripleOf 78)) [126043758,126053847,126034758] :=
    splitRow catalog126.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog078.1 catalog126.1 l k
theorem claimrow348061725 (h : Ground c i j r p q) : stateCount G r p q 348012567 + stateCount G r p q 348061527 + stateCount G r p q 348061725 = stateCount G r p q 126034578 + stateCount G r p q 126043758 + stateCount G r p q 126034758 := by
  have l : Resolved 348 (Separates (tripleOf 348) (tripleOf 126)) [348012567,348061527,348061725] :=
    splitRow catalog348.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 126 (Separates (tripleOf 126) (tripleOf 348)) [126034578,126043758,126034758] :=
    splitRow catalog126.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog348.1 catalog126.1 l k
theorem claimrow15283647 (h : Ground c i j r p q) : stateCount G r p q 15273648 + stateCount G r p q 15283467 + stateCount G r p q 15283647 = stateCount G r p q 378041625 + stateCount G r p q 378061245 + stateCount G r p q 378061425 := by
  have l : Resolved 15 (Separates (tripleOf 15) (tripleOf 378)) [15273648,15283467,15283647] :=
    splitRow catalog015.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 378 (Separates (tripleOf 378) (tripleOf 15)) [378041625,378061245,378061425] :=
    splitRow catalog378.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog015.1 catalog378.1 l k
end Octagon
namespace Octagon
open SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
theorem claimrow567031428 (h : Ground c i j r p q) : stateCount G r p q 567012834 + stateCount G r p q 567031824 + stateCount G r p q 567031428 = stateCount G r p q 123064578 + stateCount G r p q 123074658 + stateCount G r p q 123064758 := by
  have l : Resolved 567 (Separates (tripleOf 567) (tripleOf 123)) [567012834,567031824,567031428] :=
    splitRow catalog567.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 123 (Separates (tripleOf 123) (tripleOf 567)) [123064578,123074658,123064758] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog567.1 catalog123.1 l k
theorem claimrow18253647 (h : Ground c i j r p q) : stateCount G r p q 18234756 + stateCount G r p q 18243657 + stateCount G r p q 18253647 = stateCount G r p q 267031548 + stateCount G r p q 267051438 + stateCount G r p q 267031458 := by
  have l : Resolved 18 (Separates (tripleOf 18) (tripleOf 267)) [18234756,18243657,18253647] :=
    splitRow catalog018.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 267 (Separates (tripleOf 267) (tripleOf 18)) [267031548,267051438,267031458] :=
    splitRow catalog267.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog018.1 catalog267.1 l k
theorem claimtotal015 (h : Ground c i j r p q) : total G r p q 15 = stateCount G r p q 15263847 + stateCount G r p q 15273648 + stateCount G r p q 15283467 + stateCount G r p q 15283647 := by
  have d : Resolved 15 (fun _ => True) [15263847,15273648,15283467,15283647] :=
    allRow catalog015.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal018 (h : Ground c i j r p q) : total G r p q 18 = stateCount G r p q 18234756 + stateCount G r p q 18243657 + stateCount G r p q 18253467 + stateCount G r p q 18253647 := by
  have d : Resolved 18 (fun _ => True) [18234756,18243657,18253467,18253647] :=
    allRow catalog018.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal037 (h : Ground c i j r p q) : total G r p q 37 = stateCount G r p q 37124856 + stateCount G r p q 37142568 + stateCount G r p q 37182645 + stateCount G r p q 37124568 := by
  have d : Resolved 37 (fun _ => True) [37124856,37142568,37182645,37124568] :=
    allRow catalog037.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal038 (h : Ground c i j r p q) : total G r p q 38 = stateCount G r p q 38124657 + stateCount G r p q 38142567 + stateCount G r p q 38162745 + stateCount G r p q 38124567 := by
  have d : Resolved 38 (fun _ => True) [38124657,38142567,38162745,38124567] :=
    allRow catalog038.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal045 (h : Ground c i j r p q) : total G r p q 45 = stateCount G r p q 45123678 + stateCount G r p q 45162837 + stateCount G r p q 45172638 + stateCount G r p q 45172836 := by
  have d : Resolved 45 (fun _ => True) [45123678,45162837,45172638,45172836] :=
    allRow catalog045.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal047 (h : Ground c i j r p q) : total G r p q 47 = stateCount G r p q 47123658 + stateCount G r p q 47152368 + stateCount G r p q 47182635 + stateCount G r p q 47123568 := by
  have d : Resolved 47 (fun _ => True) [47123658,47152368,47182635,47123568] :=
    allRow catalog047.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal058 (h : Ground c i j r p q) : total G r p q 58 = stateCount G r p q 58123647 + stateCount G r p q 58132467 + stateCount G r p q 58162734 + stateCount G r p q 58123467 := by
  have d : Resolved 58 (fun _ => True) [58123647,58132467,58162734,58123467] :=
    allRow catalog058.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal078 (h : Ground c i j r p q) : total G r p q 78 = stateCount G r p q 78123645 + stateCount G r p q 78132546 + stateCount G r p q 78142356 + stateCount G r p q 78142536 := by
  have d : Resolved 78 (fun _ => True) [78123645,78132546,78142356,78142536] :=
    allRow catalog078.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal123 (h : Ground c i j r p q) : total G r p q 123 = stateCount G r p q 123064578 + stateCount G r p q 123074658 + stateCount G r p q 123084756 + stateCount G r p q 123064758 := by
  have d : Resolved 123 (fun _ => True) [123064578,123074658,123084756,123064758] :=
    allRow catalog123.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal136 (h : Ground c i j r p q) : total G r p q 136 = stateCount G r p q 136024758 + stateCount G r p q 136052478 + stateCount G r p q 136082745 + stateCount G r p q 136024578 := by
  have d : Resolved 136 (fun _ => True) [136024758,136052478,136082745,136024578] :=
    allRow catalog136.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal148 (h : Ground c i j r p q) : total G r p q 148 = stateCount G r p q 148023756 + stateCount G r p q 148032567 + stateCount G r p q 148072635 + stateCount G r p q 148023567 := by
  have d : Resolved 148 (fun _ => True) [148023756,148032567,148072635,148023567] :=
    allRow catalog148.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal257 (h : Ground c i j r p q) : total G r p q 257 = stateCount G r p q 257013846 + stateCount G r p q 257031468 + stateCount G r p q 257081634 + stateCount G r p q 257013468 := by
  have d : Resolved 257 (fun _ => True) [257013846,257031468,257081634,257013468] :=
    allRow catalog257.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal348 (h : Ground c i j r p q) : total G r p q 348 = stateCount G r p q 348012567 + stateCount G r p q 348051726 + stateCount G r p q 348061527 + stateCount G r p q 348061725 := by
  have d : Resolved 348 (fun _ => True) [348012567,348051726,348061527,348061725] :=
    allRow catalog348.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimtotal567 (h : Ground c i j r p q) : total G r p q 567 = stateCount G r p q 567012834 + stateCount G r p q 567031824 + stateCount G r p q 567081423 + stateCount G r p q 567031428 := by
  have d : Resolved 567 (fun _ => True) [567012834,567031824,567081423,567031428] :=
    allRow catalog567.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimp048 (h : Ground c i j r p q) : stateCount G r p q 48123567 + stateCount G r p q 48123756 + stateCount G r p q 48152367 + stateCount G r p q 48172356 = stateCount G r p q 136024758 + stateCount G r p q 136052478 + stateCount G r p q 136024578 := by
  have l : Resolved 48 (Separates (tripleOf 48) (tripleOf 136)) [48123567,48123756,48152367,48172356] :=
    splitRow catalog048.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 136 (Separates (tripleOf 136) (tripleOf 48)) [136024758,136052478,136024578] :=
    splitRow catalog136.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog048.1 catalog136.1 l k
theorem claimq048 (h : Ground c i j r p q) : stateCount G r p q 48152736 + stateCount G r p q 48162537 + stateCount G r p q 48162735 + stateCount G r p q 48172536 = stateCount G r p q 123064578 + stateCount G r p q 123074658 + stateCount G r p q 123064758 := by
  have l : Resolved 48 (Separates (tripleOf 48) (tripleOf 123)) [48152736,48162537,48162735,48172536] :=
    splitRow catalog048.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 123 (Separates (tripleOf 123) (tripleOf 48)) [123064578,123074658,123064758] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog048.1 catalog123.1 l k
theorem claimtotal048 (h : Ground c i j r p q) : total G r p q 48 = (stateCount G r p q 48123567 + stateCount G r p q 48123756 + stateCount G r p q 48152367 + stateCount G r p q 48172356) + (stateCount G r p q 48152736 + stateCount G r p q 48162537 + stateCount G r p q 48162735 + stateCount G r p q 48172536) := by
  have d : Resolved 48 (fun _ => True) [48123567,48123756,48152367,48172356,48152736,48162537,48162735,48172536] :=
    allRow catalog048.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
theorem claimp057 (h : Ground c i j r p q) : stateCount G r p q 57123468 + stateCount G r p q 57123846 + stateCount G r p q 57132468 + stateCount G r p q 57132846 = stateCount G r p q 148023756 + stateCount G r p q 148032567 + stateCount G r p q 148023567 := by
  have l : Resolved 57 (Separates (tripleOf 57) (tripleOf 148)) [57123468,57123846,57132468,57132846] :=
    splitRow catalog057.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 148 (Separates (tripleOf 148) (tripleOf 57)) [148023756,148032567,148023567] :=
    splitRow catalog148.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog057.1 catalog148.1 l k
theorem claimq057 (h : Ground c i j r p q) : stateCount G r p q 57142638 + stateCount G r p q 57142836 + stateCount G r p q 57182436 + stateCount G r p q 57182634 = stateCount G r p q 123064578 + stateCount G r p q 123084756 + stateCount G r p q 123064758 := by
  have l : Resolved 57 (Separates (tripleOf 57) (tripleOf 123)) [57142638,57142836,57182436,57182634] :=
    splitRow catalog057.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  have k : Resolved 123 (Separates (tripleOf 123) (tripleOf 57)) [123064578,123084756,123064758] :=
    splitRow catalog123.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys)))) (by decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel) (by unfold SplitKey tripKeys Perm6; decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.equate catalog057.1 catalog123.1 l k
theorem claimtotal057 (h : Ground c i j r p q) : total G r p q 57 = (stateCount G r p q 57123468 + stateCount G r p q 57123846 + stateCount G r p q 57132468 + stateCount G r p q 57132846) + (stateCount G r p q 57142638 + stateCount G r p q 57142836 + stateCount G r p q 57182436 + stateCount G r p q 57182634) := by
  have d : Resolved 57 (fun _ => True) [57123468,57123846,57132468,57132846,57142638,57142836,57182436,57182634] :=
    allRow catalog057.2 (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (firstDifferent (by decide +kernel) (noKeys))))))))) (by decide +kernel) (by decide +kernel)
  simpa only [addKeys,Nat.add_zero,Nat.add_assoc] using h.collect d
end Octagon
namespace Octagon
theorem gridTable : TableGoal := by
  intro n G c r p q i j h
  exact ⟨claimrow34152678 h,
    claimrow68152437 h,
    claimrow134072856 h,
    claimrow168023547 h,
    claimrow128053746 h,
    claimrow567081423 h,
    claimrow123074658 h,
    claimrow457021638 h,
    claimrow58123647 h,
    claimrow267031548 h,
    claimrow37124856 h,
    claimrow245081367 h,
    claimrow47152368 h,
    claimrow356081724 h,
    claimrow13274658 h,
    claimrow248061735 h,
    claimrow56172834 h,
    claimrow478031526 h,
    claimrow18253467 h,
    claimrow236041578 h,
    claimrow167042538 h,
    claimrow14235768 h,
    claimrow358071624 h,
    claimrow145062738 h,
    claimrow268041357 h,
    claimrow378051426 h,
    claimrow126034578 h,
    claimrow358012746 h,
    claimrow27134658 h,
    claimrow148032567 h,
    claimrow256071834 h,
    claimrow478051623 h,
    claimrow15263847 h,
    claimrow367041825 h,
    claimrow124083657 h,
    claimrow378041625 h,
    claimrow25183746 h,
    claimrow136082745 h,
    claimrow356071248 h,
    claimrow17243856 h,
    claimrow458061327 h,
    claimrow35182746 h,
    claimrow248013756 h,
    claimrow378061245 h,
    claimrow46152378 h,
    claimrow127053648 h,
    claimrow78132546 h,
    claimrow236014758 h,
    claimrow15273648 h,
    claimrow46172835 h,
    claimrow125073648 h,
    claimrow58132467 h,
    claimrow167052348 h,
    claimrow145082637 h,
    claimrow368041257 h,
    claimrow26153847 h,
    claimrow26183745 h,
    claimrow346081257 h,
    claimrow58162734 h,
    claimrow37182645 h,
    claimrow145072368 h,
    claimrow167082435 h,
    claimrow348061527 h,
    claimrow178052346 h,
    claimrow235041867 h,
    claimrow468031527 h,
    claimrow37142568 h,
    claimrow126053847 h,
    claimrow126043758 h,
    claimrow478021356 h,
    claimrow67182345 h,
    claimrow25134867 h,
    claimrow128073456 h,
    claimrow38142567 h,
    claimrow124053768 h,
    claimrow45162837 h,
    claimrow238061745 h,
    claimrow123084756 h,
    claimrow38162745 h,
    claimrow346071528 h,
    claimrow38124657 h,
    claimrow245061837 h,
    claimrow67132548 h,
    claimrow15283467 h,
    claimrow458071623 h,
    claimrow348012567 h,
    claimrow27143568 h,
    claimrow158042367 h,
    claimrow123064578 h,
    claimrow467021538 h,
    claimrow468021735 h,
    claimrow267013458 h,
    claimrow45123678 h,
    claimrow256031478 h,
    claimrow256013748 h,
    claimrow78123645 h,
    claimrow25163847 h,
    claimrow236071845 h,
    claimrow348051726 h,
    claimrow168032457 h,
    claimrow45172638 h,
    claimrow567012834 h,
    claimrow567031824 h,
    claimrow18234756 h,
    claimrow257031468 h,
    claimrow78142356 h,
    claimrow136024758 h,
    claimrow158023647 h,
    claimrow267051438 h,
    claimrow136052478 h,
    claimrow47182635 h,
    claimrow18243657 h,
    claimrow257081634 h,
    claimrow148023756 h,
    claimrow148072635 h,
    claimrow47123658 h,
    claimrow158023467 h,
    claimrow236014578 h,
    claimrow136024578 h,
    claimrow256013478 h,
    claimrow37124568 h,
    claimrow58123467 h,
    claimrow148023567 h,
    claimrow257013468 h,
    claimrow38124567 h,
    claimrow126034758 h,
    claimrow378061425 h,
    claimrow123064758 h,
    claimrow267031458 h,
    claimrow78142536 h,
    claimrow348061725 h,
    claimrow15283647 h,
    claimrow567031428 h,
    claimrow18253647 h,
    claimtotal015 h,
    claimtotal018 h,
    claimtotal037 h,
    claimtotal038 h,
    claimtotal045 h,
    claimtotal047 h,
    claimtotal058 h,
    claimtotal078 h,
    claimtotal123 h,
    claimtotal136 h,
    claimtotal148 h,
    claimtotal257 h,
    claimtotal348 h,
    claimtotal567 h,
    claimp048 h,
    claimq048 h,
    claimtotal048 h,
    claimp057 h,
    claimq057 h,
    claimtotal057 h⟩
end Octagon

-- FullSign
namespace Rectangle
open Equiv Equiv.Perm
variable {X Y : Type} [Fintype X] [DecidableEq X]
def Independent (p q r s : X ≃ Y) : Prop :=
  ∀ x, (p x = q x ∧ r x = s x) ∨ (p x = r x ∧ q x = s x)
omit [Fintype X] [DecidableEq X] in
lemma same_change {p q r s : X ≃ Y} (h : Independent p q r s) :
    p.trans q.symm = r.trans s.symm := by
  ext x
  change q.symm (p x) = s.symm (r x)
  rcases h x with ⟨pq,rs⟩|⟨pr,_⟩
  · rw [pq,rs];simp
  apply s.injective
  rw [apply_symm_apply]
  rcases h (q.symm (p x)) with ⟨a,b⟩|⟨_,b⟩
  · have eq : q.symm (p x) = x := p.injective (a.trans (apply_symm_apply _ _))
    rw [eq] at b
    rw [eq,b]
  rw [← b,apply_symm_apply,pr]
def rel (p m : X ≃ Y) := sign (p.trans m.symm : Perm X)
lemma ratio (p q m : X ≃ Y) : rel p m = rel q m * rel p q := by
  have eq : (p.trans m.symm : Perm X) = (q.trans m.symm : Perm X) * (p.trans q.symm : Perm X) := by
    ext x; simp
  unfold rel
  rw [eq,map_mul]
lemma square {p q r s : X ≃ Y} (h : Independent p q r s) (m : X ≃ Y) :
    rel p m * rel s m = rel q m * rel r m := by
  have e : rel p q = rel r s := congrArg sign (same_change h)
  rw [ratio p q m,ratio r s m,e]
  ac_rfl
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev Slots (V : Type) := Fin 3 ⊕ V
variable {K : Type}
def close (p m : K ⊕ V ≃ Y) (t : Perm K) : Perm (K ⊕ V) :=
  (p.trans m.symm : Perm (K ⊕ V)) * (Equiv.Perm.sumCongr t (1 : Perm V))
def Joined (p m : K ⊕ V ≃ Y) (t : Perm K) : Prop :=
  (∀ x, close p m t x ≠ x) ∧ ∀ x y, (close p m t).SameCycle x y
def Paths (p m : K ⊕ V ≃ Y) (σ : Perm K) : Prop :=
  ∀ P : K ⊕ V → Prop, (∀ v, P (Sum.inr v) ↔ P (m.symm (p (Sum.inr v)))) →
    (∀ i, P (Sum.inl i) ↔ P (m.symm (p (Sum.inl (σ i))))) ∧
    ((∀ i, P (Sum.inl i)) → ∀ x, P x)
omit [Fintype V] [DecidableEq V] in
theorem join_paths [Nontrivial K] {p m : K ⊕ V ≃ Y} {σ ρ : Perm K}
    (paths : Paths p m σ)
    (cycle : ∀ P : K → Prop, (∀ i, P i ↔ P (ρ i)) → ∀ i, P i → ∀ j, P j) :
    Joined p m (σ * ρ) := by
  let f := close p m (σ * ρ)
  let k := Classical.arbitrary K
  let P := f.SameCycle (Sum.inl k)
  have step (x) : P x ↔ P (f x) := sameCycle_apply_right.symm
  obtain ⟨paired,all⟩ := paths P (fun v => step (Sum.inr v))
  have slot (i : K) : P (Sum.inl i) ↔ P (Sum.inl (ρ i)) :=
    (step (Sum.inl i)).trans (paired (ρ i)).symm
  have full := all (cycle (fun i => P (Sum.inl i)) slot k (SameCycle.refl _ _))
  have conn (x y) : f.SameCycle x y := (full x).symm.trans (full y)
  refine ⟨fun x hx => ?_,conn⟩
  obtain ⟨y,hy⟩ := exists_ne k
  have t := (conn x (Sum.inl k)).eq_of_left hx
  exact hy (Sum.inl.inj (((conn x (Sum.inl y)).eq_of_left hx).symm.trans t))
variable [Fintype K] [DecidableEq K] [Nonempty K]
lemma closed_sign {p m : K ⊕ V ≃ Y} {t : Perm K} (h : Joined p m t) :
    sign t * rel p m = -(-1 : ℤˣ) ^ Fintype.card (K ⊕ V) := by
  have cyc : (close p m t).IsCycle := by
    rw [isCycle_iff_sameCycle (h.1 (Sum.inl (Classical.arbitrary K)))]
    intro x; exact ⟨fun _ => h.1 x, fun _ => h.2 _ _⟩
  have full : (close p m t).support = Finset.univ := by
    ext x
    simp [mem_support,h.1 x]
  have z := cyc.sign
  rw [full,Finset.card_univ] at z
  simpa only [close,map_mul,sign_sumCongr,map_one,mul_one,one_mul,rel,mul_comm] using z
theorem signs {p q r s m : K ⊕ V ≃ Y} {a b c d : Perm K}
    (rect : Independent p q r s) (hp : Joined p m a) (hq : Joined q m b)
    (hr : Joined r m c) (hs : Joined s m d) :
    sign a * sign d = sign b * sign c := by
  apply mul_right_cancel (b := rel p m * rel s m)
  calc
    _ = (sign a * rel p m) * (sign d * rel s m) := by ac_rfl
    _ = (sign b * rel q m) * (sign c * rel r m) := by
      rw [closed_sign hp,closed_sign hs,closed_sign hq,closed_sign hr]
    _ = sign b * sign c * (rel p m * rel s m) := by rw [square rect m]; ac_rfl
theorem path_signs [Nontrivial K] {p q r s m : K ⊕ V ≃ Y} {a b c d : Perm K}
    (ρ : Perm K)
    (cycle : ∀ P : K → Prop, (∀ i, P i ↔ P (ρ i)) → ∀ i, P i → ∀ j, P j)
    (rect : Independent p q r s) (hp : Paths p m a) (hq : Paths q m b)
    (hr : Paths r m c) (hs : Paths s m d) :
    sign a * sign d = sign b * sign c := by
  have e := signs rect (join_paths hp cycle) (join_paths hq cycle)
    (join_paths hr cycle) (join_paths hs cycle)
  simp only [map_mul] at e
  apply mul_right_cancel (b := sign ρ * sign ρ)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using e
end Rectangle
namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {i : Fin 2} {D : Finset (Fin n)} {q p : Cell → Fin n} {m : MapV n}
abbrev Dark (c : G.Coloring (Fin 2)) (i : Fin 2) (D : Finset (Fin n)) :=
  {x : Fin n // x ∈ D ∧ c x ≠ i}
abbrev Light (c : G.Coloring (Fin 2)) (i : Fin 2) (D : Finset (Fin n)) :=
  {x : Fin n // x ∈ D ∧ c x = i}
abbrev Complete (c : G.Coloring (Fin 2)) (i : Fin 2) (D : Finset (Fin n)) :=
  Rectangle.Slots (Dark c i D) ≃ Light c i D
structure Realizes (q : Cell → Fin n) (m : MapV n) (a : Side → Cell)
    (e : Complete c i D) : Prop where
  endAt : ∀ j, (e (.inl j)).val = q (a j)
  step : ∀ x, (e (.inr x)).val = m x.val
lemma Bank.dark (d : Bank c i D q p) (hm : Loc G D m) {x}
    (hx : x ∈ D) (dark : c x ≠ i) : m x ∈ D ∧ c (m x) = i := by
  have adj := hm.adj x hx
  have ne := c.valid adj
  refine ⟨?_,by omega⟩
  by_contra off
  obtain ⟨u,rfl,_⟩ := d.cover x hx _ off adj
  exact dark (d.col _)
theorem Bank.arrange (d : Bank c i D q p) (iq : Function.Injective q)
    (hm : Loc G D m) (a : Side → Cell) (inj : Function.Injective a)
    (sel : ∀ z, Mark q p m z ↔ ∃ j, a j = z) :
    ∃ e : Complete c i D, Realizes q m a e := by
  let f : Rectangle.Slots (Dark c i D) → Light c i D :=
    Sum.elim (fun j => ⟨q (a j),d.mem _,d.col _⟩)
      (fun x => ⟨m x.val,d.dark hm x.property.1 x.property.2⟩)
  have rev (x : Dark c i D) := hm.rev _ x.property.1 (d.dark hm x.property.1 x.property.2).1
  have hole (j) (x : Dark c i D) : q (a j) ≠ m x.val := by
    intro e
    have eq : m (q (a j)) = p (a j) := (sel _).mpr ⟨j,rfl⟩
    rw [e,rev x] at eq
    exact d.out _ (eq ▸ x.property.1)
  have one : Function.Injective f := by
    rintro (j|x) (k|y) eq
    · exact congrArg Sum.inl (inj (iq (congrArg Subtype.val eq)))
    · exact (hole j y (congrArg Subtype.val eq)).elim
    · exact (hole k x (congrArg Subtype.val eq.symm)).elim
    have e : m x.val = m y.val := congrArg Subtype.val eq
    exact congrArg Sum.inr (Subtype.ext ((rev x).symm.trans ((congrArg m e).trans (rev y))))
  have onto : Function.Surjective f := by
    intro y
    have adj := hm.adj y.val y.property.1
    by_cases inside : m y.val ∈ D
    · have diff := (c.valid adj).symm
      rw [y.property.2] at diff
      exact ⟨.inr ⟨_,inside,diff⟩,Subtype.ext (hm.rev _ y.property.1 inside)⟩
    obtain ⟨z,e,t⟩ := d.cover _ y.property.1 _ inside adj
    have mark : Mark q p m z := by unfold Mark; rw [← e,t]
    obtain ⟨j,rfl⟩ := (sel _).mp mark
    exact ⟨.inl j,Subtype.ext e.symm⟩
  exact ⟨Equiv.ofBijective f ⟨one,onto⟩,fun _ => rfl,fun _ => rfl⟩
end Octagon
namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good Trio Shut ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {i : Fin 2} {D : Finset (Fin n)} {q p : Cell → Fin n} {m b g : MapV n}
variable {u v : Side → Cell} {e f : Complete c i D}
lemma totalAt (d : Bank c i D q p)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (good : Good G)
    (act : Active G D g) {T} (cl : ClosedAt G D g T)
    (tips : ∀ x, ¬ Mark q p g x → T (q x)) :
    ∀ x ∈ D, T x := by
  obtain ⟨l,hl,eq⟩ := act
  let U x := x ∈ D → T x
  have step (x y) (adj : G.Adj x y) (ne : l x ≠ y) (ux : U x) (hy : y ∈ D) : T y := by
    have rev : g y ≠ x := fun a => ne (by rw [← a,← eq _ hy,hl.rev])
    by_cases hx : x ∈ D
    · exact (cl _ hy _ hx adj.symm rev).mpr (ux hx)
    obtain ⟨w,rfl,rfl⟩ := d.cover y hy x hx adj.symm
    exact tips w rev
  have closed (x y) (adj : G.Adj x y) (ne : l x ≠ y) : U x ↔ U y :=
    ⟨step _ _ adj ne,step _ _ adj.symm (fun a => ne (by rw [← a,hl.rev]))⟩
  let a := Classical.arbitrary Cell
  exact fun x hx => ((hl.constant reg good closed (p a) x).mp (fun h => (d.out _ h).elim)) hx
lemma Bank.shut (_d : Bank c i D q p) (hm : Loc G D m) {T : Fin n → Prop}
    (dark : ∀ x : Dark c i D, T x.val ↔ T (m x.val)) : Shut D m T := by
  intro x hx mem
  by_cases ne : c x ≠ i
  · exact dark ⟨x,hx,ne⟩
  have neq : c (m x) ≠ i := fun e => c.valid (hm.adj x hx) ((Classical.byContradiction ne).trans e.symm)
  have l := dark ⟨_,mem,neq⟩
  change T (m x) ↔ T (m (m x)) at l
  rw [hm.rev _ hx mem] at l
  exact l.symm
lemma liftTest (P : Rectangle.Slots (Dark c i D) → Prop) (e : Complete c i D) :
    ∃ T : Fin n → Prop, (∀ x : Dark c i D, T x.val ↔ P (.inr x)) ∧
      ∀ y : Light c i D, T y.val ↔ P (e.symm y) := by
  let T (x : Fin n) := if hx : x ∈ D then if k : c x = i then
      P (e.symm ⟨x,hx,k⟩) else P (.inr ⟨x,hx,k⟩) else True
  exact ⟨T,fun x => by simp [T,x.property.1,x.property.2],
    fun y => by simp [T,y.property.1,y.property.2]⟩
theorem Bank.paths (d : Bank c i D q p)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (good : Good G)
    (h : Trio G D m b g) (act : Active G D g)
    (a : ∀ z, Mark q p m z ↔ ∃ j, u j = z) (r : ∀ z, Mark q p b z ↔ ∃ j, v j = z)
    (left : Realizes q m u e) (right : Realizes q b v f) (σ : Equiv.Perm Side)
    (ends : ∀ j, Paired G D q p g (u j) (v (σ j))) : Rectangle.Paths f e σ := by
  intro P flow
  obtain ⟨T,dark,light⟩ := liftTest P e
  have one : Shut D m T := by
    apply d.shut h.l
    intro x
    have w := light (e (.inr x))
    rw [left.step,e.symm_apply_apply] at w
    exact (dark x).trans w.symm
  have two : Shut D b T := by
    apply d.shut h.r
    intro x
    have w := light (f (.inr x))
    rw [right.step] at w
    exact (dark x).trans ((flow x).trans w.symm)
  have cl := h.symm.next.closed one two
  have l (j) : T (q (u j)) ↔ P (.inl j) := by
    have w := light (e (.inl j))
    rwa [left.endAt,e.symm_apply_apply] at w
  have rt (j) : T (q (v j)) ↔ P (e.symm (f (.inl j))) := by
    have w := light (f (.inl j))
    rwa [right.endAt] at w
  have pairs (j) := (ends j).2.2.2 T cl
  refine ⟨fun j => (l j).symm.trans ((pairs j).trans (rt _)),?_⟩
  intro start
  have tips (x) (no : ¬ Mark q p g x) : T (q x) := by
    rcases (h.all _ (d.mem x) _ (d.tip x)) with z|z|z
    · obtain ⟨j,rfl⟩ := (a _).mp z
      exact (l j).mpr (start _)
    · obtain ⟨j,rfl⟩ := (r _).mp z
      obtain ⟨w,rfl⟩ := σ.surjective j
      exact (pairs w).mp ((l _).mpr (start _))
    exact (no z).elim
  rintro (j|x)
  · exact start _
  exact (dark x).mp (totalAt d reg good act cl tips x.val x.property.1)
end Octagon
namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good Trio ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {D : Finset (Fin n)} {m b g : MapV n}
variable {a k u v : ℕ}
abbrev AtKey (G : SimpleGraph (Fin n)) (r : Pole → Fin n) (p q : Cell → Fin n) (k : ℕ) :=
  Fiber9 G r p q (tripleOf (k/1000000)) (relationOf k)
def Hit (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (q p : Cell → Fin n)
    (m : MapV n) (k : ℕ) :=
  ∃ b g, Trio G D m b g ∧ Mark q p g = tripleOf (k/1000000) ∧ Paired G D q p g = relationOf k
private def padOutside_FullSign (D : Finset (Fin n)) (b : MapV n) : MapV n :=
  fun x => if x ∈ D then b x else x
private lemma padTrio_FullSign (h : Trio G D m b g) : Trio G D m (padOutside_FullSign D b) g := by
  refine ⟨h.l,⟨?_,?_⟩,h.s,?_,h.ag,?_,?_⟩
  · intro x hx; rw [padOutside_FullSign,if_pos hx];exact h.r.adj _ hx
  · intro x hx hy
    rw [padOutside_FullSign,if_pos hx] at hy
    simp only [padOutside_FullSign,if_pos hx,if_pos hy]
    exact h.r.rev _ hx hy
  · intro x hx; rw [padOutside_FullSign,if_pos hx];exact h.ab _ hx
  · intro x hx; rw [padOutside_FullSign,if_pos hx];exact h.bg _ hx
  · intro x hx; rw [padOutside_FullSign,if_pos hx];exact h.all _ hx
lemma Ground.imageOfHit (h : Ground c i j r p q) (hit : Hit G (exterior r p) q p m k) :
    ∃ C : AtKey G r p q k, ∃ b, Trio G (exterior r p) C.val m b := by
  obtain ⟨b,g,tr,marks,pairs⟩ := hit
  let D := exterior r p
  have t := padTrio_FullSign tr.symm
  have eq : Mark q p (padOutside_FullSign D g) = Mark q p g := by
    funext a
    unfold Mark
    rw [padOutside_FullSign,if_pos (h.d.mem a)]
  have cp : Paired G D q p (padOutside_FullSign D g) = Paired G D q p g := by
    have cl (T) : ClosedAt G D (padOutside_FullSign D g) T ↔ ClosedAt G D g T := by
      constructor
      · intro w x hx y hy adj ne
        exact w _ hx _ hy adj (by rw [padOutside_FullSign,if_pos hx];exact ne)
      intro w x hx y hy adj ne
      rw [padOutside_FullSign,if_pos hx] at ne
      exact w _ hx _ hy adj ne
    funext x y
    simp only [Paired,eq,Joined,cl]
  exact ⟨⟨_,t.r,fun x hx => if_neg hx,eq.trans marks,cp.trans pairs⟩,_,t.next⟩
lemma Ground.uniquePreimage (h : Ground c i j r p q) (ok : Valid (tripleOf (k/1000000)))
    (C : AtKey G r p q k) (M N : AtKey G r p q a)
    (s : ∃ b, Trio G (exterior r p) C.val M.val b)
    (t : ∃ b, Trio G (exterior r p) C.val N.val b) : M = N := by
  obtain ⟨b,hb⟩ := s
  obtain ⟨u,hu⟩ := t
  have act := h.toExterior.extendsAt h.d ok _ C.property.1 C.property.2.2.1
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ exterior r p
  · exact h.d.partner h.reg h.good act hb hu (fun z => by
      rw [M.property.2.2.1,N.property.2.2.1]) _ hx
  exact (M.property.2.1 _ hx).trans (N.property.2.1 _ hx).symm
theorem Ground.transfer (h : Ground c i j r p q)
    (left : Valid (tripleOf (u/1000000))) (right : Valid (tripleOf (v/1000000)))
    (hit : ∀ M : AtKey G r p q a,
      Hit G (exterior r p) q p M.val u ∨ Hit G (exterior r p) q p M.val v) :
    stateCount G r p q a ≤ stateCount G r p q u + stateCount G r p q v := by
  let S := AtKey G r p q u ⊕ AtKey G r p q v
  let f : S → MapV n := Sum.elim Subtype.val Subtype.val
  have step (M : AtKey G r p q a) : ∃ C : S, ∃ b, Trio G (exterior r p) (f C) M.val b := by
    rcases hit M with l|r
    · obtain ⟨C,c⟩ := h.imageOfHit l
      exact ⟨.inl C,c⟩
    obtain ⟨C,c⟩ := h.imageOfHit r
    exact ⟨.inr C,c⟩
  choose F hf using step
  have inj : Function.Injective F := by
    intro M N eq
    have t := hf N
    rw [← eq] at t
    have s := hf M
    generalize F M = w at s t
    cases w with
    | inl C => exact h.uniquePreimage left C M N (by assumption) (by assumption)
    | inr C => exact h.uniquePreimage right C M N (by assumption) (by assumption)
  exact (Nat.card_le_card_of_injective F inj).trans_eq Nat.card_sum
end Octagon
namespace Octagon
open SimpleGraph Classical FourCut
open Hexagon (Loc MapV Good Trio ClosedAt)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {D : Finset (Fin n)} {m b g : MapV n}
variable {a k u v b₀ b₁ b₂ b₃ : ℕ}
abbrev slot (k : ℕ) (j : Side) :=
  if j = 0 then cellOf (k/100) else if j = 1 then cellOf (k/10%10) else cellOf (k%10)
lemma slots_iff (k : ℕ) (z : Cell) : tripleOf k z ↔ ∃ j, slot k j = z := by
  constructor
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  rintro ⟨j,rfl⟩
  fin_cases j
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
def Flex {X : Type} (x y z w : X) :=
  (x = y ∧ z = w) ∨ (x = z ∧ y = w)
lemma Bank.leftover (d : Bank c i D q p) (tr : Trio G D m b g) (z : Cell) :
    Mark q p g z ↔ ¬ Mark q p m z ∧ ¬ Mark q p b z := by
  constructor
  · intro l
    exact ⟨fun e => tr.ag _ (d.mem z) (Eq.trans e (Eq.symm l)),
      fun e => tr.bg _ (d.mem z) (Eq.trans e (Eq.symm l))⟩
  exact fun l => ((tr.all _ (d.mem z) _ (d.tip z)).resolve_left l.1).resolve_left l.2
private lemma changeAt_FullSign (h : Trio G D m b g) {T} (cl : ClosedAt G D m T) :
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
abbrev Shift (a b : ℕ) (P : Cell → Prop) (z : Cell) :=
  (P z ∧ ¬ tripleOf a z ∧ ¬ tripleOf b z) ∨ (¬ P z ∧ tripleOf b z)
lemma Bank.shift (d : Bank c i D q p) (tr : Trio G D m b g)
    (ma : Mark q p m = tripleOf a) (mb : Mark q p b = tripleOf b₀)
    {T : Fin n → Prop} {P : Cell → Prop}
    (cut : ∀ z, ¬ tripleOf a z → (T (q z) ↔ P z))
    (ok : ∀ z, Shift a b₀ P z ↔ tripleOf u z) :
    Mark q p (fun x => if T x then g x else b x) = tripleOf u := by
  funext z
  apply propext
  rw [← ok]
  have sep := (d.divides tr).1 z
  have third := d.leftover tr z
  rw [ma,mb] at sep third
  by_cases e : T (q z)
  · rw [show Mark q p (fun x => if T x then g x else b x) z ↔ Mark q p g z from by
      simp only [Mark,if_pos e],third]
    constructor
    · exact fun k => .inl ⟨(cut z k.1).mp e,k⟩
    rintro (k|k)
    · exact k.2
    exact (k.1 ((cut z (fun a => sep a k.2)).mp e)).elim
  rw [show Mark q p (fun x => if T x then g x else b x) z ↔ Mark q p b z from by
    simp only [Mark,if_neg e],mb]
  constructor
  · exact fun k => .inr ⟨mt (cut z (fun a => sep a k)).mpr e,k⟩
  rintro (k|k)
  · exact (e ((cut z k.2.1).mpr k.1)).elim
  exact k.2
abbrev ReachKey (k : ℕ) (a z : Cell) := a = z ∨ relationOf k a z
lemma trail (ma : Mark q p m = tripleOf a) (pa : Paired G D q p m = relationOf k)
    {v : Cell} (hv : ¬ tripleOf a v) :
    ∃ T, ClosedAt G D m T ∧ ∀ z, ¬ tripleOf a z → (T (q z) ↔ ReachKey k v z) := by
  refine ⟨Joined G D m (q v),?_,?_⟩
  · intro x hx y hy adj ne
    exact ⟨fun u U h => (u U h).trans (h x hx y hy adj ne),
      fun u U h => (u U h).trans (h x hx y hy adj ne).symm⟩
  intro z hz
  unfold ReachKey
  rw [← pa]
  constructor
  · intro l
    by_cases e : v = z
    · exact .inl e
    exact .inr ⟨e,by rwa [ma],by rwa [ma],l⟩
  rintro (rfl|l)
  · exact fun _ _ => Iff.rfl
  exact l.2.2.2
structure FlipData (a k b₀ b₁ b₂ b₃ : ℕ) : Prop where
  split : Separates (tripleOf a) (tripleOf b₀) (relationOf k)
  first : ∀ z, Shift a b₀ (ReachKey k (slot b₀ 2)) z ↔ tripleOf b₁ z
  second : ∀ z, Shift a b₀ (fun y => ReachKey k (slot b₀ 1) y ∧ ¬ ReachKey k (slot b₀ 2) y) z ↔ tripleOf b₂ z
  both : ∀ z, Shift a b₀ (fun y => ReachKey k (slot b₀ 2) y ∨ ReachKey k (slot b₀ 1) y) z ↔ tripleOf b₃ z
  ends : ∀ w, Flex (slot b₀ w) (slot b₁ w) (slot b₂ w) (slot b₃ w)
def HasBlue (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (q p : Cell → Fin n)
    (m : MapV n) (k : ℕ) (b : MapV n) :=
  Mark q p b = tripleOf k ∧ ∃ g, Trio G D m b g
theorem Ground.flips (h : Ground c i j r p q) (M : AtKey G r p q k)
    (data : FlipData (k/1000000) k b₀ b₁ b₂ b₃) :
    ∃ x y z w, HasBlue G (exterior r p) q p M.val b₀ x ∧
      HasBlue G (exterior r p) q p M.val b₁ y ∧
      HasBlue G (exterior r p) q p M.val b₂ z ∧
      HasBlue G (exterior r p) q p M.val b₃ w ∧
      ∀ t, Flex (x t) (y t) (z t) (w t) := by
  obtain ⟨hm,_,ma,pa⟩ := M.property
  have sep : Divides G (exterior r p) q p M.val (tripleOf b₀) := by
    unfold Divides
    rw [ma,pa]
    exact data.split
  obtain ⟨b,g,tr,l,_⟩ := h.d.recolor h.reg hm sep
  have mb : Mark q p b = tripleOf b₀ := funext fun a => propext (l a)
  have no (s : Side) (e : tripleOf (k/1000000) (slot b₀ s)) :=
    data.split.1 _ e ((slots_iff _ _).mpr ⟨s,rfl⟩)
  obtain ⟨T,clT,t⟩ := trail ma pa (no 2)
  obtain ⟨U,clU,u⟩ := trail ma pa (no 1)
  have diff : ClosedAt G (exterior r p) M.val (fun x => U x ∧ ¬ T x) :=
    fun x hx y hy adj ne => and_congr (clU _ hx _ hy adj ne) (not_congr (clT _ hx _ hy adj ne))
  have union : ClosedAt G (exterior r p) M.val (fun x => T x ∨ U x) :=
    fun x hx y hy adj ne => or_congr (clT _ hx _ hy adj ne) (clU _ hx _ hy adj ne)
  refine ⟨b,_,_,_,⟨mb,_,tr⟩,⟨h.d.shift tr ma mb t data.first,_,changeAt_FullSign tr.symm clT⟩,
    ⟨h.d.shift tr ma mb (fun z hz => and_congr (u z hz) (not_congr (t z hz))) data.second,_,changeAt_FullSign tr.symm diff⟩,
    ⟨h.d.shift tr ma mb (fun z hz => or_congr (t z hz) (u z hz)) data.both,_,changeAt_FullSign tr.symm union⟩,?_⟩
  intro x
  by_cases hx : T x <;> by_cases kx : U x <;> simp [hx,kx,Flex]
end Octagon
namespace Octagon
open SimpleGraph Classical FourCut Equiv Equiv.Perm
open Hexagon (Loc MapV Good Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {D : Finset (Fin n)} {m b g : MapV n}
variable {a k u v b₀ b₁ b₂ b₃ l : ℕ}
variable {s : ℤˣ}
def Signed (a b : ℕ) (s : ℤˣ) (R : Relation9) :=
  ∃ σ : Perm Side, sign σ = s ∧ ∀ j, R (slot a j) (slot b (σ j))
def Role (a b u v : ℕ) (s : ℤˣ) :=
  Function.Injective (slot b) ∧ ∃ x, Valid (tripleOf x) ∧
  (∀ z, tripleOf x z ↔ ¬ tripleOf a z ∧ ¬ tripleOf b z) ∧
  ∀ R, Matches (tripleOf x) R → Allowed (tripleOf x) R →
    Separates (tripleOf x) (tripleOf a) R →
    (x = u/1000000 ∧ R = relationOf u) ∨ (x = v/1000000 ∧ R = relationOf v) ∨ Signed a b s R
lemma fromAtlas {L : List ℕ}
    (catalog : Valid (tripleOf l) ∧ CoverList l L)
    (inj : ∀ i j, slot b₀ i = slot b₀ j → i = j)
    (rest : ∀ z, tripleOf l z ↔ ¬ tripleOf a z ∧ ¬ tripleOf b₀ z)
    (signs : ∀ k ∈ L, SplitKey a k →
      (l = u/1000000 ∧ k = u) ∨ (l = v/1000000 ∧ k = v) ∨ Signed a b₀ s (relationOf k)) :
    Role a b₀ u v s := by
  refine ⟨fun _ _ => inj _ _,l,catalog.1,rest,?_⟩
  intro R mat ok sep
  obtain ⟨k,hk,rfl⟩ := catalog.2 R mat ok
  rcases signs k hk ((splitKey_iff sep.1).mpr sep) with h|h|h
  · exact .inl ⟨h.1,congrArg relationOf h.2⟩
  · exact .inr (.inl ⟨h.1,congrArg relationOf h.2⟩)
  exact .inr (.inr h)
lemma Ground.signed (h : Ground c i j r p q)
    (ma : Mark q p m = tripleOf a)
    (no : ¬ (Hit G (exterior r p) q p m u ∨ Hit G (exterior r p) q p m v))
    (role : Role a b₀ u v s)
    (blue : HasBlue G (exterior r p) q p m b₀ b)
    {e : Complete c i (exterior r p)} (em : Realizes q m (slot a) e) :
    ∃ (f : Complete c i (exterior r p)) (σ : Perm Side), Realizes q b (slot b₀) f ∧
      sign σ = s ∧ Rectangle.Paths f e σ := by
  obtain ⟨mb,g,tr⟩ := blue
  obtain ⟨inj,x,valid,rest,force⟩ := role
  have mg : Mark q p g = tripleOf x := by
    funext z
    apply propext
    rw [h.d.leftover tr,ma,mb,rest]
  have mat : Matches (tripleOf x) (Paired G (exterior r p) q p g) := by
    rw [← mg]
    exact ⟨fun _ l => h.d.pair h.reg tr.s l,fun _ _ el =>
      ⟨el.1,el.2.1,el.2.2.1,pairedSymm el⟩⟩
  have sep : Separates (tripleOf x) (tripleOf a) (Paired G (exterior r p) q p g) := by
    rw [← mg,← ma]
    exact h.d.divides tr.symm.next
  rcases force _ mat (h.toExterior.allowed h.reg h.good tr.s mg) sep with l|l|l
  · exact (no (.inl ⟨b,g,tr,mg.trans (congrArg tripleOf l.1),l.2⟩)).elim
  · exact (no (.inr ⟨b,g,tr,mg.trans (congrArg tripleOf l.1),l.2⟩)).elim
  obtain ⟨σ,sg,ends⟩ := l
  have act := h.toExterior.extendsAt h.d valid _ tr.s mg
  have aa (z) : Mark q p m z ↔ ∃ j, slot a j = z := by rw [ma,slots_iff]
  have bb (z) : Mark q p b z ↔ ∃ j, slot b₀ j = z := by rw [mb,slots_iff]
  obtain ⟨f,ef⟩ := h.d.arrange h.iq tr.r _ inj bb
  exact ⟨f,σ,ef,sg,h.d.paths h.reg h.good tr act aa bb em ef σ ends⟩
end Octagon
namespace Octagon
open SimpleGraph Classical FourCut Equiv Equiv.Perm
open Hexagon (Loc MapV Good Trio)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {r : Pole → Fin n} {p q : Cell → Fin n} {i j : Fin 2}
variable {D : Finset (Fin n)} {m b g : MapV n}
variable {a k u v b₀ b₁ b₂ b₃ l : ℕ}
variable {s₀ s₁ s₂ s₃ : ℤˣ}
lemma flex_map {X Y : Type} {a b c d : X} (p : X → Y)
    (w : Flex (p a) (p b) (p c) (p d)) (inj : Function.Injective p) : Flex a b c d := by
  rcases w with r|r
  · exact .inl ⟨inj r.1,inj r.2⟩
  exact .inr ⟨inj r.1,inj r.2⟩
lemma Flex.map {X Y : Type} {a b c d : X} (w : Flex a b c d) (p : X → Y) :
    Flex (p a) (p b) (p c) (p d) := by
  rcases w with r|r
  · exact .inl ⟨congrArg p r.1,congrArg p r.2⟩
  exact .inr ⟨congrArg p r.1,congrArg p r.2⟩
lemma Realizes.independent {f₀ f₁ f₂ f₃ : Complete c i D} {x y z w : MapV n}
    (a : Realizes q x (slot b₀) f₀) (b : Realizes q y (slot b₁) f₁)
    (e : Realizes q z (slot b₂) f₂) (d : Realizes q w (slot b₃) f₃)
    (tips : ∀ t, Flex (slot b₀ t) (slot b₁ t) (slot b₂ t) (slot b₃ t))
    (inside : ∀ t, Flex (x t) (y t) (z t) (w t)) :
    Rectangle.Independent f₀ f₁ f₂ f₃ := by
  intro t
  apply flex_map Subtype.val _ Subtype.val_injective
  rcases t with j|j
  · rw [a.endAt,b.endAt,e.endAt,d.endAt]
    exact (tips j).map q
  rw [a.step,b.step,e.step,d.step]
  exact inside _
lemma rotate (P : Fin 3 → Prop) (h : ∀ i, P i ↔ P ((Equiv.addRight (1 : Side)) i)) (i : Fin 3) (hi : P i) :
    ∀ j, P j := by
  have a : P 0 ↔ P 1 := h 0
  have b : P 1 ↔ P 2 := h 1
  intro j
  have all (x : Fin 3) : P x ↔ P 0 := by
    fin_cases x
    · exact Iff.rfl
    · exact a.symm
    · exact (a.trans b).symm
  exact (all j).mpr ((all i).mp hi)
theorem Ground.oblige (h : Ground c i j r p q)
    (M : AtKey G r p q k) (tag : k/1000000 = a)
    (inj : ∀ i j, slot a i = slot a j → i = j)
    (data : FlipData a k b₀ b₁ b₂ b₃)
    (r₀ : Role a b₀ u v s₀) (r₁ : Role a b₁ u v s₁)
    (r₂ : Role a b₂ u v s₂) (r₃ : Role a b₃ u v s₃)
    (minus : s₀ * s₃ ≠ s₁ * s₂) :
    Hit G (exterior r p) q p M.val u ∨ Hit G (exterior r p) q p M.val v := by
  subst a
  by_contra no
  obtain ⟨x,y,z,w,xh,yh,zh,wh,flex⟩ := h.flips M data
  have ma := M.property.2.2.1
  obtain ⟨e,em⟩ := h.d.arrange h.iq M.property.1 (slot (k/1000000))
    (fun _ _ => inj _ _) (fun z => by rw [ma,slots_iff])
  obtain ⟨f₀,σ₀,q₀,l₀,p₀⟩ := h.signed ma no r₀ xh em
  obtain ⟨f₁,σ₁,q₁,l₁,p₁⟩ := h.signed ma no r₁ yh em
  obtain ⟨f₂,σ₂,q₂,l₂,p₂⟩ := h.signed ma no r₂ zh em
  obtain ⟨f₃,σ₃,q₃,l₃,p₃⟩ := h.signed ma no r₃ wh em
  have square := q₀.independent q₁ q₂ q₃ data.ends flex
  have eq := Rectangle.path_signs (Equiv.addRight (1 : Side)) rotate square p₀ p₁ p₂ p₃
  rw [l₀,l₁,l₂,l₃] at eq
  exact minus eq
end Octagon
namespace Octagon
open Equiv Equiv.Perm
set_option maxHeartbeats 1500000 in
theorem data257 : FlipData 257 257013846 34 36 84 86 := by
  constructor
  · unfold Separates; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Flex; decide +kernel
set_option maxHeartbeats 1500000 in
theorem role257_34 : Role 257 34 148023567 136024578 (1) := by
  refine fromAtlas catalog168 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact .inr (.inr ⟨1,map_one sign,(by decide +kernel)⟩)
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 168032457) sep).elim
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 168032547) sep).elim
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 168042537) sep).elim
set_option maxHeartbeats 1500000 in
theorem role257_36 : Role 257 36 148023567 136024578 (-1) := by
  refine fromAtlas catalog148 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inr ⟨swap 1 2,sign_swap (by decide : (1 : Side) ≠ 2),(by decide +kernel)⟩)
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 148032567) sep).elim
  · exact .inr (.inr ⟨swap 0 2,sign_swap (by decide : (0 : Side) ≠ 2),(by decide +kernel)⟩)
set_option maxHeartbeats 1500000 in
theorem role257_84 : Role 257 84 148023567 136024578 (1) := by
  refine fromAtlas catalog136 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨1,map_one sign,(by decide +kernel)⟩)
  · exact .inr (.inr ⟨swap 1 2 * swap 0 1,by rw [map_mul,sign_swap (by decide),sign_swap (by decide),neg_mul_neg,one_mul],(by decide +kernel)⟩)
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 136082745) sep).elim
set_option maxHeartbeats 1500000 in
theorem role257_86 : Role 257 86 148023567 136024578 (1) := by
  refine fromAtlas catalog134 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 134052768) sep).elim
  · exact .inr (.inr ⟨swap 0 1 * swap 1 2,by rw [map_mul,sign_swap (by decide),sign_swap (by decide),neg_mul_neg,one_mul],(by decide +kernel)⟩)
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 134082657) sep).elim
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 257 134082756) sep).elim
set_option maxHeartbeats 1500000 in
theorem data567 : FlipData 567 567031824 12 14 82 84 := by
  constructor
  · unfold Separates; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold Flex; decide +kernel
set_option maxHeartbeats 1500000 in
theorem role567_12 : Role 567 12 348061725 123064758 (-1) := by
  refine fromAtlas catalog348 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 348012567) sep).elim
  · exact .inr (.inr ⟨swap 1 2,sign_swap (by decide : (1 : Side) ≠ 2),(by decide +kernel)⟩)
  · exact .inr (.inr ⟨swap 0 1,sign_swap (by decide : (0 : Side) ≠ 1),(by decide +kernel)⟩)
  · exact .inl ⟨rfl,rfl⟩
set_option maxHeartbeats 1500000 in
theorem role567_14 : Role 567 14 348061725 123064758 (1) := by
  refine fromAtlas catalog238 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 238014567) sep).elim
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 238014657) sep).elim
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 238041567) sep).elim
  · exact .inr (.inr ⟨swap 1 2 * swap 0 1,by rw [map_mul,sign_swap (by decide),sign_swap (by decide),neg_mul_neg,one_mul],(by decide +kernel)⟩)
set_option maxHeartbeats 1500000 in
theorem role567_82 : Role 567 82 348061725 123064758 (1) := by
  refine fromAtlas catalog134 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact .inr (.inr ⟨1,map_one sign,(by decide +kernel)⟩)
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 134072856) sep).elim
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 134082657) sep).elim
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 134082756) sep).elim
set_option maxHeartbeats 1500000 in
theorem role567_84 : Role 567 84 348061725 123064758 (1) := by
  refine fromAtlas catalog123 (by decide +kernel) (by decide +kernel) ?_
  intro k hk sep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact .inr (.inr ⟨swap 1 2 * swap 0 1,by rw [map_mul,sign_swap (by decide),sign_swap (by decide),neg_mul_neg,one_mul],(by decide +kernel)⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨swap 0 1 * swap 1 2,by rw [map_mul,sign_swap (by decide),sign_swap (by decide),neg_mul_neg,one_mul],(by decide +kernel)⟩)
  · exact ((by unfold SplitKey tripKeys Perm6; decide +kernel : ¬ SplitKey 567 123084756) sep).elim
set_option maxHeartbeats 1500000 in
theorem gridSign : SignGoal := by
  intro n G c r p q i j h
  constructor
  · apply h.transfer catalog148.1 catalog136.1
    intro M
    exact h.oblige M (a := 257) rfl (by decide +kernel) data257
      role257_34 role257_36 role257_84 role257_86 (by decide)
  · apply h.transfer catalog348.1 catalog123.1
    intro M
    exact h.oblige M (a := 567) rfl (by decide +kernel) data567
      role567_12 role567_14 role567_82 role567_84 (by decide)
end Octagon
namespace Octagon
open SimpleGraph
open Hexagon (Good)
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
set_option maxHeartbeats 1500000 in
theorem grid_excluded (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (good : Good G) (grid : GridCase c) : False :=
  no_grid gridTable gridSign reg good grid
end Octagon

theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro n G col reg good sq big no grid
  obtain ⟨i,j,r,p,ne,ir,ip,cr,cp,inc⟩ := grid
  have g : Octagon.Grid col i j r p := ⟨ne,ir,ip,cr,cp,inc⟩
  obtain ⟨q,d⟩ := g.outer reg sq no
  have e := d.bank reg
  exact Octagon.grid_excluded reg good (c:=col) ⟨_,_,_,_,_,d,e,
    fun _ _ neq => e.extend reg (Hexagon.enough reg big) (d.iq.ne neq) (d.ip.ne neq)⟩
