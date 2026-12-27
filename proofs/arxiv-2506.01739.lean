import OMAStatements.S_arxiv_2506_01739
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
本证明将 Even edge counts in the quadratic Brown–Erdős–Sós problem 的
EvenBES 工程专门化到 k = 8。下列辅助引理和证明取自该工程，按依赖整合。
来源 https://github.com/Boyuan98/quadratic-bes-even-lean4/tree/main/EvenBES
上界使用 theorem51 和 pruneBound，下界从三条边的模板出发，
用 lemma32 提升模板，再用 packAll 得到对所有充分大阶数的估计。
-/

-- EvenBES/EvenBES.lean
section
open Finset
namespace BES
variable {α : Type} [DecidableEq α]
abbrev Fam (α : Type) := Finset (Finset α)
def V (S : Fam α) := S.biUnion id
def Triple (H : Fam α) := ∀ e ∈ H, e.card = 3
def Tight (S : Fam α) := S.Nonempty ∧ (V S).card = S.card + 2
def Adm (k : ℕ) (H : Fam α) := Triple H ∧ ∀ S ⊆ H, S.Nonempty → S.card ≤ k →
  S.card + 2 ≤ (V S).card ∧ (S.card = k → S.card + 3 ≤ (V S).card)
def Witness (H : Fam α) (p : Finset α) (j : ℕ) :=
  p.card = 2 ∧ ∃ S ⊆ H, Tight S ∧ S.card = j ∧ p ⊆ V S
variable {H S T B : Fam α} {k : ℕ}
lemma monoV (h : S ⊆ T) : V S ⊆ V T := biUnion_subset_biUnion_of_subset_left id h
lemma counts (S T : Fam α) :
    (V (S ∪ T)).card + (V S ∩ V T).card = (V S).card + (V T).card := by
  unfold V
  rw [union_biUnion, card_union_add_card_inter]
lemma glue (a : Adm k H) (hs : S ⊆ H) (ht : T ⊆ H)
    (s : Tight S) (t : Tight T) (dis : Disjoint S T)
    (size : S.card + T.card ≤ k) (meet : 2 ≤ (V S ∩ V T).card) :
    Tight (S ∪ T) ∧ S.card + T.card < k ∧ (V S ∩ V T).card = 2 := by
  have u : (S ∪ T).Nonempty := s.1.mono subset_union_left
  have c := card_union_of_disjoint dis
  obtain ⟨lo,hi⟩ := a.2 _ (union_subset hs ht) u (by omega)
  have e := counts S T
  have es := s.2
  have et := t.2
  exact ⟨⟨u, by omega⟩, by omega, by omega⟩
lemma uncross (a : Adm k H) (hs : S ⊆ H) (ht : T ⊆ H)
    (s : Tight S) (t : Tight T) (i : (S ∩ T).Nonempty) (size : (S ∪ T).card ≤ k) :
    Tight (S ∩ T) ∧ Tight (S ∪ T) ∧ V (S ∩ T) = V S ∩ V T ∧ (S ∪ T).card < k := by
  have u : (S ∪ T).Nonempty := s.1.mono subset_union_left
  have m : V (S ∩ T) ⊆ V S ∩ V T :=
    subset_inter (monoV inter_subset_left) (monoV inter_subset_right)
  have cm := card_le_card m
  have c := card_union_add_card_inter S T
  have e := counts S T
  have es := s.2
  have et := t.2
  obtain ⟨lo,hi⟩ := a.2 _ (union_subset hs ht) u size
  have ci := card_le_card (show S ∩ T ⊆ S ∪ T from inter_subset_left.trans subset_union_left)
  have li := (a.2 _ (inter_subset_left.trans hs) i (by omega)).1
  exact ⟨⟨i, by omega⟩, ⟨u, by omega⟩, eq_of_subset_of_card_le m (by omega), by omega⟩

lemma separate (a : Adm k H) (hb : B ⊆ H) (hs : S ⊆ H) (ht : T ⊆ H)
    (b : Tight B) (s : Tight S) (t : Tight T) (ds : Disjoint B S) (dt : Disjoint B T)
    (size : B.card + S.card + T.card ≤ k)
    {p q : Finset α} (hp : p.card = 2) (hq : q.card = 2) (ne : p ≠ q)
    (ps : p ⊆ V S) (pb : p ⊆ V B) (qt : q ⊆ V T) (qb : q ⊆ V B) :
    Disjoint S T := by
  by_contra bad
  have i := not_disjoint_iff_nonempty_inter.mp bad
  have bound := card_union_le S T
  have st := (uncross a hs ht s t i (by omega)).2.1
  have m : p ⊆ V B ∩ V (S ∪ T) := subset_inter pb (ps.trans (monoV subset_union_left))
  have n : q ⊆ V B ∩ V (S ∪ T) := subset_inter qb (qt.trans (monoV subset_union_right))
  have cm := card_le_card m
  have eq := (glue a hb (union_subset hs ht) b st (disjoint_union_right.mpr ⟨ds,dt⟩)
    (by omega) (by omega)).2.2
  exact ne ((eq_of_subset_of_card_le m (by omega)).trans
    (eq_of_subset_of_card_le n (by omega)).symm)

end BES

namespace BES

variable {α : Type} [DecidableEq α]
end BES

end

-- EvenBES/Lemma82.lean
section
open Finset
namespace BES
namespace Block
variable {α : Type} [DecidableEq α] {G C S T : Fam α} {e f p : Finset α} {k : ℕ}
open scoped Classical
noncomputable def shadow (C : Fam α) : Fam α :=
  (V C).powersetCard 2 |>.filter (fun p => ∃ e ∈ C, p ⊆ e)
noncomputable def near (C : Fam α) : Fam α :=
  (V C).powersetCard 2 |>.filter (fun p => Witness C p 1 ∨ Witness C p 2)

lemma edgeV (h : e ∈ C) : e ⊆ V C := by
  intro x hx
  exact mem_biUnion.mpr ⟨e,h,hx⟩
lemma sh : p ∈ shadow C ↔ p.card = 2 ∧ ∃ e ∈ C, p ⊆ e := by
  simp only [shadow, mem_filter, mem_powersetCard]
  exact ⟨fun h => ⟨h.1.2,h.2⟩, fun ⟨hp,e,he,sub⟩ =>
    ⟨⟨sub.trans (edgeV he),hp⟩,e,he,sub⟩⟩
lemma nr : p ∈ near C ↔ Witness C p 1 ∨ Witness C p 2 := by
  simp only [near, mem_filter, mem_powersetCard]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  rcases h with ⟨hp,A,ha,_,_,m⟩ | ⟨hp,A,ha,_,_,m⟩ <;>
    exact ⟨m.trans (monoV ha),hp⟩
lemma nv (h : p ∈ near C) : p ⊆ V C ∧ p.card = 2 :=
  mem_powersetCard.mp (mem_filter.mp h).1
lemma nearMono (h : S ⊆ T) : near S ⊆ near T := by
  intro q hq
  rw [nr] at *
  rcases hq with ⟨hp,A,ha,t,n,m⟩ | ⟨hp,A,ha,t,n,m⟩
  · exact Or.inl ⟨hp,A,ha.trans h,t,n,m⟩
  · exact Or.inr ⟨hp,A,ha.trans h,t,n,m⟩
lemma shadowUnion (S T : Fam α) : shadow (S ∪ T) = shadow S ∪ shadow T := by
  ext q
  simp only [mem_union,sh]
  grind
lemma singleV (e : Finset α) : V {e} = e := by simp [V]
lemma singleT (he : e.card = 3) : Tight {e} := by
  exact ⟨singleton_nonempty _, by simp [singleV, he]⟩
lemma shNear (h : Triple C) : shadow C ⊆ near C := by
  intro q hq
  obtain ⟨hp,e,he,m⟩ := sh.mp hq
  exact nr.mpr (.inl ⟨hp,{e},singleton_subset_iff.mpr he,singleT (h e he),
    card_singleton _, by rwa [singleV]⟩)

lemma tripleSub (a : Adm k G) (h : S ⊆ G) : Triple S :=
  fun e he => a.1 e (h he)
lemma singleShadow (he : e.card = 3) : (shadow {e}).card = 3 := by
  have w : shadow {e} = e.powersetCard 2 := by
    ext p
    simp only [sh,mem_powersetCard,mem_singleton,exists_eq_left]
    exact and_comm
  rw [w,card_powersetCard,he]
  decide
omit [DecidableEq α] in
lemma distinctEdges (d : Disjoint S T) (he : e ∈ S) (hf : f ∈ T) : e ≠ f := by
  intro h
  subst f
  exact disjoint_left.mp d he hf
lemma twoV (e f : Finset α) : V {e,f} = e ∪ f := by simp [V]
lemma diamond (a : Adm k G) (he : e ∈ G) (hf : f ∈ G) (ne : e ≠ f)
    (hk : 2 ≤ k) (hp : p.card = 2) (pe : p ⊆ e) (pf : p ⊆ f) :
    Tight {e,f} := by
  have b : {e,f} ⊆ G := by intro z hz; simp at hz; grind
  have c : ({e,f} : Fam α).card = 2 := by simp [ne]
  have n : ({e,f} : Fam α).Nonempty := by simp
  have l := (a.2 _ b n (by omega)).1
  have u := card_union_add_card_inter e f
  have i := card_le_card (subset_inter pe pf)
  have E := a.1 _ he
  have F := a.1 _ hf
  rw [twoV] at l
  exact ⟨n,by rw [twoV]; omega⟩

lemma interface (a : Adm k G) (sub : S ∪ T ⊆ G) (sz : (S ∪ T).card ≤ k)
    (s : Tight S) (t : Tight T) (d : Disjoint S T)
    (r : p ∈ near S ∩ near T) :
    Tight (S ∪ T) ∧ V S ∩ V T = p ∧ (near S ∩ near T).card = 1 := by
  obtain ⟨x,y⟩ := mem_inter.mp r
  have m := subset_inter (nv x).1 (nv y).1
  have h := card_le_card m
  have hp := (nv x).2
  rw [card_union_of_disjoint d] at sz
  obtain ⟨u,_,i⟩ := glue a (subset_union_left.trans sub) (subset_union_right.trans sub)
    s t d sz (by omega)
  have eq := eq_of_subset_of_card_le m (by omega)
  have b : near S ∩ near T = {p} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr r)
    intro q hq
    obtain ⟨v,w⟩ := mem_inter.mp hq
    rw [mem_singleton,eq]
    exact eq_of_subset_of_card_le (subset_inter (nv v).1 (nv w).1) (by rw [i,(nv v).2])
  exact ⟨u,eq.symm,by rw [b,card_singleton]⟩

lemma tip (a : Adm k G) (sub : S ∪ T ⊆ G) (sz : (S ∪ T).card ≤ k)
    (d : Disjoint S T) (i : V S ∩ V T = p) (r : p ∈ shadow S ∩ shadow T) :
    (near S ∪ near T).card < (near (S ∪ T)).card := by
  obtain ⟨rs,rt⟩ := mem_inter.mp r
  obtain ⟨hp,e,he,pe⟩ := sh.mp rs
  obtain ⟨_,f,hf,pf⟩ := sh.mp rt
  have E := a.1 e (sub (mem_union_left _ he))
  have F := a.1 f (sub (mem_union_right _ hf))
  obtain ⟨x,xe,xp⟩ := exists_mem_notMem_of_card_lt_card (show p.card < e.card by omega)
  obtain ⟨y,yf,yp⟩ := exists_mem_notMem_of_card_lt_card (show p.card < f.card by omega)
  have xt : x ∉ V T := fun h => xp (i ▸ mem_inter.mpr ⟨edgeV he xe,h⟩)
  have ys : y ∉ V S := fun h => yp (i ▸ mem_inter.mpr ⟨h,edgeV hf yf⟩)
  have xy : x ≠ y := by intro h; subst y; exact xt (edgeV hf yf)
  have ne := distinctEdges d he hf
  have b : {e,f} ⊆ S ∪ T := by intro z hz; simp at hz; grind
  have c : ({e,f} : Fam α).card = 2 := by simp [ne]
  have hk := (card_le_card b).trans sz
  have t := diamond a (sub (mem_union_left _ he)) (sub (mem_union_right _ hf))
    ne (by omega) hp pe pf
  have w : ({x,y} : Finset α) ∈ near (S ∪ T) := by
    apply nr.mpr
    refine Or.inr ⟨by simp [xy],{e,f},b,t,c,?_⟩
    rw [twoV]; intro z hz; simp at hz; grind
  apply card_lt_card
  refine ⟨union_subset (nearMono subset_union_left) (nearMono subset_union_right), ?_⟩
  intro rev
  rcases mem_union.mp (rev w) with l|l
  · exact ys ((nv l).1 (by simp))
  · exact xt ((nv l).1 (by simp))

inductive Branch : Fam α → Prop
  | one (e : Finset α) : Branch {e}
  | add {S : Fam α} {e : Finset α} : Branch S → e ∉ S →
      (shadow S ∩ shadow {e}).Nonempty → Branch (S ∪ {e})

lemma shared (a : Adm k G) (sub : S ∪ T ⊆ G) (sz : (S ∪ T).card ≤ k)
    (s : Tight S) (t : Tight T) (d : Disjoint S T)
    (r : (shadow S ∩ shadow T).Nonempty) :
    Tight (S ∪ T) ∧ (shadow (S ∪ T)).card + 1 = (shadow S).card + (shadow T).card ∧
    (near S).card + (near T).card ≤ (near (S ∪ T)).card := by
  obtain ⟨p,hp⟩ := r
  have m := inter_subset_inter (shNear (tripleSub a (subset_union_left.trans sub)))
    (shNear (tripleSub a (subset_union_right.trans sub)))
  obtain ⟨u,i,c⟩ := interface a sub sz s t d (m hp)
  have l := tip a sub sz d i hp
  have lo := card_pos.mpr (show (shadow S ∩ shadow T).Nonempty from ⟨p,hp⟩)
  have hi := card_le_card m
  have eq := card_union_add_card_inter (shadow S) (shadow T)
  have eq' := card_union_add_card_inter (near S) (near T)
  rw [shadowUnion]
  exact ⟨u,by omega,by omega⟩

theorem branchCount (a : Adm k G) (b : Branch C) (h : C ⊆ G) (sz : C.card ≤ k) :
    Tight C ∧ (shadow C).card = 2*C.card + 1 ∧ 3*C.card ≤ (near C).card := by
  induction b with
  | one e =>
    have he := a.1 _ (singleton_subset_iff.mp h)
    have l := card_le_card (shNear (tripleSub a h))
    have c := singleShadow he
    rw [card_singleton]
    exact ⟨singleT he,by omega,by omega⟩
  | @add S e _ he r ih =>
    have d : Disjoint S {e} := by simpa using he
    have h' : {e} ⊆ G := subset_union_right.trans h
    have E := a.1 _ (singleton_subset_iff.mp h')
    obtain ⟨s,sc,nc⟩ := ih (subset_union_left.trans h)
      ((card_le_card subset_union_left).trans sz)
    obtain ⟨u,eq,l⟩ := shared a h sz s (singleT E) d r
    have ec := singleShadow E
    have el := card_le_card (shNear (tripleSub a h'))
    rw [card_union_of_disjoint d,card_singleton]
    exact ⟨u,by omega,by omega⟩

omit [DecidableEq α] in
lemma largest (P : Fam α → Prop) (h : ∃ S ⊆ C, P S) :
    ∃ S ⊆ C, P S ∧ ∀ T ⊆ C, P T → T.card ≤ S.card := by
  obtain ⟨S,hs,b⟩ := h
  obtain ⟨T,ht,maxi⟩ := exists_max_image (C.powerset.filter P) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,b⟩⟩
  obtain ⟨l,r⟩ := mem_filter.mp ht
  exact ⟨T,mem_powerset.mp l,r,fun U hu u => maxi U (mem_filter.mpr ⟨mem_powerset.mpr hu,u⟩)⟩

lemma shortBranch (a : Adm k G) (h : C ⊆ G) (t : Tight C)
    (n : C.card = 1 ∨ C.card = 2) : Branch C := by
  rcases n with one|two
  · obtain ⟨e,rfl⟩ := card_eq_one.mp one
    exact .one e
  obtain ⟨e,f,ne,rfl⟩ := card_eq_two.mp two
  have u := t.2
  rw [twoV,two] at u
  have E := a.1 e (h (by simp))
  have F := a.1 f (h (by simp))
  have v := card_union_add_card_inter e f
  obtain ⟨q,l,c⟩ := exists_subset_card_eq (show 2 ≤ (e ∩ f).card by omega)
  have x : q ∈ shadow {e} := sh.mpr ⟨c,e,mem_singleton_self _,l.trans inter_subset_left⟩
  have y : q ∈ shadow {f} := sh.mpr ⟨c,f,mem_singleton_self _,l.trans inter_subset_right⟩
  simpa using Branch.add (.one e) (show f ∉ ({e} : Fam α) by simp [Ne.symm ne])
    ⟨q,mem_inter.mpr ⟨x,y⟩⟩

end Block
end BES
end

-- EvenBES/Statement.lean
section
open Finset Filter Topology
open scoped Classical
namespace BES
variable {α : Type} [DecidableEq α] {G F : Fam α} {k : ℕ}

def Avoid (k : ℕ) (G : Fam α) : Prop :=
  Triple G ∧ ∀ S ⊆ G, S.card = k → S.card + 3 ≤ (V S).card

theorem avoid_of_adm (a : Adm k G) (hk : 0 < k) : Avoid k G := by
  refine ⟨a.1,fun S s e => ?_⟩
  exact (a.2 S s (card_pos.mp (by omega)) e.le).2 e

noncomputable def systems (n : ℕ) (P : Fam (Fin n) → Prop) :=
  ((univ : Finset (Fin n)).powerset.powerset).filter P

noncomputable def extremum (n : ℕ) (P : Fam (Fin n) → Prop) :=
  (systems n P).sup card

theorem attains {n : ℕ} {P : Fam (Fin n) → Prop} (e : P ∅) :
    ∃ H, P H ∧ H.card = extremum n P ∧ ∀ A, P A → A.card ≤ H.card := by
  have mem : ∀ H, H ∈ systems n P ↔ P H := by
    intro H
    have all : H ⊆ (univ : Finset (Fin n)).powerset :=
      fun _ _ => mem_powerset.mpr (subset_univ _)
    simp only [systems,mem_filter,mem_powerset,all,true_and]
  obtain ⟨H,h,m⟩ := exists_max_image (systems n P) card ⟨∅,(mem _).mpr e⟩
  exact ⟨H,(mem _).mp h,le_antisymm (Finset.le_sup h) (Finset.sup_le m),fun A u => m A ((mem A).mpr u)⟩

noncomputable def density (k n : ℕ) := (extremum n (Avoid k) : ℝ) / (n : ℝ)^2
noncomputable def admDensity (k n : ℕ) := (extremum n (Adm k) : ℝ) / (n : ℝ)^2

noncomputable def pairs (G : Fam α) (r : ℕ) :=
  (V G).powersetCard 2 |>.filter (fun p => ∃ j ≤ r, Witness G p j)

end BES
end

-- EvenBES/Prune.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

def out (X : Finset α) (A : Fam α) := V A \ X

lemma outMono (s : S ⊆ T) : out X S ⊆ out X T :=
  fun _ h => mem_sdiff.mpr ⟨monoV s (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

lemma outIns {e : Finset α} : out X (insert e T) = (e \ X) ∪ out X T := by
  ext; simp only [out,V,biUnion_insert,id_eq,mem_sdiff,mem_union]; tauto

lemma components (cross : ∀ e ∈ E, (e \ X).card ≤ 2)
    (wide : ∀ T ⊆ E, T.Nonempty → T.card ≤ m →
      T.card < (out X T).card ∧ ((out X T).card ≤ T.card+1 → T.card < m))
    (pos : 1 ≤ m) : E.card ≤ (out X E).card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · simp
    let P := fun T : Fam α => T.Nonempty ∧ T.card ≤ m ∧ (out X T).card ≤ T.card+1
    have f : P {e} := by
      refine ⟨singleton_nonempty _,by simpa using pos,?_⟩
      simpa [out,V] using cross e he
    obtain ⟨T,t,mx⟩ := exists_max_image (E.powerset.filter P) card
      ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr he),f⟩⟩
    obtain ⟨u,w,l,c⟩ := mem_filter.mp t
    have s := mem_powerset.mp u
    obtain ⟨a,b⟩ := wide T s w l
    have r := b c
    have d : Disjoint (out X T) (out X (E \ T)) := by
      apply disjoint_left.mpr
      intro x h v
      obtain ⟨y,z,q⟩ := mem_biUnion.mp (mem_sdiff.mp v).1
      obtain ⟨ye,yn⟩ := mem_sdiff.mp z
      have meet : 0 < ((y \ X) ∩ out X T).card :=
        card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨q,(mem_sdiff.mp v).2⟩,h⟩⟩
      have cy := cross _ ye
      have cy' := card_union_add_card_inter (y \ X) (out X T)
      have i := card_insert_of_notMem yn
      have g : P (insert y T) := by
        refine ⟨insert_nonempty _ _,by omega,?_⟩
        rw [outIns]
        omega
      have := mx _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ye s),g⟩)
      omega
    have n := card_pos.mpr w
    have o := card_le_card s
    have z := card_sdiff_of_subset s
    have ss : E \ T ⊂ E := ssubset_iff_of_subset sdiff_subset |>.mpr (by
      obtain ⟨x,h⟩ := w
      exact ⟨x,s h,fun y => (mem_sdiff.mp y).2 h⟩)
    have y := ih _ ss (fun _ h => cross _ (sdiff_subset h))
      (fun _ h => wide _ (h.trans sdiff_subset))
    have j := card_le_card (union_subset (outMono (X:=X) s)
      (outMono (show E \ T ⊆ E from sdiff_subset)))
    rw [card_union_of_disjoint d] at j
    omega

end
end BES.Construct
end

-- EvenBES/PruneStep.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

lemma pruneStep (a : Avoid k G) (bad : ¬ Adm k G) :
    ∃ B ⊂ G, (V B).card+3 ≤ (V G).card ∧ G.card ≤ B.card + k + ((V G).card-3) := by
  let P := fun S : Fam α => S.Nonempty ∧ S.card ≤ k ∧ (V S).card ≤ S.card+1
  have n : (G.powerset.filter P).Nonempty := by
    by_contra z
    apply bad
    refine ⟨a.1,fun S s w l => ⟨?_,a.2 S s⟩⟩
    by_contra h
    exact z ⟨S,mem_filter.mpr ⟨mem_powerset.mpr s,w,l,by omega⟩⟩
  obtain ⟨S,t,mx⟩ := exists_max_image _ card n
  obtain ⟨u,ne,l,c⟩ := mem_filter.mp t
  have s := mem_powerset.mp u
  have lt : S.card < k := by
    by_contra b
    have := a.2 S s (by omega)
    omega
  have v : 3 ≤ (V S).card := by
    obtain ⟨e,h⟩ := ne
    have i : e ⊆ V S := fun _ m => mem_biUnion.mpr ⟨_,h,m⟩
    exact (a.1 e (s h)).ge.trans (card_le_card i)
  let E := (G \ S).filter fun e => ¬ Disjoint e (V S)
  let B := (G \ S) \ E
  have es : E ⊆ G \ S := filter_subset _ _
  have bs : B ⊆ G \ S := sdiff_subset
  have cross : ∀ e ∈ E, (e \ V S).card ≤ 2 := by
    intro e h
    have q := a.1 _ (mem_sdiff.mp (es h)).1
    have y := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp h).2)
    have z := card_sdiff_add_card_inter e (V S)
    omega
  have wide : ∀ T ⊆ E, T.Nonempty → T.card ≤ k-S.card →
      T.card < (out (V S) T).card ∧ ((out (V S) T).card ≤ T.card+1 → T.card < k-S.card) := by
    intro T ts tn tl
    have d : Disjoint S T := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (es (ts y))).2 x
    have y := card_union_of_disjoint d
    have w := union_subset s ((ts.trans es).trans sdiff_subset)
    have nz : (S ∪ T).Nonempty := ne.mono subset_union_left
    have q := card_pos.mpr tn
    have h := counts S T
    have z := card_sdiff_add_card_inter (V T) (V S)
    rw [inter_comm] at z
    unfold out
    constructor
    · by_contra b
      have r := mx _ (mem_filter.mpr ⟨mem_powerset.mpr w,nz,by omega,by omega⟩)
      omega
    intro r
    by_contra b
    have := a.2 _ w (by omega)
    omega
  have size := components cross wide (by omega)
  have lim := card_le_card (outMono (X:=V S) (es.trans sdiff_subset))
  unfold out at lim size
  rw [card_sdiff_of_subset (monoV s)] at lim
  have dis : V B ⊆ V G \ V S := by
    intro x h
    obtain ⟨e,m,r⟩ := mem_biUnion.mp h
    refine mem_sdiff.mpr ⟨monoV (bs.trans sdiff_subset) h,fun b => ?_⟩
    exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨bs m,fun d => disjoint_left.mp d r b⟩)
  have bv := card_le_card dis
  rw [card_sdiff_of_subset (monoV s)] at bv
  have vg := card_le_card (monoV s)
  have bc : B.card = (G \ S).card - E.card := card_sdiff_of_subset es
  have gc := card_sdiff_of_subset s
  have ec := card_le_card es
  have sc := card_le_card s
  have sp := card_pos.mpr ne
  exact ⟨B,⟨bs.trans sdiff_subset,fun h => by have := card_le_card h;omega⟩,by omega,by omega⟩

end
end BES.Construct
end

-- EvenBES/Seeds.lean
section
namespace BES.Seeds
open Finset Filter
abbrev System := Fam ℕ
def E3 : System := {{0,1,2},{1,3,4},{2,3,4}}
def J3 : System := {{0,1},{0,2},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}}

def cert (d : ℕ) (E J : System) : Bool :=
  decide (∀ e ∈ E, e.card = 3) &&
  decide (∀ p ∈ J, p.card = 2 ∧ p ⊆ V E) &&
  decide (∀ S ∈ E.powerset, 0 < S.card →
    S.card + 2 ≤ (V S).card ∧ ((V S).card = S.card + 2 →
    (3 ≤ S.card → d ∣ S.card) ∧ (S.card ≤ 2 → (V S).powersetCard 2 ⊆ J)))

set_option maxHeartbeats 5000000 in
theorem three : cert 3 E3 J3 = true ∧ E3.card = 3 ∧ J3.card = 8 := by decide +kernel

structure Valid (k d β : ℕ) (E J : System) : Prop where
  triple : Triple E
  ne : E.Nonempty
  pair : ∀ p ∈ J, p.card = 2 ∧ p ⊆ V E
  sparse : ∀ S ⊆ E, S.Nonempty → S.card ≤ k → S.card + 2 ≤ (V S).card
  divides : ∀ S ⊆ E, Tight S → S.card ≤ k → 3 ≤ S.card → d ∣ S.card
  paid : ∀ S ⊆ E, Tight S → S.card ≤ k → S.card ≤ β → (V S).powersetCard 2 ⊆ J

variable {k d β : ℕ} {E J : System}

theorem sound (c : cert d E J = true) (n : 0 < E.card) : Valid k d 2 E J := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨t,p⟩,h⟩ := c
  exact ⟨t,card_pos.mp n,p,fun S s u _ => (h S (mem_powerset.mpr s) (card_pos.mpr u)).1,
    fun S s u _ => ((h S (mem_powerset.mpr s) (card_pos.mpr u.1)).2 u.2).1,
    fun S s u _ => ((h S (mem_powerset.mpr s) (card_pos.mpr u.1)).2 u.2).2⟩

theorem admissible (hk : 4 ≤ k) (nd : ¬ d ∣ k) (h : Valid k d β E J) : Adm k E := by
  refine ⟨h.triple,fun S s n l => ⟨h.sparse S s n l,?_⟩⟩
  intro eq
  by_contra! bad
  have b := h.sparse S s n l
  exact nd (eq ▸ h.divides S s ⟨n,by omega⟩ l (by omega))

noncomputable def ratio (E J : System) := (E.card : ℝ)/(J.card : ℝ)

def Lift (k d : ℕ) : Prop :=
  ∀ β : ℕ, 2 ≤ β → ∀ E J, Valid k d β E J → ∀ ε : ℝ, 0 < ε →
    ∃ F L, Valid k d (2*β+1) F L ∧ ratio E J - ε ≤ ratio F L

theorem iterate (lift : Lift k d) (h : Valid k d 2 E J)
    (n : ℕ) (ε : ℝ) (pos : 0 < ε) :
    ∃ b F L, n+2 ≤ b ∧ Valid k d b F L ∧ ratio E J - ε ≤ ratio F L := by
  induction n generalizing ε with
  | zero => exact ⟨2,E,J,by omega,h,by linarith⟩
  | succ n ih =>
    obtain ⟨b,F,L,lo,v,w⟩ := ih (ε/2) (by linarith)
    obtain ⟨A,B,u,r⟩ := lift b (by omega) F L v (ε/2) (by linarith)
    exact ⟨_,A,B,by omega,u,by linarith⟩

theorem nonemptyPairs (hk : 2 ≤ k) (a : Adm k E) (n : E.Nonempty) :
    0 < (pairs E (k/2)).card := by
  classical
  obtain ⟨e,he⟩ := n
  have c := a.1 e he
  obtain ⟨p,s,t⟩ := exists_subset_card_eq (show 2 ≤ e.card by omega)
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨s.trans (Block.edgeV he),t⟩,
    1,by omega,t,{e},singleton_subset_iff.mpr he,Block.singleT c,card_singleton _,
    by rwa [Block.singleV]⟩⟩

end BES.Seeds
end

-- EvenBES/Chains.lean
section
open Finset
namespace BES.Chains
variable {α : Type} [DecidableEq α] {G S T A K : Fam α} {k : ℕ} {p q : Finset α}

def Forces (S : Fam α) (p : Finset α) (K : Fam α) : Prop :=
  ∀ A ⊆ S, Tight A → p ⊆ V A → K ⊆ A

structure Piece (G T K : Fam α) (p q : Finset α) : Prop where
  sub : T ⊆ G
  tight : Tight T
  core : K ⊆ T
  kt : Tight K
  size : K.card = 3 ∨ K.card = 4
  left : p.card = 2
  right : q.card = 2
  diff : p ≠ q
  pin : p ⊆ V T
  qin : q ⊆ V T
  first : Forces T p K
  last : Forces T q K

abbrev History (α : Type) := List (Fam α × Fam α)
inductive Trail (G : Fam α) : History α → Fam α → Finset α → Finset α → Fam α → Prop
  | one {T K : Fam α} {p q : Finset α} : Piece G T K p q → Trail G [(T,K)] T p q K
  | add {xs : History α} {S T J K : Fam α} {x p q : Finset α} : Trail G xs S x p J → Piece G T K p q →
      (∀ z ∈ xs, ¬ K ⊆ z.1 ∧ ¬ z.2 ⊆ T) →
      Trail G ((T,K)::xs) (S ∪ T) x q K

def total (xs : History α) := (xs.map fun z => z.1.card).sum
def Across (xs : History α) (S : Fam α) : Prop :=
  ∀ A ⊆ S, Tight A → (∃ z ∈ xs, A ⊆ z.1) ∨
    ∃ z ∈ xs, ∃ w ∈ xs, z ≠ w ∧ z.2 ⊆ A ∧ w.2 ⊆ A ∧
      Disjoint z.2 w.2 ∧ 6 ≤ A.card

inductive Joined (G : Fam α) : History α → Fam α → Finset α → Finset α → Prop
  | one {T K : Fam α} {p q : Finset α} : Piece G T K p q → Joined G [(T,K)] T p q
  | add {xs : History α} {S T K : Fam α} {x p q : Finset α} : Joined G xs S x p → Piece G T K p q → Disjoint S T →
      V S ∩ V T = p → Joined G ((T,K)::xs) (S ∪ T) x q

structure Result (k : ℕ) (G : Fam α) (xs : History α) (S : Fam α)
    (x p : Finset α) (J : Fam α) : Prop where
  sub : S ⊆ G
  tight : Tight S
  count : S.card = total xs
  small : total xs < k
  joined : Joined G xs S x p
  separated : xs.Pairwise (fun z w => Disjoint z.1 w.1)
  members : ∀ z ∈ xs, z.1 ⊆ S
  left : x ⊆ V S
  right : p ⊆ V S
  diff : x ≠ p
  tailCore : ∃ z ∈ xs, z.2 = J
  core : J ⊆ S
  size : J.card = 3 ∨ J.card = 4
  force : Forces S p J
  across : Across xs S

lemma splitTight (a : Adm k G) (hs : S ⊆ G) (ht : T ⊆ G)
    (s : Tight S) (t : Tight T) (bound : (S ∪ T).card ≤ k)
    (eq : V S ∩ V T = p) (pc : p.card = 2)
    (sub : A ⊆ S ∪ T) (ta : Tight A) (l : ¬ A ⊆ S) (r : ¬ A ⊆ T) :
    Tight (A ∩ S) ∧ Tight (A ∩ T) ∧ p ⊆ V (A ∩ S) ∧ p ⊆ V (A ∩ T) := by
  have as' : (A ∩ S).Nonempty := by
    by_contra h
    apply r
    intro e he
    exact (mem_union.mp (sub he)).resolve_left (fun m => h ⟨e,mem_inter.mpr ⟨he,m⟩⟩)
  have at' : (A ∩ T).Nonempty := by
    by_contra h
    apply l
    intro e he
    exact (mem_union.mp (sub he)).resolve_right (fun m => h ⟨e,mem_inter.mpr ⟨he,m⟩⟩)
  have u := sub.trans (union_subset hs ht)
  obtain ⟨st,_,se,_⟩ := uncross a u hs ta s as'
    ((card_le_card (union_subset sub subset_union_left)).trans bound)
  obtain ⟨tt,_,te,_⟩ := uncross a u ht ta t at'
    ((card_le_card (union_subset sub subset_union_right)).trans bound)
  have le : V (A ∩ S) ∩ V (A ∩ T) ⊆ p := by
    rw [← eq]
    exact inter_subset_inter (monoV inter_subset_right) (monoV inter_subset_right)
  have un : (A ∩ S) ∪ (A ∩ T) = A := by
    ext e
    simp only [mem_union,mem_inter]
    have h : e ∈ A → e ∈ S ∨ e ∈ T := fun he => mem_union.mp (sub he)
    grind
  have j := counts (A ∩ S) (A ∩ T)
  rw [un] at j
  have c := card_union_le (A ∩ S) (A ∩ T)
  rw [un] at c
  have m := ta.2
  have n := st.2
  have b := tt.2
  have E := eq_of_subset_of_card_le le (by omega)
  exact ⟨st,tt,E ▸ inter_subset_left,E ▸ inter_subset_right⟩

variable {xs : History α} {x : Finset α} {J : Fam α}

lemma fresh (a : Adm k G) (prev : Result k G xs S x p J)
    (f : Piece G T K p q) (new : ∀ z ∈ xs, ¬ K ⊆ z.1 ∧ ¬ z.2 ⊆ T)
    (bound : S.card + T.card ≤ k) : Disjoint S T := by
  by_contra h
  obtain ⟨t,_,e,_⟩ := uncross a prev.sub f.sub prev.tight f.tight
    (not_disjoint_iff_nonempty_inter.mp h) ((card_union_le _ _).trans bound)
  have m := f.first _ inter_subset_right t (by rw [e]; exact subset_inter prev.right f.pin)
  rcases prev.across K (m.trans inter_subset_left) f.kt with
    ⟨z,hz,l⟩ | ⟨_,_,_,_,_,_,_,_,c⟩
  · exact (new z hz).1 l
  · have := f.size
    omega

lemma extend (a : Adm k G) (prev : Result k G xs S x p J)
    (f : Piece G T K p q) (new : ∀ z ∈ xs, ¬ K ⊆ z.1 ∧ ¬ z.2 ⊆ T)
    (bound : S.card + T.card ≤ k) :
    Result k G ((T,K)::xs) (S ∪ T) x q K := by
  have d := fresh a prev f new bound
  have m := subset_inter prev.right f.pin
  have h := card_le_card m
  have pc := f.left
  obtain ⟨t,lt,c⟩ := glue a prev.sub f.sub prev.tight f.tight d bound (by omega)
  have eq := (eq_of_subset_of_card_le m (by omega)).symm
  have notOld : ¬ q ⊆ V S := by
    intro o
    have l := eq_of_subset_of_card_le (subset_inter o f.qin) (by rw [c,f.right])
    exact f.diff (eq.symm.trans l.symm)
  have split := fun A sub ta l r => splitTight (A := A) a prev.sub f.sub prev.tight
    f.tight ((card_union_le _ _).trans bound) eq pc sub ta l r
  have cs := card_union_of_disjoint d
  have co : (S ∪ T).card = total ((T,K)::xs) := by
    rw [cs,prev.count]
    simp [total, Nat.add_comm]
  refine ⟨union_subset prev.sub f.sub,t,co,by omega,.add prev.joined f d eq,
    List.pairwise_cons.mpr ⟨?_,prev.separated⟩,?_,prev.left.trans (monoV subset_union_left),
    f.qin.trans (monoV subset_union_right),fun e => notOld (e ▸ prev.left),
    ⟨(T,K),by simp,rfl⟩,f.core.trans subset_union_right,f.size,?_,?_⟩
  · exact fun z hz => Disjoint.mono_right (prev.members z hz) d.symm
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact subset_union_right
    · exact (prev.members z h).trans subset_union_left
  · intro A sub ta v
    by_cases r : A ⊆ T
    · exact f.last A r ta v
    have l : ¬ A ⊆ S := fun u => notOld (v.trans (monoV u))
    obtain ⟨_,rt,_,pr⟩ := split A sub ta l r
    exact (f.first _ inter_subset_right rt pr).trans inter_subset_left
  · intro A sub ta
    by_cases r : A ⊆ T
    · exact .inl ⟨(T,K),by simp,r⟩
    by_cases l : A ⊆ S
    · rcases prev.across A l ta with ⟨z,hz,g⟩ | ⟨z,hz,w,hw,u⟩
      · exact .inl ⟨z,List.mem_cons_of_mem _ hz,g⟩
      · exact .inr ⟨z,List.mem_cons_of_mem _ hz,w,List.mem_cons_of_mem _ hw,u⟩
    obtain ⟨st,rt,pl,pr⟩ := split A sub ta l r
    have ja : J ⊆ A := (prev.force _ inter_subset_right st pl).trans inter_subset_left
    have ka : K ⊆ A := (f.first _ inter_subset_right rt pr).trans inter_subset_left
    have dis := Disjoint.mono prev.core f.core d
    have lower := card_le_card (union_subset ja ka)
    rw [card_union_of_disjoint dis] at lower
    have j := prev.size
    have k' := f.size
    obtain ⟨z,hz,e⟩ := prev.tailCore
    have ne : z ≠ (T,K) := by
      intro u
      exact (new z hz).1 (by rw [u]; exact f.core)
    exact .inr ⟨z,List.mem_cons_of_mem _ hz,(T,K),by simp,ne,by rwa [e],ka,
      by rw [e]; exact dis,by omega⟩

theorem lemma54 (a : Adm k G) (seq : Trail G xs S x p J) (bound : total xs ≤ k) :
    Result k G xs S x p J := by
  induction seq with
  | @one T K p q f =>
    have c : total [(T,K)] = T.card := by simp [total]
    have l := (a.2 T f.sub f.tight.1 (by omega)).2
    have u := f.tight.2
    refine ⟨f.sub,f.tight,c.symm,by omega,.one f,by simp,?_,f.pin,f.qin,f.diff,
      ⟨(T,K),by simp,rfl⟩,f.core,f.size,f.last,?_⟩
    · intro z hz; simp at hz; subst z; exact Subset.rfl
    · exact fun A h _ => .inl ⟨(T,K),by simp,h⟩
  | @add xs S T J K x p q _ f new ih =>
    have e : total ((T,K)::xs) = T.card + total xs := by simp [total]
    have prev := ih (by omega)
    have co := prev.count
    exact extend a prev f new (by omega)

end BES.Chains
end

-- EvenBES/Lemma52.lean
section
open Finset SimpleGraph
namespace BES.Incidence
open Block
variable {α : Type} [DecidableEq α] {G B S T D : Fam α} {p q : Finset α} {k : ℕ}
open scoped Classical

def Closed (G S : Fam α) : Prop :=
  ∀ e ∈ G, (shadow S ∩ shadow {e}).Nonempty → e ∈ S
structure Component (G B : Fam α) : Prop where
  sub : B ⊆ G
  conn : Branch B
  closed : Closed G B

lemma shadowMono (h : S ⊆ T) : shadow S ⊆ shadow T := by
  intro p hp
  obtain ⟨pc,e,he,m⟩ := sh.mp hp
  exact sh.mpr ⟨pc,e,h he,m⟩

lemma absorb (cl : Closed G S) (b : Branch B) (h : B ⊆ G)
    (meet : (shadow S ∩ shadow B).Nonempty) : B ⊆ S := by
  induction b with
  | one e => exact singleton_subset_iff.mpr (cl e (singleton_subset_iff.mp h) meet)
  | @add A e br he edge ih =>
    have hg := singleton_subset_iff.mp (subset_union_right.trans h)
    have ag := subset_union_left.trans h
    obtain ⟨p,hp⟩ := edge
    obtain ⟨pa,pe⟩ := mem_inter.mp hp
    obtain ⟨q,hq⟩ := meet
    rw [shadowUnion] at hq
    obtain ⟨qs,qt⟩ := mem_inter.mp hq
    rcases mem_union.mp qt with qa|qe
    · have u := ih ag ⟨q,mem_inter.mpr ⟨qs,qa⟩⟩
      exact union_subset u (singleton_subset_iff.mpr
        (cl e hg ⟨p,mem_inter.mpr ⟨shadowMono u pa,pe⟩⟩))
    · have u := singleton_subset_iff.mpr (cl e hg ⟨q,mem_inter.mpr ⟨qs,qe⟩⟩)
      exact union_subset (ih ag ⟨p,mem_inter.mpr ⟨shadowMono u pe,pa⟩⟩) u

lemma selfMeet (a : Adm k G) (h : S ⊆ G) (n : S.Nonempty) :
    (shadow S).Nonempty := by
  obtain ⟨e,he⟩ := n
  obtain ⟨p,m,c⟩ := exists_subset_card_eq (show 2 ≤ e.card by rw [a.1 _ (h he)]; decide)
  exact ⟨p,sh.mpr ⟨c,e,he,m⟩⟩

lemma splitClosed (a : Adm k G) (cl : Closed G S) (b : Component G B) :
    B ⊆ S ∨ Disjoint S B := by
  by_cases d : Disjoint S B
  · exact .inr d
  obtain ⟨p,hp⟩ := selfMeet a (inter_subset_right.trans b.sub)
    (not_disjoint_iff_nonempty_inter.mp d)
  exact .inl (absorb cl b.conn b.sub ⟨p,mem_inter.mpr
    ⟨shadowMono inter_subset_left hp,shadowMono inter_subset_right hp⟩⟩)

lemma unique (b : Component G B) (d : Component G D)
    (x : p ∈ shadow B) (y : p ∈ shadow D) : B = D :=
  Subset.antisymm (absorb d.closed b.conn b.sub ⟨p,mem_inter.mpr ⟨y,x⟩⟩)
    (absorb b.closed d.conn d.sub ⟨p,mem_inter.mpr ⟨x,y⟩⟩)

lemma branchNE (b : Branch B) : B.Nonempty := by
  induction b with
  | one => simp
  | add _ _ _ ih => exact ih.mono subset_union_left

theorem grow (a : Adm k G) (b : Component G B) (s : Branch S) (h : S ⊆ B)
    {r : ℕ} (lo : S.card ≤ r) (hi : r ≤ B.card) :
    ∃ R ⊆ B, Branch R ∧ S ⊆ R ∧ R.card = r := by
  induction r,lo using Nat.le_induction with
  | base => exact ⟨S,h,s,Subset.rfl,rfl⟩
  | succ r _ ih =>
    obtain ⟨R,sub,br,seed,c⟩ := ih (by omega)
    have n : ¬ Closed B R := by
      intro cl
      obtain ⟨p,hp⟩ := selfMeet a (sub.trans b.sub) (branchNE br)
      have u := absorb cl b.conn Subset.rfl ⟨p,mem_inter.mpr ⟨hp,shadowMono sub hp⟩⟩
      have := card_le_card u
      omega
    unfold Closed at n
    push Not at n
    obtain ⟨f,hf,m,out⟩ := n
    refine ⟨R ∪ {f},union_subset sub (singleton_subset_iff.mpr hf),.add br out m,
      seed.trans subset_union_left,?_⟩
    rw [card_union_of_disjoint (show Disjoint R {f} by simpa using out),card_singleton,c]

lemma small (a : Adm k G) (b : Component G B) (hk : 2 ≤ k) :
    B.card < k ∧ Tight B := by
  have lt : B.card < k := by
    by_contra! bad
    obtain ⟨e,he⟩ := branchNE b.conn
    obtain ⟨R,h,r,_,c⟩ := grow a b (.one e) (singleton_subset_iff.mpr he)
      (by rw [card_singleton]; omega) bad
    have t := (branchCount a r (h.trans b.sub) (by omega)).1
    have l := (a.2 R (h.trans b.sub) t.1 (by omega)).2 c
    have := t.2
    omega
  exact ⟨lt,(branchCount a b.conn b.sub lt.le).1⟩

lemma choosePart (a : Adm k G) (b : Component G B) (hk : 2 ≤ k)
    (m : p ∈ near B) {r : ℕ} (lo : 1 ≤ r) (hi : r ≤ B.card)
    (ok : 2 ≤ r ∨ p ∈ shadow B) :
    ∃ R ⊆ B, Tight R ∧ p ⊆ V R ∧ R.card = r := by
  have seed : ∃ A ⊆ B, Branch A ∧ p ⊆ V A ∧ A.card ≤ r := by
    rcases ok with two|shad
    · rcases nr.mp m with ⟨_,A,h,t,c,v⟩|⟨_,A,h,t,c,v⟩
      · exact ⟨A,h,shortBranch a (h.trans b.sub) t (.inl c),v,by omega⟩
      · exact ⟨A,h,shortBranch a (h.trans b.sub) t (.inr c),v,by omega⟩
    · obtain ⟨_,e,he,pe⟩ := sh.mp shad
      exact ⟨{e},singleton_subset_iff.mpr he,.one e,by rwa [singleV],by simpa⟩
  obtain ⟨A,h,br,v,c⟩ := seed
  obtain ⟨R,u,w,z,y⟩ := grow a b br h c hi
  have l := (small a b hk).1
  exact ⟨R,u,(branchCount a w (u.trans b.sub) (by omega)).1,v.trans (monoV z),y⟩

lemma notShadow (_a : Adm k G) (_b : Component G B)
    (m : p ∈ near B) (n : p ∉ shadow B) : 2 ≤ B.card := by
  rcases nr.mp m with ⟨pc,A,h,_,c,v⟩|⟨_,A,h,_,c,_⟩
  · obtain ⟨e,rfl⟩ := card_eq_one.mp c
    rw [singleV] at v
    exact (n (sh.mpr ⟨pc,e,singleton_subset_iff.mp h,v⟩)).elim
  · have := card_le_card h
    omega

lemma orient (a : Adm k G) (b : Component G B) (hk : 2 ≤ k) (c : B.card = 2)
    (x : p ∈ near B) (y : q ∈ near B) (ne : p ≠ q) :
    p ∈ shadow B ∨ q ∈ shadow B := by
  by_contra! bad
  have t := (small a b hk).2.2
  have s := (branchCount a b.conn b.sub (by omega)).2.1
  have sub : insert p (insert q (shadow B)) ⊆ (V B).powersetCard 2 := by
    intro r hr
    have m : r ∈ near B := by
      rcases mem_insert.mp hr with rfl|u
      · exact x
      rcases mem_insert.mp u with rfl|v
      · exact y
      exact shNear (tripleSub a b.sub) v
    exact mem_powersetCard.mpr (nv m)
  have l := card_le_card sub
  rw [card_insert_of_notMem (by simp [ne,bad.1]),card_insert_of_notMem bad.2,
    card_powersetCard,t,c,show Nat.choose (2+2) 2 = 6 by decide] at l
  omega

def Trim (S : Fam α) (p : Finset α) : Prop :=
  ∃ R ⊆ S, Tight R ∧ p ⊆ V R ∧ R.card + 1 = S.card

lemma joinBound (s : Tight S) (t : Tight T) (d : Disjoint S T)
    (pc : p.card = 2) (x : p ⊆ V S) (y : p ⊆ V T) :
    (V (S ∪ T)).card ≤ (S ∪ T).card + 2 := by
  have i := card_le_card (subset_inter x y)
  have u := counts S T
  have l := s.2
  have m := t.2
  rw [card_union_of_disjoint d]
  omega

theorem truncate (a : Adm k G) (hk : 2 ≤ k) (b : Component G B)
    (s : Tight S) (short : Trim S p) (x : p ⊆ V S) (y : p ∈ near B)
    (d : Disjoint S B) (lt : S.card < k) (cross : k ≤ S.card + B.card) :
    ∃ F ⊆ S ∪ B, F.card = k ∧ (V F).card ≤ k + 2 := by
  by_cases ok : 2 ≤ k - S.card ∨ p ∈ shadow B
  · obtain ⟨R,h,t,v,c⟩ := choosePart a b hk y (r := k - S.card)
      (by omega) (by omega) ok
    have dis := Disjoint.mono_right h d
    have eq : (S ∪ R).card = k := by rw [card_union_of_disjoint dis]; omega
    exact ⟨S ∪ R,union_subset_union Subset.rfl h,eq,
      by rw [← eq]; exact joinBound s t dis (nv y).2 x v⟩
  · push Not at ok
    have two := notShadow a b y ok.2
    obtain ⟨R,h,t,v,c⟩ := choosePart a b hk y (r := 2) (by decide) two (.inl le_rfl)
    obtain ⟨L,u,l,w,z⟩ := short
    have dis := Disjoint.mono u h d
    have eq : (L ∪ R).card = k := by rw [card_union_of_disjoint dis]; omega
    exact ⟨L ∪ R,union_subset_union u h,eq,
      by rw [← eq]; exact joinBound l t dis (nv y).2 w v⟩

lemma closedUnion (s : Closed G S) (t : Closed G T) : Closed G (S ∪ T) := by
  intro e he m
  obtain ⟨p,hp⟩ := m
  rw [shadowUnion] at hp
  obtain ⟨l,r⟩ := mem_inter.mp hp
  rcases mem_union.mp l with x|y
  · exact mem_union_left _ (s e he ⟨p,mem_inter.mpr ⟨x,r⟩⟩)
  · exact mem_union_right _ (t e he ⟨p,mem_inter.mpr ⟨y,r⟩⟩)

lemma apart (a : Adm k G) (b : Component G B) (d : Component G D)
    (ne : B ≠ D) : Disjoint B D := by
  by_contra bad
  obtain ⟨p,hp⟩ := selfMeet a (inter_subset_left.trans b.sub)
    (not_disjoint_iff_nonempty_inter.mp bad)
  exact ne (unique b d (shadowMono inter_subset_left hp) (shadowMono inter_subset_right hp))

theorem component_iff (a : Adm k G) :
    Component G B ↔ B ⊆ G ∧ Branch B ∧ ∀ D ⊆ G, Branch D → B ⊆ D → D ⊆ B := by
  constructor
  · intro b
    refine ⟨b.sub,b.conn,?_⟩
    intro D h t u
    obtain ⟨p,hp⟩ := selfMeet a b.sub (branchNE b.conn)
    exact absorb b.closed t h ⟨p,mem_inter.mpr ⟨hp,shadowMono u hp⟩⟩
  · rintro ⟨sub,br,maxi⟩
    refine ⟨sub,br,?_⟩
    intro e he m
    by_contra n
    have u := maxi _ (union_subset sub (singleton_subset_iff.mpr he))
      (.add br n m) subset_union_left
    exact n (u (by simp))

theorem componentExists (a : Adm k G) {e : Finset α} (h : e ∈ G) :
    ∃ B, Component G B ∧ e ∈ B := by
  obtain ⟨B,sub,⟨b,m⟩,maxi⟩ := largest (C := G) (fun T => Branch T ∧ e ∈ T)
    ⟨{e},singleton_subset_iff.mpr h,.one e,mem_singleton_self _⟩
  refine ⟨B,(component_iff a).mpr ⟨sub,b,?_⟩,m⟩
  intro D u t v
  exact (eq_of_subset_of_card_le v (maxi D u ⟨t,v m⟩)).symm.subset

structure Core (G : Fam α) (L : Fam α → Prop) (P : Finset α → Prop) : Prop where
  seed : ∃ p, P p
  left : ∀ B, L B → Component G B ∧
    ∃ p q, p ≠ q ∧ P p ∧ P q ∧ p ∈ near B ∧ q ∈ near B
  right : ∀ p, P p → ∃ B D, B ≠ D ∧ L B ∧ L D ∧ p ∈ near B ∧ p ∈ near D

variable {L : Fam α → Prop} {P : Finset α → Prop}

lemma nextBranch (c : Core G L P) (h : P p) (B : Fam α) :
    ∃ D, B ≠ D ∧ L D ∧ p ∈ near D := by
  obtain ⟨D,E,ne,d,e,x,y⟩ := c.right p h
  by_cases eq : B = D
  · exact ⟨E,eq ▸ ne,e,y⟩
  · exact ⟨D,eq,d,x⟩

lemma nextPair (c : Core G L P) (h : L B) (p : Finset α) :
    ∃ q, p ≠ q ∧ P q ∧ q ∈ near B := by
  obtain ⟨_,r,s,ne,d,e,x,y⟩ := c.left B h
  by_cases eq : p = r
  · subst p; exact ⟨s,ne,e,y⟩
  · exact ⟨r,eq,d,x⟩

def Prefix (G : Fam α) (L : Fam α → Prop) (S : Fam α) : Prop :=
  Closed G S ∧ Tight S ∧ ∃ p B, L B ∧ Disjoint S B ∧
    p ∈ near B ∧ p ⊆ V S ∧ Trim S p

lemma start (a : Adm k G) (hk : 2 ≤ k) (c : Core G L P) :
    ∃ S ⊆ G, S.card < k ∧ L S ∧ Prefix G L S := by
  obtain ⟨p,hp⟩ := c.seed
  obtain ⟨A,D,ne,u,v,x,y⟩ := c.right p hp
  have ca := (c.left A u).1
  have cd := (c.left D v).1
  have big : ∃ B, L B ∧ 2 ≤ B.card := by
    by_cases h : p ∈ shadow A
    · exact ⟨D,v,notShadow a cd y (fun w => ne (unique ca cd h w))⟩
    · exact ⟨A,u,notShadow a ca x h⟩
  obtain ⟨B,hB,bigB⟩ := big
  obtain ⟨b,r,s,rs,pr,ps,m,n⟩ := c.left B hB
  have usable : ∃ q, P q ∧ q ∈ near B ∧ (2 ≤ B.card-1 ∨ q ∈ shadow B) := by
    by_cases z : B.card = 2
    · rcases orient a b hk z m n rs with l|l
      · exact ⟨r,pr,m,.inr l⟩
      · exact ⟨s,ps,n,.inr l⟩
    · exact ⟨r,pr,m,.inl (by omega)⟩
  obtain ⟨q,pq,mem,ok⟩ := usable
  obtain ⟨E,diff,leE,edge⟩ := nextBranch c pq B
  obtain ⟨R,h,t,w,z⟩ := choosePart a b hk mem (r := B.card-1) (by omega) (by omega) ok
  exact ⟨B,b.sub,(small a b hk).1,hB,b.closed,(small a b hk).2,q,E,leE,apart a b (c.left E leE).1 diff,
    edge,(nv mem).1,R,h,t,w,by omega⟩

lemma advance (a : Adm k G) (hk : 2 ≤ k) (c : Core G L P)
    (sub : S ⊆ G) (cl : Closed G S) (s : Tight S) (lb : L B)
    (d : Disjoint S B) (m : p ∈ near B) (v : p ⊆ V S) (tr : Trim S p)
    (below : S.card + B.card < k) : Prefix G L (S ∪ B) := by
  have b := (c.left B lb).1
  have t := (small a b hk).2
  have pc := (nv m).2
  have pv := (nv m).1
  have i := card_le_card (subset_inter v pv)
  obtain ⟨u,_,ic⟩ := glue a sub b.sub s t d below.le (by omega)
  obtain ⟨q,ne,pq,mq⟩ := nextPair c lb p
  obtain ⟨D,diff,ld,w⟩ := nextBranch c pq B
  have dc := (c.left D ld).1
  have fresh : Disjoint S D := by
    rcases splitClosed a cl dc with h|h
    · have z := subset_inter ((nv w).1.trans (monoV h)) (nv mq).1
      have eqp := eq_of_subset_of_card_le (subset_inter v pv) (by omega)
      have eqq := eq_of_subset_of_card_le z (by rw [ic,(nv mq).2])
      exact (ne (eqp.trans eqq.symm)).elim
    · exact h
  have dis := disjoint_union_left.mpr ⟨fresh,apart a b dc diff⟩
  refine ⟨closedUnion cl b.closed,u,q,D,ld,dis,w,(nv mq).1.trans (monoV subset_union_right),?_⟩
  obtain ⟨R,h,r,z,y⟩ := tr
  have rd := Disjoint.mono_left h d
  have ri := card_le_card (subset_inter z pv)
  have rt := (glue a (h.trans sub) b.sub r t rd (by omega) (by omega)).1
  refine ⟨R ∪ B,union_subset_union h Subset.rfl,rt,
    (nv mq).1.trans (monoV subset_union_right),?_⟩
  rw [card_union_of_disjoint rd,card_union_of_disjoint d]
  omega

def FromBranches (L : Fam α → Prop) (S : Fam α) : Prop :=
  ∀ e ∈ S, ∃ B, L B ∧ e ∈ B

theorem extractK (a : Adm k G) (hk : 2 ≤ k) (c : Core G L P) :
    ∃ F ⊆ G, F.card = k ∧ (V F).card ≤ k + 2 ∧ FromBranches L F := by
  obtain ⟨A,ha,smallA,la,init⟩ := start a hk c
  obtain ⟨S,sub,⟨lt,src,cl,s,p,B,lb,d,m,v,tr⟩,maxi⟩ := largest (C := G)
    (fun X => X.card < k ∧ FromBranches L X ∧ Prefix G L X)
    ⟨A,ha,smallA,fun e he => ⟨A,la,he⟩,init⟩
  have b := (c.left B lb).1
  have all := union_subset sub b.sub
  have src' : FromBranches L (S ∪ B) := by
    intro e he
    rcases mem_union.mp he with l|r
    · exact src e l
    · exact ⟨B,lb,r⟩
  have cross : k ≤ S.card + B.card := by
    by_contra! below
    have l := maxi _ all ⟨by rw [card_union_of_disjoint d]; exact below,src',
      advance a hk c sub cl s lb d m v tr below⟩
    have z := card_pos.mpr (branchNE b.conn)
    rw [card_union_of_disjoint d] at l
    omega
  obtain ⟨F,h,w,z⟩ := truncate a hk b s tr v m d lt cross
  exact ⟨F,h.trans all,w,z,fun e he => src' e (h he)⟩

abbrev Vertex (α : Type) := Sum (Fam α) (Finset α)

def Inc (G : Fam α) (R : Fam α → Finset α → Prop) : Vertex α → Vertex α → Prop
  | .inl B, .inr p => Component G B ∧ R B p
  | .inr p, .inl B => Component G B ∧ R B p
  | _, _ => False

def graph (G : Fam α) (R : Fam α → Finset α → Prop) : SimpleGraph (Vertex α) where
  Adj := Inc G R
  symm := by constructor; intro x y h; cases x <;> cases y <;> exact h
  loopless := by constructor; intro x; cases x <;> exact id

variable {R : Fam α → Finset α → Prop} {v : Vertex α}

noncomputable def allPairs (G : Fam α) := graph G (fun B p => p ∈ near B)

end BES.Incidence
end

-- EvenBES/Reserve.lean
section
open Finset SimpleGraph
namespace BES.Reserve
open Block Incidence
variable {α : Type} [DecidableEq α] {G B D E K F W X Y : Fam α} {p q : Finset α} {k : ℕ}

structure Link (G B D X Y : Fam α) (p : Finset α) : Prop where
  b : Component G B
  d : Component G D
  ne : B ≠ D
  x : X ⊆ B
  y : Y ⊆ D
  tx : Tight X
  ty : Tight Y
  pc : p.card = 2
  px : p ⊆ V X
  py : p ⊆ V Y
  kind : X.card = 1 ∨ (X.card = 2 ∧ p ∉ shadow G)
  dy : Y.card = 2
  tip : p ∉ shadow Y

def Initial (G K F : Fam α) : Prop :=
  F = K ∨ ∃ e ∈ G, ∃ r : Finset α, r.card = 2 ∧ r ⊆ V K ∧ r ⊆ e ∧
    r ∉ shadow K ∧ F = K ∪ {e}

structure Attached (G K F W : Fam α) (q : Finset α) : Prop where
  sub : W ⊆ G
  sep : Disjoint F W
  tight : Tight W
  pc : q.card = 2
  meets : V W ∩ V F = q
  onKernel : q ⊆ V K
  fresh : (V W \ V F).card = W.card
  shape : (W.card = 1 ∧ q ∈ shadow K) ∨ (W.card = 2 ∧ q ∉ shadow W)
  full : Tight (F ∪ W)

lemma propagate {β : Type} {H : SimpleGraph β} {x y : β} (r : H.Reachable x y)
    (P : β → Prop) (step : ∀ u v, H.Adj u v → P u → P v) (h : P x) : P y := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact h
  | cons i _ ih => exact ih (step _ _ i h)

lemma leave (r : (allPairs G).Reachable (.inl B) (.inl E)) (eb : E ≠ B) (ed : E ≠ D) :
    ∃ T, Component G T ∧ T ≠ B ∧ T ≠ D ∧ ∃ q, q ∈ near T ∧ (q ∈ near B ∨ q ∈ near D) := by
  by_contra bad
  let P : Vertex α → Prop
    | .inl Z => Z = B ∨ Z = D
    | .inr z => z ∈ near B ∨ z ∈ near D
  have step : ∀ u v, (allPairs G).Adj u v → P u → P v := by
    intro u v i hu
    cases u <;> cases v
    · exact False.elim i
    · rename_i A z
      change Component G A ∧ z ∈ near A at i
      change A = B ∨ A = D at hu
      change z ∈ near B ∨ z ∈ near D
      rcases hu with rfl|rfl
      · exact .inl i.2
      · exact .inr i.2
    · rename_i z A
      change Component G A ∧ z ∈ near A at i
      change A = B ∨ A = D
      by_contra! h
      exact bad ⟨A,i.1,h.1,h.2,z,i.2,hu⟩
    · exact False.elim i
  exact (propagate r P step (show B = B ∨ B = D from .inl rfl) : E = B ∨ E = D).elim eb ed

lemma kernel (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) :
    X ∪ Y ⊆ G ∧ Tight (X ∪ Y) ∧ (X ∪ Y).card ≤ 4 := by
  have d := Disjoint.mono l.x l.y (apart a l.b l.d l.ne)
  have s := l.kind
  have t := l.dy
  have h := card_le_card (subset_inter l.px l.py)
  have c := l.pc
  have m := l.x.trans l.b.sub
  have n := l.y.trans l.d.sub
  refine ⟨union_subset m n,(glue a m n l.tx l.ty d (by omega) (by omega)).1,?_⟩
  rw [card_union_of_disjoint d]
  omega

lemma exhausted (a : Adm k G) (l : Link G B D X Y p) (cl : Closed G (X ∪ Y)) :
    X = B ∧ Y = D := by
  have full : ∀ A Z : Fam α, Component G A → Z ⊆ A → Z.Nonempty →
      Z ⊆ X ∪ Y → A ⊆ X ∪ Y := by
    intro A Z ca za nz sub
    obtain ⟨r,hr⟩ := selfMeet a (za.trans ca.sub) nz
    exact absorb cl ca.conn ca.sub ⟨r,mem_inter.mpr ⟨shadowMono sub hr,shadowMono za hr⟩⟩
  have u := full B X l.b l.x l.tx.1 subset_union_left
  have v := full D Y l.d l.y l.ty.1 subset_union_right
  have d := apart a l.b l.d l.ne
  constructor
  · refine Subset.antisymm l.x ?_
    intro e he
    exact (mem_union.mp (u he)).resolve_right (fun h => disjoint_left.mp d he (l.y h))
  · refine Subset.antisymm l.y ?_
    intro e he
    exact (mem_union.mp (v he)).resolve_left (fun h => disjoint_left.mp d (l.x h) he)

lemma extra (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p)
    (cl : Closed G (X ∪ Y)) (m : q ∈ near B ∨ q ∈ near D) :
    q ∈ shadow (X ∪ Y) ∨ (q = p ∧ X.card = 2 ∧ p ∉ shadow G) := by
  obtain ⟨rfl,rfl⟩ := exhausted a l cl
  rw [shadowUnion]
  have byTip : q = p → q ∈ shadow X ∪ shadow Y ∨
      (q = p ∧ X.card = 2 ∧ p ∉ shadow G) := by
    intro eq
    rcases l.kind with c|h
    · obtain ⟨e,rfl⟩ := card_eq_one.mp c
      have pe := l.px
      rw [singleV] at pe
      subst q
      exact .inl (mem_union_left _ (sh.mpr ⟨l.pc,e,mem_singleton_self _,pe⟩))
    · exact .inr ⟨eq,h⟩
  by_cases eq : q = p
  · exact byTip eq
  left
  rcases m with x|y
  · apply mem_union_left
    by_contra n
    have two := notShadow a l.b x n
    rcases l.kind with c|⟨c,u⟩
    · omega
    have w : p ∈ near X := nr.mpr (.inr ⟨l.pc,X,Subset.rfl,l.tx,c,l.px⟩)
    exact u (shadowMono l.b.sub ((orient a l.b (by omega) c x w eq).resolve_left n))
  · have w : p ∈ near Y := nr.mpr (.inr ⟨l.pc,Y,Subset.rfl,l.ty,l.dy,l.py⟩)
    exact mem_union_right _ ((orient a l.d (by omega) l.dy y w eq).resolve_right l.tip)

lemma raw (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p)
    (r : (allPairs G).Reachable (.inl B) (.inl E)) (eb : E ≠ B) (ed : E ≠ D) :
    ∃ W q, W ⊆ G ∧ Disjoint (X ∪ Y) W ∧ Tight W ∧
      q.card = 2 ∧ q ⊆ V (X ∪ Y) ∧ q ⊆ V W ∧
      ((W.card = 1 ∧ q ∈ shadow (X ∪ Y)) ∨
       (W.card = 2 ∧ q ∉ shadow W ∧ (q ∈ shadow (X ∪ Y) ∨
          (q = p ∧ X.card = 2 ∧ p ∉ shadow G)))) := by
  by_cases cl : Closed G (X ∪ Y)
  · obtain ⟨T,ct,tb,td,q,w,m⟩ := leave r eb ed
    have shape := extra a hk l cl m
    have nc : q ∉ shadow T := by
      intro u
      rcases shape with h|⟨e,_,n⟩
      · rw [shadowUnion] at h
        rcases mem_union.mp h with x|y
        · exact tb (unique ct l.b u (shadowMono l.x x))
        · exact td (unique ct l.d u (shadowMono l.y y))
      · subst q; exact n (shadowMono ct.sub u)
    have v : q ⊆ V (X ∪ Y) := by
      rcases shape with h|⟨e,_⟩
      · obtain ⟨_,f,hf,s⟩ := sh.mp h
        exact s.trans (edgeV hf)
      · subst q; exact l.px.trans (monoV subset_union_left)
    rcases nr.mp w with ⟨c,W,h,t,n,z⟩|⟨c,W,h,t,n,z⟩
    · obtain ⟨e,rfl⟩ := card_eq_one.mp n
      rw [singleV] at z
      exact (nc (sh.mpr ⟨c,e,singleton_subset_iff.mp h,z⟩)).elim
    have d := disjoint_union_left.mpr
      ⟨Disjoint.mono l.x h (apart a l.b ct tb.symm),Disjoint.mono l.y h (apart a l.d ct td.symm)⟩
    exact ⟨W,q,h.trans ct.sub,d,t,c,v,z,.inr ⟨n,fun i => nc (shadowMono h i),shape⟩⟩
  · unfold Closed at cl
    push Not at cl
    obtain ⟨e,he,⟨q,hq⟩,n⟩ := cl
    obtain ⟨s,u⟩ := mem_inter.mp hq
    obtain ⟨c,f,hf,v⟩ := sh.mp s
    obtain ⟨_,g,hg,z⟩ := sh.mp u
    exact ⟨{e},q,singleton_subset_iff.mpr he,by simpa using n,singleT (a.1 e he),
      c,v.trans (edgeV hf),z.trans (edgeV hg),.inl ⟨card_singleton _,s⟩⟩

lemma lift (a : Adm k G) (hk : 8 ≤ k) (sub : K ⊆ G) (t : Tight K) (b : K.card ≤ 4)
    (init : Initial G K F) (u : W ⊆ G) (d : Disjoint K W) (w : Tight W)
    (c : q.card = 2) (v : q ⊆ V K) (z : q ⊆ V W)
    (shape : (W.card = 1 ∧ q ∈ shadow K) ∨ (W.card = 2 ∧ q ∉ shadow W)) :
    Attached G K F W q := by
  have wc : W.card ≤ 2 := by omega
  have eq : V W ∩ V K = q := by
    have l := subset_inter z v
    have i := card_le_card l
    have e := (glue a u sub w t d.symm (by omega) (by omega)).2.2
    exact (eq_of_subset_of_card_le l (by omega)).symm
  have data : F ⊆ G ∧ Tight F ∧ F.card ≤ 5 ∧ K ⊆ F ∧ Disjoint F W := by
    rcases init with rfl|⟨e,he,r,rc,rv,re,rn,rfl⟩
    · exact ⟨sub,t,by omega,Subset.rfl,d⟩
    have ds : Disjoint K {e} := by
      have out : e ∉ K := fun h => rn (sh.mpr ⟨rc,e,h,re⟩)
      simpa using out
    have n : e ∉ W := by
      intro m
      have rq := subset_inter (re.trans (edgeV m)) rv
      rw [eq] at rq
      have requal := eq_of_subset_of_card_le rq (by omega)
      rcases shape with ⟨_,h⟩|⟨_,h⟩
      · exact rn (requal.symm ▸ h)
      · exact h (requal ▸ sh.mpr ⟨rc,e,m,re⟩)
    have vv : r ⊆ V {e} := by rwa [singleV]
    have i := card_le_card (subset_inter rv vv)
    have l := singleton_subset_iff.mpr he
    have e1 := card_singleton e
    have m := (glue a sub l t (singleT (a.1 _ he)) ds (by omega) (by omega)).1
    exact ⟨union_subset sub l,m,by rw [card_union_of_disjoint ds]; omega,
      subset_union_left,disjoint_union_left.mpr ⟨d,by simpa using n⟩⟩
  obtain ⟨h,ft,fc,s,ds⟩ := data
  have l := subset_inter (v.trans (monoV s)) z
  have i := card_le_card l
  obtain ⟨full,_,e⟩ := glue a h u ft w ds (by omega) (by omega)
  have j := eq_of_subset_of_card_le l (by omega)
  exact ⟨u,ds,w,c,by rw [inter_comm,j],v,by rw [card_sdiff,e,w.2]; omega,shape,full⟩

theorem lemma53 (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p)
    (r : (allPairs G).Reachable (.inl B) (.inl E)) (eb : E ≠ B) (ed : E ≠ D)
    (init : Initial G (X ∪ Y) F) :
    ∃ W q, Attached G (X ∪ Y) F W q ∧
      (q ∈ shadow (X ∪ Y) ∨ (q = p ∧ X.card = 2 ∧ p ∉ shadow G)) := by
  obtain ⟨sub,t,b⟩ := kernel a hk l
  obtain ⟨W,q,u,d,w,c,v,z,m⟩ := raw a hk l r eb ed
  refine ⟨W,q,lift a hk sub t b init u d w c v z ?_,?_⟩
  · exact m.imp_right (fun h => ⟨h.1,h.2.1⟩)
  · exact m.elim (fun h => .inl h.2) (fun h => h.2.2)

end BES.Reserve
end

-- EvenBES/TypeA.lean
section
open Finset
namespace BES.TypeA
open Finset Block Chains Reserve Incidence
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]
variable {G S T W F : Fam α} {k : ℕ} {p q : Finset α} {I : Finset ι}

def Core (I : Finset ι) (M : ι → Fam α) : Prop :=
  ∀ i ∈ I, ∀ p ∈ M i, ∃ j ∈ I, j ≠ i ∧ p ∈ M j
def Forest (I : Finset ι) (M : ι → Fam α) : Prop :=
  ∀ J ⊆ I, J.Nonempty → ¬ Core J M

variable {M : ι → Fam α}
theorem forestCard (h : Forest I M) (V : Fam α) (sub : ∀ i ∈ I, M i ⊆ V) :
    I.card ≤ V.card := by
  induction I using Finset.strongInductionOn generalizing V with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|ne
    · simp
    have l := h I Subset.rfl ne
    unfold Core at l
    push Not at l
    obtain ⟨i,hi,p,hp,only⟩ := l
    have f : Forest (I.erase i) M := fun J u => h J (u.trans (erase_subset _ _))
    have b : ∀ j ∈ I.erase i, M j ⊆ V.erase p := by
      intro j hj q hq
      obtain ⟨d,m⟩ := mem_erase.mp hj
      exact mem_erase.mpr ⟨fun e => only j m d (e ▸ hq),sub j m hq⟩
    have c := ih _ (erase_ssubset hi) f _ b
    rw [card_erase_of_mem hi,card_erase_of_mem (sub i hi hp)] at c
    have pos := card_pos.mpr (show V.Nonempty from ⟨p,sub i hi hp⟩)
    omega

omit [DecidableEq ι]
structure Data (G : Fam α) (I : Finset ι) (R M W : ι → Fam α) (P : ι → Finset α) : Prop where
  card : ∀ i ∈ I, (R i).card = 3
  inj : ∀ i ∈ I, ∀ j ∈ I, R i ⊆ R j → i = j
  pair : ∀ i ∈ I, (M i).card = 2
  piece : ∀ i ∈ I, ∀ p ∈ M i, ∀ q ∈ M i, p ≠ q → Piece G (R i) (R i) p q
  reserve : ∀ i ∈ I, Attached G (R i) (R i) (W i) (P i)
  covered : ∀ i ∈ I, P i ∈ shadow (R i)

variable {R Ws : ι → Fam α} {P : ι → Finset α} {J : Finset ι}
variable {i : ι} {xs : History α} {x : Finset α}
lemma two (c : (M i).card = 2) (p : Finset α) : ∃ q ∈ M i, p ≠ q := by
  obtain ⟨r,s,ne,e⟩ := card_eq_two.mp c
  rw [e]
  by_cases h : p = r
  · exact ⟨s,by simp,by rwa [h]⟩
  · exact ⟨r,by simp,h⟩

lemma notCovered (a : Adm k G) (t : Piece G F F p q) : q ∉ shadow F := by
  intro h
  obtain ⟨_,e,he,m⟩ := sh.mp h
  have s := t.last {e} (singleton_subset_iff.mpr he) (singleT (a.1 e (t.sub he)))
    (by rwa [singleV])
  have c := card_le_card s
  rw [card_singleton] at c
  have l := t.size
  omega

lemma shadowApart (a : Adm k G) (t : Piece G F F p q) (u : Piece G T T q x)
    (d : Disjoint F T) (bound : F.card + T.card ≤ k) :
    Disjoint (shadow F) (shadow T) := by
  have m := subset_inter t.qin u.pin
  have i := card_le_card m
  have pc := t.right
  obtain ⟨_,_,c⟩ := glue a t.sub u.sub t.tight u.tight d bound (by omega)
  apply disjoint_left.mpr
  intro r h g
  have s := nv (shNear (tripleSub a t.sub) h)
  have l := nv (shNear (tripleSub a u.sub) g)
  have eq := eq_of_subset_of_card_le (subset_inter s.1 l.1) (by rw [c,s.2])
  have z := eq_of_subset_of_card_le m (by omega)
  exact notCovered a t ((eq.trans z.symm) ▸ h)

theorem segment (a : Adm k G) (b : Data G I R M Ws P) (sub : J ⊆ I) (core : Core J M)
    (hi : i ∈ J) {n : ℕ} (pos : 1 ≤ n) (bound : 3*n ≤ k) :
    ∃ xs S x p j, Trail G xs S x p (R j) ∧ total xs = 3*n ∧
      (R i,R i) ∈ xs ∧ (∀ z ∈ xs, ∃ u ∈ J, z = (R u,R u)) ∧ j ∈ J ∧ p ∈ M j ∧
      (2 ≤ n → ∃ u ∈ J, (R u,R u) ∈ xs ∧ Disjoint (shadow (R i)) (shadow (R u))) := by
  induction n,pos using Nat.le_induction with
  | base =>
    obtain ⟨p,q,ne,e⟩ := card_eq_two.mp (b.pair i (sub hi))
    have l : p ∈ M i := by simp [e]
    have r : q ∈ M i := by simp [e]
    have t := b.piece i (sub hi) p l q r ne
    refine ⟨[(R i,R i)],R i,p,q,i,.one t,by simp [total,b.card i (sub hi)],by simp,
      ?_,hi,r,by omega⟩
    exact fun z hz => ⟨i,hi,List.mem_singleton.mp hz⟩
  | succ n hn ih =>
    obtain ⟨ys,S,x,p,j,h,c,m,v,hj,y,second⟩ := ih (by omega)
    have prev := lemma54 a h (by omega)
    obtain ⟨u,hu,ne,z⟩ := core j hj p y
    obtain ⟨q,hq,diff⟩ := two (b.pair u (sub hu)) p
    have f := b.piece u (sub hu) p z q hq diff
    have fresh : ∀ w ∈ ys, ¬ R u ⊆ w.1 ∧ ¬ w.2 ⊆ R u := by
      intro w hw
      obtain ⟨l,hl,rfl⟩ := v w hw
      have out : u ≠ l := by
        intro eq
        subst l
        have inside : R u ⊆ S := prev.members _ hw
        have hju := prev.force _ inside f.tight f.pin
        exact ne (b.inj j (sub hj) u (sub hu) hju).symm
      exact ⟨fun s => out (b.inj u (sub hu) l (sub hl) s),
        fun s => out (b.inj l (sub hl) u (sub hu) s).symm⟩
    have seq := Trail.add h f fresh
    have size : total ((R u,R u)::ys) = 3*(n+1) := by
      have e : total ((R u,R u)::ys) = (R u).card + total ys := by simp [total]
      rw [e,b.card u (sub hu),c]; omega
    refine ⟨_,_,_,_,u,seq,size,List.mem_cons_of_mem _ m,?_,hu,hq,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|old
      · exact ⟨u,hu,rfl⟩
      · exact v _ old
    · intro _
      by_cases l : 2 ≤ n
      · obtain ⟨r,hr,g,w⟩ := second l
        exact ⟨r,hr,List.mem_cons_of_mem _ g,w⟩
      have eq : R i = R j := by
        have eqi : R i = S := eq_of_subset_of_card_le (prev.members _ m)
          (by rw [prev.count,c,b.card i (sub hi)]; omega)
        have eqj := eq_of_subset_of_card_le prev.core
          (by rw [prev.count,c,b.card j (sub hj)]; omega)
        exact eqi.trans eqj.symm
      have ij := b.inj i (sub hi) j (sub hj) eq.subset
      subst j
      obtain ⟨w,hw,nw⟩ := two (b.pair i (sub hi)) p
      have g := b.piece i (sub hi) w hw p y nw.symm
      have dis := (List.pairwise_cons.mp (lemma54 a seq (by omega)).separated).1 _ m
      exact ⟨u,hu,by simp,shadowApart a g f dis.symm
        (by rw [b.card i (sub hi),b.card u (sub hu)]; omega)⟩

lemma outside (a : Adm k G) (b : Data G I R M Ws P) (res : Result k G xs S x p T)
    (hi : i ∈ I) (m : (R i,R i) ∈ xs) (bound : S.card + (Ws i).card ≤ k) :
    Disjoint S (Ws i) ∧ P i ⊆ V S ∧ P i ⊆ V (Ws i) := by
  have w := b.reserve i hi
  have inc : R i ⊆ S := res.members _ m
  have sub := union_subset (inc.trans res.sub) w.sub
  have lower : R i ⊆ S ∩ (R i ∪ Ws i) := subset_inter inc subset_union_left
  have pos : (R i).Nonempty := card_pos.mp (by rw [b.card i hi]; decide)
  have size : (S ∪ (R i ∪ Ws i)).card ≤ k := by
    rw [← union_assoc,union_eq_left.mpr inc]
    exact (card_union_le _ _).trans bound
  have it := (uncross a res.sub sub res.tight w.full (pos.mono lower) size).1
  have eq : S ∩ (R i ∪ Ws i) ⊆ R i := by
    rcases res.across _ inter_subset_left it with ⟨z,hz,s⟩|⟨_,_,_,_,_,_,_,_,large⟩
    · by_cases e : z = (R i,R i)
      · subst z; exact s
      have : Std.Symm (fun u v : Fam α × Fam α => Disjoint u.1 v.1) := ⟨fun _ _ h => h.symm⟩
      have r : Disjoint (R i) z.1 := res.separated.forall m hz (Ne.symm e)
      obtain ⟨e,he⟩ := pos
      exact (disjoint_left.mp r he (s (lower he))).elim
    · have c := card_le_card (show S ∩ (R i ∪ Ws i) ⊆ R i ∪ Ws i from inter_subset_right)
      have u := card_union_le (R i) (Ws i)
      have y := w.shape
      have r := b.card i hi
      omega
  refine ⟨disjoint_left.mpr ?_,w.onKernel.trans (monoV inc),?_⟩
  · intro e he h
    exact disjoint_left.mp w.sep (eq (mem_inter.mpr ⟨he,mem_union_right _ h⟩)) h
  · rw [← w.meets]; exact inter_subset_left

lemma reserveSize (b : Data G I R M Ws P) (hi : i ∈ I) :
    (Ws i).card = 1 ∨ (Ws i).card = 2 := (b.reserve i hi).shape.imp And.left And.left

lemma arithmetic (hk : 8 ≤ k) (ne : J.Nonempty) (b : Data G I R M Ws P) (sub : J ⊆ I) :
    ∃ i ∈ J, ∃ n : ℕ, 2 ≤ n ∧ (3*n = k ∨ 3*n + (Ws i).card = k ∨
      ∀ j ∈ J, 3*n + (Ws i).card + (Ws j).card = k) := by
  obtain ⟨i,hi⟩ := ne
  by_cases m : k % 3 = 0
  · exact ⟨i,hi,k/3,by omega,.inl (by omega)⟩
  by_cases r : k % 3 = 1
  · by_cases e : ∃ j ∈ J, (Ws j).card = 1
    · obtain ⟨j,hj,c⟩ := e
      exact ⟨j,hj,k/3,by omega,.inr (.inl (by omega))⟩
    push Not at e
    have x := reserveSize b (sub hi)
    have y := e i hi
    refine ⟨i,hi,k/3-1,by omega,.inr (.inr ?_)⟩
    intro j hj
    have u := reserveSize b (sub hj)
    have v := e j hj
    omega
  by_cases e : ∃ j ∈ J, (Ws j).card = 2
  · obtain ⟨j,hj,c⟩ := e
    exact ⟨j,hj,k/3,by omega,.inr (.inl (by omega))⟩
  push Not at e
  have x := reserveSize b (sub hi)
  have y := e i hi
  refine ⟨i,hi,k/3,by omega,.inr (.inr ?_)⟩
  intro j hj
  have u := reserveSize b (sub hj)
  have v := e j hj
  omega

theorem lemma55 (a : Adm k G) (hk : 8 ≤ k) (b : Data G I R M Ws P) : Forest I M := by
  intro J sub non core
  obtain ⟨i,hi,n,pos,sums⟩ := arithmetic hk non b sub
  have bound : 3*n ≤ k := by
    rcases sums with z|z|z
    · exact z.le
    · omega
    · have := z i hi; omega
  obtain ⟨ys,S,x,p,j,seq,c,m,_,_,_,second⟩ :=
    segment a b sub core hi (n := n) (by omega) bound
  have res := lemma54 a seq (by omega)
  have lt := res.small
  have sc := res.count
  obtain ⟨u,hu,g,apart⟩ := second pos
  have sum : 3*n + (Ws i).card = k ∨ 3*n + (Ws i).card + (Ws u).card = k := by
    rcases sums with z|z|z
    · omega
    · exact .inl z
    · exact .inr (z u hu)
  obtain ⟨di,pi',piw⟩ := outside a b res (sub hi) m (by omega)
  have wi := b.reserve i (sub hi)
  have meet := card_le_card (subset_inter pi' piw)
  have pc := wi.pc
  obtain ⟨t,l,_⟩ := glue a res.sub wi.sub res.tight wi.tight di (by omega) (by omega)
  obtain ⟨du,pu',puw⟩ := outside a b res (sub hu) g (by omega)
  have wu := b.reserve u (sub hu)
  have ne : P i ≠ P u := by
    intro e
    exact disjoint_left.mp apart (b.covered i (sub hi)) (e.symm ▸ b.covered u (sub hu))
  have sep := separate a res.sub wi.sub wu.sub res.tight wi.tight wu.tight di du
    (by omega) pc wu.pc ne piw pi' puw pu'
  have d := disjoint_union_left.mpr ⟨du,sep⟩
  have v := card_le_card (subset_inter (pu'.trans (monoV (show S ⊆ S ∪ Ws i from subset_union_left))) puw)
  have uc := wu.pc
  have h := card_union_of_disjoint di
  have z := (glue a (union_subset res.sub wi.sub) wu.sub t wu.tight d (by omega) (by omega)).2.1
  omega
end BES.TypeA
end
section

namespace BES.TypeA
open Finset Block Chains Reserve Incidence
variable {α : Type} [DecidableEq α] {G B D X Y F : Fam α} {k : ℕ} {p q : Finset α}
noncomputable def gaps (F : Fam α) := (V F).powersetCard 2 \ shadow F

lemma coverX (l : Link G B D X Y p) (c : X.card = 1) : p ∈ shadow X := by
  obtain ⟨e,rfl⟩ := card_eq_one.mp c
  have h := l.px
  rw [singleV] at h
  exact sh.mpr ⟨l.pc,e,mem_singleton_self _,h⟩

lemma gapInfo (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) (c : X.card = 1) :
    (X ∪ Y).card = 3 ∧ (gaps (X ∪ Y)).card = 2 ∧
    ∀ q ∈ gaps (X ∪ Y), Forces (X ∪ Y) q (X ∪ Y) := by
  have ap := apart a l.b l.d l.ne
  have dis := Disjoint.mono l.x l.y ap
  have u := l.x.trans l.b.sub
  have v := l.y.trans l.d.sub
  obtain ⟨sub,t,_⟩ := kernel a hk l
  have count : (X ∪ Y).card = 3 := by rw [card_union_of_disjoint dis,c,l.dy]
  have sy := (branchCount a (shortBranch a v l.ty (.inr l.dy)) v (by rw [l.dy];omega)).2.1
  have sx := (branchCount a (shortBranch a u l.tx (.inl c)) u (by omega)).2.1
  have sep : Disjoint (shadow X) (shadow Y) := disjoint_left.mpr fun _ i j =>
    l.ne (unique l.b l.d (shadowMono l.x i) (shadowMono l.y j))
  have gc : ∀ Z : Fam α, (gaps Z).card = (V Z).card.choose 2 - (shadow Z).card := by
    intro Z
    have ss : shadow Z ⊆ (V Z).powersetCard 2 := filter_subset _ _
    unfold gaps
    rw [card_sdiff_of_subset ss,card_powersetCard]
  have one : (gaps Y).card = 1 := by
    rw [gc,l.ty.2,sy,l.dy]; decide
  have tip : p ∈ gaps Y := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨l.py,l.pc⟩,l.tip⟩
  refine ⟨count,?_,?_⟩
  · rw [gc,t.2,count,shadowUnion,card_union_of_disjoint sep,sx,sy,c,l.dy]; decide
  intro r hr A h ht m
  by_contra bad
  have lt := card_lt_card (show A ⊂ X ∪ Y from ⟨h,bad⟩)
  have pos := card_pos.mpr ht.1
  have br := shortBranch a (h.trans sub) ht (by omega)
  obtain ⟨e,he⟩ := ht.1
  obtain ⟨s,z⟩ := mem_sdiff.mp hr
  have rc := (mem_powersetCard.mp s).2
  rcases mem_union.mp (h he) with ex|ey
  · obtain ⟨w,hw⟩ := selfMeet a (singleton_subset_iff.mpr (u ex)) (singleton_nonempty e)
    have ab := absorb l.b.closed br (h.trans sub) ⟨w,mem_inter.mpr
      ⟨shadowMono (singleton_subset_iff.mpr (l.x ex)) hw,shadowMono (singleton_subset_iff.mpr he) hw⟩⟩
    have ax : A ⊆ X := fun _ ha => (mem_union.mp (h ha)).resolve_right
      (fun hy => disjoint_left.mp ap (ab ha) (l.y hy))
    obtain ⟨f,rfl⟩ := card_eq_one.mp c
    have rsub := m.trans (monoV ax)
    rw [singleV] at rsub
    exact z (sh.mpr ⟨rc,f,by simp,rsub⟩)
  · obtain ⟨w,hw⟩ := selfMeet a (singleton_subset_iff.mpr (v ey)) (singleton_nonempty e)
    have ad := absorb l.d.closed br (h.trans sub) ⟨w,mem_inter.mpr
      ⟨shadowMono (singleton_subset_iff.mpr (l.y ey)) hw,shadowMono (singleton_subset_iff.mpr he) hw⟩⟩
    have ay : A ⊆ Y := fun _ ha => (mem_union.mp (h ha)).resolve_left
      (fun hx => disjoint_left.mp ap (l.x hx) (ad ha))
    have rg : r ∈ gaps Y := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨m.trans (monoV ay),rc⟩,
      fun h' => z (shadowMono subset_union_right h')⟩
    have eq := card_le_one.mp one.le r rg p tip
    subst r
    exact z (shadowMono subset_union_left (coverX l c))

def Qualifies (G F : Fam α) : Prop :=
  ∃ B D X Y p E, Link G B D X Y p ∧ X.card = 1 ∧ F = X ∪ Y ∧
    (allPairs G).Reachable (.inl B) (.inl E) ∧ E ≠ B ∧ E ≠ D ∧ Disjoint (gaps F) (shadow G)

theorem paper55 (a : Adm k G) (hk : 8 ≤ k) (I : Finset (Fam α))
    (h : ∀ F ∈ I, Qualifies G F) :
    Forest I gaps ∧ I.card + (shadow G).card ≤ (V G).card.choose 2 := by
  have prep : ∀ F ∈ I, ∃ W q, Attached G F F W q ∧ q ∈ shadow F := by
    intro F hf
    obtain ⟨B,D,X,Y,p,E,l,c,rfl,r,u,v,_⟩ := h F hf
    obtain ⟨W,q,w,z⟩ := lemma53 a hk l r u v (.inl rfl)
    exact ⟨W,q,w,z.resolve_right (fun s => by have := s.2.1;omega)⟩
  choose! Ws P att cov using prep
  have card : ∀ F ∈ I, F.card = 3 := by
    intro F hf
    obtain ⟨B,D,X,Y,p,E,l,c,rfl,_⟩ := h F hf
    exact (gapInfo a hk l c).1
  have data : Data G I id gaps Ws P := by
    refine ⟨card,?_,?_,?_,att,cov⟩
    · exact fun i hi j hj s => eq_of_subset_of_card_le s (by rw [card j hj,card i hi])
    · intro F hf
      obtain ⟨B,D,X,Y,p,E,l,c,rfl,_⟩ := h F hf
      exact (gapInfo a hk l c).2.1
    · intro F hf q hq r hr ne
      obtain ⟨B,D,X,Y,p,E,l,c,rfl,_⟩ := h F hf
      obtain ⟨sub,t,_⟩ := kernel a hk l
      obtain ⟨co,_,force⟩ := gapInfo a hk l c
      have x := mem_powersetCard.mp (mem_sdiff.mp hq).1
      have y := mem_powersetCard.mp (mem_sdiff.mp hr).1
      exact ⟨sub,t,Subset.rfl,t,.inl co,x.2,y.2,ne,x.1,y.1,force q hq,force r hr⟩
  have f := lemma55 a hk data
  refine ⟨f,?_⟩
  have inc : ∀ F ∈ I, gaps F ⊆ gaps G := by
    intro F hf q hq
    obtain ⟨B,D,X,Y,p,E,l,c,rfl,_,_,_,d⟩ := h F hf
    have x := mem_powersetCard.mp (mem_sdiff.mp hq).1
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨x.1.trans (monoV (kernel a hk l).1),x.2⟩,disjoint_left.mp d hq⟩
  have b := forestCard f _ inc
  have ss : shadow G ⊆ (V G).powersetCard 2 := filter_subset _ _
  have u := card_sdiff_add_card_eq_card ss
  rw [card_powersetCard] at u
  unfold gaps at b
  omega
end BES.TypeA
end

-- EvenBES/TypeB.lean
section
namespace BES.TypeB
open Finset Chains Block
variable {α ι : Type} [DecidableEq α] {k : ℕ}
variable {G S T K J A B : Fam α} {p q x : Finset α}

lemma exclude (a : Adm k G) (hs : S ⊆ G) (ht : T ⊆ G)
    (s : Tight S) (t : Tight T) (i : p ⊆ V S) (j : p ⊆ V T)
    (force : Forces S p K) (out : ¬ K ⊆ T) (b : S.card + T.card ≤ k) :
    Disjoint S T := by
  by_contra bad
  obtain ⟨u,_,e,_⟩ := uncross a hs ht s t (not_disjoint_iff_nonempty_inter.mp bad)
    ((card_union_le _ _).trans b)
  exact out ((force _ inter_subset_left u (by rw [e];exact subset_inter i j)).trans inter_subset_right)

structure Aug (G S : Fam α) (p : Finset α) (K A : Fam α) : Prop where
  old : S ⊆ A
  sub : A ⊆ G
  tight : Tight A
  force : Forces A p K

theorem merge (a : Adm k G) (i : p ⊆ V S)
    (core : J ⊆ S) (nj : J.Nonempty) (t : Piece G T K p q) (d : Disjoint S T)
    (u : Aug G S p J A) (w : Aug G T p K B) (v : Forces B q K)
    (b : A.card + B.card ≤ k) :
    Disjoint A B ∧ Aug G (S ∪ T) q K (A ∪ B) ∧ A.card + B.card < k := by
  have noJ : ¬ J ⊆ T := by
    intro h
    obtain ⟨e,m⟩ := nj
    exact disjoint_left.mp d (core m) (h m)
  have l := card_le_card w.old
  have ap := i.trans (monoV u.old)
  have bp := t.pin.trans (monoV w.old)
  have at' := exclude a u.sub t.sub u.tight t.tight ap t.pin u.force noJ (by omega)
  have noK : ¬ K ⊆ A := by
    intro h
    obtain ⟨e,m⟩ := t.kt.1
    exact disjoint_left.mp at' (h m) (t.core m)
  have sep := (exclude a w.sub u.sub w.tight u.tight bp ap w.force noK (by omega)).symm
  have z := card_le_card (subset_inter ap bp)
  have pc := t.left
  obtain ⟨ab,small,c⟩ := glue a u.sub w.sub u.tight w.tight sep b (by omega)
  have qout : ¬ q ⊆ V A := by
    intro y
    have eqp := eq_of_subset_of_card_le (subset_inter ap bp) (by omega)
    have eqq := eq_of_subset_of_card_le (subset_inter y (t.qin.trans (monoV w.old))) (by rw [c,t.right])
    exact t.diff (eqp.trans eqq.symm)
  refine ⟨sep,⟨union_subset_union u.old w.old,union_subset u.sub w.sub,ab,?_⟩,small⟩
  intro R h r m
  have n : (R ∩ B).Nonempty := by
    by_contra bad
    apply qout
    have inc : R ⊆ A := fun e he => (mem_union.mp (h he)).resolve_right
      (fun hb => bad ⟨e,mem_inter.mpr ⟨he,hb⟩⟩)
    exact m.trans (monoV inc)
  have bound := (card_le_card (union_subset h subset_union_right)).trans
    ((card_union_le _ _).trans b)
  obtain ⟨tt,_,eq,_⟩ := uncross a (h.trans (union_subset u.sub w.sub)) w.sub r w.tight n bound
  have qpart : q ⊆ V (R ∩ B) := by rw [eq]; exact subset_inter m (t.qin.trans (monoV w.old))
  exact (v (R ∩ B) inter_subset_right tt qpart).trans inter_subset_left

structure Stock (G F : Fam α) (R : Finset (Fam α)) : Prop where
  small : ∀ W ∈ R, W.card = 1 ∨ W.card = 2
  tight : ∀ W ∈ R, Tight W
  sub : ∀ W ∈ R, W ⊆ G
  dis : ∀ W ∈ R, Disjoint F W
  attach : ∀ W ∈ R, (V F ∩ V W).card = 2
  fullNew : ∀ W ∈ R, ∀ e ∈ W, V W \ V F ⊆ e
  fresh : ∀ W ∈ R, ∀ Z ∈ R, W ≠ Z → Disjoint (V W \ V F) (V Z \ V F)
  distinct : (R : Set (Fam α)).PairwiseDisjoint id

variable {R : Finset (Fam α)}
def mass (R : Finset (Fam α)) := ∑ W ∈ R, W.card

lemma weight (r : Stock G T R) :
    (T ∪ R.biUnion id).card = T.card + mass R := by
  have d : Disjoint T (R.biUnion id) := by
    apply disjoint_left.mpr
    intro e he h
    obtain ⟨W,m,y⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (r.dis W m) he y
  rw [card_union_of_disjoint d,card_biUnion r.distinct]
  rfl

lemma restrict (r : Stock G T R) {L : Finset (Fam α)} (h : L ⊆ R) : Stock G T L :=
  ⟨fun W m => r.small W (h m),fun W m => r.tight W (h m),
    fun W m => r.sub W (h m),fun W m => r.dis W (h m),
    fun W m => r.attach W (h m),fun W m => r.fullNew W (h m),
    fun W m Z n => r.fresh W (h m) Z (h n),fun _ m _ n => r.distinct (h m) (h n)⟩

lemma support (r : Stock G T R) :
    ((R.biUnion (fun W => V W \ V T))).card = mass R := by
  have d : (R : Set (Fam α)).PairwiseDisjoint (fun W => V W \ V T) :=
    fun W m Z n => r.fresh W m Z n
  rw [card_biUnion d]
  apply sum_congr rfl
  intro W m
  rw [card_sdiff,r.attach W m,(r.tight W m).2]
  omega

lemma stockTight (a : Adm k G) (t : Tight T) (h : T ⊆ G)
    (r : Stock G T R) (b : T.card + mass R ≤ k) :
    Tight (T ∪ R.biUnion id) ∧ T ∪ R.biUnion id ⊆ G := by
  have sub := union_subset h (show R.biUnion id ⊆ G from biUnion_subset.mpr r.sub)
  have ne := t.1.mono (show T ⊆ T ∪ R.biUnion id from subset_union_left)
  have size := weight r
  have l := (a.2 _ sub ne (by omega)).1
  have inc : V (T ∪ R.biUnion id) ⊆ V T ∪ R.biUnion (fun W => V W \ V T) := by
    intro x hx
    by_cases m : x ∈ V T
    · exact mem_union_left _ m
    obtain ⟨e,he,y⟩ := mem_biUnion.mp hx
    have o := (mem_union.mp he).resolve_left (fun z => m (edgeV z y))
    obtain ⟨W,u,v⟩ := mem_biUnion.mp o
    exact mem_union_right _ (mem_biUnion.mpr ⟨W,u,mem_sdiff.mpr ⟨edgeV v y,m⟩⟩)
  have w := (card_le_card inc).trans (card_union_le _ _)
  rw [support r,t.2] at w
  exact ⟨⟨ne,by omega⟩,sub⟩

theorem stockForce (a : Adm k G) (t : Piece G T K p q) (r : Stock G T R)
    (b : T.card + mass R ≤ k) (far : p ∉ near G) :
    Forces (T ∪ R.biUnion id) p K := by
  intro Z h z pin
  have allsub := (stockTight a t.tight t.sub r b).2
  by_cases hit : (Z ∩ T).Nonempty
  · have bound := card_le_card (union_subset h subset_union_left)
    rw [weight r] at bound
    obtain ⟨u,_,e,_⟩ := uncross a (h.trans allsub) t.sub z t.tight hit (bound.trans b)
    have j : p ⊆ V (Z ∩ T) := by rw [e]; exact subset_inter pin t.pin
    exact (t.first (Z ∩ T) inter_subset_right u j).trans inter_subset_left
  classical
  let L := R.filter (fun W => (Z ∩ W).Nonempty)
  have l := restrict r (show L ⊆ R from filter_subset _ _)
  have inc : Z ⊆ L.biUnion id := by
    intro e m
    have o := (mem_union.mp (h m)).resolve_left (fun n => hit ⟨e,mem_inter.mpr ⟨m,n⟩⟩)
    obtain ⟨W,u,v⟩ := mem_biUnion.mp o
    exact mem_biUnion.mpr ⟨W,mem_filter.mpr ⟨u,⟨e,mem_inter.mpr ⟨m,v⟩⟩⟩,v⟩
  have newSub : L.biUnion (fun W => V W \ V T) ⊆ V Z \ V T := by
    apply biUnion_subset.mpr
    intro W u
    obtain ⟨e,m⟩ := (mem_filter.mp u).2
    obtain ⟨m1,m2⟩ := mem_inter.mp m
    intro y hy
    exact mem_sdiff.mpr ⟨edgeV m1 (l.fullNew W u e m2 hy),(mem_sdiff.mp hy).2⟩
  have nc := card_le_card newSub
  rw [support l,card_sdiff] at nc
  have size : (L.biUnion id).card = mass L := card_biUnion l.distinct
  have lo := card_le_card inc
  have pc := card_le_card (subset_inter t.pin pin)
  rw [t.left] at pc
  have vz := z.2
  have positive := card_pos.mpr z.1
  have eq := eq_of_subset_of_card_le inc (by omega)
  have same := eq_of_subset_of_card_le (subset_inter t.pin pin) (by rw [t.left]; omega)
  obtain ⟨e,m⟩ := z.1
  obtain ⟨W,u,_⟩ := mem_biUnion.mp (inc m)
  have sub : W ⊆ Z := by rw [eq]; exact subset_biUnion_of_mem id u
  have both := inter_subset_inter (Subset.refl (V T)) (monoV sub)
  have eqW := eq_of_subset_of_card_le both (by rw [l.attach W u]; omega)
  have pw : p ⊆ V W := by rw [same,← eqW]; exact inter_subset_right
  exfalso
  apply far
  rw [nr]
  rcases l.small W u with c|c
  · exact Or.inl ⟨t.left,W,l.sub W u,l.tight W u,c,pw⟩
  · exact Or.inr ⟨t.left,W,l.sub W u,l.tight W u,c,pw⟩
end BES.TypeB
end

section
namespace BES.TypeB
open Finset Chains Block
variable {α : Type} [DecidableEq α] {G T K : Fam α} {p q : Finset α}
  {k : ℕ} {R : Finset (Fam α)}

def single (R : Finset (Fam α)) := ∃ W ∈ R, W.card = 1

theorem spectrum (r : Stock G T R) (n : ℕ) (b : n ≤ mass R)
    (par : n % 2 = 0 ∨ single R) : ∃ L ⊆ R, mass L = n := by
  classical
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    by_cases small : n < 2
    · by_cases zero : n = 0
      · exact ⟨∅,empty_subset _,by simp [mass,zero]⟩
      obtain ⟨W,m,w⟩ := par.resolve_left (by omega)
      exact ⟨{W},singleton_subset_iff.mpr m,by simp [mass,w,show n = 1 by omega]⟩
    by_cases two : ∃ W ∈ R, W.card = 2
    · obtain ⟨W,m,w⟩ := two
      have rr := restrict r (erase_subset W R)
      have e : mass (R.erase W) + W.card = mass R :=
        sum_erase_add _ (fun Z : Fam α => Z.card) m
      have aux : (n-2) % 2 = 0 ∨ single (R.erase W) := by
        rcases par with u|⟨Z,z,y⟩
        · left; omega
        have ne : Z ≠ W := by intro eq; subst Z; omega
        exact Or.inr ⟨Z,mem_erase.mpr ⟨ne,z⟩,y⟩
      obtain ⟨L,l,d⟩ := ih (n-2) (by omega) rr (by omega) aux
      have out : W ∉ L := fun h => notMem_erase _ _ (l h)
      refine ⟨insert W L,insert_subset m (l.trans (erase_subset W R)),?_⟩
      unfold mass at *
      rw [sum_insert out,d]; omega
    have ones : ∀ L ⊆ R, mass L = L.card := by
      intro L l
      unfold mass
      rw [sum_congr (s₂ := L) (g := fun _ => 1) rfl
        (fun W m => (r.small W (l m)).resolve_right (fun c => two ⟨W,l m,c⟩))]
      simp
    rw [ones R (Subset.refl _)] at b
    obtain ⟨L,l,c⟩ := exists_subset_card_eq b
    exact ⟨L,l,(ones L l).trans c⟩

theorem options (a : Adm k G) (t : Piece G T K p q) (r : Stock G T R)
    (fp : p ∉ near G) (fq : q ∉ near G) (n : ℕ) (b : n ≤ mass R)
    (par : n % 2 = 0 ∨ single R) (c : T.card + n ≤ k) :
    ∃ A, Aug G T p K A ∧ Forces A q K ∧ A.card = T.card + n := by
  obtain ⟨L,l,d⟩ := spectrum r n b par
  have u := restrict r l
  rw [← d] at c
  obtain ⟨v,w⟩ := stockTight a t.tight t.sub u c
  have rev : Piece G T K q p := ⟨t.sub,t.tight,t.core,t.kt,t.size,t.right,t.left,
    t.diff.symm,t.qin,t.pin,t.last,t.first⟩
  exact ⟨_,⟨subset_union_left,w,v,stockForce a t u c fp⟩,stockForce a rev u c fq,
    (weight u).trans (by rw [d])⟩
end BES.TypeB
end

-- EvenBES/ForestB.lean
section
namespace BES.TypeB
open Finset Chains Block TypeA
variable {α ι : Type} [DecidableEq α] {G S T K : Fam α} {p q : Finset α}
  {k : ℕ} {R : Finset (Fam α)}

lemma split {b c n : ℕ} {f g : Prop} (bp : 0 < b) (cp : 0 < c)
    (be : ¬f → b % 2 = 0) (ce : ¬g → c % 2 = 0)
    (l : n ≤ b+c) (h : n%2 = 0 ∨ f ∨ g) :
    ∃ i j : ℕ, i ≤ b ∧ j ≤ c ∧ i+j = n ∧ (i%2 = 0 ∨ f) ∧ (j%2 = 0 ∨ g) := by
  by_cases x : f
  · by_cases y : g
    · exact ⟨min b n,n-min b n,by omega,by omega,by omega,.inr x,.inr y⟩
    have z := ce y
    by_cases w : c ≤ n
    · exact ⟨n-c,c,by omega,by omega,by omega,.inr x,.inl z⟩
    exact ⟨n%2,n-n%2,by omega,by omega,by omega,.inr x,.inl (by omega)⟩
  have z := be x
  by_cases w : b ≤ n
  · refine ⟨b,n-b,by omega,by omega,by omega,.inl z,?_⟩
    rcases h with u|u|u
    · left;omega
    · contradiction
    · exact .inr u
  refine ⟨n-n%2,n%2,by omega,by omega,by omega,.inl (by omega),?_⟩
  rcases h with u|u|u
  · left;omega
  · contradiction
  · exact .inr u

lemma evenMass (r : Stock G T R) (h : ¬ single R) : mass R % 2 = 0 := by
  have e : mass R = R.card * 2 := by
    unfold mass
    rw [sum_congr (s₂ := R) (g := fun _ => 2) rfl
      (fun W m => (r.small W m).resolve_left (fun c => h ⟨W,m,c⟩))]
    simp
  omega

structure Marks (G : Fam α) (k : ℕ) (I : Finset ι) (F K M : ι → Fam α)
    (W : ι → Finset (Fam α)) : Prop where
  size : ∀ i ∈ I, 4 ≤ (F i).card ∧ 2*(F i).card ≤ k
  inj : ∀ i ∈ I, ∀ j ∈ I, K i ⊆ F j → i = j
  pair : ∀ i ∈ I, (M i).card = 2
  far : ∀ i ∈ I, ∀ p ∈ M i, p ∉ near G
  piece : ∀ i ∈ I, ∀ p ∈ M i, ∀ q ∈ M i, p ≠ q → Piece G (F i) (K i) p q
  reserve : ∀ i ∈ I, Stock G (F i) (W i)
  cap : ∀ i ∈ I, 1 ≤ mass (W i) ∧ (5 ≤ (F i).card → (F i).card ≤ mass (W i)+2)
  parity : ∀ i ∈ I, ¬ single (W i) → (F i).card % 2 = 0

def Reach (G S : Fam α) (p : Finset α) (K : Fam α) (k b : ℕ) (f : Prop) : Prop :=
  ∀ n ≤ b, (n%2 = 0 ∨ f) → S.card+n ≤ k → ∃ A, Aug G S p K A ∧ A.card = S.card+n

def Run (G : Fam α) (k L : ℕ) (J : Finset ι) (K M : ι → Fam α) (S : Fam α) : Prop :=
  ∃ j ∈ J, ∃ p ∈ M j, ∃ b : ℕ, ∃ f : Prop,
    p ⊆ V S ∧ K j ⊆ S ∧ (K j).Nonempty ∧ S.card ≤ k ∧ L ≤ S.card ∧
    1 ≤ b ∧ (5 ≤ L → L ≤ b+2) ∧ (L < S.card → (L = 4 → 2 ≤ b) ∧ (5 ≤ L → L ≤ b+1)) ∧
    (L = 4 → S.card%2 = 0) ∧ (¬f → b%2 = 0 ∧ S.card%2 = 0) ∧ Reach G S p (K j) k b f

set_option maxHeartbeats 1200000 in
theorem forestB {I : Finset ι} {F K M : ι → Fam α} {W : ι → Finset (Fam α)}
    (a : Adm k G) (ev : Even k) (d : Marks G k I F K M W) : Forest I M := by
  classical
  intro J sub ne core
  obtain ⟨i,hi,mx⟩ := exists_max_image J (fun j => (F j).card) ne
  let L := (F i).card
  have lo : 4 ≤ L := (d.size i (sub hi)).1
  have hiL : 2*L ≤ k := (d.size i (sub hi)).2
  have seed : ∃ S ⊆ G, Run G k L J K M S := by
    obtain ⟨p,q,neq,e⟩ := card_eq_two.mp (d.pair i (sub hi))
    have l : p ∈ M i := by simp [e]
    have r : q ∈ M i := by simp [e]
    have t := d.piece i (sub hi) q r p l neq.symm
    have w := d.reserve i (sub hi)
    have b := d.cap i (sub hi)
    refine ⟨F i,t.sub,i,hi,p,l,mass (W i),single (W i),t.qin,t.core,t.kt.1,
      show L ≤ k by omega,le_rfl,b.1,b.2,fun z => False.elim (lt_irrefl _ z),
      show L = 4 → L%2 = 0 by omega,
      fun h => ⟨evenMass w h,d.parity i (sub hi) h⟩,?_⟩
    intro n hn par bound
    have u := d.piece i (sub hi) p l q r neq
    obtain ⟨A,x,_,y⟩ := options a u w (d.far i (sub hi) p l) (d.far i (sub hi) q r)
      n hn par bound
    exact ⟨A,x,y⟩
  obtain ⟨S,hs,run,maxi⟩ := largest _ seed
  obtain ⟨j,hj,p,m,b,f,pin,kj,nj,c,sz,pos,base,big,four,par,reach⟩ := run
  obtain ⟨A,u,v⟩ := reach 0 (by omega) (.inl rfl) (by omega)
  have eq := eq_of_subset_of_card_le u.old (by omega)
  subst A
  obtain ⟨l,hl,neq,m'⟩ := core j hj p m
  obtain ⟨q,hq,diff⟩ := two (d.pair l (sub hl)) p
  have t := d.piece l (sub hl) p m' q hq diff
  have low := (d.size l (sub hl)).1
  have high : (F l).card ≤ L := mx l hl
  have w := d.reserve l (sub hl)
  have cap := (d.cap l (sub hl)).1
  by_cases fits : S.card + (F l).card ≤ k
  · have out : ¬ K j ⊆ F l := fun h => neq (d.inj j (sub hj) l (sub hl) h).symm
    have dis := exclude a hs t.sub u.tight t.tight pin t.pin u.force out fits
    have size := card_union_of_disjoint dis
    have more : Run G k L J K M (S ∪ F l) := by
      refine ⟨l,hl,q,hq,b+mass (W l),f ∨ single (W l),t.qin.trans (monoV subset_union_right),
        t.core.trans subset_union_right,t.kt.1,by omega,by omega,by omega,by omega,
        by omega,by omega,?_,?_⟩
      · intro h
        have y := par (fun g => h (.inl g))
        have z : ¬ single (W l) := fun g => h (.inr g)
        have z1 := evenMass w z
        have z2 := d.parity l (sub hl) z
        omega
      intro n hn ok bound
      obtain ⟨r,s,rb,sb,sum,pr,ps⟩ := split pos cap (fun h => (par h).1) (evenMass w) hn ok
      obtain ⟨X,x,cx⟩ := reach r rb pr (by omega)
      obtain ⟨Y,y,h,cy⟩ := options a t w (d.far l (sub hl) p m') (d.far l (sub hl) q hq)
        s sb ps (by omega)
      obtain ⟨sep,aug,_⟩ := merge a pin kj nj t dis x y h (by omega)
      exact ⟨_,aug,by rw [card_union_of_disjoint sep]; omega⟩
    have contradiction' := maxi _ (union_subset hs t.sub) more
    omega
  have gap : L < S.card := by omega
  have improved := big gap
  obtain ⟨z,hz⟩ := ev
  have last : k-S.card ≤ b := by omega
  have parity : (k-S.card)%2 = 0 ∨ f := by
    by_cases yes : f
    · exact .inr yes
    have even := (par yes).2
    left;omega
  obtain ⟨X,x,cx⟩ := reach _ last parity (by omega)
  have bad := (a.2 _ x.sub x.tight.1 (by omega)).2 (by omega)
  have tight := x.tight.2
  omega
end BES.TypeB
end

-- EvenBES/GlobalCount.lean
section
open Finset
open scoped Classical
namespace BES.GlobalCount
variable {β γ : Type}
noncomputable def deg (r : β → γ → Prop) (P : Finset γ) (i : β) :=
  (P.filter (r i)).card

lemma transpose (r : β → γ → Prop) (I : Finset β) (P : Finset γ) :
    ∑ i ∈ I, deg r P i = ∑ p ∈ P, deg (flip r) I p := by
  simp only [deg,card_eq_sum_ones,sum_filter,flip]
  exact sum_comm

theorem peel (r : β → γ → Prop) (I : Finset β) (P : Finset γ)
    (noCore : ∀ A ⊆ I, ∀ Q ⊆ P, Q.Nonempty →
      (∀ i ∈ A, 2 ≤ deg r Q i) → (∀ q ∈ Q, 2 ≤ deg (flip r) A q) → False)
    (pos : 0 < I.card + P.card) :
    (∑ i ∈ I, deg r P i) + 1 ≤ I.card + P.card := by
  classical
  rcases I.eq_empty_or_nonempty with rfl|ni
  · simpa using pos
  rcases P.eq_empty_or_nonempty with rfl|np
  · simp [deg]; exact ni
  by_cases low : ∃ i ∈ I, deg r P i ≤ 1
  · obtain ⟨i,h,u⟩ := low
    have m := card_pos.mpr np
    have f := peel r (I.erase i) P (fun A s => noCore A (s.trans (erase_subset _ _))) (by omega)
    rw [← add_sum_erase I (deg r P) h]
    rw [card_erase_of_mem h] at f
    have := card_pos.mpr ni
    omega
  push Not at low
  have right : ∃ p ∈ P, deg (flip r) I p ≤ 1 := by
    by_contra! b
    exact noCore I Subset.rfl P Subset.rfl np low b
  obtain ⟨p,h,u⟩ := right
  have m := card_pos.mpr ni
  have f := peel r I (P.erase p)
    (fun A s Q v => noCore A s Q (v.trans (erase_subset _ _))) (by omega)
  rw [transpose,← add_sum_erase P (deg (flip r) I) h]
  rw [transpose,card_erase_of_mem h] at f
  have := card_pos.mpr np
  omega
termination_by I.card + P.card
decreasing_by
  · have := card_pos.mpr ni; rw [card_erase_of_mem h];omega
  · have := card_pos.mpr np; rw [card_erase_of_mem h];omega

open Block Incidence
variable {α : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

noncomputable def branches (G : Fam α) := G.powerset.filter (Component G)
lemma branchMem {B : Fam α} : B ∈ branches G ↔ Component G B :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩

lemma high {r : β → γ → Prop} {i : β} {P : Finset γ} (h : 2 ≤ deg r P i) :
    ∃ p q, p ≠ q ∧ p ∈ P ∧ q ∈ P ∧ r i p ∧ r i q := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp h
  exact ⟨p,q,ne,(mem_filter.mp hp).1,(mem_filter.mp hq).1,(mem_filter.mp hp).2,
    (mem_filter.mp hq).2⟩

theorem incidences (a : Adm k G) (hk : 2 ≤ k) (I : Finset (Fam α))
    (sub : I ⊆ branches G) (P : Fam α) (covers : ∀ B ∈ I, near B ⊆ P)
    (ne : I.Nonempty) :
    (∑ B ∈ I, (near B).card) + 1 ≤ I.card + P.card := by
  let r := fun B (p : Finset α) => p ∈ near B
  have eq : ∀ B ∈ I, (near B).card = deg r P B := by
    intro B h
    have t : @Finset.filter _ (r B) (fun x => Classical.propDecidable (r B x)) P = near B := by
      ext p
      rw [@Finset.mem_filter _ (r B) (fun x => Classical.propDecidable (r B x))]
      exact ⟨And.right,fun x => ⟨covers B h x,x⟩⟩
    exact congrArg card t.symm
  rw [sum_congr rfl eq]
  apply peel r I P _ (by have := card_pos.mpr ne;omega)
  intro A u Q _ nq l y
  have c : Core G (fun B => B ∈ A) (fun p => p ∈ Q) :=
    ⟨nq,fun B h => ⟨branchMem.mp (sub (u h)),high (l B h)⟩,fun p h => high (y p h)⟩
  obtain ⟨F,v,e,b,_⟩ := extractK a hk c
  have t := (a.2 F v (card_pos.mp (by omega)) e.le).2 e
  omega

theorem global (a : Adm k G) (hk : 2 ≤ k) (ne : G.Nonempty) :
    (shadow G).card = 2*G.card + (branches G).card ∧
    3*G.card + 1 ≤ (branches G).card + (near G).card := by
  have union : (branches G).biUnion id = G := by
    apply Subset.antisymm (biUnion_subset.mpr (fun B h => (branchMem.mp h).sub))
    intro e h
    obtain ⟨B,b,m⟩ := componentExists a h
    exact mem_biUnion.mpr ⟨B,branchMem.mpr b,m⟩
  have edges : G.card = ∑ B ∈ branches G, B.card := by
    have l : (branches G : Set (Fam α)).PairwiseDisjoint id := fun _ h _ t n =>
      apart a (branchMem.mp h) (branchMem.mp t) n
    exact (congrArg card union.symm).trans (card_biUnion l)
  have su : (branches G).biUnion shadow = shadow G := by
    apply Subset.antisymm (biUnion_subset.mpr (fun B h => shadowMono (branchMem.mp h).sub))
    intro p h
    obtain ⟨c,e,he,v⟩ := sh.mp h
    obtain ⟨B,b,m⟩ := componentExists a he
    exact mem_biUnion.mpr ⟨B,branchMem.mpr b,sh.mpr ⟨c,e,m,v⟩⟩
  have sd : (branches G : Set (Fam α)).PairwiseDisjoint shadow := by
    intro B h D t n
    exact disjoint_left.mpr fun _ x y => n (unique (branchMem.mp h) (branchMem.mp t) x y)
  have count : ∀ B ∈ branches G, (shadow B).card = 2*B.card+1 ∧ 3*B.card ≤ (near B).card := by
    intro B h
    have b := branchMem.mp h
    exact (branchCount a b.conn b.sub (small a b hk).1.le).2
  constructor
  · calc
      _ = ∑ B ∈ branches G, (shadow B).card :=
        (congrArg card su.symm).trans (card_biUnion sd)
      _ = ∑ B ∈ branches G, (2*B.card+1) := sum_congr rfl fun B h => (count B h).1
      _ = _ := by rw [sum_add_distrib,← mul_sum,← edges]; simp
  · obtain ⟨e,h⟩ := ne
    obtain ⟨B,b,_⟩ := componentExists a h
    have m := incidences a hk (branches G) Subset.rfl (near G)
      (fun D v => nearMono (branchMem.mp v).sub) ⟨B,branchMem.mpr b⟩
    have l : ∑ D ∈ branches G, 3*D.card ≤ ∑ D ∈ branches G, (near D).card :=
      sum_le_sum fun D v => (count D v).2
    rw [← mul_sum,← edges] at l
    omega

end BES.GlobalCount
end

-- EvenBES/LinkCount.lean
section
namespace BES.LinkCount
open Finset Block TypeA TypeB
variable {α ι : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

lemma memPairs {p : Finset α} {r : ℕ} :
    p ∈ pairs G r ↔ ∃ j ≤ r, Witness G p j := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨j,_,c,S,s,_,_,m⟩ := h
  exact mem_powersetCard.mpr ⟨m.trans (monoV s),c⟩

lemma short : pairs G 2 = near G := by
  ext p
  rw [memPairs,nr]
  constructor
  · rintro ⟨j,l,w⟩
    have copy := w
    obtain ⟨_,S,_,t,e,_⟩ := copy
    have pos := card_pos.mpr t.1
    rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
    · exact .inl w
    · exact .inr w
  rintro (w|w)
  · exact ⟨1,by decide,w⟩
  · exact ⟨2,le_rfl,w⟩

theorem fromLinks [DecidableEq ι] (a : Adm k G) (hk : 8 ≤ k) (ev : Even k)
    {A : Finset (Fam α)} (ha : ∀ F ∈ A, Qualifies G F)
    {I : Finset ι} {F K M : ι → Fam α} {W : ι → Finset (Fam α)}
    (hb : Marks G k I F K M W)
    (cost : 8*G.card + ((near G) \ shadow G).card ≤ 3*(near G).card + A.card + I.card) :
    8*G.card + ((pairs G (k/2)) \ pairs G 2).card ≤ 3*(pairs G (k/2)).card := by
  classical
  let P := pairs G (k/2)
  have shn := shNear a.1
  have np : near G ⊆ P := by
    rw [← short]
    intro p h
    obtain ⟨j,l,w⟩ := memPairs.mp h
    exact memPairs.mpr ⟨j,by omega,w⟩
  have av : ∀ H ∈ A, gaps H ⊆ P \ shadow G := by
    intro H h p m
    obtain ⟨B,D,X,Y,q,E,l,_,rfl,_,_,_,out⟩ := ha H h
    obtain ⟨sub,t,c⟩ := Reserve.kernel a hk l
    obtain ⟨v,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
    exact mem_sdiff.mpr ⟨memPairs.mpr ⟨_,by exact c.trans (by omega),pc,_,sub,t,rfl,v⟩,
      disjoint_left.mp out m⟩
  have bv : ∀ i ∈ I, M i ⊆ P \ near G := by
    intro i h p m
    obtain ⟨q,n,d⟩ := two (hb.pair i h) p
    have t := hb.piece i h p m q n d
    have l := (hb.size i h).2
    exact mem_sdiff.mpr ⟨memPairs.mpr ⟨(F i).card,by omega,t.left,_,t.sub,t.tight,rfl,t.pin⟩,
      hb.far i h p m⟩
  have ac := forestCard (paper55 a hk A ha).1 _ av
  have bc := forestCard (forestB a ev hb) _ bv
  have eq := card_sdiff_add_card_eq_card shn
  have eq' := card_sdiff_add_card_eq_card (shn.trans np)
  have eq'' := card_sdiff_add_card_eq_card np
  rw [short]
  change 8*G.card + (P \ near G).card ≤ 3*P.card
  omega
end BES.LinkCount
end

-- EvenBES/Joint.lean
section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

def Kernel (G K : Fam α) : Prop := ∃ B D X Y p, Link G B D X Y p ∧ K = X ∪ Y
def Sole (G F K : Fam α) : Prop := ∀ H ⊆ F, Kernel G H → H = K

lemma ksize (a : Adm k G) (h : Kernel G K) : K.card = 3 ∨ K.card = 4 := by
  obtain ⟨_,_,_,_,_,l,rfl⟩ := h
  rw [card_union_of_disjoint (Disjoint.mono l.x l.y (apart a l.b l.d l.ne)),l.dy]
  rcases l.kind with e|⟨e,_⟩ <;> omega

lemma noShort (h : Forces F p K) (sz : 3 ≤ K.card) : p ∉ near F := by
  intro m
  rcases nr.mp m with ⟨_,U,u,t,c,v⟩|⟨_,U,u,t,c,v⟩ <;>
    have := card_le_card (h _ u t v) <;> omega

lemma toNear (h : S ⊆ T) (t : Tight S) (c : S.card ≤ 2) (pc : p.card = 2)
    (pin : p ⊆ V S) : p ∈ near T := by
  have z := card_pos.mpr t.1
  rw [nr]
  by_cases e : S.card = 1
  · exact .inl ⟨pc,S,h,t,e,pin⟩
  exact .inr ⟨pc,S,h,t,by omega,pin⟩

structure Joint (G S T : Fam α) (p : Finset α) (k : ℕ) : Prop where
  left : S ⊆ G
  right : T ⊆ G
  s : Tight S
  t : Tight T
  dis : Disjoint S T
  bound : (S ∪ T).card ≤ k
  pc : p.card = 2
  eq : V S ∩ V T = p

lemma joint (a : Adm k G) (s : Tight S) (t : Tight T) (hs : S ⊆ G) (ht : T ⊆ G)
    (d : Disjoint S T) (b : S.card + T.card ≤ k) (pc : p.card = 2)
    (i : p ⊆ V S) (j : p ⊆ V T) : Joint G S T p k := by
  have h := card_le_card (subset_inter i j)
  have e := (glue a hs ht s t d b (by omega)).2.2
  exact ⟨hs,ht,s,t,d,(card_union_le _ _).trans b,pc,
    (eq_of_subset_of_card_le (subset_inter i j) (by omega)).symm⟩

lemma Joint.rev (h : Joint G S T p k) : Joint G T S p k :=
  ⟨h.right,h.left,h.t,h.s,h.dis.symm,by rw [union_comm];exact h.bound,h.pc,
   by rw [inter_comm];exact h.eq⟩

lemma Joint.only (h : Joint G S T p k) (i : q ⊆ V S) (j : q ⊆ V T)
    (c : q.card = 2) : q = p := by
  have m := subset_inter i j
  rw [h.eq] at m
  exact eq_of_subset_of_card_le m (by rw [c,h.pc])

lemma Joint.cut (h : Joint G S T p k) (a : Adm k G) (m : A ⊆ S ∪ T) (t : Tight A)
    (l : ¬ A ⊆ S) (r : ¬ A ⊆ T) :
    Tight (A ∩ S) ∧ p ⊆ V (A ∩ S) ∧ (A ∩ S).card < A.card := by
  obtain ⟨u,_,v,_⟩ := splitTight a h.left h.right h.s h.t h.bound h.eq h.pc m t l r
  exact ⟨u,v,card_lt_card ⟨inter_subset_left,fun b => l (b.trans inter_subset_right)⟩⟩

lemma Joint.short (h : Joint G S T p k) (a : Adm k G) (out : p ∉ shadow S)
    (m : A ⊆ S ∪ T) (t : Tight A) (c : A.card ≤ 2) : A ⊆ S ∨ A ⊆ T := by
  by_contra! bad
  obtain ⟨u,v,b⟩ := h.cut a m t bad.1 bad.2
  have z := card_pos.mpr u.1
  obtain ⟨e,y⟩ := card_eq_one.mp (show (A ∩ S).card = 1 by omega)
  rw [y,singleV] at v
  exact out (sh.mpr ⟨h.pc,e,(mem_inter.mp (y.symm ▸ mem_singleton_self e : e ∈ A ∩ S)).2,v⟩)

lemma Joint.sole (h : Joint G S T p k) (a : Adm k G) (out : p ∉ near S)
    (c : T.card ≤ 2) (old : Sole G S K) : Sole G (S ∪ T) K := by
  rintro H m ⟨B,D,X,Y,q,l,rfl⟩
  have sz := l.kind
  have dy := l.dy
  have sh : p ∉ shadow S := fun v => out (shNear (tripleSub a h.left) v)
  have v : Kernel G (X ∪ Y) := ⟨B,D,X,Y,q,l,rfl⟩
  have no : ¬ X ∪ Y ⊆ T := by
    intro ht
    have := card_le_card ht
    have := ksize a v
    omega
  rcases h.short a sh (subset_union_left.trans m) l.tx (by omega) with x|x <;>
    rcases h.short a sh (subset_union_right.trans m) l.ty (by omega) with y|y
  · exact old _ (union_subset x y) v
  · have e := h.only (l.px.trans (monoV x)) (l.py.trans (monoV y)) l.pc
    exact (out (e ▸ toNear x l.tx (by omega) l.pc l.px)).elim
  · have e := h.only (l.py.trans (monoV y)) (l.px.trans (monoV x)) l.pc
    exact (out (e ▸ toNear y l.ty (by omega) l.pc l.py)).elim
  · exact (no (union_subset x y)).elim

lemma Joint.preserve (h : Joint G S T p k) (a : Adm k G)
    (v : q ⊆ V S) (o : ¬ q ⊆ V T) (f : Forces S q K) : Forces (S ∪ T) q K := by
  intro U m t w
  have hit : (U ∩ S).Nonempty := by
    by_contra bad
    have u : U ⊆ T := fun e he => (mem_union.mp (m he)).resolve_left
      (fun y => bad ⟨e,mem_inter.mpr ⟨he,y⟩⟩)
    exact o (w.trans (monoV u))
  obtain ⟨z,_,e,_⟩ := uncross a (m.trans (union_subset h.left h.right)) h.left t h.s hit
    ((card_le_card (union_subset m subset_union_left)).trans h.bound)
  exact (f (U ∩ S) inter_subset_right z (by rw [e]; exact subset_inter w v)).trans inter_subset_left

lemma Joint.mixed (h : Joint G S T p k) (a : Adm k G)
    (f : Forces S p K) (o : ¬ q ⊆ V S) (u : ¬ q ⊆ V T) : Forces (S ∪ T) q K := by
  intro U m t w
  obtain ⟨i,j,_⟩ := h.cut a m t (fun z => o (w.trans (monoV z))) (fun z => u (w.trans (monoV z)))
  exact (f _ inter_subset_right i j).trans inter_subset_left

lemma shortForce (_t : Tight W) (pc : p.card = 2)
    (c : W.card = 1 ∨ (W.card = 2 ∧ p ∉ shadow W)) : Forces W p W := by
  intro U u z v
  by_contra bad
  have l := card_lt_card (show U ⊂ W from ⟨u,bad⟩)
  have y := card_pos.mpr z.1
  rcases c with e|⟨e,n⟩
  · omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  rw [singleV] at v
  exact n (sh.mpr ⟨pc,x,singleton_subset_iff.mp u,v⟩)

lemma freshAll (a : Adm k G) (s : W ⊆ G) (t : Tight W) (h : V F ∩ V W = p)
    (pc : p.card = 2) (c : W.card = 1 ∨ (W.card = 2 ∧ p ∉ shadow W)) :
    ∀ e ∈ W, V W \ V F ⊆ e := by
  intro e m
  have ee := edgeV m
  rcases c with u|⟨u,n⟩
  · have z := eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by rw [card_singleton,u])
    rw [← z,singleV]; exact sdiff_subset
  have miss : (e ∩ V F).card < 2 := by
    by_contra! l
    have inc : e ∩ V F ⊆ p := by
      rw [← h,inter_comm]; exact inter_subset_inter Subset.rfl ee
    have eq := eq_of_subset_of_card_le inc (by omega)
    exact n (sh.mpr ⟨pc,e,m,by rw [← eq];exact inter_subset_left⟩)
  have eq := eq_of_subset_of_card_le (show e \ V F ⊆ V W \ V F from
    sdiff_subset_sdiff ee Subset.rfl) (by
      rw [card_sdiff,card_sdiff,h,pc,t.2,u,a.1 e (s m),inter_comm (V F) e];omega)
  rw [← eq]; exact sdiff_subset

def Mark (F J K : Fam α) (p : Finset α) := p.card = 2 ∧ p ⊆ V F ∧ Forces J p K
def Many (F J K : Fam α) := ∃ C : Fam α, 4 ≤ C.card ∧ ∀ p ∈ C, Mark F J K p

lemma cross {U Z : Finset α} (i : Disjoint U Z) :
    ∃ C : Fam α, C.card = U.card * Z.card ∧
      ∀ q ∈ C, q.card = 2 ∧ ∃ x ∈ U, ∃ y ∈ Z, q = {x,y} := by
  let f : α × α → Finset α := fun z => {z.1,z.2}
  refine ⟨(U ×ˢ Z).image f,?_,?_⟩
  · rw [← card_product]
    apply card_image_of_injOn
    rintro ⟨x,y⟩ m ⟨x',y'⟩ n e
    obtain ⟨u,v⟩ := mem_product.mp m
    obtain ⟨s,t⟩ := mem_product.mp n
    change ({x,y} : Finset α) = {x',y'} at e
    have xh : x ∈ ({x',y'} : Finset α) := e ▸ mem_insert_self _ _
    have yh : y ∈ ({x',y'} : Finset α) := by rw [← e];simp
    simp only [mem_insert,mem_singleton] at xh yh
    exact Prod.ext (xh.resolve_right (fun z => disjoint_left.mp i (z ▸ u) t))
      (yh.resolve_left (fun z => disjoint_left.mp i s (z ▸ v)))
  · intro q h
    obtain ⟨⟨x,y⟩,m,rfl⟩ := mem_image.mp h
    obtain ⟨u,v⟩ := mem_product.mp m
    have n : x ≠ y := fun z => disjoint_left.mp i (z ▸ u) v
    exact ⟨by simp [f,n],x,u,y,v,rfl⟩

lemma Joint.marks (h : Joint G S T p k) (a : Adm k G) (f : Forces S p K)
    (sub : F ⊆ S) (pin : p ⊆ V F) (ft : Tight F) :
    ∃ C : Fam α, C.card = F.card * T.card ∧ ∀ q ∈ C, Mark (F ∪ T) (S ∪ T) K q ∧ ¬ q ⊆ V F ∧ ¬ q ⊆ V T := by
  have pf : V F ∩ V T = p := by
    apply Subset.antisymm
    · exact (inter_subset_inter (monoV sub) Subset.rfl).trans h.eq.subset
    · exact subset_inter pin (h.eq ▸ inter_subset_right : p ⊆ V T)
  have d : Disjoint (V F \ V T) (V T \ V S) :=
    disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
  obtain ⟨C,c,v⟩ := cross d
  rw [card_sdiff,card_sdiff,inter_comm (V T) (V F),pf,h.eq,h.pc,ft.2,h.t.2] at c
  simp at c
  refine ⟨C,c,?_⟩
  intro q m
  obtain ⟨pc,x,u,y,w,rfl⟩ := v q m
  obtain ⟨xf,xt⟩ := mem_sdiff.mp u
  obtain ⟨yt,ys⟩ := mem_sdiff.mp w
  have o : ¬ ({x,y} : Finset α) ⊆ V S := fun g => ys (g (by simp))
  have n : ¬ ({x,y} : Finset α) ⊆ V T := fun g => xt (g (by simp))
  exact ⟨⟨pc,insert_subset (monoV subset_union_left xf)
    (singleton_subset_iff.mpr (monoV subset_union_right yt)),h.mixed a f o n⟩,
    (fun g => o (g.trans (monoV sub))),n⟩
end BES.Growth
end

-- EvenBES/Layer.lean
section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

abbrev whole (F : Fam α) (R : Finset (Fam α)) := F ∪ R.biUnion id
structure Base (G F : Fam α) (R : Finset (Fam α)) (k : ℕ) : Prop where
  sub : F ⊆ G
  tight : Tight F
  stock : Stock G F R
  lim : F.card + mass R < k
  parity : ¬ single R → F.card % 2 = 0

structure OptionAt (G W : Fam α) (p : Finset α) : Prop where
  sub : W ⊆ G
  tight : Tight W
  size : W.card = 1 ∨ (W.card = 2 ∧ p ∉ shadow G)
  pc : p.card = 2
  pin : p ⊆ V W

lemma select (a : Adm k G) (m : p ∈ near G) : ∃ W, OptionAt G W p := by
  by_cases c : p ∈ shadow G
  · obtain ⟨pc,e,h,u⟩ := sh.mp c
    exact ⟨{e},singleton_subset_iff.mpr h,singleT (a.1 _ h),.inl (card_singleton _),
      pc,by rwa [singleV]⟩
  rcases nr.mp m with ⟨pc,W,h,t,v,g⟩|⟨pc,W,h,t,v,g⟩
  · obtain ⟨e,rfl⟩ := card_eq_one.mp v
    rw [singleV] at g
    exact (c (sh.mpr ⟨pc,e,singleton_subset_iff.mp h,g⟩)).elim
  exact ⟨W,h,t,.inr ⟨v,c⟩,pc,g⟩

lemma Base.add (a : Adm k G) (ev : Even k) (b : Base G F R k)
    (o : OptionAt G W p) (v : p ⊆ V F) (out : p ∉ near (whole F R)) :
    Joint G (whole F R) W p k ∧ F.card + mass R + W.card < k := by
  obtain ⟨t,s⟩ := stockTight a b.tight b.sub b.stock b.lim.le
  have m := v.trans (monoV (show F ⊆ whole F R from subset_union_left))
  have c := weight b.stock
  have l := b.lim
  have w : W.card ≤ 2 := by rcases o.size with e|⟨e,_⟩ <;> omega
  have dis : Disjoint (whole F R) W := by
    by_contra bad
    have hit := not_disjoint_iff_nonempty_inter.mp bad
    have pos := card_pos.mpr hit
    have g := card_union_add_card_inter (whole F R) W
    unfold whole at *
    obtain ⟨u,_,e,_⟩ := uncross a s o.sub t o.tight hit (by omega)
    have i := (card_le_card (show (F ∪ R.biUnion id) ∩ W ⊆ W from inter_subset_right)).trans w
    exact out (toNear inter_subset_left u i o.pc (by rw [e];exact subset_inter m o.pin))
  have bound : F.card + mass R + W.card ≤ k := by
    by_contra! bad
    obtain ⟨z,hz⟩ := ev
    have one : single R := by
      by_contra h
      have := b.parity h
      have := evenMass b.stock h
      omega
    obtain ⟨L,sub,e⟩ := spectrum b.stock (k-F.card-W.card) (by omega) (.inr one)
    have pos : 0 < mass R := by
      obtain ⟨Z,r,y⟩ := one
      have g : mass (R.erase Z) + Z.card = mass R := sum_erase_add _ (fun U : Fam α => U.card) r
      omega
    have r := restrict b.stock sub
    obtain ⟨u,h⟩ := stockTight a b.tight b.sub r (by omega)
    have sz := weight r
    have d := Disjoint.mono_left (union_subset_union (Subset.refl F)
      (biUnion_subset_biUnion_of_subset_left id sub)) dis
    have g := card_le_card (subset_inter (v.trans (monoV (show F ⊆ whole F L from subset_union_left))) o.pin)
    have pc := o.pc
    unfold whole at g
    have no := (glue a h o.sub u o.tight d (by omega) (by omega)).2.1
    omega
  have h := joint a t o.tight s o.sub dis (by omega) o.pc m o.pin
  have g := card_le_card (subset_inter m o.pin)
  have pc := o.pc
  unfold whole at g
  exact ⟨h,by have := (glue a s o.sub t o.tight dis (by omega) (by omega)).2.1;omega⟩

lemma ins (r : Stock G F R) (o : OptionAt G W p)
    (h : Joint G (whole F R) W p k) (pin : p ⊆ V F) (a : Adm k G) :
    Stock G F (insert W R) ∧ mass (insert W R) = mass R + W.card ∧
      whole F (insert W R) = whole F R ∪ W := by
  have sub : F ⊆ whole F R := subset_union_left
  have sub' : ∀ Z ∈ R, Z ⊆ whole F R := fun Z m =>
    (show Z ⊆ R.biUnion id from subset_biUnion_of_mem id m).trans subset_union_right
  have d : ∀ Z ∈ R, Disjoint W Z := fun Z m => Disjoint.mono_right (sub' Z m) h.dis.symm
  have n : W ∉ R := by
    intro m
    obtain ⟨e,v⟩ := o.tight.1
    exact disjoint_left.mp (d W m) v v
  have fresh : ∀ Z ∈ R, Disjoint (V W \ V F) (V Z \ V F) := by
    intro Z m
    apply disjoint_left.mpr
    intro x i j
    obtain ⟨u,v⟩ := mem_sdiff.mp i
    have e := mem_inter.mpr ⟨monoV (sub' Z m) (mem_sdiff.mp j).1,u⟩
    rw [h.eq] at e
    exact v (pin e)
  have eq : V F ∩ V W = p := Subset.antisymm
    ((inter_subset_inter (monoV sub) Subset.rfl).trans h.eq.subset) (subset_inter pin o.pin)
  have small : W.card = 1 ∨ W.card = 2 ∧ p ∉ shadow W := by
    rcases o.size with c|⟨c,m⟩
    · exact .inl c
    · exact .inr ⟨c,fun u => m (shadowMono o.sub u)⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,by simp [mass,n,add_comm],?_⟩
  · rw [forall_mem_insert]; exact ⟨small.imp_right And.left,r.small⟩
  · rw [forall_mem_insert]; exact ⟨o.tight,r.tight⟩
  · rw [forall_mem_insert]; exact ⟨o.sub,r.sub⟩
  · rw [forall_mem_insert]; exact ⟨Disjoint.mono_left sub h.dis,r.dis⟩
  · rw [forall_mem_insert]; exact ⟨by rw [eq,o.pc],r.attach⟩
  · rw [forall_mem_insert]; exact ⟨freshAll a o.sub o.tight eq o.pc small,r.fullNew⟩
  · intro U m Z z ne
    rcases mem_insert.mp m with rfl|mm <;> rcases mem_insert.mp z with rfl|z
    · contradiction
    · exact fresh _ z
    · exact (fresh _ mm).symm
    · exact r.fresh _ mm _ z ne
  · intro U m Z z ne
    rcases mem_insert.mp m with rfl|mm <;> rcases mem_insert.mp z with rfl|z
    · contradiction
    · exact d _ z
    · exact (d _ mm).symm
    · exact r.distinct mm z ne
  · simp [whole,union_left_comm,union_comm]

lemma transfer (r : Stock G F R) (h : Joint G (whole F R) W p k) (pin : p ⊆ V F) :
    Stock G (F ∪ W) R := by
  have sub : ∀ Z ∈ R, Z ⊆ whole F R := fun Z m =>
    (show Z ⊆ R.biUnion id from subset_biUnion_of_mem id m).trans subset_union_right
  have eq : ∀ Z ∈ R, V (F ∪ W) ∩ V Z = V F ∩ V Z := by
    intro Z m
    refine Subset.antisymm ?_ (inter_subset_inter (monoV subset_union_left) Subset.rfl)
    intro x i
    obtain ⟨u,v⟩ := mem_inter.mp i
    refine mem_inter.mpr ⟨?_,v⟩
    rw [show V (F ∪ W) = V F ∪ V W by unfold V;rw [union_biUnion]] at u
    rcases mem_union.mp u with w|w
    · exact w
    have e := mem_inter.mpr ⟨monoV (sub Z m) v,w⟩
    rw [h.eq] at e
    exact pin e
  refine ⟨r.small,r.tight,r.sub,fun Z m => disjoint_union_left.mpr
    ⟨r.dis Z m,Disjoint.mono_right (sub Z m) h.dis.symm⟩,fun Z m => by rw [eq Z m,r.attach Z m],
    ?_,?_,r.distinct⟩
  have l : ∀ Z : Fam α, V Z \ V (F ∪ W) ⊆ V Z \ V F :=
    fun Z => sdiff_subset_sdiff Subset.rfl (monoV subset_union_left)
  exact fun Z m e y => (l Z).trans (r.fullNew Z m e y)
  intro Z m U u ne
  exact Disjoint.mono (sdiff_subset_sdiff Subset.rfl (monoV subset_union_left))
    (sdiff_subset_sdiff Subset.rfl (monoV subset_union_left)) (r.fresh Z m U u ne)
end BES.Growth
end

-- EvenBES/InitialB.lean
section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

def Provenance (G K F : Fam α) (R : Finset (Fam α)) :=
  ∃ F₀ W q, Initial G K F₀ ∧ F₀ ⊆ F ∧ Attached G K F₀ W q ∧ W ∈ R ∧
    ∀ D ∈ R, D ≠ W → ∃ p ⊆ V F, OptionAt G D p

structure State (G K F : Fam α) (R : Finset (Fam α)) (k : ℕ)  : Prop extends Base G F R k where
  core : K ⊆ F
  sole : Sole G F K
  lo : 4 ≤ F.card
  cap : 1 ≤ mass R ∧ (5 ≤ F.card → F.card ≤ mass R + 2)
  origin : Provenance G K F R
  many : Many F (whole F R) K

def Active (G K : Fam α) := ∃ B D X Y p E, Link G B D X Y p ∧ K = X ∪ Y ∧
    (allPairs G).Reachable (.inl B) (.inl E) ∧ E ≠ B ∧ E ≠ D

lemma activeKernel (h : Active G K) : Kernel G K := by
  obtain ⟨B,D,X,Y,p,_,l,e,_⟩ := h
  exact ⟨B,D,X,Y,p,l,e⟩

lemma startDouble (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) (c : X.card = 2) :
    (X ∪ Y).card = 4 ∧ Sole G (X ∪ Y) (X ∪ Y) ∧ Many (X ∪ Y) (X ∪ Y) (X ∪ Y) := by
  have d := Disjoint.mono l.x l.y (apart a l.b l.d l.ne)
  have size := l.dy
  have h := joint a l.tx l.ty (l.x.trans l.b.sub) (l.y.trans l.d.sub)
    d (by omega) l.pc l.px l.py
  have n := (l.kind.resolve_left (by omega)).2
  have fx := shortForce l.tx l.pc (.inr ⟨c,fun m => n (shadowMono h.left m)⟩)
  have fy := shortForce l.ty l.pc (.inr ⟨size,l.tip⟩)
  refine ⟨by rw [card_union_of_disjoint d,c,size],?_,?_⟩
  · intro U u w
    have sz := ksize a w
    have t : Tight U := by
      obtain ⟨_,_,_,_,_,b,rfl⟩ := w
      exact (kernel a hk b).2.1
    have m : ¬ U ⊆ X := fun x => by have := card_le_card x;omega
    have r : ¬ U ⊆ Y := fun y => by have := card_le_card y;omega
    obtain ⟨i,j,v,z⟩ := splitTight a h.left h.right h.s h.t h.bound h.eq h.pc u t m r
    exact Subset.antisymm u (union_subset
      ((fx _ inter_subset_right i v).trans inter_subset_left)
      ((fy _ inter_subset_right j z).trans inter_subset_left))
  obtain ⟨C,e,v⟩ := h.marks a fx Subset.rfl l.px l.tx
  refine ⟨C,by rw [e,c,size],?_⟩
  intro q m
  obtain ⟨⟨pc,u,f⟩,o,_⟩ := v q m
  have ny := (v q m).2.2
  have y := h.rev.mixed a fy ny o
  rw [union_comm Y X] at y
  exact ⟨pc,u,fun A z t i => union_subset (f A z t i) (y A z t i)⟩

lemma startSingle (a : Adm k G) (hk : 8 ≤ k) (l : Link G B D X Y p) (c : X.card = 1)
    (bad : ¬ Disjoint (gaps (X ∪ Y)) (shadow G)) :
    ∃ F, Initial G (X ∪ Y) F ∧ X ∪ Y ⊆ F ∧ F ⊆ G ∧ Tight F ∧ F.card = 4 ∧
      Sole G F (X ∪ Y) ∧ Many F F (X ∪ Y) := by
  obtain ⟨q,m,n⟩ := not_disjoint_iff.mp bad
  obtain ⟨v,pc⟩ := mem_powersetCard.mp (mem_sdiff.mp m).1
  obtain ⟨_,e,g,r⟩ := sh.mp n
  obtain ⟨s,t,_⟩ := kernel a hk l
  obtain ⟨size,z,f⟩ := gapInfo a hk l c
  have o := (mem_sdiff.mp m).2
  have out := noShort (f q m) size.ge
  have d : Disjoint (X ∪ Y) {e} := by
    have ne : e ∉ X ∪ Y := fun u => o (sh.mpr ⟨pc,e,u,r⟩)
    simpa using ne
  have y : q ⊆ V {e} := by rwa [singleV]
  have h := joint a t (singleT (a.1 e g)) s (singleton_subset_iff.mpr g)
    d (by rw [card_singleton];omega) pc v y
  have so : Sole G (X ∪ Y) (X ∪ Y) := by
    intro H u w
    have := ksize a w
    exact eq_of_subset_of_card_le u (by omega)
  have i := card_le_card (subset_inter v y)
  have full := (glue a s h.right t h.t d (by rw [card_singleton];omega) (by omega)).1
  refine ⟨_,.inr ⟨e,g,q,pc,v,r,o,rfl⟩,subset_union_left,union_subset s h.right,full,
    by rw [card_union_of_disjoint d,size,card_singleton],
    h.sole a out (by simp) so,?_⟩
  obtain ⟨C,b,u⟩ := h.marks a (f q m) Subset.rfl v t
  obtain ⟨w,mw,ne⟩ := TypeA.two (M := fun _ : Unit => gaps (X ∪ Y)) (i := ()) z q
  have j := mem_powersetCard.mp (mem_sdiff.mp mw).1
  have no : w ∉ C := fun k => (u w k).2.1 j.1
  refine ⟨insert w C,by rw [card_insert_of_notMem no,b,size,card_singleton],?_⟩
  rw [forall_mem_insert]
  exact ⟨⟨j.2,j.1.trans (monoV subset_union_left),h.preserve a j.1
    (fun x => ne (h.only j.1 x j.2).symm) (f w mw)⟩,fun p hp => (u p hp).1⟩

lemma initial (a : Adm k G) (hk : 8 ≤ k) (active : Active G K) (bad : ¬ Qualifies G K) :
    ∃ F R, State G K F R k := by
  obtain ⟨B,D,X,Y,p,E,l,rfl,r,eb,ed⟩ := active
  obtain ⟨s,t,_⟩ := kernel a hk l
  have prep : ∃ F, Initial G (X ∪ Y) F ∧ X ∪ Y ⊆ F ∧ F ⊆ G ∧ Tight F ∧ F.card = 4 ∧
      Sole G F (X ∪ Y) ∧ Many F F (X ∪ Y) := by
    rcases l.kind with c|⟨c,_⟩
    · exact startSingle a hk l c (fun d => bad ⟨B,D,X,Y,p,E,l,c,rfl,r,eb,ed,d⟩)
    obtain ⟨v,w,u⟩ := startDouble a hk l c
    exact ⟨_,.inl rfl,Subset.rfl,s,t,v,w,u⟩
  obtain ⟨F,i,u,sub,ft,size,so,C,cc,many⟩ := prep
  obtain ⟨W,q,w,y⟩ := lemma53 a hk l r eb ed i
  have old : q ∈ near F := by
    apply nearMono u
    rcases y with h|⟨rfl,c,_⟩
    · exact shNear (tripleSub a s) h
    exact toNear subset_union_left l.tx c.le l.pc l.px
  have eq : V F ∩ V W = q := by rw [inter_comm,w.meets]
  have small := w.shape.imp And.left id
  have z : W.card = 1 ∨ W.card = 2 := small.imp_right And.left
  have st : Stock G F {W} := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa using z
    · simpa using w.tight
    · simpa using w.sub
    · simpa using w.sep
    · simp [eq,w.pc]
    · simpa using freshAll a w.sub w.tight eq w.pc small
    · simp
    · simp
  have j : Joint G F W q k := ⟨sub,w.sub,ft,w.tight,w.sep,
    (card_union_le _ _).trans (by omega),w.pc,eq⟩
  have massEq : mass {W} = W.card := by simp [mass]
  refine ⟨F,{W},⟨sub,ft,st,by omega,by omega⟩,u,so,size.ge,by omega, ?_, C,cc,?_⟩
  · exact ⟨F,W,q,i,Subset.rfl,w,mem_singleton_self _,fun D m n => (n (mem_singleton.mp m)).elim⟩
  intro x m
  obtain ⟨pc,v,f⟩ := many x m
  have out : ¬ x ⊆ V W := by
    intro g
    have ex := j.only v g pc
    have sz := ksize a (show Kernel G (X ∪ Y) from ⟨B,D,X,Y,p,l,rfl⟩)
    exact noShort f (by omega) (ex.symm ▸ old)
  exact ⟨pc,v,by simpa [whole] using j.preserve a v out f⟩
end BES.Growth
end

-- EvenBES/StepB.lean
section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

lemma Base.keep (a : Adm k G) (ev : Even k) (b : Base G F R k)
    (o : OptionAt G W p) (hp : Mark F (whole F R) K p) (sz : 3 ≤ K.card) :
    Base G F (insert W R) k ∧ mass (insert W R) = mass R + W.card ∧
    ∀ q, q ≠ p → Mark F (whole F R) K q → Mark F (whole F (insert W R)) K q := by
  obtain ⟨h,l⟩ := b.add a ev o hp.2.1 (noShort hp.2.2 sz)
  obtain ⟨r,e,u⟩ := ins b.stock o h hp.2.1 a
  refine ⟨⟨b.sub,b.tight,r,by omega,?_⟩,e,?_⟩
  · intro g
    exact b.parity (fun ⟨Z,m,z⟩ => g ⟨Z,mem_insert_of_mem m,z⟩)
  intro q n m
  rw [u]
  have v := m.2.1.trans (monoV (show F ⊆ whole F R from subset_union_left))
  exact ⟨m.1,m.2.1,h.preserve a v (fun y => n (h.only v y m.1)) m.2.2⟩

lemma enlarge (a : Adm k G) (ev : Even k) (s : State G K F R k) (sz : 3 ≤ K.card)
    {x y z : Finset α} {U V' T : Fam α}
    (i : Mark F (whole F R) K x) (j : Mark F (whole F R) K y) (l : Mark F (whole F R) K z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (o : OptionAt G U x) (v : OptionAt G V' y) (w : OptionAt G T z)
    (same : U.card = V'.card) :
    ∃ F' R', State G K F' R' k ∧ F.card < F'.card := by
  obtain ⟨b,e,m⟩ := s.toBase.keep a ev v j sz
  obtain ⟨d,g,n⟩ := b.keep a ev w (m z yz.symm l) sz
  have new := n x xz (m x xy i)
  obtain ⟨h,lim⟩ := d.add a ev o i.2.1 (noShort new.2.2 sz)
  have sub : F ⊆ whole F (insert T (insert V' R)) := subset_union_left
  have dis := Disjoint.mono_left sub h.dis
  have cnt := card_union_of_disjoint dis
  have u1 := card_pos.mpr o.tight.1
  have u2 : U.card ≤ 2 := by rcases o.size with x|⟨x,_⟩ <;> omega
  have z1 := card_pos.mpr w.tight.1
  have base := s.cap
  have lo := s.lo
  have jf := joint a s.tight o.tight s.sub o.sub dis (by omega) o.pc i.2.1 o.pin
  have ft := (glue a s.sub o.sub s.tight o.tight dis (by omega)
    (by have := card_le_card (subset_inter i.2.1 o.pin);rw [o.pc] at this;omega)).1
  have no := noShort new.2.2 sz
  have so := jf.sole a (fun r => no (nearMono sub r)) u2 s.sole
  refine ⟨F ∪ U,insert T (insert V' R),⟨⟨union_subset s.sub o.sub,ft,transfer d.stock h i.2.1,
    by omega,?_⟩,s.core.trans subset_union_left,so,by omega,by omega,?_,?_⟩,by omega⟩
  · intro bad
    have y2 : V'.card ≠ 1 := fun c => bad ⟨V',by simp,c⟩
    have := d.parity bad
    omega
  · obtain ⟨F₀,W,q,init,old,att,hm,rest⟩ := s.origin
    refine ⟨F₀,W,q,init,old.trans subset_union_left,att,mem_insert_of_mem (mem_insert_of_mem hm),?_⟩
    intro D hd diff
    have inc : V F ⊆ V (F ∪ U) := monoV subset_union_left
    rcases mem_insert.mp hd with rfl|ht
    · exact ⟨z,l.2.1.trans inc,w⟩
    rcases mem_insert.mp ht with rfl|hr
    · exact ⟨y,j.2.1.trans inc,v⟩
    obtain ⟨p,m,r⟩ := rest D hr diff
    exact ⟨p,m.trans inc,r⟩
  obtain ⟨C,c,f⟩ := h.marks a new.2.2 sub i.2.1 s.tight
  have size : 4 ≤ C.card := by
    rw [c]
    exact (show 4 ≤ F.card * 1 by simpa using lo).trans (Nat.mul_le_mul_left _ u1)
  have eq : whole (F ∪ U) (insert T (insert V' R)) = whole F (insert T (insert V' R)) ∪ U := by
    unfold whole
    ac_rfl
  rw [eq]
  exact ⟨C,size,fun p hp => (f p hp).1⟩

theorem finish (a : Adm k G) (ev : Even k) (active : Active G K)
    (s : State G K F R k) :
    ∃ F R p q, State G K F R k ∧ p ≠ q ∧ Mark F (whole F R) K p ∧
      Mark F (whole F R) K q ∧ p ∉ near G ∧ q ∉ near G := by
  obtain ⟨Z,_,⟨L,b⟩,mx⟩ := largest (fun Z => ∃ L, State G K Z L k) ⟨F,s.sub,R,s⟩
  obtain ⟨C,c,m⟩ := b.many
  by_cases enough : 1 < (C \ near G).card
  · obtain ⟨p,i,q,j,n⟩ := one_lt_card.mp enough
    exact ⟨Z,L,p,q,b,n,m _ (mem_sdiff.mp i).1,m _ (mem_sdiff.mp j).1,
      (mem_sdiff.mp i).2,(mem_sdiff.mp j).2⟩
  have h := card_sdiff_add_card_inter C (near G)
  obtain ⟨A,d,y⟩ := exists_subset_card_eq (show 3 ≤ (C ∩ near G).card by omega)
  obtain ⟨p,q,r,pq,pr,qr,rfl⟩ := card_eq_three.mp y
  have get : ∀ x ∈ ({p,q,r} : Fam α), Mark Z (whole Z L) K x ∧ ∃ W, OptionAt G W x := by
    intro x u
    obtain ⟨i,j⟩ := mem_inter.mp (d u)
    exact ⟨m x i,select a j⟩
  obtain ⟨i,U,o⟩ := get p (by simp)
  obtain ⟨j,W,v⟩ := get q (by simp)
  obtain ⟨l,T,w⟩ := get r (by simp)
  have sz : 3 ≤ K.card := by have := ksize a (activeKernel active); omega
  have more : ∃ F' R', State G K F' R' k ∧ Z.card < F'.card := by
    by_cases eq : U.card = W.card
    · exact enlarge a ev b sz i j l pq pr qr o v w eq
    by_cases eq' : U.card = T.card
    · exact enlarge a ev b sz i l j pr pq qr.symm o w v eq'
    have x := o.size.imp_right And.left
    have y := v.size.imp_right And.left
    have z := w.size.imp_right And.left
    exact enlarge a ev b sz j l i qr pq.symm pr.symm v w o (by omega)
  obtain ⟨A',R',n,big⟩ := more
  exact (big.not_ge (mx A' n.sub ⟨R',n⟩)).elim
end BES.Growth
end

-- EvenBES/Lemma56.lean
section
namespace BES.Growth
open Finset Block Chains Reserve TypeA TypeB Incidence
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}

structure Ready (G K F M : Fam α) (R : Finset (Fam α)) (k : ℕ) : Prop where
  length : 4 ≤ F.card ∧ 2*F.card ≤ k
  sole : Sole G F K
  pair : M.card = 2
  far : ∀ p ∈ M, p ∉ near G
  piece : ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Piece G F K p q
  stock : Stock G F R
  limit : F.card + mass R < k
  cap : 1 ≤ mass R ∧ (5 ≤ F.card → F.card ≤ mass R+2)
  origin : Provenance G K F R
  parity : ¬ single R → F.card % 2 = 0

def TypeBLink (G K : Fam α) := Active G K ∧ ¬ Qualifies G K

theorem lemma56 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) (h : TypeBLink G K) :
    ∃ F M R, Ready G K F M R k := by
  obtain ⟨F,R,s⟩ := initial a hk h.1 h.2
  obtain ⟨T,L,p,q,b,n,i,j,x,y⟩ := finish a ev h.1 s
  have lo := b.lo
  have cap := b.cap
  have lim := b.lim
  have half : 2*T.card ≤ k := by
    have l := cap.2
    obtain ⟨z,e⟩ := ev
    omega
  have sz := ksize a (activeKernel h.1)
  have kt : Tight K := by
    obtain ⟨_,_,_,_,_,l,rfl⟩ := activeKernel h.1
    exact (kernel a hk l).2.1
  have all : ∀ r ∈ ({p,q} : Fam α), Mark T (whole T L) K r ∧ r ∉ near G := by
    intro r m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact ⟨i,x⟩
    · exact ⟨j,y⟩
  refine ⟨T,{p,q},L,⟨lo,half⟩,b.sole,by simp [n],fun r m => (all r m).2,?_,
    b.stock,b.lim,b.cap,b.origin,b.parity⟩
  intro r m u v ne
  have z := (all r m).1
  have w := (all u v).1
  have sub : T ⊆ whole T L := subset_union_left
  exact ⟨b.sub,b.tight,b.core,kt,sz,z.1,w.1,ne,z.2.1,w.2.1,
    fun A l => z.2.2 A (l.trans sub),fun A l => w.2.2 A (l.trans sub)⟩

theorem lemma57 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) (I : Finset (Fam α))
    (h : ∀ K ∈ I, TypeBLink G K) :
    ∃ F M W, (∀ K ∈ I, Ready G K (F K) (M K) (W K) k) ∧
      Marks G k I F id M W ∧ Forest I M ∧ I.card + (near G).card ≤ (V G).card.choose 2 := by
  have prep := fun K m => lemma56 a hk ev (h K m)
  choose! F M W w using prep
  have d : Marks G k I F id M W := by
    refine ⟨fun K m => (w K m).length,?_,fun K m => (w K m).pair,
      fun K m => (w K m).far,fun K m => (w K m).piece,fun K m => (w K m).stock,
      fun K m => (w K m).cap,fun K m => (w K m).parity⟩
    exact fun K m T z sub => (w T z).sole K sub (activeKernel (h K m).1)
  have f := forestB a ev d
  refine ⟨F,M,W,w,d,f,?_⟩
  have inc : ∀ K ∈ I, M K ⊆ (V G).powersetCard 2 \ near G := by
    intro K m p i
    obtain ⟨q,v,n⟩ := two (d.pair K m) p
    have t := d.piece K m p i q v n
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨t.pin.trans (monoV t.sub),t.left⟩,d.far K m p i⟩
  have b := forestCard f _ inc
  have s : near G ⊆ (V G).powersetCard 2 := filter_subset _ _
  have u := card_sdiff_add_card_eq_card s
  rw [card_powersetCard] at u
  omega
end BES.Growth
end

-- EvenBES/Charge.lean
section
namespace BES.Charge
open Finset Block Chains Reserve TypeA TypeB Incidence GlobalCount Growth
open scoped Classical
variable {α : Type} [DecidableEq α] {k : ℕ}
  {G S T A B D X Y K F W J : Fam α} {R : Finset (Fam α)} {p q : Finset α}
variable {I L : Finset (Fam α)}

def Shut (G : Fam α) (I : Finset (Fam α)) :=
  ∀ p ∈ I.biUnion near, p ∈ shadow G → ∃ B ∈ I, p ∈ shadow B

def Linked (I : Finset (Fam α)) := ∀ L ⊆ I, L.Nonempty → L ≠ I →
    ¬ Disjoint (L.biUnion near) ((I \ L).biUnion near)

lemma shortTip (m : p ∈ near D) (n : p ∉ shadow D) :
    ∃ Y ⊆ D, Tight Y ∧ Y.card = 2 ∧ p ⊆ V Y ∧ p ∉ shadow Y := by
  rcases nr.mp m with ⟨pc,U,v,_,c,i⟩|⟨_,U,v,t,c,i⟩
  · obtain ⟨e,rfl⟩ := card_eq_one.mp c
    rw [singleV] at i
    exact (n (sh.mpr ⟨pc,e,singleton_subset_iff.mp v,i⟩)).elim
  exact ⟨U,v,t,c,i,fun h => n (shadowMono v h)⟩

lemma link (a : Adm k G) (b : Component G B) (d : Component G D) (ne : B ≠ D)
    (m : p ∈ near B) (n : p ∈ near D) (choice : p ∈ shadow G → p ∈ shadow B) :
    ∃ X Y, Link G B D X Y p := by
  have nd : p ∉ shadow D := fun x => ne (unique b d (choice (shadowMono d.sub x)) x)
  obtain ⟨Y,y,t,c,i,o⟩ := shortTip n nd
  by_cases g : p ∈ shadow G
  · obtain ⟨pc,e,w,r⟩ := sh.mp (choice g)
    exact ⟨{e},Y,b,d,ne,singleton_subset_iff.mpr w,y,singleT (a.1 _ (b.sub w)),t,
      pc,by rwa [singleV],i,.inl (card_singleton e),c,o⟩
  obtain ⟨X,x,u,v,j,_⟩ := shortTip m (fun z => g (shadowMono b.sub z))
  exact ⟨X,Y,b,d,ne,x,y,u,t,(nv m).2,j,i,.inr ⟨v,g⟩,c,o⟩

def Through (G B D : Fam α) := ∃ p, Component G B ∧ Component G D ∧ p ∈ near B ∧ p ∈ near D
lemma path (h : Through G B D) : (allPairs G).Reachable (.inl B) (.inl D) := by
  obtain ⟨p,b,d,m,n⟩ := h
  have l : (allPairs G).Adj (.inl B) (.inr p) := ⟨b,m⟩
  have r : (allPairs G).Adj (.inr p) (.inl D) := ⟨d,n⟩
  exact l.reachable.trans r.reachable

lemma cut (sub : I ⊆ branches G) (con : Linked I)
    (s : L ⊆ I) (n : L.Nonempty) (ne : L ≠ I) :
    ∃ B ∈ L, ∃ D ∈ I, D ∉ L ∧ Through G B D := by
  obtain ⟨p,x,y⟩ := not_disjoint_iff.mp (con L s n ne)
  obtain ⟨B,b,m⟩ := mem_biUnion.mp x
  obtain ⟨D,d,u⟩ := mem_biUnion.mp y
  obtain ⟨v,w⟩ := mem_sdiff.mp d
  exact ⟨B,b,D,v,w,p,branchMem.mp (sub (s b)),branchMem.mp (sub v),m,u⟩

lemma third (sub : I ⊆ branches G) (con : Linked I) (big : 3 ≤ I.card)
    (b : B ∈ I) (d : D ∈ I) (u : Through G B D) :
    ∃ E, (allPairs G).Reachable (.inl B) (.inl E) ∧ E ≠ B ∧ E ≠ D := by
  have i : ({B,D} : Finset (Fam α)) ⊆ I := insert_subset b (singleton_subset_iff.mpr d)
  have e : ({B,D} : Finset (Fam α)) ≠ I := by
    intro eq
    rw [← eq] at big
    have := card_insert_le B ({D} : Finset (Fam α))
    rw [card_singleton] at this
    omega
  obtain ⟨H,m,E,_,w,z⟩ := cut sub con i (by simp) e
  simp only [mem_insert,mem_singleton,not_or] at m w
  refine ⟨E,?_,w⟩
  rcases m with rfl|rfl
  · exact path z
  exact (path u).trans (path z)

lemma disjointEdges (a : Adm k G) (s : L ⊆ branches G) (d : Component G D)
    (out : D ∉ L) : Disjoint D (L.biUnion id) := by
  apply disjoint_left.mpr
  intro e m h
  obtain ⟨B,b,v⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (apart a d (branchMem.mp (s b)) (fun eq => out (eq.symm ▸ b))) m v

lemma growOne (a : Adm k G) (sub : I ⊆ branches G) (closed : Shut G I)
    (con : Linked I) (big : 3 ≤ I.card) (s : L ⊆ I) (n : L.Nonempty) (ne : L ≠ I) :
    ∃ D ∈ I, D ∉ L ∧ ∃ K, Active G K ∧ K ⊆ (insert D L).biUnion id ∧ ¬ K ⊆ L.biUnion id := by
  obtain ⟨B,b,D,d,out,p,cb,cd,x,y⟩ := cut sub con s n ne
  have choice : ∃ H ∈ I, ∃ J ∈ I, H ≠ J ∧ p ∈ near H ∧ p ∈ near J ∧
      (p ∈ shadow G → p ∈ shadow H) ∧ ((H ∈ L ∧ J ∉ L) ∨ (J ∈ L ∧ H ∉ L)) := by
    by_cases t : p ∈ shadow G
    · obtain ⟨H,h,v⟩ := closed p (mem_biUnion.mpr ⟨B,s b,x⟩) t
      have z := shNear (tripleSub a (branchMem.mp (sub h)).sub) v
      by_cases u : H ∈ L
      · exact ⟨H,h,D,d,fun eq => out (eq ▸ u),z,y,fun _ => v,.inl ⟨u,out⟩⟩
      exact ⟨H,h,B,s b,fun eq => u (eq.symm ▸ b),z,x,fun _ => v,.inr ⟨b,u⟩⟩
    exact ⟨B,s b,D,d,fun eq => out (eq ▸ b),x,y,fun m => (t m).elim,.inl ⟨b,out⟩⟩
  obtain ⟨H,h,J,j,diff,i,v,w,r⟩ := choice
  have ch := branchMem.mp (sub h)
  have cj := branchMem.mp (sub j)
  obtain ⟨X,Y,l⟩ := link a ch cj diff i v w
  obtain ⟨E,u,eh,ej⟩ := third sub con big h j ⟨p,ch,cj,i,v⟩
  have active : Active G (X ∪ Y) := ⟨H,J,X,Y,p,E,l,rfl,u,eh,ej⟩
  rcases r with ⟨m,o⟩|⟨m,o⟩
  · refine ⟨J,j,o,_,active,union_subset
      (l.x.trans (subset_biUnion_of_mem id (mem_insert_of_mem m)))
      (l.y.trans (subset_biUnion_of_mem id (mem_insert_self _ _))),?_⟩
    obtain ⟨e,g⟩ := l.ty.1
    exact fun z => disjoint_left.mp (disjointEdges a (s.trans sub) cj o) (l.y g) (z (mem_union_right _ g))
  refine ⟨H,h,o,_,active,union_subset
    (l.x.trans (subset_biUnion_of_mem id (mem_insert_self _ _)))
    (l.y.trans (subset_biUnion_of_mem id (mem_insert_of_mem m))),?_⟩
  obtain ⟨e,g⟩ := l.tx.1
  exact fun z => disjoint_left.mp (disjointEdges a (s.trans sub) ch o) (l.x g) (z (mem_union_left _ g))

def Pays (G : Fam α) (I C : Finset (Fam α)) : Prop :=
  ∀ K ∈ C, Active G K ∧ K ⊆ I.biUnion id

lemma spanning (a : Adm k G) (sub : I ⊆ branches G) (closed : Shut G I)
    (con : Linked I) (big : 3 ≤ I.card) :
    ∃ C, Pays G I C ∧ I.card ≤ C.card + 1 := by
  let P := fun L : Finset (Fam α) => L.Nonempty ∧ ∃ C, Pays G L C ∧ L.card ≤ C.card+1
  obtain ⟨B,h⟩ := card_pos.mp (show 0 < I.card by omega)
  have seed : ∃ L ⊆ I, P L := ⟨{B},singleton_subset_iff.mpr h,by simp,∅,by simp [Pays],by simp⟩
  obtain ⟨L,s,⟨n,C,y,c⟩,mx⟩ := largest P seed
  by_cases eq : L = I
  · subst L; exact ⟨C,y,c⟩
  obtain ⟨D,m,o,K,z,u,v⟩ := growOne a sub closed con big s n eq
  have out : K ∉ C := fun i => v (y K i).2
  have pay : Pays G (insert D L) (insert K C) := by
    intro H r
    rcases mem_insert.mp r with rfl|i
    · exact ⟨z,u⟩
    exact ⟨(y H i).1,(y H i).2.trans (biUnion_subset_biUnion_of_subset_left id (subset_insert _ _))⟩
  have b := mx _ (insert_subset m s) ⟨by simp,_,pay,by
    rw [card_insert_of_notMem o,card_insert_of_notMem out];omega⟩
  rw [card_insert_of_notMem o] at b
  omega

lemma shutPart (a : Adm k G) (sub : I ⊆ branches G) (closed : Shut G I)
    (s : L ⊆ I) (sep : Disjoint (L.biUnion near) ((I \ L).biUnion near)) : Shut G L := by
  intro p m h
  obtain ⟨B,b,y⟩ := closed p (biUnion_subset_biUnion_of_subset_left near s m) h
  by_cases u : B ∈ L
  · exact ⟨B,u,y⟩
  exact (disjoint_left.mp sep m (mem_biUnion.mpr ⟨B,mem_sdiff.mpr ⟨b,u⟩,
    shNear (tripleSub a (branchMem.mp (sub b)).sub) y⟩)).elim

theorem charge (a : Adm k G) (hk : 2 ≤ k) (sub : I ⊆ branches G) (closed : Shut G I) :
    ∃ C, Pays G I C ∧ 6*(∑ B ∈ I, B.card) ≤ 2*(I.biUnion near).card + I.card + C.card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|n
    · exact ⟨∅,by simp [Pays],by simp⟩
    by_cases con : Linked I
    · have m := incidences a hk I sub (I.biUnion near)
        (fun _ h => subset_biUnion_of_mem near h) n
      have bound : ∑ B ∈ I, 3*B.card ≤ ∑ B ∈ I, (near B).card := by
        apply sum_le_sum
        intro B h
        have b := branchMem.mp (sub h)
        exact (branchCount a b.conn b.sub (small a b hk).1.le).2.2
      rw [← mul_sum] at bound
      by_cases big : 3 ≤ I.card
      · obtain ⟨C,p,z⟩ := spanning a sub closed con big
        exact ⟨C,p,by omega⟩
      exact ⟨∅,by simp [Pays],by omega⟩
    unfold Linked at con
    push Not at con
    obtain ⟨L,s,l,ne,sep⟩ := con
    have diff : I \ (I \ L) = L := by ext; simp; grind
    have smallL : L ⊂ I := ⟨s,fun h => ne (Subset.antisymm s h)⟩
    have smallR : I \ L ⊂ I := by
      obtain ⟨B,b⟩ := l
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (s b))).2 b⟩
    obtain ⟨C,y,c⟩ := ih L smallL (s.trans sub) (shutPart a sub closed s sep)
    obtain ⟨E,z,e⟩ := ih _ smallR (sdiff_subset.trans sub)
      (shutPart a sub closed sdiff_subset (by rw [diff];exact sep.symm))
    have d : Disjoint C E := by
      apply disjoint_left.mpr
      intro K i j
      have pos : 0 < K.card := by have := ksize a (activeKernel (y K i).1);omega
      obtain ⟨f,m⟩ := card_pos.mp pos
      obtain ⟨B,b,v⟩ := mem_biUnion.mp ((z K j).2 m)
      obtain ⟨r,o⟩ := mem_sdiff.mp b
      exact disjoint_left.mp (disjointEdges a (s.trans sub) (branchMem.mp (sub r)) o) v ((y K i).2 m)
    refine ⟨C ∪ E,?_,?_⟩
    · intro K i
      rcases mem_union.mp i with m|m
      · exact ⟨(y K m).1,(y K m).2.trans (biUnion_subset_biUnion_of_subset_left id s)⟩
      exact ⟨(z K m).1,(z K m).2.trans (biUnion_subset_biUnion_of_subset_left id sdiff_subset)⟩
    have eq : I.biUnion near = L.biUnion near ∪ (I \ L).biUnion near := by
      rw [← union_biUnion,union_sdiff_of_subset s]
    have total := sum_sdiff s (f := fun B => B.card)
    have count := card_sdiff_add_card_eq_card s
    rw [eq,card_union_of_disjoint sep,card_union_of_disjoint d]
    omega

theorem cost (a : Adm k G) (hk : 2 ≤ k) :
    ∃ C : Finset (Fam α), (∀ K ∈ C, Active G K) ∧
      8*G.card + (near G \ shadow G).card ≤ 3*(near G).card + C.card := by
  rcases G.eq_empty_or_nonempty with rfl|n
  · exact ⟨∅,by simp,by have := card_le_card (show near (∅ : Fam α) \ shadow ∅ ⊆ near ∅ from sdiff_subset);
                         simp only [card_empty];omega⟩
  have closed : Shut G (branches G) := by
    intro p _ m
    obtain ⟨pc,e,h,v⟩ := sh.mp m
    obtain ⟨B,b,u⟩ := componentExists a h
    exact ⟨B,branchMem.mpr b,sh.mpr ⟨pc,e,u,v⟩⟩
  obtain ⟨C,y,b⟩ := charge a hk Subset.rfl closed
  have sub : G ⊆ (branches G).biUnion id := by
    intro e m
    obtain ⟨B,u,v⟩ := componentExists a m
    exact mem_biUnion.mpr ⟨B,branchMem.mpr u,v⟩
  have l : G.card ≤ ∑ B ∈ branches G, B.card := (card_le_card sub).trans (card_biUnion_le)
  have v := card_le_card (show (branches G).biUnion near ⊆ near G from
    biUnion_subset.mpr (fun B m => nearMono (branchMem.mp m).sub))
  have d := card_sdiff_add_card_eq_card (shNear a.1)
  have e := (global a hk n).1
  exact ⟨C,fun K m => (y K m).1,by omega⟩
end BES.Charge
end

-- EvenBES/Theorem51.lean
section
namespace BES
open Finset Growth TypeA Block
open scoped Classical
variable {α : Type} [DecidableEq α] {G : Fam α} {k : ℕ}

theorem theorem51 (a : Adm k G) (hk : 8 ≤ k) (ev : Even k) :
    8*G.card + ((pairs G (k/2)) \ pairs G 2).card ≤ 3*(pairs G (k/2)).card := by
  obtain ⟨C,h,cost⟩ := Charge.cost a (by omega)
  let A := C.filter (Qualifies G)
  let B := C.filter fun K => ¬ Qualifies G K
  have ha : ∀ K ∈ A, Qualifies G K := fun _ m => (mem_filter.mp m).2
  have hb : ∀ K ∈ B, TypeBLink G K := fun K m =>
    ⟨h K (mem_filter.mp m).1,(mem_filter.mp m).2⟩
  obtain ⟨_,_,_,_,d,_⟩ := lemma57 a hk ev B hb
  have c : A.card + B.card = C.card := card_filter_add_card_filter_not (Qualifies G)
  exact LinkCount.fromLinks a hk ev ha d (by omega)

end BES
end

-- EvenBES/AvoidUpper.lean
section
namespace BES.Construct
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

lemma pcount (G : Fam α) (j : ℕ) : (pairs G j).card ≤ (V G).card.choose 2 := by
  have s : pairs G j ⊆ (V G).powersetCard 2 := filter_subset _ _
  exact (card_le_card s).trans (card_powersetCard _ _).le

lemma stepCost {v w : ℕ} {c : ℝ} (p : 1/6 ≤ c) (h : w+3 ≤ v) :
    (w:ℝ)+0 ≤ v ∧ c*(w:ℝ)^2 + (v:ℝ)-3 ≤ c*(v:ℝ)^2 := by
  have l : (w:ℝ)+3 ≤ v := by exact_mod_cast h
  have wn := Nat.cast_nonneg (α:=ℝ) w
  have sub : (w:ℝ)^2 ≤ ((v:ℝ)-3)^2 := by nlinarith
  have t := mul_le_mul_of_nonneg_left sub (show 0 ≤ c by linarith)
  have r := mul_le_mul_of_nonneg_right p (show 0 ≤ 6*(v:ℝ)-9 by linarith)
  constructor <;> linarith

theorem pruneBound {c : ℝ} (p : 1/6 ≤ c)
    (upperAdm : ∀ H : Fam α, Adm k H → (H.card:ℝ) ≤ c*(V H).card^2) (a : Avoid k G) :
    (G.card:ℝ) ≤ c * (V G).card^2 + (k:ℝ)*(V G).card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases g : Adm k G
    · exact (upperAdm _ g).trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨B,s,h,y⟩ := pruneStep a g
    have w := ih B s ⟨fun _ m => a.1 _ (s.1 m),fun _ m => a.2 _ (m.trans s.1)⟩
    have r : (G.card:ℝ)+3 ≤ B.card + (k:ℝ) + (V G).card := by
      exact_mod_cast (show G.card+3 ≤ B.card+k+(V G).card by omega)
    have l : ((V B).card:ℝ)+3 ≤ (V G).card := by exact_mod_cast h
    have cost := (stepCost p h).2
    have q := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) k)
    linarith [Nat.cast_nonneg (α:=ℝ) k]

end
end BES.Construct
end

-- EvenBES/AvoidLimit.lean
section
namespace BES.Construct
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

theorem envelopeFrom {c : ℝ} (hk : 1 ≤ k) (p : 1/6 ≤ c)
    (upperAdm : ∀ H : Fam (Fin n), Adm k H → (H.card:ℝ) ≤ c*(V H).card^2) (hn : 1 ≤ n) :
    density k n ≤ c + (k:ℝ)/n := by
  have emp : Avoid k (∅ : Fam (Fin n)) := by
    refine ⟨by simp [Triple],fun S s eq => ?_⟩
    have := card_le_card s
    rw [card_empty] at this
    omega
  obtain ⟨H,h,e,_⟩ := attains emp
  have r := pruneBound p upperAdm h
  have v := card_le_card (subset_univ (V H))
  rw [card_univ,Fintype.card_fin] at v
  have l : ((V H).card:ℝ) ≤ n := by exact_mod_cast v
  have b := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) l 2
  have z := mul_le_mul_of_nonneg_left b (show 0 ≤ c by linarith)
  have y := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) k)
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold density
  rw [← e,div_le_iff₀ (pow_pos p 2),add_mul,show (k:ℝ)/n*(n:ℝ)^2 = (k:ℝ)*n by field_simp]
  linarith

theorem eventuallyFrom {b : ℝ} (env : ∀ n : ℕ, 1 ≤ n → density k n ≤ b + (k:ℝ)/n)
    {c : ℝ} (l : b < c) :
    ∀ᶠ n in atTop, density k n < c := by
  have q : Tendsto (fun n : ℕ => b + (k:ℝ)/n) atTop (𝓝 (b)) := by
    simpa [div_eq_mul_inv] using
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (k:ℝ)).const_add (b))
  filter_upwards [eventually_ge_atTop 1,q.eventually (gt_mem_nhds l)] with n hn h
  exact (env n hn).trans_lt h

def Lower (k : ℕ) (c : ℝ) := ∀ b < c, ∀ᶠ n in atTop, b < density k n

end
end BES.Construct
end

-- EvenBES/Warp.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

section
variable {α γ : Type} [DecidableEq α] [DecidableEq γ]
  {f : α → γ} {S T : Fam α} {X : Finset α}

def warp (f : α → γ) (S : Fam α) := S.image (Finset.image f)

lemma warpV (f : α → γ) (S : Fam α) : V (warp f S) = (V S).image f := by
  ext x
  simp only [warp,V,mem_biUnion,mem_image,id_eq]
  constructor
  · rintro ⟨_,⟨e,m,rfl⟩,a⟩
    obtain ⟨y,u,rfl⟩ := mem_image.mp a
    exact ⟨y,⟨e,m,u⟩,rfl⟩
  rintro ⟨y,⟨e,m,u⟩,rfl⟩
  exact ⟨_,⟨e,m,rfl⟩,mem_image.mpr ⟨y,u,rfl⟩⟩

omit [DecidableEq α] in
lemma innerInj (h : Set.InjOn f X) {U W : Finset α} (u : U ⊆ X) (w : W ⊆ X)
    (e : U.image f = W.image f) : U = W :=
  Subset.antisymm ((image_subset_image_iff_of_injOn h u w).mp e.le)
    ((image_subset_image_iff_of_injOn h w u).mp e.ge)

lemma warpCard (h : Set.InjOn f (V S)) : (warp f S).card = S.card :=
  card_image_of_injOn (fun _ a _ b => innerInj h (Block.edgeV a) (Block.edgeV b))

omit [DecidableEq α] in
lemma warpPowerset (h : Set.InjOn f X) (m : ℕ) :
    (X.image f).powersetCard m = warp f (X.powersetCard m) := by
  ext e
  constructor
  · intro he
    obtain ⟨s,c⟩ := mem_powersetCard.mp he
    obtain ⟨t,u,rfl⟩ := subset_image_iff.mp s
    rw [card_image_of_injOn (h.mono u)] at c
    exact mem_image.mpr ⟨t,mem_powersetCard.mpr ⟨u,c⟩,rfl⟩
  intro he
  obtain ⟨t,u,rfl⟩ := mem_image.mp he
  obtain ⟨s,c⟩ := mem_powersetCard.mp u
  exact mem_powersetCard.mpr ⟨image_subset_image s,(card_image_of_injOn (h.mono s)).trans c⟩

lemma warpTriple (h : Set.InjOn f (V S)) (t : Triple S) : Triple (warp f S) := by
  intro e m
  obtain ⟨a,u,rfl⟩ := mem_image.mp m
  exact (card_image_of_injOn (h.mono (Block.edgeV u))).trans (t _ u)

lemma warpTight (h : Set.InjOn f (V S)) : Tight (warp f S) ↔ Tight S := by
  rw [Tight,Tight,warpV,warpCard h,card_image_of_injOn h]
  exact and_congr_left' image_nonempty

lemma warpAdm (h : Set.InjOn f (V S)) (a : Adm k S) : Adm k (warp f S) := by
  refine ⟨warpTriple h a.1,fun W w ne l => ?_⟩
  obtain ⟨A,t,rfl⟩ := subset_image_iff.mp w
  have y := h.mono (monoV t)
  change (warp f A).card ≤ k at l
  rw [warpCard y] at l
  change (warp f A).card + 2 ≤ (V (warp f A)).card ∧
    ((warp f A).card = k → (warp f A).card+3 ≤ (V (warp f A)).card)
  rw [warpCard y,warpV,card_image_of_injOn y]
  exact a.2 _ t (image_nonempty.mp ne) l

end

lemma warpValid {f : ℕ → ℕ} (h : Function.Injective f) (a : Valid k d β F P) :
    Valid k d β (warp f F) (warp f P) := by
  refine ⟨warpTriple h.injOn a.triple,image_nonempty.mpr a.ne,?_,?_,?_,?_⟩
  · intro p m
    obtain ⟨x,t,rfl⟩ := mem_image.mp m
    rw [warpV,card_image_of_injective _ h]
    exact ⟨(a.pair _ t).1,image_subset_image (a.pair _ t).2⟩
  · intro S s ne l
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    change (warp f A).card ≤ k at l
    rw [warpCard h.injOn] at l
    change (warp f A).card + 2 ≤ (V (warp f A)).card
    rw [warpCard h.injOn,warpV,card_image_of_injective _ h]
    exact a.sparse _ t (image_nonempty.mp ne) l
  · intro S s tr l u
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    have e : (A.image (Finset.image f)).card = A.card := warpCard h.injOn
    rw [e] at l u ⊢
    exact a.divides _ t ((warpTight h.injOn).mp tr) l u
  · intro S s tr l u
    obtain ⟨A,t,rfl⟩ := subset_image_iff.mp s
    have e : (A.image (Finset.image f)).card = A.card := warpCard h.injOn
    rw [e] at l u
    change (V (warp f A)).powersetCard 2 ⊆ warp f P
    rw [warpV,warpPowerset h.injOn]
    exact image_subset_image (a.paid _ t ((warpTight h.injOn).mp tr) l u)

lemma warpDebt {f : ℕ → ℕ} (h : Function.Injective f) (F P : System) :
    ((V (warp f F)).powersetCard 2 \ warp f P).card = ((V F).powersetCard 2 \ P).card := by
  rw [warpV,warpPowerset h.injOn,warp,warp,← image_sdiff _ _ (image_injective h),
    card_image_of_injective _ (image_injective h)]

end
end BES.Construct
end

-- EvenBES/ThinCount.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

variable {α γ : Type} [DecidableEq α] [DecidableEq γ] {I : Finset α}
  {X : α → Finset γ} {U : Finset γ} {D : Finset (Finset α)}

lemma coverCounting {ι : Type} [DecidableEq ι] {Y : Finset ι} {W : ι → Finset α}
    (c : I ⊆ Y.biUnion W) (bound : ∀ y ∈ Y, (W y).card ≤ r) : I.card ≤ Y.card * r := by
  have w := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at w
  exact (card_le_card c).trans (card_biUnion_le.trans w)

def choices (I : Finset α) (X : α → Finset γ) (t : Finset γ) :=
  I.filter (fun a => X a ⊆ t)

omit [DecidableEq α] in
lemma countUnder (inj : Set.InjOn X I) (t : Finset γ) :
    (choices I X t).card ≤ 2^t.card := by
  have sub : (choices I X t).image X ⊆ t.powerset := image_subset_iff.mpr
    (fun _ m => mem_powerset.mpr (mem_filter.mp m).2)
  have y := card_le_card sub
  rwa [card_image_of_injOn (inj.mono (show choices I X t ⊆ I from filter_subset _ _)),card_powerset] at y

lemma countSmall (l : r ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r)
    (bound : ∀ t ⊆ U, t.card = r → (choices I X t).card ≤ m) :
    D.card ≤ U.card^r * 2^m := by
  have c : D ⊆ (U.powersetCard r).biUnion (fun t => (choices I X t).powerset) := by
    intro J h
    obtain ⟨s,sub,z⟩ := small J h
    obtain ⟨t,u,v,e⟩ := exists_subsuperset_card_eq sub z l
    exact mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨v,e⟩,
      mem_powerset.mpr (fun i y => mem_filter.mpr ⟨s y,biUnion_subset.mp u i y⟩)⟩
  have b : ∀ t ∈ U.powersetCard r, (choices I X t).powerset.card ≤ 2^m := by
    intro t h
    obtain ⟨u,e⟩ := mem_powersetCard.mp h
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide) (bound t u e)
  apply (coverCounting c b).trans
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

def patternCost (s r : ℕ) : ℝ := (s:ℝ)^r * ((2:ℝ)^(2^r : ℕ))

lemma simpleCount (inj : Set.InjOn X I) (u : U.card = s*N) (l : r ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r) :
    (D.card:ℝ) ≤ patternCost s r * (N:ℝ)^r := by
  have y := countSmall (m:=2^r) l small (fun t _ e => by rw [← e]; exact countUnder inj t)
  rw [u,mul_pow,mul_right_comm] at y
  unfold patternCost
  exact_mod_cast y

end
end BES.Construct
end

-- EvenBES/Repeat.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}

def vol {β : Type} (f : α → Finset β) (I : Finset α) := ∑ i ∈ I, (f i).card

def Thin (X : α → Finset ℕ) (I : Finset α) :=
  ∀ J ⊆ I, J.Nonempty → vol X J + 2 ≤ 2*J.card + (J.biUnion X).card

def Fits (X : α → Finset ℕ) (B : α → Fam ℕ) (I : Finset α) :=
  ∀ i ∈ I, B i ⊆ (X i).powersetCard 2

omit [DecidableEq α] in
lemma onePair (fit : Fits X B I) (s : J ⊆ I) (h : i ∈ I)
    (c : (X i ∩ J.biUnion X).card ≤ 2) :
    (B i ∩ J.biUnion B).card ≤ 1 := by
  have u : B i ∩ J.biUnion B ⊆ (X i ∩ J.biUnion X).powersetCard 2 := by
    intro p m
    obtain ⟨a,b⟩ := mem_inter.mp m
    obtain ⟨j,t,y⟩ := mem_biUnion.mp b
    obtain ⟨r,z⟩ := mem_powersetCard.mp (fit i h a)
    have w := (mem_powersetCard.mp (fit j (s t) y)).1
    exact mem_powersetCard.mpr ⟨subset_inter r (fun _ g => mem_biUnion.mpr ⟨j,t,w g⟩),z⟩
  have l := card_le_card u
  rw [card_powersetCard] at l
  exact l.trans ((Nat.choose_le_choose 2 c).trans (by decide))

lemma repeatBound (fit : Fits X B I) (thin : Thin X I) (ne : I.Nonempty) :
    vol B I + 1 ≤ I.card + (I.biUnion B).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    let P := fun J : Finset α => J.Nonempty ∧ vol X J + 2 = 2*J.card + (J.biUnion X).card ∧
      vol B J + 1 ≤ J.card + (J.biUnion B).card
    obtain ⟨a,t⟩ := ne
    have p : P {a} := by simp [P,vol,add_comm]
    obtain ⟨J,m,mx⟩ := exists_max_image (I.powerset.filter P) card
      ⟨_,mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr t),p⟩⟩
    obtain ⟨s,n,e,b⟩ := mem_filter.mp m
    have u := mem_powerset.mp s
    by_cases eq : I = J
    · exact eq.symm ▸ b
    have d : Disjoint ((I \ J).biUnion B) (J.biUnion B) := by
      apply disjoint_left.mpr
      intro y v w
      obtain ⟨i,h,r⟩ := mem_biUnion.mp v
      obtain ⟨hi,ni⟩ := mem_sdiff.mp h
      have z := insert_subset hi u
      have l := thin _ z (insert_nonempty _ _)
      have qc := card_insert_of_notMem ni
      have tx : vol X (insert i J) = (X i).card + vol X J := sum_insert ni
      have tb : vol B (insert i J) = (B i).card + vol B J := sum_insert ni
      rw [biUnion_insert,tx,qc] at l
      have ix := card_union_add_card_inter (X i) (J.biUnion X)
      have ib := card_union_add_card_inter (B i) (J.biUnion B)
      have ub := onePair fit u hi (by omega)
      have lb : 2 ≤ (X i ∩ J.biUnion X).card := by
        obtain ⟨j,f,g⟩ := mem_biUnion.mp w
        obtain ⟨o,c⟩ := mem_powersetCard.mp (fit i hi r)
        have q := (mem_powersetCard.mp (fit j (u f) g)).1
        exact c.ge.trans (card_le_card (subset_inter o (fun _ hy => mem_biUnion.mpr ⟨j,f,q hy⟩)))
      have step : P (insert i J) := by
        refine ⟨insert_nonempty _ _,?_,?_⟩
        · rw [biUnion_insert,tx,qc];omega
        rw [biUnion_insert,tb,qc];omega
      have := mx _ (mem_filter.mpr ⟨mem_powerset.mpr z,step⟩)
      omega
    have f : I \ J ⊆ I := sdiff_subset
    have l := card_le_card u
    have c := card_sdiff_of_subset u
    have r := card_pos.mpr n
    have v : (I \ J).Nonempty := sdiff_nonempty.mpr (fun h => eq (Subset.antisymm h u))
    have y := ih _ ⟨f,fun h => by have := card_le_card h;omega⟩
      (fun _ h => fit _ (f h)) (fun _ h => thin _ (h.trans f)) v
    have j : vol B (I \ J) + vol B J = vol B I := sum_sdiff u
    have g := card_union_of_disjoint d
    rw [← union_biUnion,sdiff_union_of_subset u] at g
    omega

end
end BES.Construct
end

-- EvenBES/RepeatCore.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}

lemma noIsolated (fit : Fits X B I) (thin : Thin X I) (two : 2 ≤ I.card)
    (many : I.card + (I.biUnion B).card ≤ vol B I + 1) (h : i ∈ I) :
    ∃ p ∈ B i, p ∈ (I.erase i).biUnion B := by
  by_contra! bad
  have d := disjoint_left.mpr bad
  have e := card_erase_add_one h
  have s : I.erase i ⊆ I := erase_subset _ _
  have y := repeatBound (X:=X) (B:=B) (I:=I.erase i)
    (fun _ u => fit _ (s u)) (fun _ u => thin _ (u.trans s))
    (card_pos.mp (by omega))
  have t : vol B I = (B i).card + vol B (I.erase i) := by
    conv => lhs; rw [← insert_erase h]
    exact sum_insert (notMem_erase _ _)
  have z : (I.biUnion B).card = (B i).card + ((I.erase i).biUnion B).card := by
    conv => lhs; rw [← insert_erase h,biUnion_insert,card_union_of_disjoint d]
  omega

variable {Y : α → Finset ℕ}

lemma shrinkStep (s : ∀ a ∈ insert i J, Y a ⊆ X a) (n : i ∉ J)
    (r : vol Y J + (J.biUnion X).card ≤ vol X J + (J.biUnion Y).card) :
    vol Y (insert i J) + ((insert i J).biUnion X).card ≤
      vol X (insert i J) + ((insert i J).biUnion Y).card ∧
    (vol Y (insert i J) + ((insert i J).biUnion X).card =
      vol X (insert i J) + ((insert i J).biUnion Y).card →
      X i ∩ J.biUnion X ⊆ Y i) := by
  have u : J.biUnion Y ⊆ J.biUnion X := biUnion_subset.mpr fun a h x m =>
    mem_biUnion.mpr ⟨a,h,s _ (mem_insert_of_mem h) m⟩
  have sub := inter_subset_inter (s i (mem_insert_self _ _)) u
  have l := card_le_card sub
  have x := card_union_add_card_inter (X i) (J.biUnion X)
  have y := card_union_add_card_inter (Y i) (J.biUnion Y)
  simp only [vol,sum_insert n,biUnion_insert] at r ⊢
  refine ⟨by omega,fun e => ?_⟩
  exact (eq_of_subset_of_card_le sub (by omega)).ge.trans inter_subset_left

lemma shrink (s : ∀ i ∈ I, Y i ⊆ X i) :
    vol Y I + (I.biUnion X).card ≤ vol X I + (I.biUnion Y).card := by
  induction I using Finset.induction_on with
  | empty => simp [vol]
  | @insert i J n ih => exact (shrinkStep s n (ih (fun _ h => s _ (mem_insert_of_mem h)))).1

lemma retains (s : ∀ i ∈ I, Y i ⊆ X i)
    (eq : vol Y I + (I.biUnion X).card = vol X I + (I.biUnion Y).card) (h : i ∈ I) :
    X i ∩ (I.erase i).biUnion X ⊆ Y i := by
  have u := shrink (I:=I.erase i) (X:=X) (Y:=Y) (fun _ t => s _ (mem_of_mem_erase t))
  have v : ∀ j ∈ insert i (I.erase i), Y j ⊆ X j := by rwa [insert_erase h]
  exact (shrinkStep v (notMem_erase _ _) u).2 (by rwa [insert_erase h])

end
end BES.Construct
end

-- EvenBES/RepeatParts.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

def verts (E : α → System) (i : α) := V (E i)
def unpaid (E L : α → System) (i : α) := (verts E i).powersetCard 2 \ L i
def shadowAll (E : α → System) (i : α) := (verts E i).powersetCard 2

structure Pile (k d β : ℕ) (I : Finset α) (E L : α → System) : Prop where
  seed : ∀ i ∈ I, Valid k d β (E i) (L i)
  thin : ∀ J ⊆ I, J.Nonempty → J.card ≤ k →
    vol (verts E) J + 2 ≤ 2*J.card + (J.biUnion (verts E)).card

structure Batch (k d β : ℕ) (I : Finset α) (E L : α → System) : Prop where
  seed : ∀ i ∈ I, Valid k d β (E i) (L i)
  thin : ∀ J ⊆ I, J.Nonempty → J.card ≤ k →
    vol (verts E) J + 2 ≤ 2*J.card + (J.biUnion (verts E)).card
  count : ∀ J ⊆ I, 2 ≤ J.card → J.card ≤ k →
    vol (verts E) J + 2 = 2*J.card + (J.biUnion (verts E)).card →
    J.card + (J.biUnion (unpaid E L)).card ≤ vol (unpaid E L) J + 1

omit [DecidableEq α] in
lemma Batch.pile (b : Batch k d β I E L) : Pile k d β I E L := ⟨b.seed,b.thin⟩

lemma Pile.sep (b : Pile k d β I E L) (hk : 2 ≤ k) :
    (I : Set α).PairwiseDisjoint E := by
  intro i hi j hj ne
  have s : ({i,j} : Finset α) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
  have x := b.thin _ s (insert_nonempty _ _) (by rw [card_pair ne];exact hk)
  rw [vol,sum_pair ne,card_pair ne,biUnion_insert,singleton_biUnion] at x
  apply disjoint_left.mpr
  intro e u v
  have a : e ⊆ verts E i ∩ verts E j := subset_inter (Block.edgeV u) (Block.edgeV v)
  have c := card_le_card a
  have t := (b.seed _ hi).triple _ u
  have y := card_union_add_card_inter (verts E i) (verts E j)
  omega

lemma Pile.splitParts (b : Pile k d β I E L) (hk : 2 ≤ k)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) :
    ∃ J ⊆ I, ∃ A : α → System, J.Nonempty ∧ J.card ≤ S.card ∧
      (∀ i ∈ J, A i ⊆ E i ∧ (A i).Nonempty) ∧
      S = J.biUnion A ∧ S.card = vol A J ∧ V S = J.biUnion (verts A) := by
  let A := fun i => S ∩ E i
  let J := I.filter (fun i => (A i).Nonempty)
  have u : J ⊆ I := filter_subset _ _
  have a : ∀ i ∈ J, A i ⊆ E i ∧ (A i).Nonempty :=
    fun _ h => ⟨inter_subset_right,(mem_filter.mp h).2⟩
  have eq : S = J.biUnion A := by
    ext e
    constructor
    · intro he
      obtain ⟨i,t,r⟩ := mem_biUnion.mp (s he)
      have y : e ∈ A i := mem_inter.mpr ⟨he,r⟩
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨t,⟨e,y⟩⟩,y⟩
    intro he
    obtain ⟨i,_,r⟩ := mem_biUnion.mp he
    exact (mem_inter.mp r).1
  have pw : (J : Set α).PairwiseDisjoint A :=
    fun i hi j hj ne => Disjoint.mono (a _ hi).1 (a _ hj).1 (b.sep hk (u hi) (u hj) ne)
  have c : S.card = vol A J := (congrArg card eq).trans (card_biUnion pw)
  have l : ∑ _i ∈ J, 1 ≤ vol A J :=
    sum_le_sum (fun i h => card_pos.mpr (a i h).2)
  simp at l
  refine ⟨J,u,A,?_,by omega,a,eq,c,?_⟩
  · by_contra! h
    simp [h] at eq
    exact n.ne_empty eq
  rw [eq]
  ext x
  simp only [verts,V,mem_biUnion,id_eq]
  constructor
  · rintro ⟨e,⟨i,h,y⟩,m⟩
    exact ⟨i,h,e,y,m⟩
  rintro ⟨i,h,e,y,m⟩
  exact ⟨e,⟨i,h,y⟩,m⟩

lemma Batch.sep (b : Batch k d β I E L) (hk : 2 ≤ k) :
    (I : Set α).PairwiseDisjoint E := b.pile.sep hk

end
end BES.Construct
end

-- EvenBES/Transversals.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

def mark {X : Finset ℕ} (z : X → Fin N) (x : ℕ) :=
  Nat.pair x (if h : x ∈ X then (z ⟨x,h⟩).val else 0)

lemma markInj {X : Finset ℕ} (z : X → Fin N) : Function.Injective (mark z) :=
  fun _ _ e => (Nat.pair_eq_pair.mp e).1

lemma transInj (X : Finset ℕ) (N : ℕ) :
    Function.Injective (fun z : X → Fin N => X.image (mark z)) := by
  intro z y eq
  funext a
  have h : mark z a.val ∈ X.image (mark y) := eq.le (mem_image_of_mem (mark z) a.property)
  obtain ⟨w,_,e⟩ := mem_image.mp h
  obtain ⟨t,u⟩ := Nat.pair_eq_pair.mp e
  subst w
  exact Fin.ext (by simpa [a.property] using u.symm)

def ambient (X : Finset ℕ) (N : ℕ) :=
  (X ×ˢ range N).image (fun v => Nat.pair v.1 v.2)

lemma ambientSize (X : Finset ℕ) (N : ℕ) : (ambient X N).card = X.card*N := by
  have inj : Function.Injective (fun v : ℕ × ℕ => Nat.pair v.1 v.2) :=
    fun _ _ h => Prod.ext (Nat.pair_eq_pair.mp h).1 (Nat.pair_eq_pair.mp h).2
  rw [ambient,card_image_of_injective _ inj,card_product,card_range]

lemma markSub {X : Finset ℕ} (z : X → Fin N) : X.image (mark z) ⊆ ambient X N := by
  apply image_subset_iff.mpr
  intro x h
  exact mem_image.mpr ⟨(x,(z ⟨x,h⟩).val),mem_product.mpr ⟨h,mem_range.mpr (Fin.isLt _)⟩,
    by simp [mark,h]⟩

structure Transversals (I U : Finset ℕ) (E L : ℕ → System) (N s b : ℕ) : Prop where
  size : I.card = N^s
  room : U.card = s*N
  inj : Set.InjOn (verts E) I
  sub : ∀ i ∈ I, verts E i ⊆ U
  order : ∀ i ∈ I, (verts E i).card = s
  debts : ∀ i ∈ I, (unpaid E L i).card = b

theorem transversals (v : Valid k d β F P) (l : 1 ≤ N) :
    ∃ (I U : Finset ℕ) (E L : ℕ → System),
    Transversals I U E L N (V F).card ((V F).powersetCard 2 \ P).card ∧
    (∀ i ∈ I, Valid k d β (E i) (L i)) ∧
    (∀ i ∈ I, (E i).card = F.card) ∧ (∀ i ∈ I, (L i).card = P.card) ∧
    (Adm k F → ∀ i ∈ I, Adm k (E i)) := by
  let T := (V F) → Fin N
  have : Nonempty T := ⟨fun _ => ⟨0,l⟩⟩
  let code := fun z : T => ((Fintype.equivFin T) z).val
  have inj : Function.Injective code :=
    fun _ _ e => (Fintype.equivFin T).injective (Fin.ext e)
  let I := univ.image code
  let f := fun i => mark (Function.invFun code i)
  have j : ∀ i, Function.Injective (f i) := fun _ => markInj _
  let E := fun i => warp (f i) F
  let L := fun i => warp (f i) P
  have eq : ∀ i, verts E i = (V F).image (f i) := fun i => warpV (f i) F
  refine ⟨I,ambient (V F) N,E,L,?_,fun i _ => warpValid (j i) v,
    fun i _ => warpCard (j i).injOn,fun i _ => warpCard (j i).injOn,fun a i _ => warpAdm (j i).injOn a⟩
  refine ⟨?_,ambientSize _ _,?_,?_,?_,fun i _ => warpDebt (j i) F P⟩
  · unfold I
    rw [card_image_of_injective _ inj,card_univ]
    simp [T]
  · intro i hi a ha e
    rw [eq,eq] at e
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp ha
    unfold f at e
    rw [Function.leftInverse_invFun inj x,Function.leftInverse_invFun inj y] at e
    exact congrArg code (transInj _ _ e)
  · intro i _
    rw [eq]
    exact markSub _
  intro i _
  rw [eq,card_image_of_injective _ (j i)]

end
end BES.Construct
end

-- EvenBES/Coin.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

variable {α γ : Type} [DecidableEq α] {U J : Finset α} {p : ℝ}

def coin (U : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, (p^S.card * (1-p)^(U \ S).card) * f S

lemma coinMono (hp : 0 ≤ p) (lp : p ≤ 1) {f g : Finset α → ℝ}
    (h : ∀ S ⊆ U, f S ≤ g S) : coin U p f ≤ coin U p g := by
  have := sub_nonneg.mpr lp
  exact sum_le_sum (fun S m => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp m)) (by positivity))

lemma coinAdd (U : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    coin U p (fun S => f S + g S) = coin U p f + coin U p g := by
  simp [coin,mul_add,sum_add_distrib]

lemma coinMul (U : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    coin U p (fun S => c * f S) = c * coin U p f := by
  unfold coin
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma coinSum (U : Finset α) (p : ℝ) (K : Finset γ) (f : γ → Finset α → ℝ) :
    coin U p (fun S => ∑ j ∈ K, f j S) = ∑ j ∈ K, coin U p (f j) := by
  simp only [coin,mul_sum]
  exact sum_comm

lemma coinConst (U : Finset α) (p c : ℝ) : coin U p (fun _ => c) = c := by
  have z := prod_add (fun _ : α => p) (fun _ => 1-p) U
  simp only [prod_const,show p+(1-p)=1 by ring,one_pow] at z
  unfold coin
  rw [← sum_mul,← z,one_mul]

lemma coinAll (p : ℝ) (h : J ⊆ U) :
    coin U p (fun S => if J ⊆ S then 1 else 0) = p^J.card := by
  let g := fun x : α => if x ∈ J then (0:ℝ) else 1-p
  have lhs : (∏ x ∈ U, (p+g x)) = p^J.card := by
    rw [← prod_sdiff h]
    have y : ∀ x ∈ U \ J, p + g x = 1 := by
      intro x m
      simp [g,(mem_sdiff.mp m).2]
    have z : ∀ x ∈ J, p + g x = p := by
      intro x m
      simp [g,m]
    rw [prod_congr rfl y,prod_congr rfl z,prod_const,prod_const,one_pow,one_mul]
  rw [← lhs,prod_add (fun _ : α => p) g]
  unfold coin
  apply sum_congr rfl
  intro S _
  dsimp only
  by_cases j : J ⊆ S
  · have y : ∀ x ∈ U \ S, g x = 1-p := by
      intro x m
      exact if_neg (fun l => (mem_sdiff.mp m).2 (j l))
    rw [if_pos j,mul_one,prod_congr rfl y,prod_const,prod_const]
  obtain ⟨x,m,n⟩ := not_subset.mp j
  rw [if_neg j,mul_zero,prod_eq_zero (f:=g) (mem_sdiff.mpr ⟨h m,n⟩) (by simp [g,m]),mul_zero]

lemma coinCard (U : Finset α) (p : ℝ) :
    coin U p (fun S => (S.card:ℝ)) = U.card*p := by
  unfold coin
  have e : ∀ S ∈ U.powerset, (S.card:ℝ) = ∑ i ∈ U, if ({i} : Finset α) ⊆ S then (1:ℝ) else 0 := by
    intro S m
    have y : U.filter (· ∈ S) = S := by
      ext x
      exact mem_filter.trans ⟨And.right,fun h => ⟨mem_powerset.mp m h,h⟩⟩
    simp only [singleton_subset_iff,← sum_filter,y,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl (fun S m => congrArg (_ * ·) (e S m))]
  change coin U p (fun S => ∑ i ∈ U, if ({i} : Finset α) ⊆ S then (1:ℝ) else 0) = _
  rw [coinSum U p U (fun i S => if ({i} : Finset α) ⊆ S then 1 else 0)]
  have y : ∀ i ∈ U, coin U p (fun S => if ({i} : Finset α) ⊆ S then 1 else 0) = p :=
    fun i h => by rw [coinAll p (singleton_subset_iff.mpr h),card_singleton,pow_one]
  rw [sum_congr rfl y,sum_const,nsmul_eq_mul]

end
end BES.Construct
end

-- EvenBES/CoinPick.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

variable {α γ : Type} [DecidableEq α] [DecidableEq γ] {U : Finset γ} {I J : Finset α}
  {p x δ : ℝ} {B : α → Finset γ} {D : Finset (Finset α)}

def pick (I : Finset α) (B : α → Finset γ) (S : Finset γ) (A : Finset α) :=
  I.filter fun i => i ∈ A ∧ B i ⊆ S

lemma pickSub (I : Finset α) (B : α → Finset γ) (S : Finset γ) (A : Finset α) :
    pick I B S A ⊆ I := filter_subset _ _

def trial (U : Finset γ) (I : Finset α) (x p : ℝ) (f : Finset γ → Finset α → ℝ) :=
  coin U x (fun S => coin I p (f S))

lemma trialAdd (U : Finset γ) (I : Finset α) (x p : ℝ) (f g : Finset γ → Finset α → ℝ) :
    trial U I x p (fun S A => f S A + g S A) = trial U I x p f + trial U I x p g := by
  simp only [trial,coinAdd]

lemma trialMul (U : Finset γ) (I : Finset α) (x p δ : ℝ) (f : Finset γ → Finset α → ℝ) :
    trial U I x p (fun S A => δ * f S A) = δ * trial U I x p f := by
  simp only [trial,coinMul]

lemma trialSum {ι : Type} (U : Finset γ) (I : Finset α) (x p : ℝ) (K : Finset ι)
    (f : ι → Finset γ → Finset α → ℝ) :
    trial U I x p (fun S A => ∑ j ∈ K, f j S A) = ∑ j ∈ K, trial U I x p (f j) := by
  unfold trial
  simp_rw [show ∀ S, coin I p (fun A => ∑ j ∈ K, f j S A) = ∑ j ∈ K, coin I p (f j S) from
    fun S => coinSum _ _ _ (fun j => f j S)]
  exact coinSum _ _ _ (fun j S => coin I p (f j S))

lemma trialAll (sub : ∀ i ∈ I, B i ⊆ U) (s : J ⊆ I) (x p : ℝ) :
    trial U I x p (fun S A => if J ⊆ pick I B S A then 1 else 0) =
    p^J.card*x^(J.biUnion B).card := by
  have r : ∀ S A, J ⊆ pick I B S A ↔ J ⊆ A ∧ J.biUnion B ⊆ S := by
    intro S A
    exact ⟨fun h => ⟨fun _ t => (mem_filter.mp (h t)).2.1,
      biUnion_subset.mpr (fun _ t => (mem_filter.mp (h t)).2.2)⟩,
      fun ⟨u,v⟩ _ t => mem_filter.mpr ⟨s t,u t,biUnion_subset.mp v _ t⟩⟩
  have y : ∀ S, coin I p (fun A => if J ⊆ A ∧ J.biUnion B ⊆ S then 1 else 0) =
      p^J.card*(if J.biUnion B ⊆ S then 1 else 0) := by
    intro S
    by_cases z : J.biUnion B ⊆ S
    · simp [z,coinAll p s]
    simp [z,coinConst]
  have u : J.biUnion B ⊆ U := biUnion_subset.mpr (fun _ t => sub _ (s t))
  unfold trial
  simp_rw [r,y]
  rw [coinMul,coinAll x u]

lemma trialSize (sub : ∀ i ∈ I, B i ⊆ U) (size : ∀ i ∈ I, (B i).card = b) (x p : ℝ) :
    trial U I x p (fun S A => ((pick I B S A).card:ℝ)) = I.card*(p*x^b) := by
  let f := fun i S A => if ({i} : Finset α) ⊆ pick I B S A then (1:ℝ) else 0
  have e : ∀ S A, ((pick I B S A).card:ℝ) = ∑ i ∈ I, f i S A := by
    intro S A
    simp only [f,pick,singleton_subset_iff,mem_filter,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext i
    simp
  have u : ∀ i ∈ I, trial U I x p (f i) = p*x^b := by
    intro i h
    unfold f
    rw [trialAll sub (singleton_subset_iff.mpr h),card_singleton,pow_one,singleton_biUnion,size _ h]
  simp_rw [e]
  rw [trialSum _ _ _ _ _ f,sum_congr rfl u,sum_const,nsmul_eq_mul]

lemma trialBad (sub : ∀ i ∈ I, B i ⊆ U) (dsub : ∀ J ∈ D, J ⊆ I) (x p : ℝ) :
    trial U I x p (fun S A => ((D.filter (· ⊆ pick I B S A)).card:ℝ)) =
    ∑ J ∈ D, p^J.card*x^(J.biUnion B).card := by
  let f := fun J S A => if J ⊆ pick I B S A then (1:ℝ) else 0
  have e : ∀ S A, ((D.filter (· ⊆ pick I B S A)).card:ℝ) = ∑ J ∈ D, f J S A := by
    intro S A
    simp [f]
  simp_rw [e]
  rw [trialSum _ _ _ _ _ f]
  exact sum_congr rfl (fun J h => trialAll sub (dsub J h) x p)

theorem pickSaving (sub : ∀ i ∈ I, B i ⊆ U) (size : ∀ i ∈ I, (B i).card = b)
    (dsub : ∀ J ∈ D, J ⊆ I)
    (hx : 0 ≤ x) (lx : x ≤ 1) (hp : 0 ≤ p) (lp : p ≤ 1)
    (win : (U.card:ℝ)*x + δ*(∑ J ∈ D, p^J.card*x^(J.biUnion B).card) < δ*(I.card*(p*x^b))) :
    ∃ M ⊆ I, ((M.biUnion B).card:ℝ) + δ*(D.filter (· ⊆ M)).card < δ*M.card := by
  by_contra! no
  have t : trial U I x p (fun S A => δ*((pick I B S A).card:ℝ)) ≤
      trial U I x p (fun S A => (S.card:ℝ) + δ*((D.filter (· ⊆ pick I B S A)).card:ℝ)) := by
    apply coinMono hx lx
    intro S _
    apply coinMono hp lp
    intro A _
    have u : (pick I B S A).biUnion B ⊆ S := biUnion_subset.mpr
      (fun _ h => (mem_filter.mp h).2.2)
    exact (no _ (pickSub _ _ _ _)).trans (add_le_add_left (by exact_mod_cast card_le_card u) _)
  have c : trial U I x p (fun S _ => (S.card:ℝ)) = U.card*x := by
    simp only [trial,coinConst,coinCard]
  rw [trialMul,trialSize sub size,trialAdd,c,trialMul,trialBad sub dsub] at t
  exact (not_lt_of_ge t) win

end
end BES.Construct
end

-- EvenBES/CoinPrices.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

def poolCost (s r k z : ℕ) (a : ℝ) :=
  ∑ q ∈ range (k+1), patternCost s (r*q+z) * a^q

lemma poolNonneg (s r k z : ℕ) {a : ℝ} (l : 0 ≤ a) :
    0 ≤ poolCost s r k z a :=
  sum_nonneg (fun _ _ => by unfold patternCost; positivity)

variable {p a x c : ℝ}

lemma payPower (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (e : a*x^b = c*x)
    (le : b*q+2 ≤ m+q) : a^q*x^m ≤ c^q*x^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < (x^b)^q by positivity)
  have l := pow_le_pow_of_le_one hx.le lx le
  calc
    _ = (a*x^b)^q*x^m := by rw [mul_pow]; ring
    _ = c^q*x^(m+q) := by rw [e,mul_pow,pow_add];ring
    _ ≤ c^q*x^(b*q+2) := mul_le_mul_of_nonneg_left l (by positivity)
    _ = _ := by rw [pow_add,pow_mul]; ring

variable {α γ : Type} [DecidableEq α] [DecidableEq γ] {I : Finset α}
  {X : α → Finset γ} {U : Finset γ} {D : Finset (Finset α)}
  {B : α → System}

def price (B : α → System) (p x : ℝ) (J : Finset α) := p^J.card * x^(J.biUnion B).card

lemma priceSum {z : ℕ} {v : ℝ} (lN : 1 ≤ N)
    (pin : p*(N:ℝ)^r = a) (vn : 0 ≤ v)
    (inj : Set.InjOn X I) (u : U.card = s*N) (l : r*q+z ≤ U.card)
    (small : ∀ J ∈ D, J ⊆ I ∧ J.biUnion X ⊆ U ∧ (J.biUnion X).card ≤ r*q+z)
    (cost : ∀ J ∈ D, J.card = q ∧ a^q*x^(J.biUnion B).card ≤ v) :
    (∑ J ∈ D, price B p x J) ≤ patternCost s (r*q+z) * v * (N:ℝ)^z := by
  have nn : (0:ℝ) < N := by exact_mod_cast lN
  have h := simpleCount inj u l small
  · apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^(r*q) by positivity)
    rw [sum_mul]
    have e : ∀ J ∈ D, price B p x J * (N:ℝ)^(r*q) ≤ v := by
      intro T t
      obtain ⟨f,g⟩ := cost T t
      unfold price
      rw [f,pow_mul,mul_right_comm,← mul_pow,pin]
      exact g
    have z' := sum_le_sum e
    rw [sum_const,nsmul_eq_mul] at z'
    apply z'.trans
    apply (mul_le_mul_of_nonneg_right h vn).trans
    rw [pow_add]
    exact le_of_eq (by ring)

end
end BES.Construct
end

-- EvenBES/RepeatTight.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

lemma Pile.localize (b : Pile k d β I E L) (hk : 2 ≤ k)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) (l : S.card ≤ k) :
    S.card + 2 ≤ (V S).card ∧ (Tight S →
      ∃ J ⊆ I, ∃ A : α → System, J.Nonempty ∧ J.card ≤ S.card ∧
        S = J.biUnion A ∧ S.card = vol A J ∧
        (∀ i ∈ J, A i ⊆ E i ∧ Tight (A i) ∧ (A i).card ≤ k) ∧
        vol (verts E) J + 2 = 2*J.card + (J.biUnion (verts E)).card ∧
        (∀ i ∈ J, verts E i ∩ (J.erase i).biUnion (verts E) ⊆ verts A i)) := by
  obtain ⟨J,u,A,ne,sz,a,eq,c,v⟩ := b.splitParts hk s n
  have small : ∀ i ∈ J, (A i).card ≤ k := by
    intro i h
    have r : A i ⊆ S := by
      rw [eq]
      exact fun _ m => mem_biUnion.mpr ⟨_,h,m⟩
    exact (card_le_card r).trans l
  have cost : ∀ i ∈ J, (A i).card + 2 ≤ (verts A i).card :=
    fun i h => (b.seed i (u h)).sparse _ (a i h).1 (a i h).2 (small i h)
  have y := sum_le_sum cost
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm J.card] at y
  change vol A J + 2*J.card ≤ vol (verts A) J at y
  have fit : ∀ i ∈ J, verts A i ⊆ verts E i := fun i h => monoV (a i h).1
  have r := shrink fit
  have thin : Thin (verts E) J :=
    fun K t z => b.thin _ (t.trans u) z ((card_le_card t).trans (sz.trans l))
  have t := thin J Subset.rfl ne
  refine ⟨by rw [v];omega,fun tight => ?_⟩
  have te := tight.2
  rw [v] at te
  have every : ∀ i ∈ J, Tight (A i) := by
    intro i h
    refine ⟨(a i h).2,?_⟩
    have x := sum_le_sum (s:=J.erase i) (fun j z => cost j (mem_of_mem_erase z))
    rw [sum_add_distrib,sum_const,smul_eq_mul] at x
    have e := sum_erase_add _ (fun j => (A j).card) h
    have f := sum_erase_add _ (fun j => (verts A j).card) h
    have q := card_erase_add_one h
    have z := cost i h
    change (verts A i).card = (A i).card+2
    unfold vol at *
    omega
  exact ⟨J,u,A,ne,sz,eq,c,fun i h => ⟨(a i h).1,every i h,small i h⟩,by omega,
    fun _ h => retains fit (by omega) h⟩

lemma Batch.inside (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ d = 1)
    (s : S ⊆ I.biUnion E) (tight : Tight S) (l : S.card ≤ k) :
    (3 ≤ S.card → d ∣ S.card) ∧
    (S.card ≤ 2*β+1 → ∃ i ∈ I, S ⊆ E i) := by
  obtain ⟨J,u,A,ne,sz,eq,c,a,t,keep⟩ := (b.pile.localize hk s tight.1 l).2 tight
  by_cases w : J.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp w
    rw [singleton_biUnion] at eq
    subst S
    have h := mem_singleton_self i
    exact ⟨(b.seed i (u h)).divides _ (a i h).1 tight l,fun _ => ⟨i,u h,(a i h).1⟩⟩
  have thin : Thin (verts E) J :=
    fun K v z => b.thin _ (v.trans u) z ((card_le_card v).trans (sz.trans l))
  have two : 2 ≤ J.card := by have := card_pos.mpr ne; omega
  have many := b.count _ u two (sz.trans l) t
  have f : Fits (verts E) (unpaid E L) J := fun _ _ => sdiff_subset
  have big : ∀ i ∈ J, β + 1 ≤ (A i).card := by
    intro i h
    obtain ⟨p,m,z⟩ := noIsolated f thin two many h
    obtain ⟨j,g,o⟩ := mem_biUnion.mp z
    have q := mem_of_mem_erase g
    obtain ⟨sub,pc⟩ := mem_powersetCard.mp (f i h m)
    have sub' := (mem_powersetCard.mp (f j q o)).1
    have meet : p ⊆ verts E i ∩ (J.erase i).biUnion (verts E) :=
      subset_inter sub (fun _ e => mem_biUnion.mpr ⟨j,g,sub' e⟩)
    have z' := keep i h
    by_contra! bad
    exact (mem_sdiff.mp m).2 ((b.seed i (u h)).paid _ (a i h).1 (a i h).2.1
      (a i h).2.2 (by omega) (mem_powersetCard.mpr ⟨meet.trans z',pc⟩))
  constructor
  · intro _
    by_cases dz : d = 1
    · rw [dz];exact one_dvd _
    have bb := hb.resolve_right dz
    rw [c]
    apply Finset.dvd_sum
    intro i h
    exact (b.seed i (u h)).divides _ (a i h).1 (a i h).2.1 (a i h).2.2 (by have := big i h;omega)
  intro low
  have x := sum_le_sum big
  rw [sum_const,smul_eq_mul] at x
  have q := Nat.mul_le_mul_right (β+1) two
  unfold vol at c
  omega

lemma Batch.analyzeWith (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ d = 1)
    (s : S ⊆ I.biUnion E) (n : S.Nonempty) (l : S.card ≤ k) :
    S.card + 2 ≤ (V S).card ∧ (Tight S →
      (3 ≤ S.card → d ∣ S.card) ∧
      (S.card ≤ 2*β+1 → (V S).powersetCard 2 ⊆ I.biUnion (shadowAll E))) := by
  refine ⟨(b.pile.localize hk s n l).1,fun tight => ?_⟩
  obtain ⟨u,v⟩ := b.inside hk hb s tight l
  refine ⟨u,fun q p m => ?_⟩
  obtain ⟨i,h,z⟩ := v q
  obtain ⟨sub,pc⟩ := mem_powersetCard.mp m
  exact mem_biUnion.mpr ⟨i,h,mem_powersetCard.mpr ⟨sub.trans (monoV z),pc⟩⟩

end
end BES.Construct
end

-- EvenBES/RepeatValid.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

lemma Batch.validWith (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β ∨ d = 1) (ne : I.Nonempty) :
    Valid k d (2*β+1) (I.biUnion E) (I.biUnion (shadowAll E)) := by
  constructor
  · intro e h
    obtain ⟨i,m,x⟩ := mem_biUnion.mp h
    exact (b.seed i m).triple _ x
  · obtain ⟨i,h⟩ := ne
    obtain ⟨e,m⟩ := (b.seed i h).ne
    exact ⟨e,mem_biUnion.mpr ⟨i,h,m⟩⟩
  · intro p m
    obtain ⟨i,h,y⟩ := mem_biUnion.mp m
    obtain ⟨s,c⟩ := mem_powersetCard.mp y
    have t : E i ⊆ I.biUnion E := fun _ z => mem_biUnion.mpr ⟨i,h,z⟩
    exact ⟨c,s.trans (monoV t)⟩
  · exact fun _ s n l => (b.analyzeWith hk hb s n l).1
  · exact fun _ s t l => ((b.analyzeWith hk hb s t.1 l).2 t).1
  exact fun _ s t l => ((b.analyzeWith hk hb s t.1 l).2 t).2

lemma Batch.valid (b : Batch k d β I E L) (hk : 2 ≤ k) (hb : 2 ≤ β) (ne : I.Nonempty) :
    Valid k d (2*β+1) (I.biUnion E) (I.biUnion (shadowAll E)) :=
  b.validWith hk (.inl hb) ne

lemma Batch.cost (b : Batch k d β I E L) (hk : 2 ≤ k) {e j : ℕ}
    (c : ∀ i ∈ I, (E i).card = e) (q : ∀ i ∈ I, (L i).card = j) :
    (I.biUnion E).card = I.card*e ∧
    (I.biUnion (shadowAll E)).card ≤ I.card*j + (I.biUnion (unpaid E L)).card := by
  constructor
  · rw [card_biUnion (b.sep hk),sum_congr rfl c,sum_const,smul_eq_mul]
  have sub : I.biUnion (shadowAll E) ⊆ I.biUnion L ∪ I.biUnion (unpaid E L) := by
    intro p m
    obtain ⟨i,h,x⟩ := mem_biUnion.mp m
    by_cases v : p ∈ L i
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,h,v⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,h,mem_sdiff.mpr ⟨x,v⟩⟩)
  have z : (I.biUnion L).card ≤ ∑ i ∈ I, (L i).card := card_biUnion_le
  rw [sum_congr rfl q,sum_const,smul_eq_mul] at z
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right z _))

lemma paidPosOne {F P : System} (v : Valid k d β F P) (hk : 2 ≤ k) (hb : 1 ≤ β) :
    0 < P.card := by
  obtain ⟨e,h⟩ := v.ne
  have c := v.triple _ h
  obtain ⟨p,s,t⟩ := exists_subset_card_eq (show 2 ≤ e.card by omega)
  exact card_pos.mpr ⟨p,v.paid {e} (singleton_subset_iff.mpr h) (Block.singleT c)
    (by rw [card_singleton];omega) (by rw [card_singleton];omega)
    (mem_powersetCard.mpr ⟨by rwa [Block.singleV],t⟩)⟩

lemma paidPos {F P : System} (v : Valid k d β F P) (hk : 2 ≤ k) (hb : 2 ≤ β) :
    0 < P.card := paidPosOne v hk (by omega)

lemma compareRate {e j m x y ε : ℝ} (p : 0 < ε) (u : 0 < e) (v : 1 ≤ j)
    (_w : 0 < m) (z : 0 < y) (a : x = m*e) (c : y ≤ m*j + (ε/e)*m) :
    e/j-ε ≤ x/y := by
  have jp : 0 < j := by linarith
  have dp : 0 < ε/e := div_pos p u
  have g : 1 ≤ j*(j+ε/e) := one_le_mul_of_one_le_of_one_le v (by linarith)
  have h := mul_le_mul_of_nonneg_left g p.le
  have e1 : e*(ε/e) = ε := by field_simp
  have q : e/j-ε ≤ e/(j+ε/e) := by
    rw [sub_le_comm,div_sub_div _ _ jp.ne' (by positivity : j+ε/e ≠ 0),
      div_le_iff₀ (by positivity)]
    linarith
  apply q.trans
  rw [a,div_le_div_iff₀ (by positivity) z]
  linarith [mul_le_mul_of_nonneg_left c u.le]

end
end BES.Construct
end

-- EvenBES/LowerRoute.lean
section
namespace BES.Construct
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {G S T A B E : Fam α} {X : Finset α} {i j k n m : ℕ}

open Seeds

def PackAll (k : ℕ) : Prop :=
  ∀ G : System, Adm k G → G.Nonempty →
    Lower k ((G.card:ℝ)/(2*((pairs G (k/2)).card:ℝ)))

lemma pay (hk : 4 ≤ k) (pack : PackAll k) {F L : System} (a : Adm k F)
    (ne : F.Nonempty) (s : pairs F (k/2) ⊆ L) : Lower k (ratio F L / 2) := by
  have l : ((pairs F (k/2)).card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast card_le_card s
  have p : (0 : ℝ) < ((pairs F (k/2)).card : ℝ) := by
    exact_mod_cast nonemptyPairs (by omega) a ne
  intro b hb
  apply pack F a ne b
  apply lt_of_lt_of_le hb
  unfold ratio
  rw [← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)

lemma liftLower {d : ℕ} {E J : System} (hk : 4 ≤ k) (nd : ¬ d ∣ k) (pack : PackAll k)
    (lift : Lift k d) (v : Valid k d 2 E J) : Lower k (ratio E J / 2) := by
  intro c l
  obtain ⟨b,F,L,bl,w,h⟩ := Seeds.iterate lift v k (ratio E J / 2-c) (sub_pos.mpr l)
  have sub : pairs F (k/2) ⊆ L := by
    intro p hp
    obtain ⟨_,j,t,r,S,s,u,e,y⟩ := mem_filter.mp hp
    exact w.paid S s u (by omega) (by omega) (mem_powersetCard.mpr ⟨y,r⟩)
  exact pay hk pack (Seeds.admissible hk nd w) w.ne sub c (by linarith)

end
end BES.Construct
end

-- EvenBES/RepeatLift.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

def Sampling (k d : ℕ) :=
  ∀ β, 2 ≤ β → ∀ F P, Valid k d β F P → ∀ δ : ℝ, 0 < δ →
    ∃ (M : Finset ℕ) (C R : ℕ → System), M.Nonempty ∧ Batch k d β M C R ∧
      (∀ i ∈ M, (C i).card = F.card) ∧ (∀ i ∈ M, (R i).card = P.card) ∧
      ((M.biUnion (unpaid C R)).card:ℝ) ≤ δ*M.card

theorem lifting (hk : 2 ≤ k) (sample : Sampling k d) : Lift k d := by
  intro b hb F P v ε ep
  have e : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr v.ne
  obtain ⟨M,C,R,n,g,h,t,w⟩ := sample b hb F P v (ε/F.card) (div_pos ep e)
  obtain ⟨a,c⟩ := g.cost hk h t
  have valid := g.valid hk hb n
  have l : ((M.biUnion (shadowAll C)).card:ℝ) ≤
      (M.card:ℝ)*P.card + ((M.biUnion (unpaid C R)).card:ℝ) := by exact_mod_cast c
  refine ⟨_,_,valid,compareRate (m:=(M.card:ℝ)) ep e ?_ ?_ ?_ ?_ (l.trans (add_le_add_right w _))⟩
  · exact_mod_cast (show 1 ≤ P.card from paidPos v hk hb)
  · exact_mod_cast card_pos.mpr n
  · exact_mod_cast paidPos valid hk (by omega)
  exact_mod_cast a

end
end BES.Construct
end

-- EvenBES/RepeatDelete.lean
section
namespace BES.Construct
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {I J : Finset α} {X : α → Finset ℕ} {B : α → Fam ℕ} {i : α}
open Seeds
variable {E L A : α → System} {k d β : ℕ} {S : System}

def safeCopies (k : ℕ) (E L : α → System) (J : Finset α) :=
  J.Nonempty → J.card ≤ k →
    vol (verts E) J + 2 ≤ 2*J.card + (J.biUnion (verts E)).card ∧
    (2 ≤ J.card → vol (verts E) J + 2 = 2*J.card + (J.biUnion (verts E)).card →
      J.card + (J.biUnion (unpaid E L)).card ≤ vol (unpaid E L) J + 1)

def failures (k : ℕ) (E L : α → System) (I : Finset α) :=
  I.powerset.filter (fun J => ¬ safeCopies k E L J)

lemma deletion (h : ∀ i ∈ I, Valid k d β (E i) (L i)) :
    ∃ M ⊆ I, I.card ≤ M.card + (failures k E L I).card ∧ Batch k d β M E L := by
  let F := failures k E L I
  have nonempty : ∀ J ∈ F, J.Nonempty := by
    intro J m
    by_contra g
    exact (mem_filter.mp m).2 (fun n => (g n).elim)
  let hit := fun J : Finset α => if n : J.Nonempty then ({n.choose} : Finset α) else ∅
  let D := F.biUnion hit
  have cost : D.card ≤ F.card := by
    have u : D.card ≤ ∑ J ∈ F, (hit J).card := card_biUnion_le
    have w : ∀ J ∈ F, (hit J).card = 1 := by
      intro J m
      simp [hit,nonempty J m]
    simpa only [sum_congr (s₁:=F) rfl w,sum_const,smul_eq_mul,mul_one] using u
  have g : ∀ J ⊆ I \ D, safeCopies k E L J := by
    intro J s
    by_contra bad
    have m : J ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (s.trans sdiff_subset),bad⟩
    have n := nonempty J m
    have x : n.choose ∈ D := mem_biUnion.mpr ⟨J,m,by simp [hit,n]⟩
    exact (mem_sdiff.mp (s n.choose_spec)).2 x
  refine ⟨I \ D,sdiff_subset,?_,fun _ t => h _ (mem_sdiff.mp t).1,
    fun _ s n l => (g _ s n l).1,fun J s c l => ?_⟩
  · have r := card_sdiff_add_card_inter I D
    have t := card_le_card (inter_subset_right (s₁:=I) (s₂:=D))
    change I.card ≤ (I \ D).card + F.card
    omega
  exact (g J s (card_pos.mp (by omega)) l).2 c

def Profitable (k d : ℕ) :=
  ∀ β, 2 ≤ β → ∀ F P, Valid k d β F P → ∀ δ : ℝ, 0 < δ →
    ∃ (I : Finset ℕ) (E L : ℕ → System),
    (∀ i ∈ I, Valid k d β (E i) (L i)) ∧ (∀ i ∈ I, (E i).card = F.card) ∧
    (∀ i ∈ I, (L i).card = P.card) ∧
    ((I.biUnion (unpaid E L)).card:ℝ) + δ*(failures k E L I).card < δ*I.card

theorem sampleByDeletion (p : Profitable k d) : Sampling k d := by
  intro b hb F P v δ pos
  obtain ⟨M,C,R,h,t,u,c⟩ := p b hb F P v δ pos
  obtain ⟨N,s,l,g⟩ := deletion h
  have x : (M.card:ℝ) ≤ (N.card:ℝ) + (failures k C R M).card := by exact_mod_cast l
  have y := mul_le_mul_of_nonneg_left x pos.le
  have z : ((N.biUnion (unpaid C R)).card:ℝ) ≤ ((M.biUnion (unpaid C R)).card:ℝ) := by
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left (unpaid C R) s)
  refine ⟨N,C,R,?_,g,fun _ m => t _ (s m),fun _ m => u _ (s m),by linarith⟩
  by_contra! e
  rw [e,card_empty,Nat.cast_zero] at y
  linarith [Nat.cast_nonneg (α:=ℝ) (M.biUnion (unpaid C R)).card]

end
end BES.Construct
end

-- EvenBES/BadRates.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}
variable {E L : ℕ → System} {I U J : Finset ℕ} {p a x c δ : ℝ}

lemma Transversals.bad (t : Transversals I U E L N (r+2) b)
    (h : J ∈ failures k E L I) :
    J ⊆ I ∧ J.card ≤ k ∧ J.biUnion (verts E) ⊆ U ∧
      (J.biUnion (verts E)).card ≤ r*J.card+2 ∧
      (¬(J.biUnion (verts E)).card ≤ r*J.card+1 →
        b*J.card+2 ≤ (J.biUnion (unpaid E L)).card + J.card) := by
  obtain ⟨y,z⟩ := mem_filter.mp h
  have u := mem_powerset.mp y
  have l : J.card ≤ k := by
    by_contra n
    exact z (fun _ e => (n e).elim)
  refine ⟨u,l,biUnion_subset.mpr (fun _ i => t.sub _ (u i)),?_⟩
  have s : vol (verts E) J = r*J.card + 2*J.card := by
    rw [vol,sum_congr rfl (fun i m => t.order i (u m)),sum_const,smul_eq_mul]
    ring
  have w : vol (unpaid E L) J = b*J.card := by
    rw [vol,sum_congr rfl (fun i m => t.debts i (u m)),sum_const,smul_eq_mul,mul_comm]
  constructor
  · by_contra n
    exact z (fun _ _ => ⟨by omega,fun _ _ => by omega⟩)
  intro n
  by_contra g
  exact z (fun _ _ => ⟨by omega,fun _ _ => by omega⟩)

lemma Transversals.layer (t : Transversals I U E L N (r+2) b)
    (lN : 1 ≤ N) (room : r*q+2 ≤ U.card)
    (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (ha : 0 ≤ a)
    (e : a*x^b = c*x) (pin : p*(N:ℝ)^r = a) (k : ℕ) :
    (∑ J ∈ failures k E L I with J.card = q, price (unpaid E L) p x J) ≤
      patternCost (r+2) (r*q+1)*a^q*N +
      patternCost (r+2) (r*q+2)*c^q*x^2*(N:ℝ)^2 := by
  let short := fun J : Finset ℕ => (J.biUnion (verts E)).card ≤ r*q+1
  rw [← sum_filter_add_sum_filter_not _ short]
  apply add_le_add
  · rw [← pow_one (N:ℝ)]
    apply priceSum (z:=1) lN pin (by positivity) t.inj t.room (by omega)
    · intro J h
      obtain ⟨y,g⟩ := mem_filter.mp h
      obtain ⟨u,_,v,_⟩ := t.bad (mem_filter.mp y).1
      exact ⟨u,v,g⟩
    intro J h
    refine ⟨(mem_filter.mp (mem_filter.mp h).1).2,?_⟩
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.le lx)
  · rw [mul_assoc (patternCost _ _) (c^q) (x^2)]
    apply priceSum (z:=2) lN pin (by positivity) t.inj t.room room
    · intro J h
      obtain ⟨m,y⟩ := mem_filter.mp (mem_filter.mp h).1
      obtain ⟨u,_,v,w,_⟩ := t.bad m
      rw [y] at w
      exact ⟨u,v,w⟩
    intro J h
    obtain ⟨y,g⟩ := mem_filter.mp h
    obtain ⟨m,z⟩ := mem_filter.mp y
    obtain ⟨_,_,_,_,w⟩ := t.bad m
    rw [z] at w
    exact ⟨z,payPower hx lx hc e (w g)⟩

lemma Transversals.total (t : Transversals I U E L N (r+2) b)
    (lN : 1 ≤ N) (room : r*k+2 ≤ U.card)
    (hx : 0 < x) (lx : x ≤ 1) (hc : 0 < c) (ha : 0 ≤ a)
    (e : a*x^b = c*x) (pin : p*(N:ℝ)^r = a) :
    (∑ J ∈ failures k E L I, price (unpaid E L) p x J) ≤
      poolCost (r+2) r k 1 a*N + poolCost (r+2) r k 2 c*x^2*(N:ℝ)^2 := by
  have g : ∀ J ∈ failures k E L I, J.card ∈ range (k+1) :=
    fun _ m => mem_range.mpr (Nat.lt_succ_of_le (t.bad m).2.1)
  rw [← sum_fiberwise_of_maps_to g,poolCost,poolCost,sum_mul,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro q h
  have w := Nat.mul_le_mul_left r (Nat.le_of_lt_succ (mem_range.mp h))
  exact t.layer lN (by omega) hx lx hc ha e pin k

end
end BES.Construct
end

-- EvenBES/GreedyBase.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}

structure Board (ι : Type) (r k j : ℕ) where
  pt : ι → Finset ℕ
  pay : ι → System
  ar : ∀ i, (pt i).card = r+2
  charge : ∀ i, (pay i).card = j
  inside : ∀ i, pay i ⊆ (pt i).powersetCard 2
  jp : 1 ≤ j
  rp : 1 ≤ r

variable {H : Board ι r k j}

def Board.v (H : Board ι r k j) (S : Finset ι) := S.biUnion H.pt
def Board.paid (H : Board ι r k j) (S : Finset ι) := S.biUnion H.pay

omit [DecidableEq ι] in
lemma vMem (h : x ∈ S) : H.pt x ⊆ H.v S :=
  fun _ y => mem_biUnion.mpr ⟨x,h,y⟩
omit [DecidableEq ι] in
lemma paidMem (h : x ∈ S) : H.pay x ⊆ H.paid S :=
  fun _ y => mem_biUnion.mpr ⟨x,h,y⟩
omit [DecidableEq ι] in
lemma vMono (h : S ⊆ M) : H.v S ⊆ H.v M := biUnion_subset_biUnion_of_subset_left _ h
omit [DecidableEq ι] in
lemma paidMono (h : S ⊆ M) : H.paid S ⊆ H.paid M := biUnion_subset_biUnion_of_subset_left _ h

@[simp] lemma vIns : H.v (insert x S) = H.pt x ∪ H.v S := biUnion_insert
@[simp] lemma paidIns : H.paid (insert x S) = H.pay x ∪ H.paid S := biUnion_insert
omit [DecidableEq ι] in
@[simp] lemma vOne : H.v {x} = H.pt x := by simp [Board.v]
omit [DecidableEq ι] in
@[simp] lemma paidEmpty : H.paid ∅ = ∅ := by simp [Board.paid]

omit [DecidableEq ι] in
lemma vUpper (H : Board ι r k j) (S : Finset ι) : (H.v S).card ≤ S.card*(r+2) := by
  have u : (H.v S).card ≤ ∑ x ∈ S, (H.pt x).card := card_biUnion_le
  simpa [H.ar,smul_eq_mul] using u

omit [DecidableEq ι] in
lemma paidUpper (H : Board ι r k j) (S : Finset ι) : (H.paid S).card ≤ S.card*j := by
  have u : (H.paid S).card ≤ ∑ x ∈ S, (H.pay x).card := card_biUnion_le
  simpa [H.charge,smul_eq_mul] using u

lemma pairInfo (m : p ∈ H.paid S) : p ⊆ H.v S ∧ p.card = 2 := by
  obtain ⟨x,h,y⟩ := mem_biUnion.mp m
  obtain ⟨u,c⟩ := mem_powersetCard.mp (H.inside _ y)
  exact ⟨u.trans (vMem h),c⟩

omit [DecidableEq ι] in
lemma pairDis (h : (H.pt x ∩ H.pt y).card ≤ 1) : Disjoint (H.pay x) (H.pay y) := by
  apply disjoint_left.mpr
  intro p m n
  obtain ⟨s,t⟩ := mem_powersetCard.mp (H.inside _ m)
  have u := card_le_card (subset_inter s (mem_powersetCard.mp (H.inside _ n)).1)
  omega

structure Board.Crit (H : Board ι r k j) (C : Finset ι) : Prop where
  low : 3 ≤ C.card
  high : C.card ≤ k
  eq : (H.v C).card = r*C.card+2
  proper : ∀ S ⊂ C, 2 ≤ S.card → r*S.card+2 < (H.v S).card

def Board.Linear (H : Board ι r k j) (S : Finset ι) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (H.pt x ∩ H.pt y).card ≤ 2

def Board.Free (H : Board ι r k j) (M : Finset ι) (x : ι) :=
  Disjoint (H.pay x) (H.paid M) ∧ ∀ C, H.Crit C → x ∈ C → ¬ C.erase x ⊆ M

def Board.Indep (H : Board ι r k j) (M : Finset ι) := ∀ x ∈ M, H.Free (M.erase x) x
def Board.Ready (H : Board ι r k j) (X Y M : Finset ι) :=
  Y ⊆ M ∧ ∀ x ∈ X, H.Free M x

structure Board.Test (H : Board ι r k j) (X Y : Finset ι) : Prop where
  lin : H.Linear (X ∪ Y)
  ind : H.Indep Y
  free : ∀ x ∈ X, H.Free Y x

lemma Board.Free.out (h : H.Free M x) : x ∉ M := by
  intro m
  obtain ⟨p,t⟩ := card_pos.mp (show 0 < (H.pay x).card by rw [H.charge];exact H.jp)
  exact disjoint_left.mp h.1 t (paidMem m t)

lemma Board.Free.down (h : H.Free M x) (s : S ⊆ M) : H.Free S x :=
  ⟨Disjoint.mono_right (paidMono s) h.1,fun C c t u => h.2 C c t (u.trans s)⟩

lemma Board.Indep.down (h : H.Indep M) (s : S ⊆ M) : H.Indep S :=
  fun _ m => (h _ (s m)).down (erase_subset_erase _ s)

lemma Board.Indep.noCrit (h : H.Indep M) (c : H.Crit C) : ¬ C ⊆ M := by
  intro u
  have l := c.low
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < C.card by omega)
  exact (h _ (u m)).2 _ c m (erase_subset_erase x u)

lemma Board.Indep.add (h : H.Indep M) (g : H.Free M x) : H.Indep (insert x M) := by
  intro y hy
  rcases mem_insert.mp hy with rfl|m
  · rwa [erase_insert g.out]
  have ne : x ≠ y := fun e => g.out (e.symm ▸ m)
  rw [erase_insert_of_ne ne,Board.Free,paidIns]
  refine ⟨disjoint_union_right.mpr ⟨(Disjoint.mono_right (paidMem m) g.1).symm,(h _ m).1⟩,?_⟩
  intro C c t s
  by_cases u : x ∈ C
  · apply g.2 C c u
    intro i z
    obtain ⟨e,w⟩ := mem_erase.mp z
    by_cases j' : i = y
    · exact j' ▸ m
    exact mem_of_mem_erase ((mem_insert.mp (s (mem_erase.mpr ⟨j',w⟩))).resolve_left e)
  apply (h _ m).2 _ c t
  intro i z
  exact (mem_insert.mp (s z)).resolve_left (fun e => u (e ▸ mem_of_mem_erase z))

lemma Board.Test.dis (t : H.Test X Y) : Disjoint X Y :=
  disjoint_left.mpr fun _ m => (t.free _ m).out

lemma Board.Test.move (t : H.Test X Y) (m : y ∈ Y) : H.Test (insert y X) (Y.erase y) := by
  refine ⟨?_,t.ind.down (erase_subset _ _),?_⟩
  · rw [insert_union,← union_insert,insert_erase m]
    exact t.lin
  intro x h
  rcases mem_insert.mp h with rfl|a
  · exact t.ind _ m
  exact (t.free x a).down (erase_subset _ _)

end
end BES.Greedy
end

-- EvenBES/GreedyGeometry.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

lemma vSplit (H : Board ι r k j) (u : A ⊆ C) :
    (H.v A).card + (H.v C \ H.v A).card = (H.v C).card :=
  Nat.add_comm _ _ |>.trans (card_sdiff_add_card_eq_card (vMono u))

lemma Board.Crit.grow (c : H.Crit C) (s : A ⊂ C) (g : 2 ≤ A.card) :
    (H.v C \ H.v A).card < r*(C \ A).card := by
  have a := c.proper _ s g
  have y := c.eq
  have z := vSplit H s.1
  have t := congrArg (r * ·) (card_sdiff_add_card_eq_card s.1)
  rw [mul_add] at t
  omega

lemma Board.Crit.cut (c : H.Crit C) (m : x ∈ C) :
    (H.v C \ H.pt x).card = r*(C.erase x).card := by
  have u := vMem (H:=H) m
  have l := card_sdiff_add_card_eq_card u
  have y := c.eq
  have z := H.ar x
  have t := congrArg (r * ·) (card_erase_add_one m)
  rw [mul_add,mul_one] at t
  omega

lemma Board.Crit.touch (c : H.Crit C) (m : x ∈ C) :
    3 ≤ (H.pt x ∩ H.v (C.erase x)).card := by
  have l := card_erase_add_one m
  have z := c.low
  have p := c.proper _ (erase_ssubset m) (by omega)
  have t := congrArg (r * ·) l
  rw [mul_add,mul_one] at t
  have w := card_union_add_card_inter (H.pt x) (H.v (C.erase x))
  rw [← vIns,insert_erase m,H.ar,c.eq] at w
  omega

lemma Board.Crit.pair (c : H.Crit C) (u : x ∈ C) (v : y ∈ C) (ne : x ≠ y) :
    (H.pt x ∩ H.pt y).card ≤ 1 := by
  have s : ({x,y} : Finset ι) ⊆ C := insert_subset u (singleton_subset_iff.mpr v)
  have l := card_pair ne
  have t := c.low
  have p := c.proper _ ⟨s,fun h => by have := card_le_card h;omega⟩ l.ge
  rw [vIns,vOne,l] at p
  have w := card_union_add_card_inter (H.pt x) (H.pt y)
  rw [H.ar,H.ar] at w
  omega

lemma Board.Crit.essential (c : H.Crit C) (m : x ∈ C)
    (h : B ⊆ C.erase x) (n : B.Nonempty) :
    r*B.card ≤ (H.v B \ H.pt x).card ∧
    ((H.v B \ H.pt x).card ≤ r*B.card → B = C.erase x) := by
  have nx : x ∉ B := fun y => notMem_erase x C (h y)
  have t : insert x B ⊆ C := insert_subset m (h.trans (erase_subset _ _))
  have b := card_insert_of_notMem nx
  have z := card_pos.mpr n
  have a : H.v (insert x B) \ H.pt x = H.v B \ H.pt x := by
    rw [vIns]
    ext z
    by_cases hz : z ∈ H.pt x <;> simp [hz]
  have w := card_sdiff_add_card_eq_card (show H.pt x ⊆ H.v (insert x B) from vMem (mem_insert_self _ _))
  rw [a,H.ar] at w
  by_cases s : C ⊆ insert x B
  · have e := Subset.antisymm t s
    have g := c.cut m
    rw [← e,a,erase_insert nx] at g
    rw [← e,erase_insert nx,g]
    simp
  have p := c.proper _ ⟨t,s⟩ (by omega)
  rw [b,mul_add,mul_one] at p
  omega

def Board.Fresh (H : Board ι r k j) (S C : Finset ι) (x : ι) :=
  Disjoint (H.v C \ H.pt x) (H.v S)

lemma Board.Fresh.meet (h : H.Fresh S C x) (u : y ∈ C) (v : i ∈ S) :
    H.pt y ∩ H.pt i ⊆ H.pt x := by
  intro a m
  obtain ⟨m₁,m₂⟩ := mem_inter.mp m
  by_contra b
  exact disjoint_left.mp h (mem_sdiff.mpr ⟨vMem u m₁,b⟩) (vMem v m₂)

lemma Board.Fresh.one (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ C)
    (u : y ∈ C.erase x) :
    (H.pt y ∩ H.v S).card ≤ 1 := by
  obtain ⟨ne,v⟩ := mem_erase.mp u
  apply le_trans _ (c.pair v m ne)
  apply card_le_card
  intro a z
  obtain ⟨j,t,w⟩ := mem_biUnion.mp (mem_inter.mp z).2
  exact mem_inter.mpr ⟨(mem_inter.mp z).1,h.meet v t (mem_inter.mpr ⟨(mem_inter.mp z).1,w⟩)⟩

lemma Board.Fresh.sep (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ C) :
    Disjoint (C.erase x) S := by
  refine disjoint_left.mpr (fun i t y => ?_)
  have z := h.one c m t
  rw [inter_eq_left.mpr (vMem y),H.ar] at z
  omega

lemma Board.Fresh.charge (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ C)
    (u : y ∈ C.erase x) : Disjoint (H.pay y) (H.paid S) := by
  apply disjoint_left.mpr
  intro p a b
  obtain ⟨v,w⟩ := pairInfo b
  have t := card_le_card (subset_inter (mem_powersetCard.mp (H.inside _ a)).1 v)
  have e := h.one c m u
  omega

end
end BES.Greedy
end

-- EvenBES/GreedyRoot.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

lemma Board.Fresh.unique (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ S) (v : x ∈ C)
    (lin : H.Linear S) (d : H.Crit D) (sub : D ⊆ S ∪ C) (out : ¬ D ⊆ S) :
    D = C := by
  have t : D \ S ⊆ C.erase x := by
    intro y u
    obtain ⟨w,n⟩ := mem_sdiff.mp u
    exact mem_erase.mpr ⟨fun e => n (e.symm ▸ m),(mem_union.mp (sub w)).resolve_left n⟩
  have b := sdiff_nonempty.mpr out
  have j : D ∩ S ⊂ D := ⟨inter_subset_left,fun w => out (w.trans inter_subset_right)⟩
  have e : D \ (D ∩ S) = D \ S := by ext; simp
  have a : 1 ≤ (D ∩ S).card := by
    by_contra g
    have z : D ∩ S = ∅ := card_eq_zero.mp (by omega)
    rw [z,sdiff_empty] at e
    have w : D ⊂ C := ⟨(e.le.trans t).trans (erase_subset _ _),
      fun u => notMem_erase x C (t (e.le (u v)))⟩
    have := c.proper _ w (by have := d.low;omega)
    rw [d.eq] at this
    omega
  have y : H.v (D \ S) \ H.pt x ⊆ H.v D \ H.v (D ∩ S) := by
    intro i u
    obtain ⟨i₁,i₂⟩ := mem_sdiff.mp u
    exact mem_sdiff.mpr ⟨vMono sdiff_subset i₁,
      fun r' => disjoint_left.mp h (mem_sdiff.mpr ⟨vMono (t.trans (erase_subset _ _)) i₁,i₂⟩)
        (vMono inter_subset_right r')⟩
  obtain ⟨z,b'⟩ := c.essential v t b
  have l := card_le_card y
  have one : (D ∩ S).card = 1 := by
    by_contra w
    have := d.grow j (by omega)
    rw [e] at this
    omega
  obtain ⟨u,eq⟩ := card_eq_one.mp one
  obtain ⟨du,su⟩ := mem_inter.mp (show u ∈ D ∩ S by rw [eq];simp)
  have f : D.erase u = D \ S := by rw [eq,sdiff_singleton_eq_erase] at e; exact e
  have cut := d.cut du
  rw [f] at cut
  rw [eq,vOne] at l y
  have back := (eq_of_subset_of_card_le y (by omega)).ge
  have full := b' (by omega)
  have same : u = x := by
    by_contra n
    have sub' : H.pt x ∩ H.v (C.erase x) ⊆ H.pt x ∩ H.pt u := by
      rw [← full]
      intro i h'
      obtain ⟨p,q⟩ := mem_inter.mp h'
      refine mem_inter.mpr ⟨p,?_⟩
      by_contra z'
      exact (mem_sdiff.mp (back (mem_sdiff.mpr ⟨vMono sdiff_subset q,z'⟩))).2 p
    have := (c.touch v).trans (card_le_card sub')
    have := lin x m u su (Ne.symm n)
    omega
  subst u
  exact (insert_erase du).symm.trans ((congrArg (insert x) (f.trans full)).trans (insert_erase v))

lemma Board.Fresh.linear (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ S) (v : x ∈ C)
    (lin : H.Linear S) : H.Linear (S ∪ C) := by
  have one : ∀ i ∈ C, i ∉ S → ∀ j ∈ S, (H.pt i ∩ H.pt j).card ≤ 2 := by
    intro i u n j w
    have t := h.one (y:=i) c v (mem_erase.mpr ⟨fun e => n (e.symm ▸ m),u⟩)
    exact (card_le_card (inter_subset_inter Subset.rfl (vMem w))).trans (by omega)
  intro i a y b ne
  by_cases u : i ∈ S
  · by_cases t : y ∈ S
    · exact lin _ u _ t ne
    rw [inter_comm]
    exact one _ ((mem_union.mp b).resolve_left t) t _ u
  have g := (mem_union.mp a).resolve_left u
  rcases mem_union.mp b with w|w
  · exact one _ g u _ w
  exact (c.pair g w ne).trans (by decide)

lemma Board.Fresh.noOther (h : H.Fresh S C x) (c : H.Crit C) (m : x ∈ S) (v : x ∈ C)
    (lin : H.Linear S) (d : H.Crit D) (sub : D ⊆ S ∪ C) (fC : f ∈ C.erase x)
    (fd : f ∈ D) : D = C := h.unique c m v lin d sub
  (fun e => disjoint_left.mp (h.sep c v) fC (e fd))

end
end BES.Greedy
end

-- EvenBES/GreedyTest.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

lemma Board.Test.avoid (t : H.Test X Y) (c : H.Crit C) (u : C ⊆ X ∪ Y) (z : ι) :
    ¬ C ⊆ insert z Y := by
  intro s
  by_cases m : z ∈ X
  · by_cases n : z ∈ C
    · exact (t.free _ m).2 C c n
        (fun i h => (mem_insert.mp (s (mem_of_mem_erase h))).resolve_left (mem_erase.mp h).1)
    exact t.ind.noCrit c (fun _ h => (mem_insert.mp (s h)).resolve_left (fun e => n (e ▸ h)))
  apply t.ind.noCrit c
  intro i h
  rcases mem_insert.mp (s h) with rfl|w
  · exact (mem_union.mp (u h)).resolve_left m
  exact w

lemma Board.Test.separate (t : H.Test X Y) (w : i ∈ X ∪ Y) (m : y ∈ Y) (n : i ≠ y) :
    Disjoint (H.pay i) (H.pay y) := by
  rcases mem_union.mp w with a|a
  · exact Disjoint.mono_right (paidMem m) (t.free _ a).1
  exact Disjoint.mono_right (paidMem (mem_erase.mpr ⟨n.symm,m⟩)) (t.ind _ a).1

lemma testOf (d : Disjoint X Y) (l : H.Linear (X ∪ Y))
    (s : ∀ i ∈ X ∪ Y, ∀ y ∈ Y, i ≠ y → Disjoint (H.pay i) (H.pay y))
    (c : ∀ C, H.Crit C → C ⊆ X ∪ Y → ∀ z, ¬ C ⊆ insert z Y) : H.Test X Y := by
  have g : ∀ i ∈ X ∪ Y, H.Free (Y.erase i) i := by
    intro i m
    refine ⟨disjoint_left.mpr ?_,?_⟩
    · intro p u v
      obtain ⟨y,w,h⟩ := mem_biUnion.mp v
      exact disjoint_left.mp (s i m y (mem_of_mem_erase w) (mem_erase.mp w).1.symm) u h
    intro D b a h
    have sub : D ⊆ insert i Y := by
      rw [← insert_erase a]
      exact insert_subset_insert i (h.trans (erase_subset _ _))
    exact c D b (sub.trans (insert_subset m subset_union_right)) i sub
  refine ⟨l,fun _ m => g _ (mem_union_right _ m),fun i m => ?_⟩
  simpa [erase_eq_of_notMem (disjoint_left.mp d m)] using g i (mem_union_left _ m)

lemma Board.Test.addPay (t : H.Test X Y) (h : p ∈ H.paid X) (m : p ∈ H.pay f)
    (e : H.pt f ∩ H.v (X ∪ Y) = p) :
    H.Test (insert f X) Y ∧ f ∉ X ∪ Y ∧
    (H.paid (insert f X)).card+1 = (H.paid X).card+j := by
  have pc := (pairInfo h).2
  have nf : f ∉ X ∪ Y := by
    intro g
    have a := congrArg card e
    rw [inter_eq_left.mpr (vMem g),H.ar,pc] at a
    have := H.rp
    omega
  have uniq : ∀ q ∈ H.pay f, q ∈ H.paid (X ∪ Y) → q = p := by
    intro q u v
    obtain ⟨w,g⟩ := pairInfo v
    have sub := subset_inter (mem_powersetCard.mp (H.inside _ u)).1 w
    rw [e] at sub
    exact eq_of_subset_of_card_le sub (by omega)
  have pay : Disjoint (H.pay f) (H.paid Y) := by
    apply disjoint_left.mpr
    intro q u v
    obtain rfl := uniq q u (paidMono subset_union_right v)
    obtain ⟨i,a,b⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (t.free i a).1 b v
  have z : H.pay f ∩ H.paid X = {p} := by
    ext q
    exact ⟨fun a => mem_singleton.mpr (uniq q (mem_inter.mp a).1
      (paidMono subset_union_left (mem_inter.mp a).2)),by
        intro g;rw [mem_singleton] at g;subst q;exact mem_inter.mpr ⟨m,h⟩⟩
  have cc := card_union_add_card_inter (H.pay f) (H.paid X)
  rw [z,card_singleton,H.charge,← paidIns] at cc
  refine ⟨?_,nf,by omega⟩
  have fd : Disjoint (insert f X) Y :=
    disjoint_left.mpr (fun _ m n => by
      rcases mem_insert.mp m with rfl|r
      · exact nf (mem_union_right _ n)
      exact disjoint_left.mp t.dis r n)
  apply testOf fd
  · rw [insert_union]
    have l : ∀ i ∈ X ∪ Y, (H.pt f ∩ H.pt i).card ≤ 2 := by
      intro i w
      exact (card_le_card (inter_subset_inter Subset.rfl (vMem w))).trans (by rw [e,pc])
    intro i a y b n
    rcases mem_insert.mp a with rfl|u <;> rcases mem_insert.mp b with rfl|v
    · contradiction
    · exact l _ v
    · rw [inter_comm];exact l _ u
    exact t.lin _ u _ v n
  · rw [insert_union]
    intro i a y b n
    rcases mem_insert.mp a with rfl|u
    · exact Disjoint.mono_right (paidMem b) pay
    exact t.separate u b n
  rw [insert_union]
  intro C c u
  by_cases a : f ∈ C
  · have z' : C.erase f ⊆ X ∪ Y := fun _ w =>
      (mem_insert.mp (u (mem_of_mem_erase w))).resolve_left (mem_erase.mp w).1
    have q := (c.touch a).trans (card_le_card (inter_subset_inter Subset.rfl (vMono z')))
    rw [e,pc] at q
    omega
  exact t.avoid c (fun _ w => (mem_insert.mp (u w)).resolve_left (fun r => a (r ▸ w)))

end
end BES.Greedy
end

-- EvenBES/GreedyExpand.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}

def rest (C : Finset ι) (x f : ι) := (C.erase x).erase f

lemma restSub : rest C x f ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
@[simp] lemma mem_rest : i ∈ rest C x f ↔ i ≠ f ∧ i ≠ x ∧ i ∈ C := by simp [rest]

lemma restSize (v : x ∈ C) (u : f ∈ C.erase x) : (rest C x f).card+2 = C.card := by
  unfold rest
  have := card_erase_add_one v
  have := card_erase_add_one u
  omega

lemma expanded (m : x ∈ X) (v : x ∈ C) (u : f ∈ C.erase x) (Y : Finset ι) :
    insert f X ∪ (Y ∪ rest C x f) = (X ∪ Y) ∪ C := by
  have e : insert x (insert f (rest C x f)) = C := by rw [rest,insert_erase u,insert_erase v]
  conv => rhs;rw [← e]
  ext i
  simp only [mem_union,mem_insert]
  grind

lemma Board.Fresh.test (h : H.Fresh (X ∪ Y) C x) (c : H.Crit C) (m : x ∈ X)
    (v : x ∈ C) (u : f ∈ C.erase x) (t : H.Test X Y) :
    H.Test (insert f X) (Y ∪ rest C x f) := by
  have sub : rest C x f ⊆ C.erase x := erase_subset _ _
  have d := h.sep c v
  have xy : x ∈ X ∪ Y := mem_union_left _ m
  have old := disjoint_left.mp d
  have fd := old u
  have sd : Disjoint (insert f X) (Y ∪ rest C x f) := by
    apply disjoint_left.mpr
    intro i a b
    rcases mem_insert.mp a with rfl|w <;> rcases mem_union.mp b with y|z
    · exact fd (mem_union_right _ y)
    · exact (mem_rest.mp z).1 rfl
    · exact disjoint_left.mp t.dis w y
    exact old (sub z) (mem_union_left _ w)
  refine testOf sd ?_ ?_ ?_ <;> rw [expanded m v u]
  · exact h.linear c xy v t.lin
  · intro i a y b ne
    have a' : i ∈ X ∪ Y ∨ i ∈ C.erase x := by
      rcases mem_union.mp a with o|o
      · exact .inl o
      by_cases eq : i = x
      · exact .inl (eq.symm ▸ xy)
      exact .inr (mem_erase.mpr ⟨eq,o⟩)
    rcases a' with w|w <;> rcases mem_union.mp b with l|l
    · exact t.separate w l ne
    · exact Disjoint.mono_left (paidMem w) (h.charge c v (sub l)).symm
    · exact Disjoint.mono_right (paidMem (mem_union_right X l)) (h.charge c v w)
    exact pairDis (c.pair (mem_of_mem_erase w) (restSub l) ne)
  intro D g a z q
  by_cases o : D ⊆ X ∪ Y
  · refine t.avoid g o z ?_
    intro i p
    rcases mem_insert.mp (q p) with rfl|y
    · exact mem_insert_self _ _
    exact mem_insert_of_mem ((mem_union.mp y).resolve_right (fun l => old (sub l) (o p)))
  have eq := h.unique c xy v t.lin g a o
  subst D
  have xz := (mem_insert.mp (q v)).resolve_right (disjoint_left.mp sd (mem_insert_of_mem m))
  have fz := (mem_insert.mp (q (mem_of_mem_erase u))).resolve_right
    (disjoint_left.mp sd (mem_insert_self _ _))
  exact (mem_erase.mp u).1 (fz.trans xz.symm)

lemma Board.Fresh.stats (h : H.Fresh (X ∪ Y) C x) (c : H.Crit C)
    (v : x ∈ C) (u : f ∈ C.erase x) :
    (insert f X).card = X.card+1 ∧
    (Y ∪ rest C x f).card = Y.card+(C.card-2) ∧
    (H.paid (insert f X)).card = (H.paid X).card+j ∧
    Disjoint Y (rest C x f) := by
  have d := h.sep c v
  have s : Disjoint Y (rest C x f) :=
    Disjoint.mono subset_union_right (erase_subset f _) d.symm
  have b := Disjoint.mono_right (paidMono (subset_union_left (s₁:=X) (s₂:=Y))) (h.charge c v u)
  have g := restSize v u
  have n : f ∉ X := fun w => disjoint_left.mp d u (mem_union_left _ w)
  rw [card_insert_of_notMem n,card_union_of_disjoint s,paidIns,card_union_of_disjoint b,H.charge]
  exact ⟨rfl,by omega,by omega,s⟩

end
end BES.Greedy
end

-- EvenBES/GreedyBoard.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}

def Board.atPair (H : Board ι r k j) (p : Finset ℕ) :=
  univ.filter (fun x => p ∈ H.pay x)

def Board.atCrit (H : Board ι r k j) (x : ι) (q : ℕ) :=
  (univ : Finset ι).powerset.filter (fun C => H.Crit C ∧ x ∈ C ∧ C.card = q)

omit [DecidableEq ι] in
@[simp] lemma atPairMem : f ∈ H.atPair p ↔ p ∈ H.pay f := by simp [Board.atPair]
@[simp] lemma atCritMem : C ∈ H.atCrit x q ↔ H.Crit C ∧ x ∈ C ∧ C.card = q := by
  simp [Board.atCrit]

structure Board.Regular (H : Board ι r k j) (n g : ℕ) (h : ℕ → ℕ) : Prop where
  large : r*k+2 ≤ n
  kk : 2 ≤ k
  loc : ∀ i, H.pt i ⊆ range n
  under : ∀ U : Finset ℕ, (choices univ H.pt U).card ≤ U.card^(r+2)
  degree : ∀ p ∈ (range n).powersetCard 2, (H.atPair p).card = g
  degLim : g ≤ 2*j*n^r
  links : ∀ x q, (H.atCrit x q).card = h q
  some : Nonempty ι

lemma Board.Regular.pos (w : H.Regular n g h) : 1 ≤ n := by have := w.large;omega
lemma Board.Regular.v (w : H.Regular n g h) (S : Finset ι) : H.v S ⊆ range n :=
  biUnion_subset.mpr (fun _ _ => w.loc _)
lemma Board.Regular.paid (w : H.Regular n g h) (S : Finset ι) :
    H.paid S ⊆ (range n).powersetCard 2 :=
  fun _ m => mem_powersetCard.mpr ⟨(pairInfo m).1.trans (w.v _),(pairInfo m).2⟩

lemma Board.Regular.candidates (w : H.Regular n g h) : Fintype.card ι ≤ n^(r+2) := by
  have eq : choices univ H.pt (range n) = univ := filter_true_of_mem (fun i _ => w.loc i)
  have z := w.under (range n)
  rwa [eq,card_range,card_univ] at z

def box (r l : ℕ) := 2^(l^(r+2))

lemma boxMono (r : ℕ) (u : a ≤ b) : box r a ≤ box r b :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left u _)

variable {D₀ : Finset (Finset ι)}

lemma Board.Regular.count (w : H.Regular n g h)
    (ha : a ≤ n) (hw : W.card+a ≤ l)
    (u : ∀ C ∈ D₀, (H.v C \ W).card ≤ a) :
    D₀.card ≤ n^a * box r l := by
  have y : D₀ ⊆ ((range n).powersetCard a).biUnion
      (fun t => (choices univ H.pt (W ∪ t)).powerset) := by
    intro C c
    have sub : H.v C \ W ⊆ range n := sdiff_subset.trans (w.v C)
    obtain ⟨t,e,s,m⟩ := exists_subsuperset_card_eq sub (u C c) (by rwa [card_range])
    refine mem_biUnion.mpr ⟨t,mem_powersetCard.mpr ⟨s,m⟩,mem_powerset.mpr ?_⟩
    intro i z
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro p v
    by_cases q : p ∈ W
    · exact mem_union_left _ q
    exact mem_union_right _ (e (mem_sdiff.mpr ⟨vMem z v,q⟩))
  have b : ∀ t ∈ (range n).powersetCard a, (choices univ H.pt (W ∪ t)).powerset.card ≤ box r l := by
    intro t m
    have le := card_union_le W t
    rw [(mem_powersetCard.mp m).2] at le
    rw [card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (w.under _)).trans (boxMono _ (le.trans hw))
  apply (coverCounting y b).trans
  rw [card_powersetCard,card_range]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)

lemma Board.Regular.countOne (w : H.Regular n g h)
    (ha : a ≤ n) (hw : W.card+a ≤ l) (u : ∀ i ∈ S, (H.pt i \ W).card ≤ a) :
    S.card ≤ n^a * box r l := by
  let f := fun i : ι => ({i} : Finset ι)
  have z : ∀ C ∈ S.image f, (H.v C \ W).card ≤ a := by
    intro C m
    obtain ⟨i,t,rfl⟩ := mem_image.mp m
    simpa [f] using u i t
  have q := w.count ha hw z
  rwa [card_image_of_injective _ (show Function.Injective f by intro x y; simp [f])] at q

def linkCap (r k : ℕ) := box r (r+2+r*k)

lemma Board.Regular.link (w : H.Regular n g h) (l : 3 ≤ q) (u : q ≤ k) :
    h q ≤ n^(r*(q-1)) * linkCap r k := by
  obtain ⟨x⟩ := w.some
  rw [← w.links x q]
  have a := Nat.mul_le_mul_left r (show q-1 ≤ k by omega)
  have b := w.large
  apply w.count (W:=H.pt x) (by omega) (by rw [H.ar];omega)
  intro C m
  obtain ⟨c,p,e⟩ := atCritMem.mp m
  rw [c.cut p,card_erase_of_mem p,e]

end
end BES.Greedy
end

-- EvenBES/CopyBase.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}

abbrev Copy (X : Finset ℕ) (n : ℕ) := (↥X ↪ Fin n)

def label (i : Copy X n) (u : ℕ) :=
  if h : u ∈ X then (i ⟨u,h⟩).val else n+u

lemma labelOn (i : Copy X n) {u : ℕ} (h : u ∈ X) :
    label i u = (i ⟨u,h⟩).val := dif_pos h

lemma labelInj (i : Copy X n) : Function.Injective (label i) := by
  intro x y e
  unfold label at e
  split at e <;> split at e
  · exact congrArg Subtype.val (i.injective (Fin.ext e))
  · omega
  · omega
  omega

lemma labelLoc (i : Copy X n) : X.image (label i) ⊆ range n := by
  apply image_subset_iff.mpr
  intro x h
  rw [labelOn i h,mem_range]
  exact Fin.isLt _

lemma copyCard (X : Finset ℕ) (n : ℕ) :
    Fintype.card (Copy X n) = n.descFactorial X.card := by
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]

structure Mold (X : Finset ℕ) (P : System) (r : ℕ) : Prop where
  size : X.card = r+2
  rp : 1 ≤ r
  jp : 1 ≤ P.card
  inside : P ⊆ X.powersetCard 2

def Mold.board (v : Mold X P r) (k n : ℕ) : Board (Copy X n) r k P.card where
  pt i := X.image (label i)
  pay i := warp (label i) P
  ar i := (card_image_of_injective _ (labelInj i)).trans v.size
  charge i := warpCard (labelInj i).injOn
  inside := by
    intro i
    rw [warpPowerset (labelInj i).injOn]
    exact image_subset_image v.inside
  jp := v.jp
  rp := v.rp

lemma Mold.under (v : Mold X P r) (k n : ℕ) (U : Finset ℕ) :
    (choices univ (v.board k n).pt U).card ≤ U.card^(r+2) := by
  let A := choices univ (v.board k n).pt U
  let F : A → (↥X → ↥U) := fun i x =>
    ⟨label i.val x.val,(mem_filter.mp i.property).2 (mem_image_of_mem _ x.property)⟩
  have inj : Function.Injective F := by
    intro i j y
    apply Subtype.ext
    apply Function.Embedding.ext
    intro x
    apply Fin.ext
    have e := congrArg Subtype.val (congrFun y x)
    change label i.val x.val = label j.val x.val at e
    rwa [labelOn _ x.property,labelOn _ x.property] at e
  have z := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,v.size] at z

def permute (σ : Equiv.Perm (Fin n)) (u : ℕ) :=
  if h : u < n then (σ ⟨u,h⟩).val else u

lemma permInj (σ : Equiv.Perm (Fin n)) : Function.Injective (permute σ) := by
  intro x y e
  unfold permute at e
  split at e <;> split at e
  · exact congrArg Fin.val (σ.injective (Fin.ext e))
  all_goals omega

def act (σ : Equiv.Perm (Fin n)) (i : Copy X n) : Copy X n :=
  i.trans σ.toEmbedding

lemma actInj (σ : Equiv.Perm (Fin n)) : Function.Injective (act (X:=X) σ) := by
  intro i j e
  exact Function.Embedding.ext (fun x => σ.injective (congrArg (fun z : Copy X n => z x) e))

lemma labelAct (σ : Equiv.Perm (Fin n)) (i : Copy X n) :
    label (act σ i) = permute σ ∘ label i := by
  funext x
  by_cases h : x ∈ X
  · simp [label,permute,h,act]
  simp [label,h,permute]

end
end BES.Greedy
end

-- EvenBES/CopyAction.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}
variable {i z : Copy X n} {C S : Finset (Copy X n)}

lemma sendCopy (i z : Copy X n) : ∃ σ : Equiv.Perm (Fin n), act σ i = z := by
  obtain ⟨σ,e⟩ := Equiv.Perm.exists_extending_pair i z i.injective z.injective
  exact ⟨σ,Function.Embedding.ext e⟩

lemma sendPair (u : U ∈ (range n).powersetCard 2) (w : W ∈ (range n).powersetCard 2) :
    ∃ σ : Equiv.Perm (Fin n), U.image (permute σ) = W := by
  obtain ⟨a,c⟩ := mem_powersetCard.mp u
  obtain ⟨b,d⟩ := mem_powersetCard.mp w
  let e := U.equivOfCardEq (c.trans d.symm)
  let f := fun x : U => (⟨x.val,mem_range.mp (a x.property)⟩ : Fin n)
  let g := fun x : U => (⟨(e x).val,mem_range.mp (b (e x).property)⟩ : Fin n)
  have fi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have gi : Function.Injective g := fun _ _ h => e.injective (Subtype.ext (congrArg Fin.val h))
  obtain ⟨σ,t⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  refine ⟨σ,eq_of_subset_of_card_le (image_subset_iff.mpr ?_)
    (by rw [card_image_of_injective _ (permInj σ),c,d])⟩
  intro x h
  rw [permute,dif_pos (mem_range.mp (a h))]
  change (σ (f ⟨x,h⟩)).val ∈ W
  rw [t]
  exact (e _).property

lemma Mold.degreeLe (v : Mold X P r) (k : ℕ)
    (u : U ∈ (range n).powersetCard 2) (w : W ∈ (range n).powersetCard 2) :
    ((v.board k n).atPair U).card ≤ ((v.board k n).atPair W).card := by
  obtain ⟨σ,rfl⟩ := sendPair u w
  apply card_le_card_of_injOn (act σ) _ (actInj σ).injOn
  intro i m
  obtain ⟨p,s,rfl⟩ := mem_image.mp (atPairMem.mp m)
  exact atPairMem.mpr (mem_image.mpr ⟨p,s,by rw [image_image,labelAct]⟩)

lemma Mold.moveV (v : Mold X P r) (k : ℕ) (C : Finset (Copy X n)) (σ : Equiv.Perm (Fin n)) :
    ((v.board k n).v (C.image (act σ))).card = ((v.board k n).v C).card := by
  have e : (v.board k n).v (C.image (act σ)) =
      ((v.board k n).v C).image (permute σ) := by
    ext x
    simp only [Board.v,Mold.board,mem_biUnion,mem_image]
    constructor
    · rintro ⟨_,⟨i,a,rfl⟩,z,b,t⟩
      rw [labelAct] at t
      exact ⟨_,⟨i,a,z,b,rfl⟩,t⟩
    rintro ⟨_,⟨i,a,z,b,rfl⟩,t⟩
    exact ⟨_,⟨i,a,rfl⟩,z,b,by rw [labelAct];exact t⟩
  rw [e,card_image_of_injective _ (permInj σ)]

lemma Mold.moveCrit (v : Mold X P r) (σ : Equiv.Perm (Fin n)) (a : (v.board k n).Crit C) :
    (v.board k n).Crit (C.image (act σ)) := by
  have s := card_image_of_injective C (actInj σ)
  refine ⟨by rw [s];exact a.low,by rw [s];exact a.high,by rw [s,v.moveV];exact a.eq,?_⟩
  intro S h two
  have lt := card_lt_card h
  obtain ⟨A,u,rfl⟩ := subset_image_iff.mp h.1
  rw [s,card_image_of_injective _ (actInj σ)] at lt
  rw [card_image_of_injective _ (actInj σ)] at two ⊢
  rw [v.moveV]
  exact a.proper A ⟨u,fun y => lt.not_ge (card_le_card y)⟩ two

lemma Mold.linksLe (v : Mold X P r) (k q : ℕ) (i z : Copy X n) :
    ((v.board k n).atCrit i q).card ≤ ((v.board k n).atCrit z q).card := by
  obtain ⟨σ,rfl⟩ := sendCopy i z
  apply card_le_card_of_injOn (Finset.image (act σ)) _ (image_injective (actInj σ)).injOn
  intro C m
  obtain ⟨a,t,c⟩ := atCritMem.mp m
  exact atCritMem.mpr ⟨v.moveCrit σ a,mem_image_of_mem _ t,
    (card_image_of_injective _ (actInj σ)).trans c⟩

end
end BES.Greedy
end

-- EvenBES/GreedyLaw.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}

structure Law (α : Type) where
  E : (α → ℝ) → ℝ
  mono : ∀ {u v}, (∀ s, u s ≤ v s) → E u ≤ E v
  add : ∀ u v, E (fun s => u s + v s) = E u + E v
  mul : ∀ c u, E (fun s => c * u s) = c * E u
  const : ∀ c, E (fun _ => c) = c

variable {α γ : Type} {μ : Law α} {a₁ a₂ : α → Prop}

def flag (P : Prop) : ℝ := if P then 1 else 0
@[simp] lemma onFlag {P : Prop} (h : P) : flag P = 1 := if_pos h
@[simp] lemma offFlag {P : Prop} (h : ¬ P) : flag P = 0 := if_neg h
lemma flagNonneg (P : Prop) : 0 ≤ flag P := by unfold flag;split <;> norm_num
lemma flagMono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases m : P
  · rw [onFlag m,onFlag (h m)]
  rw [offFlag m]
  exact flagNonneg _

def Law.atPoint (a : α) : Law α where
  E f := f a
  mono h := h _
  add _ _ := rfl
  mul _ _ := rfl
  const _ := rfl

def Law.prob (μ : Law α) (p : α → Prop) := μ.E (fun s => flag (p s))
lemma Law.nonneg (μ : Law α) (p : α → Prop) : 0 ≤ μ.prob p := by
  simpa only [Law.prob,μ.const] using μ.mono (u:=fun _ => 0) (v:=fun s => flag (p s)) (fun _ => flagNonneg _)
lemma Law.le (μ : Law α) (h : ∀ s, a₁ s → a₂ s) : μ.prob a₁ ≤ μ.prob a₂ :=
  μ.mono fun s => flagMono (h s)
lemma Law.zero (μ : Law α) (h : ∀ s, ¬a₁ s) : μ.prob a₁ = 0 := by
  unfold Law.prob
  simp_rw [offFlag (h _)]
  exact μ.const 0

lemma Law.sum (μ : Law α) (S : Finset γ) (f : γ → α → ℝ) :
    μ.E (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, μ.E (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [μ.const]
  | @insert i T h ih =>
    simp only [sum_insert h,μ.add,ih]

lemma Law.sub (μ : Law α) (u v : α → ℝ) :
    μ.E (fun s => u s - v s) = μ.E u - μ.E v := by
  have y := μ.add u (fun s => (-1)*v s)
  rw [μ.mul] at y
  simpa only [neg_one_mul,sub_eq_add_neg] using y

lemma Law.cover (μ : Law α) (S : Finset γ) (f : γ → α → Prop)
    (h : ∀ s, a₁ s → ∃ i ∈ S, f i s) :
    μ.prob a₁ ≤ ∑ i ∈ S, μ.prob (f i) := by
  unfold Law.prob
  rw [← μ.sum S (fun i s => flag (f i s))]
  apply μ.mono
  intro s
  by_cases z : a₁ s
  · obtain ⟨i,t,u⟩ := h s z
    exact (flagMono (fun _ => u)).trans
      (single_le_sum (f:=fun i => flag (f i s)) (fun _ _ => flagNonneg _) t)
  rw [offFlag z]
  exact sum_nonneg (fun _ _ => flagNonneg _)

lemma Law.gap (μ : Law α) (s : α → Prop) (h : ∀ t, a₁ t → a₂ t ∨ s t) :
    μ.prob a₁ ≤ μ.prob a₂ + μ.prob s := by
  unfold Law.prob
  rw [← μ.add]
  apply μ.mono
  intro t
  by_cases z : a₁ t
  · rcases h t z with g|g
    · exact (flagMono (fun _ => g)).trans (le_add_of_nonneg_right (flagNonneg _))
    exact (flagMono (fun _ => g)).trans (le_add_of_nonneg_left (flagNonneg _))
  rw [offFlag z]
  exact add_nonneg (flagNonneg _) (flagNonneg _)

def Law.step (μ : Law α) (f : ι → α → α) (w : ℝ) (h : 0 ≤ w)
    (l : (Fintype.card ι:ℝ)*w ≤ 1) : Law α where
  E u := w*(∑ i, μ.E (fun s => u (f i s))) + (1-Fintype.card ι*w)*μ.E u
  mono {u v} z := add_le_add (mul_le_mul_of_nonneg_left
    (sum_le_sum fun _ _ => μ.mono (fun _ => z _)) h)
    (mul_le_mul_of_nonneg_left (μ.mono z) (sub_nonneg.mpr l))
  add u v := by simp only [μ.add,sum_add_distrib]; ring
  mul c u := by simp only [μ.mul,← mul_sum]; ring
  const c := by simp [μ.const];ring

omit [DecidableEq ι] in
lemma Law.next (μ : Law α) (f : ι → α → α) (w : ℝ) (h : 0 ≤ w)
    (l : (Fintype.card ι:ℝ)*w ≤ 1) (p : α → Prop)
    (enter leave : ι → α → Prop)
    (key : ∀ i s, flag (p (f i s)) - flag (p s) = flag (enter i s) - flag (leave i s)) :
    (μ.step f w h l).prob p = μ.prob p + w *
      ((∑ i, μ.prob (enter i)) - ∑ i, μ.prob (leave i)) := by
  have e : ∀ i, μ.prob (fun s => p (f i s)) - μ.prob p =
      μ.prob (enter i) - μ.prob (leave i) := by
    intro i
    unfold Law.prob
    rw [← μ.sub,← μ.sub]
    exact congrArg μ.E (funext (key i))
  have t := sum_congr (s₁:=univ) rfl (fun i _ => e i)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib] at t
  rw [← t]
  change w * (∑ i, μ.prob (fun s => p (f i s))) + (1-Fintype.card ι*w)*μ.prob p = _
  ring

end
end BES.Greedy
end

-- EvenBES/GreedyStep.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

def base (n r : ℕ) : ℝ := (n:ℝ)^r
def dt (n : ℕ) : ℝ := 1/(n:ℝ)^2

lemma basePos (u : 1 ≤ n) (r : ℕ) : 0 < base n r := by
  have : 0 < (n:ℝ) := by exact_mod_cast u
  unfold base;positivity
lemma dtPos (u : 1 ≤ n) : 0 < dt n := by
  have : 0 < (n:ℝ) := by exact_mod_cast u
  unfold dt;positivity
lemma dtLe (u : 1 ≤ n) : dt n ≤ 1 := by
  have : 1 ≤ (n:ℝ) := by exact_mod_cast u
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀ this) |>.trans (by norm_num)

def Board.put (H : Board ι r k j) (f : ι) (M : Finset ι) :=
  if H.Free M f then insert f M else M

lemma Board.Regular.mass (w : H.Regular n g h) :
    (Fintype.card ι:ℝ) * (dt n / base n r) ≤ 1 := by
  have z : (Fintype.card ι:ℝ) ≤ (n:ℝ)^(r+2) := by exact_mod_cast w.candidates
  have u := basePos w.pos r
  have e : 0 < (n:ℝ) := by exact_mod_cast w.pos
  apply (mul_le_mul_of_nonneg_right z (div_nonneg (dtPos w.pos).le u.le)).trans
  unfold dt base
  rw [pow_add]
  exact le_of_eq (by field_simp)

def Board.Regular.tick (w : H.Regular n g h) (μ : Law (Finset ι)) :=
  μ.step H.put (dt n / base n r) (div_nonneg (dtPos w.pos).le (basePos w.pos r).le) w.mass

def Board.Regular.walk (w : H.Regular n g h) : ℕ → Law (Finset ι)
  | 0 => Law.atPoint ∅
  | t+1 => w.tick (w.walk t)

lemma Board.Regular.support (w : H.Regular n g h) (u : Finset ι → ℝ) {c : ℝ}
    (h : ∀ M, H.Indep M → u M ≤ c) (t : ℕ) : (w.walk t).E u ≤ c := by
  induction t generalizing u with
  | zero => exact h ∅ (by simp [Board.Indep])
  | succ t ih =>
    let p := dt n / base n r
    have hp : 0 ≤ p := div_nonneg (dtPos w.pos).le (basePos w.pos r).le
    have g : ∀ i ∈ (univ : Finset ι), (w.walk t).E (fun M => u (H.put i M)) ≤ c := by
      intro i _
      apply ih
      intro M v
      apply h
      unfold Board.put
      split
      · exact v.add (by assumption)
      exact v
    have a := sum_le_sum g
    rw [sum_const,card_univ,nsmul_eq_mul] at a
    have y := mul_le_mul_of_nonneg_left a hp
    have z := mul_le_mul_of_nonneg_left (ih u h) (sub_nonneg.mpr w.mass)
    change p * (∑ i, (w.walk t).E (fun M => u (H.put i M))) +
      (1-(Fintype.card ι:ℝ)*p)*(w.walk t).E u ≤ c
    refine (add_le_add y z).trans ?_
    unfold p
    exact le_of_eq (by ring)

def Board.kill (H : Board ι r k j) (X : Finset ι) (f : ι) (M : Finset ι) :=
  ¬ ∀ i ∈ X, H.Free (insert f M) i

def Board.enter (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :=
  f ∈ Y ∧ H.Ready (insert f X) (Y.erase f) M ∧ ¬ H.kill X f M

def Board.leave (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :=
  H.Ready (insert f X) Y M ∧ H.kill X f M

lemma Board.changed (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :
    flag (H.Ready X Y (H.put f M)) - flag (H.Ready X Y M) =
    flag (H.enter X Y f M) - flag (H.leave X Y f M) := by
  have d : (∀ i ∈ X, H.Free (insert f M) i) → (∀ i ∈ X, H.Free M i) :=
    fun h i u => (h i u).down (subset_insert _ _)
  by_cases v : H.Free M f
  · have z := v.out
    have q : Y ⊆ insert f M ↔ Y.erase f ⊆ M := by
      constructor
      · exact fun h _ m => (mem_insert.mp (h (mem_of_mem_erase m))).resolve_left (mem_erase.mp m).1
      intro h i m
      by_cases a : i = f
      · exact mem_insert.mpr (.inl a)
      exact mem_insert_of_mem (h (mem_erase.mpr ⟨a,m⟩))
    have u : Y ⊆ M ↔ f ∉ Y ∧ Y.erase f ⊆ M := by
      refine ⟨fun g => ⟨fun w => z (g w),(erase_subset _ _).trans g⟩,fun ⟨l,a⟩ => ?_⟩
      rwa [erase_eq_of_notMem l] at a
    rw [Board.put,if_pos v]
    simp only [Board.enter,Board.leave,Board.Ready,Board.kill,forall_mem_insert,v,true_and,
      not_not,q,u,flag]
    split_ifs <;> first | ring1 | tauto
  rw [Board.put,if_neg v,sub_self]
  have a : ¬ H.enter X Y f M := fun e => v (e.2.1.2 _ (mem_insert_self _ _))
  have b : ¬ H.leave X Y f M := fun e => v (e.1.2 _ (mem_insert_self _ _))
  rw [offFlag a,offFlag b,sub_self]

def mom (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :=
  (base n r)^Y.card * μ.prob (H.Ready X Y)

def loss (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (f : ι) :=
  (base n r)^Y.card * μ.prob (H.leave X Y f)

omit [Fintype ι] in
lemma lossNN (n : ℕ) (μ : Law (Finset ι)) (H : Board ι r k j) (X Y : Finset ι) (f : ι) :
    0 ≤ loss H n μ X Y f :=
  mul_nonneg (pow_nonneg (by unfold base; positivity) _) (μ.nonneg _)

end
end BES.Greedy
end

-- EvenBES/GreedyFlow.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

def gain (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :=
  ∑ f ∈ Y, (mom H n μ (insert f X) (Y.erase f) - loss H n μ X (Y.erase f) f)

def drain (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :=
  (∑ f, loss H n μ X Y f) / base n r

omit [Fintype ι] in
lemma enterProb (m : f ∈ Y) :
    μ.prob (H.enter X Y f) =
    μ.prob (H.Ready (insert f X) (Y.erase f)) - μ.prob (H.leave X (Y.erase f) f) := by
  unfold Law.prob
  rw [← μ.sub]
  apply congrArg μ.E
  ext S
  unfold Board.enter Board.leave flag
  split_ifs <;> first | ring1 | tauto

lemma Board.Regular.flow (w : H.Regular n g h) (μ : Law (Finset ι)) (X Y : Finset ι) :
    mom H n (w.tick μ) X Y = mom H n μ X Y + dt n * (gain H n μ X Y - drain H n μ X Y) := by
  have a : (∑ f, μ.prob (H.enter X Y f)) = ∑ f ∈ Y, μ.prob (H.enter X Y f) := by
    symm
    exact sum_subset (subset_univ _) (fun i _ z => μ.zero (fun _ v => z v.1))
  have pos := basePos w.pos r
  have z : gain H n μ X Y = (base n r)^Y.card / base n r * (∑ f ∈ Y, μ.prob (H.enter X Y f)) := by
    rw [gain,mul_sum]
    apply sum_congr rfl
    intro f m
    rw [mom,loss,enterProb m,← mul_sub,← card_erase_add_one m,pow_succ,mul_div_cancel_right₀ _ pos.ne']
  have d : drain H n μ X Y = (base n r)^Y.card * (∑ f, μ.prob (H.leave X Y f)) / base n r := by
    simp only [drain,loss,mul_sum]
  rw [mom,Board.Regular.tick,μ.next _ _ _ _ _ _ _ (H.changed X Y),a,z,d,mom]
  ring

omit [Fintype ι] in
lemma momNN (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :
    0 ≤ mom H n μ X Y :=
  mul_nonneg (pow_nonneg (by unfold base; positivity) _) (μ.nonneg _)

omit [Fintype ι] in
lemma momLe (s : A ⊆ X) (Y : Finset ι) (μ : Law (Finset ι)) (H : Board ι r k j) (n : ℕ) :
    mom H n μ X Y ≤ mom H n μ A Y := by
  exact mul_le_mul_of_nonneg_left (μ.le fun _ t => ⟨t.1,fun _ u => t.2 _ (s u)⟩)
    (by unfold base; positivity)

lemma drainNN (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :
    0 ≤ drain H n μ X Y :=
  div_nonneg (sum_nonneg (fun _ _ => lossNN _ _ _ _ _ _)) (by unfold base; positivity)

lemma powGrow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m : ℕ) :
    x^m + y * (m * x^(m-1)) ≤ (x+y)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have u := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [pow_succ, Nat.add_sub_cancel,Nat.cast_succ]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel] at u
      have h : 0 ≤ y^2*((↑(m+1 : ℕ):ℝ)*x^m) := by positivity
      rw [pow_succ] at u ⊢
      rw [pow_succ (x+y) (m+1)]
      apply le_trans _ u
      linarith only [h]

def Cap (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (T : ℝ) : Prop :=
  ∀ Y, mom H n μ ∅ Y ≤ T^Y.card

lemma Cap.le (b : Cap H n μ T) (X Y : Finset ι) : mom H n μ X Y ≤ T^Y.card :=
  (momLe (empty_subset X) Y μ H n).trans (b Y)

lemma Board.Regular.cap (w : H.Regular n g h) (t : ℕ) : Cap H n (w.walk t) (t*dt n) := by
  have dp := dtPos w.pos
  induction t with
  | zero =>
    intro Y
    by_cases e : Y = ∅
    · subst Y
      simp [mom,Law.prob,walk,Law.atPoint,flag,Board.Ready]
    have a : ¬ H.Ready ∅ Y ∅ := fun m => e (subset_empty.mp m.1)
    simp only [mom,Law.prob,walk,Law.atPoint,offFlag a,mul_zero]
    positivity
  | succ t ih =>
    intro Y
    rw [walk,w.flow,Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (powGrow (by positivity) dp.le Y.card)
    apply add_le_add (ih Y)
    apply mul_le_mul_of_nonneg_left _ dp.le
    apply (sub_le_self _ (drainNN _ _ _ _ _)).trans
    have v : ∀ f ∈ Y, mom H n (w.walk t) (insert f ∅) (Y.erase f) -
        loss H n (w.walk t) ∅ (Y.erase f) f ≤ (t*dt n)^(Y.card-1) := by
      intro f m
      apply (sub_le_self _ (lossNN _ _ _ _ _ _)).trans
      rw [← card_erase_of_mem m]
      exact ih.le _ _
    have e := sum_le_sum v
    rwa [sum_const,nsmul_eq_mul] at e

lemma Board.Regular.bound (w : H.Regular n g h) (l : (t:ℝ)*dt n ≤ T) : Cap H n (w.walk t) T :=
  fun Y => (w.cap t Y).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (dtPos w.pos).le) l _)

end
end BES.Greedy
end

-- EvenBES/GreedyRare.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

variable {Z : ℝ} {D₀ : Finset (Finset ι)}

def rareK (r k l : ℕ) : ℝ := ((k+1:ℕ):ℝ) * (box r (l+r*k):ℝ)
lemma rareKnn (r k l : ℕ) : 0 ≤ rareK r k l := by unfold rareK;positivity

lemma Board.Regular.rareLayer (w : H.Regular n g h) (hw : W.card ≤ l) (hm : m ≤ k)
    (u : ∀ C ∈ D₀, (H.v C \ W).card < r*m) :
    (D₀.card:ℝ)*n ≤ (base n r)^m*(box r (l+r*k):ℝ) := by
  have y := Nat.mul_le_mul_left r hm
  have a : D₀.card*n ≤ n^(r*m)*box r (l+r*k) := by
    by_cases s : r*m = 0
    · have z : D₀ = ∅ := eq_empty_of_forall_notMem (fun C c => by have := u C c;omega)
      simp [z]
    have q := w.large
    have b := w.count (W:=W) (l:=l+r*k) (a:=r*m-1) (D₀:=D₀)
      (by omega) (by omega) (fun C c => by have := u C c;omega)
    apply (Nat.mul_le_mul_right n b).trans
    rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel (by omega)]
  unfold base
  rw [← pow_mul]
  exact_mod_cast a

lemma Board.Regular.rare (w : H.Regular n g h)
    (hw : W.card ≤ l) (p : 0 ≤ Z) (m : Finset ι → ℕ) (F : Finset ι → ℝ)
    (u : ∀ C ∈ D₀, m C ≤ k ∧ (H.v C \ W).card < r*m C ∧
      F C * (base n r)^(m C) ≤ Z) :
    (∑ C ∈ D₀, F C) ≤ rareK r k l * Z/n := by
  have b : ∀ C ∈ D₀, m C ∈ range (k+1) :=
    fun C c => mem_range.mpr (Nat.lt_succ_of_le (u C c).1)
  rw [← sum_fiberwise_of_maps_to b F]
  have np : 0 < (n:ℝ) := by exact_mod_cast w.pos
  have d := basePos w.pos r
  have each : ∀ i ∈ range (k+1), (∑ C ∈ D₀ with m C = i, F C) ≤ (box r (l+r*k):ℝ)*Z/n := by
    intro i a
    have s := w.rareLayer (D₀:=D₀.filter fun C => m C = i) hw (Nat.le_of_lt_succ (mem_range.mp a))
      (fun C t => by
        obtain ⟨y,e⟩ := mem_filter.mp t
        rw [← e]
        exact (u C y).2.1)
    have z : ∀ C ∈ D₀.filter (fun C => m C = i), F C ≤ Z / (base n r)^i := by
      intro C c
      obtain ⟨v,e⟩ := mem_filter.mp c
      rw [le_div_iff₀ (by positivity),← e]
      exact (u C v).2.2
    have j' := sum_le_sum z
    rw [sum_const,nsmul_eq_mul] at j'
    apply j'.trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) np]
    linarith only [mul_le_mul_of_nonneg_right s p]
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul,card_range,rareK]
  exact le_of_eq (by ring)

lemma Board.Regular.singleRare (w : H.Regular n g h)
    (hw : W.card ≤ l) (u : ∀ f ∈ S, (H.pt f \ W).card < r) :
    (S.card:ℝ)*n ≤ base n r*(box r (l+r):ℝ) := by
  have p := H.rp
  have v := w.kk
  have q := w.large
  have h' := Nat.mul_le_mul_left r (show 1 ≤ k by omega)
  rw [mul_one] at h'
  have y := w.countOne (a:=r-1) (l:=l+r) (S:=S) (W:=W)
    (by omega) (by omega) (fun i t => by have := u i t;omega)
  have z := Nat.mul_le_mul_right n y
  rw [mul_right_comm,← pow_succ,Nat.sub_add_cancel p] at z
  unfold base
  exact_mod_cast z

omit [Fintype ι] in
lemma Cap.events (cap : Cap H n μ T) (w : 1 ≤ n) (v : 1 ≤ T)
    {P : Finset ι → Prop} (s : ∀ M, P M → Y ⊆ M ∧ B ⊆ M)
    (l : Y.card + (B \ Y).card ≤ a) :
    ((base n r)^Y.card * μ.prob P) * (base n r)^(B \ Y).card ≤ T^a := by
  have d := basePos w r
  have c : (B ∪ Y).card = Y.card+(B \ Y).card := by
    have := card_sdiff_add_card_inter B Y
    have := card_union_add_card_inter B Y
    omega
  have y : μ.prob P ≤ μ.prob (H.Ready ∅ (B ∪ Y)) := by
    apply μ.le
    intro M h
    obtain ⟨u,z⟩ := s M h
    exact ⟨union_subset z u,by simp⟩
  apply le_trans _ ((cap (B ∪ Y)).trans (pow_le_pow_right₀ v (c.le.trans l)))
  rw [mom,c,pow_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_left y (by positivity)

end
end BES.Greedy
end

-- EvenBES/GreedyHit.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

inductive Tag (ι : Type)
  | pair (p : Finset ℕ)
  | link (i : ι) (C : Finset ι)

def Board.offers (H : Board ι r k j) (X : Finset ι) (f : ι) (M : Finset ι) : Tag ι → Prop
  | .pair p => p ∈ H.paid X ∧ p ∈ H.pay f
  | .link i C => i ∈ X ∧ H.Crit C ∧ i ∈ C ∧ f ∈ C.erase i ∧ rest C i f ⊆ M

def Board.bill (H : Board ι r k j) (X : Finset ι) (f : ι) (M : Finset ι) : Tag ι :=
  if h : ∃ z, H.offers X f M z then h.choose else .pair ∅

lemma Board.chosen {z : Tag ι} (a : H.offers X f M z)
    (u : ∀ y, H.offers X f M y → y = z) : H.bill X f M = z := by
  have h : ∃ z, H.offers X f M z := ⟨_,a⟩
  rw [Board.bill,dif_pos h]
  exact u _ h.choose_spec

omit [Fintype ι] in
lemma Board.killOf {z : Tag ι} (o : H.offers X f M z) : H.kill X f M := by
  intro a
  cases z with
  | pair p =>
    obtain ⟨b,c⟩ := o
    obtain ⟨i,m,u⟩ := mem_biUnion.mp b
    exact disjoint_left.mp (a _ m).1 u (paidMem (mem_insert_self _ _) c)
  | link i C =>
    obtain ⟨m,h,v,w,u⟩ := o
    apply (a _ m).2 C h v
    rw [← insert_erase w]
    exact insert_subset_insert _ u

omit [Fintype ι] in
lemma Board.witness (a : H.Ready (insert f X) Y M) (e : H.kill X f M) :
    ∃ z, H.offers X f M z := by
  by_contra no
  apply e
  intro i m
  have z := a.2 i (mem_insert_of_mem m)
  refine ⟨?_,?_⟩
  · rw [paidIns]
    exact disjoint_union_right.mpr ⟨disjoint_left.mpr
      (fun p b c => no ⟨.pair p,paidMem m b,c⟩),z.1⟩
  intro C h v u
  by_cases g : f ∈ C.erase i
  · apply no
    refine ⟨.link i C,m,h,v,g,?_⟩
    intro j y
    exact (mem_insert.mp (u (mem_of_mem_erase y))).resolve_left (mem_erase.mp y).1
  exact z.2 C h v (fun j y => (mem_insert.mp (u y)).resolve_left (fun q => g (q ▸ y)))

lemma Board.invoiced (a : H.leave X Y f M) : H.offers X f M (H.bill X f M) := by
  have h := H.witness a.1 a.2
  rw [Board.bill,dif_pos h]
  exact h.choose_spec

def Board.ticket (H : Board ι r k j) (X Y : Finset ι) (f : ι) (z : Tag ι) (M : Finset ι) :=
  H.leave X Y f M ∧ H.bill X f M = z

def fee (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (f : ι) (z : Tag ι) :=
  (base n r)^Y.card * μ.prob (H.ticket X Y f z)

omit [Fintype ι] in
lemma feeNN (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι))
    (X Y : Finset ι) (f : ι) (z : Tag ι) : 0 ≤ fee H n μ X Y f z :=
  mul_nonneg (pow_nonneg (by unfold base; positivity) _) (μ.nonneg _)

lemma offered {z : Tag ι} (h : H.ticket X Y f z M) : H.offers X f M z := by
  rw [← h.2]
  exact H.invoiced h.1

lemma feeZero {z : Tag ι} (l : ∀ M, ¬ H.offers X f M z) (Y : Finset ι) (n : ℕ) (μ : Law (Finset ι)) :
    fee H n μ X Y f z = 0 := by
  rw [fee,μ.zero (fun M v => l M (offered v)),mul_zero]

end
end BES.Greedy
end

-- EvenBES/GreedyBills.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

def rows (k : ℕ) := Icc 3 k
@[simp] lemma inRows : q ∈ rows k ↔ 3 ≤ q ∧ q ≤ k := mem_Icc

lemma account (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :
    flag (H.leave X Y f M) =
      (∑ p ∈ H.paid X, flag (H.ticket X Y f (.pair p) M)) +
      ∑ x ∈ X, ∑ q ∈ rows k, ∑ C ∈ H.atCrit x q, flag (H.ticket X Y f (.link x C) M) := by
  by_cases l : H.leave X Y f M
  · have u := H.invoiced l
    cases e : H.bill X f M with
    | pair p =>
      rw [e] at u
      obtain ⟨a,b⟩ := u
      simp [Board.ticket,l,e,flag,a]
    | link i C =>
      rw [e] at u
      obtain ⟨m,c,v,t,_⟩ := u
      have r : C.card ∈ rows k := inRows.mpr ⟨c.low,c.high⟩
      have g : C ∈ H.atCrit i C.card := atCritMem.mpr ⟨c,v,rfl⟩
      rw [sum_eq_zero (s:=H.paid X) (fun p _ => offFlag (by
            intro a; have := e.symm.trans a.2; contradiction)),zero_add,
          sum_eq_single_of_mem i m, sum_eq_single_of_mem C.card r, sum_eq_single_of_mem C g]
      · rw [onFlag l,onFlag (show H.ticket X Y f (.link i C) M from ⟨l,e⟩)]
      · intro D _ ne
        apply offFlag
        intro h
        exact ne (Tag.link.inj (h.2.symm.trans e)).2
      · intro b _ nb
        apply sum_eq_zero
        intro D m'
        apply offFlag
        intro h
        have y := (Tag.link.inj (h.2.symm.trans e)).2
        subst D
        exact nb (atCritMem.mp m').2.2.symm
      intro a _ na
      apply sum_eq_zero
      intro q _
      apply sum_eq_zero
      intro D _
      apply offFlag
      intro h
      exact na (Tag.link.inj (h.2.symm.trans e)).1
  simp [Board.ticket,l,flag]

lemma feesAt (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (f : ι) :
    loss H n μ X Y f =
      (∑ p ∈ H.paid X, fee H n μ X Y f (.pair p)) +
      ∑ x ∈ X, ∑ q ∈ rows k, ∑ C ∈ H.atCrit x q, fee H n μ X Y f (.link x C) := by
  unfold loss fee Law.prob
  simp_rw [account H X Y f]
  rw [μ.add,mul_add]
  congr 1
  · rw [μ.sum _ (fun p M => flag (H.ticket X Y f (.pair p) M)),mul_sum]
  rw [μ.sum _ (fun x M => ∑ q ∈ rows k, ∑ C ∈ H.atCrit x q, flag (H.ticket X Y f (.link x C) M)),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [μ.sum _ (fun q M => ∑ C ∈ H.atCrit i q, flag (H.ticket X Y f (.link i C) M)),mul_sum]
  apply sum_congr rfl
  intro q _
  rw [μ.sum _ (fun C M => flag (H.ticket X Y f (.link i C) M)),mul_sum]

def pairRow (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (p : Finset ℕ) :=
  (∑ f ∈ H.atPair p, fee H n μ X Y f (.pair p)) / base n r
def linkRow (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) (x : ι) (q : ℕ) :=
  (∑ C ∈ H.atCrit x q, ∑ f ∈ C.erase x, fee H n μ X Y f (.link x C)) / base n r

lemma sumQuot {α : Type} (S : Finset α) (f : α → ℝ) (a : ℝ) :
    (∑ i ∈ S, f i)/a = ∑ i ∈ S, f i/a := by
  simp only [div_eq_mul_inv,sum_mul]

lemma bills (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (X Y : Finset ι) :
    drain H n μ X Y = (∑ p ∈ H.paid X, pairRow H n μ X Y p) +
      ∑ x ∈ X, ∑ q ∈ rows k, linkRow H n μ X Y x q := by
  unfold drain pairRow linkRow
  simp_rw [feesAt]
  rw [sum_add_distrib,add_div]
  congr 1
  · rw [sum_comm,← sumQuot]
    congr 1
    apply sum_congr rfl
    intro p _
    symm
    apply sum_subset (subset_univ _)
    intro f _ nf
    apply feeZero
    intro M u
    exact nf (atPairMem.mpr u.2)
  rw [sum_comm,sumQuot]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,sumQuot]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro C _
  symm
  apply sum_subset (subset_univ _)
  intro i _ ni
  apply feeZero
  intro M u
  exact ni u.2.2.2.1

end
end BES.Greedy
end

-- EvenBES/GreedySpill.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

def Board.between (H : Board ι r k j) (x f : ι) (Y : Finset ι) :=
  (univ : Finset ι).powerset.filter (fun C =>
    H.Crit C ∧ x ∈ C ∧ f ∈ C.erase x ∧ ¬ rest C x f ⊆ Y)

@[simp] lemma betweenMem : C ∈ H.between x f Y ↔
    H.Crit C ∧ x ∈ C ∧ f ∈ C.erase x ∧ ¬ rest C x f ⊆ Y := by
  simp [Board.between]

def Board.extra (H : Board ι r k j) (X Y : Finset ι) (f : ι) (M : Finset ι) :=
  Y ⊆ M ∧ ∃ x ∈ X, ∃ C ∈ H.between x f Y, rest C x f ⊆ M

omit [Fintype ι] in
lemma clip (c : H.Crit C) (u : x ∈ C) (v : f ∈ C.erase x) (a : ¬ rest C x f ⊆ Y) :
    (H.v C \ H.v (insert f (insert x Y))).card < r*(rest C x f \ Y).card := by
  let A := insert f (insert x Y)
  have t : C \ (C ∩ A) = rest C x f \ Y := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_rest,A,mem_insert]
    tauto
  have w : C ∩ A ⊂ C := by
    refine ⟨inter_subset_left,fun h => a ?_⟩
    intro i m
    obtain ⟨y,z,q⟩ := mem_rest.mp m
    exact (mem_insert.mp ((mem_insert.mp (mem_inter.mp (h q)).2).resolve_left y)).resolve_left z
  have s : ({f,x} : Finset ι) ⊆ C ∩ A := subset_inter
    (insert_subset (mem_of_mem_erase v) (singleton_subset_iff.mpr u))
    (insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _))))
  have z := c.grow w ((card_pair (mem_erase.mp v).1).ge.trans (card_le_card s))
  rw [t] at z
  exact lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (vMono inter_subset_right))) z

def spill (r k l : ℕ) (T : ℝ) :=
  (l:ℝ)*rareK r k ((l+2)*(r+2))*T^(l+k)

lemma spillNN (r k l : ℕ) {T : ℝ} (h : 0 ≤ T) : 0 ≤ spill r k l T :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (rareKnn _ _ _)) (pow_nonneg h _)

lemma Board.Regular.extra (w : H.Regular n g h) (cap : Cap H n μ T) (z : 1 ≤ T)
    (a : X.card ≤ l) (b : Y.card ≤ l) (f : ι) :
    (base n r)^Y.card * μ.prob (H.extra X Y f) ≤ spill r k l T/n := by
  have hp : 0 < T := by linarith
  have d := basePos w.pos r
  let P := fun x M => Y ⊆ M ∧ ∃ C ∈ H.between x f Y, rest C x f ⊆ M
  have per : ∀ x ∈ X, (base n r)^Y.card * μ.prob (P x) ≤
      rareK r k ((l+2)*(r+2))*T^(l+k)/n := by
    intro x _
    let Q := fun C M => Y ⊆ M ∧ rest C x f ⊆ M
    have y := μ.cover (a₁:=P x) (H.between x f Y) Q (by
      rintro M ⟨u,C,m,v⟩
      exact ⟨C,m,u,v⟩)
    have l' := mul_le_mul_of_nonneg_left y (show 0 ≤ (base n r)^Y.card by positivity)
    rw [mul_sum] at l'
    apply l'.trans
    have hw : (H.v (insert f (insert x Y))).card ≤ (l+2)*(r+2) := by
      apply (vUpper _ _).trans
      have := card_insert_le x Y
      have := card_insert_le f (insert x Y)
      exact Nat.mul_le_mul_right _ (by omega)
    apply w.rare hw (by positivity) (fun C => (rest C x f \ Y).card)
    intro C m
    obtain ⟨c,u,v,g⟩ := betweenMem.mp m
    have o := (card_le_card (sdiff_subset.trans (restSub (x:=x) (f:=f) (C:=C)) :
      rest C x f \ Y ⊆ C)).trans c.high
    exact ⟨o,clip c u v g,cap.events w.pos z (fun _ h => h) (by omega)⟩
  have y := μ.cover (a₁:=H.extra X Y f) X P (by
    rintro M ⟨u,x,m,v⟩;exact ⟨x,m,u,v⟩)
  have o := mul_le_mul_of_nonneg_left y (show 0 ≤ (base n r)^Y.card by positivity)
  rw [mul_sum] at o
  apply (o.trans (sum_le_sum per)).trans
  rw [sum_const,nsmul_eq_mul,spill]
  apply (mul_le_mul_of_nonneg_right (show (X.card:ℝ) ≤ l by exact_mod_cast a)
    (div_nonneg (mul_nonneg (rareKnn _ _ _) (by positivity)) (Nat.cast_nonneg _))).trans
  exact le_of_eq (by ring)

lemma Board.Regular.moveCost (w : H.Regular n g h) (cap : Cap H n μ T) (z : 1 ≤ T)
    (t : H.Test X Y) (a : X.card ≤ l) (b : Y.card ≤ l) (m : f ∈ Y) :
    loss H n μ X (Y.erase f) f ≤ spill r k l T/n := by
  apply le_trans _ (w.extra cap z a ((card_le_card (show Y.erase f ⊆ Y from erase_subset _ _)).trans b) f)
  unfold loss
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (basePos w.pos r).le _)
  apply μ.le
  intro M y
  obtain ⟨w',o⟩ := H.witness y.1 y.2
  cases w' with
  | pair p =>
    obtain ⟨u,v⟩ := o
    obtain ⟨i,j,a⟩ := mem_biUnion.mp u
    exact (disjoint_left.mp (t.free _ j).1 a (paidMem m v)).elim
  | link i C =>
    obtain ⟨u,c,g,v,d⟩ := o
    refine ⟨y.1.1,i,u,C,betweenMem.mpr ⟨c,g,v,?_⟩,d⟩
    intro q
    apply (t.free _ u).2 C c g
    rw [← insert_erase v]
    exact insert_subset m (q.trans (erase_subset _ _))

end
end BES.Greedy
end

-- EvenBES/GreedyClean.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

structure Board.Unique (H : Board ι r k j) (X Y : Finset ι) (f : ι) (z : Tag ι) (B : Finset ι) :
    Prop where
  separate : Disjoint Y B
  source : ∀ M, H.offers X f M z ↔ B ⊆ M
  alone : ∀ u, H.offers X f (Y ∪ B) u → u = z

omit [Fintype ι] in
lemma paidUnique (h : p ∈ H.paid X) (m : p ∈ H.pay f)
    (e : H.pt f ∩ H.v (X ∪ Y) = p) :
    H.Unique X Y f (.pair p) ∅ := by
  refine ⟨by simp,fun M => ⟨fun _ => empty_subset _,fun _ => ⟨h,m⟩⟩,?_⟩
  rw [union_empty]
  intro u a
  have pc := (pairInfo h).2
  cases u with
  | pair q =>
    obtain ⟨b,c⟩ := a
    obtain ⟨w,g⟩ := pairInfo b
    have sub := subset_inter (mem_powersetCard.mp (H.inside _ c)).1 (w.trans (vMono (subset_union_left (s₂:=Y))))
    rw [e] at sub
    exact congrArg Tag.pair (eq_of_subset_of_card_le sub (by omega))
  | link i C =>
    obtain ⟨b,c,v,t,w⟩ := a
    have sub : C.erase f ⊆ X ∪ Y := by
      intro z y
      obtain ⟨n,g⟩ := mem_erase.mp y
      by_cases d : z = i
      · exact mem_union_left _ (d.symm ▸ b)
      exact mem_union_right _ (w (mem_rest.mpr ⟨n,d,g⟩))
    have le := (c.touch (mem_of_mem_erase t)).trans
      (card_le_card (inter_subset_inter Subset.rfl (vMono sub)))
    rw [e,pc] at le
    omega

omit [Fintype ι] in
lemma linkUnique (t : H.Test X Y) (c : H.Crit C) (m : x ∈ X) (v : x ∈ C)
    (u : f ∈ C.erase x) (h : H.Fresh (X ∪ Y) C x) :
    H.Unique X Y f (.link x C) (rest C x f) := by
  have d := h.sep c v
  refine ⟨(h.stats c v u).2.2.2,fun M => ⟨fun a => a.2.2.2.2,fun a => ⟨m,c,v,u,a⟩⟩,?_⟩
  intro z a
  cases z with
  | pair p =>
    obtain ⟨b,y⟩ := a
    exact (disjoint_left.mp (h.charge c v u) y (paidMono subset_union_left b)).elim
  | link i D =>
    obtain ⟨b,l,g,q,w⟩ := a
    have sub : D ⊆ (X ∪ Y) ∪ C := by
      have eq : insert i (insert f (rest D i f)) = D := by rw [rest,insert_erase q,insert_erase g]
      rw [← eq]
      exact insert_subset (mem_union_left _ (mem_union_left _ b))
        (insert_subset (mem_union_right _ (mem_of_mem_erase u))
          (w.trans (union_subset_union subset_union_right restSub)))
    have y := h.noOther c (mem_union_left _ m) v t.lin l sub u (mem_of_mem_erase q)
    subst D
    have sx : i = x := by
      by_contra e
      exact disjoint_left.mp d (mem_erase.mpr ⟨e,g⟩) (mem_union_left _ b)
    subst i
    rfl

lemma Board.Unique.only {z : Tag ι} (a : H.Unique X Y f z B)
    (m : H.Ready (insert f X) (Y ∪ B) M) (n : ¬ H.extra X (Y ∪ B) f M) :
    H.ticket X Y f z M := by
  have o := (a.source M).mpr (subset_union_right.trans m.1)
  refine ⟨⟨⟨subset_union_left.trans m.1,m.2⟩,Board.killOf o⟩,Board.chosen o ?_⟩
  intro y u
  apply a.alone
  cases y with
  | pair p => exact u
  | link i C =>
    obtain ⟨w,c,g,v,r⟩ := u
    refine ⟨w,c,g,v,?_⟩
    by_contra t
    exact n ⟨m.1,i,w,C,betweenMem.mpr ⟨c,g,v,t⟩,r⟩

lemma Board.Unique.bounds {z : Tag ι} (a : H.Unique X Y f z B)
    (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (lx : X.card ≤ l) (ly : (Y ∪ B).card ≤ l) :
    fee H n μ X Y f z * (base n r)^B.card ≤ mom H n μ (insert f X) (Y ∪ B) ∧
    mom H n μ (insert f X) (Y ∪ B) ≤ fee H n μ X Y f z * (base n r)^B.card + spill r k l T/n := by
  have d := basePos w.pos r
  have e : fee H n μ X Y f z * (base n r)^B.card =
      (base n r)^(Y ∪ B).card * μ.prob (H.ticket X Y f z) := by
    rw [fee,card_union_of_disjoint a.separate,pow_add,mul_right_comm]
  rw [e,mom]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply μ.le
    intro M v
    exact ⟨union_subset v.1.1.1 ((a.source M).mp (offered v)),v.1.1.2⟩
  have u := μ.gap (a₁:=H.Ready (insert f X) (Y ∪ B)) (a₂:=H.ticket X Y f z)
    (H.extra X (Y ∪ B) f) (fun _ m => or_iff_not_imp_right.mpr (a.only m))
  apply (mul_le_mul_of_nonneg_left u (pow_nonneg d.le (Y ∪ B).card)).trans
  rw [mul_add]
  exact add_le_add le_rfl (w.extra cap tp lx ly f)

end
end BES.Greedy
end

-- EvenBES/GreedyDirty.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

def leftCount (C Y : Finset ι) (x : ι) := (C.erase x \ Y).card

omit [Fintype ι] in
lemma Board.Test.left (t : H.Test X Y) (m : x ∈ X) (c : H.Crit C) (v : x ∈ C) :
    1 ≤ leftCount C Y x ∧ leftCount C Y x ≤ C.card-1 := by
  have y : ¬ C.erase x ⊆ Y := (t.free _ m).2 C c v
  have a := card_le_card (show C.erase x \ Y ⊆ C.erase x from sdiff_subset)
  rw [card_erase_of_mem v] at a
  exact ⟨card_pos.mpr (sdiff_nonempty.mpr y),a⟩

omit [Fintype ι] in
lemma dirtyOutside (t : H.Test X Y) (m : x ∈ X) (c : H.Crit C) (v : x ∈ C)
    (z : ¬ H.Fresh (X ∪ Y) C x) :
    (H.v C \ H.v (X ∪ Y)).card < r*leftCount C Y x := by
  by_cases a : Disjoint (C.erase x) Y
  · have s : H.pt x ⊆ H.v (X ∪ Y) := vMem (mem_union_left _ m)
    have sub : H.v C \ H.v (X ∪ Y) ⊆ H.v C \ H.pt x := sdiff_subset_sdiff Subset.rfl s
    have l : H.v C \ H.v (X ∪ Y) ⊂ H.v C \ H.pt x := by
      refine ⟨sub,fun w => z (disjoint_left.mpr ?_)⟩
      exact fun i p q => (mem_sdiff.mp (w p)).2 q
    rw [leftCount,sdiff_eq_self_of_disjoint a,← c.cut v]
    exact card_lt_card l
  obtain ⟨y,u,b⟩ := not_disjoint_iff.mp a
  have l : 2 ≤ (C ∩ insert x Y).card := by
    have s : ({y,x} : Finset ι) ⊆ C ∩ insert x Y := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
      · exact mem_inter.mpr ⟨mem_of_mem_erase u,mem_insert_of_mem b⟩
      exact mem_inter.mpr ⟨v,mem_insert_self _ _⟩
    exact (card_pair (mem_erase.mp u).1).ge.trans (card_le_card s)
  have ss : C ∩ insert x Y ⊂ C := by
    refine ⟨inter_subset_left,fun q => (t.free x m).2 C c v ?_⟩
    intro i a
    exact (mem_insert.mp (mem_inter.mp (q (mem_of_mem_erase a))).2).resolve_left (mem_erase.mp a).1
  have g := c.grow ss l
  have e : C \ (C ∩ insert x Y) = C.erase x \ Y := by
    ext i
    simp only [mem_sdiff,mem_inter,mem_insert,mem_erase];tauto
  rw [e] at g
  have w : C ∩ insert x Y ⊆ X ∪ Y :=
    inter_subset_right.trans (insert_subset (mem_union_left _ m) subset_union_right)
  exact lt_of_le_of_lt (card_le_card (sdiff_subset_sdiff Subset.rfl (vMono w))) g

omit [Fintype ι] in
lemma feeLe (n : ℕ) (μ : Law (Finset ι)) (H : Board ι r k j) (X Y : Finset ι) (f : ι) (z : Tag ι) :
    fee H n μ X Y f z ≤ mom H n μ (insert f X) Y :=
  mul_le_mul_of_nonneg_left (μ.le fun _ m => m.1.1) (by unfold base;positivity)

lemma feeBound (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ly : Y.card ≤ l) (c : H.Crit C) (_v : x ∈ C) (u : f ∈ C.erase x) :
    fee H n μ X Y f (.link x C) * (base n r)^(leftCount C Y x) ≤
    T^(l+k) * base n r := by
  have tp' : 0 < T := by linarith
  have d := basePos w.pos r
  by_cases b : f ∈ Y
  · have z : μ.prob (H.ticket X Y f (.link x C)) = 0 :=
      μ.zero fun _ a => (a.1.1.2 _ (mem_insert_self _ _)).out (a.1.1.1 b)
    rw [fee,z,mul_zero,zero_mul]
    positivity
  have y := cap.events (P:=H.ticket X Y f (.link x C)) (B:=rest C x f) (Y:=Y)
    (a:=l+k) w.pos tp (fun _ m => ⟨m.1.1.1,(offered m).2.2.2.2⟩)
    (Nat.add_le_add ly ((card_le_card (sdiff_subset.trans restSub)).trans c.high))
  have z : leftCount C Y x = (rest C x f \ Y).card + 1 := by
    have e : rest C x f \ Y = (C.erase x \ Y).erase f := by ext; simp;tauto
    rw [e]
    exact (card_erase_add_one (mem_sdiff.mpr ⟨u,b⟩)).symm
  rw [z,pow_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right y d.le

end
end BES.Greedy
end

-- EvenBES/GreedyAim.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}

structure Aim where
  z : ℝ
  w : ℝ
  v : ℝ

structure Aim.Unit (a : Aim) : Prop where
  zp : 0 ≤ a.z
  wp : 0 ≤ a.w
  vp : 0 ≤ a.v
  zl : a.z ≤ 1
  wl : a.w ≤ 1
  vl : a.v ≤ 1

def Aim.val (a : Aim) (x y u : ℕ) := a.z^y*a.w^u*a.v^x

variable {G : Aim} {ε : ℝ}

lemma Aim.Unit.nn (a : G.Unit) (x y u : ℕ) : 0 ≤ G.val x y u := by
  obtain ⟨z,w,v,_⟩ := a
  unfold val; positivity
lemma Aim.Unit.le (a : G.Unit) (x y u : ℕ) : G.val x y u ≤ 1 := by
  apply (mul_le_of_le_one_right (mul_nonneg (pow_nonneg a.zp y) (pow_nonneg a.wp u))
    (pow_le_one₀ a.vp a.vl)).trans
  exact (mul_le_of_le_one_right (pow_nonneg a.zp y) (pow_le_one₀ a.wp a.wl)).trans
    (pow_le_one₀ a.zp a.zl)

def Close (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) (l : ℕ) (ε : ℝ) :=
  ∀ X Y, H.Test X Y → X.card + Y.card ≤ l →
    |mom H n μ X Y - G.val X.card Y.card (H.paid X).card| ≤ ε

lemma Board.Unique.approx {z : Tag ι} (a : H.Unique X Y f z B)
    (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (cl : Close H n μ G l ε) (t : H.Test (insert f X) (Y ∪ B))
    (le : (insert f X).card + (Y ∪ B).card ≤ l) :
    |fee H n μ X Y f z * (base n r)^B.card -
      G.val (insert f X).card (Y ∪ B).card (H.paid (insert f X)).card| ≤
      ε + spill r k l T/n := by
  obtain ⟨u,v⟩ := a.bounds w cap tp
    ((card_le_card (subset_insert _ _)).trans (Nat.le_of_add_right_le le)) (Nat.le_of_add_left_le le)
  have p := div_nonneg (spillNN r k l (by linarith : 0 ≤ T)) (Nat.cast_nonneg (α:=ℝ) n)
  have a' := abs_le.mp (cl _ _ t le)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def rho (n r g : ℕ) : ℝ := g / base n r
def coeff (n r : ℕ) (h : ℕ → ℕ) (q : ℕ) : ℝ := (h q:ℝ)*(q-1:ℕ)/(base n r)^(q-1)
def coeffMax (r k : ℕ) : ℝ := (linkCap r k:ℝ)*k

lemma rhoNN (n r g : ℕ) : 0 ≤ rho n r g := by unfold rho base;positivity
lemma coeffNN (n r : ℕ) (h : ℕ → ℕ) (q : ℕ) : 0 ≤ coeff n r h q := by unfold coeff base;positivity
lemma coeffMaxNN (r k : ℕ) : 0 ≤ coeffMax r k := by unfold coeffMax;positivity

lemma Board.Regular.rhoLe (w : H.Regular n g h) : rho n r g ≤ 2*j := by
  rw [rho,div_le_iff₀ (basePos w.pos r),base]
  exact_mod_cast w.degLim

lemma Board.Regular.coeffLe (w : H.Regular n g h) (u : q ∈ rows k) :
    coeff n r h q ≤ coeffMax r k := by
  obtain ⟨a,b⟩ := inRows.mp u
  have d := basePos w.pos r
  have g' := w.link a b
  rw [coeff,div_le_iff₀ (by positivity),coeffMax,base,← pow_mul,mul_comm (_ * (k:ℝ)),
    ← mul_assoc]
  exact_mod_cast Nat.mul_le_mul g' (show q-1 ≤ k by omega)

lemma sumDiff {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p]
    {a b : α → ℝ} {e : ℝ} (u : 0 ≤ e)
    (z : ∀ i ∈ S, p i → |a i - b i| ≤ e) :
    |(∑ i ∈ S, a i) - ∑ i ∈ S, b i| ≤ S.card*e + ∑ i ∈ S with ¬ p i, |a i - b i| := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_filter_add_sum_filter_not S p]
  apply add_le_add _ le_rfl
  have y := sum_le_sum (s:=S.filter p) (fun i h =>
    z i (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul] at y
  exact y.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset p S)) u)

lemma absCap {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (lx : x ≤ c) (ly : y ≤ c) :
    |x-y| ≤ c := abs_le.mpr ⟨by linarith,by linarith⟩

end
end BES.Greedy
end

-- EvenBES/GreedyPairRate.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

def pairErr (r k j l : ℕ) (T : ℝ) :=
  2*(j:ℝ)*spill r k (l+k) T + (box r (l*(r+2)+r):ℝ)*T^l

lemma pairErrNN (r k j l : ℕ) (p : 0 ≤ T) : 0 ≤ pairErr r k j l T :=
  add_nonneg (mul_nonneg (by positivity) (spillNN _ _ _ p)) (by positivity)

lemma badPair (y : p ∈ H.paid X) (m : f ∈ H.atPair p)
    (z : ¬ H.pt f ∩ H.v (X ∪ Y) = p) : (H.pt f \ H.v (X ∪ Y)).card < r := by
  obtain ⟨u,c⟩ := pairInfo y
  have s := subset_inter (mem_powersetCard.mp (H.inside _ (atPairMem.mp m))).1
    (u.trans (vMono (subset_union_left (s₂:=Y))))
  have e := card_lt_card (show p ⊂ H.pt f ∩ H.v (X ∪ Y) from
    ⟨s,fun w => z (Subset.antisymm w s)⟩)
  have a := card_sdiff_add_card_inter (H.pt f) (H.v (X ∪ Y))
  rw [H.ar] at a
  omega

lemma Board.Regular.pairRate (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (cl : Close H n μ G (l+k) ε)
    (t : H.Test X Y) (s : X.card+Y.card ≤ l) (y : p ∈ H.paid X) :
    |pairRow H n μ X Y p - rho n r g * G.val (X.card+1) Y.card ((H.paid X).card+(j-1))| ≤
    (2*j:ℝ)*ε + pairErr r k j l T / n := by
  let a := fun f => fee H n μ X Y f (.pair p)
  let b := G.val (X.card+1) Y.card ((H.paid X).card+(j-1))
  let good := fun f => H.pt f ∩ H.v (X ∪ Y) = p
  have hp : 0 ≤ T := by linarith
  have d := basePos w.pos r
  have np : 0 < (n:ℝ) := by exact_mod_cast w.pos
  have sp := spillNN r k (l+k) hp
  have z : ∀ f ∈ H.atPair p, good f → |a f - b| ≤ ε + spill r k (l+k) T/n := by
    intro f m e
    have r' := atPairMem.mp m
    obtain ⟨t',o,u⟩ := t.addPay y r' e
    have xx := card_insert_of_notMem (show f ∉ X from fun v => o (mem_union_left _ v))
    have jp := H.jp
    have kk := w.kk
    have q := (paidUnique (Y:=Y) y r' e).approx w cap tp cl (by rw [union_empty];exact t')
      (by rw [union_empty,xx];omega)
    rw [card_empty,pow_zero,mul_one,union_empty,xx,show (H.paid (insert f X)).card =
      (H.paid X).card+(j-1) by omega] at q
    exact q
  have eq := w.degree p (w.paid _ y)
  have u := sumDiff (H.atPair p) good (a:=a) (b:=fun _ => b)
    (show 0 ≤ ε + spill r k (l+k) T/n by positivity) z
  rw [sum_const,nsmul_eq_mul,eq] at u
  let F := (H.atPair p).filter (fun i => ¬ good i)
  have e : ∀ i ∈ F, |a i - b| ≤ T^l := by
    intro i _
    exact absCap (feeNN _ _ _ _ _ _ _) (gu.nn _ _ _)
      ((feeLe _ _ _ _ _ _ _).trans ((cap.le _ _).trans (pow_le_pow_right₀ tp (by omega))))
      ((gu.le _ _ _).trans (one_le_pow₀ tp))
  have v := sum_le_sum e
  rw [sum_const,nsmul_eq_mul] at v
  have hw := (vUpper H (X ∪ Y)).trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans s))
  have r' := w.singleRare (S:=F) hw
    (fun _ m => badPair y (mem_filter.mp m).1 (mem_filter.mp m).2)
  have us : (F.card:ℝ)*T^l / base n r ≤ (box r (l*(r+2)+r):ℝ)*T^l/n := by
    rw [div_le_div_iff₀ d np]
    linarith only [mul_le_mul_of_nonneg_right r' (pow_nonneg hp l)]
  change |(∑ f ∈ H.atPair p, a f) / base n r - rho n r g * b| ≤ _
  rw [rho,div_mul_eq_mul_div,← sub_div,abs_div,abs_of_pos d]
  apply (div_le_div_of_nonneg_right (u.trans (add_le_add le_rfl v)) d.le).trans
  rw [add_div,mul_div_right_comm]
  have z' := mul_le_mul_of_nonneg_right w.rhoLe (show 0 ≤ ε + spill r k (l+k) T/n by positivity)
  apply (add_le_add z' us).trans
  unfold pairErr
  exact le_of_eq (by ring)

end
end BES.Greedy
end

-- EvenBES/GreedySlice.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}
lemma absTimes {a b : ℝ} (h : 0 ≤ b) : |a*b| = |a| * b := by rw [abs_mul,abs_of_nonneg h]

def slice (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι))
    (X Y : Finset ι) (x : ι) (C : Finset ι) :=
  (∑ f ∈ C.erase x, fee H n μ X Y f (.link x C)) / base n r
def model (n r q : ℕ) (b : ℝ) := (↑(q-1) : ℝ)*b/(base n r)^(q-1)

def term (H : Board ι r k j) (G : Aim) (X Y : Finset ι) (q : ℕ) :=
  G.val (X.card+1) (Y.card+(q-2)) ((H.paid X).card+j)

lemma Board.Regular.cleanSlice (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (cl : Close H n μ G (l+k) ε) (t : H.Test X Y) (s : X.card+Y.card ≤ l)
    (m : x ∈ X) (o : C ∈ H.atCrit x q) (a : H.Fresh (X ∪ Y) C x) :
    |slice H n μ X Y x C - model n r q (term H G X Y q)| ≤
      model n r q (ε + spill r k (l+k) T/n) := by
  obtain ⟨c,v,e⟩ := atCritMem.mp o
  have low := c.low
  have high := c.high
  have d := basePos w.pos r
  have each : ∀ f ∈ C.erase x, |fee H n μ X Y f (.link x C) * (base n r)^(q-2)
      - term H G X Y q| ≤ ε + spill r k (l+k) T/n := by
    intro f u
    obtain ⟨sx,sy,sc,_⟩ := a.stats c v u
    have y := (linkUnique t c m v u a).approx w cap tp cl (a.test c m v u t)
      (by rw [sx,sy];omega)
    have er := restSize v u
    rw [sx,sy,sc,e,show (rest C x f).card = q-2 by omega] at y
    exact y
  have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum each)
  rw [sum_sub_distrib,← sum_mul,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_erase_of_mem v,e] at b
  rw [slice,model,model,le_div_iff₀ (by positivity)]
  rw [← absTimes (by positivity : 0 ≤ (base n r)^(q-1))]
  -- clear the common denominator
  rw [sub_mul,div_mul_cancel₀ _ (by positivity)]
  have z : (base n r)^(q-1) = base n r * (base n r)^(q-2) := by
    rw [← pow_succ',show q-2+1=q-1 by omega]
  rw [z,← mul_assoc,div_mul_cancel₀ _ d.ne']
  exact b

lemma Board.Regular.dirtySlice (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (gu : G.Unit) (t : H.Test X Y) (s : X.card+Y.card ≤ l)
    (m : x ∈ X) (o : C ∈ H.atCrit x q) :
    |slice H n μ X Y x C - model n r q (term H G X Y q)| * (base n r)^(leftCount C Y x)
    ≤ k*T^(l+k) := by
  obtain ⟨c,v,e⟩ := atCritMem.mp o
  have d := basePos w.pos r
  have high := c.high
  have hp : 0 ≤ T := by linarith
  have b : (q-1:ℕ) ≤ k := by omega
  have qk : ((q-1:ℕ):ℝ) ≤ k := by exact_mod_cast b
  have dp : 1 ≤ base n r := one_le_pow₀ (by exact_mod_cast w.pos)
  rw [← absTimes (by positivity : 0 ≤ (base n r)^(leftCount C Y x)),sub_mul,slice,model]
  have p := gu.nn (X.card+1) (Y.card+(q-2)) ((H.paid X).card+j)
  have z : 0 ≤ term H G X Y q := p
  have u : 0 ≤ ∑ f ∈ C.erase x, fee H n μ X Y f (.link x C) :=
    sum_nonneg (fun _ _ => feeNN _ _ _ _ _ _ _)
  refine absCap (by positivity) (by positivity) ?_ ?_
  · rw [div_mul_eq_mul_div,div_le_iff₀ d,sum_mul]
    apply (sum_le_sum (s:=C.erase x) (fun f y =>
      feeBound (X:=X) w cap tp (show Y.card ≤ l by omega) c v y)).trans
    rw [sum_const,card_erase_of_mem v,e,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right qk (by positivity)
  have z' := (t.left m c v).2
  rw [e] at z'
  have tm : term H G X Y q ≤ 1 := gu.le _ _ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply mul_le_mul _ (pow_le_pow_right₀ dp z') (by positivity) (by positivity)
  exact mul_le_mul qk (tm.trans (one_le_pow₀ tp)) z (Nat.cast_nonneg _)

end
end BES.Greedy
end

-- EvenBES/GreedyLinkRate.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

def linkErr (r k l : ℕ) (T : ℝ) :=
  coeffMax r k*spill r k (l+k) T + rareK r k (l*(r+2))*(k*T^(l+k))
lemma linkErrNN (r k l : ℕ) (p : 0 ≤ T) : 0 ≤ linkErr r k l T :=
  add_nonneg (mul_nonneg (coeffMaxNN _ _) (spillNN _ _ _ p)) (mul_nonneg (rareKnn _ _ _) (by positivity))

lemma Board.Regular.linkRate (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (cl : Close H n μ G (l+k) ε)
    (t : H.Test X Y) (s : X.card+Y.card ≤ l) (m : x ∈ X) (y : q ∈ rows k) :
    |linkRow H n μ X Y x q - coeff n r h q * term H G X Y q| ≤
    coeffMax r k*ε + linkErr r k l T / n := by
  have d := basePos w.pos r
  have hp : 0 ≤ T := by linarith
  have sp := spillNN r k (l+k) hp
  have l' : 0 ≤ ε + spill r k (l+k) T/n := by positivity
  have a := sumDiff (H.atCrit x q) (fun C => H.Fresh (X ∪ Y) C x)
    (a:=slice H n μ X Y x) (b:=fun _ => model n r q (term H G X Y q))
    (show 0 ≤ model n r q (ε + spill r k (l+k) T/n) by unfold model;positivity)
    (fun _ o z => w.cleanSlice cap tp cl t s m o z)
  have identity : ∀ z, ((H.atCrit x q).card:ℝ) * model n r q z = coeff n r h q * z := by
    intro z
    rw [w.links x q,model,coeff]
    ring
  have eq : (∑ C ∈ H.atCrit x q, slice H n μ X Y x C) = linkRow H n μ X Y x q := by
    simp only [slice,linkRow,sumQuot]
  rw [eq,sum_const,nsmul_eq_mul,identity,identity] at a
  apply a.trans
  have hw := (vUpper H (X ∪ Y)).trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans s))
  have g' := mul_le_mul_of_nonneg_right (w.coeffLe y) l'
  refine le_trans (add_le_add g' (w.rare hw (show 0 ≤ k*T^(l+k) by positivity)
    (fun C => leftCount C Y x) _ ?_)) ?_
  swap
  · unfold linkErr
    exact le_of_eq (by ring)
  intro C u
  obtain ⟨a,b⟩ := mem_filter.mp u
  obtain ⟨c,v,e⟩ := atCritMem.mp a
  have o := (t.left m c v).2
  have f := c.high
  exact ⟨by omega,dirtyOutside t m c v b,w.dirtySlice cap tp gu t s m a⟩

end
end BES.Greedy
end

-- EvenBES/GreedyVelocity.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

def up (G : Aim) (j x y u : ℕ) :=
  (y:ℝ)*G.val (x+1) (y-1) (u+j)

def slope (n r k j g : ℕ) (h : ℕ → ℕ) (G : Aim) (x y u : ℕ) :=
  up G j x y u - (u*(rho n r g * G.val (x+1) y (u+(j-1))) +
    x*(∑ q ∈ rows k, coeff n r h q * G.val (x+1) (y+(q-2)) (u+j)))

def amp (r k j : ℕ) : ℝ :=
  1+(j:ℝ)*(2*j)+(rows k).card*coeffMax r k
def bias (r k j l : ℕ) (T : ℝ) :=
  (l:ℝ)*spill r k l T + l*j*pairErr r k j l T + l*(rows k).card*linkErr r k l T

lemma ampNN (r k j : ℕ) : 0 ≤ amp r k j := by
  have := coeffMaxNN r k
  unfold amp
  positivity

lemma biasNN (r k j l : ℕ) (a : 0 ≤ T) : 0 ≤ bias r k j l T := by
  have := spillNN r k l a
  have := pairErrNN r k j l a
  have := linkErrNN r k l a
  unfold bias
  positivity

lemma sumDelta {α : Type} {C : Finset α} {u v : α → ℝ} {e : ℝ}
    (d : ∀ i ∈ C, |u i - v i| ≤ e) :
    |(∑ i ∈ C, u i) - ∑ i ∈ C, v i| ≤ C.card*e := by
  have y := sum_le_sum d
  rw [sum_const,nsmul_eq_mul] at y
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans y

lemma sumDelta' {α : Type} {C : Finset α} {u : α → ℝ} {b e L : ℝ}
    (d : ∀ i ∈ C, |u i - b| ≤ e) (l : (C.card:ℝ) ≤ L) (p : 0 ≤ e) :
    |(∑ i ∈ C, u i) - C.card*b| ≤ L*e := by
  have y := sumDelta (v:=fun _ => b) d
  rw [sum_const,nsmul_eq_mul] at y
  exact y.trans (mul_le_mul_of_nonneg_right l p)

lemma addDelta {x y u v a b : ℝ} (p : |x-u| ≤ a) (q : |y-v| ≤ b) :
    |x+y-(u+v)| ≤ a+b := by
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add p q)

lemma subDelta {x y u v a b : ℝ} (p : |x-u| ≤ a) (q : |y-v| ≤ b) :
    |x-y-(u-v)| ≤ a+b := by
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add p q)

lemma Board.Regular.velocity (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (cl : Close H n μ G (l+k) ε)
    (t : H.Test X Y) (s : X.card+Y.card ≤ l) :
    |gain H n μ X Y - drain H n μ X Y -
      slope n r k j g h G X.card Y.card (H.paid X).card| ≤
      l*amp r k j*ε + bias r k j l T/n := by
  have hp : 0 ≤ T := by linarith
  have sp := spillNN r k l hp
  have pp := pairErrNN r k j l hp
  have lp := linkErrNN r k l hp
  have cp := coeffMaxNN r k
  have u : |gain H n μ X Y - up G j X.card Y.card (H.paid X).card| ≤
      l*(ε+spill r k l T/n) := by
    apply sumDelta' _ (by exact_mod_cast (show Y.card ≤ l by omega)) (by positivity)
    intro f m
    have z := t.move m
    have nf : f ∉ X := disjoint_right.mp t.dis m
    have d : Disjoint (H.pay f) (H.paid X) := by
      apply disjoint_left.mpr
      intro p a b
      obtain ⟨i,v,q⟩ := mem_biUnion.mp b
      exact disjoint_left.mp (t.free _ v).1 q (paidMem m a)
    have := w.kk
    have y := cl _ _ z (by rw [card_insert_of_notMem nf,card_erase_of_mem m];omega)
    rw [card_insert_of_notMem nf,card_erase_of_mem m,paidIns,card_union_of_disjoint d,
      H.charge,add_comm j] at y
    have e := w.moveCost cap tp t (show X.card ≤ l by omega) (show Y.card ≤ l by omega) m
    have e' := lossNN n μ H X (Y.erase f) f
    have p := abs_le.mp y
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have mv := (paidUpper H X).trans (Nat.mul_le_mul_right j (show X.card ≤ l by omega))
  have v := sumDelta' (u:=pairRow H n μ X Y)
    (fun p y => w.pairRate cap tp ep gu cl t s y)
    (show ((H.paid X).card:ℝ) ≤ (l:ℝ)*j by exact_mod_cast mv) (by positivity)
  have z := sumDelta' (C:=X) (u:=fun x => ∑ q ∈ rows k, linkRow H n μ X Y x q)
    (fun x m => sumDelta (C:=rows k) (u:=linkRow H n μ X Y x)
      (v:=fun q => coeff n r h q * term H G X Y q)
      (fun q y => w.linkRate cap tp ep gu cl t s m y))
    (show (X.card:ℝ) ≤ l by exact_mod_cast (show X.card ≤ l by omega)) (by positivity)
  rw [bills]
  apply (subDelta u (addDelta v z)).trans
  unfold amp bias
  exact le_of_eq (by ring)

end
end BES.Greedy
end

-- EvenBES/GreedyProduct.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

structure Jet (x y d a : ℝ) : Prop where
  xp : 0 ≤ x
  yp : 0 ≤ y
  xl : x ≤ 1
  yl : y ≤ 1
  diff : |y-x| ≤ a
  error : |y-x-d| ≤ a^2

section
variable {x y z u v f a b : ℝ}

lemma mulUnit (hx : 0 ≤ x) (lx : x ≤ 1) (ly : y ≤ 1) : x*y ≤ 1 :=
  (mul_le_of_le_one_right hx ly).trans lx

lemma Jet.mul (s : Jet x y z a) (t : Jet u v f b) :
    Jet (x*u) (y*v) (z*u+x*f) (a+b) := by
  have ha := (abs_nonneg _).trans s.diff
  have hb := (abs_nonneg _).trans t.diff
  refine ⟨mul_nonneg s.xp t.xp,mul_nonneg s.yp t.yp,mulUnit s.xp s.xl t.xl,
    mulUnit s.yp s.yl t.yl,?_,?_⟩
  · rw [show y*v-x*u = (y-x)*v+x*(v-u) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg s.xp,abs_of_nonneg t.yp]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) t.yl).trans s.diff)
      ((mul_le_of_le_one_left (abs_nonneg _) s.xl).trans t.diff)
  rw [show y*v-x*u-(z*u+x*f) = (y-x-z)*u+x*(v-u-f)+(y-x)*(v-u) by ring]
  have p : |(y-x-z)*u+x*(v-u-f)| ≤ a^2+b^2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg s.xp,abs_of_nonneg t.xp]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) t.xl).trans s.error)
      ((mul_le_of_le_one_left (abs_nonneg _) s.xl).trans t.error)
  have q : |(y-x)*(v-u)| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul s.diff t.diff (abs_nonneg _) ha
  apply ((abs_add_le _ _).trans (add_le_add p q)).trans
  nlinarith

lemma Jet.pow (s : Jet x y z a) (m : ℕ) :
    Jet (x^m) (y^m) (m*x^(m-1)*z) (m*a) := by
  induction m with
  | zero => simp;constructor <;> norm_num
  | succ m ih =>
    have u := ih.mul s
    have e : (m:ℝ)*x^(m-1)*z*x+x^m*z = (↑(m+1:ℕ):ℝ)*x^((m+1)-1)*z := by
      cases m with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ x m]; push_cast;ring
    rw [e,← pow_succ,← pow_succ] at u
    rw [show (↑(m+1:ℕ):ℝ)*a = (m:ℝ)*a+a by push_cast;ring]
    exact u

lemma basicJet (p : 0 ≤ x) (q : 0 ≤ y) (l : x ≤ 1) (m : y ≤ 1)
    (e : y = x+z) (u : |z| ≤ a) : Jet x y z a := by
  refine ⟨p,q,l,m,?_,?_⟩ <;> rw [e,add_sub_cancel_left]
  · exact u
  rw [sub_self,abs_zero]
  exact sq_nonneg _
end

def speed (r k j : ℕ) : ℝ := 1 + 2*j + (rows k).card*coeffMax r k
def haz (n r k : ℕ) (h : ℕ → ℕ) (G : Aim) :=
  ∑ q ∈ rows k, coeff n r h q * G.z^(q-2)
def flux (G : Aim) (j : ℕ) := G.w^j * G.v

lemma speedLe (r k j : ℕ) : 1 ≤ speed r k j := by
  have p := coeffMaxNN r k
  unfold speed
  have : 0 ≤ ((rows k).card:ℝ)*coeffMax r k := by positivity
  linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma fluxNN (gu : G.Unit) (j : ℕ) : 0 ≤ flux G j :=
  mul_nonneg (pow_nonneg gu.wp _) gu.vp
lemma fluxLe (gu : G.Unit) (j : ℕ) : flux G j ≤ 1 :=
  mulUnit (pow_nonneg gu.wp _) (pow_le_one₀ gu.wp gu.wl) gu.vl
lemma hazNN (gu : G.Unit) (n r k : ℕ) (h : ℕ → ℕ) : 0 ≤ haz n r k h G :=
  sum_nonneg (fun _ _ => mul_nonneg (coeffNN _ _ _ _) (pow_nonneg gu.zp _))

lemma Board.Regular.hazLe (w : H.Regular n g h) (gu : G.Unit) :
    haz n r k h G ≤ speed r k j := by
  have v : ∀ q ∈ rows k, coeff n r h q * G.z^(q-2) ≤ coeffMax r k :=
    fun _ m => (mul_le_of_le_one_right (coeffNN _ _ _ _) (pow_le_one₀ gu.zp gu.zl)).trans (w.coeffLe m)
  have y := sum_le_sum v
  rw [sum_const,nsmul_eq_mul] at y
  apply y.trans
  unfold speed
  linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma Board.Regular.rhoSpeed (w : H.Regular n g h) : rho n r g ≤ speed r k j := by
  have p := coeffMaxNN r k
  have : 0 ≤ ((rows k).card:ℝ)*coeffMax r k := by positivity
  unfold speed
  linarith [w.rhoLe]

def jump (n r k j g : ℕ) (h : ℕ → ℕ) (G : Aim) : Aim :=
  ⟨G.z+dt n*flux G j,G.w-dt n*flux G j*rho n r g,G.v-dt n*flux G j*haz n r k h G*G.v⟩

end
end BES.Greedy
end

-- EvenBES/GreedyTaylor.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

lemma jetSlope (n r k j g : ℕ) (h : ℕ → ℕ) (G : Aim) (x y u : ℕ) (jp : 1 ≤ j) :
    (y*G.z^(y-1)*(dt n*flux G j)*G.w^u +
      G.z^y*(u*G.w^(u-1)*(-(dt n*flux G j*rho n r g))))*G.v^x +
      (G.z^y*G.w^u)*(x*G.v^(x-1)*(-(dt n*flux G j*haz n r k h G*G.v))) =
    dt n*slope n r k j g h G x y u := by
  have a : (y*G.z^(y-1)*(dt n*flux G j)*G.w^u)*G.v^x =
      dt n*up G j x y u := by
    unfold up flux Aim.val
    rw [pow_add,pow_add]
    ring
  have b : (G.z^y*(u*G.w^(u-1)*(-(dt n*flux G j*rho n r g))))*G.v^x =
      -(dt n*(u*(rho n r g * G.val (x+1) y (u+(j-1))))) := by
    cases u with
    | zero => simp
    | succ u =>
      unfold flux Aim.val
      rw [Nat.add_sub_cancel,show u+1+(j-1)=u+j by omega,pow_add G.w,pow_succ G.v]
      ring
  have v : (∑ q ∈ rows k, coeff n r h q * G.val (x+1) (y+(q-2)) (u+j)) =
      haz n r k h G * G.val (x+1) y (u+j) := by
    rw [haz,sum_mul]
    apply sum_congr rfl
    intro q _
    unfold Aim.val
    rw [pow_add]
    ring
  have c : (G.z^y*G.w^u)*(x*G.v^(x-1)*(-(dt n*flux G j*haz n r k h G*G.v))) =
      -(dt n*(x*(haz n r k h G * G.val (x+1) y (u+j)))) := by
    cases x with
    | zero => simp
    | succ x =>
      unfold flux Aim.val
      rw [Nat.add_sub_cancel,pow_add G.w,pow_succ G.v (x+1),pow_succ G.v x]
      ring
  rw [slope,v,add_mul,a,b,c]
  ring

def remainder (r k j l : ℕ) := (((l:ℝ)+l+(l:ℝ)*j)*speed r k j)^2

lemma Board.Regular.taylor (w : H.Regular n g h) (gu : G.Unit)
    (gn : (jump n r k j g h G).Unit) (x y u : ℕ) (s : x+y ≤ l) (t : u ≤ l*j) :
    |(jump n r k j g h G).val x y u - G.val x y u - dt n*slope n r k j g h G x y u| ≤
      dt n*(remainder r k j l/n) := by
  let G' := jump n r k j g h G
  have dp := dtPos w.pos
  have fp := fluxNN gu j
  have fl := fluxLe gu j
  have sp := speedLe r k j
  have hp := hazNN gu n r k h
  have vp := gu.vp
  have rp := rhoNN n r g
  have a : Jet G.z G'.z (dt n*flux G j) (dt n*speed r k j) :=
    basicJet gu.zp gn.zp gu.zl gn.zl rfl (by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (fl.trans sp) dp.le)
  have b : Jet G.w G'.w (-(dt n*flux G j*rho n r g)) (dt n*speed r k j) := by
    apply basicJet gu.wp gn.wp gu.wl gn.wl (by rfl)
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_of_le_one_right dp.le fl) w.rhoSpeed rp dp.le
  have c : Jet G.v G'.v (-(dt n*flux G j*haz n r k h G*G.v)) (dt n*speed r k j) := by
    apply basicJet gu.vp gn.vp gu.vl gn.vl (by rfl)
    rw [abs_neg,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) gu.vl).trans
      (mul_le_mul (mul_le_of_le_one_right dp.le fl) (w.hazLe gu) hp dp.le)
  have z := (((a.pow y).mul (b.pow u)).mul (c.pow x)).error
  rw [jetSlope _ _ _ _ _ _ _ _ _ _ H.jp] at z
  apply z.trans
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast w.pos
  have v : dt n ≤ 1/(n:ℝ) := one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have r' : (y:ℝ)+u+x ≤ (l:ℝ)+l+(l:ℝ)*j := by
    exact_mod_cast (show y+u+x ≤ l+l+l*j by omega)
  have d := mul_le_mul_of_nonneg_right r' (show 0 ≤ dt n*speed r k j by positivity)
  simp only [add_mul] at d
  apply (pow_le_pow_left₀ (by positivity) d 2).trans
  have e := mul_le_mul_of_nonneg_left v (show 0 ≤ dt n*remainder r k j l by unfold remainder;positivity)
  unfold remainder at *
  convert e using 1 <;> ring

end
end BES.Greedy
end

-- EvenBES/GreedyLocal.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

def residue (r k j l : ℕ) (T : ℝ) := bias r k j l T + remainder r k j l
lemma residueNN (r k j l : ℕ) (z : 0 ≤ T) : 0 ≤ residue r k j l T :=
  add_nonneg (biasNN r k j l z) (sq_nonneg _)

def deviation (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) (X Y : Finset ι) :=
  |mom H n μ X Y - G.val X.card Y.card (H.paid X).card|

lemma Board.Regular.localError (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 ≤ ε) (gu : G.Unit) (gn : (jump n r k j g h G).Unit)
    (cl : Close H n μ G (l+k) ε) (t : H.Test X Y) (s : X.card+Y.card ≤ l) :
    deviation H n (w.tick μ) (jump n r k j g h G) X Y ≤ deviation H n μ G X Y +
      dt n*(l*amp r k j*ε + residue r k j l T / n) := by
  have a := w.velocity cap tp ep gu cl t s
  have b := w.taylor gu gn _ _ _ s
    ((paidUpper H X).trans (Nat.mul_le_mul_right j (Nat.le_of_add_right_le s)))
  have d := mul_le_mul_of_nonneg_left a (dtPos w.pos).le
  rw [← abs_of_pos (dtPos w.pos)] at d
  rw [← abs_mul,abs_of_pos (dtPos w.pos)] at d
  unfold deviation
  rw [w.flow,residue,add_div]
  generalize mom H n μ X Y = M
  generalize G.val X.card Y.card (H.paid X).card = V at *
  have u := abs_le.mp b
  have z := abs_le.mp d
  exact abs_le.mpr ⟨by linarith [neg_le_abs (M-V)],by linarith [le_abs_self (M-V)]⟩

omit [Fintype ι] in
lemma deviationZero (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) :
    deviation H n μ G ∅ ∅ = 0 := by
  simp [deviation,mom,Aim.val,Law.prob,Board.Ready,flag,μ.const]

lemma deviationTriv (cap : Cap H n μ T) (tp : 1 ≤ T) (gu : G.Unit) (X Y : Finset ι) :
    deviation H n μ G X Y ≤ T^(X.card+Y.card) :=
  absCap (momNN _ _ _ _ _) (gu.nn _ _ _) ((cap.le _ _).trans (pow_le_pow_right₀ tp (by omega)))
    ((gu.le _ _ _).trans (one_le_pow₀ tp))

def Barrier (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (G : Aim) (R ε : ℝ) :=
  ∀ X Y, H.Test X Y → deviation H n μ G X Y ≤ ε*R^(X.card+Y.card)

variable {R : ℝ}

omit [Fintype ι] in
lemma Barrier.close (p : Barrier H n μ G R ε) (u : 1 ≤ R) (e : 0 ≤ ε) (l : ℕ) :
    Close H n μ G l (ε*R^l) :=
  fun _ _ t s => (p _ _ t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u s) e)

def buffer (T : ℝ) := 4*T
def pace (r k j : ℕ) (T : ℝ) := amp r k j * (2*buffer T)^(k+1)+1

lemma pacePos (r k j : ℕ) (tp : 1 ≤ T) : 0 < pace r k j T := by
  have := ampNN r k j
  have p : 0 < T := by linarith
  unfold pace buffer; positivity

lemma expandBarrier {d : ℝ} (p : 0 ≤ d) (e : 0 < ε) (pos : 1 ≤ l)
    (lo : 1 ≤ R) (hi : R ≤ 2*buffer T) :
    ε*R^l + d*(l*amp r k j*(ε*R^(l+k))+ε) ≤ ε*(R+d*pace r k j T)^l := by
  have rp : 0 ≤ R := by linarith
  have tp : 1 ≤ (l:ℝ) := by exact_mod_cast pos
  have a := ampNN r k j
  have b : 0 ≤ pace r k j T := by
    have : 0 ≤ 2*buffer T := rp.trans hi
    unfold pace; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (powGrow rp (mul_nonneg p b) l) e.le)
  rw [mul_add ε]
  apply add_le_add le_rfl
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rp hi (k+1)) a
  have v := mul_le_mul_of_nonneg_left u (show 0 ≤ (l:ℝ)*R^(l-1) by positivity)
  have w : 1 ≤ (l:ℝ)*R^(l-1) := one_le_mul_of_one_le_of_one_le tp (one_le_pow₀ lo)
  have z : (l:ℝ)*amp r k j*R^(l+k)+1 ≤ pace r k j T*((l:ℝ)*R^(l-1)) := by
    unfold pace
    rw [show l+k = (l-1)+(k+1) by omega,pow_add]
    linarith only [v,w]
  linarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ d*ε by positivity)]

end
end BES.Greedy
end

-- EvenBES/GreedyBarrier.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

variable {R : ℝ}

lemma finiteWindow (r k j : ℕ) (tp : 1 ≤ T) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n ∧ ∀ l : ℕ, residue r k j l T / n ≤ ε ∨ 1 ≤ ε*2^l := by
  obtain ⟨m,h⟩ := exists_nat_gt (1/ε)
  let S := ∑ l ∈ range m, residue r k j l T
  obtain ⟨a,b⟩ := exists_nat_gt (S/ε)
  refine ⟨a+1,fun n v => ⟨by omega,fun l => ?_⟩⟩
  by_cases t : l < m
  · left
    have c : residue r k j l T ≤ S :=
      single_le_sum (f:=fun z => residue r k j z T) (fun _ _ => residueNN _ _ _ _ (by linarith))
        (mem_range.mpr t)
    have d : (a:ℝ) < n := by exact_mod_cast v
    have u : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_iff₀ u,mul_comm]
    exact c.trans ((div_lt_iff₀ ep).mp (b.trans d)).le
  right
  have z : (m:ℝ) ≤ 2^l := by
    exact_mod_cast (show m ≤ 2^l from (not_lt.mp t).trans (Nat.lt_two_pow_self).le)
  rw [mul_comm]
  exact ((div_lt_iff₀ ep).mp (h.trans_le z)).le

lemma Board.Regular.advance (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T)
    (ep : 0 < ε) (gu : G.Unit) (gn : (jump n r k j g h G).Unit)
    (small : ∀ l : ℕ, residue r k j l T / n ≤ ε ∨ 1 ≤ ε*2^l)
    (lo : buffer T ≤ R) (hi : R ≤ 2*buffer T) (br : Barrier H n μ G R ε)
    (cap' : Cap H n (w.tick μ) T) :
    Barrier H n (w.tick μ) (jump n r k j g h G) (R+dt n*pace r k j T) ε := by
  intro X Y t
  let s := X.card+Y.card
  have rp : 1 ≤ R := by unfold buffer at lo; linarith
  have p := dtPos w.pos
  have a := pacePos r k j tp
  rcases small s with z|z
  · by_cases e : 1 ≤ s
    · have u := w.localError cap tp (show 0 ≤ ε*R^(s+k) by positivity) gu gn
        (br.close rp ep.le _) t (le_refl s)
      exact u.trans ((add_le_add (br _ _ t) (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl z) p.le)).trans (expandBarrier p.le ep e rp hi))
    unfold s at e
    have xe : X = ∅ := card_eq_zero.mp (by omega)
    have ye : Y = ∅ := card_eq_zero.mp (by omega)
    rw [xe,ye,deviationZero]
    positivity
  have b : 0 ≤ T := by linarith
  apply (deviationTriv cap' tp gn X Y).trans
  have u : 2*T ≤ R + dt n*pace r k j T := by
    unfold buffer at lo
    linarith [mul_nonneg p.le a.le]
  have c := mul_le_mul_of_nonneg_right z (pow_nonneg b s)
  rw [one_mul,mul_assoc,← mul_pow] at c
  exact c.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u _) ep.le)

lemma Barrier.reset (br : Barrier H n μ G R (ε^2)) (ep : 0 < ε)
    (cap : Cap H n μ T) (tp : 1 ≤ T) (gu : G.Unit) (lo : 0 ≤ R) (hi : R ≤ 2*buffer T) :
    Barrier H n μ G (buffer T) ε := by
  intro X Y t
  have d : 0 ≤ deviation H n μ G X Y := abs_nonneg _
  have p := mul_le_mul (br X Y t) (deviationTriv cap tp gu X Y) d (by positivity)
  have y : 0 ≤ T := by linarith
  have b : R*T ≤ (buffer T)^2 := by unfold buffer at *;nlinarith
  rw [mul_assoc,← mul_pow] at p
  have s := p.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg lo y) b _) (sq_nonneg _))
  rw [← pow_mul,mul_comm 2, pow_mul,← mul_pow] at s
  have nn : 0 ≤ ε*buffer T^(X.card+Y.card) := by unfold buffer;positivity
  nlinarith only [s,d,nn]

end
end BES.Greedy
end

-- EvenBES/GreedyOrbit.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

def orbit (n r k j g : ℕ) (h : ℕ → ℕ) : ℕ → Aim
  | 0 => ⟨0,1,1⟩
  | t+1 => jump n r k j g h (orbit n r k j g h t)

def segment (r k j : ℕ) (T : ℝ) : ℝ := buffer T/(2*pace r k j T)

lemma segmentPos (r k j : ℕ) (tp : 1 ≤ T) : 0 < segment r k j T := by
  have p := pacePos r k j tp
  have u : 0 < T := by linarith
  unfold segment buffer;positivity

lemma smallDt {v : ℝ} (p : 0 < v) : ∃ N : ℕ, ∀ n ≥ N, dt n ≤ v := by
  obtain ⟨a,u⟩ := exists_nat_gt (1/v)
  refine ⟨a+1,fun n h => ?_⟩
  have l : (a:ℝ) < n := by exact_mod_cast h
  have r : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have y : 1/v ≤ (n:ℝ)^2 := (u.trans l).le.trans (by nlinarith)
  unfold dt
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ p,mul_comm] at y
  exact y

lemma Board.Regular.start (w : H.Regular n g h) (ep : 0 < ε) (tp : 1 ≤ T) :
    Barrier H n (w.walk 0) (orbit n r k j g h 0) (buffer T) ε := by
  intro X Y _
  have f : ∀ x, H.Free ∅ x := by
    intro x
    refine ⟨by simp,fun C c m s => ?_⟩
    have l := card_le_card s
    rw [card_empty,card_erase_of_mem m] at l
    have := c.low
    omega
  have p : 0 ≤ buffer T := by unfold buffer;linarith
  by_cases e : Y = ∅
  · subst Y
    simp [deviation,mom,orbit,walk,Law.prob,Law.atPoint,flag,Board.Ready,f,Aim.val]
    positivity
  have z : Y.card ≠ 0 := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)
  have no : ¬ H.Ready X Y ∅ := fun v => e (subset_empty.mp v.1)
  simp only [deviation,mom,orbit,walk,Law.prob,Law.atPoint,offFlag no,mul_zero,Aim.val,
    zero_pow z,zero_mul,sub_zero,abs_zero]
  positivity

def Through (n r k j g : ℕ) (h : ℕ → ℕ) (t : ℕ) :=
  ∀ i ≤ t, (orbit n r k j g h i).Unit

lemma Through.restrict (u : Through n r k j g h t) (s : m ≤ t) :
    Through n r k j g h m := fun _ a => u _ (a.trans s)

lemma Board.Regular.interval (w : H.Regular n g h) (tp : 1 ≤ T) (ep : 0 < ε)
    (small : ∀ l : ℕ, residue r k j l T / n ≤ ε ∨ 1 ≤ ε*2^l)
    (initial : Barrier H n (w.walk a) (orbit n r k j g h a) (buffer T) ε)
    (dur : (b:ℝ)*dt n ≤ 2*segment r k j T)
    (total : ((a+b:ℕ):ℝ)*dt n ≤ T) (ok : Through n r k j g h (a+b)) :
    Barrier H n (w.walk (a+b)) (orbit n r k j g h (a+b))
      (buffer T + b*dt n*pace r k j T) ε := by
  have dp := dtPos w.pos
  have pp := pacePos r k j tp
  have hi : (b:ℝ)*dt n*pace r k j T ≤ buffer T := by
    have z : 2*segment r k j T = buffer T/pace r k j T := by
      unfold segment;field_simp
    rwa [z,le_div_iff₀ pp] at dur
  induction b with
  | zero => simpa using initial
  | succ b ih =>
    have d : (b:ℝ)*dt n ≤ (↑(b+1:ℕ):ℝ)*dt n :=
      mul_le_mul_of_nonneg_right (by simp) dp.le
    have u : ((a+b:ℕ):ℝ)*dt n ≤ T := by push_cast at total ⊢;linarith
    have h' := (mul_le_mul_of_nonneg_right d pp.le).trans hi
    have z := ih (d.trans dur) u (ok.restrict (by omega)) h'
    have q := w.advance (w.bound u) tp ep (ok _ (by omega))
      (show (jump n r k j g h (orbit n r k j g h (a+b))).Unit from ok _ le_rfl) small
      (le_add_of_nonneg_right (by positivity : 0 ≤ (b:ℝ)*dt n*pace r k j T))
      (by linarith) z (w.bound total)
    rw [show buffer T + ↑(b+1:ℕ)*dt n*pace r k j T =
      buffer T + b*dt n*pace r k j T + dt n*pace r k j T by push_cast;ring]
    exact q

end
end BES.Greedy
end

-- EvenBES/GreedyUniform.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

lemma splitTime {d b s : ℝ} (p : 0 < d) (v : 0 ≤ b) (u : d ≤ s) (z : (t:ℝ)*d ≤ b+s) :
    ∃ a l : ℕ, t = a+l ∧ (a:ℝ)*d ≤ b ∧ (l:ℝ)*d ≤ 2*s := by
  have w : ∀ t : ℕ, ∃ a l : ℕ, t = a+l ∧ (a:ℝ)*d ≤ b ∧ (l = 0 ∨ b < ((a:ℝ)+1)*d) := by
    intro n
    induction n with
    | zero => exact ⟨0,0,rfl,by simpa using v,Or.inl rfl⟩
    | succ n ih =>
      obtain ⟨a,l,e,g,y⟩ := ih
      by_cases h : ((n+1:ℕ):ℝ)*d ≤ b
      · exact ⟨_,0,rfl,h,.inl rfl⟩
      refine ⟨a,l+1,by omega,g,.inr ?_⟩
      rcases y with rfl|o
      · simpa [e] using lt_of_not_ge h
      exact o
  obtain ⟨a,l,e,g,y⟩ := w t
  refine ⟨a,l,e,g,?_⟩
  rw [e,Nat.cast_add] at z
  rcases y with rfl|o <;> push_cast <;> linarith

def ApproxAt (r k j n : ℕ) (T ε : ℝ) :=
  ∀ {α : Type} [DecidableEq α] [Fintype α] {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ}
    (w : H.Regular n g h) (t : ℕ), (t:ℝ)*dt n ≤ T → Through n r k j g h t →
    Barrier H n (w.walk t) (orbit n r k j g h t) (buffer T) ε

theorem shortUniform (r k j : ℕ) (tp : 1 ≤ T) (ep : 0 < ε) (a : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type} [DecidableEq α] [Fintype α]
      {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ} (w : H.Regular n g h) (t : ℕ),
      (t:ℝ)*dt n ≤ T → Through n r k j g h t → (t:ℝ)*dt n ≤ a*segment r k j T →
      Barrier H n (w.walk t) (orbit n r k j g h t) (buffer T) ε := by
  induction a generalizing ε with
  | zero =>
    refine ⟨0,?_⟩
    intro n _ α _ _ H g h w t _ _ y
    rw [Nat.cast_zero,zero_mul] at y
    have pos := dtPos w.pos
    have z : t = 0 := by
      by_contra! l
      have t' : 0 < (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero l
      exact (not_lt_of_ge y) (mul_pos t' pos)
    subst t
    exact w.start ep tp
  | succ a ih =>
    have sp := segmentPos r k j tp
    have z : 0 < ε^2 := by positivity
    obtain ⟨N,i⟩ := ih z
    obtain ⟨L,l⟩ := finiteWindow r k j tp z
    obtain ⟨M,m⟩ := smallDt sp
    refine ⟨N+L+M,?_⟩
    intro n v α _ _ H g h w t tot ok y
    rw [Nat.cast_succ,add_mul,one_mul] at y
    have p := dtPos w.pos
    obtain ⟨u,b,e,f,g'⟩ := splitTime p (by positivity) (m n (by omega)) y
    subst t
    have u' : (u:ℝ)*dt n ≤ T := by
      rw [Nat.cast_add] at tot
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) p.le]
    have start := i n (by omega) w u u' (ok.restrict (by omega)) f
    have s := w.interval tp z (l n (by omega)).2 start g' tot ok
    have pp := pacePos r k j tp
    have bp : 0 < buffer T := by unfold buffer;linarith
    apply s.reset ep (w.bound tot) tp (ok _ le_rfl) (by positivity)
    have e : 2*segment r k j T = buffer T / pace r k j T := by
      unfold segment;field_simp
    rw [e,le_div_iff₀ pp] at g'
    linarith

theorem uniform (r k j : ℕ) (tp : 1 ≤ T) (ep : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ApproxAt r k j n T ε := by
  have s := segmentPos r k j tp
  obtain ⟨a,p⟩ := exists_nat_gt (T/segment r k j T)
  obtain ⟨N,y⟩ := shortUniform r k j tp ep a
  refine ⟨N,?_⟩
  intro n u α _ _ H g h w t tot ok
  exact y n u w t tot ok (tot.trans ((div_lt_iff₀ s).mp p).le)

end
end BES.Greedy
end

-- EvenBES/GreedyGuard.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

open Real

def target (j : ℕ) : ℝ := 1/(2*j)

lemma targetLe (p : 1 ≤ j) : target j ≤ 1 := by
  have : 1 ≤ (j:ℝ) := by exact_mod_cast p
  unfold target
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma stay (a : ℝ) (p : 0 ≤ a) (l : 2*a ≤ 1) : exp (-(2*a)) ≤ 1-a := by
  have z := Real.add_one_le_exp (2*a)
  have e : 1 ≤ (1-a)*(2*a+1) := by nlinarith
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  exact e.trans (mul_le_mul_of_nonneg_left z (by linarith))

structure Guard (n r k j g : ℕ) (G : Aim) : Prop where
  unit : G.Unit
  linear : G.w = 1-rho n r g*G.z
  lower : exp (-(2*speed r k j*G.z)) ≤ G.v

lemma guardZero (r k j n g : ℕ) (h : ℕ → ℕ) : Guard n r k j g (orbit n r k j g h 0) := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> norm_num [orbit]
  · simp [orbit]
  simp [orbit]

def increment (r k j : ℕ) (z : ℝ) := (1-2*j*z)^j * exp (-(2*speed r k j))

variable {Z : ℝ}

lemma margin (p : 1 ≤ j) (l : Z < target j) : 0 < 1-2*j*Z := by
  have : 0 < (j:ℝ) := by exact_mod_cast p
  rw [target,lt_div_iff₀ (by positivity)] at l
  linarith

lemma incrementPos (r k : ℕ) (p : 1 ≤ j) (l : Z < target j) : 0 < increment r k j Z := by
  have := margin p l
  unfold increment
  positivity

lemma Board.Regular.fluxLower (w : H.Regular n g h) (l : Z < target j)
    (a : Guard n r k j g G) (u : G.z ≤ Z) : increment r k j Z ≤ flux G j := by
  have y : 1-2*j*Z ≤ G.w := by
    rw [a.linear]
    exact sub_le_sub_left (mul_le_mul w.rhoLe u a.unit.zp (by positivity)) _
  have sp := speedLe r k j
  have z : exp (-(2*speed r k j)) ≤ G.v :=
    le_trans (exp_le_exp.mpr (by nlinarith [a.unit.zl])) a.lower
  exact mul_le_mul (pow_le_pow_left₀ (margin H.jp l).le y _) z (exp_pos _).le (pow_nonneg a.unit.wp _)

lemma Board.Regular.protect (w : H.Regular n g h) (a : Guard n r k j g G)
    (safe : G.z + dt n ≤ target j)
    (tiny : 2*speed r k j*dt n ≤ 1) :
    Guard n r k j g (jump n r k j g h G) := by
  let d := dt n*flux G j
  let b := speed r k j
  have dp : 0 ≤ d := mul_nonneg (dtPos w.pos).le (fluxNN a.unit j)
  have dl : d ≤ dt n := mul_le_of_le_one_right (dtPos w.pos).le (fluxLe a.unit j)
  have bp : 0 ≤ b := by unfold b; linarith [speedLe r k j]
  have bd : 2*(d*b) ≤ 1 := by
    unfold b at *
    nlinarith
  have hl : d*haz n r k h G ≤ d*b := mul_le_mul_of_nonneg_left (w.hazLe a.unit) dp
  have z := a.unit.zp
  have z' : 0 ≤ G.z + d := add_nonneg z dp
  have l : G.z + d ≤ target j := (add_le_add le_rfl dl).trans safe
  have lin : G.w - d*rho n r g = 1-rho n r g*(G.z+d) := by rw [a.linear];ring
  have il : 0 ≤ G.w - d*rho n r g := by
    rw [lin,sub_nonneg]
    have : 0 < (j:ℝ) := by exact_mod_cast H.jp
    rw [target,le_div_iff₀ (by positivity)] at l
    exact (mul_le_mul_of_nonneg_right w.rhoLe z').trans (by linarith)
  have e : exp (-(2*b*(G.z+d))) ≤ G.v - d*haz n r k h G*G.v := by
    rw [show -(2*b*(G.z+d)) = -(2*b*G.z) + -(2*(d*b)) by ring,exp_add]
    have t := (stay _ (mul_nonneg dp bp) bd).trans (sub_le_sub_left hl 1)
    exact (mul_le_mul a.lower t (exp_pos _).le a.unit.vp).trans (le_of_eq (by ring))
  refine ⟨⟨z',il,(exp_pos _).le.trans e,l.trans (targetLe H.jp),?_,?_⟩,lin,e⟩
  · exact (sub_le_self _ (mul_nonneg dp (rhoNN _ _ _))).trans a.unit.wl
  exact (sub_le_self _ (mul_nonneg (mul_nonneg dp (hazNN a.unit _ _ _ _)) a.unit.vp)).trans a.unit.vl

end
end BES.Greedy
end

-- EvenBES/GreedyReach.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

variable {Z : ℝ}

def budget (r k j : ℕ) (Z : ℝ) := Z / increment r k j Z + 1

lemma budgetLo (r k : ℕ) (p : 1 ≤ j) (z : 0 < Z) (l : Z < target j) :
    1 ≤ budget r k j Z := by
  have a := incrementPos r k p l
  unfold budget
  exact le_add_of_nonneg_left (by positivity)

lemma Board.Regular.initialStage (w : H.Regular n g h)
    (l : Z < target j) (s : dt n ≤ target j - Z)
    (tiny : 2*speed r k j*dt n ≤ 1) (t : ℕ) :
    (∃ i ≤ t, Through n r k j g h i ∧ Z ≤ (orbit n r k j g h i).z) ∨
    (Through n r k j g h t ∧ Guard n r k j g (orbit n r k j g h t) ∧
      (t:ℝ)*dt n*increment r k j Z ≤ (orbit n r k j g h t).z) := by
  induction t with
  | zero =>
    right
    refine ⟨?_,guardZero _ _ _ _ _ _,by simp [orbit]⟩
    intro i m
    rw [Nat.eq_zero_of_le_zero m]
    exact (guardZero _ _ _ _ _ _).unit
  | succ t ih =>
    rcases ih with ⟨i,a,b,c⟩|⟨a,b,c⟩
    · exact .inl ⟨i,by omega,b,c⟩
    by_cases e : Z ≤ (orbit n r k j g h t).z
    · exact .inl ⟨t,by omega,a,e⟩
    have r' := w.protect b (by linarith) tiny
    right
    refine ⟨?_,r',?_⟩
    · intro i m
      rcases Nat.eq_or_lt_of_le m with rfl|v
      · exact r'.unit
      exact a _ (Nat.le_of_lt_succ v)
    have y := mul_le_mul_of_nonneg_left (w.fluxLower l b (le_of_not_ge e)) (dtPos w.pos).le
    rw [orbit,jump,Nat.cast_succ]
    dsimp only
    linarith

theorem reachLarge (r k j : ℕ) (z : 0 < Z) (l : Z < target j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type} [DecidableEq α] [Fintype α]
      {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ}, H.Regular n g h →
      ∃ t : ℕ, (t:ℝ)*dt n ≤ budget r k j Z ∧ Through n r k j g h t ∧
        Z ≤ (orbit n r k j g h t).z := by
  have p := speedLe r k j
  obtain ⟨A,a⟩ := smallDt (sub_pos.mpr l)
  obtain ⟨B,b⟩ := smallDt (show 0 < 1/(2*speed r k j) by positivity)
  refine ⟨A+B,?_⟩
  intro n m α _ _ H g h w
  have e := incrementPos r k H.jp l
  have d := dtPos w.pos
  have tiny := b n (by omega)
  rw [le_div_iff₀ (by positivity),mul_comm] at tiny
  let u := (Z / increment r k j Z) / dt n
  have up : 0 ≤ u := by unfold u;positivity
  let t := ⌈u⌉₊
  have lo : Z ≤ (t:ℝ)*dt n*increment r k j Z := by
    rw [← div_le_iff₀ e,← div_le_iff₀ d]
    exact Nat.le_ceil u
  have hi : (t:ℝ)*dt n ≤ budget r k j Z := by
    have v : (t:ℝ) < u+1 := Nat.ceil_lt_add_one up
    have y := mul_lt_mul_of_pos_right v d
    rw [add_mul,one_mul,show u*dt n=Z/increment r k j Z by unfold u;field_simp] at y
    exact y.le.trans (add_le_add le_rfl (dtLe w.pos))
  rcases w.initialStage l (a n (by omega)) tiny t with ⟨i,v,s,r'⟩|⟨s,_,r'⟩
  · exact ⟨i,(mul_le_mul_of_nonneg_right (by exact_mod_cast v) d.le).trans hi,s,r'⟩
  exact ⟨t,hi,s,lo.trans r'⟩

end
end BES.Greedy
end

-- EvenBES/GreedyRemove.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

def Board.defects (H : Board ι r k j) :=
  (univ : Finset ι).powerset.filter (fun C =>
    2 ≤ C.card ∧ C.card ≤ k ∧ (H.v C).card < r*C.card+2)

omit [DecidableEq ι] in
@[simp] lemma defectMem : C ∈ H.defects ↔
    2 ≤ C.card ∧ C.card ≤ k ∧ (H.v C).card < r*C.card+2 := by
  simp [Board.defects]

def Board.count (H : Board ι r k j) (M : Finset ι) :=
  ((H.defects.filter (· ⊆ M)).card:ℝ)

def Board.Wide (H : Board ι r k j) (M : Finset ι) :=
  ∀ C ⊆ M, 2 ≤ C.card → C.card ≤ k → r*C.card+2 ≤ (H.v C).card

theorem cleanUp (u : H.Indep M) :
    ∃ S : Finset ι, H.Indep S ∧ H.Wide S ∧ (M.card:ℝ)-H.count M ≤ S.card := by
  let bad := H.defects.filter (· ⊆ M)
  let hit := fun C : Finset ι => if h : C.Nonempty then ({h.choose} : Finset ι) else ∅
  let Z := bad.biUnion hit
  have l : Z.card ≤ bad.card := by
    have y : Z.card ≤ ∑ C ∈ bad, (hit C).card := card_biUnion_le
    have e : ∀ C ∈ bad, (hit C).card ≤ 1 := by
      intro C _
      unfold hit
      split <;> simp
    simpa using y.trans (sum_le_sum e)
  refine ⟨M \ Z,u.down sdiff_subset,?_,?_⟩
  · intro C s a b
    by_contra! p
    have v : C ∈ bad := mem_filter.mpr ⟨defectMem.mpr ⟨a,b,p⟩,s.trans sdiff_subset⟩
    have ne := card_pos.mp (show 0 < C.card by omega)
    have z : ne.choose ∈ Z := mem_biUnion.mpr ⟨C,v,by simp [hit,ne]⟩
    exact (mem_sdiff.mp (s ne.choose_spec)).2 z
  have y := card_sdiff_add_card_inter M Z
  have e := card_le_card (show M ∩ Z ⊆ Z from inter_subset_right)
  rw [sub_le_iff_le_add]
  change (M.card:ℝ) ≤ ((M \ Z).card:ℝ)+(bad.card:ℝ)
  exact_mod_cast (show M.card ≤ (M \ Z).card+bad.card by omega)

def lossCap (r k : ℕ) (T : ℝ) :=
  ((k+1:ℕ):ℝ)*(box r (r*k+1):ℝ)*T^k

omit [Fintype ι] in
lemma probSubset (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι)) (C : Finset ι) :
    mom H n μ ∅ C = (base n r)^C.card * μ.prob (fun M => C ⊆ M) := by
  simp only [mom,Law.prob,Board.Ready,notMem_empty,false_implies,implies_true,and_true]

lemma sumFlags {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    ((S.filter p).card:ℝ) = ∑ i ∈ S, flag (p i) := by
  calc
    _ = ∑ _ ∈ S.filter p, (1:ℝ) := by simp
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases u : p x <;> simp [u]

lemma Board.Regular.defectCost (w : H.Regular n g h) (cap : Cap H n μ T) (tp : 1 ≤ T) :
    μ.E H.count ≤ lossCap r k T*n := by
  have dp := basePos w.pos r
  have hp : 0 ≤ T := by linarith
  let f := fun C M : Finset ι => flag (C ⊆ M)
  have y : H.count = fun M => ∑ C ∈ H.defects, f C M := by
    funext M
    exact sumFlags H.defects (· ⊆ M)
  rw [y,μ.sum]
  have v : ∀ C ∈ H.defects, C.card ∈ range (k+1) := by
    intro C m
    exact mem_range.mpr (Nat.lt_succ_of_le (defectMem.mp m).2.1)
  rw [← sum_fiberwise_of_maps_to v]
  have a : ∀ q ∈ range (k+1), (∑ C ∈ H.defects with C.card = q, μ.E (f C)) ≤
      (box r (r*k+1):ℝ)*T^k*n := by
    intro q m
    have qk := Nat.le_of_lt_succ (mem_range.mp m)
    have b := Nat.mul_le_mul_left r qk
    have big := w.large
    let A := H.defects.filter (fun C => C.card = q)
    have c : A.card ≤ n^(r*q+1)*box r (r*k+1) := by
      apply w.count (W:=∅) (by omega) (by rw [card_empty];omega)
      intro C m'
      obtain ⟨a,e⟩ := mem_filter.mp m'
      have z := (defectMem.mp a).2.2
      rw [sdiff_empty]
      rw [e] at z
      omega
    have t : ∀ C ∈ A, μ.E (f C) ≤ T^k / (base n r)^q := by
      intro C m'
      have eq := (mem_filter.mp m').2
      have z := (cap C).trans (pow_le_pow_right₀ tp (eq.le.trans qk))
      rw [probSubset,eq,mul_comm] at z
      exact (le_div_iff₀ (by positivity : 0 < (base n r)^q)).mpr z
    have est := sum_le_sum t
    rw [sum_const,nsmul_eq_mul] at est
    apply est.trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have u : (A.card:ℝ) ≤ (n:ℝ)^(r*q+1)*box r (r*k+1) := by exact_mod_cast c
    apply (mul_le_mul_of_nonneg_right u (pow_nonneg hp k)).trans
    rw [base,← pow_mul,pow_succ]
    exact le_of_eq (by ring)
  apply (sum_le_sum a).trans
  rw [sum_const,card_range,nsmul_eq_mul,lossCap]
  exact le_of_eq (by ring)

end
end BES.Greedy
end

-- EvenBES/CopyContact.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable {E : ι → System}

omit [DecidableEq ι] in
lemma Board.volume (H : Board ι r k j) (C : Finset ι) :
    vol H.pt C = r*C.card + 2*C.card := by
  simp only [vol,H.ar,sum_const,smul_eq_mul]
  ring

lemma Board.Wide.thin (w : H.Wide M) (s : C ⊆ M) (n : C.Nonempty) (l : C.card ≤ k) :
    vol H.pt C + 2 ≤ 2*C.card + (H.v C).card := by
  rw [H.volume]
  by_cases e : C.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp e
    rw [vOne,H.ar,card_singleton]
    omega
  have y := w C s (by have := card_pos.mpr n;omega) l
  omega

lemma Board.Indep.contact (u : H.Indep M) (w : H.Wide M) (s : C ⊆ M)
    (l : C.card ≤ k) (two : 2 ≤ C.card) (e : vol H.pt C + 2 = 2*C.card + (H.v C).card) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (H.pt x ∩ H.pt y).card = 2 := by
  let A := C.powerset.filter (fun D => 2 ≤ D.card ∧ (H.v D).card = r*D.card+2)
  rw [H.volume] at e
  have m : C ∈ A := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,two,by omega⟩
  obtain ⟨D,t,small⟩ := exists_min_image A card ⟨C,m⟩
  obtain ⟨a,b,c⟩ := mem_filter.mp t
  have d := mem_powerset.mp a
  have dl := (card_le_card d).trans l
  have eq : D.card = 2 := by
    by_contra g
    apply u.noCrit (C:=D) _ (d.trans s)
    refine ⟨by omega,dl,c,?_⟩
    intro S y p
    have i := y.1.trans d
    have j := w S (i.trans s) p ((card_le_card i).trans l)
    by_contra! r
    exact (card_lt_card y).not_ge (small S (mem_filter.mpr
      ⟨mem_powerset.mpr i,p,r.antisymm j⟩))
  obtain ⟨x,y,z,rfl⟩ := card_eq_two.mp eq
  rw [card_pair z,vIns,vOne] at c
  have v := card_union_add_card_inter (H.pt x) (H.pt y)
  rw [H.ar,H.ar] at v
  exact ⟨x,d (by simp),y,d (by simp),z,by omega⟩

lemma Board.Wide.pile (w : H.Wide M) (p : verts E = H.pt)
    (a : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i)) :
    Pile k 1 k M E H.pay := by
  refine ⟨a,fun C s n l => ?_⟩
  rw [p]
  exact w.thin s n l

end
end BES.Greedy
end

-- EvenBES/CopyRegular.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}
variable {i z : Copy X n} {C S : Finset (Copy X n)}

lemma Mold.degree (v : Mold X P r) {g : ℕ} (large : 2 ≤ n)
    (t : ∀ p ∈ (range n).powersetCard 2, ((v.board k n).atPair p).card = g) :
    g ≤ 2*P.card*n^r := by
  let H := v.board k n
  let A := (range n).powersetCard 2
  have fit : ∀ i, H.pay i ⊆ A := by
    intro i p m
    obtain ⟨s,c⟩ := mem_powersetCard.mp (H.inside i m)
    exact mem_powersetCard.mpr ⟨s.trans (labelLoc i),c⟩
  have eq : (univ : Finset (Copy X n)).card * P.card = A.card * g := by
    apply card_mul_eq_card_mul (fun i p => p ∈ H.pay i) _ t
    intro i _
    have y : A.bipartiteAbove (fun i p => p ∈ H.pay i) i = H.pay i := by
      ext p
      rw [mem_bipartiteAbove]
      exact ⟨And.right,fun m => ⟨fit i m,m⟩⟩
    rw [y,H.charge]
  unfold A at eq
  rw [card_powersetCard,card_range,card_univ,copyCard,v.size,
    ← Nat.descFactorial_mul_descFactorial (show 2 ≤ r+2 by omega),
    Nat.add_sub_cancel_right,Nat.descFactorial_eq_factorial_mul_choose n 2,
    show Nat.factorial 2 = 2 by decide] at eq
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos large)
  rw [mul_comm g,← eq]
  have u := (Nat.descFactorial_le_pow (n-2) r).trans
    (Nat.pow_le_pow_left (Nat.sub_le n 2) r)
  apply (Nat.mul_le_mul_right P.card (Nat.mul_le_mul_right (2*n.choose 2) u)).trans
  exact le_of_eq (by ring)

theorem Mold.regular (v : Mold X P r) (hk : 2 ≤ k) (large : r*k+2 ≤ n) :
    ∃ g h, (v.board k n).Regular n g h := by
  have z : 2 ≤ n := by omega
  have e := Nat.mul_le_mul_left r (show 1 ≤ k by omega)
  have l : X.card ≤ n := by rw [v.size];omega
  have ne : Nonempty (Copy X n) := Fintype.card_pos_iff.mp
    (by rw [copyCard];exact Nat.descFactorial_pos.mpr l)
  obtain ⟨i⟩ := ne
  obtain ⟨p,a,b⟩ := exists_subset_card_eq (show 2 ≤ (range n).card by rwa [card_range])
  have m := mem_powersetCard.mpr ⟨a,b⟩
  let H := v.board k n
  have t : ∀ x ∈ (range n).powersetCard 2, (H.atPair x).card = (H.atPair p).card :=
    fun _ y => (v.degreeLe k y m).antisymm (v.degreeLe k m y)
  refine ⟨_,fun q => (H.atCrit i q).card,large,hk,labelLoc,v.under k n,t,v.degree z t,?_,⟨i⟩⟩
  exact fun x q => (v.linksLe k q x i).antisymm (v.linksLe k q i x)

end
end BES.Greedy
end

-- EvenBES/GreedyMatching.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable [Fintype ι] {g : ℕ} {h : ℕ → ℕ}
variable {μ : Law (Finset ι)} {t : ℕ} {T : ℝ}
variable {G : Aim} {ε : ℝ}

variable {Z c a₀ b₀ : ℝ}

omit [Fintype ι] in
lemma singleTest (H : Board ι r k j) (x : ι) : H.Test ∅ {x} := by
  refine ⟨?_,?_,by simp⟩
  · simp [Board.Linear]
  intro i m
  rw [mem_singleton] at m
  subst i
  refine ⟨by simp,fun C c h s => ?_⟩
  have l := card_le_card s
  rw [card_erase_of_mem h] at l
  simp at l
  have := c.low
  omega

lemma expectedSize (H : Board ι r k j) (n : ℕ) (μ : Law (Finset ι))
    (br : Barrier H n μ G (buffer T) ε) (z : b₀ + ε*buffer T ≤ G.z) :
    Fintype.card ι * b₀ ≤ (base n r)*μ.E (fun M => (M.card:ℝ)) := by
  let f := fun i (M : Finset ι) => flag (({i} : Finset ι) ⊆ M)
  have y : (fun M : Finset ι => (M.card:ℝ)) = fun M => ∑ i, f i M := by
    funext M
    simpa only [f,singleton_subset_iff,filter_mem_eq_inter,univ_inter] using
      sumFlags univ (fun i => i ∈ M)
  rw [y,μ.sum,mul_sum]
  have e : ∀ i ∈ (univ : Finset ι), b₀ ≤ (base n r)*μ.E (f i) := by
    intro i _
    have l := br _ _ (singleTest H i)
    rw [deviation,probSubset,card_singleton,card_empty,paidEmpty,card_empty,
      zero_add,pow_one,pow_one,Aim.val,pow_zero,pow_zero,pow_one,mul_one,mul_one] at l
    change b₀ ≤ base n r*μ.prob (fun M => ({i} : Finset ι) ⊆ M)
    linarith [(abs_le.mp l).1]
  have u := sum_le_sum e
  rwa [sum_const,card_univ,nsmul_eq_mul] at u

lemma Board.Regular.extract (w : H.Regular n g h) (tp : 1 ≤ T)
    (span : (t:ℝ)*dt n ≤ T) (br : Barrier H n (w.walk t) G (buffer T) ε)
    (z : b₀ + ε*buffer T ≤ G.z)
    (supply : a₀*(n:ℝ)^2*base n r ≤ Fintype.card ι * b₀)
    (cheap : lossCap r k T*n < (a₀-c)*(n:ℝ)^2) :
    ∃ S, H.Indep S ∧ H.Wide S ∧ c*(n:ℝ)^2 < S.card := by
  let μ := w.walk t
  let u := fun M : Finset ι => (M.card:ℝ)
  have y := supply.trans (expectedSize H n μ br z)
  rw [mul_comm (base n r)] at y
  have l := le_of_mul_le_mul_right y (basePos w.pos r)
  have e := w.defectCost (w.bound span) tp
  by_contra! no
  have b : μ.E (fun M => u M - H.count M) ≤ c*(n:ℝ)^2 := by
    apply w.support
    intro M i
    obtain ⟨S,v,q,r⟩ := cleanUp i
    exact r.trans (no S v q)
  rw [μ.sub] at b
  unfold μ u at *
  linarith

theorem matching (r k j : ℕ) (p : 1 ≤ j) (z : 0 < c)
    (ca : c < a₀) (ab : a₀ < b₀) (bt : b₀ < target j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {α : Type} [DecidableEq α] [Fintype α]
      {H : Board α r k j} {g : ℕ} {h : ℕ → ℕ}, H.Regular n g h →
      a₀*(n:ℝ)^2*base n r ≤ Fintype.card α * b₀ →
      ∃ S, H.Indep S ∧ H.Wide S ∧ c*(n:ℝ)^2 < S.card := by
  obtain ⟨Z,l,u⟩ := exists_between bt
  have zp : 0 < Z := by linarith
  let T := budget r k j Z
  have tp : 1 ≤ T := budgetLo r k p zp u
  have bp : 0 < buffer T := by unfold buffer;linarith
  let ε := (Z-b₀)/buffer T
  have ep : 0 < ε := div_pos (sub_pos.mpr l) bp
  obtain ⟨A,x⟩ := reachLarge r k j zp u
  obtain ⟨B,y⟩ := uniform r k j tp ep
  obtain ⟨C,m⟩ := exists_nat_gt (lossCap r k T/(a₀-c))
  refine ⟨A+B+C,?_⟩
  intro n v α _ _ H g h w s
  obtain ⟨t,e,i,f⟩ := x n (by omega) w
  have br := y n (by omega) w t e i
  have q : b₀ + ε*buffer T ≤ (orbit n r k j g h t).z := by
    rw [show ε*buffer T = Z-b₀ from div_mul_cancel₀ _ bp.ne']
    linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast w.pos
  apply w.extract tp e br q s
  have d : lossCap r k T/(a₀-c) < n := m.trans_le (by exact_mod_cast (show C ≤ n by omega))
  have r' := (div_lt_iff₀ (by linarith : 0 < a₀-c)).mp d
  linarith only [mul_lt_mul_of_pos_right r' np]

end
end BES.Greedy
end

-- EvenBES/CopySupply.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {n r k j q : ℕ} {X p U W : Finset ℕ} {P : System}
variable {i z : Copy X n} {C S : Finset (Copy X n)}

lemma missing (n s : ℕ) (l : s ≤ n) :
    n*n^s ≤ n*n.descFactorial s + s^2*n^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e := ih (by omega)
    have f := Nat.descFactorial_le_pow n s
    have y := Nat.mul_le_mul_left (n*s) f
    have b : n*n*n.descFactorial s =
        n*((n-s)*n.descFactorial s)+n*s*n.descFactorial s := by
      calc
        _ = n*(n-s+s)*n.descFactorial s := by rw [Nat.sub_add_cancel (by omega)]
        _ = _ := by ring
    rw [Nat.descFactorial_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_left n e,y,b, Nat.zero_le (s*n*n^s), Nat.zero_le (n*n^s)]

variable {a b : ℝ}

lemma supplyLarge (r : ℕ) (p : 0 < a) (e : a < b) :
    ∃ N : ℕ, ∀ n ≥ N, a*(n:ℝ)^2*base n r ≤ (n.descFactorial (r+2):ℝ)*b := by
  let s := r+2
  have bp := p.trans e
  obtain ⟨N,u⟩ := exists_nat_gt ((s:ℝ)^2*b/(b-a))
  refine ⟨N+s,fun n l => ?_⟩
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by unfold s at l;omega)
  have q : (s:ℝ)^2*b/(b-a) ≤ n := u.le.trans (by exact_mod_cast (show N ≤ n by omega))
  have h := (div_le_iff₀ (sub_pos.mpr e)).mp q
  have v : (n:ℝ)*n^s ≤ n*(n.descFactorial s:ℝ)+(s:ℝ)^2*n^s :=
    by exact_mod_cast missing n s (by omega)
  have y : a*(n:ℝ)^2*base n r = a*n^s := by
    rw [base,show s=r+2 from rfl,pow_add]
    ring
  rw [y]
  apply le_of_mul_le_mul_left _ pos
  change (n:ℝ)*(a*n^s) ≤ n*((n.descFactorial s:ℝ)*b)
  linarith only [mul_le_mul_of_nonneg_right v bp.le,
    mul_le_mul_of_nonneg_right h (pow_nonneg pos.le s)]

open Filter

theorem Mold.pack (v : Mold X P r) (hk : 2 ≤ k) {c : ℝ}
    (p : 0 < c) (l : c < target P.card) :
    ∀ᶠ n : ℕ in atTop, ∃ M : Finset (Copy X n),
      (v.board k n).Indep M ∧ (v.board k n).Wide M ∧ c*(n:ℝ)^2 < M.card := by
  obtain ⟨a,ca,t⟩ := exists_between l
  obtain ⟨b,ab,bt⟩ := exists_between t
  obtain ⟨N,u⟩ := matching r k _ v.jp p ca ab bt
  obtain ⟨B,w⟩ := supplyLarge r (p.trans ca) ab
  filter_upwards [eventually_ge_atTop (r*k+2+N+B)] with n q
  obtain ⟨g,h,y⟩ := v.regular hk (show r*k+2 ≤ n by omega)
  apply u n (by omega) y
  rw [copyCard,v.size]
  exact w n (by omega)

end
end BES.Greedy
end

-- EvenBES/CopyUnion.lean
section
namespace BES.Greedy
open Finset Seeds Construct
open scoped Classical
noncomputable section
variable {ι : Type} [DecidableEq ι] {r k j n l m q a b : ℕ}
  {X Y A B C D S M R : Finset ι} {x y f i : ι} {p U W : Finset ℕ}
variable {H : Board ι r k j}
variable {E : ι → System}

lemma Board.Indep.inside (u : H.Indep M) (w : H.Wide M) (p : verts E = H.pt)
    (a : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i)) (hk : 2 ≤ k)
    {S : System} (s : S ⊆ M.biUnion E) (t : Tight S) (l : S.card ≤ k) :
    ∃ i ∈ M, S ⊆ E i := by
  obtain ⟨C,d,A,n,z,e,_,parts,eq,keep⟩ := ((w.pile p a).localize hk s t.1 l).2 t
  by_cases g : C.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp g
    rw [singleton_biUnion] at e
    rw [e]
    exact ⟨i,d (mem_singleton_self _),(parts i (mem_singleton_self _)).1⟩
  have two : 2 ≤ C.card := by have := card_pos.mpr n; omega
  rw [p] at eq keep
  obtain ⟨x,hx,y,hy,ne,meet⟩ := u.contact w d (z.trans l) two eq
  have paid : ∀ i ∈ C, ∀ m ∈ C, i ≠ m → (H.pt i ∩ H.pt m).card = 2 →
      H.pt i ∩ H.pt m ∈ H.pay i := by
    intro i b m c q r
    have sub : H.pt i ∩ H.pt m ⊆ H.pt i ∩ (C.erase i).biUnion H.pt :=
      inter_subset_inter Subset.rfl
        (fun _ y => mem_biUnion.mpr ⟨m,mem_erase.mpr ⟨Ne.symm q,c⟩,y⟩)
    obtain ⟨s,t,l⟩ := parts i b
    exact (a _ (d b)).paid _ s t l l (mem_powersetCard.mpr ⟨sub.trans (keep i b),r⟩)
  have left := paid x hx y hy ne meet
  have right := paid y hy x hx ne.symm (by rwa [inter_comm])
  rw [inter_comm] at right
  exact (disjoint_left.mp (u x (d hx)).1 left
    (paidMem (mem_erase.mpr ⟨ne.symm,d hy⟩) right)).elim

lemma Board.Indep.merge (u : H.Indep M) (w : H.Wide M) (p : verts E = H.pt)
    (a : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i)) (hk : 2 ≤ k)
    (v : ∀ i ∈ M, Adm k (E i)) : Adm k (M.biUnion E) := by
  refine ⟨?_,fun S s n l => ?_⟩
  · intro e h
    obtain ⟨i,y,z⟩ := mem_biUnion.mp h
    exact (v i y).1 e z
  have lo := ((w.pile p a).localize hk s n l).1
  refine ⟨lo,fun e => ?_⟩
  by_contra! h
  obtain ⟨i,y,z⟩ := u.inside w p a hk s ⟨n,by omega⟩ l
  exact h.not_ge (((v i y).2 S z n l).2 e)

end
end BES.Greedy
end

-- EvenBES/LiftScale.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}
variable {E L : ℕ → System} {I U J : Finset ℕ} {p a x c δ : ℝ}

structure Scale (r k b N : ℕ) (δ c x a p : ℝ) : Prop where
  lN : 1 ≤ N
  room : r*k+2 ≤ N
  lp : p ≤ 1
  hp : 0 ≤ p
  hx : 0 < x
  lx : x ≤ 1
  hc : 0 < c
  ha : 0 ≤ a
  coeff : δ*c = ((r+2:ℕ):ℝ)^2+3
  e : a*x^b = c*x
  pin : p*(N:ℝ)^r = a
  first : δ*poolCost (r+2) r k 1 a ≤ x*N
  second : δ*poolCost (r+2) r k 2 c*x ≤ 1

theorem chooseScale (u : 1 ≤ r) (h : 0 < δ) (k b : ℕ) :
    ∃ (N : ℕ) (c x a p : ℝ), Scale r k b N δ c x a p := by
  let c := (((r+2:ℕ):ℝ)^2+3)/δ
  have hc : 0 < c := by unfold c; positivity
  let z := δ*poolCost (r+2) r k 2 c
  have hz : 0 ≤ z := mul_nonneg h.le (poolNonneg _ _ _ _ hc.le)
  let x := 1/(z+1)
  have hx : 0 < x := by unfold x; positivity
  have lx : x ≤ 1 := (div_le_iff₀ (by linarith : 0 < z+1)).mpr (by linarith)
  let a := c*x/x^b
  have ha : 0 < a := by unfold a; positivity
  let y := δ*poolCost (r+2) r k 1 a
  obtain ⟨N,l⟩ := exists_nat_gt (max (max (y/x) a) ((r*k+2:ℕ):ℝ))
  obtain ⟨w,v⟩ := max_lt_iff.mp l
  obtain ⟨d,f⟩ := max_lt_iff.mp w
  have n : r*k+2 < N := by exact_mod_cast v
  have np : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have m : a ≤ (N:ℝ)^r := f.le.trans (by simpa using pow_le_pow_right₀ np u)
  refine ⟨N,c,x,a,a/(N:ℝ)^r,by omega,by omega,?_,by positivity,hx,lx,hc,ha.le,?_,?_,?_,?_,?_⟩
  · exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^r)).mpr (by simpa using m)
  · unfold c; field_simp
  · exact div_mul_cancel₀ _ (by positivity)
  · exact div_mul_cancel₀ _ (by positivity)
  · rw [mul_comm x]
    exact ((div_lt_iff₀ hx).mp d).le
  change z*(1/(z+1)) ≤ 1
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < z+1)]
  linarith

lemma Scale.gain (g : Scale r k b N δ c x a p) (h : 0 < δ)
    {M H : ℕ} {cost : ℝ} (size : M = N^(r+2)) (area : H ≤ ((r+2)*N)^2)
    (err : cost ≤ poolCost (r+2) r k 1 a*N + poolCost (r+2) r k 2 c*x^2*(N:ℝ)^2) :
    (H:ℝ)*x + δ*cost < δ*(M*(p*x^b)) := by
  have np : 0 < (N:ℝ) := by exact_mod_cast g.lN
  have hx := g.hx
  have ar : (H:ℝ) ≤ ((r+2:ℕ):ℝ)^2*(N:ℝ)^2 := by
    rw [mul_pow] at area
    exact_mod_cast area
  have e1 := mul_le_mul_of_nonneg_right ar hx.le
  have e2 := mul_le_mul_of_nonneg_left err h.le
  have e3 := mul_le_mul_of_nonneg_right g.first np.le
  have e4 := mul_le_mul_of_nonneg_right g.second (show 0 ≤ x*(N:ℝ)^2 by positivity)
  have eg : δ*(M*(p*x^b)) = (((r+2:ℕ):ℝ)^2+3)*x*(N:ℝ)^2 := by
    rw [size,Nat.cast_pow,pow_add,← g.coeff,mul_assoc δ c x,← g.e,← g.pin]
    ring
  rw [eg]
  linarith [show 0 < x*(N:ℝ)^2 by positivity]

end
end BES.Construct
end

-- EvenBES/Profitable.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}
variable {E L : ℕ → System} {I U J : Finset ℕ} {p a x c δ : ℝ}

lemma Transversals.saving (t : Transversals I U E L N (r+2) b)
    (g : Scale r k b N δ c x a p) (h : 0 < δ) :
    ∃ M ⊆ I, ((M.biUnion (unpaid E L)).card:ℝ) + δ*(failures k E L M).card < δ*M.card := by
  have room : r*k+2 ≤ U.card := by
    rw [t.room]
    exact g.room.trans (by rw [add_mul];omega)
  have cost := t.total g.lN room g.hx g.lx g.hc g.ha g.e g.pin
  have area : (U.powersetCard 2).card ≤ ((r+2)*N)^2 := by
    rw [card_powersetCard,t.room]
    exact Nat.choose_le_pow _ _
  have sub : ∀ i ∈ I, unpaid E L i ⊆ U.powersetCard 2 := by
    intro i m e v
    obtain ⟨w,l⟩ := mem_powersetCard.mp (mem_sdiff.mp v).1
    exact mem_powersetCard.mpr ⟨w.trans (t.sub _ m),l⟩
  have dsub : ∀ J ∈ failures k E L I, J ⊆ I := fun _ m => mem_powerset.mp (mem_filter.mp m).1
  obtain ⟨M,m,w⟩ := pickSaving sub t.debts dsub g.hx.le g.lx g.hp g.lp
    (g.gain h t.size area cost)
  have e : failures k E L M = (failures k E L I).filter (· ⊆ M) := by
    ext S
    simp only [failures,mem_filter,mem_powerset]
    exact ⟨fun ⟨j,y⟩ => ⟨⟨j.trans m,y⟩,j⟩,fun ⟨⟨_,y⟩,j⟩ => ⟨j,y⟩⟩
  exact ⟨M,m,by rwa [e]⟩

theorem profitableCopies (v : Valid k d β F P) (h : 0 < δ) :
    ∃ (I : Finset ℕ) (E L : ℕ → System),
    (∀ i ∈ I, Valid k d β (E i) (L i)) ∧ (∀ i ∈ I, (E i).card = F.card) ∧
    (∀ i ∈ I, (L i).card = P.card) ∧
    ((I.biUnion (unpaid E L)).card:ℝ) + δ*(failures k E L I).card < δ*I.card ∧
    (Adm k F → ∀ i ∈ I, Adm k (E i)) := by
  obtain ⟨e,u⟩ := v.ne
  have s : 3 ≤ (V F).card := (v.triple _ u).ge.trans (card_le_card (Block.edgeV u))
  let r := (V F).card - 2
  have l : 1 ≤ r := by unfold r;omega
  have y : (V F).card = r+2 := by unfold r;omega
  obtain ⟨N,c,x,a,p,g⟩ := chooseScale l h k ((V F).powersetCard 2 \ P).card
  obtain ⟨M,W,C,R,t,z,j,f,H⟩ := transversals v g.lN
  rw [y] at t
  obtain ⟨K,m,w⟩ := t.saving g h
  exact ⟨K,C,R,fun i q => z i (m q),fun i q => j i (m q),fun i q => f i (m q),w,
    fun A i q => H A i (m q)⟩

theorem profitable (k d : ℕ) : Profitable k d := by
  intro β _ F P v δ h
  obtain ⟨I,E,L,u,x,y,z,_⟩ := profitableCopies v h
  exact ⟨I,E,L,u,x,y,z⟩

theorem lemma32 (hk : 2 ≤ k) (d : ℕ) : Lift k d :=
  lifting hk (sampleByDeletion (profitable k d))

end
end BES.Construct
end

-- EvenBES/PackLift.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

lemma halfValid (a : Adm k F) (z : F.Nonempty) :
    Valid k 1 (k/2) F (pairs F (k/2)) := by
  refine ⟨a.1,z,?_,fun S s n l => (a.2 S s n l).1,fun _ _ _ _ _ => one_dvd _,?_⟩
  · intro p m
    obtain ⟨s,t⟩ := mem_powersetCard.mp (mem_filter.mp m).1
    exact ⟨t,s⟩
  intro S s t _ l p m
  obtain ⟨u,c⟩ := mem_powersetCard.mp m
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨u.trans (monoV s),c⟩,
    S.card,l,c,S,s,t,rfl,u⟩

lemma upgraded {α : Type} [DecidableEq α] {M : Finset α} {E L : α → System}
    (hk : 2 ≤ k) (b : Batch k 1 (k/2) M E L) (n : M.Nonempty)
    (a : ∀ i ∈ M, Adm k (E i)) :
    Adm k (M.biUnion E) ∧ Valid k 1 k (M.biUnion E) (M.biUnion (shadowAll E)) := by
  have v := b.validWith hk (.inr rfl) n
  refine ⟨⟨v.triple,fun S s ne l => ?_⟩,v.triple,v.ne,v.pair,v.sparse,v.divides,?_⟩
  · have low := v.sparse S s ne l
    refine ⟨low,fun eq => ?_⟩
    by_contra! high
    obtain ⟨i,m,t⟩ := (b.inside hk (.inr rfl) s ⟨ne,by omega⟩ l).2 (by omega)
    exact high.not_ge (((a i m).2 S t ne l).2 eq)
  exact fun S s t l _ => v.paid S s t l (by omega)

theorem liftHalf (hk : 2 ≤ k) (a : Adm k F) (v : Valid k 1 (k/2) F P)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ G Q : System, Adm k G ∧ Valid k 1 k G Q ∧ ratio F P - ε ≤ ratio G Q := by
  have e : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr v.ne
  let δ := ε/F.card
  have dp : 0 < δ := div_pos ep e
  obtain ⟨M,C,R,h,t,u,c,A⟩ := profitableCopies v dp
  obtain ⟨N,s,l,g⟩ := deletion h
  have x : (M.card:ℝ) ≤ (N.card:ℝ) + (failures k C R M).card := by exact_mod_cast l
  have y := mul_le_mul_of_nonneg_left x dp.le
  have z : ((N.biUnion (unpaid C R)).card:ℝ) ≤ ((M.biUnion (unpaid C R)).card:ℝ) := by
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left (unpaid C R) s)
  have ne : N.Nonempty := by
    by_contra! bad
    rw [bad,card_empty,Nat.cast_zero] at y
    linarith [Nat.cast_nonneg (α:=ℝ) (M.biUnion (unpaid C R)).card]
  obtain ⟨adm,w⟩ := upgraded hk g ne (fun i m => A a i (s m))
  obtain ⟨eq,b⟩ := g.cost hk (e:=F.card) (j:=P.card) (fun i m => t i (s m)) (fun i m => u i (s m))
  have d : ((N.biUnion (shadowAll C)).card:ℝ) ≤
      (N.card:ℝ)*P.card + ((N.biUnion (unpaid C R)).card:ℝ) := by exact_mod_cast b
  have loss : ((N.biUnion (unpaid C R)).card:ℝ) ≤ δ*N.card := by linarith
  refine ⟨_,_,adm,w,compareRate (m:=(N.card:ℝ)) ep e ?_ ?_ ?_ ?_ (d.trans (add_le_add_right loss _))⟩
  · exact_mod_cast (show 1 ≤ P.card from paidPosOne v hk (by omega))
  · exact_mod_cast card_pos.mpr ne
  · exact_mod_cast paidPos w hk hk
  exact_mod_cast eq

end
end BES.Construct
end

-- EvenBES/PackDense.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Greedy Filter Topology

def Dense (k : ℕ) (t : ℝ) := ∀ b < t, ∀ᶠ n in atTop, b < admDensity k n

lemma embedCard {H : System} (l : 1 ≤ n) (a : Adm k H) (v : V H ⊆ range n) :
    H.card ≤ extremum n (Adm k) := by
  let f : ℕ → Fin n := fun x => if h : x < n then ⟨x,h⟩ else ⟨0,l⟩
  have h : Set.InjOn f (V H) := by
    intro x h y t e
    simpa [f,mem_range.mp (v h),mem_range.mp (v t)] using congrArg Fin.val e
  have s : warp f H ⊆ (univ : Finset (Fin n)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  have m : warp f H ∈ systems n (Adm k) :=
    mem_filter.mpr ⟨mem_powerset.mpr s,warpAdm h a⟩
  rw [← warpCard h]
  exact Finset.le_sup m

lemma mergeCopies (hk : 2 ≤ k) (a : Adm k F) (v : Valid k 1 k F P)
    (m : Mold (V F) P r) (l : 1 ≤ n) {M : Finset (Copy (V F) n)}
    (u : (m.board k n).Indep M) (w : (m.board k n).Wide M) :
    M.card*F.card ≤ extremum n (Adm k) := by
  let H := m.board k n
  let E : Copy (V F) n → System := fun i => warp (label i) F
  have p : verts E = H.pt := funext (fun _ => warpV _ _)
  have q : ∀ i ∈ M, Valid k 1 k (E i) (H.pay i) := fun i _ => warpValid (labelInj i) v
  have adm := u.merge w p q hk (fun i _ => warpAdm (labelInj i).injOn a)
  have s : V (M.biUnion E) ⊆ range n := by
    intro x hx
    obtain ⟨e,g,t⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,z⟩ := mem_biUnion.mp g
    have y : x ∈ verts E i := Block.edgeV z t
    rw [p] at y
    exact labelLoc i y
  have c : ∀ i ∈ M, (E i).card = F.card := fun i _ => warpCard (labelInj i).injOn
  have e := embedCard l adm s
  rwa [card_biUnion ((w.pile p q).sep hk),sum_congr rfl c,sum_const,smul_eq_mul] at e

theorem packCovered (hk : 2 ≤ k) (a : Adm k F) (v : Valid k 1 k F P) :
    Dense k (ratio F P/2) := by
  obtain ⟨e,t⟩ := v.ne
  have z : 3 ≤ (V F).card := (v.triple _ t).ge.trans (card_le_card (Block.edgeV t))
  let r := (V F).card - 2
  have m : Mold (V F) P r := by
    refine ⟨by unfold r;omega,by unfold r;omega,paidPos v hk hk,?_⟩
    exact fun p h => mem_powersetCard.mpr ⟨(v.pair p h).2,(v.pair p h).1⟩
  have ep : 0 < (F.card:ℝ) := by exact_mod_cast card_pos.mpr v.ne
  have jp : 0 < (P.card:ℝ) := by exact_mod_cast paidPos v hk hk
  intro b l
  have pos : max 0 (b/F.card) < target P.card := by
    rw [max_lt_iff,target,div_lt_iff₀ ep]
    constructor
    · positivity
    unfold ratio at l
    rw [div_mul_eq_mul_div, one_mul, mul_comm (2 : ℝ), div_mul_eq_div_div]
    exact l
  obtain ⟨c,u,y⟩ := exists_between pos
  have cp := lt_of_le_of_lt (le_max_left _ _) u
  have x := (div_lt_iff₀ ep).mp (lt_of_le_of_lt (le_max_right _ _) u)
  filter_upwards [eventually_ge_atTop 1,m.pack hk cp y] with n hn h
  obtain ⟨M,i,w,g⟩ := h
  have d : (M.card:ℝ)*F.card ≤ (extremum n (Adm k):ℝ) := by
    exact_mod_cast mergeCopies hk a v m hn i w
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [admDensity,lt_div_iff₀ (pow_pos np 2)]
  exact (mul_lt_mul_of_pos_right x (pow_pos np 2)).trans
    (by rw [mul_right_comm];exact (mul_lt_mul_of_pos_right g ep).trans_le d)

end
end BES.Construct
end

-- EvenBES/PackAll.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

lemma admLe (hk : 1 ≤ k) (n : ℕ) : admDensity k n ≤ density k n := by
  have l : extremum n (Adm k) ≤ extremum n (Avoid k) := by
    apply Finset.sup_le
    intro G m
    obtain ⟨s,a⟩ := mem_filter.mp m
    exact Finset.le_sup (show G ∈ systems n (Avoid k) from
      mem_filter.mpr ⟨s,avoid_of_adm a hk⟩)
  exact div_le_div_of_nonneg_right (by exact_mod_cast l) (sq_nonneg _)

theorem packAdmissible (hk : 2 ≤ k) (a : Adm k F) (z : F.Nonempty) :
    Dense k ((F.card:ℝ)/(2*((pairs F (k/2)).card:ℝ))) := by
  have v := halfValid a z
  intro b hb
  have l : b < ratio F (pairs F (k/2))/2 := by
    unfold ratio
    rwa [← div_mul_eq_div_div,mul_comm]
  obtain ⟨G,Q,y,u,c⟩ := liftHalf hk a v (sub_pos.mpr l)
  exact packCovered hk y u b (by linarith)

theorem packAll (hk : 2 ≤ k) : PackAll k := by
  intro F a z b hb
  exact (packAdmissible hk a z b hb).mono fun n h => h.trans_le (admLe (by omega) n)

end
end BES.Construct
end

-- EvenBES/PackBound.lean
section
namespace BES.Construct
open Finset Seeds
open scoped Classical
noncomputable section
variable {k d β n m r q b s N : ℕ} {F P G : System}

open Filter Topology

open Block

lemma admNil {α : Type} [DecidableEq α] (k : ℕ) : Adm k (∅ : Fam α) := by
  refine ⟨by simp [Triple],fun S s n => ?_⟩
  obtain ⟨e,h⟩ := n
  exact (notMem_empty _ (s h)).elim

end
end BES.Construct
end

namespace BES
open Finset Filter Topology Construct Seeds

theorem upperEight {α : Type} [DecidableEq α] (G : Fam α) (a : Adm 8 G) :
    (G.card : ℝ) ≤ 3 / 16 * (V G).card ^ 2 := by
  have h : 8 * G.card ≤ 3 * (V G).card.choose 2 := by
    have := theorem51 a le_rfl (by decide)
    have := pcount G (8 / 2)
    omega
  have r : 2 * (V G).card.choose 2 ≤ (V G).card ^ 2 := by
    rw [Nat.choose_two_right, pow_two]
    have := Nat.mul_le_mul_left (V G).card (Nat.sub_le (V G).card 1)
    omega
  have t : 16 * (G.card : ℝ) ≤ 3 * ((V G).card : ℝ) ^ 2 := by
    exact_mod_cast (show 16 * G.card ≤ 3 * (V G).card ^ 2 by omega)
  linarith

theorem limitEight : Tendsto (density 8) atTop (𝓝 (3 / 16)) := by
  apply tendsto_order.mpr
  constructor
  · have h := liftLower (k := 8) (by decide) (by decide : ¬ 3 ∣ 8)
      (packAll (by decide)) (lemma32 (by decide) 3)
      (sound three.1 (by rw [three.2.1]; decide))
    norm_num [ratio, three.2.1, three.2.2] at h
    exact h
  · exact fun _ => eventuallyFrom (fun _ => envelopeFrom (by decide) (by norm_num) upperEight)

open OMA.S_arxiv_2506_01739

theorem countEight (n : ℕ) : extremalCount n = extremum n (Avoid 8) := by
  obtain ⟨H,h,e,maxH⟩ := attains (avoid_of_adm (admNil (α := Fin n) 8) (by decide))
  rw [← e]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨H,h.1,?_,rfl⟩
    intro S s t
    have a := h.2 S s t
    rw [t] at a
    exact a
  · rintro _ ⟨E,u,v,rfl⟩
    refine maxH E ⟨u,?_⟩
    intro S s t
    rw [t]
    exact v S s t
end BES

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_01739.main := by
  simp only [BES.countEight]
  exact BES.limitEight
