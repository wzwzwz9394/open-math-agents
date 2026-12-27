import OMAStatements.S_loose_triangle_clique_sharp_logarithmic_factor
import Mathlib

/-!
# Loose triangles versus cliques: the upper bound with a logarithmic saving

This file is a flattened, trimmed adaptation for Lean 4.33.1 / Mathlib v4.33.1 of an existing
openly licensed formalization. The mathematics and nearly all of the Lean text are not ours.

* Repository: https://github.com/methuku-git-hub/loose-triangle-ramsey-lean
* Commit: 677bb4873baac7cc44f8352b654ed6f9a418094e
* Paths: LooseRamsey/Structure.lean, Available.lean, Potential.lean, Rounding.lean,
  Addition.lean, Removal.lean, Marking.lean, Selection.lean, Upper.lean (all in LooseRamsey/),
  and the lemma of_independent from StatementReview.lean
* Licence: Apache License 2.0 (http://www.apache.org/licenses/LICENSE-2.0)
* Formalization author as named by the repository: Abhishek Methuku. Its formalization.yaml states
  that he directed the work and that OpenAI Codex developed and checked the Lean proofs.
* Paper formalized, as named by the repository: Ayush Basu, Abhishek Dhawan, Bowen Li and
  Abhishek Methuku, Ramsey numbers of loose triangles versus cliques (manuscript, December 2026).
  An arXiv paper with the same title, by Basu, Dhawan and Methuku, is arXiv:2611.16957; we did not
  check whether its current version contains the bound proved here.

Changes from the source: the nine modules are joined into one file, one section per block; module
keywords and file-wide options are removed; three lemma names are replaced by their Mathlib v4.33.1
counterparts (ite_eq_left, ite_eq_right and prod_le_one₀); the 3-graph sampling and
degree corollaries, which the upper bound does not use, are left out; the last section, which
connects the upper bound to the statement of this problem, is new.
-/

/-! ## Source module Structure.lean -/

/-!
# Reduction to bounded codegrees and the two edge counts
-/

noncomputable section
open Finset
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

abbrev Family (V : Type) := Finset (Finset V)

def Loose (a b c : Finset V) : Prop :=
  (a ∩ b).card = 1 ∧ (a ∩ c).card = 1 ∧ (b ∩ c).card = 1 ∧ a ∩ b ∩ c = ∅

def Free (H : Family V) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, ¬ Loose a b c

def Indept (H : Family V) (I : Finset V) : Prop := ∀ e ∈ H, ¬ e ⊆ I
def Bounded (H : Family V) (t : ℕ) : Prop := ∀ I, Indept H I → I.card ≤ t
def Rank (H : Family V) (r : ℕ) : Prop := ∀ e ∈ H, 3 ≤ e.card ∧ e.card ≤ r
def Expand (H : Family V) (r : ℕ) (X : Finset V) : Prop :=
  ∀ Y : Finset V, Y.card ≤ 2*r → Disjoint X Y → ∃ e ∈ H, X ⊆ e ∧ Disjoint e Y

def through (H : Family V) (X : Finset V) := H.filter (X ⊆ ·)

variable {H : Family V} {a b c : Finset V}

lemma exEdge (h : a ∈ H) : Expand H r a := fun _ _ d => ⟨a,h,Subset.rfl,d⟩

lemma exAvoid (h : Expand H r a) (hb : b.card ≤ r) (hc : c.card ≤ r) :
    ∃ e ∈ H, a ⊆ e ∧ e ∩ b = a ∩ b ∧ e ∩ c = a ∩ c := by
  have small : ((b ∪ c) \ a).card ≤ 2*r :=
    (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (by omega))
  obtain ⟨e,he,s,d⟩ := h _ small (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx))
  have aux (x : V) (hx : x ∈ e) (hy : x ∈ b ∨ x ∈ c) : x ∈ a := by
    by_contra hn
    exact disjoint_left.mp d hx (mem_sdiff.mpr ⟨mem_union.mpr hy,hn⟩)
  refine ⟨e,he,s,?_,?_⟩
  · ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨aux x h.1 (.inl h.2),h.2⟩,fun h => ⟨s h.1,h.2⟩⟩
  · ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨aux x h.1 (.inr h.2),h.2⟩,fun h => ⟨s h.1,h.2⟩⟩

lemma exSize (ra : Rank H r) (h : Expand H r a) : a.card ≤ r := by
  obtain ⟨e,he,s,_⟩ := h ∅ (by simp) (by simp)
  exact (card_le_card s).trans (ra _ he).2

lemma exFree (ra : Rank H r) (fr : Free H) (ha : Expand H r a) (hb : Expand H r b)
    (hc : Expand H r c) : ¬ Loose a b c := by
  obtain ⟨e,he,_,eb,ec⟩ := exAvoid ha (exSize ra hb) (exSize ra hc)
  obtain ⟨f,hf,_,fe,fc⟩ := exAvoid hb (ra _ he).2 (exSize ra hc)
  obtain ⟨g,hg,_,ge,gf⟩ := exAvoid hc (ra _ he).2 (ra _ hf).2
  have ef : e ∩ f = a ∩ b := by rw [inter_comm,fe,inter_comm,eb]
  have eg : e ∩ g = a ∩ c := by rw [inter_comm,ge,inter_comm,ec]
  have fg : f ∩ g = b ∩ c := by rw [inter_comm,gf,inter_comm,fc]
  have tr : e ∩ f ∩ g = a ∩ b ∩ c := by
    rw [show e ∩ f ∩ g = (e ∩ f) ∩ (e ∩ g) by ext; simp; tauto,ef,eg]
    ext; simp; tauto
  intro h
  apply fr e he f hf g hg
  unfold Loose
  rw [tr,ef,eg,fg]
  exact h

structure Sparse (H : Family V) (r K : ℕ) : Prop where
  r3 : 3 ≤ r
  k1 : 1 ≤ K
  rank : Rank H r
  free : Free H
  code : ∀ P : Finset V, P.card = 2 → ¬Expand H r P → (through H P).card ≤ K

lemma minimal {α : Type} (f : α → ℕ) (P : α → Prop) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have hex : ∃ k, ∃ x, P x ∧ f x = k := h.elim
    (fun x hx => ⟨f x,x,hx,rfl⟩)
  obtain ⟨x,hx,he⟩ := Nat.find_spec hex
  exact ⟨x,hx,fun y hy => he.le.trans (Nat.find_min' hex ⟨y,hy,rfl⟩)⟩
end LooseRamsey
end

noncomputable section
open Finset
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

/-- Count through a cover. The indexing family is allowed to overlap. -/
lemma byCover {X Y : Type} [DecidableEq X] (S : Finset X) (T : Finset Y)
    (B : Y → Finset X) (k : ℕ) (cover : ∀ x ∈ S, ∃ y ∈ T, x ∈ B y)
    (size : ∀ y ∈ T, (B y).card ≤ k) : S.card ≤ T.card*k := by
  have h : S ⊆ T.biUnion B := fun x hx => mem_biUnion.mpr (cover x hx)
  exact (card_le_card h).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul T (fun y => (B y).card) k size).trans_eq (smul_eq_mul _ _)))

def Reduced (H : Family V) (r : ℕ) := ∀ e ∈ H, ∀ X : Finset V,
    X ⊆ e → 3 ≤ X.card → Expand H r X → e = X

lemma reduce (ra : Rank H r) (fr : Free H) (bd : Bounded H t) :
    ∃ G : Family V, Rank G r ∧ Free G ∧ Bounded G t ∧ Reduced G r := by
  obtain ⟨G,⟨a,f,b⟩,opt⟩ := minimal (fun G : Family V => ∑ e ∈ G, e.card)
    (fun G => Rank G r ∧ Free G ∧ Bounded G t) ⟨H,ra,fr,bd⟩
  refine ⟨G,a,f,b,?_⟩
  intro e he X sub lo ex
  let J := insert X (G.erase e)
  have alt (z : Finset V) (hz : z ∈ J) : z = X ∨ z ∈ G :=
    (mem_insert.mp hz).imp_right (fun h => (mem_erase.mp h).2)
  have em (z : Finset V) (hz : z ∈ J) : Expand G r z :=
    (alt z hz).elim (fun h => h.symm ▸ ex) exEdge
  have m := opt J ⟨fun z hz => (alt z hz).elim (fun h => h.symm ▸
      (show 3 ≤ X.card ∧ X.card ≤ r from ⟨lo,exSize a ex⟩)) (a z),
    fun u hu v hv w hw => exFree a f (em u hu) (em v hv) (em w hw),by
      intro S hs
      apply b
      intro z hz sz
      by_cases h : z = e
      · exact hs X (mem_insert_self _ _) (sub.trans (h ▸ sz))
      exact hs z (mem_insert_of_mem (mem_erase.mpr ⟨h,hz⟩)) sz⟩
  apply (eq_of_subset_of_card_le sub ?_).symm
  change (∑ u ∈ G, u.card) ≤ ∑ u ∈ insert X (G.erase e), u.card at m
  have sum := sum_erase_add G (fun u => u.card) he
  by_cases hx : X ∈ G.erase e
  · rw [insert_eq_of_mem hx] at m
    omega
  rw [sum_insert hx] at m
  omega

lemma reduceCount (ra : Rank H r) (red : Reduced H r) (d : ℕ) (X : Finset V)
    (dep : r ≤ X.card + d) (xs : 2 ≤ X.card) (h : 3 ≤ X.card ∨ ¬ Expand H r X) :
    (through H X).card ≤ (2*r+1)^d := by
  induction d generalizing X with
  | zero =>
    rw [pow_zero,card_le_one]
    have eq (e : Finset V) (he : e ∈ through H X) : X = e :=
      eq_of_subset_of_card_le (mem_filter.mp he).2 ((ra e (mem_filter.mp he).1).2.trans (by omega))
    exact fun u hu v hv => (eq u hu).symm.trans (eq v hv)
  | succ d ih =>
    by_cases ex : Expand H r X
    · have eq (e : Finset V) (he : e ∈ through H X) : e = X :=
        red e (mem_filter.mp he).1 X (mem_filter.mp he).2 (h.resolve_right (not_not.mpr ex)) ex
      exact (card_le_one.mpr (fun u hu v hv => (eq u hu).trans (eq v hv).symm)).trans
        (Nat.one_le_pow _ _ (by omega))
    unfold Expand at ex
    push Not at ex
    obtain ⟨Y,ys,ds,hit⟩ := ex
    rw [pow_succ',Nat.add_mul,one_mul]
    refine le_trans (byCover (through H X) Y (fun y => through H (insert y X)) ((2*r+1)^d)
      ?_ ?_) ((Nat.mul_le_mul_right _ ys).trans (Nat.le_add_right _ _))
    · intro e he
      obtain ⟨hg,s⟩ := mem_filter.mp he
      obtain ⟨y,hy,ey⟩ := not_disjoint_iff.mp (hit e hg s)
      exact ⟨y,ey,mem_filter.mpr ⟨hg,insert_subset_iff.mpr ⟨hy,s⟩⟩⟩
    · intro y hy
      have yy := card_insert_of_notMem (disjoint_left.mp ds.symm hy)
      exact ih (insert y X) (by omega) (by omega) (Or.inl (by omega))

def boundK (r : ℕ) := (2*r+1)^r

theorem compressed (r3 : 3 ≤ r) (ra : Rank H r) (fr : Free H) (bd : Bounded H t) :
    ∃ G : Family V, Sparse G r (boundK r) ∧ Bounded G t := by
  obtain ⟨G,a,f,b,red⟩ := reduce ra fr bd
  exact ⟨G,⟨r3,Nat.one_le_pow _ _ (by omega),a,f,fun P hp ne =>
    reduceCount a red r P (by omega) (by omega) (.inr ne)⟩,b⟩
end LooseRamsey
end

noncomputable section
open Finset
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

lemma twoArms {x y v : V} {e : Finset V} (vx : v ∉ e) (hx : x ∈ e) (hy : y ∈ e)
    (ne : x ≠ y) : Loose {v,x} {v,y} e := by
  have xv : x ≠ v := fun eq => vx (eq ▸ hx)
  have yv : y ≠ v := fun eq => vx (eq ▸ hy)
  have aa : ({v,x} : Finset V) ∩ {v,y} = {v} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have bb : ({v,x} : Finset V) ∩ e = {x} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have cc : ({v,y} : Finset V) ∩ e = {y} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have dd : ({v} : Finset V) ∩ e = ∅ := by simp [vx]
  unfold Loose
  rw [aa,bb,cc,dd]
  simp

lemma spoke {x x' y y' v : V} {e : Finset V} (ve : v ∉ e)
    (hx : x ∈ e) (hx' : x' ∈ e) (ne : x ≠ x')
    (hy : y ∉ e) (hy' : y' ∉ e) (ny : y ≠ y') :
    Loose {v,x,y} {v,x',y'} e := by
  have aa : ({v,x,y} : Finset V) ∩ {v,x',y'} = {v} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have bb : ({v,x,y} : Finset V) ∩ e = {x} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have cc : ({v,x',y'} : Finset V) ∩ e = {x'} := by
    ext z; simp only [mem_inter,mem_insert,mem_singleton]; grind
  have dd : ({v} : Finset V) ∩ e = ∅ := by simp [ve]
  unfold Loose
  rw [aa,bb,cc,dd]
  simp

lemma oneLight (sp : Sparse H r K) {x y z : V} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    ¬ Expand H r {x,y} ∨ ¬ Expand H r {x,z} ∨ ¬ Expand H r {y,z} := by
  by_contra! bad
  exact exFree sp.rank sp.free bad.1 bad.2.1 bad.2.2
    (twoArms (by simp [a,b]) (by simp) (by simp) c)

lemma totalEdges (sp : Sparse H r K) :
    H.card ≤ Fintype.card V * (Fintype.card V * K) := by
  let B (x : V) (y : V) := if x ≠ y ∧ ¬Expand H r {x,y} then through H {x,y} else ∅
  have ok (x y : V) : (B x y).card ≤ K := by
    unfold B
    split
    next h => exact sp.code _ (card_pair h.1) h.2
    next => simp
  have cv (e : Finset V) (he : e ∈ H) : ∃ x ∈ univ, e ∈ univ.biUnion (B x) := by
    have mk (x y : V) (hx : x ∈ e) (hy : y ∈ e) (ne : x ≠ y) (l : ¬Expand H r {x,y}) :
        ∃ x ∈ univ, e ∈ univ.biUnion (B x) := by
      refine ⟨x,mem_univ _,mem_biUnion.mpr ⟨y,mem_univ _,?_⟩⟩
      simp [B,ne,l,through,he,insert_subset_iff,hx,hy]
    obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := two_lt_card.mp (sp.rank e he).1
    rcases oneLight sp a b c with d|d|d
    · exact mk x y hx hy a d
    · exact mk x z hx hz b d
    · exact mk y z hy hz c d
  rw [← card_univ]
  apply byCover H univ (fun x => univ.biUnion (B x)) _ cv
  intro x _
  exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun y _ => ok x y)).trans_eq
    (smul_eq_mul _ _))

def tips (H : Family V) (r : ℕ) (v : V) := univ.filter (fun x =>
  v ≠ x ∧ ¬Expand H r {v,x} ∧ ∃ y, {v,x,y} ∈ H ∧ Expand H r {v,y} ∧ Expand H r {x,y})

lemma tipInd (sp : Sparse H r K) (v : V) : Indept H (tips H r v) := by
  intro e he s
  obtain ⟨x,hx,z,hz,n⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide) (sp.rank e he).1)
  obtain ⟨_,_,_,y,hy,vy,xy⟩ := mem_filter.mp (s hx)
  obtain ⟨_,_,_,u,hu,vu,zu⟩ := mem_filter.mp (s hz)
  have ve : v ∉ e := fun h => (mem_filter.mp (s h)).2.1 rfl
  have ye : y ∉ e := fun h => (mem_filter.mp (s h)).2.2.1 vy
  have ue : u ∉ e := fun h => (mem_filter.mp (s h)).2.2.1 vu
  by_cases ny : y = u
  · subst u
    rw [pair_comm x y] at xy
    rw [pair_comm z y] at zu
    exact exFree sp.rank sp.free xy zu (exEdge he) (twoArms ye hx hz n)
  exact sp.free _ hy _ hu _ he (spoke ve hx hz n ye ue ny)
end LooseRamsey
end

noncomputable section
open Finset
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

def spokePair (a : V × V) : Finset V := {a.1,a.2}
def rays (H : Family V) (r : ℕ) (v : V) := (univ : Finset (V × V)).filter (fun a =>
  v ≠ a.1 ∧ v ≠ a.2 ∧ a.1 ≠ a.2 ∧ {v,a.1,a.2} ∈ H ∧ ¬Expand H r {v,a.1} ∧ ¬Expand H r {v,a.2})
def separated (M : Finset (V × V)) :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (spokePair a) (spokePair b)

lemma maximalRays (R : Finset (V × V)) :
    ∃ M ⊆ R, separated M ∧ ∀ a ∈ R, ∃ d ∈ M, ¬Disjoint (spokePair a) (spokePair d) := by
  let good := R.powerset.filter separated
  have emp : ∅ ∈ good := by simp [good,separated]
  obtain ⟨M,hm,opt⟩ := exists_max_image good Finset.card ⟨∅,emp⟩
  obtain ⟨s,sep⟩ := mem_filter.mp hm
  refine ⟨M,mem_powerset.mp s,sep,?_⟩
  intro a ha
  by_contra! no
  have an : a ∉ M := fun h => disjoint_left.mp (no a h)
    (show a.1 ∈ spokePair a by simp [spokePair]) (by simp [spokePair])
  have more : separated (insert a M) := by
    intro b hb d hd ne
    rcases mem_insert.mp hb with rfl|u
    · exact no d ((mem_insert.mp hd).resolve_left (Ne.symm ne))
    rcases mem_insert.mp hd with rfl|v
    · exact (no b u).symm
    exact sep _ u _ v ne
  have q := opt (insert a M) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset_iff.mpr ⟨ha,mem_powerset.mp s⟩),more⟩)
  rw [card_insert_of_notMem an] at q
  omega

lemma raySize (v : V) (sp : Sparse H r K) (bd : Bounded H t)
    (M : Finset (V × V)) (s : M ⊆ rays H r v) (sep : separated M) : M.card ≤ t := by
  have a1 (a : V × V) : a.1 ∈ spokePair a := by simp [spokePair]
  have a2 (a : V × V) : a.2 ∈ spokePair a := by simp [spokePair]
  have each (a : V × V) (ha : a ∈ M) := (mem_filter.mp (s ha)).2
  have eq (a : V × V) (ha : a ∈ M) (b : V × V) (hb : b ∈ M) (e : a.1 = b.1) : a = b := by
    by_contra ne
    exact disjoint_left.mp (sep a ha b hb ne) (a1 a) (e.symm ▸ (a1 b))
  have sub : Set.InjOn Prod.fst (↑M : Set (V × V)) := fun _ ha _ hb ee => eq _ ha _ hb ee
  rw [← card_image_of_injOn sub]
  apply bd
  intro e he sube
  have outside (a : V × V) (ha : a ∈ M) : a.2 ∉ e := by
    intro h
    obtain ⟨b,hb,bb⟩ := mem_image.mp (sube h)
    by_cases ab : a = b
    · subst b; exact (each a ha).2.2.1 bb
    exact disjoint_left.mp (sep b hb a ha (Ne.symm ab)) (a1 b) (bb.symm ▸ a2 a)
  have ve : v ∉ e := by
    intro u
    obtain ⟨a,ha,eq⟩ := mem_image.mp (sube u)
    exact (each a ha).1 eq.symm
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (lt_of_lt_of_le (by decide) (sp.rank e he).1)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (sube hx)
  obtain ⟨b,hb,rfl⟩ := mem_image.mp (sube hy)
  have nn : a.2 ≠ b.2 := fun h => disjoint_left.mp
    (sep a ha b hb (fun ab => ne (congrArg Prod.fst ab))) (a2 a) (h.symm ▸ a2 b)
  exact sp.free _ (each a ha).2.2.2.1 _ (each b hb).2.2.2.1 _ he
    (spoke ve hx hy ne (outside a ha) (outside b hb) nn)

lemma pivot (v : V) (sp : Sparse H r K) (bd : Bounded H t) :
    ∃ T : Finset V, T.card ≤ 3*t ∧ (∀ x ∈ T, v ≠ x ∧ ¬Expand H r {v,x}) ∧
      tips H r v ⊆ T ∧ ∀ a ∈ rays H r v, a.1 ∈ T ∨ a.2 ∈ T := by
  obtain ⟨M,s,d,cv⟩ := maximalRays (rays H r v)
  let W := M.biUnion spokePair
  have wc : W.card ≤ M.card * 2 := by
    apply card_biUnion_le.trans
    apply le_trans (sum_le_card_nsmul _ _ 2 ?_) (smul_eq_mul _ _).le
    intro a ha
    exact (card_pair (mem_filter.mp (s ha)).2.2.2.1).le
  let T := tips H r v ∪ W
  refine ⟨T,(card_union_le _ _).trans ?_,?_,subset_union_left,?_⟩
  · have := raySize v sp bd M s d
    have := bd _ (tipInd sp v)
    omega
  · intro x hx
    rcases mem_union.mp hx with t|u
    · exact ⟨(mem_filter.mp t).2.1,(mem_filter.mp t).2.2.1⟩
    obtain ⟨a,ha,hx⟩ := mem_biUnion.mp u
    obtain ⟨_,a1,a2,_,_,l1,l2⟩ := mem_filter.mp (s ha)
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨a1,l1⟩
    obtain rfl := mem_singleton.mp hx
    exact ⟨a2,l2⟩
  · intro a ha
    obtain ⟨b,hb,h⟩ := cv a ha
    obtain ⟨x,hx,xx⟩ := not_disjoint_iff.mp h
    have k : x ∈ T := mem_union_right _ (mem_biUnion.mpr ⟨b,hb,xx⟩)
    rcases mem_insert.mp hx with rfl|hh
    · exact .inl k
    · exact .inr ((mem_singleton.mp hh) ▸ k)
end LooseRamsey
end

noncomputable section
open Finset
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V}

lemma triples (sp : Sparse H r K) (bd : Bounded H t) :
    (H.filter (fun e => e.card = 3)).card ≤ Fintype.card V * (3*t*K) := by
  choose T sz light inc hits using (fun v => pivot v sp bd)
  let B := fun v => (T v).biUnion (fun x => through H {v,x})
  rw [← card_univ]
  apply byCover _ _ B
  · intro e he
    obtain ⟨hg,eq⟩ := mem_filter.mp he
    have mk (v x : V) (hv : v ∈ e) (hx : x ∈ e) (tx : x ∈ T v) :
        ∃ v ∈ univ, e ∈ B v := by
      refine ⟨v,mem_univ _,mem_biUnion.mpr ⟨x,tx,mem_filter.mpr ⟨hg,?_⟩⟩⟩
      exact insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hx⟩
    have run (v x y : V) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
        (u : e = {v,x,y}) (l : ¬ Expand H r {v,x}) (g : ¬Expand H r {v,y}) :
        ∃ v ∈ univ, e ∈ B v := by
      have ray : (x,y) ∈ rays H r v :=
        mem_filter.mpr ⟨mem_univ _,vx,vy,xy,u ▸ hg,l,g⟩
      rcases hits v _ ray with xx|yy
      · exact mk v x (by simp [u]) (by simp [u]) xx
      · exact mk v y (by simp [u]) (by simp [u]) yy
    have go (v x y : V) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
        (u : e = {v,x,y}) (l : ¬Expand H r {v,x}) : ∃ v ∈ univ, e ∈ B v := by
      by_cases lv : Expand H r {v,y}
      · by_cases lx : Expand H r {x,y}
        · exact mk v x (by simp [u]) (by simp [u])
            (inc v (mem_filter.mpr ⟨mem_univ _,vx,l,y,u ▸ hg,lv,lx⟩))
        · exact run x v y vx.symm xy vy (u.trans (insert_comm _ _ _))
            (by rwa [pair_comm]) lx
      · exact run v x y vx vy xy u l lv
    obtain ⟨v,x,y,a,b,c,u⟩ := card_eq_three.mp eq
    rcases oneLight sp a b c with l|l|l
    · exact go v x y a b c u l
    · exact go v y x b a c.symm (by rw [u,pair_comm x y]) l
    · exact go x y v c a.symm b.symm (by rw [u,insert_comm v x,pair_comm v y]) l
  · intro v _
    apply le_trans _ (Nat.mul_le_mul_right K (sz v))
    exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ K (fun x hx =>
      sp.code _ (card_pair (light v x hx).1) (light v x hx).2)).trans_eq (smul_eq_mul _ _))

theorem energy (sp : Sparse H r K) (bd : Bounded H t) {p : ℝ} (hp : 0 < p) (h1 : p ≤ 1) :
    (∑ e ∈ H, p^e.card) ≤
      Fintype.card V * (3*(t:ℝ)*K)*p^3 + Fintype.card V * ((Fintype.card V:ℝ)*K)*p^4 := by
  rw [← sum_filter_add_sum_filter_not H (fun e => e.card = 3)]
  apply add_le_add
  · apply le_trans (sum_le_card_nsmul _ _ (p^3) ?_)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast triples sp bd) (by positivity)
    · intro e h
      rw [(mem_filter.mp h).2]
  · apply le_trans (sum_le_card_nsmul _ _ (p^4) ?_)
    · rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans (totalEdges sp)
    · intro e h
      obtain ⟨he,n⟩ := mem_filter.mp h
      have := (sp.rank e he).1
      exact pow_le_pow_of_le_one hp.le h1 (by omega)
end LooseRamsey
end

/-! ## Source module Available.lean -/

/-!
# Available vertices, edge replacement and changes of weight
-/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H : Family V} {A I : Finset V} {C : Family V} {w : V → ℝ} {p b L a : ℝ} {P : Family V} {U : Finset V}

/-- Permitted pairs. Outside P the original codegree is bounded by K. -/
structure Permitted (H P : Family V) (r K : ℕ) : Prop where
  r3 : 3 ≤ r
  kr : r ≤ K
  rank : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r
  pair : ∀ e ∈ P, e.card = 2
  free : Free (H ∪ P)
  code : ∀ e : Finset V, e.card = 2 → e ∉ P → (through H e).card ≤ K

lemma Rank.allowPairs (ra : Rank H r) : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r :=
  fun e he => ⟨(by decide : 2 ≤ 3).trans (ra e he).1, (ra e he).2⟩

/-- We retain only vertices of positive weight and edges supported on them.
A is the set of available vertices, I the selected vertices, C the retained
edges. The cover condition is the invariant needed for independence. -/
structure Legal (H P : Family V) (A I : Finset V) (C : Family V) : Prop where
  dis : Disjoint A I
  live : ∀ e ∈ C, e ⊆ A ∪ I
  low : ∀ e ∈ C, 2 ≤ (e ∩ A).card
  kind : ∀ e ∈ C, e ∈ H ∪ P
  cover : ∀ e ∈ H, e ⊆ A ∪ I → ∃ f ∈ C, f ⊆ e

def wt (w : V → ℝ) (A e : Finset V) := ∏ v ∈ e ∩ A, w v

def adj (A : Finset V) (C : Family V) (x : V) :=
  univ.filter (fun y => x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y})

lemma adjSpec {x y : V} : y ∈ adj A C x ↔ x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y} := by
  simp [adj]

lemma adjMem {x y : V} (h : y ∈ adj A C x) : x ∈ A ∧ y ∈ A := by
  obtain ⟨_,e,_,he⟩ := adjSpec.mp h
  exact ⟨(mem_inter.mp (show x ∈ e ∩ A by rw [he]; simp)).2,
    (mem_inter.mp (show y ∈ e ∩ A by rw [he]; simp)).2⟩

lemma Legal.ind (h : Legal H P A I C) : Indept H I := by
  intro e he sub
  obtain ⟨f,hf,sf⟩ := h.cover e he (sub.trans subset_union_right)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (h.low _ hf))
  exact disjoint_left.mp h.dis (mem_inter.mp hx).2 (sub (sf (mem_inter.mp hx).1))

def keep (C : Family V) (D : Finset V) := C.filter (fun e => Disjoint e D)

lemma sameSup {e D : Finset V} (d : Disjoint e D) : e ∩ (A \ D) = e ∩ A := by
  ext x
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,disjoint_left.mp d h.1⟩⟩

lemma Legal.drop (h : Legal H P A I C) (D : Finset V) :
    Legal H P (A \ D) (I \ D) (keep C D) := by
  refine ⟨h.dis.mono sdiff_subset sdiff_subset,?_,?_,?_,?_⟩
  · intro e he x hx
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    have hn := disjoint_left.mp hd hx
    have := h.live _ hc hx
    simp only [mem_union,mem_sdiff] at *
    tauto
  · intro e he
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    rw [sameSup hd]
    exact h.low e hc
  · exact fun e he => h.kind _ (mem_filter.mp he).1
  · intro e he s
    obtain ⟨f,hf,sf⟩ := h.cover e he (s.trans (union_subset_union sdiff_subset sdiff_subset))
    refine ⟨f,mem_filter.mpr ⟨hf,disjoint_left.mpr ?_⟩,sf⟩
    intro x hx
    have := s (sf hx)
    simp only [mem_union,mem_sdiff] at this
    tauto

lemma Legal.discard (h : Legal H P A I C) {D : Finset V} (hd : D ⊆ A) :
    Legal H P (A \ D) I (keep C D) := by
  have g := h.drop D
  rwa [sdiff_eq_self_of_disjoint (h.dis.symm.mono_right hd)] at g

lemma Legal.remove (h : Legal H P A I C) {s : V} (hs : s ∈ I) :
    Legal H P A (I.erase s) (keep C {s}) := by
  have g := h.drop {s}
  rwa [sdiff_eq_self_of_disjoint (h.dis.mono_right (singleton_subset_iff.mpr hs)),sdiff_singleton_eq_erase] at g

lemma Legal.select (h : Legal H P A I C) {x : V} (hx : x ∈ A) :
    Legal H P ((A \ adj A C x).erase x) (insert x I) (keep C (adj A C x)) := by
  have n : x ∉ adj A C x := fun h => (adjSpec.mp h).1 rfl
  have g := h.discard (D := adj A C x) (fun _ hy => (adjMem hy).2)
  have eq : (A \ adj A C x).erase x ∪ insert x I = (A \ adj A C x) ∪ I := by
    ext y
    by_cases hxy : y = x
    · subst y; simp [hx,n]
    · simp [hxy]
  refine ⟨?_,fun e he => eq.symm ▸ g.live _ he,?_,g.kind,fun e he hsub => g.cover e he (eq ▸ hsub)⟩
  · exact disjoint_left.mpr (fun y hy hi => (mem_insert.mp hi).elim (mem_erase.mp hy).1
      (disjoint_left.mp g.dis (mem_erase.mp hy).2))
  · intro e he
    obtain ⟨hc,hd⟩ := mem_filter.mp he
    rw [inter_erase, sameSup hd]
    by_cases xx : x ∈ e ∩ A
    · by_contra! hh
      have hh2 : ((e ∩ A).erase x).card = 1 := by
        have := h.low e hc
        rw [card_erase_of_mem xx] at hh ⊢
        omega
      obtain ⟨y,hy⟩ := card_eq_one.mp hh2
      have yy : y ∈ (e ∩ A).erase x := by rw [hy]; simp
      have hey : y ∈ e := (mem_inter.mp (mem_erase.mp yy).2).1
      apply disjoint_left.mp hd hey
      exact adjSpec.mpr ⟨(mem_erase.mp yy).1.symm,e,hc,by rw [← hy,insert_erase xx]⟩
    · rw [erase_eq_of_notMem xx]; exact h.low _ hc
def replaceP (C : Family V) (P : Finset V) := insert P (C.filter (fun e => ¬ P ⊆ e))

variable {pairs : Family V}
lemma Legal.replace (h : Legal H pairs A I C) {P : Finset V} (ha : P ⊆ A)
    (hp : P.card = 2) (he : P ∈ pairs) : Legal H pairs A I (replaceP C P) := by
  refine ⟨h.dis,?_,?_,?_,?_⟩
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · exact ha.trans subset_union_left
    · exact h.live e (mem_filter.mp hh).1
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · rw [inter_eq_left.mpr ha,hp]
    · exact h.low e (mem_filter.mp hh).1
  · intro e hm
    rcases mem_insert.mp hm with rfl|hh
    · exact mem_union_right _ he
    · exact h.kind e (mem_filter.mp hh).1
  · intro e hm sub
    obtain ⟨f,hf,s⟩ := h.cover e hm sub
    by_cases g : P ⊆ f
    · exact ⟨P,mem_insert_self _ _,g.trans s⟩
    · exact ⟨f,mem_insert_of_mem (mem_filter.mpr ⟨hf,g⟩),s⟩

def inc (C : Family V) (x : V) := C.filter (x ∈ ·)
def remWt (w : V → ℝ) (A : Finset V) (x : V) (e : Finset V) :=
  ∏ v ∈ (e ∩ A).erase x, w v
def rate (w : V → ℝ) (A : Finset V) (C : Family V) (x : V) :=
  ∑ e ∈ inc C x, remWt w A x e
def pen (w : V → ℝ) (A : Finset V) (C : Family V) := ∑ e ∈ C, wt w A e

lemma wt_nn (hw : 0 ≤ w) (A e : Finset V) : 0 ≤ wt w A e :=
  prod_nonneg (fun i _ => hw i)
lemma rem_nn (hw : 0 ≤ w) (A : Finset V) (x : V) (e : Finset V) :
    0 ≤ remWt w A x e := prod_nonneg (fun i _ => hw i)
lemma rate_nn (hw : 0 ≤ w) (A : Finset V) (C : Family V) (x : V) :
    0 ≤ rate w A C x := sum_nonneg fun _ _ => rem_nn hw _ _ _
lemma pen_nn (hw : 0 ≤ w) (A : Finset V) (C : Family V) :
    0 ≤ pen w A C := sum_nonneg fun _ _ => wt_nn hw _ _

lemma dec_wt {x : V} {e : Finset V} (hx : x ∈ A) (he : x ∈ e) :
    w x * remWt w A x e = wt w A e :=
  mul_prod_erase _ _ (mem_inter.mpr ⟨he,hx⟩)

lemma dec_rate {x : V} (hx : x ∈ A) :
    w x * rate w A C x = pen w A (inc C x) := by
  unfold rate pen
  rw [mul_sum]
  exact sum_congr rfl fun e he => dec_wt hx (mem_filter.mp he).2

lemma legalSize (h : Legal H P A I C) (g : Permitted H P r K)
    {e : Finset V} (he : e ∈ C) : e.card ≤ r := by
  rcases mem_union.mp (h.kind _ he) with f|f
  · exact (g.rank _ f).2
  · rw [g.pair _ f]; exact (by decide : 2 ≤ 3).trans g.r3

lemma lightCount (h : Legal H P A I C) (g : Permitted H P r K)
    {x y : V} (ne : x ≠ y) (lt : {x,y} ∉ P) : (inc (inc C x) y).card ≤ K := by
  apply le_trans _ (g.code _ (card_pair ne) lt)
  apply card_le_card
  intro e he
  obtain ⟨hf,hy⟩ := mem_filter.mp he
  obtain ⟨ec,hx⟩ := mem_filter.mp hf
  have sub : ({x,y} : Finset V) ⊆ e := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  refine mem_filter.mpr ⟨?_,sub⟩
  rcases mem_union.mp (h.kind _ ec) with f|f
  · exact f
  · have eq := eq_of_subset_of_card_le sub ((g.pair e f).trans (card_pair ne).symm).le
    exact (lt (eq.symm ▸ f)).elim

lemma incidence (D : Finset V) (C : Family V) (f : V → Finset V → ℝ) :
    ∑ x ∈ D, ∑ e ∈ inc C x, f x e = ∑ e ∈ C, ∑ x ∈ D ∩ e, f x e := by
  simp only [inc,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_ite_mem _ _ _

lemma countInc (D A : Finset V) (w : V → ℝ) (C : Family V) :
    ∑ x ∈ D, pen w A (inc C x) = ∑ e ∈ C, ((D ∩ e).card:ℝ) * wt w A e := by
  unfold pen
  rw [incidence D C (fun _ e => wt w A e)]
  simp only [sum_const,nsmul_eq_mul]

lemma keep_single (C : Family V) (s : V) : keep C {s} = C.filter (fun e => s ∉ e) := by
  simp [keep]

lemma split_rate (w : V → ℝ) (A : Finset V) (C : Family V) (x s : V) :
    rate w A (inc C s) x + rate w A (keep C {s}) x = rate w A C x := by
  unfold rate
  rw [keep_single]
  have eq (p : Finset V → Prop) [DecidablePred p] :
      inc (C.filter p) x = (inc C x).filter p := by ext; simp [inc,and_comm,and_left_comm]
  rw [show inc C s = C.filter (s ∈ ·) from rfl,eq,eq]
  exact sum_filter_add_sum_filter_not _ (s ∈ ·) _

lemma split_pen (w : V → ℝ) (A : Finset V) (C : Family V) (s : V) :
    pen w A (inc C s) + pen w A (keep C {s}) = pen w A C := by
  rw [keep_single]
  exact sum_filter_add_sum_filter_not _ (s ∈ ·) _

/-- For a set of changes meeting each edge at most once, the change in
the edge sum is exactly the sum of its coordinate changes. -/
lemma pen_diff {D : Finset V} {u : V → ℝ} (hd : D ⊆ A) (same : ∀ x ∉ D, u x = w x)
    (once : ∀ e ∈ C, (D ∩ e).card ≤ 1) :
    pen u A C - pen w A C = ∑ x ∈ D, (u x - w x) * rate w A C x := by
  unfold pen rate
  simp only [mul_sum]
  rw [incidence D C (fun x e => (u x - w x)*remWt w A x e),← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  rcases (D ∩ e).eq_empty_or_nonempty with h|⟨x,hx⟩
  · have eq : wt u A e = wt w A e := by
      refine prod_congr rfl fun v hv => same v ?_
      intro vd
      have m := mem_inter.mpr ⟨vd,(mem_inter.mp hv).1⟩
      rw [h] at m
      exact notMem_empty _ m
    rw [h,sum_empty,eq,sub_self]
  · obtain ⟨xd,xe⟩ := mem_inter.mp hx
    have xa := hd xd
    have eq : remWt u A x e = remWt w A x e := by
      refine prod_congr rfl fun v hv => same v ?_
      obtain ⟨ne,ve⟩ := mem_erase.mp hv
      exact fun vd => ne (card_le_one.mp (once e he) _ (mem_inter.mpr ⟨vd,(mem_inter.mp ve).1⟩) _ hx)
    rw [sum_eq_single_of_mem x hx (fun y hy ne =>
      (ne (card_le_one.mp (once e he) y hy x hx)).elim),← dec_wt xa xe,← dec_wt (w:=w) xa xe,eq,sub_mul]

lemma change_sum {D : Finset V} {u : V → ℝ} (hd : D ⊆ A) (same : ∀ x ∉ D, u x = w x)
    (f : V → ℝ → ℝ) :
    (∑ x ∈ A, f x (u x)) - ∑ x ∈ A, f x (w x) = ∑ x ∈ D, (f x (u x) - f x (w x)) := by
  rw [← sum_sub_distrib]
  exact (sum_subset hd fun x _ hx => by rw [same _ hx,sub_self]).symm

end LooseRamsey
end

/-! ## Source module Potential.lean -/

/-! # The entropy maximum and the bound on pair weights -/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}

def h (b x : ℝ) := x * (1 + log b) - x * log x
def phi (zeta : V → ℝ) (L a : ℝ) (A I : Finset V) (C : Family V) (w : V → ℝ) :=
  2*L*I.card + ∑ v ∈ A, h (zeta v) (w v) - a * pen w A C

lemma tilt_eq {D : ℝ} (hb : 0 < b) :
    h b (b * exp (-D)) - D * (b * exp (-D)) = b * exp (-D) := by
  rw [h,log_mul hb.ne' (exp_pos _).ne',log_exp]
  ring

lemma tilt_strict {D u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (ne : u ≠ b * exp (-D)) :
    h b u - D*u < b * exp (-D) := by
  rcases hu.eq_or_lt with rfl|pos
  · simpa [h] using mul_pos hb (exp_pos (-D))
  have n : b * exp (-D) / u ≠ 1 := fun e => ne ((div_eq_one_iff_eq pos.ne').mp e).symm
  have k := log_lt_sub_one_of_pos (by positivity : 0 < b * exp (-D) / u) n
  rw [log_div (by positivity) pos.ne',log_mul hb.ne' (exp_pos _).ne',log_exp] at k
  have z := mul_lt_mul_of_pos_right k pos
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne'] at z
  unfold h
  linarith only [z]

lemma tilt {D u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) : h b u - D*u ≤ b * exp (-D) := by
  by_cases eq : u = b * exp (-D)
  · rw [eq,tilt_eq hb]
  exact (tilt_strict hb hu eq).le

/-- U is the vertex set on which the common probability is used. We
allow zero on A while maximizing on a compact cube. Stationarity will
force the coordinates on A to be positive. -/
structure Best (H P : Family V) (U : Finset V) (zeta : V → ℝ) (L a : ℝ) (A I : Finset V)
    (C : Family V) (w : V → ℝ) : Prop where
  legal : Legal H P A I C
  sub : A ⊆ U
  nn : 0 ≤ w
  le : w ≤ 1
  opt : ∀ (B J : Finset V) (F : Family V) (u : V → ℝ), Legal H P B J F → B ⊆ U →
    0 ≤ u → u ≤ 1 → phi zeta L a B J F u ≤ phi zeta L a A I C w

lemma best_exists (H P : Family V) (U : Finset V) (zeta : V → ℝ) (L a : ℝ) (ra : ∀ e ∈ H, 2 ≤ e.card ∧ e.card ≤ r) :
    ∃ A I C w, Best H P U zeta L a A I C w := by
  let T := Finset V × Finset V × Family V
  let score (z : T) := phi zeta L a z.1 z.2.1 z.2.2
  have con (z : T) : Continuous (score z) := by
    apply Continuous.sub
    · apply continuous_const.add
      apply continuous_finsetSum
      intro v _
      exact ((continuous_apply v).mul continuous_const).sub
        (continuous_mul_log.comp (continuous_apply v))
    · apply continuous_const.mul
      apply continuous_finsetSum
      exact fun e _ => continuous_finsetProd _ (fun v _ => continuous_apply v)
  have mx (z : T) : ∃ u ∈ Set.Icc (0 : V → ℝ) 1, IsMaxOn (score z) (Set.Icc (0 : V → ℝ) 1) u :=
    isCompact_Icc.exists_isMaxOn ⟨0,le_refl _,zero_le_one⟩ (con z).continuousOn
  choose u hu using mx
  let S := (univ : Finset T).filter fun z => Legal H P z.1 z.2.1 z.2.2 ∧ z.1 ⊆ U
  have em : Legal H P ∅ ∅ ∅ := by
    refine ⟨by simp,by simp,by simp,by simp,?_⟩
    intro e he sub
    have c := card_le_card sub
    simp only [union_empty,card_empty] at c
    have := (ra e he).1
    omega
  have ne : S.Nonempty := ⟨(∅,∅,∅),mem_filter.mpr ⟨mem_univ _,em,empty_subset _⟩⟩
  obtain ⟨z,hz,maxz⟩ := exists_max_image S (fun j => score j (u j)) ne
  obtain ⟨lg,sub⟩ := (mem_filter.mp hz).2
  refine ⟨z.1,z.2.1,z.2.2,u z,lg,sub,(hu z).1.1,(hu z).1.2,?_⟩
  intro B J F v hf hB lo hi
  exact ((hu (B,J,F)).2 (show v ∈ Set.Icc (0 : V → ℝ) 1 from ⟨lo,hi⟩)).trans
    (maxz (B,J,F) (mem_filter.mpr ⟨mem_univ _,hf,hB⟩))

lemma Best.stationary (o : Best H P U zeta L a A I C w)
    {x : V} (hb : 0 < zeta x) (b1 : zeta x ≤ 1) (ha : 0 ≤ a) (hx : x ∈ A) :
    w x = zeta x * exp (-(a * rate w A C x)) := by
  let D := a * rate w A C x
  let z := zeta x * exp (-D)
  have dn : 0 ≤ D := mul_nonneg ha (rate_nn o.nn _ _ _)
  have zp : 0 < z := mul_pos hb (exp_pos _)
  have z1 : z ≤ 1 := (mul_le_of_le_one_right hb.le
    (exp_le_one_iff.mpr (neg_nonpos.mpr dn))).trans b1
  let u (v : V) := if v = x then z else w v
  have same (v : V) (hv : v ∉ ({x} : Finset V)) : u v = w v := if_neg (mt mem_singleton.mpr hv)
  have cmp := o.opt A I C u o.legal o.sub (fun v => by
    change 0 ≤ u v; unfold u; split; exact zp.le; exact o.nn v)
    (fun v => by change u v ≤ 1; unfold u; split; exact z1; exact o.le v)
  have sum := change_sum (singleton_subset_iff.mpr hx) same (fun v => h (zeta v))
  have en := pen_diff (C:=C) (singleton_subset_iff.mpr hx) same
    (fun e _ => (card_le_card inter_subset_left).trans (card_singleton _).le)
  simp only [sum_singleton,show u x = z from if_pos rfl] at sum en
  unfold phi at cmp
  by_contra ne
  have lt : h (zeta x) (w x) - D*w x < z := tilt_strict hb (o.nn x) ne
  have eq : h (zeta x) z - D*z = z := tilt_eq hb
  unfold D at lt eq
  linarith only [lt,eq,cmp,sum,congrArg (a * ·) en]

structure Fixed (H P : Family V) (U : Finset V) (r K : ℕ) (zeta : V → ℝ) (b L a : ℝ)
    (A I : Finset V) (C : Family V) (w : V → ℝ) : Prop extends Best H P U zeta L a A I C w where
  allowed : Permitted H P r K
  apos : 0 < a
  value : a = K + 2
  bpos : 0 < b
  b1 : b ≤ 1
  pos : ∀ x, 0 < zeta x
  bound : ∀ x, zeta x ≤ b
  small : a * K * b * (r - 1 : ℝ) ≤ 2

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w)
include o

lemma stat {x : V} (hx : x ∈ A) : w x = zeta x * exp (-(a * rate w A C x)) :=
  o.toBest.stationary (o.pos x) ((o.bound x).trans o.b1) o.apos.le hx

lemma cap {x : V} (hx : x ∈ A) : w x ≤ b := by
  rw [o.stat hx]
  apply le_trans _ (o.bound x)
  exact mul_le_of_le_one_right (o.pos x).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg o.apos.le (rate_nn o.nn _ _ _))))

lemma entropy {x : V} (hx : x ∈ A) :
    h (zeta x) (w x) = w x + a * pen w A (inc C x) := by
  have eq := tilt_eq (D:=a * rate w A C x) (o.pos x)
  rw [← o.stat hx] at eq
  rw [← dec_rate hx]
  linarith only [eq]

lemma pairCap {x y : V} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    pen w A (inc (inc C x) y) ≤ K * (w x * w y) := by
  have pp := mul_nonneg (show 0 ≤ w x from o.nn x) (show 0 ≤ w y from o.nn y)
  let B : Finset V := {x,y}
  have sub : B ⊆ A := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
  by_cases hp : B ∈ P
  · have eq : inc (inc C x) y = C.filter (B ⊆ ·) := by
      ext; simp [inc,B,insert_subset_iff,and_assoc]
    rw [eq]
    have cmp := o.opt _ _ _ _ (o.legal.replace sub (card_pair ne) hp) o.sub o.nn o.le
    have ev : pen w A C ≤ pen w A (replaceP C B) := by
      apply le_of_mul_le_mul_left _ o.apos
      unfold phi at cmp
      linarith only [cmp]
    unfold pen replaceP at ev
    have nm : B ∉ C.filter (fun e => ¬ B ⊆ e) := by simp
    rw [sum_insert nm,← sum_filter_add_sum_filter_not C (B ⊆ ·) (wt w A)] at ev
    have eh : wt w A B = w x * w y := by rw [wt,inter_eq_left.mpr sub,prod_pair ne]
    rw [eh] at ev
    have k1 : (1:ℝ) ≤ K := by exact_mod_cast (by have := o.allowed.r3; have := o.allowed.kr; omega : 1 ≤ K)
    exact (le_of_add_le_add_right ev).trans (le_mul_of_one_le_left pp k1)
  · apply le_trans (sum_le_card_nsmul _ _ (w x*w y) ?_)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lightCount o.legal o.allowed ne hp)) pp
    · intro e he
      obtain ⟨hf,ey⟩ := mem_filter.mp he
      have se : B ⊆ e ∩ A :=
        subset_inter (insert_subset_iff.mpr ⟨(mem_filter.mp hf).2,singleton_subset_iff.mpr ey⟩) sub
      rw [wt,← prod_sdiff se,prod_pair ne]
      exact mul_le_of_le_one_left pp (prod_le_one (fun v _ => o.nn v) (fun v _ => o.le v))

end Fixed

end LooseRamsey
end

/-! ## Source module Rounding.lean -/

/-! # Reduction to a common probability and ordinary alteration -/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w : V → ℝ} {p b L a : ℝ}

def inside (H : Family V) (U : Finset V) := H.filter (· ⊆ U)
def score (H : Family V) (A : Finset V) (a : ℝ) (w : V → ℝ) :=
  (∑ v ∈ A, w v) - a * pen w A H

/-- Conditional expectation in one coordinate. -/
lemma round_vertex (H : Family V) (a : ℝ) (hp : 0 ≤ p) (lo : 0 ≤ w)
    (hi : ∀ x, w x ≤ p) {x : V} (hx : x ∈ A) :
    ∃ u : V → ℝ, 0 ≤ u ∧ (∀ y, u y ≤ p) ∧ (∀ y, y ≠ x → u y = w y) ∧
      (u x = 0 ∨ u x = p) ∧ score H A a w ≤ score H A a u := by
  let d := 1 - a * rate w A H x
  obtain ⟨z,ez,nz⟩ : ∃ z : ℝ, (z = 0 ∨ z = p) ∧ 0 ≤ (z-w x)*d := by
    rcases le_total 0 d with hd|hd
    · exact ⟨p,.inr rfl,mul_nonneg (sub_nonneg.mpr (hi x)) hd⟩
    · exact ⟨0,.inl rfl,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (lo x)) hd⟩
  have zb : 0 ≤ z ∧ z ≤ p := by rcases ez with eq|eq <;> rw [eq] <;> simp [hp]
  let u (y : V) := if y = x then z else w y
  have same (y : V) (hy : y ≠ x) : u y = w y := if_neg hy
  have loc (y : V) (hy : y ∉ ({x} : Finset V)) : u y = w y := same y (mt mem_singleton.mpr hy)
  have ux : u x = z := if_pos rfl
  refine ⟨u,fun y => ?_,fun y => ?_,same,by rw [ux]; exact ez,?_⟩
  · change 0 ≤ u y
    unfold u; split; exact zb.1; exact lo y
  · unfold u; split; exact zb.2; exact hi y
  · have s := change_sum (singleton_subset_iff.mpr hx) loc (fun _ => id)
    have e := pen_diff (C:=H) (singleton_subset_iff.mpr hx) loc
      (fun _ _ => (card_le_card inter_subset_left).trans (card_singleton _).le)
    simp only [sum_singleton,id_eq,ux] at s e
    unfold d at nz
    unfold score
    linarith only [nz,s,congrArg (a * ·) e]

lemma round_all (H : Family V) (a : ℝ) (hp : 0 ≤ p) (lo : 0 ≤ w)
    (hi : ∀ x, w x ≤ p) (D : Finset V) (da : D ⊆ A) :
    ∃ u : V → ℝ, 0 ≤ u ∧ (∀ y, u y ≤ p) ∧ (∀ y ∈ D, u y = 0 ∨ u y = p) ∧
      score H A a w ≤ score H A a u := by
  induction D using Finset.induction_on with
  | empty => exact ⟨w,lo,hi,by simp,le_rfl⟩
  | @insert x D hx ih =>
    obtain ⟨xa,sub⟩ := insert_subset_iff.mp da
    obtain ⟨u,n,k,h,m⟩ := ih sub
    obtain ⟨v,vn,vk,s,ex,mx⟩ := round_vertex H a hp n k xa
    refine ⟨v,vn,vk,?_,m.trans mx⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|yd
    · exact ex
    · rw [s _ (fun eq => hx (eq ▸ yd))]
      exact h _ yd

lemma rounding (a : ℝ) (sub : ∀ e ∈ H, e ⊆ A) (hp : 0 ≤ p) (lo : 0 ≤ w)
    (hi : ∀ x, w x ≤ p) :
    ∃ U ⊆ A, score H A a w ≤ (U.card:ℝ)*p - a * ∑ e ∈ inside H U, p^e.card := by
  obtain ⟨u,_,_,endp,h⟩ := round_all H a hp lo hi A (Subset.refl A)
  let U := A.filter fun y => u y = p
  have zero (v : V) (va : v ∈ A) (out : v ∉ U) : u v = 0 :=
    (endp v va).resolve_right fun ev => out (mem_filter.mpr ⟨va,ev⟩)
  refine ⟨U,filter_subset _ _,h.trans_eq ?_⟩
  have sm : (∑ y ∈ A, u y) = (U.card:ℝ)*p := by
    rw [← sum_subset (show U ⊆ A from filter_subset _ _) zero,
      sum_congr rfl (show ∀ y ∈ U, u y = p from fun _ hy => (mem_filter.mp hy).2),
      sum_const,nsmul_eq_mul]
  rw [score,sm,pen,inside,sum_filter]
  congr 2
  apply sum_congr rfl
  intro e he
  rw [wt,inter_eq_left.mpr (sub e he)]
  split
  next eu =>
    rw [prod_congr rfl (show ∀ y ∈ e, u y = p from fun _ hy => (mem_filter.mp (eu hy)).2),
      prod_const]
  next eu =>
    obtain ⟨y,ye,yn⟩ := not_subset.mp eu
    exact prod_eq_zero ye (zero _ (sub _ he ye) yn)

lemma alter (ra : Rank H r) (bd : Bounded H t) (U : Finset V) :
    U.card ≤ t + (inside H U).card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ind : Indept H U
    · exact (bd _ ind).trans (Nat.le_add_right _ _)
    unfold Indept at ind
    push Not at ind
    obtain ⟨e,he,eu⟩ := ind
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (ra e he).1)
    have incs : inside H (U.erase x) ⊆ (inside H U).erase e := by
      intro f hf
      obtain ⟨fh,sub⟩ := mem_filter.mp hf
      exact mem_erase.mpr ⟨fun eq => (mem_erase.mp (sub (eq.symm ▸ hx))).1 rfl,
        mem_filter.mpr ⟨fh,sub.trans (erase_subset _ _)⟩⟩
    have k := ih (U.erase x) (erase_ssubset (eu hx))
    have l := card_le_card incs
    have j := card_erase_add_one (eu hx)
    have m := card_erase_add_one (show e ∈ inside H U from mem_filter.mpr ⟨he,eu⟩)
    omega

lemma thin (ra : Rank H r) (bd : Bounded H t) (U : Finset V) (hp : 0 ≤ p) (p1 : p ≤ 1) :
    (U.card:ℝ)*p - (∑ e ∈ inside H U, p^e.card) ≤ t := by
  obtain ⟨D,du,sc⟩ := rounding (H:=inside H U) (A:=U) (w:=fun _ => p) (p:=1) 1
    (fun _ he => (mem_filter.mp he).2) (by norm_num) (fun _ => hp) (fun _ => p1)
  have eq : inside (inside H U) D = inside H D := by
    ext e
    simp only [inside,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans du⟩,h.2⟩⟩
  have we : pen (fun _ => p) U (inside H U) = ∑ e ∈ inside H U, p^e.card :=
    sum_congr rfl fun e he => by
      rw [wt,inter_eq_left.mpr (mem_filter.mp he).2,prod_const]
  rw [score,we,eq] at sc
  simp only [sum_const,nsmul_eq_mul,one_mul,one_pow,mul_one] at sc
  have z : (D.card:ℝ) ≤ t + ((inside H D).card:ℝ) := by exact_mod_cast alter ra bd D
  linarith only [sc,z]

end LooseRamsey
end

/-! ## Source module Addition.lean -/

/-! # Adding a vertex and discarding its neighbors -/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}

/-- Summing over neighbors charges distinct edges. -/
lemma neighbors_le {D : Finset V} {x : V} (nn : 0 ≤ w)
    (wit : ∀ y ∈ D, x ≠ y ∧ ∃ e ∈ C, e ∩ A = {x,y}) :
    ∑ y ∈ D, w y ≤ rate w A C x := by
  choose f fc fe using fun y hy => (wit y hy).2
  have er (y : V) (hy : y ∈ D) : (f y hy ∩ A).erase x = {y} := by
    rw [fe]; simp [(wit y hy).1]
  have inj : ∀ y hy z hz, f y hy = f z hz → y = z := by
    intro y hy z hz eq
    apply singleton_injective
    rw [← er y hy,← er z hz,eq]
  have sub : D.attach.image (fun y => f y.1 y.2) ⊆ inc C x := by
    intro e he
    obtain ⟨⟨y,hy⟩,_,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨fc _ _,(mem_inter.mp (show x ∈ f y hy ∩ A by rw [fe]; simp)).1⟩
  have hi : Function.Injective (fun y : ↥D => f y.1 y.2) :=
    fun _ _ eq => Subtype.ext (inj _ _ _ _ eq)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=remWt w A x) sub
    (fun _ _ _ => rem_nn nn _ _ _))
  rw [sum_image hi.injOn,← sum_attach D w]
  exact le_of_eq (sum_congr rfl fun y _ => by rw [remWt,er,prod_singleton])

/-- The number of excess charges. Disjoint edges and edges through x
make no contribution. -/
def excess (D : Finset V) (x : V) (e : Finset V) : ℝ :=
  if x ∈ e ∨ Disjoint e D then 0 else ((D ∩ e).card : ℝ) - 1

def mistake (w : V → ℝ) (A : Finset V) (C : Family V) (x : V) :=
  w x * ∑ e ∈ C, excess (adj A C x) x e * wt w A e

def gainEdges (C : Family V) (D : Finset V) (x : V) :=
  C.filter (fun e => x ∈ e ∧ ¬Disjoint e D)

lemma adj_paid (nn : 0 ≤ w) {x : V} (hx : x ∈ A) :
    w x * ∑ y ∈ adj A C x, w y ≤ pen w A (gainEdges C (adj A C x) x) := by
  let D := adj A C x
  let B := gainEdges C D x
  have eq : inc B x = B := filter_true_of_mem (fun e he => (mem_filter.mp he).2.1)
  have wit (y : V) (hy : y ∈ D) : x ≠ y ∧ ∃ e ∈ B, e ∩ A = {x,y} := by
    obtain ⟨ne,e,ec,ee⟩ := adjSpec.mp hy
    have sub := inter_subset_left (s₁:=e) (s₂:=A)
    rw [ee] at sub
    exact ⟨ne,e,mem_filter.mpr ⟨ec,sub (by simp),fun d =>
      disjoint_left.mp d (sub (by simp : y ∈ ({x,y} : Finset V))) hy⟩,ee⟩
  have k := mul_le_mul_of_nonneg_left (neighbors_le nn wit) (show 0 ≤ w x from nn x)
  rwa [dec_rate hx,eq] at k

lemma reject_pen (x : V) :
    pen w (A.erase x) (keep C {x}) = pen w A (keep C {x}) := by
  apply sum_congr rfl
  intro e he
  rw [wt,wt,← sdiff_singleton_eq_erase,sameSup (mem_filter.mp he).2]

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w) {x : V}
include o

lemma row (hx : x ∈ A) {e : Finset V} (he : e ∈ C) :
    let D := adj A C x
    let q := w x
    q * (a * ((D ∩ e).card:ℝ) * wt w A e) +
      a * (q * (if Disjoint e D then wt w ((A \ D).erase x) e else 0) +
        (1-q) * (if x ∉ e then wt w A e else 0)) +
      (if x ∈ e ∧ ¬Disjoint e D then wt w A e else 0)
    ≤ a * wt w A e + a * q * (excess D x e * wt w A e) := by
  let D := adj A C x
  dsimp only
  by_cases hd : Disjoint e D
  · have eq : D ∩ e = ∅ := disjoint_iff_inter_eq_empty.mp hd.symm
    have st : wt w ((A \ D).erase x) e = remWt w A x e := by
      rw [wt,inter_erase,sameSup hd]; rfl
    by_cases xe : x ∈ e
    · simp only [D] at hd eq st
      simp [excess,hd,eq,xe,st,dec_wt hx xe]
    · have rem : remWt w A x e = wt w A e := by
        rw [remWt,erase_eq_of_notMem (fun h => xe (mem_inter.mp h).1)]; rfl
      simp only [D] at hd eq st
      simp [excess,hd,eq,xe,st,rem]; ring_nf; exact le_rfl
  · have cnt (xe : x ∈ e) : (D ∩ e).card + 1 ≤ r := by
      have sub : D ∩ e ⊆ e.erase x := fun y hy => mem_erase.mpr
        ⟨(adjSpec.mp (mem_inter.mp hy).1).1.symm,(mem_inter.mp hy).2⟩
      have f := card_le_card sub
      rw [card_erase_of_mem xe] at f
      have := legalSize o.legal o.allowed he
      have := o.allowed.r3
      omega
    simp only [D] at hd cnt
    by_cases xe : x ∈ e
    · have kr : (3:ℝ) ≤ K := by exact_mod_cast o.allowed.r3.trans o.allowed.kr
      have ar : (3:ℝ) ≤ a := by linarith [o.value]
      have cut : a * w x * ((adj A C x ∩ e).card:ℝ) ≤ 2 := by
        have ck : ((adj A C x ∩ e).card:ℝ) ≤ (r:ℝ)-1 :=
          le_sub_iff_add_le.mpr (by exact_mod_cast cnt xe)
        apply le_trans _ o.small
        exact mul_le_mul (mul_le_mul
          (le_mul_of_one_le_right o.apos.le (by linarith : (1:ℝ) ≤ K)) (o.cap hx)
          (o.nn x) (mul_nonneg o.apos.le (by positivity))) ck
          (by positivity) (mul_nonneg (mul_nonneg o.apos.le (by positivity)) o.bpos.le)
      simp [excess,hd,xe]
      linarith only [mul_le_mul_of_nonneg_right (show a * w x * ((adj A C x ∩ e).card:ℝ) + 1 ≤ a by
        linarith) (wt_nn o.nn A e)]
    · simp [excess,hd,xe]; ring_nf; exact le_rfl

lemma trial_pen (hx : x ∈ A) :
    let D := adj A C x
    w x * (∑ y ∈ D, h (zeta y) (w y)) +
      a * (w x * pen w ((A \ D).erase x) (keep C D) +
        (1-w x) * pen w A (keep C {x}))
      ≤ a * pen w A C + a * mistake w A C x := by
  let D := adj A C x
  have ent : (∑ y ∈ D, h (zeta y) (w y)) = (∑ y ∈ D, w y) +
      ∑ e ∈ C, a * ((D ∩ e).card:ℝ) * wt w A e := by
    rw [sum_congr rfl (fun y hy => o.entropy (adjMem (show y ∈ D from hy)).2),
      sum_add_distrib,← mul_sum,countInc,mul_sum]
    simp only [mul_assoc]
  have rows := sum_le_sum (fun e he => o.row hx he)
  simp only [sum_add_distrib,← mul_sum,← sum_filter] at rows
  change w x * (∑ y ∈ D, h (zeta y) (w y)) + a * (w x * pen w ((A \ D).erase x) (keep C D)
    + (1-w x) * pen w A (keep C {x})) ≤ _
  rw [ent,keep_single]
  have pay := adj_paid (C:=C) o.nn hx
  unfold gainEdges pen at pay
  unfold pen keep mistake
  unfold D
  linarith only [rows,pay]

/-- Compare the same maximum with both outcomes, with coefficients
w x and 1 - w x. -/
theorem addition (hx : x ∈ A) : 2*L*w x ≤ h (zeta x) (w x) + a*mistake w A C x := by
  let D := adj A C x
  have nx : x ∉ D := fun j => (adjSpec.mp j).1 rfl
  have da : D ⊆ A := fun _ hy => (adjMem hy).2
  have add := o.opt _ _ _ w (o.legal.select hx)
    ((erase_subset _ _).trans (sdiff_subset.trans o.sub)) o.nn o.le
  have drop := o.opt _ _ _ w (o.legal.discard (singleton_subset_iff.mpr hx))
    (sdiff_subset.trans o.sub) o.nn o.le
  have xn := disjoint_left.mp o.legal.dis hx
  rw [phi,card_insert_of_notMem xn,Nat.cast_add,Nat.cast_one,phi] at add
  rw [sdiff_singleton_eq_erase,phi,reject_pen,phi] at drop
  have d1 := mul_le_mul_of_nonneg_left add (show 0 ≤ w x from o.nn x)
  have d2 := mul_le_mul_of_nonneg_left drop (sub_nonneg.mpr (show w x ≤ 1 from o.le x))
  have ea := sum_erase_add (A \ D) (fun v => h (zeta v) (w v)) (mem_sdiff.mpr ⟨hx,nx⟩)
  have ed := sum_erase_add A (fun v => h (zeta v) (w v)) hx
  have es := sum_sdiff (f:=fun v => h (zeta v) (w v)) da
  have q := o.trial_pen hx
  simp only [D] at ea es
  linarith only [d1,d2,q,congrArg (w x * ·) ea,congrArg (w x * ·) es,
    congrArg ((1-w x) * ·) ed]
end Fixed

end LooseRamsey
end

/-! ## Source module Removal.lean -/

/-! # Removing one selected vertex -/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}

/-- A term of twice the saving credited to s. The rate does not include a. -/
def squareGain (a : ℝ) (w : V → ℝ) (A : Finset V) (C : Family V) (s v : V) :=
  w v * (a * rate w A (inc C s) v)^2

lemma exp_quad {d : ℝ} (hd : 0 ≤ d) : 1 + d + d^2/2 ≤ exp d := by
  have k := sum_le_exp_of_nonneg hd 3
  norm_num [sum_range_succ,Nat.factorial] at k
  linarith only [k]

lemma released {d D u : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hu : u = b * exp (-(d+D))) :
    u*d^2 ≤ 2*(h b (b*exp (-D)) - h b u - D*(b*exp (-D)-u)) := by
  have eq : h b u - (d+D)*u = u := by rw [hu,tilt_eq hb]
  have e : u*exp d = b*exp (-D) := by rw [hu,mul_assoc,← exp_add]; ring_nf
  have k := mul_le_mul_of_nonneg_left (exp_quad hd) (show 0 ≤ u by rw [hu]; positivity)
  rw [e] at k
  linarith only [eq,k,tilt_eq (D:=D) hb]

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w) {s : V}
include o

lemma lightRate (hs : s ∈ I) {v : V} (hv : v ∈ A) (light : {s,v} ∉ P) :
    rate w A (inc C s) v ≤ K * b := by
  have ne : s ≠ v := fun e => disjoint_left.mp o.legal.dis hv (e ▸ hs)
  apply le_trans (sum_le_card_nsmul _ _ b ?_)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (lightCount o.legal o.allowed ne light)) o.bpos.le
  · intro e he
    obtain ⟨hf,ve⟩ := mem_filter.mp he
    have lo := o.legal.low e (mem_filter.mp hf).1
    have pos : 0 < ((e ∩ A).erase v).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨ve,hv⟩)]
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    rw [remWt,← prod_erase_mul _ _ hy]
    exact (mul_le_of_le_one_left (show 0 ≤ w y from o.nn y)
      (prod_le_one (fun z _ => o.nn z) (fun z _ => o.le z))).trans
      (o.cap (mem_inter.mp (mem_erase.mp hy).2).2)

lemma lightTotal (hs : s ∈ I) (T : Finset V) (ta : T ⊆ A)
    (light : ∀ v ∈ T, {s,v} ∉ P) :
    ∑ v ∈ T, squareGain a w A C s v ≤ 2*a*pen w A (inc C s) := by
  let B := a * K * b
  have an := o.apos.le
  have bn : 0 ≤ B := mul_nonneg (mul_nonneg an (by positivity)) o.bpos.le
  calc
    _ ≤ ∑ v ∈ T, B*a*pen w A (inc (inc C s) v) := by
      apply sum_le_sum
      intro v hv
      have lb : a * rate w A (inc C s) v ≤ B := by
        unfold B; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (o.lightRate hs (ta hv) (light v hv)) an
      have nn := mul_nonneg an (rate_nn o.nn A (inc C s) v)
      rw [squareGain,sq,← dec_rate (ta hv)]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lb nn)
        (show 0 ≤ w v from o.nn v))
      exact le_of_eq (by ring)
    _ = B*a*∑ e ∈ inc C s, ((T ∩ e).card:ℝ)*wt w A e := by rw [← mul_sum,countInc]
    _ ≤ _ := by
      rw [pen,mul_sum,mul_sum]
      apply sum_le_sum
      intro e he
      obtain ⟨ec,se⟩ := mem_filter.mp he
      have sub : T ∩ e ⊆ e.erase s := by
        intro y hy
        obtain ⟨yt,ye⟩ := mem_inter.mp hy
        exact mem_erase.mpr ⟨fun eq => disjoint_left.mp o.legal.dis (ta yt) (eq.symm ▸ hs),ye⟩
      have cnt : ((T ∩ e).card:ℝ) ≤ (r:ℝ)-1 := by
        rw [le_sub_iff_add_le]
        have hh := card_le_card sub
        rw [card_erase_of_mem se] at hh
        have := legalSize o.legal o.allowed ec
        have := o.allowed.r3
        exact_mod_cast (by omega : (T ∩ e).card + 1 ≤ r)
      have q : B*((T ∩ e).card:ℝ) ≤ 2 :=
        (mul_le_mul_of_nonneg_left cnt bn).trans o.small
      apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q an) (wt_nn o.nn A e))
      exact le_of_eq (by ring)

/-- All released coordinates associated to permitted pairs can be
optimized in one comparison. Each surviving edge sees at most one. -/
lemma heavyTotal (hs : s ∈ I) (D : Finset V) (da : D ⊆ A)
    (heavy : ∀ v ∈ D, {s,v} ∈ P) :
    (∑ v ∈ D, squareGain a w A C s v) + 2*a*pen w A (inc C s) ≤ 4*L := by
  let F := keep C {s}
  let u (v : V) := if v ∈ D then zeta v * exp (-(a * rate w A F v)) else w v
  have same (v : V) (vn : v ∉ D) : u v = w v := if_neg vn
  have lo : 0 ≤ u := by
    intro v
    change 0 ≤ u v
    unfold u
    split
    · exact (mul_pos (o.pos v) (exp_pos _)).le
    · exact o.nn v
  have hi : u ≤ 1 := by
    intro v
    change u v ≤ 1
    unfold u
    split
    · exact (mul_le_of_le_one_right (o.pos v).le (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg o.apos.le (rate_nn o.nn _ _ _))))).trans ((o.bound v).trans o.b1)
    · exact o.le v
  have once (e : Finset V) (he : e ∈ F) : (D ∩ e).card ≤ 1 := by
    change e ∈ keep C {s} at he
    rw [keep_single] at he
    obtain ⟨ec,se⟩ := mem_filter.mp he
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xd,xe⟩ := mem_inter.mp hx
    obtain ⟨yd,ye⟩ := mem_inter.mp hy
    by_contra ne
    exact o.allowed.free _ (mem_union_right _ (heavy _ xd)) _ (mem_union_right _ (heavy _ yd))
      _ (o.legal.kind _ ec) (twoArms se xe ye ne)
  have cmp := o.opt _ _ _ _ (o.legal.remove hs) o.sub lo hi
  have ci : ((I.erase s).card:ℝ) + 1 = I.card := by exact_mod_cast card_erase_add_one hs
  have dif : (∑ v ∈ D, squareGain a w A C s v) ≤ 2 * (((∑ v ∈ A, h (zeta v) (u v)) -
      ∑ v ∈ A, h (zeta v) (w v)) - a*(pen u A F - pen w A F)) := by
    rw [change_sum da same,pen_diff da same once,mul_sum,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro v hv
    have eq : w v = zeta v * exp (-(a * rate w A (inc C s) v + a * rate w A F v)) := by
      rw [← mul_add,show rate w A (inc C s) v + rate w A F v = rate w A C v
        from split_rate w A C v s]
      exact o.stat (da hv)
    rw [show u v = zeta v * exp (-(a * rate w A F v)) from if_pos hv,
      mul_comm (zeta v * exp _ - _),← mul_assoc a]
    exact released (o.pos v) (mul_nonneg o.apos.le (rate_nn o.nn _ _ _)) eq
  change phi zeta L a A (I.erase s) F u ≤ _ at cmp
  have total : pen w A (inc C s) + pen w A F = pen w A C := split_pen w A C s
  unfold phi at cmp
  linarith only [dif,cmp,congrArg (a * ·) total,congrArg (L * ·) ci]

theorem removal (hs : s ∈ I) : ∑ v ∈ A, squareGain a w A C s v ≤ 4*L := by
  rw [← sum_filter_add_sum_filter_not A (fun v => {s,v} ∈ P)]
  exact (add_le_add_right (o.lightTotal hs _ (filter_subset _ _)
    (fun _ hv => (mem_filter.mp hv).2)) _).trans
    (o.heavyTotal hs _ (filter_subset _ _) (fun _ hv => (mem_filter.mp hv).2))

end Fixed

end LooseRamsey
end

/-! ## Source module Marking.lean -/

/-! # Charging the excess to pairs of edges -/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w : V → ℝ} {p b L a : ℝ}

/-- A common witness s is recorded by taking neighbors in inc C s.
We allow all possible witnesses. Nonnegative extra terms do no harm. -/
lemma adj_sub {s x : V} : adj A (inc C s) x ⊆ adj A C x := by
  intro y hy
  obtain ⟨ne,f,hf,ef⟩ := adjSpec.mp hy
  exact adjSpec.mpr ⟨ne,f,(mem_filter.mp hf).1,ef⟩

lemma adj_flip {x y : V} (hy : y ∈ adj A C x) : x ∈ adj A C y := by
  obtain ⟨ne,f,hf,ef⟩ := adjSpec.mp hy
  exact adjSpec.mpr ⟨ne.symm,f,hf,ef.trans (pair_comm _ _)⟩

lemma adj_inter {x y : V} {e f : Finset V} (h : Legal H P A I C)
    (hf : f ∈ C) (ef : f ∩ A = {x,y}) (xe : x ∉ e) (ye : y ∈ e)
    (no : ∀ s ∈ I, s ∈ e → y ∉ adj A (inc C s) x) : f ∩ e = {y} := by
  have yf := (mem_inter.mp (show y ∈ f ∩ A by rw [ef]; simp)).1
  have xy : x ≠ y := fun eq => xe (eq.symm ▸ ye)
  ext s
  rw [mem_inter,mem_singleton]
  refine ⟨fun ⟨sf,se⟩ => ?_,fun eq => eq.symm ▸ And.intro yf ye⟩
  rcases mem_union.mp (h.live _ hf sf) with sa|si
  · have m := mem_inter.mpr ⟨sf,sa⟩
    rw [ef,mem_insert,mem_singleton] at m
    exact m.resolve_left (fun eq => xe (eq ▸ se))
  · exact (no s si se (adjSpec.mpr ⟨xy,f,mem_filter.mpr ⟨hf,sf⟩,ef⟩)).elim

lemma unmarked {x y z : V} {e : Finset V} (h : Legal H P A I C) (g : Permitted H P r K)
    (ec : e ∈ C) (xe : x ∉ e) (hy : y ∈ adj A C x ∩ e) (hz : z ∈ adj A C x ∩ e)
    (ne : y ≠ z) (ny : ∀ s ∈ I, s ∈ e → y ∉ adj A (inc C s) x)
    (nz : ∀ s ∈ I, s ∈ e → z ∉ adj A (inc C s) x) :
    ∃ s ∈ I, y ∈ adj A (inc C s) x ∧ z ∈ adj A (inc C s) x := by
  obtain ⟨xy,f,hf,ef⟩ := adjSpec.mp (mem_inter.mp hy).1
  obtain ⟨xz,j,hj,ej⟩ := adjSpec.mp (mem_inter.mp hz).1
  by_contra! bad
  have meet : f ∩ j = {x} := by
    ext v
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨vf,vj⟩
      rcases mem_union.mp (h.live _ hf vf) with va|vi
      · have a1 := mem_inter.mpr ⟨vf,va⟩
        have a2 := mem_inter.mpr ⟨vj,va⟩
        rw [ef,mem_insert,mem_singleton] at a1
        rw [ej,mem_insert,mem_singleton] at a2
        exact a1.elim id fun vy => a2.elim id fun vz => (ne (vy.symm.trans vz)).elim
      · exact (bad v vi (adjSpec.mpr ⟨xy,f,mem_filter.mpr ⟨hf,vf⟩,ef⟩)
          (adjSpec.mpr ⟨xz,j,mem_filter.mpr ⟨hj,vj⟩,ej⟩)).elim
    · rintro rfl
      exact ⟨(mem_inter.mp (show v ∈ f ∩ A by rw [ef]; simp)).1,
        (mem_inter.mp (show v ∈ j ∩ A by rw [ej]; simp)).1⟩
  apply g.free _ (h.kind _ hf) _ (h.kind _ hj) _ (h.kind _ ec)
  rw [Loose,meet,adj_inter h hf ef xe (mem_inter.mp hy).2 ny,
    adj_inter h hj ej xe (mem_inter.mp hz).2 nz]
  simp [xe]

def marks (s : V) (Z e : Finset V) : ℝ :=
  ∑ y ∈ Z, if s ∈ e ∧ y ∈ e then (1:ℝ) else 0

def orders (Z e : Finset V) : ℝ :=
  ∑ y ∈ Z, ∑ z ∈ Z, if y ≠ z ∧ y ∈ e ∧ z ∈ e then (1:ℝ) else 0

lemma marks_nn (s : V) (Z e : Finset V) : 0 ≤ marks s Z e :=
  sum_nonneg fun _ _ => by split <;> norm_num
lemma orders_nn (Z e : Finset V) : 0 ≤ orders Z e :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

lemma restrict_sum {D Z : Finset V} (sub : Z ⊆ D) (f : V → ℝ) :
    (∑ x ∈ D, if x ∈ Z then f x else 0) = ∑ x ∈ Z, f x := by
  rw [sum_ite_mem,inter_eq_right.mpr sub]

lemma sum_ones (D : Finset V) : (∑ _y ∈ D, (1:ℝ)) = D.card := by simp

lemma mark_count (I D e : Finset V) (Z : V → Finset V) (sub : ∀ s, Z s ⊆ D)
    (M : Finset V) (ms : M ⊆ D ∩ e) (hit : ∀ y ∈ M, ∃ s ∈ I, s ∈ e ∧ y ∈ Z s) :
    (M.card:ℝ) ≤ ∑ s ∈ I, marks s (Z s) e := by
  let f (y s : V) := if y ∈ Z s then (if s ∈ e ∧ y ∈ e then (1:ℝ) else 0) else 0
  have nn (y s : V) : 0 ≤ f y s := by unfold f; split_ifs <;> norm_num
  have eq : (∑ y ∈ D, ∑ s ∈ I, f y s) = ∑ s ∈ I, marks s (Z s) e := by
    rw [sum_comm]
    exact sum_congr rfl fun s _ => restrict_sum (sub s) _
  rw [← eq]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (ms.trans inter_subset_left)
    (fun y _ _ => sum_nonneg (fun s _ => nn y s)))
  rw [← sum_ones M]
  apply sum_le_sum
  intro y hy
  obtain ⟨s,si,se,yz⟩ := hit y hy
  have ye := (mem_inter.mp (ms hy)).2
  exact le_trans (by simp [f,yz,se,ye] : 1 ≤ f y s)
    (single_le_sum (f:=f y) (fun j _ => nn y j) si)

lemma orders_count (I D e : Finset V) (Z : V → Finset V) (sub : ∀ s, Z s ⊆ D)
    (R : Finset V) (rs : R ⊆ D ∩ e)
    (hit : ∀ y ∈ R, ∀ z ∈ R, y ≠ z → ∃ s ∈ I, y ∈ Z s ∧ z ∈ Z s) :
    2*((R.card:ℝ)-1) ≤ ∑ s ∈ I, orders (Z s) e := by
  let f (y z s : V) := if y ∈ Z s then (if z ∈ Z s then
    (if y ≠ z ∧ y ∈ e ∧ z ∈ e then (1:ℝ) else 0) else 0) else 0
  have nn (y z s : V) : 0 ≤ f y z s := by unfold f; split_ifs <;> norm_num
  have eq : (∑ y ∈ D, ∑ z ∈ D, ∑ s ∈ I, f y z s) = ∑ s ∈ I, orders (Z s) e := by
    simp_rw [show ∀ y, (∑ z ∈ D, ∑ s ∈ I, f y z s) = ∑ s ∈ I, ∑ z ∈ D, f y z s
      from fun _ => sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    unfold orders
    symm
    apply sum_subset_zero_on_sdiff (sub s)
    · intro y hy
      simp [f,(mem_sdiff.mp hy).2]
    · intro y hy
      simp only [f,hy,ite_true]
      exact (restrict_sum (sub s) _).symm
  rw [← eq]
  have rd := rs.trans inter_subset_left
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg rd
    (fun y _ _ => sum_nonneg fun z _ => sum_nonneg fun s _ => nn y z s))
  calc
    _ ≤ (R.card:ℝ)*((R.card:ℝ)-1) := by
      have : (R.card:ℝ) = 0 ∨ (R.card:ℝ) = 1 ∨ 2 ≤ (R.card:ℝ) := by
        exact_mod_cast (by omega : R.card = 0 ∨ R.card = 1 ∨ 2 ≤ R.card)
      rcases this with h|h|h <;> nlinarith
    _ = ∑ _y ∈ R, ((R.card:ℝ)-1) := by simp [mul_sub]
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg ((erase_subset y R).trans rd)
        (fun z _ _ => sum_nonneg fun s _ => nn y z s))
      have card : ((R.erase y).card:ℝ)+1 = R.card := by exact_mod_cast card_erase_add_one hy
      rw [← card,add_sub_cancel_right,← sum_ones (R.erase y)]
      apply sum_le_sum
      intro z hz
      obtain ⟨zy,zr⟩ := mem_erase.mp hz
      obtain ⟨s,si,ys,zs⟩ := hit y hy z zr zy.symm
      have ye := (mem_inter.mp (rs hy)).2
      have ze := (mem_inter.mp (rs zr)).2
      exact le_trans (by simp [f,ys,zs,ye,ze,zy.symm] : 1 ≤ f y z s)
        (single_le_sum (f:=f y z) (fun j _ => nn y z j) si)

lemma charge_cover (h : Legal H P A I C) (g : Permitted H P r K) (x : V)
    {e : Finset V} (he : e ∈ C) :
    2*excess (adj A C x) x e ≤ ∑ s ∈ I,
      (2*marks s (adj A (inc C s) x) e + orders (adj A (inc C s) x) e) := by
  let D := adj A C x
  let Z (s : V) := adj A (inc C s) x
  have sub (s : V) : Z s ⊆ D := adj_sub
  by_cases empty : x ∈ e ∨ Disjoint e (adj A C x)
  · rw [excess,if_pos empty,mul_zero]
    exact sum_nonneg fun s _ => add_nonneg
      (mul_nonneg (by norm_num) (marks_nn _ _ _)) (orders_nn _ _)
  let M := (D ∩ e).filter fun y => ∃ s ∈ I, s ∈ e ∧ y ∈ Z s
  let R := (D ∩ e) \ M
  have ms : M ⊆ D ∩ e := filter_subset _ _
  have rs : R ⊆ D ∩ e := sdiff_subset
  have no (y : V) (hy : y ∈ R) : ∀ s ∈ I, s ∈ e → y ∉ Z s :=
    fun s si se m => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨rs hy,s,si,se,m⟩)
  have mc := mark_count I D e Z sub M ms fun _ hy => (mem_filter.mp hy).2
  have oc := orders_count I D e Z sub R rs fun y hy z hz ne =>
    unmarked h g he (not_or.mp empty).1 (rs hy) (rs hz) ne (no y hy) (no z hz)
  have eq : (R.card:ℝ) + M.card = (D ∩ e).card := by exact_mod_cast card_sdiff_add_card_eq_card ms
  rw [excess,if_neg empty,sum_add_distrib,← mul_sum]
  simp only [Z,D] at eq mc oc
  linarith only [eq,mc,oc]

end LooseRamsey
end

/-! # Summing the charges at the two ends of a pair -/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w zeta : V → ℝ} {p b L a : ℝ}

lemma mark_sum (s : V) (Z : Finset V) :
    ∑ e ∈ C, marks s Z e * wt w A e = ∑ y ∈ Z, pen w A (inc (inc C s) y) := by
  simp only [marks,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by rw [pen,inc,inc,filter_filter,sum_filter]

lemma order_sum (Z : Finset V) :
    ∑ e ∈ C, orders Z e * wt w A e =
      ∑ y ∈ Z, ∑ z ∈ Z, if y ≠ z then pen w A (inc (inc C y) z) else 0 := by
  simp only [orders,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases ne : y ≠ z
  · simp [ne,pen,inc,filter_filter,sum_filter]
  · simp [ne]

lemma reverse_adj (C : Family V) (A : Finset V) (f : V → V → ℝ) :
    (∑ x ∈ A, ∑ y ∈ adj A C x, f x y) = ∑ y ∈ A, ∑ x ∈ adj A C y, f x y := by
  have sub (x : V) : adj A C x ⊆ A := fun _ hy => (adjMem hy).2
  simp_rw [← restrict_sum (sub _)]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    if_congr ⟨adj_flip,adj_flip⟩ rfl rfl

def markCost (w : V → ℝ) (A : Finset V) (C : Family V) (s x : V) :=
  w x * ∑ e ∈ C, marks s (adj A (inc C s) x) e * wt w A e

def orderCost (w : V → ℝ) (A : Finset V) (C : Family V) (s x : V) :=
  w x * ∑ e ∈ C, orders (adj A (inc C s) x) e * wt w A e

lemma cover_sum (h : Legal H P A I C) (g : Permitted H P r K) (nn : 0 ≤ w) :
    2 * (∑ x ∈ A, mistake w A C x) ≤
      ∑ s ∈ I, (2 * (∑ x ∈ A, markCost w A C s x) + ∑ x ∈ A, orderCost w A C s x) := by
  simp only [mul_sum,← sum_add_distrib]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have t := mul_le_mul_of_nonneg_left (sum_le_sum (fun e he =>
    mul_le_mul_of_nonneg_right (charge_cover h g x he) (wt_nn nn A e)))
    (show 0 ≤ w x from nn x)
  simp only [sum_mul,add_mul] at t
  rw [sum_comm (s:=C) (t:=I)] at t
  simp only [mistake,markCost,orderCost,mul_sum,sum_add_distrib,mul_add] at t ⊢
  simpa only [mul_assoc,mul_left_comm,mul_comm] using t

namespace Fixed
variable (o : Fixed H P U r K zeta b L a A I C w)
include o

lemma sum_marks (s : V) :
    (∑ x ∈ A, markCost w A C s x) ≤ ∑ y ∈ A, w y * rate w A (inc C s) y ^ 2 := by
  simp only [markCost,mark_sum,mul_sum]
  rw [reverse_adj (inc C s) A (fun x y => w x * pen w A (inc (inc C s) y))]
  apply sum_le_sum
  intro y hy
  rw [← sum_mul,← dec_rate hy]
  have h := neighbors_le (A:=A) (C:=inc C s) (x:=y) (D:=adj A (inc C s) y) o.nn
    (fun _ hm => adjSpec.mp hm)
  apply le_trans (mul_le_mul_of_nonneg_right h
    (mul_nonneg (show 0 ≤ w y from o.nn y) (rate_nn o.nn A (inc C s) y)))
  exact le_of_eq (by ring)

lemma sum_orders (s : V) :
    (∑ x ∈ A, orderCost w A C s x) ≤ K * ∑ x ∈ A, w x * rate w A (inc C s) x ^ 2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  let Z := adj A (inc C s) x
  have h := neighbors_le (A:=A) (C:=inc C s) (x:=x) (D:=Z) o.nn (fun _ hm => adjSpec.mp hm)
  rw [orderCost,order_sum,mul_left_comm (K:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w x from o.nn x)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg (fun y (_ : y ∈ Z) => (show 0 ≤ w y from o.nn y))) h 2)
    (Nat.cast_nonneg K))
  rw [sq,sum_mul_sum,mul_sum]
  apply sum_le_sum
  intro y hy
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  split
  · exact o.pairCap (adjMem hy).2 (adjMem hz).2 (by assumption)
  · exact mul_nonneg (by positivity) (mul_nonneg (o.nn y) (o.nn z))

lemma cost (s : V) :
    a * (2 * (∑ x ∈ A, markCost w A C s x) + ∑ x ∈ A, orderCost w A C s x)
      ≤ ∑ v ∈ A, squareGain a w A C s v := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (o.sum_marks s) (by norm_num : (0:ℝ) ≤ 2))
      (o.sum_orders s)) o.apos.le)
  rw [← add_mul,add_comm 2 (K:ℝ),← o.value,mul_sum,mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by rw [squareGain]; ring)

/-- Claim 3.3. The left side is twice the total error, and
squareGain is twice the summand of the removal bound. -/
theorem marking_bound : a * (2 * ∑ x ∈ A, mistake w A C x)
    ≤ ∑ s ∈ I, ∑ v ∈ A, squareGain a w A C s v := by
  have first := mul_le_mul_of_nonneg_left (cover_sum o.legal o.allowed o.nn) o.apos.le
  conv_rhs at first => rw [mul_sum]
  exact first.trans (sum_le_sum (fun s _ => o.cost s))

theorem errors : a * (∑ x ∈ A, mistake w A C x) ≤ 2*L*I.card := by
  have k := o.marking_bound.trans (sum_le_sum (fun _ hs => o.removal hs))
  rw [sum_const,nsmul_eq_mul] at k
  linarith only [k]

theorem maxBound (bd : Bounded H t) (lp : 0 ≤ L) :
    phi zeta L a A I C w ≤ 4*L*t + 2*exp (-L)*(∑ v ∈ U, zeta v) := by
  have goal := sum_le_sum (fun x hx => o.addition hx)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at goal
  have ent := sum_le_sum (fun x (_ : x ∈ A) => tilt (D:=L) (o.pos x) (show 0 ≤ w x from o.nn x))
  rw [sum_sub_distrib,← mul_sum,← sum_mul] at ent
  have count := mul_le_mul_of_nonneg_left (show (I.card:ℝ) ≤ t by
    exact_mod_cast bd _ o.legal.ind) lp
  have size := mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg o.sub (fun v _ _ => (o.pos v).le)) (exp_pos (-L)).le
  unfold phi
  linarith only [goal,ent,count,size,o.errors,mul_nonneg o.apos.le (pen_nn o.nn A C)]

end Fixed

end LooseRamsey
end

/-! ## Source module Selection.lean -/

/-! # The common probability estimate -/

noncomputable section
open Finset Real
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}
variable {H P C : Family V} {A I U : Finset V} {w : V → ℝ} {p b L a : ℝ}

lemma log_affine {a : ℝ} (ha : 5 ≤ a) : 3 * log a ≤ a := by
  have ap : 0 < a := by linarith
  have c : (5:ℝ) ≤ exp (5/3) := by
    apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 5/3) 5)
    norm_num [sum_range_succ,Nat.factorial]
  have lc := log_le_log (by norm_num : (0:ℝ) < 5) c
  rw [log_exp] at lc
  have u := log_le_sub_one_of_pos (show 0 < a/5 by positivity)
  rw [log_div ap.ne' (by norm_num)] at u
  linarith

lemma choose_b (rr : (3:ℝ) ≤ r) (kr : (r:ℝ) ≤ K) (ka : a = K + 2) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/15 ∧ a*K*b*(r-1:ℝ) ≤ 2 ∧ -a ≤ log b := by
  have k3 : (3:ℝ) ≤ K := rr.trans kr
  have big : 5 ≤ a := by linarith
  have ap : 0 < a := by linarith
  have rp : (2:ℝ) ≤ (r:ℝ)-1 := by linarith
  let d := a*K*(r-1:ℝ)
  have lo : 30 ≤ d := by
    calc
      (30:ℝ) = 5*3*2 := by norm_num
      _ ≤ d := mul_le_mul (mul_le_mul big k3 (by norm_num) ap.le) rp
        (by norm_num) (by positivity)
  have dp : 0 < d := by linarith
  have hi : d ≤ a^3 := by
    rw [pow_succ,sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : (K:ℝ) ≤ a) ap.le)
      (by linarith) (by linarith) (by positivity)
  refine ⟨2/d,by positivity,(div_le_iff₀ dp).mpr (by linarith),?_,?_⟩
  · rw [mul_right_comm,show a*K*(r-1:ℝ) = d from rfl,mul_div_cancel₀ _ dp.ne']
  · have z := log_le_log dp hi
    rw [log_pow] at z
    norm_num at z
    rw [log_div (by norm_num) dp.ne']
    linarith only [z,log_affine big,log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

lemma shrink (H : Family V) (ra : Rank H r) (U : Finset V) (pp : 0 < p)
    {c : ℝ} (cp : 0 ≤ c) (c1 : c ≤ 1) :
    (∑ e ∈ inside H U, (c*p)^e.card) ≤ c^3 * ∑ e ∈ inside H U, p^e.card := by
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one cp c1 (ra e (mem_filter.mp he).1).1) (by positivity)

lemma start_entropy (pp : 0 < p) (b1 : b ≤ 1/15) (lb : -a ≤ log b)
    (big : 20*a ≤ log (1/p)) (ap : 0 < a) :
    2/5 * log (1/p) * p + 2*b*p ≤ h b (3/7*p) := by
  have l := log_nonpos (by norm_num : (0:ℝ) ≤ 3/7) (by norm_num)
  rw [one_div,log_inv] at big ⊢
  rw [h,log_mul (by norm_num) pp.ne']
  linarith only [mul_le_mul_of_nonneg_right lb pp.le,mul_le_mul_of_nonneg_right big pp.le,
    mul_le_mul_of_nonneg_right l pp.le,mul_le_mul_of_nonneg_right b1 pp.le,pp,mul_pos ap pp]

/-- Entropy estimate on an arbitrary vertex set. The scale zeta v may
depend on v. Edges of size two are allowed up to this point. -/
lemma initial_bound (g : Permitted H P r K) (bd : Bounded H t)
    (bp : 0 < b) (b1 : b ≤ 1) (ka : a = K + 2) (ap : 0 < a)
    (small : a*K*b*(r-1:ℝ) ≤ 2) (lp : 0 ≤ L) (U : Finset V)
    {zeta q : V → ℝ} (hp : ∀ x, 0 < zeta x) (hb : ∀ x, zeta x ≤ b)
    (qp : 0 ≤ q) (q1 : q ≤ 1) :
    (∑ v ∈ U, h (zeta v) (q v)) - a*(∑ e ∈ inside H U, ∏ v ∈ e, q v)
      ≤ 4*L*t + 2*exp (-L)*(∑ v ∈ U, zeta v) := by
  obtain ⟨A,I,C,w,o⟩ := best_exists H P U zeta L a g.rank
  have f : Fixed H P U r K zeta b L a A I C w := ⟨o,g,ap,ka,bp,b1,hp,hb,small⟩
  have h0 : Legal H P U ∅ (inside H U) := by
    refine ⟨by simp,?_,?_,?_,?_⟩
    · exact fun _ he => (mem_filter.mp he).2.trans subset_union_left
    · intro e he
      rw [inter_eq_left.mpr (mem_filter.mp he).2]
      exact (g.rank _ (mem_filter.mp he).1).1
    · exact fun _ he => mem_union_left _ (mem_filter.mp he).1
    · intro e he sub
      rw [union_empty] at sub
      exact ⟨e,mem_filter.mpr ⟨he,sub⟩,Subset.rfl⟩
  have k := (o.opt U ∅ (inside H U) q h0 (Subset.refl _) qp q1).trans (f.maxBound bd lp)
  have eq : pen q U (inside H U) = ∑ e ∈ inside H U, ∏ v ∈ e, q v :=
    sum_congr rfl fun e he => by rw [wt,inter_eq_left.mpr (mem_filter.mp he).2]
  simpa only [phi,card_empty,Nat.cast_zero,mul_zero,zero_add,eq] using k

lemma start_value (g : Permitted H P r K) (bd : Bounded H t)
    (bp : 0 < b) (b1 : b ≤ 1) (ka : a = K + 2) (ap : 0 < a)
    (small : a*K*b*(r-1:ℝ) ≤ 2) (lp : 0 ≤ L) (U : Finset V)
    {q : ℝ} (qp : 0 ≤ q) (q1 : q ≤ 1) :
    (U.card:ℝ)*h b q - a*(∑ e ∈ inside H U, q^e.card) ≤ 4*L*t + 2*b*exp (-L)*U.card := by
  have k := initial_bound g bd bp b1 ka ap small lp U (zeta:=fun _ => b)
    (q:=fun _ => q) (fun _ => bp) (fun _ => le_rfl) (fun _ => qp) (fun _ => q1)
  simp only [sum_const,nsmul_eq_mul,prod_const] at k
  linarith only [k]

/-- Lemma 3.2 applied on an arbitrary induced vertex set. -/
theorem selection (g : Permitted H P r K) (ra : Rank H r) (bd : Bounded H t) (U : Finset V)
    (pp : 0 < p) (p1 : p < 1) :
    (U.card:ℝ)*p - ((K:ℝ)+2)/(5*log (1/p)) * (∑ e ∈ inside H U, p^e.card) ≤ 10*t := by
  let a : ℝ := K+2
  let L := log (1/p)
  let Q := ∑ e ∈ inside H U, p^e.card
  have ap : 0 < a := by unfold a; positivity
  have lp : 0 < L := log_pos ((one_lt_div pp).mpr p1)
  have qn : 0 ≤ Q := sum_nonneg fun _ _ => by positivity
  change (U.card:ℝ)*p - a/(5*L) * Q ≤ 10*t
  rcases le_total L (20*a) with small|big
  · have d := thin ra bd U (show 0 ≤ 1/10*p by positivity) (by linarith)
    have z := shrink H ra U pp (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    have coef : 1/100 ≤ a/(5*L) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    apply le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right coef qn) _)
    unfold Q
    linarith only [z,d]
  · obtain ⟨b,bp,b1,cut,lb⟩ := choose_b (r:=r) (K:=K) (a:=a)
      (by exact_mod_cast g.r3) (by exact_mod_cast g.kr) rfl
    have k := start_value g bd bp (by linarith) rfl ap cut lp.le U
      (show 0 ≤ 3/7*p by positivity) (by linarith)
    have ep : exp (-L) = p := by unfold L; rw [one_div,log_inv,neg_neg,exp_log pp]
    rw [ep] at k
    have hs := mul_le_mul_of_nonneg_left (start_entropy pp b1 lb big ap) (Nat.cast_nonneg U.card)
    have sh := mul_le_mul_of_nonneg_left (shrink H ra U pp
      (by norm_num : (0:ℝ) ≤ 3/7) (by norm_num)) ap.le
    change (U.card:ℝ)*(2/5*L*p+2*b*p) ≤ _ at hs
    rw [div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ (by positivity)]
    unfold Q at *
    linarith only [k,hs,sh,mul_nonneg ap.le qn]

end LooseRamsey
end

/-! ## Source module Upper.lean -/

/-!
# The upper bounds for independent sets and Ramsey numbers
-/

noncomputable section
open Finset
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
lemma logsmall {n : ℝ} (hn : 0 < n) : log n ≤ 2*√n := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hn)
  rw [log_sqrt hn.le] at h
  linarith

lemma logroom {n u b D : ℝ} (hn : 1 < n) (hu : 0 < u) (hb : 0 < b)
    (big : 16000/b^3 ≤ D) (size : D*u^3 ≤ n^2*log n) :
    20*u/n ≤ b ∧ log n ≤ 6 * log (b/(20*u/n)) := by
  have np : 0 < n := by linarith
  have root : 0 < √n := sqrt_pos.mpr np
  have bound := (mul_le_mul_of_nonneg_right big (pow_nonneg hu.le 3)).trans
    (size.trans (mul_le_mul_of_nonneg_left (logsmall np) (sq_nonneg n)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at bound
  have step : √n ≤ (b/(20*u/n))^3 := by
    rw [div_div_eq_mul_div,div_pow,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ root
    calc
      _ = n * (20*u)^3 := by rw [mul_right_comm,← sq,sq_sqrt np.le]
      _ ≤ (b*n)^3 * √n := by linarith only [mul_le_mul_of_nonneg_left bound np.le]
  have sr := log_le_log root step
  rw [log_sqrt np.le,log_pow] at sr
  norm_num at sr
  have pl : log n ≤ 6*log (b/(20*u/n)) := by linarith
  have one : 1 < b/(20*u/n) := by
    by_contra! small
    linarith [log_pos hn,log_nonpos (by positivity) small]
  exact ⟨((one_lt_div (by positivity)).mp one).le,pl⟩

lemma scale_contra {n u b D M k : ℝ} (hn : 1 < n) (hu : 0 < u) (hb : 0 < b)
    (hm : 0 < M) (hk : 0 < k) (big : 16000/b^3 ≤ D) (large : 200000*k*M ≤ D)
    (size : D*u^3 ≤ n^2*log n)
    (core : ∀ p : ℝ, 0 < p → p ≤ b → 0 < log (b/p) →
      n*p - M/log (b/p)*(n*(3*u*k)*p^3 + n*(n*k)*p^4) ≤ 10*u) : False := by
  have np : 0 < n := by linarith
  let p := 20*u/n
  let L := log (b/p)
  obtain ⟨pb,ll⟩ := logroom hn hu hb big size
  have lp : 0 < L := by unfold L p; linarith [log_pos hn]
  have h := core p (by unfold p; positivity) pb lp
  have st : n*p = 20*u := by unfold p; field_simp
  have en : n*(3*u*k)*p^3 + n*(n*k)*p^4 = 184000*k*u^4/n^2 := by
    unfold p; field_simp; ring
  rw [st,en] at h
  have h' : 10*u ≤ M/L * (184000*k*u^4/n^2) := by unfold L; linarith only [h]
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)] at h'
  have cost := (mul_le_mul_of_nonneg_right large (pow_nonneg hu.le 3)).trans
    (size.trans (mul_le_mul_of_nonneg_left ll (sq_nonneg n)))
  change 200000*k*M*u^3 ≤ n^2*(6*L) at cost
  linarith only [h',mul_le_mul_of_nonneg_right cost hu.le,
    show 0 < k*M*u^4 by positivity]
end LooseRamsey
end

noncomputable section
open Finset
open scoped Classical
namespace LooseRamsey
variable {V : Type} [Fintype V] [DecidableEq V] {r K t : ℕ}

open Real
variable {H : Family V}

/-- The expandable pairs furnished by the bounded-codegree reduction
satisfy exactly the two hypotheses needed in the selection lemma. -/
lemma common (sp : Sparse H r K) (kr : r ≤ K) (bd : Bounded H t) {p : ℝ}
    (pp : 0 < p) (p1 : p < 1) :
    Fintype.card V * p - (((K:ℝ)+2)/5)/log (1/p) * (∑ e ∈ H, p^e.card) ≤ 10*t := by
  let P := univ.filter fun e : Finset V => e.card = 2 ∧ Expand H r e
  have ex (e : Finset V) (he : e ∈ H ∪ P) : Expand H r e :=
    (mem_union.mp he).elim exEdge (fun hp => (mem_filter.mp hp).2.2)
  have g : Permitted H P r K := ⟨sp.r3,kr,sp.rank.allowPairs,fun _ h => (mem_filter.mp h).2.1,
    fun _ he _ hf _ hg => exFree sp.rank sp.free (ex _ he) (ex _ hf) (ex _ hg),
    fun e he np => sp.code e he (fun a => np (mem_filter.mpr ⟨mem_univ _,he,a⟩))⟩
  have z := selection g sp.rank bd univ pp p1
  have eq : inside H univ = H := filter_true_of_mem (fun _ _ => subset_univ _)
  rw [div_div]
  rwa [card_univ,eq] at z

lemma maxInd (H : Family V) : (∃ I : Finset V, Indept H I) →
    ∃ I : Finset V, Indept H I ∧ Bounded H I.card := by
  rintro ⟨J,hJ⟩
  let F := univ.filter (Indept H)
  obtain ⟨I,hi,opt⟩ := exists_max_image F Finset.card ⟨J,mem_filter.mpr ⟨mem_univ _,hJ⟩⟩
  exact ⟨I,(mem_filter.mp hi).2,fun S hs => opt S (mem_filter.mpr ⟨mem_univ _,hs⟩)⟩

lemma sing (ra : Rank H r) (x : V) : Indept H {x} := by
  intro e he eq
  have k := card_le_card eq
  rw [card_singleton] at k
  have := (ra e he).1
  omega

/-- The independence bound in cubed form, valid also for mixed ranks. -/
theorem cubic (r : ℕ) (r3 : 3 ≤ r) :
    ∃ D : ℝ, 0 < D ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Family V),
    1 < Fintype.card V → Rank H r → Free H →
    ∃ I : Finset V, Indept H I ∧
      (Fintype.card V:ℝ)^2 * log (Fintype.card V) < D * (I.card:ℝ)^3 := by
  let K := boundK r
  have k1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  have kp : (0:ℝ) < K := Nat.cast_pos.mpr k1
  let M : ℝ := ((K:ℝ)+2)/5
  have mp : 0 < M := by unfold M; positivity
  have bp : (0:ℝ) < 1 := by norm_num
  let D := 16000/(1:ℝ)^3 + 200000*K*M
  refine ⟨D,by unfold D; positivity,?_⟩
  intro W fw dw G size ra fr
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
  obtain ⟨I,ind,bd⟩ := maxInd G ⟨_,sing ra x⟩
  refine ⟨I,ind,?_⟩
  by_contra! bad
  have ni : 1 ≤ I.card := by simpa using bd _ (sing ra x)
  have np : (1:ℝ) < Fintype.card W := by exact_mod_cast size
  obtain ⟨J,sp,sb⟩ := compressed r3 ra fr bd
  apply scale_contra np (Nat.cast_pos.mpr ni) bp mp kp
    (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)) bad
  intro p pp pb pl
  have p1 : p < 1 := (one_lt_div pp).mp (lt_of_not_ge (fun e => pl.not_ge (log_nonpos (by positivity) e)))
  have kr : r ≤ K := (show r ≤ 2*r+1 by omega).trans (Nat.le_self_pow (by omega : r ≠ 0) _)
  have sam := common sp kr sb pp p1
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (energy sp sb pp pb) (div_pos mp pl).le) _) sam

lemma chooseN {D : ℝ} (dp : 0 < D) {t : ℕ} (ht : 3 ≤ t) :
    ∃ n : ℕ, 1 < n ∧ (n:ℝ) ≤ (D+2)*((t:ℝ)*√t/√(log t)) ∧
      D*(t:ℝ)^3 ≤ (n:ℝ)^2 * log n := by
  have tp : (1:ℝ) < t := by exact_mod_cast (by omega : 1 < t)
  have t0 : (0:ℝ) < t := by linarith
  have lp := log_pos tp
  let R := (t:ℝ)*√t/√(log t)
  have low : (t:ℝ) ≤ R := by
    unfold R
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith [log_le_sub_one_of_pos t0])) t0.le
  have rp := t0.trans_le low
  let n := ⌈(D+1)*R⌉₊
  have lowN : (D+1)*R ≤ n := Nat.le_ceil _
  have tn : (t:ℝ) ≤ n := low.trans ((le_mul_of_one_le_left rp.le (by linarith : 1 ≤ D+1)).trans lowN)
  have nn : (1:ℝ) < n := tp.trans_le tn
  have up : (n:ℝ) < (D+1)*R+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨n,by exact_mod_cast nn,by change (n:ℝ) ≤ (D+2)*R; linarith,?_⟩
  have sq : R^2 * log t = (t:ℝ)^3 := by
    unfold R; rw [div_pow,mul_pow,sq_sqrt t0.le,sq_sqrt lp.le]; field_simp
  calc
    _ = D*(R^2*log t) := by rw [sq]
    _ ≤ (D+1)^2*(R^2*log t) := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg D]) (by positivity)
    _ = ((D+1)*R)^2*log t := by ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) lowN 2)
      (log_le_log t0 tn) lp.le (sq_nonneg _)

theorem ramsey (r : ℕ) (r3 : 3 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 3 ≤ t →
      ∃ n : ℕ, (n:ℝ) ≤ C*((t:ℝ)*√t/√(log t)) ∧
        ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → Free H →
          ∃ S : Finset (Fin n), S.card = t ∧ Indept H S := by
  obtain ⟨D,dp,main⟩ := cubic r r3
  refine ⟨D+2,by linarith,?_⟩
  intro t ht
  obtain ⟨n,hn,sz,bd⟩ := chooseN dp ht
  refine ⟨n,sz,?_⟩
  intro H un fr
  obtain ⟨I,ind,lt⟩ := main (Fin n) H (by simpa using hn) (fun e he => by rw [un e he]; exact ⟨r3,le_rfl⟩) fr
  rw [Fintype.card_fin] at lt
  have ti : t ≤ I.card := by
    by_contra! h
    exact (not_lt.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr h.le) 3) dp.le)) (bd.trans_lt lt)
  obtain ⟨S,s,ct⟩ := exists_subset_card_eq ti
  exact ⟨S,ct,fun e he h => ind e he (h.trans s)⟩
end LooseRamsey
end

/-! ## Connection to the statement of the problem -/

section
open Finset

namespace LooseRamsey

open OMA.S_loose_triangle_clique_sharp_logarithmic_factor in
/-- Use the red color class as the finite family of edges
(after of_independent in StatementReview.lean of the source). -/
theorem arrows_of_independent {r t n : ℕ}
    (h : ∀ H : Family (Fin n), (∀ e ∈ H, e.card = r) → Free H →
      ∃ S : Finset (Fin n), S.card = t ∧ Indept H S) :
    Arrows r t n := by
  classical
  intro color
  let H : Family (Fin n) := univ.filter (fun e => e.card = r ∧ color e = true)
  have mem (e : Finset (Fin n)) : e ∈ H ↔ e.card = r ∧ color e = true := by simp [H]
  by_cases fr : Free H
  · obtain ⟨S,sc,ind⟩ := h H (fun e he => ((mem e).mp he).1) fr
    refine Or.inr ⟨S,sc,fun e sub er => Bool.eq_false_iff.mpr ?_⟩
    exact fun red => ind e ((mem e).mpr ⟨er,red⟩) sub
  · unfold Free at fr
    push Not at fr
    obtain ⟨a,ha,b,hb,c,hc,l⟩ := fr
    have ma := (mem a).mp ha
    have mb := (mem b).mp hb
    have mc := (mem c).mp hc
    exact Or.inl ⟨a,b,c,ma.1,mb.1,mc.1,ma.2,mb.2,mc.2,l.1,l.2.2.1,l.2.1,l.2.2.2⟩

lemma scale_eq (t : ℕ) (ht : 3 ≤ t) :
    (t:ℝ) * √(t:ℝ) / √(Real.log t) =
      (t:ℝ) ^ ((3:ℝ)/2) / (Real.log (t:ℝ)) ^ ((1:ℝ)/2) := by
  have tp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add tp,Real.rpow_one,
    Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]

end LooseRamsey
end

theorem OMA.solution : type_of% @OMA.S_loose_triangle_clique_sharp_logarithmic_factor.main := by
  intro r hr
  obtain ⟨C,cp,h⟩ := LooseRamsey.ramsey r hr
  refine ⟨1/2,by norm_num,C,cp,3,by norm_num,fun t ht => ?_⟩
  obtain ⟨n,sz,ind⟩ := h t ht
  refine ⟨n,LooseRamsey.arrows_of_independent ind,?_⟩
  rw [mul_div_assoc,← LooseRamsey.scale_eq t ht]
  exact sz
