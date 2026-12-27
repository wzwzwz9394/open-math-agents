import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open Finset
-- Credit: @broniu155

/- An upper bound of 42 support classes, extraction from the point
columns, and 42 distinct nonextendible witnesses imply exclusion.
Two maps into the same class give a map by composition with the inverse.
The witnesses in the first and third parts may use different labels. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1

def H1 : Prop :=
  let P := Fin 19
  let S := Finset (Finset P)
  let W : Finset P := {9,10,11,12,13,14,15,16}
  let Z : Finset P := {0,17,18}
  let D (p : P) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let A (p q : P) := Disjoint (D p) (D q)
  let V (T : S) :=
    (∀ t ∈ T, t.card = 3) ∧
    (∀ p q : P, p ≠ q → (T.filter fun t => p ∈ t ∧ q ∈ t).card = if A p q then 1 else 0) ∧
    Z ∈ T ∧ (T.filter (· ⊆ W)).card = 4 ∧ ((T.filter (· ⊆ W)).biUnion id).card = 6
  let L (T U : S) := ∃ e : Equiv.Perm P,
    (∀ p q, A (e p) (e q) ↔ A p q) ∧ (∀ p, e p ∈ W ↔ p ∈ W) ∧ Z.image e = Z ∧
    T.image (image e) = U
  ∃ f : Fin 42 → S, ∀ T, V T → ∃ i, L T (f i)

def H2 : Prop :=
  let P := Fin 19
  let S := Finset (Finset P)
  let W : Finset P := {9,10,11,12,13,14,15,16}
  let Z : Finset P := {0,17,18}
  let D (p : P) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let A (p q : P) := Disjoint (D p) (D q)
  let V (T : S) :=
    (∀ t ∈ T, t.card = 3) ∧
    (∀ p q : P, p ≠ q → (T.filter fun t => p ∈ t ∧ q ∈ t).card = if A p q then 1 else 0) ∧
    Z ∈ T ∧ (T.filter (· ⊆ W)).card = 4 ∧ ((T.filter (· ⊆ W)).biUnion id).card = 6
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let Q := P ⊕ Fin 23
  let T (C : Q → Finset R) := univ.image fun b : Fin 37 => univ.filter fun p : P => b ∈ B (C (.inl p))
  ∀ C : Q → Finset R,
    (∀ p q, p ≠ q → (C p ∩ C q).card = 1) →
    (∀ p, H (C (.inl p)) = D p) →
    (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) →
    (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1) →
    (∀ p : P, 0 ∈ B (C (.inl p)) ↔ p=0 ∨ p=17 ∨ p=18) →
    let G := fun p => B (C (.inl p))
    let F := univ \ (({1,3,5,7,17} : Finset P).biUnion G ∪ ({2,4,6,8,18} : Finset P).biUnion G)
    F.card = 4 → (univ.filter fun p => ¬ Disjoint (G p) F).card = 6 → V (T C)

def H3 : Prop :=
  let P := Fin 19
  let S := Finset (Finset P)
  let W : Finset P := {9,10,11,12,13,14,15,16}
  let Z : Finset P := {0,17,18}
  let D (p : P) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let A (p q : P) := Disjoint (D p) (D q)
  let V (T : S) :=
    (∀ t ∈ T, t.card = 3) ∧
    (∀ p q : P, p ≠ q → (T.filter fun t => p ∈ t ∧ q ∈ t).card = if A p q then 1 else 0) ∧
    Z ∈ T ∧ (T.filter (· ⊆ W)).card = 4 ∧ ((T.filter (· ⊆ W)).biUnion id).card = 6
  let L (T U : S) := ∃ e : Equiv.Perm P,
    (∀ p q, A (e p) (e q) ↔ A p q) ∧ (∀ p, e p ∈ W ↔ p ∈ W) ∧ Z.image e = Z ∧
    T.image (image e) = U
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let B (c : Finset R) := univ.filter fun b : Fin 37 => Sum.inr (Sum.inl b) ∈ c
  let H (c : Finset R) := univ.filter fun a : Fin 6 => Sum.inl a ∈ c
  let Q := P ⊕ Fin 23
  let T (C : Q → Finset R) := univ.image fun b : Fin 37 => univ.filter fun p : P => b ∈ B (C (.inl p))
  let E (q : Fin 23) := (([[4,5]] ++ (List.finRange 6).flatMap fun a =>
    List.replicate (if 4 ≤ a.val then 5 else 6) [a])[if q.val < 13 then q.val else q.val+12]!).toFinset
  ∃ g : Fin 42 → S, (∀ i, V (g i)) ∧ (∀ i j, L (g i) (g j) → i = j) ∧
    ∀ i, ¬ ∃ C : Q → Finset R, L (T C) (g i) ∧
      (∀ p, (C p).card = 11) ∧
      (∀ p q, p ≠ q → (C p ∩ C q).card = 1) ∧
      (∀ p, H (C (.inl p)) = D p) ∧
      (∀ q, H (C (.inr q)) = E q ∧ (B (C (.inr q))).card + 2*(E q).card = 4) ∧
      (∀ b : Fin 37, (univ.filter fun p : P => b ∈ B (C (.inl p))).card = 3) ∧
      (∀ c : Fin 68, (univ.filter fun p : P => Sum.inr (Sum.inr c) ∈ C (.inl p)).card = 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3.H1 := by
  rintro ⟨f,cov⟩ extract ⟨g,vg,sep,excl⟩
  let P := Fin 19
  let S := Finset (Finset P)
  let W : Finset P := {9,10,11,12,13,14,15,16}
  let Z : Finset P := {0,17,18}
  let D (p : P) := (([[0,1,2,3],[0,4],[0,5],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5],
    [0],[0],[1],[1],[2],[2],[3],[3],[4],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let A (p q : P) := Disjoint (D p) (D q)
  let V (T : S) :=
    (∀ t ∈ T, t.card = 3) ∧
    (∀ p q : P, p ≠ q → (T.filter fun t => p ∈ t ∧ q ∈ t).card = if A p q then 1 else 0) ∧
    Z ∈ T ∧ (T.filter (· ⊆ W)).card = 4 ∧ ((T.filter (· ⊆ W)).biUnion id).card = 6
  let L (T U : S) := ∃ e : Equiv.Perm P,
    (∀ p q, A (e p) (e q) ↔ A p q) ∧ (∀ p, e p ∈ W ↔ p ∈ W) ∧ Z.image e = Z ∧
    T.image (image e) = U
  have join (X Y U : S) (a : L X U) (b : L Y U) : L X Y := by
    obtain ⟨e,d,w,z,h⟩ := a
    obtain ⟨k,l,m,n,u⟩ := b
    refine ⟨e.trans k.symm,?_,?_,?_,?_⟩
    · intro p q
      simpa using (l (k.symm (e p)) (k.symm (e q))).symm.trans
        (show A (k (k.symm (e p))) (k (k.symm (e q))) ↔ A p q by simpa using d p q)
    · intro p
      simpa using (m (k.symm (e p))).symm.trans
        (show k (k.symm (e p)) ∈ W ↔ p ∈ W by simpa using w p)
    · have eq := congrArg (image k.symm) (z.trans n.symm)
      simpa [image_image,Function.comp_def] using eq
    · have eq := congrArg (image (image k.symm)) (h.trans u.symm)
      simpa [image_image,Function.comp_def] using eq
  have hit : ∀ i, ∃ j, L (g i) (f j) := fun i => cov _ (vg i)
  choose a ha using hit
  have inj : Function.Injective a := by
    intro i j h
    exact sep i j (join _ _ _ (ha i) (h.symm ▸ ha j))
  rintro ⟨C,Y,sz,pair,hv,outer,three,one,center,_,_,four,six⟩
  obtain ⟨j,b⟩ := cov _ (extract C pair hv three one center four six)
  obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp inj) j
  exact excl i ⟨C,join _ _ _ b (ha i),sz,pair,hv,outer,three,one⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R3_H1_R1
