import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/-!
# Descent at a cut of size at most twelve

Apply two order estimates for a shore touching one side of a fourteen-cycle.
The first estimate is already useful during selection of nested minima.
The second is needed for the final contradiction. Combining the selection
and separation steps allows a single proof of their shared size bounds.

For context see Conjecture 1.1 at https://arxiv.org/abs/2504.12095.
-/
namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1_H3_R1
open SimpleGraph Classical Finset

/-- Select nested minima of separated sizes using the boundary-eighteen estimate. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)),
  let Part := Finset (Fin n)
  let b (A : Part) := ∑ x ∈ A, #(univ.filter (G.Adj x) \ A)
  let free (A : Part) (k : ℕ) := ∀ m ≤ k, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n,
    (∀ i, f i ∈ A) ∧ ∀ i j, (i.val+1=j.val ∨ i.val+1=m ∧ j.val=0) → G.Adj (f i) (f j))
  (∀ x, (G.neighborSet x).ncard = 3) → (∀ A, free A 8) →
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected) →
  (¬ ∃ W : Part, 165 ≤ #W ∧ b W ≤ 42 ∧ free W 14) →
  let q (t : Bool) (p : ℕ) (D A : Part) :=
    let a := b A
    A ⊆ D ∧ a ≤ p ∧ (if a ≤ 12 then 15 else if a=13 then 18 else if a=14 then 25
      else if a=15 then 37 else if a=16 then (if t then 56 else 38)
      else if a=17 then (if t then 91 else 41) else if t then 146 else 47) ≤ #A
  let linked D := ∀ Y, b D ≤ b (D ∪ Y) ∨ b D ≤ b (D ∪ Yᶜ)
  let low t p D k := ∀ A, q t p D A → k ≤ #A
  (∀ S : Part, 4 ≤ #S → #S + 4 ≤ n → 6 ≤ b S) →
  ∀ T : Part, 15 ≤ #T → 15 ≤ Tᶜ.card → b T ≤ 12 →
  (let R (S : Part) i := Sᶜ.filter fun v => c v=i ∧ ¬∀ w, G.Adj v w → w ∈ Sᶜ
  let ring (S : Part) (k : ℕ) :=
    #S = k ∧ (∃ (_ : NeZero k) (f : Fin k ↪ Fin n), S=univ.image f ∧ ∀ i, G.Adj (f i) (f (i+1))) ∧
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    ∀ {x y z}, G.Adj x y → G.Adj x z → ¬(x ∈ S ↔ y ∈ S) → ¬(x ∈ S ↔ z ∈ S) → y=z
  let dark A := ¬ ∃ S, ring S 10 ∧ S ⊆ A ∧ ∀ i, 3 ≤ #(R S i ∩ A)
  ∀ (A S W : Part) i j, ring S 14 →
    S ⊆ W.filter (fun x => #(W.filter (G.Adj x))=3) → i ≠ j →
    S ⊆ A → R S i ⊆ A → Disjoint A (R S j) →
    ((∀ x ∈ A, x ∉ S → #((R S i).filter (G.Adj x)) ≤ 1) →
      dark A → (∀ x ∈ W, (∃ z ∈ A, G.Adj z x) → dark (insert x A)) → b A ≤ 18 → 47 ≤ #A)) →
  ∃ D X : Part,
    q false 18 D D ∧ linked D ∧ (∀ A, q false 18 D A → linked A → #D ≤ #A) ∧
    low false 15 D 193 ∧ low false 12 D 202 ∧ low true 17 D 161 ∧
    q true 18 D X ∧ 146 ≤ #X ∧ low true 18 D #X ∧ 6 ≤ b D ∧ b D ≤ 10 ∧
    low false 12 D (#X+15)

/-- Bound the order of shores with boundary eighteen or nineteen. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)),
  let Part := Finset (Fin n)
  let b (A : Part) := ∑ x ∈ A, #(univ.filter (G.Adj x) \ A)
  let free (A : Part) (k : ℕ) := ∀ m ≤ k, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n,
    (∀ i, f i ∈ A) ∧ ∀ i j, (i.val+1=j.val ∨ i.val+1=m ∧ j.val=0) → G.Adj (f i) (f j))
  (∀ x, (G.neighborSet x).ncard = 3) → (∀ A, free A 8) →
  let R (S : Part) i := Sᶜ.filter fun v => c v=i ∧ ¬∀ w, G.Adj v w → w ∈ Sᶜ
  let ring (S : Part) (k : ℕ) :=
    #S = k ∧ (∃ (_ : NeZero k) (f : Fin k ↪ Fin n), S=univ.image f ∧ ∀ i, G.Adj (f i) (f (i+1))) ∧
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    ∀ {x y z}, G.Adj x y → G.Adj x z → ¬(x ∈ S ↔ y ∈ S) → ¬(x ∈ S ↔ z ∈ S) → y=z
  let dark A := ¬ ∃ S, ring S 10 ∧ S ⊆ A ∧ ∀ i, 3 ≤ #(R S i ∩ A)
  ∀ (A S W : Part) i j, ring S 14 →
    S ⊆ W.filter (fun x => #(W.filter (G.Adj x))=3) → i ≠ j →
    S ⊆ A → R S i ⊆ A → Disjoint A (R S j) →
    (dark W → A ⊆ W → b A=19 → 59 ≤ #A) ∧
    ((∀ x ∈ A, x ∉ S → #((R S i).filter (G.Adj x)) ≤ 1) →
      dark A → (∀ x ∈ W, (∃ z ∈ A, G.Adj z x) → dark (insert x A)) → b A ≤ 18 → 47 ≤ #A)

/-- Exclude separated minima using both estimates. -/
def H3 : Prop :=
  ∀ (n : ℕ) [NeZero n] (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)),
  let Part := Finset (Fin n)
  let b (A : Part) := ∑ x ∈ A, #(univ.filter (G.Adj x) \ A)
  let free (A : Part) (k : ℕ) := ∀ m ≤ k, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin n,
    (∀ i, f i ∈ A) ∧ ∀ i j, (i.val+1=j.val ∨ i.val+1=m ∧ j.val=0) → G.Adj (f i) (f j))
  (∀ x, (G.neighborSet x).ncard = 3) → (∀ A, free A 8) →
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧ ¬ F.Connected) →
  (¬ ∃ W : Part, 165 ≤ #W ∧ b W ≤ 42 ∧ free W 14) →
  let q (t : Bool) (p : ℕ) (D A : Part) :=
    let a := b A
    A ⊆ D ∧ a ≤ p ∧ (if a ≤ 12 then 15 else if a=13 then 18 else if a=14 then 25
      else if a=15 then 37 else if a=16 then (if t then 56 else 38)
      else if a=17 then (if t then 91 else 41) else if t then 146 else 47) ≤ #A
  let linked D := ∀ Y, b D ≤ b (D ∪ Y) ∨ b D ≤ b (D ∪ Yᶜ)
  let low t p D k := ∀ A, q t p D A → k ≤ #A
  let seed (D X : Part) :=
    q false 18 D D ∧ linked D ∧ (∀ A, q false 18 D A → linked A → #D ≤ #A) ∧
    low false 15 D 193 ∧ low false 12 D 202 ∧ low true 17 D 161 ∧
    q true 18 D X ∧ 146 ≤ #X ∧ low true 18 D #X ∧ 6 ≤ b D ∧ b D ≤ 10
  ∀ D X, seed D X → low false 12 D (#X+15) → ¬ (
  let R (S : Part) i := Sᶜ.filter fun v => c v=i ∧ ¬∀ w, G.Adj v w → w ∈ Sᶜ
  let ring (S : Part) (k : ℕ) :=
    #S = k ∧ (∃ (_ : NeZero k) (f : Fin k ↪ Fin n), S=univ.image f ∧ ∀ i, G.Adj (f i) (f (i+1))) ∧
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    ∀ {x y z}, G.Adj x y → G.Adj x z → ¬(x ∈ S ↔ y ∈ S) → ¬(x ∈ S ↔ z ∈ S) → y=z
  let dark A := ¬ ∃ S, ring S 10 ∧ S ⊆ A ∧ ∀ i, 3 ≤ #(R S i ∩ A)
  ∀ (A S W : Part) i j, ring S 14 →
    S ⊆ W.filter (fun x => #(W.filter (G.Adj x))=3) → i ≠ j →
    S ⊆ A → R S i ⊆ A → Disjoint A (R S j) →
    (dark W → A ⊆ W → b A=19 → 59 ≤ #A) ∧
    ((∀ x ∈ A, x ∉ S → #((R S i).filter (G.Adj x)) ≤ 1) →
      dark A → (∀ x ∈ W, (∃ z ∈ A, G.Adj z x) → dark (insert x A)) → b A ≤ 18 → 47 ≤ #A))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1.H3 := by
  intro select shores exclude n inst G col reg no bad cuts T t u h
  by_contra absent
  have lower (S : Finset (Fin n)) (a : 4 ≤ #S) (z : #S + 4 ≤ n) :
      6 ≤ ∑ x ∈ S, #(univ.filter (G.Adj x) \ S) := by
    apply (cuts S a z).trans_eq
    refine sum_congr rfl fun x _ => ?_
    rw [← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  have sizes := shores n G col reg no
  obtain ⟨D,X,g,l,m,a,b,p,q,r,s,lo,hi,far⟩ :=
    select n G col reg no bad absent lower T t u h
      (fun A S W i j anc sx ne sa ra off => (sizes A S W i j anc sx ne sa ra off).2)
  exact exclude n G col reg no bad absent D X ⟨g,l,m,a,b,p,q,r,s,lo,hi⟩ far sizes

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H3_R1_H3_R1
