import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1

-- Credit: @ArneDeutsch
/-!
# Separating the two short-cycle counting estimates

The first assertion is an integer obstruction using the boundary
allowances for the three regions of the count. The second derives a
matching from that obstruction at ranks ten and eleven.

Part of our proof of the cubic case of Conjecture 1.1 in
https://arxiv.org/abs/2504.12095. The local matching arguments use
adaptations of @bigdegenenergy's regular bipartite matching lemmas.
-/

namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1_H3_R1
open SimpleGraph Classical Finset
open OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1 (coreRank)

def H1 : Prop :=
  let room := fun m c : ℕ => ∀ i ≤ 59, c ≤ i → m+2 ≤ c+([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,3,4,4,5,5,6,7,8,8,9,10,11,12,13,14,15,17,18,20,21,22,24,26,27,29,32,33,35,38,40,43,46,49,52,55,58,62,66,71,77] : List ℕ)[i]?.getD 0
    ∀ k p f r x y m j z a w u i e : ℕ, 10 ≤ k → k≤11 →
    x ≤ p → x+z ≤ e → 4*p+z ≤ f+x+m+3*i+e → 2*j ≤ m → j+2*i ≤ p → a ≤ j → a ≤ z →
    2*j+z ≤ m+a → 2*m≤2*j+z+a+3*w → 12*p+4*m+2*z+2*w≤3*f+3*x+4*j+4*a+5*u+9*i+3*e →
    4*p+2*j+z+2*w ≤ f+x+2*a+2*u+3*i+e → 4*p+2*z+6*w ≤ f+x+3*u+3*i+e →
    m+w ≤ j+u → 3*p+r+u≤164+x+i → f+1 ≤ p → f+3≤2*k → 2*r ≤ p → p ≤ r+k →
    p+f+3 ≤ r+3*k → r+e+1 ≤ p+f → e+4 ≤ r+2*k → j ≤ a+w →
    (∃ n b, n+r+x+i=u+4*p+2*k ∧ b+r≤2*k+f+e ∧ room n b) →
    (∃ n b, b+r ≤ p+f+e ∧ (k=11 → b+x ≤ p+f+r+e ∧ b+x+2*p ≤ p+f+3*r+e+m ∧ b+2*p+r ≤ p+f+e+m+x) ∧
      b+u+3*p+2*r ≤ p+f+e+n+x+i ∧ room n b) →
    (∃ n b, n+j+z=u+a ∧ b+4*p+j+z+a≤2*m+f+e+x+3*i ∧ (n=0 ∨ room n b) ∧ (16 ≤ n ∨ n=0 ∨ n+2 ≤ b)) →
    ((k=10 ∧ i≤2 ∧ f+3 ≤ p ∧ x≤2) ∨ (i=0 ∧ f+3 ≤ p ∧ x≤4 ∧ x ≤ r+2) ∨
      (i=0 ∧ x≤6 ∧ x ≤ r+3 ∧ (f+2 ≤ p ∨ x=0) ∧ (f+3 ≤ p ∨ x≤2 ∧ x ≤ r+1) ∧
      (k=11 → y ≤ f+2*r+8 ∧ a≤1))) → 4*p=2*x+3*i+y+m → False

def H2 : Prop :=
  (let room := fun m c : ℕ => ∀ i ≤ 59, c ≤ i → m+2 ≤ c+([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,2,3,4,4,5,5,6,7,8,8,9,10,11,12,13,14,15,17,18,20,21,22,24,26,27,29,32,33,35,38,40,43,46,49,52,55,58,62,66,71,77] : List ℕ)[i]?.getD 0
    ∀ k p f r x y m j z a w u i e : ℕ, 10 ≤ k → k≤11 →
    x ≤ p → x+z ≤ e → 4*p+z ≤ f+x+m+3*i+e → 2*j ≤ m → j+2*i ≤ p → a ≤ j → a ≤ z →
    2*j+z ≤ m+a → 2*m≤2*j+z+a+3*w → 12*p+4*m+2*z+2*w≤3*f+3*x+4*j+4*a+5*u+9*i+3*e →
    4*p+2*j+z+2*w ≤ f+x+2*a+2*u+3*i+e → 4*p+2*z+6*w ≤ f+x+3*u+3*i+e →
    m+w ≤ j+u → 3*p+r+u≤164+x+i → f+1 ≤ p → f+3≤2*k → 2*r ≤ p → p ≤ r+k →
    p+f+3 ≤ r+3*k → r+e+1 ≤ p+f → e+4 ≤ r+2*k → j ≤ a+w →
    (∃ n b, n+r+x+i=u+4*p+2*k ∧ b+r≤2*k+f+e ∧ room n b) →
    (∃ n b, b+r ≤ p+f+e ∧ (k=11 → b+x ≤ p+f+r+e ∧ b+x+2*p ≤ p+f+3*r+e+m ∧ b+2*p+r ≤ p+f+e+m+x) ∧
      b+u+3*p+2*r ≤ p+f+e+n+x+i ∧ room n b) →
    (∃ n b, n+j+z=u+a ∧ b+4*p+j+z+a≤2*m+f+e+x+3*i ∧ (n=0 ∨ room n b) ∧ (16 ≤ n ∨ n=0 ∨ n+2 ≤ b)) →
    ((k=10 ∧ i≤2 ∧ f+3 ≤ p ∧ x≤2) ∨ (i=0 ∧ f+3 ≤ p ∧ x≤4 ∧ x ≤ r+2) ∨
      (i=0 ∧ x≤6 ∧ x ≤ r+3 ∧ (f+2 ≤ p ∨ x=0) ∧ (f+3 ≤ p ∨ x≤2 ∧ x ≤ r+1) ∧
      (k=11 → y ≤ f+2*r+8 ∧ a≤1))) → 4*p=2*x+3*i+y+m → False) →
  ∀ (t : ℕ) [NeZero t] (J : SimpleGraph (Fin t)) (c : J.Coloring (Fin 2)),
    (∀ x, (J.neighborSet x).ncard = 3) → (∀ T : Finset (Fin t), ∀ m ≤ 14, ¬ (3 ≤ m ∧ ∃ f : Fin m ↪ Fin t, (∀ i, f i ∈ T) ∧ ∀ i j,
      (i.val+1 = j.val ∨ i.val+1 = m ∧ j.val = 0) → J.Adj (f i) (f j))) →
    let dense := fun A : Finset (Fin t) =>
      ∀ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, J.Adj x y ∧ J.Adj x z ∧ y ≠ z
    ∀ B : Finset (Fin t), (∀ A : Finset (Fin t), A.card ≤ 2*B.card → dense A → A ⊆ B) →
    165 ≤ B.card → (∑ x ∈ B, ((univ.filter (J.Adj x)) \ B).card) ≤ 42 →
    (let k := Classical.choose (coreRank c (fun D j => (fun S : Finset (Fin t) => S.filter fun x => (S.filter (J.Adj x)).card = 3)^[j] D)); 10 ≤ k ∧ k ≤ 11) →
    ∃ S ⊆ B, S.Nonempty ∧ dense S ∧ ∃ m : Fin t → Fin t,
      (∀ x, J.Adj x (m x)) ∧ (∀ x, m (m x) = x) ∧ ∀ x ∈ S, m x ∉ S

theorem main : H1 → H2 → OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1.H3 := by
  intro arithmetic graph
  exact graph arithmetic

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1_H3_R1
