import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @ThatServerGuy

/-!
# The order-61 obstruction and its links

H1 extracts a minimal obstruction to hitting maximal cliques by a
triangle-free subgraph. It has a rank inequality, at least two triangles
through each edge, and more link edges than link vertices at every centre.

H4 is the finite local signing problem. It asks for a centre of degree at
least ten or a degree-nine centre with too many link edges and neighbours
of degree at least nine. This step has no free-set cap assumption.

H2 converts either outcome into a full free set and an upper bound on
its weighted contacts. H3 is an opposing lower bound using replacement
pairs. Both of these steps are independent of signing minimality.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  ∃ J : SimpleGraph (Fin n),
  let V := Fin n
  let good := fun L : SimpleGraph V =>
    ∃ F : SimpleGraph V, F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set V) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v)

def H2 : Prop := ∀ (n : ℕ) (G J : SimpleGraph (Fin n)) (v : Fin n),
  let V := Fin n
  let N := fun x => univ.filter (G.Adj x)
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  let p := fun x => (univ.filter (A x)).card
  let free := fun S : Finset V => ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let w := fun (S : Finset V) (y : V) =>
    2*(S.filter (G.Adj y)).card - (S.filter (A y)).card
  let P := univ.filter (J.Adj v)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let h := (P.filter fun x => 9 ≤ (univ.filter (J.Adj x)).card).card
  n = 61 → (∀ S, free S → S.card ≤ 12) →
  (∀ x, (N x).card ≤ 12) → (∀ x, p x = 0 ∨ 5 ≤ p x) →
  (∀ u z, u ≠ z → ¬ G.Adj u z → ∃ w, G.Adj u w ∧ G.Adj z w) →
  J ≤ G → (∀ x y, J.Adj x y → 2 ≤ ((univ.filter (J.Adj x)).filter (J.Adj y)).card) →
  (∀ x, (univ.filter (J.Adj x)).Nonempty → 8 ≤ (univ.filter (J.Adj x)).card) →
  9 ≤ P.card → 91 ≤ M + 7*P.card + h →
  ∃ S : Finset V, S.card = 12 ∧ free S ∧ v ∉ S ∧
      P ⊆ S ∧ P ⊆ univ.filter (A v) ∧ (∀ x ∈ P, 8 ≤ p x) ∧
      (∀ s ∈ S \ P, p s = 0 → G.Adj v s) ∧
      (∑ y ∈ Sᶜ, (4 - w S y)) ≤ 24 ∧
      M + 7*P.card + h + (∑ y ∈ Sᶜ.erase v, (w S y - 4)) +
        (∑ x ∈ S \ P, (min 4 (p x) + 2*(12 - (N x).card))) ≤ 72 + (∑ y ∈ Sᶜ, (4 - w S y))

def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n)),
  let V := Fin n
  let N := fun x => univ.filter (G.Adj x)
  let A := fun x y => G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z
  let p := fun x => (univ.filter (A x)).card
  let free := fun S : Finset V => ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S
  let w := fun (S : Finset V) (y : V) =>
    2*(S.filter (G.Adj y)).card - (S.filter (A y)).card
  n = 61 → (∀ S, free S → S.card ≤ 12) →
  (∀ x, (N x).card ≤ 12) → (∀ x, p x = 0 ∨ 5 ≤ p x) →
  9 ≤ P.card → P.card ≤ 10 →
  (S.card = 12 ∧ free S ∧ v ∉ S ∧
      P ⊆ S ∧ P ⊆ univ.filter (A v) ∧ (∀ x ∈ P, 8 ≤ p x) ∧
      (∀ s ∈ S \ P, p s = 0 → G.Adj v s)) →
  15 + (∑ y ∈ Sᶜ, (4 - w S y)) ≤ P.card + 24 + (∑ y ∈ Sᶜ.erase v, (w S y - 4)) +
        (∑ x ∈ S \ P, (min 4 (p x) + 2*(12 - (N x).card)))

def H4 : Prop := ∀ (n : ℕ) (G J : SimpleGraph (Fin n)),
  let V := Fin n
  let good := fun L : SimpleGraph V =>
    ∃ F : SimpleGraph V, F ≤ L ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set V) →
        ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
  let P := fun v => univ.filter (J.Adj v)
  let q := fun v => (P v).card
  let M := fun v => ∑ x ∈ P v, ((P v).filter (J.Adj x)).card
  let high := fun v => ((P v).filter fun x => 9 ≤ q x).card
  J ≤ G ∧ ¬ good J ∧ (∀ L, L < J → good L) ∧
  J.edgeFinset.card ≤ (J.cliqueFinset 3).card ∧
  (∀ v u, J.Adj v u → 2 ≤ ((P v).filter (J.Adj u)).card) ∧
  (∀ v, (P v).Nonempty → 8 ≤ q v ∧ 2*q v + 2 ≤ M v) →
  ∃ v, 10 ≤ q v ∨ (q v = 9 ∧ 28 ≤ M v + high v)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro get squeeze count critical n G _V _N _A _p _c hn dia cap deg nh pos _ng _pair _ex _out
  obtain ⟨J,sub,bad,least,rank,two,many⟩ := get n G nh
  obtain ⟨v,hv⟩ := critical n G J ⟨sub,bad,least,rank,two,many⟩
  let P := univ.filter (J.Adj v)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let h := (P.filter fun x => 9 ≤ (univ.filter (J.Adj x)).card).card
  change 10 ≤ P.card ∨ (P.card = 9 ∧ 28 ≤ M + h) at hv
  have q : 9 ≤ P.card := by omega
  have edge : 2*P.card + 2 ≤ M := (many v (card_pos.mp (by change 0 < P.card; omega))).2
  have pressure : 91 ≤ M + 7*P.card + h := by omega
  obtain ⟨S,sz,fr,nv,ps,pa,big,links,low,bd⟩ :=
    squeeze n G J v hn cap deg pos dia sub two (fun x ne => (many x ne).1) q pressure
  have small : P.card ≤ 10 := by
    unfold M h P at *
    omega
  have cost := count n G v S P hn cap deg pos q small ⟨sz,fr,nv,ps,pa,big,links⟩
  exfalso
  unfold M h P at *
  omega

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
