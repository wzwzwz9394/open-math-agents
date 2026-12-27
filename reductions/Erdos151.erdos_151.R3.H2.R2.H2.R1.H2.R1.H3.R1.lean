import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H3.R1 of step Erdos151.erdos_151.R3.H2.R2.H2.R1.H2.R1.H3
-- Credit: @ThatServerGuy

/-!
# Two bounds on a higher jump

A witness on 66 vertices keeps the first higher jump above order 66.
The second bound is a local extremal graph statement for every cap b.
It uses only the free-set cap, the first exchange property and failure
of a triangle-free hitting subgraph. Taking b = H(n) - 1 cuts the
remaining orders down to 2n + 46 ≤ H(n)².
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1

open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ n : ℕ, n ≤ 66 → Erdos151.H n ≤ 13

def H2 : Prop := ∀ (n b : ℕ) (G : SimpleGraph (Fin n)), 13 ≤ b → 2 ≤ n →
  (∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b) →
  (∀ C : Finset (Fin n), 2 * C.card ≤ n →
      (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      let out := fun S : Finset (Fin n) => S ⊆ Cᶜ ∧
        ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
          ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
      ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
        (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
        ∃ S A : Finset (Fin n), out S ∧
          A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
          (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
          n < S.card + A.card + G.cliqueTransversalNumber) →
  (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  4*n + 90 ≤ 2*b*b + 4*b

def H3 : Prop := ∀ (m : ℕ) (G : SimpleGraph (Fin (m+1))),
  let V := Fin (m+1)
  let h := Erdos151.H (m+1)
  let τ := G.cliqueTransversalNumber
  (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
  (∀ (u v : V) (C : Finset V),
    (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
      G.Adj x y → x ∈ C ∨ y ∈ C) →
    (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < h) →
  67 ≤ m+1 → 14 ≤ h → 2*(m+1) + 46 ≤ h*h →
  Erdos151.H m < h →
  (∀ v, (univ.filter (G.Adj v)).card < h) →
  (¬ ∃ F : SimpleGraph V, F.CliqueFree 3 ∧
    ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
  (∃ U : Finset V, U.Nonempty ∧ ∀ v ∈ U,
    let N := U.filter (G.Adj v)
    2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) →
  (∀ S : Finset V,
    (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ S) →
    (∀ T, (∀ C, G.IsBigMaximalClique C → ¬ C ⊆ T) → T.card ≤ S.card) →
    6 * (m + 1 - S.card) + (∑ a ∈ S, (S.filter (G.Adj a)).card) ≤
      2 * ((h - 1) * S.card) + 4 * (Sᶜ.filter fun x =>
        ∃ C, G.IsBigMaximalClique C ∧ C.card = 2 ∧ x ∈ C ∧ C.erase x ⊆ S).card) →
  (∀ C : Finset V, 2 * C.card ≤ m+1 →
    (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
    let out := fun S : Finset V => S ⊆ Cᶜ ∧ ∀ t ⊆ S, G.IsClique (t : Set V) → 2 ≤ t.card →
      ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
    (∀ R : SimpleGraph V, R.CliqueFree 3 →
      (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
      ∃ S A : Finset V, out S ∧
        A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set V) ∧
        (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
        m+1 < S.card + A.card + τ) ∧
    (∀ T : SimpleGraph V, T.CliqueFree 3 →
      ∀ k : ℕ, (∀ A ⊆ C, T.IsIndepSet (A : Set V) → A.card ≤ k) →
      (∀ S : Finset V, out S → S.card + k + τ ≤ (m+1) + 1) →
      ∀ I J : Finset V, G.IsIndepSet (I : Set V) →
        G.IsIndepSet (J : Set V) → Disjoint I J →
        ∃ S : Finset V, out S ∧ (Disjoint S I ∨ Disjoint S J) ∧
          m+1 < S.card + k + τ)) →
  τ ≤ (m+1) - h

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1.H3 := by
  intro lower upper left m G _V _h _tau dia pair _lo hi jump deg nohit core wt exchange
  by_contra! bad
  have cap (S : Finset (Fin (m+1))) (free : ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) :
      S.card ≤ Erdos151.H (m+1)-1 := by
    have cover : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      obtain ⟨x,hx,h⟩ := not_subset.mp (free _ ht)
      exact ⟨x,hx,mem_compl.mpr h⟩
    have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
      Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,cover,rfl⟩
    rw [card_compl,Fintype.card_fin] at h
    omega
  have nh : ¬ ∃ F : SimpleGraph (Fin (m+1)), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
    rintro ⟨F,_,tf,h⟩
    exact nohit ⟨F,tf,h⟩
  have n67 : 67 ≤ m+1 := by
    by_contra! small
    have := lower (m+1) (by omega)
    omega
  have bd := upper (m+1) (Erdos151.H (m+1)-1) G (by omega) (by omega) cap
    (fun C sz touch => (exchange C sz touch).1) nh
  have cut : 2*(m+1)+46 ≤ Erdos151.H (m+1)*Erdos151.H (m+1) := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (show 1 ≤ Erdos151.H (m+1) by omega)
    rw [ea, Nat.add_sub_cancel_left] at bd
    rw [ea]
    nlinarith
  exact bad.not_ge (left m G dia pair n67 hi cut jump deg nohit core wt exchange)

end OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1
