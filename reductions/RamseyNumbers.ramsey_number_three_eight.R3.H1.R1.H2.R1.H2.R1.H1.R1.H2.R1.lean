import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Order.Preorder.Finite

-- Credit: @lfzax
/-
Enlarge the graph only while the minimum degree remains exactly five.
This separates the case from the classification of six-regular graphs.
There are two different tasks: bounding the number of maximal classes,
and giving a matching family whose spanning subgraphs can all be checked.
The sizes were obtained by enumeration and compared with McKay's tables
at https://users.cecs.anu.edu.au/~bdm/data/ramsey.html.
-/
namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
open SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∃ C : Fin 27 → SimpleGraph (Fin 16 ⊕ Fin 6),
    ∀ G : SimpleGraph (Fin 16 ⊕ Fin 6),
      Maximal (fun K : SimpleGraph (Fin 16 ⊕ Fin 6) =>
        K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
        ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) G →
      ∃ i, Nonempty (C i ≃g G)

def H2 : Prop :=
  ∃ A : Fin 27 → SimpleGraph (Fin 16 ⊕ Fin 6),
    (∀ i, Maximal (fun K : SimpleGraph (Fin 16 ⊕ Fin 6) =>
      K.CliqueFree 3 ∧ Kᶜ.CliqueFree 7 ∧
      ∃ v, K.degree v = 5 ∧ ∀ w, K.degree v ≤ K.degree w) (A i)) ∧
    (∀ i j, i ≠ j → ¬ Nonempty (A i ≃g A j)) ∧
    ∃ B : Fin 178 → SimpleGraph (Fin 16 ⊕ Fin 6),
      ∀ i (G : SimpleGraph (Fin 16 ⊕ Fin 6)) [DecidableRel G.Adj],
        G ≤ A i → G.CliqueFree 3 → Gᶜ.CliqueFree 7 →
        (∀ v, 5 ≤ G.degree v) → ∃ j, Nonempty (B j ≃g G)

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨C, cover⟩ ⟨A, good, distinct, B, down⟩
  choose f hf using fun i => cover (A i) (good i)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    obtain ⟨e⟩ := hf i
    have u := hf j
    rw [← eq] at u
    obtain ⟨t⟩ := u
    exact distinct i j ne ⟨e.symm.trans t⟩
  refine ⟨B, ?_⟩
  intro G dec tri small v dv least
  have same : dec = fun x y => Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  subst dec
  obtain ⟨K, le, maxK⟩ := Finite.exists_le_maximal
    (p := fun H : SimpleGraph (Fin 16 ⊕ Fin 6) =>
      H.CliqueFree 3 ∧ Hᶜ.CliqueFree 7 ∧
      ∃ x, H.degree x = 5 ∧ ∀ y, H.degree x ≤ H.degree y)
    (a := G) ⟨tri, small, v, dv, least⟩
  obtain ⟨k, hk⟩ := cover K maxK
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective inj k
  obtain ⟨p⟩ := hf i
  obtain ⟨q⟩ := hk
  let e : A i ≃g K := p.symm.trans q
  let D := G.comap e.toEquiv
  let u : D ≃g G := SimpleGraph.Iso.comap e.toEquiv G
  let c : Dᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv u.toEmbedding
  have below : D ≤ A i := by
    intro x y h
    change G.Adj (e x) (e y) at h
    exact e.map_adj_iff.mp (le h)
  have low (z) : 5 ≤ D.degree z := by
    rw [← u.degree_eq, ← dv]
    exact least _
  obtain ⟨j, ⟨iso⟩⟩ := down i D below
    (CliqueFree.comap u.toEmbedding.isContained tri) (CliqueFree.comap c.isContained small) low
  exact ⟨j, ⟨iso.trans u⟩⟩

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
