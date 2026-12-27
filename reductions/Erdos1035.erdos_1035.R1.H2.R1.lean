import OMAReductions.R_Erdos1035_erdos_1035_R1

namespace OMA.R_Erdos1035_erdos_1035_R1_H2_R1

open scoped Classical

/-- A finite matching criterion. For a Hall obstruction S, let T be the
complement of its neighborhood. Then |S| + |T| > |A|. Whichever of S,T
is small violates expansion, and if both are large they violate mixing. -/
def H1 : Prop :=
  ∀ (A : Type) [Fintype A] (R : A → A → Prop) (t : ℕ),
    (∀ S : Finset A, S.card ≤ t →
      S.card ≤ (Finset.univ.filter fun y => ∃ x ∈ S, R x y).card) ∧
    (∀ T : Finset A, T.card ≤ t →
      T.card ≤ (Finset.univ.filter fun x => ∃ y ∈ T, R x y).card) ∧
    (∀ S T : Finset A, t < S.card → t < T.card → ∃ x ∈ S, ∃ y ∈ T, R x y) →
    ∃ f : A → A, Function.Injective f ∧ ∀ x, R x (f x)

/-- Find a bipartition and an initial labeling with expansion and mixing
for the common neighborhoods. No simultaneous choice of slots is required. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, K * (2 ^ n - G.degree v) < 2 ^ n) →
      ∃ (P : (Fin n → Bool) → Prop) (e : (Fin n → Bool) ≃ Fin (2 ^ n)) (t : ℕ),
        (∀ x y : (Fin n → Bool), (SimpleGraph.hypercube n).Adj x y → (P x ↔ ¬ P y)) ∧
        let A := Subtype P
        ∃ R : A → A → Prop,
        (∀ x y : A, R x y → ∀ z : (Fin n → Bool),
          (SimpleGraph.hypercube n).Adj x.val z → G.Adj (e y.val) (e z)) ∧
        (∀ S : Finset A, S.card ≤ t →
          S.card ≤ (Finset.univ.filter fun y => ∃ x ∈ S, R x y).card) ∧
        (∀ T : Finset A, T.card ≤ t →
          T.card ≤ (Finset.univ.filter fun x => ∃ y ∈ T, R x y).card) ∧
        (∀ S T : Finset A, t < S.card → t < T.card → ∃ x ∈ S, ∃ y ∈ T, R x y)

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos1035_erdos_1035_R1.H2 := by
  intro matchSlots place
  obtain ⟨K, N, hk, hp⟩ := place
  refine ⟨K, N, hk, ?_⟩
  intro n hn G inst hd
  obtain ⟨P, e, t, cut, R, valid, good⟩ := hp n hn G hd
  obtain ⟨f, inj, ok⟩ := matchSlots (Subtype P) R t good
  let g : (Fin n → Bool) → (Fin n → Bool) := fun x => if h : P x then (f ⟨x, h⟩).val else x
  have gi : Function.Injective g := by
    intro x y h
    unfold g at h
    split at h <;> split at h
    · exact congrArg Subtype.val (inj (Subtype.ext h))
    · rename_i hx hy
      exact (hy (h ▸ (f ⟨x, hx⟩).property)).elim
    · rename_i hx hy
      exact (hx (h.symm ▸ (f ⟨y, hy⟩).property)).elim
    · exact h
  have edge : ∀ x y : (Fin n → Bool), (SimpleGraph.hypercube n).Adj x y → P x →
      G.Adj (e (g x)) (e (g y)) := by
    intro x y a hx
    have hy := (cut x y a).mp hx
    simpa only [g, dif_pos hx, dif_neg hy] using valid _ _ (ok ⟨x, hx⟩) y a
  refine ⟨⟨⟨e ∘ g, ?_⟩, e.injective.comp gi⟩⟩
  intro x y a
  by_cases hx : P x
  · exact edge x y a hx
  · exact (edge y x a.symm ((cut y x a.symm).mpr hx)).symm

end OMA.R_Erdos1035_erdos_1035_R1_H2_R1
