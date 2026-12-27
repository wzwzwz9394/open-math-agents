import OMAReductions.R_Erdos568_erdos_568_R1

open scoped Classical

namespace OMA.R_Erdos568_erdos_568_R1_H2_R1

/-- In a red K_k-free host find a linear sized pool with many common blue
neighbors for every pair. Repeatedly passing to a large red neighborhood
reduces the forbidden clique size until all red degrees are small. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 1 ≤ D ∧ ∀ (N t : ℕ), D * t ≤ N →
    ∀ C : SimpleGraph (Fin N),
    (¬ ∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ u v, u ≠ v → C.Adj (f u) (f v)) →
    ∃ P : Finset (Fin N), t ≤ P.card ∧
      ∀ A : Finset (Fin N), A ⊆ P → A.card ≤ 2 →
        t ≤ (P.filter fun x => ∀ y ∈ A, ¬ C.Adj x y).card

/-- Greedy peeling lemma. If all induced subgraphs of minimum degree at least
three embed in the pool, restore deleted vertices in reverse order. -/
def H2 : Prop :=
  ∀ (n N : ℕ) (H : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N)) (P : Finset (Fin N)),
    (∀ A : Finset (Fin N), A ⊆ P → A.card ≤ 2 →
      n ≤ (P.filter fun x => ∀ y ∈ A, ¬ C.Adj x y).card) →
    (∀ U : Finset (Fin n), (∀ x ∈ U, 3 ≤ (U.filter (H.Adj x)).card) →
      ∃ g : U → Fin N, Function.Injective g ∧ (∀ x, g x ∈ P) ∧
        ∀ x y : U, H.Adj x y → ¬ C.Adj (g x) (g y)) →
    ∃ g : Fin n → Fin N, Function.Injective g ∧ ∀ x y, H.Adj x y → ¬ C.Adj (g x) (g y)

/-- The remaining embedding problem for minimum-degree-three targets in
a pool with uniformly large common blue neighborhoods. -/
def H3 : Prop :=
  ∀ (k : ℕ) (G : SimpleGraph (Fin k)),
    (∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree →
      ∀ C : SimpleGraph (Fin (C₁ * n)),
        (∃ f : Fin k → Fin (C₁ * n), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
        (∃ g : Fin n → Fin (C₁ * n), Function.Injective g ∧ ∀ u v, T.Adj u v → ¬ C.Adj (g u) (g v))) →
    (∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ (n : ℕ) (C : SimpleGraph (Fin (C₂ * n ^ 2))),
      (∃ f : Fin k → Fin (C₂ * n ^ 2), Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) ∨
      (∃ S : Finset (Fin (C₂ * n ^ 2)), S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ C.Adj u v)) →
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (n N : ℕ) (H : SimpleGraph (Fin n)) (U : Finset (Fin n)),
      (∀ x ∈ U, 3 ≤ (U.filter (H.Adj x)).card) →
      ∀ (C : SimpleGraph (Fin N)) (P : Finset (Fin N)),
      (¬ ∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)) →
      (∀ A : Finset (Fin N), A ⊆ P → A.card ≤ 2 →
        B * ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤
          (P.filter fun x => ∀ y ∈ A, ¬ C.Adj x y).card) →
      ∃ g : U → Fin N, Function.Injective g ∧ (∀ x, g x ∈ P) ∧
        ∀ x y : U, H.Adj x y → ¬ C.Adj (g x) (g y)

theorem main : H1 → H2 → H3 → OMA.R_Erdos568_erdos_568_R1.H2 := by
  intro pool peel core k G ht hc
  obtain ⟨D, hd, hp⟩ := pool k
  obtain ⟨B, hb, he⟩ := core k G ht hc
  refine ⟨D * (B + 2), by exact Nat.mul_pos hd (by omega), ?_⟩
  intro n H hi
  let E := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have hn : n ≤ 2 * E.card := by
    have sub : Finset.univ ⊆ E.image Prod.fst ∪ E.image Prod.snd := by
      intro x _
      obtain ⟨y, h⟩ := hi x
      rcases lt_or_gt_of_ne h.ne with l | l
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y), by simp [E,l,h], rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y,x), by simp [E,l,h.symm], rfl⟩)
    rw [two_mul]
    simpa using (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  let N := D * (B + 2) * E.card
  intro C
  by_cases red : ∃ f : Fin k → Fin N, Function.Injective f ∧ ∀ u v, G.Adj u v → C.Adj (f u) (f v)
  · exact Or.inl red
  right
  obtain ⟨P, _, hP⟩ := hp N ((B + 2) * E.card) (by simp [N, Nat.mul_assoc]) C (by
    rintro ⟨f, hf, ha⟩
    exact red ⟨f, hf, fun u v h => ha u v h.ne⟩)
  apply peel n N H C P
  · intro A hA ha
    apply le_trans _ (hP A hA ha)
    rw [Nat.add_mul]
    omega
  intro U hu
  apply he n N H U hu C P red
  intro A hA ha
  apply le_trans _ (hP A hA ha)
  apply Nat.mul_le_mul (by omega)
  apply Finset.card_le_card
  intro p h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩

end OMA.R_Erdos568_erdos_568_R1_H2_R1
