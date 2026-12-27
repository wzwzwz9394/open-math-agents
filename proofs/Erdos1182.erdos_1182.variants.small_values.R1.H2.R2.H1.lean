import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2

-- Step Erdos1182.erdos_1182.variants.small_values.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R2
-- Credit: @benfavre
-- H1 := ∀ n q : ℕ, (n,q) ∈ [(3, 2), (4, 5)] →     ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = q+1 →     ∃ C : SimpleGraph (Fin (2*n-1)), Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C ∧       ¬ ((⊤ : SimpleGraph (Fin n)) ⊑ Cᶜ) ∧ ¬ (G ⊑ Cᶜ)

/-
For n = 3 and n = 4 a graph on n vertices with q + 1 = n choose 2 edges is complete,
so it suffices to find a maximal triangle-free graph C on 2n - 1 vertices whose
complement has no n-clique. Witnesses: the 5-cycle, and the 7-cycle with the chords
0-3, 1-4, 2-5. Maximality holds because every non-edge of C has a common neighbour.
-/

open SimpleGraph

namespace OMA.E1182H1

/-- The graph on `Fin n` whose edges are the listed pairs. -/
def mk (n : ℕ) (L : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => (a.val, b.val) ∈ L

instance (n : ℕ) (L : List (ℕ × ℕ)) : DecidableRel (mk n L).Adj :=
  fun a b => inferInstanceAs
    (Decidable (a ≠ b ∧ ((a.val, b.val) ∈ L ∨ (b.val, a.val) ∈ L)))

lemma top_of_triangle {V : Type*} (D : SimpleGraph V) {a b c : V}
    (hab : D.Adj a b) (hac : D.Adj a c) (hbc : D.Adj b c) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ D := by
  classical
  exact (not_cliqueFree_iff_top_isContained 3).mp
    (fun hf => hf {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩))

lemma no_triangle {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False) :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ C) := by
  classical
  intro hc
  apply IsContained.not_cliqueFree hc
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp ht
  exact h a b c hab hac hbc

lemma maximal_of {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c, C.Adj a b → C.Adj a c → C.Adj b c → False)
    (hc : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) :
    Maximal (fun D => ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ D)) C := by
  refine ⟨no_triangle C h, fun D hD hle u v huv => ?_⟩
  by_contra hn
  obtain ⟨w, hu, hv⟩ := hc u v huv.ne hn
  exact hD (top_of_triangle D huv (hle hu) (hle hv))

lemma eq_top_of_ncard {n : ℕ} (G : SimpleGraph (Fin n))
    (h : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard ≤ G.edgeSet.ncard) : G = ⊤ := by
  apply edgeSet_injective
  exact Set.eq_of_subset_of_ncard_le (edgeSet_mono le_top) h (Set.toFinite _)

lemma ncard_top (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]

lemma not_top_compl3 {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c, Cᶜ.Adj a b → Cᶜ.Adj a c → Cᶜ.Adj b c → False) :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ Cᶜ) := no_triangle Cᶜ h

lemma not_top_compl4 {V : Type*} (C : SimpleGraph V)
    (h : ∀ a b c d, Cᶜ.Adj a b → Cᶜ.Adj a c → Cᶜ.Adj a d → Cᶜ.Adj b c → Cᶜ.Adj b d →
      Cᶜ.Adj c d → False) :
    ¬ ((⊤ : SimpleGraph (Fin 4)) ⊑ Cᶜ) := by
  rintro ⟨f⟩
  have e (i j : Fin 4) (hij : i ≠ j) : Cᶜ.Adj (f i) (f j) := f.toHom.map_adj (by simpa using hij)
  exact h _ _ _ _ (e 0 1 (by decide)) (e 0 2 (by decide)) (e 0 3 (by decide))
    (e 1 2 (by decide)) (e 1 3 (by decide)) (e 2 3 (by decide))

abbrev C5 : SimpleGraph (Fin 5) := mk 5 [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]

abbrev C7 : SimpleGraph (Fin 7) :=
  mk 7 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (0, 6), (0, 3), (1, 4), (2, 5)]

end OMA.E1182H1

open OMA.E1182H1 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2.H1 := by
  intro n q hnq G _ hG
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnq
  rcases hnq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hG' : G = ⊤ := eq_top_of_ncard G (by rw [ncard_top, hG]; decide)
    subst hG'
    have hc : ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ C5ᶜ) := not_top_compl3 C5 (by decide)
    exact ⟨C5, maximal_of C5 (by decide) (by decide), hc, hc⟩
  · have hG' : G = ⊤ := eq_top_of_ncard G (by rw [ncard_top, hG]; decide)
    subst hG'
    have hc : ¬ ((⊤ : SimpleGraph (Fin 4)) ⊑ C7ᶜ) := not_top_compl4 C7 (by decide)
    exact ⟨C7, maximal_of C7 (by decide) (by decide), hc, hc⟩
