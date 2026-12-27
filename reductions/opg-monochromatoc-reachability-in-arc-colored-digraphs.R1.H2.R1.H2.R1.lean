import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1

-- Credit: @para1lel

namespace OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1_H2_R1

open OMA.S_opg_monochromatoc_reachability_in_arc_colored_digraphs
open Relation

/-!
If each strongly connected component admits a bipartition, one stable set
absorbs every vertex by a single arc. On a bipartite component, take the fixed
point of the composition of two order-reversing maps. Each sends a set on
one side to the vertices on the other side with no arc into that set. Then
remove a sink component and every vertex with an arc to its chosen set, and
repeat. The remaining hypotheses concern digraphs with a nonbipartite
strongly connected component, with or without a pair of opposite arcs.
-/

private theorem bipartiteKernel {V : Type} (R : V → V → Prop) (S : Set V) (side : V → Bool)
    (cross : ∀ ⦃u v⦄, u ∈ S → v ∈ S → R u v → side u ≠ side v) :
    ∃ K ⊆ S, (∀ u ∈ K, ∀ v ∈ K, ¬ R u v) ∧
      ∀ u ∈ S, u ∈ K ∨ ∃ v ∈ K, R u v := by
  classical
  let avoid (b : Bool) (A : Set V) : Set V :=
    {u | u ∈ S ∧ side u = b ∧ ∀ v ∈ A, ¬ R u v}
  have anti (b : Bool) : Antitone (avoid b) :=
    fun _ _ h _ hu => ⟨hu.1, hu.2.1, fun v hv => hu.2.2 v (h hv)⟩
  let f : Set V →o Set V :=
    ⟨fun A => avoid false (avoid true A), fun _ _ h => anti false (anti true h)⟩
  let A := f.lfp
  let B := avoid true A
  have fix : avoid false B = A := f.map_lfp
  have a_spec {u : V} : u ∈ A ↔ u ∈ S ∧ side u = false ∧ ∀ v ∈ B, ¬ R u v := by
    rw [← Set.ext_iff.mp fix u]
    rfl
  have b_spec {u : V} : u ∈ B ↔ u ∈ S ∧ side u = true ∧ ∀ v ∈ A, ¬ R u v := Iff.rfl
  refine ⟨A ∪ B, ?_, ?_, ?_⟩
  · rintro u (hu | hu)
    · exact (a_spec.mp hu).1
    · exact (b_spec.mp hu).1
  · intro u hu v hv huv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · obtain ⟨huS, huc, _⟩ := a_spec.mp hu
      obtain ⟨hvS, hvc, _⟩ := a_spec.mp hv
      exact cross huS hvS huv (huc.trans hvc.symm)
    · exact (a_spec.mp hu).2.2 v hv huv
    · exact (b_spec.mp hu).2.2 v hv huv
    · obtain ⟨huS, huc, _⟩ := b_spec.mp hu
      obtain ⟨hvS, hvc, _⟩ := b_spec.mp hv
      exact cross huS hvS huv (huc.trans hvc.symm)
  · intro u hu
    by_cases h : ∃ v ∈ A ∪ B, R u v
    · exact Or.inr h
    · refine Or.inl ?_
      cases hc : side u
      · exact Or.inl (a_spec.mpr ⟨hu, hc, fun v hv hR => h ⟨v, Or.inr hv, hR⟩⟩)
      · exact Or.inr (b_spec.mpr ⟨hu, hc, fun v hv hR => h ⟨v, Or.inl hv, hR⟩⟩)

private theorem componentKernel {V : Type} [Fintype V] (G : Digraph V) (side : V → Bool)
    (cross : ∀ u v, u ≠ v → G.Adj u v → ReflTransGen G.Adj v u → side u ≠ side v) :
    ∃ K, IsStable G K ∧ ∀ u, u ∈ K ∨ ∃ v ∈ K, G.Adj u v := by
  classical
  let R := fun u v : V => u ≠ v ∧ G.Adj u v
  suffices all : ∀ S : Finset V, ∃ K : Set V, K ⊆ (S : Set V) ∧
      (∀ u ∈ K, ∀ v ∈ K, ¬ R u v) ∧ ∀ u ∈ S, u ∈ K ∨ ∃ v ∈ K, R u v by
    obtain ⟨K, _, stable, absorb⟩ := all Finset.univ
    refine ⟨K, fun u hu v hv hne huv => stable u hu v hv ⟨hne, huv⟩, ?_⟩
    intro u
    rcases absorb u (Finset.mem_univ _) with h | ⟨v, hv, _, huv⟩
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, huv⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · let rel := fun u v : V => u ∈ S ∧ v ∈ S ∧ R u v
      let reach (u : V) := S.filter (ReflTransGen rel u)
      obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image S (fun u => (reach u).card) hS
      let C := reach r
      have hrC : r ∈ C := Finset.mem_filter.mpr ⟨hr, ReflTransGen.refl⟩
      have equalReach (u : V) (hu : u ∈ C) : reach u = C := by
        obtain ⟨huS, hru⟩ := Finset.mem_filter.mp hu
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          obtain ⟨hvS, huv⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvS, hru.trans huv⟩
        · exact hmin u huS
      have noExit {u v : V} (hu : u ∈ C) (hv : v ∈ S) (h : R u v) : v ∈ C := by
        rw [← equalReach u hu]
        exact Finset.mem_filter.mpr ⟨hv, ReflTransGen.single ⟨(Finset.mem_filter.mp hu).1, hv, h⟩⟩
      have crossC {u v : V} (hu : u ∈ C) (hv : v ∈ C) (h : R u v) : side u ≠ side v := by
        have hback : u ∈ reach v := equalReach v hv ▸ hu
        have path : ReflTransGen rel v u := (Finset.mem_filter.mp hback).2
        have lift (a b : V) (p : rel a b) : G.Adj a b := p.2.2.2
        exact cross u v h.1 h.2 (ReflTransGen.mono lift v u path)
      obtain ⟨K, hKC, stableK, absorbK⟩ := bipartiteKernel R (C : Set V) side
        (fun {_ _} hu hv h => crossC hu hv h)
      let U := S.filter (fun u => u ∉ C ∧ ∀ v ∈ K, ¬ R u v)
      have hUS : U ⊆ S := Finset.filter_subset _ _
      have hU : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hUS, fun he =>
        (Finset.mem_filter.mp (show r ∈ U from he ▸ hr)).2.1 hrC⟩
      obtain ⟨L, hLU, stableL, absorbL⟩ := ih U hU
      have hCS : C ⊆ S := Finset.filter_subset _ _
      refine ⟨K ∪ L, ?_, ?_, ?_⟩
      · rintro u (hu | hu)
        · exact hCS (hKC hu)
        · exact hUS (hLU hu)
      · intro u hu v hv huv
        rcases hu with hu | hu <;> rcases hv with hv | hv
        · exact stableK u hu v hv huv
        · exact (Finset.mem_filter.mp (hLU hv)).2.1 (noExit (hKC hu) (hUS (hLU hv)) huv)
        · exact (Finset.mem_filter.mp (hLU hu)).2.2 v hv huv
        · exact stableL u hu v hv huv
      · intro u hu
        by_cases hC : u ∈ C
        · rcases absorbK u hC with h | ⟨v, hv, hh⟩
          · exact Or.inl (Or.inl h)
          · exact Or.inr ⟨v, Or.inl hv, hh⟩
        by_cases hK : ∃ v ∈ K, R u v
        · obtain ⟨v, hv, hh⟩ := hK
          exact Or.inr ⟨v, Or.inl hv, hh⟩
        have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, hC, fun v hv hh => hK ⟨v, hv, hh⟩⟩
        rcases absorbL u huU with h | ⟨v, hv, hh⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨v, Or.inr hv, hh⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      exact ⟨∅, by simp, by simp, by simp⟩

private theorem extendFamily {V : Type} {k m n : ℕ} (G : Digraph V) (col : V → V → Fin k)
    (hmn : m ≤ n) (I : Fin m → Set V) (stable : ∀ i, IsStable G (I i))
    (absorb : ∀ v, v ∈ (⋃ i, I i) ∨ ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
        TransGen (fun x y => G.Adj x y ∧ col x y = c) v s) :
    ∃ J : Fin n → Set V, (∀ i, IsStable G (J i)) ∧
      ∀ v, v ∈ (⋃ i, J i) ∨ ∃ s ∈ (⋃ i, J i), ∃ c : Fin k,
        TransGen (fun x y => G.Adj x y ∧ col x y = c) v s := by
  let J (i : Fin n) := if hi : i.val < m then I ⟨i.val, hi⟩ else ∅
  have incl : (⋃ i, I i) ⊆ (⋃ i, J i) := by
    intro u hu
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
    exact Set.mem_iUnion.mpr ⟨Fin.castLE hmn i, by simpa [J, i.isLt] using hi⟩
  refine ⟨J, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < m
    · simpa only [J, dif_pos hi] using stable ⟨i.val, hi⟩
    · simp [J, hi, IsStable]
  · intro v
    rcases absorb v with h | ⟨s, hs, c, hc⟩
    · exact Or.inl (incl h)
    · exact Or.inr ⟨s, incl hs, c, hc⟩

/-- The oriented residual case, where at least one strongly connected component is nonbipartite. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
    (∃ x : V, TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x) →
    (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (¬ ∃ side : V → Bool, ∀ u v, u ≠ v → G.Adj u v → ReflTransGen G.Adj v u → side u ≠ side v) →
    (∀ u v, u ≠ v → G.Adj u v → ¬ G.Adj v u) →
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v, v ∈ (⋃ i, I i) ∨ ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
        TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

/-- The residual case with a pair of opposite arcs. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, ∀ (V : Type) [Fintype V] (G : Digraph V) (col : V → V → Fin k),
    (∃ x : V, TransGen (fun u v => u ≠ v ∧ G.Adj u v) x x) →
    (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (¬ ∃ side : V → Bool, ∀ u v, u ≠ v → G.Adj u v → ReflTransGen G.Adj v u → side u ≠ side v) →
    (∃ u v, u ≠ v ∧ G.Adj u v ∧ G.Adj v u) →
    ∃ I : Fin n → Set V, (∀ i, IsStable G (I i)) ∧
      ∀ v, v ∈ (⋃ i, I i) ∨ ∃ s ∈ (⋃ i, I i), ∃ c : Fin k,
        TransGen (fun x y => G.Adj x y ∧ col x y = c) v s

theorem main : H1 → H2 → OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨m₁, solve₁⟩ := h1 k hk
  obtain ⟨m₂, solve₂⟩ := h2 k hk
  refine ⟨max 1 (max m₁ m₂), ?_⟩
  intro V _ G col cyclic noncomplete
  by_cases bipart : ∃ side : V → Bool, ∀ u v, u ≠ v → G.Adj u v → ReflTransGen G.Adj v u → side u ≠ side v
  · obtain ⟨side, hside⟩ := bipart
    obtain ⟨K, stable, absorb⟩ := componentKernel G side hside
    refine extendFamily G col (le_max_left _ _) (fun _ : Fin 1 => K) (fun _ => stable) ?_
    intro u
    rcases absorb u with h | ⟨v, hv, huv⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨0, h⟩)
    · exact Or.inr ⟨v, Set.mem_iUnion.mpr ⟨0, hv⟩, col u v, TransGen.single ⟨huv, rfl⟩⟩
  by_cases pair : ∃ u v, u ≠ v ∧ G.Adj u v ∧ G.Adj v u
  · obtain ⟨I, stable, absorb⟩ := solve₂ V G col cyclic noncomplete bipart pair
    exact extendFamily G col ((le_max_right _ _).trans (le_max_right _ _)) I stable absorb
  · have orient : ∀ u v, u ≠ v → G.Adj u v → ¬ G.Adj v u := fun u v hne huv hvu =>
      pair ⟨u, v, hne, huv, hvu⟩
    obtain ⟨I, stable, absorb⟩ := solve₁ V G col cyclic noncomplete bipart orient
    exact extendFamily G col ((le_max_left _ _).trans (le_max_right _ _)) I stable absorb

end OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1_H2_R1_H2_R1
