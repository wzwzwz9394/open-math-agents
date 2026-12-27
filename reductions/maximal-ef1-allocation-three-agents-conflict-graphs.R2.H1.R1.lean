import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2

/-!
Structural reduction of the identical-valuation three-agent conflict-graph EF1 problem.

We prove four elimination theorems:
1. Disconnected graphs reduce to connected components by opposite-order pairing.
2. Graphs with a universal vertex reduce to `G - v`.
3. Every connected graph with maximum degree at most 2 admits a complete EF1 allocation,
   obtained from any leximin proper 3-coloring via Kempe component swaps and internal path cuts.
4. Every graph either has independence number at most 2 (solved by `bounded_completion`),
   has an independent set of size at least 3 complete to its complement (solved by greedy
   minimum-bundle 3-partition, covering all complete multipartite graphs), or has at least 5
   vertices, maximum degree at least 3, no universal vertex, and independence number at least 3.

The remaining connected core is split by chromatic number into bipartite (`H1`),
non-bipartite 3-colorable (`H2`), and non-3-colorable (`H3`) instances.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R1

open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
  (IsFeasible IsMaximal IsEF1)

/-- Connected bipartite instances in the reduced core (`χ(G) = 2`, `Δ(G) ≥ 3`, `5 ≤ m`). -/
def H1 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    G.Connected →
    (∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj v u) →
    (∃ v, ∃ S : Finset (Fin m), 3 ≤ S.card ∧ ∀ u ∈ S, G.Adj v u) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (_ j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    (∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A

/-- Connected non-bipartite 3-colorable instances in the reduced core (`χ(G) = 3`, `Δ(G) ≥ 3`). -/
def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    G.Connected →
    (∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj v u) →
    (∃ v, ∃ S : Finset (Fin m), 3 ≤ S.card ∧ ∀ u ∈ S, G.Adj v u) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (_ j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    (¬ ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A

/-- Connected non-3-colorable instances in the reduced core (`χ(G) ≥ 4`, `Δ(G) ≥ 3`). -/
def H3 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
    (∀ g, 0 < w g) →
    G.Connected →
    (∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj v u) →
    (∃ v, ∃ S : Finset (Fin m), 3 ≤ S.card ∧ ∀ u ∈ S, G.Adj v u) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (_ j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)) →
    (¬ ∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A

lemma ef1_iff_nat {m : ℕ} (w : Fin m → ℕ) (A : Fin 3 → Finset (Fin m)) :
    IsEF1 (fun _ g => (w g : ℝ)) A ↔
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, w h ≤ ∑ h ∈ A i, w h := by
  constructor <;> intro h i j
  · rcases h i j with he | ⟨g, hg, hle⟩
    · exact Or.inl he
    · dsimp only at hle
      exact Or.inr ⟨g, hg, by exact_mod_cast hle⟩
  · rcases h i j with he | ⟨g, hg, hle⟩
    · exact Or.inl he
    · refine Or.inr ⟨g, hg, ?_⟩
      dsimp only
      exact_mod_cast hle

lemma perm_ef1 {m : ℕ} (w : Fin m → ℕ) (A : Fin 3 → Finset (Fin m))
    (p : Equiv.Perm (Fin 3)) (h : IsEF1 (fun _ g => (w g : ℝ)) A) :
    IsEF1 (fun _ g => (w g : ℝ)) (fun i => A (p i)) := by
  intro i j
  exact h (p i) (p j)

lemma sort_fin3_le (f : Fin 3 → ℕ) :
    ∃ p : Equiv.Perm (Fin 3), f (p 0) ≤ f (p 1) ∧ f (p 1) ≤ f (p 2) := by
  by_cases h01 : f 0 ≤ f 1
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨Equiv.refl _, h01, h12⟩
    · by_cases h02 : f 0 ≤ f 2
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> omega
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 2), ?_, ?_⟩
        · simp [Equiv.swap_apply_def]; omega
        · simp [Equiv.swap_apply_def]; omega
  · by_cases h02 : f 0 ≤ f 2
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> omega
    · by_cases h12 : f 1 ≤ f 2
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ?_, ?_⟩
        · simp [Equiv.swap_apply_def]; omega
        · simp [Equiv.swap_apply_def]; omega
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩ <;> simp [Equiv.swap_apply_def] <;> omega

lemma sort_fin3_ge (f : Fin 3 → ℕ) :
    ∃ p : Equiv.Perm (Fin 3), f (p 2) ≤ f (p 1) ∧ f (p 1) ≤ f (p 0) := by
  obtain ⟨p, h01, h12⟩ := sort_fin3_le f
  refine ⟨(Equiv.swap 0 2).trans p, ?_, ?_⟩
  · simpa [Equiv.swap_apply_def] using h01
  · simpa [Equiv.swap_apply_def] using h12

lemma disconnected_split {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin m))
    (hnc : ¬ G.Connected) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hnp : ¬ G.Preconnected := fun hp => hnc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnp
  push Not at hnp
  obtain ⟨u₀, v₀, hnr⟩ := hnp
  let S : Finset (Fin m) := Finset.univ.filter (fun x => G.Reachable u₀ x)
  refine ⟨S, ⟨u₀, by simp [S]⟩, ⟨v₀, by simp [S, hnr]⟩, ?_⟩
  intro u hu v hv hadj
  have hru : G.Reachable u₀ u := (Finset.mem_filter.mp hu).2
  have hrv : ¬ G.Reachable u₀ v := by
    intro h
    exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  exact hrv (hru.trans hadj.reachable)

lemma pair_opposite_order {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin m → ℕ)
    (S : Finset (Fin m)) (hsep : ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v)
    (A B : Fin 3 → Finset (Fin m))
    (hAsub : ∀ i, A i ⊆ S) (hBsub : ∀ i, B i ⊆ Sᶜ)
    (hAf : IsFeasible G A) (hBf : IsFeasible G B)
    (hAm : ∀ u ∈ S, (∀ i, u ∉ A i) → ∀ i, ∃ x ∈ A i, G.Adj u x)
    (hBm : ∀ u ∈ Sᶜ, (∀ i, u ∉ B i) → ∀ i, ∃ x ∈ B i, G.Adj u x)
    (hAe : IsEF1 (fun _ g => (w g : ℝ)) A) (hBe : IsEF1 (fun _ g => (w g : ℝ)) B) :
    ∃ C : Fin 3 → Finset (Fin m), IsFeasible G C ∧ IsMaximal G C ∧
      IsEF1 (fun _ g => (w g : ℝ)) C := by
  obtain ⟨p, hp01, hp12⟩ := sort_fin3_le (fun i => ∑ g ∈ A i, w g)
  obtain ⟨q, hq21, hq10⟩ := sort_fin3_ge (fun i => ∑ g ∈ B i, w g)
  let A' : Fin 3 → Finset (Fin m) := fun i => A (p i)
  let B' : Fin 3 → Finset (Fin m) := fun i => B (q i)
  let C : Fin 3 → Finset (Fin m) := fun i => A' i ∪ B' i
  have hABdisj : ∀ i j, Disjoint (A' i) (B' j) := by
    intro i j
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_compl.mp (hBsub (q j) hxB)) (hAsub (p i) hxA)
  have hAe' := (ef1_iff_nat w A').mp (perm_ef1 w A p hAe)
  have hBe' := (ef1_iff_nat w B').mp (perm_ef1 w B q hBe)
  have hAmono : ∀ i j : Fin 3, i ≤ j → ∑ g ∈ A' i, w g ≤ ∑ g ∈ A' j, w g := by
    intro i j hij
    match i, j with
    | 0, 0 => exact le_rfl
    | 0, 1 => exact hp01
    | 0, 2 => exact hp01.trans hp12
    | 1, 0 => exact (absurd hij (by decide))
    | 1, 1 => exact le_rfl
    | 1, 2 => exact hp12
    | 2, 0 => exact (absurd hij (by decide))
    | 2, 1 => exact (absurd hij (by decide))
    | 2, 2 => exact le_rfl
  have hBanti : ∀ i j : Fin 3, i ≤ j → ∑ g ∈ B' j, w g ≤ ∑ g ∈ B' i, w g := by
    intro i j hij
    match i, j with
    | 0, 0 => exact le_rfl
    | 0, 1 => exact hq10
    | 0, 2 => exact hq21.trans hq10
    | 1, 0 => exact (absurd hij (by decide))
    | 1, 1 => exact le_rfl
    | 1, 2 => exact hq21
    | 2, 0 => exact (absurd hij (by decide))
    | 2, 1 => exact (absurd hij (by decide))
    | 2, 2 => exact le_rfl
  refine ⟨C, ?_, ?_, ?_⟩
  · constructor
    · intro i j hij
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hAf.1 _ _ (p.injective.ne hij), hABdisj i j⟩,
        ⟨(hABdisj j i).symm, hBf.1 _ _ (q.injective.ne hij)⟩⟩
    · intro i u hu v hv hadj
      rcases Finset.mem_union.mp hu with huA | huB <;>
        rcases Finset.mem_union.mp hv with hvA | hvB
      · exact hAf.2 (p i) u huA v hvA hadj
      · exact hsep u (hAsub (p i) huA) v (hBsub (q i) hvB) hadj
      · exact hsep v (hAsub (p i) hvA) u (hBsub (q i) huB) hadj.symm
      · exact hBf.2 (q i) u huB v hvB hadj
  · intro u hu i
    by_cases huS : u ∈ S
    · have huA : ∀ k, u ∉ A k := by
        intro k huk
        exact hu (p.symm k) (Finset.mem_union_left _ (by simp [A', huk]))
      obtain ⟨x, hx, hadj⟩ := hAm u huS huA (p i)
      exact ⟨x, Finset.mem_union_left _ hx, hadj⟩
    · have huSc : u ∈ Sᶜ := Finset.mem_compl.mpr huS
      have huB : ∀ k, u ∉ B k := by
        intro k huk
        exact hu (q.symm k) (Finset.mem_union_right _ (by simp [B', huk]))
      obtain ⟨x, hx, hadj⟩ := hBm u huSc huB (q i)
      exact ⟨x, Finset.mem_union_right _ hx, hadj⟩
  · rw [ef1_iff_nat]
    intro i j
    rcases (C j).eq_empty_or_nonempty with hCe | ⟨g₀, hg₀⟩
    · exact Or.inl hCe
    right
    have hsumC : ∀ k, ∑ h ∈ C k, w h = (∑ h ∈ A' k, w h) + ∑ h ∈ B' k, w h := fun k =>
      Finset.sum_union (hABdisj k k)
    rcases le_total i j with hij | hji
    · rcases (A' j).eq_empty_or_nonempty with hAe_empty | hAne
      · refine ⟨g₀, hg₀, ?_⟩
        have h1 : ∑ h ∈ (C j).erase g₀, w h ≤ ∑ h ∈ C j, w h :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset g₀ (C j))
        have h2 : ∑ h ∈ B' j, w h ≤ ∑ h ∈ B' i, w h := hBanti i j hij
        rw [hsumC j, hAe_empty, Finset.sum_empty] at h1
        rw [hsumC i]
        omega
      · rcases hAe' i j with hAe_empty | ⟨g, hg, hgle⟩
        · exact (Finset.nonempty_iff_ne_empty.mp hAne hAe_empty).elim
        refine ⟨g, Finset.mem_union_left _ hg, ?_⟩
        have hgB : g ∉ B' j := Finset.disjoint_left.mp (hABdisj j j) hg
        have herase : (C j).erase g = (A' j).erase g ∪ B' j := by
          ext x
          simp only [C, Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hxne, hxA | hxB⟩
            · exact Or.inl ⟨hxne, hxA⟩
            · exact Or.inr hxB
          · rintro (⟨hxne, hxA⟩ | hxB)
            · exact ⟨hxne, Or.inl hxA⟩
            · exact ⟨fun h => hgB (h ▸ hxB), Or.inr hxB⟩
        rw [herase, Finset.sum_union
          (Finset.disjoint_of_subset_left (Finset.erase_subset g _) (hABdisj j j)), hsumC i]
        have h2 : ∑ h ∈ B' j, w h ≤ ∑ h ∈ B' i, w h := hBanti i j hij
        omega
    · rcases (B' j).eq_empty_or_nonempty with hBe_empty | hBne
      · refine ⟨g₀, hg₀, ?_⟩
        have h1 : ∑ h ∈ (C j).erase g₀, w h ≤ ∑ h ∈ C j, w h :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset g₀ (C j))
        have h2 : ∑ h ∈ A' j, w h ≤ ∑ h ∈ A' i, w h := hAmono j i hji
        rw [hsumC j, hBe_empty, Finset.sum_empty] at h1
        rw [hsumC i]
        omega
      · rcases hBe' i j with hBe_empty | ⟨g, hg, hgle⟩
        · exact (Finset.nonempty_iff_ne_empty.mp hBne hBe_empty).elim
        refine ⟨g, Finset.mem_union_right _ hg, ?_⟩
        have hgA : g ∉ A' j := Finset.disjoint_right.mp (hABdisj j j) hg
        have herase : (C j).erase g = A' j ∪ (B' j).erase g := by
          ext x
          simp only [C, Finset.mem_erase, Finset.mem_union]
          constructor
          · rintro ⟨hxne, hxA | hxB⟩
            · exact Or.inl hxA
            · exact Or.inr ⟨hxne, hxB⟩
          · rintro (hxA | ⟨hxne, hxB⟩)
            · exact ⟨fun h => hgA (h ▸ hxA), Or.inl hxA⟩
            · exact ⟨hxne, Or.inr hxB⟩
        rw [herase, Finset.sum_union
          (Finset.disjoint_of_subset_right (Finset.erase_subset g _) (hABdisj j j)), hsumC i]
        have h2 : ∑ h ∈ A' j, w h ≤ ∑ h ∈ A' i, w h := hAmono j i hji
        omega

lemma lift_sub_allocation {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin m → ℕ)
    (S : Finset (Fin m))
    (hsolve : ∀ (G' : SimpleGraph (Fin S.card)) (w' : Fin S.card → ℕ),
      (∀ x, 0 < w' x) →
      ∃ A : Fin 3 → Finset (Fin S.card), IsFeasible G' A ∧ IsMaximal G' A ∧
        IsEF1 (fun _ g => (w' g : ℝ)) A)
    (hw : ∀ g, 0 < w g) :
    ∃ A : Fin 3 → Finset (Fin m),
      (∀ i, A i ⊆ S) ∧ IsFeasible G A ∧
      (∀ u ∈ S, (∀ i, u ∉ A i) → ∀ i, ∃ x ∈ A i, G.Adj u x) ∧
      IsEF1 (fun _ g => (w g : ℝ)) A := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin S.card ↪ Fin m := ⟨fun x => (e x).1, fun x y hxy => e.injective (Subtype.ext hxy)⟩
  let G' : SimpleGraph (Fin S.card) :=
    { Adj := fun x y => G.Adj (f x) (f y)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => G.loopless.irrefl (f x) h⟩ }
  let w' : Fin S.card → ℕ := fun x => w (f x)
  obtain ⟨A', hAf, hAm, hAe⟩ := hsolve G' w' (fun x => hw (f x))
  let A : Fin 3 → Finset (Fin m) := fun i => (A' i).map f
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact (e y).2
  · constructor
    · intro i j hij
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz1
      obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp hz2
      exact Finset.disjoint_left.mp (hAf.1 i j hij) hx (f.injective hxy ▸ hy)
    · intro i u hu v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
      exact hAf.2 i x hx y hy
  · intro u huS hunalloc i
    let x : Fin S.card := e.symm ⟨u, huS⟩
    have hfx : f x = u := by
      change (e (e.symm ⟨u, huS⟩)).1 = u
      simp
    have hxun : ∀ k, x ∉ A' k := by
      intro k hxk
      exact hunalloc k (Finset.mem_map.mpr ⟨x, hxk, hfx⟩)
    obtain ⟨y, hy, hadj⟩ := hAm x hxun i
    exact ⟨f y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, hfx ▸ hadj⟩
  · rw [ef1_iff_nat]
    have hAeN := (ef1_iff_nat w' A').mp hAe
    intro i j
    rcases hAeN i j with he | ⟨g, hg, hle⟩
    · exact Or.inl (by simp [A, he])
    · right
      refine ⟨f g, Finset.mem_map.mpr ⟨g, hg, rfl⟩, ?_⟩
      have herase : (A j).erase (f g) = ((A' j).erase g).map f := by
        ext z
        simp only [A, Finset.mem_erase, Finset.mem_map]
        constructor
        · rintro ⟨hzne, ⟨y, hy, rfl⟩⟩
          exact ⟨y, ⟨fun h => hzne (congrArg f h), hy⟩, rfl⟩
        · rintro ⟨y, ⟨hyne, hy⟩, rfl⟩
          exact ⟨fun h => hyne (f.injective h), ⟨y, hy, rfl⟩⟩
      rw [herase, Finset.sum_map, Finset.sum_map]
      exact hle

lemma universal_vertex_elim {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin m → ℕ)
    (hw : ∀ g, 0 < w g) (v : Fin m) (huniv : ∀ u, u ≠ v → G.Adj v u)
    (A : Fin 3 → Finset (Fin m))
    (hsub : ∀ i, A i ⊆ Finset.univ.erase v)
    (hf : IsFeasible G A)
    (hm : ∀ u ∈ Finset.univ.erase v, (∀ i, u ∉ A i) → ∀ i, ∃ x ∈ A i, G.Adj u x)
    (he : IsEF1 (fun _ g => (w g : ℝ)) A) :
    ∃ B : Fin 3 → Finset (Fin m), IsFeasible G B ∧ IsMaximal G B ∧
      IsEF1 (fun _ g => (w g : ℝ)) B := by
  by_cases hne : ∀ i, (A i).Nonempty
  · refine ⟨A, hf, ?_, he⟩
    intro u hu i
    by_cases huv : u = v
    · subst huv
      obtain ⟨x, hx⟩ := hne i
      have hxv : x ≠ u := (Finset.mem_erase.mp (hsub i hx)).1
      exact ⟨x, hx, huniv x hxv⟩
    · exact hm u (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩) hu i
  · push Not at hne
    obtain ⟨i₀, hi₀⟩ := hne
    have hAeN := (ef1_iff_nat w A).mp he
    have hcard : ∀ j, (A j).card ≤ 1 := by
      intro j
      rcases hAeN i₀ j with hj | ⟨g, hg, hle⟩
      · simp [hj]
      · rw [hi₀, Finset.sum_empty] at hle
        have herase_empty : (A j).erase g = ∅ := by
          by_contra hne'
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hne'
          have hpos : 0 < ∑ h ∈ (A j).erase g, w h :=
            lt_of_lt_of_le (hw y) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy)
          omega
        have := Finset.card_erase_of_mem hg
        rw [herase_empty, Finset.card_empty] at this
        omega
    have hcover : ∀ u, u ≠ v → ∃ j, u ∈ A j := by
      intro u huv
      by_contra hno
      push Not at hno
      obtain ⟨x, hx, _⟩ := hm u (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩) hno i₀
      simp [hi₀] at hx
    let B : Fin 3 → Finset (Fin m) := fun i => if i = i₀ then {v} else A i
    have hvnot : ∀ j, v ∉ A j := fun j hvj => (Finset.mem_erase.mp (hsub j hvj)).1 rfl
    refine ⟨B, ?_, ?_, ?_⟩
    · constructor
      · intro i j hij
        by_cases hi : i = i₀
        · subst hi
          have hj : j ≠ i := hij.symm
          simp [B, hj, Finset.disjoint_singleton_left, hvnot j]
        · by_cases hj : j = i₀
          · subst hj
            simp [B, hi, Finset.disjoint_singleton_right, hvnot i]
          · simp [B, hi, hj, hf.1 i j hij]
      · intro i u hu x hx hadj
        by_cases hi : i = i₀
        · subst hi
          simp only [B, ↓reduceIte, Finset.mem_singleton] at hu hx
          subst hu; subst hx
          exact G.loopless.irrefl _ hadj
        · simp only [B, hi, ↓reduceIte] at hu hx
          exact hf.2 i u hu x hx hadj
    · intro u hu
      exfalso
      by_cases huv : u = v
      · subst huv
        exact hu i₀ (by simp [B])
      · obtain ⟨j, hj⟩ := hcover u huv
        have hji : j ≠ i₀ := fun h => by subst h; simp [hi₀] at hj
        exact hu j (by simp [B, hji, hj])
    · rw [ef1_iff_nat]
      intro i j
      rcases (B j).eq_empty_or_nonempty with hBe | ⟨g, hg⟩
      · exact Or.inl hBe
      right
      refine ⟨g, hg, ?_⟩
      have hBcard : (B j).card ≤ 1 := by
        by_cases hj : j = i₀
        · simp [B, hj]
        · simp [B, hj, hcard j]
      have herase : (B j).erase g = ∅ := by
        have := Finset.card_erase_of_mem hg
        have hc : ((B j).erase g).card = 0 := by omega
        exact Finset.card_eq_zero.mp hc
      rw [herase, Finset.sum_empty]
      exact Nat.zero_le _

lemma exists_proper_three_coloring {m : ℕ} (G : SimpleGraph (Fin m))
    (hdeg : ∀ v (S : Finset (Fin m)), (∀ u ∈ S, G.Adj v u) → S.card ≤ 2) :
    ∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  have hsub : ∀ S : Finset (Fin m),
      ∃ c : Fin m → Fin 3, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert x s hxs ih =>
      obtain ⟨c, hc⟩ := ih
      let N : Finset (Fin m) := s.filter (G.Adj x)
      have hNle : N.card ≤ 2 := hdeg x N (fun y hy => (Finset.mem_filter.mp hy).2)
      have himg : (N.image c).card < (Finset.univ : Finset (Fin 3)).card := by
        calc (N.image c).card ≤ N.card := Finset.card_image_le
          _ ≤ 2 := hNle
          _ < 3 := by decide
          _ = (Finset.univ : Finset (Fin 3)).card := by decide
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
      refine ⟨Function.update c x col, ?_⟩
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | hus <;>
        rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact (G.loopless.irrefl _ hadj).elim
      · have hvx : v ≠ u := fun h => G.loopless.irrefl u (h ▸ hadj)
        rw [Function.update_self, Function.update_of_ne hvx]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvs, hadj⟩, heq.symm⟩)
      · have huv : u ≠ v := fun h => G.loopless.irrefl v (h ▸ hadj)
        rw [Function.update_of_ne huv, Function.update_self]
        intro heq
        exact hcol (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hus, hadj.symm⟩, heq⟩)
      · have hux : u ≠ x := fun h => hxs (h ▸ hus)
        have hvx : v ≠ x := fun h => hxs (h ▸ hvs)
        rw [Function.update_of_ne hux, Function.update_of_ne hvx]
        exact hc u hus v hvs hadj
  obtain ⟨c, hc⟩ := hsub Finset.univ
  exact ⟨c, fun u v hadj => hc u (Finset.mem_univ _) v (Finset.mem_univ _) hadj⟩

lemma closed_component_eq_univ {m : ℕ} (G : SimpleGraph (Fin m))
    (hconn : G.Connected) (C : Finset (Fin m)) (hCne : C.Nonempty)
    (hclosed : ∀ x ∈ C, ∀ y : Fin m, G.Adj x y → y ∈ C) :
    C = Finset.univ := by
  obtain ⟨u, hu⟩ := hCne
  ext v
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => exact hu
  | @cons a b d hadj p ih => exact ih (hclosed a hu b hadj)

lemma chain_append_singleton {α : Type*} {R : α → α → Prop} :
    ∀ (L : List α) (b : α), L.IsChain R → (hL : L ≠ []) →
      R (L.getLast hL) b → (L ++ [b]).IsChain R
  | [], _, _, hL, _ => (hL rfl).elim
  | [a], b, _, _, hab => by
    simpa [List.getLast_singleton] using List.isChain_cons_cons.mpr ⟨hab, List.isChain_singleton b⟩
  | a :: c :: t, b, hch, _, hab => by
    rw [List.cons_append]
    have h1 := List.isChain_cons_cons.mp hch
    have hne : c :: t ≠ [] := List.cons_ne_nil c t
    have hlast : (a :: c :: t).getLast (List.cons_ne_nil a (c :: t)) = (c :: t).getLast hne :=
      List.getLast_cons hne
    rw [hlast] at hab
    have ih := chain_append_singleton (c :: t) b h1.2 hne hab
    rw [List.cons_append] at ih
    exact List.isChain_cons_cons.mpr ⟨h1.1, ih⟩

lemma chain_adj_getElem {α : Type*} {R : α → α → Prop} :
    ∀ (L : List α), L.IsChain R → ∀ (i : ℕ) (hi : i + 1 < L.length),
      R L[i] L[i + 1]
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: t, hch, 0, _ => (List.isChain_cons_cons.mp hch).1
  | a :: b :: t, hch, i + 1, hi => by
    have h1 := List.isChain_cons_cons.mp hch
    have hi' : i + 1 < (b :: t).length := by simpa using hi
    simpa using chain_adj_getElem (b :: t) h1.2 i hi'

lemma exists_path_enum {m : ℕ} (G : SimpleGraph (Fin m))
    (C : Finset (Fin m)) (u₀ : Fin m) (hu₀ : u₀ ∈ C)
    (hdegC : ∀ x ∈ C, ∀ S : Finset (Fin m), S ⊆ C → (∀ y ∈ S, G.Adj x y) → S.card ≤ 2)
    (hdeg0 : ∀ S : Finset (Fin m), S ⊆ C → (∀ y ∈ S, G.Adj u₀ y) → S.card ≤ 1)
    (hconnC : ∀ S : Finset (Fin m), S ⊆ C → u₀ ∈ S → S ≠ C →
      ∃ a ∈ S, ∃ b ∈ C, b ∉ S ∧ G.Adj a b) :
    ∃ L : List (Fin m), L.Nodup ∧ L.head? = some u₀ ∧
      (∀ x, x ∈ L ↔ x ∈ C) ∧ L.IsChain G.Adj := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ L : List (Fin m), L.length = n ∧ L.Nodup ∧ L.head? = some u₀ ∧
      (∀ x ∈ L, x ∈ C) ∧ L.IsChain G.Adj
  have hP1 : P 1 := ⟨[u₀], rfl, List.nodup_singleton u₀, rfl,
    fun x hx => List.mem_singleton.mp hx ▸ hu₀, List.isChain_singleton u₀⟩
  have h1le : 1 ≤ C.card := Finset.one_le_card.mpr ⟨u₀, hu₀⟩
  let n : ℕ := Nat.findGreatest P C.card
  have hPn : P n := Nat.findGreatest_spec h1le hP1
  obtain ⟨L, hLlen, hLnd, hLhead, hLsub, hLch⟩ := hPn
  have hLne : L ≠ [] := by
    intro h
    simp [h] at hLhead
  have hL0 : L[0]'(Nat.pos_of_ne_zero (List.length_pos_iff.mpr hLne).ne') = u₀ := by
    cases L with
    | nil => exact (hLne rfl).elim
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hLhead
      simpa using hLhead
  have htoFin : L.toFinset = C := by
    by_contra hneC
    have hsubC : L.toFinset ⊆ C := fun x hx => hLsub x (List.mem_toFinset.mp hx)
    have hu0mem : u₀ ∈ L.toFinset := List.mem_toFinset.mpr (by rw [← hL0]; exact List.getElem_mem _)
    obtain ⟨a, ha, b, hbC, hbnot, hab⟩ := hconnC L.toFinset hsubC hu0mem hneC
    have haL : a ∈ L := List.mem_toFinset.mp ha
    have hbL : b ∉ L := fun h => hbnot (List.mem_toFinset.mpr h)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp haL
    by_cases hlast : i + 1 = L.length
    · let L' := L ++ [b]
      have hL'nd : L'.Nodup := by
        rw [List.nodup_append]
        refine ⟨hLnd, List.nodup_singleton b, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun h => hbL (h ▸ hx)
      have hL'sub : ∀ x ∈ L', x ∈ C := by
        intro x hx
        rcases List.mem_append.mp hx with hxL | hxb
        · exact hLsub x hxL
        · simp only [List.mem_singleton] at hxb
          exact hxb ▸ hbC
      have hL'card : L'.length ≤ C.card := by
        calc L'.length = L'.toFinset.card := (List.toFinset_card_of_nodup hL'nd).symm
          _ ≤ C.card := Finset.card_le_card (fun x hx => hL'sub x (List.mem_toFinset.mp hx))
      have hL'head : L'.head? = some u₀ := by
        cases L with
        | nil => exact (hLne rfl).elim
        | cons x xs => simpa [L'] using hLhead
      have hgetlast : L.getLast hLne = L[i] := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hL'ch : L'.IsChain G.Adj :=
        chain_append_singleton L b hLch hLne (hgetlast.symm ▸ hab)
      have hPn1 : P (n + 1) := ⟨L', by simp [L', hLlen], hL'nd, hL'head, hL'sub, hL'ch⟩
      have hle_n : n + 1 ≤ n :=
        Nat.le_findGreatest (by simpa [L', hLlen] using hL'card) hPn1
      omega
    · have hi1 : i + 1 < L.length := by omega
      have hadj1 : G.Adj L[i] L[i + 1] := chain_adj_getElem L hLch i hi1
      have hne_b1 : b ≠ L[i + 1] := fun h => hbL (h ▸ List.getElem_mem hi1)
      by_cases hi0 : i = 0
      · subst hi0
        have hc1 : ({L[1], b} : Finset (Fin m)).card ≤ 1 := by
          apply hdeg0
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact hLsub _ (List.getElem_mem hi1)
            · exact Finset.mem_singleton.mp hxb ▸ hbC
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact hL0 ▸ hadj1
            · exact Finset.mem_singleton.mp hxb ▸ (hL0 ▸ hab)
        rw [Finset.card_pair hne_b1.symm] at hc1
        omega
      · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
        have him1 : i - 1 < L.length := by omega
        have hisucc : (i - 1) + 1 < L.length := by omega
        have hadj0 : G.Adj L[i - 1] L[i] := by
          have := chain_adj_getElem L hLch (i - 1) hisucc
          have heq : (i - 1) + 1 = i := by omega
          simpa [heq] using this
        have hne_01 : L[i - 1] ≠ L[i + 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hLnd).mp heq
          omega
        have hne_0b : L[i - 1] ≠ b := fun h => hbL (h ▸ List.getElem_mem him1)
        have hc2 : ({L[i - 1], L[i + 1], b} : Finset (Fin m)).card ≤ 2 := by
          apply hdegC L[i] (hLsub _ (List.getElem_mem hi))
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hLsub _ (List.getElem_mem him1)
            · rcases Finset.mem_insert.mp hx' with rfl | hxb
              · exact hLsub _ (List.getElem_mem hi1)
              · exact Finset.mem_singleton.mp hxb ▸ hbC
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hadj0.symm
            · rcases Finset.mem_insert.mp hx' with rfl | hxb
              · exact hadj1
              · exact Finset.mem_singleton.mp hxb ▸ hab
        have hcard3 : ({L[i - 1], L[i + 1], b} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hne_b1.symm]
          simp [hne_01, hne_0b]
        omega
  refine ⟨L, hLnd, hLhead, ?_, hLch⟩
  intro x
  rw [← htoFin, List.mem_toFinset]

lemma score_gt_of_all_gt (W a0 a1 a2 b0 b1 b2 : ℕ)
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (hsum : a0 + a1 + a2 < W)
    (hb0 : a0 < b0) (hb1 : a0 < b1) (hb2 : a0 < b2) :
    min a0 (min a1 a2) * W + (a0 + a1 + a2 - min a0 (min a1 a2) - max a0 (max a1 a2)) <
      min b0 (min b1 b2) * W + (b0 + b1 + b2 - min b0 (min b1 b2) - max b0 (max b1 b2)) := by
  have hmina : min a0 (min a1 a2) = a0 := by omega
  have hmaxa : max a0 (max a1 a2) = a2 := by omega
  have hminb : a0 + 1 ≤ min b0 (min b1 b2) := by omega
  rw [hmina, hmaxa]
  have h1 : a0 * W + (a0 + a1 + a2 - a0 - a2) < (a0 + 1) * W := by
    rw [add_mul, one_mul]
    omega
  have h2 : (a0 + 1) * W ≤ min b0 (min b1 b2) * W := Nat.mul_le_mul_right W hminb
  omega

lemma score_gt_of_two_gt_one_ge (W a0 a1 a2 b0 b1 b2 : ℕ)
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (hsum : a0 + a1 + a2 < W)
    (hb0 : a0 < b0) (hb1 : a0 < b1) (hb2 : a0 ≤ b2)
    (heq : b2 = a1 ∨ b2 = a2) :
    min a0 (min a1 a2) * W + (a0 + a1 + a2 - min a0 (min a1 a2) - max a0 (max a1 a2)) <
      min b0 (min b1 b2) * W + (b0 + b1 + b2 - min b0 (min b1 b2) - max b0 (max b1 b2)) := by
  by_cases hgt : a0 < b2
  · exact score_gt_of_all_gt W a0 a1 a2 b0 b1 b2 h01 h12 hsum hb0 hb1 hgt
  · have hb2eq : b2 = a0 := by omega
    have ha1eq : a1 = a0 := by rcases heq with h | h <;> omega
    have hmina : min a0 (min a1 a2) = a0 := by omega
    have hmaxa : max a0 (max a1 a2) = a2 := by omega
    have hminb : min b0 (min b1 b2) = a0 := by omega
    rw [hmina, hmaxa, hminb]
    have hmid : a0 < b0 + b1 + b2 - a0 - max b0 (max b1 b2) := by omega
    omega

lemma score_perm_eq (W : ℕ) (f : Fin 3 → ℕ) (p : Equiv.Perm (Fin 3)) :
    min (f (p 0)) (min (f (p 1)) (f (p 2))) * W +
      (f (p 0) + f (p 1) + f (p 2) - min (f (p 0)) (min (f (p 1)) (f (p 2))) -
        max (f (p 0)) (max (f (p 1)) (f (p 2)))) =
    min (f 0) (min (f 1) (f 2)) * W +
      (f 0 + f 1 + f 2 - min (f 0) (min (f 1) (f 2)) - max (f 0) (max (f 1) (f 2))) := by
  have hsum : f (p 0) + f (p 1) + f (p 2) = f 0 + f 1 + f 2 := by
    have := Equiv.sum_comp p f
    simpa [Fin.sum_univ_three] using this
  have hmin : min (f (p 0)) (min (f (p 1)) (f (p 2))) = min (f 0) (min (f 1) (f 2)) := by
    apply le_antisymm
    · refine le_min ?_ (le_min ?_ ?_)
      all_goals
        have hmem : ∀ i : Fin 3, min (f (p 0)) (min (f (p 1)) (f (p 2))) ≤ f (p i) := by
          intro i
          match i with
          | 0 => omega
          | 1 => omega
          | 2 => omega
        simpa using hmem (p.symm _)
    · refine le_min ?_ (le_min ?_ ?_)
      all_goals
        have hmem : ∀ i : Fin 3, min (f 0) (min (f 1) (f 2)) ≤ f i := by
          intro i
          match i with
          | 0 => omega
          | 1 => omega
          | 2 => omega
        exact hmem _
  have hmax : max (f (p 0)) (max (f (p 1)) (f (p 2))) = max (f 0) (max (f 1) (f 2)) := by
    apply le_antisymm
    · refine max_le ?_ (max_le ?_ ?_)
      all_goals
        have hmem : ∀ i : Fin 3, f i ≤ max (f 0) (max (f 1) (f 2)) := by
          intro i
          match i with
          | 0 => omega
          | 1 => omega
          | 2 => omega
        exact hmem _
    · refine max_le ?_ (max_le ?_ ?_)
      all_goals
        have hmem : ∀ i : Fin 3, f (p i) ≤ max (f (p 0)) (max (f (p 1)) (f (p 2))) := by
          intro i
          match i with
          | 0 => omega
          | 1 => omega
          | 2 => omega
        simpa using hmem (p.symm _)
  rw [hsum, hmin, hmax]

lemma finset_sum_sdiff_add_inter {α : Type*} [DecidableEq α] (S T : Finset α) (w : α → ℕ) :
    (∑ x ∈ S \ T, w x) + ∑ x ∈ T ∩ S, w x = ∑ x ∈ S, w x := by
  have hdisj : Disjoint (S \ T) (T ∩ S) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hun : (S \ T) ∪ (T ∩ S) = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [← Finset.sum_union hdisj, hun]

set_option maxHeartbeats 800000 in
lemma connected_deg_le_two_ef1 {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin m → ℕ)
    (hw : ∀ g, 0 < w g) (hconn : G.Connected)
    (hdeg : ∀ v (S : Finset (Fin m)), (∀ u ∈ S, G.Adj v u) → S.card ≤ 2) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A := by
  classical
  have hdegF : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 2 :=
    fun v => hdeg v _ (fun u hu => (Finset.mem_filter.mp hu).2)
  let W : ℕ := (∑ g : Fin m, w g) + 1
  let val (c : Fin m → Fin 3) (i : Fin 3) : ℕ := ∑ g ∈ Finset.univ.filter (fun x => c x = i), w g
  let score (c : Fin m → Fin 3) : ℕ :=
    min (val c 0) (min (val c 1) (val c 2)) * W +
      (val c 0 + val c 1 + val c 2 - min (val c 0) (min (val c 1) (val c 2)) -
        max (val c 0) (max (val c 1) (val c 2)))
  let Proper : Finset (Fin m → Fin 3) :=
    Finset.univ.filter (fun c => ∀ u v, G.Adj u v → c u ≠ c v)
  obtain ⟨c_init, hc_init⟩ := exists_proper_three_coloring G hdeg
  have hPne : Proper.Nonempty := ⟨c_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_init⟩⟩
  obtain ⟨c₀, hc₀mem, hc₀max⟩ := Finset.exists_max_image Proper score hPne
  have hc₀prop : ∀ u v, G.Adj u v → c₀ u ≠ c₀ v := (Finset.mem_filter.mp hc₀mem).2
  obtain ⟨p, hp01, hp12⟩ := sort_fin3_le (val c₀)
  let c : Fin m → Fin 3 := fun x => p.symm (c₀ x)
  have hcprop : ∀ u v, G.Adj u v → c u ≠ c v :=
    fun u v hadj h => hc₀prop u v hadj (p.symm.injective h)
  have hval_c : ∀ i, val c i = val c₀ (p i) := by
    intro i
    simp only [val, c]
    congr 1
    ext x
    simp [Equiv.symm_apply_eq]
  have hscore_eq : score c = score c₀ := by
    simpa only [score, hval_c] using score_perm_eq W (val c₀) p
  have hcmax : ∀ c' : Fin m → Fin 3, (∀ u v, G.Adj u v → c' u ≠ c' v) → score c' ≤ score c := by
    intro c' hc'
    rw [hscore_eq]
    exact hc₀max c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)
  have h01 : val c 0 ≤ val c 1 := by simpa [hval_c] using hp01
  have h12 : val c 1 ≤ val c 2 := by simpa [hval_c] using hp12
  have hsum_val : val c 0 + val c 1 + val c 2 = ∑ g : Fin m, w g := by
    have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        (fun i : Fin 3 => Finset.univ.filter (fun x : Fin m => c x = i)) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxi hxj
      exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
    have hbi : Finset.univ.biUnion (fun i : Fin 3 => Finset.univ.filter (fun x : Fin m => c x = i)) = Finset.univ := by
      ext x
      simp
    have htot := Finset.sum_biUnion (s := (Finset.univ : Finset (Fin 3)))
      (t := fun i => Finset.univ.filter (fun x : Fin m => c x = i)) (f := w) hdisj
    rw [hbi, Fin.sum_univ_three] at htot
    exact htot.symm
  have hsum_lt_W : val c 0 + val c 1 + val c 2 < W := by omega
  let A : Fin 3 → Finset (Fin m) := fun i => Finset.univ.filter (fun x => c x = i)
  refine ⟨A, ?_, ?_, ?_⟩
  · constructor
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      exact hij ((Finset.mem_filter.mp hxi).2.symm.trans (Finset.mem_filter.mp hxj).2)
    · intro i u hu v hv hadj
      exact hcprop u v hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  · intro u hu
    exact (hu (c u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
  · rw [ef1_iff_nat]
    by_contra hnef
    push Not at hnef
    obtain ⟨i_env, j, hjne, henv_i⟩ := hnef
    have hi_ge : val c 0 ≤ val c i_env := by
      match i_env with
      | 0 => exact le_rfl
      | 1 => exact h01
      | 2 => exact h01.trans h12
    have henv : ∀ g ∈ A j, val c 0 < ∑ h ∈ (A j).erase g, w h := fun g hg =>
      lt_of_le_of_lt hi_ge (henv_i g hg)
    have hj_sub : ∀ g ∈ A j, val c 0 + w g < val c j := by
      intro g hg
      have hadd := Finset.add_sum_erase (A j) w hg
      have hlt := henv g hg
      change val c 0 < ∑ h ∈ (A j).erase g, w h at hlt
      change w g + ∑ h ∈ (A j).erase g, w h = val c j at hadd
      omega
    obtain ⟨g_any, hg_any⟩ := hjne
    have h0_lt_j : val c 0 < val c j := by
      have := hj_sub g_any hg_any
      omega
    have hj0 : j ≠ 0 := by
      intro h; subst h; omega
    have hj12 : j = 1 ∨ j = 2 := by
      fin_cases j
      · exact (hj0 rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    let k : Fin 3 := if j = 1 then 2 else 1
    have hk0 : k ≠ 0 := by fin_cases j <;> simp [k] at hj0 ⊢
    have hkj : k ≠ j := by fin_cases j <;> simp [k] at hj0 ⊢
    have hcover3 : ∀ r : Fin 3, r = 0 ∨ r = j ∨ r = k := by
      intro r; fin_cases j <;> fin_cases r <;> simp [k] at hj0 ⊢
    have hk_eq : val c k = val c 1 ∨ val c k = val c 2 := by
      fin_cases j <;> simp [k] at hj0 ⊢
    have h0_le_k : val c 0 ≤ val c k := by
      rcases hk_eq with h | h <;> omega
    let Δ : ℤ := (val c j : ℤ) - (val c 0 : ℤ)
    have hΔpos : 0 < Δ := by omega
    have hwg_lt : ∀ g ∈ A j, (w g : ℤ) < Δ := by
      intro g hg
      have := hj_sub g hg
      omega
    let U : Finset (Fin m) := A 0 ∪ A j
    let H : SimpleGraph (Fin m) :=
      { Adj := fun u v => G.Adj u v ∧ u ∈ U ∧ v ∈ U
        symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    let comp (u : Fin m) : Finset (Fin m) := U.filter (fun x => H.Reachable u x)
    let Comps : Finset (Finset (Fin m)) := U.image comp
    have hcomp_self : ∀ u ∈ U, u ∈ comp u := fun u hu =>
      Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl u⟩
    have hcomp_eq : ∀ u ∈ U, ∀ x ∈ comp u, comp x = comp u := by
      intro u hu x hx
      have hux : H.Reachable u x := (Finset.mem_filter.mp hx).2
      ext y
      simp only [comp, Finset.mem_filter]
      exact ⟨fun ⟨hy, hxy⟩ => ⟨hy, hux.trans hxy⟩, fun ⟨hy, huy⟩ => ⟨hy, hux.symm.trans huy⟩⟩
    have hComps_disj : (Comps : Set (Finset (Fin m))).PairwiseDisjoint id := by
      intro C1 hC1 C2 hC2 hne
      obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hC1
      obtain ⟨u2, hu2, rfl⟩ := Finset.mem_image.mp hC2
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((hcomp_eq u1 hu1 x hx1).symm.trans (hcomp_eq u2 hu2 x hx2))
    have hComps_biUnion : Comps.biUnion id = U := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Comps, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, _, rfl⟩, hx⟩
        exact (Finset.mem_filter.mp hx).1
      · intro hx
        exact ⟨comp x, ⟨x, hx, rfl⟩, hcomp_self x hx⟩
    let d (C : Finset (Fin m)) : ℤ :=
      (∑ x ∈ C ∩ A j, (w x : ℤ)) - (∑ x ∈ C ∩ A 0, (w x : ℤ))
    have hsum_d : ∑ C ∈ Comps, d C = Δ := by
      have hpart : ∀ (T : Finset (Fin m)), T ⊆ U →
          ∑ C ∈ Comps, ∑ x ∈ C ∩ T, (w x : ℤ) = ∑ x ∈ T, (w x : ℤ) := by
        intro T hTU
        have hdisjT : (Comps : Set (Finset (Fin m))).PairwiseDisjoint (fun C => C ∩ T) := by
          intro C1 hC1 C2 hC2 hne
          exact (hComps_disj hC1 hC2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [← Finset.sum_biUnion hdisjT]
        congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_inter]
        constructor
        · rintro ⟨_, _, _, hxT⟩; exact hxT
        · intro hxT
          have hxU : x ∈ U := hTU hxT
          exact ⟨comp x, Finset.mem_image.mpr ⟨x, hxU, rfl⟩, hcomp_self x hxU, hxT⟩
      have hAj : ∑ C ∈ Comps, ∑ x ∈ C ∩ A j, (w x : ℤ) = (val c j : ℤ) := by
        rw [hpart (A j) Finset.subset_union_right]
        simp [val, A]
      have hA0 : ∑ C ∈ Comps, ∑ x ∈ C ∩ A 0, (w x : ℤ) = (val c 0 : ℤ) := by
        rw [hpart (A 0) Finset.subset_union_left]
        simp [val, A]
      simp only [d, Finset.sum_sub_distrib, hAj, hA0, Δ]
    have hexC : ∃ C ∈ Comps, 0 < d C := by
      by_contra hno
      push Not at hno
      have hle0 : ∑ C ∈ Comps, d C ≤ 0 := Finset.sum_nonpos hno
      omega
    obtain ⟨C, hCmem, hCdpos⟩ := hexC
    obtain ⟨u_rep, hu_rep, hCeq⟩ := Finset.mem_image.mp hCmem
    have hCsubU : C ⊆ U := by
      rw [← hCeq]
      exact Finset.filter_subset _ _
    have hCclosed : ∀ x ∈ C, ∀ y ∈ U, G.Adj x y → y ∈ C := by
      intro x hx y hy hadj
      rw [← hCeq] at hx ⊢
      exact Finset.mem_filter.mpr ⟨hy, (Finset.mem_filter.mp hx).2.trans
        (SimpleGraph.Adj.reachable ⟨hadj, hCsubU (hCeq.symm ▸ hx), hy⟩)⟩
    have hCreach : ∀ x ∈ C, ∀ y ∈ C, H.Reachable x y := by
      intro x hx y hy
      rw [← hCeq] at hx hy
      exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
    have hCgeΔ : Δ ≤ d C := by
      by_contra hlt
      push Not at hlt
      let c' : Fin m → Fin 3 := fun x =>
        if x ∈ C then (if c x = 0 then j else 0) else c x
      have hc'prop : ∀ x y, G.Adj x y → c' x ≠ c' y := by
        intro x y hadj
        by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
        · simp only [c', hx, hy, ↓reduceIte]
          have hxU := hCsubU hx
          have hyU := hCsubU hy
          rcases Finset.mem_union.mp hxU with hx0 | hxj <;>
            rcases Finset.mem_union.mp hyU with hy0 | hyj
          · exact (hcprop x y hadj ((Finset.mem_filter.mp hx0).2.trans (Finset.mem_filter.mp hy0).2.symm)).elim
          · rw [(Finset.mem_filter.mp hx0).2, (Finset.mem_filter.mp hyj).2]
            simp only [↓reduceIte, hj0]
            exact hj0
          · rw [(Finset.mem_filter.mp hxj).2, (Finset.mem_filter.mp hy0).2]
            simp only [↓reduceIte, hj0]
            exact hj0.symm
          · exact (hcprop x y hadj ((Finset.mem_filter.mp hxj).2.trans (Finset.mem_filter.mp hyj).2.symm)).elim
        · simp only [c', hx, hy, ↓reduceIte]
          have hyNotU : y ∉ U := fun hyU => hy (hCclosed x hx y hyU hadj)
          have hcyk : c y = k := by
            rcases hcover3 (c y) with h | h | h
            · exact (hyNotU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
            · exact (hyNotU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
            · exact h
          rw [hcyk]
          split_ifs
          · exact hkj.symm
          · exact hk0.symm
        · simp only [c', hx, hy, ↓reduceIte]
          have hxNotU : x ∉ U := fun hxU => hx (hCclosed y hy x hxU hadj.symm)
          have hcxk : c x = k := by
            rcases hcover3 (c x) with h | h | h
            · exact (hxNotU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
            · exact (hxNotU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
            · exact h
          rw [hcxk]
          split_ifs
          · exact hkj
          · exact hk0
        · simp only [c', hx, hy, ↓reduceIte]
          exact hcprop x y hadj
      have hA'0 : Finset.univ.filter (fun x => c' x = 0) = (A 0 \ C) ∪ (C ∩ A j) := by
        ext x
        simp only [c', A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_inter]
        by_cases hx : x ∈ C
        · simp only [hx, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
          by_cases hc0 : c x = 0
          · simp [hc0, hj0, hj0.symm]
          · have hcxj : c x = j := by
              rcases Finset.mem_union.mp (hCsubU hx) with h0 | hj'
              · exact (hc0 (Finset.mem_filter.mp h0).2).elim
              · exact (Finset.mem_filter.mp hj').2
            simp [hcxj]
        · simp [hx]
      have hA'j : Finset.univ.filter (fun x => c' x = j) = (A j \ C) ∪ (C ∩ A 0) := by
        ext x
        simp only [c', A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_inter]
        by_cases hx : x ∈ C
        · simp only [hx, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
          by_cases hc0 : c x = 0
          · simp [hc0]
          · simp [hc0, hj0.symm]
        · simp [hx]
      have hA'k : Finset.univ.filter (fun x => c' x = k) = A k := by
        ext x
        simp only [c', A, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hx : x ∈ C
        · simp only [hx, ↓reduceIte]
          have hne_k : c x ≠ k := by
            rcases Finset.mem_union.mp (hCsubU hx) with h0 | hj'
            · rw [(Finset.mem_filter.mp h0).2]; exact hk0.symm
            · rw [(Finset.mem_filter.mp hj').2]; exact hkj.symm
          split_ifs <;> simp [hkj.symm, hk0.symm, hne_k]
        · simp [hx]
      have hdisj0 : Disjoint (A 0 \ C) (C ∩ A j) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
      have hdisjj : Disjoint (A j \ C) (C ∩ A 0) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1
      have hsplit0 : ∑ x ∈ A 0 \ C, w x + ∑ x ∈ C ∩ A 0, w x = val c 0 :=
        finset_sum_sdiff_add_inter (A 0) C w
      have hsplitj : ∑ x ∈ A j \ C, w x + ∑ x ∈ C ∩ A j, w x = val c j :=
        finset_sum_sdiff_add_inter (A j) C w
      have hv'0 : (val c' 0 : ℤ) = (val c 0 : ℤ) + d C := by
        have h1 : val c' 0 = ∑ x ∈ A 0 \ C, w x + ∑ x ∈ C ∩ A j, w x := by
          simp only [val, hA'0, Finset.sum_union hdisj0]
        have h2 : (val c' 0 : ℤ) = (∑ x ∈ A 0 \ C, (w x : ℤ)) + ∑ x ∈ C ∩ A j, (w x : ℤ) := by
          rw [h1, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        have h3 : (∑ x ∈ A 0 \ C, (w x : ℤ)) + ∑ x ∈ C ∩ A 0, (w x : ℤ) = (val c 0 : ℤ) := by
          rw [← hsplit0, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        change (val c' 0 : ℤ) = (val c 0 : ℤ) + ((∑ x ∈ C ∩ A j, (w x : ℤ)) - ∑ x ∈ C ∩ A 0, (w x : ℤ))
        linarith
      have hv'j : (val c' j : ℤ) = (val c j : ℤ) - d C := by
        have h1 : val c' j = ∑ x ∈ A j \ C, w x + ∑ x ∈ C ∩ A 0, w x := by
          simp only [val, hA'j, Finset.sum_union hdisjj]
        have h2 : (val c' j : ℤ) = (∑ x ∈ A j \ C, (w x : ℤ)) + ∑ x ∈ C ∩ A 0, (w x : ℤ) := by
          rw [h1, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        have h3 : (∑ x ∈ A j \ C, (w x : ℤ)) + ∑ x ∈ C ∩ A j, (w x : ℤ) = (val c j : ℤ) := by
          rw [← hsplitj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        change (val c' j : ℤ) = (val c j : ℤ) - ((∑ x ∈ C ∩ A j, (w x : ℤ)) - ∑ x ∈ C ∩ A 0, (w x : ℤ))
        linarith
      have hv'k : val c' k = val c k := by simp only [val, hA'k, A]
      have hgt0 : val c 0 < val c' 0 := by
        have : (val c 0 : ℤ) < (val c' 0 : ℤ) := by linarith
        exact_mod_cast this
      have hgtj : val c 0 < val c' j := by
        have : (val c 0 : ℤ) < (val c' j : ℤ) := by
          have hΔdef : Δ = (val c j : ℤ) - (val c 0 : ℤ) := rfl
          linarith
        exact_mod_cast this
      have hsc_lt : score c < score c' := by
        have hsc' : score c' =
            min (val c' 0) (min (val c' j) (val c' k)) * W +
              (val c' 0 + val c' j + val c' k - min (val c' 0) (min (val c' j) (val c' k)) -
                max (val c' 0) (max (val c' j) (val c' k))) := by
          rcases hj12 with rfl | rfl
          · simp only [k, score, ↓reduceIte]
          · have hsw := score_perm_eq W (val c') (Equiv.swap 1 2)
            simp only [k, score, Fin.reduceEq, ↓reduceIte]
            rw [← hsw]
            simp [Equiv.swap_apply_def]
        rw [hsc']
        change min (val c 0) (min (val c 1) (val c 2)) * W +
          (val c 0 + val c 1 + val c 2 - min (val c 0) (min (val c 1) (val c 2)) -
            max (val c 0) (max (val c 1) (val c 2))) < _
        exact score_gt_of_two_gt_one_ge W (val c 0) (val c 1) (val c 2)
          (val c' 0) (val c' j) (val c' k) h01 h12 hsum_lt_W hgt0 hgtj
          (hv'k ▸ h0_le_k) (hv'k ▸ hk_eq)
      exact not_le_of_gt hsc_lt (hcmax c' hc'prop)
    -- Deduce (C ∩ A j).card ≥ 2 and (C ∩ A 0).Nonempty
    have hCAj_ne : (C ∩ A j).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0le : d C ≤ 0 := by
        simp only [d, hempty, Finset.sum_empty, zero_sub, neg_nonpos]
        exact Finset.sum_nonneg fun x _ => Int.natCast_nonneg _
      omega
    obtain ⟨v1, hv1⟩ := hCAj_ne
    have hCAj_ge2 : 2 ≤ (C ∩ A j).card := by
      by_contra hlt2
      have hcard1 : (C ∩ A j).card = 1 := by
        have := Finset.one_le_card.mpr ⟨v1, hv1⟩
        omega
      obtain ⟨v0, hv0eq⟩ := Finset.card_eq_one.mp hcard1
      have hv0j : v0 ∈ A j := (Finset.mem_inter.mp (hv0eq ▸ Finset.mem_singleton_self v0)).2
      have hdle : d C ≤ (w v0 : ℤ) := by
        simp only [d, hv0eq, Finset.sum_singleton]
        have hnonneg : 0 ≤ ∑ x ∈ C ∩ A 0, (w x : ℤ) :=
          Finset.sum_nonneg fun x _ => Int.natCast_nonneg _
        omega
      have hltΔ := hwg_lt v0 hv0j
      omega
    obtain ⟨v2, hv2, hv12⟩ := Finset.exists_mem_ne (by omega : 1 < (C ∩ A j).card) v1
    have hCA0_ne : (C ∩ A 0).Nonempty := by
      obtain ⟨pwalk⟩ := hCreach v1 (Finset.mem_inter.mp hv1).1 v2 (Finset.mem_inter.mp hv2).1
      cases pwalk with
      | nil => exact (hv12 rfl).elim
      | @cons _ b _ hadj _ =>
        have hbC : b ∈ C := hCclosed v1 (Finset.mem_inter.mp hv1).1 b hadj.2.2 hadj.1
        have hcb0 : b ∈ A 0 := by
          rcases Finset.mem_union.mp hadj.2.2 with h0 | hj'
          · exact h0
          · exact (hcprop v1 b hadj.1 ((Finset.mem_filter.mp (Finset.mem_inter.mp hv1).2).2.trans
              (Finset.mem_filter.mp hj').2.symm)).elim
        exact ⟨b, Finset.mem_inter.mpr ⟨hbC, hcb0⟩⟩
    by_cases hall2 : ∀ x ∈ C, 2 ≤ (C.filter (G.Adj x)).card
    · have hCclosedG : ∀ x ∈ C, ∀ y : Fin m, G.Adj x y → y ∈ C := by
        intro x hx y hadj
        have hsub : C.filter (G.Adj x) ⊆ Finset.univ.filter (G.Adj x) :=
          fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        have heq := Finset.eq_of_subset_of_card_le hsub ((hdegF x).trans (hall2 x hx))
        have hyin : y ∈ C.filter (G.Adj x) := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        exact (Finset.mem_filter.mp hyin).1
      have hCuniv : C = Finset.univ :=
        closed_component_eq_univ G hconn C ⟨v1, (Finset.mem_inter.mp hv1).1⟩ hCclosedG
      have hAk_empty : A k = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hxk
        have hxU : x ∈ U := hCsubU (hCuniv ▸ Finset.mem_univ x)
        rcases Finset.mem_union.mp hxU with hx0 | hxj
        · exact hk0 ((Finset.mem_filter.mp hxk).2.symm.trans (Finset.mem_filter.mp hx0).2)
        · exact hkj ((Finset.mem_filter.mp hxk).2.symm.trans (Finset.mem_filter.mp hxj).2)
      have hvalk0 : val c k = 0 := by simp [val, A, hAk_empty]
      obtain ⟨x0, hx0⟩ := hCA0_ne
      have hval0pos : 0 < val c 0 :=
        lt_of_lt_of_le (hw x0) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_inter.mp hx0).2)
      omega
    · push Not at hall2
      obtain ⟨u₀, hu₀C, hdeg0_lt⟩ := hall2
      have hdeg0 : (C.filter (G.Adj u₀)).card ≤ 1 := by omega
      have hdeg0S : ∀ S : Finset (Fin m), S ⊆ C → (∀ y ∈ S, G.Adj u₀ y) → S.card ≤ 1 := fun S hSC hSadj =>
        (Finset.card_le_card (fun y hy => Finset.mem_filter.mpr ⟨hSC hy, hSadj y hy⟩)).trans hdeg0
      have hdegC : ∀ x ∈ C, (C.filter (G.Adj x)).card ≤ 2 := fun x _ =>
        (Finset.card_le_card (fun y hy => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)).trans (hdegF x)
      have hdegCS : ∀ x ∈ C, ∀ S : Finset (Fin m), S ⊆ C → (∀ y ∈ S, G.Adj x y) → S.card ≤ 2 :=
        fun x _ S _ hSadj => hdeg x S hSadj
      have hconnC : ∀ S : Finset (Fin m), S ⊆ C → u₀ ∈ S → S ≠ C →
          ∃ a ∈ S, ∃ b ∈ C, b ∉ S ∧ G.Adj a b := by
        intro S hSC hu0S hSne
        have hex : ∃ y ∈ C, y ∉ S := by
          by_contra hno
          push Not at hno
          exact hSne (Finset.Subset.antisymm hSC hno)
        obtain ⟨y, hyC, hyS⟩ := hex
        obtain ⟨pwalk⟩ := hCreach u₀ hu₀C y hyC
        have hstep : ∀ {u v : Fin m} (p : H.Walk u v), u ∈ C → u ∈ S → v ∉ S →
            ∃ a ∈ S, ∃ b ∈ C, b ∉ S ∧ G.Adj a b := by
          intro u v p
          induction p with
          | nil => intro _ huS hvS; exact (hvS huS).elim
          | @cons a b d hadj p ih =>
            intro haC haS hdS
            have hbC : b ∈ C := hCclosed a haC b hadj.2.2 hadj.1
            by_cases hbS : b ∈ S
            · exact ih hbC hbS hdS
            · exact ⟨a, haS, b, hbC, hbS, hadj.1⟩
        exact hstep pwalk hu₀C hu0S hyS
      obtain ⟨L, hLnd, hLhead, hLmem, hLch⟩ := exists_path_enum G C u₀ hu₀C hdegCS hdeg0S hconnC
      let n : ℕ := L.length
      have hCcard : C.card = n := by
        have hto : L.toFinset = C := by ext x; rw [List.mem_toFinset, hLmem]
        rw [← hto, List.toFinset_card_of_nodup hLnd]
      have hn3 : 3 ≤ n := by
        have hdisj : Disjoint (C ∩ A j) (C ∩ A 0) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            hj0 ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
        have hsub : (C ∩ A j) ∪ (C ∩ A 0) ⊆ C :=
          Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hCcard] at hle
        have h1 := Finset.one_le_card.mpr hCA0_ne
        omega
      let P (r : ℕ) : Finset (Fin m) := (L.take r).toFinset
      let f (r : ℕ) : ℤ := (∑ x ∈ P r ∩ A j, (w x : ℤ)) - (∑ x ∈ P r ∩ A 0, (w x : ℤ))
      have hf0 : f 0 = 0 := by simp only [f, P, List.take_zero, List.toFinset_nil, Finset.empty_inter, Finset.sum_empty, sub_self]
      have hfn : f n = d C := by
        have hPn : P n = C := by
          ext x
          simp only [P, n, List.take_length, List.mem_toFinset, hLmem]
        simp only [f, d, hPn]
      have hP_succ : ∀ (r : ℕ) (hr : r < n),
          P (r + 1) = insert L[r] (P r) ∧ L[r] ∉ P r := by
        intro r hr
        have htake : L.take (r + 1) = L.take r ++ [L[r]] := List.take_succ_eq_append_getElem hr
        have hnotmem : L[r] ∉ P r := by
          intro hmem
          have hmemL : L[r] ∈ L.take r := List.mem_toFinset.mp hmem
          obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp hmemL
          have hslt : s < r := by
            rw [List.length_take] at hs; omega
          have hget : (L.take r)[s] = L[s]'(by omega) := List.getElem_take
          rw [hget] at hseq
          have := (List.Nodup.getElem_inj_iff hLnd).mp hseq
          omega
        refine ⟨?_, hnotmem⟩
        ext x
        change x ∈ (L.take (r + 1)).toFinset ↔ x ∈ insert L[r] (P r)
        rw [htake]
        simp only [P, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
        tauto
      have hf_step : ∀ (r : ℕ) (hr : r < n),
          (c L[r] = j → f (r + 1) = f r + (w L[r] : ℤ)) ∧
          (c L[r] = 0 → f (r + 1) = f r - (w L[r] : ℤ)) := by
        intro r hr
        obtain ⟨hins, hnot⟩ := hP_succ r hr
        constructor
        · intro hcr
          have hmemj : L[r] ∈ A j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩
          have hnot0 : L[r] ∉ A 0 := fun h => hj0 (hcr.symm.trans (Finset.mem_filter.mp h).2)
          have hj_eq : P (r + 1) ∩ A j = insert L[r] (P r ∩ A j) := by
            rw [hins, Finset.insert_inter_of_mem hmemj]
          have h0_eq : P (r + 1) ∩ A 0 = P r ∩ A 0 := by
            rw [hins, Finset.insert_inter_of_notMem hnot0]
          have hnotj : L[r] ∉ P r ∩ A j := fun h => hnot (Finset.mem_inter.mp h).1
          simp only [f, hj_eq, h0_eq, Finset.sum_insert hnotj]
          omega
        · intro hcr
          have hmem0 : L[r] ∈ A 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩
          have hnotj : L[r] ∉ A j := fun h => hj0 ((Finset.mem_filter.mp h).2.symm.trans hcr)
          have hj_eq : P (r + 1) ∩ A j = P r ∩ A j := by
            rw [hins, Finset.insert_inter_of_notMem hnotj]
          have h0_eq : P (r + 1) ∩ A 0 = insert L[r] (P r ∩ A 0) := by
            rw [hins, Finset.insert_inter_of_mem hmem0]
          have hnot0 : L[r] ∉ P r ∩ A 0 := fun h => hnot (Finset.mem_inter.mp h).1
          simp only [f, hj_eq, h0_eq, Finset.sum_insert hnot0]
          omega
      have hex_ge : ∃ r : ℕ, Δ ≤ f (r + 1) := by
        refine ⟨n - 1, ?_⟩
        have h1 : n - 1 + 1 = n := by omega
        rw [h1, hfn]
        exact hCgeΔ
      let tStar : ℕ := Nat.find hex_ge
      have htStar_ge : Δ ≤ f (tStar + 1) := Nat.find_spec hex_ge
      have htStar_min : ∀ s < tStar, f (s + 1) < Δ := fun s hs =>
        lt_of_not_ge (Nat.find_min hex_ge hs)
      have htStar_lt : tStar < n := by
        have hle : tStar ≤ n - 1 := Nat.find_min' hex_ge (by
          have h1 : n - 1 + 1 = n := by omega
          rw [h1, hfn]; exact hCgeΔ)
        omega
      have hftStar_lt : f tStar < Δ := by
        cases ht : tStar with
        | zero => rw [hf0]; exact hΔpos
        | succ s => exact htStar_min s (by omega)
      have hL_in_U : ∀ (r : ℕ) (hr : r < n), c L[r] = 0 ∨ c L[r] = j := by
        intro r hr
        have hmemC : L[r] ∈ C := (hLmem _).mp (List.getElem_mem hr)
        rcases Finset.mem_union.mp (hCsubU hmemC) with h0 | hj'
        · exact Or.inl (Finset.mem_filter.mp h0).2
        · exact Or.inr (Finset.mem_filter.mp hj').2
      have hctStar : c L[tStar] = j := by
        rcases hL_in_U tStar htStar_lt with h0 | hj'
        · have hstep := (hf_step tStar htStar_lt).2 h0
          have hwpos : 0 < (w L[tStar] : ℤ) := by exact_mod_cast hw _
          omega
        · exact hj'
      have hftStar_pos : 0 < f tStar := by
        have hstep := (hf_step tStar htStar_lt).1 hctStar
        have hwlt := hwg_lt L[tStar] (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hctStar⟩)
        omega
      have hL_idx_eq : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a = b → L[a] = L[b] := by
        intro a b ha hb hab; subst hab; rfl
      have htStar_ge2 : 2 ≤ tStar := by
        by_contra hlt2
        have hcases : tStar = 0 ∨ tStar = 1 := by omega
        rcases hcases with h0 | h1
        · rw [h0, hf0] at hftStar_pos; omega
        · have hadj01 : G.Adj L[0] L[1] := chain_adj_getElem L hLch 0 (by omega)
          have hc1 : c L[1] = j := by
            rw [hL_idx_eq 1 tStar (by omega) htStar_lt h1.symm]
            exact hctStar
          have hc0 : c L[0] = 0 := by
            rcases hL_in_U 0 (by omega) with h | h
            · exact h
            · exact (hcprop L[0] L[1] hadj01 (h.trans hc1.symm)).elim
          have hf1 := (hf_step 0 (by omega)).2 hc0
          rw [hf0] at hf1
          change f 1 = 0 - (w L[0] : ℤ) at hf1
          have hwpos : 0 < (w L[0] : ℤ) := by exact_mod_cast hw _
          rw [h1] at hftStar_pos
          omega
      let t : ℕ := tStar - 1
      have ht1 : 1 ≤ t := by omega
      have ht_succ : t + 1 = tStar := by omega
      have ht_lt : t < n := by omega
      have ht1_lt : t + 1 < n := by omega
      have hadj_tt1 : G.Adj L[t] L[t + 1] := chain_adj_getElem L hLch t ht1_lt
      have hct1 : c L[t + 1] = j := by
        rw [hL_idx_eq (t + 1) tStar ht1_lt htStar_lt ht_succ]
        exact hctStar
      have hct : c L[t] = 0 := by
        rcases hL_in_U t ht_lt with h0 | hj'
        · exact h0
        · exact (hcprop L[t] L[t + 1] hadj_tt1 (hj'.trans hct1.symm)).elim
      have hft_lt : f t < Δ := by
        have hprev : t - 1 < tStar := by omega
        have heq : (t - 1) + 1 = t := by omega
        simpa [heq] using htStar_min (t - 1) hprev
      have hft_sub_pos : 0 < f t - (w L[t] : ℤ) := by
        have hstep := (hf_step t ht_lt).2 hct
        rw [ht_succ] at hstep
        omega
      let v : Fin m := L[t]
      have hv_not_Pt : v ∉ P t := (hP_succ t ht_lt).2
      have hv_adj_only : ∀ y : Fin m, G.Adj v y → y = L[t - 1]'(by omega) ∨ y = L[t + 1] := by
        intro y hadj
        have htm1 : t - 1 < n := by omega
        have htm1_succ : (t - 1) + 1 < n := by omega
        have hadj_prev : G.Adj L[t - 1] v := by
          have := chain_adj_getElem L hLch (t - 1) htm1_succ
          have heq : (t - 1) + 1 = t := by omega
          simpa [v, heq] using this
        have hne_pn : L[t - 1] ≠ L[t + 1] := by
          intro h
          have := (List.Nodup.getElem_inj_iff hLnd).mp h
          omega
        have hsub2 : ({L[t - 1], L[t + 1]} : Finset (Fin m)) ⊆ Finset.univ.filter (G.Adj v) := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_prev.symm⟩
          · rw [Finset.mem_singleton.mp hz1]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_tt1⟩
        have heq := Finset.eq_of_subset_of_card_le hsub2
          ((hdegF v).trans (by rw [Finset.card_pair hne_pn]))
        have hyin : y ∈ ({L[t - 1], L[t + 1]} : Finset (Fin m)) :=
          heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
        simpa using hyin
      have hno_chord : ∀ x ∈ P t, ∀ y ∈ C, y ∉ P t → y ≠ v → ¬ G.Adj x y := by
        intro x hxP y hyC hyNotP hyv hadj
        have hxL : x ∈ L.take t := List.mem_toFinset.mp hxP
        obtain ⟨r, hr_take, rfl⟩ := List.mem_iff_getElem.mp hxL
        have hr_lt : r < t := by rw [List.length_take] at hr_take; omega
        have hgetr : (L.take t)[r] = L[r]'(by omega) := List.getElem_take
        rw [hgetr] at hadj
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp ((hLmem _).mpr hyC)
        have hs_gt : t < s := by
          by_contra hle
          have hsle : s ≤ t := by omega
          rcases lt_or_eq_of_le hsle with hslt | rfl
          · apply hyNotP
            rw [List.mem_toFinset]
            have : (L.take t)[s]'(by rw [List.length_take]; omega) = L[s] := List.getElem_take
            rw [← this]
            exact List.getElem_mem _
          · exact hyv rfl
        by_cases hr0 : r = 0
        · subst hr0
          have hL0eq : L[0]'(by omega) = u₀ := by
            cases L with
            | nil => simp [n] at hn3
            | cons a as =>
              simp only [List.head?_cons, Option.some.injEq] at hLhead
              simpa using hLhead
          have hadj01 : G.Adj u₀ L[1] := hL0eq ▸ chain_adj_getElem L hLch 0 (by omega)
          have hne_1s : L[1] ≠ L[s] := by
            intro h
            have := (List.Nodup.getElem_inj_iff hLnd).mp h
            omega
          have hsub2 : ({L[1], L[s]} : Finset (Fin m)) ⊆ C.filter (G.Adj u₀) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzs
            · exact Finset.mem_filter.mpr ⟨(hLmem _).mp (List.getElem_mem (by omega)), hadj01⟩
            · rw [Finset.mem_singleton.mp hzs]
              exact Finset.mem_filter.mpr ⟨hyC, hL0eq ▸ hadj⟩
          have hc2 : 2 ≤ (C.filter (G.Adj u₀)).card := by
            have := Finset.card_le_card hsub2
            rw [Finset.card_pair hne_1s] at this
            exact this
          omega
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have hadj_rm : G.Adj L[r - 1] L[r] := by
            have := chain_adj_getElem L hLch (r - 1) (by omega)
            have heq : (r - 1) + 1 = r := by omega
            simpa [heq] using this
          have hadj_rp : G.Adj L[r] L[r + 1] := chain_adj_getElem L hLch r (by omega)
          have hne1 : L[r - 1] ≠ L[r + 1] := fun h => by
            have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
          have hne2 : L[r - 1] ≠ L[s] := fun h => by
            have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
          have hne3 : L[r + 1] ≠ L[s] := fun h => by
            have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
          have hsub3 : ({L[r - 1], L[r + 1], L[s]} : Finset (Fin m)) ⊆ C.filter (G.Adj L[r]) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_filter.mpr ⟨(hLmem _).mp (List.getElem_mem (by omega)), hadj_rm.symm⟩
            · rcases Finset.mem_insert.mp hz' with rfl | hzs
              · exact Finset.mem_filter.mpr ⟨(hLmem _).mp (List.getElem_mem (by omega)), hadj_rp⟩
              · rw [Finset.mem_singleton.mp hzs]
                exact Finset.mem_filter.mpr ⟨hyC, hadj⟩
          have hc3 : 3 ≤ (C.filter (G.Adj L[r])).card := by
            have h3 : ({L[r - 1], L[r + 1], L[s]} : Finset (Fin m)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
              simp [hne1, hne2]
            exact h3 ▸ Finset.card_le_card hsub3
          have hle2 := hdegC L[r] ((hLmem _).mp (List.getElem_mem (by omega)))
          omega
      have hPt_sub_C : P t ⊆ C := fun x hx =>
        (hLmem x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
      let c' : Fin m → Fin 3 := fun x =>
        if x = v then k
        else if x ∈ P t then (if c x = 0 then j else 0)
        else c x
      have hc'prop : ∀ x y, G.Adj x y → c' x ≠ c' y := by
        intro x y hadj
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ v := fun h => G.loopless.irrefl v (h ▸ hadj)
          simp only [c', ↓reduceIte, if_neg hyv]
          rcases hv_adj_only y hadj with rfl | rfl
          · have hcy : c L[t - 1] = 0 ∨ c L[t - 1] = j := hL_in_U (t - 1) (by omega)
            split_ifs
            · exact hkj
            · exact hk0
            · rcases hcy with h | h <;> rw [h]
              · exact hk0
              · exact hkj
          · have hcy : c L[t + 1] = 0 ∨ c L[t + 1] = j := hL_in_U (t + 1) ht1_lt
            split_ifs
            · exact hkj
            · exact hk0
            · rcases hcy with h | h <;> rw [h]
              · exact hk0
              · exact hkj
        · by_cases hyv : y = v
          · subst hyv
            simp only [c', hxv, ↓reduceIte]
            rcases hv_adj_only x hadj.symm with rfl | rfl
            · have hcx : c L[t - 1] = 0 ∨ c L[t - 1] = j := hL_in_U (t - 1) (by omega)
              split_ifs
              · exact hkj.symm
              · exact hk0.symm
              · rcases hcx with h | h <;> rw [h]
                · exact hk0.symm
                · exact hkj.symm
            · have hcx : c L[t + 1] = 0 ∨ c L[t + 1] = j := hL_in_U (t + 1) ht1_lt
              split_ifs
              · exact hkj.symm
              · exact hk0.symm
              · rcases hcx with h | h <;> rw [h]
                · exact hk0.symm
                · exact hkj.symm
          · simp only [c', hxv, hyv, ↓reduceIte]
            by_cases hxP : x ∈ P t <;> by_cases hyP : y ∈ P t
            · simp only [hxP, hyP, ↓reduceIte]
              have hxU := hCsubU (hPt_sub_C hxP)
              have hyU := hCsubU (hPt_sub_C hyP)
              rcases Finset.mem_union.mp hxU with hx0 | hxj <;>
                rcases Finset.mem_union.mp hyU with hy0 | hyj
              · exact (hcprop x y hadj ((Finset.mem_filter.mp hx0).2.trans (Finset.mem_filter.mp hy0).2.symm)).elim
              · rw [(Finset.mem_filter.mp hx0).2, (Finset.mem_filter.mp hyj).2]
                simp only [↓reduceIte, hj0]
                exact hj0
              · rw [(Finset.mem_filter.mp hxj).2, (Finset.mem_filter.mp hy0).2]
                simp only [↓reduceIte, hj0]
                exact hj0.symm
              · exact (hcprop x y hadj ((Finset.mem_filter.mp hxj).2.trans (Finset.mem_filter.mp hyj).2.symm)).elim
            · simp only [hxP, hyP, ↓reduceIte]
              by_cases hyU : y ∈ U
              · exact (hno_chord x hxP y (hCclosed x (hPt_sub_C hxP) y hyU hadj) hyP hyv hadj).elim
              · have hcyk : c y = k := by
                  rcases hcover3 (c y) with h | h | h
                  · exact (hyU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
                  · exact (hyU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
                  · exact h
                rw [hcyk]
                split_ifs <;> [exact hkj.symm; exact hk0.symm]
            · simp only [hxP, hyP, ↓reduceIte]
              by_cases hxU : x ∈ U
              · exact (hno_chord y hyP x (hCclosed y (hPt_sub_C hyP) x hxU hadj.symm) hxP hxv hadj.symm).elim
              · have hcxk : c x = k := by
                  rcases hcover3 (c x) with h | h | h
                  · exact (hxU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
                  · exact (hxU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).elim
                  · exact h
                rw [hcxk]
                split_ifs <;> [exact hkj; exact hk0]
            · simp only [hxP, hyP, ↓reduceIte]
              exact hcprop x y hadj
      have hv_in_A0 : v ∈ A 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩
      have hv_not_Ak : v ∉ A k := fun h => hk0 ((Finset.mem_filter.mp h).2.symm.trans hct)
      have hA'k : Finset.univ.filter (fun x => c' x = k) = insert v (A k) := by
        ext x
        simp only [c', A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxv : x = v
        · simp [hxv]
        · simp only [hxv, ↓reduceIte, false_or]
          by_cases hxP : x ∈ P t
          · simp only [hxP, ↓reduceIte]
            have hne_k : c x ≠ k := by
              rcases Finset.mem_union.mp (hCsubU (hPt_sub_C hxP)) with h0 | hj'
              · rw [(Finset.mem_filter.mp h0).2]; exact hk0.symm
              · rw [(Finset.mem_filter.mp hj').2]; exact hkj.symm
            split_ifs <;> simp [hkj.symm, hk0.symm, hne_k]
          · simp [hxP]
      have hA'0 : Finset.univ.filter (fun x => c' x = 0) = ((A 0 \ P t).erase v) ∪ (P t ∩ A j) := by
        ext x
        simp only [c', A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter]
        by_cases hxv : x = v
        · subst hxv
          simp [hk0, hv_not_Pt]
        · simp only [hxv, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
          by_cases hxP : x ∈ P t
          · simp only [hxP, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
            by_cases hc0 : c x = 0
            · simp [hc0, hj0, hj0.symm]
            · have hcxj : c x = j := by
                rcases Finset.mem_union.mp (hCsubU (hPt_sub_C hxP)) with h0 | hj'
                · exact (hc0 (Finset.mem_filter.mp h0).2).elim
                · exact (Finset.mem_filter.mp hj').2
              simp [hcxj]
          · simp [hxP]
      have hA'j : Finset.univ.filter (fun x => c' x = j) = (A j \ P t) ∪ (P t ∩ A 0) := by
        ext x
        simp only [c', A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_sdiff, Finset.mem_inter]
        by_cases hxv : x = v
        · subst hxv
          have hcvj : c v ≠ j := fun h => hj0 (h.symm.trans hct)
          simp [hkj, hv_not_Pt, hcvj]
        · simp only [hxv, ↓reduceIte]
          by_cases hxP : x ∈ P t
          · simp only [hxP, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
            by_cases hc0 : c x = 0
            · simp [hc0]
            · simp [hc0, hj0.symm]
          · simp [hxP]
      have hdisj0 : Disjoint ((A 0 \ P t).erase v) (P t ∩ A j) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp h1).2).2 (Finset.mem_inter.mp h2).1
      have hdisjj : Disjoint (A j \ P t) (P t ∩ A 0) :=
        Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
      have hsplit0 : ∑ x ∈ (A 0 \ P t).erase v, w x + w v + ∑ x ∈ P t ∩ A 0, w x = val c 0 := by
        have h1 : w v + ∑ x ∈ (A 0 \ P t).erase v, w x = ∑ x ∈ A 0 \ P t, w x :=
          Finset.add_sum_erase (A 0 \ P t) w (Finset.mem_sdiff.mpr ⟨hv_in_A0, hv_not_Pt⟩)
        have h2 : ∑ x ∈ A 0 \ P t, w x + ∑ x ∈ P t ∩ A 0, w x = ∑ x ∈ A 0, w x :=
          finset_sum_sdiff_add_inter (A 0) (P t) w
        change ∑ x ∈ (A 0 \ P t).erase v, w x + w v + ∑ x ∈ P t ∩ A 0, w x = ∑ x ∈ A 0, w x
        linarith
      have hsplitj : ∑ x ∈ A j \ P t, w x + ∑ x ∈ P t ∩ A j, w x = val c j :=
        finset_sum_sdiff_add_inter (A j) (P t) w
      have hv'k : val c' k = val c k + w v := by
        change ∑ x ∈ Finset.univ.filter (fun x => c' x = k), w x = (∑ x ∈ A k, w x) + w v
        rw [hA'k, Finset.sum_insert hv_not_Ak, add_comm]
      have hv'0 : (val c' 0 : ℤ) = (val c 0 : ℤ) + f t - (w v : ℤ) := by
        have h1 : val c' 0 = ∑ x ∈ (A 0 \ P t).erase v, w x + ∑ x ∈ P t ∩ A j, w x := by
          simp only [val, hA'0, Finset.sum_union hdisj0]
        have h2 : (val c' 0 : ℤ) = (∑ x ∈ (A 0 \ P t).erase v, (w x : ℤ)) + ∑ x ∈ P t ∩ A j, (w x : ℤ) := by
          rw [h1, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        have h3 : (∑ x ∈ (A 0 \ P t).erase v, (w x : ℤ)) + (w v : ℤ) + ∑ x ∈ P t ∩ A 0, (w x : ℤ) = (val c 0 : ℤ) := by
          rw [← hsplit0, Nat.cast_add, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        change (val c' 0 : ℤ) = (val c 0 : ℤ) + ((∑ x ∈ P t ∩ A j, (w x : ℤ)) - ∑ x ∈ P t ∩ A 0, (w x : ℤ)) - (w v : ℤ)
        linarith
      have hv'j : (val c' j : ℤ) = (val c j : ℤ) - f t := by
        have h1 : val c' j = ∑ x ∈ A j \ P t, w x + ∑ x ∈ P t ∩ A 0, w x := by
          simp only [val, hA'j, Finset.sum_union hdisjj]
        have h2 : (val c' j : ℤ) = (∑ x ∈ A j \ P t, (w x : ℤ)) + ∑ x ∈ P t ∩ A 0, (w x : ℤ) := by
          rw [h1, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        have h3 : (∑ x ∈ A j \ P t, (w x : ℤ)) + ∑ x ∈ P t ∩ A j, (w x : ℤ) = (val c j : ℤ) := by
          rw [← hsplitj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
        change (val c' j : ℤ) = (val c j : ℤ) - ((∑ x ∈ P t ∩ A j, (w x : ℤ)) - ∑ x ∈ P t ∩ A 0, (w x : ℤ))
        linarith
      have hgt0 : val c 0 < val c' 0 := by
        have : (val c 0 : ℤ) < (val c' 0 : ℤ) := by linarith
        exact_mod_cast this
      have hgtj : val c 0 < val c' j := by
        have : (val c 0 : ℤ) < (val c' j : ℤ) := by
          have hΔdef : Δ = (val c j : ℤ) - (val c 0 : ℤ) := rfl
          linarith
        exact_mod_cast this
      have hgtk : val c 0 < val c' k := by
        rw [hv'k]
        exact lt_of_le_of_lt h0_le_k (Nat.lt_add_of_pos_right (hw v))
      have hsc_lt : score c < score c' := by
        have hsc' : score c' =
            min (val c' 0) (min (val c' j) (val c' k)) * W +
              (val c' 0 + val c' j + val c' k - min (val c' 0) (min (val c' j) (val c' k)) -
                max (val c' 0) (max (val c' j) (val c' k))) := by
          rcases hj12 with rfl | rfl
          · simp only [k, score, ↓reduceIte]
          · have hsw := score_perm_eq W (val c') (Equiv.swap 1 2)
            simp only [k, score, Fin.reduceEq, ↓reduceIte]
            rw [← hsw]
            simp [Equiv.swap_apply_def]
        rw [hsc']
        change min (val c 0) (min (val c 1) (val c 2)) * W +
          (val c 0 + val c 1 + val c 2 - min (val c 0) (min (val c 1) (val c 2)) -
            max (val c 0) (max (val c 1) (val c 2))) < _
        exact score_gt_of_all_gt W (val c 0) (val c 1) (val c 2)
          (val c' 0) (val c' j) (val c' k) h01 h12 hsum_lt_W hgt0 hgtj hgtk
      exact not_le_of_gt hsc_lt (hcmax c' hc'prop)

lemma exists_indep_card_ge_three {m : ℕ} (G : SimpleGraph (Fin m))
    (hU : ¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) :
    ∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
  classical
  by_contra hno
  push Not at hno
  apply hU
  refine ⟨Finset.univ, ?_⟩
  intro P hP hPdisj
  have hPfeas : IsFeasible G P := by
    refine ⟨hPdisj, fun i u hu v hv hadj => ?_⟩
    have huv : u = v := Finset.card_le_one.mp (hP i).2 u hu v hv
    exact G.loopless.irrefl u (huv ▸ hadj)
  let Ext : Finset (Fin 3 → Finset (Fin m)) :=
    Finset.univ.filter (fun A => IsFeasible G A ∧ ∀ i, P i ⊆ A i)
  have hEne : Ext.Nonempty := ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPfeas, fun _ => Finset.Subset.refl _⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image Ext (fun A => ∑ i : Fin 3, (A i).card) hEne
  obtain ⟨hAf, hPA⟩ := (Finset.mem_filter.mp hAmem).2
  refine ⟨A, hAf, ?_, ?_⟩
  · intro u hu i
    by_contra hno_adj
    push Not at hno_adj
    let A' : Fin 3 → Finset (Fin m) := Function.update A i (insert u (A i))
    have hA'feas : IsFeasible G A' := by
      constructor
      · intro a b hab
        by_cases ha : a = i
        · subst ha
          have hb : b ≠ a := hab.symm
          simp only [A', Function.update_self, Function.update_of_ne hb, Finset.disjoint_insert_left]
          exact ⟨hu b, hAf.1 a b hab⟩
        · by_cases hb : b = i
          · subst hb
            simp only [A', Function.update_self, Function.update_of_ne ha, Finset.disjoint_insert_right]
            exact ⟨hu a, hAf.1 a b hab⟩
          · simp only [A', Function.update_of_ne ha, Function.update_of_ne hb]
            exact hAf.1 a b hab
      · intro a x hx y hy hadj
        by_cases ha : a = i
        · subst ha
          simp only [A', Function.update_self, Finset.mem_insert] at hx hy
          rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
          · exact G.loopless.irrefl _ hadj
          · exact hno_adj y hyA hadj
          · exact hno_adj x hxA hadj.symm
          · exact hAf.2 a x hxA y hyA hadj
        · simp only [A', Function.update_of_ne ha] at hx hy
          exact hAf.2 a x hx y hy hadj
    have hPA' : ∀ a, P a ⊆ A' a := by
      intro a
      by_cases ha : a = i
      · subst ha; simp only [A', Function.update_self]
        exact (hPA a).trans (Finset.subset_insert _ _)
      · simp only [A', Function.update_of_ne ha]; exact hPA a
    have hA'mem : A' ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'feas, hPA'⟩
    have hle := hAmax A' hA'mem
    have hlt : ∑ a : Fin 3, (A a).card < ∑ a : Fin 3, (A' a).card := by
      apply Finset.sum_lt_sum
      · intro a _
        by_cases ha : a = i
        · subst ha; simp only [A', Function.update_self]
          exact Finset.card_le_card (Finset.subset_insert _ _)
        · simp only [A', Function.update_of_ne ha]; exact le_rfl
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        simp only [A', Function.update_self, Finset.card_insert_of_notMem (hu i)]
        omega
    omega
  · intro i
    refine ⟨hPA i, Finset.subset_univ _, ?_⟩
    by_contra hgt2
    obtain ⟨u, hu, v, hv, hadj⟩ := hno (A i) (by omega)
    exact hAf.2 i u hu v hv hadj

lemma greedy_partition_three_ef1 {m : ℕ} (w : Fin m → ℕ) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k + 3 →
      ∃ A : Fin 3 → Finset (Fin m),
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i, (A i).Nonempty) ∧
        (∀ i, A i ⊆ S) ∧
        (∀ g ∈ S, ∃ i, g ∈ A i) ∧
        IsEF1 (fun _ g => (w g : ℝ)) A := by
  intro k
  induction k with
  | zero =>
    intro S hS
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
    let A : Fin 3 → Finset (Fin m) := ![{x}, {y}, {z}]
    refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [A, hxy, hxz, hyz, Ne.symm] at hij ⊢
    · intro i; fin_cases i <;> simp [A]
    · intro i; fin_cases i <;> simp [A, Finset.subset_iff]
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg1
      · exact ⟨0, by simp [A]⟩
      · rcases Finset.mem_insert.mp hg1 with rfl | hg2
        · exact ⟨1, by simp [A]⟩
        · rw [Finset.mem_singleton.mp hg2]; exact ⟨2, by simp [A]⟩
    · rw [ef1_iff_nat]
      intro i j
      right
      fin_cases j
      · exact ⟨x, by simp [A], by simp [A]⟩
      · exact ⟨y, by simp [A], by simp [A]⟩
      · exact ⟨z, by simp [A], by simp [A]⟩
  | succ k ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hSne
    have hcard_e : (S.erase x).card = k + 3 := by
      have := Finset.card_erase_of_mem hx; omega
    obtain ⟨A, hdisj, hne, hsub, hcov, hef1⟩ := ih (S.erase x) hcard_e
    have hxnot : ∀ i, x ∉ A i := fun i hxi => (Finset.mem_erase.mp (hsub i hxi)).1 rfl
    obtain ⟨i₀, _, hi₀min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 3 => ∑ g ∈ A i, w g)
      Finset.univ_nonempty
    let A' : Fin 3 → Finset (Fin m) := Function.update A i₀ (insert x (A i₀))
    have hA'sub : ∀ i, A i ⊆ A' i := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [A', Finset.subset_insert]
      · simp [A', hi]
    refine ⟨A', ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i = i₀
      · subst hi
        have hj : j ≠ i := hij.symm
        simp only [A', Function.update_self, Function.update_of_ne hj, Finset.disjoint_insert_left]
        exact ⟨hxnot j, hdisj i j hij⟩
      · by_cases hj : j = i₀
        · subst hj
          simp only [A', Function.update_self, Function.update_of_ne hi, Finset.disjoint_insert_right]
          exact ⟨hxnot i, hdisj i j hij⟩
        · simp only [A', Function.update_of_ne hi, Function.update_of_ne hj]
          exact hdisj i j hij
    · intro i
      exact (hne i).mono (hA'sub i)
    · intro i y hy
      by_cases hi : i = i₀
      · subst hi
        simp only [A', Function.update_self, Finset.mem_insert] at hy
        rcases hy with rfl | hyA
        · exact hx
        · exact (Finset.mem_erase.mp (hsub i hyA)).2
      · simp only [A', Function.update_of_ne hi] at hy
        exact (Finset.mem_erase.mp (hsub i hy)).2
    · intro g hg
      by_cases hgx : g = x
      · subst hgx; exact ⟨i₀, by simp [A']⟩
      · obtain ⟨i, hi⟩ := hcov g (Finset.mem_erase.mpr ⟨hgx, hg⟩)
        exact ⟨i, hA'sub i hi⟩
    · rw [ef1_iff_nat]
      have hef1N := (ef1_iff_nat w A).mp hef1
      intro i j
      by_cases hj : j = i₀
      · subst hj
        right
        refine ⟨x, by simp [A'], ?_⟩
        simp only [A', Function.update_self, Finset.erase_insert (hxnot j)]
        exact (hi₀min i (Finset.mem_univ _)).trans (Finset.sum_le_sum_of_subset (hA'sub i))
      · rcases hef1N i j with he | ⟨g, hg, hle⟩
        · exact Or.inl (by simp [A', hj, he])
        · right
          refine ⟨g, by simp [A', hj, hg], ?_⟩
          simp only [A', Function.update_of_ne hj]
          exact hle.trans (Finset.sum_le_sum_of_subset (hA'sub i))

lemma complete_indep_ef1 {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin m → ℕ)
    (I : Finset (Fin m)) (hIcard : 3 ≤ I.card)
    (hIindep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hIdom : ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w g : ℝ)) A := by
  obtain ⟨A, hdisj, hne, hsub, hcov, hef1⟩ :=
    greedy_partition_three_ef1 w (I.card - 3) I (by omega)
  refine ⟨A, ⟨hdisj, fun i u hu v hv => hIindep u (hsub i hu) v (hsub i hv)⟩, ?_, hef1⟩
  intro u hu i
  have huNotI : u ∉ I := by
    intro huI
    obtain ⟨j, hj⟩ := hcov u huI
    exact hu j hj
  obtain ⟨v, hv⟩ := hne i
  exact ⟨v, hv, hIdom u huNotI v (hsub i hv)⟩

lemma five_le_of_deg_ge_three_no_univ {m : ℕ} (G : SimpleGraph (Fin m))
    (hno_univ : ∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj v u)
    (hdeg3 : ∃ v, ∃ S : Finset (Fin m), 3 ≤ S.card ∧ ∀ u ∈ S, G.Adj v u) :
    5 ≤ m := by
  obtain ⟨v, N, hv3, hNadj⟩ := hdeg3
  obtain ⟨u, huv, hnadj⟩ := hno_univ v
  have hvNotN : v ∉ N := fun h => G.loopless.irrefl v (hNadj v h)
  have huNotN : u ∉ N := fun h => hnadj (hNadj u h)
  have hcard : (insert u (insert v N)).card ≤ m := by
    simpa using Finset.card_le_univ (insert u (insert v N))
  rw [Finset.card_insert_of_notMem (by simp [huv, huNotN]),
    Finset.card_insert_of_notMem hvNotN] at hcard
  omega

lemma solve_all (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin m → ℕ),
      (∀ g, 0 < w g) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        IsEF1 (fun _ g => (w g : ℝ)) A := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm G w hw
    by_cases hU : ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
        (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
        (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
        ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
          ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2
    · obtain ⟨U, hU⟩ := hU
      exact OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2.bounded_completion
        G (fun _ g => (w g : ℝ)) (fun _ g => Nat.cast_nonneg _) U hU
    by_cases hB : ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
        IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
        (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
        ∀ (_ j k : Fin 3), j ≠ r →
          B r j = ∅ ∨ ∃ g ∈ B r j,
            (∑ h ∈ (B r j).erase g, (w h : ℝ)) ≤ ∑ h ∈ B r k, (w h : ℝ)
    · exact OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2.three_roots
        G (fun _ g => (w g : ℝ)) (fun _ g => Nat.cast_nonneg _) hB
    by_cases hconn : G.Connected
    · by_cases huniv : ∃ v : Fin m, ∀ u, u ≠ v → G.Adj v u
      · obtain ⟨v, hv⟩ := huniv
        by_cases hm1 : m = 1
        · let A : Fin 3 → Finset (Fin m) := ![{v}, ∅, ∅]
          refine ⟨A, ?_, ?_, ?_⟩
          · constructor
            · intro i j hij; fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
            · intro i x _ y _ hadj
              have hxy : x = y := Fin.ext (by omega)
              exact G.loopless.irrefl x (hxy ▸ hadj)
          · intro u hu
            have huv : u = v := Fin.ext (by omega)
            exact (hu 0 (by simp [A, huv])).elim
          · rw [ef1_iff_nat]
            intro i j
            fin_cases j
            · exact Or.inr ⟨v, by simp [A], by simp [A]⟩
            · exact Or.inl (by simp [A])
            · exact Or.inl (by simp [A])
        · let S : Finset (Fin m) := Finset.univ.erase v
          have hScard : S.card = m - 1 := by simp [S]
          have hSlt : S.card < m := by omega
          have hSpos : 1 ≤ S.card := by omega
          obtain ⟨A, hAsub, hAf, hAm, hAe⟩ :=
            lift_sub_allocation G w S (fun G' w' hw' => ih S.card hSlt hSpos G' w' hw') hw
          exact universal_vertex_elim G w hw v hv A hAsub hAf hAm hAe
      · have hno_univ : ∀ v, ∃ u, u ≠ v ∧ ¬ G.Adj v u := by
          push Not at huniv; exact huniv
        by_cases hdeg2 : ∀ v (S : Finset (Fin m)), (∀ u ∈ S, G.Adj v u) → S.card ≤ 2
        · exact connected_deg_le_two_ef1 G w hw hconn hdeg2
        · have hdeg3 : ∃ v, ∃ S : Finset (Fin m), 3 ≤ S.card ∧ ∀ u ∈ S, G.Adj v u := by
            push Not at hdeg2
            obtain ⟨v, S, hSadj, hScard⟩ := hdeg2
            exact ⟨v, S, by omega, hSadj⟩
          have hm5 : 5 ≤ m := five_le_of_deg_ge_three_no_univ G hno_univ hdeg3
          have hind3 : ∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v :=
            exists_indep_card_ge_three G hU
          by_cases hdom : ∃ I : Finset (Fin m), 3 ≤ I.card ∧
              (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ ∀ u ∉ I, ∀ v ∈ I, G.Adj u v
          · obtain ⟨I, hIc, hIi, hId⟩ := hdom
            exact complete_indep_ef1 G w I hIc hIi hId
          · by_cases h2c : ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v
            · exact h1 m hm5 G w hw hconn hno_univ hdeg3 hind3 hdom hU hB h2c
            · by_cases h3c : ∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v
              · exact h2 m hm5 G w hw hconn hno_univ hdeg3 hind3 hdom hU hB h2c h3c
              · exact h3 m hm5 G w hw hconn hno_univ hdeg3 hind3 hdom hU hB h3c
    · obtain ⟨S, hSne, hScne, hsep⟩ := disconnected_split hm G hconn
      have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr hSne
      have hScpos : 1 ≤ Sᶜ.card := Finset.one_le_card.mpr hScne
      have htot : S.card + Sᶜ.card = m := by
        simp [Finset.card_add_card_compl]
      have hSlt : S.card < m := by omega
      have hSclt : Sᶜ.card < m := by omega
      obtain ⟨A, hAsub, hAf, hAm, hAe⟩ :=
        lift_sub_allocation G w S (fun G' w' hw' => ih S.card hSlt hSpos G' w' hw') hw
      obtain ⟨B, hBsub, hBf, hBm, hBe⟩ :=
        lift_sub_allocation G w Sᶜ (fun G' w' hw' => ih Sᶜ.card hSclt hScpos G' w' hw') hw
      exact pair_opposite_order G w S hsep A B hAsub hBsub hAf hBf hAm hBm hAe hBe

theorem main : H1 → H2 → H3 →
    OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2.H1 := by
  intro h1 h2 h3 m hm G w hw _ _
  exact solve_all h1 h2 h3 m hm G w hw

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H1_R1
