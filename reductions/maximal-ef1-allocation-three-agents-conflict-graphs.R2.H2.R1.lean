import OMAReductions.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2

/-!
Structural reduction of the conflicting-balanced-partitions case (`R2.H2`) for three
heterogeneous additive agents on a conflict graph.

We prove seven elimination and structural theorems:
1. Every instance with `m ≤ 4` admits a bounded completion (`U = Finset.univ`), so `5 ≤ m`.
2. From `¬ ∃ U`, the conflict graph has independence number at least 3 (`α(G) ≥ 3`).
3. No three distinct vertices can jointly dominate all remaining vertices (otherwise the
   singleton allocation is feasible, maximal, and EF1 for arbitrary valuations).
4. Three-agent heterogeneous Round-Robin EF1 solves every graph having an independent set
   of size at least 3 complete to its complement (eliminating all complete multipartite
   graphs and empty graphs).
5. Every graph with maximum degree at most 1 (matchings plus isolated vertices) admits a
   complete EF1 allocation for arbitrary heterogeneous additive valuations via three-agent
   envy-cycle elimination and topological edge allocation, forcing `Δ(G) ≥ 2`.
6. Rigidity forces all three agents to have pairwise strictly non-proportional valuations.
7. Every balanced maximal feasible allocation for agent `i` has all three bundles nonempty
   and its common strongly-envied rigid bundle has cardinality at least 2.

The remaining reduced core is split by chromatic number into bipartite (`H1`),
non-bipartite 3-colorable (`H2`), and non-3-colorable (`H3`) instances.
-/

namespace OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1

open OMA.S_maximal_ef1_allocation_three_agents_conflict_graphs
  (IsFeasible IsMaximal IsEF1)

/-- Bipartite instances (`χ(G) = 2`, `Δ(G) ≥ 2`) in the reduced heterogeneous rigid core. -/
def H1 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ),
    (∀ i g, 0 < w i g) →
    (∀ i j : Fin 3, i ≠ j → ∃ g h : Fin m, w i g * w j h ≠ w i h * w j g) →
    (∃ v a b : Fin m, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ u, u ≠ x → u ≠ y → u ≠ z → G.Adj u x ∧ G.Adj u y ∧ G.Adj u z) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w i h : ℝ)) ≤ ∑ h ∈ B r k, (w i h : ℝ)) →
    (∀ i, ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w i g : ℝ)) A) →
    (∀ (i : Fin 3) (A : Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
      IsEF1 (fun _ g => (w i g : ℝ)) A →
      (∀ s, (A s).Nonempty) ∧ ∃ r : Fin 3, 2 ≤ (A r).card ∧ ∀ j : Fin 3, j ≠ i →
        ∀ s : Fin 3, s ≠ r → ∀ g ∈ A r,
          (∑ h ∈ A s, (w j h : ℝ)) < ∑ h ∈ (A r).erase g, (w j h : ℝ)) →
    (∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun i g => (w i g : ℝ)) A

/-- Non-bipartite 3-colorable instances (`χ(G) = 3`, `Δ(G) ≥ 2`) in the reduced rigid core. -/
def H2 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ),
    (∀ i g, 0 < w i g) →
    (∀ i j : Fin 3, i ≠ j → ∃ g h : Fin m, w i g * w j h ≠ w i h * w j g) →
    (∃ v a b : Fin m, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ u, u ≠ x → u ≠ y → u ≠ z → G.Adj u x ∧ G.Adj u y ∧ G.Adj u z) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w i h : ℝ)) ≤ ∑ h ∈ B r k, (w i h : ℝ)) →
    (∀ i, ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w i g : ℝ)) A) →
    (∀ (i : Fin 3) (A : Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
      IsEF1 (fun _ g => (w i g : ℝ)) A →
      (∀ s, (A s).Nonempty) ∧ ∃ r : Fin 3, 2 ≤ (A r).card ∧ ∀ j : Fin 3, j ≠ i →
        ∀ s : Fin 3, s ≠ r → ∀ g ∈ A r,
          (∑ h ∈ A s, (w j h : ℝ)) < ∑ h ∈ (A r).erase g, (w j h : ℝ)) →
    (¬ ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun i g => (w i g : ℝ)) A

/-- Non-3-colorable instances (`χ(G) ≥ 4`, `Δ(G) ≥ 2`) in the reduced heterogeneous rigid core. -/
def H3 : Prop :=
  ∀ (m : ℕ), 5 ≤ m → ∀ (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ),
    (∀ i g, 0 < w i g) →
    (∀ i j : Fin 3, i ≠ j → ∃ g h : Fin m, w i g * w j h ≠ w i h * w j g) →
    (∃ v a b : Fin m, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
    (¬ ∃ I : Finset (Fin m), 3 ≤ I.card ∧ (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) →
    (¬ ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ u, u ≠ x → u ≠ y → u ≠ z → G.Adj u x ∧ G.Adj u y ∧ G.Adj u z) →
    (¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) →
    (¬ ∃ B : Fin 3 → Fin 3 → Finset (Fin m), ∀ r : Fin 3,
      IsFeasible G (B r) ∧ IsMaximal G (B r) ∧
      (∀ j, ∃ g ∈ B j j, (B j j).erase g ⊆ B r j ∧ (j ≠ r → g ∉ B r j)) ∧
      ∀ (i j k : Fin 3), j ≠ r →
        B r j = ∅ ∨ ∃ g ∈ B r j,
          (∑ h ∈ (B r j).erase g, (w i h : ℝ)) ≤ ∑ h ∈ B r k, (w i h : ℝ)) →
    (∀ i, ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w i g : ℝ)) A) →
    (∀ (i : Fin 3) (A : Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
      IsEF1 (fun _ g => (w i g : ℝ)) A →
      (∀ s, (A s).Nonempty) ∧ ∃ r : Fin 3, 2 ≤ (A r).card ∧ ∀ j : Fin 3, j ≠ i →
        ∀ s : Fin 3, s ≠ r → ∀ g ∈ A r,
          (∑ h ∈ A s, (w j h : ℝ)) < ∑ h ∈ (A r).erase g, (w j h : ℝ)) →
    (¬ ∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v) →
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun i g => (w i g : ℝ)) A

lemma ef1_het_iff_nat {m : ℕ} (w : Fin 3 → Fin m → ℕ) (A : Fin 3 → Finset (Fin m)) :
    IsEF1 (fun i g => (w i g : ℝ)) A ↔
      ∀ i j, A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, w i h ≤ ∑ h ∈ A i, w i h := by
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

lemma m_ge_five_of_hU {m : ℕ} (G : SimpleGraph (Fin m))
    (hU : ¬ ∃ U : Finset (Fin m), ∀ P : Fin 3 → Finset (Fin m),
      (∀ i, P i ⊆ U ∧ (P i).card ≤ 1) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
      ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
        ∀ i, P i ⊆ A i ∧ A i ⊆ U ∧ (A i).card ≤ 2) :
    5 ≤ m := by
  classical
  by_contra hlt5
  apply hU
  refine ⟨Finset.univ, ?_⟩
  intro P hP hPdisj
  have hPfeas : IsFeasible G P := by
    refine ⟨hPdisj, fun i u hu v hv hadj => ?_⟩
    have huv : u = v := Finset.card_le_one.mp (hP i).2 u hu v hv
    exact G.loopless.irrefl u (huv ▸ hadj)
  let Ext : Finset (Fin 3 → Finset (Fin m)) :=
    Finset.univ.filter (fun A => IsFeasible G A ∧ ∀ i, P i ⊆ A i ∧ (A i).card ≤ 1)
  have hEne : Ext.Nonempty :=
    ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPfeas, fun i => ⟨Finset.Subset.refl _, (hP i).2⟩⟩⟩
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image Ext (fun A => ∑ i : Fin 3, (A i).card) hEne
  obtain ⟨hAf, hPA⟩ := (Finset.mem_filter.mp hAmem).2
  by_cases hall : ∀ u : Fin m, ∃ i, u ∈ A i
  · refine ⟨A, hAf, ?_, fun i => ⟨(hPA i).1, Finset.subset_univ _, le_trans (hPA i).2 (by omega)⟩⟩
    intro u hu
    obtain ⟨i, hi⟩ := hall u
    exact (hu i hi).elim
  · push Not at hall
    obtain ⟨u₀, hu₀⟩ := hall
    have hcard1 : ∀ i, (A i).card = 1 := by
      intro i
      have hle1 := (hPA i).2
      by_contra hne1
      have hempty : A i = ∅ := Finset.card_eq_zero.mp (by omega)
      let A' : Fin 3 → Finset (Fin m) := Function.update A i {u₀}
      have hA'feas : IsFeasible G A' := by
        constructor
        · intro a b hab
          by_cases ha : a = i
          · subst ha
            have hb : b ≠ a := hab.symm
            simp [A', hb, Finset.disjoint_singleton_left, hu₀ b]
          · by_cases hb : b = i
            · subst hb
              simp [A', ha, Finset.disjoint_singleton_right, hu₀ a]
            · simp [A', ha, hb, hAf.1 a b hab]
        · intro a x hx y hy hadj
          by_cases ha : a = i
          · subst ha
            simp only [A', Function.update_self, Finset.mem_singleton] at hx hy
            subst hx; subst hy
            exact G.loopless.irrefl _ hadj
          · simp only [A', Function.update_of_ne ha] at hx hy
            exact hAf.2 a x hx y hy hadj
      have hPA' : ∀ a, P a ⊆ A' a ∧ (A' a).card ≤ 1 := by
        intro a
        by_cases ha : a = i
        · subst ha
          have hPemp : P a = ∅ := Finset.subset_empty.mp (hempty ▸ (hPA a).1)
          simp [A', hPemp]
        · simp [A', ha, hPA a]
      have hle := hAmax A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'feas, hPA'⟩)
      have hlt : ∑ a : Fin 3, (A a).card < ∑ a : Fin 3, (A' a).card := by
        apply Finset.sum_lt_sum
        · intro a _
          by_cases ha : a = i
          · subst ha; simp [A', hempty]
          · simp [A', ha]
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          simp [A', hempty]
      omega
    have hunion_card : (A 0 ∪ A 1 ∪ A 2).card = 3 := by
      have hd01 : Disjoint (A 0) (A 1) := hAf.1 0 1 (by decide)
      have hd02 : Disjoint (A 0) (A 2) := hAf.1 0 2 (by decide)
      have hd12 : Disjoint (A 1) (A 2) := hAf.1 1 2 (by decide)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01, hcard1 0, hcard1 1, hcard1 2]
    have hu₀_not_U : u₀ ∉ A 0 ∪ A 1 ∪ A 2 := by
      simp [hu₀ 0, hu₀ 1, hu₀ 2]
    have hcov_all : ∀ x : Fin m, x = u₀ ∨ ∃ i, x ∈ A i := by
      intro x
      by_cases hxu : x = u₀
      · exact Or.inl hxu
      · right
        by_contra hno
        push Not at hno
        have hc5 : (insert x (insert u₀ (A 0 ∪ A 1 ∪ A 2))).card ≤ m := by
          simpa using Finset.card_le_univ (insert x (insert u₀ (A 0 ∪ A 1 ∪ A 2)))
        rw [Finset.card_insert_of_notMem (by simp [hxu, hno 0, hno 1, hno 2]),
          Finset.card_insert_of_notMem hu₀_not_U, hunion_card] at hc5
        omega
    by_cases hblocked : ∀ i, ∃ x ∈ A i, G.Adj u₀ x
    · refine ⟨A, hAf, ?_, fun i => ⟨(hPA i).1, Finset.subset_univ _, le_trans (hPA i).2 (by omega)⟩⟩
      intro u hu i
      rcases hcov_all u with rfl | ⟨j, hj⟩
      · exact hblocked i
      · exact (hu j hj).elim
    · push Not at hblocked
      obtain ⟨i₀, hi₀⟩ := hblocked
      let A' : Fin 3 → Finset (Fin m) := Function.update A i₀ (insert u₀ (A i₀))
      refine ⟨A', ?_, ?_, ?_⟩
      · constructor
        · intro a b hab
          by_cases ha : a = i₀
          · subst ha
            have hb : b ≠ a := hab.symm
            simp only [A', Function.update_self, Function.update_of_ne hb, Finset.disjoint_insert_left]
            exact ⟨hu₀ b, hAf.1 a b hab⟩
          · by_cases hb : b = i₀
            · subst hb
              simp only [A', Function.update_self, Function.update_of_ne ha, Finset.disjoint_insert_right]
              exact ⟨hu₀ a, hAf.1 a b hab⟩
            · simp only [A', Function.update_of_ne ha, Function.update_of_ne hb]
              exact hAf.1 a b hab
        · intro a x hx y hy hadj
          by_cases ha : a = i₀
          · subst ha
            simp only [A', Function.update_self, Finset.mem_insert] at hx hy
            rcases hx with rfl | hxA <;> rcases hy with rfl | hyA
            · exact G.loopless.irrefl _ hadj
            · exact hi₀ y hyA hadj
            · exact hi₀ x hxA hadj.symm
            · exact hAf.2 a x hxA y hyA hadj
          · simp only [A', Function.update_of_ne ha] at hx hy
            exact hAf.2 a x hx y hy hadj
      · intro u hu
        exfalso
        rcases hcov_all u with rfl | ⟨j, hj⟩
        · exact hu i₀ (by simp [A'])
        · by_cases hji : j = i₀
          · subst hji; exact hu j (by simp [A', hj])
          · exact hu j (by simp [A', hji, hj])
      · intro a
        by_cases ha : a = i₀
        · subst ha
          simp only [A', Function.update_self]
          refine ⟨(hPA a).1.trans (Finset.subset_insert _ _), Finset.subset_univ _, ?_⟩
          rw [Finset.card_insert_of_notMem (hu₀ a), hcard1 a]
        · simp only [A', Function.update_of_ne ha]
          exact ⟨(hPA a).1, Finset.subset_univ _, le_trans (hPA a).2 (by omega)⟩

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
  have hEne : Ext.Nonempty :=
    ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPfeas, fun _ => Finset.Subset.refl _⟩⟩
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
    have hle := hAmax A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'feas, hPA'⟩)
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

lemma dominating_triple_ef1 {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (x y z : Fin m) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdom : ∀ u, u ≠ x → u ≠ y → u ≠ z → G.Adj u x ∧ G.Adj u y ∧ G.Adj u z) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun i g => (w i g : ℝ)) A := by
  let A : Fin 3 → Finset (Fin m) := ![{x}, {y}, {z}]
  refine ⟨A, ?_, ?_, ?_⟩
  · constructor
    · intro i j hij
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
      | 0, 1 => simp [A, hxy]
      | 0, 2 => simp [A, hxz]
      | 1, 0 => simp [A, hxy.symm]
      | 1, 2 => simp [A, hyz]
      | 2, 0 => simp [A, hxz.symm]
      | 2, 1 => simp [A, hyz.symm]
    · intro i u hu v hv hadj
      match i with
      | 0 =>
        have hu' : u = x := by simpa [A] using hu
        have hv' : v = x := by simpa [A] using hv
        subst hu'; subst hv'; exact G.loopless.irrefl _ hadj
      | 1 =>
        have hu' : u = y := by simpa [A] using hu
        have hv' : v = y := by simpa [A] using hv
        subst hu'; subst hv'; exact G.loopless.irrefl _ hadj
      | 2 =>
        have hu' : u = z := by simpa [A] using hu
        have hv' : v = z := by simpa [A] using hv
        subst hu'; subst hv'; exact G.loopless.irrefl _ hadj
  · intro u hu i
    have hux : u ≠ x := fun h => hu 0 (by simp [A, h])
    have huy : u ≠ y := fun h => hu 1 (by simp [A, h])
    have huz : u ≠ z := fun h => hu 2 (by simp [A, h])
    obtain ⟨hx, hy, hz⟩ := hdom u hux huy huz
    match i with
    | 0 => exact ⟨x, by simp [A], hx⟩
    | 1 => exact ⟨y, by simp [A], hy⟩
    | 2 => exact ⟨z, by simp [A], hz⟩
  · rw [ef1_het_iff_nat]
    intro i j
    right
    match j with
    | 0 => exact ⟨x, by simp [A], by simp [A]⟩
    | 1 => exact ⟨y, by simp [A], by simp [A]⟩
    | 2 => exact ⟨z, by simp [A], by simp [A]⟩

lemma round_robin_three {m : ℕ} (w : Fin 3 → Fin m → ℕ) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      ∃ A : Fin 3 → Finset (Fin m),
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i, A i ⊆ S) ∧
        (∀ g ∈ S, ∃ i, g ∈ A i) ∧
        (3 ≤ S.card → ∀ i, (A i).Nonempty) ∧
        (∀ i j : Fin 3, i ≤ j → ∑ h ∈ A j, w i h ≤ ∑ h ∈ A i, w i h) ∧
        (∀ i j : Fin 3, j < i → A j = ∅ ∨ ∃ g ∈ A j, ∑ h ∈ (A j).erase g, w i h ≤ ∑ h ∈ A i, w i h) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hScard
    by_cases hk0 : k = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe
      refine ⟨fun _ => ∅, by simp, by simp, by simp, fun h => by simp at h, by simp, fun _ _ _ => Or.inl rfl⟩
    · have hS0ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g0, hg0S, hg0max⟩ := Finset.exists_max_image S (w 0) hS0ne
      let S1 := S.erase g0
      have hS1card : S1.card = k - 1 := by
        have := Finset.card_erase_of_mem hg0S; dsimp only [S1]; omega
      by_cases hk1 : k = 1
      · have hS1e : S1 = ∅ := Finset.card_eq_zero.mp (by omega)
        let A : Fin 3 → Finset (Fin m) := ![{g0}, ∅, ∅]
        refine ⟨A, ?_, ?_, ?_, fun h => by omega, ?_, ?_⟩
        · intro i j hij
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
          | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => simp [A]
        · intro i
          match i with
          | 0 => simp [A, hg0S]
          | 1 => simp [A]
          | 2 => simp [A]
        · intro g hg
          by_cases hgg0 : g = g0
          · exact ⟨0, by simp [A, hgg0]⟩
          · have : g ∈ S1 := Finset.mem_erase.mpr ⟨hgg0, hg⟩
            simp [hS1e] at this
        · intro i j hij
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 => exact le_rfl
          | 0, 1 | 0, 2 | 1, 2 => simp [A]
          | 1, 0 | 2, 0 | 2, 1 => exact absurd hij (by decide)
        · intro i j hji
          match i, j with
          | 1, 0 | 2, 0 => exact Or.inr ⟨g0, by simp [A], by simp [A]⟩
          | 2, 1 => exact Or.inl (by simp [A])
          | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 2 => exact absurd hji (by decide)
      · have hS1ne : S1.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨g1, hg1S1, hg1max⟩ := Finset.exists_max_image S1 (w 1) hS1ne
        have hg1ne0 : g1 ≠ g0 := (Finset.mem_erase.mp hg1S1).1
        have hg1S : g1 ∈ S := (Finset.mem_erase.mp hg1S1).2
        let S2 := S1.erase g1
        have hS2card : S2.card = k - 2 := by
          have := Finset.card_erase_of_mem hg1S1; dsimp only [S2]; omega
        by_cases hk2 : k = 2
        · have hS2e : S2 = ∅ := Finset.card_eq_zero.mp (by omega)
          let A : Fin 3 → Finset (Fin m) := ![{g0}, {g1}, ∅]
          refine ⟨A, ?_, ?_, ?_, fun h => by omega, ?_, ?_⟩
          · intro i j hij
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
            | 0, 1 => simp [A, hg1ne0.symm]
            | 1, 0 => simp [A, hg1ne0]
            | 0, 2 | 1, 2 | 2, 0 | 2, 1 => simp [A]
          · intro i
            match i with
            | 0 => simp [A, hg0S]
            | 1 => simp [A, hg1S]
            | 2 => simp [A]
          · intro g hg
            by_cases hgg0 : g = g0
            · exact ⟨0, by simp [A, hgg0]⟩
            · by_cases hgg1 : g = g1
              · exact ⟨1, by simp [A, hgg1]⟩
              · have : g ∈ S2 := Finset.mem_erase.mpr ⟨hgg1, Finset.mem_erase.mpr ⟨hgg0, hg⟩⟩
                simp [hS2e] at this
          · intro i j hij
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 => exact le_rfl
            | 0, 1 => simpa [A] using hg0max g1 hg1S
            | 0, 2 | 1, 2 => simp [A]
            | 1, 0 | 2, 0 | 2, 1 => exact absurd hij (by decide)
          · intro i j hji
            match i, j with
            | 1, 0 | 2, 0 => exact Or.inr ⟨g0, by simp [A], by simp [A]⟩
            | 2, 1 => exact Or.inr ⟨g1, by simp [A], by simp [A]⟩
            | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 2 => exact absurd hji (by decide)
        · have hS2ne : S2.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨g2, hg2S2, hg2max⟩ := Finset.exists_max_image S2 (w 2) hS2ne
          have hg2ne1 : g2 ≠ g1 := (Finset.mem_erase.mp hg2S2).1
          have hg2S1 : g2 ∈ S1 := (Finset.mem_erase.mp hg2S2).2
          have hg2ne0 : g2 ≠ g0 := (Finset.mem_erase.mp hg2S1).1
          have hg2S : g2 ∈ S := (Finset.mem_erase.mp hg2S1).2
          let S3 := S2.erase g2
          have hS3card : S3.card = k - 3 := by
            have := Finset.card_erase_of_mem hg2S2; dsimp only [S3]; omega
          obtain ⟨B, hBdisj, hBsub, hBcov, _, hBle, hBgt⟩ := ih (k - 3) (by omega) S3 hS3card
          let pick : Fin 3 → Fin m := ![g0, g1, g2]
          have hpick_notB : ∀ i j, pick i ∉ B j := by
            intro i j
            match i with
            | 0 => exact fun hmem => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub j hmem)).2).2).1 rfl
            | 1 => exact fun hmem => (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub j hmem)).2).1 rfl
            | 2 => exact fun hmem => (Finset.mem_erase.mp (hBsub j hmem)).1 rfl
          have hpick_inj : Function.Injective pick := by
            intro i j hij
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 => rfl
            | 0, 1 => exact absurd hij.symm hg1ne0
            | 1, 0 => exact absurd hij hg1ne0
            | 0, 2 => exact absurd hij.symm hg2ne0
            | 2, 0 => exact absurd hij hg2ne0
            | 1, 2 => exact absurd hij.symm hg2ne1
            | 2, 1 => exact absurd hij hg2ne1
          have hpick_sub : ∀ i, pick i ∈ S := by
            intro i
            match i with
            | 0 => exact hg0S
            | 1 => exact hg1S
            | 2 => exact hg2S
          have hpick_ge_later : ∀ i j : Fin 3, i ≤ j → w i (pick j) ≤ w i (pick i) := by
            intro i j hij
            match i, j with
            | 0, 0 | 1, 1 | 2, 2 => exact le_rfl
            | 0, 1 => exact hg0max g1 hg1S
            | 0, 2 => exact hg0max g2 hg2S
            | 1, 2 => exact hg1max g2 hg2S1
            | 1, 0 | 2, 0 | 2, 1 => exact absurd hij (by decide)
          have hpick_ge_S3 : ∀ (i : Fin 3) (x : Fin m), x ∈ S3 → w i x ≤ w i (pick i) := by
            intro i x hx
            have hx2 : x ∈ S2 := (Finset.mem_erase.mp hx).2
            have hx1 : x ∈ S1 := (Finset.mem_erase.mp hx2).2
            have hx0 : x ∈ S := (Finset.mem_erase.mp hx1).2
            match i with
            | 0 => exact hg0max x hx0
            | 1 => exact hg1max x hx1
            | 2 => exact hg2max x hx2
          let A : Fin 3 → Finset (Fin m) := fun i => insert (pick i) (B i)
          refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            dsimp only [A]
            rw [Finset.disjoint_insert_left]
            refine ⟨by simp [hpick_inj.ne hij, hpick_notB i j], ?_⟩
            rw [Finset.disjoint_insert_right]
            exact ⟨hpick_notB j i, hBdisj i j hij⟩
          · intro i x hx
            rcases Finset.mem_insert.mp hx with rfl | hxB
            · exact hpick_sub i
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (hBsub i hxB)).2).2).2
          · intro g hg
            by_cases h0 : g = g0
            · exact ⟨0, by simp [A, pick, h0]⟩
            · by_cases h1 : g = g1
              · exact ⟨1, by simp [A, pick, h1]⟩
              · by_cases h2 : g = g2
                · exact ⟨2, by simp [A, pick, h2]⟩
                · have hg3 : g ∈ S3 :=
                    Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hg⟩⟩⟩
                  obtain ⟨i, hi⟩ := hBcov g hg3
                  exact ⟨i, Finset.mem_insert_of_mem hi⟩
          · intro _ i
            exact ⟨pick i, Finset.mem_insert_self _ _⟩
          · intro i j hij
            simp only [A, Finset.sum_insert (hpick_notB j j), Finset.sum_insert (hpick_notB i i)]
            exact Nat.add_le_add (hpick_ge_later i j hij) (hBle i j hij)
          · intro i j hji
            right
            refine ⟨pick j, Finset.mem_insert_self _ _, ?_⟩
            simp only [A, Finset.erase_insert (hpick_notB j j), Finset.sum_insert (hpick_notB i i)]
            rcases hBgt i j hji with hBe | ⟨g', hg', hgle⟩
            · simp [hBe]
            · have hadd := Finset.add_sum_erase (B j) (w i) hg'
              have hg'le : w i g' ≤ w i (pick i) := hpick_ge_S3 i g' (hBsub j hg')
              omega

lemma complete_indep_het_ef1 {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (I : Finset (Fin m)) (hIcard : 3 ≤ I.card)
    (hIindep : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hIdom : ∀ u ∉ I, ∀ v ∈ I, G.Adj u v) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun i g => (w i g : ℝ)) A := by
  obtain ⟨A, hdisj, hsub, hcov, hne, hle, hgt⟩ := round_robin_three w I.card I rfl
  refine ⟨A, ⟨hdisj, fun i u hu v hv => hIindep u (hsub i hu) v (hsub i hv)⟩, ?_, ?_⟩
  · intro u hu i
    have huNotI : u ∉ I := by
      intro huI
      obtain ⟨j, hj⟩ := hcov u huI
      exact hu j hj
    obtain ⟨v, hv⟩ := hne hIcard i
    exact ⟨v, hv, hIdom u huNotI v (hsub i hv)⟩
  · rw [ef1_het_iff_nat]
    intro i j
    rcases lt_or_ge j i with hji | hij
    · exact hgt i j hji
    · rcases (A j).eq_empty_or_nonempty with hje | ⟨g, hg⟩
      · exact Or.inl hje
      · exact Or.inr ⟨g, hg, (Finset.sum_le_sum_of_subset (Finset.erase_subset g (A j))).trans (hle i j hij)⟩

lemma fin3_cover (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) :
    i = a ∨ i = b ∨ i = c := by
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h : i.val = a.val ∨ i.val = b.val ∨ i.val = c.val := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

lemma fin3_dag_order (E : Fin 3 → Fin 3 → Prop)
    (h2 : ∀ i j, E i j → ¬ E j i)
    (h3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → E i j → E j k → ¬ E k i) :
    ∃ p0 p1 p2 : Fin 3, p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
      ¬ E p1 p0 ∧ ¬ E p2 p0 ∧ ¬ E p2 p1 := by
  by_cases h10 : E 1 0
  · by_cases h21 : E 2 1
    · have h02 : ¬ E 0 2 := h3 2 1 0 (by decide) (by decide) (by decide) h21 h10
      have h12 : ¬ E 1 2 := h2 2 1 h21
      by_cases h01 : E 0 1
      · exact ⟨2, 0, 1, by decide, by decide, by decide, h02, h12, h2 0 1 h01⟩
      · exact ⟨2, 1, 0, by decide, by decide, by decide, h12, h02, h01⟩
    · have h01 : ¬ E 0 1 := h2 1 0 h10
      by_cases h02 : E 0 2
      · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h21, h2 0 2 h02⟩
      · exact ⟨1, 2, 0, by decide, by decide, by decide, h21, h01, h02⟩
  · by_cases h20 : E 2 0
    · by_cases h12 : E 1 2
      · have h01 : ¬ E 0 1 := h3 1 2 0 (by decide) (by decide) (by decide) h12 h20
        have h21 : ¬ E 2 1 := h2 1 2 h12
        by_cases h02 : E 0 2
        · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h21, h2 0 2 h02⟩
        · exact ⟨1, 2, 0, by decide, by decide, by decide, h21, h01, h02⟩
      · have h02 : ¬ E 0 2 := h2 2 0 h20
        by_cases h01 : E 0 1
        · exact ⟨2, 0, 1, by decide, by decide, by decide, h02, h12, h2 0 1 h01⟩
        · exact ⟨2, 1, 0, by decide, by decide, by decide, h12, h02, h01⟩
    · by_cases h21 : E 2 1
      · exact ⟨0, 2, 1, by decide, by decide, by decide, h20, h10, h2 2 1 h21⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, h10, h20, h21⟩

lemma envy_cycle_elim_three {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (A : Fin 3 → Finset (Fin m)) (hAf : IsFeasible G A)
    (hAe : IsEF1 (fun i g => (w i g : ℝ)) A) :
    ∃ (p : Equiv.Perm (Fin 3)) (p0 p1 p2 : Fin 3),
      p0 ≠ p1 ∧ p0 ≠ p2 ∧ p1 ≠ p2 ∧
      IsFeasible G (fun i => A (p i)) ∧
      IsEF1 (fun i g => (w i g : ℝ)) (fun i => A (p i)) ∧
      (∀ i, ∑ h ∈ A (p p0), w i h ≤ ∑ h ∈ A (p i), w i h) ∧
      ∑ h ∈ A (p p1), w p2 h ≤ ∑ h ∈ A (p p2), w p2 h := by
  classical
  let Good : Finset (Equiv.Perm (Fin 3)) :=
    Finset.univ.filter (fun p => IsEF1 (fun i g => (w i g : ℝ)) (fun i => A (p i)))
  have hGne : Good.Nonempty := ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAe⟩⟩
  obtain ⟨p, hpmem, hpmax⟩ :=
    Finset.exists_max_image Good (fun p => ∑ i : Fin 3, ∑ h ∈ A (p i), w i h) hGne
  have hpEF1 : IsEF1 (fun i g => (w i g : ℝ)) (fun i => A (p i)) := (Finset.mem_filter.mp hpmem).2
  have hpEF1N := (ef1_het_iff_nat w (fun i => A (p i))).mp hpEF1
  let B : Fin 3 → Finset (Fin m) := fun i => A (p i)
  have hgood_of_ge : ∀ q : Equiv.Perm (Fin 3),
      (∀ i, ∑ h ∈ B i, w i h ≤ ∑ h ∈ B (q i), w i h) → q.trans p ∈ Good := by
    intro q hge
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ef1_het_iff_nat w _).mpr ?_⟩
    intro i j
    rcases hpEF1N i (q j) with he | ⟨g, hg, hle⟩
    · exact Or.inl he
    · exact Or.inr ⟨g, hg, hle.trans (hge i)⟩
  let E (i j : Fin 3) : Prop := ∑ h ∈ B i, w i h < ∑ h ∈ B j, w i h
  have hno2 : ∀ i j, E i j → ¬ E j i := by
    intro i j hij hji
    let q : Equiv.Perm (Fin 3) := Equiv.swap i j
    have hge : ∀ r, ∑ h ∈ B r, w r h ≤ ∑ h ∈ B (q r), w r h := by
      intro r
      by_cases hri : r = i
      · subst hri; simp only [q, Equiv.swap_apply_left]; exact hij.le
      · by_cases hrj : r = j
        · subst hrj; simp only [q, Equiv.swap_apply_right]; exact hji.le
        · simp only [q, Equiv.swap_apply_of_ne_of_ne hri hrj]; exact le_rfl
    have hle := hpmax (q.trans p) (hgood_of_ge q hge)
    have hlt : ∑ r : Fin 3, ∑ h ∈ B r, w r h < ∑ r : Fin 3, ∑ h ∈ B (q r), w r h :=
      Finset.sum_lt_sum (fun r _ => hge r) ⟨i, Finset.mem_univ _, by simp only [q, Equiv.swap_apply_left]; exact hij⟩
    exact not_le_of_gt hlt hle
  have hno3 : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → E i j → E j k → ¬ E k i := by
    intro i j k hij hjk hik hEij hEjk hEki
    let q : Equiv.Perm (Fin 3) := (Equiv.swap j k).trans (Equiv.swap i j)
    have hqi : q i = j := by
      simp only [q, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]
    have hqj : q j = k := by
      simp only [q, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    have hqk : q k = i := by
      simp only [q, Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
    have hcov : ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := fin3_cover i j k hij hik hjk
    have hge : ∀ r, ∑ h ∈ B r, w r h ≤ ∑ h ∈ B (q r), w r h := by
      intro r
      rcases hcov r with rfl | rfl | rfl
      · rw [hqi]; exact hEij.le
      · rw [hqj]; exact hEjk.le
      · rw [hqk]; exact hEki.le
    have hle := hpmax (q.trans p) (hgood_of_ge q hge)
    have hlt : ∑ r : Fin 3, ∑ h ∈ B r, w r h < ∑ r : Fin 3, ∑ h ∈ B (q r), w r h :=
      Finset.sum_lt_sum (fun r _ => hge r) ⟨i, Finset.mem_univ _, by rw [hqi]; exact hEij⟩
    exact not_le_of_gt hlt hle
  obtain ⟨p0, p1, p2, h01, h02, h12, h10, h20, h21⟩ := fin3_dag_order E hno2 hno3
  have hcov : ∀ i : Fin 3, i = p0 ∨ i = p1 ∨ i = p2 := fin3_cover p0 p1 p2 h01 h02 h12
  refine ⟨p, p0, p1, p2, h01, h02, h12,
    ⟨fun i j hij => hAf.1 _ _ (p.injective.ne hij), fun i => hAf.2 (p i)⟩, hpEF1, ?_, ?_⟩
  · intro i
    rcases hcov i with rfl | rfl | rfl
    · exact le_rfl
    · exact le_of_not_gt h10
    · exact le_of_not_gt h20
  · exact le_of_not_gt h21

lemma deg_le_one_het_ef1 {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (hdeg1 : ∀ v a b : Fin m, G.Adj v a → G.Adj v b → a = b) :
    ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun i g => (w i g : ℝ)) A := by
  classical
  have hsub : ∀ (k : ℕ) (S : Finset (Fin m)), S.card = k →
      (∀ u ∈ S, ∀ v : Fin m, G.Adj u v → v ∈ S) →
      ∃ A : Fin 3 → Finset (Fin m),
        (∀ i, A i ⊆ S) ∧ (∀ u ∈ S, ∃ i, u ∈ A i) ∧
        IsFeasible G A ∧ IsEF1 (fun i g => (w i g : ℝ)) A := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hScard hSclosed
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, haS⟩
      · refine ⟨fun _ => ∅, by simp, by simp, ⟨by simp, by simp⟩, fun _ _ => Or.inl rfl⟩
      by_cases hadj_ex : ∃ b : Fin m, G.Adj a b
      · obtain ⟨b, hab⟩ := hadj_ex
        have hbS : b ∈ S := hSclosed a haS b hab
        have hab_ne : a ≠ b := fun h => G.loopless.irrefl a (h ▸ hab)
        let S' : Finset (Fin m) := (S.erase a).erase b
        have hS'closed : ∀ u ∈ S', ∀ v : Fin m, G.Adj u v → v ∈ S' := by
          intro u hu v huv
          have hub : u ≠ b := (Finset.mem_erase.mp hu).1
          have hua : u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
          have huS : u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
          have hvS : v ∈ S := hSclosed u huS v huv
          have hvb : v ≠ b := fun h => hua (hdeg1 b u a (h ▸ huv.symm) hab.symm)
          have hva : v ≠ a := fun h => hub (hdeg1 a u b (h ▸ huv.symm) hab)
          exact Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hvS⟩⟩
        have hb_in_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab_ne.symm, hbS⟩
        have hS'card : S'.card = k - 2 := by
          have h1 := Finset.card_erase_of_mem haS
          have h2 := Finset.card_erase_of_mem hb_in_er
          dsimp only [S']; omega
        have hk2 : 2 ≤ k := by
          have h1 : 1 ≤ (S.erase a).card := Finset.one_le_card.mpr ⟨b, hb_in_er⟩
          have h2 := Finset.card_erase_of_mem haS
          omega
        obtain ⟨A0, hA0sub, hA0cov, hA0f, hA0e⟩ := ih (k - 2) (by omega) S' hS'card hS'closed
        obtain ⟨p, p0, p1, p2, h01, h02, h12, hBf, hBe, hsrc0, hno21⟩ :=
          envy_cycle_elim_three G w A0 hA0f hA0e
        let B : Fin 3 → Finset (Fin m) := fun i => A0 (p i)
        have hBsub : ∀ i, B i ⊆ S' := fun i => hA0sub (p i)
        have hBeN := (ef1_het_iff_nat w B).mp hBe
        let x : Fin m := if w p0 b ≤ w p0 a then a else b
        let y : Fin m := if w p0 b ≤ w p0 a then b else a
        have hxy_ne : x ≠ y := by
          dsimp only [x, y]; split_ifs <;> [exact hab_ne; exact hab_ne.symm]
        have hxy_pref : w p0 y ≤ w p0 x := by
          dsimp only [x, y]; split_ifs with h <;> omega
        have hxS : x ∈ S := by dsimp only [x]; split_ifs <;> assumption
        have hyS : y ∈ S := by dsimp only [y]; split_ifs <;> assumption
        have hx_notS' : x ∉ S' := by
          dsimp only [x, S']; split_ifs
          · intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
          · intro h; exact (Finset.mem_erase.mp h).1 rfl
        have hy_notS' : y ∉ S' := by
          dsimp only [y, S']; split_ifs
          · intro h; exact (Finset.mem_erase.mp h).1 rfl
          · intro h; exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
        have hx_nadj : ∀ u ∈ S', ¬ G.Adj x u := fun u hu hadj => hx_notS' (hS'closed u hu x hadj.symm)
        have hy_nadj : ∀ u ∈ S', ¬ G.Adj y u := fun u hu hadj => hy_notS' (hS'closed u hu y hadj.symm)
        have hx_notB : ∀ i, x ∉ B i := fun i hi => hx_notS' (hBsub i hi)
        have hy_notB : ∀ i, y ∉ B i := fun i hi => hy_notS' (hBsub i hi)
        let C : Fin 3 → Finset (Fin m) := fun i =>
          if i = p0 then insert x (B i)
          else if i = p1 then insert y (B i)
          else B i
        have hcov3 : ∀ i : Fin 3, i = p0 ∨ i = p1 ∨ i = p2 := fin3_cover p0 p1 p2 h01 h02 h12
        refine ⟨C, ?_, ?_, ?_, ?_⟩
        · intro i z hz
          have hsubS : S' ⊆ S := (Finset.erase_subset b _).trans (Finset.erase_subset a S)
          dsimp only [C] at hz
          split_ifs at hz
          · rcases Finset.mem_insert.mp hz with rfl | hzB
            · exact hxS
            · exact hsubS (hBsub i hzB)
          · rcases Finset.mem_insert.mp hz with rfl | hzB
            · exact hyS
            · exact hsubS (hBsub i hzB)
          · exact hsubS (hBsub i hz)
        · intro u hu
          by_cases hux : u = x
          · exact ⟨p0, by simp [C, hux]⟩
          · by_cases huy : u = y
            · exact ⟨p1, by simp [C, h01.symm, huy]⟩
            · have hua : u ≠ a := by dsimp only [x, y] at hux huy; split_ifs at hux huy <;> assumption
              have hub : u ≠ b := by dsimp only [x, y] at hux huy; split_ifs at hux huy <;> assumption
              obtain ⟨j, hj⟩ := hA0cov u (Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, hu⟩⟩)
              refine ⟨p.symm j, ?_⟩
              have hmemB : u ∈ B (p.symm j) := by simp [B, hj]
              dsimp only [C]; split_ifs <;> simp [hmemB]
        · constructor
          · intro i j hij
            rw [Finset.disjoint_left]
            intro z hzi hzj
            dsimp only [C] at hzi hzj
            split_ifs at hzi hzj
            · exact hij (by subst_vars; rfl)
            · rcases Finset.mem_insert.mp hzi with rfl | hzi' <;>
                rcases Finset.mem_insert.mp hzj with hzy | hzj'
              · exact hxy_ne hzy
              · exact hx_notB j hzj'
              · exact hy_notB i (hzy ▸ hzi')
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi' hzj'
            · rcases Finset.mem_insert.mp hzi with rfl | hzi'
              · exact hx_notB j hzj
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi' hzj
            · rcases Finset.mem_insert.mp hzi with rfl | hzi' <;>
                rcases Finset.mem_insert.mp hzj with hzx | hzj'
              · exact hxy_ne hzx.symm
              · exact hy_notB j hzj'
              · exact hx_notB i (hzx ▸ hzi')
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi' hzj'
            · exact hij (by subst_vars; rfl)
            · rcases Finset.mem_insert.mp hzi with rfl | hzi'
              · exact hy_notB j hzj
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi' hzj
            · rcases Finset.mem_insert.mp hzj with rfl | hzj'
              · exact hx_notB i hzi
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi hzj'
            · rcases Finset.mem_insert.mp hzj with rfl | hzj'
              · exact hy_notB i hzi
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi hzj'
            · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi hzj
          · intro i u hu v hv hadj
            dsimp only [C] at hu hv
            split_ifs at hu hv
            · rcases Finset.mem_insert.mp hu with rfl | huB <;>
                rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact G.loopless.irrefl _ hadj
              · exact hx_nadj v (hBsub i hvB) hadj
              · exact hx_nadj u (hBsub i huB) hadj.symm
              · exact hBf.2 i u huB v hvB hadj
            · rcases Finset.mem_insert.mp hu with rfl | huB <;>
                rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact G.loopless.irrefl _ hadj
              · exact hy_nadj v (hBsub i hvB) hadj
              · exact hy_nadj u (hBsub i huB) hadj.symm
              · exact hBf.2 i u huB v hvB hadj
            · exact hBf.2 i u hu v hv hadj
        · rw [ef1_het_iff_nat]
          have hBsubC : ∀ i, B i ⊆ C i := by
            intro i; dsimp only [C]; split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.subset_insert _ _; exact Finset.Subset.refl _]
          have hCp0 : C p0 = insert x (B p0) := by simp [C]
          have hCp1 : C p1 = insert y (B p1) := by simp [C, h01.symm]
          have hCp2 : C p2 = B p2 := by simp [C, h02.symm, h12.symm]
          intro i j
          rcases hcov3 j with hj | hj | hj
          · rw [hj, hCp0]
            right
            refine ⟨x, Finset.mem_insert_self _ _, ?_⟩
            rw [Finset.erase_insert (hx_notB p0)]
            exact (hsrc0 i).trans (Finset.sum_le_sum_of_subset (hBsubC i))
          · rw [hj, hCp1]
            rcases hcov3 i with hi | hi | hi
            · rw [hi, hCp0]
              rcases hBeN p0 p1 with hB1e | ⟨g, hg, hgle⟩
              · right
                refine ⟨y, Finset.mem_insert_self _ _, ?_⟩
                simp [hB1e]
              · right
                have hgy : g ≠ y := fun h => hy_notB p1 (h ▸ hg)
                refine ⟨g, Finset.mem_insert_of_mem hg, ?_⟩
                have her : (insert y (B p1)).erase g = insert y ((B p1).erase g) := by
                  ext z
                  by_cases hzy : z = y
                  · subst hzy; simp [hgy.symm]
                  · simp [hzy]
                have hynot_er : y ∉ (B p1).erase g := fun h => hy_notB p1 (Finset.mem_erase.mp h).2
                rw [her, Finset.sum_insert hynot_er, Finset.sum_insert (hx_notB p0)]
                exact Nat.add_le_add hxy_pref hgle
            · rw [hi, hCp1]
              right
              refine ⟨y, Finset.mem_insert_self _ _, ?_⟩
              rw [Finset.erase_insert (hy_notB p1)]
              exact Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
            · rw [hi, hCp2]
              right
              refine ⟨y, Finset.mem_insert_self _ _, ?_⟩
              rw [Finset.erase_insert (hy_notB p1)]
              exact hno21
          · rw [hj, hCp2]
            rcases hBeN i p2 with hB2e | ⟨g, hg, hgle⟩
            · exact Or.inl hB2e
            · right
              exact ⟨g, hg, hgle.trans (Finset.sum_le_sum_of_subset (hBsubC i))⟩
      · push Not at hadj_ex
        let S' : Finset (Fin m) := S.erase a
        have hS'closed : ∀ u ∈ S', ∀ v : Fin m, G.Adj u v → v ∈ S' := by
          intro u hu v huv
          have hva : v ≠ a := fun h => hadj_ex u (h ▸ huv.symm)
          exact Finset.mem_erase.mpr ⟨hva, hSclosed u (Finset.mem_erase.mp hu).2 v huv⟩
        have hS'card : S'.card = k - 1 := by
          have := Finset.card_erase_of_mem haS; dsimp only [S']; omega
        have hkpos : 0 < k := hScard ▸ Finset.card_pos.mpr ⟨a, haS⟩
        obtain ⟨A0, hA0sub, hA0cov, hA0f, hA0e⟩ := ih (k - 1) (by omega) S' hS'card hS'closed
        obtain ⟨p, p0, _, _, _, _, _, hBf, hBe, hsrc0, _⟩ :=
          envy_cycle_elim_three G w A0 hA0f hA0e
        let B : Fin 3 → Finset (Fin m) := fun i => A0 (p i)
        have ha_notB : ∀ i, a ∉ B i := fun i hi => (Finset.mem_erase.mp (hA0sub (p i) hi)).1 rfl
        let C : Fin 3 → Finset (Fin m) := fun i => if i = p0 then insert a (B i) else B i
        have hBsubC : ∀ i, B i ⊆ C i := fun i => by
          dsimp only [C]; split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.Subset.refl _]
        refine ⟨C, ?_, ?_, ?_, ?_⟩
        · intro i z hz
          dsimp only [C] at hz
          split_ifs at hz
          · rcases Finset.mem_insert.mp hz with rfl | hzB
            · exact haS
            · exact (Finset.mem_erase.mp (hA0sub (p i) hzB)).2
          · exact (Finset.mem_erase.mp (hA0sub (p i) hz)).2
        · intro u hu
          by_cases hua : u = a
          · exact ⟨p0, by simp [C, hua]⟩
          · obtain ⟨j, hj⟩ := hA0cov u (Finset.mem_erase.mpr ⟨hua, hu⟩)
            exact ⟨p.symm j, hBsubC (p.symm j) (by simp [B, hj])⟩
        · constructor
          · intro i j hij
            rw [Finset.disjoint_left]
            intro z hzi hzj
            dsimp only [C] at hzi hzj
            split_ifs at hzi hzj
            · exact hij (by subst_vars; rfl)
            · rcases Finset.mem_insert.mp hzi with rfl | hzi'
              · exact ha_notB j hzj
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi' hzj
            · rcases Finset.mem_insert.mp hzj with rfl | hzj'
              · exact ha_notB i hzi
              · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi hzj'
            · exact Finset.disjoint_left.mp (hBf.1 i j hij) hzi hzj
          · intro i u hu v hv hadj
            dsimp only [C] at hu hv
            split_ifs at hu hv
            · rcases Finset.mem_insert.mp hu with rfl | huB <;>
                rcases Finset.mem_insert.mp hv with rfl | hvB
              · exact G.loopless.irrefl _ hadj
              · exact hadj_ex v hadj
              · exact hadj_ex u hadj.symm
              · exact hBf.2 i u huB v hvB hadj
            · exact hBf.2 i u hu v hv hadj
        · rw [ef1_het_iff_nat]
          have hBeN := (ef1_het_iff_nat w B).mp hBe
          intro i j
          by_cases hj : j = p0
          · subst hj
            right
            refine ⟨a, by simp [C], ?_⟩
            simp only [C, if_pos rfl, Finset.erase_insert (ha_notB j)]
            exact (hsrc0 i).trans (Finset.sum_le_sum_of_subset (hBsubC i))
          · rcases hBeN i j with hje | ⟨g, hg, hgle⟩
            · exact Or.inl (by simp [C, hj, hje])
            · exact Or.inr ⟨g, by simp [C, hj, hg], by
                simp only [C, if_neg hj]
                exact hgle.trans (Finset.sum_le_sum_of_subset (hBsubC i))⟩
  obtain ⟨A, _, hcov, hAf, hAe⟩ := hsub m Finset.univ (by simp) (fun _ _ v _ => Finset.mem_univ v)
  refine ⟨A, hAf, ?_, hAe⟩
  intro u hu
  obtain ⟨i, hi⟩ := hcov u (Finset.mem_univ u)
  exact (hu i hi).elim

lemma non_proportional_of_rigid {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin m))
    (w : Fin 3 → Fin m → ℕ) (hw : ∀ i g, 0 < w i g)
    (hbal : ∀ i, ∃ A : Fin 3 → Finset (Fin m), IsFeasible G A ∧ IsMaximal G A ∧
      IsEF1 (fun _ g => (w i g : ℝ)) A)
    (hrigid : ∀ (i : Fin 3) (A : Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
      IsEF1 (fun _ g => (w i g : ℝ)) A →
      ∃ r : Fin 3, ∀ j : Fin 3, j ≠ i → ∀ s : Fin 3, s ≠ r →
        A r ≠ ∅ ∧ ∀ g ∈ A r,
          (∑ h ∈ A s, (w j h : ℝ)) < ∑ h ∈ (A r).erase g, (w j h : ℝ)) :
    ∀ i j : Fin 3, i ≠ j → ∃ g h : Fin m, w i g * w j h ≠ w i h * w j g := by
  intro i j hij
  by_contra hprop
  push Not at hprop
  let g₀ : Fin m := ⟨0, hm⟩
  have ha : 0 < w i g₀ := hw i g₀
  obtain ⟨A, hAf, hAm, hAe⟩ := hbal i
  obtain ⟨r, hr⟩ := hrigid i A hAf hAm hAe
  obtain ⟨s, hsr⟩ : ∃ s : Fin 3, s ≠ r := by
    match r with
    | 0 => exact ⟨1, by decide⟩
    | 1 => exact ⟨0, by decide⟩
    | 2 => exact ⟨0, by decide⟩
  obtain ⟨hArne, hstrict⟩ := hr j hij.symm s hsr
  rcases hAe s r with hAre | ⟨g, hg, hle⟩
  · exact hArne hAre
  · have hleN : ∑ h ∈ (A r).erase g, w i h ≤ ∑ h ∈ A s, w i h := by dsimp only at hle; exact_mod_cast hle
    have hltN : ∑ h ∈ A s, w j h < ∑ h ∈ (A r).erase g, w j h := by exact_mod_cast hstrict g hg
    have hmul_le : w j g₀ * ∑ h ∈ (A r).erase g, w i h ≤ w j g₀ * ∑ h ∈ A s, w i h :=
      Nat.mul_le_mul_left _ hleN
    have hmul_eq : ∀ S : Finset (Fin m), w j g₀ * ∑ h ∈ S, w i h = w i g₀ * ∑ h ∈ S, w j h := by
      intro S
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Nat.mul_comm, ← hprop g₀ h]
    rw [hmul_eq, hmul_eq] at hmul_le
    have hle_j : ∑ h ∈ (A r).erase g, w j h ≤ ∑ h ∈ A s, w j h :=
      Nat.le_of_mul_le_mul_left hmul_le ha
    omega

lemma rigid_strengthen {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin 3 → Fin m → ℕ)
    (hw : ∀ i g, 0 < w i g)
    (hrigid : ∀ (i : Fin 3) (A : Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
      IsEF1 (fun _ g => (w i g : ℝ)) A →
      ∃ r : Fin 3, ∀ j : Fin 3, j ≠ i → ∀ s : Fin 3, s ≠ r →
        A r ≠ ∅ ∧ ∀ g ∈ A r,
          (∑ h ∈ A s, (w j h : ℝ)) < ∑ h ∈ (A r).erase g, (w j h : ℝ)) :
    ∀ (i : Fin 3) (A : Fin 3 → Finset (Fin m)), IsFeasible G A → IsMaximal G A →
      IsEF1 (fun _ g => (w i g : ℝ)) A →
      (∀ s, (A s).Nonempty) ∧ ∃ r : Fin 3, 2 ≤ (A r).card ∧ ∀ j : Fin 3, j ≠ i →
        ∀ s : Fin 3, s ≠ r → ∀ g ∈ A r,
          (∑ h ∈ A s, (w j h : ℝ)) < ∑ h ∈ (A r).erase g, (w j h : ℝ) := by
  intro i A hAf hAm hAe
  obtain ⟨r, hr⟩ := hrigid i A hAf hAm hAe
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, j ≠ i := by
    match i with
    | 0 => exact ⟨1, by decide⟩
    | 1 => exact ⟨0, by decide⟩
    | 2 => exact ⟨0, by decide⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 3, s ≠ r := by
    match r with
    | 0 => exact ⟨1, by decide⟩
    | 1 => exact ⟨0, by decide⟩
    | 2 => exact ⟨0, by decide⟩
  obtain ⟨hArne, hstrict0⟩ := hr j₀ hj₀ s₀ hs₀
  obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hArne
  have hAr2 : 2 ≤ (A r).card := by
    have hlt0 : ∑ h ∈ A s₀, w j₀ h < ∑ h ∈ (A r).erase g₀, w j₀ h := by
      exact_mod_cast hstrict0 g₀ hg₀
    have herase_ne : ((A r).erase g₀).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hlt0
    have h1 := Finset.one_le_card.mpr herase_ne
    have h2 := Finset.card_erase_of_mem hg₀
    omega
  have hall_ne : ∀ s, (A s).Nonempty := by
    intro s
    by_cases hsr : s = r
    · subst hsr; exact ⟨g₀, hg₀⟩
    · rcases hAe s r with hAre | ⟨g, hg, hle⟩
      · exact (hArne hAre).elim
      · have hleN : ∑ h ∈ (A r).erase g, w i h ≤ ∑ h ∈ A s, w i h := by dsimp only at hle; exact_mod_cast hle
        have herase_pos : 0 < ((A r).erase g).card := by
          have := Finset.card_erase_of_mem hg; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp herase_pos
        have hpos : 0 < ∑ h ∈ A s, w i h :=
          lt_of_lt_of_le (hw i y) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy).trans hleN)
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hpos
  exact ⟨hall_ne, r, hAr2, fun j hj s hs g hg => (hr j hj s hs).2 g hg⟩

theorem main : H1 → H2 → H3 →
    OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2.H2 := by
  intro h1 h2 h3 m hm G w hw hU hB hbal hrigid
  have hm5 : 5 ≤ m := m_ge_five_of_hU G hU
  have hnp : ∀ i j : Fin 3, i ≠ j → ∃ g h : Fin m, w i g * w j h ≠ w i h * w j g :=
    non_proportional_of_rigid hm G w hw hbal hrigid
  have hind3 : ∃ I : Finset (Fin m), 3 ≤ I.card ∧ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v :=
    exists_indep_card_ge_three G hU
  have hrig' := rigid_strengthen G w hw hrigid
  by_cases hdom : ∃ I : Finset (Fin m), 3 ≤ I.card ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧ ∀ u ∉ I, ∀ v ∈ I, G.Adj u v
  · obtain ⟨I, hIc, hIi, hId⟩ := hdom
    exact complete_indep_het_ef1 G w I hIc hIi hId
  by_cases htrip : ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∀ u, u ≠ x → u ≠ y → u ≠ z → G.Adj u x ∧ G.Adj u y ∧ G.Adj u z
  · obtain ⟨x, y, z, hxy, hxz, hyz, hd⟩ := htrip
    exact dominating_triple_ef1 G w x y z hxy hxz hyz hd
  by_cases hdeg2 : ∃ v a b : Fin m, a ≠ b ∧ G.Adj v a ∧ G.Adj v b
  · by_cases h2c : ∃ c : Fin m → Bool, ∀ u v, G.Adj u v → c u ≠ c v
    · exact h1 m hm5 G w hw hnp hdeg2 hind3 hdom htrip hU hB hbal hrig' h2c
    by_cases h3c : ∃ c : Fin m → Fin 3, ∀ u v, G.Adj u v → c u ≠ c v
    · exact h2 m hm5 G w hw hnp hdeg2 hind3 hdom htrip hU hB hbal hrig' h2c h3c
    exact h3 m hm5 G w hw hnp hdeg2 hind3 hdom htrip hU hB hbal hrig' h3c
  · push Not at hdeg2
    exact deg_le_one_het_ef1 G w (fun v a b ha hb => by
      by_contra hne
      exact hdeg2 v a b hne ha hb)

end OMA.R_maximal_ef1_allocation_three_agents_conflict_graphs_R2_H2_R1
