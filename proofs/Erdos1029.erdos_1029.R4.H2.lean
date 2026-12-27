import OMAReductions.R_Erdos1029_erdos_1029_R4

/-!
# Ramsey graph lower bound bridge (`Erdos1029.erdos_1029.R4.H2`)

Proves that if a simple graph `G` on `Fin N` contains neither `K_k` nor `K_k` in its complement,
then `N < SimpleGraph.diagonalRamsey k`.

The proof consists of two elementary parts:
1. Nonemptiness of the Ramsey order set for `(K_k, K_l)` via the Erdős–Szekeres induction
   (`Nat.choose (k + l) k` vertices suffice).
2. Monotonicity: if `m ≤ N` were a Ramsey order for `(K_k, K_k)`, pulling back `G` along
   `Fin.castLE` would yield a monochromatic `K_k` in `G` or `Gᶜ`.
-/

open SimpleGraph

private lemma copy_completeGraph_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    completeGraph (Fin k) ⊑ G ↔
      ∃ f : Fin k ↪ V, ∀ i j : Fin k, i ≠ j → G.Adj (f i) (f j) := by
  constructor
  · rintro ⟨c⟩
    refine ⟨c.toEmbedding, fun i j hij => c.toHom.map_rel hij⟩
  · rintro ⟨f, hf⟩
    exact ⟨Copy.mk ⟨f, fun {i j} hij => hf i j hij⟩ f.injective⟩

private lemma copy_completeGraph_comap_le {V W : Type*} {G : SimpleGraph W} {k : ℕ}
    (e : V ↪ W) (h : completeGraph (Fin k) ⊑ G.comap e) :
    completeGraph (Fin k) ⊑ G := by
  rw [copy_completeGraph_iff] at h ⊢
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans e, fun i j hij => hf i j hij⟩

private lemma erdos_szekeres_exists (k l : ℕ) :
    ∃ n : ℕ, ∀ C : SimpleGraph (Fin n),
      completeGraph (Fin k) ⊑ C ∨ completeGraph (Fin l) ⊑ Cᶜ := by
  induction s : k + l generalizing k l with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    refine ⟨0, fun C => Or.inl ?_⟩
    rw [copy_completeGraph_iff]
    exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | succ s ih =>
    cases k with
    | zero =>
      refine ⟨0, fun C => Or.inl ?_⟩
      rw [copy_completeGraph_iff]
      exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
    | succ k' =>
      cases l with
      | zero =>
        refine ⟨0, fun C => Or.inr ?_⟩
        rw [copy_completeGraph_iff]
        exact ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
      | succ l' =>
        obtain ⟨a, ha⟩ := ih k' (l' + 1) (by omega)
        obtain ⟨b, hb⟩ := ih (k' + 1) l' (by omega)
        refine ⟨a + b + 1, fun C => ?_⟩
        classical
        let v0 : Fin (a + b + 1) := ⟨0, by omega⟩
        let A : Finset (Fin (a + b + 1)) := Finset.univ.filter fun v => v ≠ v0 ∧ C.Adj v0 v
        let B : Finset (Fin (a + b + 1)) := Finset.univ.filter fun v => v ≠ v0 ∧ ¬ C.Adj v0 v
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro v hvA hvB
          exact (Finset.mem_filter.mp hvB).2.2 (Finset.mem_filter.mp hvA).2.2
        have hunion : A ∪ B = Finset.univ.erase v0 := by
          ext v
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true]
          tauto
        have hsum : A.card + B.card = a + b := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin]
          omega
        by_cases hA : a ≤ A.card
        · let eA : Fin a ↪ Fin (a + b + 1) :=
            (Fin.castLEEmb hA).trans
              ((Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm.toEmbedding.trans
                (Function.Embedding.subtype _))
          have hmemA : ∀ i : Fin a, eA i ∈ A := fun i =>
            ((Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm (Fin.castLE hA i)).2
          rcases ha (C.comap eA) with hL | hR
          · left
            rw [copy_completeGraph_iff] at hL ⊢
            obtain ⟨f, hf⟩ := hL
            let g : Fin (k' + 1) → Fin (a + b + 1) :=
              Fin.cases v0 (fun i => eA (f i))
            have hg_inj : Function.Injective g := by
              intro i j hij
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => rfl
                | succ j' =>
                  have hne := (Finset.mem_filter.mp (hmemA (f j'))).2.1
                  exact absurd hij.symm hne
              | succ i' =>
                cases j using Fin.cases with
                | zero =>
                  have hne := (Finset.mem_filter.mp (hmemA (f i'))).2.1
                  exact absurd hij hne
                | succ j' =>
                  exact congrArg Fin.succ (f.injective (eA.injective hij))
            refine ⟨⟨g, hg_inj⟩, fun i j hij => ?_⟩
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ j' => exact (Finset.mem_filter.mp (hmemA (f j'))).2.2
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact (Finset.mem_filter.mp (hmemA (f i'))).2.2.symm
              | succ j' =>
                have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
                exact hf i' j' hne
          · right
            have hcomp : (C.comap eA)ᶜ = Cᶜ.comap eA := by
              ext i j
              simp [compl_adj, eA.injective.eq_iff]
            rw [hcomp] at hR
            exact copy_completeGraph_comap_le eA hR
        · have hB : b ≤ B.card := by omega
          let eB : Fin b ↪ Fin (a + b + 1) :=
            (Fin.castLEEmb hB).trans
              ((Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm.toEmbedding.trans
                (Function.Embedding.subtype _))
          have hmemB : ∀ i : Fin b, eB i ∈ B := fun i =>
            ((Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm (Fin.castLE hB i)).2
          rcases hb (C.comap eB) with hL | hR
          · left
            exact copy_completeGraph_comap_le eB hL
          · right
            have hcomp : (C.comap eB)ᶜ = Cᶜ.comap eB := by
              ext i j
              simp [compl_adj, eB.injective.eq_iff]
            rw [hcomp] at hR
            rw [copy_completeGraph_iff] at hR ⊢
            obtain ⟨f, hf⟩ := hR
            let g : Fin (l' + 1) → Fin (a + b + 1) :=
              Fin.cases v0 (fun i => eB (f i))
            have hg_inj : Function.Injective g := by
              intro i j hij
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => rfl
                | succ j' =>
                  have hne := (Finset.mem_filter.mp (hmemB (f j'))).2.1
                  exact absurd hij.symm hne
              | succ i' =>
                cases j using Fin.cases with
                | zero =>
                  have hne := (Finset.mem_filter.mp (hmemB (f i'))).2.1
                  exact absurd hij hne
                | succ j' =>
                  exact congrArg Fin.succ (f.injective (eB.injective hij))
            refine ⟨⟨g, hg_inj⟩, fun i j hij => ?_⟩
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ j' =>
                have hmem := (Finset.mem_filter.mp (hmemB (f j'))).2
                exact ⟨hmem.1.symm, hmem.2⟩
            | succ i' =>
              cases j using Fin.cases with
              | zero =>
                have hmem := (Finset.mem_filter.mp (hmemB (f i'))).2
                exact ⟨hmem.1, fun hadj => hmem.2 hadj.symm⟩
              | succ j' =>
                have hne : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
                exact hf i' j' hne

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R4.H2 := by
  intro k N G hG1 hG2
  have hne : {n : ℕ | ∀ C : SimpleGraph (Fin n),
      completeGraph (Fin k) ⊑ C ∨ completeGraph (Fin k) ⊑ Cᶜ}.Nonempty :=
    erdos_szekeres_exists k k
  have hmem := Nat.sInf_mem hne
  change N < sInf {n : ℕ | ∀ C : SimpleGraph (Fin n),
      completeGraph (Fin k) ⊑ C ∨ completeGraph (Fin k) ⊑ Cᶜ}
  by_contra hle
  push Not at hle
  let e : Fin (sInf {n : ℕ | ∀ C : SimpleGraph (Fin n),
      completeGraph (Fin k) ⊑ C ∨ completeGraph (Fin k) ⊑ Cᶜ}) ↪ Fin N := Fin.castLEEmb hle
  rcases hmem (G.comap e) with h1 | h2
  · exact hG1 (copy_completeGraph_comap_le e h1)
  · have hcomp : (G.comap e)ᶜ = Gᶜ.comap e := by
      ext i j
      simp [compl_adj, e.injective.eq_iff]
    rw [hcomp] at h2
    exact hG2 (copy_completeGraph_comap_le e h2)
