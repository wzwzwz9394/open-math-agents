import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2

/-
# Hajnal-Juhasz separation and omega_1 sequential-closure density reduction

Refines `WeaklyFirstCountable.cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber.R1.H2.R2.H2`
by proving unconditionally via transfinite `ω₁`-stage sequential closure that every weakly
first-countable Hausdorff space admitting a dense subset of cardinality at most `𝔠` has total
cardinality at most `𝔠`. Combining this with the first-countable case reduces the target to:
- `H1`: the classical Hajnal-Juhasz theorem (1967), that every first-countable Hausdorff ccc space
  has cardinality at most `𝔠`;
- `H2`: the density bound `d(X) ≤ 𝔠` on the remaining non-first-countable, non-separable weakly
  first-countable ccc `T35Space` frontier.
-/

namespace OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1

open TopologicalSpace Topology Filter Set
open scoped Cardinal

private lemma tendsto_of_weak_basis {X : Type} [TopologicalSpace X]
    (V : X → ℕ → Set X)
    (hV_anti : ∀ x, Antitone (V x))
    (hV_open : ∀ O : Set X, IsOpen O ↔ ∀ x ∈ O, ∃ k : ℕ, V x k ⊆ O)
    {x : X} {u : ℕ → X} (hu : ∀ n, u n ∈ V x n) :
    Tendsto u atTop (𝓝 x) := by
  rw [tendsto_nhds]
  intro s hs hx
  obtain ⟨k, hk⟩ := (hV_open s).mp hs x hx
  exact Filter.mem_atTop_sets.mpr ⟨k, fun n hn => hk (hV_anti x hn (hu n))⟩

private lemma cardinalMk_le_continuum_of_dense_le_continuum (X : Type) [TopologicalSpace X]
    [T2Space X] [hwfc : WeaklyFirstCountable.WeaklyFirstCountableTopology X]
    (D : Set X) (hD_card : #D ≤ 𝔠) (hD_dense : Dense D) :
    #X ≤ 𝔠 := by
  let seqCl : Set X → Set X := fun A =>
    {x : X | ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)}
  have isClosed_of_seqCl_subset : ∀ A : Set X, seqCl A ⊆ A → IsClosed A := by
    intro A hA
    obtain ⟨V, hV_prop, hV_open⟩ := hwfc.nhds_countable_weak_basis
    rw [← isOpen_compl_iff, hV_open]
    intro x hx
    by_contra h
    have hmem : ∀ n : ℕ, ∃ y, y ∈ V x n ∧ y ∈ A := by
      intro n
      have hnsub : ¬ V x n ⊆ Aᶜ := fun hsub => h ⟨n, hsub⟩
      obtain ⟨y, hyV, hynot⟩ := Set.not_subset.mp hnsub
      exact ⟨y, hyV, not_not.mp hynot⟩
    choose u huV huA using hmem
    have htend : Tendsto u atTop (𝓝 x) :=
      tendsto_of_weak_basis V (fun z => (hV_prop z).1) hV_open huV
    exact hx (hA ⟨u, huA, htend⟩)
  have mk_seqCl_le : ∀ A : Set X, #(seqCl A) ≤ #A ^ ℵ₀ := by
    intro A
    have hchoose : ∀ x : seqCl A, ∃ u : ℕ → A, Tendsto (fun n => (u n : X)) atTop (𝓝 x.1) := by
      rintro ⟨x, u, huA, htend⟩
      exact ⟨fun n => ⟨u n, huA n⟩, htend⟩
    choose f hf using hchoose
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      have hfx := hf x
      have hfy := hf y
      rw [hxy] at hfx
      exact tendsto_nhds_unique hfx hfy
    calc
      #(seqCl A) ≤ #(ℕ → A) := Cardinal.mk_le_of_injective hinj
      _ = #A ^ #ℕ := (Cardinal.power_def A ℕ).symm
      _ = #A ^ ℵ₀ := by simp
  let Omega1 : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have mk_omega1 : #Omega1 = ℵ₁ := Cardinal.mk_ord_toType ℵ₁
  have countable_Iio_omega1 : ∀ i : Omega1, (Set.Iio i).Countable := by
    intro i
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    have hlt : #(Set.Iio i) < #Omega1 := by
      refine Cardinal.mk_Iio_lt i ?_
      rw [mk_omega1]
      exact (Ordinal.type_toType _).symm
    rwa [mk_omega1] at hlt
  have exists_gt_of_seq_omega1 : ∀ g : ℕ → Omega1, ∃ j : Omega1, ∀ n : ℕ, g n < j := by
    intro g
    let B : Set Omega1 := ⋃ n : ℕ, Set.Iic (g n)
    have hB_count : B.Countable := by
      refine Set.countable_iUnion fun n => ?_
      have hsub : Set.Iic (g n) ⊆ insert (g n) (Set.Iio (g n)) := by
        intro x hx
        rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | rfl
        · exact Or.inr hlt
        · exact Or.inl rfl
      exact ((countable_Iio_omega1 (g n)).insert (g n)).mono hsub
    have hB_lt : #B < ℵ₁ :=
      Cardinal.lt_aleph_one_iff.mpr (Cardinal.le_aleph0_iff_set_countable.mpr hB_count)
    have hex : ∃ j : Omega1, j ∉ B := by
      by_contra hall
      have huniv : B = Set.univ := Set.eq_univ_of_forall fun j =>
        by_contra fun hj => hall ⟨j, hj⟩
      rw [huniv, Cardinal.mk_univ, mk_omega1] at hB_lt
      exact lt_irrefl _ hB_lt
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, fun n => ?_⟩
    have hnot : j ∉ Set.Iic (g n) := fun hmem => hj (Set.mem_iUnion.mpr ⟨n, hmem⟩)
    exact lt_of_not_ge hnot
  let seqStage : Omega1 → Set X :=
    WellFoundedLT.fix fun i rec =>
      D ∪ seqCl (⋃ j : Set.Iio i, rec j.1 j.2)
  have seqStage_eq : ∀ i : Omega1,
      seqStage i = D ∪ seqCl (⋃ j : Set.Iio i, seqStage j.1) :=
    fun i => WellFoundedLT.fix_eq _ i
  have mk_seqStage_le : ∀ i : Omega1, #(seqStage i) ≤ 𝔠 := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [seqStage_eq]
      let U : Set X := ⋃ j : Set.Iio i, seqStage j.1
      have hU_le : #U ≤ 𝔠 := by
        have hsum : #U ≤ Cardinal.sum fun j : Set.Iio i => #(seqStage j.1) :=
          Cardinal.mk_iUnion_le_sum_mk
        have hle : (Cardinal.sum fun j : Set.Iio i => #(seqStage j.1)) ≤
            #(Set.Iio i) * 𝔠 := by
          calc
            (Cardinal.sum fun j : Set.Iio i => #(seqStage j.1))
              ≤ Cardinal.sum fun _ : Set.Iio i => 𝔠 :=
                Cardinal.sum_le_sum _ _ (fun j => ih j.1 j.2)
            _ = #(Set.Iio i) * 𝔠 := Cardinal.sum_const' _ _
        have hi_le : #(Set.Iio i) ≤ 𝔠 :=
          (Cardinal.le_aleph0_iff_set_countable.mpr (countable_Iio_omega1 i)).trans
            Cardinal.aleph0_le_continuum
        exact hsum.trans
          (hle.trans (Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hi_le le_rfl))
      have hcl_le : #(seqCl U) ≤ 𝔠 := by
        calc
          #(seqCl U) ≤ #U ^ ℵ₀ := mk_seqCl_le U
          _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hU_le
          _ = 𝔠 := Cardinal.continuum_power_aleph0
      calc
        #((D ∪ seqCl U : Set X)) ≤ #D + #(seqCl U) := Cardinal.mk_union_le D (seqCl U)
        _ ≤ 𝔠 := Cardinal.add_le_of_le Cardinal.aleph0_le_continuum hD_card hcl_le
  let E : Set X := ⋃ i : Omega1, seqStage i
  have hne_omega1 : Nonempty Omega1 := by
    rw [← Cardinal.mk_ne_zero_iff, mk_omega1]
    exact (Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_aleph_one).ne'
  have hDE : D ⊆ E := by
    obtain ⟨i₀⟩ := hne_omega1
    intro x hx
    refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
    rw [seqStage_eq]
    exact Or.inl hx
  have hseqCl_E : seqCl E ⊆ E := by
    rintro x ⟨u, huE, htend⟩
    have hidx : ∀ n : ℕ, ∃ i : Omega1, u n ∈ seqStage i := fun n =>
      Set.mem_iUnion.mp (huE n)
    choose g hg using hidx
    obtain ⟨j, hj⟩ := exists_gt_of_seq_omega1 g
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [seqStage_eq]
    refine Or.inr ⟨u, fun n => ?_, htend⟩
    exact Set.mem_iUnion.mpr ⟨⟨g n, hj n⟩, hg n⟩
  have hE_closed : IsClosed E := isClosed_of_seqCl_subset E hseqCl_E
  have hE_univ : E = Set.univ := by
    rw [← Set.univ_subset_iff, ← hD_dense.closure_eq]
    exact closure_minimal hDE hE_closed
  have hE_le : #E ≤ 𝔠 := by
    have hsum : #E ≤ Cardinal.sum fun i : Omega1 => #(seqStage i) :=
      Cardinal.mk_iUnion_le_sum_mk
    have hle : (Cardinal.sum fun i : Omega1 => #(seqStage i)) ≤ #Omega1 * 𝔠 := by
      calc
        (Cardinal.sum fun i : Omega1 => #(seqStage i))
          ≤ Cardinal.sum fun _ : Omega1 => 𝔠 :=
            Cardinal.sum_le_sum _ _ (fun i => mk_seqStage_le i)
        _ = #Omega1 * 𝔠 := Cardinal.sum_const' _ _
    have hI_le : #Omega1 ≤ 𝔠 := by
      rw [mk_omega1]
      exact Cardinal.aleph_one_le_continuum
    exact hsum.trans (hle.trans (Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hI_le le_rfl))
  simpa [hE_univ] using hE_le

/-- Hajnal-Juhasz theorem (1967): every first-countable Hausdorff space with countable
Souslin number has cardinality at most `𝔠`. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X →
    FirstCountableTopology X →
      WeaklyFirstCountable.HasCountableSouslinNumber X → #X ≤ 𝔠

/-- Density bound for the remaining non-first-countable, non-separable weakly first-countable
ccc `T35Space` frontier. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T35Space X →
    WeaklyFirstCountable.WeaklyFirstCountableTopology X →
      WeaklyFirstCountable.HasCountableSouslinNumber X →
        ¬ FirstCountableTopology X → ¬ SeparableSpace X →
          ∃ D : Set X, #D ≤ 𝔠 ∧ Dense D

theorem main : H1 → H2 →
    OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2.H2 := by
  intro h1 h2 X t ht35 hwfc hccc _ _ _ hnsep
  let : TopologicalSpace X := t
  have : T35Space X := ht35
  have : WeaklyFirstCountable.WeaklyFirstCountableTopology X := hwfc
  by_cases hfc : FirstCountableTopology X
  · exact h1 X t inferInstance hfc hccc
  · obtain ⟨D, hD_card, hD_dense⟩ := h2 X t ht35 hwfc hccc hfc hnsep
    exact cardinalMk_le_continuum_of_dense_le_continuum X D hD_card hD_dense

end OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2_H2_R1
