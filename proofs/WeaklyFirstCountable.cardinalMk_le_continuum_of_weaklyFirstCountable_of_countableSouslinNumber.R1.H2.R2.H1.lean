import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2

open TopologicalSpace Topology Filter Set
open scoped Cardinal

private def seqCl {X : Type} [TopologicalSpace X] (A : Set X) : Set X :=
  {x : X | ∃ u : ℕ → X, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 x)}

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

private lemma isClosed_of_seqCl_subset {X : Type} [TopologicalSpace X]
    [hwfc : WeaklyFirstCountable.WeaklyFirstCountableTopology X]
    {A : Set X} (hA : seqCl A ⊆ A) : IsClosed A := by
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

private lemma mk_seqCl_le {X : Type} [TopologicalSpace X] [T2Space X] (A : Set X) :
    #(seqCl A) ≤ #A ^ ℵ₀ := by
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

private abbrev Omega1 : Type := (ℵ₁ : Cardinal.{0}).ord.ToType

private lemma mk_omega1 : #Omega1 = ℵ₁ :=
  Cardinal.mk_ord_toType ℵ₁

private lemma countable_Iio_omega1 (i : Omega1) : (Set.Iio i).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
  have hlt : #(Set.Iio i) < #Omega1 := by
    refine Cardinal.mk_Iio_lt i ?_
    rw [mk_omega1]
    exact (Ordinal.type_toType _).symm
  rwa [mk_omega1] at hlt

private lemma exists_gt_of_seq_omega1 (g : ℕ → Omega1) : ∃ j : Omega1, ∀ n : ℕ, g n < j := by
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

private noncomputable def seqStage {X : Type} [TopologicalSpace X] (D : Set X) :
    Omega1 → Set X :=
  WellFoundedLT.fix fun i rec =>
    D ∪ seqCl (⋃ j : Set.Iio i, rec j.1 j.2)

private lemma seqStage_eq {X : Type} [TopologicalSpace X] (D : Set X) (i : Omega1) :
    seqStage D i = D ∪ seqCl (⋃ j : Set.Iio i, seqStage D j.1) :=
  WellFoundedLT.fix_eq _ i

private lemma mk_seqStage_le {X : Type} [TopologicalSpace X] [T2Space X]
    {D : Set X} (hD : D.Countable) : ∀ i : Omega1, #(seqStage D i) ≤ 𝔠 := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [seqStage_eq]
    have hD_le : #D ≤ 𝔠 :=
      (Cardinal.le_aleph0_iff_set_countable.mpr hD).trans Cardinal.aleph0_le_continuum
    let U : Set X := ⋃ j : Set.Iio i, seqStage D j.1
    have hU_le : #U ≤ 𝔠 := by
      have hsum : #U ≤ Cardinal.sum fun j : Set.Iio i => #(seqStage D j.1) :=
        Cardinal.mk_iUnion_le_sum_mk
      have hle : (Cardinal.sum fun j : Set.Iio i => #(seqStage D j.1)) ≤
          #(Set.Iio i) * 𝔠 := by
        calc
          (Cardinal.sum fun j : Set.Iio i => #(seqStage D j.1))
            ≤ Cardinal.sum fun _ : Set.Iio i => 𝔠 := Cardinal.sum_le_sum _ _ (fun j => ih j.1 j.2)
          _ = #(Set.Iio i) * 𝔠 := Cardinal.sum_const' _ _
      have hi_le : #(Set.Iio i) ≤ 𝔠 :=
        (Cardinal.le_aleph0_iff_set_countable.mpr (countable_Iio_omega1 i)).trans
          Cardinal.aleph0_le_continuum
      exact hsum.trans (hle.trans (Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hi_le le_rfl))
    have hcl_le : #(seqCl U) ≤ 𝔠 := by
      calc
        #(seqCl U) ≤ #U ^ ℵ₀ := mk_seqCl_le U
        _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_right hU_le
        _ = 𝔠 := Cardinal.continuum_power_aleph0
    calc
      #((D ∪ seqCl U : Set X)) ≤ #D + #(seqCl U) := Cardinal.mk_union_le D (seqCl U)
      _ ≤ 𝔠 := Cardinal.add_le_of_le Cardinal.aleph0_le_continuum hD_le hcl_le

private lemma cardinalMk_le_continuum_of_t2_wfc_separable (X : Type) [TopologicalSpace X]
    [T2Space X] [WeaklyFirstCountable.WeaklyFirstCountableTopology X] [SeparableSpace X] :
    #X ≤ 𝔠 := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  let E : Set X := ⋃ i : Omega1, seqStage D i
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
    have hidx : ∀ n : ℕ, ∃ i : Omega1, u n ∈ seqStage D i := fun n =>
      Set.mem_iUnion.mp (huE n)
    choose g hg using hidx
    obtain ⟨j, hj⟩ := exists_gt_of_seq_omega1 g
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [seqStage_eq]
    refine Or.inr ⟨u, fun n => ?_, htend⟩
    exact Set.mem_iUnion.mpr ⟨⟨g n, hj n⟩, hg n⟩
  have hE_closed : IsClosed E := isClosed_of_seqCl_subset hseqCl_E
  have hE_univ : E = Set.univ := by
    rw [← Set.univ_subset_iff, ← hD_dense.closure_eq]
    exact closure_minimal hDE hE_closed
  have hE_le : #E ≤ 𝔠 := by
    have hsum : #E ≤ Cardinal.sum fun i : Omega1 => #(seqStage D i) :=
      Cardinal.mk_iUnion_le_sum_mk
    have hle : (Cardinal.sum fun i : Omega1 => #(seqStage D i)) ≤ #Omega1 * 𝔠 := by
      calc
        (Cardinal.sum fun i : Omega1 => #(seqStage D i))
          ≤ Cardinal.sum fun _ : Omega1 => 𝔠 :=
            Cardinal.sum_le_sum _ _ (fun i => mk_seqStage_le hD_count i)
        _ = #Omega1 * 𝔠 := Cardinal.sum_const' _ _
    have hI_le : #Omega1 ≤ 𝔠 := by
      rw [mk_omega1]
      exact Cardinal.aleph_one_le_continuum
    exact hsum.trans (hle.trans (Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hI_le le_rfl))
  simpa [hE_univ] using hE_le

theorem OMA.solution :
    OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R2.H1 := by
  intro X t ht35 hwfc _ _ _ _ hsep
  let : TopologicalSpace X := t
  have : T35Space X := ht35
  have : WeaklyFirstCountable.WeaklyFirstCountableTopology X := hwfc
  have : SeparableSpace X := hsep
  exact cardinalMk_le_continuum_of_t2_wfc_separable X
