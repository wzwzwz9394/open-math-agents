import OMAStatements.S_mo_153017

section

open CategoryTheory TopologicalSpace Opposite Filter Topology

namespace OMA.S_mo_153017

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

/-- The support as a subset of the whole space. -/
def bigSupp (F : TopCat.Presheaf (ModuleCat.{0} R) X) (U : Opens X) (s : F.obj (op U)) : Set X :=
  {x | ∃ hx : x ∈ U, F.germ U x hx s ≠ 0}

/-- A point of `U` that an ultrafilter on the support converges to lies in the support. -/
lemma supp_mem (F : TopCat.Presheaf (ModuleCat.{0} R) X) {U : Opens X} {s : F.obj (op U)}
    {𝒰 : Ultrafilter X} (h : bigSupp F U s ∈ 𝒰) {x : X} (hle : ↑𝒰 ≤ 𝓝 x) (hxU : x ∈ U) :
    F.germ U x hxU s ≠ 0 := fun hx => by
  obtain ⟨W, hxW, i, _, e⟩ := F.germ_eq x hxU hxU s 0 (by rw [hx, map_zero])
  refine 𝒰.compl_notMem_iff.2 h (hle (mem_of_superset (W.isOpen.mem_nhds hxW)
    fun y hy ⟨_, hne⟩ => hne ?_))
  rw [← F.germ_res_apply i y hy s, e, map_zero, map_zero]

/-- Ultrafilter form of the definition of proper supports. -/
lemma mem_shriek_iff (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (V : Opens Y)
    (s : F.obj (op ((Opens.map f).obj V))) :
    s ∈ shriek f F V ↔ ∀ 𝒰 : Ultrafilter X, bigSupp F _ s ∈ 𝒰 →
      ∀ y ∈ V, Tendsto f 𝒰 (𝓝 y) → ∃ x, f x = y ∧ ↑𝒰 ≤ 𝓝 x := by
  let j : secSupp F _ s → X := fun x => x.1.1
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  change IsProperMap _ ↔ _
  rw [isProperMap_iff_ultrafilter]
  constructor
  · rintro ⟨_, h⟩ 𝒰 h𝒰 y hy ht
    have h𝒰' : Set.range j ∈ 𝒰 := mem_of_superset h𝒰 fun x ⟨hx, e⟩ => ⟨⟨⟨x, hx⟩, e⟩, rfl⟩
    have hmap : map j (comap j 𝒰) = 𝒰 := map_comap_of_mem h𝒰'
    have : Tendsto (f ∘ j) (comap j 𝒰) (𝓝 y) := tendsto_map'_iff.1 (hmap.symm ▸ ht)
    obtain ⟨x, hx, hle⟩ := @h (𝒰.comap hj.injective h𝒰') ⟨y, hy⟩ (tendsto_subtype_rng.2 this)
    exact ⟨j x, congrArg Subtype.val hx, hmap ▸ (hj.continuous.tendsto x).mono_left hle⟩
  · refine fun h => ⟨by have : Continuous f := f.hom.continuous; fun_prop,
      fun 𝒱 ⟨y, hy⟩ ht => ?_⟩
    have h1 : bigSupp F _ s ∈ 𝒱.map j := Ultrafilter.mem_map.2 (univ_mem' fun x => ⟨x.1.2, x.2⟩)
    obtain ⟨x, rfl, hle⟩ := h _ h1 y hy (by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]; exact (continuous_subtype_val.tendsto _).comp ht)
    exact ⟨⟨⟨x, hy⟩, supp_mem F h1 hle hy⟩, rfl, by
      rw [hj.nhds_eq_comap, ← map_le_iff_le_comap]; exact hle⟩

/-- A section whose support is smaller also has proper support. -/
lemma mono_supp (f : X ⟶ Y) (F G : TopCat.Presheaf (ModuleCat.{0} R) X) (V : Opens Y)
    (s : F.obj (op ((Opens.map f).obj V))) (t : G.obj (op ((Opens.map f).obj V)))
    (hs : s ∈ shriek f F V) (h : secSupp G _ t ⊆ secSupp F _ s) : t ∈ shriek f G V := by
  rw [mem_shriek_iff] at *
  exact fun 𝒰 h𝒰 => hs 𝒰 (mem_of_superset h𝒰 fun x ⟨hx, hne⟩ => ⟨hx, @h ⟨x, hx⟩ hne⟩)

lemma res_supp (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) {V W : Opens Y} (h : W ≤ V)
    (s : F.obj (op ((Opens.map f).obj V))) (x : X) :
    x ∈ bigSupp F _ (res f F h s) ↔ x ∈ bigSupp F _ s ∧ x ∈ (Opens.map f).obj W :=
  ⟨fun ⟨hx, hne⟩ => ⟨⟨h hx, by rwa [res, F.germ_res_apply] at hne⟩, hx⟩,
    fun ⟨⟨_, hne⟩, hW⟩ => ⟨hW, by rwa [res, F.germ_res_apply]⟩⟩

lemma res_mem (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (V W : Opens Y) (h : W ≤ V)
    (s : F.obj (op ((Opens.map f).obj V))) (hs : s ∈ shriek f F V) :
    res f F h s ∈ shriek f F W := by
  rw [mem_shriek_iff] at *
  exact fun 𝒰 h𝒰 y hy => hs 𝒰 (mem_of_superset h𝒰 fun x hx => ((res_supp f F h s x).1 hx).1) y (h hy)

lemma local_mem (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) {I : Type}
    (W : I → Opens Y) (s : F.obj (op ((Opens.map f).obj (iSup W))))
    (hs : ∀ i, res f F (le_iSup W i) s ∈ shriek f F (W i)) : s ∈ shriek f F (iSup W) := by
  rw [mem_shriek_iff]
  intro 𝒰 h𝒰 y hy ht
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
  refine (mem_shriek_iff f F (W i) _).1 (hs i) 𝒰 ?_ y hi ht
  filter_upwards [h𝒰, ht ((W i).isOpen.mem_nhds hi)] with x hx hx'
  exact (res_supp f F _ s x).2 ⟨hx, hx'⟩

lemma add_mem' (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (V : Opens Y)
    {s t : F.obj (op ((Opens.map f).obj V))} (hs : s ∈ shriek f F V) (ht : t ∈ shriek f F V) :
    s + t ∈ shriek f F V := by
  have hsub : bigSupp F _ (s + t) ⊆ bigSupp F _ s ∪ bigSupp F _ t := by
    rintro x ⟨hx, hne⟩
    by_cases h : F.germ _ x hx s = 0
    · exact Or.inr ⟨hx, by rwa [map_add, h, zero_add] at hne⟩
    · exact Or.inl ⟨hx, h⟩
  rw [mem_shriek_iff] at *
  exact fun 𝒰 h𝒰 => (Ultrafilter.union_mem_iff.1 (mem_of_superset h𝒰 hsub)).elim (hs 𝒰) (ht 𝒰)

lemma proper_all (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (hf : IsProperMap f)
    (V : Opens Y) : shriek f F V = Set.univ :=
  Set.eq_univ_of_forall fun s =>
    (mem_shriek_iff f F V s).2 fun _ _ _ _ ht => hf.ultrafilter_le_nhds_of_tendsto ht

lemma app_supp (F G : TopCat.Presheaf (ModuleCat.{0} R) X) (φ : F ⟶ G) (U : Opens X)
    (s : F.obj (op U)) : secSupp G U (φ.app _ s) ⊆ secSupp F U s := fun x hne h => hne (by
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply U x.1 x.2 φ s, h]; exact map_zero _)

end OMA.S_mo_153017

open OMA.S_mo_153017 in
theorem OMA.solution : type_of% @OMA.S_mo_153017.main := by
  intro R _ X Y f F
  refine ⟨fun V => ⟨{
      carrier := shriek f F.1 V
      zero_mem' := (mem_shriek_iff f F.1 V _).2 fun 𝒰 h𝒰 =>
        (𝒰.empty_notMem (mem_of_superset h𝒰 fun x ⟨_, h⟩ => h (map_zero _))).elim
      add_mem' := add_mem' f F.1 V
      smul_mem' := fun c s hs => mono_supp f F.1 F.1 V s _ hs fun x hne h =>
        hne (by rw [map_smul, h, smul_zero]) }, rfl⟩,
    ⟨res_mem f F.1, fun I W t ht hcompat => ?_⟩,
    fun G φ V s hs => mono_supp f F.1 G.1 V s _ hs (app_supp F.1 G.1 φ _ s),
    fun V => mono_supp f F.1 F.1 V, proper_all f F.1, fun hY s => ?_,
    fun B K _ _ _ G V => proper_all _ G.1 isProperMap_fst_of_compactSpace V⟩
  · obtain ⟨s, hs, huniq⟩ := F.existsUnique_gluing' _ _
      (fun i => (Opens.map f).map (homOfLE (le_iSup W i))) (Opens.map_iSup f W).le t hcompat
    obtain rfl := funext hs
    exact ⟨s, ⟨local_mem f F.1 W s ht, hs⟩, fun s' hs' => huniq s' hs'.2⟩
  · rw [mem_shriek_iff, isCompact_iff_ultrafilter_le_nhds']
    refine ⟨fun h 𝒰 h𝒰 => ?_, fun h 𝒰 h𝒰 _ _ _ =>
      (h 𝒰 (mem_of_superset h𝒰 fun x h => h.2)).imp fun x h => ⟨Subsingleton.elim _ _, h.2⟩⟩
    have h1 : bigSupp F.1 _ s ∈ 𝒰 := mem_of_superset h𝒰 fun x h => ⟨trivial, h⟩
    obtain ⟨x, -, hle⟩ := h 𝒰 h1 default trivial
      (tendsto_nhds_of_eventually_eq (.of_forall fun _ => Subsingleton.elim _ _))
    exact ⟨x, supp_mem F.1 h1 hle trivial, hle⟩

end
