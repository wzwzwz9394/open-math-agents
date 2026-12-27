import OMAStatements.S_mo_454151

section

open OMA.S_mo_454151

lemma crit {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y] (g : W → OnePoint Y)
    (h1 : ∀ V : Set Y, IsOpen V → IsOpen (g ⁻¹' ((↑) '' V)))
    (h2 : ∀ C : Set Y, IsClosed C → IsCompact C → IsClosed (g ⁻¹' ((↑) '' C))) :
    Continuous g := by
  rw [continuous_def]
  intro U hU
  by_cases h : OnePoint.infty ∈ U
  · obtain ⟨hc, hk⟩ := (OnePoint.isOpen_iff_of_mem h).1 hU
    have h3 := h2 _ hc hk
    have h4 : ((↑) '' ((↑) ⁻¹' U : Set Y)ᶜ : Set (OnePoint Y)) = Uᶜ := by
      ext z
      cases z <;> simp [h]
    rwa [h4, Set.preimage_compl, isClosed_compl_iff] at h3
  · have h3 := h1 _ ((OnePoint.isOpen_iff_of_notMem h).1 hU)
    have h4 : ((↑) '' ((↑) ⁻¹' U : Set Y) : Set (OnePoint Y)) = U := by
      ext z
      cases z <;> simp [h]
    rwa [h4] at h3

lemma closed_coe {Y : Type*} [TopologicalSpace Y] [T2Space Y] {C : Set Y} (hC : IsCompact C) :
    IsClosed ((↑) '' C : Set (OnePoint Y)) :=
  OnePoint.isClosed_image_coe.2 ⟨hC.isClosed, hC⟩

/-- Slices: a parameter can be moved inside the compactification. -/
def slide {T Z : Type*} (p : T × OnePoint Z) : OnePoint (T × Z) :=
  p.2.elim OnePoint.infty (fun z => ((p.1, z) : T × Z))

lemma slide_cont {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z] [T2Space T] [T2Space Z]
    [WeaklyLocallyCompactSpace Z] : Continuous (slide : T × OnePoint Z → OnePoint (T × Z)) := by
  have hpre : ∀ V : Set (T × Z), slide ⁻¹' ((↑) '' V) =
      (Prod.map id (↑) : T × Z → T × OnePoint Z) '' V := by
    intro V
    ext ⟨t, z⟩
    cases z <;> simp [slide]
  apply crit
  · intro V hV
    rw [hpre]; exact IsOpenMap.id.prodMap OnePoint.isOpenMap_coe _ hV
  · intro C _ hK
    rw [hpre]; exact (hK.image (continuous_id.prodMap OnePoint.continuous_coe)).isClosed

/-- The map on compactifications induced by x. -/
def pm {X L K : Type} (x : X → OnePoint L) (z : OnePoint (X × K)) : OnePoint (L × K) :=
  z.elim OnePoint.infty (fun p => smash (x p.1) (p.2 : OnePoint K))

lemma pm_cont {X L K : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace L] [TopologicalSpace K] [T2Space L] [T2Space K] [WeaklyLocallyCompactSpace L]
    (x : X → OnePoint L) (hx : Continuous x) : Continuous (pm (K := K) x) := by
  have hg : Continuous (fun p : X × K => smash (x p.1) (p.2 : OnePoint K)) :=
    ((Homeomorph.prodComm K L).onePointCongr.continuous.comp
      (slide_cont.comp (continuous_snd.prodMk (hx.comp continuous_fst)))).congr
      fun p => by dsimp; cases x p.1 <;> rfl
  have hpre : ∀ V : Set (L × K), pm (K := K) x ⁻¹' ((↑) '' V) =
      (↑) '' ((fun p : X × K => smash (x p.1) (p.2 : OnePoint K)) ⁻¹' ((↑) '' V)) := by
    intro V
    ext z
    cases z <;> simp [pm]
  apply crit
  · intro V hV
    rw [hpre]
    exact OnePoint.isOpenMap_coe _ ((OnePoint.isOpenMap_coe _ hV).preimage hg)
  · intro C hC hK
    rw [hpre]
    apply closed_coe
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod (hK.image continuous_snd))
      ((closed_coe hK).preimage hg) ?_
    rintro ⟨y, k⟩ ⟨⟨l, k'⟩, h1, h2⟩
    refine ⟨trivial, ⟨(l, k'), h1, ?_⟩⟩
    dsimp only at h2 ⊢
    generalize x y = w at h2
    cases w <;> simp [smash] at h2
    exact h2.2

lemma smash_zero {L K : Type} [Zero L] [Zero K] (w : OnePoint L) (k : K) :
    smash w (k : OnePoint K) = ((0, 0) : L × K) ↔ w = (0 : L) ∧ k = 0 := by
  cases w <;> simp [smash]

lemma pairing_zero {S X L K : Type} [Zero L] [Zero K] (x : X → OnePoint L)
    (a : S → OnePoint (X × K)) (s : S) :
    pairing x a s = ((0, 0) : L × K) ↔ ∃ y : X, a s = ((y, 0) : X × K) ∧ x y = (0 : L) := by
  unfold pairing
  cases a s <;> simp [smash_zero, and_comm, Prod.ext_iff]

theorem OMA.solution : type_of% @OMA.S_mo_454151.main := by
  refine ⟨?_, ?_⟩
  · intro S X L K _ _ _ _ _ _ _ _ _ _
    refine ⟨fun x a => (pm_cont x x.continuous).comp a.continuous, ?_, ?_⟩
    · rintro x x' a a' c c' h h' ⟨H⟩ ⟨J⟩
      exact ⟨⟨⟨fun p => pm (fun y => H (p.1, y)) (J p),
        ((pm_cont H H.continuous).comp ((Homeomorph.prodAssoc _ X K).symm.onePointCongr.continuous.comp
          (slide_cont.comp (continuous_fst.prodMk J.continuous)))).congr fun p => by
            dsimp; cases J p <;> rfl⟩,
        fun s => by simp [h, pm, pairing], fun s => by simp [h', pm, pairing]⟩⟩
    · intro x a
      choose f hf using fun s : Mfd a => s.2
      have hfc : Continuous f := (OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2
        ((a.continuous.comp continuous_subtype_val).congr hf)).fst
      refine ⟨⟨f, hfc⟩, hf, ?_⟩
      have hM : ∀ s, pairing x a s = ((0, 0) : L × K) → ∃ y : X, a s = ((y, 0) : X × K) :=
        fun s hs => ((pairing_zero x a s).1 hs).imp fun _ h => h.1
      have hN : ∀ s (hs : pairing x a s = ((0, 0) : L × K)), x (f ⟨s, hM s hs⟩) = (0 : L) := by
        intro s hs
        obtain ⟨y, h1, h2⟩ := (pairing_zero x a s).1 hs
        rw [(Prod.mk.inj (OnePoint.coe_injective ((hf ⟨s, hM s hs⟩).symm.trans h1))).1, h2]
      exact ⟨⟨⟨fun s => ⟨(⟨s.1, hM s.1 s.2⟩, ⟨f ⟨s.1, hM s.1 s.2⟩, hN s.1 s.2⟩), rfl⟩,
        fun p => ⟨p.1.1.1, (pairing_zero x a _).2 ⟨f p.1.1, hf _, (congrArg x p.2).trans p.1.2.2⟩⟩,
        fun s => rfl, fun p => Subtype.ext (Prod.ext rfl (Subtype.ext p.2))⟩,
        by fun_prop, by fun_prop⟩, fun s => rfl⟩
  · intro E X L K _ _ _ _ _ _ _ _ _ _ _ _ v f s e v' f' s' hv hf hs sv ss
    let D : E →L[ℝ] L × K := (s'.comp f').prod v'
    have hD : HasStrictFDerivAt (fun z => (s (f z), v z)) D e := (hs.comp e hf).prodMk hv
    refine ⟨D, hD, ?_, ?_, ?_⟩
    · intro z
      simp [D, and_comm]
    · constructor
      · refine fun h => eq_top_iff.2 fun y _ => ?_
        obtain ⟨z, hz⟩ := h (s' y, 0)
        simp [D] at hz
        exact Submodule.mem_sup.2 ⟨f' z, ⟨z, hz.2, rfl⟩, y - f' z, by simp [hz.1], by abel⟩
      · rintro h ⟨l, k⟩
        obtain ⟨z, rfl⟩ := sv k
        obtain ⟨y, hy⟩ := ss (l - s' (f' z))
        obtain ⟨_, ⟨w, hw, rfl⟩, n, hn, rfl⟩ :=
          Submodule.mem_sup.1 (eq_top_iff.1 h (Submodule.mem_top (x := y)))
        simp at hw hn
        simp [hn] at hy
        exact ⟨w + z, by simp [D, hw, hy]⟩
    · intro h
      have hr : D.range = ⊤ := LinearMap.range_eq_top.2 h
      refine ⟨?_, ⟨(D : E →ₗ[ℝ] L × K).quotKerEquivOfSurjective h, fun z => rfl⟩,
        hD.implicitToOpenPartialHomeomorph _ _ hr,
        hD.mem_implicitToOpenPartialHomeomorph_source hr,
        hD.implicitToOpenPartialHomeomorph_fst hr⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] L × K)
      rw [LinearMap.range_eq_top.2 h, finrank_top, Module.finrank_prod] at h1
      rw [← h1]; exact add_comm _ _

end
