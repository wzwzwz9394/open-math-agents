import OMAStatements.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002

open IsLocalRing

namespace OMA

-- 将同一域内的代数扩张沿代数闭域的嵌入唯一地拉回。
private theorem descend {K E F R : Type} [Field K] [Field E] [Field F] [Field R]
    [Algebra K E] [Algebra K F] [Algebra K R] [IsAlgClosed E] [Algebra.IsAlgebraic K R]
    (c : E →ₐ[K] F) (d : R →ₐ[K] F) :
    ∃ j : R →ₐ[K] E, ∀ x, c (j x) = d x := by
  let := c.toRingHom.toAlgebra
  have lifts (x : R) : ∃ y : E, c y = d x := by
    have hx : IsAlgebraic K (d x) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).algHom d
    have hm : d x ∈ algebraicClosure E F := mem_algebraicClosure_iff.mpr (hx.tower_top E)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure E F),
      IntermediateField.mem_bot] at hm
    exact hm
  have cinj : Function.Injective c := c.injective
  choose j hj using lifts
  refine ⟨{ toFun := j
            map_one' := cinj (by rw [hj, map_one, map_one])
            map_zero' := cinj (by rw [hj, map_zero, map_zero])
            map_mul' := fun x y => cinj (by rw [hj, map_mul, map_mul, hj, hj])
            map_add' := fun x y => cinj (by rw [hj, map_add, map_add, hj, hj])
            commutes' := fun k => cinj (by rw [hj, d.commutes, c.commutes]) }, hj⟩

-- 相容的赋值环之间的映射是局部同态，因而诱导剩余域的嵌入。
private theorem localInclusion {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω]
    {V : ValuationSubring L} {W : ValuationSubring Ω}
    (hV : W.comap (algebraMap L Ω) = V) (f : V →+* W)
    (hf : ∀ a : V, (f a : Ω) = algebraMap L Ω (a : L)) : IsLocalHom f := by
  constructor
  intro a ha
  by_contra h
  have hm : a ∈ maximalIdeal V := h
  have hn := ValuationSubring.coe_mem_nonunits_iff.mpr hm
  have h' : (f a : Ω) ∈ W.nonunits := by
    rw [hf, ValuationSubring.mem_nonunits_iff_or]
    rcases (V.mem_nonunits_iff_or).mp hn with hz | hi
    · exact Or.inl (by rw [hz, map_zero])
    · right
      rw [← map_inv₀, ← ValuationSubring.mem_comap, hV]
      exact hi
  exact (ValuationSubring.coe_mem_nonunits_iff.mp h') ha

private theorem degreeOfEmbedding {K E R : Type} [Field K] [CharZero K] [Field E] [Field R]
    [Algebra K E] [IsAlgClosure K E] [Algebra K R]
    (Γ : OpenSubgroup (E ≃ₐ[K] E))
    (j : R →ₐ[K] ↥(IntermediateField.fixedField Γ.toSubgroup)) :
    FiniteDimensional K R ∧ Module.finrank K R ∣ Γ.toSubgroup.index ∧
      (Γ = ⊤ → Function.Bijective (algebraMap K R)) := by
  let F := IntermediateField.fixedField Γ.toSubgroup
  have hfix : F.fixingSubgroup = Γ.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Γ.toSubgroup, Γ.isClosed⟩
  have : FiniteDimensional K F := (InfiniteGalois.isOpen_iff_finite F).mp (by
    rw [hfix]
    exact Γ.isOpen)
  have hd : Module.finrank K R ∣ Γ.toSubgroup.index := by
    let := j.toRingHom.toAlgebra
    rw [← hfix, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_dvd_finrank_right K R F
  refine ⟨FiniteDimensional.of_injective j.toLinearMap j.injective, hd, ?_⟩
  intro h
  rw [h, OpenSubgroup.toSubgroup_top, Subgroup.index_top] at hd
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mp (Nat.eq_one_of_dvd_one hd)

end OMA

theorem OMA.solution : type_of% @OMA.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002.main := by
  intro K L E Ω _ _ _ _ _ _ _ _ _ _ _ _ i Γ s V _ _ _ W hV hsec hD I
  let f : V →+* W := ((algebraMap L Ω).comp V.subtype).codRestrict W fun a => by
    change algebraMap L Ω (a : L) ∈ W
    rw [← ValuationSubring.mem_comap, hV]
    exact a.property
  have : IsLocalHom f := OMA.localInclusion hV f (fun _ => rfl)
  let : Algebra K W := (f.comp (algebraMap K V)).toAlgebra
  have hK (k : K) : algebraMap K Ω k = algebraMap W Ω (algebraMap K W k) := by
    rw [IsScalarTower.algebraMap_apply K L Ω, IsScalarTower.algebraMap_apply K V L]
    rfl
  have : IsScalarTower K W Ω := IsScalarTower.of_algebraMap_eq hK
  -- 赋值环整闭，故包含所有代数常数。
  have hi (x : E) : i x ∈ W := by
    have hx : IsIntegral K (i x) := (Algebra.IsIntegral.isIntegral x).map i
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (show IsIntegral W (i x) from hx.tower_top)
    exact hy ▸ y.property
  let u : E →+* W := i.toRingHom.codRestrict W hi
  let c : E →ₐ[K] ResidueField W :=
    { (residue W).comp u with
      commutes' := fun k => congrArg (residue W) (show u (algebraMap K E k) = algebraMap K W k from
        Subtype.ext ((i.commutes k).trans (hK k))) }
  let d : ResidueField V →ₐ[K] ResidueField W :=
    { ResidueField.map f with commutes' := fun _ => rfl }
  let t (γ : Γ) : W.decompositionSubgroup L := ⟨s γ, hD ⟨γ, rfl⟩⟩
  -- 分解群在剩余域上的作用，在常数上给出 γ，在来自 V 的元素上平凡。
  have hc (γ : Γ) (x : E) : c (γ.val x) = t γ • c x := by
    change residue W (u (γ.val x)) = t γ • residue W (u x)
    rw [← ResidueField.residue_smul]
    exact congrArg (residue W) (Subtype.ext (hsec γ x).symm)
  have hd (γ : Γ) (z : ResidueField V) : t γ • d z = d z := by
    obtain ⟨a, rfl⟩ := residue_surjective z
    change t γ • residue W (f a) = residue W (f a)
    rw [← ResidueField.residue_smul]
    exact congrArg (residue W) (Subtype.ext ((s γ).commutes (a : L)))
  have cinj : Function.Injective c := c.injective
  refine ⟨?_, ?_, ?_⟩
  · have : (W.inertiaSubgroup L).Normal := by
      unfold ValuationSubring.inertiaSubgroup
      infer_instance
    apply hD.trans
    apply le_trans _ (Subgroup.le_normalizer_map (H := W.inertiaSubgroup L)
      (W.decompositionSubgroup L).subtype)
    rw [Subgroup.normalizer_eq_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · apply Subgroup.disjoint_def.mpr
    rintro _ ⟨γ, rfl⟩ ⟨g, hg, heq⟩
    have hgt : g = t γ := Subtype.ext heq
    rw [hgt] at hg
    have ha : MulSemiringAction.toRingAut (W.decompositionSubgroup L) (ResidueField W)
        (t γ) = 1 := hg
    have hγ : γ = 1 := by
      apply Subtype.ext
      apply AlgEquiv.ext
      intro x
      change γ.val x = x
      apply cinj
      rw [hc]
      exact DFunLike.congr_fun ha (c x)
    rw [hγ, map_one]
  · have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
    obtain ⟨j, hj⟩ := OMA.descend c d
    have hfix (x : ResidueField V) : j x ∈ IntermediateField.fixedField Γ.toSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      let γ : Γ := ⟨σ, hσ⟩
      change γ.val (j x) = j x
      apply cinj
      rw [hc, hj, hd]
    let e : ResidueField V →ₐ[K] ↥(IntermediateField.fixedField Γ.toSubgroup) :=
      j.codRestrict (IntermediateField.fixedField Γ.toSubgroup).toSubalgebra hfix
    exact ⟨⟨e⟩, OMA.degreeOfEmbedding Γ e⟩
