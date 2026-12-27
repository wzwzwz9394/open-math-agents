import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1`
(McConnell-Robson Theorem 7.2.8, bimodule-split overring descent):
If `f : T →+* S` admits a `(T, T)`-bimodule retraction `π : S →+ T` with `π 1 = 1`,
`projDim T (S|_T) ≤ p`, and `leftGlobalDim S ≤ d`, then every cyclic left `T`-module `T ⧸ J`
is a retract of `(S ⧸ K)|_T` for `K = S · f(J)`, and every left `S`-module `N` satisfies
`HasProjectiveDimensionLE (N|_T) (p + d)`. Hence `projDim T (T ⧸ J) ≤ p + d < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

lemma hasProjectiveDimensionLE_iff_projDim_le (R : Type) [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ projDim R M ≤ (n : ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  constructor
  · intro hM
    unfold projDim
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hlt
    have hk : n + 1 ≤ k := by
      have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
      omega
    have hsub : Subsingleton (Ext.{0} M N k) :=
      HasProjectiveDimensionLT.subsingleton M (n + 1) k hk N
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  · intro hle
    refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y i) := ⟨⟨e, 0, he⟩⟩
    have hi_le : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    have : (i : ℕ∞) ≤ (n : ℕ∞) := hi_le.trans hle
    have : i ≤ n := Nat.cast_le.mp this
    omega

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le (R : Type) [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  rw [hasProjectiveDimensionLE_iff_projDim_le]
  exact (le_iSup (projDim R) M).trans hgd

lemma restrictScalars_map_shortExact {T S : Type} [Ring T] [Ring S] (f : T →+* S)
    (C : ShortComplex (ModuleCat.{0} S)) (hC : C.ShortExact) :
    (C.map (ModuleCat.restrictScalars.{0} f)).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp hC.exact
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    exact hC.moduleCat_injective_f
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    exact hC.moduleCat_surjective_g

lemma projective_finsupp {T : Type} [Ring T] (ι : Type) (X : ModuleCat.{0} T) [Projective X] :
    Projective (ModuleCat.of T (ι →₀ X)) where
  factors {E Y} g e he := by
    have lift : ∀ i : ι, ∃ k : X ⟶ E, k ≫ e = ModuleCat.ofHom (Finsupp.lsingle i) ≫ g :=
      fun i => ⟨Projective.factorThru (ModuleCat.ofHom (Finsupp.lsingle i) ≫ g) e,
        Projective.factorThru_comp _ _⟩
    choose k hk using lift
    refine ⟨ModuleCat.ofHom (Finsupp.lsum ℕ (fun i => (k i).hom)), ?_⟩
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro i
    ext x
    have hki := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hk i)) x
    simpa using hki

noncomputable abbrev finsuppShortComplex {T : Type} [Ring T] (ι : Type)
    (C : ShortComplex (ModuleCat.{0} T)) : ShortComplex (ModuleCat.{0} T) :=
  ShortComplex.moduleCatMk
    (Finsupp.mapRange.linearMap (α := ι) C.f.hom)
    (Finsupp.mapRange.linearMap (α := ι) C.g.hom)
    (by
      apply Finsupp.lhom_ext'
      intro i
      ext x
      simp [C.moduleCat_zero_apply])

lemma finsuppShortComplex_shortExact {T : Type} [Ring T] (ι : Type)
    (C : ShortComplex (ModuleCat.{0} T)) (hC : C.ShortExact) :
    (finsuppShortComplex ι C).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (x₂ : ι →₀ C.X₂) hx₂
    have hg : ∀ i : ι, C.g (x₂ i) = 0 := fun i => by
      change Finsupp.mapRange.linearMap (α := ι) C.g.hom x₂ = 0 at hx₂
      have := DFunLike.congr_fun hx₂ i
      simpa using this
    have hex : ∀ i : ι, ∃ a : C.X₁, C.f a = x₂ i := fun i =>
      (ShortComplex.moduleCat_exact_iff C).mp hC.exact (x₂ i) (hg i)
    choose a ha using hex
    refine ⟨Finsupp.onFinset x₂.support a (fun i hi => ?_), ?_⟩
    · rw [Finsupp.mem_support_iff]
      intro h0
      apply hi
      apply hC.moduleCat_injective_f
      rw [ha i, h0, map_zero]
    · apply Finsupp.ext
      intro i
      change C.f (a i) = x₂ i
      exact ha i
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro (x : ι →₀ C.X₁) (y : ι →₀ C.X₁) hxy
    apply Finsupp.ext
    intro i
    apply hC.moduleCat_injective_f
    change Finsupp.mapRange.linearMap (α := ι) C.f.hom x =
      Finsupp.mapRange.linearMap (α := ι) C.f.hom y at hxy
    have := DFunLike.congr_fun hxy i
    simpa using this
  epi_g := by
    classical
    rw [ModuleCat.epi_iff_surjective]
    intro (x₃ : ι →₀ C.X₃)
    let b : ι → C.X₂ := fun i =>
      if _ : i ∈ x₃.support then Classical.choose (hC.moduleCat_surjective_g (x₃ i)) else 0
    refine ⟨Finsupp.onFinset x₃.support b (fun i hi => ?_), ?_⟩
    · by_contra hni
      exact hi (dif_neg hni)
    · apply Finsupp.ext
      intro i
      change C.g (b i) = x₃ i
      by_cases hi : i ∈ x₃.support
      · simp only [b, hi, ↓reduceDIte]
        exact Classical.choose_spec (hC.moduleCat_surjective_g (x₃ i))
      · simp only [b, hi, ↓reduceDIte, map_zero]
        exact (Finsupp.notMem_support_iff.mp hi).symm

lemma hasProjectiveDimensionLE_finsupp {T : Type} [Ring T] (ι : Type) (p : ℕ)
    (X : ModuleCat.{0} T) [HasProjectiveDimensionLE X p] :
    HasProjectiveDimensionLE (ModuleCat.of T (ι →₀ X)) p := by
  induction p generalizing X with
  | zero =>
    have hP : Projective X := projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    exact projective_iff_hasProjectiveDimensionLT_one.mp (projective_finsupp ι X)
  | succ p ih =>
    have step : ∀ (C : ShortComplex (ModuleCat.{0} T)), C.ShortExact → Projective C.X₂ →
        HasProjectiveDimensionLE C.X₃ (p + 1) →
        HasProjectiveDimensionLE (ModuleCat.of T (ι →₀ C.X₃)) (p + 1) := by
      intro C hC hP₂ hX₃
      have hX₁ : HasProjectiveDimensionLE C.X₁ p :=
        (hC.hasProjectiveDimensionLT_X₃_iff p hP₂).mp hX₃
      have hFX₁ : HasProjectiveDimensionLE (ModuleCat.of T (ι →₀ C.X₁)) p := ih C.X₁
      have hFX₂ : Projective (ModuleCat.of T (ι →₀ C.X₂)) := projective_finsupp ι C.X₂
      have hFC : (finsuppShortComplex ι C).ShortExact := finsuppShortComplex_shortExact ι C hC
      exact (hFC.hasProjectiveDimensionLT_X₃_iff p hFX₂).mpr hFX₁
    exact step X.projectiveShortComplex X.shortExact_projectiveShortComplex
      inferInstance inferInstance

noncomputable def restrictScalarsFinsuppIso {T S : Type} [Ring T] [Ring S] (f : T →+* S)
    (ι : Type) :
    (ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S (ι →₀ S)) ≅
      ModuleCat.of T (ι →₀ ((ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S S))) where
  hom := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S (ι →₀ S)))
    (Y := ModuleCat.of T (ι →₀ ((ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S S))))
    { toFun := fun g => g
      map_add' := fun _ _ => rfl
      map_smul' := fun t g => by
        ext i
        rfl }
  inv := ModuleCat.ofHom
    (X := ModuleCat.of T (ι →₀ ((ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S S))))
    (Y := (ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S (ι →₀ S)))
    { toFun := fun g => g
      map_add' := fun _ _ => rfl
      map_smul' := fun t g => by
        apply Finsupp.ext
        intro i
        rfl }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    ext g
    rfl
  inv_hom_id := by
    apply ModuleCat.hom_ext
    ext g
    rfl

lemma hasProjectiveDimensionLE_restrictScalars_of_projective {T S : Type} [Ring T] [Ring S]
    (f : T →+* S) (p : ℕ)
    [HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S S)) p]
    (P : ModuleCat.{0} S) [Projective P] :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj P) p := by
  let e : ModuleCat.of S (P →₀ S) ⟶ P :=
    ModuleCat.ofHom (Finsupp.linearCombination S (fun x : P => x))
  have he : Epi e := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    refine ⟨Finsupp.single x 1, ?_⟩
    simp [e]
  let rS : Retract P (ModuleCat.of S (P →₀ S)) :=
    { i := Projective.factorThru (𝟙 P) e
      r := e
      retract := Projective.factorThru_comp (𝟙 P) e }
  let F := ModuleCat.restrictScalars.{0} f
  let rT : Retract (F.obj P) (F.obj (ModuleCat.of S (P →₀ S))) :=
    { i := F.map rS.i
      r := F.map rS.r
      retract := by rw [← F.map_comp, rS.retract, F.map_id] }
  have hfree : HasProjectiveDimensionLE (ModuleCat.of T (P →₀ (F.obj (ModuleCat.of S S)))) p :=
    hasProjectiveDimensionLE_finsupp P p (F.obj (ModuleCat.of S S))
  have hiso : HasProjectiveDimensionLE (F.obj (ModuleCat.of S (P →₀ S))) p :=
    hasProjectiveDimensionLT_of_iso (restrictScalarsFinsuppIso f P).symm (p + 1)
  exact rT.hasProjectiveDimensionLT (p + 1)

lemma hasProjectiveDimensionLE_restrictScalars {T S : Type} [Ring T] [Ring S]
    (f : T →+* S) (p d : ℕ)
    [HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S S)) p]
    (N : ModuleCat.{0} S) [HasProjectiveDimensionLE N d] :
    HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj N) (p + d) := by
  induction d generalizing N with
  | zero =>
    have hP : Projective N := projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    simpa using hasProjectiveDimensionLE_restrictScalars_of_projective f p N
  | succ d ih =>
    let C := N.projectiveShortComplex
    have hC : C.ShortExact := N.shortExact_projectiveShortComplex
    have hX₁ : HasProjectiveDimensionLE C.X₁ d :=
      (hC.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp inferInstance
    have hFX₁ : HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj C.X₁) (p + d) :=
      ih C.X₁
    have hFX₂ : HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} f).obj C.X₂) p :=
      hasProjectiveDimensionLE_restrictScalars_of_projective f p C.X₂
    have hFX₂' :
        HasProjectiveDimensionLT ((ModuleCat.restrictScalars.{0} f).obj C.X₂) (p + d + 2) :=
      hasProjectiveDimensionLT_of_ge _ (p + 1) (p + d + 2) (by omega)
    have hFC : (C.map (ModuleCat.restrictScalars.{0} f)).ShortExact :=
      restrictScalars_map_shortExact f C hC
    exact hFC.hasProjectiveDimensionLT_X₃ (p + d + 1) hFX₁ hFX₂'

lemma pi_mem_ideal_of_mem_span {T S : Type} [Ring T] [Ring S]
    (f : T →+* S) (π : S →+ T)
    (hπ : ∀ a b : T, ∀ s : S, π (f a * s * f b) = a * π s * b)
    (J : Ideal T) {s : S} (hs : s ∈ Submodule.span S (f '' (J : Set T))) :
    π s ∈ J := by
  suffices h : ∀ u : S, π (u * s) ∈ J by
    simpa using h 1
  refine Submodule.span_induction (p := fun x _ => ∀ u : S, π (u * x) ∈ J) ?_ ?_ ?_ ?_ hs
  · rintro _ ⟨j, hj, rfl⟩ u
    have h1 : π (u * f j) = π u * j := by
      have := hπ 1 j u
      simpa using this
    rw [h1]
    exact J.mul_mem_left (π u) hj
  · intro u
    simp
  · intro x y _ _ hx hy u
    rw [mul_add, map_add]
    exact J.add_mem (hx u) (hy u)
  · intro v x _ hx u
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (u * v)

noncomputable def retractQuotient {T S : Type} [Ring T] [Ring S]
    (f : T →+* S) (π : S →+ T)
    (hπ : ∀ a b : T, ∀ s : S, π (f a * s * f b) = a * π s * b)
    (hπ1 : π 1 = 1) (J : Ideal T) :
    Retract (ModuleCat.of T (T ⧸ J))
      ((ModuleCat.restrictScalars.{0} f).obj
        (ModuleCat.of S (S ⧸ Submodule.span S (f '' (J : Set T))))) := by
  let K : Ideal S := Submodule.span S (f '' (J : Set T))
  let F := ModuleCat.restrictScalars.{0} f
  let ι₀ : T →ₗ[T] F.obj (ModuleCat.of S (S ⧸ K)) :=
    { toFun := fun t => Submodule.Quotient.mk (f t)
      map_add' := fun a b => by
        rw [map_add]
        rfl
      map_smul' := fun a b => by
        change Submodule.Quotient.mk (f (a * b)) =
          (f a) • (Submodule.Quotient.mk (f b) : S ⧸ K)
        rw [map_mul]
        rfl }
  have hιker : J ≤ LinearMap.ker ι₀ := by
    intro t ht
    rw [LinearMap.mem_ker]
    change (Submodule.Quotient.mk (f t) : S ⧸ K) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  let ι : (T ⧸ J) →ₗ[T] F.obj (ModuleCat.of S (S ⧸ K)) :=
    Submodule.liftQ J ι₀ hιker
  let rAdd : (S ⧸ K) →+ (T ⧸ J) :=
    QuotientAddGroup.lift K.toAddSubgroup ((Submodule.mkQ J).toAddMonoidHom.comp π) (by
      intro s hs
      change (Submodule.Quotient.mk (π s) : T ⧸ J) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact pi_mem_ideal_of_mem_span f π hπ J hs)
  let rLin : F.obj (ModuleCat.of S (S ⧸ K)) →ₗ[T] (T ⧸ J) :=
    { toFun := rAdd
      map_add' := rAdd.map_add
      map_smul' := fun a x => by
        refine Submodule.Quotient.induction_on K x fun s => ?_
        change (Submodule.Quotient.mk (π (f a * s)) : T ⧸ J) =
          a • (Submodule.Quotient.mk (π s) : T ⧸ J)
        have h1 : π (f a * s) = a * π s := by
          have := hπ a 1 s
          simpa using this
        rw [h1]
        rfl }
  refine
    { i := ModuleCat.ofHom
        (X := ModuleCat.of T (T ⧸ J))
        (Y := F.obj (ModuleCat.of S (S ⧸ K))) ι
      r := ModuleCat.ofHom
        (X := F.obj (ModuleCat.of S (S ⧸ K)))
        (Y := ModuleCat.of T (T ⧸ J)) rLin
      retract := ?_ }
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => Submodule.Quotient.induction_on J x fun t => ?_
  change (Submodule.Quotient.mk (π (f t)) : T ⧸ J) = Submodule.Quotient.mk t
  have h1 : π (f t) = t := by
    have := hπ t 1 1
    simpa [hπ1] using this
  rw [h1]

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro R _ _ _ hover J
  rcases hover with ⟨S, _, f, π, _, hπ, hπ1, hpdS, hgldS⟩
  rcases WithTop.ne_top_iff_exists.mp hpdS.ne with ⟨p, hp⟩
  rcases WithTop.ne_top_iff_exists.mp hgldS.ne with ⟨d, hd⟩
  have hpdS_le :
      CategoryTheory.HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S S)) p :=
    (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.hasProjectiveDimensionLE_iff_projDim_le
      Rᵐᵒᵖ _ p).mpr (le_of_eq hp.symm)
  let K : Ideal S := Submodule.span S (f '' (J : Set Rᵐᵒᵖ))
  have hN : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of S (S ⧸ K)) d :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.hasProjectiveDimensionLE_of_leftGlobalDim_le
      S d (le_of_eq hd.symm) (ModuleCat.of S (S ⧸ K))
  have hFN :
      CategoryTheory.HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} f).obj (ModuleCat.of S (S ⧸ K))) (p + d) :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.hasProjectiveDimensionLE_restrictScalars
      f p d (ModuleCat.of S (S ⧸ K))
  let r :=
    OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.retractQuotient
      f π hπ hπ1 J
  have hM : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) (p + d) :=
    r.hasProjectiveDimensionLT (p + d + 1)
  have hle : OMA.S_mo_289562.projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ ((p + d : ℕ) : ℕ∞) :=
    (OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.hasProjectiveDimensionLE_iff_projDim_le
      Rᵐᵒᵖ _ (p + d)).mp hM
  exact lt_of_le_of_lt hle (WithTop.coe_lt_top (p + d))
