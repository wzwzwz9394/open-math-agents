import OMAStatements.S_mo_408462

section
open OMA.S_mo_408462
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

variable {K : Type} [Field K]

/-- The factorisation lemma: a tensor decomposition of `N` with central left factor. -/
lemma splitting {A R N : Type} [Ring A] [Nontrivial A] [Algebra K A] [Algebra.IsCentral K A]
    [Ring R] [Nontrivial R] [Algebra K R] [Ring N] [Algebra K N]
    (g : A ⊗[K] R ≃ₐ[K] N) (S : Subalgebra K N)
    (hS : S = (g.toAlgHom.comp (includeLeft : A →ₐ[K] A ⊗[K] R)).range) :
    Nonempty (S ≃ₐ[K] A) ∧ Nonempty (Subalgebra.centralizer K (S : Set N) ≃ₐ[K] R) ∧
      Function.Bijective (Submodule.mulMap (Subalgebra.toSubmodule S)
        (Subalgebra.toSubmodule (Subalgebra.centralizer K (S : Set N)))) := by
  let iR : R →ₐ[K] N := g.toAlgHom.comp includeRight
  have hC : Subalgebra.centralizer K (S : Set N) = iR.range := by
    ext w
    refine ⟨fun hw => ?_, ?_⟩
    · have h1 : g.symm w ∈ Subalgebra.centralizer K
          ((includeLeft : A →ₐ[K] A ⊗[K] R).range : Set (A ⊗[K] R)) := by
        rintro _ ⟨a, rfl⟩
        apply g.injective
        rw [map_mul, map_mul, g.apply_symm_apply]
        exact hw _ (hS ▸ ⟨a, rfl⟩)
      rw [Subalgebra.centralizer_coe_range_includeLeft_eq_center_tensorProduct,
        Algebra.IsCentral.center_eq_bot, Algebra.TensorProduct.map_range] at h1
      simp only [AlgHom.range_comp, Subalgebra.range_val, Algebra.map_bot, bot_sup_eq,
        AlgHom.comp_id] at h1
      obtain ⟨r, hr⟩ := h1
      exact ⟨r, (congrArg g hr).trans (g.apply_symm_apply w)⟩
    · rintro ⟨r, rfl⟩ x hx
      obtain ⟨a, rfl⟩ := hS ▸ hx
      simp [iR, ← map_mul]
  let eL := (AlgEquiv.ofInjective (g.toAlgHom.comp includeLeft) (g.injective.comp
    (Algebra.TensorProduct.includeLeft_injective (S := K) (algebraMap K R).injective))).trans
      (Subalgebra.equivOfEq _ _ hS.symm)
  let eR := (AlgEquiv.ofInjective iR (g.injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap K A).injective))).trans
      (Subalgebra.equivOfEq _ _ hC.symm)
  let c : A ⊗[K] R ≃ₗ[K] Subalgebra.toSubmodule S ⊗[K]
      Subalgebra.toSubmodule (Subalgebra.centralizer K (S : Set N)) :=
    TensorProduct.congr eL.toLinearEquiv eR.toLinearEquiv
  have hc : Submodule.mulMap _ _ ∘ₗ c.toLinearMap = g.toLinearMap :=
    TensorProduct.ext' fun a r => by
      show g (a ⊗ₜ 1) * g (1 ⊗ₜ r) = g (a ⊗ₜ r)
      rw [← map_mul]
      simp
  refine ⟨⟨eL.symm⟩, ⟨eR.symm⟩, ?_⟩
  rw [(LinearEquiv.eq_comp_toLinearMap_symm _ _).2 hc]
  exact g.bijective.comp c.symm.bijective

lemma rng {A B C : Type} [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Ring C] [Algebra K C]
    (f : A ⊗[K] B →ₐ[K] C) {S T : Subalgebra K B} (h : S ≤ T) :
    (f.comp (Algebra.TensorProduct.map (AlgHom.id K A) S.val)).range ≤
      (f.comp (Algebra.TensorProduct.map (AlgHom.id K A) T.val)).range := by
  rintro _ ⟨t, rfl⟩
  exact ⟨Algebra.TensorProduct.map (AlgHom.id K A) (Subalgebra.inclusion h) t, by
    induction t using TensorProduct.induction_on <;> simp_all⟩

variable {R : Type} [Ring R] [Algebra K R] (φ : M K ⊗[K] R ≃ₐ[K] R)

lemma finitePower_mono : Monotone (finitePower φ) :=
  monotone_nat_of_le_succ fun k => k.rec bot_le fun _ => rng _

lemma stepInj (S : Subalgebra K R) : Function.Injective (φ.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K (M K)) S.val)) :=
  φ.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap S.val.toLinearMap
    Subtype.val_injective)

/-- The next finite tensor power is `M_2 ⊗` the previous one. -/
noncomputable def stepEquiv (k : ℕ) : M K ⊗[K] finitePower φ k ≃ₐ[K] finitePower φ (k + 1) :=
  AlgEquiv.ofInjective _ (stepInj φ (finitePower φ k))

lemma stepEquiv_coe (k : ℕ) (m : M K) (c : finitePower φ k) :
    ((stepEquiv φ k (m ⊗ₜ[K] c) : finitePower φ (k + 1)) : R) = φ (m ⊗ₜ[K] (c : R)) := rfl

/-- `R` splits as the `k`-th finite tensor power times a copy of `R`. -/
lemma split_exists [Nontrivial R] (k : ℕ) : ∃ ψ : finitePower φ k ⊗[K] R ≃ₐ[K] R,
    ∀ c : finitePower φ k, ψ (c ⊗ₜ[K] 1) = c := by
  induction k with
  | zero =>
    refine ⟨(Algebra.TensorProduct.congr (Algebra.botEquiv K R) .refl).trans
      (Algebra.TensorProduct.lid K R), fun c => ?_⟩
    obtain ⟨l, rfl⟩ := (Algebra.botEquiv K R).symm.surjective c
    show Algebra.botEquiv K R ((Algebra.botEquiv K R).symm l) • (1 : R) = _
    rw [AlgEquiv.apply_symm_apply]
    exact (Algebra.algebraMap_eq_smul_one l).symm
  | succ k ih =>
    obtain ⟨ψ, hψ⟩ := ih
    refine ⟨(Algebra.TensorProduct.congr (stepEquiv φ k).symm .refl).trans
      ((Algebra.TensorProduct.assoc K K K (M K) (finitePower φ k) R).trans
        ((Algebra.TensorProduct.congr .refl ψ).trans φ)), fun c => ?_⟩
    obtain ⟨t, rfl⟩ := (stepEquiv φ k).surjective c
    induction t using TensorProduct.induction_on <;> simp_all [stepEquiv_coe, TensorProduct.add_tmul]

variable (K)

/-- The ambient algebra. -/
abbrev End0 := Module.End K (ℕ → K)

/-- The ambient algebra absorbs `M_2`. -/
noncomputable def ambient : M K ⊗[K] End0 K ≃ₐ[K] End0 K :=
  (Algebra.TensorProduct.comm K (M K) (End0 K)).trans
    ((matrixEquivTensor (Fin 2) K (End0 K)).symm.trans
      ((endVecAlgEquivMatrixEnd (Fin 2) K K (ℕ → K)).symm.trans
        (((LinearEquiv.curry K K (Fin 2) ℕ).symm.trans (LinearEquiv.funCongrLeft K K
          (Classical.arbitrary (ℕ ≃ Fin 2 × ℕ)))).conjAlgEquiv K)))

/-- The union of the finite tensor powers in the ambient algebra. -/
noncomputable def R0 : Subalgebra K (End0 K) := ⨆ k, finitePower (ambient K) k

lemma mem_R0 {x : End0 K} (h : x ∈ R0 K) : ∃ k, x ∈ finitePower (ambient K) k := by
  rwa [R0, ← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed
    (finitePower_mono (ambient K)).directed_le, Set.mem_iUnion] at h

theorem OMA.solution : type_of% @OMA.S_mo_408462.main := by
  intro K _
  refine ⟨?_, fun R _ _ φ hφ N _ _ _ hN e => ?_⟩
  · let ψ := (AlgEquiv.ofInjective _ (stepInj (ambient K) (R0 K))).trans
      (Subalgebra.equivOfEq _ (R0 K) (le_antisymm (by
        rintro _ ⟨t, rfl⟩
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul m s =>
          obtain ⟨k, hk⟩ := mem_R0 K s.2
          exact le_iSup (finitePower (ambient K)) (k + 1) ⟨m ⊗ₜ ⟨s, hk⟩, rfl⟩
        | add a b ha hb => rw [map_add]; exact add_mem ha hb)
        (iSup_le fun k => (finitePower_mono _ k.le_succ).trans (rng _ (le_iSup _ k)))))
    have hle : ∀ k, finitePower (ambient K) k ≤ (finitePower (R := R0 K) ψ k).map (R0 K).val := by
      intro k
      induction k with
      | zero => exact bot_le
      | succ k ih =>
        rintro _ ⟨t, rfl⟩
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul m c =>
          obtain ⟨c', hc', h⟩ := ih c.2
          exact ⟨_, ⟨m ⊗ₜ ⟨c', hc'⟩, rfl⟩, congrArg (fun x => ambient K (m ⊗ₜ x)) h⟩
        | add a b ha hb => rw [map_add]; exact add_mem ha hb
    refine ⟨R0 K, inferInstance, inferInstance, ψ, inferInstance, fun r => ?_⟩
    obtain ⟨k, hk⟩ := mem_R0 K r.2
    obtain ⟨y, hy, hyr⟩ := hle k hk
    exact ⟨k, Subtype.ext hyr ▸ hy⟩
  have : Nontrivial R := ⟨0, 1, fun h => one_ne_zero (e.injective (by
    rw [map_one, map_zero, Algebra.TensorProduct.one_def, ← h, TensorProduct.tmul_zero]))⟩
  have : Algebra.IsCentral K N := ⟨hN.le⟩
  let j := fun k => e.symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K N) (finitePower φ k).val)
  have hmono : Monotone fun k => (j k).range := fun k l h => rng _ (finitePower_mono φ h)
  refine ⟨fun k => (j k).range, hmono, fun x => ?_, fun k => ?_⟩
  · rw [← e.symm_apply_apply x]
    induction e x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul n r => exact (hφ r).imp fun k hk => ⟨n ⊗ₜ ⟨r, hk⟩, rfl⟩
    | add a b ha hb =>
      obtain ⟨k, hk⟩ := ha
      obtain ⟨l, hl⟩ := hb
      exact ⟨max k l, by
        rw [map_add]; exact add_mem (hmono (le_max_left k l) hk) (hmono (le_max_right k l) hl)⟩
  obtain ⟨ψ, hψ⟩ := split_exists φ k
  let i : N ⊗[K] finitePower φ k ≃ₐ[K] N := (Algebra.TensorProduct.congr e .refl).trans
    ((Algebra.TensorProduct.assoc K K K N R _).trans
      ((Algebra.TensorProduct.congr .refl ((Algebra.TensorProduct.comm K R _).trans ψ)).trans
        e.symm))
  have : Nontrivial (N ⊗[K] finitePower φ k) := i.toEquiv.nontrivial
  have := Algebra.IsCentral.of_algEquiv K _ _ i.symm
  let g := (Algebra.TensorProduct.assoc K K K N (finitePower φ k) R).trans
    ((Algebra.TensorProduct.congr .refl ψ).trans e.symm)
  have hg : j k = g.toAlgHom.comp includeLeft :=
    Algebra.TensorProduct.ext' fun n c => by simp [j, g, hψ]
  obtain ⟨⟨a⟩, h⟩ := splitting g (j k).range (by rw [hg])
  exact ⟨⟨a.trans i⟩, h⟩
end
