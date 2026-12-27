import OMAStatements.S_mo_424147
import Mathlib

open TensorProduct

namespace P424147
open OMA.S_mo_424147 AddMonoidAlgebra

abbrev G : Type := Fin 1 → ℤ
abbrev R : Type := LaurentRing 4 1

noncomputable def e1 : G := fun _ => 1
noncomputable def X : R := single e1 1

noncomputable def phi (M₀ : Type) [AddCommGroup M₀] [Module (ZMod 4) M₀] :
    R ⊗[ZMod 4] M₀ ≃ₗ[ZMod 4] (G →₀ M₀) :=
  (LinearEquiv.rTensor M₀ (coeffLinearEquiv (ZMod 4))) ≪≫ₗ finsuppScalarLeft (ZMod 4) M₀ G

lemma phi_tmul (M₀ : Type) [AddCommGroup M₀] [Module (ZMod 4) M₀] (r : R) (m : M₀) (g : G) :
    phi M₀ (r ⊗ₜ m) g = r.coeff g • m := by
  simp [phi]

lemma phi_X (M₀ : Type) [AddCommGroup M₀] [Module (ZMod 4) M₀] (t : R ⊗[ZMod 4] M₀) (g : G) :
    phi M₀ (X • t) g = phi M₀ t (-e1 + g) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r m =>
    rw [TensorProduct.smul_tmul', phi_tmul, phi_tmul, smul_eq_mul, X, coeff_single_mul_apply,
      one_mul]
  | add a b ha hb => simp only [smul_add, map_add, Finsupp.add_apply, ha, hb]

lemma key (M₀ : Type) [AddCommGroup M₀] [Module (ZMod 4) M₀] (t n : R ⊗[ZMod 4] M₀)
    (h : X • t - t = 2 • n) : ∃ k, t = 2 • k := by
  set F := phi M₀ t with hFdef
  have hF : ∀ g, F (-e1 + g) - F g = 2 • phi M₀ n g := by
    intro g
    have := congrArg (fun z => phi M₀ z g) h
    simpa [map_sub, map_nsmul, phi_X, hFdef] using this
  have hall : ∀ g, ∃ z, F g = 2 • z := by
    intro g
    have step : ∀ j : ℕ, (∃ z, F (g - j • e1) = 2 • z) → ∃ z, F g = 2 • z := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rintro ⟨z, hz⟩
        apply ih
        have h1 := hF (g - j • e1)
        have h2 : -e1 + (g - j • e1) = g - (j + 1) • e1 := by rw [add_smul, one_smul]; abel
        rw [h2, hz] at h1
        refine ⟨z - phi M₀ n (g - j • e1), ?_⟩
        rw [smul_sub, ← h1]
        abel
    have hinj : Function.Injective fun j : ℕ => g - j • e1 := by
      intro j j' hjj
      have := congrFun hjj 0
      simpa [e1] using this
    have hinf : (Set.range fun j : ℕ => g - j • e1).Infinite := Set.infinite_range_of_injective hinj
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hinf.exists_notMem_finset F.support
    exact step j ⟨0, by simpa using hj⟩
  classical
  let K : G →₀ M₀ := Finsupp.onFinset F.support
    (fun g => if F g = 0 then 0 else (hall g).choose)
    (by
      intro g hg
      rw [Finsupp.mem_support_iff]
      intro h0
      simp [h0] at hg)
  refine ⟨(phi M₀).symm K, ?_⟩
  apply (phi M₀).injective
  rw [map_nsmul, LinearEquiv.apply_symm_apply]
  ext g
  simp only [K, Finsupp.smul_apply, Finsupp.onFinset_apply]
  split_ifs with h0
  · rw [← hFdef, h0, smul_zero]
  · exact (hall g).choose_spec

lemma ann2 (b : R) (hb : b + b = 0) : ∃ w, b = w + w := by
  let h : ZMod 4 → ZMod 4 := fun c => ((c.val / 2 : ℕ) : ZMod 4)
  have h0 : h 0 = 0 := by decide
  refine ⟨ofCoeff (Finsupp.mapRange h h0 b.coeff), ?_⟩
  have hc : ∀ c : ZMod 4, c + c = 0 → c = h c + h c := by decide
  ext g
  rw [coeff_add, Finsupp.add_apply, coeff_ofCoeff, Finsupp.mapRange_apply]
  apply hc
  have := congrArg (fun z : R => z.coeff g) hb
  simpa [coeff_add] using this

noncomputable abbrev I : Submodule R R := Submodule.span R {(2 : R)}
abbrev Aq : Type := R ⧸ I

noncomputable abbrev N : Submodule R (R × R) := Submodule.span R {((2 : R), (0 : R)), (X - 1, -2)}
abbrev B : Type := (R × R) ⧸ N

noncomputable def f : Aq →ₗ[R] B :=
  I.liftQ (N.mkQ.comp (LinearMap.inl R R R)) (by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.inl_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (by simp))

noncomputable def g : B →ₗ[R] Aq :=
  N.liftQ (I.mkQ.comp (LinearMap.snd R R R)) (by
    rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.snd_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨Submodule.zero_mem _, ?_⟩
    exact Submodule.neg_mem _ (Submodule.subset_span (by simp)))

lemma f_inj : Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  simp only [f, Submodule.liftQ_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.inl_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
  rw [Submodule.Quotient.mk_eq_zero]
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp ha
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq, mul_zero] at hab
  obtain ⟨w, rfl⟩ := ann2 b (by linear_combination -hab.2)
  rw [Submodule.mem_span_singleton]
  refine ⟨a + w * (X - 1), ?_⟩
  rw [← hab.1, smul_eq_mul]
  ring

lemma g_surj : Function.Surjective g := by
  intro c
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨Submodule.Quotient.mk (0, s), rfl⟩

lemma exact_fg : LinearMap.range f = LinearMap.ker g := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl
  · intro b hb
    obtain ⟨⟨r, s⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [LinearMap.mem_ker] at hb
    change Submodule.Quotient.mk s = (0 : Aq) at hb
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hb
    obtain ⟨t, rfl⟩ := hb
    refine ⟨Submodule.Quotient.mk (r + t * (X - 1)), ?_⟩
    change Submodule.Quotient.mk ((r + t * (X - 1)), (0 : R)) = (Submodule.Quotient.mk (r, t • 2) : B)
    rw [Submodule.Quotient.eq]
    have : ((r + t * (X - 1)), (0 : R)) - (r, t • (2 : R)) = t • (X - 1, -2) := by
      ext <;> simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma qfA : QuasiFree 4 1 Aq := by
  let J : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
  have hJ : J.map (algebraMap (ZMod 4) R) = I := by
    rw [Ideal.map_span, Set.image_singleton, map_ofNat]
  refine ⟨ZMod 4 ⧸ J, inferInstance, inferInstance, ⟨?_⟩⟩
  exact (Submodule.quotEquivOfEq _ _ hJ.symm).trans
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R J).toLinearEquiv

noncomputable def eps : R →+* ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).comp
    (AddMonoidAlgebra.lift (ZMod 4) (ZMod 4) G 1).toRingHom

lemma not_qfB : ¬ QuasiFree 4 1 B := by
  rintro ⟨M₀, i1, i2, ⟨e⟩⟩
  let a : B := Submodule.Quotient.mk (1, 0)
  let c : B := Submodule.Quotient.mk (0, 1)
  have hrel : X • a - a = 2 • c := by
    rw [← sub_eq_zero]
    simp only [a, c, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    have : X • ((1 : R), (0 : R)) - (1, 0) - 2 • (0, 1) = (X - 1, -2) := by
      ext <;> simp
    rw [this]
    exact Submodule.subset_span (by simp)
  have ha : ∀ b : B, a ≠ 2 • b := by
    intro b hab
    let Jd : Submodule R R := Submodule.span R {(2 : R), X - 1}
    let θ : B →ₗ[R] R ⧸ Jd := N.liftQ (Jd.mkQ.comp (LinearMap.fst R R R)) (by
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.fst_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩)
    have h1 := congrArg θ hab
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (θ b)
    rw [map_nsmul, ← hr] at h1
    change Submodule.Quotient.mk (1 : R) = Submodule.Quotient.mk (2 • r) at h1
    rw [Submodule.Quotient.eq] at h1
    have hle : (Jd : Ideal R) ≤ RingHom.ker eps := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      constructor
      · rw [map_ofNat]; rfl
      · simp [eps, X, lift_single]
    have h2 := hle h1
    rw [RingHom.mem_ker, map_sub, map_one, map_nsmul] at h2
    revert h2
    generalize eps r = z
    revert z
    decide
  obtain ⟨k, hk⟩ := key M₀ (e a) (e c) (by rw [← map_smul, ← map_sub, ← map_nsmul, hrel])
  apply ha (e.symm k)
  apply e.injective
  rw [map_nsmul, LinearEquiv.apply_symm_apply, hk]

end P424147

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424147.main) := by
  intro h
  exact P424147.not_qfB
    ((h 4 1 (by norm_num) P424147.Aq P424147.B P424147.Aq P424147.f P424147.g P424147.f_inj
      P424147.g_surj P424147.exact_fg P424147.qfA).mp P424147.qfA)
