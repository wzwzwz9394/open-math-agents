import OMAStatements.S_mo_79784

-- Tensor automorphisms are treated through their values in End(F X); the scale character is their value on the line F T.
open CategoryTheory MonoidalCategory Functor.LaxMonoidal OMA.S_mo_79784
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_79784.main := by
  intro k _ C _ _ F _ M T p t B hp ha hn
  let E X : Aut (LaxMonoidalFunctor.of F) →* Module.End k (F.obj X) := ⟨⟨fun a => (a.hom.hom.app X).hom, rfl⟩, fun _ _ => rfl⟩
  have l (f : Module.End k (F.obj T)) z : t (f z) = t (f (t.symm 1)) * t z := by
    conv_lhs => rw [show z = t z • t.symm 1 from t.injective (by simp)]
    simp [mul_comm]
  let R : Module.End k (F.obj T) →* k := ⟨⟨fun f => t (f (t.symm 1)), t.apply_symm_apply 1⟩, fun f g => l f _⟩
  have N (a : F ⟶ F) (i : a.IsMonoidal) {X Y Z} (p : X ⊗ Y ⟶ Z) (x : F.obj X) (y : F.obj Y) :
      F.map p (μ F X Y (a.app X x ⊗ₜ[k] a.app Y y)) = a.app Z (F.map p (μ F X Y (x ⊗ₜ[k] y))) :=
    ((NatTrans.naturality_apply a p _).trans (congrArg (F.map p) (ConcreteCategory.congr_hom (i.tensor X Y) (x ⊗ₜ[k] y)))).symm
  have I (a : F ⟶ F) (i : a.IsMonoidal) (h : TensorGenerates F M) (j : a.app M = 𝟙 _) : ∀ X, a.app X = 𝟙 _ := by
    have z := (cancel_epi_id (ε F)).1 i.unit
    refine h _ j z ?_ ?_ ?_ ?_ ?_
    · exact fun X Y x y => (cancel_epi_id (μ F X Y)).1 (by simp [i.tensor, x, y])
    · exact fun X Y i _ y => (cancel_mono (F.map i)).1 (by simp [← a.naturality, y])
    · exact fun X Y i _ y => (cancel_epi (F.map i)).1 (by simp [y])
    · intro X Y Z i j s x y
      ext z
      obtain ⟨u, v, rfl⟩ := s z
      simp [NatTrans.naturality_apply, x, y]
    · intro X Y p s x
      ext u
      exact s _ _ fun v => by simpa [x, z] using N a i p u v
  let r := (LinearMap.GeneralLinearGroup.generalLinearEquiv k _).toMonoidHom.comp (E M).toHomUnits
  let c := (R.comp (E T)).toHomUnits
  have hc a (e : M ⟶ M) x : r a (F.map e x) = F.map e (r a x) := NatTrans.naturality_apply a.hom.hom e x
  have hB a x y : B (r a x) (r a y) = (c a : k) * B x y := by
    rw [hp, hp]
    exact (congrArg t (N _ a.hom.isMonoidal p x y)).trans (l _ _)
  have s : Set.range r ⊆ similitudes B := by
    rintro _ ⟨a, rfl⟩
    exact ⟨c a, hB a⟩
  refine ⟨r, c, fun _ _ => rfl, fun _ => l _, fun h => (injective_iff_map_eq_one r).2 fun a j => Aut.ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext (I _ a.hom.isMonoidal h (ModuleCat.hom_ext (LinearMap.ext fun x => congr($j x))))))), hc, hB, s, fun ⟨e, n⟩ => ⟨s, fun q => n (LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent fun v h => h.ne_zero 0 (hn.1 v fun x => ?_))⟩⟩
  let g : F.obj M ≃ₗ[k] F.obj M := .transvection (f := B v) (v := v) (ha.self_eq_zero v)
  have hg x : g x = x + B v x • v := rfl
  have ⟨a, u⟩ := q (⟨1, fun x y => by simp [hg, ha.self_eq_zero, ← ha.neg_eq v x]; ring⟩ : g ∈ similitudes B)
  have := hc a e x
  rw [u, hg, hg, map_add, map_smul, add_right_inj] at this
  simpa using (LinearIndependent.pair_iff.1 h (B v (F.map e x)) (-B v x) (by simpa [← sub_eq_add_neg, sub_eq_zero])).2
