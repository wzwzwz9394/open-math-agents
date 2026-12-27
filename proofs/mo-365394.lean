import OMAStatements.S_mo_365394

namespace OMA.P_mo_365394

open OMA.S_mo_365394 commutatorElement

/-- Perfectness passes to surjective images. -/
lemma perfect_of_surj {A B : Type} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (hA : commutator A = ⊤) : commutator B = ⊤ :=
  (@Group.IsPerfect.ofSurjective _ _ _ _ _ ⟨hA⟩ hf).1

/-- Central factors do not change a commutator. -/
lemma comm_mul {X : Type} [Group X] {x y x' y' : X} (hz : x⁻¹ * x' ∈ Subgroup.center X)
    (hw : y⁻¹ * y' ∈ Subgroup.center X) : ⁅x', y'⁆ = ⁅x, y⁆ := by
  rw [Subgroup.mem_center_iff] at hz hw
  rw [← mul_inv_cancel_left x x', ← mul_inv_cancel_left y y',
    commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_mul_comm.2 (hz _).symm,
    commutatorElement_mul_right_eq_mul_conj, commutatorElement_eq_one_iff_mul_comm.2 (hw _)]
  group

/-- The source of a universal central extension is perfect. -/
lemma perfect_source {E P : Type} [Group E] [Group P] (u : E →* P)
    (hu : IsUniversalCentralExt u) : commutator E = ⊤ := by
  obtain ⟨h, -, hh⟩ := hu.2 (E × Abelianization E) (u.comp (MonoidHom.fst _ _))
    ⟨hu.1.1.comp Prod.fst_surjective, fun x hx => Subgroup.mem_center_iff.2 fun g =>
      Prod.ext (Subgroup.mem_center_iff.1 (hu.1.2 (show u x.1 = 1 from hx)) g.1) (mul_comm _ _)⟩
  have := (hh ((MonoidHom.id E).prod 1) rfl).trans
    (hh ((MonoidHom.id E).prod Abelianization.of) rfl).symm
  rw [eq_top_iff, ← Abelianization.ker_of]
  exact fun e _ => MonoidHom.mem_ker.2 (congrArg Prod.snd (DFunLike.congr_fun this e)).symm

/-- Composite of a central extension of a perfect group with a central extension. -/
lemma comp_central {X E P : Type} [Group X] [Group E] [Group P] (u : E →* P) (ψ : X →* E)
    (hu : IsCentralExt u) (hψ : IsCentralExt ψ) (hE : commutator E = ⊤) :
    IsCentralExt (u.comp ψ) := by
  refine ⟨hu.1.comp hψ.1, fun x hx => Subgroup.mem_center_iff.2 fun y => ?_⟩
  have hx' : ψ x ∈ Subgroup.center E := hu.2 hx
  have hc : ∀ a, a⁻¹ * (x * a * x⁻¹) ∈ Subgroup.center X := fun a =>
    hψ.2 (by simp [← Subgroup.mem_center_iff.1 hx'])
  obtain ⟨c, hc', hcy⟩ : ψ y ∈ (commutator X).map ψ := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 hψ.1, ← commutator_def, hE]
    exact Subgroup.mem_top _
  rw [← Subgroup.mem_centralizer_singleton_iff, ← mul_inv_cancel_left c y]
  exact mul_mem (Subgroup.commutator_le.2 (fun a _ b _ => Subgroup.mem_centralizer_singleton_iff.2
    (mul_inv_eq_iff_eq_mul.1 ((conjugate_commutatorElement _ _ _).trans (comm_mul (hc a) (hc b)))).symm) hc')
    (Subgroup.center_le_centralizer _ (hψ.2 (by simp [hcy])))

/-- Idempotence. -/
lemma idem {E P : Type} [Group E] [Group P] (u : E →* P) (hu : IsUniversalCentralExt u) :
    IsUniversalCentralExt (MonoidHom.id E) := by
  refine ⟨⟨fun e => ⟨e, rfl⟩, MonoidHom.ker_id.trans_le bot_le⟩, fun X _ ψ hψ => ?_⟩
  obtain ⟨h, hh, hu'⟩ := hu.2 X (u.comp ψ) (comp_central u ψ hu.1 hψ (perfect_source u hu))
  exact ⟨h, (hu.2 E u hu.1).unique hh (MonoidHom.comp_id u), fun h' hh' =>
    hu' h' ((congrArg u.comp hh').trans (MonoidHom.comp_id u))⟩

end OMA.P_mo_365394

open OMA.S_mo_365394 OMA.P_mo_365394 commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_365394.main := by
  refine ⟨fun E P _ _ u hu => ⟨perfect_source u hu, perfect_of_surj u hu.1.1 (perfect_source u hu)⟩,
    fun E P _ _ u hu => idem u hu, fun E E' P _ _ _ u u' hu hu' => ?_, ?_⟩
  · obtain ⟨a, ha, h⟩ := hu.2 E' u' hu'.1
    obtain ⟨b, hb, -⟩ := hu'.2 E u hu.1
    exact ⟨a, ⟨ha, (a.toMulEquiv b
      ((hu.2 E u hu.1).unique (by simp only [← MonoidHom.comp_assoc, hb, ha]) (MonoidHom.comp_id u))
      ((hu'.2 E' u' hu'.1).unique (by simp only [← MonoidHom.comp_assoc, ha, hb])
        (MonoidHom.comp_id u'))).bijective⟩, fun e he => h e he.1⟩
  rintro K _ h2 ⟨t, ht, ht2⟩
  have hP := Matrix.SL2.commutator_eq_top ht ht2
  have hext : IsCentralExt (QuotientGroup.mk' (Subgroup.center (G K))) :=
    ⟨QuotientGroup.mk'_surjective _, (QuotientGroup.ker_mk' _).le⟩
  have hc : (-1 : G K) ∈ Subgroup.center (G K) := Subgroup.mem_center_iff.2 fun g => by simp
  have hne : (-1 : G K) ≠ 1 := fun h => h2 (by
    have := congr($h 0 0)
    simp at this
    linear_combination -this)
  refine ⟨hP, perfect_of_surj _ (QuotientGroup.mk'_surjective _) hP, hext,
    fun h => hne (Subgroup.mem_bot.1 (h ▸ hc)), fun hu => ?_⟩
  obtain ⟨s, hs, -⟩ := hu.2 _ _ hext
  have hz : ∀ x : G K, x⁻¹ * s (QuotientGroup.mk' _ x) ∈ Subgroup.center (G K) := fun x =>
    QuotientGroup.eq.1 (DFunLike.congr_fun hs _).symm
  have key : commutator (G K) ≤ (s.comp (QuotientGroup.mk' _)).eqLocus (MonoidHom.id _) :=
    Subgroup.commutator_le.2 fun a _ b _ => by
      show s (QuotientGroup.mk' _ ⁅a, b⁆) = ⁅a, b⁆
      rw [map_commutatorElement, map_commutatorElement]
      exact comm_mul (hz a) (hz b)
  have e : s (QuotientGroup.mk' _ (-1)) = -1 := key (hP.ge (Subgroup.mem_top (-1 : G K)))
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 hc, map_one] at e
  exact hne e.symm
