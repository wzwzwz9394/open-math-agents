import OMAStatements.S_mo_420005
import Mathlib

section
open CategoryTheory OMA.S_mo_420005

lemma oneHom_comp_congr {C : OneHomCat Ob} {a b c d p q} : a = b → c = d → C.comp a c p = C.comp b d q := by
  rintro rfl rfl; rfl

theorem OMA.solution : type_of% @OMA.S_mo_420005.main := by
  and_intros
  · intro ObC ObD C D
    let := toCategory C
    let := toCategory D
    have k : ∀ (F : ObC ⥤ ObD) {A B : ObC} (f : A ⟶ B), (F.map ⟨f.1, rfl, rfl⟩).1 = (F.map f).1 := by
      rintro F _ _ ⟨f, rfl, rfl⟩; rfl
    exact ⟨⟨fun F => ⟨F.F0, fun f => ⟨F.F1 f.1, by simp [F.map_src, F.map_tgt, f.2]⟩,
        fun X => Subtype.ext (F.map_id X), fun _ _ => Subtype.ext (F.map_comp ..)⟩,
      fun F => ⟨F.obj, fun f => (F.map ⟨f, rfl, rfl⟩).1, fun _ => (F.map _).2.1, fun _ => (F.map _).2.2,
        fun X => (k F (𝟙 X)).trans (Subtype.ext_iff.1 (F.map_id X)),
        fun f g h => (k F (⟨f, rfl, rfl⟩ ≫ ⟨g, h.symm, rfl⟩)).trans
          ((Subtype.ext_iff.1 (F.map_comp ..)).trans (oneHom_comp_congr rfl (k F _).symm))⟩,
      fun _ => rfl, fun F => Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Subtype.ext (k F f))⟩⟩
  · intro _ _ C D _ _
    let := toCategory C
    let := toCategory D
    exact ⟨⟨fun α => ⟨fun X => ⟨_, α.app_src X, α.app_tgt X⟩, by
        rintro _ _ ⟨f, rfl, rfl⟩; exact Subtype.ext (α.nat f)⟩,
      fun η => ⟨fun X => (η.app X).1, fun X => (η.app X).2.1, fun X => (η.app X).2.2,
        fun f => Subtype.ext_iff.1 (η.naturality ⟨f, rfl, rfl⟩)⟩, fun _ => rfl, fun _ => rfl⟩⟩
  · intro _ _ _ _ _ E _ _ _ F₂ _ _ _ β₁ α₂ _
    show OneHomNatTrans.mk _ _ _ _ = ⟨_, _, _, _⟩
    congr 1
    funext X
    have := α₂.nat (β₁.app X)
    simp [β₁.app_tgt, β₁.app_src] at this
    exact (oneHom_comp_congr (F₂.map_comp ..) rfl).trans ((E.assoc ..).trans
      ((oneHom_comp_congr rfl ((E.assoc ..).symm.trans ((oneHom_comp_congr this rfl).trans
        (E.assoc ..)))).trans (E.assoc ..).symm))
  · intro _ _ X Y
    exact ⟨⟨fun ⟨⟨A, B, f⟩, h, h'⟩ => h' ▸ h ▸ f, fun g => ⟨⟨X, Y, g⟩, rfl, rfl⟩,
      by rintro ⟨_, rfl, rfl⟩; rfl, fun _ => rfl⟩⟩

end
