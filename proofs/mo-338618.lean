import OMAStatements.S_mo_338618
import Mathlib

open CategoryTheory Opposite OMA.S_mo_338618 in
theorem OMA.solution : type_of% @OMA.S_mo_338618.main := by
  have hcomp_apply : ∀ {C : Type _} [Category C] (F : Cᵒᵖ ⥤ Type _) {A B D : C}
      (f : A ⟶ B) (g : B ⟶ D) x,
      F.map f.op (F.map g.op x) = F.map (f ≫ g).op x := by
    intros; simp
  refine ⟨?h1, fun F _ U P R hR =>
    let e : CechSec F U P ≃ HyperSec F U P R := Equiv.subtypeEquivRight fun s =>
      ⟨fun h i j k => by simp [h], fun h i j => (hR i j).1 <| Subtype.ext <| by
        funext Y f ⟨k, g, hg⟩
        subst hg
        simpa using congrArg (F.map g.op ·) (h i j k)⟩
    ⟨⟨e⟩, (?h1 F U P).trans (e.comp_bijective _).symm⟩,
    fun F X => Function.bijective_iff_has_inverse.2 ⟨fun m => m.1 (𝟙 X) trivial, fun x => by simp,
      fun m => Subtype.ext <| by
        funext Y f _
        dsimp only
        simpa only [Category.comp_id] using m.2 (𝟙 X) trivial f⟩⟩
  intro C _ F X U P
  have hm : ∀ (m : MatchingFamily F (genSieve U)) {Y} {f g : Y ⟶ X} hf hg,
      f = g → m.1 f hf = m.1 g hg := by
    rintro m Y f g hf hg rfl; rfl
  have hv : ∀ (c : CechSec F U P) {Y i j} (g : Y ⟶ U.obj i) (g' : Y ⟶ U.obj j),
      g ≫ U.map i = g' ≫ U.map j → F.map g.op (c.1 i) = F.map g'.op (c.1 j) := by
    intro c Y i j g g' h
    obtain ⟨t, rfl, rfl⟩ := (P.univ i j g g' h).exists
    simp [c.2]
  have hc : ∀ {Y} {f : Y ⟶ X} (hf : (genSieve U).mem f),
      (Exists.choose_spec hf).choose ≫ U.map (Exists.choose hf) = f :=
    fun hf => (Exists.choose_spec hf).choose_spec
  let e : MatchingFamily F (genSieve U) ≃ CechSec F U P :=
    ⟨fun m => ⟨fun i => m.1 (U.map i) ⟨i, 𝟙 _, Category.id_comp _⟩, fun i j =>
        (m.2 _ _ _).trans <| (hm m _ _ (P.comm i j)).trans (m.2 _ _ _).symm⟩,
      fun c => ⟨fun f hf => F.map (Exists.choose_spec hf).choose.op (c.1 (Exists.choose hf)),
        fun f hf k => (hcomp_apply F _ _ _).trans (hv c _ _ (by rw [Category.assoc, hc, hc]))⟩,
      fun m => Subtype.ext <| by
        funext Y f hf; exact (m.2 _ _ _).trans (hm m _ _ (hc hf)),
      fun c => Subtype.ext <| funext fun i =>
        (hv c _ (𝟙 _) (by rw [Category.id_comp]; exact hc _)).trans (by simp)⟩
  exact (e.comp_bijective _).symm
