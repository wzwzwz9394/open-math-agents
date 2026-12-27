import OMAStatements.S_mo_339524
import Mathlib

open MulOpposite OMA.S_mo_339524 in
theorem OMA.solution : type_of% @OMA.S_mo_339524.main := by
  refine fun G F _ _ _ _ _ _ => ⟨fun P Q R _ _ _ _ _ _ f h => ⟨funext (Quot.ind fun _ => rfl),
    funext (Quot.ind fun _ => rfl), fun hf => isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp (by fun_prop)),
    Quot.ind fun _ => rfl, ?_⟩, fun P _ _ _ => ⟨⟨⟨Quotient.lift (fun a => (a.1.1, a.1.2 • a.2)) ?_,
    fun a => cls G ((a.1, 1), a.2),
    Quot.ind fun a => (Quot.sound ⟨a.1.2, Prod.ext rfl (one_mul _).symm, rfl⟩).symm,
    fun _ => Prod.ext rfl (one_smul _ _)⟩, continuous_quot_lift _ (by fun_prop),
    continuous_quot_mk.comp (by fun_prop)⟩, fun _ _ _ => rfl,
    Quot.ind fun _ => Quot.sound ⟨_, rfl, rfl⟩,
    isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp
      (by fun_prop : Continuous fun a : (P × G) × F => (op a.1.2 • a.1.1, a.2))),
    isQuotientMap_quot_mk, fun Z _ k hk hb => ⟨Quotient.lift k ?_, ⟨hk.quotient_lift _, fun _ => rfl⟩,
    fun l h => funext (Quot.ind h.2)⟩⟩⟩
  · have r : ∀ {X : Type} [MulAction Gᵐᵒᵖ X] {p : X} (v : Assoc G X F), proj v = pt G p →
        ∃ x, v = cls G (p, x) := by
      rintro X _ p ⟨q, x⟩ h
      obtain ⟨g, rfl⟩ := Quotient.exact h
      exact ⟨_, Quot.sound ⟨g.unop, rfl, rfl⟩⟩
    rintro hfree ⟨p⟩ w hw
    obtain ⟨x, rfl⟩ := r w hw
    refine ⟨cls G (p, x), ⟨rfl, rfl⟩, ?_⟩
    rintro v ⟨hv1, hv2⟩
    obtain ⟨y, rfl⟩ := r v hv1
    obtain ⟨g, h1, rfl⟩ := Quotient.exact hv2
    rw [hfree g _ h1.symm, one_smul]
  · rintro ⟨a, x⟩ ⟨b, y⟩ ⟨g, h1, h2⟩
    simp only at h1 h2
    subst h1 h2
    exact Prod.ext rfl (mul_smul _ _ _)
  · rintro ⟨p, x⟩ ⟨q, y⟩ ⟨g, h1, h2⟩
    simp_all
