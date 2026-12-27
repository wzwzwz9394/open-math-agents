import OMAStatements.S_mo_332455
import Mathlib

section
open OMA.S_mo_332455

private abbrev mkL.{u} {S : Submonoid ℕ} {A : Type u} [AddCommGroup A] (p : A × S) : LocGrp S A :=
  Quot.mk _ p

private theorem hsmul_mk.{u} {S : Submonoid ℕ} {A : Type u} [AddCommGroup A] (n : ℕ) (p : A × S) :
    n • mkL p = mkL (n • p.1, p.2) :=
  (map_nsmul (AddMonoidHom.mk' (fun a : A => mkL (a, p.2)) fun a b =>
    Quotient.sound ⟨1, by simp [smul_add, smul_smul]⟩) n p.1).symm

private theorem hcomp.{u, v} {S : Submonoid ℕ} {A : Type u} {Z : Type v} [AddCommGroup A]
    [AddCommGroup Z] (g : LocGrp S A →+ Z) (p : A × S) :
    p.2.1 • g (mkL p) = g.comp (locMap S A) p.1 := by
  rw [← map_nsmul, hsmul_mk]; exact congrArg g (Quotient.sound ⟨1, by simp⟩)

private theorem hloc_is_local.{u} (S : Submonoid ℕ) (A : Type u) [AddCommGroup A] :
    IsSLocal S (LocGrp S A) := fun s hs =>
  ⟨by
    rintro ⟨p⟩ ⟨q⟩ h
    obtain ⟨t, ht⟩ := Quotient.exact ((hsmul_mk s p).symm.trans (h.trans (hsmul_mk s q)))
    exact Quotient.sound ⟨t * ⟨s, hs⟩, by
      simpa [smul_sub, smul_smul, mul_assoc, mul_comm, mul_left_comm] using ht⟩,
  by
    rintro ⟨p⟩
    exact ⟨mkL (p.1, p.2 * ⟨s, hs⟩), (hsmul_mk s _).trans (Quotient.sound ⟨1, by simp [smul_smul]⟩)⟩⟩

private theorem hbij.{u} {S : Submonoid ℕ} {A : Type u} [AddCommGroup A] (hA : IsSLocal S A) :
    Function.Bijective (locMap S A) :=
  ⟨fun a b h => by
    obtain ⟨t, ht⟩ := Quotient.exact h
    exact (hA _ t.2).1 (by simpa [smul_sub, sub_eq_zero] using ht),
  by
    rintro ⟨p⟩
    obtain ⟨a, ha⟩ := (hA _ p.2.2).2 p.1
    exact ⟨a, Quotient.sound ⟨1, by simp [← ha]⟩⟩⟩

private theorem huniq.{u, v} {S : Submonoid ℕ} {A : Type u} {Z : Type v} [AddCommGroup A]
    [AddCommGroup Z] (hZ : IsSLocal S Z) {g g' : LocGrp S A →+ Z}
    (h : g.comp (locMap S A) = g'.comp (locMap S A)) : g = g' := by
  ext ⟨p⟩
  apply (hZ _ p.2.2).1
  simp only [hcomp, h]

private theorem hlift_uniq.{u, v} {S : Submonoid ℕ} {A : Type u} {Z : Type v}
    [AddCommGroup A] [AddCommGroup Z] (hZ : IsSLocal S Z) (f : A →+ Z) :
    ∃! g : LocGrp S A →+ Z, g.comp (locMap S A) = f := by
  let e := AddEquiv.ofBijective _ (hbij hZ)
  have h : (e.symm.toAddMonoidHom.comp (AddMonoidHom.mk' (Quotient.map (Prod.map f id) fun p q ⟨t, ht⟩ =>
        ⟨t, by simpa using congrArg f ht⟩) (by
          rintro ⟨p⟩ ⟨q⟩; exact Quotient.sound ⟨1, by simp⟩) :
        LocGrp S A →+ LocGrp S Z)).comp (locMap S A) = f := by
    ext a; exact e.symm_apply_apply (f a)
  exact ⟨_, h, fun g hg => huniq hZ (hg.trans h.symm)⟩

theorem OMA.solution : type_of% @OMA.S_mo_332455.main := by
  refine ⟨fun S A _ => ⟨hloc_is_local S A, fun _ _ => hlift_uniq, ⟨hbij, fun h s hs =>
    (h.of_comp_iff' _).1 (by simpa [Function.comp_def] using (hloc_is_local S A s hs).comp h)⟩,
    ⟨(AddEquiv.ofBijective _ (hbij (hloc_is_local S A))).symm⟩⟩,
    fun S A B _ _ f => hlift_uniq (hloc_is_local S B) _, fun S A B _ _ htor hB f => ?_, ?_⟩
  · ext a
    obtain ⟨s, hs, h⟩ := htor a
    exact (hB s hs).1 (by simp [← map_nsmul, h])
  · have hQ : IsSLocal posSubmonoid ℚ := fun s hs => by
      simpa using mulLeft_bijective₀ (s : ℚ) (Nat.cast_ne_zero.2 hs.ne')
    obtain ⟨g, hg, -⟩ := hlift_uniq hQ (Int.castAddHom ℚ)
    have H (p : ℤ × posSubmonoid) : g (mkL p) = p.1 / p.2.1 :=
      (eq_div_iff (by simp [Nat.ne_of_gt p.2.2])).2 (by simpa [hg, mul_comm] using hcomp g p)
    refine ⟨AddEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).2 ?_,
      fun q => ⟨mkL (q.num, ⟨q.den, q.pos⟩), (H _).trans q.num_div_den⟩⟩⟩
    rintro ⟨p⟩ h
    exact Quotient.sound ⟨1, by simpa [h, hg] using (hcomp g p).symm⟩

end
