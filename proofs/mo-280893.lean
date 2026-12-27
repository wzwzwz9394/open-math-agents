import OMAStatements.S_mo_280893
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_280893
universe u v
variable {C : Type u} [Category.{v} C] {G : C}

theorem hom_ext {X Y : CosliceObj G} {f g : CosliceHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem retr {A B A' B' : CosliceObj G} {f : A ⟶ B} {g : A' ⟶ B'} (h : IsRetract f g) :
    IsRetract f.hom g.hom :=
  let ⟨_, _, _, _, a, b, c, d⟩ := h
  ⟨_, _, _, _, congrArg CosliceHom.hom a, congrArg CosliceHom.hom b, congrArg CosliceHom.hom c,
    congrArg CosliceHom.hom d⟩

theorem llp {A B X Y : CosliceObj G} {l : A ⟶ B} {r : X ⟶ Y} (h : LLP l.hom r.hom) : LLP l r :=
  fun a _ e => let ⟨k, h1, h2⟩ := h _ _ (congrArg CosliceHom.hom e)
    ⟨⟨k, by simp [← l.w, h1, a.w]⟩, hom_ext h1, hom_ext h2⟩

theorem mk0 {A : ChainCx.{u}} {n : ℕ} {z : (A.d n).ker} :
    (QuotientAddGroup.mk z : Homol A n) = 0 ↔ ∃ y, A.d (n + 1) y = z.1 :=
  QuotientAddGroup.eq_zero_iff z

end OMA_Helpers

open OMA_Helpers OMA.S_mo_280893 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_280893.main := by
  exact ⟨fun _ _ _ uniqT _ _ _ M => ⟨⟨(M.1 ·.1 ·.1), (M.2 ·.1 ·.1), (M.3 ·.1 ·.1), M.4 ∘ retr,
        M.5 ∘ retr, M.6 ∘ retr, (llp <| M.7 ·.1 ·.1 · · ·), (llp <| M.8 ·.1 ·.1 · · ·),
        fun f => let ⟨Z, i, p, h, h'⟩ := M.9 f.1
          ⟨⟨Z, _ ≫ i⟩, ⟨i, rfl⟩, ⟨p, by simp [h, f.w]⟩, hom_ext h, h'⟩,
        fun f => let ⟨Z, i, p, h, h'⟩ := M.10 f.1
          ⟨⟨Z, _ ≫ i⟩, ⟨i, rfl⟩, ⟨p, by simp [h, f.w]⟩, hom_ext h, h'⟩⟩,
      fun _ => Iff.rfl, fun _ => Iff.rfl, fun X => ⟨⟨cosliceFromInit X, rfl,
        fun g _ => hom_ext ((Category.id_comp _).symm.trans g.w)⟩,
        ⟨cosliceToTerm _ uniqT X, rfl, fun _ _ => hom_ext (uniqT _ _)⟩⟩⟩,
    fun f => ⟨fun g => ⟨QuotientGroup.lift _ g (Abelianization.commutator_subset_ker g), rfl,
        fun _ h => QuotientGroup.monoidHom_ext _ h⟩,
      ⟨MonoidHom.toMulEquiv
        (QuotientGroup.lift _ (QuotientGroup.lift _ ((QuotientGroup.mk' _).comp (QuotientGroup.mk' _))
          (Subgroup.normalClosure_le_normal (by
            rintro _ ⟨x, rfl⟩
            exact (QuotientGroup.eq_one_iff _).2 ⟨x, rfl⟩)))
          (Abelianization.commutator_subset_ker _))
        (QuotientGroup.lift _ (abMap (QuotientGroup.mk' _)) (by
          rintro _ ⟨⟨x⟩, rfl⟩
          exact congrArg QuotientGroup.mk
            ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨x, rfl⟩))))
        (by ext; rfl) (by ext; rfl)⟩⟩,
    fun _ B φ _ => ⟨fun _ => congrArg Prod.snd, fun a => ⟨(a, 0), rfl⟩,
      fun _ => ⟨fun h => ⟨_, Prod.ext h.symm rfl⟩, fun ⟨_, h⟩ => h ▸ rfl⟩, (by
        ext ⟨⟨b, hb⟩⟩
        constructor
        · intro h
          obtain ⟨⟨a', b'⟩, h⟩ := mk0.1 h
          exact ⟨QuotientAddGroup.mk ⟨a', neg_eq_zero.1 (congrArg Prod.fst h)⟩,
            QuotientAddGroup.eq.2 ⟨b', eq_neg_add_of_add_eq (congrArg Prod.snd h)⟩⟩
        · rintro ⟨⟨⟨a, ha⟩⟩, h⟩
          exact h ▸ mk0.2 ⟨(a, 0), Prod.ext (neg_eq_zero.2 ha) (add_eq_left.2 (map_zero _))⟩), (by
        ext ⟨⟨⟨a, b⟩, hb⟩⟩
        constructor
        · intro h
          obtain ⟨a', h⟩ := mk0.1 h
          refine ⟨QuotientAddGroup.mk ⟨φ.f _ a' + b, ?_⟩,
            QuotientAddGroup.eq_iff_sub_mem.2 ⟨(a', 0), Prod.ext ?_ ?_⟩⟩
          · rw [AddMonoidHom.mem_ker, map_add, φ.comm, h]
            exact congrArg Prod.snd hb
          · exact (congrArg Neg.neg h).trans (zero_sub _).symm
          · exact (add_eq_left.2 (map_zero _)).trans (add_sub_cancel_right _ b).symm
        · rintro ⟨⟨⟨c, hc⟩⟩, h⟩
          exact h ▸ mk0.2 ⟨0, map_zero _⟩), (by
        ext ⟨⟨a, ha⟩⟩
        constructor
        · intro h
          obtain ⟨b, h⟩ := mk0.1 h
          exact ⟨QuotientAddGroup.mk ⟨(a, -b), Prod.ext (neg_eq_zero.2 ha)
            (show φ.f _ a + B.d _ (-b) = 0 by rw [map_neg, h]; exact add_neg_cancel _)⟩, rfl⟩
        · rintro ⟨⟨⟨⟨a, b⟩, hb⟩⟩, h⟩
          exact h ▸ mk0.2 ⟨-b, (map_neg _ _).trans
            (neg_eq_of_add_eq_zero_left (congrArg Prod.snd hb))⟩)⟩⟩
