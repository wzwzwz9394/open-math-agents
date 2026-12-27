import OMAReductions.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private lemma map_derivedSeries_le_succ {H : Type} [Group H] (k : ℕ) :
    (derivedSeries (derivedSeries H 1) k).map (derivedSeries H 1).subtype ≤
      derivedSeries H (k + 1) := by
  induction k with
  | zero =>
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  | succ k ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

private lemma fg_of_derivedSeries_eq_bot {G : Type} [Group G]
    (hab : ∀ S : Subgroup G, Group.FG (Abelianization S)) :
    ∀ (n : ℕ) (S : Subgroup G), derivedSeries S n = ⊥ → S.FG := by
  intro n
  induction n with
  | zero =>
    intro S h0
    refine ⟨∅, ?_⟩
    apply le_antisymm
    · simp
    · intro x hx
      have hmem : (⟨x, hx⟩ : S) ∈ (⊤ : Subgroup S) := trivial
      rw [← derivedSeries_zero S, h0, Subgroup.mem_bot] at hmem
      have hx1 : x = 1 := congrArg Subtype.val hmem
      rw [hx1]
      exact Subgroup.one_mem _
  | succ n ih =>
    intro S hsucc
    classical
    let C : Subgroup S := derivedSeries S 1
    let C' : Subgroup G := C.map S.subtype
    have hC_bot : derivedSeries C n = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hmap : (x : S) ∈ (derivedSeries C n).map C.subtype := ⟨x, hx, rfl⟩
      have hle := map_derivedSeries_le_succ (H := S) n hmap
      rw [hsucc, Subgroup.mem_bot] at hle
      exact Subgroup.mem_bot.mpr (Subtype.ext hle)
    let e : C ≃* C' := Subgroup.equivMapOfInjective C S.subtype S.subtype_injective
    have hC'_bot : derivedSeries C' n = ⊥ := by
      have hm := map_derivedSeries_eq (f := (e : C →* C')) e.surjective n
      rw [← hm, hC_bot, Subgroup.map_bot]
    have hC'_fg : C'.FG := ih C' hC'_bot
    rcases hC'_fg with ⟨cG, hcG⟩
    rcases hab S with ⟨t, ht⟩
    have hsurj : Function.Surjective (Abelianization.of : S →* Abelianization S) :=
      fun x => Quot.inductionOn x fun a => ⟨a, Abelianization.mk_eq_of a⟩
    choose lift hlift using hsurj
    let tS : Finset S := t.image lift
    let tG : Finset G := tS.image Subtype.val
    refine ⟨tG ∪ cG, ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx
      rcases hx with hx | hx
      · rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact y.2
      · have hxC' : x ∈ C' := by
          rw [← hcG]
          exact Subgroup.subset_closure hx
        rcases hxC' with ⟨y, _, rfl⟩
        exact y.2
    · intro x hx
      let s : S := ⟨x, hx⟩
      have hs_ab : Abelianization.of s ∈ Subgroup.closure (t : Set (Abelianization S)) := by
        rw [ht]
        trivial
      have hmap_eq :
          (Subgroup.closure (tS : Set S)).map (Abelianization.of : S →* Abelianization S) =
            Subgroup.closure (t : Set (Abelianization S)) := by
        rw [MonoidHom.map_closure]
        congr 1
        ext a
        simp only [tS, Finset.coe_image, Set.mem_image, Finset.mem_coe]
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          rwa [hlift b]
        · intro ha
          exact ⟨lift a, ⟨a, ha, rfl⟩, hlift a⟩
      rw [← hmap_eq] at hs_ab
      rcases hs_ab with ⟨u, hu, hus⟩
      have hker : u⁻¹ * s ∈ (Abelianization.of : S →* Abelianization S).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hus, inv_mul_cancel]
      rw [Abelianization.ker_of, ← derivedSeries_one] at hker
      have hdiff : (u⁻¹ * s : S).1 ∈ Subgroup.closure ((tG ∪ cG : Finset G) : Set G) := by
        have hmemC' : (u⁻¹ * s : S).1 ∈ C' := ⟨u⁻¹ * s, hker, rfl⟩
        rw [← hcG] at hmemC'
        exact Subgroup.closure_mono (by simp) hmemC'
      have hu_mem : (u : G) ∈ Subgroup.closure ((tG ∪ cG : Finset G) : Set G) := by
        have hmap_u : (u : G) ∈ (Subgroup.closure (tS : Set S)).map S.subtype := ⟨u, hu, rfl⟩
        rw [MonoidHom.map_closure] at hmap_u
        refine Subgroup.closure_mono ?_ hmap_u
        intro z hz
        simp only [tG, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
          Finset.mem_coe] at hz ⊢
        left
        rcases hz with ⟨y, hy, rfl⟩
        exact ⟨y, hy, rfl⟩
      have hx_eq : x = (u : G) * (u⁻¹ * s : S).1 := by
        change (s : G) = (u : G) * ((u : G)⁻¹ * (s : G))
        group
      rw [hx_eq]
      exact Subgroup.mul_mem _ hu_mem hdiff

end OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro G _ hab S hsolv
  rcases hsolv.solvable with ⟨n, hn⟩
  exact OMA.P_mo_474516_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.fg_of_derivedSeries_eq_bot hab n S hn
