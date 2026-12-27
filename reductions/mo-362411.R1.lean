import OMAStatements.S_mo_362411

namespace OMA.R_mo_362411_R1

open OMA.S_mo_362411

/-- There is an infinite periodic amenable group satisfying the maximal condition on subgroups. -/
def H1 : Prop :=
  ∃ (G : Type) (_ : Group G), Infinite G ∧ IsMulTorsion G ∧ IsAmenableGroup G ∧
    ∀ K : Subgroup G, K.FG

/-- An elementary amenable group satisfying the maximal condition is virtually solvable.
This is the consequence of the virtually polycyclic theorem needed here. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], IsElementaryAmenable G → (∀ K : Subgroup G, K.FG) →
    ∃ S : Subgroup G, S.FiniteIndex ∧ Group.IsSolvable S

section

private theorem finiteDerivedStep {G : Type} [Group G] (ht : IsMulTorsion G) (n : ℕ)
    [Group.FG (derivedSeries G n)] (hnext : Finite (derivedSeries G (n + 1))) :
    Finite (derivedSeries G n) := by
  let D := derivedSeries G n
  let q : D →* Abelianization D := Abelianization.of
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective (commutator D)
  let : Group.FG (Abelianization D) := Group.fg_of_surjective hsurj
  let : Finite (Abelianization D) :=
    CommGroup.finite_of_fg_isMulTorsion (Abelianization D)
      (IsMulTorsion.of_surjective hsurj (ht.subgroup D))
  have hmap : q.ker.map D.subtype = derivedSeries G (n + 1) := by
    change (Abelianization.of (G := D)).ker.map D.subtype = _
    rw [Abelianization.ker_of, map_commutator_eq, Subgroup.range_subtype, derivedSeries_succ]
  have hker : Finite q.ker := Finite.of_equiv (derivedSeries G (n + 1))
    ((q.ker.equivMapOfInjective D.subtype D.subtype_injective).trans
      (MulEquiv.subgroupCongr hmap)).symm
  exact q.finite_iff_finite_ker_range.mpr ⟨hker, Finite.of_injective Subtype.val Subtype.val_injective⟩

private theorem finiteSolvableTorsion {G : Type} [Group G] (ht : IsMulTorsion G)
    (hfg : ∀ K : Subgroup G, K.FG) (hs : Group.IsSolvable G) : Finite G := by
  obtain ⟨n, hn⟩ := hs.solvable
  have descend : ∀ k : ℕ, Finite (derivedSeries G k) → Finite (derivedSeries G 0) := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
        intro hnext
        let : Group.FG (derivedSeries G k) := (Group.fg_iff_subgroup_fg _).mpr (hfg _)
        exact ih (finiteDerivedStep ht k hnext)
  have last : Finite (derivedSeries G n) := by rw [hn]; infer_instance
  have first := descend n last
  rw [derivedSeries_zero] at first
  exact Finite.of_equiv (⊤ : Subgroup G) Subgroup.topEquiv.toEquiv

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_362411.main := by
  intro h1 h2
  obtain ⟨G, gG, hinf, ht, hamen, hfg⟩ := h1
  refine ⟨G, gG, hamen, hfg, ?_⟩
  intro hea
  obtain ⟨S, hindex, hsol⟩ := h2 G hea hfg
  have hfgS (K : Subgroup S) : K.FG := by
    let e := K.equivMapOfInjective S.subtype S.subtype_injective
    let : Group.FG (K.map S.subtype) := (Group.fg_iff_subgroup_fg _).mpr (hfg _)
    exact (Group.fg_iff_subgroup_fg K).mp
      (Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)
  have hfinS : Finite S := finiteSolvableTorsion (ht.subgroup S) hfgS hsol
  exact not_finite_iff_infinite.mpr hinf
    ((S.finite_iff_finite_and_finiteIndex).mpr ⟨hfinS, hindex⟩)

end OMA.R_mo_362411_R1
