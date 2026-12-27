import OMAReductions.R_mo_286253_R1

-- Reduction mo-286253.R1.H1.R1 of step mo-286253.R1.H1
-- Credit: @qixingyiguan

namespace OMA.R_mo_286253_R1_H1_R1

open Cardinal OMA.S_mo_286253

/-- Pure order theory, independent of the space and the ideal.
Pull back the order of the first uncountable ordinal along an injection. -/
def H1 : Prop :=
  ∀ α : Type, #α ≤ ℵ_ 1 →
    ∃ r : α → α → Prop, IsWellOrder α r ∧ ∀ a, Set.Countable {b | r b a}

/-- The remaining range where neither countable predecessor unions nor
the partition into singletons automatically suffice. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
    ∀ I : Set (Set X), IsBorelSigmaIdeal I →
      ∀ C : Set (Set X), ℵ_ 1 < #C → #C < #X →
        (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) → ⋃₀ C = Set.univ →
        ∃ D : Set (Set X), #D ≤ #C ∧ (∀ A ∈ D, MeasurableSet A ∧ A ∈ I) ∧
          D.PairwiseDisjoint id ∧ ⋃₀ D = Set.univ

theorem main : H1 → H2 → OMA.R_mo_286253_R1.H1 := by
  intro hord hmid X _ _ _ _ I hi C hm hc
  have down := hi.2.1
  by_cases hlarge : #X ≤ #C
  · refine ⟨Set.range (fun x : X => ({x} : Set X)), mk_range_le.trans hlarge, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      have hx : x ∈ ⋃₀ C := by rw [hc]; trivial
      obtain ⟨A, ha, hxa⟩ := hx
      exact ⟨isClosed_singleton.measurableSet,
        down {x} A (Set.singleton_subset_iff.mpr hxa) (hm A ha).2⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
      simp only [Function.onFun, id_eq, Set.disjoint_singleton]
      rintro rfl
      exact hne rfl
    · exact Set.eq_univ_of_forall fun x => ⟨{x}, ⟨x, rfl⟩, rfl⟩
  by_cases hsmall : #C ≤ ℵ_ 1
  · obtain ⟨r, wo, hs⟩ := hord C hsmall
    let piece (a : C) := a.val \ ⋃ b ∈ {b : C | r b a}, b.val
    have excl {a b : C} (hab : r a b) {x : X} (hx : x ∈ piece b) : x ∉ a.val :=
      fun h => hx.2 (Set.mem_iUnion₂.mpr ⟨a, hab, h⟩)
    refine ⟨Set.range piece, mk_range_le, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      have hu : MeasurableSet (⋃ b ∈ {b : C | r b a}, b.val) :=
        MeasurableSet.biUnion (hs a) (fun b _ => (hm b.val b.property).1)
      exact ⟨(hm a.val a.property).1.diff hu,
        down _ a.val (fun _ hx => hx.1) (hm a.val a.property).2⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      rcases trichotomous_of r a b with hab | hab | hba
      · exact excl hab hy hx.1
      · exact hne (congrArg piece hab)
      · exact excl hba hx hy.1
    · refine Set.eq_univ_of_forall fun x => ?_
      have hx : x ∈ ⋃₀ C := by rw [hc]; trivial
      obtain ⟨A, ha, hxa⟩ := hx
      let S := {a : C | x ∈ a.val}
      have hn : S.Nonempty := ⟨⟨A, ha⟩, hxa⟩
      let a := wo.wf.min S hn
      refine ⟨piece a, ⟨a, rfl⟩, wo.wf.min_mem S hn, ?_⟩
      intro h
      obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp h
      exact wo.wf.not_lt_min S (show b ∈ S from hxb) hb
  exact hmid X I hi C (lt_of_not_ge hsmall) (lt_of_not_ge hlarge) hm hc

end OMA.R_mo_286253_R1_H1_R1
