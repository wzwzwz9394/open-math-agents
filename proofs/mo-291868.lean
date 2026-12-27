import OMAStatements.S_mo_291868

-- Problem: mo-291868
-- Upstream: formal-conjectures statements/mo-291868.lean:0 (declaration OMA.S_mo_291868.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/291868 (nicolas bourbaki)
-- The two problems are drawn from Yalçın, arXiv:1412.3141 §1.
-- Crux: separate x from g x for each nonidentity g before shrinking
-- the patch simultaneously. Compactness makes the family finite.

open OMA.S_mo_291868

namespace SpherePatches

theorem criterion (G : Type) [Group G] [Finite G] (k : ℕ) :
    Construct G k ↔ Patches G k := by
  classical
  constructor
  · rintro ⟨d,a,free⟩
    have localPatch (x : ProductSpheres d) :
        ∃ U : Set (ProductSpheres d), IsOpen U ∧ x ∈ U ∧
          ∀ g : G, g ≠ 1 → ∀ y ∈ U, a g y ∉ U := by
      let I := {g : G // g ≠ 1}
      have sep (i : I) := t2_separation (free i.val i.property x)
      choose V W hoV hoW hv hw hd using sep
      refine ⟨⋂ i : I, W i ∩ (a i.val) ⁻¹' V i,
        isOpen_iInter_of_finite (fun i => (hoW i).inter
          ((hoV i).preimage (a i.val).continuous)), ?_, ?_⟩
      · exact Set.mem_iInter.mpr fun i => ⟨hw i,hv i⟩
      · intro g hg y hy hgy
        let i : I := ⟨g,hg⟩
        exact Set.disjoint_left.mp (hd i) (Set.mem_iInter.mp hy i).2
          (Set.mem_iInter.mp hgy i).1
    choose U ho hx ht using localPatch
    obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
      (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
    refine ⟨d,a,s.image U,?_,?_⟩
    · intro x
      obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
      exact ⟨U y,Finset.mem_image_of_mem U hy,hxy⟩
    · intro V hV
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hV
      exact ⟨ho y,ht y⟩
  · rintro ⟨d,a,C,cover,sep⟩
    refine ⟨d,a,?_⟩
    intro g hg x he
    obtain ⟨U,hU,hx⟩ := cover x
    exact (sep U hU).2 g hg x hx (he.symm ▸ hx)

end SpherePatches

theorem OMA.solution : type_of% @OMA.S_mo_291868.main := by
  refine ⟨SpherePatches.criterion,?_⟩
  intro p hp _ k _
  letI : NeZero p := ⟨hp.ne_zero⟩
  let E := Elementary p (k + 1)
  rw [← SpherePatches.criterion]
  constructor
  · rintro ⟨G,inst,fin,⟨e,he⟩,d,a,h⟩
    refine ⟨d,a.comp e,?_⟩
    intro g hg
    exact h (e g) (fun H => hg (he (H.trans e.map_one.symm)))
  · intro h
    exact ⟨E,inferInstance,inferInstance,⟨MonoidHom.id E,Function.injective_id⟩,h⟩
