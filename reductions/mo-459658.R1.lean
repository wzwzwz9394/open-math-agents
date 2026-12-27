import OMAStatements.S_mo_459658

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_459658_R1

open TopologicalSpace

/-- Record a point by the codes of the basic open sets that contain it. -/
private theorem small_of_secondCountable (M : Type*) [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] : Small.{0} M := by
  letI := encodableCountableBasis M
  let code (x : M) : Set ℕ := {i | ∃ U : countableBasis M, Encodable.encode U = i ∧ x ∈ U.val}
  apply small_of_injective (f := code)
  intro x y hxy
  by_contra hne
  obtain ⟨U, hU, hxU, hsub⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open
    (show x ∈ ({y} : Set M)ᶜ from hne) isClosed_singleton.isOpen_compl
  have hxcode : Encodable.encode (⟨U, hU⟩ : countableBasis M) ∈ code x :=
    ⟨⟨U, hU⟩, rfl, hxU⟩
  rw [hxy] at hxcode
  obtain ⟨V, hV, hyV⟩ := hxcode
  have heq : V = (⟨U, hU⟩ : countableBasis M) := Encodable.encode_injective hV
  rw [heq] at hyV
  exact (hsub hyV) (Set.mem_singleton y)

/-- The low-dimensional case. Dimension one is the substantive step: a small
compact subgroup has orbits in a common coordinate interval near a chosen point.
Where the subgroup acts increasingly, each compact orbit is a singleton: its
maximum is fixed, and the subgroup acts transitively on the orbit. To propagate
local triviality, use a common chart at a boundary point of the interior of the
fixed set; two nearby common fixed points force every element to act increasingly
on the chart interval. The orbit argument then shows that the interior is closed. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M], n ≤ 1 → ¬ FaithfulVAdd ℤ_[p] M

/-- The complementary dimensions, including the open range above dimension three. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ConnectedSpace M]
    [AddAction ℤ_[p] M] [ContinuousVAdd ℤ_[p] M], 2 ≤ n → ¬ FaithfulVAdd ℤ_[p] M

/-- Transport the manifold and its action to a carrier in `Type`, then split by dimension. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_459658.main := by
  intro low high p hp n M t hT2 hSC hChart hConn hAct hCont faithful
  letI := small_of_secondCountable M
  let N := Shrink.{0} M
  let e : M ≃ₜ N := Shrink.homeomorph M
  letI : T2Space N := e.t2Space
  letI : SecondCountableTopology N := e.symm.secondCountableTopology
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) N := e.chartedSpace
  letI : ConnectedSpace N := e.surjective.connectedSpace e.continuous
  letI : AddAction ℤ_[p] N := e.symm.toEquiv.addAction ℤ_[p]
  letI : ContinuousVAdd ℤ_[p] N := by
    constructor
    change Continuous (fun q : ℤ_[p] × N => e (q.1 +ᵥ e.symm q.2))
    exact e.continuous.comp (continuous_fst.vadd (e.symm.continuous.comp continuous_snd))
  letI : FaithfulVAdd ℤ_[p] M := faithful
  have faithfulN : FaithfulVAdd ℤ_[p] N := e.symm.toEquiv.faithfulVAdd ℤ_[p]
  by_cases hn : n ≤ 1
  · exact low p n N hn faithfulN
  · exact high p n N (by omega) faithfulN

end OMA.R_mo_459658_R1
