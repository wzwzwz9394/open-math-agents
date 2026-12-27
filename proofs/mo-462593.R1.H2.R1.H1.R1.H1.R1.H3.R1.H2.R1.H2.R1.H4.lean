import OMAReductions.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Set Topology TopologicalSpace MeasureTheory


theorem OMA.solution : OMA.R_mo_462593_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  classical
  intro G C K hG hCount hC hTop hTG hSC hMS hBorel hNE hK N hN hAct ρ hInjective hDisc
  have hOneOpen : IsOpen ({1} : Set ρ.range) :=
    (discreteTopology_iff_isOpen_singleton.mp hDisc) 1
  obtain ⟨W, hW, hW_eq⟩ := isOpen_induced_iff.mp hOneOpen
  have hOne : (1 : C) ∈ W := by
    have hm : (1 : ρ.range) ∈ (Subtype.val ⁻¹' W : Set ρ.range) := by rw [hW_eq]; simp
    exact hm
  have hTriv {g : G} (hg : ρ g ∈ W) : ρ g = 1 := by
    have hm : (⟨ρ g, ⟨g, rfl⟩⟩ : ρ.range) ∈ ({1} : Set ρ.range) := by rw [← hW_eq]; exact hg
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
  let D : Set (C × C) := (fun p : C × C => p.1 / p.2) ⁻¹' W
  have hD : IsOpen D := by
    change IsOpen ((fun p : C × C => p.1 / p.2) ⁻¹' W)
    have hf : Continuous (fun p : C × C => p.1 / p.2) := by
      simp only [div_eq_mul_inv]
      exact continuous_fst.mul continuous_snd.inv
    exact hW.preimage hf
  have hLoc (x : C) : ∃ U : Set C, IsOpen U ∧ x ∈ U ∧ ∀ a ∈ U, ∀ b ∈ U, a / b ∈ W := by
    have hxx : (x, x) ∈ D := by simpa [D] using hOne
    obtain ⟨s, t, hso, hs, hto, ht, hst⟩ :=
      mem_nhds_prod_iff'.mp (hD.mem_nhds hxx)
    exact ⟨s ∩ t, hso.inter hto, ⟨hs, ht⟩, fun a ha b hb => hst (show (a, b) ∈ s ×ˢ t from ⟨ha.1, hb.2⟩)⟩
  choose U hU hUx hUW using hLoc
  have hCovers : (univ : Set C) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, hUx x⟩
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover U hU hCovers
  let V (n : ℕ) (g : G) : Set C := (ρ g⁻¹ * ·) ⁻¹' U (c n)
  let B (n : ℕ) : Set C := ⋃ g, V n g
  have hVopen (n : ℕ) (g : G) : IsOpen (V n g) := (hU (c n)).preimage (continuous_const.mul continuous_id)
  have hBopen (n : ℕ) : IsOpen (B n) := isOpen_iUnion (hVopen n)
  have hCov (x : C) : ∃ n, x ∈ B n := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hc (mem_univ x))
    exact ⟨n, mem_iUnion.mpr ⟨1, by simpa [V] using hn⟩⟩
  have hMul (g k : G) (n : ℕ) (x : C) : ρ g * x ∈ V n (g * k) ↔ x ∈ V n k := by
    change ρ (g * k)⁻¹ * (ρ g * x) ∈ U (c n) ↔ ρ k⁻¹ * x ∈ U (c n)
    rw [mul_inv_rev, map_mul, mul_assoc, ← mul_assoc (ρ g⁻¹),
      ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hMulB (g : G) (n : ℕ) (x : C) : ρ g * x ∈ B n ↔ x ∈ B n := by
    simp only [B, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨g⁻¹ * k, (hMul g _ n x).mp ?_⟩
      simpa [mul_assoc] using hk
    · rintro ⟨k, hk⟩
      exact ⟨g * k, (hMul g k n x).mpr hk⟩
  have hUnique (n : ℕ) (x : C) {g k : G} (hg : x ∈ V n g) (hk : x ∈ V n k) : g = k := by
    have hDiff := hUW (c n) _ hg _ hk
    have hs : (ρ g⁻¹ * x) / (ρ k⁻¹ * x) = ρ (g⁻¹ * k) := by
      simp [div_eq_mul_inv, mul_assoc]
    change (ρ g⁻¹ * x) / (ρ k⁻¹ * x) ∈ W at hDiff
    rw [hs] at hDiff
    have he : g⁻¹ * k = 1 := hInjective ((hTriv hDiff).trans (map_one ρ).symm)
    exact inv_mul_eq_one.mp he
  let j (x : C) := Nat.find (hCov x)
  let k (x : C) : G := Classical.choose (mem_iUnion.mp (Nat.find_spec (hCov x)))
  have hk (x : C) : x ∈ V (j x) (k x) := Classical.choose_spec (mem_iUnion.mp (Nat.find_spec (hCov x)))
  have hj (g : G) (x : C) : j (ρ g * x) = j x := by
    apply le_antisymm
    · exact Nat.find_min' (hCov (ρ g * x)) ((hMulB g _ x).mpr (Nat.find_spec (hCov x)))
    · exact Nat.find_min' (hCov x) ((hMulB g _ x).mp (Nat.find_spec (hCov (ρ g * x))))
  have hkMul (g : G) (x : C) : k (ρ g * x) = g * k x := by
    apply hUnique (j x) (ρ g * x)
    · simpa only [hj] using hk (ρ g * x)
    · exact (hMul g (k x) (j x) x).mpr (hk x)
  have hFiber (g : G) : MeasurableSet {x : C | k x = g} := by
    have heq : {x : C | k x = g} = ⋃ n : ℕ, V n g \ ⋃ i : Fin n, B i := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, Set.mem_sdiff, not_exists]
      constructor
      · intro he
        refine ⟨j x, he ▸ hk x, fun i => ?_⟩
        exact Nat.find_min (hCov x) i.isLt
      · rintro ⟨n, hx, hn⟩
        have hle : j x ≤ n := Nat.find_min' (hCov x) (mem_iUnion.mpr ⟨g, hx⟩)
        have hn' : n ≤ j x := by
          by_contra! hlt
          exact hn ⟨j x, hlt⟩ (Nat.find_spec (hCov x))
        have he : j x = n := le_antisymm hle hn'
        exact hUnique n x (he ▸ hk x) hx
    rw [heq]
    exact MeasurableSet.iUnion fun n => (hVopen n g).measurableSet.diff
      (MeasurableSet.iUnion fun i : Fin n => (hBopen i).measurableSet)
  let x₀ : K := Classical.choice hNE
  let ψ : C → K := fun x => QuotientGroup.mk' N (k x) • x₀
  refine ⟨ψ, ?_, ?_⟩
  · intro S _
    have heq : ψ ⁻¹' S = ⋃ g : {g : G // QuotientGroup.mk' N g • x₀ ∈ S},
        {x : C | k x = g.1} := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨⟨k x, h⟩, rfl⟩
      · rintro ⟨g, hg⟩
        simpa only [ψ, hg] using g.2
    rw [heq]
    exact MeasurableSet.iUnion fun g => hFiber g.1
  · intro g x
    simp [ψ, hkMul, mul_smul]
