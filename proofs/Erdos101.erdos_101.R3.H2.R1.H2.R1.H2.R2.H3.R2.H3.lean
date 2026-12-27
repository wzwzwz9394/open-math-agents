import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R2.H3.R2.H3.lean (via LTS Wiki)
private lemma linesWithPointsFor_erase {U : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hp : p ∉ L) :
    L ∈ linesWithPointsFor 4 ((U.erase p : Finset ℝ²) : Set ℝ²) := by
  rcases hL with ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩
  have hap : a ≠ p := by
    intro h; subst h; exact hp (left_mem_affineSpan_pair ℝ a b)
  have hbp : b ≠ p := by
    intro h; subst h; exact hp (right_mem_affineSpan_pair ℝ a b)
  refine ⟨⟨a, ?_, b, ?_, hab, rfl⟩, ?_⟩
  · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, Finset.mem_coe.mp ha⟩)
  · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, Finset.mem_coe.mp hb⟩)
  · have heq : (↑line[ℝ, a, b] : Set ℝ²) ∩ ((U.erase p : Finset ℝ²) : Set ℝ²) =
        (↑line[ℝ, a, b] : Set ℝ²) ∩ (U : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_erase]
      constructor
      · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨hx1, ?_, hx2⟩
        intro hxp; subst hxp; exact hp hx1
    rw [heq]
    exact hcard

/-- Maximize the number of retained lines minus d times the number of retained
points. Comparing with the original configuration bounds the loss. Deleting a point
and its incident lines cannot improve the maximum, so its degree is at least d. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R2_H3_R2.H3 := by
  intro δ hδ V G hG hGcard
  let d := δ / 2 * (V.card : ℝ)
  let P := (V.powerset ×ˢ G.powerset).filter fun z =>
    ∀ L ∈ z.2, L ∈ linesWithPointsFor 4 (z.1 : Set ℝ²)
  let w := fun z : Finset ℝ² × Finset (AffineSubspace ℝ ℝ²) => (z.2.card : ℝ) - d * z.1.card
  have ha : (V, G) ∈ P := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr (Subset.refl V),
      mem_powerset.mpr (Subset.refl G)⟩, hG⟩
  obtain ⟨⟨U, A⟩, h, hmax⟩ := Finset.exists_max_image P w ⟨_, ha⟩
  simp only [P, mem_filter, mem_product, mem_powerset] at h
  refine ⟨U, A, h.1.1, h.1.2, ?_, h.2, ?_⟩
  · have hw := hmax _ ha
    dsimp only [w, d] at hw
    have hu : 0 ≤ d * U.card := by unfold d; positivity
    unfold d at hu
    have hb := hw.trans (sub_le_self _ hu)
    rw [mul_assoc, ← sq] at hb
    rw [div_mul_eq_mul_div] at hb
    rw [div_mul_eq_mul_div]
    linarith only [hb, hGcard]
  intro p hp
  let B := A.filter fun L => p ∉ L
  have hx : (U.erase p, B) ∈ P := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr
      ((erase_subset _ _).trans h.1.1), mem_powerset.mpr
      ((filter_subset _ _).trans h.1.2)⟩, ?_⟩
    intro L hL
    obtain ⟨hl, hn⟩ := mem_filter.mp hL
    exact linesWithPointsFor_erase (h.2 L hl) hn
  have hw := hmax _ hx
  dsimp only [w] at hw
  have he : ((U.erase p).card : ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hp
  have hs : ((A.filter fun L => p ∈ L).card : ℝ) + B.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun L => p ∈ L)
  rw [← he, mul_add, mul_one] at hw
  change d ≤ _
  linarith only [hw, hs]
