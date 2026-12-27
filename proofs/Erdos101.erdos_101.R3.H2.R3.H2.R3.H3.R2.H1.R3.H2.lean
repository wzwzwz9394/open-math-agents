import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3
import Mathlib
open Finset

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R2.H1.R3
-- Credit: @futurum-dev

/-! The map u -> {v, w, u} is a bijection from the third vertices u (in U, different from v and w, with
{v, w, u} in Delta) onto the triples of Delta containing v and w: a triple s containing v and w has
exactly one further element u, and s = {v, w, u}. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H2 := by
  classical
  intro U Δ v w hΔ hvw
  symm
  refine card_bij (fun u _ => ({v, w, u} : Finset _)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨-, -, -, hmem⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨hmem, by simp, by simp⟩
  · intro u1 h1 u2 h2 he
    obtain ⟨-, h1v, h1w, -⟩ := mem_filter.1 h1
    have hin : u1 ∈ ({v, w, u2} : Finset _) := by
      rw [← he]; simp
    simp only [mem_insert, mem_singleton] at hin
    rcases hin with h | h | h
    · exact absurd h h1v
    · exact absurd h h1w
    · exact h
  · intro s hs
    obtain ⟨hsΔ, hv, hw⟩ := mem_filter.1 hs
    obtain ⟨hsU, hcard⟩ := mem_powersetCard.1 (hΔ hsΔ)
    have hw' : w ∈ s.erase v := mem_erase.2 ⟨hvw.symm, hw⟩
    have hc1 : ((s.erase v).erase w).card = 1 := by
      rw [card_erase_of_mem hw', card_erase_of_mem hv, hcard]
    obtain ⟨u, hu⟩ := card_eq_one.1 hc1
    have hmem : ∀ x, x ∈ (s.erase v).erase w ↔ x = u := by
      intro x; rw [hu]; simp
    have hu' := (hmem u).2 rfl
    rw [mem_erase, mem_erase] at hu'
    obtain ⟨huw, huv, hus⟩ := hu'
    have hs_eq : ({v, w, u} : Finset _) = s := by
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · intro hx
        rcases hx with hx | hx | hx
        · rw [hx]; exact hv
        · rw [hx]; exact hw
        · rw [hx]; exact hus
      · intro hx
        by_cases hxv : x = v
        · exact Or.inl hxv
        by_cases hxw : x = w
        · exact Or.inr (Or.inl hxw)
        exact Or.inr (Or.inr ((hmem x).1
          (mem_erase.2 ⟨hxw, mem_erase.2 ⟨hxv, hx⟩⟩)))
    refine ⟨u, mem_filter.2 ⟨hsU hus, huv, huw, ?_⟩, hs_eq⟩
    rw [hs_eq]; exact hsΔ
