import OMAReductions.R_oeis_a124002_R1_H2_R1
import Mathlib

open OMA.S_oeis_a124002

private lemma fin3_third (a b : Fin 3) (hab : a ≠ b) :
    ∃ v : Fin 3, a ≠ v ∧ b ≠ v ∧ ∀ x : Fin 3, x = a ∨ x = b ∨ x = v := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · refine ⟨2, by decide, by decide, fun x => ?_⟩; fin_cases x <;> simp
  · refine ⟨1, by decide, by decide, fun x => ?_⟩; fin_cases x <;> simp
  · refine ⟨2, by decide, by decide, fun x => ?_⟩; fin_cases x <;> simp
  · exact absurd rfl hab
  · refine ⟨0, by decide, by decide, fun x => ?_⟩; fin_cases x <;> simp
  · refine ⟨1, by decide, by decide, fun x => ?_⟩; fin_cases x <;> simp
  · refine ⟨0, by decide, by decide, fun x => ?_⟩; fin_cases x <;> simp
  · exact absurd rfl hab

theorem OMA.solution : OMA.R_oeis_a124002_R1_H2_R1.H1 := by
  intro G₁ G₂ ⟨σ, hcards⟩
  refine ⟨⟨σ, ?_⟩⟩
  intro a b
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨v, hav, hbv, hall⟩ := fin3_third a b hab
    obtain ⟨φ⟩ := hcards v
    let ua : (({v} : Set (Fin 3))ᶜ : Set (Fin 3)) := ⟨a, Set.mem_compl_singleton_iff.mpr hav⟩
    let ub : (({v} : Set (Fin 3))ᶜ : Set (Fin 3)) := ⟨b, Set.mem_compl_singleton_iff.mpr hbv⟩
    have huab : ua ≠ ub := fun h => hab (congrArg Subtype.val h)
    have hφne : φ ua ≠ φ ub := fun h => huab (φ.injective h)
    have hmem_sigma : ∀ y : (({σ v} : Set (Fin 3))ᶜ : Set (Fin 3)),
        y.1 = σ a ∨ y.1 = σ b := by
      intro y
      obtain ⟨x, hx⟩ := σ.surjective y.1
      rcases hall x with hxa | hxb | hxv
      · rw [hxa] at hx; exact Or.inl hx.symm
      · rw [hxb] at hx; exact Or.inr hx.symm
      · exfalso
        rw [hxv] at hx
        exact (Set.mem_compl_singleton_iff.mp y.2) hx.symm
    have hadj_iff : G₁.Adj a b ↔ G₂.Adj (φ ua).1 (φ ub).1 := by
      have h := φ.map_rel_iff (a := ua) (b := ub)
      simpa [vertexDeleted] using h.symm
    rcases hmem_sigma (φ ua) with ha1 | ha2 <;> rcases hmem_sigma (φ ub) with hb1 | hb2
    · exfalso; exact hφne (Subtype.ext (ha1.trans hb1.symm))
    · rw [ha1, hb2] at hadj_iff; exact hadj_iff.symm
    · rw [ha2, hb1] at hadj_iff
      exact ⟨fun h => hadj_iff.mpr (G₂.adj_symm h), fun h => G₂.adj_symm (hadj_iff.mp h)⟩
    · exfalso; exact hφne (Subtype.ext (ha2.trans hb2.symm))
