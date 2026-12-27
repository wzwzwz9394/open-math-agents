import OMAReductions.R_Erdos810_erdos_810_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R2_H2_R1.H2 := by
  classical
  intro n S loops
  let good (p : Fin n × Fin n) (L : Set (Fin n)) := p.1 ∈ L ∧ p.2 ∉ L
  have count (p : Fin n × Fin n) (hp : p ∈ S.toFinset) :
      Fintype.card (Set (Fin n)) ≤
        4 * ∑ L : Set (Fin n), if good p L then 1 else 0 := by
    obtain ⟨x,y⟩ := p
    have hxy : x ≠ y := by
      rintro rfl
      exact loops x (Set.mem_toFinset.mp hp)
    let T := univ.filter (good (x,y))
    let encode : Set (Fin n) → ↥T × (Bool × Bool) := fun L =>
      (⟨insert x (L \ {y}), by simp [T, good, Ne.symm hxy]⟩,
        decide (x ∈ L), decide (y ∈ L))
    have inj : Function.Injective encode := by
      intro A B h
      simp only [encode, Prod.mk.injEq, Subtype.mk.injEq, decide_eq_decide] at h
      ext z
      have hz := Set.ext_iff.mp h.1 z
      simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff] at hz
      grind
    have h := Fintype.card_le_of_injective encode inj
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_prod, Fintype.card_bool,
      show 2 * 2 = 4 by decide, mul_comm] at h
    rw [sum_boole]
    exact h
  have total : (∑ _L : Set (Fin n), S.ncard) ≤
      ∑ L : Set (Fin n), 4 * ∑ p ∈ S.toFinset, if good p L then 1 else 0 := by
    rw [← mul_sum, sum_comm, mul_sum]
    have h := sum_le_sum count
    rw [sum_const, smul_eq_mul, card_univ, Set.ncard_eq_toFinset_card', mul_comm]
    rw [sum_const, smul_eq_mul] at h
    exact h
  obtain ⟨L, _, hL⟩ := exists_le_of_sum_le univ_nonempty total
  refine ⟨L, ?_⟩
  rw [sum_boole] at hL
  have he : {p ∈ S | p.1 ∈ L ∧ p.2 ∉ L}.toFinset = S.toFinset.filter (fun p => good p L) := by
    ext p
    rw [Set.mem_toFinset, Finset.mem_filter, Set.mem_toFinset]
    rfl
  rw [Set.ncard_eq_toFinset_card' {p ∈ S | p.1 ∈ L ∧ p.2 ∉ L}, he]
  exact hL
