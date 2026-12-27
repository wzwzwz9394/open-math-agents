import OMAReductions.R_Erdos1035_erdos_1035_R2

namespace OMA.R_Erdos1035_erdos_1035_R2_H2_R1

open SimpleGraph Finset

/-- Round a distribution at each index to distinct representatives. Each point
may carry slightly more than unit mass, with total excess strictly below one. -/
def H1 : Prop :=
  ∀ (A B : Type) [Fintype B] (w : A → B → ℝ),
    (∀ i j, 0 ≤ w i j) →
    (∀ i, ∑ j, w i j = 1) →
    (∀ s : Finset A, ∀ j, ∑ i ∈ s, w i j ≤ 1 + 1 / ((Fintype.card B : ℝ) + 1)) →
    ∃ f : A → B, Function.Injective f ∧ ∀ i, 0 < w i (f i)

/-- Seek a random image for each cube vertex. Independent draws across an edge
must always be adjacent, but collisions elsewhere are allowed. Only the
expected occupancy of each host vertex is controlled. -/
def H2 : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
    (∀ v, m * 2 ^ n < (m + 1) * G.degree v) →
    ∃ w : (Fin n → Bool) → Fin (2 ^ n) → ℝ,
      (∀ x v, 0 ≤ w x v) ∧
      (∀ x, ∑ v, w x v = 1) ∧
      (∀ v, ∑ x, w x v ≤ 1 + 1 / ((Fintype.card (Fin (2 ^ n)) : ℝ) + 1)) ∧
      ∀ x y, (hypercube n).Adj x y → ∀ u v, 0 < w x u → 0 < w y v → G.Adj u v

theorem rounding : H1 := by
  classical
  intro A B inst w hw hr hc
  let t (i : A) := univ.filter fun j => 0 < w i j
  suffices ∀ s : Finset A, s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp this
    exact ⟨f, hf, fun i => (mem_filter.mp (ht i)).2⟩
  intro s
  let U := s.biUnion t
  have row (i : A) (hi : i ∈ s) : ∑ j ∈ U, w i j = 1 := by
    rw [← hr i]
    apply sum_subset (subset_univ U)
    intro j _ hj
    exact le_antisymm (le_of_not_gt fun h =>
      hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)) (hw i j)
  have bound : (s.card : ℝ) < (U.card : ℝ) + 1 := by
    calc
      (s.card : ℝ) = ∑ i ∈ s, ∑ j ∈ U, w i j := by
        rw [sum_congr rfl row]
        simp
      _ = ∑ j ∈ U, ∑ i ∈ s, w i j := sum_comm
      _ ≤ ∑ _j ∈ U, (1 + 1 / ((Fintype.card B : ℝ) + 1)) :=
        sum_le_sum fun j _ => hc s j
      _ = (U.card : ℝ) + U.card / ((Fintype.card B : ℝ) + 1) := by
        simp [div_eq_mul_inv]
      _ < _ := by
        apply add_lt_add_right
        apply (div_lt_one (by positivity : (0 : ℝ) < Fintype.card B + 1)).mpr
        exact_mod_cast Nat.lt_succ_of_le (card_le_univ U)
  have h : s.card < U.card + 1 := by exact_mod_cast bound
  exact Nat.le_of_lt_succ h

theorem main : H1 → H2 → OMA.R_Erdos1035_erdos_1035_R2.H2 := by
  rintro round ⟨m, hm⟩
  refine ⟨m, ?_⟩
  intro n G inst hd
  obtain ⟨w, hw, hr, hc, he⟩ := hm n G hd
  obtain ⟨f, hf, hp⟩ := round _ _ w hw hr fun s v =>
    le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => hw i v)) (hc v)
  exact ⟨⟨⟨f, fun {x y} h => he x y h _ _ (hp x) (hp y)⟩, hf⟩⟩

end OMA.R_Erdos1035_erdos_1035_R2_H2_R1
