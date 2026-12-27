import OMAReductions.R_arxiv_2609_15591_R1_H2_R2_H4_R1

-- Step arxiv-2609.15591.R1.H2.R2.H4.R1.H1: hypothesis H1 of reduction arxiv-2609.15591.R1.H2.R2.H4.R1
-- Credit: @benfavre
-- Sylvester's construction: H(k+1) = [[H, H], [H, -H]] on Bool × W, by induction on k.

theorem OMA.solution : OMA.R_arxiv_2609_15591_R1_H2_R2_H4_R1.H1 := by
  intro k
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ => 1, rfl, fun _ _ => rfl,
      fun _ _ => Or.inl rfl, ?_⟩
    intro u v
    simp
  | succ k ih =>
    obtain ⟨W, iF, iD, h, hc, hs, hpm, ho⟩ := ih
    let s : Bool → Bool → ℝ := fun a b => if (a && b) = true then -1 else 1
    refine ⟨Bool × W, inferInstance, inferInstance, fun x y => s x.1 y.1 * h x.2 y.2,
      ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, hc, Fintype.card_bool, pow_succ, mul_comm]
    · intro x y
      simp only [s, Bool.and_comm x.1 y.1, hs x.2 y.2]
    · intro x y
      rcases hpm x.2 y.2 with h1 | h1 <;> simp only [s, h1] <;> split_ifs <;> norm_num
    · intro x y
      rw [Fintype.sum_prod_type]
      have hf : ∀ c : Bool, (∑ j, s c x.1 * h j x.2 * (s c y.1 * h j y.2)) =
          s c x.1 * s c y.1 * ∑ j, h j x.2 * h j y.2 := by
        intro c
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [hf, ho]
      obtain ⟨a, u⟩ := x
      obtain ⟨b, v⟩ := y
      by_cases huv : u = v <;> cases a <;> cases b <;> simp [s, huv, pow_succ] <;> ring
