import OMAReductions.R_oeis_a237049_R1_H2_R1_H2_R1

-- Credit: @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376626

open Finset

/-- Apply Cauchy–Schwarz on the positive support only. -/
private theorem support_majority (I : Finset ℕ) (f : ℕ → ℕ)
    (h : I.card * (∑ x ∈ I, f x ^ 2) < 2 * (∑ x ∈ I, f x) ^ 2) :
    I.card < 2 * (I.filter fun x => 0 < f x).card := by
  let S := I.filter fun x => 0 < f x
  have hz (x : ℕ) (hx : x ∈ I) (hn : x ∉ S) : f x = 0 :=
    Nat.eq_zero_of_not_pos fun hp => hn (mem_filter.mpr ⟨hx, hp⟩)
  have hsum : ∑ x ∈ S, f x = ∑ x ∈ I, f x :=
    sum_subset (filter_subset _ _) hz
  have hsq : ∑ x ∈ S, f x ^ 2 = ∑ x ∈ I, f x ^ 2 := by
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    simp [hz x hx hn]
  have cs : (∑ x ∈ S, f x) ^ 2 ≤ S.card * ∑ x ∈ S, f x ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) f
  rw [hsum, hsq] at cs
  by_contra! hsmall
  apply (not_le_of_gt h)
  calc
    _ ≤ 2 * (S.card * ∑ x ∈ I, f x ^ 2) := Nat.mul_le_mul_left 2 cs
    _ = 2 * S.card * ∑ x ∈ I, f x ^ 2 := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hsmall

theorem OMA.solution : OMA.R_oeis_a237049_R1_H2_R1_H2_R1.H1 := by
  intro I f g hf hg
  have h₁ := support_majority I f hf
  have h₂ := support_majority I g hg
  by_contra hn
  have hd : Disjoint (I.filter fun x => 0 < f x) (I.filter fun x => 0 < g x) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact hn ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, (mem_filter.mp hy).2⟩
  have hu := card_le_card (union_subset (filter_subset (fun x => 0 < f x) I)
    (filter_subset (fun x => 0 < g x) I))
  rw [card_union_of_disjoint hd] at hu
  omega
