import OMAStatements.S_oeis_a182458

-- Reduction oeis-a182458.R1 of A182458
-- Credit: @teamwong111

namespace OMA.R_oeis_a182458_R1

open OMA.S_oeis_a182458

/- For each i < N put m = i + 2 and P = a i * a (i+1) + 1.
   Sample the indices at which q = 6P/m is integral. Among these indices
   m divides 3P exactly when q is even, and m divides 2P exactly when
   q is a multiple of three. The two discrepancies below need no prescribed
   rate of growth for the sample size. -/

/-- The excess of odd over even quotients is bounded above. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ,
    ((Finset.range N).filter (fun i => i + 2 ∣ 6 * (a i * a (i+1) + 1))).card ≤
    2 * ((Finset.range N).filter (fun i => i + 2 ∣ 3 * (a i * a (i+1) + 1))).card + C

/-- The excess of multiples of three over the other quotients is unbounded above. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ,
    ((Finset.range N).filter (fun i => i + 2 ∣ 6 * (a i * a (i+1) + 1))).card + K ≤
    2 * ((Finset.range N).filter (fun i => i + 2 ∣ 2 * (a i * a (i+1) + 1))).card

/-- An index counted in both classes gives a zero by subtracting the two multiples. -/
lemma overlap (i : ℕ) (h₃ : i + 2 ∣ 3 * (a i * a (i+1) + 1))
    (h₂ : i + 2 ∣ 2 * (a i * a (i+1) + 1)) : a (i+2) = 0 := by
  rw [a.eq_3]
  apply Nat.mod_eq_zero_of_dvd
  have h := Nat.dvd_sub h₃ h₂
  rwa [show ∀ x : ℕ, 3 * x - 2 * x = x by intro x; omega] at h

/-- A lower bound on the number of zeros, valid for every finite prefix. -/
lemma count_bound (N : ℕ) :
    ((Finset.range N).filter (fun i => i + 2 ∣ 3 * (a i * a (i+1) + 1))).card +
    ((Finset.range N).filter (fun i => i + 2 ∣ 2 * (a i * a (i+1) + 1))).card ≤
    ((Finset.range N).filter (fun i => i + 2 ∣ 6 * (a i * a (i+1) + 1))).card +
    ((Finset.range N).filter (fun i => a (i+2) = 0)).card := by
  rw [← Finset.card_union_add_card_inter]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨hi, hd⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hi, dvd_trans hd
        (Nat.mul_dvd_mul_right (by decide : 3 ∣ 6) _)⟩
    · obtain ⟨hi, hd⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hi, dvd_trans hd
        (Nat.mul_dvd_mul_right (by decide : 2 ∣ 6) _)⟩
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨h₃, h₂⟩ := Finset.mem_inter.mp hi
    obtain ⟨hi, hd⟩ := Finset.mem_filter.mp h₃
    exact Finset.mem_filter.mpr ⟨hi, overlap i hd (Finset.mem_filter.mp h₂).2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182458.main := by
  rintro ⟨C, he⟩ ht
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN⟩ := ht (C + 2 * (B + 1))
  have large : B < ((Finset.range N).filter (fun i => a (i+2) = 0)).card := by
    have hE := he N
    have hcount := count_bound N
    omega
  by_contra! h
  have hs : ((Finset.range N).filter (fun i => a (i+2) = 0)) ⊆ Finset.range B := by
    intro i hi
    have hi' := h (i+2) (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  exact large.not_ge ((Finset.card_le_card hs).trans_eq (Finset.card_range B))

end OMA.R_oeis_a182458_R1
