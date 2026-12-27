import OMAStatements.S_oeis_a077085

-- Credit: @thehalvo (seed merge), @Qwert-ly (barrier and fixed-point split)

namespace OMA.R_oeis_a077085_R2

open Function OMA.S_oeis_a077085

/-- The listed seeds all reach the same value within fifteen iterations. -/
def H1 : Prop :=
  ∀ x ∈ ({534, 556, 557, 580, 624, 702, 710, 738, 739, 740, 748, 784,
      789, 822, 823, 841, 852, 853, 900, 912, 913, 916, 924, 931, 938,
      960, 961, 962, 1020, 1021, 1029, 1032, 1033, 1034, 1065, 1089,
      1092, 1093, 1098, 1126, 1136} : Finset ℕ),
    ∃ i ≤ 15, f^[i] x = 12960

/-- A finite set of exceptions below 12960 completes a forward invariant
among even inputs. The saved mask uses 358 exceptions starting at 5088. -/
def H2 : Prop :=
  ∃ W : Finset ℕ, ∀ x : ℕ, Even x → (12960 ≤ x ∨ x ∈ W) →
    Even (f x) ∧ (12960 ≤ f x ∨ f x ∈ W) ∧ (x < 12982 → f x ≠ x)

/-- Fixed points with exactly one factor of two, apart from 2. -/
def H3 : Prop :=
  ∀ u : ℕ, 1 < u → Odd u →
    (f (2 * u) = 2 * u ↔ u.Prime ∧ (2 * u + 1).Prime)

/-- Open orbit question. Above the barrier, exclude both multiples of four
fixed by the map and doubles of odd Sophie Germain primes. -/
def H4 : Prop :=
  ∀ t u : ℕ, f^[t] 12960 = 2 * u → 12982 ≤ 2 * u →
    ¬ ((Even u ∧ f (2 * u) = 2 * u) ∨ (Odd u ∧ u.Prime ∧ (2 * u + 1).Prime))

theorem tail_candidate (barrier : H2) (t : ℕ) (fixed : f (f^[t] 12960) = f^[t] 12960) :
    Even (f^[t] 12960) ∧ 12982 ≤ f^[t] 12960 := by
  obtain ⟨W, step⟩ := barrier
  have inside (k : ℕ) : Even (f^[k] 12960) ∧ (12960 ≤ f^[k] 12960 ∨ f^[k] 12960 ∈ W) := by
    induction k with
    | zero => exact ⟨⟨6480, rfl⟩, Or.inl le_rfl⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      obtain ⟨he, hw, _⟩ := step _ ih.1 ih.2
      exact ⟨he, hw⟩
  obtain ⟨he, hw⟩ := inside t
  exact ⟨he, le_of_not_gt fun h => (step _ he hw).2.2 h fixed⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a077085.main := by
  intro joins barrier classify avoid x hx t equal
  obtain ⟨i, _, hi⟩ := joins x hx
  -- Applying i more steps also covers a stationary step before the merge.
  have shift (k : ℕ) : f^[i] (f^[k] x) = f^[k] 12960 := by
    rw [← iterate_add_apply, Nat.add_comm i k, iterate_add_apply, hi]
  have fixed : f (f^[t] 12960) = f^[t] 12960 := by
    have eq : f^[t + 1] 12960 = f^[t] 12960 :=
      (shift (t + 1)).symm.trans ((congrArg (f^[i]) equal).trans (shift t))
    simpa only [iterate_succ_apply'] using eq
  obtain ⟨⟨u, hu⟩, lower⟩ := tail_candidate barrier t fixed
  rw [← two_mul] at hu
  rw [hu] at fixed lower
  apply avoid t u hu lower
  rcases Nat.even_or_odd u with he | ho
  · exact Or.inl ⟨he, fixed⟩
  · exact Or.inr ⟨ho, (classify u (by omega) ho).mp fixed⟩

end OMA.R_oeis_a077085_R2
