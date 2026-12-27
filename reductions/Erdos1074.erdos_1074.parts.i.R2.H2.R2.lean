import OMAReductions.R_Erdos1074_erdos_1074_parts_i_R2

/-!
# Reduction Erdos1074.erdos_1074.parts.i.R2.H2.R2

A one-sided Tauberian criterion. In each late window [t,t²] ask for
two dyadic samples straddling a common level up to a small tolerance.
They need not occur in a prescribed order, and neither sample has to
be close to the level on both sides. Separately ask only that density
cannot decrease appreciably from m up to (m+1)².

For a cutoff n, take a high sample from the window starting at floor √n
and a low sample from the one starting at n. Slow decrease can be used
in the same direction on both sides. The extra one in (m+1)² handles
the gap between consecutive squares.
Credit: @TheBeems
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R2

private theorem clear_denoms (C : ℕ → ℤ) (M N n : ℕ)
    (hM : 0 < M) (hN : 0 < N) (hn : 0 < n)
    (hReal : |(C N : ℝ) / (N : ℝ) - (C n : ℝ) / (n : ℝ)| ≤ 1 / (M : ℝ)) :
    (M : ℤ) * |C N * (n : ℤ) - C n * (N : ℤ)| ≤ (N : ℤ) * (n : ℤ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden : 0 < (N : ℝ) * (n : ℝ) := mul_pos hN0 hn0
  have hdiff : (C N : ℝ) / (N : ℝ) - (C n : ℝ) / (n : ℝ) =
      ((C N : ℝ) * (n : ℝ) - (C n : ℝ) * (N : ℝ)) / ((N : ℝ) * (n : ℝ)) := by
    field_simp [hN0.ne', hn0.ne'] <;> ring
  rw [hdiff, abs_div, abs_of_pos hden] at hReal
  have hc := (div_le_iff₀ hden).mp hReal
  have hcast : (M : ℝ) * |(C N : ℝ) * (n : ℝ) - (C n : ℝ) * (N : ℝ)| ≤
      (N : ℝ) * (n : ℝ) := calc
    _ ≤ (M : ℝ) * (1 / (M : ℝ) * ((N : ℝ) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hc hM0.le
    _ = _ := by field_simp [hM0.ne'] <;> ring
  exact_mod_cast hcast

/-- The two samples may depend on the tolerance and on the window. -/
def H1 : Prop :=
  let D := fun t : ℕ => (((Erdos1074.EHSNumbers ∩ Set.Iio t).ncard : ℤ) : ℝ) / (t : ℝ)
  ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t ≥ T, ∃ i j : ℕ,
    t ≤ 2 ^ i ∧ 2 ^ i ≤ t * t ∧ c - ε ≤ D (2 ^ i) ∧
    t ≤ 2 ^ j ∧ 2 ^ j ≤ t * t ∧ D (2 ^ j) ≤ c + ε

/-- Only a downward change in the partial density is bounded. -/
def H2 : Prop :=
  let D := fun t : ℕ => (((Erdos1074.EHSNumbers ∩ Set.Iio t).ncard : ℤ) : ℝ) / (t : ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ m ≥ L, ∀ n ≥ m,
    n ≤ (m + 1) * (m + 1) → D m ≤ D n + ε

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_parts_i_R2.H2 := by
  rintro ⟨c, samples⟩ slow M hM
  let C := fun t : ℕ => ((Erdos1074.EHSNumbers ∩ Set.Iio t).ncard : ℤ)
  let D := fun t : ℕ => (C t : ℝ) / (t : ℝ)
  let ε : ℝ := (1 / (M : ℝ)) / 4
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨T, hT⟩ := samples ε hε
  obtain ⟨L, hL⟩ := slow ε hε
  let B := T + L + 1
  let N := B * B
  have hN : 0 < N := by unfold N B; positivity
  have close (n : ℕ) (hn : N ≤ n) :
      c - 2 * ε ≤ D n ∧ D n ≤ c + 2 * ε := by
    have hb : B ≤ n.sqrt := Nat.le_sqrt.mpr hn
    have hs := Nat.sqrt_le_self n
    have ht : T ≤ n.sqrt := by unfold B at hb; omega
    have hl : L ≤ n.sqrt := by unfold B at hb; omega
    obtain ⟨i, _, hi, hi', high, _⟩ := hT n.sqrt ht
    obtain ⟨_, j, _, _, _, hj, hj', low⟩ := hT n (by omega)
    change c - ε ≤ D (2 ^ i) at high
    change D (2 ^ j) ≤ c + ε at low
    have hbefore : D (2 ^ i) ≤ D n + ε :=
      hL (2 ^ i) (hl.trans hi) n (hi'.trans (Nat.sqrt_le n))
        ((Nat.lt_succ_sqrt n).le.trans (Nat.mul_le_mul (Nat.succ_le_succ hi) (Nat.succ_le_succ hi)))
    have hafter : D n ≤ D (2 ^ j) + ε :=
      hL n (by omega) (2 ^ j) hj
        (hj'.trans (Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)))
    constructor <;> linarith only [high, low, hbefore, hafter]
  refine ⟨N, hN, ?_⟩
  intro n hn
  have h₁ := close N le_rfl
  have h₂ := close n hn
  have hdist : |D N - D n| ≤ 1 / (M : ℝ) := by
    have hfour : 4 * ε = 1 / (M : ℝ) := by unfold ε; ring
    rw [abs_le]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, hfour]
  exact clear_denoms C M N n hM hN (hN.trans_le hn) hdist

end OMA.R_Erdos1074_erdos_1074_parts_i_R2_H2_R2
