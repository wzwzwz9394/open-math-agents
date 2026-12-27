import OMAReductions.R_Erdos311_erdos_311_R1_H2_R1

-- Reduction Erdos311.erdos_311.R1.H2.R1.H2.R1
-- Credit: @TheBeems
/-!
A sufficient local amplification criterion. Doubling can be iterated with
a square-root buffer because 2 - 1/2 exceeds sqrt 2. Interpolation is used
just once at the last scale, so its rate loss does not accumulate.
-/

namespace OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1

open Filter

/-- Local amplification of reciprocal approximations, preserving the
exclusion of exact subsums. This is a quantitative sufficient hypothesis. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 n,
    (∀ S ⊆ A, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) →
    ∃ B ⊆ Finset.Icc 1 (2 * n),
      (∀ S ⊆ B, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
      |1 - ((∑ j ∈ B, (1 : ℚ) / j : ℚ) : ℝ)| ≤
        Real.exp (Real.sqrt n / 2) * |1 - ((∑ j ∈ A, (1 : ℚ) / j : ℚ) : ℝ)| ^ 2

/-- One-block interpolation, with a fixed positive loss of rate.
Only comparable cutoffs occur here. -/
def H2 : Prop :=
  ∀ b η : ℝ, 0 < b → 0 < η → ∀ᶠ n : ℕ in atTop,
    (∃ A ⊆ Finset.Icc 1 n, (∀ S ⊆ A, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
      |1 - ((∑ j ∈ A, (1 : ℚ) / j : ℚ) : ℝ)| < Real.exp (-(b + η) * (n : ℝ))) →
    ∀ M : ℕ, n ≤ M → M ≤ 2 * n →
      ∃ B ⊆ Finset.Icc 1 M, (∀ S ⊆ B, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
        |1 - ((∑ j ∈ B, (1 : ℚ) / j : ℚ) : ℝ)| < Real.exp (-b * (M : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos311_erdos_311_R1_H2_R1.H2 := by
  intro h1 h2 b ε hb he hgood
  obtain ⟨N₁, hdouble⟩ := eventually_atTop.1 h1
  obtain ⟨N₂, hblock⟩ := eventually_atTop.1 (h2 b (ε / 2) hb (half_pos he))
  obtain ⟨N₃, hlarge⟩ := exists_nat_gt ((2 / ε) ^ 2)
  filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop N₂,
    eventually_ge_atTop N₃, eventually_ge_atTop (1 : ℕ)] with N hN₁ hN₂ hN₃ hN
  intro A ha hu
  by_contra! hbad
  let c := b + ε / 2
  let P : ℕ → Prop := fun n =>
    ∃ B ⊆ Finset.Icc 1 n, (∀ S ⊆ B, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
      |1 - ((∑ j ∈ B, (1 : ℚ) / j : ℚ) : ℝ)| <
        Real.exp (-c * (n : ℝ) - Real.sqrt n)
  have hseed : P N := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) by positivity)
    have hbig : (2 / ε) ^ 2 < (N : ℝ) := hlarge.trans_le (by exact_mod_cast hN₃)
    have hs : 2 / ε < Real.sqrt N := by
      nlinarith [Real.sqrt_nonneg (N : ℝ), show 0 < 2 / ε by positivity]
    have hprod := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hs).le
      (Real.sqrt_nonneg (N : ℝ))
    refine ⟨A, ha, hu, hbad.trans_le (Real.exp_le_exp.mpr ?_)⟩
    dsimp [c]
    nlinarith [congrArg (fun x : ℝ => x * ε) hsq]
  have step (n : ℕ) (hn : N ≤ n) (hp : P n) : P (2 * n) := by
    obtain ⟨B, hB, hfree, hg⟩ := hp
    obtain ⟨D, hD, hd, hgap⟩ := hdouble n (hN₁.trans hn) B hB hfree
    have hroot : Real.sqrt (↑(2 * n) : ℝ) ≤ 3 * Real.sqrt n / 2 := by
      push_cast
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity),
        Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity), Real.sqrt_nonneg (n : ℝ), show (0 : ℝ) ≤ (n : ℝ) by positivity]
    refine ⟨D, hD, hd, hgap.trans_lt ?_⟩
    have hpow := pow_lt_pow_left₀ hg (abs_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    refine (mul_lt_mul_of_pos_left hpow (Real.exp_pos (Real.sqrt n / 2))).trans_le ?_
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast at hroot ⊢
    linarith only [hroot]
  have cover (M : ℕ) : N ≤ M → ∃ n ≥ N, P n ∧ n ≤ M ∧ M ≤ 2 * n := by
    induction M with
    | zero => omega
    | succ m ih =>
      intro h
      by_cases hprev : N ≤ m
      · obtain ⟨n, hn, hp, hnm, hmn⟩ := ih hprev
        by_cases keep : m + 1 ≤ 2 * n
        · exact ⟨n, hn, hp, by omega, keep⟩
        · exact ⟨2 * n, by omega, step n hn hp, by omega, by omega⟩
      · exact ⟨N, le_rfl, hseed, by omega, by omega⟩
  obtain ⟨M, hM, hNM⟩ := (hgood.and_eventually (eventually_ge_atTop N)).exists
  obtain ⟨n, hn, hp, hnm, hmn⟩ := cover M hNM
  obtain ⟨B, hB, hfree, hg⟩ := hp
  have hweak := hg.trans_le (Real.exp_le_exp.mpr
    (sub_le_self _ (Real.sqrt_nonneg (n : ℝ))))
  obtain ⟨D, hD, hd, hgap⟩ :=
    hblock n (hN₂.trans hn) ⟨B, hB, hfree, hweak⟩ M hnm hmn
  exact (not_lt_of_ge (hM D hD hd)) hgap

end OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1
