import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3

/-!
# The last range: iteration, two improvement steps and a comparison

Credit: @GusEllerm

The steps follow the Lean proof of Babai's conjecture for alternating groups by Matija Bucić
(https://github.com/mbucic4/polynomial-diameter-palomar, Apache-2.0).
-/

open scoped Pointwise
open Equiv Finset Real

namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1

/-- Iteration: if every accurate and slowly growing state `(W, k)` can be improved (a factor `r^A` in
the radius multiplies the logarithmic size or the accurate degree by `r`), the last range is covered. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U : ℕ),
    let n := Fintype.card V
    let m := ⌈log n ^ 4⌉₊
    let b := fun R : ℕ => (insert 1 S) ^ R
    let F := fun R : ℕ => ∃ g ∈ b R, g ≠ 1 ∧ (n : ℝ) ^ (1 - 1 / 10 ^ 160 : ℝ) ≤ #{x | g x = x}
    let E := fun W k : ℕ => ∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ (w g ≠ 0 → g ∈ b W)) ∧
      ∑ g, w g = 1 ∧ ∀ j ≤ k, ∀ x y : Fin j ↪ V, |Fintype.card (Fin j ↪ V) *
        (∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1| ≤ (n : ℝ) ^ (-100 * k : ℝ)
    C ≤ n → 1 ≤ U → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    4 * m * log n ≤ log #(b U) →
    (∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ b U)) ∧ ∑ g, w g = 1 ∧
      ∀ x : Fin m ↪ V, ∑ y : Fin m ↪ V, |(∑ g, if ∀ i, g (x i) = y i then w g else 0) -
        1 / Fintype.card (Fin m ↪ V)| ≤ 2 * exp (-10 * m)) →
    (∀ W k : ℕ, U * n ^ A ≤ W → m ≤ k → k ≤ (n : ℝ) ^ (1 / 10000 : ℝ) →
      log #(b W) ≤ (n : ℝ) ^ (1 / 10000 : ℝ) * log n → E W k →
      #(b (30 * W)) ≤ (#(b W) : ℝ) ^ (1 + 1 / 10 ^ 746 : ℝ) →
      (∀ g ∈ b (30 * W), g ≠ 1 → 51 * n < 100 * #g.support) → (F W ∨ ¬F (30 * W)) →
      ∃ (r : ℝ) (Z j : ℕ), 1 + 1 / 10 ^ 6 ≤ r ∧ W ≤ Z ∧ Z ≤ r ^ A * W ∧
        (r * log #(b W) ≤ log #(b Z) ∨ r * k ≤ j ∧ j ≤ n ∧ E Z j)) →
    ∀ g ∈ alternatingGroup V, g ∈ b (U * n ^ C)

/-- Improvement of a state in which a short word fixes at least `n^(1 - 10^(-160))` points. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
    let n := Fintype.card V
    let m := ⌈log n ^ 4⌉₊
    let b := fun R : ℕ => (insert 1 S) ^ R
    let E := fun W k : ℕ => ∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ (w g ≠ 0 → g ∈ b W)) ∧
      ∑ g, w g = 1 ∧ ∀ j ≤ k, ∀ x y : Fin j ↪ V, |Fintype.card (Fin j ↪ V) *
        (∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1| ≤ (n : ℝ) ^ (-100 * k : ℝ)
    C ≤ n → 1 ≤ U → U ≤ W → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    4 * m * log n ≤ log #(b U) →
    (∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ b U)) ∧ ∑ g, w g = 1 ∧
      ∀ x : Fin m ↪ V, ∑ y : Fin m ↪ V, |(∑ g, if ∀ i, g (x i) = y i then w g else 0) -
        1 / Fintype.card (Fin m ↪ V)| ≤ 2 * exp (-10 * m)) →
    m ≤ k → k ≤ (n : ℝ) ^ (1 / 10000 : ℝ) → log #(b W) ≤ (n : ℝ) ^ (1 / 10000 : ℝ) * log n →
    E W k → #(b (30 * W)) ≤ (#(b W) : ℝ) ^ (1 + 1 / 10 ^ 26 : ℝ) →
    (∀ g ∈ b (30 * W), g ≠ 1 → 51 * n < 100 * #g.support) →
    (∃ g ∈ b W, g ≠ 1 ∧ (n : ℝ) ^ (1 - 1 / 10 ^ 160 : ℝ) ≤ #{x | g x = x}) →
    ∃ r : ℝ, 2 ≤ r ∧ ∃ Z j : ℕ, W ≤ Z ∧ Z ≤ r ^ C * W ∧
      (r * log #(b W) ≤ log #(b Z) ∨ r * k ≤ j ∧ j ≤ n ∧ E Z j)

/-- Improvement of a state in which no short word fixes `n^(1 - 10^(-160))` points: the accurate degree
grows by the factor `1 + 1/100000`. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (U W k : ℕ),
    let n := Fintype.card V
    let m := ⌈log n ^ 4⌉₊
    let b := fun R : ℕ => (insert 1 S) ^ R
    let P := fun (w : Perm V → ℝ) (k : ℕ) => (∀ g, 0 ≤ w g) ∧ ∑ g, w g = 1 ∧ ∀ j ≤ k,
      ∀ x y : Fin j ↪ V, |Fintype.card (Fin j ↪ V) *
        (∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1| ≤ (n : ℝ) ^ (-100 * k : ℝ)
    C ≤ n → 1 ≤ U → U * n ^ C ≤ W → (∀ g ∈ S, g⁻¹ ∈ S) →
    (∀ p q : Fin 9 ↪ V, ∃ g ∈ Subgroup.closure (S : Set (Perm V)), ∀ i, g (p i) = q i) →
    4 * m * log n ≤ log #(b U) →
    (∃ w : Perm V → ℝ, (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ b U)) ∧ ∑ g, w g = 1 ∧
      ∀ x : Fin m ↪ V, ∑ y : Fin m ↪ V, |(∑ g, if ∀ i, g (x i) = y i then w g else 0) -
        1 / Fintype.card (Fin m ↪ V)| ≤ 2 * exp (-10 * m)) →
    m ≤ k → k ≤ (n : ℝ) ^ (1 / 10000 : ℝ) → log #(b W) ≤ (n : ℝ) ^ (1 / 10000 : ℝ) * log n →
    (∃ w, P w k ∧ ∀ g, w g ≠ 0 → g ∈ b W) →
    #(b (30 * W)) ≤ (#(b W) : ℝ) ^ (1 + 1 / 10 ^ 746 : ℝ) →
    (∀ g ∈ b (30 * W), g ≠ 1 → #{x | g x = x} < (n : ℝ) ^ (1 - 1 / 10 ^ 160 : ℝ)) →
    ∃ w, P w (k + k / 100000) ∧ ∀ g, w g ≠ 0 → g ∈ b (C * W)

/-- The iteration (step 1) needs an improvement of every state. A state with a short word fixing many
points is improved by step 2, any other state by step 3. -/
theorem main : H1 → H2 → H3 →
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3.H4 := by
  rintro h1 ⟨C2, h2⟩ ⟨C3, h3⟩
  obtain ⟨C1, h1⟩ := h1 (C2 + C3 * 10 ^ 6 + 1)
  refine ⟨C1 + C2 + C3 + ⌈exp 20⌉₊, ?_⟩
  intro V _ _ S U n m hn hU hS h9 hv hw
  have hexp : exp 20 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (by omega) hn)
  have h21 : (21 : ℝ) ≤ n := by linarith [add_one_le_exp (20 : ℝ)]
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog : 20 ≤ log n := (le_log_iff_exp_le hnpos).mpr hexp
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hm : (160000 : ℝ) ≤ m := by
    calc (160000 : ℝ) = 20 ^ 4 := by norm_num
      _ ≤ log n ^ 4 := pow_le_pow_left₀ (by norm_num) hlog 4
      _ ≤ m := Nat.le_ceil _
  have key := h1 V S U (by omega) hU hS h9 hv hw ?_
  · intro g hg
    exact Finset.pow_subset_pow_right (Finset.mem_insert_self 1 S)
      (Nat.mul_le_mul_left U (Nat.pow_le_pow_right hn1 (by omega))) (key g hg)
  intro W k hW hmk hk hvol hE hslow hsmall hF
  have hUW : U ≤ W := (Nat.le_mul_of_pos_right U (Nat.pow_pos hn1)).trans hW
  have hb1 : (1 : ℝ) ≤ #((insert 1 S) ^ W) := by
    exact_mod_cast Finset.card_pos.mpr ((Finset.insert_nonempty 1 S).pow)
  have hexps : (1 + 1 / 10 ^ 746 : ℝ) ≤ 1 + 1 / 10 ^ 26 := by
    gcongr
    · norm_num
    · norm_num
  by_cases hf : ∃ g ∈ (insert 1 S) ^ W, g ≠ 1 ∧
      (n : ℝ) ^ (1 - 1 / 10 ^ 160 : ℝ) ≤ #{x | g x = x}
  · obtain ⟨r, hr, Z, j, hWZ, hZ, h⟩ := h2 V S U W k (by omega) hU hUW hS h9 hv hw hmk hk hvol hE
      (hslow.trans (rpow_le_rpow_of_exponent_le hb1 hexps)) hsmall hf
    refine ⟨r, Z, j, le_trans (by norm_num) hr, hWZ, hZ.trans ?_, h⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (Nat.cast_nonneg W)
  · have hF' := hF.resolve_left hf
    have hWC : U * n ^ C3 ≤ W :=
      (Nat.mul_le_mul_left U (Nat.pow_le_pow_right hn1 (by omega))).trans hW
    obtain ⟨w, hw0, hw1⟩ := hE
    obtain ⟨v, ⟨hv0, hv1, hv2⟩, hvs⟩ := h3 V S U W k
      (by omega) hU hWC hS h9 hv hw hmk hk hvol ⟨w, ⟨fun g => (hw0 g).1, hw1⟩, fun g => (hw0 g).2⟩
      hslow (fun g hg hg1 => not_le.mp fun h => hF' ⟨g, hg, hg1, h⟩)
    have hk' : (160000 : ℝ) ≤ k := hm.trans (by exact_mod_cast hmk)
    have hkn : 160000 ≤ k := by exact_mod_cast hk'
    refine ⟨1 + 1 / 10 ^ 6, (C3 + 1) * W, k + k / 100000, le_rfl,
      Nat.le_mul_of_pos_left W (Nat.succ_pos _), ?_, .inr ⟨?_, ?_, v, fun g => ⟨hv0 g, fun hg => ?_⟩,
        hv1, hv2⟩⟩
    · push_cast
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg W)
      refine le_trans ?_ (one_add_mul_le_pow (by norm_num) _)
      push_cast
      have : (0 : ℝ) ≤ C2 := Nat.cast_nonneg C2
      linarith
    · have h5 : k ≤ 10 ^ 6 * (k / 100000) := by omega
      have h6 : (k : ℝ) ≤ 10 ^ 6 * (k / 100000 : ℕ) := by exact_mod_cast h5
      push_cast at h6 ⊢
      linarith
    · have h7 : (n : ℝ) ^ (1 / 10000 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h8 : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = n := by
        rw [← rpow_add hnpos]; norm_num
      have h9 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        by_contra h
        have := rpow_nonneg hnpos.le (1 / 2 : ℝ)
        nlinarith
      have h10 : ((k + k / 100000 : ℕ) : ℝ) ≤ n := by
        have h11 : ((k + k / 100000 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast (by omega)
        nlinarith
      exact_mod_cast h10
    · exact Finset.pow_subset_pow_right (Finset.mem_insert_self 1 S)
        (Nat.mul_le_mul_right W (Nat.le_succ C3)) (hvs g hg)

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3_H4_R1
