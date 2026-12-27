import OMAReductions.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_496227 MatrixGroups Filter

namespace OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

private noncomputable def qCoeffs (k : ℕ) : LevelOneCuspForm k →ₗ[ℂ] (ℕ → ℂ) where
  toFun f := fourierCoefficient f
  map_add' f g := by
    funext n
    unfold fourierCoefficient
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL f g, map_add]
    rfl
  map_smul' c f := by
    funext n
    unfold fourierCoefficient
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f,
      PowerSeries.coeff_smul]
    rfl

private def HeckeThrough {k : ℕ} (f : LevelOneCuspForm k) (B : ℕ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → m ≤ B → n ≤ B →
    fourierCoefficient f m * fourierCoefficient f n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℂ) ^ (k - 1) * fourierCoefficient f (m * n / d ^ 2)

private noncomputable def dirichletPrefix {k : ℕ} (f : LevelOneCuspForm k) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (fourierCoefficient f (n + 1)).re /
    ((n + 1 : ℕ) : ℝ) ^ (k / 2 : ℕ)

/-- At each weight one positive margin works for every finite system.
The cusp form in the finite system may depend on the cutoff. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < (k : ℤ) → 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) → k % 4 = 0 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ f : LevelOneCuspForm k,
      fourierCoefficient f 1 = 1 ∧ HeckeThrough f B ∧
        ∀ N : ℕ, 0 < N → N ≤ B → ε ≤ dirichletPrefix f N

/-- A finite initial segment of the Hecke equations determines all the equations. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) →
    ∃ B : ℕ, ∀ f : LevelOneCuspForm k, fourierCoefficient f 1 = 1 →
      HeckeThrough f B → IsNormalizedHeckeEigenform f

/-- Only finitely many normalized Hecke eigenforms occur at each relevant weight. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ Module.finrank ℂ (LevelOneCuspForm k) →
    Finite {f : LevelOneCuspForm k // IsNormalizedHeckeEigenform f}

theorem main : H1 → H2 → H3 → OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hTests hHecke hFinite k hk hd hk4
  obtain ⟨ε, hε, hTests⟩ := hTests k hk hd hk4
  obtain ⟨A, hA⟩ := hHecke k hd
  let I := {f : LevelOneCuspForm k // IsNormalizedHeckeEigenform f}
  letI : Finite I := hFinite k hd
  have hEvery (B : ℕ) : ∃ f : I, ∀ N : ℕ, 0 < N → N ≤ B → ε ≤ dirichletPrefix f.val N := by
    obtain ⟨f, hf, hTest, hBound⟩ := hTests (max A B)
    have hTest' : HeckeThrough f A := fun m n hm hn hmA hnA ↦
      hTest m n hm hn (hmA.trans (le_max_left _ _)) (hnA.trans (le_max_left _ _))
    exact ⟨⟨f, hA f hf hTest'⟩, fun N hN hNB ↦ hBound N hN (hNB.trans (le_max_right _ _))⟩
  have hFreq : ∃ᶠ B : ℕ in atTop,
      ∃ f : I, ∀ N : ℕ, 0 < N → N ≤ B → ε ≤ dirichletPrefix f.val N :=
    (Eventually.of_forall hEvery).frequently
  obtain ⟨f, hOften⟩ := frequently_exists.mp hFreq
  refine ⟨f.val, ε, f.property, hε, fun N hN ↦ ?_⟩
  obtain ⟨B, hB, hTest⟩ := ((eventually_ge_atTop N).and_frequently hOften).exists
  have hkNat : 2 * (k / 2) = k := by omega
  have hkReal : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkNat
  have hExp : (k : ℝ) / 2 = ((k / 2 : ℕ) : ℝ) := by linarith
  change ε ≤ ∑ n ∈ Finset.range N, (fourierCoefficient f.val (n + 1)).re /
    ((n + 1 : ℕ) : ℝ) ^ ((k : ℝ) / 2)
  rw [hExp]
  simpa only [Real.rpow_natCast, dirichletPrefix] using hTest N hN hB

end OMA.R_mo_496227_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
