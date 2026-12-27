import OMAStatements.S_boolean_bohnenblust_hille_uniform

/-
Reduction of `boolean-bohnenblust-hille-uniform` via the exact degree-1 Bohnenblust-Hille
inequality (`BH_1 = 1`) and positive homogeneity normalization to the unit ball `|f x| ≤ 1`:
- `H1`: (i) Every degree-`≤ 1` function `f : {±1}ⁿ → ℝ` bounded by `M` satisfies `bhNorm f 1 ≤ M`;
  (ii) for every `d ≥ 1` and `C ≥ 0`, a uniform bound `bhNorm g (2d/(d+1)) ≤ C` on degree-`≤ d`
  functions with `|g x| ≤ 1` scales to `bhNorm f (2d/(d+1)) ≤ C * M` whenever `|f x| ≤ M`.
- `H2`: The equivalent uniform Boolean Bohnenblust-Hille bound restricted to degrees `d ≥ 2` on
  the unit ball `|f x| ≤ 1`.
-/

namespace OMA.R_boolean_bohnenblust_hille_uniform_R1

open OMA.S_boolean_bohnenblust_hille_uniform

def H1 : Prop :=
  (∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    (∀ S : Finset (Fin n), 1 < S.card → fourier f S = 0) →
    ∀ M : ℝ, (∀ x, |f x| ≤ M) → bhNorm f (2 * (1 : ℕ) / ((1 : ℕ) + 1)) ≤ M) ∧
  (∀ (d n : ℕ) (f : (Fin n → Bool) → ℝ) (M C : ℝ), 1 ≤ d → 0 ≤ C →
    (∀ S : Finset (Fin n), d < S.card → fourier f S = 0) →
    (∀ x, |f x| ≤ M) →
    (∀ g : (Fin n → Bool) → ℝ,
      (∀ S : Finset (Fin n), d < S.card → fourier g S = 0) →
      (∀ x, |g x| ≤ 1) → bhNorm g (2 * d / (d + 1)) ≤ C) →
    bhNorm f (2 * d / (d + 1)) ≤ C * M)

def H2 : Prop :=
  ∃ C : ℝ, ∀ (d n : ℕ) (f : (Fin n → Bool) → ℝ), 2 ≤ d →
    (∀ S : Finset (Fin n), d < S.card → fourier f S = 0) →
    (∀ x, |f x| ≤ 1) → bhNorm f (2 * d / (d + 1)) ≤ C

theorem main : H1 → H2 → type_of% @OMA.S_boolean_bohnenblust_hille_uniform.main := by
  intro h1 h2
  rcases h1 with ⟨hdeg1, hscale⟩
  rcases h2 with ⟨C, hC⟩
  refine ⟨max C 1, fun d n f hd hdeg M hM => ?_⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (f (fun _ => false))) (hM (fun _ => false))
  have h1le : (1 : ℝ) ≤ max C 1 := le_max_right C 1
  by_cases hd1 : d = 1
  · subst hd1
    have hbh : bhNorm f (2 * (1 : ℕ) / ((1 : ℕ) + 1)) ≤ M := hdeg1 n f hdeg M hM
    nlinarith
  · have hd2 : 2 ≤ d := by omega
    have hC0 : (0 : ℝ) ≤ max C 1 := le_trans (by norm_num) h1le
    exact hscale d n f M (max C 1) hd hC0 hdeg hM (fun g hg hg1 =>
      le_trans (hC d n g hd2 hg hg1) (le_max_left C 1))

end OMA.R_boolean_bohnenblust_hille_uniform_R1
