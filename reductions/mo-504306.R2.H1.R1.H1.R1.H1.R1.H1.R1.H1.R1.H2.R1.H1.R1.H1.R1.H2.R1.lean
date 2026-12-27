import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open UniqueFactorizationMonoid
open scoped BigOperators Polynomial

/-! Split the Langevin implication into a Belyi polynomial (pure algebra, no abc)
and the abc step on its values. -/

namespace OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Belyi (1979), polynomial form for rational points: there is beta in Q[X] of degree N
-- with beta(z i) in {0, 1} and all finite critical values in {0, 1}. Write beta = F / d.
-- By Riemann-Hurwitz, F * (F - d) has exactly N + 1 distinct roots; the 49 points z i
-- are among them, and T collects the other N - 48 roots (squarefree, integral, by Gauss).
-- The constant e clears the denominators of the cofactor.
def H1 : Prop :=
  ∀ z : Fin 49 → ℕ, Function.Injective z →
    ∃ (F T : ℤ[X]) (d e : ℤ) (k : ℕ), d ≠ 0 ∧ e ≠ 0 ∧ T ≠ 0 ∧
      T.natDegree + 48 ≤ F.natDegree ∧
      F * (F - Polynomial.C d) ∣
        Polynomial.C e * (T * ∏ i, (Polynomial.X - Polynomial.C ((z i : ℕ) : ℤ))) ^ k

-- The abc step (Elkies, Langevin): apply abc to (F(a) - d) + d = F(a) after removing
-- the common factor, which divides d. The radical of F(a) * (F(a) - d) is at most
-- rad(e) * |T(a)| * rad(prod (a - z i)), and |T(a)| is O(a ^ (N - 48)), so abc with
-- eps = 1 / N gives rad(prod (a - z i)) >> a ^ 47, which exceeds a ^ 37.
def H2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c →
    Nat.Coprime a b → (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
  ∀ z : Fin 49 → ℕ, Function.Injective z →
  ∀ (F T : ℤ[X]) (d e : ℤ) (k : ℕ), d ≠ 0 → e ≠ 0 → T ≠ 0 →
    T.natDegree + 48 ≤ F.natDegree →
    F * (F - Polynomial.C d) ∣
      Polynomial.C e * (T * ∏ i, (Polynomial.X - Polynomial.C ((z i : ℕ) : ℤ))) ^ k →
    ∃ C : ℕ, ∀ a : ℕ, (∀ i, z i < a) →
      a ^ 37 ≤ C * radical (∏ i, (a - z i))

theorem main : H1 → H2 →
    OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hbelyi habcstep habc z hz
  obtain ⟨F, T, d, e, k, hd, he, hT, hdeg, hdvd⟩ := hbelyi z hz
  exact habcstep habc z hz F T d e k hd he hT hdeg hdvd

end OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
