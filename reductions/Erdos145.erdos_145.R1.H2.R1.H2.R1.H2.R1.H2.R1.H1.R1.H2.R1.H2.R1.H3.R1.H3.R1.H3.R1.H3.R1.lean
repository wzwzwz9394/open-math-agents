import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Split the lower critical strip X^(299/500) <= U*V <= X^(640/1000) at
U*V = X^(630/1000). The upper sub-strip H1 is closed by the 4x4 determinant
method (exponent 2/3 - 0.630/9 < 299/500), and the lower sub-strip H2 is the
6x6 determinant regime with M ~ X^(4/7) and margin >= 0.0057 on every term. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
open Finset

/-- Upper sub-strip: U, V in [X^(29/100), X^(40/100)] and
X^(630/1000) <= U * V <= X^(640/1000), exponent 299/500 (4x4 determinant regime). -/
def H1 : Prop :=
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  ∃ C : ℝ, 0 < C ∧ ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
    X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
    X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
    X ^ 630 ≤ (U * V) ^ 1000 → (U * V) ^ 1000 ≤ X ^ 640 →
    h ≤ Nat.log 2 X →
    (diagQuadCount X U V h : ℝ) ^ 500 ≤ C * (X : ℝ) ^ 299

/-- Lower sub-strip: U, V in [X^(29/100), X^(40/100)] and
X^(299/500) <= U * V <= X^(630/1000), exponent 299/500 (6x6 determinant regime). -/
def H2 : Prop :=
  let diagQuadCount (X U V h : ℕ) : ℕ :=
    ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
      ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
        Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h).card
  ∃ C : ℝ, 0 < C ∧ ∀ X U V h : ℕ, 100 ≤ X → 1 ≤ U → 1 ≤ V → 1 ≤ h →
    X ^ 29 ≤ U ^ 100 → U ^ 100 ≤ X ^ 40 →
    X ^ 29 ≤ V ^ 100 → V ^ 100 ≤ X ^ 40 →
    X ^ 299 ≤ (U * V) ^ 500 → (U * V) ^ 1000 ≤ X ^ 630 →
    h ≤ Nat.log 2 X →
    (diagQuadCount X U V h : ℝ) ^ 500 ≤ C * (X : ℝ) ^ 299

theorem main : H1 → H2 →
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2
  obtain ⟨C1, hC1, hb1⟩ := h1
  obtain ⟨C2, hC2, hb2⟩ := h2
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  intro X U V h hX hU hV hh hUlo hUhi hVlo hVhi hUVlo hUVhi hhlog
  by_cases hmid : X ^ 630 ≤ (U * V) ^ 1000
  · exact le_trans (hb1 X U V h hX hU hV hh hUlo hUhi hVlo hVhi hmid hUVhi hhlog)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact le_trans (hb2 X U V h hX hU hV hh hUlo hUhi hVlo hVhi hUVlo (le_of_not_ge hmid) hhlog)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
