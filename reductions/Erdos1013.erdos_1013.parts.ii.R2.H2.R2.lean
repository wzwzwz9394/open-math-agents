import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R2

open Erdos1013

/-- Discrete backward interpolation over n steps. The initial value costs
at most f(k), and the accumulated curvature costs at most n² f(k) / q. -/
private theorem interpolate (f : ℕ → ℕ) (N q : ℕ)
    (mono : ∀ k : ℕ, N ≤ k → f k ≤ f (k + 1))
    (bend : ∀ k : ℕ, N ≤ k →
      q * (f (k + 2) + f k) ≤ (2 * q + 1) * f (k + 1))
    (n k : ℕ) (hk : N + n ≤ k) :
    n * q * f (k + 1) ≤ ((n + 1) * q + n * n) * f k := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h := ih k (by omega)
      have b := Nat.mul_le_mul_left (n + 1) (bend k (by omega))
      have a := Nat.mul_le_mul_left (n * n) (mono k (by omega))
      nlinarith only [h, b, a, Nat.zero_le (n * f (k + 1))]

/-- Eventual monotonicity, obtainable by deleting a vertex of a minimum witness
once existence is supplied by Mycielski's construction. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, N ≤ k → h3 k ≤ h3 (k + 1)

/-- Only positive second differences need control. This allows arbitrarily
large individual increments provided the preceding increment is comparable.
No estimate on the negative part of the second difference is required. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    q * (h3 (k + 2) + h3 k) ≤ (2 * q + 1) * h3 (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H2 := by
  rintro ⟨A, ha⟩ hb m hm
  obtain ⟨B, hB⟩ := hb (4 * m * m) (by nlinarith)
  refine ⟨max A B + 2 * m, fun k hk => ?_⟩
  have h := interpolate h3 (max A B) (4 * m * m)
    (fun i hi => ha i (le_trans (le_max_left _ _) hi))
    (fun i hi => hB i (le_trans (le_max_right _ _) hi)) (2 * m) k hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * m * m by positivity)
  nlinarith only [h]

end OMA.R_Erdos1013_erdos_1013_parts_ii_R2_H2_R2
