import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1

/-!
Split H1 at k = 302.
-/

namespace OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 < k → k ≤ 302 → k < 6 →
    Asymptotics.IsLittleO Filter.atTop (fun x : ℕ => (Erdos323.f k k x : ℝ))
      (fun x : ℕ => (x : ℝ))

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → k < 6 →
    Asymptotics.IsLittleO Filter.atTop (fun x : ℕ => (Erdos323.f k k x : ℝ))
      (fun x : ℕ => (x : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1.H1 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 302
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1_H1_R1
