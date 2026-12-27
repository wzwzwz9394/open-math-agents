import OMAReductions.R_wpc_vp_vs_vnp_R2

/-!
Split H3 at p = 300.
-/

namespace OMA.R_wpc_vp_vs_vnp_R2_H3_R1

open OMA.S_wpc_vp_vs_vnp
open scoped Classical

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact p.Prime], p ≠ 2 →
    ¬ IsVP (σ := fun n => Fin n × Fin n)
      (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) (AlgebraicClosure (ZMod p))).permanent)

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact p.Prime], p ≠ 2 →
    ¬ IsVP (σ := fun n => Fin n × Fin n)
      (fun n => (Matrix.mvPolynomialX (Fin n) (Fin n) (AlgebraicClosure (ZMod p))).permanent)

theorem main : H1 → H2 → OMA.R_wpc_vp_vs_vnp_R2.H3 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_wpc_vp_vs_vnp_R2_H3_R1
