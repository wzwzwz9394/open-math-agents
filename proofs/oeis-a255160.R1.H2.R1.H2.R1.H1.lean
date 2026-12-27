import OMAReductions.R_oeis_a255160_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
private theorem residues : ∀ a b : Fin 9,
    let v := (16 * a.val ^ 2 + (2 * b.val + 1) ^ 2) % 9
    v ≠ 3 ∧ v ≠ 6 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a255160_R1_H2_R1_H2_R1.H1 := by
  intro m x t hm hx
  have he : 2 ∣ t * (t + 1) := by
    rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨k+1, by omega⟩ _
  have eq : 8*m+1 = 16*x^2 + (2*t+1)^2 := by
    rw [← hx]
    nlinarith [Nat.mul_div_cancel' he]
  have h := residues ⟨x%9, Nat.mod_lt _ (by decide)⟩ ⟨t%9, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [eq] at hm
  have r : 16 * (x % 9) ^ 2 + (2 * (t % 9) + 1) ^ 2 ≡
      16 * x ^ 2 + (2*t+1)^2 [MOD 9] :=
    (((Nat.mod_modEq x 9).pow 2).mul_left 16).add
      ((((Nat.mod_modEq t 9).mul_left 2).add_right 1).pow 2)
  exact hm.elim (fun e => h.1 (Eq.trans r e)) (fun e => h.2 (Eq.trans r e))
