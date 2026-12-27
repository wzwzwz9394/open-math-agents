import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
-- Credit: @bigdegenenergy
import Mathlib

-- Credit: @xterLeVrai
-- Original proof: @bigdegenenergy

private def radius (v : Fin 3 → ℤ) (N : ℕ) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = (N : ℤ) ^ 2

private lemma residue (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rcases Int.even_or_odd x with ⟨t, rfl⟩ | ho
  · rw [show (t + t) ^ 2 = 4 * t ^ 2 by ring]
    omega
  · rw [Int.sq_mod_four_eq_one_of_odd ho]
    obtain ⟨t, rfl⟩ := ho
    omega

-- At most three odd coordinates, so this congruence fixes their number.
private lemma countOdd {v N} (h : radius v N) :
    v 0 % 2 + v 1 % 2 + v 2 % 2 = (N : ℤ) % 2 := by
  unfold radius at h
  have hc := congrArg (· % 4) h
  rw [Int.add_emod, Int.add_emod (v 0 ^ 2) (v 1 ^ 2)] at hc
  simp only [residue] at hc
  omega

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN a p q s ha hp hq hs hf
    change radius a N at ha
    change radius p N at hp
    change radius q N at hq
    change radius s N at hs
    have hn : N % 2 = 0 := by
      have hp' := countOdd hp
      have hq' := countOdd hq
      have hs' := countOdd hs
      have hsum := congrArg₂ (· + ·) (congrArg₂ (· + ·) (hf 0) (hf 1)) (hf 2)
      omega
    have evenCoord {v} (h : radius v N) (j : Fin 3) : v j = 2 * (v j / 2) := by
      have hc := countOdd h
      fin_cases j <;> simp <;> omega
    have half {v} (h : radius v N) : radius (fun j => v j / 2) (N / 2) := by
      have h0 := evenCoord h 0
      have h1 := evenCoord h 1
      have h2 := evenCoord h 2
      unfold radius at h ⊢
      rw [h0, h1, h2, show (N : ℤ) = 2 * ((N / 2 : ℕ) : ℤ) by omega] at h
      apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
      linear_combination h
    apply ih (N / 2) (by omega) (by omega)
      (fun j => a j / 2) (fun j => p j / 2) (fun j => q j / 2) (fun j => s j / 2)
      (half ha) (half hp) (half hq) (half hs)
    intro j
    have hh := hf j
    rw [evenCoord ha j, evenCoord hp j, evenCoord hq j, evenCoord hs j] at hh
    omega
