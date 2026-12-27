import OMAReductions.R_mo_487119_R2_H2_R1
import Mathlib

open OMA.S_mo_487119 (finalB)
private def state (k j : ℕ) : ℕ × ℕ :=
  (List.range j).foldl
    (fun s t =>
      let i := t + 1
      (s.1 + Nat.gcd (s.1 + s.2) (s.1 - k + i),
       s.2 + Nat.gcd (s.1 + k - i) (s.2 + i - 1)))
    (k, 1)

private theorem growth (k j : ℕ) : j + 1 ≤ (state k j).2 ∧
    (state k j).2 + 1 ≤ (state k (j + 1)).2 := by
  induction j with
  | zero =>
    simp [state, Nat.gcd_one_right]
  | succ j ih =>
    refine ⟨by omega, ?_⟩
    have h : 0 < (state k (j + 1)).2 + (j + 1 + 1) - 1 := by omega
    have g := Nat.gcd_pos_of_pos_right ((state k (j + 1)).1 + k - (j + 1 + 1)) h
    have eq : (state k (j + 1 + 1)).2 = (state k (j + 1)).2 +
        Nat.gcd ((state k (j + 1)).1 + k - (j + 1 + 1))
          ((state k (j + 1)).2 + (j + 1 + 1) - 1) := by
      unfold state
      rw [List.range_succ, List.foldl_append]
      rfl
    omega

private theorem upper (k j t : ℕ) (hj : j ≤ t) (ht : (state k t).2 = t + 1) :
    (state k j).2 ≤ j + 1 := by
  induction t, hj using Nat.le_induction with
  | base => omega
  | succ t _ ih =>
    have h := growth k t
    exact ih (by omega)

private theorem finite : ∀ j : Fin 150,
    let k := 2*j.val+1
    k ≠ 1 → k ≠ 5 →
    (state k (min 10 (k-1))).2 ≤ min 10 (k-1) + 1 →
    (state k (min 120 (k-1))).2 ≤ min 120 (k-1) + 1 →
    k.Prime ∧ (2*k-1).Prime ∧ (3*k-2).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_487119_R2_H2_R1.H1 := by
  intro k hk ho h1 h5 hf
  let j : Fin 150 := ⟨k / 2, by omega⟩
  have h : 2*j.val+1 = k := by dsimp [j]; omega
  have h' := finite j
  dsimp only at h'
  rw [h] at h'
  have he : (state k (k-1)).2 = k-1+1 := by
    rw [show k-1+1=k by omega]
    exact hf
  exact h' h1 h5 (upper k _ _ (min_le_right _ _) he) (upper k _ _ (min_le_right _ _) he)
