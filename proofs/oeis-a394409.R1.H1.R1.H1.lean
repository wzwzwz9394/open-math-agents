import OMAReductions.R_oeis_a394409_R1_H1_R1
import Mathlib

open OMA.S_oeis_a394409

theorem OMA.solution : OMA.R_oeis_a394409_R1_H1_R1.H1 := by
  intro a ha0 hleast p hp hp2 N hN1
  have hp_eq : p = 2 := by
    have := hp.two_le
    omega
  subst hp_eq
  interval_cases N
  · exact ⟨0, le_rfl, by simp [ha0]⟩
  · refine ⟨1, le_rfl, ?_⟩
    simp only [show (1 : ℕ) % 2 = 1 by decide, ↓reduceIte]
    have h10 := (hleast 1 0 (by decide) (by decide)).1
    have h10_even : 2 ∣ a 1 0 := by
      have hg := h10.2.2 0 0 (by decide) (Or.inl (by decide)) (Or.inl ⟨rfl, Or.inl rfl⟩)
      rw [ha0] at hg
      have hd2 : Nat.gcd (a 1 0) 2 ∣ 2 := Nat.gcd_dvd_right (a 1 0) 2
      have hle2 : Nat.gcd (a 1 0) 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
      have hge2 : Nat.gcd (a 1 0) 2 = 2 := by omega
      have hd := Nat.gcd_dvd_left (a 1 0) 2
      rwa [hge2] at hd
    have h11 := (hleast 1 1 (by decide) (by decide)).1
    have hg := h11.2.2 0 0 (by decide) (Or.inl (by decide)) (Or.inl ⟨rfl, Or.inr rfl⟩)
    rw [ha0] at hg
    have hd2 : Nat.gcd (a 1 1) 2 ∣ 2 := Nat.gcd_dvd_right (a 1 1) 2
    have hle2 : Nat.gcd (a 1 1) 2 ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have hge2 : Nat.gcd (a 1 1) 2 = 2 := by omega
    have hd := Nat.gcd_dvd_left (a 1 1) 2
    rwa [hge2] at hd
