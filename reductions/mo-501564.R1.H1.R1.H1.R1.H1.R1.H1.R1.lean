import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy


namespace OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Pell Pell.Solution₁

/-- One bound controls the start, window length, multipliers, and factorial modulus. -/
def H1 : Prop :=
  ∃ B : ℕ, 3 ≤ B ∧ ∀ t : ℕ, B ≤ t →
    ∃ i ≤ B, ∃ a : Fin B,
      let D := (a.val+1)*(t+i)
      let M := 2*D+2
      ∃ y : Fin (M^(4*M^3+3)+1), 0 < y.val ∧
        let z := 1+D*y.val^2
        let x := Nat.sqrt z
        x^2 = z ∧ ¬ (B.factorial ∣ y.val ∧
          (Int.ModEq B.factorial (x : ℤ) 1 ∨ Int.ModEq B.factorial (x : ℤ) (-1)))

/-- The finite square test is equivalent to the prime rank and trace test. -/
def H2 : Prop :=
  ∀ D k : ℕ, 0 < D →
    ((let M := 2*D+2
     ∃ y : Fin (M^(4*M^3+3)+1), 0 < y.val ∧
       let z := 1+D*y.val^2
       let x := Nat.sqrt z
       x^2 = z ∧ ¬ (k ∣ y.val ∧ (Int.ModEq k (x : ℤ) 1 ∨ Int.ModEq k (x : ℤ) (-1)))) ↔
    ∃ c s : ℕ, Squarefree c ∧ 0 < s ∧ c*s^2 = D ∧
      ∃ f : Solution₁ (c : ℤ), IsFundamental f ∧
        let rank (m : ℕ) := sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}
        (∃ p e : ℕ, p.Prime ∧ p ∣ k ∧ p^e ∣ k*s ∧ ¬ rank (p^e) ∣ rank s) ∨
          ¬ (Int.ModEq k (f ^ rank s).x 1 ∨ Int.ModEq k (f ^ rank s).x (-1)))

private theorem visible_of_dvd {y k m : ℕ} {x : ℤ} (hkm : k ∣ m)
    (h : ¬ (k ∣ y ∧ (Int.ModEq k x 1 ∨ Int.ModEq k x (-1)))) :
    ¬ (m ∣ y ∧ (Int.ModEq m x 1 ∨ Int.ModEq m x (-1))) := by
  intro h'
  have hd : (k : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hkm
  exact h ⟨hkm.trans h'.1, h'.2.imp (Int.ModEq.of_dvd hd) (Int.ModEq.of_dvd hd)⟩
theorem main : H1 → H2 → OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨B, hB, hcover⟩ hlocal
  refine ⟨B, B.factorial, B, B, hB, Nat.factorial_pos _, by omega, ?_⟩
  intro t hstart ht
  let T := t.toNat
  have hT : (T : ℤ) = t := Int.toNat_of_nonneg (by omega)
  obtain ⟨i, hi, a, hsq⟩ := hcover T (by omega)
  let D := (a.val+1)*(T+i)
  have hD : 0 < D := Nat.mul_pos (by omega) (by omega)
  obtain ⟨c, s, hc, hs, heq, f, hf, h⟩ := (hlocal D B.factorial hD).mp hsq
  have heq' : (c : ℤ)*(s : ℤ)^2 = (D : ℤ) := by exact_mod_cast heq
  refine ⟨i, Finset.mem_range.mpr (by omega), a, c, s, hc, hs, ?_, f, hf, h⟩
  simpa only [D, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hT] using heq'

theorem squareCover_of_rankCover (hlocal : H2)
    (hwin : OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1.H1) : H1 := by
  obtain ⟨bound, k, gap, start, hb, hk, _, hcover⟩ := hwin
  let B := max (max bound k) (max gap start)
  have hbound : bound ≤ B := (le_max_left ..).trans (le_max_left ..)
  have hkB : k ≤ B := (le_max_right ..).trans (le_max_left ..)
  have hgap : gap ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hstart : start ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨B, hb.trans hbound, ?_⟩
  intro t ht
  obtain ⟨i, hi, a, c, s, hc, hs, heq, f, hf, h⟩ :=
    hcover (t : ℤ) (by exact_mod_cast hstart.trans ht) (by omega)
  let D := (a.val+1)*(t+i)
  have hD : 0 < D := Nat.mul_pos (by omega) (by omega)
  have heq' : (c : ℤ)*(s : ℤ)^2 = (D : ℤ) := by
    simpa only [D, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using heq
  have heq'' : c*s^2 = D := by exact_mod_cast heq'
  obtain ⟨y, hy, hysq, hvis⟩ := (hlocal D k hD).mpr ⟨c, s, hc, hs, heq'', f, hf, h⟩
  exact ⟨i, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hgap, a.castLE hbound,
    y, hy, hysq, visible_of_dvd (Nat.dvd_factorial hk hkB) hvis⟩

end OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1_H1_R1
