import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The determinant bound leaves at most three values to test in each row. -/

private def candidate (D k p q : ℕ) : Prop :=
  let A := 2*D
  let c := A^2-p*q*k^2
  let u := p*(A+k*q)
  let v := q*(A+k*p)
  let X := u/c
  let Y := v/c
  let s := D*X
  let t := D*Y
  let n := 2*D*k*X*Y-1
  let R := (s^2-n).sqrt
  let T := (t^2-n).sqrt
  let a := s-R
  let b := t-T
  let g := a.gcd b
  0 < c ∧ u % c = 0 ∧ v % c = 0 ∧ X.gcd Y = 1 ∧
    R^2+n = s^2 ∧ T^2+n = t^2 ∧ 1 < g ∧ 3*g ≤ a ∧ a < b ∧ 2*D ∣ (b/g)^2-(a/g)^2

instance (D k p q : ℕ) : Decidable (candidate D k p q) := by
  unfold candidate
  infer_instance


private def checked (D : ℕ) : Bool :=
  (List.range' 1 D).all fun k =>
    if k % 2 = 1 then
      (List.range' 4 ((2*D-1)/k-3)).all fun q =>
        let top := ((2*D)^2-1)/(q*k^2)
        (List.range' (top-2) 3).all fun p =>
          if q < p ∧ p ≤ top then !decide (candidate D k p q) else true
    else true

private theorem checked_sound {D k p q : ℕ} (h : checked D = true)
    (hk : k % 2 = 1) (hq : 4 ≤ q) (hqp : q < p)
    (hkq : k*q < 2*D) (hdet : p*q*k^2 < (2*D)^2)
    (hnear : (2*D)^2 ≤ (p+3)*q*k^2) :
    ¬ candidate D k p q := by
  have hk0 : 0 < k := by omega
  have hk2 : k*2 ≤ k*q := Nat.mul_le_mul_left k (show 2 ≤ q by omega)
  have hk_mem : k ∈ List.range' 1 D := List.mem_range'_1.mpr ⟨hk0, by omega⟩
  have hqle : q ≤ (2*D-1)/k := (Nat.le_div_iff_mul_le hk0).mpr (by
    rw [Nat.mul_comm]; omega)
  have hq_mem : q ∈ List.range' 4 ((2*D-1)/k-3) := List.mem_range'_1.mpr ⟨hq, by omega⟩
  let M := q*k^2
  let top := ((2*D)^2-1)/M
  have hM : 0 < M := Nat.mul_pos (by omega) (pow_pos hk0 _)
  have hp_le : p ≤ top := (Nat.le_div_iff_mul_le hM).mpr (by
    change p*(q*k^2) ≤ _
    rw [← Nat.mul_assoc]
    omega)
  have htop : top < p+3 := (Nat.div_lt_iff_lt_mul hM).mpr (by
    change (2*D)^2-1 < (p+3)*(q*k^2)
    rw [← Nat.mul_assoc]
    have : 0 < (2*D)^2 := lt_of_le_of_lt (Nat.zero_le _) hdet
    omega)
  have hp_mem : p ∈ List.range' (top-2) 3 :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hrow := List.all_eq_true.mp h k hk_mem
  simp only [if_pos hk] at hrow
  have hcol := List.all_eq_true.mp hrow q hq_mem
  have hcell := List.all_eq_true.mp hcol p hp_mem
  change (if q < p ∧ p ≤ top then !decide (candidate D k p q) else true) = true at hcell
  rw [if_pos ⟨hqp,hp_le⟩] at hcell
  simpa using hcell

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_40 (D : ℕ) (hlo : 32 < D) (hhi : D ≤ 40) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_48 (D : ℕ) (hlo : 40 < D) (hhi : D ≤ 48) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_56 (D : ℕ) (hlo : 48 < D) (hhi : D ≤ 56) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_64 (D : ℕ) (hlo : 56 < D) (hhi : D ≤ 64) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_72 (D : ℕ) (hlo : 64 < D) (hhi : D ≤ 72) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_80 (D : ℕ) (hlo : 72 < D) (hhi : D ≤ 80) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_88 (D : ℕ) (hlo : 80 < D) (hhi : D ≤ 88) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_96 (D : ℕ) (hlo : 88 < D) (hhi : D ≤ 96) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_104 (D : ℕ) (hlo : 96 < D) (hhi : D ≤ 104) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_112 (D : ℕ) (hlo : 104 < D) (hhi : D ≤ 112) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_120 (D : ℕ) (hlo : 112 < D) (hhi : D ≤ 120) :
    checked D = true := by
  interval_cases D <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private theorem checked_128 (D : ℕ) (hlo : 120 < D) (hhi : D ≤ 128) :
    checked D = true := by
  interval_cases D <;> decide +kernel

theorem OMA.solution : OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro D k p q hD h128 hk hq hqp hkq hdet hnear
  have hchecked : checked D = true := by
    by_cases h40 : D ≤ 40
    · exact checked_40 D hD h40
    by_cases h48 : D ≤ 48
    · exact checked_48 D (by omega) h48
    by_cases h56 : D ≤ 56
    · exact checked_56 D (by omega) h56
    by_cases h64 : D ≤ 64
    · exact checked_64 D (by omega) h64
    by_cases h72 : D ≤ 72
    · exact checked_72 D (by omega) h72
    by_cases h80 : D ≤ 80
    · exact checked_80 D (by omega) h80
    by_cases h88 : D ≤ 88
    · exact checked_88 D (by omega) h88
    by_cases h96 : D ≤ 96
    · exact checked_96 D (by omega) h96
    by_cases h104 : D ≤ 104
    · exact checked_104 D (by omega) h104
    by_cases h112 : D ≤ 112
    · exact checked_112 D (by omega) h112
    by_cases h120 : D ≤ 120
    · exact checked_120 D (by omega) h120
    · exact checked_128 D (by omega) h128
  exact checked_sound hchecked hk hq hqp hkq hdet hnear
