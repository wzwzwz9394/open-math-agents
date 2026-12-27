import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos145.erdos_145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: every d in the range has d * d > L, so it divides v + j for at most one j in (0, L),
-- and the counted j inject into Ioc (L / 8) S with S = Nat.sqrt (16 (v + L) / L). From
-- 512 v ≤ L ^ 3 we get 32 S ^ 2 ≤ L ^ 2 + 512, which forces 16 (S - L / 8) ≤ L for L ≥ 16384.

open Finset in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro L v hL hv
  set S := Nat.sqrt (16 * (v + L) / L) with hS
  set F := (Ioo 0 L).filter (fun j => ∃ d ∈ Ioc (L / 8) S, d * d ∣ v + j) with hF
  have hex : ∀ j ∈ F, ∃ d, d ∈ Ioc (L / 8) S ∧ d * d ∣ v + j := by
    intro j hj
    obtain ⟨_, d, hd, hdd⟩ := mem_filter.mp hj
    exact ⟨d, hd, hdd⟩
  choose! f hf hfd using hex
  have hbig : ∀ j ∈ F, L < f j * f j := by
    intro j hj
    have h1 := mem_Ioc.mp (hf j hj)
    have h8 : L < 8 * f j := by omega
    have h9 : 8 ≤ f j := by omega
    nlinarith
  have hinj : Set.InjOn f (F : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq
    rw [mem_coe] at hj1 hj2
    have r1 := mem_Ioo.mp (mem_filter.mp hj1).1
    have r2 := mem_Ioo.mp (mem_filter.mp hj2).1
    have d1 := hfd j1 hj1
    have d2 := hfd j2 hj2
    rw [heq] at d1
    have hb := hbig j2 hj2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have hd := Nat.dvd_sub d2 d1
      rw [show v + j2 - (v + j1) = j2 - j1 by omega] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · have hd := Nat.dvd_sub d1 d2
      rw [show v + j1 - (v + j2) = j1 - j2 by omega] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  have hmaps : Set.MapsTo f (F : Set ℕ) (Ioc (L / 8) S : Set ℕ) := by
    intro j hj
    exact mem_coe.mpr (hf j (mem_coe.mp hj))
  have hcard : F.card ≤ (Ioc (L / 8) S).card := card_le_card_of_injOn f hmaps hinj
  rw [Nat.card_Ioc] at hcard
  have hS2 : S * S ≤ 16 * (v + L) / L := Nat.sqrt_le _
  have hW : 16 * (v + L) / L * L ≤ 16 * (v + L) := Nat.div_mul_le_self _ _
  have hSSL : S * S * L ≤ 16 * (v + L) := le_trans (Nat.mul_le_mul_right L hS2) hW
  have h3 : (32 * (S * S)) * L ≤ (L ^ 2 + 512) * L := by nlinarith
  have h32 : 32 * (S * S) ≤ L ^ 2 + 512 := Nat.le_of_mul_le_mul_right h3 (by omega)
  have hSL : S ≤ L := by nlinarith
  by_contra hc
  have h16 : 3 * L ≤ 16 * S + 13 := by omega
  have hsq : (3 * L) * (3 * L) ≤ (16 * S + 13) * (16 * S + 13) := Nat.mul_le_mul h16 h16
  have hLL : 16384 * L ≤ L * L := Nat.mul_le_mul_right L hL
  nlinarith
