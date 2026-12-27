import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! H2 of OeisA34693.exists_k.R1.H2.R2.H2.R1.H4.R1.H2.R1.H2.R1: explicit witnesses for m up to 4340. -/

namespace OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

open OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1

private theorem block_4251 (m : ℕ) (hlo : 4251 ≤ m) (hhi : m ≤ 4275) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨14, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_4276 (m : ℕ) (hlo : 4276 ≤ m) (hhi : m ≤ 4300) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_4301 (m : ℕ) (hlo : 4301 ≤ m) (hhi : m ≤ 4325) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨18, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_4326 (m : ℕ) (hlo : 4326 ≤ m) (hhi : m ≤ 4340) :
    ∃ k < 4 * m, (4 * m * k + 1).Prime := by
  interval_cases m
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

def H1 : Prop := ∀ m : ℕ, 4250 < m → m ≤ 4340 → ∃ k < 4 * m, (4 * m * k + 1).Prime

def H2 : Prop := ∀ m : ℕ, 4340 < m → ∃ k < 4 * m, (4 * m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  rcases Nat.lt_or_ge m 4276 with g4275 | g4275
  · exact block_4251 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 4301 with g4300 | g4300
  · exact block_4276 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 4326 with g4325 | g4325
  · exact block_4301 m (by omega) (by omega)
  exact block_4326 m (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro hA hB m s0
  by_cases hle : m ≤ 4340
  · exact hA m (by omega) hle
  · exact hB m (by omega)

end OMA.R_OeisA34693_exists_k_R1_H2_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
