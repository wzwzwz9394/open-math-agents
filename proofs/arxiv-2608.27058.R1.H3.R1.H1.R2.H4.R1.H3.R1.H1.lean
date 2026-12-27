import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset

private def powerSum (m n : ℕ) : ℤ :=
  ((List.range m).map fun i => (-1 : ℤ) ^ (i + 1) * ((i + 1 : ℕ) : ℤ) ^ n).sum

private theorem cast_powerSum (q m n : ℕ) :
    (powerSum m n : ZMod q) =
      ∑ i ∈ range m, (-1 : ZMod q) ^ (i + 1) * ((i + 1 : ℕ) : ZMod q) ^ n := by
  induction m with
  | zero => simp [powerSum]
  | succ m ih =>
    rw [powerSum, List.range_succ, List.map_append, List.sum_append, ← powerSum,
      Int.cast_add, ih, sum_range_succ]
    simp

private def base (p n : ℕ) : ℤ := powerSum (p / 2) n


private def baseClear (p a : ℕ) : Prop :=
  base p a % p ≠ 0 ∨ base p (a + 1) % p ≠ 0

private instance (p a : ℕ) : Decidable (baseClear p a) := by
  unfold baseClear
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check101_0 :
    ∀ i : Fin 29, baseClear 101 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check101 (i : ℕ) (hi : i < 29) : baseClear 101 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check101_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check103_0 :
    ∀ i : Fin 30, baseClear 103 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check103 (i : ℕ) (hi : i < 30) : baseClear 103 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check103_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check107_0 :
    ∀ i : Fin 32, baseClear 107 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check107 (i : ℕ) (hi : i < 32) : baseClear 107 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check107_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check109_0 :
    ∀ i : Fin 33, baseClear 109 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check109 (i : ℕ) (hi : i < 33) : baseClear 109 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check109_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check113_0 :
    ∀ i : Fin 35, baseClear 113 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check113 (i : ℕ) (hi : i < 35) : baseClear 113 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check113_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check127_0 :
    ∀ i : Fin 42, baseClear 127 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check127 (i : ℕ) (hi : i < 42) : baseClear 127 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check127_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check131_0 :
    ∀ i : Fin 44, baseClear 131 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check131 (i : ℕ) (hi : i < 44) : baseClear 131 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check131_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check137_0 :
    ∀ i : Fin 47, baseClear 137 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check137 (i : ℕ) (hi : i < 47) : baseClear 137 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check137_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check139_0 :
    ∀ i : Fin 48, baseClear 139 (42 + 2 * (0 + i.val)) := by
  decide +kernel

private theorem check139 (i : ℕ) (hi : i < 48) : baseClear 139 (42 + 2 * i) := by
  simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check139_0 ⟨i - 0, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check149_0 :
    ∀ i : Fin 48, baseClear 149 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check149_48 :
    ∀ i : Fin 5, baseClear 149 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check149 (i : ℕ) (hi : i < 53) : baseClear 149 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check149_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check149_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check151_0 :
    ∀ i : Fin 48, baseClear 151 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check151_48 :
    ∀ i : Fin 6, baseClear 151 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check151 (i : ℕ) (hi : i < 54) : baseClear 151 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check151_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check151_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check157_0 :
    ∀ i : Fin 48, baseClear 157 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check157_48 :
    ∀ i : Fin 9, baseClear 157 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check157 (i : ℕ) (hi : i < 57) : baseClear 157 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check157_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check157_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check163_0 :
    ∀ i : Fin 48, baseClear 163 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check163_48 :
    ∀ i : Fin 12, baseClear 163 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check163 (i : ℕ) (hi : i < 60) : baseClear 163 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check163_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check163_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check167_0 :
    ∀ i : Fin 48, baseClear 167 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check167_48 :
    ∀ i : Fin 14, baseClear 167 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check167 (i : ℕ) (hi : i < 62) : baseClear 167 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check167_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check167_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check173_0 :
    ∀ i : Fin 48, baseClear 173 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check173_48 :
    ∀ i : Fin 17, baseClear 173 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check173 (i : ℕ) (hi : i < 65) : baseClear 173 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check173_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check173_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check179_0 :
    ∀ i : Fin 48, baseClear 179 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check179_48 :
    ∀ i : Fin 20, baseClear 179 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check179 (i : ℕ) (hi : i < 68) : baseClear 179 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check179_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check179_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check181_0 :
    ∀ i : Fin 48, baseClear 181 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check181_48 :
    ∀ i : Fin 21, baseClear 181 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check181 (i : ℕ) (hi : i < 69) : baseClear 181 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check181_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check181_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check191_0 :
    ∀ i : Fin 48, baseClear 191 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check191_48 :
    ∀ i : Fin 26, baseClear 191 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check191 (i : ℕ) (hi : i < 74) : baseClear 191 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check191_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check191_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check193_0 :
    ∀ i : Fin 48, baseClear 193 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check193_48 :
    ∀ i : Fin 27, baseClear 193 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check193 (i : ℕ) (hi : i < 75) : baseClear 193 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check193_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check193_48 ⟨i - 48, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check197_0 :
    ∀ i : Fin 48, baseClear 197 (42 + 2 * (0 + i.val)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check197_48 :
    ∀ i : Fin 29, baseClear 197 (42 + 2 * (48 + i.val)) := by
  decide +kernel

private theorem check197 (i : ℕ) (hi : i < 77) : baseClear 197 (42 + 2 * i) := by
  by_cases h0 : i < 48
  · simpa only [Fin.val_mk, show 0 + (i - 0) = i by omega] using check197_0 ⟨i - 0, by omega⟩
  simpa only [Fin.val_mk, show 48 + (i - 48) = i by omega] using check197_48 ⟨i - 48, by omega⟩

set_option maxHeartbeats 4000000 in
private theorem finite_checked :
    ∀ p : ℕ, p.Prime → 101 ≤ p → p < 199 → ∀ a : ℕ, 42 ≤ a → a < p - 1 → Even a →
      ¬ ((base p a : ZMod p) = 0 ∧ (base p (a + 1) : ZMod p) = 0) := by
  intro p hp hlo hhi a ha hab he hbase
  let i := (a - 42) / 2
  have heq : a = 42 + 2 * i := by
    obtain ⟨k, hk⟩ := he
    dsimp [i]
    omega
  rw [heq] at hbase
  have clear : baseClear p (42 + 2 * i) := by
    interval_cases p <;> norm_num at hp
    · exact check101 i (by omega)
    · exact check103 i (by omega)
    · exact check107 i (by omega)
    · exact check109 i (by omega)
    · exact check113 i (by omega)
    · exact check127 i (by omega)
    · exact check131 i (by omega)
    · exact check137 i (by omega)
    · exact check139 i (by omega)
    · exact check149 i (by omega)
    · exact check151 i (by omega)
    · exact check157 i (by omega)
    · exact check163 i (by omega)
    · exact check167 i (by omega)
    · exact check173 i (by omega)
    · exact check179 i (by omega)
    · exact check181 i (by omega)
    · exact check191 i (by omega)
    · exact check193 i (by omega)
    · exact check197 i (by omega)
  have zero {z : ℤ} (h : (z : ZMod p) = 0) : z % p = 0 :=
    Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  exact clear.elim (fun h => h (zero hbase.1)) (fun h => h (zero hbase.2))

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1_H3_R1.H1 := by
  with_unfolding_all exact finite_checked
