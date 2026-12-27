import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H2_R1
import Mathlib

open Finset Arxiv.«2607.08366»

theorem OMA.solution :
    OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H2_R1.H1 := by
  intro n N _ hNodd A _ ⟨h0A, x, hxA, hx0, hnxA⟩ hvalid
  have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hx_ne_nx : x ≠ -x := by
    intro heq
    have h2x : (2 : ZMod N) * x = 0 := by
      calc
        (2 : ZMod N) * x = x + x := two_mul x
        _ = x + (-x) := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel x
    set k : ℕ := (N + 1) / 2
    have hk2 : k * 2 = N + 1 := by omega
    have hkx : x = 0 := by
      calc
        x = (1 : ZMod N) * x := (one_mul x).symm
        _ = ((N : ZMod N) + 1) * x := by rw [ZMod.natCast_self, zero_add]
        _ = (((N + 1 : ℕ) : ZMod N)) * x := by push_cast; rfl
        _ = (((k * 2 : ℕ) : ZMod N)) * x := by rw [hk2]
        _ = (k : ZMod N) * ((2 : ZMod N) * x) := by push_cast; ring
        _ = 0 := by rw [h2x, mul_zero]
    exact hx0 hkx
  let B := ((A.erase 0).erase x).erase (-x)
  have hx_er0 : x ∈ A.erase 0 := Finset.mem_erase.mpr ⟨hx0, hxA⟩
  have hnx_erx : -x ∈ (A.erase 0).erase x :=
    Finset.mem_erase.mpr ⟨hx_ne_nx.symm, Finset.mem_erase.mpr ⟨hnx0, hnxA⟩⟩
  have hA_decomp : insert (0 : ZMod N) (insert x (insert (-x) B)) = A := by
    dsimp [B]
    rw [Finset.insert_erase hnx_erx, Finset.insert_erase hx_er0, Finset.insert_erase h0A]
  have hnx_not_B : -x ∉ B := Finset.notMem_erase (-x) _
  have hx_not_ins : x ∉ insert (-x) B := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hx_ne_nx, fun h => (Finset.notMem_erase x (A.erase 0)) (Finset.mem_of_mem_erase h)⟩
  have h0_not_ins : (0 : ZMod N) ∉ insert x (insert (-x) B) := by
    simp only [Finset.mem_insert, not_or]
    refine ⟨hx0.symm, hnx0.symm, ?_⟩
    intro h
    exact (Finset.notMem_erase 0 A) (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  let m : ZMod N → ℕ := fun a => if a = 0 then 3 else if a = x ∨ a = -x then 0 else 1
  have hmB : ∀ a ∈ B, m a = 1 := by
    intro a ha
    have ha_nx : a ≠ -x := fun h => hnx_not_B (h ▸ ha)
    have ha_x : a ≠ x := fun h => hx_not_ins (Finset.mem_insert_of_mem (h ▸ ha))
    have ha_0 : a ≠ 0 := fun h =>
      h0_not_ins (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h ▸ ha)))
    dsimp [m]
    simp [ha_0, ha_x, ha_nx]
  have hsum1 : ∑ a ∈ A, m a = #A := by
    rw [← hA_decomp, Finset.sum_insert h0_not_ins, Finset.sum_insert hx_not_ins,
      Finset.sum_insert hnx_not_B, Finset.card_insert_of_notMem h0_not_ins,
      Finset.card_insert_of_notMem hx_not_ins, Finset.card_insert_of_notMem hnx_not_B]
    have hB1 : ∑ a ∈ B, m a = #B := by
      calc
        ∑ a ∈ B, m a = ∑ _a ∈ B, 1 := Finset.sum_congr rfl hmB
        _ = #B := by simp
    have hm0 : m 0 = 3 := by dsimp [m]; simp
    have hmx : m x = 0 := by dsimp [m]; simp [hx0]
    have hmnx : m (-x) = 0 := by dsimp [m]; simp [hnx0]
    rw [hm0, hmx, hmnx, hB1]
    omega
  have hsum2 : ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a := by
    rw [← hA_decomp, Finset.sum_insert h0_not_ins, Finset.sum_insert hx_not_ins,
      Finset.sum_insert hnx_not_B, Finset.sum_insert h0_not_ins, Finset.sum_insert hx_not_ins,
      Finset.sum_insert hnx_not_B]
    have hB2 : ∑ a ∈ B, (m a : ZMod N) * a = ∑ a ∈ B, a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hmB a ha, Nat.cast_one, one_mul]
    have hm0 : m 0 = 3 := by dsimp [m]; simp
    have hmx : m x = 0 := by dsimp [m]; simp [hx0]
    have hmnx : m (-x) = 0 := by dsimp [m]; simp [hnx0]
    rw [hm0, hmx, hmnx, hB2]
    ring
  have h1 : m 0 = 1 := hvalid m hsum1 hsum2 0 h0A
  have hm0 : m 0 = 3 := by dsimp [m]; simp
  omega
