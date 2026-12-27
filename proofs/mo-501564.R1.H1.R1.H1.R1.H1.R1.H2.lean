import OMAReductions.R_mo_501564_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Pell Pell.Solution₁

private def returnExponents {d : ℤ} (f : Solution₁ d) (m : ℤ) : AddSubgroup ℤ where
  carrier := {n | m ∣ (f ^ n).y}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change m ∣ (f ^ a).y at ha
    change m ∣ (f ^ b).y at hb
    change m ∣ (f ^ (a + b)).y
    rw [zpow_add, y_mul]
    exact dvd_add (hb.mul_left _) (ha.mul_right _)
  neg_mem' := by
    intro a ha
    change m ∣ (f ^ a).y at ha
    change m ∣ (f ^ (-a)).y
    simpa only [zpow_neg, y_inv, dvd_neg] using ha

private theorem rankOfExists {d : ℤ} {m : ℕ} {f : Solution₁ d}
    (hex : ∃ n : ℕ, 0 < n ∧ (m : ℤ) ∣ (f ^ n).y) :
    0 < (sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}) ∧ ∀ n : ℕ, (m : ℤ) ∣ (f ^ n).y ↔ (sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}) ∣ n := by
  let G := returnExponents f m
  obtain ⟨z, hz⟩ := Int.subgroup_cyclic G
  let r := z.natAbs
  have hG : G = AddSubgroup.zmultiples (r : ℤ) := by
    rw [hz, ← AddSubgroup.zmultiples_eq_closure, Int.zmultiples_natAbs]
  have hmem (n : ℕ) : ((m : ℤ) ∣ (f ^ n).y) ↔ r ∣ n := by
    have h : ((n : ℤ) ∈ G) ↔ r ∣ n := by
      rw [hG, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
    change ((m : ℤ) ∣ (f ^ (n : ℤ)).y) ↔ r ∣ n at h
    simpa only [zpow_natCast] using h
  obtain ⟨n, hn, hnm⟩ := hex
  have hr : 0 < r := Nat.pos_of_dvd_of_pos ((hmem n).mp hnm) hn
  have hmin (n : ℕ) (hn : 0 < n ∧ (m : ℤ) ∣ (f ^ n).y) : r ≤ n :=
    Nat.le_of_dvd hn.1 ((hmem n).mp hn.2)
  have hself : r ∈ {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y} :=
    ⟨hr, (hmem r).mpr dvd_rfl⟩
  have heq : (sInf {n : ℕ | 0 < n ∧ (m : ℤ) ∣ (f ^ n).y}) = r := by
    apply le_antisymm (Nat.sInf_le hself)
    exact hmin _ (Nat.sInf_mem ⟨r, hself⟩)
  rw [heq]
  exact ⟨hr, hmem⟩
private theorem boundedReturn {d : ℤ} (f : Solution₁ d) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ n ≤ m^2 ∧ (m : ℤ) ∣ (f ^ n).y := by
  have : NeZero m := ⟨hm.ne'⟩
  let coord (i : Fin (m^2 + 1)) : ZMod m × ZMod m :=
    (↑(f ^ i.val).x, ↑(f ^ i.val).y)
  have hcard : Fintype.card (ZMod m × ZMod m) < Fintype.card (Fin (m^2 + 1)) := by
    simp [pow_two]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt coord hcard
  have hordered : ∃ i j, i < j ∧ coord i = coord j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  obtain ⟨a, b, hab, habEq⟩ := hordered
  have hab' : a.val < b.val := hab
  have hx : ((f ^ a.val).x : ZMod m) = ((f ^ b.val).x : ZMod m) :=
    congrArg Prod.fst habEq
  have hy : ((f ^ a.val).y : ZMod m) = ((f ^ b.val).y : ZMod m) :=
    congrArg Prod.snd habEq
  refine ⟨b.val - a.val, by omega, by have := b.isLt; omega, ?_⟩
  have hpow : f ^ (b.val - a.val) = f ^ b.val * (f ^ a.val)⁻¹ := by
    rw [← zpow_natCast, Int.natCast_sub hab'.le, zpow_sub]
    simp
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [hpow]
  simp only [y_mul, y_inv, x_inv, Int.cast_add, Int.cast_mul, Int.cast_neg, hx, hy]
  ring


theorem OMA.solution : OMA.R_mo_501564_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d f m hm
  obtain ⟨n, hn, hnle, hndvd⟩ := boundedReturn f m hm
  obtain ⟨hr, hspec⟩ := rankOfExists (m := m) (f := f) ⟨n, hn, hndvd⟩
  have hmem : n ∈ {r : ℕ | 0 < r ∧ (m : ℤ) ∣ (f ^ r).y} := ⟨hn, hndvd⟩
  exact ⟨hr, (Nat.sInf_le hmem).trans hnle, hspec⟩
