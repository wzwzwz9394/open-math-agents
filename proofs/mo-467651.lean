import OMAStatements.S_mo_467651
import Mathlib

namespace OMA.P_mo_467651

open Finset OMA.S_mo_467651

def sg (B : Finset (Fin 6)) (i : Fin 6) : ℤ := if i ∈ B then 1 else -1

def S2 (A0 : Finset (Fin 6)) : Finset (Finset (Fin 6)) :=
  (powersetCard 3 univ).filter (fun B => (B ∩ A0).card = 2)

theorem key_int : ∀ A0 ∈ powersetCard 3 (univ : Finset (Fin 6)), ∀ i : Fin 6,
    ∑ B ∈ S2 A0, sg B i = 3 * sg A0 i := by
  decide +kernel

noncomputable def g (a : Fin 6 → ℝ) (B : Finset (Fin 6)) : ℝ := ∑ i, a i * (sg B i : ℝ)

theorem g_eq (a : Fin 6 → ℝ) (B : Finset (Fin 6)) :
    g a B = ∑ i ∈ B, a i - ∑ i ∈ Bᶜ, a i := by
  simp [g, sg, Finset.sum_ite, sub_eq_add_neg]
  congr 1
  ext i
  simp

theorem no19 (a : Fin 6 → ℝ) : w 6 3 a ≠ 19 := by
  intro hw
  set S := powersetCard 3 (univ : Finset (Fin 6)) with hS
  set P : Finset (Fin 6) → Prop := fun A => ∑ i ∈ Aᶜ, a i ≤ ∑ i ∈ A, a i with hP
  have hc : (S.filter P).card = 19 := by
    simpa only [w, S, powersetCard_eq_filter, powerset_univ, Finset.filter_filter] using hw
  have hc1 : (S.filter (fun A => ¬ P A)).card = 1 := by
    have := Finset.card_filter_add_card_filter_not (s := S) P
    have : S.card = 20 := by rw [hS, card_powersetCard]; rfl
    omega
  obtain ⟨A0, hmem, hu⟩ := (Finset.card_eq_one.1 hc1).imp fun _ => Finset.eq_singleton_iff_unique_mem.1
  obtain ⟨hA0S, hA0P⟩ := mem_filter.1 hmem
  have hzero : ∀ B ∈ S2 A0, g a B = 0 := by
    intro B hB
    obtain ⟨hB1, hB2⟩ := mem_filter.1 hB
    have hc3 : B.card = 3 := (mem_powersetCard.1 hB1).2
    have p1 : P B := by_contra fun h => by
      obtain rfl := hu B (mem_filter.2 ⟨hB1, h⟩)
      simp [hc3] at hB2
    have p2 : P Bᶜ := by_contra fun h => by
      obtain rfl := hu Bᶜ (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by rw [card_compl, hc3]; rfl⟩, h⟩)
      simp at hB2
    simp only [hP, compl_compl] at p1 p2
    rw [g_eq]
    linarith
  have h3 : ∑ B ∈ S2 A0, g a B = 3 * g a A0 := by
    simp only [g]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum]
    have h' : (∑ B ∈ S2 A0, (sg B i : ℝ)) = 3 * (sg A0 i : ℝ) := by
      exact_mod_cast key_int A0 hA0S i
    rw [h']
    ring
  rw [Finset.sum_eq_zero hzero, g_eq] at h3
  exact hA0P (by simp only [hP]; linarith)

end OMA.P_mo_467651

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467651.main) := by
  intro h
  obtain ⟨a, -, -, ha⟩ := h 6 3 19 (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide)
  exact OMA.P_mo_467651.no19 a ha
