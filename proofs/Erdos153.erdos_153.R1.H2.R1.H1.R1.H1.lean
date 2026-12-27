import OMAReductions.R_Erdos153_erdos_153_R1_H2_R1_H1_R1

open Finset
open scoped Pointwise

/-- Shift nonzero signed differences into the interval [0, 2D] with D removed. -/
private lemma sidon_diameter (A : Finset ℕ) (hA : A.Nonempty) (hs : IsSidon (A : Set ℕ)) :
    A.card * A.card - A.card ≤ 2 * (A.max' hA - A.min' hA) := by
  let D := A.max' hA - A.min' hA
  have bounds (x : ℕ) (hx : x ∈ A) : A.min' hA ≤ x ∧ x ≤ A.max' hA :=
    ⟨A.min'_le x hx, A.le_max' x hx⟩
  have hc : A.offDiag.card ≤ ((range (2 * D + 1)).erase D).card := by
    refine card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + D - p.2) ?_ ?_
    · intro p hp
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hp
      have := bounds p.1 hx
      have := bounds p.2 hy
      change p.1 + D - p.2 ∈ (range (2 * D + 1)).erase D
      rw [mem_erase, mem_range]
      dsimp [D]
      omega
    · intro p hp q hq he
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hp
      obtain ⟨hu, hv, _⟩ := mem_offDiag.mp hq
      have := bounds p.1 hx
      have := bounds p.2 hy
      have := bounds q.1 hu
      have := bounds q.2 hv
      have heq : p.1 + q.2 = q.1 + p.2 := by
        dsimp [D] at he
        omega
      rcases hs p.1 hx q.1 hu q.2 hv p.2 hy heq with h | h
      · exact Prod.ext h.1 h.2.symm
      · exact (hne h.1).elim
  rw [offDiag_card, card_erase_of_mem (mem_range.mpr (by omega)), card_range] at hc
  exact hc

/-- Squared natural gaps dominate the telescoping sum between any two members. -/
private lemma gap_energy (S : Finset ℕ) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    y - x ≤ ∑ i : Fin (S.card - 1),
      ((S.orderIsoOfFin rfl ⟨i.val + 1, by omega⟩ : ℕ) -
       (S.orderIsoOfFin rfl ⟨i.val, by omega⟩ : ℕ)) ^ 2 := by
  have hpos : 0 < S.card := card_pos.mpr ⟨x, hx⟩
  let e := S.orderIsoOfFin rfl
  let u (j : ℕ) : ℕ := if h : j < S.card then (e ⟨j, h⟩ : ℕ) else 0
  have first : u 0 ≤ x := by
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have le := e.monotone (show (⟨0, hpos⟩ : Fin S.card) ≤ i from Nat.zero_le _)
    rw [hi] at le
    simp only [u, dif_pos hpos]
    exact le
  have last : y ≤ u (S.card - 1) := by
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    have h : S.card - 1 < S.card := by omega
    have le := e.monotone (show i ≤ (⟨S.card - 1, h⟩ : Fin S.card) from
      (show i.val ≤ S.card - 1 by omega))
    rw [hi] at le
    simp only [u, dif_pos h]
    exact le
  have telescoping (n : ℕ) :
      u n ≤ u 0 + ∑ j ∈ range n, (u (j+1) - u j)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h : u (n+1) - u n ≤ (u (n+1) - u n)^2 := Nat.le_self_pow (by decide) _
      omega
  have h := telescoping (S.card - 1)
  rw [← Fin.sum_univ_eq_sum_range (fun j => (u (j+1) - u j)^2)] at h
  refine le_trans (b := ∑ i : Fin (S.card - 1), (u (i.val+1) - u i.val)^2) (by omega) ?_
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  simp only [u, dif_pos (show i.val + 1 < S.card by omega),
    dif_pos (show i.val < S.card by omega), e]

theorem OMA.solution : OMA.R_Erdos153_erdos_153_R1_H2_R1_H1_R1.H1 := by
  refine ⟨3, ?_⟩
  intro n hn A hA hcard hs _
  have h := sidon_diameter A hA hs
  rw [hcard] at h
  have lower : n * (n + 1) / 2 ≤ n * n - n := by
    have : n * (n + 1) + 2 * n ≤ 2 * (n * n) := by nlinarith
    omega
  have lo : A.min' hA + A.min' hA ∈ A + A := add_mem_add (A.min'_mem hA) (A.min'_mem hA)
  have hi : A.max' hA + A.max' hA ∈ A + A := add_mem_add (A.max'_mem hA) (A.max'_mem hA)
  exact le_trans (by omega) (gap_energy (A + A) lo hi)
