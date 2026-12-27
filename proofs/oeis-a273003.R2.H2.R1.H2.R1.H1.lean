import OMAReductions.R_oeis_a273003_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a273003_R2_H2_R1_H2_R1.H1 := by
  intro d hd hpw w hw
  by_cases hw0 : w = 0
  · subst hw0
    exact ⟨0, by decide, 0, by simp⟩
  have hpos : 0 < w := Nat.pos_of_ne_zero hw0
  have hmul : ∀ j < 10, j * w + w ≤ d.length := fun j hj =>
    le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w (by omega)) hw
  by_contra hno
  have hstep : ∀ j (hj : j < 10),
      d[j * w]'(by have := hmul j hj; omega) < d[j * w + w - 1]'(by have := hmul j hj; omega) := by
    intro j hj
    have hjm := hmul j hj
    have hlt1 : j * w < d.length := by omega
    have hlt2 : j * w + w - 1 < d.length := by omega
    have hle : d[j * w]'hlt1 ≤ d[j * w + w - 1]'hlt2 := by
      rcases eq_or_lt_of_le (show j * w ≤ j * w + w - 1 by omega) with heq | hlt
      · exact le_of_eq (by congr 1)
      · exact List.pairwise_iff_getElem.mp hpw _ _ hlt1 hlt2 hlt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      apply hno
      refine ⟨j, hj, d[j * w]'hlt1, ?_⟩
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
        have hiw : i < w := by simpa using hi2
        have hlti : j * w + i < d.length := by omega
        have hle1 : d[j * w]'hlt1 ≤ d[j * w + i]'hlti := by
          rcases Nat.eq_zero_or_pos i with rfl | hip
          · exact le_of_eq (by congr 1)
          · exact List.pairwise_iff_getElem.mp hpw _ _ hlt1 hlti (by omega)
        have hle2 : d[j * w + i]'hlti ≤ d[j * w + w - 1]'hlt2 := by
          rcases eq_or_lt_of_le (show j * w + i ≤ j * w + w - 1 by omega) with h | h
          · exact le_of_eq (by congr 1)
          · exact List.pairwise_iff_getElem.mp hpw _ _ hlti hlt2 h
        omega
  have hgrow : ∀ k (hk : k < 10), k + 1 ≤ d[k * w + w - 1]'(by have := hmul k hk; omega) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := hstep 0 (by decide)
      omega
    | succ k ih =>
      intro hk
      have hk1 := ih (by omega)
      have hkm := hmul k (by omega)
      have hkm1 := hmul (k + 1) hk
      have hsucc : (k + 1) * w = k * w + w := Nat.succ_mul k w
      have hlt_a : k * w + w - 1 < d.length := by omega
      have hlt_b : (k + 1) * w < d.length := by omega
      have hle_ab : d[k * w + w - 1]'hlt_a ≤ d[(k + 1) * w]'hlt_b :=
        List.pairwise_iff_getElem.mp hpw _ _ hlt_a hlt_b (by omega)
      have hst := hstep (k + 1) hk
      omega
  have h10 := hgrow 9 (by decide)
  have hlt10 : d[9 * w + w - 1]'(by have := hmul 9 (by decide); omega) < 10 :=
    hd _ (List.getElem_mem _)
  omega
