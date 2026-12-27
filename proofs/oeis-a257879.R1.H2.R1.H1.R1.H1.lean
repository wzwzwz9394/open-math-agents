import OMAReductions.R_oeis_a257879_R1_H2_R1_H1_R1

section
open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1_H2_R1

private lemma dn (x : ℕ) (A : List ℕ) (D : List ℤ)
    (h : 1 ≤ x - 1 ∧ ((x - 1 : ℕ) : ℤ) - x ∉ D ∧ x - 1 ∉ x :: A) :
    (-1 : ℤ) ∈ (step (x :: A, D)).2 := by
  simp only [step, List.getD_cons_zero]
  rw [Nat.findGreatest_eq (by exact h), if_pos (by omega)]
  simp
  omega

private lemma up (x : ℕ) (A : List ℕ) (D : List ℤ) (hg : ∀ v, 0 < v → v ≤ x - 1 → v ∈ x :: A) :
    ∃ h : ℕ, 0 < h ∧ ↑h ∉ D ∧ step (x :: A, D) = ((x + h) :: x :: A, ↑h :: D) := by
  obtain ⟨h1, h2, -⟩ := Nat.sInf_mem (firstRising (x :: A) D x)
  exact ⟨_, h1, h2, if_neg (by
    exact (· (Nat.findGreatest_eq_zero_iff.2 fun v h1 h2 hp => hp.2.2 (hg v h1 h2))))⟩

theorem OMA.solution : OMA.R_oeis_a257879_R1_H2_R1_H1_R1.H1 := by
  intro a d hd
  suffices ∃ n ≤ 3, (-1 : ℤ) ∈ (state a d n).2 by
    obtain ⟨n, hn, h⟩ := this
    exact (pointIndex a d _ n h).imp fun j ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩
  by_cases ha : 2 ≤ a
  · exact ⟨1, by omega, dn _ _ _ (by simp; omega)⟩
  obtain ⟨h, h0, -, e⟩ := up a [] [d] (by omega)
  by_cases h1 : h = 1
  · obtain ⟨k, k0, hk, f⟩ := up (a + h) [a] [h, d] (by simp; omega)
    exact ⟨3, by omega, by simp only [state, e, f]; exact dn _ _ _ (by simp at hk ⊢; omega)⟩
  · exact ⟨2, by omega, by simp only [state, e]; exact dn _ _ _ (by simp; omega)⟩

end
