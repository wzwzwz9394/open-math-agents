import OMAReductions.R_oeis_a088618_R1_H2_R1
import Mathlib

open OMA.S_oeis_a088618

private lemma sInf_eq_of_mem_of_lt {S : Set ℕ} {a : ℕ}
    (ha : a ∈ S) (hmin : ∀ x < a, x ∉ S) : sInf S = a := by
  apply le_antisymm (Nat.sInf_le ha)
  by_contra! hlt
  exact hmin (sInf S) hlt (Nat.sInf_mem ⟨a, ha⟩)

private lemma sInf_cands_0 : sInf (cands []) = 1 := by
  apply sInf_eq_of_mem_of_lt
  · refine ⟨by decide, by simp, ?_⟩
    intro j hj; simp at hj
  · intro x hx hmem
    have : x = 0 := by omega
    subst this
    exact absurd hmem.1 (by decide)

private lemma not_prime_cat (L : List ℕ) (v : ℕ) (hv : catList L = v) (hnp : ¬ v.Prime) :
    ¬ (catList L).Prime := by
  rwa [hv]

private lemma prime_cat (L : List ℕ) (v : ℕ) (hv : catList L = v) (hp : v.Prime) :
    (catList L).Prime := by
  rwa [hv]

private lemma sInf_cands_1 : sInf (cands [1]) = 5 := by
  apply sInf_eq_of_mem_of_lt
  · refine ⟨by decide, by simp, ?_⟩
    intro j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact not_prime_cat [1, 5] 15 (by decide) (by norm_num)
  · intro x hx hmem
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with rfl | rfl | rfl | rfl | rfl
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.1 (by simp)
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.2 0 (by simp) (prime_cat [1, 3] 13 (by decide) (by norm_num))
    · exact absurd hmem.1 (by decide)

private lemma sInf_cands_2 : sInf (cands [1, 5]) = 13 := by
  apply sInf_eq_of_mem_of_lt
  · refine ⟨by decide, by simp, ?_⟩
    intro j hj
    have hcases : j = 0 ∨ j = 1 := by simp at hj; omega
    rcases hcases with rfl | rfl
    · exact not_prime_cat [1, 5, 13] 1513 (by decide) (by norm_num)
    · exact not_prime_cat [5, 13] 513 (by decide) (by norm_num)
  · intro x hx hmem
    rcases (by omega :
        x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨
        x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.1 (by simp)
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.2 1 (by simp) (prime_cat [5, 3] 53 (by decide) (by norm_num))
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.1 (by simp)
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.2 0 (by simp) (prime_cat [1, 5, 7] 157 (by decide) (by norm_num))
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.2 1 (by simp) (prime_cat [5, 9] 59 (by decide) (by norm_num))
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.2 0 (by simp) (prime_cat [1, 5, 11] 1511 (by decide) (by norm_num))
    · exact absurd hmem.1 (by decide)

private lemma sInf_cands_3 : sInf (cands [1, 5, 13]) = 3 := by
  apply sInf_eq_of_mem_of_lt
  · refine ⟨by decide, by simp, ?_⟩
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
    rcases hcases with rfl | rfl | rfl
    · exact not_prime_cat [1, 5, 13, 3] 15133 (by decide) (by norm_num)
    · exact not_prime_cat [5, 13, 3] 5133 (by decide) (by norm_num)
    · exact not_prime_cat [13, 3] 133 (by decide) (by norm_num)
  · intro x hx hmem
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl
    · exact absurd hmem.1 (by decide)
    · exact hmem.2.1 (by simp)
    · exact absurd hmem.1 (by decide)

private lemma terms_four : terms 4 = [1, 5, 13, 3] := by
  have t1 : terms 1 = [1] := by rw [terms, terms, sInf_cands_0]; rfl
  have t2 : terms 2 = [1, 5] := by rw [terms, t1, sInf_cands_1]; rfl
  have t3 : terms 3 = [1, 5, 13] := by rw [terms, t2, sInf_cands_2]; rfl
  rw [terms, t3, sInf_cands_3]
  rfl

theorem OMA.solution : OMA.R_oeis_a088618_R1_H2_R1.H1 := by
  intro m hlt ⟨w, hw⟩ hnot5 K
  refine ⟨max K 4, le_max_left K 4, ?_⟩
  apply OMA.R_oeis_a088618_R1.persists (le_max_right K 4)
  rw [terms_four]
  rcases (by omega : m = 1 ∨ m = 3 ∨ m = 5) with rfl | rfl | rfl
  · simp
  · simp
  · exact absurd ⟨1, rfl⟩ hnot5
