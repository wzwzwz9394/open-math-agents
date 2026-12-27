import OMAReductions.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro B n lo hi hs hB
  let edge (a b : ℝ) := a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
    a ∉ B ∧ b ∉ B ∧ a < b ∧ OrdConnected (B ∩ Icc a b)
  change Relation.ReflTransGen edge 0 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have he : B = ∅ := by simpa using hB
    subst B
    exact Relation.ReflTransGen.single ⟨by simp, by simp, by simp, by simp,
      zero_lt_one, by simpa using (inferInstance : OrdConnected (∅ : Set ℝ))⟩
  let cut (i : ℕ) : ℝ :=
    if i = 0 then 0 else if n ≤ i then 1 else (hi (i - 1) + lo i) / 2
  have cut_zero : cut 0 = 0 := by simp [cut]
  have cut_end {i : ℕ} (h : n ≤ i) : cut i = 1 := by
    simp [cut, h, (hn.trans_le h).ne']
  have cut_left {i : ℕ} (h : i < n) : cut i < lo i := by
    by_cases h0 : i = 0
    · simpa [h0, cut] using (hs.1 i h).1
    · have hprev := hs.2 (i - 1) i (by omega) h
      simp only [cut, if_neg h0, if_neg (not_le.mpr h)]
      linarith
  have cut_right {i : ℕ} (h : i < n) : hi i < cut (i + 1) := by
    by_cases hend : n ≤ i + 1
    · rw [cut_end hend]
      exact (hs.1 i h).2.2
    · have hnext := hs.2 i (i + 1) (by omega) (not_le.mp hend)
      simp only [cut, Nat.succ_ne_zero, if_false, if_neg hend, Nat.add_sub_cancel]
      linarith
  have cut_mono : Monotone cut := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases h : i < n
    · exact (cut_left h).le.trans ((hs.1 i h).2.1.trans (cut_right h).le)
    · rw [cut_end (i := i) (by omega), cut_end (i := i + 1) (by omega)]
  have cut_mem {i : ℕ} (h : i ≤ n) : cut i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · simpa only [cut_zero] using cut_mono (Nat.zero_le i)
    · simpa only [cut_end le_rfl] using cut_mono h
  have cut_good (i : ℕ) : cut i ∉ B := by
    rw [hB, mem_iUnion]
    rintro ⟨⟨j, hj⟩, ht⟩
    by_cases hij : i ≤ j
    · exact (not_le_of_gt ((cut_mono hij).trans_lt (cut_left hj))) ht.1
    · exact (not_le_of_gt ((cut_right hj).trans_le (cut_mono (by omega)))) ht.2
  have one {i : ℕ} (h : i < n) : B ∩ Icc (cut i) (cut (i + 1)) = Icc (lo i) (hi i) := by
    ext t
    constructor
    · rintro ⟨htB, htC⟩
      rw [hB, mem_iUnion] at htB
      obtain ⟨⟨j, hj⟩, htj⟩ := htB
      change t ∈ Icc (lo j) (hi j) at htj
      have hji : j = i := by
        rcases lt_trichotomy j i with hji | hji | hij
        · exact False.elim ((not_le_of_gt
            (htj.2.trans_lt ((cut_right hj).trans_le (cut_mono (by omega))))) htC.1)
        · exact hji
        · exact False.elim ((not_le_of_gt
            (((cut_mono (by omega : i + 1 ≤ j)).trans_lt (cut_left hj)).trans_le htj.1)) htC.2)
      simpa only [hji] using htj
    · intro ht
      refine ⟨?_, ⟨(cut_left h).le.trans ht.1, ht.2.trans (cut_right h).le⟩⟩
      rw [hB, mem_iUnion]
      exact ⟨⟨i, h⟩, ht⟩
  have walk (i : ℕ) (h : i ≤ n) : Relation.ReflTransGen edge 0 (cut i) := by
    induction i with
    | zero => simpa only [cut_zero] using Relation.ReflTransGen.refl
    | succ i ih =>
      have hi' : i < n := by omega
      refine (ih hi'.le).tail ⟨cut_mem hi'.le, cut_mem h, cut_good i, cut_good (i + 1),
        (cut_left hi').trans_le ((hs.1 i hi').2.1.trans (cut_right hi').le), ?_⟩
      rw [one hi']
      infer_instance
  simpa only [cut_end le_rfl] using walk n le_rfl
