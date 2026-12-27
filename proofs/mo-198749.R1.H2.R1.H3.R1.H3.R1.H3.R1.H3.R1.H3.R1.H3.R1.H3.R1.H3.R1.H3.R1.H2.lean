import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private lemma reach_of_descent {n : ℕ} {fa fb td tpar : ℕ → ℕ}
    (hdesc : ∀ i < n, i ≠ 0 →
      tpar i < n ∧ td (tpar i) < td i ∧ (fa (tpar i) = i ∨ fb (tpar i) = i)) :
    ∀ (d i : ℕ), i < n → td i ≤ d →
      ∃ w : List Bool, w.foldr (fun bit acc => if bit then fb acc else fa acc) 0 = i := by
  intro d
  induction d with
  | zero =>
    intro i hi hle
    by_cases hi0 : i = 0
    · exact ⟨[], by simp [hi0]⟩
    · exfalso
      obtain ⟨_, hlt, _⟩ := hdesc i hi hi0
      omega
  | succ d ih =>
    intro i hi hle
    by_cases hi0 : i = 0
    · exact ⟨[], by simp [hi0]⟩
    · obtain ⟨hpi_lt, hdt_lt, hstep⟩ := hdesc i hi hi0
      obtain ⟨w, hw⟩ := ih (tpar i) hpi_lt (by omega)
      rcases hstep with ha | hb
      · refine ⟨false :: w, ?_⟩
        simp only [List.foldr, Bool.false_eq_true, ↓reduceIte, hw, ha]
      · refine ⟨true :: w, ?_⟩
        simp only [List.foldr, ↓reduceIte, hw, hb]

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro k3 aa adist apar n fb fb2 _hd0 hall
  rw [List.all_eq_true] at hall
  have hpt : ∀ i < n,
      aa.getD i 0 < n ∧
      aa.getD (aa.getD i 0) 0 = i ∧
      (fun y => aa.getD (fb y) 0)^[7] i = i ∧
      (fun y => aa.getD (fb2 (aa.getD (fb y) 0)) 0)^[10] i = i ∧
      (i = 0 ∨
        (apar.getD i 0 < n ∧
         adist.getD (apar.getD i 0) 0 < adist.getD i 0 ∧
         (aa.getD (apar.getD i 0) 0 = i ∨ fb (apar.getD i 0) = i))) := by
    intro i hi
    have h := hall i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    rcases h5 with h0 | ⟨⟨hp1, hp2⟩, hp3⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hp1, hp2, hp3⟩
  refine ⟨fun i hi => (hpt i hi).1,
          fun i hi => (hpt i hi).2.1,
          fun i hi => (hpt i hi).2.2.1,
          fun i hi => (hpt i hi).2.2.2.1, ?_⟩
  have hdesc : ∀ i < n, i ≠ 0 →
      apar.getD i 0 < n ∧
      adist.getD (apar.getD i 0) 0 < adist.getD i 0 ∧
      (aa.getD (apar.getD i 0) 0 = i ∨ fb (apar.getD i 0) = i) := by
    intro i hi hi0
    rcases (hpt i hi).2.2.2.2 with h0 | hstep
    · exact absurd h0 hi0
    · exact hstep
  intro i hi
  exact OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.reach_of_descent
    (fa := fun y => aa.getD y 0) (fb := fb) (td := fun y => adist.getD y 0) (tpar := fun y => apar.getD y 0)
    hdesc (adist.getD i 0) i hi (le_refl (adist.getD i 0))
