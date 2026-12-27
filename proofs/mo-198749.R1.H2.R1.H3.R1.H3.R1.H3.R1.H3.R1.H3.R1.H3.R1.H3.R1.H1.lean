import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

lemma reach_of_descent (n : ℕ) (ta tc td tpar : ℕ → ℕ)
    (hdesc : ∀ i < n, i ≠ 0 →
      tpar i < n ∧ td (tpar i) < td i ∧ (ta (tpar i) = i ∨ tc (tpar i) = i)) :
    ∀ (d i : ℕ), i < n → td i ≤ d →
      ∃ w : List Bool, w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i := by
  intro d
  induction d with
  | zero =>
    intro i hi hle
    by_cases hi0 : i = 0
    · exact ⟨[], by simp [hi0]⟩
    · obtain ⟨_, hlt, _⟩ := hdesc i hi hi0
      omega
  | succ d ih =>
    intro i hi hle
    by_cases hi0 : i = 0
    · exact ⟨[], by simp [hi0]⟩
    · obtain ⟨hpi, hlt, hstep⟩ := hdesc i hi hi0
      obtain ⟨w, hw⟩ := ih (tpar i) hpi (by omega)
      rcases hstep with ha_s | hc_s
      · refine ⟨false :: w, ?_⟩
        simp only [List.foldr, Bool.false_eq_true, ↓reduceIte, hw, ha_s]
      · refine ⟨true :: w, ?_⟩
        simp only [List.foldr, ↓reduceIte, hw, hc_s]

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro k la ldist lpar n tc tc3 _h7k _hd0 hall
  have hpoint : ∀ i < n,
      (la.getD i 0 < n ∧
       la.getD (la.getD i 0) 0 = i ∧
       (fun y => la.getD (tc y) 0)^[3] i = i ∧
       (fun y => la.getD (tc3 y) 0)^[10] i = i) ∧
      (i = 0 ∨
        (lpar.getD i 0 < n ∧
         ldist.getD (lpar.getD i 0) 0 < ldist.getD i 0 ∧
         (la.getD (lpar.getD i 0) 0 = i ∨ tc (lpar.getD i 0) = i))) := by
    intro i hi
    have hmem : i ∈ List.range n := List.mem_range.mpr hi
    have hb := List.all_eq_true.mp hall i hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    rcases h5 with h0 | ⟨⟨hp, hd⟩, hstep⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hp, hd, hstep⟩
  refine ⟨fun i hi => (hpoint i hi).1, ?_⟩
  have hdesc : ∀ i < n, i ≠ 0 →
      lpar.getD i 0 < n ∧
      ldist.getD (lpar.getD i 0) 0 < ldist.getD i 0 ∧
      (la.getD (lpar.getD i 0) 0 = i ∨ tc (lpar.getD i 0) = i) := by
    intro i hi hi0
    rcases (hpoint i hi).2 with h0 | hok
    · exact absurd h0 hi0
    · exact hok
  intro i hi
  exact OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.reach_of_descent
    n (fun y => la.getD y 0) tc (fun y => ldist.getD y 0) (fun y => lpar.getD y 0)
    hdesc (ldist.getD i 0) i hi (le_refl _)
