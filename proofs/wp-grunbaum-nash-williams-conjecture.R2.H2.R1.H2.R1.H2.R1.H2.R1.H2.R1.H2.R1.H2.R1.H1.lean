import OMAReductions.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted under the Apache License, Version 2.0 from
fireflySentinel-experiments/wp-open-math-problem-llm-experiment
(https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/e82b1d1a946eb6dc9b2e9f09ea427e180d38e438/grunbaum-nash-williams/lean).
Original license: Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).
Statement wp-grunbaum-nash-williams-conjecture credited to @Folqr.
Ported from Lean 4.35 to Lean 4.33.1 and partitioned into a closed atomic R2 reduction tree
(each file <= 524,288 B) proving OMA.S_wp_grunbaum_nash_williams_conjecture.main.
-/

section
namespace GNW.FiveW


private theorem _proof_8 {n : ℕ} (Q : Pairing n) (hnc : Q.NonCrossing) (l w h : ℕ) (hlw : l + h ≤ w)
    (hlo : ∀ i : Fin n, l ≤ i.val → i.val < l + h → w ≤ (Q.π i).val ∧ (Q.π i).val < w + h)
    (hhi : ∀ i : Fin n, w ≤ i.val → i.val < w + h → l ≤ (Q.π i).val ∧ (Q.π i).val < l + h) : ∀ i : Fin n, ((l ≤ i.val ∧ i.val < l + h) ∨ (w ≤ i.val ∧ i.val < w + h)) →
      (Q.π i).val = l + w + h - 1 - i.val := by

  let f : ℕ → ℕ := fun i => if hi : i < n then (Q.π ⟨i, hi⟩).val else 0
  have hfv : ∀ i : Fin n, f i.val = (Q.π i).val := fun i => by simp [f, i.isLt]
  have hlow : ∀ i : Fin n, l ≤ i.val → i.val < l + h → (Q.π i).val = l + w + h - 1 - i.val := by
    intro i hi1 hi2
    have key := ws_dec_eq f l w h
      (fun a a' ha haa ha' => by
        have han : a' < n := by
          obtain ⟨h1', h2⟩ := hlo i hi1 hi2; have := (Q.π i).isLt; omega
        have hb := hlo ⟨a, by omega⟩ ha (by simp; omega)
        rw [hfv ⟨a, by omega⟩, hfv ⟨a', han⟩]
        exact ws_rev Q hnc (i := ⟨a, by omega⟩) (i' := ⟨a', han⟩) (by simp [Fin.lt_def]; omega)
          (by simp [Fin.lt_def]; omega))
      (fun a ha ha' => by
        have han : a < n := by
          obtain ⟨h1', h2⟩ := hlo i hi1 hi2; have := (Q.π i).isLt; omega
        rw [hfv ⟨a, han⟩]
        exact hlo ⟨a, han⟩ ha ha') i.val hi1 hi2
    rw [← hfv i]; exact key
  intro i hi
  rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩
  · exact hlow i hi1 hi2
  · have h1 := hhi i hi1 hi2
    have h2 := hlow (Q.π i) h1.1 h1.2
    rw [Q.invol] at h2
    omega

end GNW.FiveW
end

theorem OMA.solution : OMA.R_wp_grunbaum_nash_williams_conjecture_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact @GNW.FiveW._proof_8
