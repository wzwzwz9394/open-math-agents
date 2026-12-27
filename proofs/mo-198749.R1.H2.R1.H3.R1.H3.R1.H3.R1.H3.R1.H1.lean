import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private def translateWord : List Bool → List Bool
  | [] => []
  | false :: tl => false :: translateWord tl
  | true :: tl => false :: true :: translateWord tl

private lemma iterate_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < n) (k : ℕ) :
    ∀ x < n, f^[k] x < n := by
  induction k with
  | zero => intro x hx; exact hx
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact hf _ (ih x hx)

private lemma iterate_congr_lt {n : ℕ} {f g : ℕ → ℕ}
    (hg_lt : ∀ i < n, g i < n) (hfg : ∀ i < n, f i = g i) (k : ℕ) :
    ∀ x < n, f^[k] x = g^[k] x ∧ g^[k] x < n := by
  induction k with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ k ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hfg _ hlt]
    exact ⟨rfl, hg_lt _ hlt⟩

private lemma iterate_conj_lt {n : ℕ} {f g h : ℕ → ℕ}
    (hg_lt : ∀ i < n, g i < n) (hconj : ∀ i < n, f (h i) = h (g i)) (k : ℕ) :
    ∀ x < n, f^[k] (h x) = h (g^[k] x) ∧ g^[k] x < n := by
  induction k with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ k ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hconj _ hlt]
    exact ⟨rfl, hg_lt _ hlt⟩

private lemma translateWord_eval {n : ℕ} {ta tc : ℕ → ℕ}
    (hta : ∀ i < n, ta i < n) (htc : ∀ i < n, tc i < n) (hta2 : ∀ i < n, ta (ta i) = i)
    (word : List Bool) :
    ∀ i < n,
      (translateWord word).foldr (fun bit acc => if bit then ta (tc acc) else ta acc) i =
        word.foldr (fun bit acc => if bit then tc acc else ta acc) i ∧
      word.foldr (fun bit acc => if bit then tc acc else ta acc) i < n := by
  induction word with
  | nil => intro i hi; exact ⟨rfl, hi⟩
  | cons hd tl ih =>
    intro i hi
    obtain ⟨heq, hlt⟩ := ih i hi
    cases hd with
    | false =>
      simp only [translateWord, List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [heq]
      exact ⟨rfl, hta _ hlt⟩
    | true =>
      simp only [translateWord, List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [heq, hta2 _ (htc _ hlt)]
      exact ⟨rfl, htc _ hlt⟩

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n ta tc hta htc hta2 htc7 htac3 htac3_10
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact hta _ (htc i hi)
  · intro i hi
    have h3 := htac3 i hi
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using h3
  · intro i hi
    have hstep : ∀ y < n, ta (ta (tc y)) = tc y := fun y hy => hta2 _ (htc y hy)
    have h7 := (iterate_congr_lt htc hstep 7 i hi).1
    rw [h7]
    exact htc7 i hi
  · intro i hi
    let f : ℕ → ℕ := fun y => ta (ta (tc (ta (tc (ta (ta (tc y)))))))
    let g : ℕ → ℕ := fun y => ta (tc (tc (tc y)))
    have hg_lt : ∀ y < n, g y < n := fun y hy => hta _ (htc _ (htc _ (htc y hy)))
    have hconj : ∀ y < n, f (tc y) = tc (g y) := by
      intro y hy
      dsimp only [f, g]
      have h1 : tc (tc y) < n := htc _ (htc y hy)
      have h2 : tc (tc (tc y)) < n := htc _ h1
      have h3 : ta (tc (tc (tc y))) < n := hta _ h2
      have h4 : tc (ta (tc (tc (tc y)))) < n := htc _ h3
      rw [hta2 _ h1, hta2 _ h4]
    let y : ℕ := tc^[6] i
    have hy_lt : y < n := iterate_lt htc 6 i hi
    have htc_y : tc y = i := by
      change tc (tc^[6] i) = i
      rw [← Function.iterate_succ_apply' tc 6 i]
      exact htc7 i hi
    have h10 := (iterate_conj_lt hg_lt hconj 10 y hy_lt).1
    change f^[10] i = i
    rw [← htc_y, h10, htac3_10 y hy_lt, htc_y]
  · intro word
    refine ⟨translateWord word, ?_⟩
    intro i hi
    exact (translateWord_eval hta htc hta2 word i hi).1
