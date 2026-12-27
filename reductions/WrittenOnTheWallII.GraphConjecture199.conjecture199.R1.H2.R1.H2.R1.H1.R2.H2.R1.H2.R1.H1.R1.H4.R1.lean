import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-!
Splitting the single extremal k = 7 dominating seed [2,2,8,8,10,10,10] on whether
v 0 has an external neighbor y with twin-canonical contact mask 1765
(adjacent to v 0, v 2, both of w 0..1, one of w 2..3, and two of w 4..6).

Alexander Richard Towell (@queelius) with Shannon (Antigravity).
-/

-- Reduction WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H4.R1 of step WrittenOnTheWallII.GraphConjecture199.conjecture199.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R1.H4
-- Credit: @queelius

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1

open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1

private def permFn (s23 : Bool) (drop456 : Fin 3) (a : Fin 7) : Fin 7 :=
  let b := if s23 then (if a = 2 then 3 else if a = 3 then 2 else a) else a
  match drop456 with
  | ⟨0, _⟩ => if b = 4 then 6 else if b = 6 then 4 else b
  | ⟨1, _⟩ => if b = 5 then 6 else if b = 6 then 5 else b
  | ⟨2, _⟩ => b

private lemma permFn_invol (s23 : Bool) (d : Fin 3) :
    Function.LeftInverse (permFn s23 d) (permFn s23 d) := by
  intro a; cases s23 <;> fin_cases d <;> fin_cases a <;> decide

private def permTwin (s23 : Bool) (drop456 : Fin 3) : Equiv.Perm (Fin 7) :=
  ⟨permFn s23 drop456, permFn s23 drop456, permFn_invol s23 drop456, permFn_invol s23 drop456⟩

private lemma permTwin_group (s23 : Bool) (d : Fin 3) (a : Fin 7) :
    ((permTwin s23 d a).val < 2 ↔ a.val < 2) ∧
    ((permTwin s23 d a).val < 4 ↔ a.val < 4) := by
  cases s23 <;> fin_cases d <;> fin_cases a <;> decide

/-- Extremal dominating seed [2,2,8,8,10,10,10] extended by a neighbor y of v 0 with contact mask 1765. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ v : Fin 5 → V, Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      ∀ x : V, ∃ i : Fin 5, G.Adj x (v i)) →
    ∀ (v : Fin 5 → V) (w : Fin 7 → V) (y : V),
      Function.Injective v → Function.Injective w →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ a b : Fin 7, ¬ G.Adj (w a) (w b)) →
      (∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i) →
      (∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w a) (v i) ↔
        if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3)) →
      (∀ i : Fin 5, y ≠ v i) → (∀ a : Fin 7, y ≠ w a) →
      (∀ i : Fin 5, G.Adj y (v i) ↔ i = 0 ∨ i = 2) →
      (∀ a : Fin 7, G.Adj y (w a) ↔ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5) →
      False

/-- Extremal dominating seed [2,2,8,8,10,10,10] when no external neighbor of v 0 realizes mask 1765 up to the 12-vertex twin group. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ x : V, 7 ≤ (G.neighborFinset x).card) →
    largestInducedTreeSize G ≤ 9 → G.CliqueFree 3 →
    (∀ v : Fin 5 → V, Function.Injective v →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      ∀ x : V, ∃ i : Fin 5, G.Adj x (v i)) →
    ∀ (v : Fin 5 → V) (w : Fin 7 → V),
      Function.Injective v → Function.Injective w →
      (∀ i j : Fin 5, G.Adj (v i) (v j) ↔ j = i + 1 ∨ i = j + 1) →
      (∀ a b : Fin 7, ¬ G.Adj (w a) (w b)) →
      (∀ a : Fin 7, ∀ i : Fin 5, w a ≠ v i) →
      (∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w a) (v i) ↔
        if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3)) →
      (∀ y : V, (∀ i : Fin 5, y ≠ v i) → (∀ a : Fin 7, y ≠ w a) →
        G.Adj y (v 0) → ¬ G.Adj y (v 1) → ¬ G.Adj y (v 3) → ¬ G.Adj y (v 4) →
        ¬ (G.Adj y (w 0) ∧ G.Adj y (w 1) ∧
           ((G.Adj y (w 2) ∧ ¬ G.Adj y (w 3)) ∨ (¬ G.Adj y (w 2) ∧ G.Adj y (w 3))) ∧
           ((G.Adj y (v 2) ∧
             ((G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ ¬ G.Adj y (w 6)) ∨
              (G.Adj y (w 4) ∧ ¬ G.Adj y (w 5) ∧ G.Adj y (w 6)) ∨
              (¬ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6)))) ∨
            (¬ G.Adj y (v 2) ∧ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6))))) →
      False

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 V _ _ G _ hdeg ht htf hdom v w hv hw ha hwind hwout hwc
  by_cases hex : ∃ y : V, (∀ i : Fin 5, y ≠ v i) ∧ (∀ a : Fin 7, y ≠ w a) ∧
      G.Adj y (v 0) ∧ ¬ G.Adj y (v 1) ∧ ¬ G.Adj y (v 3) ∧ ¬ G.Adj y (v 4) ∧
      G.Adj y (w 0) ∧ G.Adj y (w 1) ∧
      ((G.Adj y (w 2) ∧ ¬ G.Adj y (w 3)) ∨ (¬ G.Adj y (w 2) ∧ G.Adj y (w 3))) ∧
      ((G.Adj y (v 2) ∧
        ((G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ ¬ G.Adj y (w 6)) ∨
         (G.Adj y (w 4) ∧ ¬ G.Adj y (w 5) ∧ G.Adj y (w 6)) ∨
         (¬ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6)))) ∨
       (¬ G.Adj y (v 2) ∧ G.Adj y (w 4) ∧ G.Adj y (w 5) ∧ G.Adj y (w 6)))
  · obtain ⟨y, hyv, hyw, hyv0, hnyv1, hnyv3, hnyv4, hy0, hy1, h23, h2456⟩ := hex
    have huse : ∀ (v' : Fin 5 → V) (w' : Fin 7 → V) (s23 : Bool) (d : Fin 3),
        Function.Injective v' → Function.Injective w' →
        (∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1) →
        (∀ a b : Fin 7, ¬ G.Adj (w' a) (w' b)) →
        (∀ a : Fin 7, ∀ i : Fin 5, w' a ≠ v' i) →
        (∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w' a) (v' i) ↔
          if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3)) →
        (∀ i : Fin 5, y ≠ v' i) → (∀ a : Fin 7, y ≠ w' a) →
        (∀ i : Fin 5, G.Adj y (v' i) ↔ i = 0 ∨ i = 2) →
        (∀ a : Fin 7, G.Adj y (w' (permTwin s23 d a)) ↔ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5) →
        False := by
      intro v' w' s23 d hv' hw' ha' hwind' hwout' hwc' hyv' hyw' hyv_adj' hya
      let σ := permTwin s23 d
      refine h1 G hdeg ht htf hdom v' (w' ∘ σ) y hv' (hw'.comp σ.injective) ha'
        (fun a b => hwind' (σ a) (σ b)) (fun a i => hwout' (σ a) i) ?_ hyv' (fun a => hyw' (σ a)) hyv_adj' hya
      intro a i
      rw [Function.comp_apply, hwc' (σ a) i]
      have hg := permTwin_group s23 d a
      dsimp only [σ]
      simp only [hg.1, hg.2]
    rcases h2456 with ⟨hyv2, h456⟩ | ⟨hnyv2, hy4, hy5, hy6⟩
    · have hyv_adj : ∀ i : Fin 5, G.Adj y (v i) ↔ i = 0 ∨ i = 2 := by
        intro i; fin_cases i
        · exact iff_of_true hyv0 (by decide)
        · exact iff_of_false hnyv1 (by decide)
        · exact iff_of_true hyv2 (by decide)
        · exact iff_of_false hnyv3 (by decide)
        · exact iff_of_false hnyv4 (by decide)
      have hgo (s23 : Bool) (d : Fin 3)
          (h0 : G.Adj y (w (permTwin s23 d 0)))
          (h1' : G.Adj y (w (permTwin s23 d 1)))
          (h2' : G.Adj y (w (permTwin s23 d 2)))
          (h3' : ¬ G.Adj y (w (permTwin s23 d 3)))
          (h4' : G.Adj y (w (permTwin s23 d 4)))
          (h5' : G.Adj y (w (permTwin s23 d 5)))
          (h6' : ¬ G.Adj y (w (permTwin s23 d 6))) : False := by
        refine huse v w s23 d hv hw ha hwind hwout hwc hyv hyw hyv_adj (fun a => ?_)
        fin_cases a
        · exact iff_of_true h0 (by decide)
        · exact iff_of_true h1' (by decide)
        · exact iff_of_true h2' (by decide)
        · exact iff_of_false h3' (by decide)
        · exact iff_of_true h4' (by decide)
        · exact iff_of_true h5' (by decide)
        · exact iff_of_false h6' (by decide)
      rcases h23 with ⟨hy2, hny3⟩ | ⟨hny2, hy3⟩ <;> rcases h456 with ⟨hy4, hy5, hny6⟩ | ⟨hy4, hny5, hy6⟩ | ⟨hny4, hy5, hy6⟩
      · exact hgo false ⟨2, by omega⟩ hy0 hy1 hy2 hny3 hy4 hy5 hny6
      · exact hgo false ⟨1, by omega⟩ hy0 hy1 hy2 hny3 hy4 hy6 hny5
      · exact hgo false ⟨0, by omega⟩ hy0 hy1 hy2 hny3 hy6 hy5 hny4
      · exact hgo true ⟨2, by omega⟩ hy0 hy1 hy3 hny2 hy4 hy5 hny6
      · exact hgo true ⟨1, by omega⟩ hy0 hy1 hy3 hny2 hy4 hy6 hny5
      · exact hgo true ⟨0, by omega⟩ hy0 hy1 hy3 hny2 hy6 hy5 hny4
    · -- Exact 12-vertex automorphism swapping v 2 <-> w 6
      let v' : Fin 5 → V := fun i => if i = 2 then w 6 else v i
      let w' : Fin 7 → V := fun a => if a = 6 then v 2 else w a
      have hv' : Function.Injective v' := by
        intro i j hij; dsimp only [v'] at hij
        by_cases hi : i = 2 <;> by_cases hj : j = 2
        · exact hi.trans hj.symm
        · rw [if_pos hi, if_neg hj] at hij; exact (hwout 6 j hij).elim
        · rw [if_neg hi, if_pos hj] at hij; exact (hwout 6 i hij.symm).elim
        · rw [if_neg hi, if_neg hj] at hij; exact hv hij
      have hw' : Function.Injective w' := by
        intro a b hab; dsimp only [w'] at hab
        by_cases ha6 : a = 6 <;> by_cases hb6 : b = 6
        · exact ha6.trans hb6.symm
        · rw [if_pos ha6, if_neg hb6] at hab; exact (hwout b 2 hab.symm).elim
        · rw [if_neg ha6, if_pos hb6] at hab; exact (hwout a 2 hab).elim
        · rw [if_neg ha6, if_neg hb6] at hab; exact hw hab
      have ha' : ∀ i j : Fin 5, G.Adj (v' i) (v' j) ↔ j = i + 1 ∨ i = j + 1 := by
        intro i j; dsimp only [v']
        by_cases hi : i = 2 <;> by_cases hj : j = 2
        · subst hi; subst hj; simp
        · subst hi; simp only [↓reduceIte, if_neg hj, hwc 6 j]; fin_cases j <;> decide
        · subst hj; simp only [if_neg hi, ↓reduceIte]; rw [adj_comm, hwc 6 i]; fin_cases i <;> decide
        · rw [if_neg hi, if_neg hj]; exact ha i j
      have hwind' : ∀ a b : Fin 7, ¬ G.Adj (w' a) (w' b) := by
        intro a b; dsimp only [w']
        by_cases ha6 : a = 6 <;> by_cases hb6 : b = 6
        · rw [if_pos ha6, if_pos hb6]; exact G.irrefl
        · rw [if_pos ha6, if_neg hb6, adj_comm, hwc b 2]; fin_cases b <;> decide
        · rw [if_neg ha6, if_pos hb6, hwc a 2]; fin_cases a <;> decide
        · rw [if_neg ha6, if_neg hb6]; exact hwind a b
      have hwout' : ∀ a : Fin 7, ∀ i : Fin 5, w' a ≠ v' i := by
        intro a i; dsimp only [v', w']
        by_cases ha6 : a = 6 <;> by_cases hi : i = 2
        · rw [if_pos ha6, if_pos hi]; exact (hwout 6 2).symm
        · rw [if_pos ha6, if_neg hi]; exact fun h => hi (hv h).symm
        · rw [if_neg ha6, if_pos hi]; exact fun h => ha6 (hw h)
        · rw [if_neg ha6, if_neg hi]; exact hwout a i
      have hwc' : ∀ a : Fin 7, ∀ i : Fin 5, G.Adj (w' a) (v' i) ↔
          if a.val < 2 then i = 1 else if a.val < 4 then i = 3 else (i = 1 ∨ i = 3) := by
        intro a i; dsimp only [v', w']
        by_cases ha6 : a = 6 <;> by_cases hi : i = 2
        · subst ha6; subst hi; simp only [↓reduceIte]; rw [adj_comm, hwc 6 2]
        · subst ha6; simp only [↓reduceIte, if_neg hi, ha 2 i]; fin_cases i <;> decide
        · subst hi; simp only [if_neg ha6, ↓reduceIte]; exact iff_of_false (hwind a 6) (by fin_cases a <;> decide)
        · rw [if_neg ha6, if_neg hi]; exact hwc a i
      have hyv' : ∀ i : Fin 5, y ≠ v' i := fun i => by dsimp only [v']; split_ifs <;> [exact hyw 6; exact hyv i]
      have hyw' : ∀ a : Fin 7, y ≠ w' a := fun a => by dsimp only [w']; split_ifs <;> [exact hyv 2; exact hyw a]
      have hyv_adj' : ∀ i : Fin 5, G.Adj y (v' i) ↔ i = 0 ∨ i = 2 := by
        intro i; dsimp only [v']; fin_cases i
        · exact iff_of_true hyv0 (by decide)
        · exact iff_of_false hnyv1 (by decide)
        · exact iff_of_true hy6 (by decide)
        · exact iff_of_false hnyv3 (by decide)
        · exact iff_of_false hnyv4 (by decide)
      have hgo' (s23 : Bool)
          (h0 : G.Adj y (w' (permTwin s23 ⟨2, by omega⟩ 0)))
          (h1' : G.Adj y (w' (permTwin s23 ⟨2, by omega⟩ 1)))
          (h2' : G.Adj y (w' (permTwin s23 ⟨2, by omega⟩ 2)))
          (h3' : ¬ G.Adj y (w' (permTwin s23 ⟨2, by omega⟩ 3)))
          (h4' : G.Adj y (w' (permTwin s23 ⟨2, by omega⟩ 4)))
          (h5' : G.Adj y (w' (permTwin s23 ⟨2, by omega⟩ 5)))
          (h6' : ¬ G.Adj y (w' (permTwin s23 ⟨2, by omega⟩ 6))) : False := by
        refine huse v' w' s23 ⟨2, by omega⟩ hv' hw' ha' hwind' hwout' hwc' hyv' hyw' hyv_adj' (fun a => ?_)
        fin_cases a
        · exact iff_of_true h0 (by decide)
        · exact iff_of_true h1' (by decide)
        · exact iff_of_true h2' (by decide)
        · exact iff_of_false h3' (by decide)
        · exact iff_of_true h4' (by decide)
        · exact iff_of_true h5' (by decide)
        · exact iff_of_false h6' (by decide)
      rcases h23 with ⟨hy2, hny3⟩ | ⟨hny2, hy3⟩
      · exact hgo' false hy0 hy1 hy2 hny3 hy4 hy5 hnyv2
      · exact hgo' true hy0 hy1 hy3 hny2 hy4 hy5 hnyv2
  · exact h2 G hdeg ht htf hdom v w hv hw ha hwind hwout hwc
      (fun y hyv hyw hv0 hnv1 hnv3 hnv4 ⟨h0, h1', h23, h2456⟩ =>
        hex ⟨y, hyv, hyw, hv0, hnv1, hnv3, hnv4, h0, h1', h23, h2456⟩)

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H4_R1
