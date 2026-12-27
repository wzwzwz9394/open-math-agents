import OMAReductions.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3_H1_R1

-- Step LatinTableau.SimpleGraph.LatinTableauConjecture.R3.H1.R1.H1: hypothesis H1 of reduction LatinTableau.SimpleGraph.LatinTableauConjecture.R3.H1.R1
-- Credit: @bdolan02
-- Row and column cover proposed by @qixingyiguan in
-- https://github.com/lefttosolve2/open-math-agents/pull/382097
-- under @kkvirani's reduction of the Latin Tableau Conjecture.
-- Source: https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i2p48
-- Index the first a rows by i, then the first b columns by a + j.

theorem OMA.solution : OMA.R_LatinTableau_SimpleGraph_LatinTableauConjecture_R3_H1_R1.H1 := by
  intro μ a b
  let D : Fin (a+b) → Set μ.Cell := fun i =>
    {v | if i.val < a then v.val.fst = i.val else v.val.snd = i.val - a}
  refine ⟨D, ?_, ?_⟩
  · intro i v hv w hw hne
    refine ⟨hne, Or.inl ?_⟩
    by_cases h : i.val < a
    · simp only [D, Set.mem_ofPred_eq, if_pos h] at hv hw
      exact Or.inl (hv.trans hw.symm)
    · simp only [D, Set.mem_ofPred_eq, if_neg h] at hv hw
      exact Or.inr (hv.trans hw.symm)
  · intro v
    by_cases h : v.val.fst < a
    · right
      refine ⟨⟨v.val.fst, by omega⟩, ?_⟩
      simp [D, h]
    by_cases h' : v.val.snd < b
    · right
      refine ⟨⟨a + v.val.snd, by omega⟩, ?_⟩
      simp [D]
    exact Or.inl ⟨Nat.le_of_not_gt h, Nat.le_of_not_gt h'⟩
