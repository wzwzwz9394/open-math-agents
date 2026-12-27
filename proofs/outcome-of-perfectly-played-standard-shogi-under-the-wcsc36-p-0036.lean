import OMAStatements.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036

namespace OMA.P_shogi0036
open OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036

theorem notSW (G : FiniteGame) : ∀ (n : Nat) (s : G.State) (t : Bool),
    ¬ SenteWins G n s t ↔ GoteAvoidsLoss G n s t := by
  intro n
  induction n with
  | zero => intro s t; simp [SenteWins, GoteAvoidsLoss]
  | succ n ih =>
    intro s t
    cases h : G.terminal s with
    | some o => simp [SenteWins, GoteAvoidsLoss, h]
    | none =>
      cases t <;> simp [SenteWins, GoteAvoidsLoss, h, ← ih]

theorem notGW (G : FiniteGame) : ∀ (n : Nat) (s : G.State) (t : Bool),
    ¬ GoteWins G n s t ↔ SenteAvoidsLoss G n s t := by
  intro n
  induction n with
  | zero => intro s t; simp [GoteWins, SenteAvoidsLoss]
  | succ n ih =>
    intro s t
    cases h : G.terminal s with
    | some o => simp [GoteWins, SenteAvoidsLoss, h]
    | none =>
      cases t <;> simp [GoteWins, SenteAvoidsLoss, h, ← ih]

theorem gw_gal (G : FiniteGame) : ∀ (n : Nat) (s : G.State) (t : Bool),
    GoteWins G n s t → GoteAvoidsLoss G n s t := by
  intro n
  induction n with
  | zero => intro s t h; simp only [GoteWins, GoteAvoidsLoss] at *; rw [h]; decide
  | succ n ih =>
    intro s t hw
    cases h : G.terminal s with
    | some o =>
      simp only [GoteWins, GoteAvoidsLoss, h] at *
      subst hw; decide
    | none =>
      cases t
      · simp only [GoteWins, GoteAvoidsLoss, h] at *
        obtain ⟨s', hs', hw'⟩ := hw
        exact ⟨s', hs', ih _ _ hw'⟩
      · simp only [GoteWins, GoteAvoidsLoss, h] at *
        intro s' hs'
        exact ih _ _ (hw s' hs')

theorem score (ps : List NonKingPiece) : totalScore ps = 4 * majorCount ps + ps.length := by
  induction ps with
  | nil => simp [totalScore, majorCount]
  | cons p ps ih =>
    simp only [totalScore, majorCount] at *
    cases p <;> simp [pieceScore, List.filter_cons, ih] <;> omega

end OMA.P_shogi0036

open OMA.P_shogi0036 in
theorem OMA.solution : type_of% @OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036.main := by
  refine ⟨?_, score, ?_⟩
  · intro G s₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h1 : OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036.SenteWins G 320 s₀ true
      · exact Or.inl h1
      · by_cases h2 : OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036.GoteWins G 320 s₀ true
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨(notGW G _ _ _).1 h2, (notSW G _ _ _).1 h1⟩)
    · rintro ⟨h1, h2⟩
      exact (notSW G _ _ _).2 (gw_gal G _ _ _ h2) h1
    · intro h1 h2
      exact (notSW G _ _ _).2 h2 h1
    · intro h1 h2
      exact (notGW G _ _ _).2 h2 h1
  · intro ps hl hm
    rw [score, hl]
    omega
