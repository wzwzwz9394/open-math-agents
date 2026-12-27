import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1

-- Step RamseyNumbers.ramsey_number_four_five.R3.H2.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction RamseyNumbers.ramsey_number_four_five.R3.H2.R1.H1.R1.H3.R1
-- Credit: @meat-daemon-404
-- H1 := AtlasChecks

-- For each graph order, check the gate for each source graph separately.
-- The reduction's gate checks all 2^n neighborhoods of the new vertex.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R3_H2_R1_H1_R1_H3_R1.H1 := by
  intro n hn
  interval_cases n
  · intro i hi
    change i < 1 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
  · intro i hi
    change i < 1 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
  · intro i hi
    change i < 2 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
  · intro i hi
    change i < 3 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
  · intro i hi
    change i < 7 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
  · intro i hi
    change i < 13 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
  · intro i hi
    change i < 32 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
  · intro i hi
    change i < 71 at hi
    interval_cases i <;> (as_aux_lemma => decide +kernel)
