import OMAReductions.R_oeis_a196935_R1_H1_R1_H2_R1

-- Step oeis-a196935.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a196935.R1.H1.R1.H2.R1
-- Credit: @<handle>

theorem OMA.solution : OMA.R_oeis_a196935_R1_H1_R1_H2_R1.H1 := by
  intro p h1 h2 hp
  interval_cases p <;> norm_num at hp
  exacts [
    ⟨3, 499, by norm_num⟩, ⟨5, 509, by norm_num⟩, ⟨3, 523, by norm_num⟩, ⟨17, 521, by norm_num⟩, ⟨19, 523, by norm_num⟩, ⟨7, 547, by norm_num⟩,
    ⟨5, 557, by norm_num⟩, ⟨3, 563, by norm_num⟩, ⟨17, 569, by norm_num⟩, ⟨7, 607, by norm_num⟩, ⟨3, 619, by norm_num⟩, ⟨7, 619, by norm_num⟩,
    ⟨3, 631, by norm_num⟩, ⟨3, 659, by norm_num⟩, ⟨13, 661, by norm_num⟩, ⟨3, 691, by norm_num⟩, ⟨7, 691, by norm_num⟩, ⟨5, 701, by norm_num⟩,
    ⟨17, 701, by norm_num⟩, ⟨7, 727, by norm_num⟩, ⟨3, 743, by norm_num⟩, ⟨7, 751, by norm_num⟩, ⟨5, 761, by norm_num⟩, ⟨5, 773, by norm_num⟩,
    ⟨7, 787, by norm_num⟩, ⟨5, 797, by norm_num⟩, ⟨7, 811, by norm_num⟩, ⟨11, 827, by norm_num⟩, ⟨3, 839, by norm_num⟩, ⟨3, 859, by norm_num⟩,
    ⟨3, 863, by norm_num⟩, ⟨19, 859, by norm_num⟩, ⟨3, 883, by norm_num⟩, ⟨11, 887, by norm_num⟩, ⟨3, 911, by norm_num⟩, ⟨3, 919, by norm_num⟩,
    ⟨7, 919, by norm_num⟩, ⟨5, 929, by norm_num⟩, ⟨5, 953, by norm_num⟩, ⟨3, 971, by norm_num⟩, ⟨5, 977, by norm_num⟩, ⟨7, 991, by norm_num⟩,
    ⟨23, 983, by norm_num⟩, ⟨5, 1013, by norm_num⟩, ⟨3, 1039, by norm_num⟩, ⟨7, 1039, by norm_num⟩, ⟨13, 1069, by norm_num⟩, ⟨3, 1091, by norm_num⟩]
