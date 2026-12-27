import OMAReductions.R_oeis_a317190_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
open OMA.S_oeis_a317190

-- On the first column only the vertical exclusion is active.
private theorem firstColumn (a : ℕ → ℕ → ℕ)
    (h : ∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c))
    (r : ℕ) : a r 0 = r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hm := h r 0
    apply le_antisymm
    · apply hm.2
      rintro (⟨s, hs, he⟩ | ⟨t, ht, _⟩ | ⟨d, hd, _, hu, _⟩ | ⟨d, hd, hu, _⟩)
      · exact hs.ne ((ih s hs).symm.trans he)
      all_goals omega
    · by_contra! lt
      exact hm.1 (.inl ⟨a r 0, lt, ih _ lt⟩)

theorem OMA.solution : OMA.R_oeis_a317190_R1_H2_R1.H2 := by
  intro a ha least
  have e := firstColumn a least 0
  omega
