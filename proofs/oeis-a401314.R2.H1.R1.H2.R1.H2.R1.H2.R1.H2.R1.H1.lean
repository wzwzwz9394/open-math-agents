import OMAReductions.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `oeis-a401314.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.

For every `i` with `450 < i ≤ 600`, we verify via a certified computable
iteration checker (`reachesTwo` with fuel `220`) and `decide +kernel` that
`step^[t] (2 * (54 * i + 17)) = 2` for some `t : ℕ`.
-/

namespace OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a401314

private def reachesTwo : ℕ → ℕ → Bool
  | 0, y => y == 2
  | fuel + 1, y => if y == 2 then true else reachesTwo fuel (step y)

private lemma reachesTwo_sound : ∀ (fuel y : ℕ), reachesTwo fuel y = true →
    ∃ t : ℕ, step^[t] y = 2
  | 0, y, h => by
    simp only [reachesTwo, beq_iff_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, y, h => by
    unfold reachesTwo at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      exact ⟨0, heq⟩
    · rcases reachesTwo_sound fuel (step y) h with ⟨t, ht⟩
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply]⟩

private def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | i, count + 1 => reachesTwo 220 (2 * (54 * i + 17)) && checkRange (i + 1) count

private lemma checkRange_sound {lo count i : ℕ}
    (h : checkRange lo count = true) (hlo : lo ≤ i) (hhi : i < lo + count) :
    reachesTwo 220 (2 * (54 * i + 17)) = true := by
  induction count generalizing lo with
  | zero => omega
  | succ count ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

private lemma check_451_500 : checkRange 451 50 = true := by decide +kernel
private lemma check_501_550 : checkRange 501 50 = true := by decide +kernel
private lemma check_551_600 : checkRange 551 50 = true := by decide +kernel

end OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro i hlo hhi
  apply OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.reachesTwo_sound 220
  by_cases h1 : i < 501
  · exact OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.checkRange_sound
      OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.check_451_500 (by omega) h1
  · by_cases h2 : i < 551
    · exact OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.checkRange_sound
        OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.check_501_550 (by omega) h2
    · exact OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.checkRange_sound
        OMA.Proof_oeis_a401314_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.check_551_600 (by omega) (by omega)
