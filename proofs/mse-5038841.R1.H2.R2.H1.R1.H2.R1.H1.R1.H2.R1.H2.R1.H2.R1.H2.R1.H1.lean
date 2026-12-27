import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: starts below 10485760

For each of the 224 listed residues `r` modulo `163840` and each `32 ≤ q < 64`, the ordinary
Collatz orbit of `163840 * q + r` is computed until it drops below its start or meets a multiple
of `5` (at most 160 steps; the longest needs 122). Both contradict the hypotheses.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

def lo : List ℕ :=
  [159, 239, 319, 479, 511, 639, 767, 959, 1179, 1279, 1407, 1439, 1627, 1819, 1919, 1951, 1959,
   2111, 2159, 2287, 2527, 2559, 2791, 2879, 2927, 3391, 3431, 3567, 3711, 3791, 3839, 3867,
   4319, 4351, 4719, 5119, 5147, 5151, 5167, 5351, 5359, 5659, 5759, 5791, 6079, 6207, 6351,
   6367, 6471, 6847, 7167, 7359, 7407, 7647, 7679, 7711, 7727, 8027, 8127, 8191, 8319, 8359,
   8511, 8551, 8639, 8679, 8859, 9119, 9319, 9471, 9499, 9727, 9831, 9967, 10239, 10399, 10599,
   10687, 10719, 10751, 10911, 11007, 11039, 11071, 11111, 11199, 11391, 11419, 11519, 11591,
   12191, 12287, 12479, 12539, 12767, 12799, 12847, 12959, 13039, 13159, 13311, 13471, 13671,
   13951, 14079, 14207, 14427, 14591, 14619, 14719, 14747, 14951, 14959, 15359, 15387, 15519,
   15599, 15899, 15999, 16031, 16079, 16127, 16367, 16447, 16511, 16607, 16667, 16711, 17087,
   17179, 17279, 17311, 17407, 17647, 17659, 17791, 17887, 17967, 18159, 18287, 18431, 18559,
   18687, 18919, 18927, 19071, 19151, 19227, 19271, 19327, 19439, 19559, 19711, 19739, 19967,
   20207, 20479, 40987, 41119, 41319, 41439, 41471, 41599, 41727, 41919, 42239, 42367, 42587,
   42779, 43071, 43119, 43247, 43487, 43519, 43679, 43839, 44199, 44351, 44391, 44479, 44671,
   44751, 44827, 45147, 45247, 45679, 46047, 46079, 46107, 46127, 46311, 46319, 46527, 46559,
   46591, 46719, 46751, 46951, 47311, 47327, 47387, 47431, 47487, 47719, 47807, 47999, 48127,
   48319, 48367, 48511, 48639, 48671, 48999, 49087, 49151, 49311, 49471, 49599, 49647, 49991,
   50047, 50079, 50159, 50267]

def run (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => decide (x < n) || decide (x % 5 = 0) ||
      run n f (if x % 2 = 0 then x / 2 else 3 * x + 1)

theorem run_sound (a : ℕ → ℕ)
    (hrec : ∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1) (n : ℕ) :
    ∀ f x j, a j = x → run n f x = true → ∃ i, a i < n ∨ a i % 5 = 0
  | 0, _, _, _, h => by simp [run] at h
  | f + 1, x, j, hj, h => by
    simp only [run, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · exact ⟨j, Or.inl (hj ▸ h)⟩
    · exact ⟨j, Or.inr (hj ▸ h)⟩
    · exact run_sound a hrec n f _ (j + 1) (by rw [hrec, hj]) h

set_option maxRecDepth 100000 in
private lemma tab32 : lo.all (fun r => run (163840 * 32 + r) 160 (163840 * 32 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab33 : lo.all (fun r => run (163840 * 33 + r) 160 (163840 * 33 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab34 : lo.all (fun r => run (163840 * 34 + r) 160 (163840 * 34 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab35 : lo.all (fun r => run (163840 * 35 + r) 160 (163840 * 35 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab36 : lo.all (fun r => run (163840 * 36 + r) 160 (163840 * 36 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab37 : lo.all (fun r => run (163840 * 37 + r) 160 (163840 * 37 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab38 : lo.all (fun r => run (163840 * 38 + r) 160 (163840 * 38 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab39 : lo.all (fun r => run (163840 * 39 + r) 160 (163840 * 39 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab40 : lo.all (fun r => run (163840 * 40 + r) 160 (163840 * 40 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab41 : lo.all (fun r => run (163840 * 41 + r) 160 (163840 * 41 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab42 : lo.all (fun r => run (163840 * 42 + r) 160 (163840 * 42 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab43 : lo.all (fun r => run (163840 * 43 + r) 160 (163840 * 43 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab44 : lo.all (fun r => run (163840 * 44 + r) 160 (163840 * 44 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab45 : lo.all (fun r => run (163840 * 45 + r) 160 (163840 * 45 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab46 : lo.all (fun r => run (163840 * 46 + r) 160 (163840 * 46 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab47 : lo.all (fun r => run (163840 * 47 + r) 160 (163840 * 47 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab48 : lo.all (fun r => run (163840 * 48 + r) 160 (163840 * 48 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab49 : lo.all (fun r => run (163840 * 49 + r) 160 (163840 * 49 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab50 : lo.all (fun r => run (163840 * 50 + r) 160 (163840 * 50 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab51 : lo.all (fun r => run (163840 * 51 + r) 160 (163840 * 51 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab52 : lo.all (fun r => run (163840 * 52 + r) 160 (163840 * 52 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab53 : lo.all (fun r => run (163840 * 53 + r) 160 (163840 * 53 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab54 : lo.all (fun r => run (163840 * 54 + r) 160 (163840 * 54 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab55 : lo.all (fun r => run (163840 * 55 + r) 160 (163840 * 55 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab56 : lo.all (fun r => run (163840 * 56 + r) 160 (163840 * 56 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab57 : lo.all (fun r => run (163840 * 57 + r) 160 (163840 * 57 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab58 : lo.all (fun r => run (163840 * 58 + r) 160 (163840 * 58 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab59 : lo.all (fun r => run (163840 * 59 + r) 160 (163840 * 59 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab60 : lo.all (fun r => run (163840 * 60 + r) 160 (163840 * 60 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab61 : lo.all (fun r => run (163840 * 61 + r) 160 (163840 * 61 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab62 : lo.all (fun r => run (163840 * 62 + r) 160 (163840 * 62 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab63 : lo.all (fun r => run (163840 * 63 + r) 160 (163840 * 63 + r)) = true := by
  decide +kernel

theorem key : ∀ q, 32 ≤ q → q < 64 → ∀ r ∈ lo,
    run (163840 * q + r) 160 (163840 * q + r) = true := by
  intro q h1 h2
  interval_cases q
  · exact List.all_eq_true.mp tab32
  · exact List.all_eq_true.mp tab33
  · exact List.all_eq_true.mp tab34
  · exact List.all_eq_true.mp tab35
  · exact List.all_eq_true.mp tab36
  · exact List.all_eq_true.mp tab37
  · exact List.all_eq_true.mp tab38
  · exact List.all_eq_true.mp tab39
  · exact List.all_eq_true.mp tab40
  · exact List.all_eq_true.mp tab41
  · exact List.all_eq_true.mp tab42
  · exact List.all_eq_true.mp tab43
  · exact List.all_eq_true.mp tab44
  · exact List.all_eq_true.mp tab45
  · exact List.all_eq_true.mp tab46
  · exact List.all_eq_true.mp tab47
  · exact List.all_eq_true.mp tab48
  · exact List.all_eq_true.mp tab49
  · exact List.all_eq_true.mp tab50
  · exact List.all_eq_true.mp tab51
  · exact List.all_eq_true.mp tab52
  · exact List.all_eq_true.mp tab53
  · exact List.all_eq_true.mp tab54
  · exact List.all_eq_true.mp tab55
  · exact List.all_eq_true.mp tab56
  · exact List.all_eq_true.mp tab57
  · exact List.all_eq_true.mp tab58
  · exact List.all_eq_true.mp tab59
  · exact List.all_eq_true.mp tab60
  · exact List.all_eq_true.mp tab61
  · exact List.all_eq_true.mp tab62
  · exact List.all_eq_true.mp tab63

end OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a h0 hX hS hmin hrec h5
  have e := key (a 0 / 163840) (by omega) (by omega) (a 0 % 163840) hS
  rw [Nat.div_add_mod] at e
  obtain ⟨i, hi⟩ := run_sound a hrec (a 0) 160 (a 0) 0 rfl e
  rcases hi with hi | hi
  · exact absurd (hmin i) (by omega)
  · exact h5 i hi
