import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: starts below 20971520

For each of the 200 listed residues `r` modulo `655360` and each `16 ≤ q < 32`, the ordinary
Collatz orbit of `655360 * q + r` is computed until it drops below its start or meets a multiple
of `5` (at most 200 steps; the longest needs 155). Both contradict the hypotheses.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

def lo : List ℕ :=
  [319, 511, 639, 959, 1279, 1407, 1919, 1951, 1959, 2111, 2287, 2559, 2879, 3431, 3567, 3839,
   3867, 4719, 5119, 5147, 5151, 5167, 5351, 5659, 5759, 6079, 6351, 6367, 6471, 6847, 7167, 7359,
   7407, 7679, 7727, 8127, 8191, 8319, 8359, 8511, 8639, 8859, 9471, 9499, 9727, 9831, 9967, 10399,
   10599, 10687, 10751, 10911, 11007, 11039, 11071, 11111, 11391, 11419, 11519, 11591, 12191,
   12287, 12479, 12539, 12767, 12847, 12959, 13039, 13471, 14079, 14591, 14619, 14719, 14951,
   14959, 15387, 15519, 15899, 15999, 16031, 16127, 16367, 16447, 16607, 16667, 16711, 17087,
   17179, 17279, 17407, 17647, 17791, 17887, 17967, 18287, 18431, 18687, 18927, 19227, 19271,
   19327, 19439, 19559, 19711, 20479, 41119, 41319, 41439, 41471, 41599, 42367, 42587, 42779,
   43247, 43487, 43519, 43679, 43839, 44199, 44391, 44479, 44751, 44827, 45147, 45247, 46047,
   46107, 46311, 46559, 46591, 46719, 46751, 46951, 47311, 47431, 47719, 47999, 48127, 48319,
   48367, 48511, 48639, 48671, 48999, 49087, 49471, 49599, 49647, 49991, 50079, 50159, 163999,
   164319, 164607, 164799, 165119, 165279, 165467, 165659, 165759, 165791, 165799, 165951, 166127,
   166367, 166399, 166631, 166719, 167271, 167551, 167631, 167679, 168159, 168991, 169007, 169191,
   169199, 169599, 169631, 170191, 170311, 171007, 171247, 171519, 171867, 171967, 172031, 172159,
   172199, 172391, 172479, 172959, 173159, 173339, 173671, 174079, 174239, 174439, 174527, 174559]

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
private lemma tab16 : lo.all (fun r => run (655360 * 16 + r) 200 (655360 * 16 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab17 : lo.all (fun r => run (655360 * 17 + r) 200 (655360 * 17 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab18 : lo.all (fun r => run (655360 * 18 + r) 200 (655360 * 18 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab19 : lo.all (fun r => run (655360 * 19 + r) 200 (655360 * 19 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab20 : lo.all (fun r => run (655360 * 20 + r) 200 (655360 * 20 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab21 : lo.all (fun r => run (655360 * 21 + r) 200 (655360 * 21 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab22 : lo.all (fun r => run (655360 * 22 + r) 200 (655360 * 22 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab23 : lo.all (fun r => run (655360 * 23 + r) 200 (655360 * 23 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab24 : lo.all (fun r => run (655360 * 24 + r) 200 (655360 * 24 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab25 : lo.all (fun r => run (655360 * 25 + r) 200 (655360 * 25 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab26 : lo.all (fun r => run (655360 * 26 + r) 200 (655360 * 26 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab27 : lo.all (fun r => run (655360 * 27 + r) 200 (655360 * 27 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab28 : lo.all (fun r => run (655360 * 28 + r) 200 (655360 * 28 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab29 : lo.all (fun r => run (655360 * 29 + r) 200 (655360 * 29 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab30 : lo.all (fun r => run (655360 * 30 + r) 200 (655360 * 30 + r)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma tab31 : lo.all (fun r => run (655360 * 31 + r) 200 (655360 * 31 + r)) = true := by
  decide +kernel

theorem key : ∀ q, 16 ≤ q → q < 32 → ∀ r ∈ lo,
    run (655360 * q + r) 200 (655360 * q + r) = true := by
  intro q h1 h2
  interval_cases q
  · exact List.all_eq_true.mp tab16
  · exact List.all_eq_true.mp tab17
  · exact List.all_eq_true.mp tab18
  · exact List.all_eq_true.mp tab19
  · exact List.all_eq_true.mp tab20
  · exact List.all_eq_true.mp tab21
  · exact List.all_eq_true.mp tab22
  · exact List.all_eq_true.mp tab23
  · exact List.all_eq_true.mp tab24
  · exact List.all_eq_true.mp tab25
  · exact List.all_eq_true.mp tab26
  · exact List.all_eq_true.mp tab27
  · exact List.all_eq_true.mp tab28
  · exact List.all_eq_true.mp tab29
  · exact List.all_eq_true.mp tab30
  · exact List.all_eq_true.mp tab31

end OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a h0 hX hS hmin hrec h5
  have e := key (a 0 / 655360) (by omega) (by omega) (a 0 % 655360) hS
  rw [Nat.div_add_mod] at e
  obtain ⟨i, hi⟩ := run_sound a hrec (a 0) 200 (a 0) 0 rfl e
  rcases hi with hi | hi
  · exact absurd (hmin i) (by omega)
  · exact h5 i hi
