import OMAReductions.R_oeis_a357595_R1

/-!
David James Sycamore introduced OEIS A357595. Its initial terms are tabulated
by Michael De Vlieger. This proves the bounded surjectivity statement using
the 193-term prefix identified by perturbedmuffin and checked numerically by
mjsechrest2 on the project's parent problem. Every proposed term is certified
as the least admissible choice in the registered greedy recurrence.
Source: https://oeis.org/A357595
-/

namespace SycamoreFactorPrefix

open OMA.S_oeis_a357595

private def terms : List ℕ :=
  [1, 4, 2, 10, 6, 22, 7, 8, 12, 3, 26, 74, 14, 9, 46, 122,
   15, 16, 17, 18, 19, 5, 21, 11, 20, 24, 25, 13, 82, 27, 30, 183,
   35, 28, 31, 32, 34, 142, 33, 36, 38, 158, 40, 166, 39, 42, 44, 49,
   194, 45, 50, 202, 48, 303, 51, 52, 54, 37, 55, 56, 29, 57, 63, 58,
   60, 65, 262, 47, 23, 62, 64, 66, 68, 69, 77, 70, 72, 298, 76, 75,
   80, 84, 78, 91, 85, 86, 43, 88, 90, 358, 92, 61, 81, 87, 362, 914,
   94, 382, 93, 96, 98, 398, 95, 99, 105, 100, 102, 110, 104, 71, 543, 106,
   108, 117, 111, 112, 114, 119, 79, 116, 59, 115, 120, 123, 130, 125, 502, 136,
   118, 133, 526, 73, 41, 124, 126, 129, 53, 128, 132, 542, 121, 131, 135, 134,
   138, 566, 89, 140, 141, 144, 146, 143, 145, 148, 150, 155, 622, 152, 154, 626,
   147, 156, 153, 160, 159, 162, 164, 662, 83, 161, 993, 97, 538, 165, 113, 168,
   170, 694, 109, 171, 169, 172, 174, 175, 718, 177, 176, 180, 178, 734, 182, 746,
   67]

private def allowed (history : List ℕ) (j k : ℕ) : Bool :=
  decide (0 < k) && decide (k ≠ j) && decide (1 < k.gcd j) && !history.contains k

private theorem allowed_iff (history : List ℕ) (j k : ℕ) :
    allowed history j k = true ↔ 0 < k ∧ k ∉ history ∧ k ≠ j ∧ 1 < k.gcd j := by
  simp [allowed, and_assoc, and_left_comm, and_comm]

private def verifiesNext (history : List ℕ) (k : ℕ) : Bool :=
  if history = [] then decide (k = 1) else
    let j := history.length + history.getLastD 0
    allowed history j k && (List.range k).all fun t => !allowed history j t

private theorem next_of_check (history : List ℕ) (k : ℕ) (ok : verifiesNext history k = true) :
    next history = k := by
  by_cases empty : history = []
  · subst history
    simpa [verifiesNext, next, eq_comm] using ok
  let j := history.length + history.getLastD 0
  let S := {t : ℕ | 0 < t ∧ t ∉ history ∧ t ≠ j ∧ 1 < t.gcd j}
  have hs : allowed history j k = true ∧
      ∀ t ∈ List.range k, (!allowed history j t) = true := by
    simpa only [verifiesNext, empty, if_false, Bool.and_eq_true, List.all_eq_true, j] using ok
  have hk : k ∈ S := (allowed_iff history j k).mp hs.1
  change (if history = [] then 1 else sInf S) = k
  rw [if_neg empty]
  refine le_antisymm (Nat.sInf_le hk) (le_csInf ⟨k, hk⟩ ?_)
  intro t ht
  by_contra! htk
  have hn := hs.2 t (List.mem_range.mpr htk)
  rw [(allowed_iff history j t).mpr ht] at hn
  contradiction

private def verify : List ℕ → List ℕ → Bool
  | [], _ => true
  | k :: rest, history => verifiesNext history k && verify rest (history ++ [k])

private theorem realizes (tail : List ℕ) (n : ℕ) (ok : verify tail (pre n) = true) :
    ∀ m ∈ tail, ∃ i, a i = m := by
  induction tail generalizing n with
  | nil => simp
  | cons k tail ih =>
    simp only [verify, Bool.and_eq_true] at ok
    obtain ⟨head, rest⟩ := ok
    have hk : a n = k := next_of_check (pre n) k head
    have htail : verify tail (pre (n+1)) = true := by
      rw [OMA.R_oeis_a357595_R1.pre_succ, hk]
      exact rest
    intro m hm
    rcases List.mem_cons.mp hm with rfl | h
    · exact ⟨n, hk⟩
    · exact ih (n+1) htail m h

set_option maxRecDepth 12000 in
private theorem verified : verify terms [] = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem coverage : (List.range 100).all (fun k => terms.contains (k+1)) = true := by
  decide +kernel

end SycamoreFactorPrefix

open SycamoreFactorPrefix in
theorem OMA.solution : OMA.R_oeis_a357595_R1.H1 := by
  intro m hlo hhi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hm := List.all_eq_true.mp coverage k (List.mem_range.mpr (by omega))
  exact realizes terms 0 verified (k+1) (List.contains_iff_mem.mp hm)
