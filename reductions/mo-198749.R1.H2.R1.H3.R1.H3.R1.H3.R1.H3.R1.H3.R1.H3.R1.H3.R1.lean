import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Executable single-Boolean-checker and arbitrary-word-power reduction for (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3` to three modular statements:
- `H1`: Soundness of the single computable `List.all` Boolean checker for the canonical-7-cycle
  `(2,3,7;10)` relations and BFS descent reachability on `0 .. n - 1`.
- `H2`: Word-repetition lemma lifting any word with `w^[m] x ≠ x` and `w^[m * p] x = x` to a
  single-step `List Bool` word, together with soundness of trial-division primality checking.
- `H3`: Purely executable existence of `(k, la, ldist, lpar, word, x, m, p)` passing the
  single Boolean relation/BFS checker, trial-division primality check, and `m`-power `p`-cycle check.
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (k : ℕ) (la ldist lpar : List ℕ),
    let n := la.length
    let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
    let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
    7 * k ≤ n →
    ldist.getD 0 0 = 0 →
    (List.range n).all (fun i =>
      let ai := la.getD i 0
      decide (ai < n) &&
      decide (la.getD ai 0 = i) &&
      decide ((fun y => la.getD (tc y) 0)^[3] i = i) &&
      decide ((fun y => la.getD (tc3 y) 0)^[10] i = i) &&
      (decide (i = 0) ||
        (let pi := lpar.getD i 0
         decide (pi < n) &&
         decide (ldist.getD pi 0 < ldist.getD i 0) &&
         (decide (la.getD pi 0 = i) || decide (tc pi = i))))) = true →
    (∀ i < n,
      la.getD i 0 < n ∧
      la.getD (la.getD i 0) 0 = i ∧
      (fun y => la.getD (tc y) 0)^[3] i = i ∧
      (fun y => la.getD (tc3 y) 0)^[10] i = i) ∧
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then tc acc else la.getD acc 0) 0 = i)

def H2 : Prop :=
  (∀ (fa fc : ℕ → ℕ) (word : List Bool) (x m p : ℕ),
    (fun y => word.foldr (fun bit acc => if bit then fc acc else fa acc) y)^[m] x ≠ x →
    (fun y => word.foldr (fun bit acc => if bit then fc acc else fa acc) y)^[m * p] x = x →
    ∃ word' : List Bool,
      word'.foldr (fun bit acc => if bit then fc acc else fa acc) x ≠ x ∧
      (fun y => word'.foldr (fun bit acc => if bit then fc acc else fa acc) y)^[p] x = x) ∧
  (∀ p : ℕ,
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true →
    Nat.Prime p)

def H3 : Prop :=
  ∃ (k : ℕ) (la ldist lpar : List ℕ) (word : List Bool) (x m p : ℕ),
    let n := la.length
    let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
    let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
    5 ≤ n ∧ 7 * k ≤ n ∧ n / 2 < p ∧ p + 3 ≤ n ∧ x < n ∧
    ldist.getD 0 0 = 0 ∧
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true ∧
    (List.range n).all (fun i =>
      let ai := la.getD i 0
      decide (ai < n) &&
      decide (la.getD ai 0 = i) &&
      decide ((fun y => la.getD (tc y) 0)^[3] i = i) &&
      decide ((fun y => la.getD (tc3 y) 0)^[10] i = i) &&
      (decide (i = 0) ||
        (let pi := lpar.getD i 0
         decide (pi < n) &&
         decide (ldist.getD pi 0 < ldist.getD i 0) &&
         (decide (la.getD pi 0 = i) || decide (tc pi = i))))) = true ∧
    (fun y => word.foldr (fun bit acc => if bit then tc acc else la.getD acc 0) y)^[m] x ≠ x ∧
    (fun y => word.foldr (fun bit acc => if bit then tc acc else la.getD acc 0) y)^[m * p] x = x

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hChk hWordPrime hWit
  rcases hWordPrime with ⟨hRep, hPrime⟩
  rcases hWit with
    ⟨k, la, ldist, lpar, word, x, m, p, hn, h7k, hhalf, hpn, hx, hd0, hpchk, hall, hwm_ne, hwmp_eq⟩
  let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
  obtain ⟨hrel, hreach⟩ := hChk k la ldist lpar h7k hd0 hall
  obtain ⟨word', hwx_ne, hwp_eq⟩ := hRep (fun y => la.getD y 0) tc word x m p hwm_ne hwmp_eq
  refine ⟨la.length, k, p, hn, h7k, hPrime p hpchk, hhalf, hpn, (fun y => la.getD y 0),
    ?_, ?_, ?_, ?_, hreach, word', x, hx, hwx_ne, hwp_eq⟩
  · intro i hi; exact (hrel i hi).1
  · intro i hi; exact (hrel i hi).2.1
  · intro i hi; exact (hrel i hi).2.2.1
  · intro i hi; exact (hrel i hi).2.2.2

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
