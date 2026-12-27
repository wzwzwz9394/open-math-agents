import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
List-table executable-checker reduction for (2,3,7;10) alternating-quotient witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3` to three modular statements:
- `H1`: Soundness of the O(sqrt p) computable trial-division primality check.
- `H2`: Soundness of BFS distance-and-parent descent reachability for raw `(ta, tc)` tables.
- `H3`: Existence of concrete `List ℕ` tables `(la, lc, ldist, lpar)` and a `List Bool` word
  exhibiting a `(2,3,7;10)` action with a prime `p`-cycle (`n / 2 < p`, `p + 3 ≤ n`) and `m = 1`,
  expressed purely via `List.getD` and computable checks so any concrete witness compiles by
  chunked `decide +kernel`.
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ,
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true →
    Nat.Prime p

def H2 : Prop :=
  ∀ (n : ℕ) (ta tc td tpar : ℕ → ℕ),
    td 0 = 0 →
    (∀ i < n, i ≠ 0 →
      tpar i < n ∧ td (tpar i) < td i ∧ (ta (tpar i) = i ∨ tc (tpar i) = i)) →
    ∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i

def H3 : Prop :=
  ∃ (la lc ldist lpar : List ℕ) (word : List Bool) (x p : ℕ),
    let n := la.length
    5 ≤ n ∧
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true ∧
    n / 2 < p ∧ p + 3 ≤ n ∧
    lc.length = n ∧ ldist.length = n ∧ lpar.length = n ∧
    ldist.getD 0 0 = 0 ∧
    (∀ i < n,
      let ai := la.getD i 0
      let ci := lc.getD i 0
      ai < n ∧ ci < n ∧
      la.getD ai 0 = i ∧
      (fun y => lc.getD y 0)^[7] i = i ∧
      (fun y => la.getD (lc.getD y 0) 0)^[3] i = i ∧
      (fun y => la.getD (lc.getD (lc.getD (lc.getD y 0) 0) 0) 0)^[10] i = i) ∧
    (∀ i < n, i ≠ 0 →
      let pi := lpar.getD i 0
      pi < n ∧ ldist.getD pi 0 < ldist.getD i 0 ∧
      (la.getD pi 0 = i ∨ lc.getD pi 0 = i)) ∧
    x < n ∧
    word.foldr (fun bit acc => if bit then lc.getD acc 0 else la.getD acc 0) x ≠ x ∧
    (fun y => word.foldr (fun bit acc => if bit then lc.getD acc 0 else la.getD acc 0) y)^[p] x = x

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hPrime hReach hWit
  rcases hWit with
    ⟨la, lc, ldist, lpar, word, x, p, hn, hpchk, hhalf, hpn,
      _hlc, _hld, _hlp, hd0, hrel, hdesc, hx_lt, hwx_ne, hwp_eq⟩
  let n : ℕ := la.length
  let ta : ℕ → ℕ := fun i => la.getD i 0
  let tc : ℕ → ℕ := fun i => lc.getD i 0
  let td : ℕ → ℕ := fun i => ldist.getD i 0
  let tpar : ℕ → ℕ := fun i => lpar.getD i 0
  refine ⟨n, p, 1, hn, hPrime p hpchk, hhalf, hpn, ta, tc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, word, x, hx_lt, ?_, ?_⟩
  · intro i hi; exact (hrel i hi).1
  · intro i hi; exact (hrel i hi).2.1
  · intro i hi; exact (hrel i hi).2.2.1
  · intro i hi; exact (hrel i hi).2.2.2.1
  · intro i hi; exact (hrel i hi).2.2.2.2.1
  · intro i hi; exact (hrel i hi).2.2.2.2.2
  · exact hReach n ta tc td tpar hd0 hdesc
  · simpa [ta, tc, Function.iterate_one] using hwx_ne
  · simpa [ta, tc, one_mul] using hwp_eq

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
