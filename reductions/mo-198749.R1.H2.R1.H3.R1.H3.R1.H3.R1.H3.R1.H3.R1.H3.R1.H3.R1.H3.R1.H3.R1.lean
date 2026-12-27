import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Chunked Array-table executable checker reduction for canonical-3-cycle (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`
to three modular statements tailored for low-RAM kernel checking at high degree (`n >= 119`):
- `H1`: Chunked `List.range` verification principle and trial-division primality soundness.
- `H2`: Soundness of the `Array Nat` canonical-3-cycle `(2,3,7;10)` relation and BFS descent
  Boolean checker, yielding pointwise identities and `List Bool` reachability from `0`.
- `H3`: Existence of chunk-verified `Array Nat` tables `(aa, adist, apar)` and a `List Bool`
  word exhibiting a `(2,3,7;10)` action with a prime `p`-cycle (`n / 2 < p`, `p + 3 <= n`).
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

def H1 : Prop :=
  (∀ (n B : ℕ) (f : ℕ → Bool),
    0 < B →
    (∀ c < (n + B - 1) / B,
      (List.range B).all (fun r => decide (n ≤ c * B + r) || f (c * B + r)) = true) →
    (List.range n).all f = true) ∧
  (∀ p : ℕ,
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true →
    Nat.Prime p)

def H2 : Prop :=
  ∀ (k3 : ℕ) (aa adist apar : Array ℕ),
    let n := aa.size
    let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
    let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
    adist.getD 0 0 = 0 →
    (List.range n).all (fun i =>
      let ai := aa.getD i 0
      decide (ai < n) &&
      decide (aa.getD ai 0 = i) &&
      decide ((fun y => aa.getD (fb y) 0)^[7] i = i) &&
      decide ((fun y => aa.getD (fb2 (aa.getD (fb y) 0)) 0)^[10] i = i) &&
      (decide (i = 0) ||
        (let pi := apar.getD i 0
         decide (pi < n) &&
         decide (adist.getD pi 0 < adist.getD i 0) &&
         (decide (aa.getD pi 0 = i) || decide (fb pi = i))))) = true →
    (∀ i < n, aa.getD i 0 < n) ∧
    (∀ i < n, aa.getD (aa.getD i 0) 0 = i) ∧
    (∀ i < n, (fun y => aa.getD (fb y) 0)^[7] i = i) ∧
    (∀ i < n, (fun y => aa.getD (fb2 (aa.getD (fb y) 0)) 0)^[10] i = i) ∧
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then fb acc else aa.getD acc 0) 0 = i)

def H3 : Prop :=
  ∃ (k3 B : ℕ) (aa adist apar : Array ℕ) (word : List Bool) (x m p : ℕ),
    let n := aa.size
    let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
    let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
    0 < B ∧ 5 ≤ n ∧ 3 * k3 ≤ n ∧ n / 2 < p ∧ p + 3 ≤ n ∧ x < n ∧
    adist.getD 0 0 = 0 ∧
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true ∧
    (∀ c < (n + B - 1) / B,
      (List.range B).all (fun r =>
        let i := c * B + r
        decide (n ≤ i) ||
          (let ai := aa.getD i 0
           decide (ai < n) &&
           decide (aa.getD ai 0 = i) &&
           decide ((fun y => aa.getD (fb y) 0)^[7] i = i) &&
           decide ((fun y => aa.getD (fb2 (aa.getD (fb y) 0)) 0)^[10] i = i) &&
           (decide (i = 0) ||
             (let pi := apar.getD i 0
              decide (pi < n) &&
              decide (adist.getD pi 0 < adist.getD i 0) &&
              (decide (aa.getD pi 0 = i) || decide (fb pi = i)))))) = true) ∧
    (fun y => word.foldr (fun bit acc => if bit then fb acc else aa.getD acc 0) y)^[m] x ≠ x ∧
    (fun y => word.foldr (fun bit acc => if bit then fb acc else aa.getD acc 0) y)^[m * p] x = x

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hChunkPrime hSound hWit
  rcases hChunkPrime with ⟨hChunk, hPrime⟩
  rcases hWit with
    ⟨k3, B, aa, adist, apar, word, x, m, p, hB, hn, hk3, hhalf, hpn, hx, hd0, hpchk, hchunks,
      hwm_ne, hwmp_eq⟩
  let n : ℕ := aa.size
  let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
  let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
  have hall : (List.range n).all (fun i =>
      let ai := aa.getD i 0
      decide (ai < n) &&
      decide (aa.getD ai 0 = i) &&
      decide ((fun y => aa.getD (fb y) 0)^[7] i = i) &&
      decide ((fun y => aa.getD (fb2 (aa.getD (fb y) 0)) 0)^[10] i = i) &&
      (decide (i = 0) ||
        (let pi := apar.getD i 0
         decide (pi < n) &&
         decide (adist.getD pi 0 < adist.getD i 0) &&
         (decide (aa.getD pi 0 = i) || decide (fb pi = i))))) = true :=
    hChunk n B _ hB hchunks
  obtain ⟨hfa_lt, hfa2, hfab7, hcomm10, hreach⟩ := hSound k3 aa adist apar hd0 hall
  exact ⟨n, k3, p, m, hn, hk3, hPrime p hpchk, hhalf, hpn, (fun y => aa.getD y 0),
    hfa_lt, hfa2, hfab7, hcomm10, hreach, word, x, hx, hwm_ne, hwmp_eq⟩

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
