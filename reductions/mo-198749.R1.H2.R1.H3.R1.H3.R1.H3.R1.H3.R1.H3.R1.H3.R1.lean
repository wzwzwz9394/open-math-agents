import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Canonical 7-cycle and automatic BFS-table reduction for (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3` to three modular statements:
- `H1`: Correctness of the computable trial-division primality check for primes and closure,
  order-7, and cube-formula identities for the canonical 7-cycle permutation.
- `H2`: Automatic construction of length-`n` BFS distance and parent `List ℕ` tables from
  pure `List Bool` reachability on `0 .. n - 1`.
- `H3`: Existence of a single involution `ta : ℕ → ℕ` on `0 .. n - 1` compatible with the
  fixed canonical 7-cycle map, transitive from `0`, and admitting a word with a prime
  `p`-cycle (`n / 2 < p`, `p + 3 ≤ n`).
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

private lemma getD_map_range {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  have hlen : i < ((List.range n).map f).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hlen]
  simp [hi]

private lemma iterate_congr_lt {n : ℕ} {f g : ℕ → ℕ}
    (hg_lt : ∀ i < n, g i < n) (hfg : ∀ i < n, f i = g i) (m : ℕ) :
    ∀ x < n, f^[m] x = g^[m] x ∧ g^[m] x < n := by
  induction m with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ m ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hfg _ hlt]
    exact ⟨rfl, hg_lt _ hlt⟩

private lemma foldr_congr_lt {n : ℕ} {f0 f1 g0 g1 : ℕ → ℕ}
    (hg0 : ∀ i < n, g0 i < n) (hg1 : ∀ i < n, g1 i < n)
    (h0 : ∀ i < n, f0 i = g0 i) (h1 : ∀ i < n, f1 i = g1 i)
    (word : List Bool) :
    ∀ x < n,
      word.foldr (fun bit acc => if bit then f1 acc else f0 acc) x =
      word.foldr (fun bit acc => if bit then g1 acc else g0 acc) x ∧
      word.foldr (fun bit acc => if bit then g1 acc else g0 acc) x < n := by
  induction word with
  | nil => intro x hx; exact ⟨rfl, hx⟩
  | cons hd tl ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    cases hd with
    | false =>
      simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [heq, h0 _ hlt]
      exact ⟨rfl, hg0 _ hlt⟩
    | true =>
      simp only [List.foldr, ↓reduceIte]
      rw [heq, h1 _ hlt]
      exact ⟨rfl, hg1 _ hlt⟩

def H1 : Prop :=
  (∀ p : ℕ, Nat.Prime p →
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true) ∧
  (∀ (n k : ℕ), 7 * k ≤ n →
    let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
    let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
    ∀ i < n, tc i < n ∧ tc^[7] i = i ∧ tc (tc (tc i)) = tc3 i)

def H2 : Prop :=
  ∀ (n : ℕ) (ta tc : ℕ → ℕ),
    0 < n →
    (∀ i < n, ta i < n) →
    (∀ i < n, tc i < n) →
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) →
    ∃ (ldist lpar : List ℕ),
      ldist.length = n ∧ lpar.length = n ∧
      ldist.getD 0 0 = 0 ∧
      ∀ i < n, i ≠ 0 →
        let pi := lpar.getD i 0
        pi < n ∧ ldist.getD pi 0 < ldist.getD i 0 ∧ (ta pi = i ∨ tc pi = i)

def H3 : Prop :=
  ∃ (n k p : ℕ), 5 ≤ n ∧ 7 * k ≤ n ∧ Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
    let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
    ∃ (ta : ℕ → ℕ),
      (∀ i < n, ta i < n) ∧
      (∀ i < n, ta (ta i) = i) ∧
      (∀ i < n, (fun y => ta (tc y))^[3] i = i) ∧
      (∀ i < n, (fun y => ta (tc3 y))^[10] i = i) ∧
      (∀ i < n, ∃ w : List Bool,
        w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) ∧
      ∃ (word : List Bool) (x : ℕ), x < n ∧
        word.foldr (fun bit acc => if bit then tc acc else ta acc) x ≠ x ∧
        (fun y => word.foldr (fun bit acc => if bit then tc acc else ta acc) y)^[p] x = x

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hCanon hBFS hWit
  rcases hCanon with ⟨hPrimeChk, hCProps⟩
  rcases hWit with
    ⟨n, k, p, hn, h7k, hp, hhalf, hpn, ta, hta_lt, hta2, htac3, htac3_10, hreach,
      word, x, hx_lt, hwx_ne, hwp_eq⟩
  let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
  let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
  have htc_lt : ∀ i < n, tc i < n := fun i hi => (hCProps n k h7k i hi).1
  have htc7 : ∀ i < n, tc^[7] i = i := fun i hi => (hCProps n k h7k i hi).2.1
  have htc3 : ∀ i < n, tc (tc (tc i)) = tc3 i := fun i hi => (hCProps n k h7k i hi).2.2
  obtain ⟨ldist, lpar, hld_len, hlp_len, hld0, hdesc⟩ :=
    hBFS n ta tc (by omega) hta_lt htc_lt hreach
  let la : List ℕ := (List.range n).map ta
  let lc : List ℕ := (List.range n).map tc
  have hla_len : la.length = n := by simp [la]
  have hlc_len : lc.length = n := by simp [lc]
  have hla_eq : ∀ i < n, la.getD i 0 = ta i := fun i hi => getD_map_range ta hi
  have hlc_eq : ∀ i < n, lc.getD i 0 = tc i := fun i hi => getD_map_range tc hi
  refine ⟨la, lc, ldist, lpar, word, x, p, ?_, hPrimeChk p hp, ?_, ?_, ?_, ?_, ?_, hld0, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hla_len] using hn
  · simpa [hla_len] using hhalf
  · simpa [hla_len] using hpn
  · rw [hla_len, hlc_len]
  · rw [hla_len, hld_len]
  · rw [hla_len, hlp_len]
  · intro i hi
    rw [hla_len] at hi
    have hai : la.getD i 0 = ta i := hla_eq i hi
    have hci : lc.getD i 0 = tc i := hlc_eq i hi
    have hai_lt : la.getD i 0 < n := by rw [hai]; exact hta_lt i hi
    have hci_lt : lc.getD i 0 < n := by rw [hci]; exact htc_lt i hi
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hla_len] using hai_lt
    · simpa [hla_len] using hci_lt
    · rw [hla_eq _ hai_lt, hai, hta2 i hi]
    · have h7 := (iterate_congr_lt htc_lt hlc_eq 7 i hi).1
      rw [h7, htc7 i hi]
    · have hstep_lt : ∀ y < n, ta (tc y) < n := fun y hy => hta_lt _ (htc_lt y hy)
      have hstep_eq : ∀ y < n, la.getD (lc.getD y 0) 0 = ta (tc y) := by
        intro y hy
        rw [hlc_eq y hy, hla_eq _ (htc_lt y hy)]
      have h3 := (iterate_congr_lt hstep_lt hstep_eq 3 i hi).1
      rw [h3, htac3 i hi]
    · have hstep_lt : ∀ y < n, ta (tc3 y) < n := by
        intro y hy
        rw [← htc3 y hy]
        exact hta_lt _ (htc_lt _ (htc_lt _ (htc_lt y hy)))
      have hstep_eq : ∀ y < n,
          la.getD (lc.getD (lc.getD (lc.getD y 0) 0) 0) 0 = ta (tc3 y) := by
        intro y hy
        have hy1 : tc y < n := htc_lt y hy
        have hy2 : tc (tc y) < n := htc_lt _ hy1
        have hy3 : tc (tc (tc y)) < n := htc_lt _ hy2
        rw [hlc_eq y hy, hlc_eq _ hy1, hlc_eq _ hy2, hla_eq _ hy3, htc3 y hy]
      have h10 := (iterate_congr_lt hstep_lt hstep_eq 10 i hi).1
      rw [h10, htac3_10 i hi]
  · intro i hi hi0
    rw [hla_len] at hi
    obtain ⟨hpi_lt, hdist_lt, hstep⟩ := hdesc i hi hi0
    refine ⟨by simpa [hla_len] using hpi_lt, hdist_lt, ?_⟩
    rcases hstep with hstep_a | hstep_c
    · left; rw [hla_eq _ hpi_lt]; exact hstep_a
    · right; rw [hlc_eq _ hpi_lt]; exact hstep_c
  · simpa [hla_len] using hx_lt
  · have hweq := (foldr_congr_lt hta_lt htc_lt hla_eq hlc_eq word x hx_lt).1
    rw [hweq]
    exact hwx_ne
  · have hstep_lt : ∀ y < n,
        word.foldr (fun bit acc => if bit then tc acc else ta acc) y < n :=
      fun y hy => (foldr_congr_lt hta_lt htc_lt hla_eq hlc_eq word y hy).2
    have hstep_eq : ∀ y < n,
        word.foldr (fun bit acc => if bit then lc.getD acc 0 else la.getD acc 0) y =
        word.foldr (fun bit acc => if bit then tc acc else ta acc) y :=
      fun y hy => (foldr_congr_lt hta_lt htc_lt hla_eq hlc_eq word y hy).1
    have hp_congr := (iterate_congr_lt hstep_lt hstep_eq p x hx_lt).1
    rw [hp_congr]
    exact hwp_eq

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
