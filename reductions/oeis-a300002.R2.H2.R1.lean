import OMAReductions.R_oeis_a300002_R2
import Mathlib

/-!
# Counting distinct blocked positions in a moving window
Credit: @Zihanbubu. Source: https://oeis.org/A300002.

Fix the first M nodes. A single polynomial on a nontrivial subset
of them can attain an omitted y at most M times, by the root bound.
The whole old family therefore has capacity at most M times 2^M.
It suffices to control two sets of positions in an exponential
window: fresh lines and fresh higher degree interpolants.
A position with many witnesses is counted only once in each set.
-/

namespace OMA.R_oeis_a300002_R2_H2_R1
open Filter Finset OMA.S_oeis_a300002
open scoped Topology

def H1 : Prop := by
  classical
  exact ∀ (a : ℕ → ℕ) (y M : ℕ), (∀ i, a i ≠ y) → ∀ T : Finset ℕ,
    (T.filter fun (n : ℕ) => ∃ S : Finset ℕ, S ⊆ range M ∧ 2 ≤ S.card ∧
      (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)).card ≤ M*2^M

def H2 : Prop := by
  classical
  exact ∀ a : ℕ → ℕ, IsLexEarliest a → Function.Injective a → (∀ n, a n ≤ 2^n) →
    ∀ y : ℕ, 10 ≤ y → (∀ t, 1 ≤ t → t < y → ∃ i, a i = t) →
    (∀ i, a i ≠ y) → ∀ᶠ M : ℕ in atTop,
    let B := (M+1)*2^M
    let T := Ico M (M+4*B)
    (T.filter fun (n : ℕ) => ∃ S : Finset ℕ, S ⊆ range n ∧ ¬ S ⊆ range M ∧
      S.card = 2 ∧ (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)).card ≤ B

def H3 : Prop := by
  classical
  exact ∀ a : ℕ → ℕ, IsLexEarliest a → Function.Injective a → (∀ n, a n ≤ 2^n) →
    ∀ y : ℕ, 10 ≤ y → (∀ t, 1 ≤ t → t < y → ∃ i, a i = t) →
    (∀ i, a i ≠ y) → ∀ᶠ M : ℕ in atTop,
    let B := (M+1)*2^M
    let T := Ico M (M+4*B)
    (T.filter fun (n : ℕ) => ∃ S : Finset ℕ, S ⊆ range n ∧ ¬ S ⊆ range M ∧
      3 ≤ S.card ∧ (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a300002_R2.H2 := by
  classical
  intro old lines high a ha inj growth y N hy prev miss _
  obtain ⟨M,hl,hh,hM⟩ :=
    ((lines a ha inj growth y hy prev miss).and
      ((high a ha inj growth y hy prev miss).and (eventually_ge_atTop N))).exists
  let B := (M+1)*2^M
  let T := Ico M (M+4*B)
  let hit := fun (n : ℕ) (S : Finset ℕ) => (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)
  let O := T.filter fun (n : ℕ) => ∃ S : Finset ℕ, S ⊆ range M ∧ 2 ≤ S.card ∧ hit n S
  let L := T.filter fun (n : ℕ) => ∃ S : Finset ℕ, S ⊆ range n ∧ ¬ S ⊆ range M ∧
    S.card = 2 ∧ hit n S
  let H := T.filter fun (n : ℕ) => ∃ S : Finset ℕ, S ⊆ range n ∧ ¬ S ⊆ range M ∧
    3 ≤ S.card ∧ hit n S
  have ho : O.card ≤ M * 2^M := old a y M miss T
  change L.card ≤ B at hl
  change H.card ≤ B at hh
  have small : (O ∪ (L ∪ H)).card < T.card := by
    have s := card_union_le O (L ∪ H)
    have t := card_union_le L H
    have sz : T.card = 4*B := by simp [T]
    have e : B = M*2^M + 2^M := by unfold B; ring
    have : 0 < 2^M := by positivity
    omega
  obtain ⟨n,hn,out⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨n,hM.trans (mem_Ico.mp hn).1,?_⟩
  intro S sub size h
  apply out
  by_cases early : S ⊆ range M
  · exact mem_union_left _ (mem_filter.mpr ⟨hn,S,early,size,h⟩ : n ∈ O)
  apply mem_union_right
  by_cases line : S.card = 2
  · exact mem_union_left _ (mem_filter.mpr ⟨hn,S,sub,early,line,h⟩ : n ∈ L)
  exact mem_union_right _ (mem_filter.mpr ⟨hn,S,sub,early,by omega,h⟩ : n ∈ H)

end OMA.R_oeis_a300002_R2_H2_R1
