import OMAReductions.R_oeis_a182457_R2
import Mathlib

/-!
# A two-sign test for the exceptional lines in A182457
Credit: @Zihanbubu. Source: https://oeis.org/A182457
The parent reduction is by @teamwong111.

An affine hit at i = j+2 is detected before computing the next term.
Once i is at least five, the test is exact: i is 1 modulo 3 and
3*a(j)*a(j+1) is plus or minus one modulo i. Count both signs together
without regard to the index class, then control just the imbalance
between classes. Neither of the two statistical estimates is proved here.
-/

namespace OMA.R_oeis_a182457_R2_H2_R1
open Filter Finset OMA.S_oeis_a182457
open scoped Topology

/-- Total hits of either sign, over all index classes. -/
def H1 : Prop :=
  let E := fun j : ℕ => j+2 ∣ 3 * (a j * a (j+1)) + 1 ∨ 3 * (a j * a (j+1)) ≡ 1 [MOD j+2]
  ∃ C : ℕ, ∀ k : ℕ, 5 * ((range (5^k)).filter E).card ≤ 9*k + C

/-- A one-sided discrepancy test between residue classes of the input
index. No prescribed growth rate of the number of observations. -/
def H2 : Prop :=
  let E := fun j : ℕ => j+2 ∣ 3 * (a j * a (j+1)) + 1 ∨ 3 * (a j * a (j+1)) ≡ 1 [MOD j+2]
  ∃ C : ℕ, ∀ N : ℕ,
    4 * ((range N).filter (fun j => E j ∧ j%3 = 2)).card ≤
      5 * ((range N).filter (fun j => E j ∧ j%3 = 0)).card + C

lemma residue (p m : ℕ) (hm : 5 ≤ m) (hm3 : m%3 = 1) :
    (3*((p+1)%m) = m+2 ∨ 3*((p+1)%m) = 2*(m+2)) ↔
    (m ∣ 3*p+1 ∨ 3*p ≡ 1 [MOD m]) := by
  let r := (p+1)%m
  have h : 3*r ≡ 3*(p+1) [MOD m] := (Nat.mod_modEq _ _).mul_left 3
  have step (c : ℕ) (hc : c < m) (he : 3*r ≡ c [MOD m]) :
      3*r = c ∨ 3*r = m+c ∨ 3*r = 2*m+c := by
    have a : 3*r%m = c := by rw [show 3*r%m = c%m from he, Nat.mod_eq_of_lt hc]
    have b := Nat.div_add_mod (3*r) m
    have e : r < m := Nat.mod_lt _ (by omega)
    have q : 3*r/m < 3 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
    have small : ∀ x : ℕ, x < 3 → x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases small _ q with g|g|g <;>
      rw [g, a] at b <;> omega
  change (3*r = m+2 ∨ 3*r = 2*(m+2)) ↔ _
  constructor
  · rintro (e|e)
    · left
      apply Nat.modEq_zero_iff_dvd.mp
      apply Nat.ModEq.add_right_cancel' 2
      rw [show 3*p+1+2 = 3*(p+1) by omega]
      apply h.symm.trans
      rw [e, Nat.add_comm m]
      simp [Nat.ModEq]
    · right
      apply Nat.ModEq.add_right_cancel' 3
      rw [show 3*p+3 = 3*(p+1) by omega]
      apply h.symm.trans
      rw [e, show 2*(m+2) = 4 + m + m by omega]
      simp [Nat.ModEq]
  · rintro (d|d)
    · have a := (Nat.modEq_zero_iff_dvd.mpr d).add_right 2
      rw [show 3*p+1+2 = 3*(p+1) by omega] at a
      have := step 2 (by omega) (h.trans a)
      omega
    · have a := d.add_right 3
      rw [show 3*p+3 = 3*(p+1) by omega] at a
      have := step 4 (by omega) (h.trans a)
      omega

lemma lines (j : ℕ) (hj : 3 ≤ j) :
    (3*a (j+2) = j+2+2 ∨ 3*a (j+2) = 2*(j+2+2)) ↔
    (j+2 ∣ 3 * (a j * a (j+1)) + 1 ∨ 3 * (a j * a (j+1)) ≡ 1 [MOD j+2]) ∧ j%3 = 2 := by
  by_cases t : j%3 = 2
  · rw [and_iff_left t, a]
    exact residue _ _ (by omega) (by omega)
  · omega

theorem main : H1 → H2 → OMA.R_oeis_a182457_R2.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨B+C+5, fun k => ?_⟩
  let N := 5^k
  let E := fun j : ℕ => j+2 ∣ 3 * (a j * a (j+1)) + 1 ∨ 3 * (a j * a (j+1)) ≡ 1 [MOD j+2]
  let S := (range N).filter E
  let A := (range N).filter fun j => E j ∧ j%3 = 2
  let D := (range N).filter fun j => E j ∧ j%3 = 0
  let T := (range N).filter fun i => 3*a i = i+2 ∨ 3*a i = 2*(i+2)
  have ha : A.card + D.card ≤ S.card := by
    have dis : Disjoint A D := by
      apply disjoint_left.mpr
      intro i hi hj
      have x := (mem_filter.mp hi).2.2
      have y := (mem_filter.mp hj).2.2
      omega
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro i hi
    rcases mem_union.mp hi with a|d
    · obtain ⟨ht,he,_⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨ht,he⟩
    · obtain ⟨ht,he,_⟩ := mem_filter.mp d
      exact mem_filter.mpr ⟨ht,he⟩
  have sub : T ⊆ range 5 ∪ A.image (fun j => j+2) := by
    intro i hi
    obtain ⟨inN,he⟩ := mem_filter.mp hi
    have l := mem_range.mp inN
    apply mem_union.mpr
    by_cases h : i < 5
    · exact .inl (mem_range.mpr h)
    · right
      obtain ⟨j,rfl⟩ : ∃ j, i = j + 2 := ⟨i-2, by omega⟩
      exact mem_image.mpr ⟨j,mem_filter.mpr
        ⟨mem_range.mpr (by omega),(lines j (by omega)).mp he⟩,rfl⟩
  have card : T.card ≤ 5 + A.card := by
    apply (card_le_card sub).trans
    apply (card_union_le _ _).trans
    rw [card_range]
    exact Nat.add_le_add_left card_image_le _
  have u : 5 * S.card ≤ 9*k + B := hB k
  have v : 4 * A.card ≤ 5 * D.card + C := hC N
  change T.card ≤ k + (B+C+5)
  omega

end OMA.R_oeis_a182457_R2_H2_R1
