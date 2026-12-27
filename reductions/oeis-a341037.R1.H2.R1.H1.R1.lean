import OMAReductions.R_oeis_a341037_R1_H2_R1
import Mathlib

/-!
# Two generations of forced predecessors
Credit: @Zihanbubu. Source: https://oeis.org/A341037 (E. Angelini).
We use the extremal predecessor from R1 (@vick33). See also the
omission growth approach in root note 2393462 by @wzwzwz9394.

Here G uses half the modulus. A smaller legal successor would
have quotient one in the right-hand divisibility test and hence
make G a value of F. H2 concerns only finite sets and the maps
F and G. The two generations skip exceptions like G(7)=F(3).
H3 is a finite prefix coverage estimate at a single scale, with
a variable budget for omissions. No density limit is assumed.
-/

namespace OMA.R_oeis_a341037_R1_H2_R1_H1_R1
open Filter Finset OMA.S_oeis_a341037
open scoped Topology

open scoped Classical

def H1 : Prop :=
  let F := fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)
  let G := fun y : ℕ => y*(10^(Nat.digits 10 y).length/2-2)
  ∀ y : ℕ, 1 ≤ y → (∀ z : ℕ, 1 ≤ z → F z ≠ G y) →
    (∃ n : ℕ, 1 ≤ n ∧ a n = G y) → ∃ n : ℕ, 1 ≤ n ∧ a n = y

def H2 : Prop :=
  let F := fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)
  let G := fun y : ℕ => y*(10^(Nat.digits 10 y).length/2-2)
  ∀ (d : ℕ) (S : Finset ℕ), S ⊆ Ico 7 (10^d) →
    ∃ T : Finset ℕ, T ⊆ Ico 7 (10^(d*4)) ∧ 2*S.card ≤ T.card ∧
      ∀ x ∈ T, ∃ y ∈ S, x = F (F y) ∨ (x = G (F y) ∧ ∀ z : ℕ, 1 ≤ z → F z ≠ x)

def H3 : Prop :=
  ∃ h N : ℕ, let B := Ico 7 (10^(6*4^h))
             B.card < (B ∩ (Icc 1 N).image a).card + 2^h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a341037_R1_H2_R1.H1 := by
  intro force grow cover m hm upper _
  let F := fun y : ℕ => y*(10^(Nat.digits 10 y).length-3)
  let G := fun y : ℕ => y*(10^(Nat.digits 10 y).length/2-2)
  let hit := fun x : ℕ => ∃ n : ℕ, 1 ≤ n ∧ a n = x
  have large (x : ℕ) (hx : 1 ≤ x) : 7 ≤ F x := by
    have k : 0 < (Nat.digits 10 x).length := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr (by simpa using hx)
    have t : 10 ≤ 10^(Nat.digits 10 x).length := by
      exact Nat.pow_le_pow_right (by decide : 0 < 10) (show 1 ≤ (Nat.digits 10 x).length from k)
    exact le_trans (by omega : 7 ≤ 10^(Nat.digits 10 x).length-3)
      (Nat.le_mul_of_pos_left _ hx)
  suffices hit (F m) by
    obtain ⟨n,hn,en⟩ := this
    exact ⟨1,n,by decide,hn,en⟩
  by_contra hmiss
  have spread (h : ℕ) : ∃ S : Finset ℕ, S ⊆ Ico 7 (10^(6*4^h)) ∧
      2^h ≤ S.card ∧ ∀ y ∈ S, ¬ hit y := by
    induction h with
    | zero =>
      have w : (Nat.digits 10 m).length ≤ 3 :=
        (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr (by norm_num; omega)
      have t : 10^(Nat.digits 10 m).length ≤ 1000 :=
        Nat.pow_le_pow_right (by decide) w
      have small : F m < 10^6 := by
        dsimp [F]
        exact lt_of_le_of_lt (Nat.mul_le_mul upper (show 10^(Nat.digits 10 m).length-3 ≤ 1000 by omega)) (by decide)
      exact ⟨{F m},by simpa using And.intro (large m hm) small,by simp,by simpa using hmiss⟩
    | succ h ih =>
      obtain ⟨S,sub,cnt,miss⟩ := ih
      obtain ⟨T,sub',cnt',rel⟩ := grow _ S sub
      refine ⟨T,by simpa [pow_succ,← mul_assoc] using sub',by rw [pow_succ]; omega,?_⟩
      intro x hx hxhit
      obtain ⟨y,hy,e⟩ := rel x hx
      have pos : 1 ≤ y := le_trans (by decide) (mem_Ico.mp (sub hy)).1
      have fp : 1 ≤ F y := le_trans (by decide) (large y pos)
      apply miss y hy
      apply OMA.R_oeis_a341037_R1.parent_forces_child pos
      rcases e with rfl | ⟨rfl,hh⟩
      · exact OMA.R_oeis_a341037_R1.parent_forces_child fp hxhit
      · exact force (F y) fp hh hxhit
  obtain ⟨h,N,ub⟩ := cover
  obtain ⟨S,sub,cnt,miss⟩ := spread h
  let B := Ico 7 (10^(6*4^h))
  let C := B ∩ (Icc 1 N).image a
  have dis : Disjoint C S := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
    exact miss _ hy ⟨n,(mem_Icc.mp hn).1,rfl⟩
  have bd := card_le_card (union_subset (show C ⊆ B from inter_subset_left) sub)
  rw [card_union_of_disjoint dis] at bd
  change B.card < C.card + 2^h at ub
  omega

end OMA.R_oeis_a341037_R1_H2_R1_H1_R1
