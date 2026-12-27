import OMAReductions.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R2
import Mathlib

/-! On an interval of size M in a cyclic group of order greater than 2M,
every supported cube lifts to an integer cube and conversely. The origin
and its adjacent vertices give an injective parametrization of all terms
that can contribute. The proof works also in dimension zero. -/

namespace IntervalCubes
open Finset

private def site {M P : ℕ} (bound : 2*M < P+1) (i : Fin M) : Fin (P+1) :=
  ⟨i.val+1,by omega⟩

private theorem site_inj {M P : ℕ} (bound : 2*M < P+1) :
    Function.Injective (site bound) := by
  intro i j eq
  have h := congrArg Fin.val eq
  simp only [site,Nat.add_right_cancel_iff] at h
  exact Fin.ext h

private theorem preimage {M P : ℕ} (bound : 2*M < P+1) (x : Fin (P+1))
    (inside : 1 ≤ x.val ∧ x.val ≤ M) : ∃ i, site bound i = x :=
  ⟨⟨x.val-1,by omega⟩,Fin.ext (by simp only [site]; omega)⟩

/-- If either coordinate system has the whole cube inside the interval,
then every vertex lifts without a multiple of the modulus. -/
private theorem agree {M P s : ℕ} (bound : 2*M < P+1) (x : Fin M) (y : Fin s → Fin M) :
    let C := fun J : Finset (Fin s) => site bound x + ∑ j ∈ J, (site bound (y j)-site bound x)
    let Z := fun J : Finset (Fin s) => (x.val:ℤ)+1+∑ j ∈ J, ((y j).val-(x.val:ℤ))
    (∀ J, ((C J).val ≤ M ∧ 1 ≤ (C J).val) ∨ (1 ≤ Z J ∧ Z J ≤ M)) →
      ∀ J, ((C J).val:ℤ) = Z J := by
  intro C Z support J
  induction J using Finset.induction_on with
  | empty => simp [C,Z,site]
  | @insert j J fresh ih =>
    have prev : (C J).val ≤ M := by have := support J; omega
    have rel : C (insert j J) + site bound x = C J + site bound (y j) := by
      unfold C
      rw [sum_insert fresh]
      abel
    have zstep : Z (insert j J) = Z J + ((y j).val-(x.val:ℤ)) := by
      unfold Z
      rw [sum_insert fresh]
      ring
    have cv := congrArg Fin.val rel
    rw [Fin.val_add (C (insert j J)) (site bound x),
      Fin.val_add_eq_of_add_lt (a := C J) (b := site bound (y j)) (by change (C J).val + ((y j).val+1) < P+1; omega)] at cv
    change ((C (insert j J)).val + (x.val+1)) % (P+1) = (C J).val + ((y j).val+1) at cv
    have now := support (insert j J)
    by_cases small : (C (insert j J)).val + (x.val+1) < P+1
    · rw [Nat.mod_eq_of_lt small] at cv
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at cv
      omega

private theorem cubeProduct {M P s : ℕ} (bound : 2*M < P+1) (f : ℕ → ℝ)
    (x : Fin M) (y : Fin s → Fin M) :
    let F : Fin (P+1) → ℝ := fun i => if 1 ≤ i.val ∧ i.val ≤ M then f i.val else 0
    let G : ℤ → ℝ := fun z => if 1 ≤ z ∧ z ≤ M then f z.toNat else 0
    (∏ J : Finset (Fin s), F (site bound x + ∑ j ∈ J, (site bound (y j)-site bound x))) =
      ∏ J : Finset (Fin s), G ((x.val:ℤ)+1+∑ j ∈ J, ((y j).val-(x.val:ℤ))) := by
  intro F G
  let C := fun J : Finset (Fin s) => site bound x + ∑ j ∈ J, (site bound (y j)-site bound x)
  let Z := fun J : Finset (Fin s) => (x.val:ℤ)+1+∑ j ∈ J, ((y j).val-(x.val:ℤ))
  change (∏ J, F (C J)) = ∏ J, G (Z J)
  by_cases support : ∀ J, ((C J).val ≤ M ∧ 1 ≤ (C J).val) ∨ (1 ≤ Z J ∧ Z J ≤ M)
  · apply prod_congr rfl
    intro J _
    have eq : ((C J).val:ℤ) = Z J := agree bound x y support J
    rw [← eq]
    simp [F,G]
  · obtain ⟨J,bad⟩ := not_forall.mp support
    have left : F (C J) = 0 := if_neg (by omega)
    have right : G (Z J) = 0 := if_neg (by omega)
    exact (prod_eq_zero (mem_univ J) left).trans (prod_eq_zero (mem_univ J) right).symm

theorem identity : OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R2.H1 := by
  classical
  intro s M P bound f
  dsimp only
  symm
  refine Fintype.sum_of_injective (site bound) (site_inj bound) _ _ ?_ ?_
  · intro x outside
    apply sum_eq_zero
    intro h _
    apply prod_eq_zero (mem_univ (∅ : Finset (Fin s)))
    simp only [sum_empty,add_zero]
    exact if_neg (fun inside => outside (preimage bound x inside))
  · intro x
    let step := fun (y : Fin s → Fin M) (j : Fin s) => site bound (y j) - site bound x
    have inj : Function.Injective step := by
      intro y z eq
      funext j
      exact site_inj bound (sub_left_inj.mp (congrFun eq j))
    refine Fintype.sum_of_injective step inj _ _ ?_ ?_
    · intro h outside
      have missing : ∃ j, ¬ (1 ≤ (site bound x + h j).val ∧ (site bound x + h j).val ≤ M) := by
        by_contra! inside
        have all (j : Fin s) := preimage bound (site bound x+h j) (by have := inside j; omega)
        choose y hy using all
        apply outside
        refine ⟨y,?_⟩
        funext j
        simp [step,hy]
      obtain ⟨j,hj⟩ := missing
      apply prod_eq_zero (mem_univ ({j} : Finset (Fin s)))
      rw [sum_singleton]
      exact if_neg hj
    · intro y
      exact (cubeProduct bound f x y).symm

end IntervalCubes

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_upper_R2_H2_R1_H2_R2.H1 :=
  IntervalCubes.identity
