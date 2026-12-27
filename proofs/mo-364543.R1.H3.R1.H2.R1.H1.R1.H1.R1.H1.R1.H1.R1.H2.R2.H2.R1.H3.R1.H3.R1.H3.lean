import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1

-- Step mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1.H3: hypothesis H3 of reduction mo-364543.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H2.R1.H3.R1.H3.R1
-- Credit: @amp2600
-- H3 := ∀ (γ : List E) (hg : 7 ≤ γ.length) (m : E → E → ℕ) (B : Finset E),     B ⊆ γ.toFinset → (∀ x y, m x y = m y x) → (∀ x, m x x = 0) →     (∀ y ∈ γ.toFinset, vertexDegree γ.toFinset m y % 2 = 0) →     ((γ[0]'(by omega) ∈ B ∧ γ[γ.length - 1]'(by omega) ∉ B) ∨       (γ[0]'(by omega) ∉ B ∧ γ[γ.length - 1]'(by omega) ∈ B)) →     (∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, stress γ m x y) ≠ 0

namespace RopeCut
open scoped BigOperators
variable {α : Type} [DecidableEq α]

private def count (l : List α) (x y : α) : ℕ :=
  ((l.zip l.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum

private def bit (B : Finset α) (x : α) : ZMod 2 := if x ∈ B then 1 else 0

private lemma twice (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private lemma internal (m : α → α → ℕ) (sym : ∀ x y, m x y = m y x)
    (zero : ∀ x, m x x = 0) (B : Finset α) :
    ∑ y ∈ B, ∑ x ∈ B, (m x y : ZMod 2) = 0 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert b B hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, zero]
    simp only [Finset.sum_insert hb, Finset.sum_add_distrib, ih, Nat.cast_zero, zero_add, add_zero]
    rw [show (∑ x ∈ B, (m x b : ZMod 2)) = ∑ x ∈ B, (m b x : ZMod 2)
      from Finset.sum_congr rfl fun x _ => by rw [sym x b], twice]

private lemma single (S B : Finset α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) :
    (∑ y ∈ B, ∑ x ∈ S \ B,
      if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then (1 : ZMod 2) else 0) =
        bit B a + bit B b := by
  have term (x y : α) (hx : x ∈ S \ B) (hy : y ∈ B) :
      (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then (1 : ZMod 2) else 0) =
      (if a = x then if b = y then (1 : ZMod 2) else 0 else 0) +
      (if b = x then if a = y then (1 : ZMod 2) else 0 else 0) := by
    have ne : x ≠ y := fun h => (Finset.mem_sdiff.mp hx).2 (h.symm ▸ hy)
    split_ifs <;> simp_all
  refine (Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun x hx =>
    term x y hx hy).trans ?_
  by_cases h : a ∈ B <;> by_cases j : b ∈ B <;>
    simp [Finset.sum_add_distrib, Finset.sum_ite_eq, bit, h, j, ha, hb, twice]

private lemma along (S B : Finset α) (a : α) (l : List α)
    (hin : ∀ x ∈ a :: l, x ∈ S) :
    (∑ y ∈ B, ∑ x ∈ S \ B, (count (a :: l) x y : ZMod 2)) =
      bit B a + bit B ((a :: l).getLast (by simp)) := by
  induction l generalizing a with
  | nil => simp [count, twice]
  | cons b l ih =>
    have hin' : ∀ x ∈ b :: l, x ∈ S := fun x hx => hin x (by simp [hx])
    have key (x y : α) : count (a :: b :: l) x y =
        (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0) + count (b :: l) x y := by
      simp [count]
    simp only [key, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_add_distrib]
    rw [single S B a b (hin a (by simp)) (hin' b (by simp)), ih b hin']
    change (_ + bit B b) + (bit B b + _) = _ + bit B ((b :: l).getLast (by simp))
    rw [add_assoc, ← add_assoc (bit B b), twice, zero_add]


private lemma obstruction (γ : List α) (hg : 0 < γ.length)
    (m : α → α → ℕ) (B : Finset α) (sub : B ⊆ γ.toFinset)
    (sym : ∀ x y, m x y = m y x) (zero : ∀ x, m x x = 0)
    (even : ∀ y ∈ γ.toFinset, (∑ u ∈ γ.toFinset.erase y, m u y) % 2 = 0)
    (sep : (γ[0] ∈ B ∧ γ[γ.length - 1] ∉ B) ∨ (γ[0] ∉ B ∧ γ[γ.length - 1] ∈ B)) :
    (∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, ((m x y : ℝ) - (count γ x y : ℝ))) ≠ 0 := by
  have allzero (y : α) (hy : y ∈ B) : (∑ x ∈ γ.toFinset, (m x y : ZMod 2)) = 0 := by
    rw [← Nat.cast_sum, ← Finset.sum_erase_add _ _ (sub hy), zero, add_zero]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (even y (sub hy)))
  have cut : (∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, (m x y : ZMod 2)) = 0 := by
    conv_lhs => rw [← add_zero (∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, (m x y : ZMod 2)),
        ← internal m sym zero B, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun y hy => (Finset.sum_sdiff sub).trans (allzero y hy)
  have path : (∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, (count γ x y : ZMod 2)) =
      bit B γ[0] + bit B γ[γ.length - 1] := by
    cases γ with
    | nil => simp at hg
    | cons a l =>
      have h := along (a :: l).toFinset B a l (by simp)
      rw [List.getLast_eq_getElem] at h
      exact h
  intro h
  simp only [Finset.sum_sub_distrib, sub_eq_zero] at h
  have he : (∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, m x y) =
      ∑ y ∈ B, ∑ x ∈ γ.toFinset \ B, count γ x y := by exact_mod_cast h
  have hz := congrArg (fun n : ℕ => (n : ZMod 2)) he
  simp only [Nat.cast_sum, cut, path] at hz
  rcases sep with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [bit, a, b] at hz

end RopeCut

theorem OMA.solution : OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1_H3_R1.H3 := by
  intro γ hg m B sub sym zero even sep
  exact RopeCut.obstruction γ (by omega) m B sub sym zero even sep
