import OMAStatements.S_oeis_a269659
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_oeis_a269659 PowerSeries
open scoped Classical BigOperators

private abbrev W (n : ℕ) := Fin 6 → Fin (n + 1)
private noncomputable def I (p : Prop) : ℤ := if p then 1 else 0

private lemma rc (n : ℕ) (i j : Fin 5) (a b : Fin 6)
    (hp : Function.Bijective ![i.castSucc, i.succ, j.castSucc, j.succ, a, b]) :
    Nat.card {w : W n // repeated w i j} = n * (n + 1) ^ 2 := by
  let q := Equiv.ofBijective _ hp
  let e : {w : W n // repeated w i j} ≃ Fin n × Fin (n + 1) × Fin (n + 1) := {
    toFun := fun w => (⟨(w.1 i.castSucc).val, by have := w.2.1; have := (w.1 i.succ).isLt; omega⟩,
      w.1 a, w.1 b)
    invFun := fun t => ⟨fun k => match q.symm k with
      | ⟨0, _⟩ | ⟨2, _⟩ => t.1.castSucc
      | ⟨1, _⟩ | ⟨3, _⟩ => t.1.succ
      | ⟨4, _⟩ => t.2.1
      | ⟨5, _⟩ => t.2.2, by
      have s0 : q.symm i.castSucc = 0 := q.symm_apply_apply 0
      have s1 : q.symm i.succ = 1 := q.symm_apply_apply 1
      have s2 : q.symm j.castSucc = 2 := q.symm_apply_apply 2
      have s3 : q.symm j.succ = 3 := q.symm_apply_apply 3
      simp [repeated, s0, s1, s2, s3]⟩
    left_inv := fun w => Subtype.ext <| funext fun k => by
      dsimp only
      have hk := q.apply_symm_apply k
      have ⟨h1, h2, h3⟩ := w.2
      generalize q.symm k = m at hk ⊢
      rw [← hk]
      fin_cases m <;> simp [q, Fin.ext_iff] at h1 h2 h3 ⊢ <;> omega
    right_inv := fun ⟨x, y, z⟩ => by
      have s0 : q.symm i.castSucc = 0 := q.symm_apply_apply 0
      have s4 : q.symm a = 4 := q.symm_apply_apply 4
      have s5 : q.symm b = 5 := q.symm_apply_apply 5
      simp [s0, s4, s5] }
  rw [Nat.card_congr e]; simp [pow_two]

private lemma a_poly (n : ℕ) :
    a n = (n : ℤ) ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 14 * n ^ 3 + 3 * n ^ 2 + 3 * n := by
  by_cases hn : n = 0
  · subst n; simp [a]
  have hind : ∀ w : W n, I (∀ i j : Fin 5, i < j → ¬ repeated w i j) = 1 -
      (I (repeated w 0 2) + I (repeated w 0 3) + I (repeated w 0 4) +
       I (repeated w 1 3) + I (repeated w 1 4) + I (repeated w 2 4)) +
      2 * I (repeated w 0 2 ∧ repeated w 0 4) + I (repeated w 0 3 ∧ repeated w 1 4) := fun w => by
    have hv : (∀ i j : Fin 5, i < j → ¬ repeated w i j) ↔
        ¬ (repeated w 0 2 ∨ repeated w 0 3 ∨ repeated w 0 4 ∨
           repeated w 1 3 ∨ repeated w 1 4 ∨ repeated w 2 4) := by
      constructor
      · rintro h (r | r | r | r | r | r) <;> exact h _ _ (by decide) r
      · intro h i j hij r
        by_cases hadj : j.val = i.val + 1
        · have : i.succ = j.castSucc := Fin.ext (by simp [hadj])
          rcases r with ⟨r1, r2, _⟩; rw [this, ← r2] at r1; omega
        · fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]
    simp only [I, hv]
    by_cases h02 : repeated w 0 2 <;> by_cases h03 : repeated w 0 3 <;>
      by_cases h04 : repeated w 0 4 <;> by_cases h13 : repeated w 1 3 <;>
      by_cases h14 : repeated w 1 4 <;> by_cases h24 : repeated w 2 4 <;>
      simp only [h02, h03, h04, h13, h14, h24, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        or_true, or_false, and_true, and_false]
    all_goals first | (norm_num; done) | (simp [repeated, Fin.ext_iff] at h02 h03 h04 h13 h14 h24; omega)
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (W n))) rfl fun w _ => hind w
  have hsi : ∀ p : W n → Prop, (∑ w, I (p w)) = (Nat.card {w // p w} : ℤ) := fun p => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact Finset.sum_boole p _
  have ct : Nat.card {w : W n // repeated w 0 2 ∧ repeated w 0 4} = n := by
    let e : {w : W n // repeated w 0 2 ∧ repeated w 0 4} ≃ Fin n := {
      toFun := fun w => ⟨(w.1 0).val, by
        have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1; have := (w.1 1).isLt; omega⟩
      invFun := fun x => ⟨fun k => if k.val % 2 = 0 then x.castSucc else x.succ,
        ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
      left_inv := fun w => Subtype.ext <| funext fun j => by
        have ⟨⟨h1, h2, h3⟩, _, h4, h5⟩ := w.2
        fin_cases j <;> simp [Fin.ext_iff] at h1 h2 h3 h4 h5 ⊢ <;> omega
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp
  have cd : Nat.card {w : W n // repeated w 0 3 ∧ repeated w 1 4} = n - 1 := by
    let e : {w : W n // repeated w 0 3 ∧ repeated w 1 4} ≃ Fin (n - 1) := {
      toFun := fun w => ⟨(w.1 0).val, by
        have h1 : (w.1 0).val + 1 = (w.1 1).val := w.2.1.1
        have h2 : (w.1 1).val + 1 = (w.1 2).val := w.2.2.1
        have := (w.1 2).isLt; omega⟩
      invFun := fun x => ⟨fun k => ⟨x.val + k.val % 3, by have := x.isLt; omega⟩,
        ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩
      left_inv := fun w => Subtype.ext <| funext fun j => by
        have ⟨⟨h1, h3, h4⟩, h2, _, h5⟩ := w.2
        fin_cases j <;> simp [Fin.ext_iff] at h1 h2 h3 h4 h5 ⊢ <;> omega
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]; simp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsi,
    rc n 0 2 4 5 (by decide), rc n 0 3 2 5 (by decide), rc n 0 4 2 3 (by decide),
    rc n 1 3 0 5 (by decide), rc n 1 4 0 3 (by decide), rc n 2 4 0 1 (by decide),
    ct, cd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_fun, Fintype.card_fin] at h
  rw [a, if_neg hn, h]
  push_cast [Int.ofNat_sub (show 1 ≤ n by omega)]
  ring

private lemma rec7 (n : ℕ) (hn : 7 ≤ n) :
    a n = 7 * a (n - 1) - 21 * a (n - 2) + 35 * a (n - 3) -
      35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7) := by
  have h : ∀ k ≤ 7, ((n - k : ℕ) : ℤ) = n - k := fun k hk => Int.natCast_sub (by omega)
  simp only [a_poly, h, Nat.reduceLeDiff, le_refl, Nat.cast_ofNat]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a269659.main := by
  refine ⟨?_, fun n hn => rec7 n (by omega)⟩
  rw [show ((1 - X) : PowerSeries ℤ) ^ 7 =
        1 - C 7 * X ^ 1 + C 21 * X ^ 2 - C 35 * X ^ 3 + C 35 * X ^ 4 -
          C 21 * X ^ 5 + C 7 * X ^ 6 - X ^ 7 by norm_num; ring,
      show (2 : PowerSeries ℤ) * X * (21 + 166 * X + 158 * X ^ 2 + 17 * X ^ 4 - 2 * X ^ 5) =
        C 42 * X ^ 1 + C 332 * X ^ 2 + C 316 * X ^ 3 + C 34 * X ^ 5 - C 4 * X ^ 6 by norm_num; ring]
  ext n
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub,
    coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  by_cases hn : n < 7
  · interval_cases n <;> norm_num [a_poly]
  · have h1 : ∀ k ≤ 7, k ≤ n := fun k hk => by omega
    have h2 : ∀ k ≤ 6, n ≠ k := fun k hk => by omega
    simp only [h1, h2, Nat.reduceLeDiff, le_refl, ↓reduceIte, mul_zero, add_zero, sub_zero]
    have := rec7 n (by omega); omega
