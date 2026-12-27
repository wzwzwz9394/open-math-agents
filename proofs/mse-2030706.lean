import OMAStatements.S_mse_2030706
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- Credit: @Sai-yr, original disproof using sparse omitted powers of two.
-- Credit: @danielchin and @Cameron-Lyons, earlier shortened proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93123675b417c70cc65d16a46fc3b68080e88cf5/proofs/mse-2030706.lean
-- Credit: @micmor624, shorter proof with a direct triangular-number gap.
-- We omit h(k+1) = 2 h(k)^4, starting from h(0) = 2. If a block summed
-- to that missing value, its upper endpoint would lie below h(k+1).
-- Above h(k) we have an ordinary interval. Starting earlier forces the
-- block to contain the entire tail above h(k). Even that tail is too large.
open Finset OMA.S_mse_2030706

private def e : ℕ → ℕ
  | 0 => 1
  | k+1 => e k * 4 + 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2030706.main) := by
  intro H
  let h k := 2 ^ e k
  have r k : h (k+1) = 2 * h k ^ 4 := by simp [h,e,pow_add,pow_mul,mul_comm]
  have m : StrictMono h := strictMono_nat_of_lt_succ fun k =>
    Nat.pow_lt_pow_right (by decide) (by rw [e]; omega)
  let A := {x : ℕ | 0 < x ∧ ∀ i, x ≠ h (i + 1)}
  have odd n : 2*n+1 ∈ A := ⟨by omega, fun i => by rw [r]; omega⟩
  obtain ⟨N,w⟩ := H A (fun _ t => t.1) (fun n => ⟨_, odd n, by omega⟩)
    (fun d t => Nat.dvd_one.mp (t 1 (odd 0))) fun l hl u hu lu => by
      let s := block A l u
      have mem x : x ∈ s ↔ (l ≤ x ∧ x ≤ u) ∧ x ∈ A := by simp [s,block]
      have z : u ≤ ∑ i ∈ s, i :=
        single_le_sum (f := id) (by simp) ((mem u).2 ⟨⟨lu,le_rfl⟩,hu⟩)
      refine ⟨hu.1.trans_le z, fun k (g : ∑ i ∈ s, i = h (k+1)) => ?_⟩
      have eu := lt_of_le_of_ne (z.trans_eq g) (hu.2 k)
      have sub t (a : l ≤ t) (d : h k < t) : Ico t (u+1) ⊆ s := by
        intro i hi
        obtain ⟨r,q⟩ := mem_Ico.mp hi
        refine (mem i).2 ⟨⟨a.trans r,by omega⟩, hl.1.trans_le (a.trans r), fun j _ => ?_⟩
        subst i
        have := m.lt_iff_lt.mp (d.trans_le r)
        have := m.lt_iff_lt.mp (show h (j+1) < h (k+1) by omega)
        omega
      have T n : (∑ i ∈ range (n+1), i)*2 = (n+1)*n := sum_range_id_mul_two _
      by_cases a : h k < l
      · have eq : Ico l (u+1) = s :=
          Subset.antisymm (sub l le_rfl a) (fun x t => mem_Ico.mpr (by have := (mem x).mp t; omega))
        have f := sum_range_add_sum_Ico (fun i => i) (show l ≤ u+1 by omega)
        rw [eq,g] at f
        rcases lu.eq_or_lt with rfl | lt
        · rw [← eq] at g
          exact hl.2 k (by simpa using g)
        let j := e (k+1)
        -- A full interval gives two factors of opposite parity, both > 1.
        have E : (u-l+1)*(u+l) = 2^(j+1) := by
          rw [pow_succ]; change _ = h (k+1) * 2
          nlinarith [T u,sum_range_id_mul_two l,Nat.sub_add_cancel lu,Nat.sub_add_cancel hl.1]
        have even {i} (d : i ∣ 2^(j+1)) (g : 1 < i) : 2 ∣ i := by
          obtain ⟨x,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
          cases x
          · simp at g
          · simp [pow_succ']
        have := even (E ▸ dvd_mul_right _ _) (by omega)
        have := even (E ▸ dvd_mul_left _ _) (by omega)
        omega
      · have f : h (k+1) ≤ ∑ i ∈ range (u+1), i := g ▸
          sum_le_sum_of_subset (fun x t => mem_range.mpr (by have := (mem x).mp t; omega))
        rw [r] at f
        have B : 2 ≤ h k := m.monotone (Nat.zero_le _)
        -- The triangular sum through u must reach 2 h(k)^4.
        have U : 2*h k^2 ≤ u := by
          by_contra! c
          nlinarith [T u,Nat.mul_le_mul (show u+1 ≤ _ from c) c.le]
        -- At u = 2 h(k)^2 the overshoot already exceeds the sum through h(k).
        have d := sum_le_sum_of_subset (f := id) (sub (h k+1) (by omega) (by omega))
        have D := sum_range_add_sum_Ico (fun i => i) (show h k+1 ≤ u+1 by nlinarith)
        simp only [id_eq,g,r] at d
        nlinarith [T (h k),T u,Nat.mul_le_mul (Nat.succ_le_succ U) U]
  exact (w _ (m.id_le (N+1))).2 N rfl
