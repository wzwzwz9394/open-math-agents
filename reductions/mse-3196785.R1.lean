import OMAStatements.S_mse_3196785

-- Credit: @micmor624

/-!
Work only with powers of three. At scale j put J = 3^j. The window selects
exponents n for which the decimal length L of 3^n satisfies
  |9L - 2J²| ≤ 2J.
Thus the midpoint digit sum 9L/2 lies within J of the target J².

H1 counts occurrences of divisibility by 3J across dyadic blocks of scales.
H2 bounds the total normalized squared displacement on the coarser grid J.
It applies to arbitrary finite samples, equivalently to the whole grid in
the block, since the cost is nonnegative. Neither estimate asks for an
individual digit sum to equal a prescribed value.

A fine-grid occurrence away from the desired value has cost at least nine.
The two estimates therefore force at least N/6 distinct exact occurrences
in each qualifying block of length N. Both estimates remain open.
-/

namespace OMA.R_mse_3196785_R1

open Finset

/-- An average of at least five halves fine-grid occurrences per scale
in arbitrarily late blocks. -/
def H1 : Prop :=
  let D := fun n : ℕ => Nat.digits 10 (3 ^ n)
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∃ T : Finset (ℕ × ℕ), 5 * N ≤ 2 * T.card ∧
    ∀ x ∈ T, N ≤ x.1 ∧ x.1 < 2 * N ∧ 2 * x.1 < x.2 ∧
      Nat.dist (9 * (D x.2).length) (2 * (3 ^ x.1) ^ 2) ≤ 2 * 3 ^ x.1 ∧
      3 * 3 ^ x.1 ∣ (D x.2).sum

/-- An eventual upper bound of 21 per scale for the summed second moment
on the grid with one less power of three. -/
def H2 : Prop :=
  let D := fun n : ℕ => Nat.digits 10 (3 ^ n)
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ∀ T : Finset (ℕ × ℕ),
    (∀ x ∈ T, N ≤ x.1 ∧ x.1 < 2 * N ∧ 2 * x.1 < x.2 ∧
      Nat.dist (9 * (D x.2).length) (2 * (3 ^ x.1) ^ 2) ≤ 2 * 3 ^ x.1 ∧
      3 ^ x.1 ∣ (D x.2).sum) →
    (∑ x ∈ T, (Nat.dist (D x.2).sum ((3 ^ x.1) ^ 2) / 3 ^ x.1) ^ 2) ≤ 21 * N

/-- A pointwise bound for every pair of scales J, q with q dividing J.
The floor division loses nothing on the grid. -/
theorem charge {s J q : ℕ} (hJ : 0 < J) (hq : q ∣ J) (hs : q * J ∣ s) :
    q ^ 2 ≤ (Nat.dist s (J ^ 2) / J) ^ 2 + q ^ 2 * (if s = J ^ 2 then 1 else 0) := by
  by_cases he : s = J ^ 2
  · simp only [if_pos he, mul_one]
    exact Nat.le_add_left _ _
  rw [if_neg he, mul_zero, add_zero]
  have ht : q * J ∣ J ^ 2 := by
    rw [pow_two]
    exact Nat.mul_dvd_mul hq dvd_rfl
  have hdist : q * J ∣ Nat.dist s (J ^ 2) := by
    unfold Nat.dist
    exact dvd_add (Nat.dvd_sub hs ht) (Nat.dvd_sub ht hs)
  have hpos : 0 < Nat.dist s (J ^ 2) := by unfold Nat.dist; omega
  have hd : q ≤ Nat.dist s (J ^ 2) / J :=
    (Nat.le_div_iff_mul_le hJ).mpr (Nat.le_of_dvd hpos hdist)
  simpa only [pow_two] using Nat.mul_self_le_mul_self hd

/-- A lower bound on the number of exact hits from the two aggregate
statistics. This holds for arbitrary observations and varying scales. -/
theorem transfer {α : Type} (T : Finset α) (s J : α → ℕ) (q : ℕ)
    (h : ∀ x ∈ T, 0 < J x ∧ q ∣ J x ∧ q * J x ∣ s x) :
    q ^ 2 * T.card ≤ (∑ x ∈ T, (Nat.dist (s x) ((J x) ^ 2) / J x) ^ 2) +
      q ^ 2 * (T.filter fun x => s x = (J x) ^ 2).card := by
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hc : q ^ 2 * T.card = ∑ _ ∈ T, q ^ 2 := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  rw [hc]
  apply Finset.sum_le_sum
  intro x hx
  exact charge (h x hx).1 (h x hx).2.1 (h x hx).2.2

theorem many_hits (h₁ : H1) (h₂ : H2) (A : ℕ) :
    ∃ N : ℕ, A < N ∧ ∃ U : Finset (ℕ × ℕ), N ≤ 6 * U.card ∧
      ∀ x ∈ U, N ≤ x.1 ∧ x.1 < 2 * N ∧ 2 * x.1 < x.2 ∧
        (Nat.digits 10 (3 ^ x.2)).sum = 3 ^ (2 * x.1) := by
  unfold H1 at h₁
  unfold H2 at h₂
  obtain ⟨B, hB⟩ := h₂
  obtain ⟨N, hN, T, hT, h⟩ := h₁ (A + B + 1)
  let s := fun x : ℕ × ℕ => (Nat.digits 10 (3 ^ x.2)).sum
  let J := fun x : ℕ × ℕ => 3 ^ x.1
  have small := hB N (by omega) T (by
    intro x hx
    obtain ⟨a,b,c,d,e⟩ := h x hx
    exact ⟨a,b,c,d,dvd_trans (dvd_mul_left _ 3) e⟩)
  have large := transfer T s J 3 (by
    intro x hx
    obtain ⟨a,b,c,d,e⟩ := h x hx
    have hp : 0 < x.1 := by omega
    refine ⟨by unfold J; positivity, ?_, e⟩
    exact dvd_pow_self _ hp.ne')
  let U := T.filter fun x => s x = (J x) ^ 2
  have hu : 3 ^ 2 * T.card ≤ 21 * N + 3 ^ 2 * U.card :=
    le_trans large (Nat.add_le_add_right small _)
  refine ⟨N, by omega, U, by omega, ?_⟩
  intro x hx
  obtain ⟨ht, he⟩ := Finset.mem_filter.mp hx
  obtain ⟨a,b,c,-⟩ := h x ht
  refine ⟨a,b,c,?_⟩
  rw [mul_comm 2, pow_mul]
  exact he

theorem main : H1 → H2 → type_of% @OMA.S_mse_3196785.main := by
  intro h₁ h₂ hfin
  let V := hfin.toFinset
  obtain ⟨N,hN,U,hU,h⟩ := many_hits h₁ h₂ (∑ t ∈ V, t.2.2)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  obtain ⟨a,-,c,d⟩ := h x hx
  have hm : (3, x.2, 2 * x.1) ∈ V := by
    apply hfin.mem_toFinset.mpr
    exact ⟨Nat.prime_three, show 0 < x.2 by omega, show 0 < 2 * x.1 by omega, c, d⟩
  have bound : 2 * x.1 ≤ ∑ t ∈ V, t.2.2 :=
    Finset.single_le_sum (f := fun t : ℕ × ℕ × ℕ => t.2.2)
      (fun _ _ => Nat.zero_le _) hm
  omega

end OMA.R_mse_3196785_R1
