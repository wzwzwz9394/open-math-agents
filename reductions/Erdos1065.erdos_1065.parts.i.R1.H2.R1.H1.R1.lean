import OMAReductions.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1

namespace OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1_H1_R1

private noncomputable def rough (j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (4 ^ j) (4 ^ (j + 1))).filter fun p =>
    p.Prime ∧ ∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → (p - 1) / 2 < q ^ 3

-- Lower sieve at the cube root of the half-shift.
def H1 : Prop :=
  ∃ A : ℕ, ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧
    4 ^ j ≤ A * (j ^ 2 * (rough j).card)

-- A one-sided parity estimate with any fixed positive saving.
def H2 : Prop :=
  ∃ B J : ℕ, ∀ j : ℕ, J ≤ j →
    (rough j).card + B * ((rough j).filter fun p =>
      Even ((p - 1) / 2).primeFactorsList.length).card ≤ B * (rough j).card

-- Elementary factor-count bound, counting multiplicities.
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ q : ℕ, q.Prime → q ∣ n → n < q ^ 3) →
    n.primeFactorsList.length ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, K, hB⟩ hfac
  refine ⟨A * B, fun J => ?_⟩
  obtain ⟨j, hj, hcount⟩ := hA (J + K + 2)
  refine ⟨j, by omega, ?_⟩
  let E := fun p : ℕ => Even ((p - 1) / 2).primeFactorsList.length
  let good := (rough j).filter fun p => ¬ E p
  have hsave : (rough j).card ≤ B * good.card := by
    have h := hB j (by omega)
    have heq := Finset.card_filter_add_card_filter_not (s := rough j) E
    change (rough j).card + B * ((rough j).filter E).card ≤ B * (rough j).card at h
    conv_rhs at h => rw [← heq, Nat.mul_add]
    exact Nat.le_of_add_le_add_right (by rw [Nat.add_comm (B * good.card)]; exact h)
  have hscale : 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show 2 ≤ j by omega)
  have hsize : 2 * 2 ^ j + 1 ≤ 4 ^ j := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, Nat.mul_comm 2 j, pow_mul]
    nlinarith
  have hbound : 4 ^ j ≤ A * B * (j ^ 2 * good.card) := calc
    _ ≤ A * (j ^ 2 * (B * good.card)) :=
      hcount.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsave))
    _ = _ := by ac_rfl
  apply hbound.trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpR, hodd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hw, hpP, hs⟩ := Finset.mem_filter.mp hpR
  have hlo := (Finset.mem_Ico.mp hw).1
  let n := (p - 1) / 2
  have hn : 1 < n := by unfold n; omega
  have hlen := hfac n hn hs
  have hne := (Nat.primeFactorsList_ne_nil n).mpr hn
  change ¬ Even n.primeFactorsList.length at hodd
  have hpN : n.Prime := by
    have hprod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
    cases he : n.primeFactorsList with
    | nil => exact (hne he).elim
    | cons a l =>
      have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [he])
      rw [he, List.length_cons] at hlen hodd
      have hl : l.length = 0 := by
        by_contra h
        exact hodd ⟨1, by omega⟩
      rw [he, List.length_eq_zero_iff.mp hl, List.prod_singleton] at hprod
      exact hprod ▸ ha
  refine Finset.mem_filter.mpr ⟨hw, hpP, ?_⟩
  intro q hq hq2 hd
  have heven := hpP.eq_two_or_odd
  have hd' : q ∣ 2 * n := by
    rw [show 2 * n = p - 1 by unfold n; omega]
    exact hd
  have hqn := (hq.dvd_mul.mp hd').resolve_left fun h =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  rw [(Nat.prime_dvd_prime_iff_eq hq hpN).mp hqn]
  unfold n
  omega

end OMA.R_Erdos1065_erdos_1065_parts_i_R1_H2_R1_H1_R1
