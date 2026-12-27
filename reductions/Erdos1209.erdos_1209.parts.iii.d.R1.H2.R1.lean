import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R1

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1_H2_R1

/-- Every divisor above two of a Fermat number gives the exact order of two.
This follows from orderOf_eq_prime_pow since the half power is minus one. -/
def H1 : Prop :=
  ∀ k m : ℕ, 3 ≤ m → m ∣ 2 ^ (2 ^ k) + 1 →
    orderOf (2 : ZMod m) = 2 ^ (k + 1)

/-- Sparsity of orders that persist on lifting from p to p².
Along unbounded cutoffs N, at most half the first N positive powers of two
occur as such orders for odd primes. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∃ S : Finset ℕ, 2 * S.card ≤ N ∧
    ∀ p d : ℕ, p.Prime → 3 ≤ p → 1 ≤ d → d ≤ N →
      orderOf (2 : ZMod p) = 2 ^ d →
      orderOf (2 : ZMod (p ^ 2)) = orderOf (2 : ZMod p) → d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1.H2 := by
  intro horder hsparse
  refine ⟨1, by decide, ?_⟩
  intro K
  obtain ⟨N, hN, S, hS, cover⟩ := hsparse (2 * (max K 1 + 1))
  have gap : ∃ d ∈ Finset.Ioc (max K 1) N, d ∉ S := by
    by_contra! h
    have sub : Finset.Ioc (max K 1) N ⊆ S := fun d hd => h d hd
    have hc := Finset.card_le_card sub
    rw [Nat.card_Ioc] at hc
    omega
  obtain ⟨d, hd, miss⟩ := gap
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hd
  refine ⟨d - 1, by omega, ?_⟩
  intro p hp h3 _ hdvd
  rw [Nat.add_comm] at hdvd
  have hpd := dvd_trans (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) hdvd
  have a := horder (d - 1) p h3 hpd
  have b := horder (d - 1) (p ^ 2) (by nlinarith) hdvd
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at a b
  exact miss (cover p d hp h3 (by omega) hu a (b.trans a.symm))

end OMA.R_Erdos1209_erdos_1209_parts_iii_d_R1_H2_R1
