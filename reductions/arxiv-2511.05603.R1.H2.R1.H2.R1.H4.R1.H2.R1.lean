import OMAReductions.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H4_R1_H2_R1

private theorem root_lt_iff (i n : ℕ) :
    (Nat.nth Nat.Prime i).sqrt < n ↔ i < Nat.primeCounting' (n ^ 2) := by
  rw [Nat.sqrt_lt']
  exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).symm

private theorem two_le_count {n : ℕ}
    (h : 2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card) :
    Nat.primeCounting' (n ^ 2) + 2 ≤ Nat.primeCounting' ((n + 1) ^ 2) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h
  obtain ⟨hp, hpp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqp⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpl, hpu⟩ := Finset.mem_Ioo.mp hp
  obtain ⟨hql, hqu⟩ := Finset.mem_Ioo.mp hq
  have lowerP : Nat.primeCounting' (n ^ 2) ≤ Nat.count Nat.Prime p :=
    Nat.count_monotone _ hpl.le
  have lowerQ : Nat.primeCounting' (n ^ 2) ≤ Nat.count Nat.Prime q :=
    Nat.count_monotone _ hql.le
  have upperP : Nat.count Nat.Prime p < Nat.primeCounting' ((n + 1) ^ 2) := by
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
    rwa [Nat.nth_count hpp]
  have upperQ : Nat.count Nat.Prime q < Nat.primeCounting' ((n + 1) ^ 2) := by
    apply (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2
    rwa [Nat.nth_count hqp]
  have distinct : Nat.count Nat.Prime p ≠ Nat.count Nat.Prime q :=
    fun he => hpq (Nat.count_injective hpp hqp he)
  omega

/-- Each interval in the finite extension contains two primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 73728 < n → n ≤ 122880 →
    2 ≤ ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

/-- If a square interval has exactly one prime, the next interval has at most one. -/
def H2 : Prop :=
  ∀ n : ℕ, 122880 < n →
    Nat.primeCounting' ((n + 1) ^ 2) = Nat.primeCounting' (n ^ 2) + 1 →
    Nat.primeCounting' ((n + 2) ^ 2) ≤ Nat.primeCounting' ((n + 1) ^ 2) + 1

theorem main : H1 → H2 → OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro hfinite htail k
  let n := (Nat.nth Nat.Prime (k + 1)).sqrt
  change 73728 < n → (Nat.nth Nat.Prime k).sqrt < n →
    (Nat.nth Nat.Prime (k + 2)).sqrt = n + 1 →
    n + 1 < (Nat.nth Nat.Prime (k + 3)).sqrt
  intro hcut hprev hnext
  by_contra! hlast
  have h0 := (root_lt_iff k n).mp hprev
  have h1 : ¬ k + 1 < Nat.primeCounting' (n ^ 2) :=
    fun hl => lt_irrefl n ((root_lt_iff (k + 1) n).mpr hl)
  have h2 : k + 1 < Nat.primeCounting' ((n + 1) ^ 2) :=
    (root_lt_iff (k + 1) (n + 1)).mp (by change n < n + 1; omega)
  have h3 : ¬ k + 2 < Nat.primeCounting' ((n + 1) ^ 2) := by
    rw [← root_lt_iff, hnext]
    exact lt_irrefl _
  have h4 : k + 3 < Nat.primeCounting' ((n + 2) ^ 2) :=
    (root_lt_iff (k + 3) (n + 2)).mp (by omega)
  by_cases hb : n ≤ 122880
  · have := two_le_count (hfinite n hcut hb)
    omega
  · have := htail n (by omega) (by omega)
    omega

theorem tail_of_parent (h : OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H4_R1.H2) : H2 := by
  intro n hn hsingle
  by_contra! hmany
  let i := Nat.primeCounting' (n ^ 2)
  have hi : 0 < i :=
    (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 (by
      rw [Nat.nth_prime_zero_eq_two]
      have htwo : 2 ≤ n := by omega
      have hs := Nat.pow_le_pow_left htwo 2
      omega)
  let k := i - 1
  have hk : k + 1 = i := by dsimp [k]; omega
  have hprev : (Nat.nth Nat.Prime k).sqrt < n := (root_lt_iff k n).2 (by omega)
  have hcurr : (Nat.nth Nat.Prime (k + 1)).sqrt = n := by
    have hl := (root_lt_iff (k + 1) n).not.mpr (by omega)
    have hu := (root_lt_iff (k + 1) (n + 1)).mpr (by omega)
    omega
  have hnext : (Nat.nth Nat.Prime (k + 2)).sqrt = n + 1 := by
    have hl := (root_lt_iff (k + 2) (n + 1)).not.mpr (by omega)
    have hu := (root_lt_iff (k + 2) (n + 2)).mpr (by omega)
    omega
  have hlast := (root_lt_iff (k + 3) (n + 2)).mpr (by omega)
  have hstep := h k
  dsimp at hstep
  rw [hcurr] at hstep
  have := hstep (by omega) hprev hnext
  omega

end OMA.R_arxiv_2511_05603_R1_H2_R1_H2_R1_H4_R1_H2_R1
