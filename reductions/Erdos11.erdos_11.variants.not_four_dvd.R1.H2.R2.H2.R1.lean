import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2

/-!
A six-term sieve. The orders of 2 modulo 9, 25 and 49 are 6, 20 and 21.
Thus each modulus removes at most one offset in a block of length six.
The remaining open estimate asks for four survivors of the large-square
sieve in some block, which may depend on n.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2_H2_R1

/-- Small-square spacing. Cancel the common power of two modulo q
and check the five nonzero gaps. -/
def H1 : Prop := ∀ (n a q : ℕ), q ∈ ({9, 25, 49} : Finset ℕ) →
    ∀ s : Finset ℕ, (∀ i ∈ s, i < 6 ∧ 2 ^ (a + i) < n) →
      (s.filter fun i => q ∣ n - 2 ^ (a + i)).card ≤ 1

/-- Find a block with at least four offsets avoiding all prime squares from 121 on. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 2 * 10 ^ 7 ≤ n →
    ∃ (a : ℕ) (s : Finset ℕ), 2 ≤ a ∧ 4 ≤ s.card ∧
      (∀ i ∈ s, i < 6 ∧ 2 ^ (a + i) < n) ∧
      ∀ i ∈ s, ∀ p : ℕ, Nat.Prime p → 11 ≤ p → ¬ p * p ∣ n - 2 ^ (a + i)

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2.H2 := by
  intro h1 h2 n hn hn'
  obtain ⟨a, s, ha, hs, hb, hl⟩ := h2 n hn hn'
  let bad := fun q : ℕ => s.filter fun i => q ∣ n - 2 ^ (a + i)
  have bound (q : ℕ) (hq : q ∈ ({9, 25, 49} : Finset ℕ)) : (bad q).card ≤ 1 :=
    h1 n a q hq s hb
  have small : ((bad 9 ∪ bad 25) ∪ bad 49).card ≤ 3 := by
    have h9 := bound 9 (by simp)
    have h25 := bound 25 (by simp)
    have h49 := bound 49 (by simp)
    have h := Finset.card_union_le (bad 9) (bad 25)
    have h' := Finset.card_union_le (bad 9 ∪ bad 25) (bad 49)
    omega
  obtain ⟨i, hi, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le
    (Nat.lt_succ_of_le small) hs)
  have avoid (q : ℕ) (hq : q = 9 ∨ q = 25 ∨ q = 49) : ¬ q ∣ n - 2 ^ (a + i) := by
    intro hd
    have hm : i ∈ bad q := Finset.mem_filter.mpr ⟨hi, hd⟩
    apply hout
    simp only [Finset.mem_union]
    rcases hq with rfl | rfl | rfl <;> tauto
  have ht := (hb i hi).2
  refine ⟨n - 2 ^ (a + i), a + i, Nat.squarefree_iff_prime_squarefree.mpr ?_, by omega⟩
  intro p hp
  by_cases h : 11 ≤ p
  · exact hl i hi p hp h
  have cases' : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | decide | exact absurd hp (by decide)
  rcases cases' with rfl | rfl | rfl | rfl
  · have hd : 4 ∣ (2 : ℕ) ^ (a + i) := pow_dvd_pow 2 (show 2 ≤ a + i by omega)
    change ¬ 4 ∣ n - 2 ^ (a + i)
    omega
  · exact avoid 9 (by decide)
  · exact avoid 25 (by decide)
  · exact avoid 49 (by decide)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R2_H2_R1
