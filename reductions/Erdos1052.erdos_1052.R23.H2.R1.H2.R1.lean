import OMAReductions.R_Erdos1052_erdos_1052_R23_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R23

/-- Adjoin the even quotient to the odd prime-power blocks. -/
def H1 : Prop :=
  ∀ m t : ℕ, let u := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    Odd m → u < 2 * m → 16 ∣ t → u = t * (2 * m - u) →
    ∃ T : Finset ℕ, T.card ≤ m.primeFactors.card + 1 ∧ t ∈ T ∧
      (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = 2

/-- The two possible dyadic quotients with at most three extra prime occurrences. -/
def H2 : Prop :=
  ∀ m t : ℕ, let u := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    Odd m → u < 2 * m → 16 ∣ t → u = t * (2 * m - u) →
    (∃ a : ℕ, t = 2 ^ a) →
    (∑ p ∈ m.primeFactors, (m.factorization p - 1)) ≤ 3 →
    t = 64 ∨ t = 262144

/-- Bound the number of distinct prime factors in the remaining high valuation cases. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ m t : ℕ, let u := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    Odd m → u < 2 * m → 4096 ∣ t → u = t * (2 * m - u) →
    ((∃ a : ℕ, t = 2 ^ a) → 3 < ∑ p ∈ m.primeFactors, (m.factorization p - 1)) →
    m.primeFactors.card ≤ K

lemma large_support {m t : ℕ} (ho : Odd m) (hc : 12 < m.primeFactors.card)
    (he : (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + t) =
      2 * m * t) : 4096 ∣ t := by
  have hd : 2 ^ m.primeFactors.card ∣ ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) := by
    rw [← Finset.prod_const]
    apply prod_dvd_prod_of_dvd
    intro p hp
    have oddp : Odd p := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h
      exact (Nat.not_even_iff_odd.mpr ho)
        (even_iff_two_dvd.mpr (h.trans (Nat.dvd_of_mem_primeFactors hp)))
    rw [add_comm, ← even_iff_two_dvd]
    exact oddp.pow.add_one
  have hx := hd.trans (dvd_mul_right _ (1 + t))
  rw [he, mul_right_comm 2 m t] at hx
  have hy : 2 ^ m.primeFactors.card ∣ 2 * t :=
    ((ho.coprime_two_left.pow_left _).dvd_mul_right).mp hx
  have hz : 2 * 4096 ∣ 2 * t := (pow_dvd_pow 2 (show 13 ≤ m.primeFactors.card from hc)).trans hy
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hz

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R23_H2_R1.H2 := by
  rintro blocks dyadic ⟨K, width⟩
  have hf := (Set.finite_Iic (max K 12 + 1)).biUnion fun k _ =>
    (finite_finsets_prod_one_add_inv k 2).biUnion fun T _ => T.finite_toSet
  obtain ⟨B, hB⟩ := hf.bddAbove
  refine ⟨max B 262144 + 1, ?_⟩
  intro m
  let u := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  change Odd m → u < 2 * m → 16 * (2 * m - u) ∣ u →
    2 * m ≤ (max B 262144 + 1) * (2 * m - u)
  rintro ho hl ⟨k, hk⟩
  let t := 16 * k
  have ht : 16 ∣ t := ⟨k, rfl⟩
  have he : u = t * (2 * m - u) := hk.trans (by unfold t; ring)
  have hs : (t + 1) * (2 * m - u) = 2 * m := by
    rw [add_mul, one_mul, ← he]
    omega
  apply hs.symm.le.trans
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  by_cases small : m.primeFactors.card ≤ max K 12
  · obtain ⟨T, hc, hm, hp, hprod⟩ := blocks m t ho hl ht he
    apply le_trans _ (le_max_left B 262144)
    exact hB (Set.mem_biUnion (x := T.card)
      (Set.mem_Iic.mpr (hc.trans (Nat.add_le_add_right small 1)))
      (Set.mem_biUnion (x := T) ⟨rfl, hp, hprod⟩ hm))
  have hd : 4096 ∣ t := by
    apply large_support ho (by omega)
    change u * (1 + t) = 2 * m * t
    calc
      _ = (t * (2 * m - u)) * (1 + t) := congrArg (fun x => x * (1 + t)) he
      _ = (t + 1) * (2 * m - u) * t := by ring
      _ = _ := by rw [hs]
  by_contra hbad
  apply small
  apply le_trans _ (le_max_left K 12)
  apply width m t ho hl hd he
  intro power
  by_contra! low
  rcases dyadic m t ho hl ht he power low with h | h <;> omega

end OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1
