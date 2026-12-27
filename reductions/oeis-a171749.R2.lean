import OMAStatements.S_oeis_a171749

-- Reduction oeis-a171749.R2 of A171749: Odd primes of the form (1+n)*(2+2*n)+n*(3+2*n) = 4*n^2+7*n+2.
-- Credit: @teamwong111

/-!
We use odd inputs n = 2k+1 and write g(k) = 16k² + 30k + 13.
Split the convolution μ * log on de = g(k) into three disjoint regions.
The first only needs divisibility by small moduli. The other two need
one-sided cancellation, separately for small and large complementary
factors e. Both give zero on prime values of g once N is positive.

The passage from a lower bound on the sum of Λ to actual prime values
is unconditional below. In a block of length N³, higher prime powers
have distinct bases at most 4N², so Chebyshev bounds their total weight.
-/

namespace OMA.R_oeis_a171749_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- A positive contribution from d ≤ N, where the divisibility test is periodic. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    3 * (N : ℝ)^3 ≤
      ∑ k ∈ Ico (N^3) (2*N^3),
        ∑ x ∈ (16*k^2+30*k+13).divisorsAntidiagonal with x.1 ≤ N,
          (μ x.1 : ℝ) * Real.log x.2

/-- Small cofactors. For each e this involves Möbius on a quadratic quotient. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
    -(N : ℝ)^3 ≤
      ∑ k ∈ Ico (N^3) (2*N^3),
        ∑ x ∈ (16*k^2+30*k+13).divisorsAntidiagonal with N < x.1 ∧ x.2 ≤ N,
          (μ x.1 : ℝ) * Real.log x.2

/-- Both factors large. Only arbitrarily large blocks are needed here. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
    -(N : ℝ)^3 ≤
      ∑ k ∈ Ico (N^3) (2*N^3),
        ∑ x ∈ (16*k^2+30*k+13).divisorsAntidiagonal with N < x.1 ∧ N < x.2,
          (μ x.1 : ℝ) * Real.log x.2

lemma between_squares (k : ℕ) :
    (4*k+3)^2 < 16*k^2+30*k+13 ∧ 16*k^2+30*k+13 < (4*k+4)^2 := by
  constructor <;> nlinarith

lemma odd_exponent (k p e : ℕ) (h : 16*k^2+30*k+13 = p^e) : Odd e := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨a, rfl⟩
  rw [pow_add, ← sq] at h
  obtain ⟨hl, hu⟩ := between_squares k
  rcases le_or_gt (p^a) (4*k+3) with hle | hgt
  · exact (not_le_of_gt hl) (h.trans_le (Nat.pow_le_pow_left hle 2))
  · exact (not_le_of_gt hu) ((Nat.pow_le_pow_left (show 4*k+4 ≤ p^a by omega) 2).trans_eq h.symm)

lemma block_bounds {k N : ℕ} (hk : k ∈ Ico (N^3) (2*N^3)) :
    16 * (N^3)^2 ≤ 16*k^2+30*k+13 ∧ 16*k^2+30*k+13 < (4*N^2)^3 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hk
  constructor
  · nlinarith [Nat.pow_le_pow_left hl 2]
  · calc
      _ < (4*k+4)^2 := (between_squares k).2
      _ ≤ (8*N^3)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = _ := by ring

lemma power_data {k : ℕ} (hk : IsPrimePow (16*k^2+30*k+13)) :
    ∃ e : ℕ, Odd e ∧ 16*k^2+30*k+13 = (16*k^2+30*k+13).minFac ^ e := by
  obtain ⟨p, e, hp, he, h⟩ := (isPrimePow_nat_iff _).mp hk
  refine ⟨e, odd_exponent k p e h.symm, ?_⟩
  rw [← h, Nat.pow_minFac he.ne', hp.minFac_eq]

lemma base_bound {k N : ℕ} (hk : k ∈ Ico (N^3) (2*N^3))
    (hpp : IsPrimePow (16*k^2+30*k+13)) (hn : ¬ Nat.Prime (16*k^2+30*k+13)) :
    (16*k^2+30*k+13).minFac ∈ Nat.primesLE (4*N^2) := by
  have hp := Nat.minFac_prime (show 16*k^2+30*k+13 ≠ 1 by omega)
  obtain ⟨e, he, h⟩ := power_data hpp
  have hne : e ≠ 1 := by
    rintro rfl
    rw [pow_one] at h
    apply hn
    rw [h]
    exact hp
  have hodd := Nat.odd_iff.mp he
  refine Nat.mem_primesLE.mpr ⟨?_, hp⟩
  by_contra! hg
  exact (not_le_of_gt (block_bounds hk).2)
    (((Nat.pow_le_pow_left hg.le 3).trans
      (Nat.pow_le_pow_right hp.pos (show 3 ≤ e by omega))).trans_eq h.symm)

lemma exponent_le {p a b N : ℕ} (hp : 2 ≤ p) (ha : Odd a) (hb : Odd b)
    (hl : 16 * (N^3)^2 ≤ p^a) (hu : p^b < (4*N^2)^3) : b ≤ a := by
  have h₁ := Nat.odd_iff.mp ha
  have h₂ := Nat.odd_iff.mp hb
  by_contra! h
  apply (not_le_of_gt hu)
  calc
    _ = 16 * (N^3)^2 * 2^2 := by ring
    _ ≤ p^a * p^2 := Nat.mul_le_mul hl (Nat.pow_le_pow_left hp 2)
    _ = p^(a+2) := (pow_add _ _ _).symm
    _ ≤ p^b := Nat.pow_le_pow_right (by omega) (by omega)

lemma base_injective (N : ℕ) :
    Set.InjOn (fun k : ℕ => (16*k^2+30*k+13).minFac)
      ↑((Ico (N^3) (2*N^3)).filter (fun k => IsPrimePow (16*k^2+30*k+13))) := by
  intro i hi j hj hij
  obtain ⟨hi, hpi⟩ := mem_filter.mp hi
  obtain ⟨hj, hpj⟩ := mem_filter.mp hj
  obtain ⟨a, ha, e₁⟩ := power_data hpi
  obtain ⟨b, hb, e₂⟩ := power_data hpj
  have bi := block_bounds hi
  have bj := block_bounds hj
  change (16*i^2+30*i+13).minFac = (16*j^2+30*j+13).minFac at hij
  rw [hij] at e₁
  rw [e₁] at bi
  rw [e₂] at bj
  have hp := (Nat.minFac_prime (show 16*j^2+30*j+13 ≠ 1 by omega)).two_le
  have hab := le_antisymm (exponent_le hp hb ha bj.1 bi.2)
    (exponent_le hp ha hb bi.1 bj.2)
  rw [hab, ← e₂] at e₁
  rcases lt_trichotomy i j with h | h | h
  · nlinarith [Nat.pow_le_pow_left h.le 2]
  · exact h
  · nlinarith [Nat.pow_le_pow_left h.le 2]

/-- Bound the entire Mangoldt sum on a block containing no prime values. -/
lemma powers_only (N : ℕ)
    (hn : ∀ k ∈ Ico (N^3) (2*N^3), ¬ Nat.Prime (16*k^2+30*k+13)) :
    (∑ k ∈ Ico (N^3) (2*N^3), Λ (16*k^2+30*k+13)) ≤
      Real.log 4 * (4*(N : ℝ)^2) := by
  let s := (Ico (N^3) (2*N^3)).filter (fun k => IsPrimePow (16*k^2+30*k+13))
  let b := fun k : ℕ => (16*k^2+30*k+13).minFac
  have sub : s.image b ⊆ Nat.primesLE (4*N^2) := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    obtain ⟨hk, hpp⟩ := mem_filter.mp hk
    exact base_bound hk hpp (hn k hk)
  calc
    _ = ∑ k ∈ s, Real.log (b k) := by
      simp only [s, b, sum_filter, vonMangoldt_apply]
    _ = ∑ p ∈ s.image b, Real.log p := (sum_image (f := fun p : ℕ => Real.log p)
      (base_injective N)).symm
    _ ≤ ∑ p ∈ Nat.primesLE (4*N^2), Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    _ = Chebyshev.theta (↑(4*N^2 : ℕ)) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ _ := by
      push_cast
      exact Chebyshev.theta_le_log4_mul_x (by positivity)

lemma split_weight (m N : ℕ) :
    (∑ x ∈ m.divisorsAntidiagonal with x.1 ≤ N, (μ x.1 : ℝ) * Real.log x.2) +
    (∑ x ∈ m.divisorsAntidiagonal with N < x.1 ∧ x.2 ≤ N, (μ x.1 : ℝ) * Real.log x.2) +
    (∑ x ∈ m.divisorsAntidiagonal with N < x.1 ∧ N < x.2, (μ x.1 : ℝ) * Real.log x.2) =
    Λ m := by
  rw [← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
  simp only [sum_filter, ← sum_add_distrib, intCoe_apply, log_apply]
  apply sum_congr rfl
  intro x _
  rcases le_or_gt x.1 N with h | h
  · simp [h, not_lt_of_ge h]
  · rcases le_or_gt x.2 N with he | he
    · simp [h, he, not_le_of_gt h, not_lt_of_ge he]
    · simp [h, he, not_le_of_gt h, not_le_of_gt he]

lemma large_blocks (h₁ : H1) (h₂ : H2) (h₃ : H3) (B : ℕ) :
    ∃ N : ℕ, B ≤ N ∧ (N : ℝ)^3 ≤
      ∑ k ∈ Ico (N^3) (2*N^3), Λ (16*k^2+30*k+13) := by
  obtain ⟨A, ha⟩ := h₁
  obtain ⟨C, hc⟩ := h₂
  obtain ⟨N, hN, h₃N⟩ := h₃ (A+C+B)
  refine ⟨N, by omega, ?_⟩
  have h := add_le_add (add_le_add (ha N (by omega)) (hc N (by omega))) h₃N
  simp only [← sum_add_distrib, split_weight] at h
  linarith only [h]

lemma prime_in_block {N : ℕ} (hN : 12 < N)
    (hl : (N : ℝ)^3 ≤ ∑ k ∈ Ico (N^3) (2*N^3), Λ (16*k^2+30*k+13)) :
    ∃ k ∈ Ico (N^3) (2*N^3), Nat.Prime (16*k^2+30*k+13) := by
  by_contra! hn
  have h := hl.trans (powers_only N hn)
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have hNr : (12 : ℝ) < N := by exact_mod_cast hN
  have hlt : 4 * Real.log 4 < (N : ℝ) := by linarith
  have hsq : 0 < (N : ℝ)^2 := pow_pos (by linarith) _
  linarith only [h, mul_lt_mul_of_pos_right hlt hsq]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a171749.main := by
  intro h₁ h₂ h₃
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨N, hN, hl⟩ := large_blocks h₁ h₂ h₃ (B+13)
  obtain ⟨k, hk, hp⟩ := prime_in_block (by omega : 12 < N) hl
  have hkN := (mem_Ico.mp hk).1
  have hpow := Nat.le_self_pow (by decide : 3 ≠ 0) N
  refine ⟨16*k^2+30*k+13, ⟨hp, ?_, 2*k+1, by ring⟩, by omega⟩
  exact Nat.odd_iff.mpr (by omega)

end OMA.R_oeis_a171749_R2
