import OMAReductions.R_oeis_a068890_R1_H2_R2

-- Reduction oeis-a068890.R1.H2.R2.H2.R1 of step oeis-a068890.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a068890_R1_H2_R2_H2_R1

open OMA.S_oeis_a068890

/-!
A divisor of an exponent can use a different base without changing any digit.
Thus an unbounded set of odd exponents would require either arbitrarily large
prime exponents or a fixed odd prime whose every power works. In the latter
case the base need not stay fixed. The argument below gives one common
multiple of all witnesses from individual, possibly nonuniform, obstructions.
-/

/-- Only the prime exponents at least five. -/
def H1 : Prop :=
  Set.Finite {p : ℕ | 5 ≤ p ∧ p.Prime ∧ Odd p ∧
    ∃ a : ℕ, 3 ≤ a ∧ Odd a ∧ DigitsAlternateParity (a ^ p)}

/-- For each odd prime it suffices to obstruct one power, chosen separately. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ r : ℕ, 5 ≤ p ^ r ∧
    ∀ a : ℕ, 3 ≤ a → Odd a → ¬ DigitsAlternateParity (a ^ (p ^ r))

lemma inherit_power {n m d : ℕ} (hn : n ≠ 0) (hm : 3 ≤ m) (ho : Odd m)
    (hd : d ∣ n) : ∃ a : ℕ, 3 ≤ a ∧ Odd a ∧ a ^ d = m ^ n := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    intro h
    exact hn (by simp [hk, h])
  refine ⟨m ^ k, ?_, ho.pow, ?_⟩
  · have h := Nat.pow_le_pow_right (show 0 < m by omega) (Nat.one_le_iff_ne_zero.mpr hk0)
    exact hm.trans (by simpa using h)
  · rw [← pow_mul, mul_comm, ← hk]

/-- Bounded prime support and a separate forbidden multiplicity at each prime
give divisibility by an explicit integer. -/
lemma common_multiple {n : ℕ} (hn : n ≠ 0) (P : Finset ℕ) (r : ℕ → ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ P)
    (hr : ∀ p : ℕ, p.Prime → p ∣ n → ¬p ^ r p ∣ n) :
    n ∣ ∏ p ∈ P, p ^ (r p - 1) := by
  have hprod : (∏ p ∈ P, p ^ (r p - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hP p hp).ne_zero
  rw [← Nat.factorization_le_iff_dvd hn hprod]
  intro p
  by_cases h : p.Prime
  · by_cases hpn : p ∣ n
    · have hlt : n.factorization p < r p :=
        lt_of_not_ge fun hge => hr p h hpn ((h.pow_dvd_iff_le_factorization hn).mpr hge)
      have hd : p ^ (r p - 1) ∣ ∏ t ∈ P, t ^ (r t - 1) :=
        Finset.dvd_prod_of_mem (fun t => t ^ (r t - 1)) (hs p h hpn)
      exact le_trans (by omega : n.factorization p ≤ r p - 1)
        ((h.pow_dvd_iff_le_factorization hprod).mp hd)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime n h]
    exact Nat.zero_le _

theorem main : H1 → H2 → OMA.R_oeis_a068890_R1_H2_R2.H2 := by
  classical
  intro h₁ h₂
  unfold H1 at h₁
  let P := insert 3 h₁.toFinset
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | ht
    · decide
    · exact (h₁.mem_toFinset.mp ht).2.1
  have he : ∀ p : ℕ, ∃ r : ℕ, p.Prime → Odd p →
      ∀ a : ℕ, 3 ≤ a → Odd a → ¬ DigitsAlternateParity (a ^ (p ^ r)) := by
    intro p
    by_cases h : p.Prime ∧ Odd p
    · obtain ⟨r, _, hr⟩ := h₂ p h.1 h.2
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨1, fun hp ho => (h ⟨hp, ho⟩).elim⟩
  choose r hr using he
  let D := ∏ p ∈ P, p ^ (r p - 1)
  refine (Set.finite_Iic D).subset ?_
  rintro n ⟨hn, hodd, m, hm, hmo, _, _, hdigits⟩
  have hn0 : n ≠ 0 := by omega
  have podd (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : Odd p := by
    apply hp.odd_of_ne_two
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hd)
  have use_divisor (d : ℕ) (hd : d ∣ n) :
      ∃ a : ℕ, 3 ≤ a ∧ Odd a ∧ DigitsAlternateParity (a ^ d) := by
    obtain ⟨a, ha, hao, heq⟩ := inherit_power hn0 hm hmo hd
    exact ⟨a, ha, hao, heq.symm ▸ hdigits⟩
  have hD : 0 < D := Finset.prod_pos fun p hp => pow_pos (hP p hp).pos _
  refine Nat.le_of_dvd hD (common_multiple hn0 P r hP ?_ ?_)
  · intro p hp hd
    have ho := podd p hp hd
    by_cases h5 : 5 ≤ p
    · exact Finset.mem_insert_of_mem (h₁.mem_toFinset.mpr ⟨h5, hp, ho, use_divisor p hd⟩)
    · have := hp.two_le
      obtain ⟨k, hk⟩ := ho
      exact Finset.mem_insert.mpr (Or.inl (by omega))
  · intro p hp hd hpow
    obtain ⟨a, ha, hao, hal⟩ := use_divisor _ hpow
    exact hr p hp (podd p hp hd) a ha hao hal

end OMA.R_oeis_a068890_R1_H2_R2_H2_R1
