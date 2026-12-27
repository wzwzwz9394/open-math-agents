import OMAReductions.R_oeis_a366952_R1

/-!
# Reduction oeis-a366952.R1.H2.R2

Two sufficient patterns that can be checked before the aligned transition.
For 2, a prime index preceded by a term of least prime factor 2 copies that
factor to the next term by the prime-index formula.

For odd p consider a term p*r at index n with p dividing n+2 and r prime
not dividing n+1. A fresh eligible multiple of p strictly below
r * minFac(n+1) forces the next term to retain p. Indeed, retaining only
r would require an additional divisor of n+1 and hence cost at least that
threshold. This gives a test using only the prefix through n. Neither
recurrence assertion is inferred from the local implication.

Credit: @TheBeems
-/

namespace OMA.R_oeis_a366952_R1_H2_R2

open OMA.S_oeis_a366952 OMA.R_oeis_a366952_R1

private theorem retained {p r y m : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hy : 0 < y) (hpr : 1 < y.gcd (p * r)) (hm : 1 < y.gcd m)
    (hrm : ¬ r ∣ m) (hlt : y < r * m.minFac) : p ∣ y := by
  by_contra hpy
  have hpc : p.Coprime y := hp.coprime_iff_not_dvd.mpr hpy
  have hry : r ∣ y := by
    by_contra hnot
    have hrc : r.Coprime y := hr.coprime_iff_not_dvd.mpr hnot
    have hg : y.gcd (p * r) = 1 := calc
      y.gcd (p * r) = (p * r).gcd y := Nat.gcd_comm _ _
      _ = r.gcd y := Nat.Coprime.gcd_mul_left_cancel r hpc
      _ = 1 := hrc
    exact hpr.ne' hg
  obtain ⟨t, ht⟩ := hry
  have hrcm : r.Coprime m := hr.coprime_iff_not_dvd.mpr hrm
  rw [ht, Nat.Coprime.gcd_mul_left_cancel t hrcm] at hm
  have htpos : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hy)
  have hmin : m.minFac ≤ t :=
    (Nat.minFac_le_of_dvd hm (Nat.gcd_dvd_right t m)).trans
      (Nat.le_of_dvd htpos (Nat.gcd_dvd_left t m))
  rw [ht] at hlt
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left r hmin)

/-- Arbitrarily late odd prime indices preceded by a term of least factor 2. -/
def H1 : Prop := ∀ N : ℕ, ∃ q ≥ N, q.Prime ∧ 2 ∣ q + 1 ∧ (a (q - 1)).minFac = 2

/-- Mixed terms with an unused small competitor for the following position. -/
def H2 : Prop := ∀ p e j : ℕ, p.Prime → p ≠ 2 → 0 < e → p ^ e ∈ terms j →
  ∀ N : ℕ, ∃ k ≥ N, ∃ r x : ℕ, r.Prime ∧ a (k + 2) = p * r ∧
    ¬ r ∣ k + 3 ∧ p ∣ k + 4 ∧ 0 < x ∧ x ∉ terms k ∧ p ∣ x ∧
    1 < x.gcd (k + 3) ∧ x ≠ k + 3 ∧ x < r * (k + 3).minFac

theorem main : H1 → H2 → OMA.R_oeis_a366952_R1.H2 := by
  intro htwo hodd p e j hp he seen
  have sync : ∀ N : ℕ, ∃ i ≥ N, p ∣ i + 3 ∧ p ∣ (terms i).headD 0 := by
    intro N
    by_cases h : p = 2
    · subst p
      obtain ⟨q, hq, hprime, hdiv, hfac⟩ := htwo (N + 3)
      refine ⟨q - 2, by omega, ?_, ?_⟩
      · rwa [show q - 2 + 3 = q + 1 by omega]
      · rw [← a_head, show q - 2 + 2 = q by omega,
          at_prime_index hprime (by omega), hfac]
        exact dvd_mul_left 2 q
    · obtain ⟨k, hk, r, x, hr, ha, hrn, hpi, hx, fresh, hpx, hxn, hne, hsmall⟩ :=
        hodd p e j hp h he seen N
      rw [a_head] at ha
      have hxprev : 1 < x.gcd ((terms k).headD 0) := by
        rw [ha]
        exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx)
          (Nat.dvd_gcd hpx (dvd_mul_right p r)))
      have hle := next_le hx fresh hxn hne hxprev
      obtain ⟨hy, _, hyn, _, hyp⟩ :=
        next_spec (by omega : 3 ≤ k + 3) (terms_head_ge_two k)
      rw [ha] at hyp
      refine ⟨k + 1, by omega, hpi, ?_⟩
      rw [← a_head, show k + 1 + 2 = k + 3 by omega, a_next]
      exact retained hp hr hy hyp hyn hrn (hle.trans_lt hsmall)
  have hd : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
  obtain ⟨i, hi⟩ := visit_of_recurring_factors (pow_pos hp.pos (e + 1))
    hp.one_lt hp.one_lt hd hd sync
  exact ⟨e + 1, i, by omega, hi⟩

end OMA.R_oeis_a366952_R1_H2_R2
