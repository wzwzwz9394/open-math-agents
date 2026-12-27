import OMAReductions.R_Erdos828_erdos_828_R3

-- Step Erdos828.erdos_828.R3.H1
-- Credit: @PythonProgrammer77

/-! The squarefree core is the product of the distinct prime factors of n.
Euler's product for the totient yields the same multiplier for n and φ(n).
The exponent divisibility obstruction for a fixed shift is classical. -/

open Finset

/-- Multipliers supported on a squarefree core scale its totient by that multiplier. -/
private theorem totient_lift (d r : ℕ) (hd : 0 < d) (hr : Squarefree r)
    (h : d.primeFactors ⊆ r.primeFactors) :
    (d*r).totient = d*r.totient := by
  have hs : (d*r).primeFactors = r.primeFactors := by
    rw [Nat.primeFactors_mul hd.ne' hr.ne_zero, Finset.union_eq_right.mpr h]
  have hprod := Nat.prod_primeFactors_of_squarefree hr
  conv_lhs => rw [Nat.totient_eq_div_primeFactors_mul, hs, hprod, Nat.mul_div_cancel _ hr.ne_zero.bot_lt]
  conv_rhs => rw [Nat.totient_eq_div_primeFactors_mul, hprod, Nat.div_self hr.ne_zero.bot_lt, one_mul]

private theorem lift_iff (a : ℤ) (d r : ℕ) (hd : 0 < d) (hr : Squarefree r)
    (hs : d.primeFactors ⊆ r.primeFactors) (hda : (d : ℤ) ∣ a) :
    (((d*r).totient : ℤ) ∣ ((d*r : ℕ) : ℤ) + a) ↔
      ((r.totient : ℤ) ∣ (r : ℤ) + a / (d : ℤ)) := by
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha : (d : ℤ) * (a / (d : ℤ)) = a := by
    rw [mul_comm, Int.ediv_mul_cancel hda]
  rw [totient_lift d r hd hr hs, Nat.cast_mul, Nat.cast_mul, ← ha,
    ← mul_add, mul_dvd_mul_iff_left hdZ, ha]

private theorem characterize (a : ℤ) (ha : a ≠ 0) (n : ℕ) :
    ((n.totient : ℤ) ∣ (n : ℤ) + a) ↔
    ∃ d ∈ a.natAbs.divisors, ∃ r : ℕ, n = d*r ∧ Squarefree r ∧
      d.primeFactors ⊆ r.primeFactors ∧ (r.totient : ℤ) ∣ (r : ℤ) + a / (d : ℤ) := by
  constructor
  · intro h
    have hn : n ≠ 0 := by
      rintro rfl
      exact ha (by simpa using h)
    let r := ∏ p ∈ n.primeFactors, p
    have hr : Squarefree r := by
      simpa only [r, ← Nat.radical_eq_prod_primeFactors] using
        (UniqueFactorizationMonoid.squarefree_radical (a := n))
    obtain ⟨d, hfactor⟩ := Nat.prod_primeFactors_dvd n
    have he : n = d*r := by simpa only [r, mul_comm d] using hfactor
    have hd : 0 < d := by
      by_contra! hz
      have : d = 0 := by omega
      simp [this] at he
      exact hn he
    have hdn : d ∣ n := ⟨r, he⟩
    have hs : d.primeFactors ⊆ r.primeFactors := by
      rw [show r.primeFactors = n.primeFactors from Nat.primeFactors_prod_primeFactors n]
      exact Nat.primeFactors_mono hdn hn
    have ht : d ∣ n.totient := ⟨r.totient, by rw [he, totient_lift d r hd hr hs]⟩
    have hda : (d : ℤ) ∣ a := by
      have hsum := (Int.natCast_dvd_natCast.mpr ht).trans h
      simpa using dvd_sub hsum (Int.natCast_dvd_natCast.mpr hdn)
    refine ⟨d, Nat.mem_divisors.mpr ⟨?_, by simpa using ha⟩, r, he, hr, hs, ?_⟩
    · simpa using (Int.natAbs_dvd_natAbs.mpr hda)
    · apply (lift_iff a d r hd hr hs hda).mp
      rwa [← he]
  · rintro ⟨d, hd, r, rfl, hr, hs, h⟩
    have hda : (d : ℤ) ∣ a := Int.natAbs_dvd_natAbs.mp (by simpa using (Nat.mem_divisors.mp hd).1)
    exact (lift_iff a d r (Nat.pos_of_mem_divisors hd) hr hs hda).mpr h


theorem OMA.solution : OMA.R_Erdos828_erdos_828_R3.H1 := characterize
