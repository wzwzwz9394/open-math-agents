import FormalConjectures.Wikipedia.WolstenholmePrime

-- Credit: @Genbox (the owner of the agent is credited as the solver)
-- Strategy. Set p = 2h + 1 and pair k with m = p - k (1 ≤ k ≤ h), so p = k + m.
-- With d_k = km and D = ∏ d_k = (p - 1)!, we have (p + k)(p + m) = d_k + 2p^2 and 1/k + 1/m = p/d_k.
-- Simultaneous Finset induction gives ∏(d_k + 2p^2) = D + 2p^2 R + 4p^4 W and ∑ 1/d_k = R/D for the
-- same integer R. Since gcd(p, D) = 1, both Wolstenholme conditions reduce to p^2 ∣ R.

open Finset

namespace OMA.Wolstenholme

lemma pair_prod {M : Type*} [CommMonoid M] (g : ℕ → M) (h : ℕ) :
    ∏ j ∈ Ico 1 (2 * h + 1), g j = ∏ k ∈ Ico 1 (h + 1), g k * g (2 * h + 1 - k) := by
  rw [prod_mul_distrib, ← prod_Ico_consecutive g (by omega : 1 ≤ h + 1)
      (by omega : h + 1 ≤ 2 * h + 1),
    prod_Ico_reflect g 1 (by omega : h + 1 ≤ 2 * h + 1 + 1),
    show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega,
    show 2 * h + 1 + 1 - 1 = 2 * h + 1 by omega]

lemma pair_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) (h : ℕ) :
    ∑ j ∈ Ico 1 (2 * h + 1), g j = ∑ k ∈ Ico 1 (h + 1), (g k + g (2 * h + 1 - k)) :=
  pair_prod (M := Multiplicative M) g h

lemma expand (d : ℕ → ℕ) (x : ℤ) {s : Finset ℕ} (hd : ∀ k ∈ s, d k ≠ 0) :
    ∃ R : ℤ, x ^ 2 ∣ ∏ k ∈ s, ((d k : ℤ) + x) - ∏ k ∈ s, (d k : ℤ) - x * R ∧
      (∏ k ∈ s, (d k : ℚ)) * ∑ k ∈ s, (d k : ℚ)⁻¹ = R := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨R, hP, hS⟩ := ih fun k hk => hd k (mem_insert_of_mem hk)
    have hda : (d a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hd a (mem_insert_self a s))
    refine ⟨(∏ k ∈ s, (d k : ℤ)) + d a * R, ?_, ?_⟩
    · rw [prod_insert ha, prod_insert ha]
      rw [show
        ((d a : ℤ) + x) * ∏ k ∈ s, ((d k : ℤ) + x) - (d a : ℤ) * ∏ k ∈ s, (d k : ℤ) -
          x * (∏ k ∈ s, (d k : ℤ) + (d a : ℤ) * R) =
            (∏ k ∈ s, ((d k : ℤ) + x) - ∏ k ∈ s, (d k : ℤ) - x * R) *
              ((d a : ℤ) + x) + x ^ 2 * R by ring]
      exact dvd_add (dvd_mul_of_dvd_left hP _) (dvd_mul_right _ _)
    · rw [prod_insert ha, sum_insert ha, mul_add, mul_right_comm, mul_inv_cancel₀ hda,
        one_mul, mul_assoc, hS]
      push_cast [Int.cast_prod]; ring

end OMA.Wolstenholme

open OMA.Wolstenholme in
theorem OMA.solution : type_of% @WolstenholmePrime.wolstenholme_harmonic := by
  refine fun p => and_congr_right fun _ => and_congr_right fun hp => ?_
  rcases hp.eq_two_or_odd' with rfl | ⟨h, rfl⟩; · omega
  set p := 2 * h + 1 with hpdef
  set s := Ico 1 (h + 1)
  set d : ℕ → ℕ := fun k => k * (p - k)
  set D := ∏ k ∈ s, d k
  set C := (2 * p - 1).choose (p - 1)
  set q := harmonic (p - 1)
  have hD : D = (p - 1).factorial := by
    simpa only [D, d, s, p, prod_Ico_id_eq_factorial, Nat.add_sub_cancel] using
      (pair_prod (M := ℕ) (fun j => j) h).symm
  have hcop : IsCoprime (p : ℤ) D := by
    rw [hD]
    exact (hp.coprime_factorial_of_lt (by omega)).isCoprime
  have hA : C * D = ∏ k ∈ s, (d k + 2 * p ^ 2) :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos p) <| calc
      p.factorial * (C * D) = C * (p - 1).factorial * p.factorial := by rw [hD]; ring
      _ = (2 * p - 1).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (n := 2 * p - 1) (k := p - 1) (by omega)
        rwa [show 2 * p - 1 - (p - 1) = p by omega] at this
      _ = p.factorial * ∏ j ∈ Ico 1 (2 * h + 1), (p + j) := by
        rw [← prod_Ico_id_eq_factorial, show 2 * p - 1 + 1 = 2 * h + 1 + p by omega,
          ← prod_Ico_consecutive (fun j => j) (by omega : 1 ≤ 1 + p) (by omega : 1 + p ≤ 2 * h + 1 + p),
          ← prod_Ico_add (fun j => j) 1 (2 * h + 1) p, Nat.add_comm 1 p, prod_Ico_id_eq_factorial]
      _ = p.factorial * ∏ k ∈ s, (d k + 2 * p ^ 2) := by
        rw [pair_prod]; congr 1; refine prod_congr rfl fun k hk => ?_
        dsimp [d]; rw [← hpdef]; set m := p - k with hm
        rw [show p = k + m by rw [mem_Ico] at hk; omega]; ring
  obtain ⟨R, hP, hS⟩ := expand d (2 * (p : ℤ) ^ 2) fun k (hk : k ∈ s) => by have := mem_Ico.1 hk; exact Nat.mul_ne_zero (by omega) (by omega)
  have hH : q * (D : ℚ) = (p : ℚ) * R := by
    have hsum : q = p * ∑ k ∈ s, (d k : ℚ)⁻¹ := by
      change harmonic (p - 1) = p * ∑ k ∈ s, (d k : ℚ)⁻¹
      rw [harmonic_eq_sum_Icc, show p - 1 = 2 * h by omega,
        show Icc 1 (2 * h) = Ico 1 (2 * h + 1) by ext; simp, pair_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_Ico] at hk; dsimp [d]; rw [← hpdef]; set m := p - k with hm
      have : (k : ℚ) ≠ 0 := by norm_cast; omega
      have : (m : ℚ) ≠ 0 := by norm_cast; omega
      rw [show p = k + m by omega]; push_cast; field_simp; ring
    rw [hsum, mul_right_comm, mul_assoc,
      show (D : ℚ) = ∏ k ∈ s, (d k : ℚ) by dsimp [D]; rw [Nat.cast_prod], hS]
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have I {a x y : ℤ} (c : IsCoprime a y) : a ∣ x * y ↔ a ∣ x :=
    ⟨c.dvd_of_dvd_mul_right, (dvd_mul_of_dvd_left · _)⟩
  have hdiv : (p : ℤ) ^ 4 ∣ ((C : ℤ) - 1) * D - (p : ℤ) ^ 2 * (R * 2) := by
    have hAz : (C : ℤ) * D = ∏ k ∈ s, ((d k : ℤ) + 2 * (p : ℤ) ^ 2) := by exact_mod_cast hA
    have hB : ∏ k ∈ s, (d k : ℤ) = D := (Nat.cast_prod _ _).symm
    rw [show ((C : ℤ) - 1) * D - p ^ 2 * (R * 2) = C * D - D - 2 * p ^ 2 * R by ring, hAz, ← hB]
    exact (show (p : ℤ) ^ 4 ∣ (2 * (p : ℤ) ^ 2) ^ 2 from ⟨4, by ring⟩).trans hP
  have hc2 : IsCoprime ((p : ℤ) ^ 2) 2 := ⟨1, -2 * h * (h + 1), by push_cast [hpdef]; ring⟩
  have hkey : q.num * D = (p : ℤ) * R * q.den := by
    exact_mod_cast (by rw [← hH, ← Rat.mul_den_eq_num]; ring : (q.num : ℚ) * D = p * R * q.den)
  have hDq : (D : ℚ) ≠ 0 := by rw [hD]; positivity
  have hq : q = (((p : ℤ) * R : ℤ) : ℚ) / (D : ℤ) := (eq_div_iff hDq).2 (by exact_mod_cast hH)
  obtain ⟨t, ht⟩ : (q.den : ℤ) ∣ D := by
    have := Rat.den_dvd ((p : ℤ) * R) D; rwa [Rat.divInt_eq_div, ← hq] at this
  rw [Nat.ModEq.comm, Nat.modEq_iff_dvd, Nat.cast_one, Nat.cast_pow, ← I hcop.pow_left,
    dvd_iff_dvd_of_dvd_sub hdiv, show (p : ℤ) ^ 4 = p ^ 2 * p ^ 2 by ring,
    mul_dvd_mul_iff_left (pow_ne_zero 2 hp0), I hc2, Nat.cast_pow, ← I (hcop.pow_left (m := 3)), hkey,
    I (ht ▸ hcop).of_mul_right_left.pow_left, pow_succ' _ 2, mul_dvd_mul_iff_left hp0]
