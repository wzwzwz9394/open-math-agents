import OMAReductions.R_mo_389960_R1_H2_R1

/-
# Proof of `mo-389960.R1.H2.R1.H1` via Fermat's two-square theorem and cubic pairs

1. Proves the Fermat-Euler sum-of-two-squares theorem from `Nat.Prime.sq_add_sq` and the
   Brahmagupta-Fibonacci identity: if every prime `p ≡ 3 (mod 4)` divides `k` to an even power,
   then `k = u^2 + v^2` for some `u, v : ℕ`.
2. Even-center family: setting `a = m + u`, `b = m - u`, `c = 3*m + v`, `d = 3*m - v` with
   `u ≤ v` and `u^2 + v^2 = k ≤ 2*m^2` yields `3*(a^3 + b^3) + (c^3 + d^3) = 6*(10*m^3 + 3*m*k)`.
3. Odd-center family: for `k = x^2 + y^2 ≡ 1 (mod 4)` with `k ≤ s^2` and odd `s ≥ 3`,
   `u = |x - y|` and `v = x + y` are both odd with `u^2 + v^2 = 2*k ≤ 2*s^2`, so
   `a = (s + u)/2`, `b = (s - u)/2`, `c = (3*s + v)/2`, `d = (3*s - v)/2` satisfy
   `2*(3*(a^3 + b^3) + (c^3 + d^3)) = 3*(5*s^3 + 3*s*k)`, hence exact equality of quotients
   by `6` and `4`.
4. Shifted cubic-quadratic families: `a = m + u`, `b = m - u` paired with `(c, d)` in
   `{(1, 0), (2, 0), (2, 2), (3, 0), (3, 2)}` yields `m^3 + 3*m*u^2 + r` for `r ∈ {0, 1, 2, 4, 5}`.
-/

namespace OMA.P_mo_389960_R1_H2_R1_H1

open OMA.R_mo_389960_R1_H2_R1

private lemma sq_add_sq_mul {a b u v : ℕ} :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
  by_cases h : a * v ≤ b * u
  · refine ⟨a * u + b * v, b * u - a * v, ?_⟩
    zify [h]
    ring
  · have h' : b * u ≤ a * v := by omega
    refine ⟨a * u + b * v, a * v - b * u, ?_⟩
    zify [h']
    ring

private lemma exists_sq_add_sq_of_even_fact (k : ℕ)
    (hfact : ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (k.factorization p)) :
    ∃ u v : ℕ, u ^ 2 + v ^ 2 = k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k'
    · exact ⟨0, 0, by norm_num⟩
    · exact ⟨1, 0, by norm_num⟩
    · set n := k' + 2
      have hn2 : 2 ≤ n := by omega
      have hn0 : n ≠ 0 := by omega
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpn : p ∣ n := Nat.minFac_dvd n
      by_cases hmod : p % 4 = 3
      · have hev : Even (n.factorization p) := hfact p hp hmod
        have hpos : 0 < n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp hn0 hpn
        have h2le : 2 ≤ n.factorization p := by
          rcases hev with ⟨t, ht⟩
          omega
        have hp2dvd : p ^ 2 ∣ n :=
          (pow_dvd_pow p h2le).trans (Nat.ordProj_dvd n p)
        set m := n / p ^ 2
        have hmul : p ^ 2 * m = n := Nat.mul_div_cancel' hp2dvd
        have hm0 : m ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmul; omega
        have hp2_gt : 1 < p ^ 2 := by
          have := hp.two_le
          nlinarith
        have hmlt : m < n := by nlinarith
        have hmfact : ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q) := by
          intro q hq hqmod
          have htot := hfact q hq hqmod
          rw [← hmul, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
            Nat.Prime.factorization_pow hp, Finsupp.single_apply] at htot
          split_ifs at htot
          · rcases htot with ⟨t, ht⟩
            exact ⟨t - 1, by omega⟩
          · simpa using htot
        obtain ⟨u, v, huv⟩ := ih m hmlt hmfact
        refine ⟨p * u, p * v, ?_⟩
        calc
          (p * u) ^ 2 + (p * v) ^ 2 = p ^ 2 * (u ^ 2 + v ^ 2) := by ring
          _ = p ^ 2 * m := by rw [huv]
          _ = n := hmul
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) hmod
        set m := n / p
        have hmul : p * m = n := Nat.mul_div_cancel' hpn
        have hm0 : m ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmul; omega
        have hmlt : m < n := by
          have := hp.two_le
          nlinarith
        have hmfact : ∀ q : ℕ, q.Prime → q % 4 = 3 → Even (m.factorization q) := by
          intro q hq hqmod
          have htot := hfact q hq hqmod
          have hqp : p ≠ q := by intro heq; subst heq; exact hmod hqmod
          rw [← hmul, Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply,
            hp.factorization, Finsupp.single_eq_of_ne hqp.symm, zero_add] at htot
          exact htot
        obtain ⟨u, v, huv⟩ := ih m hmlt hmfact
        obtain ⟨x, y, hxy⟩ := sq_add_sq_mul (a := a) (b := b) (u := u) (v := v)
        exact ⟨x, y, by rw [hxy, hab, huv, hmul]⟩

private lemma sym_cube_add (m u : ℕ) (hu : u ≤ m) :
    (m + u) ^ 3 + (m - u) ^ 3 = 2 * m ^ 3 + 6 * m * u ^ 2 := by
  zify [hu]
  ring

private lemma odd_sum_cube_add (s u a b : ℕ) (ha : 2 * a = s + u) (hb : 2 * b = s - u)
    (hu : u ≤ s) :
    4 * (a ^ 3 + b ^ 3) = s ^ 3 + 3 * s * u ^ 2 := by
  have h1 : (2 * a : ℤ) = (s : ℤ) + (u : ℤ) := by exact_mod_cast ha
  have h2 : (2 * b : ℤ) = (s : ℤ) - (u : ℤ) := by
    have : (2 * b : ℤ) = ((s - u : ℕ) : ℤ) := by exact_mod_cast hb
    rw [Nat.cast_sub hu] at this
    exact this
  have h3 : (8 * (a ^ 3 + b ^ 3) : ℤ) = 2 * ((s : ℤ) ^ 3 + 3 * (s : ℤ) * (u : ℤ) ^ 2) := by
    linear_combination (4 * (a : ℤ) ^ 2 + 2 * (a : ℤ) * ((s : ℤ) + (u : ℤ)) +
      ((s : ℤ) + (u : ℤ)) ^ 2) * h1 +
      (4 * (b : ℤ) ^ 2 + 2 * (b : ℤ) * ((s : ℤ) - (u : ℤ)) +
      ((s : ℤ) - (u : ℤ)) ^ 2) * h2
  have h4 : (4 * (a ^ 3 + b ^ 3) : ℤ) = (s : ℤ) ^ 3 + 3 * (s : ℤ) * (u : ℤ) ^ 2 := by linarith
  exact_mod_cast h4

private lemma main_aux : OMA.R_mo_389960_R1_H2_R1.H1 := by
  intro n _ hcases
  rcases hcases with ⟨m, k, hm, hk, hfact, rfl⟩ | ⟨s, k, hs, hsodd, hk4, hk, hfact, rfl⟩ |
    ⟨m, u, hm, hu, hr⟩
  · -- Case 1: Even-center Fermat two-square family
    obtain ⟨u0, v0, huv0⟩ := exists_sq_add_sq_of_even_fact k hfact
    obtain ⟨u, v, huv, hulev⟩ : ∃ u v : ℕ, u ^ 2 + v ^ 2 = k ∧ u ≤ v := by
      by_cases h : u0 ≤ v0
      · exact ⟨u0, v0, huv0, h⟩
      · exact ⟨v0, u0, by linarith, by omega⟩
    have hu_le : u ≤ m := by
      have : u ^ 2 ≤ m ^ 2 := by nlinarith
      nlinarith
    have hv_le : v ≤ 3 * m := by
      have : v ^ 2 ≤ (3 * m) ^ 2 := by nlinarith
      nlinarith
    refine ⟨m + u, m - u, 3 * m + v, 3 * m - v, by omega, by omega, ?_⟩
    rw [sym_cube_add m u hu_le, sym_cube_add (3 * m) v hv_le]
    have hnum : 3 * (2 * m ^ 3 + 6 * m * u ^ 2) + (2 * (3 * m) ^ 3 + 6 * (3 * m) * v ^ 2) =
        6 * (10 * m ^ 3 + 3 * m * k) := by
      rw [← huv]; ring
    rw [hnum, Nat.mul_div_cancel_left _ (by decide)]
  · -- Case 2: Odd-center Fermat two-square family
    obtain ⟨x, y, hxy⟩ := exists_sq_add_sq_of_even_fact k hfact
    set u := if x ≤ y then y - x else x - y
    set v := x + y
    have huv_sq : u ^ 2 + v ^ 2 = 2 * k := by
      rw [← hxy]
      by_cases h : x ≤ y
      · simp only [u, v, if_pos h]
        zify [h]; ring
      · have h' : y ≤ x := by omega
        simp only [u, v, if_neg h]
        zify [h']; ring
    have huv_le : u ≤ v := by
      by_cases h : x ≤ y <;> simp only [u, v, h, ↓reduceIte] <;> omega
    have hu_le : u ≤ s := by
      have : u ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith
    have hv_le : v ≤ 3 * s := by
      have : v ^ 2 ≤ (3 * s) ^ 2 := by nlinarith
      nlinarith
    have hxy_par : (x + y) % 2 = 1 := by
      have h1 : (x ^ 2 + y ^ 2) % 4 = 1 := by rw [hxy]; exact hk4
      have hx2 : x ^ 2 % 2 = x % 2 := by
        have : x % 2 = 0 ∨ x % 2 = 1 := by omega
        rcases this with h | h <;> rw [pow_two, Nat.mul_mod, h] <;> decide
      have hy2 : y ^ 2 % 2 = y % 2 := by
        have : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases this with h | h <;> rw [pow_two, Nat.mul_mod, h] <;> decide
      omega
    have hv_odd : v % 2 = 1 := hxy_par
    have hu_odd : u % 2 = 1 := by
      by_cases h : x ≤ y <;> simp only [u, h, ↓reduceIte] <;> omega
    have hs_odd : s % 2 = 1 := Nat.odd_iff.mp hsodd
    set a := (s + u) / 2
    set b := (s - u) / 2
    set c := (3 * s + v) / 2
    set d := (3 * s - v) / 2
    have ha2 : 2 * a = s + u := by omega
    have hb2 : 2 * b = s - u := by omega
    have hc2 : 2 * c = 3 * s + v := by omega
    have hd2 : 2 * d = 3 * s - v := by omega
    refine ⟨a, b, c, d, by omega, by omega, ?_⟩
    have hcab := odd_sum_cube_add s u a b ha2 hb2 hu_le
    have hccd := odd_sum_cube_add (3 * s) v c d hc2 hd2 hv_le
    have h4 : 4 * (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) =
        6 * (5 * s ^ 3 + 3 * s * k) := by
      have hlin : 4 * (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) =
          3 * (4 * (a ^ 3 + b ^ 3)) + 4 * (c ^ 3 + d ^ 3) := by ring
      rw [hlin, hcab, hccd]
      nlinarith [huv_sq]
    omega
  · -- Case 3: Shifted cubic-quadratic families
    have hbase : 3 * ((m + u) ^ 3 + (m - u) ^ 3) = 6 * (m ^ 3 + 3 * m * u ^ 2) := by
      rw [sym_cube_add m u hu]; ring
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · refine ⟨m + u, m - u, 1, 0, by omega, by omega, ?_⟩
      rw [hbase]; omega
    · refine ⟨m + u, m - u, 2, 0, by omega, by omega, ?_⟩
      rw [hbase]; omega
    · refine ⟨m + u, m - u, 2, 2, by omega, by omega, ?_⟩
      rw [hbase]; omega
    · refine ⟨m + u, m - u, 3, 0, by omega, by omega, ?_⟩
      rw [hbase]; omega
    · refine ⟨m + u, m - u, 3, 2, by omega, by omega, ?_⟩
      rw [hbase]; omega

end OMA.P_mo_389960_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_389960_R1_H2_R1.H1 :=
  OMA.P_mo_389960_R1_H2_R1_H1.main_aux
