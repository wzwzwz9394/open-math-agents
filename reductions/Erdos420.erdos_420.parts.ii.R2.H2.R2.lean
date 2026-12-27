import OMAReductions.R_Erdos420_erdos_420_parts_ii_R2

/-!
# Reduced-Fraction (`Coprime a b`), Dyadic Precision (`2^r`), and Integer (`b = 1`) vs. Non-Integer (`2 ≤ b`) Split for `Erdos420.erdos_420.parts.ii.R2.H2`

Unconditionally proves:
1. **GCD reduction**: dividing `(a, b)` by `g = Nat.gcd a b > 0` cancels `g` identically from
   `|τ((n + ⌊log n⌋)!) * b - a * τ(n!)| < b * τ(n!) / (k + 1)`, reducing to `Nat.Coprime a b`.
2. **Dyadic precision monotonicity**: since `k + 1 ≤ 2 ^ (k + 1)` and `0 ≤ |...|`, dyadic
   multipliers `2 ^ r` (`1 ≤ r`) suffice for all `k : ℕ`.

Splits the integer-approximation core `OMA.R_Erdos420_erdos_420_parts_ii_R2.H2` cleanly into:
- `H1`: integer targets `a ≥ 2` (`b = 1`, `2 ^ r * |τ((n + ⌊log n⌋)!) - a * τ(n!)| < τ(n!)`);
- `H2`: proper reduced rational targets `2 ≤ b < a`, `Nat.Coprime a b`.
-/

namespace OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R2

open scoped ArithmeticFunction.sigma

/-- Integer targets (`b = 1`, `2 ≤ a`) at dyadic precision `2 ^ r` (`1 ≤ r`). -/
def H1 : Prop :=
  ∀ a r : ℕ, 2 ≤ a → 1 ≤ r → ∃ n : ℕ,
    ((2 ^ r : ℕ) : ℤ) *
        |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) -
          a * ((σ 0 n.factorial : ℕ) : ℤ)| <
      ((σ 0 n.factorial : ℕ) : ℤ)

/-- Proper reduced rational targets (`2 ≤ b < a`, `Nat.Coprime a b`) at dyadic precision `2 ^ r`
(`1 ≤ r`). -/
def H2 : Prop :=
  ∀ a b r : ℕ, 2 ≤ b → b < a → Nat.Coprime a b → 1 ≤ r → ∃ n : ℕ,
    ((2 ^ r : ℕ) : ℤ) *
        |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * b -
          a * ((σ 0 n.factorial : ℕ) : ℤ)| <
      b * ((σ 0 n.factorial : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_ii_R2.H2 := by
  intro hint hfrac a b k hb hba
  set g : ℕ := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  set a' : ℕ := a / g
  set b' : ℕ := b / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hb'_pos : 0 < b' :=
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg_pos
  have hba' : b' < a' := by nlinarith
  have hcop : Nat.Coprime a' b' := by
    have h := Nat.coprime_div_gcd_div_gcd hg_pos
    simpa [g, a', b'] using h
  have hreduced :
      ∃ n : ℕ,
        ((2 ^ (k + 1) : ℕ) : ℤ) *
            |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * b' -
              a' * ((σ 0 n.factorial : ℕ) : ℤ)| <
          b' * ((σ 0 n.factorial : ℕ) : ℤ) := by
    by_cases hb1 : b' = 1
    · rw [hb1]
      obtain ⟨n, hn⟩ := hint a' (k + 1) (by omega) (by omega)
      refine ⟨n, ?_⟩
      simpa [Nat.cast_one, mul_one, one_mul] using hn
    · exact hfrac a' b' (k + 1) (by omega) hba' hcop (by omega)
  obtain ⟨n, hn⟩ := hreduced
  refine ⟨n, ?_⟩
  have hk_le : ((k : ℤ) + 1) ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hstep :
      ((k : ℤ) + 1) *
          |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * b' -
            a' * ((σ 0 n.factorial : ℕ) : ℤ)| <
        b' * ((σ 0 n.factorial : ℕ) : ℤ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)) hn
  have hgZ_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
  have hmul := mul_lt_mul_of_pos_left hstep hgZ_pos
  have haZ : (a : ℤ) = (g : ℤ) * (a' : ℤ) := by exact_mod_cast ha_eq
  have hbZ : (b : ℤ) = (g : ℤ) * (b' : ℤ) := by exact_mod_cast hb_eq
  have habs :
      (g : ℤ) * |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * (b' : ℤ) -
          (a' : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ)| =
        |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * (b : ℤ) -
          (a : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ)| := by
    rw [haZ, hbZ, show
        ((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * ((g : ℤ) * (b' : ℤ)) -
          (g : ℤ) * (a' : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ) =
        (g : ℤ) * (((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * (b' : ℤ) -
          (a' : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ)) by ring,
      abs_mul, abs_of_pos hgZ_pos]
  rw [← habs, hbZ]
  linarith [hmul, show
      (g : ℤ) * (((k : ℤ) + 1) *
        |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * (b' : ℤ) -
          (a' : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ)|) =
      ((k : ℤ) + 1) * ((g : ℤ) *
        |((σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℕ) : ℤ) * (b' : ℤ) -
          (a' : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ)|) by ring,
    show (g : ℤ) * ((b' : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ)) =
      (g : ℤ) * (b' : ℤ) * ((σ 0 n.factorial : ℕ) : ℤ) by ring]

end OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R2
