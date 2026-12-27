import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H2_R1

/-!
# One-step greedy parity flip and `a = 4` vs `a ≥ 6` split for even-numerator odd-greedy expansion

Refines `OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H2_R1.H2`
by proving unconditionally:
1. The greedy denominator `d = sInf {d | Odd d ∧ 1 / d ≤ x}` satisfies `Odd d`, `5 ≤ d`, and
   `x.num.natAbs * d < x.den + 2 * x.num.natAbs`.
2. The single odd-greedy step produces `step x = ((a * d - b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ)` with
   `a < a * d - b < 2 * a`, `Odd (b * d)`, and flips numerator parity: `Odd (a * d - b)`.
3. Splits the remaining even-numerator core into `a = 4` (`H1`) and `6 ≤ a` (`H2`).
-/

namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H2_R1_H2_R1

private lemma even_greedy_step_properties {x : ℚ} (hx0 : 0 < x) (hx3 : x < 1 / 3)
    (hb_odd : Odd x.den) (hnum : 2 < x.num) (ha_even : Even x.num.natAbs)
    (hgt : x.den + x.num.natAbs < x.num.natAbs * sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}) :
    let d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
    let a := x.num.natAbs
    let b := x.den
    Odd d ∧ 5 ≤ d ∧ a * d < b + 2 * a ∧ Odd (a * d - b) ∧ Odd (b * d) ∧
      x - 1 / (d : ℚ) = ((a * d - b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) := by
  set S : Set ℕ := {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
  set d : ℕ := sInf S
  set a : ℕ := x.num.natAbs
  set b : ℕ := x.den
  have ha_eq : (a : ℤ) = x.num := Int.natAbs_of_nonneg (by omega)
  have hb_pos : 0 < b := x.den_pos
  have hx_eq : x = (a : ℚ) / (b : ℚ) := by
    have h := (Rat.num_div_den x).symm
    rw [← ha_eq] at h
    simpa [b, Int.cast_natCast] using h
  have hS_ne : S.Nonempty := by
    refine ⟨2 * b + 1, ⟨b, by ring⟩, ?_⟩
    rw [hx_eq]
    have h1 : (0 : ℚ) < (2 * b + 1 : ℕ) := by positivity
    have h2 : (0 : ℚ) < b := by exact_mod_cast hb_pos
    rw [div_le_div_iff₀ h1 h2]
    have ha4 : 4 ≤ a := by obtain ⟨k, hk⟩ := ha_even; omega
    have : (b : ℚ) ≤ (a : ℚ) * (2 * b + 1 : ℕ) := by
      have ha4q : (4 : ℚ) ≤ a := by exact_mod_cast ha4
      push_cast
      nlinarith
    linarith
  have hd_mem : d ∈ S := Nat.sInf_mem hS_ne
  have hd_odd : Odd d := hd_mem.1
  have hd_le : 1 / (d : ℚ) ≤ x := hd_mem.2
  have hd_pos : 0 < d := by obtain ⟨k, hk⟩ := hd_odd; omega
  have hd5 : 5 ≤ d := by
    by_contra hlt
    have hd_le3 : d ≤ 3 := by obtain ⟨k, hk⟩ := hd_odd; omega
    have h3 : (1 : ℚ) / 3 ≤ 1 / (d : ℚ) := by
      have hdq : (0 : ℚ) < d := by exact_mod_cast hd_pos
      have hd3q : (d : ℚ) ≤ 3 := by exact_mod_cast hd_le3
      exact one_div_le_one_div_of_le hdq hd3q
    linarith
  have hd_hi : a * d < b + 2 * a := by
    have hdm2_odd : Odd (d - 2) := by
      obtain ⟨k, hk⟩ := hd_odd
      refine ⟨k - 1, ?_⟩; omega
    have hdm2_lt : d - 2 < d := by omega
    have hdm2_not : d - 2 ∉ S := fun hm => Nat.not_lt_of_ge (Nat.sInf_le hm) hdm2_lt
    have hlt_q : x < 1 / ((d - 2 : ℕ) : ℚ) := by
      by_contra hle
      push Not at hle
      exact hdm2_not ⟨hdm2_odd, hle⟩
    rw [hx_eq] at hlt_q
    have hdm2_pos : (0 : ℚ) < (d - 2 : ℕ) := by
      have : 0 < d - 2 := by omega
      exact_mod_cast this
    have hbq : (0 : ℚ) < b := by exact_mod_cast hb_pos
    rw [div_lt_div_iff₀ hbq hdm2_pos] at hlt_q
    have hnat : a * (d - 2) < b := by
      have hcast : ((a * (d - 2) : ℕ) : ℚ) < (b : ℚ) := by
        push_cast; linarith
      exact_mod_cast hcast
    have hsub : a * (d - 2) + 2 * a = a * d := by
      have : d = (d - 2) + 2 := by omega
      conv_rhs => rw [this]
      ring
    omega
  have ha'_odd : Odd (a * d - b) := by
    have had_even : Even (a * d) := ha_even.mul_right d
    obtain ⟨k₁, hk₁⟩ := had_even
    obtain ⟨k₂, hk₂⟩ := hb_odd
    refine ⟨k₁ - k₂ - 1, ?_⟩
    omega
  have hbd_odd : Odd (b * d) := hb_odd.mul hd_odd
  have hstep_eq : x - 1 / (d : ℚ) = ((a * d - b : ℕ) : ℚ) / ((b * d : ℕ) : ℚ) := by
    rw [hx_eq]
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hble : b ≤ a * d := by omega
    rw [Nat.cast_sub hble, Nat.cast_mul, Nat.cast_mul]
    field_simp
  exact ⟨hd_odd, hd5, hd_hi, ha'_odd, hbd_odd, hstep_eq⟩

/-- Even-numerator case `a = 4`, with the one-step greedy parity flip and bounds established. -/
def H1 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1 / 3 → Odd x.den → x.num = 4 →
    let d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
    Odd d ∧ 5 ≤ d ∧ x.den + 4 < 4 * d ∧ 4 * d < x.den + 8 ∧
    Odd (4 * d - x.den) ∧ Odd (x.den * d) ∧ Nat.Coprime x.den d ∧
    step x = ((4 * d - x.den : ℕ) : ℚ) / ((x.den * d : ℕ) : ℚ) →
    ∃ k : ℕ, ((step^[k]) x).num.natAbs < 4

/-- Higher even-numerator case (`6 ≤ a`, `Even a`), with the one-step greedy parity flip established. -/
def H2 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1 / 3 → Odd x.den → 6 ≤ x.num.natAbs → Even x.num.natAbs →
    let d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
    Odd d ∧ 5 ≤ d ∧ x.den + x.num.natAbs < x.num.natAbs * d ∧
    x.num.natAbs * d < x.den + 2 * x.num.natAbs ∧
    Odd (x.num.natAbs * d - x.den) ∧ Odd (x.den * d) ∧ Nat.Coprime x.den d ∧
    step x = ((x.num.natAbs * d - x.den : ℕ) : ℚ) / ((x.den * d : ℕ) : ℚ) →
    ∃ k : ℕ, ((step^[k]) x).num.natAbs < x.num.natAbs

theorem main : H1 → H2 →
    OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H2_R1.H2 := by
  intro h4 h6 x hx0 hx3 hb_odd hnum ha_even _ hgt hcop
  change x.den + x.num.natAbs < x.num.natAbs * sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} at hgt
  change Nat.Coprime x.den (sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}) at hcop
  obtain ⟨hd_odd, hd5, hd_hi, ha'_odd, hbd_odd, hstep_eq⟩ :=
    even_greedy_step_properties hx0 hx3 hb_odd hnum ha_even hgt
  by_cases hnum4 : x.num = 4
  · have ha4 : x.num.natAbs = 4 := by omega
    rw [ha4] at hgt hd_hi ha'_odd hstep_eq ⊢
    exact h4 x hx0 hx3 hb_odd hnum4 ⟨hd_odd, hd5, hgt, hd_hi, ha'_odd, hbd_odd, hcop, hstep_eq⟩
  · have ha6 : 6 ≤ x.num.natAbs := by
      obtain ⟨k, hk⟩ := ha_even
      omega
    exact h6 x hx0 hx3 hb_odd ha6 ha_even ⟨hd_odd, hd5, hgt, hd_hi, ha'_odd, hbd_odd, hcop, hstep_eq⟩

end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H2_R1_H2_R1
