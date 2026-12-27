import OMAStatements.S_mo_161736
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.RingHoms

namespace OMA.S_mo_161736.Proof

private lemma padic_norm_zpow_p (p : ℕ) [Fact p.Prime] (k : ℤ) :
    ‖(p : ℚ_[p]) ^ k‖ = (p : ℝ) ^ (-k) := by
  rw [norm_zpow, Padic.norm_p, zpow_neg, inv_zpow]

private lemma padic_norm_unit_part (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    ‖x * (p : ℚ_[p]) ^ (-x.valuation)‖ = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, padic_norm_zpow_p, neg_neg,
    ← zpow_add₀ hp_pos.ne']
  simp

private lemma toZMod_eq_zero_iff_norm_lt_one (p : ℕ) [Fact p.Prime] (u : ℤ_[p]) :
    PadicInt.toZMod u = 0 ↔ ‖u‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]

private lemma exists_sqrt_unit_of_isSquare_toZMod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (u : ℤ_[p]) (hnorm : ‖u‖ = 1) (hsq : IsSquare (PadicInt.toZMod u)) :
    ∃ z : ℤ_[p], z * z = u := by
  rcases hsq with ⟨r, hr⟩
  have hu_ne : PadicInt.toZMod u ≠ 0 := by
    intro h0
    have hlt : ‖u‖ < 1 := (toZMod_eq_zero_iff_norm_lt_one p u).mp h0
    linarith
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact hu_ne hr
  let a : ℤ_[p] := (r.val : ℤ_[p])
  have ha_res : PadicInt.toZMod a = r := by
    simp [a]
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 - Polynomial.C u
  have hFeval : F.eval a = a ^ 2 - u := by
    simp [F]
  have hFeval_res : PadicInt.toZMod (F.eval a) = 0 := by
    rw [hFeval, map_sub, map_pow, ha_res, sq, ← hr, sub_self]
  have hFeval_lt : ‖F.eval a‖ < 1 := (toZMod_eq_zero_iff_norm_lt_one p _).mp hFeval_res
  have hFderiv : F.derivative.eval a = 2 * a := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_C,
      Polynomial.derivative_X]
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hprime : p.Prime := Fact.out
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge2 : 2 ≤ p := hprime.two_le
    omega
  have hderiv_res : PadicInt.toZMod (F.derivative.eval a) ≠ 0 := by
    rw [hFderiv, map_mul, map_ofNat, ha_res]
    exact mul_ne_zero h2_ne hr_ne
  have hderiv_norm : ‖F.derivative.eval a‖ = 1 := by
    have hle : ‖F.derivative.eval a‖ ≤ 1 := PadicInt.norm_le_one _
    have hnot_lt : ¬ ‖F.derivative.eval a‖ < 1 := by
      intro hlt
      exact hderiv_res ((toZMod_eq_zero_iff_norm_lt_one p _).mpr hlt)
    linarith
  have hcond : ‖F.eval a‖ < ‖F.derivative.eval a‖ ^ 2 := by
    rw [hderiv_norm, one_pow]
    exact hFeval_lt
  obtain ⟨z, hz, _, _⟩ := hensels_lemma hcond
  refine ⟨z, ?_⟩
  have hzeq : z ^ 2 - u = 0 := by simpa [F] using hz
  have : z ^ 2 = u := sub_eq_zero.mp hzeq
  simpa [sq] using this

end OMA.S_mo_161736.Proof

theorem OMA.solution : type_of% @OMA.S_mo_161736.main := by
  intro p _ hp x hx
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨y, hy⟩
    have hy_ne : y ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hy
      exact hx hy
    have hval : x.valuation = y.valuation + y.valuation := by
      rw [hy, Padic.valuation_mul hy_ne hy_ne]
    have heven : Even x.valuation := ⟨y.valuation, hval⟩
    let v : ℤ_[p] := ⟨y * (p : ℚ_[p]) ^ (-y.valuation),
      le_of_eq (OMA.S_mo_161736.Proof.padic_norm_unit_part p hy_ne)⟩
    refine ⟨heven, v * v, ?_, ?_⟩
    · change (v : ℚ_[p]) * (v : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-x.valuation)
      change (y * (p : ℚ_[p]) ^ (-y.valuation)) * (y * (p : ℚ_[p]) ^ (-y.valuation)) =
        x * (p : ℚ_[p]) ^ (-x.valuation)
      calc
        (y * (p : ℚ_[p]) ^ (-y.valuation)) * (y * (p : ℚ_[p]) ^ (-y.valuation))
            = (y * y) * ((p : ℚ_[p]) ^ (-y.valuation) * (p : ℚ_[p]) ^ (-y.valuation)) := by ring
        _ = x * (p : ℚ_[p]) ^ (-y.valuation + -y.valuation) := by
              rw [← hy, ← zpow_add₀ hp_ne]
        _ = x * (p : ℚ_[p]) ^ (-x.valuation) := by
              congr 2; omega
    · exact ⟨PadicInt.toZMod v, by rw [map_mul]⟩
  · rintro ⟨⟨k, hk⟩, u, hu, hsq⟩
    have hnorm : ‖u‖ = 1 := by
      change ‖(u : ℚ_[p])‖ = 1
      rw [hu]
      exact OMA.S_mo_161736.Proof.padic_norm_unit_part p hx
    obtain ⟨z, hz⟩ := OMA.S_mo_161736.Proof.exists_sqrt_unit_of_isSquare_toZMod p hp u hnorm hsq
    refine ⟨(z : ℚ_[p]) * (p : ℚ_[p]) ^ k, ?_⟩
    have hzu : (z : ℚ_[p]) * (z : ℚ_[p]) = (u : ℚ_[p]) := by
      rw [← PadicInt.coe_mul, hz]
    calc
      x = x * (p : ℚ_[p]) ^ (-x.valuation) * (p : ℚ_[p]) ^ x.valuation := by
            rw [mul_assoc, ← zpow_add₀ hp_ne]
            simp
      _ = (u : ℚ_[p]) * (p : ℚ_[p]) ^ (k + k) := by rw [← hu, hk]
      _ = ((z : ℚ_[p]) * (z : ℚ_[p])) * ((p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ k) := by
            rw [← hzu, zpow_add₀ hp_ne]
      _ = ((z : ℚ_[p]) * (p : ℚ_[p]) ^ k) * ((z : ℚ_[p]) * (p : ℚ_[p]) ^ k) := by ring
