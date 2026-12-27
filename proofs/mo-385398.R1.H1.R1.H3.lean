import OMAReductions.R_mo_385398_R1_H1_R1

-- Credit: @thematthewdunlop-cpu

/-!
Conjugation detects vanishing of the real part without any choice
of phase angle. For the standard primitive root, each nonzero label
then gives a chord of known argument. The quotient of the total
frequency by m records the number of extra half turns.
-/

namespace Mo385398Phase
open Finset
open scoped ComplexConjugate

theorem visible {m : ℕ} {ζ : ℂ} (hm : Odd m) (hζ : IsPrimitiveRoot ζ m)
    {ι : Type} [Fintype ι] (f : ι → Fin m)
    (hn : ∀ i, 0 < (f i).val) (hw : ¬ m ∣ ∑ i, (f i).val) :
    (∏ i, (1 - ζ^(f i).val)).re ≠ 0 := by
  let Y := ∏ i, (1 - ζ^(f i).val)
  let W := ∑ i, (f i).val
  have hu (i : ι) : ζ^(f i).val * conj (ζ^(f i).val) = 1 := by
    rw [Complex.mul_conj', norm_pow, hζ.norm'_eq_one (by obtain ⟨k,hk⟩ := hm; omega)]
    simp
  have hY : Y ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr fun h => (not_le.mpr (f i).isLt)
      (Nat.le_of_dvd (hn i) ((hζ.pow_eq_one_iff_dvd _).mp h.symm))
  have starY : ζ^W * conj Y = (-1 : ℂ)^Fintype.card ι * Y := by
    have hp (i : ι) : ζ^(f i).val * conj (1 - ζ^(f i).val) =
        (-1 : ℂ) * (1 - ζ^(f i).val) := by
      rw [map_sub, map_one, mul_sub, hu]
      ring
    unfold Y W
    rw [map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    simp_rw [hp, prod_mul_distrib, prod_const, card_univ]
  intro h
  change Y.re = 0 at h
  have negY : conj Y = -Y := by
    apply eq_neg_of_add_eq_zero_right
    simp [Complex.add_conj, h]
  rw [negY, mul_neg, ← neg_mul] at starY
  have e := mul_right_cancel₀ hY starY
  have sq : (ζ^W)^2 = 1 := by
    rw [← neg_sq, e, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  have one : ζ^W = 1 := by
    rcases sq_eq_one_iff.mp sq with one | neg
    · exact one
    · have hm' : (ζ^W)^m = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      rw [neg, hm.neg_one_pow] at hm'
      norm_num at hm'
  exact hw ((hζ.pow_eq_one_iff_dvd W).mp one)

end Mo385398Phase

namespace Mo385398Phase
open Finset
open scoped Real
noncomputable section

def root (m : ℕ) := Complex.exp (2 * ↑Real.pi * Complex.I / m)
def cis (x : ℝ) := Complex.exp (x * Complex.I)

lemma cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis, add_mul, Complex.exp_add]

lemma cis_neg_half : cis (-(Real.pi/2)) = -Complex.I := by
  unfold cis
  push_cast
  rw [← neg_div, Complex.exp_neg_pi_div_two_mul_I]

lemma chord (x : ℝ) :
    1 - cis (2*x) = (↑(2*Real.sin x) : ℂ) * cis (x - Real.pi/2) := by
  rw [sub_eq_add_neg x, cis_add, cis_neg_half, two_mul x, cis_add]
  push_cast
  rw [Complex.two_sin]
  unfold cis
  rw [neg_mul, Complex.exp_neg]
  have hi : Complex.exp (↑x * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  linear_combination (1 - Complex.exp (↑x * Complex.I) ^ 2) * Complex.I_mul_I

lemma chord_root {m : ℕ} (r : Fin m) (hr : 0 < r.val) :
    1 - root m ^ r.val = (↑‖1 - root m ^ r.val‖ : ℂ) *
      cis (Real.pi * r.val / m - Real.pi / 2) := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.lt_trans hr r.isLt
  have ex : root m ^ r.val = cis (2 * (Real.pi * r.val / m)) := by
    unfold root cis
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hx := Real.sin_pos_of_pos_of_lt_pi
    (show 0 < Real.pi * r.val / m by positivity)
    ((div_lt_iff₀ hm).mpr
      (mul_lt_mul_of_pos_left (by exact_mod_cast r.isLt) Real.pi_pos))
  rw [ex, chord, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.sin (Real.pi * r.val / m)),
    show ‖cis (Real.pi * r.val / m - Real.pi / 2)‖ = 1 from
      Complex.norm_exp_ofReal_mul_I _, mul_one]

end
end Mo385398Phase

namespace Mo385398Phase
open Finset
open scoped Real
noncomputable section
variable {ι : Type} [Fintype ι]

lemma cis_prod (f : ι → ℝ) : (∏ i, cis (f i)) = cis (∑ i, f i) := by
  unfold cis
  rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]

lemma angle {m : ℕ} (hm : Odd m) (f : ι → Fin m) (hn : ∀ i, 0 < (f i).val)
    (hw : ¬ m ∣ ∑ i, (f i).val) :
    let w := ∑ i, (f i).val
    let c := Real.cos (Real.pi * ↑(w % m) / m - ↑(Fintype.card ι) * (Real.pi/2))
    c ≠ 0 ∧ (∏ i, (1 - root m ^ (f i).val)).re =
      c * (-1 : ℝ)^(w / m) * ∏ i, ‖1 - root m ^ (f i).val‖ := by
  have mp : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  have mc : (0 : ℝ) < m := by exact_mod_cast mp
  let w := ∑ i, (f i).val
  let t := Real.pi * ↑(w % m) / m - ↑(Fintype.card ι) * (Real.pi/2)
  have hs : (∑ i, (Real.pi * (f i).val / m - Real.pi / 2)) =
      t + (w / m : ℕ) * Real.pi := by
    rw [sum_sub_distrib, ← sum_div, ← mul_sum, ← Nat.cast_sum, sum_const, card_univ, nsmul_eq_mul]
    have e : ((w % m : ℕ) : ℝ) + (m : ℝ) * ↑(w / m : ℕ) = (w : ℝ) := by
      exact_mod_cast Nat.mod_add_div w m
    change Real.pi * ↑w / (m : ℝ) - _ = _
    unfold t
    rw [← e]
    field_simp
    ring
  have he : (∏ i, (1 - root m ^ (f i).val)).re =
      Real.cos t * (-1 : ℝ)^(w / m) * ∏ i, ‖1 - root m ^ (f i).val‖ := by
    have prod_eq : (∏ i, (1 - root m ^ (f i).val)) =
        ∏ i, ((↑‖1 - root m ^ (f i).val‖ : ℂ) * cis (Real.pi * (f i).val / m - Real.pi/2)) :=
      prod_congr rfl (fun i _ => chord_root _ (hn i))
    rw [prod_eq, prod_mul_distrib, ← Complex.ofReal_prod, cis_prod, hs,
      Complex.re_ofReal_mul, cis, Complex.exp_ofReal_mul_I_re, Real.cos_add_nat_mul_pi]
    ring
  refine ⟨?_,he⟩
  intro hz
  apply visible hm (Complex.isPrimitiveRoot_exp m mp.ne') f hn hw
  change Real.cos t = 0 at hz
  rw [hz, zero_mul, zero_mul] at he
  exact he

end
end Mo385398Phase

theorem OMA.solution : OMA.R_mo_385398_R1_H1_R1.H3 := by
  intro m hm ι inst f hf hw
  exact Mo385398Phase.angle hm f hf hw
