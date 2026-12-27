-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2610_21462_R1

namespace OMA.P_arxiv_2610_21462_R1_H1

open OMA.S_arxiv_2610_21462 OMA.R_arxiv_2610_21462_R1

private lemma summable_ite_single (a : Lattice) (b : ℝ) :
    Summable (fun j : Lattice => if j = a then b else 0) :=
  summable_of_ne_finset_zero (s := {a}) fun j hj => if_neg (by simpa using hj)

private lemma summable_norm_mul_of_sq {u v : Lattice → ℂ}
    (hu : Summable (fun j => ‖u j‖ ^ 2)) (hv : Summable (fun j => ‖v j‖ ^ 2)) :
    Summable (fun j => ‖u j‖ * ‖v j‖) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun j => ?_) ((hu.add hv).mul_left (1 / 2 : ℝ))
  have h := sq_nonneg (‖u j‖ - ‖v j‖)
  nlinarith

private lemma summable_re_conj_mul_shift (e : Lattice ≃ Lattice)
    {u : Lattice → ℂ} (hu : Summable (fun j => ‖u j‖ ^ 2)) :
    Summable (fun j => (starRingEnd ℂ (u j) * u (e j)).re) := by
  have hue : Summable (fun j => ‖u (e j)‖ ^ 2) := (Equiv.summable_iff e).mpr hu
  have hprod : Summable (fun j => ‖u j‖ * ‖u (e j)‖) := summable_norm_mul_of_sq hu hue
  refine Summable.of_norm_bounded hprod fun j => ?_
  calc
    ‖(starRingEnd ℂ (u j) * u (e j)).re‖
        ≤ ‖starRingEnd ℂ (u j) * u (e j)‖ := Complex.abs_re_le_norm _
    _ = ‖u j‖ * ‖u (e j)‖ := by simp

private lemma simplicity_of_eval_ne_zero (B h k₁ k₂ E : ℝ) (u : Lattice → ℂ)
    (hu : IsEigenvector B h k₁ k₂ E u) (j₀ : Lattice)
    (hne : ∀ w : Lattice → ℂ, IsEigenvector B h k₁ k₂ E w → w j₀ ≠ 0) :
    ∀ v : Lattice → ℂ, IsEigenvector B h k₁ k₂ E v → ∃ c : ℂ, ∀ j, v j = c * u j := by
  intro v hv
  have hu0 : u j₀ ≠ 0 := hne u hu
  let c : ℂ := v j₀ / u j₀
  let w : Lattice → ℂ := fun j => v j - c * u j
  have hw_at : w j₀ = 0 := by
    simp only [w, c]
    rw [div_mul_cancel₀ _ hu0, sub_self]
  have hw2 : Summable (fun j : Lattice => ‖w j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
      ((hv.2.1.add (hu.2.1.mul_left (‖c‖ ^ 2))).mul_left 2)
    have htri : ‖v j - c * u j‖ ≤ ‖v j‖ + ‖c‖ * ‖u j‖ := by
      calc
        ‖v j - c * u j‖ ≤ ‖v j‖ + ‖c * u j‖ := norm_sub_le _ _
        _ = ‖v j‖ + ‖c‖ * ‖u j‖ := by rw [norm_mul]
    have hsq : 0 ≤ (‖v j‖ - ‖c‖ * ‖u j‖) ^ 2 := sq_nonneg _
    dsimp only [w]
    nlinarith [norm_nonneg (v j - c * u j)]
  have hw_eig : ∀ j : Lattice, fiber B h k₁ k₂ w j = (E : ℂ) * w j := fun ⟨m, n⟩ => by
    have hvj := hv.2.2 (m, n)
    have huj := hu.2.2 (m, n)
    simp only [fiber] at hvj huj ⊢
    dsimp only [w]
    have hlin :
        ((h ^ 2 * (((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) : ℝ) : ℂ) *
            (v (m, n) - c * u (m, n)) +
          ((v (m, n - 1) - c * u (m, n - 1)) + (v (m, n + 1) - c * u (m, n + 1)) +
            Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I) * (v (m - 1, n) - c * u (m - 1, n)) +
            (starRingEnd ℂ) (Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
              (v (m + 1, n) - c * u (m + 1, n))) / 2 =
        (((h ^ 2 * (((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) : ℝ) : ℂ) * v (m, n) +
          (v (m, n - 1) + v (m, n + 1) +
            Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I) * v (m - 1, n) +
            (starRingEnd ℂ) (Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
              v (m + 1, n)) / 2) -
        c * (((h ^ 2 * (((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) : ℝ) : ℂ) * u (m, n) +
          (u (m, n - 1) + u (m, n + 1) +
            Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I) * u (m - 1, n) +
            (starRingEnd ℂ) (Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
              u (m + 1, n)) / 2) := by
      ring
    rw [hlin, hvj, huj]
    ring
  have hw0 : w = 0 := by
    by_contra hwne
    exact hne w ⟨hwne, hw2, hw_eig⟩ hw_at
  refine ⟨c, fun j => ?_⟩
  have hj : w j = 0 := congrFun hw0 j
  exact sub_eq_zero.mp hj

section ZeroField

private def sgn (j : Lattice) : ℝ :=
  if Even (j.1 + j.2) then 1 else -1

private lemma even_add_one_iff (a : ℤ) : Even (a + 1) ↔ ¬ Even a := by
  constructor
  · rintro ⟨k, hk⟩ ⟨m, hm⟩
    omega
  · intro h
    by_cases hmod : a % 2 = 0
    · exact absurd ⟨a / 2, by omega⟩ h
    · exact ⟨a / 2 + 1, by omega⟩

private lemma sgn_mul_self (j : Lattice) : sgn j * sgn j = 1 := by
  unfold sgn
  split_ifs <;> norm_num

private lemma abs_sgn (j : Lattice) : |sgn j| = 1 := by
  unfold sgn
  split_ifs <;> norm_num

private lemma sgn_add_snd (m n : ℤ) : sgn (m, n + 1) = -sgn (m, n) := by
  unfold sgn
  have h : Even (m + (n + 1)) ↔ ¬ Even (m + n) := by
    rw [show m + (n + 1) = (m + n) + 1 by ring]
    exact even_add_one_iff (m + n)
  by_cases he : Even (m + n)
  · have hne : ¬ Even (m + (n + 1)) := by intro h'; exact (h.mp h') he
    simp [he, hne]
  · have he' : Even (m + (n + 1)) := h.mpr he
    simp [he, he']

private lemma sgn_sub_snd (m n : ℤ) : sgn (m, n - 1) = -sgn (m, n) := by
  have h := sgn_add_snd m (n - 1)
  rw [sub_add_cancel] at h
  linarith

private lemma sgn_add_fst (m n : ℤ) : sgn (m + 1, n) = -sgn (m, n) := by
  unfold sgn
  have h : Even (m + 1 + n) ↔ ¬ Even (m + n) := by
    rw [show m + 1 + n = (m + n) + 1 by ring]
    exact even_add_one_iff (m + n)
  by_cases he : Even (m + n)
  · have hne : ¬ Even (m + 1 + n) := by intro h'; exact (h.mp h') he
    simp [he, hne]
  · have he' : Even (m + 1 + n) := h.mpr he
    simp [he, he']

private lemma sgn_sub_fst (m n : ℤ) : sgn (m - 1, n) = -sgn (m, n) := by
  have h := sgn_add_fst (m - 1) n
  rw [sub_add_cancel] at h
  linarith

private lemma int_prop_of_step {P : ℤ → Prop} (h0 : P 0)
    (hpos : ∀ n : ℤ, P n → P (n + 1)) (hneg : ∀ n : ℤ, P n → P (n - 1)) (n : ℤ) : P n :=
  Int.induction_on n h0 (fun k hk => hpos (k : ℤ) hk) (fun k hk => hneg (-(k : ℤ)) hk)

private lemma neg_norm_mul_le_re_conj_mul (a b : ℂ) :
    -(‖a‖ * ‖b‖) ≤ (starRingEnd ℂ a * b).re := by
  have h : |(starRingEnd ℂ a * b).re| ≤ ‖a‖ * ‖b‖ := by
    calc
      |(starRingEnd ℂ a * b).re| = ‖(starRingEnd ℂ a * b).re‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖starRingEnd ℂ a * b‖ := Complex.abs_re_le_norm _
      _ = ‖a‖ * ‖b‖ := by simp
  exact (abs_le.mp h).1

private lemma eval_origin_ne_zero_of_B_zero (h k₁ k₂ E : ℝ) (hh : 0 < h)
    (u : Lattice → ℂ) (hu : IsEigenvector 0 h k₁ k₂ E u)
    (hmin : ∀ E' v, IsEigenvector 0 h k₁ k₂ E' v → E ≤ E')
    (w : Lattice → ℂ) (hw : IsEigenvector 0 h k₁ k₂ E w) :
    w (0, 0) ≠ 0 := by
  let V : Lattice → ℝ := fun j => h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2)
  let wpos : Lattice → ℂ := fun j => ((sgn j * ‖w j‖ : ℝ) : ℂ)
  have hwpos_norm : ∀ j : Lattice, ‖wpos j‖ = ‖w j‖ := fun j => by
    dsimp only [wpos]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_sgn, one_mul, abs_of_nonneg (norm_nonneg _)]
  have hwpos0 : wpos ≠ 0 := by
    intro h0
    apply hw.1
    ext j
    have hj : ‖wpos j‖ = 0 := by rw [congrFun h0 j, Pi.zero_apply, norm_zero]
    rw [hwpos_norm j, norm_eq_zero] at hj
    exact hj
  have hwpos2 : Summable (fun j : Lattice => ‖wpos j‖ ^ 2) :=
    hw.2.1.congr fun j => by rw [hwpos_norm j]
  have hwpos2_sum : ∑' j : Lattice, ‖wpos j‖ ^ 2 = ∑' j : Lattice, ‖w j‖ ^ 2 :=
    tsum_congr fun j => by rw [hwpos_norm j]
  obtain ⟨hwV, hwQ⟩ := eigenvector_energy_eq 0 h k₁ k₂ E w hw
  have hwposV : Summable (fun j : Lattice => V j * ‖wpos j‖ ^ 2) :=
    hwV.congr fun j => by rw [hwpos_norm j]
  have hwposV_sum : ∑' j : Lattice, V j * ‖wpos j‖ ^ 2 = ∑' j : Lattice, V j * ‖w j‖ ^ 2 :=
    tsum_congr fun j => by rw [hwpos_norm j]
  let eUp : Lattice ≃ Lattice :=
    { toFun := fun j => (j.1, j.2 + 1)
      invFun := fun j => (j.1, j.2 - 1)
      left_inv := fun ⟨m, n⟩ => by simp
      right_inv := fun ⟨m, n⟩ => by simp }
  let eRt : Lattice ≃ Lattice :=
    { toFun := fun j => (j.1 + 1, j.2)
      invFun := fun j => (j.1 - 1, j.2)
      left_inv := fun ⟨m, n⟩ => by simp
      right_inv := fun ⟨m, n⟩ => by simp }
  have hsUp_pos : Summable (fun j : Lattice => (starRingEnd ℂ (wpos j) * wpos (j.1, j.2 + 1)).re) :=
    summable_re_conj_mul_shift eUp hwpos2
  have hsUp_w : Summable (fun j : Lattice => (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) :=
    summable_re_conj_mul_shift eUp hw.2.1
  have hsRt_pos : Summable (fun j : Lattice => (starRingEnd ℂ (wpos j) * wpos (j.1 + 1, j.2)).re) :=
    summable_re_conj_mul_shift eRt hwpos2
  have hsRt_w : Summable (fun j : Lattice => (starRingEnd ℂ (w j) * w (j.1 + 1, j.2)).re) :=
    summable_re_conj_mul_shift eRt hw.2.1
  have hphase0 : ∀ n : ℤ,
      starRingEnd ℂ (Complex.exp (((0 * (n : ℝ) : ℝ) : ℂ) * Complex.I)) = 1 := fun n => by
    simp
  have hUp_le :
      (∑' j : Lattice, (starRingEnd ℂ (wpos j) * wpos (j.1, j.2 + 1)).re) ≤
        ∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re := by
    refine hsUp_pos.tsum_le_tsum (fun ⟨m, n⟩ => ?_) hsUp_w
    have hre : (starRingEnd ℂ (wpos (m, n)) * wpos (m, n + 1)).re =
        -(‖w (m, n)‖ * ‖w (m, n + 1)‖) := by
      simp only [wpos, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [sgn_add_snd m n]
      have hs := sgn_mul_self (m, n)
      calc
        sgn (m, n) * ‖w (m, n)‖ * (-sgn (m, n) * ‖w (m, n + 1)‖)
            = -(sgn (m, n) * sgn (m, n)) * (‖w (m, n)‖ * ‖w (m, n + 1)‖) := by ring
        _ = -(‖w (m, n)‖ * ‖w (m, n + 1)‖) := by rw [hs]; ring
    rw [hre]
    exact neg_norm_mul_le_re_conj_mul (w (m, n)) (w (m, n + 1))
  have hRt_le :
      (∑' j : Lattice, (starRingEnd ℂ (wpos j) * wpos (j.1 + 1, j.2)).re) ≤
        ∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1 + 1, j.2)).re := by
    refine hsRt_pos.tsum_le_tsum (fun ⟨m, n⟩ => ?_) hsRt_w
    have hre : (starRingEnd ℂ (wpos (m, n)) * wpos (m + 1, n)).re =
        -(‖w (m, n)‖ * ‖w (m + 1, n)‖) := by
      simp only [wpos, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [sgn_add_fst m n]
      have hs := sgn_mul_self (m, n)
      calc
        sgn (m, n) * ‖w (m, n)‖ * (-sgn (m, n) * ‖w (m + 1, n)‖)
            = -(sgn (m, n) * sgn (m, n)) * (‖w (m, n)‖ * ‖w (m + 1, n)‖) := by ring
        _ = -(‖w (m, n)‖ * ‖w (m + 1, n)‖) := by rw [hs]; ring
    rw [hre]
    exact neg_norm_mul_le_re_conj_mul (w (m, n)) (w (m + 1, n))
  have hlow := ground_energy_le 0 h k₁ k₂ E hh u hu hmin wpos hwpos2 hwposV
  have hRt_pos_eq :
      (∑' j : Lattice,
        (starRingEnd ℂ (wpos j) *
          (starRingEnd ℂ (Complex.exp (((0 * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
            wpos (j.1 + 1, j.2))).re) =
      ∑' j : Lattice, (starRingEnd ℂ (wpos j) * wpos (j.1 + 1, j.2)).re :=
    tsum_congr fun j => by rw [hphase0 j.2, one_mul]
  have hRt_w_eq :
      (∑' j : Lattice,
        (starRingEnd ℂ (w j) *
          (starRingEnd ℂ (Complex.exp (((0 * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
            w (j.1 + 1, j.2))).re) =
      ∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1 + 1, j.2)).re :=
    tsum_congr fun j => by rw [hphase0 j.2, one_mul]
  have hwpos_Q_eq :
      (∑' j : Lattice, V j * ‖wpos j‖ ^ 2) +
        (∑' j : Lattice, (starRingEnd ℂ (wpos j) * wpos (j.1, j.2 + 1)).re) +
        (∑' j : Lattice,
          (starRingEnd ℂ (wpos j) *
            (starRingEnd ℂ (Complex.exp (((0 * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
              wpos (j.1 + 1, j.2))).re) =
        E * ∑' j : Lattice, ‖wpos j‖ ^ 2 := by
    rw [hRt_pos_eq, hwpos2_sum] at hlow ⊢
    rw [hRt_w_eq] at hwQ
    dsimp only [V] at hwposV_sum ⊢
    linarith
  have hwpos_eig : IsEigenvector 0 h k₁ k₂ E wpos :=
    minimizer_is_eigenvector 0 h k₁ k₂ E hh u hu hmin wpos hwpos0 hwpos2 hwposV hwpos_Q_eq
  have hnbr_zero : ∀ m n : ℤ, ‖w (m, n)‖ = 0 →
      ‖w (m, n - 1)‖ = 0 ∧ ‖w (m, n + 1)‖ = 0 ∧ ‖w (m - 1, n)‖ = 0 ∧ ‖w (m + 1, n)‖ = 0 := by
    intro m n hmn
    have heq := congrArg (fun z => (((sgn (m, n) : ℝ) : ℂ) * z).re) (hwpos_eig.2.2 (m, n))
    simp only [fiber, zero_mul, Complex.ofReal_zero, Complex.exp_zero, map_one, one_mul,
      wpos] at heq
    rw [sgn_sub_snd, sgn_add_snd, sgn_sub_fst, sgn_add_fst] at heq
    have hre :
        (((sgn (m, n) : ℝ) : ℂ) *
          (((h ^ 2 * (((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) : ℝ) : ℂ) *
              ((sgn (m, n) * ‖w (m, n)‖ : ℝ) : ℂ) +
            (((-sgn (m, n) * ‖w (m, n - 1)‖ : ℝ) : ℂ) +
             ((-sgn (m, n) * ‖w (m, n + 1)‖ : ℝ) : ℂ) +
             ((-sgn (m, n) * ‖w (m - 1, n)‖ : ℝ) : ℂ) +
             ((-sgn (m, n) * ‖w (m + 1, n)‖ : ℝ) : ℂ)) / 2)).re =
        V (m, n) * (sgn (m, n) * sgn (m, n)) * ‖w (m, n)‖ -
          (sgn (m, n) * sgn (m, n)) *
            (‖w (m, n - 1)‖ + ‖w (m, n + 1)‖ + ‖w (m - 1, n)‖ + ‖w (m + 1, n)‖) / 2 := by
      simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_div, Complex.ofReal_re, V]
      ring
    have hre_rhs :
        (((sgn (m, n) : ℝ) : ℂ) * ((E : ℂ) * ((sgn (m, n) * ‖w (m, n)‖ : ℝ) : ℂ))).re =
        E * (sgn (m, n) * sgn (m, n)) * ‖w (m, n)‖ := by
      simp only [← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre, hre_rhs, sgn_mul_self, hmn] at heq
    have hsum0 : ‖w (m, n - 1)‖ + ‖w (m, n + 1)‖ + ‖w (m - 1, n)‖ + ‖w (m + 1, n)‖ = 0 := by
      linarith
    have h1 : 0 ≤ ‖w (m, n - 1)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖w (m, n + 1)‖ := norm_nonneg _
    have h3 : 0 ≤ ‖w (m - 1, n)‖ := norm_nonneg _
    have h4 : 0 ≤ ‖w (m + 1, n)‖ := norm_nonneg _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  intro hw00
  have h00 : ‖w (0, 0)‖ = 0 := by rw [hw00, norm_zero]
  have hcol : ∀ n : ℤ, ‖w (0, n)‖ = 0 :=
    int_prop_of_step h00
      (fun n hn => (hnbr_zero 0 n hn).2.1)
      (fun n hn => (hnbr_zero 0 n hn).1)
  have hall : ∀ m n : ℤ, ‖w (m, n)‖ = 0 := fun m n =>
    int_prop_of_step (hcol n)
      (fun k hk => (hnbr_zero k n hk).2.2.2)
      (fun k hk => (hnbr_zero k n hk).2.2.1) m
  apply hw.1
  ext ⟨m, n⟩
  exact norm_eq_zero.mp (hall m n)

end ZeroField

section StrongConfinement

private lemma ground_energy_lt_potential (B h k₁ k₂ E : ℝ) (hh : 0 < h)
    (u : Lattice → ℂ) (hu : IsEigenvector B h k₁ k₂ E u)
    (hmin : ∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E') (m₀ n₀ : ℤ) :
    E < h ^ 2 * (((m₀ : ℝ) - k₁) ^ 2 + ((n₀ : ℝ) - k₂) ^ 2) := by
  let V : Lattice → ℝ := fun j => h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2)
  let φ : ℤ → ℂ := fun n => Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let j₀ : Lattice := (m₀, n₀)
  let j₁ : Lattice := (m₀, n₀ + 1)
  have hjne : j₀ ≠ j₁ := by
    intro hEq
    have := (Prod.mk.inj hEq).2
    omega
  let D : ℝ := V j₁ - V j₀
  let t : ℝ := 1 / (2 * (|D| + 1))
  have htpos : 0 < t := by positivity
  let ψ : Lattice → ℂ := fun j =>
    if j = j₀ then 1 else if j = j₁ then ((-t : ℝ) : ℂ) else 0
  have hψ2_eq : ∀ j : Lattice,
      ‖ψ j‖ ^ 2 = (if j = j₀ then (1 : ℝ) else 0) + (if j = j₁ then t ^ 2 else 0) := fun j => by
    by_cases h0 : j = j₀
    · subst h0
      simp [ψ, hjne]
    · by_cases h1 : j = j₁
      · subst h1
        simp [ψ, h0]
      · simp [ψ, h0, h1]
  have hψ2 : Summable (fun j : Lattice => ‖ψ j‖ ^ 2) :=
    ((summable_ite_single j₀ (1 : ℝ)).add (summable_ite_single j₁ (t ^ 2))).congr
      fun j => (hψ2_eq j).symm
  have hψ2_sum : ∑' j : Lattice, ‖ψ j‖ ^ 2 = 1 + t ^ 2 := by
    rw [tsum_congr hψ2_eq,
      (summable_ite_single j₀ (1 : ℝ)).tsum_add (summable_ite_single j₁ (t ^ 2)),
      tsum_ite_eq, tsum_ite_eq]
  have hψV_eq : ∀ j : Lattice,
      V j * ‖ψ j‖ ^ 2 = (if j = j₀ then V j₀ else 0) + (if j = j₁ then V j₁ * t ^ 2 else 0) :=
    fun j => by
      by_cases h0 : j = j₀
      · subst h0
        simp [ψ, hjne]
      · by_cases h1 : j = j₁
        · subst h1
          simp [ψ, h0]
        · simp [ψ, h0, h1]
  have hψV : Summable (fun j : Lattice => V j * ‖ψ j‖ ^ 2) :=
    ((summable_ite_single j₀ (V j₀)).add (summable_ite_single j₁ (V j₁ * t ^ 2))).congr
      fun j => (hψV_eq j).symm
  have hψV_sum : ∑' j : Lattice, V j * ‖ψ j‖ ^ 2 = V j₀ + V j₁ * t ^ 2 := by
    rw [tsum_congr hψV_eq,
      (summable_ite_single j₀ (V j₀)).tsum_add (summable_ite_single j₁ (V j₁ * t ^ 2)),
      tsum_ite_eq, tsum_ite_eq]
  have hUp_eq : ∀ j : Lattice,
      (starRingEnd ℂ (ψ j) * ψ (j.1, j.2 + 1)).re = if j = j₀ then -t else 0 := fun ⟨m, n⟩ => by
    by_cases h0 : (m, n) = j₀
    · rcases Prod.mk.inj h0.symm with ⟨rfl, rfl⟩
      rw [if_pos rfl]
      have hne1 : (m₀, n₀ + 1) ≠ j₀ := hjne.symm
      have hψ0 : ψ (m₀, n₀) = 1 := if_pos rfl
      have hψ1 : ψ (m₀, n₀ + 1) = ((-t : ℝ) : ℂ) := by
        dsimp only [ψ]
        rw [if_neg hne1, if_pos rfl]
      rw [hψ0, hψ1]
      simp
    · rw [if_neg h0]
      by_cases h1 : (m, n) = j₁
      · rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
        have hne2 : (m₀, n₀ + 1 + 1) ≠ j₀ := by
          intro hEq; have := (Prod.mk.inj hEq).2; omega
        have hne3 : (m₀, n₀ + 1 + 1) ≠ j₁ := by
          intro hEq; have := (Prod.mk.inj hEq).2; omega
        have hψ2 : ψ (m₀, n₀ + 1 + 1) = 0 := by
          dsimp only [ψ]
          rw [if_neg hne2, if_neg hne3]
        rw [hψ2]
        simp
      · have hψ0 : ψ (m, n) = 0 := by
          dsimp only [ψ]
          rw [if_neg h0, if_neg h1]
        rw [hψ0]
        simp
  have hUp_sum : ∑' j : Lattice, (starRingEnd ℂ (ψ j) * ψ (j.1, j.2 + 1)).re = -t := by
    rw [tsum_congr hUp_eq, tsum_ite_eq]
  have hRt_eq : ∀ j : Lattice,
      (starRingEnd ℂ (ψ j) * (starRingEnd ℂ (φ j.2) * ψ (j.1 + 1, j.2))).re = 0 := fun ⟨m, n⟩ => by
    by_cases h0 : (m, n) = j₀
    · rcases Prod.mk.inj h0.symm with ⟨rfl, rfl⟩
      have hne0 : (m₀ + 1, n₀) ≠ j₀ := by intro hEq; have := (Prod.mk.inj hEq).1; omega
      have hne1 : (m₀ + 1, n₀) ≠ j₁ := by intro hEq; have := (Prod.mk.inj hEq).1; omega
      have hψr : ψ (m₀ + 1, n₀) = 0 := by
        dsimp only [ψ]
        rw [if_neg hne0, if_neg hne1]
      rw [hψr]
      simp
    · by_cases h1 : (m, n) = j₁
      · rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
        have hne0 : (m₀ + 1, n₀ + 1) ≠ j₀ := by intro hEq; have := (Prod.mk.inj hEq).1; omega
        have hne1 : (m₀ + 1, n₀ + 1) ≠ j₁ := by intro hEq; have := (Prod.mk.inj hEq).1; omega
        have hψr : ψ (m₀ + 1, n₀ + 1) = 0 := by
          dsimp only [ψ]
          rw [if_neg hne0, if_neg hne1]
        rw [hψr]
        simp
      · have hψ0 : ψ (m, n) = 0 := by
          dsimp only [ψ]
          rw [if_neg h0, if_neg h1]
        rw [hψ0]
        simp
  have hRt_sum :
      ∑' j : Lattice, (starRingEnd ℂ (ψ j) * (starRingEnd ℂ (φ j.2) * ψ (j.1 + 1, j.2))).re = 0 := by
    rw [tsum_congr hRt_eq, tsum_zero]
  have hlow := ground_energy_le B h k₁ k₂ E hh u hu hmin ψ hψ2 hψV
  change E * ∑' j : Lattice, ‖ψ j‖ ^ 2 ≤
      (∑' j : Lattice, V j * ‖ψ j‖ ^ 2) +
        (∑' j : Lattice, (starRingEnd ℂ (ψ j) * ψ (j.1, j.2 + 1)).re) +
        (∑' j : Lattice, (starRingEnd ℂ (ψ j) * (starRingEnd ℂ (φ j.2) * ψ (j.1 + 1, j.2))).re)
    at hlow
  rw [hψ2_sum, hψV_sum, hUp_sum, hRt_sum, add_zero] at hlow
  have hden : 0 < 2 * (|D| + 1) := by positivity
  have htD_lt : t * D < 1 / 2 := by
    have h1 : t * D ≤ t * |D| := mul_le_mul_of_nonneg_left (le_abs_self D) htpos.le
    have h2 : t * |D| < 1 / 2 := by
      dsimp only [t]
      rw [one_div_mul_eq_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hneg : t ^ 2 * D - t < 0 := by
    have : t ^ 2 * D - t = t * (t * D - 1) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg htpos (by linarith)
  have hcomb : V j₀ + V j₁ * t ^ 2 + -t = V j₀ * (1 + t ^ 2) + (t ^ 2 * D - t) := by
    dsimp only [D]
    ring
  have hlt_mul : E * (1 + t ^ 2) < V j₀ * (1 + t ^ 2) := by
    linarith [hlow, hneg, hcomb]
  have h1t : 0 < 1 + t ^ 2 := by positivity
  exact lt_of_mul_lt_mul_right hlt_mul h1t.le

private lemma eval_min_ne_zero_of_gap (B h k₁ k₂ E : ℝ) (hh : 0 < h)
    (u : Lattice → ℂ) (hu : IsEigenvector B h k₁ k₂ E u)
    (hmin : ∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E')
    (m₀ n₀ : ℤ)
    (hgap : ∀ m n : ℤ, (m, n) ≠ (m₀, n₀) →
      2 ≤ h ^ 2 * ((((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) -
        (((m₀ : ℝ) - k₁) ^ 2 + ((n₀ : ℝ) - k₂) ^ 2)))
    (w : Lattice → ℂ) (hw : IsEigenvector B h k₁ k₂ E w) :
    w (m₀, n₀) ≠ 0 := by
  let V : Lattice → ℝ := fun j => h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2)
  intro hw0
  obtain ⟨hwV, hwQ⟩ := eigenvector_energy_eq B h k₁ k₂ E w hw
  have hV_pt : ∀ j : Lattice, (V (m₀, n₀) + 2) * ‖w j‖ ^ 2 ≤ V j * ‖w j‖ ^ 2 := fun ⟨m, n⟩ => by
    by_cases hEq : (m, n) = (m₀, n₀)
    · rw [hEq, hw0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hg := hgap m n hEq
      have hle : V (m₀, n₀) + 2 ≤ V (m, n) := by
        dsimp only [V]
        linarith
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hV_sum : (V (m₀, n₀) + 2) * ∑' j : Lattice, ‖w j‖ ^ 2 ≤
      ∑' j : Lattice, V j * ‖w j‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (hw.2.1.mul_left (V (m₀, n₀) + 2)).tsum_le_tsum hV_pt hwV
  have hhop := hopping_re_ge B w hw.2.1
  have hEV : V (m₀, n₀) * ∑' j : Lattice, ‖w j‖ ^ 2 ≤ E * ∑' j : Lattice, ‖w j‖ ^ 2 := by
    rw [add_mul] at hV_sum
    dsimp only [V] at hV_sum ⊢
    linarith
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw.1
  have hpos : 0 < ∑' i : Lattice, ‖w i‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj)) (hw.2.1.le_tsum j fun _ _ => sq_nonneg _)
  have hle_E : V (m₀, n₀) ≤ E := le_of_mul_le_mul_right hEV hpos
  have hlt_V := ground_energy_lt_potential B h k₁ k₂ E hh u hu hmin m₀ n₀
  exact not_lt_of_ge hle_E hlt_V

end StrongConfinement

end OMA.P_arxiv_2610_21462_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_21462_R1.H1 := by
  intro B h _ _ hh k₁ k₂ hcase E u hu hmin
  rcases hcase with rfl | ⟨m₀, n₀, hgap⟩
  · exact OMA.P_arxiv_2610_21462_R1_H1.simplicity_of_eval_ne_zero 0 h k₁ k₂ E u hu (0, 0)
      (OMA.P_arxiv_2610_21462_R1_H1.eval_origin_ne_zero_of_B_zero h k₁ k₂ E hh u hu hmin)
  · exact OMA.P_arxiv_2610_21462_R1_H1.simplicity_of_eval_ne_zero B h k₁ k₂ E u hu (m₀, n₀)
      (OMA.P_arxiv_2610_21462_R1_H1.eval_min_ne_zero_of_gap B h k₁ k₂ E hh u hu hmin m₀ n₀ hgap)
