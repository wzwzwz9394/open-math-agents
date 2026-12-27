-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2610_21462

namespace OMA.R_arxiv_2610_21462_R1

open Filter Topology
open scoped BigOperators

/-- Simplicity of the lowest eigenvalue of the Bloch fiber in two infinite families:
(A) zero magnetic field `B = 0` for all `h > 0` and all `k₁, k₂ : ℝ`;
(B) strong confinement / unique potential minimum for all `0 ≤ B < π`, all `h > 0`,
and all `k₁, k₂ : ℝ` where some lattice site `(m₀, n₀)` lies at least `2` below
every other site in the harmonic potential `h ^ 2 * ((m - k₁) ^ 2 + (n - k₂) ^ 2)`. -/
def H1 : Prop :=
  ∀ B h : ℝ, 0 ≤ B → B < Real.pi → 0 < h →
    ∀ k₁ k₂ : ℝ,
      (B = 0 ∨
        ∃ m₀ n₀ : ℤ, ∀ m n : ℤ, (m, n) ≠ (m₀, n₀) →
          2 ≤ h ^ 2 * ((((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) -
            (((m₀ : ℝ) - k₁) ^ 2 + ((n₀ : ℝ) - k₂) ^ 2))) →
      ∀ (E : ℝ) (u : OMA.S_arxiv_2610_21462.Lattice → ℂ),
        OMA.S_arxiv_2610_21462.IsEigenvector B h k₁ k₂ E u →
        (∀ E' v, OMA.S_arxiv_2610_21462.IsEigenvector B h k₁ k₂ E' v → E ≤ E') →
        ∀ v, OMA.S_arxiv_2610_21462.IsEigenvector B h k₁ k₂ E v →
          ∃ c : ℂ, ∀ j, v j = c * u j

/-- Remaining open core: simplicity of the lowest eigenvalue for nonzero magnetic
field `0 < B < π` outside the strong-confinement unique-minimum regime. -/
def H2 : Prop :=
  ∀ B h : ℝ, 0 < B → B < Real.pi → 0 < h →
    ∀ k₁ k₂ : ℝ,
      (¬ ∃ m₀ n₀ : ℤ, ∀ m n : ℤ, (m, n) ≠ (m₀, n₀) →
          2 ≤ h ^ 2 * ((((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) -
            (((m₀ : ℝ) - k₁) ^ 2 + ((n₀ : ℝ) - k₂) ^ 2))) →
      ∀ (E : ℝ) (u : OMA.S_arxiv_2610_21462.Lattice → ℂ),
        OMA.S_arxiv_2610_21462.IsEigenvector B h k₁ k₂ E u →
        (∀ E' v, OMA.S_arxiv_2610_21462.IsEigenvector B h k₁ k₂ E' v → E ≤ E') →
        ∀ v, OMA.S_arxiv_2610_21462.IsEigenvector B h k₁ k₂ E v →
          ∃ c : ℂ, ∀ j, v j = c * u j

open OMA.S_arxiv_2610_21462

private lemma mul_le_weighted_sq (a b δ : ℝ) (hδ : 0 < δ) :
    a * b ≤ (1 / (4 * δ)) * a ^ 2 + δ * b ^ 2 := by
  have hsq : 0 ≤ (a - 2 * δ * b) ^ 2 := sq_nonneg _
  have h4δ : 0 < 4 * δ := by linarith
  have hmul : 4 * δ * (a * b) ≤ a ^ 2 + 4 * δ * (δ * b ^ 2) := by nlinarith
  have hdiv : a * b ≤ (a ^ 2 + 4 * δ * (δ * b ^ 2)) / (4 * δ) :=
    (le_div_iff₀' h4δ).mpr hmul
  calc
    a * b ≤ (a ^ 2 + 4 * δ * (δ * b ^ 2)) / (4 * δ) := hdiv
    _ = (1 / (4 * δ)) * a ^ 2 + δ * b ^ 2 := by field_simp [hδ.ne']

private lemma conj_mul_re_symm (a b : ℂ) :
    (starRingEnd ℂ a * b).re = (starRingEnd ℂ b * a).re := by
  simp [Complex.mul_re]
  ring

private lemma conj_mul_phase_re_symm (a b p : ℂ) :
    (starRingEnd ℂ a * (starRingEnd ℂ p * b)).re = (starRingEnd ℂ b * (p * a)).re := by
  have h : starRingEnd ℂ (starRingEnd ℂ a * (starRingEnd ℂ p * b)) =
      starRingEnd ℂ b * (p * a) := by
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [← h, Complex.conj_re]

private lemma norm_sq_add_smul (z α : ℂ) (t : ℝ) :
    ‖z + (t : ℂ) * α‖ ^ 2 =
      ‖z‖ ^ 2 + 2 * t * (starRingEnd ℂ α * z).re + t ^ 2 * ‖α‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma phase_norm_eq_one (B : ℝ) (n : ℤ) :
    ‖Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I (B * (n : ℝ))

private lemma summable_norm_mul_of_sq {u v : Lattice → ℂ}
    (hu : Summable (fun j => ‖u j‖ ^ 2)) (hv : Summable (fun j => ‖v j‖ ^ 2)) :
    Summable (fun j => ‖u j‖ * ‖v j‖) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun j => ?_) ((hu.add hv).mul_left (1 / 2 : ℝ))
  have h := sq_nonneg (‖u j‖ - ‖v j‖)
  nlinarith

private lemma summable_ite_single (a : Lattice) (b : ℝ) :
    Summable (fun j : Lattice => if j = a then b else 0) :=
  summable_of_ne_finset_zero (s := {a}) fun j hj => if_neg (by simpa using hj)

private lemma summable_re_conj_mul_shift (e : Lattice ≃ Lattice) (ψ : Lattice → ℂ)
    (hψ : ∀ j, ‖ψ j‖ = 1) {u : Lattice → ℂ} (hu : Summable (fun j => ‖u j‖ ^ 2)) :
    Summable (fun j => (starRingEnd ℂ (u j) * (ψ j * u (e j))).re) := by
  have hue : Summable (fun j => ‖u (e j)‖ ^ 2) := (Equiv.summable_iff e).mpr hu
  have hprod : Summable (fun j => ‖u j‖ * ‖u (e j)‖) := summable_norm_mul_of_sq hu hue
  refine Summable.of_norm_bounded hprod fun j => ?_
  calc
    ‖(starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖
        ≤ ‖starRingEnd ℂ (u j) * (ψ j * u (e j))‖ := Complex.abs_re_le_norm _
    _ = ‖u j‖ * ‖u (e j)‖ := by simp [hψ j]

private lemma abs_tsum_re_conj_mul_shift_le (e : Lattice ≃ Lattice) (ψ : Lattice → ℂ)
    (hψ : ∀ j, ‖ψ j‖ = 1) {u : Lattice → ℂ} (hu : Summable (fun j => ‖u j‖ ^ 2)) :
    |∑' j, (starRingEnd ℂ (u j) * (ψ j * u (e j))).re| ≤ ∑' j, ‖u j‖ ^ 2 := by
  have hue : Summable (fun j => ‖u (e j)‖ ^ 2) := (Equiv.summable_iff e).mpr hu
  have hhalf : Summable (fun j => (1 / 2 : ℝ) * (‖u j‖ ^ 2 + ‖u (e j)‖ ^ 2)) :=
    (hu.add hue).mul_left (1 / 2)
  have hbound : ∀ j, ‖(starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖ ≤
      (1 / 2 : ℝ) * (‖u j‖ ^ 2 + ‖u (e j)‖ ^ 2) := fun j => by
    have h1 : ‖(starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖ ≤ ‖u j‖ * ‖u (e j)‖ := by
      calc
        ‖(starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖
            ≤ ‖starRingEnd ℂ (u j) * (ψ j * u (e j))‖ := Complex.abs_re_le_norm _
        _ = ‖u j‖ * ‖u (e j)‖ := by simp [hψ j]
    have h2 : 0 ≤ (‖u j‖ - ‖u (e j)‖) ^ 2 := sq_nonneg _
    nlinarith
  have hsum_norm : Summable (fun j => ‖(starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hhalf
  calc
    |∑' j, (starRingEnd ℂ (u j) * (ψ j * u (e j))).re|
        = ‖∑' j, (starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j, ‖(starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j, (1 / 2 : ℝ) * (‖u j‖ ^ 2 + ‖u (e j)‖ ^ 2) :=
          hsum_norm.tsum_le_tsum hbound hhalf
    _ = (1 / 2 : ℝ) * ((∑' j, ‖u j‖ ^ 2) + ∑' j, ‖u (e j)‖ ^ 2) := by
          rw [tsum_mul_left, hu.tsum_add hue]
    _ = ∑' j, ‖u j‖ ^ 2 := by
          rw [Equiv.tsum_eq e (fun j => ‖u j‖ ^ 2)]
          ring

private lemma abs_tsum_re_conj_mul_shift_sub_le (e : Lattice ≃ Lattice) (ψ : Lattice → ℂ)
    (hψ : ∀ j, ‖ψ j‖ = 1) {w u : Lattice → ℂ}
    (hw : Summable (fun j => ‖w j‖ ^ 2)) (hu : Summable (fun j => ‖u j‖ ^ 2))
    {δ : ℝ} (hδ : 0 < δ) :
    |(∑' j, (starRingEnd ℂ (w j) * (ψ j * w (e j))).re) -
      (∑' j, (starRingEnd ℂ (u j) * (ψ j * u (e j))).re)| ≤
      (1 / (2 * δ)) * (∑' j, ‖w j - u j‖ ^ 2) +
        δ * ((∑' j, ‖w j‖ ^ 2) + ∑' j, ‖u j‖ ^ 2) := by
  have hsw := summable_re_conj_mul_shift e ψ hψ hw
  have hsu := summable_re_conj_mul_shift e ψ hψ hu
  have hdiff : Summable (fun j => ‖w j - u j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_) ((hw.add hu).mul_left 2)
    have htri : ‖w j - u j‖ ≤ ‖w j‖ + ‖u j‖ := norm_sub_le (w j) (u j)
    have hsq : 0 ≤ (‖w j‖ - ‖u j‖) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (w j - u j)]
  have hwe : Summable (fun j => ‖w (e j)‖ ^ 2) := (Equiv.summable_iff e).mpr hw
  have hdiffe : Summable (fun j => ‖w (e j) - u (e j)‖ ^ 2) := (Equiv.summable_iff e).mpr hdiff
  have hrhs_summ : Summable (fun j =>
      ((1 / (4 * δ)) * ‖w j - u j‖ ^ 2 + δ * ‖w (e j)‖ ^ 2) +
      ((1 / (4 * δ)) * ‖w (e j) - u (e j)‖ ^ 2 + δ * ‖u j‖ ^ 2)) :=
    ((hdiff.mul_left _).add (hwe.mul_left _)).add ((hdiffe.mul_left _).add (hu.mul_left _))
  have hpt : ∀ j,
      ‖(starRingEnd ℂ (w j) * (ψ j * w (e j))).re -
        (starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖ ≤
      ((1 / (4 * δ)) * ‖w j - u j‖ ^ 2 + δ * ‖w (e j)‖ ^ 2) +
      ((1 / (4 * δ)) * ‖w (e j) - u (e j)‖ ^ 2 + δ * ‖u j‖ ^ 2) := fun j => by
    have hsplit :
        (starRingEnd ℂ (w j) * (ψ j * w (e j))).re -
          (starRingEnd ℂ (u j) * (ψ j * u (e j))).re =
        (starRingEnd ℂ (w j - u j) * (ψ j * w (e j)) +
          starRingEnd ℂ (u j) * (ψ j * (w (e j) - u (e j)))).re := by
      rw [Complex.add_re, map_sub]
      simp [sub_mul, mul_sub]
    rw [hsplit]
    have h1 : ‖(starRingEnd ℂ (w j - u j) * (ψ j * w (e j)) +
          starRingEnd ℂ (u j) * (ψ j * (w (e j) - u (e j)))).re‖ ≤
        ‖w j - u j‖ * ‖w (e j)‖ + ‖u j‖ * ‖w (e j) - u (e j)‖ := by
      calc
        ‖(starRingEnd ℂ (w j - u j) * (ψ j * w (e j)) +
              starRingEnd ℂ (u j) * (ψ j * (w (e j) - u (e j)))).re‖
            ≤ ‖starRingEnd ℂ (w j - u j) * (ψ j * w (e j)) +
                starRingEnd ℂ (u j) * (ψ j * (w (e j) - u (e j)))‖ := Complex.abs_re_le_norm _
        _ ≤ ‖starRingEnd ℂ (w j - u j) * (ψ j * w (e j))‖ +
              ‖starRingEnd ℂ (u j) * (ψ j * (w (e j) - u (e j)))‖ := norm_add_le _ _
        _ = ‖w j - u j‖ * ‖w (e j)‖ + ‖u j‖ * ‖w (e j) - u (e j)‖ := by
              rw [norm_mul, norm_mul, norm_mul, norm_mul,
                Complex.norm_conj, Complex.norm_conj, hψ j, one_mul, one_mul]
    have h2 := mul_le_weighted_sq ‖w j - u j‖ ‖w (e j)‖ δ hδ
    have h3 := mul_le_weighted_sq ‖w (e j) - u (e j)‖ ‖u j‖ δ hδ
    linarith
  have hnorm_summ : Summable (fun j =>
      ‖(starRingEnd ℂ (w j) * (ψ j * w (e j))).re -
        (starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hrhs_summ
  rw [← hsw.tsum_sub hsu]
  calc
    |∑' j, ((starRingEnd ℂ (w j) * (ψ j * w (e j))).re -
        (starRingEnd ℂ (u j) * (ψ j * u (e j))).re)|
        = ‖∑' j, ((starRingEnd ℂ (w j) * (ψ j * w (e j))).re -
            (starRingEnd ℂ (u j) * (ψ j * u (e j))).re)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j, ‖(starRingEnd ℂ (w j) * (ψ j * w (e j))).re -
          (starRingEnd ℂ (u j) * (ψ j * u (e j))).re‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' j, (((1 / (4 * δ)) * ‖w j - u j‖ ^ 2 + δ * ‖w (e j)‖ ^ 2) +
          ((1 / (4 * δ)) * ‖w (e j) - u (e j)‖ ^ 2 + δ * ‖u j‖ ^ 2)) :=
          hnorm_summ.tsum_le_tsum hpt hrhs_summ
    _ = ((1 / (4 * δ)) * (∑' j, ‖w j - u j‖ ^ 2) + δ * (∑' j, ‖w (e j)‖ ^ 2)) +
          ((1 / (4 * δ)) * (∑' j, ‖w (e j) - u (e j)‖ ^ 2) + δ * (∑' j, ‖u j‖ ^ 2)) := by
          rw [((hdiff.mul_left _).add (hwe.mul_left _)).tsum_add
            ((hdiffe.mul_left _).add (hu.mul_left _)),
            (hdiff.mul_left _).tsum_add (hwe.mul_left _),
            (hdiffe.mul_left _).tsum_add (hu.mul_left _),
            tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    _ = (1 / (2 * δ)) * (∑' j, ‖w j - u j‖ ^ 2) +
          δ * ((∑' j, ‖w j‖ ^ 2) + ∑' j, ‖u j‖ ^ 2) := by
          rw [Equiv.tsum_eq e (fun j => ‖w j‖ ^ 2),
            Equiv.tsum_eq e (fun j => ‖w j - u j‖ ^ 2)]
          field_simp [hδ.ne']
          ring

/-- Lower bound `-2 * ‖w‖₂²` on the hopping quadratic form for every `w ∈ ℓ²(ℤ²)`. -/
lemma hopping_re_ge (B : ℝ) (w : Lattice → ℂ) (hw2 : Summable (fun j : Lattice => ‖w j‖ ^ 2)) :
    -(2 * ∑' j : Lattice, ‖w j‖ ^ 2) ≤
      (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) +
      (∑' j : Lattice,
        (starRingEnd ℂ (w j) *
          (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
            w (j.1 + 1, j.2))).re) := by
  let eV : Lattice ≃ Lattice :=
    { toFun := fun j => (j.1, j.2 + 1)
      invFun := fun j => (j.1, j.2 - 1)
      left_inv := fun ⟨m, n⟩ => by simp
      right_inv := fun ⟨m, n⟩ => by simp }
  let eH : Lattice ≃ Lattice :=
    { toFun := fun j => (j.1 + 1, j.2)
      invFun := fun j => (j.1 - 1, j.2)
      left_inv := fun ⟨m, n⟩ => by simp
      right_inv := fun ⟨m, n⟩ => by simp }
  have h1 := abs_tsum_re_conj_mul_shift_le eV (fun _ => (1 : ℂ)) (fun _ => by simp) hw2
  have h2 := abs_tsum_re_conj_mul_shift_le eH
    (fun j => starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)))
    (fun j => by rw [Complex.norm_conj, phase_norm_eq_one]) hw2
  simp only [eV, eH, Equiv.coe_fn_mk, one_mul] at h1 h2
  have h1' := (abs_le.mp h1).1
  have h2' := (abs_le.mp h2).1
  linarith

private lemma potential_nonneg (h k₁ k₂ : ℝ) (j : Lattice) :
    0 ≤ h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) :=
  mul_nonneg (sq_nonneg h) (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma potential_coercive (h k₁ k₂ : ℝ) (hh : 0 < h) (M : ℝ) :
    {j : Lattice | h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) ≤ M}.Finite := by
  let R : ℝ := max 1 (M / h ^ 2)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRM : M / h ^ 2 ≤ R := le_max_right _ _
  have hfin : (Set.Icc ⌊k₁ - R⌋ ⌈k₁ + R⌉ ×ˢ Set.Icc ⌊k₂ - R⌋ ⌈k₂ + R⌉).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine hfin.subset fun j hj => ?_
  change h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) ≤ M at hj
  have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh
  have hsum : ((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2 ≤ R :=
    le_trans ((le_div_iff₀' hh2).mpr hj) hRM
  have h1sq : ((j.1 : ℝ) - k₁) ^ 2 ≤ R := by linarith [sq_nonneg ((j.2 : ℝ) - k₂)]
  have h2sq : ((j.2 : ℝ) - k₂) ^ 2 ≤ R := by linarith [sq_nonneg ((j.1 : ℝ) - k₁)]
  have habs : ∀ x : ℝ, x ^ 2 ≤ R → |x| ≤ R := fun x hx => by
    by_cases hle : |x| ≤ 1
    · exact le_trans hle hR1
    · push Not at hle
      have hsq : |x| ≤ |x| ^ 2 := by nlinarith
      rw [sq_abs] at hsq
      exact le_trans hsq hx
  have hx1 := abs_le.mp (habs ((j.1 : ℝ) - k₁) h1sq)
  have hx2 := abs_le.mp (habs ((j.2 : ℝ) - k₂) h2sq)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Int.floor_le_iff.mpr (by linarith)
  · exact Int.le_ceil_iff.mpr (by linarith)
  · exact Int.floor_le_iff.mpr (by linarith)
  · exact Int.le_ceil_iff.mpr (by linarith)

/-- Every eigenvector `u` of `fiber B h k₁ k₂` with eigenvalue `E` has finite potential
energy and satisfies the Rayleigh-Ritz identity `Q(u) = E * ‖u‖₂²`. -/
lemma eigenvector_energy_eq (B h k₁ k₂ E : ℝ) (u : Lattice → ℂ)
    (hu : IsEigenvector B h k₁ k₂ E u) :
    Summable (fun j : Lattice =>
        h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2) ∧
      (∑' j : Lattice,
          h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2) +
        (∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) +
        (∑' j : Lattice,
          (starRingEnd ℂ (u j) *
            (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
              u (j.1 + 1, j.2))).re) =
        E * ∑' j : Lattice, ‖u j‖ ^ 2 := by
  rcases hu with ⟨_, hu2, heig⟩
  let eUp : Lattice ≃ Lattice :=
    { toFun := fun j => (j.1, j.2 + 1)
      invFun := fun j => (j.1, j.2 - 1)
      left_inv := fun ⟨m, n⟩ => by simp
      right_inv := fun ⟨m, n⟩ => by simp }
  let eDn : Lattice ≃ Lattice := eUp.symm
  let eRt : Lattice ≃ Lattice :=
    { toFun := fun j => (j.1 + 1, j.2)
      invFun := fun j => (j.1 - 1, j.2)
      left_inv := fun ⟨m, n⟩ => by simp
      right_inv := fun ⟨m, n⟩ => by simp }
  let eLt : Lattice ≃ Lattice := eRt.symm
  have hsUp : Summable (fun j : Lattice => (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) := by
    simpa [eUp] using summable_re_conj_mul_shift eUp (fun _ => 1) (fun _ => by simp) hu2
  have hsDn : Summable (fun j : Lattice => (starRingEnd ℂ (u j) * u (j.1, j.2 - 1)).re) := by
    simpa [eDn, eUp] using summable_re_conj_mul_shift eDn (fun _ => 1) (fun _ => by simp) hu2
  have hsRt : Summable (fun j : Lattice =>
      (starRingEnd ℂ (u j) *
        (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
          u (j.1 + 1, j.2))).re) := by
    simpa [eRt] using summable_re_conj_mul_shift eRt
      (fun j => starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)))
      (fun j => by rw [Complex.norm_conj, phase_norm_eq_one]) hu2
  have hsLt : Summable (fun j : Lattice =>
      (starRingEnd ℂ (u j) *
        (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I) *
          u (j.1 - 1, j.2))).re) := by
    simpa [eLt, eRt] using summable_re_conj_mul_shift eLt
      (fun j => Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I))
      (fun j => phase_norm_eq_one B j.2) hu2
  have hpt : ∀ j : Lattice,
      h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2 =
        E * ‖u j‖ ^ 2 -
          ((starRingEnd ℂ (u j) * u (j.1, j.2 - 1)).re +
           (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re +
           (starRingEnd ℂ (u j) *
             (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I) * u (j.1 - 1, j.2))).re +
           (starRingEnd ℂ (u j) *
             (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
               u (j.1 + 1, j.2))).re) / 2 := fun j => by
    have hj := congrArg (fun z => (starRingEnd ℂ (u j) * z).re) (heig j)
    rcases j with ⟨m, n⟩
    simp only [fiber] at hj
    have hnorm : ∀ r : ℝ, (starRingEnd ℂ (u (m, n)) * ((r : ℂ) * u (m, n))).re =
        r * ‖u (m, n)‖ ^ 2 := fun r => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.mul_im]
      ring
    have hmul_add :
        (starRingEnd ℂ (u (m, n)) *
          (((h ^ 2 * (((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) : ℝ) : ℂ) * u (m, n) +
            (u (m, n - 1) + u (m, n + 1) +
              Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I) * u (m - 1, n) +
              (starRingEnd ℂ) (Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
                u (m + 1, n)) / 2)).re =
        h ^ 2 * (((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) * ‖u (m, n)‖ ^ 2 +
          ((starRingEnd ℂ (u (m, n)) * u (m, n - 1)).re +
           (starRingEnd ℂ (u (m, n)) * u (m, n + 1)).re +
           (starRingEnd ℂ (u (m, n)) *
             (Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I) * u (m - 1, n))).re +
           (starRingEnd ℂ (u (m, n)) *
             (starRingEnd ℂ (Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)) *
               u (m + 1, n))).re) / 2 := by
      rw [mul_add, Complex.add_re, hnorm, ← mul_div_assoc, Complex.div_ofNat_re]
      simp only [mul_add, Complex.add_re]
    rw [hmul_add, hnorm] at hj
    linarith
  have hsHop : Summable (fun j : Lattice =>
      ((starRingEnd ℂ (u j) * u (j.1, j.2 - 1)).re +
       (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re +
       (starRingEnd ℂ (u j) *
         (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I) * u (j.1 - 1, j.2))).re +
       (starRingEnd ℂ (u j) *
         (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
           u (j.1 + 1, j.2))).re) / 2) :=
    (((hsDn.add hsUp).add hsLt).add hsRt).div_const 2
  have hsV : Summable (fun j : Lattice =>
      h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2) := by
    refine ((hu2.mul_left E).sub hsHop).congr fun j => (hpt j).symm
  refine ⟨hsV, ?_⟩
  have htsum_eq : (∑' j : Lattice,
      h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2) =
      E * (∑' j : Lattice, ‖u j‖ ^ 2) -
        ((∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 - 1)).re) +
         (∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) +
         (∑' j : Lattice,
           (starRingEnd ℂ (u j) *
             (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I) * u (j.1 - 1, j.2))).re) +
         (∑' j : Lattice,
           (starRingEnd ℂ (u j) *
             (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
               u (j.1 + 1, j.2))).re)) / 2 := by
    rw [tsum_congr hpt, (hu2.mul_left E).tsum_sub hsHop, tsum_mul_left, tsum_div_const,
      ((hsDn.add hsUp).add hsLt).tsum_add hsRt, (hsDn.add hsUp).tsum_add hsLt, hsDn.tsum_add hsUp]
  have hDnUp :
      (∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 - 1)).re) =
        ∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re := by
    rw [← Equiv.tsum_eq eUp (fun j : Lattice => (starRingEnd ℂ (u j) * u (j.1, j.2 - 1)).re)]
    refine tsum_congr fun ⟨m, n⟩ => ?_
    simp only [eUp, Equiv.coe_fn_mk, add_sub_cancel_right]
    exact conj_mul_re_symm (u (m, n + 1)) (u (m, n))
  have hLtRt :
      (∑' j : Lattice,
          (starRingEnd ℂ (u j) *
            (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I) * u (j.1 - 1, j.2))).re) =
        ∑' j : Lattice,
          (starRingEnd ℂ (u j) *
            (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
              u (j.1 + 1, j.2))).re := by
    rw [← Equiv.tsum_eq eRt (fun j : Lattice =>
      (starRingEnd ℂ (u j) *
        (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I) * u (j.1 - 1, j.2))).re)]
    refine tsum_congr fun ⟨m, n⟩ => ?_
    simp only [eRt, Equiv.coe_fn_mk, add_sub_cancel_right]
    exact (conj_mul_phase_re_symm (u (m, n)) (u (m + 1, n))
      (Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I))).symm
  rw [hDnUp, hLtRt] at htsum_eq
  linarith

private lemma quad_nonneg_linear_zero (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * a) :
    b = 0 := by
  by_contra hb
  let c : ℝ := |a| + 1
  have hc : 0 < c := by positivity
  have hca : a ≤ c := by linarith [le_abs_self a]
  have ht := h (-b / c)
  have hcalc : 2 * (-b / c) * b + (-b / c) ^ 2 * a =
      (b ^ 2 / c ^ 2) * (a - 2 * c) := by
    field_simp [hc.ne']
    ring
  rw [hcalc] at ht
  have hb2 : 0 < b ^ 2 / c ^ 2 := div_pos (sq_pos_of_ne_zero hb) (sq_pos_of_pos hc)
  have hneg : a - 2 * c < 0 := by linarith
  nlinarith

private lemma first_variation_eigenvector (B h k₁ k₂ E : ℝ) (u : Lattice → ℂ)
    (hu0 : u ≠ 0)
    (hu2 : Summable (fun j : Lattice => ‖u j‖ ^ 2))
    (huV : Summable (fun j : Lattice =>
      h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2))
    (hmin : ∀ w : Lattice → ℂ,
      Summable (fun j : Lattice => ‖w j‖ ^ 2) →
      Summable (fun j : Lattice =>
        h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2) →
      E * ∑' j : Lattice, ‖w j‖ ^ 2 ≤
        (∑' j : Lattice,
            h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2) +
          (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) +
          (∑' j : Lattice,
            (starRingEnd ℂ (w j) *
              (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
                w (j.1 + 1, j.2))).re))
    (heq :
      (∑' j : Lattice,
          h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2) +
        (∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) +
        (∑' j : Lattice,
          (starRingEnd ℂ (u j) *
            (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
              u (j.1 + 1, j.2))).re) =
        E * ∑' j : Lattice, ‖u j‖ ^ 2) :
    IsEigenvector B h k₁ k₂ E u := by
  refine ⟨hu0, hu2, fun j₀ => ?_⟩
  rcases j₀ with ⟨m₀, n₀⟩
  let V : Lattice → ℝ := fun j => h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2)
  let φ : ℤ → ℂ := fun n => Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let α : ℂ := fiber B h k₁ k₂ u (m₀, n₀) - (E : ℂ) * u (m₀, n₀)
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
  have hsuUp : Summable (fun j : Lattice => (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) := by
    simpa [eUp] using summable_re_conj_mul_shift eUp (fun _ => 1) (fun _ => by simp) hu2
  have hsuRt : Summable (fun j : Lattice =>
      (starRingEnd ℂ (u j) * (starRingEnd ℂ (φ j.2) * u (j.1 + 1, j.2))).re) := by
    simpa [eRt, φ] using summable_re_conj_mul_shift eRt
      (fun j => starRingEnd ℂ (φ j.2))
      (fun j => by rw [Complex.norm_conj]; exact phase_norm_eq_one B j.2) hu2
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * t * (starRingEnd ℂ α * α).re + t ^ 2 * ((V (m₀, n₀) - E) * ‖α‖ ^ 2) := fun t => by
    let w : Lattice → ℂ := fun j => u j + if j = (m₀, n₀) then (t : ℂ) * α else 0
    have hw_ne : ∀ j, j ≠ (m₀, n₀) → w j = u j := fun j hj => by simp [w, hj]
    have hw_at : w (m₀, n₀) = u (m₀, n₀) + (t : ℂ) * α := by simp [w]
    have hw2_diff : ∀ j : Lattice,
        ‖w j‖ ^ 2 - ‖u j‖ ^ 2 =
          if j = (m₀, n₀) then
            2 * t * (starRingEnd ℂ α * u (m₀, n₀)).re + t ^ 2 * ‖α‖ ^ 2
          else 0 := fun j => by
      by_cases hj : j = (m₀, n₀)
      · subst hj
        rw [if_pos rfl, hw_at, norm_sq_add_smul]
        ring
      · rw [if_neg hj, hw_ne j hj, sub_self]
    have hw2_summ_diff : Summable (fun j : Lattice => ‖w j‖ ^ 2 - ‖u j‖ ^ 2) := by
      refine (summable_ite_single (m₀, n₀)
        (2 * t * (starRingEnd ℂ α * u (m₀, n₀)).re + t ^ 2 * ‖α‖ ^ 2)).congr
        fun j => (hw2_diff j).symm
    have hw2 : Summable (fun j : Lattice => ‖w j‖ ^ 2) := by
      have := hw2_summ_diff.add hu2
      exact this.congr fun j => by ring
    have hw2_tsum : (∑' j : Lattice, ‖w j‖ ^ 2) - ∑' j : Lattice, ‖u j‖ ^ 2 =
        2 * t * (starRingEnd ℂ α * u (m₀, n₀)).re + t ^ 2 * ‖α‖ ^ 2 := by
      rw [← hw2.tsum_sub hu2, tsum_congr hw2_diff, tsum_ite_eq]
    have hwV_diff : ∀ j : Lattice,
        V j * ‖w j‖ ^ 2 - V j * ‖u j‖ ^ 2 =
          if j = (m₀, n₀) then
            V (m₀, n₀) * (2 * t * (starRingEnd ℂ α * u (m₀, n₀)).re + t ^ 2 * ‖α‖ ^ 2)
          else 0 := fun j => by
      by_cases hj : j = (m₀, n₀)
      · subst hj
        rw [if_pos rfl, hw_at, norm_sq_add_smul]
        ring
      · rw [if_neg hj, hw_ne j hj, sub_self]
    have hwV_summ_diff : Summable (fun j : Lattice => V j * ‖w j‖ ^ 2 - V j * ‖u j‖ ^ 2) := by
      refine (summable_ite_single (m₀, n₀)
        (V (m₀, n₀) * (2 * t * (starRingEnd ℂ α * u (m₀, n₀)).re + t ^ 2 * ‖α‖ ^ 2))).congr
        fun j => (hwV_diff j).symm
    have hwV : Summable (fun j : Lattice => V j * ‖w j‖ ^ 2) := by
      have := hwV_summ_diff.add huV
      exact this.congr fun j => by ring
    have hwV_tsum : (∑' j : Lattice, V j * ‖w j‖ ^ 2) - ∑' j : Lattice, V j * ‖u j‖ ^ 2 =
        V (m₀, n₀) * (2 * t * (starRingEnd ℂ α * u (m₀, n₀)).re + t ^ 2 * ‖α‖ ^ 2) := by
      rw [← hwV.tsum_sub huV, tsum_congr hwV_diff, tsum_ite_eq]
    have hswUp : Summable (fun j : Lattice => (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) := by
      simpa [eUp] using summable_re_conj_mul_shift eUp (fun _ => 1) (fun _ => by simp) hw2
    have hswRt : Summable (fun j : Lattice =>
        (starRingEnd ℂ (w j) * (starRingEnd ℂ (φ j.2) * w (j.1 + 1, j.2))).re) := by
      simpa [eRt, φ] using summable_re_conj_mul_shift eRt
        (fun j => starRingEnd ℂ (φ j.2))
        (fun j => by rw [Complex.norm_conj]; exact phase_norm_eq_one B j.2) hw2
    have hUp_diff : ∀ j : Lattice,
        (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re -
          (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re =
        (if j = (m₀, n₀) then t * (starRingEnd ℂ α * u (m₀, n₀ + 1)).re else 0) +
        (if j = (m₀, n₀ - 1) then t * (starRingEnd ℂ α * u (m₀, n₀ - 1)).re else 0) := fun j => by
      rcases j with ⟨m, n⟩
      by_cases h1 : (m, n) = (m₀, n₀)
      · rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
        have hne1 : (m₀, n₀) ≠ (m₀, n₀ - 1) := by intro h; linarith [(Prod.mk.inj h).2]
        have hne2 : (m₀, n₀ + 1) ≠ (m₀, n₀) := by intro h; linarith [(Prod.mk.inj h).2]
        rw [if_pos rfl, if_neg hne1, add_zero, hw_at, hw_ne _ hne2]
        simp [add_mul, Complex.mul_re]
        ring
      · by_cases h2 : (m, n) = (m₀, n₀ - 1)
        · rcases Prod.mk.inj h2.symm with ⟨rfl, rfl⟩
          rw [if_neg h1, if_pos rfl, zero_add, hw_ne _ h1, sub_add_cancel, hw_at]
          rw [mul_add, Complex.add_re, add_sub_cancel_left]
          have hs := conj_mul_re_symm (u (m₀, n₀ - 1)) ((t : ℂ) * α)
          rw [hs]
          simp [Complex.mul_re]
          ring
        · have hne2 : (m, n + 1) ≠ (m₀, n₀) := by
            intro h
            apply h2
            rcases Prod.mk.inj h with ⟨rfl, hn⟩
            exact Prod.ext rfl (by linarith)
          rw [if_neg h1, if_neg h2, add_zero, hw_ne _ h1, hw_ne _ hne2, sub_self]
    have hUp_tsum :
        (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) -
          (∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) =
        t * (starRingEnd ℂ α * (u (m₀, n₀ - 1) + u (m₀, n₀ + 1))).re := by
      rw [← hswUp.tsum_sub hsuUp, tsum_congr hUp_diff,
        (summable_ite_single _ _).tsum_add (summable_ite_single _ _), tsum_ite_eq, tsum_ite_eq,
        mul_add, Complex.add_re]
      ring
    have hRt_diff : ∀ j : Lattice,
        (starRingEnd ℂ (w j) * (starRingEnd ℂ (φ j.2) * w (j.1 + 1, j.2))).re -
          (starRingEnd ℂ (u j) * (starRingEnd ℂ (φ j.2) * u (j.1 + 1, j.2))).re =
        (if j = (m₀, n₀) then
          t * (starRingEnd ℂ α * (starRingEnd ℂ (φ n₀) * u (m₀ + 1, n₀))).re else 0) +
        (if j = (m₀ - 1, n₀) then
          t * (starRingEnd ℂ α * (φ n₀ * u (m₀ - 1, n₀))).re else 0) := fun j => by
      rcases j with ⟨m, n⟩
      by_cases h1 : (m, n) = (m₀, n₀)
      · rcases Prod.mk.inj h1.symm with ⟨rfl, rfl⟩
        have hne1 : (m₀, n₀) ≠ (m₀ - 1, n₀) := by intro h; linarith [(Prod.mk.inj h).1]
        have hne2 : (m₀ + 1, n₀) ≠ (m₀, n₀) := by intro h; linarith [(Prod.mk.inj h).1]
        rw [if_pos rfl, if_neg hne1, add_zero, hw_at, hw_ne _ hne2]
        simp [add_mul, Complex.mul_re]
        ring
      · by_cases h2 : (m, n) = (m₀ - 1, n₀)
        · rcases Prod.mk.inj h2.symm with ⟨rfl, rfl⟩
          rw [if_neg h1, if_pos rfl, zero_add, hw_ne _ h1, sub_add_cancel, hw_at]
          rw [mul_add, mul_add, Complex.add_re, add_sub_cancel_left]
          have hs := conj_mul_phase_re_symm (u (m₀ - 1, n₀)) ((t : ℂ) * α) (φ n₀)
          rw [hs]
          simp [Complex.mul_re]
          ring
        · have hne2 : (m + 1, n) ≠ (m₀, n₀) := by
            intro h
            apply h2
            rcases Prod.mk.inj h with ⟨hm, rfl⟩
            exact Prod.ext (by linarith) rfl
          rw [if_neg h1, if_neg h2, add_zero, hw_ne _ h1, hw_ne _ hne2, sub_self]
    have hRt_tsum :
        (∑' j : Lattice, (starRingEnd ℂ (w j) * (starRingEnd ℂ (φ j.2) * w (j.1 + 1, j.2))).re) -
          (∑' j : Lattice, (starRingEnd ℂ (u j) * (starRingEnd ℂ (φ j.2) * u (j.1 + 1, j.2))).re) =
        t * (starRingEnd ℂ α *
          (φ n₀ * u (m₀ - 1, n₀) + starRingEnd ℂ (φ n₀) * u (m₀ + 1, n₀))).re := by
      rw [← hswRt.tsum_sub hsuRt, tsum_congr hRt_diff,
        (summable_ite_single _ _).tsum_add (summable_ite_single _ _), tsum_ite_eq, tsum_ite_eq,
        mul_add, Complex.add_re]
      ring
    have hlow := hmin w hw2 hwV
    have hα_re :
        (starRingEnd ℂ α * α).re =
          (V (m₀, n₀) - E) * (starRingEnd ℂ α * u (m₀, n₀)).re +
          ((starRingEnd ℂ α * (u (m₀, n₀ - 1) + u (m₀, n₀ + 1))).re +
           (starRingEnd ℂ α *
             (φ n₀ * u (m₀ - 1, n₀) + starRingEnd ℂ (φ n₀) * u (m₀ + 1, n₀))).re) / 2 := by
      have hα_def : α = (((V (m₀, n₀) - E : ℝ) : ℂ) * u (m₀, n₀)) +
          ((u (m₀, n₀ - 1) + u (m₀, n₀ + 1)) +
           (φ n₀ * u (m₀ - 1, n₀) + starRingEnd ℂ (φ n₀) * u (m₀ + 1, n₀))) / 2 := by
        simp only [α, fiber, V, φ, Complex.ofReal_sub]
        ring
      conv_lhs => arg 1; arg 2; rw [hα_def]
      rw [mul_add, Complex.add_re, ← mul_div_assoc, Complex.div_ofNat_re,
        mul_add, Complex.add_re]
      have hreal : (starRingEnd ℂ α * (((V (m₀, n₀) - E : ℝ) : ℂ) * u (m₀, n₀))).re =
          (V (m₀, n₀) - E) * (starRingEnd ℂ α * u (m₀, n₀)).re := by
        have : starRingEnd ℂ α * (((V (m₀, n₀) - E : ℝ) : ℂ) * u (m₀, n₀)) =
            ((V (m₀, n₀) - E : ℝ) : ℂ) * (starRingEnd ℂ α * u (m₀, n₀)) := by ring
        rw [this, Complex.re_ofReal_mul]
      rw [hreal]
    dsimp only [V, φ] at hwV_tsum hRt_tsum hα_re ⊢
    have hcomb :
        ((∑' j : Lattice,
            h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2) +
          (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) +
          (∑' j : Lattice,
            (starRingEnd ℂ (w j) *
              (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
                w (j.1 + 1, j.2))).re) -
          E * ∑' j : Lattice, ‖w j‖ ^ 2) -
        ((∑' j : Lattice,
            h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖u j‖ ^ 2) +
          (∑' j : Lattice, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) +
          (∑' j : Lattice,
            (starRingEnd ℂ (u j) *
              (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
                u (j.1 + 1, j.2))).re) -
          E * ∑' j : Lattice, ‖u j‖ ^ 2) =
        2 * t * (starRingEnd ℂ α * α).re +
          t ^ 2 * ((h ^ 2 * (((m₀ : ℝ) - k₁) ^ 2 + ((n₀ : ℝ) - k₂) ^ 2) - E) * ‖α‖ ^ 2) := by
      rw [hα_re]
      linear_combination hwV_tsum + hUp_tsum + hRt_tsum - E * hw2_tsum
    linarith [hlow, heq, hcomb]
  have hzero := quad_nonneg_linear_zero ((V (m₀, n₀) - E) * ‖α‖ ^ 2) (starRingEnd ℂ α * α).re hquad
  have hnorm_sq : (starRingEnd ℂ α * α).re = ‖α‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.mul_re]
  rw [hnorm_sq] at hzero
  have hα0 : α = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  exact sub_eq_zero.mp hα0

private lemma tsum_ite_compl_le {V : Lattice → ℝ} (hV0 : ∀ j, 0 ≤ V j)
    {M : ℝ} (hM : 0 < M) (F : Finset Lattice) (hF : ∀ j, j ∉ F → M ≤ V j)
    {u : Lattice → ℂ} (hu2 : Summable (fun j => ‖u j‖ ^ 2))
    (huV : Summable (fun j => V j * ‖u j‖ ^ 2)) :
    (∑' j : Lattice, if j ∉ F then ‖u j‖ ^ 2 else 0) ≤ (∑' j : Lattice, V j * ‖u j‖ ^ 2) / M := by
  have hsub : Summable (fun j : Lattice => if j ∉ F then ‖u j‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
      (fun j => by by_cases hj : j ∉ F <;> simp [hj]) hu2
  have hle : ∀ j : Lattice, M * (if j ∉ F then ‖u j‖ ^ 2 else 0) ≤ V j * ‖u j‖ ^ 2 := fun j => by
    by_cases hj : j ∉ F
    · rw [if_pos hj]
      exact mul_le_mul_of_nonneg_right (hF j hj) (sq_nonneg _)
    · rw [if_neg hj, mul_zero]
      exact mul_nonneg (hV0 j) (sq_nonneg _)
  have htsum := (hsub.mul_left M).tsum_le_tsum hle huV
  rw [tsum_mul_left] at htsum
  exact (le_div_iff₀' hM).mpr htsum

private lemma tsum_eq_finset_add_compl (F : Finset Lattice) {f : Lattice → ℝ} (hf : Summable f) :
    (∑' j : Lattice, f j) = (∑ j ∈ F, f j) + ∑' j : Lattice, if j ∉ F then f j else 0 := by
  have h1 : Summable (fun j : Lattice => if j ∈ F then f j else 0) :=
    summable_of_ne_finset_zero (s := F) fun j hj => if_neg hj
  have h2 : Summable (fun j : Lattice => if j ∉ F then f j else 0) := by
    have : (fun j : Lattice => if j ∉ F then f j else 0) =
        fun j => f j - (if j ∈ F then f j else 0) := by
      ext j; by_cases hj : j ∈ F <;> simp [hj]
    rw [this]
    exact hf.sub h1
  have hsplit : (fun j : Lattice => f j) =
      fun j => (if j ∈ F then f j else 0) + (if j ∉ F then f j else 0) := by
    ext j; by_cases hj : j ∈ F <;> simp [hj]
  conv_lhs => rw [hsplit]
  rw [h1.tsum_add h2]
  congr 1
  rw [tsum_eq_sum (s := F) (fun j hj => if_neg hj)]
  exact Finset.sum_congr rfl fun j hj => if_pos hj

private lemma variational_ground_state (B h k₁ k₂ : ℝ) (hh : 0 < h) :
    ∃ (E : ℝ) (u : Lattice → ℂ),
      IsEigenvector B h k₁ k₂ E u ∧
      (∀ w : Lattice → ℂ,
        Summable (fun j : Lattice => ‖w j‖ ^ 2) →
        Summable (fun j : Lattice =>
          h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2) →
        E * ∑' j : Lattice, ‖w j‖ ^ 2 ≤
          (∑' j : Lattice,
              h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2) +
            (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) +
            (∑' j : Lattice,
              (starRingEnd ℂ (w j) *
                (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
                  w (j.1 + 1, j.2))).re)) := by
  let V : Lattice → ℝ := fun j => h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2)
  let φ : ℤ → ℂ := fun n => Complex.exp (((B * (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let Q : (Lattice → ℂ) → ℝ := fun w =>
    (∑' j : Lattice, V j * ‖w j‖ ^ 2) +
    (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) +
    (∑' j : Lattice, (starRingEnd ℂ (w j) * (starRingEnd ℂ (φ j.2) * w (j.1 + 1, j.2))).re)
  let S : Set ℝ := {r : ℝ | ∃ w : Lattice → ℂ,
    Summable (fun j => ‖w j‖ ^ 2) ∧ (∑' j, ‖w j‖ ^ 2 = 1) ∧
    Summable (fun j => V j * ‖w j‖ ^ 2) ∧ Q w = r}
  have hS_ne : S.Nonempty := by
    let δ0 : Lattice → ℂ := fun j => if j = (0, 0) then 1 else 0
    have hδ2 : Summable (fun j => ‖δ0 j‖ ^ 2) := by
      refine (summable_ite_single (0, 0) (1 : ℝ)).congr fun j => ?_
      by_cases hj : j = (0, 0) <;> simp [δ0, hj]
    have hδ2_sum : ∑' j, ‖δ0 j‖ ^ 2 = 1 := by
      have : (fun j => ‖δ0 j‖ ^ 2) = fun j => if j = (0, 0) then (1 : ℝ) else 0 := by
        ext j; by_cases hj : j = (0, 0) <;> simp [δ0, hj]
      rw [this, tsum_ite_eq]
    have hδV : Summable (fun j => V j * ‖δ0 j‖ ^ 2) := by
      refine (summable_ite_single (0, 0) (V (0, 0))).congr fun j => ?_
      by_cases hj : j = (0, 0) <;> simp [δ0, hj]
    exact ⟨Q δ0, δ0, hδ2, hδ2_sum, hδV, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-2, ?_⟩
    rintro r ⟨w, hw2, hw1, hwV, rfl⟩
    have hVge : 0 ≤ ∑' j, V j * ‖w j‖ ^ 2 :=
      tsum_nonneg fun j => mul_nonneg (potential_nonneg h k₁ k₂ j) (sq_nonneg _)
    have hhop := hopping_re_ge B w hw2
    rw [hw1] at hhop
    dsimp only [Q, φ]
    linarith
  let E : ℝ := sInf S
  have hE_ge : -2 ≤ E := le_csInf hS_ne fun r hr => by
    rcases hr with ⟨w, hw2, hw1, hwV, rfl⟩
    have hVge : 0 ≤ ∑' j, V j * ‖w j‖ ^ 2 :=
      tsum_nonneg fun j => mul_nonneg (potential_nonneg h k₁ k₂ j) (sq_nonneg _)
    have hhop := hopping_re_ge B w hw2
    rw [hw1] at hhop
    dsimp only [Q, φ]
    linarith
  have hE_le : ∀ w : Lattice → ℂ,
      Summable (fun j => ‖w j‖ ^ 2) → (∑' j, ‖w j‖ ^ 2 = 1) →
      Summable (fun j => V j * ‖w j‖ ^ 2) → E ≤ Q w := fun w hw2 hw1 hwV =>
    csInf_le hS_bdd ⟨w, hw2, hw1, hwV, rfl⟩
  have hE_scale : ∀ w : Lattice → ℂ,
      Summable (fun j => ‖w j‖ ^ 2) → Summable (fun j => V j * ‖w j‖ ^ 2) →
      E * ∑' j, ‖w j‖ ^ 2 ≤ Q w := fun w hw2 hwV => by
    by_cases hw0 : w = 0
    · subst hw0
      simp [Q]
    · have hpos : 0 < ∑' j, ‖w j‖ ^ 2 := by
        obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw0
        exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj))
          (hw2.le_tsum j fun i _ => sq_nonneg _)
      let s : ℝ := Real.sqrt (∑' j, ‖w j‖ ^ 2)
      have hspos : 0 < s := Real.sqrt_pos.mpr hpos
      have hs2 : s ^ 2 = ∑' j, ‖w j‖ ^ 2 := Real.sq_sqrt hpos.le
      let w' : Lattice → ℂ := fun j => ((s⁻¹ : ℝ) : ℂ) * w j
      have hw'norm : ∀ j, ‖w' j‖ ^ 2 = s⁻¹ ^ 2 * ‖w j‖ ^ 2 := fun j => by
        simp [w', mul_pow]
      have hw'2 : Summable (fun j => ‖w' j‖ ^ 2) :=
        (hw2.mul_left (s⁻¹ ^ 2)).congr fun j => (hw'norm j).symm
      have hw'1 : ∑' j, ‖w' j‖ ^ 2 = 1 := by
        rw [tsum_congr hw'norm, tsum_mul_left, ← hs2]
        field_simp [hspos.ne']
      have hw'V : Summable (fun j => V j * ‖w' j‖ ^ 2) := by
        refine (hwV.mul_left (s⁻¹ ^ 2)).congr fun j => ?_
        rw [hw'norm]; ring
      have hQw' : Q w' = s⁻¹ ^ 2 * Q w := by
        have h1 : (∑' j, V j * ‖w' j‖ ^ 2) = s⁻¹ ^ 2 * ∑' j, V j * ‖w j‖ ^ 2 := by
          rw [← tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [hw'norm]; ring
        have h2 : (∑' j, (starRingEnd ℂ (w' j) * w' (j.1, j.2 + 1)).re) =
            s⁻¹ ^ 2 * ∑' j, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re := by
          rw [← tsum_mul_left]
          refine tsum_congr fun j => ?_
          have : starRingEnd ℂ (w' j) * w' (j.1, j.2 + 1) =
              ((s⁻¹ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)) := by
            simp only [w', map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
            ring
          rw [this, Complex.re_ofReal_mul]
        have h3 : (∑' j, (starRingEnd ℂ (w' j) * (starRingEnd ℂ (φ j.2) * w' (j.1 + 1, j.2))).re) =
            s⁻¹ ^ 2 * ∑' j, (starRingEnd ℂ (w j) * (starRingEnd ℂ (φ j.2) * w (j.1 + 1, j.2))).re := by
          rw [← tsum_mul_left]
          refine tsum_congr fun j => ?_
          have : starRingEnd ℂ (w' j) * (starRingEnd ℂ (φ j.2) * w' (j.1 + 1, j.2)) =
              ((s⁻¹ ^ 2 : ℝ) : ℂ) *
                (starRingEnd ℂ (w j) * (starRingEnd ℂ (φ j.2) * w (j.1 + 1, j.2))) := by
            simp only [w', map_mul, Complex.conj_ofReal, Complex.ofReal_pow]
            ring
          rw [this, Complex.re_ofReal_mul]
        dsimp only [Q]
        rw [h1, h2, h3]
        ring
      have hle := hE_le w' hw'2 hw'1 hw'V
      rw [hQw'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg s)
      have hcancel : s ^ 2 * (s⁻¹ ^ 2 * Q w) = Q w := by
        field_simp [hspos.ne']
      rw [hcancel, hs2] at hmul
      linarith
  have hex : ∀ k : ℕ, ∃ w : Lattice → ℂ,
      Summable (fun j => ‖w j‖ ^ 2) ∧ (∑' j, ‖w j‖ ^ 2 = 1) ∧
      Summable (fun j => V j * ‖w j‖ ^ 2) ∧ Q w < E + 1 / ((k : ℝ) + 1) := fun k => by
    have hlt : E < E + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right E (by positivity)
    obtain ⟨r, hrS, hrlt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    rcases hrS with ⟨w, hw2, hw1, hwV, rfl⟩
    exact ⟨w, hw2, hw1, hwV, hrlt⟩
  choose seq hseq2 hseq1 hseqV hseqQ using hex
  have hseq_ball : ∀ k j, seq k j ∈ Metric.closedBall (0 : ℂ) 1 := fun k j => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖seq k j‖ ^ 2 ≤ 1 := by
      rw [← hseq1 k]
      exact (hseq2 k).le_tsum j fun _ _ => sq_nonneg _
    nlinarith [norm_nonneg (seq k j)]
  let xseq : ℕ → (Lattice → Metric.closedBall (0 : ℂ) 1) :=
    fun k j => ⟨seq k j, hseq_ball k j⟩
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨x, _, σ, hσ, hx_lim⟩ :=
    IsCompact.tendsto_subseq (s := Set.univ) isCompact_univ (fun k => Set.mem_univ (xseq k))
  let w : ℕ → Lattice → ℂ := fun r => seq (σ r)
  let u : Lattice → ℂ := fun j => (x j : ℂ)
  have hw_pt : ∀ j : Lattice, Tendsto (fun r => w r j) atTop (𝓝 (u j)) := fun j => by
    have hj := (tendsto_pi_nhds.mp hx_lim) j
    exact (continuous_subtype_val.tendsto (x j)).comp hj
  have hw_norm_pt : ∀ j : Lattice, Tendsto (fun r => ‖w r j‖ ^ 2) atTop (𝓝 (‖u j‖ ^ 2)) :=
    fun j => ((hw_pt j).norm).pow 2
  have hwQ_lim : Tendsto (fun r => Q (w r)) atTop (𝓝 E) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have h1 : Tendsto (fun r : ℕ => E + 1 / ((r : ℝ) + 1)) atTop (𝓝 (E + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1)
      (fun r => hE_le (w r) (hseq2 (σ r)) (hseq1 (σ r)) (hseqV (σ r)))
      (fun r => by
        have hle_r : (r : ℝ) + 1 ≤ (σ r : ℝ) + 1 := by
          have : r ≤ σ r := hσ.id_le r
          exact_mod_cast Nat.add_le_add_right this 1
        have hdiv : 1 / ((σ r : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle_r
        have hq := hseqQ (σ r)
        simp only [one_div] at hdiv hq
        dsimp only [w]
        linarith)
  let C : ℝ := E + 3
  have hC : 1 ≤ C := by linarith
  have hwV_bound : ∀ r : ℕ, ∑' j, V j * ‖w r j‖ ^ 2 ≤ C := fun r => by
    have hq : Q (w r) ≤ E + 1 := by
      have h1 : 1 / ((σ r : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (σ r)]
      linarith [hseqQ (σ r)]
    have hhop := hopping_re_ge B (w r) (hseq2 (σ r))
    rw [hseq1 (σ r)] at hhop
    dsimp only [Q, φ] at hq
    linarith
  have hu2_fin : ∀ F : Finset Lattice, ∑ j ∈ F, ‖u j‖ ^ 2 ≤ 1 := fun F => by
    have ht : Tendsto (fun r => ∑ j ∈ F, ‖w r j‖ ^ 2) atTop (𝓝 (∑ j ∈ F, ‖u j‖ ^ 2)) :=
      tendsto_finsetSum F fun j _ => hw_norm_pt j
    refine le_of_tendsto ht (Eventually.of_forall fun r => ?_)
    rw [← hseq1 (σ r)]
    exact (hseq2 (σ r)).sum_le_tsum F fun _ _ => sq_nonneg _
  have hu2 : Summable (fun j => ‖u j‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hu2_fin
  have hu2_le : ∑' j, ‖u j‖ ^ 2 ≤ 1 := Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) hu2_fin
  have huV_fin : ∀ F : Finset Lattice, ∑ j ∈ F, V j * ‖u j‖ ^ 2 ≤ C := fun F => by
    have ht : Tendsto (fun r => ∑ j ∈ F, V j * ‖w r j‖ ^ 2) atTop
        (𝓝 (∑ j ∈ F, V j * ‖u j‖ ^ 2)) :=
      tendsto_finsetSum F fun j _ => tendsto_const_nhds.mul (hw_norm_pt j)
    refine le_of_tendsto ht (Eventually.of_forall fun r => ?_)
    exact le_trans ((hseqV (σ r)).sum_le_tsum F fun j _ =>
      mul_nonneg (potential_nonneg h k₁ k₂ j) (sq_nonneg _)) (hwV_bound r)
  have huV : Summable (fun j => V j * ‖u j‖ ^ 2) :=
    summable_of_sum_le (fun j => mul_nonneg (potential_nonneg h k₁ k₂ j) (sq_nonneg _)) huV_fin
  have huV_le : ∑' j, V j * ‖u j‖ ^ 2 ≤ C :=
    Real.tsum_le_of_sum_le (fun j => mul_nonneg (potential_nonneg h k₁ k₂ j) (sq_nonneg _)) huV_fin
  have hu2_ge : 1 ≤ ∑' j, ‖u j‖ ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let M : ℝ := C / ε
    have hM : 0 < M := div_pos (by linarith) hε
    let F : Finset Lattice := (potential_coercive h k₁ k₂ hh M).toFinset
    have hF : ∀ j, j ∉ F → M ≤ V j := fun j hj => by
      have : ¬ V j ≤ M := by simpa [F, V] using hj
      linarith
    have ht : Tendsto (fun r => ∑ j ∈ F, ‖w r j‖ ^ 2) atTop (𝓝 (∑ j ∈ F, ‖u j‖ ^ 2)) :=
      tendsto_finsetSum F fun j _ => hw_norm_pt j
    have h1 : 1 - ε ≤ ∑ j ∈ F, ‖u j‖ ^ 2 := by
      refine ge_of_tendsto ht (Eventually.of_forall fun r => ?_)
      have hsplit := tsum_eq_finset_add_compl F (hseq2 (σ r))
      have htail := tsum_ite_compl_le (potential_nonneg h k₁ k₂) hM F hF
        (hseq2 (σ r)) (hseqV (σ r))
      have htail2 : (∑' j, V j * ‖w r j‖ ^ 2) / M ≤ ε := by
        calc
          (∑' j, V j * ‖w r j‖ ^ 2) / M ≤ C / M := div_le_div_of_nonneg_right (hwV_bound r) hM.le
          _ = ε := by dsimp only [M]; field_simp [hε.ne', (show C ≠ 0 by linarith)]
      rw [hseq1 (σ r)] at hsplit
      linarith
    have h2 : ∑ j ∈ F, ‖u j‖ ^ 2 ≤ ∑' j, ‖u j‖ ^ 2 :=
      hu2.sum_le_tsum F fun _ _ => sq_nonneg _
    linarith
  have hu1 : ∑' j, ‖u j‖ ^ 2 = 1 := le_antisymm hu2_le hu2_ge
  have hw_l2 : Tendsto (fun r => ∑' j, ‖w r j - u j‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := 8 * C / ε
    have hM : 0 < M := div_pos (by linarith) hε
    let F : Finset Lattice := (potential_coercive h k₁ k₂ hh M).toFinset
    have hF : ∀ j, j ∉ F → M ≤ V j := fun j hj => by
      have : ¬ V j ≤ M := by simpa [F, V] using hj
      linarith
    have hfin_lim : Tendsto (fun r => ∑ j ∈ F, ‖w r j - u j‖ ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _j ∈ F, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finsetSum F fun j _ => ?_
      have hpt0 : Tendsto (fun r => ‖w r j - u j‖ ^ 2) atTop (𝓝 (‖u j - u j‖ ^ 2)) :=
        (((hw_pt j).sub tendsto_const_nhds).norm).pow 2
      simpa using hpt0
    rw [Metric.tendsto_atTop] at hfin_lim
    obtain ⟨N, hN⟩ := hfin_lim (ε / 2) (by linarith)
    refine ⟨N, fun r hr => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)]
    have hdiff_summ : Summable (fun j => ‖w r j - u j‖ ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
        (((hseq2 (σ r)).add hu2).mul_left 2)
      have htri : ‖w r j - u j‖ ≤ ‖w r j‖ + ‖u j‖ := norm_sub_le _ _
      have hsq : 0 ≤ (‖w r j‖ - ‖u j‖) ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg (w r j - u j)]
    have hsplit := tsum_eq_finset_add_compl F hdiff_summ
    have htail_w := tsum_ite_compl_le (potential_nonneg h k₁ k₂) hM F hF
      (hseq2 (σ r)) (hseqV (σ r))
    have htail_u := tsum_ite_compl_le (potential_nonneg h k₁ k₂) hM F hF hu2 huV
    have hCM : C / M = ε / 8 := by
      dsimp only [M]
      field_simp [hε.ne', (show C ≠ 0 by linarith)]
    have htail_w' : (∑' j : Lattice, if j ∉ F then ‖w r j‖ ^ 2 else 0) ≤ ε / 8 :=
      le_trans htail_w (by rw [← hCM]; exact div_le_div_of_nonneg_right (hwV_bound r) hM.le)
    have htail_u' : (∑' j : Lattice, if j ∉ F then ‖u j‖ ^ 2 else 0) ≤ ε / 8 :=
      le_trans htail_u (by rw [← hCM]; exact div_le_div_of_nonneg_right huV_le hM.le)
    have hs_tail_w : Summable (fun j : Lattice => if j ∉ F then ‖w r j‖ ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by by_cases hj : j ∉ F <;> simp [hj, w]) (hseq2 (σ r))
    have hs_tail_u : Summable (fun j : Lattice => if j ∉ F then ‖u j‖ ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by by_cases hj : j ∉ F <;> simp [hj]) hu2
    have hs_tail_d : Summable (fun j : Lattice => if j ∉ F then ‖w r j - u j‖ ^ 2 else 0) :=
      Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity)
        (fun j => by by_cases hj : j ∉ F <;> simp [hj]) hdiff_summ
    have htail_d : (∑' j : Lattice, if j ∉ F then ‖w r j - u j‖ ^ 2 else 0) ≤ ε / 2 := by
      have hle : (∑' j : Lattice, if j ∉ F then ‖w r j - u j‖ ^ 2 else 0) ≤
          ∑' j : Lattice, (2 * (if j ∉ F then ‖w r j‖ ^ 2 else 0) +
            2 * (if j ∉ F then ‖u j‖ ^ 2 else 0)) := by
        refine hs_tail_d.tsum_le_tsum (fun j => ?_)
          ((hs_tail_w.mul_left 2).add (hs_tail_u.mul_left 2))
        by_cases hj : j ∉ F
        · rw [if_pos hj, if_pos hj, if_pos hj]
          have htri : ‖w r j - u j‖ ≤ ‖w r j‖ + ‖u j‖ := norm_sub_le _ _
          have hsq : 0 ≤ (‖w r j‖ - ‖u j‖) ^ 2 := sq_nonneg _
          nlinarith [norm_nonneg (w r j - u j)]
        · simp [hj]
      rw [(hs_tail_w.mul_left 2).tsum_add (hs_tail_u.mul_left 2), tsum_mul_left, tsum_mul_left] at hle
      linarith
    have hfin_lt : ∑ j ∈ F, ‖w r j - u j‖ ^ 2 < ε / 2 := by
      have hNr := hN r hr
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hNr
      exact hNr
    linarith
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
  have hshift_lim : ∀ (e : Lattice ≃ Lattice) (ψ : Lattice → ℂ), (∀ j, ‖ψ j‖ = 1) →
      Tendsto (fun r => ∑' j, (starRingEnd ℂ (w r j) * (ψ j * w r (e j))).re) atTop
        (𝓝 (∑' j, (starRingEnd ℂ (u j) * (ψ j * u (e j))).re)) := fun e ψ hψ => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / 4
    have hδ : 0 < δ := by positivity
    rw [Metric.tendsto_atTop] at hw_l2
    obtain ⟨N, hN⟩ := hw_l2 (ε * δ) (mul_pos hε hδ)
    refine ⟨N, fun r hr => ?_⟩
    rw [Real.dist_eq]
    have hb := abs_tsum_re_conj_mul_shift_sub_le e ψ hψ (hseq2 (σ r)) hu2 hδ
    rw [hseq1 (σ r), hu1] at hb
    have hNr := hN r hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)] at hNr
    have h1 : (1 / (2 * δ)) * (∑' j, ‖w r j - u j‖ ^ 2) < ε / 2 := by
      calc
        (1 / (2 * δ)) * (∑' j, ‖w r j - u j‖ ^ 2)
            < (1 / (2 * δ)) * (ε * δ) :=
              mul_lt_mul_of_pos_left hNr (by positivity)
        _ = ε / 2 := by field_simp [hδ.ne']
    have h2 : δ * (1 + 1) = ε / 2 := by dsimp only [δ]; ring
    linarith
  have hUp_lim : Tendsto (fun r => ∑' j, (starRingEnd ℂ (w r j) * w r (j.1, j.2 + 1)).re) atTop
      (𝓝 (∑' j, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re)) := by
    simpa [eUp] using hshift_lim eUp (fun _ => 1) (fun _ => by simp)
  have hRt_lim : Tendsto
      (fun r => ∑' j, (starRingEnd ℂ (w r j) * (starRingEnd ℂ (φ j.2) * w r (j.1 + 1, j.2))).re)
      atTop
      (𝓝 (∑' j, (starRingEnd ℂ (u j) * (starRingEnd ℂ (φ j.2) * u (j.1 + 1, j.2))).re)) := by
    simpa [eRt, φ] using hshift_lim eRt (fun j => starRingEnd ℂ (φ j.2))
      (fun j => by rw [Complex.norm_conj]; exact phase_norm_eq_one B j.2)
  have huQ_le : Q u ≤ E := by
    have hfin : ∀ F : Finset Lattice,
        (∑ j ∈ F, V j * ‖u j‖ ^ 2) ≤
          E - ((∑' j, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) +
            ∑' j, (starRingEnd ℂ (u j) * (starRingEnd ℂ (φ j.2) * u (j.1 + 1, j.2))).re) := fun F => by
      have ht : Tendsto (fun r =>
          (∑ j ∈ F, V j * ‖w r j‖ ^ 2) +
            (∑' j, (starRingEnd ℂ (w r j) * w r (j.1, j.2 + 1)).re) +
            (∑' j, (starRingEnd ℂ (w r j) * (starRingEnd ℂ (φ j.2) * w r (j.1 + 1, j.2))).re))
          atTop
          (𝓝 ((∑ j ∈ F, V j * ‖u j‖ ^ 2) +
            (∑' j, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) +
            (∑' j, (starRingEnd ℂ (u j) * (starRingEnd ℂ (φ j.2) * u (j.1 + 1, j.2))).re))) :=
        ((tendsto_finsetSum F fun j _ => tendsto_const_nhds.mul (hw_norm_pt j)).add hUp_lim).add
          hRt_lim
      have hle : (∑ j ∈ F, V j * ‖u j‖ ^ 2) +
          (∑' j, (starRingEnd ℂ (u j) * u (j.1, j.2 + 1)).re) +
          (∑' j, (starRingEnd ℂ (u j) * (starRingEnd ℂ (φ j.2) * u (j.1 + 1, j.2))).re) ≤ E := by
        refine le_of_tendsto_of_tendsto ht hwQ_lim (Eventually.of_forall fun r => ?_)
        have hf := (hseqV (σ r)).sum_le_tsum F fun j _ =>
          mul_nonneg (potential_nonneg h k₁ k₂ j) (sq_nonneg _)
        dsimp only [Q]
        linarith
      linarith
    have hts := Real.tsum_le_of_sum_le
      (fun j => mul_nonneg (potential_nonneg h k₁ k₂ j) (sq_nonneg _)) hfin
    dsimp only [Q]
    linarith
  have huQ_eq : Q u = E * ∑' j, ‖u j‖ ^ 2 := by
    rw [hu1, mul_one]
    exact le_antisymm huQ_le (hE_le u hu2 hu1 huV)
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu1
    simp at hu1
  have hu_eig : IsEigenvector B h k₁ k₂ E u :=
    first_variation_eigenvector B h k₁ k₂ E u hu0 hu2 huV hE_scale huQ_eq
  exact ⟨E, u, hu_eig, hE_scale⟩

/-- Unconditional existence of a lowest eigenvalue and ground-state eigenvector of
`fiber B h k₁ k₂` for all `B, k₁, k₂ : ℝ` and all `h > 0`. -/
lemma ground_state_exists (B h k₁ k₂ : ℝ) (hh : 0 < h) :
    ∃ (E : ℝ) (u : Lattice → ℂ),
      IsEigenvector B h k₁ k₂ E u ∧
      ∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E' := by
  obtain ⟨E, u, hu_eig, hE_scale⟩ := variational_ground_state B h k₁ k₂ hh
  refine ⟨E, u, hu_eig, fun E' v hv => ?_⟩
  obtain ⟨hvV, hvQ⟩ := eigenvector_energy_eq B h k₁ k₂ E' v hv
  have hle := hE_scale v hv.2.1 hvV
  rw [hvQ] at hle
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv.1
  have hpos : 0 < ∑' i, ‖v i‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj)) (hv.2.1.le_tsum j fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right hle hpos

/-- Any lowest eigenvalue `E` satisfies the variational lower bound `E * ‖w‖₂² ≤ Q(w)`
on the entire quadratic-form domain. -/
lemma ground_energy_le (B h k₁ k₂ E : ℝ) (hh : 0 < h) (u : Lattice → ℂ)
    (hu : IsEigenvector B h k₁ k₂ E u)
    (hmin : ∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E')
    (w : Lattice → ℂ)
    (hw2 : Summable (fun j : Lattice => ‖w j‖ ^ 2))
    (hwV : Summable (fun j : Lattice =>
      h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2)) :
    E * ∑' j : Lattice, ‖w j‖ ^ 2 ≤
      (∑' j : Lattice,
          h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2) +
        (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) +
        (∑' j : Lattice,
          (starRingEnd ℂ (w j) *
            (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
              w (j.1 + 1, j.2))).re) := by
  obtain ⟨E₀, u₀, hu₀, hE₀_scale⟩ := variational_ground_state B h k₁ k₂ hh
  have hE_le_E₀ : E ≤ E₀ := hmin E₀ u₀ hu₀
  have hE₀_le_E : E₀ ≤ E := by
    obtain ⟨huV, huQ⟩ := eigenvector_energy_eq B h k₁ k₂ E u hu
    have hle := hE₀_scale u hu.2.1 huV
    rw [huQ] at hle
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu.1
    have hpos : 0 < ∑' i, ‖u i‖ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hj)) (hu.2.1.le_tsum j fun _ _ => sq_nonneg _)
    exact le_of_mul_le_mul_right hle hpos
  have hEq : E = E₀ := le_antisymm hE_le_E₀ hE₀_le_E
  rw [hEq]
  exact hE₀_scale w hw2 hwV

/-- Any nonzero vector `w` in the form domain attaining the ground-state energy `Q(w) = E * ‖w‖₂²`
is an eigenvector of `fiber B h k₁ k₂` with eigenvalue `E`. -/
lemma minimizer_is_eigenvector (B h k₁ k₂ E : ℝ) (hh : 0 < h) (u : Lattice → ℂ)
    (hu : IsEigenvector B h k₁ k₂ E u)
    (hmin : ∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E')
    (w : Lattice → ℂ) (hw0 : w ≠ 0)
    (hw2 : Summable (fun j : Lattice => ‖w j‖ ^ 2))
    (hwV : Summable (fun j : Lattice =>
      h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2))
    (heq :
      (∑' j : Lattice,
          h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2) * ‖w j‖ ^ 2) +
        (∑' j : Lattice, (starRingEnd ℂ (w j) * w (j.1, j.2 + 1)).re) +
        (∑' j : Lattice,
          (starRingEnd ℂ (w j) *
            (starRingEnd ℂ (Complex.exp (((B * (j.2 : ℝ) : ℝ) : ℂ) * Complex.I)) *
              w (j.1 + 1, j.2))).re) =
        E * ∑' j : Lattice, ‖w j‖ ^ 2) :
    IsEigenvector B h k₁ k₂ E w :=
  first_variation_eigenvector B h k₁ k₂ E w hw0 hw2 hwV
    (ground_energy_le B h k₁ k₂ E hh u hu hmin) heq

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_21462.main := by
  intro h1 h2 B h hB0 hBpi hh k₁ k₂
  obtain ⟨E, u, hu, hmin⟩ := ground_state_exists B h k₁ k₂ hh
  refine ⟨E, u, hu, hmin, ?_⟩
  by_cases hdom :
      ∃ m₀ n₀ : ℤ, ∀ m n : ℤ, (m, n) ≠ (m₀, n₀) →
        2 ≤ h ^ 2 * ((((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) -
          (((m₀ : ℝ) - k₁) ^ 2 + ((n₀ : ℝ) - k₂) ^ 2))
  · exact h1 B h hB0 hBpi hh k₁ k₂ (Or.inr hdom) E u hu hmin
  · rcases eq_or_lt_of_le hB0 with rfl | hBpos
    · exact h1 0 h le_rfl hBpi hh k₁ k₂ (Or.inl rfl) E u hu hmin
    · exact h2 B h hBpos hBpi hh k₁ k₂ hdom E u hu hmin

end OMA.R_arxiv_2610_21462_R1
