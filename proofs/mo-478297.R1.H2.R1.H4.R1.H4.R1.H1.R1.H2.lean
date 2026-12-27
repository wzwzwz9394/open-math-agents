import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
Full columns from a small corner of a free product.
1. `center_triv`: the relative commutant of the hyperfinite factor `D` in the free product is trivial.
2. `compare`: comparison of projections in a factor, from an extreme point of a weakly compact set.
3. `amplified_comm_bound_of_cyclic`, `dist_of_amp`: Christensen's cyclic vector bound (noncommutative little
   Grothendieck inequality), here for an operator that lives on a cyclic part of the space.
4. `columns`: matrix units of `D` move the estimate from the corner `e` to the full column.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2
open scoped InnerProductSpace ComplexOrder BigOperators
open Complex ContinuousLinearMap
noncomputable section
section Groth

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

omit [CompleteSpace K] in
private lemma groth_parallelogram (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := parallelogram_law_with_norm ℂ a b
  nlinarith

private lemma groth_fourth (x h : K →L[ℂ] K) (hx : IsSelfAdjoint x) (hh : IsSelfAdjoint h) :
    (x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h)) ≤
      (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) := by
  have hpos : 0 ≤ star (h * x - x * h) * (h * x - x * h) := star_mul_self_nonneg _
  rw [star_sub, star_mul, star_mul, hx.star_eq, hh.star_eq] at hpos
  rw [← sub_nonneg]
  have heq : (2 : ℕ) • (x * x * (x * x) + h * h * (h * h) + x * x * (h * h) + h * h * (x * x) +
        (2 : ℕ) • (x * (h * h) * x) + (2 : ℕ) • (h * (x * x) * h)) -
      ((x + h) * (x + h) * ((x + h) * (x + h)) + (x - h) * (x - h) * ((x - h) * (x - h))) =
      (2 : ℕ) • ((x * h - h * x) * (h * x - x * h)) := by
    noncomm_ring
  rw [heq]
  exact nsmul_nonneg hpos 2

private lemma groth_signs (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) :
    ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → K →L[ℂ] K), 0 < Fintype.card ι ∧
      (∀ i, x i ∈ M) ∧ (∀ i, IsSelfAdjoint (x i)) ∧
      ∑ i, ‖u (x i)‖ ^ 2 = (Fintype.card ι : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ∧
      (∀ a : K →L[ℂ] K, ∑ i, x i * a * x i = Fintype.card ι • ∑ j, h j * a * h j) ∧
      ∑ i, x i * x i * (x i * x i) ≤ Fintype.card ι •
        ((∑ j, h j * h j) * (∑ j, h j * h j) +
          (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j) := by
  intro n
  induction n with
  | zero =>
    intro h _ _
    refine ⟨Unit, inferInstance, fun _ => 0, by simp, fun _ => M.zero_mem,
      fun _ => IsSelfAdjoint.zero _, by simp, by simp, by simp⟩
  | succ n ih =>
    intro h hM hsa
    obtain ⟨ι, inst, x, hcard, hxM, hxsa, hu, hq, h4⟩ :=
      ih (fun j => h j.castSucc) (fun j => hM _) (fun j => hsa _)
    set g := h (Fin.last n) with hg
    set S := ∑ j : Fin n, h j.castSucc * h j.castSucc with hS
    set N := Fintype.card ι with hN
    have hgsa : IsSelfAdjoint g := hsa _
    have hx2 : ∑ i, x i * x i = N • S := by
      have := hq 1
      simpa using this
    refine ⟨ι ⊕ ι, inferInstance, Sum.elim (fun i => x i + g) (fun i => x i - g), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum]; omega
    · rintro (i | i)
      · exact add_mem (hxM i) (hM _)
      · exact sub_mem (hxM i) (hM _)
    · rintro (i | i)
      · exact (hxsa i).add hgsa
      · exact (hxsa i).sub hgsa
    · rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr, map_add, map_sub, groth_parallelogram]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hu, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      push_cast
      ring
    · intro a
      rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have ht : ∀ i, (x i + g) * a * (x i + g) + (x i - g) * a * (x i - g) =
          (2 : ℕ) • (x i * a * x i) + (2 : ℕ) • (g * a * g) := fun i => by noncomm_ring
      simp only [ht]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, hq a, Finset.sum_const, Finset.card_univ]
      simp only [← hN, ← hg]
      module
    · rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.card_sum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine (Finset.sum_le_sum fun i _ => groth_fourth (x i) g (hxsa i) hgsa).trans ?_
      have hmid : ∑ i, x i * (g * g) * x i = N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc :=
        hq (g * g)
      have hL : ∑ i, (2 : ℕ) • (x i * x i * (x i * x i) + g * g * (g * g) + x i * x i * (g * g) +
            g * g * (x i * x i) + (2 : ℕ) • (x i * (g * g) * x i) +
            (2 : ℕ) • (g * (x i * x i) * g)) =
          (2 : ℕ) • (∑ i, x i * x i * (x i * x i)) + (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) := by
        rw [← Finset.smul_sum]
        simp only [Finset.sum_add_distrib, ← Finset.smul_sum, hmid, ← Finset.sum_mul,
          ← Finset.mul_sum, hx2, Finset.sum_const, Finset.card_univ]
        rw [← hN]
        simp only [smul_mul_assoc, mul_smul_comm]
        module
      rw [hL]
      have hR : (N + N) • ((∑ j : Fin (n + 1), h j * h j) * (∑ j : Fin (n + 1), h j * h j) +
            (2 : ℕ) • ∑ j : Fin (n + 1), h j * (∑ k : Fin (n + 1), h k * h k) * h j) =
          (2 : ℕ) • (N • (S * S + (2 : ℕ) • ∑ j : Fin n, h j.castSucc * S * h j.castSucc)) +
          (2 : ℕ) • (N • (g * g * (g * g)) +
            N • (S * (g * g)) + N • (g * g * S) +
            (2 : ℕ) • (N • ∑ j : Fin n, h j.castSucc * (g * g) * h j.castSucc) +
            (2 : ℕ) • (N • (g * S * g))) + (4 * N) • (g * g * (g * g)) := by
        simp only [Fin.sum_univ_castSucc, ← hS, ← hg, mul_add, add_mul, Finset.sum_add_distrib]
        have : g * (g * g) * g = g * g * (g * g) := by noncomm_ring
        rw [this]
        module
      rw [hR]
      have hg4 : 0 ≤ g * g * (g * g) := by
        have := star_mul_self_nonneg (g * g)
        rwa [star_mul, hgsa.star_eq] at this
      have h5 := nsmul_le_nsmul_right h4 2
      have h6 := nsmul_nonneg hg4 (4 * N)
      calc _ ≤ _ := add_le_add_left h5 _
        _ ≤ _ := le_add_of_nonneg_right h6

private lemma groth_norm_fourth {n : ℕ} (h : Fin n → K →L[ℂ] K) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ‖(∑ j, h j * h j) * (∑ j, h j * h j) + (2 : ℕ) • ∑ j, h j * (∑ k, h k * h k) * h j‖ ≤
      3 * ‖∑ j, h j * h j‖ ^ 2 := by
  set S := ∑ j, h j * h j with hS
  have hsq : ∀ j, 0 ≤ h j * h j := fun j => by
    have := star_mul_self_nonneg (h j)
    rwa [(hsa j).star_eq] at this
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hsq j
  have hSle : S ≤ algebraMap ℝ (K →L[ℂ] K) ‖S‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self (IsSelfAdjoint.of_nonneg hS0)
  have h1 : 0 ≤ ∑ j, h j * S * h j := Finset.sum_nonneg fun j _ => by
    have := star_left_conjugate_nonneg hS0 (h j)
    rwa [(hsa j).star_eq] at this
  have h2 : ∑ j, h j * S * h j ≤ ‖S‖ • S := by
    rw [hS, Finset.smul_sum]
    apply Finset.sum_le_sum
    intro j _
    have := star_left_conjugate_le_conjugate hSle (h j)
    rw [(hsa j).star_eq] at this
    refine this.trans (le_of_eq ?_)
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
  have h3 : ‖∑ j, h j * S * h j‖ ≤ ‖S‖ ^ 2 := by
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le h1 h2).trans ?_
    rw [norm_smul, norm_norm, sq]
  have h4 : ‖S * S‖ ≤ ‖S‖ ^ 2 := by rw [sq]; exact norm_mul_le _ _
  have h5 : ‖(2 : ℕ) • ∑ j, h j * S * h j‖ ≤ 2 * ‖∑ j, h j * S * h j‖ := by
    rw [two_nsmul, two_mul]; exact norm_add_le _ _
  linarith [norm_add_le (S * S) ((2 : ℕ) • ∑ j, h j * S * h j)]

private lemma groth_trunc {x : K →L[ℂ] K} (hx : IsSelfAdjoint x) {s : ℝ} (hs : 0 < s) :
    ∃ f : ℝ → ℝ, ‖cfc f x‖ ≤ Real.sqrt s ∧
      (x - cfc f x) * (x - cfc f x) ≤ (16 * s)⁻¹ • (x * x * (x * x)) := by
  set l := Real.sqrt s with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr hs
  have hl2 : l ^ 2 = s := Real.sq_sqrt hs.le
  let f : ℝ → ℝ := fun t => max (-l) (min l t)
  have hf : Continuous f := by fun_prop
  refine ⟨f, ?_, ?_⟩
  · apply norm_cfc_le hl0.le
    intro t _
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hr : x - cfc f x = cfc (fun t => t - f t) x := by
      rw [cfc_sub (fun t : ℝ => t) f x continuousOn_id hf.continuousOn, cfc_id' ℝ x]
    have hr2 : (x - cfc f x) * (x - cfc f x) = cfc (fun t => (t - f t) * (t - f t)) x := by
      rw [hr]
      exact (cfc_mul (fun t : ℝ => t - f t) (fun t : ℝ => t - f t) x
        (continuous_id.sub hf).continuousOn (continuous_id.sub hf).continuousOn).symm
    have hx2 : x * x = cfc (fun t : ℝ => t * t) x := by
      rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) x continuousOn_id continuousOn_id, cfc_id' ℝ x]
    have hx4 : (16 * s)⁻¹ • (x * x * (x * x)) =
        cfc (fun t : ℝ => (16 * s)⁻¹ • (t * t * (t * t))) x := by
      rw [cfc_smul (16 * s)⁻¹ (fun t : ℝ => t * t * (t * t)) x (by fun_prop),
        cfc_mul (fun t : ℝ => t * t) (fun t : ℝ => t * t) x (by fun_prop) (by fun_prop), ← hx2]
    rw [hr2, hx4]
    apply cfc_mono _ (by fun_prop) (by fun_prop)
    intro t _
    change (t - f t) * (t - f t) ≤ (16 * s)⁻¹ * (t * t * (t * t))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity), ← hl2]
    have hkey : |t - f t| * (4 * l) ≤ t ^ 2 := by
      by_cases h1 : t ≤ -l
      · have hft : f t = -l := by
          simp only [f]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [hft, abs_of_nonpos (by linarith)]
        nlinarith [sq_nonneg (t + 2 * l)]
      · by_cases h2 : t ≤ l
        · have hft : f t = t := by
            simp only [f]; rw [min_eq_right h2, max_eq_right (by linarith)]
          rw [hft, sub_self, abs_zero, zero_mul]; positivity
        · have hft : f t = l := by
            simp only [f]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          rw [hft, abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg (t - 2 * l)]
    have hk2 := mul_self_le_mul_self (by positivity) hkey
    have habs : |t - f t| * |t - f t| = (t - f t) * (t - f t) := abs_mul_abs_self _
    calc (t - f t) * (t - f t) * (16 * l ^ 2)
        = |t - f t| * (4 * l) * (|t - f t| * (4 * l)) := by rw [← habs]; ring
      _ ≤ t ^ 2 * t ^ 2 := hk2
      _ = t * t * (t * t) := by ring

/-- `C` is an admissible constant for `u` on `M`. -/
private def GrothAdm (M : StarSubalgebra ℂ (K →L[ℂ] K)) (u : (K →L[ℂ] K) →L[ℂ] E) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K), (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
    ∑ j, ‖u (h j)‖ ^ 2 ≤ C * ‖∑ j, h j * h j‖

private lemma groth_improve {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) :
    GrothAdm M u (2 * B ^ 2 + 3 / 8 * C) := by
  intro n h hM hsa
  by_cases hS0 : ‖∑ j, h j * h j‖ = 0
  · have := hadm n h hM hsa
    rw [hS0, mul_zero] at this ⊢
    exact this
  obtain ⟨ι, inst, x, hcard, hxM, hxsa, hux, -, h4⟩ := groth_signs M u n h hM hsa
  have hN4 := groth_norm_fourth h hsa
  set s := ‖∑ j, h j * h j‖ with hs
  have hspos : 0 < s := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hS0)
  set N := Fintype.card ι
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hcard
  choose f hf1 hf2 using fun i => groth_trunc (hxsa i) hspos
  let y : ι → K →L[ℂ] K := fun i => cfc (f i) (x i)
  let r : ι → K →L[ℂ] K := fun i => x i - y i
  have hyM : ∀ i, y i ∈ M := fun i => hcfc _ (hxM i) _
  have hrM : ∀ i, r i ∈ M := fun i => sub_mem (hxM i) (hyM i)
  have hysa : ∀ i, IsSelfAdjoint (y i) := fun i => IsSelfAdjoint.cfc
  have hrsa : ∀ i, IsSelfAdjoint (r i) := fun i => (hxsa i).sub (hysa i)
  have hy2 : ∀ i, ‖u (y i)‖ ^ 2 ≤ B ^ 2 * s := fun i => by
    have h1 : ‖u (y i)‖ ≤ B * Real.sqrt s :=
      (hu _ (hyM i)).trans (mul_le_mul_of_nonneg_left (hf1 i) hB)
    calc ‖u (y i)‖ ^ 2 ≤ (B * Real.sqrt s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = B ^ 2 * s := by rw [mul_pow, Real.sq_sqrt hspos.le]
  have hx2 : ∀ i, ‖u (x i)‖ ^ 2 ≤ 2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2 := fun i => by
    have h1 : u (x i) = u (y i) + u (r i) := by rw [← map_add]; congr 1; simp [r]
    have h2 := groth_parallelogram (u (y i)) (u (r i))
    rw [h1]
    nlinarith [hy2 i, sq_nonneg ‖u (y i) - u (r i)‖]
  have hrr0 : 0 ≤ ∑ i, r i * r i := Finset.sum_nonneg fun i _ => by
    have := star_mul_self_nonneg (r i)
    rwa [(hrsa i).star_eq] at this
  have hrr : ‖∑ i, r i * r i‖ ≤ (16 * s)⁻¹ * (N * (3 * s ^ 2)) := by
    have h1 : ∑ i, r i * r i ≤ (16 * s)⁻¹ • ∑ i, x i * x i * (x i * x i) := by
      rw [Finset.smul_sum]; exact Finset.sum_le_sum fun i _ => hf2 i
    have h2 := h1.trans (smul_le_smul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹))
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le hrr0 h2).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (16 * s)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_nsmul_le).trans ?_
    exact mul_le_mul_of_nonneg_left hN4 hNpos.le
  have hur : ∑ i, ‖u (r i)‖ ^ 2 ≤ C * ‖∑ i, r i * r i‖ := by
    let e := Fintype.equivFin ι
    have := hadm N (fun j => r (e.symm j)) (fun j => hrM _) (fun j => hrsa _)
    rw [e.symm.sum_comp (fun i => ‖u (r i)‖ ^ 2), e.symm.sum_comp (fun i => r i * r i)] at this
    exact this
  have hsum : (N : ℝ) * ∑ j, ‖u (h j)‖ ^ 2 ≤ N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by
    rw [← hux]
    calc ∑ i, ‖u (x i)‖ ^ 2 ≤ ∑ i, (2 * (B ^ 2 * s) + 2 * ‖u (r i)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hx2 i
      _ = N * (2 * (B ^ 2 * s)) + 2 * ∑ i, ‖u (r i)‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.mul_sum]
      _ ≤ N * (2 * (B ^ 2 * s)) + 2 * (C * ((16 * s)⁻¹ * (N * (3 * s ^ 2)))) := by
          have := hur.trans (mul_le_mul_of_nonneg_left hrr hC)
          linarith
      _ = N * ((2 * B ^ 2 + 3 / 8 * C) * s) := by field_simp; ring
  exact le_of_mul_le_mul_left hsum hNpos

private lemma groth_four {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M)
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    {C : ℝ} (hC : 0 ≤ C) (hadm : GrothAdm M u C) : GrothAdm M u (4 * B ^ 2) := by
  have hiter : ∀ k : ℕ, GrothAdm M u (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) := by
    intro k
    induction k with
    | zero =>
      intro n h hM hsa
      refine (hadm n h hM hsa).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      nlinarith [sq_nonneg B]
    | succ k ih =>
      intro n h hM hsa
      refine (groth_improve hcfc hB hu (by positivity) ih n h hM hsa).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [pow_succ (3 / 8 : ℝ) k]
      nlinarith [sq_nonneg B]
  intro n h hM hsa
  have hlim : Filter.Tendsto (fun k : ℕ => (4 * B ^ 2 + (3 / 8 : ℝ) ^ k * C) * ‖∑ j, h j * h j‖)
      Filter.atTop (nhds ((4 * B ^ 2 + 0 * C) * ‖∑ j, h j * h j‖)) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const C).const_add
      _).mul_const _
  have := ge_of_tendsto' hlim (fun k => hiter k n h hM hsa)
  simpa using this

private lemma groth_functional {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (φ : (K →L[ℂ] K) →L[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ x ∈ M, ‖φ x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖φ (h j)‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
  set L := ∑ j, ‖φ (h j)‖ ^ 2 with hL
  set S := ∑ j, h j * h j with hS
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => sq_nonneg _
  let z : K →L[ℂ] K := ∑ j, (starRingEnd ℂ (φ (h j))) • h j
  have hzM : z ∈ M := sum_mem fun j _ => M.smul_mem (hM j) _
  have hφz : φ z = (L : ℂ) := by
    simp only [z, map_sum, map_smul, smul_eq_mul, hL, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrow : ∀ ξ : K, ∑ j, ‖h j ξ‖ ^ 2 ≤ ‖S‖ * ‖ξ‖ ^ 2 := by
    intro ξ
    have h1 : ∑ j, ‖h j ξ‖ ^ 2 = (⟪S ξ, ξ⟫_ℂ).re := by
      rw [hS, _root_.sum_apply, sum_inner, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hadj : ContinuousLinearMap.adjoint (h j) = h j := hsa j
      have h2 : ⟪(h j * h j) ξ, ξ⟫_ℂ = ⟪h j ξ, h j ξ⟫_ℂ := by
        change ⟪h j (h j ξ), ξ⟫_ℂ = _
        conv_lhs => rw [← hadj]
        rw [adjoint_inner_left, hadj]
      rw [h2, inner_self_eq_norm_sq_to_K]
      change _ = (((‖h j ξ‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1]
    calc (⟪S ξ, ξ⟫_ℂ).re ≤ ‖⟪S ξ, ξ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖S ξ‖ * ‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖S‖ * ‖ξ‖ * ‖ξ‖ := mul_le_mul_of_nonneg_right (S.le_opNorm ξ) (norm_nonneg _)
      _ = ‖S‖ * ‖ξ‖ ^ 2 := by ring
  have hz : ‖z‖ ≤ Real.sqrt (L * ‖S‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro ξ
    have h1 : ‖z ξ‖ ≤ ∑ j, ‖φ (h j)‖ * ‖h j ξ‖ := by
      simp only [z, _root_.sum_apply]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      change ‖(starRingEnd ℂ (φ (h j))) • (h j ξ)‖ = _
      rw [norm_smul, RCLike.norm_conj]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖φ (h j)‖) (fun j => ‖h j ξ‖)
    have h3 : ‖z ξ‖ ^ 2 ≤ L * ‖S‖ * ‖ξ‖ ^ 2 := by
      calc ‖z ξ‖ ^ 2 ≤ (∑ j, ‖φ (h j)‖ * ‖h j ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ L * ∑ j, ‖h j ξ‖ ^ 2 := h2
        _ ≤ L * (‖S‖ * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left (hrow ξ) hL0
        _ = _ := by ring
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
    exact h3
  have hfin : L ≤ B * Real.sqrt (L * ‖S‖) := by
    have h1 := (hφ z hzM).trans (mul_le_mul_of_nonneg_left hz hB)
    rwa [hφz, Complex.norm_real, Real.norm_of_nonneg hL0] at h1
  have hsq : L ^ 2 ≤ B ^ 2 * (L * ‖S‖) := by
    calc L ^ 2 ≤ (B * Real.sqrt (L * ‖S‖)) ^ 2 := pow_le_pow_left₀ hL0 hfin 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hL0 (norm_nonneg _))]
  rcases hL0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : L * L ≤ L * (B ^ 2 * ‖S‖) := by nlinarith
    exact le_of_mul_le_mul_left this h0

private lemma groth_finite [FiniteDimensional ℂ E] {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    {u : (K →L[ℂ] K) →L[ℂ] E} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) :
    GrothAdm M u (Module.finrank ℂ E * B ^ 2) := by
  intro n h hM hsa
  let b := stdOrthonormalBasis ℂ E
  have hb : ∀ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 ≤ B ^ 2 * ‖∑ j, h j * h j‖ := by
    intro i
    refine groth_functional ((innerSL ℂ (b i)).comp u) hB ?_ n h hM hsa
    intro x hx
    change ‖⟪b i, u x⟫_ℂ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, one_mul]
    exact hu x hx
  calc ∑ j, ‖u (h j)‖ ^ 2 = ∑ j, ∑ i, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => (b.sum_sq_norm_inner_right (u (h j))).symm
    _ = ∑ i, ∑ j, ‖⟪b i, u (h j)⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ _i : Fin (Module.finrank ℂ E), B ^ 2 * ‖∑ j, h j * h j‖ :=
        Finset.sum_le_sum fun i _ => hb i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Self-adjoint noncommutative little Grothendieck inequality with constant `4`. -/
private lemma groth_main {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖)
    (n : ℕ) (h : Fin n → K →L[ℂ] K) (hM : ∀ j, h j ∈ M) (hsa : ∀ j, IsSelfAdjoint (h j)) :
    ∑ j, ‖u (h j)‖ ^ 2 ≤ 4 * B ^ 2 * ‖∑ j, h j * h j‖ := by
  have hcfc : ∀ x ∈ M, ∀ f : ℝ → ℝ, cfc f x ∈ M := by
    intro x hx f
    change cfc f x ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := x) (b := Z) (hZ x hx) f).eq.symm
  let V : Submodule ℂ K := Submodule.span ℂ (Set.range fun j => u (h j))
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let u' : (K →L[ℂ] K) →L[ℂ] V := V.orthogonalProjectionOnto.comp u
  have hu' : ∀ x ∈ M, ‖u' x‖ ≤ B * ‖x‖ := fun x hx =>
    (V.norm_orthogonalProjectionOnto_apply_le (u x)).trans (hu x hx)
  have heq : ∀ j, ‖u' (h j)‖ = ‖u (h j)‖ := fun j => by
    have hm : u (h j) ∈ V := Submodule.subset_span ⟨j, rfl⟩
    change ‖V.starProjection (u (h j))‖ = _
    rw [Submodule.starProjection_eq_self_iff.mpr hm]
  have := groth_four hcfc hB hu' (by positivity) (groth_finite hB hu') n h hM hsa
  simpa only [heq] using this

end Groth

section SecB

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 (fun _ : Fin n => H) i))

private lemma diagOp_apply (n : ℕ) (T : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n T w i = T (w i) := rfl

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) :
    diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma isSelfAdjoint_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma isStarProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsStarProjection L.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection L, isSelfAdjoint_starProjection_sub L⟩

private lemma starProjection_norm_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsStarProjection P) (x : E) :
    ‖P x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint P = P := hP.isSelfAdjoint
  have hsq : ‖P x‖ ^ 2 ≤ ‖P x‖ * ‖x‖ := by
    have h1 : (‖P x‖ : ℝ) ^ 2 = RCLike.re ⟪P x, P x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖P x‖ ^ 2 = (((‖P x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
      calc ⟪P x, P x⟫_ℂ = ⟪ContinuousLinearMap.adjoint P (P x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(P * P) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪P x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖P x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖P x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H |
          (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private def centralizerStarSubalgebra (M : StarSubalgebra ℂ (H →L[ℂ] H)) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := Set.centralizer (M : Set (H →L[ℂ] H))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma exists_finite_rank_annihilator
    (M : StarSubalgebra ℂ (H →L[ℂ] H))
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ Z ∈ Set.centralizer (M : Set (H →L[ℂ] H)), ∑ i, ⟪Z (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  let S : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra M
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := isClosed_centralizer_wot (M : Set (H →L[ℂ] H))
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Matrix (Fin n) (Fin n) (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl


end SecB

section SecC

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def commSeminorm (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) : ℝ :=
  sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

omit [CompleteSpace K] in
private lemma commSeminorm_nonneg (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    0 ≤ commSeminorm M T := by
  apply Real.sSup_nonneg
  rintro r ⟨_, _, _, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace K] in
private lemma commSeminorm_bddAbove (M : Set (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
  refine ⟨2 * ‖T‖, ?_⟩
  rintro r ⟨Y, -, hY, rfl⟩
  calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖T‖ * ‖Y‖ := by ring
    _ ≤ 2 * ‖T‖ * 1 := mul_le_mul_of_nonneg_left hY (mul_nonneg (by norm_num) (norm_nonneg T))
    _ = 2 * ‖T‖ := mul_one _

private lemma norm_comm_le_commSeminorm {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T :=
  le_csSup (commSeminorm_bddAbove _ _) ⟨Y, hY, hYn, rfl⟩

private lemma norm_comm_le_commSeminorm_mul {M : StarSubalgebra ℂ (K →L[ℂ] K)} {T Y : K →L[ℂ] K}
    (hY : Y ∈ M) :
    ‖T * Y - Y * T‖ ≤ commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Y‖ := by
  by_cases h0 : Y = 0
  · simp [h0]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.mpr h0
  set Y1 : K →L[ℂ] K := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y
  have hY1M : Y1 ∈ M := M.smul_mem hY _
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hb := norm_comm_le_commSeminorm (T := T) hY1M hY1n
  have hrew : T * Y1 - Y1 * T = ((‖Y‖⁻¹ : ℝ) : ℂ) • (T * Y - Y * T) := by
    simp only [Y1, mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [hrew, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hb
  rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

private lemma norm_le_of_selfAdjoint_abs_re_inner_le {D : K →L[ℂ] K} (hD : IsSelfAdjoint D)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : K, |RCLike.re ⟪D x, x⟫_ℂ| ≤ c * ‖x‖ ^ 2) :
    ‖D‖ ≤ c := by
  have hsym : ∀ x y : K, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ := fun x y => by
    have hsa : ContinuousLinearMap.adjoint D = D := hD
    rw [← adjoint_inner_right, hsa]
  have hre : ∀ x y : K, RCLike.re ⟪D x, y⟫_ℂ ≤ c / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have hpol : 4 * RCLike.re ⟪D x, y⟫_ℂ =
        RCLike.re ⟪D (x + y), x + y⟫_ℂ - RCLike.re ⟪D (x - y), x - y⟫_ℂ := by
      have h1 : ⟪D (x + y), x + y⟫_ℂ = ⟪D x, x⟫_ℂ + ⟪D x, y⟫_ℂ + ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_add, inner_add_left, inner_add_right]; ring
      have h2 : ⟪D (x - y), x - y⟫_ℂ = ⟪D x, x⟫_ℂ - ⟪D x, y⟫_ℂ - ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_sub, inner_sub_left, inner_sub_right]; ring
      have h3 : RCLike.re ⟪D y, x⟫_ℂ = RCLike.re ⟪D x, y⟫_ℂ := by
        rw [hsym y x, ← inner_conj_symm]
        exact Complex.conj_re _
      rw [h1, h2]
      simp only [map_add, map_sub, h3]
      ring
    have hb1 := (le_abs_self _).trans (h (x + y))
    have hb2 := (neg_le_abs _).trans (h (x - y))
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℂ x y
      nlinarith
    nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  by_cases hDx : D x = 0
  · simp [hDx, mul_nonneg hc (norm_nonneg x)]
  by_cases hx : x = 0
  · simp [hx]
  have hDx_pos : 0 < ‖D x‖ := norm_pos_iff.mpr hDx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set y : K := ((‖x‖ / ‖D x‖ : ℝ) : ℂ) • D x
  have hy_norm : ‖y‖ = ‖x‖ := by
    simp [y, norm_smul, abs_of_nonneg (div_nonneg hx_pos.le hDx_pos.le)]
    field_simp
  have hinner : RCLike.re ⟪D x, y⟫_ℂ = ‖x‖ * ‖D x‖ := by
    simp only [y, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((((‖x‖ / ‖D x‖ : ℝ) : ℂ) * ((‖D x‖ : ℂ) ^ 2)).re) = ‖x‖ * ‖D x‖
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have hbound := hre x y
  rw [hinner, hy_norm] at hbound
  nlinarith

private lemma re_inner_self_eq_norm_sq (x : K) :
    (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (((‖x‖ : ℝ) : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Regularized square root and inverse square root of a positive operator `A ∈ M` via `cfc`. -/
private lemma exists_reg_sqrt {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {A : K →L[ℂ] K} (hAM : A ∈ M) (hA_nonneg : 0 ≤ A) (hA_sa : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h hinv : K →L[ℂ] K,
      h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
      h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
      hinv * h = 1 ∧ h * hinv = 1 := by
  let f : ℝ → ℝ := fun s => Real.sqrt (max 0 s + ε ^ 2)
  let g : ℝ → ℝ := fun s => (Real.sqrt (max 0 s + ε ^ 2))⁻¹
  have hpos : ∀ s : ℝ, 0 < max 0 s + ε ^ 2 := fun s =>
    add_pos_of_nonneg_of_pos (le_max_left 0 s) (sq_pos_of_pos hε)
  have hf_cont : Continuous f :=
    Real.continuous_sqrt.comp ((continuous_const.max continuous_id).add continuous_const)
  have hg_cont : Continuous g :=
    hf_cont.inv₀ (fun s => (Real.sqrt_pos.mpr (hpos s)).ne')
  let h : K →L[ℂ] K := cfc f A
  let hinv : K →L[ℂ] K := cfc g A
  have hhM : h ∈ M := by
    change h ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) f).eq.symm
  have hhinvM : hinv ∈ M := by
    change hinv ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    intro Z hZ
    exact (Commute.cfc_real (a := A) (b := Z) (hZ A hAM) g).eq.symm
  have hh_sa : IsSelfAdjoint h := IsSelfAdjoint.cfc (a := A) (f := f)
  have hhinv_sa : IsSelfAdjoint hinv := IsSelfAdjoint.cfc (a := A) (f := g)
  have hhh : h * h = A + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
    have hmul : h * h = cfc (fun s => f s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := f)
        (hf := hf_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * f s) A = cfc (fun s : ℝ => s + ε ^ 2) A := by
      apply cfc_congr
      intro s hs
      have hs0 : 0 ≤ s := spectrum_nonneg_of_nonneg hA_nonneg hs
      simp only [f, max_eq_right hs0]
      exact Real.mul_self_sqrt (add_nonneg hs0 (sq_nonneg ε))
    have hadd : cfc (fun s : ℝ => s + ε ^ 2) A = A + algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) := by
      have h0 := cfc_add_const (R := ℝ) (ε ^ 2) (fun s : ℝ => s) A
      rw [h0, cfc_id' ℝ A]
    have halg : algebraMap ℝ (K →L[ℂ] K) (ε ^ 2) = ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) := by
      rw [Algebra.algebraMap_eq_smul_one]
      ext x
      change (ε ^ 2 : ℝ) • x = ((ε ^ 2 : ℝ) : ℂ) • x
      exact (Complex.coe_smul _ _).symm
    rw [hmul, hcongr, hadd, halg]
  have hhinv_h : hinv * h = 1 := by
    have hmul : hinv * h = cfc (fun s => g s * f s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := g) (g := f)
        (hf := hg_cont.continuousOn) (hg := hf_cont.continuousOn)).symm
    have hcongr : cfc (fun s => g s * f s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  have hh_hinv : h * hinv = 1 := by
    have hmul : h * hinv = cfc (fun s => f s * g s) A :=
      (cfc_mul (R := ℝ) (a := A) (f := f) (g := g)
        (hf := hf_cont.continuousOn) (hg := hg_cont.continuousOn)).symm
    have hcongr : cfc (fun s => f s * g s) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      apply cfc_congr
      intro s _
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos s)).ne'
    rw [hmul, hcongr, cfc_const_one ℝ A]
  exact ⟨h, hinv, hhM, hhinvM, hh_sa, hhinv_sa, hhh, hhinv_h, hh_hinv⟩

private lemma inner_star_mul_self (a : K →L[ℂ] K) (z : K) :
    ⟪(star a * a) z, z⟫_ℂ = ⟪a z, a z⟫_ℂ := by
  change ⟪ContinuousLinearMap.adjoint a (a z), z⟫_ℂ = ⟪a z, a z⟫_ℂ
  rw [adjoint_inner_left]

private lemma column_derivation_bound
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (η : K) (n : ℕ) (c : Fin n → K →L[ℂ] K)
    (hcM : ∀ j, c j ∈ M) (hcol : ∀ z : K, ∑ j : Fin n, ‖c j z‖ ^ 2 ≤ ‖z‖ ^ 2) :
    ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
      2 * (1 + C) * (commSeminorm (M : Set (K →L[ℂ] K)) T * ‖η‖) ^ 2 := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hB_nn : 0 ≤ δ * ‖η‖ := mul_nonneg hδ_nn (norm_nonneg η)
  let u_map : (K →L[ℂ] K) →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun Y => (T * Y - Y * T) η
        map_add' := fun X Y => by
          simp [mul_add, add_mul, sub_add_sub_comm]
        map_smul' := fun r X => by
          have : T * (r • X) - (r • X) * T = r • (T * X - X * T) := by
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
          change (T * (r • X) - (r • X) * T) η = r • ((T * X - X * T) η)
          rw [this]; rfl }
      (2 * ‖T‖ * ‖η‖)
      (fun Y => by
        change ‖(T * Y - Y * T) η‖ ≤ 2 * ‖T‖ * ‖η‖ * ‖Y‖
        calc ‖(T * Y - Y * T) η‖ ≤ ‖T * Y - Y * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖T * Y‖ + ‖Y * T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg η)
          _ ≤ (‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖) * ‖η‖ :=
              mul_le_mul_of_nonneg_right (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
                (norm_nonneg η)
          _ = 2 * ‖T‖ * ‖η‖ * ‖Y‖ := by ring)
  have hu_bound : ∀ x ∈ M, ‖u_map x‖ ≤ (δ * ‖η‖) * ‖x‖ := by
    intro x hx
    change ‖(T * x - x * T) η‖ ≤ (δ * ‖η‖) * ‖x‖
    calc ‖(T * x - x * T) η‖ ≤ ‖T * x - x * T‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (δ * ‖x‖) * ‖η‖ :=
          mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm_mul hx) (norm_nonneg η)
      _ = (δ * ‖η‖) * ‖x‖ := by ring
  have heps : ∀ ε : ℝ, 0 < ε →
      ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by
    intro ε hε
    have hex : ∀ j : Fin n, ∃ h hinv : K →L[ℂ] K,
        h ∈ M ∧ hinv ∈ M ∧ IsSelfAdjoint h ∧ IsSelfAdjoint hinv ∧
        h * h = star (c j) * c j + ((ε ^ 2 : ℝ) : ℂ) • (1 : K →L[ℂ] K) ∧
        hinv * h = 1 ∧ h * hinv = 1 := fun j =>
      exists_reg_sqrt hVNA (mul_mem (star_mem (hcM j)) (hcM j))
        (star_mul_self_nonneg (c j)) (IsSelfAdjoint.star_mul_self (c j)) hε
    choose h hinv hhM hhinvM hh_sa hhinv_sa hhh hhinv_h hh_hinv using hex
    let v : Fin n → K →L[ℂ] K := fun j => c j * hinv j
    have hvM : ∀ j, v j ∈ M := fun j => M.mul_mem (hcM j) (hhinvM j)
    have hh_norm_sq : ∀ (j : Fin n) (z : K), ‖h j z‖ ^ 2 = ‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2 := by
      intro j z
      have h1_eq : ⟪h j z, h j z⟫_ℂ = ⟪(h j * h j) z, z⟫_ℂ := by
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        calc ⟪h j z, h j z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
              rw [← adjoint_inner_left]
          _ = ⟪(h j * h j) z, z⟫_ℂ := by rw [hsa]; rfl
      have hre := congrArg Complex.re h1_eq
      rw [re_inner_self_eq_norm_sq, hhh j] at hre
      simp only [_root_.add_apply, _root_.smul_apply,
        one_apply_eq_self, inner_add_left, inner_smul_left,
        inner_star_mul_self, Complex.add_re, Complex.conj_ofReal,
        Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
      exact hre
    have hv_norm : ∀ j, ‖v j‖ ≤ 1 := by
      intro j
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z; rw [one_mul]
      have hsq : ‖v j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        have h1_le : ‖c j (hinv j z)‖ ^ 2 ≤ ‖h j (hinv j z)‖ ^ 2 := by
          rw [hh_norm_sq j (hinv j z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv j z‖)]
        have h2_eq : h j (hinv j z) = z := by
          change (h j * hinv j) z = z
          rw [hh_hinv j]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      nlinarith [norm_nonneg (v j z), norm_nonneg z]
    have hvc : ∀ j, c j = v j * h j := fun j => by
      dsimp only [v]
      rw [mul_assoc, hhinv_h j, mul_one]
    have hterm_le : ∀ j, ‖(T * c j - c j * T) η‖ ^ 2 ≤
        2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2 := by
      intro j
      have hderiv : T * c j - c j * T =
          (T * v j - v j * T) * h j + v j * (T * h j - h j * T) := by
        rw [hvc j]; noncomm_ring
      have htri : ‖(T * c j - c j * T) η‖ ≤
          ‖(T * v j - v j * T) (h j η)‖ + ‖v j ((T * h j - h j * T) η)‖ := by
        rw [hderiv]; exact norm_add_le _ _
      have hb1 : ‖(T * v j - v j * T) (h j η)‖ ≤ δ * ‖h j η‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_comm_le_commSeminorm (hvM j) (hv_norm j)) (norm_nonneg _))
      have hb2 : ‖v j ((T * h j - h j * T) η)‖ ≤ ‖u_map (h j)‖ := by
        calc ‖v j ((T * h j - h j * T) η)‖ ≤ ‖v j‖ * ‖(T * h j - h j * T) η‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ 1 * ‖u_map (h j)‖ :=
              mul_le_mul_of_nonneg_right (hv_norm j) (norm_nonneg _)
          _ = ‖u_map (h j)‖ := one_mul _
      have hle : ‖(T * c j - c j * T) η‖ ≤ δ * ‖h j η‖ + ‖u_map (h j)‖ :=
        htri.trans (add_le_add hb1 hb2)
      nlinarith [norm_nonneg ((T * c j - c j * T) η),
        mul_nonneg hδ_nn (norm_nonneg (h j η)), norm_nonneg (u_map (h j)),
        sq_nonneg (δ * ‖h j η‖ - ‖u_map (h j)‖)]
    have hsum_h_eta : ∑ j : Fin n, ‖h j η‖ ^ 2 ≤ (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by
      calc ∑ j : Fin n, ‖h j η‖ ^ 2
          = ∑ j : Fin n, (‖c j η‖ ^ 2 + ε ^ 2 * ‖η‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j η
        _ = (∑ j : Fin n, ‖c j η‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖η‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖η‖ ^ 2) := by linarith [hcol η]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2 := by ring
    have hsum_h2_norm : ‖∑ j : Fin n, h j * h j‖ ≤ 1 + (n : ℝ) * ε ^ 2 := by
      have hsa_sum : IsSelfAdjoint (∑ j : Fin n, h j * h j) := by
        change star (∑ j : Fin n, h j * h j) = ∑ j : Fin n, h j * h j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [star_mul, (hh_sa j).star_eq]
      apply norm_le_of_selfAdjoint_abs_re_inner_le hsa_sum (by positivity)
      intro z
      have hinner_eq : RCLike.re ⟪(∑ j : Fin n, h j * h j) z, z⟫_ℂ =
          ∑ j : Fin n, ‖h j z‖ ^ 2 := by
        rw [_root_.sum_apply, sum_inner, map_sum]
        apply Finset.sum_congr rfl; intro j _
        have hsa : ContinuousLinearMap.adjoint (h j) = h j := hh_sa j
        have h1_eq : ⟪(h j * h j) z, z⟫_ℂ = ⟪h j z, h j z⟫_ℂ := by
          calc ⟪(h j * h j) z, z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (h j) (h j z), z⟫_ℂ := by
                rw [hsa]; rfl
            _ = ⟪h j z, h j z⟫_ℂ := adjoint_inner_left _ _ _
        rw [h1_eq]
        exact re_inner_self_eq_norm_sq (h j z)
      rw [hinner_eq]
      have hnn : 0 ≤ ∑ j : Fin n, ‖h j z‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [abs_of_nonneg hnn]
      calc ∑ j : Fin n, ‖h j z‖ ^ 2
          = ∑ j : Fin n, (‖c j z‖ ^ 2 + ε ^ 2 * ‖z‖ ^ 2) :=
              Finset.sum_congr rfl fun j _ => hh_norm_sq j z
        _ = (∑ j : Fin n, ‖c j z‖ ^ 2) + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
        _ ≤ ‖z‖ ^ 2 + (n : ℝ) * (ε ^ 2 * ‖z‖ ^ 2) := by linarith [hcol z]
        _ = (1 + (n : ℝ) * ε ^ 2) * ‖z‖ ^ 2 := by ring
    have hnclgi : ∑ j : Fin n, ‖u_map (h j)‖ ^ 2 ≤
        C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) :=
      (h1 K M hVNA u_map (δ * ‖η‖) hB_nn hu_bound n h hhM hh_sa).trans
        (mul_le_mul_of_nonneg_left hsum_h2_norm (mul_nonneg hC.le (sq_nonneg _)))
    calc ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
        ≤ ∑ j : Fin n, (2 * δ ^ 2 * ‖h j η‖ ^ 2 + 2 * ‖u_map (h j)‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm_le j
      _ = 2 * δ ^ 2 * (∑ j : Fin n, ‖h j η‖ ^ 2) + 2 * (∑ j : Fin n, ‖u_map (h j)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * δ ^ 2 * ((1 + (n : ℝ) * ε ^ 2) * ‖η‖ ^ 2) +
            2 * (C * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2)) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hsum_h_eta (mul_nonneg (by norm_num) (sq_nonneg δ)))
              (mul_le_mul_of_nonneg_left hnclgi (by norm_num))
      _ = 2 * (1 + C) * (δ * ‖η‖) ^ 2 * (1 + (n : ℝ) * ε ^ 2) := by ring
  by_contra hlt
  push Not at hlt
  set L := ∑ j : Fin n, ‖(T * c j - c j * T) η‖ ^ 2
  set R := 2 * (1 + C) * (δ * ‖η‖) ^ 2
  have hR_nn : 0 ≤ R := by positivity
  set d := L - R
  have hd_pos : 0 < d := by linarith
  set denom := 2 * (R * (n : ℝ) + 1)
  have hdenom_pos : 0 < denom := by positivity
  set ε := Real.sqrt (d / denom)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hd_pos hdenom_pos)
  have hε_sq : ε ^ 2 = d / denom := Real.sq_sqrt (div_nonneg hd_pos.le hdenom_pos.le)
  have hbd := heps ε hε_pos
  have hR_n : R * ((n : ℝ) * ε ^ 2) ≤ d / 2 := by
    rw [hε_sq]
    have hle : R * (n : ℝ) ≤ R * (n : ℝ) + 1 := by linarith
    have hmul : R * ((n : ℝ) * (d / denom)) = (R * (n : ℝ)) * d / (2 * (R * (n : ℝ) + 1)) := by
      dsimp only [denom]; ring
    rw [hmul, div_le_div_iff₀ hdenom_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  linarith

private lemma amplified_comm_bound_of_cyclic
    {C : ℝ} (hC : 0 < C)
    (h1 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (M : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M →
      ∀ (u : (K →L[ℂ] K) →L[ℂ] K) (B : ℝ), 0 ≤ B →
        (∀ x ∈ M, ‖u x‖ ≤ B * ‖x‖) →
        ∀ (n : ℕ) (h : Fin n → K →L[ℂ] K),
          (∀ j, h j ∈ M) → (∀ j, IsSelfAdjoint (h j)) →
          ∑ j : Fin n, ‖u (h j)‖ ^ 2 ≤ C * B ^ 2 * ‖∑ j : Fin n, h j * h j‖)
    {M : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    {ξ : K} (p : K →L[ℂ] K) (hpM : ∀ x ∈ M, p * x = x * p) (hp1 : ‖p‖ ≤ 1) (hidem : p * p = p)
    (hCyc : ∀ w : K, p w ∈ closure (Set.range (fun x : M => (x : K →L[ℂ] K) ξ)))
    (T : K →L[ℂ] K) (hTp : T * p = T) (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
    (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K))
    (hX : ∀ i j, X i j ∈ M) (hD : ∀ w i, D w i = T (w i))
    (hQ : ∀ w i, Q w i = ∑ j, X i j (w j)) :
    ‖D * Q - Q * D‖ ≤
      2 * Real.sqrt (2 * (1 + C)) * commSeminorm (M : Set (K →L[ℂ] K)) T * ‖Q‖ := by
  set δ := commSeminorm (M : Set (K →L[ℂ] K)) T
  set K_col := Real.sqrt (2 * (1 + C))
  set B := 2 * K_col * δ
  have hδ_nn : 0 ≤ δ := commSeminorm_nonneg _ _
  have hK_nn : 0 ≤ K_col := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := by positivity
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hinner_bound0 : ∀ w v : PiLp 2 (fun _ : Fin n => K), (∀ j, p (w j) = w j) →
      ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖w‖ * ‖v‖ := by
    intro w v hpw
    have heps : ∀ ε : ℝ, 0 < ε →
        ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤
          B * ‖Q‖ * ‖w‖ * ‖v‖ +
            (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by
      intro ε hε
      have happrox : ∀ j : Fin n, ∃ a : M, ‖w j - (a : K →L[ℂ] K) ξ‖ < ε := by
        intro j
        have h0 := hCyc (w j)
        rw [hpw j] at h0
        obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp h0 ε hε
        exact ⟨a, by rwa [dist_eq_norm] at ha⟩
      choose a_sub ha_dist using happrox
      let a : Fin n → K →L[ℂ] K := fun j => (a_sub j : K →L[ℂ] K)
      have haM : ∀ j, a j ∈ M := fun j => (a_sub j).2
      let w' : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => a j ξ)
      have hw_diff : ‖w - w'‖ ≤ Real.sqrt (n : ℝ) * ε := by
        have hsq : ‖w - w'‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * ε) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          calc ∑ j : Fin n, ‖(w - w') j‖ ^ 2
              = ∑ j : Fin n, ‖w j - a j ξ‖ ^ 2 := rfl
            _ ≤ ∑ _j : Fin n, ε ^ 2 :=
                Finset.sum_le_sum fun j _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (ha_dist j).le 2
            _ = (n : ℝ) * ε ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [norm_nonneg (w - w'), mul_nonneg (Real.sqrt_nonneg (n : ℝ)) hε.le]
      have hw'_le : ‖w'‖ ≤ ‖w‖ + Real.sqrt (n : ℝ) * ε := by
        have h1_tri : ‖w'‖ ≤ ‖w‖ + ‖w - w'‖ := by
          calc ‖w'‖ = ‖w - (w - w')‖ := by abel_nf
            _ ≤ ‖w‖ + ‖w - w'‖ := norm_sub_le _ _
        linarith
      let A : K →L[ℂ] K := ∑ j : Fin n, star (a j) * a j
      have hAM : A ∈ M := M.sum_mem fun j _ => M.mul_mem (M.star_mem' (haM j)) (haM j)
      have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun j _ => star_mul_self_nonneg (a j)
      have hA_sa : IsSelfAdjoint A := by
        change star (∑ j : Fin n, star (a j) * a j) = ∑ j : Fin n, star (a j) * a j
        rw [star_sum]
        apply Finset.sum_congr rfl; intro j _
        exact (IsSelfAdjoint.star_mul_self (a j)).star_eq
      obtain ⟨h, hinv, hhM, hhinvM, hh_sa, _hhinv_sa, hhh, hhinv_h, hh_hinv⟩ :=
        exists_reg_sqrt hVNA hAM hA_nonneg hA_sa hε
      have hh_norm_sq : ∀ z : K, ‖h z‖ ^ 2 = (∑ j : Fin n, ‖a j z‖ ^ 2) + ε ^ 2 * ‖z‖ ^ 2 := by
        intro z
        have h1_eq : ⟪h z, h z⟫_ℂ = ⟪(h * h) z, z⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint h = h := hh_sa
          calc ⟪h z, h z⟫_ℂ = ⟪ContinuousLinearMap.adjoint h (h z), z⟫_ℂ := by
                rw [← adjoint_inner_left]
            _ = ⟪(h * h) z, z⟫_ℂ := by rw [hsa]; rfl
        have hre := congrArg Complex.re h1_eq
        rw [re_inner_self_eq_norm_sq, hhh] at hre
        simp only [A, _root_.add_apply, _root_.sum_apply,
          _root_.smul_apply, one_apply_eq_self,
          inner_add_left, sum_inner, inner_smul_left, inner_star_mul_self,
          Complex.add_re, Complex.re_sum, Complex.conj_ofReal,
          Complex.re_ofReal_mul, re_inner_self_eq_norm_sq] at hre
        exact hre
      let ta : Fin n → K →L[ℂ] K := fun j => a j * hinv
      have htaM : ∀ j, ta j ∈ M := fun j => M.mul_mem (haM j) hhinvM
      set η : K := h ξ
      have hta_eta : ∀ j, ta j η = a j ξ := fun j => by
        change (a j * hinv * h) ξ = a j ξ
        rw [mul_assoc, hhinv_h, mul_one]
      have hta_col : ∀ z : K, ∑ j : Fin n, ‖ta j z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        have h1_le : ∑ j : Fin n, ‖a j (hinv z)‖ ^ 2 ≤ ‖h (hinv z)‖ ^ 2 := by
          rw [hh_norm_sq (hinv z)]
          linarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖hinv z‖)]
        have h2_eq : h (hinv z) = z := by
          change (h * hinv) z = z; rw [hh_hinv]; rfl
        rw [h2_eq] at h1_le
        exact h1_le
      have hη_le : ‖η‖ ≤ ‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε := by
        have hsq : ‖η‖ ^ 2 = ‖w'‖ ^ 2 + ε ^ 2 * ‖ξ‖ ^ 2 := by
          rw [hh_norm_sq ξ, PiLp.norm_sq_eq_of_L2]
        have h1_le : ‖η‖ ≤ ‖w'‖ + ε * ‖ξ‖ := by
          nlinarith [norm_nonneg η, norm_nonneg w', mul_nonneg hε.le (norm_nonneg ξ)]
        linarith
      let y : Fin n → K →L[ℂ] K := fun i => ((‖Q‖⁻¹ : ℝ) : ℂ) • ∑ j : Fin n, X i j * ta j
      have hyM : ∀ i, y i ∈ M := fun i =>
        M.smul_mem (M.sum_mem fun j _ => M.mul_mem (hX i j) (htaM j)) _
      have hy_col : ∀ z : K, ∑ i : Fin n, ‖y i z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        intro z
        let vz : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => ta j z)
        have hQvz : ∀ i, Q vz i = (∑ j : Fin n, X i j * ta j) z := by
          intro i
          rw [hQ vz i, _root_.sum_apply]
          rfl
        have hQvz_sq : ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := by
          calc ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2
              = ∑ i : Fin n, ‖Q vz i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hQvz i]
            _ = ‖Q vz‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
            _ ≤ (‖Q‖ * ‖vz‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (Q.le_opNorm vz) 2
            _ = ‖Q‖ ^ 2 * (∑ j : Fin n, ‖ta j z‖ ^ 2) := by
                rw [mul_pow, PiLp.norm_sq_eq_of_L2]
            _ ≤ ‖Q‖ ^ 2 * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left (hta_col z) (sq_nonneg ‖Q‖)
        calc ∑ i : Fin n, ‖y i z‖ ^ 2
            = ∑ i : Fin n, (‖Q‖⁻¹ ^ 2 * ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2) := by
                apply Finset.sum_congr rfl; intro i _
                dsimp only [y]
                rw [_root_.smul_apply, norm_smul, Complex.norm_real,
                  Real.norm_of_nonneg (inv_nonneg.mpr hQ_pos.le), mul_pow]
          _ = ‖Q‖⁻¹ ^ 2 * ∑ i : Fin n, ‖(∑ j : Fin n, X i j * ta j) z‖ ^ 2 := by
                rw [← Finset.mul_sum]
          _ ≤ ‖Q‖⁻¹ ^ 2 * (‖Q‖ ^ 2 * ‖z‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hQvz_sq (sq_nonneg _)
          _ = ‖z‖ ^ 2 := by field_simp [hQ_pos.ne']
      let d_ta_vec : PiLp 2 (fun _ : Fin n => K) :=
        WithLp.toLp 2 (fun j => (T * ta j - ta j * T) η)
      have hdecomp : ⟪(D * Q - Q * D) w', v⟫_ℂ =
          ((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) -
            ⟪Q d_ta_vec, v⟫_ℂ := by
        rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i _
        have hLHS_i : ((D * Q - Q * D) w') i =
            ∑ j : Fin n, (T * X i j - X i j * T) (ta j η) := by
          change D (Q w') i - Q (D w') i = _
          rw [hD (Q w') i, hQ w' i, hQ (D w') i, map_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          rw [hD w' j]
          change T (X i j (a j ξ)) - X i j (T (a j ξ)) = T (X i j (ta j η)) - X i j (T (ta j η))
          rw [hta_eta j]
        have hRHS1_i : ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) =
            ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) η := by
          have hcomm_y : ((‖Q‖ : ℝ) : ℂ) • (T * y i - y i * T) =
              ∑ j : Fin n, (T * (X i j * ta j) - (X i j * ta j) * T) := by
            dsimp only [y]
            rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
              ← Complex.ofReal_mul, mul_inv_cancel₀ hQ_pos.ne', Complex.ofReal_one, one_smul,
              Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          simpa using congrArg (fun F : K →L[ℂ] K => F η) hcomm_y
        have hRHS2_i : Q d_ta_vec i = ∑ j : Fin n, (X i j * (T * ta j - ta j * T)) η := by
          rw [hQ d_ta_vec i]; rfl
        have hvec_eq : ((D * Q - Q * D) w') i =
            ((‖Q‖ : ℝ) : ℂ) • ((T * y i - y i * T) η) - Q d_ta_vec i := by
          rw [hLHS_i, hRHS1_i, hRHS2_i, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          have hid : (T * X i j - X i j * T) * ta j =
              (T * (X i j * ta j) - (X i j * ta j) * T) - X i j * (T * ta j - ta j * T) := by
            noncomm_ring
          exact congrArg (fun F : K →L[ℂ] K => F η) hid
        rw [hvec_eq, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
      have hcol_y : ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n y hyM hy_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ i : Fin n, ‖(T * y i - y i * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hcol_ta : ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
        have hb := column_derivation_bound hC h1 hVNA T η n ta htaM hta_col
        have hsq : K_col ^ 2 = 2 * (1 + C) := Real.sq_sqrt (by positivity)
        calc ∑ j : Fin n, ‖(T * ta j - ta j * T) η‖ ^ 2
            ≤ 2 * (1 + C) * (δ * ‖η‖) ^ 2 := hb
          _ = K_col ^ 2 * (δ * ‖η‖) ^ 2 := by rw [hsq]
          _ = (K_col * δ * ‖η‖) ^ 2 := by ring
      have hterm1 : ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ ≤
          K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hQ_pos.le]
        let dy_vec : PiLp 2 (fun _ : Fin n => K) :=
          WithLp.toLp 2 (fun i => (T * y i - y i * T) η)
        have hsum_inner : ∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ = ⟪dy_vec, v⟫_ℂ := by
          rw [PiLp.inner_apply]
        have hdy_le : ‖dy_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖dy_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_y
          nlinarith [norm_nonneg dy_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        rw [hsum_inner]
        calc ‖Q‖ * ‖⟪dy_vec, v⟫_ℂ‖ ≤ ‖Q‖ * (‖dy_vec‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hQ_pos.le
          _ ≤ ‖Q‖ * ((K_col * δ * ‖η‖) * ‖v‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdy_le (norm_nonneg v)) hQ_pos.le
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hterm2 : ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by
        have hdta_le : ‖d_ta_vec‖ ≤ K_col * δ * ‖η‖ := by
          have hsq : ‖d_ta_vec‖ ^ 2 ≤ (K_col * δ * ‖η‖) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]; exact hcol_ta
          nlinarith [norm_nonneg d_ta_vec, mul_nonneg (mul_nonneg hK_nn hδ_nn) (norm_nonneg η)]
        calc ‖⟪Q d_ta_vec, v⟫_ℂ‖ ≤ ‖Q d_ta_vec‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖Q‖ * ‖d_ta_vec‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (Q.le_opNorm _) (norm_nonneg v)
          _ ≤ (‖Q‖ * (K_col * δ * ‖η‖)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdta_le hQ_pos.le) (norm_nonneg v)
          _ = K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ := by ring
      have hw'_bound : ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ := by
        rw [hdecomp]
        calc ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ) - ⟪Q d_ta_vec, v⟫_ℂ‖
            ≤ ‖((‖Q‖ : ℝ) : ℂ) * (∑ i : Fin n, ⟪(T * y i - y i * T) η, v i⟫_ℂ)‖ +
                ‖⟪Q d_ta_vec, v⟫_ℂ‖ := norm_sub_le _ _
          _ ≤ K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ + K_col * δ * ‖Q‖ * ‖η‖ * ‖v‖ :=
              add_le_add hterm1 hterm2
          _ = B * ‖Q‖ * ‖η‖ * ‖v‖ := by dsimp only [B]; ring
      have hdiff_bound : ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ ≤
          ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
        calc ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖
            ≤ ‖(D * Q - Q * D) (w - w')‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖D * Q - Q * D‖ * ‖w - w'‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right ((D * Q - Q * D).le_opNorm _) (norm_nonneg v)
          _ ≤ (‖D * Q - Q * D‖ * (Real.sqrt (n : ℝ) * ε)) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hw_diff (norm_nonneg _)) (norm_nonneg v)
          _ = ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by ring
      have hsplit : ⟪(D * Q - Q * D) w, v⟫_ℂ =
          ⟪(D * Q - Q * D) w', v⟫_ℂ + ⟪(D * Q - Q * D) (w - w'), v⟫_ℂ := by
        rw [← inner_add_left, ← map_add, add_sub_cancel]
      calc ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
          ≤ ‖⟪(D * Q - Q * D) w', v⟫_ℂ‖ + ‖⟪(D * Q - Q * D) (w - w'), v⟫_ℂ‖ := by
              rw [hsplit]; exact norm_add_le _ _
        _ ≤ B * ‖Q‖ * ‖η‖ * ‖v‖ + ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε :=
              add_le_add hw'_bound hdiff_bound
        _ ≤ B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ +
              ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ) * ‖v‖ * ε := by
              have hmul_nn : 0 ≤ B * ‖Q‖ := mul_nonneg hB_nn hQ_pos.le
              have hle1 : B * ‖Q‖ * ‖η‖ * ‖v‖ ≤
                  B * ‖Q‖ * (‖w‖ + (Real.sqrt (n : ℝ) + ‖ξ‖) * ε) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hmul_nn) (norm_nonneg v)
              linarith
        _ = B * ‖Q‖ * ‖w‖ * ‖v‖ +
              (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
                ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖ * ε := by ring
    by_contra hlt
    push Not at hlt
    set L := ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖
    set R := B * ‖Q‖ * ‖w‖ * ‖v‖
    set M_const := (B * ‖Q‖ * (Real.sqrt (n : ℝ) + ‖ξ‖) +
      ‖D * Q - Q * D‖ * Real.sqrt (n : ℝ)) * ‖v‖
    have hM_nn : 0 ≤ M_const := by positivity
    set ε := (L - R) / (2 * (M_const + 1))
    have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
    have hbd := heps ε hε_pos
    have hMeps : M_const * ε ≤ (L - R) / 2 := by
      dsimp only [ε]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  have hpp : p * p = p := hidem
  have hinner_bound : ∀ w v : PiLp 2 (fun _ : Fin n => K),
      ‖⟪(D * Q - Q * D) w, v⟫_ℂ‖ ≤ B * ‖Q‖ * ‖w‖ * ‖v‖ := by
    intro w v
    let w' : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun j => p (w j))
    have h1 : (D * Q - Q * D) w = (D * Q - Q * D) w' := by
      have hTX : ∀ i j, ∀ z, T (X i j (p z)) = T (X i j z) := by
        intro i j z
        have h2 := hpM _ (hX i j)
        change T ((X i j * p) z) = _
        rw [← h2]
        change (T * p) (X i j z) = _
        rw [hTp]
      have hT1 : ∀ z, T (p z) = T z := fun z => by
        change (T * p) z = _
        rw [hTp]
      ext i
      change D (Q w) i - Q (D w) i = D (Q w') i - Q (D w') i
      rw [hD, hD, hQ, hQ, hQ, hQ, map_sum, map_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => (hTX i j (w j)).symm
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [hD, hD]
        change X i j (T (w j)) = X i j (T (p (w j)))
        rw [hT1]
    have h2 : ‖w'‖ ≤ ‖w‖ := by
      have hsq : ‖w'‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        exact (p.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp1)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [h1]
    refine (hinner_bound0 w' v fun j => ?_).trans ?_
    · change p (p (w j)) = p (w j)
      change (p * p) (w j) = _
      rw [hpp]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (mul_nonneg hB_nn hQ_pos.le)) (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB_nn hQ_pos.le)
  intro w
  set y := (D * Q - Q * D) w
  have hb := hinner_bound w y
  have hnorm_inner : ‖⟪y, y⟫_ℂ‖ = ‖y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hnorm_inner] at hb
  by_cases hy : ‖y‖ = 0
  · rw [hy]; exact mul_nonneg (mul_nonneg hB_nn hQ_pos.le) (norm_nonneg w)
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  nlinarith


end SecC

private lemma dist_of_amp (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (M : StarSubalgebra ℂ (K →L[ℂ] K))
    (hVNA : Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) = M)
    (T : K →L[ℂ] K) (B : ℝ) (hB : 0 ≤ B)
    (hamp : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (K →L[ℂ] K))
        (D Q : PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K)),
        (∀ i j, X i j ∈ M) → (∀ w i, D w i = T (w i)) →
        (∀ w i, Q w i = ∑ j, X i j (w j)) →
        ‖D * Q - Q * D‖ ≤ B * ‖Q‖) :
    sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K))) ≤ B := by
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (K →L[ℂ] K)))
  set r' := (B + d) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_gt : B < r' := by dsimp only [r']; linarith
  have hr'_lt : r' < d := by dsimp only [r']; linarith
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    exists_finite_rank_annihilator M T hr'_pos hr'_lt
  let S : StarSubalgebra ℂ (K →L[ℂ] K) :=
    centralizerStarSubalgebra M
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    exists_block_commutant_proj S n u v hann
  have hQ_M : ∀ i j, Q i j ∈ M := by
    intro i j
    change Q i j ∈ (M : Set (K →L[ℂ] K))
    rw [← hVNA]
    exact hQ_cent i j
  have hcomm_le :
      ‖diagOp n T * Q_big -
        Q_big * diagOp n T‖ ≤ B := by
    calc ‖diagOp n T * Q_big -
            Q_big * diagOp n T‖
        ≤ B * ‖Q_big‖ :=
          hamp n Q (diagOp n T) Q_big hQ_M
            (diagOp_apply n T) hQ_entry
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hQ_norm hB
      _ = B := mul_one B
  have hu_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hval_le : ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤
      ‖diagOp n T * Q_big -
        Q_big * diagOp n T‖ := by
    rw [hT_comm T]
    calc ‖⟪(diagOp n T * Q_big -
              Q_big * diagOp n T)
            (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖(diagOp n T * Q_big -
              Q_big * diagOp n T)
            (WithLp.toLp 2 u)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖diagOp n T * Q_big -
              Q_big * diagOp n T‖ *
            ‖WithLp.toLp 2 u‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (‖diagOp n T * Q_big -
              Q_big * diagOp n T‖ * 1) * 1 := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
          · exact hv_norm
          · exact norm_nonneg _
          · exact mul_nonneg (norm_nonneg _) zero_le_one
      _ = ‖diagOp n T * Q_big -
            Q_big * diagOp n T‖ := by ring
  linarith


section Kit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma adjL (x : E →L[ℂ] E) (ξ η : E) : ⟪x ξ, η⟫_ℂ = ⟪ξ, (star x) η⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private lemma adjR (x : E →L[ℂ] E) (ξ η : E) : ⟪ξ, x η⟫_ℂ = ⟪(star x) ξ, η⟫_ℂ := by
  rw [adjL, star_star]

/-- A closed subspace that is invariant under `g` and `star g` has a projection that commutes with `g`. -/
private lemma proj_commute (Z : Submodule ℂ E) [Z.HasOrthogonalProjection] (g : E →L[ℂ] E)
    (h1 : ∀ z ∈ Z, g z ∈ Z) (h2 : ∀ z ∈ Z, (star g) z ∈ Z) :
    g * Z.starProjection = Z.starProjection * g := by
  ext ξ
  change g (Z.starProjection ξ) = Z.starProjection (g ξ)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact h1 _ (Submodule.starProjection_apply_mem _ _)
  · intro w hw
    rw [← map_sub, adjL]
    exact Submodule.starProjection_inner_eq_zero ξ _ (h2 w hw)

private lemma insq (ξ : E) : ⟪ξ, ξ⟫_ℂ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl

/-- Alternating words of centered letters. -/
private def Good (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (l : List (Bool × (E →L[ℂ] E))) :
    Prop :=
  l.IsChain (fun a b => a.1 ≠ b.1) ∧ ∀ a ∈ l, a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0

private def wv (Ω : E) (l : List (Bool × (E →L[ℂ] E))) : E := (l.map Prod.snd).prod Ω

/-- Closed span of the words that do not start with a letter of colour `c`. -/
private def US (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∀ a ∈ l.head?, a.1 ≠ c) ∧ ξ = wv Ω l}).topologicalClosure

/-- Closed span of the words that start with a letter of colour `c`. -/
private def VS (Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)) (Ω : E) (c : Bool) : Submodule ℂ E :=
  (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ (∃ a ∈ l.head?, a.1 = c) ∧ ξ = wv Ω l}).topologicalClosure

variable {Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}

private lemma clspan_map {S : Set E} {W : Submodule ℂ E} (hW : IsClosed (W : Set E)) (x : E →L[ℂ] E)
    (h : ∀ ξ ∈ S, x ξ ∈ W) {ξ : E} (hξ : ξ ∈ (Submodule.span ℂ S).topologicalClosure) : x ξ ∈ W := by
  have h1 : Submodule.span ℂ S ≤ W.comap (x : E →ₗ[ℂ] E) := Submodule.span_le.mpr h
  have h2 : IsClosed ((W.comap (x : E →ₗ[ℂ] E) : Submodule ℂ E) : Set E) :=
    hW.preimage x.continuous
  exact Submodule.topologicalClosure_minimal _ h1 h2 hξ

private lemma wv_mem_U {c : Bool} {l} (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) :
    wv Ω l ∈ US Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma wv_mem_V {c : Bool} {l} (h : Good Y Ω l) (h' : ∃ a ∈ l.head?, a.1 = c) :
    wv Ω l ∈ VS Y Ω c :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, h, h', rfl⟩)

private lemma good_nil : Good Y Ω [] := ⟨List.isChain_nil, by simp⟩

private lemma vac_mem_U (c : Bool) : Ω ∈ US Y Ω c := by
  have h := wv_mem_U (Y := Y) (Ω := Ω) (c := c) (l := []) good_nil (by simp)
  have e : wv Ω [] = Ω := by simp [wv]
  rwa [e] at h

private lemma good_cons {c : Bool} {x : E →L[ℂ] E} {l} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0)
    (h : Good Y Ω l) (h' : ∀ a ∈ l.head?, a.1 ≠ c) : Good Y Ω ((c, x) :: l) := by
  refine ⟨List.isChain_cons.mpr ⟨fun a ha => (h' a ha).symm, h.1⟩, ?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨hx, h0⟩
  · exact h.2 a ha

private lemma mul_U {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (h0 : ⟪x Ω, Ω⟫_ℂ = 0) {u : E}
    (hu : u ∈ US Y Ω c) : x u ∈ VS Y Ω c := by
  refine clspan_map (Submodule.isClosed_topologicalClosure _) x ?_ hu
  rintro _ ⟨l, hl, hl', rfl⟩
  have h := wv_mem_V (good_cons hx h0 hl hl') ⟨(c, x), by simp, rfl⟩
  have e : wv Ω ((c, x) :: l) = x (wv Ω l) := by simp [wv]
  rwa [e] at h

private lemma V_le_U {c c' : Bool} (h : c ≠ c') : VS Y Ω c ≤ US Y Ω c' := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨l, hl, ⟨a, ha, hac⟩, rfl⟩
  refine ⟨l, hl, ?_, rfl⟩
  intro b hb
  have : a = b := Option.mem_unique ha hb
  rw [← this, hac]; exact h

private lemma center_zero (hΩ : ‖Ω‖ = 1) (x : E →L[ℂ] E) :
    ⟪(x - (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) • (1 : E →L[ℂ] E)) Ω, Ω⟫_ℂ = 0 := by
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, insq, hΩ]
  simp

private lemma center_mem {c : Bool} {x : E →L[ℂ] E} (hx : x ∈ Y c) (t : ℂ) :
    x - t • (1 : E →L[ℂ] E) ∈ Y c :=
  sub_mem hx ((Y c).smul_mem (one_mem _) t)

private lemma wv_star (l : List (Bool × (E →L[ℂ] E))) :
    ((l.map fun a => (a.1, star a.2)).reverse.map Prod.snd).prod = star (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append, List.prod_cons,
      star_mul, List.map_nil, List.prod_nil, mul_one]
    rw [ih]

private lemma words_orth (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {l m} (hl : Good Y Ω l) (hl' : ∀ a ∈ l.head?, a.1 ≠ c) (hm : Good Y Ω m)
    (hm' : ∃ a ∈ m.head?, a.1 = c) : ⟪wv Ω l, wv Ω m⟫_ℂ = 0 := by
  have key := hfree ((m.map fun a => (a.1, star a.2)).reverse ++ l) ?_ ⟨?_, ?_⟩
  · unfold wv at key ⊢
    rw [List.map_append, List.prod_append, wv_star, mul_apply_eq_comp, adjL, star_star] at key
    exact key
  · obtain ⟨a, ha, -⟩ := hm'
    intro h
    have h2 := (List.append_eq_nil_iff.mp h).1
    simp only [List.reverse_eq_nil_iff, List.map_eq_nil_iff] at h2
    subst h2; simp at ha
  · rw [List.isChain_append]
    refine ⟨?_, hl.1, ?_⟩
    · rw [List.isChain_reverse, List.isChain_map]
      exact hm.1.imp fun a b h => h.symm
    · intro x hx y hy
      obtain ⟨a, ha, hac⟩ := hm'
      rw [List.getLast?_reverse, List.head?_map] at hx
      rw [Option.mem_def] at ha
      rw [ha] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      rw [← hx]
      change a.1 ≠ y.1
      rw [hac]; exact (hl' y hy).symm
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [List.mem_reverse, List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      refine ⟨star_mem (hm.2 b hb).1, ?_⟩
      change ⟪(star b.2) Ω, Ω⟫_ℂ = 0
      rw [adjL, star_star]
      exact inner_eq_zero_symm.mp (hm.2 b hb).2
    · exact hl.2 a ha

private lemma U_orth_V (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool}
    {u v : E} (hu : u ∈ US Y Ω c) (hv : v ∈ VS Y Ω c) : ⟪u, v⟫_ℂ = 0 := by
  have h1 : VS Y Ω c ≤ (US Y Ω c)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _)
    rintro _ ⟨m, hm, hm', rfl⟩
    rw [US, Submodule.orthogonal_closure]
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨l, hl, hl', rfl⟩ := hx; exact words_orth hfree hl hl' hm hm'
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.mem_orthogonal _ _).mp (h1 hv) u hu

/-- All words together. -/
private lemma words_dense {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L) :
    (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure = ⊤ := by
  set Z := (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ l, Good Y Ω l → wv Ω l ∈ Z := fun l hl =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  have hinv : ∀ c, ∀ x ∈ Y c, ∀ z ∈ Z, x z ∈ Z := by
    intro c x hx z hz
    refine clspan_map hZc x ?_ hz
    rintro _ ⟨l, hl, rfl⟩
    have gen : ∀ (y : E →L[ℂ] E), y ∈ Y c → ∀ m, Good Y Ω m → (∀ a ∈ m.head?, a.1 ≠ c) →
        y (wv Ω m) ∈ Z := by
      intro y hy m hm hm'
      set t := (starRingEnd ℂ ⟪y Ω, Ω⟫_ℂ)
      have h1 := hmem _ (good_cons (center_mem hy t) (center_zero hΩ y) hm hm')
      have h2 := Z.add_mem h1 (Z.smul_mem t (hmem m hm))
      have h3 : wv Ω ((c, y - t • (1 : E →L[ℂ] E)) :: m) + t • wv Ω m = y (wv Ω m) := by
        simp [wv, sub_mul]
      rwa [h3] at h2
    cases l with
    | nil => exact gen x hx [] good_nil (by simp)
    | cons a m =>
      by_cases hac : a.1 = c
      · obtain ⟨c', y⟩ := a
        simp only at hac
        subst hac
        have hgm : Good Y Ω m := ⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩
        have := gen (x * y) (mul_mem hx (hl.2 (c', y) (by simp)).1) m hgm
          (fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm)
        have e : (x * y) (wv Ω m) = x (wv Ω ((c', y) :: m)) := by simp [wv]
        rwa [e] at this
      · exact gen x hx (a :: m) hl (by simpa using hac)
  have hcom : ∀ g ∈ (Y true : Set (E →L[ℂ] E)) ∪ Y false,
      g * Z.starProjection = Z.starProjection * g := by
    rintro g (hg | hg)
    · exact proj_commute Z g (hinv true g hg) (hinv true _ (star_mem hg))
    · exact proj_commute Z g (hinv false g hg) (hinv false _ (star_mem hg))
  have hΩZ : Ω ∈ Z := by
    have h := hmem [] good_nil
    have e : wv Ω [] = Ω := by simp [wv]
    rwa [e] at h
  have hsub : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ (Z : Set E) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) := by
      rw [hL]; exact hx
    have h1 := hx' Z.starProjection (fun g hg => hcom g hg)
    have h2 := congrArg (fun f : E →L[ℂ] E => f Ω) h1
    simp only [mul_apply_eq_comp] at h2
    rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
    rw [← h2]
    exact Submodule.starProjection_apply_mem _ _
  rw [eq_top_iff]
  intro ξ _
  exact hZc.closure_subset_iff.mpr hsub (hcyc ξ)

private lemma Uperp_le_V {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) (c : Bool) :
    (US Y Ω c)ᗮ ≤ VS Y Ω c := by
  intro z hz
  have hVc : IsClosed (VS Y Ω c : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace (VS Y Ω c) := hVc.completeSpace_coe
  set v := (VS Y Ω c).starProjection z with hv
  have hvV : v ∈ VS Y Ω c := Submodule.starProjection_apply_mem _ _
  have h1 : ∀ w ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure,
      w ∈ (Submodule.span ℂ {z - v})ᗮ := by
    refine fun w hw => Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨l, hl, rfl⟩
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    by_cases h : ∃ a ∈ l.head?, a.1 = c
    · exact Submodule.starProjection_inner_eq_zero z _ (wv_mem_V hl h)
    · push_neg at h
      have hu := wv_mem_U hl h
      rw [inner_sub_left, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hz _ hu),
        inner_eq_zero_symm.mp (U_orth_V hfree hu hvV), sub_zero]
  rw [words_dense hΩ hcyc hL] at h1
  have h2 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h1 (z - v) trivial)
  have h3 : z = v := sub_eq_zero.mp (inner_self_eq_zero.mp h2)
  rw [h3]; exact hvV

/-- Slicing: a letter of colour `c` acts on `US c` by its trace, up to orthogonal terms. -/
private lemma slice (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u w : E} (hu : u ∈ US Y Ω c) (hw : w ∈ US Y Ω c) :
    ⟪x u, w⟫_ℂ = ⟪x Ω, Ω⟫_ℂ * ⟪u, w⟫_ℂ := by
  set t := (starRingEnd ℂ ⟪x Ω, Ω⟫_ℂ) with ht
  have h1 := mul_U (center_mem hx t) (center_zero hΩ x) hu
  have h2 := inner_eq_zero_symm.mp (U_orth_V hfree hw h1)
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, ContinuousLinearMap.smul_apply,
    inner_smul_left, one_apply_eq_self, sub_eq_zero] at h2
  rw [h2, ht, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma slice_norm (hΩ : ‖Ω‖ = 1)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) {c : Bool} {x : E →L[ℂ] E}
    (hx : x ∈ Y c) {u : E} (hu : u ∈ US Y Ω c) : ‖x u‖ = ‖x Ω‖ * ‖u‖ := by
  have h1 := slice hΩ hfree (mul_mem (star_mem hx) hx) hu hu
  rw [mul_apply_eq_comp, mul_apply_eq_comp, adjL (star x), adjL (star x), star_star, insq,
    insq, insq] at h1
  have h2 : ‖x u‖ ^ 2 = ‖x Ω‖ ^ 2 * ‖u‖ ^ 2 := by exact_mod_cast h1
  rw [← mul_pow] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2


/-- The commutant as a star subalgebra. -/
private def Cmt (M : StarSubalgebra ℂ (E →L[ℂ] E)) : StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := Set.centralizer (M : Set (E →L[ℂ] E))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma ip_sq {x : E →L[ℂ] E} (Ω : E) : ⟪(star x * x) Ω, Ω⟫_ℂ = ((‖x Ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [← insq, mul_apply_eq_comp, adjL, star_star]

private lemma star_norm {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) {x : E →L[ℂ] E} (hx : x ∈ L) :
    ‖(star x) Ω‖ = ‖x Ω‖ := by
  have h1 := htr _ (star_mem hx) _ hx
  have h2 := ip_sq (x := star x) Ω
  rw [star_star] at h2
  rw [ip_sq, h2] at h1
  have h3 : ‖x Ω‖ ^ 2 = ‖(star x) Ω‖ ^ 2 := by exact_mod_cast h1
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h3).symm

private lemma rmul {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) {x g : E →L[ℂ] E} (hx : x ∈ L)
    (hg : g ∈ L) : ‖x (g Ω)‖ ≤ ‖g‖ * ‖x Ω‖ := by
  have h1 := star_norm htr (mul_mem hx hg)
  rw [star_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h1
  rw [← h1, ← star_norm htr hx, ← norm_star g]
  exact (star g).le_opNorm _

private lemma sepL {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω}) {x : E →L[ℂ] E} (hx : x ∈ L) (h0 : x Ω = 0) : x = 0 := by
  have hc : IsClosed {ξ : E | x ξ = 0} := isClosed_eq x.continuous continuous_const
  have h1 : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ {ξ : E | x ξ = 0} := by
    rintro _ ⟨g, hg, rfl⟩
    have h2 := rmul htr hx hg
    rw [h0, norm_zero, mul_zero] at h2
    exact norm_le_zero_iff.mp h2
  ext ξ
  have h3 := hc.closure_subset_iff.mpr h1 (hcyc ξ)
  exact h3

/-- An operator in the commutant acts on the trace vector as an element of the algebra. -/
private lemma cmt_vec {L : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hLL : Set.centralizer (Set.centralizer (L : Set (E →L[ℂ] E))) = L)
    {S : E →L[ℂ] E} (hS : S ∈ Cmt L) : ∃ b ∈ L, S Ω = b Ω := by
  have hst : ∀ X ∈ Cmt L, ‖(star X) Ω‖ ≤ ‖X Ω‖ := by
    intro X hX
    have hid : ∀ y ∈ L, ⟪(star X) Ω, y Ω⟫_ℂ = ⟪(star y) Ω, X Ω⟫_ℂ := by
      intro y hy
      have h1 : y * X = X * y := hX y hy
      rw [← adjR, ← mul_apply_eq_comp, ← h1, mul_apply_eq_comp, adjR]
    have hcl : IsClosed {w : E | ‖⟪(star X) Ω, w⟫_ℂ‖ ≤ ‖X Ω‖ * ‖w‖} :=
      isClosed_le (continuous_const.inner continuous_id).norm (continuous_const.mul continuous_norm)
    have h1 : {ξ : E | ∃ x ∈ L, ξ = x Ω} ⊆ {w : E | ‖⟪(star X) Ω, w⟫_ℂ‖ ≤ ‖X Ω‖ * ‖w‖} := by
      rintro _ ⟨y, hy, rfl⟩
      change ‖⟪(star X) Ω, y Ω⟫_ℂ‖ ≤ _
      rw [hid y hy, ← star_norm htr hy, mul_comm]
      exact norm_inner_le_norm _ _
    have h2 : ‖⟪(star X) Ω, (star X) Ω⟫_ℂ‖ ≤ ‖X Ω‖ * ‖(star X) Ω‖ :=
      hcl.closure_subset_iff.mpr h1 (hcyc ((star X) Ω))
    rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq] at h2
    by_cases h0 : ‖(star X) Ω‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  let e : Cmt L →ₗ[ℂ] E :=
    { toFun := fun T => (T : E →L[ℂ] E) Ω
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : Cmt L →ₗ[ℂ] E :=
    { toFun := fun T => (T : E →L[ℂ] E) (S Ω)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd : DenseRange e := by
    set Z := (LinearMap.range e).topologicalClosure with hZ
    have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
    haveI : CompleteSpace Z := hZc.completeSpace_coe
    have hinv : ∀ T ∈ Cmt L, ∀ z ∈ Z, T z ∈ Z := by
      intro T hT z hz
      have h1 : Set.MapsTo T (LinearMap.range e : Set E) (LinearMap.range e : Set E) := by
        rintro _ ⟨R, rfl⟩
        exact ⟨⟨T, hT⟩ * R, rfl⟩
      exact h1.closure T.continuous hz
    have hPL : Z.starProjection ∈ L := by
      rw [← SetLike.mem_coe, ← hLL]
      intro T hT
      exact proj_commute Z T (hinv T hT) (hinv _ (star_mem (show T ∈ Cmt L from hT)))
    have hΩZ : Ω ∈ Z := Submodule.le_topologicalClosure _ ⟨1, rfl⟩
    have h1 : (1 - Z.starProjection : E →L[ℂ] E) = 0 := by
      refine sepL htr hcyc (sub_mem (one_mem _) hPL) ?_
      rw [ContinuousLinearMap.sub_apply, one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr hΩZ,
        sub_self]
    intro ξ
    have h2 := congrArg (fun g : E →L[ℂ] E => g ξ) h1
    have h3 : ξ - Z.starProjection ξ = 0 := h2
    have h4 : ξ ∈ Z := by rw [sub_eq_zero.mp h3]; exact Submodule.starProjection_apply_mem _ _
    exact h4
  have hn : ∀ T, ‖f T‖ ≤ ‖S‖ * ‖e T‖ := by
    intro T
    have h1 := hst (star ((T : E →L[ℂ] E) * S)) (star_mem (mul_mem T.2 hS))
    rw [star_star, star_mul, mul_apply_eq_comp, mul_apply_eq_comp] at h1
    calc ‖f T‖ ≤ ‖(star S) ((star (T : E →L[ℂ] E)) Ω)‖ := h1
      _ ≤ ‖star S‖ * ‖(star (T : E →L[ℂ] E)) Ω‖ := (star S).le_opNorm _
      _ ≤ ‖S‖ * ‖e T‖ := by rw [norm_star]; exact mul_le_mul_of_nonneg_left (hst _ T.2) (norm_nonneg _)
  have hb : ∀ T, f.extendOfNorm e (e T) = f T := fun T => f.extendOfNorm_eq hd ⟨_, hn⟩ T
  refine ⟨f.extendOfNorm e, ?_, ?_⟩
  · rw [← SetLike.mem_coe, ← hLL]
    intro R hR
    have h1 : (fun ξ => (R * f.extendOfNorm e) ξ) = fun ξ => (f.extendOfNorm e * R) ξ := by
      refine DenseRange.equalizer hd (R * f.extendOfNorm e).continuous (f.extendOfNorm e * R).continuous ?_
      funext T
      change R (f.extendOfNorm e (e T)) = f.extendOfNorm e (R (e T))
      have h2 : R (e T) = e (⟨R, hR⟩ * T) := rfl
      rw [h2, hb, hb]; rfl
    ext ξ
    exact congrFun h1 ξ
  · have h1 := hb 1
    exact h1.symm

private lemma proj_norm_le {p : E →L[ℂ] E} (hp : IsStarProjection p) (ξ : E) : ‖p ξ‖ ≤ ‖ξ‖ := by
  have h1 : star p * p = p := by rw [hp.isSelfAdjoint.star_eq]; exact hp.isIdempotentElem.eq
  have h2 : ⟪p ξ, p ξ⟫_ℂ = ⟪p ξ, ξ⟫_ℂ := by
    rw [adjR, ← mul_apply_eq_comp, h1]
  have h3 : ‖⟪p ξ, p ξ⟫_ℂ‖ ≤ ‖p ξ‖ * ‖ξ‖ := by rw [h2]; exact norm_inner_le_norm _ _
  rw [insq, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq] at h3
  by_cases h0 : ‖p ξ‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left h3 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

private lemma tr_proj {p : E →L[ℂ] E} (hp : IsStarProjection p) (Ω : E) :
    (⟪p Ω, Ω⟫_ℂ).re = ‖p Ω‖ ^ 2 := by
  have h1 : star p * p = p := by rw [hp.isSelfAdjoint.star_eq]; exact hp.isIdempotentElem.eq
  rw [← h1, ip_sq, h1, Complex.ofReal_re]

/-- In a factor two nonzero projections are connected. -/
private lemma fac_conn {M : StarSubalgebra ℂ (E →L[ℂ] E)}
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hfac : ∀ z ∈ M, (∀ x ∈ M, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    {p q : E →L[ℂ] E} (hp : p ∈ M) (h : ∀ x ∈ M, q * x * p = 0) : p = 0 ∨ q = 0 := by
  set Z := (Submodule.span ℂ {ξ : E | ∃ x ∈ M, ∃ ζ, ξ = x (p ζ)}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ x ∈ M, ∀ ζ, x (p ζ) ∈ Z := fun x hx ζ =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, ζ, rfl⟩)
  have hinv : ∀ y ∈ M, ∀ z ∈ Z, y z ∈ Z := by
    intro y hy z hz
    refine clspan_map hZc y ?_ hz
    rintro _ ⟨x, hx, ζ, rfl⟩
    exact hmem (y * x) (mul_mem hy hx) ζ
  have hinv' : ∀ T ∈ Cmt M, ∀ z ∈ Z, T z ∈ Z := by
    intro T hT z hz
    refine clspan_map hZc T ?_ hz
    rintro _ ⟨x, hx, ζ, rfl⟩
    have h1 : (x * p) * T = T * (x * p) := hT (x * p) (mul_mem hx hp)
    have h2 := congrArg (fun g : E →L[ℂ] E => g ζ) h1
    have h3 : x (p (T ζ)) = T (x (p ζ)) := h2
    rw [← h3]; exact hmem x hx _
  have hZM : Z.starProjection ∈ M := by
    rw [← SetLike.mem_coe, ← hM]
    intro T hT
    exact proj_commute Z T (hinv' T hT) (hinv' _ (star_mem (show T ∈ Cmt M from hT)))
  obtain ⟨c, hc⟩ := hfac _ hZM fun x hx => proj_commute Z x (hinv x hx) (hinv _ (star_mem hx))
  have hq : ∀ z ∈ Z, q z = 0 := by
    intro z hz
    have h1 := clspan_map (W := (⊥ : Submodule ℂ E)) isClosed_singleton q (S := {ξ : E | ∃ x ∈ M, ∃ ζ, ξ = x (p ζ)}) ?_ hz
    · exact h1
    · rintro _ ⟨x, hx, ζ, rfl⟩
      exact congrArg (fun g : E →L[ℂ] E => g ζ) (h x hx)
  by_cases hc0 : c = 0
  · left
    ext ζ
    have h1 : p ζ ∈ Z := hmem 1 (one_mem _) ζ
    rw [← Submodule.starProjection_eq_self_iff.mpr h1, hc, hc0, zero_smul]; rfl
  · right
    ext ζ
    have h1 := hq _ (Submodule.starProjection_apply_mem Z (c⁻¹ • ζ))
    rw [hc] at h1
    have h2 : (c • (1 : E →L[ℂ] E)) (c⁻¹ • ζ) = ζ := by
      change c • (c⁻¹ • ζ) = ζ
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    rw [h2] at h1; exact h1

private lemma sqle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (sq_le_sq₀ ha hb).mp h

private lemma resq (ξ : E) : (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 := by rw [insq, Complex.ofReal_re]

/-- A contraction stays a contraction after the push `v (1 + (1 - v* v) / 2)`. -/
private lemma push1 {v : E →L[ℂ] E} (hv : ‖v‖ ≤ 1) :
    ‖v + (1 / 2 : ℂ) • (v * (1 - star v * v))‖ ≤ 1 := by
  set b : E →L[ℂ] E := 1 - star v * v with hb
  have hvb : star v * v = 1 - b := by rw [hb]; abel
  have hbs : star b = b := by rw [hb]; simp
  have hx : v + (1 / 2 : ℂ) • (v * b) = v * (1 + (1 / 2 : ℂ) • b) := by
    rw [mul_add, mul_one, mul_smul_comm]
  have hpos : ∀ ξ, 0 ≤ (⟪b ξ, ξ⟫_ℂ).re := by
    intro ξ
    have h1 : ‖v ξ‖ ≤ ‖ξ‖ := (v.le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg _) hv)
    rw [hb, ContinuousLinearMap.sub_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re, resq, ip_sq,
      Complex.ofReal_re]
    nlinarith [norm_nonneg (v ξ)]
  have hid : star (v * (1 + (1 / 2 : ℂ) • b)) * (v * (1 + (1 / 2 : ℂ) • b)) =
      1 - (3 / 4 : ℂ) • (star b * b) - (1 / 4 : ℂ) • (star b * b * b) := by
    have h1 : star (v * (1 + (1 / 2 : ℂ) • b)) = (1 + (1 / 2 : ℂ) • b) * star v := by
      rw [star_mul, star_add, star_smul, hbs]; simp
    rw [h1, mul_assoc, ← mul_assoc (star v), hvb, hbs]
    simp only [mul_add, add_mul, sub_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub,
      smul_smul, mul_assoc]
    module
  rw [hx]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  rw [one_mul]
  refine sqle (norm_nonneg _) (norm_nonneg _) ?_
  have h1 := congrArg Complex.re (ip_sq (x := v * (1 + (1 / 2 : ℂ) • b)) ξ)
  rw [hid, Complex.ofReal_re, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, inner_sub_left,
    inner_sub_left, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_left,
    one_apply_eq_self, insq, ip_sq] at h1
  have h2 : ⟪(star b * b * b) ξ, ξ⟫_ℂ = ⟪b (b ξ), b ξ⟫_ℂ := by
    rw [mul_assoc, mul_apply_eq_comp, adjL, star_star]; rfl
  rw [h2] at h1
  have h3 : (starRingEnd ℂ) (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have h4 : (starRingEnd ℂ) (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  rw [h3, h4, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re] at h1
  rw [← h1]
  nlinarith [hpos (b ξ), sq_nonneg ‖b ξ‖]

private lemma push2 {v : E →L[ℂ] E} (hv : ‖v‖ ≤ 1) :
    ‖v - (1 / 2 : ℂ) • (v * (1 - star v * v))‖ ≤ 1 := by
  have hx : v - (1 / 2 : ℂ) • (v * (1 - star v * v)) = (1 / 2 : ℂ) • (v + v * (star v * v)) := by
    rw [mul_sub, mul_one]; module
  have h1 : ‖v * (star v * v)‖ ≤ 1 := by
    calc _ ≤ ‖v‖ * (‖star v‖ * ‖v‖) := (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 := by
        rw [norm_star]
        exact mul_le_one₀ hv (by positivity) (mul_le_one₀ hv (norm_nonneg _) hv)
  rw [hx, norm_smul]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2]
  linarith [norm_add_le v (v * (star v * v))]

/-- Comparison of projections in a factor, from an extreme point of a weakly compact set. -/
private lemma compare {M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hfac : ∀ z ∈ M, (∀ x ∈ M, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hsep : ∀ x ∈ M, x Ω = 0 → x = 0)
    {p q : E →L[ℂ] E} (hp : p ∈ M) (hq : q ∈ M) (hpp : IsStarProjection p) (hqp : IsStarProjection q)
    (hle : (⟪p Ω, Ω⟫_ℂ).re ≤ (⟪q Ω, Ω⟫_ℂ).re) : ∃ v ∈ M, star v * v = p ∧ q * v = v := by
  have hps := hpp.isSelfAdjoint.star_eq
  have hqs := hqp.isSelfAdjoint.star_eq
  have hp2 := hpp.isIdempotentElem.eq
  have hq2 := hqp.isIdempotentElem.eq
  let S : Set (E →L[ℂ] E) := {v | v ∈ M ∧ ‖v‖ ≤ 1 ∧ q * v = v ∧ v * p = v}
  have hScpt : IsCompact (ContinuousLinearMapWOT.ofCLM '' S : Set (E →WOT[ℂ] E)) := by
    have h1 : (ContinuousLinearMapWOT.ofCLM '' S : Set (E →WOT[ℂ] E)) =
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : E →L[ℂ] E) 1) ∩
        ((ContinuousLinearMapWOT.ofCLM '' Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E)))) ∩
        ((⋂ a : E, ⋂ b : E, {A : E →WOT[ℂ] E | (innerSL ℂ (q b)) (A a) = (innerSL ℂ b) (A a)}) ∩
         (⋂ a : E, ⋂ b : E, {A : E →WOT[ℂ] E | (innerSL ℂ b) (A (p a)) = (innerSL ℂ b) (A a)}))) := by
      ext A
      constructor
      · rintro ⟨v, ⟨h1, h2, h3, h4⟩, rfl⟩
        refine ⟨⟨v, by simpa using h2, rfl⟩, ⟨v, by rw [hM]; exact h1, rfl⟩, ?_, ?_⟩
        · refine Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun b => ?_
          change ⟪q b, v a⟫_ℂ = ⟪b, v a⟫_ℂ
          rw [adjL, hqs, ← mul_apply_eq_comp, h3]
        · refine Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun b => ?_
          change ⟪b, v (p a)⟫_ℂ = ⟪b, v a⟫_ℂ
          rw [← mul_apply_eq_comp, h4]
      · rintro ⟨⟨v, hv1, rfl⟩, ⟨w, hw, hvw⟩, h3, h4⟩
        have hwv : w = v := ContinuousLinearMapWOT.ofCLM_injective hvw
        subst hwv
        rw [hM] at hw
        refine ⟨w, ⟨hw, by simpa using hv1, ?_, ?_⟩, rfl⟩
        · ext a
          refine ext_inner_left ℂ fun b => ?_
          have h5 : ⟪q b, w a⟫_ℂ = ⟪b, w a⟫_ℂ := Set.mem_iInter.mp (Set.mem_iInter.mp h3 a) b
          rw [mul_apply_eq_comp, adjR, hqs, h5]
        · ext a
          refine ext_inner_left ℂ fun b => ?_
          exact Set.mem_iInter.mp (Set.mem_iInter.mp h4 a) b
    rw [h1]
    refine (isCompact_closedBall_wot 0 zero_le_one).inter_right ?_
    refine (isClosed_centralizer_wot _).inter (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
        (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (q b)))
        (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ b))
    · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq
        (ContinuousLinearMapWOT.continuous_dual_apply (p a) (innerSL ℂ b))
        (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ b))
  have hSne : (ContinuousLinearMapWOT.ofCLM '' S : Set (E →WOT[ℂ] E)).Nonempty :=
    ⟨_, 0, ⟨zero_mem _, by simp, by simp, by simp⟩, rfl⟩
  obtain ⟨_, ⟨v, hvS, rfl⟩, hext⟩ := hScpt.extremePoints_nonempty (E := E →WOT[ℂ] E) hSne
  have hex : ∀ c : E →L[ℂ] E, v + c ∈ S → v - c ∈ S → c = 0 := by
    intro c h1 h2
    have h3 := hext (Set.mem_image_of_mem _ h1) (Set.mem_image_of_mem _ h2) ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
      by norm_num, by
        apply ContinuousLinearMapWOT.toCLM_injective
        change (1 / 2 : ℝ) • (v + c) + (1 / 2 : ℝ) • (v - c) = v
        module⟩
    have h4 : v + c = v := ContinuousLinearMapWOT.ofCLM_injective (by first | exact h3 | exact h3.1)
    simpa using h4
  obtain ⟨hvM, hv1, hqv, hvp⟩ := hvS
  set a := star v * v with ha
  have haM : a ∈ M := mul_mem (star_mem hvM) hvM
  have hpa : p * a = a := by
    have h1 := congrArg star hvp
    rw [star_mul, hps] at h1
    rw [ha, ← mul_assoc, h1]
  have hap : a * p = a := by rw [ha, mul_assoc, hvp]
  have hcM : v * (1 - a) ∈ M := mul_mem hvM (sub_mem (one_mem _) haM)
  have hc1 : q * (v * (1 - a)) = v * (1 - a) := by rw [← mul_assoc, hqv]
  have hc2 : (v * (1 - a)) * p = v * (1 - a) := by
    rw [mul_assoc, sub_mul, one_mul, hap, mul_sub, mul_sub, hvp, mul_one]
  have hva : v * a = v := by
    have h1 := hex ((1 / 2 : ℂ) • (v * (1 - a)))
      ⟨add_mem hvM (M.smul_mem hcM _), push1 hv1, by rw [mul_add, mul_smul_comm, hc1, hqv],
        by rw [add_mul, smul_mul_assoc, hc2, hvp]⟩
      ⟨sub_mem hvM (M.smul_mem hcM _), push2 hv1, by rw [mul_sub, mul_smul_comm, hc1, hqv],
        by rw [sub_mul, smul_mul_assoc, hc2, hvp]⟩
    have h2 : v * (1 - a) = 0 := (smul_eq_zero.mp h1).resolve_left (by norm_num)
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact h2.symm
  have has : star a = a := by rw [ha, star_mul, star_star]
  have haa : a * a = a := by
    calc a * a = star v * (v * a) := by rw [ha, mul_assoc]
      _ = a := by rw [hva]
  have hav : a * star v = star v := by
    have h1 := congrArg star hva
    rwa [star_mul, has] at h1
  have hvv : star v * (q - v * star v) = 0 := by
    have h1 := congrArg star hqv
    rw [star_mul, hqs] at h1
    rw [mul_sub, h1, ← mul_assoc, ← ha, hav, sub_self]
  have hkey : ∀ x ∈ M, (q - v * star v) * x * (p - a) = 0 := by
    intro x hx
    set c := (q - v * star v) * x * (p - a) with hc
    have hcM : c ∈ M := mul_mem (mul_mem (sub_mem hq (mul_mem hvM (star_mem hvM))) hx) (sub_mem hp haM)
    have hqd : q * (q - v * star v) = q - v * star v := by rw [mul_sub, hq2, ← mul_assoc, hqv]
    have hdp : (p - a) * p = p - a := by rw [sub_mul, hp2, hap]
    have hda : (p - a) * a = 0 := by rw [sub_mul, hpa, haa, sub_self]
    have hqc : q * c = c := by rw [hc, ← mul_assoc, ← mul_assoc, hqd]
    have hcp : c * p = c := by rw [hc, mul_assoc, hdp]
    have hvc : star v * c = 0 := by rw [hc, ← mul_assoc, ← mul_assoc, hvv, zero_mul, zero_mul]
    have hca : c * a = 0 := by rw [hc, mul_assoc, hda, mul_zero]
    have hbd : ∀ t : ℂ, ‖t‖ * ‖c‖ ≤ 1 → ‖v + t • c‖ ≤ 1 := by
      intro t ht
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
      rw [one_mul]
      refine sqle (norm_nonneg _) (norm_nonneg _) ?_
      have e1 : v ξ = v (a ξ) := by rw [← mul_apply_eq_comp, hva]
      have e2 : c ξ = c (ξ - a ξ) := by rw [map_sub, ← mul_apply_eq_comp c a, hca]; simp
      have e3 : ⟪v ξ, (t • c) ξ⟫_ℂ = 0 := by
        have h1 : (star v) (c ξ) = 0 := congrArg (fun g : E →L[ℂ] E => g ξ) hvc
        rw [ContinuousLinearMap.smul_apply, inner_smul_right, adjL, h1, inner_zero_right, mul_zero]
      have e4 : ⟪a ξ, ξ - a ξ⟫_ℂ = 0 := by
        rw [adjL, has, map_sub, ← mul_apply_eq_comp a a, haa, sub_self, inner_zero_right]
      have n1 := norm_add_sq (𝕜 := ℂ) (v ξ) ((t • c) ξ)
      have n2 := norm_add_sq (𝕜 := ℂ) (a ξ) (ξ - a ξ)
      rw [e3] at n1
      rw [e4, add_sub_cancel] at n2
      simp only [map_zero, mul_zero, add_zero] at n1 n2
      have b1 : ‖v ξ‖ ≤ ‖a ξ‖ := by
        rw [e1]; exact (v.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hv1)
      have b2 : ‖(t • c) ξ‖ ≤ ‖ξ - a ξ‖ := by
        rw [ContinuousLinearMap.smul_apply, e2, norm_smul]
        calc ‖t‖ * ‖c (ξ - a ξ)‖ ≤ ‖t‖ * (‖c‖ * ‖ξ - a ξ‖) :=
              mul_le_mul_of_nonneg_left (c.le_opNorm _) (norm_nonneg _)
          _ = (‖t‖ * ‖c‖) * ‖ξ - a ξ‖ := by ring
          _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) ht
      rw [ContinuousLinearMap.add_apply, n1, n2]
      nlinarith [norm_nonneg (v ξ), norm_nonneg ((t • c) ξ)]
    have hmem : ∀ t : ℂ, ‖t‖ * ‖c‖ ≤ 1 → v + t • c ∈ S := fun t ht =>
      ⟨add_mem hvM (M.smul_mem hcM _), hbd t ht, by rw [mul_add, mul_smul_comm, hqc, hqv],
        by rw [add_mul, smul_mul_assoc, hcp, hvp]⟩
    set t : ℂ := (((‖c‖ + 1)⁻¹ : ℝ) : ℂ) with ht
    have htn : ‖t‖ * ‖c‖ ≤ 1 := by
      rw [ht, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith
    have h1 := hex (t • c) (hmem t htn) (by
      have := hmem (-t) (by rwa [norm_neg])
      rwa [neg_smul, ← sub_eq_add_neg] at this)
    refine (smul_eq_zero.mp h1).resolve_left ?_
    rw [ht]
    exact_mod_cast (by positivity : ((‖c‖ + 1)⁻¹ : ℝ) ≠ 0)
  rcases fac_conn hM hfac (sub_mem hp haM) hkey with h1 | h1
  · exact ⟨v, hvM, (sub_eq_zero.mp h1).symm, hqv⟩
  · refine ⟨v, hvM, ?_, hqv⟩
    have hqe : q = v * star v := sub_eq_zero.mp h1
    have t1 : ⟪a Ω, Ω⟫_ℂ = ⟪q Ω, Ω⟫_ℂ := by rw [hqe, ha]; exact htr _ (star_mem hvM) _ hvM
    have hdp : IsStarProjection (p - a) := by
      refine ⟨?_, ?_⟩
      · change (p - a) * (p - a) = p - a
        rw [mul_sub, sub_mul, sub_mul, hp2, hap, hpa, haa, sub_self, sub_zero]
      · change star (p - a) = p - a
        rw [star_sub, hps, has]
    have t2 := tr_proj hdp Ω
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, Complex.sub_re, t1] at t2
    have t3 : ‖p Ω - a Ω‖ = 0 := by
      have := sq_nonneg ‖p Ω - a Ω‖
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    exact (sub_eq_zero.mp (hsep _ (sub_mem hp haM) (norm_eq_zero.mp t3))).symm

private lemma isom_e {v e : E →L[ℂ] E} (hee : e * e = e) (hes : star e = e) (h : star v * v = e) : v * e = v := by
  have h1 : star (v * e - v) * (v * e - v) = 0 := by
    rw [star_sub, star_mul, hes, sub_mul, mul_sub, mul_sub]
    have a1 : e * star v * (v * e) = e := by
      rw [mul_assoc, ← mul_assoc (star v), h, hee, hee]
    have a2 : e * star v * v = e := by rw [mul_assoc, h, hee]
    have a3 : star v * (v * e) = e := by rw [← mul_assoc, h, hee]
    rw [a1, a2, a3, h]; simp
  exact sub_eq_zero.mp ((CStarRing.star_mul_self_eq_zero_iff _).mp h1)

/-- Range projections of a finite orthogonal family of isometries on `e E`. -/
private lemma psum {M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E}
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) {e : E →L[ℂ] E}
    (hep : IsStarProjection e) (v : ℕ → E →L[ℂ] E) (k : ℕ)
    (h1 : ∀ i < k, v i ∈ M ∧ star (v i) * v i = e) (h2 : ∀ i < k, ∀ j < k, i ≠ j → star (v i) * v j = 0) :
    ∃ P ∈ M, P = ∑ i ∈ Finset.range k, v i * star (v i) ∧ IsStarProjection P ∧
      (∀ j < k, P * v j = v j) ∧ ⟪P Ω, Ω⟫_ℂ = k * ⟪e Ω, Ω⟫_ℂ := by
  set P := ∑ i ∈ Finset.range k, v i * star (v i) with hP
  have hPM : P ∈ M := sum_mem fun i hi =>
    mul_mem (h1 i (Finset.mem_range.mp hi)).1 (star_mem (h1 i (Finset.mem_range.mp hi)).1)
  have hPs : star P = P := by rw [hP, star_sum]; simp
  have hPv : ∀ j < k, P * v j = v j := by
    intro j hj
    rw [hP, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_assoc, (h1 j hj).2]
      exact isom_e hep.isIdempotentElem.eq hep.isSelfAdjoint.star_eq (h1 j hj).2
    · intro i hi hij
      rw [mul_assoc, h2 i (Finset.mem_range.mp hi) j hj hij, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  have hPP : P * P = P := by
    nth_rewrite 2 [hP]
    rw [Finset.mul_sum, hP]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hP, ← mul_assoc, hPv i (Finset.mem_range.mp hi)]
  refine ⟨P, hPM, rfl, ⟨hPP, hPs⟩, hPv, ?_⟩
  rw [hP, ContinuousLinearMap.sum_apply, sum_inner, Finset.sum_congr rfl (g := fun _ => ⟪e Ω, Ω⟫_ℂ)]
  · simp
  · intro i hi
    have h3 := h1 i (Finset.mem_range.mp hi)
    rw [htr _ h3.1 _ (star_mem h3.1), h3.2]

private lemma units {M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hfac : ∀ z ∈ M, (∀ x ∈ M, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    (htr : ∀ x ∈ M, ∀ y ∈ M, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hsep : ∀ x ∈ M, x Ω = 0 → x = 0) {e : E →L[ℂ] E} (he : e ∈ M) (hep : IsStarProjection e) {N : ℕ}
    (hN : 0 < N) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ)) :
    ∃ v : ℕ → E →L[ℂ] E, (∀ i < N, v i ∈ M ∧ star (v i) * v i = e) ∧
      (∀ i < N, ∀ j < N, i ≠ j → star (v i) * v j = 0) ∧ ∑ i ∈ Finset.range N, v i * star (v i) = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h11 : ⟪(1 : E →L[ℂ] E) Ω, Ω⟫_ℂ = 1 := by rw [one_apply_eq_self, insq, hΩ]; simp
  have main : ∀ k ≤ N, ∃ v : ℕ → E →L[ℂ] E, (∀ i < k, v i ∈ M ∧ star (v i) * v i = e) ∧
      (∀ i < k, ∀ j < k, i ≠ j → star (v i) * v j = 0) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 0, by simp, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, h1, h2⟩ := ih (by omega)
      obtain ⟨P, hPM, -, hPp, hPv, hPτ⟩ := psum htr hep v k h1 h2
      have hQp : IsStarProjection (1 - P) := hPp.one_sub
      have hle : (⟪e Ω, Ω⟫_ℂ).re ≤ (⟪(1 - P) Ω, Ω⟫_ℂ).re := by
        rw [ContinuousLinearMap.sub_apply, inner_sub_left, h11, hPτ, heτ]
        have e1 : (1 : ℂ) / (N : ℂ) = ((1 / N : ℝ) : ℂ) := by push_cast; rfl
        have e2 : (1 : ℂ) - k * (1 / (N : ℂ)) = ((1 - k * (1 / N) : ℝ) : ℂ) := by push_cast; rfl
        rw [e2, e1, Complex.ofReal_re, Complex.ofReal_re]
        have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
        have : ((k : ℝ) + 1) * (1 / N) ≤ 1 := by
          rw [mul_one_div, div_le_one hNr]; exact hk'
        linarith
      obtain ⟨w, hwM, hw1, hw2⟩ := compare hM hfac htr hsep he (sub_mem (one_mem _) hPM) hep hQp hle
      have hvw : ∀ i < k, star (v i) * w = 0 := by
        intro i hi
        have h3 : star (v i) * P = star (v i) := by
          have := congrArg star (hPv i hi)
          rwa [star_mul, hPp.isSelfAdjoint.star_eq] at this
        rw [← hw2, ← mul_assoc, mul_sub, mul_one, h3, sub_self, zero_mul]
      have hwv : ∀ i < k, star w * v i = 0 := by
        intro i hi
        have := congrArg star (hvw i hi)
        rwa [star_mul, star_star, star_zero] at this
      refine ⟨fun i => if i = k then w else v i, ?_, ?_⟩
      · intro i hi
        by_cases hik : i = k
        · simp only [hik, if_true]; exact ⟨hwM, hw1⟩
        · simp only [hik, if_false]; exact h1 i (by omega)
      · intro i hi j hj hij
        by_cases hik : i = k
        · have hjk : j ≠ k := by omega
          simp only [hik, hjk, if_true, if_false]; exact hwv j (by omega)
        · by_cases hjk : j = k
          · simp only [hik, hjk, if_true, if_false]; exact hvw i (by omega)
          · simp only [hik, hjk, if_false]; exact h2 i (by omega) j (by omega) hij
  obtain ⟨v, h1, h2⟩ := main N le_rfl
  obtain ⟨P, hPM, hPe, hPp, hPv, hPτ⟩ := psum htr hep v N h1 h2
  refine ⟨v, h1, h2, ?_⟩
  rw [← hPe]
  have h3 := tr_proj hPp.one_sub Ω
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, h11, hPτ, heτ, mul_one_div_cancel hNc, sub_self, Complex.zero_re] at h3
  have h4 : (1 - P) Ω = 0 := by
    rw [ContinuousLinearMap.sub_apply]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3.symm)
  exact (sub_eq_zero.mp (hsep _ (sub_mem (one_mem _) hPM) h4)).symm

/-- Diagonal matrices of arbitrarily large size inside `D`, with the normalized trace. -/
private lemma exists_diag {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D) (n₀ : ℕ) :
    ∃ n, n₀ ≤ n ∧ 0 < n ∧ ∃ Δ : (Fin n → ℂ) → (E →L[ℂ] E), (∀ g, Δ g ∈ D) ∧
      (∀ g h, Δ (g * h) = Δ g * Δ h) ∧ (∀ g, Δ (star g) = star (Δ g)) ∧ (∀ (a : ℂ) g, Δ (a • g) = a • Δ g) ∧
      (∀ g, ⟪(Δ g) Ω, Ω⟫_ℂ = starRingEnd ℂ ((∑ i, g i) / n)) ∧
      ∀ x : E →L[ℂ] E, (∀ i, Δ (Pi.single i 1) * x = 0) → x = 0 := by
  obtain ⟨n, hn, ⟨φ⟩⟩ := hFm (n₀ + 1)
  have hn0 : 0 < n := by omega
  have hFD : ∀ x ∈ F (n₀ + 1), x ∈ D := by
    intro x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
  have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ (φ.symm X).2
  have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
  have hψa : ∀ X Y, ψ (X + Y) = ψ X + ψ Y := by intro X Y; simp [ψ]
  have hψs : ∀ (a : ℂ) X, ψ (a • X) = a • ψ X := by intro a X; simp [ψ]
  have hψst : ∀ X, ψ (star X) = star (ψ X) := by
    intro X; change ((φ.symm (star X) : F (n₀ + 1)) : E →L[ℂ] E) = _; rw [map_star]; rfl
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => ⟪Ω, (ψ X) Ω⟫_ℂ
      map_add' := by intro X Y; rw [hψa, ContinuousLinearMap.add_apply, inner_add_right]
      map_smul' := by
        intro a X; rw [hψs, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
  have hfc : ∀ X, ⟪(ψ X) Ω, Ω⟫_ℂ = starRingEnd ℂ (f X) := by
    intro X; exact (inner_conj_symm _ _).symm
  have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
    intro X Y
    have h1 := htr _ (hψD X) _ (hψD Y)
    rw [← hψm, ← hψm, hfc, hfc] at h1
    exact (starRingEnd ℂ).injective h1
  have hf1 : f 1 = 1 := by
    change ⟪Ω, (ψ 1) Ω⟫_ℂ = 1
    rw [hψ1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]; simp
  have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
    intro a b
    have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
    simpa using h1
  have hdiag : ∀ g : Fin n → ℂ, Matrix.diagonal g = ∑ i, g i • Matrix.single i i (1 : ℂ) := by
    intro g
    rw [← Matrix.sum_single_eq_diagonal]
    simp
  let a₀ : Fin n := ⟨0, hn0⟩
  have hfd : ∀ g : Fin n → ℂ, f (Matrix.diagonal g) = (∑ i, g i) * f (Matrix.single a₀ a₀ 1) := by
    intro g
    rw [hdiag, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hdd i a₀]
  have hval : f (Matrix.single a₀ a₀ 1) = 1 / n := by
    have h1 := hfd (fun _ => 1)
    rw [show (Matrix.diagonal (fun _ : Fin n => (1 : ℂ))) = 1 from Matrix.diagonal_one, hf1] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [eq_div_iff this, mul_comm]; exact h1.symm
  refine ⟨n, by omega, hn0, fun g => ψ (Matrix.diagonal g), fun g => hψD _, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    rw [← hψm, Matrix.diagonal_mul_diagonal]; rfl
  · intro g
    rw [← hψst, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  · intro a g
    rw [← hψs, ← Matrix.diagonal_smul]
  · intro g
    rw [hfc, hfd, hval, mul_one_div]
  · intro x hx
    have h1 : ψ (∑ i : Fin n, Matrix.diagonal (Pi.single i (1 : ℂ))) = 1 := by
      rw [← hψ1]; congr 1
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab; simp [Matrix.diagonal_apply_eq, Pi.single_apply]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have h2 : ∀ s : Finset (Fin n), ψ (∑ i ∈ s, Matrix.diagonal (Pi.single i (1 : ℂ))) * x = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [ψ]
      | insert a s ha ih => rw [Finset.sum_insert ha, hψa, add_mul, ih, add_zero]; exact hx a
    have h3 := h2 Finset.univ
    rwa [h1, one_mul] at h3

/-- `D` has unitaries that are almost orthogonal to a given finite set. -/
private lemma small_unitary {D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ D, ∀ y ∈ D, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    (S : Finset E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ∈ D, star u * u = 1 ∧ ∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((∑ s ∈ S, ‖s‖ ^ 2) / δ ^ 2)
  obtain ⟨n, hn, hn0, Δ, hΔD, hΔm, hΔst, -, hΔτ, hΔ1⟩ := exists_diag hΩ htr hFm hD n₀
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hone : Δ 1 = 1 := by
    have h1 : (1 - Δ 1 : E →L[ℂ] E) = 0 := hΔ1 _ fun i => by
      rw [mul_sub, mul_one, ← hΔm, mul_one, sub_self]
    exact (sub_eq_zero.mp h1).symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hn0.ne'
  have hcz : starRingEnd ℂ ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζn]; simp
  let g : ℕ → Fin n → ℂ := fun m i => (ζ ^ m) ^ (i : ℕ)
  have hgu : ∀ m, star (g m) * g m = 1 := by
    intro m
    funext i
    change starRingEnd ℂ ((ζ ^ m) ^ (i : ℕ)) * (ζ ^ m) ^ (i : ℕ) = 1
    rw [map_pow, map_pow, ← mul_pow, ← mul_pow, hcz, one_pow, one_pow]
  have hsum : ∀ m < n, ∀ l < n, m ≠ l → ∑ i, (star (g l) * g m) i = 0 := by
    intro m hm l hl hml
    set w : ℂ := (starRingEnd ℂ ζ) ^ l * ζ ^ m with hw
    have h1 : ∀ i : Fin n, (star (g l) * g m) i = w ^ (i : ℕ) := by
      intro i
      change starRingEnd ℂ ((ζ ^ l) ^ (i : ℕ)) * (ζ ^ m) ^ (i : ℕ) = _
      rw [map_pow, map_pow, ← mul_pow]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i => w ^ i) n]
    have hw1 : w ≠ 1 := by
      intro h
      have h2 : ζ ^ l * w = ζ ^ m := by
        rw [hw, ← mul_assoc, ← mul_pow, mul_comm ζ, hcz, one_pow, one_mul]
      rw [h, mul_one] at h2
      exact hml (hprim.pow_inj hm hl h2.symm)
    have hwn : w ^ n = 1 := by
      rw [hw, mul_pow, ← pow_mul, ← pow_mul, mul_comm l, mul_comm m, pow_mul, pow_mul, ← map_pow, hprim.pow_eq_one]
      simp
    have h3 := mul_geom_sum w n
    rw [hwn, sub_self] at h3
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hw1)
  have hip : ∀ m l, ⟪(Δ (g m)) Ω, (Δ (g l)) Ω⟫_ℂ = starRingEnd ℂ ((∑ i, (star (g l) * g m) i) / n) := by
    intro m l
    rw [← hΔτ, hΔm, hΔst, mul_apply_eq_comp, adjL (star _), star_star]
  have hU : ∀ m, star (Δ (g m)) * Δ (g m) = 1 := fun m => by rw [← hΔst, ← hΔm, hgu, hone]
  have hon : Orthonormal ℂ (fun m : Fin n => (Δ (g m)) Ω) := by
    rw [orthonormal_iff_ite]
    intro m l
    rw [hip]
    by_cases hml : m = l
    · subst hml
      rw [hgu]; simp [hnc]
    · rw [hsum m m.2 l l.2 (fun h => hml (Fin.ext h))]; simp [hml]
  have hB : ∑ m : Fin n, ∑ s ∈ S, ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 ≤ ∑ s ∈ S, ‖s‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun s _ => hon.sum_inner_products_le s
  by_contra hno
  push Not at hno
  have hbig : ∀ m : Fin n, δ ^ 2 < ∑ s ∈ S, ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 := by
    intro m
    obtain ⟨s, hs, h1⟩ := hno _ (hΔD (g m)) (hU m)
    calc δ ^ 2 < ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 := pow_lt_pow_left₀ h1 hδ.le two_ne_zero
      _ ≤ _ := Finset.single_le_sum (f := fun s => ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2) (fun _ _ => sq_nonneg _) hs
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have h2 : ∑ m : Fin n, δ ^ 2 < ∑ m : Fin n, ∑ s ∈ S, ‖⟪(Δ (g m)) Ω, s⟫_ℂ‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ => hbig m
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h3 : (∑ s ∈ S, ‖s‖ ^ 2) ≤ n * δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hn₀
    refine hn₀.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast hn
  linarith

/-- A trace zero element that commutes with `D` is orthogonal to `D Ω`. -/
private lemma orth_D {L D : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    {Ω : E} (hDL : ∀ x ∈ D, x ∈ L)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = D)
    {z : E →L[ℂ] E} (hz : z ∈ L) (hzD : ∀ x ∈ D, x * z = z * x) (hz0 : ⟪z Ω, Ω⟫_ℂ = 0) :
    ∀ d ∈ D, ⟪z Ω, d Ω⟫_ℂ = 0 := by
  have hFD : ∀ j, ∀ x ∈ F j, x ∈ D := by
    intro j x hx
    rw [← SetLike.mem_coe, ← hD]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨_, hx⟩)
  have hswap : ∀ x ∈ D, ∀ y ∈ D, ⟪z Ω, (x * y) Ω⟫_ℂ = ⟪z Ω, (y * x) Ω⟫_ℂ := by
    intro x hx y hy
    have h1 : ∀ x ∈ D, ∀ y ∈ D, ⟪z Ω, (x * y) Ω⟫_ℂ = ⟪(z * (star y * star x)) Ω, Ω⟫_ℂ := by
      intro x hx y hy
      have h2 := hzD (star (x * y)) (star_mem (mul_mem hx hy))
      rw [adjR, ← mul_apply_eq_comp, h2, star_mul]
    rw [h1 x hx y hy, h1 y hy x hx, ← mul_assoc, htr _ (mul_mem hz (hDL _ (star_mem hy))) _ (hDL _ (star_mem hx)),
      ← mul_assoc, hzD _ (star_mem hx), mul_assoc]
  have hFj : ∀ j, ∀ x ∈ F j, ⟪z Ω, x Ω⟫_ℂ = 0 := by
    intro j x hx
    obtain ⟨n, -, ⟨φ⟩⟩ := hFm j
    let ψ : Matrix (Fin n) (Fin n) ℂ → (E →L[ℂ] E) := fun X => (φ.symm X : E →L[ℂ] E)
    have hψD : ∀ X, ψ X ∈ D := fun X => hFD _ _ (φ.symm X).2
    have hψm : ∀ X Y, ψ (X * Y) = ψ X * ψ Y := by intro X Y; simp [ψ]
    let f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun X => ⟪z Ω, (ψ X) Ω⟫_ℂ
        map_add' := by
          intro X Y
          have : ψ (X + Y) = ψ X + ψ Y := by simp [ψ]
          rw [this, ContinuousLinearMap.add_apply, inner_add_right]
        map_smul' := by
          intro a X
          have : ψ (a • X) = a • ψ X := by simp [ψ]
          rw [this, ContinuousLinearMap.smul_apply, inner_smul_right]; rfl }
    have hft : ∀ X Y, f (X * Y) = f (Y * X) := by
      intro X Y
      change ⟪z Ω, (ψ (X * Y)) Ω⟫_ℂ = ⟪z Ω, (ψ (Y * X)) Ω⟫_ℂ
      rw [hψm, hψm]; exact hswap _ (hψD X) _ (hψD Y)
    have hf1 : f 1 = 0 := by
      change ⟪z Ω, (ψ 1) Ω⟫_ℂ = 0
      have : ψ 1 = 1 := by simp [ψ]
      rw [this]; exact hz0
    have hdd : ∀ a b : Fin n, f (Matrix.single a a 1) = f (Matrix.single b b 1) := by
      intro a b
      have h1 := hft (Matrix.single a b 1) (Matrix.single b a 1)
      simpa using h1
    have hoff : ∀ a b : Fin n, a ≠ b → f (Matrix.single a b 1) = 0 := by
      intro a b hab
      have h1 := hft (Matrix.single a a 1) (Matrix.single a b 1)
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hab.symm, map_zero, mul_one] at h1
      exact h1
    have hdz : ∀ a : Fin n, f (Matrix.single a a 1) = 0 := by
      intro a
      have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = ∑ b, Matrix.single b b 1 := by
        rw [Matrix.sum_single_eq_diagonal]; exact Matrix.diagonal_one.symm
      rw [h1, map_sum, Finset.sum_congr rfl fun b _ => hdd b a, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hf1
      have hn : (n : ℂ) ≠ 0 := by
        have := a.pos
        exact_mod_cast this.ne'
      exact (mul_eq_zero.mp hf1).resolve_left hn
    have hf0 : ∀ X, f X = 0 := by
      intro X
      rw [Matrix.matrix_eq_sum_single X, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      have h1 : Matrix.single a b (X a b) = X a b • Matrix.single a b (1 : ℂ) := by simp
      rw [h1, map_smul]
      by_cases hab : a = b
      · subst hab; rw [hdz, smul_zero]
      · rw [hoff a b hab, smul_zero]
    have h1 := hf0 (φ ⟨x, hx⟩)
    have h2 : ψ (φ ⟨x, hx⟩) = x := by simp [ψ]
    change ⟪z Ω, (ψ (φ ⟨x, hx⟩)) Ω⟫_ℂ = 0 at h1
    rwa [h2] at h1
  set Z := (Submodule.span ℂ {ξ : E | ∃ j, ∃ x ∈ F j, ξ = x Ω}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ j, ∀ x ∈ F j, x Ω ∈ Z := fun j x hx =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, x, hx, rfl⟩)
  have hinv : ∀ i, ∀ y ∈ F i, ∀ w ∈ Z, y w ∈ Z := by
    intro i y hy w hw
    refine clspan_map hZc y ?_ hw
    rintro _ ⟨j, x, hx, rfl⟩
    exact hmem (max i j) (y * x) (mul_mem (hF (le_max_left i j) hy) (hF (le_max_right i j) hx))
  have hP : Z.starProjection ∈ Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E))) := by
    intro g hg
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    exact proj_commute Z g (hinv j g hj) (hinv j _ (star_mem hj))
  intro d hd
  have hd' : d ∈ Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) := by rw [hD]; exact hd
  have h1 := congrArg (fun g : E →L[ℂ] E => g Ω) (hd' _ hP)
  have h2 : Z.starProjection (d Ω) = d (Z.starProjection Ω) := h1
  have hΩZ : Ω ∈ Z := hmem 0 1 (one_mem _)
  rw [Submodule.starProjection_eq_self_iff.mpr hΩZ] at h2
  have h3 : d Ω ∈ Z := by rw [← h2]; exact Submodule.starProjection_apply_mem _ _
  have h4 := clspan_map (W := (⊥ : Submodule ℂ ℂ).comap ((innerSL ℂ (z Ω)).toLinearMap)) (S := {ξ : E | ∃ j, ∃ x ∈ F j, ξ = x Ω})
    (isClosed_singleton.preimage (innerSL ℂ (z Ω)).continuous) 1 ?_ h3
  · exact h4
  · rintro _ ⟨j, x, hx, rfl⟩
    exact hFj j x hx

private lemma good_tail {a : Bool × (E →L[ℂ] E)} {m} (hl : Good Y Ω (a :: m)) :
    Good Y Ω m ∧ (∀ b ∈ m.head?, b.1 ≠ a.1) ∧ a.2 ∈ Y a.1 ∧ ⟪a.2 Ω, Ω⟫_ℂ = 0 :=
  ⟨⟨(List.isChain_cons.mp hl.1).2, fun b hb => hl.2 b (by simp [hb])⟩,
    fun b hb => ((List.isChain_cons.mp hl.1).1 b hb).symm, hl.2 a (by simp)⟩

private lemma vac_U (hΩ : ‖Ω‖ = 1) {c c' : Bool} (hcc : c ≠ c') {g : E →L[ℂ] E} (hg : g ∈ Y c) :
    g Ω ∈ US Y Ω c' := by
  set t := (starRingEnd ℂ ⟪g Ω, Ω⟫_ℂ) with ht
  have h1 := mul_U (center_mem hg t) (center_zero hΩ g) (vac_mem_U (Y := Y) (Ω := Ω) c)
  have h2 := (US Y Ω c').add_mem (V_le_U hcc h1) ((US Y Ω c').smul_mem t (vac_mem_U c'))
  have h3 : (g - t • (1 : E →L[ℂ] E)) Ω + t • Ω = g Ω := by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, one_apply_eq_self, sub_add_cancel]
  rwa [h3] at h2

/-- A word applied to a vector of `D Ω`. -/
private lemma pre_word (hΩ : ‖Ω‖ = 1) {g : E →L[ℂ] E} (hg : g ∈ Y true) :
    ∀ l, Good Y Ω l → ((∀ a ∈ l.head?, a.1 ≠ false) → (l.map Prod.snd).prod (g Ω) ∈ US Y Ω false) ∧
      ((∃ a ∈ l.head?, a.1 = false) → (l.map Prod.snd).prod (g Ω) ∈ VS Y Ω false) := by
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    simpa using vac_U (Y := Y) hΩ (c := true) (c' := false) (by decide) hg
  | cons a m ih =>
    intro hl
    obtain ⟨hm, hh, hx, hx0⟩ := good_tail hl
    obtain ⟨c, x⟩ := a
    have e1 : (((c, x) :: m).map Prod.snd).prod (g Ω) = x ((m.map Prod.snd).prod (g Ω)) := by simp
    rw [e1]
    cases c with
    | false =>
      exact ⟨fun h => absurd rfl (h (false, x) (by simp)), fun _ => mul_U hx hx0 ((ih hm).1 hh)⟩
    | true =>
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      cases m with
      | nil =>
        have h1 := vac_U (Y := Y) hΩ (c := true) (c' := false) (by decide) (mul_mem hx hg)
        simpa using h1
      | cons b m' =>
        have hb : b.1 = false := by simpa using hh b (by simp)
        exact V_le_U (c := true) (c' := false) (by decide) (mul_U hx hx0 (V_le_U (c := false) (c' := true) (by decide) ((ih hm).2 ⟨b, by simp, hb⟩)))

/-- The relative commutant of `D` is trivial. -/
private lemma key_orth {L : StarSubalgebra ℂ (E →L[ℂ] E)} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hYL : ∀ c, ∀ x ∈ Y c, x ∈ L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0)
    (hsm : ∀ (S : Finset E) (δ : ℝ), 0 < δ → ∃ u ∈ Y true, star u * u = 1 ∧ ∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ)
    {z : E →L[ℂ] E} (hz : z ∈ L) (hzD : ∀ x ∈ Y true, x * z = z * x)
    {d : E →L[ℂ] E} (hd : d ∈ Y true) {w : E} (hw : w ∈ VS Y Ω false) : ⟪z Ω, d w⟫_ℂ = 0 := by
  have hu1 : ∀ u : E →L[ℂ] E, star u * u = 1 → ∀ ξ η, ⟪u ξ, u η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
    intro u hu ξ η
    rw [adjR, ← mul_apply_eq_comp, hu, one_apply_eq_self]
  have hun : ∀ u : E →L[ℂ] E, star u * u = 1 → ∀ ξ, ‖u ξ‖ = ‖ξ‖ := by
    intro u hu ξ
    have h1 := congrArg Complex.re (hu1 u hu ξ ξ)
    rw [insq, insq, Complex.ofReal_re, Complex.ofReal_re] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h1
  let P : (E →L[ℂ] E) → Prop := fun y => y ∈ L ∧ ∃ (S : Finset E) (C : ℝ), 0 ≤ C ∧
    ∀ u ∈ Y true, star u * u = 1 → ∀ δ : ℝ, (∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ) → 0 ≤ δ →
      ‖⟪y (u ((star d) Ω)), u w⟫_ℂ‖ ≤ C * δ
  have case1 : ∀ x ∈ Y true, P x := by
    intro x hx
    refine ⟨hYL _ x hx, ∅, 0, le_rfl, fun u hu huu δ _ _ => ?_⟩
    have h1 : ⟪x (u ((star d) Ω)), u w⟫_ℂ = ⟪(star u * x * u * star d) Ω, w⟫_ℂ := by
      rw [adjR]; rfl
    rw [h1, U_orth_V hfree (vac_U (Y := Y) hΩ (c := true) (c' := false) (by decide)
      (mul_mem (mul_mem (mul_mem (star_mem hu) hx) hu) (star_mem hd))) hw]
    simp
  have case2 : ∀ x ∈ Y true, ∀ m, Good Y Ω m → (∃ a ∈ m.head?, a.1 = false) → (m.map Prod.snd).prod ∈ L →
      P (x * (m.map Prod.snd).prod) := by
    intro x hx m hm hm' hmL
    set q := (m.map Prod.snd).prod with hq
    refine ⟨mul_mem (hYL _ x hx) hmL, {x Ω}, ‖q‖ * ‖(star d) Ω‖ * ‖w‖, by positivity, fun u hu huu δ hδ hδ0 => ?_⟩
    have hη : q (u ((star d) Ω)) ∈ VS Y Ω false :=
      (pre_word hΩ (mul_mem hu (star_mem hd)) m hm).2 hm'
    set η := q (u ((star d) Ω)) with hηd
    have hηn : ‖η‖ ≤ ‖q‖ * ‖(star d) Ω‖ := by
      rw [hηd, ← hun u huu ((star d) Ω)]; exact q.le_opNorm _
    have h1 : ⟪(x * q) (u ((star d) Ω)), u w⟫_ℂ = ⟪(star u * x) η, w⟫_ℂ := by
      rw [adjR]; rfl
    have h2 : ⟪(star u * x) Ω, Ω⟫_ℂ = ⟪x Ω, u Ω⟫_ℂ := by
      rw [adjR]; rfl
    rw [h1, slice hΩ hfree (mul_mem (star_mem hu) hx) (V_le_U (c' := true) (by decide) hη) (V_le_U (by decide) hw), h2, norm_mul]
    have h3 : ‖⟪x Ω, u Ω⟫_ℂ‖ ≤ δ := by rw [norm_inner_symm]; exact hδ _ (by simp)
    calc ‖⟪x Ω, u Ω⟫_ℂ‖ * ‖⟪η, w⟫_ℂ‖ ≤ δ * (‖η‖ * ‖w‖) :=
          mul_le_mul h3 (norm_inner_le_norm _ _) (norm_nonneg _) hδ0
      _ ≤ δ * (‖q‖ * ‖(star d) Ω‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηn (norm_nonneg _)) hδ0
      _ = _ := by ring
  have hwL : ∀ l, Good Y Ω l → (l.map Prod.snd).prod ∈ L := by
    intro l hl
    refine list_prod_mem fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hYL _ _ (hl.2 a ha).1
  have hword : ∀ l, Good Y Ω l → P (l.map Prod.snd).prod := by
    intro l hl
    cases l with
    | nil => simpa using case1 1 (one_mem _)
    | cons a m =>
      obtain ⟨hm, hh, hx, hx0⟩ := good_tail hl
      obtain ⟨c, x⟩ := a
      cases c with
      | false =>
        have h1 := case2 1 (one_mem _) _ hl ⟨(false, x), by simp, rfl⟩ (hwL _ hl)
        rwa [one_mul] at h1
      | true =>
        cases m with
        | nil => simpa using case1 x hx
        | cons b m' =>
          have hb : b.1 = false := by simpa using hh b (by simp)
          have h1 := case2 x hx _ hm ⟨b, by simp, hb⟩ (hwL _ hm)
          rwa [List.map_cons, List.prod_cons]
  have hspan : ∀ v ∈ Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}, ∃ y, P y ∧ v = y Ω := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨l, hl, rfl⟩ := hv
      exact ⟨_, hword l hl, rfl⟩
    | zero => exact ⟨0, ⟨zero_mem _, ∅, 0, le_rfl, fun u _ _ δ _ _ => by simp⟩, by simp⟩
    | add v v' _ _ h1 h2 =>
      classical
      obtain ⟨y, ⟨hy, S, C, hC, h⟩, rfl⟩ := h1
      obtain ⟨y', ⟨hy', S', C', hC', h'⟩, rfl⟩ := h2
      refine ⟨y + y', ⟨add_mem hy hy', S ∪ S', C + C', add_nonneg hC hC', fun u hu huu δ hδ hδ0 => ?_⟩, rfl⟩
      rw [ContinuousLinearMap.add_apply, inner_add_left, add_mul]
      exact (norm_add_le _ _).trans (add_le_add
        (h u hu huu δ (fun s hs => hδ s (Finset.mem_union_left _ hs)) hδ0)
        (h' u hu huu δ (fun s hs => hδ s (Finset.mem_union_right _ hs)) hδ0))
    | smul a v _ h1 =>
      obtain ⟨y, ⟨hy, S, C, hC, h⟩, rfl⟩ := h1
      refine ⟨a • y, ⟨L.smul_mem hy a, S, ‖a‖ * C, by positivity, fun u hu huu δ hδ hδ0 => ?_⟩, rfl⟩
      rw [ContinuousLinearMap.smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h u hu huu δ hδ hδ0) (norm_nonneg _)
  have hα : ∀ u ∈ Y true, star u * u = 1 → ⟪z Ω, d w⟫_ℂ = ⟪z (u ((star d) Ω)), u w⟫_ℂ := by
    intro u hu huu
    have h1 : z (u ((star d) Ω)) = u (z ((star d) Ω)) :=
      congrArg (fun g : E →L[ℂ] E => g ((star d) Ω)) (hzD u hu).symm
    have h2 : z ((star d) Ω) = (star d) (z Ω) :=
      congrArg (fun g : E →L[ℂ] E => g Ω) (hzD _ (star_mem hd)).symm
    rw [h1, hu1 u huu, h2, adjR]
  have hbound : ∀ ε : ℝ, 0 < ε → ‖⟪z Ω, d w⟫_ℂ‖ ≤ (‖star d‖ * ‖w‖ + 1) * ε := by
    intro ε hε
    have h0 : z Ω ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure := by
      rw [words_dense hΩ hcyc hL]; trivial
    obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.mp h0 ε hε
    obtain ⟨y, ⟨hyL, S, C, hC, h⟩, rfl⟩ := hspan v hv
    obtain ⟨u, hu, huu, hus⟩ := hsm S (ε / (C + 1)) (by positivity)
    have h1 := h u hu huu _ hus (by positivity)
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have h3 : ‖(z - y) ((u * star d) Ω)‖ ≤ ‖star d‖ * ε := by
      have h4 := rmul htr (sub_mem hz hyL) (mul_mem (hYL _ u hu) (hYL _ _ (star_mem hd)))
      have h5 : ‖u * star d‖ ≤ ‖star d‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => by
          rw [mul_apply_eq_comp, hun u huu]; exact (star d).le_opNorm _
      refine h4.trans (mul_le_mul h5 ?_ (norm_nonneg _) (norm_nonneg _))
      rw [ContinuousLinearMap.sub_apply, ← dist_eq_norm]; exact hvd.le
    have h6 : ⟪z (u ((star d) Ω)), u w⟫_ℂ = ⟪(z - y) ((u * star d) Ω), u w⟫_ℂ + ⟪y (u ((star d) Ω)), u w⟫_ℂ := by
      rw [ContinuousLinearMap.sub_apply, inner_sub_left, mul_apply_eq_comp, sub_add_cancel]
    rw [hα u hu huu, h6]
    refine (norm_add_le _ _).trans ?_
    have h7 : ‖⟪(z - y) ((u * star d) Ω), u w⟫_ℂ‖ ≤ ‖star d‖ * ε * ‖w‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hun u huu]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    linarith
  by_contra hne
  have hp : 0 < ‖⟪z Ω, d w⟫_ℂ‖ := norm_pos_iff.mpr hne
  set K := ‖star d‖ * ‖w‖ + 1 with hK
  have hKp : 0 < K := by positivity
  have h1 := hbound (‖⟪z Ω, d w⟫_ℂ‖ / (2 * K)) (by positivity)
  have h2 : K * (‖⟪z Ω, d w⟫_ℂ‖ / (2 * K)) = ‖⟪z Ω, d w⟫_ℂ‖ / 2 := by field_simp
  rw [h2] at h1
  linarith

private lemma center_triv {L : StarSubalgebra ℂ (E →L[ℂ] E)} {F : ℕ → StarSubalgebra ℂ (E →L[ℂ] E)}
    (hΩ : ‖Ω‖ = 1) (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hL : Set.centralizer (Set.centralizer ((Y true : Set (E →L[ℂ] E)) ∪ Y false)) = L)
    (hYL : ∀ c, ∀ x ∈ Y c, x ∈ L)
    (hfree : ∀ l, l ≠ [] → Good Y Ω l → ⟪wv Ω l, Ω⟫_ℂ = 0) (hF : Monotone F)
    (hFm : ∀ j, ∃ k, j ≤ k ∧ Nonempty (F j ≃⋆ₐ[ℂ] Matrix (Fin k) (Fin k) ℂ))
    (hD : Set.centralizer (Set.centralizer (⋃ j, (F j : Set (E →L[ℂ] E)))) = Y true)
    {z : E →L[ℂ] E} (hz : z ∈ L) (hzD : ∀ x ∈ Y true, x * z = z * x) :
    ∃ c : ℂ, z = c • (1 : E →L[ℂ] E) := by
  set t := (starRingEnd ℂ ⟪z Ω, Ω⟫_ℂ) with ht
  set z' := z - t • (1 : E →L[ℂ] E) with hz'
  have h0 : ⟪z' Ω, Ω⟫_ℂ = 0 := center_zero hΩ z
  have hzL : z' ∈ L := sub_mem hz (L.smul_mem (one_mem _) t)
  have hzD' : ∀ x ∈ Y true, x * z' = z' * x := by
    intro x hx
    rw [hz', mul_sub, sub_mul, hzD x hx, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hO := orth_D (hYL true) htr hF hFm hD hzL hzD' h0
  have hsm : ∀ (S : Finset E) (δ : ℝ), 0 < δ → ∃ u ∈ Y true, star u * u = 1 ∧ ∀ s ∈ S, ‖⟪u Ω, s⟫_ℂ‖ ≤ δ :=
    fun S δ hδ => small_unitary hΩ (fun x hx y hy => htr x (hYL _ x hx) y (hYL _ y hy)) hFm hD S hδ
  have hK : ∀ d ∈ Y true, ∀ w ∈ VS Y Ω false, ⟪z' Ω, d w⟫_ℂ = 0 := fun d hd w hw =>
    key_orth hΩ htr hcyc hL hYL hfree hsm hzL hzD' hd hw
  have hall : ∀ l, Good Y Ω l → ⟪z' Ω, wv Ω l⟫_ℂ = 0 := by
    intro l hl
    cases l with
    | nil => simpa [wv] using h0
    | cons a m =>
      obtain ⟨hm, hh, hx, hx0⟩ := good_tail hl
      obtain ⟨c, x⟩ := a
      cases c with
      | false =>
        have h1 := hK 1 (one_mem _) _ (wv_mem_V hl ⟨(false, x), by simp, rfl⟩)
        exact h1
      | true =>
        have e1 : wv Ω ((true, x) :: m) = x (wv Ω m) := by simp [wv]
        rw [e1]
        cases m with
        | nil => simpa [wv] using hO x hx
        | cons b m' =>
          have hb : b.1 = false := by simpa using hh b (by simp)
          exact hK x hx _ (wv_mem_V hm ⟨b, by simp, hb⟩)
  have h1 : z' Ω ∈ (Submodule.span ℂ {ξ | ∃ l, Good Y Ω l ∧ ξ = wv Ω l}).topologicalClosure := by
    rw [words_dense hΩ hcyc hL]; trivial
  have h2 := clspan_map (W := (⊥ : Submodule ℂ ℂ).comap ((innerSL ℂ (z' Ω)).toLinearMap))
    (isClosed_singleton.preimage (innerSL ℂ (z' Ω)).continuous) 1 (by
      rintro _ ⟨l, hl, rfl⟩
      exact hall l hl) h1
  have h3 : ⟪z' Ω, z' Ω⟫_ℂ = 0 := h2
  exact ⟨t, sub_eq_zero.mp (sepL htr hcyc hzL (inner_self_eq_zero.mp h3))⟩

private lemma pm_norm {v e : E →L[ℂ] E} (hep : IsStarProjection e) (h : star v * v = e) (ξ : E) :
    ‖v ξ‖ ≤ ‖ξ‖ := by
  have h1 := congrArg Complex.re (ip_sq (x := v) ξ)
  rw [h, tr_proj hep, Complex.ofReal_re] at h1
  exact sqle (norm_nonneg _) (norm_nonneg _) (h1 ▸ pow_le_pow_left₀ (norm_nonneg _) (proj_norm_le hep ξ) 2)

private lemma sum_orth_sq (N : ℕ) (R : ℕ → E) (h : ∀ i < N, ∀ j < N, i ≠ j → ⟪R i, R j⟫_ℂ = 0) :
    ‖∑ i ∈ Finset.range N, R i‖ ^ 2 = ∑ i ∈ Finset.range N, ‖R i‖ ^ 2 := by
  have h1 : ⟪∑ i ∈ Finset.range N, R i, ∑ i ∈ Finset.range N, R i⟫_ℂ = ∑ i ∈ Finset.range N, ⟪R i, R i⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hij
      exact h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij.symm
    · intro h'; exact absurd hi h'
  have h2 := congrArg Complex.re h1
  rw [resq, Complex.re_sum] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => resq _

/-- Right multiplication by `r` as a projection in the commutant. -/
private lemma right_proj {L : StarSubalgebra ℂ (E →L[ℂ] E)} (Ω : E) (r : E →L[ℂ] E) :
    ∃ Z : Submodule ℂ E, ∃ q : E →L[ℂ] E, IsStarProjection q ∧ (∀ x ∈ L, x * q = q * x) ∧
      (∀ ξ, q ξ ∈ Z) ∧ (∀ x ∈ L, q (x (r Ω)) = x (r Ω)) ∧
      Z = (Submodule.span ℂ {ξ : E | ∃ x ∈ L, ξ = x (r Ω)}).topologicalClosure := by
  set Z := (Submodule.span ℂ {ξ : E | ∃ x ∈ L, ξ = x (r Ω)}).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace Z := hZc.completeSpace_coe
  have hmem : ∀ x ∈ L, x (r Ω) ∈ Z := fun x hx =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  have hinv : ∀ y ∈ L, ∀ z ∈ Z, y z ∈ Z := by
    intro y hy z hz
    refine clspan_map hZc y ?_ hz
    rintro _ ⟨x, hx, rfl⟩
    exact hmem (y * x) (mul_mem hy hx)
  exact ⟨Z, Z.starProjection, isStarProjection_starProjection,
    fun x hx => proj_commute Z x (hinv x hx) (hinv _ (star_mem hx)),
    fun ξ => Submodule.starProjection_apply_mem _ _,
    fun x hx => Submodule.starProjection_eq_self_iff.mpr (hmem x hx), rfl⟩

private def K0 : ℝ := 2 * Real.sqrt (2 * (1 + 4))

private lemma K0_nonneg : 0 ≤ K0 := by unfold K0; positivity

/-- On the part of `e E` under the right projection the operator is close to the commutant of the corner. -/
private lemma corner_dist {L M : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} {G e a r q : E →L[ℂ] E} {ε : ℝ} (hε : 0 ≤ ε)
    (hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M)
    (hML : ∀ x ∈ M, x ∈ L ∧ e * x = x * e) (hLM : ∀ x ∈ L, e * x = x → x * e = x → x ∈ M)
    (heL : e ∈ L) (hep : IsStarProjection e) (hGe : G * e = e * G)
    (hcor : ∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖)
    (haL : a ∈ L) (haa : star a * a = r) (hea : e * a = a)
    {Z : Submodule ℂ E} (hqp : IsStarProjection q) (hqL : ∀ x ∈ L, x * q = q * x) (hqZ : ∀ ξ, q ξ ∈ Z)
    (hZ : Z = (Submodule.span ℂ {ξ : E | ∃ x ∈ L, ξ = x (r Ω)}).topologicalClosure) :
    ∃ S : E →L[ℂ] E, (∀ x ∈ M, x * S = S * x) ∧ ‖G * (e * q) - S‖ ≤ (K0 + 1) * ε := by
  have hee := hep.isIdempotentElem.eq
  have hqq := hqp.isIdempotentElem.eq
  have hes := hep.isSelfAdjoint.star_eq
  have hen : ‖e‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact proj_norm_le hep ξ
  have hqn : ‖q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => by
    rw [one_mul]; exact proj_norm_le hqp ξ
  set p := e * q with hp
  set T := G * p with hT
  have hpp : p * p = p := by
    rw [hp, mul_assoc, ← mul_assoc q, ← hqL e heL, mul_assoc e q q, hqq, ← mul_assoc, hee]
  have hpM : ∀ x ∈ M, p * x = x * p := by
    intro x hx
    obtain ⟨hxL, hxe⟩ := hML x hx
    rw [hp, mul_assoc, ← hqL x hxL, ← mul_assoc, hxe, mul_assoc]
  have hpn : ‖p‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hen (norm_nonneg _) hqn)
  have hTp : T * p = T := by rw [hT, mul_assoc, hpp]
  have hcomm : ∀ x ∈ M, ‖x‖ ≤ 1 → ‖T * x - x * T‖ ≤ ε := by
    intro x hx hx1
    obtain ⟨hxL, hxe⟩ := hML x hx
    set y := e * x with hy
    have hyL : y ∈ L := mul_mem heL hxL
    have hy1 : e * y = y := by rw [hy, ← mul_assoc, hee]
    have hy2 : y * e = y := by rw [hy, mul_assoc, ← hxe, ← mul_assoc, hee]
    have hid : T * x - x * T = (G * y - y * G) * q := by
      have e1 : T * x = G * y * q := by
        rw [hT, mul_assoc, hp, mul_assoc e, ← hqL x hxL, ← mul_assoc e, ← mul_assoc G]
      have e2 : x * T = y * G * q := by
        rw [hT, hp, ← mul_assoc G, hGe, ← mul_assoc x, ← mul_assoc x, ← hxe]
      rw [e1, e2, sub_mul]
    have hyn : ‖y‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hen (norm_nonneg _) hx1)
    rw [hid]
    calc _ ≤ ‖G * y - y * G‖ * ‖q‖ := norm_mul_le _ _
      _ ≤ (ε * ‖y‖) * 1 := mul_le_mul (hcor y hyL hy1 hy2) hqn (norm_nonneg _) (by positivity)
      _ ≤ ε := by rw [mul_one]; exact mul_le_of_le_one_right hε hyn
  have hδ : commSeminorm (M : Set (E →L[ℂ] E)) T ≤ ε := by
    refine Real.sSup_le ?_ hε
    rintro _ ⟨x, hx, hx1, rfl⟩
    exact hcomm x hx hx1
  have hCyc : ∀ w : E, p w ∈ closure (Set.range (fun x : M => (x : E →L[ℂ] E) (a Ω))) := by
    intro w
    let f : M →ₗ[ℂ] E :=
      { toFun := fun x => (x : E →L[ℂ] E) (a Ω)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : e (q w) ∈ (LinearMap.range f).topologicalClosure := by
      have h2 := hqZ w
      rw [hZ] at h2
      refine clspan_map (Submodule.isClosed_topologicalClosure _) e ?_ h2
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.le_topologicalClosure _ ?_
      have hse : star a * e = star a := by
        have := congrArg star hea
        rwa [star_mul, hes] at this
      refine ⟨⟨e * x * star a, hLM _ (mul_mem (mul_mem heL hx) (star_mem haL)) ?_ ?_⟩, ?_⟩
      · rw [← mul_assoc, ← mul_assoc, hee]
      · rw [mul_assoc, hse]
      · change (e * x * star a) (a Ω) = e (x (r Ω))
        rw [← haa]; rfl
    exact h1
  have hT1 : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (E →L[ℂ] E))) ≤ K0 * ε := by
    refine dist_of_amp E M hM T (K0 * ε) (mul_nonneg K0_nonneg hε) ?_
    intro n X D Q hX hD hQ
    refine (amplified_comm_bound_of_cyclic (C := 4) (by norm_num)
      (fun K _ _ _ M hV u B hB hu n h hM hsa => groth_main hV u B hB hu n h hM hsa) hM p hpM hpn hpp hCyc T hTp
      n X D Q hX hD hQ).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ K0_nonneg) (norm_nonneg _)
  rcases hε.eq_or_lt with h0 | h0
  · refine ⟨T, fun x hx => ?_, ?_⟩
    · have h1 := norm_comm_le_commSeminorm_mul (T := T) hx
      have h2 : ‖T * x - x * T‖ ≤ 0 := by
        refine h1.trans ?_
        exact mul_nonpos_of_nonpos_of_nonneg (hδ.trans h0.symm.le) (norm_nonneg _)
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp h2)).symm
    · rw [sub_self, norm_zero, ← h0, mul_zero]
  · have h1 : sInf ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (E →L[ℂ] E))) < (K0 + 1) * ε :=
      hT1.trans_lt (by nlinarith)
    have hne : ((fun Z => ‖T - Z‖) '' Set.centralizer (M : Set (E →L[ℂ] E))).Nonempty :=
      Set.Nonempty.image _ ⟨1, fun x _ => by simp⟩
    obtain ⟨_, ⟨S, hS, rfl⟩, h2⟩ := exists_lt_of_csInf_lt hne h1
    exact ⟨S, fun x hx => hS x hx, h2.le⟩

private lemma columns {L D : StarSubalgebra ℂ (E →L[ℂ] E)} {Ω : E} (hΩ : ‖Ω‖ = 1)
    (htr : ∀ x ∈ L, ∀ y ∈ L, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hcyc : Dense {ξ : E | ∃ x ∈ L, ξ = x Ω})
    (hLL : Set.centralizer (Set.centralizer (L : Set (E →L[ℂ] E))) = L)
    (hDD : Set.centralizer (Set.centralizer (D : Set (E →L[ℂ] E))) = D) (hDL : ∀ x ∈ D, x ∈ L)
    (hcen : ∀ z ∈ L, (∀ x ∈ D, x * z = z * x) → ∃ c : ℂ, z = c • (1 : E →L[ℂ] E))
    {N : ℕ} {ε : ℝ} {G e : E →L[ℂ] E} (hN : 0 < N) (hε : 0 ≤ ε) (hG : ∀ x ∈ D, G * x = x * G) (heD : e ∈ D)
    (hep : IsStarProjection e) (heτ : ⟪e Ω, Ω⟫_ℂ = 1 / (N : ℂ))
    (hcor : ∀ x ∈ L, e * x = x → x * e = x → ‖G * x - x * G‖ ≤ ε * ‖x‖)
    {r : E →L[ℂ] E} (hr : r ∈ L) (hrp : IsStarProjection r) (hrτ : (⟪r Ω, Ω⟫_ℂ).re ≤ 1 / (N : ℝ)) :
    ∃ b ∈ L, r * b = b ∧ ∀ x ∈ L, ‖G ((x * r) Ω) - (x * b) Ω‖ ≤ (K0 + 1) * ε * ‖(x * r) Ω‖ := by
  have hsep : ∀ x ∈ L, x Ω = 0 → x = 0 := fun x hx h => sepL htr hcyc hx h
  have hee := hep.isIdempotentElem.eq
  have hes := hep.isSelfAdjoint.star_eq
  obtain ⟨v, hv1, hv2, hv3⟩ := units hΩ hDD (fun z hz h => hcen z (hDL z hz) h)
    (fun x hx y hy => htr x (hDL x hx) y (hDL y hy)) (fun x hx h => hsep x (hDL x hx) h) heD hep hN heτ
  have hle : (⟪r Ω, Ω⟫_ℂ).re ≤ (⟪e Ω, Ω⟫_ℂ).re := by
    rw [heτ, show (1 : ℂ) / (N : ℂ) = ((1 / N : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]; exact hrτ
  obtain ⟨a, haL, haa, hea⟩ := compare hLL (fun z hz h => hcen z hz fun x hx => h x (hDL x hx)) htr hsep hr
    (hDL e heD) hrp hep hle
  obtain ⟨Z, q, hqp, hqL, hqZ, hqr, hZ⟩ := right_proj (L := L) Ω r
  let M : StarSubalgebra ℂ (E →L[ℂ] E) := StarSubalgebra.centralizer ℂ ((Cmt L : Set (E →L[ℂ] E)) ∪ {e})
  have hM : Set.centralizer (Set.centralizer (M : Set (E →L[ℂ] E))) = M := by
    rw [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer]
  have hML : ∀ x ∈ M, x ∈ L ∧ e * x = x * e := by
    intro x hx
    have h1 := (StarSubalgebra.mem_centralizer_iff ℂ).mp hx
    refine ⟨?_, (h1 e (Or.inr rfl)).1⟩
    rw [← SetLike.mem_coe, ← hLL]
    exact fun g hg => (h1 g (Or.inl hg)).1
  have hLM : ∀ x ∈ L, e * x = x → x * e = x → x ∈ M := by
    intro x hx h1 h2
    refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro g (hg | hg)
    · exact ⟨((show g ∈ Cmt L from hg) x hx).symm, ((star_mem (show g ∈ Cmt L from hg)) x hx).symm⟩
    · rw [Set.mem_singleton_iff.mp hg, hes, h1, h2]; exact ⟨rfl, rfl⟩
  obtain ⟨S₀, hS₀, hS₀n⟩ := corner_dist (Ω := Ω) hε hM hML hLM (hDL e heD) hep (hG e heD) hcor haL haa hea hqp hqL hqZ hZ
  have hve : ∀ i < N, v i * e = v i := fun i hi => isom_e hee hes (hv1 i hi).2
  have hev : ∀ i < N, e * star (v i) = star (v i) := by
    intro i hi
    have := congrArg star (hve i hi)
    rwa [star_mul, hes] at this
  set S : E →L[ℂ] E := ∑ i ∈ Finset.range N, v i * S₀ * star (v i) with hS
  have hSL : S ∈ Cmt L := by
    intro x hx
    have h1 : ∀ i < N, ∀ j < N, S₀ * (star (v i) * x * v j) = (star (v i) * x * v j) * S₀ := by
      intro i hi j hj
      refine (hS₀ _ (hLM _ (mul_mem (mul_mem (star_mem (hDL _ (hv1 i hi).1)) hx) (hDL _ (hv1 j hj).1)) ?_ ?_)).symm
      · rw [← mul_assoc, ← mul_assoc, hev i hi]
      · rw [mul_assoc, hve j hj]
    have e1 : S * x = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * (S₀ * (star (v i) * x * v j)) * star (v j) := by
      rw [hS, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc v i * S₀ * star (v i) * x = v i * S₀ * star (v i) * x * ∑ j ∈ Finset.range N, v j * star (v j) := by
            rw [hv3, mul_one]
        _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]
    have e2 : x * S = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * ((star (v i) * x * v j) * S₀) * star (v j) := by
      calc x * S = (∑ i ∈ Finset.range N, v i * star (v i)) * (x * S) := by rw [hv3, one_mul]
        _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hS, Finset.mul_sum, Finset.mul_sum]
          simp only [mul_assoc]
    rw [e1, e2]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [h1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]
  obtain ⟨b', hb'L, hb'⟩ := cmt_vec htr hcyc hLL hSL
  refine ⟨r * b', mul_mem hr hb'L, by rw [← mul_assoc, hrp.isIdempotentElem.eq], fun x hx => ?_⟩
  set ζ := (x * r) Ω with hζ
  have hqζ : q ζ = ζ := hqr x hx
  have hSζ : (x * (r * b')) Ω = S ζ := by
    have h1 := congrArg (fun g : E →L[ℂ] E => g Ω) (hSL (x * r) (mul_mem hx hr))
    have h2 : (x * r) (S Ω) = S ((x * r) Ω) := h1
    rw [hζ, ← h2, hb', ← mul_assoc]; rfl
  set H := G * (e * q) - S₀ with hH
  have hdiff : G ζ - S ζ = ∑ i ∈ Finset.range N, v i (H ((star (v i)) ζ)) := by
    have e1 : G ζ = ∑ i ∈ Finset.range N, v i (G ((star (v i)) ζ)) := by
      calc G ζ = (∑ i ∈ Finset.range N, v i * star (v i)) (G ζ) := by rw [hv3, one_apply_eq_self]
        _ = _ := by
          rw [ContinuousLinearMap.sum_apply]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 := congrArg (fun g : E →L[ℂ] E => g ζ) (hG _ (star_mem (hv1 i (Finset.mem_range.mp hi)).1))
          have h2 : G ((star (v i)) ζ) = (star (v i)) (G ζ) := h1
          rw [h2]; rfl
    rw [e1, hS, ContinuousLinearMap.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h3 : (star (v i)) (q ζ) = q ((star (v i)) ζ) :=
      congrArg (fun g : E →L[ℂ] E => g ζ) (hqL _ (star_mem (hDL _ (hv1 i hi').1)))
    have h4 : e ((star (v i)) ζ) = (star (v i)) ζ := congrArg (fun g : E →L[ℂ] E => g ζ) (hev i hi')
    have h5 : (G * (e * q)) ((star (v i)) ζ) = G ((star (v i)) ζ) := by
      change G (e (q ((star (v i)) ζ))) = _
      rw [← h3, hqζ, h4]
    rw [hH, ContinuousLinearMap.sub_apply, h5, map_sub]; rfl
  have hc : 0 ≤ (K0 + 1) * ε := mul_nonneg (by linarith [K0_nonneg]) hε
  rw [hSζ, hdiff]
  refine sqle (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) ?_
  rw [sum_orth_sq]
  · have h1 : ∑ i ∈ Finset.range N, ‖(star (v i)) ζ‖ ^ 2 = ‖ζ‖ ^ 2 := by
      have h2 : ⟪(∑ i ∈ Finset.range N, v i * star (v i)) ζ, ζ⟫_ℂ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [hv3, one_apply_eq_self, insq]
      rw [ContinuousLinearMap.sum_apply, sum_inner] at h2
      have h3 : ∀ i ∈ Finset.range N, ⟪(v i * star (v i)) ζ, ζ⟫_ℂ = ((‖(star (v i)) ζ‖ ^ 2 : ℝ) : ℂ) := by
        intro i _
        rw [← ip_sq, star_star]
      rw [Finset.sum_congr rfl h3] at h2
      exact_mod_cast h2
    calc ∑ i ∈ Finset.range N, ‖v i (H ((star (v i)) ζ))‖ ^ 2
        ≤ ∑ i ∈ Finset.range N, ((K0 + 1) * ε) ^ 2 * ‖(star (v i)) ζ‖ ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← mul_pow]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          refine (pm_norm hep (hv1 i (Finset.mem_range.mp hi)).2 _).trans ?_
          exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_right hS₀n (norm_nonneg _))
      _ = ((K0 + 1) * ε * ‖ζ‖) ^ 2 := by rw [← Finset.mul_sum, h1, mul_pow _ ‖ζ‖]
  · intro i hi j hj hij
    have h1 : (star (v i)) ((v j) (H ((star (v j)) ζ))) = 0 :=
      congrArg (fun g : E →L[ℂ] E => g (H ((star (v j)) ζ))) (hv2 i hi j hj hij)
    rw [adjL, h1, inner_zero_right]

end Kit
end
end OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2

open OMA.P_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2 in
open scoped InnerProductSpace in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
  refine ⟨K0 + 1, by linarith [K0_nonneg], ?_⟩
  intro E _ _ _ L D A F Ω N ε G e hΩ htr hcyc hL hF hFm hD hA hfree hN hε hG heD hep heτ hcor r hr hrp hrτ
  let Y : Bool → StarSubalgebra ℂ (E →L[ℂ] E) := fun c => bif c then D else A
  have hYL : ∀ c, ∀ x ∈ Y c, x ∈ L := by
    intro c x hx
    rw [← SetLike.mem_coe, ← hL]
    apply Set.subset_centralizer_centralizer
    cases c with
    | false => exact Or.inr hx
    | true => exact Or.inl hx
  have hLL : Set.centralizer (Set.centralizer (L : Set (E →L[ℂ] E))) = L := by
    rw [← hL, Set.centralizer_centralizer_centralizer]
  have hDD : Set.centralizer (Set.centralizer (D : Set (E →L[ℂ] E))) = D := by
    rw [← hD, Set.centralizer_centralizer_centralizer]
  refine columns hΩ htr hcyc hLL hDD (hYL true) (fun z hz hzD => ?_) (by omega) hε hG heD hep heτ hcor hr hrp hrτ
  exact center_triv (Y := Y) hΩ htr hcyc hL hYL (fun l hl hg => hfree l hl hg.1 fun a ha => ⟨fun h1 => by
    have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2, fun h1 => by
    have h2 := (hg.2 a ha).1; rw [h1] at h2; exact h2, (hg.2 a ha).2⟩) hF hFm hD hz hzD

