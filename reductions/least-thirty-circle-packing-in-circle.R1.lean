import OMAStatements.S_least_thirty_circle_packing_in_circle

-- Credit: @bigdegenenergy

namespace OMA.R_least_thirty_circle_packing_in_circle_R1

open S_least_thirty_circle_packing_in_circle (Fits IsLargestRoot)
open scoped BigOperators

/-- The inner boundary of a container of radius at most `31/5` cannot support
seventeen pairwise separated centers. This holds regardless of the interior centers. -/
def H1 : Prop :=
  ∀ (R : ℝ) (p : Fin 30 → EuclideanSpace ℝ (Fin 2)),
    R ≤ 31 / 5 →
    (∀ i j, i ≠ j → 2 ≤ ‖p i - p j‖) →
    ({i : Fin 30 | ‖p i‖ + 1 = R} : Set (Fin 30)).ncard ≤ 16

/-- Below the candidate radius, rule out configurations with at most sixteen contacts. -/
def H2 : Prop :=
  ∀ (x R : ℝ) (p : Fin 30 → EuclideanSpace ℝ (Fin 2)),
    IsLargestRoot x →
    (∀ i, ‖p i‖ + 1 ≤ R) →
    (∀ i j, i ≠ j → 2 ≤ ‖p i - p j‖) →
    ({i : Fin 30 | ‖p i‖ + 1 = R} : Set (Fin 30)).ncard ≤ 16 →
    1 + Real.sqrt x ≤ R

/-- The algebraic datum and certified upper bound, in the form of an attaining packing. -/
def H3 : Prop :=
  ∃ x : ℝ, IsLargestRoot x ∧ 27 < x ∧ x < 676 / 25 ∧ Fits (1 + Real.sqrt x)

lemma polar_chord (r a b : ℝ) (hr : 0 ≤ r) :
    ‖(r : ℂ) * Complex.exp ((a : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp ((b : ℂ) * Complex.I)‖ ≤ r * |a - b| := by
  have hexp :
      Complex.exp ((a : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) *
          Complex.exp ((b : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [hexp, ← mul_sub, ← sub_one_mul, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b))) hr

/-- Seventeen cyclic gaps add to one full turn. Separation forces every gap,
including the one across the branch cut, to exceed one seventeenth of a turn. -/
private lemma no_seventeen_on_circle (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 26 / 5)
    (z : Fin 17 → ℂ) (hz : ∀ i, ‖z i‖ = r)
    (hsep : ∀ i j, i ≠ j → 2 ≤ ‖z i - z j‖) : False := by
  let angle : Fin 17 → ℝ := fun i => (z i).arg
  let σ := Tuple.sort angle
  let a : Fin 17 → ℝ := angle ∘ σ
  have hm : Monotone a := Tuple.monotone_sort angle
  have hp (i : Fin 17) :
      (r : ℂ) * Complex.exp ((a i : ℂ) * Complex.I) = z (σ i) := by
    change (r : ℂ) * Complex.exp (((z (σ i)).arg : ℂ) * Complex.I) = z (σ i)
    rw [← hz (σ i)]
    exact Complex.norm_mul_exp_arg_mul_I _
  let w : ℝ := 2 * Real.pi / 17
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hrw : r * w < 2 := by
    calc
      r * w ≤ (26 / 5) * w := mul_le_mul_of_nonneg_right hr' hw
      _ < 2 := by dsimp [w]; linarith [Real.pi_lt_d2]
  have gap (i j : Fin 17) (hij : i ≠ j) (t : ℝ)
      (ht : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = z (σ i))
      (hle : a j ≤ t) : w < t - a j := by
    by_contra! h
    have hc := polar_chord r t (a j) hr
    rw [ht, hp j, abs_of_nonneg (sub_nonneg.mpr hle)] at hc
    have hd := hsep (σ i) (σ j) (fun he => hij (σ.injective he))
    exact (not_lt_of_ge (hd.trans (hc.trans (mul_le_mul_of_nonneg_left h hr)))) hrw
  let f (n : ℕ) : ℝ := if hn : n < 17 then a ⟨n, hn⟩ else 0
  have hsum : (16 : ℝ) * w ≤ a 16 - a 0 := by
    have hstep : ∀ n ∈ Finset.range 16, w ≤ f (n + 1) - f n := by
      intro n hn
      have hn' := Finset.mem_range.mp hn
      have ha : n + 1 < 17 := by omega
      have hb : n < 17 := by omega
      let i : Fin 17 := ⟨n + 1, ha⟩
      let j : Fin 17 := ⟨n, hb⟩
      have hji : j < i := by change n < n + 1; omega
      have hg := gap i j (ne_of_gt hji) (a i) (hp i) (hm hji.le)
      simpa only [f, dif_pos ha, dif_pos hb, i, j] using hg.le
    have hs := Finset.sum_le_sum hstep
    rw [Finset.sum_range_sub] at hs
    simpa [f, nsmul_eq_mul] using hs
  have hwrap : w < a 0 + 2 * Real.pi - a 16 := by
    apply gap 0 16 (by decide)
    · have hperiod : Complex.exp (((a 0 + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((a 0 : ℂ) * Complex.I) := by
        push_cast
        exact Complex.exp_mul_I_periodic (a 0 : ℂ)
      rw [hperiod]
      exact hp 0
    · have ha0 : -Real.pi < a 0 := Complex.neg_pi_lt_arg _
      have ha16 : a 16 ≤ Real.pi := Complex.arg_le_pi _
      linarith
  dsimp [w] at hsum hwrap
  linarith

/-- The closed part of the reduction. -/
theorem boundary_case : H1 := by
  classical
  intro R p hR hsep
  by_contra! hlarge
  let s : Set (Fin 30) := {i | ‖p i‖ + 1 = R}
  have hs : Fintype.card (Fin 17) ≤ s.toFinset.card := by
    rw [Fintype.card_fin, ← Set.ncard_eq_toFinset_card' s]
    change 16 < s.ncard at hlarge
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hs
  have hb (i : Fin 17) : ‖p (e i)‖ + 1 = R := by
    have hi := he (Set.mem_range_self i)
    exact (Set.mem_toFinset (s := s)).mp hi
  let iso := (Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)).symm
  let z : Fin 17 → ℂ := fun i => iso (p (e i))
  have hr : 0 ≤ R - 1 := by linarith [hb 0, norm_nonneg (p (e 0))]
  refine no_seventeen_on_circle (R - 1) hr (by linarith) z ?_ ?_
  · intro i
    change ‖iso (p (e i))‖ = R - 1
    rw [iso.norm_map]
    linarith [hb i]
  · intro i j hij
    change 2 ≤ ‖iso (p (e i)) - iso (p (e j))‖
    rw [← map_sub, iso.norm_map]
    exact hsep (e i) (e j) (fun h => hij (e.injective h))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_least_thirty_circle_packing_in_circle.main := by
  intro h1 h2 h3
  obtain ⟨x, hx, _, hupper, hfit⟩ := h3
  have hsqrt : Real.sqrt x ≤ 26 / 5 := by
    apply (Real.sqrt_le_iff).2
    constructor <;> linarith
  refine ⟨x, hx, hfit, ?_⟩
  intro R hR
  by_contra! hsmall
  have hcap : R ≤ 31 / 5 := by linarith
  change Fits R at hR
  obtain ⟨p, hinside, hsep⟩ := hR
  exact (not_le_of_gt hsmall) (h2 x R p hx hinside hsep (h1 R p hcap hsep))

end OMA.R_least_thirty_circle_packing_in_circle_R1
