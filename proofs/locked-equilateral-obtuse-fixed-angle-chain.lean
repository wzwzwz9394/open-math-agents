import OMAStatements.S_locked_equilateral_obtuse_fixed_angle_chain
import Mathlib

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- Developed with OpenAI Codex.
-- Source: https://lefttosolve.com/p/locked-equilateral-obtuse-fixed-angle-chain

/-!
# A locked chain of ten equal bonds

The question is from Lummerzheim (2022), formalized by nlhoahiep.
At the root p of p³ = p + 1 in (1.324, 1.325) use the forward dot product
(p - 1)/2 - t² for every sufficiently small t > 0. The joint angle is
the arccosine of its negative. Compare an alternating planar chain with
a perturbation of a regularly turning planar chain.

The proof follows eight signed crossings and one auxiliary crossing
in coordinates determined by the first two bonds. The free vertical
coordinates divided by t form a vector z. A weighted relation between
the linear parts of the eight tests forces any limiting boundary point
onto one line. An exact continuous remainder then rules out escape.
The last theorem combines this separation with the unit-length,
angle and disjointness requirements of the original configuration space.
-/

/-! The critical first variation of the ten-edge chain at the plastic constant.
The eight tests in order are 04, 05, 19, 27, 37, 38, 48, 59. The last sign
is reversed relative to the others. Pair 15 fixes the sign of the null vector. -/

namespace LockAlg

noncomputable section

/-- First variation of the eight projected crossings in their original orientations. -/
def A (p : ℝ) (z : Fin 8 → ℝ) : Fin 8 → ℝ :=
  let a := -3 * p ^ 2 + 2 * p + 2
  let b := -p ^ 2 + p
  let c := 4 * p ^ 2 - p - 5
  let d := 2 * p ^ 2 - p - 2
  let e := 14 * p ^ 2 - 14 * p - 7
  let f := 4 * p ^ 2 - 6 * p
  ![a * (z 0 + z 1) + b * z 2,
    c * (z 0 + z 1 + z 2) + d * z 3,
    e * (z 0 + z 1 + z 2 + z 3 + z 4 + z 5 + z 6) + f * z 7,
    d * (z 0 + z 5) + c * (z 1 + z 2 + z 3 + z 4),
    b * (z 1 + z 5) + a * (z 2 + z 3 + z 4),
    d * (z 1 + z 6) + c * (z 2 + z 3 + z 4 + z 5),
    b * (z 2 + z 6) + a * (z 3 + z 4 + z 5),
    b * (z 3 + z 7) + a * (z 4 + z 5 + z 6)]

/-- First variation at the auxiliary crossing of edges one and five. -/
def d15 (p : ℝ) (z : Fin 8 → ℝ) : ℝ :=
  (-3 * p ^ 2 + 2 * p + 2) * (z 0 + z 1 + z 2) + (-p ^ 2 + p) * z 3

/-- The height direction in the kernel, with first entry one. -/
def v (p : ℝ) : Fin 8 → ℝ :=
  ![1, p ^ 2 - 2, -p ^ 2 - p + 2, -p ^ 2 + 3 * p - 1, 4 * p ^ 2 - 4 * p - 2,
    -6 * p ^ 2 + 3 * p + 7, 5 * p ^ 2 + p - 11, p ^ 2 - 9 * p + 10]

/-- Coefficients of the linear dependence. -/
def u (p : ℝ) : Fin 8 → ℝ :=
  ![1, p + 1, (5 * p ^ 2 + 4 * p + 1) / 14, (-p ^ 2 + p + 1) / 2,
    (-p ^ 2 + p + 2) / 2, (p ^ 2 + p - 1) / 2, p, -p - 1]

/-- Correction to the direction of the initial configuration. -/
def w : Fin 8 → ℝ := ![0, 18, -26, 33, -27, 14, -4, -7]

variable {p : ℝ}

/-- The first-order direction kills all eight primary crossings. -/
theorem A_v (hp : p ^ 3 = p + 1) : A p (v p) = 0 := by
  funext i
  fin_cases i <;> simp [A] <;>
    simp only [show v p 0 = 1 from rfl, show v p 1 = p ^ 2 - 2 from rfl,
      show v p 2 = -p ^ 2 - p + 2 from rfl, show v p 3 = -p ^ 2 + 3 * p - 1 from rfl,
      show v p 4 = 4 * p ^ 2 - 4 * p - 2 from rfl,
      show v p 5 = -6 * p ^ 2 + 3 * p + 7 from rfl,
      show v p 6 = 5 * p ^ 2 + p - 11 from rfl,
      show v p 7 = p ^ 2 - 9 * p + 10 from rfl]
  · linear_combination -2 * (p - 1) * hp
  · linear_combination (3 - 2 * p) * hp
  · linear_combination 2 * (16 * p - 21) * hp
  · linear_combination hp
  · linear_combination (2 - p) * hp
  · linear_combination -4 * (p - 1) * hp
  · linear_combination (5 * p - 8) * hp
  · linear_combination -3 * (3 * p - 4) * hp

/-- The extra crossing singles out a direction along that line. -/
theorem d15_v (hp : p ^ 3 = p + 1) : d15 p (v p) = 1 - p := by
  simp only [d15, show v p 0 = 1 from rfl, show v p 1 = p ^ 2 - 2 from rfl,
    show v p 2 = -p ^ 2 - p + 2 from rfl, show v p 3 = -p ^ 2 + 3 * p - 1 from rfl]
  linear_combination (p - 1) * hp

/-- The weighted sum of the eight first variations vanishes identically. -/
theorem stress (hp : p ^ 3 = p + 1) (z : Fin 8 → ℝ) :
    ∑ i, u p i * A p z i = 0 := by
  norm_num [Fin.sum_univ_succ, u, A]
  linear_combination
    ((8 * p + 9) / 2 * z 0 + (9 * p + 10) / 2 * z 1 + (13 * p + 7) / 2 * z 2 +
     (13 * p + 1) / 2 * (z 3 + z 4) + (13 * p + 2) / 2 * z 5 +
     3 * (4 * p + 1) / 2 * z 6 + 10 * p / 7 * z 7) * hp

/-- Uniform bound on the critical direction in the sup norm. -/
theorem v_bound (hl : 1.324 < p) (hu : p < 1.325) : ‖v p‖ ≤ 2 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
  intro i
  have l : (1.324 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le _
  have h : p ^ 2 ≤ (1.325 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu.le _
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> norm_num [v] <;> constructor <;> linarith

/-- Exactly the last entry of the stress vector is negative. -/
theorem u_sign (hl : 1.324 < p) (hu : p < 1.325) (i : Fin 8) :
    if i = 7 then u p i < 0 else 0 < u p i := by
  have l : (1.324 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le _
  have h : p ^ 2 ≤ (1.325 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu.le _
  split
  · rename_i he
    rw [he]
    change -p - 1 < 0
    linarith
  · rename_i he
    fin_cases i <;> norm_num [u] <;> first | exact (he rfl).elim | linarith

/-- Eliminate seven coordinates after subtracting a kernel vector to zero out the first. -/
private lemma eliminate (hp : p ^ 3 = p + 1) (hl : 1.324 < p)
    (y : Fin 8 → ℝ) (h0 : y 0 = 0) :
    let H := p ^ 2 - p + 1
    let B := p ^ 2 + 2
    H * (y 0 + y 1) + y 2 = 0 →
    B * (y 0 + y 1 + y 2) + y 3 = 0 →
    (y 0 + y 5) + B * (y 1 + y 2 + y 3 + y 4) = 0 →
    (y 1 + y 5) + H * (y 2 + y 3 + y 4) = 0 →
    (y 1 + y 6) + B * (y 2 + y 3 + y 4 + y 5) = 0 →
    (y 2 + y 6) + H * (y 3 + y 4 + y 5) = 0 →
    (y 3 + y 7) + H * (y 4 + y 5 + y 6) = 0 →
    y = 0 := by
  intro H B f0 f1 f3 f4 f5 f6 f7
  have aux : (1 - p ^ 2) * y 1 = 0 := by
    rw [h0] at f0 f3
    unfold H B at *
    linear_combination
      f5 - f6 + (p ^ 2 + 1) * (f3 - f4) - (p + 1) * f3 -
        (p ^ 2 - p) * f0 - y 1 * hp
  have h1 : y 1 = 0 := (mul_eq_zero.mp aux).resolve_left (by nlinarith)
  simp only [h0, h1, add_zero, mul_zero, zero_add] at f0
  simp only [h0, h1, f0, add_zero, mul_zero, zero_add] at f1
  simp only [h0, h1, f0, f1, zero_add] at f3 f4
  have h4 : y 4 = 0 := by
    have h : (B - H) * y 4 = 0 := by linear_combination f3 - f4
    exact (mul_eq_zero.mp h).resolve_left (by unfold B H; linarith)
  simp only [h4, mul_zero, add_zero] at f4
  simp only [f0, f1, h4, f4, zero_add, mul_zero, add_zero] at f6
  simp only [f1, h4, f4, f6, zero_add, mul_zero, add_zero] at f7
  funext i
  fin_cases i <;> assumption

private lemma unique_zero (hp : p ^ 3 = p + 1) (hl : 1.324 < p)
    (y : Fin 8 → ℝ) (h0 : y 0 = 0) (hy : A p y = 0) : y = 0 := by
  let a := -3 * p ^ 2 + 2 * p + 2
  let b := -p ^ 2 + p
  let c := 4 * p ^ 2 - p - 5
  let d := 2 * p ^ 2 - p - 2
  have ha : a = b * (p ^ 2 - p + 1) := by
    unfold a b
    linear_combination (p - 2) * hp
  have hc : c = d * (p ^ 2 + 2) := by
    unfold c d
    linear_combination (1 - 2 * p) * hp
  have hb : b ≠ 0 := by
    unfold b
    nlinarith [sq_nonneg (p - 1.324)]
  have hd : d ≠ 0 := by
    unfold d
    nlinarith [sq_nonneg (p - 1.324)]
  have f0 : a * (y 0 + y 1) + b * y 2 = 0 := congrFun hy 0
  have f1 : c * (y 0 + y 1 + y 2) + d * y 3 = 0 := congrFun hy 1
  have f3 : d * (y 0 + y 5) + c * (y 1 + y 2 + y 3 + y 4) = 0 := congrFun hy 3
  have f4 : b * (y 1 + y 5) + a * (y 2 + y 3 + y 4) = 0 := congrFun hy 4
  have f5 : d * (y 1 + y 6) + c * (y 2 + y 3 + y 4 + y 5) = 0 := congrFun hy 5
  have f6 : b * (y 2 + y 6) + a * (y 3 + y 4 + y 5) = 0 := congrFun hy 6
  have f7 : b * (y 3 + y 7) + a * (y 4 + y 5 + y 6) = 0 := congrFun hy 7
  rw [ha, mul_assoc, ← mul_add, mul_eq_zero, or_iff_right hb] at f0 f4 f6 f7
  rw [hc, mul_assoc, ← mul_add, mul_eq_zero, or_iff_right hd] at f1 f3 f5
  exact eliminate hp hl y h0 f0 f1 f3 f4 f5 f6 f7

/-- Linearity in the heights, used also for the starting curve. -/
theorem A_comb (p a b : ℝ) (x y : Fin 8 → ℝ) :
    A p (a • x + b • y) = a • A p x + b • A p y := by
  funext i
  fin_cases i <;> simp [A] <;> ring

/-- All first-order solutions lie along the displayed direction. -/
theorem kernel (hp : p ^ 3 = p + 1) (hl : 1.324 < p)
    (z : Fin 8 → ℝ) (hz : A p z = 0) : ∃ t : ℝ, z = t • v p := by
  refine ⟨z 0, sub_eq_zero.mp ?_⟩
  apply unique_zero hp hl
  · change z 0 - z 0 * 1 = 0
    ring
  · simpa [hz, A_v hp, sub_eq_add_neg] using A_comb p 1 (-(z 0)) z (v p)

/-- The auxiliary crossing after scaling. -/
theorem d15_smul (p : ℝ) (z : Fin 8 → ℝ) (a : ℝ) :
    d15 p (a • z) = a * d15 p z := by
  simp only [d15, Pi.smul_apply, smul_eq_mul]
  ring

/-- No coefficient of the dependence vanishes. -/
theorem u_ne (hl : 1.324 < p) (hu : p < 1.325) (i : Fin 8) : u p i ≠ 0 := by
  have h := u_sign hl hu i
  split at h
  · exact h.ne
  · exact h.ne'

/-- Continuity of the eight first-order tests. -/
theorem continuous_A (p : ℝ) (i : Fin 8) : Continuous (fun z => A p z i) := by
  fin_cases i <;> simp only [A] <;> fun_prop

/-- Cubic coefficient of the normalized determinant evaluated on the null direction. -/
def C (p : ℝ) : Fin 8 → ℝ :=
  ![(31 - 20 * p + p ^ 2) / 23, (-17 + 54 * p - 28 * p ^ 2) / 23,
    (1830 + 94 * p - 1111 * p ^ 2) / 23, (144 + 123 * p - 166 * p ^ 2) / 23,
    (53 - 98 * p + 44 * p ^ 2) / 23, 4 + 7 * p - 8 * p ^ 2,
    (-7 - 40 * p + 48 * p ^ 2) / 23, (-450 - 94 * p + 329 * p ^ 2) / 23]

/-- Derivative of the leading matrix with respect to the turn cosine, applied to v. -/
def D (p : ℝ) : Fin 8 → ℝ :=
  ![4 * p ^ 2 - 6, -8 * p ^ 2 + 4 * p + 10,
    46 * p ^ 2 - 74 * p + 18, 8 * p ^ 2 - 14 * p + 6,
    12 * p ^ 2 - 10 * p - 8, -26 * p ^ 2 + 26 * p + 10,
    -16 * p ^ 2 + 6 * p + 22, 12 * p ^ 2 + 6 * p - 30]

/-- Weighted cubic coefficient along the null direction. -/
theorem stress_C (hp : p ^ 3 = p + 1) :
    ∑ i, u p i * C p i = (263 * p ^ 2 + 76 * p - 58) / 322 := by
  norm_num [Fin.sum_univ_succ, u, C]
  linear_combination (-(5989 * p + 9490) / 322) * hp

/-- Weighted effect of the change of angle along the null direction. -/
theorem stress_D (hp : p ^ 3 = p + 1) :
    ∑ i, u p i * D p i = 6 * p ^ 2 - 2 := by
  norm_num [Fin.sum_univ_succ, u, D]
  linear_combination (-(46 * p + 191) / 7) * hp

/-- Combining the two weighted coefficients gives the obstruction polynomial. -/
theorem weighted (hp : p ^ 3 = p + 1) (t : ℝ) :
    ∑ i, u p i * (t ^ 3 * C p i - t * D p i) =
      t ^ 3 * ((263 * p ^ 2 + 76 * p - 58) / 322) - t * (6 * p ^ 2 - 2) := by
  rw [← stress_C hp, ← stress_D hp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The chosen starting correction opens all eight crossing signs. -/
theorem correction (hl : 1.324 < p) (hu : p < 1.325) (i : Fin 8) :
    u p i * (A p w i / 10 + ((1 / 10 : ℝ) ^ 3 * C p i - (1 / 10) * D p i)) < 0 := by
  have l : (1.324 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le _
  have h : p ^ 2 ≤ (1.325 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu.le _
  have hs := u_sign hl hu i
  have hc : if i = 7 then
      0 < A p w i / 10 + ((1 / 10 : ℝ) ^ 3 * C p i - (1 / 10) * D p i)
      else A p w i / 10 + ((1 / 10 : ℝ) ^ 3 * C p i - (1 / 10) * D p i) < 0 := by
    split
    · rename_i he
      subst i
      change 0 < ((-p ^ 2 + p) * (33 + -7) + (-3 * p ^ 2 + 2 * p + 2) * (-27 + 14 + -4)) /
        10 + ((1 / 10 : ℝ) ^ 3 * ((-450 - 94 * p + 329 * p ^ 2) / 23) -
          (1 / 10) * (12 * p ^ 2 + 6 * p - 30))
      linarith
    · rename_i he
      fin_cases i <;> first
        | exact (he rfl).elim
        | norm_num [A, C, D]
          simp only [show w 0 = 0 from rfl, show w 1 = 18 from rfl, show w 2 = -26 from rfl,
            show w 3 = 33 from rfl, show w 4 = -27 from rfl, show w 5 = 14 from rfl,
            show w 6 = -4 from rfl, show w 7 = -7 from rfl]
          linarith
  split at hs <;> rename_i he
  · rw [if_pos he] at hc
    exact mul_neg_of_neg_of_pos hs hc
  · rw [if_neg he] at hc
    exact mul_neg_of_pos_of_neg hs hc

end

end LockAlg

/-! A continuous family of crossing tests with a singular leading term.
The weighted sum of the next terms excludes escape through a compact sphere. -/

open Set Filter Topology Metric
namespace LockBarrier

/-- Positivity along any path follows if weak positivity implies strict positivity. -/
theorem no_path {X ι : Type*} [TopologicalSpace X] [Finite ι] {s : Set X}
    {x y : X} (f : ι → X → ℝ) (hc : ∀ i, Continuous (f i))
    (hx : ∀ i, 0 < f i x) (hy : ¬ ∀ i, 0 < f i y)
    (hf : ∀ a ∈ s, (∀ i, 0 ≤ f i a) → ∀ i, 0 < f i a) :
    ¬ JoinedIn s x y := by
  rintro ⟨γ, hγ⟩
  let U : Set unitInterval := {t | ∀ i, 0 < f i (γ t)}
  have hU : IsClopen U := by
    constructor
    · rw [isClosed_iff_frequently]
      intro t ht
      apply hf _ (hγ t)
      intro i
      by_contra! h
      have hn := ((hc i).comp γ.continuous).continuousAt.eventually_lt continuousAt_const h
      obtain ⟨u, hu, hn'⟩ := (ht.and_eventually hn).exists
      exact not_lt_of_ge (hu i).le hn'
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      change ∀ᶠ u in 𝓝 t, ∀ i, 0 < f i (γ u)
      exact eventually_all.mpr fun i =>
        continuousAt_const.eventually_lt ((hc i).comp γ.continuous).continuousAt (ht i)
  have hu : U = univ := hU.eq_univ ⟨0, by simpa [U] using hx⟩
  have he : (1 : unitInterval) ∈ U := by rw [hu]; exact mem_univ _
  exact hy (by simpa [U] using he)

/-- A weighted residual is nonpositive if every signed measurement is nonpositive. -/
theorem balance {ι : Type*} [Fintype ι] {w a b : ι → ℝ} {t : ℝ} (ht : t ≠ 0)
    (h : ∑ i, w i * a i = 0) (hs : ∀ i, w i * (a i + t ^ 2 * b i) ≤ 0) :
    ∑ i, w i * b i ≤ 0 := by
  have hh : ∑ i, w i * a i + t ^ 2 * ∑ i, w i * b i ≤ 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro i _
    simpa only [mul_add, mul_comm, mul_left_comm, mul_assoc] using hs i
  rw [h, zero_add] at hh
  exact nonpos_of_mul_nonpos_right hh (sq_pos_of_ne_zero ht)

/-- Uniform exclusion from a compact set. The extra constraint fixes the
direction along the line of first-order solutions. -/
theorem exclude_boundary {ι Z : Type*} [Fintype ι] [TopologicalSpace Z]
    {K : Set Z} (hK : IsCompact K) (w : ι → ℝ) (a : Z → ι → ℝ)
    (b : ℝ → Z → ι → ℝ) (g : ℝ → Z → ℝ)
    (ha : ∀ z, ∑ i, w i * a z i = 0)
    (ca : ∀ i, Continuous (fun z => a z i))
    (cb : ∀ z ∈ K, ∀ i, ContinuousAt (fun x : ℝ × Z => b x.1 x.2 i) (0, z))
    (cg : ∀ z ∈ K, ContinuousAt (fun x : ℝ × Z => g x.1 x.2) (0, z))
    (hs : ∀ z ∈ K, g 0 z ≤ 0 → (∀ i, w i * a z i ≤ 0) → 0 < ∑ i, w i * b 0 z i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K, t ≠ 0 → g t z ≤ 0 →
      ¬ ∀ i, w i * (a z i + t ^ 2 * b t z i) ≤ 0 := by
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  by_cases hg : g 0 z ≤ 0
  · by_cases hw : ∀ i, w i * a z i ≤ 0
    · have cont : ContinuousAt (fun x : ℝ × Z => ∑ i, w i * b x.1 x.2 i) (0, z) :=
        by
          apply tendsto_finsetSum
          exact fun i _ => (continuousAt_const.mul (cb z hz i)).tendsto
      filter_upwards [continuousAt_const.eventually_lt cont (hs z hz hg hw)] with x h
      exact fun ht _ h' => h.not_ge (balance ht (ha x.2) h')
    · push Not at hw
      obtain ⟨i, hi⟩ := hw
      have cont : ContinuousAt
          (fun x : ℝ × Z => w i * (a x.2 i + x.1 ^ 2 * b x.1 x.2 i)) (0, z) :=
        continuousAt_const.mul (((ca i).comp continuous_snd).continuousAt.add
          ((continuous_fst.continuousAt.pow 2).mul (cb z hz i)))
      have hi' : 0 < w i * (a z i + (0 : ℝ) ^ 2 * b 0 z i) := by simpa using hi
      filter_upwards [continuousAt_const.eventually_lt cont hi'] with x h
      exact fun _ _ h' => h.not_ge (h' i)
  · filter_upwards [continuousAt_const.eventually_lt (cg z hz) (lt_of_not_ge hg)] with x h
    exact fun _ h' => False.elim (h.not_ge h')

end LockBarrier

/-! Compact obstruction when the first-order crossing matrix loses one rank. -/

open Set Filter Topology Metric
namespace LockBarrier

/-- Every weakly signed leading crossing vanishes by the left-kernel relation. -/
theorem leading_zero {ι : Type*} [Fintype ι] {u a : ι → ℝ}
    (hu : ∀ i, u i ≠ 0) (h : ∑ i, u i * a i = 0)
    (hs : ∀ i, u i * a i ≤ 0) : a = 0 := by
  have hh := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hs i)).mp h
  funext i
  exact (mul_eq_zero.mp (hh i (Finset.mem_univ i))).resolve_left (hu i)

/-- On the selected side of the kernel, reaching radius ten forces the
positive cubic term to dominate the linear perturbation. -/
theorem positive_residual {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {z v : Z} {t g c d : ℝ} (hz : ‖z‖ = 10) (hv : ‖v‖ ≤ 2)
    (hk : z = t • v) (hg : g < 0) (hs : t * g ≤ 0) (hc : 1 < c) (hd : d < 9) :
    0 < t ^ 3 * c - t * d := by
  have ht : 0 ≤ t := by
    by_contra! h
    exact (mul_pos_of_neg_of_neg h hg).not_ge hs
  rw [hk, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hz
  have h5 : 5 ≤ t := by linarith [mul_le_mul_of_nonneg_left hv ht]
  have hsq : 25 ≤ t ^ 2 := by nlinarith
  have hp : 0 < t ^ 2 * c - d := by nlinarith
  rw [show t ^ 3 * c - t * d = t * (t ^ 2 * c - d) by ring]
  exact mul_pos (by linarith) hp

/-- A simple kernel, an extra sign and one scalar identity for the
next coefficient on that kernel suffice on the sphere. -/
theorem sphere_test {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι]
    {u : ι → ℝ} {a b : Z → ι → ℝ} {g : Z → ℝ} {v : Z} {c d : ℝ}
    (hu : ∀ i, u i ≠ 0) (ha : ∀ z, ∑ i, u i * a z i = 0)
    (hk : ∀ z, a z = 0 → ∃ t : ℝ, z = t • v) (hv : ‖v‖ ≤ 2)
    (hg : g v < 0) (hm : ∀ t : ℝ, g (t • v) = t * g v)
    (hc : 1 < c) (hd : d < 9)
    (hjet : ∀ t : ℝ, ∑ i, u i * b (t • v) i = t ^ 3 * c - t * d)
    (z : Z) (hz : z ∈ sphere (0 : Z) 10) (hs : g z ≤ 0)
    (hw : ∀ i, u i * a z i ≤ 0) : 0 < ∑ i, u i * b z i := by
  obtain ⟨t, ht⟩ := hk z (leading_zero hu (ha z) hw)
  rw [ht, hm] at hs
  rw [ht, hjet]
  exact positive_residual (by simpa [mem_sphere] using hz) hv ht hg hs hc hd

/-- Strict inequalities for a second-order adjustment of the starting vector. -/
theorem inside {Z ι : Type*} [TopologicalSpace Z] [Finite ι]
    {u r : ι → ℝ} {a : Z → ι → ℝ} {b : ℝ → Z → ι → ℝ} {z : ℝ → Z}
    (hz : ContinuousAt z 0)
    (hb : ∀ i, ContinuousAt (fun x : ℝ × Z => b x.1 x.2 i) (0, z 0))
    (ha : ∀ t i, a (z t) i = t ^ 2 * r i)
    (h : ∀ i, u i * (r i + b 0 (z 0) i) < 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 → ∀ i, u i * (a (z t) i + t ^ 2 * b t (z t) i) < 0 := by
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, u i * (r i + b t (z t) i) < 0 := by
    apply eventually_all.mpr
    intro i
    have hcomp : ContinuousAt (fun t => b t (z t) i) 0 :=
      (hb i).tendsto.comp (continuousAt_id.prodMk_nhds hz)
    have hcont : ContinuousAt (fun t => u i * (r i + b t (z t) i)) 0 :=
      continuousAt_const.mul (continuousAt_const.add hcomp)
    exact hcont.eventually_lt continuousAt_const (h i)
  filter_upwards [hnear] with t h' ht i
  rw [ha, ← mul_add, mul_left_comm]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) (h' i)

end LockBarrier

/-! Specialization of the sphere argument to the eight crossings of the ten-edge chain. -/
namespace LockConcrete
open Set Filter Topology Metric LockAlg LockBarrier

/-- The root is bracketed strictly inside the interval for the sign checks. -/
theorem plastic : ∃ p : ℝ, 1.324 < p ∧ p < 1.325 ∧ p ^ 3 = p + 1 := by
  let f : ℝ → ℝ := fun x => x ^ 3 - x - 1
  have hl : f 1.324 < 0 := by norm_num [f]
  have hu : 0 < f 1.325 := by norm_num [f]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨p, ⟨h₁, h₂⟩, he⟩ := intermediate_value_Icc (show (1.324 : ℝ) ≤ 1.325 by norm_num)
    hc.continuousOn (show (0 : ℝ) ∈ Icc (f 1.324) (f 1.325) from ⟨hl.le, hu.le⟩)
  refine ⟨p, h₁.lt_of_ne ?_, h₂.lt_of_ne ?_, ?_⟩
  · intro h; exact hl.ne (h.symm ▸ he)
  · intro h; exact hu.ne' (h ▸ he)
  · dsimp [f] at he
    linarith

/-- A weighted identity on a single line and the leading term of the extra crossing
suffice to exclude every point of the sphere, uniformly at small nonzero scale. -/
theorem exclude_sphere {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (b : ℝ → (Fin 8 → ℝ) → Fin 8 → ℝ) (g : ℝ → (Fin 8 → ℝ) → ℝ)
    (cb : ∀ z ∈ sphere 0 10, ∀ i,
      ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => b x.1 x.2 i) (0, z))
    (cg : ∀ z ∈ sphere 0 10, ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => g x.1 x.2) (0, z))
    (hg : g 0 = d15 p)
    (hj : ∀ t : ℝ, ∑ i, u p i * b 0 (t • v p) i =
      t ^ 3 * ((263 * p ^ 2 + 76 * p - 58) / 322) - t * (6 * p ^ 2 - 2)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ sphere 0 10, t ≠ 0 → g t z ≤ 0 →
      ¬ ∀ i, u p i * (A p z i + t ^ 2 * b t z i) ≤ 0 := by
  have h₁ : 1 < (263 * p ^ 2 + 76 * p - 58) / 322 := by nlinarith
  have h₂ : 6 * p ^ 2 - 2 < 9 := by nlinarith
  have h₃ : d15 p (v p) < 0 := by rw [d15_v hp]; linarith
  apply exclude_boundary (isCompact_sphere _ _) (u p) (A p) b g
    (stress hp) (continuous_A p) cb cg
  rw [hg]
  exact sphere_test (u_ne hl hu) (stress hp) (kernel hp hl) (v_bound hl hu)
    h₃ (d15_smul p (v p)) h₁ h₂ hj

end LockConcrete

/-! One-parameter starting point and exclusion through every boundary face. -/
open Set Filter Topology Metric LockAlg LockBarrier
namespace LockConcrete

/-- Rescaled heights of the eight free bonds at the selected start. -/
noncomputable def start (p t : ℝ) := (1/10 : ℝ) • v p + (t ^ 2 / 10) • w

theorem start_test {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (b : ℝ → (Fin 8 → ℝ) → Fin 8 → ℝ)
    (cb : ∀ i, ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => b x.1 x.2 i) (0, start p 0))
    (hj : ∀ t : ℝ, ∀ i, b 0 (t • v p) i = t ^ 3 * C p i - t * D p i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≠ 0 →
      ∀ i, u p i * (A p (start p t) i + t ^ 2 * b t (start p t) i) < 0 := by
  have hz : ContinuousAt (start p) 0 := by unfold start; fun_prop
  apply inside (r := fun i => A p w i / 10) hz cb
  · intro t i
    rw [start, A_comb, A_v hp, smul_zero, zero_add, Pi.smul_apply, smul_eq_mul]
    ring
  · intro i
    rw [show start p 0 = (1/10 : ℝ) • v p by simp [start], hj]
    exact correction hl hu i

/-- For the same perturbation, no point of the boundary satisfies the nine
weak inequalities once the expansion of the determinants has been identified. -/
theorem end_test {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (b : ℝ → (Fin 8 → ℝ) → Fin 8 → ℝ) (g : ℝ → (Fin 8 → ℝ) → ℝ)
    (cb : ∀ z ∈ sphere 0 10, ∀ i,
      ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => b x.1 x.2 i) (0, z))
    (cg : ∀ z ∈ sphere 0 10, ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => g x.1 x.2) (0, z))
    (hg : g 0 = d15 p)
    (hj : ∀ t : ℝ, ∀ i, b 0 (t • v p) i = t ^ 3 * C p i - t * D p i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ sphere 0 10, t ≠ 0 → g t z ≤ 0 →
      ¬ ∀ i, u p i * (A p z i + t ^ 2 * b t z i) ≤ 0 := by
  apply exclude_sphere hp hl hu b g cb cg hg
  intro t
  simp only [hj]
  exact weighted hp t

end LockConcrete

/-! Projected intersections of directed links in three dimensions.
At an interior crossing the scalar triple product tests whether the links meet. -/

open Set Filter Topology OMA.S_locked_equilateral_obtuse_fixed_angle_chain
namespace LockCross

/-- Signed area in the first two coordinates. -/
noncomputable def area (u v : E3) : ℝ := u 0 * v 1 - u 1 * v 0

/-- The scalar triple product expanded along the heights. -/
noncomputable def triple (u v d : E3) : ℝ :=
  u 2 * area v d + v 2 * area d u + d 2 * area u v

/-- The two projected lines meet at parameters s and t, with d the displacement
from the start of the first link to the start of the second. -/
def Projected (d u v : E3) (s t : ℝ) : Prop :=
  d 0 = s * u 0 - t * v 0 ∧ d 1 = s * u 1 - t * v 1

/-- Solve the two projected coordinate equations by determinants. -/
theorem cramer {d u v : E3} {s t : ℝ} (h : area u v ≠ 0) :
    Projected d u v s t ↔ s = area d v / area u v ∧ t = area d u / area u v := by
  rw [eq_div_iff h, eq_div_iff h]
  unfold Projected area
  constructor
  · rintro ⟨h₀, h₁⟩
    rw [h₀, h₁]
    constructor <;> ring
  · rintro ⟨hs, ht⟩
    constructor
    · apply mul_right_cancel₀ h
      unfold area
      linear_combination v 0 * ht - u 0 * hs
    · apply mul_right_cancel₀ h
      unfold area
      linear_combination v 1 * ht - u 1 * hs

/-- At any transverse projected intersection, the missing coordinate equation
is exactly the vanishing of the scalar triple product. -/
theorem eq_iff_triple {x y u v : E3} {s t : ℝ} (h : area u v ≠ 0)
    (hp : Projected (y - x) u v s t) :
    x + s • u = y + t • v ↔ triple u v (y - x) = 0 := by
  obtain ⟨h₀, h₁⟩ := hp
  have ht : triple u v (y - x) =
      ((y - x) 2 - (s * u 2 - t * v 2)) * area u v := by
    unfold triple area
    rw [h₀, h₁]
    ring
  rw [ht, mul_eq_zero, or_iff_left h, sub_eq_zero]
  have he : x + s • u = y + t • v ↔ y - x = s • u - t • v := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (s • u), eq_comm]
  rw [he]
  constructor
  · intro h'
    rw [h']
    simp
  · intro h₂
    apply PiLp.ext
    intro i
    rw [PiLp.sub_apply _ (s • u), PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul]
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

/-- A single test for all transverse pairs. If either projected line
parameter is outside the closed interval, disjointness is automatic. -/
theorem disjoint_iff_cramer {x y u v : E3} (h : area u v ≠ 0) :
    Disjoint (segment ℝ x (x + u)) (segment ℝ y (y + v)) ↔
      (area (y - x) v / area u v ∈ Icc (0 : ℝ) 1 →
        area (y - x) u / area u v ∈ Icc (0 : ℝ) 1 → triple u v (y - x) ≠ 0) := by
  simp only [segment_eq_image', add_sub_cancel_left]
  constructor
  · intro hd hs ht he
    have hp := (cramer (d := y - x) h).mpr ⟨rfl, rfl⟩
    exact Set.disjoint_left.mp hd ⟨_, hs, (eq_iff_triple h hp).mpr he⟩ ⟨_, ht, rfl⟩
  · intro he
    apply Set.disjoint_image_image
    intro a ha b hb hab
    have hp' : Projected (y - x) u v a b := by
      have h' : y - x = a • u - b • v := by
        rw [sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm] using hab.symm
      rw [h']
      simp [Projected]
    obtain ⟨rfl, rfl⟩ := (cramer h).mp hp'
    exact he ha hb ((eq_iff_triple h hp').mp hab)

/-- A transverse projected crossing, including endpoints, is an actual
intersection precisely when the triple product vanishes. -/
theorem disjoint_iff_triple {x y u v : E3} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : area u v ≠ 0) (hp : Projected (y - x) u v s t) :
    Disjoint (segment ℝ x (x + u)) (segment ℝ y (y + v)) ↔ triple u v (y - x) ≠ 0 := by
  obtain ⟨rfl, rfl⟩ := (cramer h).mp hp
  rw [disjoint_iff_cramer h, imp_iff_right hs, imp_iff_right ht]

/-- An arbitrary injective linear coordinate map preserves the crossing test. -/
theorem disjoint_iff_triple_frame {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y u v : V} {s t : ℝ} (L : V →ₗ[ℝ] E3) (hL : Function.Injective L)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : area (L u) (L v) ≠ 0) (hp : Projected (L (y - x)) (L u) (L v) s t) :
    Disjoint (segment ℝ x (x + u)) (segment ℝ y (y + v)) ↔
      triple (L u) (L v) (L (y - x)) ≠ 0 := by
  rw [← Set.disjoint_image_iff (f := L.toAffineMap) hL, image_segment, image_segment]
  change Disjoint (segment ℝ (L x) (L (x + u))) (segment ℝ (L y) (L (y + v))) ↔ _
  rw [map_add, map_add, map_sub]
  rw [map_sub] at hp
  exact disjoint_iff_triple hs ht h hp

/-- Areas converge under joint perturbations of the two vectors. -/
theorem tendsto_area {α : Type*} {l : Filter α} {u v : α → E3} {a b : E3}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => area (u i) (v i)) l (𝓝 (area a b)) := by
  have hc (i : Fin 3) : Continuous (fun x : E3 => x i) :=
    PiLp.continuous_apply 2 (fun _ => ℝ) i
  exact (((hc 0).tendsto a |>.comp hu).mul ((hc 1).tendsto b |>.comp hv)).sub
    (((hc 1).tendsto a |>.comp hu).mul ((hc 0).tendsto b |>.comp hv))

/-- A transverse strict projected crossing persists, with both parameters
given by Cramer's rule, in every sufficiently nearby configuration. -/
theorem eventually_projected {α : Type*} {l : Filter α}
    {d u v : α → E3} {r a b : E3} (hd : Tendsto d l (𝓝 r))
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hs : area r b / area a b ∈ Ioo (0 : ℝ) 1)
    (ht : area r a / area a b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ i in l, area (u i) (v i) ≠ 0 ∧
      ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, Projected (d i) (u i) (v i) s t := by
  have h : area a b ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hden := tendsto_area hu hv
  have has := (tendsto_area hd hv).div hden h
  have hat := (tendsto_area hd hu).div hden h
  filter_upwards [hden.eventually_ne h, has.eventually (isOpen_Ioo.eventually_mem hs),
    hat.eventually (isOpen_Ioo.eventually_mem ht)] with i hi si ti
  exact ⟨hi, _, si, _, ti, (cramer hi).mpr ⟨rfl, rfl⟩⟩

/-- The complementary stable case. When the limiting projected line parameters
lie outside the closed unit square, nearby links are disjoint at every height. -/
theorem eventually_disjoint {α : Type*} {l : Filter α}
    {x y u v : α → E3} {r a b : E3} (hd : Tendsto (fun i => y i - x i) l (𝓝 r))
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hout : (area r b / area a b, area r a / area a b) ∉
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    ∀ᶠ i in l, Disjoint (segment ℝ (x i) (x i + u i)) (segment ℝ (y i) (y i + v i)) := by
  have h : area a b ≠ 0 := by
    intro hz
    simp [hz] at hout
  have hden := tendsto_area hu hv
  have has := (tendsto_area hd hv).div hden h
  have hat := (tendsto_area hd hu).div hden h
  have ho := (isClosed_Icc.prod isClosed_Icc).isOpen_compl.eventually_mem hout
  filter_upwards [hden.eventually_ne h, (has.prodMk_nhds hat).eventually ho] with i hi out
  exact (disjoint_iff_cramer hi).mpr fun hs ht => (out ⟨hs, ht⟩).elim

end LockCross

/-! The first two directed bonds continuously determine coordinates, even when
the rest of a chain is allowed to move through arbitrary configurations. -/

open WithLp OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open scoped RealInnerProductSpace
namespace LockFrame
noncomputable section

/-- Third basis vector of a frame whose first two vectors are a and b. -/
def normal (a b : E3) : E3 := toLp 2 (crossProduct (ofLp a) (ofLp b))

/-- The matrix entries of the Gram matrix of the frame. -/
theorem gram {a b : E3} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = 0) :
    ⟪normal a b, a⟫ = 0 ∧ ⟪normal a b, b⟫ = 0 ∧ ⟪normal a b, normal a b⟫ = 1 := by
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  simp only [normal, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at ha hb hab hba ⊢
  rw [dot_self_cross, dot_cross_self, cross_dot_cross, ha, hb, hab, hba]
  norm_num

/-- The ordered triple is orthonormal. -/
theorem ortho {a b : E3} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = 0) :
    Orthonormal ℝ ![a, b, normal a b] := by
  obtain ⟨hn, hm, ho⟩ := gram ha hb hab
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm, hab]
  have han : ⟪a, normal a b⟫ = 0 := by rw [real_inner_comm, hn]
  have hbn : ⟪b, normal a b⟫ = 0 := by rw [real_inner_comm, hm]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    (first | rw [if_pos (by decide)] | rw [if_neg (by decide)]) <;> assumption

/-- Coordinates relative to the frame, defined without proofs of regularity. -/
def coords (a b x : E3) : E3 :=
  toLp 2 ![⟪a, x⟫, ⟪b, x⟫, ⟪normal a b, x⟫]

/-- Joint continuity of the moving frame, with no arbitrary basis choice. -/
theorem coords_continuous {X : Type*} [TopologicalSpace X] {a b x : X → E3}
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) :
    Continuous fun t => coords (a t) (b t) (x t) := by
  have hn : Continuous fun t => normal (a t) (b t) := by
    unfold normal
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous fun t => a t 1 * b t 2 - a t 2 * b t 1
      fun_prop
    · change Continuous fun t => a t 2 * b t 0 - a t 0 * b t 2
      fun_prop
    · change Continuous fun t => a t 0 * b t 1 - a t 1 * b t 0
      fun_prop
  unfold coords
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact ha.inner hx
  · exact hb.inner hx
  · exact hn.inner hx

/-- A regular frame gives an ambient linear isometry. -/
theorem coords_isometry {a b : E3} (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hab : ⟪a, b⟫ = 0) : ∃ f : E3 ≃ₗᵢ[ℝ] E3, ∀ x, f x = coords a b x := by
  have ho := ortho ha hb hab
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simp [E3])
  refine ⟨(OrthonormalBasis.mk ho hs.ge).repr, fun x => ?_⟩
  apply PiLp.ext
  intro i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
  fin_cases i <;> rfl

/-- Remove the component of the second bond parallel to the first. -/
def second (c s : ℝ) (a b : E3) : E3 := s⁻¹ • (b - c • a)

/-- Normalizing the second direction is valid at every strictly obtuse angle. -/
theorem second_spec {c s : ℝ} {a b : E3}
    (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = c)
    (hs : s ≠ 0) (hcs : s ^ 2 = 1 - c ^ 2) :
    ⟪a, second c s a b⟫ = 0 ∧ ⟪second c s a b, second c s a b⟫ = 1 ∧
    b = c • a + s • second c s a b := by
  have hba : ⟪b, a⟫ = c := by rw [real_inner_comm, hab]
  unfold second
  refine ⟨?_, ?_, ?_⟩
  · rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, ha, hab]; ring
  · simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      ha, hb, hab, hba]
    field_simp
    nlinarith
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul, add_sub_cancel]

end
end LockFrame

/-! Reconstructing horizontal coordinates one bond at a time. -/

namespace LockTurn
noncomputable section

/-- The squared projected radius for height t times h. -/
def radiusSq (t h : ℝ) := 1 - t ^ 2 * h ^ 2

/-- Required dot product of two horizontal projections. -/
def projDot (c t h k : ℝ) := c - t ^ 2 * (1 + h * k)

/-- Squared oriented area of the projections. -/
def delta (c t h k : ℝ) :=
  radiusSq t h * radiusSq t k - projDot c t h k ^ 2

/-- The positive square root selects a positive turn. -/
def advance (c t h k x y : ℝ) : ℝ × ℝ :=
  ((projDot c t h k * x - Real.sqrt (delta c t h k) * y) / radiusSq t h,
   (projDot c t h k * y + Real.sqrt (delta c t h k) * x) / radiusSq t h)

/-- The planar dot product and determinant determine the next projection. -/
theorem unique_next {c t h k x y X Y : ℝ} (hr : 0 < radiusSq t h)
    (ha : x ^ 2 + y ^ 2 = radiusSq t h) (hb : X ^ 2 + Y ^ 2 = radiusSq t k)
    (hd : x * X + y * Y = projDot c t h k) (ho : 0 ≤ x * Y - y * X) :
    (X, Y) = advance c t h k x y := by
  have hw : Real.sqrt (delta c t h k) = x * Y - y * X := by
    rw [delta, ← ha, ← hb, ← hd,
      show (x ^ 2 + y ^ 2) * (X ^ 2 + Y ^ 2) - (x * X + y * Y) ^ 2 =
        (x * Y - y * X) ^ 2 by ring]
    exact Real.sqrt_sq ho
  rw [advance, hw, ← hd, Prod.mk.injEq, eq_div_iff hr.ne', eq_div_iff hr.ne', ← ha]
  constructor <;> ring

/-- Conversely, the explicit turn has the required length, dot product and orientation. -/
theorem advance_spec {c t h k x y : ℝ} (hr : 0 < radiusSq t h)
    (hd : 0 < delta c t h k) (ha : x ^ 2 + y ^ 2 = radiusSq t h) :
    let q := advance c t h k x y
    q.1 ^ 2 + q.2 ^ 2 = radiusSq t k ∧
    x * q.1 + y * q.2 = projDot c t h k ∧ 0 < x * q.2 - y * q.1 := by
  have hp := Real.sqrt_pos.2 hd
  have hw : Real.sqrt (delta c t h k) ^ 2 =
      radiusSq t h * radiusSq t k - projDot c t h k ^ 2 := Real.sq_sqrt hd.le
  dsimp only [advance]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (x ^ 2 + y ^ 2) * hw + (radiusSq t h * radiusSq t k) * ha
  · field_simp
    linear_combination projDot c t h k * ha
  · field_simp
    nlinarith [mul_pos hr hp, congrArg (fun z => z * Real.sqrt (delta c t h k)) ha]

end
end LockTurn

/-! Remove the apparent singularity of the rescaled planar step at the flat chain. -/

open Filter Topology
namespace LockTurn
noncomputable section

/-- The change in the squared determinant divided by squared height scale. -/
def deltaRate (c t h k : ℝ) :=
  2 * c * (1 + h * k) - h ^ 2 - k ^ 2 - t ^ 2 * (1 + 2 * h * k)

/-- The rationalized change in the positive determinant. -/
def areaRate (c t h k : ℝ) :=
  deltaRate c t h k / (Real.sqrt (delta c t h k) + Real.sqrt (1 - c ^ 2))

/-- The real part of the planar multiplier, after subtracting the flat value
and dividing by the squared height scale. -/
def xRate (c t h k : ℝ) := (c * h ^ 2 - (1 + h * k)) / radiusSq t h

/-- The imaginary part of the same difference quotient. -/
def yRate (c t h k : ℝ) :=
  (areaRate c t h k + Real.sqrt (1 - c ^ 2) * h ^ 2) / radiusSq t h

theorem delta_exact (c t h k : ℝ) :
    delta c t h k = 1 - c ^ 2 + t ^ 2 * deltaRate c t h k := by
  unfold delta radiusSq projDot deltaRate
  ring

/-- Exact factorization by the difference of squares. -/
theorem area_exact {c t h k : ℝ} (hs : 0 < 1 - c ^ 2) (hd : 0 < delta c t h k) :
    Real.sqrt (delta c t h k) = Real.sqrt (1 - c ^ 2) + t ^ 2 * areaRate c t h k := by
  have hpos := add_pos (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr hs)
  rw [areaRate, ← mul_div_assoc, ← sub_eq_iff_eq_add', eq_div_iff hpos.ne',
    sub_mul, mul_add, mul_add]
  nlinarith only [Real.sq_sqrt hd.le, Real.sq_sqrt hs.le, delta_exact c t h k]

theorem coeff_exact {c t h k : ℝ} (hs : 0 < 1 - c ^ 2)
    (hr : 0 < radiusSq t h) (hd : 0 < delta c t h k) :
    projDot c t h k / radiusSq t h = c + t ^ 2 * xRate c t h k ∧
    Real.sqrt (delta c t h k) / radiusSq t h =
      Real.sqrt (1 - c ^ 2) + t ^ 2 * yRate c t h k := by
  rw [area_exact hs hd]
  unfold xRate yRate projDot
  constructor <;> field_simp <;> unfold radiusSq <;> ring

/-- The coefficients are continuous in the scale and the rescaled heights,
including at zero scale. -/
theorem rates_continuous {Z : Type*} [TopologicalSpace Z] {z : Z}
    {t h k : Z → ℝ} {c : ℝ} (hs : 0 < 1 - c ^ 2)
    (ht : ContinuousAt t z) (hh : ContinuousAt h z) (hk : ContinuousAt k z)
    (hz : t z = 0) :
    ContinuousAt (fun r => xRate c (t r) (h r) (k r)) z ∧
    ContinuousAt (fun r => yRate c (t r) (h r) (k r)) z := by
  have hr : radiusSq (t z) (h z) ≠ 0 := by simp [radiusSq, hz]
  have ha : Real.sqrt (delta c (t z) (h z) (k z)) + Real.sqrt (1 - c ^ 2) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hs)).ne'
  have hc : ContinuousAt (fun r => areaRate c (t r) (h r) (k r)) z := by
    unfold areaRate
    refine ContinuousAt.div ?_ ?_ ha <;>
      simp only [deltaRate, delta, radiusSq, projDot] <;> fun_prop
  constructor
  · unfold xRate
    exact ContinuousAt.div (by fun_prop) (by unfold radiusSq; fun_prop) hr
  · unfold yRate
    exact (hc.add (continuousAt_const.mul (hh.pow 2))).div
      (by unfold radiusSq; fun_prop) hr

end
end LockTurn

/-! Translating between unit vectors with fixed inner products and the supplied
segment and angle constraints. -/

open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open scoped RealInnerProductSpace
namespace LockLink

/-- The converted bond angle is strictly obtuse. -/
theorem obtuse {c : ℝ} (hl : 0 < c) (hu : c < 1) :
    Real.pi / 2 < Real.arccos (-c) ∧ Real.arccos (-c) < Real.pi := by
  refine ⟨?_, Real.arccos_lt_pi.mpr (by linarith)⟩
  rw [← Real.arccos_zero]
  apply Real.strictAntiOn_arccos
  · constructor <;> linarith
  · constructor <;> linarith
  · linarith

/-- In the statement the incoming edge is traversed backwards at a joint. -/
theorem joint {x y z : E3} {c : ℝ} (hl : 0 < c) (hu : c < 1)
    (ha : ‖y - x‖ = 1) (hb : ‖z - y‖ = 1) :
    EuclideanGeometry.angle x y z = Real.arccos (-c) ↔ ⟪y - x, z - y⟫ = c := by
  change InnerProductGeometry.angle (x - y) (z - y) = _ ↔ _
  rw [← neg_sub y x]
  constructor
  · intro h
    apply_fun Real.cos at h
    rw [InnerProductGeometry.cos_angle, Real.cos_arccos (by linarith) (by linarith),
      norm_neg, ha, hb, inner_neg_left, mul_one, div_one] at h
    exact neg_injective h
  · intro h
    rw [InnerProductGeometry.angle, inner_neg_left, norm_neg, ha, hb, h, mul_one, div_one]

/-- Consecutive bonds with positive dot product meet only at their joint. -/
theorem adjacent {x y z : E3} (ha : ‖y - x‖ = 1) (h : 0 < ⟪y - x, z - y⟫) :
    segment ℝ x y ∩ segment ℝ y z ⊆ {y} := by
  rw [segment_eq_image', segment_eq_image']
  rintro p ⟨⟨a, ha', he⟩, b, hb', rfl⟩
  change x + a • (y - x) = y + b • (z - y) at he
  have eq : (a - 1) • (y - x) = b • (z - y) := by
    rw [sub_smul, one_smul]
    rw [show a • (y - x) = y + b • (z - y) - x by rw [← he, add_sub_cancel_left]]
    abel
  have ht := congrArg (fun v => ⟪y - x, v⟫) eq
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, ha, one_pow, mul_one] at ht
  have hz : b = 0 := by nlinarith [ha'.2, hb'.1]
  simp [hz]

/-- Equivalence with the directed-bond constraints. -/
theorem config_iff {m : ℕ} {c : ℝ} (hl : 0 < c) (hu : c < 1) (v : Fin (m + 1) → E3) :
    v ∈ configurations (fun _ : Fin m => (1 : ℝ)) (fun _ => Real.arccos (-c)) ↔
    (∀ e : Fin m, ‖v e.succ - v e.castSucc‖ = 1) ∧
    (∀ e f : Fin m, f.val = e.val + 1 →
      ⟪v e.succ - v e.castSucc, v f.succ - v f.castSucc⟫ = c) ∧
    ∀ e f : Fin m, e.val + 1 < f.val → Disjoint (edge v e) (edge v f) := by
  change IsConfiguration (fun _ : Fin m => (1 : ℝ)) (fun _ => Real.arccos (-c)) v ↔ _
  unfold IsConfiguration
  simp only [dist_eq_norm_sub']
  constructor
  · rintro ⟨hlen, hang, _, hd⟩
    refine ⟨hlen, ?_, hd⟩
    intro e f hf
    have hef : f.castSucc = e.succ := Fin.ext hf
    have hf' := hlen f
    rw [hef] at hf' ⊢
    exact (joint hl hu (hlen e) hf').mp (hang e f hf)
  · rintro ⟨hlen, hdot, hd⟩
    refine ⟨hlen, ?_, ?_, hd⟩
    · intro e f hf
      have hef : f.castSucc = e.succ := Fin.ext hf
      have hf' := hlen f
      have ht := hdot e f hf
      rw [hef] at hf' ht
      exact (joint hl hu (hlen e) hf').mpr ht
    · intro e f hf
      have hef : f.castSucc = e.succ := Fin.ext hf
      have ht := hdot e f hf
      unfold edge
      rw [hef] at ht ⊢
      exact adjacent (hlen e) (ht.symm ▸ hl)

end LockLink

/-! A regularized recurrence for the horizontal bond vectors and their first variation. -/
open Filter Topology
namespace LockTurn
noncomputable section

/-- Horizontal bond vectors when all turns are equal and all heights are zero. -/
def flat (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let p := flat c n
    let s := Real.sqrt (1 - c ^ 2)
    (c * p.1 - s * p.2, s * p.1 + c * p.2)

/-- The horizontal vectors at positive scale, kept in the original orthogonal frame. -/
def planar (c t : ℝ) (z : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let p := planar c t z n
    advance c t (z n) (z (n + 1)) p.1 p.2

/-- Continuous correction to one projected edge. At zero scale the differences
are divided out algebraically. -/
def drift (c t : ℝ) (z : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    let u := drift c t z n
    let p := flat c n
    let x := p.1 + t ^ 2 * u.1
    let y := p.2 + t ^ 2 * u.2
    let a := xRate c t (z n) (z (n + 1))
    let b := yRate c t (z n) (z (n + 1))
    let s := Real.sqrt (1 - c ^ 2)
    (c * u.1 - s * u.2 + a * x - b * y,
     s * u.1 + c * u.2 + b * x + a * y)

/-- All finite positive-turn chains have an exact leading term and residual. -/
theorem planar_exact {c t : ℝ} {z : ℕ → ℝ} (hs : 0 < 1 - c ^ 2)
    (n : ℕ) (hr : ∀ i < n, 0 < radiusSq t (z i))
    (hd : ∀ i < n, 0 < delta c t (z i) (z (i + 1))) :
    planar c t z n = flat c n + t ^ 2 • drift c t z n := by
  induction n with
  | zero => simp [planar, flat, drift]
  | succ n ih =>
    obtain ⟨hx, hy⟩ := coeff_exact hs (hr n (by omega)) (hd n (by omega))
    have h := ih (fun i hi => hr i (by omega)) (fun i hi => hd i (by omega))
    simp only [planar, h, advance, flat, drift, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, sub_div, add_div, mul_div_right_comm, hx, hy] <;> ring

/-- Variation is continuous jointly in the scale and all the scaled heights.
No division by a vanishing scale occurs. -/
theorem drift_continuous {Z : Type*} [TopologicalSpace Z] {r : Z}
    {t : Z → ℝ} {z : Z → ℕ → ℝ} {c : ℝ} (hs : 0 < 1 - c ^ 2)
    (ht : ContinuousAt t r) (hz : ∀ i, ContinuousAt (fun x => z x i) r) (he : t r = 0)
    (n : ℕ) : ContinuousAt (fun x => drift c (t x) (z x) n) r := by
  induction n with
  | zero => simp only [drift]; exact continuousAt_const
  | succ n ih =>
    obtain ⟨ha, hb⟩ := rates_continuous hs ht (hz n) (hz (n + 1)) he
    simp only [drift]
    have hu := ih.fst
    have hv := ih.snd
    exact ContinuousAt.prodMk
      (((continuousAt_const.mul hu).sub (continuousAt_const.mul hv) |>.add
        (ha.mul (continuousAt_const.add ((ht.pow 2).mul hu)))).sub
        (hb.mul (continuousAt_const.add ((ht.pow 2).mul hv))))
      (((continuousAt_const.mul hu).add (continuousAt_const.mul hv) |>.add
        (hb.mul (continuousAt_const.add ((ht.pow 2).mul hu)))).add
        (ha.mul (continuousAt_const.add ((ht.pow 2).mul hv))))

end
end LockTurn

/-! Common notation for the normalized triple products. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section

def cos0 (p : ℝ) := (p - 1) / 2

def sine (c : ℝ) := Real.sqrt (1 - c ^ 2)

def ht (z : Fin 8 → ℝ) (n : ℕ) : ℝ :=
  if h : 2 ≤ n ∧ n < 10 then z ⟨n - 2, by omega⟩ else 0

def left : Fin 8 → ℕ := ![0, 0, 1, 2, 3, 3, 4, 5]
def right : Fin 8 → ℕ := ![4, 5, 9, 7, 7, 8, 8, 9]

def det (c : ℝ) (x y : ℝ × ℝ) := (x.1 * y.2 - x.2 * y.1) / sine c

def row (z : Fin 8 → ℝ) (a : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, (ht z i * a j k + ht z j * a k i + ht z k * a i j)

def lead (c : ℝ) (z : Fin 8 → ℝ) :=
  row z (fun i j => det c (flat c i) (flat c j))

def change (c t : ℝ) (z : Fin 8 → ℝ) (i : ℕ) :=
  drift c t (ht z) i

def corr (c t : ℝ) (z : Fin 8 → ℝ) (a : Fin 8) :=
  row z (fun i j => det c (change c t z i) (flat c j) +
    det c (flat c i) (change c t z j) + t ^ 2 * det c (change c t z i) (change c t z j))
    (left a) (right a)

def bond (c t : ℝ) (z : Fin 8 → ℝ) (i : ℕ) : E3 :=
  let x := planar c t (ht z) i
  !₂[x.1, x.2, t * ht z i]

def pos (e : ℕ → E3) (i : ℕ) := ∑ k ∈ Finset.range i, e k

def sep (e : ℕ → E3) (i j : ℕ) :=
  Disjoint (segment ℝ (pos e i) (pos e i + e i)) (segment ℝ (pos e j) (pos e j + e j))

def vol (e : ℕ → E3) (i j : ℕ) := triple (e i) (e j) (pos e j - pos e i)

end
end LockChain

/-! Area expansion of a spatial crossing test and its continuity at the flat limit. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


def actual (c t : ℝ) (z : Fin 8 → ℝ) :=
  row z (fun i j => det c (planar c t (ht z) i) (planar c t (ht z) j))

theorem height_cont (i : ℕ) : Continuous fun z => ht z i := by
  unfold ht
  split <;> fun_prop

theorem planar_zero (c : ℝ) (z : Fin 8 → ℝ) (i : ℕ) :
    planar c 0 (ht z) i = flat c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp [planar, flat, advance, ih, delta, radiusSq, projDot, add_comm]

theorem planar_cont (c : ℝ) (z : Fin 8 → ℝ) (i : ℕ) :
    ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => planar c x.1 (ht x.2) i) (0, z) := by
  induction i with
  | zero => exact continuousAt_const
  | succ i ih =>
    have ha := ((height_cont i).comp (continuous_snd (X := ℝ))).continuousAt (x := (0, z))
    have hb := ((height_cont (i + 1)).comp (continuous_snd (X := ℝ))).continuousAt (x := (0, z))
    simp only [Function.comp_def] at ha hb
    have hr : radiusSq 0 (ht z i) ≠ 0 := by simp [radiusSq]
    simp only [planar, advance]
    simp only [delta, projDot, radiusSq] at hr ⊢
    have hx := ih.fst
    have hy := ih.snd
    fun_prop (disch := assumption)

theorem bond_cont (c : ℝ) (z : Fin 8 → ℝ) (i : ℕ) :
    ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => bond c x.1 x.2 i) (0, z) := by
  have ha := planar_cont c z i
  unfold bond
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro j
  fin_cases j
  · exact ha.fst
  · exact ha.snd
  · exact continuous_fst.continuousAt.mul ((height_cont i).comp continuous_snd).continuousAt

theorem actual_zero (c : ℝ) (z : Fin 8 → ℝ) (i j : ℕ) :
    actual c 0 z i j = lead c z i j := by simp only [actual, lead, planar_zero]

theorem row_cont (z : Fin 8 → ℝ) (i j : ℕ)
    (a : ℝ × (Fin 8 → ℝ) → ℕ → ℕ → ℝ)
    (ha : ∀ k l, ContinuousAt (fun x => a x k l) (0, z)) :
    ContinuousAt (fun x => row x.2 (a x) i j) (0, z) := by
  have hh (n : ℕ) : ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => ht x.2 n) (0,z) :=
    ((height_cont n).comp continuous_snd).continuousAt
  unfold row
  apply tendsto_finsetSum
  intro k _
  exact ((((hh i).mul (ha j k)).add ((hh j).mul (ha k i))).add ((hh k).mul (ha i j))).tendsto

theorem actual_cont (c : ℝ) (z : Fin 8 → ℝ) (i j : ℕ) :
    ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => actual c x.1 x.2 i j) (0, z) := by
  apply row_cont z i j (fun x k l => det c (planar c x.1 (ht x.2) k) (planar c x.1 (ht x.2) l))
  intro k l
  have hk := planar_cont c z k
  have hl := planar_cont c z l
  exact ((hk.fst.mul hl.snd).sub (hk.snd.mul hl.fst)).div_const _

theorem triple_sum (u v : E3) (e : ℕ → E3) (s : Finset ℕ) :
    triple u v (∑ k ∈ s, e k) = ∑ k ∈ s, triple u v (e k) := by
  induction s using Finset.induction with
  | empty => simp [triple, area]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    simp only [triple, area, PiLp.add_apply]
    ring

theorem vol_eq {c : ℝ} (hs : 0 < 1 - c ^ 2) (t : ℝ) (z : Fin 8 → ℝ)
    (i j : ℕ) (h : i ≤ j) :
    vol (bond c t z) i j = t * sine c * actual c t z i j := by
  have hn : sine c ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  unfold vol pos actual row
  rw [← Finset.sum_Ico_eq_sub _ h, triple_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  let x := planar c t (ht z)
  change t * ht z i * ((x j).1 * (x k).2 - (x j).2 * (x k).1) +
    t * ht z j * ((x k).1 * (x i).2 - (x k).2 * (x i).1) +
    t * ht z k * ((x i).1 * (x j).2 - (x i).2 * (x j).1) =
    t * sine c * (ht z i * det c (x j) (x k) + ht z j * det c (x k) (x i) +
      ht z k * det c (x i) (x j))
  unfold det
  field_simp

end
end LockChain

/-! The regularized correction is continuous even at scale zero. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


def Regular (c t : ℝ) (z : Fin 8 → ℝ) :=
  ∀ i < 9, 0 < radiusSq t (ht z i) ∧ 0 < delta c t (ht z i) (ht z (i + 1))

theorem regular_box {c : ℝ} (hs : 0 < 1 - c ^ 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : Fin 8 → ℝ, ‖z‖ ≤ 10 → Regular c t z := by
  have hK := isCompact_closedBall (0 : Fin 8 → ℝ) 10
  simp only [Metric.closedBall, dist_zero_right] at hK
  apply hK.eventually_forall_of_forall_eventually
  intro z _
  have he : ∀ᶠ x : ℝ × (Fin 8 → ℝ) in 𝓝 (0, z), ∀ i : Fin 9,
      0 < radiusSq x.1 (ht x.2 i) ∧ 0 < delta c x.1 (ht x.2 i) (ht x.2 (i.val + 1)) := by
    rw [Filter.eventually_all]
    intro i
    have hh (n : ℕ) : Continuous (fun x : ℝ × (Fin 8 → ℝ) => ht x.2 n) :=
      (height_cont n).comp continuous_snd
    have hr : Continuous (fun x : ℝ × (Fin 8 → ℝ) => radiusSq x.1 (ht x.2 i)) := by
      unfold radiusSq
      fun_prop
    have hd : Continuous (fun x : ℝ × (Fin 8 → ℝ) =>
        delta c x.1 (ht x.2 i) (ht x.2 (i.val + 1))) := by
      unfold delta radiusSq projDot
      fun_prop
    exact (continuousAt_const.eventually_lt hr.continuousAt (by simp [radiusSq])).and
      (continuousAt_const.eventually_lt hd.continuousAt
        (by simpa [delta, radiusSq, projDot] using hs))
  filter_upwards [he] with x hx i hi
  exact hx ⟨i, hi⟩

theorem corr_cont {c : ℝ} (hs : 0 < 1 - c ^ 2) (z : Fin 8 → ℝ) (a : Fin 8) :
    ContinuousAt (fun x : ℝ × (Fin 8 → ℝ) => corr c x.1 x.2 a) (0, z) := by
  have hd (k : ℕ) : ContinuousAt
      (fun x : ℝ × (Fin 8 → ℝ) => change c x.1 x.2 k) (0, z) :=
    drift_continuous (z := fun x : ℝ × (Fin 8 → ℝ) => ht x.2) hs continuous_fst.continuousAt
      (fun i => ((height_cont i).comp continuous_snd).continuousAt) rfl k
  apply row_cont z (left a) (right a) (fun x i j =>
    det c (change c x.1 x.2 i) (flat c j) + det c (flat c i) (change c x.1 x.2 j) +
      x.1 ^ 2 * det c (change c x.1 x.2 i) (change c x.1 x.2 j))
  intro i j
  unfold det
  fun_prop

theorem indices (a : Fin 8) :
    left a + 1 < right a ∧ right a < 10 ∧
    (right a - left a = 4 ∨ right a - left a = 5 ∨
      right a - left a = 8 ∨ right a - left a = 9) := by
  fin_cases a <;> decide

theorem det_expand (c q : ℝ) (x y u v : ℝ × ℝ) :
    det c (x + q • u) (y + q • v) =
    det c x y + q * (det c u y + det c x v + q * det c u v) := by
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem actual_eq {c t : ℝ} {z : Fin 8 → ℝ} (hs : 0 < 1 - c ^ 2) (hr : Regular c t z)
    (a : Fin 8) :
    actual c t z (left a) (right a) = lead c z (left a) (right a) + t ^ 2 * corr c t z a := by
  have he (n : ℕ) (hn : n < 10) :
      planar c t (ht z) n = flat c n + t ^ 2 • change c t z n :=
    planar_exact hs n (fun i hi => (hr i (by omega)).1) (fun i hi => (hr i (by omega)).2)
  have ha := indices a
  unfold actual lead corr row
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_Ico.mp hk
  dsimp only
  rw [he (left a) (by omega), he (right a) ha.2.1, he k (by omega)]
  simp only [det_expand]
  ring

end
end LockChain

/-! Horizontal coordinates reduced using the plastic constant relation. -/

open LockTurn LockAlg
namespace LockChain
noncomputable section

/-- First coordinate of each flat edge. -/
def flatX (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (p - 1) / 2
  | 2 => (p ^ 2 - 2 * p - 1) / 2
  | 3 => (-3 * p ^ 2 + p + 3) / 2
  | 4 => (3 * p ^ 2 + p - 5) / 2
  | 5 => (p ^ 2 - 4 * p + 5) / 2
  | 6 => (-8 * p ^ 2 + 9 * p + 1) / 2
  | 7 => 8 * p ^ 2 - 6 * p - 7
  | 8 => (-20 * p ^ 2 + 5 * p + 29) / 2
  | 9 => (9 * p ^ 2 + 16 * p - 35) / 2
  | _ => 0

/-- Second coordinate divided by the positive sine of the turn. -/
def flatY (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => p - 1
  | 3 => p ^ 2 - 2 * p
  | 4 => -3 * p ^ 2 + 2 * p + 2
  | 5 => 4 * p ^ 2 - p - 5
  | 6 => -2 * p ^ 2 - 2 * p + 7
  | 7 => -4 * p ^ 2 + 8 * p - 4
  | 8 => 14 * p ^ 2 - 14 * p - 7
  | 9 => -24 * p ^ 2 + 13 * p + 25
  | _ => 0

/-- First coordinate of each flat vertex. -/
def sumX (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => (p + 1) / 2
  | 3 => (p ^ 2 - p) / 2
  | 4 => (3 - 2 * p ^ 2) / 2
  | 5 => (p ^ 2 + p - 2) / 2
  | 6 => (2 * p ^ 2 - 3 * p + 3) / 2
  | 7 => -3 * p ^ 2 + 3 * p + 2
  | 8 => 5 * p ^ 2 - 3 * p - 5
  | 9 => (-10 * p ^ 2 - p + 19) / 2
  | 10 => (-p ^ 2 + 15 * p - 16) / 2
  | _ => 0

/-- Second coordinate of each flat vertex divided by the sine. -/
def sumY (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => p
  | 4 => p ^ 2 - p
  | 5 => -2 * p ^ 2 + p + 2
  | 6 => 2 * p ^ 2 - 3
  | 7 => 4 - 2 * p
  | 8 => -4 * p ^ 2 + 6 * p
  | 9 => 10 * p ^ 2 - 8 * p - 7
  | 10 => -14 * p ^ 2 + 5 * p + 18
  | _ => 0

private lemma flatX_step {p : ℝ} (hp : p ^ 3 = p + 1) (i : ℕ) (hi : i < 9) :
    cos0 p * flatX p i - (1 - cos0 p ^ 2) * flatY p i = flatX p (i + 1) := by
  interval_cases i <;> simp only [flatX, flatY, cos0]
  · ring
  · ring
  · linear_combination ((1) / 2) * hp
  · linear_combination (p/4 - 7/4) * hp
  · linear_combination (11/4 - 3 * p/4) * hp
  · linear_combination (p - 2) * hp
  · linear_combination (-p/2 - 3/2) * hp
  · linear_combination (8 - p) * hp
  · linear_combination (7 * p/2 - 31/2) * hp

private lemma flatY_step {p : ℝ} (hp : p ^ 3 = p + 1) (i : ℕ) (hi : i < 9) :
    flatX p i + cos0 p * flatY p i = flatY p (i + 1) := by
  interval_cases i <;> simp only [flatX, flatY, cos0]
  · ring
  · ring
  · ring
  · linear_combination ((1) / 2) * hp
  · linear_combination (-3 / 2) * hp
  · linear_combination (2) * hp
  · linear_combination (-1) * hp
  · linear_combination (-2) * hp
  · linear_combination (7) * hp

variable {p : ℝ}

/-- The angle range needed to normalize the second coordinate. -/
theorem coeff_sine_pos (hl : 1.324 < p) (hu : p < 1.325) : 0 < sine (cos0 p) := by
  apply Real.sqrt_pos.mpr
  unfold cos0
  nlinarith

/-- All ten critical projected vectors in coordinates normalized by the sine. -/
theorem flat_lookup (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (i : ℕ) (hi : i < 10) :
    flat (cos0 p) i = (flatX p i, sine (cos0 p) * flatY p i) := by
  have hs : sine (cos0 p) ^ 2 = 1 - cos0 p ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp (coeff_sine_pos hl hu)).le
  induction i with
  | zero => simp [flat, flatX, flatY]
  | succ i ih =>
    rw [flat, ih (by omega)]
    change (cos0 p * flatX p i - sine (cos0 p) * (sine (cos0 p) * flatY p i),
        sine (cos0 p) * flatX p i + cos0 p * (sine (cos0 p) * flatY p i)) = _
    rw [← mul_assoc (sine (cos0 p)), ← sq, hs, flatX_step hp i (by omega),
      ← flatY_step hp i (by omega)]
    congr 1
    ring

private lemma sumX_step (p : ℝ) (i : ℕ) (hi : i < 10) :
    sumX p i + flatX p i = sumX p (i + 1) := by
  interval_cases i <;> simp only [sumX, flatX] <;> ring

private lemma sumY_step (p : ℝ) (i : ℕ) (hi : i < 10) :
    sumY p i + flatY p i = sumY p (i + 1) := by
  interval_cases i <;> simp only [sumY, flatY] <;> ring

/-- Prefix sums of the flat coordinates. -/
theorem flat_prefix (p : ℝ) (i : ℕ) (hi : i ≤ 10) :
    ∑ k ∈ Finset.range i, (flatX p k, flatY p k) = (sumX p i, sumY p i) := by
  induction i with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
  | succ i ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    exact Prod.ext (sumX_step p i hi) (sumY_step p i hi)

end
end LockChain

/-! Eliminate the starting index in the flat crossing calculation by rotating
the two directions simultaneously. This leaves just eight possible gaps. -/

open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open LockTurn LockAlg LockCross LockConcrete Filter Topology Set
namespace LockChain
noncomputable section

private theorem flat_wedge {c : ℝ} (hs : 0 ≤ 1 - c ^ 2) (i n : ℕ) :
    (flat c i).1 * (flat c (i+n)).2 - (flat c i).2 * (flat c (i+n)).1 =
      (flat c n).2 := by
  induction i with
  | zero => simp [flat]
  | succ i ih =>
    simp only [Nat.succ_add, flat]
    rw [← ih]
    linear_combination
      ((flat c i).1 * (flat c (i+n)).2 - (flat c i).2 * (flat c (i+n)).1) *
        Real.sq_sqrt hs

/-- At zero height, each projected area divided by the sine of one turn
is the entry in the normalized ordinate table indexed by the gap. -/
theorem flat_det_gap {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    {i j : ℕ} (h : i ≤ j) (hj : j < 10) :
    det (cos0 p) (flat (cos0 p) i) (flat (cos0 p) j) = flatY p (j - i) := by
  have hs := coeff_sine_pos hl hu
  have hh := flat_wedge (Real.sqrt_pos.mp hs).le i (j-i)
  rw [Nat.add_sub_of_le h, flat_lookup hp hl hu (j-i) (by omega)] at hh
  unfold det
  rw [hh]
  exact mul_div_cancel_left₀ _ hs.ne'

private theorem proj_prefix (p : ℝ) (i : ℕ) (hi : i ≤ 10) :
    ∑ k ∈ Finset.range i, flatY p k = sumY p i := by
  have he := congrArg Prod.snd (flat_prefix p i hi)
  simpa only [Prod.snd_sum] using he

/-- The sum of the projected areas up to the left edge. -/
theorem proj_forward (p : ℝ) {i j : ℕ} (hj : j < 10) :
    ∑ k ∈ Finset.Ico i j, flatY p (k-i) = sumY p (j-i) := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact proj_prefix p _ (by omega)

/-- The sum of the projected areas counted back from the right edge. -/
theorem proj_backward (p : ℝ) {i j : ℕ} (hj : j < 10) :
    ∑ k ∈ Finset.Ico i j, flatY p (j-k) = sumY p (j-i) + flatY p (j-i) := by
  rw [Finset.sum_Ico_eq_sum_range, ← proj_prefix p _ (by omega), ← Finset.sum_range_succ,
    ← Finset.sum_range_reflect (flatY p) (j-i+1), Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self,
    show flatY p 0 = 0 from rfl, add_zero, Nat.sub_add_eq]

/-- Aggregate formula for the leading term of each crossing near the flat chain. -/
theorem lead_gap {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (z : Fin 8 → ℝ) {i j : ℕ} (h : i ≤ j) (hj : j < 10) :
    lead (cos0 p) z i j =
      -(sumY p (j-i) + flatY p (j-i)) * ht z i - sumY p (j-i) * ht z j +
      (∑ k ∈ Finset.Ico i j, ht z k) * flatY p (j-i) := by
  have ha (a b : ℕ) (hab : a ≤ b) (hb : b < 10) :
      det (cos0 p) (flat (cos0 p) b) (flat (cos0 p) a) = -flatY p (b-a) := by
    rw [← flat_det_gap hp hl hu hab hb]
    unfold det
    ring
  unfold lead row
  calc
    _ = ∑ k ∈ Finset.Ico i j, (-(flatY p (j-k)) * ht z i - flatY p (k-i) * ht z j +
        ht z k * flatY p (j-i)) := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hlk, hkj⟩ := Finset.mem_Ico.mp hk
      dsimp only
      rw [ha k j hkj.le hj, ha i k hlk (hkj.trans hj), flat_det_gap hp hl hu h hj]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, proj_forward p hj,
        proj_backward p hj]

end
end LockChain

/-! Classifying the limiting pairs by their two Cramer parameters. -/

open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open LockTurn LockAlg LockCross LockConcrete Filter Topology Set
namespace LockChain
noncomputable section

/-- These four index gaps yield the fourteen strict crossings. -/
def crossGap (k : ℕ) : Prop := k = 4 ∨ k = 5 ∨ k = 8 ∨ k = 9

private theorem area_sum_proj (e : ℕ → E3) (x : E3) (s : Finset ℕ) :
    area (∑ k ∈ s, e k) x = ∑ k ∈ s, area (e k) x := by
  induction s using Finset.induction with
  | empty => simp [area]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    simp only [area, PiLp.add_apply]
    ring

private theorem area_flat {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (z : Fin 8 → ℝ) {i j : ℕ} (h : i ≤ j) (hj : j < 10) :
    area (bond (cos0 p) 0 z i) (bond (cos0 p) 0 z j) =
      sine (cos0 p) * flatY p (j-i) := by
  change (planar (cos0 p) 0 (ht z) i).1 * (planar (cos0 p) 0 (ht z) j).2 -
    (planar (cos0 p) 0 (ht z) i).2 * (planar (cos0 p) 0 (ht z) j).1 = _
  rw [planar_zero, planar_zero, mul_comm (sine _)]
  exact (div_eq_iff (coeff_sine_pos hl hu).ne').mp (flat_det_gap hp hl hu h hj)

/-- The left Cramer parameter depends only on the gap between the two links. -/
theorem param_left {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (z : Fin 8 → ℝ) {i j : ℕ} (h : i ≤ j) (hj : j < 10) :
    let e := bond (cos0 p) 0 z
    area (pos e j - pos e i) (e j) / area (e i) (e j) =
      (sumY p (j-i) + flatY p (j-i)) / flatY p (j-i) := by
  dsimp only [pos]
  rw [← Finset.sum_Ico_eq_sub _ h, area_sum_proj, area_flat hp hl hu z h hj]
  have he (k : ℕ) (hk : k ∈ Finset.Ico i j) :=
    area_flat hp hl hu z (Finset.mem_Ico.mp hk).2.le hj
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum, proj_backward p hj,
    mul_div_mul_left _ _ (coeff_sine_pos hl hu).ne']

/-- The right Cramer parameter uses reversed edge order. -/
theorem param_right {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (z : Fin 8 → ℝ) {i j : ℕ} (h : i ≤ j) (hj : j < 10) :
    let e := bond (cos0 p) 0 z
    area (pos e j - pos e i) (e i) / area (e i) (e j) =
      -sumY p (j-i) / flatY p (j-i) := by
  dsimp only [pos]
  rw [← Finset.sum_Ico_eq_sub _ h, area_sum_proj, area_flat hp hl hu z h hj]
  have he (k : ℕ) (hk : k ∈ Finset.Ico i j) :
      area (bond (cos0 p) 0 z k) (bond (cos0 p) 0 z i) =
        sine (cos0 p) * -flatY p (k-i) := by
    obtain ⟨hik, hkj⟩ := Finset.mem_Ico.mp hk
    rw [mul_neg, ← area_flat hp hl hu z hik (hkj.trans hj)]
    unfold area
    ring
  rw [Finset.sum_congr rfl he, ← Finset.mul_sum, Finset.sum_neg_distrib, proj_forward p hj,
    mul_div_mul_left _ _ (coeff_sine_pos hl hu).ne']

private theorem ratios_neg {a b : ℝ} (ha : 0 < a) (hb : a + b < 0) :
    (a + b) / b ∈ Ioo (0 : ℝ) 1 ∧ -a / b ∈ Ioo (0 : ℝ) 1 := by
  have hn : b < 0 := by linarith
  exact ⟨⟨div_pos_of_neg_of_neg hb hn, (div_lt_one_of_neg hn).mpr (by linarith)⟩,
    ⟨div_pos_of_neg_of_neg (neg_neg_of_pos ha) hn, (div_lt_one_of_neg hn).mpr (by linarith)⟩⟩

private theorem ratios_pos {a b : ℝ} (ha : a < 0) (hb : 0 < a + b) :
    (a + b) / b ∈ Ioo (0 : ℝ) 1 ∧ -a / b ∈ Ioo (0 : ℝ) 1 := by
  have hn : 0 < b := by linarith
  exact ⟨⟨div_pos hb hn, (div_lt_one hn).mpr (by linarith)⟩,
    ⟨div_pos (neg_pos.mpr ha) hn, (div_lt_one hn).mpr (by linarith)⟩⟩

/-- In the four crossing cases both limiting line parameters lie in the interior. -/
theorem ratios_in {p : ℝ} (hl : 1.324 < p) (hu : p < 1.325)
    {k : ℕ} (hg : crossGap k) :
    (sumY p k + flatY p k) / flatY p k ∈ Ioo (0 : ℝ) 1 ∧
      -sumY p k / flatY p k ∈ Ioo (0 : ℝ) 1 := by
  have l : (1.324 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le _
  have h : p ^ 2 ≤ (1.325 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu.le _
  rcases hg with rfl | rfl | rfl | rfl
  · apply ratios_neg <;> norm_num [sumY, flatY] <;> linarith
  · apply ratios_pos <;> norm_num [sumY, flatY] <;> linarith
  · apply ratios_neg <;> norm_num [sumY, flatY] <;> linarith
  · apply ratios_pos <;> norm_num [sumY, flatY] <;> linarith

/-- In the remaining four cases at least one parameter is negative. -/
theorem ratios_out {p : ℝ} (hl : 1.324 < p) (hu : p < 1.325)
    {k : ℕ} (hk : 2 ≤ k) (hn : k < 10) (hg : ¬ crossGap k) :
    ((sumY p k + flatY p k) / flatY p k, -sumY p k / flatY p k) ∉
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have l : (1.324 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le _
  have h : p ^ 2 ≤ (1.325 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu.le _
  have hc : k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7 := by unfold crossGap at hg; omega
  intro he
  rcases hc with rfl | rfl | rfl | rfl
  · apply (not_lt_of_ge he.2.1)
    apply div_neg_of_neg_of_pos <;> norm_num [sumY, flatY]
    linarith
  · apply (not_lt_of_ge he.1.1)
    apply div_neg_of_pos_of_neg <;> norm_num [sumY, flatY] <;> linarith
  · apply (not_lt_of_ge he.2.1)
    apply div_neg_of_neg_of_pos <;> norm_num [sumY, flatY] <;> linarith
  · apply (not_lt_of_ge he.1.1)
    apply div_neg_of_pos_of_neg <;> norm_num [sumY, flatY] <;> linarith

end
end LockChain

/-! The six transverse pairs outside the eight dependent rows have nonzero
leading volumes on the proposed starting chain. -/

open LockTurn LockAlg LockCross LockConcrete Filter Topology Set
namespace LockChain
noncomputable section

private theorem other_crossings {i j : ℕ} (hj : j < 10)
    (hg : crossGap (j - i)) (ha : ∀ a : Fin 8, i = left a → j ≠ right a) :
    (i = 0 ∧ j = 8) ∨ (i = 0 ∧ j = 9) ∨ (i = 1 ∧ j = 5) ∨
      (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 6) ∨ (i = 4 ∧ j = 9) := by
  rcases hg with hg | hg | hg | hg
  · have h₀ : i = 0 → j ≠ 4 := ha 0
    have h₄ : i = 3 → j ≠ 7 := ha 4
    have h₆ : i = 4 → j ≠ 8 := ha 6
    have h₇ : i = 5 → j ≠ 9 := ha 7
    have : i = 1 ∨ i = 2 := by omega
    omega
  · have h₁ : i = 0 → j ≠ 5 := ha 1
    have h₃ : i = 2 → j ≠ 7 := ha 3
    have h₅ : i = 3 → j ≠ 8 := ha 5
    have : i = 1 ∨ i = 4 := by omega
    omega
  · have h₂ : i = 1 → j ≠ 9 := ha 2
    omega
  · omega

variable {p : ℝ}

private theorem lead_start_08 (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    lead (cos0 p) (start p 0) 0 8 = (5 * p ^ 2 - 3 * p - 5) / 10 := by
  rw [lead_gap hp hl hu _ (by decide) (by decide)]
  rw [Finset.sum_Ico_eq_sum_range, show start p 0 = (1/10 : ℝ) • v p by simp [start]]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [sumY, flatY, ht, v]
  linear_combination ((30 - 22 * p) / 10) * hp

private theorem lead_start_09 (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    lead (cos0 p) (start p 0) 0 9 = (-3 * p ^ 2 + 7 * p - 4) / 10 := by
  rw [lead_gap hp hl hu _ (by decide) (by decide)]
  rw [Finset.sum_Ico_eq_sum_range, show start p 0 = (1/10 : ℝ) • v p by simp [start]]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [sumY, flatY, ht, v]
  linear_combination ((76 - 58 * p) / 10) * hp

private theorem lead_start_15 (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    lead (cos0 p) (start p 0) 1 5 = (1 - p) / 10 := by
  rw [lead_gap hp hl hu _ (by decide) (by decide)]
  rw [Finset.sum_Ico_eq_sum_range, show start p 0 = (1/10 : ℝ) • v p by simp [start]]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [sumY, flatY, ht, v]
  linear_combination ((p - 1) / 10) * hp

private theorem lead_start_16 (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    lead (cos0 p) (start p 0) 1 6 = (1 + p - p ^ 2) / 10 := by
  rw [lead_gap hp hl hu _ (by decide) (by decide)]
  rw [Finset.sum_Ico_eq_sum_range, show start p 0 = (1/10 : ℝ) • v p by simp [start]]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [sumY, flatY, ht, v]
  linear_combination ((4 * p - 3) / 10) * hp

private theorem lead_start_26 (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    lead (cos0 p) (start p 0) 2 6 = (p ^ 2 - 2) / 10 := by
  rw [lead_gap hp hl hu _ (by decide) (by decide)]
  rw [Finset.sum_Ico_eq_sum_range, show start p 0 = (1/10 : ℝ) • v p by simp [start]]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [sumY, flatY, ht, v]
  linear_combination ((-p) / 10) * hp

private theorem lead_start_49 (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    lead (cos0 p) (start p 0) 4 9 = (p ^ 2 - 2 * p + 1) / 10 := by
  rw [lead_gap hp hl hu _ (by decide) (by decide)]
  rw [Finset.sum_Ico_eq_sum_range, show start p 0 = (1/10 : ℝ) • v p by simp [start]]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [sumY, flatY, ht, v]
  linear_combination ((8 * p - 10) / 10) * hp

/-- All six other projected crossings separate at first order. -/
theorem lead_start_ne (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    {i j : ℕ} (hj : j < 10)
    (hg : crossGap (j - i)) (ha : ∀ a : Fin 8, i = left a → j ≠ right a) :
    lead (cos0 p) (start p 0) i j ≠ 0 := by
  have l : (1.324 : ℝ) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ (by norm_num) hl.le _
  have u : p ^ 2 ≤ (1.325 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hu.le _
  rcases other_crossings hj hg ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [lead_start_08 hp hl hu]; linarith
  · rw [lead_start_09 hp hl hu]; linarith
  · rw [lead_start_15 hp hl hu]; linarith
  · rw [lead_start_16 hp hl hu]; linarith
  · rw [lead_start_26 hp hl hu]; linarith
  · rw [lead_start_49 hp hl hu]; linarith

end
end LockChain

/-! Uniform projected crossings of the ten-link chain, and separation at the
initial configuration for every pair outside the eight primary tests. -/

open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open LockTurn LockAlg LockCross LockConcrete Filter Topology Set Metric
namespace LockChain
noncomputable section

private theorem proj_pair {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (z : Fin 8 → ℝ) {i j : ℕ} (h : i + 1 < j) (hj : j < 10) :
    ∀ᶠ x : ℝ × (Fin 8 → ℝ) in 𝓝 (0, z),
      let e := bond (cos0 p) x.1 x.2
      (crossGap (j - i) → (sep e i j ↔ vol e i j ≠ 0)) ∧
        (¬ crossGap (j - i) → sep e i j) := by
  let e := fun x : ℝ × (Fin 8 → ℝ) => bond (cos0 p) x.1 x.2
  have hb (k : ℕ) : Tendsto (fun x => e x k) (𝓝 (0, z)) (𝓝 (e (0, z) k)) :=
    (bond_cont (cos0 p) z k).tendsto
  have hs (n : ℕ) : Tendsto (fun x => pos (e x) n) (𝓝 (0, z)) (𝓝 (pos (e (0, z)) n)) :=
    tendsto_finsetSum _ fun k _ => hb k
  have hd : Tendsto (fun x => pos (e x) j - pos (e x) i) (𝓝 (0, z))
      (𝓝 (pos (e (0, z)) j - pos (e (0, z)) i)) := (hs j).sub (hs i)
  have ha := param_left hp hl hu z (i := i) (by omega) hj
  have hb' := param_right hp hl hu z (i := i) (by omega) hj
  by_cases hg : crossGap (j - i)
  · obtain ⟨hl', hr'⟩ := ratios_in hl hu hg
    rw [← ha] at hl'
    rw [← hb'] at hr'
    filter_upwards [eventually_projected hd (hb i) (hb j) hl' hr'] with x hx
    obtain ⟨hn, s, h₁, t, h₂, hst⟩ := hx
    exact ⟨fun _ => disjoint_iff_triple (Ioo_subset_Icc_self h₁)
      (Ioo_subset_Icc_self h₂) hn hst, fun h' => (h' hg).elim⟩
  · have ho := ratios_out hl hu (by omega : 2 ≤ j-i) (by omega) hg
    rw [← ha, ← hb'] at ho
    have hd' := eventually_disjoint (x := fun x => pos (e x) i)
      (y := fun x => pos (e x) j) hd (hb i) (hb j) ho
    filter_upwards [hd'] with x hx
    exact ⟨fun h' => (hg h').elim, fun _ => hx⟩

private theorem proj_all {α : Type*} {l : Filter α} {P : α → ℕ → ℕ → Prop}
    (h : ∀ i j : ℕ, i + 1 < j → j < 10 → ∀ᶠ x in l, P x i j) :
    ∀ᶠ x in l, ∀ i j : ℕ, i + 1 < j → j < 10 → P x i j := by
  have he : ∀ᶠ x in l, ∀ i j : Fin 10, i.val + 1 < j.val → P x i j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i.val + 1 < j.val
    · exact (h i j hij j.isLt).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => (hij h').elim
  filter_upwards [he] with x hx
  intro i j hij hj
  exact hx ⟨i, by omega⟩ ⟨j, hj⟩ hij

/-- On the whole closed height box the fourteen projected crossings are
actual intersections if and only if their volumes vanish. -/
theorem proj_cross {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z : Fin 8 → ℝ, ‖z‖ ≤ 10 → ∀ i j : ℕ,
      i + 1 < j → j < 10 → (j - i = 4 ∨ j - i = 5 ∨ j - i = 8 ∨ j - i = 9) →
        (sep (bond (cos0 p) t z) i j ↔ vol (bond (cos0 p) t z) i j ≠ 0) := by
  have hc := isCompact_closedBall (0 : Fin 8 → ℝ) 10
  suffices he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ closedBall (0 : Fin 8 → ℝ) 10,
      ∀ i j : ℕ, i + 1 < j → j < 10 → crossGap (j - i) →
        (sep (bond (cos0 p) t z) i j ↔ vol (bond (cos0 p) t z) i j ≠ 0) from
    he.mono fun _ hx z hz => hx z (by simpa [mem_closedBall] using hz)
  apply hc.eventually_forall_of_forall_eventually
  intro z _
  apply proj_all
  intro i j h hj
  exact (proj_pair hp hl hu z h hj).mono fun _ hx => hx.1

/-- All other links separate at the start, by a nonzero leading determinant
on six extra crossings and by disjoint projections on the remaining pairs. -/
theorem proj_start {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → ∀ i j : ℕ, i + 1 < j → j < 10 →
      (∀ a : Fin 8, i = left a → j ≠ right a) →
        sep (bond (cos0 p) t (start p t)) i j := by
  have hz : ContinuousAt (start p) 0 := by unfold start; fun_prop
  have hc : Tendsto (fun t => (t, start p t)) (𝓝 0) (𝓝 (0, start p 0)) :=
    tendsto_id.prodMk_nhds hz.tendsto
  suffices he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : ℕ, i + 1 < j → j < 10 → 0 < t →
      (∀ a : Fin 8, i = left a → j ≠ right a) → sep (bond (cos0 p) t (start p t)) i j from
    he.mono fun _ he' ht i j h hj => he' i j h hj ht
  apply proj_all
  intro i j h hj
  have he := hc.eventually (proj_pair hp hl hu (start p 0) h hj)
  by_cases hg : crossGap (j - i)
  · by_cases ha : ∀ a : Fin 8, i = left a → j ≠ right a
    · have ha' : actual (cos0 p) 0 (start p 0) i j ≠ 0 := by
        rw [actual_zero]
        exact lead_start_ne hp hl hu hj hg ha
      have hne := ((actual_cont (cos0 p) (start p 0) i j).tendsto.comp hc).eventually_ne ha'
      filter_upwards [he, hne] with t hx hn
      intro ht _
      apply (hx.1 hg).mpr
      have hs := coeff_sine_pos hl hu
      change vol (bond (cos0 p) t (start p t)) i j ≠ 0
      rw [vol_eq (Real.sqrt_pos.mp hs) t (start p t) i j (by omega)]
      exact mul_ne_zero (mul_ne_zero ht.ne' hs.ne') hn
    · exact Eventually.of_forall fun _ _ hb => (ha hb).elim
  · exact he.mono fun _ hx _ _ => hx.2 hg

end
end LockChain

/-! First variation on a multiple of the null direction. -/

open LockTurn LockAlg
namespace LockChain
noncomputable section

/-- Real part of the variation of adjacent horizontal rotation. -/
private def rateX (p t : ℝ) : ℕ → ℝ
  | 0 => (-1)
  | 1 => (-1)
  | 2 => (-1) + ((-2 * p ^ 2 + p + 3) / 2) * t ^ 2
  | 3 => (-1) + ((3 - 2 * p ^ 2) / 2) * t ^ 2
  | 4 => (-1) + ((7 * p ^ 2 - 7 * p) / 2) * t ^ 2
  | 5 => (-1) + ((13 * p ^ 2 - 2 * p - 19) / 2) * t ^ 2
  | 6 => (-1) + (-12 * p ^ 2 + 16 * p) * t ^ 2
  | 7 => (-1) + ((-67 * p ^ 2 + 26 * p + 84) / 2) * t ^ 2
  | 8 => (-1) + ((27 * p ^ 2 - 106 * p + 93) / 2) * t ^ 2
  | _ => 0

/-- Imaginary part divided by the turn sine. -/
private def rateY (p t : ℝ) : ℕ → ℝ
  | 0 => ((-22 * p ^ 2 + 26 * p + 8) / 23)
  | 1 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + ((-12 * p ^ 2 + 10 * p - 4) / 23) * t ^ 2
  | 2 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + ((28 * p ^ 2 - 8 * p - 29) / 23) * t ^ 2
  | 3 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + ((-41 * p ^ 2 + 15 * p + 40) / 23) * t ^ 2
  | 4 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + ((-52 * p ^ 2 - 41 * p + 136) / 23) * t ^ 2
  | 5 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + (10 * p ^ 2 - 9 * p - 5) * t ^ 2
  | 6 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + ((224 * p ^ 2 + 120 * p - 554) / 23) * t ^ 2
  | 7 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + ((-869 * p ^ 2 + 958 * p + 247) / 23) * t ^ 2
  | 8 => ((-22 * p ^ 2 + 26 * p + 8) / 23) + ((-1898 * p ^ 2 + 493 * p + 2687) / 23) * t ^ 2
  | _ => 0

/-- First coordinate of each bond variation. -/
private def driftX (p t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => (-1)
  | 2 => (2 - 2 * p) + ((1) / 2) * t ^ 2
  | 3 => (-3 * p ^ 2 + 6 * p) + ((3 * p ^ 2 - 3 * p - 2) / 2) * t ^ 2
  | 4 => (12 * p ^ 2 - 8 * p - 8) + (-3 * p ^ 2 + 2 * p + 2) * t ^ 2
  | 5 => (-20 * p ^ 2 + 5 * p + 25) + (4 * p ^ 2 - p - 5) * t ^ 2
  | 6 => (12 * p ^ 2 + 12 * p - 42) + ((-6 * p ^ 2 - 2 * p + 17) / 2) * t ^ 2
  | 7 => (28 * p ^ 2 - 56 * p + 28) + ((3 * p ^ 2 + 12 * p - 23) / 2) * t ^ 2
  | 8 => (-112 * p ^ 2 + 112 * p + 56) + ((21 * p ^ 2 - 36 * p + 5) / 2) * t ^ 2
  | 9 => (216 * p ^ 2 - 117 * p - 225) + ((-92 * p ^ 2 + 77 * p + 60) / 2) * t ^ 2
  | _ => 0

/-- Second coordinate of each bond variation divided by the sine. -/
private def driftY (p t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => ((-22 * p ^ 2 + 26 * p + 8) / 23)
  | 2 => ((48 * p ^ 2 - 40 * p - 76) / 23) + ((11 * p ^ 2 - 13 * p - 4) / 23) * t ^ 2
  | 3 => ((-66 * p ^ 2 - 60 * p + 162) / 23) + ((16 * p ^ 2 + 25 * p - 56) / 23) * t ^ 2
  | 4 => ((-88 * p ^ 2 + 288 * p - 152) / 23) + ((-2 * p ^ 2 - 52 * p + 76) / 23) * t ^ 2
  | 5 => ((580 * p ^ 2 - 560 * p - 190) / 23) + ((-100 * p ^ 2 + 114 * p - 18) / 23) * t ^ 2
  | 6 => ((-1236 * p ^ 2 + 708 * p + 1152) / 23) + ((245 * p ^ 2 - 185 * p - 156) / 23) * t ^ 2
  | 7 => ((1456 * p ^ 2 - 140 * p - 2520) / 23) + ((-428 * p ^ 2 + 257 * p + 463) / 23) * t ^ 2
  | 8 => ((-176 * p ^ 2 - 2000 * p + 3008) / 23) + ((428 * p ^ 2 + 19 * p - 785) / 23) * t ^ 2
  | 9 => ((-3924 * p ^ 2 + 5616 * p - 342) / 23) + ((71 * p ^ 2 - 937 * p + 1051) / 23) * t ^ 2
  | _ => 0

/-- Critical heights in the indexing of all ten edges. -/
private def heightV (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => p ^ 2 - 2
  | 4 => -p ^ 2 - p + 2
  | 5 => -p ^ 2 + 3 * p - 1
  | 6 => 4 * p ^ 2 - 4 * p - 2
  | 7 => -6 * p ^ 2 + 3 * p + 7
  | 8 => 5 * p ^ 2 + p - 11
  | 9 => p ^ 2 - 9 * p + 10
  | _ => 0

variable {p : ℝ}

private lemma ht_v (p t : ℝ) (i : ℕ) :
    ht (t • v p) i = t * heightV p i := by
  by_cases hi : i < 10
  · interval_cases i
    · exact (mul_zero t).symm
    · exact (mul_zero t).symm
    all_goals rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    rw [Nat.add_comm, ht, dif_neg (by omega)]
    exact (mul_zero t).symm

private lemma rateX_eq (hp : p ^ 3 = p + 1) (t : ℝ) (i : ℕ) (hi : i < 9) :
    cos0 p * (t * heightV p i) ^ 2 - (1 + t * heightV p i * (t * heightV p (i + 1))) =
      rateX p t i := by
  interval_cases i <;> simp only [heightV, cos0, rateX]
  · ring
  · ring
  · ring
  · linear_combination (((p ^ 2 + p - 1) / 2) * t ^ 2) * hp
  · linear_combination (((p ^ 2 - p) / 2) * t ^ 2) * hp
  · linear_combination (((p ^ 2 + p - 14) / 2) * t ^ 2) * hp
  · linear_combination ((8 * p ^ 2 - 12) * t ^ 2) * hp
  · linear_combination (((36 * p ^ 2 - 12 * p - 21) / 2) * t ^ 2) * hp
  · linear_combination (((25 * p ^ 2 - 25 * p - 6) / 2) * t ^ 2) * hp

private lemma rateY_eq (hp : p ^ 3 = p + 1) (t : ℝ) (i : ℕ) (hi : i < 9) :
    2 * cos0 p * (1 + t * heightV p i * (t * heightV p (i + 1))) -
      (t * heightV p i) ^ 2 - (t * heightV p (i + 1)) ^ 2 =
      2 * (1 - cos0 p ^ 2) * (rateY p t i - (t * heightV p i) ^ 2) := by
  interval_cases i <;> simp only [heightV, cos0, rateY]
  · linear_combination (((35 - 11 * p) / 23)) * hp
  · linear_combination (((35 - 11 * p) / 23) + ((17 - 6 * p) / 23) * t ^ 2) * hp
  · linear_combination (((35 - 11 * p) / 23) + ((-9 * p - 9) / 23) * t ^ 2) * hp
  · linear_combination (((35 - 11 * p) / 23) + ((-23 * p ^ 3 + 5 * p + 28) / 46) * t ^ 2) * hp
  · linear_combination
      (((35 - 11 * p) / 23) +
        ((-23 * p ^ 3 + 46 * p ^ 2 - 75 * p + 270) / 46) * t ^ 2) * hp
  · linear_combination (((35 - 11 * p) / 23) + ((-p ^ 3 - 5 * p - 4) / 2) * t ^ 2) * hp
  · linear_combination
      (((35 - 11 * p) / 23) +
        ((-184 * p ^ 3 + 184 * p ^ 2 - 72 * p - 72) / 23) * t ^ 2) * hp
  · linear_combination
      (((35 - 11 * p) / 23) +
        ((-414 * p ^ 3 + 552 * p ^ 2 - 78 * p + 819) / 23) * t ^ 2) * hp
  · linear_combination
      (((35 - 11 * p) / 23) +
        ((-575 * p ^ 3 + 1150 * p ^ 2 - 1231 * p + 4818) / 46) * t ^ 2) * hp

private lemma driftX_eq (hp : p ^ 3 = p + 1) (t : ℝ) (i : ℕ) (hi : i < 9) :
    cos0 p * driftX p t i - (1 - cos0 p ^ 2) * driftY p t i +
      rateX p t i * flatX p i - (1 - cos0 p ^ 2) * rateY p t i * flatY p i =
      driftX p t (i + 1) := by
  interval_cases i <;> simp only [cos0, driftX, driftY, rateX, rateY, flatX, flatY]
  · ring
  · linear_combination (((35 - 11 * p) / 23) + ((17 - 6 * p) / 46) * t ^ 2) * hp
  · linear_combination
      (((-11 * p ^ 2 + 70 * p - 103) / 46) +
        ((28 * p ^ 2 - 127 * p + 75) / 92) * t ^ 2) * hp
  · linear_combination
      (((-11 * p ^ 3 + 57 * p ^ 2 - 103 * p - 56) / 46) +
        ((-41 * p ^ 3 + 179 * p ^ 2 + 52 * p - 237) / 92) * t ^ 2) * hp
  · linear_combination
      (((33 * p ^ 3 - 127 * p ^ 2 + 4 * p + 647) / 46) +
        ((156 * p ^ 3 - 293 * p ^ 2 - 463 * p + 676) / 92) * t ^ 2) * hp
  · linear_combination
      (((-44 * p ^ 3 + 151 * p ^ 2 + 310 * p - 1587) / 46) +
        ((460 * p ^ 3 - 1449 * p ^ 2 - 464 * p + 2204) / 46) * t ^ 2) * hp
  · linear_combination
      (((22 * p ^ 3 - 48 * p ^ 2 - 765 * p + 2157) / 46) +
        ((-448 * p ^ 3 + 208 * p ^ 2 + 9369 * p - 12769) / 92) * t ^ 2) * hp
  · linear_combination
      (((22 * p ^ 3 - 114 * p ^ 2 + 526 * p - 465) / 23) +
        ((1738 * p ^ 3 - 8868 * p ^ 2 - 158 * p + 12587) / 46) * t ^ 2) * hp
  · linear_combination
      (((-154 * p ^ 3 + 644 * p ^ 2 - 501 * p - 3967) / 46) +
        ((-13286 * p ^ 3 + 43309 * p ^ 2 + 9103 * p - 58969) / 46) * t ^ 2) * hp

private lemma driftY_eq (hp : p ^ 3 = p + 1) (t : ℝ) (i : ℕ) (hi : i < 9) :
    driftX p t i + cos0 p * driftY p t i +
      rateY p t i * flatX p i + rateX p t i * flatY p i = driftY p t (i + 1) := by
  interval_cases i <;> simp only [cos0, driftX, driftY, rateX, rateY, flatX, flatY]
  · ring
  · linear_combination ((-22 / 23) + (-6 / 23) * t ^ 2) * hp
  · linear_combination (((59 - 11 * p) / 23) + ((28 * p - 99) / 46) * t ^ 2) * hp
  · linear_combination (((33 * p - 83) / 23) + ((77 * p + 22) / 46) * t ^ 2) * hp
  · linear_combination (((-33 * p - 16) / 23) + ((628 - 639 * p) / 46) * t ^ 2) * hp
  · linear_combination (((347 - 11 * p) / 23) + ((713 * p - 855) / 23) * t ^ 2) * hp
  · linear_combination (((88 * p - 821) / 23) + ((933 - 688 * p) / 46) * t ^ 2) * hp
  · linear_combination (((1068 - 176 * p) / 23) + ((5304 - 3870 * p) / 23) * t ^ 2) * hp
  · linear_combination (((220 * p - 403) / 23) + ((23327 * p - 30874) / 23) * t ^ 2) * hp

private lemma yRate_zero {c a b y : ℝ}
    (hy : 2 * c * (1 + a * b) - a ^ 2 - b ^ 2 =
      2 * (1 - c ^ 2) * (y - a ^ 2)) : yRate c 0 a b = sine c * y := by
  simp only [yRate, areaRate, delta_exact, deltaRate, radiusSq, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero, add_zero, div_one]
  change (2 * c * (1 + a * b) - a ^ 2 - b ^ 2) / (sine c + sine c) + sine c * a ^ 2 = _
  by_cases h : sine c = 0
  · simp [h]
  have hs : 0 < sine c := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
  have he : sine c ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (Real.sqrt_pos.mp hs).le
  rw [hy, ← he]
  field_simp
  ring

/-- The two projected coordinates along the kernel line at zero scale. -/
private lemma drift_lookup (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (t : ℝ) (i : ℕ) (hi : i < 10) :
    change (cos0 p) 0 (t • v p) i = (driftX p t i, sine (cos0 p) * driftY p t i) := by
  unfold change
  induction i with
  | zero => simp [drift, driftX, driftY]
  | succ i ih =>
    have h := coeff_sine_pos hl hu
    have hs : sine (cos0 p) ^ 2 = 1 - cos0 p ^ 2 := Real.sq_sqrt (Real.sqrt_pos.mp h).le
    have hx : xRate (cos0 p) 0 (t * heightV p i) (t * heightV p (i + 1)) = rateX p t i := by
      simpa [xRate, radiusSq] using rateX_eq hp t i (by omega)
    have hy := yRate_zero (rateY_eq hp t i (by omega))
    rw [drift, ih (by omega), flat_lookup hp hl hu i (by omega),
      ht_v p t i, ht_v p t (i + 1)]
    simp only [hx, hy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, add_zero, Prod.mk.injEq,
      ← show sine (cos0 p) = Real.sqrt (1 - cos0 p ^ 2) from rfl]
    constructor
    · rw [← driftX_eq hp t i (by omega)]
      linear_combination -(driftY p t i + rateY p t i * flatY p i) * hs
    · rw [← driftY_eq hp t i (by omega)]
      ring

/-- Cumulative first-coordinate variation. -/
private def prefixDX (p t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => (-1)
  | 3 => (1 - 2 * p) + ((1) / 2) * t ^ 2
  | 4 => (-3 * p ^ 2 + 4 * p + 1) + ((3 * p ^ 2 - 3 * p - 1) / 2) * t ^ 2
  | 5 => (9 * p ^ 2 - 4 * p - 7) + ((-3 * p ^ 2 + p + 3) / 2) * t ^ 2
  | 6 => (-11 * p ^ 2 + p + 18) + ((5 * p ^ 2 - p - 7) / 2) * t ^ 2
  | 7 => (p ^ 2 + 13 * p - 24) + ((-p ^ 2 - 3 * p + 10) / 2) * t ^ 2
  | 8 => (29 * p ^ 2 - 43 * p + 4) + ((2 * p ^ 2 + 9 * p - 13) / 2) * t ^ 2
  | 9 => (-83 * p ^ 2 + 69 * p + 60) + ((23 * p ^ 2 - 27 * p - 8) / 2) * t ^ 2
  | _ => 0

/-- Cumulative second-coordinate variation divided by the sine. -/
private def prefixDY (p t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => ((-22 * p ^ 2 + 26 * p + 8) / 23)
  | 3 => ((26 * p ^ 2 - 14 * p - 68) / 23) + ((11 * p ^ 2 - 13 * p - 4) / 23) * t ^ 2
  | 4 => ((-40 * p ^ 2 - 74 * p + 94) / 23) + ((27 * p ^ 2 + 12 * p - 60) / 23) * t ^ 2
  | 5 => ((-128 * p ^ 2 + 214 * p - 58) / 23) + ((25 * p ^ 2 - 40 * p + 16) / 23) * t ^ 2
  | 6 => ((452 * p ^ 2 - 346 * p - 248) / 23) + ((-75 * p ^ 2 + 74 * p - 2) / 23) * t ^ 2
  | 7 => ((-784 * p ^ 2 + 362 * p + 904) / 23) + ((170 * p ^ 2 - 111 * p - 158) / 23) * t ^ 2
  | 8 => ((672 * p ^ 2 + 222 * p - 1616) / 23) + ((-258 * p ^ 2 + 146 * p + 305) / 23) * t ^ 2
  | 9 => ((496 * p ^ 2 - 1778 * p + 1392) / 23) + ((170 * p ^ 2 + 165 * p - 480) / 23) * t ^ 2
  | _ => 0

/-- Cumulative heights on the critical direction. -/
private def prefixH (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => p ^ 2 - 1
  | 5 => 1 - p
  | 6 => -p ^ 2 + 2 * p
  | 7 => 3 * p ^ 2 - 2 * p - 2
  | 8 => -3 * p ^ 2 + p + 5
  | 9 => 2 * p ^ 2 + 2 * p - 6
  | _ => 0

private lemma prefixDX_step (p t : ℝ) (i : ℕ) (hi : i < 9) :
    prefixDX p t i + driftX p t i = prefixDX p t (i + 1) := by
  interval_cases i <;> simp only [prefixDX, driftX] <;> ring

private lemma prefixDY_step (p t : ℝ) (i : ℕ) (hi : i < 9) :
    prefixDY p t i + driftY p t i = prefixDY p t (i + 1) := by
  interval_cases i <;> simp only [prefixDY, driftY] <;> ring

private lemma prefixH_step (p : ℝ) (i : ℕ) (hi : i < 9) :
    prefixH p i + heightV p i = prefixH p (i + 1) := by
  interval_cases i <;> simp only [prefixH, heightV] <;> ring

private def pairEdge (p t : ℝ) (i : ℕ) :=
  ((flatX p i, flatY p i), (driftX p t i, driftY p t i))

private def pairVertex (p t : ℝ) (i : ℕ) :=
  ((sumX p i, sumY p i), (prefixDX p t i, prefixDY p t i))

private lemma pair_prefix (p t : ℝ) (i : ℕ) (hi : i < 10) :
    ∑ k ∈ Finset.range i, pairEdge p t k = pairVertex p t i := by
  apply Prod.ext
  · simp only [Prod.fst_sum, pairEdge, pairVertex]
    exact flat_prefix p i hi.le
  · simp only [Prod.snd_sum, pairEdge, pairVertex]
    induction i with
    | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
    | succ i ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      exact Prod.ext (prefixDX_step p t i (by omega)) (prefixDY_step p t i (by omega))

private lemma height_prefix (p : ℝ) (i : ℕ) (hi : i < 10) :
    ∑ k ∈ Finset.range i, heightV p k = prefixH p i := by
  induction i with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
  | succ i ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    exact prefixH_step p i (by omega)

private def pairWedge (a b : (ℝ × ℝ) × (ℝ × ℝ)) :=
  a.2.1 * b.1.2 - a.2.2 * b.1.1 + (a.1.1 * b.2.2 - a.1.2 * b.2.1)

private lemma pairWedge_sum (s : Finset ℕ) (e : ℕ → (ℝ × ℝ) × (ℝ × ℝ))
    (a : (ℝ × ℝ) × (ℝ × ℝ)) :
    (∑ k ∈ s, pairWedge a (e k)) = pairWedge a (∑ k ∈ s, e k) ∧
    (∑ k ∈ s, pairWedge (e k) a) = pairWedge (∑ k ∈ s, e k) a := by
  simp only [pairWedge, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, and_self]

private lemma pairWedge_det (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (t : ℝ) {i j : ℕ} (hi : i < 10) (hj : j < 10) :
    det (cos0 p) (change (cos0 p) 0 (t • v p) i) (flat (cos0 p) j) +
    det (cos0 p) (flat (cos0 p) i) (change (cos0 p) 0 (t • v p) j) =
      pairWedge (pairEdge p t i) (pairEdge p t j) := by
  have hs := coeff_sine_pos hl hu
  rw [flat_lookup hp hl hu i hi, flat_lookup hp hl hu j hj,
    drift_lookup hp hl hu t i hi, drift_lookup hp hl hu t j hj]
  simp only [det, pairWedge, pairEdge]
  field_simp

/-- The three area terms in a crossing variation, using the prefix sums. -/
private def amplitude (p t : ℝ) (i j : ℕ) :=
  let x := pairVertex p t j - pairVertex p t i
  t * heightV p i * pairWedge (pairEdge p t j) x +
  t * heightV p j * pairWedge x (pairEdge p t i) +
  t * (prefixH p j - prefixH p i) * pairWedge (pairEdge p t i) (pairEdge p t j)

private lemma primary_range (a : Fin 8) : left a ≤ right a ∧ right a < 10 := by
  fin_cases a <;> decide

private lemma corr_amplitude (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (t : ℝ) (a : Fin 8) :
    corr (cos0 p) 0 (t • v p) a = amplitude p t (left a) (right a) := by
  obtain ⟨h, hr⟩ := primary_range a
  have hf := h.trans_lt hr
  unfold corr row
  calc
    _ = ∑ k ∈ Finset.Ico (left a) (right a),
          (t * heightV p (left a) * pairWedge (pairEdge p t (right a)) (pairEdge p t k) +
           t * heightV p (right a) * pairWedge (pairEdge p t k) (pairEdge p t (left a)) +
           t * heightV p k * pairWedge (pairEdge p t (left a)) (pairEdge p t (right a))) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := (Finset.mem_Ico.mp hk).2.trans hr
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero,
        ht_v, pairWedge_det hp hl hu t hf hr,
        pairWedge_det hp hl hu t hr hk', pairWedge_det hp hl hu t hk' hf]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum, (pairWedge_sum _ _ _).1, (pairWedge_sum _ _ _).2,
        Finset.sum_Ico_eq_sub _ h, Finset.sum_Ico_eq_sub _ h,
        pair_prefix p t _ hf, pair_prefix p t _ hr, height_prefix p _ hf, height_prefix p _ hr]
      rfl

private lemma amplitude_04 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 0 4 = t ^ 3 * C p 0 - t * D p 0 := by
  change amplitude p t 0 4 = t ^ 3 * ((31 - 20 * p + p ^ 2) / 23) -
    t * (4 * p ^ 2 - 6)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination (((174 - 128 * p) / 23) * t + ((25 * p - 13) / 23) * t ^ 3) * hp

private lemma amplitude_05 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 0 5 = t ^ 3 * C p 1 - t * D p 1 := by
  change amplitude p t 0 5 = t ^ 3 * ((-17 + 54 * p - 28 * p ^ 2) / 23) -
    t * (-8 * p ^ 2 + 4 * p + 10)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination (((18 - 128 * p) / 23) * t + ((25 * p - 15) / 23) * t ^ 3) * hp

private lemma amplitude_19 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 1 9 = t ^ 3 * C p 2 - t * D p 2 := by
  change amplitude p t 1 9 = t ^ 3 * ((1830 + 94 * p - 1111 * p ^ 2) / 23) -
    t * (46 * p ^ 2 - 74 * p + 18)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination
      (((308 * p ^ 3 - 4965 * p ^ 2 - 1021 * p + 9222) / 23) * t +
        ((-14 * p ^ 2 + 2211 * p - 2143) / 23) * t ^ 3) * hp

private lemma amplitude_27 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 2 7 = t ^ 3 * C p 3 - t * D p 3 := by
  change amplitude p t 2 7 = t ^ 3 * ((144 + 123 * p - 166 * p ^ 2) / 23) -
    t * (8 * p ^ 2 - 14 * p + 6)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination
      (((-390 * p ^ 3 - 109 * p ^ 2 + 1062 * p - 161) / 23) * t +
        ((-396 * p ^ 3 + 1286 * p ^ 2 - 1757 * p + 1135) / 46) * t ^ 3) * hp

private lemma amplitude_37 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 3 7 = t ^ 3 * C p 4 - t * D p 4 := by
  change amplitude p t 3 7 = t ^ 3 * ((53 - 98 * p + 44 * p ^ 2) / 23) -
    t * (12 * p ^ 2 - 10 * p - 8)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination
      (((-1598 * p ^ 3 + 3953 * p ^ 2 - 315 * p - 2792) / 23) * t +
        ((-547 * p ^ 3 + 521 * p ^ 2 + 2111 * p - 2449) / 46) * t ^ 3) * hp

private lemma amplitude_38 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 3 8 = t ^ 3 * C p 5 - t * D p 5 := by
  change amplitude p t 3 8 = t ^ 3 * (4 + 7 * p - 8 * p ^ 2) -
    t * (-26 * p ^ 2 + 26 * p + 10)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination
      (((-3029 * p ^ 3 + 9237 * p ^ 2 - 2792 * p - 6096) / 23) * t +
        ((-1310 * p ^ 3 + 61 * p ^ 2 + 6037 * p - 4503) / 46) * t ^ 3) * hp

private lemma amplitude_48 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 4 8 = t ^ 3 * C p 6 - t * D p 6 := by
  change amplitude p t 4 8 = t ^ 3 * ((-7 - 40 * p + 48 * p ^ 2) / 23) -
    t * (-16 * p ^ 2 + 6 * p + 22)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination
      (((11400 * p ^ 3 - 19295 * p ^ 2 - 5247 * p + 13999) / 23) * t +
        ((-465 * p ^ 3 + 3145 * p ^ 2 - 3910 * p + 1143) / 46) * t ^ 3) * hp

private lemma amplitude_59 (hp : p ^ 3 = p + 1) (t : ℝ) :
    amplitude p t 5 9 = t ^ 3 * C p 7 - t * D p 7 := by
  change amplitude p t 5 9 = t ^ 3 * ((-450 - 94 * p + 329 * p ^ 2) / 23) -
    t * (12 * p ^ 2 + 6 * p - 30)
  simp only [amplitude, pairVertex, pairEdge, pairWedge, Prod.fst_sub, Prod.snd_sub, heightV,
    prefixH, flatX, flatY, driftX, driftY, sumX, sumY, prefixDX, prefixDY]
  linear_combination
      (((-23312 * p ^ 3 + 13296 * p ^ 2 + 54502 * p - 41304) / 23) * t +
        ((20131 * p ^ 3 - 47469 * p ^ 2 + 14815 * p + 15749) / 46) * t ^ 3) * hp

/-- Exact relation between the zero-scale correction and the coefficient tables. -/
theorem corr_CD (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (t : ℝ) (a : Fin 8) :
    corr (cos0 p) 0 (t • v p) a = t ^ 3 * C p a - t * D p a := by
  rw [corr_amplitude hp hl hu t a]
  fin_cases a
  · exact amplitude_04 hp t
  · exact amplitude_05 hp t
  · exact amplitude_19 hp t
  · exact amplitude_27 hp t
  · exact amplitude_37 hp t
  · exact amplitude_38 hp t
  · exact amplitude_48 hp t
  · exact amplitude_59 hp t

/-- Geometric first variations agree with the eight algebraic rows. -/
theorem lead_A (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (z : Fin 8 → ℝ) (a : Fin 8) :
    lead (cos0 p) z (left a) (right a) = A p z a := by
  obtain ⟨h, hr⟩ := primary_range a
  rw [lead_gap hp hl hu z h hr, Finset.sum_Ico_eq_sub _ h]
  fin_cases a <;> norm_num [Finset.sum_range_succ, left, right, flatY, sumY, A, ht] <;> ring!

/-- First variation of the crossing that selects the orientation of the kernel line. -/
theorem lead_d15 (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (z : Fin 8 → ℝ) : lead (cos0 p) z 1 5 = d15 p z := by
  rw [lead_gap hp hl hu z (by decide : 1 ≤ 5) (by decide),
    Finset.sum_Ico_eq_sub _ (by decide : 1 ≤ 5)]
  norm_num [Finset.sum_range_succ, flatY, sumY, d15, ht]
  ring!

end
end LockChain

/-! Reconstructing a chain of vertices from a list of bonds and conversely. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


open LockFrame

abbrev Chain := Fin 11 → E3

def space (d : ℝ) :=
  configurations (fun _ : Fin 10 => (1 : ℝ)) (fun _ => Real.arccos (-d))

def pathOf (e : ℕ → E3) : Chain := fun i => pos e i.val

def pt (x : Chain) (i : ℕ) : E3 := x ⟨min i 10, by omega⟩

def raw (x : Chain) (i : ℕ) := pt x (i + 1) - pt x i

def Legal (d : ℝ) (e : ℕ → E3) :=
  (∀ i < 10, ⟪e i, e i⟫ = 1) ∧
  (∀ i < 9, ⟪e i, e (i + 1)⟫ = d) ∧
  ∀ i j, i + 1 < j → j < 10 → sep e i j

theorem path_mem {d : ℝ} (hl : 0 < d) (hu : d < 1)
    {e : ℕ → E3} (he : Legal d e) : pathOf e ∈ space d := by
  apply (LockLink.config_iff hl hu _).mpr
  have h (i : Fin 10) : pathOf e i.succ = pos e i + e i :=
    Finset.sum_range_succ _ _
  have hr (i : Fin 10) : pathOf e i.succ - pathOf e i.castSucc = e i := by
    rw [h]
    exact add_sub_cancel_left _ _
  refine ⟨fun i => ?_, fun i j hj => ?_, fun i j hj => ?_⟩
  · rw [hr]
    have hi := he.1 i i.isLt
    rw [real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (e i)]
  · rw [hr, hr, hj]
    exact he.2.1 i (by omega)
  · unfold edge
    rw [h, h]
    exact he.2.2 i j hj j.isLt

theorem raw_eq (x : Chain) (i : Fin 10) : raw x i = x i.succ - x i.castSucc := by
  simp only [raw, pt, min_eq_left (show i.val + 1 ≤ 10 by omega),
    min_eq_left (show i.val ≤ 10 by omega)]
  rfl

theorem raw_path (e : ℕ → E3) (i : ℕ) (hi : i < 10) : raw (pathOf e) i = e i := by
  rw [raw_eq (pathOf e) ⟨i, hi⟩]
  change (∑ k ∈ Finset.range (i + 1), e k) - (∑ k ∈ Finset.range i, e k) = e i
  rw [Finset.sum_range_succ, add_sub_cancel_left]

def view (d : ℝ) (x : Chain) (i : ℕ) : E3 :=
  let a := raw x 0
  coords a (second d (sine d) a (raw x 1)) (raw x i)

theorem view_cont (d : ℝ) : Continuous (view d) := by
  have hc (i : ℕ) : Continuous (fun x => raw x i) := by unfold raw pt; fun_prop
  apply continuous_pi
  intro i
  have hb : Continuous (fun x => second d (sine d) (raw x 0) (raw x 1)) := by
    unfold second
    fun_prop
  exact coords_continuous (hc 0) hb (hc i)

theorem view_sep {d : ℝ} {x : Chain} (L : E3 ≃ₗᵢ[ℝ] E3)
    (hL : ∀ i, view d x i = L (raw x i)) (i j : Fin 10)
    (hd : Disjoint (edge x i) (edge x j)) : sep (view d x) i j := by
  have hp (k : Fin 10) : pos (view d x) k = L (x k.castSucc - pt x 0) := by
    unfold pos
    simp only [hL, ← map_sum, raw, Finset.sum_range_sub]
    simp only [pt, min_eq_left (show k.val ≤ 10 by omega)]
    rfl
  simp only [edge, segment_eq_image'] at hd
  simp only [sep, segment_eq_image', add_sub_cancel_left]
  apply Set.disjoint_image_image
  intro s hs t ht h
  rw [hp, hp, hL, hL, raw_eq, raw_eq, ← map_smul, ← map_smul, ← map_add, ← map_add] at h
  have he := L.injective h
  apply Set.disjoint_left.mp hd ⟨s, hs, rfl⟩
  refine ⟨t, ht, ?_⟩
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub] at he
  exact (sub_left_inj.mp he).symm

def Aligned (d : ℝ) (e : ℕ → E3) :=
  e 0 = !₂[(1 : ℝ), 0, 0] ∧ e 1 = !₂[d, sine d, 0]

theorem sine_pos {d : ℝ} (hl : 0 < d) (hu : d < 1) : 0 < sine d :=
  Real.sqrt_pos.mpr (by nlinarith)

theorem sine_sq {d : ℝ} (hl : 0 < d) (hu : d < 1) : sine d ^ 2 = 1 - d ^ 2 :=
  Real.sq_sqrt (by nlinarith)

theorem view_spec {d : ℝ} (hl : 0 < d) (hu : d < 1) {x : Chain} (hx : x ∈ space d) :
    Legal d (view d x) ∧ Aligned d (view d x) := by
  obtain ⟨hlen, hdot, hsep⟩ := (LockLink.config_iff hl hu x).mp hx
  have hn (i : ℕ) (hi : i < 10) : ⟪raw x i, raw x i⟫ = 1 := by
    rw [raw_eq x ⟨i, hi⟩, real_inner_self_eq_norm_sq, hlen, one_pow]
  have hc (i : ℕ) (hi : i < 9) : ⟪raw x i, raw x (i + 1)⟫ = d := by
    rw [raw_eq x ⟨i, by omega⟩, raw_eq x ⟨i + 1, by omega⟩]
    exact hdot _ _ rfl
  let a := raw x 0
  let b := second d (sine d) a (raw x 1)
  have ha : ⟪a, a⟫ = 1 := hn 0 (by decide)
  obtain ⟨hab, hb, h1⟩ := second_spec ha (hn 1 (by decide)) (hc 0 (by decide))
    (sine_pos hl hu).ne' (sine_sq hl hu)
  change ⟪a, b⟫ = 0 at hab
  change ⟪b, b⟫ = 1 at hb
  change raw x 1 = d • a + sine d • b at h1
  obtain ⟨L, hL⟩ := coords_isometry ha hb hab
  have hm (i : ℕ) : view d x i = L (raw x i) := (hL _).symm
  have ha' : L a = !₂[(1 : ℝ), 0, 0] := by
    rw [hL]
    have hba := (real_inner_comm a b).trans hab
    simp only [coords, ha, hba, (gram ha hb hab).1]
  have hb' : L b = !₂[(0 : ℝ), 1, 0] := by
    rw [hL]
    simp only [coords, hab, hb, (gram ha hb hab).2.1]
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i j hij hj =>
    view_sep L hm ⟨i, by omega⟩ ⟨j, hj⟩ (hsep _ _ hij)⟩, (hm 0).trans ha', ?_⟩
  · rw [hm, L.inner_map_map, hn i hi]
  · rw [hm, hm, L.inner_map_map, hc i hi]
  · rw [hm, h1, map_add, map_smul, map_smul, ha', hb']
    ext k
    fin_cases k <;> simp

end
end LockChain

/-! A positive turn is forced by two consecutive heights and the fixed dot product. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


def Same (e f : ℕ → E3) := ∀ i < 10, e i = f i

theorem pos_same {e f : ℕ → E3} (h : Same e f) (i : ℕ) (hi : i ≤ 10) : pos e i = pos f i := by
  apply Finset.sum_congr rfl
  intro k hk
  exact h k (lt_of_lt_of_le (Finset.mem_range.mp hk) hi)

theorem sep_same {e f : ℕ → E3} (h : Same e f) (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    sep e i j ↔ sep f i j := by
  unfold sep
  rw [pos_same h i hi.le, pos_same h j hj.le, h i hi, h j hj]

theorem vol_same {e f : ℕ → E3} (h : Same e f) (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    vol e i j = vol f i j := by
  unfold vol
  rw [pos_same h i hi.le, pos_same h j hj.le, h i hi, h j hj]

theorem inner_three (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

theorem aligned_view {d : ℝ} (hl : 0 < d) (hu : d < 1)
    {e : ℕ → E3} (ha : Aligned d e) : Same (view d (pathOf e)) e := by
  have h : LockFrame.second d (sine d) (e 0) (e 1) = !₂[(0 : ℝ), 1, 0] := by
    rw [ha.1, ha.2]
    have hs := (sine_pos hl hu).ne'
    ext k
    fin_cases k <;> simp [LockFrame.second, hs]
  intro i hi
  simp only [view, raw_path e i hi, raw_path e 0 (by decide), raw_path e 1 (by decide)]
  rw [h, ha.1]
  have hn : LockFrame.normal !₂[(1 : ℝ), 0, 0] !₂[(0 : ℝ), 1, 0] = !₂[(0 : ℝ), 0, 1] := by
    ext k
    fin_cases k <;> norm_num [LockFrame.normal, crossProduct] <;> rfl
  simp only [LockFrame.coords, hn]
  ext k
  fin_cases k <;> simp [inner_three, Matrix.cons_val]

def heights (t : ℝ) (e : ℕ → E3) (a : Fin 8) := e (a.val + 2) 2 / t

theorem ht_get {t : ℝ} (ht' : t ≠ 0) (z : Fin 8 → ℝ) (c : ℝ) :
    heights t (bond c t z) = z := by
  funext a
  change t * ht z (a.val + 2) / t = z a
  rw [mul_div_cancel_left₀ _ ht']
  unfold ht
  rw [dif_pos (by omega)]
  rfl

theorem height_eq {t d : ℝ} {e : ℕ → E3} (ht' : t ≠ 0) (ha : Aligned d e)
    (i : ℕ) (hi : i < 10) : e i 2 = t * ht (heights t e) i := by
  rcases i with _ | _ | i
  · rw [ha.1]
    simp [ht]
  · rw [ha.2]
    simp [ht]
  · unfold ht
    rw [dif_pos (by omega)]
    exact (mul_div_cancel₀ _ ht').symm

theorem reconstruct {c t : ℝ} {e : ℕ → E3} (ht' : t ≠ 0)
    (he : Legal (c - t ^ 2) e) (ha : Aligned (c - t ^ 2) e)
    (hr : Regular c t (heights t e))
    (ho : ∀ i < 9, 0 ≤ area (e i) (e (i + 1))) :
    Same e (bond c t (heights t e)) := by
  let z := heights t e
  have hh := height_eq ht' ha
  have hr' (i : ℕ) (hi : i < 10) :
      e i 0 ^ 2 + e i 1 ^ 2 = radiusSq t (ht z i) := by
    have hn := he.1 i hi
    rw [inner_three, hh i hi] at hn
    unfold radiusSq z
    linear_combination hn
  have hp (i : ℕ) (hi : i < 10) : (e i 0, e i 1) = planar c t (ht z) i := by
    induction i with
    | zero => rw [ha.1]; rfl
    | succ i ih =>
      have hd : e i 0 * e (i+1) 0 + e i 1 * e (i+1) 1 =
          projDot c t (ht z i) (ht z (i+1)) := by
        have hn := he.2.1 i (by omega)
        rw [inner_three, hh i (by omega), hh (i+1) hi] at hn
        unfold projDot z
        linear_combination hn
      rw [planar, ← ih (by omega)]
      exact unique_next (hr i (by omega)).1 (hr' i (by omega)) (hr' _ hi) hd (ho i (by omega))
  intro i hi
  apply PiLp.ext
  intro j
  fin_cases j
  · exact congrArg Prod.fst (hp i hi)
  · exact congrArg Prod.snd (hp i hi)
  · exact hh i hi

theorem bond_aligned (c t : ℝ) (z : Fin 8 → ℝ) : Aligned (c - t ^ 2) (bond c t z) := by
  simp [Aligned, bond, planar, advance, delta, projDot, radiusSq, ht, sine]

theorem planar_length {c t : ℝ} {z : Fin 8 → ℝ} (hr : Regular c t z)
    (i : ℕ) (hi : i < 10) :
    (planar c t (ht z) i).1 ^ 2 + (planar c t (ht z) i).2 ^ 2 = radiusSq t (ht z i) := by
  induction i with
  | zero => simp [planar, radiusSq, ht]
  | succ i ih =>
    have h := hr i (by omega)
    exact (advance_spec h.1 h.2 (ih (by omega))).1

theorem bond_turn {c t : ℝ} {z : Fin 8 → ℝ} (hr : Regular c t z)
    (i : ℕ) (hi : i < 9) :
    ⟪bond c t z i, bond c t z (i+1)⟫ = c - t ^ 2 ∧
      0 < area (bond c t z i) (bond c t z (i+1)) := by
  have h := hr i hi
  have ha := (advance_spec h.1 h.2 (planar_length hr i (by omega))).2
  refine ⟨?_, ha.2⟩
  rw [inner_three]
  let x := planar c t (ht z)
  change (x i).1 * (x (i+1)).1 + (x i).2 * (x (i+1)).2 +
    t * ht z i * (t * ht z (i+1)) = _
  rw [show (x i).1 * (x (i+1)).1 + (x i).2 * (x (i+1)).2 = _ from ha.1]
  unfold projDot
  ring

theorem bond_legal {c t : ℝ} {z : Fin 8 → ℝ} (hr : Regular c t z)
    (hd : ∀ i j, i + 1 < j → j < 10 → sep (bond c t z) i j) :
    Legal (c - t ^ 2) (bond c t z) := by
  refine ⟨fun i hi => ?_, fun i hi => (bond_turn hr i hi).1, hd⟩
  rw [inner_three]
  let x := planar c t (ht z) i
  change x.1 * x.1 + x.2 * x.2 + t * ht z i * (t * ht z i) = 1
  rw [← sq, ← sq, show x.1 ^ 2 + x.2 ^ 2 = _ from planar_length hr i hi]
  unfold radiusSq
  ring

end
end LockChain

/-! An alternating chain with strictly increasing first coordinate. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


theorem sep_increasing (e : ℕ → E3) (hp : ∀ n, 0 < e n 0)
    (i j : ℕ) (h : i + 1 < j) : sep e i j := by
  have hm : StrictMono (fun n => pos e n 0) := by
    apply strictMono_nat_of_lt_succ
    intro n
    simpa [pos, Finset.sum_range_succ] using hp n
  have hj : pos e i 0 + e i 0 < pos e j 0 := by
    simpa [pos, Finset.sum_range_succ] using hm h
  simp only [sep, segment_eq_image', add_sub_cancel_left]
  apply Set.disjoint_image_image
  intro a ha b hb he
  have hh := congrArg (fun x : E3 => x 0) he
  change pos e i 0 + a * e i 0 = pos e j 0 + b * e j 0 at hh
  nlinarith [mul_nonneg hb.1 (hp j).le, mul_le_mul_of_nonneg_right ha.2 (hp i).le]

def zig (d : ℝ) (i : ℕ) : E3 :=
  if i % 2 = 0 then !₂[(1 : ℝ), 0, 0] else !₂[d, sine d, 0]

theorem zig_aligned (d : ℝ) : Aligned d (zig d) := by
  constructor <;> rfl

theorem zig_legal {d : ℝ} (hl : 0 < d) (hu : d < 1) : Legal d (zig d) := by
  have hp (i : ℕ) : 0 < zig d i 0 := by
    unfold zig
    split <;> simp [hl]
  have hs := sine_sq hl hu
  refine ⟨fun i _ => ?_, fun i _ => ?_, fun i j h _ => sep_increasing _ hp i j h⟩
  · rw [inner_three]
    unfold zig
    split
    · change (1 : ℝ) * 1 + 0 * 0 + 0 * 0 = 1
      norm_num
    · change d * d + sine d * sine d + 0 * 0 = 1
      nlinarith
  · rw [inner_three]
    unfold zig
    by_cases h : i % 2 = 0
    · rw [if_pos h, if_neg (by omega)]
      change (1 : ℝ) * d + 0 * sine d + 0 * 0 = d
      ring
    · rw [if_neg h, if_pos (by omega)]
      change d * 1 + sine d * 0 + 0 * 0 = d
      ring

theorem zig_negative {d : ℝ} (hl : 0 < d) (hu : d < 1) :
    area (zig d 1) (zig d 2) < 0 := by
  change d * 0 - sine d * 1 < 0
  linarith [sine_pos hl hu]

end
end LockChain

/-! The finite tests defining the region of configuration space containing the first chain. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


abbrev Mark := Unit ⊕ Fin 9 ⊕ Fin 8 ⊕ Unit

def test (p t : ℝ) : Mark → (ℕ → E3) → ℝ
  | .inl _ => fun e => 10 - ‖heights t e‖
  | .inr (.inl i) => fun e => area (e i) (e (i.val + 1))
  | .inr (.inr (.inl a)) => fun e => -(u p a * vol e (left a) (right a))
  | .inr (.inr (.inr _)) => fun e => -vol e 1 5

theorem test_cont (p t : ℝ) (m : Mark) : Continuous (test p t m) := by
  have hpos (k : ℕ) : Continuous (fun e => pos e k) := by
    unfold pos
    fun_prop
  have hvol (i j : ℕ) : Continuous (fun e => vol e i j) := by
    unfold vol triple area
    fun_prop
  rcases m with _ | i | a | _
  · have hh : Continuous (heights t) := by
      apply continuous_pi
      intro a
      unfold heights
      fun_prop
    exact continuous_const.sub hh.norm
  · simp only [test, area]
    fun_prop
  · exact (continuous_const.mul (hvol (left a) (right a))).neg
  · exact (hvol 1 5).neg

theorem test_same {p t : ℝ} {e f : ℕ → E3} (h : Same e f) (m : Mark) :
    test p t m e = test p t m f := by
  rcases m with _ | i | a | _
  · have hh : heights t e = heights t f := by
      funext i
      unfold heights
      rw [h _ (by omega)]
    simp only [test, hh]
  · simp only [test, h i (by omega), h (i.val + 1) (by omega)]
  · have hi := indices a
    simp only [test, vol_same h (left a) (right a) (by omega) hi.2.1]
  · simp only [test, vol_same h 1 5 (by decide) (by decide)]

def Active (c t : ℝ) (z : Fin 8 → ℝ) :=
  ∀ i j : ℕ, i + 1 < j → j < 10 →
    (j - i = 4 ∨ j - i = 5 ∨ j - i = 8 ∨ j - i = 9) →
    (sep (bond c t z) i j ↔ vol (bond c t z) i j ≠ 0)

theorem strict_start {p t : ℝ} {z : Fin 8 → ℝ} (ht' : 0 < t) (hz : ‖z‖ < 10)
    (hr : Regular (cos0 p) t z)
    (hu : ∀ i, u p i * vol (bond (cos0 p) t z) (left i) (right i) < 0)
    (hg : vol (bond (cos0 p) t z) 1 5 < 0) :
    ∀ m, 0 < test p t m (bond (cos0 p) t z) := by
  rintro (_ | i | a | _)
  · simpa only [test, ht_get ht'.ne', sub_pos] using hz
  · exact (bond_turn hr _ i.isLt).2
  · exact neg_pos.mpr (hu a)
  · exact neg_pos.mpr hg

def Boundary (p t : ℝ) :=
  ∀ z : Fin 8 → ℝ, ‖z‖ = 10 → vol (bond (cos0 p) t z) 1 5 ≤ 0 →
    ¬ ∀ i, u p i * vol (bond (cos0 p) t z) (left i) (right i) ≤ 0

theorem strict_region {p t : ℝ} (ht' : 0 < t) (hn : ∀ i, u p i ≠ 0)
    (hr : ∀ z, ‖z‖ ≤ 10 → Regular (cos0 p) t z)
    (hc : ∀ z, ‖z‖ ≤ 10 → Active (cos0 p) t z) (hb : Boundary p t)
    {e : ℕ → E3} (he : Legal (cos0 p - t ^ 2) e) (ha : Aligned (cos0 p - t ^ 2) e)
    (hf : ∀ m, 0 ≤ test p t m e) : ∀ m, 0 < test p t m e := by
  let z := heights t e
  have hz : ‖z‖ ≤ 10 := sub_nonneg.mp (hf (.inl ()))
  have hs := reconstruct ht'.ne' he ha (hr z hz) (fun i hi => hf (.inr (.inl ⟨i, hi⟩)))
  have hw (m : Mark) := (hf m).trans_eq (test_same hs m)
  have h₁ : vol (bond (cos0 p) t z) 1 5 ≤ 0 := neg_nonneg.mp (hw (.inr (.inr (.inr ()))))
  have h₂ (i : Fin 8) : u p i * vol (bond (cos0 p) t z) (left i) (right i) ≤ 0 :=
    neg_nonneg.mp (hw (.inr (.inr (.inl i))))
  have hne (i j : ℕ) (hij : i + 1 < j) (hj : j < 10)
      (hg : j - i = 4 ∨ j - i = 5 ∨ j - i = 8 ∨ j - i = 9) :
      vol (bond (cos0 p) t z) i j ≠ 0 :=
    (hc z hz i j hij hj hg).mp ((sep_same hs i j (by omega) hj).mp (he.2.2 i j hij hj))
  intro m
  rw [test_same hs]
  apply strict_start ht' _ (hr z hz) _ _ m
  · exact hz.lt_of_ne (fun h => hb z h h₁ h₂)
  · intro i
    obtain ⟨hi, hj, hg⟩ := indices i
    exact (h₂ i).lt_of_ne (mul_ne_zero (hn i) (hne _ _ hi hj hg))
  · exact h₁.lt_of_ne (hne 1 5 (by decide) (by decide) (by decide))

theorem legal_start {p t : ℝ} {z : Fin 8 → ℝ}
    (hr : Regular (cos0 p) t z) (hc : Active (cos0 p) t z)
    (hu : ∀ i, u p i * vol (bond (cos0 p) t z) (left i) (right i) < 0)
    (ha : ∀ i j, i + 1 < j → j < 10 → (∀ a, i = left a → j ≠ right a) →
      sep (bond (cos0 p) t z) i j) :
    Legal (cos0 p - t ^ 2) (bond (cos0 p) t z) := by
  apply bond_legal hr
  intro i j hi hj
  by_cases h : ∀ a, i = left a → j ≠ right a
  · exact ha _ _ hi hj h
  push Not at h
  obtain ⟨a, rfl, rfl⟩ := h
  apply (hc _ _ hi hj (indices a).2.2).mpr
  exact right_ne_zero_of_mul (hu a).ne

theorem obstruction {p t : ℝ} (ht' : 0 < t) (hl : 0 < cos0 p - t ^ 2)
    (hu : cos0 p - t ^ 2 < 1) (hn : ∀ i, u p i ≠ 0)
    (hr : ∀ z, ‖z‖ ≤ 10 → Regular (cos0 p) t z)
    (hc : ∀ z, ‖z‖ ≤ 10 → Active (cos0 p) t z) (hb : Boundary p t)
    (z : Fin 8 → ℝ) (hf : ∀ m, 0 < test p t m (bond (cos0 p) t z)) :
    ¬ JoinedIn (space (cos0 p - t ^ 2))
      (pathOf (bond (cos0 p) t z)) (pathOf (zig (cos0 p - t ^ 2))) := by
  let d := cos0 p - t ^ 2
  apply LockBarrier.no_path (fun m => test p t m ∘ view d)
  · intro m
    exact (test_cont p t m).comp (view_cont d)
  · intro m
    have h := aligned_view hl hu (bond_aligned (cos0 p) t z)
    exact (hf m).trans_eq (test_same h m).symm
  · intro h
    have hs := aligned_view hl hu (zig_aligned d)
    have hh := (h (.inr (.inl 1))).trans_eq (test_same hs _)
    exact (zig_negative hl hu).not_ge hh.le
  · intro x hx
    obtain ⟨he, ha⟩ := view_spec hl hu hx
    exact strict_region ht' hn hr hc hb he ha

end
end LockChain

/-! Combining the compactness argument with the geometric expansions. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


theorem start_small {p : ℝ} (hl : 1.324 < p) (hu : p < 1.325) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ‖start p t‖ < 10 := by
  have hz : ContinuousAt (start p) 0 := by unfold start; fun_prop
  apply hz.norm.eventually_lt continuousAt_const
  change ‖start p 0‖ < 10
  rw [show start p 0 = (1/10 : ℝ) • v p by simp [start], norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]
  linarith [v_bound hl hu]

theorem angle_small {p : ℝ} (hl : 1.324 < p) (hu : p < 1.325) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < cos0 p - t ^ 2 ∧ cos0 p - t ^ 2 < 1 := by
  have hd : ContinuousAt (fun t : ℝ => cos0 p - t ^ 2) 0 := by fun_prop
  apply Filter.Eventually.and
  · apply continuousAt_const.eventually_lt hd
    simp only [cos0]
    linarith
  · apply hd.eventually_lt continuousAt_const
    simp only [cos0]
    linarith

theorem extra_start {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p)
    (hs : 0 < 1 - cos0 p ^ 2)
    (h15 : ∀ z, lead (cos0 p) z 1 5 = d15 p z) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → vol (bond (cos0 p) t (start p t)) 1 5 < 0 := by
  have hz : ContinuousAt (start p) 0 := by unfold start; fun_prop
  have ht : Tendsto (fun t => (t, start p t)) (𝓝 0) (𝓝 (0, start p 0)) :=
    tendsto_id.prodMk_nhds hz.tendsto
  have h := actual_cont (cos0 p) (start p 0) 1 5
  have ha : actual (cos0 p) 0 (start p 0) 1 5 < 0 := by
    rw [actual_zero, h15, show start p 0 = (1/10 : ℝ) • v p by simp [start],
      d15_smul, d15_v hp]
    linarith
  have he := ht.eventually (h.eventually_lt continuousAt_const ha)
  filter_upwards [he] with t hneg ht'
  rw [vol_eq hs _ _ _ _ (by decide)]
  exact mul_neg_of_pos_of_neg (mul_pos ht' (Real.sqrt_pos.mpr hs)) hneg

theorem weighted_vol {p t : ℝ} {z : Fin 8 → ℝ} (hs : 0 < 1 - cos0 p ^ 2)
    (hr : Regular (cos0 p) t z) (hA : ∀ z a, lead (cos0 p) z (left a) (right a) = A p z a)
    (i : Fin 8) :
    u p i * vol (bond (cos0 p) t z) (left i) (right i) =
      t * sine (cos0 p) * (u p i * (A p z i + t ^ 2 * corr (cos0 p) t z i)) := by
  have hi := indices i
  rw [vol_eq hs _ _ _ _ (by omega), actual_eq hs hr, hA]
  ring

theorem final_signs {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325)
    (hs : 0 < 1 - cos0 p ^ 2)
    (hA : ∀ z a, lead (cos0 p) z (left a) (right a) = A p z a)
    (h15 : ∀ z, lead (cos0 p) z 1 5 = d15 p z)
    (hC : ∀ t : ℝ, ∀ i, corr (cos0 p) 0 (t • v p) i = t ^ 3 * C p i - t * D p i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      Boundary p t ∧ ∀ i, u p i * vol (bond (cos0 p) t (start p t)) (left i) (right i) < 0 := by
  let c := cos0 p
  let g := fun t z => actual c t z 1 5
  have hg : g 0 = d15 p := by
    funext z
    exact (actual_zero c z 1 5).trans (h15 z)
  have h₁ := start_test hp hl hu (corr c) (corr_cont hs _) hC
  have h₂ := end_test hp hl hu (corr c) g (fun z _ => corr_cont hs z)
    (fun z _ => actual_cont c z 1 5) hg hC
  filter_upwards [h₁, h₂, regular_box hs, start_small hl hu] with t h₃ h₄ hr hz ht'
  have hpos : 0 < t * sine c := mul_pos ht' (Real.sqrt_pos.mpr hs)
  constructor
  · intro z hn haux hw
    have hm : z ∈ Metric.sphere 0 10 := by simpa [Metric.mem_sphere] using hn
    rw [vol_eq hs _ _ _ _ (by decide)] at haux
    apply h₄ z hm ht'.ne' (nonpos_of_mul_nonpos_right haux hpos)
    intro i
    have hi := hw i
    rw [weighted_vol hs (hr z hn.le) hA i] at hi
    exact nonpos_of_mul_nonpos_right hi hpos
  · intro i
    rw [weighted_vol hs (hr _ hz.le) hA i]
    exact mul_neg_of_pos_of_neg hpos (h₃ ht'.ne' i)

end
end LockChain

/-! The two chains have the same angle and lie in distinct path components. -/
open OMA.S_locked_equilateral_obtuse_fixed_angle_chain
open Filter Topology LockAlg LockTurn LockConcrete LockCross
open scoped RealInnerProductSpace
namespace LockChain
noncomputable section


theorem locked {p : ℝ} (hp : p ^ 3 = p + 1) (hl : 1.324 < p) (hu : p < 1.325) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t →
      let d := cos0 p - t ^ 2
      let x := pathOf (bond (cos0 p) t (start p t))
      let y := pathOf (zig d)
      (0 < d ∧ d < 1) ∧ x ∈ space d ∧ y ∈ space d ∧ ¬ JoinedIn (space d) x y := by
  have hs : 0 < 1 - cos0 p ^ 2 := by unfold cos0; nlinarith
  have h15 := lead_d15 hp hl hu
  have hh := final_signs hp hl hu hs (lead_A hp hl hu) h15 (corr_CD hp hl hu)
  filter_upwards [angle_small hl hu, regular_box hs, start_small hl hu, hh,
    extra_start hp hl hs h15, proj_cross hp hl hu, proj_start hp hl hu]
    with t hd hr hz hsign hg hc ha ht'
  obtain ⟨hb, hw⟩ := hsign ht'
  have hr' := hr _ hz.le
  have hf := strict_start ht' hz hr' hw (hg ht')
  have he := legal_start hr' (hc _ hz.le) hw (ha ht')
  exact ⟨hd, path_mem hd.1 hd.2 he, path_mem hd.1 hd.2 (zig_legal hd.1 hd.2),
    obstruction ht' hd.1 hd.2 (u_ne hl hu) hr hc hb _ hf⟩

end
end LockChain

open LockChain

theorem OMA.solution : type_of% @OMA.S_locked_equilateral_obtuse_fixed_angle_chain.main := by
  obtain ⟨p, hl, hu, hp⟩ := LockConcrete.plastic
  have h := (locked hp hl hu).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t, he, ht⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨⟨hd, hd'⟩, hx, hy, hn⟩ := he ht
  obtain ⟨ha, ha'⟩ := LockLink.obtuse hd hd'
  exact ⟨10, _, by decide, ha, ha', _, _, hx, hy, hn⟩
