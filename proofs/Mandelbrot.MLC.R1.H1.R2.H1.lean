import OMAReductions.R_Mandelbrot_MLC_R1_H1_R2
import Mathlib

/-
# Douady–Hubbard Uniformization of the Exterior of the Mandelbrot Set

Self-contained proof of `OMA.R_Mandelbrot_MLC_R1_H1_R2.H1`:
there exists a holomorphic bijection `F : {z : ℂ | 1 < ‖z‖} → mandelbrotSetᶜ`
with `F z / z → 1` as `z → ∞`.
-/

open Mandelbrot Set Metric Topology Filter Complex
open scoped Classical

namespace DouadyHubbard

/- ### Section 1: Quadratic iteration and escape criterion -/

def p (c z : ℂ) : ℂ := z ^ 2 + c

def iter (c : ℂ) (n : ℕ) (z : ℂ) : ℂ := (p c)^[n] z

def P (n : ℕ) (c : ℂ) : ℂ := iter c n 0

lemma iter_zero (c z : ℂ) : iter c 0 z = z := rfl

lemma iter_succ (c : ℂ) (n : ℕ) (z : ℂ) : iter c (n + 1) z = (iter c n z) ^ 2 + c :=
  Function.iterate_succ_apply' (p c) n z

lemma iter_succ' (c : ℂ) (n : ℕ) (z : ℂ) : iter c (n + 1) z = iter c n (z ^ 2 + c) :=
  Function.iterate_succ_apply (p c) n z

lemma iter_add (c : ℂ) (m n : ℕ) (z : ℂ) : iter c (m + n) z = iter c m (iter c n z) :=
  Function.iterate_add_apply (p c) m n z

lemma P_zero (c : ℂ) : P 0 c = 0 := rfl

lemma P_one (c : ℂ) : P 1 c = c := by
  rw [P, iter_succ, iter_zero]; ring

lemma P_succ (n : ℕ) (c : ℂ) : P (n + 1) c = (P n c) ^ 2 + c := iter_succ c n 0

lemma continuous_iter (n : ℕ) : Continuous (fun q : ℂ × ℂ => iter q.1 n q.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [iter_succ]
    exact (ih.pow 2).add continuous_fst

lemma differentiable_iter_right (c : ℂ) (n : ℕ) : Differentiable ℂ (fun z => iter c n z) := by
  induction n with
  | zero => exact differentiable_id
  | succ n ih =>
    simp only [iter_succ]
    exact (ih.pow 2).add (differentiable_const c)

lemma differentiable_P (n : ℕ) : Differentiable ℂ (P n) := by
  induction n with
  | zero => exact differentiable_const 0
  | succ n ih =>
    have h : P (n + 1) = fun c => (P n c) ^ 2 + c := funext (P_succ n)
    rw [h]
    exact (ih.pow 2).add differentiable_id

lemma continuous_P (n : ℕ) : Continuous (P n) := (differentiable_P n).continuous

lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; norm_num
  rw [h2] at h1
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos).mp h1
  linarith

lemma tendsto_cobounded_iff_norm {α : Type*} {l : Filter α} {f : α → ℂ} :
    Tendsto f l (Bornology.cobounded ℂ) ↔ Tendsto (fun x => ‖f x‖) l atTop := by
  rw [Metric.cobounded_eq_cocompact]
  constructor
  · intro h; exact tendsto_norm_cocompact_atTop.comp h
  · intro h
    rw [tendsto_iff_forall_eventually_mem]
    intro s hs
    rw [mem_cocompact] at hs
    obtain ⟨K, hK, hKs⟩ := hs
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [h.eventually (eventually_gt_atTop R)] with x hx
    apply hKs
    intro hxK
    have := hR hxK
    rw [mem_closedBall_zero_iff] at this
    linarith

lemma norm_p_ge {c z : ℂ} (_h1 : 2 < ‖z‖) (h2 : ‖c‖ ≤ ‖z‖) :
    ‖z‖ * (‖z‖ - 1) ≤ ‖z ^ 2 + c‖ := by
  have htri : ‖z ^ 2‖ ≤ ‖z ^ 2 + c‖ + ‖c‖ := by
    calc ‖z ^ 2‖ = ‖(z ^ 2 + c) + (-c)‖ := by ring_nf
      _ ≤ ‖z ^ 2 + c‖ + ‖-c‖ := norm_add_le _ _
      _ = ‖z ^ 2 + c‖ + ‖c‖ := by rw [norm_neg]
  rw [norm_pow] at htri
  nlinarith

lemma escape_growth {c z : ℂ} (h1 : 2 < ‖z‖) (h2 : ‖c‖ ≤ ‖z‖) (k : ℕ) :
    ‖z‖ * (‖z‖ - 1) ^ k ≤ ‖iter c k z‖ := by
  induction k with
  | zero => simp [iter_zero]
  | succ k ih =>
    rw [iter_succ]
    have hgt1 : 1 < ‖z‖ - 1 := by linarith
    have hpow : 1 ≤ (‖z‖ - 1) ^ k := one_le_pow₀ hgt1.le
    have hle : ‖z‖ ≤ ‖iter c k z‖ := by
      calc ‖z‖ = ‖z‖ * 1 := (mul_one _).symm
        _ ≤ ‖z‖ * (‖z‖ - 1) ^ k := mul_le_mul_of_nonneg_left hpow (norm_nonneg z)
        _ ≤ ‖iter c k z‖ := ih
    have hstep := norm_p_ge (h1.trans_le hle) (h2.trans hle)
    calc ‖z‖ * (‖z‖ - 1) ^ (k + 1)
        = (‖z‖ * (‖z‖ - 1) ^ k) * (‖z‖ - 1) := by ring
      _ ≤ ‖iter c k z‖ * (‖iter c k z‖ - 1) :=
          mul_le_mul ih (by linarith) (by linarith) (norm_nonneg _)
      _ ≤ ‖(iter c k z) ^ 2 + c‖ := hstep

lemma big_escape_growth {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) (k : ℕ) :
    3 ^ k * ‖z‖ ≤ ‖iter c k z‖ := by
  have h1 : 2 < ‖z‖ := by linarith [norm_nonneg c]
  have h2 : ‖c‖ ≤ ‖z‖ := by linarith [norm_nonneg c]
  have h3 : (3 : ℝ) ≤ ‖z‖ - 1 := by linarith [norm_nonneg c]
  calc (3 : ℝ) ^ k * ‖z‖ = ‖z‖ * 3 ^ k := mul_comm _ _
    _ ≤ ‖z‖ * (‖z‖ - 1) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h3 k) (norm_nonneg z)
    _ ≤ ‖iter c k z‖ := escape_growth h1 h2 k

lemma big_escape_step {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) : 4 + ‖c‖ < ‖z ^ 2 + c‖ := by
  have h := big_escape_growth hz 1
  simp only [pow_one, iter_succ, iter_zero] at h
  linarith [norm_nonneg c]

lemma tendsto_cobounded_of_escape {c z : ℂ} (h1 : 2 < ‖z‖) (h2 : ‖c‖ ≤ ‖z‖) :
    Tendsto (fun k => iter c k z) atTop (Bornology.cobounded ℂ) := by
  rw [tendsto_cobounded_iff_norm]
  have hgt : 1 < ‖z‖ - 1 := by linarith
  have hlim : Tendsto (fun k : ℕ => ‖z‖ * (‖z‖ - 1) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) (tendsto_pow_atTop_atTop_of_one_lt hgt)
  exact tendsto_atTop_mono (escape_growth h1 h2) hlim

lemma mem_compl_mandelbrotSet_iff_tendsto (c : ℂ) :
    c ∈ mandelbrotSetᶜ ↔ Tendsto (fun k => P k c) atTop (Bornology.cobounded ℂ) := by
  rw [Set.mem_compl_iff, Mandelbrot.mandelbrotSet, Mandelbrot.multibrotSet, Set.mem_ofPred_eq, not_not]
  rfl

lemma mem_compl_mandelbrotSet_iff (c : ℂ) :
    c ∈ mandelbrotSetᶜ ↔ ∃ n, 2 < ‖P n c‖ := by
  rw [mem_compl_mandelbrotSet_iff_tendsto]
  constructor
  · intro h
    rw [tendsto_cobounded_iff_norm] at h
    exact (h.eventually (eventually_gt_atTop (2 : ℝ))).exists
  · rintro ⟨n, hn⟩
    by_cases hc : ‖c‖ ≤ 2
    · have htail := tendsto_cobounded_of_escape hn (hc.trans hn.le)
      have hshift : (fun k => P (k + n) c) = (fun k => iter c k (P n c)) := by
        funext k; exact iter_add c k n 0
      rw [← tendsto_add_atTop_iff_nat n, hshift]
      exact htail
    · push Not at hc
      have htail := tendsto_cobounded_of_escape (c := c) (z := P 1 c)
        (by simpa [P_one] using hc) (by simp [P_one])
      have hshift : (fun k => P (k + 1) c) = (fun k => iter c k (P 1 c)) := by
        funext k; exact iter_add c k 1 0
      rw [← tendsto_add_atTop_iff_nat 1, hshift]
      exact htail

lemma mem_compl_mandelbrotSet_iff_big (c : ℂ) :
    c ∈ mandelbrotSetᶜ ↔ ∃ n, 4 + ‖c‖ < ‖P n c‖ := by
  constructor
  · intro hc
    rw [mem_compl_mandelbrotSet_iff_tendsto, tendsto_cobounded_iff_norm] at hc
    exact (hc.eventually (eventually_gt_atTop (4 + ‖c‖))).exists
  · rintro ⟨n, hn⟩
    rw [mem_compl_mandelbrotSet_iff]
    exact ⟨n, by linarith [norm_nonneg c]⟩

lemma isOpen_compl_mandelbrotSet : IsOpen (mandelbrotSetᶜ) := by
  have heq : mandelbrotSetᶜ = ⋃ n : ℕ, {c : ℂ | 2 < ‖P n c‖} := by
    ext c
    rw [mem_compl_mandelbrotSet_iff, Set.mem_iUnion]
    rfl
  rw [heq]
  exact isOpen_iUnion fun n => isOpen_lt continuous_const (continuous_P n).norm

lemma mandelbrotSet_subset_closedBall : mandelbrotSet ⊆ closedBall (0 : ℂ) 2 := by
  intro c hc
  rw [mem_closedBall_zero_iff]
  by_contra hgt
  push Not at hgt
  have : c ∈ mandelbrotSetᶜ := (mem_compl_mandelbrotSet_iff c).2 ⟨1, by simpa [P_one] using hgt⟩
  exact this hc

lemma isCompact_mandelbrotSet : IsCompact mandelbrotSet :=
  (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    (by simpa using isOpen_compl_mandelbrotSet.isClosed_compl) mandelbrotSet_subset_closedBall

lemma norm_iter_le (c z : ℂ) (k : ℕ) :
    ‖iter c k z‖ ≤ (2 * max 2 (max ‖c‖ ‖z‖)) ^ (2 ^ k) / 2 := by
  set B : ℝ := 2 * max 2 (max ‖c‖ ‖z‖)
  have hB4 : 4 ≤ B := by
    have : (2 : ℝ) ≤ max 2 (max ‖c‖ ‖z‖) := le_max_left _ _
    linarith
  have hcB : ‖c‖ ≤ B / 2 := by
    have : ‖c‖ ≤ max 2 (max ‖c‖ ‖z‖) := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hzB : ‖z‖ ≤ B / 2 := by
    have : ‖z‖ ≤ max 2 (max ‖c‖ ‖z‖) := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  induction k with
  | zero => simpa [iter_zero] using hzB
  | succ k ih =>
    rw [iter_succ]
    have hpow_ge : B ≤ B ^ (2 ^ k) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (2 ^ k) := pow_le_pow_right₀ (by linarith) h1
    have hsq : (B ^ (2 ^ k)) ^ 2 = B ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    have htri : ‖(iter c k z) ^ 2 + c‖ ≤ ‖iter c k z‖ ^ 2 + ‖c‖ :=
      (norm_add_le ((iter c k z) ^ 2) c).trans_eq (by rw [norm_pow])
    have h1 : ‖iter c k z‖ ^ 2 ≤ (B ^ (2 ^ k) / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ih 2
    have h2 : B / 2 ≤ B ^ (2 ^ (k + 1)) / 4 := by
      rw [← hsq]
      nlinarith
    calc ‖(iter c k z) ^ 2 + c‖
        ≤ ‖iter c k z‖ ^ 2 + ‖c‖ := htri
      _ ≤ (B ^ (2 ^ k) / 2) ^ 2 + B / 2 := add_le_add h1 hcB
      _ = B ^ (2 ^ (k + 1)) / 4 + B / 2 := by rw [div_pow, hsq]; norm_num
      _ ≤ B ^ (2 ^ (k + 1)) / 4 + B ^ (2 ^ (k + 1)) / 4 := add_le_add le_rfl h2
      _ = B ^ (2 ^ (k + 1)) / 2 := by ring

/- ### Section 2: Böttcher coordinate `φ c z` on `4 + ‖c‖ < ‖z‖` -/

noncomputable def ψTerm (c z : ℂ) (k : ℕ) : ℂ :=
  (1 / (2 : ℂ) ^ (k + 1)) * Complex.log (1 + c / (iter c k z) ^ 2)

noncomputable def ψ (c z : ℂ) : ℂ := ∑' k : ℕ, ψTerm c z k

noncomputable def φ (c z : ℂ) : ℂ := z * Complex.exp (ψ c z)

lemma norm_ratio_le {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) (k : ℕ) :
    ‖c / (iter c k z) ^ 2‖ ≤ 1 / (9 ^ k * ‖z‖) := by
  have hzpos : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hit := big_escape_growth hz k
  have hitpos : 0 < ‖iter c k z‖ := lt_of_lt_of_le (by positivity) hit
  rw [norm_div, norm_pow]
  have hden : (9 : ℝ) ^ k * ‖z‖ ^ 2 ≤ ‖iter c k z‖ ^ 2 := by
    have h9 : (9 : ℝ) ^ k * ‖z‖ ^ 2 = (3 ^ k * ‖z‖) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [h9]
    exact pow_le_pow_left₀ (by positivity) hit 2
  have hc_lt : ‖c‖ ≤ ‖z‖ := by linarith [norm_nonneg c]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖c‖ * (9 ^ k * ‖z‖) ≤ ‖z‖ * (9 ^ k * ‖z‖) :=
        mul_le_mul_of_nonneg_right hc_lt (by positivity)
    _ = 9 ^ k * ‖z‖ ^ 2 := by ring
    _ ≤ ‖iter c k z‖ ^ 2 := hden
    _ = 1 * ‖iter c k z‖ ^ 2 := (one_mul _).symm

lemma norm_ratio_le_quarter {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) (k : ℕ) :
    ‖c / (iter c k z) ^ 2‖ ≤ 1 / 4 := by
  have h1 := norm_ratio_le hz k
  have h9 : (1 : ℝ) ≤ 9 ^ k := one_le_pow₀ (by norm_num)
  have hz4 : 4 ≤ ‖z‖ := by linarith [norm_nonneg c]
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma norm_ψTerm_le {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) (k : ℕ) :
    ‖ψTerm c z k‖ ≤ (3 / 4) * (1 / ‖z‖) * (1 / 18 : ℝ) ^ k := by
  have hzpos : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hq : ‖c / (iter c k z) ^ 2‖ ≤ 1 / 2 := (norm_ratio_le_quarter hz k).trans (by norm_num)
  have hlog := Complex.norm_log_one_add_half_le_self hq
  have hrat := norm_ratio_le hz k
  rw [ψTerm, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat]
  calc 1 / 2 ^ (k + 1) * ‖Complex.log (1 + c / (iter c k z) ^ 2)‖
      ≤ 1 / 2 ^ (k + 1) * ((3 / 2) * ‖c / (iter c k z) ^ 2‖) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 1 / 2 ^ (k + 1) * ((3 / 2) * (1 / (9 ^ k * ‖z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat (by norm_num)) (by positivity)
    _ = (3 / 4) * (1 / ‖z‖) * (1 / 18 : ℝ) ^ k := by
        have h18 : (18 : ℝ) ^ k = 2 ^ k * 9 ^ k := by rw [← mul_pow]; norm_num
        rw [pow_succ, one_div_pow, h18]
        field_simp
        ring

lemma norm_ψTerm_unif {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) (k : ℕ) :
    ‖ψTerm c z k‖ ≤ (3 / 16) * (1 / 18 : ℝ) ^ k := by
  have hz4 : 4 ≤ ‖z‖ := by linarith [norm_nonneg c]
  have h1 := norm_ψTerm_le hz k
  have hinv : 1 / ‖z‖ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hz4
  calc ‖ψTerm c z k‖ ≤ (3 / 4) * (1 / ‖z‖) * (1 / 18 : ℝ) ^ k := h1
    _ ≤ (3 / 4) * (1 / 4) * (1 / 18 : ℝ) ^ k := by gcongr
    _ = (3 / 16) * (1 / 18 : ℝ) ^ k := by ring

lemma summable_geom_18 : Summable (fun k : ℕ => (1 / 18 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma summable_ψTerm {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) : Summable (fun k => ψTerm c z k) :=
  Summable.of_norm_bounded (summable_geom_18.mul_left (3 / 16)) (norm_ψTerm_unif hz)

lemma norm_ψ_le {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) : ‖ψ c z‖ ≤ 1 / ‖z‖ := by
  have hzpos : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hsum : Summable (fun k : ℕ => (3 / 4) * (1 / ‖z‖) * (1 / 18 : ℝ) ^ k) :=
    summable_geom_18.mul_left _
  have h1 : ‖ψ c z‖ ≤ ∑' k : ℕ, (3 / 4) * (1 / ‖z‖) * (1 / 18 : ℝ) ^ k :=
    (norm_tsum_le_tsum_norm (summable_ψTerm hz).norm).trans
      ((summable_ψTerm hz).norm.tsum_le_tsum (norm_ψTerm_le hz) hsum)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
  calc ‖ψ c z‖ ≤ (3 / 4) * (1 / ‖z‖) * (1 - 1 / 18)⁻¹ := h1
    _ = (27 / 34) * (1 / ‖z‖) := by ring
    _ ≤ 1 * (1 / ‖z‖) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 1 / ‖z‖ := one_mul _

lemma norm_ψ_le_quarter {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) : ‖ψ c z‖ ≤ 1 / 4 := by
  have hz4 : 4 ≤ ‖z‖ := by linarith [norm_nonneg c]
  exact (norm_ψ_le hz).trans (one_div_le_one_div_of_le (by norm_num) hz4)

lemma φ_p {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) : φ c (z ^ 2 + c) = (φ c z) ^ 2 := by
  have hsum := summable_ψTerm hz
  have hsplit : ψ c z = ψTerm c z 0 + ∑' k : ℕ, ψTerm c z (k + 1) :=
    hsum.tsum_eq_zero_add
  have htail : (∑' k : ℕ, ψTerm c z (k + 1)) = (1 / 2 : ℂ) * ψ c (z ^ 2 + c) := by
    rw [ψ, ← tsum_mul_left]
    congr 1; funext k
    simp only [ψTerm, iter_succ', pow_succ]
    ring
  have h2ψ : 2 * ψ c z = Complex.log (1 + c / z ^ 2) + ψ c (z ^ 2 + c) := by
    rw [hsplit, htail, ψTerm, iter_zero]
    simp only [zero_add, pow_one]
    ring
  have hne : 1 + c / z ^ 2 ≠ 0 := by
    have hq := norm_ratio_le_quarter hz 0
    simp only [iter_zero] at hq
    intro h0
    have : ‖c / z ^ 2‖ = 1 := by
      have : c / z ^ 2 = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith [norm_nonneg c]
  symm
  calc (φ c z) ^ 2 = z ^ 2 * Complex.exp (2 * ψ c z) := by
        rw [φ, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring
    _ = z ^ 2 * Complex.exp (Complex.log (1 + c / z ^ 2) + ψ c (z ^ 2 + c)) := by rw [h2ψ]
    _ = z ^ 2 * ((1 + c / z ^ 2) * Complex.exp (ψ c (z ^ 2 + c))) := by
        rw [Complex.exp_add, Complex.exp_log hne]
    _ = (z ^ 2 + c) * Complex.exp (ψ c (z ^ 2 + c)) := by
        have hmul : z ^ 2 * (1 + c / z ^ 2) = z ^ 2 + c := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hz0)]
        rw [← mul_assoc, hmul]
    _ = φ c (z ^ 2 + c) := rfl

lemma φ_iter {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) (n : ℕ) :
    φ c (iter c n z) = (φ c z) ^ (2 ^ n) := by
  induction n with
  | zero => simp [iter_zero]
  | succ n ih =>
    have hbig : 4 + ‖c‖ < ‖iter c n z‖ := by
      have := big_escape_growth hz n
      have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      nlinarith [norm_nonneg z]
    rw [iter_succ, φ_p hbig, ih, ← pow_mul, pow_succ]

lemma one_lt_norm_φ {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) : 2 < ‖φ c z‖ := by
  have hz4 : 4 < ‖z‖ := by linarith [norm_nonneg c]
  have hre : -1 / 4 ≤ (ψ c z).re := by
    have h1 := abs_re_le_norm (ψ c z)
    have h2 := norm_ψ_le_quarter hz
    linarith [neg_abs_le (ψ c z).re]
  have hexp : (1 / 2 : ℝ) < Real.exp (-1 / 4) := by
    have := Real.add_one_le_exp (-1 / 4 : ℝ)
    linarith
  rw [φ, norm_mul, Complex.norm_exp]
  calc (2 : ℝ) = 4 * (1 / 2) := by norm_num
    _ < ‖z‖ * Real.exp (-1 / 4) := by nlinarith
    _ ≤ ‖z‖ * Real.exp (ψ c z).re :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg z)

lemma norm_φ_le {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) : ‖φ c z‖ ≤ 2 * ‖z‖ := by
  have hre : (ψ c z).re ≤ 1 / 2 :=
    (Complex.re_le_norm _).trans ((norm_ψ_le_quarter hz).trans (by norm_num))
  rw [φ, norm_mul, Complex.norm_exp]
  calc ‖z‖ * Real.exp (ψ c z).re ≤ ‖z‖ * Real.exp (1 / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg z)
    _ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left exp_half_le_two (norm_nonneg z)
    _ = 2 * ‖z‖ := mul_comm _ _

lemma mem_slitPlane_one_add_ratio {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) (k : ℕ) :
    1 + c / (iter c k z) ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have hq := norm_ratio_le_quarter hz k
  have hre : -(1 / 4 : ℝ) ≤ (c / (iter c k z) ^ 2).re := by
    linarith [neg_abs_le (c / (iter c k z) ^ 2).re, abs_re_le_norm (c / (iter c k z) ^ 2)]
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma differentiableOn_ψ_right (c : ℂ) :
    DifferentiableOn ℂ (ψ c) {z : ℂ | 4 + ‖c‖ < ‖z‖} := by
  have hopen : IsOpen {z : ℂ | 4 + ‖c‖ < ‖z‖} := isOpen_lt continuous_const continuous_norm
  refine Complex.differentiableOn_tsum_of_summable_norm
    (summable_geom_18.mul_left (3 / 16)) (fun k => ?_) hopen (fun k z hz => norm_ψTerm_unif hz k)
  intro z hz
  change 4 + ‖c‖ < ‖z‖ at hz
  have hiter_ne : iter c k z ≠ 0 := by
    intro h0
    have := big_escape_growth hz k
    rw [h0, norm_zero] at this
    have : 0 < ‖z‖ := by linarith [norm_nonneg c]
    have : 0 < (3 : ℝ) ^ k * ‖z‖ := by positivity
    linarith
  have hd_ratio : DifferentiableAt ℂ (fun w => 1 + c / (iter c k w) ^ 2) z :=
    (differentiableAt_const 1).add
      ((differentiableAt_const c).div ((differentiable_iter_right c k z).pow 2)
        (pow_ne_zero 2 hiter_ne))
  have hd_log : DifferentiableAt ℂ (fun w => Complex.log (1 + c / (iter c k w) ^ 2)) z :=
    hd_ratio.clog (mem_slitPlane_one_add_ratio hz k)
  exact ((differentiableAt_const _).mul hd_log).differentiableWithinAt

lemma differentiableOn_φ_right (c : ℂ) :
    DifferentiableOn ℂ (φ c) {z : ℂ | 4 + ‖c‖ < ‖z‖} :=
  differentiableOn_id.mul (Complex.differentiable_exp.comp_differentiableOn (differentiableOn_ψ_right c))

lemma differentiableOn_φ_P (n : ℕ) :
    DifferentiableOn ℂ (fun c => φ c (P n c)) {c : ℂ | 4 + ‖c‖ < ‖P n c‖} := by
  have hopen : IsOpen {c : ℂ | 4 + ‖c‖ < ‖P n c‖} :=
    isOpen_lt (continuous_const.add continuous_norm) (continuous_P n).norm
  have hψ : DifferentiableOn ℂ (fun c => ψ c (P n c)) {c : ℂ | 4 + ‖c‖ < ‖P n c‖} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (summable_geom_18.mul_left (3 / 16)) (fun k => ?_) hopen
      (fun k c hc => norm_ψTerm_unif hc k)
    intro c hc
    change 4 + ‖c‖ < ‖P n c‖ at hc
    have hiter_eq : (fun w => iter w k (P n w)) = P (k + n) := by
      funext w; exact (iter_add w k n 0).symm
    have hiter_ne : iter c k (P n c) ≠ 0 := by
      intro h0
      have := big_escape_growth hc k
      rw [h0, norm_zero] at this
      have : 0 < ‖P n c‖ := by linarith [norm_nonneg c]
      have : 0 < (3 : ℝ) ^ k * ‖P n c‖ := by positivity
      linarith
    have hd_iter : DifferentiableAt ℂ (fun w => iter w k (P n w)) c := by
      rw [hiter_eq]; exact differentiable_P (k + n) c
    have hd_ratio : DifferentiableAt ℂ (fun w => 1 + w / (iter w k (P n w)) ^ 2) c :=
      (differentiableAt_const 1).add
        (differentiableAt_id.div (hd_iter.pow 2) (pow_ne_zero 2 hiter_ne))
    have hd_log : DifferentiableAt ℂ (fun w => Complex.log (1 + w / (iter w k (P n w)) ^ 2)) c :=
      hd_ratio.clog (mem_slitPlane_one_add_ratio hc k)
    exact ((differentiableAt_const _).mul hd_log).differentiableWithinAt
  exact (differentiable_P n).differentiableOn.mul (Complex.differentiable_exp.comp_differentiableOn hψ)

lemma continuousOn_ψ :
    ContinuousOn (fun q : ℂ × ℂ => ψ q.1 q.2) {q : ℂ × ℂ | 4 + ‖q.1‖ < ‖q.2‖} := by
  have hunif : TendstoUniformlyOn
      (fun (s : Finset ℕ) (q : ℂ × ℂ) => ∑ k ∈ s, ψTerm q.1 q.2 k)
      (fun q : ℂ × ℂ => ψ q.1 q.2) atTop {q : ℂ × ℂ | 4 + ‖q.1‖ < ‖q.2‖} :=
    tendstoUniformlyOn_tsum (summable_geom_18.mul_left (3 / 16))
      (fun k q hq => norm_ψTerm_unif hq k)
  refine hunif.continuousOn (Frequently.of_forall fun s => ?_)
  refine continuousOn_finsetSum s fun k _ => ?_
  intro q hq
  change 4 + ‖q.1‖ < ‖q.2‖ at hq
  have hiter_ne : iter q.1 k q.2 ≠ 0 := by
    intro h0
    have := big_escape_growth hq k
    rw [h0, norm_zero] at this
    have : 0 < ‖q.2‖ := by linarith [norm_nonneg q.1]
    have : 0 < (3 : ℝ) ^ k * ‖q.2‖ := by positivity
    linarith
  have hc_ratio : ContinuousAt (fun r : ℂ × ℂ => 1 + r.1 / (iter r.1 k r.2) ^ 2) q :=
    continuousAt_const.add
      (continuous_fst.continuousAt.div ((continuous_iter k).continuousAt.pow 2)
        (pow_ne_zero 2 hiter_ne))
  have hc_log : ContinuousAt (fun r : ℂ × ℂ => Complex.log (1 + r.1 / (iter r.1 k r.2) ^ 2)) q :=
    hc_ratio.clog (mem_slitPlane_one_add_ratio hq k)
  exact (continuousAt_const.mul hc_log).continuousWithinAt

lemma continuousOn_φ :
    ContinuousOn (fun q : ℂ × ℂ => φ q.1 q.2) {q : ℂ × ℂ | 4 + ‖q.1‖ < ‖q.2‖} :=
  continuous_snd.continuousOn.mul (Complex.continuous_exp.comp_continuousOn continuousOn_ψ)

/- ### Section 3: Green's function `G c z` and properness bounds -/

def Escapes (c z : ℂ) : Prop := ∃ n, 4 + ‖c‖ < ‖iter c n z‖

noncomputable def G (c z : ℂ) : ℝ :=
  if h : Escapes c z then
    (1 / (2 : ℝ) ^ (Classical.choose h)) * Real.log ‖φ c (iter c (Classical.choose h) z)‖
  else 0

lemma G_eq_of_big {c z : ℂ} {n : ℕ} (hn : 4 + ‖c‖ < ‖iter c n z‖) :
    G c z = (1 / (2 : ℝ) ^ n) * Real.log ‖φ c (iter c n z)‖ := by
  have hesc : Escapes c z := ⟨n, hn⟩
  rw [G, dif_pos hesc]
  set m := Classical.choose hesc
  have hm : 4 + ‖c‖ < ‖iter c m z‖ := Classical.choose_spec hesc
  have hrel : ∀ a b : ℕ, 4 + ‖c‖ < ‖iter c a z‖ → a ≤ b →
      (1 / (2 : ℝ) ^ a) * Real.log ‖φ c (iter c a z)‖ =
      (1 / (2 : ℝ) ^ b) * Real.log ‖φ c (iter c b z)‖ := by
    intro a b ha hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_comm, iter_add, φ_iter ha k, norm_pow, Real.log_pow, pow_add]
    push_cast
    field_simp
  rcases le_total m n with hmn | hnm
  · exact hrel m n hm hmn
  · exact (hrel n m hn hnm).symm

lemma G_eq_log_norm_φ {c z : ℂ} (hz : 4 + ‖c‖ < ‖z‖) :
    G c z = Real.log ‖φ c z‖ := by
  have := G_eq_of_big (n := 0) (by simpa [iter_zero] using hz)
  simpa [iter_zero] using this

lemma G_pos {c z : ℂ} (h : Escapes c z) : 0 < G c z := by
  obtain ⟨n, hn⟩ := h
  rw [G_eq_of_big hn]
  have hφ : 1 < ‖φ c (iter c n z)‖ := by linarith [one_lt_norm_φ hn]
  exact mul_pos (by positivity) (Real.log_pos hφ)

lemma G_eq_zero_of_not_escapes {c z : ℂ} (h : ¬ Escapes c z) : G c z = 0 := by
  rw [G, dif_neg h]

lemma escapes_p_iff (c z : ℂ) : Escapes c (z ^ 2 + c) ↔ Escapes c z := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [iter_succ']⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      simp only [iter_zero] at hn
      exact ⟨0, by simpa [iter_zero] using big_escape_step hn⟩
    | succ n =>
      exact ⟨n, by rwa [← iter_succ']⟩

lemma G_p (c z : ℂ) : G c (z ^ 2 + c) = 2 * G c z := by
  by_cases h : Escapes c z
  · obtain ⟨n, hn⟩ := h
    have hn1 : 4 + ‖c‖ < ‖iter c (n + 1) z‖ := by
      rw [iter_succ]
      have h1 := big_escape_growth hn 1
      simp only [pow_one, iter_succ, iter_zero] at h1
      linarith [norm_nonneg c]
    have h' : 4 + ‖c‖ < ‖iter c n (z ^ 2 + c)‖ := by rwa [← iter_succ']
    rw [G_eq_of_big h', G_eq_of_big hn1, iter_succ', pow_succ]
    ring
  · have h' : ¬ Escapes c (z ^ 2 + c) := by rwa [escapes_p_iff]
    rw [G_eq_zero_of_not_escapes h, G_eq_zero_of_not_escapes h', mul_zero]

lemma G_iter (c z : ℂ) (n : ℕ) : G c (iter c n z) = (2 : ℝ) ^ n * G c z := by
  induction n with
  | zero => simp [iter_zero]
  | succ n ih =>
    rw [iter_succ, G_p, ih, pow_succ]
    ring

lemma G_c_eq_two_G_zero (c : ℂ) : G c c = 2 * G c 0 := by
  have := G_p c 0
  simpa using this

lemma escapes_zero_iff (c : ℂ) : Escapes c 0 ↔ c ∈ mandelbrotSetᶜ :=
  (mem_compl_mandelbrotSet_iff_big c).symm

lemma G_le_log (c z : ℂ) : G c z ≤ Real.log (2 * max 2 (max ‖c‖ ‖z‖)) := by
  set B : ℝ := 2 * max 2 (max ‖c‖ ‖z‖)
  have hB4 : 4 ≤ B := by
    have : (2 : ℝ) ≤ max 2 (max ‖c‖ ‖z‖) := le_max_left _ _
    linarith
  by_cases h : Escapes c z
  · obtain ⟨n₀, hn₀⟩ := h
    rw [G_eq_of_big hn₀]
    have hφ_le : ‖φ c (iter c n₀ z)‖ ≤ B ^ (2 ^ n₀) := by
      calc ‖φ c (iter c n₀ z)‖ ≤ 2 * ‖iter c n₀ z‖ := norm_φ_le hn₀
        _ ≤ 2 * (B ^ (2 ^ n₀) / 2) := mul_le_mul_of_nonneg_left (norm_iter_le c z n₀) (by norm_num)
        _ = B ^ (2 ^ n₀) := by ring
    have hpos : 0 < ‖φ c (iter c n₀ z)‖ := by linarith [one_lt_norm_φ hn₀]
    have hlog : Real.log ‖φ c (iter c n₀ z)‖ ≤ Real.log (B ^ (2 ^ n₀)) :=
      Real.log_le_log hpos hφ_le
    rw [Real.log_pow] at hlog
    push_cast at hlog
    calc (1 / (2 : ℝ) ^ n₀) * Real.log ‖φ c (iter c n₀ z)‖
        ≤ (1 / (2 : ℝ) ^ n₀) * ((2 : ℝ) ^ n₀ * Real.log B) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = Real.log B := by field_simp
  · rw [G_eq_zero_of_not_escapes h]
    exact Real.log_nonneg (by linarith)

lemma big_of_G_gt {c z : ℂ} (h : Real.log (2 * (4 + ‖c‖)) < G c z) : 4 + ‖c‖ < ‖z‖ := by
  by_contra hle
  push Not at hle
  have hmax : max 2 (max ‖c‖ ‖z‖) ≤ 4 + ‖c‖ :=
    max_le (by linarith [norm_nonneg c]) (max_le (by linarith [norm_nonneg c]) hle)
  have hB : 2 * max 2 (max ‖c‖ ‖z‖) ≤ 2 * (4 + ‖c‖) := by linarith
  have hlog : Real.log (2 * max 2 (max ‖c‖ ‖z‖)) ≤ Real.log (2 * (4 + ‖c‖)) :=
    Real.log_le_log (by
      have : (2 : ℝ) ≤ max 2 (max ‖c‖ ‖z‖) := le_max_left _ _
      linarith) hB
  linarith [G_le_log c z]

lemma isOpen_escapes : IsOpen {q : ℂ × ℂ | Escapes q.1 q.2} := by
  have heq : {q : ℂ × ℂ | Escapes q.1 q.2} = ⋃ n : ℕ, {q : ℂ × ℂ | 4 + ‖q.1‖ < ‖iter q.1 n q.2‖} := by
    ext q; simp [Escapes]
  rw [heq]
  exact isOpen_iUnion fun n =>
    isOpen_lt (continuous_const.add continuous_fst.norm) (continuous_iter n).norm

lemma continuousOn_G : ContinuousOn (fun q : ℂ × ℂ => G q.1 q.2) {q : ℂ × ℂ | Escapes q.1 q.2} := by
  intro q hq
  obtain ⟨n, hn⟩ := hq
  let U : Set (ℂ × ℂ) := {r : ℂ × ℂ | 4 + ‖r.1‖ < ‖iter r.1 n r.2‖}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_const.add continuous_fst.norm) (continuous_iter n).norm
  have hqU : q ∈ U := hn
  have hcont_fn : ContinuousAt
      (fun r : ℂ × ℂ => (1 / (2 : ℝ) ^ n) * Real.log ‖φ r.1 (iter r.1 n r.2)‖) q := by
    have hmap : ContinuousAt (fun r : ℂ × ℂ => (r.1, iter r.1 n r.2)) q :=
      continuous_fst.continuousAt.prodMk (continuous_iter n).continuousAt
    have hmem : (q.1, iter q.1 n q.2) ∈ {r : ℂ × ℂ | 4 + ‖r.1‖ < ‖r.2‖} := hn
    have hopen_big : IsOpen {r : ℂ × ℂ | 4 + ‖r.1‖ < ‖r.2‖} :=
      isOpen_lt (continuous_const.add continuous_fst.norm) continuous_snd.norm
    have hφ_at : ContinuousAt (fun r : ℂ × ℂ => φ r.1 r.2) (q.1, iter q.1 n q.2) :=
      continuousOn_φ.continuousAt (hopen_big.mem_nhds hmem)
    have hφc : ContinuousAt (fun r : ℂ × ℂ => φ r.1 (iter r.1 n r.2)) q :=
      hφ_at.comp (f := fun r : ℂ × ℂ => (r.1, iter r.1 n r.2)) hmap
    have hne : ‖φ q.1 (iter q.1 n q.2)‖ ≠ 0 := by linarith [one_lt_norm_φ hn]
    exact continuousAt_const.mul (hφc.norm.log hne)
  have heq : (fun r : ℂ × ℂ => G r.1 r.2) =ᶠ[𝓝 q]
      (fun r : ℂ × ℂ => (1 / (2 : ℝ) ^ n) * Real.log ‖φ r.1 (iter r.1 n r.2)‖) := by
    filter_upwards [hU_open.mem_nhds hqU] with r hr
    exact G_eq_of_big hr
  exact (hcont_fn.congr heq.symm).continuousWithinAt

lemma tendsto_G_zero_at_mandelbrot {c₀ : ℂ} (hc₀ : c₀ ∈ mandelbrotSet) :
    Tendsto (fun c => G c c) (𝓝 c₀) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Real.log 6 / (2 : ℝ) ^ N < ε := by
    have hlim : Tendsto (fun n : ℕ => Real.log 6 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Real.log 6 * ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 (Real.log 6 * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
      simpa [div_eq_mul_inv] using h1
    exact ((Metric.tendsto_nhds.mp hlim) ε hε).exists.imp fun n hn => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))] at hn
      exact hn
  have hPN : ‖P (N + 1) c₀‖ ≤ 2 := by
    by_contra hgt; push Not at hgt
    exact (mem_compl_mandelbrotSet_iff c₀).2 ⟨N + 1, hgt⟩ hc₀
  have hc0_le : ‖c₀‖ ≤ 2 := by
    simpa [mem_closedBall_zero_iff] using mandelbrotSet_subset_closedBall hc₀
  have hopen1 : IsOpen {c : ℂ | ‖P (N + 1) c‖ < 3} := isOpen_lt (continuous_P (N + 1)).norm continuous_const
  have hopen2 : IsOpen {c : ℂ | ‖c‖ < 3} := isOpen_lt continuous_norm continuous_const
  have hm1 : c₀ ∈ {c : ℂ | ‖P (N + 1) c‖ < 3} := by change ‖P (N + 1) c₀‖ < 3; linarith
  have hm2 : c₀ ∈ {c : ℂ | ‖c‖ < 3} := by change ‖c₀‖ < 3; linarith
  filter_upwards [hopen1.mem_nhds hm1, hopen2.mem_nhds hm2] with c hc1 hc2
  change ‖P (N + 1) c‖ < 3 at hc1
  change ‖c‖ < 3 at hc2
  have hGnn : 0 ≤ G c c := by
    by_cases h : Escapes c c
    · exact (G_pos h).le
    · rw [G_eq_zero_of_not_escapes h]
  have hiter : P (N + 1) c = iter c N c := by
    change iter c (N + 1) 0 = iter c N c
    rw [iter_add]
    change iter c N (P 1 c) = iter c N c
    rw [P_one]
  have hG_iter : G c (P (N + 1) c) = (2 : ℝ) ^ N * G c c := by
    rw [hiter, G_iter]
  have hmax : 2 * max 2 (max ‖c‖ ‖P (N + 1) c‖) ≤ 6 := by
    have : max 2 (max ‖c‖ ‖P (N + 1) c‖) ≤ 3 :=
      max_le (by norm_num) (max_le hc2.le hc1.le)
    linarith
  have hG_le : (2 : ℝ) ^ N * G c c ≤ Real.log 6 := by
    rw [← hG_iter]
    exact (G_le_log c (P (N + 1) c)).trans
      (Real.log_le_log (by
        have : (2 : ℝ) ≤ max 2 (max ‖c‖ ‖P (N + 1) c‖) := le_max_left _ _
        linarith) hmax)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hGnn]
  calc G c c ≤ Real.log 6 / (2 : ℝ) ^ N := (le_div_iff₀' (by positivity)).mpr hG_le
    _ < ε := hN

/- ### Section 4: Base inverse `ψ₀ c w` via Banach contraction -/

noncomputable def R₀ (c : ℂ) : ℝ := 100 * (4 + ‖c‖)

lemma R₀_pos (c : ℂ) : 0 < R₀ c := by
  unfold R₀; linarith [norm_nonneg c]

lemma norm_deriv_ψ_le {c z : ℂ} (hz : 2 * (4 + ‖c‖) < ‖z‖) :
    ‖deriv (ψ c) z‖ ≤ 4 / ‖z‖ ^ 2 := by
  have hzpos : 0 < ‖z‖ := by linarith [norm_nonneg c]
  have hR : 0 < ‖z‖ / 2 := half_pos hzpos
  have hsub : closedBall z (‖z‖ / 2) ⊆ {w : ℂ | 4 + ‖c‖ < ‖w‖} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h1
    change 4 + ‖c‖ < ‖w‖
    linarith
  have hdiff : DiffContOnCl ℂ (ψ c) (ball z (‖z‖ / 2)) :=
    ⟨(differentiableOn_ψ_right c).mono (ball_subset_closedBall.trans hsub),
     (differentiableOn_ψ_right c).continuousOn.mono (by rw [closure_ball z hR.ne']; exact hsub)⟩
  have hbd : ∀ w ∈ sphere z (‖z‖ / 2), ‖ψ c w‖ ≤ 2 / ‖z‖ := by
    intro w hw
    have hwbig : 4 + ‖c‖ < ‖w‖ := hsub (sphere_subset_closedBall hw)
    have hw_ge : ‖z‖ / 2 ≤ ‖w‖ := by
      rw [mem_sphere, dist_eq_norm] at hw
      have h1 := norm_sub_norm_le z w
      rw [norm_sub_rev] at h1
      linarith
    exact (norm_ψ_le hwbig).trans (by
      rw [div_le_div_iff₀ (by linarith) hzpos]
      linarith)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdiff hbd
  calc ‖deriv (ψ c) z‖ ≤ (2 / ‖z‖) / (‖z‖ / 2) := hcauchy
    _ = 4 / ‖z‖ ^ 2 := by field_simp; ring

lemma norm_exp_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp u 1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at h
  have hexp : Real.exp ‖u‖ ≤ 2 := (Real.exp_le_exp.mpr hu).trans exp_half_le_two
  calc ‖Complex.exp u - 1‖ ≤ ‖u‖ ^ 1 * Real.exp ‖u‖ := h
    _ = ‖u‖ * Real.exp ‖u‖ := by simp
    _ ≤ ‖u‖ * 2 := mul_le_mul_of_nonneg_left hexp (norm_nonneg u)
    _ = 2 * ‖u‖ := mul_comm _ _

lemma norm_deriv_φ_sub_one_lt {c z : ℂ} (hz : 20 * (4 + ‖c‖) < ‖z‖) :
    ‖deriv (φ c) z - 1‖ < 1 / 2 := by
  have hzbig : 4 + ‖c‖ < ‖z‖ := by linarith [norm_nonneg c]
  have hz2 : 2 * (4 + ‖c‖) < ‖z‖ := by linarith [norm_nonneg c]
  have hz80 : 80 < ‖z‖ := by linarith [norm_nonneg c]
  have hopen : IsOpen {w : ℂ | 4 + ‖c‖ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hdψ : DifferentiableAt ℂ (ψ c) z := (differentiableOn_ψ_right c).differentiableAt (hopen.mem_nhds hzbig)
  have hderiv : deriv (φ c) z = Complex.exp (ψ c z) * (1 + z * deriv (ψ c) z) := by
    have h1 : HasDerivAt (fun w => w * Complex.exp (ψ c w))
        (1 * Complex.exp (ψ c z) + z * (Complex.exp (ψ c z) * deriv (ψ c) z)) z :=
      (hasDerivAt_id z).mul ((Complex.hasDerivAt_exp (ψ c z)).comp z hdψ.hasDerivAt)
    rw [show φ c = fun w => w * Complex.exp (ψ c w) from rfl, h1.deriv]
    ring
  rw [hderiv]
  have heq : Complex.exp (ψ c z) * (1 + z * deriv (ψ c) z) - 1 =
      (Complex.exp (ψ c z) - 1) + Complex.exp (ψ c z) * (z * deriv (ψ c) z) := by ring
  rw [heq]
  have hψ_le : ‖ψ c z‖ ≤ 1 / ‖z‖ := norm_ψ_le hzbig
  have hψ_half : ‖ψ c z‖ ≤ 1 / 2 := hψ_le.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hexp1 : ‖Complex.exp (ψ c z) - 1‖ ≤ 2 / ‖z‖ := by
    calc ‖Complex.exp (ψ c z) - 1‖ ≤ 2 * ‖ψ c z‖ := norm_exp_sub_one_le hψ_half
      _ ≤ 2 * (1 / ‖z‖) := mul_le_mul_of_nonneg_left hψ_le (by norm_num)
      _ = 2 / ‖z‖ := by ring
  have hexp_le : ‖Complex.exp (ψ c z)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hψ_half)).trans exp_half_le_two
  have hd_le := norm_deriv_ψ_le hz2
  have hterm2 : ‖Complex.exp (ψ c z) * (z * deriv (ψ c) z)‖ ≤ 8 / ‖z‖ := by
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp (ψ c z)‖ * (‖z‖ * ‖deriv (ψ c) z‖)
        ≤ 2 * (‖z‖ * (4 / ‖z‖ ^ 2)) :=
          mul_le_mul hexp_le (mul_le_mul_of_nonneg_left hd_le (norm_nonneg z)) (by positivity) (by norm_num)
      _ = 8 / ‖z‖ := by field_simp; ring
  calc ‖(Complex.exp (ψ c z) - 1) + Complex.exp (ψ c z) * (z * deriv (ψ c) z)‖
      ≤ ‖Complex.exp (ψ c z) - 1‖ + ‖Complex.exp (ψ c z) * (z * deriv (ψ c) z)‖ := norm_add_le _ _
    _ ≤ 2 / ‖z‖ + 8 / ‖z‖ := add_le_add hexp1 hterm2
    _ = 10 / ‖z‖ := by ring
    _ < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

noncomputable def Tmap (c w z : ℂ) : ℂ := w * Complex.exp (-ψ c z)

lemma Tmap_sub_norm_le {c w z : ℂ} (hw : R₀ c < ‖w‖) (hz : z ∈ closedBall w (‖w‖ / 2)) :
    ‖Tmap c w z - w‖ ≤ 4 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hz_ge : ‖w‖ / 2 ≤ ‖z‖ := by
    have h1 := norm_sub_norm_le w z
    rw [norm_sub_rev] at h1
    linarith
  have hz_big : 4 + ‖c‖ < ‖z‖ := by unfold R₀ at hw; linarith [norm_nonneg c]
  have hwpos : 0 < ‖w‖ := by unfold R₀ at hw; linarith [norm_nonneg c]
  have hψ_le : ‖-ψ c z‖ ≤ 2 / ‖w‖ := by
    rw [norm_neg]
    exact (norm_ψ_le hz_big).trans (by
      rw [div_le_div_iff₀ (by linarith [norm_nonneg c]) hwpos]
      linarith)
  have hψ_half : ‖-ψ c z‖ ≤ 1 / 2 := hψ_le.trans (by
    unfold R₀ at hw
    rw [div_le_div_iff₀ hwpos (by norm_num)]
    linarith [norm_nonneg c])
  rw [Tmap, show w * Complex.exp (-ψ c z) - w = w * (Complex.exp (-ψ c z) - 1) by ring, norm_mul]
  calc ‖w‖ * ‖Complex.exp (-ψ c z) - 1‖
      ≤ ‖w‖ * (2 * ‖-ψ c z‖) := mul_le_mul_of_nonneg_left (norm_exp_sub_one_le hψ_half) (norm_nonneg w)
    _ ≤ ‖w‖ * (2 * (2 / ‖w‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_le (by norm_num)) (norm_nonneg w)
    _ = 4 := by field_simp; ring

lemma Tmap_mapsTo {c w : ℂ} (hw : R₀ c < ‖w‖) :
    MapsTo (Tmap c w) (closedBall w (‖w‖ / 2)) (closedBall w (‖w‖ / 2)) := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  exact (Tmap_sub_norm_le hw hz).trans (by unfold R₀ at hw; linarith [norm_nonneg c])

lemma Tmap_lipschitz {c w : ℂ} (hw : R₀ c < ‖w‖) :
    LipschitzOnWith (1 / 2 : NNReal) (Tmap c w) (closedBall w (‖w‖ / 2)) := by
  have hconv : Convex ℝ (closedBall w (‖w‖ / 2)) := convex_closedBall w (‖w‖ / 2)
  have hopen : IsOpen {z : ℂ | 4 + ‖c‖ < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hwpos : 0 < ‖w‖ := by unfold R₀ at hw; linarith [norm_nonneg c]
  refine hconv.lipschitzOnWith_of_nnnorm_deriv_le (fun z hz => ?_) (fun z hz => ?_)
  · have hz_ge : ‖w‖ / 2 ≤ ‖z‖ := by
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 := norm_sub_norm_le w z; rw [norm_sub_rev] at h1; linarith
    have hz_big : 4 + ‖c‖ < ‖z‖ := by unfold R₀ at hw; linarith [norm_nonneg c]
    have hdψ : DifferentiableAt ℂ (ψ c) z := (differentiableOn_ψ_right c).differentiableAt (hopen.mem_nhds hz_big)
    exact (differentiableAt_const w).mul (hdψ.neg.cexp)
  · rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hz_ge : ‖w‖ / 2 ≤ ‖z‖ := by
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 := norm_sub_norm_le w z; rw [norm_sub_rev] at h1; linarith
    have hz_big : 4 + ‖c‖ < ‖z‖ := by unfold R₀ at hw; linarith [norm_nonneg c]
    have hz2 : 2 * (4 + ‖c‖) < ‖z‖ := by unfold R₀ at hw; linarith [norm_nonneg c]
    have hdψ : DifferentiableAt ℂ (ψ c) z := (differentiableOn_ψ_right c).differentiableAt (hopen.mem_nhds hz_big)
    have hderiv : deriv (Tmap c w) z = w * (Complex.exp (-ψ c z) * (-deriv (ψ c) z)) := by
      have h1 : HasDerivAt (Tmap c w) (w * (Complex.exp (-ψ c z) * (-deriv (ψ c) z))) z :=
        ((Complex.hasDerivAt_exp (-ψ c z)).comp z hdψ.hasDerivAt.neg).const_mul w
      exact h1.deriv
    rw [hderiv, norm_mul, norm_mul, norm_neg]
    have hexp_le : ‖Complex.exp (-ψ c z)‖ ≤ 2 := by
      rw [Complex.norm_exp]
      have hre : (-ψ c z).re ≤ 1 / 2 :=
        (Complex.re_le_norm _).trans (by rw [norm_neg]; exact (norm_ψ_le_quarter hz_big).trans (by norm_num))
      exact (Real.exp_le_exp.mpr hre).trans exp_half_le_two
    have hd_le : ‖deriv (ψ c) z‖ ≤ 16 / ‖w‖ ^ 2 := by
      have hzpos : 0 < ‖z‖ := by linarith [norm_nonneg c]
      refine (norm_deriv_ψ_le hz2).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ‖w‖ * (‖Complex.exp (-ψ c z)‖ * ‖deriv (ψ c) z‖)
        ≤ ‖w‖ * (2 * (16 / ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp_le hd_le (norm_nonneg _) (by norm_num)) (norm_nonneg w)
      _ = 32 / ‖w‖ := by field_simp; ring
      _ ≤ 1 / 2 := by
          unfold R₀ at hw
          rw [div_le_div_iff₀ hwpos (by norm_num)]
          linarith [norm_nonneg c]

lemma exists_unique_base_inv {c w : ℂ} (hw : R₀ c < ‖w‖) :
    ∃! z ∈ closedBall w (‖w‖ / 2), φ c z = w := by
  let S := closedBall w (‖w‖ / 2)
  have hS_closed : IsClosed S := isClosed_closedBall
  have hS_complete : IsComplete S := hS_closed.isComplete
  let fS : S → S := fun z => ⟨Tmap c w z.1, Tmap_mapsTo hw z.2⟩
  have hcontr : ContractingWith (1 / 2 : NNReal) fS := by
    refine ⟨by norm_num, ?_⟩
    intro x y
    exact Tmap_lipschitz hw x.2 y.2
  have : CompleteSpace S := hS_complete.completeSpace_coe
  have : Nonempty S := ⟨⟨w, mem_closedBall_self (by unfold R₀ at hw; linarith [norm_nonneg c])⟩⟩
  let z₀ := hcontr.fixedPoint fS
  refine ⟨z₀.1, ⟨z₀.2, ?_⟩, ?_⟩
  · have hfix : Tmap c w z₀.1 = z₀.1 := congrArg Subtype.val (hcontr.fixedPoint_isFixedPt)
    rw [φ]
    nth_rw 1 [← hfix]
    rw [Tmap, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · intro z ⟨hzS, hφz⟩
    have hfix : Tmap c w z = z := by
      rw [Tmap, ← hφz, φ, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    exact congrArg Subtype.val (hcontr.fixedPoint_unique (x := ⟨z, hzS⟩) (Subtype.ext hfix))

noncomputable def ψ₀ (c w : ℂ) : ℂ :=
  if h : R₀ c < ‖w‖ then Classical.choose (exists_unique_base_inv h).exists else 0

lemma ψ₀_mem_closedBall {c w : ℂ} (hw : R₀ c < ‖w‖) :
    ψ₀ c w ∈ closedBall w (‖w‖ / 2) := by
  rw [ψ₀, dif_pos hw]
  exact (Classical.choose_spec (exists_unique_base_inv hw).exists).1

lemma φ_ψ₀ {c w : ℂ} (hw : R₀ c < ‖w‖) : φ c (ψ₀ c w) = w := by
  rw [ψ₀, dif_pos hw]
  exact (Classical.choose_spec (exists_unique_base_inv hw).exists).2

lemma Tmap_ψ₀ {c w : ℂ} (hw : R₀ c < ‖w‖) : Tmap c w (ψ₀ c w) = ψ₀ c w := by
  rw [Tmap]
  nth_rw 1 [← φ_ψ₀ hw]
  rw [φ, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

lemma norm_ψ₀_sub_le {c w : ℂ} (hw : R₀ c < ‖w‖) : ‖ψ₀ c w - w‖ ≤ 4 := by
  rw [← Tmap_ψ₀ hw]
  exact Tmap_sub_norm_le hw (ψ₀_mem_closedBall hw)

lemma ψ₀_big {c w : ℂ} (hw : R₀ c < ‖w‖) : 4 + ‖c‖ < ‖ψ₀ c w‖ := by
  have hz := ψ₀_mem_closedBall hw
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := norm_sub_norm_le w (ψ₀ c w)
  rw [norm_sub_rev] at h1
  unfold R₀ at hw
  linarith [norm_nonneg c]

lemma ψ₀_eq_of_φ_eq {c w z : ℂ} (hw : R₀ c < ‖w‖)
    (hz : z ∈ closedBall w (‖w‖ / 2)) (hφz : φ c z = w) : z = ψ₀ c w :=
  (exists_unique_base_inv hw).unique ⟨hz, hφz⟩ ⟨ψ₀_mem_closedBall hw, φ_ψ₀ hw⟩

lemma ψ₀_φ_of_G_gt {c z : ℂ} (hG : Real.log (R₀ c) < G c z) :
    ψ₀ c (φ c z) = z := by
  have hzbig : 4 + ‖c‖ < ‖z‖ := big_of_G_gt (by
    refine lt_of_le_of_lt ?_ hG
    apply Real.log_le_log (by linarith [norm_nonneg c])
    unfold R₀; linarith [norm_nonneg c])
  have hw : R₀ c < ‖φ c z‖ := by
    rw [G_eq_log_norm_φ hzbig] at hG
    have hpos : 0 < ‖φ c z‖ := by linarith [one_lt_norm_φ hzbig]
    exact (Real.log_lt_log_iff (R₀_pos c) hpos).mp hG
  have hball : z ∈ closedBall (φ c z) (‖φ c z‖ / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    have hψ_le : ‖-ψ c z‖ ≤ 1 / 4 := by rw [norm_neg]; exact norm_ψ_le_quarter hzbig
    have heq : z - φ c z = φ c z * (Complex.exp (-ψ c z) - 1) := by
      have h1 : φ c z * Complex.exp (-ψ c z) = z := by
        rw [φ, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [mul_sub, mul_one, h1]
    rw [heq, norm_mul]
    have hexp := norm_exp_sub_one_le (hψ_le.trans (by norm_num))
    calc ‖φ c z‖ * ‖Complex.exp (-ψ c z) - 1‖
        ≤ ‖φ c z‖ * (2 * ‖-ψ c z‖) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ ≤ ‖φ c z‖ * (2 * (1 / 4)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ_le (by norm_num)) (norm_nonneg _)
      _ = ‖φ c z‖ / 2 := by ring
  exact (ψ₀_eq_of_φ_eq hw hball rfl).symm

lemma continuousOn_ψ₀ :
    ContinuousOn (fun q : ℂ × ℂ => ψ₀ q.1 q.2) {q : ℂ × ℂ | R₀ q.1 < ‖q.2‖} := by
  intro q hq
  change R₀ q.1 < ‖q.2‖ at hq
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set z₀ := ψ₀ q.1 q.2
  have hz₀_big : 4 + ‖q.1‖ < ‖z₀‖ := ψ₀_big hq
  have hopen_big : IsOpen {r : ℂ × ℂ | 4 + ‖r.1‖ < ‖r.2‖} :=
    isOpen_lt (continuous_const.add continuous_fst.norm) continuous_snd.norm
  have hT_cont : ContinuousAt (fun r : ℂ × ℂ => Tmap r.1 r.2 z₀) q := by
    have hψc : ContinuousAt (fun r : ℂ × ℂ => ψ r.1 z₀) q :=
      (continuousOn_ψ.continuousAt (hopen_big.mem_nhds hz₀_big)).comp
        (f := fun r : ℂ × ℂ => (r.1, z₀))
        (continuous_fst.continuousAt.prodMk continuousAt_const)
    exact continuous_snd.continuousAt.mul (Complex.continuous_exp.continuousAt.comp hψc.neg)
  have hopen_R : IsOpen {r : ℂ × ℂ | R₀ r.1 < ‖r.2‖} :=
    isOpen_lt (continuous_const.mul (continuous_const.add continuous_fst.norm)) continuous_snd.norm
  have hclose_ball : ∀ᶠ r in 𝓝 q, z₀ ∈ closedBall r.2 (‖r.2‖ / 2) := by
    have hlt : dist z₀ q.2 < ‖q.2‖ / 2 := by
      rw [dist_eq_norm]
      exact (norm_ψ₀_sub_le hq).trans_lt (by unfold R₀ at hq; linarith [norm_nonneg q.1])
    have hcont : Continuous (fun r : ℂ × ℂ => dist z₀ r.2 - ‖r.2‖ / 2) :=
      (continuous_const.dist continuous_snd).sub (continuous_snd.norm.div_const 2)
    have hopen_lt : IsOpen {r : ℂ × ℂ | dist z₀ r.2 - ‖r.2‖ / 2 < 0} :=
      isOpen_lt hcont continuous_const
    filter_upwards [hopen_lt.mem_nhds (sub_neg.mpr hlt)] with r hr
    rw [mem_closedBall]
    linarith [show dist z₀ r.2 - ‖r.2‖ / 2 < 0 from hr]
  have hT_close : ∀ᶠ r in 𝓝 q, dist (Tmap r.1 r.2 z₀) (Tmap q.1 q.2 z₀) < ε / 2 :=
    (Metric.tendsto_nhds.mp hT_cont.tendsto) (ε / 2) (half_pos hε)
  have hfix₀ : Tmap q.1 q.2 z₀ = z₀ := Tmap_ψ₀ hq
  have hev : ∀ᶠ r in 𝓝 q, dist (ψ₀ r.1 r.2) z₀ < ε := by
    filter_upwards [hopen_R.mem_nhds hq, hclose_ball, hT_close] with r hr hball hTc
    change R₀ r.1 < ‖r.2‖ at hr
    have hfix_r : Tmap r.1 r.2 (ψ₀ r.1 r.2) = ψ₀ r.1 r.2 := Tmap_ψ₀ hr
    have hlip := (Tmap_lipschitz hr).dist_le_mul (ψ₀ r.1 r.2) (ψ₀_mem_closedBall hr) z₀ hball
    have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe, hfix_r] at hlip
    have htri : dist (ψ₀ r.1 r.2) z₀ ≤
        dist (ψ₀ r.1 r.2) (Tmap r.1 r.2 z₀) + dist (Tmap r.1 r.2 z₀) z₀ := dist_triangle _ _ _
    rw [hfix₀] at hTc
    linarith
  exact (Metric.eventually_nhds_iff.mp hev).imp fun δ ⟨hδ, hball⟩ =>
    ⟨hδ, fun r _ hr => hball hr⟩

lemma differentiableOn_ψ₀_right (c : ℂ) :
    DifferentiableOn ℂ (ψ₀ c) {w : ℂ | R₀ c < ‖w‖} := by
  intro w hw
  change R₀ c < ‖w‖ at hw
  have hopen : IsOpen {u : ℂ | R₀ c < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have hopen_big : IsOpen {z : ℂ | 4 + ‖c‖ < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hzbig : 4 + ‖c‖ < ‖ψ₀ c w‖ := ψ₀_big hw
  have hz20 : 20 * (4 + ‖c‖) < ‖ψ₀ c w‖ := by
    have hz := ψ₀_mem_closedBall hw
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1 := norm_sub_norm_le w (ψ₀ c w); rw [norm_sub_rev] at h1
    unfold R₀ at hw; linarith [norm_nonneg c]
  have hdφ : HasDerivAt (φ c) (deriv (φ c) (ψ₀ c w)) (ψ₀ c w) :=
    ((differentiableOn_φ_right c).differentiableAt (hopen_big.mem_nhds hzbig)).hasDerivAt
  have hd_ne : deriv (φ c) (ψ₀ c w) ≠ 0 := by
    intro h0
    have hlt := norm_deriv_φ_sub_one_lt hz20
    rw [h0, zero_sub, norm_neg, norm_one] at hlt
    linarith
  have hcont : ContinuousAt (ψ₀ c) w := by
    have hopenR : IsOpen {r : ℂ × ℂ | R₀ r.1 < ‖r.2‖} :=
      isOpen_lt (continuous_const.mul (continuous_const.add continuous_fst.norm)) continuous_snd.norm
    exact (continuousOn_ψ₀.continuousAt (hopenR.mem_nhds hw)).comp
      (f := fun u : ℂ => (c, u)) (continuousAt_const.prodMk continuousAt_id)
  have hinv : ∀ᶠ u in 𝓝 w, φ c (ψ₀ c u) = u := by
    filter_upwards [hopen.mem_nhds hw] with u hu
    exact φ_ψ₀ hu
  exact (hdφ.of_local_left_inverse hcont hd_ne hinv).differentiableAt.differentiableWithinAt

/- ### Section 5: Disk logarithm and inductive pullback `ψN` -/

lemma continuousAt_intervalIntegral_of_continuous {a b : ℝ} (hab : a ≤ b)
    {H : ℂ × ℂ → ℝ → ℂ} {U : Set (ℂ × ℂ)} {q₀ : ℂ × ℂ}
    (hU : IsOpen U) (hq₀ : q₀ ∈ U)
    (hH : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => H p.1 p.2) (U ×ˢ Icc a b)) :
    ContinuousAt (fun q => ∫ t in a..b, H q t) q₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hU q₀ hq₀
  have hcb : closedBall q₀ (δ / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hδpos)).trans hball
  let K : Set ((ℂ × ℂ) × ℝ) := closedBall q₀ (δ / 2) ×ˢ Icc a b
  have hK : IsCompact K := (isCompact_closedBall q₀ (δ / 2)).prod isCompact_Icc
  have hHK : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => H p.1 p.2) K :=
    hH.mono (Set.prod_mono hcb Subset.rfl)
  have hunif : UniformContinuousOn (fun p : (ℂ × ℂ) × ℝ => H p.1 p.2) K :=
    hK.uniformContinuousOn_of_continuous hHK
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (b - a + 1)) (div_pos hε hden)
  refine ⟨min (δ / 2) η, lt_min (half_pos hδpos) hηpos, fun q hq => ?_⟩
  have hqK : q ∈ closedBall q₀ (δ / 2) := by
    rw [mem_closedBall]; exact (lt_of_lt_of_le hq (min_le_left _ _)).le
  have hq0K : q₀ ∈ closedBall q₀ (δ / 2) := mem_closedBall_self (half_pos hδpos).le
  have hint_q : IntervalIntegrable (H q) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hHK.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hqK, ht⟩)
  have hint_0 : IntervalIntegrable (H q₀) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact hHK.comp (continuousOn_const.prodMk continuousOn_id) (fun t ht => ⟨hq0K, ht⟩)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_q hint_0]
  have hbd : ∀ t ∈ uIoc a b, ‖H q t - H q₀ t‖ ≤ ε / (b - a + 1) := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    have htI : t ∈ Icc a b := Ioc_subset_Icc_self ht
    have hdist : dist (q, t) (q₀, t) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le hq (min_le_right _ _)
    rw [← dist_eq_norm]
    exact (hη (q, t) ⟨hqK, htI⟩ (q₀, t) ⟨hq0K, htI⟩ hdist).le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  calc ‖∫ t in a..b, (H q t - H q₀ t)‖ ≤ (ε / (b - a + 1)) * (b - a) := hle
    _ < (ε / (b - a + 1)) * (b - a + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε hden)
    _ = ε := div_mul_cancel₀ ε hden.ne'

lemma continuousOn_deriv_param {U : Set ℂ} {ρ : ℝ} {g : ℂ → ℂ → ℂ}
    (hU : IsOpen U) (_hρ : 0 < ρ)
    (hcont : ContinuousOn (fun q : ℂ × ℂ => g q.1 q.2) (U ×ˢ ball 0 ρ))
    (hdiff : ∀ c ∈ U, DifferentiableOn ℂ (g c) (ball 0 ρ)) :
    ContinuousOn (fun q : ℂ × ℂ => deriv (g q.1) q.2) (U ×ˢ ball 0 ρ) := by
  intro q₀ hq₀
  have hc₀ : q₀.1 ∈ U := hq₀.1
  have hζ₀ : ‖q₀.2‖ < ρ := by simpa [mem_ball_zero_iff] using hq₀.2
  set r₁ : ℝ := (‖q₀.2‖ + ρ) / 2
  have hr₁_gt : ‖q₀.2‖ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < ρ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg _) hr₁_gt
  have hcb : closedBall (0 : ℂ) r₁ ⊆ ball 0 ρ := closedBall_subset_ball hr₁_lt
  let V : Set (ℂ × ℂ) := U ×ˢ ball 0 r₁
  have hV_open : IsOpen V := hU.prod isOpen_ball
  have hq₀V : q₀ ∈ V := ⟨hc₀, by simpa [mem_ball_zero_iff] using hr₁_gt⟩
  let H : ℂ × ℂ → ℝ → ℂ := fun q θ =>
    deriv (circleMap 0 r₁) θ * (((circleMap 0 r₁ θ - q.2) ^ 2)⁻¹ * g q.1 (circleMap 0 r₁ θ))
  have hH_cont : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => H p.1 p.2) (V ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
    intro p hp
    have hqV : p.1 ∈ V := hp.1
    have hsub_ne : circleMap 0 r₁ p.2 - p.1.2 ≠ 0 := by
      intro h0
      have heq : circleMap 0 r₁ p.2 = p.1.2 := sub_eq_zero.mp h0
      have h1 : ‖circleMap 0 r₁ p.2‖ = r₁ := by simp [circleMap, abs_of_pos hr₁_pos]
      have h2 : ‖p.1.2‖ < r₁ := by simpa [mem_ball_zero_iff] using hqV.2
      rw [heq] at h1; linarith
    have hcm_cont : Continuous (fun r : (ℂ × ℂ) × ℝ => circleMap 0 r₁ r.2) :=
      (continuous_circleMap 0 r₁).comp continuous_snd
    have hdcm_cont : Continuous (fun r : (ℂ × ℂ) × ℝ => deriv (circleMap 0 r₁) r.2) := by
      have : (fun θ => deriv (circleMap 0 r₁) θ) = fun θ => circleMap 0 r₁ θ * Complex.I := by
        funext θ; exact deriv_circleMap 0 r₁ θ
      simp only [this]
      exact hcm_cont.mul continuous_const
    have hcm_mem : (p.1.1, circleMap 0 r₁ p.2) ∈ U ×ˢ ball 0 ρ :=
      ⟨hqV.1, hcb (by rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr₁_pos])⟩
    have hg_at : ContinuousAt (fun r : (ℂ × ℂ) × ℝ => g r.1.1 (circleMap 0 r₁ r.2)) p :=
      (hcont.continuousAt ((hU.prod isOpen_ball).mem_nhds hcm_mem)).comp
        (f := fun r : (ℂ × ℂ) × ℝ => (r.1.1, circleMap 0 r₁ r.2))
        ((continuous_fst.comp continuous_fst).continuousAt.prodMk hcm_cont.continuousAt)
    have hinv_at : ContinuousAt (fun r : (ℂ × ℂ) × ℝ => ((circleMap 0 r₁ r.2 - r.1.2) ^ 2)⁻¹) p :=
      ((hcm_cont.continuousAt.sub (continuous_snd.comp continuous_fst).continuousAt).pow 2).inv₀
        (pow_ne_zero 2 hsub_ne)
    exact (hdcm_cont.continuousAt.mul (hinv_at.mul hg_at)).continuousWithinAt
  have hint_cont : ContinuousAt (fun q => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), H q θ) q₀ :=
    continuousAt_const.mul (continuousAt_intervalIntegral_of_continuous (by positivity) hV_open hq₀V hH_cont)
  have heq : (fun q : ℂ × ℂ => deriv (g q.1) q.2) =ᶠ[𝓝 q₀]
      (fun q => (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), H q θ) := by
    filter_upwards [hV_open.mem_nhds hq₀V] with q hq
    have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      isOpen_ball hcb (hdiff q.1 hq.1) hq.2
    rw [← hcauchy, circleIntegral]
    simp only [smul_eq_mul, H]
  exact (hint_cont.congr heq.symm).continuousWithinAt

noncomputable def L_disk (g : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ζ * (deriv g ((t : ℂ) * ζ) / g ((t : ℂ) * ζ))

lemma L_disk_zero (g : ℂ → ℂ) : L_disk g 0 = 0 := by
  simp [L_disk]

lemma hasDerivAt_L_disk {ρ : ℝ} {g : ℂ → ℂ} (_hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hgnz : ∀ ζ ∈ ball 0 ρ, g ζ ≠ 0)
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ ball 0 ρ) :
    HasDerivAt (L_disk g) (deriv g ζ₀ / g ζ₀) ζ₀ := by
  let h : ℂ → ℂ := fun w => deriv g w / g w
  have hg_an : AnalyticOnNhd ℂ g (ball 0 ρ) := hg.analyticOnNhd isOpen_ball
  have hdg_an : AnalyticOnNhd ℂ (deriv g) (ball 0 ρ) := hg_an.deriv
  have hh_an : AnalyticOnNhd ℂ h (ball 0 ρ) := fun w hw => (hdg_an w hw).div (hg_an w hw) (hgnz w hw)
  have hh_diff : DifferentiableOn ℂ h (ball 0 ρ) := hh_an.differentiableOn
  have hdh_cont : ContinuousOn (deriv h) (ball 0 ρ) := hh_an.deriv.continuousOn
  have hζ₀_lt : ‖ζ₀‖ < ρ := by simpa [mem_ball_zero_iff] using hζ₀
  set δ : ℝ := (ρ - ‖ζ₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcb_ball : closedBall ζ₀ δ ⊆ ball 0 ρ := by
    intro w hw
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hw
    have htri : ‖w‖ ≤ ‖w - ζ₀‖ + ‖ζ₀‖ := by
      simpa using norm_add_le (w - ζ₀) ζ₀
    dsimp [δ] at hw; linarith
  have hscale_mem : ∀ ζ ∈ closedBall ζ₀ δ, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ζ ∈ ball 0 ρ := by
    intro ζ hζ t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hζ_lt : ‖ζ‖ < ρ := by simpa [mem_ball_zero_iff] using hcb_ball hζ
    calc t * ‖ζ‖ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg ζ)
      _ = ‖ζ‖ := one_mul _
      _ < ρ := hζ_lt
  let F : ℂ → ℝ → ℂ := fun ζ t => ζ * h ((t : ℂ) * ζ)
  let F' : ℂ → ℝ → ℂ := fun ζ t => h ((t : ℂ) * ζ) + ζ * (deriv h ((t : ℂ) * ζ) * (t : ℂ))
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (closedBall ζ₀ δ ×ˢ Icc (0 : ℝ) 1) := by
    have hmul : Continuous (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    have hmaps : MapsTo (fun p : ℂ × ℝ => (p.2 : ℂ) * p.1)
        (closedBall ζ₀ δ ×ˢ Icc (0 : ℝ) 1) (ball 0 ρ) := fun p hp => hscale_mem p.1 hp.1 p.2 hp.2
    have h1 := hh_diff.continuousOn.comp hmul.continuousOn hmaps
    have h2 := hdh_cont.comp hmul.continuousOn hmaps
    exact h1.add (continuous_fst.continuousOn.mul (h2.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn))
  have hK : IsCompact (closedBall ζ₀ δ ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall ζ₀ δ).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont
  have hderiv_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
    (F := F) (F' := F') (bound := fun _ => M) (s := ball ζ₀ δ) (x₀ := ζ₀)
    (isOpen_ball.mem_nhds (mem_ball_self hδ))
    (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with ζ hζ
      rw [uIoc_of_le zero_le_one]
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * ζ) (Ioc 0 1) (ball 0 ρ) :=
        fun t ht => hscale_mem ζ (ball_subset_closedBall hζ) t (Ioc_subset_Icc_self ht)
      have hc : ContinuousOn (F ζ) (Ioc 0 1) :=
        continuousOn_const.mul (hh_diff.continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps)
      exact hc.aestronglyMeasurable measurableSet_Ioc)
    (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * ζ₀) (Icc 0 1) (ball 0 ρ) :=
        fun t ht => hscale_mem ζ₀ (mem_closedBall_self hδ.le) t ht
      exact continuousOn_const.mul (hh_diff.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps))
    (by
      have hcF' : ContinuousOn (fun t : ℝ => F' ζ₀ t) (Icc 0 1) :=
        hF'_cont.comp (f := fun t : ℝ => (ζ₀, t)) (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨mem_closedBall_self hδ.le, ht⟩)
      rw [uIoc_of_le zero_le_one]
      exact (hcF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun t ht ζ hζ => by
      rw [uIoc_of_le zero_le_one] at ht
      exact hM (ζ, t) ⟨ball_subset_closedBall hζ, Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht ζ hζ => by
      rw [uIoc_of_le zero_le_one] at ht
      have hmem : (t : ℂ) * ζ ∈ ball 0 ρ := hscale_mem ζ (ball_subset_closedBall hζ) t (Ioc_subset_Icc_self ht)
      have hdh : HasDerivAt h (deriv h ((t : ℂ) * ζ)) ((t : ℂ) * ζ) :=
        (hh_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun w : ℂ => (t : ℂ) * w) ((t : ℂ) * 1) ζ :=
        (hasDerivAt_id ζ).const_mul (t : ℂ)
      have hcomp : HasDerivAt (fun w : ℂ => h ((t : ℂ) * w)) (deriv h ((t : ℂ) * ζ) * (t : ℂ)) ζ :=
        (hdh.comp ζ hlin).congr_deriv (by ring)
      exact ((hasDerivAt_id ζ).mul hcomp).congr_deriv (by dsimp [F']; ring))
  have hFTC : (∫ t in (0 : ℝ)..1, F' ζ₀ t) = h ζ₀ := by
    have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s : ℂ) * h ((s : ℂ) * ζ₀)) (F' ζ₀ t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hmem : (t : ℂ) * ζ₀ ∈ ball 0 ρ := hscale_mem ζ₀ (mem_closedBall_self hδ.le) t ht
      have hdh : HasDerivAt h (deriv h ((t : ℂ) * ζ₀)) ((t : ℂ) * ζ₀) :=
        (hh_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      have hcomp : HasDerivAt (fun s : ℝ => h ((s : ℂ) * ζ₀)) (deriv h ((t : ℂ) * ζ₀) * ζ₀) t := by
        have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * ζ₀) (1 * ζ₀) t := hofR.mul_const ζ₀
        have h3 := (hdh.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
        refine h3.congr_deriv ?_
        simp [mul_comm]
      have hprod := hofR.mul hcomp
      refine hprod.congr_deriv ?_
      simp only [F']; ring
    have hintF' : IntervalIntegrable (F' ζ₀) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact hF'_cont.comp (f := fun t : ℝ => (ζ₀, t)) (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨mem_closedBall_self hδ.le, ht⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hintF']
    simp
  have hL_eq : L_disk g = fun ζ => ∫ t in (0 : ℝ)..1, F ζ t := rfl
  rw [hL_eq]
  exact hderiv_int.2.congr_deriv hFTC

lemma exp_L_disk {ρ : ℝ} {g : ℂ → ℂ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hg0 : g 0 = 1)
    (hgnz : ∀ ζ ∈ ball 0 ρ, g ζ ≠ 0) {ζ : ℂ} (hζ : ζ ∈ ball 0 ρ) :
    Complex.exp (L_disk g ζ) = g ζ := by
  let u : ℂ → ℂ := fun w => g w * Complex.exp (-L_disk g w)
  have hu_deriv : ∀ w ∈ ball 0 ρ, HasDerivAt u 0 w := by
    intro w hw
    have hdg : HasDerivAt g (deriv g w) w := (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hdL : HasDerivAt (L_disk g) (deriv g w / g w) w := hasDerivAt_L_disk hρ hg hgnz hw
    have hdexp : HasDerivAt (fun z => Complex.exp (-L_disk g z))
        (Complex.exp (-L_disk g w) * (-(deriv g w / g w))) w :=
      (Complex.hasDerivAt_exp (-L_disk g w)).comp w hdL.neg
    refine (hdg.mul hdexp).congr_deriv ?_
    have hne : g w ≠ 0 := hgnz w hw
    field_simp [hne]; ring
  have hu_const : u ζ = u 0 :=
    (convex_ball (0 : ℂ) ρ).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hu_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw, (hu_deriv w hw).hasFDerivAt.fderiv]
        ext; simp)
      hζ (mem_ball_self hρ)
  have hu0 : u 0 = 1 := by simp [u, hg0, L_disk_zero]
  rw [hu0] at hu_const
  calc Complex.exp (L_disk g ζ) = 1 * Complex.exp (L_disk g ζ) := (one_mul _).symm
    _ = u ζ * Complex.exp (L_disk g ζ) := by rw [hu_const]
    _ = g ζ * (Complex.exp (-L_disk g ζ) * Complex.exp (L_disk g ζ)) := by dsimp [u]; ring
    _ = g ζ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

lemma continuousOn_L_disk_param {U : Set ℂ} {ρ : ℝ} {g : ℂ → ℂ → ℂ}
    (hU : IsOpen U) (hρ : 0 < ρ)
    (hcont : ContinuousOn (fun q : ℂ × ℂ => g q.1 q.2) (U ×ˢ ball 0 ρ))
    (hdiff : ∀ c ∈ U, DifferentiableOn ℂ (g c) (ball 0 ρ))
    (hgnz : ∀ c ∈ U, ∀ ζ ∈ ball 0 ρ, g c ζ ≠ 0) :
    ContinuousOn (fun q : ℂ × ℂ => L_disk (g q.1) q.2) (U ×ˢ ball 0 ρ) := by
  have hd_cont : ContinuousOn (fun q : ℂ × ℂ => deriv (g q.1) q.2) (U ×ˢ ball 0 ρ) :=
    continuousOn_deriv_param hU hρ hcont hdiff
  intro q₀ hq₀
  let H : ℂ × ℂ → ℝ → ℂ := fun q t => q.2 * (deriv (g q.1) ((t : ℂ) * q.2) / g q.1 ((t : ℂ) * q.2))
  have hH_cont : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => H p.1 p.2) ((U ×ˢ ball 0 ρ) ×ˢ Icc (0 : ℝ) 1) := by
    have hmap : Continuous (fun p : (ℂ × ℂ) × ℝ => (p.1.1, (p.2 : ℂ) * p.1.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_snd.comp continuous_fst))
    have hmaps : MapsTo (fun p : (ℂ × ℂ) × ℝ => (p.1.1, (p.2 : ℂ) * p.1.2))
        ((U ×ˢ ball 0 ρ) ×ˢ Icc (0 : ℝ) 1) (U ×ˢ ball 0 ρ) := by
      intro p hp
      refine ⟨hp.1.1, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.2.1]
      have hlt : ‖p.1.2‖ < ρ := by simpa [mem_ball_zero_iff] using hp.1.2
      calc p.2 * ‖p.1.2‖ ≤ 1 * ‖p.1.2‖ := mul_le_mul_of_nonneg_right hp.2.2 (norm_nonneg _)
        _ < ρ := by simpa using hlt
    have h1 := hd_cont.comp hmap.continuousOn hmaps
    have h2 := hcont.comp hmap.continuousOn hmaps
    have hdiv : ContinuousOn (fun p : (ℂ × ℂ) × ℝ => deriv (g p.1.1) ((p.2 : ℂ) * p.1.2) / g p.1.1 ((p.2 : ℂ) * p.1.2))
        ((U ×ˢ ball 0 ρ) ×ˢ Icc (0 : ℝ) 1) :=
      h1.div h2 (fun p hp => hgnz p.1.1 (hmaps hp).1 ((p.2 : ℂ) * p.1.2) (hmaps hp).2)
    exact (continuous_snd.comp continuous_fst).continuousOn.mul hdiv
  exact (continuousAt_intervalIntegral_of_continuous zero_le_one (hU.prod isOpen_ball) hq₀ hH_cont).continuousWithinAt

lemma isConnected_norm_gt (R : ℝ) (hR : 0 ≤ R) : IsConnected {w : ℂ | R < ‖w‖} := by
  refine ⟨⟨((R + 1 : ℝ) : ℂ), ?_⟩, ?_⟩
  · change R < ‖((R + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U V hU hV hsub hdisj
    -- Show every point in {R < ‖w‖} is in the same part as ((R + 1) : ℂ)
    have hrad : ∀ (w : ℂ) (M : ℝ), R < ‖w‖ → ‖w‖ ≤ M →
        (w ∈ U ↔ ((M / ‖w‖ : ℝ) : ℂ) * w ∈ U) := by
      intro w M hw hM
      let γ : ℝ → ℂ := fun t => ((1 + t * (M / ‖w‖ - 1) : ℝ) : ℂ) * w
      have hγ_cont : Continuous γ :=
        (Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const
      have hγ_sub : γ '' Icc (0 : ℝ) 1 ⊆ {z : ℂ | R < ‖z‖} := by
        rintro _ ⟨t, ht, rfl⟩
        change R < ‖γ t‖
        rw [norm_mul, Complex.norm_real]
        have hwpos : 0 < ‖w‖ := by linarith
        have hratio : 1 ≤ M / ‖w‖ := (one_le_div hwpos).mpr hM
        have h1 : 1 ≤ 1 + t * (M / ‖w‖ - 1) := by nlinarith [ht.1]
        rw [Real.norm_of_nonneg (by linarith)]
        nlinarith
      have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
        isPreconnected_Icc.image γ hγ_cont.continuousOn
      have hγ_disj : (γ '' Icc (0 : ℝ) 1) ∩ (U ∩ V) = ∅ :=
        Set.subset_empty_iff.mp (hdisj ▸ Set.inter_subset_inter_left (U ∩ V) hγ_sub)
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hconn) U V hU hV (hγ_sub.trans hsub)
          hγ_disj with hIU | hIV
      · have h0 : γ 0 ∈ U := hIU ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        have h1 : γ 1 ∈ U := hIU ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        simp only [γ, zero_mul, add_zero, Complex.ofReal_one, one_mul, add_sub_cancel] at h0 h1
        exact ⟨fun _ => h1, fun _ => h0⟩
      · have h0 : γ 0 ∈ V := hIV ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
        have h1 : γ 1 ∈ V := hIV ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
        simp only [γ, zero_mul, add_zero, Complex.ofReal_one, one_mul, add_sub_cancel] at h0 h1
        have h0n : w ∉ U := fun h => Set.eq_empty_iff_forall_notMem.mp hdisj w ⟨hw, h, h0⟩
        have h1n : ((M / ‖w‖ : ℝ) : ℂ) * w ∉ U := fun h => by
          have hm : R < ‖((M / ‖w‖ : ℝ) : ℂ) * w‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
            rw [div_mul_cancel₀ M (by linarith)]; linarith
          exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨hm, h, h1⟩
        exact ⟨fun h => (h0n h).elim, fun h => (h1n h).elim⟩
    have hsphere : ∀ M : ℝ, R < M → ∀ z₁ z₂ : ℂ, ‖z₁‖ = M → ‖z₂‖ = M → (z₁ ∈ U ↔ z₂ ∈ U) := by
      intro M hM z₁ z₂ hz₁ hz₂
      have hsp_sub : sphere (0 : ℂ) M ⊆ {z : ℂ | R < ‖z‖} := fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; change R < ‖z‖; linarith
      have hsp_conn : IsPreconnected (sphere (0 : ℂ) M) :=
        (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) (by linarith)).isPreconnected
      have hm1 : z₁ ∈ sphere (0 : ℂ) M := by simpa [mem_sphere_zero_iff_norm] using hz₁
      have hm2 : z₂ ∈ sphere (0 : ℂ) M := by simpa [mem_sphere_zero_iff_norm] using hz₂
      have hsp_disj : sphere (0 : ℂ) M ∩ (U ∩ V) = ∅ :=
        Set.subset_empty_iff.mp (hdisj ▸ Set.inter_subset_inter_left (U ∩ V) hsp_sub)
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hsp_conn) U V hU hV (hsp_sub.trans hsub)
          hsp_disj with hSU | hSV
      · exact ⟨fun _ => hSU hm2, fun _ => hSU hm1⟩
      · have h1n : z₁ ∉ U := fun h => Set.eq_empty_iff_forall_notMem.mp hdisj z₁ ⟨hsp_sub hm1, h, hSV hm1⟩
        have h2n : z₂ ∉ U := fun h => Set.eq_empty_iff_forall_notMem.mp hdisj z₂ ⟨hsp_sub hm2, h, hSV hm2⟩
        exact ⟨fun h => (h1n h).elim, fun h => (h2n h).elim⟩
    have hall : ∀ w₁ w₂ : ℂ, R < ‖w₁‖ → R < ‖w₂‖ → (w₁ ∈ U ↔ w₂ ∈ U) := by
      intro w₁ w₂ hw₁ hw₂
      set M := max ‖w₁‖ ‖w₂‖
      have hM : R < M := lt_of_lt_of_le hw₁ (le_max_left _ _)
      have h1 : ‖((M / ‖w₁‖ : ℝ) : ℂ) * w₁‖ = M := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
        exact div_mul_cancel₀ M (by linarith)
      have h2 : ‖((M / ‖w₂‖ : ℝ) : ℂ) * w₂‖ = M := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
        exact div_mul_cancel₀ M (by linarith)
      rw [hrad w₁ M hw₁ (le_max_left _ _), hsphere M hM _ _ h1 h2, ← hrad w₂ M hw₂ (le_max_right _ _)]
    set w₀ : ℂ := ((R + 1 : ℝ) : ℂ)
    have hw₀ : R < ‖w₀‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    rcases hsub hw₀ with hw₀U | hw₀V
    · left; intro w hw; exact (hall w w₀ hw hw₀).2 hw₀U
    · right; intro w hw
      have hwnU : w ∉ U := fun h => Set.eq_empty_iff_forall_notMem.mp hdisj w₀ ⟨hw₀, (hall w w₀ hw hw₀).1 h, hw₀V⟩
      rcases hsub hw with h | h
      · exact (hwnU h).elim
      · exact h

lemma sign_const_on_norm_gt {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ} {s : ℂ}
    (hf_cont : ContinuousOn f {w : ℂ | R < ‖w‖})
    (hf_pm : ∀ w, R < ‖w‖ → f w = 1 ∨ f w = -1)
    (h_one : ∃ w₀, R < ‖w₀‖ ∧ f w₀ = s) :
    ∀ w, R < ‖w‖ → f w = s := by
  have hconn := (isConnected_norm_gt R hR).isPreconnected
  have himg := hconn.image f hf_cont
  have hsub : f '' {w : ℂ | R < ‖w‖} ⊆ ({1} : Set ℂ) ∪ ({-1} : Set ℂ) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hf_pm w hw
  have hdisj : f '' {w : ℂ | R < ‖w‖} ∩ (({1} : Set ℂ) ∩ {-1}) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hx1 hxm1
    have : (1 : ℂ) = -1 := hx1.symm.trans hxm1
    norm_num at this
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp himg) {1} {-1}
      isClosed_singleton isClosed_singleton hsub hdisj with h1 | hm1
  · obtain ⟨w₀, hw₀, hfw₀⟩ := h_one
    have hs1 : s = 1 := by simpa [mem_singleton_iff] using h1 ⟨w₀, hw₀, hfw₀⟩
    intro w hw
    rw [hs1]; exact h1 ⟨w, hw, rfl⟩
  · obtain ⟨w₀, hw₀, hfw₀⟩ := h_one
    have hsm1 : s = -1 := by simpa [mem_singleton_iff] using hm1 ⟨w₀, hw₀, hfw₀⟩
    intro w hw
    rw [hsm1]; exact hm1 ⟨w, hw, rfl⟩

/- ### Section 5b: Recursive pullback `ψN k c w` -/

lemma iter_neg_sq (c z : ℂ) (k : ℕ) : (iter c k (-z)) ^ 2 = (iter c k z) ^ 2 := by
  cases k with
  | zero => simp [iter_zero]
  | succ k =>
    simp only [iter_succ', neg_sq]

lemma ψ_neg (c z : ℂ) : ψ c (-z) = ψ c z := by
  simp only [ψ, ψTerm, iter_neg_sq]

lemma φ_neg (c z : ℂ) : φ c (-z) = -φ c z := by
  simp only [φ, ψ_neg, neg_mul]

lemma ψ₀_neg {c w : ℂ} (hw : R₀ c < ‖w‖) : ψ₀ c (-w) = -ψ₀ c w := by
  have hw' : R₀ c < ‖-w‖ := by rwa [norm_neg]
  have hball : -ψ₀ c w ∈ closedBall (-w) (‖-w‖ / 2) := by
    have h := ψ₀_mem_closedBall hw
    rw [mem_closedBall, dist_eq_norm] at h ⊢
    rw [norm_neg, show -ψ₀ c w - -w = -(ψ₀ c w - w) by ring, norm_neg]
    exact h
  have hφ : φ c (-ψ₀ c w) = -w := by rw [φ_neg, φ_ψ₀ hw]
  exact (ψ₀_eq_of_φ_eq hw' hball hφ).symm

lemma G_zero_lt_log_R₀ (c : ℂ) : G c 0 < Real.log (R₀ c) := by
  have h1 : G c 0 ≤ Real.log (2 * max 2 (max ‖c‖ ‖(0 : ℂ)‖)) := G_le_log c 0
  have h2 : 2 * max 2 (max ‖c‖ ‖(0 : ℂ)‖) < R₀ c := by
    unfold R₀
    have : max 2 (max ‖c‖ ‖(0 : ℂ)‖) ≤ 4 + ‖c‖ := by
      rw [norm_zero]
      exact max_le (by linarith [norm_nonneg c]) (max_le (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c]))
    linarith [norm_nonneg c]
  exact lt_of_le_of_lt h1 (Real.log_lt_log (by
    have : (2 : ℝ) ≤ max 2 (max ‖c‖ ‖(0 : ℂ)‖) := le_max_left _ _
    linarith) h2)

lemma G_c_lt_log_R₀ (c : ℂ) : G c c < Real.log (R₀ c) := by
  have h1 : G c c ≤ Real.log (2 * max 2 (max ‖c‖ ‖c‖)) := G_le_log c c
  have h2 : 2 * max 2 (max ‖c‖ ‖c‖) < R₀ c := by
    unfold R₀
    have : max 2 (max ‖c‖ ‖c‖) ≤ 4 + ‖c‖ :=
      max_le (by linarith [norm_nonneg c]) (max_le (by linarith [norm_nonneg c]) (by linarith [norm_nonneg c]))
    linarith [norm_nonneg c]
  exact lt_of_le_of_lt h1 (Real.log_lt_log (by
    have : (2 : ℝ) ≤ max 2 (max ‖c‖ ‖c‖) := le_max_left _ _
    linarith) h2)

noncomputable def rad (k : ℕ) (c : ℂ) : ℝ :=
  max (Real.log (R₀ c) / (2 : ℝ) ^ k) (G c 0)

lemma rad_zero (c : ℂ) : rad 0 c = Real.log (R₀ c) := by
  simp only [rad, pow_zero, div_one, max_eq_left (G_zero_lt_log_R₀ c).le]

lemma rad_pos (k : ℕ) (c : ℂ) : 0 < rad k c := by
  refine lt_of_lt_of_le ?_ (le_max_left _ _)
  have hR1 : 1 < R₀ c := by unfold R₀; linarith [norm_nonneg c]
  exact div_pos (Real.log_pos hR1) (by positivity)

lemma rad_le_two_mul_rad_succ (k : ℕ) (c : ℂ) : rad k c ≤ 2 * rad (k + 1) c := by
  unfold rad
  have h1 : Real.log (R₀ c) / (2 : ℝ) ^ k = 2 * (Real.log (R₀ c) / (2 : ℝ) ^ (k + 1)) := by
    rw [pow_succ]; field_simp
  have hGnn : 0 ≤ G c 0 := by
    by_cases h : Escapes c 0
    · exact (G_pos h).le
    · rw [G_eq_zero_of_not_escapes h]
  refine max_le ?_ ?_
  · rw [h1]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  · calc G c 0 ≤ 2 * G c 0 := by linarith
      _ ≤ 2 * max (Real.log (R₀ c) / (2 : ℝ) ^ (k + 1)) (G c 0) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

lemma G_c_le_two_mul_rad_succ (k : ℕ) (c : ℂ) : G c c ≤ 2 * rad (k + 1) c := by
  rw [G_c_eq_two_G_zero]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

lemma rad_le_log_R₀ (k : ℕ) (c : ℂ) : rad k c ≤ Real.log (R₀ c) := by
  unfold rad
  have hR1 : 0 ≤ Real.log (R₀ c) := Real.log_nonneg (by unfold R₀; linarith [norm_nonneg c])
  refine max_le ?_ (G_zero_lt_log_R₀ c).le
  exact div_le_self hR1 (one_le_pow₀ (by norm_num))

lemma continuousOn_rad (k : ℕ) : ContinuousOn (rad k) mandelbrotSetᶜ := by
  have hR : Continuous (fun c : ℂ => Real.log (R₀ c) / (2 : ℝ) ^ k) :=
    ((continuous_const.mul (continuous_const.add continuous_norm)).log (fun c => (R₀_pos c).ne')).div_const _
  have hG0 : ContinuousOn (fun c : ℂ => G c 0) mandelbrotSetᶜ :=
    continuousOn_G.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun c hc => (escapes_zero_iff c).2 hc)
  exact continuous_max.comp_continuousOn (hR.continuousOn.prodMk hG0)

lemma log_norm_gt_iff {r : ℝ} (hr : 0 < r) (w : ℂ) :
    r < Real.log ‖w‖ ↔ Real.exp r < ‖w‖ := by
  constructor
  · intro h
    by_cases hw : w = 0
    · rw [hw, norm_zero, Real.log_zero] at h; linarith
    · exact (Real.lt_log_iff_exp_lt (norm_pos_iff.mpr hw)).mp h
  · intro h
    have hwpos : 0 < ‖w‖ := lt_trans (Real.exp_pos r) h
    exact (Real.lt_log_iff_exp_lt hwpos).mpr h

lemma one_lt_norm_of_rad_lt {k : ℕ} {c w : ℂ} (hw : rad k c < Real.log ‖w‖) : 1 < ‖w‖ := by
  have h := (log_norm_gt_iff (rad_pos k c) w).mp hw
  exact lt_trans (Real.one_lt_exp_iff.mpr (rad_pos k c)) h

noncomputable def gStep (f : ℂ → ℂ → ℂ) (c ζ : ℂ) : ℂ :=
  if ζ = 0 then 1 else (f c (1 / ζ ^ 2) - c) * ζ ^ 2

noncomputable def ψN : ℕ → ℂ → ℂ → ℂ
  | 0, c, w => ψ₀ c w
  | k + 1, c, w => w * Complex.exp (L_disk (gStep (ψN k) c) (1 / w) / 2)

lemma ψ₀_p {c w : ℂ} (hw : R₀ c < ‖w‖) : (ψ₀ c w) ^ 2 + c = ψ₀ c (w ^ 2) := by
  have hzbig : 4 + ‖c‖ < ‖ψ₀ c w‖ := ψ₀_big hw
  have hφ : φ c ((ψ₀ c w) ^ 2 + c) = w ^ 2 := by rw [φ_p hzbig, φ_ψ₀ hw]
  have hG : Real.log (R₀ c) < G c ((ψ₀ c w) ^ 2 + c) := by
    rw [G_p, G_eq_log_norm_φ hzbig, φ_ψ₀ hw]
    have hlog : Real.log (R₀ c) < Real.log ‖w‖ := Real.log_lt_log (R₀_pos c) hw
    have hpos : 0 < Real.log (R₀ c) := Real.log_pos (by unfold R₀; linarith [norm_nonneg c])
    linarith
  have := ψ₀_φ_of_G_gt hG
  rw [hφ] at this
  exact this.symm

structure PsiSpec (k : ℕ) : Prop where
  diff : ∀ c, DifferentiableOn ℂ (ψN k c) {w | rad k c < Real.log ‖w‖}
  cont : ContinuousOn (fun q : ℂ × ℂ => ψN k q.1 q.2)
    {q : ℂ × ℂ | q.1 ∈ mandelbrotSetᶜ ∧ rad k q.1 < Real.log ‖q.2‖}
  agree : ∀ c w, R₀ c < ‖w‖ → ψN k c w = ψ₀ c w
  G_eq : ∀ c w, rad k c < Real.log ‖w‖ → G c (ψN k c w) = Real.log ‖w‖
  odd : ∀ c w, rad k c < Real.log ‖w‖ → ψN k c (-w) = -ψN k c w
  bij : ∀ c, BijOn (ψN k c) {w | rad k c < Real.log ‖w‖} {z | rad k c < G c z}
  iter_eq : ∀ c w, rad k c < Real.log ‖w‖ → iter c k (ψN k c w) = ψ₀ c (w ^ (2 ^ k))
  func_self : ∀ c w, rad k c < Real.log ‖w‖ → (ψN k c w) ^ 2 + c = ψN k c (w ^ 2)
  agree_prev : ∀ (m : ℕ), m ≤ k → ∀ c w, rad m c < Real.log ‖w‖ → ψN k c w = ψN m c w

lemma ψN_spec (k : ℕ) : PsiSpec k := by
  induction k with
  | zero =>
    have hdom : ∀ c : ℂ, {w : ℂ | rad 0 c < Real.log ‖w‖} = {w : ℂ | R₀ c < ‖w‖} := by
      intro c; ext w
      have hpos : 0 < Real.log (R₀ c) := Real.log_pos (by unfold R₀; linarith [norm_nonneg c])
      change rad 0 c < Real.log ‖w‖ ↔ R₀ c < ‖w‖
      rw [rad_zero, log_norm_gt_iff hpos, Real.exp_log (R₀_pos c)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; rw [hdom c]; exact differentiableOn_ψ₀_right c
    · refine continuousOn_ψ₀.mono ?_
      intro q hq
      have : q.2 ∈ {w : ℂ | rad 0 q.1 < Real.log ‖w‖} := hq.2
      rw [hdom q.1] at this
      exact this
    · intro c w _; rfl
    · intro c w hw
      have hw' : R₀ c < ‖w‖ := by
        have : w ∈ {w : ℂ | rad 0 c < Real.log ‖w‖} := hw
        rwa [hdom c] at this
      rw [ψN, G_eq_log_norm_φ (ψ₀_big hw'), φ_ψ₀ hw']
    · intro c w hw
      have hw' : R₀ c < ‖w‖ := by
        have : w ∈ {w : ℂ | rad 0 c < Real.log ‖w‖} := hw
        rwa [hdom c] at this
      exact ψ₀_neg hw'
    · intro c
      rw [hdom c]
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        change rad 0 c < G c (ψ₀ c w)
        rw [rad_zero, G_eq_log_norm_φ (ψ₀_big hw), φ_ψ₀ hw]
        exact Real.log_lt_log (R₀_pos c) hw
      · intro w₁ hw₁ w₂ hw₂ heq
        have := congrArg (φ c) heq
        simp only [ψN] at this
        rw [φ_ψ₀ hw₁, φ_ψ₀ hw₂] at this
        exact this
      · intro z hz
        change rad 0 c < G c z at hz
        rw [rad_zero] at hz
        have hzbig : 4 + ‖c‖ < ‖z‖ := big_of_G_gt (by
          refine lt_of_le_of_lt ?_ hz
          apply Real.log_le_log (by linarith [norm_nonneg c])
          unfold R₀; linarith [norm_nonneg c])
        have hw : R₀ c < ‖φ c z‖ := by
          rw [G_eq_log_norm_φ hzbig] at hz
          exact (Real.log_lt_log_iff (R₀_pos c) (by linarith [one_lt_norm_φ hzbig])).mp hz
        exact ⟨φ c z, hw, ψ₀_φ_of_G_gt hz⟩
    · intro c w _
      simp [ψN, iter_zero]
    · intro c w hw
      have hw' : R₀ c < ‖w‖ := by
        have : w ∈ {w : ℂ | rad 0 c < Real.log ‖w‖} := hw
        rwa [hdom c] at this
      exact ψ₀_p hw'
    · intro m hm c w _
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      rfl
  | succ k ih =>
    -- Properties of gStep (ψN k) c on ball 0 (exp (-rad (k+1) c))
    have hg_nz : ∀ c ζ, ζ ∈ ball (0 : ℂ) (Real.exp (-rad (k + 1) c)) → gStep (ψN k) c ζ ≠ 0 := by
      intro c ζ hζ
      by_cases h0 : ζ = 0
      · simp [gStep, h0]
      · simp only [gStep, if_neg h0]
        rw [mem_ball_zero_iff] at hζ
        have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
        have hinv_gt : Real.exp (2 * rad (k + 1) c) < ‖1 / ζ ^ 2‖ := by
          rw [norm_div, norm_one, norm_pow]
          have h1 : ‖ζ‖ ^ 2 < (Real.exp (-rad (k + 1) c)) ^ 2 :=
            pow_lt_pow_left₀ hζ hζpos.le (by norm_num)
          have h2 : (Real.exp (-rad (k + 1) c)) ^ 2 = (Real.exp (2 * rad (k + 1) c))⁻¹ := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
          rw [h2] at h1
          exact (lt_div_iff₀ (pow_pos hζpos 2)).mpr (by
            have := mul_lt_mul_of_pos_left h1 (Real.exp_pos (2 * rad (k + 1) c))
            rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
            linarith)
        have hdom_k : rad k c < Real.log ‖1 / ζ ^ 2‖ := by
          rw [log_norm_gt_iff (rad_pos k c)]
          exact lt_of_le_of_lt (Real.exp_le_exp.mpr (rad_le_two_mul_rad_succ k c)) hinv_gt
        have hG_gt : G c c < G c (ψN k c (1 / ζ ^ 2)) := by
          rw [ih.G_eq c _ hdom_k]
          exact lt_of_le_of_lt (G_c_le_two_mul_rad_succ k c)
            ((Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hinv_gt)).mpr hinv_gt)
        have hne : ψN k c (1 / ζ ^ 2) - c ≠ 0 := by
          intro heq
          have := sub_eq_zero.mp heq
          rw [this] at hG_gt; exact lt_irrefl _ hG_gt
        exact mul_ne_zero hne (pow_ne_zero 2 h0)
    have hg_small : ∀ c ζ, 0 < ‖ζ‖ → ‖ζ‖ ^ 2 < (R₀ c)⁻¹ →
        ‖gStep (ψN k) c ζ - 1‖ ≤ (4 + ‖c‖) * ‖ζ‖ ^ 2 := by
      intro c ζ hζpos hsmall
      have h0 : ζ ≠ 0 := norm_pos_iff.mp hζpos
      have hbig : R₀ c < ‖1 / ζ ^ 2‖ := by
        rw [norm_div, norm_one, norm_pow, lt_div_iff₀ (pow_pos hζpos 2)]
        have := mul_lt_mul_of_pos_left hsmall (R₀_pos c)
        rwa [mul_inv_cancel₀ (R₀_pos c).ne'] at this
      simp only [gStep, if_neg h0, ih.agree c _ hbig]
      have heq : (ψ₀ c (1 / ζ ^ 2) - c) * ζ ^ 2 - 1 =
          ((ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c) * ζ ^ 2 := by
        have hζ2 : ζ ^ 2 ≠ 0 := pow_ne_zero 2 h0
        field_simp [hζ2]; ring
      rw [heq, norm_mul, norm_pow]
      have htri : ‖(ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c‖ ≤ 4 + ‖c‖ := by
        calc ‖(ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c‖
            ≤ ‖ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2‖ + ‖c‖ := norm_sub_le _ _
          _ ≤ 4 + ‖c‖ := add_le_add (norm_ψ₀_sub_le hbig) le_rfl
      exact mul_le_mul_of_nonneg_right htri (pow_nonneg (norm_nonneg ζ) 2)
    have hg_diff : ∀ c, DifferentiableOn ℂ (gStep (ψN k) c) (ball 0 (Real.exp (-rad (k + 1) c))) := by
      intro c
      have hρ : 0 < Real.exp (-rad (k + 1) c) := Real.exp_pos _
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds (mem_ball_self hρ))]
      refine ⟨?_, ?_⟩
      · intro ζ hζ
        have hζball : ‖ζ‖ < Real.exp (-rad (k + 1) c) := by simpa [mem_ball_zero_iff] using hζ.1
        have h0 : ζ ≠ 0 := hζ.2
        have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
        have hinv_gt : Real.exp (2 * rad (k + 1) c) < ‖1 / ζ ^ 2‖ := by
          rw [norm_div, norm_one, norm_pow]
          have h1 : ‖ζ‖ ^ 2 < (Real.exp (-rad (k + 1) c)) ^ 2 :=
            pow_lt_pow_left₀ hζball hζpos.le (by norm_num)
          have h2 : (Real.exp (-rad (k + 1) c)) ^ 2 = (Real.exp (2 * rad (k + 1) c))⁻¹ := by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
          rw [h2] at h1
          exact (lt_div_iff₀ (pow_pos hζpos 2)).mpr (by
            have := mul_lt_mul_of_pos_left h1 (Real.exp_pos (2 * rad (k + 1) c))
            rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
            linarith)
        have hdom_k : rad k c < Real.log ‖1 / ζ ^ 2‖ := by
          rw [log_norm_gt_iff (rad_pos k c)]
          exact lt_of_le_of_lt (Real.exp_le_exp.mpr (rad_le_two_mul_rad_succ k c)) hinv_gt
        have hopen_k : IsOpen {w : ℂ | rad k c < Real.log ‖w‖} := by
          have : {w : ℂ | rad k c < Real.log ‖w‖} = {w : ℂ | Real.exp (rad k c) < ‖w‖} := by
            ext w; exact log_norm_gt_iff (rad_pos k c) w
          rw [this]; exact isOpen_lt continuous_const continuous_norm
        have hd_inv : DifferentiableAt ℂ (fun ξ : ℂ => 1 / ξ ^ 2) ζ :=
          (differentiableAt_const 1).div (differentiableAt_id.pow 2) (pow_ne_zero 2 h0)
        have hd_ψ : DifferentiableAt ℂ (fun ξ : ℂ => ψN k c (1 / ξ ^ 2)) ζ :=
          ((ih.diff c).differentiableAt (hopen_k.mem_nhds hdom_k)).comp ζ hd_inv
        have hd_prod : DifferentiableAt ℂ (fun ξ : ℂ => (ψN k c (1 / ξ ^ 2) - c) * ξ ^ 2) ζ :=
          (hd_ψ.sub (differentiableAt_const c)).mul (differentiableAt_id.pow 2)
        have heq : gStep (ψN k) c =ᶠ[𝓝 ζ] fun ξ => (ψN k c (1 / ξ ^ 2) - c) * ξ ^ 2 := by
          filter_upwards [isOpen_ne.mem_nhds h0] with ξ hξ
          simp [gStep, hξ]
        exact (hd_prod.congr_of_eventuallyEq heq).differentiableWithinAt
      · rw [Metric.continuousAt_iff]
        intro ε hε
        set r₁ := min (Real.sqrt (R₀ c)⁻¹ / 2) (Real.sqrt (ε / (4 + ‖c‖ + 1)) / 2)
        have hr₁ : 0 < r₁ := lt_min
          (half_pos (Real.sqrt_pos.mpr (inv_pos.mpr (R₀_pos c))))
          (half_pos (Real.sqrt_pos.mpr (div_pos hε (by linarith [norm_nonneg c]))))
        refine ⟨r₁, hr₁, fun ζ hζ => ?_⟩
        rw [dist_zero_right] at hζ
        rw [dist_eq_norm]
        simp only [gStep]
        by_cases h0 : ζ = 0
        · simp [h0, hε]
        · have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
          have h1 : ‖ζ‖ ^ 2 < (R₀ c)⁻¹ := by
            have hlt : ‖ζ‖ < Real.sqrt (R₀ c)⁻¹ :=
              lt_of_lt_of_le hζ ((min_le_left _ _).trans (half_lt_self (Real.sqrt_pos.mpr (inv_pos.mpr (R₀_pos c)))).le)
            calc ‖ζ‖ ^ 2 < (Real.sqrt (R₀ c)⁻¹) ^ 2 := pow_lt_pow_left₀ hlt hζpos.le (by norm_num)
              _ = (R₀ c)⁻¹ := Real.sq_sqrt (inv_pos.mpr (R₀_pos c)).le
          have h2 : ‖ζ‖ ^ 2 < ε / (4 + ‖c‖ + 1) := by
            have hlt : ‖ζ‖ < Real.sqrt (ε / (4 + ‖c‖ + 1)) :=
              lt_of_lt_of_le hζ ((min_le_right _ _).trans (half_lt_self (Real.sqrt_pos.mpr (div_pos hε (by linarith [norm_nonneg c])))).le)
            calc ‖ζ‖ ^ 2 < (Real.sqrt (ε / (4 + ‖c‖ + 1))) ^ 2 := pow_lt_pow_left₀ hlt hζpos.le (by norm_num)
              _ = ε / (4 + ‖c‖ + 1) := Real.sq_sqrt (div_pos hε (by linarith [norm_nonneg c])).le
          have hbd := hg_small c ζ hζpos h1
          have heq' : (if ζ = 0 then (1 : ℂ) else (ψN k c (1 / ζ ^ 2) - c) * ζ ^ 2) = gStep (ψN k) c ζ := rfl
          rw [heq']
          calc ‖gStep (ψN k) c ζ - 1‖ ≤ (4 + ‖c‖) * ‖ζ‖ ^ 2 := hbd
            _ ≤ (4 + ‖c‖ + 1) * ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
            _ < (4 + ‖c‖ + 1) * (ε / (4 + ‖c‖ + 1)) :=
                mul_lt_mul_of_pos_left h2 (by linarith [norm_nonneg c])
            _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg c])
    -- Functional equation: (ψN (k+1) c w)^2 + c = ψN k c (w^2)
    have hfunc : ∀ c w, rad (k + 1) c < Real.log ‖w‖ →
        (ψN (k + 1) c w) ^ 2 + c = ψN k c (w ^ 2) := by
      intro c w hw
      have hw1 : 1 < ‖w‖ := one_lt_norm_of_rad_lt hw
      have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
      have hinv_ball : 1 / w ∈ ball (0 : ℂ) (Real.exp (-rad (k + 1) c)) := by
        rw [mem_ball_zero_iff, norm_div, norm_one, Real.exp_neg, ← one_div]
        have hgt := (log_norm_gt_iff (rad_pos (k + 1) c) w).mp hw
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) hgt
      have hexp := exp_L_disk (Real.exp_pos _) (hg_diff c) (by simp [gStep]) (hg_nz c) hinv_ball
      have h1w : 1 / w ≠ 0 := one_div_ne_zero hw0
      have hsq : (ψN (k + 1) c w) ^ 2 = w ^ 2 * gStep (ψN k) c (1 / w) := by
        rw [ψN, mul_pow, ← Complex.exp_nat_mul]
        have h2 : (2 : ℂ) * (L_disk (gStep (ψN k) c) (1 / w) / 2) = L_disk (gStep (ψN k) c) (1 / w) := by ring
        push_cast
        rw [h2, hexp]
      rw [hsq, gStep, if_neg h1w]
      have h1w2 : 1 / (1 / w) ^ 2 = w ^ 2 := by field_simp [hw0]
      rw [h1w2]
      field_simp [hw0]
      ring
    -- Property (d): G c (ψN (k+1) c w) = Real.log ‖w‖
    have hG_eq : ∀ c w, rad (k + 1) c < Real.log ‖w‖ → G c (ψN (k + 1) c w) = Real.log ‖w‖ := by
      intro c w hw
      have hw1 : 1 < ‖w‖ := one_lt_norm_of_rad_lt hw
      have hdom_k : rad k c < Real.log ‖w ^ 2‖ := by
        rw [norm_pow, Real.log_pow]
        push_cast
        linarith [rad_le_two_mul_rad_succ k c]
      have h1 : 2 * G c (ψN (k + 1) c w) = G c (ψN k c (w ^ 2)) := by
        rw [← G_p, hfunc c w hw]
      rw [ih.G_eq c (w ^ 2) hdom_k, norm_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    -- Property (a): DifferentiableOn ℂ (ψN (k+1) c)
    have hdiff : ∀ c, DifferentiableOn ℂ (ψN (k + 1) c) {w | rad (k + 1) c < Real.log ‖w‖} := by
      intro c w hw
      have hw1 : 1 < ‖w‖ := one_lt_norm_of_rad_lt hw
      have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
      have hinv_ball : 1 / w ∈ ball (0 : ℂ) (Real.exp (-rad (k + 1) c)) := by
        rw [mem_ball_zero_iff, norm_div, norm_one, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) ((log_norm_gt_iff (rad_pos (k + 1) c) w).mp hw)
      have hdL : DifferentiableAt ℂ (L_disk (gStep (ψN k) c)) (1 / w) :=
        (hasDerivAt_L_disk (Real.exp_pos _) (hg_diff c) (hg_nz c) hinv_ball).differentiableAt
      have hd_inv : DifferentiableAt ℂ (fun u : ℂ => 1 / u) w :=
        (differentiableAt_const 1).div differentiableAt_id hw0
      have hd_comp : DifferentiableAt ℂ (fun u : ℂ => L_disk (gStep (ψN k) c) (1 / u) / 2) w :=
        (hdL.comp w hd_inv).div_const 2
      exact (differentiableAt_id.mul hd_comp.cexp).differentiableWithinAt
    -- Property (e): agree with ψ₀ on {w | R₀ c < ‖w‖}
    have hagree : ∀ c w, R₀ c < ‖w‖ → ψN (k + 1) c w = ψ₀ c w := by
      intro c w hw
      have hdom_all : ∀ u : ℂ, R₀ c < ‖u‖ → rad (k + 1) c < Real.log ‖u‖ := fun u hu =>
        lt_of_le_of_lt (rad_le_log_R₀ (k + 1) c) (Real.log_lt_log (R₀_pos c) hu)
      let ratio : ℂ → ℂ := fun u => ψN (k + 1) c u / ψ₀ c u
      have hratio_pm : ∀ u : ℂ, R₀ c < ‖u‖ → ratio u = 1 ∨ ratio u = -1 := by
        intro u hu
        have hsq : (ψN (k + 1) c u) ^ 2 = (ψ₀ c u) ^ 2 := by
          have h1 := hfunc c u (hdom_all u hu)
          have hu2 : R₀ c < ‖u ^ 2‖ := by
            rw [norm_pow]; have hR1 : 1 < R₀ c := by unfold R₀; linarith [norm_nonneg c]
            nlinarith [R₀_pos c]
          rw [ih.agree c (u ^ 2) hu2, ← ψ₀_p hu] at h1
          exact add_right_cancel h1
        have hnz : ψ₀ c u ≠ 0 := by
          intro h0; have := ψ₀_big hu; rw [h0, norm_zero] at this; linarith [norm_nonneg c]
        have hr2 : (ratio u) ^ 2 = 1 := by
          dsimp [ratio]; rw [div_pow, hsq, div_self (pow_ne_zero 2 hnz)]
        rcases sq_eq_one_iff.mp hr2 with h1 | hm1
        · exact Or.inl h1
        · exact Or.inr hm1
      have hratio_cont : ContinuousOn ratio {u : ℂ | R₀ c < ‖u‖} := by
        have h1 : ContinuousOn (ψN (k + 1) c) {u : ℂ | R₀ c < ‖u‖} :=
          (hdiff c).continuousOn.mono hdom_all
        have h2 : ContinuousOn (ψ₀ c) {u : ℂ | R₀ c < ‖u‖} :=
          (differentiableOn_ψ₀_right c).continuousOn
        exact h1.div h2 fun u hu => by
          intro h0; have := ψ₀_big hu; rw [h0, norm_zero] at this; linarith [norm_nonneg c]
      have hex_one : ∃ u₀ : ℂ, R₀ c < ‖u₀‖ ∧ ratio u₀ = 1 := by
        -- As u → ∞, ψN (k+1) c u / u = exp(L_disk(1/u)/2) → 1 and ψ₀ c u / u → 1
        have hL_cont : ContinuousAt (L_disk (gStep (ψN k) c)) 0 :=
          (hasDerivAt_L_disk (Real.exp_pos _) (hg_diff c) (hg_nz c) (mem_ball_self (Real.exp_pos _))).continuousAt
        have hL_lim : Tendsto (fun n : ℕ => L_disk (gStep (ψN k) c) (1 / ((n : ℝ) : ℂ))) atTop (𝓝 0) := by
          have h0 : L_disk (gStep (ψN k) c) 0 = 0 := L_disk_zero _
          rw [← h0]
          refine hL_cont.tendsto.comp ?_
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          filter_upwards [eventually_ge_atTop (max N 1)] with n hn
          rw [dist_zero_right, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right N 1) hn
          have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left N 1) hn
          rw [div_lt_iff₀ (by linarith)]
          have h1 : 1 / ε < n := lt_of_lt_of_le hN hnN
          have := (div_lt_iff₀ hε).mp h1
          linarith
        have hratio_lim : Tendsto (fun n : ℕ => ratio ((n : ℝ) : ℂ)) atTop (𝓝 1) := by
          have hnum : Tendsto (fun n : ℕ => Complex.exp (L_disk (gStep (ψN k) c) (1 / ((n : ℝ) : ℂ)) / 2)) atTop (𝓝 1) := by
            have h := Complex.continuous_exp.continuousAt.tendsto.comp (hL_lim.div_const 2)
            rw [zero_div, Complex.exp_zero] at h
            exact h
          have hden : Tendsto (fun n : ℕ => ψ₀ c ((n : ℝ) : ℂ) / ((n : ℝ) : ℂ)) atTop (𝓝 1) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            obtain ⟨N, hN⟩ := exists_nat_gt (max (R₀ c) (4 / ε))
            filter_upwards [eventually_ge_atTop (N + 1)] with n hn
            have hnR : R₀ c < ‖((n : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
              have : (N : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
              linarith [le_max_left (R₀ c) (4 / ε)]
            have hn0 : ((n : ℝ) : ℂ) ≠ 0 := by
              intro h0; rw [h0, norm_zero] at hnR; linarith [R₀_pos c]
            rw [dist_eq_norm, show ψ₀ c ((n : ℝ) : ℂ) / ((n : ℝ) : ℂ) - 1 =
                (ψ₀ c ((n : ℝ) : ℂ) - ((n : ℝ) : ℂ)) / ((n : ℝ) : ℂ) by field_simp [hn0], norm_div]
            have hle := norm_ψ₀_sub_le hnR
            have hn_gt : 4 / ε < ‖((n : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
              have : (N : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
              linarith [le_max_right (R₀ c) (4 / ε)]
            rw [div_lt_iff₀ (lt_trans (R₀_pos c) hnR)]
            calc ‖ψ₀ c ((n : ℝ) : ℂ) - ((n : ℝ) : ℂ)‖ ≤ 4 := hle
              _ < ε * ‖((n : ℝ) : ℂ)‖ := by
                  have := (div_lt_iff₀ hε).mp hn_gt
                  linarith
          have hdiv := hnum.div hden one_ne_zero
          rw [div_one] at hdiv
          refine hdiv.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_gt (R₀ c)
          filter_upwards [eventually_ge_atTop (N + 1)] with n hn
          have hnR : R₀ c < ‖((n : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
            have : (N : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
            linarith
          have hn0 : ((n : ℝ) : ℂ) ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hnR; linarith [R₀_pos c]
          dsimp [ratio, ψN]
          field_simp [hn0]
        obtain ⟨N, hN⟩ := exists_nat_gt (R₀ c)
        have hclose := (Metric.tendsto_nhds.mp hratio_lim) 1 one_pos
        obtain ⟨n, hn1, hn2⟩ := (hclose.and (eventually_ge_atTop (N + 1))).exists
        have hnR : R₀ c < ‖((n : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
          have : (N : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn2
          linarith
        refine ⟨((n : ℝ) : ℂ), hnR, ?_⟩
        rcases hratio_pm _ hnR with h1 | hm1
        · exact h1
        · rw [hm1, dist_eq_norm] at hn1
          norm_num at hn1
      have h1 := sign_const_on_norm_gt (R₀_pos c).le hratio_cont hratio_pm hex_one w hw
      have hnz : ψ₀ c w ≠ 0 := by
        intro h0; have := ψ₀_big hw; rw [h0, norm_zero] at this; linarith [norm_nonneg c]
      exact (div_eq_one_iff_eq hnz).mp h1
    -- Property (f): oddness ψN (k+1) c (-w) = -ψN (k+1) c w
    have hodd : ∀ c w, rad (k + 1) c < Real.log ‖w‖ → ψN (k + 1) c (-w) = -ψN (k + 1) c w := by
      intro c w hw
      set R := Real.exp (rad (k + 1) c)
      have hR : 0 ≤ R := (Real.exp_pos _).le
      have hdom_eq : {u : ℂ | R < ‖u‖} = {u : ℂ | rad (k + 1) c < Real.log ‖u‖} := by
        ext u; exact (log_norm_gt_iff (rad_pos (k + 1) c) u).symm
      let ratio : ℂ → ℂ := fun u => ψN (k + 1) c (-u) / ψN (k + 1) c u
      have hnz_all : ∀ u : ℂ, R < ‖u‖ → ψN (k + 1) c u ≠ 0 := by
        intro u hu
        have hu' : rad (k + 1) c < Real.log ‖u‖ := by rwa [← log_norm_gt_iff (rad_pos (k + 1) c) u] at hu
        intro h0
        have hG := hG_eq c u hu'
        rw [h0] at hG
        have := rad_pos (k + 1) c
        have : G c 0 ≤ rad (k + 1) c := le_max_right _ _
        linarith
      have hratio_pm : ∀ u : ℂ, R < ‖u‖ → ratio u = 1 ∨ ratio u = -1 := by
        intro u hu
        have hu' : rad (k + 1) c < Real.log ‖u‖ := (log_norm_gt_iff (rad_pos (k + 1) c) u).mpr hu
        have hneg' : rad (k + 1) c < Real.log ‖-u‖ := by rwa [norm_neg]
        have hsq : (ψN (k + 1) c (-u)) ^ 2 = (ψN (k + 1) c u) ^ 2 := by
          have h1 := hfunc c (-u) hneg'
          have h2 := hfunc c u hu'
          rw [neg_sq] at h1
          exact add_right_cancel (h1.trans h2.symm)
        have hr2 : (ratio u) ^ 2 = 1 := by
          dsimp [ratio]; rw [div_pow, hsq, div_self (pow_ne_zero 2 (hnz_all u hu))]
        exact sq_eq_one_iff.mp hr2
      have hratio_cont : ContinuousOn ratio {u : ℂ | R < ‖u‖} := by
        have h1 : ContinuousOn (ψN (k + 1) c) {u : ℂ | R < ‖u‖} := by
          rw [hdom_eq]; exact (hdiff c).continuousOn
        have h2 : ContinuousOn (fun u => ψN (k + 1) c (-u)) {u : ℂ | R < ‖u‖} :=
          h1.comp continuous_neg.continuousOn (fun u hu => by change R < ‖-u‖; rwa [norm_neg])
        exact h2.div h1 hnz_all
      have hex_m1 : ∃ u₀ : ℂ, R < ‖u₀‖ ∧ ratio u₀ = -1 := by
        set u₀ : ℂ := ((R₀ c + 1 : ℝ) : ℂ)
        have hu₀R0 : R₀ c < ‖u₀‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [R₀_pos c])]; linarith
        have hu₀R : R < ‖u₀‖ := lt_of_le_of_lt
          (by dsimp [R]; exact (Real.exp_le_exp.mpr (rad_le_log_R₀ (k + 1) c)).trans_eq (Real.exp_log (R₀_pos c)))
          hu₀R0
        refine ⟨u₀, hu₀R, ?_⟩
        have hnegR0 : R₀ c < ‖-u₀‖ := by rwa [norm_neg]
        dsimp [ratio]
        rw [hagree c (-u₀) hnegR0, hagree c u₀ hu₀R0, ψ₀_neg hu₀R0]
        have hnz : ψ₀ c u₀ ≠ 0 := by rw [← hagree c u₀ hu₀R0]; exact hnz_all u₀ hu₀R
        field_simp [hnz]
      have hwR : R < ‖w‖ := (log_norm_gt_iff (rad_pos (k + 1) c) w).mp hw
      have hm1 := sign_const_on_norm_gt hR hratio_cont hratio_pm hex_m1 w hwR
      have hnz := hnz_all w hwR
      have := (div_eq_iff hnz).mp hm1
      simpa using this
    -- Property (g): BijOn
    have hbij : ∀ c, BijOn (ψN (k + 1) c) {w | rad (k + 1) c < Real.log ‖w‖} {z | rad (k + 1) c < G c z} := by
      intro c
      refine ⟨?_, ?_, ?_⟩
      · intro w hw; change rad (k + 1) c < G c (ψN (k + 1) c w); rwa [hG_eq c w hw]
      · intro w₁ hw₁ w₂ hw₂ heq
        have hsq : ψN k c (w₁ ^ 2) = ψN k c (w₂ ^ 2) := by
          rw [← hfunc c w₁ hw₁, ← hfunc c w₂ hw₂, heq]
        have hdom1 : rad k c < Real.log ‖w₁ ^ 2‖ := by
          rw [norm_pow, Real.log_pow]; push_cast; linarith [rad_le_two_mul_rad_succ k c, show rad (k + 1) c < Real.log ‖w₁‖ from hw₁]
        have hdom2 : rad k c < Real.log ‖w₂ ^ 2‖ := by
          rw [norm_pow, Real.log_pow]; push_cast; linarith [rad_le_two_mul_rad_succ k c, show rad (k + 1) c < Real.log ‖w₂‖ from hw₂]
        have hwsq : w₁ ^ 2 = w₂ ^ 2 := (ih.bij c).2.1 hdom1 hdom2 hsq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hwsq with rfl | hneg
        · rfl
        · exfalso
          rw [hneg, hodd c w₂ hw₂] at heq
          have h0 : ψN (k + 1) c w₂ = 0 := by
            have : (2 : ℂ) * ψN (k + 1) c w₂ = 0 := by linear_combination -heq
            exact (mul_eq_zero.mp this).resolve_left (by norm_num)
          have hG := hG_eq c w₂ hw₂
          rw [h0] at hG
          have : G c 0 ≤ rad (k + 1) c := le_max_right _ _
          linarith [show rad (k + 1) c < Real.log ‖w₂‖ from hw₂]
      · intro z hz
        change rad (k + 1) c < G c z at hz
        have hGz2 : rad k c < G c (z ^ 2 + c) := by
          rw [G_p]; linarith [rad_le_two_mul_rad_succ k c]
        obtain ⟨w₀, hw₀_dom, hw₀_eq⟩ := (ih.bij c).2.2 hGz2
        -- Pick square root w of w₀
        have hw₀_ne : w₀ ≠ 0 := by
          have := one_lt_norm_of_rad_lt hw₀_dom
          intro h0; rw [h0, norm_zero] at this; linarith
        let w : ℂ := Complex.exp (Complex.log w₀ / 2)
        have hw_sq : w ^ 2 = w₀ := by
          dsimp [w]
          rw [← Complex.exp_nat_mul]
          have : (2 : ℂ) * (Complex.log w₀ / 2) = Complex.log w₀ := by ring
          push_cast; rw [this, Complex.exp_log hw₀_ne]
        have hw_dom : rad (k + 1) c < Real.log ‖w‖ := by
          have h1 : Real.log ‖w₀‖ = G c (z ^ 2 + c) := by rw [← hw₀_eq, ih.G_eq c w₀ hw₀_dom]
          rw [G_p] at h1
          have h2 : Real.log ‖w₀‖ = 2 * Real.log ‖w‖ := by
            rw [← hw_sq, norm_pow, Real.log_pow]; push_cast; ring
          linarith
        have hψ_sq : (ψN (k + 1) c w) ^ 2 = z ^ 2 := by
          have h1 := hfunc c w hw_dom
          rw [hw_sq, hw₀_eq] at h1
          exact add_right_cancel h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hψ_sq with hpos | hneg
        · exact ⟨w, hw_dom, hpos⟩
        · refine ⟨-w, by change rad (k + 1) c < Real.log ‖-w‖; rwa [norm_neg], ?_⟩
          rw [hodd c w hw_dom, hneg, neg_neg]
    -- Property (b): joint continuity ContinuousOn (fun q => ψN (k+1) q.1 q.2)
    have hcont : ContinuousOn (fun q : ℂ × ℂ => ψN (k + 1) q.1 q.2)
        {q : ℂ × ℂ | q.1 ∈ mandelbrotSetᶜ ∧ rad (k + 1) q.1 < Real.log ‖q.2‖} := by
      intro q₀ hq₀
      have hc₀ : q₀.1 ∈ mandelbrotSetᶜ := hq₀.1
      have hw₀ : rad (k + 1) q₀.1 < Real.log ‖q₀.2‖ := hq₀.2
      have hw₀1 : 1 < ‖q₀.2‖ := one_lt_norm_of_rad_lt hw₀
      have hw₀0 : q₀.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hw₀1; linarith
      have hinv_lt : ‖1 / q₀.2‖ < Real.exp (-rad (k + 1) q₀.1) := by
        rw [norm_div, norm_one, Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos _) ((log_norm_gt_iff (rad_pos (k + 1) q₀.1) q₀.2).mp hw₀)
      set ρ : ℝ := (‖1 / q₀.2‖ + Real.exp (-rad (k + 1) q₀.1)) / 2
      have hρ_gt : ‖1 / q₀.2‖ < ρ := by dsimp [ρ]; linarith
      have hρ_lt : ρ < Real.exp (-rad (k + 1) q₀.1) := by dsimp [ρ]; linarith
      have hρ_pos : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hρ_gt
      have hrad_cont : ContinuousAt (fun c => Real.exp (-rad (k + 1) c)) q₀.1 :=
        Real.continuous_exp.continuousAt.comp ((continuousOn_rad (k + 1)).continuousAt (isOpen_compl_mandelbrotSet.mem_nhds hc₀)).neg
      obtain ⟨δU, hδU_pos, hδU⟩ : ∃ δU > 0, ball q₀.1 δU ⊆ mandelbrotSetᶜ ∧
          ∀ c ∈ ball q₀.1 δU, ρ < Real.exp (-rad (k + 1) c) := by
        have h1 : ∀ᶠ c in 𝓝 q₀.1, c ∈ mandelbrotSetᶜ := isOpen_compl_mandelbrotSet.mem_nhds hc₀
        have h2 : ∀ᶠ c in 𝓝 q₀.1, ρ < Real.exp (-rad (k + 1) c) :=
          hrad_cont.eventually (Ioi_mem_nhds hρ_lt)
        exact Metric.eventually_nhds_iff.mp (h1.and h2) |> fun ⟨δ, hδ, h⟩ =>
          ⟨δ, hδ, fun c hc => (h hc).1, fun c hc => (h hc).2⟩
      let U₀ : Set ℂ := ball q₀.1 δU
      have hU₀_open : IsOpen U₀ := isOpen_ball
      have hg_joint : ContinuousOn (fun p : ℂ × ℂ => gStep (ψN k) p.1 p.2) (U₀ ×ˢ ball 0 ρ) := by
        intro p hp
        have hpU : p.1 ∈ U₀ := hp.1
        have hpζ : p.2 ∈ ball (0 : ℂ) ρ := hp.2
        have hρc : ρ < Real.exp (-rad (k + 1) p.1) := hδU.2 p.1 hpU
        by_cases h0 : p.2 = 0
        · -- Continuous at (p.1, 0) using hg_small uniformly near p.1!
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          set M_c : ℝ := 4 + (‖p.1‖ + 1)
          set R_max : ℝ := 100 * (4 + (‖p.1‖ + 1))
          set δ₀ := min (1 : ℝ) (min (Real.sqrt R_max⁻¹ / 2) (Real.sqrt (ε / (M_c + 1)) / 2))
          have hδ₀_pos : 0 < δ₀ := lt_min one_pos (lt_min
            (half_pos (Real.sqrt_pos.mpr (inv_pos.mpr (by dsimp [R_max]; linarith [norm_nonneg p.1]))))
            (half_pos (Real.sqrt_pos.mpr (div_pos hε (by dsimp [M_c]; linarith [norm_nonneg p.1])))))
          refine ⟨δ₀, hδ₀_pos, fun r _ hr => ?_⟩
          rw [Prod.dist_eq, max_lt_iff] at hr
          have hr1 : ‖r.1‖ ≤ ‖p.1‖ + 1 := by
            have : dist r.1 p.1 < 1 := lt_of_lt_of_le hr.1 (min_le_left _ _)
            rw [dist_eq_norm] at this
            have := norm_sub_norm_le r.1 p.1
            linarith
          have hr2 : ‖r.2‖ < min (Real.sqrt R_max⁻¹ / 2) (Real.sqrt (ε / (M_c + 1)) / 2) := by
            have := lt_of_lt_of_le hr.2 (min_le_right _ _)
            rwa [h0, dist_zero_right] at this
          rw [h0, dist_eq_norm]
          simp only [gStep]
          by_cases hr20 : r.2 = 0
          · simp [hr20, hε]
          · have hr2pos : 0 < ‖r.2‖ := norm_pos_iff.mpr hr20
            have hR_le : R₀ r.1 ≤ R_max := by unfold R₀; dsimp [R_max]; linarith
            have hinv_le : R_max⁻¹ ≤ (R₀ r.1)⁻¹ := inv_anti₀ (R₀_pos r.1) hR_le
            have hsmall : ‖r.2‖ ^ 2 < (R₀ r.1)⁻¹ := by
              have hlt : ‖r.2‖ < Real.sqrt R_max⁻¹ :=
                lt_of_lt_of_le (lt_of_lt_of_le hr2 (min_le_left _ _))
                  (half_lt_self (Real.sqrt_pos.mpr (inv_pos.mpr (by dsimp [R_max]; linarith [norm_nonneg p.1])))).le
              calc ‖r.2‖ ^ 2 < (Real.sqrt R_max⁻¹) ^ 2 := pow_lt_pow_left₀ hlt hr2pos.le (by norm_num)
                _ = R_max⁻¹ := Real.sq_sqrt (inv_pos.mpr (by dsimp [R_max]; linarith [norm_nonneg p.1])).le
                _ ≤ (R₀ r.1)⁻¹ := hinv_le
            have hbd := hg_small r.1 r.2 hr2pos hsmall
            have hsmall2 : ‖r.2‖ ^ 2 < ε / (M_c + 1) := by
              have hlt : ‖r.2‖ < Real.sqrt (ε / (M_c + 1)) :=
                lt_of_lt_of_le (lt_of_lt_of_le hr2 (min_le_right _ _))
                  (half_lt_self (Real.sqrt_pos.mpr (div_pos hε (by dsimp [M_c]; linarith [norm_nonneg p.1])))).le
              calc ‖r.2‖ ^ 2 < (Real.sqrt (ε / (M_c + 1))) ^ 2 := pow_lt_pow_left₀ hlt hr2pos.le (by norm_num)
                _ = ε / (M_c + 1) := Real.sq_sqrt (div_pos hε (by dsimp [M_c]; linarith [norm_nonneg p.1])).le
            have heq' : (if r.2 = 0 then (1 : ℂ) else (ψN k r.1 (1 / r.2 ^ 2) - r.1) * r.2 ^ 2) =
                gStep (ψN k) r.1 r.2 := rfl
            rw [heq']
            calc ‖gStep (ψN k) r.1 r.2 - 1‖ ≤ (4 + ‖r.1‖) * ‖r.2‖ ^ 2 := hbd
              _ ≤ (M_c + 1) * ‖r.2‖ ^ 2 := by dsimp [M_c]; nlinarith [sq_nonneg ‖r.2‖]
              _ < (M_c + 1) * (ε / (M_c + 1)) := mul_lt_mul_of_pos_left hsmall2 (by dsimp [M_c]; linarith [norm_nonneg p.1])
              _ = ε := mul_div_cancel₀ ε (by dsimp [M_c]; linarith [norm_nonneg p.1])
        · -- Continuous at (p.1, p.2) with p.2 ≠ 0 via ih.cont
          have hpζ_lt : ‖p.2‖ < Real.exp (-rad (k + 1) p.1) :=
            lt_trans (by simpa [mem_ball_zero_iff] using hpζ) hρc
          have hp2pos : 0 < ‖p.2‖ := norm_pos_iff.mpr h0
          have hinv_gt : Real.exp (2 * rad (k + 1) p.1) < ‖1 / p.2 ^ 2‖ := by
            rw [norm_div, norm_one, norm_pow]
            have h1 : ‖p.2‖ ^ 2 < (Real.exp (-rad (k + 1) p.1)) ^ 2 :=
              pow_lt_pow_left₀ hpζ_lt hp2pos.le (by norm_num)
            have h2 : (Real.exp (-rad (k + 1) p.1)) ^ 2 = (Real.exp (2 * rad (k + 1) p.1))⁻¹ := by
              rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
            rw [h2] at h1
            exact (lt_div_iff₀ (pow_pos hp2pos 2)).mpr (by
              have := mul_lt_mul_of_pos_left h1 (Real.exp_pos (2 * rad (k + 1) p.1))
              rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
              linarith)
          have hdom_k : rad k p.1 < Real.log ‖1 / p.2 ^ 2‖ := by
            rw [log_norm_gt_iff (rad_pos k p.1)]
            exact lt_of_le_of_lt (Real.exp_le_exp.mpr (rad_le_two_mul_rad_succ k p.1)) hinv_gt
          have hopen_domk : IsOpen {r : ℂ × ℂ | r.1 ∈ mandelbrotSetᶜ ∧ rad k r.1 < Real.log ‖r.2‖} := by
            rw [isOpen_iff_mem_nhds]
            intro r hr
            have h1 : ∀ᶠ c in 𝓝 r.1, c ∈ mandelbrotSetᶜ := isOpen_compl_mandelbrotSet.mem_nhds hr.1
            have hr2_pos : 0 < ‖r.2‖ := lt_trans zero_lt_one (one_lt_norm_of_rad_lt hr.2)
            have hrad_at : ContinuousAt (fun s : ℂ × ℂ => rad k s.1) r :=
              ((continuousOn_rad k).continuousAt (isOpen_compl_mandelbrotSet.mem_nhds hr.1)).comp continuous_fst.continuousAt
            have hlog_at : ContinuousAt (fun s : ℂ × ℂ => Real.log ‖s.2‖) r :=
              (continuous_snd.continuousAt.norm.log hr2_pos.ne')
            have hlt_at : ∀ᶠ s in 𝓝 r, rad k s.1 < Real.log ‖s.2‖ :=
              (hlog_at.sub hrad_at).eventually (Ioi_mem_nhds (sub_pos.mpr hr.2)) |> fun h =>
                h.mono fun s hs => sub_pos.mp hs
            exact (continuous_fst.continuousAt.eventually h1).and hlt_at
          have hmap : ContinuousAt (fun r : ℂ × ℂ => (r.1, 1 / r.2 ^ 2)) p :=
            continuous_fst.continuousAt.prodMk
              (continuousAt_const.div (continuous_snd.continuousAt.pow 2) (pow_ne_zero 2 h0))
          have hψ_at : ContinuousAt (fun r : ℂ × ℂ => ψN k r.1 (1 / r.2 ^ 2)) p :=
            (ih.cont.continuousAt (hopen_domk.mem_nhds (x := (p.1, 1 / p.2 ^ 2)) ⟨hδU.1 hpU, hdom_k⟩)).comp
              (f := fun r : ℂ × ℂ => (r.1, 1 / r.2 ^ 2)) hmap
          have hprod_at : ContinuousAt (fun r : ℂ × ℂ => (ψN k r.1 (1 / r.2 ^ 2) - r.1) * r.2 ^ 2) p :=
            (hψ_at.sub continuous_fst.continuousAt).mul (continuous_snd.continuousAt.pow 2)
          have heq : (fun r : ℂ × ℂ => gStep (ψN k) r.1 r.2) =ᶠ[𝓝 p]
              fun r => (ψN k r.1 (1 / r.2 ^ 2) - r.1) * r.2 ^ 2 := by
            filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds h0] with r hr
            have hr' : r.2 ≠ 0 := hr
            simp [gStep, hr']
          exact (hprod_at.congr heq.symm).continuousWithinAt
      have hL_cont : ContinuousOn (fun p : ℂ × ℂ => L_disk (gStep (ψN k) p.1) p.2) (U₀ ×ˢ ball 0 ρ) :=
        continuousOn_L_disk_param hU₀_open hρ_pos hg_joint
          (fun c hc => (hg_diff c).mono (ball_subset_ball (hδU.2 c hc).le))
          (fun c hc ζ hζ => hg_nz c ζ (ball_subset_ball (hδU.2 c hc).le hζ))
      have hmem : (q₀.1, 1 / q₀.2) ∈ U₀ ×ˢ ball 0 ρ :=
        ⟨mem_ball_self hδU_pos, by simpa [mem_ball_zero_iff] using hρ_gt⟩
      have hmap : ContinuousAt (fun q : ℂ × ℂ => (q.1, 1 / q.2)) q₀ :=
        continuous_fst.continuousAt.prodMk (continuousAt_const.div continuous_snd.continuousAt hw₀0)
      have hL_at : ContinuousAt (fun q : ℂ × ℂ => L_disk (gStep (ψN k) q.1) (1 / q.2)) q₀ :=
        (hL_cont.continuousAt ((hU₀_open.prod isOpen_ball).mem_nhds hmem)).comp
          (f := fun q : ℂ × ℂ => (q.1, 1 / q.2)) hmap
      exact (continuous_snd.continuousAt.mul (Complex.continuous_exp.continuousAt.comp (hL_at.div_const 2))).continuousWithinAt
    -- Property (h): iter c (k+1) (ψN (k+1) c w) = ψ₀ c (w ^ (2^(k+1)))
    have hiter_eq : ∀ c w, rad (k + 1) c < Real.log ‖w‖ →
        iter c (k + 1) (ψN (k + 1) c w) = ψ₀ c (w ^ (2 ^ (k + 1))) := by
      intro c w hw
      have hdom_k : rad k c < Real.log ‖w ^ 2‖ := by
        rw [norm_pow, Real.log_pow]; push_cast; linarith [rad_le_two_mul_rad_succ k c]
      rw [iter_succ', hfunc c w hw, ih.iter_eq c (w ^ 2) hdom_k, ← pow_mul, pow_succ']
    -- Property (i): agree_prev
    have hagree_step : ∀ c w, rad k c < Real.log ‖w‖ → ψN (k + 1) c w = ψN k c w := by
      intro c w hw
      have hrad_le : rad (k + 1) c ≤ rad k c := by
        unfold rad
        refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
        have hpos : 0 ≤ Real.log (R₀ c) := Real.log_nonneg (by unfold R₀; linarith [norm_nonneg c])
        exact div_le_div_of_nonneg_left hpos (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      set R := Real.exp (rad k c)
      have hR : 0 ≤ R := (Real.exp_pos _).le
      have hdom_eq : {u : ℂ | R < ‖u‖} = {u : ℂ | rad k c < Real.log ‖u‖} := by
        ext u; exact (log_norm_gt_iff (rad_pos k c) u).symm
      have hnz_k : ∀ u : ℂ, R < ‖u‖ → ψN k c u ≠ 0 := by
        intro u hu h0
        have hu' : rad k c < Real.log ‖u‖ := (log_norm_gt_iff (rad_pos k c) u).mpr hu
        have hG := ih.G_eq c u hu'
        rw [h0] at hG
        have : G c 0 ≤ rad k c := le_max_right _ _
        linarith
      let ratio : ℂ → ℂ := fun u => ψN (k + 1) c u / ψN k c u
      have hratio_pm : ∀ u : ℂ, R < ‖u‖ → ratio u = 1 ∨ ratio u = -1 := by
        intro u hu
        have hu_k : rad k c < Real.log ‖u‖ := (log_norm_gt_iff (rad_pos k c) u).mpr hu
        have hu_k1 : rad (k + 1) c < Real.log ‖u‖ := lt_of_le_of_lt hrad_le hu_k
        have hsq : (ψN (k + 1) c u) ^ 2 = (ψN k c u) ^ 2 := by
          have h1 := hfunc c u hu_k1
          have h2 := ih.func_self c u hu_k
          exact add_right_cancel (h1.trans h2.symm)
        have hr2 : (ratio u) ^ 2 = 1 := by
          dsimp [ratio]; rw [div_pow, hsq, div_self (pow_ne_zero 2 (hnz_k u hu))]
        exact sq_eq_one_iff.mp hr2
      have hratio_cont : ContinuousOn ratio {u : ℂ | R < ‖u‖} := by
        have h1 : ContinuousOn (ψN (k + 1) c) {u : ℂ | R < ‖u‖} := by
          rw [hdom_eq]; exact (hdiff c).continuousOn.mono (fun u hu => lt_of_le_of_lt hrad_le hu)
        have h2 : ContinuousOn (ψN k c) {u : ℂ | R < ‖u‖} := by
          rw [hdom_eq]; exact (ih.diff c).continuousOn
        exact h1.div h2 hnz_k
      have hex_one : ∃ u₀ : ℂ, R < ‖u₀‖ ∧ ratio u₀ = 1 := by
        set u₀ : ℂ := ((R₀ c + 1 : ℝ) : ℂ)
        have hu₀R0 : R₀ c < ‖u₀‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [R₀_pos c])]; linarith
        have hu₀R : R < ‖u₀‖ := lt_of_le_of_lt
          (by dsimp [R]; exact (Real.exp_le_exp.mpr (rad_le_log_R₀ k c)).trans_eq (Real.exp_log (R₀_pos c)))
          hu₀R0
        refine ⟨u₀, hu₀R, ?_⟩
        dsimp [ratio]
        rw [hagree c u₀ hu₀R0, ih.agree c u₀ hu₀R0, div_self (by rw [← ih.agree c u₀ hu₀R0]; exact hnz_k u₀ hu₀R)]
      have hwR : R < ‖w‖ := (log_norm_gt_iff (rad_pos k c) w).mp hw
      have h1 := sign_const_on_norm_gt hR hratio_cont hratio_pm hex_one w hwR
      exact (div_eq_one_iff_eq (hnz_k w hwR)).mp h1
    have hfunc_self : ∀ c w, rad (k + 1) c < Real.log ‖w‖ →
        (ψN (k + 1) c w) ^ 2 + c = ψN (k + 1) c (w ^ 2) := by
      intro c w hw
      have hdom_k : rad k c < Real.log ‖w ^ 2‖ := by
        rw [norm_pow, Real.log_pow]; push_cast; linarith [rad_le_two_mul_rad_succ k c]
      rw [hfunc c w hw, hagree_step c (w ^ 2) hdom_k]
    have hagree_prev : ∀ (m : ℕ), m ≤ k + 1 → ∀ c w, rad m c < Real.log ‖w‖ → ψN (k + 1) c w = ψN m c w := by
      intro m hm c w hw
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rfl
      · have hle : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hrad_mk : rad k c ≤ rad m c := by
          unfold rad
          refine max_le (le_trans ?_ (le_max_left _ _)) (le_max_right _ _)
          have hpos : 0 ≤ Real.log (R₀ c) := Real.log_nonneg (by unfold R₀; linarith [norm_nonneg c])
          exact div_le_div_of_nonneg_left hpos (by positivity) (pow_le_pow_right₀ (by norm_num) hle)
        rw [hagree_step c w (lt_of_le_of_lt hrad_mk hw), ih.agree_prev m hle c w hw]
    exact ⟨hdiff, hcont, hagree, hG_eq, hodd, hbij, hiter_eq, hfunc_self, hagree_prev⟩

/- ### Section 6: The Douady–Hubbard map `Φ : mandelbrotSetᶜ → {w | 1 < ‖w‖}` -/

lemma exists_rad_lt_G_c {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) :
    ∃ k : ℕ, rad k c < G c c := by
  have hG0 : 0 < G c 0 := G_pos ((escapes_zero_iff c).2 hc)
  have hGc : G c 0 < G c c := by rw [G_c_eq_two_G_zero]; linarith
  have hlim : Tendsto (fun k : ℕ => Real.log (R₀ c) / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => Real.log (R₀ c) * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 (Real.log (R₀ c) * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)))
    simpa [div_eq_mul_inv] using h1
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hlim) (G c c) (by linarith)).exists
  refine ⟨k, max_lt ?_ hGc⟩
  have hnn : 0 ≤ Real.log (R₀ c) / (2 : ℝ) ^ k :=
    div_nonneg (Real.log_nonneg (by unfold R₀; linarith [norm_nonneg c])) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
  exact hk

noncomputable def kOf {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : ℕ :=
  Classical.choose (exists_rad_lt_G_c hc)

lemma rad_kOf_lt {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : rad (kOf hc) c < G c c :=
  Classical.choose_spec (exists_rad_lt_G_c hc)

noncomputable def Φ (c : ℂ) : ℂ :=
  if hc : c ∈ mandelbrotSetᶜ then
    Classical.choose (((ψN_spec (kOf hc)).bij c).2.2 (rad_kOf_lt hc))
  else 0

lemma ψN_Φ_kOf {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) :
    rad (kOf hc) c < Real.log ‖Φ c‖ ∧ ψN (kOf hc) c (Φ c) = c := by
  rw [Φ, dif_pos hc]
  exact Classical.choose_spec (((ψN_spec (kOf hc)).bij c).2.2 (rad_kOf_lt hc))

lemma log_norm_Φ {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : Real.log ‖Φ c‖ = G c c := by
  have ⟨hdom, heq⟩ := ψN_Φ_kOf hc
  have hG := (ψN_spec (kOf hc)).G_eq c (Φ c) hdom
  rw [heq] at hG
  exact hG.symm

lemma norm_Φ_eq_exp_G {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : ‖Φ c‖ = Real.exp (G c c) := by
  have hGpos : 0 < G c c := by rw [G_c_eq_two_G_zero]; linarith [G_pos ((escapes_zero_iff c).2 hc)]
  have hlog := log_norm_Φ hc
  have hne : ‖Φ c‖ ≠ 0 := by
    intro h0; rw [h0, Real.log_zero] at hlog; linarith
  rw [← hlog, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hne.symm)]

lemma one_lt_norm_Φ {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : 1 < ‖Φ c‖ := by
  rw [norm_Φ_eq_exp_G hc, Real.one_lt_exp_iff, G_c_eq_two_G_zero]
  linarith [G_pos ((escapes_zero_iff c).2 hc)]

lemma ψN_Φ_of_rad_lt {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) {k : ℕ} (hk : rad k c < G c c) :
    rad k c < Real.log ‖Φ c‖ ∧ ψN k c (Φ c) = c := by
  have hdom_k : rad k c < Real.log ‖Φ c‖ := by rwa [log_norm_Φ hc]
  refine ⟨hdom_k, ?_⟩
  have ⟨hdom₀, heq₀⟩ := ψN_Φ_kOf hc
  set m := max k (kOf hc)
  have h1 : ψN m c (Φ c) = ψN k c (Φ c) := (ψN_spec m).agree_prev k (le_max_left _ _) c (Φ c) hdom_k
  have h2 : ψN m c (Φ c) = ψN (kOf hc) c (Φ c) := (ψN_spec m).agree_prev (kOf hc) (le_max_right _ _) c (Φ c) hdom₀
  rw [← h1, h2, heq₀]

lemma Φ_pow_eq_φ_P {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) {k : ℕ} (hk : rad k c < G c c) :
    (Φ c) ^ (2 ^ k) = φ c (P (k + 1) c) := by
  have ⟨hdom, heq⟩ := ψN_Φ_of_rad_lt hc hk
  have hit := (ψN_spec k).iter_eq c (Φ c) hdom
  rw [heq] at hit
  have hP : iter c k c = P (k + 1) c := by
    change iter c k c = iter c (k + 1) 0
    rw [iter_add]
    change iter c k c = iter c k (P 1 c)
    rw [P_one]
  rw [hP] at hit
  have hR : R₀ c < ‖(Φ c) ^ (2 ^ k)‖ := by
    rw [norm_pow, norm_Φ_eq_exp_G hc, ← Real.exp_nat_mul]
    have h1 : Real.log (R₀ c) / (2 : ℝ) ^ k < G c c := lt_of_le_of_lt (le_max_left _ _) hk
    have h2 : Real.log (R₀ c) < (2 ^ k : ℕ) * G c c := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp h1
      push_cast; linarith
    exact lt_of_eq_of_lt (Real.exp_log (R₀_pos c)).symm (Real.exp_lt_exp.mpr h2)
  rw [hit, φ_ψ₀ hR]

lemma continuousOn_Φ : ContinuousOn Φ mandelbrotSetᶜ := by
  intro c₀ hc₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Pick sequence c_n → c₀ in mandelbrotSetᶜ with dist (Φ (c_n)) (Φ c₀) ≥ ε
  have hex : ∀ n : ℕ, ∃ c ∈ mandelbrotSetᶜ, dist c c₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (Φ c) (Φ c₀) := by
    intro n
    exact hnot (1 / ((n : ℝ) + 1)) (by positivity)
  choose seq hseq_mem hseq_dist hseq_far using hex
  have hseq_lim : Tendsto seq atTop (𝓝 c₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h2 := (div_lt_iff₀ hδ).mp hN
      nlinarith
    exact lt_trans (hseq_dist n) h1
  set k := kOf hc₀
  have hrad₀ : rad k c₀ < G c₀ c₀ := rad_kOf_lt hc₀
  have hGc_cont : ContinuousOn (fun c : ℂ => G c c) mandelbrotSetᶜ :=
    continuousOn_G.comp (continuous_id.prodMk continuous_id).continuousOn (fun c hc => by
      have := (escapes_zero_iff c).2 hc
      simpa [escapes_p_iff] using (escapes_p_iff c 0).2 this)
  have hGc_lim : Tendsto (fun n => G (seq n) (seq n)) atTop (𝓝 (G c₀ c₀)) :=
    (hGc_cont.continuousAt (isOpen_compl_mandelbrotSet.mem_nhds hc₀)).tendsto.comp hseq_lim
  have hrad_lim : Tendsto (fun n => rad k (seq n)) atTop (𝓝 (rad k c₀)) :=
    ((continuousOn_rad k).continuousAt (isOpen_compl_mandelbrotSet.mem_nhds hc₀)).tendsto.comp hseq_lim
  have hnorm_lim : Tendsto (fun n => ‖Φ (seq n)‖) atTop (𝓝 (Real.exp (G c₀ c₀))) := by
    have : (fun n => ‖Φ (seq n)‖) = fun n => Real.exp (G (seq n) (seq n)) :=
      funext fun n => norm_Φ_eq_exp_G (hseq_mem n)
    rw [this]
    exact Real.continuous_exp.continuousAt.tendsto.comp hGc_lim
  have hbd : ∀ᶠ n in atTop, Φ (seq n) ∈ closedBall (0 : ℂ) (Real.exp (G c₀ c₀) + 1) := by
    filter_upwards [(Metric.tendsto_nhds.mp hnorm_lim) 1 one_pos] with n hn
    rw [mem_closedBall_zero_iff]
    rw [Real.dist_eq, abs_lt] at hn
    linarith
  have hrad_ev : ∀ᶠ n in atTop, rad k (seq n) < G (seq n) (seq n) := by
    have hdiff : Tendsto (fun n => G (seq n) (seq n) - rad k (seq n)) atTop (𝓝 (G c₀ c₀ - rad k c₀)) :=
      hGc_lim.sub hrad_lim
    filter_upwards [hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hrad₀))] with n hn
    exact sub_pos.mp hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbd.and hrad_ev)
  let seq' : ℕ → ℂ := fun n => seq (n + N₀)
  have hseq'_lim : Tendsto seq' atTop (𝓝 c₀) := hseq_lim.comp (tendsto_add_atTop_nat N₀)
  have hmem_cb : ∀ n, Φ (seq' n) ∈ closedBall (0 : ℂ) (Real.exp (G c₀ c₀) + 1) :=
    fun n => (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).1
  obtain ⟨w₁, -, φ_sub, hφ_mono, hw₁_lim⟩ := (isCompact_closedBall (0 : ℂ) (Real.exp (G c₀ c₀) + 1)).tendsto_subseq hmem_cb
  have hw₁_norm : ‖w₁‖ = Real.exp (G c₀ c₀) := by
    have h1 : Tendsto (fun m => ‖Φ (seq' (φ_sub m))‖) atTop (𝓝 ‖w₁‖) :=
      continuous_norm.continuousAt.tendsto.comp hw₁_lim
    have h2 : Tendsto (fun m => ‖Φ (seq' (φ_sub m))‖) atTop (𝓝 (Real.exp (G c₀ c₀))) :=
      hnorm_lim.comp ((tendsto_add_atTop_nat N₀).comp hφ_mono.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hw₁_dom : rad k c₀ < Real.log ‖w₁‖ := by
    rw [hw₁_norm, Real.log_exp]; exact hrad₀
  have hopen_dom : IsOpen {q : ℂ × ℂ | q.1 ∈ mandelbrotSetᶜ ∧ rad k q.1 < Real.log ‖q.2‖} := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    have h1 : ∀ᶠ c in 𝓝 r.1, c ∈ mandelbrotSetᶜ := isOpen_compl_mandelbrotSet.mem_nhds hr.1
    have hr2_pos : 0 < ‖r.2‖ := lt_trans zero_lt_one (one_lt_norm_of_rad_lt hr.2)
    have hrad_at : ContinuousAt (fun s : ℂ × ℂ => rad k s.1) r :=
      ((continuousOn_rad k).continuousAt (isOpen_compl_mandelbrotSet.mem_nhds hr.1)).comp continuous_fst.continuousAt
    have hlog_at : ContinuousAt (fun s : ℂ × ℂ => Real.log ‖s.2‖) r :=
      continuous_snd.continuousAt.norm.log hr2_pos.ne'
    have hlt_at : ∀ᶠ s in 𝓝 r, rad k s.1 < Real.log ‖s.2‖ :=
      ((hlog_at.sub hrad_at).eventually (Ioi_mem_nhds (sub_pos.mpr hr.2))).mono fun s hs => sub_pos.mp hs
    exact (continuous_fst.continuousAt.eventually h1).and hlt_at
  have hpair_lim : Tendsto (fun m => (seq' (φ_sub m), Φ (seq' (φ_sub m)))) atTop (𝓝 (c₀, w₁)) :=
    (hseq'_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hw₁_lim
  have hψ_lim : Tendsto (fun m => ψN k (seq' (φ_sub m)) (Φ (seq' (φ_sub m)))) atTop (𝓝 (ψN k c₀ w₁)) :=
    ((ψN_spec k).cont.continuousAt (hopen_dom.mem_nhds ⟨hc₀, hw₁_dom⟩)).tendsto.comp hpair_lim
  have hψ_eq : ∀ m, ψN k (seq' (φ_sub m)) (Φ (seq' (φ_sub m))) = seq' (φ_sub m) := fun m =>
    (ψN_Φ_of_rad_lt (hseq_mem (φ_sub m + N₀)) (hN₀ (φ_sub m + N₀) (Nat.le_add_left N₀ _)).2).2
  have hψ_w1 : ψN k c₀ w₁ = c₀ := by
    simp only [hψ_eq] at hψ_lim
    exact tendsto_nhds_unique hψ_lim (hseq'_lim.comp hφ_mono.tendsto_atTop)
  have hw₁_eq : w₁ = Φ c₀ :=
    ((ψN_spec k).bij c₀).2.1 hw₁_dom (ψN_Φ_kOf hc₀).1 (hψ_w1.trans (ψN_Φ_kOf hc₀).2.symm)
  have hfar : ε ≤ dist w₁ (Φ c₀) :=
    ge_of_tendsto (continuous_id.dist continuous_const |>.continuousAt.tendsto.comp hw₁_lim)
      (Eventually.of_forall fun m => hseq_far (φ_sub m + N₀))
  rw [hw₁_eq, dist_self] at hfar
  linarith

lemma differentiableOn_Φ : DifferentiableOn ℂ Φ mandelbrotSetᶜ := by
  intro c₀ hc₀
  set k := kOf hc₀
  have hrad₀ : rad k c₀ < G c₀ c₀ := rad_kOf_lt hc₀
  set n : ℕ := 2 ^ k
  have hn_pos : 0 < n := by positivity
  have hΦ0_ne : Φ c₀ ≠ 0 := by
    have := one_lt_norm_Φ hc₀; intro h0; rw [h0, norm_zero] at this; linarith
  have hpow_deriv : HasStrictDerivAt (fun w : ℂ => w ^ n) ((n : ℂ) * (Φ c₀) ^ (n - 1)) (Φ c₀) :=
    hasStrictDerivAt_pow n (Φ c₀)
  have hd_ne : (n : ℂ) * (Φ c₀) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne') (pow_ne_zero _ hΦ0_ne)
  let e := (hpow_deriv.hasStrictFDerivAt_equiv hd_ne).toOpenPartialHomeomorph (fun w : ℂ => w ^ n)
  have he_src : Φ c₀ ∈ e.source := (hpow_deriv.hasStrictFDerivAt_equiv hd_ne).mem_toOpenPartialHomeomorph_source
  have he_tgt : (Φ c₀) ^ n ∈ e.target := (hpow_deriv.hasStrictFDerivAt_equiv hd_ne).image_mem_toOpenPartialHomeomorph_target
  have he_symm_diff : DifferentiableAt ℂ e.symm ((Φ c₀) ^ n) := by
    have h1 : HasDerivAt (e : ℂ → ℂ) ((n : ℂ) * (Φ c₀) ^ (n - 1)) (e.symm ((Φ c₀) ^ n)) := by
      rw [show e.symm ((Φ c₀) ^ n) = Φ c₀ from e.left_inv he_src]
      exact hpow_deriv.hasDerivAt
    exact (e.hasDerivAt_symm he_tgt hd_ne h1).differentiableAt
  have hGc_cont : ContinuousOn (fun c : ℂ => G c c) mandelbrotSetᶜ :=
    continuousOn_G.comp (continuous_id.prodMk continuous_id).continuousOn (fun c hc => by
      have := (escapes_zero_iff c).2 hc
      simpa [escapes_p_iff] using (escapes_p_iff c 0).2 this)
  have hrad_ev : ∀ᶠ c in 𝓝 c₀, c ∈ mandelbrotSetᶜ ∧ rad k c < G c c := by
    have h1 : ∀ᶠ c in 𝓝 c₀, c ∈ mandelbrotSetᶜ := isOpen_compl_mandelbrotSet.mem_nhds hc₀
    have hdiff : ContinuousAt (fun c => G c c - rad k c) c₀ :=
      (hGc_cont.continuousAt h1).sub ((continuousOn_rad k).continuousAt h1)
    exact h1.and ((hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hrad₀))).mono fun c hc => sub_pos.mp hc)
  have hΦ_src : ∀ᶠ c in 𝓝 c₀, Φ c ∈ e.source :=
    (continuousOn_Φ.continuousAt (isOpen_compl_mandelbrotSet.mem_nhds hc₀)).eventually (e.open_source.mem_nhds he_src)
  have hbig0 : 4 + ‖c₀‖ < ‖P (k + 1) c₀‖ := by
    have hG_P : Real.log (2 * (4 + ‖c₀‖)) < G c₀ (P (k + 1) c₀) := by
      have hiter : P (k + 1) c₀ = iter c₀ k c₀ := by
        change iter c₀ (k + 1) 0 = iter c₀ k c₀
        rw [iter_add]; change iter c₀ k (P 1 c₀) = _; rw [P_one]
      rw [hiter, G_iter]
      have h1 : Real.log (R₀ c₀) / (2 : ℝ) ^ k < G c₀ c₀ := lt_of_le_of_lt (le_max_left _ _) hrad₀
      have h2 : Real.log (R₀ c₀) < (2 : ℝ) ^ k * G c₀ c₀ := by
        have := (div_lt_iff₀ (pow_pos two_pos k)).mp h1
        linarith
      have h3 : Real.log (2 * (4 + ‖c₀‖)) < Real.log (R₀ c₀) :=
        Real.log_lt_log (by linarith [norm_nonneg c₀]) (by unfold R₀; linarith [norm_nonneg c₀])
      linarith
    exact big_of_G_gt hG_P
  have hopen_big : IsOpen {c : ℂ | 4 + ‖c‖ < ‖P (k + 1) c‖} :=
    isOpen_lt (continuous_const.add continuous_norm) (continuous_P (k + 1)).norm
  have hd_φP : DifferentiableAt ℂ (fun c => φ c (P (k + 1) c)) c₀ :=
    (differentiableOn_φ_P (k + 1)).differentiableAt (hopen_big.mem_nhds hbig0)
  have hcomp_diff : DifferentiableAt ℂ (fun c => e.symm (φ c (P (k + 1) c))) c₀ := by
    have hval : φ c₀ (P (k + 1) c₀) = (Φ c₀) ^ n := (Φ_pow_eq_φ_P hc₀ hrad₀).symm
    rw [← hval] at he_symm_diff
    exact he_symm_diff.comp c₀ hd_φP
  have heq : Φ =ᶠ[𝓝 c₀] fun c => e.symm (φ c (P (k + 1) c)) := by
    filter_upwards [hrad_ev, hΦ_src] with c ⟨hc, hk⟩ hsrc
    rw [← Φ_pow_eq_φ_P hc hk]
    exact (e.left_inv hsrc).symm
  exact (hcomp_diff.congr_of_eventuallyEq heq).differentiableWithinAt

noncomputable def Φ_big (c : ℂ) : ℂ :=
  c * Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + 1 / c) + (1 / 2 : ℂ) * ψ c (c ^ 2 + c))

lemma P_two (c : ℂ) : P 2 c = c ^ 2 + c := by
  rw [P_succ, P_one]

lemma big_P_two {c : ℂ} (hc : 1000 < ‖c‖) : 4 + ‖c‖ < ‖P 2 c‖ := by
  rw [P_two]
  have h := norm_p_ge (c := c) (z := c) (by linarith) le_rfl
  nlinarith

lemma rad_one_lt_G_c {c : ℂ} (hc : 1000 < ‖c‖) : rad 1 c < G c c := by
  have hcM : c ∈ mandelbrotSetᶜ := (mem_compl_mandelbrotSet_iff c).2 ⟨1, by rw [P_one]; linarith⟩
  have hG0 : 0 < G c 0 := G_pos ((escapes_zero_iff c).2 hcM)
  have hP2 : 4 + ‖c‖ < ‖P 2 c‖ := big_P_two hc
  have hG_P2 : G c (P 2 c) = 2 * G c c := by
    rw [P_two, G_p]
  have hnorm_P2 : ‖c‖ * (‖c‖ - 1) ≤ ‖P 2 c‖ := by
    rw [P_two]; exact norm_p_ge (by linarith) le_rfl
  have hφ_P2 : R₀ c < ‖φ c (P 2 c)‖ := by
    have hre : -1 / 4 ≤ (ψ c (P 2 c)).re := by
      have h1 := abs_re_le_norm (ψ c (P 2 c))
      have h2 := norm_ψ_le_quarter hP2
      linarith [neg_abs_le (ψ c (P 2 c)).re]
    have hexp : (1 / 2 : ℝ) < Real.exp (-1 / 4) := by
      have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
    have hnorm_φ : (1 / 2) * ‖P 2 c‖ ≤ ‖φ c (P 2 c)‖ := by
      rw [φ, norm_mul, Complex.norm_exp]
      have := mul_le_mul_of_nonneg_left (hexp.le.trans (Real.exp_le_exp.mpr hre)) (norm_nonneg (P 2 c))
      linarith
    unfold R₀; nlinarith
  have hlog : Real.log (R₀ c) < 2 * G c c := by
    rw [← hG_P2, G_eq_log_norm_φ hP2]
    exact Real.log_lt_log (R₀_pos c) hφ_P2
  unfold rad
  refine max_lt ?_ (by rw [G_c_eq_two_G_zero]; linarith)
  rw [pow_one]
  linarith

lemma Φ_eq_Φ_big {c : ℂ} (hc : 10000 < ‖c‖) : Φ c = Φ_big c := by
  have hc1000 : 1000 < ‖c‖ := by linarith
  have hcM : c ∈ mandelbrotSetᶜ := (mem_compl_mandelbrotSet_iff c).2 ⟨1, by rw [P_one]; linarith⟩
  have hrad1 : rad 1 c < G c c := rad_one_lt_G_c hc1000
  have hP2 : 4 + ‖c‖ < ‖c ^ 2 + c‖ := by simpa [P_two] using big_P_two hc1000
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; linarith
  have hsq : (Φ c) ^ 2 = (Φ_big c) ^ 2 := by
    have h1 := Φ_pow_eq_φ_P hcM hrad1
    simp only [pow_one] at h1
    rw [h1, P_two, φ, Φ_big, mul_pow, ← Complex.exp_nat_mul]
    have h2 : (2 : ℂ) * ((1 / 2 : ℂ) * Complex.log (1 + 1 / c) + (1 / 2 : ℂ) * ψ c (c ^ 2 + c)) =
        Complex.log (1 + 1 / c) + ψ c (c ^ 2 + c) := by ring
    push_cast
    rw [h2, Complex.exp_add]
    have hne : 1 + 1 / c ≠ 0 := by
      intro h0
      have : ‖(1 : ℂ) / c‖ = 1 := by
        have : (1 : ℂ) / c = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      rw [norm_div, norm_one] at this
      have : (1 : ℝ) = ‖c‖ := (div_eq_one_iff_eq (by linarith)).mp this
      linarith
    rw [Complex.exp_log hne]
    have hmul : c ^ 2 * (1 + 1 / c) = c ^ 2 + c := by field_simp [hc0]
    rw [← mul_assoc, hmul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · exfalso
    -- Show ‖c / Φ c - 1‖ ≤ 1/100 while ‖c / (-Φ_big c) - 1‖ > 1
    have hΦ_ne : Φ c ≠ 0 := by have := one_lt_norm_Φ hcM; intro h0; rw [h0, norm_zero] at this; linarith
    have hΦ_big_norm : ‖Φ c‖ ≥ ‖c‖ / 2 := by
      have hsq_n : ‖Φ c‖ ^ 2 = ‖φ c (c ^ 2 + c)‖ := by
        have h1 := Φ_pow_eq_φ_P hcM hrad1
        simp only [pow_one] at h1
        rw [← norm_pow, h1, P_two]
      have hnorm_P2 : ‖c‖ * (‖c‖ - 1) ≤ ‖c ^ 2 + c‖ := norm_p_ge (by linarith) le_rfl
      have hre : -1 / 4 ≤ (ψ c (c ^ 2 + c)).re := by
        have h1 := abs_re_le_norm (ψ c (c ^ 2 + c))
        have h2 := norm_ψ_le_quarter hP2
        linarith [neg_abs_le (ψ c (c ^ 2 + c)).re]
      have hexp : (1 / 2 : ℝ) < Real.exp (-1 / 4) := by
        have := Real.add_one_le_exp (-1 / 4 : ℝ); linarith
      have hφ_ge : (1 / 2) * ‖c ^ 2 + c‖ ≤ ‖φ c (c ^ 2 + c)‖ := by
        rw [φ, norm_mul, Complex.norm_exp]
        have := mul_le_mul_of_nonneg_left (hexp.le.trans (Real.exp_le_exp.mpr hre)) (norm_nonneg (c ^ 2 + c))
        linarith
      nlinarith [norm_nonneg (Φ c)]
    -- Bound ‖L_disk (gStep ψ₀ c) (1 / Φ c)‖ ≤ 1 / 100
    let g := gStep ψ₀ c
    set r_g : ℝ := 1 / (2 * Real.sqrt (R₀ c))
    have hr_g_pos : 0 < r_g := div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr (R₀_pos c)))
    have hr_g_sq : r_g ^ 2 = 1 / (4 * R₀ c) := by
      dsimp [r_g]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (R₀_pos c).le]
      ring
    have hg_bd : ∀ ζ ∈ ball (0 : ℂ) r_g, ‖g ζ - 1‖ ≤ 1 / 400 := by
      intro ζ hζ
      by_cases h0 : ζ = 0
      · simp [g, gStep, h0]
      · have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
        rw [mem_ball_zero_iff] at hζ
        have hζ2 : ‖ζ‖ ^ 2 < 1 / (4 * R₀ c) := by
          rw [← hr_g_sq]; exact pow_lt_pow_left₀ hζ hζpos.le (by norm_num)
        have hbig : R₀ c < ‖1 / ζ ^ 2‖ := by
          rw [norm_div, norm_one, norm_pow, lt_div_iff₀ (pow_pos hζpos 2)]
          have h1 : 4 * R₀ c * ‖ζ‖ ^ 2 < 1 := by
            have := mul_lt_mul_of_pos_left hζ2 (by linarith [R₀_pos c] : (0 : ℝ) < 4 * R₀ c)
            rwa [mul_one_div_cancel (by linarith [R₀_pos c])] at this
          nlinarith [R₀_pos c, pow_pos hζpos 2]
        have heq : g ζ - 1 = ((ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c) * ζ ^ 2 := by
          simp only [g, gStep, if_neg h0]
          have hζ2ne : ζ ^ 2 ≠ 0 := pow_ne_zero 2 h0
          field_simp [hζ2ne]; ring
        rw [heq, norm_mul, norm_pow]
        have htri : ‖(ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c‖ ≤ 4 + ‖c‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_ψ₀_sub_le hbig) le_rfl)
        calc ‖(ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c‖ * ‖ζ‖ ^ 2
            ≤ (4 + ‖c‖) * (1 / (4 * R₀ c)) :=
              mul_le_mul htri hζ2.le (pow_nonneg (norm_nonneg ζ) 2) (by linarith [norm_nonneg c])
          _ = 1 / 400 := by unfold R₀; field_simp; ring
    have hg_diff_rg : DifferentiableOn ℂ g (ball 0 r_g) := by
      rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds (mem_ball_self hr_g_pos))]
      refine ⟨?_, ?_⟩
      · intro ζ hζ
        have h0 : ζ ≠ 0 := hζ.2
        have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
        have hζb : ‖ζ‖ < r_g := by simpa [mem_ball_zero_iff] using hζ.1
        have hζ2 : ‖ζ‖ ^ 2 < 1 / (4 * R₀ c) := by
          rw [← hr_g_sq]; exact pow_lt_pow_left₀ hζb hζpos.le (by norm_num)
        have hbig : R₀ c < ‖1 / ζ ^ 2‖ := by
          rw [norm_div, norm_one, norm_pow, lt_div_iff₀ (pow_pos hζpos 2)]
          have h1 : 4 * R₀ c * ‖ζ‖ ^ 2 < 1 := by
            have := mul_lt_mul_of_pos_left hζ2 (by linarith [R₀_pos c] : (0 : ℝ) < 4 * R₀ c)
            rwa [mul_one_div_cancel (by linarith [R₀_pos c])] at this
          nlinarith [R₀_pos c, pow_pos hζpos 2]
        have hopenR : IsOpen {w : ℂ | R₀ c < ‖w‖} := isOpen_lt continuous_const continuous_norm
        have hd_inv : DifferentiableAt ℂ (fun ξ : ℂ => 1 / ξ ^ 2) ζ :=
          (differentiableAt_const 1).div (differentiableAt_id.pow 2) (pow_ne_zero 2 h0)
        have hd_ψ : DifferentiableAt ℂ (fun ξ : ℂ => ψ₀ c (1 / ξ ^ 2)) ζ := by
          change DifferentiableAt ℂ (ψ₀ c ∘ fun ξ : ℂ => 1 / ξ ^ 2) ζ
          exact ((differentiableOn_ψ₀_right c).differentiableAt (hopenR.mem_nhds hbig)).comp ζ hd_inv
        have hd_prod : DifferentiableAt ℂ (fun ξ : ℂ => (ψ₀ c (1 / ξ ^ 2) - c) * ξ ^ 2) ζ :=
          (hd_ψ.sub (differentiableAt_const c)).mul (differentiableAt_id.pow 2)
        have heq : g =ᶠ[𝓝 ζ] fun ξ => (ψ₀ c (1 / ξ ^ 2) - c) * ξ ^ 2 := by
          filter_upwards [isOpen_ne.mem_nhds h0] with ξ hξ
          simp [g, gStep, hξ]
        exact (hd_prod.congr_of_eventuallyEq heq).differentiableWithinAt
      · rw [Metric.continuousAt_iff]
        intro ε hε
        set δ₀ := min (r_g / 2) (Real.sqrt (ε / (4 + ‖c‖ + 1)) / 2)
        have hδ₀ : 0 < δ₀ := lt_min (half_pos hr_g_pos)
          (half_pos (Real.sqrt_pos.mpr (div_pos hε (by linarith [norm_nonneg c]))))
        refine ⟨δ₀, hδ₀, fun ζ hζ => ?_⟩
        rw [dist_zero_right] at hζ
        rw [dist_eq_norm]
        by_cases h0 : ζ = 0
        · simp [g, gStep, h0, hε]
        · have hζpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
          have hζb : ‖ζ‖ < r_g := lt_of_lt_of_le hζ ((min_le_left _ _).trans (half_lt_self hr_g_pos).le)
          have hζ2 : ‖ζ‖ ^ 2 < 1 / (4 * R₀ c) := by
            rw [← hr_g_sq]; exact pow_lt_pow_left₀ hζb hζpos.le (by norm_num)
          have hbig : R₀ c < ‖1 / ζ ^ 2‖ := by
            rw [norm_div, norm_one, norm_pow, lt_div_iff₀ (pow_pos hζpos 2)]
            have h1 : 4 * R₀ c * ‖ζ‖ ^ 2 < 1 := by
              have := mul_lt_mul_of_pos_left hζ2 (by linarith [R₀_pos c] : (0 : ℝ) < 4 * R₀ c)
              rwa [mul_one_div_cancel (by linarith [R₀_pos c])] at this
            nlinarith [R₀_pos c, pow_pos hζpos 2]
          have heq : g ζ - g 0 = ((ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c) * ζ ^ 2 := by
            simp only [g, gStep, if_neg h0, ↓reduceIte]
            have hζ2ne : ζ ^ 2 ≠ 0 := pow_ne_zero 2 h0
            field_simp [hζ2ne]
            ring
          rw [heq, norm_mul, norm_pow]
          have htri : ‖(ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c‖ ≤ 4 + ‖c‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_ψ₀_sub_le hbig) le_rfl)
          have hlt2 : ‖ζ‖ ^ 2 < ε / (4 + ‖c‖ + 1) := by
            have hlt : ‖ζ‖ < Real.sqrt (ε / (4 + ‖c‖ + 1)) :=
              lt_of_lt_of_le hζ ((min_le_right _ _).trans
                (half_lt_self (Real.sqrt_pos.mpr (div_pos hε (by linarith [norm_nonneg c])))).le)
            calc ‖ζ‖ ^ 2 < (Real.sqrt (ε / (4 + ‖c‖ + 1))) ^ 2 := pow_lt_pow_left₀ hlt hζpos.le (by norm_num)
              _ = ε / (4 + ‖c‖ + 1) := Real.sq_sqrt (div_pos hε (by linarith [norm_nonneg c])).le
          calc ‖(ψ₀ c (1 / ζ ^ 2) - 1 / ζ ^ 2) - c‖ * ‖ζ‖ ^ 2
              ≤ (4 + ‖c‖ + 1) * ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
            _ < (4 + ‖c‖ + 1) * (ε / (4 + ‖c‖ + 1)) :=
                mul_lt_mul_of_pos_left hlt2 (by linarith [norm_nonneg c])
            _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg c])
    have hζ0_lt : ‖1 / Φ c‖ < r_g / 2 := by
      rw [norm_div, norm_one]
      have h1 : 1 / ‖Φ c‖ ≤ 2 / ‖c‖ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      refine h1.trans_lt ?_
      dsimp [r_g]
      have hsq_lt : (2 / ‖c‖) ^ 2 < (1 / (2 * Real.sqrt (R₀ c)) / 2) ^ 2 := by
        rw [div_pow, div_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt (R₀_pos c).le]
        unfold R₀
        have hden1 : 0 < ‖c‖ ^ 2 := by positivity
        have hden2 : 0 < 2 ^ 2 * (100 * (4 + ‖c‖)) * 2 ^ 2 := by positivity
        rw [div_div, div_lt_div_iff₀ hden1 hden2]
        nlinarith
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < ‖c‖), hr_g_pos]
    have hL_bd : ‖L_disk g (1 / Φ c)‖ ≤ 1 / 100 := by
      rw [L_disk]
      have hbd_int : ∀ t ∈ uIoc (0 : ℝ) 1,
          ‖(1 / Φ c) * (deriv g ((t : ℂ) * (1 / Φ c)) / g ((t : ℂ) * (1 / Φ c)))‖ ≤ 1 / 100 := by
        intro t ht
        rw [uIoc_of_le zero_le_one] at ht
        set w := (t : ℂ) * (1 / Φ c)
        have hw_lt : ‖w‖ < r_g / 2 := by
          dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          calc t * ‖1 / Φ c‖ ≤ 1 * ‖1 / Φ c‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
            _ = ‖1 / Φ c‖ := one_mul _
            _ < r_g / 2 := hζ0_lt
        have hcb_sub : closedBall w (r_g / 3) ⊆ ball 0 r_g := by
          intro ξ hξ
          rw [mem_ball_zero_iff]
          rw [mem_closedBall, dist_eq_norm] at hξ
          have htri : ‖ξ‖ ≤ ‖ξ - w‖ + ‖w‖ := by simpa using norm_add_le (ξ - w) w
          linarith
        have hdiff_sub : DiffContOnCl ℂ (fun ξ => g ξ - 1) (ball w (r_g / 3)) :=
          ⟨(hg_diff_rg.sub (differentiableOn_const 1)).mono (ball_subset_closedBall.trans hcb_sub),
           (hg_diff_rg.sub (differentiableOn_const 1)).continuousOn.mono
             (by rw [closure_ball w (by linarith : r_g / 3 ≠ 0)]; exact hcb_sub)⟩
        have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith : 0 < r_g / 3)
          hdiff_sub (fun ξ hξ => hg_bd ξ (hcb_sub (sphere_subset_closedBall hξ)))
        have hd_eq : deriv (fun ξ => g ξ - 1) w = deriv g w := by
          have : (fun ξ => g ξ - 1) = fun ξ => g ξ + (-1 : ℂ) := by ext; ring
          rw [this, deriv_add_const]
        rw [hd_eq] at hcauchy
        have hgw_ge : (1 / 2 : ℝ) ≤ ‖g w‖ := by
          have h1 := hg_bd w (by rw [mem_ball_zero_iff]; linarith)
          have h2 : 1 - ‖g w‖ ≤ ‖g w - 1‖ := by
            have := norm_sub_norm_le (1 : ℂ) (g w)
            rw [norm_one, norm_sub_rev] at this; exact this
          linarith
        rw [norm_mul, norm_div (deriv g w)]
        have hdiv_le : ‖deriv g w‖ / ‖g w‖ ≤ ((1 / 400) / (r_g / 3)) / (1 / 2) :=
          div_le_div₀ (by positivity) hcauchy (by norm_num) hgw_ge
        calc ‖1 / Φ c‖ * (‖deriv g w‖ / ‖g w‖)
            ≤ (r_g / 2) * (((1 / 400) / (r_g / 3)) / (1 / 2)) :=
              mul_le_mul hζ0_lt.le hdiv_le (by positivity) (by linarith)
          _ = 3 / 400 := by field_simp [hr_g_pos.ne']
          _ ≤ 1 / 100 := by norm_num
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
      simpa using hle
    have hc_div_close : ‖c / Φ c - 1‖ ≤ 1 / 100 := by
      have hψ1 : ψN 1 c (Φ c) = c := (ψN_Φ_of_rad_lt hcM hrad1).2
      have heq : c / Φ c = Complex.exp (L_disk g (1 / Φ c) / 2) := by
        nth_rw 1 [← hψ1]
        rw [ψN, mul_div_cancel_left₀ _ hΦ_ne]; rfl
      rw [heq]
      have hhalf : ‖L_disk g (1 / Φ c) / 2‖ ≤ 1 / 200 := by
        rw [norm_div, Complex.norm_ofNat]; linarith
      calc ‖Complex.exp (L_disk g (1 / Φ c) / 2) - 1‖
          ≤ 2 * ‖L_disk g (1 / Φ c) / 2‖ := norm_exp_sub_one_le (hhalf.trans (by norm_num))
        _ ≤ 1 / 100 := by linarith
    -- Meanwhile Φ_big c / c is close to 1, so Φ c = -Φ_big c makes c / Φ c close to -1!
    have hbig_close : ‖Φ_big c / c - 1‖ ≤ 1 / 100 := by
      rw [Φ_big, mul_div_cancel_left₀ _ hc0]
      set u := (1 / 2 : ℂ) * Complex.log (1 + 1 / c) + (1 / 2 : ℂ) * ψ c (c ^ 2 + c)
      have hu1 : ‖Complex.log (1 + 1 / c)‖ ≤ 3 / (2 * ‖c‖) := by
        have hq : ‖(1 : ℂ) / c‖ ≤ 1 / 2 := by
          rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
        calc ‖Complex.log (1 + 1 / c)‖ ≤ (3 / 2) * ‖(1 : ℂ) / c‖ := Complex.norm_log_one_add_half_le_self hq
          _ = 3 / (2 * ‖c‖) := by rw [norm_div, norm_one]; ring
      have hu2 : ‖ψ c (c ^ 2 + c)‖ ≤ 1 / ‖c‖ := by
        have h1 := norm_ψ_le hP2
        have h2 : ‖c‖ ≤ ‖c ^ 2 + c‖ := by
          have := norm_p_ge (c := c) (z := c) (by linarith) le_rfl; nlinarith
        exact h1.trans (one_div_le_one_div_of_le (by linarith) h2)
      have hu : ‖u‖ ≤ 1 / 200 := by
        have htri : ‖u‖ ≤ (1 / 2) * ‖Complex.log (1 + 1 / c)‖ + (1 / 2) * ‖ψ c (c ^ 2 + c)‖ := by
          calc ‖u‖ ≤ ‖(1 / 2 : ℂ) * Complex.log (1 + 1 / c)‖ + ‖(1 / 2 : ℂ) * ψ c (c ^ 2 + c)‖ := norm_add_le _ _
            _ = (1 / 2) * ‖Complex.log (1 + 1 / c)‖ + (1 / 2) * ‖ψ c (c ^ 2 + c)‖ := by
                rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
        calc ‖u‖ ≤ (1 / 2) * (3 / (2 * ‖c‖)) + (1 / 2) * (1 / ‖c‖) := by linarith
          _ = 5 / (4 * ‖c‖) := by ring
          _ ≤ 1 / 200 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := norm_exp_sub_one_le (hu.trans (by norm_num))
        _ ≤ 1 / 100 := by linarith
    -- Combine: (c / Φ c) * (Φ_big c / c) = -1, contradiction since both are within 1/100 of 1!
    have hprod : (c / Φ c) * (Φ_big c / c) = -1 := by
      rw [hneg]; field_simp [hc0, show Φ_big c ≠ 0 by intro h0; rw [h0, neg_zero] at hneg; exact hΦ_ne hneg]
    have hnear : ‖(c / Φ c) * (Φ_big c / c) - 1‖ < 1 := by
      have hid : (c / Φ c) * (Φ_big c / c) - 1 =
          (c / Φ c - 1) * (Φ_big c / c - 1) + (c / Φ c - 1) + (Φ_big c / c - 1) := by ring
      rw [hid]
      have h1 : ‖(c / Φ c - 1) * (Φ_big c / c - 1)‖ ≤ (1 / 100) * (1 / 100) := by
        rw [norm_mul]; exact mul_le_mul hc_div_close hbig_close (norm_nonneg _) (by norm_num)
      have h2 := norm_add_le ((c / Φ c - 1) * (Φ_big c / c - 1) + (c / Φ c - 1)) (Φ_big c / c - 1)
      have h3 := norm_add_le ((c / Φ c - 1) * (Φ_big c / c - 1)) (c / Φ c - 1)
      linarith
    rw [hprod] at hnear
    norm_num at hnear

lemma norm_Φ_div_sub_one_le {c : ℂ} (hc : 10000 < ‖c‖) : ‖Φ c / c - 1‖ ≤ 4 / ‖c‖ := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; linarith
  have hP2 : 4 + ‖c‖ < ‖c ^ 2 + c‖ := by simpa [P_two] using big_P_two (by linarith)
  rw [Φ_eq_Φ_big hc, Φ_big, mul_div_cancel_left₀ _ hc0]
  set u := (1 / 2 : ℂ) * Complex.log (1 + 1 / c) + (1 / 2 : ℂ) * ψ c (c ^ 2 + c)
  have hu1 : ‖Complex.log (1 + 1 / c)‖ ≤ 3 / (2 * ‖c‖) := by
    have hq : ‖(1 : ℂ) / c‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
    calc ‖Complex.log (1 + 1 / c)‖ ≤ (3 / 2) * ‖(1 : ℂ) / c‖ := Complex.norm_log_one_add_half_le_self hq
      _ = 3 / (2 * ‖c‖) := by rw [norm_div, norm_one]; ring
  have hu2 : ‖ψ c (c ^ 2 + c)‖ ≤ 1 / ‖c‖ := by
    have h1 := norm_ψ_le hP2
    have h2 : ‖c‖ ≤ ‖c ^ 2 + c‖ := by
      have := norm_p_ge (c := c) (z := c) (by linarith) le_rfl; nlinarith
    exact h1.trans (one_div_le_one_div_of_le (by linarith) h2)
  have hu : ‖u‖ ≤ 2 / ‖c‖ := by
    have htri : ‖u‖ ≤ (1 / 2) * ‖Complex.log (1 + 1 / c)‖ + (1 / 2) * ‖ψ c (c ^ 2 + c)‖ := by
      calc ‖u‖ ≤ ‖(1 / 2 : ℂ) * Complex.log (1 + 1 / c)‖ + ‖(1 / 2 : ℂ) * ψ c (c ^ 2 + c)‖ := norm_add_le _ _
        _ = (1 / 2) * ‖Complex.log (1 + 1 / c)‖ + (1 / 2) * ‖ψ c (c ^ 2 + c)‖ := by
            rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    calc ‖u‖ ≤ (1 / 2) * (3 / (2 * ‖c‖)) + (1 / 2) * (1 / ‖c‖) := by linarith
      _ = 5 / (4 * ‖c‖) := by ring
      _ ≤ 2 / ‖c‖ := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hu_half : ‖u‖ ≤ 1 / 2 := hu.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  calc ‖Complex.exp u - 1‖ ≤ 2 * ‖u‖ := norm_exp_sub_one_le hu_half
    _ ≤ 2 * (2 / ‖c‖) := mul_le_mul_of_nonneg_left hu (by norm_num)
    _ = 4 / ‖c‖ := by ring

lemma norm_Φ_sub_id_le {c : ℂ} (hc : 10000 < ‖c‖) : ‖Φ c - c‖ ≤ 4 := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc; linarith
  have heq : Φ c - c = c * (Φ c / c - 1) := by field_simp [hc0]
  rw [heq, norm_mul]
  calc ‖c‖ * ‖Φ c / c - 1‖ ≤ ‖c‖ * (4 / ‖c‖) := mul_le_mul_of_nonneg_left (norm_Φ_div_sub_one_le hc) (norm_nonneg c)
    _ = 4 := by field_simp [show ‖c‖ ≠ 0 by linarith]

lemma tendsto_Φ_div_id : Tendsto (fun c => Φ c / c) (Bornology.cobounded ℂ) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcb : ∀ᶠ c in Bornology.cobounded ℂ, max 10000 (4 / ε) < ‖c‖ :=
    (tendsto_cobounded_iff_norm.mp tendsto_id).eventually (eventually_gt_atTop _)
  filter_upwards [hcb] with c hc
  have hc10000 : 10000 < ‖c‖ := lt_of_le_of_lt (le_max_left _ _) hc
  have hc_eps : 4 / ε < ‖c‖ := lt_of_le_of_lt (le_max_right _ _) hc
  rw [dist_eq_norm]
  calc ‖Φ c / c - 1‖ ≤ 4 / ‖c‖ := norm_Φ_div_sub_one_le hc10000
    _ < ε := (div_lt_iff₀ (by linarith)).mpr (by have := (div_lt_iff₀ hε).mp hc_eps; linarith)

lemma norm_deriv_Φ_sub_one_lt {c : ℂ} (hc : 20000 < ‖c‖) : ‖deriv Φ c - 1‖ < 1 / 2 := by
  have hsub : closedBall c (‖c‖ / 2) ⊆ {w : ℂ | 10000 < ‖w‖} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le c w; rw [norm_sub_rev] at h1
    change 10000 < ‖w‖; linarith
  have hsubM : closedBall c (‖c‖ / 2) ⊆ mandelbrotSetᶜ := fun w hw =>
    (mem_compl_mandelbrotSet_iff w).2 ⟨1, by rw [P_one]; linarith [show 10000 < ‖w‖ from hsub hw]⟩
  have hR : 0 < ‖c‖ / 2 := by linarith
  have hdiff : DiffContOnCl ℂ (fun w => Φ w - w) (ball c (‖c‖ / 2)) :=
    ⟨(differentiableOn_Φ.sub differentiableOn_id).mono (ball_subset_closedBall.trans hsubM),
     (differentiableOn_Φ.sub differentiableOn_id).continuousOn.mono
       (by rw [closure_ball c hR.ne']; exact hsubM)⟩
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdiff
    (fun w hw => norm_Φ_sub_id_le (hsub (sphere_subset_closedBall hw)))
  have hd_eq : deriv (fun w => Φ w - w) c = deriv Φ c - 1 := by
    have hdΦ : DifferentiableAt ℂ Φ c :=
      differentiableOn_Φ.differentiableAt (isOpen_compl_mandelbrotSet.mem_nhds (hsubM (mem_closedBall_self hR.le)))
    exact (hdΦ.hasDerivAt.sub (hasDerivAt_id c)).deriv
  rw [hd_eq] at hcauchy
  calc ‖deriv Φ c - 1‖ ≤ 4 / (‖c‖ / 2) := hcauchy
    _ = 8 / ‖c‖ := by ring
    _ < 1 / 2 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma injOn_Φ_large : InjOn Φ {c : ℂ | 30000 < ‖c‖} := by
  intro c₁ hc₁ c₂ hc₂ heq
  change 30000 < ‖c₁‖ at hc₁
  change 30000 < ‖c₂‖ at hc₂
  by_contra hne
  by_cases hclose : ‖c₁ - c₂‖ ≤ 100
  · have hconv : Convex ℝ (closedBall c₁ 100) := convex_closedBall c₁ 100
    have hsub : closedBall c₁ 100 ⊆ {w : ℂ | 20000 < ‖w‖} := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have h1 := norm_sub_norm_le c₁ w; rw [norm_sub_rev] at h1
      change 20000 < ‖w‖; linarith
    have hlip : LipschitzOnWith (1 / 2 : NNReal) (fun w => Φ w - w) (closedBall c₁ 100) := by
      refine hconv.lipschitzOnWith_of_nnnorm_deriv_le (fun w hw => ?_) (fun w hw => ?_)
      · have hwM : w ∈ mandelbrotSetᶜ :=
          (mem_compl_mandelbrotSet_iff w).2 ⟨1, by rw [P_one]; linarith [show 20000 < ‖w‖ from hsub hw]⟩
        exact (differentiableOn_Φ.differentiableAt (isOpen_compl_mandelbrotSet.mem_nhds hwM)).sub differentiableAt_id
      · rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        have hwM : w ∈ mandelbrotSetᶜ :=
          (mem_compl_mandelbrotSet_iff w).2 ⟨1, by rw [P_one]; linarith [show 20000 < ‖w‖ from hsub hw]⟩
        have hdΦ := differentiableOn_Φ.differentiableAt (isOpen_compl_mandelbrotSet.mem_nhds hwM)
        have hd : HasDerivAt (fun x => Φ x - x) (deriv Φ w - 1) w := hdΦ.hasDerivAt.sub (hasDerivAt_id w)
        rw [hd.deriv]
        exact (norm_deriv_Φ_sub_one_lt (hsub hw)).le
    have hc2_mem : c₂ ∈ closedBall c₁ 100 := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hclose
    have hd := hlip.dist_le_mul c₁ (mem_closedBall_self (by norm_num)) c₂ hc2_mem
    have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [hcoe, dist_eq_norm, dist_eq_norm, show (Φ c₁ - c₁) - (Φ c₂ - c₂) = -(c₁ - c₂) by rw [heq]; ring,
      norm_neg] at hd
    have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith
  · push Not at hclose
    have h1 := norm_Φ_sub_id_le (by linarith : 10000 < ‖c₁‖)
    have h2 := norm_Φ_sub_id_le (by linarith : 10000 < ‖c₂‖)
    have htri : ‖c₁ - c₂‖ ≤ ‖Φ c₁ - c₁‖ + ‖Φ c₂ - c₂‖ := by
      have hid : c₁ - c₂ = -(Φ c₁ - c₁) + (Φ c₂ - c₂) := by rw [heq]; ring
      rw [hid]
      exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
    linarith

/- ### Section 7: Properness, local degree `N(w) = 1`, and inverse `F` -/

lemma norm_Φ_le_two_max {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) :
    ‖Φ c‖ ≤ 2 * max 2 ‖c‖ := by
  rw [norm_Φ_eq_exp_G hc]
  have h1 : G c c ≤ Real.log (2 * max 2 (max ‖c‖ ‖c‖)) := G_le_log c c
  rw [max_self] at h1
  exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (by
    have : (2 : ℝ) ≤ max 2 ‖c‖ := le_max_left _ _; linarith))

lemma isCompact_preimage_Φ {K : Set ℂ} (hK : IsCompact K) (hKsub : K ⊆ {w : ℂ | 1 < ‖w‖}) :
    IsCompact (mandelbrotSetᶜ ∩ Φ ⁻¹' K) := by
  by_cases hne : K.Nonempty
  · obtain ⟨w_min, hw_min_K, hw_min⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    have hm : 1 < ‖w_min‖ := hKsub hw_min_K
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    set R := max 10000 (M + 5)
    have hsub : mandelbrotSetᶜ ∩ Φ ⁻¹' K ⊆ closedBall (0 : ℂ) R := by
      intro c ⟨_, hcK⟩
      rw [mem_closedBall_zero_iff]
      by_contra hgt; push Not at hgt
      have hc10000 : 10000 < ‖c‖ := lt_of_le_of_lt (le_max_left _ _) hgt
      have hcM : M + 5 < ‖c‖ := lt_of_le_of_lt (le_max_right _ _) hgt
      have h1 := norm_Φ_sub_id_le hc10000
      have h2 := norm_sub_norm_le c (Φ c)
      rw [norm_sub_rev] at h2
      have h3 : ‖Φ c‖ ≤ M := by simpa [mem_closedBall_zero_iff] using hM hcK
      linarith
    have hclosed : IsClosed (mandelbrotSetᶜ ∩ Φ ⁻¹' K) := by
      rw [← isSeqClosed_iff_isClosed]
      intro seq c₀ hseq hlim
      have hc₀M : c₀ ∈ mandelbrotSetᶜ := by
        by_contra hc₀_in
        rw [mem_compl_iff, not_not] at hc₀_in
        have hG0 : Tendsto (fun n => G (seq n) (seq n)) atTop (𝓝 0) :=
          (tendsto_G_zero_at_mandelbrot hc₀_in).comp hlim
        have hnorm1 : Tendsto (fun n => ‖Φ (seq n)‖) atTop (𝓝 1) := by
          have : (fun n => ‖Φ (seq n)‖) = fun n => Real.exp (G (seq n) (seq n)) :=
            funext fun n => norm_Φ_eq_exp_G (hseq n).1
          rw [this]
          have h := Real.continuous_exp.continuousAt.tendsto.comp hG0
          rwa [Real.exp_zero] at h
        have hge : ‖w_min‖ ≤ 1 :=
          ge_of_tendsto hnorm1 (Eventually.of_forall fun n => show ‖w_min‖ ≤ ‖Φ (seq n)‖ from hw_min (hseq n).2)
        linarith
      refine ⟨hc₀M, ?_⟩
      have hΦ_lim : Tendsto (fun n => Φ (seq n)) atTop (𝓝 (Φ c₀)) :=
        (continuousOn_Φ.continuousAt (isOpen_compl_mandelbrotSet.mem_nhds hc₀M)).tendsto.comp hlim
      exact hK.isClosed.mem_of_tendsto hΦ_lim (Eventually.of_forall fun n => (hseq n).2)
    exact (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset hclosed hsub
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

lemma Φ_not_locally_const {c₀ : ℂ} (hc₀ : c₀ ∈ mandelbrotSetᶜ) :
    ¬ ∀ᶠ z in 𝓝 c₀, Φ z - Φ c₀ = 0 := by
  intro hev
  let C := connectedComponentIn mandelbrotSetᶜ c₀
  have hC_sub : C ⊆ mandelbrotSetᶜ := connectedComponentIn_subset mandelbrotSetᶜ c₀
  have hC_mem : c₀ ∈ C := mem_connectedComponentIn hc₀
  have hC_open : IsOpen C := isOpen_compl_mandelbrotSet.connectedComponentIn
  have hC_pre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hΦ_an : AnalyticOnNhd ℂ (fun z => Φ z - Φ c₀) mandelbrotSetᶜ :=
    (differentiableOn_Φ.sub (differentiableOn_const (Φ c₀))).analyticOnNhd isOpen_compl_mandelbrotSet
  have hC_zero : EqOn (fun z => Φ z - Φ c₀) 0 C :=
    (hΦ_an.mono hC_sub).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hC_pre hC_mem hev
  have h0_mem : (0 : ℂ) ∈ mandelbrotSet := by
    intro h0
    have hP0 : ∀ k, P k 0 = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [P_succ, ih]; ring
    have h0' : (0 : ℂ) ∈ mandelbrotSetᶜ := by
      rw [mem_compl_mandelbrotSet_iff_tendsto]; exact h0
    obtain ⟨n, hn⟩ := (mem_compl_mandelbrotSet_iff 0).1 h0'
    rw [hP0 n, norm_zero] at hn; linarith
  have hC_ne_univ : C ≠ univ := fun h => hC_sub (h ▸ mem_univ (0 : ℂ)) h0_mem
  have hfr_ne : (frontier C).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclosed : IsClosed C := by
      rw [← closure_subset_iff_isClosed]
      intro x hx
      have hx_ni : x ∉ frontier C := by rw [hemp]; exact notMem_empty x
      rw [frontier, Set.mem_sdiff, hC_open.interior_eq] at hx_ni
      tauto
    rcases isClopen_iff.mp ⟨hclosed, hC_open⟩ with h | h
    · exact (h ▸ hC_mem : c₀ ∈ (∅ : Set ℂ))
    · exact hC_ne_univ h
  obtain ⟨b, hb_cl, hb_nint⟩ := hfr_ne
  rw [hC_open.interior_eq] at hb_nint
  have hb_M : b ∈ mandelbrotSet := by
    by_contra hb_compl
    have hb_open : b ∈ mandelbrotSetᶜ := hb_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_compl_mandelbrotSet b hb_open
    obtain ⟨y, hyC, hyb⟩ := Metric.mem_closure_iff.mp hb_cl δ hδ
    have hconn_ball : IsConnected (ball b δ) := (convex_ball b δ).isConnected (nonempty_ball.mpr hδ)
    have hsub_union : C ∪ ball b δ ⊆ mandelbrotSetᶜ := union_subset hC_sub hball
    have hy_ball : y ∈ ball b δ := by rw [mem_ball, dist_comm]; exact hyb
    have hconn_union : IsPreconnected (C ∪ ball b δ) :=
      hC_pre.union' ⟨y, hyC, hy_ball⟩ hconn_ball.isPreconnected
    have hsub_C : C ∪ ball b δ ⊆ C :=
      hconn_union.subset_connectedComponentIn (Or.inl hC_mem) hsub_union
    exact hb_nint (hsub_C (Or.inr (mem_ball_self hδ)))
  obtain ⟨seq, hseqC, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hb_cl
  have hG0 : Tendsto (fun n => G (seq n) (seq n)) atTop (𝓝 0) :=
    (tendsto_G_zero_at_mandelbrot hb_M).comp hseq_lim
  have hG_const : ∀ n, G (seq n) (seq n) = G c₀ c₀ := by
    intro n
    have hΦeq : Φ (seq n) = Φ c₀ := sub_eq_zero.mp (hC_zero (hseqC n))
    rw [← log_norm_Φ (hC_sub (hseqC n)), hΦeq, log_norm_Φ hc₀]
  have h0eq : G c₀ c₀ = 0 := by
    simp only [hG_const] at hG0
    exact tendsto_nhds_unique tendsto_const_nhds hG0
  have hpos : 0 < G c₀ c₀ := by rw [G_c_eq_two_G_zero]; linarith [G_pos ((escapes_zero_iff c₀).2 hc₀)]
  linarith

lemma Φ_local_factor {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) :
    ∃ (k : ℕ) (g : ℂ → ℂ), 1 ≤ k ∧ AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
      ∀ᶠ z in 𝓝 c, Φ z - Φ c = (z - c) ^ k * g z := by
  have han : AnalyticAt ℂ (fun z => Φ z - Φ c) c :=
    ((differentiableOn_Φ.sub (differentiableOn_const (Φ c))).analyticOnNhd isOpen_compl_mandelbrotSet) c hc
  obtain ⟨k, g, hg_an, hg_ne, hfeq⟩ :=
    (han.exists_eventuallyEq_pow_smul_nonzero_iff).2 (Φ_not_locally_const hc)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    have h0 := hfeq.self_of_nhds
    simp at h0
    exact hg_ne h0.symm
  exact ⟨k, g, hk1, hg_an, hg_ne, by simpa [smul_eq_mul] using hfeq⟩

noncomputable def mult (c : ℂ) : ℕ :=
  if hc : c ∈ mandelbrotSetᶜ then Classical.choose (Φ_local_factor hc) else 0

lemma mult_pos {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : 1 ≤ mult c := by
  rw [mult, dif_pos hc]
  exact (Classical.choose_spec (Φ_local_factor hc)).choose_spec.1

lemma mult_eq_one_iff {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) :
    mult c = 1 ↔ deriv Φ c ≠ 0 := by
  rw [mult, dif_pos hc]
  set k := Classical.choose (Φ_local_factor hc)
  obtain ⟨g, hk1, hg_an, hg_ne, hfeq⟩ := Classical.choose_spec (Φ_local_factor hc)
  have hd_sub : deriv (fun z => Φ z - Φ c) c = deriv Φ c := by
    have hdΦ := differentiableOn_Φ.differentiableAt (isOpen_compl_mandelbrotSet.mem_nhds hc)
    exact (hdΦ.hasDerivAt.sub_const (Φ c)).deriv
  have hd_eq : deriv (fun z => Φ z - Φ c) c = deriv (fun z => (z - c) ^ k * g z) c :=
    Filter.EventuallyEq.deriv_eq hfeq
  have hprod : HasDerivAt (fun z => (z - c) ^ k * g z)
      (((k : ℂ) * (c - c) ^ (k - 1)) * g c + (c - c) ^ k * deriv g c) c := by
    have h1 : HasDerivAt (fun z : ℂ => (z - c) ^ k) ((k : ℂ) * (c - c) ^ (k - 1)) c :=
      (((hasDerivAt_id c).sub_const c).pow k).congr_deriv (by simp)
    exact h1.mul hg_an.differentiableAt.hasDerivAt
  rw [hd_eq, hprod.deriv, sub_self, zero_pow (by omega : k ≠ 0), zero_mul, add_zero] at hd_sub
  constructor
  · intro hk
    rw [hk] at hd_sub
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul] at hd_sub
    rwa [← hd_sub]
  · intro hne
    by_contra hk_ne
    have hk2 : 2 ≤ k := by omega
    have h0 : k - 1 ≠ 0 := by omega
    rw [zero_pow h0, mul_zero, zero_mul] at hd_sub
    exact hne hd_sub.symm

lemma card_kth_roots {k : ℕ} (hk : 1 ≤ k) {a : ℂ} (ha : a ≠ 0) :
    {ζ : ℂ | ζ ^ k = a}.Finite ∧ ({ζ : ℂ | ζ ^ k = a}).ncard = k := by
  let f : Fin k → ℂ := fun j =>
    Complex.exp ((Complex.log a + 2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ)) / (k : ℂ))
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_root : ∀ j : Fin k, (f j) ^ k = a := by
    intro j
    dsimp [f]
    rw [← Complex.exp_nat_mul]
    have h1 : (k : ℂ) * ((Complex.log a + 2 * (Real.pi : ℂ) * Complex.I * (j.1 : ℂ)) / (k : ℂ)) =
        Complex.log a + (j.1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hkC]
    rw [h1, Complex.exp_add, Complex.exp_log ha, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have hdiff : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (k : ℂ))) = 1 := by
      have h1 : f j₁ / f j₂ = 1 := by rw [heq, div_self (Complex.exp_ne_zero _)]
      dsimp [f] at h1
      rw [← Complex.exp_sub] at h1
      convert h1 using 2
      field_simp [hkC]; ring
    rw [Complex.exp_eq_one_iff] at hdiff
    obtain ⟨m, hm⟩ := hdiff
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (k : ℂ) = (m : ℂ) := by
      have hm' : (2 * (Real.pi : ℂ) * Complex.I) * (((j₁.1 : ℂ) - (j₂.1 : ℂ)) / (k : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
        rw [hm]; ring
      exact mul_left_cancel₀ hpi hm'
    have h3 : (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℂ) = ((m * (k : ℤ) : ℤ) : ℂ) := by
      have := (div_eq_iff hkC).mp h2
      push_cast; linear_combination this
    have h4 : (j₁.1 : ℤ) - (j₂.1 : ℤ) = m * (k : ℤ) := Int.cast_injective (α := ℂ) h3
    have hlt1 : (j₁.1 : ℤ) < (k : ℤ) := by exact_mod_cast j₁.2
    have hlt2 : (j₂.1 : ℤ) < (k : ℤ) := by exact_mod_cast j₂.2
    have hm0 : m = 0 := by nlinarith
    rw [hm0, zero_mul] at h4
    exact Fin.ext (by omega)
  -- Polynomial X^k - C a has at most k roots in ℂ, and we have k distinct roots f '' univ
  let poly : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C a
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have hdeg := congrArg Polynomial.natDegree h0
    have hlead : poly.leadingCoeff = 1 := by
      dsimp [poly]
      have hX : (Polynomial.X ^ k : Polynomial ℂ).natDegree = k := Polynomial.natDegree_X_pow k
      have hC : (Polynomial.C a : Polynomial ℂ).natDegree = 0 := Polynomial.natDegree_C a
      rw [Polynomial.leadingCoeff_sub_of_degree_lt (by
        rw [Polynomial.degree_C ha, Polynomial.degree_X_pow]; exact_mod_cast hk)]
      exact (Polynomial.monic_X_pow k).leadingCoeff
    rw [h0, Polynomial.leadingCoeff_zero] at hlead
    norm_num at hlead
  have hsub_roots : {ζ : ℂ | ζ ^ k = a} ⊆ (poly.roots.toFinset : Set ℂ) := by
    intro ζ hζ
    change ζ ^ k = a at hζ
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
    simp [poly, hζ]
  have hfin : {ζ : ℂ | ζ ^ k = a}.Finite := (poly.roots.toFinset.finite_toSet).subset hsub_roots
  have hle : hfin.toFinset.card ≤ k := by
    have h1 : hfin.toFinset ⊆ poly.roots.toFinset := fun ζ hζ =>
      Finset.mem_coe.mp (hsub_roots (hfin.mem_toFinset.mp hζ))
    calc hfin.toFinset.card ≤ poly.roots.toFinset.card := Finset.card_le_card h1
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
      _ ≤ k := by
        dsimp [poly]
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (Polynomial.natDegree_X_pow_le k) (by simp))
  have hge : k ≤ hfin.toFinset.card := by
    have hsub2 : Finset.univ.image f ⊆ hfin.toFinset := by
      intro ζ hζ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hζ
      exact hfin.mem_toFinset.mpr (hf_root j)
    calc k = (Finset.univ : Finset (Fin k)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ hfin.toFinset.card := Finset.card_le_card hsub2
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  omega

lemma local_k_to_1 {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) {W : Set ℂ} (hWo : IsOpen W) (hcW : c ∈ W) :
    ∃ (U : Set ℂ) (η : ℝ), IsOpen U ∧ c ∈ U ∧ U ⊆ W ∧ U ⊆ mandelbrotSetᶜ ∧ 0 < η ∧
      (∀ z ∈ U, Φ z = Φ c → z = c) ∧
      ∀ w ∈ ball (Φ c) (η ^ mult c) \ {Φ c},
        ∃ S : Finset ℂ, (S : Set ℂ) = {z ∈ U | Φ z = w} ∧
          S.card = mult c ∧ ∀ z ∈ S, mult z = 1 := by
  have hspec := Classical.choose_spec (Φ_local_factor hc)
  set k := Classical.choose (Φ_local_factor hc)
  have hk_eq : mult c = k := by rw [mult, dif_pos hc]
  rw [hk_eq]
  obtain ⟨g, hk1, hg_an, hg_ne, hfeq⟩ := hspec
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h : ℂ → ℂ := fun z => Complex.exp (Complex.log (g c) / (k : ℂ)) * Complex.exp (Complex.log (g z / g c) / (k : ℂ))
  have hg_cont : ContinuousAt g c := hg_an.continuousAt
  have hgc_slit : ∀ᶠ z in 𝓝 c, g z / g c ∈ Complex.slitPlane := by
    have hlim : Tendsto (fun z => g z / g c) (𝓝 c) (𝓝 1) := by
      have := hg_cont.tendsto.div_const (g c)
      rwa [div_self hg_ne] at this
    exact hlim.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.mem_slitPlane_iff]))
  have hh_diff_ev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ h z := by
    have hg_diff_ev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ g z :=
      hg_an.eventually_analyticAt.mono fun z hz => hz.differentiableAt
    filter_upwards [hg_diff_ev, hgc_slit] with z hdg hslit
    exact (differentiableAt_const _).mul (((hdg.div_const (g c)).clog hslit).div_const (k : ℂ)).cexp
  have hh_c : h c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hh_pow_ev : ∀ᶠ z in 𝓝 c, (h z) ^ k = g z := by
    filter_upwards [hgc_slit] with z hslit
    have hgz_ne : g z / g c ≠ 0 := Complex.slitPlane_ne_zero hslit
    dsimp [h]
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have h1 : (k : ℂ) * (Complex.log (g c) / (k : ℂ)) = Complex.log (g c) := by field_simp [hkC]
    have h2 : (k : ℂ) * (Complex.log (g z / g c) / (k : ℂ)) = Complex.log (g z / g c) := by field_simp [hkC]
    rw [h1, h2, Complex.exp_log hg_ne, Complex.exp_log hgz_ne, mul_div_cancel₀ _ hg_ne]
  let u : ℂ → ℂ := fun z => (z - c) * h z
  have hlog_slit_an : AnalyticAt ℂ Complex.log (g c / g c) :=
    (DifferentiableOn.analyticOnNhd
      (fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
      Complex.isOpen_slitPlane) (g c / g c) (by rw [div_self hg_ne]; simp [Complex.mem_slitPlane_iff])
  have hh_an : AnalyticAt ℂ h c := by
    have h1 : AnalyticAt ℂ (fun z => g z / g c) c := hg_an.div analyticAt_const hg_ne
    have hlog_an : AnalyticAt ℂ (fun z => Complex.log (g z / g c)) c :=
      hlog_slit_an.comp (f := fun z => g z / g c) h1
    exact analyticAt_const.mul ((hlog_an.div analyticAt_const hkC).cexp)
  have hu_an : AnalyticAt ℂ u c := (analyticAt_id.sub analyticAt_const).mul hh_an
  have hu_sderiv : HasStrictDerivAt u (h c) c := by
    have h1 : HasStrictDerivAt (fun z : ℂ => z - c) 1 c := (hasStrictDerivAt_id c).sub_const c
    have h2 : HasStrictDerivAt h (deriv h c) c := hh_an.hasStrictDerivAt
    have h3 : HasStrictDerivAt (fun z : ℂ => (z - c) * h z) (1 * h c + (c - c) * deriv h c) c := h1.mul h2
    exact h3.congr_deriv (by ring)
  let e := (hu_sderiv.hasStrictFDerivAt_equiv hh_c).toOpenPartialHomeomorph u
  have he_src : c ∈ e.source := (hu_sderiv.hasStrictFDerivAt_equiv hh_c).mem_toOpenPartialHomeomorph_source
  have he_tgt : 0 ∈ e.target := by
    have := (hu_sderiv.hasStrictFDerivAt_equiv hh_c).image_mem_toOpenPartialHomeomorph_target
    simpa [u] using this
  have hdu_ev : ∀ᶠ z in 𝓝 c, deriv u z ≠ 0 := by
    have hcont_du : ContinuousAt (deriv u) c := hu_an.deriv.continuousAt
    have hdu_c : deriv u c = h c := hu_sderiv.hasDerivAt.deriv
    exact hcont_du.eventually (isOpen_ne.mem_nhds (hdu_c.symm ▸ hh_c))
  have hgood_ev : ∀ᶠ z in 𝓝 c, z ∈ e.source ∧ z ∈ W ∧ z ∈ mandelbrotSetᶜ ∧
      (Φ z - Φ c = (u z) ^ k) ∧ DifferentiableAt ℂ u z ∧ deriv u z ≠ 0 := by
    have hu_diff_ev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ u z :=
      hu_an.eventually_analyticAt.mono fun z hz => hz.differentiableAt
    filter_upwards [e.open_source.mem_nhds he_src, hWo.mem_nhds hcW, isOpen_compl_mandelbrotSet.mem_nhds hc,
      hfeq, hh_pow_ev, hu_diff_ev, hdu_ev] with z hsrc hW hM hfe hhp hdu hne
    refine ⟨hsrc, hW, hM, ?_, hdu, hne⟩
    rw [hfe, ← hhp, ← mul_pow]
  obtain ⟨V, hV_sub, hV_open, hcV⟩ := _root_.eventually_nhds_iff.mp hgood_ev
  have hpre_open : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have h0_pre : (0 : ℂ) ∈ e.target ∩ e.symm ⁻¹' V := by
    refine ⟨he_tgt, ?_⟩
    have : e.symm 0 = c := by
      have := e.left_inv he_src
      simpa [e, u] using this
    rw [mem_preimage, this]; exact hcV
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
  let U : Set ℂ := e.source ∩ u ⁻¹' (ball 0 η)
  have hU_open : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have hU_sub_V : U ⊆ V := by
    intro z ⟨hsrc, hball⟩
    have hsymm : e.symm (u z) ∈ V := (hη_ball hball).2
    have hinv : e.symm (u z) = z := e.left_inv hsrc
    rwa [hinv] at hsymm
  have hcU : c ∈ U := ⟨he_src, by simp [u, hη_pos]⟩
  refine ⟨U, η, hU_open, hcU, fun z hz => (hV_sub z (hU_sub_V hz)).2.1,
    fun z hz => (hV_sub z (hU_sub_V hz)).2.2.1, hη_pos, ?_, ?_⟩
  · intro z hz hΦeq
    have h1 := (hV_sub z (hU_sub_V hz)).2.2.2.1
    rw [hΦeq, sub_self] at h1
    have hu0 : u z = 0 := eq_zero_of_pow_eq_zero h1.symm
    have heq : e z = e c := by simp [e, u, hu0]
    exact e.injOn hz.1 he_src heq
  · intro w ⟨hw_ball, hw_ne⟩
    have hwa_ne : w - Φ c ≠ 0 := sub_ne_zero.mpr hw_ne
    obtain ⟨hfin, hcard⟩ := card_kth_roots hk1 hwa_ne
    have hroots_ball : ∀ ζ ∈ hfin.toFinset, ζ ∈ ball (0 : ℂ) η := by
      intro ζ hζ
      have hζk : ζ ^ k = w - Φ c := hfin.mem_toFinset.mp hζ
      rw [mem_ball_zero_iff]
      have hlt : ‖ζ‖ ^ k < η ^ k := by
        rw [← norm_pow, hζk]; simpa [mem_ball, dist_eq_norm] using hw_ball
      by_contra hge; push Not at hge
      have := pow_le_pow_left₀ hη_pos.le hge k
      linarith
    let S : Finset ℂ := hfin.toFinset.image e.symm
    have hS_eq : (S : Set ℂ) = {z ∈ U | Φ z = w} := by
      ext z
      simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, hfin.mem_toFinset, mem_ofPred_eq]
      constructor
      · rintro ⟨ζ, hζk, rfl⟩
        have hζb : ζ ∈ ball (0 : ℂ) η := hroots_ball ζ (hfin.mem_toFinset.mpr hζk)
        have hζt : ζ ∈ e.target := (hη_ball hζb).1
        have hsrc : e.symm ζ ∈ e.source := e.map_target hζt
        have hu_eq : u (e.symm ζ) = ζ := e.right_inv hζt
        have hzU : e.symm ζ ∈ U := ⟨hsrc, by rwa [mem_preimage, hu_eq]⟩
        refine ⟨hzU, ?_⟩
        have h1 := (hV_sub (e.symm ζ) (hU_sub_V hzU)).2.2.2.1
        rw [hu_eq, hζk] at h1
        linear_combination h1
      · rintro ⟨hzU, hΦw⟩
        refine ⟨u z, ?_, e.left_inv hzU.1⟩
        have h1 := (hV_sub z (hU_sub_V hzU)).2.2.2.1
        rw [hΦw] at h1
        exact h1.symm
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injOn (fun ζ₁ hζ₁ ζ₂ hζ₂ heq =>
        e.symm.injOn (hη_ball (hroots_ball ζ₁ hζ₁)).1 (hη_ball (hroots_ball ζ₂ hζ₂)).1 heq)]
      rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
    refine ⟨S, hS_eq, hS_card, fun z hzS => ?_⟩
    have ⟨hzU, hΦw⟩ : z ∈ U ∧ Φ z = w := by rwa [← Finset.mem_coe, hS_eq] at hzS
    have ⟨_, _, hM, hΦu, hdu, hdune⟩ := hV_sub z (hU_sub_V hzU)
    rw [mult_eq_one_iff hM]
    have hderiv_eq : ∀ᶠ ξ in 𝓝 z, Φ ξ = (u ξ) ^ k + Φ c := by
      filter_upwards [hU_open.mem_nhds hzU] with ξ hξ
      have h1 := (hV_sub ξ (hU_sub_V hξ)).2.2.2.1
      linear_combination h1
    have hd_rhs : HasDerivAt (fun ξ => (u ξ) ^ k + Φ c) ((k : ℂ) * (u z) ^ (k - 1) * deriv u z) z :=
      (hdu.hasDerivAt.pow k).add_const (Φ c)
    have hd_Φ : HasDerivAt Φ ((k : ℂ) * (u z) ^ (k - 1) * deriv u z) z :=
      hd_rhs.congr_of_eventuallyEq hderiv_eq
    rw [hd_Φ.deriv]
    have huz_ne : u z ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : k ≠ 0)] at hΦu
      exact hw_ne (hΦw.symm.trans (sub_eq_zero.mp hΦu))
    exact mul_ne_zero (mul_ne_zero hkC (pow_ne_zero _ huz_ne)) hdune

lemma finite_preimage_Φ {w : ℂ} (hw : 1 < ‖w‖) :
    (mandelbrotSetᶜ ∩ Φ ⁻¹' {w}).Finite := by
  have hcomp : IsCompact (mandelbrotSetᶜ ∩ Φ ⁻¹' {w}) :=
    isCompact_preimage_Φ isCompact_singleton (by simpa using hw)
  have hcov : ∀ c ∈ mandelbrotSetᶜ ∩ Φ ⁻¹' {w}, ∃ U : Set ℂ, IsOpen U ∧ c ∈ U ∧
      U ∩ (mandelbrotSetᶜ ∩ Φ ⁻¹' {w}) = {c} := by
    intro c ⟨hcM, hcw⟩
    obtain ⟨U, _, hUo, hcU, _, _, _, huniq, _⟩ := local_k_to_1 hcM isOpen_univ (mem_univ c)
    refine ⟨U, hUo, hcU, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨hzU, _, hzw⟩
      exact huniq z hzU (hzw.trans (mem_singleton_iff.mp hcw).symm)
    · rintro rfl; exact ⟨hcU, hcM, hcw⟩
  choose U hUo hcU hUint using hcov
  let K : Set ℂ := mandelbrotSetᶜ ∩ Φ ⁻¹' {w}
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun c : K => U c.1 c.2)
    (fun c => hUo c.1 c.2)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hcU z hz⟩)
  have hsub : K ⊆ (t.image Subtype.val : Set ℂ) := by
    intro z hz
    have hz' := ht hz
    simp only [mem_iUnion, exists_prop] at hz'
    obtain ⟨c, hct, hzU⟩ := hz'
    have hzc : z = c.1 := by
      have : z ∈ U c.1 c.2 ∩ K := ⟨hzU, hz⟩
      rwa [hUint c.1 c.2, mem_singleton_iff] at this
    rw [hzc]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hct)
  exact (t.image Subtype.val).finite_toSet.subset hsub

noncomputable def degΦ (w : ℂ) : ℕ :=
  if hw : 1 < ‖w‖ then ∑ c ∈ (finite_preimage_Φ hw).toFinset, mult c else 0

lemma degΦ_locally_const {w₀ : ℂ} (hw₀ : 1 < ‖w₀‖) :
    ∀ᶠ w in 𝓝 w₀, degΦ w = degΦ w₀ := by
  let S₀ : Finset ℂ := (finite_preimage_Φ hw₀).toFinset
  have hS₀_mem : ∀ c ∈ S₀, c ∈ mandelbrotSetᶜ ∧ Φ c = w₀ := fun c hc => by
    have := (finite_preimage_Φ hw₀).mem_toFinset.mp hc
    exact ⟨this.1, mem_singleton_iff.mp this.2⟩
  -- Half minimum pairwise distance for each c ∈ S₀
  let δ : ℂ → ℝ := fun c =>
    if hne : (S₀.erase c).Nonempty then (S₀.erase c).inf' hne (fun c' => dist c c' / 2) else 1
  have hδ_pos : ∀ c, 0 < δ c := by
    intro c; dsimp [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro c' hc'
      exact half_pos (dist_pos.mpr (Finset.ne_of_mem_erase hc').symm)
    · exact one_pos
  have hloc : ∀ c : S₀, ∃ (U : Set ℂ) (η : ℝ), IsOpen U ∧ c.1 ∈ U ∧
      U ⊆ ball c.1 (δ c.1) ∧ U ⊆ mandelbrotSetᶜ ∧ 0 < η ∧
      ∀ w ∈ ball w₀ (η ^ mult c.1) \ {w₀},
        ∃ S : Finset ℂ, (S : Set ℂ) = {z ∈ U | Φ z = w} ∧
          S.card = mult c.1 ∧ ∀ z ∈ S, mult z = 1 := by
    intro c
    obtain ⟨U, η, hUo, hcU, hUW, hUM, hη, _, hfib⟩ :=
      local_k_to_1 (hS₀_mem c.1 c.2).1 isOpen_ball (mem_ball_self (hδ_pos c.1))
    rw [(hS₀_mem c.1 c.2).2] at hfib
    exact ⟨U, η, hUo, hcU, hUW, hUM, hη, hfib⟩
  choose U η hUo hcU hUW hUM hη hfib using hloc
  have hdisj : ∀ c₁ c₂ : S₀, c₁ ≠ c₂ → Disjoint (U c₁) (U c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hb1 : dist z c₁.1 < δ c₁.1 := hUW c₁ hz1
    have hb2 : dist z c₂.1 < δ c₂.1 := hUW c₂ hz2
    have hne' : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
    have hmem2 : c₂.1 ∈ S₀.erase c₁.1 := Finset.mem_erase.mpr ⟨hne'.symm, c₂.2⟩
    have hmem1 : c₁.1 ∈ S₀.erase c₂.1 := Finset.mem_erase.mpr ⟨hne', c₁.2⟩
    have hle1 : δ c₁.1 ≤ dist c₁.1 c₂.1 / 2 := by
      dsimp [δ]; rw [dif_pos ⟨c₂.1, hmem2⟩]
      exact Finset.inf'_le (f := fun c' => dist c₁.1 c' / 2) hmem2
    have hle2 : δ c₂.1 ≤ dist c₂.1 c₁.1 / 2 := by
      dsimp [δ]; rw [dif_pos ⟨c₁.1, hmem1⟩]
      exact Finset.inf'_le (f := fun c' => dist c₂.1 c' / 2) hmem1
    have htri := dist_triangle c₁.1 z c₂.1
    rw [dist_comm c₁.1 z] at htri
    rw [dist_comm c₂.1 c₁.1] at hle2
    linarith
  set r₀ : ℝ := (‖w₀‖ - 1) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hcb_gt1 : closedBall w₀ r₀ ⊆ {w : ℂ | 1 < ‖w‖} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le w₀ w; rw [norm_sub_rev] at h1
    change 1 < ‖w‖; dsimp [r₀] at hw; linarith
  let Uall : Set ℂ := ⋃ c : S₀, U c
  have hUall_open : IsOpen Uall := isOpen_iUnion fun c => hUo c
  let Kout : Set ℂ := (mandelbrotSetᶜ ∩ Φ ⁻¹' closedBall w₀ r₀) \ Uall
  have hKout_comp : IsCompact Kout :=
    (isCompact_preimage_Φ (isCompact_closedBall w₀ r₀) hcb_gt1).diff hUall_open
  have hKout_ne_w0 : ∀ z ∈ Kout, Φ z ≠ w₀ := by
    intro z ⟨⟨hzM, _⟩, hznotU⟩ hzw0
    have hzS0 : z ∈ S₀ := (finite_preimage_Φ hw₀).mem_toFinset.mpr ⟨hzM, hzw0⟩
    exact hznotU (mem_iUnion.mpr ⟨⟨z, hzS0⟩, hcU ⟨z, hzS0⟩⟩)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ : ∃ r₁ > 0, ∀ z ∈ Kout, r₁ ≤ dist (Φ z) w₀ := by
    by_cases hne : Kout.Nonempty
    · have hcont_d : ContinuousOn (fun z => dist (Φ z) w₀) Kout :=
        continuous_dist.comp_continuousOn ((continuousOn_Φ.mono (fun z hz => hz.1.1)).prodMk continuousOn_const)
      obtain ⟨z_min, hz_min, hmin⟩ := hKout_comp.exists_isMinOn hne hcont_d
      exact ⟨dist (Φ z_min) w₀, dist_pos.mpr (hKout_ne_w0 z_min hz_min), fun z hz => hmin hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun z hz => by rw [hne] at hz; exact (notMem_empty z hz).elim⟩
  let r₂ : ℝ := if hne : S₀.attach.Nonempty then
    S₀.attach.inf' hne (fun c : S₀ => (η c) ^ mult c.1) else 1
  have hr₂_pos : 0 < r₂ := by
    dsimp [r₂]
    by_cases hne : S₀.attach.Nonempty
    · rw [dif_pos hne, Finset.lt_inf'_iff]; intro c _; exact pow_pos (hη c) _
    · rw [dif_neg hne]; exact one_pos
  set r : ℝ := min r₀ (min r₁ r₂)
  have hr_pos : 0 < r := lt_min hr₀ (lt_min hr₁_pos hr₂_pos)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with w hw
  by_cases hww0 : w = w₀
  · rw [hww0]
  · have hw_gt1 : 1 < ‖w‖ := hcb_gt1 (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hw))
    have hpre_sub : mandelbrotSetᶜ ∩ Φ ⁻¹' {w} ⊆ Uall := by
      intro z ⟨hzM, hzw⟩
      by_contra hznotU
      have hzK : z ∈ Kout := ⟨⟨hzM, by
        rw [mem_preimage, mem_singleton_iff.mp hzw]
        exact ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hw)⟩, hznotU⟩
      have hge := hr₁ z hzK
      rw [mem_singleton_iff.mp hzw] at hge
      have hlt : dist w w₀ < r₁ := lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hfib_c : ∀ c : S₀, ∃ Sc : Finset ℂ, (Sc : Set ℂ) = {z ∈ U c | Φ z = w} ∧
        Sc.card = mult c.1 ∧ ∀ z ∈ Sc, mult z = 1 := by
      intro c
      have hw_in : w ∈ ball w₀ ((η c) ^ mult c.1) \ {w₀} := by
        refine ⟨?_, hww0⟩
        have hr_le : r ≤ (η c) ^ mult c.1 := by
          refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
          dsimp [r₂]
          rw [dif_pos ⟨c, Finset.mem_attach S₀ c⟩]
          exact Finset.inf'_le (f := fun c : S₀ => (η c) ^ mult c.1) (Finset.mem_attach S₀ c)
        exact ball_subset_ball hr_le hw
      exact hfib c w hw_in
    choose Sc hSc_eq hSc_card hSc_mult using hfib_c
    have hSw_eq : (finite_preimage_Φ hw_gt1).toFinset = Finset.univ.biUnion Sc := by
      ext z
      rw [Finite.mem_toFinset, Finset.mem_biUnion]
      constructor
      · intro ⟨hzM, hzw⟩
        obtain ⟨c, hcU_z⟩ := mem_iUnion.mp (hpre_sub ⟨hzM, hzw⟩)
        refine ⟨c, Finset.mem_univ c, ?_⟩
        rw [← Finset.mem_coe, hSc_eq c]
        exact ⟨hcU_z, mem_singleton_iff.mp hzw⟩
      · rintro ⟨c, -, hzSc⟩
        have ⟨hzU, hzw⟩ : z ∈ U c ∧ Φ z = w := by rwa [← Finset.mem_coe, hSc_eq c] at hzSc
        exact ⟨hUM c hzU, mem_singleton_iff.mpr hzw⟩
    have hpw : ((Finset.univ : Finset S₀) : Set S₀).PairwiseDisjoint Sc := by
      intro c₁ _ c₂ _ hne
      change Disjoint (Sc c₁) (Sc c₂)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 : z ∈ U c₁ := (by rwa [← Finset.mem_coe, hSc_eq c₁] at hz1 : z ∈ U c₁ ∧ _).1
      have h2 : z ∈ U c₂ := (by rwa [← Finset.mem_coe, hSc_eq c₂] at hz2 : z ∈ U c₂ ∧ _).1
      exact Set.disjoint_left.mp (hdisj c₁ c₂ hne) h1 h2
    rw [degΦ, dif_pos hw_gt1, degΦ, dif_pos hw₀, hSw_eq, Finset.sum_biUnion hpw]
    have hsum_c : ∀ c : S₀, ∑ z ∈ Sc c, mult z = mult c.1 := fun c => by
      rw [Finset.sum_congr rfl (fun z hz => hSc_mult c z hz), Finset.sum_const, smul_eq_mul, mul_one, hSc_card c]
    rw [Finset.sum_congr rfl (fun c _ => hsum_c c)]
    exact Finset.sum_coe_sort S₀ mult

lemma degΦ_eq_one {w : ℂ} (hw : 1 < ‖w‖) : degΦ w = 1 := by
  -- Evaluate degΦ at w_* = Φ 70000
  set c_star : ℂ := 70000
  have hc_star_norm : ‖c_star‖ = 70000 := by simp [c_star]
  have hc_star_M : c_star ∈ mandelbrotSetᶜ :=
    (mem_compl_mandelbrotSet_iff c_star).2 ⟨1, by rw [P_one, hc_star_norm]; norm_num⟩
  set w_star : ℂ := Φ c_star
  have hw_star_norm : 60000 < ‖w_star‖ := by
    have h1 := norm_Φ_sub_id_le (by rw [hc_star_norm]; norm_num : 10000 < ‖c_star‖)
    have h2 := norm_sub_norm_le c_star w_star
    rw [norm_sub_rev] at h2
    linarith
  have hw_star_gt1 : 1 < ‖w_star‖ := by linarith
  have hpre_star : (finite_preimage_Φ hw_star_gt1).toFinset = {c_star} := by
    ext c
    rw [Finite.mem_toFinset, Finset.mem_singleton]
    constructor
    · intro ⟨hcM, hcw⟩
      have hcw' : Φ c = w_star := mem_singleton_iff.mp hcw
      have hc_large : 30000 < ‖c‖ := by
        have hle := norm_Φ_le_two_max hcM
        rw [hcw'] at hle
        by_contra hnot; push Not at hnot
        have : max 2 ‖c‖ ≤ 30000 := max_le (by norm_num) hnot
        linarith
      exact injOn_Φ_large hc_large (show 30000 < ‖c_star‖ by rw [hc_star_norm]; norm_num) hcw'
    · rintro rfl; exact ⟨hc_star_M, rfl⟩
  have hmult_star : mult c_star = 1 := by
    rw [mult_eq_one_iff hc_star_M]
    intro h0
    have hlt := norm_deriv_Φ_sub_one_lt (by rw [hc_star_norm]; norm_num : 20000 < ‖c_star‖)
    rw [h0, zero_sub, norm_neg, norm_one] at hlt
    linarith
  have hdeg_star : degΦ w_star = 1 := by
    rw [degΦ, dif_pos hw_star_gt1, hpre_star, Finset.sum_singleton, hmult_star]
  -- Connectedness of {u | 1 < ‖u‖} + local constancy of degΦ
  have hconn := (isConnected_norm_gt 1 zero_le_one).isPreconnected
  let U1 : Set ℂ := {u : ℂ | 1 < ‖u‖ ∧ degΦ u = 1}
  let U2 : Set ℂ := {u : ℂ | 1 < ‖u‖ ∧ degΦ u ≠ 1}
  have hU1_open : IsOpen U1 := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨hu1, hud⟩
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu1, degΦ_locally_const hu1] with v hv1 hvd
    exact ⟨hv1, hvd.trans hud⟩
  have hU2_open : IsOpen U2 := by
    rw [isOpen_iff_mem_nhds]
    intro u ⟨hu1, hud⟩
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hu1, degΦ_locally_const hu1] with v hv1 hvd
    exact ⟨hv1, fun h => hud (hvd.symm.trans h)⟩
  have hsub : {u : ℂ | 1 < ‖u‖} ⊆ U1 ∪ U2 := fun u hu => by
    by_cases h : degΦ u = 1
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, h⟩
  by_contra hnot
  have hne1 : ({u : ℂ | 1 < ‖u‖} ∩ U1).Nonempty := ⟨w_star, hw_star_gt1, hw_star_gt1, hdeg_star⟩
  have hne2 : ({u : ℂ | 1 < ‖u‖} ∩ U2).Nonempty := ⟨w, hw, hw, hnot⟩
  obtain ⟨x, -, hx1, hx2⟩ := hconn U1 U2 hU1_open hU2_open hsub hne1 hne2
  exact hx2.2 hx1.2

lemma Φ_bijOn : BijOn Φ mandelbrotSetᶜ {w : ℂ | 1 < ‖w‖} := by
  refine ⟨fun c hc => one_lt_norm_Φ hc, ?_, ?_⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have hw : 1 < ‖Φ c₁‖ := one_lt_norm_Φ hc₁
    have hdeg := degΦ_eq_one hw
    rw [degΦ, dif_pos hw] at hdeg
    set S := (finite_preimage_Φ hw).toFinset
    have h1 : c₁ ∈ S := (finite_preimage_Φ hw).mem_toFinset.mpr ⟨hc₁, rfl⟩
    have h2 : c₂ ∈ S := (finite_preimage_Φ hw).mem_toFinset.mpr ⟨hc₂, heq.symm⟩
    by_contra hne
    have hpair : {c₁, c₂} ⊆ S := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1
      · rw [Finset.mem_singleton.mp hx']; exact h2
    have hsum_ge : mult c₁ + mult c₂ ≤ ∑ c ∈ S, mult c := by
      have hle := Finset.sum_le_sum_of_subset (f := mult) hpair
      rwa [Finset.sum_pair hne] at hle
    have hm1 := mult_pos hc₁
    have hm2 := mult_pos hc₂
    omega
  · intro w hw
    change 1 < ‖w‖ at hw
    have hdeg := degΦ_eq_one hw
    rw [degΦ, dif_pos hw] at hdeg
    set S := (finite_preimage_Φ hw).toFinset
    have hne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hdeg
      norm_num at hdeg
    obtain ⟨c, hcS⟩ := hne
    have ⟨hcM, hcw⟩ := (finite_preimage_Φ hw).mem_toFinset.mp hcS
    exact ⟨c, hcM, mem_singleton_iff.mp hcw⟩

lemma deriv_Φ_ne_zero {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : deriv Φ c ≠ 0 := by
  rw [← mult_eq_one_iff hc]
  have hw : 1 < ‖Φ c‖ := one_lt_norm_Φ hc
  have hdeg := degΦ_eq_one hw
  rw [degΦ, dif_pos hw] at hdeg
  have hcS : c ∈ (finite_preimage_Φ hw).toFinset := (finite_preimage_Φ hw).mem_toFinset.mpr ⟨hc, rfl⟩
  have hle : mult c ≤ ∑ z ∈ (finite_preimage_Φ hw).toFinset, mult z :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hcS
  have hpos := mult_pos hc
  omega

noncomputable def F (w : ℂ) : ℂ :=
  if hw : 1 < ‖w‖ then Classical.choose (Φ_bijOn.2.2 hw) else 0

lemma F_mem {w : ℂ} (hw : 1 < ‖w‖) : F w ∈ mandelbrotSetᶜ := by
  rw [F, dif_pos hw]
  exact (Classical.choose_spec (Φ_bijOn.2.2 hw)).1

lemma Φ_F {w : ℂ} (hw : 1 < ‖w‖) : Φ (F w) = w := by
  rw [F, dif_pos hw]
  exact (Classical.choose_spec (Φ_bijOn.2.2 hw)).2

lemma F_Φ {c : ℂ} (hc : c ∈ mandelbrotSetᶜ) : F (Φ c) = c :=
  Φ_bijOn.2.1 (F_mem (one_lt_norm_Φ hc)) hc (Φ_F (one_lt_norm_Φ hc))

lemma F_bijOn : BijOn F {w : ℂ | 1 < ‖w‖} mandelbrotSetᶜ := by
  refine ⟨fun w hw => F_mem hw, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have := congrArg Φ heq
    rwa [Φ_F hw₁, Φ_F hw₂] at this
  · intro c hc
    exact ⟨Φ c, one_lt_norm_Φ hc, F_Φ hc⟩

lemma differentiableOn_F : DifferentiableOn ℂ F {w : ℂ | 1 < ‖w‖} := by
  intro w₀ hw₀
  change 1 < ‖w₀‖ at hw₀
  set c₀ := F w₀
  have hc₀ : c₀ ∈ mandelbrotSetᶜ := F_mem hw₀
  have hΦ_an : AnalyticAt ℂ Φ c₀ :=
    (differentiableOn_Φ.analyticOnNhd isOpen_compl_mandelbrotSet) c₀ hc₀
  have hd_ne : deriv Φ c₀ ≠ 0 := deriv_Φ_ne_zero hc₀
  have hsderiv : HasStrictDerivAt Φ (deriv Φ c₀) c₀ := hΦ_an.hasStrictDerivAt
  let e := (hsderiv.hasStrictFDerivAt_equiv hd_ne).toOpenPartialHomeomorph Φ
  have he_src : c₀ ∈ e.source := (hsderiv.hasStrictFDerivAt_equiv hd_ne).mem_toOpenPartialHomeomorph_source
  have he_tgt : w₀ ∈ e.target := by
    have := (hsderiv.hasStrictFDerivAt_equiv hd_ne).image_mem_toOpenPartialHomeomorph_target
    rwa [show Φ c₀ = w₀ from Φ_F hw₀] at this
  have hsymm_w0 : e.symm w₀ = c₀ := by
    have h1 := e.left_inv he_src
    change e.symm (Φ c₀) = c₀ at h1
    rwa [Φ_F hw₀] at h1
  have hsymm_diff : DifferentiableAt ℂ e.symm w₀ := by
    have h1 : HasDerivAt (e : ℂ → ℂ) (deriv Φ c₀) (e.symm w₀) := by
      rw [hsymm_w0]
      exact hsderiv.hasDerivAt
    exact (e.hasDerivAt_symm he_tgt hd_ne h1).differentiableAt
  have hopen1 : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hpre_M : ∀ᶠ w in 𝓝 w₀, e.symm w ∈ mandelbrotSetᶜ :=
    (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds he_tgt)).eventually
      (isOpen_compl_mandelbrotSet.mem_nhds (by rw [hsymm_w0]; exact hc₀))
  have heq : F =ᶠ[𝓝 w₀] e.symm := by
    filter_upwards [hopen1.mem_nhds hw₀, e.open_target.mem_nhds he_tgt, hpre_M] with w hw htgt hM
    have hΦ_eq : Φ (e.symm w) = w := e.right_inv htgt
    exact Φ_bijOn.2.1 (F_mem hw) hM ((Φ_F hw).trans hΦ_eq.symm)
  exact (hsymm_diff.congr_of_eventuallyEq heq).differentiableWithinAt

lemma tendsto_F_cobounded : Tendsto F (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  rw [tendsto_cobounded_iff_norm]
  rw [Filter.tendsto_atTop]
  intro R
  have hcb : ∀ᶠ w in Bornology.cobounded ℂ, max 2 (2 * max 2 R) < ‖w‖ :=
    (tendsto_cobounded_iff_norm.mp tendsto_id).eventually (eventually_gt_atTop _)
  filter_upwards [hcb] with w hw
  have hw1 : 1 < ‖w‖ := by linarith [le_max_left (2 : ℝ) (2 * max 2 R)]
  have hle := norm_Φ_le_two_max (F_mem hw1)
  rw [Φ_F hw1] at hle
  have hgt : 2 * max 2 R < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
  have hmax : max 2 R < max 2 ‖F w‖ := by linarith
  by_contra hlt; push Not at hlt
  have : max 2 ‖F w‖ ≤ max 2 R := max_le (le_max_left _ _) (hlt.le.trans (le_max_right _ _))
  linarith

lemma tendsto_F_div_id : Tendsto (fun w => F w / w) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hcomp : Tendsto (fun w => Φ (F w) / F w) (Bornology.cobounded ℂ) (𝓝 1) :=
    tendsto_Φ_div_id.comp tendsto_F_cobounded
  have hinv : Tendsto (fun w => (Φ (F w) / F w)⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    have := hcomp.inv₀ one_ne_zero
    rwa [inv_one] at this
  refine hinv.congr' ?_
  have hcb : ∀ᶠ w in Bornology.cobounded ℂ, 1 < ‖w‖ :=
    (tendsto_cobounded_iff_norm.mp tendsto_id).eventually (eventually_gt_atTop 1)
  filter_upwards [hcb] with w hw
  rw [Φ_F hw, inv_div]

end DouadyHubbard

theorem OMA.solution : OMA.R_Mandelbrot_MLC_R1_H1_R2.H1 :=
  ⟨DouadyHubbard.F, DouadyHubbard.differentiableOn_F,
    DouadyHubbard.F_bijOn, DouadyHubbard.tendsto_F_div_id⟩
