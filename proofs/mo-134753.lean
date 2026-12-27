import OMAStatements.S_mo_134753

open Set Bornology Filter Topology
open scoped BigOperators

namespace Mo134753Disproof

open OMA.S_mo_134753

/-! Basic geometry helpers for complex segments. -/

private lemma mem_segment_iff_t {p q z : ℂ} :
    z ∈ segment ℝ p q ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
        z.re = (1 - t) * p.re + t * q.re ∧
        z.im = (1 - t) * p.im + t * q.im := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have ha' : a = 1 - b := by linarith
    refine ⟨b, hb, by linarith, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ha']
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, ha']
  · rintro ⟨t, ht0, ht1, hre, him⟩
    refine ⟨1 - t, t, by linarith, ht0, by linarith, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hre.symm
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact him.symm

private lemma mem_segment_horiz {p q z : ℂ} (him : p.im = q.im) (hle : p.re ≤ q.re) :
    z ∈ segment ℝ p q ↔ p.re ≤ z.re ∧ z.re ≤ q.re ∧ z.im = p.im := by
  rw [mem_segment_iff_t]
  constructor
  · rintro ⟨t, ht0, ht1, hre, hzim⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hEq : p.re = q.re
    · refine ⟨0, le_refl 0, zero_le_one, by linarith, by linarith⟩
    · have hlt : p.re < q.re := lt_of_le_of_ne hle hEq
      refine ⟨(z.re - p.re) / (q.re - p.re), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith
      · field_simp [show q.re - p.re ≠ 0 by linarith]; ring
      · rw [← him]; ring_nf; exact h3

private lemma mem_segment_vert {p q z : ℂ} (hre : p.re = q.re) (hle : p.im ≤ q.im) :
    z ∈ segment ℝ p q ↔ z.re = p.re ∧ p.im ≤ z.im ∧ z.im ≤ q.im := by
  rw [mem_segment_iff_t]
  constructor
  · rintro ⟨t, ht0, ht1, hzre, him⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hEq : p.im = q.im
    · refine ⟨0, le_refl 0, zero_le_one, by linarith, by linarith⟩
    · have hlt : p.im < q.im := lt_of_le_of_ne hle hEq
      refine ⟨(z.im - p.im) / (q.im - p.im), ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith
      · rw [← hre]; ring_nf; exact h1
      · field_simp [show q.im - p.im ≠ 0 by linarith]; ring

private lemma mem_segment_horiz_mk {x₁ x₂ y : ℝ} {z : ℂ} (hle : x₁ ≤ x₂) :
    z ∈ segment ℝ (⟨x₁, y⟩ : ℂ) (⟨x₂, y⟩ : ℂ) ↔ x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ z.im = y :=
  mem_segment_horiz rfl hle

private lemma mem_segment_vert_mk {x y₁ y₂ : ℝ} {z : ℂ} (hle : y₁ ≤ y₂) :
    z ∈ segment ℝ (⟨x, y₁⟩ : ℂ) (⟨x, y₂⟩ : ℂ) ↔ z.re = x ∧ y₁ ≤ z.im ∧ z.im ≤ y₂ :=
  mem_segment_vert rfl hle

private lemma mem_segment_re_bounds {p q z : ℂ} (hz : z ∈ segment ℝ p q) :
    min p.re q.re ≤ z.re ∧ z.re ≤ max p.re q.re := by
  rcases mem_segment_iff_t.mp hz with ⟨t, ht0, ht1, hre, _⟩
  constructor
  · have h1 : min p.re q.re ≤ p.re := min_le_left _ _
    have h2 : min p.re q.re ≤ q.re := min_le_right _ _
    nlinarith
  · have h1 : p.re ≤ max p.re q.re := le_max_left _ _
    have h2 : q.re ≤ max p.re q.re := le_max_right _ _
    nlinarith

private lemma mem_segment_im_bounds {p q z : ℂ} (hz : z ∈ segment ℝ p q) :
    min p.im q.im ≤ z.im ∧ z.im ≤ max p.im q.im := by
  rcases mem_segment_iff_t.mp hz with ⟨t, ht0, ht1, _, him⟩
  constructor
  · have h1 : min p.im q.im ≤ p.im := min_le_left _ _
    have h2 : min p.im q.im ≤ q.im := min_le_right _ _
    nlinarith
  · have h1 : p.im ≤ max p.im q.im := le_max_left _ _
    have h2 : q.im ≤ max p.im q.im := le_max_right _ _
    nlinarith

/-! Parameters of the stepped orthogonal gallery for parameter `N ≥ 1`. -/

private noncomputable def B (N : ℕ) : ℝ := 10 * ((N : ℝ) + 1) ^ 2
private noncomputable def M (N k : ℕ) : ℝ := (B N) ^ k
private noncomputable def F (N k : ℕ) : ℝ := -2 + (k : ℝ) / (N : ℝ)
private noncomputable def w (N k : ℕ) : ℝ := 1 / (4 * (N : ℝ) * M N k)
private noncomputable def eps (N k : ℕ) : ℝ := w N k / (4 * (N : ℝ))
private noncomputable def D (N k : ℕ) : ℝ := F N k - eps N k
private noncomputable def a (k : ℕ) : ℝ := (k : ℝ) + 1
private noncomputable def c (N k : ℕ) : ℝ := a k + w N k
private noncomputable def d (k : ℕ) : ℝ := (k : ℝ) + 3 / 2
private noncomputable def X (N : ℕ) : ℝ := (N : ℝ) + 1
private noncomputable def Ctop (N k : ℕ) : ℝ := 16 * (N : ℝ) * M N k
private noncomputable def slope (N k : ℕ) : ℝ := 24 * (N : ℝ) * M N k

private lemma N_pos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)

private lemma N_ge_one {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) ≤ (N : ℝ) := by
  exact_mod_cast hN

private lemma B_ge {N : ℕ} (hN : 1 ≤ N) : 40 ≤ B N := by
  have h1 := N_ge_one hN
  unfold B
  nlinarith

private lemma B_pos {N : ℕ} (hN : 1 ≤ N) : 0 < B N := by
  linarith [B_ge hN]

private lemma M_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < M N k :=
  pow_pos (B_pos hN) k

private lemma M_ge_one {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 1 ≤ M N k := by
  unfold M
  exact one_le_pow₀ (by linarith [B_ge hN])

private lemma M_succ (N k : ℕ) : M N (k + 1) = B N * M N k := by
  unfold M
  rw [pow_succ']

private lemma M_mono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i ≤ j) : M N i ≤ M N j := by
  unfold M
  exact pow_le_pow_right₀ (by linarith [B_ge hN]) hij

private lemma M_step {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i < j) :
    B N * M N i ≤ M N j := by
  calc B N * M N i = M N (i + 1) := (M_succ N i).symm
    _ ≤ M N j := M_mono hN hij

private lemma w_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < w N k := by
  unfold w
  have := N_pos hN
  have := M_pos hN k
  positivity

private lemma w_le_quarter {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : w N k ≤ 1 / 4 := by
  unfold w
  have hN1 := N_ge_one hN
  have hM1 := M_ge_one hN k
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

private lemma eps_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < eps N k := by
  unfold eps
  have := w_pos hN k
  have := N_pos hN
  positivity

private lemma eps_le {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : eps N k ≤ 1 / (16 * (N : ℝ)) := by
  unfold eps
  have hN0 := N_pos hN
  have hw := w_le_quarter hN k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma eps_lt_invN {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : eps N k < 1 / (N : ℝ) := by
  have hN0 := N_pos hN
  have h1 := eps_le hN k
  have h2 : 1 / (16 * (N : ℝ)) < 1 / (N : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hN0]
    linarith
  linarith

private lemma F_ge_neg_two {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : -2 ≤ F N k := by
  unfold F
  have hN0 := N_pos hN
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg hk hN0.le
  linarith

private lemma F_le_neg_one {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) : F N k ≤ -1 := by
  unfold F
  have hN0 := N_pos hN
  have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  have : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN0).mpr hk'
  linarith

private lemma F_step {N : ℕ} (k : ℕ) : F N (k + 1) = F N k + 1 / (N : ℝ) := by
  unfold F
  push_cast
  ring

private lemma F_strictMono {N : ℕ} (hN : 1 ≤ N) : StrictMono (F N) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [F_step]
  have hN0 := N_pos hN
  have : 0 < 1 / (N : ℝ) := by positivity
  linarith

private lemma F_mono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i ≤ j) : F N i ≤ F N j :=
  (F_strictMono hN).monotone hij

private lemma D_lt_F {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : D N k < F N k := by
  unfold D
  linarith [eps_pos hN k]

private lemma D_gt_neg_three {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : -3 < D N k := by
  unfold D
  have h1 := F_ge_neg_two hN k
  have h2 := eps_lt_invN hN k
  have hN1 := N_ge_one hN
  have h3 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one (N_pos hN)]; exact hN1
  linarith

private lemma F_lt_D_succ {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : F N k < D N (k + 1) := by
  unfold D
  rw [F_step]
  linarith [eps_lt_invN hN (k + 1)]

private lemma D_lt_D {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i < j) : D N i < D N j := by
  have h1 : D N i < F N i := D_lt_F hN i
  have h2 : F N i ≤ F N (j - 1) := F_mono hN (Nat.le_sub_one_of_lt hij)
  have h3 : F N (j - 1) < D N (j - 1 + 1) := F_lt_D_succ hN (j - 1)
  have hj : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.one_le_of_lt hij)
  rw [hj] at h3
  linarith

private lemma Ctop_pos {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 0 < Ctop N k := by
  unfold Ctop
  have := N_pos hN
  have := M_pos hN k
  positivity

private lemma Ctop_strictMono {N : ℕ} (hN : 1 ≤ N) : StrictMono (Ctop N) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  unfold Ctop
  rw [M_succ]
  have h1 := N_pos hN
  have h2 := M_pos hN k
  have h3 := B_ge hN
  nlinarith [mul_pos h1 h2]

private lemma Ctop_mono {N : ℕ} (hN : 1 ≤ N) {i j : ℕ} (hij : i ≤ j) : Ctop N i ≤ Ctop N j :=
  (Ctop_strictMono hN).monotone hij

private lemma a_lt_c {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : a k < c N k := by
  unfold c
  linarith [w_pos hN k]

private lemma c_lt_d {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : c N k < d k := by
  unfold c a d
  linarith [w_le_quarter hN k]

private lemma d_lt_a_succ (k : ℕ) : d k < a (k + 1) := by
  unfold d a
  push_cast
  linarith

/-! Slab grid and region `R N`. -/

private noncomputable def xGrid (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | s + 1 =>
    let k := s / 3
    match s % 3 with
    | 0 => a k
    | 1 => c N k
    | _ => d k

private noncomputable def bSlab (N : ℕ) : ℕ → ℝ
  | 0 => F N 0
  | s + 1 =>
    let k := s / 3
    match s % 3 with
    | 0 => D N k
    | 1 => F N (k + 1)
    | _ => F N (k + 1)

private noncomputable def tSlab (N : ℕ) : ℕ → ℝ
  | 0 => Ctop N 0
  | s + 1 =>
    let k := s / 3
    match s % 3 with
    | 0 => Ctop N k
    | 1 => Ctop N k
    | _ => Ctop N (k + 1)

private lemma xGrid_zero (N : ℕ) : xGrid N 0 = 0 := rfl

private lemma xGrid_3k_add_1 (N k : ℕ) : xGrid N (3 * k + 1) = a k := by
  simp [xGrid, Nat.mul_div_right, Nat.mul_mod_right]

private lemma xGrid_3k_add_2 (N k : ℕ) : xGrid N (3 * k + 2) = c N k := by
  change xGrid N ((3 * k + 1) + 1) = c N k
  simp [xGrid]
  have h1 : (3 * k + 1) / 3 = k := by omega
  have h2 : (3 * k + 1) % 3 = 1 := by omega
  simp [h1, h2]

private lemma xGrid_3k_add_3 (N k : ℕ) : xGrid N (3 * k + 3) = d k := by
  change xGrid N ((3 * k + 2) + 1) = d k
  simp [xGrid]
  have h1 : (3 * k + 2) / 3 = k := by omega
  have h2 : (3 * k + 2) % 3 = 2 := by omega
  simp [h1, h2]

private lemma xGrid_end (N : ℕ) : xGrid N (3 * N + 1) = X N := by
  rw [xGrid_3k_add_1]; rfl

private lemma bSlab_3k (N k : ℕ) : bSlab N (3 * k) = F N k := by
  cases k with
  | zero => rfl
  | succ k =>
    change bSlab N ((3 * k + 2) + 1) = F N (k + 1)
    simp [bSlab]
    have h1 : (3 * k + 2) / 3 = k := by omega
    have h2 : (3 * k + 2) % 3 = 2 := by omega
    simp [h1, h2]

private lemma bSlab_3k_add_1 (N k : ℕ) : bSlab N (3 * k + 1) = D N k := by
  simp [bSlab, Nat.mul_div_right, Nat.mul_mod_right]

private lemma bSlab_3k_add_2 (N k : ℕ) : bSlab N (3 * k + 2) = F N (k + 1) := by
  change bSlab N ((3 * k + 1) + 1) = F N (k + 1)
  simp [bSlab]
  have h1 : (3 * k + 1) / 3 = k := by omega
  have h2 : (3 * k + 1) % 3 = 1 := by omega
  simp [h1, h2]

private lemma tSlab_3k (N k : ℕ) : tSlab N (3 * k) = Ctop N k := by
  cases k with
  | zero => rfl
  | succ k =>
    change tSlab N ((3 * k + 2) + 1) = Ctop N (k + 1)
    simp [tSlab]
    have h1 : (3 * k + 2) / 3 = k := by omega
    have h2 : (3 * k + 2) % 3 = 2 := by omega
    simp [h1, h2]

private lemma tSlab_3k_add_1 (N k : ℕ) : tSlab N (3 * k + 1) = Ctop N k := by
  simp [tSlab, Nat.mul_div_right, Nat.mul_mod_right]

private lemma tSlab_3k_add_2 (N k : ℕ) : tSlab N (3 * k + 2) = Ctop N k := by
  change tSlab N ((3 * k + 1) + 1) = Ctop N k
  simp [tSlab]
  have h1 : (3 * k + 1) / 3 = k := by omega
  have h2 : (3 * k + 1) % 3 = 1 := by omega
  simp [h1, h2]

private lemma xGrid_lt_succ {N : ℕ} (hN : 1 ≤ N) (s : ℕ) : xGrid N s < xGrid N (s + 1) := by
  cases s with
  | zero =>
    rw [xGrid_zero]
    have : xGrid N 1 = a 0 := xGrid_3k_add_1 N 0
    rw [this]; unfold a; norm_num
  | succ s =>
    have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    set k := s / 3 with hk
    rcases hmod with h | h | h
    · have hs : s = 3 * k := by omega
      rw [hs, xGrid_3k_add_1, xGrid_3k_add_2]
      exact a_lt_c hN k
    · have hs : s = 3 * k + 1 := by omega
      rw [hs, show 3 * k + 1 + 1 = 3 * k + 2 by omega,
        show 3 * k + 2 + 1 = 3 * k + 3 by omega, xGrid_3k_add_2, xGrid_3k_add_3]
      exact c_lt_d hN k
    · have hs : s = 3 * k + 2 := by omega
      rw [hs, show 3 * k + 2 + 1 = 3 * k + 3 by omega,
        show 3 * k + 3 + 1 = 3 * (k + 1) + 1 by omega, xGrid_3k_add_3, xGrid_3k_add_1]
      exact d_lt_a_succ k

private lemma xGrid_strictMono {N : ℕ} (hN : 1 ≤ N) : StrictMono (xGrid N) :=
  strictMono_nat_of_lt_succ (xGrid_lt_succ hN)

private lemma xGrid_nonneg {N : ℕ} (hN : 1 ≤ N) (s : ℕ) : 0 ≤ xGrid N s := by
  rw [← xGrid_zero N]
  exact (xGrid_strictMono hN).monotone (Nat.zero_le s)

private lemma tSlab_mono {N : ℕ} (hN : 1 ≤ N) : Monotone (tSlab N) := by
  refine monotone_nat_of_le_succ fun s => ?_
  have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  set k := s / 3
  rcases hmod with h | h | h
  · have hs : s = 3 * k := by omega
    rw [hs, tSlab_3k, tSlab_3k_add_1]
  · have hs : s = 3 * k + 1 := by omega
    rw [hs, tSlab_3k_add_1, show 3 * k + 1 + 1 = 3 * k + 2 by omega, tSlab_3k_add_2]
  · have hs : s = 3 * k + 2 := by omega
    rw [hs, tSlab_3k_add_2, show 3 * k + 2 + 1 = 3 * (k + 1) by omega, tSlab_3k]
    exact Ctop_mono hN (Nat.le_succ k)

private lemma tSlab_pos {N : ℕ} (hN : 1 ≤ N) (s : ℕ) : 0 < tSlab N s := by
  have h1 : Ctop N 0 ≤ tSlab N s := by
    rw [← tSlab_3k N 0]; exact tSlab_mono hN (Nat.zero_le s)
  linarith [Ctop_pos hN 0]

private lemma tSlab_le_top {N : ℕ} (hN : 1 ≤ N) {s : ℕ} (hs : s ≤ 3 * N) :
    tSlab N s ≤ Ctop N N := by
  rw [← tSlab_3k N N]
  exact tSlab_mono hN hs

private lemma bSlab_gt_neg_three {N : ℕ} (hN : 1 ≤ N) (s : ℕ) : -3 < bSlab N s := by
  have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  set k := s / 3
  rcases hmod with h | h | h
  · have hs : s = 3 * k := by omega
    rw [hs, bSlab_3k]; linarith [F_ge_neg_two hN k]
  · have hs : s = 3 * k + 1 := by omega
    rw [hs, bSlab_3k_add_1]; exact D_gt_neg_three hN k
  · have hs : s = 3 * k + 2 := by omega
    rw [hs, bSlab_3k_add_2]; linarith [F_ge_neg_two hN (k + 1)]

private lemma bSlab_le_F {N : ℕ} (hN : 1 ≤ N) {s k : ℕ} (hsk : s ≤ 3 * k) :
    bSlab N s ≤ F N k := by
  have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  set j := s / 3
  rcases hmod with h | h | h
  · have hs : s = 3 * j := by omega
    rw [hs, bSlab_3k]; exact F_mono hN (by omega)
  · have hs : s = 3 * j + 1 := by omega
    rw [hs, bSlab_3k_add_1]
    have hjk : j ≤ k := by omega
    exact le_trans (D_lt_F hN j).le (F_mono hN hjk)
  · have hs : s = 3 * j + 2 := by omega
    rw [hs, bSlab_3k_add_2]
    exact F_mono hN (by omega)

private lemma bSlab_le_neg_one {N : ℕ} (hN : 1 ≤ N) {s : ℕ} (hs : s ≤ 3 * N) :
    bSlab N s ≤ -1 :=
  le_trans (bSlab_le_F hN hs) (F_le_neg_one hN le_rfl)

private lemma exists_slab_between {N : ℕ} (s₁ s₂ : ℕ) (h12 : s₁ < s₂) {x : ℝ}
    (hx1 : xGrid N s₁ ≤ x) (hx2 : x ≤ xGrid N s₂) :
    ∃ s : ℕ, s₁ ≤ s ∧ s < s₂ ∧ xGrid N s ≤ x ∧ x ≤ xGrid N (s + 1) := by
  induction s₂ with
  | zero => omega
  | succ m ih =>
    by_cases hxm : xGrid N m ≤ x
    · exact ⟨m, by omega, Nat.lt_succ_self m, hxm, hx2⟩
    · have hlt : x ≤ xGrid N m := le_of_not_ge hxm
      have h1m : s₁ < m := by
        by_contra h
        have hEq : s₁ = m := by omega
        subst hEq; exact hxm hx1
      rcases ih h1m hlt with ⟨s, hs1, hs2, hx3, hx4⟩
      exact ⟨s, hs1, Nat.lt_trans hs2 (Nat.lt_succ_self m), hx3, hx4⟩

private def slabRect (N s : ℕ) : Set ℂ :=
  {z | xGrid N s ≤ z.re ∧ z.re ≤ xGrid N (s + 1) ∧ bSlab N s ≤ z.im ∧ z.im ≤ tSlab N s}

private def R (N : ℕ) : Set ℂ :=
  ⋃ s : Fin (3 * N + 1), slabRect N s.val

private lemma mem_R_iff {N : ℕ} {z : ℂ} :
    z ∈ R N ↔ ∃ s : ℕ, s ≤ 3 * N ∧ z ∈ slabRect N s := by
  unfold R
  simp only [mem_iUnion]
  constructor
  · rintro ⟨⟨s, hs⟩, hz⟩; exact ⟨s, by omega, hz⟩
  · rintro ⟨s, hs, hz⟩; exact ⟨⟨s, by omega⟩, hz⟩

private lemma R_bounds {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ R N) :
    0 ≤ z.re ∧ z.re ≤ X N ∧ -3 < z.im ∧ z.im ≤ Ctop N N := by
  rcases mem_R_iff.mp hz with ⟨s, hs, h1, h2, h3, h4⟩
  refine ⟨le_trans (xGrid_nonneg hN s) h1, ?_, lt_of_lt_of_le (bSlab_gt_neg_three hN s) h3,
    le_trans h4 (tSlab_le_top hN hs)⟩
  rw [← xGrid_end N]
  exact le_trans h2 ((xGrid_strictMono hN).monotone (by omega))

private lemma isClosed_slabRect (N s : ℕ) : IsClosed (slabRect N s) := by
  unfold slabRect
  have h1 : IsClosed {z : ℂ | xGrid N s ≤ z.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {z : ℂ | z.re ≤ xGrid N (s + 1)} :=
    isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {z : ℂ | bSlab N s ≤ z.im} :=
    isClosed_le continuous_const Complex.continuous_im
  have h4 : IsClosed {z : ℂ | z.im ≤ tSlab N s} :=
    isClosed_le Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isClosed_R (N : ℕ) : IsClosed (R N) :=
  isClosed_iUnion_of_finite fun s => isClosed_slabRect N s.val

private lemma isBounded_R {N : ℕ} (hN : 1 ≤ N) : IsBounded (R N) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨X N + Ctop N N + 4, fun z hz => ?_⟩
  rcases R_bounds hN hz with ⟨hx0, hx1, hy0, hy1⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hre : |z.re| ≤ X N := by rw [abs_of_nonneg hx0]; exact hx1
  have him : |z.im| ≤ Ctop N N + 4 := by
    have hC := Ctop_pos hN N
    rw [abs_le]; constructor <;> linarith
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ X N + Ctop N N + 4 := by linarith

private lemma slab_unique_open {N : ℕ} (hN : 1 ≤ N) {s s' : ℕ} {x : ℝ}
    (h1 : xGrid N s < x) (h2 : x < xGrid N (s + 1))
    (h3 : xGrid N s' ≤ x) (h4 : x ≤ xGrid N (s' + 1)) : s' = s := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : xGrid N (s' + 1) ≤ xGrid N s := (xGrid_strictMono hN).monotone hlt
    linarith
  · have hle : xGrid N (s + 1) ≤ xGrid N s' := (xGrid_strictMono hN).monotone hgt
    linarith

private lemma slab_at_seam {N : ℕ} (hN : 1 ≤ N) {s s' : ℕ}
    (h3 : xGrid N s' ≤ xGrid N s) (h4 : xGrid N s ≤ xGrid N (s' + 1)) :
    s' = s ∨ s' + 1 = s := by
  have hle1 : s' ≤ s := (xGrid_strictMono hN).le_iff_le.mp h3
  have hle2 : s ≤ s' + 1 := (xGrid_strictMono hN).le_iff_le.mp h4
  omega

/-! Polygon vertices `vert N : Fin (6 * N + 4) → ℂ`. -/

private noncomputable def vertRaw (N i : ℕ) : ℂ :=
  if i = 0 then ⟨0, F N 0⟩
  else if i < 4 * N + 1 then
    let k := (i - 1) / 4
    match (i - 1) % 4 with
    | 0 => ⟨a k, F N k⟩
    | 1 => ⟨a k, D N k⟩
    | 2 => ⟨c N k, D N k⟩
    | _ => ⟨c N k, F N (k + 1)⟩
  else if i = 4 * N + 1 then ⟨X N, F N N⟩
  else if i = 4 * N + 2 then ⟨X N, Ctop N N⟩
  else if i < 6 * N + 3 then
    let j := (i - (4 * N + 3)) / 2
    let k := N - 1 - j
    if (i - (4 * N + 3)) % 2 = 0 then ⟨d k, Ctop N (k + 1)⟩
    else ⟨d k, Ctop N k⟩
  else ⟨0, Ctop N 0⟩

private noncomputable def vert (N : ℕ) (i : Fin (6 * N + 4)) : ℂ := vertRaw N i.val

private lemma vertRaw_zero (N : ℕ) : vertRaw N 0 = ⟨0, F N 0⟩ := rfl

private lemma vertRaw_bot0 {N k : ℕ} (hk : k < N) : vertRaw N (4 * k + 1) = ⟨a k, F N k⟩ := by
  unfold vertRaw
  have h1 : 4 * k + 1 ≠ 0 := by omega
  have h2 : 4 * k + 1 < 4 * N + 1 := by omega
  have h3 : (4 * k + 1 - 1) / 4 = k := by omega
  have h4 : (4 * k + 1 - 1) % 4 = 0 := by omega
  simp [h1, h2, h3, h4]

private lemma vertRaw_bot1 {N k : ℕ} (hk : k < N) : vertRaw N (4 * k + 2) = ⟨a k, D N k⟩ := by
  unfold vertRaw
  have h2 : 4 * k + 2 < 4 * N + 1 := by omega
  have h3 : (4 * k + 1) / 4 = k := by omega
  have h4 : (4 * k + 1) % 4 = 1 := by omega
  simp [h2, h3, h4]

private lemma vertRaw_bot2 {N k : ℕ} (hk : k < N) : vertRaw N (4 * k + 3) = ⟨c N k, D N k⟩ := by
  unfold vertRaw
  have h2 : 4 * k + 3 < 4 * N + 1 := by omega
  have h3 : (4 * k + 2) / 4 = k := by omega
  have h4 : (4 * k + 2) % 4 = 2 := by omega
  simp [h2, h3, h4]

private lemma vertRaw_bot3 {N k : ℕ} (hk : k < N) :
    vertRaw N (4 * k + 4) = ⟨c N k, F N (k + 1)⟩ := by
  unfold vertRaw
  have h2 : 4 * k + 4 < 4 * N + 1 := by omega
  have h3 : (4 * k + 3) / 4 = k := by omega
  have h4 : (4 * k + 3) % 4 = 3 := by omega
  simp [h2, h3, h4]

private lemma vertRaw_botEnd (N : ℕ) : vertRaw N (4 * N + 1) = ⟨X N, F N N⟩ := by
  unfold vertRaw
  have h1 : 4 * N + 1 ≠ 0 := by omega
  have h2 : ¬ (4 * N + 1 < 4 * N + 1) := by omega
  simp [h1, h2]

private lemma vertRaw_topStart (N : ℕ) : vertRaw N (4 * N + 2) = ⟨X N, Ctop N N⟩ := by
  unfold vertRaw
  have h1 : 4 * N + 2 ≠ 0 := by omega
  have h2 : ¬ (4 * N + 2 < 4 * N + 1) := by omega
  have h3 : 4 * N + 2 ≠ 4 * N + 1 := by omega
  simp [h1, h2, h3]

private lemma vertRaw_top0 {N j : ℕ} (hj : j < N) :
    vertRaw N (4 * N + 3 + 2 * j) = ⟨d (N - 1 - j), Ctop N (N - 1 - j + 1)⟩ := by
  unfold vertRaw
  have h1 : 4 * N + 3 + 2 * j ≠ 0 := by omega
  have h2 : ¬ (4 * N + 3 + 2 * j < 4 * N + 1) := by omega
  have h3 : 4 * N + 3 + 2 * j ≠ 4 * N + 1 := by omega
  have h4 : 4 * N + 3 + 2 * j ≠ 4 * N + 2 := by omega
  have h5 : 4 * N + 3 + 2 * j < 6 * N + 3 := by omega
  have h6 : (4 * N + 3 + 2 * j - (4 * N + 3)) / 2 = j := by omega
  have h7 : (4 * N + 3 + 2 * j - (4 * N + 3)) % 2 = 0 := by omega
  simp [h1, h2, h3, h4, h5, h6, h7]

private lemma vertRaw_top1 {N j : ℕ} (hj : j < N) :
    vertRaw N (4 * N + 4 + 2 * j) = ⟨d (N - 1 - j), Ctop N (N - 1 - j)⟩ := by
  unfold vertRaw
  have h1 : 4 * N + 4 + 2 * j ≠ 0 := by omega
  have h2 : ¬ (4 * N + 4 + 2 * j < 4 * N + 1) := by omega
  have h3 : 4 * N + 4 + 2 * j ≠ 4 * N + 1 := by omega
  have h4 : 4 * N + 4 + 2 * j ≠ 4 * N + 2 := by omega
  have h5 : 4 * N + 4 + 2 * j < 6 * N + 3 := by omega
  have h6 : (4 * N + 4 + 2 * j - (4 * N + 3)) / 2 = j := by omega
  have h7 : (4 * N + 4 + 2 * j - (4 * N + 3)) % 2 = 1 := by omega
  simp [h1, h2, h3, h4, h5, h6, h7]

private lemma vertRaw_topEnd (N : ℕ) : vertRaw N (6 * N + 3) = ⟨0, Ctop N 0⟩ := by
  unfold vertRaw
  have h1 : 6 * N + 3 ≠ 0 := by omega
  have h2 : ¬ (6 * N + 3 < 4 * N + 1) := by omega
  have h3 : 6 * N + 3 ≠ 4 * N + 1 := by omega
  have h4 : 6 * N + 3 ≠ 4 * N + 2 := by omega
  have h5 : ¬ (6 * N + 3 < 6 * N + 3) := by omega
  simp [h1, h2, h3, h4, h5]

private lemma vertRaw_bot0_or_end {N k : ℕ} (hk : k ≤ N) :
    vertRaw N (4 * k + 1) = ⟨a k, F N k⟩ := by
  rcases lt_or_eq_of_le hk with h | rfl
  · exact vertRaw_bot0 h
  · rw [vertRaw_botEnd]; rfl

private lemma finRotate_val {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rcases n with _ | n
  · exact Fin.elim0 i
  · by_cases h : i.val + 1 < n + 1
    · rw [if_pos h]
      have hne : i ≠ Fin.last n := by
        intro heq; subst heq; simp at h
      exact coe_finRotate_of_ne_last hne
    · rw [if_neg h]
      have heq : i = Fin.last n := by ext; simp; omega
      subst heq
      simp

/-! Chain monotonicity and edge properties of `vert N`. -/

private lemma bot_im_neg {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ 4 * N + 1) :
    (vertRaw N i).im < 0 := by
  by_cases h0 : i = 0
  · subst h0; rw [vertRaw_zero]; linarith [F_le_neg_one hN (Nat.zero_le N)]
  · by_cases hEnd : i = 4 * N + 1
    · subst hEnd; rw [vertRaw_botEnd]; linarith [F_le_neg_one hN le_rfl]
    · set k := (i - 1) / 4
      have hk : k < N := by omega
      have hm : (i - 1) % 4 = 0 ∨ (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 2 ∨ (i - 1) % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have hi' : i = 4 * k + 1 := by omega
        rw [hi', vertRaw_bot0 hk]; linarith [F_le_neg_one hN hk.le]
      · have hi' : i = 4 * k + 2 := by omega
        rw [hi', vertRaw_bot1 hk]; linarith [D_lt_F hN k, F_le_neg_one hN hk.le]
      · have hi' : i = 4 * k + 3 := by omega
        rw [hi', vertRaw_bot2 hk]; linarith [D_lt_F hN k, F_le_neg_one hN hk.le]
      · have hi' : i = 4 * k + 4 := by omega
        rw [hi', vertRaw_bot3 hk]; linarith [F_le_neg_one hN (by omega : k + 1 ≤ N)]

private lemma top_im_pos {N i : ℕ} (hN : 1 ≤ N) (hi1 : 4 * N + 2 ≤ i) (hi2 : i ≤ 6 * N + 3) :
    0 < (vertRaw N i).im := by
  by_cases hS : i = 4 * N + 2
  · subst hS; rw [vertRaw_topStart]; exact Ctop_pos hN N
  · by_cases hE : i = 6 * N + 3
    · subst hE; rw [vertRaw_topEnd]; exact Ctop_pos hN 0
    · set j := (i - (4 * N + 3)) / 2
      have hj : j < N := by omega
      have hm : (i - (4 * N + 3)) % 2 = 0 ∨ (i - (4 * N + 3)) % 2 = 1 := by omega
      rcases hm with h | h
      · have hi' : i = 4 * N + 3 + 2 * j := by omega
        rw [hi', vertRaw_top0 hj]; exact Ctop_pos hN _
      · have hi' : i = 4 * N + 4 + 2 * j := by omega
        rw [hi', vertRaw_top1 hj]; exact Ctop_pos hN _

private lemma bot_step {N i : ℕ} (hN : 1 ≤ N) (hi : i < 4 * N + 1) :
    (i % 2 = 0 → (vertRaw N i).re < (vertRaw N (i + 1)).re ∧
        (vertRaw N i).im = (vertRaw N (i + 1)).im) ∧
    (i % 2 = 1 → (vertRaw N i).re = (vertRaw N (i + 1)).re ∧
        (vertRaw N i).im ≠ (vertRaw N (i + 1)).im) := by
  constructor
  · intro heven
    by_cases h0 : i = 0
    · subst h0
      rw [vertRaw_zero, vertRaw_bot0 (by omega : 0 < N)]
      simp [a]
    · set k := (i - 1) / 4
      have hk : k < N := by omega
      have hm : (i - 1) % 4 = 1 ∨ (i - 1) % 4 = 3 := by omega
      rcases hm with h | h
      · have hi' : i = 4 * k + 2 := by omega
        rw [hi', vertRaw_bot1 hk, show 4 * k + 2 + 1 = 4 * k + 3 by omega, vertRaw_bot2 hk]
        exact ⟨a_lt_c hN k, rfl⟩
      · have hi' : i = 4 * k + 4 := by omega
        rw [hi', vertRaw_bot3 hk, show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by omega,
          vertRaw_bot0_or_end (by omega : k + 1 ≤ N)]
        exact ⟨lt_trans (c_lt_d hN k) (d_lt_a_succ k), rfl⟩
  · intro hodd
    set k := (i - 1) / 4
    have hk : k < N := by omega
    have hm : (i - 1) % 4 = 0 ∨ (i - 1) % 4 = 2 := by omega
    rcases hm with h | h
    · have hi' : i = 4 * k + 1 := by omega
      rw [hi', vertRaw_bot0 hk, show 4 * k + 1 + 1 = 4 * k + 2 by omega, vertRaw_bot1 hk]
      exact ⟨rfl, ne_of_gt (D_lt_F hN k)⟩
    · have hi' : i = 4 * k + 3 := by omega
      rw [hi', vertRaw_bot2 hk, show 4 * k + 3 + 1 = 4 * k + 4 by omega, vertRaw_bot3 hk]
      exact ⟨rfl, ne_of_lt (lt_trans (D_lt_F hN k) (F_strictMono hN (Nat.lt_succ_self k)))⟩

private lemma top_step {N i : ℕ} (hN : 1 ≤ N) (hi1 : 4 * N + 2 ≤ i) (hi2 : i < 6 * N + 3) :
    (i % 2 = 0 → (vertRaw N (i + 1)).re < (vertRaw N i).re ∧
        (vertRaw N i).im = (vertRaw N (i + 1)).im) ∧
    (i % 2 = 1 → (vertRaw N i).re = (vertRaw N (i + 1)).re ∧
        (vertRaw N i).im ≠ (vertRaw N (i + 1)).im) := by
  constructor
  · intro heven
    by_cases hS : i = 4 * N + 2
    · subst hS
      rw [vertRaw_topStart, show 4 * N + 2 + 1 = 4 * N + 3 + 2 * 0 by omega,
        vertRaw_top0 (by omega : 0 < N)]
      have hN1 : N - 1 - 0 + 1 = N := by omega
      rw [hN1, Nat.sub_zero]
      refine ⟨?_, rfl⟩
      have h1 : d (N - 1) < a (N - 1 + 1) := d_lt_a_succ (N - 1)
      have h2 : N - 1 + 1 = N := by omega
      rw [h2] at h1
      exact h1
    · set j := (i - (4 * N + 3)) / 2
      have hj : j < N := by omega
      have hi' : i = 4 * N + 4 + 2 * j := by omega
      rw [hi', vertRaw_top1 hj]
      by_cases hjLast : j + 1 = N
      · have hEnd : 4 * N + 4 + 2 * j + 1 = 6 * N + 3 := by omega
        have hk0 : N - 1 - j = 0 := by omega
        rw [hEnd, vertRaw_topEnd, hk0]
        simp only [d]; constructor <;> norm_num
      · have hNext : 4 * N + 4 + 2 * j + 1 = 4 * N + 3 + 2 * (j + 1) := by omega
        have hj' : j + 1 < N := by omega
        rw [hNext, vertRaw_top0 hj']
        have hkEq : N - 1 - (j + 1) + 1 = N - 1 - j := by omega
        rw [hkEq]
        refine ⟨?_, rfl⟩
        unfold d
        have hlt : N - 1 - (j + 1) < N - 1 - j := by omega
        have hltR : ((N - 1 - (j + 1) : ℕ) : ℝ) < ((N - 1 - j : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith
  · intro hodd
    set j := (i - (4 * N + 3)) / 2
    have hj : j < N := by omega
    have hi' : i = 4 * N + 3 + 2 * j := by omega
    rw [hi', vertRaw_top0 hj, show 4 * N + 3 + 2 * j + 1 = 4 * N + 4 + 2 * j by omega,
      vertRaw_top1 hj]
    exact ⟨rfl, ne_of_gt (Ctop_strictMono hN (Nat.lt_succ_self _))⟩

private lemma bot_re_le {N i j : ℕ} (hN : 1 ≤ N) (hij : i ≤ j) (hj : j ≤ 4 * N + 1) :
    (vertRaw N i).re ≤ (vertRaw N j).re := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases hEq : i = m + 1
    · subst hEq; rfl
    · have h1 := ih (by omega) (by omega)
      have hst := bot_step hN (by omega : m < 4 * N + 1)
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · exact le_trans h1 (hst.1 hm).1.le
      · rw [← (hst.2 hm).1]; exact h1

private lemma bot_re_lt_of_add_two {N i j : ℕ} (hN : 1 ≤ N) (hij : i + 2 ≤ j)
    (hj : j ≤ 4 * N + 1) : (vertRaw N i).re < (vertRaw N j).re := by
  have hstep1 := bot_step hN (by omega : i < 4 * N + 1)
  have hstep2 := bot_step hN (by omega : i + 1 < 4 * N + 1)
  have htail := bot_re_le hN hij hj
  rcases Nat.mod_two_eq_zero_or_one i with hm | hm
  · have hlt := (hstep1.1 hm).1
    have hle := bot_re_le hN (by omega : i + 1 ≤ j) hj
    linarith
  · have heq := (hstep1.2 hm).1
    have hlt := (hstep2.1 (by omega)).1
    linarith

private lemma top_re_le {N i j : ℕ} (hN : 1 ≤ N) (hi : 4 * N + 2 ≤ i) (hij : i ≤ j)
    (hj : j ≤ 6 * N + 3) : (vertRaw N j).re ≤ (vertRaw N i).re := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hEq : i = m + 1
    · subst hEq; rfl
    · have h1 := ih (by omega) (by omega)
      have hst := top_step hN (by omega : 4 * N + 2 ≤ m) (by omega : m < 6 * N + 3)
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · exact le_trans (hst.1 hm).1.le h1
      · rw [← (hst.2 hm).1]; exact h1

private lemma top_re_lt_of_add_two {N i j : ℕ} (hN : 1 ≤ N) (hi : 4 * N + 2 ≤ i)
    (hij : i + 2 ≤ j) (hj : j ≤ 6 * N + 3) : (vertRaw N j).re < (vertRaw N i).re := by
  have hstep1 := top_step hN hi (by omega : i < 6 * N + 3)
  have hstep2 := top_step hN (by omega : 4 * N + 2 ≤ i + 1) (by omega : i + 1 < 6 * N + 3)
  have htail := top_re_le hN (by omega : 4 * N + 2 ≤ i + 2) hij hj
  rcases Nat.mod_two_eq_zero_or_one i with hm | hm
  · have hlt := (hstep1.1 hm).1
    have hle := top_re_le hN (by omega : 4 * N + 2 ≤ i + 1) (by omega : i + 1 ≤ j) hj
    linarith
  · have heq := (hstep1.2 hm).1
    have hlt := (hstep2.1 (by omega)).1
    linarith

private lemma isOrthogonal_vert {N : ℕ} (hN : 1 ≤ N) : IsOrthogonal (vert N) := by
  intro i
  change (vertRaw N (finRotate (6 * N + 4) i).val).re = (vertRaw N i.val).re ∨
    (vertRaw N (finRotate (6 * N + 4) i).val).im = (vertRaw N i.val).im
  rw [finRotate_val]
  by_cases hLast : i.val + 1 < 6 * N + 4
  · rw [if_pos hLast]
    by_cases h1 : i.val < 4 * N + 1
    · rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · right; exact ((bot_step hN h1).1 hm).2.symm
      · left; exact ((bot_step hN h1).2 hm).1.symm
    · by_cases h2 : i.val = 4 * N + 1
      · left; rw [h2, vertRaw_botEnd, vertRaw_topStart]
      · have h3 : 4 * N + 2 ≤ i.val := by omega
        have h4 : i.val < 6 * N + 3 := by omega
        rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
        · right; exact ((top_step hN h3 h4).1 hm).2.symm
        · left; exact ((top_step hN h3 h4).2 hm).1.symm
  · rw [if_neg hLast]
    have hE : i.val = 6 * N + 3 := by omega
    left; rw [hE, vertRaw_zero, vertRaw_topEnd]

private lemma vert_injective {N : ℕ} (hN : 1 ≤ N) : Function.Injective (vert N) := by
  intro i j hij
  by_contra hne
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm (Ne.symm hne) (Ne.symm hval) (by omega)
  have hiLt := i.isLt
  have hjLt := j.isLt
  change vertRaw N i.val = vertRaw N j.val at hij
  by_cases hjB : j.val ≤ 4 * N + 1
  · by_cases h1 : j.val = i.val + 1
    · rw [h1] at hij
      have hst := bot_step hN (by omega : i.val < 4 * N + 1)
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · exact ne_of_lt (hst.1 hm).1 (congrArg Complex.re hij)
      · exact (hst.2 hm).2 (congrArg Complex.im hij)
    · exact ne_of_lt (bot_re_lt_of_add_two hN (by omega) hjB) (congrArg Complex.re hij)
  · by_cases hiB : i.val ≤ 4 * N + 1
    · have hiNeg := bot_im_neg hN hiB
      have hjPos := top_im_pos hN (by omega : 4 * N + 2 ≤ j.val) (by omega : j.val ≤ 6 * N + 3)
      have him := congrArg Complex.im hij
      linarith
    · by_cases h1 : j.val = i.val + 1
      · rw [h1] at hij
        have hst := top_step hN (by omega : 4 * N + 2 ≤ i.val) (by omega : i.val < 6 * N + 3)
        rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
        · exact ne_of_gt (hst.1 hm).1 (congrArg Complex.re hij)
        · exact (hst.2 hm).2 (congrArg Complex.im hij)
      · exact ne_of_gt (top_re_lt_of_add_two hN (by omega) (by omega) (by omega))
          (congrArg Complex.re hij)

private lemma edge_eq_segment_next {N : ℕ} (i : Fin (6 * N + 4)) (h : i.val + 1 < 6 * N + 4) :
    edge (vert N) i = segment ℝ (vertRaw N i.val) (vertRaw N (i.val + 1)) := by
  unfold edge vert
  rw [finRotate_val, if_pos h]

private lemma edge_eq_segment_next_mk {N idx : ℕ} (h : idx + 1 < 6 * N + 4) :
    edge (vert N) ⟨idx, by omega⟩ = segment ℝ (vertRaw N idx) (vertRaw N (idx + 1)) :=
  edge_eq_segment_next ⟨idx, by omega⟩ h

private lemma edge_last {N : ℕ} (i : Fin (6 * N + 4)) (h : i.val = 6 * N + 3) :
    edge (vert N) i = segment ℝ (vertRaw N (6 * N + 3)) (vertRaw N 0) := by
  unfold edge vert
  rw [finRotate_val, if_neg (by omega), h]

private lemma bot_edge_im_neg {N : ℕ} (hN : 1 ≤ N) {i : Fin (6 * N + 4)}
    (hi : i.val < 4 * N + 1) {z : ℂ} (hz : z ∈ edge (vert N) i) : z.im < 0 := by
  rw [edge_eq_segment_next i (by omega)] at hz
  have hb := (mem_segment_im_bounds hz).2
  have h1 := bot_im_neg hN (by omega : i.val ≤ 4 * N + 1)
  have h2 := bot_im_neg hN (by omega : i.val + 1 ≤ 4 * N + 1)
  have : max (vertRaw N i.val).im (vertRaw N (i.val + 1)).im < 0 := max_lt h1 h2
  linarith

private lemma top_edge_im_pos {N : ℕ} (hN : 1 ≤ N) {i : Fin (6 * N + 4)}
    (hi1 : 4 * N + 2 ≤ i.val) (hi2 : i.val < 6 * N + 3) {z : ℂ} (hz : z ∈ edge (vert N) i) :
    0 < z.im := by
  rw [edge_eq_segment_next i (by omega)] at hz
  have hb := (mem_segment_im_bounds hz).1
  have h1 := top_im_pos hN hi1 (by omega : i.val ≤ 6 * N + 3)
  have h2 := top_im_pos hN (by omega : 4 * N + 2 ≤ i.val + 1) (by omega : i.val + 1 ≤ 6 * N + 3)
  have : 0 < min (vertRaw N i.val).im (vertRaw N (i.val + 1)).im := lt_min h1 h2
  linarith

private lemma bot_edges_disjoint {N : ℕ} (hN : 1 ≤ N) {i j : Fin (6 * N + 4)}
    (hlt : i.val < j.val) (hj : j.val < 4 * N + 1) {z : ℂ}
    (hzi : z ∈ edge (vert N) i) (hzj : z ∈ edge (vert N) j) :
    z ∈ ({vert N i, vert N (finRotate (6 * N + 4) i)} : Set ℂ) ∩
      {vert N j, vert N (finRotate (6 * N + 4) j)} := by
  have hi : i.val < 4 * N + 1 := by omega
  rw [edge_eq_segment_next i (by omega)] at hzi
  rw [edge_eq_segment_next j (by omega)] at hzj
  have hbi := mem_segment_re_bounds hzi
  have hbj := mem_segment_re_bounds hzj
  have hrei : (vertRaw N i.val).re ≤ (vertRaw N (i.val + 1)).re := bot_re_le hN (by omega) (by omega)
  have hrej : (vertRaw N j.val).re ≤ (vertRaw N (j.val + 1)).re := bot_re_le hN (by omega) (by omega)
  have hziMax : z.re ≤ (vertRaw N (i.val + 1)).re := by
    have h := hbi.2; rwa [max_eq_right hrei] at h
  have hzjMin : (vertRaw N j.val).re ≤ z.re := by
    have h := hbj.1; rwa [min_eq_left hrej] at h
  by_cases hAdj : j.val = i.val + 1
  · have hEq : z = vertRaw N (i.val + 1) := by
      have hst1 := bot_step hN hi
      have hst2 := bot_step hN hj
      rw [hAdj] at hst2 hzj hzjMin
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · have hiH := hst1.1 hm
        have hjV := hst2.2 (by omega)
        have hz1 := (mem_segment_horiz hiH.2 hiH.1.le).mp hzi
        have hreEq : z.re = (vertRaw N (i.val + 1)).re := by
          have hb := mem_segment_re_bounds hzj
          rw [← hjV.1, min_self, max_self] at hb; linarith
        exact Complex.ext hreEq (by rw [hz1.2.2, hiH.2])
      · have hiV := hst1.2 hm
        have hjH := hst2.1 (by omega)
        have hz2 := (mem_segment_horiz hjH.2 hjH.1.le).mp hzj
        have hreEq : z.re = (vertRaw N (i.val + 1)).re := by
          have hb := mem_segment_re_bounds hzi
          rw [hiV.1, min_self, max_self] at hb; linarith
        exact Complex.ext hreEq hz2.2.2
    refine ⟨?_, ?_⟩
    · right; unfold vert; rw [finRotate_val, if_pos (by omega)]; exact hEq
    · left; unfold vert; rw [hAdj]; exact hEq
  · by_cases hGap : j.val = i.val + 2
    · rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · have hst1 := (bot_step hN hi).1 hm
        have hst2 := (bot_step hN (by omega : i.val + 1 < 4 * N + 1)).2 (by omega)
        have hst3 := (bot_step hN hj).1 (by omega)
        have hz1 := (mem_segment_horiz hst1.2 hst1.1.le).mp hzi
        have hz2 := (mem_segment_horiz hst3.2 hst3.1.le).mp hzj
        rw [hGap] at hz2
        have : (vertRaw N (i.val + 1)).im = (vertRaw N (i.val + 2)).im := by
          rw [← hst1.2, ← hz1.2.2, hz2.2.2]
        exact absurd this hst2.2
      · have hltRe : (vertRaw N (i.val + 1)).re < (vertRaw N j.val).re := by
          rw [hGap]
          exact ((bot_step hN (by omega : i.val + 1 < 4 * N + 1)).1 (by omega)).1
        linarith
    · have hltRe := bot_re_lt_of_add_two hN (by omega : (i.val + 1) + 2 ≤ j.val) (by omega)
      linarith

private lemma top_edges_disjoint {N : ℕ} (hN : 1 ≤ N) {i j : Fin (6 * N + 4)}
    (hi1 : 4 * N + 2 ≤ i.val) (hlt : i.val < j.val) (hj2 : j.val < 6 * N + 3) {z : ℂ}
    (hzi : z ∈ edge (vert N) i) (hzj : z ∈ edge (vert N) j) :
    z ∈ ({vert N i, vert N (finRotate (6 * N + 4) i)} : Set ℂ) ∩
      {vert N j, vert N (finRotate (6 * N + 4) j)} := by
  have hi2 : i.val < 6 * N + 3 := by omega
  have hj1 : 4 * N + 2 ≤ j.val := by omega
  rw [edge_eq_segment_next i (by omega)] at hzi
  rw [edge_eq_segment_next j (by omega)] at hzj
  have hbi := mem_segment_re_bounds hzi
  have hbj := mem_segment_re_bounds hzj
  have hrei : (vertRaw N (i.val + 1)).re ≤ (vertRaw N i.val).re :=
    top_re_le hN hi1 (by omega) (by omega)
  have hrej : (vertRaw N (j.val + 1)).re ≤ (vertRaw N j.val).re :=
    top_re_le hN hj1 (by omega) (by omega)
  have hziMin : (vertRaw N (i.val + 1)).re ≤ z.re := by
    have h := hbi.1; rwa [min_eq_right hrei] at h
  have hzjMax : z.re ≤ (vertRaw N j.val).re := by
    have h := hbj.2; rwa [max_eq_left hrej] at h
  by_cases hAdj : j.val = i.val + 1
  · have hEq : z = vertRaw N (i.val + 1) := by
      have hst1 := top_step hN hi1 hi2
      have hst2 := top_step hN hj1 hj2
      rw [hAdj] at hst2 hzj hzjMax
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · have hiH := hst1.1 hm
        have hjV := hst2.2 (by omega)
        rw [segment_symm] at hzi
        have hz1 := (mem_segment_horiz hiH.2.symm hiH.1.le).mp hzi
        have hreEq : z.re = (vertRaw N (i.val + 1)).re := by
          have hb := mem_segment_re_bounds hzj
          rw [← hjV.1, min_self, max_self] at hb; linarith
        exact Complex.ext hreEq hz1.2.2
      · have hiV := hst1.2 hm
        have hjH := hst2.1 (by omega)
        rw [segment_symm] at hzj
        have hz2 := (mem_segment_horiz hjH.2.symm hjH.1.le).mp hzj
        have hreEq : z.re = (vertRaw N (i.val + 1)).re := by
          have hb := mem_segment_re_bounds hzi
          rw [hiV.1, min_self, max_self] at hb; linarith
        exact Complex.ext hreEq (by rw [hz2.2.2, ← hjH.2])
    refine ⟨?_, ?_⟩
    · right; unfold vert; rw [finRotate_val, if_pos (by omega)]; exact hEq
    · left; unfold vert; rw [hAdj]; exact hEq
  · by_cases hGap : j.val = i.val + 2
    · rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · have hst1 := (top_step hN hi1 hi2).1 hm
        have hst2 := (top_step hN (by omega) (by omega : i.val + 1 < 6 * N + 3)).2 (by omega)
        have hst3 := (top_step hN hj1 hj2).1 (by omega)
        rw [segment_symm] at hzi hzj
        have hz1 := (mem_segment_horiz hst1.2.symm hst1.1.le).mp hzi
        have hz2 := (mem_segment_horiz hst3.2.symm hst3.1.le).mp hzj
        have him3 : (vertRaw N (i.val + 2)).im = (vertRaw N (i.val + 2 + 1)).im := by
          rw [← hGap]; exact hst3.2
        rw [hGap] at hz2
        have : (vertRaw N (i.val + 1)).im = (vertRaw N (i.val + 2)).im := by
          rw [← hz1.2.2, hz2.2.2, ← him3]
        exact absurd this hst2.2
      · have hltRe : (vertRaw N j.val).re < (vertRaw N (i.val + 1)).re := by
          rw [hGap]
          exact ((top_step hN (by omega) (by omega : i.val + 1 < 6 * N + 3)).1 (by omega)).1
        linarith
    · have hltRe := top_re_lt_of_add_two hN (by omega) (by omega : (i.val + 1) + 2 ≤ j.val) (by omega)
      linarith

private lemma isSimplePolygon_vert {N : ℕ} (hN : 1 ≤ N) : IsSimplePolygon (vert N) := by
  refine ⟨by omega, vert_injective hN, ?_⟩
  intro i j hne z ⟨hzi, hzj⟩
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  wlog hlt : i.val < j.val generalizing i j
  · have h := this j i (Ne.symm hne) hzj hzi (Ne.symm hval) (by omega)
    exact ⟨h.2, h.1⟩
  -- Case split on the four regions: bottom (<4N+1), right wall (=4N+1), top (4N+2..6N+2), left wall (=6N+3)
  by_cases hjB : j.val < 4 * N + 1
  · exact bot_edges_disjoint hN hlt hjB hzi hzj
  · by_cases hjR : j.val = 4 * N + 1
    · -- j is the right wall at re = X N; i < 4N+1 is bottom
      rw [edge_eq_segment_next j (by omega), hjR, vertRaw_botEnd, vertRaw_topStart] at hzj
      have hzj' := (mem_segment_vert_mk (by linarith [F_le_neg_one hN le_rfl, Ctop_pos hN N])).mp hzj
      rw [edge_eq_segment_next i (by omega)] at hzi
      by_cases hiLast : i.val = 4 * N
      · have hst := (bot_step hN (by omega : 4 * N < 4 * N + 1)).1 (by omega)
        rw [hiLast] at hzi
        have hzi' := (mem_segment_horiz hst.2 hst.1.le).mp hzi
        have hzEq : z = vertRaw N (4 * N + 1) := by
          apply Complex.ext
          · rw [hzj'.1, vertRaw_botEnd]
          · rw [hzi'.2.2, hst.2]
        refine ⟨?_, ?_⟩
        · right; unfold vert; rw [finRotate_val, if_pos (by omega), hiLast]; exact hzEq
        · left; unfold vert; rw [hjR]; exact hzEq
      · -- i ≤ 4N - 1, so re ≤ c (N-1) < X N
        have hiMax : z.re ≤ (vertRaw N (4 * N)).re := by
          have hb := (mem_segment_re_bounds hzi).2
          have h1 := bot_re_le hN (by omega : i.val ≤ 4 * N) (by omega)
          have h2 := bot_re_le hN (by omega : i.val + 1 ≤ 4 * N) (by omega)
          have : max (vertRaw N i.val).re (vertRaw N (i.val + 1)).re ≤ (vertRaw N (4 * N)).re :=
            max_le h1 h2
          linarith
        have hltX : (vertRaw N (4 * N)).re < X N := by
          rw [← show (vertRaw N (4 * N + 1)).re = X N by rw [vertRaw_botEnd]]
          exact ((bot_step hN (by omega : 4 * N < 4 * N + 1)).1 (by omega)).1
        linarith [hzj'.1]
    · by_cases hjT : j.val < 6 * N + 3
      · -- j is a top edge (4N+2 ≤ j < 6N+3)
        by_cases hiB : i.val < 4 * N + 1
        · exfalso
          have h1 := bot_edge_im_neg hN hiB hzi
          have h2 := top_edge_im_pos hN (by omega) hjT hzj
          linarith
        · by_cases hiR : i.val = 4 * N + 1
          · -- i is right wall, j is top edge
            rw [edge_eq_segment_next i (by omega), hiR, vertRaw_botEnd, vertRaw_topStart] at hzi
            have hzi' := (mem_segment_vert_mk (by linarith [F_le_neg_one hN le_rfl, Ctop_pos hN N])).mp hzi
            rw [edge_eq_segment_next j (by omega)] at hzj
            by_cases hjFirst : j.val = 4 * N + 2
            · have hst := (top_step hN (by omega) (by omega : 4 * N + 2 < 6 * N + 3)).1 (by omega)
              rw [hjFirst, segment_symm] at hzj
              have hzj' := (mem_segment_horiz hst.2.symm hst.1.le).mp hzj
              have hzEq : z = vertRaw N (4 * N + 2) := by
                apply Complex.ext
                · rw [hzi'.1, vertRaw_topStart]
                · rw [hzj'.2.2, ← hst.2]
              refine ⟨?_, ?_⟩
              · right; unfold vert; rw [finRotate_val, if_pos (by omega), hiR]; exact hzEq
              · left; unfold vert; rw [hjFirst]; exact hzEq
            · have hjMax : z.re ≤ (vertRaw N (4 * N + 3)).re := by
                have hb := (mem_segment_re_bounds hzj).2
                have h1 := top_re_le hN (by omega) (by omega : 4 * N + 3 ≤ j.val) (by omega)
                have h2 := top_re_le hN (by omega) (by omega : 4 * N + 3 ≤ j.val + 1) (by omega)
                have : max (vertRaw N j.val).re (vertRaw N (j.val + 1)).re ≤
                    (vertRaw N (4 * N + 3)).re := max_le h1 h2
                linarith
              have hltX : (vertRaw N (4 * N + 3)).re < X N := by
                rw [show X N = (vertRaw N (4 * N + 2)).re by rw [vertRaw_topStart]]
                exact ((top_step hN (by omega) (by omega : 4 * N + 2 < 6 * N + 3)).1 (by omega)).1
              linarith [hzi'.1]
          · exact top_edges_disjoint hN (by omega) hlt hjT hzi hzj
      · -- j = 6N+3 is the left wall at re = 0
        have hjL : j.val = 6 * N + 3 := by omega
        rw [edge_last j hjL, vertRaw_topEnd, vertRaw_zero, segment_symm] at hzj
        have hzj' := (mem_segment_vert_mk (by linarith [F_le_neg_one hN (Nat.zero_le N), Ctop_pos hN 0])).mp hzj
        by_cases hi0 : i.val = 0
        · rw [edge_eq_segment_next i (by omega), hi0] at hzi
          have hst := (bot_step hN (by omega : 0 < 4 * N + 1)).1 rfl
          have hzi' := (mem_segment_horiz hst.2 hst.1.le).mp hzi
          have hzEq : z = vertRaw N 0 := by
            apply Complex.ext
            · rw [hzj'.1, vertRaw_zero]
            · exact hzi'.2.2
          refine ⟨?_, ?_⟩
          · left; unfold vert; rw [hi0]; exact hzEq
          · right; unfold vert; rw [finRotate_val, if_neg (by omega)]; exact hzEq
        · by_cases hiTopLast : i.val = 6 * N + 2
          · rw [edge_eq_segment_next i (by omega), hiTopLast, segment_symm] at hzi
            have hst := (top_step hN (by omega) (by omega : 6 * N + 2 < 6 * N + 3)).1 (by omega)
            have hzi' := (mem_segment_horiz hst.2.symm hst.1.le).mp hzi
            have hzEq : z = vertRaw N (6 * N + 3) := by
              apply Complex.ext
              · rw [hzj'.1, vertRaw_topEnd]
              · exact hzi'.2.2
            refine ⟨?_, ?_⟩
            · right; unfold vert; rw [finRotate_val, if_pos (by omega), hiTopLast]; exact hzEq
            · left; unfold vert; rw [hjL]; exact hzEq
          · exfalso
            -- Every other edge has re > 0
            rw [edge_eq_segment_next i (by omega)] at hzi
            have hb := (mem_segment_re_bounds hzi).1
            by_cases hiB : i.val < 4 * N + 1
            · have h1 := bot_re_le hN (by omega : 1 ≤ i.val) (by omega)
              have h2 := bot_re_le hN (by omega : 1 ≤ i.val + 1) (by omega)
              have hpos : (0 : ℝ) < (vertRaw N 1).re := by
                rw [vertRaw_bot0 (by omega : 0 < N)]; unfold a; norm_num
              have : (vertRaw N 1).re ≤ min (vertRaw N i.val).re (vertRaw N (i.val + 1)).re :=
                le_min h1 h2
              linarith [hzj'.1]
            · by_cases hiR : i.val = 4 * N + 1
              · rw [hiR, vertRaw_botEnd, vertRaw_topStart] at hb
                simp only [X, min_self] at hb
                have := N_pos hN
                linarith [hzj'.1]
              · have h1 := top_re_le hN (by omega) (by omega : i.val ≤ 6 * N + 2) (by omega)
                have h2 := top_re_le hN (by omega) (by omega : i.val + 1 ≤ 6 * N + 2) (by omega)
                have hpos : (0 : ℝ) < (vertRaw N (6 * N + 2)).re := by
                  rw [show 6 * N + 2 = 4 * N + 4 + 2 * (N - 1) by omega,
                    vertRaw_top1 (by omega : N - 1 < N)]
                  unfold d; positivity
                have : (vertRaw N (6 * N + 2)).re ≤
                    min (vertRaw N i.val).re (vertRaw N (i.val + 1)).re := le_min h1 h2
                linarith [hzj'.1]

/-! Proving `region (vert N) = R N` directly without Jordan curve theorem. -/

private lemma boundary_subset_R {N : ℕ} (hN : 1 ≤ N) : boundary (vert N) ⊆ R N := by
  intro z hz
  rcases mem_iUnion.mp hz with ⟨i, hzi⟩
  rw [mem_R_iff]
  by_cases hi0 : i.val = 0
  · rw [edge_eq_segment_next i (by omega), hi0, vertRaw_zero,
      vertRaw_bot0 (by omega : 0 < N)] at hzi
    have h := (mem_segment_horiz_mk (by unfold a; norm_num)).mp hzi
    refine ⟨0, Nat.zero_le _, ?_⟩
    exact ⟨by simpa [xGrid_zero] using h.1, by rw [show (0 : ℕ) + 1 = 3 * 0 + 1 by rfl, xGrid_3k_add_1]; exact h.2.1,
      by simp [bSlab, h.2.2], by simp [tSlab, h.2.2]; linarith [F_le_neg_one hN (Nat.zero_le N), Ctop_pos hN 0]⟩
  · by_cases hiB : i.val < 4 * N + 1
    · set k := (i.val - 1) / 4
      have hk : k < N := by omega
      have hm : (i.val - 1) % 4 = 0 ∨ (i.val - 1) % 4 = 1 ∨
          (i.val - 1) % 4 = 2 ∨ (i.val - 1) % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have hi' : i.val = 4 * k + 1 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot0 hk,
          show 4 * k + 1 + 1 = 4 * k + 2 by omega, vertRaw_bot1 hk, segment_symm] at hzi
        have h' := (mem_segment_vert_mk (D_lt_F hN k).le).mp hzi
        refine ⟨3 * k + 1, by omega, ?_⟩
        refine ⟨by rw [xGrid_3k_add_1, h'.1], by rw [xGrid_3k_add_2, h'.1]; exact (a_lt_c hN k).le,
          by rw [bSlab_3k_add_1]; exact h'.2.1, ?_⟩
        rw [tSlab_3k_add_1]
        linarith [h'.2.2, F_le_neg_one hN hk.le, Ctop_pos hN k]
      · have hi' : i.val = 4 * k + 2 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot1 hk,
          show 4 * k + 2 + 1 = 4 * k + 3 by omega, vertRaw_bot2 hk] at hzi
        have h' := (mem_segment_horiz_mk (a_lt_c hN k).le).mp hzi
        refine ⟨3 * k + 1, by omega, ?_⟩
        refine ⟨by rw [xGrid_3k_add_1]; exact h'.1, by rw [xGrid_3k_add_2]; exact h'.2.1,
          by rw [bSlab_3k_add_1, h'.2.2], ?_⟩
        rw [tSlab_3k_add_1, h'.2.2]
        linarith [D_lt_F hN k, F_le_neg_one hN hk.le, Ctop_pos hN k]
      · have hi' : i.val = 4 * k + 3 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot2 hk,
          show 4 * k + 3 + 1 = 4 * k + 4 by omega, vertRaw_bot3 hk] at hzi
        have h' := (mem_segment_vert_mk
          (lt_trans (D_lt_F hN k) (F_strictMono hN (Nat.lt_succ_self k))).le).mp hzi
        refine ⟨3 * k + 1, by omega, ?_⟩
        refine ⟨by rw [xGrid_3k_add_1, h'.1]; exact (a_lt_c hN k).le,
          by rw [xGrid_3k_add_2, h'.1],
          by rw [bSlab_3k_add_1]; exact h'.2.1, ?_⟩
        rw [tSlab_3k_add_1]
        linarith [h'.2.2, F_le_neg_one hN (by omega : k + 1 ≤ N), Ctop_pos hN k]
      · have hi' : i.val = 4 * k + 4 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot3 hk,
          show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by omega,
          vertRaw_bot0_or_end (by omega : k + 1 ≤ N)] at hzi
        have h' := (mem_segment_horiz_mk (lt_trans (c_lt_d hN k) (d_lt_a_succ k)).le).mp hzi
        by_cases hxd : z.re ≤ d k
        · refine ⟨3 * k + 2, by omega, ?_⟩
          refine ⟨by rw [xGrid_3k_add_2]; exact h'.1, by rw [xGrid_3k_add_3]; exact hxd,
            by rw [bSlab_3k_add_2, h'.2.2], ?_⟩
          rw [tSlab_3k_add_2, h'.2.2]
          linarith [F_le_neg_one hN (by omega : k + 1 ≤ N), Ctop_pos hN k]
        · refine ⟨3 * (k + 1), by omega, ?_⟩
          refine ⟨by rw [show 3 * (k + 1) = 3 * k + 3 by omega, xGrid_3k_add_3]; linarith,
            by rw [xGrid_3k_add_1]; exact h'.2.1,
            by rw [bSlab_3k, h'.2.2], ?_⟩
          rw [tSlab_3k, h'.2.2]
          linarith [F_le_neg_one hN (by omega : k + 1 ≤ N), Ctop_pos hN (k + 1)]
    · by_cases hiR : i.val = 4 * N + 1
      · rw [edge_eq_segment_next i (by omega), hiR, vertRaw_botEnd, vertRaw_topStart] at hzi
        have h' := (mem_segment_vert_mk (by linarith [F_le_neg_one hN le_rfl, Ctop_pos hN N])).mp hzi
        refine ⟨3 * N, le_rfl, ?_⟩
        refine ⟨?_, by rw [xGrid_end, h'.1], by rw [bSlab_3k]; exact h'.2.1,
          by rw [tSlab_3k]; exact h'.2.2⟩
        rw [h'.1, ← xGrid_end N]
        exact (xGrid_strictMono hN).monotone (Nat.le_succ _)
      · by_cases hiTS : i.val = 4 * N + 2
        · rw [edge_eq_segment_next i (by omega), hiTS, vertRaw_topStart,
            show 4 * N + 2 + 1 = 4 * N + 3 + 2 * 0 by omega,
            vertRaw_top0 (by omega : 0 < N), segment_symm] at hzi
          have hN1 : N - 1 - 0 + 1 = N := by omega
          have hN0 : N - 1 - 0 = N - 1 := by omega
          rw [hN1, hN0] at hzi
          have hle : d (N - 1) ≤ X N := by
            have h1 := d_lt_a_succ (N - 1)
            have h2 : N - 1 + 1 = N := by omega
            rw [h2] at h1; exact h1.le
          have h' := (mem_segment_horiz_mk hle).mp hzi
          refine ⟨3 * N, le_rfl, ?_⟩
          refine ⟨by rw [show 3 * N = 3 * (N - 1) + 3 by omega, xGrid_3k_add_3]; exact h'.1,
            by rw [xGrid_end]; exact h'.2.1, ?_, by rw [tSlab_3k, h'.2.2]⟩
          rw [bSlab_3k, h'.2.2]
          linarith [F_le_neg_one hN le_rfl, Ctop_pos hN N]
        · by_cases hiT : i.val < 6 * N + 3
          · set j := (i.val - (4 * N + 3)) / 2
            have hj : j < N := by omega
            set k := N - 1 - j
            have hk : k < N := by omega
            rcases Nat.mod_two_eq_zero_or_one (i.val - (4 * N + 3)) with hm | hm
            · have hi' : i.val = 4 * N + 3 + 2 * j := by omega
              rw [edge_eq_segment_next i (by omega), hi', vertRaw_top0 hj,
                show 4 * N + 3 + 2 * j + 1 = 4 * N + 4 + 2 * j by omega,
                vertRaw_top1 hj, segment_symm] at hzi
              have h' := (mem_segment_vert_mk (Ctop_mono hN (Nat.le_succ k))).mp hzi
              refine ⟨3 * (k + 1), by omega, ?_⟩
              refine ⟨by rw [show 3 * (k + 1) = 3 * k + 3 by omega, xGrid_3k_add_3, h'.1],
                by rw [xGrid_3k_add_1, h'.1]; exact (d_lt_a_succ k).le, ?_,
                by rw [tSlab_3k]; exact h'.2.2⟩
              rw [bSlab_3k]
              linarith [F_le_neg_one hN (by omega : k + 1 ≤ N), Ctop_pos hN k, h'.2.1]
            · have hi' : i.val = 4 * N + 4 + 2 * j := by omega
              rw [edge_eq_segment_next i (by omega), hi', vertRaw_top1 hj] at hzi
              by_cases hjLast : j + 1 = N
              · have hEnd : 4 * N + 4 + 2 * j + 1 = 6 * N + 3 := by omega
                have hk0 : N - 1 - j = 0 := by omega
                rw [hEnd, vertRaw_topEnd, hk0, segment_symm] at hzi
                have h' := (mem_segment_horiz_mk (by unfold d; norm_num)).mp hzi
                rcases exists_slab_between (N := N) (x := z.re) 0 3 (by omega)
                  (by rw [xGrid_zero]; exact h'.1)
                  (by rw [show (3 : ℕ) = 3 * 0 + 3 by omega, xGrid_3k_add_3]; exact h'.2.1) with
                  ⟨s, _, hs3, hx1, hx2⟩
                refine ⟨s, by omega, hx1, hx2, ?_, ?_⟩
                · linarith [bSlab_le_neg_one hN (by omega : s ≤ 3 * N), Ctop_pos hN 0, h'.2.2]
                · rw [h'.2.2]
                  have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                  rcases this with rfl | rfl | rfl
                  · rw [tSlab_3k N 0]
                  · rw [tSlab_3k_add_1 N 0]
                  · rw [tSlab_3k_add_2 N 0]
              · have hNext : 4 * N + 4 + 2 * j + 1 = 4 * N + 3 + 2 * (j + 1) := by omega
                have hj' : j + 1 < N := by omega
                rw [hNext, vertRaw_top0 hj', segment_symm] at hzi
                have hkPrev : N - 1 - (j + 1) + 1 = k := by omega
                rw [hkPrev] at hzi
                have hle : d (N - 1 - (j + 1)) ≤ d k := by
                  unfold d
                  have : ((N - 1 - (j + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N - 1 - (j + 1) ≤ k)
                  linarith
                have h' := (mem_segment_horiz_mk hle).mp hzi
                have hStart : 3 * k = 3 * (N - 1 - (j + 1)) + 3 := by omega
                rcases exists_slab_between (N := N) (x := z.re) (3 * k) (3 * k + 3) (by omega)
                  (by rw [hStart, xGrid_3k_add_3]; exact h'.1)
                  (by rw [xGrid_3k_add_3]; exact h'.2.1) with ⟨s, hs1, hs2, hx1, hx2⟩
                refine ⟨s, by omega, hx1, hx2, ?_, ?_⟩
                · linarith [bSlab_le_neg_one hN (by omega : s ≤ 3 * N), Ctop_pos hN k, h'.2.2]
                · rw [h'.2.2]
                  have : s = 3 * k ∨ s = 3 * k + 1 ∨ s = 3 * k + 2 := by omega
                  rcases this with rfl | rfl | rfl
                  · rw [tSlab_3k]
                  · rw [tSlab_3k_add_1]
                  · rw [tSlab_3k_add_2]
          · -- left wall i = 6N+3
            have hiL : i.val = 6 * N + 3 := by omega
            rw [edge_last i hiL, vertRaw_topEnd, vertRaw_zero, segment_symm] at hzi
            have h' := (mem_segment_vert_mk
              (by linarith [F_le_neg_one hN (Nat.zero_le N), Ctop_pos hN 0])).mp hzi
            refine ⟨0, Nat.zero_le _, ?_, ?_, by rw [bSlab_3k N 0]; exact h'.2.1,
              by rw [tSlab_3k N 0]; exact h'.2.2⟩
            · rw [xGrid_zero, h'.1]
            · rw [xGrid_3k_add_1 N 0, h'.1]; unfold a; norm_num

/-! Helper lemmas placing boundary points on explicit edges of `vert N`. -/

private lemma mem_boundary_of_edge {N : ℕ} (i : Fin (6 * N + 4)) {z : ℂ}
    (hz : z ∈ edge (vert N) i) : z ∈ boundary (vert N) :=
  mem_iUnion.mpr ⟨i, hz⟩

private lemma left_wall_mem_boundary {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hx : z.re = 0) (hy1 : F N 0 ≤ z.im) (hy2 : z.im ≤ Ctop N 0) :
    z ∈ boundary (vert N) := by
  refine mem_boundary_of_edge ⟨6 * N + 3, by omega⟩ ?_
  rw [edge_last _ rfl, vertRaw_topEnd, vertRaw_zero, segment_symm]
  exact (mem_segment_vert_mk (by linarith [F_le_neg_one hN (Nat.zero_le N), Ctop_pos hN 0])).mpr
    ⟨hx, hy1, hy2⟩

private lemma right_wall_mem_boundary {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hx : z.re = X N) (hy1 : F N N ≤ z.im) (hy2 : z.im ≤ Ctop N N) :
    z ∈ boundary (vert N) := by
  refine mem_boundary_of_edge ⟨4 * N + 1, by omega⟩ ?_
  rw [edge_eq_segment_next_mk (by omega), vertRaw_botEnd, vertRaw_topStart]
  exact (mem_segment_vert_mk (by linarith [F_le_neg_one hN le_rfl, Ctop_pos hN N])).mpr
    ⟨hx, hy1, hy2⟩

private lemma slab_bot_mem_boundary {N : ℕ} (hN : 1 ≤ N) {s : ℕ} (hs : s ≤ 3 * N) {z : ℂ}
    (hx1 : xGrid N s ≤ z.re) (hx2 : z.re ≤ xGrid N (s + 1)) (hy : z.im = bSlab N s) :
    z ∈ boundary (vert N) := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [xGrid_zero] at hx1
    rw [xGrid_3k_add_1 N 0] at hx2
    rw [bSlab_3k N 0] at hy
    refine mem_boundary_of_edge ⟨0, by omega⟩ ?_
    rw [edge_eq_segment_next_mk (by omega), vertRaw_zero, vertRaw_bot0 (by omega : 0 < N)]
    exact (mem_segment_horiz_mk (by unfold a; norm_num)).mpr ⟨hx1, hx2, hy⟩
  · have hmod : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    set k := s / 3
    rcases hmod with h | h | h
    · have hsEq : s = 3 * k := by omega
      have hk1 : 1 ≤ k := by omega
      have hkN : k - 1 < N := by omega
      rw [hsEq, show 3 * k = 3 * (k - 1) + 3 by omega, xGrid_3k_add_3] at hx1
      rw [hsEq, xGrid_3k_add_1] at hx2
      rw [hsEq, bSlab_3k] at hy
      refine mem_boundary_of_edge ⟨4 * (k - 1) + 4, by omega⟩ ?_
      rw [edge_eq_segment_next_mk (by omega), vertRaw_bot3 hkN,
        show 4 * (k - 1) + 4 + 1 = 4 * k + 1 by omega,
        vertRaw_bot0_or_end (by omega : k ≤ N)]
      rw [show k - 1 + 1 = k by omega]
      exact (mem_segment_horiz_mk (lt_trans (c_lt_d hN (k - 1)) (by
        have := d_lt_a_succ (k - 1); rwa [show k - 1 + 1 = k by omega] at this)).le).mpr
        ⟨le_trans (c_lt_d hN (k - 1)).le hx1, hx2, hy⟩
    · have hsEq : s = 3 * k + 1 := by omega
      have hk : k < N := by omega
      rw [hsEq, xGrid_3k_add_1] at hx1
      rw [hsEq, show 3 * k + 1 + 1 = 3 * k + 2 by omega, xGrid_3k_add_2] at hx2
      rw [hsEq, bSlab_3k_add_1] at hy
      refine mem_boundary_of_edge ⟨4 * k + 2, by omega⟩ ?_
      rw [edge_eq_segment_next_mk (by omega), vertRaw_bot1 hk,
        show 4 * k + 2 + 1 = 4 * k + 3 by omega, vertRaw_bot2 hk]
      exact (mem_segment_horiz_mk (a_lt_c hN k).le).mpr ⟨hx1, hx2, hy⟩
    · have hsEq : s = 3 * k + 2 := by omega
      have hk : k < N := by omega
      rw [hsEq, xGrid_3k_add_2] at hx1
      rw [hsEq, show 3 * k + 2 + 1 = 3 * k + 3 by omega, xGrid_3k_add_3] at hx2
      rw [hsEq, bSlab_3k_add_2] at hy
      refine mem_boundary_of_edge ⟨4 * k + 4, by omega⟩ ?_
      rw [edge_eq_segment_next_mk (by omega), vertRaw_bot3 hk,
        show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by omega,
        vertRaw_bot0_or_end (by omega : k + 1 ≤ N)]
      exact (mem_segment_horiz_mk (lt_trans (c_lt_d hN k) (d_lt_a_succ k)).le).mpr
        ⟨hx1, le_trans hx2 (d_lt_a_succ k).le, hy⟩

private lemma slab_top_mem_boundary {N : ℕ} (hN : 1 ≤ N) {s : ℕ} (hs : s ≤ 3 * N) {z : ℂ}
    (hx1 : xGrid N s ≤ z.re) (hx2 : z.re ≤ xGrid N (s + 1)) (hy : z.im = tSlab N s) :
    z ∈ boundary (vert N) := by
  by_cases hsEnd : s = 3 * N
  · subst hsEnd
    rw [show 3 * N = 3 * (N - 1) + 3 by omega, xGrid_3k_add_3] at hx1
    rw [xGrid_end] at hx2
    rw [tSlab_3k] at hy
    refine mem_boundary_of_edge ⟨4 * N + 2, by omega⟩ ?_
    rw [edge_eq_segment_next_mk (by omega), vertRaw_topStart,
      show 4 * N + 2 + 1 = 4 * N + 3 + 2 * 0 by omega,
      vertRaw_top0 (by omega : 0 < N), segment_symm]
    rw [show N - 1 - 0 + 1 = N by omega, show N - 1 - 0 = N - 1 by omega]
    have hle : d (N - 1) ≤ X N := by
      have h1 := d_lt_a_succ (N - 1); rw [show N - 1 + 1 = N by omega] at h1; exact h1.le
    exact (mem_segment_horiz_mk hle).mpr ⟨hx1, hx2, hy⟩
  · set k := s / 3
    have hk : k < N := by omega
    have hts : tSlab N s = Ctop N k := by
      have hm : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
      rcases hm with h | h | h
      · rw [show s = 3 * k by omega, tSlab_3k]
      · rw [show s = 3 * k + 1 by omega, tSlab_3k_add_1]
      · rw [show s = 3 * k + 2 by omega, tSlab_3k_add_2]
    rw [hts] at hy
    have hxLow : xGrid N (3 * k) ≤ z.re :=
      le_trans ((xGrid_strictMono hN).monotone (by omega : 3 * k ≤ s)) hx1
    have hxHigh : z.re ≤ d k := by
      have : xGrid N (s + 1) ≤ xGrid N (3 * k + 3) :=
        (xGrid_strictMono hN).monotone (by omega : s + 1 ≤ 3 * k + 3)
      rw [xGrid_3k_add_3] at this; linarith
    set j := N - 1 - k
    have hj : j < N := by omega
    have hkEq : N - 1 - j = k := by omega
    refine mem_boundary_of_edge ⟨4 * N + 4 + 2 * j, by omega⟩ ?_
    rw [edge_eq_segment_next_mk (by omega), vertRaw_top1 hj, hkEq]
    by_cases hk0 : k = 0
    · have hjEnd : 4 * N + 4 + 2 * j + 1 = 6 * N + 3 := by omega
      rw [hjEnd, vertRaw_topEnd, hk0, segment_symm]
      rw [hk0, show 3 * 0 = 0 by omega, xGrid_zero] at hxLow
      rw [hk0] at hxHigh hy
      exact (mem_segment_horiz_mk (by unfold d; norm_num)).mpr ⟨hxLow, hxHigh, hy⟩
    · have hjNext : 4 * N + 4 + 2 * j + 1 = 4 * N + 3 + 2 * (j + 1) := by omega
      have hj' : j + 1 < N := by omega
      rw [hjNext, vertRaw_top0 hj', segment_symm]
      have hkPrev : N - 1 - (j + 1) = k - 1 := by omega
      rw [hkPrev, show k - 1 + 1 = k by omega]
      rw [show 3 * k = 3 * (k - 1) + 3 by omega, xGrid_3k_add_3] at hxLow
      have hle : d (k - 1) ≤ d k := by
        unfold d
        have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        linarith
      exact (mem_segment_horiz_mk hle).mpr ⟨hxLow, hxHigh, hy⟩

private lemma seam_bot_mem_boundary {N : ℕ} (hN : 1 ≤ N) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 3 * N)
    {z : ℂ} (hx : z.re = xGrid N s)
    (hy1 : min (bSlab N (s - 1)) (bSlab N s) ≤ z.im)
    (hy2 : z.im ≤ max (bSlab N (s - 1)) (bSlab N s)) : z ∈ boundary (vert N) := by
  have hm : (s - 1) % 3 = 0 ∨ (s - 1) % 3 = 1 ∨ (s - 1) % 3 = 2 := by omega
  set k := (s - 1) / 3
  rcases hm with h | h | h
  · have hsEq : s = 3 * k + 1 := by omega
    have hk : k < N := by omega
    rw [hsEq, xGrid_3k_add_1] at hx
    rw [hsEq, show 3 * k + 1 - 1 = 3 * k by omega, bSlab_3k, bSlab_3k_add_1] at hy1 hy2
    rw [min_eq_right (D_lt_F hN k).le] at hy1
    rw [max_eq_left (D_lt_F hN k).le] at hy2
    refine mem_boundary_of_edge ⟨4 * k + 1, by omega⟩ ?_
    rw [edge_eq_segment_next_mk (by omega), vertRaw_bot0 hk,
      show 4 * k + 1 + 1 = 4 * k + 2 by omega, vertRaw_bot1 hk, segment_symm]
    exact (mem_segment_vert_mk (D_lt_F hN k).le).mpr ⟨hx, hy1, hy2⟩
  · have hsEq : s = 3 * k + 2 := by omega
    have hk : k < N := by omega
    rw [hsEq, xGrid_3k_add_2] at hx
    rw [hsEq, show 3 * k + 2 - 1 = 3 * k + 1 by omega, bSlab_3k_add_1, bSlab_3k_add_2] at hy1 hy2
    have hDF : D N k ≤ F N (k + 1) :=
      (lt_trans (D_lt_F hN k) (F_strictMono hN (Nat.lt_succ_self k))).le
    rw [min_eq_left hDF] at hy1
    rw [max_eq_right hDF] at hy2
    refine mem_boundary_of_edge ⟨4 * k + 3, by omega⟩ ?_
    rw [edge_eq_segment_next_mk (by omega), vertRaw_bot2 hk,
      show 4 * k + 3 + 1 = 4 * k + 4 by omega, vertRaw_bot3 hk]
    exact (mem_segment_vert_mk hDF).mpr ⟨hx, hy1, hy2⟩
  · have hsEq : s = 3 * k + 3 := by omega
    rw [hsEq, show 3 * k + 3 - 1 = 3 * k + 2 by omega, bSlab_3k_add_2,
      show 3 * k + 3 = 3 * (k + 1) by omega, bSlab_3k, min_self] at hy1
    rw [hsEq, show 3 * k + 3 - 1 = 3 * k + 2 by omega, bSlab_3k_add_2,
      show 3 * k + 3 = 3 * (k + 1) by omega, bSlab_3k, max_self] at hy2
    have hy : z.im = bSlab N s := by
      rw [hsEq, show 3 * k + 3 = 3 * (k + 1) by omega, bSlab_3k]; linarith
    exact slab_bot_mem_boundary hN hs2 (by linarith)
      (by rw [hx]; exact (xGrid_lt_succ hN s).le) hy

private lemma seam_top_mem_boundary {N : ℕ} (hN : 1 ≤ N) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 3 * N)
    {z : ℂ} (hx : z.re = xGrid N s)
    (hy1 : min (tSlab N (s - 1)) (tSlab N s) ≤ z.im)
    (hy2 : z.im ≤ max (tSlab N (s - 1)) (tSlab N s)) : z ∈ boundary (vert N) := by
  have hm : (s - 1) % 3 = 0 ∨ (s - 1) % 3 = 1 ∨ (s - 1) % 3 = 2 := by omega
  set k := (s - 1) / 3
  rcases hm with h | h | h
  · have hsEq : s = 3 * k + 1 := by omega
    rw [hsEq, show 3 * k + 1 - 1 = 3 * k by omega, tSlab_3k, tSlab_3k_add_1, min_self] at hy1
    rw [hsEq, show 3 * k + 1 - 1 = 3 * k by omega, tSlab_3k, tSlab_3k_add_1, max_self] at hy2
    have hy : z.im = tSlab N s := by rw [hsEq, tSlab_3k_add_1]; linarith
    exact slab_top_mem_boundary hN hs2 (by linarith) (by rw [hx]; exact (xGrid_lt_succ hN s).le) hy
  · have hsEq : s = 3 * k + 2 := by omega
    rw [hsEq, show 3 * k + 2 - 1 = 3 * k + 1 by omega, tSlab_3k_add_1, tSlab_3k_add_2, min_self] at hy1
    rw [hsEq, show 3 * k + 2 - 1 = 3 * k + 1 by omega, tSlab_3k_add_1, tSlab_3k_add_2, max_self] at hy2
    have hy : z.im = tSlab N s := by rw [hsEq, tSlab_3k_add_2]; linarith
    exact slab_top_mem_boundary hN hs2 (by linarith) (by rw [hx]; exact (xGrid_lt_succ hN s).le) hy
  · have hsEq : s = 3 * k + 3 := by omega
    have hk : k < N := by omega
    rw [hsEq, xGrid_3k_add_3] at hx
    rw [hsEq, show 3 * k + 3 - 1 = 3 * k + 2 by omega, tSlab_3k_add_2,
      show 3 * k + 3 = 3 * (k + 1) by omega, tSlab_3k] at hy1 hy2
    have hC : Ctop N k ≤ Ctop N (k + 1) := Ctop_mono hN (Nat.le_succ k)
    rw [min_eq_left hC] at hy1
    rw [max_eq_right hC] at hy2
    set j := N - 1 - k
    have hj : j < N := by omega
    have hkEq : N - 1 - j = k := by omega
    refine mem_boundary_of_edge ⟨4 * N + 3 + 2 * j, by omega⟩ ?_
    rw [edge_eq_segment_next_mk (by omega), vertRaw_top0 hj,
      show 4 * N + 3 + 2 * j + 1 = 4 * N + 4 + 2 * j by omega,
      vertRaw_top1 hj, hkEq, segment_symm]
    exact (mem_segment_vert_mk hC).mpr ⟨hx, hy1, hy2⟩

private lemma not_mem_boundary_of_open_slab {N : ℕ} (hN : 1 ≤ N) {s : ℕ} (hs : s ≤ 3 * N)
    {z : ℂ} (hx1 : xGrid N s < z.re) (hx2 : z.re < xGrid N (s + 1))
    (hy1 : bSlab N s < z.im) (hy2 : z.im < tSlab N s) : z ∉ boundary (vert N) := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, hzi⟩
  -- Every vertical edge has re = xGrid r for some r, impossible since xGrid s < z.re < xGrid (s+1)
  have hno_vert : ∀ r : ℕ, z.re ≠ xGrid N r := by
    intro r hr
    by_cases hrs : r ≤ s
    · have := (xGrid_strictMono hN).monotone hrs; linarith
    · have := (xGrid_strictMono hN).monotone (by omega : s + 1 ≤ r); linarith
  by_cases hi0 : i.val = 0
  · rw [edge_eq_segment_next i (by omega), hi0, vertRaw_zero,
      vertRaw_bot0 (by omega : 0 < N)] at hzi
    have h := (mem_segment_horiz_mk (by unfold a; norm_num)).mp hzi
    have hs0 : s = 0 := (slab_unique_open hN hx1 hx2
      (by rw [xGrid_zero]; exact h.1) (by rw [show (0 : ℕ) + 1 = 3 * 0 + 1 by rfl, xGrid_3k_add_1]; exact h.2.1)).symm
    subst hs0; rw [bSlab_3k N 0] at hy1; linarith [h.2.2]
  · by_cases hiB : i.val < 4 * N + 1
    · set k := (i.val - 1) / 4
      have hk : k < N := by omega
      have hm : (i.val - 1) % 4 = 0 ∨ (i.val - 1) % 4 = 1 ∨
          (i.val - 1) % 4 = 2 ∨ (i.val - 1) % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have hi' : i.val = 4 * k + 1 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot0 hk,
          show 4 * k + 1 + 1 = 4 * k + 2 by omega, vertRaw_bot1 hk, segment_symm] at hzi
        have h' := (mem_segment_vert_mk (D_lt_F hN k).le).mp hzi
        exact hno_vert (3 * k + 1) (by rw [xGrid_3k_add_1]; exact h'.1)
      · have hi' : i.val = 4 * k + 2 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot1 hk,
          show 4 * k + 2 + 1 = 4 * k + 3 by omega, vertRaw_bot2 hk] at hzi
        have h' := (mem_segment_horiz_mk (a_lt_c hN k).le).mp hzi
        have hsEq : s = 3 * k + 1 := (slab_unique_open hN hx1 hx2
          (by rw [xGrid_3k_add_1]; exact h'.1)
          (by rw [show 3 * k + 1 + 1 = 3 * k + 2 by omega, xGrid_3k_add_2]; exact h'.2.1)).symm
        subst hsEq; rw [bSlab_3k_add_1] at hy1; linarith [h'.2.2]
      · have hi' : i.val = 4 * k + 3 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot2 hk,
          show 4 * k + 3 + 1 = 4 * k + 4 by omega, vertRaw_bot3 hk] at hzi
        have h' := (mem_segment_vert_mk
          (lt_trans (D_lt_F hN k) (F_strictMono hN (Nat.lt_succ_self k))).le).mp hzi
        exact hno_vert (3 * k + 2) (by rw [xGrid_3k_add_2]; exact h'.1)
      · have hi' : i.val = 4 * k + 4 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot3 hk,
          show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by omega,
          vertRaw_bot0_or_end (by omega : k + 1 ≤ N)] at hzi
        have h' := (mem_segment_horiz_mk (lt_trans (c_lt_d hN k) (d_lt_a_succ k)).le).mp hzi
        by_cases hxd : z.re ≤ d k
        · have hsEq : s = 3 * k + 2 := (slab_unique_open hN hx1 hx2
            (by rw [xGrid_3k_add_2]; exact h'.1)
            (by rw [show 3 * k + 2 + 1 = 3 * k + 3 by omega, xGrid_3k_add_3]; exact hxd)).symm
          subst hsEq; rw [bSlab_3k_add_2] at hy1; linarith [h'.2.2]
        · have hsEq : s = 3 * (k + 1) := (slab_unique_open hN hx1 hx2
            (by rw [show 3 * (k + 1) = 3 * k + 3 by omega, xGrid_3k_add_3]; linarith)
            (by rw [xGrid_3k_add_1]; exact h'.2.1)).symm
          subst hsEq; rw [bSlab_3k] at hy1; linarith [h'.2.2]
    · by_cases hiR : i.val = 4 * N + 1
      · rw [edge_eq_segment_next i (by omega), hiR, vertRaw_botEnd, vertRaw_topStart] at hzi
        have h' := (mem_segment_vert_mk (by linarith [F_le_neg_one hN le_rfl, Ctop_pos hN N])).mp hzi
        exact hno_vert (3 * N + 1) (by rw [xGrid_end]; exact h'.1)
      · by_cases hiTS : i.val = 4 * N + 2
        · rw [edge_eq_segment_next i (by omega), hiTS, vertRaw_topStart,
            show 4 * N + 2 + 1 = 4 * N + 3 + 2 * 0 by omega,
            vertRaw_top0 (by omega : 0 < N), segment_symm] at hzi
          rw [show N - 1 - 0 + 1 = N by omega, show N - 1 - 0 = N - 1 by omega] at hzi
          have hle : d (N - 1) ≤ X N := by
            have h1 := d_lt_a_succ (N - 1); rw [show N - 1 + 1 = N by omega] at h1; exact h1.le
          have h' := (mem_segment_horiz_mk hle).mp hzi
          have hsEq : s = 3 * N := (slab_unique_open hN hx1 hx2
            (by rw [show 3 * N = 3 * (N - 1) + 3 by omega, xGrid_3k_add_3]; exact h'.1)
            (by rw [xGrid_end]; exact h'.2.1)).symm
          subst hsEq; rw [tSlab_3k] at hy2; linarith [h'.2.2]
        · by_cases hiT : i.val < 6 * N + 3
          · set j := (i.val - (4 * N + 3)) / 2
            have hj : j < N := by omega
            set k := N - 1 - j
            have hk : k < N := by omega
            rcases Nat.mod_two_eq_zero_or_one (i.val - (4 * N + 3)) with hm | hm
            · have hi' : i.val = 4 * N + 3 + 2 * j := by omega
              rw [edge_eq_segment_next i (by omega), hi', vertRaw_top0 hj,
                show 4 * N + 3 + 2 * j + 1 = 4 * N + 4 + 2 * j by omega,
                vertRaw_top1 hj, segment_symm] at hzi
              have h' := (mem_segment_vert_mk (Ctop_mono hN (Nat.le_succ k))).mp hzi
              exact hno_vert (3 * k + 3) (by rw [xGrid_3k_add_3]; exact h'.1)
            · have hi' : i.val = 4 * N + 4 + 2 * j := by omega
              rw [edge_eq_segment_next i (by omega), hi', vertRaw_top1 hj] at hzi
              by_cases hjLast : j + 1 = N
              · have hEnd : 4 * N + 4 + 2 * j + 1 = 6 * N + 3 := by omega
                have hk0 : N - 1 - j = 0 := by omega
                rw [hEnd, vertRaw_topEnd, hk0, segment_symm] at hzi
                have h' := (mem_segment_horiz_mk (by unfold d; norm_num)).mp hzi
                have hsLt : s < 3 := by
                  by_contra hge
                  have := (xGrid_strictMono hN).monotone (by omega : 3 ≤ s)
                  rw [show (3 : ℕ) = 3 * 0 + 3 by omega, xGrid_3k_add_3] at this
                  linarith [h'.2.1]
                have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
                rcases this with rfl | rfl | rfl
                · rw [tSlab_3k N 0] at hy2; linarith [h'.2.2]
                · rw [tSlab_3k_add_1 N 0] at hy2; linarith [h'.2.2]
                · rw [tSlab_3k_add_2 N 0] at hy2; linarith [h'.2.2]
              · have hNext : 4 * N + 4 + 2 * j + 1 = 4 * N + 3 + 2 * (j + 1) := by omega
                have hj' : j + 1 < N := by omega
                rw [hNext, vertRaw_top0 hj', segment_symm] at hzi
                have hkPrev : N - 1 - (j + 1) + 1 = k := by omega
                rw [hkPrev] at hzi
                have hle : d (N - 1 - (j + 1)) ≤ d k := by
                  unfold d
                  have : ((N - 1 - (j + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
                    exact_mod_cast (by omega : N - 1 - (j + 1) ≤ k)
                  linarith
                have h' := (mem_segment_horiz_mk hle).mp hzi
                have hsGe : 3 * k ≤ s := by
                  by_contra hlt
                  have := (xGrid_strictMono hN).monotone (by omega : s + 1 ≤ 3 * k)
                  rw [show 3 * k = 3 * (N - 1 - (j + 1)) + 3 by omega, xGrid_3k_add_3] at this
                  linarith [h'.1]
                have hsLt : s < 3 * k + 3 := by
                  by_contra hge
                  have := (xGrid_strictMono hN).monotone (by omega : 3 * k + 3 ≤ s)
                  rw [xGrid_3k_add_3] at this
                  linarith [h'.2.1]
                have : s = 3 * k ∨ s = 3 * k + 1 ∨ s = 3 * k + 2 := by omega
                rcases this with rfl | rfl | rfl
                · rw [tSlab_3k] at hy2; linarith [h'.2.2]
                · rw [tSlab_3k_add_1] at hy2; linarith [h'.2.2]
                · rw [tSlab_3k_add_2] at hy2; linarith [h'.2.2]
          · have hiL : i.val = 6 * N + 3 := by omega
            rw [edge_last i hiL, vertRaw_topEnd, vertRaw_zero, segment_symm] at hzi
            have h' := (mem_segment_vert_mk
              (by linarith [F_le_neg_one hN (Nat.zero_le N), Ctop_pos hN 0])).mp hzi
            exact hno_vert 0 (by rw [xGrid_zero]; exact h'.1)

private lemma not_mem_boundary_of_open_seam {N : ℕ} (hN : 1 ≤ N) {s : ℕ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 3 * N) {z : ℂ}
    (hx : z.re = xGrid N s)
    (hy1 : max (bSlab N (s - 1)) (bSlab N s) < z.im)
    (hy2 : z.im < min (tSlab N (s - 1)) (tSlab N s)) : z ∉ boundary (vert N) := by
  intro hmem
  rcases mem_iUnion.mp hmem with ⟨i, hzi⟩
  -- Horizontal bottom edges have im ≤ max (bSlab (s-1)) (bSlab s) < z.im
  -- Horizontal top edges have im ≥ min (tSlab (s-1)) (tSlab s) > z.im
  -- Vertical edges at xGrid s have im ≤ max b or im ≥ min t; other vertical edges have different re
  have hneq : ∀ r : ℕ, r ≠ s → z.re ≠ xGrid N r := by
    intro r hr heq
    rw [hx] at heq
    exact hr ((xGrid_strictMono hN).injective heq).symm
  by_cases hi0 : i.val = 0
  · rw [edge_eq_segment_next i (by omega), hi0, vertRaw_zero,
      vertRaw_bot0 (by omega : 0 < N)] at hzi
    have h := (mem_segment_horiz_mk (by unfold a; norm_num)).mp hzi
    have hle : s ≤ 1 := by
      have : xGrid N s ≤ xGrid N 1 := by rw [← hx, xGrid_3k_add_1 N 0]; exact h.2.1
      exact (xGrid_strictMono hN).le_iff_le.mp this
    have hsEq : s = 1 := by omega
    subst hsEq
    rw [show (1 : ℕ) - 1 = 0 by rfl] at hy1
    have hmax : bSlab N 0 ≤ max (bSlab N 0) (bSlab N 1) := le_max_left _ _
    have hb0 : bSlab N 0 = F N 0 := bSlab_3k N 0
    linarith [h.2.2, hb0]
  · by_cases hiB : i.val < 4 * N + 1
    · set k := (i.val - 1) / 4
      have hk : k < N := by omega
      have hm : (i.val - 1) % 4 = 0 ∨ (i.val - 1) % 4 = 1 ∨
          (i.val - 1) % 4 = 2 ∨ (i.val - 1) % 4 = 3 := by omega
      rcases hm with h | h | h | h
      · have hi' : i.val = 4 * k + 1 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot0 hk,
          show 4 * k + 1 + 1 = 4 * k + 2 by omega, vertRaw_bot1 hk, segment_symm] at hzi
        have h' := (mem_segment_vert_mk (D_lt_F hN k).le).mp hzi
        have hsEq : s = 3 * k + 1 := by
          by_contra hne; exact hneq (3 * k + 1) (Ne.symm hne) (by rw [xGrid_3k_add_1]; exact h'.1)
        subst hsEq
        rw [Nat.add_sub_cancel] at hy1
        have : F N k ≤ max (bSlab N (3 * k)) (bSlab N (3 * k + 1)) := by
          rw [bSlab_3k]; exact le_max_left _ _
        linarith [h'.2.2]
      · have hi' : i.val = 4 * k + 2 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot1 hk,
          show 4 * k + 2 + 1 = 4 * k + 3 by omega, vertRaw_bot2 hk] at hzi
        have h' := (mem_segment_horiz_mk (a_lt_c hN k).le).mp hzi
        have h1 : 3 * k + 1 ≤ s := (xGrid_strictMono hN).le_iff_le.mp (by rw [← hx, xGrid_3k_add_1]; exact h'.1)
        have h2 : s ≤ 3 * k + 2 := (xGrid_strictMono hN).le_iff_le.mp (by rw [← hx, xGrid_3k_add_2]; exact h'.2.1)
        have : s = 3 * k + 1 ∨ s = 3 * k + 2 := by omega
        rcases this with rfl | rfl
        · rw [Nat.add_sub_cancel] at hy1
          have : D N k ≤ max (bSlab N (3 * k)) (bSlab N (3 * k + 1)) := by
            rw [bSlab_3k_add_1]; exact le_max_right _ _
          linarith [h'.2.2]
        · rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega] at hy1
          have : D N k ≤ max (bSlab N (3 * k + 1)) (bSlab N (3 * k + 2)) := by
            rw [bSlab_3k_add_1]; exact le_max_left _ _
          linarith [h'.2.2]
      · have hi' : i.val = 4 * k + 3 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot2 hk,
          show 4 * k + 3 + 1 = 4 * k + 4 by omega, vertRaw_bot3 hk] at hzi
        have h' := (mem_segment_vert_mk
          (lt_trans (D_lt_F hN k) (F_strictMono hN (Nat.lt_succ_self k))).le).mp hzi
        have hsEq : s = 3 * k + 2 := by
          by_contra hne; exact hneq (3 * k + 2) (Ne.symm hne) (by rw [xGrid_3k_add_2]; exact h'.1)
        subst hsEq
        rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega] at hy1
        have : F N (k + 1) ≤ max (bSlab N (3 * k + 1)) (bSlab N (3 * k + 2)) := by
          rw [bSlab_3k_add_2]; exact le_max_right _ _
        linarith [h'.2.2]
      · have hi' : i.val = 4 * k + 4 := by omega
        rw [edge_eq_segment_next i (by omega), hi', vertRaw_bot3 hk,
          show 4 * k + 4 + 1 = 4 * (k + 1) + 1 by omega,
          vertRaw_bot0_or_end (by omega : k + 1 ≤ N)] at hzi
        have h' := (mem_segment_horiz_mk (lt_trans (c_lt_d hN k) (d_lt_a_succ k)).le).mp hzi
        have h1 : 3 * k + 2 ≤ s := (xGrid_strictMono hN).le_iff_le.mp (by rw [← hx, xGrid_3k_add_2]; exact h'.1)
        have h2 : s ≤ 3 * (k + 1) + 1 := (xGrid_strictMono hN).le_iff_le.mp (by rw [← hx, xGrid_3k_add_1]; exact h'.2.1)
        have : s = 3 * k + 2 ∨ s = 3 * k + 3 ∨ s = 3 * (k + 1) + 1 := by omega
        rcases this with rfl | rfl | rfl
        · rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega] at hy1
          have : F N (k + 1) ≤ max (bSlab N (3 * k + 1)) (bSlab N (3 * k + 2)) := by
            rw [bSlab_3k_add_2]; exact le_max_right _ _
          linarith [h'.2.2]
        · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega] at hy1
          have : F N (k + 1) ≤ max (bSlab N (3 * k + 2)) (bSlab N (3 * k + 3)) := by
            rw [bSlab_3k_add_2]; exact le_max_left _ _
          linarith [h'.2.2]
        · rw [Nat.add_sub_cancel] at hy1
          have : F N (k + 1) ≤ max (bSlab N (3 * (k + 1))) (bSlab N (3 * (k + 1) + 1)) := by
            rw [bSlab_3k]; exact le_max_left _ _
          linarith [h'.2.2]
    · by_cases hiR : i.val = 4 * N + 1
      · rw [edge_eq_segment_next i (by omega), hiR, vertRaw_botEnd, vertRaw_topStart] at hzi
        have h' := (mem_segment_vert_mk (by linarith [F_le_neg_one hN le_rfl, Ctop_pos hN N])).mp hzi
        exact hneq (3 * N + 1) (by omega) (by rw [xGrid_end]; exact h'.1)
      · by_cases hiTS : i.val = 4 * N + 2
        · rw [edge_eq_segment_next i (by omega), hiTS, vertRaw_topStart,
            show 4 * N + 2 + 1 = 4 * N + 3 + 2 * 0 by omega,
            vertRaw_top0 (by omega : 0 < N), segment_symm] at hzi
          rw [show N - 1 - 0 + 1 = N by omega, show N - 1 - 0 = N - 1 by omega] at hzi
          have hle : d (N - 1) ≤ X N := by
            have h1 := d_lt_a_succ (N - 1); rw [show N - 1 + 1 = N by omega] at h1; exact h1.le
          have h' := (mem_segment_horiz_mk hle).mp hzi
          have h1 : 3 * N ≤ s := (xGrid_strictMono hN).le_iff_le.mp
            (by rw [← hx, show 3 * N = 3 * (N - 1) + 3 by omega, xGrid_3k_add_3]; exact h'.1)
          have hsEq : s = 3 * N := by omega
          subst hsEq
          have : min (tSlab N (3 * N - 1)) (tSlab N (3 * N)) ≤ Ctop N N := by
            rw [tSlab_3k]; exact min_le_right _ _
          linarith [h'.2.2]
        · by_cases hiT : i.val < 6 * N + 3
          · set j := (i.val - (4 * N + 3)) / 2
            have hj : j < N := by omega
            set k := N - 1 - j
            have hk : k < N := by omega
            rcases Nat.mod_two_eq_zero_or_one (i.val - (4 * N + 3)) with hm | hm
            · have hi' : i.val = 4 * N + 3 + 2 * j := by omega
              rw [edge_eq_segment_next i (by omega), hi', vertRaw_top0 hj,
                show 4 * N + 3 + 2 * j + 1 = 4 * N + 4 + 2 * j by omega,
                vertRaw_top1 hj, segment_symm] at hzi
              have h' := (mem_segment_vert_mk (Ctop_mono hN (Nat.le_succ k))).mp hzi
              have hsEq : s = 3 * k + 3 := by
                by_contra hne; exact hneq (3 * k + 3) (Ne.symm hne) (by rw [xGrid_3k_add_3]; exact h'.1)
              subst hsEq
              rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega] at hy2
              have : min (tSlab N (3 * k + 2)) (tSlab N (3 * k + 3)) ≤ Ctop N k := by
                rw [tSlab_3k_add_2]; exact min_le_left _ _
              linarith [h'.2.1]
            · have hi' : i.val = 4 * N + 4 + 2 * j := by omega
              rw [edge_eq_segment_next i (by omega), hi', vertRaw_top1 hj] at hzi
              by_cases hjLast : j + 1 = N
              · have hEnd : 4 * N + 4 + 2 * j + 1 = 6 * N + 3 := by omega
                have hk0 : N - 1 - j = 0 := by omega
                rw [hEnd, vertRaw_topEnd, hk0, segment_symm] at hzi
                have h' := (mem_segment_horiz_mk (by unfold d; norm_num)).mp hzi
                have h2 : s ≤ 3 := (xGrid_strictMono hN).le_iff_le.mp
                  (by rw [← hx, show (3 : ℕ) = 3 * 0 + 3 by omega, xGrid_3k_add_3]; exact h'.2.1)
                have : min (tSlab N (s - 1)) (tSlab N s) ≤ Ctop N 0 := by
                  have hs1' : s - 1 ≤ 2 := by omega
                  have : tSlab N (s - 1) = Ctop N 0 := by
                    have : s - 1 = 0 ∨ s - 1 = 1 ∨ s - 1 = 2 := by omega
                    rcases this with h0 | h1 | h2
                    · rw [h0, show (0 : ℕ) = 3 * 0 by rfl, tSlab_3k]
                    · rw [h1, show (1 : ℕ) = 3 * 0 + 1 by rfl, tSlab_3k_add_1]
                    · rw [h2, show (2 : ℕ) = 3 * 0 + 2 by rfl, tSlab_3k_add_2]
                  rw [← this]; exact min_le_left _ _
                linarith [h'.2.2]
              · have hNext : 4 * N + 4 + 2 * j + 1 = 4 * N + 3 + 2 * (j + 1) := by omega
                have hj' : j + 1 < N := by omega
                rw [hNext, vertRaw_top0 hj', segment_symm] at hzi
                have hkPrev : N - 1 - (j + 1) + 1 = k := by omega
                rw [hkPrev] at hzi
                have hle : d (N - 1 - (j + 1)) ≤ d k := by
                  unfold d
                  have : ((N - 1 - (j + 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
                    exact_mod_cast (by omega : N - 1 - (j + 1) ≤ k)
                  linarith
                have h' := (mem_segment_horiz_mk hle).mp hzi
                have h1 : 3 * k ≤ s := (xGrid_strictMono hN).le_iff_le.mp
                  (by rw [← hx, show 3 * k = 3 * (N - 1 - (j + 1)) + 3 by omega, xGrid_3k_add_3]; exact h'.1)
                have h2 : s ≤ 3 * k + 3 := (xGrid_strictMono hN).le_iff_le.mp
                  (by rw [← hx, xGrid_3k_add_3]; exact h'.2.1)
                have : s = 3 * k ∨ s = 3 * k + 1 ∨ s = 3 * k + 2 ∨ s = 3 * k + 3 := by omega
                rcases this with rfl | rfl | rfl | rfl
                · have : min (tSlab N (3 * k - 1)) (tSlab N (3 * k)) ≤ Ctop N k := by
                    rw [tSlab_3k]; exact min_le_right _ _
                  linarith [h'.2.2]
                · rw [Nat.add_sub_cancel] at hy2
                  have : min (tSlab N (3 * k)) (tSlab N (3 * k + 1)) ≤ Ctop N k := by
                    rw [tSlab_3k]; exact min_le_left _ _
                  linarith [h'.2.2]
                · rw [show 3 * k + 2 - 1 = 3 * k + 1 by omega] at hy2
                  have : min (tSlab N (3 * k + 1)) (tSlab N (3 * k + 2)) ≤ Ctop N k := by
                    rw [tSlab_3k_add_1]; exact min_le_left _ _
                  linarith [h'.2.2]
                · rw [show 3 * k + 3 - 1 = 3 * k + 2 by omega] at hy2
                  have : min (tSlab N (3 * k + 2)) (tSlab N (3 * k + 3)) ≤ Ctop N k := by
                    rw [tSlab_3k_add_2]; exact min_le_left _ _
                  linarith [h'.2.2]
          · have hiL : i.val = 6 * N + 3 := by omega
            rw [edge_last i hiL, vertRaw_topEnd, vertRaw_zero, segment_symm] at hzi
            have h' := (mem_segment_vert_mk
              (by linarith [F_le_neg_one hN (Nat.zero_le N), Ctop_pos hN 0])).mp hzi
            exact hneq 0 (by omega) (by rw [xGrid_zero]; exact h'.1)

private lemma isOpen_openBox (x₁ x₂ y₁ y₂ : ℝ) :
    IsOpen {z : ℂ | x₁ < z.re ∧ z.re < x₂ ∧ y₁ < z.im ∧ z.im < y₂} := by
  have h1 : IsOpen {z : ℂ | x₁ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < x₂} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | y₁ < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {z : ℂ | z.im < y₂} := isOpen_lt Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private lemma isOpen_R_diff_boundary {N : ℕ} (hN : 1 ≤ N) :
    IsOpen (R N \ boundary (vert N)) := by
  rw [isOpen_iff_forall_mem_open]
  intro z ⟨hzR, hzB⟩
  rcases mem_R_iff.mp hzR with ⟨s, hs, hx1, hx2, hy1, hy2⟩
  by_cases hLeft : z.re = xGrid N s
  · by_cases hs0 : s = 0
    · subst hs0
      rw [xGrid_zero] at hLeft
      rw [bSlab_3k N 0] at hy1
      rw [tSlab_3k N 0] at hy2
      exact absurd (left_wall_mem_boundary hN hLeft hy1 hy2) hzB
    · -- Internal seam at xGrid N s (1 ≤ s ≤ 3*N)
      have hs1 : 1 ≤ s := by omega
      have hyLow : max (bSlab N (s - 1)) (bSlab N s) < z.im := by
        by_contra hle
        push Not at hle
        have hmin : min (bSlab N (s - 1)) (bSlab N s) ≤ z.im := le_trans (min_le_right _ _) hy1
        exact hzB (seam_bot_mem_boundary hN hs1 hs hLeft hmin hle)
      have hyHigh : z.im < min (tSlab N (s - 1)) (tSlab N s) := by
        by_contra hge
        push Not at hge
        have hmax : z.im ≤ max (tSlab N (s - 1)) (tSlab N s) := le_trans hy2 (le_max_right _ _)
        exact hzB (seam_top_mem_boundary hN hs1 hs hLeft hge hmax)
      refine ⟨{w | xGrid N (s - 1) < w.re ∧ w.re < xGrid N (s + 1) ∧
          max (bSlab N (s - 1)) (bSlab N s) < w.im ∧
          w.im < min (tSlab N (s - 1)) (tSlab N s)}, ?_, isOpen_openBox _ _ _ _, ?_⟩
      · intro w ⟨hw1, hw2, hw3, hw4⟩
        rcases lt_trichotomy w.re (xGrid N s) with hlt | heq | hgt
        · refine ⟨mem_R_iff.mpr ⟨s - 1, by omega, hw1.le, ?_,
              (lt_of_le_of_lt (le_max_left _ _) hw3).le,
              (lt_of_lt_of_le hw4 (min_le_left _ _)).le⟩, ?_⟩
          · rw [Nat.sub_add_cancel hs1]; exact hlt.le
          · exact not_mem_boundary_of_open_slab hN (by omega) hw1
              (by rwa [Nat.sub_add_cancel hs1])
              (lt_of_le_of_lt (le_max_left _ _) hw3)
              (lt_of_lt_of_le hw4 (min_le_left _ _))
        · refine ⟨mem_R_iff.mpr ⟨s, hs, heq.ge, hw2.le,
              (lt_of_le_of_lt (le_max_right _ _) hw3).le,
              (lt_of_lt_of_le hw4 (min_le_right _ _)).le⟩,
            not_mem_boundary_of_open_seam hN hs1 hs heq hw3 hw4⟩
        · refine ⟨mem_R_iff.mpr ⟨s, hs, hgt.le, hw2.le,
              (lt_of_le_of_lt (le_max_right _ _) hw3).le,
              (lt_of_lt_of_le hw4 (min_le_right _ _)).le⟩,
            not_mem_boundary_of_open_slab hN hs hgt hw2
              (lt_of_le_of_lt (le_max_right _ _) hw3)
              (lt_of_lt_of_le hw4 (min_le_right _ _))⟩
      · refine ⟨?_, ?_, hyLow, hyHigh⟩
        · rw [hLeft]; exact xGrid_strictMono hN (by omega)
        · rw [hLeft]; exact xGrid_lt_succ hN s
  · by_cases hRight : z.re = xGrid N (s + 1)
    · by_cases hsEnd : s = 3 * N
      · subst hsEnd
        rw [xGrid_end] at hRight
        rw [bSlab_3k] at hy1
        rw [tSlab_3k] at hy2
        exact absurd (right_wall_mem_boundary hN hRight hy1 hy2) hzB
      · -- Internal seam at xGrid N (s + 1) (1 ≤ s+1 ≤ 3*N)
        have hs1 : 1 ≤ s + 1 := by omega
        have hs2 : s + 1 ≤ 3 * N := by omega
        have hyLow : max (bSlab N s) (bSlab N (s + 1)) < z.im := by
          by_contra hle
          push Not at hle
          have hmin : min (bSlab N s) (bSlab N (s + 1)) ≤ z.im := le_trans (min_le_left _ _) hy1
          exact hzB (seam_bot_mem_boundary hN hs1 hs2 hRight hmin hle)
        have hyHigh : z.im < min (tSlab N s) (tSlab N (s + 1)) := by
          by_contra hge
          push Not at hge
          have hmax : z.im ≤ max (tSlab N s) (tSlab N (s + 1)) := le_trans hy2 (le_max_left _ _)
          exact hzB (seam_top_mem_boundary hN hs1 hs2 hRight hge hmax)
        refine ⟨{w | xGrid N s < w.re ∧ w.re < xGrid N (s + 2) ∧
            max (bSlab N s) (bSlab N (s + 1)) < w.im ∧
            w.im < min (tSlab N s) (tSlab N (s + 1))}, ?_, isOpen_openBox _ _ _ _, ?_⟩
        · intro w ⟨hw1, hw2, hw3, hw4⟩
          rcases lt_trichotomy w.re (xGrid N (s + 1)) with hlt | heq | hgt
          · exact ⟨mem_R_iff.mpr ⟨s, hs, hw1.le, hlt.le,
                (lt_of_le_of_lt (le_max_left _ _) hw3).le,
                (lt_of_lt_of_le hw4 (min_le_left _ _)).le⟩,
              not_mem_boundary_of_open_slab hN hs hw1 hlt
                (lt_of_le_of_lt (le_max_left _ _) hw3)
                (lt_of_lt_of_le hw4 (min_le_left _ _))⟩
          · exact ⟨mem_R_iff.mpr ⟨s, hs, hw1.le, heq.le,
                (lt_of_le_of_lt (le_max_left _ _) hw3).le,
                (lt_of_lt_of_le hw4 (min_le_left _ _)).le⟩,
              not_mem_boundary_of_open_seam hN hs1 hs2 heq hw3 hw4⟩
          · exact ⟨mem_R_iff.mpr ⟨s + 1, hs2, hgt.le, hw2.le,
                (lt_of_le_of_lt (le_max_right _ _) hw3).le,
                (lt_of_lt_of_le hw4 (min_le_right _ _)).le⟩,
              not_mem_boundary_of_open_slab hN hs2 hgt hw2
                (lt_of_le_of_lt (le_max_right _ _) hw3)
                (lt_of_lt_of_le hw4 (min_le_right _ _))⟩
        · refine ⟨?_, ?_, hyLow, hyHigh⟩
          · rw [hRight]; exact xGrid_lt_succ hN s
          · rw [hRight]; exact xGrid_lt_succ hN (s + 1)
    · -- Strictly inside slab s
      have hx1' : xGrid N s < z.re := lt_of_le_of_ne hx1 (Ne.symm hLeft)
      have hx2' : z.re < xGrid N (s + 1) := lt_of_le_of_ne hx2 hRight
      have hy1' : bSlab N s < z.im := lt_of_le_of_ne hy1 fun h =>
        hzB (slab_bot_mem_boundary hN hs hx1 hx2 h.symm)
      have hy2' : z.im < tSlab N s := lt_of_le_of_ne hy2 fun h =>
        hzB (slab_top_mem_boundary hN hs hx1 hx2 h)
      refine ⟨{w | xGrid N s < w.re ∧ w.re < xGrid N (s + 1) ∧
          bSlab N s < w.im ∧ w.im < tSlab N s}, ?_, isOpen_openBox _ _ _ _, ⟨hx1', hx2', hy1', hy2'⟩⟩
      intro w ⟨hw1, hw2, hw3, hw4⟩
      exact ⟨mem_R_iff.mpr ⟨s, hs, hw1.le, hw2.le, hw3.le, hw4.le⟩,
        not_mem_boundary_of_open_slab hN hs hw1 hw2 hw3 hw4⟩

private lemma isPreconnected_R_compl {N : ℕ} (hN : 1 ≤ N) : IsPreconnected (R N)ᶜ := by
  set zInf : ℂ := ⟨X N + 1, 0⟩
  have hzInf : zInf ∈ (R N)ᶜ := by
    intro h; have := (R_bounds hN h).2.1; simp [zInf] at this; linarith
  -- Connect every z ∈ (R N)ᶜ to zInf by a preconnected subset of (R N)ᶜ
  have hconn : ∀ z ∈ (R N)ᶜ, ∃ S : Set ℂ, S ⊆ (R N)ᶜ ∧ IsPreconnected S ∧ z ∈ S ∧ zInf ∈ S := by
    intro z hz
    by_cases hym : 0 ≤ z.im
    · set Y := max z.im (Ctop N N + 1)
      have hYz : z.im ≤ Y := le_max_left _ _
      have hYC : Ctop N N + 1 ≤ Y := le_max_right _ _
      set p1 : ℂ := ⟨z.re, Y⟩
      set p2 : ℂ := ⟨X N + 1, Y⟩
      have hS1 : segment ℝ z p1 ⊆ (R N)ᶜ := by
        intro w hw hwR
        have hw' := (mem_segment_vert (p := z) (q := p1) rfl hYz).mp hw
        rcases mem_R_iff.mp hwR with ⟨s, hs, h1, h2, h3, h4⟩
        rw [hw'.1] at h1 h2
        have hzb : bSlab N s ≤ z.im := by linarith [bSlab_le_neg_one hN hs]
        have hzt : z.im ≤ tSlab N s := le_trans hw'.2.1 h4
        exact hz (mem_R_iff.mpr ⟨s, hs, h1, h2, hzb, hzt⟩)
      have hS2 : segment ℝ p1 p2 ⊆ (R N)ᶜ := by
        intro w hw hwR
        have hY := (R_bounds hN hwR).2.2.2
        have hwIm := (mem_segment_im_bounds hw).1
        simp only [p1, p2, min_self] at hwIm
        linarith
      have hS3 : segment ℝ p2 zInf ⊆ (R N)ᶜ := by
        intro w hw hwR
        have hX := (R_bounds hN hwR).2.1
        have hwRe := (mem_segment_re_bounds hw).1
        simp only [p2, zInf, min_self] at hwRe
        linarith
      refine ⟨(segment ℝ z p1 ∪ segment ℝ p1 p2) ∪ segment ℝ p2 zInf,
        union_subset (union_subset hS1 hS2) hS3, ?_, ?_, ?_⟩
      · refine ((convex_segment z p1).isPreconnected.union p1 (right_mem_segment ℝ z p1)
          (left_mem_segment ℝ p1 p2) (convex_segment p1 p2).isPreconnected).union p2
          (Or.inr (right_mem_segment ℝ p1 p2)) (left_mem_segment ℝ p2 zInf)
          (convex_segment p2 zInf).isPreconnected
      · exact Or.inl (Or.inl (left_mem_segment ℝ z p1))
      · exact Or.inr (right_mem_segment ℝ p2 zInf)
    · push Not at hym
      set Y := min z.im (-4)
      have hYz : Y ≤ z.im := min_le_left _ _
      have hY4 : Y ≤ -4 := min_le_right _ _
      set p1 : ℂ := ⟨z.re, Y⟩
      set p2 : ℂ := ⟨X N + 1, Y⟩
      have hS1 : segment ℝ z p1 ⊆ (R N)ᶜ := by
        intro w hw hwR
        rw [segment_symm] at hw
        have hw' := (mem_segment_vert (p := p1) (q := z) rfl hYz).mp hw
        rcases mem_R_iff.mp hwR with ⟨s, hs, h1, h2, h3, h4⟩
        rw [hw'.1] at h1 h2
        have hzt : z.im ≤ tSlab N s := by linarith [tSlab_pos hN s]
        have hzb : bSlab N s ≤ z.im := le_trans h3 hw'.2.2
        exact hz (mem_R_iff.mpr ⟨s, hs, h1, h2, hzb, hzt⟩)
      have hS2 : segment ℝ p1 p2 ⊆ (R N)ᶜ := by
        intro w hw hwR
        have hY := (R_bounds hN hwR).2.2.1
        have hwIm := (mem_segment_im_bounds hw).2
        simp only [p1, p2, max_self] at hwIm
        linarith
      have hS3 : segment ℝ p2 zInf ⊆ (R N)ᶜ := by
        intro w hw hwR
        have hX := (R_bounds hN hwR).2.1
        have hwRe := (mem_segment_re_bounds hw).1
        simp only [p2, zInf, min_self] at hwRe
        linarith
      refine ⟨(segment ℝ z p1 ∪ segment ℝ p1 p2) ∪ segment ℝ p2 zInf,
        union_subset (union_subset hS1 hS2) hS3, ?_, ?_, ?_⟩
      · refine ((convex_segment z p1).isPreconnected.union p1 (right_mem_segment ℝ z p1)
          (left_mem_segment ℝ p1 p2) (convex_segment p1 p2).isPreconnected).union p2
          (Or.inr (right_mem_segment ℝ p1 p2)) (left_mem_segment ℝ p2 zInf)
          (convex_segment p2 zInf).isPreconnected
      · exact Or.inl (Or.inl (left_mem_segment ℝ z p1))
      · exact Or.inr (right_mem_segment ℝ p2 zInf)
  intro U V hU hV hsub ⟨x, hxR, hxU⟩ ⟨y, hyR, hyV⟩
  rcases hconn x hxR with ⟨Sx, hSxSub, hSxConn, hxSx, hzSx⟩
  rcases hconn y hyR with ⟨Sy, hSySub, hSyConn, hySy, hzSy⟩
  have hS : IsPreconnected (Sx ∪ Sy) := hSxConn.union zInf hzSx hzSy hSyConn
  rcases hS U V hU hV (Subset.trans (union_subset hSxSub hSySub) hsub)
      ⟨x, Or.inl hxSx, hxU⟩ ⟨y, Or.inr hySy, hyV⟩ with ⟨w, hwS, hwU, hwV⟩
  exact ⟨w, union_subset hSxSub hSySub hwS, hwU, hwV⟩

private lemma not_isBounded_R_compl {N : ℕ} (hN : 1 ≤ N) : ¬ IsBounded (R N)ᶜ := by
  intro hb
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp hb with ⟨r, hr⟩
  set w : ℂ := ⟨max (X N + 1) (|r| + 1), 0⟩
  have hw : w ∈ (R N)ᶜ := by
    intro h
    have := (R_bounds hN h).2.1
    have : X N + 1 ≤ w.re := le_max_left _ _
    linarith
  have hnorm : ‖w‖ ≤ r := by
    have := hr hw; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have h1 : |r| + 1 ≤ w.re := le_max_right _ _
  have h2 : w.re ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    have hpos : 0 ≤ w.re := by linarith [abs_nonneg r]
    rwa [abs_of_nonneg hpos] at this
  linarith [le_abs_self r]

private lemma region_eq_R {N : ℕ} (hN : 1 ≤ N) : region (vert N) = R N := by
  ext z
  unfold region
  constructor
  · rintro (hzB | ⟨hzNB, hbd⟩)
    · exact boundary_subset_R hN hzB
    · by_contra hzNR
      have hsub : (R N)ᶜ ⊆ connectedComponentIn (boundary (vert N))ᶜ z := by
        have hcomp : (R N)ᶜ ⊆ (boundary (vert N))ᶜ :=
          compl_subset_compl.mpr (boundary_subset_R hN)
        exact (isPreconnected_R_compl hN).subset_connectedComponentIn hzNR hcomp
      exact not_isBounded_R_compl hN (hbd.subset hsub)
  · intro hzR
    by_cases hzB : z ∈ boundary (vert N)
    · exact Or.inl hzB
    · right
      refine ⟨hzB, ?_⟩
      -- connectedComponentIn (boundary v)ᶜ z is connected and contained in (R \ bd) ∪ Rᶜ
      set U := R N \ boundary (vert N)
      set V := (R N)ᶜ
      have hUV : (boundary (vert N))ᶜ ⊆ U ∪ V := by
        intro w hw
        by_cases hwR : w ∈ R N
        · exact Or.inl ⟨hwR, hw⟩
        · exact Or.inr hwR
      have hsub : connectedComponentIn (boundary (vert N))ᶜ z ⊆ U := by
        have hcc : IsPreconnected (connectedComponentIn (boundary (vert N))ᶜ z) :=
          isPreconnected_connectedComponentIn
        have hccSub : connectedComponentIn (boundary (vert N))ᶜ z ⊆ U ∪ V :=
          Subset.trans (connectedComponentIn_subset (boundary (vert N))ᶜ z) hUV
        have hUopen : IsOpen U := isOpen_R_diff_boundary hN
        have hVopen : IsOpen V := (isClosed_R N).isOpen_compl
        have hne : (connectedComponentIn (boundary (vert N))ᶜ z ∩ U).Nonempty :=
          ⟨z, mem_connectedComponentIn hzB, hzR, hzB⟩
        -- If any point were in V, U and V would disconnect connectedComponentIn
        intro w hw
        rcases hccSub hw with hwU | hwV
        · exact hwU
        · exfalso
          have hneV : (connectedComponentIn (boundary (vert N))ᶜ z ∩ V).Nonempty := ⟨w, hw, hwV⟩
          rcases hcc U V hUopen hVopen hccSub hne hneV with ⟨x, _, hxU, hxV⟩
          exact hxV hxU.1
      exact (isBounded_R hN).subset (Subset.trans hsub diff_subset)

/-! Visibility & Guard bound: `N ≤ 2 * S.card`. -/

private noncomputable def corner (N k : ℕ) : ℂ := ⟨a k, D N k⟩

private lemma corner_mem_R {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) : corner N k ∈ R N := by
  rw [mem_R_iff]
  refine ⟨3 * k + 1, by omega, ?_, ?_, ?_, ?_⟩
  · rw [xGrid_3k_add_1]; rfl
  · rw [xGrid_3k_add_2]; exact (a_lt_c hN k).le
  · rw [bSlab_3k_add_1]; rfl
  · rw [tSlab_3k_add_1]; unfold corner; linarith [D_lt_F hN k, F_le_neg_one hN hk.le, Ctop_pos hN k]

private lemma no_left {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {g : ℂ}
    (hsee : Sees (vert N) g (corner N k)) : a k ≤ g.re := by
  by_contra hlt
  push Not at hlt
  rw [Sees, region_eq_R hN] at hsee
  have hxLeft : xGrid N (3 * k) < a k := by
    rw [← xGrid_3k_add_1 N k]; exact xGrid_lt_succ hN (3 * k)
  have hDF : 0 < F N k - D N k := sub_pos.mpr (D_lt_F hN k)
  have hdx : 0 < a k - g.re := sub_pos.mpr hlt
  set t1 := (a k - xGrid N (3 * k)) / (2 * (a k - g.re))
  set t2 := (F N k - D N k) / (2 * (|g.im - D N k| + 1))
  set t := min (1 / 2) (min t1 t2)
  have ht1pos : 0 < t1 := by positivity
  have ht2pos : 0 < t2 := by positivity
  have htpos : 0 < t := lt_min (by norm_num) (lt_min ht1pos ht2pos)
  have htle1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have htt1 : t ≤ t1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have htt2 : t ≤ t2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set z : ℂ := ⟨(1 - t) * a k + t * g.re, (1 - t) * D N k + t * g.im⟩
  have hzSeg : z ∈ segment ℝ g (corner N k) := by
    rw [segment_symm, mem_segment_iff_t]
    exact ⟨t, htpos.le, htle1, rfl, rfl⟩
  rcases mem_R_iff.mp (hsee hzSeg) with ⟨s, hs, h1, h2, h3, _⟩
  have hzre_lt : z.re < xGrid N (3 * k + 1) := by
    rw [xGrid_3k_add_1]; change (1 - t) * a k + t * g.re < a k; nlinarith
  have hzre_gt : xGrid N (3 * k) < z.re := by
    change xGrid N (3 * k) < (1 - t) * a k + t * g.re
    have hmul : t * (a k - g.re) ≤ (a k - xGrid N (3 * k)) / 2 := by
      calc t * (a k - g.re) ≤ t1 * (a k - g.re) := mul_le_mul_of_nonneg_right htt1 hdx.le
        _ = (a k - xGrid N (3 * k)) / 2 := by unfold t1; field_simp [hdx.ne']
    linarith
  have hsEq : s = 3 * k := slab_unique_open hN hzre_gt hzre_lt h1 h2
  subst hsEq
  rw [bSlab_3k] at h3
  have hzim_lt : z.im < F N k := by
    change (1 - t) * D N k + t * g.im < F N k
    have habs : g.im - D N k ≤ |g.im - D N k| + 1 := by linarith [le_abs_self (g.im - D N k)]
    have hpos : 0 < |g.im - D N k| + 1 := by linarith [abs_nonneg (g.im - D N k)]
    have hmul : t * (g.im - D N k) ≤ (F N k - D N k) / 2 := by
      calc t * (g.im - D N k) ≤ t * (|g.im - D N k| + 1) :=
            mul_le_mul_of_nonneg_left habs htpos.le
        _ ≤ t2 * (|g.im - D N k| + 1) := mul_le_mul_of_nonneg_right htt2 hpos.le
        _ = (F N k - D N k) / 2 := by unfold t2; field_simp [hpos.ne']
    linarith
  linarith

private lemma lower_slope {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {g : ℂ}
    (hsee : Sees (vert N) g (corner N k)) (hgt : c N k < g.re) :
    (F N (k + 1) - D N k) * (g.re - a k) ≤ (g.im - D N k) * (c N k - a k) := by
  by_contra hbad
  push Not at hbad
  rw [Sees, region_eq_R hN] at hsee
  have hac : 0 < c N k - a k := sub_pos.mpr (a_lt_c hN k)
  have hga : 0 < g.re - a k := by linarith [a_lt_c hN k]
  set t0 := (c N k - a k) / (g.re - a k)
  have ht0pos : 0 < t0 := div_pos hac hga
  have ht0lt1 : t0 < 1 := (div_lt_one hga).mpr (by linarith)
  set y0 := D N k + t0 * (g.im - D N k)
  have hy0lt : y0 < F N (k + 1) := by
    have : t0 * (g.im - D N k) < F N (k + 1) - D N k := by
      unfold t0
      rw [div_mul_eq_mul_div, div_lt_iff₀ hga]
      linarith
    linarith
  have hcd : 0 < d k - c N k := sub_pos.mpr (c_lt_d hN k)
  set dt1 := (1 - t0) / 2
  set dt2 := (d k - c N k) / (2 * (g.re - a k))
  set dt3 := (F N (k + 1) - y0) / (2 * (|g.im - D N k| + 1))
  set dt := min dt1 (min dt2 dt3)
  have hdt1pos : 0 < dt1 := by dsimp only [dt1]; linarith
  have hdtpos : 0 < dt := lt_min hdt1pos (lt_min (by positivity) (by
    have : 0 < F N (k + 1) - y0 := sub_pos.mpr hy0lt
    have : 0 < |g.im - D N k| + 1 := by linarith [abs_nonneg (g.im - D N k)]
    positivity))
  set t := t0 + dt
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 1 := by have : dt ≤ dt1 := min_le_left _ _; dsimp only [t, dt1] at *; linarith
  set z : ℂ := ⟨(1 - t) * a k + t * g.re, (1 - t) * D N k + t * g.im⟩
  have hzSeg : z ∈ segment ℝ g (corner N k) := by
    rw [segment_symm, mem_segment_iff_t]
    exact ⟨t, ht0, ht1, rfl, rfl⟩
  rcases mem_R_iff.mp (hsee hzSeg) with ⟨s, hs, h1, h2, h3, _⟩
  have hzre_eq : z.re = c N k + dt * (g.re - a k) := by
    change (1 - (t0 + dt)) * a k + (t0 + dt) * g.re = c N k + dt * (g.re - a k)
    have ht0mul : t0 * (g.re - a k) = c N k - a k := by unfold t0; field_simp [hga.ne']
    linarith
  have hzre_gt : xGrid N (3 * k + 2) < z.re := by
    rw [xGrid_3k_add_2, hzre_eq]; nlinarith
  have hzre_lt : z.re < xGrid N (3 * k + 3) := by
    rw [xGrid_3k_add_3, hzre_eq]
    have hdt2 : dt ≤ dt2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul : dt * (g.re - a k) ≤ (d k - c N k) / 2 := by
      calc dt * (g.re - a k) ≤ dt2 * (g.re - a k) := mul_le_mul_of_nonneg_right hdt2 hga.le
        _ = (d k - c N k) / 2 := by unfold dt2; field_simp [hga.ne']
    linarith
  have hsEq : s = 3 * k + 2 := slab_unique_open hN hzre_gt hzre_lt h1 h2
  subst hsEq
  rw [bSlab_3k_add_2] at h3
  have hzim_lt : z.im < F N (k + 1) := by
    have hzim_eq : z.im = y0 + dt * (g.im - D N k) := by
      change (1 - (t0 + dt)) * D N k + (t0 + dt) * g.im = D N k + t0 * (g.im - D N k) + dt * (g.im - D N k)
      ring
    rw [hzim_eq]
    have hdt3 : dt ≤ dt3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos : 0 < |g.im - D N k| + 1 := by linarith [abs_nonneg (g.im - D N k)]
    have habs : g.im - D N k ≤ |g.im - D N k| + 1 := by linarith [le_abs_self (g.im - D N k)]
    have hmul : dt * (g.im - D N k) ≤ (F N (k + 1) - y0) / 2 := by
      calc dt * (g.im - D N k) ≤ dt * (|g.im - D N k| + 1) :=
            mul_le_mul_of_nonneg_left habs hdtpos.le
        _ ≤ dt3 * (|g.im - D N k| + 1) := mul_le_mul_of_nonneg_right hdt3 hpos.le
        _ = (F N (k + 1) - y0) / 2 := by unfold dt3; field_simp [hpos.ne']
    linarith
  linarith

private lemma upper_slope {N k : ℕ} (hN : 1 ≤ N) (hk : k < N) {g : ℂ}
    (hsee : Sees (vert N) g (corner N k)) (hgt : d k < g.re) :
    (g.im - D N k) * (d k - a k) ≤ (Ctop N k - D N k) * (g.re - a k) := by
  by_contra hbad
  push Not at hbad
  rw [Sees, region_eq_R hN] at hsee
  have had : 0 < d k - a k := by unfold d a; norm_num
  have hga : 0 < g.re - a k := by linarith
  set t0 := (d k - a k) / (g.re - a k)
  have ht0pos : 0 < t0 := div_pos had hga
  have ht0lt1 : t0 < 1 := (div_lt_one hga).mpr (by linarith)
  set y0 := D N k + t0 * (g.im - D N k)
  have hy0gt : Ctop N k < y0 := by
    have : Ctop N k - D N k < t0 * (g.im - D N k) := by
      unfold t0
      rw [div_mul_eq_mul_div, lt_div_iff₀ hga]
      linarith
    linarith
  have hcd : 0 < d k - c N k := sub_pos.mpr (c_lt_d hN k)
  set dt1 := t0 / 2
  set dt2 := (d k - c N k) / (2 * (g.re - a k))
  set dt3 := (y0 - Ctop N k) / (2 * (|g.im - D N k| + 1))
  set dt := min dt1 (min dt2 dt3)
  have hdt1pos : 0 < dt1 := by dsimp only [dt1]; linarith
  have hdtpos : 0 < dt := lt_min hdt1pos (lt_min (by positivity) (by
    have : 0 < y0 - Ctop N k := sub_pos.mpr hy0gt
    have : 0 < |g.im - D N k| + 1 := by linarith [abs_nonneg (g.im - D N k)]
    positivity))
  set t := t0 - dt
  have ht0 : 0 ≤ t := by have : dt ≤ dt1 := min_le_left _ _; dsimp only [t, dt1] at *; linarith
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith
  set z : ℂ := ⟨(1 - t) * a k + t * g.re, (1 - t) * D N k + t * g.im⟩
  have hzSeg : z ∈ segment ℝ g (corner N k) := by
    rw [segment_symm, mem_segment_iff_t]
    exact ⟨t, ht0, ht1, rfl, rfl⟩
  rcases mem_R_iff.mp (hsee hzSeg) with ⟨s, hs, h1, h2, _, h4⟩
  have hzre_eq : z.re = d k - dt * (g.re - a k) := by
    change (1 - (t0 - dt)) * a k + (t0 - dt) * g.re = d k - dt * (g.re - a k)
    have ht0mul : t0 * (g.re - a k) = d k - a k := by unfold t0; field_simp [hga.ne']
    linarith
  have hzre_lt : z.re < xGrid N (3 * k + 3) := by
    rw [xGrid_3k_add_3, hzre_eq]; nlinarith
  have hzre_gt : xGrid N (3 * k + 2) < z.re := by
    rw [xGrid_3k_add_2, hzre_eq]
    have hdt2 : dt ≤ dt2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hmul : dt * (g.re - a k) ≤ (d k - c N k) / 2 := by
      calc dt * (g.re - a k) ≤ dt2 * (g.re - a k) := mul_le_mul_of_nonneg_right hdt2 hga.le
        _ = (d k - c N k) / 2 := by unfold dt2; field_simp [hga.ne']
    linarith
  have hsEq : s = 3 * k + 2 := slab_unique_open hN hzre_gt hzre_lt h1 h2
  subst hsEq
  rw [tSlab_3k_add_2] at h4
  have hzim_gt : Ctop N k < z.im := by
    have hzim_eq : z.im = y0 - dt * (g.im - D N k) := by
      change (1 - (t0 - dt)) * D N k + (t0 - dt) * g.im =
        D N k + t0 * (g.im - D N k) - dt * (g.im - D N k)
      ring
    rw [hzim_eq]
    have hdt3 : dt ≤ dt3 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos : 0 < |g.im - D N k| + 1 := by linarith [abs_nonneg (g.im - D N k)]
    have habs : g.im - D N k ≤ |g.im - D N k| + 1 := by linarith [le_abs_self (g.im - D N k)]
    have hmul : dt * (g.im - D N k) ≤ (y0 - Ctop N k) / 2 := by
      calc dt * (g.im - D N k) ≤ dt * (|g.im - D N k| + 1) :=
            mul_le_mul_of_nonneg_left habs hdtpos.le
        _ ≤ dt3 * (|g.im - D N k| + 1) := mul_le_mul_of_nonneg_right hdt3 hpos.le
        _ = (y0 - Ctop N k) / 2 := by unfold dt3; field_simp [hpos.ne']
    linarith
  linarith

private lemma no_three_corners {N i j k : ℕ} (hN : 1 ≤ N)
    (hij : i < j) (hjk : j < k) (hk : k < N) {g : ℂ}
    (hi : Sees (vert N) g (corner N i))
    (hj : Sees (vert N) g (corner N j))
    (hk' : Sees (vert N) g (corner N k)) : False := by
  have hg_ge : a k ≤ g.re := no_left hN hk hk'
  have hdi_lt : d i < g.re := by
    have h1 : d i < a (i + 1) := d_lt_a_succ i
    have h2 : a (i + 1) ≤ a k := by
      unfold a; exact_mod_cast (by omega : i + 1 + 1 ≤ k + 1)
    linarith
  have hcj_lt : c N j < g.re := by
    have h1 : c N j < a (j + 1) := lt_trans (c_lt_d hN j) (d_lt_a_succ j)
    have h2 : a (j + 1) ≤ a k := by
      unfold a; exact_mod_cast (by omega : j + 1 + 1 ≤ k + 1)
    linarith
  have hup := upper_slope hN (by omega : i < N) hi hdi_lt
  have hlo := lower_slope hN (by omega : j < N) hj hcj_lt
  have hda : d i - a i = 1 / 2 := by unfold d a; ring
  rw [hda] at hup
  have hca : c N j - a j = w N j := by unfold c; ring
  rw [hca] at hlo
  -- Upper bound: g.im - D i ≤ 2 * (Ctop i - D i) * (g.re - a i)
  have hup' : g.im - D N i ≤ 2 * (Ctop N i - D N i) * (g.re - a i) := by linarith
  -- Lower bound: (F (j+1) - D j) = 1/N + eps j > 1/N, and w j = 1/(4*N*M j), so 4 * M j * (g.re - a j) ≤ g.im - D j
  have hFD : 1 / (N : ℝ) < F N (j + 1) - D N j := by
    unfold D; rw [F_step]; linarith [eps_pos hN j]
  have hgj_ge1 : 1 ≤ g.re - a j := by
    have : a j + 1 ≤ a k := by
      unfold a
      have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      push_cast at this; linarith
    linarith
  have hlo' : 4 * M N j * (g.re - a j) < g.im - D N j := by
    have hw_eq : 4 * (N : ℝ) * M N j * w N j = 1 := by
      unfold w
      have hN0 := N_pos hN
      have hM0 := M_pos hN j
      field_simp
    have h1 : (1 / (N : ℝ)) * (g.re - a j) < (F N (j + 1) - D N j) * (g.re - a j) :=
      mul_lt_mul_of_pos_right hFD (by linarith)
    have h2 : (1 / (N : ℝ)) * (g.re - a j) < (g.im - D N j) * w N j := lt_of_lt_of_le h1 hlo
    have hpos : 0 < 4 * (N : ℝ) * M N j := by
      have := N_pos hN; have := M_pos hN j; positivity
    have h3 := mul_lt_mul_of_pos_left h2 hpos
    have hL : 4 * (N : ℝ) * M N j * ((1 / (N : ℝ)) * (g.re - a j)) =
        4 * M N j * (g.re - a j) := by
      have hN0 := (N_pos hN).ne'
      field_simp
    have hR : 4 * (N : ℝ) * M N j * ((g.im - D N j) * w N j) = g.im - D N j := by
      calc 4 * (N : ℝ) * M N j * ((g.im - D N j) * w N j)
          = (g.im - D N j) * (4 * (N : ℝ) * M N j * w N j) := by ring
        _ = g.im - D N j := by rw [hw_eq, mul_one]
    linarith
  -- Compare g.re - a i ≤ (N + 1) * (g.re - a j)
  have hratio : g.re - a i ≤ ((N : ℝ) + 1) * (g.re - a j) := by
    have hji : a j - a i ≤ (N : ℝ) := by
      unfold a
      have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j ≤ N)
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    nlinarith
  -- Compare 2 * (Ctop i - D i) * (N + 1) ≤ 4 * M j
  have hCD : Ctop N i - D N i < (16 * (N : ℝ) + 3) * M N i := by
    unfold Ctop
    have hM1 := M_ge_one hN i
    have hD := D_gt_neg_three hN i
    nlinarith
  have hslope_gap : 2 * (Ctop N i - D N i) * ((N : ℝ) + 1) ≤ 4 * M N j := by
    have hMstep := M_step hN hij
    have hN1 := N_ge_one hN
    have hM0 := M_pos hN i
    have hB : 2 * (16 * (N : ℝ) + 3) * ((N : ℝ) + 1) ≤ 4 * B N := by
      unfold B; nlinarith
    have h1 : 2 * (Ctop N i - D N i) * ((N : ℝ) + 1) ≤
        2 * ((16 * (N : ℝ) + 3) * M N i) * ((N : ℝ) + 1) := by nlinarith
    have h2 : 2 * ((16 * (N : ℝ) + 3) * M N i) * ((N : ℝ) + 1) ≤ 4 * (B N * M N i) := by
      nlinarith
    nlinarith
  have hCDpos : 0 ≤ Ctop N i - D N i := by
    linarith [Ctop_pos hN i, D_lt_F hN i, F_le_neg_one hN (by omega : i ≤ N)]
  have hDlt : D N i < D N j := D_lt_D hN hij
  have hup2 : g.im - D N i ≤ 4 * M N j * (g.re - a j) := by
    calc g.im - D N i ≤ 2 * (Ctop N i - D N i) * (g.re - a i) := hup'
      _ ≤ 2 * (Ctop N i - D N i) * (((N : ℝ) + 1) * (g.re - a j)) :=
          mul_le_mul_of_nonneg_left hratio (by linarith)
      _ = (2 * (Ctop N i - D N i) * ((N : ℝ) + 1)) * (g.re - a j) := by ring
      _ ≤ 4 * M N j * (g.re - a j) := mul_le_mul_of_nonneg_right hslope_gap (by linarith)
  linarith

private lemma guard_bound {N : ℕ} (hN : 1 ≤ N) {S : Finset ℂ}
    (hS : IsGuardSet (vert N) S) : N ≤ 2 * S.card := by
  classical
  have hcov : ∀ k : Fin N, ∃ g ∈ S, Sees (vert N) g (corner N k.val) := fun k =>
    hS.2 (corner N k.val) (by rw [region_eq_R hN]; exact corner_mem_R hN k.isLt)
  choose f hfS hfSee using hcov
  have hfib : ∀ g ∈ S, (Finset.univ.filter (fun k : Fin N => f k = g)).card ≤ 2 := by
    intro g _
    by_contra hgt
    have h3 : 3 ≤ (Finset.univ.filter (fun k : Fin N => f k = g)).card := by omega
    rcases Finset.two_lt_card.mp (by omega : 2 < (Finset.univ.filter (fun k : Fin N => f k = g)).card)
      with ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩
    have hf1 : Sees (vert N) g (corner N k₁.val) := by
      have := (Finset.mem_filter.mp hk₁).2; rw [← this]; exact hfSee k₁
    have hf2 : Sees (vert N) g (corner N k₂.val) := by
      have := (Finset.mem_filter.mp hk₂).2; rw [← this]; exact hfSee k₂
    have hf3 : Sees (vert N) g (corner N k₃.val) := by
      have := (Finset.mem_filter.mp hk₃).2; rw [← this]; exact hfSee k₃
    have hv12 : k₁.val ≠ k₂.val := fun h => h12 (Fin.ext h)
    have hv13 : k₁.val ≠ k₃.val := fun h => h13 (Fin.ext h)
    have hv23 : k₂.val ≠ k₃.val := fun h => h23 (Fin.ext h)
    rcases lt_or_gt_of_ne hv12 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hv13 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hv23 with h3 | h3
    · exact no_three_corners hN h1 h3 k₃.isLt hf1 hf2 hf3
    · exact no_three_corners hN h2 h3 k₂.isLt hf1 hf3 hf2
    · omega
    · exact no_three_corners hN h2 h1 k₂.isLt hf3 hf1 hf2
    · exact no_three_corners hN h1 h2 k₃.isLt hf2 hf1 hf3
    · omega
    · exact no_three_corners hN h3 h2 k₁.isLt hf2 hf3 hf1
    · exact no_three_corners hN h3 h1 k₁.isLt hf3 hf2 hf1
  calc N = (Finset.univ : Finset (Fin N)).card := by simp
    _ = ∑ g ∈ S, (Finset.univ.filter (fun k : Fin N => f k = g)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (fun k _ => hfS k)]
    _ ≤ ∑ _g ∈ S, 2 := Finset.sum_le_sum hfib
    _ = 2 * S.card := by simp [mul_comm]

/-! Witness bound: `W.card ≤ 3`. -/

private lemma top_guard_sees {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : z ∈ R N) (hy : 0 ≤ z.im) :
    Sees (vert N) ⟨X N, 0⟩ z := by
  rw [Sees, region_eq_R hN]
  rcases mem_R_iff.mp hz with ⟨sz, hsz, hx1, hx2, _, hyt⟩
  intro q hq
  rcases mem_segment_iff_t.mp hq with ⟨t, ht0, ht1, hqre, hqim⟩
  simp only at hqre hqim
  have hqim0 : 0 ≤ q.im := by nlinarith
  have hqimz : q.im ≤ z.im := by nlinarith
  have hqzre : z.re ≤ q.re := by
    have hzX : z.re ≤ X N := (R_bounds hN hz).2.1
    nlinarith
  have hqX : q.re ≤ X N := by
    have hzX : z.re ≤ X N := (R_bounds hN hz).2.1
    nlinarith
  rcases exists_slab_between (N := N) (x := q.re) sz (3 * N + 1) (by omega)
    (le_trans hx1 hqzre) (by rw [xGrid_end]; exact hqX) with ⟨s, hs1, hs2, hsx1, hsx2⟩
  refine mem_R_iff.mpr ⟨s, by omega, hsx1, hsx2, ?_, ?_⟩
  · linarith [bSlab_le_neg_one hN (by omega : s ≤ 3 * N)]
  · exact le_trans (le_trans hqimz hyt) (tSlab_mono hN hs1)

private def InBlind (N k : ℕ) (z : ℂ) : Prop :=
  a k ≤ z.re ∧ z.re < a k + w N k / 2 ∧ D N k ≤ z.im ∧ z.im < F N k

private lemma not_origin_sees_imp_blind {N : ℕ} (hN : 1 ≤ N) {z : ℂ}
    (hz : z ∈ R N) (hy : z.im < 0) (hnot : ¬ Sees (vert N) 0 z) :
    ∃ k : ℕ, k < N ∧ InBlind N k z := by
  by_contra hnone
  push Not at hnone
  apply hnot
  rw [Sees, region_eq_R hN]
  rcases mem_R_iff.mp hz with ⟨sz, hsz, hx1, hx2, hy1, _⟩
  have hzre0 : 0 ≤ z.re := le_trans (xGrid_nonneg hN sz) hx1
  intro q hq
  rcases mem_segment_iff_t.mp hq with ⟨t, ht0, ht1, hqre, hqim⟩
  simp only [Complex.zero_re, Complex.zero_im, mul_zero, zero_add] at hqre hqim
  have hqim_le0 : q.im ≤ 0 := by nlinarith
  have hqim_ge : z.im ≤ q.im := by nlinarith
  have hqre0 : 0 ≤ q.re := by nlinarith
  have hqre_le : q.re ≤ z.re := by nlinarith
  have hmod : sz % 3 = 0 ∨ sz % 3 = 1 ∨ sz % 3 = 2 := by omega
  set k := sz / 3
  rcases hmod with h | h | h
  · -- sz = 3*k, bSlab sz = F N k, every s ≤ 3*k has bSlab s ≤ F N k ≤ z.im ≤ q.im
    have hszEq : sz = 3 * k := by omega
    rw [hszEq, bSlab_3k] at hy1
    rcases exists_slab_between (N := N) (x := q.re) 0 (sz + 1) (by omega)
      (by rw [xGrid_zero]; exact hqre0) (le_trans hqre_le hx2) with ⟨s, _, hs2, hsx1, hsx2⟩
    refine mem_R_iff.mpr ⟨s, by omega, hsx1, hsx2, ?_, le_trans hqim_le0 (tSlab_pos hN s).le⟩
    have hbs : bSlab N s ≤ F N k := bSlab_le_F hN (by omega : s ≤ 3 * k)
    linarith
  · -- sz = 3*k + 1 (tooth k)
    have hszEq : sz = 3 * k + 1 := by omega
    have hk : k < N := by omega
    rw [hszEq, xGrid_3k_add_1] at hx1
    rw [hszEq, show 3 * k + 1 + 1 = 3 * k + 2 by omega, xGrid_3k_add_2] at hx2
    rw [hszEq, bSlab_3k_add_1] at hy1
    by_cases hyF : F N k ≤ z.im
    · rcases exists_slab_between (N := N) (x := q.re) 0 (3 * k + 2) (by omega)
        (by rw [xGrid_zero]; exact hqre0)
        (by rw [xGrid_3k_add_2]; exact le_trans hqre_le hx2) with ⟨s, _, hs2, hsx1, hsx2⟩
      refine mem_R_iff.mpr ⟨s, by omega, hsx1, hsx2, ?_, le_trans hqim_le0 (tSlab_pos hN s).le⟩
      by_cases hsTooth : s = 3 * k + 1
      · subst hsTooth; rw [bSlab_3k_add_1]; linarith [D_lt_F hN k]
      · exact le_trans (bSlab_le_F hN (by omega : s ≤ 3 * k)) (by linarith)
    · push Not at hyF
      have hnb := hnone k hk
      unfold InBlind at hnb
      have hgeHalf : a k + w N k / 2 ≤ z.re := by
        by_contra hlt; push Not at hlt
        exact hnb ⟨hx1, hlt, hy1, hyF⟩
      by_cases hqa : a k ≤ q.re
      · refine mem_R_iff.mpr ⟨3 * k + 1, by omega, ?_, ?_, ?_, ?_⟩
        · rw [xGrid_3k_add_1]; exact hqa
        · rw [xGrid_3k_add_2]; exact le_trans hqre_le hx2
        · rw [bSlab_3k_add_1]; linarith
        · exact le_trans hqim_le0 (tSlab_pos hN (3 * k + 1)).le
      · push Not at hqa
        -- q.re < a k, so t * z.re < a k, and since z.re ≥ a k + w k / 2 and z.im ≥ D k, q.im > F k!
        rcases exists_slab_between (N := N) (x := q.re) 0 (3 * k + 1) (by omega)
          (by rw [xGrid_zero]; exact hqre0)
          (by rw [xGrid_3k_add_1]; exact hqa.le) with ⟨s, _, hs2, hsx1, hsx2⟩
        refine mem_R_iff.mpr ⟨s, by omega, hsx1, hsx2, ?_, le_trans hqim_le0 (tSlab_pos hN s).le⟩
        have hbs : bSlab N s ≤ F N k := bSlab_le_F hN (by omega : s ≤ 3 * k)
        have hFneg : F N k ≤ -1 := F_le_neg_one hN hk.le
        have haN : a k ≤ (N : ℝ) := by
          unfold a; exact_mod_cast (by omega : k + 1 ≤ N)
        have heps_bound : a k * eps N k < (z.re - a k) * (-F N k) := by
          have h1 : a k * eps N k ≤ (N : ℝ) * (w N k / (4 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right haN (eps_pos hN k).le
          have hN0 := (N_pos hN).ne'
          have h2 : (N : ℝ) * (w N k / (4 * (N : ℝ))) = w N k / 4 := by field_simp
          have hw0 := w_pos hN k
          nlinarith
        have hkey : z.re * F N k < a k * z.im := by
          unfold D at hy1
          have hapos : 0 < a k := by unfold a; positivity
          nlinarith
        have hqim_gt : F N k < q.im := by
          have hzpos : 0 < z.re := by unfold a at hx1; linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
          -- q.im = t * z.im, t * z.re = q.re < a k, z.im < 0 => t * z.im * z.re > a k * z.im > z.re * F N k
          nlinarith
        linarith
  · -- sz = 3*k + 2, bSlab sz = F N (k + 1)
    have hszEq : sz = 3 * k + 2 := by omega
    rw [hszEq, bSlab_3k_add_2] at hy1
    rcases exists_slab_between (N := N) (x := q.re) 0 (sz + 1) (by omega)
      (by rw [xGrid_zero]; exact hqre0) (le_trans hqre_le hx2) with ⟨s, _, hs2, hsx1, hsx2⟩
    refine mem_R_iff.mpr ⟨s, by omega, hsx1, hsx2, ?_, le_trans hqim_le0 (tSlab_pos hN s).le⟩
    have hbs : bSlab N s ≤ F N (k + 1) := bSlab_le_F hN (by omega : s ≤ 3 * (k + 1))
    linarith

private lemma blind_ray_stays_in_R {N i : ℕ} (hN : 1 ≤ N) (hi : i < N) {u : ℂ}
    (hu : InBlind N i u) {xq : ℝ} (hxu : u.re ≤ xq) (hxX : xq ≤ X N) :
    Sees (vert N) u ⟨xq, u.im + slope N i * (xq - u.re)⟩ := by
  rw [Sees, region_eq_R hN]
  rcases hu with ⟨hua, huhalf, huD, huF⟩
  intro q hq
  rcases mem_segment_iff_t.mp hq with ⟨t, ht0, ht1, hqre, hqim⟩
  simp only at hqre hqim
  have hqre_ge : u.re ≤ q.re := by nlinarith
  have hqre_le : q.re ≤ xq := by nlinarith
  have hqim_eq : q.im = u.im + slope N i * (q.re - u.re) := by rw [hqim, hqre]; ring
  have hslope_pos : 0 < slope N i := by
    unfold slope; have := N_pos hN; have := M_pos hN i; positivity
  have hqim_ge_D : D N i ≤ q.im := by rw [hqim_eq]; nlinarith
  have hclear : 0 ≤ u.im + slope N i * (c N i - u.re) := by
    have hcw : w N i / 2 < c N i - u.re := by unfold c; linarith
    have hprod : slope N i * (w N i / 2) = 3 := by
      unfold slope w
      have hN0 := (N_pos hN).ne'
      have hM0 := (M_pos hN i).ne'
      field_simp; ring
    have hD3 := D_gt_neg_three hN i
    nlinarith
  have hbelow_Ci : u.im + slope N i * (d i - u.re) ≤ Ctop N i := by
    have hda : d i - u.re ≤ 1 / 2 := by unfold d a at *; linarith
    have hFneg : u.im < 0 := by linarith [F_le_neg_one hN hi.le]
    have hC : slope N i * (1 / 2) ≤ Ctop N i := by
      unfold slope Ctop
      have := N_pos hN; have := M_pos hN i; nlinarith
    nlinarith
  have hbelow_Ci1 : u.im + slope N i * (X N - u.re) ≤ Ctop N (i + 1) := by
    have hXa : X N - u.re ≤ (N : ℝ) := by
      unfold X a at *
      have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      linarith
    have hFneg : u.im < 0 := by linarith [F_le_neg_one hN hi.le]
    have hC : slope N i * (N : ℝ) ≤ Ctop N (i + 1) := by
      unfold slope Ctop
      rw [M_succ]
      unfold B
      have hN1 := N_ge_one hN
      have hM0 := M_pos hN i
      have hNM := mul_pos (N_pos hN) hM0
      have hB : 24 * (N : ℝ) ≤ 16 * (10 * ((N : ℝ) + 1) ^ 2) := by nlinarith
      nlinarith
    nlinarith
  by_cases hqc : q.re ≤ c N i
  · refine mem_R_iff.mpr ⟨3 * i + 1, by omega, ?_, ?_, ?_, ?_⟩
    · rw [xGrid_3k_add_1]; linarith
    · rw [xGrid_3k_add_2]; exact hqc
    · rw [bSlab_3k_add_1]; exact hqim_ge_D
    · rw [tSlab_3k_add_1, hqim_eq]
      have : q.re ≤ d i := le_trans hqc (c_lt_d hN i).le
      nlinarith
  · push Not at hqc
    by_cases hqd : q.re ≤ d i
    · refine mem_R_iff.mpr ⟨3 * i + 2, by omega, ?_, ?_, ?_, ?_⟩
      · rw [xGrid_3k_add_2]; exact hqc.le
      · rw [xGrid_3k_add_3]; exact hqd
      · rw [bSlab_3k_add_2, hqim_eq]
        have : 0 ≤ u.im + slope N i * (q.re - u.re) := by nlinarith
        linarith [F_le_neg_one hN (by omega : i + 1 ≤ N)]
      · rw [tSlab_3k_add_2, hqim_eq]; nlinarith
    · push Not at hqd
      rcases exists_slab_between (N := N) (x := q.re) (3 * i + 3) (3 * N + 1) (by omega)
        (by rw [xGrid_3k_add_3]; exact hqd.le)
        (by rw [xGrid_end]; exact le_trans hqre_le hxX) with ⟨s, hs1, hs2, hsx1, hsx2⟩
      refine mem_R_iff.mpr ⟨s, by omega, hsx1, hsx2, ?_, ?_⟩
      · rw [hqim_eq]
        have : 0 ≤ u.im + slope N i * (q.re - u.re) := by nlinarith
        linarith [bSlab_le_neg_one hN (by omega : s ≤ 3 * N)]
      · rw [hqim_eq]
        have htop : Ctop N (i + 1) ≤ tSlab N s := by
          rw [← tSlab_3k N (i + 1)]; exact tSlab_mono hN (by omega : 3 * (i + 1) ≤ s)
        have : q.re ≤ X N := le_trans hqre_le hxX
        nlinarith

private lemma blind_pair_meet {N i j : ℕ} (hN : 1 ≤ N) (hi : i < N) (hj : j < N)
    {u v : ℂ} (hu : InBlind N i u) (hv : InBlind N j v) :
    ∃ q : ℂ, Sees (vert N) u q ∧ Sees (vert N) v q := by
  wlog hij : i ≤ j generalizing i j u v
  · rcases this hj hi hv hu (by omega) with ⟨q, h1, h2⟩
    exact ⟨q, h2, h1⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · -- Same tooth: both lie in convex slabRect (3*i+1)
    refine ⟨v, ?_, ?_⟩
    · rw [Sees, region_eq_R hN]
      intro q hq
      rcases mem_segment_iff_t.mp hq with ⟨t, ht0, ht1, hqre, hqim⟩
      refine mem_R_iff.mpr ⟨3 * i + 1, by omega, ?_, ?_, ?_, ?_⟩
      · rw [xGrid_3k_add_1]; nlinarith [hu.1, hv.1]
      · rw [xGrid_3k_add_2]
        have hu' : u.re ≤ c N i := by unfold c; linarith [hu.2.1, w_pos hN i]
        have hv' : v.re ≤ c N i := by unfold c; linarith [hv.2.1, w_pos hN i]
        nlinarith
      · rw [bSlab_3k_add_1]; nlinarith [hu.2.2.1, hv.2.2.1]
      · rw [tSlab_3k_add_1]
        have hu' : u.im ≤ Ctop N i := by linarith [hu.2.2.2, F_le_neg_one hN hi.le, Ctop_pos hN i]
        have hv' : v.im ≤ Ctop N i := by linarith [hv.2.2.2, F_le_neg_one hN hi.le, Ctop_pos hN i]
        nlinarith
    · rw [Sees, region_eq_R hN, segment_same]
      intro q hq; rw [mem_singleton_iff.mp hq]
      refine mem_R_iff.mpr ⟨3 * i + 1, by omega, ?_, ?_, ?_, ?_⟩
      · rw [xGrid_3k_add_1]; exact hv.1
      · rw [xGrid_3k_add_2]; unfold c; linarith [hv.2.1, w_pos hN i]
      · rw [bSlab_3k_add_1]; exact hv.2.2.1
      · rw [tSlab_3k_add_1]; linarith [hv.2.2.2, F_le_neg_one hN hi.le, Ctop_pos hN i]
  · -- Strict i < j: intersect slope i ray from u and slope j ray from v
    have hsi_pos : 0 < slope N i := by unfold slope; have := N_pos hN; have := M_pos hN i; positivity
    have hdiff_pos : 0 < slope N j - slope N i := by
      unfold slope
      have hMs := M_step hN hlt
      have hB := B_ge hN
      have h1 := N_pos hN; have h2 := M_pos hN i
      nlinarith [mul_pos h1 h2]
    have hu_lt_v : c N i < v.re := by
      have h1 : c N i < a (i + 1) := lt_trans (c_lt_d hN i) (d_lt_a_succ i)
      have h2 : a (i + 1) ≤ a j := by unfold a; exact_mod_cast (by omega : i + 1 + 1 ≤ j + 1)
      linarith [hv.1]
    have hclear_u : 0 ≤ u.im + slope N i * (c N i - u.re) := by
      have hcw : w N i / 2 < c N i - u.re := by unfold c; linarith [hu.2.1]
      have hprod : slope N i * (w N i / 2) = 3 := by
        unfold slope w; have := (N_pos hN).ne'; have := (M_pos hN i).ne'; field_simp; ring
      nlinarith [hu.2.2.1, D_gt_neg_three hN i]
    have hhu_v : 0 < u.im + slope N i * (v.re - u.re) := by nlinarith
    have hv_neg : v.im < 0 := by linarith [hv.2.2.2, F_le_neg_one hN hj.le]
    set delta := (u.im + slope N i * (v.re - u.re)) - v.im
    have hdelta_pos : 0 < delta := by dsimp only [delta]; linarith
    set xq := v.re + delta / (slope N j - slope N i)
    have hxv_lt_xq : v.re < xq := by
      have : 0 < delta / (slope N j - slope N i) := div_pos hdelta_pos hdiff_pos
      dsimp only [xq]; linarith
    have hxu_lt_xq : u.re < xq := by
      have : u.re < c N i := by unfold c; linarith [hu.2.1, w_pos hN i]
      linarith
    have hxq_le_X : xq ≤ X N := by
      have hvu : v.re - u.re ≤ (N : ℝ) := by
        have hv1 : v.re ≤ (N : ℝ) + 1 / 4 := by
          have : a j ≤ (N : ℝ) := by unfold a; exact_mod_cast (by omega : j + 1 ≤ N)
          linarith [hv.2.1, w_le_quarter hN j]
        have hu1 : 1 ≤ u.re := by
          have := hu.1; unfold a at this; linarith [show (0 : ℝ) ≤ (i : ℝ) from Nat.cast_nonneg i]
        linarith
      have hdelta_le : delta ≤ slope N i * (N : ℝ) + 3 := by
        have hu_neg : u.im < 0 := by linarith [hu.2.2.2, F_le_neg_one hN hi.le]
        have hvD : -3 < v.im := lt_of_lt_of_le (D_gt_neg_three hN j) hv.2.2.1
        nlinarith
      have hstep : delta / (slope N j - slope N i) ≤ 1 / 2 := by
        rw [div_le_iff₀ hdiff_pos]
        have hMs := M_step hN hlt
        have hN1 := N_ge_one hN
        have hM0 := M_pos hN i
        have hM1 := M_ge_one hN i
        have hNM1 : 1 ≤ (N : ℝ) * M N i := by nlinarith
        have hB : 24 * (N : ℝ) + 3 ≤ 12 * (B N - 1) := by unfold B; nlinarith
        have h2 : 24 * (N : ℝ) * M N i * (N : ℝ) + 3 ≤
            12 * (N : ℝ) * (B N * M N i - M N i) := by
          have hstep1 : (24 * (N : ℝ) + 3) * ((N : ℝ) * M N i) ≤
              12 * (B N - 1) * ((N : ℝ) * M N i) := by nlinarith
          nlinarith
        unfold slope at hdelta_le ⊢
        nlinarith
      have hv_ub : v.re ≤ (N : ℝ) + 1 / 8 := by
        have : a j ≤ (N : ℝ) := by unfold a; exact_mod_cast (by omega : j + 1 ≤ N)
        linarith [hv.2.1, w_le_quarter hN j]
      dsimp only [xq]; unfold X
      linarith
    have hyq_eq : u.im + slope N i * (xq - u.re) = v.im + slope N j * (xq - v.re) := by
      have hmul : (xq - v.re) * (slope N j - slope N i) = delta := by
        dsimp only [xq]
        rw [add_sub_cancel_left]
        exact div_mul_cancel₀ delta hdiff_pos.ne'
      dsimp only [delta] at hmul
      linarith
    refine ⟨⟨xq, u.im + slope N i * (xq - u.re)⟩,
      blind_ray_stays_in_R hN hi hu hxu_lt_xq.le hxq_le_X, ?_⟩
    rw [hyq_eq]
    exact blind_ray_stays_in_R hN hj hv hxv_lt_xq.le hxq_le_X

private lemma card_le_one_of_pairwise {W : Finset ℂ}
    (h : ∀ a ∈ W, ∀ b ∈ W, a = b) : W.card ≤ 1 := by
  exact Finset.card_le_one.mpr h

private lemma witness_bound {N : ℕ} (hN : 1 ≤ N) {W : Finset ℂ}
    (hW : IsWitnessSet (vert N) W) : W.card ≤ 3 := by
  classical
  set W1 := W.filter (fun z => 0 ≤ z.im)
  set W2 := W.filter (fun z => z.im < 0 ∧ Sees (vert N) 0 z)
  set W3 := W.filter (fun z => z.im < 0 ∧ ¬ Sees (vert N) 0 z)
  have hcov : W ⊆ W1 ∪ (W2 ∪ W3) := by
    intro z hz
    by_cases hy : 0 ≤ z.im
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hy⟩)
    · push Not at hy
      by_cases hs : Sees (vert N) 0 z
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, hy, hs⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hy, hs⟩))
  have h1 : W1.card ≤ 1 := card_le_one_of_pairwise fun a ha b hb => by
    by_contra hne
    rcases Finset.mem_filter.mp ha with ⟨haW, hay⟩
    rcases Finset.mem_filter.mp hb with ⟨hbW, hby⟩
    have haR : a ∈ R N := by rw [← region_eq_R hN]; exact hW.1 haW
    have hbR : b ∈ R N := by rw [← region_eq_R hN]; exact hW.1 hbW
    have hseeA : Sees (vert N) a ⟨X N, 0⟩ := by
      rw [Sees, segment_symm]; exact top_guard_sees hN haR hay
    have hseeB : Sees (vert N) b ⟨X N, 0⟩ := by
      rw [Sees, segment_symm]; exact top_guard_sees hN hbR hby
    exact hW.2 a haW b hbW hne ⟨X N, 0⟩ ⟨hseeA, hseeB⟩
  have h2 : W2.card ≤ 1 := card_le_one_of_pairwise fun a ha b hb => by
    by_contra hne
    rcases Finset.mem_filter.mp ha with ⟨haW, _, has⟩
    rcases Finset.mem_filter.mp hb with ⟨hbW, _, hbs⟩
    have hseeA : Sees (vert N) a 0 := by rw [Sees, segment_symm]; exact has
    have hseeB : Sees (vert N) b 0 := by rw [Sees, segment_symm]; exact hbs
    exact hW.2 a haW b hbW hne 0 ⟨hseeA, hseeB⟩
  have h3 : W3.card ≤ 1 := card_le_one_of_pairwise fun a ha b hb => by
    by_contra hne
    rcases Finset.mem_filter.mp ha with ⟨haW, hay, hanot⟩
    rcases Finset.mem_filter.mp hb with ⟨hbW, hby, hbnot⟩
    have haR : a ∈ R N := by rw [← region_eq_R hN]; exact hW.1 haW
    have hbR : b ∈ R N := by rw [← region_eq_R hN]; exact hW.1 hbW
    rcases not_origin_sees_imp_blind hN haR hay hanot with ⟨i, hi, hui⟩
    rcases not_origin_sees_imp_blind hN hbR hby hbnot with ⟨j, hj, hvj⟩
    rcases blind_pair_meet hN hi hj hui hvj with ⟨q, hqa, hqb⟩
    exact hW.2 a haW b hbW hne q ⟨hqa, hqb⟩
  calc W.card ≤ (W1 ∪ (W2 ∪ W3)).card := Finset.card_le_card hcov
    _ ≤ W1.card + (W2 ∪ W3).card := Finset.card_union_le _ _
    _ ≤ W1.card + (W2.card + W3.card) := by linarith [Finset.card_union_le W2 W3]
    _ ≤ 3 := by omega

end Mo134753Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134753.main) := by
  intro hmain
  rcases hmain with ⟨C, hC⟩
  set N := 6 * C + 1
  have hN : 1 ≤ N := by omega
  rcases hC (6 * N + 4) (Mo134753Disproof.vert N)
    (Mo134753Disproof.isSimplePolygon_vert hN)
    (Mo134753Disproof.isOrthogonal_vert hN) with ⟨S, W, hS, hW, hcard⟩
  have hg := Mo134753Disproof.guard_bound hN hS
  have hw := Mo134753Disproof.witness_bound hN hW
  have hmul : C * W.card ≤ C * 3 := Nat.mul_le_mul_left C hw
  omega
