import OMAStatements.S_minc_gyires_permanent_ratio_inequality

-- Credit: @bigdegenenergy
namespace OMA.R_minc_gyires_permanent_ratio_inequality_R2

/-- The first two coordinates carry opposite signs; all others are unperturbed. -/
def H1 : Prop :=
  ∀ (m : ℕ) (t : ℝ), |t| ≤ ((m + 2 : ℕ) : ℝ)⁻¹ →
    let u : Fin (m + 2) → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
    let A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
      fun i j => ((m + 2 : ℕ) : ℝ)⁻¹ + t * u i * u j
    let c := (Nat.factorial (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)
    let rhs := c * (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
      2 * Matrix.permanent (A * A))
    4 * (Matrix.permanent A) ^ 2 ≥ rhs ∧
      (4 * (Matrix.permanent A) ^ 2 = rhs ↔ A = fun _ _ => ((m + 2 : ℕ) : ℝ)⁻¹)

/-- The open remainder: higher-dimensional matrices outside the checkerboard family. -/
def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) →
    (¬ ∃ t : ℝ, |t| ≤ ((m + 2 : ℕ) : ℝ)⁻¹ ∧
      A = fun i j => ((m + 2 : ℕ) : ℝ)⁻¹ +
        t * (if i = 0 then 1 else if i = 1 then -1 else 0) *
          (if j = 0 then 1 else if j = 1 then -1 else 0)) →
    let c := (Nat.factorial (m + 2) : ℝ) / ((m + 2 : ℕ) : ℝ) ^ (m + 2)
    let rhs := c * (Matrix.permanent (A * A.transpose) + Matrix.permanent (A.transpose * A) +
      2 * Matrix.permanent (A * A))
    4 * (Matrix.permanent A) ^ 2 ≥ rhs ∧
      (4 * (Matrix.permanent A) ^ 2 = rhs ↔ A = fun _ _ => ((m + 2 : ℕ) : ℝ)⁻¹)

lemma sum_perm_zero {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ σ : Equiv.Perm (Fin (m + 1)), f (σ 0)) = (m.factorial : ℝ) * ∑ p, f p := by
  classical
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  simp [Fintype.card_perm]
  rw [Finset.mul_sum]

/-- Expand along the two exceptional columns by choosing their distinct rows. -/
private lemma permanent_two_columns {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (r : ℝ) (h : ∀ (i : Fin (m + 2)) (j : Fin m), A i j.succ.succ = r) :
    Matrix.permanent A = (m.factorial : ℝ) * r ^ m *
      ((∑ i, A i 0) * (∑ i, A i 1) - ∑ i, A i 0 * A i 1) := by
  classical
  unfold Matrix.permanent
  rw [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type]
  simp only [Equiv.coe_toEmbedding]
  conv_lhs =>
    enter [2, p, 2, σ]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.succ_zero_eq_one,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_one]
    rw [← mul_assoc, mul_comm (A p 0 * A (Equiv.swap 0 p (σ 0).succ) 1), ← mul_assoc]
  have hinner (p : Fin (m + 2)) :
      (∑ σ : Equiv.Perm (Fin (m + 1)), r ^ m * A p 0 * A (Equiv.swap 0 p (σ 0).succ) 1) =
        r ^ m * A p 0 * ((m.factorial : ℝ) * ∑ j : Fin (m + 1), A (Equiv.swap 0 p j.succ) 1) := by
    rw [← Finset.mul_sum]
    congr 1
    exact sum_perm_zero (fun j => A (Equiv.swap 0 p j.succ) 1)
  simp_rw [hinner]
  have hex (p : Fin (m + 2)) :
      (∑ j : Fin (m + 1), A (Equiv.swap 0 p j.succ) 1) = (∑ i, A i 1) - A p 1 := by
    have hs := Equiv.sum_comp (Equiv.swap 0 p) (fun i => A i 1)
    rw [Fin.sum_univ_succ] at hs
    simp only [Equiv.swap_apply_left] at hs
    linarith
  simp_rw [hex]
  rw [show (∑ p : Fin (m + 2), r ^ m * A p 0 * ((m.factorial : ℝ) * ((∑ i, A i 1) - A p 1))) =
      ∑ p : Fin (m + 2), ((m.factorial : ℝ) * r ^ m) * (A p 0 * ((∑ i, A i 1) - A p 1)) by
    apply Finset.sum_congr rfl
    intro p _
    ring]
  simp_rw [← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- The checkerboard case is unconditional. The proof uses the quadratic
permanent formula, expressed with a positive coefficient `d` instead of `c * K`. -/
theorem checkerboard : H1 := by
  classical
  intro m t ht
  let N : ℝ := ((m + 2 : ℕ) : ℝ)
  let r : ℝ := N⁻¹
  let u : Fin (m + 2) → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  let B : ℝ → Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ := fun s i j => r + s * u i * u j
  let c : ℝ := (Nat.factorial (m + 2) : ℝ) / N ^ (m + 2)
  let d : ℝ := 2 * (m.factorial : ℝ) * r ^ m
  change |t| ≤ r at ht
  change 4 * (B t).permanent ^ 2 ≥ c * ((B t * (B t).transpose).permanent +
    ((B t).transpose * B t).permanent + 2 * (B t * B t).permanent) ∧
    (4 * (B t).permanent ^ 2 = c * ((B t * (B t).transpose).permanent +
    ((B t).transpose * B t).permanent + 2 * (B t * B t).permanent) ↔
      B t = fun _ _ => r)
  have hN : N = (m : ℝ) + 2 := by simp [N]
  have hN2 : 2 ≤ N := by
    rw [hN]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hNp : 0 < N := by linarith
  have hr : 0 < r := inv_pos.mpr hNp
  have hNr : N * r = 1 := mul_inv_cancel₀ hNp.ne'
  have h01 : (0 : Fin (m + 2)) ≠ 1 := by
    intro hh
    have hv := congrArg Fin.val hh
    simp at hv
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = -1 := by simp [u, h01.symm]
  have hut (j : Fin m) : u j.succ.succ = 0 := by
    have hne : j.succ.succ ≠ (1 : Fin (m + 2)) := by
      rw [← Fin.succ_zero_eq_one]
      exact (Fin.succ_injective _).ne (Fin.succ_ne_zero j)
    simp [u, hne]
  have hsum (f : Fin (m + 2) → ℝ) (z : ℝ) (hf : ∀ j : Fin m, f j.succ.succ = z) :
      (∑ j, f j) = f 0 + f 1 + (m : ℝ) * z := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
    simp [hf, add_assoc]
  have hB (s : ℝ) (i j : Fin (m + 2)) : B s i j = r + s * u i * u j := rfl
  have htrans : (B t).transpose = B t := by
    ext i j
    rw [Matrix.transpose_apply, hB, hB]
    ring
  have hsq : B t * B t = B (2 * t ^ 2) := by
    ext i j
    rw [Matrix.mul_apply, hsum _ (r * r), hB]
    · simp only [hB, hu0, hu1]
      have hrr : ((m : ℝ) + 2) * r * r = r := by rw [← hN, hNr, one_mul]
      linear_combination hrr
    · intro k
      simp [hB, hut]
  have hcform : c = (m.factorial : ℝ) * r ^ m * (1 - N * r ^ 2) := by
    have he : N * ((m : ℝ) + 1) * r ^ 2 = 1 - N * r ^ 2 := by
      have he' : N * r ^ 2 = r := by rw [pow_two, ← mul_assoc, hNr, one_mul]
      rw [show N * ((m : ℝ) + 1) * r ^ 2 = (N - 1) * (N * r ^ 2) by rw [hN]; ring,
        he', sub_mul, hNr, one_mul]
    calc
      c = (m.factorial : ℝ) * r ^ m * (N * ((m : ℝ) + 1) * r ^ 2) := by
        simp only [c, Nat.factorial_succ, Nat.cast_mul, div_eq_mul_inv, r,
          show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by simp, ← show ((m + 2 : ℕ) : ℝ) = N by rfl,
          pow_add]
        ring
      _ = _ := by rw [he]
  have hper (s : ℝ) : (B s).permanent = c + d * s ^ 2 := by
    have htail (i : Fin (m + 2)) (j : Fin m) : B s i j.succ.succ = r := by simp [hB, hut]
    have hcol (j : Fin (m + 2)) : (∑ i, B s i j) = 1 := by
      rw [hsum _ r]
      · simp only [hB, hu0, hu1]
        rw [hN] at hNr
        linear_combination hNr
      · intro k
        simp [hB, hut]
    have hdiag : (∑ i, B s i 0 * B s i 1) = N * r ^ 2 - 2 * s ^ 2 := by
      rw [hsum _ (r * r)]
      · simp only [hB, hu0, hu1, hN]
        ring
      · intro k
        simp [hB, hut]
    rw [permanent_two_columns (B s) r htail, hcol, hcol, hdiag, hcform]
    dsimp only [d]
    ring
  rw [htrans, hsq, hper, hper]
  have hc : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hNp _)
  have hd : 0 < d := by
    dsimp only [d]
    exact mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos hr _)
  have hrhalf : r ≤ 1 / 2 := by
    have hh := mul_le_mul_of_nonneg_right hN2 hr.le
    linarith
  have htt : t ^ 2 ≤ 1/4 := by
    have hh := ht.trans hrhalf
    rw [abs_le] at hh
    nlinarith [mul_nonneg (show 0 ≤ 1/2 - t by linarith) (show 0 ≤ 1/2 + t by linarith)]
  have hpos : 0 < 1 - 2 * t ^ 2 := by linarith
  let gap : ℝ := 8 * c * d * t ^ 2 * (1 - 2 * t ^ 2) + 4 * d ^ 2 * t ^ 4
  have hgap : 4 * (c + d * t ^ 2) ^ 2 -
    c * ((c + d * (2 * t ^ 2) ^ 2) + (c + d * (2 * t ^ 2) ^ 2) +
      2 * (c + d * (2 * t ^ 2) ^ 2)) = gap := by dsimp only [gap]; ring
  have hge : 0 ≤ gap := by dsimp only [gap]; positivity
  constructor
  · linarith
  · constructor
    · intro he
      have ht0 : t = 0 := by
        by_contra hne
        have hp : 0 < gap := by
          dsimp only [gap]
          exact add_pos_of_pos_of_nonneg
            (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hc) hd) (sq_pos_of_ne_zero hne)) hpos)
            (by positivity)
        linarith
      ext i j
      simp [hB, ht0]
    · intro he
      have h00 := congrFun (congrFun he (0 : Fin (m + 2))) (0 : Fin (m + 2))
      change B t 0 0 = r at h00
      rw [hB, hu0] at h00
      have ht0 : t = 0 := by linarith
      rw [ht0]
      ring

private lemma two_family (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∑ j, A i j = 1)
    (hc : ∀ j, ∑ i, A i j = 1) :
    ∃ t : ℝ, |t| ≤ ((2 : ℕ) : ℝ)⁻¹ ∧
      A = fun i j => ((2 : ℕ) : ℝ)⁻¹ +
        t * (if i = 0 then 1 else if i = 1 then -1 else 0) *
          (if j = 0 then 1 else if j = 1 then -1 else 0) := by
  have r0 := hr 0
  have r1 := hr 1
  have c0 := hc 0
  simp only [Fin.sum_univ_two] at r0 r1 c0
  refine ⟨A 0 0 - 1/2, ?_, ?_⟩
  · rw [abs_le]
    norm_num
    constructor <;> linarith [hn 0 0, hn 0 1]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.of_apply] <;> linarith

/-- Combine the two disjoint cases; in dimension two the row and column equations
force the checkerboard form, and in dimension one the sole entry is one. -/
theorem main : H1 → H2 → type_of% @OMA.S_minc_gyires_permanent_ratio_inequality.main := by
  classical
  intro h1 h2 n hn A hnon hrow hcol
  rcases n with _ | (_ | m)
  · omega
  · change Matrix (Fin 1) (Fin 1) ℝ at A
    let B : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    have hA : A = B := by
      ext i j
      have hj : j = 0 := Subsingleton.elim _ _
      simpa [B, hj, Fin.sum_univ_one] using hrow i
    subst A
    have hT : B.transpose = B := rfl
    have hM : B * B = B := by
      ext i j
      rw [Matrix.mul_apply]
      simp [B]
    have hp : B.permanent = 1 := Matrix.permanent_eq_elem_of_subsingleton B 0
    rw [hT, hM, hp]
    norm_num [B]
    rfl
  ·
    by_cases hf : ∃ t : ℝ, |t| ≤ ((m + 2 : ℕ) : ℝ)⁻¹ ∧
        A = fun i j => ((m + 2 : ℕ) : ℝ)⁻¹ +
          t * (if i = 0 then 1 else if i = 1 then -1 else 0) *
            (if j = 0 then 1 else if j = 1 then -1 else 0)
    · obtain ⟨t, ht, rfl⟩ := hf
      exact h1 m t ht
    · have hm : 1 ≤ m := by
        by_contra! hz
        have : m = 0 := by omega
        subst m
        exact hf (two_family A hnon hrow hcol)
      exact h2 m hm A hnon hrow hcol hf

end OMA.R_minc_gyires_permanent_ratio_inequality_R2
