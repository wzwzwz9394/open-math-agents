import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma sum_sq_sub_eq {d : ℕ} (a b : Fin d → ℝ)
    (ha : ∑ i : Fin d, a i ^ 2 = 1) (hb : ∑ i : Fin d, b i ^ 2 = 1) :
    ∑ i : Fin d, (a i - b i) ^ 2 = 2 - 2 * ∑ i : Fin d, a i * b i := by
  have hexp : ∀ i : Fin d, (a i - b i) ^ 2 = a i ^ 2 + b i ^ 2 - 2 * (a i * b i) := by
    intro i; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb]
  ring

private lemma parseval_diag {n d : ℕ} {c : ℝ} (v : Fin n → Fin d → ℝ)
    (hp : ∀ w : Fin d → ℝ, ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2 = c * ∑ i : Fin d, w i ^ 2)
    (i : Fin d) :
    ∑ x : Fin n, v x i ^ 2 = c := by
  let w : Fin d → ℝ := fun k => if k = i then 1 else 0
  have h := hp w
  have hlhs : ∀ x : Fin n, ∑ k : Fin d, v x k * w k = v x i := by
    intro x
    rw [Finset.sum_eq_single i]
    · simp [w]
    · intro k _ hki
      simp [w, hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hrhs : ∑ k : Fin d, w k ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [w]
    · intro k _ hki
      simp [w, hki]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp_rw [hlhs] at h
  rw [hrhs, mul_one] at h
  exact h

private lemma parseval_off {n d : ℕ} {c : ℝ} (v : Fin n → Fin d → ℝ)
    (hp : ∀ w : Fin d → ℝ, ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2 = c * ∑ i : Fin d, w i ^ 2)
    {i j : Fin d} (hij : i ≠ j) :
    ∑ x : Fin n, v x i * v x j = 0 := by
  let wi : Fin d → ℝ := fun k => if k = i then 1 else 0
  let wj : Fin d → ℝ := fun k => if k = j then 1 else 0
  let w : Fin d → ℝ := fun k => wi k + wj k
  have h := hp w
  have hlhs : ∀ x : Fin n, ∑ k : Fin d, v x k * w k = v x i + v x j := by
    intro x
    have hsplit : ∀ k : Fin d, v x k * w k = v x k * wi k + v x k * wj k := by
      intro k; dsimp [w]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin d, v x k * wi k = v x i := by
      rw [Finset.sum_eq_single i]
      · simp [wi]
      · intro k _ hki; simp [wi, hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have h2 : ∑ k : Fin d, v x k * wj k = v x j := by
      rw [Finset.sum_eq_single j]
      · simp [wj]
      · intro k _ hkj; simp [wj, hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1, h2]
  have hrhs : ∑ k : Fin d, w k ^ 2 = 2 := by
    have hsq : ∀ k : Fin d, w k ^ 2 = wi k ^ 2 + wj k ^ 2 := by
      intro k
      dsimp [w, wi, wj]
      by_cases hki : k = i
      · subst hki
        simp [hij]
      · simp [hki]
    simp_rw [hsq, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin d, wi k ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [wi]
      · intro k _ hki; simp [wi, hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have h2 : ∑ k : Fin d, wj k ^ 2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp [wj]
      · intro k _ hkj; simp [wj, hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [h1, h2]; norm_num
  simp_rw [hlhs] at h
  rw [hrhs] at h
  have hexp : ∀ x : Fin n, (v x i + v x j) ^ 2 = v x i ^ 2 + 2 * (v x i * v x j) + v x j ^ 2 := by
    intro x; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [parseval_diag v hp i, parseval_diag v hp j] at h
  linarith

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n d q v hq hn hd hunit hdist hparseval hasym
  let u : Fin n → Fin d → ℝ := fun x i => (q : ℝ) * v x i
  have hq0 : (q : ℝ) ≠ 0 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    exact ne_of_gt hq_pos
  have hu_ip : ∀ x y : Fin n,
      ∑ i : Fin d, u x i * u y i = (q : ℝ) ^ 2 * ∑ i : Fin d, v x i * v y i := by
    intro x y
    calc
      ∑ i : Fin d, u x i * u y i
          = ∑ i : Fin d, (q : ℝ) ^ 2 * (v x i * v y i) := by
              refine Finset.sum_congr rfl ?_
              intro i _; dsimp [u]; ring
      _ = (q : ℝ) ^ 2 * ∑ i : Fin d, v x i * v y i := by rw [← Finset.mul_sum]
  have hiff_neg_q : ∀ x y : Fin n,
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ)) ↔
        (∑ i : Fin d, u x i * u y i = -(q : ℝ)) := by
    intro x y
    rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sum_sq_sub_eq
      (v x) (v y) (hunit x) (hunit y), hu_ip x y]
    constructor
    · intro h
      have h1 : ∑ i : Fin d, v x i * v y i = -(1 / (q : ℝ)) := by
        ring_nf at h ⊢
        linarith
      rw [h1]
      field_simp [hq0]
    · intro h
      have h1 : ∑ i : Fin d, v x i * v y i = -(1 / (q : ℝ)) := by
        have hmul : (q : ℝ) ^ 2 * (∑ i : Fin d, v x i * v y i) =
            (q : ℝ) ^ 2 * (-(1 / (q : ℝ))) := by
          rw [h]; field_simp [hq0]
        exact mul_left_cancel₀ (pow_ne_zero 2 hq0) hmul
      rw [h1]
      ring
  refine ⟨u, hq, hn, hd, ?_, ?_, ?_, ?_⟩
  · intro x
    calc
      ∑ i : Fin d, u x i ^ 2
          = ∑ i : Fin d, (q : ℝ) ^ 2 * v x i ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro i _; dsimp [u]; ring
      _ = (q : ℝ) ^ 2 * ∑ i : Fin d, v x i ^ 2 := by rw [← Finset.mul_sum]
      _ = (q : ℝ) ^ 2 := by rw [hunit x, mul_one]
  · intro x y hne
    rcases hdist x y hne with h1 | h2
    · left
      rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sum_sq_sub_eq
        (v x) (v y) (hunit x) (hunit y)] at h1
      rw [hu_ip x y]
      have hip : ∑ i : Fin d, v x i * v y i = 1 / (q : ℝ) ^ 2 := by
        ring_nf at h1 ⊢
        linarith
      rw [hip]
      field_simp [hq0]
    · right
      exact (hiff_neg_q x y).mp h2
  · intro i j
    have hscale : ∑ x : Fin n, u x i * u x j = (q : ℝ) ^ 2 * ∑ x : Fin n, v x i * v x j := by
      calc
        ∑ x : Fin n, u x i * u x j
            = ∑ x : Fin n, (q : ℝ) ^ 2 * (v x i * v x j) := by
                refine Finset.sum_congr rfl ?_
                intro x _; dsimp [u]; ring
        _ = (q : ℝ) ^ 2 * ∑ x : Fin n, v x i * v x j := by rw [← Finset.mul_sum]
    rw [hscale]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      have hdiag := OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.parseval_diag
        v hparseval i
      have hsq : ∑ x : Fin n, v x i * v x i = ∑ x : Fin n, v x i ^ 2 := by
        refine Finset.sum_congr rfl ?_; intro x _; ring
      rw [hsq, hdiag]
      field_simp [hq0]
    · simp only [hij, ite_false]
      rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.parseval_off
        v hparseval hij, mul_zero]
  · intro σ hσ
    apply hasym σ
    intro x y
    rw [hiff_neg_q (σ x) (σ y), hiff_neg_q x y]
    exact hσ x y
