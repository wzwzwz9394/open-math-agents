import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Matrix
open scoped BigOperators Classical Matrix MatrixOrder Topology

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1

private noncomputable def adjVal {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private noncomputable def neighborCount {n : ℕ} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (i : Fin n) : ℕ :=
  (B.filter (G.Adj i)).card

private def Spectral {n : ℕ} (G : SimpleGraph (Fin n)) (p L : ℝ) : Prop :=
  ∀ z : Fin n → ℝ, (∑ i, (∑ j, (adjVal G i j - p) * z j) ^ 2) ≤ L * ∑ j, z j ^ 2

private noncomputable def localCov {n r : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n))
    (i : Fin n) (a b : Fin r) : ℝ :=
  (∑ j ∈ S, adjVal G i j * (U j a * U j b)) / p

private noncomputable def badRows {n r : ℕ} (G : SimpleGraph (Fin n)) (p t : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ a b, t < |localCov G p U Finset.univ i a b - (1 : Matrix (Fin r) (Fin r) ℝ) a b|

private theorem adj_nonneg {n} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    0 ≤ adjVal G i j := by
  unfold adjVal
  split <;> norm_num

private theorem sum_adj {n} (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (i : Fin n) :
    ∑ j ∈ B, adjVal G i j = (neighborCount G B i : ℝ) := by
  classical
  simp [adjVal, neighborCount]

private theorem centered_row {n} (G : SimpleGraph (Fin n)) (p : ℝ)
    (B : Finset (Fin n)) (i : Fin n) :
    (∑ j : Fin n, (adjVal G i j - p) * (if j ∈ B then 1 else 0)) =
      (neighborCount G B i : ℝ) - p * B.card := by
  classical
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, sum_adj, mul_comm (B.card : ℝ)]

private theorem edge_bound {n : ℕ} {G : SimpleGraph (Fin n)} {p L : ℝ}
    (h : Spectral G p (L ^ 2)) (hL : 0 ≤ L) (B : Finset (Fin n)) :
    (∑ i ∈ B, (neighborCount G B i : ℝ)) ≤ p * (B.card : ℝ) ^ 2 + L * B.card := by
  classical
  let f : Fin n → ℝ := fun i => (neighborCount G B i : ℝ) - p * B.card
  have hs : (∑ i, f i ^ 2) ≤ L ^ 2 * B.card := by
    simpa only [f, centered_row, ite_pow, one_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] using
      h (fun j => if j ∈ B then 1 else 0)
  have hsub : (∑ i ∈ B, f i ^ 2) ≤ L ^ 2 * B.card :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun i _ _ => sq_nonneg (f i))).trans hs
  have hsq : (∑ i ∈ B, f i) ^ 2 ≤ (L * B.card) ^ 2 := calc
    _ ≤ (B.card : ℝ) * ∑ i ∈ B, f i ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (B.card : ℝ) * (L ^ 2 * B.card) :=
      mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
    _ = _ := by ring
  have hlin := le_of_sq_le_sq hsq (mul_nonneg hL (Nat.cast_nonneg _))
  simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hlin
  linarith only [hlin, show (B.card : ℝ) * (p * B.card) = p * (B.card : ℝ) ^ 2 by ring]

private theorem eventual_degree (κ B : ℝ) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) → B < (n : ℝ) * p := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually (eventually_gt_atTop B))
  refine ⟨max 1 N, fun n hn p hp => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    B < (n : ℝ) ^ κ := hN n ((le_max_right _ _).trans hn)
    _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
      conv_lhs => rw [show κ = 1 + (-1 + κ) by ring, Real.rpow_add hn', Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hn'.le

private theorem sum_partition {n} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (i : Fin n) :
    neighborCount G B i + neighborCount G Bᶜ i = G.degree i := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := G.neighborFinset i) (fun j => j ∈ B)
  have hLeft : (G.neighborFinset i).filter (fun j => j ∈ B) = B.filter (G.Adj i) := by
    ext j
    simp [and_comm]
  have hRight : (G.neighborFinset i).filter (fun j => j ∉ B) = Bᶜ.filter (G.Adj i) := by
    ext j
    simp [and_comm]
  rw [hLeft, hRight, G.card_neighborFinset_eq_degree] at h
  exact h

private theorem cov_remove {n r : ℕ} {G : SimpleGraph (Fin n)} {p t : ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {B : Finset (Fin n)} {i : Fin n}
    (hn : (0 : ℝ) < n) (hp : 0 < p)
    (hNorm : ∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n)
    (hCount : (neighborCount G B i : ℝ) ≤ t * ((n : ℝ) * p))
    (a b : Fin r) :
    |localCov G p U Bᶜ i a b - localCov G p U Finset.univ i a b| ≤ (r : ℝ) * t := by
  classical
  have hab (j : Fin n) : |U j a * U j b| ≤ (r : ℝ) / n := by
    have ha : U j a ^ 2 ≤ (r : ℝ) / n :=
      (Finset.single_le_sum (fun c _ => sq_nonneg (U j c)) (Finset.mem_univ a)).trans (hNorm j)
    have hb : U j b ^ 2 ≤ (r : ℝ) / n :=
      (Finset.single_le_sum (fun c _ => sq_nonneg (U j c)) (Finset.mem_univ b)).trans (hNorm j)
    apply abs_le.mpr
    constructor <;> nlinarith only [ha, hb, sq_nonneg (U j a + U j b), sq_nonneg (U j a - U j b)]
  let f : Fin n → ℝ := fun j => adjVal G i j * (U j a * U j b)
  have hsum : (∑ j ∈ B, f j) + (∑ j ∈ Bᶜ, f j) = ∑ j, f j :=
    Finset.sum_add_sum_compl B f
  have hdiff : localCov G p U Bᶜ i a b - localCov G p U Finset.univ i a b =
      -(∑ j ∈ B, f j) / p := by
    unfold localCov
    change (∑ j ∈ Bᶜ, f j) / p - (∑ j, f j) / p = _
    rw [← hsum, add_div, neg_div]
    ring
  rw [hdiff, abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ j ∈ B, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ B, adjVal G i j * ((r : ℝ) / n) := by
      apply Finset.sum_le_sum
      intro j _
      rw [show |f j| = adjVal G i j * |U j a * U j b| by
        simp [f, abs_mul, abs_of_nonneg (adj_nonneg G i j)]]
      exact mul_le_mul_of_nonneg_left (hab j) (adj_nonneg G i j)
    _ = (neighborCount G B i : ℝ) * ((r : ℝ) / n) := by rw [← Finset.sum_mul, sum_adj]
    _ ≤ (t * ((n : ℝ) * p)) * ((r : ℝ) / n) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = (r : ℝ) * t * p := by field_simp [hn.ne'] <;> ring
-- Close the exceptional set under the large-neighbor rule.
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p L T : ℝ) (B₀ : Finset (Fin n)),
    0 ≤ p → 0 ≤ T →
    (∀ B : Finset (Fin n), (∑ i ∈ B, (neighborCount G B i : ℝ)) ≤
      p * (B.card : ℝ) ^ 2 + L * B.card) →
    p * (2 * (B₀.card : ℝ)) + L < T / 2 →
    ∃ B : Finset (Fin n), B₀ ⊆ B ∧ B.card ≤ 2 * B₀.card ∧
      ∀ i ∉ B, (neighborCount G B i : ℝ) ≤ T

-- Bound the number of rows whose local covariance has a large entry error.
def H2 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) (p t : ℝ),
    0 < (n : ℝ) → 0 < p → 0 < t →
    let D := (n : ℝ) * p
    t = D ^ (-(1 / 16) : ℝ) →
    Spectral G p (D ^ (3 / 2 : ℝ)) →
    ∀ U : Matrix (Fin n) (Fin r) ℝ, Uᵀ * U = 1 →
      (∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n) →
      ((badRows G p t U).card : ℝ) ≤ (r : ℝ) ^ 3 * n * t ^ 6

-- Select disjoint edges from a subgraph with sufficiently large minimum degree.
def H3 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)),
    S.Nonempty → (∀ i ∈ S, 2 * k ≤ neighborCount G S i) →
    ∃ e : Fin k ⊕ Fin k ↪ S,
      ∀ j, G.Adj (e (Sum.inl j)).1 (e (Sum.inr j)).1

-- Construct a positive semidefinite stress from the local covariance bounds.
-- For orthonormalized rows W, let R multiply entries by adjacency divided by p.
-- Start with X = W / 2 and write Z = W Xᵀ + X Wᵀ. For B = (R Z - Z) W,
-- update X to -B + W (Wᵀ B) / 2. The local covariance and centered spectral
-- bounds control the Frobenius norm of B. The degree bound controls the entries.
-- Sum R Z along this recursion to obtain Y with Y W = W. Bound its quadratic
-- form on the orthogonal complement using a fixed prefix and a geometric tail.
def H4 : Prop :=
  ∀ (r : ℕ) (κ : ℝ), 0 < κ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : Set.Icc (0 : ℝ) 1, (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) →
    let D := (n : ℝ) * (p : ℝ)
    let t : ℝ := D ^ (-(1 / 16) : ℝ)
    ∀ (G : SimpleGraph (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)),
      (∀ i, (G.degree i : ℝ) ≤ 2 * D) → Spectral G p (D ^ (3 / 2 : ℝ)) →
      Uᵀ * U = 1 → (∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n) →
      ((Sᶜ : Finset (Fin n)).card : ℝ) ≤ 2 * (r : ℝ) ^ 3 * n * t ^ 6 →
      (∀ i ∈ S, ∀ a b, |localCov G p U S i a b - (1 : Matrix (Fin r) (Fin r) ℝ) a b| ≤
        (1 + (r : ℝ)) * t) →
      ∃ M : Matrix S S ℝ, M.PosSemidef ∧
        (∀ i j : S, i ≠ j → ¬ G.Adj i.1 j.1 → M i j = 0) ∧
        ∀ z : S → ℝ, M *ᵥ z = 0 ↔
          ∃ a : Fin r → ℝ, z = (fun (i : S) j => U i.1 j : Matrix S (Fin r) ℝ) *ᵥ a



section

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 d κ hκ
  let r := d + 1
  let C : ℝ := 16 * ((r : ℝ) ^ 3 + 1)
  have hC : 16 ≤ C := by dsimp [C]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]
  have hCpos : 0 < C := by linarith
  obtain ⟨N₁, hN₁⟩ := eventual_degree κ (max (C ^ 16) (4 * (2 * (d : ℝ) ^ 2))) hκ
  obtain ⟨N₂, hN₂⟩ := h4 r κ hκ
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn p hp
  dsimp only
  let D : ℝ := (n : ℝ) * (p : ℝ)
  let t : ℝ := D ^ (-(1 / 16) : ℝ)
  intro G hDeg hSpec U hU hNorm
  have hn₁ := (le_max_left N₁ N₂).trans hn
  have hn₂ := (le_max_right N₁ N₂).trans hn
  have hD := hN₁ n hn₁ p hp
  have hDC : C ^ 16 < D := (le_max_left _ _).trans_lt hD
  have hDL : 4 * (2 * (d : ℝ) ^ 2) < D := (le_max_right _ _).trans_lt hD
  have hDpos : 0 < D := (pow_pos hCpos _).trans hDC
  have hnpos : (0 : ℝ) < n := by
    by_contra! h
    exact (not_le_of_gt hDpos) (mul_nonpos_of_nonpos_of_nonneg h p.2.1)
  have hppos : 0 < (p : ℝ) := by
    by_contra! h
    exact (not_le_of_gt hDpos) (mul_nonpos_of_nonneg_of_nonpos hnpos.le h)
  have ht : 0 < t := Real.rpow_pos_of_pos hDpos _
  have htC : t ≤ C⁻¹ := by
    have hle := Real.rpow_le_rpow_of_nonpos (pow_pos hCpos 16) hDC.le
      (by norm_num : (-(1 / 16) : ℝ) ≤ 0)
    change t ≤ (C ^ (16 : ℕ)) ^ (-(1 / 16) : ℝ) at hle
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le] at hle
    norm_num at hle
    simpa only [Real.rpow_neg_one] using hle
  have ht16 : t ≤ 1 / 16 := htC.trans (by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hC)
  have ht1 : t ≤ 1 := by linarith
  have t_pow_le (k : ℕ) : t ^ (k + 1) ≤ t := by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) ht.le ht1) ht.le
  have ht5 : t ^ 5 ≤ t := t_pow_le 4
  have ht6 : t ^ 6 ≤ t := t_pow_le 5
  have hCt : C * t ≤ 1 := by
    calc
      C * t ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left htC hCpos.le
      _ = 1 := mul_inv_cancel₀ hCpos.ne'
  have hSmall : 2 * (r : ℝ) ^ 3 * t ≤ 1 / 8 := by
    dsimp [C] at hCt
    nlinarith only [hCt, ht.le]
  have hLt : 2 * (r : ℝ) ^ 3 * t ^ 5 + t ^ 3 < 1 / 2 := by
    have h₅ := mul_le_mul_of_nonneg_left ht5 (show 0 ≤ 2 * (r : ℝ) ^ 3 by positivity)
    have h₃ : t ^ 3 ≤ t := t_pow_le 2
    calc
      _ ≤ 2 * (r : ℝ) ^ 3 * t + t := add_le_add h₅ h₃
      _ ≤ 1 / 8 + 1 / 16 := add_le_add hSmall ht16
      _ < _ := by norm_num
  have hSpec' : Spectral G p ((D * t ^ 4) ^ 2) := by
    have hid : (D * t ^ 4) ^ 2 = D ^ (3 / 2 : ℝ) := by
      dsimp [t]
      rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hDpos.le, ← Real.rpow_natCast D,
        ← Real.rpow_add hDpos]
      congr 1
      norm_num
    rw [hid]
    exact hSpec
  let B₀ := badRows G p t U
  have hB₀ : (B₀.card : ℝ) ≤ (r : ℝ) ^ 3 * n * t ^ 6 :=
    h2 n r G p t hnpos hppos ht rfl hSpec U hU hNorm
  have hClose : (p : ℝ) * (2 * (B₀.card : ℝ)) + D * t ^ 4 < t * D / 2 := by
    have hb := mul_le_mul_of_nonneg_left hB₀ (show 0 ≤ 2 * (p : ℝ) by positivity)
    have hc := mul_lt_mul_of_pos_left hLt (mul_pos ht hDpos)
    dsimp [D] at hc ⊢
    nlinarith only [hb, hc]
  obtain ⟨B, hContains, hBcard, hBdeg⟩ :=
    h1 n G p (D * t ^ 4) (t * D) B₀ p.2.1 (by positivity)
      (edge_bound hSpec' (by positivity)) hClose
  let S : Finset (Fin n) := Bᶜ
  have hBr : (B.card : ℝ) ≤ 2 * (r : ℝ) ^ 3 * n * t ^ 6 := by
    have hcast : (B.card : ℝ) ≤ 2 * (B₀.card : ℝ) := by exact_mod_cast hBcard
    linarith only [hcast, hB₀]
  have hBhalf : (B.card : ℝ) ≤ (n : ℝ) / 2 := by
    have hle := mul_le_mul_of_nonneg_left ht6 (show 0 ≤ 2 * (r : ℝ) ^ 3 by positivity)
    have hle' := mul_le_mul_of_nonneg_right (hle.trans hSmall) hnpos.le
    linarith only [hBr, hle', hnpos]
  have hCard : B.card + S.card = n := by
    simpa [S] using Finset.card_add_card_compl B
  have hHalf : n ≤ 2 * S.card := by
    have hb : 2 * B.card ≤ n := by exact_mod_cast (show 2 * (B.card : ℝ) ≤ n by linarith)
    omega
  have hSnonempty : S.Nonempty := by
    apply Finset.card_pos.mp
    have hnNat : 0 < n := by exact_mod_cast hnpos
    omega
  have hDegS : ∀ i ∈ S, 2 * (d * d) ≤ neighborCount G S i := by
    intro i hi
    have hiB : i ∉ B := Finset.mem_compl.mp hi
    have hsplit : (neighborCount G B i : ℝ) + (neighborCount G S i : ℝ) =
        G.degree i := by exact_mod_cast sum_partition G B i
    have htd := mul_le_mul_of_nonneg_right ht16 hDpos.le
    have hdeg := (hDeg i).1
    have hbound := hBdeg i hiB
    exact_mod_cast (show 2 * ((d : ℝ) * d) ≤ (neighborCount G S i : ℝ) by
      linarith only [hDL, hsplit, htd, hdeg, hbound, hDpos.le])
  obtain ⟨e, he⟩ := h3 n (d * d) G S hSnonempty hDegS
  have hLocal : ∀ i ∈ S, ∀ a b,
      |localCov G p U S i a b - (1 : Matrix (Fin r) (Fin r) ℝ) a b| ≤ (1 + (r : ℝ)) * t := by
    intro i hi a b
    have hiB : i ∉ B := Finset.mem_compl.mp hi
    have hi₀ : i ∉ B₀ := fun h => hiB (hContains h)
    have hierr : |localCov G p U Finset.univ i a b - (1 : Matrix (Fin r) (Fin r) ℝ) a b| ≤ t := by
      apply le_of_not_gt
      intro hab
      apply hi₀
      simp only [B₀, badRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨a, b, hab⟩
    have hchange := cov_remove hnpos hppos hNorm (hBdeg i hiB) a b
    calc
      _ = |(localCov G p U S i a b - localCov G p U Finset.univ i a b) +
        (localCov G p U Finset.univ i a b - (1 : Matrix (Fin r) (Fin r) ℝ) a b)| := by
          congr 1
          ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hchange, hierr])
  have hSc : ((Sᶜ : Finset (Fin n)).card : ℝ) ≤ 2 * (r : ℝ) ^ 3 * n * t ^ 6 := by
    simpa [S] using hBr
  obtain ⟨M, hM, hOff, hKer⟩ :=
    hN₂ n hn₂ p hp G U S (fun i => (hDeg i).2) hSpec hU hNorm hSc hLocal
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  let equiv : (Fin d × Fin d) ≃ Fin (d * d) := finProdFinEquiv
  let e' := (Equiv.sumCongr equiv equiv).toEmbedding.trans e
  have hGram : M = Aᵀ * A := by
    rw [hA, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨S, e', A, hHalf, fun j => he (equiv j), ?_, ?_⟩
  · rw [← hGram]
    exact hOff
  · intro z
    have hNull : (Aᵀ * A) *ᵥ z = 0 ↔ A *ᵥ z = 0 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.conjTranspose_mul_self_mulVec_eq_zero A z
    rw [← hNull, ← hGram]
    exact hKer z

end

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
