import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1

-- Credit: @derek1403, @justinehler
-- Substantive reduction of two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2
-- (14 <= |supp psi| <= 15):
-- 1. Proves AGL(2, 5) affine invariance of Gowers-U2 autocorrelation energy Q(psi) and
--    proves no_two_empty_of_Q_lt: any state with Q(psi) < 49/625 must occupy at least 4
--    parallel affine lines in every direction (a, b) != (0, 0) (discharging all 3 orbits
--    with two empty parallel lines, including the 3x5 product grid of size 15, since
--    two empty parallel lines force Q(psi) >= 11/135 > 49/625).
-- 2. Splits the remaining 14 <= |supp psi| <= 15 core into three clean geometric cases:
--    * H1: |supp psi| = 14 with maxLine <= 4 (92 affine orbits);
--    * H2: |supp psi| = 14 containing a full 5-point affine line (328 affine orbits);
--    * H3: |supp psi| = 15 with no two empty parallel lines (318 affine orbits).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

private def pair (a b : ZMod 5) : F2 := fun i => if i = 0 then a else b

private lemma pair_eta (x : F2) : pair (x 0) (x 1) = x := by
  funext i; fin_cases i <;> rfl

private lemma pair_zero : pair 0 0 = (0 : F2) := by
  funext i; fin_cases i <;> rfl

private lemma pair_add (a b c d : ZMod 5) :
    pair a b + pair c d = pair (a + c) (b + d) := by
  funext i; fin_cases i <;> rfl

private def f2Equiv : F2 ≃ ZMod 5 × ZMod 5 where
  toFun v := (v 0, v 1)
  invFun p := pair p.1 p.2
  left_inv v := pair_eta v
  right_inv p := by cases p; rfl

private lemma card_F2 : Fintype.card F2 = 25 := by simp [F2]

private lemma card_univ_erase_zero : (Finset.univ.erase (0 : F2)).card = 24 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F2)), Finset.card_univ, card_F2]

private noncomputable def P2 (ψ : F2 → ℂ) : ℝ := ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2

private noncomputable def autocorr (ψ : F2 → ℂ) (u : F2) : ℝ :=
  ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2

private noncomputable def Q (ψ : F2 → ℂ) : ℝ :=
  P2 ψ ^ 2 + 2 * ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2

private lemma sum_autocorr_total (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u : F2, autocorr ψ u) = 1 := by
  unfold autocorr
  rw [Finset.sum_comm]
  calc ∑ x : F2, ∑ u : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
      = ∑ x : F2, (∑ u : F2, ‖ψ (x + u)‖ ^ 2) * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ = ∑ x : F2, 1 * ‖ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; rw [← hψ]
        exact Fintype.sum_equiv (Equiv.addLeft x)
          (fun u => ‖ψ (x + u)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl
    _ = 1 := by simp_rw [one_mul]; exact hψ

private lemma sum_autocorr_erase (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u) = 1 - P2 ψ := by
  have h := Finset.add_sum_erase Finset.univ (autocorr ψ) (Finset.mem_univ (0 : F2))
  have h0 : autocorr ψ 0 = P2 ψ := by
    unfold autocorr P2
    refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
  linarith [sum_autocorr_total ψ hψ]

private def affMap (a b c d tx ty : ZMod 5) (x : F2) : F2 :=
  pair (a * x 0 + b * x 1 + tx) (c * x 0 + d * x 1 + ty)

private lemma affMap_add_sub (a b c d tx ty : ZMod 5) (x u : F2) :
    affMap a b c d tx ty (x + u) =
      affMap a b c d tx ty x + affMap a b c d 0 0 u := by
  funext i; fin_cases i <;> simp [affMap, pair] <;> ring

private lemma affMap_lin_zero (a b c d : ZMod 5) : affMap a b c d 0 0 0 = 0 := by
  funext i; fin_cases i <;> simp [affMap, pair]

private def affEquiv (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) : F2 ≃ F2 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  refine
    { toFun := affMap a b c d tx ty
      invFun := fun y =>
        affMap (d * detInv) (-b * detInv) (-c * detInv) (a * detInv)
          (-(d * detInv * tx + (-b * detInv) * ty))
          (-((-c * detInv) * tx + a * detInv * ty)) y
      left_inv := fun x => ?_
      right_inv := fun y => ?_ }
  · have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    · change d * detInv * (a * x 0 + b * x 1 + tx) + -b * detInv * (c * x 0 + d * x 1 + ty) +
          -(d * detInv * tx + -b * detInv * ty) = x 0
      linear_combination x 0 * hinv
    · change -c * detInv * (a * x 0 + b * x 1 + tx) + a * detInv * (c * x 0 + d * x 1 + ty) +
          -(-c * detInv * tx + a * detInv * ty) = x 1
      linear_combination x 1 * hinv
  · have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    funext i; fin_cases i
    · change a * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          b * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          tx = y 0
      linear_combination (y 0 - tx) * hinv
    · change c * (d * detInv * y 0 + -b * detInv * y 1 + -(d * detInv * tx + -b * detInv * ty)) +
          d * (-c * detInv * y 0 + a * detInv * y 1 + -(-c * detInv * tx + a * detInv * ty)) +
          ty = y 1
      linear_combination (y 1 - ty) * hinv

private lemma isNormalized_comp_aff (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    IsNormalized (fun x => ψ (affMap a b c d tx ty x)) := by
  unfold IsNormalized at hψ ⊢
  rw [← hψ]
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty x)‖ ^ 2) (fun y => ‖ψ y‖ ^ 2) fun _ => rfl

private lemma P2_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    P2 (fun x => ψ (affMap a b c d tx ty x)) = P2 ψ :=
  Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => (‖ψ (affMap a b c d tx ty x)‖ ^ 2) ^ 2) (fun y => (‖ψ y‖ ^ 2) ^ 2) fun _ => rfl

private lemma autocorr_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (u : F2) :
    autocorr (fun x => ψ (affMap a b c d tx ty x)) u = autocorr ψ (affMap a b c d 0 0 u) := by
  unfold autocorr
  exact Fintype.sum_equiv (affEquiv a b c d tx ty hdet)
    (fun x => ‖ψ (affMap a b c d tx ty (x + u))‖ ^ 2 * ‖ψ (affMap a b c d tx ty x)‖ ^ 2)
    (fun y => ‖ψ (y + affMap a b c d 0 0 u)‖ ^ 2 * ‖ψ y‖ ^ 2)
    fun x => by simp only [affEquiv, Equiv.coe_fn_mk, affMap_add_sub]

private lemma Q_comp_aff (ψ : F2 → ℂ) (a b c d tx ty : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Q (fun x => ψ (affMap a b c d tx ty x)) = Q ψ := by
  have htot : (∑ u : F2, autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) =
      ∑ u : F2, autocorr ψ u ^ 2 := by
    simp_rw [autocorr_comp_aff ψ a b c d tx ty hdet]
    exact Fintype.sum_equiv (affEquiv a b c d 0 0 hdet)
      (fun u => autocorr ψ (affMap a b c d 0 0 u) ^ 2) (fun u => autocorr ψ u ^ 2) fun _ => rfl
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr (fun x => ψ (affMap a b c d tx ty x)) u ^ 2) (Finset.mem_univ (0 : F2))
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u => autocorr ψ u ^ 2) (Finset.mem_univ (0 : F2))
  have h0 : autocorr (fun x => ψ (affMap a b c d tx ty x)) 0 = autocorr ψ 0 := by
    rw [autocorr_comp_aff ψ a b c d tx ty hdet 0, affMap_lin_zero]
  unfold Q
  rw [P2_comp_aff ψ a b c d tx ty hdet]
  rw [h0] at h1
  linarith

private lemma Q_ge_of_two_empty_rows (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (h3 : (Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, ψ (pair r y) ≠ 0).card ≤ 3) :
    (49 / 625 : ℝ) ≤ Q ψ := by
  classical
  let R : ZMod 5 → ℝ := fun r => ∑ y : ZMod 5, ‖ψ (pair r y)‖ ^ 2
  let Occ := Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, ψ (pair r y) ≠ 0
  have hsumR : ∑ r ∈ Occ, R r = 1 := by
    have htot : ∑ r : ZMod 5, R r = 1 := by
      rw [← hψ, Fintype.sum_equiv f2Equiv (fun x => ‖ψ x‖ ^ 2) (fun p => ‖ψ (pair p.1 p.2)‖ ^ 2)
        (fun x => by simp [f2Equiv, pair_eta]), Fintype.sum_prod_type]
    rw [← htot]
    refine Finset.sum_subset (Finset.subset_univ Occ) fun r _ hr => ?_
    simp only [Occ, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hr
    exact Finset.sum_eq_zero fun y _ => by simp [hr y]
  have hR2 : (1 / 3 : ℝ) ≤ ∑ r : ZMod 5, R r ^ 2 := by
    have hcs : (∑ r ∈ Occ, R r) ^ 2 ≤ (Occ.card : ℝ) * ∑ r ∈ Occ, R r ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hle : ∑ r ∈ Occ, R r ^ 2 ≤ ∑ r : ZMod 5, R r ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Occ) fun _ _ _ => sq_nonneg _
    have hc3 : (Occ.card : ℝ) ≤ 3 := by exact_mod_cast h3
    have hnn : 0 ≤ ∑ r : ZMod 5, R r ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsumR, one_pow] at hcs
    nlinarith
  let H4 : Finset F2 := (Finset.univ.erase (0 : ZMod 5)).image (fun t => pair 0 t)
  have hH4_sub : H4 ⊆ Finset.univ.erase (0 : F2) := by
    intro u hu
    simp only [H4, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hu
    rcases hu with ⟨t, ht, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun h0 => ht (by have := congrFun h0 1; simpa [pair] using this),
      Finset.mem_univ _⟩
  have hH4_card : H4.card = 4 := by
    have hinj : Function.Injective (fun t : ZMod 5 => pair 0 t) := fun t1 t2 h => by
      have := congrFun h 1; simpa [pair] using this
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    decide
  have hH4_sum : ∑ u ∈ H4, autocorr ψ u = (∑ r : ZMod 5, R r ^ 2) - P2 ψ := by
    have hinj : Function.Injective (fun t : ZMod 5 => pair 0 t) := fun t1 t2 h => by
      have := congrFun h 1; simpa [pair] using this
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have htot : ∑ t : ZMod 5, autocorr ψ (pair 0 t) = ∑ r : ZMod 5, R r ^ 2 := by
      have hrew : ∀ t : ZMod 5, autocorr ψ (pair 0 t) =
          ∑ r : ZMod 5, ∑ y : ZMod 5, ‖ψ (pair r (y + t))‖ ^ 2 * ‖ψ (pair r y)‖ ^ 2 := by
        intro t; unfold autocorr
        rw [Fintype.sum_equiv f2Equiv
          (fun x => ‖ψ (x + pair 0 t)‖ ^ 2 * ‖ψ x‖ ^ 2)
          (fun p : ZMod 5 × ZMod 5 => ‖ψ (pair p.1 (p.2 + t))‖ ^ 2 * ‖ψ (pair p.1 p.2)‖ ^ 2)
          (fun x => by
            have hx : pair (x 0) (x 1) = x := pair_eta x
            have ha : x + pair 0 t = pair (x 0) (x 1 + t) := by
              conv_lhs => rw [← hx]; rw [pair_add, add_zero]
            simp only [f2Equiv, Equiv.coe_fn_mk, hx, ha]), Fintype.sum_prod_type]
      simp_rw [hrew]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      calc ∑ y : ZMod 5, ∑ t : ZMod 5, ‖ψ (pair r (y + t))‖ ^ 2 * ‖ψ (pair r y)‖ ^ 2
          = ∑ y : ZMod 5, (∑ t : ZMod 5, ‖ψ (pair r (y + t))‖ ^ 2) * ‖ψ (pair r y)‖ ^ 2 :=
            Finset.sum_congr rfl fun y _ => by rw [Finset.sum_mul]
        _ = ∑ y : ZMod 5, R r * ‖ψ (pair r y)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            exact Fintype.sum_equiv (Equiv.addLeft y)
              (fun t => ‖ψ (pair r (y + t))‖ ^ 2) (fun z => ‖ψ (pair r z)‖ ^ 2) fun _ => rfl
        _ = R r ^ 2 := by rw [← Finset.mul_sum]; ring
    have h0 : autocorr ψ (pair 0 0) = P2 ψ := by
      rw [pair_zero]; unfold autocorr P2
      refine Finset.sum_congr rfl fun x _ => by rw [add_zero]; ring
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun t => autocorr ψ (pair 0 t)) (Finset.mem_univ (0 : ZMod 5))
    linarith
  let H20 : Finset F2 := (Finset.univ.erase (0 : F2)) \ H4
  have hH20_card : H20.card = 20 := by
    rw [Finset.card_sdiff_of_subset hH4_sub, card_univ_erase_zero, hH4_card]
  have hsplit1 : ∑ u ∈ H20, autocorr ψ u + ∑ u ∈ H4, autocorr ψ u =
      ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u :=
    Finset.sum_sdiff (f := autocorr ψ) hH4_sub
  have hsplit2 : ∑ u ∈ H20, autocorr ψ u ^ 2 + ∑ u ∈ H4, autocorr ψ u ^ 2 =
      ∑ u ∈ Finset.univ.erase (0 : F2), autocorr ψ u ^ 2 :=
    Finset.sum_sdiff (f := fun u => autocorr ψ u ^ 2) hH4_sub
  have hsum20 : ∑ u ∈ H20, autocorr ψ u = 1 - ∑ r : ZMod 5, R r ^ 2 := by
    have := sum_autocorr_erase ψ hψ; linarith
  have hcs4 : (∑ u ∈ H4, autocorr ψ u) ^ 2 ≤ 4 * ∑ u ∈ H4, autocorr ψ u ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := H4) (f := autocorr ψ)
    rw [hH4_card] at h; norm_num at h ⊢; linarith
  have hcs20 : (∑ u ∈ H20, autocorr ψ u) ^ 2 ≤ 20 * ∑ u ∈ H20, autocorr ψ u ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := H20) (f := autocorr ψ)
    rw [hH20_card] at h; norm_num at h ⊢; linarith
  rw [hH4_sum] at hcs4
  rw [hsum20] at hcs20
  set S : ℝ := ∑ r : ZMod 5, R r ^ 2
  set P : ℝ := P2 ψ
  have hQlb : P ^ 2 + (S - P) ^ 2 / 2 + (1 - S) ^ 2 / 10 ≤ Q ψ := by
    unfold Q; linarith
  have halg : P ^ 2 + (S - P) ^ 2 / 2 + (1 - S) ^ 2 / 10 - 49 / 625 =
      (3 / 2 : ℝ) * (P - S / 3) ^ 2 + (13 / 30 : ℝ) * (S - 1 / 3) ^ 2 +
        (4 / 45 : ℝ) * (S - 1 / 3) + (11 / 135 - 49 / 625 : ℝ) := by ring
  have hsq1 : 0 ≤ (P - S / 3) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (S - 1 / 3) ^ 2 := sq_nonneg _
  linarith

private lemma exists_line_basis (a b : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ c d : ZMod 5, a * d - b * c ≠ 0 := by
  rcases hab with ha | hb
  · exact ⟨0, 1, by simp [ha]⟩
  · exact ⟨1, 0, by simp [hb]⟩

private lemma no_two_empty_of_Q_lt (ψ : F2 → ℂ) (hψ : IsNormalized ψ)
    (hQ : Q ψ < (49 / 625 : ℝ)) :
    ∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card := by
  classical
  intro a b hab
  by_contra hlt
  have hle3 : (Finset.univ.filter fun r : ZMod 5 =>
      ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 3 := by omega
  rcases exists_line_basis a b hab with ⟨c, d, hdet⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let detInv := (a * d - b * c)⁻¹
  let a' := d * detInv
  let b' := -b * detInv
  let c' := -c * detInv
  let d' := a * detInv
  have hdet' : a' * d' - b' * c' ≠ 0 := by
    have hmul : (a * d - b * c) * (a' * d' - b' * c') = 1 := by
      have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
      dsimp only [a', b', c', d']
      linear_combination ((a * d - b * c) * detInv + 1) * hinv
    intro h0; rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  let φ : F2 → ℂ := fun y => ψ (affMap a' b' c' d' 0 0 y)
  have hφ_norm : IsNormalized φ := isNormalized_comp_aff ψ hψ a' b' c' d' 0 0 hdet'
  have hφ_Q : Q φ = Q ψ := Q_comp_aff ψ a' b' c' d' 0 0 hdet'
  have hrow_sub : (Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, φ (pair r y) ≠ 0) ⊆
      Finset.univ.filter fun r : ZMod 5 => ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with ⟨y, hy⟩
    refine ⟨affMap a' b' c' d' 0 0 (pair r y), hy, ?_⟩
    have hinv : (a * d - b * c) * detInv = 1 := mul_inv_cancel₀ hdet
    change a * (d * detInv * r + -b * detInv * y + 0) +
      b * (-c * detInv * r + a * detInv * y + 0) = r
    linear_combination r * hinv
  have h3' : (Finset.univ.filter fun r : ZMod 5 => ∃ y : ZMod 5, φ (pair r y) ≠ 0).card ≤ 3 :=
    le_trans (Finset.card_le_card hrow_sub) hle3
  have hge := Q_ge_of_two_empty_rows φ hφ_norm h3'
  linarith

private lemma line_card_le_five (ψ : F2 → ℂ) (a b r : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 5 := by
  classical
  have hsub : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r) ⊆
      Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
  have hline : (Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r).card = 5 := by
    rcases exists_line_basis a b hab with ⟨c, d, hdet⟩
    let e := affEquiv a b c d 0 0 hdet
    have hbij : (Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r).card =
        (Finset.univ : Finset (ZMod 5)).card := by
      refine Finset.card_bij (fun x _ => (e x) 1) (fun _ _ => Finset.mem_univ _)
        (fun x1 hx1 x2 hx2 h1 => ?_) (fun t _ => ⟨e.symm (pair r t), ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        apply e.injective; funext i; fin_cases i
        · change a * x1 0 + b * x1 1 + 0 = a * x2 0 + b * x2 1 + 0; rw [hx1, hx2]
        · exact h1
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 := congrFun (e.apply_symm_apply (pair r t)) 0
        change a * (e.symm (pair r t)) 0 + b * (e.symm (pair r t)) 1 + 0 = r at h0
        simpa using h0
      · exact congrFun (e.apply_symm_apply (pair r t)) 1
    rw [hbij]; decide
  exact le_trans (Finset.card_le_card hsub) (le_of_eq hline)

open Classical in
/-- Support 14, maxLine <= 4 (92 affine orbits): full difference cover, no two empty parallel
lines in any direction, P2 < 37/325, Q < 49/625. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 14, maxLine = 5 (328 affine orbits): full difference cover, no two empty parallel
lines in any direction, P2 < 37/325, Q < 49/625, and contains a full 5-point affine line. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card = 5) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 15 (318 affine orbits): full difference cover, no two empty parallel lines in any
direction, flat across all 26 MUBs with tight 26-MUB variance < 576/25, intermediate entanglement. -/
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (25 * (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5,
        (25 * (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
          ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
            ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) - 1) ^ 2 < (576 / 25 : ℝ) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 ψ hψ h14 h15 hP2 hQ hDiff hMubFlat hVar hRlo hRhi
  have hQ' : Q ψ < (49 / 625 : ℝ) := hQ
  have hNo2 := no_two_empty_of_Q_lt ψ hψ hQ'
  by_cases hc14 : (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14
  · by_cases h5 : ∃ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card = 5
    · exact h2 ψ hψ hc14 hP2 hQ hDiff hNo2 h5
    · push Not at h5
      refine h1 ψ hψ hc14 hP2 hQ hDiff hNo2 (fun a b r hab => ?_)
      have hle5 := line_card_le_five ψ a b r hab
      have hne5 := h5 a b r hab
      omega
  · exact h3 ψ hψ (by omega) hP2 hQ hDiff hNo2 hMubFlat hVar hRlo hRhi

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1
