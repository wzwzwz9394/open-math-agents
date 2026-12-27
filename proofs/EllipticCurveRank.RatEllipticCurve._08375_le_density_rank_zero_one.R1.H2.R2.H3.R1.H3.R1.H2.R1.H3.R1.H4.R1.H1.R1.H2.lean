import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1

-- Step EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1.R1.H2
-- Credit: @ebastos

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open Matrix Finset
open scoped BigOperators Classical

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2

noncomputable section

private abbrev K := AlgebraicClosure ℚ
private abbrev F := Fin 5
private abbrev Point (E : RatEllipticCurve) := (E.toWeierstrass.baseChange K).Point
private abbrev G := GL F K × GL F K

local instance baseElliptic (E : RatEllipticCurve) : (E.toWeierstrass.baseChange K).IsElliptic := by
  change (E.toWeierstrass.map (algebraMap ℚ K)).IsElliptic
  infer_instance

private def entry (p q : F) (c : ℚ) : Matrix F F ℚ :=
  single p q c - single q p c

private def base (a b : ℤ) : F → Matrix F F ℚ :=
  ![entry 0 2 1 + entry 2 4 (-a) + entry 3 4 b, entry 0 3 1 + entry 1 2 1,
    entry 0 4 1 + entry 2 3 (-1), entry 1 3 1 + entry 2 4 (-1), entry 1 4 1]

private def model (E : RatEllipticCurve) (i : F) : Matrix F F K :=
  (base E.A E.B i).map (Rat.castHom K)

private def acts (g : G) (v : F → Matrix F F K) : F → Matrix F F K :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private noncomputable def embed (E : RatEllipticCurve) : Point E → (F → K)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private def transform (g : G) (z : F → K) : F → K := z ᵥ* g.1⁻¹.1

private def detOne (g : G) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def Stabilizes (E : RatEllipticCurve) (g : G) : Prop :=
  detOne g ∧ acts g (model E) = model E

private def Sends (E : RatEllipticCurve) (g : G) (P Q : Point E) : Prop :=
  ∃ c : K, c ≠ 0 ∧ transform g (embed E P) = c • embed E Q

private def ConstantAffineCoordinate (E : RatEllipticCurve) (g : G) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∀ (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y),
    transform g (embed E (.some x y hn)) 0 = a

private noncomputable def combo (E : RatEllipticCurve) (z : F → K) : Matrix F F K :=
  ∑ i : F, z i • model E i

private lemma combo_transform (E : RatEllipticCurve) (g : G)
    (hact : acts g (model E) = model E) (z : F → K) :
    combo E (transform g z) = g.2.1 * combo E z * g.2.1ᵀ := by
  have h1 : combo E (transform g z) =
      ∑ i : F, transform g z i • ∑ j : F, g.1.1 i j • (g.2.1 * model E j * g.2.1ᵀ) := by
    unfold combo
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← congrFun hact i]
    rfl
  rw [h1]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h2 : ∀ j : F,
      (∑ i : F, (transform g z i * g.1.1 i j) • (g.2.1 * model E j * g.2.1ᵀ)) =
        z j • (g.2.1 * model E j * g.2.1ᵀ) := by
    intro j
    rw [← Finset.sum_smul]
    congr 1
    change (transform g z ᵥ* g.1.1) j = z j
    unfold transform
    rw [Matrix.vecMul_vecMul]
    have hinv : g.1⁻¹.1 * g.1.1 = 1 := g.1.inv_val
    rw [hinv, Matrix.vecMul_one]
  have h3 : ∀ j : F, z j • (g.2.1 * model E j * g.2.1ᵀ) =
      g.2.1 * (z j • model E j) * g.2.1ᵀ := by
    intro j
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  simp_rw [h2, h3]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  rfl

private lemma combo_apply (E : RatEllipticCurve) (w : F → K) :
    combo E w 0 1 = 0 ∧
    combo E w 0 2 = w 0 ∧
    combo E w 0 3 = w 1 ∧
    combo E w 0 4 = w 2 ∧
    combo E w 1 2 = w 1 ∧
    combo E w 1 3 = w 3 ∧
    combo E w 1 4 = w 4 ∧
    combo E w 2 3 = -w 2 ∧
    combo E w 2 4 = -(E.A : K) * w 0 - w 3 ∧
    combo E w 3 4 = (E.B : K) * w 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [combo, model, base, entry, Fin.sum_univ_five, Matrix.single] <;> ring

private lemma combo_embed_rank2 (E : RatEllipticCurve) (P : Point E) :
    ∃ u v : F → K, ∀ i j : F, combo E (embed E P) i j = u i * v j - v i * u j := by
  cases P with
  | zero =>
    refine ⟨![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [combo, embed, model, base, entry, Fin.sum_univ_five, Matrix.single]
  | some x y hn =>
    have heq : y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
      have h := hn.left
      simp [WeierstrassCurve.Affine.equation_iff, RatEllipticCurve.toWeierstrass] at h
      linear_combination h
    refine ⟨![1, x, 0, y, x ^ 2 + (E.A : K)], ![0, 0, 1, x, y], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [combo, embed, model, base, entry, Fin.sum_univ_five, Matrix.single]
    all_goals first | ring1 | linear_combination -heq | linear_combination heq

private lemma rank2_mul_transpose (M : Matrix F F K) (u v : F → K)
    (hM : ∀ i j : F, M i j = u i * v j - v i * u j) (g₂ : Matrix F F K) :
    ∃ u' v' : F → K, ∀ i j : F, (g₂ * M * g₂ᵀ) i j = u' i * v' j - v' i * u' j := by
  refine ⟨g₂ *ᵥ u, g₂ *ᵥ v, fun i j => ?_⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, hM]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

private lemma plucker_rank2 (A : Matrix F F K) (u v : F → K)
    (hA : ∀ i j : F, A i j = u i * v j - v i * u j) (a b c d : F) :
    A a b * A c d - A a c * A b d + A a d * A b c = 0 := by
  rw [hA a b, hA c d, hA a c, hA b d, hA a d, hA b c]
  ring

private lemma pfaffian_relations (E : RatEllipticCurve) (g : G)
    (hact : acts g (model E) = model E) (P : Point E) :
    let w := transform g (embed E P)
    (-w 0 * w 3 + w 1 ^ 2 = 0) ∧
    (-w 0 * w 4 + w 1 * w 2 = 0) ∧
    ((E.B : K) * w 0 ^ 2 + w 1 * ((E.A : K) * w 0 + w 3) - w 2 ^ 2 = 0) := by
  intro w
  obtain ⟨u, v, huv⟩ := combo_embed_rank2 E P
  obtain ⟨u', v', huv'⟩ := rank2_mul_transpose (combo E (embed E P)) u v huv g.2.1
  have hcw : ∀ i j : F, combo E w i j = u' i * v' j - v' i * u' j := by
    intro i j
    rw [combo_transform E g hact (embed E P)]
    exact huv' i j
  have hca := combo_apply E w
  refine ⟨?_, ?_, ?_⟩
  · have h := plucker_rank2 (combo E w) u' v' hcw 0 1 2 3
    rw [hca.1, hca.2.2.2.2.2.2.2.1, hca.2.1, hca.2.2.2.2.2.1, hca.2.2.1, hca.2.2.2.2.1] at h
    linear_combination h
  · have h := plucker_rank2 (combo E w) u' v' hcw 0 1 2 4
    rw [hca.1, hca.2.2.2.2.2.2.2.2.1, hca.2.1, hca.2.2.2.2.2.2.1, hca.2.2.2.1, hca.2.2.2.2.1] at h
    linear_combination h
  · have h := plucker_rank2 (combo E w) u' v' hcw 0 2 3 4
    rw [hca.2.1, hca.2.2.2.2.2.2.2.2.2, hca.2.2.1, hca.2.2.2.2.2.2.2.2.1,
        hca.2.2.2.1, hca.2.2.2.2.2.2.2.1] at h
    linear_combination h

private lemma exists_point_over_x (E : RatEllipticCurve) (x : K) :
    ∃ y : K, (E.toWeierstrass.baseChange K).Nonsingular x y ∧
      (E.toWeierstrass.baseChange K).Nonsingular x (-y) ∧
      y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) := by
  let c : K := x ^ 3 + (E.A : K) * x + (E.B : K)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
  have heq : (E.toWeierstrass.baseChange K).Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      RatEllipticCurve.toWeierstrass, map_zero, map_intCast, zero_mul, add_zero]
    linear_combination hy
  have heq' : (E.toWeierstrass.baseChange K).Equation x (-y) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      RatEllipticCurve.toWeierstrass, map_zero, map_intCast, zero_mul, add_zero]
    linear_combination hy
  exact ⟨y, WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq,
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq', hy⟩

private lemma poly4_zero_of_forall {c0 c1 c2 c3 c4 : K}
    (h : ∀ x : K, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  have hc0 : c0 = 0 := by linear_combination h0
  have hev1 : 2 * c2 + 2 * c4 = 0 := by linear_combination h1 + hm1 - 2 * h0
  have hev2 : 8 * c2 + 32 * c4 = 0 := by linear_combination h2 + hm2 - 2 * h0
  have h24c4 : 24 * c4 = 0 := by linear_combination hev2 - 4 * hev1
  have hc4 : c4 = 0 := (mul_eq_zero.mp h24c4).resolve_left (by norm_num)
  have h2c2 : 2 * c2 = 0 := by linear_combination hev1 - 2 * hc4
  have hc2 : c2 = 0 := (mul_eq_zero.mp h2c2).resolve_left (by norm_num)
  have hod1 : 2 * c1 + 2 * c3 = 0 := by linear_combination h1 - hm1
  have hod2 : 4 * c1 + 16 * c3 = 0 := by linear_combination h2 - hm2
  have h12c3 : 12 * c3 = 0 := by linear_combination hod2 - 2 * hod1
  have hc3 : c3 = 0 := (mul_eq_zero.mp h12c3).resolve_left (by norm_num)
  have h2c1 : 2 * c1 = 0 := by linear_combination hod1 - 2 * hc3
  have hc1 : c1 = 0 := (mul_eq_zero.mp h2c1).resolve_left (by norm_num)
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩

private lemma linear_y_zero (E : RatEllipticCurve) {b0 b1 : K}
    (h : ∀ x y : K, y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) → (b0 + b1 * x) * y = 0) :
    b0 = 0 ∧ b1 = 0 := by
  have hsq : ∀ x : K, (b0 + b1 * x) ^ 2 * (x ^ 3 + (E.A : K) * x + (E.B : K)) = 0 := by
    intro x
    obtain ⟨y, _, _, hy⟩ := exists_point_over_x E x
    have h0 := h x y hy
    calc (b0 + b1 * x) ^ 2 * (x ^ 3 + (E.A : K) * x + (E.B : K))
        = ((b0 + b1 * x) * y) ^ 2 := by rw [← hy]; ring
      _ = 0 := by rw [h0, zero_pow two_ne_zero]
  have hdeg5 : ∀ x : K,
      (b0 ^ 2 * (E.B : K)) +
      (b0 ^ 2 * (E.A : K) + 2 * b0 * b1 * (E.B : K)) * x +
      (2 * b0 * b1 * (E.A : K) + b1 ^ 2 * (E.B : K)) * x ^ 2 +
      (b0 ^ 2 + b1 ^ 2 * (E.A : K)) * x ^ 3 +
      (2 * b0 * b1) * x ^ 4 +
      (b1 ^ 2) * x ^ 5 = 0 := fun x => by linear_combination hsq x
  have p1 := hdeg5 1
  have pm1 := hdeg5 (-1)
  have p2 := hdeg5 2
  have pm2 := hdeg5 (-2)
  have p3 := hdeg5 3
  have pm3 := hdeg5 (-3)
  have o1 : 2 * (b0 ^ 2 * (E.A : K) + 2 * b0 * b1 * (E.B : K)) +
      2 * (b0 ^ 2 + b1 ^ 2 * (E.A : K)) + 2 * b1 ^ 2 = 0 := by linear_combination p1 - pm1
  have o2 : 4 * (b0 ^ 2 * (E.A : K) + 2 * b0 * b1 * (E.B : K)) +
      16 * (b0 ^ 2 + b1 ^ 2 * (E.A : K)) + 64 * b1 ^ 2 = 0 := by linear_combination p2 - pm2
  have o3 : 6 * (b0 ^ 2 * (E.A : K) + 2 * b0 * b1 * (E.B : K)) +
      54 * (b0 ^ 2 + b1 ^ 2 * (E.A : K)) + 486 * b1 ^ 2 = 0 := by linear_combination p3 - pm3
  have h240 : 240 * b1 ^ 2 = 0 := by linear_combination o3 - 4 * o2 + 5 * o1
  have hb1 : b1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h240).resolve_left (by norm_num))
  have hsub : ∀ x : K, b0 ^ 2 * (E.B : K) + b0 ^ 2 * (E.A : K) * x + 0 * x ^ 2 +
      b0 ^ 2 * x ^ 3 + 0 * x ^ 4 = 0 := by
    intro x
    have := hsq x
    rw [hb1] at this
    linear_combination this
  have hb0_sq : b0 ^ 2 = 0 := (poly4_zero_of_forall hsub).2.2.2.1
  exact ⟨eq_zero_of_pow_eq_zero hb0_sq, hb1⟩

private lemma embed_lin_indep (E : RatEllipticCurve) {c : F → K}
    (h : ∀ (x y : K), (E.toWeierstrass.baseChange K).Nonsingular x y →
      c 0 + c 1 * x + c 2 * y + c 3 * x ^ 2 + c 4 * (x * y) = 0) :
    c = 0 := by
  have heven : ∀ x : K, c 0 + c 1 * x + c 3 * x ^ 2 + 0 * x ^ 3 + 0 * x ^ 4 = 0 := by
    intro x
    obtain ⟨y, hn1, hn2, _⟩ := exists_point_over_x E x
    have h1 := h x y hn1
    have h2 := h x (-y) hn2
    have h2' : 2 * (c 0 + c 1 * x + c 3 * x ^ 2) = 0 := by linear_combination h1 + h2
    have h0 := (mul_eq_zero.mp h2').resolve_left (by norm_num)
    linear_combination h0
  obtain ⟨hc0, hc1, hc3, _, _⟩ := poly4_zero_of_forall heven
  have hodd : ∀ x y : K, y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) → (c 2 + c 4 * x) * y = 0 := by
    intro x y hy
    have heq : (E.toWeierstrass.baseChange K).Equation x y := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
        RatEllipticCurve.toWeierstrass, map_zero, map_intCast, zero_mul, add_zero]
      linear_combination hy
    have h1 := h x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq)
    linear_combination h1 - hc0 - x * hc1 - x ^ 2 * hc3
  obtain ⟨hc2, hc4⟩ := linear_y_zero E hodd
  ext i
  fin_cases i <;> assumption

private lemma det_of_block_diag (H : Matrix F F K)
    (h0 : ∀ j : F, j ≠ 0 → H 0 j = 0)
    (h1 : ∀ j : F, j ≠ 1 → H 1 j = 0)
    (h4 : ∀ j : F, j ≠ 4 → H 4 j = 0)
    (h23 : H 2 3 = 0) :
    H.det = H 0 0 * H 1 1 * H 2 2 * H 3 3 * H 4 4 := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  have hother : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm F)), σ ≠ 1 →
      ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i : F, Hᵀ (σ i) i = 0 := by
    intro σ _ hne
    have hprod0 : (∏ i : F, H i (σ i)) = 0 := by
      by_cases s0 : σ 0 ≠ 0
      · exact Finset.prod_eq_zero (Finset.mem_univ 0) (h0 (σ 0) s0)
      · push Not at s0
        by_cases s1 : σ 1 ≠ 1
        · exact Finset.prod_eq_zero (Finset.mem_univ 1) (h1 (σ 1) s1)
        · push Not at s1
          by_cases s4 : σ 4 ≠ 4
          · exact Finset.prod_eq_zero (Finset.mem_univ 4) (h4 (σ 4) s4)
          · push Not at s4
            have h2_cases : σ 2 = 2 ∨ σ 2 = 3 := by
              have hne0 : σ 2 ≠ 0 := fun h => absurd (σ.injective (h.trans s0.symm)) (by decide)
              have hne1 : σ 2 ≠ 1 := fun h => absurd (σ.injective (h.trans s1.symm)) (by decide)
              have hne4 : σ 2 ≠ 4 := fun h => absurd (σ.injective (h.trans s4.symm)) (by decide)
              generalize hk : σ 2 = k at hne0 hne1 hne4 ⊢
              fin_cases k
              · exact (hne0 rfl).elim
              · exact (hne1 rfl).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact (hne4 rfl).elim
            rcases h2_cases with s2 | s2
            · have s3 : σ 3 = 3 := by
                have hne0 : σ 3 ≠ 0 := fun h => absurd (σ.injective (h.trans s0.symm)) (by decide)
                have hne1 : σ 3 ≠ 1 := fun h => absurd (σ.injective (h.trans s1.symm)) (by decide)
                have hne2 : σ 3 ≠ 2 := fun h => absurd (σ.injective (h.trans s2.symm)) (by decide)
                have hne4 : σ 3 ≠ 4 := fun h => absurd (σ.injective (h.trans s4.symm)) (by decide)
                generalize hk : σ 3 = k at hne0 hne1 hne2 hne4 ⊢
                fin_cases k
                · exact (hne0 rfl).elim
                · exact (hne1 rfl).elim
                · exact (hne2 rfl).elim
                · rfl
                · exact (hne4 rfl).elim
              exfalso
              apply hne
              ext i
              fin_cases i <;> simp [s0, s1, s2, s3, s4]
            · exact Finset.prod_eq_zero (Finset.mem_univ 2) (by rw [s2]; exact h23)
    have hprod0' : (∏ i : F, Hᵀ (σ i) i) = 0 := hprod0
    rw [hprod0', mul_zero]
  rw [Finset.sum_eq_single 1 hother (fun h => (h (Finset.mem_univ 1)).elim)]
  simp [Fin.prod_univ_five]

private lemma fin5_embed_vecMul (M : Matrix F F K) (x y : K) (j : F) :
    ((![1, x, y, x ^ 2, x * y] : F → K) ᵥ* M) j =
      M 0 j + M 1 j * x + M 2 j * y + M 3 j * x ^ 2 + M 4 j * (x * y) := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, mul_comm]

private lemma g1_inv_diag (E : RatEllipticCurve) (g : G)
    (hact : acts g (model E) = model E)
    (h0 : Sends E g 0 0) (hconst : ConstantAffineCoordinate E g) :
    ∃ a u : K, a ≠ 0 ∧ u ≠ 0 ∧
      g.1⁻¹.1 = Matrix.diagonal ![a, a * u ^ 2, a * u ^ 3, a * u ^ 4, a * u ^ 5] := by
  let M : Matrix F F K := g.1⁻¹.1
  obtain ⟨c0, hc0_ne, hc0_eq⟩ := h0
  have hrow4 : M 4 0 = 0 ∧ M 4 1 = 0 ∧ M 4 2 = 0 ∧ M 4 3 = 0 ∧ M 4 4 = c0 := by
    have heval : ∀ j : F, M 4 j = (c0 • embed E .zero) j := by
      intro j
      have hj := congrFun hc0_eq j
      change (embed E .zero ᵥ* M) j = _ at hj
      simpa [embed, Matrix.vecMul, dotProduct, Fin.sum_univ_five] using hj
    exact ⟨by simpa [embed] using heval 0, by simpa [embed] using heval 1,
      by simpa [embed] using heval 2, by simpa [embed] using heval 3,
      by simpa [embed] using heval 4⟩
  obtain ⟨a, ha_ne, haconst⟩ := hconst
  have hcoord : ∀ (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y) (j : F),
      transform g (embed E (.some x y hn)) j =
        M 0 j + M 1 j * x + M 2 j * y + M 3 j * x ^ 2 + M 4 j * (x * y) := by
    intro x y hn j
    exact fin5_embed_vecMul M x y j
  have hcol0 : M 0 0 = a ∧ M 1 0 = 0 ∧ M 2 0 = 0 ∧ M 3 0 = 0 ∧ M 4 0 = 0 := by
    have hlin := embed_lin_indep E (c := ![M 0 0 - a, M 1 0, M 2 0, M 3 0, M 4 0]) fun x y hn => by
      have h1 := haconst x y hn
      rw [hcoord x y hn 0] at h1
      change (M 0 0 - a) + M 1 0 * x + M 2 0 * y + M 3 0 * x ^ 2 + M 4 0 * (x * y) = 0
      linear_combination h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := congrFun hlin 0; simp at this; linear_combination this
    · have := congrFun hlin 1; simpa using this
    · have := congrFun hlin 2; simpa using this
    · have := congrFun hlin 3; simpa using this
    · have := congrFun hlin 4; simpa using this
  -- Step A: Pfaffian pf4 (-w0*w3 + w1^2 = 0) gives M 3 1 = 0 and M 2 1 = 0
  have hpf4_xy : ∀ (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y),
      (M 0 1 + M 1 1 * x + M 2 1 * y + M 3 1 * x ^ 2) ^ 2 =
        a * (M 0 3 + M 1 3 * x + M 2 3 * y + M 3 3 * x ^ 2) := by
    intro x y hn
    have hpf := (pfaffian_relations E g hact (.some x y hn)).1
    have hw0 := haconst x y hn
    have hw1 := hcoord x y hn 1
    have hw3 := hcoord x y hn 3
    rw [hrow4.2.1, zero_mul, add_zero] at hw1
    rw [hrow4.2.2.2.1, zero_mul, add_zero] at hw3
    change -transform g (embed E (.some x y hn)) 0 * transform g (embed E (.some x y hn)) 3 +
        transform g (embed E (.some x y hn)) 1 ^ 2 = 0 at hpf
    rw [hw0, hw1, hw3] at hpf
    linear_combination hpf
  have hM31_21 : M 3 1 = 0 ∧ M 2 1 = 0 := by
    have hpoly : ∀ x : K,
        (M 0 1 ^ 2 + M 2 1 ^ 2 * (E.B : K) - a * M 0 3) +
        (2 * M 0 1 * M 1 1 + M 2 1 ^ 2 * (E.A : K) - a * M 1 3) * x +
        (M 1 1 ^ 2 + 2 * M 0 1 * M 3 1 - a * M 3 3) * x ^ 2 +
        (2 * M 1 1 * M 3 1 + M 2 1 ^ 2) * x ^ 3 +
        (M 3 1 ^ 2) * x ^ 4 = 0 := by
      intro x
      obtain ⟨y, hn1, hn2, hy⟩ := exists_point_over_x E x
      have h1 := hpf4_xy x y hn1
      have h2 := hpf4_xy x (-y) hn2
      have hsum : 2 * ((M 0 1 ^ 2 + M 2 1 ^ 2 * (E.B : K) - a * M 0 3) +
          (2 * M 0 1 * M 1 1 + M 2 1 ^ 2 * (E.A : K) - a * M 1 3) * x +
          (M 1 1 ^ 2 + 2 * M 0 1 * M 3 1 - a * M 3 3) * x ^ 2 +
          (2 * M 1 1 * M 3 1 + M 2 1 ^ 2) * x ^ 3 +
          (M 3 1 ^ 2) * x ^ 4) = 0 := by
        linear_combination h1 + h2 - 2 * M 2 1 ^ 2 * hy
      exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
    have hcoeff := poly4_zero_of_forall hpoly
    have h31 : M 3 1 = 0 := eq_zero_of_pow_eq_zero hcoeff.2.2.2.2
    have h21_sq : M 2 1 ^ 2 = 0 := by linear_combination hcoeff.2.2.2.1 - 2 * M 1 1 * h31
    exact ⟨h31, eq_zero_of_pow_eq_zero h21_sq⟩
  -- Step B: M 1 1 ≠ 0 (otherwise col 1 is a multiple of col 0, contradicting invertibility of M)
  have hM11_ne : M 1 1 ≠ 0 := by
    intro h11
    have hcol1_dep : M *ᵥ ![-M 0 1, a, 0, 0, 0] = 0 := by
      ext i
      have hdot : (M *ᵥ ![-M 0 1, a, 0, 0, 0]) i =
          M i 0 * (-M 0 1) + M i 1 * a := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      rw [hdot, Pi.zero_apply]
      fin_cases i
      · change M 0 0 * (-M 0 1) + M 0 1 * a = 0; rw [hcol0.1]; ring
      · change M 1 0 * (-M 0 1) + M 1 1 * a = 0; rw [hcol0.2.1, h11]; ring
      · change M 2 0 * (-M 0 1) + M 2 1 * a = 0; rw [hcol0.2.2.1, hM31_21.2]; ring
      · change M 3 0 * (-M 0 1) + M 3 1 * a = 0; rw [hcol0.2.2.2.1, hM31_21.1]; ring
      · change M 4 0 * (-M 0 1) + M 4 1 * a = 0; rw [hcol0.2.2.2.2, hrow4.2.1]; ring
    have hinv_v : ![-M 0 1, a, 0, 0, 0] = 0 := by
      have h1 : g.1.1 *ᵥ (M *ᵥ ![-M 0 1, a, 0, 0, 0]) = 0 := by rw [hcol1_dep, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec] at h1
      have hmul : g.1.1 * M = 1 := g.1.val_inv
      rw [hmul, Matrix.one_mulVec] at h1
      exact h1
    have ha0 := congrFun hinv_v 1
    simp at ha0
    exact ha_ne ha0
  -- Step C: Pfaffian pf1 + pf4 gives a * w2^2 = w1^3 + a^2 * A * w1 + a^3 * B
  have hweier_xy : ∀ (x y : K) (hn : (E.toWeierstrass.baseChange K).Nonsingular x y),
      a * (M 0 2 + M 1 2 * x + M 2 2 * y + M 3 2 * x ^ 2) ^ 2 =
        (M 0 1 + M 1 1 * x) ^ 3 + a ^ 2 * (E.A : K) * (M 0 1 + M 1 1 * x) + a ^ 3 * (E.B : K) := by
    intro x y hn
    obtain ⟨hpf4, _, hpf1⟩ := pfaffian_relations E g hact (.some x y hn)
    have hw0 := haconst x y hn
    have hw1 := hcoord x y hn 1
    have hw2 := hcoord x y hn 2
    rw [hM31_21.1, hM31_21.2, hrow4.2.1] at hw1
    rw [hrow4.2.2.1] at hw2
    change -transform g (embed E (.some x y hn)) 0 * transform g (embed E (.some x y hn)) 3 +
        transform g (embed E (.some x y hn)) 1 ^ 2 = 0 at hpf4
    change (E.B : K) * transform g (embed E (.some x y hn)) 0 ^ 2 +
        transform g (embed E (.some x y hn)) 1 *
          ((E.A : K) * transform g (embed E (.some x y hn)) 0 + transform g (embed E (.some x y hn)) 3) -
        transform g (embed E (.some x y hn)) 2 ^ 2 = 0 at hpf1
    rw [hw0] at hpf4 hpf1
    have hcomb : a * (transform g (embed E (.some x y hn)) 2) ^ 2 =
        (transform g (embed E (.some x y hn)) 1) ^ 3 +
          a ^ 2 * (E.A : K) * (transform g (embed E (.some x y hn)) 1) + a ^ 3 * (E.B : K) := by
      linear_combination -a * hpf1 - (transform g (embed E (.some x y hn)) 1) * hpf4
    rw [hw1, hw2] at hcomb
    linear_combination hcomb
  -- Add (x, y) and (x, -y) to get M 3 2 = 0, a * M 2 2 ^ 2 = M 1 1 ^ 3, M 0 1 = 0
  have hM32_22_01 : M 3 2 = 0 ∧ a * M 2 2 ^ 2 = M 1 1 ^ 3 ∧ M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 0 1 = 0 := by
    have hpoly_even : ∀ x : K,
        (a * M 0 2 ^ 2 + a * M 2 2 ^ 2 * (E.B : K) - M 0 1 ^ 3 - a ^ 2 * (E.A : K) * M 0 1 - a ^ 3 * (E.B : K)) +
        (2 * a * M 0 2 * M 1 2 + a * M 2 2 ^ 2 * (E.A : K) - 3 * M 0 1 ^ 2 * M 1 1 - a ^ 2 * (E.A : K) * M 1 1) * x +
        (a * M 1 2 ^ 2 + 2 * a * M 0 2 * M 3 2 - 3 * M 0 1 * M 1 1 ^ 2) * x ^ 2 +
        (2 * a * M 1 2 * M 3 2 + a * M 2 2 ^ 2 - M 1 1 ^ 3) * x ^ 3 +
        (a * M 3 2 ^ 2) * x ^ 4 = 0 := by
      intro x
      obtain ⟨y, hn1, hn2, hy⟩ := exists_point_over_x E x
      have h1 := hweier_xy x y hn1
      have h2 := hweier_xy x (-y) hn2
      have hsum : 2 * (
          (a * M 0 2 ^ 2 + a * M 2 2 ^ 2 * (E.B : K) - M 0 1 ^ 3 - a ^ 2 * (E.A : K) * M 0 1 - a ^ 3 * (E.B : K)) +
          (2 * a * M 0 2 * M 1 2 + a * M 2 2 ^ 2 * (E.A : K) - 3 * M 0 1 ^ 2 * M 1 1 - a ^ 2 * (E.A : K) * M 1 1) * x +
          (a * M 1 2 ^ 2 + 2 * a * M 0 2 * M 3 2 - 3 * M 0 1 * M 1 1 ^ 2) * x ^ 2 +
          (2 * a * M 1 2 * M 3 2 + a * M 2 2 ^ 2 - M 1 1 ^ 3) * x ^ 3 +
          (a * M 3 2 ^ 2) * x ^ 4) = 0 := by
        linear_combination h1 + h2 - 2 * a * M 2 2 ^ 2 * hy
      exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
    have hcoeff := poly4_zero_of_forall hpoly_even
    have h32 : M 3 2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcoeff.2.2.2.2).resolve_left ha_ne)
    have h22_rel : a * M 2 2 ^ 2 = M 1 1 ^ 3 := by
      linear_combination hcoeff.2.2.2.1 - 2 * a * M 1 2 * h32
    have h22_ne : M 2 2 ≠ 0 := by
      intro h22
      rw [h22, zero_pow two_ne_zero, mul_zero] at h22_rel
      exact hM11_ne (eq_zero_of_pow_eq_zero h22_rel.symm)
    -- Subtract (x, y) and (x, -y) to get M 0 2 = M 1 2 = 0
    have hodd : ∀ x y : K, y ^ 2 = x ^ 3 + (E.A : K) * x + (E.B : K) →
        (M 0 2 + M 1 2 * x) * y = 0 := by
      intro x y hy
      have heq1 : (E.toWeierstrass.baseChange K).Equation x y := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          RatEllipticCurve.toWeierstrass, map_zero, map_intCast, zero_mul, add_zero]
        linear_combination hy
      have heq2 : (E.toWeierstrass.baseChange K).Equation x (-y) := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          RatEllipticCurve.toWeierstrass, map_zero, map_intCast, zero_mul, add_zero]
        linear_combination hy
      have h1 := hweier_xy x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq1)
      have h2 := hweier_xy x (-y) (WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq2)
      have hdiff : (4 * a * M 2 2) * ((M 0 2 + M 1 2 * x) * y) = 0 := by
        linear_combination h1 - h2 - 4 * a * M 2 2 * x ^ 2 * y * h32
      have h4ne : 4 * a * M 2 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha_ne) h22_ne
      exact (mul_eq_zero.mp hdiff).resolve_left h4ne
    obtain ⟨h02, h12⟩ := linear_y_zero E hodd
    have h01 : M 0 1 = 0 := by
      have h3m : 3 * M 1 1 ^ 2 * M 0 1 = 0 := by
        linear_combination -hcoeff.2.2.1 + a * M 1 2 * h12 + 2 * a * M 0 2 * h32
      exact (mul_eq_zero.mp h3m).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hM11_ne))
    exact ⟨h32, h22_rel, h02, h12, h01⟩
  obtain ⟨h32, h22_rel, h02, h12, h01⟩ := hM32_22_01
  set u : K := M 2 2 / M 1 1
  have hM22_ne : M 2 2 ≠ 0 := by
    intro h22; rw [h22, zero_pow two_ne_zero, mul_zero] at h22_rel
    exact hM11_ne (eq_zero_of_pow_eq_zero h22_rel.symm)
  have hu_ne : u ≠ 0 := div_ne_zero hM22_ne hM11_ne
  have hM11_eq : M 1 1 = a * u ^ 2 := by
    dsimp [u]
    field_simp [hM11_ne]
    linear_combination -h22_rel
  have hM22_eq : M 2 2 = a * u ^ 3 := by
    have h1 : M 2 2 = M 1 1 * u := (mul_div_cancel₀ (M 2 2) hM11_ne).symm
    rw [h1, hM11_eq]
    ring
  -- Step D: Determine columns 3 and 4 via embed_lin_indep + pf4, pf3
  have hcol3 : M 0 3 = 0 ∧ M 1 3 = 0 ∧ M 2 3 = 0 ∧ M 3 3 = a * u ^ 4 ∧ M 4 3 = 0 := by
    have hlin := embed_lin_indep E (c := ![M 0 3, M 1 3, M 2 3, M 3 3 - a * u ^ 4, M 4 3])
      fun x y hn => by
        have h1 := hpf4_xy x y hn
        rw [h01, hM31_21.1, hM31_21.2, hM11_eq] at h1
        have h2 : a * (M 0 3 + M 1 3 * x + M 2 3 * y + (M 3 3 - a * u ^ 4) * x ^ 2) = 0 := by
          linear_combination -h1
        have h3 := (mul_eq_zero.mp h2).resolve_left ha_ne
        change M 0 3 + M 1 3 * x + M 2 3 * y + (M 3 3 - a * u ^ 4) * x ^ 2 + M 4 3 * (x * y) = 0
        rw [hrow4.2.2.2.1]
        linear_combination h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := congrFun hlin 0; simpa using this
    · have := congrFun hlin 1; simpa using this
    · have := congrFun hlin 2; simpa using this
    · have := congrFun hlin 3; simp at this; linear_combination this
    · exact hrow4.2.2.2.1
  have hcol4 : M 0 4 = 0 ∧ M 1 4 = 0 ∧ M 2 4 = 0 ∧ M 3 4 = 0 ∧ M 4 4 = a * u ^ 5 := by
    have hlin := embed_lin_indep E (c := ![M 0 4, M 1 4, M 2 4, M 3 4, M 4 4 - a * u ^ 5])
      fun x y hn => by
        have hpf3 := (pfaffian_relations E g hact (.some x y hn)).2.1
        have hw0 := haconst x y hn
        have hw1 := hcoord x y hn 1
        have hw2 := hcoord x y hn 2
        have hw4 := hcoord x y hn 4
        rw [h01, hM31_21.1, hM31_21.2, hrow4.2.1, hM11_eq] at hw1
        rw [h02, h12, h32, hrow4.2.2.1, hM22_eq] at hw2
        change -transform g (embed E (.some x y hn)) 0 * transform g (embed E (.some x y hn)) 4 +
            transform g (embed E (.some x y hn)) 1 * transform g (embed E (.some x y hn)) 2 = 0 at hpf3
        rw [hw0, hw1, hw2, hw4] at hpf3
        have h2 : a * (M 0 4 + M 1 4 * x + M 2 4 * y + M 3 4 * x ^ 2 + (M 4 4 - a * u ^ 5) * (x * y)) = 0 := by
          linear_combination -hpf3
        have h3 := (mul_eq_zero.mp h2).resolve_left ha_ne
        change M 0 4 + M 1 4 * x + M 2 4 * y + M 3 4 * x ^ 2 + (M 4 4 - a * u ^ 5) * (x * y) = 0
        exact h3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := congrFun hlin 0; simpa using this
    · have := congrFun hlin 1; simpa using this
    · have := congrFun hlin 2; simpa using this
    · have := congrFun hlin 3; simpa using this
    · have := congrFun hlin 4; simp at this; linear_combination this
  refine ⟨a, u, ha_ne, hu_ne, ?_⟩
  ext i j
  fin_cases j
  · fin_cases i
    · exact hcol0.1
    · exact hcol0.2.1
    · exact hcol0.2.2.1
    · exact hcol0.2.2.2.1
    · exact hcol0.2.2.2.2
  · fin_cases i
    · exact h01
    · exact hM11_eq
    · exact hM31_21.2
    · exact hM31_21.1
    · exact hrow4.2.1
  · fin_cases i
    · exact h02
    · exact h12
    · exact hM22_eq
    · exact h32
    · exact hrow4.2.2.1
  · fin_cases i
    · exact hcol3.1
    · exact hcol3.2.1
    · exact hcol3.2.2.1
    · exact hcol3.2.2.2.1
    · exact hcol3.2.2.2.2
  · fin_cases i
    · exact hcol4.1
    · exact hcol4.2.1
    · exact hcol4.2.2.1
    · exact hcol4.2.2.2.1
    · exact hcol4.2.2.2.2

theorem h2_proof :
    ∀ (E : RatEllipticCurve) (g : G), Stabilizes E g → Sends E g 0 0 → ConstantAffineCoordinate E g →
      ∀ P : Point E, Sends E g P P := by
  intro E g ⟨hdet, hact⟩ h0 hconst
  obtain ⟨a, u, ha_ne, hu_ne, hMdiag⟩ := g1_inv_diag E g hact h0 hconst
  let D : F → K := ![a, a * u ^ 2, a * u ^ 3, a * u ^ 4, a * u ^ 5]
  have hM_eq : g.1⁻¹.1 = Matrix.diagonal D := hMdiag
  have hdet_g1 : g.1.1.det * (a ^ 5 * u ^ 14) = 1 := by
    have hmul : g.1.1 * g.1⁻¹.1 = 1 := g.1.val_inv
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, hM_eq, Matrix.det_diagonal] at hd
    have hprod : (∏ i : F, D i) = a ^ 5 * u ^ 14 := by
      simp only [D, Fin.prod_univ_five]
      change a * (a * u ^ 2) * (a * u ^ 3) * (a * u ^ 4) * (a * u ^ 5) = a ^ 5 * u ^ 14
      ring
    rw [hprod] at hd
    exact hd
  -- Action on each basis matrix: H * model E k * H^T = D k • model E k
  let H : Matrix F F K := g.2.1
  have hH_act : ∀ k : F, H * model E k * Hᵀ = D k • model E k := by
    intro k
    have h := combo_transform E g hact (Pi.single k 1)
    have htr : transform g (Pi.single k 1) = D k • Pi.single k 1 := by
      ext j
      unfold transform
      rw [hM_eq, Matrix.vecMul_diagonal]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
    have hcomb1 : combo E (Pi.single k 1) = model E k := by
      unfold combo
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
        (fun h => (h (Finset.mem_univ k)).elim)]
      simp
    have hcomb2 : combo E (D k • Pi.single k 1) = D k • model E k := by
      unfold combo
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
        (fun h => (h (Finset.mem_univ k)).elim)]
      simp
    rw [htr, hcomb2, hcomb1] at h
    exact h.symm
  have hH_inv : ∀ v : F → K, H *ᵥ v = 0 → v = 0 := by
    intro v hv
    have h1 : g.2⁻¹.1 *ᵥ (H *ᵥ v) = 0 := by rw [hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec] at h1
    have hmul : g.2⁻¹.1 * H = 1 := g.2.inv_val
    rw [hmul, Matrix.one_mulVec] at h1
    exact h1
  -- Kernel of model E 3 is span{e_0} -> row 0 of H is diagonal
  have hrow0 : ∀ j : F, j ≠ 0 → H 0 j = 0 := by
    have hm : model E 3 *ᵥ (Hᵀ *ᵥ Pi.single 0 1) = 0 := by
      apply hH_inv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hH_act 3, Matrix.smul_mulVec]
      have h0 : model E 3 *ᵥ Pi.single 0 (1 : K) = 0 := by
        ext i; fin_cases i <;> simp [model, base, entry, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five, Matrix.single]
      rw [h0, smul_zero]
    have h1 := congrFun hm 1
    have h2 := congrFun hm 2
    have h3 := congrFun hm 3
    have h4 := congrFun hm 4
    simp [model, base, entry, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.single,
      Matrix.transpose_apply] at h1 h2 h3 h4
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · exact h3
    · exact h4
    · exact h1
    · exact h2
  -- Kernel of model E 2 is span{e_1} -> row 1 of H is diagonal
  have hrow1 : ∀ j : F, j ≠ 1 → H 1 j = 0 := by
    have hm : model E 2 *ᵥ (Hᵀ *ᵥ Pi.single 1 1) = 0 := by
      apply hH_inv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hH_act 2, Matrix.smul_mulVec]
      have h0 : model E 2 *ᵥ Pi.single 1 (1 : K) = 0 := by
        ext i; fin_cases i <;> simp [model, base, entry, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five, Matrix.single]
      rw [h0, smul_zero]
    have h0' := congrFun hm 0
    have h2 := congrFun hm 2
    have h3 := congrFun hm 3
    have h4 := congrFun hm 4
    simp [model, base, entry, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.single,
      Matrix.transpose_apply] at h0' h2 h3 h4
    intro j hj
    fin_cases j
    · exact h4
    · exact (hj rfl).elim
    · exact h3
    · exact h2
    · exact h0'
  -- Kernel of model E 1 is span{e_4} -> row 4 of H is diagonal
  have hrow4 : ∀ j : F, j ≠ 4 → H 4 j = 0 := by
    have hm : model E 1 *ᵥ (Hᵀ *ᵥ Pi.single 4 1) = 0 := by
      apply hH_inv
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hH_act 1, Matrix.smul_mulVec]
      have h0 : model E 1 *ᵥ Pi.single 4 (1 : K) = 0 := by
        ext i; fin_cases i <;> simp [model, base, entry, Matrix.mulVec, dotProduct,
          Fin.sum_univ_five, Matrix.single]
      rw [h0, smul_zero]
    have h0' := congrFun hm 0
    have h1 := congrFun hm 1
    have h2 := congrFun hm 2
    have h3 := congrFun hm 3
    simp [model, base, entry, Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.single,
      Matrix.transpose_apply] at h0' h1 h2 h3
    intro j hj
    fin_cases j
    · exact h3
    · exact h2
    · exact h1
    · exact h0'
    · exact (hj rfl).elim
  have hH00_ne : H 0 0 ≠ 0 := by
    intro h00
    have h := congrFun (congrFun (hH_act 0) 0) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five,
      h00, hrow0 1 (by decide), hrow0 2 (by decide), hrow0 3 (by decide), hrow0 4 (by decide),
      zero_mul, Finset.sum_const_zero, zero_add, Matrix.smul_apply, smul_eq_mul] at h
    have hm02 : model E 0 0 2 = 1 := by simp [model, base, entry, Matrix.single]
    rw [hm02, mul_one] at h
    exact ha_ne h.symm
  have hH23 : H 2 3 = 0 := by
    have h := congrFun (congrFun (hH_act 1) 0) 2
    have hm1 : ∀ q : F, model E 1 0 q = if q = 3 then 1 else 0 := by
      intro q; fin_cases q <;> simp [model, base, entry, Matrix.single]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five,
      hrow0 1 (by decide), hrow0 2 (by decide), hrow0 3 (by decide), hrow0 4 (by decide),
      hm1] at h
    exact h.resolve_left hH00_ne
  -- Four clean diagonal product equations
  have hd0d2 : H 0 0 * H 2 2 = a := by
    have h := congrFun (congrFun (hH_act 0) 0) 2
    have hm0 : ∀ q : F, model E 0 0 q = if q = 2 then 1 else 0 := by
      intro q; fin_cases q <;> simp [model, base, entry, Matrix.single]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five,
      hrow0 1 (by decide), hrow0 2 (by decide), hrow0 3 (by decide), hrow0 4 (by decide),
      hm0, D] at h
    exact h
  have hd0d4 : H 0 0 * H 4 4 = a * u ^ 3 := by
    have h := congrFun (congrFun (hH_act 2) 0) 4
    have hm2 : ∀ q : F, model E 2 0 q = if q = 4 then 1 else 0 := by
      intro q; fin_cases q <;> simp [model, base, entry, Matrix.single]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five,
      hrow0 1 (by decide), hrow0 2 (by decide), hrow0 3 (by decide), hrow0 4 (by decide),
      hm2, D] at h
    exact h
  have hd2d4 : H 2 2 * H 4 4 = a * u ^ 4 := by
    have h := congrFun (congrFun (hH_act 3) 2) 4
    have hm3 : ∀ p : F, model E 3 p 4 = if p = 2 then -1 else 0 := by
      intro p; fin_cases p <;> simp [model, base, entry, Matrix.single]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five,
      hrow4 0 (by decide), hrow4 1 (by decide), hrow4 2 (by decide), hrow4 3 (by decide),
      hm3, D] at h
    exact h
  have hd1d3 : H 1 1 * H 3 3 = a * u ^ 4 := by
    have h := congrFun (congrFun (hH_act 3) 1) 3
    have hm3 : ∀ q : F, model E 3 1 q = if q = 3 then 1 else 0 := by
      intro q; fin_cases q <;> simp [model, base, entry, Matrix.single]
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five,
      hrow1 0 (by decide), hrow1 2 (by decide), hrow1 3 (by decide), hrow1 4 (by decide),
      hm3, D] at h
    exact h
  have hdet_H : H.det = H 0 0 * H 1 1 * H 2 2 * H 3 3 * H 4 4 :=
    det_of_block_diag H hrow0 hrow1 hrow4 hH23
  have hdet_H_sq : H.det ^ 2 = a ^ 5 * u ^ 15 := by
    rw [hdet_H]
    calc (H 0 0 * H 1 1 * H 2 2 * H 3 3 * H 4 4) ^ 2
        = (H 0 0 * H 2 2) * (H 0 0 * H 4 4) * (H 2 2 * H 4 4) * (H 1 1 * H 3 3) ^ 2 := by ring
      _ = a * (a * u ^ 3) * (a * u ^ 4) * (a * u ^ 4) ^ 2 := by
          rw [hd0d2, hd0d4, hd2d4, hd1d3]
      _ = a ^ 5 * u ^ 15 := by ring
  -- Combine with detOne g : g.1.det * g.2.det ^ 2 = 1 to get u = 1
  have hu_one : u = 1 := by
    have hdet_val : g.1.1.det * H.det ^ 2 = 1 := by
      have h1 := congrArg Units.val hdet
      simpa [Matrix.GeneralLinearGroup.det, H] using h1
    rw [hdet_H_sq] at hdet_val
    have h1 : g.1.1.det * (a ^ 5 * u ^ 14) * u = 1 := by linear_combination hdet_val
    rw [hdet_g1, one_mul] at h1
    exact h1
  -- Conclude M = a • 1, so transform g (embed E P) = a • embed E P
  intro P
  refine ⟨a, ha_ne, ?_⟩
  ext j
  change (embed E P ᵥ* g.1⁻¹.1) j = a * embed E P j
  rw [hM_eq, Matrix.vecMul_diagonal]
  fin_cases j <;> simp [D, hu_one, mul_comm]

end

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2.h2_proof
