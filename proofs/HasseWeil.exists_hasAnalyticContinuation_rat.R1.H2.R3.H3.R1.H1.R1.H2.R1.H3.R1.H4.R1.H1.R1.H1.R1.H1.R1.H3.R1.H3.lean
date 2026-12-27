import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- Credit: @benfavre
-- H3 := ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (E : WeierstrassCurve K)     (P Q : E.toAffine.Point), P ≠ 0 → (5 : ℕ) • P = 0 → (5 : ℕ) • Q = 0 →       (∀ n : ℕ, n • P ≠ Q) →       let T := AddSubgroup.torsionBy E.toAffine.Point 5       ∃ e : (ZMod 5 × ZMod 5) ≃+ T, (e (1,0)).val = P ∧ (e (0,1)).val = Q

open Polynomial WeierstrassCurve

namespace HasseWeilE5Basis

section Alg

variable {K : Type} [Field K] (E : WeierstrassCurve K)

private def dblP (x : K) : K :=
  x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈

private def dblQ (x : K) : K :=
  4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆

private lemma eval_Ψ₂Sq (x : K) : E.Ψ₂Sq.eval x = dblQ E x := by
  simp only [WeierstrassCurve.Ψ₂Sq, dblQ, eval_add, eval_mul, eval_pow, eval_C, eval_X]

private lemma eval_Ψ₃ (x : K) :
    E.Ψ₃.eval x = 3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ := by
  simp only [WeierstrassCurve.Ψ₃, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]

private lemma dblP_sub_mul_dblQ (x : K) : dblP E x - x * dblQ E x = -(E.Ψ₃.eval x) := by
  rw [eval_Ψ₃, dblP, dblQ]
  ring

private lemma b_rel : 4 * E.b₈ - E.b₂ * E.b₆ + E.b₄ ^ 2 = 0 := by
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private lemma eval_preΨ5 (x : K) :
    (E.preΨ' 5).eval x = E.preΨ₄.eval x * (dblQ E x) ^ 2 - (E.Ψ₃.eval x) ^ 3 := by
  have h5 : E.preΨ' 5 = E.preΨ₄ * E.Ψ₂Sq ^ 2 - E.Ψ₃ ^ 3 := by
    have h0 := E.preΨ'_odd 0
    have hev : Even (0 : ℕ) := ⟨0, rfl⟩
    simpa only [Nat.zero_add, WeierstrassCurve.preΨ'_four, WeierstrassCurve.preΨ'_two,
      WeierstrassCurve.preΨ'_one, WeierstrassCurve.preΨ'_three, hev, ↓reduceIte,
      one_pow, mul_one, one_mul] using h0
  rw [h5, eval_sub, eval_mul, eval_pow, eval_pow, eval_Ψ₂Sq]

private lemma dbl_five_poly (x : K) :
    dblP E x ^ 4 - E.b₄ * dblP E x ^ 2 * dblQ E x ^ 2 -
      2 * E.b₆ * dblP E x * dblQ E x ^ 3 - E.b₈ * dblQ E x ^ 4 -
      x * dblQ E x * (4 * dblP E x ^ 3 + E.b₂ * dblP E x ^ 2 * dblQ E x +
        2 * E.b₄ * dblP E x * dblQ E x ^ 2 + E.b₆ * dblQ E x ^ 3) =
      -(E.Ψ₃.eval x) * (E.preΨ' 5).eval x := by
  rw [eval_preΨ5, eval_Ψ₃, WeierstrassCurve.preΨ₄, dblP, dblQ]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat]
  have hr := b_rel E
  linear_combination
    (48 * x ^ 12 + 40 * E.b₂ * x ^ 11 + 11 * E.b₂ ^ 2 * x ^ 10 + 96 * E.b₄ * x ^ 10 +
      E.b₂ ^ 3 * x ^ 9 + 52 * E.b₂ * E.b₄ * x ^ 9 + 72 * E.b₆ * x ^ 9 +
      7 * E.b₂ ^ 2 * E.b₄ * x ^ 8 + 60 * E.b₄ ^ 2 * x ^ 8 + 38 * E.b₂ * E.b₆ * x ^ 8 +
      16 * E.b₈ * x ^ 8 + 16 * E.b₂ * E.b₄ ^ 2 * x ^ 7 + 5 * E.b₂ ^ 2 * E.b₆ * x ^ 7 +
      84 * E.b₄ * E.b₆ * x ^ 7 + 8 * E.b₂ * E.b₈ * x ^ 7 + 12 * E.b₄ ^ 3 * x ^ 6 +
      22 * E.b₂ * E.b₄ * E.b₆ * x ^ 6 + E.b₂ ^ 2 * E.b₈ * x ^ 6 + 27 * E.b₆ ^ 2 * x ^ 6 +
      16 * E.b₄ * E.b₈ * x ^ 6 + 24 * E.b₄ ^ 2 * E.b₆ * x ^ 5 + 7 * E.b₂ * E.b₆ ^ 2 * x ^ 5 +
      4 * E.b₂ * E.b₄ * E.b₈ * x ^ 5 + 8 * E.b₆ * E.b₈ * x ^ 5 + 15 * E.b₄ * E.b₆ ^ 2 * x ^ 4 +
      4 * E.b₄ ^ 2 * E.b₈ * x ^ 4 + 2 * E.b₂ * E.b₆ * E.b₈ * x ^ 4 + 3 * E.b₆ ^ 3 * x ^ 3 +
      4 * E.b₄ * E.b₆ * E.b₈ * x ^ 3 + E.b₆ ^ 2 * E.b₈ * x ^ 2) * hr

private lemma dbl_sq_eq {x y : K} (h : E.toAffine.Nonsingular x y) :
    (y - E.toAffine.negY x y) ^ 2 = dblQ E x := by
  have heq : y ^ 2 + E.a₁ * x * y + E.a₃ * y =
      x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h.left
  simp only [WeierstrassCurve.Affine.negY, dblQ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]
  dsimp only [WeierstrassCurve.toAffine]
  linear_combination 4 * heq

private lemma dbl_addX [DecidableEq K] {x y : K} (h : E.toAffine.Nonsingular x y)
    (hy : y ≠ E.toAffine.negY x y) :
    dblQ E x ≠ 0 ∧
      E.toAffine.addX x x (E.toAffine.slope x x y y) = dblP E x / dblQ E x := by
  have hd : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hsq : (y - E.toAffine.negY x y) ^ 2 = dblQ E x := dbl_sq_eq E h
  have hQ : dblQ E x ≠ 0 := by
    rw [← hsq]
    exact pow_ne_zero 2 hd
  refine ⟨hQ, ?_⟩
  have heq : y ^ 2 + E.a₁ * x * y + E.a₃ * y =
      x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using h.left
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, WeierstrassCurve.Affine.addX,
    eq_div_iff hQ, ← hsq]
  field_simp [hd]
  simp only [WeierstrassCurve.Affine.negY, dblP, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  dsimp only [WeierstrassCurve.toAffine]
  linear_combination -(E.a₁ ^ 2 + 4 * E.a₂ + 8 * x) * heq

private lemma eval_preΨ5_eq_zero_of_five_torsion [DecidableEq K] {x y : K}
    (h : E.toAffine.Nonsingular x y)
    (h5 : (5 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0) :
    (E.preΨ' 5).eval x = 0 := by
  set R : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y h
  have hR : R ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero h
  have h2R : (2 : ℕ) • R ≠ 0 := by
    intro h0
    have hsum : (5 : ℕ) • R = (2 : ℕ) • ((2 : ℕ) • R) + R := by
      rw [← mul_nsmul, ← succ_nsmul]
    rw [h5, h0, smul_zero, zero_add] at hsum
    exact hR hsum.symm
  have h3R : (3 : ℕ) • R ≠ 0 := by
    intro h0
    have hsum : (2 : ℕ) • ((3 : ℕ) • R) = (5 : ℕ) • R + R := by
      rw [← mul_nsmul, ← succ_nsmul]
    rw [h5, h0, smul_zero, zero_add] at hsum
    exact hR hsum.symm
  have h4R : (4 : ℕ) • R = -R := by
    apply eq_neg_of_add_eq_zero_left
    rwa [← succ_nsmul]
  have hy : y ≠ E.toAffine.negY x y := by
    intro hy'
    apply h2R
    rw [two_nsmul]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy'
  obtain ⟨hQ, hx2_eq⟩ := dbl_addX E h hy
  set x₂ : K := E.toAffine.addX x x (E.toAffine.slope x x y y)
  set y₂ : K := E.toAffine.addY x x y (E.toAffine.slope x x y y)
  have hR2 : R + R = WeierstrassCurve.Affine.Point.some x₂ y₂
      (WeierstrassCurve.Affine.nonsingular_add h h fun hxy => hy hxy.right) :=
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy
  set h₂ : E.toAffine.Nonsingular x₂ y₂ :=
    WeierstrassCurve.Affine.nonsingular_add h h fun hxy => hy hxy.right
  have hy₂ : y₂ ≠ E.toAffine.negY x₂ y₂ := by
    intro hy₂'
    have h4zero : (4 : ℕ) • R = 0 := by
      have : (4 : ℕ) • R = (R + R) + (R + R) := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, two_nsmul, two_nsmul]
      rw [this, hR2]
      exact WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy₂'
    rw [h4R, neg_eq_zero] at h4zero
    exact hR h4zero
  obtain ⟨hQ₂, hx4_eq⟩ := dbl_addX E h₂ hy₂
  set x₄ : K := E.toAffine.addX x₂ x₂ (E.toAffine.slope x₂ x₂ y₂ y₂)
  set y₄ : K := E.toAffine.addY x₂ x₂ y₂ (E.toAffine.slope x₂ x₂ y₂ y₂)
  have hR4 : (R + R) + (R + R) = WeierstrassCurve.Affine.Point.some x₄ y₄
      (WeierstrassCurve.Affine.nonsingular_add h₂ h₂ fun hxy => hy₂ hxy.right) := by
    rw [hR2]
    exact WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy₂
  have h4eq : (R + R) + (R + R) = -R := by
    rw [← h4R, show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul, two_nsmul, two_nsmul]
  have hx4 : x₄ = x := by
    have hxrep : ((R + R) + (R + R)).xRep = (-R).xRep := congrArg _ h4eq
    rw [hR4, WeierstrassCurve.Affine.Point.xRep_neg,
      WeierstrassCurve.Affine.Point.xRep_some,
      WeierstrassCurve.Affine.Point.xRep_some] at hxrep
    simpa using congrFun hxrep 0
  have hP2Q2 : dblP E x₂ = x * dblQ E x₂ := by
    have : dblP E x₂ / dblQ E x₂ = x := hx4_eq.symm.trans hx4
    exact (div_eq_iff hQ₂).mp this
  have hF0 :
      dblP E x ^ 4 - E.b₄ * dblP E x ^ 2 * dblQ E x ^ 2 -
        2 * E.b₆ * dblP E x * dblQ E x ^ 3 - E.b₈ * dblQ E x ^ 4 -
        x * dblQ E x * (4 * dblP E x ^ 3 + E.b₂ * dblP E x ^ 2 * dblQ E x +
          2 * E.b₄ * dblP E x * dblQ E x ^ 2 + E.b₆ * dblQ E x ^ 3) = 0 := by
    set p : K := dblP E x
    set q : K := dblQ E x
    have hsub : dblP E (p / q) - x * dblQ E (p / q) = 0 := by
      rw [← hx2_eq]
      exact sub_eq_zero.mpr hP2Q2
    dsimp only [dblP, dblQ] at hsub
    have hmul := congrArg (fun t => t * q ^ 4) hsub
    simp only [zero_mul] at hmul
    rw [← hmul]
    field_simp [hQ]
  have hprod : -(E.Ψ₃.eval x) * (E.preΨ' 5).eval x = 0 :=
    (dbl_five_poly E x).symm.trans hF0
  have hΨ₃_ne : E.Ψ₃.eval x ≠ 0 := by
    intro h0
    have hPQx : dblP E x = x * dblQ E x := by
      have := dblP_sub_mul_dblQ E x
      rw [h0, neg_zero] at this
      exact sub_eq_zero.mp this
    have hx2x : x₂ = x := by
      rw [hx2_eq, hPQx, mul_div_cancel_right₀ _ hQ]
    have hxrep : (R + R).xRep = R.xRep := by
      rw [hR2, WeierstrassCurve.Affine.Point.xRep_some,
        WeierstrassCurve.Affine.Point.xRep_some, hx2x]
    rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp hxrep with h1 | h2
    · have : R = 0 := by simpa using congrArg (fun t => t - R) h1
      exact hR this
    · have : (3 : ℕ) • R = 0 := by
        rw [show (3 : ℕ) = 2 + 1 by norm_num, add_nsmul, two_nsmul, one_nsmul, h2, neg_add_cancel]
      exact h3R this
  rcases mul_eq_zero.mp hprod with hneg | h5z
  · exact absurd (neg_eq_zero.mp hneg) hΨ₃_ne
  · exact h5z

private lemma zmod5_add_smul {G : Type} [AddCommGroup G] (X : G) (hX : (5 : ℕ) • X = 0)
    (a b : ZMod 5) : (a + b).val • X = a.val • X + b.val • X := by
  have hdiv := (Nat.div_add_mod (a.val + b.val) 5).symm
  calc
    (a + b).val • X = ((a.val + b.val) % 5) • X := by rw [ZMod.val_add]
    _ = ((a.val + b.val) / 5) • ((5 : ℕ) • X) + ((a.val + b.val) % 5) • X := by
          rw [hX, smul_zero, zero_add]
    _ = (5 * ((a.val + b.val) / 5) + (a.val + b.val) % 5) • X := by
          rw [add_nsmul, mul_nsmul]
    _ = (a.val + b.val) • X := by rw [← hdiv]
    _ = a.val • X + b.val • X := add_nsmul X a.val b.val

private lemma zmod5_mul_smul {G : Type} [AddCommGroup G] (X : G) (hX : (5 : ℕ) • X = 0)
    (a b : ZMod 5) : (a * b).val • X = a.val • (b.val • X) := by
  have hdiv := (Nat.div_add_mod (a.val * b.val) 5).symm
  calc
    (a * b).val • X = ((a.val * b.val) % 5) • X := by rw [ZMod.val_mul]
    _ = ((a.val * b.val) / 5) • ((5 : ℕ) • X) + ((a.val * b.val) % 5) • X := by
          rw [hX, smul_zero, zero_add]
    _ = (5 * ((a.val * b.val) / 5) + (a.val * b.val) % 5) • X := by
          rw [add_nsmul, mul_nsmul]
    _ = (a.val * b.val) • X := by rw [← hdiv]
    _ = a.val • (b.val • X) := by rw [mul_comm, mul_nsmul]

end Alg

end HasseWeilE5Basis

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro K _ _ _ E P Q hP hP5 hQ5 hPQ T
  classical
  have h5K : ((5 : ℕ) : K) ≠ 0 := by norm_num
  have hpre5_ne : E.preΨ' 5 ≠ 0 := E.preΨ'_ne_zero h5K
  have hpre5_deg : (E.preΨ' 5).natDegree = 12 := by
    rw [E.natDegree_preΨ' h5K]
    norm_num
  let S : Finset K := (E.preΨ' 5).roots.toFinset
  have hS_card : S.card ≤ 12 := calc
    S.card ≤ (E.preΨ' 5).roots.card := Multiset.toFinset_card_le _
    _ ≤ (E.preΨ' 5).natDegree := Polynomial.card_roots' _
    _ = 12 := hpre5_deg
  let rep : K → T := fun x =>
    if h : ∃ R : T, R.val.xRep = ![x, 1] then h.choose else 0
  let A : Finset T := {0} ∪ S.image rep ∪ S.image (fun x => -rep x)
  have hA_complete : ∀ t : T, t ∈ A := by
    intro t
    cases ht : t.val with
    | zero =>
      have ht0 : t = 0 := Subtype.ext ht
      rw [ht0]
      simp [A]
    | some x y hns =>
      have ht5 : (5 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns = 0 := by
        rw [← ht]
        exact t.property
      have hev : (E.preΨ' 5).eval x = 0 :=
        HasseWeilE5Basis.eval_preΨ5_eq_zero_of_five_torsion E hns ht5
      have hxS : x ∈ S := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpre5_ne, Polynomial.IsRoot.def]
        exact hev
      have hex : ∃ R : T, R.val.xRep = ![x, 1] :=
        ⟨t, by rw [ht, WeierstrassCurve.Affine.Point.xRep_some]⟩
      have hrep_x : (rep x).val.xRep = ![x, 1] := by
        dsimp only [rep]
        rw [dif_pos hex]
        exact hex.choose_spec
      have hxrep : t.val.xRep = (rep x).val.xRep := by
        rw [ht, WeierstrassCurve.Affine.Point.xRep_some, hrep_x]
      rcases WeierstrassCurve.Affine.Point.xRep_eq_xRep_iff.mp hxrep with h1 | h2
      · have : t = rep x := Subtype.ext h1
        rw [this]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxS))
      · have : t = -rep x := Subtype.ext h2
        rw [this]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxS)
  let : Fintype T := ⟨A, hA_complete⟩
  have hT_card : Fintype.card T ≤ 25 := by
    change A.card ≤ 25
    have h1 : A.card ≤ ({0} ∪ S.image rep).card + (S.image (fun x => -rep x)).card :=
      Finset.card_union_le _ _
    have h2 : ({0} ∪ S.image rep).card ≤ ({0} : Finset T).card + (S.image rep).card :=
      Finset.card_union_le _ _
    have h3 : (S.image rep).card ≤ S.card := Finset.card_image_le
    have h4 : (S.image (fun x => -rep x)).card ≤ S.card := Finset.card_image_le
    have h5 : ({0} : Finset T).card = 1 := Finset.card_singleton 0
    omega
  let P' : T := ⟨P, hP5⟩
  let Q' : T := ⟨Q, hQ5⟩
  have hP'5 : (5 : ℕ) • P' = 0 := Subtype.ext hP5
  have hQ'5 : (5 : ℕ) • Q' = 0 := Subtype.ext hQ5
  let φ : (ZMod 5 × ZMod 5) →+ T :=
    { toFun := fun v => v.1.val • P' + v.2.val • Q'
      map_zero' := by simp
      map_add' := fun u v => by
        change (u.1 + v.1).val • P' + (u.2 + v.2).val • Q' =
          (u.1.val • P' + u.2.val • Q') + (v.1.val • P' + v.2.val • Q')
        rw [HasseWeilE5Basis.zmod5_add_smul P' hP'5, HasseWeilE5Basis.zmod5_add_smul Q' hQ'5]
        abel }
  have hφ_inj : Function.Injective φ := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h0
    change a.val • P' + b.val • Q' = 0 at h0
    have hb : b = 0 := by
      by_contra hbne
      let k : ZMod 5 := b⁻¹
      have hkb : k * b = 1 := inv_mul_cancel₀ hbne
      have hscaled : (k * a).val • P' + (k * b).val • Q' = 0 := by
        rw [HasseWeilE5Basis.zmod5_mul_smul P' hP'5, HasseWeilE5Basis.zmod5_mul_smul Q' hQ'5,
          ← smul_add, h0, smul_zero]
      rw [hkb, ZMod.val_one, one_nsmul] at hscaled
      have hQeq : (-(k * a)).val • P' = Q' := by
        apply eq_of_sub_eq_zero
        have hsum : (-(k * a)).val • P' + (k * a).val • P' = 0 := by
          rw [← HasseWeilE5Basis.zmod5_add_smul P' hP'5, neg_add_cancel, ZMod.val_zero, zero_nsmul]
        calc
          (-(k * a)).val • P' - Q'
              = (-(k * a)).val • P' + (k * a).val • P' - ((k * a).val • P' + Q') := by abel
          _ = 0 - 0 := by rw [hsum, hscaled]
          _ = 0 := sub_self 0
      have hval : (-(k * a)).val • P = Q := congrArg Subtype.val hQeq
      exact hPQ (-(k * a)).val hval
    subst hb
    simp only [ZMod.val_zero, zero_nsmul, add_zero] at h0
    have ha : a = 0 := by
      by_contra hane
      let k : ZMod 5 := a⁻¹
      have hka : k * a = 1 := inv_mul_cancel₀ hane
      have hscaled : (k * a).val • P' = 0 := by
        rw [HasseWeilE5Basis.zmod5_mul_smul P' hP'5, h0, smul_zero]
      rw [hka, ZMod.val_one, one_nsmul] at hscaled
      exact hP (congrArg Subtype.val hscaled)
    subst ha
    rfl
  have hle : Fintype.card (ZMod 5 × ZMod 5) ≤ Fintype.card T :=
    Fintype.card_le_of_injective φ hφ_inj
  have hcard25 : Fintype.card (ZMod 5 × ZMod 5) = 25 := by decide
  have hcard_eq : Fintype.card (ZMod 5 × ZMod 5) = Fintype.card T := by omega
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard_eq⟩
  refine ⟨AddEquiv.ofBijective φ hbij, ?_, ?_⟩
  · change ((1 : ZMod 5).val • P' + (0 : ZMod 5).val • Q').val = P
    have h1 : (1 : ZMod 5).val = 1 := rfl
    simp [P', h1]
  · change ((0 : ZMod 5).val • P' + (1 : ZMod 5).val • Q').val = Q
    have h1 : (1 : ZMod 5).val = 1 := rfl
    simp [Q', h1]
