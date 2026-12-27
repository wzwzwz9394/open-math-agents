import OMAReductions.R_Green68_green_68_R2_H2_R1

namespace PlaneFacts

section
open Finset Module MvPolynomial
open scoped Classical

/- ## Two algebraic facts used by both finite arguments -/

lemma sum2 (s : Fin 2 →₀ ℕ) : (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private lemma tri_sum (n : ℕ) : 2 * ∑ i ∈ range (n + 1), (i + 1) = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private lemma pairs_card (n : ℕ) :
    2 * ((range (n + 1) ×ˢ range (n + 1)).filter fun q : ℕ × ℕ => q.1 + q.2 ≤ n).card
      = (n + 1) * (n + 2) := by
  rw [card_filter, sum_product]
  have inner (i : ℕ) (hi : i ∈ range (n + 1)) :
      (∑ j ∈ range (n + 1), if i + j ≤ n then 1 else 0) = n - i + 1 := by
    rw [← card_filter]
    have : (range (n + 1)).filter (fun j => i + j ≤ n) = range (n - i + 1) := by
      ext j
      simp only [mem_filter, mem_range]
      have := mem_range.mp hi
      omega
    rw [this, card_range]
  rw [sum_congr rfl inner, ← tri_sum n]
  congr 1
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  omega

lemma plane_dimension (K : Type*) [Field K] (n : ℕ) :
    2 * finrank K (restrictTotalDegree (Fin 2) K n) = (n + 1) * (n + 2) := by
  have h1 : finrank K (restrictTotalDegree (Fin 2) K n) = Nat.card {s : Fin 2 →₀ ℕ // (s.sum fun _ e => e) ≤ n} :=
    Module.finrank_eq_nat_card_basis
      (basisRestrictSupport K {s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ n})
  let T := (range (n + 1) ×ˢ range (n + 1)).filter fun q : ℕ × ℕ => q.1 + q.2 ≤ n
  have memT (q : ℕ × ℕ) : q ∈ T ↔ q.1 + q.2 ≤ n := by
    simp only [T, mem_filter, mem_product, mem_range]
    omega
  let e : {s : Fin 2 →₀ ℕ // (s.sum fun _ e => e) ≤ n} ≃ T :=
    { toFun := fun s => ⟨(s.1 0, s.1 1), (memT _).mpr (by rw [← sum2]; exact s.2)⟩
      invFun := fun q => ⟨Finsupp.equivFunOnFinite.symm ![q.1.1, q.1.2], by
        rw [sum2]
        simpa using (memT q.1).mp q.2⟩
      left_inv := by
        intro s
        apply Subtype.ext
        ext i
        fin_cases i <;> simp
      right_inv := by
        intro q
        apply Subtype.ext
        simp }
  rw [h1, Nat.card_congr e, Nat.card_eq_finsetCard]
  exact pairs_card n

variable {K : Type*} [Field K]

/-- A linear factor per point suffices on the final remainder. -/
private lemma linear_factors (B : Finset (Fin 2 → K)) (a : Fin 2 → K) (ha : a ∉ B) :
    ∃ F : MvPolynomial (Fin 2) K,
      F.totalDegree ≤ B.card ∧ eval a F ≠ 0 ∧ ∀ b ∈ B, eval b F = 0 := by
  have diff : ∀ b ∈ B, ∃ i, a i ≠ b i := by
    intro b hb
    by_contra! h
    exact ha ((funext h).symm ▸ hb)
  choose! i hi using diff
  let L : (Fin 2 → K) → MvPolynomial (Fin 2) K := fun b ↦ X (i b) - C (b (i b))
  refine ⟨∏ b ∈ B, L b, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ b ∈ B, (L b).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _b ∈ B, 1 := sum_le_sum fun b _ ↦
        (totalDegree_sub_C_le _ _).trans (by simp)
      _ = B.card := by simp
  · rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun b hb ↦ ?_
    simp only [L, eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hi b hb)
  · intro b hb
    rw [eval_prod]
    exact prod_eq_zero hb (by simp [L])

/-- Plane Bézout by linear algebra. Evaluation is onto in sufficiently large degree.
The kernel contains the sums of multiples of the two equations. A relation
between those multiples is determined by its second component, a multiple of F. -/
theorem plane_bezout (F P : MvPolynomial (Fin 2) K) (hF : Prime F) (hP : ¬ F ∣ P)
    (Z : Finset (Fin 2 → K)) (zF : ∀ z ∈ Z, eval z F = 0) (zP : ∀ z ∈ Z, eval z P = 0) :
    Z.card ≤ F.totalDegree * P.totalDegree := by
  obtain ⟨d, hd⟩ : ∃ d, F.totalDegree = d := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, Z.card = c := ⟨_, rfl⟩
  rw [hd, hD, hc]
  let V (n : ℕ) := restrictTotalDegree (Fin 2) K n
  let E : V (c+d+D) →ₗ[K] (Z → K) := LinearMap.pi fun z =>
    (MvPolynomial.aeval (z : Fin 2 → K)).toLinearMap.comp (V (c+d+D)).subtype
  have surj : Function.Surjective E := by
    intro f
    have sep (z : Z) := linear_factors (Z.erase z.1) z.1 (notMem_erase _ _)
    choose S deg unit vanish using sep
    let G := ∑ z : Z, (f z / eval z.val (S z)) • S z
    have hG : G ∈ V (c+d+D) := by
      refine Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ ?_
      apply (mem_restrictTotalDegree _ _ _).mpr
      exact ((deg z).trans card_erase_le).trans (by omega)
    refine ⟨⟨G, hG⟩, ?_⟩
    funext w
    change eval w.1 G = f w
    simp only [G, map_sum, smul_eq_C_mul, eval_mul, eval_C]
    rw [sum_eq_single w]
    · exact div_mul_cancel₀ _ (unit w)
    · intro z _ hzw
      have hwz : w.val ≠ z.val := fun h ↦ hzw (Subtype.ext h.symm)
      exact mul_eq_zero_of_right _ (vanish z w.1 (mem_erase.mpr ⟨hwz, w.2⟩))
    · exact fun h ↦ (h (mem_univ w)).elim
  let B : V (c+D) × V (c+d) →ₗ[K] MvPolynomial (Fin 2) K :=
    ((LinearMap.mulLeft K F).comp (V (c+D)).subtype).coprod
      ((LinearMap.mulLeft K P).comp (V (c+d)).subtype)
  have mem (x : V (c+D) × V (c+d)) : B x ∈ V (c+d+D) := by
    apply (mem_restrictTotalDegree _ _ _).mpr
    have h₁ := (mem_restrictTotalDegree _ _ _).mp x.1.2
    have h₂ := (mem_restrictTotalDegree _ _ _).mp x.2.2
    change (F * x.1.1 + P * x.2.1).totalDegree ≤ c+d+D
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by omega)
    · exact (totalDegree_mul _ _).trans (by omega)
  let Φ := LinearMap.codRestrict (V (c+d+D)) B mem
  have sub : LinearMap.range Φ ≤ LinearMap.ker E := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext z
    change eval z.1 (F * x.1.1 + P * x.2.1) = 0
    rw [eval_add, eval_mul, eval_mul, zF z.1 z.2, zP z.1 z.2, zero_mul, zero_mul, add_zero]
  let π : LinearMap.ker Φ →ₗ[K] MvPolynomial (Fin 2) K :=
    (V (c+d)).subtype.comp ((LinearMap.snd K (V (c+D)) (V (c+d))).comp
      (LinearMap.ker Φ).subtype)
  have zero (x : LinearMap.ker Φ) : F * x.1.1.1 + P * x.1.2.1 = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
  have inj : Function.Injective π := by
    intro x y he
    change x.1.2.1 = y.1.2.1 at he
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ hF.ne_zero ?_)) (Subtype.ext he)
    have eq := (zero x).trans (zero y).symm
    rw [he] at eq
    exact add_right_cancel eq
  let J := (LinearMap.mulLeft K F).comp (V c).subtype
  have contained : LinearMap.range π ≤ LinearMap.range J := by
    rintro _ ⟨x, rfl⟩
    have dvd : F ∣ P * x.1.2.1 := by
      refine ⟨-x.1.1.1, ?_⟩
      rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm]
      exact zero x
    obtain ⟨H, hH⟩ := (hF.dvd_or_dvd dvd).resolve_left hP
    have deg : H.totalDegree ≤ c := by
      by_cases h0 : H = 0
      · simp [h0]
      have hb := (mem_restrictTotalDegree _ _ _).mp x.1.2.2
      rw [hH, totalDegree_mul_of_isDomain hF.ne_zero h0] at hb
      omega
    exact ⟨⟨H, (mem_restrictTotalDegree _ _ _).mpr deg⟩, hH.symm⟩
  have kb : finrank K (LinearMap.ker Φ) ≤ finrank K (V c) := by
    rw [← LinearMap.finrank_range_of_inj inj]
    exact (Submodule.finrank_mono contained).trans (LinearMap.finrank_range_le J)
  have rn₁ := LinearMap.finrank_range_add_finrank_ker Φ
  have rn₂ := LinearMap.finrank_range_add_finrank_ker E
  have mono := Submodule.finrank_mono sub
  rw [Module.finrank_prod] at rn₁
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, hc] at rn₂
  have f₁ := plane_dimension K (c+d+D)
  have f₂ := plane_dimension K (c+D)
  have f₃ := plane_dimension K (c+d)
  have f₄ := plane_dimension K c
  have key : (c+d+D+1) * (c+d+D+2) + (c+1) * (c+2)
      = (c+D+1) * (c+D+2) + (c+d+1) * (c+d+2) + 2 * (d * D) := by ring
  dsimp only [V] at kb rn₁ rn₂ mono
  omega

end

end PlaneFacts

/-
# Geometric irreducibility and a uniform exceptional set

For descent, suppose an irreducible equation of degree D factors over an
extension. Apply a linear functional to the coefficients of each factor,
preserving a nonzero coefficient. At a rational point, evaluation commutes
with this operation. Bézout with the original equation bounds the number
of rational zeros by D squared. This part works over arbitrary fields.

In characteristic greater than D, some partial derivative is nonzero.
The plane intersection bound limits the exceptions for this one
derivative, independently of the field and of the sample.
-/

namespace Green68Curve
open MvPolynomial Finset Module
open PlaneFacts
open scoped Classical

noncomputable section

abbrev R2 (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]

/- ## Descent from an extension -/

section
variable {L : Type*} [Field L] [Algebra K L]

/-- A coefficient projection preserves all base-field zeros and does not raise degree. -/
theorem project_coefficients (G : R2 L) (hn : G ≠ 0) :
    ∃ P : R2 K, P ≠ 0 ∧ P.totalDegree ≤ G.totalDegree ∧
      ∀ x : Fin 2 → K, eval (algebraMap K L ∘ x) G = 0 → eval x P = 0 := by
  obtain ⟨u, hu⟩ := MvPolynomial.exists_coeff_ne_zero hn
  obtain ⟨f, hf, _⟩ := Submodule.exists_le_ker_of_notMem
    (show G.coeff u ∉ (⊥ : Submodule K L) by simpa using hu)
  let P : R2 K := ∑ m ∈ G.support, monomial m (f (G.coeff m))
  refine ⟨P, ?_, ?_, ?_⟩
  · have hc : coeff u P = f (G.coeff u) := by
      unfold P
      rw [coeff_sum, sum_eq_single_of_mem u (mem_support_iff.mpr hu)]
      · simp
      · intro m _ hm
        simp [hm]
    intro h
    rw [h, coeff_zero] at hc
    exact hf hc.symm
  · exact totalDegree_finsetSum_le fun m hm ↦
      (totalDegree_monomial_le m _).trans (le_totalDegree hm)
  · intro x hz
    have h : eval x P = f (eval (algebraMap K L ∘ x) G) := by
      unfold P
      rw [map_sum, eval_eq (algebraMap K L ∘ x) G, map_sum]
      apply sum_congr rfl
      intro m _
      rw [eval_monomial]
      change f (G.coeff m) * (∏ i ∈ m.support, x i ^ m i) =
        f (G.coeff m * ∏ i ∈ m.support, algebraMap K L (x i) ^ m i)
      have e : (∏ i ∈ m.support, algebraMap K L (x i) ^ m i) =
          algebraMap K L (∏ i ∈ m.support, x i ^ m i) := by simp only [map_prod, map_pow]
      rw [e, mul_comm (G.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [h, hz, map_zero]

private lemma positive_degree {P : R2 L} (hn : P ≠ 0) (hu : ¬ IsUnit P) :
    0 < P.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : P.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hn he
  apply hu
  exact MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mpr
    ⟨isUnit_iff_ne_zero.mpr hc, Nat.eq_zero_of_le_zero h⟩

/-- Rational zeros on a lower-degree extension equation. -/
theorem extension_zeros (F : R2 K) (hir : Irreducible F) (A : Finset (Fin 2 → K))
    (hz : ∀ x ∈ A, eval x F = 0) (G : R2 L) (hn : G ≠ 0)
    (hd : G.totalDegree < F.totalDegree) :
    (A.filter (fun x ↦ eval (algebraMap K L ∘ x) G = 0)).card ≤ F.totalDegree * G.totalDegree := by
  obtain ⟨P, hp, hdeg, proj⟩ := project_coefficients (K := K) G hn
  have ndvd : ¬ F ∣ P := fun h ↦
    hd.not_ge ((totalDegree_le_of_dvd_of_isDomain h hp).trans hdeg)
  exact (plane_bezout F P (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir) ndvd _
    (fun x hx ↦ hz x (mem_filter.mp hx).1) (fun x hx ↦ proj x (mem_filter.mp hx).2)).trans
      (Nat.mul_le_mul_left _ hdeg)

/-- More than the square of the degree in rational points forces absolute irreducibility. -/
theorem absolute (F : R2 K) (hir : Irreducible F) (A : Finset (Fin 2 → K))
    (hz : ∀ x ∈ A, eval x F = 0) (large : F.totalDegree * F.totalDegree < A.card) :
    Irreducible (MvPolynomial.map (algebraMap K L) F) := by
  let u := algebraMap K L
  have he : (MvPolynomial.map u F).totalDegree = F.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective F u.injective]
  have hn : MvPolynomial.map u F ≠ 0 := fun h ↦
    hir.ne_zero (MvPolynomial.map_injective u u.injective (h.trans (map_zero _).symm))
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    exact (positive_degree hir.ne_zero hir.not_isUnit).ne' (he.symm.trans h0)
  · intro G H e
    by_contra! bad
    have hprod : G * H ≠ 0 := e ▸ hn
    have ng := left_ne_zero_of_mul hprod
    have nh := right_ne_zero_of_mul hprod
    have deg := (congrArg totalDegree e).trans (totalDegree_mul_of_isDomain ng nh)
    rw [deg] at he
    have dg : G.totalDegree < F.totalDegree := by
      have := positive_degree nh bad.2
      omega
    have dh : H.totalDegree < F.totalDegree := by
      have := positive_degree ng bad.1
      omega
    let Z (P : R2 L) := A.filter (fun x ↦ eval (u ∘ x) P = 0)
    have cover : A ⊆ Z G ∪ Z H := by
      intro x hx
      have eq := (MvPolynomial.map_eval u x F).symm
      rw [hz x hx, map_zero, e, eval_mul] at eq
      rcases mul_eq_zero.mp eq with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h⟩)
    apply large.not_ge
    calc
      A.card ≤ (Z G ∪ Z H).card := card_le_card cover
      _ ≤ (Z G).card + (Z H).card := card_union_le _ _
      _ ≤ F.totalDegree * G.totalDegree + F.totalDegree * H.totalDegree :=
        Nat.add_le_add (extension_zeros F hir A hz G ng dg) (extension_zeros F hir A hz H nh dh)
      _ = F.totalDegree * F.totalDegree := by rw [← mul_add, he]

end

/- ## Simple points in one projection -/

lemma partial_degree (F : R2 K) (i : Fin 2) (hd : 0 < F.totalDegree) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hle : (pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le
    intro m hm
    have hc := MvPolynomial.mem_support_iff.mp hm
    rw [coeff_pderiv] at hc
    have hmem : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have h := le_totalDegree hmem
    rw [sum2] at h ⊢
    fin_cases i <;> simp at h <;> omega
  omega

lemma some_partial {p : ℕ} [Fact p.Prime] (F : R2 (ZMod p))
    (hd : 0 < F.totalDegree) (hp : F.totalDegree < p) : ∃ i : Fin 2, pderiv i F ≠ 0 := by
  have hv : F.vars.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    exact hd.ne' (totalDegree_eq_zero_iff_eq_C.mpr (vars_eq_empty_iff_eq_C.mp h))
  obtain ⟨i, hi⟩ := hv
  obtain ⟨m, hm, hm'⟩ := (mem_vars_iff_mem_support i).mp hi
  have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm')
  have hlt := ((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree F i)).trans_lt hp
  have hc : (m i : ZMod p) ≠ 0 := fun h ↦
    hlt.not_ge (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let n := m - Finsupp.single i 1
  have he : n + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
  have hei : n i + 1 = m i := by
    simpa using congrArg (fun s : Fin 2 →₀ ℕ ↦ s i) he
  have hec : (n i : ZMod p) + 1 = m i := by rw [← hei, Nat.cast_add, Nat.cast_one]
  refine ⟨i, ?_⟩
  have hne : coeff n (pderiv i F) ≠ 0 := by
    rw [coeff_pderiv, he, hec]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hc
  intro h
  rw [h, coeff_zero] at hne
  exact hne rfl

/-- At most D(D-1) exceptions for one fixed partial derivative. -/
theorem regular_points (F : R2 K) (hir : Irreducible F) (hd : 0 < F.totalDegree)
    (A : Finset (Fin 2 → K)) (hz : ∀ x ∈ A, eval x F = 0)
    (i : Fin 2) (hn : pderiv i F ≠ 0) :
    ∃ T ⊆ A, A.card ≤ T.card + F.totalDegree * (F.totalDegree - 1) ∧
      ∀ x ∈ T, eval x (pderiv i F) ≠ 0 := by
  let bad (x : Fin 2 → K) := eval x (pderiv i F) = 0
  let T := A.filter fun x ↦ ¬ bad x
  have losses : (A.filter bad).card ≤ F.totalDegree * (F.totalDegree - 1) := by
    have hdeg := partial_degree F i hd
    have ndvd : ¬ F ∣ pderiv i F := fun h ↦
      hdeg.not_ge (totalDegree_le_of_dvd_of_isDomain h hn)
    exact (plane_bezout F (pderiv i F)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir) ndvd (A.filter bad)
      (fun x hx ↦ hz x (mem_filter.mp hx).1) (fun _ hx ↦ (mem_filter.mp hx).2)).trans
        (Nat.mul_le_mul_left _ (by omega))
  refine ⟨T, filter_subset _ _, ?_, fun _ hx ↦ (mem_filter.mp hx).2⟩
  have partition : (A.filter bad).card + T.card = A.card :=
    card_filter_add_card_filter_not (s := A) bad
  omega

theorem normalisation : OMA.R_Green68_green_68_R2_H2_R1.H1 := by
  intro D p _ hd hp F hir deg A hz large
  subst D
  refine ⟨fun L _ _ ↦ absolute F hir A hz large, ?_⟩
  obtain ⟨i, hn⟩ := some_partial F (by omega) hp
  exact ⟨i, regular_points F hir (by omega) A hz i hn⟩

end
end Green68Curve

theorem OMA.solution : OMA.R_Green68_green_68_R2_H2_R1.H1 :=
  Green68Curve.normalisation
