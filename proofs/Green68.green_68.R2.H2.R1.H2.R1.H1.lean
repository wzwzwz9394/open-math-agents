import OMAReductions.R_Green68_green_68_R2_H2_R1_H2_R1

/- Chords through an external centre and the sharp conic size bound. -/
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

open MvPolynomial
section
open Finset
open scoped Classical
variable {K : Type*} [Field K]

/-- An irreducible nonlinear equation cannot contain a full line as a component. -/
lemma fibre_bound (F : MvPolynomial (Fin 2) K) (hir : Irreducible F) (hd : 2 ≤ F.totalDegree)
    (A : Finset (Fin 2 → K)) (hz : ∀ x ∈ A, eval x F = 0) (j : Fin 2) (b : K) :
    (A.filter fun x ↦ x j = b).card ≤ F.totalDegree := by
  have hn : (X j - C b : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro h
    have hh := congrArg totalDegree (sub_eq_zero.mp h)
    simp at hh
  have hdeg : (X j - C b : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans (by simp)
  have ndvd : ¬ F ∣ X j - C b := by
    intro h
    have := (totalDegree_le_of_dvd_of_isDomain h hn).trans hdeg
    omega
  have h := plane_bezout F (X j - C b) (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir)
    ndvd (A.filter fun x ↦ x j = b) (fun x hx ↦ hz x (mem_filter.mp hx).1)
    (fun x hx ↦ by simp [(mem_filter.mp hx).2])
  exact h.trans ((Nat.mul_le_mul_left _ hdeg).trans_eq (Nat.mul_one _))
end
end PlaneFacts

/- Affine point upper bound by tangent jets and Frobenius products. -/
namespace Green68Curve
open MvPolynomial Finset Module
open PlaneFacts
open scoped Classical

noncomputable section

abbrev R2 (K : Type*) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type*} [Field K]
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

end
end Green68Curve


/-
# Multiplicity in the plane Bézout bound

The dimension count follows the underlying plane Bézout proof. In place of
evaluation, use any surjective linear map annihilating the generated ideal.
Jet interpolation will supply this map on the smooth locus.
-/
namespace Green68.Stepanov
open Finset MvPolynomial Module
open scoped Classical
open PlaneFacts

variable {K : Type} [Field K]
abbrev Poly (K : Type) [Field K] := MvPolynomial (Fin 2) K

theorem bezout_rank {ι : Type} [Fintype ι] (F P : Poly K) (hF : Prime F) (hP : ¬ F ∣ P)
    (T : Poly K →ₗ[K] (ι → K)) (onto : Function.Surjective T)
    (zeroT : ∀ x y : Poly K, T (F * x + P * y) = 0) :
    Fintype.card ι ≤ F.totalDegree * P.totalDegree := by
  obtain ⟨d, hd⟩ : ∃ d, F.totalDegree = d := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  rw [hd,hD]
  choose S evalS using fun i : ι ↦ onto (Pi.single i 1)
  let c := univ.sup fun i ↦ (S i).totalDegree
  let V (n : ℕ) := restrictTotalDegree (Fin 2) K n
  let E := T.comp (V (c+d+D)).subtype
  have surj : Function.Surjective E := by
    intro f
    let G := ∑ i : ι, (f i) • S i
    have hG : G ∈ V (c+d+D) := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      apply (mem_restrictTotalDegree _ _ _).mpr
      have h : (S i).totalDegree ≤ c := le_sup (f := fun j ↦ (S j).totalDegree) (mem_univ i)
      omega
    refine ⟨⟨G, hG⟩, ?_⟩
    change T G = f
    ext i
    simp [G, map_sum, evalS, Pi.single_apply]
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
    exact zeroT _ _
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
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_fintype_fun_eq_card] at rn₂
  have f₁ := plane_dimension K (c+d+D)
  have f₂ := plane_dimension K (c+D)
  have f₃ := plane_dimension K (c+d)
  have f₄ := plane_dimension K c
  have key : (c+d+D+1) * (c+d+D+2) + (c+1) * (c+2)
      = (c+D+1) * (c+D+2) + (c+d+1) * (c+d+2) + 2 * (d * D) := by ring
  dsimp only [V] at kb rn₁ rn₂ mono
  omega

abbrev Tangent (K : Type) [Field K] := Derivation K (Poly K) (Poly K)

noncomputable def jet (D : Tangent K) (z : Fin 2 → K) (j : ℕ) : Poly K →ₗ[K] K :=
  (aeval z).toLinearMap.comp (D.toLinearMap ^ j)

@[simp] lemma jet_zero (D : Tangent K) (z : Fin 2 → K) (P : Poly K) :
    jet D z 0 P = eval z P := by
  change aeval z ((D.toLinearMap ^ 0) P) = _
  rw [pow_zero, End.one_apply, aeval_eq_eval]

lemma jet_succ (D : Tangent K) (z : Fin 2 → K) (j : ℕ) (P : Poly K) :
    jet D z (j+1) P = jet D z j (D P) := by
  unfold jet
  rw [pow_succ]
  rfl

lemma jet_const_mul (D : Tangent K) (z : Fin 2 → K) (j : ℕ) (P Q : Poly K)
    (h : D P = 0) : jet D z j (P * Q) = eval z P * jet D z j Q := by
  induction j generalizing Q with
  | zero => simp
  | succ j ih =>
    rw [jet_succ, D.leibniz, h, smul_zero, add_zero, smul_eq_mul, ih, jet_succ]

lemma jet_mul_zero (D : Tangent K) (z : Fin 2 → K) (j : ℕ) (P Q : Poly K)
    (h : ∀ i ≤ j, jet D z i P = 0) : jet D z j (P * Q) = 0 := by
  induction j generalizing P Q with
  | zero => simpa using congrArg (fun a ↦ a * eval z Q) (h 0 le_rfl)
  | succ j ih =>
    rw [jet_succ, D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm Q, map_add,
      ih P (D Q) (fun i hi ↦ h i (by omega)), zero_add]
    apply ih
    exact fun i hi ↦ by rw [← jet_succ]; apply h; omega

variable {p : ℕ} [Fact p.Prime]

lemma jet_frob (D : Tangent (ZMod p)) (z : (Fin 2 → ZMod p)) (j : ℕ) (P Q : Poly (ZMod p)) :
    jet D z j (P ^ p * Q) = eval z P * jet D z j Q := by
  have h : D (P ^ p) = 0 := by
    rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero _ p, zero_mul]
  rw [jet_const_mul _ _ _ _ _ h, map_pow, ZMod.pow_card]

lemma jet_power (D : Tangent (ZMod p)) (z : (Fin 2 → ZMod p)) (L : Poly (ZMod p)) (hz : eval z L = 0)
    (hd : eval z (D L) ≠ 0) (n : ℕ) (hn : n < p) (Q : Poly (ZMod p)) (hq : eval z Q ≠ 0) :
    (∀ i < n, jet D z i (L ^ n * Q) = 0) ∧ jet D z n (L ^ n * Q) ≠ 0 := by
  induction n generalizing Q with
  | zero => simp [hq]
  | succ n ih =>
    let T := L * D Q + (↑(n+1 : ℕ) : Poly (ZMod p)) * D L * Q
    have ht : eval z T ≠ 0 := by
      have non : (↑(n+1 : ℕ) : ZMod p) ≠ 0 := fun e ↦
        (Nat.not_dvd_of_pos_of_lt (by omega) hn) ((ZMod.natCast_eq_zero_iff _ _).mp e)
      simp only [T, map_add, map_mul, map_natCast, hz, zero_mul, zero_add]
      exact mul_ne_zero (mul_ne_zero non hd) hq
    have eq : D (L ^ (n+1) * Q) = L ^ n * T := by
      rw [D.leibniz, D.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul]
      simp only [smul_eq_mul, T]
      ring
    obtain ⟨lo,top⟩ := ih (by omega) T ht
    constructor
    · intro i hi
      cases i with
      | zero => simp [hz]
      | succ i => rw [jet_succ,eq]; exact lo _ (by omega)
    · rwa [jet_succ,eq]

lemma jet_fit (D : Tangent (ZMod p)) (z : (Fin 2 → ZMod p)) (L : Poly (ZMod p)) (hz : eval z L = 0)
    (hd : eval z (D L) ≠ 0) (n : ℕ) (hn : n ≤ p) (f : Fin n → ZMod p) :
    ∃ Q : Poly (ZMod p), ∀ j : Fin n, jet D z j Q = f j := by
  induction n with
  | zero => exact ⟨0, fun j ↦ Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨Q,hQ⟩ := ih (by omega) (fun j ↦ f j.castSucc)
    have h := jet_power D z L hz hd n hn 1 (by simp)
    rw [mul_one] at h
    let a := (f (Fin.last n) - jet D z n Q) / jet D z n (L ^ n)
    refine ⟨Q + a • L ^ n, ?_⟩
    intro j
    rw [map_add, map_smul, smul_eq_mul]
    cases j using Fin.lastCases with
    | last =>
      change jet D z n Q + a * jet D z n (L ^ n) = _
      rw [show a * jet D z n (L ^ n) = _ from div_mul_cancel₀ _ h.2]
      ring
    | cast j =>
      rw [Fin.val_castSucc, h.1 j j.isLt, mul_zero, add_zero]
      exact hQ j

lemma delta (z : (Fin 2 → ZMod p)) : ∃ Q : Poly (ZMod p), eval z Q = 1 ∧ ∀ w : (Fin 2 → ZMod p), w ≠ z → eval w Q = 0 := by
  refine ⟨∏ i, (1 - (X i - C (z i)) ^ (p - 1)), ?_, ?_⟩
  · have hp : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
    simp [hp]
  intro w hw
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  rw [eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr hi)])

theorem jet_bezout (F P : Poly (ZMod p)) (hF : Prime F) (hP : ¬ F ∣ P)
    (D : Tangent (ZMod p)) (hD : D F = 0)
    (Z : Finset ((Fin 2 → ZMod p))) (zF : ∀ z ∈ Z, eval z F = 0)
    (reg : ∀ z ∈ Z, ∃ L : Poly (ZMod p), eval z L = 0 ∧ eval z (D L) ≠ 0)
    (n : ℕ) (hn : n ≤ p) (van : ∀ z ∈ Z, ∀ j < n, jet D z j P = 0) :
    Z.card * n ≤ F.totalDegree * P.totalDegree := by
  let T : Poly (ZMod p) →ₗ[ZMod p] (Z × Fin n → ZMod p) :=
    LinearMap.pi fun x ↦ jet D x.1.1 x.2
  have onto : Function.Surjective T := by
    intro f
    have fit (z : Z) : ∃ Q : Poly (ZMod p), ∀ j : Fin n, jet D z.1 j Q = f (z,j) := by
      obtain ⟨L,hz,hd⟩ := reg z.1 z.2
      exact jet_fit D z.1 L hz hd n hn (fun j ↦ f (z,j))
    choose Q hQ using fit
    choose S hs h0 using delta (p := p)
    refine ⟨∑ z : Z, (S z.1) ^ p * Q z, ?_⟩
    funext ⟨w,j⟩
    change jet D w.1 j (∑ z : Z, (S z.1) ^ p * Q z) = f (w,j)
    rw [map_sum, sum_eq_single w]
    · rw [jet_frob, hs, one_mul, hQ]
    · intro z _ ne
      rw [jet_frob, h0 z.1 w.1 (fun e ↦ ne (Subtype.ext e.symm)), zero_mul]
    · exact fun h ↦ (h (mem_univ w)).elim
  have ker (x y : Poly (ZMod p)) : T (F * x + P * y) = 0 := by
    funext ⟨z,j⟩
    change jet D z.1 j (F * x + P * y) = 0
    rw [map_add, jet_const_mul _ _ _ _ _ hD, zF z.1 z.2, zero_mul, zero_add]
    exact jet_mul_zero D z.1 _ P y (fun i hi ↦ van z.1 z.2 i (hi.trans_lt j.isLt))
  simpa using bezout_rank F P hF hP T onto ker

end Green68.Stepanov


/-
# Dimensions of low-degree functions on a finite subset of an irreducible curve

Bézout identifies the evaluation kernel with multiples of the equation.
-/
namespace Green68.Stepanov
open Finset MvPolynomial Module
open scoped Classical
open PlaneFacts

variable {K : Type} [Field K]
noncomputable abbrev V (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

noncomputable def ev (Z : Finset (Fin 2 → K)) : Poly K →ₗ[K] (Z → K) :=
  LinearMap.pi fun z ↦ (aeval z.val).toLinearMap

@[simp] lemma ev_apply (Z : Finset (Fin 2 → K)) (Q : Poly K) (z : Z) :
    ev Z Q z = eval z.val Q := by
  change aeval z.val Q = _
  rw [aeval_eq_eval]

noncomputable abbrev imageSpace (Z : Finset (Fin 2 → K)) (k : ℕ) :=
  LinearMap.range ((ev Z).comp (V K k).subtype)

noncomputable def dim (Z : Finset (Fin 2 → K)) (k : ℕ) := finrank K (imageSpace Z k)

theorem dimension (F : Poly K) (hF : Prime F) {d : ℕ} (hd : F.totalDegree = d)
    (Z : Finset (Fin 2 → K)) (hz : ∀ z ∈ Z, eval z F = 0)
    (k : ℕ) (size : d * (k + d) < Z.card) :
    d * k ≤ dim Z (k + d) ∧ dim Z (k + d) ≤ d * (k + d + 2) := by
  let E := (ev Z).comp (V K (k+d)).subtype
  let L := (LinearMap.mulLeft K F).comp (V K k).subtype
  have mem (v : V K k) : L v ∈ V K (k+d) := by
    have hv := (mem_restrictTotalDegree _ _ _).mp v.2
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_mul F v.1).trans (by omega)
  let J := LinearMap.codRestrict (V K (k+d)) L mem
  have inj : Function.Injective J := by
    intro u v e
    exact Subtype.ext (mul_left_cancel₀ hF.ne_zero
      (show F * u.1 = F * v.1 from congrArg Subtype.val e))
  have eq : LinearMap.ker E = LinearMap.range J := by
    ext u
    constructor
    · intro hu
      have van (z) (h : z ∈ Z) : eval z u.1 = 0 := by
        have hh : ev Z u.1 ⟨z,h⟩ = 0 := congrFun (LinearMap.mem_ker.mp hu) ⟨z,h⟩
        simpa using hh
      have hdeg := (mem_restrictTotalDegree _ _ _).mp u.2
      have dvd : F ∣ u.val := by
        by_contra hn
        exact size.not_ge ((plane_bezout F u.val hF hn Z hz van).trans
          (Nat.mul_le_mul hd.le hdeg))
      obtain ⟨Q,hQ⟩ := dvd
      have deg : Q.totalDegree ≤ k := by
        by_cases hzero : Q = 0
        · simp [hzero]
        rw [hQ,totalDegree_mul_of_isDomain hF.ne_zero hzero] at hdeg
        omega
      exact ⟨⟨Q,(mem_restrictTotalDegree _ _ _).mpr deg⟩,Subtype.ext hQ.symm⟩
    · rintro ⟨v,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext z
      change ev Z (F * v.1) z = 0
      rw [ev_apply,eval_mul,hz _ z.2,zero_mul]
  have rn := LinearMap.finrank_range_add_finrank_ker E
  rw [eq,LinearMap.finrank_range_of_inj inj] at rn
  change dim Z (k+d) + finrank K (V K k) = finrank K (V K (k+d)) at rn
  have a := plane_dimension K (k+d)
  have b := plane_dimension K k
  have key : (k+d+1) * (k+d+2) = (k+1)*(k+2) + 2*(d*k) + d*(d+3) := by ring
  have key' : 2 * (d * (k+d+2)) = 2*(d*k) + d*(d+3) + d*(d+1) := by ring
  dsimp only [V] at rn
  omega

lemma lift_basis (Z : Finset (Fin 2 → K)) (k : ℕ) :
    ∃ A : Fin (dim Z k) → Poly K, (∀ i, (A i).totalDegree ≤ k) ∧
      ∀ g : Fin (dim Z k) → K, (∀ z : Z, ∑ i, g i * eval z.val (A i) = 0) →
        ∀ i, g i = 0 := by
  let b := Module.finBasis K (imageSpace Z k)
  have rep (i : Fin (dim Z k)) : ∃ v : V K k, ev Z v.val = (b i).val := (b i).property
  choose A hA using rep
  refine ⟨fun i ↦ (A i).val, fun i ↦ (mem_restrictTotalDegree _ _ _).mp (A i).2, ?_⟩
  intro g hg
  apply Fintype.linearIndependent_iff.mp b.linearIndependent g
  apply Subtype.ext
  change (imageSpace Z k).subtype (∑ i, g i • b i) = 0
  rw [map_sum]
  funext z
  simp only [map_smul, Submodule.subtype_apply, ← hA, Finset.sum_apply,
    Pi.smul_apply, ev_apply, smul_eq_mul, Pi.zero_apply]
  exact hg z

lemma annihilate {ι : Type} [Fintype ι] (Z : Finset (Fin 2 → K)) (k n : ℕ)
    (H : Fin n → ι → Poly K) (deg : ∀ j i, (H j i).totalDegree ≤ k)
    (bound : n * dim Z k < Fintype.card ι) :
    ∃ g : ι → K, g ≠ 0 ∧ ∀ j : Fin n, ∀ z : Z, ∑ i, g i * eval z.val (H j i) = 0 := by
  let W := imageSpace Z k
  have mem (j : Fin n) (i : ι) : ev Z (H j i) ∈ W :=
    ⟨⟨H j i,(mem_restrictTotalDegree _ _ _).mpr (deg j i)⟩,rfl⟩
  let w (j : Fin n) (i : ι) : W := ⟨_,mem j i⟩
  let T : (ι → K) →ₗ[K] (Fin n → W) :=
    { toFun := fun g j ↦ ∑ i, g i • w j i
      map_add' := by intro x y; funext j; simp [add_smul,sum_add_distrib]
      map_smul' := by intro a x; funext j; simp [smul_sum, mul_smul] }
  have sz : finrank K (Fin n → W) < finrank K (ι → K) := by
    rw [Module.finrank_pi,Module.finrank_pi_fintype]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact bound
  obtain ⟨g,hg,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) sz)
  refine ⟨g,ne,?_⟩
  intro j z
  have he : W.subtype (∑ i, g i • w j i) = 0 :=
    congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hg) j)
  rw [map_sum] at he
  simpa [w] using congrFun he z

end Green68.Stepanov


/-
# Frobenius products and high contact

On a smooth rational point the p-th power factors can be frozen to scalars
in all jets. A polynomial of degree less than p/d with p zero jets there is
a multiple of the curve equation, by multiplicity Bézout.
-/
namespace Green68.Stepanov
open Finset MvPolynomial Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma deg_smul (a : ZMod p) (Q : Poly (ZMod p)) :
    (a • Q).totalDegree ≤ Q.totalDegree := by
  rw [smul_eq_C_mul]
  exact (totalDegree_mul _ _).trans (by simp)

theorem tensor_independent (F : Poly (ZMod p)) (hF : Prime F)
    (D : Tangent (ZMod p)) (hD : D F = 0)
    (Z : Finset ((Fin 2 → ZMod p))) (zF : ∀ z ∈ Z, eval z F = 0)
    (reg : ∀ z ∈ Z, ∃ L : Poly (ZMod p), eval z L = 0 ∧ eval z (D L) ≠ 0)
    {r : ℕ} (hr : F.totalDegree * r < p)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → Poly (ZMod p)) (B : κ → Poly (ZMod p))
    (deg : ∀ i, (A i).totalDegree ≤ r)
    (ha : ∀ a : ι → ZMod p, (∀ z : Z, ∑ i, a i * eval z.val (A i) = 0) → ∀ i, a i = 0)
    (hb : ∀ b : κ → ZMod p, (∀ z : Z, ∑ i, b i * eval z.val (B i) = 0) → ∀ i, b i = 0)
    (g : ι × κ → ZMod p) (ne : g ≠ 0) :
    ¬ F ∣ ∑ i : ι × κ, g i • (B i.2 ^ p * A i.1) := by
  rintro ⟨Q,hQ⟩
  have freeze (z : Z) (i : ι) : ∑ j, g (i,j) * eval z.val (B j) = 0 := by
    let a (i : ι) := ∑ j, g (i,j) * eval z.val (B j)
    let H := ∑ i, a i • A i
    have bound : H.totalDegree ≤ r := totalDegree_finsetSum_le
      (fun i _ ↦ (deg_smul _ _).trans (deg i))
    have vanish (l : ℕ) : jet D z.val l H = 0 := by
      have e := congrArg (jet D z.val l) hQ
      rw [jet_const_mul _ _ _ _ _ hD, zF _ z.property, zero_mul] at e
      simp only [map_sum,map_smul,smul_eq_mul,jet_frob,Fintype.sum_prod_type] at e
      simpa only [H, a, map_sum, map_smul, smul_eq_mul, sum_mul, mul_assoc] using e
    have dvd : F ∣ H := by
      by_contra hn
      have h := jet_bezout F H hF hn D hD {z.val}
        (by simpa using zF z.val z.property)
        (by simpa using reg z.val z.property)
        p le_rfl (by simpa using show ∀ i < p, jet D z.val i H = 0 from fun i _ ↦ vanish i)
      rw [card_singleton, one_mul] at h
      exact hr.not_ge (h.trans (Nat.mul_le_mul_left _ bound))
    apply ha a _ i
    intro w
    obtain ⟨T,hT⟩ := dvd
    have eh : eval w.val H = 0 := by rw [hT,eval_mul,zF _ w.property,zero_mul]
    simpa [H,smul_eq_C_mul] using eh
  apply ne
  funext i
  exact hb (fun j ↦ g (i.1,j)) (fun z ↦ freeze z i.1) i.2

end Green68.Stepanov


/- Tangent differentiation increases the degree by at most the equation degree. -/
namespace Green68.Stepanov
open MvPolynomial Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

lemma partial_le (P : Poly (ZMod p)) (i : Fin 2) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  by_cases h : 0 < P.totalDegree
  · exact (Green68Curve.partial_degree P i h).le
  have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos h)
  rw [eq,pderiv_C,totalDegree_zero]
  exact Nat.zero_le _

theorem tangent (F : Poly (ZMod p)) (i : Fin 2) :
    ∃ D : Tangent (ZMod p), D F = 0 ∧
    (∀ P : Poly (ZMod p), (D P).totalDegree ≤ P.totalDegree + F.totalDegree) ∧
    ∀ z : (Fin 2 → ZMod p), eval z (pderiv i F) ≠ 0 → ∃ L : Poly (ZMod p), eval z L = 0 ∧ eval z (D L) ≠ 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  let D : Tangent (ZMod p) := pderiv i F • pderiv j - pderiv j F • pderiv i
  have eq (P : Poly (ZMod p)) : D P = pderiv i F * pderiv j P - pderiv j F * pderiv i P := by
    simp [D]
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [eq,mul_comm,sub_self]
  · intro P
    rw [eq]
    apply (totalDegree_sub _ _).trans
    rw [add_comm]
    exact max_le ((totalDegree_mul _ _).trans (Nat.add_le_add (partial_le _ _) (partial_le _ _)))
      ((totalDegree_mul _ _).trans (Nat.add_le_add (partial_le _ _) (partial_le _ _)))
  · intro z h
    refine ⟨X j - C (z j), by simp, ?_⟩
    rw [eq,map_sub,map_sub,map_sub,pderiv_X_self,pderiv_X_of_ne hj]
    simpa using h

lemma iter_degree (D : Tangent (ZMod p)) (d : ℕ)
    (hD : ∀ P : Poly (ZMod p), (D P).totalDegree ≤ P.totalDegree + d)
    (n : ℕ) (P : Poly (ZMod p)) :
    ((D.toLinearMap ^ n) P).totalDegree ≤ P.totalDegree + n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',End.mul_apply,Nat.succ_mul,← add_assoc]
    exact (hD _).trans (Nat.add_le_add_right ih _)

end Green68.Stepanov


/-
# Stepanov's point bound for irreducible plane curves

A degree cut-off on the first factors ensures independence of their
products with p-th powers. On rational points the jets of those products
can be computed in a much smaller degree. Choose a nonzero combination
annihilating the first n jets and count its intersections.
-/
namespace Green68.Stepanov
open Finset MvPolynomial Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

theorem regular_bound (F : Poly (ZMod p)) (hF : Prime F) {d : ℕ} (hd : F.totalDegree = d)
    (D : Tangent (ZMod p)) (hD : D F = 0)
    (grow : ∀ P : Poly (ZMod p), (D P).totalDegree ≤ P.totalDegree + d)
    (Z : Finset ((Fin 2 → ZMod p))) (zF : ∀ z ∈ Z, eval z F = 0)
    (reg : ∀ z ∈ Z, ∃ L : Poly (ZMod p), eval z L = 0 ∧ eval z (D L) ≠ 0)
    (r m n : ℕ) (hn : n ≤ p) (hr : d * (r + d) < p)
    (rank : n * (d * (r + d + m + d + n * d + 2)) < (d * r) * (d * m))
    (size : d * (r + d + m + d + n * d) < Z.card) :
    Z.card * n ≤ d * (p * (m + d) + (r + d)) := by
  let k := r + d + m + d + n * d
  have ra := (dimension F hF hd Z zF r
    ((Nat.mul_le_mul_left d (by omega)).trans_lt size)).1
  have rb := (dimension F hF hd Z zF m
    ((Nat.mul_le_mul_left d (by omega)).trans_lt size)).1
  have rc : dim Z k ≤ d * (k + 2) := by
    have e : r + d + m + n * d + d = k := by unfold k; omega
    have h := (dimension F hF hd Z zF (r+d+m+n*d) (by rw [e]; exact size)).2
    rwa [e] at h
  obtain ⟨A,da,ha⟩ := lift_basis Z (r+d)
  obtain ⟨B,db,hb⟩ := lift_basis Z (m+d)
  let I := Fin (dim Z (r+d)) × Fin (dim Z (m+d))
  let H (j : Fin n) (i : I) := B i.2 * (D.toLinearMap ^ (j : ℕ)) (A i.1)
  have low (j : Fin n) (i : I) : (H j i).totalDegree ≤ k := by
    have h := (iter_degree D d grow j.val (A i.1)).trans
      (Nat.add_le_add (da i.1) (Nat.mul_le_mul_right _ j.isLt.le))
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add (db i.2) h).trans (by unfold k; omega))
  have bound : n * dim Z k < Fintype.card I := by
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ rc).trans_lt (rank.trans_le (Nat.mul_le_mul ra rb))
  obtain ⟨g,ne,van⟩ := annihilate Z k n H low bound
  let P := ∑ i : I, g i • (B i.2 ^ p * A i.1)
  have non : ¬ F ∣ P :=
    tensor_independent F hF D hD Z zF reg (by rwa [hd] : F.totalDegree * (r + d) < p)
      A B da ha hb g ne
  have deg : P.totalDegree ≤ p * (m + d) + (r + d) := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (deg_smul _ _).trans ((totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (db i.2))) (da i.1)))
  have contact (z) (hz : z ∈ Z) (j) (hj : j < n) : jet D z j P = 0 := by
    have e := van ⟨j,hj⟩ ⟨z,hz⟩
    simp only [H,eval_mul] at e
    simp only [P,map_sum,map_smul,smul_eq_mul,jet_frob]
    simpa only [jet, LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_eq_eval] using e
  exact (jet_bezout F P hF non D hD Z zF reg n hn contact).trans (Nat.mul_le_mul hd.le deg)

theorem point (F : Poly (ZMod p)) (hi : Irreducible F) {d : ℕ} (hd : F.totalDegree = d)
    (hd2 : 2 ≤ d) (hp : d < p) (r m n : ℕ) (hn : n ≤ p) (hr : d * (r + d) < p)
    (rank : n * (d * (r + d + m + d + n * d + 2)) < (d * r) * (d * m))
    (A : Finset (Fin 2 → ZMod p)) (hz : ∀ z ∈ A, eval z F = 0) :
    ∃ a : ℕ, A.card ≤ a + d * (d - 1) ∧
      (a ≤ d * (r + d + m + d + n * d) ∨ a * n ≤ d * (p * (m + d) + (r + d))) := by
  obtain ⟨i,hi'⟩ := Green68Curve.some_partial F (by omega) (by omega)
  obtain ⟨Z,sub,large,good⟩ := Green68Curve.regular_points F hi (by omega) A hz i hi'
  rw [hd] at large
  refine ⟨Z.card,large,or_iff_not_imp_left.mpr ?_⟩
  intro size
  obtain ⟨D,hD,grow,reg⟩ := tangent F i
  rw [hd] at grow
  exact regular_bound F (UniqueFactorizationMonoid.irreducible_iff_prime.mp hi) hd D hD grow Z
    (fun z h ↦ hz z (sub h)) (fun z h ↦ reg z (good z h)) r m n hn hr rank (lt_of_not_ge size)

end Green68.Stepanov



/-
# A uniform square-root upper bound

Take s = floor(sqrt p) and k = floor(s/(2d)). At k ≥ 3 use the first
dk jets. Below this range count points fibre by fibre.
-/
namespace Green68.Stepanov
open Finset MvPolynomial
open scoped Classical
open PlaneFacts

lemma rank_room (d k : ℕ) (hd : 2 ≤ d) (hk : 3 ≤ k) :
    (d*k) * (d * (2*d*k^2 + d + (k+d) + d + d*k*d + 2)) <
      (d*(2*d*k^2)) * (d*(k+d)) := by
  have h : 3*d + k + d*k*d + 2 < 2*d*k*d := by
    have t : 3*d + 3 + 2 < 3*d^2 := by nlinarith
    have s := Nat.mul_le_mul_right (k-3) (show 1 ≤ d^2 by nlinarith)
    have e : 3 * d^2 + d^2 * (k-3) = d^2 * k := by
      rw [mul_comm 3, ← mul_add, Nat.add_sub_of_le hk]
    have e' : 3 + (k-3) = k := Nat.add_sub_of_le hk
    linarith
  have w := Nat.mul_lt_mul_of_pos_left h (show 0 < d^2*k by positivity)
  linarith only [w]

lemma root_arithmetic {d k s p a : ℕ} (hd : 2 ≤ d) (hk : 3 ≤ k)
    (lo : 2*d*k ≤ s) (hi : s < 2*d*(k+1))
    (sqle : s*s ≤ p) (up : p ≤ s*(s+2))
    (ha : a ≤ d * (2*d*k^2 + d + (k+d) + d + (d*k)*d) ∨
      a * (d*k) ≤ d * (p * ((k+d)+d) + (2*d*k^2 + d))) :
    a + d * (d - 1) ≤ p + 7*d^2*s := by
  have sd : 3*d ≤ d*k := by simpa [mul_comm] using Nat.mul_le_mul_left d hk
  have six : 6*d ≤ s := by linarith
  have hr : d * (2*d*k^2+d) ≤ p := by
    have h := Nat.mul_le_mul lo lo
    have t := Nat.mul_le_mul_left (d^2) (show 1 ≤ k^2 by nlinarith)
    linarith
  have loss : d * (d - 1) ≤ d^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have d2 : 4 ≤ d^2 := by nlinarith
  have h4 := Nat.mul_le_mul_left (d^2) (show 4 ≤ s by omega)
  rcases ha with h | h
  · have h1 := Nat.mul_le_mul_left (d^2) lo
    have h3 := Nat.mul_le_mul_left (d*k) (show 1 ≤ d^2 by omega)
    linarith only [h,hr,loss,h1,h3,h4,Nat.zero_le (d*k),Nat.zero_le (d^2)]
  have h3 : p ≤ 3*(d*k)*s := by
    have le : s+2 ≤ 3*(d*k) := by linarith
    exact up.trans (by rw [mul_comm (3*(d*k))]; exact Nat.mul_le_mul_left _ le)
  have h6 := Nat.mul_le_mul_left (2*d^2+1) h3
  have h7 := Nat.mul_le_mul_left s d2
  have h8 : a ≤ p + (2*d^2+1)*3*s := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d*k by positivity)
    linarith only [h,hr,h6]
  linarith only [loss,h4,h7,h8]

theorem square_root_bound {p : ℕ} [Fact p.Prime] (F : Poly (ZMod p)) (hi : Irreducible F)
    {d : ℕ} (hd : F.totalDegree = d) (hd2 : 2 ≤ d)
    (A : Finset (Fin 2 → ZMod p)) (hz : ∀ z ∈ A, eval z F = 0) :
    A.card ≤ p + 7 * d ^ 2 * Nat.sqrt p := by
  let s := Nat.sqrt p
  have low : s*s ≤ p := Nat.sqrt_le _
  have up : p ≤ s*(s+2) := by
    have h : p < (s+1)*(s+1) := Nat.lt_succ_sqrt p
    linarith
  let k := s / (2*d)
  have lo : 2*d*k ≤ s := Nat.mul_div_le _ _
  have top : s < 2*d*(k+1) := Nat.lt_mul_div_succ _ (by omega)
  by_cases hk : 3 ≤ k
  · have sd : 3*d ≤ d*k := by simpa [mul_comm] using Nat.mul_le_mul_left d hk
    have hr : d * (2*d*k^2 + d) < p := by
      have h := Nat.mul_le_mul lo lo
      have t := Nat.mul_le_mul_left (d^2) (show 1 ≤ k^2 by nlinarith)
      linarith only [h,t,low,show 0 < d^2 by positivity]
    have hs : s ≤ p := Nat.sqrt_le_self _
    have dp : d < p := by linarith
    have dn : d*k ≤ p := by linarith
    obtain ⟨a,h,b⟩ := point F hi hd hd2 dp (2*d*k^2) (k+d) (d*k) dn hr
      (rank_room d k hd2 hk) A hz
    exact h.trans (root_arithmetic hd2 hk lo top low up b)
  · have sl : s+2 ≤ 7*d := by
      have t := Nat.mul_le_mul_left (2*d) (show k+1 ≤ 3 by omega)
      linarith
    have le : p ≤ s * (7*d) := up.trans (Nat.mul_le_mul_left _ sl)
    have hf : Set.MapsTo (fun z : Fin 2 → ZMod p ↦ z 0) A (univ : Finset (ZMod p)) :=
      fun z _ ↦ mem_univ _
    rw [card_eq_sum_card_fiberwise hf]
    calc
      _ ≤ ∑ _ : ZMod p, d := by
        apply sum_le_sum
        intro b _
        convert (fibre_bound F hi (by omega) A hz 0 b).trans hd.le using 2
        all_goals congr 1
      _ = p * d := by simp [ZMod.card]
      _ ≤ _ := by
        change p * d ≤ p + 7 * d^2 * s
        linarith only [Nat.mul_le_mul_right d le, Nat.zero_le p]

end Green68.Stepanov

theorem OMA.solution : OMA.R_Green68_green_68_R2_H2_R1_H2_R1.H1 := by
  classical
  intro p _ F hi hd
  exact Green68.Stepanov.square_root_bound F hi rfl hd _ (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
