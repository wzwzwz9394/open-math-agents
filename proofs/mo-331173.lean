import OMAStatements.S_mo_331173
import Mathlib

namespace Aux331173

open OMA.S_mo_331173

section alg
variable {K : Type} [Field K] {p q : ℕ}

lemma eval_eq (v : Fin 3 → K) :
    MvPolynomial.eval v (equation p q K) = v 1 ^ p * v 2 ^ (q - p) - v 0 ^ q := by
  simp [equation]

lemma param_smul (hpq : p < q) (c : K) (a : Fin 2 → K) : param p q (c • a) = c ^ q • param p q a := by
  ext i
  fin_cases i <;> simp [param, mul_pow, ← pow_sub_mul_pow c hpq.le] <;> ring

lemma param_ne {a : Fin 2 → K} (ha : a ≠ 0) : param p q a ≠ 0 := by
  intro h
  apply ha
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [param] at h1 h2
  ext i
  fin_cases i
  · exact h2.1
  · exact h1.1

lemma param_eq (a : Fin 2 → K) : MvPolynomial.eval (param p q a) (equation p q K) = 0 := by
  rw [eval_eq]
  simp only [param, Matrix.cons_val]
  ring

lemma eval_smul' (hpq : p < q) (c : K) (v : Fin 3 → K) :
    MvPolynomial.eval (c • v) (equation p q K) = c ^ q * MvPolynomial.eval v (equation p q K) := by
  rw [eval_eq, eval_eq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← pow_mul_pow_sub c hpq.le]; ring

lemma eval_rep (hpq : p < q) (v : Fin 3 → K) (hv : v ≠ 0) :
    MvPolynomial.eval (Projectivization.mk K v hv).rep (equation p q K) = 0 ↔
      MvPolynomial.eval v (equation p q K) = 0 := by
  obtain ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← h, Units.smul_def, eval_smul' hpq]
  simp

/-- The normalisation map. -/
def nu (p q : ℕ) (hpq : p < q) : Line K → Curve p q K :=
  Projectivization.lift
    (fun a => ⟨Projectivization.mk K (param p q a.1) (param_ne a.2),
      (eval_rep hpq _ _).2 (param_eq _)⟩) fun a b t h => Subtype.ext <|
    (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨t ^ q, by rw [h, param_smul hpq]⟩

lemma nu_mk (hpq : p < q) (a : Fin 2 → K) (ha : a ≠ 0) :
    (nu p q hpq (Projectivization.mk K a ha)).1 =
      Projectivization.mk K (param p q a) (param_ne ha) := rfl

lemma nu_norm (hpq : p < q) : IsNormalisation (nu (K := K) p q hpq) :=
  fun _ ha => ⟨param_ne ha, rfl⟩

lemma eq_of_pow (hc : Nat.Coprime p q) (hp : 0 < p) {x y : K} (h1 : x ^ p = y ^ p) (h2 : x ^ q = y ^ q) :
    x = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [hp.ne'] using h1
  · rw [← div_eq_one_iff_eq hy, ← pow_eq_one_iff_of_coprime hc]
    simp [div_pow, h1, h2, hy]

lemma parallel {n : ℕ} {v w : Fin n → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk K v hv = Projectivization.mk K w hw ↔ ∀ i j, v i * w j = v j * w i := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    refine ⟨v j / w j, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hj]
    exact h j i

lemma nu_inj (hc : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q) :
    Function.Injective (nu (K := K) p q hpq) := by
  intro A B
  induction A using Projectivization.ind with
  | h a ha =>
  induction B using Projectivization.ind with
  | h b hb =>
  intro h
  have h' := congrArg Subtype.val h
  rw [nu_mk, nu_mk, parallel] at h'
  have e : (a 0 * b 1) ^ q = (a 1 * b 0) ^ q := by simpa [param, mul_pow] using h' 2 1
  have f := h' 2 0
  simp only [param, Matrix.cons_val] at f
  rw [← pow_mul_pow_sub (a 0) hpq.le, ← pow_mul_pow_sub (b 0) hpq.le] at f
  have key : a 0 * b 1 = a 1 * b 0 := by
    by_cases h0 : a 0 * b 0 = 0
    · have hq : q ≠ 0 := by omega
      rcases mul_eq_zero.1 h0 with h0 | h0
      · simpa [h0, hq] using e.symm
      · simpa [h0, hq] using e
    · exact eq_of_pow hc hp (mul_left_cancel₀ (pow_ne_zero (q - p) h0) (by linear_combination f)) e
  rw [parallel]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [key]

lemma nu_surj (hc : Nat.Coprime p q) (hpq : p < q) :
    Function.Surjective (nu (K := K) p q hpq) := by
  rintro ⟨P, hP⟩
  induction P with
  | h v hv =>
  rw [eval_rep hpq, eval_eq, sub_eq_zero] at hP
  have hd : q - p ≠ 0 := by omega
  obtain ⟨w, hw, c, e⟩ : ∃ w : Fin 2 → K, w ≠ 0 ∧ ∃ c : K, c • param p q w = v := by
    by_cases h2 : v 2 = 0
    · have h0 : v 0 = 0 := by
        rw [h2, zero_pow hd, mul_zero] at hP
        exact (pow_eq_zero_iff (by omega)).1 hP.symm
      refine ⟨![0, 1], by simp, v 1, ?_⟩
      ext i
      fin_cases i <;> simp [param, h0, h2, hd, show q ≠ 0 by omega]
    · obtain ⟨t, ht2, ht1⟩ := (pow_eq_pow_iff_of_coprime hc).1 (show (v 1 / v 2) ^ p = (v 0 / v 2) ^ q by
        rw [div_pow, div_pow, ← hP, ← pow_mul_pow_sub (v 2) hpq.le,
          mul_div_mul_right _ _ (pow_ne_zero _ h2)])
      refine ⟨![1, t], by simp, v 2, ?_⟩
      ext i
      fin_cases i <;> simp [param, ← ht1, ← ht2] <;> field_simp
  refine ⟨Projectivization.mk K w hw, Subtype.ext ?_⟩
  rw [nu_mk]
  exact ((Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨c, e⟩).symm

lemma eval_d (v : Fin 3 → K) (i : Fin 3) :
    MvPolynomial.eval v (MvPolynomial.pderiv i (equation p q K)) =
      ![-(q * v 0 ^ (q - 1)), p * v 1 ^ (p - 1) * v 2 ^ (q - p),
        ((q - p : ℕ) : K) * v 2 ^ (q - p - 1) * v 1 ^ p] i := by
  fin_cases i <;>
  simp [equation, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow] <;>
  ring

lemma smooth_iff (hp : 0 < p) (hpq : p < q) : IsSmoothCurve p q K ↔ q = 2 := by
  constructor
  · intro h
    by_contra hq
    have h1 : q - 1 ≠ 0 := by omega
    have h2 : q - p ≠ 0 := by omega
    have h3 : q ≠ 0 := by omega
    by_cases hp2 : 2 ≤ p
    · have hv : (![0, 0, 1] : Fin 3 → K) ≠ 0 := by simp
      obtain ⟨c, hr⟩ := Projectivization.exists_smul_eq_mk_rep K _ hv
      refine h ⟨_, (eval_rep hpq _ hv).2 (by simp [eval_eq, hp.ne', h3])⟩ fun i => ?_
      fin_cases i <;> simp [← hr, eval_d, hp.ne', h1, show p - 1 ≠ 0 by omega]
    · have hv : (![0, 1, 0] : Fin 3 → K) ≠ 0 := by simp
      obtain ⟨c, hr⟩ := Projectivization.exists_smul_eq_mk_rep K _ hv
      refine h ⟨_, (eval_rep hpq _ hv).2 (by simp [eval_eq, h2, h3])⟩ fun i => ?_
      fin_cases i <;> simp [← hr, eval_d, h1, h2, show q - p - 1 ≠ 0 by omega]
  · rintro rfl ⟨P, hP⟩ hs
    obtain rfl : p = 1 := by omega
    have h1 := hs 1
    have h2 := hs 2
    simp [eval_d] at h1 h2
    simp [eval_eq, h1, h2] at hP
    exact P.rep_nonzero (funext fun i => by fin_cases i <;> assumption)

end alg

section top
variable {p q : ℕ}

lemma param_cont : Continuous (param p q : (Fin 2 → ℂ) → Fin 3 → ℂ) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_apply 0).pow _).mul ((continuous_apply 1).pow _)
  · exact (continuous_apply 1).pow _
  · exact (continuous_apply 0).pow _

lemma mk_cont (n : ℕ) :
    Continuous (fun v : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) :=
  continuous_coinduced_rng

lemma nu_cont (hpq : p < q) : Continuous (nu (K := ℂ) p q hpq) := by
  apply continuous_coinduced_dom.2
  apply Continuous.subtype_mk
  exact (mk_cont 3).comp (Continuous.subtype_mk (param_cont.comp continuous_subtype_val)
    (fun a => param_ne a.2))

lemma sph_ne (a : Metric.sphere (0 : Fin 2 → ℂ) 1) : a.1 ≠ 0 := by
  intro h
  have := a.2
  rw [h] at this
  simp at this

lemma nu_closed (hpq : p < q) : IsClosedMap (nu (K := ℂ) p q hpq) := by
  intro A hA
  have hcl : IsClosed (((fun v : {v : Fin 3 → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2)) ⁻¹'
      (Subtype.val '' (nu (K := ℂ) p q hpq '' A))) := by
    let T : Set ({v : Fin 3 → ℂ // v ≠ 0} × Metric.sphere (0 : Fin 2 → ℂ) 1) :=
      {x | (∀ i j, x.1.1 i * param p q x.2.1 j = x.1.1 j * param p q x.2.1 i) ∧
        Projectivization.mk ℂ x.2.1 (sph_ne x.2) ∈ A}
    have hT : IsClosed T := by
      apply IsClosed.and
      · simp only [Set.setOf_forall]
        refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
        have c1 : ∀ i, Continuous fun x : {v : Fin 3 → ℂ // v ≠ 0} × Metric.sphere (0 : Fin 2 → ℂ) 1 =>
          x.1.1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
        have c2 : ∀ i, Continuous fun x : {v : Fin 3 → ℂ // v ≠ 0} × Metric.sphere (0 : Fin 2 → ℂ) 1 =>
          param p q x.2.1 i := fun i => (continuous_apply i).comp
            (param_cont.comp (continuous_subtype_val.comp continuous_snd))
        exact isClosed_eq ((c1 i).mul (c2 j)) ((c1 j).mul (c2 i))
      · exact hA.preimage ((mk_cont 2).comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) (fun x => sph_ne x.2)))
    have himg := isClosedMap_fst_of_compactSpace T hT
    convert himg using 1
    ext v
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, h⟩
      induction B using Projectivization.ind with
      | h b hb =>
      have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
      have hs : (‖b‖ : ℂ)⁻¹ • b ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ hn]
      have he : Projectivization.mk ℂ ((‖b‖ : ℂ)⁻¹ • b) (sph_ne ⟨_, hs⟩) = Projectivization.mk ℂ b hb :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, rfl⟩
      refine ⟨(v, ⟨_, hs⟩), ⟨?_, ?_⟩, rfl⟩
      · apply (parallel v.2 (param_ne (sph_ne ⟨_, hs⟩))).1
        rw [← nu_mk hpq _ (sph_ne ⟨_, hs⟩), he]
        exact h.symm
      · show Projectivization.mk ℂ _ _ ∈ A
        rw [he]; exact hB
    · rintro ⟨⟨v', a⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨_, ⟨_, h2, rfl⟩, ?_⟩
      rw [nu_mk]
      exact ((parallel v'.2 (param_ne (sph_ne a))).2 h1).symm
  have hcl' : IsClosed (Subtype.val '' (nu (K := ℂ) p q hpq '' A)) :=
    isClosed_coinduced.2 hcl
  have := hcl'.preimage (continuous_subtype_val (p := fun P : Projectivization ℂ (Fin 3 → ℂ) =>
    MvPolynomial.eval P.rep (equation p q ℂ) = 0))
  rwa [Set.preimage_image_eq _ Subtype.val_injective] at this

/-- The homeomorphism. -/
noncomputable def nuHomeo (hc : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q) : Line ℂ ≃ₜ Curve p q ℂ :=
  (Equiv.ofBijective _ ⟨nu_inj hc hp hpq, nu_surj hc hpq⟩).toHomeomorphOfContinuousClosed
    (nu_cont hpq) (nu_closed hpq)

end top

end Aux331173

open Aux331173 CategoryTheory OMA.S_mo_331173 in
theorem OMA.solution : type_of% @OMA.S_mo_331173.main := by
  refine ⟨fun p q hp hpq hc => ⟨fun K _ => ⟨nu p q hpq, nu_norm hpq, nu_inj hc hp hpq,
    nu_surj hc hpq⟩, fun K _ => smooth_iff hp hpq, ⟨nuHomeo hc hp hpq, nu_norm hpq⟩⟩, ?_⟩
  intro D _ H S hS h
  have h1 := h 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := h 2 3 (by norm_num) (by norm_num) (by norm_num)
  have e : Curve 1 2 ℂ ≃ₜ Curve 2 3 ℂ :=
    (nuHomeo (by norm_num) (by norm_num) (by norm_num)).symm.trans
      (nuHomeo (by norm_num) (by norm_num) (by norm_num))
  have i : H.obj (TopCat.of (Curve 1 2 ℂ)) ≅ H.obj (TopCat.of (Curve 2 3 ℂ)) :=
    H.mapIso (TopCat.isoOfHomeo e)
  have s1 : IsSmoothCurve 1 2 ℂ := (smooth_iff (by norm_num) (by norm_num)).2 rfl
  have s2 : ¬ IsSmoothCurve 2 3 ℂ := fun h =>
    absurd ((smooth_iff (by norm_num) (by norm_num)).1 h) (by norm_num)
  exact s2 (h2.2 ((hS _ _ ⟨i⟩).1 (h1.1 s1)))
