import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Represent intersection numbers by a normalized linear functional on the top-form
coefficients of each marked deformation. The top-degree hypothesis then supplies
a primitive, and the functional determines the coefficient of the volume form.
-/

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_373510 IsManifold Function ContinuousAlternatingMap ContinuousLinearMap
open scoped Classical ContDiff Manifold Topology Real NNReal ENNReal

noncomputable section

private abbrev C := Fin 2 → ℂ
private abbrev Surface := ClosedComplexManifold.{0} 2
private abbrev RealAlt (k : ℕ) := C [⋀^Fin k]→L[ℝ] ℝ
private abbrev Charts (Y : Surface) := Y.carrier → OpenPartialHomeomorph Y.carrier C
private abbrev RealForm (Y : Surface) (k : ℕ) := Y.carrier → C → RealAlt k

private def frame : Fin 4 → C :=
  ![![1,0], Complex.I • ![1,0], ![0,1], Complex.I • ![0,1]]

private def transition {Y : Surface} (e : Charts Y) (a b : Y.carrier) (z : C) : C :=
  e b ((e a).symm z)

private def overlap {Y : Surface} (e : Charts Y) (a b : Y.carrier) : Set C :=
  (e a).target ∩ (e a).symm ⁻¹' (e b).source

private def ChartCover {Y : Surface} (e : Charts Y) : Prop :=
  ∀ a, e a ∈ maximalAtlas 𝓘(ℂ,C) ω Y.carrier ∧ a ∈ (e a).source ∧
    ∃ z r, 0 < r ∧ (e a).target = Metric.ball z r

private def GlobalForm {Y : Surface} (e : Charts Y) {k : ℕ} (f : RealForm Y k) : Prop :=
  (∀ a, ContDiffOn ℝ ∞ (f a) (e a).target) ∧
    ∀ a b, ∀ z ∈ overlap e a b,
      (f b (transition e a b z)).compContinuousLinearMap
        (fderiv ℝ (transition e a b) z) = f a z

private noncomputable def exterior {Y : Surface} (e : Charts Y) {k : ℕ}
    (f : RealForm Y k) : RealForm Y (k + 1) :=
  fun a => extDerivWithin (f a) (e a).target

private abbrev Connection (Y : Surface) := Y.carrier → C → C →L[ℝ] ℝ
private abbrev Cocycle (Y : Surface) := Y.carrier → Y.carrier → C → ℂ

private def UnitaryConnection {Y : Surface} (e : Charts Y) (u : Cocycle Y) (α : Connection Y) : Prop :=
  (∀ a b, ContDiffOn ℝ ∞ (u a b) (overlap e a b) ∧
    ∀ z ∈ overlap e a b, ‖u a b z‖ = 1) ∧
  (∀ a, ∀ z ∈ (e a).target, u a a z = 1) ∧
  (∀ a b r, ∀ z ∈ overlap e a b, (e a).symm z ∈ (e r).source →
    u b r (transition e a b z) * u a b z = u a r z) ∧
  (∀ a, ContDiffOn ℝ ∞ (α a) (e a).target) ∧
  ∀ a b, ∀ z ∈ overlap e a b, ∀ w,
    fderiv ℝ (u a b) z w = -(Complex.I / 2) * u a b z *
      ↑(α b (transition e a b z) (fderiv ℝ (transition e a b) z w) - α a z w)

private noncomputable def curvature {Y : Surface} (e : Charts Y) (α : Connection Y) :
    RealForm Y 2 :=
  exterior e (fun a => ofSubsingleton ℝ C ℝ (0 : Fin 1) ∘ α a)

private abbrev TopCoefficients {Y : Surface} (e : Charts Y) :=
  (a : Y.carrier) → (e a).target → ℝ

private def coefficients {Y : Surface} (e : Charts Y) (Ω : RealForm Y 4) : TopCoefficients e :=
  fun a z => Ω a z frame

private def splitPair (s t : RealAlt 2) : ℝ :=
  s ![frame 0, frame 1] * t ![frame 2, frame 3] -
  s ![frame 0, frame 2] * t ![frame 1, frame 3] +
  s ![frame 0, frame 3] * t ![frame 1, frame 2]

private def wedgeCoefficients {Y : Surface} (e : Charts Y) (s t : RealForm Y 2) :
    TopCoefficients e :=
  fun a z => splitPair (s a z) (t a z) + splitPair (t a z) (s a z)

private def pairing {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u v : Fin n → R) : R :=
  ∑ i, ∑ j, u i * (Q i j : R) * v j

private def IsPeriod {n : ℕ} (Q : Fin n → Fin n → ℤ) (η : Fin n → ℂ) : Prop :=
  pairing Q η η = 0 ∧ 0 < (pairing Q η (star η)).re

/-- Marked local periods with intersection numbers expressed by a normalized
linear functional on chartwise top-form coefficients. -/
def H1 : Prop :=
  ∀ X : Surface, IsHyperkahler X →
  ∃ (n : ℕ) (Q : Fin n → Fin n → ℤ) (U : Set (Fin n → ℂ)),
    (∀ i j, Q i j = Q j i) ∧
    (∀ v : Fin n → ℝ, (∀ w, pairing Q v w = 0) → v = 0) ∧
    (∃ p : Fin 3 → Fin n → ℝ, ∀ c : Fin 3 → ℝ, c ≠ 0 →
      let x := ∑ k, c k • p k
      0 < pairing Q x x) ∧
    (∃ r : Fin n → ℤ, r ≠ 0 ∧ pairing Q r r = 0) ∧
    IsOpen U ∧ (∃ η ∈ U, IsPeriod Q η) ∧
    ∀ η ∈ U, IsPeriod Q η → ∃ (Y : Surface) (e : Charts Y)
      (s : Y.carrier → C → C [⋀^Fin 2]→L[ℂ] ℂ)
      (u : Fin n → Cocycle Y) (α : Fin n → Connection Y)
      (p q : RealForm Y 1) (μ : RealForm Y 4)
      (J : TopCoefficients e →ₗ[ℝ] ℝ),
      IsHyperkahler Y ∧ Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ,C),𝓘(ℝ,C)⟯ Y.carrier) ∧
      ChartCover e ∧ (∀ i, UnitaryConnection e (u i) (α i)) ∧
      GlobalForm e p ∧ GlobalForm e q ∧ GlobalForm e μ ∧
      J (coefficients e μ) = 1 ∧
      (∀ ξ : RealForm Y 3, GlobalForm e ξ → J (coefficients e (exterior e ξ)) = 0) ∧
      (∀ i j, J (wedgeCoefficients e (curvature e (α i)) (curvature e (α j))) = (Q i j : ℝ)) ∧
      (∀ a b, ∀ z ∈ overlap e a b, (s b (transition e a b z)).compContinuousLinearMap
        (fderiv ℂ (transition e a b) z) = s a z) ∧
      (∀ a, AnalyticOnNhd ℂ (s a) (e a).target ∧
        ∀ z ∈ (e a).target, s a z ≠ 0 ∧ 0 < μ a z frame ∧
          ∀ v, s a z v = (∑ j, η j * ↑(curvature e (α j) a z v)) +
            ↑(exterior e p a z v) + Complex.I * ↑(exterior e q a z v)) ∧
      ∀ v β, UnitaryConnection e v β →
        ∃ (c : Fin n → ℤ) (γ : RealForm Y 1), GlobalForm e γ ∧
          ∀ a, ∀ z ∈ (e a).target,
            curvature e β a z = (∑ i, (c i : ℝ) • curvature e (α i) a z) + exterior e γ a z

/-- Top-degree de Rham cohomology is spanned by any strictly positive volume form. -/
def H2 : Prop :=
  ∀ (Y : Surface), IsHyperkahler Y → ∀ (e : Charts Y), ChartCover e →
    ∀ (μ Ω : RealForm Y 4), GlobalForm e μ → GlobalForm e Ω →
    (∀ a, ∀ z ∈ (e a).target, 0 < μ a z frame) →
    ∃ (r : ℝ) (ξ : RealForm Y 3), GlobalForm e ξ ∧
      coefficients e (exterior e ξ) = coefficients e Ω - r • coefficients e μ

section FormLemmas

private def wedgeValue (s t : RealAlt 2) (v : Fin 4 → C) : ℝ :=
  s ![v 0, v 1] * t ![v 2, v 3] - s ![v 0, v 2] * t ![v 1, v 3] +
  s ![v 0, v 3] * t ![v 1, v 2] + s ![v 1, v 2] * t ![v 0, v 3] -
  s ![v 1, v 3] * t ![v 0, v 2] + s ![v 2, v 3] * t ![v 0, v 1]

private lemma pair_swap (s : RealAlt 2) (x y : C) : s ![x,y] = -s ![y,x] := by
  have h := s.map_swap ![y,x] (show (0 : Fin 2) ≠ 1 by omega)
  have hs : ![y,x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x,y] := by
    ext k
    fin_cases k <;> rfl
  rwa [hs] at h

private lemma pair_diag (s : RealAlt 2) (x : C) : s ![x,x] = 0 :=
  s.map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by omega)

private lemma update_pair (x y z : C) :
    Function.update ![x,y] (0 : Fin 2) z = ![z,y] := by
  ext k
  fin_cases k <;> simp

private lemma pair_add_left (s : RealAlt 2) (x y z : C) :
    s ![x + y,z] = s ![x,z] + s ![y,z] := by
  simpa only [update_pair, ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using s.toContinuousMultilinearMap.map_update_add ![x,z] 0 x y

private lemma pair_add_right (s : RealAlt 2) (x y z : C) :
    s ![z,x + y] = s ![z,x] + s ![z,y] := by
  rw [pair_swap s z (x + y), pair_add_left, pair_swap s x z, pair_swap s y z]
  ring

private lemma pair_smul_left (s : RealAlt 2) (r : ℝ) (x y : C) :
    s ![r • x,y] = r * s ![x,y] := by
  simpa only [update_pair, smul_eq_mul, ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using s.toContinuousMultilinearMap.map_update_smul ![x,y] 0 r x

private lemma pair_smul_right (s : RealAlt 2) (r : ℝ) (x y : C) :
    s ![y,r • x] = r * s ![y,x] := by
  rw [pair_swap s y (r • x), pair_smul_left, pair_swap s x y]
  ring

private def wedgeForm (s t : RealAlt 2) : RealAlt 4 where
  toContinuousMultilinearMap :=
    { toFun := wedgeValue s t
      map_update_add' := by
        intro dec v i x y
        fin_cases i
        · have hr : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (1 : Fin 4) ≠ 0 by omega),
            Function.update_of_ne (show (2 : Fin 4) ≠ 0 by omega),
            Function.update_of_ne (show (3 : Fin 4) ≠ 0 by omega),
            pair_add_left]
          ring
        · have hr : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (0 : Fin 4) ≠ 1 by omega),
            Function.update_of_ne (show (2 : Fin 4) ≠ 1 by omega),
            Function.update_of_ne (show (3 : Fin 4) ≠ 1 by omega),
            pair_add_left,
            pair_add_right]
          ring
        · have hr : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (0 : Fin 4) ≠ 2 by omega),
            Function.update_of_ne (show (1 : Fin 4) ≠ 2 by omega),
            Function.update_of_ne (show (3 : Fin 4) ≠ 2 by omega),
            pair_add_left,
            pair_add_right]
          ring
        · have hr : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (0 : Fin 4) ≠ 3 by omega),
            Function.update_of_ne (show (1 : Fin 4) ≠ 3 by omega),
            Function.update_of_ne (show (2 : Fin 4) ≠ 3 by omega),
            pair_add_right]
          ring
      map_update_smul' := by
        intro dec v i r x
        fin_cases i
        · have hr : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (1 : Fin 4) ≠ 0 by omega),
            Function.update_of_ne (show (2 : Fin 4) ≠ 0 by omega),
            Function.update_of_ne (show (3 : Fin 4) ≠ 0 by omega),
            pair_smul_left, smul_eq_mul]
          ring
        · have hr : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (0 : Fin 4) ≠ 1 by omega),
            Function.update_of_ne (show (2 : Fin 4) ≠ 1 by omega),
            Function.update_of_ne (show (3 : Fin 4) ≠ 1 by omega),
            pair_smul_left,
            pair_smul_right, smul_eq_mul]
          ring
        · have hr : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (0 : Fin 4) ≠ 2 by omega),
            Function.update_of_ne (show (1 : Fin 4) ≠ 2 by omega),
            Function.update_of_ne (show (3 : Fin 4) ≠ 2 by omega),
            pair_smul_left,
            pair_smul_right, smul_eq_mul]
          ring
        · have hr : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
          simp only [hr, wedgeValue, Function.update_self,
            Function.update_of_ne (show (0 : Fin 4) ≠ 3 by omega),
            Function.update_of_ne (show (1 : Fin 4) ≠ 3 by omega),
            Function.update_of_ne (show (2 : Fin 4) ≠ 3 by omega),
            pair_smul_right, smul_eq_mul]
          ring
      cont := by
        have h (a : RealAlt 2) (i j : Fin 4) :
            Continuous (fun v : Fin 4 → C => a ![v i, v j]) :=
          a.toContinuousMultilinearMap.cont.comp (continuous_pi fun k => by
            fin_cases k <;> exact continuous_apply _)
        exact ((((((h s 0 1).mul (h t 2 3)).sub ((h s 0 2).mul (h t 1 3))).add
          ((h s 0 3).mul (h t 1 2))).add ((h s 1 2).mul (h t 0 3))).sub
          ((h s 1 3).mul (h t 0 2))).add ((h s 2 3).mul (h t 0 1)) }
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    change wedgeValue s t v = 0
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0 = v 1 at hij
      rw [wedgeValue, ← hij]
      simp only [pair_diag]
      ring
    · change v 0 = v 2 at hij
      rw [wedgeValue, ← hij]
      simp only [pair_diag, pair_swap s (v 1) (v 0), pair_swap t (v 1) (v 0)]
      ring
    · change v 0 = v 3 at hij
      rw [wedgeValue, ← hij]
      simp only [pair_diag, pair_swap s (v 1) (v 0), pair_swap t (v 1) (v 0), pair_swap s (v 2) (v 0), pair_swap t (v 2) (v 0)]
      ring
    · change v 1 = v 0 at hij
      rw [wedgeValue, hij]
      simp only [pair_diag]
      ring
    · exact (hne rfl).elim
    · change v 1 = v 2 at hij
      rw [wedgeValue, ← hij]
      simp only [pair_diag]
      ring
    · change v 1 = v 3 at hij
      rw [wedgeValue, ← hij]
      simp only [pair_diag, pair_swap s (v 2) (v 1), pair_swap t (v 2) (v 1)]
      ring
    · change v 2 = v 0 at hij
      rw [wedgeValue, hij]
      simp only [pair_diag, pair_swap s (v 1) (v 0), pair_swap t (v 1) (v 0)]
      ring
    · change v 2 = v 1 at hij
      rw [wedgeValue, hij]
      simp only [pair_diag]
      ring
    · exact (hne rfl).elim
    · change v 2 = v 3 at hij
      rw [wedgeValue, ← hij]
      simp only [pair_diag]
      ring
    · change v 3 = v 0 at hij
      rw [wedgeValue, hij]
      simp only [pair_diag, pair_swap s (v 1) (v 0), pair_swap t (v 1) (v 0), pair_swap s (v 2) (v 0), pair_swap t (v 2) (v 0)]
      ring
    · change v 3 = v 1 at hij
      rw [wedgeValue, hij]
      simp only [pair_diag, pair_swap s (v 2) (v 1), pair_swap t (v 2) (v 1)]
      ring
    · change v 3 = v 2 at hij
      rw [wedgeValue, hij]
      simp only [pair_diag]
      ring
    · exact (hne rfl).elim

private lemma wedgeForm_apply (s t : RealAlt 2) (v : Fin 4 → C) :
    wedgeForm s t v = wedgeValue s t v := rfl

private lemma wedgeForm_comp (s t : RealAlt 2) (L : C →L[ℝ] C) :
    (wedgeForm s t).compContinuousLinearMap L =
      wedgeForm (s.compContinuousLinearMap L) (t.compContinuousLinearMap L) := by
  ext v
  have h (x y : C) : L ∘ ![x,y] = ![L x,L y] := by
    ext i
    fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeValue, h, Function.comp_apply]

private def wedgeBilinear : RealAlt 2 →L[ℝ] RealAlt 2 →L[ℝ] RealAlt 4 :=
  LinearMap.mkContinuous₂
    { toFun := fun s =>
        { toFun := wedgeForm s
          map_add' := fun t u => by
            ext v
            simp only [wedgeForm_apply, wedgeValue, ContinuousAlternatingMap.add_apply]
            ring
          map_smul' := fun r t => by
            ext v
            simp only [wedgeForm_apply, wedgeValue, ContinuousAlternatingMap.smul_apply,
              smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun s t => by
        ext u v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, wedgeForm_apply,
          wedgeValue, ContinuousAlternatingMap.add_apply]
        ring
      map_smul' := fun r s => by
        ext t v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          wedgeForm_apply, wedgeValue, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        ring }
    6 (fun s t => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      have eval_bound (u : RealAlt 2) (i j : Fin 4) :
          |u ![v i, v j]| ≤ ‖u‖ * (‖v i‖ * ‖v j‖) := by
        simpa [Real.norm_eq_abs, Fin.prod_univ_two] using u.le_opNorm ![v i, v j]
      let m := ‖s‖ * ‖t‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ‖v 3‖)
      have prod_bound (i j k l : Fin 4)
          (h : ‖v i‖ * ‖v j‖ * ‖v k‖ * ‖v l‖ =
            ‖v 0‖ * ‖v 1‖ * ‖v 2‖ * ‖v 3‖) :
          |s ![v i, v j] * t ![v k, v l]| ≤ m := by
        rw [abs_mul]
        calc
          _ ≤ (‖s‖ * (‖v i‖ * ‖v j‖)) * (‖t‖ * (‖v k‖ * ‖v l‖)) :=
            mul_le_mul (eval_bound s i j) (eval_bound t k l) (abs_nonneg _) (by positivity)
          _ = ‖s‖ * ‖t‖ * (‖v i‖ * ‖v j‖ * ‖v k‖ * ‖v l‖) := by ring
          _ = m := by rw [h]
      let a := s ![v 0, v 1] * t ![v 2, v 3]
      let b := s ![v 0, v 2] * t ![v 1, v 3]
      let c := s ![v 0, v 3] * t ![v 1, v 2]
      let d := s ![v 1, v 2] * t ![v 0, v 3]
      let e := s ![v 1, v 3] * t ![v 0, v 2]
      let f := s ![v 2, v 3] * t ![v 0, v 1]
      change |a - b + c + d - e + f| ≤ _
      calc
        _ ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
          linarith only [abs_sub a b, abs_add_le (a - b) c, abs_add_le (a - b + c) d,
            abs_sub (a - b + c + d) e, abs_add_le (a - b + c + d - e) f]
        _ ≤ 6 * m := by
          have ha : |a| ≤ m := prod_bound 0 1 2 3 (by ring)
          have hb : |b| ≤ m := prod_bound 0 2 1 3 (by ring)
          have hc : |c| ≤ m := prod_bound 0 3 1 2 (by ring)
          have hd : |d| ≤ m := prod_bound 1 2 0 3 (by ring)
          have he : |e| ≤ m := prod_bound 1 3 0 2 (by ring)
          have hf : |f| ≤ m := prod_bound 2 3 0 1 (by ring)
          linarith only [ha, hb, hc, hd, he, hf]
        _ = _ := by simp [m, Fin.prod_univ_succ]; ring)

private lemma wedgeForm_contDiffOn {U : Set C} {s t : C → RealAlt 2}
    (hs : ContDiffOn ℝ ∞ s U) (ht : ContDiffOn ℝ ∞ t U) :
    ContDiffOn ℝ ∞ (fun z => wedgeForm (s z) (t z)) U :=
  wedgeBilinear.isBoundedBilinearMap.contDiff.comp_contDiffOn (hs.prodMk ht)

private lemma wedge_global (Y : Surface) (e : Charts Y) (s t : RealForm Y 2)
    (hs : GlobalForm e s) (ht : GlobalForm e t) :
    ∃ Ω : RealForm Y 4, GlobalForm e Ω ∧ coefficients e Ω = wedgeCoefficients e s t := by
  refine ⟨fun a z => wedgeForm (s a z) (t a z), ⟨?_, ?_⟩, ?_⟩
  · intro a
    exact wedgeForm_contDiffOn (hs.1 a) (ht.1 a)
  · intro a b z hz
    change (wedgeForm (s b (transition e a b z)) (t b (transition e a b z))).compContinuousLinearMap
      (fderiv ℝ (transition e a b) z) = wedgeForm (s a z) (t a z)
    rw [wedgeForm_comp, hs.2 a b z hz, ht.2 a b z hz]
  · funext a z
    simp only [coefficients, wedgeCoefficients, wedgeForm_apply, wedgeValue, splitPair]
    ring

private abbrev C2 := C
private abbrev M2 := Surface
private abbrev o1 : (C2 →L[ℝ] ℝ) → C2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ofSubsingleton ℝ C2 ℝ (0 : Fin 1)

private lemma gauge_form_closed {U : Set C2} (hU : IsOpen U) {lam : C2 → ℂ}
    (hlam_sm : ContDiffOn ℝ ∞ lam U) (hlam_norm : ∀ z ∈ U, ‖lam z‖ = 1)
    {z : C2} (hz : z ∈ U) :
    extDerivWithin (fun w => o1 (Complex.reCLM.comp
      ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) U z = 0 := by
  have hlam_c : ContDiffAt ℝ ∞ lam z := hlam_sm.contDiffAt (hU.mem_nhds hz)
  have hlam_ne : ∀ w ∈ U, lam w ≠ 0 := fun w hw => by
    intro h0; have := hlam_norm w hw; rw [h0, norm_zero] at this; norm_num at this
  have hsymm := hlam_c.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hlam_d : DifferentiableAt ℝ lam z := hlam_c.differentiableAt (by simp)
  have hfd_d : DifferentiableAt ℝ (fderiv ℝ lam) z :=
    (hlam_c.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hinv_d : DifferentiableAt ℝ (fun w => 2 * Complex.I * (lam w)⁻¹) z :=
    (hlam_d.inv (hlam_ne z hz)).const_mul (2 * Complex.I)
  have hgamma_d : DifferentiableAt ℝ
      (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) z := by
    let smulBL : ℂ →L[ℝ] (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
    have h1 : DifferentiableAt ℝ (fun w => (2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w) z :=
      (smulBL.isBoundedBilinearMap.differentiableAt (2 * Complex.I * (lam z)⁻¹, fderiv ℝ lam z)).comp z
        (hinv_d.prodMk hfd_d)
    let L1 : (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ C2 ℂ ℝ) Complex.reCLM
    let L2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
      (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
    exact (L2.comp L1).differentiableAt.comp z h1
  ext v
  have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [hv, extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hgamma_d.differentiableWithinAt ![v 0, v 1],
    Fin.sum_univ_two]
  have r0 : (0 : Fin 2).removeNth ![v 0, v 1] = ![v 1] := by ext k; fin_cases k; rfl
  have r1 : (1 : Fin 2).removeNth ![v 0, v 1] = ![v 0] := by ext k; fin_cases k; rfl
  rw [r0, r1, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hterm : ∀ a b : C2,
      fderiv ℝ (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w)) ![b]) z a =
        (2 * Complex.I * (-(lam z ^ 2)⁻¹ * fderiv ℝ lam z a * fderiv ℝ lam z b +
          (lam z)⁻¹ * fderiv ℝ (fderiv ℝ lam) z a b)).re := by
    intro a b
    have heq : (fun w => o1 (Complex.reCLM.comp ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w)) ![b]) =
        fun w => (2 * Complex.I * ((lam w)⁻¹ * fderiv ℝ lam w b)).re := by
      funext w; simp [o1, mul_assoc]
    rw [heq]
    have h1 : HasFDerivAt (fun w => (lam w)⁻¹) ((-(lam z ^ 2)⁻¹) • fderiv ℝ lam z) z := by
      have hi := ((hasDerivAt_inv (hlam_ne z hz)).hasFDerivAt.restrictScalars ℝ).comp z hlam_d.hasFDerivAt
      exact hi.congr_fderiv (by ext x; simp [mul_comm])
    have h2 : HasFDerivAt (fun w => fderiv ℝ lam w b)
        ((ContinuousLinearMap.apply ℝ ℂ b).comp (fderiv ℝ (fderiv ℝ lam) z)) z :=
      (ContinuousLinearMap.apply ℝ ℂ b).hasFDerivAt.comp z hfd_d.hasFDerivAt
    have h3 := (h1.mul h2).const_mul (2 * Complex.I)
    have h4 := Complex.reCLM.hasFDerivAt.comp z h3
    have h5 := congr_arg (fun L : C2 →L[ℝ] ℝ => L a) h4.fderiv
    change fderiv ℝ (fun w => (2 * Complex.I * ((lam w)⁻¹ * fderiv ℝ lam w b)).re) z a = _ at h5
    rw [h5]
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.add_apply,
      Complex.reCLM_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    congr 1; ring
  change fderiv ℝ (fun x => (o1 (Complex.reCLM.comp ((2 * Complex.I * (lam x)⁻¹) • fderiv ℝ lam x))) ![v 1]) z (v 0) +
    -(fderiv ℝ (fun x => (o1 (Complex.reCLM.comp ((2 * Complex.I * (lam x)⁻¹) • fderiv ℝ lam x))) ![v 0]) z (v 1)) = 0
  rw [hterm (v 0) (v 1), hterm (v 1) (v 0), hsymm.eq (v 0) (v 1),
    mul_right_comm _ (fderiv ℝ lam z (v 0)) (fderiv ℝ lam z (v 1))]
  ring

private lemma gauge_form_contDiffOn {U : Set C2} (hU : IsOpen U) {lam : C2 → ℂ}
    (hlam_sm : ContDiffOn ℝ ∞ lam U) (hlam_norm : ∀ z ∈ U, ‖lam z‖ = 1) :
    ContDiffOn ℝ ∞ (fun w => o1 (Complex.reCLM.comp
      ((2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w))) U := by
  have hlam_ne : ∀ w ∈ U, lam w ≠ 0 := fun w hw h0 => by
    have := hlam_norm w hw; rw [h0, norm_zero] at this; norm_num at this
  have hinv_sm : ContDiffOn ℝ ∞ (fun w => 2 * Complex.I * (lam w)⁻¹) U :=
    contDiffOn_const.mul (hlam_sm.inv hlam_ne)
  have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ lam) U :=
    (hlam_sm.fderivWithin (m := ∞) hU.uniqueDiffOn (by simp)).congr fun w hw =>
      (fderivWithin_of_isOpen hU hw).symm
  let smulBL : ℂ →L[ℝ] (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℂ) := ContinuousLinearMap.lsmul ℝ ℂ
  have h1 : ContDiffOn ℝ ∞ (fun w => (2 * Complex.I * (lam w)⁻¹) • fderiv ℝ lam w) U :=
    smulBL.isBoundedBilinearMap.contDiff.comp_contDiffOn (hinv_sm.prodMk hfd_sm)
  let L1 : (C2 →L[ℝ] ℂ) →L[ℝ] (C2 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ C2 ℂ ℝ) Complex.reCLM
  let L2 : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  exact (L2.comp L1).contDiff.comp_contDiffOn h1

/-! Part 4: Complex manifold transition smoothness -/

private lemma complexTransition_contDiffOn {Y : M2}
    {e₁ e₂ : OpenPartialHomeomorph Y.carrier C2}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    ContDiffOn ℂ ω (fun w => e₂ (e₁.symm w)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) := by
  have hcomp := (StructureGroupoid.compatible_of_mem_maximalAtlas he₁ he₂).1
  simpa [contDiffGroupoid, contDiffPregroupoid, Function.comp_def] using hcomp

private lemma complexTransition_contDiffOn_R {Y : M2}
    {e₁ e₂ : OpenPartialHomeomorph Y.carrier C2}
    (he₁ : e₁ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    (he₂ : e₂ ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier) :
    ContDiffOn ℝ ∞ (fun w => e₂ (e₁.symm w)) (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
  ((complexTransition_contDiffOn he₁ he₂).restrict_scalars ℝ).of_le le_top

private lemma curv_global_form {Y : M2}
    {e : Y.carrier → OpenPartialHomeomorph Y.carrier C2}
    (he : ∀ y, e y ∈ maximalAtlas 𝓘(ℂ, C2) ω Y.carrier)
    {u : Y.carrier → Y.carrier → C2 → ℂ} {α : Y.carrier → C2 → C2 →L[ℝ] ℝ}
    (hu_sm : ∀ a b, ContDiffOn ℝ ∞ (u a b) ((e a).target ∩ (e a).symm ⁻¹' (e b).source))
    (hu_norm : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → ‖u a b z‖ = 1)
    (hα_sm : ∀ a, ContDiffOn ℝ ∞ (α a) (e a).target)
    (hu_conn : ∀ a b z, z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source → ∀ v,
      fderiv ℝ (u a b) z v = -(Complex.I / 2) * u a b z *
        ((α b (e b ((e a).symm z)) (fderiv ℝ (fun w => e b ((e a).symm w)) z v) - α a z v : ℝ) : ℂ)) :
    let Θ a := extDerivWithin (o1 ∘ α a) (e a).target
    (∀ a, ContDiffOn ℝ ∞ (Θ a) (e a).target) ∧
    (∀ a b, ∀ z ∈ (e a).target ∩ (e a).symm ⁻¹' (e b).source,
      (Θ b (e b ((e a).symm z))).compContinuousLinearMap
        (fderiv ℝ (fun w => e b ((e a).symm w)) z) = Θ a z) ∧
    ∀ a, ∀ z ∈ (e a).target, extDerivWithin (Θ a) (e a).target z = 0 := by
  intro Θ
  let oCLM : (C2 →L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := C2) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap
  refine ⟨fun a => ?_, fun a b z hz => ?_, fun a z hz => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (o1 ∘ α a) (e a).target := oCLM.contDiff.comp_contDiffOn (hα_sm a)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ C2 ℝ (n := 1)).contDiff.comp_contDiffOn
      (h1.fderivWithin (m := ∞) (e a).open_target.uniqueDiffOn (by simp))
  · have hOab : IsOpen ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      (e a).continuousOn_symm.isOpen_inter_preimage (e a).open_target (e b).open_source
    let T := fun w => e b ((e a).symm w)
    have hT_sm : ContDiffOn ℝ ∞ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) :=
      complexTransition_contDiffOn_R (he a) (he b)
    have hT_maps : Set.MapsTo T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) (e b).target :=
      fun w hw => (e b).map_source hw.2
    have hαb_d : DifferentiableWithinAt ℝ (o1 ∘ α b) (e b).target (T z) :=
      ((oCLM.contDiff.comp_contDiffOn (hα_sm b)).contDiffWithinAt (hT_maps hz)).differentiableWithinAt (by simp)
    have hpb := extDerivWithin_pullback hαb_d (hT_sm.contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      hOab.uniqueDiffOn (by rw [hOab.interior_eq]; exact subset_closure hz) hz hT_maps
    rw [fderivWithin_of_isOpen hOab hz] at hpb
    rw [← hpb]
    let g_u : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ := fun w =>
      o1 (Complex.reCLM.comp ((2 * Complex.I * (u a b w)⁻¹) • fderiv ℝ (u a b) w))
    have heq_ov : Set.EqOn
        (fun w => ((o1 ∘ α b) (T w)).compContinuousLinearMap
          (fderivWithin ℝ T ((e a).target ∩ (e a).symm ⁻¹' (e b).source) w))
        (fun w => (o1 ∘ α a) w + g_u w) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) := by
      intro w hw; ext v
      dsimp only
      rw [fderivWithin_of_isOpen hOab hw]
      change α b (T w) (fderiv ℝ T w (v 0)) =
        α a w (v 0) + (2 * Complex.I * (u a b w)⁻¹ * fderiv ℝ (u a b) w (v 0)).re
      rw [hu_conn a b w hw (v 0)]
      have hu_ne : u a b w ≠ 0 := fun h0 => by
        have := hu_norm a b w hw; rw [h0, norm_zero] at this; norm_num at this
      have hcalc : 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w *
          ((α b (T w) (fderiv ℝ T w (v 0)) - α a w (v 0) : ℝ) : ℂ)) =
          ((α b (T w) (fderiv ℝ T w (v 0)) - α a w (v 0) : ℝ) : ℂ) := by
        have hI : 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w) = 1 := by
          calc 2 * Complex.I * (u a b w)⁻¹ * (-(Complex.I / 2) * u a b w)
              = -(Complex.I * Complex.I) * ((u a b w)⁻¹ * u a b w) := by ring
            _ = 1 := by rw [Complex.I_mul_I, inv_mul_cancel₀ hu_ne]; ring
        rw [← mul_assoc, hI, one_mul]
      rw [hcalc, Complex.ofReal_re]; ring
    rw [extDerivWithin_congr' heq_ov hz]
    have hd1 : DifferentiableWithinAt ℝ (o1 ∘ α a) ((e a).target ∩ (e a).symm ⁻¹' (e b).source) z :=
      (((oCLM.contDiff.comp_contDiffOn (hα_sm a)).mono Set.inter_subset_left).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hd2 : DifferentiableWithinAt ℝ g_u ((e a).target ∩ (e a).symm ⁻¹' (e b).source) z :=
      ((gauge_form_contDiffOn hOab (hu_sm a b) (hu_norm a b)).contDiffWithinAt hz).differentiableWithinAt (by simp)
    rw [extDerivWithin_fun_add (hOab.uniqueDiffWithinAt hz) hd1 hd2,
      gauge_form_closed hOab (hu_sm a b) (hu_norm a b) hz, add_zero]
    dsimp only [Θ]
    rw [extDerivWithin, extDerivWithin, fderivWithin_of_isOpen hOab hz,
      fderivWithin_of_isOpen (e a).open_target hz.1]
  · exact extDerivWithin_extDerivWithin_apply
      ((oCLM.contDiff.comp_contDiffOn (hα_sm a)).contDiffWithinAt hz)
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
      (e a).open_target.uniqueDiffOn (by rw [(e a).open_target.interior_eq]; exact subset_closure hz) hz

private lemma curvature_global (Y : Surface) (e : Charts Y) (he : ChartCover e)
    (u : Cocycle Y) (α : Connection Y) (h : UnitaryConnection e u α) :
    GlobalForm e (curvature e α) := by
  have hg := curv_global_form (fun a => (he a).1) (fun a b => (h.1 a b).1)
    (fun a b => (h.1 a b).2) h.2.2.2.1 h.2.2.2.2
  exact ⟨hg.1, hg.2.1⟩

end FormLemmas

theorem main : H1 → H2 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hPeriods hTop X hX
  obtain ⟨n, Q, U, hsymm, hnondeg, hpositive, hnull, hU, hUnonempty, hη⟩ := hPeriods X hX
  refine ⟨n, Q, U, hsymm, hnondeg, hpositive, hnull, hU, hUnonempty, ?_⟩
  intro η hηU hηPeriod
  obtain ⟨Y, e, s, u, α, p, q, μ, J, hY, hdiff, he, hu, hp, hq, hμ, hJμ, hJd,
    hJpair, hsCompat, hs, hgen⟩ := hη η hηU hηPeriod
  have hCurv i := curvature_global Y e he (u i) (α i) (hu i)
  have hμpos a z (hz : z ∈ (e a).target) : 0 < μ a z frame := ((hs a).2 z hz).2.1
  have hexact (i j : Fin n) :
      ∃ ξ : RealForm Y 3, GlobalForm e ξ ∧
        coefficients e (exterior e ξ) =
          wedgeCoefficients e (curvature e (α i)) (curvature e (α j)) -
            (Q i j : ℝ) • coefficients e μ := by
    obtain ⟨Ω, hω, hωcoeff⟩ := wedge_global Y e _ _ (hCurv i) (hCurv j)
    obtain ⟨r, ξ, hξ, hdecomp⟩ := hTop Y hY e he μ Ω hμ hω hμpos
    rw [hωcoeff] at hdecomp
    have hzero := congrArg J hdecomp
    rw [hJd ξ hξ, map_sub, hJpair, map_smul, hJμ, smul_eq_mul, mul_one] at hzero
    have hr : r = (Q i j : ℝ) := by linarith only [hzero]
    rw [hr] at hdecomp
    exact ⟨ξ, hξ, hdecomp⟩
  choose ξ hξ hξcoeff using hexact
  refine ⟨Y, e, s, u, α, p, q, μ, ξ, hY, hdiff, hu, hp, hq, hμ, hξ, hsCompat, ?_, hgen⟩
  intro a
  obtain ⟨haAtlas, haSource, haBall⟩ := he a
  refine ⟨haAtlas, haSource, haBall, (hs a).1, ?_⟩
  intro z hz
  obtain ⟨hsne, hμpos, hperiod⟩ := (hs a).2 z hz
  refine ⟨hsne, hμpos, hperiod, ?_⟩
  intro i j
  exact congrFun (congrFun (hξcoeff i j) a) ⟨z, hz⟩

end

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
