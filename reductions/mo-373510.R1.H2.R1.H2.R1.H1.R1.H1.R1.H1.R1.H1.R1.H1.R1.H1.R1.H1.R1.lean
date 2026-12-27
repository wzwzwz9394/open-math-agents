import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_373510 IsManifold Function ContinuousAlternatingMap ContinuousLinearMap Matrix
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

private abbrev Index := Fin 22

private def hyperbolicPartner (i : ℕ) : ℕ :=
  if i % 2 = 0 then i + 1 else i - 1

private def e8 (i j : ℕ) : ℤ :=
  if i = j then -2 else
    if (min i j < 6 ∧ max i j = min i j + 1) ∨
      (min i j = 2 ∧ max i j = 7) then 1 else 0

private def k3Lattice : Matrix Index Index ℤ := fun i j =>
  if i.val < 6 then
    if j.val = hyperbolicPartner i.val then 1 else 0
  else if j.val < 6 then 0
  else if i.val < 14 then
    if j.val < 14 then e8 (i.val - 6) (j.val - 6) else 0
  else if j.val < 14 then 0
  else e8 (i.val - 14) (j.val - 14)

private abbrev HolForm (Y : Surface) := Y.carrier → C → C [⋀^Fin 2]→L[ℂ] ℂ

private def Holomorphic {Y : Surface} (e : Charts Y) (s : HolForm Y) : Prop :=
  (∀ a, AnalyticOnNhd ℂ (s a) (e a).target) ∧
  ∀ a b, ∀ z ∈ overlap e a b,
    (s b (transition e a b z)).compContinuousLinearMap
      (fderiv ℂ (transition e a b) z) = s a z

private def realComponent {Y : Surface} (ℓ : ℂ →L[ℝ] ℝ) (s : HolForm Y) : RealForm Y 2 :=
  fun a z => ℓ.compContinuousAlternatingMap ((s a z).restrictScalars ℝ)

private def ClosedTwoForm {Y : Surface} (e : Charts Y) (f : RealForm Y 2) : Prop :=
  GlobalForm e f ∧ ∀ a z, z ∈ (e a).target → exterior e f a z = 0

private def ExactTwoForm {Y : Surface} (e : Charts Y) (f : RealForm Y 2) : Prop :=
  ∃ p : RealForm Y 1, GlobalForm e p ∧
    ∀ a z, z ∈ (e a).target → f a z = exterior e p a z

private structure Marking (Y : Surface) (e : Charts Y) where
  u : Index → Cocycle Y
  α : Index → Connection Y
  unitary : ∀ i, UnitaryConnection e (u i) (α i)
  μ : RealForm Y 4
  volume_global : GlobalForm e μ
  volume_positive : ∀ a z, z ∈ (e a).target → 0 < μ a z frame
  J : TopCoefficients e →ₗ[ℝ] ℝ
  integral_volume : J (coefficients e μ) = 1
  stokes : ∀ ξ : RealForm Y 3, GlobalForm e ξ → J (coefficients e (exterior e ξ)) = 0
  gram : ∀ i j, J (wedgeCoefficients e (curvature e (α i)) (curvature e (α j))) =
    (k3Lattice i j : ℝ)

private def intersection {Y : Surface} {e : Charts Y} (m : Marking Y e)
    (f : RealForm Y 2) (j : Index) : ℝ :=
  m.J (wedgeCoefficients e f (curvature e (m.α j)))

private def markedSum {Y : Surface} {e : Charts Y} (m : Marking Y e) (c : Index → ℝ) :
    RealForm Y 2 :=
  ∑ i, c i • curvature e (m.α i)

private def k3LatticeReal : Matrix Index Index ℝ :=
  k3Lattice.map (Int.castRingHom ℝ)

private def DeRhamExactness : Prop :=
  ∀ (Y : Surface), IsHyperkahler Y → ∀ (e : Charts Y), ChartCover e →
    ∀ (m : Marking Y e) (f : RealForm Y 2), ClosedTwoForm e f →
      (∀ j, intersection m f j = 0) → ExactTwoForm e f

private theorem closed_zero {Y : Surface} (e : Charts Y) : ClosedTwoForm e 0 := by
  refine ⟨⟨fun a => contDiffOn_const, ?_⟩, ?_⟩
  · intro a b z hz
    ext v
    simp [Pi.zero_apply]
  · intro a z hz
    ext v
    simp [exterior, extDerivWithin, fderivWithin_const,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]

private theorem closed_add {Y : Surface} {e : Charts Y}
    {f g : RealForm Y 2} (hf : ClosedTwoForm e f) (hg : ClosedTwoForm e g) :
    ClosedTwoForm e (f + g) := by
  refine ⟨⟨fun a => (hf.1.1 a).add (hg.1.1 a), ?_⟩, ?_⟩
  · intro a b z hz
    ext v
    have hfv := congrArg (fun w : RealAlt 2 => w v) (hf.1.2 a b z hz)
    have hgv := congrArg (fun w : RealAlt 2 => w v) (hg.1.2 a b z hz)
    simpa only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply] using congrArg₂ (· + ·) hfv hgv
  · intro a z hz
    have hfd := ((hf.1.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
    have hgd := ((hg.1.1 a).contDiffWithinAt hz).differentiableWithinAt (by simp)
    change extDerivWithin (f a + g a) (e a).target z = 0
    rw [extDerivWithin_add ((e a).open_target.uniqueDiffWithinAt hz) hfd hgd,
      show extDerivWithin (f a) (e a).target z = 0 from hf.2 a z hz,
      show extDerivWithin (g a) (e a).target z = 0 from hg.2 a z hz, add_zero]

private theorem closed_smul {Y : Surface} {e : Charts Y}
    {f : RealForm Y 2} (hf : ClosedTwoForm e f) (r : ℝ) :
    ClosedTwoForm e (r • f) := by
  refine ⟨⟨fun a => (contDiffOn_const (c := r)).smul (hf.1.1 a), ?_⟩, ?_⟩
  · intro a b z hz
    ext v
    have hfv := congrArg (fun w : RealAlt 2 => w v) (hf.1.2 a b z hz)
    simpa only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul] using congrArg (r * ·) hfv
  · intro a z hz
    change extDerivWithin (r • f a) (e a).target z = 0
    rw [extDerivWithin_smul r (f a) ((e a).open_target.uniqueDiffWithinAt hz),
      show extDerivWithin (f a) (e a).target z = 0 from hf.2 a z hz, smul_zero]

private def closedForms {Y : Surface} (e : Charts Y) : Submodule ℝ (RealForm Y 2) where
  carrier := {f | ClosedTwoForm e f}
  zero_mem' := closed_zero e
  add_mem' := closed_add
  smul_mem' r _ hf := closed_smul hf r

private def intersectionLinear {Y : Surface} {e : Charts Y} (m : Marking Y e)
    (j : Index) : RealForm Y 2 →ₗ[ℝ] ℝ where
  toFun := fun f => intersection m f j
  map_add' f g := by
    unfold intersection
    rw [← map_add]
    congr 1
    funext a z
    simp only [wedgeCoefficients, splitPair, Pi.add_apply, ContinuousAlternatingMap.add_apply]
    ring
  map_smul' r f := by
    unfold intersection
    rw [← map_smul]
    congr 1
    funext a z
    simp only [wedgeCoefficients, splitPair, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

private theorem intersection_markedSum {Y : Surface} {e : Charts Y} (m : Marking Y e)
    (c : Index → ℝ) (j : Index) :
    intersection m (markedSum m c) j = (c ᵥ* k3LatticeReal) j := by
  change intersectionLinear m j (∑ i, c i • curvature e (m.α i)) = _
  simp only [_root_.map_sum, map_smul, smul_eq_mul, vecMul, dotProduct,
    k3LatticeReal, Matrix.map_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (m.gram i j)

private theorem coefficient_primitive
    (hExact : DeRhamExactness) (Y : Surface) (hY : IsHyperkahler Y) (e : Charts Y) (he : ChartCover e)
    (m : Marking Y e) (hCurv : ∀ i, ClosedTwoForm e (curvature e (m.α i)))
    (f : RealForm Y 2) (hf : ClosedTwoForm e f) (c : Index → ℝ)
    (hc : ∀ j, intersection m f j = (c ᵥ* k3LatticeReal) j) :
    ∃ p : RealForm Y 1, GlobalForm e p ∧ ∀ a z, z ∈ (e a).target →
      f a z = ∑ i, c i • curvature e (m.α i) a z + exterior e p a z := by
  have hmem (i : Index) : c i • curvature e (m.α i) ∈ closedForms e :=
    (closedForms e).smul_mem (c i) (hCurv i)
  have hsum : markedSum m c ∈ closedForms e := (closedForms e).sum_mem fun i _ => hmem i
  have hclosed : ClosedTwoForm e (f - markedSum m c) :=
    (closedForms e).sub_mem hf hsum
  have hzero (j : Index) : intersection m (f - markedSum m c) j = 0 := by
    change intersectionLinear m j (f - markedSum m c) = 0
    rw [map_sub]
    change intersection m f j - intersection m (markedSum m c) j = 0
    rw [hc j, intersection_markedSum, sub_self]
  obtain ⟨p, hp, hp'⟩ := hExact Y hY e he m _ hclosed hzero
  refine ⟨p, hp, fun a z hz => ?_⟩
  have h := hp' a z hz
  change f a z - markedSum m c a z = exterior e p a z at h
  rw [← h]
  simp [markedSum, Finset.sum_apply, Pi.smul_apply]

private theorem cast_matrix_product {A B : Matrix Index Index ℤ} (h : A * B = 1) :
    A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 1 := by
  rw [← Matrix.map_mul, h]
  exact Matrix.map_one _ (map_zero _) (map_one _)

private theorem nondegenerate
    (N : Matrix Index Index ℤ) (hN : k3Lattice * N = 1)
    (v : Index → ℝ) (hv : ∀ w, pairing k3Lattice v w = 0) : v = 0 := by
  have hrow : v ᵥ* k3LatticeReal = 0 := by
    ext j
    have h := hv (Pi.single j 1)
    change (v ᵥ* k3LatticeReal) j = 0
    have heq (w : Index → ℝ) :
        pairing k3Lattice v w = (v ᵥ* k3LatticeReal) ⬝ᵥ w := by
      rw [← Matrix.dotProduct_mulVec, Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
      rfl
    rwa [heq, dotProduct_single_one] at h
  calc
    v = v ᵥ* (k3LatticeReal * N.map (Int.castRingHom ℝ)) := by
      rw [k3LatticeReal, cast_matrix_product hN, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, hrow, zero_vecMul]

private theorem integral_coefficients
    (N : Matrix Index Index ℤ) (hN : N * k3Lattice = 1) (b : Index → ℤ) :
    ∃ c : Index → ℤ, ((fun i => (c i : ℝ)) ᵥ* k3LatticeReal) = fun j => (b j : ℝ) := by
  refine ⟨b ᵥ* N, ?_⟩
  have hmap : (fun i => ((b ᵥ* N) i : ℝ)) =
      (fun i => (b i : ℝ)) ᵥ* N.map (Int.castRingHom ℝ) := by
    funext i
    change (↑(∑ j, b j * N j i) : ℝ) = ∑ j, (b j : ℝ) * (N j i : ℝ)
    simp only [Int.cast_sum, Int.cast_mul]
  rw [hmap, vecMul_vecMul, k3LatticeReal, cast_matrix_product hN, vecMul_one]

private abbrev C2 := C

private def wedge22Val (s t : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → C2) : ℝ :=
  s ![v 0, v 1] * t ![v 2, v 3] - s ![v 0, v 2] * t ![v 1, v 3] +
  s ![v 0, v 3] * t ![v 1, v 2] + s ![v 1, v 2] * t ![v 0, v 3] -
  s ![v 1, v 3] * t ![v 0, v 2] + s ![v 2, v 3] * t ![v 0, v 1]

private def wedge12 (β : C2 [⋀^Fin 1]→L[ℝ] ℝ) (Θ : C2 [⋀^Fin 2]→L[ℝ] ℝ) :
    C2 [⋀^Fin 3]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      { toFun := fun v =>
          β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1]
        map_update_add' := by
          intro dec m i x y
          have hb : β ![x + y] = β ![x] + β ![y] := by
            have := β.toContinuousMultilinearMap.map_update_add ![x] 0 x y
            have u0 : Function.update ![x] 0 (x + y) = ![x + y] := by ext k; fin_cases k; simp
            have u1 : Function.update ![x] 0 x = ![x] := by ext k; fin_cases k; simp
            have u2 : Function.update ![x] 0 y = ![y] := by ext k; fin_cases k; simp
            rw [u0, u1, u2] at this; exact this
          have ht0 : ∀ w, Θ ![x + y, w] = Θ ![x, w] + Θ ![y, w] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_add ![x, w] 0 x y
            have u0 : Function.update ![x, w] 0 (x + y) = ![x + y, w] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![x, w] 0 x = ![x, w] := by ext k; fin_cases k <;> simp
            have u2 : Function.update ![x, w] 0 y = ![y, w] := by ext k; fin_cases k <;> simp
            rw [u0, u1, u2] at this; exact this
          have ht1 : ∀ w, Θ ![w, x + y] = Θ ![w, x] + Θ ![w, y] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_add ![w, x] 1 x y
            have u0 : Function.update ![w, x] 1 (x + y) = ![w, x + y] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![w, x] 1 x = ![w, x] := by ext k; fin_cases k <;> simp
            have u2 : Function.update ![w, x] 1 y = ![w, y] := by ext k; fin_cases k <;> simp
            rw [u0, u1, u2] at this; exact this
          have h10 : (1 : Fin 3) ≠ 0 := by intro h; cases h
          have h20 : (2 : Fin 3) ≠ 0 := by intro h; cases h
          have h01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
          have h21 : (2 : Fin 3) ≠ 1 := by intro h; cases h
          have h02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
          have h12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
          have hmk2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
          fin_cases i
          · dsimp only
            simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20]
            rw [hb, ht0 (m 2), ht0 (m 1)]; ring
          · dsimp only
            simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h21]
            rw [hb, ht0 (m 2), ht1 (m 0)]; ring
          · dsimp only
            simp only [hmk2, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12]
            rw [hb, ht1 (m 1), ht1 (m 0)]; ring
        map_update_smul' := by
          intro dec m i c x
          have hb : β ![c • x] = c * β ![x] := by
            have := β.toContinuousMultilinearMap.map_update_smul ![x] 0 c x
            have u0 : Function.update ![x] 0 (c • x) = ![c • x] := by ext k; fin_cases k; simp
            have u1 : Function.update ![x] 0 x = ![x] := by ext k; fin_cases k; simp
            rw [u0, u1] at this; simpa using this
          have ht0 : ∀ w, Θ ![c • x, w] = c * Θ ![x, w] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_smul ![x, w] 0 c x
            have u0 : Function.update ![x, w] 0 (c • x) = ![c • x, w] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![x, w] 0 x = ![x, w] := by ext k; fin_cases k <;> simp
            rw [u0, u1] at this; simpa using this
          have ht1 : ∀ w, Θ ![w, c • x] = c * Θ ![w, x] := fun w => by
            have := Θ.toContinuousMultilinearMap.map_update_smul ![w, x] 1 c x
            have u0 : Function.update ![w, x] 1 (c • x) = ![w, c • x] := by ext k; fin_cases k <;> simp
            have u1 : Function.update ![w, x] 1 x = ![w, x] := by ext k; fin_cases k <;> simp
            rw [u0, u1] at this; simpa using this
          have h10 : (1 : Fin 3) ≠ 0 := by intro h; cases h
          have h20 : (2 : Fin 3) ≠ 0 := by intro h; cases h
          have h01 : (0 : Fin 3) ≠ 1 := by intro h; cases h
          have h21 : (2 : Fin 3) ≠ 1 := by intro h; cases h
          have h02 : (0 : Fin 3) ≠ 2 := by intro h; cases h
          have h12 : (1 : Fin 3) ≠ 2 := by intro h; cases h
          have hmk2 : ∀ h, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
          fin_cases i
          · dsimp only
            simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10, Function.update_of_ne h20, smul_eq_mul]
            rw [hb, ht0 (m 2), ht0 (m 1)]; ring
          · dsimp only
            simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01, Function.update_of_ne h21, smul_eq_mul]
            rw [hb, ht0 (m 2), ht1 (m 0)]; ring
          · dsimp only
            simp only [hmk2, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12, smul_eq_mul]
            rw [hb, ht1 (m 1), ht1 (m 0)]; ring
        cont := by
          have hc1 : ∀ i : Fin 3, Continuous (fun v : Fin 3 → C2 => β ![v i]) := fun i =>
            β.toContinuousMultilinearMap.cont.comp (continuous_pi fun k => by fin_cases k; exact continuous_apply i)
          have hc2 : ∀ i j : Fin 3, Continuous (fun v : Fin 3 → C2 => Θ ![v i, v j]) := fun i j =>
            Θ.toContinuousMultilinearMap.cont.comp (continuous_pi fun k => by fin_cases k <;> exact continuous_apply _)
          exact (((hc1 0).mul (hc2 1 2)).sub ((hc1 1).mul (hc2 0 2))).add ((hc1 2).mul (hc2 0 1)) }
    map_eq_zero_of_eq' := by
      intro v i j hij hne
      have hswap : ∀ x y, Θ ![x, y] = - Θ ![y, x] := fun x y => by
        have h := Θ.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
        have h1 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext k; fin_cases k <;> rfl
        rw [h1] at h; change Θ ![y, x] = - Θ ![x, y] at h; linarith
      have hself : ∀ x, Θ ![x, x] = 0 := fun x =>
        Θ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · change v 0 = v 1 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · change v 0 = v 2 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself, hswap (v 2) (v 1)]; ring
      · change v 1 = v 0 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · exact absurd rfl hne
      · change v 1 = v 2 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · change v 2 = v 0 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself, hswap (v 0) (v 1)]; ring
      · change v 2 = v 1 at hij; change β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] = 0
        rw [hij, hself]; ring
      · exact absurd rfl hne }

private lemma wedge12_apply (β : C2 [⋀^Fin 1]→L[ℝ] ℝ) (Θ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → C2) :
    wedge12 β Θ v = β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1] := rfl

private lemma wedge12_comp (β : C2 [⋀^Fin 1]→L[ℝ] ℝ) (Θ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (L : C2 →L[ℝ] C2) :
    (wedge12 β Θ).compContinuousLinearMap L =
      wedge12 (β.compContinuousLinearMap L) (Θ.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedge12_apply]
  have h1 : ∀ i : Fin 3, (L ∘ ![v i]) = ![L (v i)] := fun i => by ext k; fin_cases k; rfl
  have h2 : ∀ i j : Fin 3, (L ∘ ![v i, v j]) = ![L (v i), L (v j)] := fun i j => by
    ext k; fin_cases k <;> rfl
  simp only [h1, h2, Function.comp_apply]

private def wedge12BL :
    (C2 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (C2 [⋀^Fin 3]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun β =>
        { toFun := fun Θ => wedge12 β Θ
          map_add' := fun Θ₁ Θ₂ => by ext v; simp only [wedge12_apply, ContinuousAlternatingMap.add_apply]; ring
          map_smul' := fun r Θ => by ext v; simp only [wedge12_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun β₁ β₂ => by ext Θ v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, wedge12_apply, ContinuousAlternatingMap.add_apply]; ring
      map_smul' := fun r β => by ext Θ v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, wedge12_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring }
    3
    (fun β Θ => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change |β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1]| ≤ _
      have hb : ∀ i : Fin 3, |β ![v i]| ≤ ‖β‖ * ‖v i‖ := fun i => by
        simpa [Real.norm_eq_abs] using β.le_opNorm ![v i]
      have ht : ∀ i j : Fin 3, |Θ ![v i, v j]| ≤ ‖Θ‖ * (‖v i‖ * ‖v j‖) := fun i j => by
        simpa [Real.norm_eq_abs, Fin.prod_univ_two] using Θ.le_opNorm ![v i, v j]
      have hprod : ∏ i : Fin 3, ‖v i‖ = ‖v 0‖ * ‖v 1‖ * ‖v 2‖ := by simp [Fin.prod_univ_three]
      rw [hprod]
      have h1 : |β ![v 0] * Θ ![v 1, v 2]| ≤ ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
        rw [abs_mul]
        calc |β ![v 0]| * |Θ ![v 1, v 2]| ≤ (‖β‖ * ‖v 0‖) * (‖Θ‖ * (‖v 1‖ * ‖v 2‖)) :=
              mul_le_mul (hb 0) (ht 1 2) (abs_nonneg _) (by positivity)
          _ = ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by ring
      have h2 : |β ![v 1] * Θ ![v 0, v 2]| ≤ ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
        rw [abs_mul]
        calc |β ![v 1]| * |Θ ![v 0, v 2]| ≤ (‖β‖ * ‖v 1‖) * (‖Θ‖ * (‖v 0‖ * ‖v 2‖)) :=
              mul_le_mul (hb 1) (ht 0 2) (abs_nonneg _) (by positivity)
          _ = ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by ring
      have h3 : |β ![v 2] * Θ ![v 0, v 1]| ≤ ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by
        rw [abs_mul]
        calc |β ![v 2]| * |Θ ![v 0, v 1]| ≤ (‖β‖ * ‖v 2‖) * (‖Θ‖ * (‖v 0‖ * ‖v 1‖)) :=
              mul_le_mul (hb 2) (ht 0 1) (abs_nonneg _) (by positivity)
          _ = ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by ring
      calc |β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2] + β ![v 2] * Θ ![v 0, v 1]|
          ≤ |β ![v 0] * Θ ![v 1, v 2] - β ![v 1] * Θ ![v 0, v 2]| + |β ![v 2] * Θ ![v 0, v 1]| := abs_add_le _ _
        _ ≤ |β ![v 0] * Θ ![v 1, v 2]| + |β ![v 1] * Θ ![v 0, v 2]| + |β ![v 2] * Θ ![v 0, v 1]| := by
            linarith [abs_sub (β ![v 0] * Θ ![v 1, v 2]) (β ![v 1] * Θ ![v 0, v 2])]
        _ ≤ 3 * ‖β‖ * ‖Θ‖ * (‖v 0‖ * ‖v 1‖ * ‖v 2‖) := by linarith)

private lemma wedge12_contDiffOn {U : Set C2}
    {β : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ} {Θ : C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β U) (hΘ : ContDiffOn ℝ ∞ Θ U) :
    ContDiffOn ℝ ∞ (fun z => wedge12 (β z) (Θ z)) U :=
  wedge12BL.isBoundedBilinearMap.contDiff.comp_contDiffOn (hβ.prodMk hΘ)

private lemma extDerivWithin_wedge12 {U : Set C2} (hU : IsOpen U)
    {β : C2 → C2 [⋀^Fin 1]→L[ℝ] ℝ} {Θ : C2 → C2 [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β U) (hΘ : ContDiffOn ℝ ∞ Θ U)
    {z : C2} (hz : z ∈ U) (hclosed : extDerivWithin Θ U z = 0) (v : Fin 4 → C2) :
    extDerivWithin (fun w => wedge12 (β w) (Θ w)) U z v =
      wedge22Val (extDerivWithin β U z) (Θ z) v := by
  have hdβ : DifferentiableAt ℝ β z := (hβ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdΘ : DifferentiableAt ℝ Θ z := (hΘ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ (fun w => wedge12 (β w) (Θ w)) z :=
    ((wedge12_contDiffOn hβ hΘ).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hext_w := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hdw.differentiableWithinAt v
  have hext_β : ∀ a b, extDerivWithin β U z ![a, b] =
      fderiv ℝ (fun w => β w ![b]) z a - fderiv ℝ (fun w => β w ![a]) z b := by
    intro a b
    have h := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hdβ.differentiableWithinAt ![a, b]
    rw [Fin.sum_univ_two] at h
    have r0 : (0 : Fin 2).removeNth ![a, b] = ![b] := by ext k; fin_cases k; rfl
    have r1 : (1 : Fin 2).removeNth ![a, b] = ![a] := by ext k; fin_cases k; rfl
    rw [r0, r1, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz] at h
    simpa [sub_eq_add_neg] using h
  have hext_Θ : ∀ a b c,
      fderiv ℝ (fun w => Θ w ![b, c]) z a - fderiv ℝ (fun w => Θ w ![a, c]) z b +
      fderiv ℝ (fun w => Θ w ![a, b]) z c = 0 := by
    intro a b c
    have h := extDerivWithin_apply (hs := hU.uniqueDiffWithinAt hz) hdΘ.differentiableWithinAt ![a, b, c]
    rw [hclosed] at h
    rw [Fin.sum_univ_three] at h
    have r0 : (0 : Fin 3).removeNth ![a, b, c] = ![b, c] := by ext k; fin_cases k <;> rfl
    have r1 : (1 : Fin 3).removeNth ![a, b, c] = ![a, c] := by ext k; fin_cases k <;> rfl
    have r2 : (2 : Fin 3).removeNth ![a, b, c] = ![a, b] := by ext k; fin_cases k <;> rfl
    rw [r0, r1, r2, fderivWithin_of_isOpen hU hz, fderivWithin_of_isOpen hU hz,
      fderivWithin_of_isOpen hU hz] at h
    have h' : (0 : ℝ) = fderiv ℝ (fun w => Θ w ![b, c]) z a +
        -(fderiv ℝ (fun w => Θ w ![a, c]) z b) + fderiv ℝ (fun w => Θ w ![a, b]) z c := by
      simpa using h
    linarith
  have hd_prod : ∀ a b c d,
      fderiv ℝ (fun w => wedge12 (β w) (Θ w) ![b, c, d]) z a =
        fderiv ℝ (fun w => β w ![b]) z a * Θ z ![c, d] + β z ![b] * fderiv ℝ (fun w => Θ w ![c, d]) z a -
        (fderiv ℝ (fun w => β w ![c]) z a * Θ z ![b, d] + β z ![c] * fderiv ℝ (fun w => Θ w ![b, d]) z a) +
        (fderiv ℝ (fun w => β w ![d]) z a * Θ z ![b, c] + β z ![d] * fderiv ℝ (fun w => Θ w ![b, c]) z a) := by
    intro a b c d
    have hb_d : ∀ u, DifferentiableAt ℝ (fun w => β w ![u]) z := fun u =>
      (ContinuousAlternatingMap.apply ℝ C2 ℝ ![u]).differentiableAt.comp z hdβ
    have ht_d : ∀ u w', DifferentiableAt ℝ (fun y => Θ y ![u, w']) z := fun u w' =>
      (ContinuousAlternatingMap.apply ℝ C2 ℝ ![u, w']).differentiableAt.comp z hdΘ
    have h1 := ((hb_d b).hasFDerivAt.mul (ht_d c d).hasFDerivAt).sub
      ((hb_d c).hasFDerivAt.mul (ht_d b d).hasFDerivAt)
    have h2 := h1.add ((hb_d d).hasFDerivAt.mul (ht_d b c).hasFDerivAt)
    have heq : (fun w => wedge12 (β w) (Θ w) ![b, c, d]) =
        (((fun w => β w ![b]) * (fun y => Θ y ![c, d])) -
         ((fun w => β w ![c]) * (fun y => Θ y ![b, d]))) +
        ((fun w => β w ![d]) * (fun y => Θ y ![b, c])) := rfl
    rw [heq, h2.fderiv]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]; ring
  rw [hext_w, Fin.sum_univ_four]
  have r0 : (0 : Fin 4).removeNth v = ![v 1, v 2, v 3] := by ext k; fin_cases k <;> rfl
  have r1 : (1 : Fin 4).removeNth v = ![v 0, v 2, v 3] := by ext k; fin_cases k <;> rfl
  have r2 : (2 : Fin 4).removeNth v = ![v 0, v 1, v 3] := by ext k; fin_cases k <;> rfl
  have r3 : (3 : Fin 4).removeNth v = ![v 0, v 1, v 2] := by ext k; fin_cases k <;> rfl
  rw [r0, r1, r2, r3]
  have hp3 : ((-1 : ℤ) ^ (3 : ℕ)) • (fderiv ℝ (fun x => wedge12 (β x) (Θ x) ![v 0, v 1, v 2]) z (v 3)) =
      - fderiv ℝ (fun x => wedge12 (β x) (Θ x) ![v 0, v 1, v 2]) z (v 3) := by norm_num
  simp only [fderivWithin_of_isOpen hU hz, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one, neg_one_sq, one_smul, neg_smul]
  rw [hp3]
  rw [hd_prod (v 0) (v 1) (v 2) (v 3), hd_prod (v 1) (v 0) (v 2) (v 3),
    hd_prod (v 2) (v 0) (v 1) (v 3), hd_prod (v 3) (v 0) (v 1) (v 2)]
  unfold wedge22Val
  rw [hext_β (v 0) (v 1), hext_β (v 0) (v 2), hext_β (v 0) (v 3),
    hext_β (v 1) (v 2), hext_β (v 1) (v 3), hext_β (v 2) (v 3)]
  have hc0 := hext_Θ (v 1) (v 2) (v 3)
  have hc1 := hext_Θ (v 0) (v 2) (v 3)
  have hc2 := hext_Θ (v 0) (v 1) (v 3)
  have hc3 := hext_Θ (v 0) (v 1) (v 2)
  linear_combination
    -(β z ![v 0]) * hc0 + (β z ![v 1]) * hc1 - (β z ![v 2]) * hc2 + (β z ![v 3]) * hc3

private theorem global_smul {Y : Surface} {e : Charts Y} {k : ℕ}
    {f : RealForm Y k} (hf : GlobalForm e f) (r : ℝ) :
    GlobalForm e (r • f) := by
  refine ⟨fun a => (contDiffOn_const (c := r)).smul (hf.1 a), ?_⟩
  intro a b z hz
  ext v
  have hfv := congrArg (fun w : RealAlt k => w v) (hf.2 a b z hz)
  simpa only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul] using congrArg (r * ·) hfv

private theorem intersection_exact {Y : Surface} {e : Charts Y} (m : Marking Y e)
    (f : RealForm Y 2) (hf : ExactTwoForm e f) (j : Index)
    (hClosed : ClosedTwoForm e (curvature e (m.α j))) :
    intersection m f j = 0 := by
  obtain ⟨p, hp, hexact⟩ := hf
  let Θ := curvature e (m.α j)
  let ξ : RealForm Y 3 := fun a z => wedge12 (p a z) (Θ a z)
  have hglobal : GlobalForm e ξ := by
    refine ⟨fun a => wedge12_contDiffOn (hp.1 a) (hClosed.1.1 a), ?_⟩
    intro a b z hz
    change (wedge12 (p b (transition e a b z)) (Θ b (transition e a b z))).compContinuousLinearMap
      (fderiv ℝ (transition e a b) z) = wedge12 (p a z) (Θ a z)
    rw [wedge12_comp, hp.2 a b z hz, hClosed.1.2 a b z hz]
  have hcoeff : coefficients e (exterior e ξ) = wedgeCoefficients e f Θ := by
    funext a z
    change extDerivWithin (fun w => wedge12 (p a w) (Θ a w)) (e a).target z.1 frame = _
    have h := extDerivWithin_wedge12 (e a).open_target (hp.1 a) (hClosed.1.1 a) z.2
      (hClosed.2 a z.1 z.2) frame
    rw [h]
    change wedge22Val (exterior e p a z.1) (Θ a z.1) frame = _
    rw [← hexact a z.1 z.2]
    unfold wedge22Val wedgeCoefficients splitPair
    ring
  change m.J (wedgeCoefficients e f Θ) = 0
  rw [← hcoeff]
  exact m.stokes ξ hglobal

private def DeRhamDimensionBound : Prop :=
  ∀ (Y : Surface), IsHyperkahler Y → ∀ (e : Charts Y), ChartCover e →
    ∀ (f : RealForm Y 2) (g : Index → RealForm Y 2),
      ClosedTwoForm e f → (∀ i, ClosedTwoForm e (g i)) →
      ∃ (r : ℝ) (c : Index → ℝ), (r ≠ 0 ∨ c ≠ 0) ∧
        ExactTwoForm e (r • f + ∑ i, c i • g i)

private theorem deRham_exactness_of_dimension (hDim : DeRhamDimensionBound)
    (N : Matrix Index Index ℤ) (hN : k3Lattice * N = 1)
    (hClosed : ∀ (Y : Surface) (e : Charts Y), ChartCover e →
      ∀ u α, UnitaryConnection e u α → ClosedTwoForm e (curvature e α)) :
    DeRhamExactness := by
  intro Y hY e he m f hf hzero
  let Θ := fun i => curvature e (m.α i)
  have hΘ (i : Index) : ClosedTwoForm e (Θ i) := hClosed Y e he (m.u i) (m.α i) (m.unitary i)
  obtain ⟨r, c, hne, hExact⟩ := hDim Y hY e he f Θ hf hΘ
  have hrow : c ᵥ* k3LatticeReal = 0 := by
    ext j
    have h := intersection_exact m (r • f + markedSum m c) hExact j (hΘ j)
    change intersectionLinear m j (r • f + markedSum m c) = 0 at h
    rw [map_add, map_smul] at h
    change r • intersection m f j + intersection m (markedSum m c) j = 0 at h
    rwa [hzero j, smul_zero, zero_add, intersection_markedSum] at h
  have hc : c = 0 := by
    calc
      c = c ᵥ* (k3LatticeReal * N.map (Int.castRingHom ℝ)) := by
        rw [k3LatticeReal, cast_matrix_product hN, vecMul_one]
      _ = 0 := by rw [← vecMul_vecMul, hrow, zero_vecMul]
  have hr : r ≠ 0 := hne.resolve_right (fun h => h hc)
  obtain ⟨p, hp, hDiff⟩ := hExact
  refine ⟨r⁻¹ • p, global_smul hp _, fun a z hz => ?_⟩
  have h := hDiff a z hz
  have h' : r • f a z = exterior e p a z := by
    simpa [hc, Finset.sum_apply, Pi.smul_apply] using h
  change f a z = extDerivWithin (fun w => r⁻¹ • p a w) (e a).target z
  rw [extDerivWithin_fun_smul _ _ ((e a).open_target.uniqueDiffWithinAt hz)]
  change f a z = r⁻¹ • exterior e p a z
  rw [← h', smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- Arithmetic properties of the fixed integral K3 lattice. -/
def H1 : Prop :=
  (∀ i j, k3Lattice i j = k3Lattice j i) ∧
  (∃ N : Matrix Index Index ℤ, N * k3Lattice = 1 ∧ k3Lattice * N = 1) ∧
  (∃ p : Fin 3 → Index → ℝ, ∀ c : Fin 3 → ℝ, c ≠ 0 →
    let x := ∑ k, c k • p k
    0 < pairing k3Lattice x x) ∧
  (∃ r : Index → ℤ, r ≠ 0 ∧ pairing k3Lattice r r = 0)

/-- Every 23 closed two-forms on a K3 surface are dependent modulo exact forms. -/
def H2 : Prop := DeRhamDimensionBound

/-- Local period realization in the intersection pairing, including integrality
of the intersections of unitary curvatures with the marked curvatures. -/
def H3 : Prop :=
  ∀ X : Surface, IsHyperkahler X → ∃ U : Set (Index → ℂ),
    IsOpen U ∧ (∃ η ∈ U, IsPeriod k3Lattice η) ∧
    ∀ η ∈ U, IsPeriod k3Lattice η → ∃ (Y : Surface) (e : Charts Y)
      (m : Marking Y e) (s : HolForm Y),
      IsHyperkahler Y ∧ Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ,C),𝓘(ℝ,C)⟯ Y.carrier) ∧
      ChartCover e ∧ Holomorphic e s ∧
      (∀ a z, z ∈ (e a).target → s a z ≠ 0) ∧
      (∀ j, intersection m (realComponent Complex.reCLM s) j =
        ((fun i => (η i).re) ᵥ* k3LatticeReal) j ∧
        intersection m (realComponent Complex.imCLM s) j =
        ((fun i => (η i).im) ᵥ* k3LatticeReal) j) ∧
      ∀ v β, UnitaryConnection e v β → ∃ b : Index → ℤ, ∀ j,
        intersection m (curvature e β) j = (b j : ℝ)

/-- Curvatures and the real components of holomorphic two-forms are closed
global real two-forms. -/
def H4 : Prop :=
  ∀ (Y : Surface) (e : Charts Y), ChartCover e →
    (∀ u α, UnitaryConnection e u α → ClosedTwoForm e (curvature e α)) ∧
    (∀ s, Holomorphic e s → ∀ ℓ, ClosedTwoForm e (realComponent ℓ s))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hLattice hDimension hPeriods hClosed X hX
  obtain ⟨hsym, ⟨N, hN, hN'⟩, hpos, hnull⟩ := hLattice
  have hExact := deRham_exactness_of_dimension hDimension N hN'
    (fun Y e he => (hClosed Y e he).1)
  obtain ⟨U, hU, hU_ne, hη⟩ := hPeriods X hX
  refine ⟨22, k3Lattice, U, hsym, nondegenerate N hN', hpos, hnull, hU, hU_ne, ?_⟩
  intro η hηU hηP
  obtain ⟨Y, e, m, s, hY, hdiff, he, hs, hs_ne, hηPair, hIntegral⟩ := hη η hηU hηP
  obtain ⟨hCurvature, hHol⟩ := hClosed Y e he
  have hCurv (i : Index) : ClosedTwoForm e (curvature e (m.α i)) :=
    hCurvature (m.u i) (m.α i) (m.unitary i)
  obtain ⟨p, hp, hp'⟩ := coefficient_primitive hExact Y hY e he m hCurv _
    (hHol s hs Complex.reCLM) (fun i => (η i).re) (fun j => (hηPair j).1)
  obtain ⟨q, hq, hq'⟩ := coefficient_primitive hExact Y hY e he m hCurv _
    (hHol s hs Complex.imCLM) (fun i => (η i).im) (fun j => (hηPair j).2)
  refine ⟨Y, e, s, m.u, m.α, p, q, m.μ, m.J, hY, hdiff, he, m.unitary, hp, hq,
    m.volume_global, m.integral_volume, m.stokes, m.gram, hs.2, ?_, ?_⟩
  · refine fun a => ⟨hs.1 a, fun z hz => ⟨hs_ne a z hz, m.volume_positive a z hz, ?_⟩⟩
    intro v
    change s a z v = (∑ i, η i * (curvature e (m.α i) a z v : ℂ)) +
      (exterior e p a z v : ℂ) + Complex.I * (exterior e q a z v : ℂ)
    have hre := congrArg (fun f : RealAlt 2 => f v) (hp' a z hz)
    have him := congrArg (fun f : RealAlt 2 => f v) (hq' a z hz)
    change (s a z v).re = _ at hre
    change (s a z v).im = _ at him
    apply Complex.ext
    · simpa only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.re_sum, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero] using hre
    · simpa only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Complex.im_sum, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, one_mul, zero_add, add_zero] using him
  · intro v β hvβ
    obtain ⟨b, hb⟩ := hIntegral v β hvβ
    obtain ⟨c, hc⟩ := integral_coefficients N hN b
    change ∃ (c : Index → ℤ) (γ : RealForm Y 1), GlobalForm e γ ∧
      ∀ a z, z ∈ (e a).target →
        curvature e β a z = (∑ i, (c i : ℝ) • curvature e (m.α i) a z) + exterior e γ a z
    obtain ⟨γ, hγ, hγ'⟩ := coefficient_primitive hExact Y hY e he m hCurv _
      (hCurvature v β hvβ) (fun i => (c i : ℝ)) (fun j => by rw [hc, hb])
    exact ⟨c, γ, hγ, hγ'⟩


end

end OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
