import Mathlib

/-!
# Spinor norm of a quaternary orthogonal group of Witt index 1

Source: https://mathoverflow.net/questions/62932

Let `F` be a field of characteristic not 2 (in particular, any `p`-adic field with `p` odd),
and let `Q` be a nondegenerate quaternary quadratic form over `F` of Witt index 1.
Let `δ = det (gramMatrix Q)` be its discriminant, which is nonzero and nonsquare, and let
`E = F(√δ)` (`QuadExt F δ`) be the quadratic field extension of `F` determined by `Q`.

Identify `F⁴` up to a nonzero scalar `c ∈ Fˣ` with the 4-dimensional `F`-space `Herm2 F δ` of
`2 × 2` Hermitian matrices over `E` equipped with the determinant quadratic form. We state that
the group `G₀ F δ = {g ∈ GL₂(E) | det g ∈ Fˣ} / Fˣ`, extended by entrywise Galois conjugation
`conj : E → E`, is isomorphic to `O(Q, F)` via `ρ([g])(M) = (det g)⁻¹ · g · M · g*`, mapping
`G₀ F δ` onto `SO(Q, F)` and `PSL₂(E) = SL₂(E) / {±I}` onto `[O(Q, F), O(Q, F)] = SO(Q, F) ∩ ker θ`
(for infinite `F`, covering all `p`-adic fields), and that under this isomorphism the unique spinor
norm `θ : O(Q, F) → Fˣ / (Fˣ)²` is given on `SO(Q, F)` directly by `[g] ↦ [det g]` (and on the
nontrivial coset `ρ([g]) ∘ τ` by `[det g · c · δ]`).
-/

namespace OMA.S_mo_62932

/-- Symmetric Gram matrix of a quaternary quadratic form `Q` over `F` (`char F ≠ 2`). -/
def gramMatrix {F : Type*} [Field F] (Q : QuadraticForm F (Fin 4 → F)) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j => QuadraticMap.polar Q (Pi.single i 1) (Pi.single j 1) / 2

/-- `Q` is nondegenerate and has Witt index 1 (isotropic, with no 2-dim totally isotropic space). -/
def IsQuatWittOne {F : Type*} [Field F] (Q : QuadraticForm F (Fin 4 → F)) : Prop :=
  (gramMatrix Q).det ≠ 0 ∧
  (∃ v : Fin 4 → F, v ≠ 0 ∧ Q v = 0) ∧
  ¬ ∃ W : Submodule F (Fin 4 → F), Module.finrank F W = 2 ∧ ∀ w ∈ W, Q w = 0

/-- Orthogonal group `O(Q, F)`. -/
def orthGroup {F : Type*} [Field F] (Q : QuadraticForm F (Fin 4 → F)) :
    Subgroup ((Fin 4 → F) ≃ₗ[F] (Fin 4 → F)) where
  carrier := {f | ∀ v, Q (f v) = Q v}
  one_mem' _ := rfl
  mul_mem' hf hg v := (hf _).trans (hg v)
  inv_mem' {f} hf v := (hf (f.symm v)).symm.trans (congrArg Q (f.apply_symm_apply v))

/-- Special orthogonal group `SO(Q, F)` as a subgroup of `O(Q, F)`. -/
def specOrthGroup {F : Type*} [Field F] (Q : QuadraticForm F (Fin 4 → F)) :
    Subgroup (orthGroup Q) where
  carrier := {g | LinearMap.det g.1.toLinearMap = 1}
  one_mem' := LinearMap.det_id
  mul_mem' {g h} hg hh := (LinearMap.det_comp g.1.toLinearMap h.1.toLinearMap).trans
    (by rw [hg, hh, one_mul])
  inv_mem' {g} hg :=
    have hmul : LinearMap.det g.1.symm.toLinearMap * LinearMap.det g.1.toLinearMap = 1 :=
      (LinearMap.det_comp g.1.symm.toLinearMap g.1.toLinearMap).symm.trans
        (by rw [show g.1.symm.toLinearMap.comp g.1.toLinearMap = LinearMap.id from
              LinearMap.ext g.1.symm_apply_apply, LinearMap.det_id])
    by rwa [hg, mul_one] at hmul

/-- Linear reflection along an anisotropic vector `v` (`Q v ≠ 0`). -/
def reflectionLin {F : Type*} [Field F] (Q : QuadraticForm F (Fin 4 → F))
    (v : Fin 4 → F) (hv : Q v ≠ 0) : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x => x - (QuadraticMap.polar Q v x / Q v) • v
      map_add' := fun x y => by
        rw [QuadraticMap.polar_add_right, add_div, add_smul]
        abel
      map_smul' := fun a x => by
        rw [QuadraticMap.polar_smul_right, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]
        rfl }
    { toFun := fun x => x - (QuadraticMap.polar Q v x / Q v) • v
      map_add' := fun x y => by
        rw [QuadraticMap.polar_add_right, add_div, add_smul]
        abel
      map_smul' := fun a x => by
        rw [QuadraticMap.polar_smul_right, smul_eq_mul, mul_div_assoc, mul_smul, smul_sub]
        rfl }
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hv]
      ring_nf
      simp)
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hv]
      ring_nf
      simp)

/-- Reflection along `v` as an element of `O(Q, F)`. -/
def reflection {F : Type*} [Field F] (Q : QuadraticForm F (Fin 4 → F))
    (v : Fin 4 → F) (hv : Q v ≠ 0) : orthGroup Q :=
  ⟨reflectionLin Q v hv, fun x => by
    change Q (x - (QuadraticMap.polar Q v x / Q v) • v) = Q x
    have hmap : Q (x - (QuadraticMap.polar Q v x / Q v) • v) =
        Q x + Q (-(QuadraticMap.polar Q v x / Q v) • v) +
        QuadraticMap.polar Q x (-(QuadraticMap.polar Q v x / Q v) • v) := by
      rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q x]
    rw [hmap, Q.map_smul, QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q x v]
    simp only [smul_eq_mul]
    field_simp [hv]
    ring⟩

/-- Square-class group `Fˣ / (Fˣ)²`. -/
abbrev SquareClass (F : Type*) [Field F] :=
  Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

/-- Characterization of the spinor norm `θ : O(Q, F) → Fˣ / (Fˣ)²` on reflections. -/
def IsSpinorNorm {F : Type*} [Field F] (Q : QuadraticForm F (Fin 4 → F))
    (θ : orthGroup Q →* SquareClass F) : Prop :=
  ∀ (v : Fin 4 → F) (hv : Q v ≠ 0),
    θ (reflection Q v hv) = QuotientGroup.mk (Units.mk0 (Q v) hv)

/-- Quadratic algebra `F[X] / (X² - δ)`, a field whenever `δ` is not a square in `F`. -/
structure QuadExt (F : Type*) (δ : F) where
  re : F
  im : F

namespace QuadExt

variable {F : Type*} {δ : F}

def ext {a b : QuadExt F δ} (hre : a.re = b.re) (him : a.im = b.im) : a = b :=
  match a, b, hre, him with
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

instance [Field F] : Zero (QuadExt F δ) := ⟨⟨0, 0⟩⟩
instance [Field F] : One (QuadExt F δ) := ⟨⟨1, 0⟩⟩
instance [Field F] : Add (QuadExt F δ) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance [Field F] : Neg (QuadExt F δ) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance [Field F] : Sub (QuadExt F δ) := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance [Field F] : Mul (QuadExt F δ) :=
  ⟨fun z w => ⟨z.re * w.re + δ * z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance [Field F] : SMul ℕ (QuadExt F δ) := ⟨fun n z => ⟨n • z.re, n • z.im⟩⟩
instance [Field F] : SMul ℤ (QuadExt F δ) := ⟨fun n z => ⟨n • z.re, n • z.im⟩⟩

instance [Field F] : CommRing (QuadExt F δ) where
  add_assoc a b c := QuadExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := QuadExt.ext (zero_add _) (zero_add _)
  add_zero a := QuadExt.ext (add_zero _) (add_zero _)
  add_comm a b := QuadExt.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := QuadExt.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := QuadExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul n a := n • a
  zsmul n a := n • a
  left_distrib a b c := QuadExt.ext
    (by change a.re * (b.re + c.re) + δ * a.im * (b.im + c.im) =
          (a.re * b.re + δ * a.im * b.im) + (a.re * c.re + δ * a.im * c.im); ring)
    (by change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib a b c := QuadExt.ext
    (by change (a.re + b.re) * c.re + δ * (a.im + b.im) * c.im =
          (a.re * c.re + δ * a.im * c.im) + (b.re * c.re + δ * b.im * c.im); ring)
    (by change (a.re + b.re) * c.im + (a.im + b.im) * c.re =
          (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul a := QuadExt.ext
    (by change 0 * a.re + δ * 0 * a.im = 0; ring)
    (by change 0 * a.im + 0 * a.re = 0; ring)
  mul_zero a := QuadExt.ext
    (by change a.re * 0 + δ * a.im * 0 = 0; ring)
    (by change a.re * 0 + a.im * 0 = 0; ring)
  mul_assoc a b c := QuadExt.ext
    (by change (a.re * b.re + δ * a.im * b.im) * c.re + δ * (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re + δ * b.im * c.im) + δ * a.im * (b.re * c.im + b.im * c.re); ring)
    (by change (a.re * b.re + δ * a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re + δ * b.im * c.im); ring)
  one_mul a := QuadExt.ext
    (by change 1 * a.re + δ * 0 * a.im = a.re; ring)
    (by change 1 * a.im + 0 * a.re = a.im; ring)
  mul_one a := QuadExt.ext
    (by change a.re * 1 + δ * a.im * 0 = a.re; ring)
    (by change a.re * 0 + a.im * 1 = a.im; ring)
  mul_comm a b := QuadExt.ext
    (by change a.re * b.re + δ * a.im * b.im = b.re * a.re + δ * b.im * a.im; ring)
    (by change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  nsmul_zero a := QuadExt.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := QuadExt.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := QuadExt.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := QuadExt.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n a := QuadExt.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

instance [Field F] : SMul F (QuadExt F δ) := ⟨fun c z => ⟨c * z.re, c * z.im⟩⟩

instance [Field F] : Module F (QuadExt F δ) where
  one_smul _ := QuadExt.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := QuadExt.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := QuadExt.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := QuadExt.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := QuadExt.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := QuadExt.ext (zero_mul _) (zero_mul _)

/-- Galois conjugation `a + b√δ ↦ a - b√δ` as a ring automorphism. -/
def conj [Field F] : QuadExt F δ ≃+* QuadExt F δ where
  toFun z := ⟨z.re, -z.im⟩
  invFun z := ⟨z.re, -z.im⟩
  left_inv z := QuadExt.ext rfl (neg_neg _)
  right_inv z := QuadExt.ext rfl (neg_neg _)
  map_mul' a b := QuadExt.ext
    (by change a.re * b.re + δ * a.im * b.im = a.re * b.re + δ * (-a.im) * (-b.im); ring)
    (by change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re; ring)
  map_add' a b := QuadExt.ext rfl (neg_add _ _)

end QuadExt

/-- `2 × 2` Hermitian matrices over `QuadExt F δ` as an `F`-vector space. -/
def Herm2 (F : Type*) [Field F] (δ : F) : Submodule F (Matrix (Fin 2) (Fin 2) (QuadExt F δ)) where
  carrier := {M | Matrix.of (fun i j => QuadExt.conj (M j i)) = M}
  zero_mem' := Matrix.ext fun _ _ => QuadExt.ext rfl neg_zero
  add_mem' {M N} hM hN := Matrix.ext fun i j => by
    have hM' := congrFun (congrFun hM i) j
    have hN' := congrFun (congrFun hN i) j
    change QuadExt.conj (M j i + N j i) = M i j + N i j
    rw [map_add]
    exact congrArg₂ (· + ·) hM' hN'
  smul_mem' c {M} hM := Matrix.ext fun i j => by
    have hM' : QuadExt.conj (M j i) = M i j := congrFun (congrFun hM i) j
    change QuadExt.conj ⟨c * (M j i).re, c * (M j i).im⟩ = ⟨c * (M i j).re, c * (M i j).im⟩
    exact QuadExt.ext (congrArg (fun z => c * z.re) hM')
      ((mul_neg c (M j i).im).symm.trans (congrArg (fun z => c * z.im) hM'))

/-- Subgroup `{g ∈ GL₂(E) | det g ∈ Fˣ}` of `GL₂(QuadExt F δ)`. -/
def DetInBase (F : Type*) [Field F] (δ : F) :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) (QuadExt F δ)) where
  carrier := {g | g.1.det.im = 0}
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) (QuadExt F δ)).det.im = 0; simp; rfl
  mul_mem' {g h} hg hh := by
    change (g.1 * h.1).det.im = 0
    rw [Matrix.det_mul]
    change g.1.det.re * h.1.det.im + g.1.det.im * h.1.det.re = 0
    rw [hg, hh, mul_zero, zero_mul, add_zero]
  inv_mem' {g} hg := by
    have hmul : (g⁻¹.1 * g.1).det.im = 0 := by
      rw [show g⁻¹.1 * g.1 = 1 from g.inv_mul]; simp; rfl
    rw [Matrix.det_mul] at hmul
    change g⁻¹.1.det.re * g.1.det.im + g⁻¹.1.det.im * g.1.det.re = 0 at hmul
    rw [hg, mul_zero, zero_add] at hmul
    have hne : g.1.det.re ≠ 0 := fun h0 => by
      have hd0 : g.1.det = 0 := QuadExt.ext h0 hg
      have h1 : (g.1 * g⁻¹.1).det = 1 := by rw [g.mul_inv, Matrix.det_one]
      rw [Matrix.det_mul, hd0, zero_mul] at h1
      exact zero_ne_one (congrArg QuadExt.re h1)
    exact (mul_eq_zero.mp hmul).resolve_right hne

/-- Scalar subgroup `Fˣ · I₂` inside `DetInBase F δ`. -/
def BaseScalars (F : Type*) [Field F] (δ : F) : Subgroup (DetInBase F δ) where
  carrier := {g | ∃ c : Fˣ, g.1.1 = Matrix.scalar (Fin 2) (⟨c.1, 0⟩ : QuadExt F δ)}
  one_mem' := ⟨1, Matrix.ext fun i j => by by_cases h : i = j <;> simp [h]; rfl⟩
  mul_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ =>
    ⟨c * d, by
      change _ * _ = _
      rw [hc, hd, ← map_mul]
      exact congrArg (Matrix.scalar (Fin 2))
        (QuadExt.ext (by change c.1 * d.1 + δ * 0 * 0 = (c * d).1; simp)
          (by change c.1 * 0 + 0 * d.1 = 0; simp))⟩
  inv_mem' := fun {g} ⟨c, hc⟩ =>
    ⟨c⁻¹, Matrix.ext fun i j => by
      have h : g⁻¹.1.1 * Matrix.scalar (Fin 2) (⟨c.1, 0⟩ : QuadExt F δ) = 1 := by
        rw [← hc]; exact g.1.inv_mul
      have h2 := congrArg (· * Matrix.scalar (Fin 2) (⟨c⁻¹.1, 0⟩ : QuadExt F δ)) h
      simp only [mul_assoc, ← map_mul, one_mul] at h2
      have hc1 : (⟨c.1, 0⟩ : QuadExt F δ) * ⟨c⁻¹.1, 0⟩ = 1 :=
        QuadExt.ext (by change c.1 * c⁻¹.1 + δ * 0 * 0 = 1; simp)
          (by change c.1 * 0 + 0 * c⁻¹.1 = 0; simp)
      rw [hc1, map_one, mul_one] at h2
      exact congrFun (congrFun h2 i) j⟩

instance (F : Type*) [Field F] (δ : F) : (BaseScalars F δ).Normal where
  conj_mem := fun _ ⟨c, hc⟩ h => ⟨c, by
    change h.1.1 * _ * h⁻¹.1.1 = _
    rw [hc, (Matrix.scalar_commute (⟨c.1, 0⟩ : QuadExt F δ) (fun r => mul_comm _ r) h.1.1).symm,
      mul_assoc, show h.1.1 * h⁻¹.1.1 = 1 from h.1.mul_inv, mul_one]⟩

/-- The quotient group `G₀(E/F) = {g ∈ GL₂(E) | det g ∈ Fˣ} / Fˣ`. -/
abbrev G0 (F : Type*) [Field F] (δ : F) := DetInBase F δ ⧸ BaseScalars F δ

/-- Entrywise Galois conjugation preserves `1` on `2 × 2` matrices. -/
def conjMapOne (F : Type*) [Field F] (δ : F) :
    (1 : Matrix (Fin 2) (Fin 2) (QuadExt F δ)).map QuadExt.conj = 1 :=
  Matrix.ext fun i j => by
    by_cases h : i = j
    · subst h; simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne h]

/-- Entrywise Galois conjugation commutes with `2 × 2` determinant. -/
def conjMapDet (F : Type*) [Field F] (δ : F) (A : Matrix (Fin 2) (Fin 2) (QuadExt F δ)) :
    (A.map QuadExt.conj).det = QuadExt.conj A.det :=
  (Matrix.det_fin_two (A.map QuadExt.conj)).trans
    ((congrArg₂ (· - ·) (map_mul QuadExt.conj _ _).symm (map_mul QuadExt.conj _ _).symm).trans
      ((map_sub QuadExt.conj _ _).symm.trans (congrArg QuadExt.conj (Matrix.det_fin_two A).symm)))

/-- Entrywise Galois conjugation preserves multiplication on `2 × 2` matrices. -/
def conjMapMul (F : Type*) [Field F] (δ : F)
    (A B : Matrix (Fin 2) (Fin 2) (QuadExt F δ)) :
    (A * B).map QuadExt.conj = A.map QuadExt.conj * B.map QuadExt.conj :=
  Matrix.ext fun i j => by
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]

/-- Entrywise Galois conjugation as an automorphism of `DetInBase F δ`. -/
def conjDetInBase (F : Type*) [Field F] (δ : F) : DetInBase F δ ≃* DetInBase F δ where
  toFun g :=
    ⟨⟨g.1.1.map QuadExt.conj, g.1.2.map QuadExt.conj,
      (conjMapMul F δ g.1.1 g.1.2).symm.trans
        ((congrArg (Matrix.map · QuadExt.conj) g.1.3).trans (conjMapOne F δ)),
      (conjMapMul F δ g.1.2 g.1.1).symm.trans
        ((congrArg (Matrix.map · QuadExt.conj) g.1.4).trans (conjMapOne F δ))⟩,
     (congrArg QuadExt.im (conjMapDet F δ g.1.1)).trans (neg_eq_zero.mpr g.2)⟩
  invFun g :=
    ⟨⟨g.1.1.map QuadExt.conj, g.1.2.map QuadExt.conj,
      (conjMapMul F δ g.1.1 g.1.2).symm.trans
        ((congrArg (Matrix.map · QuadExt.conj) g.1.3).trans (conjMapOne F δ)),
      (conjMapMul F δ g.1.2 g.1.1).symm.trans
        ((congrArg (Matrix.map · QuadExt.conj) g.1.4).trans (conjMapOne F δ))⟩,
     (congrArg QuadExt.im (conjMapDet F δ g.1.1)).trans (neg_eq_zero.mpr g.2)⟩
  left_inv _ := Subtype.ext <| Units.ext <| Matrix.ext fun _ _ => QuadExt.conj.left_inv _
  right_inv _ := Subtype.ext <| Units.ext <| Matrix.ext fun _ _ => QuadExt.conj.right_inv _
  map_mul' g h := Subtype.ext <| Units.ext <| conjMapMul F δ g.1.1 h.1.1

/-- Action of `Multiplicative (ZMod 2)` on `G0 F δ` by entrywise Galois conjugation. -/
def conjHom (F : Type*) [Field F] (δ : F) : Multiplicative (ZMod 2) →* MulAut (G0 F δ) :=
  let τ : MulAut (G0 F δ) :=
    QuotientGroup.congr (BaseScalars F δ) (BaseScalars F δ) (conjDetInBase F δ)
      (Subgroup.ext fun g => by
        constructor
        · rintro ⟨w, ⟨c, hc⟩, rfl⟩
          exact ⟨c, Matrix.ext fun i j => by
            have hij := congrArg QuadExt.conj (congrFun (congrFun hc i) j)
            change QuadExt.conj (w.1.1 i j) = (Matrix.scalar (Fin 2) ⟨c.1, 0⟩) i j
            rw [hij]
            by_cases h : i = j
            · subst h; simp [Matrix.scalar_apply, QuadExt.conj]
            · simp [Matrix.scalar_apply, h]⟩
        · rintro ⟨c, hc⟩
          exact ⟨(conjDetInBase F δ).symm g, ⟨c, Matrix.ext fun i j => by
            have hij := congrArg QuadExt.conj (congrFun (congrFun hc i) j)
            change QuadExt.conj (g.1.1 i j) = (Matrix.scalar (Fin 2) ⟨c.1, 0⟩) i j
            rw [hij]
            by_cases h : i = j
            · subst h; simp [Matrix.scalar_apply, QuadExt.conj]
            · simp [Matrix.scalar_apply, h]⟩,
            (conjDetInBase F δ).apply_symm_apply g⟩)
  { toFun := fun e => if e.toAdd = 0 then 1 else τ
    map_one' := rfl
    map_mul' := fun a b => by
      have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases hz a.toAdd with ha | ha <;> rcases hz b.toAdd with hb | hb
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hτ2 : τ * τ = 1 := MulEquiv.ext fun x => QuotientGroup.induction_on x fun g =>
          congrArg QuotientGroup.mk (Subtype.ext <| Units.ext <|
            Matrix.ext fun _ _ => QuadExt.conj.left_inv _)
        simp [ha, hb, h11, hτ2] }

/-- Main theorem: for any infinite field `F` of characteristic `≠ 2` (in particular any `p`-adic
field with `p` odd) and any quaternary quadratic form `Q` over `F` of Witt index 1 with discriminant
`δ = det (gramMatrix Q)` and quadratic extension `E = QuadExt F δ`:
1. `δ` is nonsquare and `(F⁴, Q)` is isometric to `(Herm2 F δ, c · det)` for some `c ∈ Fˣ`.
2. `O(Q, F) ≅ G₀(E/F) ⋊ ℤ/2ℤ`, sending `G₀(E/F)` isomorphically onto `SO(Q, F)`.
3. There is a unique spinor norm `θ : O(Q, F) → Fˣ / (Fˣ)²`; under this isomorphism it equals
   `[g] ↦ [det g]` on `SO(Q, F)` (exact analogue of `det` on `PGL₂(F)` in the ternary case) and
   `([g], 1) ↦ [det g · c · δ]` on the nontrivial coset.
4. `[O(Q, F), O(Q, F)] = SO(Q, F) ∩ ker θ ≅ PSL₂(E)`. -/
theorem main :
    ∀ (F : Type*) [Field F] [NeZero (2 : F)] [Infinite F]
      (Q : QuadraticForm F (Fin 4 → F)),
      IsQuatWittOne Q →
      let δ := (gramMatrix Q).det
      ∃ (hδ : ¬ IsSquare δ)
        (c : Fˣ)
        (iso : (Fin 4 → F) ≃ₗ[F] Herm2 F δ)
        (φ : SemidirectProduct (G0 F δ) (Multiplicative (ZMod 2)) (conjHom F δ) ≃* orthGroup Q),
        (∀ v, Q v = c.1 * (iso v).1.det.re) ∧
        (∀ x, φ x ∈ specOrthGroup Q ↔ x.right = 1) ∧
        (∃! θ : orthGroup Q →* SquareClass F, IsSpinorNorm Q θ) ∧
        (∀ θ : orthGroup Q →* SquareClass F, IsSpinorNorm Q θ →
          (∀ (g : Matrix.GeneralLinearGroup (Fin 2) (QuadExt F δ))
             (hg : g ∈ DetInBase F δ) (hdet : g.1.det.re ≠ 0),
            θ (φ (SemidirectProduct.inl (QuotientGroup.mk ⟨g, hg⟩))) =
              QuotientGroup.mk (Units.mk0 g.1.det.re hdet)) ∧
          (∀ (g : Matrix.GeneralLinearGroup (Fin 2) (QuadExt F δ))
             (hg : g ∈ DetInBase F δ) (hdet : g.1.det.re * c.1 * δ ≠ 0),
            θ (φ (SemidirectProduct.mk (QuotientGroup.mk ⟨g, hg⟩) (Multiplicative.ofAdd 1))) =
              QuotientGroup.mk (Units.mk0 (g.1.det.re * c.1 * δ) hdet)) ∧
          (∀ x, x ∈ commutator (orthGroup Q) ↔ x ∈ specOrthGroup Q ∧ θ x = 1) ∧
          Nonempty ((Matrix.SpecialLinearGroup (Fin 2) (QuadExt F δ) ⧸
            Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (QuadExt F δ))) ≃*
            commutator (orthGroup Q))) := by
  sorry

end OMA.S_mo_62932
