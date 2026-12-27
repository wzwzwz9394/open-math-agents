import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix OMA.R_mo_365710_R1_H4_R1_H3_R1
open OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1
open private Sp U root rootMat grading gradeMat image bracket upperRoot shiftRoot
  posCoordinate diffCoordinate contactPosition contactDerivative WeylSystem PairCentralizer
  SystemCentralizer from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1


namespace OMA.P_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

private abbrev pivot (m : ℕ) : Fin (m + 1 + 1) := (0 : Fin (m + 1)).succ

private def diagonal {K : Type} [Field K] {m : ℕ} (i : Fin m) : Sp K (m + 1 + 1) :=
  ⟨fromBlocks (Matrix.single i.succ.succ i.succ.succ 1) 0 0
    (-Matrix.single i.succ.succ i.succ.succ 1), diagonalMem i⟩

private def scaledRoot {K : Type} [Field K] {m : ℕ} (i : Fin m) : Sp K (m + 1 + 1) :=
  ⟨fromBlocks 0 (Matrix.single (pivot m) i.succ.succ 2 +
    Matrix.single i.succ.succ (pivot m) 2) 0 0, scaledRootMem i⟩

private def complement {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1) →ₐ[K] D) : Subring D :=
  PairCentralizer (posCoordinate f 0) (diffCoordinate f 0) ⊓
    SystemCentralizer (contactPosition f) (contactDerivative f)

/-- Off-diagonal Schur coordinates, with one fixed column after the first pivot. -/
private def position {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) (i : Fin m) : D :=
  (posCoordinate f 0)⁻¹ * image f (scaledRoot i) -
    contactPosition f i.succ * contactPosition f 0

/-- The diagonal weight operator after removing its action on the contact pairs. -/
private def derivative {K D : Type} [Field K] [DivisionRing D] [Algebra K D] {m : ℕ}
    (f : U K (m + 1 + 1) →ₐ[K] D) (i : Fin m) : D :=
  (position f i)⁻¹ *
    (image f (diagonal i) - contactPosition f i.succ * contactDerivative f i.succ)


section Matrices

variable {K : Type} [Field K] [CharZero K] {m : ℕ}

private abbrev X : Sp K (m + 1) := root 0

private theorem XXy (i : Fin m) : ⁅(X (K := K) : Sp K (m + 1)), upperRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    root, rootMat, upperRoot, fromBlocks_multiply]

private theorem Xq (i : Fin m) : ⁅(X (K := K) : Sp K (m + 1)), shiftRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    root, rootMat, shiftRoot, fromBlocks_multiply, Fin.succ_ne_zero i,
    Ne.symm (Fin.succ_ne_zero i)]

private theorem yy (i j : Fin m) : ⁅upperRoot (K := K) i, upperRoot (K := K) j⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    upperRoot, fromBlocks_multiply]

private theorem hy (i : Fin m) : ⁅grading K (m + 1), upperRoot (K := K) i⁆ = upperRoot (K := K) i := by
  apply Subtype.ext
  simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, grading, upperRoot]
    using gradeBlocks (K := K) 0 (Matrix.single 0 i.succ 1 + Matrix.single i.succ 0 1) 0 0

private theorem hq (i : Fin m) : ⁅grading K (m + 1), shiftRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, grading, shiftRoot]
    using gradeBlocks (K := K) (Matrix.single 0 i.succ (2 : K)⁻¹) 0 0
      (-Matrix.single i.succ 0 (2 : K)⁻¹)

private theorem qy (i j : Fin m) :
    ⁅shiftRoot (K := K) i, upperRoot (K := K) j⁆ = if i = j then X (K := K) else 0 := by
  apply Subtype.ext
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    change (shiftRoot (K := K) i).val * (upperRoot (K := K) i).val -
      (upperRoot (K := K) i).val * (shiftRoot (K := K) i).val = rootMat (K := K) 0
    rw [sub_eq_add_neg]
    simp [shiftRoot, upperRoot, rootMat, fromBlocks_multiply, fromBlocks_neg,
      fromBlocks_add, mul_add, add_mul, Fin.succ_ne_zero i, Ne.symm (Fin.succ_ne_zero i),
      ← Matrix.single_add, half_add_half]
  · simp only [if_neg hij]
    change (shiftRoot (K := K) i).val * (upperRoot (K := K) j).val -
      (upperRoot (K := K) j).val * (shiftRoot (K := K) i).val = 0
    simp [shiftRoot, upperRoot, fromBlocks_multiply, mul_add, add_mul, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), (Fin.succ_injective m).ne hij,
      (Fin.succ_injective m).ne (Ne.symm hij)]

private theorem nePivot (i : Fin m) : i.succ.succ ≠ pivot m :=
  (Fin.succ_injective _).ne (Fin.succ_ne_zero i)

private theorem neOne (i : Fin m) : i.succ.succ ≠ (1 : Fin (m + 1 + 1)) := by
  simpa [pivot] using nePivot i

private theorem Xz (i : Fin m) : ⁅(X (K := K) : Sp K (m + 1 + 1)), scaledRoot (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    root, rootMat, scaledRoot, fromBlocks_multiply]

private theorem Xk (i : Fin m) : ⁅(X (K := K) : Sp K (m + 1 + 1)), diagonal (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    root, rootMat, diagonal, fromBlocks_multiply, Fin.succ_ne_zero,
    Ne.symm (Fin.succ_ne_zero _)]

private theorem yz (i : Fin (m + 1)) (j : Fin m) :
    ⁅upperRoot (K := K) i, scaledRoot (K := K) j⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    upperRoot, scaledRoot, fromBlocks_multiply]

private theorem zz (i j : Fin m) : ⁅scaledRoot (K := K) i, scaledRoot (K := K) j⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    scaledRoot, fromBlocks_multiply]

private theorem hz (i : Fin m) : ⁅grading K (m + 1 + 1), scaledRoot (K := K) i⁆ = scaledRoot (K := K) i := by
  apply Subtype.ext
  simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, grading, scaledRoot]
    using gradeBlocks (K := K) 0
      (Matrix.single (pivot m) i.succ.succ 2 + Matrix.single i.succ.succ (pivot m) 2) 0 0

private theorem hk (i : Fin m) : ⁅grading K (m + 1 + 1), diagonal (K := K) i⁆ = 0 := by
  apply Subtype.ext
  simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, grading, diagonal]
    using gradeBlocks (K := K) (Matrix.single i.succ.succ i.succ.succ 1) 0 0
      (-Matrix.single i.succ.succ i.succ.succ 1)

private theorem qz (l : Fin (m + 1)) (i : Fin m) :
    ⁅shiftRoot (K := K) l, scaledRoot (K := K) i⁆ =
      (if l = i.succ then upperRoot (K := K) 0 else 0) + (if l = 0 then upperRoot (K := K) i.succ else 0) := by
  have hl : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
  have hr : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
  by_cases hli : l = i.succ
  · subst l
    simp only [if_pos rfl, if_neg (Fin.succ_ne_zero i), add_zero]
    apply Subtype.ext
    change (shiftRoot (K := K) i.succ).val * (scaledRoot (K := K) i).val -
      (scaledRoot (K := K) i).val * (shiftRoot (K := K) i.succ).val = _
    rw [sub_eq_add_neg]
    simp [shiftRoot, scaledRoot, upperRoot, fromBlocks_multiply, fromBlocks_neg,
      fromBlocks_add, mul_add, add_mul, nePivot i, (nePivot i).symm, neOne i, (neOne i).symm, hl, hr, add_comm]
  · by_cases hl0 : l = 0
    · subst l
      simp only [if_neg hli, if_pos rfl, zero_add]
      apply Subtype.ext
      change (shiftRoot (K := K) (0 : Fin (m + 1))).val * (scaledRoot (K := K) i).val -
        (scaledRoot (K := K) i).val * (shiftRoot (K := K) (0 : Fin (m + 1))).val = _
      rw [sub_eq_add_neg]
      simp [shiftRoot, scaledRoot, upperRoot, fromBlocks_multiply, fromBlocks_neg,
        fromBlocks_add, mul_add, add_mul, nePivot i, (nePivot i).symm, neOne i, (neOne i).symm, hl, hr, add_comm]
    · simp only [if_neg hli, if_neg hl0, add_zero]
      apply Subtype.ext
      have h1 : l.succ ≠ i.succ.succ := (Fin.succ_injective _).ne hli
      have h2 : l.succ ≠ pivot m := (Fin.succ_injective _).ne hl0
      have h2' : l.succ ≠ (1 : Fin (m + 1 + 1)) := by simpa [pivot] using h2
      simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
        shiftRoot, scaledRoot, fromBlocks_multiply, add_mul, mul_add, h1, h1.symm, h2, h2.symm, h2', h2'.symm]

private theorem ky (i : Fin m) (l : Fin (m + 1)) :
    ⁅diagonal (K := K) i, upperRoot (K := K) l⁆ = if i.succ = l then upperRoot (K := K) l else 0 := by
  by_cases hil : i.succ = l
  · subst l
    rw [if_pos rfl]
    apply Subtype.ext
    change (diagonal (K := K) i).val * (upperRoot (K := K) i.succ).val -
      (upperRoot (K := K) i.succ).val * (diagonal (K := K) i).val = _
    rw [sub_eq_add_neg]
    simp [diagonal, upperRoot, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add,
      add_mul, mul_add, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _), add_comm]
  · rw [if_neg hil]
    apply Subtype.ext
    have hne := (Fin.succ_injective (m + 1)).ne hil
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      diagonal, upperRoot, fromBlocks_multiply, add_mul, mul_add, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), hne, hne.symm]

private theorem kq (i : Fin m) (l : Fin (m + 1)) :
    ⁅diagonal (K := K) i, shiftRoot (K := K) l⁆ = if i.succ = l then -shiftRoot (K := K) l else 0 := by
  by_cases hil : i.succ = l
  · subst l
    rw [if_pos rfl]
    apply Subtype.ext
    change (diagonal (K := K) i).val * (shiftRoot (K := K) i.succ).val -
      (shiftRoot (K := K) i.succ).val * (diagonal (K := K) i).val =
        -(shiftRoot (K := K) i.succ).val
    simp [diagonal, shiftRoot, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_add,
      fromBlocks_neg, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  · rw [if_neg hil]
    apply Subtype.ext
    have hne := (Fin.succ_injective (m + 1)).ne hil
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      diagonal, shiftRoot, fromBlocks_multiply, Fin.succ_ne_zero,
      Ne.symm (Fin.succ_ne_zero _), hne, hne.symm]

private theorem kz (i j : Fin m) :
    ⁅diagonal (K := K) i, scaledRoot (K := K) j⁆ = if i = j then scaledRoot (K := K) j else 0 := by
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    apply Subtype.ext
    change (diagonal (K := K) i).val * (scaledRoot (K := K) i).val -
      (scaledRoot (K := K) i).val * (diagonal (K := K) i).val = _
    rw [sub_eq_add_neg]
    simp [diagonal, scaledRoot, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add,
      add_mul, mul_add, nePivot i, (nePivot i).symm, neOne i, (neOne i).symm, add_comm]
  · rw [if_neg hij]
    apply Subtype.ext
    have hne := (Fin.succ_injective (m + 1)).ne ((Fin.succ_injective m).ne hij)
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      diagonal, scaledRoot, fromBlocks_multiply, add_mul, mul_add,
      nePivot i, (nePivot i).symm, neOne i, (neOne i).symm, hne, hne.symm]

private theorem kk (i j : Fin m) : ⁅diagonal (K := K) i, diagonal (K := K) j⁆ = 0 := by
  by_cases hij : i = j
  · subst j
    exact lie_self _
  · apply Subtype.ext
    have hne := (Fin.succ_injective (m + 1)).ne ((Fin.succ_injective m).ne hij)
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      diagonal, fromBlocks_multiply, hne, hne.symm]

private def lower : Sp K (m + 1) :=
  ⟨fromBlocks 0 0 (Matrix.single 0 0 1) 0, by simp [blockMem, Matrix.transpose_single]⟩

private def cross (i : Fin m) : Sp K (m + 1) :=
  ⟨fromBlocks (Matrix.single i.succ 0 1) 0 0 (-Matrix.single 0 i.succ 1), by
    simp [blockMem, Matrix.transpose_single]⟩

private theorem zlower (i : Fin m) : ⁅scaledRoot (K := K) i, lower (K := K) (m := m + 1)⁆ = 0 := by
  apply Subtype.ext
  simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    scaledRoot, lower, fromBlocks_multiply, add_mul, mul_add, pivot, Fin.succ_ne_zero,
    Ne.symm (Fin.succ_ne_zero _)]

private theorem ylower (i : Fin m) : ⁅upperRoot (K := K) i, lower (K := K)⁆ = cross (K := K) i := by
  apply Subtype.ext
  change (upperRoot (K := K) i).val * (lower : Sp K (m + 1)).val -
    (lower : Sp K (m + 1)).val * (upperRoot (K := K) i).val = (cross (K := K) i).val
  simp [upperRoot, lower, cross, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_add,
    fromBlocks_neg, mul_add, add_mul, Fin.succ_ne_zero i, Ne.symm (Fin.succ_ne_zero i)]

private theorem ycross (i : Fin m) :
    ⁅upperRoot (K := K) i.succ, cross (K := K) (0 : Fin (m + 1))⁆ ≠ 0 := by
  intro hh
  have he := congrArg (fun a : Sp K (m + 1 + 1) =>
    a.val (Sum.inl i.succ.succ) (Sum.inr (pivot m))) hh
  change ((upperRoot (K := K) i.succ).val * (cross (K := K) (0 : Fin (m + 1))).val -
    (cross (K := K) (0 : Fin (m + 1))).val * (upperRoot (K := K) i.succ).val)
      (Sum.inl i.succ.succ) (Sum.inr (pivot m)) = 0 at he
  simp [upperRoot, cross, fromBlocks_multiply, add_mul, mul_add,
    nePivot i, (nePivot i).symm, neOne i, (neOne i).symm, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)] at he
  all_goals simp [Matrix.single, pivot, neOne i, (neOne i).symm] at he

end Matrices
section Algebra

variable {D : Type} [DivisionRing D]

private theorem brSub (a b c : D) :
    bracket a (b - c) = bracket a b - bracket a c := by
  unfold bracket
  noncomm_ring

private theorem brSwap (a b : D) : bracket a b = -bracket b a := by
  unfold bracket
  abel

private theorem scaledCommute {x a b : D} (ha : Commute x a) (hb : Commute x b)
    (hab : Commute a b) : Commute (x⁻¹ * a) (x⁻¹ * b) :=
  (((Commute.refl x⁻¹).mul_right hb.inv_left₀).mul_left
    (ha.symm.inv_right₀.mul_right hab))

private theorem weightCommute {h x a : D} (hx : x ≠ 0)
    (hh : bracket h x = x) (ha : bracket h a = a) : Commute h (x⁻¹ * a) := by
  apply bracket_zero.mp
  have e := bracket_mul h x (x⁻¹ * a)
  rw [mul_inv_cancel_left₀ hx, ha, hh, mul_inv_cancel_left₀ hx] at e
  exact (mul_eq_zero.mp (add_left_cancel ((add_zero a).trans e)).symm).resolve_left hx

private theorem systemMem {p q : Fin m → D} {z : D}
    (hp : ∀ i, Commute (p i) z) (hq : ∀ i, Commute (q i) z) :
    z ∈ SystemCentralizer p q := by
  apply Subring.mem_centralizer_iff.mpr
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact hp i
  · exact hq i

private theorem normalizedWeyl {b e : Fin m → D}
    (hn : ∀ i, b i ≠ 0)
    (hbb : ∀ i j, Commute (b i) (b j))
    (hee : ∀ i j, Commute (e i) (e j))
    (heb : ∀ i j, bracket (e i) (b j) = if i = j then b j else 0) :
    WeylSystem b (fun i => (b i)⁻¹ * e i) := by
  let a (i : Fin m) := (b i)⁻¹
  have haa (i j : Fin m) : Commute (a i) (a j) := (hbb i j).inv_left₀.inv_right₀
  have hab (i j : Fin m) : Commute (a i) (b j) := (hbb i j).inv_left₀
  have hea (i j : Fin m) (hij : i ≠ j) : Commute (e i) (a j) :=
    (bracket_zero.mp (by rw [heb, if_neg hij])).inv_right₀
  refine ⟨fun i j => hbb i j, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · exact (((haa i j).mul_right (hea j i (Ne.symm hij)).symm).mul_left
        ((hea i j hij).mul_right (hee i j)))
  · intro i j
    apply sub_eq_iff_eq_add'.mp
    change bracket (a i * e i) (b j) = _
    have e' : bracket (a i * e i) (b j) = a i * bracket (e i) (b j) := by
      unfold bracket
      rw [mul_sub, mul_assoc, ← mul_assoc (b j), (hab i j).symm.eq, mul_assoc]
    rw [e', heb]
    split_ifs with hij
    · subst j
      exact inv_mul_cancel₀ (hn i)
    · simp

end Algebra

section Coordinates

variable {K D : Type} [Field K] [CharZero K] [DivisionRing D] [Algebra K D] {m : ℕ}

private theorem imageZero (f : U K (m + 1) →ₐ[K] D) : image f 0 = 0 := by simp [image]

private theorem imageAdd (f : U K (m + 1) →ₐ[K] D) (a b : Sp K (m + 1)) :
    image f (a + b) = image f a + image f b := by simp [image]

private theorem imageNeg (f : U K (m + 1) →ₐ[K] D) (a : Sp K (m + 1)) :
    image f (-a) = -image f a := by simp [image]

private theorem imageCommute (f : U K (m + 1) →ₐ[K] D) {a b : Sp K (m + 1)}
    (h : ⁅a, b⁆ = 0) : Commute (image f a) (image f b) := by
  apply bracket_zero.mp
  rw [bracket_image, h, imageZero]

set_option synthInstance.maxHeartbeats 120000 in
private theorem positionNonzero (f : U K (m + 1 + 1) →ₐ[K] D) (hf : Function.Injective f)
    (i : Fin m) : position f i ≠ 0 := by
  intro h0
  have hx : posCoordinate f 0 ≠ 0 := image_nonzero f hf (rootNonzero 0)
  let x := posCoordinate f 0
  let y := image f (upperRoot i.succ)
  let y' := image f (upperRoot (0 : Fin (m + 1)))
  let z := image f (scaledRoot i)
  change x⁻¹ * z - (x⁻¹ * y) * (x⁻¹ * y') = 0 at h0
  have hxy : Commute x y := imageCommute f (XXy i.succ)
  have he := congrArg (fun a : D => x * (x * a)) (sub_eq_zero.mp h0)
  change x * (x * (x⁻¹ * z)) = x * (x * ((x⁻¹ * y) * (x⁻¹ * y'))) at he
  rw [mul_inv_cancel_left₀ hx, ← mul_assoc x (x⁻¹ * y), mul_inv_cancel_left₀ hx,
    ← mul_assoc x y, hxy.eq, mul_assoc y x, mul_inv_cancel_left₀ hx] at he
  have hU : UniversalEnvelopingAlgebra.ι K (X : Sp K (m + 1 + 1)) *
      UniversalEnvelopingAlgebra.ι K (scaledRoot i) =
      UniversalEnvelopingAlgebra.ι K (upperRoot i.succ) *
      UniversalEnvelopingAlgebra.ι K (upperRoot (0 : Fin (m + 1))) := by
    apply hf
    simpa only [map_mul, image, x, z, y, y', posCoordinate] using he
  let rep := UniversalEnvelopingAlgebra.lift K (LieAlgebra.ad K (Sp K (m + 1 + 1)))
  have hv := congrArg (fun u : U K (m + 1 + 1) => rep u lower) hU
  change (rep (_ * _)) lower = (rep (_ * _)) lower at hv
  simp only [map_mul, Module.End.mul_apply, rep, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieAlgebra.ad_apply, zlower, lie_zero, ylower] at hv
  exact ycross i hv.symm

private theorem coordinates (f : U K (m + 1 + 1) →ₐ[K] D) (hf : Function.Injective f) :
    WeylSystem (position f) (derivative f) ∧
      (∀ i, position f i ∈ complement f) ∧ (∀ i, derivative f i ∈ complement f) := by
  let x := posCoordinate f 0
  let H := image f (grading K (m + 1 + 1))
  let p := contactPosition f
  let q := contactDerivative f
  let a (i : Fin (m + 1)) := image f (upperRoot i)
  let z (i : Fin m) := image f (scaledRoot i)
  let k (i : Fin m) := image f (diagonal i)
  let t (i : Fin m) := x⁻¹ * z i
  let b := position f
  let e (i : Fin m) := k i - p i.succ * q i.succ
  have hx : x ≠ 0 := image_nonzero f hf (rootNonzero 0)
  have hxH : bracket H x = x := by
    change bracket (image f _) (image f _) = image f _
    rw [bracket_image, gradeRoot]
  have hxa (i) : Commute x (a i) := imageCommute f (XXy i)
  have hxz (i) : Commute x (z i) := imageCommute f (Xz i)
  have hxq (i) : Commute x (q i) := imageCommute f (Xq i)
  have hxk (i) : Commute x (k i) := imageCommute f (Xk i)
  have hHa (i) : bracket H (a i) = a i := (bracket_image f _ _).trans (congrArg (image f) (hy i))
  have hHz (i) : bracket H (z i) = z i := (bracket_image f _ _).trans (congrArg (image f) (hz i))
  have hHq (i) : Commute H (q i) := imageCommute f (hq i)
  have hHk (i) : Commute H (k i) := imageCommute f (hk i)
  have hxp (i) : Commute x (p i) := (Commute.refl x).inv_right₀.mul_right (hxa i)
  have hxt (i) : Commute x (t i) := (Commute.refl x).inv_right₀.mul_right (hxz i)
  have hHp (i) : Commute H (p i) := weightCommute hx hxH (hHa i)
  have hHt (i) : Commute H (t i) := weightCommute hx hxH (hHz i)
  have hpp (i j) : Commute (p i) (p j) :=
    scaledCommute (hxa i) (hxa j) (imageCommute f (yy i j))
  have hpt (i j) : Commute (p i) (t j) :=
    scaledCommute (hxa i) (hxz j) (imageCommute f (yz i j))
  have htt (i j) : Commute (t i) (t j) :=
    scaledCommute (hxz i) (hxz j) (imageCommute f (zz i j))
  have hqp (i j) : bracket (q i) (p j) = if i = j then 1 else 0 := by
    change bracket (q i) (x⁻¹ * a j) = _
    rw [bracket_mul, bracket_zero.mpr (hxq i).symm.inv_right₀]
    change 0 * a j + x⁻¹ * bracket (image f (shiftRoot i)) (image f (upperRoot j)) = _
    rw [bracket_image, qy]
    by_cases hij : i = j
    · simp only [if_pos hij, zero_mul, zero_add]
      exact inv_mul_cancel₀ hx
    · simp [hij, imageZero]
  have hqt (l : Fin (m + 1)) (i : Fin m) :
      bracket (q l) (t i) = (if l = i.succ then p 0 else 0) + (if l = 0 then p i.succ else 0) := by
    change bracket (q l) (x⁻¹ * z i) = _
    rw [bracket_mul, bracket_zero.mpr (hxq l).symm.inv_right₀]
    change 0 * z i + x⁻¹ * bracket (image f (shiftRoot l)) (image f (scaledRoot i)) = _
    rw [bracket_image, qz, imageAdd, mul_add, zero_mul, zero_add]
    by_cases h1 : l = i.succ <;> by_cases h2 : l = 0 <;>
      simp [h1, h2, imageZero, p, contactPosition, x, Ne.symm (Fin.succ_ne_zero i)]
  have hkp (i : Fin m) (l : Fin (m + 1)) :
      bracket (k i) (p l) = if i.succ = l then p l else 0 := by
    change bracket (image f _) (x⁻¹ * a l) = _
    rw [bracket_mul, bracket_zero.mpr (hxk i).symm.inv_right₀]
    change 0 * a l + x⁻¹ * bracket (image f (diagonal i)) (image f (upperRoot l)) = _
    rw [bracket_image, ky]
    split_ifs <;> simp [imageZero, p, contactPosition, x, a]
  have hkq (i : Fin m) (l : Fin (m + 1)) :
      bracket (k i) (q l) = if i.succ = l then -(q l) else 0 := by
    change bracket (image f (diagonal i)) (image f (shiftRoot l)) = _
    rw [bracket_image, kq]
    split_ifs <;> simp [imageZero, imageNeg, q, contactDerivative]
  have hkt (i j : Fin m) : bracket (k i) (t j) = if i = j then t j else 0 := by
    change bracket (image f _) (x⁻¹ * z j) = _
    rw [bracket_mul, bracket_zero.mpr (hxk i).symm.inv_right₀]
    change 0 * z j + x⁻¹ * bracket (image f (diagonal i)) (image f (scaledRoot j)) = _
    rw [bracket_image, kz]
    split_ifs <;> simp [imageZero, t, z]
  have hkk (i j) : Commute (k i) (k j) := imageCommute f (kk i j)
  have hpb (l j) : Commute (p l) (b j) :=
    (hpt l j).sub_right ((hpp l j.succ).mul_right (hpp l 0))
  have htb (i j) : Commute (t i) (b j) :=
    (htt i j).sub_right ((hpt j.succ i).symm.mul_right (hpt 0 i).symm)
  have hbb (i j) : Commute (b i) (b j) :=
    (htb i j).sub_left ((hpb i.succ j).mul_left (hpb 0 j))
  have hqb (l j) : Commute (q l) (b j) := by
    apply bracket_zero.mp
    change bracket (q l) (t j - p j.succ * p 0) = 0
    rw [brSub, hqt, bracket_mul, hqp, hqp]
    by_cases h1 : l = j.succ <;> by_cases h2 : l = 0 <;> simp [h1, h2]
  have hpe (l j) : Commute (p l) (e j) := by
    apply bracket_zero.mp
    change bracket (p l) (k j - p j.succ * q j.succ) = 0
    rw [brSub, bracket_mul, bracket_zero.mpr (hpp l j.succ), brSwap (p l) (k j),
      brSwap (p l) (q j.succ), hkp, hqp]
    by_cases h : j.succ = l
    · subst l
      simp
    · simp [h]
  have hqq (l r : Fin (m + 1)) : Commute (q l) (q r) := by
    apply imageCommute f
    apply Subtype.ext
    simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      shiftRoot, fromBlocks_multiply, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  have hqe (l j) : Commute (q l) (e j) := by
    apply bracket_zero.mp
    change bracket (q l) (k j - p j.succ * q j.succ) = 0
    rw [brSub, bracket_mul, bracket_zero.mpr (hqq l j.succ), brSwap (q l) (k j), hkq, hqp]
    by_cases hij : l = j.succ
    · subst l
      simp
    · simp [hij, Ne.symm hij]
  have hke (i j) : Commute (k i) (e j) := by
    apply bracket_zero.mp
    change bracket (k i) (k j - p j.succ * q j.succ) = 0
    rw [brSub, bracket_mul, bracket_zero.mpr (hkk i j), hkq, hkp]
    split_ifs <;> simp
  have hee (i j) : Commute (e i) (e j) :=
    (hke i j).sub_left ((hpe i.succ j).mul_left (hqe i.succ j))
  have heb (i j) : bracket (e i) (b j) = if i = j then b j else 0 := by
    have hprod : Commute (p i.succ * q i.succ) (b j) := (hpb i.succ j).mul_left (hqb i.succ j)
    rw [brSwap, show e i = k i - p i.succ * q i.succ by rfl, brSub,
      bracket_zero.mpr hprod.symm, sub_zero, brSwap (b j) (k i), neg_neg]
    change bracket (k i) (t j - p j.succ * p 0) = _
    rw [brSub, hkt, bracket_mul, hkp, hkp]
    by_cases hij : i = j
    · subst j
      simp [Fin.succ_ne_zero, b, position, p, t, z, x]
    · simp [hij, (Fin.succ_injective m).ne hij, Fin.succ_ne_zero]
  have hbA (i) : b i ∈ complement f := by
    have cx : Commute x (b i) := (hxt i).sub_right ((hxp i.succ).mul_right (hxp 0))
    have ch : Commute H (b i) := (hHt i).sub_right ((hHp i.succ).mul_right (hHp 0))
    exact ⟨joint_mem cx (cx.inv_left₀.mul_left ch),
      systemMem (fun j => hpb j i) (fun j => hqb j i)⟩
  have heA (i) : e i ∈ complement f := by
    have cx : Commute x (e i) := (hxk i).sub_right ((hxp i.succ).mul_right (hxq i.succ))
    have ch : Commute H (e i) := (hHk i).sub_right ((hHp i.succ).mul_right (hHq i.succ))
    exact ⟨joint_mem cx (cx.inv_left₀.mul_left ch),
      systemMem (fun j => hpe j i) (fun j => hqe j i)⟩
  refine ⟨normalizedWeyl (positionNonzero f hf) hbb hee heb, hbA, fun i => ?_⟩
  have hi (c : D) (hc : c ∈ complement f) : c⁻¹ ∈ complement f := by
    obtain ⟨hx', hd'⟩ := joint_commute hc.1
    exact ⟨joint_mem hx'.inv_right₀ hd'.inv_right₀,
      systemMem (fun j => (systemCentralizer_commute hc.2 j).1.inv_right₀)
        (fun j => (systemCentralizer_commute hc.2 j).2.inv_right₀)⟩
  exact (complement f).mul_mem (hi _ (hbA i)) (heA i)

end Coordinates

end OMA.P_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ m D _ _ f hf
  exact OMA.P_mo_365710_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1.coordinates f hf
