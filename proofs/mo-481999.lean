import OMAStatements.S_mo_481999

-- Credit: @andreafulcheri

open OMA.S_mo_481999
open scoped IntermediateField.algebraAdjoinAdjoin
open Matrix

namespace OMA.P_mo_481999

/- The degree at infinity excludes the required square and norm. -/

private theorem square_degree {K : Type} [Field K] (a : RatFunc K) :
    (a ^ 2).intDegree = 2 * a.intDegree := by
  by_cases h : a = 0
  · simp [h]
  rw [pow_two, RatFunc.intDegree_mul h h]
  omega

private theorem X_not_square {K : Type} [Field K] (a : RatFunc K) :
    a ^ 2 ≠ RatFunc.X := by
  intro h
  have hh := square_degree a
  rw [h, RatFunc.intDegree_X] at hh
  omega

private theorem polynomial_norm_degree {K : Type} [Field K] {c : K}
    (hc : ∀ z : K, z ^ 2 ≠ c) (p q : Polynomial K) :
    Even (p ^ 2 - Polynomial.C c * q ^ 2).natDegree := by
  have hc0 : c ≠ 0 := by simpa using (hc 0).symm
  have hd (p : Polynomial K) : (p ^ 2).natDegree = 2 * p.natDegree := by
    simp [Polynomial.natDegree_pow]
  have hq : (Polynomial.C c * q ^ 2).natDegree = 2 * q.natDegree := by
    rw [Polynomial.natDegree_C_mul hc0, hd]
  rcases lt_trichotomy p.natDegree q.natDegree with h | h | h
  · rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by rw [hd, hq]; omega), hq]
    exact even_two_mul _
  · by_cases hz : q = 0
    · simp [hz, hd]
    have hcoeff : (p ^ 2 - Polynomial.C c * q ^ 2).coeff (2 * p.natDegree) ≠ 0 := by
      intro he
      rw [Polynomial.coeff_sub, ← hd p, ← Polynomial.leadingCoeff, Polynomial.coeff_C_mul,
        hd p, h, ← hd q, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow,
        Polynomial.leadingCoeff_pow, sub_eq_zero] at he
      have hn : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hz
      apply hc (p.leadingCoeff / q.leadingCoeff)
      rw [div_pow, div_eq_iff (pow_ne_zero _ hn)]
      simpa [mul_comm] using he
    have hdeg : (p ^ 2 - Polynomial.C c * q ^ 2).natDegree = 2 * p.natDegree := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ hcoeff
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [hd, hq, ← h, max_self]
    rw [hdeg]
    exact even_two_mul _
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hd, hq]; omega), hd]
    exact even_two_mul _

private theorem X_not_norm {K : Type} [Field K] {c : K}
    (hc : ∀ z : K, z ^ 2 ≠ c) (a b : RatFunc K) :
    a ^ 2 - RatFunc.C c * b ^ 2 ≠ RatFunc.X := by
  intro h
  let f := algebraMap (Polynomial K) (RatFunc K)
  let p := a.num * b.denom
  let q := b.num * a.denom
  let d := a.denom * b.denom
  have hd : d ≠ 0 := mul_ne_zero a.denom_ne_zero b.denom_ne_zero
  have hfa : a * f d = f p := by
    rw [← a.num_div_denom]
    change (f a.num / f a.denom) * f (a.denom * b.denom) = f (a.num * b.denom)
    rw [map_mul, map_mul, ← mul_assoc, div_mul_cancel₀ _ (fun h => a.denom_ne_zero ((IsFractionRing.injective (Polynomial K) (RatFunc K)) (h.trans (map_zero f).symm)))]
  have hfb : b * f d = f q := by
    rw [← b.num_div_denom]
    change (f b.num / f b.denom) * f (a.denom * b.denom) = f (b.num * a.denom)
    rw [mul_comm a.denom, map_mul, map_mul, ← mul_assoc,
      div_mul_cancel₀ _ (fun h => b.denom_ne_zero ((IsFractionRing.injective (Polynomial K) (RatFunc K)) (h.trans (map_zero f).symm)))]
  have hp : p ^ 2 - Polynomial.C c * q ^ 2 = Polynomial.X * d ^ 2 := by
    apply IsFractionRing.injective (Polynomial K) (RatFunc K)
    simp only [map_sub, map_pow, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    change (f p)^2 - RatFunc.C c * (f q)^2 = RatFunc.X * (f d)^2
    rw [← hfa, ← hfb, ← h]
    ring
  have hh := polynomial_norm_degree hc p q
  rw [hp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero _ hd),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hh
  obtain ⟨j, hj⟩ := hh
  omega

private theorem adjoin_countable {F : Type} [Field F] [Countable F] [Algebra F ℂ]
    {S : Set ℂ} (hS : S.Countable) : Countable (IntermediateField.adjoin F S) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact (IntermediateField.cardinalMk_adjoin_le F S).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 hS.le_aleph0) le_rfl)

private theorem trans_adjoin {F : Type} [Field F] [Algebra F ℂ] {I : Type}
    {b : I → ℂ} (hb : AlgebraicIndependent F b) {U : Set I} {i : I} (hi : i ∉ U) :
    Transcendental (IntermediateField.adjoin F (b '' U)) (b i) :=
  (hb.transcendental_adjoin hi).extendScalars _

/- Enlarge the field of the coefficients by all but two basis elements. -/

private structure FieldData (S : Set ℂ) where
  F : Type
  [field : Field F]
  [algebra : Algebra F ℂ]
  galois : IsGalois F ℂ
  covers : S ⊆ Set.range (algebraMap F ℂ)
  x : F
  y : F
  nonsquare : ∀ a : F, a ^ 2 ≠ x
  noNorm : ∀ a b : F, a ^ 2 - x * b ^ 2 ≠ y

set_option maxHeartbeats 1000000 in
private theorem field_data (S : Set ℂ) (hS : S.Countable) : Nonempty (FieldData S) := by
  classical
  let D := IntermediateField.adjoin ℚ S
  letI : Countable D := adjoin_countable hS
  obtain ⟨I, b, hb⟩ := exists_isTranscendenceBasis' D ℂ
  have hn : ¬ Subsingleton I := by
    intro h
    letI := h
    let L := IntermediateField.adjoin D (Set.range b)
    letI : Countable L := adjoin_countable (Set.countable_range b)
    have hL : Algebra.IsAlgebraic L ℂ := hb.isAlgebraic_field
    apply not_countable_complex
    exact (Algebraic.countable L ℂ).mono (fun z _ => hL.1 z)
  letI : Nontrivial I := not_subsingleton_iff_nontrivial.mp hn
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let T : Set I := {l | l ≠ i ∧ l ≠ j}
  let U : Set I := {l | l ≠ j}
  have hTU : b '' T ∪ {b i} = b '' U := by
    ext z
    constructor
    · rintro (⟨l, hl, rfl⟩ | hz)
      · exact ⟨l, hl.2, rfl⟩
      · obtain rfl : z = b i := hz
        exact ⟨i, hij, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      by_cases he : l = i
      · exact Or.inr (by simp [he])
      · exact Or.inl ⟨l, ⟨he, hl⟩, rfl⟩
  have hUr : b '' U ∪ {b j} = Set.range b := by
    ext z
    constructor
    · rintro (⟨l, _, rfl⟩ | hz)
      · exact ⟨l, rfl⟩
      · obtain rfl : z = b j := hz
        exact ⟨j, rfl⟩
    · rintro ⟨l, rfl⟩
      by_cases he : l = j
      · exact Or.inr (by simp [he])
      · exact Or.inl ⟨l, he, rfl⟩
  let E := IntermediateField.adjoin D (b '' T)
  let B := IntermediateField.adjoin E {b i}
  let F := IntermediateField.adjoin B {b j}
  have hB : B.restrictScalars D = IntermediateField.adjoin D (b '' U) := by
    change (IntermediateField.adjoin (IntermediateField.adjoin D (b '' T)) {b i}).restrictScalars D = _
    rw [IntermediateField.adjoin_adjoin_left, hTU]
  have hF₁ : F.restrictScalars E = IntermediateField.adjoin E ({b i} ∪ {b j}) := by
    exact IntermediateField.adjoin_adjoin_left E {b i} {b j}
  have hF : (F.restrictScalars E).restrictScalars D =
      IntermediateField.adjoin D (Set.range b) := by
    rw [hF₁]
    change (IntermediateField.adjoin (IntermediateField.adjoin D (b '' T))
      ({b i} ∪ {b j})).restrictScalars D = _
    rw [IntermediateField.adjoin_adjoin_left, ← Set.union_assoc, hTU, hUr]
  have hx : Transcendental E (b i) := trans_adjoin hb.1 (by simp [T])
  have hy : Transcendental B (b j) := by
    change Transcendental (B.restrictScalars D) (b j)
    rw [hB]
    exact trans_adjoin hb.1 (by simp [U])
  letI : Algebra.IsAlgebraic F ℂ := by
    change Algebra.IsAlgebraic ((F.restrictScalars E).restrictScalars D) ℂ
    rw [hF]
    exact hb.isAlgebraic_field
  letI : Normal F ℂ := normal_iff.mpr
    fun z => ⟨(Algebra.IsAlgebraic.isAlgebraic z).isIntegral, IsAlgClosed.splits _⟩
  letI : CharZero F := (algebraMap F ℂ).charZero
  letI : IsGalois F ℂ := by
    refine isGalois_iff.mpr ⟨⟨fun z => ?_⟩, inferInstance⟩
    have hz : IsAlgebraic F z := Algebra.IsAlgebraic.isAlgebraic z
    exact (minpoly.irreducible hz.isIntegral).separable
  let ex := RatFunc.algEquivOfTranscendental (b i) hx
  let ey := RatFunc.algEquivOfTranscendental (b j) hy
  let x : F := algebraMap B F (ex RatFunc.X)
  let y : F := ey RatFunc.X
  have hxb (a : B) : a ^ 2 ≠ ex RatFunc.X := by
    intro he
    apply X_not_square (ex.symm a)
    apply ex.injective
    simpa using he
  have hnorm (a d : F) : a ^ 2 - x * d ^ 2 ≠ y := by
    intro he
    apply X_not_norm hxb (ey.symm a) (ey.symm d)
    apply ey.injective
    simp only [map_sub, map_mul, map_pow, AlgEquiv.apply_symm_apply]
    change a ^ 2 - ey (RatFunc.C (ex RatFunc.X)) * d ^ 2 = y
    rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
    exact he
  refine ⟨{
    F := F
    field := inferInstance
    algebra := inferInstance
    galois := inferInstance
    covers := ?_
    x := x
    y := y
    nonsquare := ?_
    noNorm := hnorm }⟩
  · intro z hz
    let zD : D := ⟨z, IntermediateField.subset_adjoin ℚ S hz⟩
    exact ⟨algebraMap B F (algebraMap E B (algebraMap D E zD)), rfl⟩
  · intro a he
    have hx0 : x ≠ 0 := (map_ne_zero (algebraMap B F)).mpr (by simpa using (hxb 0).symm)
    have ha : a ≠ 0 := by
      intro ha
      exact hx0 (by simpa [ha] using he.symm)
    apply hnorm ((y + 1) / 2) ((y - 1) / (2 * a))
    rw [← he]
    field_simp
    <;> ring

/- The three arrows are the identity and two matrices that anticommute. -/

private abbrev Mat (K : Type) := Matrix (Fin 2) (Fin 2) K
private abbrev ThreeRep (K : Type) :=
  Rep K (v := 2) (e := 3) (fun _ => 0) (fun _ => 1) (fun _ => 2)

private def diagM {K : Type} [Field K] (r : K) : Mat K :=
  !![r, 0; 0, -r]

private def swapM {K : Type} [Field K] (y : K) : Mat K :=
  !![0, y; 1, 0]

private def triple {K : Type} [Field K] (r y : K) : ThreeRep K :=
  ![1, diagM r, swapM y]

private lemma mat_zero_one {K : Type} [Field K] :
    (1 : Mat K) = !![1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma diag_sq {K : Type} [Field K] (r : K) :
    diagM r ^ 2 = Matrix.scalar (Fin 2) (r ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagM, pow_two, Matrix.scalar_apply]

private lemma swap_sq {K : Type} [Field K] (y : K) :
    swapM y ^ 2 = Matrix.scalar (Fin 2) y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapM, pow_two, Matrix.scalar_apply]

private lemma anti {K : Type} [Field K] (r y : K) :
    diagM r * swapM y = -(swapM y * diagM r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagM, swapM, mul_comm]

private lemma triple_indec (r y : ℂ) (hr : r ≠ 0) :
    Indecomposable (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2) (triple r y) := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  intro g hg hcomm
  have h10 : g 1 = g 0 := by simpa [triple] using hcomm 0
  let M : Mat ℂ := g 0
  have hd : M * diagM r = diagM r * M := by simpa [h10, triple, M] using hcomm 1
  have hs : M * swapM y = swapM y * M := by simpa [h10, triple, M] using hcomm 2
  have h01 := congrArg (fun A : Mat ℂ => A 0 1) hd
  have h10' := congrArg (fun A : Mat ℂ => A 1 0) hd
  have hdiag := congrArg (fun A : Mat ℂ => A 1 0) hs
  simp [diagM, swapM, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10' hdiag
  have hne : (2 : ℂ) * r ≠ 0 := mul_ne_zero two_ne_zero hr
  have h01z : M 0 1 = 0 := by
    apply (mul_eq_zero.mp (_ : M 0 1 * (2 * r) = 0)).resolve_right hne
    linear_combination -h01
  have h10z : M 1 0 = 0 := by
    apply (mul_eq_zero.mp (_ : M 1 0 * (2 * r) = 0)).resolve_right hne
    linear_combination h10'
  have hm : M = !![M 0 0, 0; 0, M 0 0] := by
    rw [eta_fin_two M]
    simp [h01z, h10z, hdiag]
  have hi : M 0 0 * M 0 0 = M 0 0 := by
    have hi := congrArg (fun A : Mat ℂ => A 0 0) (hg 0)
    change (M * M) 0 0 = M 0 0 at hi
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01z] using hi
  have ho : M 0 0 * (M 0 0 - 1) = 0 := by linear_combination hi
  rcases mul_eq_zero.mp ho with h | h
  · left
    have hm0 : M = 0 := by
      rw [hm, h]
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    intro i
    fin_cases i <;> simpa [h10, M] using hm0
  · right
    have hm1 : M = 1 := by rw [hm, sub_eq_zero.mp h, mat_zero_one]
    intro i
    fin_cases i <;> simpa [h10, M] using hm1

private def conjHom {K : Type} [Field K] (u : (Mat K)ˣ) : Mat K →+* Mat K where
  toFun M := ↑u * M * ↑u⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_add' A B := by simp [mul_add, add_mul]
  map_mul' A B := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑u⁻¹ : Mat K), Units.inv_mul, one_mul]

private lemma conj_scalar {K : Type} [Field K] (u : (Mat K)ˣ) (z : K) :
    conjHom u (Matrix.scalar (Fin 2) z) = Matrix.scalar (Fin 2) z := by
  change u.val * Matrix.scalar (Fin 2) z * (u⁻¹ : (Mat K)ˣ).val = _
  rw [(Matrix.scalar_commute z (Commute.all z) u.val).symm.eq, mul_assoc]
  simp

private lemma conj_trace {K : Type} [Field K] (u : (Mat K)ˣ) (M : Mat K) :
    (conjHom u M).trace = M.trace := by
  change (u.val * M * (u⁻¹ : (Mat K)ˣ).val).trace = _
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  simp

private lemma norm_of_matrices {K : Type} [Field K] {x y : K}
    (hx : ∀ a : K, a ^ 2 ≠ x) (P Q : Mat K)
    (hP : P ^ 2 = Matrix.scalar (Fin 2) x)
    (hQ : Q ^ 2 = Matrix.scalar (Fin 2) y)
    (hp : P.trace = 0) (hq : Q.trace = 0)
    (hPQ : P * Q = -(Q * P)) :
    ∃ a b : K, a ^ 2 - x * b ^ 2 = y := by
  have hp' : P 1 1 = -(P 0 0) := by
    have e : P 0 0 + P 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hp
    linear_combination e
  have hq' : Q 1 1 = -(Q 0 0) := by
    have e : Q 0 0 + Q 1 1 = 0 := by simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hq
    linear_combination e
  have eP := congrArg (fun M : Mat K => M 0 0) hP
  have eQ := congrArg (fun M : Mat K => M 0 0) hQ
  have ePQ := congrArg (fun M : Mat K => M 0 0) hPQ
  simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] at eP eQ ePQ
  have hn : P 1 0 ≠ 0 := by
    intro h
    apply hx (P 0 0)
    simpa [h, pow_two] using eP
  refine ⟨Q 0 0 - P 0 0 * (Q 1 0 / P 1 0), Q 1 0 / P 1 0, ?_⟩
  field_simp
  linear_combination (P 1 0)^2 * eQ + (Q 1 0)^2 * eP - P 1 0 * Q 1 0 * ePQ

private lemma map_scalar {K L : Type} [Field K] [Field L] (f : K →+* L) (x : K) :
    f.mapMatrix (Matrix.scalar (Fin 2) x) = Matrix.scalar (Fin 2) (f x) := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split <;> simp_all

private lemma no_descent {K : Type} [Field K] [Algebra K ℂ] (x y : K) (r : ℂ)
    (hr : r ^ 2 = algebraMap K ℂ x) (hx : ∀ a : K, a ^ 2 ≠ x)
    (hn : ∀ a b : K, a ^ 2 - x * b ^ 2 ≠ y) (B : ThreeRep K) :
    ¬ Isomorphic (v := 2) (e := 3) (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2)
      (fun a => (algebraMap K ℂ).mapMatrix (B a)) (triple r (algebraMap K ℂ y)) := by
  rintro ⟨g, hg⟩
  let f := (algebraMap K ℂ).mapMatrix (m := Fin 2)
  have hf : Function.Injective f := by
    intro A B e
    ext i j
    exact (algebraMap K ℂ).injective (congrArg (fun M : Mat ℂ => M i j) e)
  have e0 : (g 1).val * f (B 0) = (g 0).val := by simpa [f, triple] using hg 0
  have eU : f (B 0) = ((g 1)⁻¹ * g 0 : (Mat ℂ)ˣ).val :=
    (Units.eq_inv_mul_iff_mul_eq _).mpr e0
  have eDet : IsUnit (B 0).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have h' : IsUnit (f (B 0)).det := (Matrix.isUnit_iff_isUnit_det _).mp
      (eU ▸ (((g 1)⁻¹ * g 0 : (Mat ℂ)ˣ).isUnit))
    have hh := (algebraMap K ℂ).map_det (B 0)
    change algebraMap K ℂ (B 0).det = (f (B 0)).det at hh
    rw [← hh, hz, map_zero] at h'
    exact not_isUnit_zero h'
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr eDet
  let g0 := g 0
  let H := conjHom g0⁻¹
  let P : Mat K := (u⁻¹ : (Mat K)ˣ).val * B 1
  let Q : Mat K := (u⁻¹ : (Mat K)ˣ).val * B 2
  have e (a : Fin 3) :
      f ((u⁻¹ : (Mat K)ˣ).val * B a) = H (triple r (algebraMap K ℂ y) a) := by
    change f ((u⁻¹ : (Mat K)ˣ).val * B a) =
      (g0⁻¹ : (Mat ℂ)ˣ).val * triple r (algebraMap K ℂ y) a * ((g0⁻¹)⁻¹ : (Mat ℂ)ˣ).val
    rw [inv_inv, mul_assoc]
    apply (Units.eq_inv_mul_iff_mul_eq g0).mpr
    change g0.val * f ((u⁻¹ : (Mat K)ˣ).val * B a) =
      triple r (algebraMap K ℂ y) a * g0.val
    rw [map_mul]
    conv_lhs => rw [show g0.val = (g 1).val * f u.val from by rw [hu, e0]]
    rw [mul_assoc, ← mul_assoc (f u.val), ← map_mul, Units.mul_inv, map_one, one_mul]
    exact hg a
  have hP : f P = H (diagM r) := e 1
  have hQ : f Q = H (swapM (algebraMap K ℂ y)) := e 2
  have sqP : P ^ 2 = Matrix.scalar (Fin 2) x := by
    apply hf
    rw [map_pow, hP, ← map_pow, diag_sq, hr, conj_scalar]
    exact (map_scalar _ _).symm
  have sqQ : Q ^ 2 = Matrix.scalar (Fin 2) y := by
    apply hf
    rw [map_pow, hQ, ← map_pow, swap_sq, conj_scalar]
    exact (map_scalar _ _).symm
  have hc : P * Q = -(Q * P) := by
    apply hf
    have hleft : f (P * Q) = H (diagM r * swapM (algebraMap K ℂ y)) := by
      rw [map_mul, hP, hQ, map_mul]
    have hright : f (-(Q * P)) = H (-(swapM (algebraMap K ℂ y) * diagM r)) := by
      rw [map_neg, map_mul, hP, hQ, map_neg, map_mul]
    rw [hleft, hright, anti]
  have tr (A : Mat K) : algebraMap K ℂ A.trace = (f A).trace := by
    exact AddMonoidHom.map_trace (algebraMap K ℂ) A
  have trP : P.trace = 0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero, tr, hP, conj_trace]
    simp [diagM, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have trQ : Q.trace = 0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero, tr, hQ, conj_trace]
    simp [swapM, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  obtain ⟨a, b, h⟩ := norm_of_matrices hx P Q sqP sqQ trP trQ hc
  exact hn a b h

private lemma iso_trans {A B C : ThreeRep ℂ}
    (hAB : Isomorphic (v := 2) (e := 3) (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2) A B)
    (hBC : Isomorphic (v := 2) (e := 3) (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2) B C) :
    Isomorphic (v := 2) (e := 3) (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2) A C := by
  obtain ⟨g, hg⟩ := hAB
  obtain ⟨j, hj⟩ := hBC
  refine ⟨fun i => j i * g i, fun a => ?_⟩
  change ((j 1).val * (g 1).val) * A a = C a * ((j 0).val * (g 0).val)
  rw [mul_assoc, hg a, ← mul_assoc, hj a, mul_assoc]

private lemma iso_map {A B : ThreeRep ℂ} (f : ℂ →+* ℂ)
    (h : Isomorphic (v := 2) (e := 3) (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2) A B) :
    Isomorphic (v := 2) (e := 3) (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2)
      (fun a => f.mapMatrix (m := Fin 2) (A a)) (fun a => f.mapMatrix (m := Fin 2) (B a)) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨fun i => Units.map f.mapMatrix.toMonoidHom (g i), fun a => ?_⟩
  change f.mapMatrix (g 1).val * f.mapMatrix (A a) =
    f.mapMatrix (B a) * f.mapMatrix (g 0).val
  rw [← map_mul, ← map_mul, hg a]

private lemma triple_aut (f : ℂ →+* ℂ) (r x y : ℂ) (hr : r ^ 2 = x)
    (hx : f x = x) (hy : f y = y) (hy0 : y ≠ 0) :
    Isomorphic (v := 2) (e := 3) (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2)
      (fun a => f.mapMatrix (triple r y a)) (triple r y) := by
  have he : (fun a => f.mapMatrix (triple r y a)) = triple (f r) y := by
    funext a
    fin_cases a
    · change f.mapMatrix 1 = 1
      exact map_one _
    · change f.mapMatrix (diagM r) = diagM (f r)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, diagM]
    · change f.mapMatrix (swapM y) = swapM y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, swapM, hy]
  have hsq : (f r)^2 = r^2 := by rw [← map_pow, hr, hx]
  rw [he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · rw [h]
    exact ⟨fun _ => 1, by intro a; simp⟩
  · rw [h]
    have hdet : IsUnit (swapM y).det := by
      apply isUnit_iff_ne_zero.mpr
      simpa [swapM, Matrix.det_fin_two] using hy0
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
    refine ⟨fun _ => u, fun a => ?_⟩
    change u.val * triple (-r) y a = triple r y a * u.val
    rw [hu]
    fin_cases a
    · change swapM y * 1 = 1 * swapM y
      simp
    · change swapM y * diagM (-r) = diagM r * swapM y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [swapM, diagM, mul_comm]
    · rfl

private noncomputable def coeffs {D : Type} (p : MvPolynomial D ℂ) : Finset ℂ :=
  p.support.image p.coeff

private abbrev ThreeFamily :=
  Family ℂ (v := 2) (e := 3) (fun _ => 0) (fun _ => 1) (fun _ => 2)

private noncomputable def constants {n : ℕ} (Fs : Fin n → ThreeFamily) : Finset ℂ :=
  Finset.univ.biUnion fun i =>
    (Fs i).equations.toFinset.biUnion coeffs ∪
    Finset.univ.biUnion fun a =>
      Finset.univ.biUnion fun j =>
        Finset.univ.biUnion fun l => coeffs ((Fs i).arrows a j l)

private lemma mem_constants_eq {n : ℕ} (Fs : Fin n → ThreeFamily) (i : Fin n)
    {p : MvPolynomial (Fin (Fs i).ambientDim) ℂ} (hp : p ∈ (Fs i).equations)
    {m} (hm : m ∈ p.support) : p.coeff m ∈ constants Fs := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ _, Finset.mem_union_left _ ?_⟩
  exact Finset.mem_biUnion.mpr
    ⟨p, List.mem_toFinset.mpr hp, Finset.mem_image_of_mem p.coeff hm⟩

private lemma mem_constants_arr {n : ℕ} (Fs : Fin n → ThreeFamily) (i : Fin n)
    (a : Fin 3) (j l : Fin 2) {m} (hm : m ∈ ((Fs i).arrows a j l).support) :
    ((Fs i).arrows a j l).coeff m ∈ constants Fs := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
  exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩⟩⟩

private lemma eval_comm {D : Type} (f : ℂ →+* ℂ) (x : D → ℂ) (p : MvPolynomial D ℂ)
    (h : ∀ m ∈ p.support, f (p.coeff m) = p.coeff m) :
    f (MvPolynomial.eval x p) = MvPolynomial.eval (f ∘ x) p := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, Function.comp_apply]
  exact Finset.sum_congr rfl fun m hm => by rw [h m hm]

private lemma acyclic_three :
    ∀ i : Fin 2, ¬ Relation.TransGen (fun j l => ∃ _ : Fin 3, 0 = j ∧ 1 = l) i i := by
  intro i h
  have hf : (fun j l : Fin 2 => ∃ _ : Fin 3, 0 = j ∧ 1 = l) ≤ (· < ·) := by
    rintro _ _ ⟨_, rfl, rfl⟩
    decide
  have H := Relation.TransGen.mono hf i i h
  have lt_of_path (a b : Fin 2) (p : Relation.TransGen (· < ·) a b) : a < b := by
    induction p with
    | single h => exact h
    | tail _ h ih => exact lt_trans ih h
  exact (lt_irrefl i) (lt_of_path i i H)

/- Galois invariance of the orbit forces its unique parameter point to descend. -/

set_option maxHeartbeats 1000000 in
private theorem no_families {n : ℕ} (Fs : Fin n → ThreeFamily)
    (cover : ∀ A : ThreeRep ℂ, Indecomposable
        (s := fun _ => 0) (t := fun _ => 1) (d := fun _ => 2) A →
      ∃! z : (i : Fin n) × (Fs i).Point, Isomorphic ((Fs z.1).rep z.2) A) : False := by
  classical
  obtain ⟨D⟩ := field_data (constants Fs : Set ℂ) (Finset.finite_toSet _).countable
  let K := D.F
  letI : Field K := D.field
  letI : Algebra K ℂ := D.algebra
  letI : IsGalois K ℂ := D.galois
  let x : K := D.x
  let y : K := D.y
  let f := algebraMap K ℂ
  have hx0 : f x ≠ 0 := (map_ne_zero f).mpr (by simpa using (D.nonsquare 0).symm)
  have hy0 : f y ≠ 0 := (map_ne_zero f).mpr (by simpa using (D.noNorm 0 0).symm)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f x) (n := 2) (by decide)
  have hr0 : r ≠ 0 := by
    intro h
    apply hx0
    simpa [h] using hr.symm
  obtain ⟨⟨i, p⟩, hi, unique⟩ := cover (triple r (f y)) (triple_indec r (f y) hr0)
  have hfix (σ : ℂ ≃ₐ[K] ℂ) (z : ℂ)
      (hz : z ∈ (constants Fs : Set ℂ)) : σ z = z := by
    obtain ⟨q, rfl⟩ := D.covers hz
    exact σ.commutes q
  have point_fixed (σ : ℂ ≃ₐ[K] ℂ) : ∀ j, σ (p.val j) = p.val j := by
    let ρ := σ.toRingEquiv.toRingHom
    let p' : (Fs i).Point := ⟨ρ ∘ p.val, by
      intro q hq
      rw [← eval_comm ρ p.val q (fun m hm => hfix σ _ (mem_constants_eq Fs i hq hm))]
      exact (congrArg ρ (p.property q hq)).trans (map_zero ρ)⟩
    have hrp : (Fs i).rep p' = fun a => ρ.mapMatrix ((Fs i).rep p a) := by
      funext a j l
      exact (eval_comm ρ p.val ((Fs i).arrows a j l)
        (fun m hm => hfix σ _ (mem_constants_arr Fs i a j l hm))).symm
    have hi' : Isomorphic ((Fs i).rep p') (triple r (f y)) := by
      rw [hrp]
      exact iso_trans (iso_map ρ hi) (triple_aut ρ r (f x) (f y) hr
        (σ.commutes x) (σ.commutes y) hy0)
    have hh : (⟨i, p'⟩ : (i : Fin n) × (Fs i).Point) = ⟨i, p⟩ :=
      unique ⟨i, p'⟩ hi'
    have e : p' = p := eq_of_heq (Sigma.mk.inj_iff.mp hh).2
    intro j
    exact congrArg (fun z : (Fs i).Point => z.val j) e
  have hmem (j : Fin (Fs i).ambientDim) : p.val j ∈ f.fieldRange :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (p.val j)).mpr (fun σ => point_fixed σ j)
  have hp (a : Fin 3) (j l : Fin 2) :
      ∃ w : K, f w = (Fs i).rep p a j l := by
    apply RingHom.mem_fieldRange.mp
    exact MvPolynomial.eval_mem (s := f.fieldRange)
      (fun m hm => D.covers (mem_constants_arr Fs i a j l hm)) hmem
  choose B hB using hp
  have H : (fun a => f.mapMatrix (B a)) = (Fs i).rep p := by
    funext a j l
    exact hB a j l
  exact no_descent x y r hr D.nonsquare D.noNorm B (H.symm ▸ hi)

end OMA.P_mo_481999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481999.main) := by
  intro h
  obtain ⟨n, Fs, _, hcover⟩ :=
    h ℂ 2 3 (fun _ => 0) (fun _ => 1) (fun _ => 2) OMA.P_mo_481999.acyclic_three
  exact OMA.P_mo_481999.no_families Fs hcover
