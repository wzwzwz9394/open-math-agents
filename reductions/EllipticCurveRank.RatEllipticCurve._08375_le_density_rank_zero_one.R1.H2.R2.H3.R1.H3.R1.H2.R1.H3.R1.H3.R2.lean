import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Algebra.Homology.ShortComplex.Homology
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

/-!
Reduction R2 of
EllipticCurveRank.RatEllipticCurve._08375_le_density_rank_zero_one.R1.H2.R2.H3.R1.H3.R1.H2.R1.H3.R1.H3

Constructs the Galois-cohomological orbit injection from nontrivial everywhere locally soluble
G5Tilde(Q)-orbits in G5Tilde(Qbar) * v0(E.A, E.B) into nonzero elements of the cohomological
5-Selmer group Sel_5(E) inside H^1(G_Q, E(Qbar)[5]), reducing it to three independent pillars:
1. H1: Geometric action and kernel of Stab_{G5Tilde(Qbar)}(v0(E.A, E.B)) on E(Qbar) subset P^4(Qbar).
2. H2: Heisenberg 5-torsion lifting from E(Qbar)[5] into Stab_{G5Tilde(Qbar)}(v0(E.A, E.B)).
3. H3: Local algebraic solubility (Hensel-Tarski density) producing G_{K_w}-invariant points in
   C_v(Qbar) at every infinite and finite place w of Q from real and p-adic solubility.

Unconditionally proved inside this file:
- Complete degree-1 continuous cohomology API for TopRep over TopModuleCat (homogeneous 1-cocycles
  from locally constant inhomogeneous 1-cocycles, coboundary characterization, and functoriality).
- Exact 4x4 Pfaffian characterization of the rank <= 2 locus of v0(E.A, E.B) over Qbar as the
  elliptic curve E(Qbar) embedded by |5 O_E|, together with projective injectivity and G_Q-equivariance.
- Unconditional construction of the G_Q-equivariant stabilizer homomorphism Phi : Stab -> E(Qbar)[5]
  from H1, and direct rational descent of G5Tilde(Qbar)-elements modulo the central torus K(Qbar)
  via InfiniteGalois.fixedField_bot.
- Assembly of the injective map f : orbs E.A E.B -> {xi : Sel_5(E) // xi != 0}.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open CategoryTheory ContinuousCohomology Matrix
open ContinuousLinearMap (mk_apply)
open ConcreteCategory (ofHom)
open Field (absoluteGaloisGroup)
open LinearMap (ker)
open TopRep (res)
open Rat (castHom)
open scoped BigOperators Classical

private abbrev Qbar := AlgebraicClosure ℚ
private abbrev F5 := Fin 5
private abbrev M5 (R : Type) := Matrix F5 F5 R
private abbrev G5 (R : Type) [CommRing R] := GL F5 R × GL F5 R

private def d1 {R : Type} [CommRing R] (g : G5 R) : Prop :=
  g.1.det * g.2.det ^ 2 = 1

private def act {R : Type} [CommRing R] (g : G5 R) (v : F5 → M5 R) : F5 → M5 R :=
  fun i => ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)

private def rel (u v : F5 → M5 ℚ) : Prop :=
  ∃ g : G5 ℚ, d1 g ∧ act g u = v

private def eMat (p q : F5) (c : ℚ) : M5 ℚ :=
  single p q c - single q p c

private def v0 (a b : ℤ) : F5 → M5 ℚ :=
  ![eMat 0 2 1 + eMat 2 4 (-a) + eMat 3 4 b, eMat 0 3 1 + eMat 1 2 1,
    eMat 0 4 1 + eMat 2 3 (-1), eMat 1 3 1 + eMat 2 4 (-1), eMat 1 4 1]

private def mv (K : Type) [Field K] [CharZero K] (v : F5 → M5 ℚ) : F5 → M5 K :=
  fun i => (v i).map (castHom K)

private noncomputable def embedE (E : RatEllipticCurve) : (E.toWeierstrass.baseChange Qbar).Point → (F5 → Qbar)
  | .zero => ![0, 0, 0, 0, 1]
  | .some x y _ => ![1, x, y, x ^ 2, x * y]

private noncomputable def mapG5 (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) : G5 Qbar :=
  (GeneralLinearGroup.map σ.toAlgHom.toRingHom g.1,
   GeneralLinearGroup.map σ.toAlgHom.toRingHom g.2)

private def isStab (E : RatEllipticCurve) (g : G5 Qbar) : Prop :=
  d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B)

/- Section 1: Basic algebraic properties of G5, act, mapG5, and rational descent -/

private lemma act_one {R : Type} [CommRing R] (v : F5 → M5 R) : act (1, 1) v = v := by
  funext i
  simp [act, Matrix.one_apply]

private lemma act_mul {R : Type} [CommRing R] (g h : G5 R) (v : F5 → M5 R) :
    act (g.1 * h.1, g.2 * h.2) v = act g (act h v) := by
  funext i
  dsimp only [act]
  simp only [Units.val_mul, Matrix.mul_apply, Matrix.transpose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Finset.smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.sum_smul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

private lemma act_prod {R : Type} [CommRing R] (g h : G5 R) (v : F5 → M5 R) :
    act (g * h) v = act g (act h v) :=
  act_mul g h v

private lemma d1_one {R : Type} [CommRing R] : d1 ((1, 1) : G5 R) := by
  simp [d1]

private lemma d1_mul {R : Type} [CommRing R] {g h : G5 R} (hg : d1 g) (hh : d1 h) :
    d1 (g.1 * h.1, g.2 * h.2) := by
  dsimp only [d1] at hg hh ⊢
  simp only [map_mul, mul_pow]
  rw [mul_mul_mul_comm, hg, hh, one_mul]

private lemma d1_inv {R : Type} [CommRing R] {g : G5 R} (hg : d1 g) :
    d1 (g.1⁻¹, g.2⁻¹) := by
  dsimp only [d1] at hg ⊢
  simp only [map_inv, inv_pow]
  have hi := congrArg Inv.inv hg
  simpa only [_root_.mul_inv_rev, inv_one, mul_comm] using hi

private lemma d1_mapG5 (σ : absoluteGaloisGroup ℚ) {g : G5 Qbar} (hg : d1 g) :
    d1 (mapG5 σ g) := by
  dsimp only [d1, mapG5] at hg ⊢
  rw [GeneralLinearGroup.map_det, GeneralLinearGroup.map_det, ← map_pow, ← map_mul, hg, map_one]

private lemma mapG5_one (σ : absoluteGaloisGroup ℚ) : mapG5 σ (1, 1) = (1, 1) := by
  ext a b <;> simp [mapG5, GeneralLinearGroup.map_apply, Matrix.one_apply, apply_ite]

private lemma mapG5_mul (σ : absoluteGaloisGroup ℚ) (g h : G5 Qbar) :
    mapG5 σ (g.1 * h.1, g.2 * h.2) =
      ((mapG5 σ g).1 * (mapG5 σ h).1, (mapG5 σ g).2 * (mapG5 σ h).2) := by
  ext a b <;> simp [mapG5, GeneralLinearGroup.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma mapG5_inv (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) :
    mapG5 σ (g.1⁻¹, g.2⁻¹) = ((mapG5 σ g).1⁻¹, (mapG5 σ g).2⁻¹) := by
  have h1 : (mapG5 σ g).1 * (GeneralLinearGroup.map σ.toAlgHom.toRingHom g.1⁻¹) = 1 := by
    have := congrArg Prod.fst (mapG5_mul σ g (g.1⁻¹, g.2⁻¹))
    simp only [mul_inv_cancel, mapG5_one] at this
    exact this.symm
  have h2 : (mapG5 σ g).2 * (GeneralLinearGroup.map σ.toAlgHom.toRingHom g.2⁻¹) = 1 := by
    have := congrArg Prod.snd (mapG5_mul σ g (g.1⁻¹, g.2⁻¹))
    simp only [mul_inv_cancel, mapG5_one] at this
    exact this.symm
  exact Prod.ext (eq_inv_of_mul_eq_one_right h1) (eq_inv_of_mul_eq_one_right h2)

private lemma mapG5_comp (σ τ : absoluteGaloisGroup ℚ) (g : G5 Qbar) :
    mapG5 (σ * τ) g = mapG5 σ (mapG5 τ g) := by
  ext a b <;> simp [mapG5, GeneralLinearGroup.map_apply]

private lemma mapG5_prod (σ : absoluteGaloisGroup ℚ) (g h : G5 Qbar) :
    mapG5 σ (g * h) = mapG5 σ g * mapG5 σ h :=
  mapG5_mul σ g h

private lemma mapG5_inverse (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) :
    mapG5 σ g⁻¹ = (mapG5 σ g)⁻¹ :=
  mapG5_inv σ g

private lemma σ_castHom (σ : absoluteGaloisGroup ℚ) (q : ℚ) :
    σ.toAlgHom (castHom Qbar q) = castHom Qbar q := by
  have h : σ.toAlgHom.toRingHom.comp (castHom Qbar) = castHom Qbar := RingHom.ext_rat _ _
  exact RingHom.congr_fun h q

private lemma σ_ne_zero (σ : absoluteGaloisGroup ℚ) {x : Qbar} (hx : x ≠ 0) :
    σ.toAlgHom x ≠ 0 :=
  (map_ne_zero_iff σ.toAlgHom.toRingHom σ.toAlgHom.toRingHom.injective).mpr hx

private lemma act_mapG5_rat (σ : absoluteGaloisGroup ℚ) (g : G5 Qbar) (u v : F5 → M5 ℚ)
    (h : act g (mv Qbar u) = mv Qbar v) :
    act (mapG5 σ g) (mv Qbar u) = mv Qbar v := by
  funext i
  ext a b
  have hi := congrArg (fun M : M5 Qbar => σ.toAlgHom (M a b)) (congrFun h i)
  simp only [act, mv, mapG5, GeneralLinearGroup.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, map_sum, map_mul,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ_castHom] at hi ⊢
  exact hi

private lemma act_central {μ : Qbarˣ} {g : G5 Qbar}
    (h1 : g.1.1 = (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) • (1 : M5 Qbar))
    (h2 : g.2.1 = (μ : Qbar) • (1 : M5 Qbar))
    (v : F5 → M5 Qbar) : act g v = v := by
  funext i
  dsimp only [act]
  rw [h1, h2]
  have hμ : (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) * ((μ : Qbar) * (μ : Qbar)) = 1 := by
    have : ((μ⁻¹ : Qbarˣ) : Qbar) * (μ : Qbar) = 1 := Units.inv_mul μ
    calc (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) * ((μ : Qbar) * (μ : Qbar))
        = (((μ⁻¹ : Qbarˣ) : Qbar) * (μ : Qbar)) * (((μ⁻¹ : Qbarˣ) : Qbar) * (μ : Qbar)) := by ring
      _ = 1 := by rw [this, mul_one]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc ((μ⁻¹ : Qbarˣ) : Qbar) ^ 2 * ((μ : Qbar) * v i a b * (μ : Qbar))
      = (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2 * ((μ : Qbar) * (μ : Qbar))) * v i a b := by ring
    _ = v i a b := by rw [hμ, one_mul]

private lemma scalar_of_galois_fixed {K : Type} [Field K] [CharZero K]
    (x : AlgebraicClosure K) (hx : ∀ σ : absoluteGaloisGroup K, σ.toAlgHom x = x) :
    ∃ q : K, algebraMap K (AlgebraicClosure K) q = x := by
  have hmem : x ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) :=
    (InfiniteGalois.mem_bot_iff_fixed x).2 fun σ => hx σ
  exact IntermediateField.mem_bot.mp hmem

private lemma rat_of_fixed (x : Qbar) (hx : ∀ σ : absoluteGaloisGroup ℚ, σ.toAlgHom x = x) :
    ∃ q : ℚ, castHom Qbar q = x := by
  obtain ⟨q, hq⟩ := scalar_of_galois_fixed x hx
  have heq : algebraMap ℚ Qbar = castHom Qbar := RingHom.ext_rat _ _
  exact ⟨q, (RingHom.congr_fun heq q).symm.trans hq⟩

set_option maxRecDepth 1024 in
private lemma rat_gl_of_fixed (g : GL F5 Qbar)
    (hg : ∀ σ : absoluteGaloisGroup ℚ, ∀ a b : F5, σ.toAlgHom (g.1 a b) = g.1 a b) :
    ∃ gq : GL F5 ℚ, GeneralLinearGroup.map (castHom Qbar) gq = g := by
  have hM : ∃ M : M5 ℚ, M.map (castHom Qbar) = g.1 := by
    choose f hf using fun a b => rat_of_fixed (g.1 a b) (fun σ => hg σ a b)
    refine ⟨Matrix.of f, ?_⟩
    ext a b
    exact hf a b
  rcases hM with ⟨M, hM⟩
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    have h1 : g.1.det = 0 := by
      rw [← hM]
      change ((castHom Qbar).mapMatrix M).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    exact (GeneralLinearGroup.det_ne_zero g) h1
  let gq : GL F5 ℚ := Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet_ne
  refine ⟨gq, ?_⟩
  ext a b
  simpa [gq, GeneralLinearGroup.map_apply] using congrFun (congrFun hM a) b

private lemma mul_row_act (g : G5 Qbar) (v : F5 → M5 Qbar) (x : F5 → Qbar) :
    (∑ i : F5, x i • act g v i) =
      g.2.1 * (∑ j : F5, (∑ i : F5, x i * g.1.1 i j) • v j) * g.2.1ᵀ := by
  dsimp only [act]
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_sum, Matrix.sum_mul,
    mul_smul_comm, smul_mul_assoc, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma rank_pullback_le (g : G5 Qbar) (v : F5 → M5 Qbar) (x : F5 → Qbar) :
    (∑ j : F5, (∑ i : F5, x i * g.1.1 i j) • v j).rank ≤
      (∑ i : F5, x i • act g v i).rank := by
  rw [mul_row_act]
  have h1 : (g.2.1 * (∑ j : F5, (∑ i : F5, x i * g.1.1 i j) • v j) * g.2.1ᵀ).rank =
      (g.2.1 * (∑ j : F5, (∑ i : F5, x i * g.1.1 i j) • v j)).rank := by
    refine Matrix.rank_mul_eq_left_of_det_ne_zero _ _ ?_
    rw [Matrix.det_transpose]
    exact g.2.det.ne_zero
  have h2 : (g.2.1 * (∑ j : F5, (∑ i : F5, x i * g.1.1 i j) • v j)).rank =
      (∑ j : F5, (∑ i : F5, x i * g.1.1 i j) • v j).rank :=
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ g.2.det.ne_zero
  rw [h1, h2]

/- Section 2: Pfaffian characterization of v0 over Qbar and embedE properties -/

private lemma det_skew_fin4 (N : Matrix (Fin 4) (Fin 4) Qbar) (hN : Nᵀ = -N) :
    N.det = (N 0 1 * N 2 3 - N 0 2 * N 1 3 + N 0 3 * N 1 2) ^ 2 := by
  have hdiag : ∀ i : Fin 4, N i i = 0 := by
    intro i
    have h := congrFun (congrFun hN i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : N i i + N i i = 0 := by
      calc N i i + N i i = N i i + (-N i i) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel _
    have h2' : (2 : Qbar) * N i i = 0 := by
      rw [two_mul]
      exact h2
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
  have hskew : ∀ i j : Fin 4, N j i = -N i j := fun i j => by
    have h := congrFun (congrFun hN i) j
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have h00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := by decide +kernel
  have h01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide +kernel
  have h02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide +kernel
  have h10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide +kernel
  have h11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide +kernel
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide +kernel
  have h20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide +kernel
  have h21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide +kernel
  have h22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide +kernel
  have h30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide +kernel
  have h31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide +kernel
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide +kernel
  rw [Matrix.det_succ_row_zero N, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [hs0, hs1, hs2, hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
  norm_num <;> ring

private lemma pfaffian_zero_of_rank_le_two (M : M5 Qbar) (hskew : Mᵀ = -M)
    (hrank : M.rank ≤ 2) (σ : Fin 4 → F5) :
    M (σ 0) (σ 1) * M (σ 2) (σ 3) - M (σ 0) (σ 2) * M (σ 1) (σ 3) +
      M (σ 0) (σ 3) * M (σ 1) (σ 2) = 0 := by
  let N : Matrix (Fin 4) (Fin 4) Qbar := M.submatrix σ σ
  have hNskew : Nᵀ = -N := by
    ext i j
    have h := congrFun (congrFun hskew (σ i)) (σ j)
    simpa [N, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.neg_apply] using h
  have hNrank : N.rank ≤ 2 :=
    (Matrix.rank_submatrix_le M σ σ).trans hrank
  have hNdet : N.det = 0 := by
    by_contra hne
    have h4 : N.rank = 4 := by
      simpa using Matrix.rank_of_det_ne_zero hne
    omega
  rw [det_skew_fin4 N hNskew] at hNdet
  exact eq_zero_of_pow_eq_zero hNdet

private lemma eMat_skew (p q : F5) (c : ℚ) : (eMat p q c)ᵀ = -(eMat p q c) := by
  simp [eMat, Matrix.transpose_single, neg_sub]

private lemma v0_skew (a b : ℤ) (i : F5) : (v0 a b i)ᵀ = -(v0 a b i) := by
  fin_cases i <;>
    simp only [v0, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Matrix.transpose_add, neg_add, eMat_skew]

private lemma v0_rank_le_two_imp_embedE (E : RatEllipticCurve) (x : F5 → Qbar)
    (hx : x ≠ 0) (hrank : (∑ i : F5, x i • mv Qbar (v0 E.A E.B) i).rank ≤ 2) :
    ∃ P : (E.toWeierstrass.baseChange Qbar).Point, ∃ c : Qbar, c ≠ 0 ∧ x = c • embedE E P := by
  let M : M5 Qbar := ∑ i : F5, x i • mv Qbar (v0 E.A E.B) i
  have hMskew : Mᵀ = -M := by
    dsimp only [M]
    rw [Matrix.transpose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul, ← smul_neg]
    congr 1
    ext r s
    have hs := congrFun (congrFun (v0_skew E.A E.B i) r) s
    simp only [mv, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply] at hs ⊢
    rw [hs, map_neg]
  have hpf0 := pfaffian_zero_of_rank_le_two M hMskew hrank ![1, 2, 3, 4]
  have hpf1 := pfaffian_zero_of_rank_le_two M hMskew hrank ![0, 2, 3, 4]
  have hpf3 := pfaffian_zero_of_rank_le_two M hMskew hrank ![0, 1, 2, 4]
  have hpf4 := pfaffian_zero_of_rank_le_two M hMskew hrank ![0, 1, 2, 3]
  have hsimp :
      (M 1 2 = x 1) ∧ (M 1 3 = x 3) ∧ (M 1 4 = x 4) ∧
      (M 0 1 = 0) ∧ (M 0 2 = x 0) ∧ (M 0 3 = x 1) ∧ (M 0 4 = x 2) ∧
      (M 2 3 = -x 2) ∧ (M 2 4 = -(E.A : Qbar) * x 0 - x 3) ∧ (M 3 4 = (E.B : Qbar) * x 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [M, mv, v0, eMat, Fin.sum_univ_five, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.single,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
        smul_eq_mul, map_add, map_sub, map_neg, map_intCast, map_one, map_zero,
        Matrix.of_apply, Fin.reduceEq, and_self, and_true, true_and, and_false, false_and, ↓reduceIte]
      ring
  rcases hsimp with ⟨h12, h13, h14, h01, h02, h03, h04, h23, h24, h34⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    h12, h13, h14, h01, h02, h03, h04, h23, h24, h34] at hpf0 hpf1 hpf3 hpf4
  by_cases hx0 : x 0 = 0
  · rw [hx0] at hpf0 hpf1 hpf4
    have hx1 : x 1 = 0 := by
      have hsq : x 1 * x 1 = 0 := by linear_combination hpf4
      exact mul_self_eq_zero.mp hsq
    rw [hx1] at hpf0 hpf1
    have hx2 : x 2 = 0 := by
      have hsq : x 2 * x 2 = 0 := by linear_combination -hpf1
      exact mul_self_eq_zero.mp hsq
    rw [hx2] at hpf0
    have hx3 : x 3 = 0 := by
      have hsq : x 3 * x 3 = 0 := by linear_combination hpf0
      exact mul_self_eq_zero.mp hsq
    have hx4 : x 4 ≠ 0 := by
      intro h4
      apply hx
      funext i
      fin_cases i <;> assumption
    refine ⟨.zero, x 4, hx4, ?_⟩
    funext i
    fin_cases i <;> simp [embedE, hx0, hx1, hx2, hx3]
  · let c : Qbar := x 0
    let u1 : Qbar := x 1 / c
    let u2 : Qbar := x 2 / c
    have hx1 : x 1 = c * u1 := (mul_div_cancel₀ _ hx0).symm
    have hx2 : x 2 = c * u2 := (mul_div_cancel₀ _ hx0).symm
    have hx3 : x 3 = c * u1 ^ 2 := by
      have h : c * (x 3 - c * u1 ^ 2) = 0 := by
        linear_combination -hpf4 + (x 1 + c * u1) * hx1
      have hsub : x 3 - c * u1 ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hx0
      exact sub_eq_zero.mp hsub
    have hx4 : x 4 = c * (u1 * u2) := by
      have h : c * (x 4 - c * (u1 * u2)) = 0 := by
        linear_combination -hpf3 + x 2 * hx1 + c * u1 * hx2
      have hsub : x 4 - c * (u1 * u2) = 0 := (mul_eq_zero.mp h).resolve_left hx0
      exact sub_eq_zero.mp hsub
    have hweier : u2 ^ 2 = u1 ^ 3 + (E.A : Qbar) * u1 + (E.B : Qbar) := by
      have h : c ^ 2 * (u2 ^ 2 - (u1 ^ 3 + (E.A : Qbar) * u1 + (E.B : Qbar))) = 0 := by
        rw [hx1, hx2, hx3] at hpf1
        linear_combination -hpf1
      have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc2)
    have heq : (E.toWeierstrass.baseChange Qbar).Equation u1 u2 := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
        RatEllipticCurve.toWeierstrass, WeierstrassCurve.map, map_zero, map_intCast]
      linear_combination hweier
    letI : (E.toWeierstrass.baseChange Qbar).IsElliptic := by
      change (E.toWeierstrass.map (algebraMap ℚ Qbar)).IsElliptic
      infer_instance
    have hns : (E.toWeierstrass.baseChange Qbar).Nonsingular u1 u2 :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
    refine ⟨.some u1 u2 hns, c, hx0, ?_⟩
    funext i
    fin_cases i <;> simp [embedE, c, hx1, hx2, hx3, hx4]

private lemma embedE_proj_inj (E : RatEllipticCurve)
    {P₁ P₂ : (E.toWeierstrass.baseChange Qbar).Point} {c₁ c₂ : Qbar}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (heq : c₁ • embedE E P₁ = c₂ • embedE E P₂) :
    P₁ = P₂ := by
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero => rfl
    | some x₂ y₂ h₂ =>
      have h0 := congrFun heq 0
      simp [embedE] at h0
      exact absurd h0.symm hc₂
  | some x₁ y₁ h₁ =>
    cases P₂ with
    | zero =>
      have h0 := congrFun heq 0
      simp [embedE] at h0
      exact absurd h0 hc₁
    | some x₂ y₂ h₂ =>
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h2 := congrFun heq 2
      simp only [embedE, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one] at h0 h1 h2
      subst h0
      have hx : x₁ = x₂ := mul_left_cancel₀ hc₁ h1
      have hy : y₁ = y₂ := mul_left_cancel₀ hc₁ h2
      subst hx hy
      rfl

private noncomputable def pointAct (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) : (E.toWeierstrass.baseChange Qbar).Point :=
  WeierstrassCurve.Affine.Point.map σ.toAlgHom P

private lemma pointAct_eq (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    pointAct E σ P = E.toWeierstrass.galoisRepresentation.ρ σ P :=
  rfl

private lemma pointAct_neg (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    pointAct E σ (-P) = -pointAct E σ P :=
  map_neg (WeierstrassCurve.Affine.Point.map σ.toAlgHom) P

private lemma embedE_map (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    (fun i : F5 => σ.toAlgHom (embedE E P i)) =
      embedE E (pointAct E σ P) := by
  change (fun i : F5 => σ.toAlgHom (embedE E P i)) =
    embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom P)
  cases P with
  | zero =>
    change (fun i : F5 => σ.toAlgHom (embedE E 0 i)) =
      embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom 0)
    rw [WeierstrassCurve.Affine.Point.map_zero]
    funext i
    fin_cases i <;> simp [embedE]
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    funext i
    fin_cases i <;> simp [embedE]

/- Section 3: Degree-1 continuous cohomology API over TopModuleCat -/

private lemma topModuleCat_cokerπ_eq_zero_iff {R : Type*} [Ring R] [TopologicalSpace R]
    {M N : TopModuleCat R} (φ : M ⟶ N) (x : N) :
    TopModuleCat.cokerπ φ x = 0 ↔ ∃ m : M, φ m = x := by
  change Submodule.Quotient.mk (p := φ.hom.range) x = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

private noncomputable abbrev topModLeftData (S : ShortComplex (TopModuleCat ℤ)) :
    S.LeftHomologyData :=
  ⟨_, _, _, _, _, TopModuleCat.isLimitKer S.g, by simp, TopModuleCat.isColimitCoker _⟩

private noncomputable abbrev sc1 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) : ShortComplex (TopModuleCat ℤ) :=
  (TopRep.homogeneousCochains X).sc' 0 1 2

private noncomputable def sc1Iso {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) :
    (TopRep.homogeneousCochains X).sc 1 ≅ sc1 X :=
  (TopRep.homogeneousCochains X).isoSc' 0 1 2 (by simp) (by simp)

private lemma d01_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep ℤ G) (f : (TopRep.homogeneousCochains X).X 0) (x y : G) :
    (((TopRep.homogeneousCochains X).d 0 1) f).1 x y = f.1 y - f.1 x := by
  change (((TopRep.homogeneousCochains X).d 0 1).hom f).1 x y = f.1 y - f.1 x
  rw [TopRep.homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]

private lemma d12_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1) (x y z : G) :
    (((TopRep.homogeneousCochains X).d 1 2) F).1 x y z = F.1 y z - F.1 x z + F.1 x y := by
  change (((TopRep.homogeneousCochains X).d 1 2).hom F).1 x y z = F.1 y z - F.1 x z + F.1 x y
  rw [TopRep.homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]
  abel

private noncomputable def classOfCycle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) : continuousCohomology 1 X :=
  let D := topModLeftData (sc1 X)
  have hker : F ∈ (sc1 X).g.hom.ker := hF
  (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F, hker⟩))

private lemma classOfCycle_sub {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F₁ F₂ : (TopRep.homogeneousCochains X).X 1)
    (hF₁ : (TopRep.homogeneousCochains X).d 1 2 F₁ = 0)
    (hF₂ : (TopRep.homogeneousCochains X).d 1 2 F₂ = 0) :
    classOfCycle X F₂ hF₂ - classOfCycle X F₁ hF₁ =
      classOfCycle X (F₂ - F₁) (by rw [map_sub, hF₂, hF₁, sub_self]) := by
  dsimp only [classOfCycle]
  let D := topModLeftData (sc1 X)
  have h1 : (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F₂, hF₂⟩)) -
      (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F₁, hF₁⟩)) =
      (ShortComplex.homologyMap (sc1Iso X).inv)
        (D.homologyIso.inv (D.π (⟨F₂, hF₂⟩ - ⟨F₁, hF₁⟩))) := by
    rw [map_sub, map_sub, map_sub]
  exact h1

private lemma classOfCycle_eq_zero_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) :
    classOfCycle X F hF = 0 ↔
      ∃ f : (TopRep.homogeneousCochains X).X 0, (TopRep.homogeneousCochains X).d 0 1 f = F := by
  let D := topModLeftData (sc1 X)
  have hker : F ∈ (sc1 X).g.hom.ker := hF
  have hinjIso : Function.Injective (ShortComplex.homologyMap (sc1Iso X).inv) := by
    intro a b hab
    have h := congrArg (ShortComplex.homologyMap (sc1Iso X).hom) hab
    have hcomp : CategoryStruct.comp (ShortComplex.homologyMap (sc1Iso X).inv) (ShortComplex.homologyMap (sc1Iso X).hom) =
        𝟙 _ := by
      rw [← ShortComplex.homologyMap_comp, Iso.inv_hom_id, ShortComplex.homologyMap_id]
    have ha := ConcreteCategory.congr_hom hcomp a
    have hb := ConcreteCategory.congr_hom hcomp b
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at ha hb
    rw [← ha, ← hb, h]
  have hinjD : Function.Injective D.homologyIso.inv := by
    intro a b hab
    have := congrArg D.homologyIso.hom hab
    simpa using this
  have h0 : (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F, hker⟩)) = 0 ↔
      D.π ⟨F, hker⟩ = 0 := by
    constructor
    · intro h
      apply hinjD
      apply hinjIso
      simpa using h
    · intro h
      rw [h, map_zero, map_zero]
  change (ShortComplex.homologyMap (sc1Iso X).inv) (D.homologyIso.inv (D.π ⟨F, hker⟩)) = 0 ↔ _
  rw [h0]
  change TopModuleCat.cokerπ D.f' (⟨F, hker⟩ : D.K) = 0 ↔ _
  rw [topModuleCat_cokerπ_eq_zero_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, congrArg Subtype.val hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, Subtype.ext hf⟩

private lemma cochainsMap_f1_apply {G H : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep ℤ G} {Y : TopRep ℤ H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (F : (TopRep.homogeneousCochains X).X 1) (a b : H) :
    ((ContinuousCohomology.cochainsMap φ f).f 1 F).1 a b = f.hom (F.1 (φ a) (φ b)) := rfl

private lemma cochainsMap_d12 {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep ℤ G} {Y : TopRep ℤ H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) :
    (TopRep.homogeneousCochains Y).d 1 2 ((ContinuousCohomology.cochainsMap φ f).f 1 F) = 0 := by
  have hcomm := ConcreteCategory.congr_hom ((ContinuousCohomology.cochainsMap φ f).comm 1 2) F
  simp only [ConcreteCategory.comp_apply] at hcomm
  rw [hcomm, hF, map_zero]

private lemma map_classOfCycle {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {X : TopRep ℤ G} {Y : TopRep ℤ H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0) :
    (ContinuousCohomology.map φ f 1) (classOfCycle X F hF) =
      classOfCycle Y ((ContinuousCohomology.cochainsMap φ f).f 1 F) (cochainsMap_d12 φ f F hF) := by
  let α := ContinuousCohomology.cochainsMap φ f
  let D₁ := topModLeftData (sc1 X)
  let D₂ := topModLeftData (sc1 Y)
  let ψ' : sc1 X ⟶ sc1 Y := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map α
  let ψ : (TopRep.homogeneousCochains X).sc 1 ⟶ (TopRep.homogeneousCochains Y).sc 1 :=
    (HomologicalComplex.shortComplexFunctor _ _ 1).map α
  have hker₁ : F ∈ (sc1 X).g.hom.ker := hF
  have hker₂ : α.f 1 F ∈ (sc1 Y).g.hom.ker := cochainsMap_d12 φ f F hF
  have hsq : CategoryStruct.comp (sc1Iso X).inv ψ = CategoryStruct.comp ψ' (sc1Iso Y).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (HomologicalComplex.natIsoSc' _ _ 0 1 2 (by simp) (by simp)).hom.naturality α
  have hsqH : CategoryStruct.comp (ShortComplex.homologyMap (sc1Iso X).inv) (ShortComplex.homologyMap ψ) =
      CategoryStruct.comp (ShortComplex.homologyMap ψ') (ShortComplex.homologyMap (sc1Iso Y).inv) := by
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp, hsq]
  change (ShortComplex.homologyMap ψ)
      ((ShortComplex.homologyMap (sc1Iso X).inv) (D₁.homologyIso.inv (D₁.π ⟨F, hker₁⟩))) =
    (ShortComplex.homologyMap (sc1Iso Y).inv) (D₂.homologyIso.inv (D₂.π ⟨α.f 1 F, hker₂⟩))
  have hmove := ConcreteCategory.congr_hom hsqH (D₁.homologyIso.inv (D₁.π ⟨F, hker₁⟩))
  simp only [ConcreteCategory.comp_apply] at hmove
  rw [hmove]
  congr 1
  have h1 : D₁.homologyIso.inv (D₁.π ⟨F, hker₁⟩) = (sc1 X).homologyπ (D₁.cyclesIso.inv ⟨F, hker₁⟩) := by
    have h := ConcreteCategory.congr_hom D₁.π_comp_homologyIso_inv ⟨F, hker₁⟩
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  have h2 : D₂.homologyIso.inv (D₂.π ⟨α.f 1 F, hker₂⟩) =
      (sc1 Y).homologyπ (D₂.cyclesIso.inv ⟨α.f 1 F, hker₂⟩) := by
    have h := ConcreteCategory.congr_hom D₂.π_comp_homologyIso_inv ⟨α.f 1 F, hker₂⟩
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  rw [h1, h2]
  have hnat : (ShortComplex.homologyMap ψ') ((sc1 X).homologyπ (D₁.cyclesIso.inv ⟨F, hker₁⟩)) =
      (sc1 Y).homologyπ ((ShortComplex.cyclesMap ψ') (D₁.cyclesIso.inv ⟨F, hker₁⟩)) := by
    have h := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ')
      (D₁.cyclesIso.inv ⟨F, hker₁⟩)
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  rw [hnat]
  congr 1
  have hinj₂ : Function.Injective D₂.cyclesIso.hom := by
    intro a b hab
    have := congrArg D₂.cyclesIso.inv hab
    simpa using this
  apply hinj₂
  apply Subtype.ext
  have hl : (D₂.cyclesIso.hom ((ShortComplex.cyclesMap ψ') (D₁.cyclesIso.inv ⟨F, hker₁⟩))).1 =
      ((sc1 Y).iCycles ((ShortComplex.cyclesMap ψ') (D₁.cyclesIso.inv ⟨F, hker₁⟩))) := by
    have h := ConcreteCategory.congr_hom D₂.cyclesIso_hom_comp_i
      ((ShortComplex.cyclesMap ψ') (D₁.cyclesIso.inv ⟨F, hker₁⟩))
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  have hmid : (sc1 Y).iCycles ((ShortComplex.cyclesMap ψ') (D₁.cyclesIso.inv ⟨F, hker₁⟩)) =
      ψ'.τ₂ ((sc1 X).iCycles (D₁.cyclesIso.inv ⟨F, hker₁⟩)) := by
    have h := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ')
      (D₁.cyclesIso.inv ⟨F, hker₁⟩)
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  have hr : (sc1 X).iCycles (D₁.cyclesIso.inv ⟨F, hker₁⟩) = F := by
    have h := ConcreteCategory.congr_hom D₁.cyclesIso_inv_comp_iCycles ⟨F, hker₁⟩
    simp only [ConcreteCategory.comp_apply] at h
    exact h
  rw [hl, hmid, hr]
  have hrinv : D₂.cyclesIso.hom (D₂.cyclesIso.inv ⟨α.f 1 F, hker₂⟩) = ⟨α.f 1 F, hker₂⟩ := by
    have h := ConcreteCategory.congr_hom D₂.cyclesIso.inv_hom_id ⟨α.f 1 F, hker₂⟩
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
    exact h
  rw [hrinv]
  rfl

private lemma continuous_of_right_inv_open {G α : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace α] (U : Subgroup G) (hU : IsOpen (U : Set G))
    (f : G → α) (hf : ∀ x : G, ∀ u ∈ U, f (x * u) = f x) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hopen : IsOpen ((fun y : G => x * y) '' (U : Set G)) :=
    (Homeomorph.mulLeft x).isOpenMap _ hU
  have hmem : x ∈ (fun y : G => x * y) '' (U : Set G) := ⟨1, U.one_mem, mul_one x⟩
  have heq : f =ᶠ[nhds x] fun _ => f x := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact hf x u hu
  exact continuousAt_const.congr heq.symm

private noncomputable def homogeneousOfCocycle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (c : G → X)
    (hc : ∀ σ τ : G, c (σ * τ) = c σ + X.ρ σ (c τ))
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (hU0 : ∀ u ∈ U, c u = 0) :
    (TopRep.homogeneousCochains X).X 1 :=
  let Finner : G → C(G, X) := fun x =>
    ⟨fun y => X.ρ x (c (x⁻¹ * y)),
      continuous_of_right_inv_open U hU (fun y => X.ρ x (c (x⁻¹ * y))) fun y u hu => by
        rw [← mul_assoc, hc, hU0 u hu, map_zero, add_zero]⟩
  let F : C(G, C(G, X)) :=
    ⟨Finner,
      continuous_of_right_inv_open U hU Finner fun x u hu => by
        ext y
        change X.ρ (x * u) (c ((x * u)⁻¹ * y)) = X.ρ x (c (x⁻¹ * y))
        rw [_root_.mul_inv_rev, mul_assoc, hc, hU0 u⁻¹ (U.inv_mem hu), zero_add]
        have hu_cancel (p : X) : X.ρ u (X.ρ u⁻¹ p) = p := by
          rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            ContinuousLinearMap.one_apply]
        rw [map_mul, ContinuousLinearMap.mul_apply, hu_cancel]⟩
  ⟨F, by
    intro g
    ext x y
    change X.ρ g (X.ρ (g⁻¹ * x) (c ((g⁻¹ * x)⁻¹ * (g⁻¹ * y)))) = X.ρ x (c (x⁻¹ * y))
    have hidx : (g⁻¹ * x)⁻¹ * (g⁻¹ * y) = x⁻¹ * y := by group
    rw [hidx, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel_left]⟩

private lemma d12_homogeneousOfCocycle {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (c : G → X)
    (hc : ∀ σ τ : G, c (σ * τ) = c σ + X.ρ σ (c τ))
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (hU0 : ∀ u ∈ U, c u = 0) :
    (TopRep.homogeneousCochains X).d 1 2 (homogeneousOfCocycle X c hc U hU hU0) = 0 := by
  apply Subtype.ext
  ext x y z
  change (((TopRep.homogeneousCochains X).d 1 2) (homogeneousOfCocycle X c hc U hU hU0)).1 x y z = 0
  rw [d12_apply]
  change X.ρ y (c (y⁻¹ * z)) - X.ρ x (c (x⁻¹ * z)) + X.ρ x (c (x⁻¹ * y)) = 0
  have hcoc := hc (x⁻¹ * y) (y⁻¹ * z)
  have hmul : (x⁻¹ * y) * (y⁻¹ * z) = x⁻¹ * z := by group
  rw [hmul] at hcoc
  have happly := congrArg (X.ρ x) hcoc
  rw [map_add, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel_left] at happly
  rw [happly]
  abel

private lemma classOfCocycle_eq_zero_of_coboundary {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0)
    (P : X) (U : Subgroup G) (hU : IsOpen (U : Set G)) (hUP : ∀ u ∈ U, X.ρ u P = P)
    (hF_eq : ∀ x y : G, F.1 x y = X.ρ y P - X.ρ x P) :
    classOfCycle X F hF = 0 := by
  rw [classOfCycle_eq_zero_iff]
  let fC : C(G, X) :=
    ⟨fun x => X.ρ x P,
      continuous_of_right_inv_open U hU (fun x => X.ρ x P) fun x u hu => by
        rw [map_mul, ContinuousLinearMap.mul_apply, hUP u hu]⟩
  let f : (TopRep.homogeneousCochains X).X 0 :=
    ⟨fC, by
      intro g
      refine @ContinuousMap.ext G X _ _ _ _ fun x => ?_
      change X.ρ g (X.ρ (g⁻¹ * x) P) = X.ρ x P
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
  refine ⟨f, Subtype.ext ?_⟩
  ext x y
  rw [d01_apply]
  exact (hF_eq x y).symm

private lemma coboundary_of_classOfCocycle_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : TopRep ℤ G) (F : (TopRep.homogeneousCochains X).X 1)
    (hF : (TopRep.homogeneousCochains X).d 1 2 F = 0)
    (h0 : classOfCycle X F hF = 0) :
    ∃ P : X, ∀ σ : G, F.1 1 σ = X.ρ σ P - P := by
  rcases (classOfCycle_eq_zero_iff X F hF).mp h0 with ⟨f, hf⟩
  refine ⟨f.1 1, fun σ => ?_⟩
  have h1 : F.1 1 σ = f.1 σ - f.1 1 := by
    rw [← hf, d01_apply]
  have hinv := DFunLike.ext_iff.mp (f.2 σ) σ
  simp only [ContRepresentation.coind₁_apply_apply, inv_mul_cancel] at hinv
  rw [h1, ← hinv]

private lemma exists_open_fixing_g (g : G5 Qbar) :
    ∃ U : Subgroup (absoluteGaloisGroup ℚ),
      IsOpen (U : Set (absoluteGaloisGroup ℚ)) ∧ ∀ u ∈ U, mapG5 u g = g := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let S : Set Qbar :=
    (Set.range fun p : F5 × F5 => g.1.1 p.1 p.2) ∪ (Set.range fun p : F5 × F5 => g.2.1 p.1 p.2)
  have hSfin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let L : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨L.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen L, fun u hu => ?_⟩
  ext a b
  · change u.toAlgHom (g.1.1 a b) = g.1.1 a b
    exact hu ⟨g.1.1 a b, IntermediateField.subset_adjoin ℚ S (Or.inl ⟨(a, b), rfl⟩)⟩
  · change u.toAlgHom (g.2.1 a b) = g.2.1 a b
    exact hu ⟨g.2.1 a b, IntermediateField.subset_adjoin ℚ S (Or.inr ⟨(a, b), rfl⟩)⟩

private lemma exists_open_fixing_point (E : RatEllipticCurve)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    ∃ U : Subgroup (absoluteGaloisGroup ℚ),
      IsOpen (U : Set (absoluteGaloisGroup ℚ)) ∧
      ∀ u ∈ U, E.toWeierstrass.galoisRepresentation.ρ u P = P := by
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  cases P with
  | zero =>
    refine ⟨⊤, isOpen_univ, fun u _ => ?_⟩
    change WeierstrassCurve.Affine.Point.map u.toAlgHom
      (0 : (E.toWeierstrass.baseChange Qbar).Point) = 0
    rfl
  | some x y h =>
    let L : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ ({x, y} : Set Qbar)
    have : FiniteDimensional ℚ L :=
      IntermediateField.finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    refine ⟨L.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen L, fun u hu => ?_⟩
    have hx : u.toAlgHom x = x := hu ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    have hy : u.toAlgHom y = y := hu ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
    change WeierstrassCurve.Affine.Point.map u.toAlgHom (.some x y h) = .some x y h
    rw [WeierstrassCurve.Affine.Point.map_some]
    congr 1

/- Section 4: Stabilizer homomorphism Phi, rational descent, and local coboundary lemmas -/

private abbrev StabActProp : Prop :=
  ∀ E : RatEllipticCurve, ∀ g : G5 Qbar, d1 g → act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) →
    (∃ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℤ) • T = 0 ∧
      ∀ P : (E.toWeierstrass.baseChange Qbar).Point,
        ∃ c : Qbar, c ≠ 0 ∧ (fun i => ∑ k, embedE E P k * g.1⁻¹.1 k i) = c • embedE E (P + T)) ∧
    ((∃ c : Qbar, c ≠ 0 ∧ (fun i => ∑ k, embedE E 0 k * g.1⁻¹.1 k i) = c • embedE E 0) →
      ∃ μ : Qbarˣ, g.1.1 = (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) • (1 : M5 Qbar) ∧ g.2.1 = (μ : Qbar) • (1 : M5 Qbar))

private abbrev StabLiftProp : Prop :=
  ∀ E : RatEllipticCurve, ∀ T : (E.toWeierstrass.baseChange Qbar).Point, (5 : ℤ) • T = 0 →
    ∃ g : G5 Qbar, d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar (v0 E.A E.B) ∧
      ∃ c : Qbar, c ≠ 0 ∧ (fun i => ∑ k, embedE E 0 k * g.1⁻¹.1 k i) = c • embedE E T

private noncomputable def Phi (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g) :
    (E.toWeierstrass.baseChange Qbar).Point :=
  Classical.choose (h1 E g hg.1 hg.2).1

private lemma Phi_five (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g) :
    (5 : ℤ) • Phi E h1 g hg = 0 :=
  (Classical.choose_spec (h1 E g hg.1 hg.2).1).1

private lemma Phi_spec (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g)
    (P : (E.toWeierstrass.baseChange Qbar).Point) :
    ∃ c : Qbar, c ≠ 0 ∧
      (fun i => ∑ k, embedE E P k * g.1⁻¹.1 k i) = c • embedE E (P + Phi E h1 g hg) :=
  (Classical.choose_spec (h1 E g hg.1 hg.2).1).2 P

private lemma Phi_unique (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g)
    (T : (E.toWeierstrass.baseChange Qbar).Point)
    (hT : ∃ c : Qbar, c ≠ 0 ∧ (fun i => ∑ k, embedE E 0 k * g.1⁻¹.1 k i) = c • embedE E T) :
    Phi E h1 g hg = T := by
  rcases hT with ⟨c, hc, hce⟩
  obtain ⟨c', hc', hc'e⟩ := Phi_spec E h1 g hg 0
  rw [zero_add] at hc'e
  exact embedE_proj_inj E hc' hc (hc'e.symm.trans hce)

private lemma Phi_one (E : RatEllipticCurve) (h1 : StabActProp) :
    Phi E h1 (1, 1) ⟨d1_one, act_one _⟩ = 0 := by
  refine Phi_unique E h1 (1, 1) ⟨d1_one, act_one _⟩ 0 ⟨1, one_ne_zero, ?_⟩
  funext i
  simp [Matrix.one_apply]

private lemma isStab_inv (E : RatEllipticCurve) {g : G5 Qbar} (hg : isStab E g) :
    isStab E (g.1⁻¹, g.2⁻¹) := by
  refine ⟨d1_inv hg.1, ?_⟩
  have := congrArg (act (g.1⁻¹, g.2⁻¹)) hg.2.symm
  rw [← act_mul, inv_mul_cancel, inv_mul_cancel, act_one] at this
  exact this

private lemma isStab_mul (E : RatEllipticCurve) {g h : G5 Qbar}
    (hg : isStab E g) (hh : isStab E h) :
    isStab E (g.1 * h.1, g.2 * h.2) :=
  ⟨d1_mul hg.1 hh.1, by rw [act_mul, hh.2, hg.2]⟩

private lemma isStab_mapG5 (E : RatEllipticCurve) (σ : absoluteGaloisGroup ℚ)
    {g : G5 Qbar} (hg : isStab E g) :
    isStab E (mapG5 σ g) :=
  ⟨d1_mapG5 σ hg.1, act_mapG5_rat σ g _ _ hg.2⟩

private lemma Phi_mul (E : RatEllipticCurve) (h1 : StabActProp) (g h : G5 Qbar)
    (hg : isStab E g) (hh : isStab E h) :
    Phi E h1 (g.1 * h.1, g.2 * h.2) (isStab_mul E hg hh) = Phi E h1 g hg + Phi E h1 h hh := by
  refine Phi_unique E h1 (g.1 * h.1, g.2 * h.2) (isStab_mul E hg hh)
    (Phi E h1 g hg + Phi E h1 h hh) ?_
  obtain ⟨ch, hch, hche⟩ := Phi_spec E h1 h hh 0
  rw [zero_add] at hche
  obtain ⟨cg, hcg, hcge⟩ := Phi_spec E h1 g hg (Phi E h1 h hh)
  refine ⟨ch * cg, mul_ne_zero hch hcg, ?_⟩
  funext i
  have hcomp : ∑ k, embedE E 0 k * (g.1 * h.1)⁻¹.1 k i =
      ∑ m, (∑ k, embedE E 0 k * h.1⁻¹.1 k m) * g.1⁻¹.1 m i := by
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  rw [hcomp]
  calc ∑ m, (∑ k, embedE E 0 k * h.1⁻¹.1 k m) * g.1⁻¹.1 m i
      = ∑ m, (ch * embedE E (Phi E h1 h hh) m) * g.1⁻¹.1 m i := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hm := congrFun hche m
        simp only [Pi.smul_apply, smul_eq_mul] at hm
        rw [hm]
    _ = ch * ∑ m, embedE E (Phi E h1 h hh) m * g.1⁻¹.1 m i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
    _ = ch * (cg * embedE E (Phi E h1 h hh + Phi E h1 g hg) i) := by
        have hi := congrFun hcge i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        rw [hi]
    _ = (ch * cg) • embedE E (Phi E h1 g hg + Phi E h1 h hh) i := by
        rw [add_comm (Phi E h1 h hh) (Phi E h1 g hg)]
        simp [smul_eq_mul, mul_assoc]

private lemma Phi_congr (E : RatEllipticCurve) (h1 : StabActProp)
    {g h : G5 Qbar} (hg : isStab E g) (hh : isStab E h) (heq : g = h) :
    Phi E h1 g hg = Phi E h1 h hh := by
  subst h
  rfl

set_option maxHeartbeats 800000 in
private lemma Phi_inv (E : RatEllipticCurve) (h1 : StabActProp) (g : G5 Qbar) (hg : isStab E g) :
    Phi E h1 (g.1⁻¹, g.2⁻¹) (isStab_inv E hg) = -Phi E h1 g hg := by
  have hginv : isStab E g⁻¹ := isStab_inv E hg
  have hmul : isStab E (g * g⁻¹) := isStab_mul E (g := g) (h := g⁻¹) hg hginv
  have hm : Phi E h1 (g * g⁻¹) hmul = Phi E h1 g hg + Phi E h1 g⁻¹ hginv :=
    Phi_mul E h1 g g⁻¹ hg hginv
  have hpair : g * g⁻¹ = ((1, 1) : G5 Qbar) := mul_inv_cancel g
  have hz := (Phi_congr E h1 hmul ⟨d1_one, act_one _⟩ hpair).trans (Phi_one E h1)
  exact eq_neg_of_add_eq_zero_right (hm.symm.trans hz)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private lemma Phi_mapG5 (E : RatEllipticCurve) (h1 : StabActProp) (σ : absoluteGaloisGroup ℚ)
    (g : G5 Qbar) (hg : isStab E g) :
    Phi E h1 (mapG5 σ g) (isStab_mapG5 E σ hg) =
      pointAct E σ (Phi E h1 g hg) := by
  refine Phi_unique E h1 (mapG5 σ g) (isStab_mapG5 E σ hg)
    (pointAct E σ (Phi E h1 g hg)) ?_
  obtain ⟨c, hc, hce⟩ := Phi_spec E h1 g hg 0
  rw [zero_add] at hce
  refine ⟨σ.toAlgHom c, σ_ne_zero σ hc, ?_⟩
  funext i
  have hi := congrArg σ.toAlgHom (congrFun hce i)
  simp only [Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hi
  have hzero : ∀ k, σ.toAlgHom (embedE E 0 k) = embedE E 0 k := fun k => by
    have h := congrFun (embedE_map E σ 0) k
    change σ.toAlgHom (embedE E 0 k) =
      embedE E (WeierstrassCurve.Affine.Point.map σ.toAlgHom 0) k at h
    rwa [WeierstrassCurve.Affine.Point.map_zero] at h
  have hinv_entry : ∀ k, σ.toAlgHom (g.1⁻¹.1 k i) = (mapG5 σ g).1⁻¹.1 k i := fun k => by
    have hmi := congrArg Prod.fst (mapG5_inv σ g)
    exact congrArg (fun m : GL F5 Qbar => m.1 k i) hmi
  have hemb := congrFun (embedE_map E σ (Phi E h1 g hg)) i
  simp_rw [hzero, hinv_entry] at hi
  rw [hemb] at hi
  simpa [Pi.smul_apply, smul_eq_mul] using hi

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private noncomputable def cocPair (g : G5 Qbar) (σ : absoluteGaloisGroup ℚ) : G5 Qbar :=
  g⁻¹ * mapG5 σ g

set_option maxHeartbeats 1200000 in
private lemma isStab_coc (E : RatEllipticCurve) (v : F5 → M5 ℚ) (g : G5 Qbar)
    (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v) (σ : absoluteGaloisGroup ℚ) :
    isStab E (cocPair g σ) := by
  refine ⟨d1_mul (g := g⁻¹) (h := mapG5 σ g) (d1_inv hg1) (d1_mapG5 σ hg1), ?_⟩
  change act (g⁻¹ * mapG5 σ g) (mv Qbar (v0 E.A E.B)) = _
  rw [act_prod g⁻¹ (mapG5 σ g), act_mapG5_rat σ g _ _ hg2]
  have hv := congrArg (act g⁻¹) hg2
  rw [← act_prod g⁻¹ g] at hv
  have hone : g⁻¹ * g = 1 := inv_mul_cancel g
  change act (g⁻¹ * g) (mv Qbar (v0 E.A E.B)) = _ at hv
  rw [hone] at hv
  exact hv.symm.trans (act_one _)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private lemma Phi_coc_law (E : RatEllipticCurve) (h1 : StabActProp) (v : F5 → M5 ℚ) (g : G5 Qbar)
    (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v)
    (σ τ : absoluteGaloisGroup ℚ) :
    Phi E h1 (cocPair g (σ * τ))
        (isStab_coc E v g hg1 hg2 (σ * τ)) =
      Phi E h1 (cocPair g σ) (isStab_coc E v g hg1 hg2 σ) +
      pointAct E σ
        (Phi E h1 (cocPair g τ) (isStab_coc E v g hg1 hg2 τ)) := by
  let sσ : G5 Qbar := (cocPair g σ)
  let sτ : G5 Qbar := (cocPair g τ)
  have hsσ : isStab E sσ := isStab_coc E v g hg1 hg2 σ
  have hsτ : isStab E sτ := isStab_coc E v g hg1 hg2 τ
  have hmsτ : isStab E (mapG5 σ sτ) := isStab_mapG5 E σ hsτ
  have hprod_eq : (cocPair g (σ * τ)) =
      (sσ.1 * (mapG5 σ sτ).1, sσ.2 * (mapG5 σ sτ).2) := by
    change cocPair g (σ * τ) = sσ * mapG5 σ sτ
    dsimp only [sσ, sτ, cocPair]
    rw [mapG5_prod, mapG5_inverse, mapG5_comp]
    group
  have hstep := Phi_mul E h1 sσ (mapG5 σ sτ) hsσ hmsτ
  rw [Phi_mapG5 E h1 σ sτ hsτ] at hstep
  exact (Phi_congr E h1 (isStab_coc E v g hg1 hg2 (σ * τ))
    (isStab_mul E (g := sσ) (h := mapG5 σ sτ) hsσ hmsτ) hprod_eq).trans hstep

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private lemma rel_of_cohomologous (E : RatEllipticCurve) (h1 : StabActProp) (h2 : StabLiftProp)
    (v₁ v₂ : F5 → M5 ℚ) (g₁ g₂ : G5 Qbar)
    (hg11 : d1 g₁) (hg12 : act g₁ (mv Qbar (v0 E.A E.B)) = mv Qbar v₁)
    (hg21 : d1 g₂) (hg22 : act g₂ (mv Qbar (v0 E.A E.B)) = mv Qbar v₂)
    (t : (E.toWeierstrass.baseChange Qbar).Point) (ht5 : (5 : ℤ) • t = 0)
    (ht_eq : ∀ σ : absoluteGaloisGroup ℚ,
      Phi E h1 (cocPair g₂ σ) (isStab_coc E v₂ g₂ hg21 hg22 σ) -
      Phi E h1 (cocPair g₁ σ) (isStab_coc E v₁ g₁ hg11 hg12 σ) =
        pointAct E σ t - t) :
    rel v₁ v₂ := by
  obtain ⟨T, hT1, hT2, cT, hcT, hTe⟩ := h2 E t ht5
  have hTstab : isStab E T := ⟨hT1, hT2⟩
  have hPhiT : Phi E h1 T hTstab = t := Phi_unique E h1 T hTstab t ⟨cT, hcT, hTe⟩
  let g₁' : G5 Qbar := g₁ * T
  have hg1'1 : d1 g₁' := d1_mul (g := g₁) (h := T) hg11 hT1
  have hg1'2 : act g₁' (mv Qbar (v0 E.A E.B)) = mv Qbar v₁ := by
    change act (g₁ * T) _ = _
    rw [act_prod g₁ T, hT2, hg12]
  have hPhi_eq : ∀ σ : absoluteGaloisGroup ℚ,
      Phi E h1 (cocPair g₂ σ) (isStab_coc E v₂ g₂ hg21 hg22 σ) =
      Phi E h1 (cocPair g₁' σ) (isStab_coc E v₁ g₁' hg1'1 hg1'2 σ) := by
    intro σ
    let s₁ : G5 Qbar := (cocPair g₁ σ)
    have hs₁ : isStab E s₁ := isStab_coc E v₁ g₁ hg11 hg12 σ
    have hTinv : isStab E (T.1⁻¹, T.2⁻¹) := isStab_inv E hTstab
    have hσT : isStab E (mapG5 σ T) := isStab_mapG5 E σ hTstab
    have hdecomp : (cocPair g₁' σ) =
        ((T.1⁻¹ * s₁.1) * (mapG5 σ T).1, (T.2⁻¹ * s₁.2) * (mapG5 σ T).2) := by
      change cocPair (g₁ * T) σ = T⁻¹ * s₁ * mapG5 σ T
      dsimp only [s₁, cocPair]
      rw [mapG5_prod]
      group
    have hmid : isStab E (T⁻¹ * s₁) := isStab_mul E (g := T⁻¹) (h := s₁) hTinv hs₁
    have hval : Phi E h1 (cocPair g₁' σ)
          (isStab_coc E v₁ g₁' hg1'1 hg1'2 σ) =
        Phi E h1 (T.1⁻¹, T.2⁻¹) hTinv + Phi E h1 s₁ hs₁ + Phi E h1 (mapG5 σ T) hσT := by
      have hstep1 := Phi_mul E h1 (T.1⁻¹ * s₁.1, T.2⁻¹ * s₁.2) (mapG5 σ T) hmid hσT
      have hstep2 := Phi_mul E h1 (T.1⁻¹, T.2⁻¹) s₁ hTinv hs₁
      rw [← hstep2]
      exact (Phi_congr E h1 (isStab_coc E v₁ g₁' hg1'1 hg1'2 σ)
        (isStab_mul E (g := T⁻¹ * s₁) (h := mapG5 σ T) hmid hσT) hdecomp).trans hstep1
    rw [hval, Phi_inv E h1 T hTstab, Phi_mapG5 E h1 σ T hTstab, hPhiT]
    have hσ := ht_eq σ
    rw [sub_eq_iff_eq_add] at hσ
    rw [hσ]
    abel
  let h : G5 Qbar := g₂ * g₁'⁻¹
  have hh1 : d1 h := d1_mul (g := g₂) (h := g₁'⁻¹) hg21 (d1_inv hg1'1)
  have hσh : ∀ σ : absoluteGaloisGroup ℚ, ∃ μ : Qbarˣ,
      (mapG5 σ h).1.1 = (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) • h.1.1 ∧
      (mapG5 σ h).2.1 = (μ : Qbar) • h.2.1 := by
    intro σ
    let s₂ : G5 Qbar := (cocPair g₂ σ)
    let s₁' : G5 Qbar := (cocPair g₁' σ)
    have hs₂ : isStab E s₂ := isStab_coc E v₂ g₂ hg21 hg22 σ
    have hs₁' : isStab E s₁' := isStab_coc E v₁ g₁' hg1'1 hg1'2 σ
    have hs₁'inv : isStab E (s₁'.1⁻¹, s₁'.2⁻¹) := isStab_inv E hs₁'
    let k : G5 Qbar := s₂ * s₁'⁻¹
    have hk : isStab E k := isStab_mul E (g := s₂) (h := s₁'⁻¹) hs₂ hs₁'inv
    have hPhik : Phi E h1 k hk = 0 := by
      have hp : Phi E h1 k hk = Phi E h1 s₂ hs₂ + Phi E h1 s₁'⁻¹ hs₁'inv :=
        Phi_mul E h1 s₂ s₁'⁻¹ hs₂ hs₁'inv
      have hInv : Phi E h1 s₁'⁻¹ hs₁'inv = -Phi E h1 s₁' hs₁' :=
        Phi_inv E h1 s₁' hs₁'
      rw [hp, hInv, hPhi_eq σ, add_neg_cancel]
    obtain ⟨ck, hck, hcke⟩ := Phi_spec E h1 k hk 0
    rw [hPhik, zero_add] at hcke
    obtain ⟨μ, hk1, hk2⟩ := (h1 E k hk.1 hk.2).2 ⟨ck, hck, hcke⟩
    have hmap : mapG5 σ h = g₂ * k * g₁'⁻¹ := by
      dsimp only [h, k, s₂, s₁', cocPair]
      rw [mapG5_prod, mapG5_inverse]
      group
    refine ⟨μ, ?_, ?_⟩
    · have heq1 : (mapG5 σ h).1 = (g₂.1 * k.1) * g₁'.1⁻¹ := congrArg Prod.fst hmap
      rw [heq1, Units.val_mul, Units.val_mul, hk1, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]
      change (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) • (g₂.1.1 * (g₁'.1⁻¹).1) =
        (((μ⁻¹ : Qbarˣ) : Qbar) ^ 2) • (g₂.1 * g₁'.1⁻¹).1
      rw [Units.val_mul]
    · have heq2 : (mapG5 σ h).2 = (g₂.2 * k.2) * g₁'.2⁻¹ := congrArg Prod.snd hmap
      rw [heq2, Units.val_mul, Units.val_mul, hk2, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]
      change (μ : Qbar) • (g₂.2.1 * (g₁'.2⁻¹).1) =
        (μ : Qbar) • (g₂.2 * g₁'.2⁻¹).1
      rw [Units.val_mul]
  have h2_ne : h.2.1 ≠ 0 := by
    intro h0
    have hd : h.2.1.det = 0 := by rw [h0, Matrix.det_zero]
    exact (GeneralLinearGroup.det_ne_zero h.2) hd
  have hex_entry : ∃ i₀ j₀ : F5, h.2.1 i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h2_ne
    ext i j
    exact hall i j
  rcases hex_entry with ⟨i₀, j₀, ha_ne⟩
  let a : Qbarˣ := Units.mk0 (h.2.1 i₀ j₀) ha_ne
  let κinv1 : GL F5 Qbar := Units.mkOfMulEqOne ((a : Qbar) ^ 2 • (1 : M5 Qbar))
    ((((a⁻¹ : Qbarˣ) : Qbar) ^ 2) • (1 : M5 Qbar)) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      have : (a : Qbar) ^ 2 * ((a⁻¹ : Qbarˣ) : Qbar) ^ 2 = 1 := by
        rw [← mul_pow, Units.mul_inv, one_pow]
      rw [this, one_smul])
  let κinv2 : GL F5 Qbar := Units.mkOfMulEqOne (((a⁻¹ : Qbarˣ) : Qbar) • (1 : M5 Qbar))
    ((a : Qbar) • (1 : M5 Qbar)) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Units.inv_mul, one_smul])
  have hκ1 : κinv1.1 = ((a : Qbar) ^ 2) • (1 : M5 Qbar) := rfl
  have hκ2 : κinv2.1 = ((a⁻¹ : Qbarˣ) : Qbar) • (1 : M5 Qbar) := rfl
  let h' : G5 Qbar := (κinv1 * h.1, κinv2 * h.2)
  have hκinv_d1 : d1 (κinv1, κinv2) := by
    change κinv1.det * κinv2.det ^ 2 = 1
    apply Units.ext
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one,
      GeneralLinearGroup.val_det_apply, hκ1, hκ2]
    simp only [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
    have ha1 : (a : Qbar) * ((a⁻¹ : Qbarˣ) : Qbar) = 1 := Units.mul_inv a
    calc ((a : Qbar) ^ 2) ^ 5 * (((a⁻¹ : Qbarˣ) : Qbar) ^ 5) ^ 2
        = ((a : Qbar) * ((a⁻¹ : Qbarˣ) : Qbar)) ^ 10 := by ring
      _ = 1 := by rw [ha1, one_pow]
  have hh'1 : d1 h' := d1_mul (g := (κinv1, κinv2)) (h := h) hκinv_d1 hh1
  have hσ_fix : ∀ σ : absoluteGaloisGroup ℚ,
      (∀ p q : F5, σ.toAlgHom (h'.1.1 p q) = h'.1.1 p q) ∧
      (∀ p q : F5, σ.toAlgHom (h'.2.1 p q) = h'.2.1 p q) := by
    intro σ
    obtain ⟨μ, hμ1, hμ2⟩ := hσh σ
    have hσa : σ.toAlgHom (a : Qbar) = (μ : Qbar) * (a : Qbar) := by
      have := congrFun (congrFun hμ2 i₀) j₀
      simpa [mapG5, GeneralLinearGroup.map_apply, a, smul_eq_mul] using this
    have hσa_ne : σ.toAlgHom (a : Qbar) ≠ 0 := σ_ne_zero σ a.ne_zero
    have hμ_val : (μ : Qbar) = σ.toAlgHom (a : Qbar) * ((a⁻¹ : Qbarˣ) : Qbar) := by
      rw [hσa, mul_assoc, Units.mul_inv, mul_one]
    have hμinv_val : ((μ⁻¹ : Qbarˣ) : Qbar) = (σ.toAlgHom (a : Qbar))⁻¹ * (a : Qbar) := by
      have h1' : (μ : Qbar) * ((σ.toAlgHom (a : Qbar))⁻¹ * (a : Qbar)) = 1 := by
        rw [hμ_val]
        have : ((a⁻¹ : Qbarˣ) : Qbar) * (a : Qbar) = 1 := Units.inv_mul a
        calc σ.toAlgHom (a : Qbar) * ((a⁻¹ : Qbarˣ) : Qbar) * ((σ.toAlgHom (a : Qbar))⁻¹ * (a : Qbar))
            = (σ.toAlgHom (a : Qbar) * (σ.toAlgHom (a : Qbar))⁻¹) * (((a⁻¹ : Qbarˣ) : Qbar) * (a : Qbar)) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hσa_ne, this, mul_one]
      exact mul_left_cancel₀ μ.ne_zero (by rw [Units.mul_inv, h1'])
    constructor
    · intro p q
      have hpq := congrFun (congrFun hμ1 p) q
      simp only [mapG5, GeneralLinearGroup.map_apply, Matrix.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hpq
      change σ.toAlgHom ((κinv1 * h.1).1 p q) = (κinv1 * h.1).1 p q
      simp only [Units.val_mul, hκ1, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [map_mul, map_pow, hpq, hμinv_val]
      calc σ.toAlgHom (a : Qbar) ^ 2 * (((σ.toAlgHom (a : Qbar))⁻¹ * (a : Qbar)) ^ 2 * h.1.1 p q)
          = (σ.toAlgHom (a : Qbar) * (σ.toAlgHom (a : Qbar))⁻¹) ^ 2 * ((a : Qbar) ^ 2 * h.1.1 p q) := by ring
        _ = (a : Qbar) ^ 2 * h.1.1 p q := by rw [mul_inv_cancel₀ hσa_ne, one_pow, one_mul]
    · intro p q
      have hpq := congrFun (congrFun hμ2 p) q
      simp only [mapG5, GeneralLinearGroup.map_apply, Matrix.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hpq
      change σ.toAlgHom ((κinv2 * h.2).1 p q) = (κinv2 * h.2).1 p q
      simp only [Units.val_mul, hκ2, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [map_mul, hpq, hμ_val]
      have hσainv : σ.toAlgHom ((a⁻¹ : Qbarˣ) : Qbar) = (σ.toAlgHom (a : Qbar))⁻¹ := by
        have : σ.toAlgHom (a : Qbar) * σ.toAlgHom ((a⁻¹ : Qbarˣ) : Qbar) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        exact mul_left_cancel₀ hσa_ne (by rw [this, mul_inv_cancel₀ hσa_ne])
      rw [hσainv]
      calc (σ.toAlgHom (a : Qbar))⁻¹ * (σ.toAlgHom (a : Qbar) * ((a⁻¹ : Qbarˣ) : Qbar) * h.2.1 p q)
          = ((σ.toAlgHom (a : Qbar))⁻¹ * σ.toAlgHom (a : Qbar)) * (((a⁻¹ : Qbarˣ) : Qbar) * h.2.1 p q) := by ring
        _ = ((a⁻¹ : Qbarˣ) : Qbar) * h.2.1 p q := by rw [inv_mul_cancel₀ hσa_ne, one_mul]
  obtain ⟨hq1, hhq1⟩ := rat_gl_of_fixed h'.1 (fun σ => (hσ_fix σ).1)
  obtain ⟨hq2, hhq2⟩ := rat_gl_of_fixed h'.2 (fun σ => (hσ_fix σ).2)
  refine ⟨(hq1, hq2), ?_, ?_⟩
  · dsimp only [d1]
    apply Units.ext
    apply (castHom Qbar).injective
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, map_mul, map_pow, map_one]
    have hdet1 : castHom Qbar (hq1.det : ℚ) = (h'.1.det : Qbar) := by
      rw [← hhq1, GeneralLinearGroup.map_det]
      rfl
    have hdet2 : castHom Qbar (hq2.det : ℚ) = (h'.2.det : Qbar) := by
      rw [← hhq2, GeneralLinearGroup.map_det]
      rfl
    rw [hdet1, hdet2]
    exact congrArg Units.val hh'1
  · funext i
    ext p q
    apply (castHom Qbar).injective
    have hact_map : mv Qbar (act (hq1, hq2) v₁) = act h' (mv Qbar v₁) := by
      funext k
      ext r' s'
      simp only [mv, act, ← hhq1, ← hhq2, GeneralLinearGroup.map_apply, Matrix.map_apply,
        Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        smul_eq_mul, map_sum, map_mul]
    have hact_h' : act h' (mv Qbar v₁) = mv Qbar v₂ := by
      rw [← hg1'2]
      have hcancel : h' * g₁' = (κinv1, κinv2) * g₂ := by
        change ((κinv1, κinv2) * (g₂ * g₁'⁻¹)) * g₁' = _
        group
      calc act h' (act g₁' (mv Qbar (v0 E.A E.B))) =
          act (h' * g₁') (mv Qbar (v0 E.A E.B)) := (act_mul h' g₁' _).symm
        _ = act (κinv1, κinv2) (act g₂ (mv Qbar (v0 E.A E.B))) := by
          rw [hcancel]
          exact act_mul (κinv1, κinv2) g₂ _
        _ = mv Qbar v₂ := by
          rw [hg22]
          exact act_central (μ := a⁻¹) (g := (κinv1, κinv2)) rfl rfl _
    have hfinal := congrFun (congrFun (congrFun (hact_map.trans hact_h') i) p) q
    simpa [mv, Matrix.map_apply] using hfinal

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1200000 in
private lemma local_coboundary_of_fixed_pt (E : RatEllipticCurve) (h1 : StabActProp)
    (K : Type) [Field K] [Algebra ℚ K]
    (v : F5 → M5 ℚ) (g : G5 Qbar) (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v)
    (x : F5 → Qbar) (hxne : x ≠ 0) (hxrank : (∑ i : F5, x i • mv Qbar v i).rank ≤ 2)
    (hxfixed : ∀ τ : absoluteGaloisGroup K, ∃ c : Qbar, c ≠ 0 ∧
      (fun i => (absoluteGaloisGroup.map (algebraMap ℚ K) τ).toAlgHom (x i)) = c • x) :
    ∃ P : (E.toWeierstrass.baseChange Qbar).Point, ∀ τ : absoluteGaloisGroup K,
      let φ := absoluteGaloisGroup.map (algebraMap ℚ K)
      Phi E h1 (cocPair g (φ τ))
        (isStab_coc E v g hg1 hg2 (φ τ)) =
        pointAct E (φ τ) P - P := by
  let φ := absoluteGaloisGroup.map (algebraMap ℚ K)
  let y : F5 → Qbar := fun j => ∑ i : F5, x i * g.1.1 i j
  have hyne : y ≠ 0 := by
    intro hy0
    apply hxne
    funext k
    have : x k = ∑ j : F5, y j * g.1⁻¹.1 j k := by
      dsimp only [y]
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have hmul : ∀ i, ∑ j : F5, x i * (g.1.1 i j * g.1⁻¹.1 j k) =
          x i * (g.1.1 * g.1⁻¹.1) i k := fun i => by
        rw [← Finset.mul_sum, Matrix.mul_apply]
      simp_rw [hmul]
      have hid : g.1.1 * g.1⁻¹.1 = 1 := by simp
      rw [hid]
      simp [Matrix.one_apply]
    rw [this, hy0]
    simp
  have hyrank : (∑ j : F5, y j • mv Qbar (v0 E.A E.B) j).rank ≤ 2 := by
    have hle := rank_pullback_le g (mv Qbar (v0 E.A E.B)) x
    rw [hg2] at hle
    exact hle.trans hxrank
  obtain ⟨P, lam, hlam_ne, hy_eq⟩ := v0_rank_le_two_imp_embedE E y hyne hyrank
  refine ⟨-P, fun τ => ?_⟩
  let σ : absoluteGaloisGroup ℚ := φ τ
  obtain ⟨c, hcne, hcx⟩ := hxfixed τ
  let sσ : G5 Qbar := (cocPair g σ)
  have hsσ : isStab E sσ := isStab_coc E v g hg1 hg2 σ
  have hsσinv : isStab E (sσ.1⁻¹, sσ.2⁻¹) := isStab_inv E hsσ
  obtain ⟨c', hc'ne, hc'e⟩ := Phi_spec E h1 (sσ.1⁻¹, sσ.2⁻¹) hsσinv P
  have hσy1 : (fun j => σ.toAlgHom (y j)) =
      σ.toAlgHom lam • embedE E (pointAct E σ P) := by
    funext j
    have hj := congrArg σ.toAlgHom (congrFun hy_eq j)
    have hemb := congrFun (embedE_map E σ P) j
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at hj ⊢
    rw [hj, hemb]
  have hσy2 : (fun j => σ.toAlgHom (y j)) =
      (c * lam * c') • embedE E (P + Phi E h1 (sσ.1⁻¹, sσ.2⁻¹) hsσinv) := by
    funext j
    have hstep1 : σ.toAlgHom (y j) = c * ∑ k : F5, y k * sσ.1.1 k j := by
      dsimp only [y]
      rw [map_sum]
      have hterm : ∀ i : F5, σ.toAlgHom (x i * g.1.1 i j) =
          c * (x i * (mapG5 σ g).1.1 i j) := fun i => by
        rw [map_mul]
        have hxi := congrFun hcx i
        simp only [Pi.smul_apply, smul_eq_mul] at hxi
        rw [hxi]
        change c * x i * (mapG5 σ g).1.1 i j = c * (x i * (mapG5 σ g).1.1 i j)
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      have hfactor : ∀ i : F5, x i * (mapG5 σ g).1.1 i j =
          ∑ k : F5, (x i * g.1.1 i k) * sσ.1.1 k j := fun i => by
        have hmul : (g.1.1 * sσ.1.1) i j = (mapG5 σ g).1.1 i j := by
          have hprod : g * sσ = mapG5 σ g := by
            simp [sσ, cocPair]
          have heq : g.1 * sσ.1 = (mapG5 σ g).1 := congrArg Prod.fst hprod
          exact congrArg (fun k : GL F5 Qbar => k.1 i j) heq
        rw [← hmul, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hfactor]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    rw [hstep1]
    have hstep2 : ∑ k : F5, y k * sσ.1.1 k j =
        lam * ∑ k : F5, embedE E P k * (sσ.1⁻¹)⁻¹.1 k j := by
      rw [inv_inv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun hy_eq k
      simp only [Pi.smul_apply, smul_eq_mul] at hk
      rw [hk, mul_assoc]
    rw [hstep2]
    have hj' := congrFun hc'e j
    simp only [Pi.smul_apply, smul_eq_mul] at hj' ⊢
    rw [hj']
    ring
  have hσlam_ne : σ.toAlgHom lam ≠ 0 := σ_ne_zero σ hlam_ne
  have hprod_ne : c * lam * c' ≠ 0 := mul_ne_zero (mul_ne_zero hcne hlam_ne) hc'ne
  have hPeq := embedE_proj_inj E hσlam_ne hprod_ne (hσy1.symm.trans hσy2)
  rw [Phi_inv E h1 sσ hsσ] at hPeq
  change Phi E h1 sσ hsσ = pointAct E σ (-P) - (-P)
  rw [pointAct_neg, hPeq]
  abel

/- Section 5: The three sub-reduction hypotheses H1, H2, H3 and assembly theorem main -/

/-- **Stabilizer action and kernel on the Kostant 5-covering `v0(E.A, E.B)`**:
every `g` in `Stab_{G5Tilde(Qbar)}(v0(E.A, E.B))` acts on `E(Qbar)` embedded by `|5 O_E|` as
translation by a 5-torsion point `T in E(Qbar)[5]`, and fixing `O_E` forces `g` into the central
torus `K(Qbar) = {(mu^(-2) I_5, mu I_5) : mu in Qbar^x}`. -/
def H1 : Prop :=
  let F := Fin 5; let M := Matrix F F; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act {R} [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) :=
    ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1),
      e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let Q := AlgebraicClosure ℚ
  let mv (v : F → M ℚ) i := (v i).map (castHom Q)
  let emb (E : RatEllipticCurve) : (E.toWeierstrass.baseChange Q).Point → (F → Q)
    | .zero => ![0, 0, 0, 0, 1]
    | .some x y _ => ![1, x, y, x ^ 2, x * y]
  ∀ E : RatEllipticCurve, ∀ g : G5 Q, d1 g → act g (mv (v0 E.A E.B)) = mv (v0 E.A E.B) →
    (∃ T : (E.toWeierstrass.baseChange Q).Point, (5 : ℤ) • T = 0 ∧
      ∀ P : (E.toWeierstrass.baseChange Q).Point,
        ∃ c : Q, c ≠ 0 ∧ (fun i => ∑ k, emb E P k * g.1⁻¹.1 k i) = c • emb E (P + T)) ∧
    ((∃ c : Q, c ≠ 0 ∧ (fun i => ∑ k, emb E 0 k * g.1⁻¹.1 k i) = c • emb E 0) →
      ∃ μ : Qˣ, g.1.1 = (((μ⁻¹ : Qˣ) : Q) ^ 2) • (1 : M Q) ∧ g.2.1 = (μ : Q) • (1 : M Q))

/-- **Heisenberg 5-torsion lifting into `Stab_{G5Tilde(Qbar)}(v0(E.A, E.B))`**:
every 5-torsion point `T in E(Qbar)[5]` lifts to a stabilizer element `g in G5Tilde(Qbar)`
translating `O_E` to `T` on `P^4(Qbar)`. -/
def H2 : Prop :=
  let F := Fin 5; let M := Matrix F F; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act {R} [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) :=
    ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1),
      e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let Q := AlgebraicClosure ℚ
  let mv (v : F → M ℚ) i := (v i).map (castHom Q)
  let emb (E : RatEllipticCurve) : (E.toWeierstrass.baseChange Q).Point → (F → Q)
    | .zero => ![0, 0, 0, 0, 1]
    | .some x y _ => ![1, x, y, x ^ 2, x * y]
  ∀ E : RatEllipticCurve, ∀ T : (E.toWeierstrass.baseChange Q).Point, (5 : ℤ) • T = 0 →
    ∃ g : G5 Q, d1 g ∧ act g (mv (v0 E.A E.B)) = mv (v0 E.A E.B) ∧
      ∃ c : Q, c ≠ 0 ∧ (fun i => ∑ k, emb E 0 k * g.1⁻¹.1 k i) = c • emb E T

/-- **Local algebraic solubility (Hensel-Tarski density)**:
if `v in V_5(Q)` is in the `G5Tilde(Qbar)`-orbit of `v0(E.A, E.B)` and soluble over `R` and all
`Q_p`, then at every infinite and finite place `w` of `Q` there exists a nonzero vector in `Qbar^5`
on the rank `<= 2` Pfaffian curve of `v` whose projective class is fixed by the local Galois group
`G_{K_w}` via `Field.absoluteGaloisGroup.map`. -/
def H3 : Prop :=
  let F := Fin 5; let M := Matrix F F; let G5 R [CommRing R] := GL F R × GL F R
  let d1 {R} [CommRing R] (g : G5 R) := g.1.det * g.2.det ^ 2 = 1
  let act {R} [CommRing R] (g : G5 R) (v : F → M R) i := ∑ j, g.1.1 i j • (g.2.1 * v j * g.2.1ᵀ)
  let e p q (c : ℚ) : M ℚ := single p q c - single q p c
  let v0 (a b : ℤ) :=
    ![e 0 2 1 + e 2 4 (-a) + e 3 4 b, e 0 3 1 + e 1 2 1, e 0 4 1 + e 2 3 (-1),
      e 1 3 1 + e 2 4 (-1), e 1 4 1]
  let mv K [Field K] [CharZero K] (v : F → M ℚ) i := (v i).map (castHom K)
  let sol K [Field K] [CharZero K] v := ∃ x : F → K, x ≠ 0 ∧ (∑ i, x i • mv K v i).rank ≤ 2
  let Q := AlgebraicClosure ℚ
  ∀ E : RatEllipticCurve, ∀ v : F → M ℚ,
    (∀ i, (v i)ᵀ = -v i) →
    (∃ g : G5 Q, d1 g ∧ act g (mv Q (v0 E.A E.B)) = mv Q v) →
    sol ℝ v → (∀ p [Fact p.Prime], sol (Padic p) v) →
    (∀ w : NumberField.InfinitePlace ℚ,
      ∃ x : F → Q, x ≠ 0 ∧ (∑ i, x i • mv Q v i).rank ≤ 2 ∧
        ∀ τ : absoluteGaloisGroup w.Completion,
          ∃ c : Q, c ≠ 0 ∧
            (fun i => (absoluteGaloisGroup.map (algebraMap ℚ w.Completion) τ).toAlgHom (x i)) = c • x) ∧
    (∀ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
      ∃ x : F → Q, x ≠ 0 ∧ (∑ i, x i • mv Q v i).rank ≤ 2 ∧
        ∀ τ : absoluteGaloisGroup (w.adicCompletion ℚ),
          ∃ c : Q, c ≠ 0 ∧
            (fun i => (absoluteGaloisGroup.map (algebraMap ℚ (w.adicCompletion ℚ)) τ).toAlgHom (x i)) = c • x)

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 →
    OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 E _hdisc
  change StabActProp at h1
  change StabLiftProp at h2
  let G := E.toWeierstrass.galoisRepresentation
  let E5 := ker ((5 : ℤ) • .id : G →ₗ[ℤ] G)
  let r : TopRep ℤ (absoluteGaloisGroup ℚ) := .of (X := E5) (.ofMonoidHom {
    toFun σ := {
      toFun P := ⟨G.ρ σ P.1, by
        show (5 : ℤ) • G.ρ σ P.1 = 0
        rw [← map_smul, show (5 : ℤ) • P.1 = 0 from P.2, map_zero]⟩
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      cont := by fun_prop }
    map_one' := by ext; simp [mk_apply]
    map_mul' _ _ := by ext; simp [mk_apply] })
  let ι : res (ContinuousMonoidHom.id (absoluteGaloisGroup ℚ) : _ →* _) r ⟶ G :=
    ofHom (C := TopRep ℤ (absoluteGaloisGroup ℚ)) {
      toFun P := P.1, map_add' _ _ := rfl, map_smul' _ _ := rfl,
      cont := continuous_subtype_val, isIntertwining' _ := by ext; rfl }
  let S5 := E.toWeierstrass.tateShafarevich.comap (map (X := r) (.id _) ι 1).hom.toAddMonoidHom
  let mkHomCoc (v : F5 → M5 ℚ) (g : G5 Qbar)
      (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v) :
      (TopRep.homogeneousCochains r).X 1 :=
    let U := Classical.choose (exists_open_fixing_g g)
    let hU := (Classical.choose_spec (exists_open_fixing_g g)).1
    let hUg := (Classical.choose_spec (exists_open_fixing_g g)).2
    homogeneousOfCocycle r
      (fun σ => ⟨Phi E h1 (cocPair g σ)
        (isStab_coc E v g hg1 hg2 σ), Phi_five E h1 (cocPair g σ) (isStab_coc E v g hg1 hg2 σ)⟩)
      (fun σ τ => by
        apply Subtype.ext
        exact Phi_coc_law E h1 v g hg1 hg2 σ τ)
      U hU fun u hu => by
        apply Subtype.ext
        have hgu : mapG5 u g = g := hUg u hu
        have hpair : (cocPair g u) = ((1, 1) : G5 Qbar) := by
          change g⁻¹ * mapG5 u g = (1 : G5 Qbar)
          rw [hgu, inv_mul_cancel]
        exact (Phi_congr E h1 (isStab_coc E v g hg1 hg2 u)
          ⟨d1_one, act_one _⟩ hpair).trans (Phi_one E h1)
  have hmkHomCoc_d12 : ∀ (v : F5 → M5 ℚ) (g : G5 Qbar)
      (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v),
      (TopRep.homogeneousCochains r).d 1 2 (mkHomCoc v g hg1 hg2) = 0 :=
    fun v g hg1 hg2 => d12_homogeneousOfCocycle r _ _ _ _ _
  let mkClass (v : F5 → M5 ℚ) (g : G5 Qbar)
      (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v) :
      continuousCohomology 1 r :=
    classOfCycle r (mkHomCoc v g hg1 hg2) (hmkHomCoc_d12 v g hg1 hg2)
  have hinj_rel : ∀ (v₁ v₂ : F5 → M5 ℚ) (g₁ g₂ : G5 Qbar)
      (hg11 : d1 g₁) (hg12 : act g₁ (mv Qbar (v0 E.A E.B)) = mv Qbar v₁)
      (hg21 : d1 g₂) (hg22 : act g₂ (mv Qbar (v0 E.A E.B)) = mv Qbar v₂),
      mkClass v₁ g₁ hg11 hg12 = mkClass v₂ g₂ hg21 hg22 → rel v₁ v₂ := by
    intro v₁ v₂ g₁ g₂ hg11 hg12 hg21 hg22 hceq
    have hdiff0 : classOfCycle r (mkHomCoc v₂ g₂ hg21 hg22 - mkHomCoc v₁ g₁ hg11 hg12)
        (by rw [map_sub, hmkHomCoc_d12 v₂ g₂ hg21 hg22, hmkHomCoc_d12 v₁ g₁ hg11 hg12, sub_self]) = 0 := by
      rw [← classOfCycle_sub r (mkHomCoc v₁ g₁ hg11 hg12) (mkHomCoc v₂ g₂ hg21 hg22)
        (hmkHomCoc_d12 v₁ g₁ hg11 hg12) (hmkHomCoc_d12 v₂ g₂ hg21 hg22)]
      exact sub_eq_zero.mpr hceq.symm
    obtain ⟨t, ht⟩ := coboundary_of_classOfCocycle_eq_zero r _ _ hdiff0
    refine rel_of_cohomologous E h1 h2 v₁ v₂ g₁ g₂ hg11 hg12 hg21 hg22 t.1 t.2 fun σ => ?_
    have hσ := congrArg (fun z : E5 => z.1) (ht σ)
    change G.ρ 1 (Phi E h1 (cocPair g₂ (1⁻¹ * σ))
        (isStab_coc E v₂ g₂ hg21 hg22 (1⁻¹ * σ))) -
      G.ρ 1 (Phi E h1 (cocPair g₁ (1⁻¹ * σ))
        (isStab_coc E v₁ g₁ hg11 hg12 (1⁻¹ * σ))) = G.ρ σ t.1 - t.1 at hσ
    have hone : G.ρ 1 = ContinuousLinearMap.id ℤ G := map_one G.ρ
    rw [inv_one, one_mul, hone] at hσ
    exact hσ
  have hloc_triv : ∀ (K : Type) [Field K] [Algebra ℚ K]
      (v : F5 → M5 ℚ) (g : G5 Qbar) (hg1 : d1 g) (hg2 : act g (mv Qbar (v0 E.A E.B)) = mv Qbar v)
      (x : F5 → Qbar) (hxne : x ≠ 0) (hxrank : (∑ i : F5, x i • mv Qbar v i).rank ≤ 2)
      (hxfixed : ∀ τ : absoluteGaloisGroup K, ∃ c : Qbar, c ≠ 0 ∧
        (fun i => (absoluteGaloisGroup.map (algebraMap ℚ K) τ).toAlgHom (x i)) = c • x),
      (map (X := G) (absoluteGaloisGroup.map (algebraMap ℚ K)) (𝟙 _) 1).hom
        ((map (X := r) (.id _) ι 1).hom (mkClass v g hg1 hg2)) = 0 := by
    intro K _ _ v g hg1 hg2 x hxne hxrank hxfixed
    let φ := absoluteGaloisGroup.map (algebraMap ℚ K)
    obtain ⟨P, hP⟩ := local_coboundary_of_fixed_pt E h1 K v g hg1 hg2 x hxne hxrank hxfixed
    change (map (X := G) φ (𝟙 _) 1) ((map (X := r) (.id _) ι 1) (mkClass v g hg1 hg2)) = 0
    rw [map_classOfCycle (X := r) (.id _) ι, map_classOfCycle (X := G) φ (𝟙 _)]
    obtain ⟨U₀, hU₀_open, hU₀_fix⟩ := exists_open_fixing_point E P
    let U_K : Subgroup (absoluteGaloisGroup K) := U₀.comap φ.toMonoidHom
    have hUK_open : IsOpen (U_K : Set (absoluteGaloisGroup K)) := hU₀_open.preimage φ.continuous
    let P' : TopRep.res φ.toMonoidHom G := P
    refine classOfCocycle_eq_zero_of_coboundary (TopRep.res φ.toMonoidHom G) _ _ P'
      U_K hUK_open (fun u hu => hU₀_fix (φ u) hu) ?_
    intro a b
    rw [cochainsMap_f1_apply, cochainsMap_f1_apply]
    change G.ρ (φ a) (Phi E h1 (g.1⁻¹ * (mapG5 ((φ a)⁻¹ * φ b) g).1,
        g.2⁻¹ * (mapG5 ((φ a)⁻¹ * φ b) g).2)
      (isStab_coc E v g hg1 hg2 ((φ a)⁻¹ * φ b))) = pointAct E (φ b) P - pointAct E (φ a) P
    have hab : (φ a)⁻¹ * φ b = φ (a⁻¹ * b) := by rw [map_mul, map_inv]
    have hstep : Phi E h1 (g.1⁻¹ * (mapG5 ((φ a)⁻¹ * φ b) g).1,
          g.2⁻¹ * (mapG5 ((φ a)⁻¹ * φ b) g).2)
        (isStab_coc E v g hg1 hg2 ((φ a)⁻¹ * φ b)) = pointAct E ((φ a)⁻¹ * φ b) P - P := by
      have hPa := hP (a⁻¹ * b)
      dsimp only at hPa
      rw [← hab] at hPa
      exact hPa
    rw [hstep]
    simp only [pointAct_eq]
    let P₀ : G := P
    change G.ρ (φ a) (G.ρ ((φ a)⁻¹ * φ b) P₀ - P₀) =
      G.ρ (φ b) P₀ - G.ρ (φ a) P₀
    rw [map_sub, ← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel_left]
  have h0eq : mkClass (v0 E.A E.B) (1, 1) d1_one (act_one _) = 0 := by
    apply classOfCocycle_eq_zero_of_coboundary r _ _ 0 ⊤ isOpen_univ (fun _ _ => map_zero _)
    intro a b
    simp only [map_zero, sub_self]
    apply Subtype.ext
    change G.ρ a (Phi E h1 ((1 : GL F5 Qbar)⁻¹ * (mapG5 (a⁻¹ * b) (1, 1)).1,
      (1 : GL F5 Qbar)⁻¹ * (mapG5 (a⁻¹ * b) (1, 1)).2)
      (isStab_coc E (v0 E.A E.B) (1, 1) d1_one (act_one _) (a⁻¹ * b))) = 0
    have hphi0 : Phi E h1 ((1 : GL F5 Qbar)⁻¹ * (mapG5 (a⁻¹ * b) (1, 1)).1,
        (1 : GL F5 Qbar)⁻¹ * (mapG5 (a⁻¹ * b) (1, 1)).2)
        (isStab_coc E (v0 E.A E.B) (1, 1) d1_one (act_one _) (a⁻¹ * b)) = 0 := by
      refine Phi_unique E h1 _ _ 0 ⟨1, one_ne_zero, ?_⟩
      funext i
      simp [mapG5_one, Matrix.one_apply]
    rw [hphi0]
    exact map_zero (G.ρ a)
  let orbsSet : Set (Quot rel) :=
    {O | ∃ v, Quot.mk rel v = O ∧ (∀ i, (v i)ᵀ = -v i) ∧
      (∃ g : G5 Qbar, d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar v) ∧
      ¬ rel (v0 E.A E.B) v ∧
      (∃ x : F5 → ℝ, x ≠ 0 ∧ (∑ i, x i • mv ℝ v i).rank ≤ 2) ∧
      ∀ p [Fact p.Prime], ∃ x : F5 → Padic p, x ≠ 0 ∧ (∑ i, x i • mv (Padic p) v i).rank ≤ 2}
  have hrep : ∀ O : orbsSet,
      ∃ (v : F5 → M5 ℚ) (g : G5 Qbar),
        Quot.mk rel v = O.1 ∧
        d1 g ∧ act g (mv Qbar (v0 E.A E.B)) = mv Qbar v ∧
        ¬ rel (v0 E.A E.B) v ∧
        (∀ i, (v i)ᵀ = -v i) ∧
        (∃ x : F5 → ℝ, x ≠ 0 ∧ (∑ i, x i • mv ℝ v i).rank ≤ 2) ∧
        (∀ p [Fact p.Prime], ∃ x : F5 → Padic p, x ≠ 0 ∧ (∑ i, x i • mv (Padic p) v i).rank ≤ 2) := by
    rintro ⟨O, v, hq, hskew, ⟨g, hg1, hg2⟩, hnt, hR, hP⟩
    exact ⟨v, g, hq, hg1, hg2, hnt, hskew, hR, hP⟩
  let f : orbsSet → {ξ : S5 // ξ ≠ 0} := fun O =>
    let v := Classical.choose (hrep O)
    let hv := Classical.choose_spec (hrep O)
    let g := Classical.choose hv
    let hg := Classical.choose_spec hv
    let ξ : continuousCohomology 1 r := mkClass v g hg.2.1 hg.2.2.1
    have hξS5 : ξ ∈ S5 := by
      change (map (X := r) (.id _) ι 1).hom ξ ∈ E.toWeierstrass.tateShafarevich
      obtain ⟨hinf, hfin⟩ := h3 E v hg.2.2.2.2.1 ⟨g, hg.2.1, hg.2.2.1⟩
        hg.2.2.2.2.2.1 hg.2.2.2.2.2.2
      rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf,
        ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich]
      refine ⟨fun w => ?_, fun w => ?_⟩
      · obtain ⟨x, hxne, hxrank, hxfixed⟩ := hinf w
        exact hloc_triv w.Completion v g hg.2.1 hg.2.2.1 x hxne hxrank hxfixed
      · obtain ⟨x, hxne, hxrank, hxfixed⟩ := hfin w
        exact hloc_triv (w.adicCompletion ℚ) v g hg.2.1 hg.2.2.1 x hxne hxrank hxfixed
    have hξne : (⟨ξ, hξS5⟩ : S5) ≠ 0 := by
      intro h0
      have hξ0 : ξ = 0 := congrArg Subtype.val h0
      exact hg.2.2.2.1 (hinj_rel (v0 E.A E.B) v (1, 1) g d1_one (act_one _) hg.2.1 hg.2.2.1
        (h0eq.trans hξ0.symm))
    ⟨⟨ξ, hξS5⟩, hξne⟩
  refine ⟨f, ?_⟩
  intro O₁ O₂ hfeq
  have hceq : (f O₁).1.1 = (f O₂).1.1 := congrArg (fun z => z.1.1) hfeq
  let v₁ := Classical.choose (hrep O₁)
  let hv₁ := Classical.choose_spec (hrep O₁)
  let g₁ := Classical.choose hv₁
  let hg₁ := Classical.choose_spec hv₁
  let v₂ := Classical.choose (hrep O₂)
  let hv₂ := Classical.choose_spec (hrep O₂)
  let g₂ := Classical.choose hv₂
  let hg₂ := Classical.choose_spec hv₂
  have hrel : rel v₁ v₂ :=
    hinj_rel v₁ v₂ g₁ g₂ hg₁.2.1 hg₁.2.2.1 hg₂.2.1 hg₂.2.2.1 hceq
  apply Subtype.ext
  rw [← hg₁.1, ← hg₂.1]
  exact Quot.sound hrel

end OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H3_R1_H3_R2
