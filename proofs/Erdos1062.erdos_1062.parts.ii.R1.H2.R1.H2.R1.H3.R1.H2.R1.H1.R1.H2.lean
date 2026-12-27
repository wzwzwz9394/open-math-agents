import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Proof of OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 (Erdős Problem 1062, Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

/-
# Hyperplane Finiteness from Product-of-Hyperplanes Roth's Lemma (Steps 5, 7-8)

Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Adapted from `Erdos1062/Ws43/Erdos1062Dichotomy.lean`, `Erdos1062/Ws43/Erdos1062AuxPoly.lean`,
and `Erdos1062/Ws43/Erdos1062HyperplaneFiniteness.lean` (plus minimal helpers from
`Erdos1062Subspace.lean`, `Erdos1062Roth.lean`, `Erdos1062Hyperplane.lean`) in
`miraleung/formal-conjectures-proofs/erdos-1062` (ported from Lean v4.35.0-rc2 to v4.33.1).

Combines the height dichotomy (`Erdos1062Dichotomy`, without the unused `GridNonvanishing`
section), `Erdos1062AuxPoly`, and `Erdos1062HyperplaneFiniteness`. The dichotomy call site in
`hyperplane_finiteness_of_H1` uses `Erdos1062.three_place_height_dichotomy_exists_normal` and
`Erdos1062.exceptionalHyperplanes` directly, while the Roth call site uses `OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1`.
-/

section PortedDichotomy


/-
# Height Dichotomy and Grid Nonvanishing for Erdős 1062 (Steps 5 and 8 of Theorem 7.1)

This file formalizes two self-contained ingredients for Steps (5) and (8) of Theorem 7.1
in Kruer–Kohlmeyer:

1. **Step (5) — Height Dichotomy (`three_place_height_dichotomy`)**:
   For `n ≥ 2`, `A ∈ GL_n(ℚ)`, and three-place exponents `cInf, c2, c3 : Fin n → ℝ` with
   `c2 i ≤ 0`, `c3 i ≤ 0`, and `∑ (cInf + c2 + c3) = -ρ < 0`, any hyperplane
   `H = span_ℚ(y₁, …, y_{n-1})` spanned by `n - 1` linearly independent integer solutions at
   parameter `q ≥ 0` (up to factor `C ≥ 1`) either belongs to a finite exceptional family
   `exceptionalHyperplanes n A` indexed by support patterns `(S_u, S_w)`, or its primitive
   normal vector `w ∈ ℤ^n` satisfies `log max_i |w_i| ≥ ρ * q / 4 - K`.
   The proof uses only the elementary inequality `|z| * |z|_2 * |z|_3 ≥ 1` for
   nonzero `z ∈ ℤ`.

2. **Step (8) — Grid Nonvanishing (`mvPolynomial_exists_eval_ne_zero_grid`,
   `mvPolynomial_subspace_grid_nonvanishing`, `int_mvPolynomial_hyperplane_grid_nonvanishing`)**:
   Alon/Schwartz–Zippel multivariable zero-avoidance over any integral domain, specialized to
   multihomogeneous / block-degree-bounded polynomials on products of subspaces and rational
   hyperplanes `H₁ × ⋯ × Hₘ`.
-/



namespace Erdos1062

open scoped BigOperators Matrix

/- ### Part 1: Cofactor Vectors, Dual Transformation, and Orthogonality -/

section CofactorAndDual

/-- Augmented `n × n` matrix placing `x` in column `0` and `y b` in column `b + 1`. -/
def augMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if h : j.val = 0 then x i else y ⟨j.val - 1, by omega⟩ i

/-- Signed cofactor vector of `n - 1` vectors in `R^n`: entry `i` is the determinant of
`augMatrix hn y (Pi.single i 1)`. -/
def cofactorVec {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) : Fin n → R :=
  fun i => (augMatrix hn y (Pi.single i 1)).det

private lemma augMatrix_col_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) (i : Fin n) :
    augMatrix hn y x i ⟨0, by omega⟩ = x i := by
  simp [augMatrix]

private lemma augMatrix_col_succ {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) (i : Fin n) (b : Fin (n - 1)) :
    augMatrix hn y x i ⟨b.val + 1, by omega⟩ = y b i := by
  simp [augMatrix]

private lemma augMatrix_col_ne_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x x' : Fin n → R) (i j : Fin n)
    (hj : j ≠ ⟨0, by omega⟩) :
    augMatrix hn y x i j = augMatrix hn y x' i j := by
  have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
  simp [augMatrix, hjv]

/-- Column-0 expansion of `det (augMatrix hn y x)` against `cofactorVec hn y`. -/
theorem det_augMatrix_eq_dotProduct {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) :
    (augMatrix hn y x).det = ∑ i : Fin n, x i * cofactorVec hn y i := by
  let j0 : Fin n := ⟨0, by omega⟩
  unfold cofactorVec
  simp_rw [Matrix.det_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : ∀ z : Fin n → R,
      (∏ j : Fin n, augMatrix hn y z (σ j) j) =
        z (σ j0) * ∏ j ∈ Finset.univ.erase j0, augMatrix hn y 0 (σ j) j := by
    intro z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), augMatrix_col_zero]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    exact augMatrix_col_ne_zero hn y z 0 (σ j) j (Finset.ne_of_mem_erase hj)
  rw [hprod x]
  have hsum_single :
      (∑ i : Fin n,
          x i * (Equiv.Perm.sign σ • ∏ j : Fin n, augMatrix hn y (Pi.single i 1) (σ j) j)) =
        Equiv.Perm.sign σ • (x (σ j0) *
          ∏ j ∈ Finset.univ.erase j0, augMatrix hn y 0 (σ j) j) := by
    have hterm : ∀ i : Fin n,
        x i * (Equiv.Perm.sign σ • ∏ j : Fin n, augMatrix hn y (Pi.single i 1) (σ j) j) =
          if i = σ j0 then
            Equiv.Perm.sign σ • (x (σ j0) *
              ∏ j ∈ Finset.univ.erase j0, augMatrix hn y 0 (σ j) j)
          else 0 := by
      intro i
      rw [hprod (Pi.single i 1)]
      by_cases hi : i = σ j0
      · subst hi
        simp [Pi.single_eq_same, Units.smul_def, zsmul_eq_mul, mul_left_comm]
      · simp [hi]
    simp_rw [hterm]
    simp
  exact hsum_single.symm

/-- `cofactorVec hn y` is orthogonal to every `y b`. -/
theorem cofactorVec_orth {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (b : Fin (n - 1)) :
    ∑ i : Fin n, y b i * cofactorVec hn y i = 0 := by
  rw [← det_augMatrix_eq_dotProduct hn y (y b)]
  let j0 : Fin n := ⟨0, by omega⟩
  let jb : Fin n := ⟨b.val + 1, by omega⟩
  have hne : j0 ≠ jb := by
    intro h
    have := congrArg Fin.val h
    simp [j0, jb] at this
  refine Matrix.det_zero_of_column_eq hne fun i => ?_
  rw [augMatrix_col_zero, augMatrix_col_succ]

/-- `A * augMatrix hn y x = augMatrix hn (A *ᵥ y ·) (A *ᵥ x)`. -/
lemma mul_augMatrix {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (y : Fin (n - 1) → (Fin n → R)) (x : Fin n → R) :
    A * augMatrix hn y x = augMatrix hn (fun b => A.mulVec (y b)) (A.mulVec x) := by
  ext i j
  simp only [Matrix.mul_apply, augMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
  split_ifs with hj
  · rfl
  · rfl

/-- Dual transformation identity: `det(A) • cofactorVec(y) = Aᵀ *ᵥ cofactorVec(A *ᵥ y)`. -/
theorem cofactorVec_mulVec {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (y : Fin (n - 1) → (Fin n → R)) :
    A.det • cofactorVec hn y =
      A.transpose.mulVec (cofactorVec hn (fun b => A.mulVec (y b))) := by
  ext i
  have hdet := congrArg Matrix.det (mul_augMatrix hn A y (Pi.single i 1))
  rw [Matrix.det_mul, det_augMatrix_eq_dotProduct, det_augMatrix_eq_dotProduct] at hdet
  have hlhs :
      (∑ k : Fin n, (Pi.single i (1 : R) : Fin n → R) k * cofactorVec hn y k) =
        cofactorVec hn y i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrhs :
      (∑ k : Fin n, A.mulVec (Pi.single i 1) k * cofactorVec hn (fun b => A.mulVec (y b)) k) =
        A.transpose.mulVec (cofactorVec hn (fun b => A.mulVec (y b))) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hlhs, hrhs] at hdet
  simpa [Pi.smul_apply, smul_eq_mul] using hdet

/-- Ring homomorphism compatibility for `cofactorVec`. -/
lemma cofactorVec_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → R)) (i : Fin n) :
    f (cofactorVec hn y i) = cofactorVec hn (fun b j => f (y b j)) i := by
  unfold cofactorVec
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, augMatrix, Matrix.of_apply]
  split_ifs with hc
  · by_cases hri : r = i
    · subst hri; simp
    · simp [Pi.single_eq_of_ne hri]
  · rfl

/-- Linear map sending `z ∈ ℚ^n` to its inner products `(∑ i, z_i y_{b,i})_b`. -/
def orthMap {n : ℕ} (y : Fin (n - 1) → (Fin n → ℚ)) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin (n - 1) → ℚ) where
  toFun := fun z b => ∑ i : Fin n, z i * y b i
  map_add' := fun z₁ z₂ => by
    ext b; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := fun c z => by
    ext b; simp [mul_assoc, Finset.mul_sum]

/-- The orthogonal complement of `y : Fin (n - 1) → (Fin n → ℚ)` as a
`ℚ`-submodule of `ℚ^n`. -/
def orthSubspace {n : ℕ} (y : Fin (n - 1) → (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) :=
  LinearMap.ker (orthMap y)

lemma mem_orthSubspace_iff {n : ℕ} {y : Fin (n - 1) → (Fin n → ℚ)} {z : Fin n → ℚ} :
    z ∈ orthSubspace y ↔ ∀ b : Fin (n - 1), ∑ i : Fin n, z i * y b i = 0 := by
  constructor
  · intro hz b
    exact congr_fun (LinearMap.mem_ker.mp hz) b
  · intro h
    rw [orthSubspace, LinearMap.mem_ker]
    ext b
    exact h b

/-- If `y : Fin (n - 1) → (Fin n → ℚ)` is linearly independent, its orthogonal complement has
dimension `1`. -/
theorem finrank_orthSubspace_eq_one {n : ℕ} (hn : 2 ≤ n) {y : Fin (n - 1) → (Fin n → ℚ)}
    (hy : LinearIndependent ℚ y) :
    Module.finrank ℚ (orthSubspace y) = 1 := by
  let Φ : (Fin n → ℚ) →ₗ[ℚ] (Fin (n - 1) → ℚ) := orthMap y
  let Ψ : (Fin (n - 1) → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun c => ∑ b : Fin (n - 1), c b • y b
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [Finset.smul_sum, smul_smul] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext b
    exact Fintype.linearIndependent_iff.mp hy c hc b
  obtain ⟨L, hL⟩ := Ψ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hΨ_inj)
  have hΦ_surj : Function.Surjective Φ := by
    intro e
    refine ⟨fun i => ∑ b : Fin (n - 1), e b * L (Pi.single i 1) b, ?_⟩
    ext b0
    have hLyb : L (y b0) = Pi.single b0 1 := by
      have hPsi : Ψ (Pi.single b0 1) = y b0 := by
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single b0]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ b0) h
      have hcomp := LinearMap.congr_fun hL (Pi.single b0 1)
      simpa [LinearMap.comp_apply, hPsi] using hcomp
    have hy_decomp : y b0 = ∑ i : Fin n, y b0 i • Pi.single i (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hL_decomp : L (y b0) = ∑ i : Fin n, y b0 i • L (Pi.single i 1) := by
      conv_lhs => rw [hy_decomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => map_smul L (y b0 i) (Pi.single i 1)
    change ∑ i : Fin n, (∑ b : Fin (n - 1), e b * L (Pi.single i 1) b) * y b0 i = e b0
    calc
      ∑ i : Fin n, (∑ b : Fin (n - 1), e b * L (Pi.single i 1) b) * y b0 i
        = ∑ i : Fin n, ∑ b : Fin (n - 1), e b * (y b0 i * L (Pi.single i 1) b) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Fin (n - 1), e b * (∑ i : Fin n, y b0 i * L (Pi.single i 1) b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
      _ = ∑ b : Fin (n - 1), e b * (L (y b0) b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            congr 1
            have := congr_fun hL_decomp b
            simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
      _ = ∑ b : Fin (n - 1), e b * (Pi.single b0 (1 : ℚ) : Fin (n - 1) → ℚ) b := by
        rw [hLyb]
      _ = e b0 := by
            rw [Finset.sum_eq_single b0]
            · simp
            · intro b _ hb; simp [Pi.single_eq_of_ne hb]
            · intro h; exact absurd (Finset.mem_univ b0) h
  have hrange : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
  change Module.finrank ℚ (LinearMap.ker Φ) = 1
  omega

/-- If `y : Fin (n - 1) → (Fin n → ℚ)` is linearly independent, then
`cofactorVec hn y ≠ 0`. -/
theorem cofactorVec_ne_zero {n : ℕ} (hn : 2 ≤ n) {y : Fin (n - 1) → (Fin n → ℚ)}
    (hy : LinearIndependent ℚ y) :
    cofactorVec hn y ≠ 0 := by
  let H : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (Set.range y)
  have hH_fr : Module.finrank ℚ H = n - 1 := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun] at hH_fr
    omega
  have hex : ∃ x0 : Fin n → ℚ, x0 ∉ H := by
    by_contra hall
    push Not at hall
    exact hH_ne_top (eq_top_iff.mpr fun x _ => hall x)
  obtain ⟨x0, hx0⟩ := hex
  have hcols_li :
      LinearIndependent ℚ (fun j : Fin n => fun i : Fin n => augMatrix hn y x0 i j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit :
        c ⟨0, by omega⟩ • x0 +
          ∑ b : Fin (n - 1), c ⟨b.val + 1, by omega⟩ • y b = 0 := by
      ext i
      have hi := congr_fun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      rw [← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hi
      rw [augMatrix_col_zero] at hi
      have heq :
          (∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), c j * augMatrix hn y x0 i j) =
            ∑ b : Fin (n - 1), c ⟨b.val + 1, by omega⟩ * y b i := by
        refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by
            have hne : j.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
            omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 : j₁.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj₁) (Fin.ext h0)
          have h2 : j₂.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj₂) (Fin.ext h0)
          have hv : j₁.val - 1 = j₂.val - 1 := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro b _
          refine ⟨⟨b.val + 1, by omega⟩,
            Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro h0; have := congrArg Fin.val h0; simp at this
          · exact Fin.ext (by simp)
        · intro j hj
          have hjv : j.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hj) (Fin.ext h0)
          have hj_eq : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hent : augMatrix hn y x0 i j = y ⟨j.val - 1, by omega⟩ i := by
            simp [augMatrix, hjv]
          rw [hent]
          congr 1
          exact congrArg c hj_eq
      rw [heq] at hi
      simpa only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      by_contra hnz
      have hx0_eq :
          x0 = ∑ b : Fin (n - 1),
            (-(c ⟨0, by omega⟩)⁻¹ * c ⟨b.val + 1, by omega⟩) • y b := by
        have h1 := congrArg (fun v => (-(c ⟨0, by omega⟩)⁻¹) • v) hsplit
        simp only [smul_add, Finset.smul_sum, smul_smul, smul_zero] at h1
        have h2 : -(c ⟨0, by omega⟩)⁻¹ * c ⟨0, by omega⟩ = -1 := by
          rw [neg_mul, inv_mul_cancel₀ hnz]
        rw [h2, neg_one_smul] at h1
        exact eq_of_neg_add_eq_zero h1
      have hx0_mem : x0 ∈ H := by
        rw [hx0_eq]
        exact Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
      exact hx0 hx0_mem
    simp only [hc0, zero_smul, zero_add] at hsplit
    have hcb := Fintype.linearIndependent_iff.mp hy (fun b => c ⟨b.val + 1, by omega⟩) hsplit
    intro j
    by_cases hj : j.val = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj
      rwa [this]
    · have : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]
      exact hcb ⟨j.val - 1, by omega⟩
  have hunit : IsUnit (augMatrix hn y x0).transpose := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit]
    exact hcols_li
  have hdet_ne : (augMatrix hn y x0).det ≠ 0 := by
    have h := (Matrix.isUnit_iff_isUnit_det (augMatrix hn y x0).transpose).mp hunit
    rw [Matrix.det_transpose] at h
    exact h.ne_zero
  intro hcof0
  rw [det_augMatrix_eq_dotProduct, hcof0] at hdet_ne
  simp at hdet_ne

/-- Any primitive integer normal vector `w` to linearly independent integer vectors `y` divides
`cofactorVec hn y` by a nonzero integer scalar `g`. -/
theorem exists_int_scale_cofactorVec {n : ℕ} (hn : 2 ≤ n)
    {y : Fin (n - 1) → (Fin n → ℤ)}
    (hy : LinearIndependent ℚ (fun b i => (y b i : ℚ)))
    {w : Fin n → ℤ} (hw_prim : Finset.univ.gcd (fun i => (w i).natAbs) = 1)
    (hw_orth : ∀ b : Fin (n - 1), ∑ i : Fin n, w i * y b i = 0) :
    ∃ g : ℤ, g ≠ 0 ∧ ∀ i : Fin n, cofactorVec hn y i = g * w i := by
  let yQ : Fin (n - 1) → (Fin n → ℚ) := fun b i => (y b i : ℚ)
  let wQ : Fin n → ℚ := fun i => (w i : ℚ)
  let vZ : Fin n → ℤ := cofactorVec hn y
  let vQ : Fin n → ℚ := fun i => (vZ i : ℚ)
  have hwQ_ne : wQ ≠ 0 := by
    intro h0
    have hwi : ∀ i, (w i).natAbs = 0 := fun i => by
      have : (w i : ℚ) = 0 := congr_fun h0 i
      exact Int.natAbs_eq_zero.mpr (Int.cast_eq_zero.mp this)
    have hgcd : Finset.univ.gcd (fun i : Fin n => (w i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => hwi i
    omega
  have hwQ_mem : wQ ∈ orthSubspace yQ := by
    rw [mem_orthSubspace_iff]
    intro b
    have := congrArg (Int.cast : ℤ → ℚ) (hw_orth b)
    simpa [wQ, yQ] using this
  have hvQ_eq : vQ = cofactorVec hn yQ := by
    ext i
    simpa [vQ, vZ, yQ] using cofactorVec_map (Int.castRingHom ℚ) hn y i
  have hvQ_mem : vQ ∈ orthSubspace yQ := by
    rw [mem_orthSubspace_iff, hvQ_eq]
    intro b
    simpa [mul_comm] using cofactorVec_orth hn yQ b
  have hfr1 : Module.finrank ℚ (orthSubspace yQ) = 1 := finrank_orthSubspace_eq_one hn hy
  have hspan_eq : Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) = orthSubspace yQ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hwQ_mem
    · rw [finrank_span_singleton hwQ_ne, hfr1]
  have hv_in_span : vQ ∈ Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) := by
    rw [hspan_eq]
    exact hvQ_mem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_in_span
  have hden_eq_one : c.den = 1 := by
    have hdvd_all : ∀ i : Fin n, c.den ∣ (w i).natAbs := by
      intro i
      have hci : c * (w i : ℚ) = (vZ i : ℚ) := congr_fun hc i
      have hnum : (c.num : ℚ) * (w i : ℚ) = (c.den : ℚ) * (vZ i : ℚ) := by
        calc
          (c.num : ℚ) * (w i : ℚ) = (c * c.den) * (w i : ℚ) := by rw [Rat.mul_den_eq_num]
          _ = (c.den : ℚ) * (c * (w i : ℚ)) := by ring
          _ = (c.den : ℚ) * (vZ i : ℚ) := by rw [hci]
      have hint : c.num * w i = (c.den : ℤ) * vZ i := by exact_mod_cast hnum
      have hnat : c.num.natAbs * (w i).natAbs = c.den * (vZ i).natAbs := by
        have := congrArg Int.natAbs hint
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      exact c.reduced.symm.dvd_of_dvd_mul_left
        ⟨(vZ i).natAbs, by linarith [hnat]⟩
    have hdvd_gcd : c.den ∣ Finset.univ.gcd (fun i : Fin n => (w i).natAbs) :=
      Finset.dvd_gcd fun i _ => hdvd_all i
    rw [hw_prim] at hdvd_gcd
    exact Nat.eq_one_of_dvd_one hdvd_gcd
  have hc_int : c = (c.num : ℚ) := by
    calc
      c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
      _ = (c.num : ℚ) := by rw [hden_eq_one]; simp
  refine ⟨c.num, ?_, fun i => ?_⟩
  · intro hc0
    have hv0 : vQ = 0 := by
      rw [← hc, hc_int, hc0, Int.cast_zero, zero_smul]
    rw [hvQ_eq] at hv0
    exact cofactorVec_ne_zero hn hy hv0
  · have hci : c * (w i : ℚ) = (vZ i : ℚ) := congr_fun hc i
    rw [hc_int] at hci
    exact_mod_cast hci.symm

/-- Existence of a primitive integer normal vector for any `n - 1` linearly independent
integer vectors in `ℤ^n`. -/
theorem exists_primitive_normal_of_linearIndependent {n : ℕ} (hn : 2 ≤ n)
    {y : Fin (n - 1) → (Fin n → ℤ)}
    (hy : LinearIndependent ℚ (fun b i => (y b i : ℚ))) :
    ∃ w : Fin n → ℤ,
      Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
      ∀ b : Fin (n - 1), ∑ i : Fin n, w i * y b i = 0 := by
  let v := cofactorVec hn y
  have hv_ne : v ≠ 0 := by
    intro h0
    apply cofactorVec_ne_zero hn hy
    ext i
    have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i
    simp only [Int.coe_castRingHom] at hmap
    rw [← hmap]
    have : v i = 0 := congr_fun h0 i
    simp [v, this]
  let g : ℕ := Finset.univ.gcd (fun i : Fin n => (v i).natAbs)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    apply hv_ne
    ext i
    have hi0 : (v i).natAbs = 0 :=
      (Finset.gcd_eq_zero_iff.mp hg0) i (Finset.mem_univ i)
    exact Int.natAbs_eq_zero.mp hi0
  let w : Fin n → ℤ := fun i => v i / (g : ℤ)
  have hgw : ∀ i : Fin n, (g : ℤ) * w i = v i := by
    intro i
    have hdvd_nat : g ∣ (v i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
    have hdvd_int : (g : ℤ) ∣ v i := Int.ofNat_dvd_left.mpr hdvd_nat
    exact Int.mul_ediv_cancel' hdvd_int
  refine ⟨w, ?_, ?_⟩
  · have hmul : g * Finset.univ.gcd (fun i : Fin n => (w i).natAbs) = g := by
      have hgcd_mul :
          (Finset.univ.gcd fun i : Fin n => g * (w i).natAbs) =
            g * Finset.univ.gcd fun i : Fin n => (w i).natAbs := by
        simpa using (Finset.gcd_mul_left (s := Finset.univ)
          (f := fun i : Fin n => (w i).natAbs) (a := g))
      rw [← hgcd_mul]
      have hfn : (fun i : Fin n => g * (w i).natAbs) = fun i => (v i).natAbs := by
        ext i
        have := congrArg Int.natAbs (hgw i)
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
      rw [hfn]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  · intro b
    have hsum_g : (g : ℤ) * ∑ i : Fin n, w i * y b i = 0 := by
      rw [Finset.mul_sum]
      have hterm : (∑ i : Fin n, (g : ℤ) * (w i * y b i)) = ∑ i : Fin n, y b i * v i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hgw i, mul_comm]
      rw [hterm]
      exact cofactorVec_orth hn y b
    exact (mul_eq_zero.mp hsum_g).resolve_left (Int.natCast_ne_zero.mpr hg_pos.ne')

end CofactorAndDual

/- ### Part 2: Elementary Three-Place Product Inequality and Cofactor Local Bounds -/

section CofactorLocalBounds

private lemma int_prod_two_three_ge_one (z : ℤ) (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) * (padicNorm 3 (z : ℚ) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz_nat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  set a : ℕ := padicValNat 2 z.natAbs
  set b : ℕ := padicValNat 3 z.natAbs
  have ha : 2 ^ a ∣ z.natAbs := pow_padicValNat_dvd
  have hb : 3 ^ b ∣ z.natAbs := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  have hab : 2 ^ a * 3 ^ b ∣ z.natAbs := hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hle : (2 ^ a * 3 ^ b : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz_nat) hab
  have h2 : (padicNorm 2 (z : ℚ) : ℝ) = ((2 : ℝ) ^ a)⁻¹ := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hval : padicValRat 2 (z : ℚ) = (a : ℤ) := by
      rw [padicValRat.of_int]; rfl
    rw [padicNorm.eq_zpow_of_nonzero hq, hval]
    push_cast
    rw [zpow_neg, zpow_natCast]
  have h3 : (padicNorm 3 (z : ℚ) : ℝ) = ((3 : ℝ) ^ b)⁻¹ := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hval : padicValRat 3 (z : ℚ) = (b : ℤ) := by
      rw [padicValRat.of_int]; rfl
    rw [padicNorm.eq_zpow_of_nonzero hq, hval]
    push_cast
    rw [zpow_neg, zpow_natCast]
  have hz_abs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h2, h3, hz_abs]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
  rw [mul_assoc, ← mul_inv, ← div_eq_mul_inv, one_le_div (mul_pos h2pos h3pos)]
  exact hle

private lemma int_mul_padicNorm_ge_one (p : ℕ) [Fact p.Prime] (z : ℤ) (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * (padicNorm p (z : ℚ) : ℝ) := by
  have hz_nat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  set a : ℕ := padicValNat p z.natAbs
  have ha : p ^ a ∣ z.natAbs := pow_padicValNat_dvd
  have hle : ((p : ℝ) ^ a) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz_nat) ha
  have hp : (padicNorm p (z : ℚ) : ℝ) = ((p : ℝ) ^ a)⁻¹ := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    have hval : padicValRat p (z : ℚ) = (a : ℤ) := by
      rw [padicValRat.of_int]; rfl
    rw [padicNorm.eq_zpow_of_nonzero hq, hval]
    push_cast
    rw [zpow_neg, zpow_natCast]
  have hz_abs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hp, hz_abs]
  have hppos : (0 : ℝ) < (p : ℝ) ^ a := by
    have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    positivity
  rw [← div_eq_mul_inv, one_le_div hppos]
  exact hle

private lemma padicNorm_finset_sum_le {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x ∈ s, (padicNorm p (f x) : ℝ) ≤ M) :
    (padicNorm p (∑ x ∈ s, f x) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hna : (padicNorm p (f a + ∑ x ∈ s, f x) : ℝ) ≤
        max (padicNorm p (f a) : ℝ) (padicNorm p (∑ x ∈ s, f x) : ℝ) := by
      exact_mod_cast (padicNorm.nonarchimedean (p := p) (q := f a) (r := ∑ x ∈ s, f x))
    exact hna.trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma padicNorm_finset_prod {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) :
    (padicNorm p (∏ x ∈ s, f x) : ℝ) = ∏ x ∈ s, (padicNorm p (f x) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, padicNorm.mul]
    push_cast
    rw [ih]

/-- Non-Archimedean (`p`-adic) bound on `cofactorVec`:
`|cofactorVec(y)_i|_p ≤ C^(n-1) * exp((∑ c - c_i) * q)`. -/
theorem padicNorm_cofactorVec_le (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → ℚ)) (c : Fin n → ℝ) (q C : ℝ) (hC : 0 ≤ C)
    (hy : ∀ b i, (padicNorm p (y b i) : ℝ) ≤ C * Real.exp (c i * q)) (i : Fin n) :
    (padicNorm p (cofactorVec hn y i) : ℝ) ≤
      C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c i) * q) := by
  let j0 : Fin n := ⟨0, by omega⟩
  unfold cofactorVec
  rw [Matrix.det_apply]
  refine padicNorm_finset_sum_le p Finset.univ _ _ (by positivity) fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, padicNorm.mul]
  have hsign : padicNorm p (Equiv.Perm.sign σ : ℚ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul, padicNorm_finset_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
  rw [augMatrix_col_zero]
  by_cases hσ : σ j0 = i
  · rw [hσ, Pi.single_eq_same, padicNorm.one, Rat.cast_one, one_mul]
    have hprod_le :
        (∏ j ∈ Finset.univ.erase j0,
            (padicNorm p (augMatrix hn y (Pi.single i 1) (σ j) j) : ℝ)) ≤
          ∏ j ∈ Finset.univ.erase j0, (C * Real.exp (c (σ j) * q)) := by
      refine Finset.prod_le_prod (fun j _ => Rat.cast_nonneg.mpr (padicNorm.nonneg _))
        fun j hj => ?_
      have hjv : j.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
      have hent : augMatrix hn y (Pi.single i 1) (σ j) j = y ⟨j.val - 1, by omega⟩ (σ j) := by
        simp [augMatrix, hjv]
      rw [hent]
      exact hy ⟨j.val - 1, by omega⟩ (σ j)
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_mul]
    have hsum : c (σ j0) + ∑ j ∈ Finset.univ.erase j0, c (σ j) = ∑ j : Fin n, c (σ j) :=
      Finset.add_sum_erase Finset.univ (fun j => c (σ j)) (Finset.mem_univ j0)
    have hperm : ∑ j : Fin n, c (σ j) = ∑ l : Fin n, c l :=
      Fintype.sum_equiv σ _ _ fun _ => rfl
    rw [hσ] at hsum
    have hsub : ∑ j ∈ Finset.univ.erase j0, c (σ j) = (∑ l : Fin n, c l) - c i := by linarith
    rw [hsub]
  · rw [Pi.single_eq_of_ne hσ, padicNorm.zero, Rat.cast_zero, zero_mul]
    positivity

/-- Archimedean bound on `cofactorVec`:
`|cofactorVec(y)_j| ≤ n! * C^(n-1) * exp((∑ c - c_j) * q)`. -/
theorem abs_cofactorVec_le {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → ℝ)) (c : Fin n → ℝ) (q C : ℝ) (hC : 0 ≤ C)
    (hy : ∀ b i, |y b i| ≤ C * Real.exp (c i * q)) (j : Fin n) :
    |cofactorVec hn y j| ≤
      (Nat.factorial n : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) := by
  let j0 : Fin n := ⟨0, by omega⟩
  unfold cofactorVec
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ k : Fin n, augMatrix hn y (Pi.single j 1) (σ k) k| ≤
        C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul, Finset.abs_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
    rw [augMatrix_col_zero]
    by_cases hσ : σ j0 = j
    · rw [hσ, Pi.single_eq_same, abs_one, one_mul]
      have hprod_le :
          (∏ k ∈ Finset.univ.erase j0, |augMatrix hn y (Pi.single j 1) (σ k) k|) ≤
            ∏ k ∈ Finset.univ.erase j0, (C * Real.exp (c (σ k) * q)) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k hk => ?_
        have hkv : k.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hk) (Fin.ext h)
        have hent : augMatrix hn y (Pi.single j 1) (σ k) k =
            y ⟨k.val - 1, by omega⟩ (σ k) := by
          simp [augMatrix, hkv]
        rw [hent]
        exact hy ⟨k.val - 1, by omega⟩ (σ k)
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j0),
        Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
      congr 1
      rw [← Finset.sum_mul]
      have hsum : c (σ j0) + ∑ k ∈ Finset.univ.erase j0, c (σ k) = ∑ k : Fin n, c (σ k) :=
        Finset.add_sum_erase Finset.univ (fun k => c (σ k)) (Finset.mem_univ j0)
      have hperm : ∑ k : Fin n, c (σ k) = ∑ l : Fin n, c l :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      rw [hσ] at hsum
      have hsub : ∑ k ∈ Finset.univ.erase j0, c (σ k) = (∑ l : Fin n, c l) - c j := by
        linarith
      rw [hsub]
    · rw [Pi.single_eq_of_ne hσ, abs_zero, zero_mul]
      positivity
  calc
    ∑ σ : Equiv.Perm (Fin n),
        |Equiv.Perm.sign σ • ∏ k : Fin n, augMatrix hn y (Pi.single j 1) (σ k) k|
      ≤ ∑ _σ : Equiv.Perm (Fin n),
          C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = (Nat.factorial n : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c l) - c j) * q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

end CofactorLocalBounds

/- ### Part 3: Step (5) — Height Dichotomy for Hyperplanes Spanned by Three-Place Solutions -/

section SupportPatternDichotomy

/-- Support-pattern subspace `V(S_u, S_w) ⊆ ℚ^n` consisting of vectors `z` supported in `S_w`
whose dual `(Aᵀ)⁻¹ z` is supported in `S_u`. -/
def supportPatternSubspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (Su Sw : Finset (Fin n)) : Submodule ℚ (Fin n → ℚ) where
  carrier := { z | (∀ i ∉ Sw, z i = 0) ∧ (∀ j ∉ Su, A.transpose⁻¹.mulVec z j = 0) }
  add_mem' := fun {z₁ z₂} hz₁ hz₂ =>
    ⟨fun i hi => by simp [hz₁.1 i hi, hz₂.1 i hi],
     fun j hj => by simp [Matrix.mulVec_add, hz₁.2 j hj, hz₂.2 j hj]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  smul_mem' := fun c {z} hz =>
    ⟨fun i hi => by simp [hz.1 i hi],
     fun j hj => by simp [Matrix.mulVec_smul, hz.2 j hj]⟩

/-- Orthogonal complement `V^⊥ = { x ∈ ℚ^n | ∀ z ∈ V, ∑ i, z_i x_i = 0 }`. -/
def perpSubspace {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) : Submodule ℚ (Fin n → ℚ) where
  carrier := { x | ∀ z ∈ V, ∑ i : Fin n, z i * x i = 0 }
  add_mem' := fun {x₁ x₂} hx₁ hx₂ z hz => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx₁ z hz, hx₂ z hz, add_zero]
  zero_mem' := fun _ _ => by simp
  smul_mem' := fun c {x} hx z hz => by
    have h : (∑ i : Fin n, z i * (c * x i)) = c * ∑ i : Fin n, z i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, h, hx z hz, mul_zero]

/-- The finite exceptional family of hyperplanes indexed by support patterns `(S_u, S_w)`
with `dim V(S_u, S_w) = 1`. Depends only on `n` and `A`. -/
noncomputable def exceptionalHyperplanes (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) :
    Finset (Submodule ℚ (Fin n → ℚ)) :=
  open Classical in
  ((Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
      (fun p => Module.finrank ℚ (supportPatternSubspace A p.1 p.2) = 1)).image
    (fun p => perpSubspace (supportPatternSubspace A p.1 p.2))

/-- Every subspace in `exceptionalHyperplanes n A` is proper (`H ≠ ⊤`). -/
theorem exceptionalHyperplanes_ne_top (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    {H : Submodule ℚ (Fin n → ℚ)} (hH : H ∈ exceptionalHyperplanes n A) :
    H ≠ ⊤ := by
  classical
  unfold exceptionalHyperplanes at hH
  rw [Finset.mem_image] at hH
  rcases hH with ⟨p, hp, rfl⟩
  rw [Finset.mem_filter] at hp
  have hfr1 : Module.finrank ℚ (supportPatternSubspace A p.1 p.2) = 1 := hp.2
  let b := Module.finBasis ℚ (supportPatternSubspace A p.1 p.2)
  let v := b ⟨0, by omega⟩
  have hv_ne : v ≠ 0 := b.ne_zero ⟨0, by omega⟩
  have hv_ne0 : (v : Fin n → ℚ) ≠ 0 := fun h => hv_ne (Subtype.ext h)
  have hex_i : ∃ i0 : Fin n, (v : Fin n → ℚ) i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv_ne0 (funext h)
  obtain ⟨i0, hi0⟩ := hex_i
  intro htop
  have hmem : (Pi.single i0 (1 : ℚ) : Fin n → ℚ) ∈
      perpSubspace (supportPatternSubspace A p.1 p.2) := by
    rw [htop]
    trivial
  have hzero := hmem v.1 v.2
  have hval :
      (∑ i : Fin n, (v : Fin n → ℚ) i * (Pi.single i0 (1 : ℚ) : Fin n → ℚ) i) =
        (v : Fin n → ℚ) i0 := by
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ i0) h
  rw [hval] at hzero
  exact hi0 hzero

private def matCommonDen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  ∏ j : Fin n, ∏ i : Fin n, (M j i).den

private lemma matCommonDen_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    0 < matCommonDen M := by
  unfold matCommonDen
  exact Finset.prod_pos fun j _ => Finset.prod_pos fun i _ => (M j i).pos

private lemma matCommonDen_mul_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (j i : Fin n) :
    ∃ k : ℤ, (k : ℚ) = (matCommonDen M : ℚ) * M j i := by
  have hd1 : (M j i).den ∣ ∏ i' : Fin n, (M j i').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hd2 : (∏ i' : Fin n, (M j i').den) ∣ matCommonDen M :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  obtain ⟨m, hm⟩ := hd1.trans hd2
  refine ⟨(M j i).num * (m : ℤ), ?_⟩
  have hden : ((M j i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M j i).pos.ne'
  calc
    (((M j i).num * (m : ℤ) : ℤ) : ℚ)
      = ((M j i).num : ℚ) * (m : ℚ) := by push_cast; rfl
    _ = (M j i * ((M j i).den : ℚ)) * (m : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = (((M j i).den * m : ℕ) : ℚ) * M j i := by push_cast; ring
    _ = (matCommonDen M : ℚ) * M j i := by rw [← hm]

private lemma abs_mulVec_int_ge_inv_commonDen {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (w : Fin n → ℤ) (j : Fin n) (huj : M.mulVec (fun i => (w i : ℚ)) j ≠ 0) :
    ((matCommonDen M : ℝ))⁻¹ ≤ |((M.mulVec (fun i => (w i : ℚ)) j : ℚ) : ℝ)| := by
  have hex : ∀ i : Fin n, ∃ k : ℤ, (k : ℚ) = (matCommonDen M : ℚ) * M j i :=
    fun i => matCommonDen_mul_int M j i
  choose k hk using hex
  let z : ℤ := ∑ i : Fin n, k i * w i
  have hz_eq : (z : ℚ) = (matCommonDen M : ℚ) * M.mulVec (fun i => (w i : ℚ)) j := by
    simp only [z, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk i, mul_assoc]
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at hz_eq
    have hD : (matCommonDen M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (matCommonDen_pos M).ne'
    exact huj ((mul_eq_zero.mp hz_eq.symm).resolve_left hD)
  have hz_ge1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have h1 : 1 ≤ z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz_ne)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast h1
  have hz_real : (z : ℝ) =
      (matCommonDen M : ℝ) * ((M.mulVec (fun i => (w i : ℚ)) j : ℚ) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) hz_eq
    simpa using this
  have hDpos : (0 : ℝ) < (matCommonDen M : ℝ) := Nat.cast_pos.mpr (matCommonDen_pos M)
  rw [hz_real, abs_mul, abs_of_pos hDpos] at hz_ge1
  rwa [inv_le_iff_one_le_mul₀' hDpos]

private def clearDenVec {n : ℕ} (v : Fin n → ℚ) : Fin n → ℤ :=
  fun i => (v i).num * ((∏ j ∈ Finset.univ.erase i, (v j).den : ℕ) : ℤ)

private lemma clearDenVec_eq_smul {n : ℕ} (v : Fin n → ℚ) :
    (fun i => (clearDenVec v i : ℚ)) = ((∏ j : Fin n, (v j).den : ℕ) : ℚ) • v := by
  ext i
  simp only [clearDenVec, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (v j).den) (Finset.mem_univ i)]
  push_cast
  calc
    ((v i).num : ℚ) * ∏ x ∈ Finset.univ.erase i, ((v x).den : ℚ)
      = (v i * ((v i).den : ℚ)) * ∏ x ∈ Finset.univ.erase i, ((v x).den : ℚ) := by
          rw [Rat.mul_den_eq_num]
    _ = ((v i).den : ℚ) * (∏ x ∈ Finset.univ.erase i, ((v x).den : ℚ)) * v i := by ring

private lemma exists_two_linIndep_int_of_two_le_finrank {n : ℕ}
    {V : Submodule ℚ (Fin n → ℚ)} (hV : 2 ≤ Module.finrank ℚ V) :
    ∃ z1 z2 : Fin n → ℤ,
      (fun i => (z1 i : ℚ)) ∈ V ∧
      (fun i => (z2 i : ℚ)) ∈ V ∧
      LinearIndependent ℚ
        (fun r : Fin 2 =>
          if r.val = 0 then (fun i => (z1 i : ℚ)) else (fun i => (z2 i : ℚ))) := by
  let b := Module.finBasis ℚ V
  let v1 : Fin n → ℚ := (b ⟨0, by omega⟩ : Fin n → ℚ)
  let v2 : Fin n → ℚ := (b ⟨1, by omega⟩ : Fin n → ℚ)
  let D1 : ℕ := ∏ j : Fin n, (v1 j).den
  let D2 : ℕ := ∏ j : Fin n, (v2 j).den
  have hD1 : (D1 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => (v1 j).pos).ne'
  have hD2 : (D2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ => (v2 j).pos).ne'
  refine ⟨clearDenVec v1, clearDenVec v2, ?_, ?_, ?_⟩
  · rw [clearDenVec_eq_smul]
    exact V.smul_mem _ (b ⟨0, by omega⟩).2
  · rw [clearDenVec_eq_smul]
    exact V.smul_mem _ (b ⟨1, by omega⟩).2
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at hc
    rw [clearDenVec_eq_smul v1, clearDenVec_eq_smul v2, smul_smul, smul_smul] at hc
    let coeff : Fin (Module.finrank ℚ V) → ℚ := fun k =>
      if k = ⟨0, by omega⟩ then c 0 * (D1 : ℚ)
      else if k = ⟨1, by omega⟩ then c 1 * (D2 : ℚ)
      else 0
    have hsumV : ∑ k : Fin (Module.finrank ℚ V), coeff k • b k = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      have h01 : (⟨0, by omega⟩ : Fin (Module.finrank ℚ V)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin _))]
      have h1mem : (⟨1, by omega⟩ : Fin (Module.finrank ℚ V)) ∈
          Finset.univ.erase (⟨0, by omega⟩ : Fin _) :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hrest :
          ∑ k ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin _)).erase ⟨1, by omega⟩,
            coeff k • (b k : Fin n → ℚ) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ ⟨1, by omega⟩ := Finset.ne_of_mem_erase hk
        have hk0 : k ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        simp [coeff, hk0, hk1]
      rw [hrest, add_zero]
      simp only [coeff, ↓reduceIte, h01.symm]
      exact hc
    have hcoeff0 := Fintype.linearIndependent_iff.mp b.linearIndependent coeff hsumV
    have hc0 : c 0 = 0 := by
      have h := hcoeff0 ⟨0, by omega⟩
      simp only [coeff, ↓reduceIte] at h
      exact (mul_eq_zero.mp h).resolve_right hD1
    have hc1 : c 1 = 0 := by
      have h01 : (⟨1, by omega⟩ : Fin (Module.finrank ℚ V)) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have h := hcoeff0 ⟨1, by omega⟩
      simp only [coeff, h01, ↓reduceIte] at h
      exact (mul_eq_zero.mp h).resolve_right hD2
    intro r
    fin_cases r
    · exact hc0
    · exact hc1

/-- **Step (5) — Height Dichotomy for Hyperplanes Spanned by Three-Place Solutions**:
Given `n ≥ 2`, `A ∈ GL_n(ℚ)`, exponents `cInf, c2, c3 : Fin n → ℝ` with
`c2 i ≤ 0`, `c3 i ≤ 0`,
and `∑ (cInf + c2 + c3) = -ρ < 0`, and `C ≥ 1`, there exists `K > 0` (depending only on
`n, A, C, cInf, c2, c3`) such that for every `q ≥ 0`, every linearly independent `(n - 1)`-tuple
of integer solutions `y` to the three-place bounds at parameter `q` with factor `C`, and every
primitive integer normal vector `w` to `H = span_ℚ(y)`:
either `H ∈ exceptionalHyperplanes n A` (a finite family of proper subspaces depending only on
`n, A`), or `log max_i |w_i| ≥ ρ * q / 4 - K`. -/
theorem three_place_height_dichotomy {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C) :
    let ρ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
    ∃ K : ℝ, 0 < K ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          ∀ (w : Fin n → ℤ),
            Finset.univ.gcd (fun i => (w i).natAbs) = 1 →
            (∀ b, ∑ i, w i * y b i = 0) →
            Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈
              exceptionalHyperplanes n A ∨
            ρ * q / 4 - K ≤
              Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set ρ : ℝ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
  have hρ : 0 < ρ := by linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hC_nonneg : 0 ≤ C := hC_pos.le
  let B : Matrix (Fin n) (Fin n) ℚ := A.transpose⁻¹
  have hAt_unit : IsUnit A.transpose.det := by rwa [Matrix.det_transpose]
  have hAB : A.transpose * B = 1 := Matrix.mul_nonsing_inv A.transpose hAt_unit
  have hBA : B * A.transpose = 1 := Matrix.nonsing_inv_mul A.transpose hAt_unit
  have hdetA_ne : (A.det : ℝ) ≠ 0 := by
    exact_mod_cast hA.ne_zero
  have hdetA_abs_pos : (0 : ℝ) < |(A.det : ℝ)| := abs_pos.mpr hdetA_ne
  let DA : ℕ := matCommonDen B
  have hDA_pos : (0 : ℝ) < (DA : ℝ) := Nat.cast_pos.mpr (matCommonDen_pos B)
  let K0 : ℝ := (DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (3 * (n - 1))
  have hK0_pos : 0 < K0 := by
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  -- Per support-pattern threshold `Q(S_u, S_w)` for pairs with `dim V(S_u, S_w) ≥ 2`.
  let pairBound : Finset (Fin n) × Finset (Fin n) → ℝ := fun p =>
    if h : 2 ≤ Module.finrank ℚ (supportPatternSubspace A p.1 p.2) then
      let hex := exists_two_linIndep_int_of_two_le_finrank h
      let z1 := Classical.choose hex
      let z2 := Classical.choose (Classical.choose_spec hex)
      let L1 : ℝ := ∑ j ∈ p.1, |((B.mulVec (fun i => (z1 i : ℚ)) j : ℚ) : ℝ)|
      let L2 : ℝ := ∑ j ∈ p.1, |((B.mulVec (fun i => (z2 i : ℚ)) j : ℚ) : ℝ)|
      (2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2)
    else 0
  have hpairBound_nonneg : ∀ p, 0 ≤ pairBound p := by
    intro p
    dsimp only [pairBound]
    split_ifs with h
    · apply mul_nonneg (by positivity)
      apply Real.log_nonneg
      have hL1 : 0 ≤ ∑ j ∈ p.1, |((B.mulVec (fun i =>
          ((Classical.choose (exists_two_linIndep_int_of_two_le_finrank h))
            i : ℚ)) j : ℚ) : ℝ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact le_add_of_nonneg_right
        (mul_nonneg (pow_nonneg hC_nonneg 3) (le_max_of_le_left hL1))
    · exact le_rfl
  let Qmax : ℝ := ∑ p : Finset (Fin n) × Finset (Fin n), pairBound p
  have hQmax_nonneg : 0 ≤ Qmax := Finset.sum_nonneg fun p _ => hpairBound_nonneg p
  let K : ℝ := max (Real.log K0 / 2) (ρ * Qmax / 4) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ ρ * Qmax / 4 := by positivity
    have : 0 ≤ max (Real.log K0 / 2) (ρ * Qmax / 4) := le_max_of_le_right this
    linarith
  refine ⟨K, hK_pos, ?_⟩
  intro q hq y hy_li hy_inf hy_2 hy_3 w hw_prim hw_orth
  let yQ : Fin (n - 1) → (Fin n → ℚ) := fun b i => (y b i : ℚ)
  let wQ : Fin n → ℚ := fun i => (w i : ℚ)
  let u : Fin n → ℚ := B.mulVec wQ
  let Hnat : ℕ := Finset.univ.sup (fun i : Fin n => (w i).natAbs)
  have hw_ne : w ≠ 0 := by
    intro h0
    have hgcd : Finset.univ.gcd (fun i : Fin n => (w i).natAbs) = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by simp [h0]
    omega
  have hH_ge_one : 1 ≤ Hnat := by
    have hex : ∃ i : Fin n, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    obtain ⟨i0, hi0⟩ := hex
    have h1 : 1 ≤ (w i0).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi0)
    exact h1.trans (Finset.le_sup (f := fun i : Fin n => (w i).natAbs) (Finset.mem_univ i0))
  have hH_pos : (0 : ℝ) < (Hnat : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hH_ge_one)
  have hlogH_nonneg : 0 ≤ Real.log (Hnat : ℝ) := Real.log_nonneg (by exact_mod_cast hH_ge_one)
  let Sw : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => w i ≠ 0)
  let Su : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => u j ≠ 0)
  have hSw_ne : Sw.Nonempty := by
    have hex : ∃ i : Fin n, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    obtain ⟨i0, hi0⟩ := hex
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hSu_ne : Su.Nonempty := by
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hw0 : wQ = 0 := by
        calc
          wQ = (1 : Matrix (Fin n) (Fin n) ℚ).mulVec wQ := by simp
          _ = (A.transpose * B).mulVec wQ := by rw [hAB]
          _ = A.transpose.mulVec u := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hu0, Matrix.mulVec_zero]
      apply hw_ne
      ext i
      exact Int.cast_eq_zero.mp (congr_fun hw0 i)
    have hex : ∃ j : Fin n, u j ≠ 0 := by
      by_contra h; push Not at h; exact hu_ne (funext h)
    obtain ⟨j0, hj0⟩ := hex
    exact ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  -- Case split on whether the support pattern `(Su, Sw)` is good or bad.
  by_cases hgood : ∃ j ∈ Su, ∃ i2 ∈ Sw, ∃ i3 ∈ Sw, -(ρ / 2) ≤ cInf j + c2 i2 + c3 i3
  · -- Case 1: Good support pattern -> direct height lower bound via `|g| * |g|_2 * |g|_3 ≥ 1`.
    right
    rcases hgood with ⟨j, hjSu, i2, hi2Sw, i3, hi3Sw, hcexp⟩
    have huj_ne : u j ≠ 0 := (Finset.mem_filter.mp hjSu).2
    have hwi2_ne : w i2 ≠ 0 := (Finset.mem_filter.mp hi2Sw).2
    have hwi3_ne : w i3 ≠ 0 := (Finset.mem_filter.mp hi3Sw).2
    obtain ⟨g, hg_ne, hgw⟩ := exists_int_scale_cofactorVec hn hy_li hw_prim hw_orth
    -- Bound `|g|` from `j ∈ Su`.
    have hdual_eq : (g : ℚ) • u =
        (A.det)⁻¹ • cofactorVec hn (fun b => A.mulVec (yQ b)) := by
      have hv_eq : cofactorVec hn yQ = (g : ℚ) • wQ := by
        ext i
        have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i
        simp only [Int.coe_castRingHom] at hmap
        change cofactorVec hn (fun b j => (y b j : ℚ)) i = (g : ℚ) * (w i : ℚ)
        rw [← hmap, hgw i, Int.cast_mul]
      have hcm := cofactorVec_mulVec hn A yQ
      rw [hv_eq] at hcm
      have hmulB := congrArg (fun z => B.mulVec z) hcm
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at hmulB
      have hdet_ne_q : A.det ≠ 0 := hA.ne_zero
      calc
        (g : ℚ) • u = (A.det)⁻¹ • (A.det • ((g : ℚ) • u)) := by
          rw [smul_smul, inv_mul_cancel₀ hdet_ne_q, one_smul]
        _ = (A.det)⁻¹ • cofactorVec hn (fun b => A.mulVec (yQ b)) := by
          rw [hmulB]
    have hAy_real : ∀ b i,
        |((A.mulVec (yQ b) i : ℚ) : ℝ)| ≤ C * Real.exp (cInf i * q) := by
      intro b i
      have hcast : ((A.mulVec (yQ b) i : ℚ) : ℝ) =
          ∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ) := by
        simp [Matrix.mulVec, dotProduct, yQ]
      rw [hcast]
      exact hy_inf b i
    have hgu_bound : |(g : ℝ)| * |((u j : ℚ) : ℝ)| ≤
        |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
          Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) := by
      let vAy : Fin n → ℚ := cofactorVec hn (fun b => A.mulVec (yQ b))
      have hcomp := congr_fun hdual_eq j
      have hcompR : (g : ℝ) * (u j : ℝ) = (A.det : ℝ)⁻¹ * (vAy j : ℝ) := by
        have := congrArg (Rat.cast : ℚ → ℝ) hcomp
        simpa [vAy, Pi.smul_apply, smul_eq_mul] using this
      have hcofR : (vAy j : ℝ) =
          cofactorVec hn (fun b k => ((A.mulVec (yQ b) k : ℚ) : ℝ)) j := by
        simpa [vAy] using cofactorVec_map (Rat.castHom ℝ) hn (fun b => A.mulVec (yQ b)) j
      rw [← abs_mul, hcompR, abs_mul, abs_inv, hcofR]
      have habs := abs_cofactorVec_le hn (fun b k => ((A.mulVec (yQ b) k : ℚ) : ℝ))
        cInf q C hC_nonneg hAy_real j
      calc
        |(A.det : ℝ)|⁻¹ * |cofactorVec hn (fun b k => ((A.mulVec (yQ b) k : ℚ) : ℝ)) j|
          ≤ |(A.det : ℝ)|⁻¹ *
              ((Nat.factorial n : ℝ) * C ^ (n - 1) *
                Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr (abs_nonneg _))
        _ = |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
              Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) := by ring
    have hu_ge : (DA : ℝ)⁻¹ ≤ |((u j : ℚ) : ℝ)| :=
      abs_mulVec_int_ge_inv_commonDen B w j huj_ne
    have hg_inf : |(g : ℝ)| ≤
        (DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
          Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) := by
      have h1 : |(g : ℝ)| * (DA : ℝ)⁻¹ ≤ |(g : ℝ)| * |((u j : ℚ) : ℝ)| :=
        mul_le_mul_of_nonneg_left hu_ge (abs_nonneg _)
      have h2 := h1.trans hgu_bound
      have h3 := mul_le_mul_of_nonneg_left h2 hDA_pos.le
      have hlhs : (DA : ℝ) * (|(g : ℝ)| * (DA : ℝ)⁻¹) = |(g : ℝ)| := by
        field_simp
      rw [hlhs] at h3
      exact h3.trans_eq (by ring)
    -- Bound `|g|_2` from `i2 ∈ Sw`.
    have hg_2 : (padicNorm 2 (g : ℚ) : ℝ) ≤
        (Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) := by
      have hprod2 : (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) ≤
          C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) := by
        have hmul : (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) =
            (padicNorm 2 (cofactorVec hn yQ i2) : ℝ) := by
          have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i2
          simp only [Int.coe_castRingHom] at hmap
          change (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) =
            (padicNorm 2 (cofactorVec hn (fun b k => (y b k : ℚ)) i2) : ℝ)
          rw [← hmap, hgw i2, Int.cast_mul, padicNorm.mul, Rat.cast_mul]
        rw [hmul]
        exact padicNorm_cofactorVec_le 2 hn yQ c2 q C hC_nonneg hy_2 i2
      have hwi2_le_H : |(w i2 : ℝ)| ≤ (Hnat : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun i : Fin n => (w i).natAbs) (Finset.mem_univ i2)
      have hw2_ge : (Hnat : ℝ)⁻¹ ≤ (padicNorm 2 (w i2 : ℚ) : ℝ) := by
        have h1 := int_mul_padicNorm_ge_one 2 (w i2) hwi2_ne
        have h2 : 1 ≤ (Hnat : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_right hwi2_le_H (Rat.cast_nonneg.mpr (padicNorm.nonneg _)))
        rwa [inv_le_iff_one_le_mul₀' hH_pos]
      have h1 : (padicNorm 2 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹ ≤
          (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 2 (w i2 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hw2_ge (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hprod2) hH_pos.le
      have hlhs : (Hnat : ℝ) * ((padicNorm 2 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹) =
          (padicNorm 2 (g : ℚ) : ℝ) := by
        field_simp
      rw [hlhs] at h2
      exact h2.trans_eq (by ring)
    -- Bound `|g|_3` from `i3 ∈ Sw`.
    have hg_3 : (padicNorm 3 (g : ℚ) : ℝ) ≤
        (Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q) := by
      have hprod3 : (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) ≤
          C ^ (n - 1) * Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q) := by
        have hmul : (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) =
            (padicNorm 3 (cofactorVec hn yQ i3) : ℝ) := by
          have hmap := cofactorVec_map (Int.castRingHom ℚ) hn y i3
          simp only [Int.coe_castRingHom] at hmap
          change (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) =
            (padicNorm 3 (cofactorVec hn (fun b k => (y b k : ℚ)) i3) : ℝ)
          rw [← hmap, hgw i3, Int.cast_mul, padicNorm.mul, Rat.cast_mul]
        rw [hmul]
        exact padicNorm_cofactorVec_le 3 hn yQ c3 q C hC_nonneg hy_3 i3
      have hwi3_le_H : |(w i3 : ℝ)| ≤ (Hnat : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast Finset.le_sup (f := fun i : Fin n => (w i).natAbs) (Finset.mem_univ i3)
      have hw3_ge : (Hnat : ℝ)⁻¹ ≤ (padicNorm 3 (w i3 : ℚ) : ℝ) := by
        have h1 := int_mul_padicNorm_ge_one 3 (w i3) hwi3_ne
        have h2 : 1 ≤ (Hnat : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_right hwi3_le_H (Rat.cast_nonneg.mpr (padicNorm.nonneg _)))
        rwa [inv_le_iff_one_le_mul₀' hH_pos]
      have h1 : (padicNorm 3 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹ ≤
          (padicNorm 3 (g : ℚ) : ℝ) * (padicNorm 3 (w i3 : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hw3_ge (Rat.cast_nonneg.mpr (padicNorm.nonneg _))
      have h2 := mul_le_mul_of_nonneg_left (h1.trans hprod3) hH_pos.le
      have hlhs : (Hnat : ℝ) * ((padicNorm 3 (g : ℚ) : ℝ) * (Hnat : ℝ)⁻¹) =
          (padicNorm 3 (g : ℚ) : ℝ) := by
        field_simp
      rw [hlhs] at h2
      exact h2.trans_eq (by ring)
    -- Multiply all three bounds and apply `1 ≤ |g| * |g|_2 * |g|_3`.
    have hprod_ge :
        1 ≤ |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 3 (g : ℚ) : ℝ) :=
      int_prod_two_three_ge_one g hg_ne
    have hprod_le1 :
        |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) ≤
          ((DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
            Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) *
          ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q)) :=
      mul_le_mul hg_inf hg_2 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
    have hprod_le2 :
        |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) * (padicNorm 3 (g : ℚ) : ℝ) ≤
          (((DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
            Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) *
          ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q))) *
          ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q)) :=
      mul_le_mul hprod_le1 hg_3 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
    have hC_pow : C ^ (n - 1) * C ^ (n - 1) * C ^ (n - 1) = C ^ (3 * (n - 1)) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hexp_le :
        Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) *
        Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) *
        Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q) ≤ Real.exp (-(ρ / 2) * q) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlin :
          ((∑ l : Fin n, cInf l) - cInf j) * q +
          ((∑ l : Fin n, c2 l) - c2 i2) * q +
          ((∑ l : Fin n, c3 l) - c3 i3) * q =
          (-ρ - (cInf j + c2 i2 + c3 i3)) * q := by
        dsimp only [ρ]; ring
      rw [hlin]
      exact mul_le_mul_of_nonneg_right (by linarith) hq
    have hmain : 1 ≤ K0 * (Hnat : ℝ) ^ 2 * Real.exp (-(ρ / 2) * q) := by
      calc
        1 ≤ |(g : ℝ)| * (padicNorm 2 (g : ℚ) : ℝ) *
          (padicNorm 3 (g : ℚ) : ℝ) := hprod_ge
        _ ≤ (((DA : ℝ) * |(A.det : ℝ)|⁻¹ * (Nat.factorial n : ℝ) * C ^ (n - 1) *
              Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q)) *
            ((Hnat : ℝ) * C ^ (n - 1) * Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q))) *
            ((Hnat : ℝ) * C ^ (n - 1) *
              Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q)) := hprod_le2
        _ = K0 * (Hnat : ℝ) ^ 2 *
            (Real.exp (((∑ l : Fin n, cInf l) - cInf j) * q) *
             Real.exp (((∑ l : Fin n, c2 l) - c2 i2) * q) *
             Real.exp (((∑ l : Fin n, c3 l) - c3 i3) * q)) := by
            dsimp only [K0]
            rw [← hC_pow]
            ring
        _ ≤ K0 * (Hnat : ℝ) ^ 2 * Real.exp (-(ρ / 2) * q) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hlog := Real.log_le_log zero_lt_one hmain
    rw [Real.log_one, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul hK0_pos.ne' (pow_pos hH_pos 2).ne', Real.log_pow, Real.log_exp] at hlog
    have hK_ge : Real.log K0 / 2 ≤ K := by
      dsimp only [K]
      linarith [le_max_left (Real.log K0 / 2) (ρ * Qmax / 4)]
    push_cast at hlog
    linarith
  · -- Case 2: Bad support pattern `∀ j ∈ Su, i2, i3 ∈ Sw, cInf j + c2 i2 + c3 i3 < -ρ / 2`.
    push Not at hgood
    let V : Submodule ℚ (Fin n → ℚ) := supportPatternSubspace A Su Sw
    have hwQ_memV : wQ ∈ V := by
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · have hwi0 : w i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [wQ, hwi0]
      · by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hwQ_ne : wQ ≠ 0 := by
      intro h0
      apply hw_ne
      ext i
      exact Int.cast_eq_zero.mp (congr_fun h0 i)
    have hV_ge1 : 1 ≤ Module.finrank ℚ V := by
      have hspan_le : Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) ≤ V := by
        rw [Submodule.span_singleton_le_iff_mem]
        exact hwQ_memV
      have hfr := Submodule.finrank_mono hspan_le
      rwa [finrank_span_singleton hwQ_ne] at hfr
    by_cases hV1 : Module.finrank ℚ V = 1
    · -- `dim V = 1` -> `H = V^⊥ ∈ exceptionalHyperplanes n A`.
      left
      have hV_eq_span : Submodule.span ℚ ({wQ} : Set (Fin n → ℚ)) = V := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
        · rw [Submodule.span_singleton_le_iff_mem]
          exact hwQ_memV
        · rw [finrank_span_singleton hwQ_ne, hV1]
      have hH_le : Submodule.span ℚ (Set.range yQ) ≤ perpSubspace V := by
        rw [Submodule.span_le]
        rintro _ ⟨b, rfl⟩ z hz
        rw [← hV_eq_span, Submodule.mem_span_singleton] at hz
        rcases hz with ⟨c, rfl⟩
        have horth := congrArg (Int.cast : ℤ → ℚ) (hw_orth b)
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at horth
        calc
          ∑ i : Fin n, (c • wQ) i * yQ b i
            = c * ∑ i : Fin n, (w i : ℚ) * (y b i : ℚ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by simp [wQ, yQ, mul_assoc]
          _ = 0 := by rw [horth, mul_zero]
      have hperp_fr : Module.finrank ℚ (perpSubspace V) = n - 1 := by
        let ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
          { toFun := fun x => ∑ i : Fin n, wQ i * x i
            map_add' := fun x₁ x₂ => by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring }
        have hker_eq : LinearMap.ker ψ = perpSubspace V := by
          ext x
          simp only [LinearMap.mem_ker, ψ, LinearMap.coe_mk, AddHom.coe_mk]
          constructor
          · intro hx z hz
            rw [← hV_eq_span, Submodule.mem_span_singleton] at hz
            rcases hz with ⟨c, rfl⟩
            calc
              ∑ i : Fin n, (c • wQ) i * x i = c * ∑ i : Fin n, wQ i * x i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
              _ = 0 := by rw [hx, mul_zero]
          · intro hx
            exact hx wQ hwQ_memV
        have hψ_surj : Function.Surjective ψ := by
          have hex : ∃ i0 : Fin n, wQ i0 ≠ 0 := by
            by_contra h; push Not at h; exact hwQ_ne (funext h)
          obtain ⟨i0, hi0⟩ := hex
          intro t
          refine ⟨(t * (wQ i0)⁻¹) • Pi.single i0 1, ?_⟩
          simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i0]
          · simp only [Pi.single_eq_same, mul_one]
            field_simp [hi0]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ i0) h
        have hrk := LinearMap.finrank_range_add_finrank_ker ψ
        rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self,
          Module.finrank_fin_fun, hker_eq] at hrk
        omega
      have hH_fr : Module.finrank ℚ (Submodule.span ℚ (Set.range yQ)) = n - 1 := by
        rw [finrank_span_eq_card hy_li, Fintype.card_fin]
      have hH_eq : Submodule.span ℚ (Set.range yQ) = perpSubspace V :=
        Submodule.eq_of_le_of_finrank_eq hH_le (hH_fr.trans hperp_fr.symm)
      rw [hH_eq]
      unfold exceptionalHyperplanes
      exact Finset.mem_image.mpr
        ⟨(Su, Sw), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV1⟩, rfl⟩
    · -- `dim V ≥ 2`: either `q ≤ pairBound (Su, Sw)` (height bound holds trivially) or
      -- `q > pairBound (Su, Sw)` (contradicts `dim (orthSubspace yQ) = 1`).
      have hV2 : 2 ≤ Module.finrank ℚ V := by omega
      by_cases hq_le : q ≤ pairBound (Su, Sw)
      · right
        have hpb_le : pairBound (Su, Sw) ≤ Qmax :=
          Finset.single_le_sum (fun p _ => hpairBound_nonneg p) (Finset.mem_univ (Su, Sw))
        have hK_ge : ρ * Qmax / 4 + 1 ≤ K := by
          dsimp only [K]
          linarith [le_max_right (Real.log K0 / 2) (ρ * Qmax / 4)]
        have hqQ : ρ * q / 4 ≤ ρ * Qmax / 4 := by
          have : ρ * q ≤ ρ * Qmax := mul_le_mul_of_nonneg_left (hq_le.trans hpb_le) hρ.le
          linarith
        linarith
      · -- `q > pairBound (Su, Sw)`: derive contradiction!
        exfalso
        push Not at hq_le
        let hex := exists_two_linIndep_int_of_two_le_finrank hV2
        let z1 := Classical.choose hex
        let z2 := Classical.choose (Classical.choose_spec hex)
        have hz_spec := Classical.choose_spec (Classical.choose_spec hex)
        have hz1_mem : (fun i => (z1 i : ℚ)) ∈ V := hz_spec.1
        have hz2_mem : (fun i => (z2 i : ℚ)) ∈ V := hz_spec.2.1
        have hz_li := hz_spec.2.2
        let L1 : ℝ := ∑ j ∈ Su, |((B.mulVec (fun i => (z1 i : ℚ)) j : ℚ) : ℝ)|
        let L2 : ℝ := ∑ j ∈ Su, |((B.mulVec (fun i => (z2 i : ℚ)) j : ℚ) : ℝ)|
        have hpb_eq : pairBound (Su, Sw) = (2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2) := by
          dsimp only [pairBound]
          rw [dif_pos hV2]
        have hq_gt : (2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2) < q := hpb_eq ▸ hq_le
        have hq_pos : 0 < q := lt_of_le_of_lt (hpairBound_nonneg (Su, Sw)) hq_le
        -- Maxima over nonempty `Su`, `Sw`.
        obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ := Finset.exists_max_image Su cInf hSu_ne
        obtain ⟨i2max, hi2max_mem, hi2max_ge⟩ := Finset.exists_max_image Sw c2 hSw_ne
        obtain ⟨i3max, hi3max_mem, hi3max_ge⟩ := Finset.exists_max_image Sw c3 hSw_ne
        have hM_lt : cInf jmax + c2 i2max + c3 i3max < -(ρ / 2) :=
          hgood jmax hjmax_mem i2max hi2max_mem i3max hi3max_mem
        -- Show any `z ∈ V ∩ ℤ^n` with `L(z) ≤ max L1 L2` is orthogonal to every `y b`.
        have horth_of_V : ∀ z : Fin n → ℤ,
            (fun i => (z i : ℚ)) ∈ V →
            (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) ≤ max L1 L2 →
            (fun i => (z i : ℚ)) ∈ orthSubspace yQ := by
          intro z hzV hLz
          rw [mem_orthSubspace_iff]
          intro b
          let Z : ℤ := ∑ i : Fin n, z i * y b i
          suffices hZ0 : Z = 0 by
            have := congrArg (Int.cast : ℤ → ℚ) hZ0
            simpa [Z, yQ] using this
          by_contra hZ_ne
          have hZ_ge1 :
              1 ≤ |(Z : ℝ)| * (padicNorm 2 (Z : ℚ) : ℝ) * (padicNorm 3 (Z : ℚ) : ℝ) :=
            int_prod_two_three_ge_one Z hZ_ne
          -- Archimedean bound on `Z = ∑ j ∈ Su, (B *ᵥ z)_j * (A *ᵥ y_b)_j`.
          have hZ_dual : (Z : ℚ) =
              ∑ j ∈ Su, B.mulVec (fun i => (z i : ℚ)) j * A.mulVec (yQ b) j := by
            have hfull : (Z : ℚ) =
                ∑ j : Fin n, B.mulVec (fun i => (z i : ℚ)) j * A.mulVec (yQ b) j := by
              have hz_eq : (fun i => (z i : ℚ)) =
                  A.transpose.mulVec (B.mulVec (fun i => (z i : ℚ))) := by
                rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
              calc
                (Z : ℚ) = ∑ i : Fin n, (z i : ℚ) * yQ b i := by simp [Z, yQ]
                _ = ∑ i : Fin n,
                      A.transpose.mulVec (B.mulVec (fun k => (z k : ℚ))) i * yQ b i := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [congr_fun hz_eq i]
                _ = ∑ i : Fin n, ∑ j : Fin n,
                      (A j i * B.mulVec (fun k => (z k : ℚ)) j) * yQ b i := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
                _ = ∑ j : Fin n, B.mulVec (fun k => (z k : ℚ)) j *
                      ∑ i : Fin n, A j i * yQ b i := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun j _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ => by ring
                _ = ∑ j : Fin n, B.mulVec (fun i => (z i : ℚ)) j * A.mulVec (yQ b) j := by
                    simp [Matrix.mulVec, dotProduct]
            rw [hfull]
            symm
            refine Finset.sum_subset (Finset.subset_univ Su) fun j _ hj => ?_
            have h0 : B.mulVec (fun i => (z i : ℚ)) j = 0 := hzV.2 j hj
            simp [h0]
          have hZ_inf : |(Z : ℝ)| ≤
              (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                (C * Real.exp (cInf jmax * q)) := by
            have hZR : (Z : ℝ) = ∑ j ∈ Su,
                ((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ) *
                  (∑ k : Fin n, (A j k : ℝ) * (y b k : ℝ)) := by
              have := congrArg (Rat.cast : ℚ → ℝ) hZ_dual
              simpa [Matrix.mulVec, dotProduct, yQ] using this
            rw [hZR, Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (hy_inf b j).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_right (hjmax_ge j hj) hq)) hC_nonneg)
          -- `2`-adic bound on `Z = ∑ i ∈ Sw, z_i * y_{b,i}`.
          have hZ_Sw : (Z : ℚ) = ∑ i ∈ Sw, (z i : ℚ) * (y b i : ℚ) := by
            simp only [Z, Int.cast_sum, Int.cast_mul]
            symm
            refine Finset.sum_subset (Finset.subset_univ Sw) fun i _ hi => ?_
            have h0 : (z i : ℚ) = 0 := hzV.1 i hi
            simp [h0]
          have hZ_2 : (padicNorm 2 (Z : ℚ) : ℝ) ≤ C * Real.exp (c2 i2max * q) := by
            rw [hZ_Sw]
            refine padicNorm_finset_sum_le 2 Sw _ _ (by positivity) fun i hi => ?_
            rw [padicNorm.mul, Rat.cast_mul]
            have hzi : (padicNorm 2 (z i : ℚ) : ℝ) ≤ 1 := by
              exact_mod_cast padicNorm.of_int (p := 2) (z i)
            have hyi : (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i2max * q) :=
              (hy_2 b i).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hi2max_ge i hi) hq)) hC_nonneg)
            calc
              (padicNorm 2 (z i : ℚ) : ℝ) * (padicNorm 2 (y b i : ℚ) : ℝ)
                ≤ 1 * (C * Real.exp (c2 i2max * q)) :=
                  mul_le_mul hzi hyi (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) zero_le_one
              _ = C * Real.exp (c2 i2max * q) := one_mul _
          -- `3`-adic bound on `Z = ∑ i ∈ Sw, z_i * y_{b,i}`.
          have hZ_3 : (padicNorm 3 (Z : ℚ) : ℝ) ≤ C * Real.exp (c3 i3max * q) := by
            rw [hZ_Sw]
            refine padicNorm_finset_sum_le 3 Sw _ _ (by positivity) fun i hi => ?_
            rw [padicNorm.mul, Rat.cast_mul]
            have hzi : (padicNorm 3 (z i : ℚ) : ℝ) ≤ 1 := by
              exact_mod_cast padicNorm.of_int (p := 3) (z i)
            have hyi : (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i3max * q) :=
              (hy_3 b i).trans (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hi3max_ge i hi) hq)) hC_nonneg)
            calc
              (padicNorm 3 (z i : ℚ) : ℝ) * (padicNorm 3 (y b i : ℚ) : ℝ)
                ≤ 1 * (C * Real.exp (c3 i3max * q)) :=
                  mul_le_mul hzi hyi (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) zero_le_one
              _ = C * Real.exp (c3 i3max * q) := one_mul _
          -- Multiply all three and derive `< 1`.
          have hL_nonneg :
              0 ≤ ∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)| :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hprod1 :
              |(Z : ℝ)| * (padicNorm 2 (Z : ℚ) : ℝ) ≤
                ((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q)) :=
            mul_le_mul hZ_inf hZ_2 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
          have hprod2 :
              |(Z : ℝ)| * (padicNorm 2 (Z : ℚ) : ℝ) * (padicNorm 3 (Z : ℚ) : ℝ) ≤
                (((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q))) *
                  (C * Real.exp (c3 i3max * q)) :=
            mul_le_mul hprod1 hZ_3 (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) (by positivity)
          have hstrict :
              (((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q))) *
                (C * Real.exp (c3 i3max * q)) < 1 := by
            have hsimp :
                (((∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  (C * Real.exp (cInf jmax * q))) * (C * Real.exp (c2 i2max * q))) *
                  (C * Real.exp (c3 i3max * q)) =
                C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q) := by
              rw [add_mul, add_mul, Real.exp_add, Real.exp_add]
              ring
            rw [hsimp]
            have hcoef_lt :
                C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) <
                  1 + C ^ 3 * max L1 L2 := by
              have : C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) ≤
                  C ^ 3 * max L1 L2 := mul_le_mul_of_nonneg_left hLz (pow_nonneg hC_nonneg 3)
              linarith
            have h1pos : 0 < 1 + C ^ 3 * max L1 L2 := by
              have : 0 ≤ max L1 L2 :=
                le_max_of_le_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              linarith [mul_nonneg (pow_nonneg hC_nonneg 3) this]
            have hexp_bound : Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q) ≤
                Real.exp (-(ρ / 2) * q) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM_lt.le hq)
            have hlog_eq : 1 + C ^ 3 * max L1 L2 =
                Real.exp (Real.log (1 + C ^ 3 * max L1 L2)) :=
              (Real.exp_log h1pos).symm
            have hlog_lt : Real.log (1 + C ^ 3 * max L1 L2) < (ρ / 2) * q := by
              have hmul := mul_lt_mul_of_pos_left hq_gt (half_pos hρ)
              have hlhs : (ρ / 2) * ((2 / ρ) * Real.log (1 + C ^ 3 * max L1 L2)) =
                  Real.log (1 + C ^ 3 * max L1 L2) := by
                field_simp
              rwa [hlhs] at hmul
            calc
              C ^ 3 * (∑ j ∈ Su, |((B.mulVec (fun i => (z i : ℚ)) j : ℚ) : ℝ)|) *
                  Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q)
                < (1 + C ^ 3 * max L1 L2) *
                    Real.exp ((cInf jmax + c2 i2max + c3 i3max) * q) :=
                  mul_lt_mul_of_pos_right hcoef_lt (Real.exp_pos _)
              _ ≤ (1 + C ^ 3 * max L1 L2) * Real.exp (-(ρ / 2) * q) :=
                  mul_le_mul_of_nonneg_left hexp_bound h1pos.le
              _ = Real.exp (Real.log (1 + C ^ 3 * max L1 L2) - (ρ / 2) * q) := by
                  conv_lhs => rw [hlog_eq]
                  rw [← Real.exp_add]
                  congr 1; ring
              _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
              _ = 1 := Real.exp_zero
          linarith
        have hz1_orth : (fun i => (z1 i : ℚ)) ∈ orthSubspace yQ :=
          horth_of_V z1 hz1_mem (le_max_left L1 L2)
        have hz2_orth : (fun i => (z2 i : ℚ)) ∈ orthSubspace yQ :=
          horth_of_V z2 hz2_mem (le_max_right L1 L2)
        let f : Fin 2 → (Fin n → ℚ) := fun r =>
          if r.val = 0 then (fun i => (z1 i : ℚ)) else (fun i => (z2 i : ℚ))
        have hspan_le : Submodule.span ℚ (Set.range f) ≤ orthSubspace yQ := by
          rw [Submodule.span_le]
          rintro _ ⟨r, rfl⟩
          fin_cases r
          · simpa [f] using hz1_orth
          · simpa [f] using hz2_orth
        have hfr_le := Submodule.finrank_mono hspan_le
        rw [finrank_span_eq_card hz_li, Fintype.card_fin, finrank_orthSubspace_eq_one hn hy_li]
          at hfr_le
        omega

/-- Existential-normal corollary of `three_place_height_dichotomy`: either `H` lies in the
finite exceptional family `exceptionalHyperplanes n A`, or there exists a primitive integer
normal vector `w` to `H` with `log max_i |w_i| ≥ ρ * q / 4 - K`. -/
theorem three_place_height_dichotomy_exists_normal {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C) :
    let ρ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
    ∃ K : ℝ, 0 < K ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈
            exceptionalHyperplanes n A ∨
          ∃ w : Fin n → ℤ,
            Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
            (∀ b, ∑ i, w i * y b i = 0) ∧
            ρ * q / 4 - K ≤
              Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ) := by
  obtain ⟨K, hK, hdich⟩ := three_place_height_dichotomy hn A hA cInf c2 c3 hc2 hc3 hsum hC
  refine ⟨K, hK, fun q hq y hy_li hy_inf hy_2 hy_3 => ?_⟩
  obtain ⟨w, hw_prim, hw_orth⟩ := exists_primitive_normal_of_linearIndependent hn hy_li
  rcases hdich q hq y hy_li hy_inf hy_2 hy_3 w hw_prim hw_orth with hE | hH
  · exact Or.inl hE
  · exact Or.inr ⟨w, hw_prim, hw_orth, hH⟩

end SupportPatternDichotomy

end Erdos1062
end PortedDichotomy


section PortedSubspaceHelpers
namespace Erdos1062

private lemma padicNorm_zpow_prime (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicNorm p ((p : ℚ) ^ k) = (p : ℚ) ^ (-k) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpk : (p : ℚ) ^ k ≠ 0 := zpow_ne_zero k hp0
  rw [padicNorm.eq_zpow_of_nonzero hpk, padicValRat.zpow (p : ℚ)]
  simp [padicValRat.self (Fact.out : p.Prime).one_lt]

/-- For a nonzero integer `z`, `|z| * |z|_2 * |z|_3 ≥ 1`. (Step 5 elementary inequality.) -/
theorem int_three_place_prod_ge_one (z : ℤ) (hz : z ≠ 0) :
    1 ≤ |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) * (padicNorm 3 (z : ℚ) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hz_nat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  set a : ℕ := padicValNat 2 z.natAbs
  set b : ℕ := padicValNat 3 z.natAbs
  have ha : 2 ^ a ∣ z.natAbs := pow_padicValNat_dvd
  have hb : 3 ^ b ∣ z.natAbs := pow_padicValNat_dvd
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    Nat.Coprime.pow a b (by decide : Nat.Coprime 2 3)
  have hab : 2 ^ a * 3 ^ b ∣ z.natAbs := hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hle : (2 ^ a * 3 ^ b : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hz_nat) hab
  have h2 : (padicNorm 2 (z : ℚ) : ℝ) = (2 : ℝ) ^ (-(a : ℤ)) := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int]
    dsimp [a, padicValInt]
    push_cast; rfl
  have h3 : (padicNorm 3 (z : ℚ) : ℝ) = (3 : ℝ) ^ (-(b : ℤ)) := by
    have hq : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hz
    rw [padicNorm.eq_zpow_of_nonzero hq, padicValRat.of_int]
    dsimp [b, padicValInt]
    push_cast; rfl
  have hz_abs : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h2, h3, hz_abs]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ b := by positivity
  have hzpow2 : (2 : ℝ) ^ (-(a : ℤ)) = ((2 : ℝ) ^ a)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hzpow3 : (3 : ℝ) ^ (-(b : ℤ)) = ((3 : ℝ) ^ b)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hzpow2, hzpow3, mul_assoc, ← mul_inv, ← div_eq_mul_inv, one_le_div (mul_pos h2pos h3pos)]
  exact hle

end Erdos1062
end PortedSubspaceHelpers

section PortedRothHelpers
namespace Erdos1062
open scoped BigOperators
section HeightAndNorm

/-- Logarithmic height `h(β) = log max(|a|, b)` for `β = a / b ∈ ℚ` in lowest terms
(`gcd(|a|, b) = 1`, `b > 0`). -/
noncomputable def ratLogHeight (β : ℚ) : ℝ :=
  Real.log (max β.num.natAbs β.den : ℝ)

lemma ratLogHeight_nonneg (β : ℚ) : 0 ≤ ratLogHeight β := by
  unfold ratLogHeight
  apply Real.log_nonneg
  have hden : (1 : ℝ) ≤ (β.den : ℝ) := by exact_mod_cast β.pos
  exact hden.trans (by exact_mod_cast le_max_right β.num.natAbs β.den)

lemma ratLogHeight_eq_of_coprime (a : ℤ) (b : ℕ) (hb : 0 < b) (hcop : a.natAbs.Coprime b) :
    ratLogHeight ((a : ℚ) / b) = Real.log (max a.natAbs b : ℝ) := by
  set q : ℚ := (a : ℚ) / b
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hq : q * b = a := div_mul_cancel₀ (a : ℚ) hb0
  have hnum_eq : (q.num : ℤ) * b = a * q.den := by
    have hmul := Rat.mul_den_eq_num (q := q)
    have hq' : (q.num : ℚ) * b = a * q.den := by
      calc (q.num : ℚ) * b = (q * q.den) * b := by rw [hmul]
        _ = (q * b) * q.den := by ring
        _ = a * q.den := by rw [hq]
    exact_mod_cast hq'
  have hnat : q.num.natAbs * b = a.natAbs * q.den := by
    have h := congrArg Int.natAbs hnum_eq
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hdvd1 : b ∣ q.den :=
    hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith [hnat]⟩
  have hdvd2 : q.den ∣ b :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith [hnat]⟩
  have hden : q.den = b := Nat.dvd_antisymm hdvd2 hdvd1
  have hnum : q.num.natAbs = a.natAbs := by
    rw [hden] at hnat
    exact Nat.eq_of_mul_eq_mul_right hb hnat
  unfold ratLogHeight
  rw [hnum, hden]

/-- The `ℓ₁`-norm `‖P‖₁ = ∑ α, |c_α|` of an integer multivariate polynomial. -/
def polyL1Norm {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ α ∈ P.support, (P.coeff α).natAbs

@[simp]
lemma polyL1Norm_zero {σ : Type*} : polyL1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [polyL1Norm]

lemma polyL1Norm_eq_sum_of_support_subset {σ : Type*} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    polyL1Norm P = ∑ α ∈ s, (P.coeff α).natAbs := by
  unfold polyL1Norm
  apply Finset.sum_subset hs
  intro α _ hα
  simp [MvPolynomial.notMem_support_iff.mp hα]

lemma polyL1Norm_eq_zero_iff {σ : Type*} (P : MvPolynomial σ ℤ) :
    polyL1Norm P = 0 ↔ P = 0 := by
  constructor
  · intro h
    ext α
    by_contra hα
    have hmem : α ∈ P.support := MvPolynomial.mem_support_iff.mpr hα
    have hpos : 0 < (P.coeff α).natAbs := Int.natAbs_pos.mpr hα
    have hle : (P.coeff α).natAbs ≤ polyL1Norm P := by
      unfold polyL1Norm
      exact Finset.single_le_sum (f := fun α => (P.coeff α).natAbs)
        (fun _ _ => Nat.zero_le _) hmem
    omega
  · rintro rfl; simp

lemma polyL1Norm_pos_of_ne_zero {σ : Type*} {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    0 < polyL1Norm P :=
  Nat.pos_of_ne_zero (mt (polyL1Norm_eq_zero_iff P).mp hP)

lemma one_le_polyL1Norm_of_ne_zero {σ : Type*} {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    1 ≤ polyL1Norm P :=
  polyL1Norm_pos_of_ne_zero hP

lemma natAbs_coeff_le_polyL1Norm {σ : Type*} (P : MvPolynomial σ ℤ) (α : σ →₀ ℕ) :
    (P.coeff α).natAbs ≤ polyL1Norm P := by
  by_cases hα : α ∈ P.support
  · unfold polyL1Norm
    exact Finset.single_le_sum (f := fun α => (P.coeff α).natAbs)
      (fun _ _ => Nat.zero_le _) hα
  · simp [MvPolynomial.notMem_support_iff.mp hα]

lemma polyL1Norm_add_le {σ : Type*} (P Q : MvPolynomial σ ℤ) :
    polyL1Norm (P + Q) ≤ polyL1Norm P + polyL1Norm Q := by
  classical
  have hPQ : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [polyL1Norm_eq_sum_of_support_subset (P + Q) hPQ,
    polyL1Norm_eq_sum_of_support_subset P Finset.subset_union_left,
    polyL1Norm_eq_sum_of_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

@[simp]
lemma polyL1Norm_neg {σ : Type*} (P : MvPolynomial σ ℤ) :
    polyL1Norm (-P) = polyL1Norm P := by
  simp [polyL1Norm, MvPolynomial.support_neg]

@[simp]
lemma polyL1Norm_smul {σ : Type*} (c : ℤ) (P : MvPolynomial σ ℤ) :
    polyL1Norm (c • P) = c.natAbs * polyL1Norm P := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  have hsup : (c • P).support ⊆ P.support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    intro h0
    apply hα
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, h0, mul_zero]
  rw [polyL1Norm_eq_sum_of_support_subset (c • P) hsup, polyL1Norm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]

@[simp]
lemma polyL1Norm_monomial {σ : Type*} (α : σ →₀ ℕ) (c : ℤ) :
    polyL1Norm (MvPolynomial.monomial α c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · rw [polyL1Norm, MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

lemma polyL1Norm_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polyL1Norm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, polyL1Norm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

end HeightAndNorm
section HasseDeriv

/-- Multivariate Hasse derivative `∂^[j] P` on `MvPolynomial σ R`, mapping
`∑ α, c_α X^α` to `∑ α, c_α * (∏ i, choose (α i) (j i)) * X^(α - j)`. -/
noncomputable def mvHasseDeriv {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ α ∈ p.support,
    MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm j)
      (p.coeff α * ∏ i : σ, ((α i).choose (j i) : R))

lemma coeff_mvHasseDeriv {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (mvHasseDeriv j p).coeff γ =
      p.coeff (γ + Finsupp.equivFunOnFinite.symm j) *
        ∏ i : σ, ((γ i + j i).choose (j i) : R) := by
  classical
  set j' : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm j
  have hj' : ∀ i, j' i = j i := fun i => rfl
  rw [mvHasseDeriv, MvPolynomial.coeff_sum]
  by_cases hmem : γ + j' ∈ p.support
  · rw [Finset.sum_eq_single (γ + j')]
    · rw [MvPolynomial.coeff_monomial, if_pos (add_tsub_cancel_right γ j')]
      simp [hj']
    · intro α hα hne
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hsub
      · by_cases hle : j' ≤ α
        · exfalso; apply hne
          rw [← hsub, tsub_add_cancel_of_le hle]
        · rw [Finsupp.le_def] at hle
          push Not at hle
          rcases hle with ⟨i, hi⟩
          have h0 : ((α i).choose (j i) : R) = 0 := by
            rw [Nat.choose_eq_zero_of_lt (by simpa [hj'] using hi), Nat.cast_zero]
          have hprod0 : (∏ k : σ, ((α k).choose (j k) : R)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) h0
          simp [hprod0]
      · rfl
    · intro habs; exact absurd hmem habs
  · have hzero : p.coeff (γ + j') = 0 := MvPolynomial.notMem_support_iff.mp hmem
    rw [hzero, zero_mul]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with hsub
    · by_cases hle : j' ≤ α
      · exfalso; apply hmem
        have : α = γ + j' := by rw [← hsub, tsub_add_cancel_of_le hle]
        rwa [← this]
      · rw [Finsupp.le_def] at hle
        push Not at hle
        rcases hle with ⟨i, hi⟩
        have h0 : ((α i).choose (j i) : R) = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by simpa [hj'] using hi), Nat.cast_zero]
        have hprod0 : (∏ k : σ, ((α k).choose (j k) : R)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        simp [hprod0]
    · rfl

@[simp]
lemma mvHasseDeriv_zero {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ R) : mvHasseDeriv (0 : σ → ℕ) p = p := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : σ → ℕ) = 0 := by ext i; rfl
  ext γ
  simp [coeff_mvHasseDeriv, h0]

@[simp]
lemma mvHasseDeriv_add {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p q : MvPolynomial σ R) :
    mvHasseDeriv j (p + q) = mvHasseDeriv j p + mvHasseDeriv j q := by
  ext γ
  simp [coeff_mvHasseDeriv, add_mul]

@[simp]
lemma mvHasseDeriv_smul {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (c : R) (p : MvPolynomial σ R) :
    mvHasseDeriv j (c • p) = c • mvHasseDeriv j p := by
  ext γ
  simp [coeff_mvHasseDeriv, mul_assoc]

@[simp]
lemma mvHasseDeriv_neg {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (p : MvPolynomial σ R) :
    mvHasseDeriv j (-p) = -mvHasseDeriv j p := by
  ext γ
  simp [coeff_mvHasseDeriv]

lemma mvHasseDeriv_sum {R : Type*} [CommSemiring R] {σ ι : Type*} [Fintype σ]
    (j : σ → ℕ) (s : Finset ι) (f : ι → MvPolynomial σ R) :
    mvHasseDeriv j (∑ x ∈ s, f x) = ∑ x ∈ s, mvHasseDeriv j (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext γ; simp [coeff_mvHasseDeriv]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mvHasseDeriv_add, ih]

lemma mvHasseDeriv_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    {σ : Type*} [Fintype σ] (f : R →+* S) (j : σ → ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.map f (mvHasseDeriv j p) = mvHasseDeriv j (MvPolynomial.map f p) := by
  ext γ
  simp [coeff_mvHasseDeriv, MvPolynomial.coeff_map]

lemma mvHasseDeriv_monomial {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (α : σ →₀ ℕ) (c : R) :
    mvHasseDeriv j (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm j)
        (c * ∏ i : σ, ((α i).choose (j i) : R)) := by
  classical
  ext γ
  rw [coeff_mvHasseDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · subst h1
    simp
  · exfalso; apply h2
    rw [h1, add_tsub_cancel_right]
  · by_cases hle : Finsupp.equivFunOnFinite.symm j ≤ α
    · exfalso; apply h1
      rw [← h2, tsub_add_cancel_of_le hle]
    · rw [Finsupp.le_def] at hle
      push Not at hle
      rcases hle with ⟨i, hi⟩
      have hi' : α i < j i := hi
      have h0 : ((α i).choose (j i) : R) = 0 := by
        rw [Nat.choose_eq_zero_of_lt hi', Nat.cast_zero]
      have hprod0 : (∏ k : σ, ((α k).choose (j k) : R)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp [hprod0]
  · simp
lemma prod_sum_eq_sum_piFinset {R : Type*} [CommSemiring R] {σ τ : Type*}
    [Fintype σ] [DecidableEq σ] [DecidableEq τ]
    (t : σ → Finset τ) (f : σ → τ → R) :
    (∏ i : σ, ∑ x ∈ t i, f i x) =
      ∑ g ∈ Fintype.piFinset t, ∏ i : σ, f i (g i) := by
  classical
  have h1 : (∏ i : σ, ∑ x ∈ t i, f i x) = ∏ i : σ, ∑ x : t i, f i x.1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (Finset.sum_coe_sort (t i) (f i)).symm
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun g _ i => (g i).1) ?_ ?_ ?_ ?_
  · intro g _
    rw [Fintype.mem_piFinset]
    intro i; exact (g i).2
  · intro g₁ _ g₂ _ h
    ext i
    exact congrFun h i
  · intro g hg
    rw [Fintype.mem_piFinset] at hg
    exact ⟨fun i => ⟨g i, hg i⟩, Finset.mem_univ _, rfl⟩
  · intro g _; rfl
end HasseDeriv
lemma mvHasseDeriv_C_mul {R : Type*} [CommSemiring R] {σ : Type*} [Fintype σ]
    (j : σ → ℕ) (c : R) (p : MvPolynomial σ R) :
    mvHasseDeriv j (MvPolynomial.C c * p) = MvPolynomial.C c * mvHasseDeriv j p := by
  rw [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul, MvPolynomial.smul_eq_C_mul]
end Erdos1062
end PortedRothHelpers

section PortedAuxPoly


/-
# Siegel's Lemma and Balanced Auxiliary Polynomial for Erdős 1062

This file formalizes Step (7) of Theorem 7.1 in Kruer–Kohlmeyer:
1. **Siegel's Lemma** (`siegel_lemma_int`, `siegel_lemma_l1`): existence of a nonzero integer
   solution `t : Fin N → ℤ` to an underdetermined integer linear system `A *ᵥ t = 0` (`M < N`)
   with controlled `ℓ_∞` and `ℓ_1` norms, via Mathlib's
   `Int.Matrix.exists_ne_zero_int_vec_norm_le`.
2. **Exact First/Second-Moment & Tail Count of Monomials** (`monoBlock`, `multiMono`,
   `sum_monoBlock_centered_eq_zero`, `sum_multiMono_sq_le`, `multiMono_tail_card_le`):
   concentration of weighted coordinate sums `∑ h, c h * (α h (i h) / r h - 1 / d)` over
   multihomogeneous monomials of multidegree `(r₁, ..., rₘ)` in `m` blocks of `d` variables.
3. **Balanced Auxiliary Polynomial Existence** (`exists_balanced_monomial_subset`,
   `exists_balanced_aux_poly`, `exists_three_place_balanced_aux_poly`): existence of a nonzero
   integer multihomogeneous polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` supported only on
   balanced monomials (including at the three places `{∞, 2, 3}`), vanishing on linear
   constraints, with controlled `ℓ_1`-norm.
-/



namespace Erdos1062

open scoped BigOperators

section SiegelsLemma

open scoped Matrix.Norms.Elementwise

/-- **Siegel's Lemma** for `M < N` integer linear equations in `N` unknowns:
there exists a nonzero integer vector `t : Fin N → ℤ` with `A.mulVec t = 0` and entrywise bound
`|(t j : ℝ)| ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M))`. -/
theorem siegel_lemma_int {M N : ℕ} (hMN : M < N) (A : Matrix (Fin M) (Fin N) ℤ) :
    ∃ t : Fin N → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      ∀ j : Fin N,
        |(t j : ℝ)| ≤ ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := by
  by_cases hM : M = 0
  · subst hM
    refine ⟨fun j => if j = ⟨0, hMN⟩ then 1 else 0, ?_, ?_, ?_⟩
    · intro h
      have h0 := congr_fun h ⟨0, hMN⟩
      simp at h0
    · ext i
      exact Fin.elim0 i
    · intro j
      simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
      split_ifs <;> norm_num
  · have hMpos : 0 < Fintype.card (Fin M) := by simpa using Nat.pos_of_ne_zero hM
    have hMNcard : Fintype.card (Fin M) < Fintype.card (Fin N) := by simpa using hMN
    obtain ⟨t, ht0, hAt, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hMNcard hMpos
    refine ⟨t, ht0, hAt, fun j => ?_⟩
    have hle : ‖t j‖ ≤ ‖t‖ := by
      have := Matrix.norm_entry_le_entrywise_sup_norm (Matrix.replicateCol Unit t)
        (i := j) (j := ())
      rw [Matrix.norm_replicateCol] at this
      exact this
    have htj : |(t j : ℝ)| = ‖t j‖ := by simp [Int.norm_eq_abs]
    rw [htj]
    exact le_trans hle (by simpa using hnorm)

/-- `ℓ₁`-norm version of Siegel's Lemma: the solution `t` satisfies
`∑ j, |(t j : ℝ)| ≤ N * ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M))`. -/
theorem siegel_lemma_l1 {M N : ℕ} (hMN : M < N) (A : Matrix (Fin M) (Fin N) ℤ) :
    ∃ t : Fin N → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧
      (∑ j : Fin N, |(t j : ℝ)|) ≤
        (N : ℝ) * ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := by
  obtain ⟨t, ht0, hAt, hbound⟩ := siegel_lemma_int hMN A
  refine ⟨t, ht0, hAt, ?_⟩
  calc
    (∑ j : Fin N, |(t j : ℝ)|)
      ≤ ∑ _j : Fin N, ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) :=
        Finset.sum_le_sum fun j _ => hbound j
    _ = (N : ℝ) * ((N : ℝ) * max 1 ‖A‖) ^ ((M : ℝ) / ((N : ℝ) - M)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

end SiegelsLemma

section MonomialMoments

/-- The `Finset` of exponent tuples `α : Fin d → ℕ` of total degree `r` in `d` variables. -/
def monoBlock (d r : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (r + 1)).filter
    fun α => ∑ i : Fin d, α i = r

lemma mem_monoBlock {d r : ℕ} {α : Fin d → ℕ} :
    α ∈ monoBlock d r ↔ ∑ i : Fin d, α i = r := by
  simp only [monoBlock, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨fun i => ?_, hsum⟩
    have hle : α i ≤ ∑ j : Fin d, α j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

lemma monoBlock_nonempty {d r : ℕ} (hd : 0 < d) : (monoBlock d r).Nonempty := by
  refine ⟨fun i => if i = ⟨0, hd⟩ then r else 0, ?_⟩
  rw [mem_monoBlock]
  simp [Finset.sum_ite_eq']

lemma monoBlock_card_pos {d r : ℕ} (hd : 0 < d) : 0 < (monoBlock d r).card :=
  Finset.Nonempty.card_pos (monoBlock_nonempty hd)

lemma sum_monoBlock_coord_eq {d r : ℕ} (i j : Fin d) :
    (∑ α ∈ monoBlock d r, α i) = ∑ α ∈ monoBlock d r, α j := by
  let σ : Equiv.Perm (Fin d) := Equiv.swap i j
  let e : (Fin d → ℕ) ≃ (Fin d → ℕ) :=
    { toFun := fun α => α ∘ σ
      invFun := fun α => α ∘ σ
      left_inv := fun α => by ext k; simp [σ]
      right_inv := fun α => by ext k; simp [σ] }
  refine Finset.sum_bij (fun α _ => e α) ?_ ?_ ?_ ?_
  · intro α hα
    rw [mem_monoBlock] at hα ⊢
    calc
      ∑ k : Fin d, α (σ k) = ∑ k : Fin d, α k :=
        Equiv.sum_comp σ α
      _ = r := hα
  · intro α₁ _ α₂ _ h
    exact e.injective h
  · intro β hβ
    refine ⟨e.symm β, ?_, e.apply_symm_apply β⟩
    rw [mem_monoBlock] at hβ ⊢
    change ∑ k : Fin d, β (σ k) = r
    calc
      ∑ k : Fin d, β (σ k) = ∑ k : Fin d, β k := Equiv.sum_comp σ β
      _ = r := hβ
  · intro α _
    simp [e, σ]

lemma mul_sum_monoBlock_coord {d r : ℕ} (i : Fin d) :
    d * (∑ α ∈ monoBlock d r, α i) = r * (monoBlock d r).card := by
  calc
    d * (∑ α ∈ monoBlock d r, α i)
      = ∑ _j : Fin d, ∑ α ∈ monoBlock d r, α i := by simp [Finset.sum_const]
    _ = ∑ j : Fin d, ∑ α ∈ monoBlock d r, α j :=
        Finset.sum_congr rfl fun j _ => sum_monoBlock_coord_eq i j
    _ = ∑ α ∈ monoBlock d r, ∑ j : Fin d, α j := Finset.sum_comm
    _ = ∑ _α ∈ monoBlock d r, r :=
        Finset.sum_congr rfl fun α hα => (mem_monoBlock.mp hα)
    _ = r * (monoBlock d r).card := by simp [Finset.sum_const, mul_comm]

/-- Exact first moment on a single block:
`∑ α ∈ monoBlock d r, ((α i : ℝ) / r - 1 / d) = 0`. -/
theorem sum_monoBlock_centered_eq_zero {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (i : Fin d) :
    (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ) - 1 / (d : ℝ))) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hmul : (d : ℝ) * (∑ α ∈ monoBlock d r, (α i : ℝ)) =
      (r : ℝ) * ((monoBlock d r).card : ℝ) := by
    exact_mod_cast mul_sum_monoBlock_coord i
  have havg : (∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ)) =
      ((monoBlock d r).card : ℝ) / (d : ℝ) := by
    rw [← Finset.sum_div, div_eq_div_iff hr0 hd0]
    linarith [hmul]
  rw [Finset.sum_sub_distrib, havg, Finset.sum_const, nsmul_eq_mul, mul_one_div, sub_self]

/-- Second moment bound on a single block:
`∑ α ∈ monoBlock d r, ((α i : ℝ) / r - 1 / d) ^ 2 ≤
  ((d - 1 : ℝ) / d ^ 2) * (monoBlock d r).card`. -/
theorem sum_monoBlock_sq_le {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (i : Fin d) :
    (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ) - 1 / (d : ℝ)) ^ 2) ≤
      ((d - 1 : ℝ) / (d : ℝ) ^ 2) * ((monoBlock d r).card : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hle_sum : (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ)) ^ 2) ≤
      ∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ) := by
    refine Finset.sum_le_sum fun α hα => ?_
    have hmem : ∑ j : Fin d, α j = r := mem_monoBlock.mp hα
    have hle : α i ≤ r :=
      hmem ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h01 : 0 ≤ (α i : ℝ) / (r : ℝ) ∧ (α i : ℝ) / (r : ℝ) ≤ 1 := by
      constructor
      · positivity
      · rw [div_le_one hrpos]
        exact_mod_cast hle
    nlinarith [h01.1, h01.2]
  have hfirst : (∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ)) =
      ((monoBlock d r).card : ℝ) / (d : ℝ) := by
    have h0 := sum_monoBlock_centered_eq_zero hd hr i
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div] at h0
    linarith
  have hexp : ∀ α : Fin d → ℕ, ((α i : ℝ) / (r : ℝ) - 1 / (d : ℝ)) ^ 2 =
      ((α i : ℝ) / (r : ℝ)) ^ 2 - (2 / (d : ℝ)) * ((α i : ℝ) / (r : ℝ)) +
        1 / (d : ℝ) ^ 2 := by
    intro α; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  calc
    (∑ α ∈ monoBlock d r, ((α i : ℝ) / (r : ℝ)) ^ 2) -
        2 / (d : ℝ) * (∑ α ∈ monoBlock d r, (α i : ℝ) / (r : ℝ)) +
        ((monoBlock d r).card : ℝ) * (1 / (d : ℝ) ^ 2)
      ≤ ((monoBlock d r).card : ℝ) / (d : ℝ) -
          2 / (d : ℝ) * (((monoBlock d r).card : ℝ) / (d : ℝ)) +
          ((monoBlock d r).card : ℝ) * (1 / (d : ℝ) ^ 2) := by rw [hfirst]; linarith [hle_sum]
    _ = ((d - 1 : ℝ) / (d : ℝ) ^ 2) * ((monoBlock d r).card : ℝ) := by
        field_simp [hd0]
        ring

/-- Multihomogeneous exponent tuples of multidegree `r : Fin m → ℕ` in `m` blocks of `d` vars.
-/
def multiMono (m d : ℕ) (r : Fin m → ℕ) : Finset (Fin m → Fin d → ℕ) :=
  Fintype.piFinset fun h => monoBlock d (r h)

lemma mem_multiMono {m d : ℕ} {r : Fin m → ℕ} {α : Fin m → Fin d → ℕ} :
    α ∈ multiMono m d r ↔ ∀ h : Fin m, ∑ i : Fin d, α h i = r h := by
  simp only [multiMono, Fintype.mem_piFinset, mem_monoBlock]

lemma card_multiMono {m d : ℕ} (r : Fin m → ℕ) :
    (multiMono m d r).card = ∏ h : Fin m, (monoBlock d (r h)).card := by
  simp [multiMono]

lemma multiMono_nonempty {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) :
    (multiMono m d r).Nonempty := by
  rw [multiMono, Fintype.piFinset_nonempty]
  exact fun _ => monoBlock_nonempty hd

lemma sum_piFinset_prod {m : ℕ} {α : Type*} [DecidableEq α]
    (s : Fin m → Finset α) (g : Fin m → α → ℝ) :
    (∑ f ∈ Fintype.piFinset s, ∏ h : Fin m, g h (f h)) =
      ∏ h : Fin m, ∑ a ∈ s h, g h a := by
  have h1 : (∏ h : Fin m, ∑ a ∈ s h, g h a) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)).pi s,
        ∏ x ∈ (Finset.univ : Finset (Fin m)).attach, g x.1 (p x.1 x.2) :=
    Finset.prod_sum Finset.univ s g
  rw [h1]
  refine Finset.sum_bij (fun f _ h _ => f h) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_pi]
    exact fun h _ => hf h
  · intro f₁ _ f₂ _ h
    ext k
    exact congr_fun (congr_fun h k) (Finset.mem_univ k)
  · intro p hp
    rw [Finset.mem_pi] at hp
    refine ⟨fun h => p h (Finset.mem_univ h), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      exact fun h => hp h (Finset.mem_univ h)
    · ext h hh
      rfl
  · intro f _
    symm
    exact Finset.prod_attach (Finset.univ : Finset (Fin m)) fun h => g h (f h)

lemma sum_multiMono_pair_eq_zero {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (h₁ h₂ : Fin m) (hne : h₁ ≠ h₂) (i₁ i₂ : Fin d) :
    (∑ α ∈ multiMono m d r,
      ((α h₁ i₁ : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
        ((α h₂ i₂ : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ))) = 0 := by
  let g : Fin m → (Fin d → ℕ) → ℝ := fun h a =>
    if h = h₁ then (a i₁ : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)
    else if h = h₂ then (a i₂ : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)
    else 1
  have hprod : ∀ α : Fin m → Fin d → ℕ,
      (∏ h : Fin m, g h (α h)) =
        ((α h₁ i₁ : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
          ((α h₂ i₂ : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)) := by
    intro α
    rw [← Finset.mul_prod_erase Finset.univ (fun h => g h (α h)) (Finset.mem_univ h₁)]
    have hh₂ : h₂ ∈ Finset.univ.erase h₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ h₂⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase h₁) (fun h => g h (α h)) hh₂]
    have hrest : (∏ h ∈ (Finset.univ.erase h₁).erase h₂, g h (α h)) = 1 := by
      refine Finset.prod_eq_one fun h hh => ?_
      have hn1 : h ≠ h₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hh).2).1
      have hn2 : h ≠ h₂ := (Finset.mem_erase.mp hh).1
      simp [g, hn1, hn2]
    rw [hrest, mul_one]
    simp [g, hne.symm]
  simp_rw [← hprod, multiMono, sum_piFinset_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ h₁) ?_
  simp only [g, ↓reduceIte]
  exact sum_monoBlock_centered_eq_zero hd (hr h₁) i₁

lemma sum_multiMono_diag_le {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (h₀ : Fin m) (i : Fin d) :
    (∑ α ∈ multiMono m d r, ((α h₀ i : ℝ) / (r h₀ : ℝ) - 1 / (d : ℝ)) ^ 2) ≤
      (1 / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
  let g : Fin m → (Fin d → ℕ) → ℝ := fun h a =>
    if h = h₀ then ((a i : ℝ) / (r h₀ : ℝ) - 1 / (d : ℝ)) ^ 2 else 1
  have hprod : ∀ α : Fin m → Fin d → ℕ,
      (∏ h : Fin m, g h (α h)) = ((α h₀ i : ℝ) / (r h₀ : ℝ) - 1 / (d : ℝ)) ^ 2 := by
    intro α
    rw [← Finset.mul_prod_erase Finset.univ (fun h => g h (α h)) (Finset.mem_univ h₀)]
    have hrest : (∏ h ∈ Finset.univ.erase h₀, g h (α h)) = 1 := by
      refine Finset.prod_eq_one fun h hh => ?_
      simp [g, (Finset.mem_erase.mp hh).1]
    rw [hrest, mul_one]
    simp [g]
  simp_rw [← hprod, multiMono, sum_piFinset_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ h₀)]
  have hfirst : (∑ a ∈ monoBlock d (r h₀), g h₀ a) ≤
      (1 / (d : ℝ)) * ((monoBlock d (r h₀)).card : ℝ) := by
    simp only [g, ↓reduceIte]
    have hsq := sum_monoBlock_sq_le hd (hr h₀) i
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hcoeff : (d - 1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hdpos 2) hdpos]
      nlinarith
    have hcard_nonneg : (0 : ℝ) ≤ (monoBlock d (r h₀)).card := Nat.cast_nonneg _
    exact le_trans hsq (mul_le_mul_of_nonneg_right hcoeff hcard_nonneg)
  have hrest_eq :
      (∏ h ∈ Finset.univ.erase h₀, ∑ _a ∈ monoBlock d (r h), g h _a) =
        ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ) := by
    refine Finset.prod_congr rfl fun h hh => ?_
    simp [g, (Finset.mem_erase.mp hh).1]
  rw [hrest_eq]
  have hrest_nonneg : 0 ≤ ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ) :=
    Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
  calc
    (∑ a ∈ monoBlock d (r h₀), g h₀ a) *
        ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ)
      ≤ ((1 / (d : ℝ)) * ((monoBlock d (r h₀)).card : ℝ)) *
          ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ) :=
        mul_le_mul_of_nonneg_right hfirst hrest_nonneg
    _ = (1 / (d : ℝ)) *
          (((monoBlock d (r h₀)).card : ℝ) *
            ∏ h ∈ Finset.univ.erase h₀, ((monoBlock d (r h)).card : ℝ)) := by ring
    _ = (1 / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
        rw [card_multiMono, Nat.cast_prod,
          ← Finset.mul_prod_erase Finset.univ (fun h => ((monoBlock d (r h)).card : ℝ))
            (Finset.mem_univ h₀)]

/-- Exact second-moment upper bound for weighted sums over multihomogeneous monomials:
`∑ α ∈ multiMono m d r, (∑ h, c h * (α h (i h) / r h - 1 / d)) ^ 2 ≤
  ((∑ h, (c h) ^ 2) / d) * (multiMono m d r).card`. -/
theorem sum_multiMono_sq_le {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (c : Fin m → ℝ) (i : Fin m → Fin d) :
    (∑ α ∈ multiMono m d r,
      (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2) ≤
      ((∑ h : Fin m, (c h) ^ 2) / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
  let X : (Fin m → Fin d → ℕ) → Fin m → ℝ :=
    fun α h => (α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ)
  have hexp : ∀ α : Fin m → Fin d → ℕ,
      (∑ h : Fin m, c h * X α h) ^ 2 =
        ∑ h₁ : Fin m, ∑ h₂ : Fin m, (c h₁ * c h₂) * (X α h₁ * X α h₂) := by
    intro α
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => by ring
  simp_rw [X] at hexp
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : (∑ h₁ : Fin m, ∑ α ∈ multiMono m d r, ∑ h₂ : Fin m,
      (c h₁ * c h₂) * (((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
        ((α h₂ (i h₂) : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)))) =
      ∑ h₁ : Fin m, ∑ h₂ : Fin m, (c h₁ * c h₂) *
        (∑ α ∈ multiMono m d r,
          ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
            ((α h₂ (i h₂) : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ))) := by
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.mul_sum]
  rw [hswap]
  have hdiag : ∀ h₁ : Fin m,
      (∑ h₂ : Fin m, (c h₁ * c h₂) *
        (∑ α ∈ multiMono m d r,
          ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) *
            ((α h₂ (i h₂) : ℝ) / (r h₂ : ℝ) - 1 / (d : ℝ)))) =
      (c h₁) ^ 2 * (∑ α ∈ multiMono m d r,
        ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) ^ 2) := by
    intro h₁
    rw [Finset.sum_eq_single h₁]
    · simp only [← sq]
    · intro h₂ _ hne
      rw [sum_multiMono_pair_eq_zero hd r hr h₁ h₂ hne.symm (i h₁) (i h₂), mul_zero]
    · intro habs
      exact absurd (Finset.mem_univ h₁) habs
  simp_rw [hdiag]
  calc
    (∑ h₁ : Fin m, (c h₁) ^ 2 *
        (∑ α ∈ multiMono m d r,
          ((α h₁ (i h₁) : ℝ) / (r h₁ : ℝ) - 1 / (d : ℝ)) ^ 2))
      ≤ ∑ h₁ : Fin m, (c h₁) ^ 2 * ((1 / (d : ℝ)) * ((multiMono m d r).card : ℝ)) :=
        Finset.sum_le_sum fun h₁ _ =>
          mul_le_mul_of_nonneg_left (sum_multiMono_diag_le hd r hr h₁ (i h₁)) (sq_nonneg _)
    _ = ((∑ h : Fin m, (c h) ^ 2) / (d : ℝ)) * ((multiMono m d r).card : ℝ) := by
        rw [← Finset.sum_mul]
        ring

/-- **Chebyshev tail bound for multihomogeneous monomials**:
for any `δ > 0`, the number of monomials `α ∈ multiMono m d r` with
`|∑ h, c h * (α h (i h) / r h - 1 / d)| ≥ δ` is at most
`((∑ h, (c h) ^ 2) / (d * δ ^ 2)) * (multiMono m d r).card`. -/
theorem multiMono_tail_card_le {m d : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (c : Fin m → ℝ) (i : Fin m → Fin d) {δ : ℝ} (hδ : 0 < δ) :
    (((multiMono m d r).filter fun α =>
        δ ≤ |∑ h : Fin m,
          c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))|).card : ℝ) ≤
      ((∑ h : Fin m, (c h) ^ 2) / ((d : ℝ) * δ ^ 2)) * ((multiMono m d r).card : ℝ) := by
  let S := (multiMono m d r).filter fun α =>
    δ ≤ |∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))|
  have h1 : (S.card : ℝ) * δ ^ 2 ≤
      ∑ α ∈ S,
        (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2 := by
    calc
      (S.card : ℝ) * δ ^ 2 = ∑ _α ∈ S, δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ α ∈ S,
          (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2 := by
          refine Finset.sum_le_sum fun α hα => ?_
          have hmem : δ ≤ |∑ h : Fin m,
              c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))| :=
            (Finset.mem_filter.mp hα).2
          rw [← sq_abs (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ)))]
          exact pow_le_pow_left₀ hδ.le hmem 2
  have h2 : (∑ α ∈ S,
      (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2) ≤
      ∑ α ∈ multiMono m d r,
        (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h3 := sum_multiMono_sq_le hd r hr c i
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [← le_div_iff₀ hδ2] at h1
  calc
    (S.card : ℝ)
      ≤ (∑ α ∈ multiMono m d r,
          (∑ h : Fin m, c h * ((α h (i h) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))) ^ 2) / δ ^ 2 :=
        le_trans h1 (div_le_div_of_nonneg_right h2 hδ2.le)
    _ ≤ (((∑ h : Fin m, (c h) ^ 2) / (d : ℝ)) * ((multiMono m d r).card : ℝ)) / δ ^ 2 :=
        div_le_div_of_nonneg_right h3 hδ2.le
    _ = ((∑ h : Fin m, (c h) ^ 2) / ((d : ℝ) * δ ^ 2)) * ((multiMono m d r).card : ℝ) := by
        ring

end MonomialMoments

section BalancedAuxiliaryPolynomial

/-- The subset of multihomogeneous monomials `α ∈ multiMono m d r` satisfying `k` balancedness
conditions `|∑ h, weights j h * (α h (coords j) / r h - 1 / d)| < δ`. -/
noncomputable def balancedMono {k : ℕ} (m d : ℕ) (r : Fin m → ℕ)
    (weights : Fin k → Fin m → ℝ) (coords : Fin k → Fin d) (δ : ℝ) :
    Finset (Fin m → Fin d → ℕ) :=
  (multiMono m d r).filter fun α =>
    ∀ j : Fin k,
      |∑ h : Fin m, weights j h * ((α h (coords j) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))| < δ

/-- Lower bound on the number of balanced monomials via Chebyshev union bound:
if `ε := ∑ j, (∑ h, (weights j h) ^ 2) / (d * δ ^ 2)`, then
`(1 - ε) * (multiMono m d r).card ≤ (balancedMono m d r weights coords δ).card`. -/
theorem balancedMono_card_ge {m d k : ℕ} (hd : 0 < d) (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (weights : Fin k → Fin m → ℝ) (coords : Fin k → Fin d) {δ : ℝ} (hδ : 0 < δ) :
    (1 - ∑ j : Fin k, (∑ h : Fin m, (weights j h) ^ 2) / ((d : ℝ) * δ ^ 2)) *
        ((multiMono m d r).card : ℝ) ≤
      ((balancedMono m d r weights coords δ).card : ℝ) := by
  let B := balancedMono m d r weights coords δ
  let bad : Fin k → Finset (Fin m → Fin d → ℕ) := fun j =>
    (multiMono m d r).filter fun α =>
      δ ≤ |∑ h : Fin m, weights j h * ((α h (coords j) : ℝ) / (r h : ℝ) - 1 / (d : ℝ))|
  have hcover : multiMono m d r ⊆ B ∪ Finset.univ.biUnion bad := by
    intro α hα
    by_cases hbal : α ∈ B
    · exact Finset.mem_union_left _ hbal
    · refine Finset.mem_union_right _ ?_
      simp only [B, balancedMono, Finset.mem_filter, hα, true_and, not_forall, not_lt] at hbal
      obtain ⟨j, hj⟩ := hbal
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hα, hj⟩⟩
  have hcard_le : ((multiMono m d r).card : ℝ) ≤
      (B.card : ℝ) + ∑ j : Fin k, ((bad j).card : ℝ) := by
    have hnat : (multiMono m d r).card ≤ B.card + (Finset.univ.biUnion bad).card :=
      le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
    have hnat2 : (Finset.univ.biUnion bad).card ≤ ∑ j : Fin k, (bad j).card :=
      Finset.card_biUnion_le
    exact_mod_cast le_trans hnat (Nat.add_le_add_left hnat2 B.card)
  have hbad_le : (∑ j : Fin k, ((bad j).card : ℝ)) ≤
      (∑ j : Fin k, (∑ h : Fin m, (weights j h) ^ 2) / ((d : ℝ) * δ ^ 2)) *
        ((multiMono m d r).card : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    exact multiMono_tail_card_le hd r hr (weights j) (fun _ => coords j) hδ
  linarith

/-- When the total Chebyshev error is `< 1 / 2`, strictly more than half of the monomials in
`multiMono m d r` are balanced (and in particular `0 < B.card`). -/
theorem exists_balanced_monomial_subset {m d k : ℕ} (hd : 0 < d) (r : Fin m → ℕ)
    (hr : ∀ h, 0 < r h) (weights : Fin k → Fin m → ℝ) (coords : Fin k → Fin d)
    {δ : ℝ} (hδ : 0 < δ)
    (hfrac : ∑ j : Fin k, (∑ h : Fin m, (weights j h) ^ 2) / ((d : ℝ) * δ ^ 2) < 1 / 2) :
    (multiMono m d r).card / 2 < (balancedMono m d r weights coords δ).card ∧
      0 < (balancedMono m d r weights coords δ).card := by
  have hge := balancedMono_card_ge hd r hr weights coords hδ
  have hpos_card : 0 < (multiMono m d r).card :=
    Finset.Nonempty.card_pos (multiMono_nonempty hd r)
  have hpos_real : (0 : ℝ) < (multiMono m d r).card := Nat.cast_pos.mpr hpos_card
  have hhalf : ((multiMono m d r).card : ℝ) / 2 <
      ((balancedMono m d r weights coords δ).card : ℝ) := by
    nlinarith
  have hlt1 : (multiMono m d r).card / 2 < (balancedMono m d r weights coords δ).card := by
    have hdiv : (((multiMono m d r).card / 2 : ℕ) : ℝ) ≤
        ((multiMono m d r).card : ℝ) / 2 := by
      have h2 : (2 : ℕ) * ((multiMono m d r).card / 2) ≤ (multiMono m d r).card :=
        Nat.mul_div_le _ 2
      have h2r : (2 : ℝ) * ((multiMono m d r).card / 2 : ℕ) ≤ (multiMono m d r).card := by
        exact_mod_cast h2
      linarith
    exact Nat.cast_lt.mp (lt_of_le_of_lt hdiv hhalf)
  have hlt2 : 0 < (balancedMono m d r weights coords δ).card := by
    exact_mod_cast lt_trans (by positivity : (0 : ℝ) < ((multiMono m d r).card : ℝ) / 2) hhalf
  exact ⟨hlt1, hlt2⟩

/-- Convert an exponent tuple `α : Fin m → Fin d → ℕ` to an `MvPolynomial` monomial
exponent `Fin m × Fin d →₀ ℕ`. -/
noncomputable def toMvMonomial {m d : ℕ} (α : Fin m → Fin d → ℕ) :
    Fin m × Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Function.uncurry α)

lemma toMvMonomial_injective {m d : ℕ} : Function.Injective (toMvMonomial (m := m) (d := d)) := by
  intro α β h
  have h1 := Finsupp.equivFunOnFinite.symm.injective h
  ext a b
  exact congr_fun h1 (a, b)

lemma toMvMonomial_apply {m d : ℕ} (α : Fin m → Fin d → ℕ) (h : Fin m) (i : Fin d) :
    toMvMonomial α (h, i) = α h i := by
  simp [toMvMonomial]

/-- A polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` is multihomogeneous of multidegree `r`
if every monomial in its support has degree `r h` in block `h`. -/
def IsMultiHomogeneous {m d : ℕ} (r : Fin m → ℕ)
    (P : MvPolynomial (Fin m × Fin d) ℤ) : Prop :=
  ∀ e ∈ P.support, ∀ h : Fin m, (∑ i : Fin d, e (h, i)) = r h

open scoped Matrix.Norms.Elementwise

/-- **Balanced Auxiliary Polynomial Existence** over any balanced monomial subset `B ⊆ multiMono`:
given `M < B.card` and an integer linear system `L : Matrix (Fin M) B ℤ`, there exists a
nonzero integer multihomogeneous polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` of multidegree
`r` supported only on `B`, satisfying all `M` linear vanishing equations, with `ℓ₁`-norm
`∑ e ∈ P.support, |(P.coeff e : ℝ)| ≤`
`B.card * (B.card * max 1 ‖L‖) ^ (M / (B.card - M))`. -/
theorem exists_balanced_aux_poly {m d M : ℕ} {r : Fin m → ℕ}
    (B : Finset (Fin m → Fin d → ℕ)) (hB : B ⊆ multiMono m d r)
    (hMB : M < B.card) (L : Matrix (Fin M) B ℤ) :
    ∃ P : MvPolynomial (Fin m × Fin d) ℤ,
      P ≠ 0 ∧
      IsMultiHomogeneous r P ∧
      (∀ e ∈ P.support, ∃ α ∈ B, e = toMvMonomial α) ∧
      (∀ i : Fin M, (∑ α : B, L i α * P.coeff (toMvMonomial α.1)) = 0) ∧
      (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|) ≤
        (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L‖) ^ ((M : ℝ) / ((B.card : ℝ) - M)) := by
  let eEquiv : B ≃ Fin B.card := B.equivFin
  let L' : Matrix (Fin M) (Fin B.card) ℤ := fun i j => L i (eEquiv.symm j)
  obtain ⟨t, ht0, hLt, hl1⟩ := siegel_lemma_l1 hMB L'
  let tB : B → ℤ := fun α => t (eEquiv α)
  let P : MvPolynomial (Fin m × Fin d) ℤ :=
    ∑ α : B, MvPolynomial.monomial (toMvMonomial α.1) (tB α)
  have hcoeff : ∀ α : B, P.coeff (toMvMonomial α.1) = tB α := by
    intro α
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hne
      have hneq : toMvMonomial β.1 ≠ toMvMonomial α.1 :=
        fun h => hne (Subtype.ext (toMvMonomial_injective h))
      simp [hneq]
    · intro habs
      exact absurd (Finset.mem_univ α) habs
  have hsupp : ∀ e ∈ P.support, ∃ α ∈ B, e = toMvMonomial α := by
    intro e he
    have hmem : e ∈ Finset.univ.biUnion
        (fun α : B => (MvPolynomial.monomial (toMvMonomial α.1) (tB α)).support) :=
      MvPolynomial.support_sum he
    obtain ⟨α, _, hα⟩ := Finset.mem_biUnion.mp hmem
    have h0 := MvPolynomial.mem_support_iff.mp hα
    simp [MvPolynomial.coeff_monomial] at h0
    exact ⟨α.1, α.2, h0.1.symm⟩
  have hP0 : P ≠ 0 := by
    intro hP
    apply ht0
    ext j
    have hj := hcoeff (eEquiv.symm j)
    simp [hP] at hj
    simpa [tB] using hj.symm
  have hhom : IsMultiHomogeneous r P := by
    intro e he h
    obtain ⟨α, hαB, rfl⟩ := hsupp e he
    have hαm := mem_multiMono.mp (hB hαB) h
    simp_rw [toMvMonomial_apply]
    exact hαm
  have hvan : ∀ i : Fin M, (∑ α : B, L i α * P.coeff (toMvMonomial α.1)) = 0 := by
    intro i
    have hi := congr_fun hLt i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    calc
      (∑ α : B, L i α * P.coeff (toMvMonomial α.1))
        = ∑ α : B, L i α * tB α := Finset.sum_congr rfl fun α _ => by rw [hcoeff α]
      _ = ∑ j : Fin B.card, L' i j * t j := by
          refine Fintype.sum_equiv eEquiv _ _ fun α => ?_
          simp [L', tB]
      _ = 0 := hi
  have hnorm_eq : ‖L'‖ = ‖L‖ := by
    apply le_antisymm
    · rw [Matrix.norm_le_iff (norm_nonneg L)]
      intro i j
      exact Matrix.norm_entry_le_entrywise_sup_norm L
    · rw [Matrix.norm_le_iff (norm_nonneg L')]
      intro i α
      have hL := Matrix.norm_entry_le_entrywise_sup_norm L' (i := i) (j := eEquiv α)
      simpa [L'] using hL
  have hl1_poly : (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|) ≤
      (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L‖) ^ ((M : ℝ) / ((B.card : ℝ) - M)) := by
    have hsub : P.support ⊆ Finset.univ.image (fun α : B => toMvMonomial α.1) := by
      intro e he
      obtain ⟨α, hαB, rfl⟩ := hsupp e he
      exact Finset.mem_image.mpr ⟨⟨α, hαB⟩, Finset.mem_univ _, rfl⟩
    have hinj : Set.InjOn (fun α : B => toMvMonomial α.1) (Finset.univ : Finset B) :=
      fun _ _ _ _ h => Subtype.ext (toMvMonomial_injective h)
    calc
      (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|)
        ≤ ∑ e ∈ Finset.univ.image (fun α : B => toMvMonomial α.1),
            |((P.coeff e : ℤ) : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
      _ = ∑ α : B, |((P.coeff (toMvMonomial α.1) : ℤ) : ℝ)| := Finset.sum_image hinj
      _ = ∑ α : B, |(tB α : ℝ)| :=
          Finset.sum_congr rfl fun α _ => by rw [hcoeff α]
      _ = ∑ j : Fin B.card, |(t j : ℝ)| := by
          refine Fintype.sum_equiv eEquiv _ _ fun α => by simp [tB]
      _ ≤ (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L'‖) ^
            ((M : ℝ) / ((B.card : ℝ) - M)) := hl1
      _ = (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖L‖) ^
            ((M : ℝ) / ((B.card : ℝ) - M)) := by
          rw [hnorm_eq]
  exact ⟨P, hP0, hhom, hsupp, hvan, hl1_poly⟩

/-- **Three-Place Balanced Auxiliary Polynomial Existence** (Step 7 of Theorem 7.1):
Given `m ≥ 1`, `d ≥ 2`, multidegree `r : Fin m → ℕ` with `∀ h, 0 < r h`, place-coordinate
weights `w : Fin 3 × Fin d → Fin m → ℝ` (for places `{∞, 2, 3}` and coordinates `Fin d`),
and tolerance `δ > 0` satisfying the Chebyshev threshold
`∑ p : Fin 3 × Fin d, (∑ h : Fin m, (w p h) ^ 2) / (d * δ ^ 2) < 1 / 2`,
let `B` be the `Finset` of three-place balanced monomials. Then `B` contains more than half of all
monomials in `multiMono m d r`, and for any `M < B.card` integer linear constraints
`L : Matrix (Fin M) B ℤ` (e.g. vanishing of weighted derivatives along the hyperplanes), there
exists a nonzero integer multihomogeneous polynomial `P : MvPolynomial (Fin m × Fin d) ℤ` of
multidegree `r`, supported only on `B`, satisfying `L`, and with controlled `ℓ₁`-norm. -/
theorem exists_three_place_balanced_aux_poly {m d M : ℕ} (hd : 2 ≤ d)
    (r : Fin m → ℕ) (hr : ∀ h, 0 < r h)
    (w : Fin 3 × Fin d → Fin m → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hfrac : ∑ p : Fin 3 × Fin d, (∑ h : Fin m, (w p h) ^ 2) / ((d : ℝ) * δ ^ 2) < 1 / 2)
    (eIdx : Fin (3 * d) ≃ Fin 3 × Fin d) :
    let B := balancedMono m d r (fun j => w (eIdx j)) (fun j => (eIdx j).2) δ
    ∀ (_hMB : M < B.card) (_L : Matrix (Fin M) B ℤ),
      (multiMono m d r).card / 2 < B.card ∧
        ∃ P : MvPolynomial (Fin m × Fin d) ℤ,
          P ≠ 0 ∧
          IsMultiHomogeneous r P ∧
          (∀ e ∈ P.support, ∃ α ∈ B, e = toMvMonomial α) ∧
          (∀ i : Fin M, (∑ α : B, _L i α * P.coeff (toMvMonomial α.1)) = 0) ∧
          (∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)|) ≤
            (B.card : ℝ) * ((B.card : ℝ) * max 1 ‖_L‖) ^
              ((M : ℝ) / ((B.card : ℝ) - M)) := by
  intro B hMB L
  have hdpos : 0 < d := lt_of_lt_of_le (by omega) hd
  have hfrac' : ∑ j : Fin (3 * d),
      (∑ h : Fin m, (w (eIdx j) h) ^ 2) / ((d : ℝ) * δ ^ 2) < 1 / 2 := by
    rw [Fintype.sum_equiv eIdx _ (fun p => (∑ h : Fin m, (w p h) ^ 2) / ((d : ℝ) * δ ^ 2))
      fun _ => rfl]
    exact hfrac
  obtain ⟨hhalf, _⟩ := exists_balanced_monomial_subset hdpos r hr
    (fun j => w (eIdx j)) (fun j => (eIdx j).2) hδ hfrac'
  have hBsub : B ⊆ multiMono m d r := Finset.filter_subset _ _
  exact ⟨hhalf, exists_balanced_aux_poly B hBsub hMB L⟩

end BalancedAuxiliaryPolynomial

end Erdos1062
end PortedAuxPoly

section PortedHyperplaneHelpers
open scoped BigOperators
open Erdos1062
namespace Erdos1062Hyperplane

/-- Given a primitive integer vector `w : Fin n → ℤ` (`n ≥ 2`) whose maximum coordinate
magnitude `M = |w i₀| > 1`, there exists `j₀ ≠ i₀` such that the rational ratio
`β = -w j₀ / w i₀` satisfies `log M / (n - 1) ≤ ratLogHeight β`. -/
lemma exists_large_ratio_coord {n : ℕ} (hn : 2 ≤ n) (w : Fin n → ℤ)
    (hprim : Finset.univ.gcd (fun i => (w i).natAbs) = 1)
    (i₀ : Fin n) (hi₀_max : (w i₀).natAbs = Finset.univ.sup (fun i => (w i).natAbs))
    (hM1 : 1 < (w i₀).natAbs) :
    ∃ j₀ : Fin n, j₀ ≠ i₀ ∧
      Real.log ((w i₀).natAbs : ℝ) / ((n : ℝ) - 1) ≤
        ratLogHeight (-(w j₀ : ℚ) / (w i₀ : ℚ)) := by
  classical
  set M : ℕ := (w i₀).natAbs
  have hM_pos : 0 < M := by omega
  let S : Finset (Fin n) := Finset.univ.erase i₀
  have hS_card : S.card = n - 1 := by
    simp [S]
  have hS_pos : 0 < S.card := by omega
  let q : Fin n → ℕ := fun j => M / Nat.gcd M (w j).natAbs
  have hq_pos : ∀ j, 0 < q j := fun j =>
    Nat.div_pos (Nat.gcd_le_left (w j).natAbs hM_pos) (Nat.gcd_pos_of_pos_left _ hM_pos)
  have hM_dvd : M ∣ ∏ j ∈ S, q j := by
    have hprod_ne : (∏ j ∈ S, q j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => (hq_pos j).ne'
    rw [← Nat.factorization_le_iff_dvd hM_pos.ne' hprod_ne]
    intro p
    by_cases hp : p.Prime
    · have hex : ∃ j : Fin n, ¬ p ∣ (w j).natAbs := by
        by_contra hall
        push Not at hall
        have hdvd_gcd : p ∣ Finset.univ.gcd (fun i => (w i).natAbs) :=
          Finset.dvd_gcd fun i _ => hall i
        rw [hprim] at hdvd_gcd
        exact hp.not_dvd_one hdvd_gcd
      rcases hex with ⟨j, hj⟩
      by_cases hji : j = i₀
      · subst hji
        have h0 : M.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hj
        rw [h0]
        exact Nat.zero_le _
      · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have hgcd_ndvd : ¬ p ∣ Nat.gcd M (w j).natAbs := fun h =>
          hj (h.trans (Nat.gcd_dvd_right M (w j).natAbs))
        have hgcd_pos : 0 < Nat.gcd M (w j).natAbs := Nat.gcd_pos_of_pos_left _ hM_pos
        have hmul : q j * Nat.gcd M (w j).natAbs = M :=
          Nat.div_mul_cancel (Nat.gcd_dvd_left M (w j).natAbs)
        have hfq : (q j).factorization p = M.factorization p := by
          have h1 := congrArg (fun k => k.factorization p) hmul
          rw [Nat.factorization_mul (hq_pos j).ne' hgcd_pos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hgcd_ndvd, add_zero] at h1
          exact h1
        have hqj_dvd : q j ∣ ∏ k ∈ S, q k := Finset.dvd_prod_of_mem q hjS
        rw [← hfq]
        exact (Nat.factorization_le_iff_dvd (hq_pos j).ne' hprod_ne).mpr hqj_dvd p
    · rw [Nat.factorization_eq_zero_of_not_prime M hp]
      exact Nat.zero_le _
  have hM_le_prod : M ≤ ∏ j ∈ S, q j :=
    Nat.le_of_dvd (Finset.prod_pos fun j _ => hq_pos j) hM_dvd
  have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
  obtain ⟨j₀, hj₀S, hj₀_max⟩ := Finset.exists_max_image S q hS_ne
  have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀S).1
  have hM_le_pow : M ≤ (q j₀) ^ (n - 1) := by
    calc M ≤ ∏ j ∈ S, q j := hM_le_prod
      _ ≤ ∏ _j ∈ S, q j₀ := Finset.prod_le_prod (fun j _ => Nat.zero_le _) fun j hj => hj₀_max j hj
      _ = (q j₀) ^ S.card := Finset.prod_const _
      _ = (q j₀) ^ (n - 1) := by rw [hS_card]
  have hden_eq : (-(w j₀ : ℚ) / (w i₀ : ℚ)).den = q j₀ := by
    have hwi0 : (w i₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp hM_pos.ne')
    set g := Nat.gcd M (w j₀).natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hM_pos
    have hdiv_M : (q j₀ : ℤ) * (g : ℤ) = (M : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left M (w j₀).natAbs)
    have hcop : ((w j₀).natAbs / g).Coprime (q j₀) :=
      (Nat.coprime_div_gcd_div_gcd (m := M) (n := (w j₀).natAbs) hg_pos).symm
    have hden_div : (-(w j₀ : ℚ) / (w i₀ : ℚ)) =
        ((-(w j₀) / (g : ℤ) : ℤ) : ℚ) / ((w i₀ / (g : ℤ) : ℤ) : ℚ) := by
      have hg_dvd_i : (g : ℤ) ∣ w i₀ := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_left M (w j₀).natAbs
      have hg_dvd_j : (g : ℤ) ∣ -(w j₀) := by
        rw [dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_right M (w j₀).natAbs
      have hg0 : ((g : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have h1 : ((-(w j₀) / (g : ℤ) : ℤ) : ℚ) * ((g : ℤ) : ℚ) = -(w j₀ : ℚ) := by
        have := Int.ediv_mul_cancel hg_dvd_j
        exact_mod_cast this
      have h2 : ((w i₀ / (g : ℤ) : ℤ) : ℚ) * ((g : ℤ) : ℚ) = (w i₀ : ℚ) := by
        have := Int.ediv_mul_cancel hg_dvd_i
        exact_mod_cast this
      have hwdiv_ne : ((w i₀ / (g : ℤ) : ℤ) : ℚ) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        exact hwi0 h2.symm
      field_simp [hwi0, hwdiv_ne]
      rw [← neg_mul, ← h2]
      rw [mul_assoc ((w i₀ / (g : ℤ) : ℤ) : ℚ) ((g : ℤ) : ℚ) _,
        mul_comm ((g : ℤ) : ℚ) _, ← mul_assoc,
        mul_assoc ((w i₀ / (g : ℤ) : ℤ) : ℚ) _ _, h1]
      ring
    have hnatAbs_div_i : (w i₀ / (g : ℤ)).natAbs = q j₀ := by
      have hg_dvd_i : (g : ℤ) ∣ w i₀ := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_left M (w j₀).natAbs
      have hmul := Int.ediv_mul_cancel hg_dvd_i
      have hna := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_natCast] at hna
      have hna2 : q j₀ * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_left M (w j₀).natAbs)
      exact Nat.eq_of_mul_eq_mul_right hg_pos (hna.trans hna2.symm)
    have hnatAbs_div_j : (-(w j₀) / (g : ℤ)).natAbs = (w j₀).natAbs / g := by
      have hg_dvd_j : (g : ℤ) ∣ -(w j₀) := by
        rw [dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
        exact Nat.gcd_dvd_right M (w j₀).natAbs
      have hmul := Int.ediv_mul_cancel hg_dvd_j
      have hna := congrArg Int.natAbs hmul
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at hna
      have hna2 : ((w j₀).natAbs / g) * g = (w j₀).natAbs :=
        Nat.div_mul_cancel (Nat.gcd_dvd_right M (w j₀).natAbs)
      exact Nat.eq_of_mul_eq_mul_right hg_pos (hna.trans hna2.symm)
    have hden_cop : ∀ (a : ℤ) (b : ℕ),
        0 < b → a.natAbs.Coprime b → ((a : ℚ) / (b : ℚ)).den = b := by
      intro a b hb hcop_ab
      set r : ℚ := (a : ℚ) / (b : ℚ)
      have hmul : r.num * (b : ℤ) = a * (r.den : ℤ) := by
        have hq : (r.num : ℚ) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) := by
          have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
          calc (r.num : ℚ) * (b : ℚ)
              = (r * (r.den : ℚ)) * (b : ℚ) := by rw [Rat.mul_den_eq_num]
            _ = (r * (b : ℚ)) * (r.den : ℚ) := by ring
            _ = (a : ℚ) * (r.den : ℚ) := by rw [div_mul_cancel₀ _ hb0]
        exact_mod_cast hq
      have h1 : b ∣ r.den := by
        have hd : (b : ℤ) ∣ a * (r.den : ℤ) := ⟨r.num, by linarith⟩
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hd
        exact hcop_ab.symm.dvd_of_dvd_mul_left hd
      have h2 : r.den ∣ b := by
        have hd : (r.den : ℤ) ∣ r.num * (b : ℤ) := ⟨a, by linarith⟩
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hd
        exact r.reduced.symm.dvd_of_dvd_mul_left hd
      exact Nat.dvd_antisymm h2 h1
    rw [hden_div]
    rcases Int.natAbs_eq (w i₀ / (g : ℤ)) with hpos_i | hneg_i
    · rw [hpos_i, hnatAbs_div_i]
      have hcop' : (-(w j₀) / (g : ℤ)).natAbs.Coprime (q j₀) := by rwa [hnatAbs_div_j]
      rw [Int.cast_natCast]
      exact hden_cop _ _ (hq_pos j₀) hcop'
    · rw [hneg_i, hnatAbs_div_i]
      have hcop' : (-(-(w j₀) / (g : ℤ))).natAbs.Coprime (q j₀) := by
        rw [Int.natAbs_neg, hnatAbs_div_j]
        exact hcop
      have hneg_div : ((-(w j₀) / (g : ℤ) : ℤ) : ℚ) / ((-(q j₀ : ℤ) : ℤ) : ℚ) =
          ((-(-(w j₀) / (g : ℤ)) : ℤ) : ℚ) / ((q j₀ : ℕ) : ℚ) := by
        push_cast
        ring
      rw [hneg_div]
      exact hden_cop _ _ (hq_pos j₀) hcop'
  refine ⟨j₀, hj₀_ne, ?_⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hn1_pos]
  have hlog_le : Real.log (M : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * Real.log (q j₀ : ℝ) := by
    have h1 : (M : ℝ) ≤ (q j₀ : ℝ) ^ (n - 1) := by exact_mod_cast hM_le_pow
    have h2 := Real.log_le_log (by exact_mod_cast hM_pos) h1
    rwa [Real.log_pow] at h2
  have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_n1] at hlog_le
  have hrat_ge : Real.log (q j₀ : ℝ) ≤ ratLogHeight (-(w j₀ : ℚ) / (w i₀ : ℚ)) := by
    unfold ratLogHeight
    rw [hden_eq]
    exact Real.log_le_log (by exact_mod_cast hq_pos j₀) (by exact_mod_cast le_max_right _ _)
  linarith [mul_le_mul_of_nonneg_left hrat_ge hn1_pos.le]

/-- Pure `i₀`-coordinate Hasse derivative index on `Fin m × Fin n`. -/
def pureIndex {m n : ℕ} (i₀ : Fin m → Fin n) (j : Fin m → ℕ) : Fin m × Fin n → ℕ :=
  fun p => if p.2 = i₀ p.1 then j p.1 else 0

end Erdos1062Hyperplane
end PortedHyperplaneHelpers

section PortedHyperplaneFiniteness


/-
# Hyperplane Finiteness for the Three-Place Subspace Theorem

This module proves `hyperplane_finiteness`: for `n ≥ 2`, `A ∈ GL_n(ℚ)`, and three-place
exponents `cInf, c2, c3 : Fin n → ℝ` with `c2, c3 ≤ 0` and `∑ (cInf + c2 + c3) < 0`,
all hyperplanes `span_ℚ(y₀, …, y_{n-2})` spanned by `(n - 1)` linearly independent integer
solutions to `|(A (y b))_i| ≤ C * exp(cInf i * q)`, `|y b i|_2 ≤ C * exp(c2 i * q)`,
`|y b i|_3 ≤ C * exp(c3 i * q)` belong to a finite family of proper `ℚ`-subspaces.
-/



namespace Erdos1062Hyperplane

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Erdos1062

section FiniteNormalCover

/-- Linear functional `x ↦ ∑ i, (w i : ℚ) * x i` on `Fin n → ℚ`. -/
private def dotLinear {n : ℕ} (w : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i : Fin n, (w i : ℚ) * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private lemma dotLinear_ker_ne_top {n : ℕ} (w : Fin n → ℤ) (hw : w ≠ 0) :
    LinearMap.ker (dotLinear w) ≠ ⊤ := by
  have hex : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  rcases hex with ⟨i₀, hi₀⟩
  intro htop
  have hmem : (Pi.single i₀ (1 : ℚ) : Fin n → ℚ) ∈ LinearMap.ker (dotLinear w) := by
    rw [htop]
    trivial
  rw [LinearMap.mem_ker] at hmem
  simp only [dotLinear, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hmem
  exact hi₀ (Int.cast_eq_zero.mp hmem)

private lemma span_eq_ker_dotLinear {n : ℕ} (hn : 2 ≤ n)
    (y : Fin (n - 1) → (Fin n → ℤ))
    (hli : LinearIndependent ℚ (fun b i => (y b i : ℚ)))
    (w : Fin n → ℤ) (hw : w ≠ 0)
    (horth : ∀ b, ∑ i : Fin n, w i * y b i = 0) :
    Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) =
      LinearMap.ker (dotLinear w) := by
  let H := Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ)))
  let K := LinearMap.ker (dotLinear w)
  have hHK : H ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [dotLinear, LinearMap.coe_mk, AddHom.coe_mk]
    have h0 : ((∑ i : Fin n, w i * y b i : ℤ) : ℚ) = 0 := by
      rw [horth b, Int.cast_zero]
    simpa only [Int.cast_sum, Int.cast_mul] using h0
  have hK_ne : K ≠ ⊤ := dotLinear_ker_ne_top w hw
  have hK_fin : Module.finrank ℚ K < n := by
    have hlt : Module.finrank ℚ K < Module.finrank ℚ (Fin n → ℚ) :=
      Submodule.finrank_lt hK_ne
    simpa [Module.finrank_fin_fun] using hlt
  have hH_fin : Module.finrank ℚ H = n - 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle : Module.finrank ℚ H ≤ Module.finrank ℚ K := Submodule.finrank_mono hHK
  have hfin_eq : Module.finrank ℚ H = Module.finrank ℚ K := by omega
  exact Submodule.eq_of_le_of_finrank_eq hHK hfin_eq

/-- Finite family of hyperplanes with primitive normal vector bounded by `B`. -/
private lemma exists_finset_bounded_normal {n : ℕ} (hn : 2 ≤ n) (B : ℕ) :
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
        LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
        ∀ (w : Fin n → ℤ), w ≠ 0 →
          (∀ i, (w i).natAbs ≤ B) →
          (∀ b, ∑ i, w i * y b i = 0) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S := by
  let box : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun w => w ≠ 0)
  refine ⟨box.image (fun w => LinearMap.ker (dotLinear w)), ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨w, hw_mem, rfl⟩
    have hw_ne : w ≠ 0 := (Finset.mem_filter.mp hw_mem).2
    exact dotLinear_ker_ne_top w hw_ne
  · intro y hli w hw_ne hw_le horth
    rw [span_eq_ker_dotLinear hn y hli w hw_ne horth]
    refine Finset.mem_image_of_mem _ ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_Icc.mpr ?_, hw_ne⟩
    have hi : (w i).natAbs ≤ B := hw_le i
    have hiZ : |(w i : ℤ)| ≤ (B : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hi
    exact abs_le.mp hiZ

/-- Finite family of hyperplanes spanned by solutions with `0 ≤ q ≤ Q₁`. -/
private lemma exists_finset_bounded_q {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf : Fin n → ℝ) (C : ℝ) (hC : 1 ≤ C) (Q₁ : ℝ) (_hQ₁ : 0 ≤ Q₁) :
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q → q ≤ Q₁ →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S := by
  classical
  let Ainv : Matrix (Fin n) (Fin n) ℚ := A⁻¹
  have hAAinv : Ainv * A = 1 := Matrix.nonsing_inv_mul A hA
  let cMax : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => |cInf i|)
  have hcMax_nn : 0 ≤ cMax := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun i => |cInf i|) (Finset.mem_univ ⟨0, by omega⟩))
  let M_Ainv : ℝ := ∑ i : Fin n, ∑ j : Fin n, |(Ainv i j : ℝ)|
  let Breal : ℝ := M_Ainv * C * Real.exp (cMax * Q₁)
  let B : ℕ := Nat.ceil (max 0 Breal)
  let box : Finset (Fin (n - 1) → (Fin n → ℤ)) :=
    (Fintype.piFinset fun _ : Fin (n - 1) =>
      Fintype.piFinset fun _ : Fin n => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun y => LinearIndependent ℚ (fun b i => (y b i : ℚ)))
  refine ⟨box.image (fun y => Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ)))),
    ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_image.mp hW with ⟨y, hy_mem, rfl⟩
    have hli := (Finset.mem_filter.mp hy_mem).2
    intro htop
    have hfin := finrank_span_eq_card hli
    rw [htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hfin
    omega
  · intro q hq0 hq1 y hli hy_inf
    refine Finset.mem_image_of_mem _ ?_
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun b => Fintype.mem_piFinset.mpr fun j => Finset.mem_Icc.mpr ?_, hli⟩
    have hy_le : |(y b j : ℝ)| ≤ Breal := by
      have hvec :
          (y b j : ℚ) = ∑ i : Fin n, Ainv j i * (∑ k : Fin n, A i k * (y b k : ℚ)) := by
        have h1 := congr_fun (congrArg (fun M => M.mulVec (fun k => (y b k : ℚ))) hAAinv) j
        rw [Matrix.one_mulVec] at h1
        simp only [Matrix.mulVec, dotProduct] at h1
        calc (y b j : ℚ) = ∑ k : Fin n, (Ainv * A) j k * (y b k : ℚ) := h1.symm
          _ = ∑ i : Fin n, Ainv j i * ∑ k : Fin n, A i k * (y b k : ℚ) := by
              simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      have hvecR : (y b j : ℝ) =
          ∑ i : Fin n, (Ainv j i : ℝ) * (∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ)) := by
        have := congrArg (Rat.cast : ℚ → ℝ) hvec
        simpa using this
      rw [hvecR]
      have htri : |∑ i : Fin n, (Ainv j i : ℝ) * (∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ))| ≤
          ∑ i : Fin n, |(Ainv j i : ℝ)| * |∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
      refine htri.trans ?_
      have hterm : ∀ i : Fin n,
          |(Ainv j i : ℝ)| * |∑ k : Fin n, (A i k : ℝ) * (y b k : ℝ)| ≤
            |(Ainv j i : ℝ)| * (C * Real.exp (cMax * Q₁)) := by
        intro i
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (hy_inf b i).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
        have hc : cInf i ≤ cMax := le_trans (le_abs_self _)
          (Finset.le_sup' (fun l => |cInf l|) (Finset.mem_univ i))
        calc cInf i * q ≤ cMax * q := mul_le_mul_of_nonneg_right hc hq0
          _ ≤ cMax * Q₁ := mul_le_mul_of_nonneg_left hq1 hcMax_nn
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      rw [← Finset.sum_mul]
      have hsum_le : (∑ i : Fin n, |(Ainv j i : ℝ)|) ≤ M_Ainv :=
        Finset.single_le_sum (f := fun j' : Fin n => ∑ i : Fin n, |(Ainv j' i : ℝ)|)
          (fun j' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      exact (mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (zero_le_one.trans hC)
        (Real.exp_pos (cMax * Q₁)).le)).trans_eq (by dsimp only [Breal]; ring)
    have hB : |(y b j : ℝ)| ≤ (B : ℝ) := hy_le.trans ((le_max_right 0 Breal).trans (Nat.le_ceil _))
    have hBZ : |(y b j : ℤ)| ≤ (B : ℤ) := by exact_mod_cast hB
    exact abs_le.mp hBZ

end FiniteNormalCover

section IntegralMatrixBridge

/-- Extract a positive common denominator `D_A` and integer matrix `A_int = D_A * A`. -/
private lemma exists_int_matrix_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det) :
    ∃ (D_A : ℕ) (A_int : Matrix (Fin n) (Fin n) ℤ),
      0 < D_A ∧ (∀ i j, (A_int i j : ℚ) = (D_A : ℚ) * A i j) ∧ A_int.det ≠ 0 := by
  let D_A : ℕ := ∏ i : Fin n, ∏ j : Fin n, (A i j).den
  have hD_pos : 0 < D_A := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => (A _ _).pos
  let A_int : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (A i j * (D_A : ℚ)).num
  have hA_eq : ∀ i j, (A_int i j : ℚ) = (D_A : ℚ) * A i j := by
    intro i j
    have hdvd : (A i j).den ∣ D_A := by
      have h1 : (A i j).den ∣ ∏ j' : Fin n, (A i j').den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact h1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    rcases hdvd with ⟨k, hk⟩
    have hq : A i j * (D_A : ℚ) = ((A i j).num * (k : ℤ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den (A i j), hk]
      push_cast
      have hden0 : ((A i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A i j).den_nz
      field_simp
    have hnum : (A i j * (D_A : ℚ)).num = (A i j).num * (k : ℤ) := by
      rw [hq]
      norm_cast
    simp only [A_int, Matrix.of_apply, hnum]
    push_cast
    have hq' : A i j * (D_A : ℚ) = ((A i j).num : ℚ) * (k : ℚ) := by simpa using hq
    rw [← hq', mul_comm]
  have hdet_ne : A_int.det ≠ 0 := by
    intro h0
    have hq0 : ((A_int.det : ℤ) : ℚ) = 0 := by simp [h0]
    have hmap : (A_int.map (Int.castRingHom ℚ)).det = 0 := by
      change ((Int.castRingHom ℚ).mapMatrix A_int).det = 0
      rw [← RingHom.map_det]
      simp [h0]
    have hmat : A_int.map (Int.castRingHom ℚ) = (D_A : ℚ) • A := by
      ext i j
      simp [hA_eq i j]
    rw [hmat, Matrix.det_smul, Fintype.card_fin] at hmap
    have hD_ne : (D_A : ℚ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hD_pos.ne')
    rcases mul_eq_zero.mp hmap with hD | hAdet
    · exact hD_ne hD
    · exact hA.ne_zero hAdet
  exact ⟨D_A, A_int, hD_pos, hA_eq, hdet_ne⟩

/-- Linear substitution `X (h, j) ↦ ∑ i, C (M j i) *
  X (h, i)` on `MvPolynomial (Fin m × Fin n) ℤ`. -/
private noncomputable def linSubst {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin m × Fin n) ℤ →+* MvPolynomial (Fin m × Fin n) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun p =>
    ∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)

private lemma linSubst_C {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) :
    linSubst M (MvPolynomial.C c : MvPolynomial (Fin m × Fin n) ℤ) = MvPolynomial.C c := by
  simp [linSubst]

private lemma linSubst_X {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (p : Fin m × Fin n) :
    linSubst M (MvPolynomial.X p : MvPolynomial (Fin m × Fin n) ℤ) =
      ∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i) := by
  simp [linSubst]

private lemma linSubst_comp_hom {m n : ℕ} (A_int B_int : Matrix (Fin n) (Fin n) ℤ)
    (hBA : B_int * A_int = A_int.det • (1 : Matrix (Fin n) (Fin n) ℤ))
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hHom : IsMultiHomogeneous r P) :
    linSubst A_int (linSubst B_int P) =
      MvPolynomial.C (A_int.det ^ (∑ h : Fin m, r h)) * P := by
  have hvar : ∀ p : Fin m × Fin n,
      linSubst A_int (linSubst B_int (MvPolynomial.X p)) =
        MvPolynomial.C A_int.det * MvPolynomial.X p := by
    intro ⟨h, j⟩
    rw [linSubst_X, map_sum]
    simp_rw [map_mul, linSubst_C, linSubst_X]
    calc ∑ i : Fin n, MvPolynomial.C (B_int j i) *
            ∑ k : Fin n, MvPolynomial.C (A_int i k) * MvPolynomial.X (h, k)
        = ∑ i : Fin n, ∑ k : Fin n,
            (MvPolynomial.C (B_int j i) * MvPolynomial.C (A_int i k)) *
              MvPolynomial.X (h, k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [Finset.mul_sum, mul_assoc]
      _ = ∑ k : Fin n, MvPolynomial.C (∑ i : Fin n, B_int j i * A_int i k) *
            MvPolynomial.X (h, k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [← MvPolynomial.C_mul, ← Finset.sum_mul, ← map_sum]
      _ = ∑ k : Fin n, MvPolynomial.C ((B_int * A_int) j k) * MvPolynomial.X (h, k) := rfl
      _ = ∑ k : Fin n, MvPolynomial.C (if j = k then A_int.det else 0) *
            MvPolynomial.X (h, k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hBA, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      _ = MvPolynomial.C A_int.det * MvPolynomial.X (h, j) := by
          simp [ite_mul, zero_mul]
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, linSubst_C, linSubst_C]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod]
  simp_rw [map_pow, hvar, mul_pow, Finset.prod_mul_distrib]
  have hpow : (∏ p : Fin m × Fin n,
        (MvPolynomial.C A_int.det : MvPolynomial (Fin m × Fin n) ℤ) ^ α p) =
      MvPolynomial.C (A_int.det ^ (∑ h : Fin m, r h)) := by
    simp_rw [← map_pow]
    rw [← map_prod]
    rw [Finset.prod_pow_eq_pow_sum (M := ℤ) Finset.univ]
    congr 2
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ => hHom α hα h
  rw [hpow, ← map_pow]
  ring

private lemma linSubst_multiHomogeneous {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hHom : IsMultiHomogeneous r P) :
    IsMultiHomogeneous r (linSubst M P) := by
  have hbase : ∀ (α : Fin m × Fin n →₀ ℕ), (∀ h, ∑ i, α (h, i) = r h) →
      IsMultiHomogeneous r (linSubst M (MvPolynomial.monomial α 1)) := by
    intro α hα
    rw [MvPolynomial.monomial_eq, map_mul, linSubst_C, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
    simp_rw [map_pow, linSubst_X]
    have hprod_hom : ∀ (s : Finset (Fin m × Fin n)) (f : Fin m × Fin n → ℕ),
        IsMultiHomogeneous (fun h => ∑ i : Fin n, if (h, i) ∈ s then f (h, i) else 0)
          (∏ p ∈ s, (∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ^ f p) := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        intro e he h
        simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at he
        subst he
        simp
      | @insert p s hps ih =>
        rw [Finset.prod_insert hps]
        have hp_hom : IsMultiHomogeneous (fun h => if h = p.1 then f p else 0)
            ((∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ^ f p) := by
          have hlin : IsMultiHomogeneous (fun h => if h = p.1 then 1 else 0)
              (∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) := by
            intro e he h
            rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨i, _, hi⟩
            have hi' : e ∈ (MvPolynomial.monomial (Finsupp.single (p.1, i) 1) (M p.2 i)).support :=
              by simpa [MvPolynomial.monomial_eq] using hi
            have he_eq : e = Finsupp.single (p.1, i) 1 :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hi')
            subst he_eq
            by_cases hh : h = p.1
            · subst hh; simp [Finsupp.single_apply]
            · simp [hh]
          clear hHom
          induction (f p) with
          | zero =>
            intro e he h
            simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at he
            subst he; simp
          | succ k ihk =>
            rw [pow_succ]
            intro e he h
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
            simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
            rw [ihk e₁ he₁ h, hlin e₂ he₂ h]
            dsimp only
            split_ifs <;> omega
        intro e he h
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        rw [hp_hom e₁ he₁ h, ih e₂ he₂ h]
        have hsum_ins : (∑ i : Fin n, if (h, i) ∈ insert p s then f (h, i) else 0) =
            (if h = p.1 then f p else 0) + ∑ i : Fin n, if (h, i) ∈ s then f (h, i) else 0 := by
          by_cases hh : h = p.1
          · subst hh
            rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ p.2)]
            have h1 : (if (p.1, p.2) ∈ insert p s then f (p.1, p.2) else 0) = f p := by simp
            have h2 : (if (p.1, p.2) ∈ s then f (p.1, p.2) else 0) = 0 := by simp [hps]
            rw [h1]
            conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.2), h2, zero_add]
            congr 1
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : (p.1, i) ≠ p := fun heq => (Finset.mem_erase.mp hi).1 (congrArg Prod.snd heq)
            simp [hne]
          · rw [if_neg hh, zero_add]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : (h, i) ≠ p := fun heq => hh (congrArg Prod.fst heq)
            simp [hne]
        exact hsum_ins.symm
    have hfull := hprod_hom Finset.univ α
    intro e he h
    rw [hfull e he h]
    simpa using hα h
  intro e he h
  rw [P.as_sum, map_sum] at he
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum he) with ⟨α, hα, heα⟩
  have hmon : linSubst M (MvPolynomial.monomial α (P.coeff α)) =
      MvPolynomial.C (P.coeff α) * linSubst M (MvPolynomial.monomial α 1) := by
    conv_lhs => rw [← mul_one (P.coeff α), ← MvPolynomial.C_mul_monomial]
    rw [map_mul, linSubst_C]
  rw [hmon] at heα
  rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ heα) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  have he₁0 : e₁ = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm hne)] at he₁
    exact he₁ rfl
  subst he₁0
  simp only [zero_add]
  exact hbase α (hHom α hα) e₂ he₂ h

private lemma polyL1Norm_pos_iff {σ : Type*} (f : MvPolynomial σ ℤ) :
    0 < polyL1Norm f ↔ f ≠ 0 := by
  constructor
  · intro h hf; simp [hf, polyL1Norm] at h
  · intro hf
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr hf
    have h1 : 0 < (f.coeff e).natAbs :=
      Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp he)
    unfold polyL1Norm
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun α => (f.coeff α).natAbs)
      (fun _ _ => Nat.zero_le _) he)

private lemma polyL1Norm_mul_le {σ : Type*} [DecidableEq σ] (f g : MvPolynomial σ ℤ) :
    polyL1Norm (f * g) ≤ polyL1Norm f * polyL1Norm g := by
  classical
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul]
  refine (polyL1Norm_sum_le _ _).trans ?_
  have h1 : ∀ e₁ ∈ f.support,
      polyL1Norm (MvPolynomial.monomial e₁ (f.coeff e₁) *
          ∑ e₂ ∈ g.support, MvPolynomial.monomial e₂ (g.coeff e₂)) ≤
        (f.coeff e₁).natAbs * polyL1Norm g := by
    intro e₁ _
    rw [Finset.mul_sum]
    refine (polyL1Norm_sum_le _ _).trans ?_
    have h2 : ∀ e₂ ∈ g.support,
        polyL1Norm (MvPolynomial.monomial e₁ (f.coeff e₁) *
            MvPolynomial.monomial e₂ (g.coeff e₂)) ≤
          (f.coeff e₁).natAbs * (g.coeff e₂).natAbs := by
      intro e₂ _
      rw [MvPolynomial.monomial_mul]
      exact (polyL1Norm_monomial _ _).le.trans (Int.natAbs_mul _ _).le
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    exact le_rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact le_rfl

private lemma polyL1Norm_pow_le {σ : Type*} [DecidableEq σ] (f : MvPolynomial σ ℤ) (k : ℕ) :
    polyL1Norm (f ^ k) ≤ (polyL1Norm f) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, polyL1Norm]
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private lemma polyL1Norm_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (polyL1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma polyL1Norm_linSubst_monomial_le {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin m → ℕ) (α : Fin m × Fin n →₀ ℕ) (hα : ∀ h, ∑ i, α (h, i) = r h) :
    let C_M : ℕ := max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (M j i).natAbs)
    polyL1Norm (linSubst M (MvPolynomial.monomial α 1)) ≤ C_M ^ (∑ h : Fin m, r h) := by
  intro C_M
  rw [MvPolynomial.monomial_eq, map_mul, linSubst_C, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  simp_rw [map_pow, linSubst_X]
  have hprod_le : ∀ (s : Finset (Fin m × Fin n)),
      polyL1Norm (∏ p ∈ s,
        (∑ i : Fin n, MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ^ α p) ≤
        ∏ p ∈ s, C_M ^ α p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [polyL1Norm]
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      refine (polyL1Norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ih)
      refine (polyL1Norm_pow_le _ _).trans (Nat.pow_le_pow_left ?_ _)
      refine (polyL1Norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin n,
          polyL1Norm (MvPolynomial.C (M p.2 i) * MvPolynomial.X (p.1, i)) ≤ (M p.2 i).natAbs := by
        intro i
        rw [MvPolynomial.C_mul_X_eq_monomial]
        by_cases h0 : M p.2 i = 0
        · simp [h0, polyL1Norm]
        · simp [polyL1Norm, MvPolynomial.support_monomial, h0]
      refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
      exact le_trans (Finset.le_sup (f := fun j : Fin n => ∑ i : Fin n, (M j i).natAbs)
        (Finset.mem_univ p.2)) (le_max_right 1 _)
  refine (hprod_le Finset.univ).trans ?_
  rw [Finset.prod_pow_eq_pow_sum, Fintype.sum_prod_type]
  have hsum : (∑ h : Fin m, ∑ i : Fin n, α (h, i)) = ∑ h : Fin m, r h :=
    Finset.sum_congr rfl fun h _ => hα h
  rw [hsum]

private lemma polyL1Norm_linSubst_le {m n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (r : Fin m → ℕ) (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hHom : IsMultiHomogeneous r P) :
    let C_M : ℕ := max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (M j i).natAbs)
    polyL1Norm (linSubst M P) ≤ polyL1Norm P * C_M ^ (∑ h : Fin m, r h) := by
  intro C_M
  conv_lhs => rw [P.as_sum, map_sum]
  refine (polyL1Norm_sum_le _ _).trans ?_
  have hterm : ∀ α ∈ P.support,
      polyL1Norm (linSubst M (MvPolynomial.monomial α (P.coeff α))) ≤
        (P.coeff α).natAbs * C_M ^ (∑ h : Fin m, r h) := by
    intro α hα
    rw [← mul_one (P.coeff α), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
    have hsmul : linSubst M (P.coeff α • MvPolynomial.monomial α 1) =
        P.coeff α • linSubst M (MvPolynomial.monomial α 1) := by
      simp [Algebra.smul_def]
    rw [hsmul, polyL1Norm_smul]
    simpa only [smul_eq_mul, mul_one] using
      Nat.mul_le_mul_left _ (polyL1Norm_linSubst_monomial_le M r α (hHom α hα))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  exact le_rfl

end IntegralMatrixBridge

section ThreePlaceBounds

private lemma padicNorm_sum_le' {α : Type*} (p : ℕ) [Fact p.Prime] (s : Finset α)
    (f : α → ℚ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ x ∈ s, (padicNorm p (f x) : ℝ) ≤ M) :
    (padicNorm p (∑ x ∈ s, f x) : ℝ) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hna : padicNorm p (f a + ∑ x ∈ s, f x) ≤
        max (padicNorm p (f a)) (padicNorm p (∑ x ∈ s, f x)) :=
      padicNorm.nonarchimedean
    have hnaR : (padicNorm p (f a + ∑ x ∈ s, f x) : ℝ) ≤
        max (padicNorm p (f a) : ℝ) (padicNorm p (∑ x ∈ s, f x) : ℝ) := by
      exact_mod_cast hna
    refine hnaR.trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))))

/-- Formal linear substitution `X (h, i) ↦ ∑ b, y h b i * T (h, b)` into
`MvPolynomial (Fin m × Fin (n - 1)) ℤ`. -/
private noncomputable def hyperplaneSubst {m n : ℕ}
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) :
    MvPolynomial (Fin m × Fin n) ℤ →+* MvPolynomial (Fin m × Fin (n - 1)) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun u =>
    ∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)

private def MvPadicBound (p : ℕ) [Fact p.Prime] {σ : Type*}
    (M : ℝ) (f : MvPolynomial σ ℤ) : Prop :=
  ∀ β : σ →₀ ℕ, (padicNorm p ((f.coeff β : ℤ) : ℚ) : ℝ) ≤ M

private lemma mvPadicBound_zero (p : ℕ) [Fact p.Prime] {σ : Type*} {M : ℝ} (hM : 0 ≤ M) :
    MvPadicBound p M (0 : MvPolynomial σ ℤ) := by
  intro β
  simpa using hM

private lemma mvPadicBound_add (p : ℕ) [Fact p.Prime] {σ : Type*} {M₁ M₂ : ℝ}
    {f₁ f₂ : MvPolynomial σ ℤ} (h₁ : MvPadicBound p M₁ f₁) (h₂ : MvPadicBound p M₂ f₂) :
    MvPadicBound p (max M₁ M₂) (f₁ + f₂) := by
  intro β
  rw [MvPolynomial.coeff_add, Int.cast_add]
  have hna : (padicNorm p (((f₁.coeff β : ℤ) : ℚ) + ((f₂.coeff β : ℤ) : ℚ)) : ℝ) ≤
      max (padicNorm p ((f₁.coeff β : ℤ) : ℚ) : ℝ)
        (padicNorm p ((f₂.coeff β : ℤ) : ℚ) : ℝ) := by
    exact_mod_cast (padicNorm.nonarchimedean (p := p) :
      padicNorm p (((f₁.coeff β : ℤ) : ℚ) + ((f₂.coeff β : ℤ) : ℚ)) ≤ _)
  exact hna.trans (max_le_max (h₁ β) (h₂ β))

private lemma mvPadicBound_mul (p : ℕ) [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {f₁ f₂ : MvPolynomial σ ℤ} (h₁ : MvPadicBound p M₁ f₁) (h₂ : MvPadicBound p M₂ f₂) :
    MvPadicBound p (M₁ * M₂) (f₁ * f₂) := by
  intro β
  rw [MvPolynomial.coeff_mul, Int.cast_sum]
  refine padicNorm_sum_le' p _ _ (M₁ * M₂) (mul_nonneg hM₁ hM₂)
    fun x _ => ?_
  rw [Int.cast_mul, padicNorm.mul, Rat.cast_mul]
  exact mul_le_mul (h₁ x.1) (h₂ x.2) (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) hM₁

private lemma mvPadicBound_one (p : ℕ) [Fact p.Prime] {σ : Type*} [DecidableEq σ] :
    MvPadicBound p 1 (1 : MvPolynomial σ ℤ) := by
  intro β
  by_cases hβ : β = 0
  · subst hβ; simp
  · simp [MvPolynomial.coeff_one, Ne.symm hβ]

private lemma mvPadicBound_pow (p : ℕ) [Fact p.Prime] {σ : Type*} [DecidableEq σ]
    {M : ℝ} (hM : 0 ≤ M) {f : MvPolynomial σ ℤ} (h : MvPadicBound p M f) (e : ℕ) :
    MvPadicBound p (M ^ e) (f ^ e) := by
  induction e with
  | zero => simpa using mvPadicBound_one p
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact mvPadicBound_mul p (pow_nonneg hM e) hM ih h

private lemma mvPadicBound_C_mul_monomial (p : ℕ) [Fact p.Prime] {σ : Type*}
    {M : ℝ} {c : ℤ} {f : MvPolynomial σ ℤ} (h : MvPadicBound p M f) :
    MvPadicBound p M (MvPolynomial.C c * f) := by
  intro β
  rw [MvPolynomial.coeff_C_mul, Int.cast_mul, padicNorm.mul, Rat.cast_mul]
  have hc : (padicNorm p (c : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_int c
  calc (padicNorm p (c : ℚ) : ℝ) * (padicNorm p ((f.coeff β : ℤ) : ℚ) : ℝ)
      ≤ 1 * M := mul_le_mul hc (h β) (Rat.cast_nonneg.mpr (padicNorm.nonneg _)) zero_le_one
    _ = M := one_mul _

private lemma mvPadicBound_sum (p : ℕ) [Fact p.Prime] {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, MvPadicBound p M (f i)) :
    MvPadicBound p M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPadicBound_zero p hM
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have h1 := mvPadicBound_add p (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    simpa [max_self] using h1

private lemma padicNorm_coeff_hyperplaneSubst_mvHasseDeriv_le (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (P : MvPolynomial (Fin m × Fin n) ℤ)
    (i₀ : Fin m → Fin n) (j : Fin m → ℕ)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (cp : Fin n → ℝ) (q : Fin m → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hy_p : ∀ h b i, (padicNorm p (y h b i : ℚ) : ℝ) ≤ C * Real.exp (cp i * q h))
    (M_sup : ℝ) (hM_nn : 0 ≤ M_sup)
    (hM_le : ∀ α ∈ P.support,
      (∏ h : Fin m, ∏ i : Fin n,
        (C * Real.exp (cp i * q h)) ^ (α (h, i) - (if i = i₀ h then j h else 0))) ≤ M_sup)
    (β : Fin m × Fin (n - 1) →₀ ℕ) :
    (padicNorm p (((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) P)).coeff β : ℤ) : ℚ) : ℝ) ≤
      M_sup := by
  classical
  set D := mvHasseDeriv (pureIndex i₀ j) P
  have hlin : ∀ u : Fin m × Fin n,
      MvPadicBound p (C * Real.exp (cp u.2 * q u.1))
        (∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)) := by
    intro u
    refine mvPadicBound_sum p Finset.univ _ _ (by positivity) fun b _ => ?_
    intro γ
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with hγ
    · simpa using hy_p u.1 b u.2
    · simp only [Int.cast_zero, padicNorm.zero, Rat.cast_zero]
      positivity
  have hD_bound : MvPadicBound p M_sup (hyperplaneSubst y D) := by
    rw [D.as_sum, map_sum]
    refine mvPadicBound_sum p D.support _ M_sup hM_nn fun γ hγ => ?_
    have hC_mul : hyperplaneSubst y (MvPolynomial.C (D.coeff γ) * MvPolynomial.monomial γ 1) =
        MvPolynomial.C (D.coeff γ) * hyperplaneSubst y (MvPolynomial.monomial γ 1) := by
      rw [map_mul]
      exact congrArg (· * _) (MvPolynomial.eval₂Hom_C _ _ _)
    rw [← mul_one (D.coeff γ), ← MvPolynomial.C_mul_monomial, hC_mul]
    refine mvPadicBound_C_mul_monomial p ?_
    have hγ_P : γ + Finsupp.equivFunOnFinite.symm (pureIndex i₀ j) ∈ P.support := by
      rw [MvPolynomial.mem_support_iff, coeff_mvHasseDeriv] at hγ
      exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hγ)
    set α := γ + Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)
    have hγ_eq : ∀ h i, γ (h, i) = α (h, i) - (if i = i₀ h then j h else 0) := by
      intro h i
      have h1 : α (h, i) = γ (h, i) + pureIndex i₀ j (h, i) := by simp [α]
      rw [h1]; simp [pureIndex]
    have hmono_eq : hyperplaneSubst y (MvPolynomial.monomial γ 1) =
        ∏ u : Fin m × Fin n,
          (∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)) ^ γ u := by
      rw [MvPolynomial.monomial_eq, map_mul, hyperplaneSubst, MvPolynomial.eval₂Hom_C, map_one,
        one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [map_pow, MvPolynomial.eval₂Hom_X']
    rw [hmono_eq]
    have hprod_bound : ∀ s : Finset (Fin m × Fin n),
        MvPadicBound p (∏ u ∈ s, (C * Real.exp (cp u.2 * q u.1)) ^ γ u)
          (∏ u ∈ s,
            (∑ b : Fin (n - 1),
              MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b)) ^ γ u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using mvPadicBound_one p
      | @insert u s hus ih =>
        rw [Finset.prod_insert hus, Finset.prod_insert hus]
        exact mvPadicBound_mul p (pow_nonneg (by positivity) _)
          (Finset.prod_nonneg fun _ _ => pow_nonneg (by positivity) _)
          (mvPadicBound_pow p (by positivity) (hlin u) (γ u)) ih
    have hbound := hprod_bound Finset.univ
    have hM_le : (∏ u : Fin m × Fin n, (C * Real.exp (cp u.2 * q u.1)) ^ γ u) ≤ M_sup := by
      rw [Fintype.prod_prod_type]
      have heq : (∏ h : Fin m, ∏ i : Fin n, (C * Real.exp (cp i * q h)) ^ γ (h, i)) =
          ∏ h : Fin m, ∏ i : Fin n,
            (C * Real.exp (cp i * q h)) ^ (α (h, i) - (if i = i₀ h then j h else 0)) := by
        refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
        rw [hγ_eq h i]
      rw [heq]
      exact hM_le α hγ_P
    intro δ
    exact (hbound δ).trans hM_le
  exact hD_bound β

/-- Shift-and-substitute homomorphism `X (h, k) ↦ (∑ b, y h b k * T_inl (h, b)) +
  δ_{k, i₀ h} * T_inr h`. -/
private noncomputable def shiftHyperplaneSubst {m n : ℕ} (i₀ : Fin m → Fin n)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) :
    MvPolynomial (Fin m × Fin n) ℤ →+*
      MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun u =>
    (∑ b : Fin (n - 1),
      MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (Sum.inl (u.1, b))) +
      if u.2 = i₀ u.1 then MvPolynomial.X (Sum.inr u.1) else 0

private lemma coeff_shiftHyperplaneSubst_eq {m n : ℕ} (i₀ : Fin m → Fin n)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) (j : Fin m → ℕ)
    (f : MvPolynomial (Fin m × Fin n) ℤ) (β : Fin m × Fin (n - 1) →₀ ℕ) :
    (shiftHyperplaneSubst i₀ y f).coeff
        (β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr) =
      (hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) f)).coeff β := by
  let splitHom : MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℤ →+*
      MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ) :=
    MvPolynomial.eval₂Hom (RingHom.comp MvPolynomial.C MvPolynomial.C)
      (Sum.elim (fun p => MvPolynomial.C (MvPolynomial.X p)) MvPolynomial.X)
  have hsplit_coeff : ∀ (g : MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℤ),
      g.coeff (β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr) =
        ((splitHom g).coeff (Finsupp.equivFunOnFinite.symm j)).coeff β := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ => simp only [map_add, MvPolynomial.coeff_add, h₁, h₂]
    | monomial e c =>
      have he_split : splitHom (MvPolynomial.monomial e c) =
          MvPolynomial.C
              (MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
            MvPolynomial.monomial (e.comapDomain Sum.inr Sum.inr_injective.injOn) 1 := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, Fintype.prod_sum_type]
        simp only [map_pow, splitHom, MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]
        simp_rw [← map_pow MvPolynomial.C, ← map_prod MvPolynomial.C]
        have h1 : (∏ x : Fin m × Fin (n - 1), MvPolynomial.X x ^ e (Sum.inl x)) *
            MvPolynomial.C c =
            MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) c := by
          rw [mul_comm, MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp [Finsupp.comapDomain_apply]
        have h2 : (∏ x : Fin m, (MvPolynomial.X x :
              MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ)) ^ e (Sum.inr x)) =
            MvPolynomial.monomial (e.comapDomain Sum.inr Sum.inr_injective.injOn) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul,
            Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp [Finsupp.comapDomain_apply]
        rw [RingHom.comp_apply, ← mul_assoc, ← map_mul, mul_comm (MvPolynomial.C c), h1, h2]
      rw [he_split, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial]
      have hinj : (e = β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr) ↔
          (e.comapDomain Sum.inr Sum.inr_injective.injOn = Finsupp.equivFunOnFinite.symm j ∧
            e.comapDomain Sum.inl Sum.inl_injective.injOn = β) := by
        constructor
        · intro he
          subst he
          constructor
          · ext h
            have h0 : (Finsupp.mapDomain Sum.inl β) (Sum.inr h) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply, Sum.inr_injective, h0]
          · ext p
            have h0 : (Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm j)) (Sum.inl p) =
                0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply, Sum.inl_injective, h0]
        · rintro ⟨hr, hl⟩
          ext x
          rcases x with p | h
          · have h1 := congrFun (congrArg DFunLike.coe hl) p
            simp only [Finsupp.comapDomain_apply] at h1
            have h0 : (Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm j)) (Sum.inl p) =
                0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.add_apply, h0, h1, Finsupp.mapDomain_apply, Sum.inl_injective]
          · have h1 := congrFun (congrArg DFunLike.coe hr) h
            simp only [Finsupp.comapDomain_apply] at h1
            have h0 : (Finsupp.mapDomain Sum.inl β) (Sum.inr h) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [Finsupp.add_apply, h0, h1, Finsupp.mapDomain_apply, Sum.inr_injective]
      by_cases he : e = β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr
      · obtain ⟨hr, hl⟩ := hinj.mp he
        rw [if_pos he, if_pos hr, mul_one, MvPolynomial.coeff_monomial, if_pos hl]
      · have hnot : ¬ (e.comapDomain Sum.inr Sum.inr_injective.injOn =
            Finsupp.equivFunOnFinite.symm j ∧
            e.comapDomain Sum.inl Sum.inl_injective.injOn = β) := fun h => he (hinj.mpr h)
        by_cases hr : e.comapDomain Sum.inr Sum.inr_injective.injOn =
          Finsupp.equivFunOnFinite.symm j
        · have hl : e.comapDomain Sum.inl Sum.inl_injective.injOn ≠ β := fun h => hnot ⟨hr, h⟩
          rw [if_neg he, if_pos hr, mul_one, MvPolynomial.coeff_monomial, if_neg hl]
        · rw [if_neg he, if_neg hr, mul_zero, MvPolynomial.coeff_zero]
  rw [hsplit_coeff]
  congr 1
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ hf₁ hf₂ =>
    simp only [map_add, MvPolynomial.coeff_add, mvHasseDeriv_add, hf₁, hf₂]
  | monomial α c =>
    rw [MvPolynomial.monomial_eq, map_mul, map_mul]
    simp only [shiftHyperplaneSubst, hyperplaneSubst, MvPolynomial.eval₂Hom_C,
      splitHom, RingHom.comp_apply, MvPolynomial.coeff_C_mul]
    have hLHS : splitHom (shiftHyperplaneSubst i₀ y
          (∏ u : Fin m × Fin n, MvPolynomial.X u ^ α u)) =
        ∏ h : Fin m, ∏ i : Fin n,
          (MvPolynomial.C (∑ b : Fin (n - 1),
              MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
            if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i) := by
      rw [map_prod, map_prod, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, shiftHyperplaneSubst, MvPolynomial.eval₂Hom_X', map_add]
      congr 1
      congr 1
      · simp only [splitHom, map_sum, map_mul, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          MvPolynomial.eval₂Hom_X', Sum.elim_inl]
      · split_ifs <;> simp [splitHom]
    have hprod_expand : (∏ h : Fin m, ∏ i : Fin n,
          (MvPolynomial.C (∑ b : Fin (n - 1),
              MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
            if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i)) =
        ∑ g ∈ Fintype.piFinset (fun h => Finset.range (α (h, i₀ h) + 1)),
          (∏ h : Fin m,
            MvPolynomial.C ((((α (h, i₀ h)).choose (g h) : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - g h))) *
            (∏ h : Fin m, MvPolynomial.X h ^ g h) := by
      have hfactor : ∀ h : Fin m, (∏ i : Fin n,
            (MvPolynomial.C (∑ b : Fin (n - 1),
                MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
              if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i)) =
          ∑ k ∈ Finset.range (α (h, i₀ h) + 1),
            MvPolynomial.C ((((α (h, i₀ h)).choose k : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - k)) *
              MvPolynomial.X h ^ k := by
        intro h
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i₀ h))]
        have h1 : (∏ i ∈ Finset.univ.erase (i₀ h),
            (MvPolynomial.C (∑ b : Fin (n - 1),
                MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) +
              if i = i₀ h then MvPolynomial.X h else 0) ^ α (h, i)) =
            MvPolynomial.C (∏ i ∈ Finset.univ.erase (i₀ h),
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) :=
                by
          rw [map_prod]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ h := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [if_pos rfl, h1, add_comm, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← map_natCast (MvPolynomial.C : MvPolynomial (Fin m × Fin (n - 1)) ℤ →+*
            MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ))]
        simp only [Int.cast_natCast, ← map_pow]
        simp_rw [map_mul]
        ring
      simp_rw [hfactor]
      rw [prod_sum_eq_sum_piFinset]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    dsimp only [shiftHyperplaneSubst] at hLHS
    rw [hLHS, hprod_expand, MvPolynomial.coeff_sum]
    have hcoeff_g : ∀ g : Fin m → ℕ,
        ((∏ h : Fin m,
            MvPolynomial.C ((((α (h, i₀ h)).choose (g h) : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - g h))) *
            (∏ h : Fin m, MvPolynomial.X h ^ g h)).coeff (Finsupp.equivFunOnFinite.symm j) =
          if g = j then
            ∏ h : Fin m, (((α (h, i₀ h)).choose (j h) : ℤ) :
                MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
              (∏ i ∈ Finset.univ.erase (i₀ h),
                (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
                (α (h, i₀ h) - j h)
          else 0 := by
      intro g
      rw [← map_prod MvPolynomial.C, MvPolynomial.coeff_C_mul]
      have hX_prod : (∏ h : Fin m, (MvPolynomial.X h :
            MvPolynomial (Fin m) (MvPolynomial (Fin m × Fin (n - 1)) ℤ)) ^ g h) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm g) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp
      rw [hX_prod, MvPolynomial.coeff_monomial]
      by_cases h1 : g = j
      · subst h1; simp
      · have h2 : Finsupp.equivFunOnFinite.symm g ≠ Finsupp.equivFunOnFinite.symm j := by
          intro heq; apply h1; ext h; exact congrFun (congrArg DFunLike.coe heq) h
        simp [h1, h2]
    simp_rw [hcoeff_g]
    have hmono1 : (∏ i : Fin m × Fin n, (MvPolynomial.X i : MvPolynomial (Fin m × Fin n) ℤ) ^ α i) =
        MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hderiv_mono : mvHasseDeriv (pureIndex i₀ j) (MvPolynomial.monomial α 1) =
        MvPolynomial.monomial (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j))
          (∏ u : Fin m × Fin n, ((α u).choose (pureIndex i₀ j u) : ℤ)) := by
      simpa [one_mul] using mvHasseDeriv_monomial (pureIndex i₀ j) α (1 : ℤ)
    rw [hmono1, mvHasseDeriv_C_mul, hderiv_mono, map_mul, MvPolynomial.eval₂Hom_C]
    congr 1
    have hprod_choose : (∏ u : Fin m × Fin n, ((α u).choose (pureIndex i₀ j u) : ℤ)) =
        ∏ h : Fin m, ((α (h, i₀ h)).choose (j h) : ℤ) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i₀ h))]
      have h1 : (∏ k ∈ Finset.univ.erase (i₀ h),
          ((α (h, k)).choose (pureIndex i₀ j (h, k)) : ℤ)) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hne : k ≠ i₀ h := (Finset.mem_erase.mp hk).1
          simp [pureIndex, hne]
      rw [h1, mul_one]; simp [pureIndex]
    have hprod_S : (∏ h : Fin m, ∏ i : Fin n,
          hyperplaneSubst y (MvPolynomial.X (h, i)) ^
            (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) (h, i)) =
        ∏ h : Fin m,
          (∏ i ∈ Finset.univ.erase (i₀ h),
            (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
          (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
            (α (h, i₀ h) - j h) := by
      refine Finset.prod_congr rfl fun h _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (i₀ h)), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i₀ h := (Finset.mem_erase.mp hi).1
        simp [pureIndex, hne, hyperplaneSubst]
      · simp [pureIndex, hyperplaneSubst]
    rw [hprod_choose, MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod_eval :
        (MvPolynomial.eval₂Hom MvPolynomial.C fun u =>
          ∑ b : Fin (n - 1), MvPolynomial.C (y u.1 b u.2) * MvPolynomial.X (u.1, b))
          (∏ i : Fin m × Fin n,
            MvPolynomial.X i ^ (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) i) =
        ∏ h : Fin m, ∏ i : Fin n,
          hyperplaneSubst y (MvPolynomial.X (h, i)) ^
            (α - Finsupp.equivFunOnFinite.symm (pureIndex i₀ j)) (h, i) := by
      rw [map_prod, Fintype.prod_prod_type]
      simp [hyperplaneSubst]
    rw [hprod_eval, hprod_S]
    by_cases hj_le : ∀ h, j h ≤ α (h, i₀ h)
    · have hj_mem : j ∈ Fintype.piFinset fun h => Finset.range (α (h, i₀ h) + 1) := by
        rw [Fintype.mem_piFinset]; intro h; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hj_le h))
      rw [Finset.sum_eq_single j (fun g _ hne => if_neg hne) (fun habs => absurd hj_mem habs),
        if_pos rfl, map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro h _
      simp [eq_intCast, mul_assoc]
    · push Not at hj_le
      rcases hj_le with ⟨h₀, hh₀⟩
      have hsum0 : (∑ g ∈ Fintype.piFinset fun h => Finset.range (α (h, i₀ h) + 1),
          if g = j then ∏ h : Fin m, (((α (h, i₀ h)).choose (j h) : ℤ) :
              MvPolynomial (Fin m × Fin (n - 1)) ℤ) *
            (∏ i ∈ Finset.univ.erase (i₀ h),
              (∑ b : Fin (n - 1), MvPolynomial.C (y h b i) * MvPolynomial.X (h, b)) ^ α (h, i)) *
            (∑ b : Fin (n - 1), MvPolynomial.C (y h b (i₀ h)) * MvPolynomial.X (h, b)) ^
              (α (h, i₀ h) - j h) else 0) = 0 := by
        refine Finset.sum_eq_zero fun g hg => if_neg fun hgj => ?_
        rw [Fintype.mem_piFinset] at hg
        have := Finset.mem_range.mp (hg h₀)
        rw [hgj] at this
        omega
      have hch0 : (∏ h : Fin m, ((α (h, i₀ h)).choose (j h) : ℤ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h₀)
          (by rw [Nat.choose_eq_zero_of_lt hh₀, Nat.cast_zero])
      rw [hsum0, hch0, map_zero, zero_mul]

private def MvPolyDom {σ : Type*} (f : MvPolynomial σ ℤ) (g : MvPolynomial σ ℝ) : Prop :=
  ∀ β : σ →₀ ℕ, |((f.coeff β : ℤ) : ℝ)| ≤ g.coeff β

private lemma mvPolyDom_zero {σ : Type*} : MvPolyDom (0 : MvPolynomial σ ℤ) 0 := by
  intro β; simp

private lemma mvPolyDom_add {σ : Type*} {f₁ f₂ : MvPolynomial σ ℤ} {g₁ g₂ : MvPolynomial σ ℝ}
    (h₁ : MvPolyDom f₁ g₁) (h₂ : MvPolyDom f₂ g₂) : MvPolyDom (f₁ + f₂) (g₁ + g₂) := by
  intro β
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h₁ β) (h₂ β))

private lemma mvPolyDom_mul {σ : Type*} [DecidableEq σ]
    {f₁ f₂ : MvPolynomial σ ℤ} {g₁ g₂ : MvPolynomial σ ℝ}
    (h₁ : MvPolyDom f₁ g₁) (h₂ : MvPolyDom f₂ g₂) : MvPolyDom (f₁ * f₂) (g₁ * g₂) := by
  intro β
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (h₁ x.1) (h₂ x.2) (abs_nonneg _) (le_trans (abs_nonneg _) (h₁ x.1))

private lemma mvPolyDom_one {σ : Type*} [DecidableEq σ] :
    MvPolyDom (1 : MvPolynomial σ ℤ) 1 := by
  intro β
  by_cases hβ : β = 0
  · subst hβ; simp
  · simp [MvPolynomial.coeff_one, Ne.symm hβ]

private lemma mvPolyDom_pow {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ ℤ} {g : MvPolynomial σ ℝ}
    (h : MvPolyDom f g) (e : ℕ) : MvPolyDom (f ^ e) (g ^ e) := by
  induction e with
  | zero => simpa using mvPolyDom_one
  | succ e ih => rw [pow_succ, pow_succ]; exact mvPolyDom_mul ih h

private lemma mvPolyDom_sum {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (g : ι → MvPolynomial σ ℝ)
    (h : ∀ i ∈ s, MvPolyDom (f i) (g i)) :
    MvPolyDom (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolyDom_zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact mvPolyDom_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma abs_coeff_hyperplaneSubst_mvHasseDeriv_linSubst_le {m n : ℕ}
    (A_int : Matrix (Fin n) (Fin n) ℤ)
    (Q : MvPolynomial (Fin m × Fin n) ℤ)
    (r : Fin m → ℕ) (hHom : IsMultiHomogeneous r Q)
    (i₀ : Fin m → Fin n) (j : Fin m → ℕ)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (cInf : Fin n → ℝ) (q : Fin m → ℝ) (hq : ∀ h, 0 ≤ q h)
    {cAbs K_inf : ℝ} (hcAbs : ∀ i, |cInf i| ≤ cAbs) (hK_nn : 0 ≤ K_inf)
    (hy_inf : ∀ h b i, |((∑ k : Fin n, A_int i k * y h b k : ℤ) : ℝ)| ≤
      (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h))
    (hA_le : ∀ h i, |(A_int i (i₀ h) : ℝ)| ≤ K_inf / 2)
    (M_sup : ℝ) (_hM_nn : 0 ≤ M_sup)
    (hM_le : ∀ γ ∈ Q.support,
      (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h +
        (j h : ℝ) * cAbs * q h)) ≤ M_sup)
    (β : Fin m × Fin (n - 1) →₀ ℕ) :
    |(((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) (linSubst A_int Q))).coeff β : ℤ) : ℝ)| ≤
      (polyL1Norm Q : ℝ) * (∏ h : Fin m, K_inf ^ r h) * M_sup := by
  rw [← coeff_shiftHyperplaneSubst_eq]
  conv_lhs => rw [Q.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let β_full := β.mapDomain Sum.inl + (Finsupp.equivFunOnFinite.symm j).mapDomain Sum.inr
  have hterm : ∀ γ ∈ Q.support,
      |(((shiftHyperplaneSubst i₀ y
            (linSubst A_int (MvPolynomial.monomial γ (Q.coeff γ)))).coeff β_full : ℤ) : ℝ)| ≤
        |((Q.coeff γ : ℤ) : ℝ)| * (∏ h : Fin m, K_inf ^ r h) * M_sup := by
    intro γ hγ
    conv_lhs => rw [← mul_one (Q.coeff γ), ← MvPolynomial.C_mul_monomial]
    dsimp only [shiftHyperplaneSubst, linSubst]
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
      MvPolynomial.coeff_C_mul, Int.cast_mul, abs_mul]
    have hmono_eq : shiftHyperplaneSubst i₀ y (linSubst A_int (MvPolynomial.monomial γ 1)) =
        ∏ h : Fin m, ∏ i : Fin n,
          ((∑ b : Fin (n - 1),
              MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
                MvPolynomial.X (Sum.inl (h, b))) +
            MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i) := by
      rw [MvPolynomial.monomial_eq, map_mul, map_mul]
      dsimp only [linSubst, shiftHyperplaneSubst]
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_prod, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow, MvPolynomial.eval₂Hom_X', map_sum]
      simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
      have hsum_eq : (∑ k : Fin n, MvPolynomial.C (A_int i k) *
          ((∑ b : Fin (n - 1), MvPolynomial.C (y h b k) * MvPolynomial.X (Sum.inl (h, b))) +
            if k = i₀ h then MvPolynomial.X (Sum.inr h) else 0)) =
          (∑ b : Fin (n - 1),
            MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
              MvPolynomial.X (Sum.inl (h, b))) +
            MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_mul, ← map_sum]
        · simp [mul_ite]
      rw [hsum_eq]
    let g_poly : MvPolynomial (Fin m × Fin (n - 1) ⊕ Fin m) ℝ :=
      ∏ h : Fin m, ∏ i : Fin n,
        ((∑ b : Fin (n - 1),
            MvPolynomial.C ((K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) *
              MvPolynomial.X (Sum.inl (h, b))) +
          MvPolynomial.C (K_inf / 2) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i)
    have hdom : MvPolyDom (shiftHyperplaneSubst i₀ y (linSubst A_int (MvPolynomial.monomial γ 1)))
        g_poly := by
      rw [hmono_eq]
      have hgen : ∀ s : Finset (Fin m),
          MvPolyDom
            (∏ h ∈ s, ∏ i : Fin n,
              ((∑ b : Fin (n - 1),
                  MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
                    MvPolynomial.X (Sum.inl (h, b))) +
                MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i))
            (∏ h ∈ s, ∏ i : Fin n,
              ((∑ b : Fin (n - 1),
                  MvPolynomial.C ((K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) *
                    MvPolynomial.X (Sum.inl (h, b))) +
                MvPolynomial.C (K_inf / 2) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using mvPolyDom_one
        | @insert h s hhs ih =>
          rw [Finset.prod_insert hhs, Finset.prod_insert hhs]
          refine mvPolyDom_mul ?_ ih
          have hinner : ∀ t : Finset (Fin n),
              MvPolyDom
                (∏ i ∈ t,
                  ((∑ b : Fin (n - 1),
                      MvPolynomial.C (∑ k : Fin n, A_int i k * y h b k) *
                        MvPolynomial.X (Sum.inl (h, b))) +
                    MvPolynomial.C (A_int i (i₀ h)) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i))
                (∏ i ∈ t,
                  ((∑ b : Fin (n - 1),
                      MvPolynomial.C ((K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) *
                        MvPolynomial.X (Sum.inl (h, b))) +
                    MvPolynomial.C (K_inf / 2) * MvPolynomial.X (Sum.inr h)) ^ γ (h, i)) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simpa using mvPolyDom_one
            | @insert i t hit iht =>
              rw [Finset.prod_insert hit, Finset.prod_insert hit]
              refine mvPolyDom_mul (mvPolyDom_pow ?_ _) iht
              refine mvPolyDom_add (mvPolyDom_sum Finset.univ _ _ fun b _ => ?_) ?_
              · intro δ
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                  MvPolynomial.coeff_X, MvPolynomial.coeff_X]
                split_ifs
                · simpa using hy_inf h b i
                · simp
              · intro δ
                rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                  MvPolynomial.coeff_X, MvPolynomial.coeff_X]
                split_ifs
                · simpa using hA_le h i
                · simp
          exact hinner Finset.univ
      exact hgen Finset.univ
    let ev : (Fin m × Fin (n - 1) ⊕ Fin m) → ℝ :=
      Sum.elim (fun _ => 1) (fun h => Real.exp (-cAbs * q h))
    have hev_pos : ∀ x, 0 ≤ ev x := by
      rintro (_ | h)
      · exact zero_le_one
      · exact (Real.exp_pos _).le
    have hcoeff_nn : ∀ δ : (Fin m × Fin (n - 1) ⊕ Fin m) →₀ ℕ, 0 ≤ g_poly.coeff δ :=
      fun δ => le_trans (abs_nonneg _) (hdom δ)
    have heval_ge : g_poly.coeff β_full * (∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h) ≤
        MvPolynomial.eval ev g_poly := by
      rw [g_poly.eval_eq]
      by_cases hmem : β_full ∈ g_poly.support
      · refine le_trans ?_ (Finset.single_le_sum (fun δ _ => mul_nonneg (hcoeff_nn δ)
          (Finset.prod_nonneg fun x _ => pow_nonneg (hev_pos x) _)) hmem)
        have hprod_ev : (∏ x ∈ β_full.support, ev x ^ β_full x) =
            ∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h := by
          change β_full.prod (fun x e => ev x ^ e) = _
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
          have h1 : (∏ x : Fin m × Fin (n - 1), ev (Sum.inl x) ^ β_full (Sum.inl x)) = 1 :=
            Finset.prod_eq_one fun x _ => by simp [ev]
          have h2 : (∏ h : Fin m, ev (Sum.inr h) ^ β_full (Sum.inr h)) =
              ∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h := by
            refine Finset.prod_congr rfl fun h _ => ?_
            have h0 : (Finsupp.mapDomain Sum.inl β) (Sum.inr h) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨_, hne⟩; cases hne
            simp [β_full, ev, h0, Finsupp.mapDomain_apply, Sum.inr_injective]
          rw [h1, one_mul, h2]
        rw [hprod_ev]
      · rw [MvPolynomial.notMem_support_iff.mp hmem, zero_mul]
        exact Finset.sum_nonneg fun δ _ =>
          mul_nonneg (hcoeff_nn δ) (Finset.prod_nonneg fun x _ => pow_nonneg (hev_pos x) _)
    have heval_le : MvPolynomial.eval ev g_poly ≤
        (∏ h : Fin m, K_inf ^ r h) *
          (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h)) := by
      have hev_g : MvPolynomial.eval ev g_poly =
          ∏ h : Fin m, ∏ i : Fin n,
            ((((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) +
              (K_inf / 2) * Real.exp (-cAbs * q h)) ^ γ (h, i) := by
        simp only [g_poly, MvPolynomial.eval_prod, MvPolynomial.eval_pow, MvPolynomial.eval_add,
          MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          ev, Sum.elim_inl, Sum.elim_inr, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        refine Finset.prod_congr rfl fun h _ => Finset.prod_congr rfl fun i _ => ?_
        ring
      rw [hev_g, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun h _ => Finset.prod_nonneg fun _ _ => by positivity)
        fun h _ => ?_
      have hfactor_le : ∀ i : Fin n,
          (((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) +
            (K_inf / 2) * Real.exp (-cAbs * q h) ≤ K_inf * Real.exp (cInf i * q h) := by
        intro i
        have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ max 1 (n : ℝ) := by
          have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.sub_le n 1
          exact this.trans (le_max_right _ _)
        have hdiv_le : ((n - 1 : ℕ) : ℝ) / (2 * max 1 (n : ℝ)) ≤ 1 / 2 := by
          have hpos : (0 : ℝ) < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
        have h1 : ((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) ≤ K_inf / 2 := by
          have hpos : (0 : ℝ) ≤ K_inf := hK_nn
          calc ((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ)))
              = K_inf * (((n - 1 : ℕ) : ℝ) / (2 * max 1 (n : ℝ))) := by ring
            _ ≤ K_inf * (1 / 2) := mul_le_mul_of_nonneg_left hdiv_le hpos
            _ = K_inf / 2 := by ring
        have hexp_le : Real.exp (-cAbs * q h) ≤ Real.exp (cInf i * q h) := by
          apply Real.exp_le_exp.mpr
          have h1' : -cAbs ≤ cInf i := (abs_le.mp (hcAbs i)).1
          exact mul_le_mul_of_nonneg_right h1' (hq h)
        calc (((n - 1 : ℕ) : ℝ) * (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h)) +
              (K_inf / 2) * Real.exp (-cAbs * q h)
            ≤ (K_inf / 2) * Real.exp (cInf i * q h) + (K_inf / 2) * Real.exp (cInf i * q h) :=
              add_le_add (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
                (mul_le_mul_of_nonneg_left hexp_le (by positivity))
          _ = K_inf * Real.exp (cInf i * q h) := by ring
      calc ∏ i : Fin n, _ ^ γ (h, i)
          ≤ ∏ i : Fin n, (K_inf * Real.exp (cInf i * q h)) ^ γ (h, i) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun i _ =>
              pow_le_pow_left₀ (by positivity) (hfactor_le i) _
        _ = K_inf ^ (∑ i : Fin n, γ (h, i)) *
              Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h) := by
            simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              ← Real.exp_nat_mul, ← Real.exp_sum]
            congr 2
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = K_inf ^ r h * Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h) := by
            rw [hHom γ hγ h]
    have hcoeff_bound : |(((shiftHyperplaneSubst i₀ y
          (linSubst A_int (MvPolynomial.monomial γ 1))).coeff β_full : ℤ) : ℝ)| ≤
        (∏ h : Fin m, K_inf ^ r h) * M_sup := by
      have hexp_pos : 0 < ∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h :=
        Finset.prod_pos fun _ _ => pow_pos (Real.exp_pos _) _
      have hexp_inv : (∏ h : Fin m, Real.exp (-cAbs * q h) ^ j h)⁻¹ =
          ∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h) := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun h _ => ?_
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; ring
      have h2 : g_poly.coeff β_full ≤
          MvPolynomial.eval ev g_poly * (∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h)) := by
        rw [← hexp_inv, le_mul_inv_iff₀ hexp_pos]
        exact heval_ge
      refine (hdom β_full).trans (h2.trans ?_)
      calc MvPolynomial.eval ev g_poly * (∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h))
          ≤ (∏ h : Fin m, K_inf ^ r h) *
              (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h)) *
              (∏ h : Fin m, Real.exp ((j h : ℝ) * cAbs * q h)) :=
            mul_le_mul_of_nonneg_right heval_le (by positivity)
        _ = (∏ h : Fin m, K_inf ^ r h) *
              (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h +
                (j h : ℝ) * cAbs * q h)) := by
            rw [mul_assoc, ← Finset.prod_mul_distrib]
            congr 1
            refine Finset.prod_congr rfl fun h _ => (Real.exp_add _ _).symm
        _ ≤ (∏ h : Fin m, K_inf ^ r h) * M_sup :=
            mul_le_mul_of_nonneg_left (hM_le γ hγ) (by positivity)
    calc |((Q.coeff γ : ℤ) : ℝ)| *
          |(((shiftHyperplaneSubst i₀ y (linSubst A_int (MvPolynomial.monomial γ 1))).coeff
              β_full : ℤ) : ℝ)|
        ≤ |((Q.coeff γ : ℤ) : ℝ)| * ((∏ h : Fin m, K_inf ^ r h) * M_sup) :=
          mul_le_mul_of_nonneg_left hcoeff_bound (abs_nonneg _)
      _ = |((Q.coeff γ : ℤ) : ℝ)| * (∏ h : Fin m, K_inf ^ r h) * M_sup := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hL1 : (∑ γ ∈ Q.support, |((Q.coeff γ : ℤ) : ℝ)|) = (polyL1Norm Q : ℝ) := by
    unfold polyL1Norm
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hL1]

end ThreePlaceBounds

section MainTheorem

private lemma real_log_add_one_le_two_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ 2 * Real.sqrt (x + 1) := by
  have hx1 : 1 ≤ x + 1 := by linarith
  have hsq : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log (Real.sqrt (x + 1)) ≤ Real.sqrt (x + 1) - 1 :=
    Real.log_le_sub_one_of_pos hsq
  have h2 : Real.log (x + 1) = 2 * Real.log (Real.sqrt (x + 1)) := by
    conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ x + 1), Real.log_pow]
    push_cast; ring
  linarith

private lemma hyperplane_finiteness_padic_bound {m n : ℕ} (hm_pos : 0 < m)
    (C : ℝ) (hC : 1 ≤ C) (cAbs : ℝ) (δ η : ℝ) (hδ : 0 < δ)
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ)) (i₀ : Fin m → Fin n)
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h) (hr_le0 : ∀ h, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (hQ_tot_eq : Q_tot = ∑ h, (r h : ℝ) * q h)
    (B_23 : Finset (Fin m → Fin n → ℕ)) (hB23_sub : B_23 ⊆ multiMono m n r)
    (hB23_bal : ∀ α' ∈ B_23, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (P : MvPolynomial (Fin m × Fin n) ℤ)
    (hP_supp : ∀ e ∈ P.support, ∃ α ∈ B_23, e = toMvMonomial α)
    (j : Fin m → ℕ)
    (hj_sum_q_le : (∑ h : Fin m, (j h : ℝ) * cAbs * q h) ≤ 2 * (m : ℝ) * η * cAbs * Q_tot)
    (β : Fin m × Fin (n - 1) →₀ ℕ)
    (p : ℕ) [Fact p.Prime] (cp : Fin n → ℝ)
    (hcp : ∀ i, cp i ≤ 0) (hcp_abs : ∀ i, |cp i| ≤ cAbs)
    (hy_p : ∀ h b i, (padicNorm p (y h b i : ℚ) : ℝ) ≤ C * Real.exp (cp i * q h)) :
    (padicNorm p (((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) P)).coeff β : ℤ) : ℚ) : ℝ) ≤
      C ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) := by
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  refine padicNorm_coeff_hyperplaneSubst_mvHasseDeriv_le p P i₀ j y cp q
    (by linarith) hy_p
    (C ^ (m * r ⟨0, hm_pos⟩) *
      Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
        (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot))
    (by positivity) (fun α hα => ?_) β
  obtain ⟨α', hα', rfl⟩ := hP_supp α hα
  have hC_ge1 : (1 : ℝ) ≤ C := hC
  have hC_prod : (∏ h : Fin m, ∏ i : Fin n,
      C ^ (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) ≤
      C ^ (m * r ⟨0, hm_pos⟩) := by
    have hsum_le : (∑ h : Fin m, ∑ i : Fin n,
        (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) ≤ m * r ⟨0, hm_pos⟩ := by
      calc (∑ h : Fin m, ∑ i : Fin n,
            (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0)))
          ≤ ∑ h : Fin m, ∑ i : Fin n, toMvMonomial α' (h, i) :=
            Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ => Nat.sub_le _ _
        _ = ∑ h : Fin m, r h := by
            refine Finset.sum_congr rfl fun h _ => ?_
            simpa [toMvMonomial] using mem_multiMono.mp (hB23_sub hα') h
        _ ≤ ∑ _h : Fin m, r ⟨0, hm_pos⟩ := by
            refine Finset.sum_le_sum fun h _ => ?_
            exact_mod_cast hr_le0 h
        _ = m * r ⟨0, hm_pos⟩ := by simp [Finset.sum_const, smul_eq_mul]
    calc (∏ h : Fin m, ∏ i : Fin n,
          C ^ (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0)))
        = C ^ (∑ h : Fin m, ∑ i : Fin n,
            (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) := by
          simp_rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ C ^ (m * r ⟨0, hm_pos⟩) := pow_le_pow_right₀ hC_ge1 hsum_le
  have hexp_prod : (∏ h : Fin m, ∏ i : Fin n,
      (Real.exp (cp i * q h)) ^
        (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) ≤
      Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
        (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) := by
    simp_rw [← Real.exp_nat_mul, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hterm_le : ∀ h : Fin m, ∀ i : Fin n,
        ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
          (cp i * q h) ≤
          (α' h i : ℝ) * cp i * q h +
            (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0) := by
      intro h i
      have hcpq : cp i * q h ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hcp i) (hq_pos h).le
      have hsub_ge : (toMvMonomial α' (h, i) : ℝ) -
            ((if i = i₀ h then j h else 0 : ℕ) : ℝ) ≤
          ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) := by
        rcases le_or_gt (if i = i₀ h then j h else 0) (toMvMonomial α' (h, i))
          with hle | hlt
        · rw [Nat.cast_sub hle]
        · rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero]
          have : ((toMvMonomial α' (h, i) : ℝ)) <
              ((if i = i₀ h then j h else 0 : ℕ) : ℝ) := by
            exact_mod_cast hlt
          linarith
      have h1 : ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
            (cp i * q h) ≤
          ((toMvMonomial α' (h, i) : ℝ) - ((if i = i₀ h then j h else 0 : ℕ) : ℝ)) *
            (cp i * q h) :=
        mul_le_mul_of_nonpos_right hsub_ge hcpq
      have h2 : -((if i = i₀ h then (j h : ℝ) else 0) * (cp i * q h)) ≤
          (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0) := by
        split_ifs
        · have hc : -cp i ≤ cAbs := neg_le.mp (abs_le.mp (hcp_abs i)).1
          have : -((j h : ℝ) * (cp i * q h)) = (j h : ℝ) * (-cp i) * q h := by ring
          nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (j h)),
            (hq_pos h).le]
        · simp
      have hto : toMvMonomial α' (h, i) = α' h i := rfl
      simp only [hto] at h1 ⊢
      split_ifs at h1 h2 ⊢
      · linarith
      · simp only [Nat.sub_zero, Nat.cast_zero, zero_mul, sub_zero, add_zero] at h1 h2 ⊢
        linarith
    have hsum_bound : (∑ h : Fin m, ∑ i : Fin n,
          ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
            (cp i * q h)) ≤
        (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h) +
          ∑ h : Fin m, (j h : ℝ) * cAbs * q h := by
      calc (∑ h : Fin m, ∑ i : Fin n,
            ((toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0) : ℕ) : ℝ) *
              (cp i * q h))
          ≤ ∑ h : Fin m, ∑ i : Fin n,
              ((α' h i : ℝ) * cp i * q h +
                (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0)) :=
            Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun i _ => hterm_le h i
        _ = (∑ h : Fin m, ∑ i : Fin n, (α' h i : ℝ) * cp i * q h) +
              ∑ h : Fin m, ∑ i : Fin n,
                (if i = i₀ h then (j h : ℝ) * cAbs * q h else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h) +
              ∑ h : Fin m, (j h : ℝ) * cAbs * q h := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun h _ => by simp
    have hbal_i : ∀ i : Fin n,
        (∑ h : Fin m, (α' h i : ℝ) * cp i * q h) ≤
          ((1 / (n : ℝ)) * cp i + δ * cAbs) * Q_tot := by
      intro i
      have hbal := hB23_bal α' hα' i
      have hsum_wt : (∑ h : Fin m, wt h * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) =
          (∑ h : Fin m, (r h : ℝ) * q h * ((α' h i : ℝ) / (r h : ℝ))) / Q_tot -
            1 / (n : ℝ) := by
        have hwt_sum : ∑ h : Fin m, wt h = 1 := by
          dsimp only [wt]
          rw [← Finset.sum_div, ← hQ_tot_eq, div_self hQ_tot_pos.ne']
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt_sum, one_mul]
        dsimp only [wt]
        congr 1
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      change (∑ h : Fin m, wt h * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) |> (|·| ≤ δ)
        at hbal
      rw [hsum_wt] at hbal
      have hlow : (1 / (n : ℝ) - δ) * Q_tot ≤
          ∑ h : Fin m, (r h : ℝ) * q h * ((α' h i : ℝ) / (r h : ℝ)) := by
        have h1 := (abs_le.mp hbal).1
        rw [← le_div_iff₀ hQ_tot_pos]
        linarith
      have heq_sum : (∑ h : Fin m, (r h : ℝ) * q h * ((α' h i : ℝ) / (r h : ℝ))) =
          ∑ h : Fin m, (α' h i : ℝ) * q h := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hr_ne : (r h : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hr_pos h)).ne'
        field_simp
      rw [heq_sum] at hlow
      have hmul_cp : (∑ h : Fin m, (α' h i : ℝ) * cp i * q h) =
          cp i * ∑ h : Fin m, (α' h i : ℝ) * q h := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      rw [hmul_cp]
      have hcp_mul := mul_le_mul_of_nonpos_left hlow (hcp i)
      have hneg_cp : -cp i ≤ cAbs := neg_le.mp (abs_le.mp (hcp_abs i)).1
      calc cp i * ∑ h : Fin m, (α' h i : ℝ) * q h
          ≤ cp i * ((1 / (n : ℝ) - δ) * Q_tot) := hcp_mul
        _ = (1 / (n : ℝ)) * cp i * Q_tot + (-cp i) * δ * Q_tot := by ring
        _ ≤ (1 / (n : ℝ)) * cp i * Q_tot + cAbs * δ * Q_tot := by
            have : (-cp i) * δ * Q_tot ≤ cAbs * δ * Q_tot :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hneg_cp hδ.le)
                hQ_tot_pos.le
            linarith
        _ = ((1 / (n : ℝ)) * cp i + δ * cAbs) * Q_tot := by ring
    have hsum_i : (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h) ≤
        ((1 / (n : ℝ)) * (∑ i : Fin n, cp i) + (n : ℝ) * δ * cAbs) * Q_tot := by
      calc (∑ i : Fin n, ∑ h : Fin m, (α' h i : ℝ) * cp i * q h)
          ≤ ∑ i : Fin n, ((1 / (n : ℝ)) * cp i + δ * cAbs) * Q_tot :=
            Finset.sum_le_sum fun i _ => hbal_i i
        _ = ((1 / (n : ℝ)) * (∑ i : Fin n, cp i) + (n : ℝ) * δ * cAbs) * Q_tot := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith [hsum_bound, hsum_i, hj_sum_q_le]
  calc (∏ h : Fin m, ∏ i : Fin n,
        (C * Real.exp (cp i * q h)) ^
          (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0)))
      = (∏ h : Fin m, ∏ i : Fin n,
          C ^ (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) *
        (∏ h : Fin m, ∏ i : Fin n,
          (Real.exp (cp i * q h)) ^
            (toMvMonomial α' (h, i) - (if i = i₀ h then j h else 0))) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ ≤ C ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cp i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
        mul_le_mul hC_prod hexp_prod (by positivity) (by positivity)

private lemma hyperplane_finiteness_inf_bound {m n : ℕ} (hm_pos : 0 < m) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (cInf : Fin n → ℝ) (C : ℝ) (hC : 1 ≤ C)
    (D_A : ℕ) (A_int B_int : Matrix (Fin n) (Fin n) ℤ)
    (hA_int_eq : ∀ i j : Fin n, (A_int i j : ℚ) = (D_A : ℚ) * A i j)
    (hA_int_det : A_int.det ≠ 0) (hBA_int : B_int * A_int = A_int.det • 1)
    (cAbs : ℝ) (hcInf_abs : ∀ i, |cInf i| ≤ cAbs)
    (δ η : ℝ) (hδ : 0 < δ)
    (A_int_max : ℕ) (hA_max : ∀ p : Fin n × Fin n, (A_int p.1 p.2).natAbs ≤ A_int_max)
    (K_inf : ℝ) (hK_inf_ge1 : 1 ≤ K_inf) (hK_inf_nn : 0 ≤ K_inf)
    (hK_inf_ge : 2 * (n : ℝ) * (D_A : ℝ) * C + 2 * (A_int_max : ℝ) ≤ K_inf)
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (hy_inf : ∀ h b i, |∑ j, (A i j : ℝ) * (y h b j : ℝ)| ≤ C * Real.exp (cInf i * q h))
    (i₀ : Fin m → Fin n)
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h) (hr_le0 : ∀ h, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (hQ_tot_eq : Q_tot = ∑ h, (r h : ℝ) * q h)
    (B_Inf : Finset (Fin m → Fin n → ℕ))
    (hBInf_bal : ∀ γ' ∈ B_Inf, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (P : MvPolynomial (Fin m × Fin n) ℤ) (hP_hom : IsMultiHomogeneous r P)
    (hQ_supp : ∀ γ ∈ (linSubst B_int P).support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m)
    (j : Fin m → ℕ)
    (hj_sum_q_le : (∑ h : Fin m, (j h : ℝ) * cAbs * q h) ≤ 2 * (m : ℝ) * η * cAbs * Q_tot)
    (β : Fin m × Fin (n - 1) →₀ ℕ) :
    let Q := linSubst B_int P
    let D := mvHasseDeriv (pureIndex i₀ j) P
    let val : ℤ := (hyperplaneSubst y D).coeff β
    |(val : ℝ)| ≤
      (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) := by
  intro Q D val
  have hQ_hom : IsMultiHomogeneous r Q := linSubst_multiHomogeneous B_int r P hP_hom
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  have hdet_ne : A_int.det ^ (∑ h : Fin m, r h) ≠ 0 := pow_ne_zero _ hA_int_det
  have hdet_ge1 : (1 : ℝ) ≤ |((A_int.det ^ (∑ h : Fin m, r h) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hdet_ne
  have hcomp_deriv : MvPolynomial.C (A_int.det ^ (∑ h : Fin m, r h)) * D =
      mvHasseDeriv (pureIndex i₀ j) (linSubst A_int Q) := by
    have hcomp := linSubst_comp_hom A_int B_int hBA_int r P hP_hom
    dsimp only [Q, D]
    rw [hcomp, mvHasseDeriv_C_mul]
  have hval_le : |(val : ℝ)| ≤
      |(↑((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j)
        (linSubst A_int Q))).coeff β) : ℝ)| := by
    calc |(val : ℝ)|
        ≤ |((A_int.det ^ (∑ h : Fin m, r h) : ℤ) : ℝ)| * |(val : ℝ)| :=
          le_mul_of_one_le_left (abs_nonneg _) hdet_ge1
      _ = |((A_int.det ^ (∑ h : Fin m, r h) * val : ℤ) : ℝ)| := by
          push_cast; rw [abs_mul]
      _ = |(↑((hyperplaneSubst y (mvHasseDeriv (pureIndex i₀ j) (linSubst A_int Q))).coeff β) :
          ℝ)| := by
          congr 2
          dsimp only [val, hyperplaneSubst]
          rw [← hcomp_deriv, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.coeff_C_mul]
  have hy_inf_A : ∀ h b i, |((∑ k : Fin n, A_int i k * y h b k : ℤ) : ℝ)| ≤
      (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h) := by
    intro h b i
    have hcast : ((∑ k : Fin n, A_int i k * y h b k : ℤ) : ℝ) =
        (D_A : ℝ) * ∑ k : Fin n, (A i k : ℝ) * (y h b k : ℝ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hAeq := hA_int_eq i k
      have hAeqR : (A_int i k : ℝ) = (D_A : ℝ) * (A i k : ℝ) := by exact_mod_cast hAeq
      rw [hAeqR]; ring
    rw [hcast, abs_mul]
    have hDA_nn : |(D_A : ℝ)| = (D_A : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [hDA_nn]
    have hK_div : (D_A : ℝ) * C ≤ K_inf / (2 * max 1 (n : ℝ)) := by
      have hmax_eq : max 1 (n : ℝ) = (n : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : 1 ≤ n))
      rw [hmax_eq, le_div_iff₀ (by positivity)]
      have hle : 2 * (n : ℝ) * (D_A : ℝ) * C ≤ K_inf :=
        le_trans (le_add_of_nonneg_right (by positivity)) hK_inf_ge
      linarith
    calc (D_A : ℝ) * |∑ k : Fin n, (A i k : ℝ) * (y h b k : ℝ)|
        ≤ (D_A : ℝ) * (C * Real.exp (cInf i * q h)) :=
          mul_le_mul_of_nonneg_left (hy_inf h b i) (Nat.cast_nonneg _)
      _ = ((D_A : ℝ) * C) * Real.exp (cInf i * q h) := by ring
      _ ≤ (K_inf / (2 * max 1 (n : ℝ))) * Real.exp (cInf i * q h) :=
          mul_le_mul_of_nonneg_right hK_div (Real.exp_pos _).le
  have hA_le : ∀ h i, |(A_int i (i₀ h) : ℝ)| ≤ K_inf / 2 := by
    intro h i
    have h1 : (A_int i (i₀ h)).natAbs ≤ A_int_max := hA_max (i, i₀ h)
    have h2 : |(A_int i (i₀ h) : ℝ)| ≤ (A_int_max : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast h1
    have h3 : 2 * (A_int_max : ℝ) ≤ K_inf :=
      le_trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith [hC]))) hK_inf_ge
    linarith
  let M_inf : ℝ := Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
    (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)
  have hsup_le : ∀ γ ∈ Q.support,
      (∏ h : Fin m, Real.exp ((∑ i : Fin n, (γ (h, i) : ℝ) * cInf i) * q h +
        (j h : ℝ) * cAbs * q h)) ≤ M_inf := by
    intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := hQ_supp γ hγ
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum_split : (∑ h : Fin m, ((∑ i : Fin n, (toMvMonomial γ' (h, i) : ℝ) * cInf i) * q h +
          (j h : ℝ) * cAbs * q h)) =
        (∑ i : Fin n, ∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) +
          ∑ h : Fin m, (j h : ℝ) * cAbs * q h := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => by
        simp [toMvMonomial]
    rw [hsum_split]
    have hbal_i : ∀ i : Fin n,
        (∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) ≤
          ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot := by
      intro i
      have hbal := hBInf_bal γ' hγ' i
      have hsum_wt : (∑ h : Fin m, wt h * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) =
          (∑ h : Fin m, (r h : ℝ) * q h * ((γ' h i : ℝ) / (r h : ℝ))) / Q_tot - 1 / (n : ℝ) := by
        have hwt_sum : ∑ h : Fin m, wt h = 1 := by
          dsimp only [wt]
          rw [← Finset.sum_div, ← hQ_tot_eq, div_self hQ_tot_pos.ne']
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hwt_sum, one_mul]
        dsimp only [wt]
        congr 1
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      change (∑ h : Fin m, wt h * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))) |> (|·| ≤ δ) at hbal
      rw [hsum_wt] at hbal
      have heq_sum : (∑ h : Fin m, (r h : ℝ) * q h * ((γ' h i : ℝ) / (r h : ℝ))) =
          ∑ h : Fin m, (γ' h i : ℝ) * q h := by
        refine Finset.sum_congr rfl fun h _ => ?_
        have hr_ne : (r h : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hr_pos h)).ne'
        field_simp
      have hlow : (1 / (n : ℝ) - δ) * Q_tot ≤ ∑ h : Fin m, (γ' h i : ℝ) * q h := by
        rw [← heq_sum, ← le_div_iff₀ hQ_tot_pos]
        linarith [(abs_le.mp hbal).1]
      have hhigh : ∑ h : Fin m, (γ' h i : ℝ) * q h ≤ (1 / (n : ℝ) + δ) * Q_tot := by
        rw [← heq_sum, ← div_le_iff₀ hQ_tot_pos]
        linarith [(abs_le.mp hbal).2]
      have hmul_c : (∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) =
          cInf i * ∑ h : Fin m, (γ' h i : ℝ) * q h := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
      rw [hmul_c]
      rcases le_or_gt 0 (cInf i) with hc0 | hc0
      · have h1 := mul_le_mul_of_nonneg_left hhigh hc0
        have hc_abs : cInf i ≤ cAbs := le_trans (le_abs_self _) (hcInf_abs i)
        calc cInf i * ∑ h : Fin m, (γ' h i : ℝ) * q h
            ≤ cInf i * ((1 / (n : ℝ) + δ) * Q_tot) := h1
          _ = (1 / (n : ℝ)) * cInf i * Q_tot + cInf i * δ * Q_tot := by ring
          _ ≤ (1 / (n : ℝ)) * cInf i * Q_tot + cAbs * δ * Q_tot := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_abs hδ.le)
                hQ_tot_pos.le
              linarith
          _ = ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot := by ring
      · have h1 := mul_le_mul_of_nonpos_left hlow hc0.le
        have hc_abs : -cInf i ≤ cAbs := neg_le.mp (abs_le.mp (hcInf_abs i)).1
        calc cInf i * ∑ h : Fin m, (γ' h i : ℝ) * q h
            ≤ cInf i * ((1 / (n : ℝ) - δ) * Q_tot) := h1
          _ = (1 / (n : ℝ)) * cInf i * Q_tot + (-cInf i) * δ * Q_tot := by ring
          _ ≤ (1 / (n : ℝ)) * cInf i * Q_tot + cAbs * δ * Q_tot := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_abs hδ.le)
                hQ_tot_pos.le
              linarith
          _ = ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot := by ring
    have hsum_i : (∑ i : Fin n, ∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h) ≤
        ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs) * Q_tot := by
      calc (∑ i : Fin n, ∑ h : Fin m, (γ' h i : ℝ) * cInf i * q h)
          ≤ ∑ i : Fin n, ((1 / (n : ℝ)) * cInf i + δ * cAbs) * Q_tot :=
            Finset.sum_le_sum fun i _ => hbal_i i
        _ = ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs) * Q_tot := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith [hsum_i, hj_sum_q_le]
  have hcoeff_le := abs_coeff_hyperplaneSubst_mvHasseDeriv_linSubst_le A_int Q r hQ_hom i₀ j y
    cInf q (fun h => (hq_pos h).le) hcInf_abs hK_inf_nn hy_inf_A hA_le
    M_inf (by positivity) hsup_le β
  have hK_prod : (∏ h : Fin m, K_inf ^ r h) ≤ K_inf ^ (m * r ⟨0, hm_pos⟩) := by
    rw [Finset.prod_pow_eq_pow_sum]
    refine pow_le_pow_right₀ hK_inf_ge1 ?_
    calc ∑ h : Fin m, r h ≤ ∑ _h : Fin m, r ⟨0, hm_pos⟩ :=
          Finset.sum_le_sum fun h _ => by exact_mod_cast hr_le0 h
      _ = m * r ⟨0, hm_pos⟩ := by simp [Finset.sum_const, smul_eq_mul]
  refine hval_le.trans (hcoeff_le.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hK_prod (Nat.cast_nonneg _)) (by positivity)

private lemma hyperplane_finiteness_eval {m n : ℕ} (hm_pos : 0 < m) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (cInf c2 c3 : Fin n → ℝ)
    (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (C : ℝ) (hC : 1 ≤ C)
    (ρ : ℝ) (hρ : 0 < ρ) (hρ_eq : ρ = -(∑ i, cInf i + ∑ i, c2 i + ∑ i, c3 i))
    (D_A : ℕ) (A_int B_int : Matrix (Fin n) (Fin n) ℤ)
    (hA_int_eq : ∀ i j : Fin n, (A_int i j : ℚ) = (D_A : ℚ) * A i j)
    (hA_int_det : A_int.det ≠ 0)
    (hBA_int : B_int * A_int = A_int.det • 1)
    (cAbs : ℝ) (hcAbs_nn : 0 ≤ cAbs)
    (hcInf_abs : ∀ i, |cInf i| ≤ cAbs) (hc2_abs : ∀ i, |c2 i| ≤ cAbs)
    (hc3_abs : ∀ i, |c3 i| ≤ cAbs)
    (δ : ℝ) (hδ : 0 < δ) (hδ_eq : δ = ρ / (12 * (n : ℝ) * (n : ℝ) * (cAbs + 1)))
    (η : ℝ) (hη_le : η ≤ ρ / (24 * (n : ℝ) * (m : ℝ) * (cAbs + 1)))
    (C_B : ℕ) (hCB_pos : 1 ≤ C_B)
    (hCB_eq : C_B = max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (B_int j i).natAbs))
    (A_int_max : ℕ) (hA_max : ∀ p : Fin n × Fin n, (A_int p.1 p.2).natAbs ≤ A_int_max)
    (K_inf : ℝ) (hK_inf_ge1 : 1 ≤ K_inf) (hK_inf_nn : 0 ≤ K_inf)
    (hK_inf_ge : 2 * (n : ℝ) * (D_A : ℝ) * C + 2 * (A_int_max : ℝ) ≤ K_inf)
    (C_pre : ℝ) (hC_pre_pos : 0 < C_pre)
    (hC_pre_eq : C_pre = 2 * (m : ℝ) * Real.log (C_B : ℝ) +
      3 * (m : ℝ) * Real.log (C * K_inf) + 4 * (m : ℝ) + 2)
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (hq_Cpre : 8 * (n : ℝ) * C_pre / ρ ≤ q ⟨0, hm_pos⟩)
    (y : Fin m → Fin (n - 1) → (Fin n → ℤ))
    (hli : ∀ h, LinearIndependent ℚ (fun b i => (y h b i : ℚ)))
    (hy_inf : ∀ h b i, |∑ j, (A i j : ℝ) * (y h b j : ℝ)| ≤ C * Real.exp (cInf i * q h))
    (hy_2 : ∀ h b i, (padicNorm 2 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q h))
    (hy_3 : ∀ h b i, (padicNorm 3 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q h))
    (w : Fin m → Fin n → ℤ) (hw_orth : ∀ h b, ∑ i, w h i * y h b i = 0)
    (i₀ : Fin m → Fin n) (hw_nz : ∀ h, w h (i₀ h) ≠ 0)
    (Q_num : ℝ) (hQ_num_pos : 0 < Q_num)
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h)
    (hr_le0 : ∀ h, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (hrq_le : ∀ h, (r h : ℝ) * q h ≤ Q_num)
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (hQ_tot_eq : Q_tot = ∑ h, (r h : ℝ) * q h)
    (hQ_tot_ge : (m : ℝ) * Q_num / 2 ≤ Q_tot)
    (B_23 B_Inf : Finset (Fin m → Fin n → ℕ))
    (hB23_sub : B_23 ⊆ multiMono m n r)
    (hB23_bal : ∀ α' ∈ B_23, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (hBInf_bal : ∀ γ' ∈ B_Inf, ∀ i : Fin n,
      |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ)
    (P : MvPolynomial (Fin m × Fin n) ℤ) (hP0 : P ≠ 0)
    (hP_hom : IsMultiHomogeneous r P)
    (hP_supp : ∀ e ∈ P.support, ∃ α ∈ B_23, e = toMvMonomial α)
    (hQ_supp : ∀ γ ∈ (linSubst B_int P).support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m)
    (hlogP_le : Real.log (polyL1Norm P : ℝ) ≤
      (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ))
    (j : Fin m → ℕ) (hj_sum : (∑ h : Fin m, (j h : ℝ) / (r h : ℝ)) ≤ 2 * (m : ℝ) * η)
    (x_rat : Fin m → Fin n → ℚ) (hx_orth : ∀ h, ∑ i, (w h i : ℚ) * x_rat h i = 0)
    (hx_ne : MvPolynomial.aeval (fun p : Fin m × Fin n => x_rat p.1 p.2)
      (mvHasseDeriv (pureIndex i₀ j) P) ≠ 0) : False := by
  let Q : MvPolynomial (Fin m × Fin n) ℤ := linSubst B_int P
  have hQ_hom : IsMultiHomogeneous r Q :=
    linSubst_multiHomogeneous B_int r P hP_hom
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  let D := mvHasseDeriv (pureIndex i₀ j) P
  let R_poly : MvPolynomial (Fin m × Fin (n - 1)) ℤ := hyperplaneSubst y D
  have hR_ne : R_poly ≠ 0 := by
    have hx_span : ∀ h : Fin m,
        x_rat h ∈ Submodule.span ℚ (Set.range (fun b i => (y h b i : ℚ))) := by
      intro h
      have hker : x_rat h ∈ LinearMap.ker (dotLinear (w h)) := by
        rw [LinearMap.mem_ker]; exact hx_orth h
      have hw_ne : w h ≠ 0 := fun heq => hw_nz h (congr_fun heq (i₀ h))
      rwa [span_eq_ker_dotLinear hn (y h) (hli h) (w h) hw_ne (hw_orth h)]
    have hex_t : ∀ h : Fin m, ∃ t : Fin (n - 1) → ℚ,
        ∀ i : Fin n, x_rat h i = ∑ b : Fin (n - 1), t b * (y h b i : ℚ) := by
      intro h
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hx_span h)
      refine ⟨c, fun i => ?_⟩
      have hci : (∑ b ∈ c.support, (c b • fun i_1 : Fin n => (y h b i_1 : ℚ))) i = x_rat h i :=
        congrFun hc i
      rw [Finset.sum_apply] at hci
      simp only [Pi.smul_apply, smul_eq_mul] at hci
      rw [← hci]
      exact Finset.sum_subset (f := fun b : Fin (n - 1) => c b * (y h b i : ℚ))
        (Finset.subset_univ c.support) fun b _ hb => by
          rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
    choose t ht using hex_t
    have heval_eq : MvPolynomial.aeval (fun p : Fin m × Fin (n - 1) => t p.1 p.2) R_poly =
        MvPolynomial.aeval (fun p : Fin m × Fin n => x_rat p.1 p.2) D := by
      dsimp only [R_poly, hyperplaneSubst]
      induction D using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p u hp =>
        simp only [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, map_sum]
        rw [hp]
        congr 1
        rw [ht u.1 u.2]
        refine Finset.sum_congr rfl fun b _ => by simp [mul_comm]
    intro h0
    apply hx_ne
    rw [← heval_eq, h0, map_zero]
  obtain ⟨β, hβ⟩ := MvPolynomial.support_nonempty.mpr hR_ne
  let val : ℤ := R_poly.coeff β
  have hval_ne : val ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
  have hprod_ge : 1 ≤ |(val : ℝ)| * (padicNorm 2 (val : ℚ) : ℝ) * (padicNorm 3 (val : ℚ) : ℝ) :=
    int_three_place_prod_ge_one val hval_ne
  have hj_le_all : ∀ h : Fin m, (j h : ℝ) ≤ 2 * (m : ℝ) * η * (r h : ℝ) := by
    intro h
    have h1 : (j h : ℝ) / (r h : ℝ) ≤ ∑ h' : Fin m, (j h' : ℝ) / (r h' : ℝ) :=
      Finset.single_le_sum (f := fun h' : Fin m => (j h' : ℝ) / (r h' : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ h)
    have h2 : (j h : ℝ) / (r h : ℝ) ≤ 2 * (m : ℝ) * η := h1.trans hj_sum
    have hr_posR : (0 : ℝ) < (r h : ℝ) := Nat.cast_pos.mpr (hr_pos h)
    rwa [div_le_iff₀ hr_posR] at h2
  have hj_sum_q_le : (∑ h : Fin m, (j h : ℝ) * cAbs * q h) ≤ 2 * (m : ℝ) * η * cAbs * Q_tot := by
    calc (∑ h : Fin m, (j h : ℝ) * cAbs * q h)
        ≤ ∑ h : Fin m, (2 * (m : ℝ) * η * (r h : ℝ)) * cAbs * q h := by
          refine Finset.sum_le_sum fun h _ => ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hj_le_all h) hcAbs_nn) (hq_pos h).le
      _ = 2 * (m : ℝ) * η * cAbs * Q_tot := by
          rw [hQ_tot_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
  have h2_bound : (padicNorm 2 (val : ℚ) : ℝ) ≤
      C ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
    hyperplane_finiteness_padic_bound hm_pos C hC cAbs δ η hδ q hq_pos y i₀ r hr_pos hr_le0
      Q_tot hQ_tot_pos hQ_tot_eq B_23 hB23_sub hB23_bal P hP_supp j hj_sum_q_le β 2 c2 hc2 hc2_abs
      hy_2
  have h3_bound : (padicNorm 3 (val : ℚ) : ℝ) ≤
      C ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
    hyperplane_finiteness_padic_bound hm_pos C hC cAbs δ η hδ q hq_pos y i₀ r hr_pos hr_le0
      Q_tot hQ_tot_pos hQ_tot_eq B_23 hB23_sub hB23_bal P hP_supp j hj_sum_q_le β 3 c3 hc3 hc3_abs
      hy_3
  have hinf_bound : |(val : ℝ)| ≤
      (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
        Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
          (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) :=
    hyperplane_finiteness_inf_bound hm_pos hn A cInf C hC D_A A_int B_int hA_int_eq hA_int_det
      hBA_int cAbs hcInf_abs δ η hδ A_int_max hA_max K_inf hK_inf_ge1 hK_inf_nn hK_inf_ge q hq_pos y
      hy_inf i₀ r hr_pos hr_le0 Q_tot hQ_tot_pos hQ_tot_eq B_Inf hBInf_bal P hP_hom hQ_supp j
      hj_sum_q_le β
  have hQ_l1 : (polyL1Norm Q : ℝ) ≤ (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) := by
    have h1 := polyL1Norm_linSubst_le B_int r P hP_hom
    dsimp only at h1
    rw [← hCB_eq] at h1
    have h2 : ((polyL1Norm P * C_B ^ (∑ h : Fin m, r h) : ℕ) : ℝ) ≤
        (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) := by
      push_cast
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hCB_pos) ?_)
        (Nat.cast_nonneg _)
      calc ∑ h : Fin m, r h ≤ ∑ _h : Fin m, r ⟨0, hm_pos⟩ :=
            Finset.sum_le_sum fun h _ => by exact_mod_cast hr_le0 h
        _ = m * r ⟨0, hm_pos⟩ := by simp [Finset.sum_const, smul_eq_mul]
    exact (Nat.cast_le.mpr h1).trans h2
  have hpref_le : (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
      C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩) ≤
      Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) := by
    have hP_pos : (0 : ℝ) < (polyL1Norm P : ℝ) := Nat.cast_pos.mpr ((polyL1Norm_pos_iff P).mpr hP0)
    have hCK_ge1 : 1 ≤ C * K_inf := by nlinarith
    have hC_le_CK : C ≤ C * K_inf := le_mul_of_one_le_right (by linarith) hK_inf_ge1
    have hK_le_CK : K_inf ≤ C * K_inf := le_mul_of_one_le_left hK_inf_nn hC
    have hprod_le : (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
        C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩) ≤
        (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
          (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := by
      calc (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
            C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)
          ≤ ((polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩)) *
              (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) *
              (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) * (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) := by
            gcongr
        _ = (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
              (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := by
            have hpow3 : (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) * (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) *
                (C * K_inf) ^ (m * r ⟨0, hm_pos⟩) =
                (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
            rw [← hpow3]; ring
    have hlog_tot : Real.log ((polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
        (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩))) ≤ C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
      have hCB_posR : (0 : ℝ) < (C_B : ℝ) := by exact_mod_cast hCB_pos
      have hCK_pos : 0 < C * K_inf := by positivity
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      have h1 : Real.log (polyL1Norm P : ℝ) +
          (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) * Real.log (C_B : ℝ) +
          3 * ((m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ)) * Real.log (C * K_inf) ≤
          (2 + 2 * (m : ℝ) * Real.log (C_B : ℝ) + 3 * (m : ℝ) * Real.log (C * K_inf)) *
            (r ⟨0, hm_pos⟩ : ℝ) := by
        linarith [hlogP_le]
      have h2 : (2 + 2 * (m : ℝ) * Real.log (C_B : ℝ) + 3 * (m : ℝ) * Real.log (C * K_inf)) *
          (r ⟨0, hm_pos⟩ : ℝ) ≤ C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        rw [hC_pre_eq]
        linarith [show (0 : ℝ) ≤ 4 * (m : ℝ) by positivity]
      exact h1.trans h2
    calc (polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
          C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)
        ≤ (polyL1Norm P : ℝ) * (C_B : ℝ) ^ (m * r ⟨0, hm_pos⟩) *
            (C * K_inf) ^ (3 * (m * r ⟨0, hm_pos⟩)) := hprod_le
      _ ≤ Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) :=
          (Real.log_le_iff_le_exp (by positivity)).mp hlog_tot
  have hexp_total : ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs +
        2 * (m : ℝ) * η * cAbs) +
      ((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) +
      ((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) + (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) ≤
      -(ρ / (2 * (n : ℝ))) := by
    have hsum_eq : (1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
        (1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (1 / (n : ℝ)) * (∑ i : Fin n, c3 i) =
        -(ρ / (n : ℝ)) := by
      rw [hρ_eq]; ring
    have hδ_bound : 3 * (n : ℝ) * δ * cAbs ≤ ρ / (4 * (n : ℝ)) := by
      rw [hδ_eq]
      have hc_le : cAbs / (cAbs + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc 3 * (n : ℝ) * (ρ / (12 * (n : ℝ) * (n : ℝ) * (cAbs + 1))) * cAbs
          = (ρ / (4 * (n : ℝ))) * (cAbs / (cAbs + 1)) := by field_simp; ring
        _ ≤ (ρ / (4 * (n : ℝ))) * 1 := mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = ρ / (4 * (n : ℝ)) := mul_one _
    have hη_bound : 6 * (m : ℝ) * η * cAbs ≤ ρ / (4 * (n : ℝ)) := by
      have hc_le : cAbs / (cAbs + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      calc 6 * (m : ℝ) * η * cAbs
          ≤ 6 * (m : ℝ) * (ρ / (24 * (n : ℝ) * (m : ℝ) * (cAbs + 1))) * cAbs := by
            gcongr
        _ = (ρ / (4 * (n : ℝ))) * (cAbs / (cAbs + 1)) := by field_simp; ring
        _ ≤ (ρ / (4 * (n : ℝ))) * 1 := mul_le_mul_of_nonneg_left hc_le (by positivity)
        _ = ρ / (4 * (n : ℝ)) := mul_one _
    calc ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs +
            2 * (m : ℝ) * η * cAbs) +
          ((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (n : ℝ) * δ * cAbs +
            2 * (m : ℝ) * η * cAbs) +
          ((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) + (n : ℝ) * δ * cAbs +
            2 * (m : ℝ) * η * cAbs)
        = ((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
            (1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
            (1 / (n : ℝ)) * (∑ i : Fin n, c3 i)) +
          (3 * (n : ℝ) * δ * cAbs) + (6 * (m : ℝ) * η * cAbs) := by ring
      _ ≤ -(ρ / (n : ℝ)) + ρ / (4 * (n : ℝ)) + ρ / (4 * (n : ℝ)) :=
          add_le_add (add_le_add hsum_eq.le hδ_bound) hη_bound
      _ = -(ρ / (2 * (n : ℝ))) := by ring
  have hprod_lt : |(val : ℝ)| * (padicNorm 2 (val : ℚ) : ℝ) * (padicNorm 3 (val : ℚ) : ℝ) < 1 := by
    have h2_nn : (0 : ℝ) ≤ (padicNorm 2 (val : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have h3_nn : (0 : ℝ) ≤ (padicNorm 3 (val : ℚ) : ℝ) := by exact_mod_cast padicNorm.nonneg _
    have hmul_3 := mul_le_mul (mul_le_mul hinf_bound h2_bound h2_nn (by positivity))
      h3_bound h3_nn (by positivity)
    have hrearr : ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
        (C ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
        (C ^ (m * r ⟨0, hm_pos⟩) *
          Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
            (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) ≤
        Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) * Real.exp (-(ρ / (2 * (n : ℝ))) * Q_tot) := by
      have heq_lhs : ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
            Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
              (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
          (C ^ (m * r ⟨0, hm_pos⟩) *
            Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
              (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
          (C ^ (m * r ⟨0, hm_pos⟩) *
            Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
              (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) =
          ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
            C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)) *
          Real.exp ((((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) + (n : ℝ) * δ * cAbs +
              2 * (m : ℝ) * η * cAbs) +
            ((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) + (n : ℝ) * δ * cAbs +
              2 * (m : ℝ) * η * cAbs) +
            ((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) + (n : ℝ) * δ * cAbs +
              2 * (m : ℝ) * η * cAbs)) * Q_tot) := by
        calc ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
            (C ^ (m * r ⟨0, hm_pos⟩) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) *
            (C ^ (m * r ⟨0, hm_pos⟩) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot))
            = ((polyL1Norm Q : ℝ) * K_inf ^ (m * r ⟨0, hm_pos⟩) *
                C ^ (m * r ⟨0, hm_pos⟩) * C ^ (m * r ⟨0, hm_pos⟩)) *
              (Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, cInf i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c2 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot) *
              Real.exp (((1 / (n : ℝ)) * (∑ i : Fin n, c3 i) +
                (n : ℝ) * δ * cAbs + 2 * (m : ℝ) * η * cAbs) * Q_tot)) := by ring
          _ = _ := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2; ring
      rw [heq_lhs]
      refine mul_le_mul hpref_le ?_ (by positivity) (by positivity)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_total hQ_tot_pos.le)
    have hQ_tot_ge_r0 : (r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ / 2 ≤ Q_tot := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have h1 : Q_num / 2 ≤ (m : ℝ) * Q_num / 2 := by
        have h1' : Q_num ≤ (m : ℝ) * Q_num := le_mul_of_one_le_left hQ_num_pos.le hm1
        exact div_le_div_of_nonneg_right h1' zero_le_two
      have h2 : (r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ / 2 ≤ Q_num / 2 :=
        div_le_div_of_nonneg_right (hrq_le ⟨0, hm_pos⟩) zero_le_two
      exact h2.trans (h1.trans hQ_tot_ge)
    have hexp_neg : C_pre * (r ⟨0, hm_pos⟩ : ℝ) + -(ρ / (2 * (n : ℝ))) * Q_tot < 0 := by
      have h1 : 8 * (n : ℝ) * C_pre ≤ ρ * q ⟨0, hm_pos⟩ := by
        rw [div_le_iff₀ hρ] at hq_Cpre
        linarith only [hq_Cpre]
      have h2 : 4 * (n : ℝ) * C_pre * (r ⟨0, hm_pos⟩ : ℝ) ≤ ρ * Q_tot := by
        calc 4 * (n : ℝ) * C_pre * (r ⟨0, hm_pos⟩ : ℝ)
            = (8 * (n : ℝ) * C_pre) * (r ⟨0, hm_pos⟩ : ℝ) / 2 := by ring
          _ ≤ (ρ * q ⟨0, hm_pos⟩) * (r ⟨0, hm_pos⟩ : ℝ) / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (r ⟨0, hm_pos⟩))) zero_le_two
          _ = ρ * ((r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ / 2) := by ring
          _ ≤ ρ * Q_tot := mul_le_mul_of_nonneg_left hQ_tot_ge_r0 hρ.le
      have h3 : 2 * C_pre * (r ⟨0, hm_pos⟩ : ℝ) ≤ (ρ / (2 * (n : ℝ))) * Q_tot := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
        have h2' : 2 * C_pre * (r ⟨0, hm_pos⟩ : ℝ) * (2 * (n : ℝ)) =
            4 * (n : ℝ) * C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by ring
        linarith only [h2, h2']
      have hr0_pos : (0 : ℝ) < (r ⟨0, hm_pos⟩ : ℝ) := Nat.cast_pos.mpr (hr_pos ⟨0, hm_pos⟩)
      have hC_r0_pos : 0 < C_pre * (r ⟨0, hm_pos⟩ : ℝ) := mul_pos hC_pre_pos hr0_pos
      linarith only [h3, hC_r0_pos]
    calc |(val : ℝ)| * (padicNorm 2 (val : ℚ) : ℝ) * (padicNorm 3 (val : ℚ) : ℝ)
        ≤ Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) * Real.exp (-(ρ / (2 * (n : ℝ))) * Q_tot) :=
          hmul_3.trans hrearr
      _ = Real.exp (C_pre * (r ⟨0, hm_pos⟩ : ℝ) + -(ρ / (2 * (n : ℝ))) * Q_tot) :=
          (Real.exp_add _ _).symm
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  linarith [hprod_ge, hprod_lt]

private lemma hyperplane_finiteness_seq {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (_hc2 : ∀ i, c2 i ≤ 0) (_hc3 : ∀ i, c3 i ≤ 0)
    (_hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C)
    (hcontra : ∀ S : Finset (Submodule ℚ (Fin n → ℚ)), (∀ W ∈ S, W ≠ ⊤) →
      ∃ q ≥ 0, ∃ y : Fin (n - 1) → (Fin n → ℤ),
        LinearIndependent ℚ (fun b i => (y b i : ℚ)) ∧
        (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) ∧
        (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) ∧
        (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) ∧
        Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∉ S)
    (E_exc : Finset (Submodule ℚ (Fin n → ℚ))) (hE_exc : ∀ W ∈ E_exc, W ≠ ⊤)
    (ρ K Q₀ step_q : ℝ) (hQ₀_pos : 0 < Q₀)
    (hdich : ∀ (q : ℝ), 0 ≤ q → ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
      LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
      (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
      (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
      (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
      Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ E_exc ∨
      ∃ w : Fin n → ℤ,
        Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
        (∀ b, ∑ i, w i * y b i = 0) ∧
        ρ * q / 4 - K ≤ Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (q : Fin k → ℝ) (y : Fin k → Fin (n - 1) → (Fin n → ℤ)) (w : Fin k → Fin n → ℤ),
      (∀ h, Q₀ ≤ q h ∧ 0 ≤ q h) ∧
      (∀ h : Fin (k - 1), step_q * q ⟨h.1, by omega⟩ ≤ q ⟨h.1 + 1, by omega⟩) ∧
      (∀ h, LinearIndependent ℚ (fun b i => (y h b i : ℚ))) ∧
      (∀ h b i, |∑ j, (A i j : ℝ) * (y h b j : ℝ)| ≤ C * Real.exp (cInf i * q h)) ∧
      (∀ h b i, (padicNorm 2 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q h)) ∧
      (∀ h b i, (padicNorm 3 (y h b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q h)) ∧
      (∀ h, Finset.univ.gcd (fun i => (w h i).natAbs) = 1) ∧
      (∀ h b, ∑ i, w h i * y h b i = 0) ∧
      (∀ h, ρ * q h / 4 - K ≤
        Real.log ((Finset.univ.sup (fun i => (w h i).natAbs) : ℕ) : ℝ)) := by
  have hex_large : ∀ Q_min : ℝ, Q₀ ≤ Q_min →
      ∃ (q : ℝ) (y : Fin (n - 1) → (Fin n → ℤ)),
        Q_min ≤ q ∧ 0 ≤ q ∧
        LinearIndependent ℚ (fun b i => (y b i : ℚ)) ∧
        (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) ∧
        (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) ∧
        (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) ∧
        ∃ w : Fin n → ℤ,
          Finset.univ.gcd (fun i => (w i).natAbs) = 1 ∧
          (∀ b, ∑ i, w i * y b i = 0) ∧
          ρ * q / 4 - K ≤ Real.log ((Finset.univ.sup (fun i => (w i).natAbs) : ℕ) : ℝ) := by
    intro Q_min hQmin
    have hQmin_nn : 0 ≤ Q_min := le_trans hQ₀_pos.le hQmin
    obtain ⟨Sq, hSq_ne, hSq_mem⟩ := exists_finset_bounded_q hn A hA cInf C hC Q_min hQmin_nn
    let S_all := E_exc ∪ Sq
    have hS_ne : ∀ W ∈ S_all, W ≠ ⊤ := by
      intro W hW
      rcases Finset.mem_union.mp hW with hE | hQ
      · exact hE_exc W hE
      · exact hSq_ne W hQ
    obtain ⟨q, hq0, y, hli, hy_inf, hy_2, hy_3, hnot⟩ := hcontra S_all hS_ne
    have hq_ge : Q_min ≤ q := by
      by_contra hlt
      push Not at hlt
      exact hnot (Finset.mem_union_right _ (hSq_mem q hq0 hlt.le y hli hy_inf))
    have hnotE : Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∉ E_exc :=
      fun hE => hnot (Finset.mem_union_left _ hE)
    rcases hdich q hq0 y hli hy_inf hy_2 hy_3 with hE | hw
    · exact absurd hE hnotE
    · exact ⟨q, y, hq_ge, hq0, hli, hy_inf, hy_2, hy_3, hw⟩
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨q0, y0, hq0_ge, hq0_nn, hli0, hinf0, h20, h30, w0, hw0_p, hw0_o, hw0_l⟩ :=
        hex_large Q₀ le_rfl
      refine ⟨fun _ => q0, fun _ => y0, fun _ => w0,
        fun _ => ⟨hq0_ge, hq0_nn⟩, fun h => Fin.elim0 h,
        fun _ => hli0, fun _ => hinf0, fun _ => h20, fun _ => h30,
        fun _ => hw0_p, fun _ => hw0_o, fun _ => hw0_l⟩
    · obtain ⟨q_p, y_p, w_p, hqp, hstep_p, hli_p, hinf_p, h2_p, h3_p, hwp, hwo, hwl⟩ :=
        ih (by omega)
      let q_last := q_p ⟨k - 1, by omega⟩
      have hQ_next : Q₀ ≤ max Q₀ (step_q * q_last) := le_max_left _ _
      obtain ⟨qn, yn, hqn_ge, hqn_nn, hlin, hinfn, h2n, h3n, wn, hwn_p, hwn_o, hwn_l⟩ :=
        hex_large (max Q₀ (step_q * q_last)) hQ_next
      refine ⟨fun h => if hlt : h.1 < k then q_p ⟨h.1, hlt⟩ else qn,
        fun h => if hlt : h.1 < k then y_p ⟨h.1, hlt⟩ else yn,
        fun h => if hlt : h.1 < k then w_p ⟨h.1, hlt⟩ else wn,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; by_cases hlt : h.1 < k
        · simp [hlt, hqp]
        · simp [hlt, le_trans hQ_next hqn_ge, hqn_nn]
      · intro h
        by_cases hlt : h.1 + 1 < k
        · have hlt0 : h.1 < k := by omega
          simp only [hlt, hlt0, ↓reduceDIte]
          exact hstep_p ⟨h.1, by omega⟩
        · have hk_eq : h.1 = k - 1 := by omega
          have hlt0 : h.1 < k := by omega
          simp only [hlt, hlt0, ↓reduceDIte]
          have heq : (⟨h.1, hlt0⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext hk_eq
          rw [heq]
          exact le_trans (le_max_right Q₀ _) hqn_ge
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hli_p, hlin]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hinf_p, hinfn]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, h2_p, h2n]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, h3_p, h3n]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hwp, hwn_p]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hwo, hwn_o]
      · intro h; by_cases hlt : h.1 < k <;> simp [hlt, hwl, hwn_l]

private lemma hyperplane_finiteness_poly {m n : ℕ} (hm_pos : 0 < m) (hn : 2 ≤ n)
    (B_int : Matrix (Fin n) (Fin n) ℤ)
    (δ : ℝ) (hδ : 0 < δ) (hm_gt : 120 / δ ^ 2 < (m : ℝ))
    (C_B : ℕ) (hCB_pos : 1 ≤ C_B)
    (hCB_eq : C_B = max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (B_int j i).natAbs))
    (q : Fin m → ℝ) (hq_pos : ∀ h, 0 < q h)
    (q_last : ℝ) (hq_le_last : ∀ h : Fin m, q h ≤ q_last)
    (R_base : ℕ) (hR_ceil : 2 * Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ R_base)
    (Q_num : ℝ) (_hQ_num_pos : 0 < Q_num) (hQ_num_eq : Q_num = q_last * (R_base : ℝ))
    (r : Fin m → ℕ) (hr_pos : ∀ h, 0 < r h)
    (hr_ge : ∀ h : Fin m, Q_num / (2 * q h) ≤ (r h : ℝ))
    (hr_le0 : ∀ h : Fin m, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ))
    (hrq_le : ∀ h : Fin m, (r h : ℝ) * q h ≤ Q_num)
    (Q_tot : ℝ) (hQ_tot_pos : 0 < Q_tot) (_hQ_tot_eq : Q_tot = ∑ h : Fin m, (r h : ℝ) * q h)
    (hQ_tot_ge : (m : ℝ) * Q_num / 2 ≤ Q_tot) :
    ∃ (B_23 B_Inf : Finset (Fin m → Fin n → ℕ)) (P : MvPolynomial (Fin m × Fin n) ℤ),
      B_23 ⊆ multiMono m n r ∧
      (∀ α' ∈ B_23, ∀ i : Fin n,
        |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((α' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ) ∧
      (∀ γ' ∈ B_Inf, ∀ i : Fin n,
        |∑ h : Fin m, ((r h : ℝ) * q h / Q_tot) * ((γ' h i : ℝ) / (r h : ℝ) - 1 / (n : ℝ))| ≤ δ) ∧
      P ≠ 0 ∧ IsMultiHomogeneous r P ∧
      (∀ e ∈ P.support, ∃ α ∈ B_23, e = toMvMonomial α) ∧
      (∀ γ ∈ (linSubst B_int P).support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m) ∧
      Real.log (polyL1Norm P : ℝ) ≤ (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) := by
  let wt : Fin m → ℝ := fun h => (r h : ℝ) * q h / Q_tot
  have hwt_sum_sq : (∑ h : Fin m, (wt h) ^ 2) ≤ 4 / (m : ℝ) := by
    have hwt_le : ∀ h : Fin m, wt h ≤ 2 / (m : ℝ) := fun h => by
      dsimp only [wt]
      rw [div_le_div_iff₀ hQ_tot_pos (by positivity)]
      calc (r h : ℝ) * q h * (m : ℝ) ≤ Q_num * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (hrq_le h) (by positivity)
        _ = 2 * ((m : ℝ) * Q_num / 2) := by ring
        _ ≤ 2 * Q_tot := mul_le_mul_of_nonneg_left hQ_tot_ge zero_le_two
    have hwt_nn : ∀ h : Fin m, 0 ≤ wt h := fun h => div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (hq_pos h).le) hQ_tot_pos.le
    calc ∑ h : Fin m, (wt h) ^ 2
        ≤ ∑ _h : Fin m, (2 / (m : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun h _ => pow_le_pow_left₀ (hwt_nn h) (hwt_le h) 2
      _ = (m : ℝ) * (2 / (m : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 4 / (m : ℝ) := by field_simp; ring
  let weights23 : Fin (2 * n) → Fin m → ℝ := fun _ => wt
  let coords23 : Fin (2 * n) → Fin n := fun j => ⟨j.1 % n, Nat.mod_lt _ (by omega)⟩
  let B_23 := balancedMono m n r weights23 coords23 δ
  let weightsInf : Fin n → Fin m → ℝ := fun _ => wt
  let coordsInf : Fin n → Fin n := id
  let B_Inf := balancedMono m n r weightsInf coordsInf δ
  have hB23_ge : (1 - (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) *
      ((multiMono m n r).card : ℝ) ≤ (B_23.card : ℝ) := by
    have hge := balancedMono_card_ge (by omega : 0 < n) r hr_pos weights23 coords23 hδ
    refine le_trans ?_ hge
    gcongr
    calc ∑ _j : Fin (2 * n), (∑ h : Fin m, (wt h) ^ 2) / ((n : ℝ) * δ ^ 2)
        ≤ ∑ _j : Fin (2 * n), (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
          Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right hwt_sum_sq (by positivity)
      _ = (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hBInf_ge : (1 - (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) *
      ((multiMono m n r).card : ℝ) ≤ (B_Inf.card : ℝ) := by
    have hge := balancedMono_card_ge (by omega : 0 < n) r hr_pos weightsInf coordsInf hδ
    refine le_trans ?_ hge
    gcongr
    calc ∑ _j : Fin n, (∑ h : Fin m, (wt h) ^ 2) / ((n : ℝ) * δ ^ 2)
        ≤ ∑ _j : Fin n, (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
          Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right hwt_sum_sq (by positivity)
      _ = (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  let N_tot : ℕ := (multiMono m n r).card
  have hN_pos : 0 < N_tot := Finset.Nonempty.card_pos (multiMono_nonempty (by omega) r)
  let Bad_Inf : Finset (Fin m → Fin n → ℕ) := multiMono m n r \ B_Inf
  let M_eq : ℕ := Bad_Inf.card
  have hBInf_sub : B_Inf ⊆ multiMono m n r := Finset.filter_subset _ _
  have hM_eq_real : (M_eq : ℝ) = (N_tot : ℝ) - (B_Inf.card : ℝ) := by
    have hsub : M_eq = N_tot - B_Inf.card := Finset.card_sdiff_of_subset hBInf_sub
    rw [hsub, Nat.cast_sub (Finset.card_le_card hBInf_sub)]
  have h3_lt : (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) < 1 / 10 := by
    have hmn : (n : ℝ) ≠ 0 := by positivity
    have heq : (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) = 12 / ((m : ℝ) * δ ^ 2) := by
      field_simp; ring
    rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 120 < (m : ℝ) * δ ^ 2 := (div_lt_iff₀ (by positivity)).mp hm_gt
    linarith only [h1]
  have hM_lt : (M_eq : ℝ) < (1 / 10 : ℝ) * (N_tot : ℝ) := by
    have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
    have h1 : (M_eq : ℝ) ≤ ((n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) * (N_tot : ℝ) := by
      linarith [hBInf_ge, hM_eq_real]
    have h2 : (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) < 1 / 10 := by
      have : (n : ℝ) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) ≤
          (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity)
      linarith only [this, h3_lt]
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right h2 hN_real)
  have hB23_gt : (9 / 10 : ℝ) * (N_tot : ℝ) < (B_23.card : ℝ) := by
    have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
    have h2 : (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) < 1 / 10 := by
      have : (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) ≤
          (3 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
          (by positivity)
      linarith only [this, h3_lt]
    have h1 : (9 / 10 : ℝ) * (N_tot : ℝ) <
        (1 - (2 * (n : ℝ)) * (4 / (m : ℝ)) / ((n : ℝ) * δ ^ 2)) * (N_tot : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [h2]) hN_real
    exact lt_of_lt_of_le h1 hB23_ge
  have hMB : M_eq < B_23.card := by
    exact_mod_cast lt_trans hM_lt (lt_trans (by
      have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      linarith only [hN_real]) hB23_gt)
  let eBad : Fin M_eq ≃ Bad_Inf := (Finset.equivFin Bad_Inf).symm
  let L : Matrix (Fin M_eq) B_23 ℤ := Matrix.of fun k α =>
    (linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1)).coeff
      (toMvMonomial (eBad k).1)
  have hB23_sub : B_23 ⊆ multiMono m n r := Finset.filter_subset _ _
  obtain ⟨P, hP0, hP_hom, hP_supp, hP_van, hP_l1⟩ :=
    exists_balanced_aux_poly B_23 hB23_sub hMB L
  let Q : MvPolynomial (Fin m × Fin n) ℤ := linSubst B_int P
  have hQ_hom : IsMultiHomogeneous r Q := linSubst_multiHomogeneous B_int r P hP_hom
  have hQ_supp : ∀ γ ∈ Q.support, ∃ δ_m ∈ B_Inf, γ = toMvMonomial δ_m := by
    intro γ hγ
    have hγ_hom := hQ_hom γ hγ
    let δ_m : Fin m → Fin n → ℕ := fun h i => γ (h, i)
    have hδ_mem : δ_m ∈ multiMono m n r := mem_multiMono.mpr hγ_hom
    have hγ_eq : γ = toMvMonomial δ_m := by
      ext ⟨h, i⟩; simp [toMvMonomial, δ_m]
    refine ⟨δ_m, ?_, hγ_eq⟩
    by_contra hnot_inf
    have hbad : δ_m ∈ Bad_Inf := Finset.mem_sdiff.mpr ⟨hδ_mem, hnot_inf⟩
    let k := eBad.symm ⟨δ_m, hbad⟩
    have hk_eq : (eBad k).1 = δ_m := by simp [k]
    have hcoeff0 : Q.coeff (toMvMonomial δ_m) = 0 := by
      rw [← hk_eq]
      have hvan_k := hP_van k
      have hQ_coeff : Q.coeff (toMvMonomial (eBad k).1) =
          ∑ α : B_23, L k α * P.coeff (toMvMonomial α.1) := by
        dsimp only [Q]
        conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
        have hsub_supp : P.support ⊆ B_23.image (fun α : Fin m → Fin n → ℕ => toMvMonomial α) := by
          intro e he
          obtain ⟨α, hα, rfl⟩ := hP_supp e he
          exact Finset.mem_image_of_mem _ hα
        rw [Finset.sum_subset hsub_supp (fun e _ he => by
          simp [MvPolynomial.notMem_support_iff.mp he])]
        rw [Finset.sum_image (fun _ _ _ _ h => toMvMonomial_injective h)]
        rw [← Finset.sum_attach (s := B_23)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← mul_one (P.coeff (toMvMonomial α.1)), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
        have hsmul : linSubst B_int (P.coeff (toMvMonomial α.1) •
            MvPolynomial.monomial (toMvMonomial α.1) 1) =
            P.coeff (toMvMonomial α.1) •
              linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1) :=
          map_zsmul (linSubst B_int) _ _
        rw [hsmul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
        simp [L]
      rw [hQ_coeff, hvan_k]
    rw [← hγ_eq] at hcoeff0
    exact MvPolynomial.mem_support_iff.mp hγ hcoeff0
  have hL_norm : ‖L‖ ≤ (C_B : ℝ) ^ (∑ h : Fin m, r h) := by
    rw [Matrix.norm_le_iff (pow_nonneg (Nat.cast_nonneg C_B) _)]
    intro k α
    have h1 := natAbs_coeff_le_polyL1Norm
      (linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1))
      (toMvMonomial (eBad k).1)
    have hα_hom : ∀ h, ∑ i : Fin n, (toMvMonomial α.1) (h, i) = r h := by
      intro h
      simpa [toMvMonomial] using mem_multiMono.mp (hB23_sub α.2) h
    have h2 := le_trans h1 (polyL1Norm_linSubst_monomial_le B_int r (toMvMonomial α.1) hα_hom)
    have h3 : (L k α).natAbs ≤ C_B ^ (∑ h : Fin m, r h) := by
      have hL_eq : L k α =
          (linSubst B_int (MvPolynomial.monomial (toMvMonomial α.1) 1)).coeff
            (toMvMonomial (eBad k).1) := rfl
      rw [hL_eq, hCB_eq]
      exact h2
    have h4 : ‖L k α‖ = ((L k α).natAbs : ℝ) := by simp [Int.norm_eq_abs]
    rw [h4]
    exact_mod_cast h3
  have hN_le_pow : (N_tot : ℝ) ≤ ((r ⟨0, hm_pos⟩ : ℝ) + 1) ^ (m * n) := by
    have hsub : multiMono m n r ⊆ Fintype.piFinset fun h : Fin m =>
        Fintype.piFinset fun _ : Fin n => Finset.range (r ⟨0, hm_pos⟩ + 1) := by
      intro α hα
      rw [Fintype.mem_piFinset]
      intro h
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hr_le0' : r h ≤ r ⟨0, hm_pos⟩ := by exact_mod_cast hr_le0 h
      have hsum_h := mem_multiMono.mp hα h
      have hle_sum : α h i ≤ ∑ i' : Fin n, α h i' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hcard : N_tot ≤ (r ⟨0, hm_pos⟩ + 1) ^ (m * n) := by
      refine (Finset.card_le_card hsub).trans ?_
      simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_range]
      rw [mul_comm m n, pow_mul]
    exact_mod_cast hcard
  have hlogN_le : Real.log (N_tot : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ) := by
    have hr0_ge : (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ (r ⟨0, hm_pos⟩ : ℝ) := by
      have h1 : (2 * Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 : ℝ) ≤ (R_base : ℝ) := by
        exact_mod_cast hR_ceil
      have h2 : (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ (R_base : ℝ) / 2 := by
        have hceil := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (m : ℝ) * (n : ℝ) + 2)
          (Nat.le_ceil _) 2
        have h1' : 2 * ((Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) : ℝ) ^ 2) ≤ (R_base : ℝ) := by
          exact_mod_cast h1
        linarith only [h1', hceil]
      have h3 : (R_base : ℝ) / 2 ≤ Q_num / (2 * q ⟨0, hm_pos⟩) := by
        have hle := hq_le_last ⟨0, hm_pos⟩
        have hq0 := hq_pos ⟨0, hm_pos⟩
        rw [le_div_iff₀ (by positivity)]
        rw [hQ_num_eq]
        have h4 : (R_base : ℝ) * q ⟨0, hm_pos⟩ ≤ (R_base : ℝ) * q_last :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        linarith only [h4]
      exact le_trans h2 (le_trans h3 (hr_ge ⟨0, hm_pos⟩))
    have hlog1 : Real.log (N_tot : ℝ) ≤ (m : ℝ) * (n : ℝ) * Real.log ((r ⟨0, hm_pos⟩ : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      calc Real.log (N_tot : ℝ)
          ≤ Real.log (((r ⟨0, hm_pos⟩ : ℝ) + 1) ^ (m * n)) := Real.log_le_log hpos hN_le_pow
        _ = (m : ℝ) * (n : ℝ) * Real.log ((r ⟨0, hm_pos⟩ : ℝ) + 1) := by
            rw [Real.log_pow]; push_cast; ring
    have hlog2 := real_log_add_one_le_two_sqrt (r ⟨0, hm_pos⟩ : ℝ) (Nat.cast_nonneg _)
    have hsqrt : 2 * (m : ℝ) * (n : ℝ) * Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1) ≤
        (r ⟨0, hm_pos⟩ : ℝ) := by
      set t : ℝ := Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = (r ⟨0, hm_pos⟩ : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have ht_ge : 2 * (m : ℝ) * (n : ℝ) + 2 ≤ t := by
        refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) ht_pos.le ?_
        linarith only [hr0_ge, ht_sq]
      have hmul : 2 * (m : ℝ) * (n : ℝ) * t ≤ (t - 2) * t :=
        mul_le_mul_of_nonneg_right (by linarith only [ht_ge]) ht_pos.le
      have h2t : 2 ≤ t := by linarith [show (0 : ℝ) ≤ 2 * (m : ℝ) * (n : ℝ) by positivity, ht_ge]
      calc 2 * (m : ℝ) * (n : ℝ) * t ≤ (t - 2) * t := hmul
        _ = t ^ 2 - 2 * t := by ring
        _ ≤ (r ⟨0, hm_pos⟩ : ℝ) := by linarith only [ht_sq, h2t]
    calc Real.log (N_tot : ℝ)
        ≤ (m : ℝ) * (n : ℝ) * Real.log ((r ⟨0, hm_pos⟩ : ℝ) + 1) := hlog1
      _ ≤ (m : ℝ) * (n : ℝ) * (2 * Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 2 * (m : ℝ) * (n : ℝ) * Real.sqrt ((r ⟨0, hm_pos⟩ : ℝ) + 1) := by ring
      _ ≤ (r ⟨0, hm_pos⟩ : ℝ) := hsqrt
  have hsum_r_le : (∑ h : Fin m, (r h : ℝ)) ≤ (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) := by
    calc (∑ h : Fin m, (r h : ℝ))
        ≤ ∑ _h : Fin m, (r ⟨0, hm_pos⟩ : ℝ) := Finset.sum_le_sum fun h _ => hr_le0 h
      _ = (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hlogP_le : Real.log (polyL1Norm P : ℝ) ≤
      (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) := by
    have hP_pos : (0 : ℝ) < (polyL1Norm P : ℝ) := Nat.cast_pos.mpr ((polyL1Norm_pos_iff P).mpr hP0)
    have hB_pos : 0 < B_23.card := by omega
    have hB_leN : (B_23.card : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast Finset.card_le_card hB23_sub
    have hBM_pos : (0 : ℝ) < (B_23.card : ℝ) - (M_eq : ℝ) := by
      have : (M_eq : ℝ) < (B_23.card : ℝ) := by exact_mod_cast hMB
      linarith only [this]
    have hM_le_BM : (M_eq : ℝ) ≤ (B_23.card : ℝ) - (M_eq : ℝ) := by
      have hN_real : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      linarith only [hM_lt, hB23_gt, hN_real]
    have hexp_le1 : (M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ)) ≤ 1 :=
      (div_le_one hBM_pos).mpr hM_le_BM
    have hL_max_ge1 : (1 : ℝ) ≤ max 1 ‖L‖ := le_max_left _ _
    have hL_max_le : max 1 ‖L‖ ≤ (C_B : ℝ) ^ (∑ h : Fin m, r h) := by
      refine max_le ?_ hL_norm
      exact_mod_cast Nat.one_le_pow _ _ hCB_pos
    have hbase_ge1 : (1 : ℝ) ≤ (B_23.card : ℝ) * max 1 ‖L‖ :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB_pos) hL_max_ge1
    have hrpow_le : ((B_23.card : ℝ) * max 1 ‖L‖) ^
        ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ))) ≤ (B_23.card : ℝ) * max 1 ‖L‖ := by
      calc ((B_23.card : ℝ) * max 1 ‖L‖) ^ ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ)))
          ≤ ((B_23.card : ℝ) * max 1 ‖L‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
        _ = (B_23.card : ℝ) * max 1 ‖L‖ := Real.rpow_one _
    have hP_le_prod : (polyL1Norm P : ℝ) ≤
        (N_tot : ℝ) ^ 2 * (C_B : ℝ) ^ (∑ h : Fin m, r h) := by
      have hB_nn : (0 : ℝ) ≤ (B_23.card : ℝ) := Nat.cast_nonneg _
      have hN_nn : (0 : ℝ) ≤ (N_tot : ℝ) := Nat.cast_nonneg _
      have hL_nn : (0 : ℝ) ≤ max 1 ‖L‖ := zero_le_one.trans hL_max_ge1
      have hP_eq : (polyL1Norm P : ℝ) = ∑ e ∈ P.support, |((P.coeff e : ℤ) : ℝ)| := by
        unfold polyL1Norm
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hP_l1' : (polyL1Norm P : ℝ) ≤ (B_23.card : ℝ) * ((B_23.card : ℝ) * max 1 ‖L‖) ^
          ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ))) := hP_eq.trans_le hP_l1
      calc (polyL1Norm P : ℝ)
          ≤ (B_23.card : ℝ) * ((B_23.card : ℝ) * max 1 ‖L‖) ^
              ((M_eq : ℝ) / ((B_23.card : ℝ) - (M_eq : ℝ))) := hP_l1'
        _ ≤ (B_23.card : ℝ) * ((B_23.card : ℝ) * max 1 ‖L‖) :=
            mul_le_mul_of_nonneg_left hrpow_le hB_nn
        _ ≤ (N_tot : ℝ) * ((N_tot : ℝ) * (C_B : ℝ) ^ (∑ h : Fin m, r h)) :=
            mul_le_mul hB_leN (mul_le_mul hB_leN hL_max_le hL_nn hN_nn)
              (mul_nonneg hB_nn hL_nn) hN_nn
        _ = (N_tot : ℝ) ^ 2 * (C_B : ℝ) ^ (∑ h : Fin m, r h) := by ring
    have hlog_prod : Real.log (polyL1Norm P : ℝ) ≤
        2 * Real.log (N_tot : ℝ) + ((∑ h : Fin m, r h : ℕ) : ℝ) * Real.log (C_B : ℝ) := by
      have hN_posR : (0 : ℝ) < (N_tot : ℝ) := Nat.cast_pos.mpr hN_pos
      have hCB_posR : (0 : ℝ) < (C_B : ℝ) := by exact_mod_cast hCB_pos
      calc Real.log (polyL1Norm P : ℝ)
          ≤ Real.log ((N_tot : ℝ) ^ 2 * (C_B : ℝ) ^ (∑ h : Fin m, r h)) :=
            Real.log_le_log hP_pos hP_le_prod
        _ = 2 * Real.log (N_tot : ℝ) + ((∑ h : Fin m, r h : ℕ) : ℝ) * Real.log (C_B : ℝ) := by
            rw [Real.log_mul (pow_pos hN_posR 2).ne' (pow_pos hCB_posR _).ne',
              Real.log_pow, Real.log_pow]
            push_cast; ring
    have hlogCB_nn : 0 ≤ Real.log (C_B : ℝ) := Real.log_nonneg (by exact_mod_cast hCB_pos)
    have hsum_nat : ((∑ h : Fin m, r h : ℕ) : ℝ) ≤ (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) := by
      push_cast; exact hsum_r_le
    calc Real.log (polyL1Norm P : ℝ)
        ≤ 2 * Real.log (N_tot : ℝ) + ((∑ h : Fin m, r h : ℕ) : ℝ) * Real.log (C_B : ℝ) :=
          hlog_prod
      _ ≤ 2 * (r ⟨0, hm_pos⟩ : ℝ) + ((m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ)) * Real.log (C_B : ℝ) :=
          add_le_add (by linarith only [hlogN_le]) (mul_le_mul_of_nonneg_right hsum_nat hlogCB_nn)
      _ = (2 + (m : ℝ) * Real.log (C_B : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) := by ring
  refine ⟨B_23, B_Inf, P, hB23_sub, ?_, ?_, hP0, hP_hom, hP_supp, hQ_supp, hlogP_le⟩
  · intro α' hα' i
    have h := (Finset.mem_filter.mp hα').2 ⟨i.1, by omega⟩
    have hcoords : coords23 ⟨i.1, by omega⟩ = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    simpa [hcoords, weights23, wt] using h.le
  · intro γ' hγ' i
    simpa [weightsInf, coordsInf, wt] using ((Finset.mem_filter.mp hγ').2 i).le

/-- **Hyperplane Finiteness (Theorem 7.1, hyperplane case)**:
for `n ≥ 2`, `A ∈ GL_n(ℚ)`, and three-place exponents `cInf, c2, c3` with `c2, c3 ≤ 0` and
`∑ (cInf + c2 + c3) < 0`, all hyperplanes `span_ℚ(y₀, …, y_{n-2})` spanned by `(n - 1)`
linearly independent integer solutions to the three-place bounds at parameter `q ≥ 0` with
factor `C ≥ 1` belong to a finite family of proper `ℚ`-subspaces. -/
theorem hyperplane_finiteness_of_H1 (hroth : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det)
    (cInf c2 c3 : Fin n → ℝ)
    (hc2 : ∀ i, c2 i ≤ 0) (hc3 : ∀ i, c3 i ≤ 0)
    (hsum : (∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i) < 0)
    {C : ℝ} (hC : 1 ≤ C) :
    ∃ S : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ (q : ℝ), 0 ≤ q →
        ∀ (y : Fin (n - 1) → (Fin n → ℤ)),
          LinearIndependent ℚ (fun b i => (y b i : ℚ)) →
          (∀ b i, |∑ j, (A i j : ℝ) * (y b j : ℝ)| ≤ C * Real.exp (cInf i * q)) →
          (∀ b i, (padicNorm 2 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c2 i * q)) →
          (∀ b i, (padicNorm 3 (y b i : ℚ) : ℝ) ≤ C * Real.exp (c3 i * q)) →
          Submodule.span ℚ (Set.range (fun b i => (y b i : ℚ))) ∈ S := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_contra hcontra
  push Not at hcontra
  set ρ : ℝ := -((∑ i, cInf i) + (∑ i, c2 i) + (∑ i, c3 i))
  have hρ : 0 < ρ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨D_A, A_int, hDA_pos, hA_int_eq, hA_int_det⟩ := exists_int_matrix_mul A hA
  let B_int : Matrix (Fin n) (Fin n) ℤ := A_int.adjugate
  have hBA_int : B_int * A_int = A_int.det • (1 : Matrix (Fin n) (Fin n) ℤ) :=
    Matrix.adjugate_mul A_int
  obtain ⟨K, hK, hdich⟩ :=
    Erdos1062.three_place_height_dichotomy_exists_normal hn A hA cInf c2 c3 hc2 hc3 hsum hC
  let E_exc : Finset (Submodule ℚ (Fin n → ℚ)) := Erdos1062.exceptionalHyperplanes n A
  have hE_exc : ∀ W ∈ E_exc, W ≠ ⊤ := fun _ hW =>
    Erdos1062.exceptionalHyperplanes_ne_top n A hW
  let i_zero : Fin n := ⟨0, by omega⟩
  let cAbs : ℝ := Finset.univ.sup' ⟨i_zero, Finset.mem_univ _⟩
    (fun i => |cInf i| + |c2 i| + |c3 i|)
  have hcAbs_nn : 0 ≤ cAbs := le_trans (by positivity)
    (Finset.le_sup' (fun i => |cInf i| + |c2 i| + |c3 i|) (Finset.mem_univ i_zero))
  have hcInf_abs : ∀ i, |cInf i| ≤ cAbs := fun i =>
    le_trans (by linarith [abs_nonneg (c2 i), abs_nonneg (c3 i)])
      (Finset.le_sup' (fun l => |cInf l| + |c2 l| + |c3 l|) (Finset.mem_univ i))
  have hc2_abs : ∀ i, |c2 i| ≤ cAbs := fun i =>
    le_trans (by linarith [abs_nonneg (cInf i), abs_nonneg (c3 i)])
      (Finset.le_sup' (fun l => |cInf l| + |c2 l| + |c3 l|) (Finset.mem_univ i))
  have hc3_abs : ∀ i, |c3 i| ≤ cAbs := fun i =>
    le_trans (by linarith [abs_nonneg (cInf i), abs_nonneg (c2 i)])
      (Finset.le_sup' (fun l => |cInf l| + |c2 l| + |c3 l|) (Finset.mem_univ i))
  let δ : ℝ := ρ / (12 * (n : ℝ) * (n : ℝ) * (cAbs + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm_pos, hm_gt⟩ : ∃ m : ℕ, 0 < m ∧ 120 / δ ^ 2 < (m : ℝ) := by
    refine ⟨Nat.ceil (120 / δ ^ 2) + 1, Nat.succ_pos _, ?_⟩
    have := Nat.le_ceil (120 / δ ^ 2)
    push_cast
    linarith
  let η : ℝ := min (1 / 2) (ρ / (24 * (n : ℝ) * (m : ℝ) * (cAbs + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  let C_B : ℕ := max 1 (Finset.univ.sup fun j : Fin n => ∑ i : Fin n, (B_int j i).natAbs)
  have hCB_pos : 1 ≤ C_B := le_max_left _ _
  let A_int_max : ℕ := Finset.univ.sup fun p : Fin n × Fin n => (A_int p.1 p.2).natAbs
  let K_inf : ℝ := max 1 (2 * (n : ℝ) * (D_A : ℝ) * C + 2 * (A_int_max : ℝ))
  have hK_inf_ge1 : 1 ≤ K_inf := le_max_left _ _
  have hK_inf_nn : 0 ≤ K_inf := by linarith
  let C_pre : ℝ :=
    2 * (m : ℝ) * Real.log (C_B : ℝ) + 3 * (m : ℝ) * Real.log (C * K_inf) +
      4 * (m : ℝ) + 2
  have hC_pre_pos : 0 < C_pre := by
    have h1 : 0 ≤ Real.log (C_B : ℝ) := Real.log_nonneg (by exact_mod_cast hCB_pos)
    have h2 : 0 ≤ Real.log (C * K_inf) := Real.log_nonneg (by nlinarith)
    positivity
  let step_q : ℝ := 2 / η ^ (2 ^ (m - 1))
  have hstep_gt1 : 1 < step_q := by
    have hpow_le : η ^ (2 ^ (m - 1)) ≤ 1 / 2 := by
      have h1 : η ^ (2 ^ (m - 1)) ≤ η ^ 1 :=
        pow_le_pow_of_le_one hη0.le (le_trans hη1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
      linarith [h1, hη1]
    have hpow_pos : 0 < η ^ (2 ^ (m - 1)) := pow_pos hη0 _
    rw [one_lt_div hpow_pos]
    linarith
  let Q₀ : ℝ := max 1 (max (8 * K / ρ + 8 / ρ)
    (max (16 * ((n : ℝ) - 1) * C_pre / (η ^ (2 ^ (m - 1)) * ρ))
      (8 * (n : ℝ) * C_pre / ρ)))
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨q, y, w, hq_ge, hq_step, hli, hy_inf, hy_2, hy_3, hw_prim, hw_orth, hw_log⟩ :=
    hyperplane_finiteness_seq hn A hA cInf c2 c3 hc2 hc3 hsum hC hcontra E_exc hE_exc ρ K Q₀ step_q
      hQ₀_pos hdich m hm_pos
  -- Choose `i₀ h` maximizing `(w h i).natAbs` and `j₀ h ≠ i₀ h` via `exists_large_ratio_coord`.
  have hex_i₀ : ∀ h : Fin m, ∃ i₀ : Fin n,
      (w h i₀).natAbs = Finset.univ.sup (fun i => (w h i).natAbs) := by
    intro h
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => (w h i).natAbs)
    exact ⟨i₀, hi₀.symm⟩
  choose i₀ hi₀_max using hex_i₀
  have hw_M_gt1 : ∀ h : Fin m, 1 < (w h (i₀ h)).natAbs := by
    intro h
    have hq_K : 8 * K / ρ + 8 / ρ ≤ q h :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hq_ge h).1
    have hlog_ge : 2 ≤ Real.log ((w h (i₀ h)).natAbs : ℝ) := by
      have hmul : 8 * K + 8 ≤ ρ * q h := by
        have h1 := mul_le_mul_of_nonneg_left hq_K hρ.le
        have h1' : ρ * (8 * K / ρ + 8 / ρ) = 8 * K + 8 := by field_simp
        linarith
      have h1 : 2 ≤ ρ * q h / 4 - K := by linarith
      have hlog_h := hw_log h
      rw [← hi₀_max h] at hlog_h
      exact h1.trans hlog_h
    have hreal_gt1 : (1 : ℝ) < ((w h (i₀ h)).natAbs : ℝ) := by
      by_contra hle
      push Not at hle
      have hpos_w : 0 < (w h (i₀ h)).natAbs := by
        by_contra h0
        have h0' : (w h (i₀ h)).natAbs = 0 := by omega
        have hall0 : ∀ i, w h i = 0 := fun i => by
          have := Finset.le_sup (f := fun i => (w h i).natAbs) (Finset.mem_univ i)
          rw [← hi₀_max h, h0', Nat.le_zero] at this
          exact Int.natAbs_eq_zero.mp this
        have hgcd := hw_prim h
        have hgcd0 : (Finset.univ.gcd fun i : Fin n => (w h i).natAbs) = 0 :=
          Finset.gcd_eq_zero_iff.mpr fun i _ => by simp [hall0 i]
        omega
      have hlog_le0 : Real.log ((w h (i₀ h)).natAbs : ℝ) ≤ 0 :=
        Real.log_nonpos (Nat.cast_nonneg _) hle
      linarith
    exact_mod_cast hreal_gt1
  have hex_j₀ : ∀ h : Fin m, ∃ j₀ : Fin n, j₀ ≠ i₀ h ∧
      Real.log ((w h (i₀ h)).natAbs : ℝ) / ((n : ℝ) - 1) ≤
        ratLogHeight (-(w h j₀ : ℚ) / (w h (i₀ h) : ℚ)) := fun h =>
    exists_large_ratio_coord hn (w h) (hw_prim h) (i₀ h) (hi₀_max h) (hw_M_gt1 h)
  choose j₀ hj₀_ne hj₀_log using hex_j₀
  have hw_nz : ∀ h : Fin m, w h (i₀ h) ≠ 0 := fun h =>
    Int.natAbs_ne_zero.mp (by have := hw_M_gt1 h; omega)
  have hrat_ge : ∀ h : Fin m,
      ρ * q h / (8 * ((n : ℝ) - 1)) ≤ ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by
    intro h
    have hq_K : 8 * K / ρ ≤ q h := by
      have hq_K' : 8 * K / ρ + 8 / ρ ≤ q h :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hq_ge h).1
      linarith [hq_K', show (0 : ℝ) < 8 / ρ by positivity]
    have h1 : ρ * q h / 8 ≤ ρ * q h / 4 - K := by
      have hmul := mul_le_mul_of_nonneg_left hq_K hρ.le
      have hmul' : ρ * (8 * K / ρ) = 8 * K := by field_simp
      linarith
    have h2 : ρ * q h / 8 ≤ Real.log ((w h (i₀ h)).natAbs : ℝ) := by
      have hlog_h := hw_log h
      rw [← hi₀_max h] at hlog_h
      exact h1.trans hlog_h
    have h3 : (ρ * q h / 8) / ((n : ℝ) - 1) ≤
        Real.log ((w h (i₀ h)).natAbs : ℝ) / ((n : ℝ) - 1) :=
      div_le_div_of_nonneg_right h2 hn1_pos.le
    calc ρ * q h / (8 * ((n : ℝ) - 1)) = (ρ * q h / 8) / ((n : ℝ) - 1) := by field_simp
      _ ≤ Real.log ((w h (i₀ h)).natAbs : ℝ) / ((n : ℝ) - 1) := h3
      _ ≤ ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := hj₀_log h
  -- Choose `R_base` large enough for `r h := Nat.floor (Q_num / q h)`.
  have hq_mono : ∀ h₁ h₂ : Fin m, h₁ ≤ h₂ → q h₁ ≤ q h₂ := by
    intro h₁ h₂ hle
    have haux : ∀ k : ℕ, (hk : h₁.1 + k < m) → q h₁ ≤ q ⟨h₁.1 + k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        have hk' : h₁.1 + k < m := by omega
        have hstep := hq_step ⟨h₁.1 + k, by omega⟩
        have h1 : q ⟨h₁.1 + k, hk'⟩ ≤ step_q * q ⟨h₁.1 + k, hk'⟩ :=
          le_mul_of_one_le_left (hq_ge _).2 hstep_gt1.le
        exact (ih hk').trans (h1.trans hstep)
    have hdiff : h₁.1 + (h₂.1 - h₁.1) = h₂.1 := Nat.add_sub_of_le hle
    have hk : h₁.1 + (h₂.1 - h₁.1) < m := by omega
    simpa [Fin.ext_iff, hdiff] using haux (h₂.1 - h₁.1) hk
  let q_last := q ⟨m - 1, by omega⟩
  have hq_le_last : ∀ h : Fin m, q h ≤ q_last := fun h =>
    hq_mono h ⟨m - 1, by omega⟩ (Nat.le_sub_one_of_lt h.2)
  have hq_pos : ∀ h : Fin m, 0 < q h := fun h => lt_of_lt_of_le hQ₀_pos (hq_ge h).1
  obtain ⟨R_base, hR_ge4, hR_ceil⟩ :
      ∃ R_base : ℕ, 4 ≤ R_base ∧ 2 * Nat.ceil (2 * (m : ℝ) * (n : ℝ) + 2) ^ 2 ≤ R_base :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  let Q_num : ℝ := q_last * (R_base : ℝ)
  have hQ_num_pos : 0 < Q_num := mul_pos (hq_pos _) (by positivity)
  let r : Fin m → ℕ := fun h => Nat.floor (Q_num / q h)
  have hr_ge : ∀ h : Fin m, Q_num / (2 * q h) ≤ (r h : ℝ) := by
    intro h
    have h1 : Q_num / q h - 1 < (r h : ℝ) := Nat.sub_one_lt_floor _
    have h2 : 2 ≤ Q_num / q h := by
      rw [le_div_iff₀ (hq_pos h)]
      have hR4 : (4 : ℝ) ≤ (R_base : ℝ) := by exact_mod_cast hR_ge4
      calc 2 * q h ≤ 2 * q_last := by linarith [hq_le_last h]
        _ ≤ q_last * 4 := by linarith [(hq_pos ⟨m - 1, by omega⟩).le]
        _ ≤ Q_num := mul_le_mul_of_nonneg_left hR4 (hq_pos _).le
    have h3 : Q_num / (2 * q h) ≤ Q_num / q h - 1 := by
      have : Q_num / (2 * q h) = (Q_num / q h) / 2 := by ring
      linarith
    linarith
  have hr_le : ∀ h : Fin m, (r h : ℝ) ≤ Q_num / q h := fun h =>
    Nat.floor_le (div_nonneg hQ_num_pos.le (hq_pos h).le)
  have hr_pos : ∀ h : Fin m, 0 < r h := by
    intro h
    have : (0 : ℝ) < (r h : ℝ) :=
      lt_of_lt_of_le (div_pos hQ_num_pos (mul_pos (by norm_num) (hq_pos h))) (hr_ge h)
    exact_mod_cast this
  have hr_dec : ∀ h : Fin (m - 1),
      (r ⟨h.1 + 1, by omega⟩ : ℝ) ≤ η ^ (2 ^ (m - 1)) * (r ⟨h.1, by omega⟩ : ℝ) := by
    intro h
    have hstep := hq_step h
    have h1 := hr_le ⟨h.1 + 1, by omega⟩
    have h2 := hr_ge ⟨h.1, by omega⟩
    have h3 : Q_num / q ⟨h.1 + 1, by omega⟩ ≤ Q_num / (step_q * q ⟨h.1, by omega⟩) :=
      div_le_div_of_nonneg_left hQ_num_pos.le (mul_pos (by linarith) (hq_pos _)) hstep
    have h4 : Q_num / (step_q * q ⟨h.1, by omega⟩) =
        η ^ (2 ^ (m - 1)) * (Q_num / (2 * q ⟨h.1, by omega⟩)) := by
      dsimp only [step_q]
      have hpow_ne : η ^ (2 ^ (m - 1)) ≠ 0 := (pow_pos hη0 _).ne'
      field_simp
    calc (r ⟨h.1 + 1, by omega⟩ : ℝ) ≤ Q_num / q ⟨h.1 + 1, by omega⟩ := h1
      _ ≤ Q_num / (step_q * q ⟨h.1, by omega⟩) := h3
      _ = η ^ (2 ^ (m - 1)) * (Q_num / (2 * q ⟨h.1, by omega⟩)) := h4
      _ ≤ η ^ (2 ^ (m - 1)) * (r ⟨h.1, by omega⟩ : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hη0.le _)
  have hrq_ge : ∀ h : Fin m, Q_num / 2 ≤ (r h : ℝ) * q h := by
    intro h
    have := mul_le_mul_of_nonneg_right (hr_ge h) (hq_pos h).le
    have hq_ne : q h ≠ 0 := (hq_pos h).ne'
    have heq : Q_num / (2 * q h) * q h = Q_num / 2 := by field_simp
    linarith
  have hrq_le : ∀ h : Fin m, (r h : ℝ) * q h ≤ Q_num := by
    intro h
    have := mul_le_mul_of_nonneg_right (hr_le h) (hq_pos h).le
    have hq_ne : q h ≠ 0 := (hq_pos h).ne'
    have heq : Q_num / q h * q h = Q_num := by field_simp
    linarith
  let Q_tot : ℝ := ∑ h : Fin m, (r h : ℝ) * q h
  have hQ_tot_ge : (m : ℝ) * Q_num / 2 ≤ Q_tot := by
    calc (m : ℝ) * Q_num / 2 = ∑ _h : Fin m, Q_num / 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Q_tot := Finset.sum_le_sum fun h _ => hrq_ge h
  have hQ_tot_pos : 0 < Q_tot := lt_of_lt_of_le (by positivity) hQ_tot_ge
  have hr_le0 : ∀ h : Fin m, (r h : ℝ) ≤ (r ⟨0, hm_pos⟩ : ℝ) := fun h => by
    exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_left hQ_num_pos.le (hq_pos _)
      (hq_mono ⟨0, hm_pos⟩ h (Nat.zero_le _)))
  obtain ⟨B_23, B_Inf, P, hB23_sub, hB23_bal, hBInf_bal, hP0, hP_hom, hP_supp, hQ_supp, hlogP_le⟩ :=
    hyperplane_finiteness_poly hm_pos hn B_int δ hδ hm_gt C_B hCB_pos rfl q hq_pos q_last
      hq_le_last R_base hR_ceil Q_num hQ_num_pos rfl r hr_pos hr_ge hr_le0 hrq_le Q_tot
      hQ_tot_pos rfl hQ_tot_ge
  -- Apply `hyperplane_roth_lemma` to `P`!
  have hH_roth : ∀ h : Fin m,
      Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) ≤
        η ^ (2 ^ (m - 1)) * (r h : ℝ) * ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by
    intro h
    have hlogCB_nn : 0 ≤ Real.log (C_B : ℝ) := Real.log_nonneg (by exact_mod_cast hCB_pos)
    have hlogCK_nn : 0 ≤ Real.log (C * K_inf) := Real.log_nonneg (by nlinarith)
    have hLHS : Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ) ≤
        C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
      have h1 : (2 + (m : ℝ) * Real.log (C_B : ℝ) + 4 * (m : ℝ)) * (r ⟨0, hm_pos⟩ : ℝ) ≤
          C_pre * (r ⟨0, hm_pos⟩ : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        dsimp only [C_pre]
        nlinarith
      linarith [hlogP_le, h1]
    have hr0_Q : (r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩ ≤ Q_num := hrq_le ⟨0, hm_pos⟩
    have hQ0_le : 16 * ((n : ℝ) - 1) * C_pre / (η ^ (2 ^ (m - 1)) * ρ) ≤ q ⟨0, hm_pos⟩ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (hq_ge ⟨0, hm_pos⟩).1
    have hpow_pos : 0 < η ^ (2 ^ (m - 1)) := pow_pos hη0 _
    have hQ_Cpre : C_pre * (r ⟨0, hm_pos⟩ : ℝ) ≤
        η ^ (2 ^ (m - 1)) * (Q_num * ρ / (16 * ((n : ℝ) - 1))) := by
      have h1 : 16 * ((n : ℝ) - 1) * C_pre ≤ η ^ (2 ^ (m - 1)) * ρ * q ⟨0, hm_pos⟩ := by
        rw [div_le_iff₀ (mul_pos hpow_pos hρ)] at hQ0_le
        linarith
      have h2 : 16 * ((n : ℝ) - 1) * (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) ≤
          η ^ (2 ^ (m - 1)) * ρ * ((r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩) := by
        calc 16 * ((n : ℝ) - 1) * (C_pre * (r ⟨0, hm_pos⟩ : ℝ))
            = (16 * ((n : ℝ) - 1) * C_pre) * (r ⟨0, hm_pos⟩ : ℝ) := by ring
          _ ≤ (η ^ (2 ^ (m - 1)) * ρ * q ⟨0, hm_pos⟩) * (r ⟨0, hm_pos⟩ : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ = η ^ (2 ^ (m - 1)) * ρ * ((r ⟨0, hm_pos⟩ : ℝ) * q ⟨0, hm_pos⟩) := by ring
      have h3 : 16 * ((n : ℝ) - 1) * (C_pre * (r ⟨0, hm_pos⟩ : ℝ)) ≤
          η ^ (2 ^ (m - 1)) * ρ * Q_num :=
        h2.trans (mul_le_mul_of_nonneg_left hr0_Q (by positivity))
      rw [← le_div_iff₀' (by positivity : 0 < 16 * ((n : ℝ) - 1))] at h3
      calc C_pre * (r ⟨0, hm_pos⟩ : ℝ)
          ≤ η ^ (2 ^ (m - 1)) * ρ * Q_num / (16 * ((n : ℝ) - 1)) := h3
        _ = η ^ (2 ^ (m - 1)) * (Q_num * ρ / (16 * ((n : ℝ) - 1))) := by ring
    have hRHS : Q_num * ρ / (16 * ((n : ℝ) - 1)) ≤
        (r h : ℝ) * ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by
      have h1 := mul_le_mul (hr_ge h) (hrat_ge h)
        (div_nonneg (mul_nonneg hρ.le (hq_pos h).le) (by linarith [hn1_pos])) (Nat.cast_nonneg _)
      have hq_ne : q h ≠ 0 := (hq_pos h).ne'
      have heq : (Q_num / (2 * q h)) * (ρ * q h / (8 * ((n : ℝ) - 1))) =
          Q_num * ρ / (16 * ((n : ℝ) - 1)) := by field_simp; ring
      linarith
    calc Real.log (polyL1Norm P : ℝ) + 4 * (m : ℝ) * (r ⟨0, hm_pos⟩ : ℝ)
        ≤ C_pre * (r ⟨0, hm_pos⟩ : ℝ) := hLHS
      _ ≤ η ^ (2 ^ (m - 1)) * (Q_num * ρ / (16 * ((n : ℝ) - 1))) := hQ_Cpre
      _ ≤ η ^ (2 ^ (m - 1)) * ((r h : ℝ) *
            ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ))) :=
          mul_le_mul_of_nonneg_left hRHS hpow_pos.le
      _ = η ^ (2 ^ (m - 1)) * (r h : ℝ) *
            ratLogHeight (-(w h (j₀ h) : ℚ) / (w h (i₀ h) : ℚ)) := by ring
  obtain ⟨j, hj_sum, x_rat, hx_orth, hx_ne⟩ :=
    hroth hm_pos P hP0 r hr_pos hP_hom w i₀ j₀ hj₀_ne hw_nz η hη0 hη1 hr_dec
      hH_roth
  exact hyperplane_finiteness_eval hm_pos hn A cInf c2 c3 hc2 hc3 C hC ρ hρ rfl D_A A_int B_int
    hA_int_eq hA_int_det hBA_int cAbs hcAbs_nn hcInf_abs hc2_abs hc3_abs δ hδ rfl η
    (min_le_right _ _) C_B hCB_pos rfl A_int_max
    (fun p => Finset.le_sup (f := fun p : Fin n × Fin n => (A_int p.1 p.2).natAbs)
      (Finset.mem_univ p))
    K_inf hK_inf_ge1 hK_inf_nn (le_max_right _ _) C_pre hC_pre_pos rfl q hq_pos
    (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (hq_ge ⟨0, hm_pos⟩).1)
    y hli hy_inf hy_2 hy_3 w hw_orth i₀ hw_nz Q_num hQ_num_pos r hr_pos hr_le0 hrq_le Q_tot
    hQ_tot_pos rfl hQ_tot_ge B_23 B_Inf hB23_sub hB23_bal hBInf_bal
    P hP0 hP_hom hP_supp hQ_supp hlogP_le j hj_sum x_rat hx_orth hx_ne

end MainTheorem

end Erdos1062Hyperplane

end PortedHyperplaneFiniteness


theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro hroth n hn A hA cInf c2 c3 hc2 hc3 hsum C hC
  exact Erdos1062Hyperplane.hyperplane_finiteness_of_H1 hroth hn A hA cInf c2 c3 hc2 hc3 hsum hC
