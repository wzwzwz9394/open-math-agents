import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators Matrix
open MvPolynomial
open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev P (d : ℕ) := Fin d × Fin d

private def Agrees {n d D : ℕ} (x : Fin n → E d) (y : Fin n → E D) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, dist (x i) (x j) = dist (y i) (y j)

private def Generic {n d} (x : Fin n → E d) : Prop :=
  AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2)

private def AffineValues {n d : ℕ} (x : Fin n → E d) (S : Finset (Fin n)) (z : S → ℝ) : Prop :=
  ∃ b : ℝ, ∃ c : Fin d → ℝ, ∀ i, z i = b + ∑ k, c k * x i.1 k

private def Matching {n d} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : P d ⊕ P d ↪ S) : Prop :=
  ∀ i, G.Adj (e (Sum.inl i)).1 (e (Sum.inr i)).1

private def zeroOffEdges {n} (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (B : Matrix S S ℝ) : Prop :=
  ∀ i j : S, i ≠ j → ¬ G.Adj i.1 j.1 → B i j = 0

private theorem energy {ι : Type*} [Fintype ι] {d : ℕ} (A : Matrix ι ι ℝ)
    (hA : ∀ i, ∑ j, A i j = 0) (p : ι → E d) :
    ∑ i, ‖∑ j, A i j • p j‖ ^ 2 =
      -(∑ j, ∑ k, (Aᵀ * A) j k * (dist (p j) (p k) * dist (p j) (p k))) / 2 := by
  have hrow (i : ι) : ‖∑ j, A i j • p j‖ ^ 2 =
      -(∑ j, ∑ k, A i j * A i k * (dist (p j) (p k) * dist (p j) (p k))) / 2 := by
    simpa only [Finset.weightedVSub_eq_linear_combination _ (hA i), real_inner_self_eq_norm_sq] using
      EuclideanGeometry.inner_weightedVSub p (hA i) p (hA i)
  have hswap : (∑ i, ∑ j, ∑ k, A i j * A i k * (dist (p j) (p k) * dist (p j) (p k))) =
      ∑ j, ∑ k, (Aᵀ * A) j k * (dist (p j) (p k) * dist (p j) (p k)) := calc
    _ = ∑ j, ∑ i, ∑ k, A i j * A i k * (dist (p j) (p k) * dist (p j) (p k)) :=
      Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, A i j * A i k * (dist (p j) (p k) * dist (p j) (p k)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  simp_rw [hrow]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, hswap]

private theorem affine_of_stress {n d D : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} (x : Fin n → E d) (y : Fin n → E D)
    (hEdges : ∀ i j, G.Adj i j → dist (x i) (x j) = dist (y i) (y j))
    (A : Matrix S S ℝ)
    (hsupp : ∀ i j : S, i ≠ j → ¬ G.Adj i.1 j.1 → (Aᵀ * A) i j = 0)
    (hker : ∀ z : S → ℝ, A *ᵥ z = 0 ↔ AffineValues x S z) :
    ∀ k, AffineValues x S (fun i => y i.1 k) := by
  have hrow i : ∑ j, A i j = 0 := by
    have h := congrFun ((hker (fun _ => 1)).mpr ⟨1, 0, by simp⟩) i
    simpa [Matrix.mulVec, dotProduct] using h
  have hx k : A *ᵥ (fun i : S => x i.1 k) = 0 :=
    (hker _).mpr ⟨0, Pi.single k 1, by
      intro i
      classical
      simp [Pi.single_apply, ite_mul]⟩
  have hxs i : ∑ j : S, A i j • x j.1 = 0 := by
    ext k
    let proj : E d →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin d => ℝ) k
    change proj (∑ j : S, A i j • x j.1) = 0
    rw [map_sum]
    change (∑ j : S, (A i j • x j.1) k) = 0
    simpa [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul] using congrFun (hx k) i
  have hEq (j k : S) :
      (Aᵀ * A) j k * (dist (x j.1) (x k.1) * dist (x j.1) (x k.1)) =
      (Aᵀ * A) j k * (dist (y j.1) (y k.1) * dist (y j.1) (y k.1)) := by
    by_cases he : G.Adj j.1 k.1
    · rw [hEdges _ _ he]
    by_cases hjk : j = k
    · subst k
      simp
    · simp [hsupp j k hjk he]
  have hX := energy A hrow (fun j => x j.1)
  have hY := energy A hrow (fun j => y j.1)
  simp only [hxs, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero] at hX
  simp_rw [hEq] at hX
  have hy0 := hY.trans hX.symm
  have hys i : ∑ j : S, A i j • y j.1 = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hy0 i (Finset.mem_univ _)
    simpa using hh
  intro k
  apply (hker _).mp
  ext i
  let proj : E D →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin D => ℝ) k
  have h : proj (∑ j : S, A i j • y j.1) = proj 0 := congrArg proj (hys i)
  rw [map_sum, map_zero] at h
  change (∑ j : S, (A i j • y j.1) k) = 0 at h
  simpa [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul] using h

private theorem nonsing_generic_directions {n d : ℕ} {x : Fin n → E d}
    (hx : Generic x) (e : P d ⊕ P d ↪ Fin n) :
    let v := fun (ij : P d) (k : Fin d) =>
      x (e (Sum.inl ij)) k - x (e (Sum.inr ij)) k
    let M : Matrix (P d) (P d) ℝ := fun ij kl =>
      if ij.1 ≤ ij.2 then v ij kl.1 * v ij kl.2
      else (if kl = ij then 1 else 0) - (if kl = ij.swap then 1 else 0)
    M.det ≠ 0 := by
  classical
  let R := MvPolynomial (Fin n × Fin d) ℚ
  let m (ij : P d) (k : Fin d) : R :=
    X (e (Sum.inl ij), k) - X (e (Sum.inr ij), k)
  let A : Matrix (P d) (P d) R := fun ij kl =>
    if ij.1 ≤ ij.2 then m ij kl.1 * m ij kl.2
    else (if kl = ij then 1 else 0) - (if kl = ij.swap then 1 else 0)
  let w (ij : P d) (k : Fin d) : ℚ := if k = ij.1 ∨ k = ij.2 then 1 else 0
  let g (vk : Fin n × Fin d) : ℚ :=
    ∑ ij : P d, if e (Sum.inl ij) = vk.1 then w ij vk.2 else 0
  have gL (ij : P d) (k : Fin d) : g (e (Sum.inl ij), k) = w ij k := by
    simp [g, e.injective.eq_iff]
  have gR (ij : P d) (k : Fin d) : g (e (Sum.inr ij), k) = 0 := by
    simp [g, e.injective.eq_iff]
  let B : Matrix (P d) (P d) ℚ := fun ij kl =>
    if ij.1 ≤ ij.2 then w ij kl.1 * w ij kl.2
    else (if kl = ij then 1 else 0) - (if kl = ij.swap then 1 else 0)
  have hAB : (eval g).mapMatrix A = B := by
    ext ij kl
    change eval g (A ij kl) = B ij kl
    by_cases hh : ij.1 ≤ ij.2 <;> simp [A, B, hh, m, gL, gR]
  have hz (q : P d → ℚ) (hq : B *ᵥ q = 0) : q = 0 := by
    have hd (i : Fin d) : q (i,i) = 0 := by
      have he := congrFun hq (i,i)
      simpa [Matrix.mulVec, dotProduct, B, w, Fintype.sum_prod_type, ite_mul, mul_ite] using he
    have hsum (i j : Fin d) (hij : i < j) : q (i,j) + q (j,i) = 0 := by
      have he := congrFun hq (i,j)
      have hn : i ≠ j := ne_of_lt hij
      have splitOr (f : Fin d → ℚ) :
          (∑ k, if k = i ∨ k = j then f k else 0) = f i + f j := by
        rw [show (fun k => if k = i ∨ k = j then f k else 0) =
          fun k => (if k = i then f k else 0) + (if k = j then f k else 0) by
            funext k
            by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all,
          Finset.sum_add_distrib]
        simp
      change (∑ kl, B (i,j) kl * q kl) = 0 at he
      simp only [B, hij.le, if_pos, Fintype.sum_prod_type] at he
      have hsplit :
          (∑ k, ∑ l, w (i,j) k * w (i,j) l * q (k,l)) =
          ∑ k, if k = i ∨ k = j then (∑ l, if l = i ∨ l = j then q (k,l) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k = i ∨ k = j
        · simp [w, hk, ite_mul]
        · simp [w, hk]
      rw [hsplit, splitOr, splitOr, splitOr] at he
      simpa [hd] using he
    have hsym (i j : Fin d) (hij : i < j) : q (j,i) = q (i,j) := by
      have he := congrFun hq (j,i)
      simp [Matrix.mulVec, dotProduct, B, not_le_of_gt hij, sub_mul, Finset.sum_sub_distrib,
        ite_mul, Prod.swap] at he
      exact sub_eq_zero.mp he
    ext ⟨i,j⟩
    change q (i,j) = 0
    rcases lt_trichotomy i j with h | rfl | h
    · linarith only [hsum i j h, hsym i j h]
    · exact hd i
    · linarith only [hsum j i h, hsym j i h]
  have hBinj : Function.Injective B.mulVec := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hz
    simpa only [Matrix.mulVec_sub, hab, sub_self]
  have hBdet : B.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det B).mp (Matrix.mulVec_injective_iff_isUnit.mp hBinj))
  have hAdet : A.det ≠ 0 := by
    intro hz
    have h := congrArg (eval g) hz
    rw [RingHom.map_det, hAB, map_zero] at h
    exact hBdet h
  dsimp only
  intro hz'
  apply hAdet
  apply hx.eq_zero_of_aeval_eq_zero
  rw [AlgHom.map_det]
  convert hz' using 1
  congr 1
  ext ij kl
  change aeval (fun i : Fin n × Fin d => x i.1 i.2) (A ij kl) = _
  by_cases hh : ij.1 ≤ ij.2 <;> simp [A, hh, m]

private theorem squared_affine {n d D : ℕ} {S : Finset (Fin n)}
    {x : Fin n → E d} {y : Fin n → E D}
    (b : Fin D → ℝ) (c : Fin D → Fin d → ℝ)
    (hy : ∀ k (i : S), y i.1 k = b k + ∑ l, c k l * x i.1 l) :
    let q : P d → ℝ := fun kl =>
      (∑ r, c r kl.1 * c r kl.2) - if kl.1 = kl.2 then 1 else 0
    ∀ i j : S,
      dist (y i.1) (y j.1) ^ 2 - dist (x i.1) (x j.1) ^ 2 =
        ∑ kl : P d, q kl * ((x i.1 kl.1 - x j.1 kl.1) * (x i.1 kl.2 - x j.1 kl.2)) := by
  classical
  dsimp only
  intro i j
  let v (k : Fin d) := x i.1 k - x j.1 k
  have hycoord (r : Fin D) : y i.1 r - y j.1 r = ∑ k, c r k * v k := by
    rw [hy r i, hy r j]
    simp [v, mul_sub, Finset.sum_sub_distrib]
  have hy' : dist (y i.1) (y j.1) ^ 2 =
      ∑ k : Fin d, ∑ l : Fin d, (∑ r, c r k * c r l) * (v k * v l) := by
    rw [EuclideanSpace.dist_sq_eq]
    simp_rw [Real.dist_eq, sq_abs, hycoord, pow_two, Finset.sum_mul_sum]
    calc
      _ = ∑ r : Fin D, ∑ k : Fin d, ∑ l : Fin d, (c r k * c r l) * (v k * v l) := by
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = ∑ k : Fin d, ∑ r : Fin D, ∑ l : Fin d, (c r k * c r l) * (v k * v l) := Finset.sum_comm
      _ = ∑ k : Fin d, ∑ l : Fin d, ∑ r : Fin D, (c r k * c r l) * (v k * v l) := by
        apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_comm
      _ = _ := by simp_rw [Finset.sum_mul]
  have hx' : dist (x i.1) (x j.1) ^ 2 =
      ∑ k : Fin d, ∑ l : Fin d, (if k = l then (1 : ℝ) else 0) * (v k * v l) := by
    rw [EuclideanSpace.dist_sq_eq]
    simp_rw [Real.dist_eq, sq_abs]
    change (∑ k, v k ^ 2) = _
    simp [ite_mul, pow_two]
  rw [Fintype.sum_prod_type]
  change _ = ∑ k, ∑ l, ((∑ r, c r k * c r l) - if k = l then 1 else 0) * (v k * v l)
  rw [hy', hx']
  simp only [sub_mul, Finset.sum_sub_distrib]

theorem prove : H3 := by
  classical
  intro n d D G S x hx y e he hEdge A hSupp hker
  have hAffine := affine_of_stress x y hEdge A hSupp hker
  choose b c hbc using hAffine
  have hDist := squared_affine b c hbc
  let q : P d → ℝ := fun kl =>
    (∑ r, c r kl.1 * c r kl.2) - if kl.1 = kl.2 then 1 else 0
  have hSym (kl : P d) : q kl = q kl.swap := by
    simp [q, Prod.swap, mul_comm, eq_comm]
  let f : P d ⊕ P d ↪ Fin n := e.trans ⟨Subtype.val, Subtype.val_injective⟩
  let v := fun (ij : P d) (k : Fin d) =>
    x (f (Sum.inl ij)) k - x (f (Sum.inr ij)) k
  let M : Matrix (P d) (P d) ℝ := fun ij kl =>
    if ij.1 ≤ ij.2 then v ij kl.1 * v ij kl.2
    else (if kl = ij then 1 else 0) - (if kl = ij.swap then 1 else 0)
  have hDet : M.det ≠ 0 := nonsing_generic_directions hx f
  have hZero : M *ᵥ q = 0 := by
    ext ij
    change (∑ kl, M ij kl * q kl) = 0
    by_cases hij : ij.1 ≤ ij.2
    · have h := hDist (e (Sum.inl ij)) (e (Sum.inr ij))
      rw [hEdge _ _ (he ij), sub_self] at h
      simpa [M, hij, v, f, q, mul_comm] using h.symm
    · simpa [M, hij, sub_mul, ite_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr (hSym ij)
  have hq : q = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hDet)))
      (hZero.trans (Matrix.mulVec_zero M).symm)
  intro i hi j hj
  have hh := hDist ⟨i, hi⟩ ⟨j, hj⟩
  change dist (y i) (y j) ^ 2 - dist (x i) (x j) ^ 2 =
    ∑ kl, q kl * ((x i kl.1 - x j kl.1) * (x i kl.2 - x j kl.2)) at hh
  simp [hq] at hh
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ((sub_eq_zero.mp hh).symm)

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3.prove
