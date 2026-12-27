import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped BigOperators Matrix
open MvPolynomial
open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private def Generic {n d} (x : Fin n → E d) : Prop :=
  AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2)

private theorem generic_weights {n d : ℕ} {x : Fin n → E d}
    (hx : Generic x) (e : Fin (d + 1) ↪ Fin n) (u : Fin n) :
    ∃ w : Fin (d + 1) → ℝ, (∑ i, w i) = 1 ∧
      (∑ i, w i • x (e i)) = x u := by
  classical
  let f : Fin (d + 1) × Fin d → Fin n × Fin d := fun ij => (e ij.1, ij.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (fun v : Fin n × Fin d => v.2) h)
  have hAlg : AlgebraicIndependent ℚ (fun ij : Fin (d + 1) × Fin d => x (e ij.1) ij.2) :=
    hx.comp f hf
  let A : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (d + 1) × Fin d) ℚ) :=
    fun j i => X (i.succ, j) - X (0, j)
  let B : Matrix (Fin d) (Fin d) ℝ := fun j i => x (e i.succ) j - x (e 0) j
  have hAB : (aeval (fun ij : Fin (d + 1) × Fin d => x (e ij.1) ij.2)).mapMatrix A = B := by
    ext j i
    change aeval (fun ij : Fin (d + 1) × Fin d => x (e ij.1) ij.2) (A j i) = B j i
    simp [A, B]
  let g : Fin (d + 1) × Fin d → ℚ := fun ij => if ij.1 = ij.2.succ then 1 else 0
  have hA1 : (eval g).mapMatrix A = 1 := by
    ext j i
    change eval g (A j i) = (1 : Matrix (Fin d) (Fin d) ℚ) j i
    by_cases h : j = i
    · subst i
      simp [A, g, Ne.symm (Fin.succ_ne_zero j)]
    · simp [A, g, h, Ne.symm h, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero j)]
  have hAdet : A.det ≠ 0 := by
    intro hz
    have h := congrArg (eval g) hz
    rw [RingHom.map_det, hA1, Matrix.det_one, map_zero] at h
    exact one_ne_zero h
  have hBdet : B.det ≠ 0 := by
    intro hz
    apply hAdet
    apply hAlg.eq_zero_of_aeval_eq_zero
    rwa [AlgHom.map_det, hAB]
  let c : Fin d → ℝ := B⁻¹.mulVec (fun j => x u j - x (e 0) j)
  have hc : B.mulVec c = fun j => x u j - x (e 0) j := by
    rw [show c = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B
      (isUnit_iff_ne_zero.mpr hBdet), Matrix.one_mulVec]
  let w : Fin (d + 1) → ℝ := Fin.cons (1 - ∑ i, c i) c
  refine ⟨w, by simp [w, Fin.sum_univ_succ], ?_⟩
  ext j
  let proj : E d →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin d => ℝ) j
  change proj (∑ i, w i • x (e i)) = proj (x u)
  rw [map_sum]
  change (∑ i, (w i • x (e i)) j) = x u j
  have hcoord := congrFun hc j
  simp only [Matrix.mulVec, dotProduct, B, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hcoord
  simp only [Fin.sum_univ_succ, PiLp.smul_apply, smul_eq_mul,
    w, Fin.cons_zero, Fin.cons_succ]
  have hswap : (∑ i, c i * x (e i.succ) j) = ∑ i, x (e i.succ) j * c i := by
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hswap]
  nlinarith only [hcoord]

private theorem distance_to_weights {d D k : ℕ} (a : Fin k → E d) (b : Fin k → E D)
    (v : E d) (v' : E D) (w : Fin k → ℝ) (hw : ∑ i, w i = 1)
    (hab : ∀ i j, dist (a i) (a j) = dist (b i) (b j))
    (hv : ∀ i, dist (a i) v = dist (b i) v') :
    dist (∑ i, w i • a i) v = dist (∑ i, w i • b i) v' := by
  classical
  let p : Option (Fin k) → E d := fun i => i.elim v a
  let q : Option (Fin k) → E D := fun i => i.elim v' b
  let W : Option (Fin k) → ℝ := fun i => i.elim 0 w
  let U : Option (Fin k) → ℝ := Pi.single none 1
  have hW : ∑ i, W i = 1 := by simpa [W, Fintype.sum_option] using hw
  have hU : ∑ i, U i = 1 := by simp [U]
  have hd (i j : Option (Fin k)) : dist (p i) (p j) = dist (q i) (q j) := by
    cases i <;> cases j
    · simp [p, q]
    · simpa [p, q, dist_comm v, dist_comm v'] using hv _
    · exact hv _
    · exact hab _ _
  have h (r : Option (Fin k) → E d) :
      Finset.univ.affineCombination ℝ r U = r none := by
    exact Finset.affineCombination_piSingle ℝ Finset.univ r (Finset.mem_univ _ )
  have h' (r : Option (Fin k) → E D) :
      Finset.univ.affineCombination ℝ r U = r none := by
    exact Finset.affineCombination_piSingle ℝ Finset.univ r (Finset.mem_univ _ )
  have hp := EuclideanGeometry.dist_affineCombination p hW hU
  have hq := EuclideanGeometry.dist_affineCombination q hW hU
  dsimp only at hp hq
  rw [show (∑ i, ∑ j, (W - U) i * (W - U) j * (dist (p i) (p j) * dist (p i) (p j))) =
    ∑ i, ∑ j, (W - U) i * (W - U) j * (dist (q i) (q j) * dist (q i) (q j)) by
      simp_rw [hd]] at hp
  have heq := hp.trans hq.symm
  rw [h, h', Finset.univ.affineCombination_eq_linear_combination _ _ hW,
    Finset.univ.affineCombination_eq_linear_combination _ _ hW] at heq
  simp only [Fintype.sum_option, W, p, q, Option.elim_none, Option.elim_some,
    zero_smul, zero_add] at heq
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simpa only [pow_two] using heq)

private theorem extend {n d D : ℕ} (x : Fin n → E d) (hx : Generic x) (y : Fin n → E D)
    (e : Fin (d + 1) ↪ Fin n) (u v : Fin n)
    (h : ∀ i j, dist (x (e i)) (x (e j)) = dist (y (e i)) (y (e j)))
    (hu : ∀ i, dist (x (e i)) (x u) = dist (y (e i)) (y u))
    (hv : ∀ i, dist (x (e i)) (x v) = dist (y (e i)) (y v)) :
    dist (x u) (x v) = dist (y u) (y v) := by
  obtain ⟨w, hw, hwu⟩ := generic_weights hx e u
  have heq := distance_to_weights (x ∘ e) (y ∘ e) (x u) (y u) w hw h hu
  have hev := distance_to_weights (x ∘ e) (y ∘ e) (x v) (y v) w hw h hv
  simp only [Function.comp_apply, hwu, dist_self, zero_eq_dist] at heq
  simpa only [Function.comp_apply, hwu, heq] using hev

theorem prove : H4 := by
  intro n d D x hx y e u v h hu hv
  exact extend x hx y e u v h hu hv

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H4.prove
