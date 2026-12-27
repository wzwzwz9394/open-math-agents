import OMAReductions.R_chem_chaos_four_reactions_two_molecules_R1
import Mathlib

/-!
# Logarithmic normalization of four-term polynomial flows

Project the log rate ratios onto the affine functions on the four exponent vectors.
A positive diagonal change of coordinates absorbs their linear part. The remaining
constant only multiplies the three row speeds. This conjugacy uses the same time
parameter, including on invariant sets meeting the boundary of the orthant.

The orthogonal residual vanishes exactly in the positive-equilibrium regime.
A nonzero residual is an affine dependence of the exponent vectors, and the
one-dimensional kernel rules out every positive equilibrium in this case.
-/

-- Credit: @kumagi

namespace OMA.R_chem_chaos_four_reactions_two_molecules_R1_H3_R1

open OMA.S_chem_chaos_four_reactions_two_molecules
open Real Matrix

/-- Balanced polynomial flows with the all-ones equilibrium. -/
def H1 : Prop :=
  ∀ (A B : Fin 4 → Fin 3 → ℕ), (∀ k, ∑ i, A k i ≤ 2 ∧ ∑ i, B k i ≤ 2) →
    let S : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i k => (B k i : ℝ) - A k i
    S.rank = 3 → ∀ c : Fin 4 → ℝ, (∀ k, 0 < c k) → S.mulVec c = 0 →
    ∀ q : Fin 3 → ℝ, (∀ i, 0 < q i) →
      let F := fun (x : Fin 3 → ℝ) i => q i * ∑ k, S i k * (c k * ∏ j, x j ^ A k j)
      F 1 = 0 → ¬ Chaotic F

/-- A nonzero residual annihilating every affine function on the exponents.
Only flows without a strictly positive equilibrium occur here. -/
def H2 : Prop :=
  ∀ (A B : Fin 4 → Fin 3 → ℕ), (∀ k, ∑ i, A k i ≤ 2 ∧ ∑ i, B k i ≤ 2) →
    let S : Matrix (Fin 3) (Fin 4) ℝ := Matrix.of fun i k => (B k i : ℝ) - A k i
    S.rank = 3 → ∀ c : Fin 4 → ℝ, (∀ k, 0 < c k) → S.mulVec c = 0 →
    ∀ q : Fin 3 → ℝ, (∀ i, 0 < q i) →
    ∀ r : Fin 4 → ℝ, r ≠ 0 →
      (∀ (a : ℝ) (z : Fin 3 → ℝ), ∑ k, r k * (a + ∑ j, (A k j : ℝ) * z j) = 0) →
      let F := fun (x : Fin 3 → ℝ) i =>
        q i * ∑ k, S i k * (c k * exp (r k) * ∏ j, x j ^ A k j)
      (∀ x, (∀ i, 0 < x i) → F x ≠ 0) → ¬ Chaotic F

/-- The logarithms are taken only of parameters and never of points of K. -/
theorem diagonal_transfer {F G : (Fin 3 → ℝ) → Fin 3 → ℝ} (z : Fin 3 → ℝ)
    (h : ∀ x i, G (fun j => exp (z j) * x j) i = exp (z i) * F x i)
    (hc : Chaotic F) : Chaotic G := by
  obtain ⟨K, Φ, hk, hn, hf, he⟩ := hc
  let D := fun (x : Fin 3 → ℝ) i => exp (z i) * x i
  let E := fun (x : Fin 3 → ℝ) i => exp (-z i) * x i
  have inv : Function.LeftInverse E D := by
    intro x
    funext i
    simp [D, E, exp_neg]
  have cont : Continuous D := by unfold D; fun_prop
  have uc : UniformContinuous E := by
    apply uniformContinuous_pi.mpr
    intro i
    have ev : UniformContinuous (fun x : Fin 3 → ℝ => x i) :=
      uniformContinuous_pi.mp (uniformContinuous_id (α := Fin 3 → ℝ)) i
    exact (uniformContinuous_const_smul (exp (-z i)) (X := ℝ)).comp ev
  let Ψ := fun (t : ℝ) x => D (Φ t (E x))
  refine ⟨D '' K, Ψ, hk.image cont, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ i
    exact mul_nonneg (exp_pos _).le (hn x hx i)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ini, traj⟩ := hf x hx
    simp only [Ψ, inv x, ini, true_and]
    intro t
    refine ⟨Set.mem_image_of_mem D (traj t).1, hasDerivAt_pi.mpr ?_⟩
    intro i
    rw [show G (D (Φ t x)) i = _ from h (Φ t x) i]
    exact (hasDerivAt_pi.mp (traj t).2 i).const_mul _
  · have sc : Function.Semiconj E (Ψ 1) (Φ 1) := fun x => inv _
    have bd := Dynamics.coverEntropy_image_le_of_uniformContinuous sc uc (D '' K)
    rw [Set.image_image, show (fun x => E (D x)) = id from inv.id, Set.image_id] at bd
    exact he.trans_le bd

theorem log_decompose {n : ℕ} (A : Fin n → Fin 3 → ℕ) (y : Fin n → ℝ) :
    ∃ (b : ℝ) (z : Fin 3 → ℝ) (r : Fin n → ℝ),
      (∀ k, y k = (b + ∑ j, (A k j : ℝ) * z j) + r k) ∧
      ∀ (a : ℝ) (u : Fin 3 → ℝ), ∑ k, r k * (a + ∑ j, (A k j : ℝ) * u j) = 0 := by
  let L : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun w => WithLp.toLp 2 (fun k => w.1 + ∑ j, (A k j : ℝ) * w.2 j)
      map_add' := by
        intro v w
        ext k
        simp [mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro t v
        ext k
        simp [mul_add, Finset.mul_sum, mul_left_comm] }
  obtain ⟨s, ⟨⟨b,z⟩, rfl⟩, r, hr, h⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := L.range) (WithLp.toLp 2 y)
  refine ⟨b, z, r.ofLp, fun k => congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) h, ?_⟩
  intro a u
  have ht := hr (L (a,u)) (LinearMap.mem_range_self L _)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, L] using ht

private theorem flux_line {n : ℕ} (hn : n = 4) (S : Matrix (Fin 3) (Fin n) ℝ)
    (hr : S.rank = 3) (c : Fin n → ℝ) (hc : ∀ k, 0 < c k) (hz : S.mulVec c = 0)
    (d : Fin n → ℝ) (hd : S.mulVec d = 0) : ∃ t : ℝ, d = t • c := by
  have nc : c ≠ 0 := by
    intro h
    have hpos := hc ⟨0, by omega⟩
    simp [h] at hpos
  have hk : Module.finrank ℝ (LinearMap.ker S.mulVecLin) = 1 := by
    have h := S.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hr] at h
    simp [hn] at h
    omega
  have eq : Submodule.span ℝ {c} = LinearMap.ker S.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (show c ∈ LinearMap.ker S.mulVecLin from hz)))
      ((finrank_span_singleton nc).trans hk.symm)
  have hm : d ∈ LinearMap.ker S.mulVecLin := hd
  rw [← eq, Submodule.mem_span_singleton] at hm
  exact hm.imp fun _ h => h.symm

/-- Every positive equilibrium forces the log residual to be affine, hence zero
by orthogonality. This argument makes no common-sign assumption on its entries. -/
theorem residual_obstruction {n : ℕ} (hn : n = 4) (A : Fin n → Fin 3 → ℕ)
    (S : Matrix (Fin 3) (Fin n) ℝ) (hr : S.rank = 3)
    (c : Fin n → ℝ) (hc : ∀ k, 0 < c k) (hz : S.mulVec c = 0)
    (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (r : Fin n → ℝ)
    (ho : ∀ (a : ℝ) (z : Fin 3 → ℝ), ∑ k, r k * (a + ∑ j, (A k j : ℝ) * z j) = 0)
    (x : Fin 3 → ℝ) (hx : ∀ i, 0 < x i)
    (he : (fun i => q i * ∑ k, S i k * (c k * exp (r k) * ∏ j, x j ^ A k j)) = 0) :
    r = 0 := by
  let d := fun k => c k * exp (r k) * ∏ j, x j ^ A k j
  have hd : S.mulVec d = 0 := by
    funext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left (hq i).ne'
  obtain ⟨t, ht⟩ := flux_line hn S hr c hc hz d hd
  have aff (k : Fin n) : log t + ∑ j, (A k j : ℝ) * (-log (x j)) = r k := by
    have e : exp (r k + ∑ j, (A k j : ℝ) * log (x j)) = t := by
      rw [exp_add, exp_sum]
      simp_rw [exp_nat_mul, exp_log (hx _)]
      apply mul_left_cancel₀ (hc k).ne'
      rw [← mul_assoc, mul_comm (c k) t]
      exact congrFun ht k
    have eq := congrArg log e
    rw [log_exp] at eq
    simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hs := ho (log t) (fun i => -log (x i))
  simp_rw [aff] at hs
  funext k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (r i))).mp hs k
    (Finset.mem_univ k)
  exact mul_self_eq_zero.mp hk

private theorem normalized (hb : H1) (hu : H2) {n : ℕ} (hn : n = 4)
    (A B : Fin n → Fin 3 → ℕ) (hs : ∀ k, ∑ i, A k i ≤ 2 ∧ ∑ i, B k i ≤ 2) :
    let S : Matrix (Fin 3) (Fin n) ℝ := Matrix.of fun i k => (B k i : ℝ) - A k i
    S.rank = 3 → ∀ c : Fin n → ℝ, (∀ k, 0 < c k) → S.mulVec c = 0 →
    ∀ q : Fin 3 → ℝ, (∀ i, 0 < q i) →
    ∀ r : Fin n → ℝ,
      (∀ (a : ℝ) (z : Fin 3 → ℝ), ∑ k, r k * (a + ∑ j, (A k j : ℝ) * z j) = 0) →
      ¬ Chaotic (fun x i => q i * ∑ k, S i k * (c k * exp (r k) * ∏ j, x j ^ A k j)) := by
  subst n
  intro S hr c hc hz q hq r ho
  by_cases h : r = 0
  · subst r
    have fixed : (fun i => q i * ∑ k, S i k * (c k * ∏ j, (1 : ℝ) ^ A k j)) = 0 := by
      funext i
      have e : ∑ k, S i k * c k = 0 := congrFun hz i
      simp [e]
    simpa [S] using hb A B hs hr c hc hz q hq fixed
  · exact hu A B hs hr c hc hz q hq r h ho fun x hx he =>
      h (residual_obstruction rfl A S hr c hc hz q hq r ho x hx he)

private theorem field_sum (N : List Reaction) (x : Fin 3 → ℝ) (i : Fin 3) :
    field N x i = ∑ k : Fin N.length, (N.get k).k *
      (((N.get k).prod i : ℝ) - (N.get k).reac i) * ∏ j, x j ^ (N.get k).reac j := by
  let f := fun r : Reaction => r.k * ((r.prod i : ℝ) - r.reac i) * ∏ j, x j ^ r.reac j
  change (N.map f).sum = ∑ k : Fin N.length, f (N.get k)
  rw [← List.sum_ofFn]
  change (N.map f).sum = (List.ofFn (f ∘ N.get)).sum
  rw [← List.map_ofFn, List.ofFn_get]

theorem main : H1 → H2 → OMA.R_chem_chaos_four_reactions_two_molecules_R1.H3 := by
  intro hb hu N hn hs hfull hpos hchaos
  obtain ⟨c, hc, hz⟩ := hpos
  let A := fun k : Fin N.length => (N.get k).reac
  let B := fun k : Fin N.length => (N.get k).prod
  let S : Matrix (Fin 3) (Fin N.length) ℝ := Matrix.of fun i k => (B k i : ℝ) - A k i
  have rank3 : S.rank = 3 := by
    have hi : Function.Injective S.transpose.mulVecLin := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro w hw
      apply hfull
      intro k
      have eq : ∑ i, S i k * w i = 0 := congrFun hw k
      simpa only [S, Matrix.of_apply, A, B, mul_comm] using eq
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hi]
    simp
  have hz' : S.mulVec c = 0 := by
    funext i
    change ∑ k, S i k * c k = 0
    simpa only [S, Matrix.of_apply, A, B, mul_comm] using hz i
  let y := fun k : Fin N.length => log ((N.get k).k / c k)
  obtain ⟨b, z, r, he, ho⟩ := log_decompose A y
  let q := fun i => exp (z i) * exp b
  have hp (k : Fin N.length) := hs (N.get k) (List.get_mem N k)
  apply normalized hb hu hn A B (fun k => (hp k).2) rank3 c hc hz' q
    (fun i => mul_pos (exp_pos _) (exp_pos _)) r ho
  refine diagonal_transfer z ?_ hchaos
  intro x i
  rw [field_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have rel : (N.get k).k = exp b * (∏ j, exp (z j) ^ A k j) * exp (r k) * c k := by
    have e := congrArg exp (he k)
    dsimp only [y] at e
    rw [exp_log (div_pos (hp k).1 (hc k)), exp_add, exp_add, exp_sum] at e
    simp_rw [exp_nat_mul] at e
    exact (div_eq_iff (hc k).ne').mp e
  rw [rel]
  simp only [mul_pow, Finset.prod_mul_distrib, q, Matrix.of_apply, A, B]
  ring

end OMA.R_chem_chaos_four_reactions_two_molecules_R1_H3_R1
