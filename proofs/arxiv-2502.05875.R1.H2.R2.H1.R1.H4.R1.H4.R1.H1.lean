import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1_H4_R1

/-!
# A marked embedding by splitting the vertices

Keep the marked vertex. Replace each other vertex by a centre and two
leaves joined to it by bonds of order three. Orient the old pairs by
any linear order placing the marked vertex first. Route a finite bond
from the earlier centre to the first leaf of the later vertex. An
infinite bond instead gives two bonds of order three, one to each leaf.

Copy each coordinate onto its block. Each new block sum is a real root
and their Gram matrix recovers the old one. To see that the section
contains no further positive roots, pull back a positive root in the
image. Its norm is two. Reflect across a block on which the pairing
times the height is at least one. Either the vector already lies on
that axis, or the real-root sign theorem leaves us in the positive
cone. The height squared then falls by at least one.

This proof is the theoretical researcher's marked construction, using
the independent researcher's geometric representation as detailed below.
-/

/-!
Geometric representation adapted from the team's proof of
arxiv-2502.05875.R1.H2.R2.H3.R1.H2, based on the earlier
arxiv-2502.05875.R1.H2.R2.H1.R1.H2.
The independent researcher developed the Tits representation.
We retain here its sign conclusion for real roots.
-/
noncomputable section
namespace Tits234
open CoxeterSystem Finset OMA.S_arxiv_2502_05875

private lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr

private lemma simpleRoot_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I) (i : I) :
    simpleRoot i ∈ positiveRoots M := by
  classical
  refine ⟨fun j => ?_, i, [], rfl⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]

section TitsRep

variable {B : Type*} [Fintype B] [DecidableEq B]

omit [Fintype B] in
private def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] in
private lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

omit [Fintype B] in
private lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]

omit [Fintype B] in
private lemma cEntry_nonpos_of_ne (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) :
    cEntry M i j ≤ 0 := by
  unfold cEntry
  rw [if_neg h]
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h2 : 2 ≤ M i j := by
      have h1 : M i j ≠ 1 := M.off_diagonal i j h
      omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      exact_mod_cast h2
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (Nat.cast_nonneg (M i j))], hle⟩
    linarith

private def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j

private lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

private lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]

private def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring

private lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl

private lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring

private lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring

private lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ

private lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring

private lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]

private lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]

private lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]

omit [Fintype B] [DecidableEq B] in
private lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

private lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3

private lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith

private def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩

private lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i

omit [Fintype B] [DecidableEq B] in
private def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0

omit [Fintype B] in
private lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this

omit [Fintype B] [DecidableEq B] in
private lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')

private lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  classical
  by_cases hm : M i j = 0
  · have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  · have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]

omit [Fintype B] [DecidableEq B] in
private lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩

private theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab

omit [Fintype B] [DecidableEq B] in
private def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)

private lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]

private lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring

private lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  classical
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h

private def bilinForm (M : CoxeterMatrix B) (v y : B → ℝ) : ℝ :=
  ∑ i : B, v i * bilin M i y

private lemma bilinForm_sRefl (M : CoxeterMatrix B) (k : B) (v y : B → ℝ) :
    bilinForm M (sRefl M k v) (sRefl M k y) = bilinForm M v y := by
  unfold bilinForm
  have h1 : ∀ i : B, sRefl M k v i * bilin M i (sRefl M k y) =
      v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
      (if i = k then 2 * bilin M k v * bilin M k y -
        4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
    intro i
    rw [sRefl_apply, bilin_sRefl]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
    · rw [if_neg hik, if_neg hik]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    cEntry_self]
  have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
    calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
      _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cEntry_symm]; ring
      _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
  rw [hsum]; ring

private theorem bilinForm_titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (v y : B → ℝ) :
    bilinForm M (titsRep cs x v) (titsRep cs x y) = bilinForm M v y := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
  induction ω generalizing v y with
  | nil => simp
  | cons k ω ih =>
    rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
    rw [bilinForm_sRefl, ih]

private lemma bilinForm_single_self (M : CoxeterMatrix B) (i : B) :
    bilinForm M (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  unfold bilinForm
  simp [Pi.single_apply, bilin_single, cEntry_self]

private lemma bilinForm_root {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) :
    bilinForm M (titsRep cs w (Pi.single i 1)) (titsRep cs w (Pi.single i 1)) = 1 := by
  rw [bilinForm_titsRep, bilinForm_single_self]

private lemma bilinForm_zero_left (M : CoxeterMatrix B) (y : B → ℝ) :
    bilinForm M 0 y = 0 := by
  unfold bilinForm
  simp

end TitsRep
section Signs
open scoped Classical
variable {I : Type}

private lemma coe_simple (i : I) : ⇑(simpleRoot i) = Pi.single i (1 : ℝ) := by
  ext j
  simp only [simpleRoot_eq_single, Finsupp.single_apply, Pi.single_apply, eq_comm]

private lemma entry (M : CoxeterMatrix I) (i j : I) : cartan M j i = 2 * cEntry M i j := by
  rw [cEntry_symm]
  by_cases e : j = i
  · subst j
    rw [cartan_diag, cEntry_self, mul_one]
  simp only [cartan, cEntry, if_neg e]
  split <;> ring

private lemma coe_reflect [Fintype I] (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    ⇑(reflect M v i) = sRefl M i v := by
  have E : v.sum (fun j z => z * cartan M j i) = 2 * bilin M i v := by
    rw [Finsupp.sum_fintype v (fun j z => z * cartan M j i) (fun _ => zero_mul _), bilin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  rw [reflect, Finsupp.coe_sub, Finsupp.coe_smul, coe_simple, E, sRefl_apply]

private lemma coe_word [Fintype I] (M : CoxeterMatrix I) (w : List I) (v : RootSpace I) :
    ⇑(w.foldl (reflect M) v) =
      titsRep M.toCoxeterSystem (M.toCoxeterSystem.wordProd w.reverse) v := by
  induction w generalizing v with
  | nil => simp
  | cons i w ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton, map_mul, Module.End.mul_apply, titsRep_simple, coe_reflect]

theorem word_sign [Fintype I] (M : CoxeterMatrix I) (w : List I) (i : I) :
    (∀ j, 0 ≤ (w.foldl (reflect M) (simpleRoot i)) j) ∨
    (∀ j, (w.foldl (reflect M) (simpleRoot i)) j ≤ 0) := by
  have h := titsRep_root_pos_or_neg M.toCoxeterSystem
    (M.toCoxeterSystem.wordProd w.reverse) i
  rw [coe_word, coe_simple]
  rcases h with p | n
  · exact .inl p.1
  exact .inr fun j => neg_nonneg.mp (n.1 j)
end Signs
end Tits234
end

noncomputable section
namespace Split234
open OMA.S_arxiv_2502_05875

/-! ### The connected finite-bond diagram -/

section
open scoped Classical
abbrev Leaf {T : Type} (i : T) := { j : T // j ≠ i } × Bool
abbrev Nodes {T : Type} (i : T) := T ⊕ Leaf i

variable {T : Type} [LinearOrder T] (D : CoxeterMatrix T) (i : T)

def bond (n : ℕ) (b : Bool) : ℕ :=
  if n = 0 then 3 else if b then 2 else n

def cross (r : T) (l : Leaf i) : ℕ :=
  if r = l.1.val then 3 else
  if r = i ∨ r < l.1.val then bond (D r l.1.val) l.2 else 2

def edge : Nodes i → Nodes i → ℕ
  | .inl r, .inl s => if r=s then 1 else 2
  | .inr a, .inr b => if a=b then 1 else 2
  | .inl r, .inr l | .inr l, .inl r => cross D i r l

lemma good_cross (r : T) (l : Leaf i) : 2 ≤ cross D i r l := by
  unfold cross bond
  split
  · decide
  next ne =>
    have h := D.off_diagonal r l.1.val ne
    split_ifs <;> omega

def doubled : CoxeterMatrix (Nodes i) where
  M := Matrix.of (edge D i)
  isSymm := by
    ext a b
    cases a <;> cases b <;> simp [Matrix.transpose_apply,edge,eq_comm]
  diagonal := by
    rintro (a|a) <;> simp [edge]
  off_diagonal := by
    rintro (a|a) (b|b) h
    · simpa [edge] using h
    · exact ne_of_gt (good_cross D i a b)
    · exact ne_of_gt (good_cross D i b a)
    · simpa [edge] using h

theorem finiteBonds (u v : Nodes i) : doubled D i u v ≠ 0 := by
  cases u with
  | inl a =>
    cases v with
    | inl b => simp [doubled,edge]; split <;> decide
    | inr b => exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (good_cross D i a b))
  | inr a =>
    cases v with
    | inl b => exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (good_cross D i b a))
    | inr b => simp [doubled,edge];split <;> decide

theorem bipartite : ∃ f : Nodes i → Bool,
    ∀ a b, a ≠ b → f a = f b → doubled D i a b = 2 := by
  refine ⟨Sum.elim (fun _ => false) (fun _ => true), ?_⟩
  rintro (a|a) (b|b) h eq <;> simp_all [doubled,edge]

omit [LinearOrder T] in
theorem card_nodes [Finite T] (s : 3 ≤ Nat.card T) : 7 ≤ Nat.card (Nodes i) := by
  let _ := Fintype.ofFinite T
  have e : Fintype.card { j : T // j ≠ i } = Fintype.card T - 1 :=
    (Fintype.card_subtype_compl (fun j => j = i)).trans (by rw [Fintype.card_subtype_eq])
  rw [Nat.card_eq_fintype_card] at s
  rw [Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_prod,e,Fintype.card_bool]
  omega

abbrev Reach (a b : Nodes i) := Relation.ReflTransGen (fun j k => doubled D i j k ≠ 2) a b

theorem back {a b : Nodes i} (h : Reach D i a b) : Reach D i b a := by
  induction h with
  | refl => exact .refl
  | @tail x y _ eq ih =>
    exact .head (by rw [(doubled D i).symmetric y x]; exact eq) ih

theorem oriented (a b : T) (ne : a ≠ b) (nb : b ≠ i)
    (lt : a=i ∨ a<b) (e : D a b ≠ 2) : Reach D i (.inl a) (.inl b) := by
  let l : Leaf i := (⟨b, nb⟩, false)
  refine .tail (.single (b:=Sum.inr l) ?_) ?_
  · change cross D i a l ≠ 2
    simp [cross,l,ne,lt,bond]
    split <;> simp_all
  change cross D i b l ≠ 2
  simp [cross,l]

theorem connected (h : ∀ a b : T, Relation.ReflTransGen (fun j k => D j k ≠ 2) a b) :
    ∀ a b, Reach D i a b := by
  have g : ∀ a b : T, Reach D i (.inl a) (.inl b) := by
    intro a b
    induction h a b with
    | refl => exact .refl
    | @tail s t _ z ih =>
      apply ih.trans
      by_cases e : s=t
      · subst t; exact .refl
      by_cases r : t=i
      · apply back
        exact oriented D i t s (Ne.symm e) (by exact fun eq => e (eq.trans r.symm)) (.inl r)
          (by rw [D.symmetric];exact z)
      by_cases p : s=i ∨ s<t
      · exact oriented D i s t e r p z
      push Not at p
      apply back
      exact oriented D i t s (Ne.symm e) p.1 (.inr (lt_of_le_of_ne p.2 (Ne.symm e)))
        (by rw [D.symmetric];exact z)
  have f : ∀ a : Nodes i, Reach D i a (.inl i) := by
    rintro (a|a)
    · exact g a i
    exact .head (by change cross D i a.1.val a ≠ 2; simp [cross]) (g a.1.val i)
  exact fun a b => (f a).trans (back D i (f b))
end

/-! ### The Cartan form and reflections in arbitrary real roots -/

section
open scoped Classical
section Polar
variable {T : Type} (D : CoxeterMatrix T)

theorem e_apply (i j : T) [DecidableEq T] :
    simpleRoot i j = if i = j then 1 else 0 := by
  have he : simpleRoot i = Finsupp.single i (1 : ℝ) := by unfold simpleRoot; congr
  rw [he, Finsupp.single_apply]

theorem cartan_symm (i j : T) : cartan D i j = cartan D j i := by
  unfold cartan
  rw [D.symmetric i j]

theorem cartan_self (i : T) : cartan D i i = 2 := by
  simp [cartan, Real.cos_pi]

def IsReal (v : RootSpace T) : Prop :=
  ∃ (i : T) (w : List T), w.foldl (reflect D) (simpleRoot i) = v

lemma isReal_e (i : T) : IsReal D (simpleRoot i) := ⟨i, [], rfl⟩

lemma isReal_s {v : RootSpace T} (hv : IsReal D v) (i : T) :
    IsReal D (reflect D v i) := by
  obtain ⟨j,w,rfl⟩ := hv
  exact ⟨j,w ++ [i],by rw [List.foldl_append]; rfl⟩

variable [Fintype T]

def form (v w : RootSpace T) : ℝ := ∑ i, v i * ∑ j, cartan D i j * w j

lemma form_symm (v w : RootSpace T) : form D v w = form D w v := by
  unfold form
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cartan_symm D j i]
  ring

lemma form_add (x y z : RootSpace T) : form D (x+y) z = form D x z + form D y z := by
  simp only [form,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]

lemma form_sub (x y z : RootSpace T) : form D (x-y) z = form D x z - form D y z := by
  simp only [form,Finsupp.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma form_smul (t : ℝ) (x y : RootSpace T) : form D (t • x) y = t * form D x y := by
  simp only [form,Finsupp.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma form_e (v : RootSpace T) (i : T) :
    form D (simpleRoot i) v = ∑ j, cartan D i j * v j := by
  simp [form,e_apply]

lemma form_ee (i j : T) : form D (simpleRoot i) (simpleRoot j) = cartan D i j := by
  rw [form_e]
  simp [e_apply]

def turn (b v : RootSpace T) : RootSpace T := v - form D v b • b

theorem turn_e (i : T) (v : RootSpace T) : turn D (simpleRoot i) v = reflect D v i := by
  unfold turn reflect
  rw [form_symm,form_e,Finsupp.sum_fintype v (fun j z => z * cartan D j i) (fun _ => zero_mul _)]
  have he : ∀ j, cartan D i j * v j = v j * cartan D j i :=
    fun j => by rw [cartan_symm D i j,mul_comm]
  simp_rw [he]

lemma turn_turn {b : RootSpace T} (hb : form D b b = 2) (v : RootSpace T) :
    turn D b (turn D b v) = v := by
  unfold turn
  rw [form_sub,form_smul,hb]
  module

lemma turn_pres {b : RootSpace T} (hb : form D b b = 2) (v w : RootSpace T) :
    form D (turn D b v) (turn D b w) = form D v w := by
  unfold turn
  rw [form_sub,form_smul,form_symm D v,form_symm D b (_ - _),form_sub,form_sub,
    form_smul,form_smul,hb,form_symm D w v,form_symm D b v]
  ring

theorem s_twice (i : T) (v : RootSpace T) : reflect D (reflect D v i) i = v := by
  simp only [← turn_e]
  exact turn_turn D (by rw [form_ee,cartan_self]) v

lemma conjugate (i : T) (a v : RootSpace T) :
    turn D (reflect D a i) v = reflect D (turn D a (reflect D v i)) i := by
  have h : form D (simpleRoot i) (simpleRoot i) = 2 := by rw [form_ee,cartan_self]
  have e : form D (reflect D v i) a = form D v (reflect D a i) := by
    rw [← turn_e,← turn_e,← turn_pres D h v (turn D (simpleRoot i) a),turn_turn D h a]
  unfold turn
  rw [e,← turn_e D i (_ - _)]
  unfold turn
  rw [form_sub,form_smul]
  have k := s_twice D i v
  rw [← turn_e D i (reflect D v i)] at k
  unfold turn at k
  have ha : reflect D a i = a - form D a (simpleRoot i) • simpleRoot i := (turn_e D i a).symm
  generalize form D v (reflect D a i) = r
  rw [ha]
  conv_lhs => lhs; rw [← k]
  module

theorem real_norm {a : RootSpace T} (ha : IsReal D a) : form D a a = 2 := by
  obtain ⟨i,w,rfl⟩ := ha
  induction w using List.reverseRecOn with
  | nil => rw [List.foldl_nil,form_ee,cartan_self]
  | append_singleton w j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,← turn_e,
      turn_pres D (by rw [form_ee,cartan_self]),ih]

theorem real_turn {a v : RootSpace T} (ha : IsReal D a) (hv : IsReal D v) :
    IsReal D (turn D a v) := by
  obtain ⟨i,w,rfl⟩ := ha
  induction w using List.reverseRecOn generalizing v with
  | nil => rw [List.foldl_nil,turn_e]; exact isReal_s D hv i
  | append_singleton w j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,conjugate]
    exact isReal_s D (ih (isReal_s D hv j)) j
end Polar
end

/-! ### Descent to the original real roots -/

section
open scoped Classical
section Flat
variable {T U : Type} [Fintype T] [Fintype U]
    (D : CoxeterMatrix T) (M : CoxeterMatrix U)

lemma choose_wall (x : RootSpace T) (nx : ∀ i, 0 ≤ x i) (hx : form D x x = 2) :
    ∃ i : T, 1 ≤ (∑ j, x j) * form D x (simpleRoot i) := by
  let h := ∑ j, x j
  have hp : 0 < h := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
      by_contra! p
      have ex : x = 0 := Finsupp.ext fun i => le_antisymm (p i) (nx i)
      simp [ex,form] at hx
    exact Finset.sum_pos' (fun j _ => nx j) ⟨i,Finset.mem_univ _,hi⟩
  by_contra! p
  have bound : h * form D x x ≤ h := by
    unfold form
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    have m := p i
    rw [form_symm,form_e] at m
    exact mul_le_of_le_one_right (nx i) m.le
  rw [hx] at bound
  linarith

lemma height_step (x : RootSpace T) (i : T) :
    (∑ j, (reflect D x i) j) = (∑ j, x j) - form D x (simpleRoot i) := by
  rw [← turn_e]
  simp [turn,e_apply,Finset.sum_sub_distrib]

lemma axis_case (x : RootSpace T) (i : T) (nx : ∀ j, 0 ≤ x j)
    (hx : form D x x = 2) (nn : ∀ j, (reflect D x i) j ≤ 0) :
    IsReal D x := by
  have e : x = x i • simpleRoot i := by
    ext j
    by_cases h : i = j
    · subst j; simp [e_apply]
    have m := nn j
    rw [← turn_e] at m
    simp [turn,e_apply,h] at m
    simpa [e_apply,h] using le_antisymm m (nx j)
  have f : form D (x i • simpleRoot i) (x i • simpleRoot i) = 2 := by rw [← e,hx]
  rw [form_smul,form_symm,form_smul,form_ee,cartan_self] at f
  have t : x i = 1 := by nlinarith [nx i]
  rw [e,t,one_smul]
  exact isReal_e D i

variable (f : RootSpace T →ₗ[ℝ] RootSpace U)
    (iso : ∀ x y, form M (f x) (f y) = form D x y)
    (real : ∀ i, IsReal M (f (simpleRoot i)))
    (pos : ∀ a, (∀ j, 0 ≤ f a j) ↔ ∀ i, 0 ≤ a i)

include iso in
lemma intertwine (x : RootSpace T) (i : T) :
    f (reflect D x i) = turn M (f (simpleRoot i)) (f x) := by
  rw [← turn_e,turn,turn,iso,map_sub,map_smul]

include iso real in
lemma send_real {x : RootSpace T} (h : IsReal D x) : IsReal M (f x) := by
  obtain ⟨i,w,rfl⟩ := h
  induction w using List.reverseRecOn with
  | nil => exact real i
  | append_singleton w j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,intertwine D M f iso]
    exact real_turn M (real j) ih

include iso real pos in
theorem pull_real (n : ℕ) (x : RootSpace T) (nx : ∀ i, 0 ≤ x i)
    (hx : IsReal M (f x)) (h : (∑ i, x i)^2 ≤ (n : ℝ)) : IsReal D x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have norm : form D x x = 2 := (iso x x).symm.trans (real_norm M hx)
    obtain ⟨i,step⟩ := choose_wall D x nx norm
    have root : IsReal M (f (reflect D x i)) := by
      rw [intertwine D M f iso]
      exact real_turn M (real i) hx
    have sign : (∀ j, 0 ≤ (reflect D x i) j) ∨ ∀ j, (reflect D x i) j ≤ 0 := by
      obtain ⟨k,w,eq⟩ := root
      have sg := Tits234.word_sign M w k
      rw [eq] at sg
      rcases sg with a | b
      · exact Or.inl ((pos _).mp a)
      right
      have z : ∀ j, 0 ≤ f (-(reflect D x i)) j := by
        intro j
        rw [map_neg,Finsupp.neg_apply]
        exact neg_nonneg.mpr (b j)
      intro j
      exact neg_nonneg.mp ((pos _).mp z j)
    rcases sign with pn | mn
    · have hp : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => nx j
      have yp : 0 ≤ ∑ j, (reflect D x i) j := Finset.sum_nonneg fun j _ => pn j
      have bp : 0 ≤ form D x (simpleRoot i) := by
        by_contra! neg
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hp neg.le]
      have ht := height_step D x i
      have decrease : (∑ j, (reflect D x i) j)^2 + 1 ≤ (n : ℝ) := by
        nlinarith [mul_nonneg yp bp,
          congrArg (fun t : ℝ => t * ((∑ j, (reflect D x i) j) + ∑ j, x j)) ht]
      have nz : 0 < n := by
        by_contra! hn
        have en : n = 0 := by omega
        rw [en,Nat.cast_zero] at decrease
        nlinarith [sq_nonneg (∑ j, (reflect D x i) j)]
      have q := ih (n-1) (by omega) _ pn root (by
        rw [Nat.cast_sub (by omega),Nat.cast_one]
        linarith)
      have ret := isReal_s D q i
      rwa [s_twice] at ret
    exact axis_case D x i nx norm mn

include iso real pos in
theorem exact_section (x : RootSpace T) :
    f x ∈ positiveRoots M ↔ x ∈ positiveRoots D := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_gt ((∑ j, x j)^2)
    have nn := (pos x).mp h.1
    exact ⟨nn,pull_real D M f iso real pos n x nn h.2 hn.le⟩
  exact fun h => ⟨(pos x).mpr h.1,send_real D M f iso real h.2⟩

end Flat
end

/-! ### The coordinate section and its block roots -/

section
open scoped Classical
section Duplicate
variable {T : Type} [Fintype T] (i : T)

def parent : Nodes i → T := Sum.elim id fun l => l.1.val

def diagMap : RootSpace T →ₗ[ℝ] RootSpace (Nodes i) where
  toFun x := Finsupp.equivFunOnFinite.symm (fun b => x (parent i b))
  map_add' x y := by ext; rfl
  map_smul' t x := by ext; rfl

theorem coord (x : RootSpace T) (b : Nodes i) :
    diagMap i x b = x (parent i b) := rfl

theorem diag_inj : Function.Injective (diagMap i) :=
  fun _ _ e => Finsupp.ext fun j => congrArg (fun x : RootSpace (Nodes i) => x (.inl j)) e

theorem diag_nonneg (x : RootSpace T) :
    (∀ b, 0 ≤ diagMap i x b) ↔ ∀ j, 0 ≤ x j :=
  ⟨fun h j => h (.inl j),fun h b => h (parent i b)⟩

def diff (l : Leaf i) : RootSpace (Nodes i) →ₗ[ℝ] ℝ where
  toFun x := x (.inr l) - x (.inl l.1.val)
  map_add' x y := by simp; ring
  map_smul' t x := by simp [mul_sub]

theorem diag_kernel (x : RootSpace (Nodes i)) :
    (∀ l, diff i l x = 0) ↔ ∃ a : RootSpace T, diagMap i a = x := by
  constructor
  · intro p
    refine ⟨Finsupp.equivFunOnFinite.symm (fun k => x (.inl k)),?_⟩
    ext b
    cases b with
    | inl k => rfl
    | inr l => exact (sub_eq_zero.mp (p l)).symm
  rintro ⟨a,rfl⟩ l
  exact sub_self _

abbrev center (r : T) : RootSpace (Nodes i) := simpleRoot (.inl r)
abbrev tip (l : Leaf i) : RootSpace (Nodes i) := simpleRoot (.inr l)

theorem marked : diagMap i (simpleRoot i) = center i i := by
  ext b
  rw [coord]
  rcases b with b|⟨⟨j,h⟩,k⟩
  · simp [center,e_apply,parent]
  simp [center,e_apply,parent,Ne.symm h]

theorem unmarked (r : T) (h : r ≠ i) :
    diagMap i (simpleRoot r) =
      center i r + tip i (⟨r,h⟩,false) + tip i (⟨r,h⟩,true) := by
  ext b
  rw [coord]
  rcases b with b|⟨⟨j,z⟩,k⟩
  · simp [center,tip,e_apply,parent]
  cases k <;> simp [center,tip,e_apply,parent,Subtype.mk.injEq]

variable [LinearOrder T] (D : CoxeterMatrix T)

theorem c_tip (r : T) (h : r ≠ i) (b : Bool) :
    form (doubled D i) (center i r) (tip i (⟨r,h⟩,b)) = -1 := by
  rw [center,tip,form_ee]
  change (if cross D i r (⟨r,h⟩,b) = 0 then -2 else
    -2 * Real.cos (Real.pi / (cross D i r (⟨r,h⟩,b) : ℝ))) = -1
  norm_num [cross,Real.cos_pi_div_three]

theorem tips (l m : Leaf i) (h : l ≠ m) :
    form (doubled D i) (tip i l) (tip i m) = 0 := by
  rw [tip,tip,form_ee]
  simp [cartan,doubled,edge,h,Real.cos_pi_div_two]

theorem centers (r s : T) (h : r ≠ s) :
    form (doubled D i) (center i r) (center i s) = 0 := by
  rw [center,center,form_ee]
  simp [cartan,doubled,edge,h,Real.cos_pi_div_two]

theorem diag_word (r : T) : IsReal (doubled D i) (diagMap i (simpleRoot r)) := by
  by_cases h : r = i
  · subst r
    rw [marked]
    exact isReal_e _ _
  rw [unmarked i r h]
  let l : Leaf i := (⟨r,h⟩,false)
  let m : Leaf i := (⟨r,h⟩,true)
  have f : IsReal (doubled D i) (center i r + tip i l) := by
    have e := real_turn (doubled D i) (isReal_e _ (.inr l)) (isReal_e _ (.inl r))
    change IsReal _ (turn _ (tip i l) (center i r)) at e
    unfold turn at e
    rw [show form (doubled D i) (center i r) (tip i l) = -1 from c_tip i D r h false] at e
    simpa using e
  have g := real_turn (doubled D i) (isReal_e _ (.inr m)) f
  change IsReal _ (turn _ (tip i m) (center i r + tip i l)) at g
  unfold turn at g
  rw [form_add,tips i D l m (by simp [l,m]),
    show form (doubled D i) (center i r) (tip i m) = -1 from c_tip i D r h true] at g
  simpa [m,l] using g

end Duplicate
end

/-! ### The Gram identity on block roots and on all vectors -/

section
open scoped Classical
section Gram
variable {T : Type} [Fintype T] [LinearOrder T]
    (D : CoxeterMatrix T) (i : T)

lemma directed (r s : T) (e : r ≠ s) (h : s ≠ i) (dir : r = i ∨ r < s) :
    form (doubled D i) (center i r) (diagMap i (simpleRoot s)) = cartan D r s := by
  rw [unmarked i s h,form_symm,form_add,form_add,centers i D s r (Ne.symm e)]
  rw [form_symm, form_symm _ (tip _ _), tip, tip, center, form_ee, form_ee]
  by_cases z : D r s = 0
  · norm_num [cartan,doubled,edge,cross,e,dir,bond,z,Real.cos_pi_div_three]
  simp [cartan,doubled,edge,cross,e,dir,bond,z,Real.cos_pi_div_two]

lemma backward (r s : T) (e : r ≠ s) (h : s ≠ i) (dir : r = i ∨ r < s) :
    form (doubled D i) (center i s) (diagMap i (simpleRoot r)) = 0 := by
  by_cases eq : r = i
  · subst r
    rw [marked,centers i D s i h]
  rw [unmarked i r eq,form_symm,form_add,form_add,centers i D r s e]
  rw [form_symm,form_symm _ (tip _ _),tip,tip,center,form_ee,form_ee]
  simp [cartan,doubled,edge,cross,Ne.symm e,h,not_lt_of_ge (dir.resolve_left eq).le,
    Real.cos_pi_div_two]

lemma tip_expand (r s : T) (e : r ≠ s) (h : s ≠ i) (a : Leaf i) (ha : a.1.val = r) :
    form (doubled D i) (tip i a) (diagMap i (simpleRoot s)) =
      form (doubled D i) (tip i a) (center i s) := by
  rw [unmarked i s h,form_symm,form_add,form_add]
  have ne (b : Bool) : ((⟨s,h⟩,b) : Leaf i) ≠ a := by
    intro w
    have := congrArg (fun l : Leaf i => l.1.val) w
    exact e (ha.symm.trans this.symm)
  rw [tips i D _ _ (ne false),tips i D _ _ (ne true),add_zero,add_zero,form_symm]

theorem gram_forward (r s : T) (e : r ≠ s) (h : s ≠ i) (dir : r = i ∨ r < s) :
    form (doubled D i) (diagMap i (simpleRoot r)) (diagMap i (simpleRoot s)) =
    cartan D r s := by
  have b := backward D i r s e h dir
  have a := directed D i r s e h dir
  by_cases eq : r = i
  · subst r
    rw [marked]
    exact a
  rw [unmarked i r eq,form_add,form_add,a,
      tip_expand D i r s e h _ rfl,tip_expand D i r s e h _ rfl]
  rw [unmarked i r eq,form_symm,form_add,form_add,centers i D r s e] at b
  linarith

theorem gram (r s : T) :
    form (doubled D i) (diagMap i (simpleRoot r)) (diagMap i (simpleRoot s)) =
      cartan D r s := by
  by_cases eq : r = s
  · subst s; rw [real_norm _ (diag_word i D r),cartan_self]
  by_cases f : s ≠ i ∧ (r=i ∨ r<s)
  · exact gram_forward D i r s eq f.1 f.2
  rw [form_symm,cartan_symm]
  have ri : r ≠ i := by
    intro g
    exact f ⟨fun h => eq (g.trans h.symm),.inl g⟩
  apply gram_forward D i s r (Ne.symm eq) ri
  by_cases m : s=i
  · exact .inl m
  exact .inr (lt_of_le_of_ne (le_of_not_gt (fun z => f ⟨m,.inr z⟩)) (Ne.symm eq))

end Gram

section Extend
variable {T U : Type} [Fintype T] [Fintype U]
    (D : CoxeterMatrix T) (M : CoxeterMatrix U)

lemma expansion (x : RootSpace T) : ∑ r : T, x r • simpleRoot r = x := by
  ext j
  simp [Finsupp.finsetSum_apply,e_apply]

lemma pairing_sum (f : RootSpace T →ₗ[ℝ] RootSpace U) (x : RootSpace T) (v : RootSpace U) :
    form M (f x) v = ∑ r, x r * form M (f (simpleRoot r)) v := by
  conv_lhs => rw [← expansion x,map_sum]
  have a (s : Finset T) :
      form M (∑ r ∈ s, f (x r • simpleRoot r)) v =
        ∑ r ∈ s, x r * form M (f (simpleRoot r)) v := by
    induction s using Finset.induction_on with
    | empty => simp [form]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,form_add,ih,map_smul,form_smul]
  exact a Finset.univ

theorem extend_gram (f : RootSpace T →ₗ[ℝ] RootSpace U)
    (g : ∀ r s, form M (f (simpleRoot r)) (f (simpleRoot s)) = cartan D r s)
    (x y : RootSpace T) : form M (f x) (f y) = form D x y := by
  rw [pairing_sum,form]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [form_symm M,pairing_sum]
  apply congrArg (x r * ·)
  exact Finset.sum_congr rfl fun s _ => by rw [g,cartan_symm D r s,mul_comm]

end Extend
end

/-! ### Transport of a negative vector -/

section
open scoped Classical
section Negative
variable {T U : Type} [Fintype T] [Fintype U]
    (D : CoxeterMatrix T) (M : CoxeterMatrix U)

lemma make_vector (J : Finset T) (t : ↥J → ℝ) :
    ∃ x : RootSpace T, form D x x =
      ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j := by
  let x : RootSpace T := Finsupp.equivFunOnFinite.symm
    (fun r => if h : r ∈ J then t ⟨r,h⟩ else 0)
  have ex (r : ↥J) : x r.val = t r := dif_pos r.property
  have xn (r : T) (hr : r ∉ J) : x r = 0 := dif_neg hr
  have sub (g : T → ℝ) (zero : ∀ j ∉ J, g j = 0) : ∑ j, g j = ∑ j : ↥J, g j.val := by
    have eq : ∑ j ∈ J, g j = ∑ j, g j :=
      Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => zero j hj)
    exact eq.symm.trans (Finset.sum_attach J g).symm
  refine ⟨x,?_⟩
  rw [form,sub (fun i => x i * ∑ j, cartan D i j * x j) (fun i hi => by rw [xn i hi,zero_mul])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ex,sub (fun j => cartan D i.val j * x j) (fun j hj => by rw [xn j hj,mul_zero])]
  simp_rw [ex]

theorem send_negative (f : RootSpace T →ₗ[ℝ] RootSpace U)
    (iso : ∀ x y, form M (f x) (f y) = form D x y)
    (neg : ∃ (J : Finset T) (t : ↥J → ℝ),
      ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j < 0) :
    ∃ (J : Finset U) (t : ↥J → ℝ),
      ∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j < 0 := by
  obtain ⟨J,t,h⟩ := neg
  obtain ⟨x,hx⟩ := make_vector D J t
  refine ⟨Finset.univ,fun k => f x k.val,?_⟩
  have all (p : U → ℝ) : ∑ k : ↥(Finset.univ : Finset U), p k.val = ∑ k, p k :=
    Finset.sum_attach Finset.univ p
  have mv (k : U) : ∑ l : ↥(Finset.univ : Finset U), cartan M k l.val * f x l.val =
      ∑ l, cartan M k l * f x l := all (fun l => cartan M k l * f x l)
  simp_rw [mv]
  rw [all (fun k => f x k * ∑ l, cartan M k l * f x l)]
  change form M (f x) (f x) < 0
  rwa [iso,hx]
end Negative
end

end Split234
end

open OMA.S_arxiv_2502_05875
open Split234

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1_H4_R1.H1 := by
  intro T _ size D conn neg i
  let _ := Fintype.ofFinite T
  let _ : LinearOrder T := LinearOrder.lift' (Fintype.equivFin T) (Fintype.equivFin T).injective
  have iso := extend_gram D (doubled D i) (diagMap i) (gram D i)
  exact ⟨Nodes i, inferInstance, doubled D i, card_nodes i size,
    connected D i conn, send_negative D _ (diagMap i) iso neg,
    finiteBonds D i, bipartite D i, Sum.inl i, diagMap i, diag_inj i, marked i,
    exact_section D (doubled D i) (diagMap i) iso (diag_word i D) (diag_nonneg i),
    Leaf i, inferInstance, diff i, diag_kernel i⟩
