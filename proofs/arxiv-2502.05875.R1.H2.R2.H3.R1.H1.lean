import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H3_R1

/-!
# Profinite semidistributive extended weak order in affine type

This proof treats every finite connected singular positive semidefinite
diagram of rank at least three. In particular it allows nontrivial edge
weights. We prove that arbitrary joins are two-root closures of unions,
and that every cover differs by just one root. The wall refinement
argument then gives both semidistributive laws and separating complete
finite quotients.

For the affine lattice and cover results see Barkley and Speyer,
arXiv 2311.05737, and for the profinite conjecture see Barkley,
arXiv 2502.05875. We adapt the join construction in our earlier proof
of arxiv-2502.05875.R1.H2.R2.H1.R1.H3 and the wall argument in our
proof of its H2 sibling. The join proof uses weak separation, signed
orthogonal splittings and angular sweeps on finite height windows.
Projection to weighted diagrams requires a safe choice of cloned colour.

The additional argument for covers compares two prescribed differences.
On each finite window, at a symmetric state, add all currently legal
roots above one projected ray. Every subset of this change is legal.
Indeed, a common lifted word sends all roots over one ray to simple
roots in the corresponding row. No third positive root can lie strictly
between two of them. Stop on first distinguishing the marked lifts
and take an ultrafilter limit of the symmetric labels. The resulting
set still distinguishes the marks. Descent gives a strict intermediate
set downstairs. Finally the simple-wall quotient construction needs
only a lattice under inclusion and the single-root assertion.

The theoretical researcher constructed the finite-window, folding,
descent, invariant path, compactness and quotient arguments. The
independent researcher supplied the geometric representation, signed
root and polarity lemmas, adjacent angle argument, colouring and
simultaneous reflection proofs, including the common-word argument
for roots with the same projection. We retain our joint earlier
components here to keep this a single file with one import.
-/

/-! A finite carrier suffices for the sign of a real root.
The geometric representation is from the independent researcher's
proof of parabolic support, in the form used for the positive definite
case. The short sign argument below only needs a word in the carrier. -/

section

open OMA.S_arxiv_2502_05875
noncomputable section

namespace Ind222.RankTwo
lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr

lemma simpleRoot_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I) (i : I) :
    simpleRoot i ∈ positiveRoots M := by
  classical
  refine ⟨fun j => ?_, i, [], rfl⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  split_ifs <;> norm_num

lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]

lemma reflect_involutive {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    reflect M (reflect M v i) i = v := by
  classical
  set s : ℝ := v.sum fun j z => z * cartan M j i
  have hsingle : s • simpleRoot i = Finsupp.single i s := by
    rw [simpleRoot_eq_single, Finsupp.smul_single', mul_one]
  have hsum : ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) = -s := by
    have hadd : (v - s • simpleRoot i).sum (fun j z => z * cartan M j i) =
        v.sum (fun j z => z * cartan M j i) +
        (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) := by
      rw [sub_eq_add_neg]
      exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hneg : (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) = -2 * s := by
      rw [hsingle, ← Finsupp.single_neg, Finsupp.sum_single_index (zero_mul _), cartan_diag]
      ring
    rw [hadd, hneg]
    change s + -2 * s = -s
    ring
  unfold reflect
  change (v - s • simpleRoot i) -
    ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) • simpleRoot i = v
  rw [hsum]
  simp [neg_smul, sub_eq_add_neg, add_assoc]

lemma reflect_zero {I : Type*} (M : CoxeterMatrix I) (i : I) :
    reflect M 0 i = 0 := by
  simp [reflect]

lemma foldl_reflect_ne_zero {I : Type*} (M : CoxeterMatrix I) :
    ∀ (w : List I) (v : RootSpace I), v ≠ 0 → w.foldl (reflect M) v ≠ 0
  | [], v, hv => hv
  | i :: w, v, hv => by
      refine foldl_reflect_ne_zero M w _ ?_
      intro h0
      apply hv
      have := congrArg (fun u => reflect M u i) h0
      simpa [reflect_involutive, reflect_zero] using this

lemma ne_zero_of_mem_positiveRoots {I : Type*} {M : CoxeterMatrix I}
    {v : RootSpace I} (hv : v ∈ positiveRoots M) : v ≠ 0 := by
  classical
  rcases hv.2 with ⟨i, w, rfl⟩
  refine foldl_reflect_ne_zero M w _ ?_
  intro h0
  have h1 := congrArg (fun u : RootSpace I => u i) h0
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  norm_num at h1

lemma cartan_eq_zero_of_eq_two {I : Type*} (M : CoxeterMatrix I) {i j : I}
    (h : M i j = 2) : cartan M i j = 0 := by
  simp [cartan,h]
end Ind222.RankTwo

namespace RootWall222
open Ind222.RankTwo
open scoped Classical
variable {I : Type}

lemma flip_simple (M : CoxeterMatrix I) (i : I) :
    reflect M (simpleRoot i) i = -simpleRoot i := by
  rw [reflect, simpleRoot_eq_single, Finsupp.sum_single_index (zero_mul _),
    cartan_diag, one_mul]
  module

lemma reflect_pair (M : CoxeterMatrix I) (i : I)
    (u v : RootSpace I) (a b : ℝ) :
    reflect M (a • u + b • v) i = a • reflect M u i + b • reflect M v i := by
  have sm (v : RootSpace I) (a : ℝ) :
      (a • v).sum (fun j z => z * cartan M j i) =
        a • v.sum (fun j z => z * cartan M j i) := by
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.smul_sum]
    simp only [smul_eq_mul, mul_assoc]
  unfold reflect
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), sm, sm]
  simp only [smul_eq_mul]
  module

end RootWall222

namespace Carrier228
open CoxeterSystem Finset Ind222.RankTwo RootWall222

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
end TitsRep

section FiniteCarrier

private def restrictMatrix {I : Type*} (M : CoxeterMatrix I) (K : Finset I) : CoxeterMatrix ↥K where
  M := Matrix.of fun a b => M a.1 b.1
  isSymm := by
    ext a b
    exact M.symmetric b.1 a.1
  diagonal := fun a => M.diagonal a.1
  off_diagonal := fun a b hab => M.off_diagonal a.1 b.1 (Subtype.coe_ne_coe.mpr hab)

private lemma restrictMatrix_apply {I : Type*} (M : CoxeterMatrix I) (K : Finset I) (a b : ↥K) :
    restrictMatrix M K a b = M a.1 b.1 := rfl

private lemma cartan_eq_two_mul_cEntry {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (i j : I) :
    cartan M i j = 2 * cEntry M i j := by
  unfold cartan cEntry
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, M.diagonal i]
    simp [Real.cos_pi]
  · rw [if_neg hij]
    by_cases h0 : M i j = 0
    · rw [if_pos h0, if_pos h0]; ring
    · rw [if_neg h0, if_neg h0]; ring

private lemma cEntry_restrictMatrix {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (a b : ↥K) :
    cEntry (restrictMatrix M K) a b = cEntry M a.1 b.1 := by
  by_cases hab : a = b
  · subst hab; simp [cEntry]
  · have hval : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    by_cases h0 : M a.1 b.1 = 0 <;>
      simp [cEntry, hab, hval, restrictMatrix_apply, h0]

private def emb {I : Type*} (K : Finset I) (v : ↥K → ℝ) : RootSpace I := by
  classical
  exact Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm v)

private lemma emb_apply_mem {I : Type*} (K : Finset I) (v : ↥K → ℝ) {a : I} (ha : a ∈ K) :
    emb K v a = v ⟨a, ha⟩ := by
  classical
  unfold emb
  change (Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm v))
    (Subtype.val (⟨a, ha⟩ : ↥K)) = v ⟨a, ha⟩
  rw [Finsupp.mapDomain_apply Subtype.val_injective]
  rfl

private lemma emb_apply_notMem {I : Type*} (K : Finset I) (v : ↥K → ℝ) {a : I} (ha : a ∉ K) :
    emb K v a = 0 := by
  classical
  unfold emb
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨b, rfl⟩
  exact ha b.2

private lemma emb_single {I : Type*} [DecidableEq I] (K : Finset I) (s : ↥K) :
    emb K (Pi.single s (1 : ℝ)) = simpleRoot s.1 := by
  classical
  ext a
  unfold simpleRoot
  by_cases ha : a ∈ K
  · rw [emb_apply_mem K _ ha, Pi.single_apply, Finsupp.single_apply]
    by_cases h : (⟨a, ha⟩ : ↥K) = s
    · have h1 : s.1 = a := by simpa using (congrArg Subtype.val h).symm
      rw [if_pos h, if_pos h1]
    · have h1 : s.1 ≠ a := fun h' => h (Subtype.ext h'.symm)
      rw [if_neg h, if_neg h1]
  · rw [emb_apply_notMem K _ ha, Finsupp.single_apply]
    have h1 : s.1 ≠ a := fun h' => ha (h' ▸ s.2)
    rw [if_neg h1]

private lemma emb_sum {I : Type*} (K : Finset I) (v : ↥K → ℝ) (f : I → ℝ → ℝ)
    (hf : ∀ i, f i 0 = 0) :
    (emb K v).sum f = ∑ s : ↥K, f s.1 (v s) := by
  have hsub : (emb K v).support ⊆ K := by
    intro a ha
    by_contra haK
    exact Finsupp.mem_support_iff.mp ha (emb_apply_notMem K v haK)
  rw [Finsupp.sum_of_support_subset (emb K v) hsub f (fun i _ => hf i)]
  rw [← Finset.sum_coe_sort K (fun a => f a (emb K v a))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [emb_apply_mem K v s.2]

private lemma emb_sRefl {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (s : ↥K) (v : ↥K → ℝ) :
    emb K (sRefl (restrictMatrix M K) s v) = reflect M (emb K v) s.1 := by
  classical
  have hcoeff : ((emb K v).sum fun j z => z * cartan M j s.1) =
      2 * bilin (restrictMatrix M K) s v := by
    rw [emb_sum K v (fun j z => z * cartan M j s.1) (fun j => zero_mul _)]
    unfold bilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cartan_eq_two_mul_cEntry, ← cEntry_restrictMatrix M K j s, cEntry_symm]
    ring
  ext a
  unfold reflect simpleRoot
  rw [hcoeff]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases ha : a ∈ K
  · rw [emb_apply_mem K _ ha, emb_apply_mem K _ ha, sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : (⟨a, ha⟩ : ↥K) = s
    · have h1 : s.1 = a := by simpa using (congrArg Subtype.val h).symm
      rw [if_pos h, if_pos h1]
    · have h1 : s.1 ≠ a := fun h' => h (Subtype.ext h'.symm)
      rw [if_neg h, if_neg h1]
  · rw [emb_apply_notMem K _ ha, emb_apply_notMem K _ ha]
    have h1 : s.1 ≠ a := fun h' => ha (h' ▸ s.2)
    rw [if_neg h1]; ring

private lemma foldl_reflect_emb {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (L : List ↥K) (v : ↥K → ℝ) :
    (L.map Subtype.val).foldl (reflect M) (emb K v) =
      emb K (titsRep (restrictMatrix M K).toCoxeterSystem
        ((restrictMatrix M K).toCoxeterSystem.wordProd L.reverse) v) := by
  let cs := (restrictMatrix M K).toCoxeterSystem
  induction L generalizing v with
  | nil =>
    simp
  | cons s L ih =>
    simp only [List.map_cons, List.foldl_cons, List.reverse_cons]
    rw [← emb_sRefl M K s v, ih (sRefl (restrictMatrix M K) s v)]
    congr 1
    change titsRep cs (cs.wordProd L.reverse) (sRefl (restrictMatrix M K) s v) =
      titsRep cs (cs.wordProd (L.reverse ++ [s])) v
    rw [wordProd_append, wordProd_singleton, map_mul, Module.End.mul_apply, titsRep_simple]

private lemma lift_list_mem {I : Type*} (K : Finset I) (w : List I) (hw : ∀ j ∈ w, j ∈ K) :
    ∃ L : List ↥K, L.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨L, hL⟩ := ih fun j hj => hw j (List.mem_cons_of_mem a hj)
    exact ⟨⟨a, hw a (List.mem_cons_self ..)⟩ :: L, by simp [hL]⟩

end FiniteCarrier

theorem word_sign {I : Type} (M : CoxeterMatrix I) (w : List I) (j : I) :
    (∀ i, 0 ≤ (w.foldl (reflect M) (simpleRoot j)) i) ∨
    (∀ i, 0 ≤ (-(w.foldl (reflect M) (simpleRoot j))) i) := by
  classical
  let K := insert j w.toFinset
  let b : ↥K := ⟨j,by simp [K]⟩
  let cs := (restrictMatrix M K).toCoxeterSystem
  obtain ⟨L,hL⟩ := lift_list_mem K w (by intro i h; simp [K,h])
  let q := titsRep cs (cs.wordProd L.reverse) (Pi.single b (1:ℝ))
  have e : emb K q = w.foldl (reflect M) (simpleRoot j) := by
    calc
      _ = (L.map Subtype.val).foldl (reflect M) (emb K (Pi.single b (1:ℝ))) :=
        (foldl_reflect_emb M K L _).symm
      _ = _ := by rw [hL,emb_single]
  rw [← e]
  rcases titsRep_root_pos_or_neg cs (cs.wordProd L.reverse) b with n|n
  · left
    intro i
    by_cases h : i ∈ K
    · rw [emb_apply_mem _ _ h]
      exact n.1 _
    rw [emb_apply_notMem _ _ h]
  right
  intro i
  rw [Finsupp.neg_apply]
  by_cases h : i ∈ K
  · rw [emb_apply_mem _ _ h]
    exact n.1 ⟨i,h⟩
  rw [emb_apply_notMem _ _ h,neg_zero]

end Carrier228
end

/-! ### Root reflections and height -/

noncomputable section
namespace Ind226

open Ind222.RankTwo RootWall222
open scoped Classical

variable {I : Type} {M : CoxeterMatrix I}

lemma cartan_symm (M : CoxeterMatrix I) (i j : I) :
    cartan M i j = cartan M j i := by
  unfold cartan
  rw [M.symmetric i j]

def cartanForm (M : CoxeterMatrix I) (u v : RootSpace I) : ℝ :=
  u.sum fun i a => v.sum fun j b => a * b * cartan M i j

lemma cartanForm_symm (M : CoxeterMatrix I) (u v : RootSpace I) :
    cartanForm M u v = cartanForm M v u := by
  unfold cartanForm
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun j _ => Finsupp.sum_congr fun i _ => ?_
  rw [cartan_symm]
  ring

lemma cartanForm_zero_left (M : CoxeterMatrix I) (v : RootSpace I) :
    cartanForm M 0 v = 0 := by
  simp [cartanForm]

lemma cartanForm_zero_right (M : CoxeterMatrix I) (u : RootSpace I) :
    cartanForm M u 0 = 0 := by
  rw [cartanForm_symm, cartanForm_zero_left]

lemma cartanForm_add_left (M : CoxeterMatrix I) (u₁ u₂ v : RootSpace I) :
    cartanForm M (u₁ + u₂) v = cartanForm M u₁ v + cartanForm M u₂ v := by
  unfold cartanForm
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun i a₁ a₂ => ?_)
  simp only [Finsupp.sum, add_mul, Finset.sum_add_distrib]

lemma cartanForm_add_right (M : CoxeterMatrix I) (u v₁ v₂ : RootSpace I) :
    cartanForm M u (v₁ + v₂) = cartanForm M u v₁ + cartanForm M u v₂ := by
  rw [cartanForm_symm, cartanForm_add_left, cartanForm_symm M v₁ u, cartanForm_symm M v₂ u]

lemma cartanForm_smul_left (M : CoxeterMatrix I) (c : ℝ) (u v : RootSpace I) :
    cartanForm M (c • u) v = c * cartanForm M u v := by
  unfold cartanForm
  rw [Finsupp.sum_smul_index (fun _ => by simp)]
  simp only [Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma cartanForm_smul_right (M : CoxeterMatrix I) (c : ℝ) (u v : RootSpace I) :
    cartanForm M u (c • v) = c * cartanForm M u v := by
  rw [cartanForm_symm, cartanForm_smul_left, cartanForm_symm]

lemma cartanForm_neg_left (M : CoxeterMatrix I) (u v : RootSpace I) :
    cartanForm M (-u) v = -cartanForm M u v := by
  have h : -u = (-1 : ℝ) • u := by simp
  rw [h, cartanForm_smul_left]
  ring

lemma cartanForm_neg_right (M : CoxeterMatrix I) (u v : RootSpace I) :
    cartanForm M u (-v) = -cartanForm M u v := by
  rw [cartanForm_symm, cartanForm_neg_left, cartanForm_symm]

lemma cartanForm_sub_left (M : CoxeterMatrix I) (u₁ u₂ v : RootSpace I) :
    cartanForm M (u₁ - u₂) v = cartanForm M u₁ v - cartanForm M u₂ v := by
  rw [sub_eq_add_neg, cartanForm_add_left, cartanForm_neg_left, sub_eq_add_neg]

lemma cartanForm_sub_right (M : CoxeterMatrix I) (u v₁ v₂ : RootSpace I) :
    cartanForm M u (v₁ - v₂) = cartanForm M u v₁ - cartanForm M u v₂ := by
  rw [sub_eq_add_neg, cartanForm_add_right, cartanForm_neg_right, sub_eq_add_neg]

lemma cartanForm_simpleRoot_left (M : CoxeterMatrix I) (i : I) (v : RootSpace I) :
    cartanForm M (simpleRoot i) v = v.sum fun j z => z * cartan M j i := by
  unfold cartanForm
  rw [simpleRoot_eq_single, Finsupp.sum_single_index (by simp)]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [cartan_symm]
  ring

lemma cartanForm_simpleRoot_self (M : CoxeterMatrix I) (i : I) :
    cartanForm M (simpleRoot i) (simpleRoot i) = 2 := by
  rw [cartanForm_simpleRoot_left, simpleRoot_eq_single, Finsupp.sum_single_index (by simp),
    one_mul, cartan_diag]

lemma reflect_eq_sub_cartanForm (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    reflect M v i = v - cartanForm M (simpleRoot i) v • simpleRoot i := by
  rw [reflect, cartanForm_simpleRoot_left]

theorem cartanForm_reflect (M : CoxeterMatrix I) (i : I) (u v : RootSpace I) :
    cartanForm M (reflect M u i) (reflect M v i) = cartanForm M u v := by
  rw [reflect_eq_sub_cartanForm, reflect_eq_sub_cartanForm,
    cartanForm_sub_left, cartanForm_sub_right, cartanForm_sub_right,
    cartanForm_smul_left, cartanForm_smul_right, cartanForm_smul_right, cartanForm_smul_left,
    cartanForm_simpleRoot_self, cartanForm_symm M u (simpleRoot i)]
  ring

theorem cartanForm_foldl_reflect (M : CoxeterMatrix I) (w : List I) (u v : RootSpace I) :
    cartanForm M (w.foldl (reflect M) u) (w.foldl (reflect M) v) = cartanForm M u v := by
  induction w generalizing u v with
  | nil => rfl
  | cons i w ih =>
      simp only [List.foldl_cons]
      rw [ih, cartanForm_reflect]

theorem cartanForm_self_of_mem_positiveRoots {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    cartanForm M v v = 2 := by
  obtain ⟨i, w, rfl⟩ := hv.2
  rw [cartanForm_foldl_reflect, cartanForm_simpleRoot_self]

lemma reflect_add (M : CoxeterMatrix I) (i : I) (u v : RootSpace I) :
    reflect M (u + v) i = reflect M u i + reflect M v i := by
  have h := reflect_pair M i u v 1 1
  simpa using h

lemma reflect_smul (M : CoxeterMatrix I) (i : I) (c : ℝ) (u : RootSpace I) :
    reflect M (c • u) i = c • reflect M u i := by
  have h := reflect_pair M i u 0 c 0
  simpa [reflect_zero] using h

lemma reflect_neg (M : CoxeterMatrix I) (i : I) (u : RootSpace I) :
    reflect M (-u) i = -reflect M u i := by
  have h : -u = (-1 : ℝ) • u := by simp
  rw [h, reflect_smul]
  simp

lemma reflect_sub (M : CoxeterMatrix I) (i : I) (u v : RootSpace I) :
    reflect M (u - v) i = reflect M u i - reflect M v i := by
  rw [sub_eq_add_neg, reflect_add, reflect_neg, sub_eq_add_neg]

lemma foldl_reflect_add (M : CoxeterMatrix I) (w : List I) (u v : RootSpace I) :
    w.foldl (reflect M) (u + v) = w.foldl (reflect M) u + w.foldl (reflect M) v := by
  induction w generalizing u v with
  | nil => rfl
  | cons i w ih => simp only [List.foldl_cons, reflect_add, ih]

lemma foldl_reflect_smul (M : CoxeterMatrix I) (w : List I) (c : ℝ) (u : RootSpace I) :
    w.foldl (reflect M) (c • u) = c • w.foldl (reflect M) u := by
  induction w generalizing u with
  | nil => rfl
  | cons i w ih => simp only [List.foldl_cons, reflect_smul, ih]

lemma foldl_reflect_sub (M : CoxeterMatrix I) (w : List I) (u v : RootSpace I) :
    w.foldl (reflect M) (u - v) = w.foldl (reflect M) u - w.foldl (reflect M) v := by
  induction w generalizing u v with
  | nil => rfl
  | cons i w ih => simp only [List.foldl_cons, reflect_sub, ih]

lemma foldl_reflect_reverse (M : CoxeterMatrix I) (w : List I) (v : RootSpace I) :
    w.foldl (reflect M) (w.reverse.foldl (reflect M) v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [reflect_involutive, ih]

def rootReflect (M : CoxeterMatrix I) (α v : RootSpace I) : RootSpace I :=
  v - cartanForm M α v • α

lemma rootReflect_simpleRoot (M : CoxeterMatrix I) (i : I) (v : RootSpace I) :
    rootReflect M (simpleRoot i) v = reflect M v i := by
  rw [rootReflect, reflect_eq_sub_cartanForm]

lemma rootReflect_add (M : CoxeterMatrix I) (α u v : RootSpace I) :
    rootReflect M α (u + v) = rootReflect M α u + rootReflect M α v := by
  unfold rootReflect
  rw [cartanForm_add_right, add_smul]
  module

lemma rootReflect_smul (M : CoxeterMatrix I) (α : RootSpace I) (c : ℝ) (v : RootSpace I) :
    rootReflect M α (c • v) = c • rootReflect M α v := by
  unfold rootReflect
  rw [cartanForm_smul_right, smul_sub, smul_smul]

lemma rootReflect_neg (M : CoxeterMatrix I) (α v : RootSpace I) :
    rootReflect M α (-v) = -rootReflect M α v := by
  unfold rootReflect
  rw [cartanForm_neg_right]
  module

lemma rootReflect_sub (M : CoxeterMatrix I) (α u v : RootSpace I) :
    rootReflect M α (u - v) = rootReflect M α u - rootReflect M α v := by
  rw [sub_eq_add_neg, rootReflect_add, rootReflect_neg, sub_eq_add_neg]

lemma rootReflect_self {α : RootSpace I} (hα : α ∈ positiveRoots M) :
    rootReflect M α α = -α := by
  unfold rootReflect
  rw [cartanForm_self_of_mem_positiveRoots hα]
  module

lemma rootReflect_involutive {α : RootSpace I} (hα : α ∈ positiveRoots M) (v : RootSpace I) :
    rootReflect M α (rootReflect M α v) = v := by
  unfold rootReflect
  rw [cartanForm_sub_right, cartanForm_smul_right, cartanForm_self_of_mem_positiveRoots hα]
  module

theorem cartanForm_rootReflect {α : RootSpace I} (hα : α ∈ positiveRoots M) (u v : RootSpace I) :
    cartanForm M (rootReflect M α u) (rootReflect M α v) = cartanForm M u v := by
  unfold rootReflect
  rw [cartanForm_sub_left, cartanForm_sub_right, cartanForm_sub_right,
    cartanForm_smul_left, cartanForm_smul_right, cartanForm_smul_right, cartanForm_smul_left,
    cartanForm_self_of_mem_positiveRoots hα, cartanForm_symm M u α]
  ring

lemma rootReflect_eq_conj {α : RootSpace I} {i : I} {w : List I}
    (hα : w.foldl (reflect M) (simpleRoot i) = α) (v : RootSpace I) :
    rootReflect M α v = (w.reverse ++ [i] ++ w).foldl (reflect M) v := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [reflect_eq_sub_cartanForm, foldl_reflect_sub, foldl_reflect_smul, foldl_reflect_reverse]
  have hcf : cartanForm M (simpleRoot i) (w.reverse.foldl (reflect M) v) = cartanForm M α v := by
    rw [← cartanForm_foldl_reflect M w (simpleRoot i) (w.reverse.foldl (reflect M) v),
      foldl_reflect_reverse, hα]
  rw [hcf, hα]
  rfl

lemma foldl_reflect_mem_roots (M : CoxeterMatrix I) (w : List I) (j : I) :
    w.foldl (reflect M) (simpleRoot j) ∈ positiveRoots M ∨
      -(w.foldl (reflect M) (simpleRoot j)) ∈ positiveRoots M := by
  rcases Carrier228.word_sign M w j with p|p
  · exact .inl ⟨p,j,w,rfl⟩
  right
  refine ⟨p,j,j :: w,?_⟩
  rw [List.foldl_cons,flip_simple,← neg_one_smul ℝ,foldl_reflect_smul,neg_one_smul]

theorem rootReflect_mem_roots {α v : RootSpace I}
    (hα : α ∈ positiveRoots M) (hv : v ∈ positiveRoots M) :
    rootReflect M α v ∈ positiveRoots M ∨ -(rootReflect M α v) ∈ positiveRoots M := by
  obtain ⟨i₁, w₁, hw₁⟩ := hα.2
  obtain ⟨i₂, w₂, hw₂⟩ := hv.2
  rw [rootReflect_eq_conj hw₁, ← hw₂, ← List.foldl_append]
  exact foldl_reflect_mem_roots M (w₂ ++ (w₁.reverse ++ [i₁] ++ w₁)) i₂

lemma not_neg_mem_positiveRoots {u : RootSpace I} (hu : u ∈ positiveRoots M) :
    -u ∉ positiveRoots M := by
  intro hneg
  apply ne_zero_of_mem_positiveRoots hu
  ext i
  have h1 : 0 ≤ u i := hu.1 i
  have h2 : 0 ≤ (-u) i := hneg.1 i
  rw [Finsupp.neg_apply] at h2
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  linarith

lemma positiveRoots_smul_eq {u v : RootSpace I}
    (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M)
    {c : ℝ} (hc : 0 < c) (h : c • u = v) : c = 1 ∧ u = v := by
  have hnorm : cartanForm M (c • u) (c • u) = cartanForm M v v := by rw [h]
  rw [cartanForm_smul_left, cartanForm_smul_right,
    cartanForm_self_of_mem_positiveRoots hu, cartanForm_self_of_mem_positiveRoots hv] at hnorm
  have hc1 : c = 1 := by nlinarith
  refine ⟨hc1, ?_⟩
  rw [hc1, one_smul] at h
  exact h

def rootHeight (v : RootSpace I) : ℝ :=
  v.sum fun _ x => x

lemma rootHeight_add (u v : RootSpace I) :
    rootHeight (u + v) = rootHeight u + rootHeight v := by
  unfold rootHeight
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma rootHeight_smul (c : ℝ) (v : RootSpace I) :
    rootHeight (c • v) = c * rootHeight v := by
  unfold rootHeight
  rw [Finsupp.sum_smul_index (fun _ => rfl)]
  simp only [Finsupp.sum, Finset.mul_sum]

lemma rootHeight_sub (u v : RootSpace I) :
    rootHeight (u - v) = rootHeight u - rootHeight v := by
  have h : u - v = u + (-1 : ℝ) • v := by module
  rw [h, rootHeight_add, rootHeight_smul]
  ring

lemma rootHeight_pos_of_mem_positiveRoots {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    0 < rootHeight v := by
  have hne := ne_zero_of_mem_positiveRoots hv
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hall
    exact hne (Finsupp.ext hall)
  have hipos : 0 < v i := lt_of_le_of_ne (hv.1 i) (Ne.symm hi)
  have himem : i ∈ v.support := Finsupp.mem_support_iff.mpr hi
  unfold rootHeight
  simp only [Finsupp.sum]
  exact Finset.sum_pos' (fun j _ => hv.1 j) ⟨i, himem, hipos⟩
lemma mem_positiveRoots_of_eq_pos_add {w u₁ u₂ : RootSpace I} {c₁ c₂ : ℝ}
    (hroot : w ∈ positiveRoots M ∨ -w ∈ positiveRoots M)
    (hu₁ : u₁ ∈ positiveRoots M) (hu₂ : u₂ ∈ positiveRoots M)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (heq : w = c₁ • u₁ + c₂ • u₂) :
    w ∈ positiveRoots M := by
  rcases hroot with hpos | hneg
  · exact hpos
  · exfalso
    apply ne_zero_of_mem_positiveRoots hneg
    ext i
    have h1 : 0 ≤ w i := by
      rw [heq, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg hc₁ (hu₁.1 i)) (mul_nonneg hc₂ (hu₂.1 i))
    have h2 : 0 ≤ (-w) i := hneg.1 i
    rw [Finsupp.neg_apply] at h2
    simp only [Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply]
    linarith
end Ind226

end

/-! ### Integral pairings -/

noncomputable section
namespace Ind226

open Ind222.RankTwo RootWall222
open scoped Classical

variable {I : Type} {M : CoxeterMatrix I}

def IsSimplyLaced (M : CoxeterMatrix I) : Prop :=
  ∀ i j : I, M i j = 1 ∨ M i j = 2 ∨ M i j = 3

def IsPosDef (M : CoxeterMatrix I) : Prop :=
  ∀ v : RootSpace I, v ≠ 0 → 0 < cartanForm M v v

private lemma finset_sum_int {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, ∃ z : ℤ, f a = (z : ℝ)) :
    ∃ z : ℤ, ∑ a ∈ s, f a = (z : ℝ) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨z₁, hz₁⟩ := hf a (Finset.mem_insert_self a s)
      obtain ⟨z₂, hz₂⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      refine ⟨z₁ + z₂, ?_⟩
      rw [Finset.sum_insert ha, hz₁, hz₂, Int.cast_add]

lemma cartan_int_of_simplyLaced (hSL : IsSimplyLaced M) (i j : I) :
    ∃ z : ℤ, cartan M i j = (z : ℝ) := by
  rcases hSL i j with h1 | h2 | h3
  · refine ⟨2, ?_⟩
    unfold cartan
    rw [if_neg (by omega), h1]
    simp [Real.cos_pi]
  · refine ⟨0, ?_⟩
    rw [cartan_eq_zero_of_eq_two M h2]
    simp
  · refine ⟨-1, ?_⟩
    unfold cartan
    rw [if_neg (by omega), h3]
    norm_num [Real.cos_pi_div_three]

lemma reflect_int_coords (hSL : IsSimplyLaced M) (i : I) {v : RootSpace I}
    (hv : ∀ k, ∃ z : ℤ, v k = (z : ℝ)) :
    ∀ k, ∃ z : ℤ, (reflect M v i) k = (z : ℝ) := by
  have hs : ∃ zs : ℤ, (v.sum fun j x => x * cartan M j i) = (zs : ℝ) := by
    unfold Finsupp.sum
    refine finset_sum_int v.support (fun j => v j * cartan M j i) fun j _ => ?_
    obtain ⟨z₁, hz₁⟩ := hv j
    obtain ⟨z₂, hz₂⟩ := cartan_int_of_simplyLaced hSL j i
    exact ⟨z₁ * z₂, by rw [hz₁, hz₂, Int.cast_mul]⟩
  obtain ⟨zs, hzs⟩ := hs
  intro k
  obtain ⟨zk, hzk⟩ := hv k
  unfold reflect
  rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hzs, hzk, simpleRoot_eq_single,
    Finsupp.single_apply]
  split_ifs
  · exact ⟨zk - zs, by push_cast; ring⟩
  · exact ⟨zk, by simp⟩

lemma positiveRoots_int_coords (hSL : IsSimplyLaced M) {v : RootSpace I}
    (hv : v ∈ positiveRoots M) : ∀ k, ∃ z : ℤ, v k = (z : ℝ) := by
  obtain ⟨i, w, rfl⟩ := hv.2
  have hbase : ∀ k, ∃ z : ℤ, (simpleRoot i) k = (z : ℝ) := by
    intro k
    rw [simpleRoot_eq_single, Finsupp.single_apply]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hfold : ∀ (w : List I) (u : RootSpace I),
      (∀ k, ∃ z : ℤ, u k = (z : ℝ)) →
      ∀ k, ∃ z : ℤ, (w.foldl (reflect M) u) k = (z : ℝ) := by
    intro w
    induction w with
    | nil => intro u hu; exact hu
    | cons j w ih =>
        intro u hu
        simp only [List.foldl_cons]
        exact ih _ (reflect_int_coords hSL j hu)
  exact hfold w (simpleRoot i) hbase

theorem cartanForm_int_of_simplyLaced (hSL : IsSimplyLaced M) {u v : RootSpace I}
    (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M) :
    ∃ z : ℤ, cartanForm M u v = (z : ℝ) := by
  have hui := positiveRoots_int_coords hSL hu
  have hvi := positiveRoots_int_coords hSL hv
  unfold cartanForm Finsupp.sum
  refine finset_sum_int u.support _ fun i _ => ?_
  refine finset_sum_int v.support _ fun j _ => ?_
  obtain ⟨z₁, hz₁⟩ := hui i
  obtain ⟨z₂, hz₂⟩ := hvi j
  obtain ⟨z₃, hz₃⟩ := cartan_int_of_simplyLaced hSL i j
  dsimp only
  exact ⟨z₁ * z₂ * z₃, by rw [hz₁, hz₂, hz₃]; push_cast; ring⟩

end Ind226

end

/-! ### Classification of positive combinations -/

noncomputable section
open Ind222.RankTwo
open Ind226

namespace Ind227

variable {I : Type} {M : CoxeterMatrix I}

def IsPosSemidef (M : CoxeterMatrix I) : Prop :=
  ∀ v : RootSpace I, 0 ≤ cartanForm M v v

def radical (M : CoxeterMatrix I) : Set (RootSpace I) :=
  {v : RootSpace I | cartanForm M v v = 0}

lemma isPosSemidef_of_isPosDef (hPD : IsPosDef M) : IsPosSemidef M := by
  intro v
  by_cases hv : v = 0
  · subst hv
    simp [cartanForm_zero_left]
  · exact (hPD v hv).le

theorem mem_radical_iff_orth (hPSD : IsPosSemidef M) (v : RootSpace I) :
    v ∈ radical M ↔ ∀ w : RootSpace I, cartanForm M v w = 0 := by
  constructor
  · intro hv w
    have hv0 : cartanForm M v v = 0 := hv
    have hq : 0 ≤ cartanForm M w w := hPSD w
    by_contra hc
    set c : ℝ := cartanForm M v w
    set q : ℝ := cartanForm M w w
    have hq1 : 0 < q + 1 := by linarith
    set t : ℝ := -c / (q + 1)
    have hnonneg : 0 ≤ cartanForm M (v + t • w) (v + t • w) := hPSD (v + t • w)
    have hexp : cartanForm M (v + t • w) (v + t • w) =
        2 * t * c + t ^ 2 * q := by
      rw [cartanForm_add_left, cartanForm_add_right, cartanForm_add_right,
        cartanForm_smul_left, cartanForm_smul_right, cartanForm_smul_left,
        cartanForm_smul_right, cartanForm_symm M w v, hv0]
      ring
    rw [hexp] at hnonneg
    have hmul : 0 ≤ (q + 1) ^ 2 * (2 * t * c + t ^ 2 * q) :=
      mul_nonneg (sq_nonneg _) hnonneg
    have hsimp : (q + 1) ^ 2 * (2 * t * c + t ^ 2 * q) = -(c ^ 2 * (q + 2)) := by
      have hne : q + 1 ≠ 0 := hq1.ne'
      simp only [t]
      field_simp [hne]
      ring
    rw [hsimp] at hmul
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    nlinarith
  · intro h
    exact h v

lemma radical_zero : (0 : RootSpace I) ∈ radical M := by
  simp [radical, cartanForm_zero_left]

lemma radical_add (hPSD : IsPosSemidef M) {u v : RootSpace I}
    (hu : u ∈ radical M) (hv : v ∈ radical M) : u + v ∈ radical M := by
  rw [mem_radical_iff_orth hPSD] at hu hv ⊢
  intro w
  rw [cartanForm_add_left, hu w, hv w, add_zero]

lemma radical_neg (hPSD : IsPosSemidef M) {u : RootSpace I}
    (hu : u ∈ radical M) : -u ∈ radical M := by
  rw [mem_radical_iff_orth hPSD] at hu ⊢
  intro w
  rw [cartanForm_neg_left, hu w, neg_zero]

lemma radical_sub (hPSD : IsPosSemidef M) {u v : RootSpace I}
    (hu : u ∈ radical M) (hv : v ∈ radical M) : u - v ∈ radical M := by
  rw [sub_eq_add_neg]
  exact radical_add hPSD hu (radical_neg hPSD hv)

lemma radical_smul (hPSD : IsPosSemidef M) (c : ℝ) {u : RootSpace I}
    (hu : u ∈ radical M) : c • u ∈ radical M := by
  rw [mem_radical_iff_orth hPSD] at hu ⊢
  intro w
  rw [cartanForm_smul_left, hu w, mul_zero]

lemma reflect_eq_self_of_mem_radical (hPSD : IsPosSemidef M) {v : RootSpace I}
    (hv : v ∈ radical M) (i : I) : reflect M v i = v := by
  rw [reflect_eq_sub_cartanForm, cartanForm_symm, (mem_radical_iff_orth hPSD v).mp hv (simpleRoot i),
    zero_smul, sub_zero]

theorem cauchy_schwarz_of_posSemidef (hPSD : IsPosSemidef M) (u v : RootSpace I) :
    (cartanForm M u v) ^ 2 ≤ cartanForm M u u * cartanForm M v v := by
  set p : ℝ := cartanForm M u u
  set q : ℝ := cartanForm M v v
  set c : ℝ := cartanForm M u v
  have hq : 0 ≤ q := hPSD v
  by_cases hq0 : q = 0
  · have hvrad : v ∈ radical M := hq0
    have hc0 : c = 0 := by
      change cartanForm M u v = 0
      rw [cartanForm_symm]
      exact (mem_radical_iff_orth hPSD v).mp hvrad u
    rw [hc0, hq0]
    norm_num
  · have hqpos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hnonneg : 0 ≤ cartanForm M (q • u - c • v) (q • u - c • v) := hPSD (q • u - c • v)
    have hexp : cartanForm M (q • u - c • v) (q • u - c • v) = q * (p * q - c ^ 2) := by
      rw [cartanForm_sub_left, cartanForm_sub_right, cartanForm_sub_right,
        cartanForm_smul_left, cartanForm_smul_right,
        cartanForm_smul_left, cartanForm_smul_right,
        cartanForm_smul_left, cartanForm_smul_right,
        cartanForm_smul_left, cartanForm_smul_right,
        cartanForm_symm M v u]
      change q * (q * p) - q * (c * c) - (c * (q * c) - c * (c * q)) = q * (p * q - c ^ 2)
      ring
    rw [hexp] at hnonneg
    nlinarith

theorem cartanForm_mem_int_Icc2_of_posSemidef_simplyLaced
    (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    {u v : RootSpace I} (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M) :
    ∃ k : ℤ, -2 ≤ k ∧ k ≤ 2 ∧ cartanForm M u v = (k : ℝ) := by
  obtain ⟨k, hk⟩ := cartanForm_int_of_simplyLaced hSL hu hv
  have hcs := cauchy_schwarz_of_posSemidef hPSD u v
  rw [cartanForm_self_of_mem_positiveRoots hu, cartanForm_self_of_mem_positiveRoots hv, hk] at hcs
  have hk2 : (k : ℝ) ^ 2 ≤ 4 := by linarith
  have hk_low_r : (-2 : ℝ) ≤ (k : ℝ) := by nlinarith
  have hk_hi_r : (k : ℝ) ≤ (2 : ℝ) := by nlinarith
  have hk_low : (-2 : ℤ) ≤ k := by exact_mod_cast hk_low_r
  have hk_hi : k ≤ (2 : ℤ) := by exact_mod_cast hk_hi_r
  exact ⟨k, hk_low, hk_hi, hk⟩

theorem cartanForm_eq_two_iff_sub_mem_radical
    {u v : RootSpace I} (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M) :
    cartanForm M u v = 2 ↔ u - v ∈ radical M := by
  have hexp : cartanForm M (u - v) (u - v) = 4 - 2 * cartanForm M u v := by
    rw [cartanForm_sub_left, cartanForm_sub_right, cartanForm_sub_right,
      cartanForm_self_of_mem_positiveRoots hu, cartanForm_self_of_mem_positiveRoots hv,
      cartanForm_symm M v u]
    ring
  change cartanForm M u v = 2 ↔ cartanForm M (u - v) (u - v) = 0
  rw [hexp]
  constructor <;> intro h <;> linarith

theorem cartanForm_eq_neg_two_iff_add_mem_radical
    {u v : RootSpace I} (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M) :
    cartanForm M u v = -2 ↔ u + v ∈ radical M := by
  have hexp : cartanForm M (u + v) (u + v) = 4 + 2 * cartanForm M u v := by
    rw [cartanForm_add_left, cartanForm_add_right, cartanForm_add_right,
      cartanForm_self_of_mem_positiveRoots hu, cartanForm_self_of_mem_positiveRoots hv,
      cartanForm_symm M v u]
    ring
  change cartanForm M u v = -2 ↔ cartanForm M (u + v) (u + v) = 0
  rw [hexp]
  constructor <;> intro h <;> linarith

theorem triple_classify_of_posSemidef_simplyLaced
    (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    {u v z : RootSpace I} (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M)
    (hz : z ∈ positiveRoots M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hcomb : a • u + b • v = z) :
    (cartanForm M u v = -1 ∧ a = 1 ∧ b = 1) ∨
    (cartanForm M u v = 2 ∧ u - v ∈ radical M ∧ a + b = 1) ∨
    (cartanForm M u v = -2 ∧ u + v ∈ radical M ∧ (a - b = 1 ∨ b - a = 1)) := by
  obtain ⟨k, hk_lo, hk_hi, hk⟩ :=
    cartanForm_mem_int_Icc2_of_posSemidef_simplyLaced hSL hPSD hu hv
  obtain ⟨r, hr_lo, hr_hi, hr⟩ :=
    cartanForm_mem_int_Icc2_of_posSemidef_simplyLaced hSL hPSD hu hz
  obtain ⟨s, hs_lo, hs_hi, hs⟩ :=
    cartanForm_mem_int_Icc2_of_posSemidef_simplyLaced hSL hPSD hv hz
  have huu := cartanForm_self_of_mem_positiveRoots hu
  have hvv := cartanForm_self_of_mem_positiveRoots hv
  have hzz := cartanForm_self_of_mem_positiveRoots hz
  have hr_eq : 2 * a + (k : ℝ) * b = (r : ℝ) := by
    have h1 : cartanForm M u z = cartanForm M u (a • u + b • v) := congrArg (cartanForm M u) hcomb.symm
    rw [cartanForm_add_right, cartanForm_smul_right, cartanForm_smul_right, huu, hk, hr] at h1
    linarith
  have hs_eq : (k : ℝ) * a + 2 * b = (s : ℝ) := by
    have h1 : cartanForm M v z = cartanForm M v (a • u + b • v) := congrArg (cartanForm M v) hcomb.symm
    rw [cartanForm_add_right, cartanForm_smul_right, cartanForm_smul_right,
      cartanForm_symm M v u, hvv, hk, hs] at h1
    linarith
  have hnorm : a ^ 2 + (k : ℝ) * a * b + b ^ 2 = 1 := by
    have h1 : cartanForm M z z = cartanForm M (a • u + b • v) (a • u + b • v) := by
      rw [hcomb]
    rw [cartanForm_add_left, cartanForm_add_right, cartanForm_add_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_symm M v u, huu, hvv, hk, hzz] at h1
    linarith
  have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · -- k = -2: opposite radical ray
    right; right
    have hkv : cartanForm M u v = -2 := by simpa using hk
    have hrad : u + v ∈ radical M := (cartanForm_eq_neg_two_iff_add_mem_radical hu hv).mp hkv
    have hsq : (a - b) ^ 2 = 1 := by push_cast at hnorm; linarith
    have hab : a - b = 1 ∨ b - a = 1 := by
      have hfac : (a - b - 1) * (a - b + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    exact ⟨hkv, hrad, hab⟩
  · -- k = -1: finite A_2 triple
    left
    have hkv : cartanForm M u v = -1 := by simpa using hk
    push_cast at hr_eq hs_eq hnorm
    have hlin : (r : ℝ) ^ 2 + (r : ℝ) * (s : ℝ) + (s : ℝ) ^ 2 = 3 := by
      nlinarith
    have hlin_z : r ^ 2 + r * s + s ^ 2 = 3 := by exact_mod_cast hlin
    have h3a : 0 < 2 * (r : ℝ) + (s : ℝ) := by linarith
    have h3b : 0 < (r : ℝ) + 2 * (s : ℝ) := by linarith
    have h3a_z : 0 < 2 * r + s := by exact_mod_cast h3a
    have h3b_z : 0 < r + 2 * s := by exact_mod_cast h3b
    have hrs : r = 1 ∧ s = 1 := by
      have hr_cases : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
      have hs_cases : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;>
        rcases hs_cases with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hrs with ⟨rfl, rfl⟩
    push_cast at hr_eq hs_eq
    exact ⟨hkv, by linarith, by linarith⟩
  · -- k = 0: impossible
    exfalso
    push_cast at hr_eq hs_eq hnorm
    have hsq : (r : ℝ) ^ 2 + (s : ℝ) ^ 2 = 4 := by nlinarith
    have hsq_z : r ^ 2 + s ^ 2 = 4 := by exact_mod_cast hsq
    have hr_pos : 0 < r := by exact_mod_cast (show (0 : ℝ) < (r : ℝ) by linarith)
    have hs_pos : 0 < s := by exact_mod_cast (show (0 : ℝ) < (s : ℝ) by linarith)
    have hr_cases : r = 1 ∨ r = 2 := by omega
    have hs_cases : s = 1 ∨ s = 2 := by omega
    rcases hr_cases with rfl | rfl <;> rcases hs_cases with rfl | rfl <;> omega
  · -- k = 1: impossible
    exfalso
    push_cast at hr_eq hs_eq hnorm
    have hsq : (r : ℝ) ^ 2 - (r : ℝ) * (s : ℝ) + (s : ℝ) ^ 2 = 3 := by nlinarith
    have hsq_z : r ^ 2 - r * s + s ^ 2 = 3 := by exact_mod_cast hsq
    have h3a : 0 < 2 * (r : ℝ) - (s : ℝ) := by linarith
    have h3b : 0 < 2 * (s : ℝ) - (r : ℝ) := by linarith
    have h3a_z : 0 < 2 * r - s := by exact_mod_cast h3a
    have h3b_z : 0 < 2 * s - r := by exact_mod_cast h3b
    have hr_pos : 0 < r := by exact_mod_cast (show (0 : ℝ) < (r : ℝ) by linarith)
    have hs_pos : 0 < s := by exact_mod_cast (show (0 : ℝ) < (s : ℝ) by linarith)
    have hr_cases : r = 1 ∨ r = 2 := by omega
    have hs_cases : s = 1 ∨ s = 2 := by omega
    rcases hr_cases with rfl | rfl <;> rcases hs_cases with rfl | rfl <;> omega
  · -- k = 2: parallel radical-coset convex triple
    right; left
    have hkv : cartanForm M u v = 2 := by simpa using hk
    have hrad : u - v ∈ radical M := (cartanForm_eq_two_iff_sub_mem_radical hu hv).mp hkv
    have hsq : (a + b) ^ 2 = 1 := by push_cast at hnorm; linarith
    have hab : a + b = 1 := by nlinarith
    exact ⟨hkv, hrad, hab⟩

end Ind227

end

/-! ### Connected nullspace -/

noncomputable section
open Ind222.RankTwo
open Ind226
open scoped Classical

namespace Ind227

variable {I : Type} {M : CoxeterMatrix I}

def Connected (M : CoxeterMatrix I) : Prop :=
  ∀ i j : I, Relation.ReflTransGen (fun a b => M a b ≠ 2) i j

lemma cartan_nonpos_of_ne (M : CoxeterMatrix I) {i j : I} (h : i ≠ j) :
    cartan M i j ≤ 0 := by
  unfold cartan
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h1 : M i j ≠ 1 := M.off_diagonal i j h
    have h2 : 2 ≤ M i j := by omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h2)
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (Nat.cast_nonneg (M i j))], hle⟩
    linarith

lemma cartan_neg_of_ne_of_ne_two (M : CoxeterMatrix I) {i j : I} (h : i ≠ j)
    (h2 : M i j ≠ 2) : cartan M i j < 0 := by
  unfold cartan
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h1 : M i j ≠ 1 := M.off_diagonal i j h
    have h3 : 3 ≤ M i j := by omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h3)
    have hcos : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        (div_nonneg Real.pi_pos.le (Nat.cast_nonneg (M i j)))
        (by linarith [Real.pi_pos]) hle
    rw [Real.cos_pi_div_three] at hcos
    linarith

section FiniteRank

variable [Fintype I]

lemma cartanForm_eq_fintype_sum (M : CoxeterMatrix I) (u v : RootSpace I) :
    cartanForm M u v = ∑ i : I, ∑ j : I, u i * v j * cartan M i j := by
  unfold cartanForm
  rw [Finsupp.sum_fintype u _ (fun _ => by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.sum_fintype v _ (fun _ => by simp)]

def absRoot (v : RootSpace I) : RootSpace I :=
  Finsupp.equivFunOnFinite.symm (fun i => |v i|)

@[simp]
lemma absRoot_apply (v : RootSpace I) (i : I) : absRoot v i = |v i| := rfl

omit [Fintype I] in
lemma cartanForm_absRoot_term_le (M : CoxeterMatrix I) (v : RootSpace I) (i j : I) :
    |v i| * |v j| * cartan M i j ≤ v i * v j * cartan M i j := by
  by_cases h : i = j
  · subst h
    rw [abs_mul_abs_self]
  · have hc : cartan M i j ≤ 0 := cartan_nonpos_of_ne M h
    have hab : v i * v j ≤ |v i| * |v j| := by
      rw [← abs_mul]
      exact le_abs_self _
    nlinarith

lemma cartanForm_absRoot_le (M : CoxeterMatrix I) (v : RootSpace I) :
    cartanForm M (absRoot v) (absRoot v) ≤ cartanForm M v v := by
  rw [cartanForm_eq_fintype_sum, cartanForm_eq_fintype_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simpa only [absRoot_apply] using cartanForm_absRoot_term_le M v i j

lemma absRoot_mem_radical (hPSD : IsPosSemidef M) {v : RootSpace I}
    (hv : v ∈ radical M) : absRoot v ∈ radical M := by
  have h0 : 0 ≤ cartanForm M (absRoot v) (absRoot v) := hPSD (absRoot v)
  have h1 : cartanForm M (absRoot v) (absRoot v) ≤ 0 :=
    (cartanForm_absRoot_le M v).trans_eq hv
  exact le_antisymm h1 h0

lemma abs_pos_of_edge_of_mem_radical (hPSD : IsPosSemidef M) {v : RootSpace I}
    (hv : v ∈ radical M) {a b : I} (hab : M a b ≠ 2) (ha : 0 < |v a|) :
    0 < |v b| := by
  by_cases h : a = b
  · exact h ▸ ha
  · have hrad : absRoot v ∈ radical M := absRoot_mem_radical hPSD hv
    have horth : cartanForm M (simpleRoot b) (absRoot v) = 0 := by
      rw [cartanForm_symm]
      exact (mem_radical_iff_orth hPSD (absRoot v)).mp hrad (simpleRoot b)
    rw [cartanForm_simpleRoot_left,
      Finsupp.sum_fintype (absRoot v) _ (fun _ => by simp)] at horth
    have hsplit : (∑ j : I, |v j| * cartan M b j) =
        |v b| * cartan M b b + ∑ j ∈ Finset.univ.erase b, |v j| * cartan M b j := by
      simpa only [absRoot_apply] using
        (Finset.add_sum_erase Finset.univ (fun j => |v j| * cartan M b j) (Finset.mem_univ b)).symm
    have hba : M b a ≠ 2 := by rwa [M.symmetric]
    have hc_neg : cartan M b a < 0 := cartan_neg_of_ne_of_ne_two M (Ne.symm h) hba
    have hterm_neg : |v a| * cartan M b a < 0 := mul_neg_of_pos_of_neg ha hc_neg
    have hsum_le : (∑ j ∈ Finset.univ.erase b, |v j| * cartan M b j) ≤ |v a| * cartan M b a := by
      have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨h, Finset.mem_univ a⟩
      have hsplit2 := (Finset.add_sum_erase (Finset.univ.erase b)
        (fun j => |v j| * cartan M b j) ha_mem).symm
      rw [hsplit2]
      have hrest : ∑ j ∈ (Finset.univ.erase b).erase a, |v j| * cartan M b j ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        have hjb : j ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (cartan_nonpos_of_ne M (Ne.symm hjb))
      linarith
    have hdiag : cartan M b b = 2 := cartan_diag M b
    have horth' : ∑ j : I, |v j| * cartan M b j = 0 := by
      calc ∑ j : I, |v j| * cartan M b j
        _ = ∑ j : I, |v j| * cartan M j b := by
            refine Finset.sum_congr rfl fun j _ => by rw [cartan_symm M b j]
        _ = 0 := by simpa only [absRoot_apply] using horth
    rw [hsplit, hdiag] at horth'
    linarith

lemma abs_pos_all_of_connected_of_mem_radical (hConn : Connected M) (hPSD : IsPosSemidef M)
    {v : RootSpace I} (hv : v ∈ radical M) (hne : v ≠ 0) :
    ∀ i : I, 0 < |v i| := by
  have hex : ∃ i₀ : I, v i₀ ≠ 0 := by
    by_contra! hall
    exact hne (Finsupp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos0 : 0 < |v i₀| := abs_pos.mpr hi₀
  intro i
  induction (hConn i₀ i) with
  | refl => exact hpos0
  | tail _ hstep ih => exact abs_pos_of_edge_of_mem_radical hPSD hv hstep ih

lemma mul_pos_of_edge_of_mem_radical (hConn : Connected M) (hPSD : IsPosSemidef M)
    {v : RootSpace I} (hv : v ∈ radical M) (hne : v ≠ 0) {a b : I} (hab : M a b ≠ 2) :
    0 < v a * v b := by
  by_cases h : a = b
  · subst h
    have ha : 0 < |v a| := abs_pos_all_of_connected_of_mem_radical hConn hPSD hv hne a
    rw [← abs_mul_abs_self]
    exact mul_pos ha ha
  · have hrad : absRoot v ∈ radical M := absRoot_mem_radical hPSD hv
    have heq : cartanForm M (absRoot v) (absRoot v) = cartanForm M v v := by
      rw [show cartanForm M (absRoot v) (absRoot v) = 0 from hrad,
          show cartanForm M v v = 0 from hv]
    rw [cartanForm_eq_fintype_sum, cartanForm_eq_fintype_sum] at heq
    have houter : ∀ i ∈ Finset.univ,
        (∑ j : I, |v i| * |v j| * cartan M i j) = ∑ j : I, v i * v j * cartan M i j := by
      have hiff := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun i => ∑ j : I, |v i| * |v j| * cartan M i j)
        (g := fun i => ∑ j : I, v i * v j * cartan M i j)
        (fun i _ => Finset.sum_le_sum fun j _ => cartanForm_absRoot_term_le M v i j)
      exact hiff.mp (by simpa only [absRoot_apply] using heq)
    have hrow := houter a (Finset.mem_univ a)
    have hinner := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun j => |v a| * |v j| * cartan M a j)
      (g := fun j => v a * v j * cartan M a j)
      (fun j _ => cartanForm_absRoot_term_le M v a j)).mp hrow b (Finset.mem_univ b)
    have hc : cartan M a b < 0 := cartan_neg_of_ne_of_ne_two M h hab
    have hprod : v a * v b = |v a| * |v b| := by
      have hsub : (v a * v b - |v a| * |v b|) * cartan M a b = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h0 | hc0
      · linarith
      · linarith
    rw [hprod]
    exact mul_pos (abs_pos_all_of_connected_of_mem_radical hConn hPSD hv hne a)
      (abs_pos_all_of_connected_of_mem_radical hConn hPSD hv hne b)

theorem rad_strict_sign_of_connected_posSemidef (hConn : Connected M) (hPSD : IsPosSemidef M)
    {v : RootSpace I} (hv : v ∈ radical M) (hne : v ≠ 0) :
    (∀ i : I, 0 < v i) ∨ (∀ i : I, v i < 0) := by
  have hex : ∃ i₀ : I, v i₀ ≠ 0 := by
    by_contra! hall
    exact hne (Finsupp.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  rcases lt_or_gt_of_ne hi₀ with hneg | hpos
  · right
    intro i
    induction (hConn i₀ i) with
    | refl => exact hneg
    | tail _ hstep ih =>
      have hm := mul_pos_of_edge_of_mem_radical hConn hPSD hv hne hstep
      nlinarith
  · left
    intro i
    induction (hConn i₀ i) with
    | refl => exact hpos
    | tail _ hstep ih =>
      have hm := mul_pos_of_edge_of_mem_radical hConn hPSD hv hne hstep
      nlinarith

theorem exists_pos_rad_generator (hConn : Connected M) (hPSD : IsPosSemidef M)
    (hsing : ∃ v : RootSpace I, v ≠ 0 ∧ v ∈ radical M) :
    ∃ δ : RootSpace I, δ ∈ radical M ∧ (∀ i : I, 0 < δ i) ∧
      ∀ w : RootSpace I, w ∈ radical M → ∃ c : ℝ, w = c • δ := by
  obtain ⟨v, hv_ne, hv_rad⟩ := hsing
  have hpos_ex : ∃ δ : RootSpace I, δ ∈ radical M ∧ ∀ i : I, 0 < δ i := by
    rcases rad_strict_sign_of_connected_posSemidef hConn hPSD hv_rad hv_ne with hp | hn
    · exact ⟨v, hv_rad, hp⟩
    · refine ⟨-v, radical_neg hPSD hv_rad, fun i => ?_⟩
      simp [hn i]
  obtain ⟨δ, hδ_rad, hδ_pos⟩ := hpos_ex
  have hex_i : Nonempty I := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact hv_ne (Finsupp.ext fun i => (IsEmpty.false i).elim)
  obtain ⟨i₀⟩ := hex_i
  refine ⟨δ, hδ_rad, hδ_pos, fun w hw => ?_⟩
  set c : ℝ := w i₀ / δ i₀
  use c
  have hu_rad : w - c • δ ∈ radical M :=
    radical_sub hPSD hw (radical_smul hPSD c hδ_rad)
  have hu_zero : (w - c • δ) i₀ = 0 := by
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, c]
    have hne0 : δ i₀ ≠ 0 := (hδ_pos i₀).ne'
    field_simp [hne0]
    ring
  have hu_eq0 : w - c • δ = 0 := by
    by_contra hu_ne
    rcases rad_strict_sign_of_connected_posSemidef hConn hPSD hu_rad hu_ne with hp | hn
    · linarith [hp i₀]
    · linarith [hn i₀]
  exact sub_eq_zero.mp hu_eq0
theorem affine_no_infty_edge (hConn : Connected M) (hPSD : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) {i j : I} (hij : i ≠ j) :
    M i j ≠ 0 := by
  intro h0
  have hex_k : ∃ k : I, k ≠ i ∧ k ≠ j := by
    by_contra! hall
    have hsub : (Finset.univ : Finset I) ⊆ {i, j} := by
      intro k _
      by_cases hki : k = i
      · simp [hki]
      · simp [hall k hki]
    have hle : Fintype.card I ≤ ({i, j} : Finset I).card := by
      simpa using Finset.card_le_card hsub
    have h2 : ({i, j} : Finset I).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨k, hki, hkj⟩ := hex_k
  let v : RootSpace I := simpleRoot i + simpleRoot j
  have hv_ne : v ≠ 0 := by
    intro hz
    have h := congrArg (fun f : RootSpace I => f i) hz
    simp [v, simpleRoot_eq_single, hij] at h
  have hv_k : v k = 0 := by
    simp [v, simpleRoot_eq_single, hki, hkj]
  have hv_rad : v ∈ radical M := by
    change cartanForm M (simpleRoot i + simpleRoot j) (simpleRoot i + simpleRoot j) = 0
    rw [cartanForm_add_left, cartanForm_add_right, cartanForm_add_right,
      cartanForm_simpleRoot_self, cartanForm_simpleRoot_self,
      cartanForm_symm M (simpleRoot j) (simpleRoot i),
      cartanForm_simpleRoot_left, simpleRoot_eq_single,
      Finsupp.sum_single_index (by simp)]
    have hc : cartan M i j = -2 := by unfold cartan; rw [if_pos h0]
    rw [one_mul, cartan_symm M j i, hc]
    ring
  rcases rad_strict_sign_of_connected_posSemidef hConn hPSD hv_rad hv_ne with hp | hn
  · linarith [hp k]
  · linarith [hn k]
end FiniteRank
end Ind227

end

/-! ### AffineSignedCore228 -/

noncomputable section

open Ind222.RankTwo
open Ind226
open Ind227
open scoped Classical

namespace Ind228

variable {I : Type} {M : CoxeterMatrix I}

def SignedRoots (M : CoxeterMatrix I) : Set (RootSpace I) :=
  {u : RootSpace I | u ∈ positiveRoots M ∨ -u ∈ positiveRoots M}

def SignedSet (X : Biclosed M) : Set (RootSpace I) :=
  {u : RootSpace I | u ∈ X.val ∨ -u ∈ positiveRoots M \ X.val}

lemma neg_not_mem_positiveRoots_of_mem {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    -v ∉ positiveRoots M := by
  intro hneg
  apply ne_zero_of_mem_positiveRoots hv
  ext i
  have h1 : 0 ≤ v i := hv.1 i
  have h2 : 0 ≤ (-v) i := hneg.1 i
  rw [Finsupp.neg_apply] at h2
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  linarith

lemma signedSet_subset_signedRoots (X : Biclosed M) :
    SignedSet X ⊆ SignedRoots M := by
  rintro u (hu | hu)
  · exact Or.inl (X.2.1 hu)
  · exact Or.inr hu.1

lemma signedRoots_neg {u : RootSpace I} (hu : u ∈ SignedRoots M) :
    -u ∈ SignedRoots M := by
  rcases hu with hp | hn
  · exact Or.inr (by simpa using hp)
  · exact Or.inl hn

lemma signedSet_disjoint_neg {X : Biclosed M} {u : RootSpace I}
    (hu : u ∈ SignedSet X) : -u ∉ SignedSet X := by
  intro hnu
  rcases hu with huX | huC
  · rcases hnu with hnuX | hnuC
    · exact neg_not_mem_positiveRoots_of_mem (X.2.1 huX) (X.2.1 hnuX)
    · rw [neg_neg] at hnuC
      exact hnuC.2 huX
  · rcases hnu with hnuX | hnuC
    · exact huC.2 hnuX
    · rw [neg_neg] at hnuC
      exact neg_not_mem_positiveRoots_of_mem huC.1 (by simpa using hnuC.1)

lemma signedRoots_cartanForm_self {u : RootSpace I} (hu : u ∈ SignedRoots M) :
    cartanForm M u u = 2 := by
  rcases hu with hp | hn
  · exact cartanForm_self_of_mem_positiveRoots hp
  · have h := cartanForm_self_of_mem_positiveRoots hn
    rwa [cartanForm_neg_left, cartanForm_neg_right, neg_neg] at h

lemma signedRoots_ne_zero {u : RootSpace I} (hu : u ∈ SignedRoots M) :
    u ≠ 0 := by
  intro h0
  have h := signedRoots_cartanForm_self hu
  rw [h0, cartanForm_zero_left] at h
  norm_num at h

lemma signedRoots_add_mem_radical_iff {u v : RootSpace I}
    (hu : u ∈ SignedRoots M) (hv : v ∈ SignedRoots M) :
    cartanForm M u v = -2 ↔ u + v ∈ radical M := by
  have hexp : cartanForm M (u + v) (u + v) = 4 + 2 * cartanForm M u v := by
    rw [cartanForm_add_left, cartanForm_add_right, cartanForm_add_right,
      signedRoots_cartanForm_self hu, signedRoots_cartanForm_self hv,
      cartanForm_symm M v u]
    ring
  change cartanForm M u v = -2 ↔ cartanForm M (u + v) (u + v) = 0
  rw [hexp]
  constructor <;> intro h <;> linarith

lemma signedRoots_sub_mem_radical_iff {u v : RootSpace I}
    (hu : u ∈ SignedRoots M) (hv : v ∈ SignedRoots M) :
    cartanForm M u v = 2 ↔ u - v ∈ radical M := by
  have hexp : cartanForm M (u - v) (u - v) = 4 - 2 * cartanForm M u v := by
    rw [cartanForm_sub_left, cartanForm_sub_right, cartanForm_sub_right,
      signedRoots_cartanForm_self hu, signedRoots_cartanForm_self hv,
      cartanForm_symm M v u]
    ring
  change cartanForm M u v = 2 ↔ cartanForm M (u - v) (u - v) = 0
  rw [hexp]
  constructor <;> intro h <;> linarith

lemma rootReflect_neg_left (M : CoxeterMatrix I) (u v : RootSpace I) :
    rootReflect M (-u) v = rootReflect M u v := by
  unfold rootReflect
  rw [cartanForm_neg_left]
  module

lemma signedRoots_rootReflect_mem {u v : RootSpace I}
    (hu : u ∈ SignedRoots M) (hv : v ∈ SignedRoots M) :
    rootReflect M u v ∈ SignedRoots M := by
  rcases hu with hup | hun
  · rcases hv with hvp | hvn
    · exact rootReflect_mem_roots hup hvp
    · have h := rootReflect_mem_roots hup hvn
      rw [rootReflect_neg] at h
      simpa using signedRoots_neg h
  · rw [← rootReflect_neg_left]
    rcases hv with hvp | hvn
    · exact rootReflect_mem_roots hun hvp
    · have h := rootReflect_mem_roots hun hvn
      rw [rootReflect_neg] at h
      simpa using signedRoots_neg h

lemma signedRoots_add_mem_of_cartanForm_eq_neg_one {u v : RootSpace I}
    (hu : u ∈ SignedRoots M) (hv : v ∈ SignedRoots M)
    (hcf : cartanForm M u v = -1) :
    u + v ∈ SignedRoots M := by
  have heq : rootReflect M u v = u + v := by
    unfold rootReflect
    rw [hcf]
    module
  rw [← heq]
  exact signedRoots_rootReflect_mem hu hv

theorem signedRoots_cartanForm_cases (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    {u v : RootSpace I} (hu : u ∈ SignedRoots M) (hv : v ∈ SignedRoots M) :
    cartanForm M u v = -2 ∨ cartanForm M u v = -1 ∨ cartanForm M u v = 0 ∨
      cartanForm M u v = 1 ∨ cartanForm M u v = 2 := by
  have hpos : ∀ {x y : RootSpace I}, x ∈ positiveRoots M → y ∈ positiveRoots M →
      cartanForm M x y = -2 ∨ cartanForm M x y = -1 ∨ cartanForm M x y = 0 ∨
        cartanForm M x y = 1 ∨ cartanForm M x y = 2 := by
    intro x y hx hy
    obtain ⟨k, hlo, hhi, hk⟩ :=
      cartanForm_mem_int_Icc2_of_posSemidef_simplyLaced hSL hPSD hx hy
    rw [hk]
    have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> norm_num
  rcases hu with hup | hun
  · rcases hv with hvp | hvn
    · exact hpos hup hvp
    · have h := hpos hup hvn
      rw [cartanForm_neg_right] at h
      rcases h with h | h | h | h | h
      · right; right; right; right; linarith
      · right; right; right; left; linarith
      · right; right; left; linarith
      · right; left; linarith
      · left; linarith
  · rcases hv with hvp | hvn
    · have h := hpos hun hvp
      rw [cartanForm_neg_left] at h
      rcases h with h | h | h | h | h
      · right; right; right; right; linarith
      · right; right; right; left; linarith
      · right; right; left; linarith
      · right; left; linarith
      · left; linarith
    · have h := hpos hun hvn
      rwa [cartanForm_neg_left, cartanForm_neg_right, neg_neg] at h

theorem signedSet_convex (X : Biclosed M) {u v w : RootSpace I}
    (hu : u ∈ SignedSet X) (hv : v ∈ SignedSet X) (hw : w ∈ SignedRoots M)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hcomb : a • u + b • v = w) :
    w ∈ SignedSet X := by
  have hmixed : ∀ {x y z : RootSpace I} {c d : ℝ},
      x ∈ X.val → -y ∈ positiveRoots M \ X.val → z ∈ SignedRoots M →
      0 < c → 0 < d → c • x + d • y = z → z ∈ SignedSet X := by
    intro x y z c d hx hy hz hc hd hcd
    rcases hz with hzp | hzn
    · left
      by_contra hznX
      have hcomb_x : (d / c) • (-y) + (1 / c) • z = x := by
        have hc0 : c ≠ 0 := hc.ne'
        have h1 : d • (-y) + z = c • x := by
          rw [← hcd]
          module
        have h2 := congrArg (fun t : RootSpace I => c⁻¹ • t) h1
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h2
        simpa [div_eq_inv_mul] using h2
      have hres := X.2.2.2 (-y) z hy ⟨hzp, hznX⟩ (d / c) (1 / c)
        (div_nonneg hd.le hc.le) (div_nonneg zero_le_one hc.le)
        (hcomb_x.symm ▸ X.2.1 hx)
      rw [hcomb_x] at hres
      exact hres.2 hx
    · right
      refine ⟨hzn, fun hznX => ?_⟩
      have hcomb_y : (c / d) • x + (1 / d) • (-z) = -y := by
        have hd0 : d ≠ 0 := hd.ne'
        have h1 : c • x + (-z) = d • (-y) := by
          rw [← hcd]
          module
        have h2 := congrArg (fun t : RootSpace I => d⁻¹ • t) h1
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hd0, one_smul] at h2
        simpa [div_eq_inv_mul] using h2
      have hres := X.2.2.1 x (-z) hx hznX (c / d) (1 / d)
        (div_nonneg hc.le hd.le) (div_nonneg zero_le_one hd.le)
        (hcomb_y.symm ▸ hy.1)
      rw [hcomb_y] at hres
      exact hy.2 hres
  rcases hu with huX | huC
  · rcases hv with hvX | hvC
    · left
      have hwpos : w ∈ positiveRoots M :=
        mem_positiveRoots_of_eq_pos_add hw (X.2.1 huX) (X.2.1 hvX) ha.le hb.le hcomb.symm
      have hres := X.2.2.1 u v huX hvX a b ha.le hb.le (hcomb.symm ▸ hwpos)
      rwa [hcomb] at hres
    · exact hmixed huX hvC hw ha hb hcomb
  · rcases hv with hvX | hvC
    · exact hmixed hvX huC hw hb ha (by rw [add_comm]; exact hcomb)
    · right
      have hneg_comb : a • (-u) + b • (-v) = -w := by
        rw [← hcomb]
        module
      have hnwpos : -w ∈ positiveRoots M :=
        mem_positiveRoots_of_eq_pos_add (signedRoots_neg hw) huC.1 hvC.1 ha.le hb.le hneg_comb.symm
      have hres := X.2.2.2 (-u) (-v) huC hvC a b ha.le hb.le (hneg_comb.symm ▸ hnwpos)
      rwa [hneg_comb] at hres

theorem signedSet_add_mem_of_cartanForm_eq_neg_one (X : Biclosed M)
    {u v : RootSpace I} (hu : u ∈ SignedSet X) (hv : v ∈ SignedSet X)
    (hcf : cartanForm M u v = -1) :
    u + v ∈ SignedSet X := by
  have hroot := signedRoots_add_mem_of_cartanForm_eq_neg_one
    (signedSet_subset_signedRoots X hu) (signedSet_subset_signedRoots X hv) hcf
  exact signedSet_convex X hu hv hroot zero_lt_one zero_lt_one (by simp)

lemma cartanForm_sum_list_right (M : CoxeterMatrix I) (u : RootSpace I)
    (l : List (RootSpace I)) :
    cartanForm M u l.sum = (l.map (cartanForm M u)).sum := by
  induction l with
  | nil => simp [cartanForm_zero_right]
  | cons a t ih =>
      simp only [List.sum_cons, List.map_cons, cartanForm_add_right, ih]

end Ind228

end

/-! ### AffinePolarity228 -/

noncomputable section

open Ind222.RankTwo
open Ind226
open Ind227
open scoped Classical

namespace Ind228

variable {I : Type} {M : CoxeterMatrix I}

def HasPosPol (X : Biclosed M) (δ : RootSpace I) (u : RootSpace I) : Prop :=
  u ∈ SignedSet X ∧ ∃ v ∈ SignedSet X, ∃ k : ℝ, 0 < k ∧ u + v = k • δ

def HasNegPol (X : Biclosed M) (δ : RootSpace I) (u : RootSpace I) : Prop :=
  u ∈ SignedSet X ∧ ∃ v ∈ SignedSet X, ∃ k : ℝ, k < 0 ∧ u + v = k • δ

lemma hasNegPol_iff_hasPosPol_neg (X : Biclosed M) (δ u : RootSpace I) :
    HasNegPol X δ u ↔ HasPosPol X (-δ) u := by
  constructor
  · rintro ⟨hu, v, hv, k, hk, heq⟩
    exact ⟨hu, v, hv, -k, neg_pos.mpr hk, by rw [heq]; module⟩
  · rintro ⟨hu, v, hv, k, hk, heq⟩
    exact ⟨hu, v, hv, -k, neg_lt_zero.mpr hk, by rw [heq]; module⟩

private lemma list_sum_nonneg_of_forall {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) :
    0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
      simp only [List.sum_cons]
      exact add_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma exists_neg_pairing_of_sum_rad (hPSD : IsPosSemidef M)
    {u : RootSpace I} (hu : u ∈ SignedRoots M) (l : List (RootSpace I))
    (hrad : u + l.sum ∈ radical M) :
    ∃ a ∈ l, cartanForm M u a < 0 := by
  have horth : cartanForm M u (u + l.sum) = 0 := by
    rw [cartanForm_symm]
    exact (mem_radical_iff_orth hPSD (u + l.sum)).mp hrad u
  rw [cartanForm_add_right, signedRoots_cartanForm_self hu, cartanForm_sum_list_right] at horth
  by_contra! hall
  have hnn : 0 ≤ (l.map (cartanForm M u)).sum := by
    refine list_sum_nonneg_of_forall fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hall a ha
  linarith

theorem exists_proj_inv_of_list (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    (X : Biclosed M) (u : RootSpace I) (l : List (RootSpace I))
    (hu : u ∈ SignedSet X) (hl : ∀ b ∈ l, b ∈ SignedSet X)
    (hrad : u + l.sum ∈ radical M) :
    ∃ v ∈ SignedSet X, u + v ∈ radical M ∧ u + v ≠ 0 := by
  induction hn : l.length using Nat.strong_induction_on generalizing u l with
  | h n ih =>
      have huR := signedSet_subset_signedRoots X hu
      obtain ⟨a, ha_mem, ha_neg⟩ := exists_neg_pairing_of_sum_rad hPSD huR l hrad
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha_mem
      have ha : a ∈ SignedSet X := hl a (by simp)
      have haR := signedSet_subset_signedRoots X ha
      have hcases := signedRoots_cartanForm_cases hSL hPSD huR haR
      have hlt : cartanForm M u a = -2 ∨ cartanForm M u a = -1 := by
        rcases hcases with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · linarith
        · linarith
        · linarith
      rcases hlt with h2 | h1
      · have hua_rad : u + a ∈ radical M :=
          (signedRoots_add_mem_radical_iff huR haR).mp h2
        have hua_ne : u + a ≠ 0 := by
          intro h0
          have heq : a = -u := eq_neg_of_add_eq_zero_right h0
          exact signedSet_disjoint_neg hu (heq ▸ ha)
        exact ⟨a, ha, hua_rad, hua_ne⟩
      · set l' : List (RootSpace I) := l₁ ++ l₂
        have hlen : l'.length < n := by
          rw [← hn]
          simp [l', List.length_append]
        have hl' : ∀ b ∈ l', b ∈ SignedSet X := by
          intro b hb
          apply hl b
          simp only [l', List.mem_append] at hb
          rcases hb with h | h <;> simp [h]
        have hua : u + a ∈ SignedSet X :=
          signedSet_add_mem_of_cartanForm_eq_neg_one X hu ha h1
        have hsum_eq : (u + a) + l'.sum = u + (l₁ ++ a :: l₂).sum := by
          simp only [l', List.sum_append, List.sum_cons]
          abel
        have hrad' : (u + a) + l'.sum ∈ radical M := hsum_eq.symm ▸ hrad
        obtain ⟨v', hv', hrad_v', hne_v'⟩ := ih l'.length hlen (u + a) l' hua hl' hrad' rfl
        have hcf_v'a : cartanForm M v' a = -1 := by
          have horth : cartanForm M ((u + a) + v') a = 0 :=
            (mem_radical_iff_orth hPSD ((u + a) + v')).mp hrad_v' a
          rw [cartanForm_add_left, cartanForm_add_left, h1,
            signedRoots_cartanForm_self haR] at horth
          linarith
        have hv : v' + a ∈ SignedSet X :=
          signedSet_add_mem_of_cartanForm_eq_neg_one X hv' ha hcf_v'a
        have huv_eq : u + (v' + a) = (u + a) + v' := by abel
        exact ⟨v' + a, hv, huv_eq.symm ▸ hrad_v', huv_eq.symm ▸ hne_v'⟩

theorem polarity_unique (X : Biclosed M) {δ u v₁ v₂ : RootSpace I}
    (hu : u ∈ SignedSet X) (hv₁ : v₁ ∈ SignedSet X) (hv₂ : v₂ ∈ SignedSet X)
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₂ < 0)
    (h₁ : u + v₁ = k₁ • δ) (h₂ : u + v₂ = k₂ • δ) : False := by
  have hd : 0 < k₁ - k₂ := by linarith
  have hd0 : k₁ - k₂ ≠ 0 := hd.ne'
  set c₁ : ℝ := (-k₂) / (k₁ - k₂)
  set c₂ : ℝ := k₁ / (k₁ - k₂)
  have hc₁ : 0 < c₁ := div_pos (neg_pos.mpr hk₂) hd
  have hc₂ : 0 < c₂ := div_pos hk₁ hd
  have hcomb : c₁ • v₁ + c₂ • v₂ = -u := by
    have hv1 : v₁ = k₁ • δ - u := eq_sub_of_add_eq' h₁
    have hv2 : v₂ = k₂ • δ - u := eq_sub_of_add_eq' h₂
    rw [hv1, hv2, smul_sub, smul_sub, smul_smul, smul_smul]
    have hcoeff_δ : c₁ * k₁ + c₂ * k₂ = 0 := by
      simp only [c₁, c₂]
      field_simp [hd0]
      ring
    have hcoeff_u : c₁ + c₂ = 1 := by
      simp only [c₁, c₂]
      field_simp [hd0]
      ring
    calc
      (c₁ * k₁) • δ - c₁ • u + ((c₂ * k₂) • δ - c₂ • u)
        = (c₁ * k₁ + c₂ * k₂) • δ - (c₁ + c₂) • u := by module
      _ = (0 : ℝ) • δ - (1 : ℝ) • u := by rw [hcoeff_δ, hcoeff_u]
      _ = -u := by simp
  have hneg_mem : -u ∈ SignedSet X :=
    signedSet_convex X hv₁ hv₂ (signedRoots_neg (signedSet_subset_signedRoots X hu)) hc₁ hc₂ hcomb
  exact signedSet_disjoint_neg hu hneg_mem

private lemma shift_mem_signedSet_of_cartanForm_neg_one (hPSD : IsPosSemidef M)
    (X : Biclosed M) {δ u v v' : RootSpace I} (hδ : δ ∈ radical M)
    (hu : u ∈ SignedSet X) (hv : v ∈ SignedSet X) (hv' : v' ∈ SignedSet X)
    {k : ℝ} (hvv' : v + v' = k • δ) (hcf : cartanForm M u v = -1) :
    ∀ n : ℕ, u + ((n : ℝ) * k) • δ ∈ SignedSet X := by
  intro n
  induction n with
  | zero => simpa using hu
  | succ n ih =>
      set un : RootSpace I := u + ((n : ℝ) * k) • δ
      have hrad_n : ((n : ℝ) * k) • δ ∈ radical M := radical_smul hPSD _ hδ
      have hcf_n : cartanForm M un v = -1 := by
        change cartanForm M (u + ((n : ℝ) * k) • δ) v = -1
        rw [cartanForm_add_left, (mem_radical_iff_orth hPSD _).mp hrad_n v, add_zero, hcf]
      have hw : un + v ∈ SignedSet X :=
        signedSet_add_mem_of_cartanForm_eq_neg_one X ih hv hcf_n
      have hrad_vv' : v + v' ∈ radical M := by
        rw [hvv']
        exact radical_smul hPSD k hδ
      have hcf_wv' : cartanForm M (un + v) v' = -1 := by
        have horth : cartanForm M (un + v) (v + v') = 0 := by
          rw [cartanForm_symm]
          exact (mem_radical_iff_orth hPSD (v + v')).mp hrad_vv' (un + v)
        rw [cartanForm_add_right, cartanForm_add_left, hcf_n,
          signedRoots_cartanForm_self (signedSet_subset_signedRoots X hv)] at horth
        linarith
      have hnext : (un + v) + v' ∈ SignedSet X :=
        signedSet_add_mem_of_cartanForm_eq_neg_one X hw hv' hcf_wv'
      have heq : (un + v) + v' = u + (((n + 1 : ℕ) : ℝ) * k) • δ := by
        have h1 : (un + v) + v' = un + (v + v') := by abel
        rw [h1, hvv']
        change (u + ((n : ℝ) * k) • δ) + k • δ = u + (((n + 1 : ℕ) : ℝ) * k) • δ
        rw [Nat.cast_add, Nat.cast_one]
        module
      exact heq ▸ hnext

theorem cartanForm_eq_zero_of_opp_pol (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    (X : Biclosed M) {δ : RootSpace I} (hδ_rad : δ ∈ radical M)
    (hδ_span : ∀ w ∈ radical M, ∃ c : ℝ, w = c • δ)
    {u v : RootSpace I} (hu : HasPosPol X δ u) (hv : HasNegPol X δ v) :
    cartanForm M u v = 0 := by
  have kill_neg_two : ∀ {x y : RootSpace I},
      HasPosPol X δ x → HasNegPol X δ y → cartanForm M x y = -2 → False := by
    intro x y hx hy hcf
    rcases hx with ⟨hxS, x', hx'S, kx, hkx, hxx'⟩
    rcases hy with ⟨hyS, y', hy'S, ky, hky, hyy'⟩
    have hrad_xy : x + y ∈ radical M :=
      (signedRoots_add_mem_radical_iff
        (signedSet_subset_signedRoots X hxS) (signedSet_subset_signedRoots X hyS)).mp hcf
    have hne_xy : x + y ≠ 0 := by
      intro h0
      exact signedSet_disjoint_neg hxS (eq_neg_of_add_eq_zero_right h0 ▸ hyS)
    obtain ⟨c, hc⟩ := hδ_span (x + y) hrad_xy
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hc
      exact hne_xy hc
    rcases lt_or_gt_of_ne hc_ne with hneg | hpos
    · exact polarity_unique X hxS hx'S hyS hkx hneg hxx' hc
    · exact polarity_unique X hyS hxS hy'S hpos hky (by rw [add_comm]; exact hc) hyy'
  have kill_neg_one : ∀ {x y : RootSpace I},
      HasPosPol X δ x → HasNegPol X δ y → cartanForm M x y = -1 → False := by
    intro x y hx hy hcf
    rcases hx with ⟨hxS, x', hx'S, kx, hkx, hxx'⟩
    rcases hy with ⟨hyS, y', hy'S, ky, hky, hyy'⟩
    have hshift := shift_mem_signedSet_of_cartanForm_neg_one hPSD X hδ_rad hxS hyS hy'S hyy' hcf
    obtain ⟨n, hn⟩ := exists_nat_gt (kx / (-ky))
    have hneg_ky : 0 < -ky := neg_pos.mpr hky
    have hk_neg : kx + (n : ℝ) * ky < 0 := by
      have h1 : kx < (n : ℝ) * (-ky) := (div_lt_iff₀ hneg_ky).mp hn
      linarith
    have hsum_x' : x' + (x + ((n : ℝ) * ky) • δ) = (kx + (n : ℝ) * ky) • δ := by
      have h1 : x' + (x + ((n : ℝ) * ky) • δ) = (x + x') + ((n : ℝ) * ky) • δ := by abel
      rw [h1, hxx']
      module
    exact polarity_unique X hx'S hxS (hshift n) hkx hk_neg (by rw [add_comm]; exact hxx') hsum_x'
  rcases hv with ⟨hvS, v', hv'S, kv, hkv, hvv'⟩
  have hv_full : HasNegPol X δ v := ⟨hvS, v', hv'S, kv, hkv, hvv'⟩
  have hv'_full : HasNegPol X δ v' := ⟨hv'S, v, hvS, kv, hkv, by rw [add_comm]; exact hvv'⟩
  have hcf_flip : cartanForm M u v' = -cartanForm M u v := by
    have hrad_vv' : v + v' ∈ radical M := by
      rw [hvv']
      exact radical_smul hPSD kv hδ_rad
    have horth : cartanForm M u (v + v') = 0 := by
      rw [cartanForm_symm]
      exact (mem_radical_iff_orth hPSD (v + v')).mp hrad_vv' u
    rw [cartanForm_add_right] at horth
    linarith
  have hcases := signedRoots_cartanForm_cases hSL hPSD
    (signedSet_subset_signedRoots X hu.1) (signedSet_subset_signedRoots X hvS)
  rcases hcases with h | h | h | h | h
  · exact (kill_neg_two hu hv_full h).elim
  · exact (kill_neg_one hu hv_full h).elim
  · exact h
  · exact (kill_neg_one hu hv'_full (by linarith)).elim
  · exact (kill_neg_two hu hv'_full (by linarith)).elim

theorem no_pos_pol_sum_nonpos_rad (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    (X : Biclosed M) {δ : RootSpace I} (hδ_rad : δ ∈ radical M) (hδ_ne : δ ≠ 0)
    (hδ_span : ∀ w ∈ radical M, ∃ c : ℝ, w = c • δ)
    (l : List (RootSpace I)) (hl_ne : l ≠ [])
    (hl_pol : ∀ u ∈ l, HasPosPol X δ u)
    {c : ℝ} (hc : c ≤ 0) (hsum : l.sum = c • δ) : False := by
  induction hn : l.length using Nat.strong_induction_on generalizing l c with
  | h n ih =>
      cases l with
      | nil => exact hl_ne rfl
      | cons u rest =>
          have hu_pol : HasPosPol X δ u := hl_pol u (by simp)
          have huR := signedSet_subset_signedRoots X hu_pol.1
          have hrad_l : u + rest.sum ∈ radical M := by
            have h1 : u + rest.sum = c • δ := by simpa [List.sum_cons] using hsum
            rw [h1]
            exact radical_smul hPSD c hδ_rad
          obtain ⟨a, ha_mem, ha_neg⟩ := exists_neg_pairing_of_sum_rad hPSD huR rest hrad_l
          obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem ha_mem
          have ha_pol : HasPosPol X δ a := hl_pol a (by simp)
          have haR := signedSet_subset_signedRoots X ha_pol.1
          have hcases := signedRoots_cartanForm_cases hSL hPSD huR haR
          have hlt : cartanForm M u a = -2 ∨ cartanForm M u a = -1 := by
            rcases hcases with h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · linarith
            · linarith
            · linarith
          set r' : List (RootSpace I) := r₁ ++ r₂
          have hsplit_sum : (u :: (r₁ ++ a :: r₂)).sum = (u + a) + r'.sum := by
            simp only [r', List.sum_cons, List.sum_append]
            abel
          rcases hlt with h2 | h1
          · have hua_rad : u + a ∈ radical M :=
              (signedRoots_add_mem_radical_iff huR haR).mp h2
            have hua_ne : u + a ≠ 0 := by
              intro h0
              exact signedSet_disjoint_neg hu_pol.1 (eq_neg_of_add_eq_zero_right h0 ▸ ha_pol.1)
            obtain ⟨k, hk_eq⟩ := hδ_span (u + a) hua_rad
            have hk_ne : k ≠ 0 := by
              intro h0
              rw [h0, zero_smul] at hk_eq
              exact hua_ne hk_eq
            have hk_pos : 0 < k := by
              rcases lt_or_gt_of_ne hk_ne with hneg | hpos
              · exfalso
                rcases hu_pol with ⟨huS, u', hu'S, ku, hku, huu'⟩
                exact polarity_unique X huS hu'S ha_pol.1 hku hneg huu' hk_eq
              · exact hpos
            have hr'_sum : r'.sum = (c - k) • δ := by
              have h1 : (u + a) + r'.sum = c • δ := hsplit_sum.symm.trans hsum
              rw [hk_eq] at h1
              calc
                r'.sum = c • δ - k • δ := eq_sub_of_add_eq' h1
                _ = (c - k) • δ := (sub_smul c k δ).symm
            have hck_lt : c - k < 0 := by linarith
            by_cases hr'_nil : r' = []
            · rw [hr'_nil, List.sum_nil] at hr'_sum
              have h0 : (c - k) • δ = 0 := hr'_sum.symm
              rcases smul_eq_zero.mp h0 with hck0 | hδ0
              · linarith
              · exact hδ_ne hδ0
            · have hlen : r'.length < n := by
                rw [← hn]
                simp [r', List.length_append]
              have hr'_pol : ∀ x ∈ r', HasPosPol X δ x := by
                intro x hx
                apply hl_pol x
                simp only [r', List.mem_append] at hx
                rcases hx with h | h <;> simp [h]
              exact ih r'.length hlen r' hr'_nil hr'_pol hck_lt.le hr'_sum rfl
          · have hwS : u + a ∈ SignedSet X :=
              signedSet_add_mem_of_cartanForm_eq_neg_one X hu_pol.1 ha_pol.1 h1
            have hw_pol : HasPosPol X δ (u + a) := by
              rcases hu_pol with ⟨huS, u', hu'S, ku, hku, huu'⟩
              rcases ha_pol with ⟨haS, a', ha'S, ka, hka, haa'⟩
              have hrad_u : u + u' ∈ radical M := by
                rw [huu']; exact radical_smul hPSD ku hδ_rad
              have hrad_a : a + a' ∈ radical M := by
                rw [haa']; exact radical_smul hPSD ka hδ_rad
              have hcf_u'a' : cartanForm M u' a' = -1 := by
                have h1' : cartanForm M (u + u') a = 0 :=
                  (mem_radical_iff_orth hPSD _).mp hrad_u a
                have h2' : cartanForm M u' (a + a') = 0 := by
                  rw [cartanForm_symm]
                  exact (mem_radical_iff_orth hPSD _).mp hrad_a u'
                rw [cartanForm_add_left, h1] at h1'
                rw [cartanForm_add_right] at h2'
                linarith
              have hw'S : u' + a' ∈ SignedSet X :=
                signedSet_add_mem_of_cartanForm_eq_neg_one X hu'S ha'S hcf_u'a'
              refine ⟨hwS, u' + a', hw'S, ku + ka, add_pos hku hka, ?_⟩
              calc
                (u + a) + (u' + a') = (u + u') + (a + a') := by abel
                _ = ku • δ + ka • δ := by rw [huu', haa']
                _ = (ku + ka) • δ := (add_smul ku ka δ).symm
            set l' : List (RootSpace I) := (u + a) :: r'
            have hlen : l'.length < n := by
              rw [← hn]
              simp [l', r', List.length_append]
            have hl'_pol : ∀ x ∈ l', HasPosPol X δ x := by
              intro x hx
              simp only [l', List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact hw_pol
              · apply hl_pol x
                simp only [r', List.mem_append] at hx'
                rcases hx' with h | h <;> simp [h]
            have hl'_sum : l'.sum = c • δ := by
              simp only [l', List.sum_cons]
              exact hsplit_sum.symm.trans hsum
            exact ih l'.length hlen l' (List.cons_ne_nil _ _) hl'_pol hc hl'_sum rfl

theorem no_neg_pol_sum_nonneg_rad (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    (X : Biclosed M) {δ : RootSpace I} (hδ_rad : δ ∈ radical M) (hδ_ne : δ ≠ 0)
    (hδ_span : ∀ w ∈ radical M, ∃ c : ℝ, w = c • δ)
    (l : List (RootSpace I)) (hl_ne : l ≠ [])
    (hl_pol : ∀ u ∈ l, HasNegPol X δ u)
    {c : ℝ} (hc : 0 ≤ c) (hsum : l.sum = c • δ) : False := by
  refine no_pos_pol_sum_nonpos_rad hSL hPSD X (radical_neg hPSD hδ_rad) (neg_ne_zero.mpr hδ_ne)
    (fun w hw => ?_) l hl_ne (fun u hu => (hasNegPol_iff_hasPosPol_neg X δ u).mp (hl_pol u hu))
    (neg_nonpos.mpr hc) (by rw [hsum]; module)
  obtain ⟨t, ht⟩ := hδ_span w hw
  exact ⟨-t, by rw [ht]; module⟩

theorem balanced_split [Fintype I] (hConn : Connected M) (hPSD : IsPosSemidef M)
    (hSL : IsSimplyLaced M) (X : Biclosed M) (F : Set (RootSpace I))
    (ne : F.Nonempty)
    (sub : ∀ a ∈ F, a ∈ X.val ∨ -a ∈ positiveRoots M \ X.val)
    (opp : ∀ a ∈ F, ∃ l : List (RootSpace I), (∀ b ∈ l, b ∈ F) ∧ a + l.sum = 0) :
    ∃ C : Set (RootSpace I), (F ∩ C).Nonempty ∧ (F \ C).Nonempty ∧
      ∀ a ∈ F ∩ C, ∀ b ∈ F \ C, cartanForm M a b = 0 := by
  have hsubS : ∀ a ∈ F, a ∈ SignedSet X := sub
  obtain ⟨a₀, ha₀⟩ := ne
  obtain ⟨l₀, hl₀F, hl₀_sum⟩ := opp a₀ ha₀
  have hrad₀ : a₀ + l₀.sum ∈ radical M := by rw [hl₀_sum]; exact radical_zero
  obtain ⟨v₀, _, hrad_v₀, hne_v₀⟩ :=
    exists_proj_inv_of_list hSL hPSD X a₀ l₀ (hsubS a₀ ha₀)
      (fun b hb => hsubS b (hl₀F b hb)) hrad₀
  obtain ⟨δ, hδ_rad, _, hδ_span⟩ :=
    exists_pos_rad_generator hConn hPSD ⟨a₀ + v₀, hne_v₀, hrad_v₀⟩
  have hδ_ne : δ ≠ 0 := by
    intro h0
    obtain ⟨c₀, hc₀⟩ := hδ_span (a₀ + v₀) hrad_v₀
    rw [h0, smul_zero] at hc₀
    exact hne_v₀ hc₀
  have hall_pol : ∀ a ∈ F, HasPosPol X δ a ∨ HasNegPol X δ a := by
    intro a ha
    obtain ⟨l, hlF, hl_sum⟩ := opp a ha
    have hrad : a + l.sum ∈ radical M := by rw [hl_sum]; exact radical_zero
    obtain ⟨v, hvS, hrad_v, hne_v⟩ :=
      exists_proj_inv_of_list hSL hPSD X a l (hsubS a ha)
        (fun b hb => hsubS b (hlF b hb)) hrad
    obtain ⟨k, hk⟩ := hδ_span (a + v) hrad_v
    have hk_ne : k ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hk
      exact hne_v hk
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · exact Or.inr ⟨hsubS a ha, v, hvS, k, hneg, hk⟩
    · exact Or.inl ⟨hsubS a ha, v, hvS, k, hpos, hk⟩
  let C : Set (RootSpace I) := {a : RootSpace I | HasPosPol X δ a}
  have hneg_of_diff : ∀ b ∈ F \ C, HasNegPol X δ b := by
    intro b ⟨hbF, hbC⟩
    rcases hall_pol b hbF with hp | hn
    · exact (hbC hp).elim
    · exact hn
  refine ⟨C, ?_, ?_, fun a ha b hb =>
    cartanForm_eq_zero_of_opp_pol hSL hPSD X hδ_rad hδ_span ha.2 (hneg_of_diff b hb)⟩
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hall_neg : ∀ b ∈ a₀ :: l₀, HasNegPol X δ b := by
      intro b hb
      have hbF : b ∈ F := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha₀
        · exact hl₀F b hb'
      refine hneg_of_diff b ⟨hbF, fun hbC => ?_⟩
      have : b ∈ F ∩ C := ⟨hbF, hbC⟩
      rw [hempty] at this
      exact this
    exact no_neg_pol_sum_nonneg_rad hSL hPSD X hδ_rad hδ_ne hδ_span (a₀ :: l₀)
      (List.cons_ne_nil _ _) hall_neg le_rfl (by simpa [List.sum_cons] using hl₀_sum)
  · by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hall_pos : ∀ b ∈ a₀ :: l₀, HasPosPol X δ b := by
      intro b hb
      have hbF : b ∈ F := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha₀
        · exact hl₀F b hb'
      by_contra hnot
      have : b ∈ F \ C := ⟨hbF, hnot⟩
      rw [hempty] at this
      exact this
    exact no_pos_pol_sum_nonpos_rad hSL hPSD X hδ_rad hδ_ne hδ_span (a₀ :: l₀)
      (List.cons_ne_nil _ _) hall_pos le_rfl (by simpa [List.sum_cons] using hl₀_sum)

end Ind228

end

/-! ### Finite tests, confluence and compactness -/

/-!
A finite criterion for interpolation. No Coxeter hypothesis is
needed. We work with an arbitrary set R of vectors, with closedness
defined only on the two-generator positive cones inside R.
-/

open Filter OMA.S_arxiv_2502_05875
open scoped Classical
noncomputable section

namespace Windows227

variable {T : Type} {R K L : Set (RootSpace T)}

abbrev BC (R : Set (RootSpace T)) :=
  {A : Set (RootSpace T) // A ⊆ R ∧ ClosedInRoots R A ∧ ClosedInRoots R (R \ A)}

def cut (x : BC R) (sub : K ⊆ R) : BC K := by
  refine ⟨x.val ∩ K,Set.inter_subset_right,?_,?_⟩
  · intro a b ha hb r s hr hs h
    exact ⟨x.2.2.1 a b ha.1 hb.1 r s hr hs (sub h),h⟩
  · rintro a b ⟨ha,na⟩ ⟨hb,nb⟩ r s hr hs h
    refine ⟨h,fun k => ?_⟩
    exact (x.2.2.2 a b ⟨sub ha,fun m => na ⟨m,ha⟩⟩
      ⟨sub hb,fun m => nb ⟨m,hb⟩⟩ r s hr hs (sub h)).2 k.1

theorem cut_mono {x y : BC R} (h : x ≤ y) (sub : K ⊆ R) :
    cut x sub ≤ cut y sub := fun _ a => ⟨h a.1,a.2⟩

abbrev Test (K L : Set (RootSpace T)) : Prop :=
  ∀ x y u v : BC L, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
    ∃ z : BC K, x.val ∩ K ⊆ z.val ∧ y.val ∩ K ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val

def IP (R : Set (RootSpace T)) : Prop :=
  ∀ x y u v : BC R, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
    ∃ z : BC R, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v

def FiniteTests (R : Set (RootSpace T)) : Prop :=
  ∀ K ⊆ R, K.Finite → ∃ L ⊆ R, L.Finite ∧ K ⊆ L ∧ Test K L

theorem monotone {K' L' : Set (RootSpace T)} (small : K' ⊆ K) (kl : K ⊆ L)
    (big : L ⊆ L') (h : Test K L) : Test K' L' := by
  intro x y u v xu yu xv yv
  obtain ⟨z,xz,yz,zu,zv⟩ := h (cut x big) (cut y big) (cut u big) (cut v big)
    (cut_mono xu big) (cut_mono yu big) (cut_mono xv big) (cut_mono yv big)
  refine ⟨cut z small,?_,?_,fun _ m => (zu m.1).1,fun _ m => (zv m.1).1⟩
  · exact fun _ m => ⟨xz ⟨⟨m.1,kl (small m.2)⟩,small m.2⟩,m.2⟩
  · exact fun _ m => ⟨yz ⟨⟨m.1,kl (small m.2)⟩,small m.2⟩,m.2⟩

variable {J : Type} {p : Ultrafilter J} {A : J → Set (RootSpace T)}

def Exhausts (p : Ultrafilter J) (A : J → Set (RootSpace T)) (R : Set (RootSpace T)) :=
  (∀ j, A j ⊆ R) ∧ ∀ t ∈ R, ∀ᶠ j in p.toFilter, t ∈ A j

def vote (h : Exhausts p A R) (x : ∀ j, BC (A j)) : BC R := by
  let Z := {a | ∀ᶠ j in p.toFilter, a ∈ (x j).val}
  refine ⟨Z,?_,?_,?_⟩
  · intro a ha
    obtain ⟨j,m⟩ := (show ∀ᶠ j in p.toFilter, a ∈ (x j).val from ha).exists
    exact h.1 j ((x j).2.1 m)
  · intro a b ha hb r s hr hs g
    change ∀ᶠ j in p.toFilter, _ at ha hb ⊢
    filter_upwards [ha,hb,h.2 _ g] with j aj bj m
    exact (x j).2.2.1 _ _ aj bj r s hr hs m
  · have out (a) (m : a ∈ R \ Z) :
        ∀ᶠ j in p.toFilter, a ∈ A j \ (x j).val :=
      (h.2 a m.1).and (Ultrafilter.eventually_not.mpr m.2)
    intro a b ha hb r s hr hs g
    refine ⟨g,Ultrafilter.eventually_not.mp ?_⟩
    filter_upwards [out a ha,out b hb,h.2 _ g] with j aj bj m
    exact ((x j).2.2.2 _ _ aj bj r s hr hs m).2

theorem vote_mono (h : Exhausts p A R) {x y : ∀ j, BC (A j)}
    (sub : ∀ j, x j ≤ y j) : vote h x ≤ vote h y := by
  intro a ha
  change ∀ᶠ j in p.toFilter, _ at ha ⊢
  exact ha.mono fun j m => sub j m

theorem agree (h : Exhausts p A R) (x : ∀ j, BC (A j)) (k : K.Finite) :
    ∀ᶠ j in p.toFilter, ∀ t ∈ K, t ∈ (vote h x).val ↔ t ∈ (x j).val := by
  apply k.eventually_all.mpr
  intro t _
  by_cases e : t ∈ (vote h x).val
  · change ∀ᶠ j in p.toFilter, t ∈ (x j).val at e
    exact e.mono fun j g => iff_of_true e g
  · have ne : ∀ᶠ j in p.toFilter, t ∉ (x j).val := Ultrafilter.eventually_not.mpr e
    exact ne.mono fun _ g => iff_of_false e g

def stages (R : Set (RootSpace T)) (j : Finset (RootSpace T)) := (j : Set _) ∩ R

theorem standard (R : Set (RootSpace T)) :
    Exhausts (Ultrafilter.of atTop) (stages R) R := by
  refine ⟨fun _ => Set.inter_subset_right,?_⟩
  intro t ht
  have d : ∀ᶠ j in (Ultrafilter.of atTop).toFilter, ({t} : Finset _) ⊆ j :=
    (eventually_ge_atTop ({t} : Finset _)).filter_mono (Ultrafilter.of_le _)
  exact d.mono fun _ k => ⟨k (Finset.mem_singleton_self _),ht⟩

theorem stage_finite (R : Set (RootSpace T)) (j) : (stages R j).Finite :=
  j.finite_toSet.inter_of_left R

theorem sufficient (t : FiniteTests R) : IP R := by
  intro x y u v xu yu xv yv
  let J := Finset (RootSpace T)
  let A := stages R
  let p : Ultrafilter J := Ultrafilter.of atTop
  have h : Exhausts p A R := standard R
  have one (j : J) : ∃ z : BC (A j), x.val ∩ A j ⊆ z.val ∧ y.val ∩ A j ⊆ z.val ∧
      z.val ⊆ u.val ∧ z.val ⊆ v.val := by
    obtain ⟨L,l,_,al,w⟩ := t (A j) (h.1 j) (stage_finite R j)
    obtain ⟨z,xz,yz,zu,zv⟩ := w (cut x l) (cut y l) (cut u l) (cut v l)
      (cut_mono xu l) (cut_mono yu l) (cut_mono xv l) (cut_mono yv l)
    exact ⟨z,fun _ m => xz ⟨⟨m.1,al m.2⟩,m.2⟩,fun _ m => yz ⟨⟨m.1,al m.2⟩,m.2⟩,
      fun _ m => (zu m).1,fun _ m => (zv m).1⟩
  choose z xz yz zu zv using one
  have le (w : BC R) (sub : ∀ j, (z j).val ⊆ w.val) : vote h z ≤ w := by
    intro a ha
    obtain ⟨j,m⟩ := (show ∀ᶠ j in p.toFilter, a ∈ (z j).val from ha).exists
    exact sub j m
  exact ⟨vote h z,fun _ m => (h.2 _ (x.2.1 m)).mono fun j g => xz j ⟨m,g⟩,
    fun _ m => (h.2 _ (y.2.1 m)).mono fun j g => yz j ⟨m,g⟩,le u zu,le v zv⟩

theorem necessary (ip : IP R) : FiniteTests R := by
  classical
  intro K kr k
  by_contra no
  let J := Finset (RootSpace T)
  let A (j : J) := K ∪ stages R j
  let p : Ultrafilter J := Ultrafilter.of atTop
  have h : Exhausts p A R := by
    refine ⟨fun j => Set.union_subset kr ((standard R).1 j),?_⟩
    exact fun a m => ((standard R).2 a m).mono fun _ g => Or.inr g
  have step (j : J) :
      ∃ x y u v : BC (A j), x ≤ u ∧ y ≤ u ∧ x ≤ v ∧ y ≤ v ∧
        ¬ ∃ z : BC K, x.val ∩ K ⊆ z.val ∧ y.val ∩ K ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val := by
    by_contra n
    apply no
    refine ⟨A j,h.1 j,k.union (stage_finite R j), Set.subset_union_left,?_⟩
    intro x y u v xu yu xv yv
    exact Classical.byContradiction fun g => n ⟨x,y,u,v,xu,yu,xv,yv,g⟩
  choose x y u v xu yu xv yv bad using step
  obtain ⟨z,xz,yz,zu,zv⟩ := ip (vote h x) (vote h y) (vote h u) (vote h v)
    (vote_mono h xu) (vote_mono h yu) (vote_mono h xv) (vote_mono h yv)
  obtain ⟨j,⟨xj,yj⟩,uj,vj⟩ := (((agree h x k).and (agree h y k)).and
    ((agree h u k).and (agree h v k))).exists
  apply bad j
  refine ⟨cut z kr,?_,?_,?_,?_⟩
  · exact fun _ m => ⟨xz ((xj _ m.2).mpr m.1),m.2⟩
  · exact fun _ m => ⟨yz ((yj _ m.2).mpr m.1),m.2⟩
  · exact fun _ m => (uj _ m.2).mp (zu m.1)
  · exact fun _ m => (vj _ m.2).mp (zv m.1)

theorem extension_iff : IP R ↔ FiniteTests R := ⟨necessary,sufficient⟩

end Windows227

end

/-! ### Peaks -/

/-! Terminating single-element additions. We impose confluence only
at vertices already reachable from the empty set. -/
open OMA.S_arxiv_2502_05875 Relation
open scoped Classical
noncomputable section
namespace Windows227

variable {T : Type} {G U : Set (RootSpace T)}
  {x y z w : BC G}

def base (G : Set (RootSpace T)) : BC G :=
  ⟨∅,Set.empty_subset _,fun _ _ h => h.elim,
    by rw [Set.sdiff_empty]; exact fun _ _ _ _ _ _ _ _ m => m⟩

def Flip (x y : BC G) : Prop :=
  ∃ a : RootSpace T, a ∉ x.val ∧ y.val = insert a x.val

abbrev PathUp (x y : BC G) := ReflTransGen Flip x y

def Reach (x : BC G) := PathUp (base G) x

theorem Flip.strict (h : Flip x y) : x < y := by
  obtain ⟨a,n,e⟩ := h
  exact lt_of_le_not_ge (fun _ m => e.symm ▸ Set.mem_insert_of_mem _ m)
    (fun p => n (p (e.symm ▸ Set.mem_insert _ _)))

theorem path_mono (h : PathUp x y) : x ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ a ih => exact le_trans ih a.strict.le

def Normal (U : Set (RootSpace T)) (x : BC G) : Prop :=
  x.val ⊆ U ∧ ∀ y, Flip x y → ¬y.val ⊆ U

def Peaks (G U : Set (RootSpace T)) : Prop :=
  ∀ x y z : BC G, Reach x → Flip x y → Flip x z → y.val ⊆ U → z.val ⊆ U →
    ∃ w : BC G, w.val ⊆ U ∧ PathUp y w ∧ PathUp z w

theorem descent (f : G.Finite) (h : Flip x y) :
    G.ncard - y.val.ncard < G.ncard - x.val.ncard := by
  have t := Set.ncard_lt_ncard (show x.val ⊂ y.val from h.strict) (f.subset y.2.1)
  have v := Set.ncard_le_ncard y.2.1 f
  omega

theorem terminal {x : BC G} (f : G.Finite) (sub : x.val ⊆ U) :
    ∃ y : BC G, PathUp x y ∧ Normal U y := by
  by_cases n : ∀ y, Flip x y → ¬ y.val ⊆ U
  · exact ⟨x,.refl,sub,n⟩
  push Not at n
  obtain ⟨z,t,h⟩ := n
  obtain ⟨y,r,p⟩ := terminal f h
  exact ⟨y,.head t r,p⟩
termination_by G.ncard - x.val.ncard
decreasing_by exact descent f t

theorem unique_end {x y z : BC G} (f : G.Finite) (p : Peaks G U) (t : Reach x)
    (a : PathUp x y) (b : PathUp x z) (m : Normal U y) (n : Normal U z) : y = z := by
  rcases a.cases_head with rfl|⟨d,l,r⟩
  · rcases b.cases_head with eq|⟨d,k,q⟩
    · exact eq
    exact (m.2 d k (Set.Subset.trans (path_mono q) n.1)).elim
  rcases b.cases_head with rfl|⟨e,k,q⟩
  · exact (n.2 d l (Set.Subset.trans (path_mono r) m.1)).elim
  obtain ⟨u,s,g,j⟩ := p _ _ _ t l k (Set.Subset.trans (path_mono r) m.1)
      (Set.Subset.trans (path_mono q) n.1)
  obtain ⟨v,h,c⟩ := terminal f s
  exact (unique_end f p (t.tail l) r (g.trans h) m c).trans
    (unique_end f p (t.tail k) (j.trans h) q c n)
termination_by G.ncard - x.val.ncard
decreasing_by all_goals (apply descent f; assumption)

theorem greatest_reachable (f : G.Finite) (p : Peaks G U) :
    ∃ y : BC G, Reach y ∧ y.val ⊆ U ∧ ∀ z : BC G, Reach z → z.val ⊆ U → PathUp z y := by
  obtain ⟨w,a,m⟩ := terminal (x := base G) f (Set.empty_subset U)
  refine ⟨w,a,m.1,?_⟩
  intro z t s
  obtain ⟨u,b,n⟩ := terminal f s
  have e := unique_end f p (show Reach (base G) from .refl) a (t.trans b) m n
  exact e.symm ▸ b

end Windows227

end

/-! ### Coord -/

/-! A coordinate on one two-generator positive cone.
It is independent of the finite set of roots being tested. -/
open OMA.S_arxiv_2502_05875
open scoped Classical
noncomputable section
namespace Windows227

variable {T : Type} {G K : Set (RootSpace T)}
  {a b u v : RootSpace T}

def Reduced (G : Set (RootSpace T)) : Prop :=
  (0 : RootSpace T) ∉ G ∧
  ∀ a ∈ G, ∀ b ∈ G, ∀ c : ℝ, 0 < c → a = c • b → a = b

def ray (a b : RootSpace T) (t : ℝ) : RootSpace T :=
  (1-t) • a + t • b

def At (a b u : RootSpace T) (t : ℝ) : Prop :=
  t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ c : ℝ, 0 < c ∧ u = c • ray a b t

def pos (a b u : RootSpace T) : ℝ :=
  if h : ∃ t, At a b u t then h.choose else 0

def arc (G : Set (RootSpace T)) (a b : RootSpace T) : Set (RootSpace T) :=
  {u ∈ G | ∃ t, At a b u t}

theorem arc_sub : arc G a b ⊆ G := Set.sep_subset _ _

theorem mem_left (m : a ∈ G) (b : RootSpace T) : a ∈ arc G a b :=
  ⟨m,0,⟨le_rfl,zero_le_one⟩,1,one_pos,by simp [ray]⟩

theorem mem_right (m : b ∈ G) (a : RootSpace T) : b ∈ arc G a b :=
  ⟨m,1,⟨zero_le_one,le_refl _⟩,1,one_pos,by simp [ray]⟩

theorem pos_spec (m : u ∈ arc G a b) : At a b u (pos a b u) := by
  rw [pos,dif_pos m.2]
  exact m.2.choose_spec

theorem pos_inj (r : Reduced G) (x : u ∈ arc G a b) (y : v ∈ arc G a b)
    (e : pos a b u = pos a b v) : u = v := by
  obtain ⟨_,c,hc,p⟩ := pos_spec x
  obtain ⟨_,d,hd,q⟩ := pos_spec y
  rw [e] at p
  apply r.2 _ x.1 _ y.1 (c/d) (div_pos hc hd)
  conv_rhs => rw [q,smul_smul,div_mul_cancel₀ _ hd.ne']
  exact p

theorem pos_zero (r : Reduced G) (m : a ∈ G) (x : u ∈ arc G a b)
    (e : pos a b u ≤ 0) : u = a := by
  obtain ⟨p,c,hc,t⟩ := pos_spec x
  rw [le_antisymm e p.1] at t
  exact r.2 _ x.1 _ m c hc (by simpa [ray] using t)

theorem arc_below (h : ClosedInRoots G K) (m : a ∈ K) (n : b ∈ K) :
    arc G a b ⊆ K := by
  rintro t ⟨p,q,⟨hq,lq⟩,c,hc,e⟩
  rw [ray,smul_add,smul_smul,smul_smul] at e
  have t' := e ▸ p
  exact e.symm ▸ h a b m n _ _ (mul_nonneg hc.le (sub_nonneg.mpr lq))
    (mul_nonneg hc.le hq) t'

theorem arc_comm (G : Set (RootSpace T)) (a b : RootSpace T) :
    arc G a b = arc G b a := by
  suffices ∀ x y, arc G x y ⊆ arc G y x from Set.Subset.antisymm (this a b) (this b a)
  rintro x y u ⟨m,t,⟨s,h⟩,c,hc,p⟩
  refine ⟨m,1-t,⟨by linarith,by linarith⟩,c,hc,?_⟩
  simpa only [ray,sub_sub_cancel,add_comm] using p

end Windows227

end

/-! ### Core -/

/-! Compactness only needs access to a prescribed finite core.
The upper constraint may be any closed set of roots. -/
open OMA.S_arxiv_2502_05875 Relation Filter
open scoped Classical
noncomputable section
namespace Windows227

variable {T : Type} {G K U R : Set (RootSpace T)}

def Available (K G : Set (RootSpace T)) (x : BC R) : Prop :=
  ∀ a ∈ x.val ∩ K, ∃ y : BC G, Reach y ∧ a ∈ y.val ∧ y.val ⊆ x.val

def Confluent (G : Set (RootSpace T)) : Prop :=
  ∀ U ⊆ G, ClosedInRoots G U → Peaks G U

def Reservoir (R : Set (RootSpace T)) : Prop :=
  ∀ K ⊆ R, K.Finite → ∃ G ⊆ R, G.Finite ∧ K ⊆ G ∧ Confluent G ∧
    ∀ x : BC R, Available K G x

theorem finite_inside (sub : G ⊆ R) (f : G.Finite) (p : Confluent G)
    (access : ∀ x : BC R, Available K G x) (h : ClosedInRoots R U) :
    ∃ y : BC G, y.val ⊆ U ∧ ∀ x : BC R, x.val ⊆ U → x.val ∩ K ⊆ y.val := by
  have t : ClosedInRoots G (U ∩ G) := fun _ _ a b _ _ c d e =>
    ⟨h _ _ a.1 b.1 _ _ c d (sub e),e⟩
  obtain ⟨w,_,v,q⟩ := greatest_reachable f (p _ Set.inter_subset_right t)
  refine ⟨w,fun _ m => (v m).1,?_⟩
  intro x low a m
  obtain ⟨z,r,mem,s⟩ := access x a m
  exact path_mono (q z r (fun _ b => ⟨low (s b),z.2.1 b⟩)) mem

theorem Reservoir.inside (a : Reservoir R) (h : ClosedInRoots R U) :
    ∃ y : BC R, y.val ⊆ U ∧ ∀ x : BC R, x.val ⊆ U → x ≤ y := by
  let J := Finset (RootSpace T)
  let p : Ultrafilter J := Ultrafilter.of atTop
  have e : Exhausts p (stages R) R := standard R
  choose A sub finite contain peak can using fun j : J =>
    a _ (e.1 j) (stage_finite R j)
  have ex : Exhausts p A R :=
    ⟨sub,fun t m => (e.2 t m).mono fun j u => contain j u⟩
  choose w low top using fun j : J => finite_inside (sub j) (finite j) (peak j) (can j) h
  refine ⟨vote ex w,?_,?_⟩
  · intro t m
    obtain ⟨j,u⟩ := (show ∀ᶠ j in p.toFilter, t ∈ (w j).val from m).exists
    exact low j u
  · intro x s t m
    exact (e.2 t (x.2.1 m)).mono fun j u => top j x s ⟨m,u⟩

/-- Existence of a greatest biclosed subset of every closed set
is equivalent to computing arbitrary joins by closing the union. -/
def ExactJoins (R : Set (RootSpace T)) : Prop :=
  ∀ S : Set (BC R), ∃ z : BC R, IsLUB S z ∧
    ∀ W, ClosedInRoots R W → (∀ x ∈ S, x.val ⊆ W) → z.val ⊆ W

theorem Reservoir.exact (a : Reservoir R) : ExactJoins R := by
  intro S
  let U := {t | ∀ W, ClosedInRoots R W → (∀ x ∈ S, x.val ⊆ W) → t ∈ W}
  have c : ClosedInRoots R U := by
    intro x y p q r s hr hs m W h b
    exact h _ _ (p W h b) (q W h b) _ _ hr hs m
  obtain ⟨z,le,top⟩ := a.inside c
  refine ⟨z,⟨?_,?_⟩,fun W h b t m => le m W h b⟩
  · intro x p
    exact top x (fun _ m W _ b => b x p m)
  · intro x p t m
    exact le m _ x.2.2.1 (fun _ b => p b)

theorem ExactJoins.inner (e : ExactJoins R) (h : ClosedInRoots R U) :
    ∃ z : BC R, z.val ⊆ U ∧ ∀ x : BC R, x.val ⊆ U → x ≤ z := by
  obtain ⟨z,m,l⟩ := e {x | x.val ⊆ U}
  exact ⟨z,l _ h (fun _ t => t),fun _ t => m.1 t⟩

theorem ExactJoins.ip (e : ExactJoins R) : IP R := by
  intro x y u v xu yu xv yv
  have h : ClosedInRoots R (u.val ∩ v.val) := fun _ _ a b _ _ c d m =>
    ⟨u.2.2.1 _ _ a.1 b.1 _ _ c d m,v.2.2.1 _ _ a.2 b.2 _ _ c d m⟩
  obtain ⟨z,b,t⟩ := e.inner h
  exact ⟨z,t x (fun _ e => ⟨xu e,xv e⟩),t y (fun _ e => ⟨yu e,yv e⟩),
    fun _ e => (b e).1, fun _ e => (b e).2⟩

end Windows227

end

/-! ### Sweep -/

/-! Sweeping any finite set along an injective real score gives
a gallery, provided all intermediate cuts are biclosed. -/
open OMA.S_arxiv_2502_05875 Relation
open scoped Classical
noncomputable section
namespace Windows227

variable {T : Type} {G K : Set (RootSpace T)}
  {a b : RootSpace T} {x y : BC G}

def GoodSet (G P : Set (RootSpace T)) : Prop :=
  P ⊆ G ∧ ClosedInRoots G P ∧ ClosedInRoots G (G \ P)

theorem sweep (f : G.Finite) (x : BC G) (s : K ⊆ G) (u : RootSpace T → ℝ)
    (inj : Set.InjOn u K)
    (ok : ∀ t : ℝ, GoodSet G (x.val ∪ {v ∈ K | u v ≤ t})) :
    ∃ z : BC G, z.val = x.val ∪ K ∧ PathUp x z := by
  let D (t : ℝ) : BC G := ⟨_,ok t⟩
  let rec move (y : BC G) (r : x ≤ y) (m : y.val ⊆ x.val ∪ K)
      (low : ∀ p ∈ K, p ∈ y.val → p ∉ x.val → ∀ v ∈ K, u v ≤ u p → v ∈ y.val) :
      ∃ z : BC G, z.val = x.val ∪ K ∧ PathUp y z := by
    by_cases h : K ⊆ y.val
    · exact ⟨y,Set.Subset.antisymm m (Set.union_subset r h),.refl⟩
    obtain ⟨a,ma,na⟩ := Set.not_subset.mp h
    obtain ⟨p,⟨pk,pn⟩,minimal⟩ :=
      Set.exists_min_image (K \ y.val) u (f.subset s).sdiff ⟨a,ma,na⟩
    have e : (D (u p)).val = insert p y.val := by
      apply Set.Subset.antisymm
      · rintro v (l|⟨q,b⟩)
        · exact Set.mem_insert_of_mem _ (r l)
        by_cases hv : v ∈ y.val
        · exact Set.mem_insert_of_mem _ hv
        exact Set.mem_insert_iff.mpr (.inl (inj q pk (le_antisymm b (minimal v ⟨q,hv⟩))))
      · apply Set.insert_subset (.inr ⟨pk,le_rfl⟩)
        intro v hv
        by_cases b : v ∈ x.val
        · exact .inl b
        have q := (m hv).resolve_left b
        exact .inr ⟨q,(lt_of_not_ge (fun t => pn (low v q hv b p pk t))).le⟩
    have step : Flip y (D (u p)) := ⟨p,pn,e⟩
    obtain ⟨z,t,q⟩ := move (D (u p)) (le_trans r step.strict.le)
      (by rw [e]; exact Set.insert_subset (.inr pk) m)
      (fun _ _ hp hn _ mk b => .inr ⟨mk,le_trans b ((hp.resolve_left hn).2)⟩)
    exact ⟨z,t,.head step q⟩
  termination_by G.ncard - y.val.ncard
  decreasing_by exact descent f step
  exact move x le_rfl Set.subset_union_left (fun _ _ b n => (n b).elim)

def arm (G : Set (RootSpace T)) (a b : RootSpace T) (t : ℝ) : Set (RootSpace T) :=
  insert a {v ∈ arc G a b | pos a b v ≤ t}

def Polygon (G : Set (RootSpace T)) : Prop :=
  ∀ x : BC G, Reach x → ∀ a b : RootSpace T, a ∉ x.val → b ∉ x.val →
    GoodSet G (insert a x.val) → GoodSet G (insert b x.val) →
    ∀ t : ℝ, GoodSet G (x.val ∪ arm G a b t)

theorem over_arc (f : G.Finite) (r : Reduced G) (poly : Polygon G) (m : Reach x)
    (u : a ∉ x.val) (v : b ∉ x.val) (d : y.val = insert a x.val)
    (t : GoodSet G (insert b x.val)) :
    ∃ z : BC G, z.val = x.val ∪ arc G a b ∧ PathUp y z := by
  have h : GoodSet G (insert a x.val) := by rw [← d]; exact y.2
  have ok (l : ℝ) : GoodSet G (y.val ∪ {w ∈ arc G a b | pos a b w ≤ l}) := by
    rw [d,Set.insert_union,← Set.union_insert]
    exact poly x m a b u v h t l
  obtain ⟨z,e,j⟩ := sweep f y arc_sub (pos a b) (fun _ p _ q eq => pos_inj r p q eq) ok
  have ma : a ∈ G := h.1 (Set.mem_insert _ _)
  rw [d,Set.insert_union,Set.insert_eq_of_mem
    (Set.mem_union_right x.val (mem_left ma b))] at e
  exact ⟨z,e,j⟩

theorem Polygon.confluent (p : Polygon G) (f : G.Finite) (r : Reduced G) : Confluent G := by
  rintro U _ c x y z h ⟨a,m,u⟩ ⟨b,n,v⟩ sub lo
  have o : GoodSet G (insert a x.val) := by rw [← u]; exact y.2
  have t : GoodSet G (insert b x.val) := by rw [← v]; exact z.2
  obtain ⟨y',e,l⟩ := over_arc f r p h m n u t
  obtain ⟨z',j,d⟩ := over_arc f r p h n m v o
  rw [u] at sub
  rw [v] at lo
  have eq : z' = y' := Subtype.ext (by rw [e,j,arc_comm G b a])
  refine ⟨y',?_,l,eq ▸ d⟩
  rw [e]
  exact Set.union_subset (fun _ v => sub (Set.mem_insert_of_mem _ v))
    (arc_below c (sub (Set.mem_insert _ _)) (lo (Set.mem_insert _ _)))

end Windows227

end

/-! ### Slope -/

open OMA.S_arxiv_2502_05875 Relation
open scoped Classical
noncomputable section
namespace Windows227
variable {T : Type} {G K : Set (RootSpace T)}
theorem sweepBy {A : Type} [LinearOrder A] (f : G.Finite) (x : BC G) (s : K ⊆ G) (u : RootSpace T → A)
    (inj : Set.InjOn u K)
    (ok : ∀ t : A, GoodSet G (x.val ∪ {v ∈ K | u v ≤ t})) :
    ∃ z : BC G, z.val = x.val ∪ K ∧ PathUp x z := by
  let D (t : A) : BC G := ⟨_,ok t⟩
  let rec move (y : BC G) (r : x ≤ y) (m : y.val ⊆ x.val ∪ K)
      (low : ∀ p ∈ K, p ∈ y.val → p ∉ x.val → ∀ v ∈ K, u v ≤ u p → v ∈ y.val) :
      ∃ z : BC G, z.val = x.val ∪ K ∧ PathUp y z := by
    by_cases h : K ⊆ y.val
    · exact ⟨y,Set.Subset.antisymm m (Set.union_subset r h),.refl⟩
    obtain ⟨a,ma,na⟩ := Set.not_subset.mp h
    obtain ⟨p,⟨pk,pn⟩,minimal⟩ :=
      Set.exists_min_image (K \ y.val) u (f.subset s).sdiff ⟨a,ma,na⟩
    have e : (D (u p)).val = insert p y.val := by
      apply Set.Subset.antisymm
      · rintro v (l|⟨q,b⟩)
        · exact Set.mem_insert_of_mem _ (r l)
        by_cases hv : v ∈ y.val
        · exact Set.mem_insert_of_mem _ hv
        exact Set.mem_insert_iff.mpr (.inl (inj q pk (le_antisymm b (minimal v ⟨q,hv⟩))))
      · apply Set.insert_subset (.inr ⟨pk,le_rfl⟩)
        intro v hv
        by_cases b : v ∈ x.val
        · exact .inl b
        have q := (m hv).resolve_left b
        exact .inr ⟨q,(lt_of_not_ge (fun t => pn (low v q hv b p pk t))).le⟩
    have step : Flip y (D (u p)) := ⟨p,pn,e⟩
    obtain ⟨z,t,q⟩ := move (D (u p)) (le_trans r step.strict.le)
      (by rw [e]; exact Set.insert_subset (.inr pk) m)
      (fun _ _ hp hn _ mk b => .inr ⟨mk,le_trans b ((hp.resolve_left hn).2)⟩)
    exact ⟨z,t,.head step q⟩
  termination_by G.ncard - y.val.ncard
  decreasing_by exact descent f step
  exact move x le_rfl Set.subset_union_left (fun _ _ b n => (n b).elim)

abbrev Form (T : Type) := RootSpace T →ₗ[ℝ] ℝ

theorem generic (f : G.Finite) (r : Reduced G)
    (w : Form T) (h : ∀ a ∈ G, 0 < w a) :
    ∃ d : Form T, Set.InjOn (fun a => d a / w a) G := by
  let : Finite (↥G.offDiag) := Set.finite_coe_iff.mpr f.offDiag
  let v : ↥G.offDiag → RootSpace T := fun p => w p.val.2 • p.val.1 - w p.val.1 • p.val.2
  have vn (p) : v p ≠ 0 := by
    obtain ⟨⟨a,b⟩,ma,mb,e⟩ := p
    have x := h _ ma
    have y := h _ mb
    change w b • a - w a • b ≠ 0
    intro g
    apply e
    apply r.2 a ma b mb (w a / w b) (div_pos x y)
    calc
      a = (w b)⁻¹ • (w b • a) := (inv_smul_smul₀ y.ne' a).symm
      _ = (w a / w b) • b := by rw [sub_eq_zero.mp g,smul_smul,div_eq_inv_mul]
  obtain ⟨d,u⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) v vn
  refine ⟨d,?_⟩
  intro a ma b mb eq
  by_contra n
  apply u ⟨(a,b),ma,mb,n⟩
  change d (w b • a - w a • b) = 0
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_eq_zero,mul_comm (w b),mul_comm (w a)]
  exact (div_eq_div_iff (h a ma).ne' (h b mb).ne').mp eq

def lePair (a b : ℝ) : Prop := a < 0 ∨ (a = 0 ∧ b ≤ 0)

theorem weighted_pair {a b c d s t : ℝ} (p : lePair a b) (q : lePair c d)
    (u : 0 ≤ s) (v : 0 ≤ t) : lePair (s*a+t*c) (s*b+t*d) := by
  have l : s*a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos u (p.elim le_of_lt (fun x => x.1.le))
  have k : t*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos v (q.elim le_of_lt (fun x => x.1.le))
  rcases l.eq_or_lt with e|e
  case inr => exact .inl (add_neg_of_neg_of_nonpos e k)
  rcases k.eq_or_lt with g|g
  case inr => exact .inl (add_neg_of_nonpos_of_neg l g)
  refine .inr ⟨by rw [e,g,add_zero],add_nonpos ?_ ?_⟩
  · rcases mul_eq_zero.mp e with m|m
    · simp [m]
    exact mul_nonpos_of_nonneg_of_nonpos u ((p.resolve_left (not_lt.mpr m.ge)).2)
  · rcases mul_eq_zero.mp g with m|m
    · simp [m]
    exact mul_nonpos_of_nonneg_of_nonpos v ((q.resolve_left (not_lt.mpr m.ge)).2)

theorem strict_pair {a b c d s t : ℝ} (p : ¬ lePair a b) (q : ¬ lePair c d)
    (u : 0 ≤ s) (v : 0 ≤ t) (nz : 0 < s ∨ 0 < t) :
    ¬ lePair (s*a+t*c) (s*b+t*d) := by
  have x : 0 ≤ a := le_of_not_gt (fun e => p (.inl e))
  have y : 0 ≤ c := le_of_not_gt (fun e => q (.inl e))
  have l := mul_nonneg u x
  have k := mul_nonneg v y
  rintro (e|⟨e,z⟩)
  · exact e.not_ge (add_nonneg l k)
  have f : ∀ {i a b : ℝ}, 0 < i → i*a = 0 → ¬lePair a b → 0 < i*b := by
    intro i a b ip m hb
    exact mul_pos ip (lt_of_not_ge (fun no => hb (.inr ⟨(mul_eq_zero.mp m).resolve_left ip.ne',no⟩)))
  have o : s*a = 0 := by linarith
  have r : t*c = 0 := by linarith
  rcases u.eq_or_lt with rfl|a
  · have ip : 0 < t := nz.resolve_left (lt_irrefl _)
    simp only [zero_mul,zero_add] at z
    exact (f ip r q).not_ge z
  rcases v.eq_or_lt with rfl|b
  · simp only [zero_mul,add_zero] at z
    exact (f a o p).not_ge z
  exact (add_pos (f a o p) (f b r q)).not_ge z

end Windows227

end

/-! ### Sections -/

/-! A polygon can be checked in sections through three roots.
The sections must contain every ambient root in each of their pair spans.
No assumption on the rank of the whole graph is used. -/
open OMA.S_arxiv_2502_05875 Relation
open scoped Classical
noncomputable section
namespace Windows227

variable {T : Type} {G K : Set (RootSpace T)}
  {a b c : RootSpace T} {x y : BC G}

def Full (G K : Set (RootSpace T)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, ∀ s t : ℝ, s • u + t • v ∈ G → s • u + t • v ∈ K

def Three (G : Set (RootSpace T)) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, ∃ K ⊆ G,
    a ∈ K ∧ b ∈ K ∧ c ∈ K ∧ Full G K ∧ Polygon K

theorem reach_cut (s : K ⊆ G) (r : Reach x) : Reach (cut x s) := by
  unfold Reach PathUp at r ⊢
  induction r with
  | refl =>
    have e : cut (base G) s = base K := Subtype.ext (Set.empty_inter _)
    rw [e]
  | @tail x y _ u ih =>
    obtain ⟨p,h,e⟩ := u
    by_cases m : p ∈ K
    · refine ih.tail ⟨p,fun b => h b.1,?_⟩
      change y.val ∩ K = insert p (x.val ∩ K)
      rw [e]
      ext z
      simp only [Set.mem_inter_iff,Set.mem_insert_iff]
      grind
    · have eq : cut y s = cut x s := by
        apply Subtype.ext
        change y.val ∩ K = x.val ∩ K
        rw [e]
        ext z
        simp only [Set.mem_inter_iff,Set.mem_insert_iff]
        grind
      rw [eq]
      exact ih

theorem cut_add (s : K ⊆ G) (m : a ∈ K) (p : GoodSet G (insert a x.val)) :
    GoodSet K (insert a (cut x s).val) := by
  have t := (cut (⟨_,p⟩ : BC G) s).2
  have e : insert a x.val ∩ K = insert a (x.val ∩ K) := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_insert_iff]
    grind
  change GoodSet K (insert a x.val ∩ K) at t
  rwa [e] at t

theorem Full.arm_mem (h : Full G K) (m : a ∈ K) (n : b ∈ K) (t : ℝ) :
    arm G a b t ⊆ K := by
  rintro u (rfl | ⟨⟨p,l,_,q,_,e⟩,_⟩)
  · exact m
  rw [ray,smul_add,smul_smul,smul_smul] at e
  rw [e] at p ⊢
  exact h _ m _ n _ _ p

theorem Full.solve (h : Full G K) (x : a ∈ K) (y : b ∈ G) {s t : ℝ}
    (nt : t ≠ 0) (z : s • a + t • b ∈ K) : b ∈ K := by
  have e : (-(t⁻¹*s)) • a + t⁻¹ • (s • a + t • b) = b := by
    rw [smul_add,smul_smul,smul_smul,inv_mul_cancel₀ nt,one_smul,
      ← add_assoc,← add_smul,neg_add_cancel,zero_smul,zero_add]
  exact e ▸ h _ x _ z (-(t⁻¹*s)) (t⁻¹) (e.symm ▸ y)

theorem slice_patch (s : K ⊆ G) (p : Polygon K) (m : a ∈ K) (n : b ∈ K) (r : Reach x)
    (u : a ∉ x.val) (v : b ∉ x.val) (d : GoodSet G (insert a x.val))
    (e : GoodSet G (insert b x.val)) (t : ℝ) :
    GoodSet K ((x.val ∪ arm G a b t) ∩ K) := by
  have h := p _ (reach_cut s r) a b (fun w => u w.1) (fun w => v w.1)
    (cut_add s m d) (cut_add s n e) t
  have eq : arm G a b t ∩ K = arm K a b t := by
    ext z
    simp only [Set.mem_inter_iff,arm,arc,Set.mem_insert_iff,Set.mem_ofPred_eq]
    have l : z ∈ K → z ∈ G := fun a => s a
    grind
  rw [Set.union_inter_distrib_right,eq]
  exact h

end Windows227

end

/-! ### Slices -/

/-! A local test for changing a prescribed patch and the resulting
arbitrary-join criterion. The set K may depend on the outside root. -/
open OMA.S_arxiv_2502_05875 Relation
open scoped Classical
noncomputable section
namespace Windows227

variable {T : Type} {G D R : Set (RootSpace T)}
  {x : BC G}

theorem patch (s : D ⊆ G) (l : ∀ a ∈ G, ∃ K ⊆ G, D ⊆ K ∧ a ∈ K ∧ Full G K ∧
    GoodSet K ((x.val ∪ D) ∩ K)) : GoodSet G (x.val ∪ D) := by
  refine ⟨Set.union_subset x.2.1 s,?_,?_⟩
  · intro a b m n p q hp hq t
    have ag := (Set.union_subset x.2.1 s) m
    have bg := (Set.union_subset x.2.1 s) n
    have local_pair : ∃ K, a ∈ K ∧ b ∈ K ∧ Full G K ∧ GoodSet K ((x.val ∪ D) ∩ K) ∨
        p • a + q • b ∈ x.val := by
      rcases m with i|i
      · rcases n with j|j
        · exact ⟨G, .inr (x.2.2.1 _ _ i j _ _ hp hq t)⟩
        obtain ⟨k,_,sub,y,r,d⟩ := l a ag
        exact ⟨k,.inl ⟨y,sub j,r,d⟩⟩
      obtain ⟨k,_,sub,y,r,d⟩ := l b bg
      exact ⟨k,.inl ⟨sub i,y,r,d⟩⟩
    obtain ⟨k,⟨a',b',r,d⟩|u⟩ := local_pair
    · exact (d.2.1 _ _ ⟨m,a'⟩ ⟨n,b'⟩ p q hp hq (r a a' b b' p q t)).1
    exact .inl u
  · rintro a b ⟨ag,an⟩ ⟨bg,bn⟩ p q hp hq t
    refine ⟨t,?_⟩
    rintro (m|m)
    · exact (x.2.2.2 _ _ ⟨ag,fun u => an (.inl u)⟩ ⟨bg,fun v => bn (.inl v)⟩
        p q hp hq t).2 m
    obtain ⟨k,_,sub,u,r,d⟩ := l a ag
    have z := sub m
    by_cases q0 : q = 0
    · have co := d.2.2 a a ⟨u,fun w => an w.1⟩ ⟨u,fun w => an w.1⟩
        p q hp hq (by simpa only [q0,zero_smul,add_zero] using z)
      have t' : p • a + q • b ∉ (x.val ∪ D) ∩ k := by
        simpa only [q0,zero_smul,add_zero] using co.2
      exact t' ⟨.inr m,z⟩
    exact (d.2.2 _ _ ⟨u,fun w => an w.1⟩
      ⟨r.solve u bg q0 z,fun w => bn w.1⟩ p q hp hq z).2 ⟨.inr m,z⟩

theorem Three.polygon (h : Three G) : Polygon G := by
  intro x r a b na nb p q t
  have am := p.1 (Set.mem_insert _ _)
  have bm := q.1 (Set.mem_insert _ _)
  apply patch
  · rintro _ (rfl|⟨m,_⟩)
    · exact am
    exact m.1
  intro c mc
  obtain ⟨K,s,u,v,w,f,l⟩ := h a am b bm c mc
  exact ⟨K,s,f.arm_mem u v t,w,f,slice_patch s l u v r na nb p q t⟩

theorem slices_suffice (h : ∀ K ⊆ R, K.Finite → ∃ G ⊆ R, G.Finite ∧ K ⊆ G ∧
      Reduced G ∧ Three G ∧ ∀ x : BC R, Available K G x) :
    ExactJoins R ∧ IP R := by
  have a : Reservoir R := by
    intro K s k
    obtain ⟨G,t,f,b,r,p,u⟩ := h K s k
    exact ⟨G,t,f,b,p.polygon.confluent f r,u⟩
  exact ⟨a.exact,a.exact.ip⟩

end Windows227

end

/-! ### Solar -/

/-! A finite sweep of a strict linear cut. The second coordinate
breaks all ties without requiring any strict perturbation of a form. -/
open OMA.S_arxiv_2502_05875 Relation
open scoped Classical
noncomputable section
namespace Windows227

variable {T : Type} {G K R : Set (RootSpace T)}

theorem pair_good (r : Reduced G) (f g : Form T) :
    GoodSet G {x ∈ G | lePair (f x) (g x)} := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro a b ha hb s t u v h
    refine ⟨h,?_⟩
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul]
    exact weighted_pair ha.2 hb.2 u v
  · intro a b ha hb s t u v h
    have nz : 0 < s ∨ 0 < t := by
      by_contra! h'
      rw [le_antisymm h'.1 u,le_antisymm h'.2 v,zero_smul,zero_smul,zero_add] at h
      exact r.1 h
    refine ⟨h,fun hx => ?_⟩
    have jq := hx.2
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_add,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul] at jq
    exact strict_pair (fun z => ha.2 ⟨ha.1,z⟩) (fun z => hb.2 ⟨hb.1,z⟩) u v nz jq

theorem positive_good (r : Reduced G) (f : Form T) :
    GoodSet G {x ∈ G | 0 < f x} := by
  obtain ⟨s,u,v⟩ := pair_good r f 0
  have eq : {x ∈ G | 0 < f x} = G \ {x ∈ G | lePair (f x) ((0 : Form T) x)} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_sdiff,LinearMap.zero_apply,lePair]
    grind
  rw [eq]
  exact ⟨Set.sdiff_subset,v,by rwa [Set.sdiff_sdiff_cancel_left s]⟩

theorem sunlight (f : G.Finite) (r : Reduced G) (w : Form T) (h : ∀ a ∈ G, 0 < w a)
    (l : Form T) :
    ∃ y : BC G, Reach y ∧ y.val = {a ∈ G | 0 < l a} := by
  obtain ⟨d,j⟩ := generic f r w h
  let X := {a ∈ G | 0 < l a}
  let u := fun a => toLex (-l a / w a, d a / w a)
  have ij : Set.InjOn u X :=
    fun _ ma _ mb eq => j ma.1 mb.1 (congrArg (fun z : Lex (ℝ × ℝ) => (ofLex z).2) eq)
  have ok (t : Lex (ℝ × ℝ)) : GoodSet G ((base G).val ∪ {v ∈ X | u v ≤ t}) := by
    change GoodSet G (∅ ∪ _)
    rw [Set.empty_union]
    by_cases q : 0 ≤ (ofLex t).1
    · have eq : {v ∈ X | u v ≤ t} = X := by
        ext a
        refine ⟨fun m => m.1,fun m => ⟨m,?_⟩⟩
        apply Prod.Lex.le_iff.mpr
        exact .inl (lt_of_lt_of_le (div_neg_of_neg_of_pos (neg_neg_of_pos m.2) (h _ m.1)) q)
      rw [eq]
      exact positive_good r l
    have e : {a ∈ X | u a ≤ t} =
        {a ∈ G | lePair ((-l - (ofLex t).1 • w) a) ((d - (ofLex t).2 • w) a)} := by
      ext a
      by_cases m : a ∈ G
      · have p := h _ m
        have k := mul_neg_of_neg_of_pos (lt_of_not_ge q) p
        simp only [X,u,Set.mem_ofPred_eq,m,true_and,Prod.Lex.le_iff,ofLex_toLex,
          div_lt_iff₀ p,div_eq_iff p.ne',div_le_iff₀ p,lePair,LinearMap.sub_apply,
          LinearMap.neg_apply,LinearMap.smul_apply,smul_eq_mul,sub_neg,sub_eq_zero,sub_nonpos]
        grind
      simp [X,m]
    rw [e]
    exact pair_good r _ _
  obtain ⟨y,e,b⟩ := sweepBy f (base G) (fun _ m => m.1 : X ⊆ G) u ij ok
  exact ⟨y,b,by simpa only [base,Set.empty_union] using e⟩

theorem sunshine (p : ∀ K ⊆ R, K.Finite → ∃ G ⊆ R, G.Finite ∧ K ⊆ G ∧
      Reduced G ∧ Three G ∧ (∃ w : Form T, ∀ b ∈ G, 0 < w b) ∧
      ∀ x : BC R, ∀ a ∈ x.val ∩ K, ∃ l : Form T, 0 < l a ∧ ∀ b ∈ G \ x.val, l b ≤ 0) :
    ExactJoins R ∧ IP R := by
  apply slices_suffice
  intro K s k
  obtain ⟨G,t,f,b,r,q,⟨w,h⟩,hp⟩ := p K s k
  refine ⟨G,t,f,b,r,q,?_⟩
  intro x a m
  obtain ⟨l,u,v⟩ := hp x a m
  obtain ⟨y,z,e⟩ := sunlight f r w h l
  refine ⟨y,z,?_⟩
  rw [e]
  exact ⟨⟨b m.2,u⟩,fun d hd => by_contra fun o => hd.2.not_ge (v d ⟨hd.1,o⟩)⟩

end Windows227

end

/-! ### Word -/

/-! A finite alternative for integral vectors, by eliminating one
coordinate at a time. A dependence is a list of the original vectors.
The list is allowed to contain repeated entries. -/
open scoped Classical
noncomputable section
namespace Mosaic228

abbrev V (I : Type) := I →₀ ℝ
abbrev Lin (I : Type) := V I →ₗ[ℝ] ℝ
variable {I : Type} {F D : Set (V I)} {a b : V I}

def Whole (a : V I) : Prop := ∀ i, ∃ z : ℤ, a i = z

def WeakCut (F : Set (V I)) : Prop :=
  ∃ l : Lin I, (∀ v ∈ F, 0 ≤ l v) ∧ ∃ v ∈ F, 0 < l v

def Opp (F : Set (V I)) (a : V I) : Prop :=
  ∃ l : List (V I), (∀ b ∈ l, b ∈ F) ∧ a + l.sum = 0

def Word (F : Set (V I)) (a : V I) : Prop :=
  ∃ l : List (V I), (∀ b ∈ l, b ∈ F) ∧ l.sum = a

def Hit (F : Set (V I)) (a b : V I) : Prop :=
  ∃ l : List (V I), (∀ u ∈ l, u ∈ F) ∧ l.sum = b ∧ a ∈ l

theorem unit_word (m : a ∈ F) : Word F a :=
  ⟨[a],by simpa using m,by simp⟩

theorem Word.whole (l : Word F a) (h : ∀ b ∈ F, Whole b) : Whole a := by
  obtain ⟨v,p,rfl⟩ := l
  intro i
  induction v with
  | nil => exact ⟨0,by simp⟩
  | cons u v ih =>
    obtain ⟨t,g⟩ := h u (p u (List.mem_cons_self ..)) i
    obtain ⟨s,j⟩ := ih (fun a m => p a (List.mem_cons_of_mem u m))
    exact ⟨t+s,by simp only [List.sum_cons,Finsupp.add_apply,g,j,Int.cast_add]⟩

theorem rep {i : I} (m : a ∈ F) (p : 0 < b i) (h : Whole b) :
    ∃ l : List (V I), (∀ u ∈ l, u ∈ F) ∧ l.sum = b i • a ∧ a ∈ l := by
  obtain ⟨z,e⟩ := h i
  have t : 0 < z := by exact_mod_cast e ▸ p
  have q : (z.toNat : ℝ) = b i := by
    rw [e,← Int.cast_natCast,Int.toNat_of_nonneg t.le]
  refine ⟨List.replicate z.toNat a,?_,?_,List.mem_replicate.mpr ⟨by omega,rfl⟩⟩
  · intro u hm
    rwa [(List.mem_replicate.mp hm).2]
  · rw [List.sum_replicate,← Nat.cast_smul_eq_nsmul ℝ,q]

def cancel (i : I) (a b : V I) : V I := (-b i) • a + (a i) • b

theorem cancel_word (i : I) (u : a ∈ F) (v : b ∈ F) (x : 0 < a i) (y : b i < 0)
    (h : ∀ d ∈ F, Whole d) : Hit F a (cancel i a b) ∧ Hit F b (cancel i a b) := by
  have n : Whole (-b) := by
    intro j
    obtain ⟨z,e⟩ := h _ v j
    exact ⟨-z,by rw [Finsupp.neg_apply,e,Int.cast_neg]⟩
  obtain ⟨p,hp,e,s⟩ := rep (i := i) u (by simpa using y : 0 < (-b) i) n
  obtain ⟨q,hq,g,t⟩ := rep (i := i) v x (h _ u)
  have f : ∀ w ∈ p ++ q, w ∈ F := fun w m => (List.mem_append.mp m).elim (hp w) (hq w)
  have d : (p ++ q).sum = cancel i a b := by
    rw [List.sum_append,e,g,Finsupp.neg_apply,cancel]
  exact ⟨⟨_,f,d,List.mem_append.mpr (.inl s)⟩,⟨_,f,d,List.mem_append.mpr (.inr t)⟩⟩

theorem words_flatten (d : ∀ v ∈ D, Word F v) (l : List (V I)) (s : ∀ a ∈ l, a ∈ D) :
    Word F l.sum := by
  induction l with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons a l ih =>
    obtain ⟨p,hp,e⟩ := d a (s a (by simp))
    obtain ⟨q,hq,t⟩ := ih (fun u m => s u (List.mem_cons_of_mem a m))
    exact ⟨p ++ q,fun u m => (List.mem_append.mp m).elim (hp u) (hq u),
      by rw [List.sum_append,e,t,List.sum_cons]⟩

theorem lift_opp (d : ∀ v ∈ D, Word F v) (h : Hit F a b) (p : Opp D b) : Opp F a := by
  obtain ⟨l,s,r⟩ := p
  obtain ⟨q,hq,t⟩ := words_flatten d l s
  obtain ⟨v,w,e,m⟩ := h
  obtain ⟨j,k,rfl⟩ := List.mem_iff_append.mp m
  have a1 : ∀ z ∈ j, z ∈ F := fun z g => w _ (List.mem_append.mpr (.inl g))
  have a2 : ∀ z ∈ k, z ∈ F := fun z g =>
    w _ (List.mem_append.mpr (.inr (List.mem_cons_of_mem a g)))
  refine ⟨j ++ k ++ q,?_,?_⟩
  · intro z g
    rcases List.mem_append.mp g with f|f
    · exact (List.mem_append.mp f).elim (a1 z) (a2 z)
    exact hq z f
  · rw [List.sum_append,List.sum_append,t]
    rw [← e,List.sum_append,List.sum_cons] at r
    rw [← r]
    abel

end Mosaic228

end

/-! ### Trim -/

/-! Eliminating one integral coordinate. The real coefficients of
arbitrary tests are retained. The rows themselves stay integral. -/
open scoped Classical
noncomputable section
namespace Mosaic228
variable {I : Type} {F : Set (V I)} {a b : V I} {i : I}

def trim (i : I) (F : Set (V I)) :=
  {u ∈ F | u i = 0} ∪ Set.image2 (cancel i) {u ∈ F | 0 < u i} {u ∈ F | u i < 0}

theorem trim_fin (i : I) (f : F.Finite) : (trim i F).Finite :=
  (f.subset (Set.sep_subset _ _)).union (Set.Finite.image2 _
    (f.subset (Set.sep_subset _ _)) (f.subset (Set.sep_subset _ _)))

theorem trim_word (s : ∀ a ∈ F, Whole a) (a : V I) (m : a ∈ trim i F) : Word F a := by
  rcases m with h|h
  · exact unit_word h.1
  obtain ⟨x,⟨u,l⟩,y,⟨v,k⟩,rfl⟩ := Set.mem_image2.mp h
  obtain ⟨p,hp,e,_⟩ := (cancel_word i u v l k s).1
  exact ⟨p,hp,e⟩

theorem trim_zero (a : V I) (m : a ∈ trim i F) : a i = 0 := by
  rcases m with h|h
  · exact h.2
  obtain ⟨x,_,y,_,rfl⟩ := Set.mem_image2.mp h
  simp only [cancel,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  ring

theorem trims (x : a ∈ F) (y : b ∈ F) (l : 0 < a i) (k : b i < 0) :
    cancel i a b ∈ trim i F :=
  .inr (Set.mem_image2.mpr ⟨a,⟨x,l⟩,b,⟨y,k⟩,rfl⟩)

def Two (F : Set (V I)) (i : I) : Prop :=
  (∃ x ∈ F, 0 < x i) ∧ (∃ x ∈ F, x i < 0)

theorem signs (h : ¬WeakCut F) (i : I) : Two F i ∨ (∀ a ∈ F, a i = 0) := by
  by_cases u : ∃ a ∈ F, 0 < a i
  · left
    refine ⟨u,?_⟩
    by_contra v
    exact h ⟨Finsupp.lapply i,fun a m => le_of_not_gt (fun e => v ⟨a,m,e⟩),u⟩
  right
  intro a m
  have t : a i ≤ 0 := le_of_not_gt (fun e => u ⟨a,m,e⟩)
  apply le_antisymm t
  by_contra! p
  apply h
  refine ⟨-Finsupp.lapply i,?_,a,m,neg_pos.mpr p⟩
  intro b n
  exact neg_nonneg.mpr (le_of_not_gt (fun e => u ⟨b,n,e⟩))

theorem flat (h : ¬WeakCut F) (l : Lin I) (s : ∀ u ∈ F, 0 ≤ l u)
    (u : V I) (m : u ∈ F) : l u = 0 :=
  (s u m).eq_or_lt.elim Eq.symm (fun p => (h ⟨l,s,u,m,p⟩).elim)

theorem lifted (f : F.Finite) (t : Two F i) (l : Lin I) (s : ∀ a ∈ trim i F, 0 ≤ l a) :
    ∃ c : ℝ, ∀ b ∈ F, 0 ≤ l b + c * b i := by
  obtain ⟨p,⟨u,j⟩,ext⟩ := Set.exists_max_image {x ∈ F | 0 < x i} (fun x => -l x / x i)
    (f.subset (Set.sep_subset _ _)) t.1
  refine ⟨-l p / p i,?_⟩
  intro b m
  rcases lt_trichotomy (b i) 0 with k|k|k
  · have g := s _ (trims u m j k)
    rw [cancel,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
    apply nonneg_of_mul_nonneg_left _ j
    rw [add_mul,mul_right_comm (-l p / p i), div_mul_cancel₀ _ j.ne']
    linarith
  · rw [k,mul_zero,add_zero]
    exact s b (.inl ⟨m,k⟩)
  · have g := (div_le_iff₀ k).mp (ext b ⟨m,k⟩)
    linarith

theorem no_separator (f : F.Finite) (h : ¬WeakCut F) (t : Two F i) :
    ¬WeakCut (trim i F) := by
  rintro ⟨l,s,a,m,u⟩
  obtain ⟨c,p⟩ := lifted f t l s
  have q (b) (j : b ∈ F) : l b + c * b i = 0 :=
    flat h (l+c • Finsupp.lapply i) p b j
  rcases m with v|v
  · have e := q a v.1
    rw [v.2,mul_zero,add_zero] at e
    exact u.ne' e
  obtain ⟨x,⟨mx,_⟩,y,⟨my,_⟩,rfl⟩ := Set.mem_image2.mp v
  have a1 := eq_neg_of_add_eq_zero_left (q x mx)
  have a2 := eq_neg_of_add_eq_zero_left (q y my)
  apply u.ne'
  rw [cancel,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,a1,a2]
  ring

end Mosaic228

end

/-! ### Alt -/

/-! The integral form of the alternative uses no finite-rank
hypothesis beyond the finite union of the supports of the rows. -/
open scoped Classical
noncomputable section
namespace Mosaic228
variable {I : Type} {F : Set (V I)} {a : V I} {i : I}

theorem back (t : Two F i) (h : ∀ a ∈ F, Whole a)
    (ih : ∀ b ∈ trim i F, Opp (trim i F) b) (m : a ∈ F) : Opp F a := by
  rcases lt_trichotomy (a i) 0 with k|k|k
  · obtain ⟨x,n,s⟩ := t.1
    exact lift_opp (trim_word h) (cancel_word i n m s k h).2 (ih _ (trims n m s k))
  · have u : Hit F a a := ⟨[a],by simpa using m,by simp,by simp⟩
    exact lift_opp (trim_word h) u (ih _ (.inl ⟨m,k⟩))
  · obtain ⟨x,n,s⟩ := t.2
    exact lift_opp (trim_word h) (cancel_word i m n k s h).1 (ih _ (trims m n k s))

theorem eliminate (J : Finset I) (f : F.Finite) (h : ∀ a ∈ F, Whole a)
    (d : ∀ a ∈ F, ∀ j ∉ J, a j = 0) (p : ¬WeakCut F) :
    ∀ a ∈ F, Opp F a := by
  induction J using Finset.induction_on generalizing F with
  | empty =>
    intro a m
    have e : a = 0 := by
      ext j
      exact d a m j (Finset.notMem_empty j)
    exact ⟨[],by simp,by simp [e]⟩
  | @insert j J n ih =>
    have no (u : V I) (um : u ∈ F) (k) (nk : k ∉ J) (ne : k ≠ j) : u k = 0 :=
      d u um k (fun v => (Finset.mem_insert.mp v).elim ne nk)
    rcases signs p j with t|t
    · have dd : ∀ u ∈ trim j F, ∀ k ∉ J, u k = 0 := by
        intro u um k nk
        by_cases e : k = j
        · rw [e]
          exact trim_zero u um
        rcases um with m|m
        · exact no u m.1 k nk e
        obtain ⟨x,⟨xm,_⟩,y,⟨ym,_⟩,rfl⟩ := Set.mem_image2.mp m
        simp [cancel,no x xm k nk e,no y ym k nk e]
      have g := ih (trim_fin j f) (fun u m => (trim_word h u m).whole h) dd
        (no_separator f p t)
      exact fun _ m => back t h g m
    apply ih f h _ p
    intro u m k nk
    by_cases e : k = j
    · exact e.symm ▸ t u m
    exact no u m k nk e

theorem integral_alternative (f : F.Finite) (h : ∀ a ∈ F, Whole a) :
    WeakCut F ∨ ∀ a ∈ F, Opp F a := by
  by_cases q : WeakCut F
  · exact .inl q
  right
  refine eliminate (f.toFinset.biUnion Finsupp.support) f h ?_ q
  intro u m j n
  exact Finsupp.notMem_support_iff.mp
    (fun p => n (Finset.mem_biUnion.mpr ⟨u,f.mem_toFinset.mpr m,p⟩))

theorem exclusive (p : WeakCut F) (q : ∀ a ∈ F, Opp F a) : False := by
  obtain ⟨l,h,u,m,t⟩ := p
  obtain ⟨w,s,e⟩ := q u m
  have n : 0 ≤ l w.sum := by
    clear e
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [List.sum_cons,map_add]
      exact add_nonneg (h _ (s _ (List.mem_cons_self ..))) (ih (fun _ x => s _ (List.mem_cons_of_mem _ x)))
  have g : 0 < l (u + w.sum) := by rw [map_add]; exact add_pos_of_pos_of_nonneg t n
  rw [e,map_zero] at g
  exact lt_irrefl _ g

theorem alt_iff (f : F.Finite) (h : ∀ a ∈ F, Whole a) :
    WeakCut F ↔ ∃ a ∈ F, ¬ Opp F a := by
  constructor
  · intro p
    by_contra! n
    exact exclusive p n
  · rintro ⟨a,m,n⟩
    exact (integral_alternative f h).resolve_right (fun k => n (k a m))

end Mosaic228

end

/-! ### Rise -/

/-! Lifting positive galleries with a fixed set of roots already selected. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

variable {I : Type} {G K P C X : Set (V I)}

def raised (ok : ∀ x : BC K, GoodSet G (P ∪ x.val)) (x : BC K) : BC G :=
  ⟨_,ok x⟩

theorem raised_path (d : ∀ a ∈ K, a ∉ P) (ok : ∀ x : BC K, GoodSet G (P ∪ x.val))
    {x y : BC K} (p : PathUp x y) : PathUp (raised ok x) (raised ok y) := by
  induction p with
  | refl => exact .refl
  | @tail x y _ q ih =>
    obtain ⟨a,n,e⟩ := q
    have m : a ∈ K := y.2.1 (e.symm ▸ Set.mem_insert _ _)
    refine ih.tail ⟨a,fun u => u.elim (d a m) n,?_⟩
    change P ∪ y.val = insert a (P ∪ x.val)
    rw [e]
    ext
    simp only [Set.mem_union,Set.mem_insert_iff]
    tauto

theorem raised_reach (d : ∀ a ∈ K, a ∉ P) (ok : ∀ x : BC K, GoodSet G (P ∪ x.val))
    {x : BC K} (u : Reach x) {y : BC G} (t : Reach y) (e : y.val = P) :
    ∃ z : BC G, Reach z ∧ z.val = P ∪ x.val := by
  have b : y = raised ok (base K) :=
    Subtype.ext (show y.val = P ∪ (∅ : Set (V I)) by rw [e,Set.union_empty])
  rw [b] at t
  exact ⟨_,ReflTransGen.trans t (raised_path d ok u),rfl⟩

theorem restrict_red (r : Reduced G) (s : K ⊆ G) : Reduced K :=
  ⟨fun n => r.1 (s n),fun a m b n => r.2 a (s m) b (s n)⟩

def paint (X : Set (V I)) (v : V I) : V I := if v ∈ X then v else -v

theorem painted_whole (z : ∀ a ∈ G, Whole a) : ∀ v ∈ paint X '' G, Whole v := by
  rintro _ ⟨a,m,rfl⟩ i
  obtain ⟨k,e⟩ := z a m i
  by_cases n : a ∈ X
  · exact ⟨k,by simpa [paint,n] using e⟩
  exact ⟨-k,by simp [paint,n,e]⟩

theorem strict_closed (r : Reduced G) (s : P ⊆ G)
    (h : ∀ a b, a ∈ P → b ∈ P → ∀ u v : ℝ, 0 < u → 0 < v →
      u • a + v • b ∈ G → u • a + v • b ∈ P) : ClosedInRoots G P := by
  intro a b ha hb u v hu hv hz
  rcases hu.eq_or_lt with e|e
  · subst u
    rw [zero_smul,zero_add] at hz ⊢
    rcases hv.eq_or_lt with t|t
    · subst v
      rw [zero_smul] at hz
      exact False.elim (r.1 hz)
    exact (r.2 _ hz _ (s hb) v t rfl).symm ▸ hb
  rcases hv.eq_or_lt with t|t
  · subst v
    rw [zero_smul,add_zero] at hz ⊢
    exact (r.2 _ hz _ (s ha) u e rfl).symm ▸ ha
  exact h a b ha hb u v e t hz

end Mosaic228

end

/-! ### Face -/

/-! A non-strict cut reduces the gallery problem to the zero face. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

variable {I : Type} {G K P C X : Set (V I)}

def lit (G : Set (V I)) (l : Lin I) := {a ∈ G | 0 < l a}
def face (G : Set (V I)) (l : Lin I) := {a ∈ G | l a = 0}

theorem face_closed (r : Reduced G) {l : Lin I} (s : P ⊆ face G l)
    (h : ClosedInRoots (face G l) P) : ClosedInRoots G (lit G l ∪ P) := by
  have n : ∀ a ∈ lit G l ∪ P, a ∈ G ∧ 0 ≤ l a ∧ (l a = 0 → a ∈ P) := by
    rintro a (⟨m,u⟩|m)
    · exact ⟨m,u.le,fun v => (u.ne' v).elim⟩
    exact ⟨(s m).1,(s m).2.ge,fun _ => m⟩
  apply strict_closed r (fun _ m => (n _ m).1)
  intro a b ha hb u v hu hv hz
  obtain ⟨_,i,j⟩ := n _ ha
  obtain ⟨_,k,q⟩ := n _ hb
  have e : l (u • a + v • b) = u * l a + v * l b :=
    by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rcases i.eq_or_lt with i|i
  · rcases k.eq_or_lt with k|k
    · exact .inr (h _ _ (j i.symm) (q k.symm) _ _ hu.le hv.le
        ⟨hz,by rw [e,← i,← k]; simp⟩)
    exact .inl ⟨hz,e.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg hu.le i.le) (mul_pos hv k)⟩
  exact .inl ⟨hz,e.symm ▸ add_pos_of_pos_of_nonneg (mul_pos hu i) (mul_nonneg hv.le k)⟩

theorem face_good (r : Reduced G) (l : Lin I) (x : BC (face G l)) :
    GoodSet G (lit G l ∪ x.val) := by
  refine ⟨Set.union_subset (fun _ m => m.1) (fun _ m => (x.2.1 m).1),
    face_closed r x.2.1 x.2.2.1,?_⟩
  have eq : G \ (lit G l ∪ x.val) = lit G (-l) ∪ (face G l \ x.val) := by
    ext a
    have e : a ∈ x.val → l a = 0 := fun m => (x.2.1 m).2
    simp only [lit,face,Set.mem_union,Set.mem_sdiff,Set.mem_ofPred_eq,LinearMap.neg_apply]
    grind
  have z : face G (-l) = face G l := by ext; simp [face]
  rw [eq]
  apply face_closed (l := -l) r
  · rw [z]
    exact Set.sdiff_subset
  rw [z]
  exact x.2.2.2

theorem face_reach (f : G.Finite) (r : Reduced G) (w : Lin I) (g : ∀ a ∈ G, 0 < w a)
    (l : Lin I) {x : BC (face G l)} (p : Reach x) :
    ∃ z : BC G, Reach z ∧ z.val = lit G l ∪ x.val := by
  obtain ⟨y,t,e⟩ := sunlight f r w g l
  exact raised_reach (fun _ m u => u.2.ne' m.2) (face_good r l) p t e

end Mosaic228

end

/-! ### Parts -/

/-! A two-colouring constant on every strict positive root triangle lets us concatenate two galleries. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

variable {I : Type} {G K P C X : Set (V I)}

def Coupled (G C : Set (V I)) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, ∀ s t : ℝ, 0 < s → 0 < t → s • a + t • b ∈ G →
    (a ∈ C ↔ b ∈ C) ∧ (a ∈ C ↔ s • a + t • b ∈ C)

theorem parts_closed (r : Reduced G) (c : Coupled G C)
    (u : P ⊆ G ∩ C) (v : K ⊆ G \ C)
    (p : ClosedInRoots (G ∩ C) P) (q : ClosedInRoots (G \ C) K) :
    ClosedInRoots G (P ∪ K) := by
  have sub : P ∪ K ⊆ G := Set.union_subset (fun _ m => (u m).1) (fun _ m => (v m).1)
  apply strict_closed r sub
  intro a b ma mb s t i j m
  obtain ⟨l,h⟩ := c a (sub ma) b (sub mb) s t i j m
  by_cases e : a ∈ C
  · have a' : a ∈ P := ma.resolve_right (fun k => (v k).2 e)
    have b' : b ∈ P := mb.resolve_right (fun k => (v k).2 (l.mp e))
    exact .inl (p a b a' b' s t i.le j.le ⟨m,h.mp e⟩)
  have a' : a ∈ K := ma.resolve_left (fun k => e (u k).2)
  have b' : b ∈ K := mb.resolve_left (fun k => e (l.mpr (u k).2))
  exact .inr (q a b a' b' s t i.le j.le ⟨m,fun w => e (h.mpr w)⟩)

theorem parts_good (r : Reduced G) (c : Coupled G C)
    (x : BC (G ∩ C)) (y : BC (G \ C)) : GoodSet G (x.val ∪ y.val) := by
  refine ⟨Set.union_subset (fun _ m => (x.2.1 m).1) (fun _ m => (y.2.1 m).1),
    parts_closed r c x.2.1 y.2.1 x.2.2.1 y.2.2.1,?_⟩
  have e : G \ (x.val ∪ y.val) = ((G ∩ C) \ x.val) ∪ ((G \ C) \ y.val) := by
    ext a
    have u : a ∈ x.val → a ∈ C := fun m => (x.2.1 m).2
    have v : a ∈ y.val → a ∉ C := fun m => (y.2.1 m).2
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_union]
    tauto
  rw [e]
  exact parts_closed r c Set.sdiff_subset Set.sdiff_subset x.2.2.2 y.2.2.2

theorem parts_reach (r : Reduced G) (c : Coupled G C)
    {x : BC (G ∩ C)} {y : BC (G \ C)} (p : Reach x) (q : Reach y) :
    ∃ z : BC G, Reach z ∧ z.val = x.val ∪ y.val := by
  have u : ∀ a ∈ G ∩ C, a ∉ (∅ : Set (V I)) := fun _ _ m => m
  have h : ∀ w : BC (G ∩ C), GoodSet G (∅ ∪ w.val) := by
    intro w
    rw [Set.union_comm]
    exact parts_good r c w (base (G \ C))
  have b : Reach (base G) := .refl
  obtain ⟨z,t,e⟩ := raised_reach u h p b rfl
  rw [Set.empty_union] at e
  exact raised_reach (fun _ m n => m.2 (x.2.1 n).2) (parts_good r c x) q t e

end Mosaic228

end

/-! ### Access -/

/-! The restriction of a global sign pattern is accessible on each finite subconfiguration. A balanced subconfiguration only needs a nontrivial split respecting its strict triangles. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

variable {I : Type} {G K P C X : Set (V I)}

def Built (G X : Set (V I)) : Prop := ∃ y : BC G, Reach y ∧ y.val = X ∩ G

theorem weak_face (p : WeakCut (paint X '' G)) :
    ∃ l : Lin I, face G l ⊂ G ∧ X ∩ G = lit G l ∪ X ∩ face G l := by
  obtain ⟨l,h,_,⟨a,m,rfl⟩,q⟩ := p
  refine ⟨l,⟨fun _ n => n.1,fun t => ?_⟩,?_⟩
  · have b := (t m).2
    by_cases w : a ∈ X <;> simp [paint,w,b] at q
  ext b
  by_cases n : b ∈ G
  · have u := h (paint X b) ⟨b,n,rfl⟩
    by_cases w : b ∈ X
    · simp [paint,w] at u
      simp only [Set.mem_inter_iff,Set.mem_union,lit,face,Set.mem_ofPred_eq,w,n,true_and]
      exact iff_of_true trivial (lt_or_eq_of_le u |>.imp_right Eq.symm)
    simp [paint,w] at u
    simp [lit,face,w,n,not_lt.mpr u]
  simp [lit,face,n]

def Partitions (R X : Set (V I)) : Prop :=
  ∀ G ⊆ R, G.Finite → G.Nonempty → (∀ v ∈ paint X '' G, Opp (paint X '' G) v) →
    ∃ C, (G ∩ C).Nonempty ∧ (G \ C).Nonempty ∧ Coupled G C

theorem finite_access {R : Set (V I)} (r : Reduced R) (z : ∀ a ∈ R, Whole a)
    (w : Lin I) (g : ∀ a ∈ R, 0 < w a) (q : Partitions R X)
    (sub : G ⊆ R) (f : G.Finite) : Built G X := by
  suffices d : ∀ n : ℕ, ∀ U ⊆ R, U.Finite → U.ncard ≤ n → Built U X from
    d G.ncard _ sub f le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U b k j
    have step : ∀ K ⊂ U, Built K X := fun K s =>
      ih K.ncard (lt_of_lt_of_le (Set.ncard_lt_ncard s k) j) K (s.1.trans b) (k.subset s.1) le_rfl
    by_cases m : U.Nonempty
    · have red := restrict_red r b
      rcases integral_alternative (k.image (paint X)) (painted_whole (fun a h => z a (b h))) with l|t
      · obtain ⟨l,d,e⟩ := weak_face l
        obtain ⟨x,p,a⟩ := step _ d
        obtain ⟨y,h,c⟩ := face_reach k red w (fun _ n => g _ (b n)) l p
        exact ⟨y,h,by rw [c,a,← e]⟩
      obtain ⟨C,⟨a,ma,na⟩,⟨v,mv,nv⟩,d⟩ := q U b k m t
      obtain ⟨x,p,e⟩ := step (U ∩ C) ⟨Set.inter_subset_left,fun s => nv (s mv).2⟩
      obtain ⟨y,h,o⟩ := step (U \ C) ⟨Set.sdiff_subset,fun s => (s ma).2 na⟩
      obtain ⟨u,i,t⟩ := parts_reach red d p h
      refine ⟨u,i,?_⟩
      rw [t,e,o]
      ext
      simp only [Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff]
      tauto
    rw [Set.not_nonempty_iff_eq_empty.mp m]
    exact ⟨base _,.refl,by simp [base]⟩

theorem reach_cut {R : Set (V I)} (r : Reduced R) (z : ∀ a ∈ R, Whole a)
    (w : Lin I) (g : ∀ a ∈ R, 0 < w a) (x : BC R) (q : Partitions R x.val)
    (sub : G ⊆ R) (f : G.Finite) : Reach (cut x sub) := by
  obtain ⟨y,p,e⟩ := finite_access r z w g q sub f
  exact (show y = cut x sub from Subtype.ext e) ▸ p

end Mosaic228

end

/-! ### Orth -/

/-! Orthogonal blocks of signed roots give independent galleries. Only the nonzero norm condition and bilinearity are used to keep strict triangles in one block. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Ind226 Ind227
variable {I : Type} {M : CoxeterMatrix I} {G C X : Set (V I)}

theorem orth_coupled (s : G ⊆ positiveRoots M)
    (h : ∀ a ∈ G ∩ C, ∀ b ∈ G \ C, cartanForm M a b = 0) : Coupled G C := by
  have keep : ∀ a ∈ G, ∀ b ∈ G, cartanForm M a b ≠ 0 → (a ∈ C ↔ b ∈ C) := by
    intro a ma b mb n
    exact ⟨fun p => by_contra (fun q => n (h a ⟨ma,p⟩ b ⟨mb,q⟩)),
      fun q => by_contra (fun p => n ((cartanForm_symm M a b).trans (h b ⟨mb,q⟩ a ⟨ma,p⟩)))⟩
  intro a ma b mb u v hu hv m
  have aa := cartanForm_self_of_mem_positiveRoots (M := M) (s ma)
  have bb := cartanForm_self_of_mem_positiveRoots (M := M) (s mb)
  by_cases e : cartanForm M a b = 0
  · have l := keep a ma _ m (by
      rw [cartanForm_add_right,cartanForm_smul_right,cartanForm_smul_right,aa,e]
      linarith)
    have k := keep b mb _ m (by
      rw [cartanForm_add_right,cartanForm_smul_right,cartanForm_smul_right,
        cartanForm_symm M b a,e,bb]
      linarith)
    exact ⟨l.trans k.symm,l⟩
  have l := keep a ma b mb e
  refine ⟨l,?_⟩
  by_cases p : cartanForm M a (u • a + v • b) = 0
  · apply l.trans
    apply keep b mb _ m
    intro n
    have d := cartanForm_self_of_mem_positiveRoots (M := M) (s m)
    rw [cartanForm_add_left,cartanForm_smul_left,cartanForm_smul_left,p,n] at d
    norm_num at d
  exact keep a ma _ m p

theorem unpaint {D : Set (V I)} (s : G ⊆ positiveRoots M)
    (h : ∀ a ∈ (paint X '' G) ∩ D, ∀ b ∈ (paint X '' G) \ D, cartanForm M a b = 0) :
    Coupled G (paint X ⁻¹' D) := by
  apply orth_coupled s
  intro a ma b mb
  have e := h _ ⟨⟨a,ma.1,rfl⟩,ma.2⟩ _ ⟨⟨b,mb.1,rfl⟩,mb.2⟩
  by_cases p : a ∈ X <;> by_cases q : b ∈ X <;>
    simpa [paint,p,q,cartanForm_neg_left,cartanForm_neg_right] using e

theorem rooted_red (M : CoxeterMatrix I) : Reduced (positiveRoots M) :=
  ⟨fun n => Ind222.RankTwo.ne_zero_of_mem_positiveRoots (M := M) n rfl,
    fun _ m _ n _ h e => (positiveRoots_smul_eq (M := M) n m h e.symm).2.symm⟩

def altitude (I : Type) : Lin I where
  toFun := rootHeight
  map_add' := rootHeight_add
  map_smul' := rootHeight_smul

theorem altitude_pos (a : V I) (m : a ∈ positiveRoots M) : 0 < altitude I a :=
  rootHeight_pos_of_mem_positiveRoots (M := M) m

end Mosaic228

end

/-! ### Affine -/

/-! All finite traces are accessible in connected positive-semidefinite simply-laced systems. Hence the existence of exact arbitrary joins reduces to finite confluence alone. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Ind226 Ind227
variable {I : Type} [Fintype I] {M : CoxeterMatrix I}

theorem rooted_partition (c : Connected M) (p : IsPosSemidef M)
    (l : IsSimplyLaced M) (x : BC (positiveRoots M)) : Partitions (positiveRoots M) x.val := by
  intro G b _ ne o
  have sub : ∀ a ∈ paint x.val '' G,
      a ∈ x.val ∨ -a ∈ positiveRoots M \ x.val := by
    rintro _ ⟨v,h,rfl⟩
    by_cases v' : v ∈ x.val
    · exact .inl (by simp [paint,v'])
    exact .inr (by simpa only [paint,if_neg v',neg_neg] using
      (show v ∈ positiveRoots M \ x.val from ⟨b h,v'⟩))
  obtain ⟨D,⟨_,⟨a,m,rfl⟩,t⟩,⟨_,⟨u,n,rfl⟩,j⟩,h⟩ :=
    Ind228.balanced_split c p l x _ (ne.image (paint x.val)) sub o
  exact ⟨_,⟨a,m,t⟩,⟨u,n,j⟩,unpaint (D := D) b h⟩

/-- No condition on the finite test set other than inclusion. -/
theorem affine_access (c : Connected M) (p : IsPosSemidef M)
    (l : IsSimplyLaced M) (x : BC (positiveRoots M))
    {G : Set (V I)} (s : G ⊆ positiveRoots M) (f : G.Finite) :
    Reach (cut x s) :=
  Mosaic228.reach_cut (rooted_red M) (fun _ m => positiveRoots_int_coords l m)
    (altitude I) (altitude_pos (M := M)) x (rooted_partition c p l x) s f

theorem affine_join (c : Connected M) (p : IsPosSemidef M) (l : IsSimplyLaced M)
    (h : ∀ K ⊆ positiveRoots M, K.Finite → ∃ G ⊆ positiveRoots M, G.Finite ∧ K ⊆ G ∧ Confluent G) :
    ExactJoins (positiveRoots M) ∧ FiniteTests (positiveRoots M) := by
  have r : Reservoir (positiveRoots M) := by
    intro K b k
    obtain ⟨G,s,f,t,q⟩ := h K b k
    refine ⟨G,s,f,t,q,?_⟩
    intro x a m
    exact ⟨cut x s,affine_access c p l x s f,⟨m.1,t m.2⟩,Set.inter_subset_left⟩
  exact ⟨r.exact,necessary r.exact.ip⟩

theorem affine_three (c : Connected M) (p : IsPosSemidef M) (l : IsSimplyLaced M)
    (h : ∀ K ⊆ positiveRoots M, K.Finite → ∃ G ⊆ positiveRoots M, G.Finite ∧ K ⊆ G ∧ Three G) :
    ExactJoins (positiveRoots M) ∧ FiniteTests (positiveRoots M) := by
  apply affine_join c p l
  intro K b k
  obtain ⟨G,s,f,t,q⟩ := h K b k
  exact ⟨G,s,f,t,q.polygon.confluent f (restrict_red (rooted_red M) s)⟩

end Mosaic228

end

/-! ### Barrier -/

/-! Common interface for two extreme signed roots in a height window. -/
noncomputable section
open scoped Classical
open Ind222.RankTwo Ind226 Ind227 Ind228
namespace Barrier228

variable {I : Type} {M : CoxeterMatrix I}

def window (M : CoxeterMatrix I) (w : RootSpace I →ₗ[ℝ] ℝ) (H : ℝ) :
    Set (RootSpace I) := {v | v ∈ SignedRoots M ∧ |w v| ≤ H}

structure Oriented (S D : Set (RootSpace I)) : Prop where
  sub : D ⊆ S
  choose : ∀ a ∈ S, a ∈ D ∨ -a ∈ D
  no : ∀ a ∈ D, -a ∉ D
  closed : ∀ a ∈ D, ∀ b ∈ D, ∀ s t : ℝ, 0 < s → 0 < t → s • a + t • b ∈ S →
    s • a + t • b ∈ D

def Extreme (D : Set (RootSpace I)) (a : RootSpace I) : Prop :=
  ∀ c ∈ D, ∀ d ∈ D, ∀ s t : ℝ, 0 < s → 0 < t → s • c + t • d = a → c = a ∧ d = a

def Plane (a b c : RootSpace I) : Prop := ∃ r t : ℝ, r • a + t • b = c

end Barrier228

end

/-! ### Sides -/

/-! Orient an antipodal window towards the unselected roots. Closure on triples is enough to orient all signed positive combinations. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Barrier228
variable {I : Type} {G X : Set (V I)}

def sides (G X : Set (V I)) := {a | a ∈ G \ X ∨ -a ∈ X}

def both (G : Set (V I)) := {a | a ∈ G ∨ -a ∈ G}

theorem mixed (g : GoodSet G X) {a b : V I} (i : a ∈ G \ X) (j : -b ∈ X)
    {s t : ℝ} (p : 0 < s) (q : 0 < t) (m : s • a + t • b ∈ both G) :
    s • a + t • b ∈ sides G X := by
  rcases m with m|m
  · refine .inl ⟨m,fun h => i.2 ?_⟩
    have e : s⁻¹ • (s • a + t • b) + (s⁻¹*t) • (-b) = a := by
      rw [smul_add,inv_smul_smul₀ p.ne',smul_neg,smul_smul]
      module
    exact e ▸ g.2.1 _ _ h j _ _ (inv_pos.mpr p).le
      (mul_pos (inv_pos.mpr p) q).le (e.symm ▸ i.1)
  right
  by_contra n
  have e : t⁻¹ • (-(s • a + t • b)) + (t⁻¹*s) • a = -b := by
    rw [smul_neg,smul_add,inv_smul_smul₀ q.ne',smul_smul]
    module
  exact (g.2.2 _ _ ⟨m,n⟩ i _ _ (inv_pos.mpr q).le (mul_pos (inv_pos.mpr q) p).le
    (e.symm ▸ g.1 j)).2 (e.symm ▸ j)

theorem pos_sum (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    {a b : V I} (i : a ∈ G) (j : b ∈ G) {s t : ℝ} (p : 0 < s) (q : 0 < t)
    (m : s • a + t • b ∈ both G) : s • a + t • b ∈ G := by
  apply Or.resolve_right m
  intro l
  have n := h _ l
  rw [map_neg,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at n
  exact (neg_pos.mp n).not_ge (add_pos (mul_pos p (h _ i)) (mul_pos q (h _ j))).le

theorem orient (w : Lin I) (h : ∀ a ∈ G, 0 < w a) (g : GoodSet G X) :
    Oriented (both G) (sides G X) := by
  have un : ∀ a ∈ G, -a ∉ G := by
    intro a p q
    have v := h _ q
    rw [map_neg] at v
    exact (h _ p).not_ge (neg_pos.mp v).le
  constructor
  · rintro a (p|q)
    · exact .inl p.1
    exact .inr (g.1 q)
  · rintro a (p|p)
    · by_cases q : a ∈ X
      · exact .inr (.inr (by simpa using q))
      exact .inl (.inl ⟨p,q⟩)
    by_cases q : -a ∈ X
    · exact .inl (.inr q)
    exact .inr (.inl ⟨p,q⟩)
  · rintro a (p|p) (q|q)
    · exact un a p.1 q.1
    · exact p.2 (by simpa using q)
    · exact q.2 p
    exact un _ (g.1 p) (g.1 q)
  rintro a (i|i) b (j|j) s t p q m
  · exact .inl (g.2.2 _ _ i j _ _ p.le q.le (pos_sum w h i.1 j.1 p q m))
  · exact mixed g i j p q m
  · rw [add_comm] at m ⊢
    exact mixed g j i q p m
  right
  have e : -(s • a + t • b) = s • (-a) + t • (-b) := by module
  have b' : -(s • a + t • b) ∈ both G := by
    exact Or.imp_right (fun k => by simpa using k) (Or.symm m)
  rw [e] at b' ⊢
  exact g.2.1 _ _ i j _ _ p.le q.le (pos_sum w h (g.1 i) (g.1 j) p q b')

end Mosaic228

end

/-! ### Tip -/

/-! Once a single root can be flipped, its signed ray is extreme among two-generator cones. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Ind226 Ind228 Barrier228
variable {I : Type} {M : CoxeterMatrix I} {G D : Set (V I)} {a b : V I}

theorem signed_red (b : G ⊆ positiveRoots M) : Reduced (both G) := by
  have sub : ∀ a ∈ both G, a ∈ SignedRoots M := by
    rintro a (i|i)
    · exact .inl (b i)
    exact .inr (b i)
  refine ⟨fun h => signedRoots_ne_zero (sub _ h) rfl,?_⟩
  rintro a ma v mv k p rfl
  have e := signedRoots_cartanForm_self (sub _ ma)
  rw [cartanForm_smul_left,cartanForm_smul_right,signedRoots_cartanForm_self (sub _ mv)] at e
  rw [show k = 1 by nlinarith,one_smul]

theorem same_direction (r : Reduced (both G)) (o : Oriented (both G) D)
    (ma : a ∈ D) (mb : b ∈ D) (t : ℝ) (e : b = t • a) : b = a := by
  rcases lt_trichotomy t 0 with l|l|l
  · have u : -a ∈ both G := Or.symm (Or.imp_left (fun k => by simpa using k) (o.sub ma))
    have z : b = -a := r.2 _ (o.sub mb) _ u _ (neg_pos.mpr l) (by rw [e]; module)
    exact (o.no a ma (z ▸ mb)).elim
  · rw [l,zero_smul] at e
    exact (r.1 (e ▸ o.sub mb)).elim
  exact r.2 _ (o.sub mb) _ (o.sub ma) _ l e

theorem extreme_flip (r : Reduced (both G)) (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (x : BC G) (n : a ∉ x.val) (g : GoodSet G (insert a x.val)) :
    Extreme (sides G x.val) a := by
  have o := orient w h (show GoodSet G x.val from x.2)
  have f := orient w h g
  have m : a ∈ G := g.1 (Set.mem_insert _ _)
  have ma : a ∈ sides G x.val := .inl ⟨m,n⟩
  have transfer : ∀ v ∈ sides G x.val, v ≠ a → v ∈ sides G (insert a x.val) := by
    rintro v (i|j) e
    · exact .inl ⟨i.1,fun t => (Set.mem_insert_iff.mp t).elim e i.2⟩
    exact .inr (Set.mem_insert_of_mem _ j)
  intro c mc d md s t p q e
  by_cases i : c = a
  · subst c
    have eq : t • d = (1-s) • a := by rw [sub_smul,one_smul,eq_sub_iff_add_eq,add_comm]; exact e
    have z := congrArg (fun u : V I => t⁻¹ • u) eq
    rw [inv_smul_smul₀ q.ne',smul_smul] at z
    exact ⟨rfl,same_direction r o ma md _ z⟩
  by_cases j : d = a
  · subst d
    have eq : s • c = (1-t) • a := by rw [sub_smul,one_smul,eq_sub_iff_add_eq]; exact e
    have z := congrArg (fun u : V I => s⁻¹ • u) eq
    rw [inv_smul_smul₀ p.ne',smul_smul] at z
    exact ⟨same_direction r o ma mc _ z,rfl⟩
  have y := f.closed c (transfer _ mc i) d (transfer _ md j) s t p q (e.symm ▸ o.sub ma)
  rw [e] at y
  exact (f.no a y (.inr (by rw [neg_neg]; exact Set.mem_insert _ _))).elim

end Mosaic228

end

/-! ### Chord -/

/-! A linear coordinate for every initial arc of a two-dimensional cone. The cut is sharp even when its endpoints have unequal heights. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

variable {I : Type} {G : Set (V I)} {a b c d : V I} {s t : ℝ}

theorem ray_form (r : Reduced G) (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (ma : a ∈ G) (mb : b ∈ G) (ne : a ≠ b) :
    ∃ l : Lin I, l a = 1 ∧ l b = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, w b * a i ≠ b i * w a := by
    by_contra! p
    apply ne
    apply r.2 a ma b mb _ (div_pos (h _ ma) (h _ mb))
    ext i
    rw [Finsupp.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff (h _ mb).ne']
    rw [mul_comm,mul_comm (w a)]
    exact p i
  let L : Lin I := w b • Finsupp.lapply i - b i • w
  have n : L a ≠ 0 := by simpa [L,sub_ne_zero] using hi
  refine ⟨(L a)⁻¹ • L,?_,?_⟩
  · rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_cancel₀ n]
  have z : L b = 0 := by simp [L,mul_comm]
  rw [LinearMap.smul_apply,z,smul_zero]

theorem arm_form (r : Reduced G) (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (ma : a ∈ G) (mb : b ∈ G) (ne : a ≠ b) {t : ℝ} (p : 0 ≤ t) :
    ∃ l : Lin I, ∀ v, v ∈ arm G a b t ↔ v ∈ arc G a b ∧ l v ≤ 0 := by
  obtain ⟨f,u,v⟩ := ray_form r w h ma mb ne
  obtain ⟨g,i,j⟩ := ray_form r w h mb ma ne.symm
  let L : Lin I := (-t) • f + (1-t) • g
  have ll : L a = -t := by simp [L,u,j]
  have rr : L b = 1-t := by simp [L,v,i]
  have loc : ∀ c ∈ arc G a b, L c ≤ 0 ↔ pos a b c ≤ t := by
    intro c m
    obtain ⟨_,d,hd,e⟩ := pos_spec m
    have e' : L c = d * (pos a b c - t) := by
      conv_lhs => rw [e,ray,map_smul,map_add,map_smul,map_smul,ll,rr]
      simp only [smul_eq_mul]
      ring
    rw [e']
    exact ⟨fun h => le_of_not_gt (fun z => h.not_gt (mul_pos hd (sub_pos.mpr z))),
      fun h => mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h)⟩
  refine ⟨L,fun c => ?_⟩
  constructor
  · rintro (rfl|⟨m,n⟩)
    · exact ⟨mem_left ma b,by rw [ll]; exact neg_nonpos.mpr p⟩
    exact ⟨m,(loc c m).mpr n⟩
  exact fun k => Set.mem_insert_of_mem _ ⟨k.1,(loc c k.1).mp k.2⟩

theorem in_arc (m : s • a + t • b ∈ G) (i : 0 ≤ s) (j : 0 ≤ t)
    (p : 0 < s+t) : s • a + t • b ∈ arc G a b := by
  refine ⟨m,t/(s+t),⟨div_nonneg j p.le,(div_le_one p).mpr (by linarith)⟩,
    s+t,p,?_⟩
  rw [ray,smul_add,smul_smul,smul_smul,mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
  rw [show s + t - t = s by ring]

theorem arc_sum (i : c ∈ arc G a b) (j : d ∈ arc G a b) (p : 0 < s) (q : 0 < t)
    (m : s • c + t • d ∈ G) : s • c + t • d ∈ arc G a b := by
  obtain ⟨_,k,⟨i₀,i₁⟩,x,hx,rfl⟩ := i
  obtain ⟨_,l,⟨j₀,j₁⟩,y,hy,rfl⟩ := j
  have e : s • (x • ray a b k) + t • (y • ray a b l) =
      (s*x*(1-k)+t*y*(1-l)) • a + (s*x*k+t*y*l) • b := by unfold ray; module
  rw [e] at m ⊢
  apply in_arc m
  · exact add_nonneg (mul_nonneg (mul_pos p hx).le (sub_nonneg.mpr i₁))
      (mul_nonneg (mul_pos q hy).le (sub_nonneg.mpr j₁))
  · exact add_nonneg (mul_nonneg (mul_pos p hx).le i₀) (mul_nonneg (mul_pos q hy).le j₀)
  linarith [mul_pos p hx,mul_pos q hy]

end Mosaic228

end

/-! ### Trap -/

/-! Any oriented vector in the plane of two distinct extreme positive rays lies in the angular interval between them. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Barrier228
variable {I : Type} {G D : Set (V I)} {a b c : V I}

theorem reconnect {u x y : V I} (s t : ℝ) (p : s ≠ 0) (e : s • x + t • y = u) :
    s⁻¹ • u + (-(s⁻¹*t)) • y = x := by
  rw [← e,smul_add,inv_smul_smul₀ p,smul_smul,neg_smul]
  module

theorem plane_hit (r : Reduced (both G)) (o : Oriented (both G) D)
    (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (ma : a ∈ G) (mb : b ∈ G) (ne : a ≠ b)
    (i : a ∈ D) (j : b ∈ D) (u : Extreme D a) (v : Extreme D b)
    (m : c ∈ D) (e : Plane a b c) : c ∈ arc G a b := by
  obtain ⟨s,t,e⟩ := e
  by_cases z : s = 0
  · rw [z,zero_smul,zero_add] at e
    rw [same_direction r o j m t e.symm]
    exact mem_right mb a
  by_cases l : t = 0
  · rw [l,zero_smul,add_zero] at e
    rw [same_direction r o i m s e.symm]
    exact mem_left ma b
  rcases lt_or_gt_of_ne z with p|p <;> rcases lt_or_gt_of_ne l with q|q
  · have g : -c ∈ both G := Or.symm (Or.imp_left (fun k => by simpa using k) (o.sub m))
    have y : (-s) • a + (-t) • b = -c := by rw [← e]; module
    exact (o.no c m (y ▸ o.closed _ i _ j _ _ (neg_pos.mpr p) (neg_pos.mpr q)
      (y.symm ▸ g))).elim
  · rw [add_comm] at e
    exact (ne (v _ m _ i _ _ (inv_pos.mpr q)
      (neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr q) p)) (reconnect t s l e)).2).elim
  · exact (ne (u _ m _ j _ _ (inv_pos.mpr p)
      (neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr p) q)) (reconnect s t z e)).2.symm).elim
  rw [← e]
  exact in_arc (pos_sum w h ma mb p q (e.symm ▸ o.sub m)) p.le q.le (add_pos p q)

def Trapped (G D : Set (V I)) (a b : V I) : Prop :=
  ∀ c ∈ D, ∀ d ∈ D, ∀ s t : ℝ, 0 < s → 0 < t → s • c + t • d ∈ arc G a b →
    c ∈ arc G a b ∧ d ∈ arc G a b

def FlatArc (G D : Set (V I)) (a b : V I) : Prop :=
  ∀ c ∈ D, ∀ d ∈ D, ∀ s t : ℝ, 0 < s → 0 < t → s • c + t • d ∈ arc G a b →
    Plane a b c ∧ Plane a b d

theorem flat_trap (r : Reduced (both G)) (o : Oriented (both G) D)
    (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (ma : a ∈ G) (mb : b ∈ G) (ne : a ≠ b)
    (i : a ∈ D) (j : b ∈ D) (u : Extreme D a) (v : Extreme D b)
    (e : FlatArc G D a b) : Trapped G D a b := by
  intro c mc d md s t p q m
  obtain ⟨g,f⟩ := e c mc d md s t p q m
  exact ⟨plane_hit r o w h ma mb ne i j u v mc g,plane_hit r o w h ma mb ne i j u v md f⟩

end Mosaic228

end

/-! ### Angular -/

/-! No obstructions from outside the plane means that every initial angular segment can be added. In particular all closed ceilings allow local confluence. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Barrier228
variable {I : Type} {G P : Set (V I)} {a b : V I}

theorem absorb (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (x : BC G) (t : Trapped G (sides G x.val) a b)
    {c d : V I} (u : c ∈ arc G a b) (v : d ∈ x.val) {p q : ℝ} (i : 0 < p) (j : 0 < q)
    (m : p • c + q • d ∈ G) : p • c + q • d ∈ x.val := by
  by_contra n
  have e : p⁻¹ • (p • c + q • d) + (p⁻¹*q) • (-d) = c := by
    rw [smul_add,inv_smul_smul₀ i.ne',smul_neg,smul_smul]
    module
  have l := (t _ (.inl ⟨m,n⟩) (-d) (.inr (by simpa using v)) _ _
    (inv_pos.mpr i) (mul_pos (inv_pos.mpr i) j) (e.symm ▸ u)).2
  have y := h _ l.1
  rw [map_neg] at y
  exact (h _ (x.2.1 v)).not_ge (neg_pos.mp y).le

theorem wedge (r : Reduced G) (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (x : BC G) (t : Trapped G (sides G x.val) a b) (l : Lin I)
    (eq : ∀ c, c ∈ P ↔ c ∈ arc G a b ∧ l c ≤ 0) : GoodSet G (x.val ∪ P) := by
  have sub : x.val ∪ P ⊆ G := Set.union_subset x.2.1 (fun _ m => ((eq _).mp m).1.1)
  refine ⟨sub,strict_closed r sub ?_,strict_closed r Set.sdiff_subset ?_⟩
  · rintro c d (u|u) (v|v) p q i j m
    · exact .inl (x.2.2.1 _ _ u v _ _ i.le j.le m)
    · rw [add_comm] at m ⊢
      exact .inl (absorb w h x t ((eq _).mp v).1 u j i m)
    · exact .inl (absorb w h x t ((eq _).mp u).1 v i j m)
    obtain ⟨cu,cl⟩ := (eq _).mp u
    obtain ⟨du,dl⟩ := (eq _).mp v
    refine .inr ((eq _).mpr ⟨arc_sum cu du i j m,?_⟩)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos i.le cl)
      (mul_nonpos_of_nonneg_of_nonpos j.le dl)
  rintro c d ⟨u,n⟩ ⟨v,k⟩ p q i j m
  have cu : c ∈ G \ x.val := ⟨u,fun l => n (.inl l)⟩
  have du : d ∈ G \ x.val := ⟨v,fun l => k (.inl l)⟩
  refine ⟨m,fun o => ?_⟩
  obtain ⟨z,f⟩ := (eq _).mp (o.resolve_left (x.2.2.2 _ _ cu du _ _ i.le j.le m).2)
  obtain ⟨g,b⟩ := t _ (.inl cu) _ (.inl du) p q i j z
  have cl : 0 < l c := lt_of_not_ge (fun y => n (.inr ((eq _).mpr ⟨g,y⟩)))
  have dl : 0 < l d := lt_of_not_ge (fun y => k (.inr ((eq _).mpr ⟨b,y⟩)))
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at f
  exact f.not_gt (add_pos (mul_pos i cl) (mul_pos j dl))

theorem flat_polygon (r : Reduced (both G)) (w : Lin I) (h : ∀ a ∈ G, 0 < w a)
    (ok : ∀ D, Oriented (both G) D → ∀ a ∈ G, ∀ b ∈ G, a ≠ b → a ∈ D → b ∈ D →
      Extreme D a → Extreme D b → FlatArc G D a b) : Polygon G := by
  intro x _ a b n k u v t
  have ma := u.1 (Set.mem_insert _ _)
  have mb := v.1 (Set.mem_insert _ _)
  have red := restrict_red r (show G ⊆ both G from fun _ m => .inl m)
  by_cases z : a = b ∨ t < 0
  · have e : x.val ∪ arm G a b t = insert a x.val := by
      unfold arm
      rw [Set.union_insert]
      have sub : {v ∈ arc G a b | pos a b v ≤ t} ⊆ ({a} : Set (V I)) := by
        rintro c ⟨m,p⟩
        rcases z with rfl|z
        · obtain ⟨mc,i,_,d,o,q⟩ := m
          have y : ray a a i = a := by unfold ray; module
          rw [y] at q
          exact red.2 _ mc _ ma _ o q
        exact pos_zero red ma m (p.trans z.le)
      ext d
      have j : d ∈ {v ∈ arc G a b | pos a b v ≤ t} → d = a := fun e => sub e
      simp only [Set.mem_insert_iff,Set.mem_union]
      tauto
    rw [e]
    exact u
  push Not at z
  obtain ⟨l,e⟩ := arm_form red w h ma mb z.1 z.2
  have o := orient w h (show GoodSet G x.val from x.2)
  have g : a ∈ sides G x.val := .inl ⟨ma,n⟩
  have d : b ∈ sides G x.val := .inl ⟨mb,k⟩
  have j := extreme_flip r w h x n u
  have p := extreme_flip r w h x k v
  exact wedge red w h x (flat_trap r o w h ma mb z.1 g d j p
    (ok _ o a ma b mb z.1 g d j p)) l e

end Mosaic228

end

/-! ### Lower -/

/-! Two positive extreme roots in a symmetric height window have nonpositive pairing. Reflect the higher root in the lower and inspect both signs. -/
open Ind222.RankTwo Ind226 Ind227 Ind228 Barrier228
open scoped Classical
noncomputable section
namespace Parallel228

variable {I : Type} {M : CoxeterMatrix I} {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ}
  {a b c d z : RootSpace I} {D : Set (RootSpace I)} {s t : ℝ}

theorem lower_window (o : Oriented (window M w H) D)
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (ab : w a ≤ w b)
    (ne : a ≠ b) (ea : Extreme D a) (eb : Extreme D b)
    (p : 0 < cartanForm M a b) (q : cartanForm M a b ≤ 2) : False := by
  let k := cartanForm M a b
  let v := b - k • a
  have mv : v ∈ window M w H := by
    refine ⟨signedRoots_rootReflect_mem (o.sub ma).1 (o.sub mb).1,?_⟩
    change |w (b - cartanForm M a b • a)| ≤ H
    rw [map_sub,map_smul,smul_eq_mul]
    have n := (abs_le.mp (o.sub mb).2).2
    exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right q pa.le],
      by linarith [mul_pos p pa]⟩
  rcases o.choose v mv with i|i
  · exact ne (eb a ma v i k 1 p one_pos (by unfold v; module)).1
  have u : k⁻¹ • b + k⁻¹ • (-v) = a := by
    rw [← smul_add,show b + -v = k • a by unfold v; module,inv_smul_smul₀ p.ne']
  exact ne (ea b mb _ i _ _ (inv_pos.mpr p) (inv_pos.mpr p) u).1.symm

theorem nonpos (o : Oriented (window M w H) D)
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b) (ne : a ≠ b)
    (ea : Extreme D a) (eb : Extreme D b) (q : cartanForm M a b ≤ 2) :
    cartanForm M a b ≤ 0 := by
  by_contra! p
  rcases le_total (w a) (w b) with h|h
  · exact lower_window o ma mb pa h ne ea eb p q
  rw [cartanForm_symm] at p q
  exact lower_window o mb ma pb h ne.symm eb ea p q

end Parallel228

end

/-! ### Axis -/

/-! Off the common plane of two opposite projections, every signed pairing with either of them lies in the interval from minus one to one. -/
open Ind222.RankTwo Ind226 Ind227 Ind228 Barrier228
open scoped Classical
noncomputable section
namespace Parallel228

variable {I : Type} {M : CoxeterMatrix I} {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ}
  {a b c d z : RootSpace I} {D : Set (RootSpace I)} {s t : ℝ}

theorem swap : Plane a b c ↔ Plane b a c := by
  constructor <;> rintro ⟨i,j,e⟩ <;> exact ⟨j,i,by rwa [add_comm]⟩

theorem solve (hs : s ≠ 0) (e : s • c + t • d = z) (u : Plane a b z) (v : Plane a b d) :
    Plane a b c := by
  obtain ⟨x,y,h⟩ := u
  obtain ⟨i,j,rfl⟩ := v
  refine ⟨s⁻¹*(x-t*i),s⁻¹*(y-t*j),?_⟩
  have g : (x-t*i) • a + (y-t*j) • b = s • c := by
    calc
      _ = (x • a + y • b) - t • (i • a + j • b) := by module
      _ = s • c := by rw [h,← e]; module
  rw [← smul_smul,← smul_smul,← smul_add,g,inv_smul_smul₀ hs]

theorem reduce_plane (p : Plane a b z)
    (e : s • c + t • d = z) (hs : 0 < s) (ht : 0 < t)
    (h : ¬(Plane a b c ∧ Plane a b d)) : ¬ Plane a b c ∧ ¬ Plane a b d := by
  refine ⟨fun i => h ⟨i,solve (t := s) ht.ne' ?_ p i⟩,fun j => h ⟨solve hs.ne' e p j,j⟩⟩
  exact (add_comm _ _).trans e

theorem axis [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hn : a + b ≠ 0) (h : a + b ∈ radical M) (m : z ∈ radical M) :
    ∃ r : ℝ, z = r • (a+b) := by
  obtain ⟨δ,_,_,f⟩ := exists_pos_rad_generator conn ps ⟨_,hn,h⟩
  obtain ⟨x,r⟩ := f _ h
  obtain ⟨y,q⟩ := f _ m
  have nz : x ≠ 0 := by intro n; rw [n,zero_smul] at r; exact hn r
  exact ⟨y/x,by rw [r,smul_smul,div_mul_cancel₀ _ nz,q]⟩

theorem side_bound [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (hn : a + b ≠ 0) (h : a + b ∈ radical M)
    (ma : a ∈ SignedRoots M) (mc : c ∈ SignedRoots M) (o : ¬ Plane a b c) :
    -1 ≤ cartanForm M a c ∧ cartanForm M a c ≤ 1 := by
  rcases signedRoots_cartanForm_cases sl ps ma mc with e|e|e|e|e
  · obtain ⟨r,y⟩ := axis conn ps hn h ((signedRoots_add_mem_radical_iff ma mc).mp e)
    exact (o ⟨r-1,r,by
      calc
        _ = r • (a+b) - a := by module
        _ = c := by rw [← y]; module⟩).elim
  · constructor <;> linarith
  · constructor <;> linarith
  · constructor <;> linarith
  obtain ⟨r,y⟩ := axis conn ps hn h ((signedRoots_sub_mem_radical_iff ma mc).mp e)
  exact (o ⟨1-r,-r,by
    calc
      _ = a - r • (a+b) := by module
      _ = c := by rw [← y]; module⟩).elim

end Parallel228

end

/-! ### Gram -/

/-! An off-axis decomposition of a root is an ordinary sum. The scalar estimate uses the Gram norm and the two pairings with the target. -/
open Ind222.RankTwo Ind226 Ind227 Ind228 Barrier228
open scoped Classical
noncomputable section
namespace Parallel228

variable {I : Type} {M : CoxeterMatrix I} {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ}
  {a b c d z : RootSpace I} {D : Set (RootSpace I)} {s t : ℝ}

theorem gram (u : a ∈ SignedRoots M) (v : b ∈ SignedRoots M) (g : z ∈ SignedRoots M)
    (e : s • a + t • b = z) : s^2 + t^2 + cartanForm M a b * s * t = 1 := by
  have n := signedRoots_cartanForm_self g
  rw [← e,cartanForm_add_left,cartanForm_smul_left,cartanForm_smul_left,
    cartanForm_add_right,cartanForm_add_right,cartanForm_smul_right,
    cartanForm_smul_right,cartanForm_smul_right,cartanForm_smul_right,
    signedRoots_cartanForm_self u,signedRoots_cartanForm_self v,
    cartanForm_symm M b a] at n
  linarith

theorem scalar (k x y : ℝ) (hu : 0 < s) (hv : 0 < t)
    (u : -1 ≤ x ∧ x ≤ 1) (v : -1 ≤ y ∧ y ≤ 1)
    (f : s*x + t*y = 2) (n : s^2 + t^2 + k*s*t = 1)
    (b : k = -2 ∨ -1 ≤ k) (p : k = -2 → x+y=0) :
    s = 1 ∧ t = 1 ∧ x = 1 ∧ y = 1 := by
  rcases b with e|e
  · have l := p e
    rw [e] at n
    have r : (s-t-1)*(s-t+1) = 0 := by linarith
    have w : (s-t)*x = 2 := by rw [sub_mul]; nlinarith [congrArg (fun q => t*q) l]
    rcases mul_eq_zero.mp r with i|i
    · rw [show s-t = 1 by linarith] at w
      linarith
    rw [show s-t = -1 by linarith] at w
    linarith
  have st : 2 ≤ s+t := by
    linarith [mul_le_mul_of_nonneg_left u.2 hu.le,mul_le_mul_of_nonneg_left v.2 hv.le]
  have low : 0 ≤ (k+1)*s*t := mul_nonneg (mul_nonneg (by linarith) hu.le) hv.le
  have a : s+t = 2 := by nlinarith [sq_nonneg (s-t)]
  have l : s = t := by nlinarith [sq_nonneg (s-t),congrArg (fun q : ℝ => q^2) a]
  have ss : s = 1 := by linarith
  have tt : t = 1 := by linarith
  rw [ss,tt] at f
  exact ⟨ss,tt,by linarith,by linarith⟩

theorem off_sum (ps : IsPosSemidef M) (sl : IsSimplyLaced M)
    (u : c ∈ SignedRoots M) (v : d ∈ SignedRoots M) (g : z ∈ SignedRoots M)
    (hs : 0 < s) (ht : 0 < t) (e : s • c + t • d = z)
    (j : -1 ≤ cartanForm M z c ∧ cartanForm M z c ≤ 1)
    (l : -1 ≤ cartanForm M z d ∧ cartanForm M z d ≤ 1) :
    c + d = z ∧ cartanForm M z c = 1 ∧ cartanForm M z d = 1 := by
  have f : s * cartanForm M z c + t * cartanForm M z d = 2 := by
    rw [← cartanForm_smul_right,← cartanForm_smul_right,← cartanForm_add_right,e,
      signedRoots_cartanForm_self g]
  have b : cartanForm M c d = -2 ∨ -1 ≤ cartanForm M c d := by
    rcases signedRoots_cartanForm_cases sl ps u v with a|a|a|a|a
    · exact .inl a
    all_goals right; linarith
  have p : cartanForm M c d = -2 → cartanForm M z c + cartanForm M z d = 0 := by
    intro k
    rw [← cartanForm_add_right,cartanForm_symm]
    exact (mem_radical_iff_orth ps _).mp ((signedRoots_add_mem_radical_iff u v).mp k) z
  obtain ⟨rfl,rfl,x,y⟩ := scalar _ _ _ hs ht j l f (gram u v g e) b p
  exact ⟨by simpa using e,x,y⟩

end Parallel228

end

/-! ### Legs -/

/-! Descend a decomposition on one string to a decomposition on the opposite string. The intermediate vectors stay inside the signed window even for unequal endpoint heights. -/
open Ind222.RankTwo Ind226 Ind227 Ind228 Barrier228
open scoped Classical
noncomputable section
namespace Parallel228

variable {I : Type} {M : CoxeterMatrix I} {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ}
  {a b c d z : RootSpace I} {D : Set (RootSpace I)} {s t : ℝ}

theorem pair_down (ps : IsPosSemidef M)
    (ma : a ∈ SignedRoots M) (mb : b ∈ SignedRoots M)
    (r : a + b ∈ radical M) (j : cartanForm M a c = 1) :
    cartanForm M b (c-a) = 1 := by
  have n := (mem_radical_iff_orth ps _).mp r c
  rw [cartanForm_add_left] at n
  rw [cartanForm_sub_right,cartanForm_symm M b a,
    (signedRoots_add_mem_radical_iff ma mb).mpr r]
  linarith

theorem leg (o : Oriented (window M w H) D)
    (ma : a ∈ D) (mc : c ∈ D) (md : d ∈ D) (pa : 0 < w a)
    (ea : Extreme D a) (j : cartanForm M a c = 1)
    (g : w a < w (c+d)) : c-a ∈ D := by
  have u := o.sub ma
  have v := o.sub mc
  have z : c-a ∈ SignedRoots M := by
    rw [sub_eq_add_neg]
    apply signedRoots_add_mem_of_cartanForm_eq_neg_one v.1 (signedRoots_neg u.1)
    rw [cartanForm_neg_right,cartanForm_symm,j]
  have bd : |w (c-a)| ≤ H := by
    rw [map_add] at g
    rw [map_sub]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (o.sub md).2).2],
      by linarith [(abs_le.mp v.2).2]⟩
  apply (o.choose _ ⟨z,bd⟩).resolve_right
  intro l
  have e := (ea c mc _ l 1 1 one_pos one_pos (by module)).1
  have bad := signedRoots_cartanForm_self u.1
  rw [e] at j
  linarith

theorem shifted_sum (ps : IsPosSemidef M)
    (ma : a ∈ SignedRoots M) (mc : c ∈ SignedRoots M) (md : d ∈ SignedRoots M)
    (r : a+b ∈ radical M) (x : cartanForm M a c = 1) (y : cartanForm M a d = 1)
    (e : c+d = a + s • (a+b)) : c-a + (d-a) ∈ SignedRoots M := by
  have j := congrArg (fun q => cartanForm M q c) e
  rw [cartanForm_add_left,cartanForm_add_left,cartanForm_smul_left,
    (mem_radical_iff_orth ps _).mp r c,signedRoots_cartanForm_self mc,
    cartanForm_symm M d c] at j
  have sub : ∀ v ∈ SignedRoots M, cartanForm M a v = 1 → v - a ∈ SignedRoots M := by
    intro v m l
    rw [sub_eq_add_neg]
    apply signedRoots_add_mem_of_cartanForm_eq_neg_one m (signedRoots_neg ma)
    rw [cartanForm_neg_right,cartanForm_symm,l]
  apply signedRoots_add_mem_of_cartanForm_eq_neg_one (sub c mc x) (sub d md y)
  rw [cartanForm_sub_left,cartanForm_sub_right,cartanForm_sub_right,cartanForm_symm M c a,
    signedRoots_cartanForm_self ma]
  linarith

theorem short_side (o : Oriented (window M w H) D)
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b) (eb : Extreme D b)
    (i : c ∈ D) (j : d ∈ D) (t : cartanForm M b c = 1)
    (z : c+d ∈ SignedRoots M) (e : c+d = s • (a+b) - a) (p : 0 < s) (q : s ≤ 1) :
    False := by
  rcases q.eq_or_lt with q|q
  · have u : c+d = b := by rw [e,q]; module
    have y := (eb c i d j 1 1 one_pos one_pos (by simpa using u)).1
    rw [y,signedRoots_cartanForm_self (o.sub mb).1] at t
    norm_num at t
  have m : |w (c+d)| ≤ H := by
    rw [e,map_sub,map_smul,smul_eq_mul,map_add]
    have l := mul_pos p (add_pos pa pb)
    have h := mul_lt_of_lt_one_left (add_pos pa pb) q
    exact abs_le.mpr ⟨by linarith [(abs_le.mp (o.sub ma).2).2],
      by linarith [(abs_le.mp (o.sub mb).2).2]⟩
  have k : c+d ∈ D := by
    simpa using o.closed c i d j 1 1 one_pos one_pos (by simpa using (show c+d ∈ window M w H from ⟨z,m⟩))
  have eq : s⁻¹ • (c+d) + (s⁻¹-1) • a = b := by
    rw [e,smul_sub,inv_smul_smul₀ p.ne']
    module
  have y := eb _ k _ ma _ _ (inv_pos.mpr p)
    (sub_pos.mpr ((one_lt_inv₀ p).mpr q)) eq
  have h := y.1
  rw [e,y.2] at h
  have n := congrArg w h
  rw [map_sub,map_smul,smul_eq_mul,map_add] at n
  nlinarith

end Parallel228

end

/-! ### MinusTwo -/

/-! Two opposite projected endpoints. An outside decomposition descends by subtracting the first endpoint from each leg and exchanging the endpoints. This proof uses neither a classification of affine diagrams nor a list of string periods. -/
open Ind222.RankTwo Ind226 Ind227 Ind228 Barrier228
open scoped Classical
noncomputable section
namespace Parallel228

variable {I : Type} {M : CoxeterMatrix I} {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ}
  {a b c d z : RootSpace I} {D : Set (RootSpace I)} {s t : ℝ}

theorem no_chain (ps : IsPosSemidef M) (o : Oriented (window M w H) D)
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (r : a + b ∈ radical M)
    (mc : c ∈ D) (md : d ∈ D) (x : cartanForm M a c = 1) (y : cartanForm M a d = 1)
    (e : c+d = a + s • (a+b)) (p : 0 < s) (n : ℕ) (u : s < n) : False := by
  induction n generalizing a b c d s with
  | zero => norm_num at u; linarith
  | succ n ih =>
    have g : w a < w (c+d) := by
      rw [e,map_add,map_smul,smul_eq_mul,map_add]
      exact lt_add_of_pos_right _ (mul_pos p (add_pos pa pb))
    have i := leg o ma mc md pa ea x g
    have j := leg o ma md mc pa ea y (by rwa [add_comm d c])
    have m := (o.sub ma).1
    have k := (o.sub mb).1
    have l := pair_down ps m k r x
    have h := pair_down ps m k r y
    have t : c-a + (d-a) = s • (a+b) - a := by
      calc
        _ = (c+d)-a-a := by module
        _ = _ := by rw [e]; module
    rcases le_or_gt s 1 with q|q
    · exact short_side o ma mb pa pb eb i j l
        (shifted_sum ps m (o.sub mc).1 (o.sub md).1 r x y e) t p q
    exact ih mb ma pb pa eb ea (by rw [add_comm]; exact r) i j l h
      (show c-a + (d-a) = b + (s-1) • (b+a) by rw [t]; module)
      (sub_pos.mpr q) (by push_cast at u; linarith)

theorem one_ray [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (o : Oriented (window M w H) D)
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (r : a + b ∈ radical M)
    (mc : c ∈ D) (md : d ∈ D) (hs : 0 < s) (ht : 0 < t)
    (e : s • c + t • d = z) (m : z ∈ window M w H) {k : ℝ} (p : 0 < k)
    (eq : z = a + k • (a+b)) : Plane a b c ∧ Plane a b d := by
  by_contra v
  have hn : a+b ≠ 0 := by
    intro g
    have y := congrArg w g
    rw [map_add,map_zero] at y
    linarith
  have plane : Plane a b z := ⟨1+k,k,by rw [eq]; module⟩
  obtain ⟨i,j⟩ := reduce_plane plane e hs ht v
  have l : ∀ u, cartanForm M z u = cartanForm M a u := by
    intro u
    rw [eq,cartanForm_add_left,cartanForm_smul_left,(mem_radical_iff_orth ps _).mp r u,
      mul_zero,add_zero]
  have low := side_bound conn ps sl hn r (o.sub ma).1 (o.sub mc).1 i
  have high := side_bound conn ps sl hn r (o.sub ma).1 (o.sub md).1 j
  rw [← l] at low high
  obtain ⟨f,x,y⟩ := off_sum ps sl (o.sub mc).1 (o.sub md).1 m.1 hs ht e low high
  rw [l] at x y
  obtain ⟨n,u⟩ := exists_nat_gt k
  exact no_chain ps o ma mb pa pb ea eb r mc md x y (f.trans eq) p n u

theorem minus_two_plane [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (o : Oriented (window M w H) D)
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -2)
    (mc : c ∈ D) (md : d ∈ D) (hs : 0 < s) (ht : 0 < t)
    (e : s • c + t • d = z) (m : z ∈ window M w H) {i j : ℝ} (hi : 0 < i)
    (hj : 0 < j) (eq : i • a + j • b = z) : Plane a b c ∧ Plane a b d := by
  have n := gram (o.sub ma).1 (o.sub mb).1 m.1 eq
  rw [ab] at n
  have r := (signedRoots_add_mem_radical_iff (o.sub ma).1 (o.sub mb).1).mp ab
  have h : (i-j-1)*(i-j+1) = 0 := by linarith
  rcases mul_eq_zero.mp h with y|y
  · exact one_ray conn ps sl o ma mb pa pb ea eb r mc md hs ht e m hj
      (by rw [← eq,show i = j+1 by linarith]; module)
  have f := one_ray conn ps sl o mb ma pb pa eb ea (by rw [add_comm]; exact r)
    mc md hs ht e m hi (by rw [← eq,show j = i+1 by linarith]; module)
  exact ⟨swap.mp f.1,swap.mp f.2⟩

end Parallel228

end

/-! ### Caps -/

/-! It remains to check the case of two roots with pairing minus one. The angular argument handles both endpoints and the remaining possible pairings. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Ind226 Ind227 Ind228 Barrier228
variable {I : Type} {M : CoxeterMatrix I} {w : Lin I} {H : ℝ}
  {a b z : V I} {G D : Set (V I)}

def cap (M : CoxeterMatrix I) (w : Lin I) (H : ℝ) : Set (V I) :=
  {u ∈ positiveRoots M | w u ≤ H}

theorem mirror (wp : ∀ a ∈ positiveRoots M, 0 < w a) :
    both (cap M w H) = window M w H := by
  ext a
  constructor
  · rintro (⟨m,h⟩|⟨m,h⟩)
    · exact ⟨.inl m,by rwa [abs_of_pos (wp _ m)]⟩
    have n := wp _ m
    rw [map_neg] at n h
    exact ⟨.inr m,by rwa [abs_of_neg (neg_pos.mp n)]⟩
  rintro ⟨(m|m),h⟩
  · exact .inl ⟨m,(abs_le.mp h).2⟩
  exact .inr ⟨m,by rw [map_neg]; linarith [(abs_le.mp h).1]⟩

theorem interior_pair (r : Reduced G) (ma : a ∈ G) (mb : b ∈ G)
    (m : z ∈ arc G a b) (na : z ≠ a) (nb : z ≠ b) :
    ∃ i j : ℝ, 0 < i ∧ 0 < j ∧ i • a + j • b = z := by
  obtain ⟨mz,t,⟨p,q⟩,c,u,e⟩ := m
  have i : t < 1 := q.lt_of_ne (fun h => nb (r.2 z mz b mb c u (by simpa [ray,h] using e)))
  have j : 0 < t := p.lt_of_ne (fun h => na (r.2 z mz a ma c u (by simpa [ray,← h] using e)))
  exact ⟨c*(1-t),c*t,mul_pos u (sub_pos.mpr i),mul_pos u j,by
    rw [← smul_smul,← smul_smul,← smul_add]; exact e.symm⟩

def Oblique (M : CoxeterMatrix I) (w : Lin I) (H : ℝ) : Prop :=
  ∀ (D : Set (V I)), Oriented (window M w H) D →
    ∀ a b, a ∈ D → b ∈ D → 0 < w a → 0 < w b → Extreme D a → Extreme D b →
    cartanForm M a b = -1 → a+b ∈ window M w H →
    ∀ c d, c ∈ D → d ∈ D → ∀ s t : ℝ, 0 < s → 0 < t → s • c + t • d = a+b →
      Plane a b c ∧ Plane a b d

theorem cap_flat [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    (ob : Oblique M w H) (o : Oriented (window M w H) D)
    (ua : a ∈ cap M w H) (ub : b ∈ cap M w H) (ne : a ≠ b)
    (ma : a ∈ D) (mb : b ∈ D) (ea : Extreme D a) (eb : Extreme D b) :
    FlatArc (cap M w H) D a b := by
  intro c mc d md s t p q m
  let z := s • c + t • d
  by_cases i : z = a
  · obtain ⟨rfl,rfl⟩ := ea _ mc _ md s t p q i
    exact ⟨⟨1,0,by simp⟩,⟨1,0,by simp⟩⟩
  by_cases j : z = b
  · obtain ⟨rfl,rfl⟩ := eb _ mc _ md s t p q j
    exact ⟨⟨0,1,by simp⟩,⟨0,1,by simp⟩⟩
  have red := restrict_red (rooted_red M) (show cap M w H ⊆ positiveRoots M from fun _ m => m.1)
  obtain ⟨i',j',x,y,e⟩ := interior_pair red ua ub m i j
  have pa := wp _ ua.1
  have pb := wp _ ub.1
  have h : z ∈ window M w H := by rw [← mirror wp]; exact .inl m.1
  rcases triple_classify_of_posSemidef_simplyLaced (M := M) sl ps ua.1 ub.1 m.1.1 x y e with
    ⟨ab,rfl,rfl⟩|⟨ab,_⟩|⟨ab,_⟩
  · rw [one_smul,one_smul] at e
    exact ob D o a b ma mb pa pb ea eb ab (e.symm ▸ h) c d mc md s t p q e.symm
  · have l := Parallel228.nonpos o ma mb pa pb ne ea eb ab.le
    linarith
  exact Parallel228.minus_two_plane conn ps sl o ma mb pa pb ea eb ab mc md p q rfl h x y e

theorem cap_polygon [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    (ob : Oblique M w H) : Polygon (cap M w H) := by
  have sub : cap M w H ⊆ positiveRoots M := fun _ h => h.1
  apply flat_polygon (signed_red sub) w (fun _ m => wp _ (sub m))
  intro D o a m b n i
  rw [mirror wp] at o
  exact cap_flat conn ps sl wp ob o m n i

end Mosaic228

end

/-! ### Cofinal -/

/-! Bounded ordinary height gives finitely many integral vectors. Confluence for these windows supplies all joins, computed by closing unions, without a chamber classification. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Ind226 Ind227
variable {I : Type} {M : CoxeterMatrix I}

theorem coordinate_le {a : V I} (m : a ∈ positiveRoots M) (i : I) :
    a i ≤ altitude I a := by
  change a i ≤ ∑ j ∈ a.support, a j
  by_cases n : a i = 0
  · rw [n]
    exact Finset.sum_nonneg (fun j _ => m.1 j)
  exact Finset.single_le_sum (f := fun j => a j) (fun j _ => m.1 j)
    (Finsupp.mem_support_iff.mpr n)

theorem finite_cap [Fintype I] (sl : IsSimplyLaced M) (H : ℝ) :
    (cap M (altitude I) H).Finite := by
  let J := Set.Icc (0 : ℤ) ⌊H⌋
  let _ : Finite J := (Set.finite_Icc _ _).to_subtype
  let embed : (I → J) → (I → ℝ) := fun x i => ((x i).val : ℝ)
  let coord : V I → (I → ℝ) := fun a i => a i
  have bd : Set.MapsTo coord (cap M (altitude I) H) (Set.range embed) := by
    intro a m
    have d : ∀ i, ∃ z : J, a i = (z.val : ℝ) := by
      intro i
      obtain ⟨k,e⟩ := positiveRoots_int_coords (M := M) sl m.1 i
      have u : (0 : ℝ) ≤ k := e ▸ m.1.1 i
      have v : (k : ℝ) ≤ H := e ▸ (coordinate_le (M := M) m.1 i).trans m.2
      exact ⟨⟨k,by exact_mod_cast u,Int.le_floor.mpr v⟩,e⟩
    choose x eq using d
    exact ⟨x,funext (fun i => (eq i).symm)⟩
  exact Set.Finite.of_injOn bd (fun a _ b _ e => Finsupp.ext (fun i => congrFun e i))
    (Set.finite_range embed)

theorem cap_join [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (ob : ∀ H, Oblique M (altitude I) H) :
    ExactJoins (positiveRoots M) ∧ FiniteTests (positiveRoots M) := by
  apply affine_join conn ps sl
  intro K b k
  obtain ⟨H,d⟩ := (k.image (altitude I)).bddAbove
  have f := finite_cap sl H
  have sub : cap M (altitude I) H ⊆ positiveRoots M := fun _ h => h.1
  refine ⟨_,sub,f,fun _ m => ⟨b m,d ⟨_,m,rfl⟩⟩,?_⟩
  exact (cap_polygon conn ps sl (altitude_pos (M := M)) (ob H)).confluent f
    (restrict_red (rooted_red M) sub)

end Mosaic228

end

/-! ### The adjacent case -/

noncomputable section

open scoped Classical
open Ind222.RankTwo Ind226 Ind227 Ind228 Barrier228

namespace Ind228

variable {I : Type} {M : CoxeterMatrix I}

private lemma signed_triple_classify_local (hSL : IsSimplyLaced M) (hPSD : IsPosSemidef M)
    {u v z : RootSpace I} (hu : u ∈ SignedRoots M) (hv : v ∈ SignedRoots M)
    (hz : z ∈ SignedRoots M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hcomb : a • u + b • v = z) :
    (cartanForm M u v = -1 ∧ a = 1 ∧ b = 1) ∨
    (cartanForm M u v = 2 ∧ u - v ∈ radical M ∧ a + b = 1) ∨
    (cartanForm M u v = -2 ∧ u + v ∈ radical M ∧ (a - b = 1 ∨ b - a = 1)) := by
  have hint : ∀ {x y : RootSpace I}, x ∈ SignedRoots M → y ∈ SignedRoots M →
      ∃ k : ℤ, -2 ≤ k ∧ k ≤ 2 ∧ cartanForm M x y = (k : ℝ) := by
    intro x y hx hy
    rcases signedRoots_cartanForm_cases hSL hPSD hx hy with h | h | h | h | h
    · exact ⟨-2, by omega, by omega, by norm_num [h]⟩
    · exact ⟨-1, by omega, by omega, by norm_num [h]⟩
    · exact ⟨0, by omega, by omega, by norm_num [h]⟩
    · exact ⟨1, by omega, by omega, by norm_num [h]⟩
    · exact ⟨2, by omega, by omega, by norm_num [h]⟩
  obtain ⟨k, hk_lo, hk_hi, hk⟩ := hint hu hv
  obtain ⟨r, hr_lo, hr_hi, hr⟩ := hint hu hz
  obtain ⟨s, hs_lo, hs_hi, hs⟩ := hint hv hz
  have huu := signedRoots_cartanForm_self hu
  have hvv := signedRoots_cartanForm_self hv
  have hzz := signedRoots_cartanForm_self hz
  have hr_eq : 2 * a + (k : ℝ) * b = (r : ℝ) := by
    have h1 : cartanForm M u z = cartanForm M u (a • u + b • v) := congrArg (cartanForm M u) hcomb.symm
    rw [cartanForm_add_right, cartanForm_smul_right, cartanForm_smul_right, huu, hk, hr] at h1
    linarith
  have hs_eq : (k : ℝ) * a + 2 * b = (s : ℝ) := by
    have h1 : cartanForm M v z = cartanForm M v (a • u + b • v) := congrArg (cartanForm M v) hcomb.symm
    rw [cartanForm_add_right, cartanForm_smul_right, cartanForm_smul_right,
      cartanForm_symm M v u, hvv, hk, hs] at h1
    linarith
  have hnorm : a ^ 2 + (k : ℝ) * a * b + b ^ 2 = 1 := by
    have h1 : cartanForm M z z = cartanForm M (a • u + b • v) (a • u + b • v) := by rw [hcomb]
    rw [cartanForm_add_left, cartanForm_add_right, cartanForm_add_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_smul_left, cartanForm_smul_right,
      cartanForm_symm M v u, huu, hvv, hk, hzz] at h1
    linarith
  have hk_cases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl
  · right; right
    have hkv : cartanForm M u v = -2 := by simpa using hk
    have hrad : u + v ∈ radical M := (signedRoots_add_mem_radical_iff hu hv).mp hkv
    have hsq : (a - b) ^ 2 = 1 := by push_cast at hnorm; linarith
    have hab : a - b = 1 ∨ b - a = 1 := by
      have hfac : (a - b - 1) * (a - b + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; linarith
      · right; linarith
    exact ⟨hkv, hrad, hab⟩
  · left
    have hkv : cartanForm M u v = -1 := by simpa using hk
    push_cast at hr_eq hs_eq hnorm
    have hlin_z : r ^ 2 + r * s + s ^ 2 = 3 := by
      exact_mod_cast (by nlinarith : (r : ℝ) ^ 2 + r * s + s ^ 2 = 3)
    have h3a_z : 0 < 2 * r + s := by exact_mod_cast (by linarith : (0 : ℝ) < 2 * r + s)
    have h3b_z : 0 < r + 2 * s := by exact_mod_cast (by linarith : (0 : ℝ) < r + 2 * s)
    have hrs : r = 1 ∧ s = 1 := by
      have hr_c : r = -2 ∨ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 2 := by omega
      have hs_c : s = -2 ∨ s = -1 ∨ s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases hr_c with rfl | rfl | rfl | rfl | rfl <;>
        rcases hs_c with rfl | rfl | rfl | rfl | rfl <;> omega
    rcases hrs with ⟨rfl, rfl⟩
    push_cast at hr_eq hs_eq
    exact ⟨hkv, by linarith, by linarith⟩
  · exfalso
    push_cast at hr_eq hs_eq hnorm
    have hsq_z : r ^ 2 + s ^ 2 = 4 := by exact_mod_cast (by nlinarith : (r : ℝ) ^ 2 + s ^ 2 = 4)
    have hr_pos : 0 < r := by exact_mod_cast (by linarith : (0 : ℝ) < r)
    have hs_pos : 0 < s := by exact_mod_cast (by linarith : (0 : ℝ) < s)
    have hr_c : r = 1 ∨ r = 2 := by omega
    have hs_c : s = 1 ∨ s = 2 := by omega
    rcases hr_c with rfl | rfl <;> rcases hs_c with rfl | rfl <;> omega
  · exfalso
    push_cast at hr_eq hs_eq hnorm
    have hsq_z : r ^ 2 - r * s + s ^ 2 = 3 := by
      exact_mod_cast (by nlinarith : (r : ℝ) ^ 2 - r * s + s ^ 2 = 3)
    have h3a_z : 0 < 2 * r - s := by exact_mod_cast (by linarith : (0 : ℝ) < 2 * r - s)
    have h3b_z : 0 < 2 * s - r := by exact_mod_cast (by linarith : (0 : ℝ) < 2 * s - r)
    have hr_pos : 0 < r := by exact_mod_cast (by linarith : (0 : ℝ) < r)
    have hs_pos : 0 < s := by exact_mod_cast (by linarith : (0 : ℝ) < s)
    have hr_c : r = 1 ∨ r = 2 := by omega
    have hs_c : s = 1 ∨ s = 2 := by omega
    rcases hr_c with rfl | rfl <;> rcases hs_c with rfl | rfl <;> omega
  · right; left
    have hkv : cartanForm M u v = 2 := by simpa using hk
    have hrad : u - v ∈ radical M := (signedRoots_sub_mem_radical_iff hu hv).mp hkv
    have hsq : (a + b) ^ 2 = 1 := by push_cast at hnorm; linarith
    exact ⟨hkv, hrad, by nlinarith⟩

private lemma window_neg {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ} {v : RootSpace I}
    (hv : v ∈ window M w H) : -v ∈ window M w H :=
  ⟨signedRoots_neg hv.1, by rw [map_neg, abs_neg]; exact hv.2⟩

private lemma w_pos_of_pos_coords [Fintype I] (w : RootSpace I →ₗ[ℝ] ℝ)
    (wp : ∀ a ∈ positiveRoots M, 0 < w a) [Nonempty I]
    {v : RootSpace I} (hv : ∀ i : I, 0 < v i) : 0 < w v := by
  have hdecomp : v = ∑ i : I, v i • simpleRoot i := by
    ext j
    simp [simpleRoot_eq_single]
  rw [hdecomp, map_sum]
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [map_smul, smul_eq_mul]
  exact mul_pos (hv i) (wp (simpleRoot i) (simpleRoot_mem_positiveRoots M i))

private lemma w_ne_zero_of_rad_ne_zero [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    {v : RootSpace I} (hv : v ∈ radical M) (hne : v ≠ 0) : w v ≠ 0 := by
  have : Nonempty I := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hne (Finsupp.ext fun i => (IsEmpty.false i).elim)
  rcases rad_strict_sign_of_connected_posSemidef conn ps hv hne with hp | hn
  · exact (w_pos_of_pos_coords w wp hp).ne'
  · have hpos : 0 < w (-v) := w_pos_of_pos_coords w wp (fun i => by simp [hn i])
    rw [map_neg] at hpos
    linarith

private lemma window_finite [Fintype I] (sl : IsSimplyLaced M)
    (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a) (H : ℝ) :
    (window M w H).Finite := by
  by_cases hI : IsEmpty I
  · have hsub : window M w H ⊆ ∅ := by
      intro v hv
      exact signedRoots_ne_zero hv.1 (Finsupp.ext fun i => (IsEmpty.false i).elim)
    exact Set.finite_empty.subset hsub
  · have : Nonempty I := not_isEmpty_iff.mp hI
    have hmin_ex : ∃ m : ℝ, 0 < m ∧ ∀ i : I, m ≤ w (simpleRoot i) := by
      obtain ⟨i₀, _, hle⟩ := Finset.exists_min_image Finset.univ
        (fun i : I => w (simpleRoot i)) Finset.univ_nonempty
      exact ⟨w (simpleRoot i₀), wp _ (simpleRoot_mem_positiveRoots M i₀),
        fun i => hle i (Finset.mem_univ i)⟩
    obtain ⟨m, hm_pos, hm_le⟩ := hmin_ex
    let N : ℕ := Nat.floor (max H 0 / m)
    have hpos_fin : {v ∈ positiveRoots M | w v ≤ H}.Finite := by
      have hbound : ∀ r : {v ∈ positiveRoots M | w v ≤ H}, ∀ i : I,
          ∃ n : Fin (N + 1), r.val i = (n.val : ℝ) := by
        intro ⟨r, hrpos, hrH⟩ i
        obtain ⟨z, hz⟩ := positiveRoots_int_coords sl hrpos i
        have hnn : 0 ≤ r i := hrpos.1 i
        have hz_nn : 0 ≤ z := by rw [hz] at hnn; exact_mod_cast hnn
        have hr_decomp : r = ∑ j : I, r j • simpleRoot j := by
          ext k; simp [simpleRoot_eq_single]
        have hwr : m * r i ≤ w r := by
          have hterm : m * r i ≤ r i * w (simpleRoot i) := by
            have := hm_le i; nlinarith
          have hsum : r i * w (simpleRoot i) ≤ ∑ j : I, r j * w (simpleRoot j) :=
            Finset.single_le_sum
              (fun j _ => mul_nonneg (hrpos.1 j) (wp _ (simpleRoot_mem_positiveRoots M j)).le)
              (Finset.mem_univ i)
          have hweq : w r = ∑ j : I, r j * w (simpleRoot j) := by
            conv_lhs => rw [hr_decomp]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
          linarith
        have hri_le : r i ≤ max H 0 / m :=
          (le_div_iff₀ hm_pos).mpr (by linarith [le_max_left H 0])
        have hz_le : (z.toNat : ℝ) ≤ max H 0 / m := by
          have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz_nn
          rwa [hcast, ← hz]
        refine ⟨⟨z.toNat, Nat.lt_succ_of_le (Nat.le_floor hz_le)⟩, ?_⟩
        rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hz_nn).symm
      let φ : {v ∈ positiveRoots M | w v ≤ H} → (I → Fin (N + 1)) := fun r i => (hbound r i).choose
      have hinj : Function.Injective φ := by
        intro r₁ r₂ heq
        apply Subtype.ext; ext i
        have h1 := (hbound r₁ i).choose_spec
        have h2 := (hbound r₂ i).choose_spec
        have hφ : φ r₁ i = φ r₂ i := congrFun heq i
        change (hbound r₁ i).choose = (hbound r₂ i).choose at hφ
        rw [h1, h2, hφ]
      exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)
    have hsub : window M w H ⊆
        {v ∈ positiveRoots M | w v ≤ H} ∪ Neg.neg '' {v ∈ positiveRoots M | w v ≤ H} := by
      intro v ⟨hvR, hvH⟩
      rcases hvR with hp | hn
      · left
        refine ⟨hp, ?_⟩
        rw [abs_of_pos (wp v hp)] at hvH; exact hvH
      · right
        refine ⟨-v, ⟨hn, ?_⟩, neg_neg v⟩
        have h1 := wp (-v) hn
        rw [map_neg] at h1
        rw [abs_of_neg (by linarith)] at hvH
        rw [map_neg]; exact hvH
    exact (hpos_fin.union (hpos_fin.image Neg.neg)).subset hsub

private lemma signedRoots_sub_of_cf_one {x y : RootSpace I}
    (hx : x ∈ SignedRoots M) (hy : y ∈ SignedRoots M) (hcf : cartanForm M x y = 1) :
    y - x ∈ SignedRoots M := by
  have heq : rootReflect M x y = y - x := by
    unfold rootReflect; rw [hcf, one_smul]
  rw [← heq]
  exact signedRoots_rootReflect_mem hx hy

private lemma signedRoots_sub_two_of_cf_two {x y : RootSpace I}
    (hx : x ∈ SignedRoots M) (hy : y ∈ SignedRoots M) (hcf : cartanForm M x y = 2) :
    y - (2 : ℝ) • x ∈ SignedRoots M := by
  have heq : rootReflect M x y = y - (2 : ℝ) • x := by
    unfold rootReflect; rw [hcf]
  rw [← heq]
  exact signedRoots_rootReflect_mem hx hy

private lemma signedRoots_add_two_of_cf_neg_two {x y : RootSpace I}
    (hx : x ∈ SignedRoots M) (hy : y ∈ SignedRoots M) (hcf : cartanForm M x y = -2) :
    (2 : ℝ) • x + y ∈ SignedRoots M := by
  have heq : rootReflect M x y = (2 : ℝ) • x + y := by
    unfold rootReflect; rw [hcf]; module
  rw [← heq]
  exact signedRoots_rootReflect_mem hx hy

private lemma plane_comm {a b c : RootSpace I} (h : Plane a b c) : Plane b a c := by
  obtain ⟨r, t, heq⟩ := h
  exact ⟨t, r, by rw [add_comm]; exact heq⟩

private lemma plane_a (a b : RootSpace I) : Plane a b a := ⟨1, 0, by simp⟩
private lemma plane_b (a b : RootSpace I) : Plane a b b := ⟨0, 1, by simp⟩
private lemma plane_ab (a b : RootSpace I) : Plane a b (a + b) := ⟨1, 1, by simp⟩

-- ============================================================================
-- TYPE I: c + d = a + b
-- ============================================================================

private lemma kill_typeI_one_zero {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ} {D : Set (RootSpace I)}
    (o : Oriented (window M w H) D) {a b x y : RootSpace I}
    (ma : a ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b)
    (mx : x ∈ D) (my : y ∈ D) (hxy : x + y = a + b)
    (hnx : ¬ Plane a b x) (hny : ¬ Plane a b y)
    (hax : cartanForm M a x = 1) : False := by
  have hSa := o.sub ma; have hSx := o.sub mx; have hSy := o.sub my
  have hrR : x - a ∈ SignedRoots M := signedRoots_sub_of_cf_one hSa.1 hSx.1 hax
  have hwx : |w x| ≤ H := hSx.2
  have hwy : |w y| ≤ H := hSy.2
  have hwxy : w x + w y = w a + w b := by have := congrArg w hxy; simpa [map_add] using this
  have hrH : |w (x - a)| ≤ H := by
    rw [map_sub, abs_le]; rw [abs_le] at hwx hwy
    constructor <;> linarith
  rcases o.choose (x - a) ⟨hrR, hrH⟩ with hrD | hnrD
  · have hcomb_b : (1 : ℝ) • y + (1 : ℝ) • (x - a) = b := by
      calc (1 : ℝ) • y + (1 : ℝ) • (x - a) = (x + y) - a := by module
        _ = (a + b) - a := by rw [hxy]
        _ = b := by module
    exact hny ((eb y my (x - a) hrD 1 1 zero_lt_one zero_lt_one hcomb_b).1 ▸ plane_b a b)
  · have hcomb_a : (1 : ℝ) • x + (1 : ℝ) • (-(x - a)) = a := by module
    exact hnx ((ea x mx (-(x - a)) hnrD 1 1 zero_lt_one zero_lt_one hcomb_a).1 ▸ plane_a a b)

private lemma kill_typeI_two_neg {w : RootSpace I →ₗ[ℝ] ℝ} {H : ℝ} {D : Set (RootSpace I)}
    (o : Oriented (window M w H) D) {p q x y : RootSpace I}
    (mp : p ∈ D) (hwp : 0 < w p) (hwq : 0 < w q)
    (ep : Extreme D p) (eq : Extreme D q)
    (mem : p + q ∈ window M w H)
    (mx : x ∈ D) (my : y ∈ D) (hxy : x + y = p + q)
    (hnx : ¬ Plane p q x)
    (hpx : cartanForm M p x = 2) (hpy : cartanForm M p y = -1)
    (hlt : w p < w x) : False := by
  have hSp := o.sub mp; have hSx := o.sub mx; have hSy := o.sub my
  have hwpH : w p ≤ H := by have h := hSp.2; rwa [abs_of_pos hwp] at h
  have hwpq_pos : 0 < w (p + q) := by rw [map_add]; linarith
  have hwpqH : w (p + q) ≤ H := by have h := mem.2; rwa [abs_of_pos hwpq_pos] at h
  have hwx_le : |w x| ≤ H := hSx.2
  have hwy_le : |w y| ≤ H := hSy.2
  rw [abs_le] at hwx_le hwy_le
  have hwxy : w x + w y = w p + w q := by have := congrArg w hxy; simpa [map_add] using this
  have hrR : p + y ∈ SignedRoots M :=
    signedRoots_add_mem_of_cartanForm_eq_neg_one hSp.1 hSy.1 hpy
  have hrH : |w (p + y)| ≤ H := by
    rw [map_add, abs_le]
    have hw_pq : w (p + q) = w p + w q := map_add w p q
    constructor <;> linarith
  have hrS : (1 : ℝ) • p + (1 : ℝ) • y ∈ window M w H := by
    rw [one_smul, one_smul]; exact ⟨hrR, hrH⟩
  have hrD : p + y ∈ D := by
    simpa only [one_smul] using o.closed p mp y my 1 1 zero_lt_one zero_lt_one hrS
  have hpR : x - (2 : ℝ) • p ∈ SignedRoots M :=
    signedRoots_sub_two_of_cf_two hSp.1 hSx.1 hpx
  have hpH : |w (x - (2 : ℝ) • p)| ≤ H := by
    rw [map_sub, map_smul, smul_eq_mul, abs_le]
    constructor <;> linarith
  rcases o.choose (x - (2 : ℝ) • p) ⟨hpR, hpH⟩ with hpD | hnpD
  · have hcomb_q : (1 : ℝ) • (p + y) + (1 : ℝ) • (x - (2 : ℝ) • p) = q := by
      calc (1 : ℝ) • (p + y) + (1 : ℝ) • (x - (2 : ℝ) • p) = (x + y) - p := by module
        _ = (p + q) - p := by rw [hxy]
        _ = q := by module
    have hqeq := eq (p + y) hrD (x - (2 : ℝ) • p) hpD 1 1 zero_lt_one zero_lt_one hcomb_q
    rw [hqeq.1, hqeq.2, one_smul] at hcomb_q
    have hw := congrArg w hcomb_q
    rw [map_add] at hw
    linarith
  · have hcomb_p : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-(x - (2 : ℝ) • p)) = p := by module
    exact hnx ((ep x mx (-(x - (2 : ℝ) • p)) hnpD (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) hcomb_p).1 ▸ plane_a p q)

private lemma kill_typeI [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    {H : ℝ} {D : Set (RootSpace I)} (o : Oriented (window M w H) D)
    {a b c d : RootSpace I}
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -1)
    (mem : a + b ∈ window M w H)
    (mc : c ∈ D) (md : d ∈ D) (hsum_eq : c + d = a + b)
    (hnc : ¬ Plane a b c) (hnd : ¬ Plane a b d) : False := by
  have hS_a := o.sub ma; have hS_b := o.sub mb
  have hS_c := o.sub mc; have hS_d := o.sub md
  have hu_cf_a : cartanForm M (a + b) a = 1 := by
    rw [cartanForm_add_left, signedRoots_cartanForm_self hS_a.1, cartanForm_symm, ab]; ring
  have hu_cf_b : cartanForm M (a + b) b = 1 := by
    rw [cartanForm_add_left, ab, signedRoots_cartanForm_self hS_b.1]; ring
  have hbu : cartanForm M b (a + b) = 1 := by rw [cartanForm_symm]; exact hu_cf_b
  have hcf_sum : cartanForm M a c + cartanForm M a d = 1 := by
    rw [← cartanForm_add_right, hsum_eq, cartanForm_symm, hu_cf_a]
  have hcases_ac := signedRoots_cartanForm_cases sl ps hS_a.1 hS_c.1
  have hcases_ad := signedRoots_cartanForm_cases sl ps hS_a.1 hS_d.1
  rcases hcases_ac with hac | hac | hac | hac | hac
  · rcases hcases_ad with had | had | had | had | had <;> linarith
  · have had : cartanForm M a d = 2 := by linarith
    have hrad : d - a ∈ radical M :=
      (signedRoots_sub_mem_radical_iff hS_d.1 hS_a.1).mp (by rw [cartanForm_symm]; exact had)
    have hne : d - a ≠ 0 := fun h0 => hnd ((sub_eq_zero.mp h0) ▸ plane_a a b)
    have hwne : w (d - a) ≠ 0 := w_ne_zero_of_rad_ne_zero conn ps w wp hrad hne
    rw [map_sub] at hwne
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hwne) with hlt | hgt
    · have hwcd : w c + w d = w a + w b := by have := congrArg w hsum_eq; simpa [map_add] using this
      have hbd : cartanForm M b d = -1 := by
        have h2 := (mem_radical_iff_orth ps (d - a)).mp hrad b
        rw [cartanForm_sub_left, ab] at h2
        rw [cartanForm_symm]; linarith
      have hbc : cartanForm M b c = 2 := by
        have h1 : cartanForm M b (c + d) = cartanForm M b (a + b) := congrArg (cartanForm M b) hsum_eq
        rw [cartanForm_add_right, hbd, hbu] at h1; linarith
      exact kill_typeI_two_neg o mb pb pa eb ea (by rw [add_comm]; exact mem) mc md
        (by rw [hsum_eq, add_comm]) (fun h => hnc (plane_comm h)) hbc hbd (by linarith)
    · exact kill_typeI_two_neg o ma pa pb ea eb mem md mc (by rw [add_comm]; exact hsum_eq)
        hnd had hac hgt
  · exact kill_typeI_one_zero o ma pa pb ea eb md mc (by rw [add_comm]; exact hsum_eq) hnd hnc (by linarith)
  · exact kill_typeI_one_zero o ma pa pb ea eb mc md hsum_eq hnc hnd hac
  · have had : cartanForm M a d = -1 := by linarith
    have hrad : c - a ∈ radical M :=
      (signedRoots_sub_mem_radical_iff hS_c.1 hS_a.1).mp (by rw [cartanForm_symm]; exact hac)
    have hne : c - a ≠ 0 := fun h0 => hnc ((sub_eq_zero.mp h0) ▸ plane_a a b)
    have hwne : w (c - a) ≠ 0 := w_ne_zero_of_rad_ne_zero conn ps w wp hrad hne
    rw [map_sub] at hwne
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hwne) with hlt | hgt
    · have hwcd : w c + w d = w a + w b := by have := congrArg w hsum_eq; simpa [map_add] using this
      have hbc : cartanForm M b c = -1 := by
        have h2 := (mem_radical_iff_orth ps (c - a)).mp hrad b
        rw [cartanForm_sub_left, ab] at h2
        rw [cartanForm_symm]; linarith
      have hbd : cartanForm M b d = 2 := by
        have h1 : cartanForm M b (c + d) = cartanForm M b (a + b) := congrArg (cartanForm M b) hsum_eq
        rw [cartanForm_add_right, hbc, hbu] at h1; linarith
      exact kill_typeI_two_neg o mb pb pa eb ea (by rw [add_comm]; exact mem) md mc
        (by rw [add_comm, hsum_eq, add_comm]) (fun h => hnd (plane_comm h)) hbd hbc (by linarith)
    · exact kill_typeI_two_neg o ma pa pb ea eb mem mc md hsum_eq hnc hac had hgt

-- ============================================================================
-- TYPE II: x = (a + b) + l₁ • δ, y = (a + b) - l₂ • δ with l₁, l₂ > 0
-- ============================================================================

private lemma kill_typeII_neg (ps : IsPosSemidef M)
    (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    {H : ℝ} {D : Set (RootSpace I)} (o : Oriented (window M w H) D)
    {a b δ x y p : RootSpace I} {l₁ l₂ : ℝ}
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -1)
    (hδ_rad : δ ∈ radical M) (hwδ_pos : 0 < w δ)
    (my : y ∈ D) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl_lt : l₁ < l₂)
    (hx : x = (a + b) + l₁ • δ) (hy : y = (a + b) - l₂ • δ)
    (hwxH : w x ≤ H) (hwy_lo : -H ≤ w y) (hwy_neg : w y < 0)
    (hu₁D : x - a ∈ D) (hu₁_eq : x - a = b + l₁ • δ)
    (hpR : p ∈ SignedRoots M) (hpH : |w p| ≤ H)
    (hp_eq : p = (a + b) - l₁ • δ) (hwp_le : w p ≤ 0) : False := by
  have hS_a := o.sub ma; have hS_b := o.sub mb; have hSy := o.sub my
  have hau : cartanForm M a (a + b) = 1 := by
    rw [cartanForm_add_right, signedRoots_cartanForm_self hS_a.1, ab]; ring
  have hbu : cartanForm M b (a + b) = 1 := by
    rw [cartanForm_add_right, cartanForm_symm, ab, signedRoots_cartanForm_self hS_b.1]; ring
  have hδL : ∀ v, cartanForm M δ v = 0 := (mem_radical_iff_orth ps δ).mp hδ_rad
  have hδR : ∀ v, cartanForm M v δ = 0 := fun v => by rw [cartanForm_symm]; exact hδL v
  have hwx_eq : w x = w (a + b) + l₁ * w δ := by
    rw [hx, map_add w (a + b), map_smul, smul_eq_mul]
  have hwp_eq : w p = w (a + b) - l₁ * w δ := by
    rw [hp_eq, map_sub w (a + b), map_smul, smul_eq_mul]
  have hwp_neg : w p < 0 := by
    rcases lt_or_eq_of_le hwp_le with hlt | heq
    · exact hlt
    · exfalso
      rcases hpR with hp | hn
      · linarith [wp p hp]
      · have := wp (-p) hn; rw [map_neg] at this; linarith
  have hq₁_eq : a + (-p) = l₁ • δ - b := by rw [hp_eq]; module
  have hq₂_eq : b + (-p) = l₁ • δ - a := by rw [hp_eq]; module
  have ha_np : cartanForm M a (-p) = -1 := by
    simp only [cartanForm_neg_right, hp_eq, cartanForm_sub_right,
      cartanForm_smul_right, hδR, hau]; ring
  have hb_np : cartanForm M b (-p) = -1 := by
    simp only [cartanForm_neg_right, hp_eq, cartanForm_sub_right,
      cartanForm_smul_right, hδR, hbu]; ring
  have hq₁R : a + (-p) ∈ SignedRoots M :=
    signedRoots_add_mem_of_cartanForm_eq_neg_one hS_a.1 (signedRoots_neg hpR) ha_np
  have hq₂R : b + (-p) ∈ SignedRoots M :=
    signedRoots_add_mem_of_cartanForm_eq_neg_one hS_b.1 (signedRoots_neg hpR) hb_np
  have hq₁H : |w (a + (-p))| ≤ H := by
    rw [hq₁_eq, map_sub, map_smul, smul_eq_mul, abs_le]
    constructor <;> linarith [map_add w a b]
  have hq₂H : |w (b + (-p))| ≤ H := by
    rw [hq₂_eq, map_sub, map_smul, smul_eq_mul, abs_le]
    constructor <;> linarith [map_add w a b]
  rcases o.choose p ⟨hpR, hpH⟩ with hpD | hnpD
  · have hnq₁D : -(a + (-p)) ∈ D := by
      rcases o.choose (a + (-p)) ⟨hq₁R, hq₁H⟩ with hq₁D | hnq₁D
      · exfalso
        have hpa := (ea p hpD (a + (-p)) hq₁D 1 1 zero_lt_one zero_lt_one (by module)).1
        linarith [congrArg w hpa]
      · exact hnq₁D
    have hcomb_b : (1 / 2 : ℝ) • (x - a) + (1 / 2 : ℝ) • (-(a + (-p))) = b := by
      rw [hu₁_eq, hq₁_eq]; module
    have hu₁b := (eb (x - a) hu₁D (-(a + (-p))) hnq₁D (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) hcomb_b).1
    have h1 := congrArg w (hu₁_eq.symm.trans hu₁b)
    rw [map_add, map_smul, smul_eq_mul] at h1
    linarith [mul_pos hl₁ hwδ_pos]
  · have hq₂S : (1 : ℝ) • b + (1 : ℝ) • (-p) ∈ window M w H := by
      rw [one_smul, one_smul]; exact ⟨hq₂R, hq₂H⟩
    have hq₂D : b + (-p) ∈ D := by
      simpa only [one_smul] using o.closed b mb (-p) hnpD 1 1 zero_lt_one zero_lt_one hq₂S
    have hq₂_ny : cartanForm M (b + (-p)) (-y) = 1 := by
      simp only [hq₂_eq, hy, cartanForm_neg_right, cartanForm_sub_left, cartanForm_sub_right,
        cartanForm_smul_left, cartanForm_smul_right, hδL, hδR, hau]
      ring
    have hzR : (-y) - (b + (-p)) ∈ SignedRoots M :=
      signedRoots_sub_of_cf_one hq₂R (signedRoots_neg hSy.1) hq₂_ny
    have hz_eq : (-y) - (b + (-p)) = (l₂ - l₁) • δ - b := by
      rw [hy, hq₂_eq]; module
    have hzH : |w ((-y) - (b + (-p)))| ≤ H := by
      rw [map_sub, map_neg, abs_le]
      have hq₂_pos : 0 < w (b + (-p)) := by
        rw [hq₂_eq, map_sub, map_smul, smul_eq_mul]; linarith [map_add w a b]
      have hq₂_le : w (b + (-p)) ≤ H := by rwa [abs_of_pos hq₂_pos] at hq₂H
      constructor <;> linarith
    rcases o.choose ((-y) - (b + (-p))) ⟨hzR, hzH⟩ with hzD | hnzD
    · have hny_comb : (1 : ℝ) • ((-y) - (b + (-p))) + (1 : ℝ) • (b + (-p)) = -y := by module
      have hnyD : -y ∈ D := by
        have h := o.closed ((-y) - (b + (-p))) hzD (b + (-p)) hq₂D 1 1 zero_lt_one zero_lt_one
          (by rw [hny_comb]; exact window_neg hSy)
        rwa [hny_comb] at h
      exact o.no y my hnyD
    · have hcomb_b : ((l₂ - l₁) / l₂) • (x - a) + (l₁ / l₂) • (-((-y) - (b + (-p)))) = b := by
        rw [hu₁_eq, hz_eq]
        have hne0 : l₂ ≠ 0 := hl₂.ne'
        have h1 : (l₂ - l₁) / l₂ + l₁ / l₂ = 1 := by field_simp [hne0]; ring
        have h2 : (l₂ - l₁) / l₂ * l₁ + l₁ / l₂ * (-(l₂ - l₁)) = 0 := by field_simp [hne0]; ring
        calc
          ((l₂ - l₁) / l₂) • (b + l₁ • δ) + (l₁ / l₂) • (-((l₂ - l₁) • δ - b))
            = ((l₂ - l₁) / l₂ + l₁ / l₂) • b +
              ((l₂ - l₁) / l₂ * l₁ + l₁ / l₂ * (-(l₂ - l₁))) • δ := by module
          _ = (1 : ℝ) • b + (0 : ℝ) • δ := by rw [h1, h2]
          _ = b := by simp
      have hu₁b := (eb (x - a) hu₁D (-((-y) - (b + (-p)))) hnzD ((l₂ - l₁) / l₂) (l₁ / l₂)
        (div_pos (sub_pos.mpr hl_lt) hl₂) (div_pos hl₁ hl₂) hcomb_b).1
      have h1 := congrArg w (hu₁_eq.symm.trans hu₁b)
      rw [map_add, map_smul, smul_eq_mul] at h1
      linarith [mul_pos hl₁ hwδ_pos]

private lemma kill_typeII_core (ps : IsPosSemidef M)
    (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    {H : ℝ} {D : Set (RootSpace I)} (o : Oriented (window M w H) D)
    {a b δ x y : RootSpace I} {l₁ l₂ : ℝ}
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -1)
    (mem : a + b ∈ window M w H)
    (hδ_rad : δ ∈ radical M) (hwδ_pos : 0 < w δ)
    (mx : x ∈ D) (my : y ∈ D) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hx : x = (a + b) + l₁ • δ) (hy : y = (a + b) - l₂ • δ) : False := by
  have hS_a := o.sub ma; have hS_b := o.sub mb
  have hSx := o.sub mx; have hSy := o.sub my
  have hwaH : w a ≤ H := by have h := hS_a.2; rwa [abs_of_pos pa] at h
  have hwu_pos : 0 < w (a + b) := by rw [map_add]; linarith
  have hwuH : w (a + b) ≤ H := by have h := mem.2; rwa [abs_of_pos hwu_pos] at h
  have hu_cf_a : cartanForm M (a + b) a = 1 := by
    rw [cartanForm_add_left, signedRoots_cartanForm_self hS_a.1, cartanForm_symm, ab]; ring
  have hu_cf_b : cartanForm M (a + b) b = 1 := by
    rw [cartanForm_add_left, ab, signedRoots_cartanForm_self hS_b.1]; ring
  have hau : cartanForm M a (a + b) = 1 := by rw [cartanForm_symm]; exact hu_cf_a
  have hbu : cartanForm M b (a + b) = 1 := by rw [cartanForm_symm]; exact hu_cf_b
  have hδL : ∀ v, cartanForm M δ v = 0 := (mem_radical_iff_orth ps δ).mp hδ_rad
  have hδR : ∀ v, cartanForm M v δ = 0 := fun v => by rw [cartanForm_symm]; exact hδL v
  have hwx_eq : w x = w (a + b) + l₁ * w δ := by
    rw [hx, map_add w (a + b), map_smul, smul_eq_mul]
  have hwy_eq : w y = w (a + b) - l₂ * w δ := by
    rw [hy, map_sub w (a + b), map_smul, smul_eq_mul]
  have hwx_pos : 0 < w x := by nlinarith
  have hwxH : w x ≤ H := by have h := hSx.2; rwa [abs_of_pos hwx_pos] at h
  have hwy_le : |w y| ≤ H := hSy.2; rw [abs_le] at hwy_le
  have hax : cartanForm M a x = 1 := by
    simp only [hx, cartanForm_add_right, cartanForm_smul_right, hδR, hau]; ring
  have hay : cartanForm M a y = 1 := by
    simp only [hy, cartanForm_sub_right, cartanForm_smul_right, hδR, hau]; ring
  -- u₁ = x - a = b + l₁ • δ ∈ D
  have hu₁R : x - a ∈ SignedRoots M := signedRoots_sub_of_cf_one hS_a.1 hSx.1 hax
  have hu₁_eq : x - a = b + l₁ • δ := by rw [hx]; module
  have hu₁H : |w (x - a)| ≤ H := by
    rw [abs_le]
    constructor
    · rw [hu₁_eq, map_add, map_smul, smul_eq_mul]; nlinarith
    · rw [map_sub]; linarith
  have hu₁D : x - a ∈ D := by
    rcases o.choose (x - a) ⟨hu₁R, hu₁H⟩ with h | hn
    · exact h
    · exfalso
      have hxa := (ea x mx (-(x - a)) hn 1 1 zero_lt_one zero_lt_one (by module)).1
      have h1 := congrArg w hxa
      rw [hwx_eq, map_add] at h1
      nlinarith
  by_cases hfit : |w (y - a)| ≤ H
  · -- Covers both w y > 0 AND l₁ ≥ l₂!
    have hr₁R : y - a ∈ SignedRoots M := signedRoots_sub_of_cf_one hS_a.1 hSy.1 hay
    have hr₁_eq : y - a = b - l₂ • δ := by rw [hy]; module
    rcases o.choose (y - a) ⟨hr₁R, hfit⟩ with hr₁D | hnr₁D
    · have hl12 : 0 < l₁ + l₂ := add_pos hl₁ hl₂
      have hcomb_b : (l₁ / (l₁ + l₂)) • (y - a) + (l₂ / (l₁ + l₂)) • (x - a) = b := by
        rw [hr₁_eq, hu₁_eq]
        have hne0 : l₁ + l₂ ≠ 0 := hl12.ne'
        have h1 : l₁ / (l₁ + l₂) + l₂ / (l₁ + l₂) = 1 := by field_simp [hne0]
        have h2 : l₁ / (l₁ + l₂) * (-l₂) + l₂ / (l₁ + l₂) * l₁ = 0 := by field_simp [hne0]; ring
        calc
          (l₁ / (l₁ + l₂)) • (b - l₂ • δ) + (l₂ / (l₁ + l₂)) • (b + l₁ • δ)
            = (l₁ / (l₁ + l₂) + l₂ / (l₁ + l₂)) • b +
              (l₁ / (l₁ + l₂) * (-l₂) + l₂ / (l₁ + l₂) * l₁) • δ := by module
          _ = (1 : ℝ) • b + (0 : ℝ) • δ := by rw [h1, h2]
          _ = b := by simp
      have hu₁b := (eb (y - a) hr₁D (x - a) hu₁D (l₁ / (l₁ + l₂)) (l₂ / (l₁ + l₂))
        (div_pos hl₁ hl12) (div_pos hl₂ hl12) hcomb_b).2
      have h1 := congrArg w (hu₁_eq.symm.trans hu₁b)
      rw [map_add, map_smul, smul_eq_mul] at h1
      nlinarith
    · have hya := (ea y my (-(y - a)) hnr₁D 1 1 zero_lt_one zero_lt_one (by module)).1
      have h1 : cartanForm M (a + b) y = cartanForm M (a + b) a := congrArg (cartanForm M (a + b)) hya
      simp only [hy, cartanForm_sub_right, cartanForm_smul_right, hδR,
        signedRoots_cartanForm_self mem.1, hu_cf_a] at h1
      norm_num at h1
  · -- Otherwise w y < 0 AND l₁ < l₂!
    have hwy_neg : w y < 0 := by
      by_contra hnn; push Not at hnn
      apply hfit
      rw [map_sub, abs_le]
      constructor <;> linarith
    have hl_lt : l₁ < l₂ := by
      by_contra hge; push Not at hge
      apply hfit
      rw [map_sub, abs_le]
      constructor
      · nlinarith [map_add w a b]
      · linarith
    -- Reflect u across x: p = 2•(a+b) - x = (a+b) - l₁•δ ∈ S
    have hux : cartanForm M (a + b) x = 2 := by
      simp only [hx, cartanForm_add_right, cartanForm_smul_right, hδR,
        signedRoots_cartanForm_self mem.1]; ring
    have hpR : (2 : ℝ) • (a + b) - x ∈ SignedRoots M := by
      have h := signedRoots_sub_two_of_cf_two mem.1 hSx.1 hux
      have heq : -(x - (2 : ℝ) • (a + b)) = (2 : ℝ) • (a + b) - x := by module
      rw [← heq]; exact signedRoots_neg h
    have hp_eq : (2 : ℝ) • (a + b) - x = (a + b) - l₁ • δ := by rw [hx]; module
    have hpH : |w ((2 : ℝ) • (a + b) - x)| ≤ H := by
      rw [map_sub, map_smul, smul_eq_mul, abs_le]
      have hwx_gt : w (a + b) < w x := by nlinarith
      constructor <;> linarith
    set p := (2 : ℝ) • (a + b) - x
    have hwp_eq : w p = w (a + b) - l₁ * w δ := by
      rw [hp_eq, map_sub w (a + b), map_smul, smul_eq_mul]
    by_cases hwp_pos : 0 < w p
    · -- Subcase w p > 0
      rcases o.choose p ⟨hpR, hpH⟩ with hpD | hnpD
      · have hap : cartanForm M a p = 1 := by
          simp only [show p = (a + b) - l₁ • δ from hp_eq,
            cartanForm_sub_right, cartanForm_smul_right, hδR, hau]; ring
        have hr₁R : p - a ∈ SignedRoots M := signedRoots_sub_of_cf_one hS_a.1 hpR hap
        have hr₁H : |w (p - a)| ≤ H := by
          rw [map_sub, abs_le]
          have hwpH : w p ≤ H := by rwa [abs_of_pos hwp_pos] at hpH
          constructor <;> linarith
        rcases o.choose (p - a) ⟨hr₁R, hr₁H⟩ with hr₁D | hnr₁D
        · have hcomb_b : (1 / 2 : ℝ) • (p - a) + (1 / 2 : ℝ) • (x - a) = b := by
            rw [show p = (a + b) - l₁ • δ from hp_eq, hu₁_eq]; module
          have hu₁b := (eb (p - a) hr₁D (x - a) hu₁D (1 / 2) (1 / 2) (by norm_num) (by norm_num) hcomb_b).2
          have h1 := congrArg w (hu₁_eq.symm.trans hu₁b)
          rw [map_add, map_smul, smul_eq_mul] at h1; nlinarith
        · have hpa := (ea p hpD (-(p - a)) hnr₁D 1 1 zero_lt_one zero_lt_one (by module)).1
          have h1 := congrArg (cartanForm M (a + b)) hpa
          simp only [show p = (a + b) - l₁ • δ from hp_eq,
            cartanForm_sub_right, cartanForm_smul_right, hδR,
            signedRoots_cartanForm_self mem.1, hu_cf_a] at h1
          norm_num at h1
      · have hd_sub : 0 < l₂ - l₁ := sub_pos.mpr hl_lt
        have hcomb_nx : ((l₂ + l₁) / (l₂ - l₁)) • (-p) + ((2 * l₁) / (l₂ - l₁)) • y = -x := by
          rw [show p = (a + b) - l₁ • δ from hp_eq, hy, hx]
          have hne0 : l₂ - l₁ ≠ 0 := hd_sub.ne'
          have h1 : (l₂ + l₁) / (l₂ - l₁) * (-1) + (2 * l₁) / (l₂ - l₁) * 1 = -1 := by
            field_simp [hne0]; ring
          have h2 : (l₂ + l₁) / (l₂ - l₁) * l₁ + (2 * l₁) / (l₂ - l₁) * (-l₂) = -l₁ := by
            field_simp [hne0]; ring
          calc
            ((l₂ + l₁) / (l₂ - l₁)) • (-((a + b) - l₁ • δ)) + ((2 * l₁) / (l₂ - l₁)) • ((a + b) - l₂ • δ)
              = ((l₂ + l₁) / (l₂ - l₁) * (-1) + (2 * l₁) / (l₂ - l₁) * 1) • (a + b) +
                ((l₂ + l₁) / (l₂ - l₁) * l₁ + (2 * l₁) / (l₂ - l₁) * (-l₂)) • δ := by module
            _ = (-1 : ℝ) • (a + b) + (-l₁) • δ := by rw [h1, h2]
            _ = -((a + b) + l₁ • δ) := by module
        have hnxD : -x ∈ D := by
          have h := o.closed (-p) hnpD y my
            ((l₂ + l₁) / (l₂ - l₁)) ((2 * l₁) / (l₂ - l₁))
            (div_pos (add_pos hl₂ hl₁) hd_sub) (div_pos (by linarith) hd_sub)
            (by rw [hcomb_nx]; exact window_neg hSx)
          rwa [hcomb_nx] at h
        exact o.no x mx hnxD
    · exact kill_typeII_neg ps w wp o ma mb pa pb ea eb ab hδ_rad hwδ_pos
        my hl₁ hl₂ hl_lt hx hy hwxH hwy_le.1 hwy_neg hu₁D hu₁_eq hpR hpH hp_eq (not_lt.mp hwp_pos)

-- ============================================================================
-- TYPE III: (τ + 1) • x + τ • y = a + b, x + y = μ • δ
-- ============================================================================

private lemma kill_typeIII_neg (ps : IsPosSemidef M)
    (w : RootSpace I →ₗ[ℝ] ℝ) {H : ℝ} {D : Set (RootSpace I)} (o : Oriented (window M w H) D)
    {a b δ x y : RootSpace I} {k₁ k₂ : ℝ}
    (ma : a ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -1)
    (hδ_rad : δ ∈ radical M) (hwδ_pos : 0 < w δ)
    (mx : x ∈ D) (my : y ∈ D) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hx' : x = (a + b) + k₁ • δ) (hy' : y = -(a + b) - (k₁ + k₂) • δ) : False := by
  have hS_a := o.sub ma; have hSx := o.sub mx; have hSy := o.sub my
  have hwu_pos : 0 < w (a + b) := by rw [map_add]; linarith
  have hau : cartanForm M a (a + b) = 1 := by
    rw [cartanForm_add_right, signedRoots_cartanForm_self hS_a.1, ab]; ring
  have hδL : ∀ v, cartanForm M δ v = 0 := (mem_radical_iff_orth ps δ).mp hδ_rad
  have hδR : ∀ v, cartanForm M v δ = 0 := fun v => by rw [cartanForm_symm]; exact hδL v
  have hax : cartanForm M a x = 1 := by
    simp only [hx', cartanForm_add_right, cartanForm_smul_right, hδR, hau]; ring
  have hay : cartanForm M a y = -1 := by
    simp only [hy', cartanForm_sub_right, cartanForm_neg_right, cartanForm_smul_right, hδR, hau]; ring
  have hu₁R : x - a ∈ SignedRoots M := signedRoots_sub_of_cf_one hS_a.1 hSx.1 hax
  have hu₁_eq : x - a = b + k₁ • δ := by rw [hx']; module
  have hwx_eq : w x = w (a + b) + k₁ * w δ := by
    rw [hx', map_add w (a + b), map_smul, smul_eq_mul]
  have hwx_pos : 0 < w x := by nlinarith
  have hwxH : w x ≤ H := by have h := hSx.2; rwa [abs_of_pos hwx_pos] at h
  have hu₁H : |w (x - a)| ≤ H := by
    rw [abs_le]
    constructor
    · rw [hu₁_eq, map_add, map_smul, smul_eq_mul]; nlinarith
    · rw [map_sub]; linarith
  have hu₁D : x - a ∈ D := by
    rcases o.choose (x - a) ⟨hu₁R, hu₁H⟩ with h | hn
    · exact h
    · exfalso
      have hxa := (ea x mx (-(x - a)) hn 1 1 zero_lt_one zero_lt_one (by module)).1
      have h1 := congrArg w hxa
      rw [hwx_eq, map_add] at h1; nlinarith
  have hz₁R : a + y ∈ SignedRoots M :=
    signedRoots_add_mem_of_cartanForm_eq_neg_one hS_a.1 hSy.1 hay
  have hz₁_eq : a + y = -b - (k₁ + k₂) • δ := by rw [hy']; module
  have hwy_eq : w y = -w (a + b) - (k₁ + k₂) * w δ := by
    rw [hy', map_sub, map_neg, map_smul, smul_eq_mul]
  have hwy_neg : w y < 0 := by nlinarith
  have hwyH : -w y ≤ H := by have h := hSy.2; rwa [abs_of_neg hwy_neg] at h
  have hz₁H : |w (a + y)| ≤ H := by
    rw [abs_le]
    constructor
    · rw [map_add]; linarith
    · rw [hz₁_eq, map_sub, map_neg, map_smul, smul_eq_mul]; nlinarith
  have hz₁S : (1 : ℝ) • a + (1 : ℝ) • y ∈ window M w H := by
    rw [one_smul, one_smul]; exact ⟨hz₁R, hz₁H⟩
  have hz₁D : a + y ∈ D := by
    simpa only [one_smul] using o.closed a ma y my 1 1 zero_lt_one zero_lt_one hz₁S
  have hcomb_b : ((k₁ + k₂) / k₂) • (x - a) + (k₁ / k₂) • (a + y) = b := by
    rw [hu₁_eq, hz₁_eq]
    have hne0 : k₂ ≠ 0 := hk₂.ne'
    have h1 : (k₁ + k₂) / k₂ + k₁ / k₂ * (-1) = 1 := by field_simp [hne0]; ring
    have h2 : (k₁ + k₂) / k₂ * k₁ + k₁ / k₂ * (-(k₁ + k₂)) = 0 := by field_simp [hne0]; ring
    calc
      ((k₁ + k₂) / k₂) • (b + k₁ • δ) + (k₁ / k₂) • (-b - (k₁ + k₂) • δ)
        = ((k₁ + k₂) / k₂ + k₁ / k₂ * (-1)) • b +
          ((k₁ + k₂) / k₂ * k₁ + k₁ / k₂ * (-(k₁ + k₂))) • δ := by module
      _ = (1 : ℝ) • b + (0 : ℝ) • δ := by rw [h1, h2]
      _ = b := by simp
  have hu₁b := (eb (x - a) hu₁D (a + y) hz₁D ((k₁ + k₂) / k₂) (k₁ / k₂)
    (div_pos (add_pos hk₁ hk₂) hk₂) (div_pos hk₁ hk₂) hcomb_b).1
  have h1 := congrArg w (hu₁_eq.symm.trans hu₁b)
  rw [map_add, map_smul, smul_eq_mul] at h1; nlinarith

private lemma kill_typeIII_finish (ps : IsPosSemidef M)
    (w : RootSpace I →ₗ[ℝ] ℝ) {H : ℝ} {D : Set (RootSpace I)} (o : Oriented (window M w H) D)
    {u δ d₀ p₁ p₂ : RootSpace I} {M₀ l₁ l₂ : ℝ}
    (mem : u ∈ window M w H) (hδ_rad : δ ∈ radical M) (hwδ_pos : 0 < w δ)
    (md₀ : d₀ ∈ D) (hM₀_pos : 0 < M₀) (hd₀_eq : d₀ = -u + M₀ • δ)
    (mp₁ : p₁ ∈ D) (mp₂ : p₂ ∈ D) (hwp₁ : 0 < w p₁) (hwp₂ : 0 < w p₂)
    (ep₁ : Extreme D p₁) (ep₂ : Extreme D p₂)
    (hp12 : p₁ + p₂ = u) (hle_w : w p₂ ≤ w p₁)
    (hl₁_lo : M₀ / 2 ≤ l₁) (hl₁_hi : l₁ ≤ 2 * M₀ / 3) (hl12 : l₁ + l₂ = M₀)
    (hl₁D : u - l₁ • δ ∈ D) (hl₂D : u - l₂ • δ ∈ D) : False := by
  have hSp₁ := o.sub mp₁; have hSp₂ := o.sub mp₂; have hSd₀ := o.sub md₀
  have hwp₁_le : w p₁ ≤ H := by have h := hSp₁.2; rwa [abs_of_pos hwp₁] at h
  have hwp₂_le : w p₂ ≤ H := by have h := hSp₂.2; rwa [abs_of_pos hwp₂] at h
  have hwu_eq : w u = w p₁ + w p₂ := by rw [← hp12, map_add]
  have hwu_pos : 0 < w u := by linarith
  have hwuH : w u ≤ H := by have h := mem.2; rwa [abs_of_pos hwu_pos] at h
  have hM₀_bound : M₀ * w δ ≤ H + w u := by
    have h1 := (abs_le.mp hSd₀.2).2
    rw [hd₀_eq, map_add, map_neg, map_smul, smul_eq_mul] at h1; linarith
  have hwp₁_half : w u / 2 ≤ w p₁ := by linarith
  have hl₂_hi : l₂ ≤ M₀ / 2 := by linarith
  have hl₁_pos : 0 < l₁ := by linarith
  have hl₂_pos : 0 < l₂ := by linarith
  have hl₁δ : l₁ * w δ ≤ 2 / 3 * (H + w u) := by nlinarith
  have hl₂δ : l₂ * w δ ≤ 1 / 2 * (H + w u) := by nlinarith
  have hδL : ∀ v, cartanForm M δ v = 0 := (mem_radical_iff_orth ps δ).mp hδ_rad
  have hδR : ∀ v, cartanForm M v δ = 0 := fun v => by rw [cartanForm_symm]; exact hδL v
  have hp12_cf : cartanForm M p₁ p₂ = -1 := by
    have h2 : cartanForm M (p₁ + p₂) (p₁ + p₂) = 2 := by
      rw [hp12]; exact signedRoots_cartanForm_self mem.1
    rw [cartanForm_add_left, cartanForm_add_right, cartanForm_add_right,
      signedRoots_cartanForm_self hSp₁.1, signedRoots_cartanForm_self hSp₂.1,
      cartanForm_symm M p₂ p₁] at h2
    linarith
  have hcf_p1 : cartanForm M u p₁ = 1 := by
    rw [← hp12, cartanForm_add_left, signedRoots_cartanForm_self hSp₁.1,
      cartanForm_symm M p₂ p₁, hp12_cf]; ring
  have hcf_p2 : cartanForm M u p₂ = 1 := by
    rw [← hp12, cartanForm_add_left, signedRoots_cartanForm_self hSp₂.1, hp12_cf]; ring
  have hp₂_l1 : cartanForm M p₂ (u - l₁ • δ) = 1 := by
    simp only [cartanForm_sub_right, cartanForm_smul_right, hδR, cartanForm_symm M p₂ u, hcf_p2]; ring
  have hp₁_l2 : cartanForm M p₁ (u - l₂ • δ) = 1 := by
    simp only [cartanForm_sub_right, cartanForm_smul_right, hδR, cartanForm_symm M p₁ u, hcf_p1]; ring
  have hP_R : (u - l₁ • δ) - p₂ ∈ SignedRoots M :=
    signedRoots_sub_of_cf_one hSp₂.1 (o.sub hl₁D).1 hp₂_l1
  have hQ_R : (u - l₂ • δ) - p₁ ∈ SignedRoots M :=
    signedRoots_sub_of_cf_one hSp₁.1 (o.sub hl₂D).1 hp₁_l2
  have hP_eq : (u - l₁ • δ) - p₂ = p₁ - l₁ • δ := by rw [← hp12]; module
  have hQ_eq : (u - l₂ • δ) - p₁ = p₂ - l₂ • δ := by rw [← hp12]; module
  have hP_H : |w ((u - l₁ • δ) - p₂)| ≤ H := by
    rw [hP_eq, map_sub, map_smul, smul_eq_mul, abs_le]
    constructor <;> nlinarith
  have hQ_H : |w ((u - l₂ • δ) - p₁)| ≤ H := by
    rw [hQ_eq, map_sub, map_smul, smul_eq_mul, abs_le]
    constructor <;> nlinarith
  have hP_D : (u - l₁ • δ) - p₂ ∈ D := by
    rcases o.choose _ ⟨hP_R, hP_H⟩ with h | hn
    · exact h
    · exfalso
      have heq := (ep₂ _ hl₁D _ hn 1 1 zero_lt_one zero_lt_one (by module)).1
      have h1 := congrArg (cartanForm M u) heq
      simp only [cartanForm_sub_right, cartanForm_smul_right, hδR,
        signedRoots_cartanForm_self mem.1, hcf_p2] at h1
      norm_num at h1
  have hQ_D : (u - l₂ • δ) - p₁ ∈ D := by
    rcases o.choose _ ⟨hQ_R, hQ_H⟩ with h | hn
    · exact h
    · exfalso
      have heq := (ep₁ _ hl₂D _ hn 1 1 zero_lt_one zero_lt_one (by module)).1
      have h1 := congrArg (cartanForm M u) heq
      simp only [cartanForm_sub_right, cartanForm_smul_right, hδR,
        signedRoots_cartanForm_self mem.1, hcf_p1] at h1
      norm_num at h1
  have hPQ_eq : (1 : ℝ) • ((u - l₁ • δ) - p₂) + (1 : ℝ) • ((u - l₂ • δ) - p₁) = -d₀ := by
    rw [hP_eq, hQ_eq, hd₀_eq]
    calc
      (1 : ℝ) • (p₁ - l₁ • δ) + (1 : ℝ) • (p₂ - l₂ • δ) = (p₁ + p₂) - (l₁ + l₂) • δ := by module
      _ = u - M₀ • δ := by rw [hp12, hl12]
      _ = -(-u + M₀ • δ) := by module
  have hnd₀D : -d₀ ∈ D := by
    have h := o.closed _ hP_D _ hQ_D 1 1 zero_lt_one zero_lt_one
      (by rw [hPQ_eq]; exact window_neg hSd₀)
    rwa [hPQ_eq] at h
  exact o.no d₀ md₀ hnd₀D

private lemma kill_typeIII_pos [Fintype I] (ps : IsPosSemidef M) (sl : IsSimplyLaced M)
    (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    {H : ℝ} {D : Set (RootSpace I)} (o : Oriented (window M w H) D)
    {a b δ x y : RootSpace I} {τ μ : ℝ}
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -1)
    (mem : a + b ∈ window M w H)
    (hδ_rad : δ ∈ radical M) (hwδ_pos : 0 < w δ)
    (mx : x ∈ D) (my : y ∈ D) (hτ : 0 < τ) (hμ_pos : 0 < μ)
    (hx_eq : x = (a + b) - (τ * μ) • δ) (hy_eq : y = -(a + b) + ((τ + 1) * μ) • δ) : False := by
  have hS_a := o.sub ma; have hS_b := o.sub mb
  have hwu_pos : 0 < w (a + b) := by rw [map_add]; linarith
  have hwuH : w (a + b) ≤ H := by have h := mem.2; rwa [abs_of_pos hwu_pos] at h
  have hu_cf_a : cartanForm M (a + b) a = 1 := by
    rw [cartanForm_add_left, signedRoots_cartanForm_self hS_a.1, cartanForm_symm, ab]; ring
  have hu_cf_b : cartanForm M (a + b) b = 1 := by
    rw [cartanForm_add_left, ab, signedRoots_cartanForm_self hS_b.1]; ring
  have hau : cartanForm M a (a + b) = 1 := by rw [cartanForm_symm]; exact hu_cf_a
  have hδL : ∀ v, cartanForm M δ v = 0 := (mem_radical_iff_orth ps δ).mp hδ_rad
  have hδR : ∀ v, cartanForm M v δ = 0 := fun v => by rw [cartanForm_symm]; exact hδL v
  let BadD : Set (RootSpace I) :=
    {q ∈ D | ∃ Mval : ℝ, 0 < Mval ∧ q = -(a + b) + Mval • δ ∧
      ∃ α : ℝ, 0 < α ∧ α < Mval ∧ (a + b) - α • δ ∈ D}
  have hBad_fin : BadD.Finite := (window_finite sl w wp H).subset (fun _ h => o.sub h.1)
  have hBad_ne : BadD.Nonempty :=
    ⟨y, my, (τ + 1) * μ, mul_pos (by linarith) hμ_pos, hy_eq,
      τ * μ, mul_pos hτ hμ_pos, by nlinarith, hx_eq ▸ mx⟩
  obtain ⟨d₀, hd₀_mem, hd₀_min⟩ := Set.exists_min_image BadD w hBad_fin hBad_ne
  rcases hd₀_mem with ⟨md₀, M₀, hM₀_pos, hd₀_eq, α₀, hα₀_pos, hα₀_lt, hα₀_D⟩
  have hSd₀ := o.sub md₀
  have hM₀_bound : M₀ * w δ ≤ H + w (a + b) := by
    have h1 := (abs_le.mp hSd₀.2).2
    rw [hd₀_eq, map_add, map_neg, map_smul, smul_eq_mul] at h1; linarith
  have hfit_mid : ∀ γ : ℝ, 0 < γ → γ < M₀ → |w ((a + b) - γ • δ)| ≤ H := by
    intro γ hγ_pos hγ_lt
    rw [map_sub, map_smul, smul_eq_mul, abs_le]
    constructor <;> nlinarith
  have hrefl_root : ∀ α : ℝ, (a + b) - α • δ ∈ SignedRoots M →
      (a + b) - (M₀ - α) • δ ∈ SignedRoots M := by
    intro α hαR
    have ha_d₀ : cartanForm M a d₀ = -1 := by
      simp only [hd₀_eq, cartanForm_add_right, cartanForm_neg_right,
        cartanForm_smul_right, hδR, hau]; ring
    have hw₁R : a + d₀ ∈ SignedRoots M :=
      signedRoots_add_mem_of_cartanForm_eq_neg_one hS_a.1 hSd₀.1 ha_d₀
    have hw₁_eq : a + d₀ = M₀ • δ - b := by rw [hd₀_eq]; module
    have hc_w₁ : cartanForm M ((a + b) - α • δ) (a + d₀) = -1 := by
      simp only [hw₁_eq, cartanForm_sub_left, cartanForm_sub_right,
        cartanForm_smul_left, cartanForm_smul_right, hδL, hδR, hu_cf_b]; ring
    have hw₂R : ((a + b) - α • δ) + (a + d₀) ∈ SignedRoots M :=
      signedRoots_add_mem_of_cartanForm_eq_neg_one hαR hw₁R hc_w₁
    have hw₂_eq : ((a + b) - α • δ) + (a + d₀) = a + (M₀ - α) • δ := by
      rw [hw₁_eq]; module
    have hw₂_b : cartanForm M (((a + b) - α • δ) + (a + d₀)) b = -1 := by
      simp only [hw₂_eq, cartanForm_add_left, cartanForm_smul_left, hδL, ab]; ring
    have hw₃R : (((a + b) - α • δ) + (a + d₀)) + b ∈ SignedRoots M :=
      signedRoots_add_mem_of_cartanForm_eq_neg_one hw₂R hS_b.1 hw₂_b
    have hw₃_eq : (((a + b) - α • δ) + (a + d₀)) + b = (a + b) + (M₀ - α) • δ := by
      rw [hw₂_eq]; module
    have hu_w₃ : cartanForm M (a + b) ((((a + b) - α • δ) + (a + d₀)) + b) = 2 := by
      simp only [hw₃_eq, cartanForm_add_right, cartanForm_smul_right, hδR,
        signedRoots_cartanForm_self mem.1]; ring
    have hw₄R := signedRoots_sub_two_of_cf_two mem.1 hw₃R hu_w₃
    have hw₄_eq : -(((((a + b) - α • δ) + (a + d₀)) + b) - (2 : ℝ) • (a + b)) =
        (a + b) - (M₀ - α) • δ := by rw [hw₃_eq]; module
    rw [← hw₄_eq]
    exact signedRoots_neg hw₄R
  have hmin_forbid : ∀ M' α' : ℝ, 0 < α' → α' < M' → M' < M₀ →
      (a + b) - α' • δ ∈ D → -(a + b) + M' • δ ∉ D := by
    intro M' α' hα' hα'lt hM'lt hα'D hM'D
    have hmem : -(a + b) + M' • δ ∈ BadD :=
      ⟨hM'D, M', lt_trans hα' hα'lt, rfl, α', hα', hα'lt, hα'D⟩
    have hle := hd₀_min _ hmem
    rw [hd₀_eq, map_add, map_add, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hle
    nlinarith
  have hdouble : ∀ γ : ℝ, 0 < γ → 2 * γ < M₀ → (a + b) - (M₀ - γ) • δ ∈ D →
      (a + b) - (M₀ - 2 * γ) • δ ∈ D := by
    intro γ hγ h2γ hγD
    have hxR := (o.sub hγD).1
    have hcf : cartanForm M ((a + b) - (M₀ - γ) • δ) d₀ = -2 := by
      simp only [hd₀_eq, cartanForm_sub_left, cartanForm_add_right, cartanForm_neg_right,
        cartanForm_smul_left, cartanForm_smul_right, hδL, hδR, hu_cf_a, hu_cf_b]; ring
    have hnewR := signedRoots_add_two_of_cf_neg_two hxR hSd₀.1 hcf
    have hnew_eq : (2 : ℝ) • ((a + b) - (M₀ - γ) • δ) + d₀ = (a + b) - (M₀ - 2 * γ) • δ := by
      rw [hd₀_eq]; module
    rw [hnew_eq] at hnewR
    have hnewS : (a + b) - (M₀ - 2 * γ) • δ ∈ window M w H :=
      ⟨hnewR, hfit_mid (M₀ - 2 * γ) (by linarith) (by linarith)⟩
    have hcl := o.closed _ hγD d₀ md₀ 2 1 (by norm_num) zero_lt_one (by
      simpa only [one_smul, hnew_eq] using hnewS)
    simpa only [one_smul, hnew_eq] using hcl
  -- Step A: obtain γ ∈ (0, 2M₀/3] with u - (M₀ - γ)•δ ∈ D
  have hex_small : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 2 * M₀ / 3 ∧ (a + b) - (M₀ - γ) • δ ∈ D := by
    by_cases hle : M₀ - α₀ ≤ 2 * M₀ / 3
    · refine ⟨M₀ - α₀, sub_pos.mpr hα₀_lt, hle, ?_⟩
      have hsub : M₀ - (M₀ - α₀) = α₀ := by ring
      rwa [hsub]
    · push Not at hle
      have hreflS : (a + b) - (M₀ - α₀) • δ ∈ window M w H :=
        ⟨hrefl_root α₀ (o.sub hα₀_D).1, hfit_mid (M₀ - α₀) (by linarith) (by linarith)⟩
      have hreflD : (a + b) - (M₀ - α₀) • δ ∈ D := by
        rcases o.choose _ hreflS with h | hn
        · exact h
        · exfalso
          have hneg_eq : -((a + b) - (M₀ - α₀) • δ) = -(a + b) + (M₀ - α₀) • δ := by module
          rw [hneg_eq] at hn
          exact hmin_forbid (M₀ - α₀) α₀ hα₀_pos (by linarith) (by linarith) hα₀_D hn
      exact ⟨α₀, hα₀_pos, by linarith, hreflD⟩
  -- Step B: double γ into [M₀/3, 2M₀/3] via Nat.find
  have hex_mid : ∃ lam : ℝ, M₀ / 3 ≤ lam ∧ lam ≤ 2 * M₀ / 3 ∧ (a + b) - lam • δ ∈ D := by
    obtain ⟨γ, hγ_pos, hγ_le, hγD⟩ := hex_small
    have hex_n : ∃ n : ℕ, M₀ / 3 ≤ (2 : ℝ) ^ n * γ := by
      obtain ⟨n, hn⟩ := exists_nat_gt (M₀ / (3 * γ))
      refine ⟨n, ?_⟩
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      have h2 : M₀ / 3 < (n : ℝ) * γ := by
        have h3 : M₀ < (n : ℝ) * (3 * γ) := (div_lt_iff₀ (by positivity)).mp hn
        linarith
      nlinarith
    let n := Nat.find hex_n
    have hiter : ∀ k : ℕ, k ≤ n →
        (2 : ℝ) ^ k * γ ≤ 2 * M₀ / 3 ∧ (a + b) - (M₀ - (2 : ℝ) ^ k * γ) • δ ∈ D := by
      intro k
      induction k with
      | zero => intro _; simp only [pow_zero, one_mul]; exact ⟨hγ_le, hγD⟩
      | succ k ih =>
          intro hk
          have hk_lt : k < n := Nat.lt_of_succ_le hk
          have hlt_third : (2 : ℝ) ^ k * γ < M₀ / 3 := not_le.mp (Nat.find_min hex_n hk_lt)
          have ⟨_, hkD⟩ := ih hk_lt.le
          have hpow : (2 : ℝ) ^ (k + 1) * γ = 2 * ((2 : ℝ) ^ k * γ) := by rw [pow_succ]; ring
          rw [hpow]
          refine ⟨by linarith, hdouble ((2 : ℝ) ^ k * γ) (by positivity) (by linarith) hkD⟩
    have ⟨hupper, hmemD⟩ := hiter n le_rfl
    have hlower : M₀ / 3 ≤ (2 : ℝ) ^ n * γ := Nat.find_spec hex_n
    exact ⟨M₀ - (2 : ℝ) ^ n * γ, by linarith, by linarith, hmemD⟩
  -- Step C: upgrade to BOTH u - lam•δ ∈ D AND u - (M₀ - lam)•δ ∈ D
  obtain ⟨lam, hlam_lo, hlam_hi, hlamD⟩ := hex_mid
  have hcomp_D : (a + b) - (M₀ - lam) • δ ∈ D := by
    rcases lt_trichotomy lam (M₀ / 2) with hlt | heq | hgt
    · have hS' : (a + b) - (M₀ - lam) • δ ∈ window M w H :=
        ⟨hrefl_root lam (o.sub hlamD).1, hfit_mid (M₀ - lam) (by linarith) (by linarith)⟩
      rcases o.choose _ hS' with h | hn
      · exact h
      · exfalso
        have hneg_eq : -((a + b) - (M₀ - lam) • δ) = -(a + b) + (M₀ - lam) • δ := by module
        rw [hneg_eq] at hn
        exact hmin_forbid (M₀ - lam) lam (by linarith) (by linarith) (by linarith) hlamD hn
    · have hsub : M₀ - lam = lam := by linarith
      rw [hsub]; exact hlamD
    · rcases hlam_hi.eq_or_lt with heq2 | hlt2
      · have hsub : M₀ - (M₀ - lam) = lam := by ring
        have hdbl := hdouble (M₀ - lam) (by linarith) (by linarith) (by rwa [hsub])
        have heq3 : M₀ - 2 * (M₀ - lam) = M₀ - lam := by linarith
        rwa [heq3] at hdbl
      · have hsub : M₀ - (M₀ - lam) = lam := by ring
        have hα'D : (a + b) - (2 * lam - M₀) • δ ∈ D := by
          have hdbl := hdouble (M₀ - lam) (by linarith) (by linarith) (by rwa [hsub])
          have heq3 : M₀ - 2 * (M₀ - lam) = 2 * lam - M₀ := by ring
          rwa [heq3] at hdbl
        have hS' : (a + b) - (M₀ - lam) • δ ∈ window M w H :=
          ⟨hrefl_root lam (o.sub hlamD).1, hfit_mid (M₀ - lam) (by linarith) (by linarith)⟩
        rcases o.choose _ hS' with h | hn
        · exact h
        · exfalso
          have hneg_eq : -((a + b) - (M₀ - lam) • δ) = -(a + b) + (M₀ - lam) • δ := by module
          rw [hneg_eq] at hn
          exact hmin_forbid (M₀ - lam) (2 * lam - M₀) (by linarith) (by linarith)
            (by linarith) hα'D hn
  -- Step D: assign larger shift to larger of w a, w b
  by_cases hlam_half : M₀ / 2 ≤ lam
  · by_cases hwab : w b ≤ w a
    · exact kill_typeIII_finish ps w o mem hδ_rad hwδ_pos md₀ hM₀_pos hd₀_eq
        ma mb pa pb ea eb rfl hwab hlam_half hlam_hi (by ring) hlamD hcomp_D
    · exact kill_typeIII_finish ps w o mem hδ_rad hwδ_pos md₀ hM₀_pos hd₀_eq
        mb ma pb pa eb ea (add_comm _ _) (le_of_not_ge hwab)
        hlam_half hlam_hi (by ring) hlamD hcomp_D
  · push Not at hlam_half
    by_cases hwab : w b ≤ w a
    · exact kill_typeIII_finish ps w o mem hδ_rad hwδ_pos md₀ hM₀_pos hd₀_eq
        ma mb pa pb ea eb rfl hwab (by linarith) (by linarith) (by ring) hcomp_D hlamD
    · exact kill_typeIII_finish ps w o mem hδ_rad hwδ_pos md₀ hM₀_pos hd₀_eq
        mb ma pb pa eb ea (add_comm _ _) (le_of_not_ge hwab)
        (by linarith) (by linarith) (by ring) hcomp_D hlamD

private lemma kill_typeIII [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    {H : ℝ} {D : Set (RootSpace I)} (o : Oriented (window M w H) D)
    {a b x y : RootSpace I} {τ : ℝ}
    (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -1)
    (mem : a + b ∈ window M w H)
    (mx : x ∈ D) (my : y ∈ D) (hτ : 0 < τ)
    (hxy : (τ + 1) • x + τ • y = a + b) (hrad_xy : x + y ∈ radical M) : False := by
  have hne_xy : x + y ≠ 0 := fun h0 => o.no x mx (eq_neg_of_add_eq_zero_right h0 ▸ my)
  obtain ⟨δ, hδ_rad, hδ_pos, hδ_span⟩ := exists_pos_rad_generator conn ps ⟨x + y, hne_xy, hrad_xy⟩
  have : Nonempty I := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hne_xy (Finsupp.ext fun i => (IsEmpty.false i).elim)
  have hwδ_pos : 0 < w δ := w_pos_of_pos_coords w wp hδ_pos
  obtain ⟨μ, hμ⟩ := hδ_span (x + y) hrad_xy
  have hμ_ne : μ ≠ 0 := fun h0 => hne_xy (by rw [hμ, h0, zero_smul])
  have hx_eq : x = (a + b) - (τ * μ) • δ := by
    calc x = ((τ + 1) • x + τ • y) - τ • (x + y) := by module
      _ = (a + b) - τ • (μ • δ) := by rw [hxy, hμ]
      _ = (a + b) - (τ * μ) • δ := by rw [smul_smul]
  have hy_eq : y = -(a + b) + ((τ + 1) * μ) • δ := by
    calc y = (x + y) - x := by abel
      _ = μ • δ - ((a + b) - (τ * μ) • δ) := by rw [hμ, hx_eq]
      _ = -(a + b) + ((τ + 1) * μ) • δ := by module
  rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
  · exact kill_typeIII_neg ps w o ma pa pb ea eb ab hδ_rad hwδ_pos mx my
      (by nlinarith : 0 < -(τ * μ)) (neg_pos.mpr hμ_neg)
      (by rw [hx_eq]; module) (by rw [hy_eq]; module)
  · exact kill_typeIII_pos ps sl w wp o ma mb pa pb ea eb ab mem hδ_rad hwδ_pos
      mx my hτ hμ_pos hx_eq hy_eq

-- ============================================================================
-- MAIN INTERFACE THEOREM
-- ============================================================================

theorem minus_one_plane [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (w : RootSpace I →ₗ[ℝ] ℝ) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    (H : ℝ) (D : Set (RootSpace I)) (o : Oriented (window M w H) D)
    (a b : RootSpace I) (ma : a ∈ D) (mb : b ∈ D) (pa : 0 < w a) (pb : 0 < w b)
    (ea : Extreme D a) (eb : Extreme D b) (ab : cartanForm M a b = -1)
    (mem : a + b ∈ window M w H)
    (c d : RootSpace I) (mc : c ∈ D) (md : d ∈ D)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (e : s • c + t • d = a + b) :
    Plane a b c ∧ Plane a b d := by
  have hS_c := o.sub mc
  have hS_d := o.sub md
  have hplane_of_left : Plane a b c → Plane a b c ∧ Plane a b d := by
    rintro ⟨r₁, r₂, hc⟩
    refine ⟨⟨r₁, r₂, hc⟩, (1 - s * r₁) / t, (1 - s * r₂) / t, ?_⟩
    have ht0 : t ≠ 0 := ht.ne'
    have h1 : (1 - s * r₁) • a + (1 - s * r₂) • b = t • d := by
      have h2 : s • (r₁ • a + r₂ • b) + t • d = a + b := by rw [hc, e]
      calc
        (1 - s * r₁) • a + (1 - s * r₂) • b = (a + b) - s • (r₁ • a + r₂ • b) := by module
        _ = (s • (r₁ • a + r₂ • b) + t • d) - s • (r₁ • a + r₂ • b) := by rw [← h2]
        _ = t • d := by module
    have h2 := congrArg (fun q : RootSpace I => t⁻¹ • q) h1
    simp only [smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul] at h2
    simpa [div_eq_inv_mul] using h2
  have hplane_of_right : Plane a b d → Plane a b c ∧ Plane a b d := by
    rintro ⟨r₁, r₂, hd⟩
    refine ⟨⟨(1 - t * r₁) / s, (1 - t * r₂) / s, ?_⟩, ⟨r₁, r₂, hd⟩⟩
    have hs0 : s ≠ 0 := hs.ne'
    have h1 : (1 - t * r₁) • a + (1 - t * r₂) • b = s • c := by
      have h2 : s • c + t • (r₁ • a + r₂ • b) = a + b := by rw [hd, e]
      calc
        (1 - t * r₁) • a + (1 - t * r₂) • b = (a + b) - t • (r₁ • a + r₂ • b) := by module
        _ = (s • c + t • (r₁ • a + r₂ • b)) - t • (r₁ • a + r₂ • b) := by rw [← h2]
        _ = s • c := by module
    have h2 := congrArg (fun q : RootSpace I => s⁻¹ • q) h1
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul] at h2
    simpa [div_eq_inv_mul] using h2
  by_contra hnot
  have hnc : ¬ Plane a b c := fun hc => hnot (hplane_of_left hc)
  have hnd : ¬ Plane a b d := fun hd => hnot (hplane_of_right hd)
  rcases signed_triple_classify_local sl ps hS_c.1 hS_d.1 mem.1 hs ht e with
    ⟨_, rfl, rfl⟩ | ⟨_, hrad_cd, hst⟩ | ⟨_, hrad_cd, hst⟩
  · exact kill_typeI conn ps sl w wp o ma mb pa pb ea eb ab mem mc md (by simpa using e) hnc hnd
  · have hne_cd : c - d ≠ 0 := by
      intro h0
      have hceq : c = d := sub_eq_zero.mp h0
      rw [hceq, ← add_smul, hst, one_smul] at e
      exact hnd (e ▸ plane_ab a b)
    obtain ⟨δ, hδ_rad, hδ_pos, hδ_span⟩ := exists_pos_rad_generator conn ps ⟨c - d, hne_cd, hrad_cd⟩
    have : Nonempty I := by
      by_contra h; rw [not_nonempty_iff] at h
      exact hne_cd (Finsupp.ext fun i => (IsEmpty.false i).elim)
    have hwδ_pos : 0 < w δ := w_pos_of_pos_coords w wp hδ_pos
    obtain ⟨μ, hμ⟩ := hδ_span (c - d) hrad_cd
    have hμ_ne : μ ≠ 0 := fun h0 => hne_cd (by rw [hμ, h0, zero_smul])
    have hc_eq : c = (a + b) + (t * μ) • δ := by
      calc c = (s + t) • c := by rw [hst, one_smul]
        _ = (s • c + t • d) + t • (c - d) := by module
        _ = (a + b) + t • (μ • δ) := by rw [e, hμ]
        _ = (a + b) + (t * μ) • δ := by rw [smul_smul]
    have hd_eq : d = (a + b) - (s * μ) • δ := by
      calc d = (s + t) • d := by rw [hst, one_smul]
        _ = (s • c + t • d) - s • (c - d) := by module
        _ = (a + b) - s • (μ • δ) := by rw [e, hμ]
        _ = (a + b) - (s * μ) • δ := by rw [smul_smul]
    rcases lt_or_gt_of_ne hμ_ne with hneg | hpos
    · exact kill_typeII_core ps w wp o ma mb pa pb ea eb ab mem hδ_rad hwδ_pos md mc
        (mul_pos hs (neg_pos.mpr hneg)) (mul_pos ht (neg_pos.mpr hneg))
        (by rw [hd_eq]; module) (by rw [hc_eq]; module)
    · exact kill_typeII_core ps w wp o ma mb pa pb ea eb ab mem hδ_rad hwδ_pos mc md
        (mul_pos ht hpos) (mul_pos hs hpos) hc_eq hd_eq
  · rcases hst with h1 | h2
    · have hs_eq : s = t + 1 := by linarith
      rw [hs_eq] at e
      exact kill_typeIII conn ps sl w wp o ma mb pa pb ea eb ab mem mc md ht e hrad_cd
    · have ht_eq : t = s + 1 := by linarith
      rw [ht_eq, add_comm] at e
      exact kill_typeIII conn ps sl w wp o ma mb pa pb ea eb ab mem md mc hs e
        (by rw [add_comm]; exact hrad_cd)

end Ind228

end

/-! ### Simply laced arbitrary joins -/

/-! Exact arbitrary joins for connected positive-semidefinite simply-laced systems of finite rank, including all their affine cases. -/
open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Mosaic228

open Ind226 Ind227
variable {I : Type} {M : CoxeterMatrix I}

theorem all_oblique [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (w : Lin I) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    (H : ℝ) : Oblique M w H :=
  Ind228.minus_one_plane conn ps sl w wp H

theorem affine_polygon [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (w : Lin I) (wp : ∀ a ∈ positiveRoots M, 0 < w a)
    (H : ℝ) : Polygon (cap M w H) :=
  cap_polygon conn ps sl wp (all_oblique conn ps sl w wp H)

theorem exact_join [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) :
    ExactJoins (positiveRoots M) :=
  (cap_join conn ps sl (all_oblique conn ps sl (altitude I) (altitude_pos (M := M)))).1

theorem finite_test [Finite I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) :
    FiniteTests (positiveRoots M) := by
  let _ := Fintype.ofFinite I
  exact necessary (exact_join conn ps sl).ip

theorem exact_statement [Finite I] (conn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) (S : Set (Biclosed M)) :
    ∃ z : Biclosed M, IsLUB S z ∧ ∀ W, ClosedInRoots (positiveRoots M) W →
      (∀ x ∈ S, x.val ⊆ W) → z.val ⊆ W := by
  let _ := Fintype.ofFinite I
  exact exact_join conn ps sl S

end Mosaic228

end

/-! ### Colors -/

noncomputable section

open scoped Classical
open Ind222.RankTwo Ind226 Ind227

namespace Ind228

section Helpers

variable {I : Type} {M : CoxeterMatrix I}

private def Adj (M : CoxeterMatrix I) (a b : I) : Prop := a ≠ b ∧ M a b ≠ 2

private lemma adj_symm {a b : I} (h : Adj M a b) : Adj M b a :=
  ⟨h.1.symm, by rw [M.symmetric]; exact h.2⟩

private lemma edge_ge_three [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) {i j : I} (h : Adj M i j) : 3 ≤ M i j := by
  have h0 : M i j ≠ 0 := affine_no_infty_edge conn ps hcard h.1
  have h1 : M i j ≠ 1 := M.off_diagonal i j h.1
  have h2 : M i j ≠ 2 := h.2
  omega

private lemma cartan_eq_neg_one_of_eq_three {i j : I} (h : M i j = 3) :
    cartan M i j = -1 := by
  unfold cartan
  rw [if_neg (by omega), h]
  norm_num [Real.cos_pi_div_three]

private lemma cartan_eq_neg_sqrt_two_of_eq_four {i j : I} (h : M i j = 4) :
    cartan M i j = -Real.sqrt 2 := by
  unfold cartan
  rw [if_neg (by omega), h]
  norm_num [Real.cos_pi_div_four]
  ring

private lemma cartan_eq_neg_sqrt_three_of_eq_six {i j : I} (h : M i j = 6) :
    cartan M i j = -Real.sqrt 3 := by
  unfold cartan
  rw [if_neg (by omega), h]
  norm_num [Real.cos_pi_div_six]
  ring

private lemma cartan_le_neg_one_of_adj {i j : I} (h : Adj M i j) :
    cartan M i j ≤ -1 := by
  unfold cartan
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h1 : M i j ≠ 1 := M.off_diagonal i j h.1
    have h3 : 3 ≤ M i j := by have := h.2; omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h3)
    have hcos : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi
        (div_nonneg Real.pi_pos.le (Nat.cast_nonneg _))
        (by linarith [Real.pi_pos]) hle
    rw [Real.cos_pi_div_three] at hcos
    linarith

private lemma cartan_le_neg_sqrt_two_of_ge_four {i j : I} (h4 : 4 ≤ M i j) :
    cartan M i j ≤ -Real.sqrt 2 := by
  unfold cartan
  rw [if_neg (by omega)]
  have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h4)
  have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi
      (div_nonneg Real.pi_pos.le (Nat.cast_nonneg _))
      (by linarith [Real.pi_pos]) hle
  rw [Real.cos_pi_div_four] at hcos
  linarith

private lemma cartan_lt_neg_one_of_ge_four {i j : I} (h4 : 4 ≤ M i j) :
    cartan M i j < -1 := by
  have hle := cartan_le_neg_sqrt_two_of_ge_four (M := M) h4
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma cartan_lt_neg_sqrt_three_of_ge_seven {i j : I} (h7 : 7 ≤ M i j) :
    cartan M i j < -Real.sqrt 3 := by
  unfold cartan
  rw [if_neg (by omega)]
  have hlt : Real.pi / (M i j : ℝ) < Real.pi / 6 := by
    refine div_lt_div_of_pos_left Real.pi_pos (by norm_num) ?_
    exact_mod_cast (by omega : (6 : ℕ) < M i j)
  have hcos : Real.cos (Real.pi / 6) < Real.cos (Real.pi / (M i j : ℝ)) :=
    Real.strictAntiOn_cos
      ⟨div_nonneg Real.pi_pos.le (Nat.cast_nonneg _), by
        have h1 : Real.pi / (M i j : ℝ) ≤ Real.pi / 6 := hlt.le
        linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
  rw [Real.cos_pi_div_six] at hcos
  linarith

private def phi : ℝ := 2 * Real.cos (Real.pi / 5)

private lemma phi_pos : 0 < phi := by
  unfold phi
  have hcos : 0 < Real.cos (Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  linarith

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  set c := Real.cos (Real.pi / 5)
  have h32 : Real.cos (3 * (Real.pi / 5)) = -Real.cos (2 * (Real.pi / 5)) := by
    have heq : 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) := by ring
    rw [heq, Real.cos_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul] at h32
  have hfac : (c + 1) * (4 * c ^ 2 - 2 * c - 1) = 0 := by linarith
  have hc_pos : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne : c + 1 ≠ 0 := by linarith
  have hq : 4 * c ^ 2 - 2 * c - 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
  linarith

private lemma phi_gt : (1618 : ℝ) / 1000 < phi := by
  have h1 := phi_sq
  have h2 := phi_pos
  nlinarith

private lemma cartan_eq_neg_phi_of_eq_five {i j : I} (h : M i j = 5) :
    cartan M i j = -phi := by
  unfold cartan phi
  rw [if_neg (by omega), h]
  push_cast
  ring

private lemma cartanForm_simpleRoot_simpleRoot (i j : I) :
    cartanForm M (simpleRoot i) (simpleRoot j) = cartan M i j := by
  rw [cartanForm_simpleRoot_left, simpleRoot_eq_single,
    Finsupp.sum_single_index (by simp), one_mul, cartan_symm]

private lemma cartanForm_sum_left {α : Type*} (s : Finset α) (f : α → RootSpace I) (v : RootSpace I) :
    cartanForm M (∑ a ∈ s, f a) v = ∑ a ∈ s, cartanForm M (f a) v := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold cartanForm; simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, cartanForm_add_left, ih, Finset.sum_insert ha]

private lemma cartanForm_sum_right {α : Type*} (s : Finset α) (u : RootSpace I) (f : α → RootSpace I) :
    cartanForm M u (∑ a ∈ s, f a) = ∑ a ∈ s, cartanForm M u (f a) := by
  rw [cartanForm_symm, cartanForm_sum_left]
  refine Finset.sum_congr rfl fun a _ => cartanForm_symm M _ _

private lemma cartanForm_triple (a b c : I) (x y z : ℝ) :
    cartanForm M (x • simpleRoot a + y • simpleRoot b + z • simpleRoot c)
      (x • simpleRoot a + y • simpleRoot b + z • simpleRoot c) =
      2 * x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 +
      2 * x * y * cartan M a b + 2 * y * z * cartan M b c + 2 * x * z * cartan M a c := by
  simp only [cartanForm_add_left, cartanForm_add_right, cartanForm_smul_left,
    cartanForm_smul_right, cartanForm_simpleRoot_simpleRoot, cartan_diag,
    cartan_symm M b a, cartan_symm M c b, cartan_symm M c a]
  ring

private lemma cartanForm_quad_le {a b c d : I} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {w x y z : ℝ}
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    cartanForm M (w • simpleRoot a + x • simpleRoot b + y • simpleRoot c + z • simpleRoot d)
      (w • simpleRoot a + x • simpleRoot b + y • simpleRoot c + z • simpleRoot d) ≤
      2 * w ^ 2 + 2 * x ^ 2 + 2 * y ^ 2 + 2 * z ^ 2 +
      2 * w * x * cartan M a b + 2 * x * y * cartan M b c + 2 * y * z * cartan M c d := by
  have _ := hab; have _ := hbc; have _ := hcd
  simp only [cartanForm_add_left, cartanForm_add_right, cartanForm_smul_left,
    cartanForm_smul_right, cartanForm_simpleRoot_simpleRoot, cartan_diag,
    cartan_symm M b a, cartan_symm M c a, cartan_symm M c b,
    cartan_symm M d a, cartan_symm M d b, cartan_symm M d c]
  have h1 : w * y * cartan M a c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hy) (cartan_nonpos_of_ne M hac)
  have h2 : w * z * cartan M a d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hz) (cartan_nonpos_of_ne M had)
  have h3 : x * z * cartan M b d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hz) (cartan_nonpos_of_ne M hbd)
  linarith

private lemma cartanForm_pent_le {a b c d e : I}
    (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e)
    {x0 x1 x2 x3 x4 : ℝ} (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (h4 : 0 ≤ x4) :
    cartanForm M
      (x0 • simpleRoot a + x1 • simpleRoot b + x2 • simpleRoot c + x3 • simpleRoot d + x4 • simpleRoot e)
      (x0 • simpleRoot a + x1 • simpleRoot b + x2 • simpleRoot c + x3 • simpleRoot d + x4 • simpleRoot e) ≤
      2 * x0 ^ 2 + 2 * x1 ^ 2 + 2 * x2 ^ 2 + 2 * x3 ^ 2 + 2 * x4 ^ 2 +
      2 * x0 * x1 * cartan M a b + 2 * x1 * x2 * cartan M b c +
      2 * x2 * x3 * cartan M c d + 2 * x3 * x4 * cartan M d e := by
  simp only [cartanForm_add_left, cartanForm_add_right, cartanForm_smul_left,
    cartanForm_smul_right, cartanForm_simpleRoot_simpleRoot, cartan_diag,
    cartan_symm M b a, cartan_symm M c a, cartan_symm M c b,
    cartan_symm M d a, cartan_symm M d b, cartan_symm M d c,
    cartan_symm M e a, cartan_symm M e b, cartan_symm M e c, cartan_symm M e d]
  have c1 : x0 * x2 * cartan M a c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 h2) (cartan_nonpos_of_ne M hac)
  have c2 : x0 * x3 * cartan M a d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 h3) (cartan_nonpos_of_ne M had)
  have c3 : x0 * x4 * cartan M a e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h0 h4) (cartan_nonpos_of_ne M hae)
  have c4 : x1 * x3 * cartan M b d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h3) (cartan_nonpos_of_ne M hbd)
  have c5 : x1 * x4 * cartan M b e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h4) (cartan_nonpos_of_ne M hbe)
  have c6 : x2 * x4 * cartan M c e ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2 h4) (cartan_nonpos_of_ne M hce)
  linarith

private lemma cartanForm_vecFin {k : ℕ} (p : Fin k → I) (c : Fin k → ℝ) :
    cartanForm M (∑ t : Fin k, c t • simpleRoot (p t)) (∑ s : Fin k, c s • simpleRoot (p s)) =
      ∑ t : Fin k, ∑ s : Fin k, c t * c s * cartan M (p t) (p s) := by
  rw [cartanForm_sum_left]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cartanForm_sum_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cartanForm_smul_left, cartanForm_smul_right, cartanForm_simpleRoot_simpleRoot]
  ring

private lemma cartanForm_vecFin_le {k : ℕ} (p : Fin k → I) (hp : Function.Injective p)
    (c : Fin k → ℝ) (hc : ∀ t, 0 ≤ c t)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    cartanForm M (∑ t : Fin k, c t • simpleRoot (p t)) (∑ s : Fin k, c s • simpleRoot (p s)) ≤
      (∑ t : Fin k, 2 * c t ^ 2) + ∑ e ∈ E, c e.1 * c e.2 * cartan M (p e.1) (p e.2) := by
  rw [cartanForm_vecFin, ← Fintype.sum_prod_type']
  let D : Finset (Fin k × Fin k) := Finset.univ.image (fun t : Fin k => (t, t))
  have hdisj : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro e heD heE
    rcases Finset.mem_image.mp heD with ⟨t, _, rfl⟩
    exact hE (t, t) heE rfl
  have hsplit : (∑ e : Fin k × Fin k, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) =
      (∑ e ∈ Finset.univ \ (D ∪ E), c e.1 * c e.2 * cartan M (p e.1) (p e.2)) +
      (∑ e ∈ D ∪ E, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) :=
    (Finset.sum_sdiff (Finset.subset_univ (D ∪ E))).symm
  have hD_sum : (∑ e ∈ D, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) =
      ∑ t : Fin k, 2 * c t ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cartan_diag]; ring
  have hrest_le : (∑ e ∈ Finset.univ \ (D ∪ E), c e.1 * c e.2 * cartan M (p e.1) (p e.2)) ≤ 0 := by
    refine Finset.sum_nonpos fun e he => ?_
    have hnotD : e ∉ D := fun h => (Finset.mem_sdiff.mp he).2 (Finset.mem_union_left E h)
    have hne : e.1 ≠ e.2 := by
      intro heq
      apply hnotD
      refine Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, ?_⟩
      exact Prod.ext rfl heq
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hc e.1) (hc e.2))
      (cartan_nonpos_of_ne M (fun h => hne (hp h)))
  rw [hsplit, Finset.sum_union hdisj, hD_sum]
  linarith

private lemma cartanForm_vecFin_lt {k : ℕ} (p : Fin k → I) (hp : Function.Injective p)
    (c : Fin k → ℝ) (hc : ∀ t, 0 ≤ c t)
    (E : Finset (Fin k × Fin k)) (hE : ∀ e ∈ E, e.1 ≠ e.2)
    (e₀ : Fin k × Fin k) (he₀_ne : e₀.1 ≠ e₀.2) (he₀_notE : e₀ ∉ E)
    (hc1 : 0 < c e₀.1) (hc2 : 0 < c e₀.2) (hcart : cartan M (p e₀.1) (p e₀.2) < 0) :
    cartanForm M (∑ t : Fin k, c t • simpleRoot (p t)) (∑ s : Fin k, c s • simpleRoot (p s)) <
      (∑ t : Fin k, 2 * c t ^ 2) + ∑ e ∈ E, c e.1 * c e.2 * cartan M (p e.1) (p e.2) := by
  have hle := cartanForm_vecFin_le (M := M) p hp c hc (insert e₀ E) (fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact he₀_ne
    · exact hE e he')
  rw [Finset.sum_insert he₀_notE] at hle
  have hneg : c e₀.1 * c e₀.2 * cartan M (p e₀.1) (p e₀.2) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc1 hc2) hcart
  linarith

private lemma cartanForm_path_le {k : ℕ} (p : Fin (k + 1) → I) (hp : Function.Injective p)
    (c : Fin (k + 1) → ℝ) (hc : ∀ t, 0 ≤ c t) :
    cartanForm M (∑ t : Fin (k + 1), c t • simpleRoot (p t))
      (∑ s : Fin (k + 1), c s • simpleRoot (p s)) ≤
      (∑ t : Fin (k + 1), 2 * c t ^ 2) +
      ∑ t : Fin k, 2 * c t.castSucc * c t.succ * cartan M (p t.castSucc) (p t.succ) := by
  let E₁ : Finset (Fin (k + 1) × Fin (k + 1)) :=
    Finset.univ.image (fun t : Fin k => (t.castSucc, t.succ))
  let E₂ : Finset (Fin (k + 1) × Fin (k + 1)) :=
    Finset.univ.image (fun t : Fin k => (t.succ, t.castSucc))
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, heq⟩
    have hlt1 : (t₁.castSucc : ℕ) < (t₁.succ : ℕ) := by simp
    have hlt2 : (t₂.castSucc : ℕ) < (t₂.succ : ℕ) := by simp
    have hfst := congrArg (fun q => (q.1 : ℕ)) heq
    have hsnd := congrArg (fun q => (q.2 : ℕ)) heq
    dsimp only at hfst hsnd
    omega
  have hle := cartanForm_vecFin_le (M := M) p hp c hc (E₁ ∪ E₂) (fun e he => by
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
      intro heq; have := congrArg Fin.val heq; simp at this
    · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
      intro heq; have := congrArg Fin.val heq; simp at this)
  rw [Finset.sum_union hdisj] at hle
  have h1 : (∑ e ∈ E₁, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) =
      ∑ t : Fin k, c t.castSucc * c t.succ * cartan M (p t.castSucc) (p t.succ) := by
    rw [Finset.sum_image (fun a _ b _ h => by
      have := congrArg (fun q => (q.1 : ℕ)) h; exact Fin.ext (by simpa using this))]
  have h2 : (∑ e ∈ E₂, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) =
      ∑ t : Fin k, c t.castSucc * c t.succ * cartan M (p t.castSucc) (p t.succ) := by
    rw [Finset.sum_image (fun a _ b _ h => by
      have := congrArg (fun q => (q.2 : ℕ)) h; exact Fin.ext (by simpa using this))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cartan_symm]; ring
  rw [h1, h2, ← Finset.sum_add_distrib] at hle
  refine hle.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => by ring

private def finNext {k : ℕ} (hk : 0 < k) (t : Fin k) : Fin k :=
  ⟨(t.val + 1) % k, Nat.mod_lt _ hk⟩

private lemma finNext_val_lt {k : ℕ} (hk : 0 < k) (t : Fin k) (h : t.val + 1 < k) :
    (finNext hk t).val = t.val + 1 := Nat.mod_eq_of_lt h

private lemma finNext_val_last {k : ℕ} (hk : 0 < k) (t : Fin k) (h : t.val + 1 = k) :
    (finNext hk t).val = 0 := by simp [finNext, h]

private lemma finNext_ne_self {k : ℕ} (hk : 2 ≤ k) (t : Fin k) :
    finNext (by omega) t ≠ t := by
  intro h
  have hv := congrArg Fin.val h
  by_cases hlt : t.val + 1 < k
  · rw [finNext_val_lt (by omega) t hlt] at hv; omega
  · have heq : t.val + 1 = k := by omega
    rw [finNext_val_last (by omega) t heq] at hv; omega

private lemma finNext_finNext_ne_self {k : ℕ} (hk : 3 ≤ k) (t : Fin k) :
    finNext (by omega) (finNext (by omega) t) ≠ t := by
  intro h
  have hv := congrArg Fin.val h
  change ((t.val + 1) % k + 1) % k = t.val at hv
  by_cases h1 : t.val + 2 < k
  · rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < k),
      Nat.mod_eq_of_lt (by omega : t.val + 1 + 1 < k)] at hv; omega
  · by_cases h2 : t.val + 1 < k
    · have heq : t.val + 1 + 1 = k := by omega
      rw [Nat.mod_eq_of_lt h2, heq, Nat.mod_self] at hv; omega
    · have heq : t.val + 1 = k := by omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma finNext_inj {k : ℕ} (hk : 0 < k) : Function.Injective (finNext hk) := by
  intro t₁ t₂ h
  have hv := congrArg Fin.val h
  change (t₁.val + 1) % k = (t₂.val + 1) % k at hv
  by_cases h1 : t₁.val + 1 < k <;> by_cases h2 : t₂.val + 1 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt h1, show t₂.val + 1 = k by omega, Nat.mod_self] at hv; omega
  · rw [show t₁.val + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hv; omega
  · exact Fin.ext (by omega)

private lemma exists_adj_outside_pair [Fintype I] (conn : Connected M) (hcard : 3 ≤ Fintype.card I)
    {i j : I} (hij : i ≠ j) : ∃ k : I, k ≠ i ∧ k ≠ j ∧ (Adj M k i ∨ Adj M k j) := by
  have hex_x : ∃ x : I, x ≠ i ∧ x ≠ j := by
    by_contra! hall
    have hsub : (Finset.univ : Finset I) ⊆ {i, j} := by
      intro x _
      by_cases hxi : x = i
      · simp [hxi]
      · simp [hall x hxi]
    have hle : Fintype.card I ≤ ({i, j} : Finset I).card := by simpa using Finset.card_le_card hsub
    have h2 : ({i, j} : Finset I).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x, hxi, hxj⟩ := hex_x
  have hreach : ∀ y : I, Relation.ReflTransGen (fun a b => M a b ≠ 2) i y →
      y ≠ i → y ≠ j → ∃ k : I, k ≠ i ∧ k ≠ j ∧ (Adj M k i ∨ Adj M k j) := by
    intro y hr
    induction hr with
    | refl => intro h; exact (h rfl).elim
    | @tail u v _ hstep ih =>
        intro hvi hvj
        by_cases hui : u = i
        · subst hui
          exact ⟨v, hvi, hvj, Or.inl (adj_symm ⟨hvi.symm, hstep⟩)⟩
        · by_cases huj : u = j
          · subst huj
            exact ⟨v, hvi, hvj, Or.inr (adj_symm ⟨hvj.symm, hstep⟩)⟩
          · exact ih hui huj
  exact hreach x (conn i x) hxi hxj

private lemma no_ge_seven [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) {i j : I} (hij : i ≠ j) : M i j ≤ 6 := by
  by_contra hlt
  have h7 : 7 ≤ M i j := by omega
  obtain ⟨k, hki, hkj, hadj⟩ := exists_adj_outside_pair conn hcard hij
  have kill_triple : ∀ (a b c : I), a ≠ c → Adj M a b → 7 ≤ M b c → False := by
    intro a b c hac h_ab h_bc
    let v : RootSpace I := (1 : ℝ) • simpleRoot a + (2 : ℝ) • simpleRoot b +
      (Real.sqrt 3) • simpleRoot c
    have hps := ps v
    have hval := cartanForm_triple (M := M) a b c 1 2 (Real.sqrt 3)
    have hab_c : cartan M a b ≤ -1 := cartan_le_neg_one_of_adj h_ab
    have hbc_c : cartan M b c < -Real.sqrt 3 := cartan_lt_neg_sqrt_three_of_ge_seven h_bc
    have hac_c : cartan M a c ≤ 0 := cartan_nonpos_of_ne M hac
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  rcases hadj with hki_adj | hkj_adj
  · exact kill_triple k i j hkj hki_adj h7
  · exact kill_triple k j i hki hkj_adj (by rw [M.symmetric]; exact h7)

private lemma no_cycle [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) (non : ¬ IsSimplyLaced M)
    {k : ℕ} (hk : 3 ≤ k) (p : Fin k → I) (hp : Function.Injective p)
    (hcyc : ∀ t : Fin k, Adj M (p t) (p (finNext (by omega) t))) : False := by
  have hk0 : 0 < k := by omega
  have hex_non : ∃ a b : I, Adj M a b ∧ 4 ≤ M a b := by
    by_contra! hall
    apply non
    intro i j
    by_cases hij : i = j
    · left; subst hij; exact M.diagonal i
    · by_cases h2 : M i j = 2
      · right; left; exact h2
      · right; right
        have h3 := edge_ge_three conn ps hcard ⟨hij, h2⟩
        have hlt := hall i j ⟨hij, h2⟩
        omega
  obtain ⟨a₀, b₀, hab₀, h4_ab₀⟩ := hex_non
  let c : Fin k → ℝ := fun _ => 1
  let v : RootSpace I := ∑ t : Fin k, c t • simpleRoot (p t)
  let E₁ : Finset (Fin k × Fin k) := Finset.univ.image (fun t : Fin k => (t, finNext hk0 t))
  let E₂ : Finset (Fin k × Fin k) := Finset.univ.image (fun t : Fin k => (finNext hk0 t, t))
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, heq⟩
    have hfst : finNext hk0 t₂ = t₁ := (Prod.mk.inj heq).1
    have hsnd : t₂ = finNext hk0 t₁ := (Prod.mk.inj heq).2
    exact finNext_finNext_ne_self hk t₂ (by rw [hfst, ← hsnd])
  have hE_ne : ∀ e ∈ E₁ ∪ E₂, e.1 ≠ e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
      exact (finNext_ne_self (by omega) t).symm
    · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
      exact finNext_ne_self (by omega) t
  have hE_sum : (∑ e ∈ E₁ ∪ E₂, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) =
      ∑ t : Fin k, 2 * cartan M (p t) (p (finNext hk0 t)) := by
    rw [Finset.sum_union hdisj]
    have h1 : (∑ e ∈ E₁, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) =
        ∑ t : Fin k, cartan M (p t) (p (finNext hk0 t)) := by
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      refine Finset.sum_congr rfl fun t _ => by simp [c]
    have h2 : (∑ e ∈ E₂, c e.1 * c e.2 * cartan M (p e.1) (p e.2)) =
        ∑ t : Fin k, cartan M (p t) (p (finNext hk0 t)) := by
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      refine Finset.sum_congr rfl fun t _ => by simp [c, cartan_symm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hdiag : (∑ t : Fin k, 2 * c t ^ 2) = 2 * (k : ℝ) := by
    simp [c]; ring
  have hcyc_le : (∑ t : Fin k, 2 * cartan M (p t) (p (finNext hk0 t))) ≤ -(2 * (k : ℝ)) := by
    calc
      (∑ t : Fin k, 2 * cartan M (p t) (p (finNext hk0 t)))
        ≤ ∑ _t : Fin k, (2 : ℝ) * (-1) :=
          Finset.sum_le_sum fun t _ => by linarith [cartan_le_neg_one_of_adj (hcyc t)]
      _ = -(2 * (k : ℝ)) := by simp; ring
  have hle := cartanForm_vecFin_le (M := M) p hp c (fun _ => zero_le_one) (E₁ ∪ E₂) hE_ne
  change cartanForm M v v ≤ _ at hle
  rw [hdiag, hE_sum] at hle
  have hv_rad : v ∈ radical M := le_antisymm (by linarith) (ps v)
  have hv_apply : ∀ i : I, v i = if ∃ t : Fin k, p t = i then 1 else 0 := by
    intro i
    simp only [v, c, one_smul, Finsupp.finsetSum_apply, simpleRoot_eq_single, Finsupp.single_apply]
    split_ifs with h
    · obtain ⟨t₀, rfl⟩ := h
      rw [Finset.sum_eq_single t₀]
      · simp
      · intro t _ hne; rw [if_neg]; exact fun heq => hne (hp heq)
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun t _ => ?_
      rw [if_neg]; intro heq; exact h ⟨t, heq⟩
  let z0 : Fin k := ⟨0, hk0⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : RootSpace I => f (p z0)) h0
    rw [hv_apply (p z0), if_pos ⟨z0, rfl⟩] at h1
    norm_num at h1
  have hsurj : Function.Surjective p := by
    intro i
    rcases rad_strict_sign_of_connected_posSemidef conn ps hv_rad hv_ne with hpos | hneg
    · have hi := hpos i
      rw [hv_apply i] at hi
      by_contra hno
      rw [if_neg hno] at hi; linarith
    · have h0 := hneg (p z0)
      rw [hv_apply (p z0), if_pos ⟨z0, rfl⟩] at h0; linarith
  obtain ⟨t₁, ht₁⟩ := hsurj a₀
  obtain ⟨t₂, ht₂⟩ := hsurj b₀
  have ht_ne : t₁ ≠ t₂ := fun h => hab₀.1 (by rw [← ht₁, ← ht₂, h])
  have hlt_cart : cartan M (p t₁) (p t₂) < -1 := by
    rw [ht₁, ht₂]; exact cartan_lt_neg_one_of_ge_four h4_ab₀
  by_cases hmem : (t₁, t₂) ∈ E₁ ∪ E₂
  · have hstrict_sum : (∑ t : Fin k, 2 * cartan M (p t) (p (finNext hk0 t))) < -(2 * (k : ℝ)) := by
      have hex_t : ∃ t₀ : Fin k, cartan M (p t₀) (p (finNext hk0 t₀)) < -1 := by
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨t, _, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨t, hlt_cart⟩
        · rcases Finset.mem_image.mp h2 with ⟨t, _, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨t, by rwa [cartan_symm]⟩
      obtain ⟨t₀, ht₀⟩ := hex_t
      have hlt : (∑ t : Fin k, 2 * cartan M (p t) (p (finNext hk0 t))) <
          ∑ _t : Fin k, (2 : ℝ) * (-1) :=
        Finset.sum_lt_sum (fun t _ => by linarith [cartan_le_neg_one_of_adj (hcyc t)])
          ⟨t₀, Finset.mem_univ _, by linarith⟩
      have hrhs : (∑ _t : Fin k, (2 : ℝ) * (-1)) = -(2 * (k : ℝ)) := by simp; ring
      linarith
    linarith [ps v]
  · have hlt := cartanForm_vecFin_lt (M := M) p hp c (fun _ => zero_le_one) (E₁ ∪ E₂) hE_ne
      (t₁, t₂) ht_ne hmem zero_lt_one zero_lt_one (by linarith)
    change cartanForm M v v < _ at hlt
    rw [hdiag, hE_sum] at hlt
    linarith [ps v]

private def IsPath (M : CoxeterMatrix I) (l : List I) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < l.length), Adj M l[i] l[i + 1]

private lemma isPath_take {l : List I} (hl : IsPath M l) (n : ℕ) : IsPath M (l.take n) := by
  intro i hi
  rw [List.length_take] at hi
  have hi_l : i + 1 < l.length := by omega
  simpa [List.getElem_take] using hl i hi_l

private lemma isPath_concat {l : List I} (hl : IsPath M l) (hne : l ≠ [])
    {x : I} (hadj : Adj M (l.getLast hne) x) : IsPath M (l ++ [x]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i + 1 < l.length
  · simpa [List.getElem_append_left (by omega : i < l.length),
      List.getElem_append_left hlt] using hl i hlt
  · have hi_eq : i = l.length - 1 := by omega
    subst hi_eq
    have hlast : l[l.length - 1]'(by omega) = l.getLast hne := (List.getLast_eq_getElem hne).symm
    have h1 : (l ++ [x])[l.length - 1] = l.getLast hne := by
      rw [List.getElem_append_left (by omega : l.length - 1 < l.length), hlast]
    have h2 : (l ++ [x])[l.length - 1 + 1] = x := by
      have hlen : l.length - 1 + 1 = l.length := by
        have := List.length_pos_of_ne_nil hne; omega
      simp [hlen]
    rw [h1, h2]; exact hadj

private lemma exists_simple_path (conn : Connected M) (a b : I) :
    ∃ l : List I, ∃ hne : l ≠ [], l.Nodup ∧ IsPath M l ∧ l.head hne = a ∧ l.getLast hne = b := by
  induction (conn a b) with
  | refl =>
      exact ⟨[a], List.cons_ne_nil _ _, List.nodup_singleton a,
        fun i hi => by simp at hi, rfl, rfl⟩
  | @tail u v _ hstep ih =>
      obtain ⟨l, hne, hnod, hpath, hhead, hlast⟩ := ih
      by_cases huv : u = v
      · subst huv; exact ⟨l, hne, hnod, hpath, hhead, hlast⟩
      · by_cases hv : v ∈ l
        · obtain ⟨j, hj_lt, hlj⟩ := List.mem_iff_getElem.mp hv
          let l' := l.take (j + 1)
          have hl'_ne : l' ≠ [] := by
            intro h0
            have := congrArg List.length h0
            simp [l', Nat.min_eq_left (by omega : j + 1 ≤ l.length)] at this
          refine ⟨l', hl'_ne, hnod.take, isPath_take hpath (j + 1), ?_, ?_⟩
          · rw [List.head_eq_getElem, List.getElem_take, ← List.head_eq_getElem hne, hhead]
          · rw [List.getLast_eq_getElem]
            have hlen : l'.length = j + 1 := List.length_take_of_le (by omega)
            simp only [l', hlen, Nat.add_sub_cancel, List.getElem_take, hlj]
        · have hadj : Adj M (l.getLast hne) v := by rw [hlast]; exact ⟨huv, hstep⟩
          have hl'_ne : l ++ [v] ≠ [] := List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil _ _)
          refine ⟨l ++ [v], hl'_ne, ?_, isPath_concat hpath hne hadj, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hnod, List.nodup_singleton v, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hv (heq ▸ hx)⟩
          · rw [List.head_append_of_ne_nil hne, hhead]
          · simp

set_option maxHeartbeats 800000 in
private lemma unique_simple_path [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) (non : ¬ IsSimplyLaced M)
    {l₁ l₂ : List I} (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ [])
    (hnod₁ : l₁.Nodup) (hnod₂ : l₂.Nodup)
    (hp₁ : IsPath M l₁) (hp₂ : IsPath M l₂)
    (hh : l₁.head hne₁ = l₂.head hne₂) (hl : l₁.getLast hne₁ = l₂.getLast hne₂) :
    l₁ = l₂ := by
  by_contra hne_list
  have hlen1 : 0 < l₁.length := List.length_pos_of_ne_nil hne₁
  have hlen2 : 0 < l₂.length := List.length_pos_of_ne_nil hne₂
  have h0_eq : l₁[0] = l₂[0] := by
    rw [← List.head_eq_getElem hne₁, ← List.head_eq_getElem hne₂, hh]
  have hlast_eq : l₁[l₁.length - 1] = l₂[l₂.length - 1] := by
    rw [← List.getLast_eq_getElem hne₁, ← List.getLast_eq_getElem hne₂, hl]
  have hex_diff : ∃ i : ℕ, l₁[i]? ≠ l₂[i]? := by
    by_contra! hall
    exact hne_list (List.ext_getElem? hall)
  let i := Nat.find hex_diff
  have hi_diff : l₁[i]? ≠ l₂[i]? := Nat.find_spec hex_diff
  have hi_min : ∀ j < i, l₁[j]? = l₂[j]? := fun j hj => not_ne_iff.mp (Nat.find_min hex_diff hj)
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    rw [hi0] at hi_diff
    simp [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2, h0_eq] at hi_diff
  have hi_lt1 : i < l₁.length := by
    by_contra hge
    have h1_none : l₁[i]? = none := List.getElem?_eq_none (by omega)
    have h2_some : i < l₂.length := by
      by_contra hge2
      exact hi_diff (by rw [h1_none, List.getElem?_eq_none (by omega)])
    have hprev := hi_min (l₁.length - 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hprev
    have heq := Option.some.inj hprev
    have hdup := (List.Nodup.getElem_inj_iff hnod₂).mp (heq.symm.trans hlast_eq)
    omega
  have hi_lt2 : i < l₂.length := by
    by_contra hge
    have h2_none : l₂[i]? = none := List.getElem?_eq_none (by omega)
    have hprev := hi_min (l₂.length - 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hprev
    have heq := Option.some.inj hprev
    have hdup := (List.Nodup.getElem_inj_iff hnod₁).mp (heq.trans hlast_eq.symm)
    omega
  have hprev_eq : l₁[i - 1] = l₂[i - 1] := by
    have h := hi_min (i - 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hi_ne : l₁[i] ≠ l₂[i] := by
    intro heq
    exact hi_diff (by rw [List.getElem?_eq_getElem hi_lt1, List.getElem?_eq_getElem hi_lt2, heq])
  have hex_meet : ∃ t : ℕ, i ≤ t ∧ ∃ ht : t < l₁.length, l₁[t] ∈ l₂.drop i := by
    refine ⟨l₁.length - 1, by omega, by omega, ?_⟩
    rw [hlast_eq, List.mem_iff_getElem]
    refine ⟨l₂.length - 1 - i, by rw [List.length_drop]; omega, ?_⟩
    simp only [List.getElem_drop]
    congr 1; omega
  let t := Nat.find hex_meet
  obtain ⟨ht_ge, ht_lt, ht_mem⟩ := Nat.find_spec hex_meet
  have ht_min : ∀ r, i ≤ r → r < t → ∀ hr : r < l₁.length, l₁[r] ∉ l₂.drop i := by
    intro r hr_ge hr_lt hr_lt1
    have hno := Nat.find_min hex_meet hr_lt
    push Not at hno
    exact hno hr_ge hr_lt1
  rw [List.mem_iff_getElem] at ht_mem
  obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := ht_mem
  rw [List.length_drop] at hs₀_lt
  simp only [List.getElem_drop] at hs₀_eq
  let s := i + s₀
  have hs_lt : s < l₂.length := by omega
  have hts_eq : l₂[s] = l₁[t] := hs₀_eq
  let A : List I := (l₁.drop (i - 1)).take (t - (i - 1))
  let B : List I := ((l₂.drop i).take (s - i + 1)).reverse
  let C : List I := A ++ B
  have hA_len : A.length = t - (i - 1) := by
    simp only [A, List.length_take, List.length_drop]; omega
  have hB_len : B.length = s - i + 1 := by
    simp only [B, List.length_reverse, List.length_take, List.length_drop]; omega
  have hC_len : C.length = (t - (i - 1)) + (s - i + 1) := by
    simp [C, hA_len, hB_len]
  have hC_ge3 : 3 ≤ C.length := by
    rw [hC_len]
    by_cases hti : t = i
    · by_cases hsi : s = i
      · exfalso
        have h1 : l₁[i] = l₁[t] := by simp only [hti]
        have h2 : l₂[i] = l₂[s] := by simp only [hsi]
        exact hi_ne (h1.trans (hts_eq.symm.trans h2.symm))
      · omega
    · omega
  have hA_get : ∀ r (hr : r < A.length), A[r] = l₁[i - 1 + r]'(by omega) := by
    intro r hr; simp [A, List.getElem_take, List.getElem_drop]
  have hB_get : ∀ r (hr : r < B.length), B[r] = l₂[s - r]'(by omega) := by
    intro r hr
    simp only [B, List.getElem_reverse, List.getElem_take, List.getElem_drop,
      List.length_take, List.length_drop]
    congr 1; omega
  have hC_nodup : C.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnod₁.drop.take, List.nodup_reverse.mpr hnod₂.drop.take, ?_⟩
    intro x hxA y hyB heq; subst heq
    rw [List.mem_iff_getElem] at hxA hyB
    obtain ⟨r₁, hr₁, hx_eq⟩ := hxA
    obtain ⟨r₂, hr₂, hy_eq⟩ := hyB
    rw [hA_get r₁ hr₁] at hx_eq
    rw [hB_get r₂ hr₂] at hy_eq
    by_cases hr10 : r₁ = 0
    · subst hr10
      have h1 : l₂[i - 1] = l₂[s - r₂] := by rw [← hprev_eq]; simpa using hx_eq.trans hy_eq.symm
      have hidx := (List.Nodup.getElem_inj_iff hnod₂).mp h1
      omega
    · have hmem : l₁[i - 1 + r₁]'(by omega) ∈ l₂.drop i := by
        rw [hx_eq, ← hy_eq, List.mem_iff_getElem]
        exact ⟨s - r₂ - i, by rw [List.length_drop]; omega, by
          simp only [List.getElem_drop]; congr 1; omega⟩
      exact ht_min (i - 1 + r₁) (by omega) (by omega) (by omega) hmem
  let p : Fin C.length → I := fun m => C[m.val]
  have hp_inj : Function.Injective p := by
    intro m₁ m₂ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hC_nodup).mp heq)
  have hC_pos : 0 < C.length := by omega
  have hcyc : ∀ m : Fin C.length, Adj M (p m) (p (finNext hC_pos m)) := by
    intro m
    dsimp only [p]
    by_cases hm1 : m.val + 1 < A.length
    · have hltC : m.val + 1 < C.length := by omega
      have h1 : C[m.val] = l₁[i - 1 + m.val]'(by omega) := by
        rw [List.getElem_append_left (by omega), hA_get]
      have h2 : C[(finNext hC_pos m).val] = l₁[i - 1 + m.val + 1]'(by omega) := by
        simp only [finNext_val_lt hC_pos m hltC]
        rw [List.getElem_append_left hm1, hA_get]
        congr 1
      rw [h1, h2]; exact hp₁ (i - 1 + m.val) (by omega)
    · by_cases hm2 : m.val + 1 = A.length
      · have hltC : m.val + 1 < C.length := by omega
        have h1 : C[m.val] = l₁[t - 1]'(by omega) := by
          rw [List.getElem_append_left (by omega), hA_get]
          congr 1; omega
        have h2 : C[(finNext hC_pos m).val] = l₁[t]'(by omega) := by
          simp only [finNext_val_lt hC_pos m hltC]
          rw [List.getElem_append_right (by omega), hB_get]
          have hsub : m.val + 1 - A.length = 0 := by omega
          simp only [hsub, Nat.sub_zero, hts_eq]
        rw [h1, h2]
        have := hp₁ (t - 1) (by omega)
        simpa [show t - 1 + 1 = t by omega] using this
      · by_cases hm3 : m.val + 1 < C.length
        · have h1 : C[m.val] = l₂[s - (m.val - A.length)]'(by omega) := by
            rw [List.getElem_append_right (by omega), hB_get]
          have h2 : C[(finNext hC_pos m).val] = l₂[s - (m.val + 1 - A.length)]'(by omega) := by
            simp only [finNext_val_lt hC_pos m hm3]
            rw [List.getElem_append_right (by omega), hB_get]
          rw [h1, h2]
          have := adj_symm (hp₂ (s - (m.val + 1 - A.length)) (by omega))
          have heq : s - (m.val + 1 - A.length) + 1 = s - (m.val - A.length) := by omega
          simpa [heq] using this
        · have hm_last : m.val + 1 = C.length := by omega
          have h1 : C[m.val] = l₂[i]'(by omega) := by
            rw [List.getElem_append_right (by omega), hB_get]
            congr 1; omega
          have h2 : C[(finNext hC_pos m).val] = l₂[i - 1]'(by omega) := by
            simp only [finNext_val_last hC_pos m hm_last]
            rw [List.getElem_append_left (by omega), hA_get]
            simpa using hprev_eq
          rw [h1, h2]
          have := adj_symm (hp₂ (i - 1) (by omega))
          simpa [show i - 1 + 1 = i by omega] using this
  exact no_cycle conn ps hcard non hC_ge3 p hp_inj hcyc

private lemma path_no_chord [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) (non : ¬ IsSimplyLaced M)
    {l : List I} (hnod : l.Nodup) (hpath : IsPath M l)
    {r s : ℕ} (hrs : r + 2 ≤ s) (hs : s < l.length) :
    ¬ Adj M (l[r]'(by omega)) (l[s]'hs) := by
  intro hadj
  let C : List I := (l.drop r).take (s - r + 1)
  have hC_len : C.length = s - r + 1 := by simp [C, List.length_take, List.length_drop]; omega
  have hC_ge3 : 3 ≤ C.length := by omega
  have hC_pos : 0 < C.length := by omega
  have hC_nod : C.Nodup := hnod.drop.take
  have hC_get : ∀ m (hm : m < C.length), C[m] = l[r + m]'(by omega) := by
    intro m hm; simp [C, List.getElem_take, List.getElem_drop]
  let p : Fin C.length → I := fun m => C[m.val]
  have hp_inj : Function.Injective p := fun m₁ m₂ heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hC_nod).mp heq)
  have hcyc : ∀ m : Fin C.length, Adj M (p m) (p (finNext hC_pos m)) := by
    intro m; dsimp only [p]
    by_cases hlt : m.val + 1 < C.length
    · simp only [finNext_val_lt hC_pos m hlt, hC_get]
      simpa [Nat.add_assoc] using hpath (r + m.val) (by omega)
    · have hm_last : m.val + 1 = C.length := by omega
      simp only [finNext_val_last hC_pos m hm_last, hC_get]
      have h1 : r + m.val = s := by omega
      have h2 : r + 0 = r := by omega
      simp only [h1, h2]
      exact adj_symm hadj
  exact no_cycle conn ps hcard non hC_ge3 p hp_inj hcyc

private lemma six_case [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) {i j : I} (hij : Adj M i j) (h6 : M i j = 6) :
    ∃ (d : ℕ) (f : I → Bool), (d = 2 ∨ d = 3) ∧ (∃ a b, f a ≠ f b) ∧
      ∀ a b : I, a ≠ b → M a b ≠ 2 →
        (f a = f b ∧ M a b = 3) ∨ (f a ≠ f b ∧ cartan M a b = -Real.sqrt d) := by
  have solve_oriented : ∀ (a b c : I), a ≠ b → b ≠ c → a ≠ c →
      Adj M c a → M a b = 6 →
      ∃ (d : ℕ) (f : I → Bool), (d = 2 ∨ d = 3) ∧ (∃ x y, f x ≠ f y) ∧
        ∀ x y : I, x ≠ y → M x y ≠ 2 →
          (f x = f y ∧ M x y = 3) ∨ (f x ≠ f y ∧ cartan M x y = -Real.sqrt d) := by
    intro a b c hab hbc hac hca hab6
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    let v : RootSpace I := (1 : ℝ) • simpleRoot c + (2 : ℝ) • simpleRoot a +
      (Real.sqrt 3) • simpleRoot b
    have hv_form : cartanForm M v v =
        4 * cartan M c a + 4 + 2 * Real.sqrt 3 * cartan M c b := by
      have h := cartanForm_triple (M := M) c a b 1 2 (Real.sqrt 3)
      rw [cartan_eq_neg_sqrt_three_of_eq_six hab6] at h
      change cartanForm M v v = _ at h
      nlinarith
    have hcb_le : cartan M c b ≤ 0 := cartan_nonpos_of_ne M hbc.symm
    have hca3 : M c a = 3 := by
      have hge3 := edge_ge_three conn ps hcard hca
      by_contra hne3
      have hge4 : 4 ≤ M c a := by omega
      have h1 : cartan M c a < -1 := cartan_lt_neg_one_of_ge_four hge4
      have hps := ps v
      nlinarith
    have hval : cartanForm M v v = 2 * Real.sqrt 3 * cartan M c b := by
      rw [hv_form, cartan_eq_neg_one_of_eq_three hca3]; ring
    have hcb0 : cartan M c b = 0 := by
      have hps := ps v; rw [hval] at hps; nlinarith
    have hcb2 : M c b = 2 := by
      by_contra hne2
      linarith [cartan_neg_of_ne_of_ne_two M hbc.symm hne2]
    have hv_rad : v ∈ radical M := by change cartanForm M v v = 0; rw [hval, hcb0, mul_zero]
    have hv_ne : v ≠ 0 := by
      intro h0
      have h1 := congrArg (fun f : RootSpace I => f c) h0
      simp only [v, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        simpleRoot_eq_single, Finsupp.single_apply, Finsupp.zero_apply,
        if_neg hac, if_neg hbc] at h1
      norm_num at h1
    have hall : ∀ x : I, x = c ∨ x = a ∨ x = b := by
      intro x
      by_contra hno
      push Not at hno
      have hvx : v x = 0 := by
        simp only [v, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          simpleRoot_eq_single, Finsupp.single_apply,
          if_neg (Ne.symm hno.1), if_neg (Ne.symm hno.2.1), if_neg (Ne.symm hno.2.2)]
        ring
      rcases rad_strict_sign_of_connected_posSemidef conn ps hv_rad hv_ne with hp | hn
      · linarith [hp x]
      · linarith [hn x]
    refine ⟨3, fun x => decide (x = b), Or.inr rfl, ⟨a, b, by simp [hab]⟩, ?_⟩
    intro x y hxy hne2
    rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · left; exact ⟨by simp [hbc.symm, hab], hca3⟩
    · exact (hne2 hcb2).elim
    · left; exact ⟨by simp [hab, hbc.symm], by rw [M.symmetric]; exact hca3⟩
    · exact (hxy rfl).elim
    · right; exact ⟨by simp [hab], by rw [Nat.cast_ofNat]; exact cartan_eq_neg_sqrt_three_of_eq_six hab6⟩
    · exact (hne2 (by rw [M.symmetric]; exact hcb2)).elim
    · right; exact ⟨by simp [hab], by
        rw [cartan_symm, Nat.cast_ofNat]; exact cartan_eq_neg_sqrt_three_of_eq_six hab6⟩
    · exact (hxy rfl).elim
  obtain ⟨k, hki, hkj, hadj⟩ := exists_adj_outside_pair conn hcard hij.1
  rcases hadj with hki_adj | hkj_adj
  · exact solve_oriented i j k hij.1 hkj.symm hki.symm hki_adj h6
  · exact solve_oriented j i k hij.1.symm hki.symm hkj.symm hkj_adj (by rw [M.symmetric]; exact h6)

private lemma no_five_other_non3 (ps : IsPosSemidef M)
    {k : ℕ} (hk : 2 ≤ k) (p : Fin (k + 1) → I) (hp : Function.Injective p)
    (hpath : ∀ t : Fin k, Adj M (p t.castSucc) (p t.succ))
    (hfirst : M (p 0) (p ⟨1, by omega⟩) = 5)
    (hlast : 4 ≤ M (p ⟨k - 1, by omega⟩) (p ⟨k, by omega⟩)) : False := by
  let cv : Fin (k + 1) → ℝ := fun t =>
    if t.val = 0 ∨ t.val = k then 1 else Real.sqrt 2
  have hcv : ∀ t, 0 ≤ cv t := by
    intro t; dsimp only [cv]; split_ifs <;> positivity
  have hle := cartanForm_path_le (M := M) p hp cv hcv
  have hps := ps (∑ t : Fin (k + 1), cv t • simpleRoot (p t))
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiag : (∑ t : Fin (k + 1), 2 * cv t ^ 2) = 4 * (k : ℝ) := by
    have hsplit : ∀ t : Fin (k + 1),
        2 * cv t ^ 2 = 4 - (if t.val = 0 then 2 else 0) - (if t.val = k then 2 else 0) := by
      intro t; dsimp only [cv]
      by_cases h0 : t.val = 0
      · have hne : t.val ≠ k := by omega
        rw [if_pos (Or.inl h0), if_pos h0, if_neg hne]; norm_num
      · by_cases hk' : t.val = k
        · rw [if_pos (Or.inr hk'), if_neg h0, if_pos hk']; norm_num
        · rw [if_neg (by tauto), if_neg h0, if_neg hk', hsq2]; norm_num
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hs0 : (∑ t : Fin (k + 1), if t.val = 0 then (2 : ℝ) else 0) = 2 := by
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro t _ hne; rw [if_neg]; exact fun h => hne (Fin.ext h)
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsk : (∑ t : Fin (k + 1), if t.val = k then (2 : ℝ) else 0) = 2 := by
      rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (k + 1))]
      · simp
      · intro t _ hne; rw [if_neg]; exact fun h => hne (Fin.ext h)
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hs0, hsk]
    ring
  have hedges : (∑ t : Fin k, 2 * cv t.castSucc * cv t.succ * cartan M (p t.castSucc) (p t.succ)) ≤
      -(4 * (k : ℝ)) + 4 - 2 * Real.sqrt 2 * phi := by
    have hterm : ∀ t : Fin k,
        2 * cv t.castSucc * cv t.succ * cartan M (p t.castSucc) (p t.succ) ≤
          if t.val = 0 then -(2 * Real.sqrt 2 * phi) else -4 := by
      intro t
      by_cases ht0 : t.val = 0
      · rw [if_pos ht0]
        have hc0 : cv t.castSucc = 1 := by
          dsimp only [cv]; rw [if_pos (Or.inl (by simp [ht0]))]
        have hc1 : cv t.succ = Real.sqrt 2 := by
          dsimp only [cv]; rw [if_neg (by simp [ht0]; omega)]
        have hcart : cartan M (p t.castSucc) (p t.succ) = -phi := by
          have hp0 : p t.castSucc = p 0 := congrArg p (Fin.ext (by simp [ht0]))
          have hp1 : p t.succ = p ⟨1, by omega⟩ := congrArg p (Fin.ext (by simp [ht0]))
          rw [hp0, hp1]; exact cartan_eq_neg_phi_of_eq_five hfirst
        rw [hc0, hc1, hcart]; ring_nf; rfl
      · rw [if_neg ht0]
        by_cases htk : t.val = k - 1
        · have hc1 : cv t.castSucc = Real.sqrt 2 := by
            dsimp only [cv]; rw [if_neg (by simp; omega)]
          have hc2 : cv t.succ = 1 := by
            dsimp only [cv]; rw [if_pos (Or.inr (by simp; omega))]
          have hcart : cartan M (p t.castSucc) (p t.succ) ≤ -Real.sqrt 2 := by
            have hp1 : p t.castSucc = p ⟨k - 1, by omega⟩ := congrArg p (Fin.ext (by simp [htk]))
            have hp2 : p t.succ = p ⟨k, by omega⟩ := congrArg p (Fin.ext (by simp [htk]; omega))
            rw [hp1, hp2]; exact cartan_le_neg_sqrt_two_of_ge_four hlast
          rw [hc1, hc2]; nlinarith
        · have hc1 : cv t.castSucc = Real.sqrt 2 := by
            dsimp only [cv]; rw [if_neg (by simp; omega)]
          have hc2 : cv t.succ = Real.sqrt 2 := by
            dsimp only [cv]; rw [if_neg (by simp; omega)]
          have hcart : cartan M (p t.castSucc) (p t.succ) ≤ -1 :=
            cartan_le_neg_one_of_adj (hpath t)
          rw [hc1, hc2]; nlinarith
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
    have hsum_rhs : (∑ t : Fin k, if t.val = 0 then -(2 * Real.sqrt 2 * phi) else (-4 : ℝ)) =
        -(4 * (k : ℝ)) + 4 - 2 * Real.sqrt 2 * phi := by
      have h0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceIte]
      have hrest : (∑ t ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
          if t.val = 0 then -(2 * Real.sqrt 2 * phi) else (-4 : ℝ)) =
          ((k - 1 : ℕ) : ℝ) * (-4) := by
        have hcongr : ∀ t ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
            (if t.val = 0 then -(2 * Real.sqrt 2 * phi) else (-4 : ℝ)) = -4 := by
          intro t ht; rw [if_neg]; intro h; exact (Finset.mem_erase.mp ht).1 (Fin.ext h)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem h0,
          Finset.card_univ, Fintype.card_fin]
        simp
      rw [hrest, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    linarith
  have hsqrt2_gt : (14 : ℝ) / 10 < Real.sqrt 2 := by
    have : (14 / 10 : ℝ) ^ 2 < 2 := by norm_num
    nlinarith
  have hphi := phi_gt
  nlinarith

private lemma no_three_five_three (ps : IsPosSemidef M)
    {x a b y : I} (hxa : Adj M x a) (hab : M a b = 5) (hby : Adj M b y)
    (h1 : x ≠ b) (h2 : x ≠ y) (h3 : y ≠ a) (h4 : a ≠ b) : False := by
  have hle := cartanForm_quad_le (M := M) hxa.1 h1 h2 h4 h3.symm hby.1
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1)
  have hps := ps ((1 : ℝ) • simpleRoot x + (2 : ℝ) • simpleRoot a +
    (2 : ℝ) • simpleRoot b + (1 : ℝ) • simpleRoot y)
  have hxa_c := cartan_le_neg_one_of_adj hxa
  have hab_c := cartan_eq_neg_phi_of_eq_five hab
  have hby_c := cartan_le_neg_one_of_adj hby
  have hphi := phi_gt
  nlinarith

private lemma no_five_fork (ps : IsPosSemidef M)
    {k : ℕ} (hk : 1 ≤ k) (p : Fin (k + 1) → I) (hp : Function.Injective p)
    (hpath : ∀ t : Fin k, Adj M (p t.castSucc) (p t.succ))
    (hfirst : M (p 0) (p ⟨1, by omega⟩) = 5)
    {u v : I} (huv : u ≠ v) (hu_not : ∀ t, p t ≠ u) (hv_not : ∀ t, p t ≠ v)
    (hu_adj : Adj M (p ⟨k, by omega⟩) u) (hv_adj : Adj M (p ⟨k, by omega⟩) v) : False := by
  let q : Fin (k + 3) → I := fun t =>
    if h : t.val < k + 1 then p ⟨t.val, h⟩
    else if t.val = k + 1 then u else v
  have hq_inj : Function.Injective q := by
    intro t₁ t₂ heq
    dsimp only [q] at heq
    split_ifs at heq with h1 h2 h3 h4 h5
    · have hp_eq : (⟨t₁.val, h1⟩ : Fin (k + 1)) = ⟨t₂.val, h2⟩ := hp heq
      have hval : (⟨t₁.val, h1⟩ : Fin (k + 1)).val = (⟨t₂.val, h2⟩ : Fin (k + 1)).val :=
        congrArg Fin.val hp_eq
      exact Fin.ext hval
    · exact (hu_not _ heq).elim
    · exact (hv_not _ heq).elim
    · exact (hu_not _ heq.symm).elim
    · exact Fin.ext (by omega)
    · exact (huv heq).elim
    · exact (hv_not _ heq.symm).elim
    · exact (huv heq.symm).elim
    · exact Fin.ext (by omega)
  let cv : Fin (k + 3) → ℝ := fun t =>
    if t.val = 0 then phi
    else if t.val < k + 1 then 2 else 1
  have hcv : ∀ t, 0 ≤ cv t := by
    intro t; dsimp only [cv]; split_ifs
    · exact phi_pos.le
    · norm_num
    · norm_num
  let uIdx : Fin (k + 3) := ⟨k + 1, by omega⟩
  let vIdx : Fin (k + 3) := ⟨k + 2, by omega⟩
  let kIdx : Fin (k + 3) := ⟨k, by omega⟩
  let f1 : Fin k → Fin (k + 3) × Fin (k + 3) := fun t => (⟨t.val, by omega⟩, ⟨t.val + 1, by omega⟩)
  let f2 : Fin k → Fin (k + 3) × Fin (k + 3) := fun t => (⟨t.val + 1, by omega⟩, ⟨t.val, by omega⟩)
  let E_path : Finset (Fin (k + 3) × Fin (k + 3)) :=
    Finset.univ.image f1 ∪ Finset.univ.image f2
  let E_fork : Finset (Fin (k + 3) × Fin (k + 3)) :=
    {(kIdx, uIdx), (uIdx, kIdx), (kIdx, vIdx), (vIdx, kIdx)}
  have hdisj_p : Disjoint (Finset.univ.image f1) (Finset.univ.image f2) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t₂, _, heq⟩
    have hfst := congrArg (fun x => (x.1 : ℕ)) heq
    have hsnd := congrArg (fun x => (x.2 : ℕ)) heq
    dsimp only [f1, f2] at hfst hsnd; omega
  have hdisj_pf : Disjoint E_path E_fork := by
    rw [Finset.disjoint_left]
    intro e hpE hfE
    have hlt : e.1.val < k + 1 ∧ e.2.val < k + 1 := by
      rcases Finset.mem_union.mp hpE with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact ⟨by dsimp [f1]; omega, by dsimp [f1]; omega⟩
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact ⟨by dsimp [f2]; omega, by dsimp [f2]; omega⟩
    simp only [E_fork, Finset.mem_insert, Finset.mem_singleton] at hfE
    rcases hfE with rfl | rfl | rfl | rfl <;> simp [uIdx, vIdx, kIdx] at hlt
  have hE_ne : ∀ e ∈ E_path ∪ E_fork, e.1 ≠ e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with hpE | hfE
    · rcases Finset.mem_union.mp hpE with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        intro h; have := congrArg Fin.val h; simp [f1] at this
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        intro h; have := congrArg Fin.val h; simp [f2] at this
    · simp only [E_fork, Finset.mem_insert, Finset.mem_singleton] at hfE
      rcases hfE with rfl | rfl | rfl | rfl <;>
        (intro h; have := congrArg Fin.val h; simp [kIdx, uIdx, vIdx] at this)
  have hle := cartanForm_vecFin_le (M := M) q hq_inj cv hcv (E_path ∪ E_fork) hE_ne
  have hps := ps (∑ t : Fin (k + 3), cv t • simpleRoot (q t))
  rw [Finset.sum_union hdisj_pf] at hle
  have hdiag : (∑ t : Fin (k + 3), 2 * cv t ^ 2) = 2 * phi ^ 2 + 8 * (k : ℝ) + 4 := by
    have h0 : (⟨0, by omega⟩ : Fin (k + 3)) ∈ Finset.univ := Finset.mem_univ _
    have hu_m : uIdx ∈ Finset.univ.erase ⟨0, by omega⟩ := by simp [uIdx]
    have hv_m : vIdx ∈ (Finset.univ.erase ⟨0, by omega⟩).erase uIdx := by simp [uIdx, vIdx]
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hu_m,
      ← Finset.add_sum_erase _ _ hv_m]
    have hrest : (∑ t ∈ ((Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 3))).erase uIdx).erase vIdx,
        2 * cv t ^ 2) = 8 * (k : ℝ) := by
      have hcongr : ∀ t ∈ ((Finset.univ.erase (⟨0, by omega⟩ : Fin (k + 3))).erase uIdx).erase vIdx,
          2 * cv t ^ 2 = (8 : ℝ) := by
        intro t ht
        have hnv : t ≠ vIdx := (Finset.mem_erase.mp ht).1
        have hnu : t ≠ uIdx := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        have hn0 : t ≠ ⟨0, by omega⟩ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
        have hv1 : t.val ≠ 0 := fun h => hn0 (Fin.ext h)
        have hv2 : t.val ≠ k + 1 := fun h => hnu (Fin.ext h)
        have hv3 : t.val ≠ k + 2 := fun h => hnv (Fin.ext h)
        have hlt : t.val < k + 1 := by omega
        dsimp only [cv]; rw [if_neg hv1, if_pos hlt]; norm_num
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem hv_m,
        Finset.card_erase_of_mem hu_m, Finset.card_erase_of_mem h0,
        Finset.card_univ, Fintype.card_fin]
      simp; ring
    rw [hrest]
    have hc0 : cv ⟨0, by omega⟩ = phi := by dsimp only [cv]; rw [if_pos rfl]
    have hcu : cv uIdx = 1 := by dsimp only [cv, uIdx]; rw [if_neg (by omega), if_neg (by omega)]
    have hcv' : cv vIdx = 1 := by dsimp only [cv, vIdx]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hc0, hcu, hcv']; ring
  have hfork_le : (∑ e ∈ E_fork, cv e.1 * cv e.2 * cartan M (q e.1) (q e.2)) ≤ -8 := by
    have hne1 : (kIdx, uIdx) ∉ ({(uIdx, kIdx), (kIdx, vIdx), (vIdx, kIdx)} : Finset _) := by
      simp [kIdx, uIdx, vIdx, Fin.ext_iff]
    have hne2 : (uIdx, kIdx) ∉ ({(kIdx, vIdx), (vIdx, kIdx)} : Finset _) := by
      simp [kIdx, uIdx, vIdx, Fin.ext_iff]
    have hne3 : (kIdx, vIdx) ∉ ({(vIdx, kIdx)} : Finset _) := by
      simp [kIdx, vIdx, Fin.ext_iff]
    simp only [E_fork, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
      Finset.sum_singleton]
    have hck : cv kIdx = 2 := by dsimp only [cv, kIdx]; rw [if_neg (by omega), if_pos (by omega)]
    have hcu : cv uIdx = 1 := by dsimp only [cv, uIdx]; rw [if_neg (by omega), if_neg (by omega)]
    have hcv' : cv vIdx = 1 := by dsimp only [cv, vIdx]; rw [if_neg (by omega), if_neg (by omega)]
    have hqk : q kIdx = p ⟨k, by omega⟩ := by dsimp only [q, kIdx]; rw [dif_pos (by omega)]
    have hqu : q uIdx = u := by dsimp only [q, uIdx]; rw [dif_neg (by omega), if_pos rfl]
    have hqv : q vIdx = v := by dsimp only [q, vIdx]; rw [dif_neg (by omega), if_neg (by omega)]
    rw [hck, hcu, hcv', hqk, hqu, hqv, cartan_symm M u _, cartan_symm M v _]
    have h1 := cartan_le_neg_one_of_adj hu_adj
    have h2 := cartan_le_neg_one_of_adj hv_adj
    linarith
  have hpath_le : (∑ e ∈ E_path, cv e.1 * cv e.2 * cartan M (q e.1) (q e.2)) ≤
      -4 * phi ^ 2 - 8 * (k : ℝ) + 8 := by
    rw [Finset.sum_union hdisj_p]
    have h1 : (∑ e ∈ Finset.univ.image f1, cv e.1 * cv e.2 * cartan M (q e.1) (q e.2)) =
        ∑ t : Fin k, cv (f1 t).1 * cv (f1 t).2 * cartan M (q (f1 t).1) (q (f1 t).2) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by
        have := congrArg (fun x => (x.1 : ℕ)) h; simpa [f1] using this))]
    have h2 : (∑ e ∈ Finset.univ.image f2, cv e.1 * cv e.2 * cartan M (q e.1) (q e.2)) =
        ∑ t : Fin k, cv (f1 t).1 * cv (f1 t).2 * cartan M (q (f1 t).1) (q (f1 t).2) := by
      rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by
        have := congrArg (fun x => (x.2 : ℕ)) h; simpa [f2] using this))]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [f1, f2]; rw [cartan_symm]; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hterm : ∀ t : Fin k,
        cv (f1 t).1 * cv (f1 t).2 * cartan M (q (f1 t).1) (q (f1 t).2) +
        cv (f1 t).1 * cv (f1 t).2 * cartan M (q (f1 t).1) (q (f1 t).2) ≤
          if t.val = 0 then -(4 * phi ^ 2) else -8 := by
      intro t
      have hq1 : q (f1 t).1 = p t.castSucc := by
        dsimp only [q, f1]; rw [dif_pos (by omega)]; rfl
      have hq2 : q (f1 t).2 = p t.succ := by
        dsimp only [q, f1]; rw [dif_pos (by omega)]; rfl
      rw [hq1, hq2]
      by_cases ht0 : t.val = 0
      · rw [if_pos ht0]
        have hc1 : cv (f1 t).1 = phi := by dsimp only [cv, f1]; rw [if_pos ht0]
        have hc2 : cv (f1 t).2 = 2 := by dsimp only [cv, f1]; rw [if_neg (by omega), if_pos (by omega)]
        have hcart : cartan M (p t.castSucc) (p t.succ) = -phi := by
          have hp0 : p t.castSucc = p 0 := congrArg p (Fin.ext (by simp [ht0]))
          have hp1 : p t.succ = p ⟨1, by omega⟩ := congrArg p (Fin.ext (by simp [ht0]))
          rw [hp0, hp1]; exact cartan_eq_neg_phi_of_eq_five hfirst
        rw [hc1, hc2, hcart]; ring_nf; rfl
      · rw [if_neg ht0]
        have hc1 : cv (f1 t).1 = 2 := by dsimp only [cv, f1]; rw [if_neg ht0, if_pos (by omega)]
        have hc2 : cv (f1 t).2 = 2 := by dsimp only [cv, f1]; rw [if_neg (by omega), if_pos (by omega)]
        have hcart : cartan M (p t.castSucc) (p t.succ) ≤ -1 :=
          cartan_le_neg_one_of_adj (hpath t)
        rw [hc1, hc2]; linarith
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
    have h0 : (⟨0, by omega⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hsum_rhs : (∑ t : Fin k, if t.val = 0 then -(4 * phi ^ 2) else (-8 : ℝ)) =
        -4 * phi ^ 2 - 8 * (k : ℝ) + 8 := by
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [↓reduceIte]
      have hrest : (∑ t ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
          if t.val = 0 then -(4 * phi ^ 2) else (-8 : ℝ)) = ((k - 1 : ℕ) : ℝ) * (-8) := by
        have hcongr : ∀ t ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k),
            (if t.val = 0 then -(4 * phi ^ 2) else (-8 : ℝ)) = -8 := by
          intro t ht; rw [if_neg]; intro h; exact (Finset.mem_erase.mp ht).1 (Fin.ext h)
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem h0,
          Finset.card_univ, Fintype.card_fin]
        simp
      rw [hrest, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    linarith
  have hphi_sq := phi_sq
  have hphi_gt := phi_gt
  nlinarith

private lemma no_five_333 (ps : IsPosSemidef M)
    (p : Fin 5 → I) (hp : Function.Injective p)
    (hpath : ∀ t : Fin 4, Adj M (p t.castSucc) (p t.succ))
    (hfirst : M (p 0) (p 1) = 5) : False := by
  have hne : ∀ a b : Fin 5, a ≠ b → p a ≠ p b := fun a b h heq => h (hp heq)
  have hle := cartanForm_pent_le (M := M)
    (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 0 4 (by decide))
    (hne 1 3 (by decide)) (hne 1 4 (by decide)) (hne 2 4 (by decide))
    (by norm_num : (0 : ℝ) ≤ 11) (by norm_num : (0 : ℝ) ≤ 14)
    (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 1)
  have hps := ps ((11 : ℝ) • simpleRoot (p 0) + (14 : ℝ) • simpleRoot (p 1) +
    (9 : ℝ) • simpleRoot (p 2) + (5 : ℝ) • simpleRoot (p 3) + (1 : ℝ) • simpleRoot (p 4))
  have h01 : cartan M (p 0) (p 1) = -phi := cartan_eq_neg_phi_of_eq_five hfirst
  have h12 : cartan M (p 1) (p 2) ≤ -1 := cartan_le_neg_one_of_adj (hpath 1)
  have h23 : cartan M (p 2) (p 3) ≤ -1 := cartan_le_neg_one_of_adj (hpath 2)
  have h34 : cartan M (p 3) (p 4) ≤ -1 := cartan_le_neg_one_of_adj (hpath 3)
  have hphi := phi_gt
  nlinarith

private lemma no_five [Fintype I] (conn : Connected M) (ps : IsPosSemidef M)
    (hcard : 3 ≤ Fintype.card I) (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M)
    (non : ¬ IsSimplyLaced M) {a₀ b₀ : I} (hab₀ : Adj M a₀ b₀) (h5 : M a₀ b₀ = 5) : False := by
  -- Step 1: every other edge has M = 3
  have hall_other_3 : ∀ u v : I, Adj M u v →
      ¬ ((u = a₀ ∧ v = b₀) ∨ (u = b₀ ∧ v = a₀)) → M u v = 3 := by
    intro u v huv hne_ab
    have hge3 := edge_ge_three conn ps hcard huv
    by_contra hne3
    have hge4 : 4 ≤ M u v := by omega
    obtain ⟨l, hl_ne, hl_nod, hl_path, hl_head, hl_last⟩ := exists_simple_path conn a₀ u
    -- Helper: kill any Nodup path starting with 5-edge and ending with ≥4-edge of length ≥ 3
    have kill_path : ∀ (L : List I), L.Nodup → IsPath M L → (hL3 : 3 ≤ L.length) →
        M (L[0]'(by omega)) (L[1]'(by omega)) = 5 →
        4 ≤ M (L[L.length - 2]'(by omega)) (L[L.length - 1]'(by omega)) → False := by
      intro L hL_nod hL_path hL3 hL_first hL_last
      let p' : Fin ((L.length - 1) + 1) → I := fun t => L[t.val]'(by omega)
      have hp' : Function.Injective p' := fun t₁ t₂ h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hL_nod).mp h)
      refine no_five_other_non3 ps (by omega : 2 ≤ L.length - 1) p' hp'
        (fun t => hL_path t.val (by omega)) hL_first ?_
      have h1 : L.length - 1 - 1 = L.length - 2 := by omega
      simpa only [p', h1] using hL_last
    -- Helper: given a Nodup path L of length ≥ 2 starting with a 5-edge and ending at u,
    -- extend or truncate by v (with Adj M u v, 4 ≤ M u v) unless L = [u, v] or [v, u]!
    have kill_from_L : ∀ (L : List I) (hL_ne : L ≠ []), L.Nodup → IsPath M L →
        (hL2 : 2 ≤ L.length) →
        M (L[0]'(by omega)) (L[1]'(by omega)) = 5 →
        L.getLast hL_ne = u →
        ¬ (L.length = 2 ∧ L[0]'(by omega) = v) → False := by
      intro L hL_ne hL_nod hL_path hL2 hL_first hL_last hnot_same
      by_cases hv : v ∈ L
      · obtain ⟨r, hr_lt, hlr⟩ := List.mem_iff_getElem.mp hv
        have hr_ne_last : r ≠ L.length - 1 := by
          intro heq
          have hlast_eq : L[r]'hr_lt = u := by
            calc L[r]'hr_lt = L[L.length - 1]'(by omega) := by congr 1
              _ = L.getLast hL_ne := (List.getLast_eq_getElem hL_ne).symm
              _ = u := hL_last
          exact huv.1 (hlast_eq.symm.trans hlr)
        have hr_eq : r = L.length - 2 := by
          by_contra hne2
          have hge2 : r + 2 ≤ L.length - 1 := by omega
          have hadj : Adj M (L[r]'hr_lt) (L[L.length - 1]'(by omega)) := by
            rw [hlr, ← List.getLast_eq_getElem hL_ne, hL_last]; exact adj_symm huv
          exact path_no_chord conn ps hcard non hL_nod hL_path hge2 (by omega) hadj
        have hL3 : 3 ≤ L.length := by
          by_contra hlt3
          have hlen2 : L.length = 2 := by omega
          have hr0 : r = 0 := by omega
          apply hnot_same
          refine ⟨hlen2, ?_⟩
          have : L[0]'(by omega) = L[r]'hr_lt := by congr 1; exact hr0.symm
          rw [this, hlr]
        refine kill_path L hL_nod hL_path hL3 hL_first ?_
        have h1 : L[L.length - 2]'(by omega) = v := by
          have : L[L.length - 2]'(by omega) = L[r]'hr_lt := by congr 1; exact hr_eq.symm
          rw [this, hlr]
        have h2 : L[L.length - 1]'(by omega) = u := by
          rw [← List.getLast_eq_getElem hL_ne, hL_last]
        rw [h1, h2, M.symmetric]; exact hge4
      · let L2 := L ++ [v]
        have hL2_nod : L2.Nodup := by
          rw [List.nodup_append]
          exact ⟨hL_nod, List.nodup_singleton v, fun x hx y hy heq => by
            simp only [List.mem_singleton] at hy; subst hy; exact hv (heq ▸ hx)⟩
        have hL2_path : IsPath M L2 := isPath_concat hL_path hL_ne (by rw [hL_last]; exact huv)
        have hL2_3 : 3 ≤ L2.length := by simp [L2]; omega
        refine kill_path L2 hL2_nod hL2_path hL2_3 ?_ ?_
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact hL_first
        · have h1 : L2[L2.length - 2]'(by omega) = u := by
            rw [List.getElem_append_left (by simp [L2]; omega)]
            have heq : L2.length - 2 = L.length - 1 := by simp [L2]
            simp only [heq, ← List.getLast_eq_getElem hL_ne, hL_last]
          have h2 : L2[L2.length - 1]'(by omega) = v := by
            have hne2 : L2 ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            rw [← List.getLast_eq_getElem hne2]; simp [L2]
          rw [h1, h2]; exact hge4
    by_cases hb : b₀ ∈ l
    · obtain ⟨m, hm_lt, hlm⟩ := List.mem_iff_getElem.mp hb
      have hm_ne0 : m ≠ 0 := by
        intro h0
        have : l[m]'hm_lt = a₀ := by rw [← hl_head, List.head_eq_getElem hl_ne]; congr 1
        exact hab₀.1 (this.symm.trans hlm)
      have hm1 : m = 1 := by
        by_contra hne1
        have hge2 : 0 + 2 ≤ m := by omega
        have hadj0m : Adj M (l[0]'(by omega)) (l[m]'hm_lt) := by
          rw [← List.head_eq_getElem hl_ne, hl_head, hlm]; exact hab₀
        exact path_no_chord conn ps hcard non hl_nod hl_path hge2 hm_lt hadj0m
      have hl2 : 2 ≤ l.length := by omega
      have hl0 : l[0]'(by omega) = a₀ := by rw [← List.head_eq_getElem hl_ne, hl_head]
      have hl1 : l[1]'(by omega) = b₀ := by
        have : l[1]'(by omega) = l[m]'hm_lt := by congr 1; exact hm1.symm
        rw [this, hlm]
      refine kill_from_L l hl_ne hl_nod hl_path hl2 (by rw [hl0, hl1]; exact h5) hl_last ?_
      rintro ⟨hlen2, hv0⟩
      have hua : u = b₀ := by
        rw [← hl_last, List.getLast_eq_getElem hl_ne, ← hl1]; congr 1; omega
      have hva : v = a₀ := hv0.symm.trans hl0
      exact hne_ab (Or.inr ⟨hua, hva⟩)
    · let l1 := b₀ :: l
      have hl1_ne : l1 ≠ [] := List.cons_ne_nil _ _
      have hl1_nod : l1.Nodup := List.nodup_cons.mpr ⟨hb, hl_nod⟩
      have hl1_path : IsPath M l1 := by
        intro idx hidx
        cases idx with
        | zero =>
            simp only [l1, List.getElem_cons_zero, List.getElem_cons_succ]
            rw [← List.head_eq_getElem hl_ne, hl_head]; exact adj_symm hab₀
        | succ idx' =>
            simp only [l1, List.getElem_cons_succ]
            exact hl_path idx' (by simpa [l1] using hidx)
      have hl1_2 : 2 ≤ l1.length := by
        have := List.length_pos_of_ne_nil hl_ne; simp [l1]; omega
      have hl1_first : M (l1[0]'(by omega)) (l1[1]'(by omega)) = 5 := by
        simp only [l1, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [← List.head_eq_getElem hl_ne, hl_head, M.symmetric]; exact h5
      have hl1_last : l1.getLast hl1_ne = u := by rw [List.getLast_cons hl_ne, hl_last]
      refine kill_from_L l1 hl1_ne hl1_nod hl1_path hl1_2 hl1_first hl1_last ?_
      rintro ⟨hlen2, hv0⟩
      have hlen_l : l.length = 1 := by simp [l1] at hlen2; omega
      have hua : u = a₀ := by
        rw [← hl_last, ← hl_head, List.head_eq_getElem hl_ne, List.getLast_eq_getElem hl_ne]
        congr 1; omega
      have hvb : v = b₀ := by simpa [l1] using hv0.symm
      exact hne_ab (Or.inl ⟨hua, hvb⟩)
  -- Step 2: one of a₀, b₀ has degree 1
  have hleaf : (∀ x, Adj M a₀ x → x = b₀) ∨ (∀ y, Adj M b₀ y → y = a₀) := by
    by_contra hno
    push Not at hno
    obtain ⟨⟨x, hxa, hxb⟩, ⟨y, hby, hya⟩⟩ := hno
    have hxy : x ≠ y := by
      intro heq; subst heq
      let p : Fin 3 → I := ![x, a₀, b₀]
      have hp : Function.Injective p := by
        intro t₁ t₂ h; fin_cases t₁ <;> fin_cases t₂ <;>
          simp [p, hxa.1, hxa.1.symm, hxb, hxb.symm, hab₀.1, hab₀.1.symm] at h ⊢
      refine no_cycle conn ps hcard non (le_refl 3) p hp (fun t => ?_)
      fin_cases t
      · exact adj_symm hxa
      · exact hab₀
      · exact hby
    exact no_three_five_three ps (adj_symm hxa) h5 hby hxb hxy hya hab₀.1
  -- Step 3: orient (a, b) with a a leaf; longest simple path covers all of I and has length 3 or 4
  have kill_oriented : ∀ (a b : I), Adj M a b → M a b = 5 → (∀ x, Adj M a x → x = b) →
      (∀ u v, Adj M u v → ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) → M u v = 3) → False := by
    intro a b hab h5' ha_leaf hother3
    let Good : Set ℕ := {n | ∃ l : List I, ∃ hl2 : 2 ≤ l.length, l.length = n ∧
      l.Nodup ∧ IsPath M l ∧ l[0]'(by omega) = a ∧ l[1]'(by omega) = b}
    have hGood_ne : Good.Nonempty := ⟨2, [a, b], le_refl 2, rfl,
      List.nodup_cons.mpr ⟨by simp [hab.1], List.nodup_singleton b⟩,
      fun idx hidx => by
        have h0 : idx = 0 := by simp at hidx; omega
        subst h0; exact hab, rfl, rfl⟩
    have hGood_fin : Good.Finite := (Set.finite_Iic (Fintype.card I)).subset (by
      rintro n ⟨l, _, rfl, hnod, _⟩
      exact hnod.length_le_card)
    obtain ⟨N, hN_mem, hN_max⟩ := Set.exists_max_image Good id hGood_fin hGood_ne
    obtain ⟨l, hl_ge2, hlen_l, hl_nod, hl_path, hl0, hl1⟩ := hN_mem
    have hl_cover : ∀ x : I, x ∈ l := by
      intro x
      by_contra hx_not
      obtain ⟨q, hq_ne, _, hq_path, hq_head, hq_last⟩ := exists_simple_path conn a x
      have hex_out : ∃ m : ℕ, ∃ hm : m < q.length, q[m] ∉ l :=
        ⟨q.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil hq_ne) zero_lt_one, by
          rw [← List.getLast_eq_getElem hq_ne, hq_last]; exact hx_not⟩
      let m := Nat.find hex_out
      obtain ⟨hm_lt, hm_not⟩ := Nat.find_spec hex_out
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        apply hm_not
        have : q[m]'hm_lt = a := by rw [← hq_head, List.head_eq_getElem hq_ne]; congr 1
        rw [this, ← hl0]; exact List.getElem_mem (by omega)
      have hprev_in : q[m - 1]'(by omega) ∈ l := by
        by_contra hno
        exact Nat.find_min hex_out (by omega : m - 1 < m) ⟨by omega, hno⟩
      let y := q[m]'hm_lt
      let z := q[m - 1]'(by omega)
      have hzy : Adj M z y := by
        have := hq_path (m - 1) (by omega)
        simpa [z, y, show m - 1 + 1 = m by omega] using this
      obtain ⟨r, hr_lt, hlr⟩ := List.mem_iff_getElem.mp hprev_in
      have hr_pos : 0 < r := by
        by_contra h0; have hr0 : r = 0 := by omega
        have hza : z = a := by
          calc z = l[r]'hr_lt := hlr.symm
            _ = l[0]'(by omega) := by congr 1
            _ = a := hl0
        have hyb : y = b := ha_leaf y (by rw [← hza]; exact hzy)
        apply hm_not; rw [show q[m] = y from rfl, hyb, ← hl1]
        exact List.getElem_mem (by omega)
      by_cases hlast : r = l.length - 1
      · have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast_z : l.getLast hl_ne = z := by
          calc l.getLast hl_ne = l[l.length - 1]'(by omega) := List.getLast_eq_getElem hl_ne
            _ = l[r]'hr_lt := by congr 1; exact hlast.symm
            _ = z := hlr
        let l' := l ++ [y]
        have hl'_nod : l'.Nodup := by
          rw [List.nodup_append]
          exact ⟨hl_nod, List.nodup_singleton y, fun w hw t ht heq => by
            simp only [List.mem_singleton] at ht; subst ht
            rw [heq] at hw; exact hm_not hw⟩
        have hl'_path : IsPath M l' := isPath_concat hl_path hl_ne (by rw [hlast_z]; exact hzy)
        have hmem_good : l'.length ∈ Good :=
          ⟨l', by simp [l']; omega, rfl, hl'_nod, hl'_path,
            by rw [List.getElem_append_left (by omega)]; exact hl0,
            by rw [List.getElem_append_left (by omega)]; exact hl1⟩
        have hle := hN_max l'.length hmem_good
        simp [l', hlen_l] at hle
      · have hr_lt1 : r + 1 < l.length := by omega
        let pref : Fin (r + 1) → I := fun t => l[t.val]'(by omega)
        have hpref_inj : Function.Injective pref := fun t₁ t₂ h =>
          Fin.ext ((List.Nodup.getElem_inj_iff hl_nod).mp h)
        have hne_uy : l[r + 1]'hr_lt1 ≠ y := fun h =>
          hm_not (by rw [show q[m] = y from rfl, ← h]; exact List.getElem_mem hr_lt1)
        have hu_not : ∀ t : Fin (r + 1), pref t ≠ l[r + 1]'hr_lt1 := fun t h => by
          have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
        have hv_not : ∀ t : Fin (r + 1), pref t ≠ y := fun t h =>
          hm_not (by rw [show q[m] = y from rfl, ← h]; exact List.getElem_mem (by omega))
        refine no_five_fork ps hr_pos pref hpref_inj
          (fun t => hl_path t.val (by omega))
          (by simpa [pref, hl0, hl1] using h5')
          hne_uy hu_not hv_not ?_ ?_
        · show Adj M (l[r]'hr_lt) (l[r + 1]'hr_lt1); exact hl_path r hr_lt1
        · show Adj M (l[r]'hr_lt) y; rw [hlr]; exact hzy
    have hl_card : l.length = Fintype.card I := by
      have hle1 : l.length ≤ Fintype.card I := hl_nod.length_le_card
      have hle2 : Fintype.card I ≤ l.length := by
        have hsub : (Finset.univ : Finset I) ⊆ l.toFinset :=
          fun x _ => List.mem_toFinset.mpr (hl_cover x)
        calc Fintype.card I = (Finset.univ : Finset I).card := rfl
          _ ≤ l.toFinset.card := Finset.card_le_card hsub
          _ ≤ l.length := List.toFinset_card_le l
      omega
    have hl_le4 : l.length ≤ 4 := by
      by_contra h5len
      have hge5 : 5 ≤ l.length := by omega
      let p5 : Fin 5 → I := fun t => l[t.val]'(by omega)
      have hp5 : Function.Injective p5 := fun t₁ t₂ h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hl_nod).mp h)
      exact no_five_333 ps p5 hp5 (fun t => hl_path t.val (by omega))
        (by simpa [p5, hl0, hl1] using h5')
    obtain ⟨δ, hδ_rad, hδ_pos, _⟩ := exists_pos_rad_generator conn ps sing
    have horth : ∀ i : I, ∑ j : I, δ j * cartan M i j = 0 := by
      intro i
      have h1 : cartanForm M (simpleRoot i) δ = 0 := by
        rw [cartanForm_symm]; exact (mem_radical_iff_orth ps δ).mp hδ_rad (simpleRoot i)
      rw [cartanForm_simpleRoot_left, Finsupp.sum_fintype δ _ (fun _ => by simp)] at h1
      simpa only [cartan_symm M i] using h1
    have hphi_sq := phi_sq
    have hlen_cases : l.length = 3 ∨ l.length = 4 := by omega
    rcases hlen_cases with hlen3 | hlen4
    · let v0 := l[0]'(by omega); let v1 := l[1]'(by omega); let v2 := l[2]'(by omega)
      have h01 : v0 ≠ v1 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h02 : v0 ≠ v2 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h12 : v1 ≠ v2 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h01_5 : M v0 v1 = 5 := by simpa [v0, v1, hl0, hl1] using h5'
      have h12_3 : M v1 v2 = 3 := by
        apply hother3 v1 v2 (hl_path 1 (by omega))
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h01 (by rw [show v0 = a from hl0, ← h1])
        · exact h02 (by rw [show v0 = a from hl0, ← h2])
      have h02_2 : M v0 v2 = 2 := by
        by_contra hne2
        exact path_no_chord conn ps hcard non hl_nod hl_path (le_refl 2) (by omega) ⟨h02, hne2⟩
      have huniv : (Finset.univ : Finset I) = {v0, v1, v2} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hx := hl_cover x
        rw [List.mem_iff_getElem] at hx
        obtain ⟨idx, hidx, rfl⟩ := hx
        have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp [v0, v1, v2]
      have hsum_eq : ∀ i : I,
          δ v0 * cartan M i v0 + δ v1 * cartan M i v1 + δ v2 * cartan M i v2 = 0 := by
        intro i
        have h := horth i
        rw [huniv, Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at h
        linarith
      have eq0 := hsum_eq v0; have eq1 := hsum_eq v1; have eq2 := hsum_eq v2
      rw [cartan_diag, cartan_eq_neg_phi_of_eq_five h01_5,
        cartan_eq_zero_of_eq_two M h02_2] at eq0
      rw [cartan_symm M v1 v0, cartan_eq_neg_phi_of_eq_five h01_5, cartan_diag,
        cartan_eq_neg_one_of_eq_three h12_3] at eq1
      rw [cartan_symm M v2 v0, cartan_eq_zero_of_eq_two M h02_2,
        cartan_symm M v2 v1, cartan_eq_neg_one_of_eq_three h12_3, cartan_diag] at eq2
      have hd1 : 0 < δ v1 := hδ_pos v1
      have h3 : (3 - phi ^ 2) * δ v1 = 0 := by linear_combination 2 * eq1 + phi * eq0 + eq2
      have hphi_eq : phi ^ 2 = 3 := by nlinarith
      nlinarith [phi_gt]
    · let v0 := l[0]'(by omega); let v1 := l[1]'(by omega)
      let v2 := l[2]'(by omega); let v3 := l[3]'(by omega)
      have h01 : v0 ≠ v1 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h02 : v0 ≠ v2 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h03 : v0 ≠ v3 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h12 : v1 ≠ v2 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h13 : v1 ≠ v3 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h23 : v2 ≠ v3 := fun h => by have := (List.Nodup.getElem_inj_iff hl_nod).mp h; omega
      have h01_5 : M v0 v1 = 5 := by simpa [v0, v1, hl0, hl1] using h5'
      have h12_3 : M v1 v2 = 3 := by
        apply hother3 v1 v2 (hl_path 1 (by omega))
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h01 (by rw [show v0 = a from hl0, ← h1])
        · exact h02 (by rw [show v0 = a from hl0, ← h2])
      have h23_3 : M v2 v3 = 3 := by
        apply hother3 v2 v3 (hl_path 2 (by omega))
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h02 (by rw [show v0 = a from hl0, ← h1])
        · exact h03 (by rw [show v0 = a from hl0, ← h2])
      have h02_2 : M v0 v2 = 2 := by
        by_contra hne2
        exact path_no_chord conn ps hcard non hl_nod hl_path (le_refl 2) (by omega) ⟨h02, hne2⟩
      have h03_2 : M v0 v3 = 2 := by
        by_contra hne2
        exact path_no_chord conn ps hcard non hl_nod hl_path (by omega : 0 + 2 ≤ 3) (by omega) ⟨h03, hne2⟩
      have h13_2 : M v1 v3 = 2 := by
        by_contra hne2
        exact path_no_chord conn ps hcard non hl_nod hl_path (le_refl 3) (by omega) ⟨h13, hne2⟩
      have huniv : (Finset.univ : Finset I) = {v0, v1, v2, v3} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hx := hl_cover x
        rw [List.mem_iff_getElem] at hx
        obtain ⟨idx, hidx, rfl⟩ := hx
        have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [v0, v1, v2, v3]
      have hsum_eq : ∀ i : I,
          δ v0 * cartan M i v0 + δ v1 * cartan M i v1 +
          δ v2 * cartan M i v2 + δ v3 * cartan M i v3 = 0 := by
        intro i
        have h := horth i
        rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]), Finset.sum_singleton] at h
        linarith
      have eq0 := hsum_eq v0; have eq1 := hsum_eq v1
      have eq2 := hsum_eq v2; have eq3 := hsum_eq v3
      rw [cartan_diag, cartan_eq_neg_phi_of_eq_five h01_5,
        cartan_eq_zero_of_eq_two M h02_2, cartan_eq_zero_of_eq_two M h03_2] at eq0
      rw [cartan_symm M v1 v0, cartan_eq_neg_phi_of_eq_five h01_5, cartan_diag,
        cartan_eq_neg_one_of_eq_three h12_3, cartan_eq_zero_of_eq_two M h13_2] at eq1
      rw [cartan_symm M v2 v0, cartan_eq_zero_of_eq_two M h02_2,
        cartan_symm M v2 v1, cartan_eq_neg_one_of_eq_three h12_3, cartan_diag,
        cartan_eq_neg_one_of_eq_three h23_3] at eq2
      rw [cartan_symm M v3 v0, cartan_eq_zero_of_eq_two M h03_2,
        cartan_symm M v3 v1, cartan_eq_zero_of_eq_two M h13_2,
        cartan_symm M v3 v2, cartan_eq_neg_one_of_eq_three h23_3, cartan_diag] at eq3
      have hd1 : 0 < δ v1 := hδ_pos v1
      have h4 : (8 - 3 * phi ^ 2) * δ v1 = 0 := by
        linear_combination 6 * eq1 + 3 * phi * eq0 + 4 * eq2 + 2 * eq3
      have hphi_eq : 3 * phi ^ 2 = 8 := by nlinarith
      nlinarith [phi_gt]
  rcases hleaf with ha | hb
  · exact kill_oriented a₀ b₀ hab₀ h5 ha hall_other_3
  · exact kill_oriented b₀ a₀ (adj_symm hab₀) (by rw [M.symmetric]; exact h5) hb (fun u v huv hne =>
      hall_other_3 u v huv (by rintro (h | h); exact hne (Or.inr h); exact hne (Or.inl h)))

private def countNonThree (M : CoxeterMatrix I) : List I → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if M a b = 3 then 0 else 1) + countNonThree M (b :: rest)

private lemma countNonThree_concat (M : CoxeterMatrix I) (l : List I) (hne : l ≠ []) (x : I) :
    countNonThree M (l ++ [x]) = countNonThree M l + (if M (l.getLast hne) x = 3 then 0 else 1) := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
      cases rest with
      | nil => by_cases h : M a x = 3 <;> simp [countNonThree, List.getLast_singleton, h]
      | cons b rest' =>
          have hne' : b :: rest' ≠ [] := List.cons_ne_nil _ _
          have ih' := ih hne'
          simp only [List.cons_append, countNonThree, List.getLast_cons hne'] at ih' ⊢
          omega

end Helpers

section Main

variable {I : Type} [Fintype I] {M : CoxeterMatrix I}

theorem colors (size : 3 ≤ Nat.card I) (conn : Connected M) (ps : IsPosSemidef M)
    (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M) (non : ¬ IsSimplyLaced M) :
    ∃ (d : ℕ) (f : I → Bool), (d = 2 ∨ d = 3) ∧ (∃ i j, f i ≠ f j) ∧
      ∀ i j : I, i ≠ j → M i j ≠ 2 →
        (f i = f j ∧ M i j = 3) ∨ (f i ≠ f j ∧ cartan M i j = -Real.sqrt d) := by
  have hcard : 3 ≤ Fintype.card I := by rwa [Nat.card_eq_fintype_card] at size
  by_cases h6 : ∃ i j : I, Adj M i j ∧ M i j = 6
  · obtain ⟨i, j, hij, hm6⟩ := h6
    exact six_case conn ps hcard hij hm6
  · push Not at h6
    have hall34 : ∀ i j : I, Adj M i j → M i j = 3 ∨ M i j = 4 := by
      intro i j hij
      have hge3 := edge_ge_three conn ps hcard hij
      have hle6 := no_ge_seven conn ps hcard hij.1
      have hne6 := h6 i j hij
      have hne5 : M i j ≠ 5 := fun h5 => no_five conn ps hcard sing non hij h5
      omega
    have hex4 : ∃ a b : I, Adj M a b ∧ M a b = 4 := by
      by_contra! hall
      apply non
      intro i j
      by_cases hij : i = j
      · left; subst hij; exact M.diagonal i
      · by_cases h2 : M i j = 2
        · right; left; exact h2
        · right; right
          rcases hall34 i j ⟨hij, h2⟩ with h3 | h4
          · exact h3
          · exact (hall i j ⟨hij, h2⟩ h4).elim
    obtain ⟨a₀, b₀, hab₀, h4_ab₀⟩ := hex4
    let pathOf (v : I) : List I := (exists_simple_path conn a₀ v).choose
    have hpathOf : ∀ v : I, ∃ hne : (pathOf v) ≠ [], (pathOf v).Nodup ∧
        IsPath M (pathOf v) ∧ (pathOf v).head hne = a₀ ∧ (pathOf v).getLast hne = v :=
      fun v => (exists_simple_path conn a₀ v).choose_spec
    let f : I → Bool := fun v => decide (countNonThree M (pathOf v) % 2 = 1)
    have hstep_rel : ∀ u v : I, Adj M u v →
        (M u v = 3 → f u = f v) ∧ (M u v = 4 → f u ≠ f v) := by
      intro u v huv
      obtain ⟨hne_u, hnod_u, hp_u, hh_u, hl_u⟩ := hpathOf u
      obtain ⟨hne_v, hnod_v, hp_v, hh_v, hl_v⟩ := hpathOf v
      have hrel : pathOf v = pathOf u ++ [v] ∨ pathOf u = pathOf v ++ [u] := by
        by_cases hv_in : v ∈ pathOf u
        · right
          obtain ⟨r, hvi, hlr⟩ := List.mem_iff_getElem.mp hv_in
          have hr_ne_last : r ≠ (pathOf u).length - 1 := by
            intro heq
            have hlast_eq : (pathOf u)[r]'hvi = u := by
              calc (pathOf u)[r]'hvi = (pathOf u)[(pathOf u).length - 1]'(by omega) := by congr 1
                _ = (pathOf u).getLast hne_u := (List.getLast_eq_getElem hne_u).symm
                _ = u := hl_u
            exact huv.1 (hlast_eq.symm.trans hlr)
          have hr_eq : r = (pathOf u).length - 2 := by
            by_contra hne2
            have hge2 : r + 2 ≤ (pathOf u).length - 1 := by omega
            have hadj : Adj M ((pathOf u)[r]'hvi) ((pathOf u)[(pathOf u).length - 1]'(by omega)) := by
              rw [hlr, ← List.getLast_eq_getElem hne_u, hl_u]; exact adj_symm huv
            exact path_no_chord conn ps hcard non hnod_u hp_u hge2 (by omega) hadj
          let pref := (pathOf u).take (r + 1)
          have hpref_ne : pref ≠ [] := by
            intro h0
            have := congrArg List.length h0
            simp [pref, Nat.min_eq_left (by omega : r + 1 ≤ (pathOf u).length)] at this
          have hpref_eq_v : pref = pathOf v := by
            refine unique_simple_path conn ps hcard non hpref_ne hne_v hnod_u.take hnod_v
              (isPath_take hp_u (r + 1)) hp_v ?_ ?_
            · rw [List.head_eq_getElem, List.getElem_take, ← List.head_eq_getElem hne_u, hh_u, hh_v]
            · rw [List.getLast_eq_getElem]
              have hlen : pref.length = r + 1 := List.length_take_of_le (by omega)
              simp only [pref, hlen, Nat.add_sub_cancel, List.getElem_take, hlr, hl_v]
          have hlen_u : (pathOf u).length = r + 2 := by omega
          have hpref_len : pref.length = r + 1 := List.length_take_of_le (by omega)
          have hrecon : pathOf u = pref ++ [u] := by
            refine List.ext_getElem (by simp [hpref_len, hlen_u]) ?_
            intro idx hidx1 hidx2
            by_cases hlt : idx < r + 1
            · rw [List.getElem_append_left (by omega : idx < pref.length)]
              simp [pref, List.getElem_take]
            · have hidx_eq : idx = r + 1 := by omega
              subst hidx_eq
              rw [List.getElem_append_right (by omega)]
              simp only [hpref_len, Nat.sub_self, List.getElem_singleton]
              calc (pathOf u)[r + 1]'hidx1 = (pathOf u)[(pathOf u).length - 1]'(by omega) := by
                    congr 1; omega
                _ = (pathOf u).getLast hne_u := (List.getLast_eq_getElem hne_u).symm
                _ = u := hl_u
          rw [hrecon, hpref_eq_v]
        · left
          have hne_ext : pathOf u ++ [v] ≠ [] :=
            List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
          have hnod_ext : (pathOf u ++ [v]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnod_u, List.nodup_singleton v, fun x hx y hy heq => by
              simp only [List.mem_singleton] at hy; subst hy; exact hv_in (heq ▸ hx)⟩
          have hp_ext : IsPath M (pathOf u ++ [v]) :=
            isPath_concat hp_u hne_u (by rw [hl_u]; exact huv)
          exact unique_simple_path conn ps hcard non hne_v hne_ext hnod_v hnod_ext hp_v hp_ext
            (by rw [List.head_append_of_ne_nil hne_u, hh_u, hh_v])
            (by simp [hl_v])
      constructor
      · intro h3
        rcases hrel with hv_eq | hu_eq
        · have hc := countNonThree_concat M (pathOf u) hne_u v
          rw [← hv_eq, hl_u, if_pos h3, Nat.add_zero] at hc
          simp [f, hc]
        · have hc := countNonThree_concat M (pathOf v) hne_v u
          rw [← hu_eq, hl_v, M.symmetric, if_pos h3, Nat.add_zero] at hc
          simp [f, hc]
      · intro h4
        have hne3 : M u v ≠ 3 := by omega
        rcases hrel with hv_eq | hu_eq
        · have hc := countNonThree_concat M (pathOf u) hne_u v
          rw [← hv_eq, hl_u, if_neg hne3] at hc
          simp only [f, hc, ne_eq, decide_eq_decide]; omega
        · have hc := countNonThree_concat M (pathOf v) hne_v u
          rw [← hu_eq, hl_v, M.symmetric, if_neg hne3] at hc
          simp only [f, hc, ne_eq, decide_eq_decide]; omega
    refine ⟨2, f, Or.inl rfl, ⟨a₀, b₀, (hstep_rel a₀ b₀ hab₀).2 h4_ab₀⟩, ?_⟩
    intro i j hij hne2
    rcases hall34 i j ⟨hij, hne2⟩ with h3 | h4
    · left; exact ⟨(hstep_rel i j ⟨hij, hne2⟩).1 h3, h3⟩
    · right
      refine ⟨(hstep_rel i j ⟨hij, hne2⟩).2 h4, ?_⟩
      rw [Nat.cast_ofNat]
      exact cartan_eq_neg_sqrt_two_of_eq_four h4

end Main

end Ind228

end

/-! ### Stable -/

open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228
variable {I J K : Type} {E : CoxeterMatrix J} {M : CoxeterMatrix I}

def Acts (X : Biclosed E) (r : V J →ₗ[ℝ] V J) : Prop :=
  (∀ a ∈ SignedSet (M := E) X, r a ∈ SignedSet (M := E) X) ∧ ∀ z ∈ radical E, r z = z

theorem pol_action {r : V J →ₗ[ℝ] V J} (x : Biclosed E) {u z : V J}
    (m : z ∈ radical E) (h : Acts x r) (p : HasPosPol (M := E) x z u) :
    HasPosPol (M := E) x z (r u) := by
  obtain ⟨i,v,j,k,a,e⟩ := p
  exact ⟨h.1 _ i,_,h.1 v j,k,a,by rw [← map_add,e,map_smul,h.2 _ m]⟩

theorem stable_split [Fintype J] (cn : Connected E) (ps : IsPosSemidef E)
    (sl : IsSimplyLaced E) (x : Biclosed E)
    (F : Set (V J)) (ne : F.Nonempty) (sub : F ⊆ SignedSet (M := E) x)
    (opp : ∀ a ∈ F, Opp F a) :
    ∃ C : Set (V J), (F ∩ C).Nonempty ∧ (F \ C).Nonempty ∧
      (∀ a ∈ F, ∀ b ∈ F, cartanForm E a b ≠ 0 → (a ∈ C ↔ b ∈ C)) ∧
      ∀ a ∈ F, ∀ r, Acts x r → (a ∈ C ↔ r a ∈ C) := by
  have inv : ∀ a ∈ F, ∃ v ∈ SignedSet (M := E) x, a+v ∈ radical E ∧ a+v ≠ 0 := by
    intro a m
    obtain ⟨l,h,e⟩ := opp a m
    exact exists_proj_inv_of_list sl ps x a l (sub m) (fun b p => sub (h b p))
      (by rw [e]; exact radical_zero)
  obtain ⟨a,m⟩ := ne
  obtain ⟨v,_,h,n⟩ := inv a m
  obtain ⟨z,g,_,f⟩ := exists_pos_rad_generator cn ps ⟨_,n,h⟩
  have nz : z ≠ 0 := by
    obtain ⟨w,e⟩ := f _ h
    intro eq
    rw [eq,smul_zero] at e
    exact n e
  let C := {b | HasPosPol (M := E) x z b}
  have neg : ∀ b ∈ F, b ∉ C → HasNegPol (M := E) x z b := by
    intro b u i
    obtain ⟨y,j,p,q⟩ := inv _ u
    obtain ⟨k,e⟩ := f _ p
    have d : k ≠ 0 := by intro d; rw [d,zero_smul] at e; exact q e
    exact ⟨sub u,y,j,k,(lt_or_gt_of_ne d).resolve_right (fun k' => i ⟨sub u,y,j,k,k',e⟩),e⟩
  obtain ⟨l,h',e⟩ := opp a m
  have li : ∀ b ∈ a :: l, b ∈ F := by
    intro b i
    exact (List.mem_cons.mp i).elim (fun j => j.symm ▸ m) (h' b)
  have eql : (a :: l).sum = (0 : ℝ) • z := by rw [List.sum_cons,e,zero_smul]
  refine ⟨C,?_,?_,?_,?_⟩
  · by_contra nf
    exact no_neg_pol_sum_nonneg_rad sl ps x g nz f _ (List.cons_ne_nil _ _)
      (fun b i => neg b (li b i) (fun d => nf ⟨b,li b i,d⟩)) le_rfl eql
  · by_contra nf
    exact no_pos_pol_sum_nonpos_rad sl ps x g nz f _ (List.cons_ne_nil _ _)
      (fun b i => by_contra fun d => nf ⟨b,li b i,d⟩) le_rfl eql
  · intro b i c j o
    exact ⟨fun p => by_contra fun q => o (cartanForm_eq_zero_of_opp_pol sl ps x g f p (neg c j q)),
      fun q => by_contra fun p => o ((cartanForm_symm E b c).trans
        (cartanForm_eq_zero_of_opp_pol sl ps x g f q (neg b i p)))⟩
  intro b i r p
  refine ⟨pol_action x g p,?_⟩
  intro h'
  by_contra d
  obtain ⟨_,y,j,k,v,e⟩ := neg b i d
  obtain ⟨a',t,u,s,l,q⟩ := h'
  exact polarity_unique (M := E) x a' u (p.1 _ j) l v q
    (by rw [← map_add,e,map_smul,p.2 _ g])

end Folding228

end

/-! ### Mass -/

open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228
variable {J K : Type} [Fintype K] {E : CoxeterMatrix J}

def bundle (E : CoxeterMatrix J) (a : V J) : Lin J where
  toFun := cartanForm E a
  map_add' := cartanForm_add_right E a
  map_smul' := fun c x => cartanForm_smul_right E c a x

def mass (r : K → V J →ₗ[ℝ] V J) (a : V J) : V J := ∑ k, r k a

def packs (r : K → V J →ₗ[ℝ] V J) (a b c : V J) : Set (V J) :=
  Set.range (fun k => r k a) ∪ Set.range (fun k => r k b) ∪ Set.range (fun k => r k c)

theorem puncture {C F : Set (V J)} {r : K → V J →ₗ[ℝ] V J}
    {a b c : V J} {s t u : ℝ} (p : 0 < s) (i : a ∈ F)
    (n : cartanForm E a (mass r a) ≠ 0)
    (eq : s • mass r a + t • mass r b + u • mass r c = 0)
    (rule : ∀ x ∈ F, ∀ y ∈ F, cartanForm E x y ≠ 0 → (x ∈ C ↔ y ∈ C))
    (mb : ∀ k, r k b ∈ F) (mc : ∀ k, r k c ∈ F)
    (lb : ∀ k, r k b ∈ C ↔ b ∈ C) (lc : ∀ k, r k c ∈ C ↔ c ∈ C) :
    (a ∈ C ↔ b ∈ C) ∨ (a ∈ C ↔ c ∈ C) := by
  by_contra y
  have h := not_or.mp y
  have vanish (d : V J) (m : ∀ k, r k d ∈ F) (l : ∀ k, r k d ∈ C ↔ d ∈ C)
      (z : ¬ (a ∈ C ↔ d ∈ C)) : bundle E a (mass r d) = 0 := by
    rw [mass,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    exact by_contra fun y => z ((rule _ i _ (m k) y).trans (l k))
  have g := congrArg (bundle E a) eq
  rw [map_add,map_add,map_smul,map_smul,map_smul,vanish _ mb lb h.1,vanish _ mc lc h.2,
    smul_zero,smul_zero,add_zero,add_zero,map_zero,smul_eq_mul] at g
  exact n ((mul_eq_zero.mp g).resolve_left p.ne')

theorem covered {r : K → V J →ₗ[ℝ] V J} {a b c : V J} {s t u : ℝ}
    (p : 0 < s) (q : 0 < t) (v : 0 < u)
    (eq : s • mass r a + t • mass r b + u • mass r c = 0) :
    ¬ WeakCut (packs r a b c) := by
  rintro ⟨l,h,x,m,n⟩
  have sum (d : V J) (g : ∀ k, r k d ∈ packs r a b c) :
      0 ≤ l (mass r d) ∧ (l (mass r d) = 0 → ∀ k, l (r k d) = 0) := by
    rw [mass,map_sum]
    have f : ∀ k ∈ Finset.univ, 0 ≤ l (r k d) := fun k _ => h _ (g k)
    exact ⟨Finset.sum_nonneg f,fun e k =>
      (Finset.sum_eq_zero_iff_of_nonneg f).mp e k (Finset.mem_univ _)⟩
  obtain ⟨la,ha⟩ := sum a (fun k => .inl (.inl ⟨k,rfl⟩))
  obtain ⟨lb,hb⟩ := sum b (fun k => .inl (.inr ⟨k,rfl⟩))
  obtain ⟨lc,hc⟩ := sum c (fun k => .inr ⟨k,rfl⟩)
  have f := congrArg l eq
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at f
  have r₁ := mul_nonneg p.le la
  have r₂ := mul_nonneg q.le lb
  have r₃ := mul_nonneg v.le lc
  have z₁ := ha ((mul_eq_zero.mp (show s * l (mass r a) = 0 by linarith)).resolve_left p.ne')
  have z₂ := hb ((mul_eq_zero.mp (show t * l (mass r b) = 0 by linarith)).resolve_left q.ne')
  have z₃ := hc ((mul_eq_zero.mp (show u * l (mass r c) = 0 by linarith)).resolve_left v.ne')
  rcases m with ((⟨k,rfl⟩|⟨k,rfl⟩)|⟨k,rfl⟩)
  · exact n.ne' (z₁ k)
  · exact n.ne' (z₂ k)
  exact n.ne' (z₃ k)

end Folding228

end

/-! ### Triangle -/

open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228
variable {J K : Type} [Fintype K] [Fintype J] {E : CoxeterMatrix J}

theorem no_triangle (cn : Connected E) (ps : IsPosSemidef E)
    (sl : IsSimplyLaced E) {X : Biclosed E}
    {r : K → V J →ₗ[ℝ] V J} (id : ∃ k, ∀ v, r k v = v) (ac : ∀ k, Acts X (r k))
    {a b c : V J} (ma : a ∈ SignedSet (M := E) X)
    (mb : b ∈ SignedSet (M := E) X) (mc : c ∈ SignedSet (M := E) X)
    (na : cartanForm E a (mass r a) ≠ 0) (nb : cartanForm E b (mass r b) ≠ 0)
    (nc : cartanForm E c (mass r c) ≠ 0) {s t u : ℝ} (p : 0 < s) (q : 0 < t) (v : 0 < u)
    (eq : s • mass r a + t • mass r b + u • mass r c = 0) : False := by
  let F := packs r a b c
  have f : F.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  have sub : F ⊆ SignedSet (M := E) X := by
    rintro _ ((⟨k,rfl⟩|⟨k,rfl⟩)|⟨k,rfl⟩)
    · exact (ac k).1 a ma
    · exact (ac k).1 b mb
    exact (ac k).1 c mc
  have z : ∀ x ∈ F, Whole x := by
    intro x h i
    rcases signedSet_subset_signedRoots (M := E) X (sub h) with e|e
    · exact positiveRoots_int_coords sl e i
    obtain ⟨k,hk⟩ := positiveRoots_int_coords sl e i
    rw [Finsupp.neg_apply] at hk
    exact ⟨-k,by rw [Int.cast_neg,← hk,neg_neg]⟩
  have opp := (integral_alternative f z).resolve_left (covered p q v eq)
  have xa : ∀ k, r k a ∈ F := fun k => .inl (.inl ⟨k,rfl⟩)
  have xb : ∀ k, r k b ∈ F := fun k => .inl (.inr ⟨k,rfl⟩)
  have xc : ∀ k, r k c ∈ F := fun k => .inr ⟨k,rfl⟩
  obtain ⟨k,h⟩ := id
  have ia : a ∈ F := h a ▸ xa k
  have ib : b ∈ F := h b ▸ xb k
  have ic : c ∈ F := h c ▸ xc k
  obtain ⟨C,⟨x,m,n⟩,⟨y,i,j⟩,rule,g⟩ := stable_split cn ps sl X F ⟨a,ia⟩ sub opp
  have equiv (a : V J) (e : a ∈ F) (l : K) := (g _ e _ (ac l)).symm
  have l := equiv a ia
  have t' := equiv b ib
  have w := equiv c ic
  have e1 := puncture p ia na eq rule xb xc t' w
  have e2 := puncture (t := s) (u := u) q ib nb
    (by rw [add_comm (t • _),eq]) rule xa xc l w
  have e3 := puncture (t := s) (u := t) v ic nc (by rw [← eq]; module) rule xa xb l t'
  have all : ∀ y ∈ F, y ∈ C ↔ a ∈ C := by
    rintro _ ((⟨o,rfl⟩|⟨o,rfl⟩)|⟨o,rfl⟩)
    · exact l o
    · exact (t' o).trans (by tauto)
    exact (w o).trans (by tauto)
  exact j ((all y i).mpr ((all x m).mp n))

end Folding228

end

/-! ### Cover -/

open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228
variable {I J : Type} {E : CoxeterMatrix J} {M : CoxeterMatrix I}

def Over (P : V J →ₗ[ℝ] V I) (a : V I) (x : V J) : Prop :=
  ∃ t : ℝ, 0 < t ∧ P x = t • a

structure Cover (K : Type) [Fintype K] (M : CoxeterMatrix I) (E : CoxeterMatrix J) where
  conn : Connected E
  ps : IsPosSemidef E
  sl : IsSimplyLaced E
  P : V J →ₗ[ℝ] V I
  L : V I →ₗ[ℝ] V J
  r : K → V J →ₗ[ℝ] V J
  root : ∀ x ∈ positiveRoots E, ∃ a ∈ positiveRoots M, Over P a x
  sur : ∀ a ∈ positiveRoots M, ∃ x ∈ positiveRoots E, Over P a x
  id : ∃ k, ∀ x, r k x = x
  inv : ∀ k, ∃ l, ∀ x, r l (r k x) = x
  pos : ∀ k, ∀ x ∈ positiveRoots E, r k x ∈ positiveRoots E
  fix : ∀ k, ∀ x, P (r k x) = P x
  rad : ∀ k, ∀ x ∈ radical E, r k x = x
  sum : ∀ x, mass r x = L (P x)
  norm : ∀ x ∈ positiveRoots E, cartanForm E x (mass r x) ≠ 0

namespace Cover

variable {K : Type} [Fintype K] (c : Cover K M E)
  {a b : V I} {x y : V J} {U : Set (V I)}

def pull (U : Set (V I)) := {x ∈ positiveRoots E | ∃ a ∈ U, Over c.P a x}

theorem unique (ma : a ∈ positiveRoots M) (mb : b ∈ positiveRoots M)
    (u : Over c.P a x) (v : Over c.P b x) : a = b := by
  obtain ⟨s,p,i⟩ := u
  obtain ⟨t,q,j⟩ := v
  exact (rooted_red M).2 a ma b mb _ (mul_pos (inv_pos.mpr p) q)
    (by rw [← smul_smul,← j,i,inv_smul_smul₀ p.ne'])

theorem pull_closed (g : ClosedInRoots (positiveRoots M) U) :
    ClosedInRoots (positiveRoots E) (c.pull U) := by
  rintro x y ⟨_,a,ma,m,p,h⟩ ⟨_,b,mb,n,q,l⟩ s t i j z
  obtain ⟨d,k,u,r,e⟩ := c.root _ z
  have eq : (u⁻¹*(s*m)) • a + (u⁻¹*(t*n)) • b = d := by
    rw [map_add,map_smul,map_smul,h,l,smul_smul,smul_smul] at e
    rw [← smul_smul u⁻¹ (s*m),← smul_smul u⁻¹ (t*n),← smul_add,e,inv_smul_smul₀ r.ne']
  refine ⟨z,d,?_,u,r,e⟩
  exact eq ▸ g a b ma mb _ _ (by positivity) (by positivity) (eq.symm ▸ k)

theorem pull_diff (sub : U ⊆ positiveRoots M) :
    c.pull (positiveRoots M \ U) = positiveRoots E \ c.pull U := by
  ext x
  constructor
  · rintro ⟨h,a,⟨ma,n⟩,u⟩
    refine ⟨h,?_⟩
    rintro ⟨_,b,m,v⟩
    exact n ((c.unique ma (sub m) u v).symm ▸ m)
  rintro ⟨h,n⟩
  obtain ⟨a,m,u⟩ := c.root x h
  exact ⟨h,a,⟨m,fun b => n ⟨h,a,b,u⟩⟩,u⟩

def up (x : Biclosed M) : Biclosed E :=
  ⟨c.pull x.val,fun _ m => m.1,c.pull_closed x.2.2.1,by
    rw [← c.pull_diff x.2.1]
    exact c.pull_closed x.2.2.2⟩

theorem over_iff {X : Biclosed M} (i : x ∈ positiveRoots E) (l : a ∈ positiveRoots M)
    (e : Over c.P a x) : x ∈ (c.up X).val ↔ a ∈ X.val := by
  constructor
  · rintro ⟨_,b,m,h⟩
    exact (c.unique l (X.2.1 m) e h).symm ▸ m
  exact fun m => ⟨i,a,m,e⟩

end Cover

end Folding228

end

/-! ### Fixed -/

open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228
variable {I J K : Type} [Fintype K] {E : CoxeterMatrix J} {M : CoxeterMatrix I}

namespace Cover
variable (c : Cover K M E) {X : Biclosed E}

def Invariant (X : Biclosed E) := ∀ k, ∀ x ∈ X.val, c.r k x ∈ X.val

def opposite (X : Biclosed E) : Biclosed E :=
  ⟨positiveRoots E \ X.val,Set.sdiff_subset,X.2.2.2,
    by rw [Set.sdiff_sdiff_cancel_left X.2.1]; exact X.2.2.1⟩

theorem inv_opp (g : c.Invariant X) : c.Invariant (opposite X) := by
  intro k x m
  obtain ⟨l,e⟩ := c.inv k
  exact ⟨c.pos _ _ m.1,fun i => m.2 (e x ▸ g l _ i)⟩

theorem acts (g : c.Invariant X) (k : K) : Acts X (c.r k) := by
  refine ⟨?_,c.rad k⟩
  rintro a (i|i)
  · exact .inl (g k _ i)
  right
  rw [← map_neg]
  exact c.inv_opp g k (-a) i

theorem fixed {S : Set (Biclosed M)} (g : IsLUB (c.up '' S) X) : c.Invariant X := by
  intro k
  let L := {x ∈ positiveRoots E | c.r k x ∈ X.val}
  have good : GoodSet (positiveRoots E) L := by
    refine ⟨fun _ h => h.1,?_,?_⟩
    · intro a b ha hb s t p q m
      refine ⟨m,?_⟩
      rw [map_add,map_smul,map_smul]
      exact X.2.2.1 _ _ ha.2 hb.2 s t p q (by
        rw [← map_smul,← map_smul,← map_add]
        exact c.pos k _ m)
    rintro a b ⟨ha,i⟩ ⟨hb,j⟩ s t p q m
    refine ⟨m,fun y => ?_⟩
    have e := y.2
    rw [map_add,map_smul,map_smul] at e
    exact (X.2.2.2 _ _ ⟨c.pos k _ ha,fun h => i ⟨ha,h⟩⟩
      ⟨c.pos k _ hb,fun h => j ⟨hb,h⟩⟩ s t p q (by
        rw [← map_smul,← map_smul,← map_add]
        exact c.pos k _ m)).2 e
  have t : X ≤ (⟨L,good⟩ : Biclosed E) := by
    apply g.2
    rintro _ ⟨y,h,rfl⟩ a ⟨m,b,j,d,o,e⟩
    exact ⟨m,g.1 (show c.up y ∈ c.up '' S from ⟨y,h,rfl⟩)
      ⟨c.pos k _ m,b,j,d,o,(c.fix k a).trans e⟩⟩
  exact fun _ m => (t m).2

theorem together [Fintype J] (g : c.Invariant X)
    {a b : V I} {x y z : V J} (i : x ∈ X.val) (j : y ∈ X.val) (m : z ∈ positiveRoots E)
    (u : Over c.P a x) (v : Over c.P b y)
    {s t : ℝ} (p : 0 < s) (q : 0 < t) (l : Over c.P (s • a+t • b) z) : z ∈ X.val := by
  by_contra n
  have d : -z ∈ SignedSet (M := E) X := .inr (by rw [neg_neg]; exact ⟨m,n⟩)
  have f : cartanForm E (-z) (mass c.r (-z)) ≠ 0 := by
    rw [c.sum,map_neg,map_neg,cartanForm_neg_left,cartanForm_neg_right,neg_neg,← c.sum]
    exact c.norm _ m
  obtain ⟨k,h,r⟩ := u
  obtain ⟨b',b0,e⟩ := v
  obtain ⟨z',z0,a'⟩ := l
  apply no_triangle c.conn c.ps c.sl c.id (c.acts g) (.inl i) (.inl j) d
    (c.norm _ (X.2.1 i)) (c.norm _ (X.2.1 j)) f
    (div_pos p h) (div_pos q b0) (inv_pos.mpr z0)
  rw [c.sum,c.sum,c.sum,← map_smul c.L,← map_smul c.L,← map_add c.L,← map_smul c.L,← map_add c.L]
  rw [r,e,map_neg,a',smul_smul,smul_smul,div_mul_cancel₀ _ h.ne',
    div_mul_cancel₀ _ b0.ne',smul_neg,inv_smul_smul₀ z0.ne',add_neg_cancel,map_zero]

end Cover

end Folding228

end

/-! ### Transfer -/

open OMA.S_arxiv_2502_05875 Windows227 Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228
variable {I J K : Type} [Fintype K] [Fintype J] {E : CoxeterMatrix J} {M : CoxeterMatrix I}

namespace Cover
variable (c : Cover K M E) {X : Biclosed E}

def push (X : Biclosed E) :=
  {a ∈ positiveRoots M | ∃ z ∈ X.val, Over c.P a z}

theorem pushed (g : c.Invariant X) : GoodSet (positiveRoots M) (c.push X) := by
  have sub : c.push X ⊆ positiveRoots M := fun _ h => h.1
  refine ⟨sub,strict_closed (rooted_red M) sub ?_,strict_closed (rooted_red M) Set.sdiff_subset ?_⟩
  · rintro a b ⟨_,x,i,e⟩ ⟨_,y,j,f⟩ s t p q m
    obtain ⟨z,k,h⟩ := c.sur _ m
    exact ⟨m,z,c.together g i j k e f p q h,h⟩
  rintro a b ⟨ma,u⟩ ⟨mb,v⟩ s t p q m
  obtain ⟨x,i,e⟩ := c.sur a ma
  obtain ⟨y,j,f⟩ := c.sur b mb
  have l : x ∈ (opposite X).val := ⟨i,fun n => u ⟨ma,x,n,e⟩⟩
  have r : y ∈ (opposite X).val := ⟨j,fun n => v ⟨mb,y,n,f⟩⟩
  refine ⟨m,?_⟩
  rintro ⟨_,z,k,h⟩
  exact (c.together (c.inv_opp g) l r (X.2.1 k) e f p q h).2 k

include c in
theorem transfer : ExactJoins (positiveRoots M) := by
  intro S
  obtain ⟨z,r,h⟩ := exact_join c.conn c.ps c.sl (c.up '' S)
  let u : Biclosed M := ⟨c.push z,c.pushed (c.fixed r)⟩
  have g : ∀ W, ClosedInRoots (positiveRoots M) W →
      (∀ y ∈ S, y.val ⊆ W) → u.val ⊆ W := by
    intro W d v
    let T := W ∩ positiveRoots M
    have cl : ClosedInRoots (positiveRoots M) T :=
      fun _ _ i j _ _ p q m => ⟨d _ _ i.1 j.1 _ _ p q m,m⟩
    have a : z.val ⊆ c.pull T := by
      apply h _ (c.pull_closed cl)
      rintro _ ⟨y,j,rfl⟩ b ⟨m,x,k,e⟩
      exact ⟨m,x,⟨v y j k,y.2.1 k⟩,e⟩
    rintro x ⟨m,b,k,e⟩
    obtain ⟨_,y,i',j'⟩ := a k
    exact (c.unique m i'.2 e j').symm ▸ i'.1
  refine ⟨u,⟨?_,fun y n => g _ y.2.2.1 n⟩,g⟩
  intro y m a i
  obtain ⟨x,v,l⟩ := c.sur _ (y.2.1 i)
  exact ⟨y.2.1 i,x,r.1 (show c.up y ∈ c.up '' S from ⟨_,m,rfl⟩) ⟨v,a,i,l⟩,l⟩

end Cover

end Folding228

end

/-! ### Nodes -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227
variable {I K : Type} [Zero K] {M : CoxeterMatrix I} {f : I → Bool}

structure Profile (M : CoxeterMatrix I) (d : ℕ) (f : I → Bool) : Prop where
  size : d = 2 ∨ d = 3
  both : ∃ i j, f i ≠ f j
  edge : ∀ i j : I, i ≠ j → M i j ≠ 2 →
    (f i = f j ∧ M i j = 3) ∨ (f i ≠ f j ∧ cartan M i j = -Real.sqrt d)

theorem Profile.reverse {d : ℕ} (p : Profile M d f) : Profile M d (fun i => !(f i)) := by
  obtain ⟨i,j,h⟩ := p.both
  exact ⟨p.size,⟨i,j,by simpa⟩,fun i j a b => by simpa using p.edge i j a b⟩

def Nodes (f : I → Bool) (K : Type) [Zero K] :=
  {p : I × K // f p.1 = true ∨ p.2 = 0}

namespace Nodes

instance [Fintype I] [Fintype K] : Fintype (Nodes f K) := by
  unfold Nodes
  infer_instance

abbrev row (x : Nodes f K) := x.val.1
abbrev col (x : Nodes f K) := x.val.2

theorem ext {x y : Nodes f K} (h : x.row = y.row) (l : x.col = y.col) : x = y :=
  Subtype.ext (Prod.ext h l)

theorem alone (x : Nodes f K) (h : f x.row ≠ true) : x.col = 0 :=
  x.property.resolve_left h

def atCopy (f : I → Bool) (i : I) (k : K) : Nodes f K :=
  ⟨(i,if f i then k else 0),by simp; grind⟩

@[simp] theorem row_copy (i : I) (k : K) : (atCopy f i k).row = i := rfl
@[simp] theorem col_copy (i : I) (k : K) : (atCopy f i k).col = if f i then k else 0 := rfl

@[simp] theorem at_self (x : Nodes f K) : atCopy f x.row x.col = x := by
  refine ext ?_ ?_
  · rfl
  by_cases n : f x.row = true
  · simp [n]
  rw [col_copy,if_neg n,x.alone n]

def link (M : CoxeterMatrix I) (x y : Nodes f K) :=
  x.row ≠ y.row ∧ M x.row y.row ≠ 2 ∧ (f x.row ≠ f y.row ∨ x.col = y.col)

def entry (M : CoxeterMatrix I) (x y : Nodes f K) : ℕ :=
  if x = y then 1 else if link M x y then 3 else 2

def graph (M : CoxeterMatrix I) (f : I → Bool) (K : Type) [Zero K] :
    CoxeterMatrix (Nodes f K) where
  M := Matrix.of (entry M)
  isSymm := by
    ext x y
    change entry M y x = entry M x y
    have e : link M y x ↔ link M x y := by unfold link; rw [M.symmetric y.row x.row]; grind
    simp [entry,e,eq_comm]
  diagonal := fun x => by change entry M x x = 1; simp [entry]
  off_diagonal := by
    intro x y n
    change entry M x y ≠ 1
    unfold entry
    rw [if_neg n]
    split <;> decide

theorem simply (M : CoxeterMatrix I) (f : I → Bool) (K : Type) [Zero K] :
    IsSimplyLaced (graph M f K) := by
  intro x y
  change entry M x y = 1 ∨ entry M x y = 2 ∨ entry M x y = 3
  unfold entry
  split_ifs <;> simp

theorem lifted (f : I → Bool) (k : K) {i j : I} (h : M i j ≠ 2) :
    graph M f K (atCopy f i k) (atCopy f j k) ≠ 2 := by
  change entry M _ _ ≠ 2
  by_cases e : i = j
  · simp [entry,e]
  have z : link M (atCopy f i k) (atCopy f j k) := by
    refine ⟨e,h,?_⟩
    by_cases q : f i = f j
    · right; simp [q]
    exact .inl q
  simp [entry,z,show atCopy f i k ≠ atCopy f j k from fun l => e (congrArg row l)]

theorem connected (cn : Connected M) {d : ℕ} (p : Profile M d f) :
    Connected (graph M f K) := by
  obtain ⟨t,h⟩ : ∃ t, f t ≠ true := by
    by_contra! h
    obtain ⟨i,j,k⟩ := p.both
    exact k ((h i).trans (h j).symm)
  intro x y
  have move : ∀ i j k, ReflTransGen (fun u v => graph M f K u v ≠ 2)
      (atCopy f i k) (atCopy f j k) := by
    intro i j k
    induction cn i j with
    | refl => exact .refl
    | tail _ n ih => exact ih.tail (lifted f k n)
  have e : atCopy f t x.col = atCopy f t y.col := ext rfl (by simp [h])
  have u := move x.row t x.col
  have v := move t y.row y.col
  rw [at_self,e] at u
  rw [at_self] at v
  exact u.trans v

end Nodes

end Folding228

end

/-! ### Motion -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] {M : CoxeterMatrix I} {f : I → Bool}

def shift (k : K) (x : Nodes f K) := atCopy f x.row (x.col+k)

@[simp] theorem row_shift (k : K) (x : Nodes f K) : (shift k x).row = x.row := rfl
@[simp] theorem shift_zero (x : Nodes f K) : shift 0 x = x := by simp [shift]

@[simp] theorem shift_inv (k : K) (x : Nodes f K) : shift (-k) (shift k x) = x := by
  refine ext ?_ ?_
  · rfl
  by_cases n : f x.row = true
  · simp [shift,n]
  simp [shift,n,x.alone n]

theorem shift_inj (k : K) : Function.Injective (shift (f := f) k) :=
  Function.LeftInverse.injective (shift_inv k)

theorem shift_link (k : K) (x y : Nodes f K) :
    link M (shift k x) (shift k y) ↔ link M x y := by
  unfold link
  by_cases h : f x.row = f y.row
  · by_cases g : f y.row = true
    · simp [shift,h,g]
    have n : f x.row ≠ true := h ▸ g
    simp [shift,h,g,x.alone n,y.alone g]
  simp [shift,h]

theorem shift_graph (k : K) (x y : Nodes f K) :
    graph M f K (shift k x) (shift k y) = graph M f K x y := by
  change entry M _ _ = entry M _ _
  simp [entry,shift_link,(shift_inj k).eq_iff]

def rot (f : I → Bool) (k : K) : V (Nodes f K) →ₗ[ℝ] V (Nodes f K) :=
  Finsupp.lmapDomain ℝ ℝ (shift k)

@[simp] theorem rot_apply (k : K) (v : V (Nodes f K)) (x : Nodes f K) :
    rot f k v (shift k x) = v x := Finsupp.mapDomain_apply (shift_inj k) v x

@[simp] theorem rot_simple (k : K) (x : Nodes f K) :
    rot f k (simpleRoot x) = simpleRoot (shift k x) := by
  rw [simpleRoot_eq_single,simpleRoot_eq_single]
  exact Finsupp.mapDomain_single

@[simp] theorem rot_zero (v : V (Nodes f K)) : rot f 0 v = v := by
  ext x
  simpa only [shift_zero] using rot_apply 0 v x

theorem rot_inv (k : K) (v : V (Nodes f K)) : rot f (-k) (rot f k v) = v := by
  ext x
  simpa only [shift_inv,rot_apply] using rot_apply (-k) (rot f k v) (shift k x)

theorem vector_induct {A : Type} (x : V A) {p : V A → Prop}
    (z : p 0) (a : ∀ x y, p x → p y → p (x+y)) (s : ∀ (i : A) (c : ℝ), p (c • simpleRoot i)) : p x := by
  refine Finsupp.induction_linear x z a ?_
  intro i c
  simpa [simpleRoot_eq_single,Finsupp.smul_single'] using s i c

theorem bilinear_simple {A : Type} (E : CoxeterMatrix A) (i j : A) :
    cartanForm E (simpleRoot i) (simpleRoot j) = cartan E i j := by
  rw [cartanForm_simpleRoot_left,simpleRoot_eq_single,
    Finsupp.sum_single_index (zero_mul _),one_mul]
  exact cartan_symm E j i

theorem rot_isometry (M : CoxeterMatrix I) (k : K) (u v : V (Nodes f K)) :
    cartanForm (graph M f K) (rot f k u) (rot f k v) = cartanForm (graph M f K) u v := by
  induction u using vector_induct with
  | z => simp [cartanForm_zero_left]
  | a x y i j => rw [map_add,cartanForm_add_left,cartanForm_add_left,i,j]
  | s i c =>
    rw [map_smul,rot_simple,cartanForm_smul_left,cartanForm_smul_left]
    congr 1
    induction v using vector_induct with
    | z => simp [cartanForm_zero_right]
    | a x y i j => rw [map_add,cartanForm_add_right,cartanForm_add_right,i,j]
    | s j b =>
      rw [map_smul,rot_simple,cartanForm_smul_right,cartanForm_smul_right,
        bilinear_simple,bilinear_simple]
      simp only [cartan,shift_graph]

theorem rot_step (M : CoxeterMatrix I) (k : K) (v : V (Nodes f K)) (x : Nodes f K) :
    rot f k (reflect (graph M f K) v x) =
      reflect (graph M f K) (rot f k v) (shift k x) := by
  rw [reflect_eq_sub_cartanForm,reflect_eq_sub_cartanForm,map_sub,map_smul,rot_simple]
  congr 2
  simpa only [rot_simple] using (rot_isometry M k (simpleRoot x) v).symm

theorem rot_pos (k : K) (v : V (Nodes f K)) (h : v ∈ positiveRoots (graph M f K)) :
    rot f k v ∈ positiveRoots (graph M f K) := by
  refine ⟨?_,?_⟩
  · intro j
    have e : shift k (shift (-k) j) = j := by simpa using shift_inv (-k) j
    exact e ▸ (show 0 ≤ rot f k v (shift k (shift (-k) j)) by rw [rot_apply]; exact h.1 _)
  obtain ⟨i,l,e⟩ := h.2
  refine ⟨shift k i,l.map (shift k),?_⟩
  have move (d : V (Nodes f K)) :
      (l.map (shift k)).foldl (reflect (graph M f K)) (rot f k d) =
      rot f k (l.foldl (reflect (graph M f K)) d) := by
    clear e
    induction l generalizing d with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons,List.foldl_cons,← rot_step,ih]
  rw [← rot_simple,move,e]

theorem single_row {d : ℕ} (p : Profile M d f) : ∃ t, f t ≠ true := by
  by_contra! h
  obtain ⟨i,j,k⟩ := p.both
  exact k ((h i).trans (h j).symm)

theorem rot_fixed [Fintype I] [Fintype K] {d : ℕ} (p : Profile M d f) (cn : Connected M)
    (ps : IsPosSemidef (graph M f K)) (k : K)
    (v : V (Nodes f K)) (m : v ∈ radical (graph M f K)) :
    rot f k v = v := by
  have n : rot f k v ∈ radical (graph M f K) := (rot_isometry M k v v).trans m
  have l := radical_sub ps n m
  obtain ⟨i,j⟩ := single_row p
  let x := atCopy f i (0:K)
  have e : shift k x = x := ext rfl (by simp [shift,x,j])
  have u := rot_apply k v x
  rw [e] at u
  have z : (rot f k v - v) x = 0 := by rw [Finsupp.sub_apply,u,sub_self]
  apply sub_eq_zero.mp
  by_contra h
  rcases rad_strict_sign_of_connected_posSemidef (connected cn p) ps l h with s|s
  · exact (s x).ne' z
  exact (s x).ne z

end Nodes

end Folding228

end

/-! ### Maps -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

def scale (K : Type) [Fintype K] (f : I → Bool) (i : I) :=
  if f i then Real.sqrt (Fintype.card K) else 1

theorem scalar_pos (K : Type) [Fintype K] [Nonempty K] (f : I → Bool) (i : I) :
    0 < scale K f i := by
  unfold scale
  split <;> positivity

def proj (f : I → Bool) (K : Type) [Fintype K] [Zero K] : V (Nodes f K) →ₗ[ℝ] V I :=
  Finsupp.linearCombination ℝ (fun x => (scale K f x.row)⁻¹ • simpleRoot x.row)

def spread (f : I → Bool) (K : Type) [Fintype K] [Zero K] : V I →ₗ[ℝ] V (Nodes f K) :=
  Finsupp.linearCombination ℝ
    (fun i => (scale K f i) • ∑ k : K, simpleRoot (atCopy f i k))

@[simp] theorem proj_simple (x : Nodes f K) :
    proj f K (simpleRoot x) = (scale K f x.row)⁻¹ • simpleRoot x.row := by
  rw [simpleRoot_eq_single,proj,Finsupp.linearCombination_single,one_smul]

theorem spread_simple (i : I) :
    spread f K (simpleRoot i) = (scale K f i) • ∑ k : K, simpleRoot (atCopy f i k) := by
  rw [simpleRoot_eq_single,spread,Finsupp.linearCombination_single,one_smul]

theorem proj_spread (v : V I) :
    proj f K (spread f K v) = (Fintype.card K : ℝ) • v := by
  induction v using vector_induct with
  | z => simp
  | a x y i j => rw [map_add,map_add,i,j,smul_add]
  | s i c =>
    rw [map_smul,map_smul,spread_simple,map_smul,map_sum]
    simp only [proj_simple,row_copy,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_comm (scale K f i),smul_inv_smul₀ (scalar_pos K f i).ne',smul_comm]

theorem proj_rot (k : K) (v : V (Nodes f K)) : proj f K (rot f k v) = proj f K v := by
  induction v using vector_induct with
  | z => simp
  | a x y i j => rw [map_add,map_add,map_add,i,j]
  | s i c => simp

theorem mass_spread (v : V (Nodes f K)) :
    mass (rot f) v = spread f K (proj f K v) := by
  unfold mass
  induction v using vector_induct with
  | z => simp
  | a x y i j => simp only [map_add,Finset.sum_add_distrib,i,j]
  | s i c =>
    simp only [map_smul,rot_simple,proj_simple,spread_simple,
      inv_smul_smul₀ (scalar_pos K f i.row).ne',← Finset.smul_sum]
    exact congrArg (c • ·) (Equiv.sum_comp (Equiv.addLeft i.col) (fun j => simpleRoot (atCopy f i.row j)))

end Nodes

end Folding228

end

/-! ### Coords -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

omit [Fintype K] in
theorem copy_eq (x : Nodes f K) (i : I) (k : K) :
    atCopy f i k = x ↔ i = x.row ∧ (f i = true → k = x.col) := by
  constructor
  · rintro rfl
    exact ⟨rfl,fun h => by simp [h]⟩
  rintro ⟨e,h⟩
  subst i
  refine ext ?_ ?_
  · rfl
  by_cases q : f x.row = true
  · rw [col_copy,if_pos q]; exact h q
  rw [col_copy,if_neg q,x.alone q]

def total (v : V (Nodes f K)) (i : I) : ℝ :=
  if f i then ∑ k : K, v (atCopy f i k) else v (atCopy f i 0)

theorem total_simple (x : Nodes f K) (i : I) :
    total (simpleRoot x) i = simpleRoot x.row i := by
  unfold total
  simp only [simpleRoot_eq_single,Finsupp.single_apply]
  by_cases e : i = x.row
  · subst i
    by_cases q : f x.row = true
    · simp [q,eq_comm (a := x),copy_eq]
    simp [q,eq_comm (a := x),copy_eq]
  have z : ∀ k : K, x ≠ atCopy f i k := fun k r => e (congrArg row r.symm)
  simp [z,Ne.symm e]

theorem proj_apply (v : V (Nodes f K)) (i : I) :
    proj f K v i = (scale K f i)⁻¹ * total v i := by
  induction v using vector_induct with
  | z => simp [total]
  | a x y l m =>
    have e : total (x+y) i = total x i + total y i := by
      unfold total
      split <;> simp [Finset.sum_add_distrib]
    rw [map_add,Finsupp.add_apply,l,m,e,mul_add]
  | s j c =>
    have e : total (c • simpleRoot j) i = c * total (simpleRoot j) i := by
      unfold total
      split <;> simp [Finset.mul_sum]
    rw [map_smul,proj_simple,Finsupp.smul_apply,Finsupp.smul_apply,
      smul_eq_mul,smul_eq_mul,e,total_simple]
    by_cases z : i = j.row
    · subst i; ring
    simp [simpleRoot_eq_single,Ne.symm z]

theorem copied_simple (x : Nodes f K) (i : I) :
    (spread f K (simpleRoot i)) x = (Fintype.card K : ℝ) / scale K f x.row * simpleRoot i x.row := by
  rw [spread_simple,Finsupp.smul_apply,smul_eq_mul,Finsupp.finsetSum_apply]
  simp only [simpleRoot_eq_single,Finsupp.single_apply,copy_eq]
  by_cases e : i = x.row
  · subst i
    by_cases n : f x.row = true
    · simp only [n,scale,true_implies,if_true,true_and,Finset.sum_ite_eq',
        Finset.mem_univ,mul_one]
      rw [eq_div_iff (by positivity)]
      exact Real.mul_self_sqrt (by positivity)
    simp [n,scale]
  simp [e]

theorem spread_apply (v : V I) (x : Nodes f K) :
    spread f K v x = (Fintype.card K : ℝ) / scale K f x.row * v x.row := by
  induction v using vector_induct with
  | z => simp
  | a x y l m => rw [map_add,Finsupp.add_apply,l,m,Finsupp.add_apply,mul_add]
  | s i c =>
    rw [map_smul,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,copied_simple]
    ring

end Nodes

end Folding228

end

/-! ### Adjoint -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

omit [Fintype K] in
theorem form_edge (x y : Nodes f K) (l : link M x y) :
    cartan (graph M f K) x y = -1 := by
  have n : x ≠ y := fun e => l.1 (congrArg row e)
  have e : graph M f K x y = 3 := by change entry M x y = _; simp [entry,l,n]
  unfold cartan
  rw [e]
  norm_num [Real.cos_pi_div_three]

omit [Fintype K] in
theorem form_apart (x y : Nodes f K) (n : x ≠ y) (l : ¬ link M x y) :
    cartan (graph M f K) x y = 0 := by
  apply cartan_eq_zero_of_eq_two
  change entry M x y = 2
  simp [entry,l,n]

theorem same (p : Profile M (Fintype.card K) f)
    (x y : Nodes f K) (g : f x.row = f y.row) :
    cartan (graph M f K) x y = if x.col = y.col then cartan M x.row y.row else 0 := by
  by_cases e : x.col = y.col
  · rw [if_pos e]
    by_cases q : x.row = y.row
    · rw [ext q e,cartan_diag,cartan_diag]
    have n : x ≠ y := fun i => q (congrArg row i)
    by_cases h : M x.row y.row = 2
    · rw [cartan_eq_zero_of_eq_two _ h]
      exact form_apart _ _ n (fun v => v.2.1 h)
    have l := ((p.edge _ _ q h).resolve_right (fun k => k.1 g)).2
    rw [form_edge x y ⟨q,h,.inr e⟩]
    unfold cartan
    rw [l]
    norm_num [Real.cos_pi_div_three]
  rw [if_neg e]
  exact form_apart _ _ (fun h => e (congrArg col h))
    (fun l => l.2.2.elim (fun h => h g) e)

theorem diverse (p : Profile M (Fintype.card K) f)
    (x y : Nodes f K) (g : f x.row ≠ f y.row) :
    cartan (graph M f K) x y = cartan M x.row y.row / Real.sqrt (Fintype.card K) := by
  have q : x.row ≠ y.row := fun e => g (congrArg f e)
  by_cases h : M x.row y.row = 2
  · rw [cartan_eq_zero_of_eq_two _ h,zero_div]
    exact form_apart _ _ (fun l => q (congrArg row l)) (fun l => l.2.1 h)
  have l := ((p.edge _ _ q h).resolve_left (fun k => g k.1)).2
  rw [form_edge x y ⟨q,h,.inl g⟩,l,neg_div,div_self (by positivity)]

theorem basic (p : Profile M (Fintype.card K) f) (x : Nodes f K) (i : I) :
    scale K f i * ∑ k : K, cartan (graph M f K) x (atCopy f i k) =
    (Fintype.card K : ℝ) * ((scale K f x.row)⁻¹ * cartan M x.row i) := by
  have h : 0 < Real.sqrt (Fintype.card K) := by positivity
  have a := Real.mul_self_sqrt (show (0:ℝ) ≤ Fintype.card K by positivity)
  by_cases g : f x.row = f i
  · simp_rw [fun k : K => same p x (atCopy f i k) g, col_copy, row_copy]
    by_cases z : f i = true
    · simp [scale,g,z]
      field_simp
      nlinarith [congrArg (fun r : ℝ => r * cartan M x.row i) a]
    have l := x.alone (g ▸ z)
    simp [scale,g,z,l]
  simp_rw [fun k : K => diverse p x (atCopy f i k) g,row_copy]
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_eq_mul]
  cases u : f i <;> cases v : f x.row <;> simp [u,v] at g
  all_goals simp [scale,u,v]; field_simp

theorem adjoint (p : Profile M (Fintype.card K) f) (x : V (Nodes f K)) (v : V I) :
    cartanForm (graph M f K) x (spread f K v) =
    (Fintype.card K : ℝ) * cartanForm M (proj f K x) v := by
  induction x using vector_induct with
  | z => simp [cartanForm_zero_left]
  | a x y i j => rw [map_add,cartanForm_add_left,cartanForm_add_left,i,j,mul_add]
  | s i c =>
    rw [map_smul,cartanForm_smul_left,cartanForm_smul_left,mul_left_comm (Fintype.card K : ℝ) c]
    congr 1
    induction v using vector_induct with
    | z => simp [cartanForm_zero_right]
    | a x y i j => rw [map_add,cartanForm_add_right,cartanForm_add_right,i,j,mul_add]
    | s j b =>
      rw [map_smul,cartanForm_smul_right,cartanForm_smul_right,mul_left_comm (Fintype.card K : ℝ) b]
      congr 1
      rw [proj_simple,cartanForm_smul_left,bilinear_simple,spread_simple,cartanForm_smul_right]
      have h := map_sum (bundle (graph M f K) (simpleRoot i))
        (fun k : K => simpleRoot (atCopy f j k)) Finset.univ
      simp only [bundle,LinearMap.coe_mk,AddHom.coe_mk,bilinear_simple] at h
      rw [h]
      exact basic p i j

end Nodes

end Folding228

end

/-! ### Semi -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

theorem cert [Fintype I] (v : V I) (pos : ∀ i, 0 < v i)
    (null : ∀ w, cartanForm M w v = 0) : IsPosSemidef M := by
  intro x
  let z : V I := Finsupp.equivFunOnFinite.symm (fun i => (x i)^2 / v i)
  have h : 0 ≤ 2 * cartanForm M x x - cartanForm M z v - cartanForm M v z := by
    simp only [cartanForm_eq_fintype_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    have vi := pos i
    have vj := pos j
    rw [← mul_assoc,← sub_mul,← sub_mul]
    change 0 ≤ (2 * (x i * x j) - ((x i)^2 / v i) * v j - v i * ((x j)^2 / v j)) * _
    by_cases ij : i = j
    · subst j
      have u : 2 * (x i * x i) - ((x i)^2 / v i) * v i - v i * ((x i)^2 / v i) = 0 := by
        field_simp
        ring
      rw [u,zero_mul]
    apply mul_nonneg_of_nonpos_of_nonpos _ (cartan_nonpos_of_ne M ij)
    field_simp
    nlinarith [sq_nonneg (x i * v j - x j * v i)]
  rw [cartanForm_symm M v z,null] at h
  linarith

theorem spread_orth (p : Profile M (Fintype.card K) f) (ps : IsPosSemidef M)
    {v : V I} (rad : v ∈ radical M) (x : V (Nodes f K)) :
    cartanForm (graph M f K) x (spread f K v) = 0 := by
  rw [adjoint p,cartanForm_symm M, (mem_radical_iff_orth ps v).mp rad, mul_zero]

theorem ps_graph [Fintype I] (p : Profile M (Fintype.card K) f) (cn : Connected M)
    (ps : IsPosSemidef M) (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M) :
    IsPosSemidef (graph M f K) := by
  obtain ⟨v,r,t,_⟩ := exists_pos_rad_generator cn ps sing
  refine cert (spread f K v) (fun x => ?_) (spread_orth p ps r)
  rw [spread_apply]
  have h := t x.row
  have g : 0 < scale K f x.row := by unfold scale; split <;> positivity
  positivity

end Nodes

end Folding228

end

/-! ### Energy -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

theorem sum_int {A : Type} (s : Finset A) (g : A → ℝ)
    (h : ∀ i, ∃ z : ℤ, g i = z) : ∃ z : ℤ, ∑ i ∈ s, g i = z := by
  choose z e using h
  exact ⟨∑ i ∈ s, z i,by simp [e]⟩

theorem energy (sl : IsSimplyLaced M) {v : V I} (w : Whole v) :
    ∃ z : ℤ, cartanForm M v v = 2 * z := by
  let g := fun i j => v i * v j * cartan M i j
  have int (i j) : ∃ z : ℤ, g i j = z := by
    obtain ⟨a,u⟩ := w i
    obtain ⟨b,t⟩ := w j
    obtain ⟨c,l⟩ := cartan_int_of_simplyLaced sl i j
    exact ⟨a*b*c,by simp [g,u,t,l]⟩
  have eq (i j) : g i j = g j i := by
    unfold g
    rw [cartan_symm M i j, mul_comm (v i)]
  suffices h : ∀ s : Finset I, ∃ z : ℤ, ∑ i ∈ s, ∑ j ∈ s, g i j = 2 * z from h v.support
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s n ih =>
    obtain ⟨z,e⟩ := ih
    obtain ⟨a,u⟩ := w i
    obtain ⟨b,l⟩ := sum_int s (g i) (int i)
    refine ⟨z + b + a*a,?_⟩
    rw [Finset.sum_insert n]
    simp only [Finset.sum_insert n,Finset.sum_add_distrib,e,l]
    have t : ∑ j ∈ s, g j i = (b : ℝ) := by simp_rw [fun j => eq j i]; exact l
    have d : g i i = (a:ℝ) * a * 2 := by simp [g,u,cartan_diag]
    rw [t,d]
    push_cast
    ring

theorem min_energy [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) {v : V I} (w : Whole v) {i j : I} (h : 0 < v i) (l : v j = 0) :
    2 ≤ cartanForm M v v := by
  have e : cartanForm M v v ≠ 0 := by
    intro g
    have n : v ≠ 0 := by intro n; simp [n] at h
    rcases rad_strict_sign_of_connected_posSemidef cn ps (v := v) g n with f|f
    · exact (f j).ne' l
    exact (f j).ne l
  obtain ⟨z,t⟩ := energy sl w
  have pos := lt_of_le_of_ne (ps v) (Ne.symm e)
  rw [t] at pos ⊢
  have g : (0:ℝ) < z := by linarith
  have m : (0:ℤ) < z := by exact_mod_cast g
  have u : (1:ℝ) ≤ z := by exact_mod_cast (show (1:ℤ) ≤ z by omega)
  linarith

theorem one_sign [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) {v : V I} (w : Whole v) (q : cartanForm M v v = 2) :
    (∀ i, 0 ≤ v i) ∨ ∀ i, v i ≤ 0 := by
  by_contra! h
  obtain ⟨⟨j,l⟩,⟨i,t⟩⟩ := h
  let a : V I := Finsupp.equivFunOnFinite.symm (fun k => max (v k) 0)
  let b : V I := Finsupp.equivFunOnFinite.symm (fun k => max (-v k) 0)
  have ea (k) : a k = max (v k) 0 := rfl
  have eb (k) : b k = max (-v k) 0 := rfl
  have wa : Whole a := by
    intro k
    obtain ⟨z,e⟩ := w k
    exact ⟨max z 0,by simp [ea,e]⟩
  have wb : Whole b := by
    intro k
    obtain ⟨z,e⟩ := w k
    exact ⟨max (-z) 0,by simp [eb,e]⟩
  have u := min_energy cn ps sl wa (i:=i) (j:=j) (by rw [ea]; exact lt_max_of_lt_left t)
    (by rw [ea,max_eq_right l.le])
  have d := min_energy cn ps sl wb (i:=j) (j:=i)
    (by rw [eb]; exact lt_max_of_lt_left (neg_pos.mpr l)) (by rw [eb,max_eq_right (neg_nonpos.mpr t.le)])
  have sub : a-b = v := by
    ext k
    rw [Finsupp.sub_apply,ea,eb]
    grind
  have z : cartanForm M a b ≤ 0 := by
    rw [cartanForm_eq_fintype_sum]
    refine Finset.sum_nonpos (fun m _ => Finset.sum_nonpos (fun n _ => ?_))
    rw [ea,eb]
    by_cases e : m = n
    · subst n
      rcases le_total (v m) 0 with f|f
      · simp [max_eq_right f]
      simp [max_eq_right (neg_nonpos.mpr f)]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_max_right ..) (le_max_right ..))
      (cartan_nonpos_of_ne M e)
  rw [← sub,cartanForm_sub_left,cartanForm_sub_right,cartanForm_sub_right,cartanForm_symm M b a] at q
  linarith

end Nodes

end Folding228

end

/-! ### Mean -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

theorem total_ge {v : V (Nodes f K)} (h : ∀ i, 0 ≤ v i) (x : Nodes f K) :
    v x ≤ total v x.row := by
  unfold total
  split
  · have l := Finset.single_le_sum (f := fun k : K => v (atCopy f x.row k))
      (s := Finset.univ) (fun k _ => h _) (Finset.mem_univ x.col)
    simpa only [at_self] using l
  next n =>
    have e : atCopy f x.row (0:K) = x := by rw [← x.alone n,at_self]
    rw [e]

theorem proj_nonneg {v : V (Nodes f K)} (h : ∀ i, 0 ≤ v i) (i : I) :
    0 ≤ proj f K v i := by
  rw [proj_apply]
  exact mul_nonneg (inv_nonneg.mpr (scalar_pos K f i).le)
    ((h (atCopy f i 0)).trans (total_ge h (atCopy f i 0)))

theorem proj_zero {v : V (Nodes f K)} (h : ∀ i, 0 ≤ v i) (p : proj f K v = 0) : v = 0 := by
  ext x
  have e := proj_apply v x.row
  rw [p,Finsupp.zero_apply] at e
  have t := (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero (scalar_pos K f x.row).ne')
  exact (le_antisymm ((total_ge h x).trans t.le) (h _))

def mean (v : V (Nodes f K)) : V (Nodes f K) :=
  (Fintype.card K : ℝ)⁻¹ • spread f K (proj f K v)

theorem proj_mean (v : V (Nodes f K)) : proj f K (mean v) = proj f K v := by
  rw [mean,map_smul,proj_spread,inv_smul_smul₀ (by positivity : (Fintype.card K : ℝ) ≠ 0)]

theorem mean_apply (v : V (Nodes f K)) (x : Nodes f K) : mean v x =
    if f x.row then total v x.row / Fintype.card K else v x := by
  rw [mean,Finsupp.smul_apply,smul_eq_mul,spread_apply,proj_apply]
  have z : 0 < (Fintype.card K : ℝ) := by positivity
  by_cases a : f x.row = true
  · rw [if_pos a,scale,if_pos a]
    have m := Real.sq_sqrt z.le
    field_simp
    all_goals rw [m]
  have e : atCopy f x.row (0:K) = x := by rw [← x.alone a,at_self]
  rw [if_neg a,scale,if_neg a,total,if_neg a,e]
  field_simp

end Nodes

end Folding228

end

/-! ### Residue -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

theorem total_int {v : V (Nodes f K)} (w : Whole v) (i : I) :
    ∃ z : ℤ, total v i = z := by
  unfold total
  split
  · exact sum_int _ _ (fun k => w _)
  exact w _

theorem mean_cost [Fintype I] (p : Profile M (Fintype.card K) f)
    (cn : Connected M) (ps : IsPosSemidef M) (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M)
    {v : V (Nodes f K)} (m : v ∈ positiveRoots (graph M f K))
    (h : proj f K v ∈ radical M) : ¬ Whole (mean v) := by
  intro t
  have g : ∀ a, cartanForm (graph M f K) a (mean v) = 0 := by
    intro a
    rw [mean,cartanForm_smul_right,spread_orth p ps h,mul_zero]
  have en : cartanForm (graph M f K) (v - mean v) (v - mean v) = 2 := by
    rw [cartanForm_sub_right,g,sub_zero,cartanForm_sub_left,
      cartanForm_symm _ (mean v) v,g,sub_zero,cartanForm_self_of_mem_positiveRoots m]
  have w : Whole (v - mean v) := by
    intro i
    obtain ⟨a,u⟩ := positiveRoots_int_coords (simply M f K) m i
    obtain ⟨b,l⟩ := t i
    exact ⟨a-b,by simp [u,l]⟩
  have z : proj f K (v - mean v) = 0 := by rw [map_sub,proj_mean,sub_self]
  have zero : v - mean v = 0 := by
    rcases one_sign (connected cn p) (ps_graph p cn ps sing) (simply M f K) w en with k|k
    · exact proj_zero k z
    apply neg_eq_zero.mp
    exact proj_zero (fun i => by rw [Finsupp.neg_apply]; exact neg_nonneg.mpr (k i))
      (by rw [map_neg,z,neg_zero])
  rw [zero,cartanForm_zero_left] at en
  norm_num at en

theorem bad_row [Fintype I] (p : Profile M (Fintype.card K) f)
    (cn : Connected M) (ps : IsPosSemidef M) (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M)
    {v : V (Nodes f K)} (m : v ∈ positiveRoots (graph M f K))
    (h : proj f K v ∈ radical M) :
    ∃ i, f i = true ∧ ∃ a : ℤ, total v i = a ∧ ¬ (Fintype.card K : ℤ) ∣ a := by
  have w := positiveRoots_int_coords (simply M f K) m
  have r := mean_cost p cn ps sing m h
  unfold Whole at r
  push Not at r
  obtain ⟨x,n⟩ := r
  by_cases a : f x.row = true
  · obtain ⟨b,t⟩ := total_int w x.row
    refine ⟨x.row,a,b,t,?_⟩
    rintro ⟨c,e⟩
    apply n c
    rw [mean_apply,if_pos a,t,e]
    push_cast
    field_simp
  obtain ⟨b,t⟩ := w x
  exact False.elim (n b (by rw [mean_apply,if_neg a,t]))

end Nodes

end Folding228

end

/-! ### Safe -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

def Safe (M : CoxeterMatrix I) (f : I → Bool) (K : Type) [AddCommGroup K] [Fintype K] :=
  ∀ v ∈ positiveRoots (graph M f K), proj f K v ∉ radical M

theorem orient [Fintype I] (p : Profile M (Fintype.card K) f)
    (cn : Connected M) (ps : IsPosSemidef M) (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M) :
    Safe M f K ∨ Safe M (fun i => !(f i)) K := by
  unfold Safe
  by_contra! h
  obtain ⟨⟨v,m,x⟩,⟨w,n,y⟩⟩ := h
  obtain ⟨i,u,a,g,r⟩ := bad_row p cn ps sing m x
  obtain ⟨j,t,b,l,q⟩ := bad_row p.reverse cn ps sing n y
  obtain ⟨c,e⟩ := total_int (positiveRoots_int_coords (simply M _ K) m) j
  obtain ⟨d,k⟩ := total_int (positiveRoots_int_coords (simply M _ K) n) i
  obtain ⟨δ,_,_,one⟩ := exists_pos_rad_generator cn ps sing
  have det : proj f K v i * proj (fun r => !(f r)) K w j =
      proj f K v j * proj (fun r => !(f r)) K w i := by
    obtain ⟨z,hz⟩ := one _ x
    obtain ⟨s,hs⟩ := one _ y
    rw [hz,hs]
    simp only [Finsupp.smul_apply,smul_eq_mul]
    ring
  have f0 : f j = false := by simpa using t
  simp only [proj_apply,scale,u,f0,Bool.not_false,Bool.not_true,if_true,
    Bool.false_eq_true,if_false,g,l,e,k,inv_one,one_mul] at det
  have pos : 0 < (Fintype.card K : ℝ) := by positivity
  have eq : (a : ℝ) * b = (Fintype.card K : ℝ) * (c*d) := by
    field_simp at det
    rw [Real.sq_sqrt pos.le] at det
    linarith
  have div : (Fintype.card K : ℤ) ∣ a*b := ⟨c*d,by exact_mod_cast eq⟩
  have prime : Prime (Fintype.card K : ℤ) := by
    rcases p.size with s|s <;> rw [s] <;> norm_num
  exact q ((prime.dvd_mul.mp div).resolve_left r)

end Nodes

end Folding228

end

/-! ### Return -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

def Transport (M : CoxeterMatrix I) (f : I → Bool) (K : Type) [AddCommGroup K] [Fintype K] :=
  ∀ (i : I) (v : V (Nodes f K)),
    ∃ l : List (Nodes f K),
      proj f K (l.foldl (reflect (graph M f K)) v) = reflect M (proj f K v) i ∧
      (0 < cartanForm M (simpleRoot i) (proj f K v) →
       rootHeight (l.foldl (reflect (graph M f K)) v) < rootHeight v)

theorem height_int (sl : IsSimplyLaced M) {a : V I} (m : a ∈ positiveRoots M) :
    ∃ n : ℕ, rootHeight a = n := by
  obtain ⟨z,e⟩ := sum_int a.support (fun i => a i) (positiveRoots_int_coords sl m)
  change rootHeight a = (z : ℝ) at e
  have t := rootHeight_pos_of_mem_positiveRoots m
  rw [e] at t
  have h : (0:ℤ) < z := by exact_mod_cast t
  refine ⟨z.toNat,?_⟩
  rw [e,← Int.cast_natCast,Int.toNat_of_nonneg h.le]

theorem descent {a : V I} (h : ∀ i, 0 ≤ a i) (t : 0 < cartanForm M a a) :
    ∃ i, 0 < cartanForm M (simpleRoot i) a := by
  by_contra! e
  apply t.not_ge
  unfold cartanForm Finsupp.sum
  refine Finset.sum_nonpos (fun i _ => ?_)
  have l := mul_nonpos_of_nonneg_of_nonpos (h i) (e i)
  rw [cartanForm_simpleRoot_left,Finsupp.sum,Finset.mul_sum] at l
  simpa only [← mul_assoc,fun j => cartan_symm M j i] using l

theorem reverse_step {x : V I} {i : I} (h : ∀ j, 0 ≤ x j) (z : x ≠ 0)
    (t : ∀ j, reflect M x i j ≤ 0) : ∃ c : ℝ, 0 < c ∧ x = c • simpleRoot i := by
  have k : x = x i • simpleRoot i := by
    ext j
    by_cases n : i = j
    · subst j; simp [simpleRoot_eq_single]
    have l := t j
    rw [reflect_eq_sub_cartanForm] at l
    simp [simpleRoot_eq_single,n] at l ⊢
    exact le_antisymm l (h j)
  exact ⟨_,lt_of_le_of_ne (h i) (fun u => z (k.trans (by rw [← u,zero_smul]))),k⟩

theorem signed_move {a : V I} (m : a ∈ positiveRoots M) (l : List I) :
    l.foldl (reflect M) a ∈ positiveRoots M ∨ -(l.foldl (reflect M) a) ∈ positiveRoots M := by
  obtain ⟨j,w,rfl⟩ := m.2
  simpa only [List.foldl_append] using foldl_reflect_mem_roots M (w ++ l) j

theorem back_step {x a : V I} {i : I} {c : ℝ} (h : ∀ j, 0 ≤ x j)
    (m : a ∈ positiveRoots M) (t : 0 < c) (e : reflect M x i = c • a) :
    ∃ b ∈ positiveRoots M, x = c • b := by
  have eq : x = c • reflect M a i := by rw [← reflect_smul,← e,reflect_involutive]
  refine ⟨_,⟨?_,?_⟩,eq⟩
  · intro j
    have d := h j
    rw [eq,Finsupp.smul_apply,smul_eq_mul] at d
    exact nonneg_of_mul_nonneg_right d t
  obtain ⟨j,w,rfl⟩ := m.2
  exact ⟨j,w ++ [i],by simp⟩

end Nodes

end Folding228

end

/-! ### Sends -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

theorem sends (lift : Transport M f K) (s : Safe M f K) (ps : IsPosSemidef M)
    (v : V (Nodes f K)) (m : v ∈ positiveRoots (graph M f K)) :
    ∃ a ∈ positiveRoots M, Over (proj f K) a v := by
  obtain ⟨n,t⟩ := height_int (simply M f K) m
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    have hp := proj_nonneg m.1
    have q : 0 < cartanForm M (proj f K v) (proj f K v) :=
      lt_of_le_of_ne (ps _) (Ne.symm (s v m))
    obtain ⟨i,r⟩ := descent hp q
    obtain ⟨l,e,h⟩ := lift i v
    rcases signed_move m l with u|u
    · obtain ⟨k,g⟩ := height_int (simply M f K) u
      have z := h r
      rw [g,t] at z
      obtain ⟨a,d,c,p,w⟩ := ih k (by exact_mod_cast z) _ u g
      obtain ⟨b,y,a'⟩ := back_step hp d p (e.symm.trans w)
      exact ⟨b,y,c,p,a'⟩
    have nonzero : proj f K v ≠ 0 := by
      intro z
      rw [z,cartanForm_zero_left] at q
      exact lt_irrefl _ q
    have nonpos (j) : reflect M (proj f K v) i j ≤ 0 := by
      have d := proj_nonneg u.1 j
      rw [map_neg,Finsupp.neg_apply,e] at d
      exact neg_nonneg.mp d
    obtain ⟨c,p,w⟩ := reverse_step hp nonzero nonpos
    exact ⟨_,simpleRoot_mem_positiveRoots M i,c,p,w⟩

theorem lift_word (lift : Transport M f K) (l : List I) (v : V (Nodes f K)) :
    ∃ w : List (Nodes f K),
      proj f K (w.foldl (reflect (graph M f K)) v) = l.foldl (reflect M) (proj f K v) := by
  induction l generalizing v with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨w,e,_⟩ := lift i v
    obtain ⟨r,h⟩ := ih (w.foldl (reflect (graph M f K)) v)
    exact ⟨w ++ r,by rw [List.foldl_append,h,e,List.foldl_cons]⟩

theorem hits (lift : Transport M f K) (a : V I) (m : a ∈ positiveRoots M) :
    ∃ v ∈ positiveRoots (graph M f K), Over (proj f K) a v := by
  obtain ⟨j,l,e⟩ := m.2
  obtain ⟨w,h⟩ := lift_word lift l (simpleRoot (atCopy f j (0:K)))
  rw [proj_simple,row_copy,foldl_reflect_smul,e] at h
  have t := inv_pos.mpr (scalar_pos K f j)
  rcases foldl_reflect_mem_roots (graph M f K) w (atCopy f j (0:K)) with u|u
  · exact ⟨_,u,_,t,h⟩
  exfalso
  apply ne_zero_of_mem_positiveRoots m
  ext i
  have d := proj_nonneg u.1 i
  rw [map_neg,h,Finsupp.neg_apply,Finsupp.smul_apply,smul_eq_mul] at d
  exact le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.mp d) t) (m.1 i)

end Nodes

end Folding228

end

/-! ### Fibre -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

private lemma rootHeight_zero_local {A : Type} : rootHeight (0 : V A) = 0 := by
  unfold rootHeight
  simp

private lemma rootHeight_simpleRoot_local {A : Type} (a : A) :
    rootHeight (simpleRoot a : V A) = 1 := by
  unfold rootHeight
  rw [simpleRoot_eq_single, Finsupp.sum_single_index rfl]

private lemma rootHeight_list_sum {A : Type} (l : List (V A)) :
    rootHeight l.sum = (l.map rootHeight).sum := by
  induction l with
  | nil => simp [rootHeight_zero_local]
  | cons a rest ih => simp [rootHeight_add, ih]

private lemma cartanForm_sum_right_local {A B : Type} (E : CoxeterMatrix A) (u : V A)
    (s : Finset B) (g : B → V A) :
    cartanForm E u (∑ b ∈ s, g b) = ∑ b ∈ s, cartanForm E u (g b) := by
  induction s using Finset.induction_on with
  | empty => simp [cartanForm_zero_right]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, cartanForm_add_right, ih, Finset.sum_insert ha]

omit [Fintype K] in
private lemma cartanForm_fibre_orth {i : I} {x y : Nodes f K}
    (hx : x.row = i) (hy : y.row = i) (hne : x ≠ y) :
    cartanForm (graph M f K) (simpleRoot x) (simpleRoot y) = 0 := by
  rw [bilinear_simple]
  exact form_apart x y hne (fun h => h.1 (hx.trans hy.symm))

omit [Fintype K] in
private lemma foldl_fibre_reflect {i : I} (xs : List (Nodes f K)) (hnod : xs.Nodup)
    (hrow : ∀ x ∈ xs, x.row = i) (v : V (Nodes f K)) :
    xs.foldl (reflect (graph M f K)) v =
      v - (xs.map (fun x => cartanForm (graph M f K) (simpleRoot x) v • simpleRoot x)).sum := by
  induction xs generalizing v with
  | nil => simp
  | cons a rest ih =>
      rcases List.nodup_cons.mp hnod with ⟨ha_not, hnod_rest⟩
      have ha_row : a.row = i := hrow a (List.mem_cons_self ..)
      have hrest_row : ∀ x ∈ rest, x.row = i := fun x hx => hrow x (List.mem_cons_of_mem a hx)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih hnod_rest hrest_row (reflect (graph M f K) v a)]
      have hmap : rest.map (fun x => cartanForm (graph M f K) (simpleRoot x)
            (reflect (graph M f K) v a) • simpleRoot x) =
          rest.map (fun x => cartanForm (graph M f K) (simpleRoot x) v • simpleRoot x) := by
        refine List.map_congr_left fun x hx => ?_
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        have horth : cartanForm (graph M f K) (simpleRoot x) (simpleRoot a) = 0 :=
          cartanForm_fibre_orth (hrest_row x hx) ha_row hne
        rw [reflect_eq_sub_cartanForm, cartanForm_sub_right, cartanForm_smul_right,
          horth, mul_zero, sub_zero]
      rw [hmap, reflect_eq_sub_cartanForm]
      module

private lemma proj_list_sum_fibre {i : I} (xs : List (Nodes f K))
    (hrow : ∀ x ∈ xs, x.row = i) (g : Nodes f K → ℝ) :
    proj f K (xs.map (fun x => g x • simpleRoot x)).sum =
      ((xs.map g).sum * (scale K f i)⁻¹) • simpleRoot i := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      have ha_row : a.row = i := hrow a (List.mem_cons_self ..)
      have hrest_row : ∀ x ∈ rest, x.row = i := fun x hx => hrow x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.sum_cons, map_add, map_smul, proj_simple, ha_row,
        ih hrest_row]
      module

omit [Fintype K] in
private lemma height_list_sum_fibre (xs : List (Nodes f K)) (g : Nodes f K → ℝ) :
    rootHeight (xs.map (fun x => g x • simpleRoot x)).sum = (xs.map g).sum := by
  rw [rootHeight_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [Function.comp_apply, rootHeight_smul, rootHeight_simpleRoot_local]

theorem fibre (p : Profile M (Fintype.card K) f) (i : I) (v : V (Nodes f K)) :
    ∃ l : List (Nodes f K),
      proj f K (l.foldl (reflect (graph M f K)) v) = reflect M (proj f K v) i ∧
      (0 < cartanForm M (simpleRoot i) (proj f K v) →
       rootHeight (l.foldl (reflect (graph M f K)) v) < rootHeight v) := by
  let l : List (Nodes f K) :=
    if f i = true then (Finset.univ : Finset K).toList.map (atCopy f i)
    else [atCopy f i 0]
  have hnod : l.Nodup := by
    dsimp only [l]
    split_ifs with hfi
    · refine (Finset.nodup_toList _).map ?_
      intro k₁ k₂ heq
      have hc := congrArg col heq
      simpa [col_copy, hfi] using hc
    · exact List.nodup_singleton _
  have hrow : ∀ x ∈ l, x.row = i := by
    intro x hx
    dsimp only [l] at hx
    split_ifs at hx with hfi
    · rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact row_copy i k
    · rcases List.mem_singleton.mp hx with rfl
      exact row_copy i 0
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    rcases p.size with h2 | h3
    · rw [h2]; norm_num
    · rw [h3]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr hcard_pos
  have hscale_pos : 0 < scale K f i := by
    unfold scale
    split_ifs <;> positivity
  -- Adjoint identity: scale K f i * ∑ k : K, B_E(e_{atCopy f i k}, v) = |K| * B_M(e_i, proj v)
  have hadj : scale K f i * ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v =
      (Fintype.card K : ℝ) * cartanForm M (simpleRoot i) (proj f K v) := by
    have h1 := Nodes.adjoint p v (simpleRoot i)
    rw [spread_simple, cartanForm_smul_right, cartanForm_sum_right_local] at h1
    have h2 : (∑ k : K, cartanForm (graph M f K) v (simpleRoot (atCopy f i k))) =
        ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v :=
      Finset.sum_congr rfl fun k _ => cartanForm_symm _ _ _
    rw [h2, cartanForm_symm M (proj f K v) (simpleRoot i)] at h1
    exact h1
  -- Exact sum over the fibre list l:
  have hS : (l.map (fun x => cartanForm (graph M f K) (simpleRoot x) v)).sum =
      scale K f i * cartanForm M (simpleRoot i) (proj f K v) := by
    dsimp only [l]
    split_ifs with hfi
    · rw [List.map_map]
      have hlist_eq : ((Finset.univ : Finset K).toList.map
            ((fun x => cartanForm (graph M f K) (simpleRoot x) v) ∘ atCopy f i)).sum =
          ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v := by
        simp [Function.comp_apply]
      rw [hlist_eq]
      have hsc : scale K f i = Real.sqrt (Fintype.card K) := by simp [scale, hfi]
      rw [hsc] at hadj ⊢
      have hsq : Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card K) = (Fintype.card K : ℝ) :=
        Real.mul_self_sqrt hcard_pos.le
      have hmul : Real.sqrt (Fintype.card K) *
            ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v =
          Real.sqrt (Fintype.card K) *
            (Real.sqrt (Fintype.card K) * cartanForm M (simpleRoot i) (proj f K v)) := by
        rw [hadj, ← mul_assoc, hsq]
      exact mul_left_cancel₀ hsqrt_pos.ne' hmul
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsc : scale K f i = 1 := by simp [scale, hfi]
      have hconst : ∀ k : K, atCopy f i k = atCopy f i 0 := fun k =>
        Nodes.ext rfl (by simp [col_copy, hfi])
      have hsum_k : (∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v) =
          (Fintype.card K : ℝ) * cartanForm (graph M f K) (simpleRoot (atCopy f i 0)) v := by
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsc, one_mul, hsum_k] at hadj
      rw [hsc, one_mul]
      exact mul_left_cancel₀ hcard_pos.ne' hadj
  refine ⟨l, ?_, ?_⟩
  · rw [foldl_fibre_reflect l hnod hrow v, map_sub,
      proj_list_sum_fibre l hrow (fun x => cartanForm (graph M f K) (simpleRoot x) v),
      hS, mul_assoc, mul_comm (cartanForm M (simpleRoot i) (proj f K v)), ← mul_assoc,
      mul_inv_cancel₀ hscale_pos.ne', one_mul, reflect_eq_sub_cartanForm]
  · intro hpos
    rw [foldl_fibre_reflect l hnod hrow v, rootHeight_sub,
      height_list_sum_fibre l (fun x => cartanForm (graph M f K) (simpleRoot x) v), hS]
    have hprod : 0 < scale K f i * cartanForm M (simpleRoot i) (proj f K v) :=
      mul_pos hscale_pos hpos
    linarith

end Nodes

end Folding228

end

/-! ### Weighted -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

open Windows227

def constructed [Fintype I] (p : Profile M (Fintype.card K) f)
    (cn : Connected M) (ps : IsPosSemidef M) (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M)
    (s : Safe M f K) (l : Transport M f K) : Cover K M (graph M f K) where
  conn := connected cn p
  ps := ps_graph p cn ps sing
  sl := simply M f K
  P := proj f K
  L := spread f K
  r := rot f
  root := sends l s ps
  sur := hits l
  id := ⟨0,rot_zero⟩
  inv := fun k => ⟨-k,rot_inv k⟩
  pos := rot_pos
  fix := proj_rot
  rad := rot_fixed p cn (ps_graph p cn ps sing)
  sum := mass_spread
  norm := by
    intro x h
    rw [mass_spread,adjoint p]
    exact mul_ne_zero (by positivity) (s x h)

theorem weighted [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M) (size : 3 ≤ Nat.card I) :
    ExactJoins (positiveRoots M) := by
  by_cases sl : IsSimplyLaced M
  · exact exact_join cn ps sl
  obtain ⟨d,f,h,b,e⟩ := Ind228.colors size cn ps sing sl
  have : NeZero d := ⟨by omega⟩
  have p : Profile M (Fintype.card (ZMod d)) f := by
    rw [ZMod.card]
    exact ⟨h,b,e⟩
  rcases orient p cn ps sing with t|t
  · exact (constructed p cn ps sing t (fibre p)).transfer
  exact (constructed p.reverse cn ps sing t (fibre p.reverse)).transfer

theorem affine_statement [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M) (size : 3 ≤ Nat.card I)
    (S : Set (Biclosed M)) :
    ∃ z : Biclosed M, IsLUB S z ∧ ∀ W, ClosedInRoots (positiveRoots M) W →
      (∀ x ∈ S, x.val ⊆ W) → z.val ⊆ W :=
  weighted cn ps sing size S

end Nodes

end Folding228

end

/-! ### Forms -/

open Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

theorem form_fin (M : CoxeterMatrix I) (J : Finset I) (v : V I) (b : v.support ⊆ J) :
    cartanForm M v v = ∑ i : ↥J, v i.val * ∑ j : ↥J, cartan M i.val j.val * v j.val := by
  have move (g : I → ℝ) :
      ∑ i ∈ v.support, v i * g i = ∑ i : ↥J, v i.val * g i.val := by
    calc
      _ = ∑ i ∈ J, v i * g i := Finset.sum_subset b fun i _ q =>
        by rw [Finsupp.notMem_support_iff.mp q,zero_mul]
      _ = _ := (Finset.sum_attach J (fun i => v i * g i)).symm
  unfold cartanForm Finsupp.sum
  trans ∑ i ∈ v.support, v i * (∑ j : ↥J, cartan M i j.val * v j.val)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have t := move (fun j => cartan M i j)
    simp_rw [fun j => mul_comm (cartan M i j) (v j)]
    rw [← t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc ..)
  exact move _

theorem form_ps (M : CoxeterMatrix I) (h : ∀ (J : Finset I) (t : ↥J → ℝ),
    0 ≤ ∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j) :
    IsPosSemidef M := by
  intro v
  rw [form_fin M v.support v (Finset.Subset.refl _)]
  exact h v.support (fun i => v i.val)

theorem form_sing [Fintype I] (M : CoxeterMatrix I)
    (h : ∃ (J : Finset I) (t : ↥J → ℝ), t ≠ 0 ∧
      ∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j = 0) :
    ∃ v, v ≠ 0 ∧ v ∈ radical M := by
  obtain ⟨J,t,n,e⟩ := h
  let v : V I := Finsupp.equivFunOnFinite.symm (fun i => if a : i ∈ J then t ⟨i,a⟩ else 0)
  have f (i : I) : v i = if a : i ∈ J then t ⟨i,a⟩ else 0 := rfl
  have g (i : ↥J) : v i.val = t i := by simp [f]
  have sub : v.support ⊆ J := by
    intro i p
    by_contra q
    exact (Finsupp.mem_support_iff.mp p) (by simp [f,q])
  refine ⟨v,fun z => n (funext fun i => by rw [← g,z]; rfl),?_⟩
  change cartanForm M v v = 0
  rw [form_fin M J v sub]
  simpa only [g] using e

end Nodes

end Folding228

end

end

/-! ### Same -/

section
open OMA.S_arxiv_2502_05875 Ind222.RankTwo Relation
open scoped Classical
noncomputable section
namespace Folding228

open Ind226 Ind227 Ind228 Mosaic228

namespace Nodes
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I} {f : I → Bool}

private lemma sr_rootHeight_zero {A : Type} : rootHeight (0 : V A) = 0 := by
  unfold rootHeight
  simp

private lemma sr_rootHeight_simpleRoot {A : Type} (a : A) :
    rootHeight (simpleRoot a : V A) = 1 := by
  unfold rootHeight
  rw [simpleRoot_eq_single, Finsupp.sum_single_index rfl]

private lemma sr_rootHeight_list_sum {A : Type} (l : List (V A)) :
    rootHeight l.sum = (l.map rootHeight).sum := by
  induction l with
  | nil => simp [sr_rootHeight_zero]
  | cons a rest ih => simp [rootHeight_add, ih]

private lemma sr_cartanForm_sum_right {A B : Type} (E : CoxeterMatrix A) (u : V A)
    (s : Finset B) (g : B → V A) :
    cartanForm E u (∑ b ∈ s, g b) = ∑ b ∈ s, cartanForm E u (g b) := by
  induction s using Finset.induction_on with
  | empty => simp [cartanForm_zero_right]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, cartanForm_add_right, ih, Finset.sum_insert ha]

omit [Fintype K] in
private lemma sr_cartanForm_fibre_orth {i : I} {x y : Nodes f K}
    (hx : x.row = i) (hy : y.row = i) (hne : x ≠ y) :
    cartanForm (graph M f K) (simpleRoot x) (simpleRoot y) = 0 := by
  rw [bilinear_simple]
  exact form_apart x y hne (fun h => h.1 (hx.trans hy.symm))

omit [Fintype K] in
private lemma sr_foldl_fibre_reflect {i : I} (xs : List (Nodes f K)) (hnod : xs.Nodup)
    (hrow : ∀ x ∈ xs, x.row = i) (v : V (Nodes f K)) :
    xs.foldl (reflect (graph M f K)) v =
      v - (xs.map (fun x => cartanForm (graph M f K) (simpleRoot x) v • simpleRoot x)).sum := by
  induction xs generalizing v with
  | nil => simp
  | cons a rest ih =>
      rcases List.nodup_cons.mp hnod with ⟨ha_not, hnod_rest⟩
      have ha_row : a.row = i := hrow a (List.mem_cons_self ..)
      have hrest_row : ∀ x ∈ rest, x.row = i := fun x hx => hrow x (List.mem_cons_of_mem a hx)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih hnod_rest hrest_row (reflect (graph M f K) v a)]
      have hmap : rest.map (fun x => cartanForm (graph M f K) (simpleRoot x)
            (reflect (graph M f K) v a) • simpleRoot x) =
          rest.map (fun x => cartanForm (graph M f K) (simpleRoot x) v • simpleRoot x) := by
        refine List.map_congr_left fun x hx => ?_
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        have horth : cartanForm (graph M f K) (simpleRoot x) (simpleRoot a) = 0 :=
          sr_cartanForm_fibre_orth (hrest_row x hx) ha_row hne
        rw [reflect_eq_sub_cartanForm, cartanForm_sub_right, cartanForm_smul_right,
          horth, mul_zero, sub_zero]
      rw [hmap, reflect_eq_sub_cartanForm]
      module

private lemma sr_proj_list_sum_fibre {i : I} (xs : List (Nodes f K))
    (hrow : ∀ x ∈ xs, x.row = i) (g : Nodes f K → ℝ) :
    proj f K (xs.map (fun x => g x • simpleRoot x)).sum =
      ((xs.map g).sum * (scale K f i)⁻¹) • simpleRoot i := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      have ha_row : a.row = i := hrow a (List.mem_cons_self ..)
      have hrest_row : ∀ x ∈ rest, x.row = i := fun x hx => hrow x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.sum_cons, map_add, map_smul, proj_simple, ha_row,
        ih hrest_row]
      module

omit [Fintype K] in
private lemma sr_height_list_sum_fibre (xs : List (Nodes f K)) (g : Nodes f K → ℝ) :
    rootHeight (xs.map (fun x => g x • simpleRoot x)).sum = (xs.map g).sum := by
  rw [sr_rootHeight_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [Function.comp_apply, rootHeight_smul, sr_rootHeight_simpleRoot]

theorem fibre_uniform (p : Profile M (Fintype.card K) f) (i : I) :
    ∃ l : List (Nodes f K), ∀ v : V (Nodes f K),
      proj f K (l.foldl (reflect (graph M f K)) v) = reflect M (proj f K v) i ∧
      (0 < cartanForm M (simpleRoot i) (proj f K v) →
       rootHeight (l.foldl (reflect (graph M f K)) v) < rootHeight v) := by
  let l : List (Nodes f K) :=
    if f i = true then (Finset.univ : Finset K).toList.map (atCopy f i)
    else [atCopy f i 0]
  have hnod : l.Nodup := by
    dsimp only [l]
    split_ifs with hfi
    · refine (Finset.nodup_toList _).map ?_
      intro k₁ k₂ heq
      have hc := congrArg col heq
      simpa [col_copy, hfi] using hc
    · exact List.nodup_singleton _
  have hrow : ∀ x ∈ l, x.row = i := by
    intro x hx
    dsimp only [l] at hx
    split_ifs at hx with hfi
    · rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
      exact row_copy i k
    · rcases List.mem_singleton.mp hx with rfl
      exact row_copy i 0
  have hcard_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by
    rcases p.size with h2 | h3
    · rw [h2]; norm_num
    · rw [h3]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr hcard_pos
  have hscale_pos : 0 < scale K f i := by
    unfold scale
    split_ifs <;> positivity
  refine ⟨l, fun v => ?_⟩
  have hadj : scale K f i * ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v =
      (Fintype.card K : ℝ) * cartanForm M (simpleRoot i) (proj f K v) := by
    have h1 := Nodes.adjoint p v (simpleRoot i)
    rw [spread_simple, cartanForm_smul_right, sr_cartanForm_sum_right] at h1
    have h2 : (∑ k : K, cartanForm (graph M f K) v (simpleRoot (atCopy f i k))) =
        ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v :=
      Finset.sum_congr rfl fun k _ => cartanForm_symm _ _ _
    rw [h2, cartanForm_symm M (proj f K v) (simpleRoot i)] at h1
    exact h1
  have hS : (l.map (fun x => cartanForm (graph M f K) (simpleRoot x) v)).sum =
      scale K f i * cartanForm M (simpleRoot i) (proj f K v) := by
    dsimp only [l]
    split_ifs with hfi
    · rw [List.map_map]
      have hlist_eq : ((Finset.univ : Finset K).toList.map
            ((fun x => cartanForm (graph M f K) (simpleRoot x) v) ∘ atCopy f i)).sum =
          ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v := by
        simp [Function.comp_apply]
      rw [hlist_eq]
      have hsc : scale K f i = Real.sqrt (Fintype.card K) := by simp [scale, hfi]
      rw [hsc] at hadj ⊢
      have hsq : Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card K) = (Fintype.card K : ℝ) :=
        Real.mul_self_sqrt hcard_pos.le
      have hmul : Real.sqrt (Fintype.card K) *
            ∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v =
          Real.sqrt (Fintype.card K) *
            (Real.sqrt (Fintype.card K) * cartanForm M (simpleRoot i) (proj f K v)) := by
        rw [hadj, ← mul_assoc, hsq]
      exact mul_left_cancel₀ hsqrt_pos.ne' hmul
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hsc : scale K f i = 1 := by simp [scale, hfi]
      have hconst : ∀ k : K, atCopy f i k = atCopy f i 0 := fun k =>
        Nodes.ext rfl (by simp [col_copy, hfi])
      have hsum_k : (∑ k : K, cartanForm (graph M f K) (simpleRoot (atCopy f i k)) v) =
          (Fintype.card K : ℝ) * cartanForm (graph M f K) (simpleRoot (atCopy f i 0)) v := by
        simp_rw [hconst]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsc, one_mul, hsum_k] at hadj
      rw [hsc, one_mul]
      exact mul_left_cancel₀ hcard_pos.ne' hadj
  refine ⟨?_, ?_⟩
  · rw [sr_foldl_fibre_reflect l hnod hrow v, map_sub,
      sr_proj_list_sum_fibre l hrow (fun x => cartanForm (graph M f K) (simpleRoot x) v),
      hS, mul_assoc, mul_comm (cartanForm M (simpleRoot i) (proj f K v)), ← mul_assoc,
      mul_inv_cancel₀ hscale_pos.ne', one_mul, reflect_eq_sub_cartanForm]
  · intro hpos
    rw [sr_foldl_fibre_reflect l hnod hrow v, rootHeight_sub,
      sr_height_list_sum_fibre l (fun x => cartanForm (graph M f K) (simpleRoot x) v), hS]
    have hprod : 0 < scale K f i * cartanForm M (simpleRoot i) (proj f K v) :=
      mul_pos hscale_pos hpos
    linarith

private lemma sr_lift_word_uniform (p : Profile M (Fintype.card K) f) (w : List I) :
    ∃ W : List (Nodes f K), ∀ v : V (Nodes f K),
      proj f K (W.foldl (reflect (graph M f K)) v) = w.foldl (reflect M) (proj f K v) := by
  induction w with
  | nil => exact ⟨[], fun _ => rfl⟩
  | cons i rest ih =>
      obtain ⟨l, hl⟩ := fibre_uniform p i
      obtain ⟨W, hW⟩ := ih
      refine ⟨l ++ W, fun v => ?_⟩
      rw [List.foldl_append, hW, (hl v).1, List.foldl_cons]

private lemma sr_reflect_add {A : Type} (E : CoxeterMatrix A) (u v : V A) (i : A) :
    reflect E (u + v) i = reflect E u i + reflect E v i := by
  rw [reflect_eq_sub_cartanForm, reflect_eq_sub_cartanForm, reflect_eq_sub_cartanForm,
    cartanForm_add_right]
  module

private lemma sr_foldl_reflect_add {A : Type} (E : CoxeterMatrix A) (W : List A) (u v : V A) :
    W.foldl (reflect E) (u + v) = W.foldl (reflect E) u + W.foldl (reflect E) v := by
  induction W generalizing u v with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.foldl_cons, sr_reflect_add, ih]

private lemma sr_foldl_reflect_reverse {A : Type} (E : CoxeterMatrix A) (W : List A) (u : V A) :
    W.reverse.foldl (reflect E) (W.foldl (reflect E) u) = u := by
  induction W generalizing u with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih, reflect_involutive]

private lemma sr_foldl_reflect_inj {A : Type} (E : CoxeterMatrix A) (W : List A) {u v : V A}
    (h : W.foldl (reflect E) u = W.foldl (reflect E) v) : u = v := by
  have hrev := congrArg (W.reverse.foldl (reflect E)) h
  rwa [sr_foldl_reflect_reverse, sr_foldl_reflect_reverse] at hrev

private lemma sr_signed_move {A : Type} {E : CoxeterMatrix A} {a : V A}
    (m : a ∈ positiveRoots E) (l : List A) :
    l.foldl (reflect E) a ∈ positiveRoots E ∨ -(l.foldl (reflect E) a) ∈ positiveRoots E := by
  obtain ⟨j, w, rfl⟩ := m.2
  simpa only [List.foldl_append] using foldl_reflect_mem_roots E (w ++ l) j

private lemma sr_pos_of_proj_pos {i : I} {u : V (Nodes f K)} {c : ℝ} {W : List (Nodes f K)}
    (hu : u ∈ positiveRoots (graph M f K)) (hc : 0 < c)
    (hproj : proj f K (W.foldl (reflect (graph M f K)) u) = c • simpleRoot i) :
    W.foldl (reflect (graph M f K)) u ∈ positiveRoots (graph M f K) := by
  rcases sr_signed_move hu W with hp | hn
  · exact hp
  · exfalso
    have hnn := proj_nonneg hn.1 i
    rw [map_neg, Finsupp.neg_apply, hproj, Finsupp.smul_apply, smul_eq_mul,
      simpleRoot_eq_single, Finsupp.single_eq_same, mul_one] at hnn
    linarith

private lemma sr_eq_simpleRoot_of_proj_simple
    (p : Profile M (Fintype.card K) f) {i : I} {u : V (Nodes f K)} {c : ℝ}
    (hu : u ∈ positiveRoots (graph M f K))
    (hproj : proj f K u = c • simpleRoot i) :
    ∃ q : Nodes f K, u = simpleRoot q := by
  have hcard_pos : 0 < Fintype.card K := by
    rcases p.size with h2 | h3 <;> omega
  have : Nonempty K := Fintype.card_pos_iff.mp hcard_pos
  have hzero_off : ∀ q : Nodes f K, q.row ≠ i → u q = 0 := by
    intro q hne
    have h0 : proj f K u q.row = 0 := by
      rw [hproj, Finsupp.smul_apply, smul_eq_mul, simpleRoot_eq_single,
        Finsupp.single_apply, if_neg hne.symm, mul_zero]
    rw [proj_apply] at h0
    have hinv_ne : (scale K f q.row)⁻¹ ≠ 0 := inv_ne_zero (scalar_pos K f q.row).ne'
    have htot : total u q.row = 0 := (mul_eq_zero.mp h0).resolve_left hinv_ne
    have hle : u q ≤ total u q.row := total_ge hu.1 q
    have hge : 0 ≤ u q := hu.1 q
    linarith
  have hrow_supp : ∀ q ∈ u.support, q.row = i := by
    intro q hq
    by_contra hne
    exact Finsupp.mem_support_iff.mp hq (hzero_off q hne)
  have hnorm : cartanForm (graph M f K) u u = 2 := cartanForm_self_of_mem_positiveRoots hu
  have hcalc : cartanForm (graph M f K) u u = ∑ q ∈ u.support, 2 * (u q) ^ 2 := by
    unfold cartanForm Finsupp.sum
    refine Finset.sum_congr rfl fun q hq => ?_
    dsimp only
    rw [Finset.sum_eq_single q]
    · have hself : cartan (graph M f K) q q = 2 := by
        rw [← bilinear_simple, cartanForm_self_of_mem_positiveRoots (simpleRoot_mem_positiveRoots _ q)]
      rw [hself]
      ring
    · intro r hr hne
      have horth : cartan (graph M f K) q r = 0 := by
        rw [← bilinear_simple]
        exact sr_cartanForm_fibre_orth (hrow_supp q hq) (hrow_supp r hr) hne.symm
      rw [horth, mul_zero]
    · intro hnot
      exact absurd hq hnot
  have hsum_sq : ∑ q ∈ u.support, (u q) ^ 2 = 1 := by
    rw [hcalc, ← Finset.mul_sum] at hnorm
    linarith
  have hge_one : ∀ q ∈ u.support, (1 : ℝ) ≤ (u q) ^ 2 := by
    intro q hq
    have hpos : 0 < u q := lt_of_le_of_ne (hu.1 q) (Ne.symm (Finsupp.mem_support_iff.mp hq))
    obtain ⟨z, hz⟩ := positiveRoots_int_coords (simply M f K) hu q
    rw [hz] at hpos ⊢
    have hz1 : (1 : ℤ) ≤ z := by
      have hz0 : (0 : ℤ) < z := by exact_mod_cast hpos
      omega
    have hreal1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    nlinarith
  have hne0 : u ≠ 0 := ne_zero_of_mem_positiveRoots hu
  obtain ⟨q₀, hq₀⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have huniq : ∀ r ∈ u.support, r = q₀ := by
    intro r hr
    by_contra hne
    have hsub : ({q₀, r} : Finset (Nodes f K)) ⊆ u.support := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hq₀
      · exact (Finset.mem_singleton.mp hx') ▸ hr
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => sq_nonneg (u x))
    rw [Finset.sum_pair (Ne.symm hne), hsum_sq] at hle
    have h1 := hge_one q₀ hq₀
    have h2 := hge_one r hr
    linarith
  have hsupp_eq : u.support = {q₀} := by
    ext r
    constructor
    · intro hr
      exact Finset.mem_singleton.mpr (huniq r hr)
    · intro hr
      exact (Finset.mem_singleton.mp hr) ▸ hq₀
  rw [hsupp_eq, Finset.sum_singleton] at hsum_sq
  have hpos0 : 0 < u q₀ := lt_of_le_of_ne (hu.1 q₀) (Ne.symm (Finsupp.mem_support_iff.mp hq₀))
  have huq0 : u q₀ = 1 := by nlinarith
  refine ⟨q₀, ?_⟩
  ext r
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  by_cases hr : q₀ = r
  · subst hr
    simpa using huq0
  · rw [if_neg hr]
    by_contra hnz
    have hmem : r ∈ u.support := Finsupp.mem_support_iff.mpr hnz
    exact hr (huniq r hmem).symm

theorem same_ray {a : V I} {x y : V (Nodes f K)} {s t : ℝ}
    (p : Profile M (Fintype.card K) f)
    (ma : a ∈ positiveRoots M)
    (mx : x ∈ positiveRoots (graph M f K)) (my : y ∈ positiveRoots (graph M f K))
    (ox : Over (proj f K) a x) (oy : Over (proj f K) a y)
    (hs : 0 < s) (ht : 0 < t)
    (m : s • x + t • y ∈ positiveRoots (graph M f K)) :
    x = y := by
  obtain ⟨i, w, hw⟩ := ma.2
  have hback : w.reverse.foldl (reflect M) a = simpleRoot i := by
    rw [← hw, sr_foldl_reflect_reverse]
  obtain ⟨W, hW⟩ := sr_lift_word_uniform p w.reverse
  obtain ⟨tx, htx, hpx⟩ := ox
  obtain ⟨ty, hty, hpy⟩ := oy
  let x' := W.foldl (reflect (graph M f K)) x
  let y' := W.foldl (reflect (graph M f K)) y
  let z' := W.foldl (reflect (graph M f K)) (s • x + t • y)
  have hz_eq : z' = s • x' + t • y' := by
    dsimp only [z', x', y']
    rw [sr_foldl_reflect_add, foldl_reflect_smul, foldl_reflect_smul]
  have hpx' : proj f K x' = tx • simpleRoot i := by
    dsimp only [x']
    rw [hW x, hpx, foldl_reflect_smul, hback]
  have hpy' : proj f K y' = ty • simpleRoot i := by
    dsimp only [y']
    rw [hW y, hpy, foldl_reflect_smul, hback]
  have hpz' : proj f K z' = (s * tx + t * ty) • simpleRoot i := by
    rw [hz_eq, map_add, map_smul, map_smul, hpx', hpy']
    module
  have hx' : x' ∈ positiveRoots (graph M f K) := sr_pos_of_proj_pos mx htx hpx'
  have hy' : y' ∈ positiveRoots (graph M f K) := sr_pos_of_proj_pos my hty hpy'
  have hz' : z' ∈ positiveRoots (graph M f K) :=
    sr_pos_of_proj_pos m (add_pos (mul_pos hs htx) (mul_pos ht hty)) hpz'
  obtain ⟨px, hpx_eq⟩ := sr_eq_simpleRoot_of_proj_simple p hx' hpx'
  obtain ⟨py, hpy_eq⟩ := sr_eq_simpleRoot_of_proj_simple p hy' hpy'
  obtain ⟨pz, hpz_eq⟩ := sr_eq_simpleRoot_of_proj_simple p hz' hpz'
  have hcomb : (simpleRoot pz : V (Nodes f K)) = s • simpleRoot px + t • simpleRoot py := by
    rw [← hpz_eq, ← hpx_eq, ← hpy_eq, hz_eq]
  have hp_eq : px = py := by
    by_contra hne
    have h1 : (simpleRoot pz : V (Nodes f K)) px = s := by
      rw [hcomb, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, simpleRoot_eq_single, simpleRoot_eq_single,
        Finsupp.single_eq_same, Finsupp.single_apply, if_neg (Ne.symm hne)]
      ring
    have h2 : (simpleRoot pz : V (Nodes f K)) py = t := by
      rw [hcomb, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, simpleRoot_eq_single, simpleRoot_eq_single,
        Finsupp.single_eq_same, Finsupp.single_apply, if_neg hne]
      ring
    have hzx : pz = px := by
      by_contra hnz
      rw [simpleRoot_eq_single, Finsupp.single_apply, if_neg hnz] at h1
      linarith
    have hzy : pz = py := by
      by_contra hnz
      rw [simpleRoot_eq_single, Finsupp.single_apply, if_neg hnz] at h2
      linarith
    exact hne (hzx.symm.trans hzy)
  have hxy' : x' = y' := by rw [hpx_eq, hpy_eq, hp_eq]
  exact sr_foldl_reflect_inj (graph M f K) W hxy'

end Nodes

end Folding228

end
end

/-! ### Batch -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Relation
open scoped Classical
noncomputable section
namespace Gallery229

variable {J : Type} {G D : Set (V J)} {x y : BC G}

theorem ascending (f : G.Finite) (c : Confluent G) (r : Reach x) (t : Reach y)
    (h : x ≤ y) : PathUp x y := by
  obtain ⟨z,_,l,p⟩ := greatest_reachable f (c _ y.2.1 y.2.2.1)
  have e : y = z := le_antisymm (path_mono (p y t Set.Subset.rfl)) l
  exact e.symm ▸ p x r h

theorem batch_good (d : Reduced G)
    (a : ∀ u ∈ D, GoodSet G (insert u x.val))
    (p : ∀ u ∈ D, ∀ v ∈ D, ∀ s t : ℝ, 0 < s → 0 < t → s • u + t • v ∈ G → u = v) :
    GoodSet G (x.val ∪ D) := by
  have sub : D ⊆ G := fun u m => (a u m).1 (Set.mem_insert _ _)
  have inc (u) (m : u ∈ D) : insert u x.val ⊆ x.val ∪ D :=
    Set.insert_subset (.inr m) Set.subset_union_left
  refine ⟨Set.union_subset x.2.1 sub,strict_closed d (Set.union_subset x.2.1 sub) ?_,?_⟩
  · rintro u v (i|i) (j|j) s t l r h
    · exact .inl (x.2.2.1 _ _ i j s t l.le r.le h)
    · exact inc v j ((a v j).2.1 u v (Set.mem_insert_of_mem _ i)
        (Set.mem_insert _ _) s t l.le r.le h)
    · exact inc u i ((a u i).2.1 u v (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ j) s t l.le r.le h)
    · obtain rfl := p u i v j s t l r h
      exact inc u i ((a u i).2.1 _ _ (Set.mem_insert _ _)
        (Set.mem_insert _ _) s t l.le r.le h)
  rintro u v ⟨hu,nu⟩ ⟨hv,nv⟩ s t l r h
  refine ⟨h,?_⟩
  rintro (m|m)
  · exact (x.2.2.2 u v ⟨hu,fun j => nu (.inl j)⟩ ⟨hv,fun j => nv (.inl j)⟩ s t l r h).2 m
  exact ((a _ m).2.2 u v ⟨hu,fun j => nu (inc _ m j)⟩
    ⟨hv,fun j => nv (inc _ m j)⟩ s t l r h).2 (Set.mem_insert _ _)

theorem batch_path (f : G.Finite) (d : Reduced G) (w : Form J) (hw : ∀ u ∈ G, 0 < w u)
    (a : ∀ u ∈ D, GoodSet G (insert u x.val))
    (p : ∀ u ∈ D, ∀ v ∈ D, ∀ s t : ℝ, 0 < s → 0 < t → s • u + t • v ∈ G → u = v) :
    ∃ z : BC G, z.val = x.val ∪ D ∧ PathUp x z := by
  have sub : D ⊆ G := fun u m => (a u m).1 (Set.mem_insert _ _)
  obtain ⟨t,i⟩ := generic f d w hw
  refine sweep f x sub _ (i.mono sub) ?_
  intro b
  exact batch_good d (fun u m => a u m.1) (fun u m v n => p u m.1 v n.1)

end Gallery229

end
end

/-! ### Move -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I J K : Type} [Fintype K] {M : CoxeterMatrix I} {E : CoxeterMatrix J}
   (c : Cover K M E) {G : Set (V J)} {x y : BC G}

def Fixed (r : K → V J →ₗ[ℝ] V J) (S : Set (V J)) :=
  ∀ k, ∀ v ∈ S, r k v ∈ S

theorem reversible (k : K) :
    ∃ l, (∀ a, c.r l (c.r k a) = a) ∧ (∀ a, c.r k (c.r l a) = a) := by
  obtain ⟨l,h⟩ := c.inv k
  obtain ⟨t,g⟩ := c.inv l
  have i : Function.Injective (c.r l) := Function.LeftInverse.injective g
  exact ⟨l,h,fun a => i (h (c.r l a))⟩

theorem move_insert (g : Fixed c.r G) (f : Fixed c.r x.val) (k : K)
    {a : V J} (p : GoodSet G (insert a x.val)) :
    GoodSet G (insert (c.r k a) x.val) := by
  obtain ⟨l,e,h⟩ := reversible c k
  have iff (v : V J) : v ∈ insert (c.r k a) x.val ↔ c.r l v ∈ insert a x.val := by
    constructor
    · rintro (rfl|m)
      · rw [e]
        exact Set.mem_insert _ _
      exact Set.mem_insert_of_mem _ (f _ _ m)
    rintro (i|i)
    · exact .inl ((h v).symm.trans (congrArg (c.r k) i))
    exact Set.mem_insert_of_mem _ (h v ▸ f k _ i)
  refine ⟨Set.insert_subset (g _ _ (p.1 (Set.mem_insert _ _))) x.2.1,?_,?_⟩
  · intro u v i j s t r q m
    apply (iff _).mpr
    have d := g l _ m
    rw [map_add,map_smul,map_smul] at d ⊢
    exact p.2.1 _ _ ((iff _).mp i) ((iff _).mp j) _ _ r q d
  rintro u v ⟨mu,nu⟩ ⟨mv,nv⟩ s t r q m
  refine ⟨m,fun i => ?_⟩
  have d := g l _ m
  have w := (iff _).mp i
  rw [map_add,map_smul,map_smul] at d w
  exact (p.2.2 _ _ ⟨g _ _ mu,fun j => nu ((iff _).mpr j)⟩
    ⟨g _ _ mv,fun j => nv ((iff _).mpr j)⟩ _ _ r q d).2 w

theorem pull_fixed (X : Biclosed M) : Fixed c.r (c.up X).val := by
  rintro k v ⟨m,a,i,s,p,h⟩
  exact ⟨c.pos _ _ m,a,i,s,p,(c.fix k v).trans h⟩

theorem cut_fixed {S : Set (V J)} (g : Fixed c.r G) (f : Fixed c.r S) :
    Fixed c.r (S ∩ G) := fun k a m => ⟨f k a m.1,g k a m.2⟩

end Gallery229

end
end

/-! ### Jump -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I J K : Type} [Fintype K] {M : CoxeterMatrix I} {E : CoxeterMatrix J}
   (c : Cover K M E) {G : Set (V J)} {x y : BC G}

def Flat : Prop := ∀ a ∈ positiveRoots M, ∀ u ∈ positiveRoots E,
  ∀ v ∈ positiveRoots E, Over c.P a u → Over c.P a v → ∀ s t : ℝ,
  0 < s → 0 < t → s • u + t • v ∈ positiveRoots E → u = v

theorem jump (fl : Flat c) (sub : G ⊆ positiveRoots E) (f : G.Finite)
    (g : Fixed c.r G) (co : Confluent G) (ix : Fixed c.r x.val) (iy : Fixed c.r y.val)
    (rx : Reach x) (ry : Reach y) (le : x < y) :
    ∃ z : BC G, x < z ∧ z ≤ y ∧ Reach z ∧ Fixed c.r z.val ∧
      ∃ a ∈ positiveRoots M, ∀ u ∈ z.val, u ∉ x.val → Over c.P a u := by
  obtain ⟨w,⟨b,n,e⟩,path⟩ := (ascending f co rx ry le.le).cases_head.resolve_left le.ne
  have b1 : b ∈ w.val := e.symm ▸ Set.mem_insert _ _
  have by' : b ∈ y.val := path_mono path b1
  obtain ⟨a,A,q⟩ := c.root _ (sub (w.2.1 b1))
  let D := {u ∈ y.val | Over c.P a u ∧ GoodSet G (insert u x.val)}
  have bd : b ∈ D := ⟨by',q,e ▸ w.2⟩
  have act : Fixed c.r D := by
    rintro k v ⟨m,⟨t,t0,eq⟩,p⟩
    exact ⟨iy _ _ m,⟨t,t0,(c.fix k v).trans eq⟩,move_insert c g ix k p⟩
  have nice : ∀ u ∈ D, ∀ v ∈ D, ∀ s t : ℝ, 0 < s → 0 < t → s • u + t • v ∈ G → u = v :=
    fun u i v j s t l r h =>
      fl a A u (sub (y.2.1 i.1)) v (sub (y.2.1 j.1)) i.2.1 j.2.1 s t l r (sub h)
  obtain ⟨z,h,t⟩ := batch_path f (restrict_red (rooted_red E) sub)
    (altitude J) (fun u m => altitude_pos (M := E) u (sub m))
    (x := x) (fun _ m => m.2.2) nice
  have bz : b ∈ z.val := h.symm ▸ (show b ∈ x.val ∪ D from .inr bd)
  refine ⟨z,lt_of_le_not_ge (path_mono t) (fun r => n (r bz)),?_,rx.trans t,?_,a,A,?_⟩
  · intro v m
    rw [h] at m
    exact m.elim (fun i => le.le i) (fun i => i.1)
  · rw [h]
    rintro k v (m|m)
    · exact .inl (ix k v m)
    exact .inr (act k v m)
  · rw [h]
    exact fun _ m r => (m.resolve_left r).2.1

end Gallery229

end
end

/-! ### Split -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I J K : Type} [Fintype K] {M : CoxeterMatrix I} {E : CoxeterMatrix J}
   (c : Cover K M E) {G : Set (V J)} {x y : BC G}

theorem split (fl : Flat c) (sub : G ⊆ positiveRoots E) (f : G.Finite)
    (g : Fixed c.r G) (co : Confluent G) {x : BC G} (ix : Fixed c.r x.val) (iy : Fixed c.r y.val)
    (rx : Reach x) (ry : Reach y) (le : x ≤ y)
    {u v : V J} (i : u ∈ y.val) (j : v ∈ y.val)
    (nu : u ∉ x.val) (nv : v ∉ x.val)
    (apart : ∀ a ∈ positiveRoots M, Over c.P a u → Over c.P a v → False) :
    ∃ z : BC G, x ≤ z ∧ z ≤ y ∧ Fixed c.r z.val ∧ ¬(u ∈ z.val ↔ v ∈ z.val) := by
  obtain ⟨w,lt,h,r,l,a,m,d⟩ :=
    jump c fl sub f g co ix iy rx ry (lt_of_le_not_ge le (fun p => nu (p i)))
  have q : u ∉ w.val ∨ v ∉ w.val := by
    by_cases b : u ∈ w.val
    · exact .inr (fun b' => apart a m (d _ b nu) (d _ b' nv))
    exact .inl b
  by_cases e : u ∈ w.val ↔ v ∈ w.val
  · have n : u ∉ w.val := fun b => q.elim (fun t => t b) (fun t => t (e.mp b))
    obtain ⟨z,t,k,b,p⟩ := split fl sub f g co l iy r ry h i j n
      (fun z => n (e.mpr z)) apart
    exact ⟨z,le_trans lt.le t,k,b,p⟩
  exact ⟨w,lt.le,h,l,e⟩
termination_by G.ncard - x.val.ncard
decreasing_by
  have b := Set.ncard_lt_ncard (show x.val ⊂ w.val from lt) (f.subset w.2.1)
  have z := Set.ncard_le_ncard w.2.1 f
  omega

theorem distinct {a b : V I} {u v : V J} (ma : a ∈ positiveRoots M) (mb : b ∈ positiveRoots M)
    (ne : a ≠ b) (p : Over c.P a u) (q : Over c.P b v) :
    ∀ d ∈ positiveRoots M, Over c.P d u → Over c.P d v → False :=
  fun _ m l r => ne ((c.unique ma m p l).trans (c.unique m mb r q))

end Gallery229

end
end

/-! ### Between -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {J K : Type}
theorem between {R : Set (V J)} {X Y : BC R} {u v : V J}
    (r : K → V J →ₗ[ℝ] V J)
    (h : ∀ F ⊆ R, F.Finite → ∃ G : Set (V J), G ⊆ R ∧ F ⊆ G ∧
        ∃ z : BC G, X.val ∩ G ⊆ z.val ∧ z.val ⊆ Y.val ∧ Fixed r z.val ∧
        ¬(u ∈ z.val ↔ v ∈ z.val)) :
    ∃ Z : BC R, X ≤ Z ∧ Z ≤ Y ∧ Fixed r Z.val ∧ ¬(u ∈ Z.val ↔ v ∈ Z.val) := by
  let L := Finset (V J)
  let p : Ultrafilter L := Ultrafilter.of atTop
  have b : Exhausts p (stages R) R := standard R
  choose A a s z l m f n using fun j : L => h _ (b.1 j) (stage_finite R j)
  have e : Exhausts p A R := ⟨a,fun w t => (b.2 _ t).mono (fun j i => s j i)⟩
  refine ⟨vote e z,?_,?_,?_,?_⟩
  · intro w t
    change ∀ᶠ j in p.toFilter, w ∈ (z j).val
    exact (e.2 w (X.2.1 t)).mono (fun j i => l j ⟨t,i⟩)
  · intro w t
    obtain ⟨j,i⟩ := (show ∀ᶠ j in p.toFilter, w ∈ (z j).val from t).exists
    exact m j i
  · intro k w t
    change ∀ᶠ j in p.toFilter, _ at t ⊢
    exact t.mono (fun j i => f j k w i)
  · intro c
    obtain ⟨j,d⟩ := (agree e z (Set.finite_singleton v |>.insert u)).exists
    exact n j (((d u (Set.mem_insert _ _)).symm.trans c).trans (d v (by simp)))

end Gallery229

end
end

/-! ### Inv -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I J K : Type} [Fintype K] {M : CoxeterMatrix I} {E : CoxeterMatrix J}
   (c : Cover K M E) {G : Set (V J)} {x y : BC G}

theorem invariant_between [Fintype J] (fl : Flat c)
    (ht : ∀ k v, altitude J (c.r k v) = altitude J v)
    {X Y : Biclosed E} (le : X ≤ Y) (ix : c.Invariant X) (iy : c.Invariant Y)
    {u v : V J} (i : u ∈ Y.val) (j : v ∈ Y.val) (nu : u ∉ X.val) (nv : v ∉ X.val)
    (apart : ∀ a ∈ positiveRoots M, Over c.P a u → Over c.P a v → False) :
    ∃ Z : Biclosed E, X ≤ Z ∧ Z ≤ Y ∧ c.Invariant Z ∧ ¬(u ∈ Z.val ↔ v ∈ Z.val) := by
  apply between (X := X) (Y := Y) (u := u) (v := v) c.r
  intro F s t
  obtain ⟨H,d⟩ := (((t.insert u).insert v).image (altitude J)).bddAbove
  let G := cap E (altitude J) H
  have sub : G ⊆ positiveRoots E := fun _ h => h.1
  have g : Fixed c.r G := fun k b m =>
    ⟨c.pos _ _ m.1,(ht k b).le.trans m.2⟩
  have f := finite_cap c.sl H
  have co : Confluent G := (affine_polygon c.conn c.ps c.sl (altitude J)
    (altitude_pos (M := E)) H).confluent f (restrict_red (rooted_red E) sub)
  have a : u ∈ G := ⟨Y.2.1 i,d ⟨_,by simp,rfl⟩⟩
  have b : v ∈ G := ⟨Y.2.1 j,d ⟨_,by simp,rfl⟩⟩
  obtain ⟨z,l,r,h,n⟩ := split c fl sub f g co (x := cut X sub) (y := cut Y sub)
    (cut_fixed c g ix) (cut_fixed c g iy) (affine_access c.conn c.ps c.sl X sub f)
    (affine_access c.conn c.ps c.sl Y sub f) (cut_mono le sub) ⟨i,a⟩ ⟨j,b⟩
    (fun p => nu p.1) (fun p => nv p.1) apart
  refine ⟨G,sub,?_,z,l,fun _ m => (r m).1,h,n⟩
  exact fun w m => ⟨s m,d ⟨w,by simp [m],rfl⟩⟩

theorem uniform [Fintype J] {Z : Biclosed E} (g : c.Invariant Z)
    {a : V I} {u : V J} (ma : a ∈ positiveRoots M) (mu : u ∈ positiveRoots E)
    (p : Over c.P a u) : a ∈ c.push Z ↔ u ∈ Z.val := by
  constructor
  · rintro ⟨_,v,i,q⟩
    refine c.together g i i mu q q (show 0 < (1/2:ℝ) by norm_num)
      (show 0 < (1/2:ℝ) by norm_num) ?_
    rw [← add_smul,show (1/2:ℝ) + 1/2 = 1 by norm_num,one_smul]
    exact p
  exact fun h => ⟨ma,u,h,p⟩

end Gallery229

end
end

/-! ### Single -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I J K : Type} [Fintype K] {M : CoxeterMatrix I} {E : CoxeterMatrix J}
   (c : Cover K M E) {G : Set (V J)} {x y : BC G}

def Singles {I : Type} (M : CoxeterMatrix I) : Prop :=
  ∀ X Y : Biclosed M, X ⋖ Y → ∀ a ∈ Y.val, a ∉ X.val →
    ∀ b ∈ Y.val, b ∉ X.val → a = b

theorem single [Fintype J] (fl : Flat c)
    (ht : ∀ k v, altitude J (c.r k v) = altitude J v) : Singles M := by
  intro X Y cov a ma na b mb nb
  by_contra ne
  have A := Y.2.1 ma
  have B := Y.2.1 mb
  obtain ⟨u,i,p⟩ := c.sur a A
  obtain ⟨v,j,q⟩ := c.sur b B
  have le : c.up X ≤ c.up Y := by
    rintro w ⟨m,d,k,h⟩
    exact ⟨m,d,cov.1.le k,h⟩
  obtain ⟨Z,l,r,g,n⟩ := invariant_between c fl ht le (pull_fixed c X) (pull_fixed c Y)
    ((c.over_iff i A p).mpr ma) ((c.over_iff j B q).mpr mb)
    (fun m => na ((c.over_iff i A p).mp m)) (fun m => nb ((c.over_iff j B q).mp m))
    (distinct c A B ne p q)
  let W : Biclosed M := ⟨c.push Z,c.pushed g⟩
  have e : X ≤ W := by
    intro w m
    obtain ⟨d,k,h⟩ := c.sur w (X.2.1 m)
    exact ⟨X.2.1 m,d,l ⟨k,w,m,h⟩,h⟩
  have f : W ≤ Y := by
    rintro d ⟨m,w,k,h⟩
    exact (c.over_iff (Z.2.1 k) m h).mp (r k)
  apply cov.2 (c := W)
  · apply lt_of_le_not_ge e
    intro z
    apply n
    exact iff_of_false (fun m => na (z ((uniform c g A i p).mpr m)))
      (fun m => nb (z ((uniform c g B j q).mpr m)))
  · apply lt_of_le_not_ge f
    intro z
    exact n (iff_of_true ((uniform c g A i p).mp (z ma)) ((uniform c g B j q).mp (z mb)))

end Gallery229

end
end

/-! ### Plain -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I : Type} {M : CoxeterMatrix I}
def identity (cn : Connected M) (ps : IsPosSemidef M) (sl : IsSimplyLaced M) :
    Cover Unit M M where
  conn := cn
  ps := ps
  sl := sl
  P := LinearMap.id
  L := LinearMap.id
  r := fun _ => LinearMap.id
  root := fun x h => ⟨x,h,1,one_pos,(one_smul ℝ x).symm⟩
  sur := fun x h => ⟨x,h,1,one_pos,(one_smul ℝ x).symm⟩
  id := ⟨(),fun _ => rfl⟩
  inv := fun _ => ⟨(),fun _ => rfl⟩
  pos := fun _ _ h => h
  fix := fun _ _ => rfl
  rad := fun _ _ _ => rfl
  sum := by intro x; simp [mass]
  norm := by
    intro x h
    simp [mass,cartanForm_self_of_mem_positiveRoots h]

theorem simply_laced [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) : Singles M := by
  apply single (identity cn ps sl) _ (fun _ _ => rfl)
  rintro a m u i v j ⟨s,p,h⟩ ⟨t,q,k⟩ _ _ _ _ _
  exact ((rooted_red M).2 u i a m s p h).trans ((rooted_red M).2 v j a m t q k).symm

end Gallery229

end
end

/-! ### Through -/

section
open OMA.S_arxiv_2502_05875 Ind222.RankTwo Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I K : Type} [AddCommGroup K] [Fintype K] {M : CoxeterMatrix I}
open Folding228.Nodes

theorem alt_simple (i : I) : altitude I (simpleRoot i) = 1 := by
  change rootHeight (simpleRoot i) = 1
  simp [rootHeight,simpleRoot_eq_single,Finsupp.sum]

omit [Fintype K] in
theorem rot_ht (f : I → Bool) (k : K) (v : V (Nodes f K)) :
    altitude (Nodes f K) (rot f k v) = altitude (Nodes f K) v := by
  induction v using vector_induct with
  | z => simp
  | a x y i j => rw [map_add,map_add,map_add,i,j]
  | s i d => rw [map_smul,map_smul,map_smul,rot_simple,alt_simple,alt_simple]

theorem through [Fintype I] {f : I → Bool} (p : Profile M (Fintype.card K) f)
    (cn : Connected M) (ps : IsPosSemidef M) (sing : ∃ v, v ≠ 0 ∧ v ∈ radical M)
    (s : Safe M f K) : Singles M := by
  apply single (constructed p cn ps sing s (fibre p)) _ (rot_ht f)
  intro a m u i v j d e _ _ l r g
  exact same_ray p m i j d e l r g

end Gallery229

end
end

/-! ### Stars -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I : Type} {M : CoxeterMatrix I}
open Folding228.Nodes

theorem affine_single [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sg : ∃ v, v ≠ 0 ∧ v ∈ radical M) (sz : 3 ≤ Nat.card I) : Singles M := by
  by_cases sl : IsSimplyLaced M
  · exact simply_laced cn ps sl
  obtain ⟨d,f,h,b,e⟩ := Ind228.colors sz cn ps sg sl
  have : NeZero d := ⟨by omega⟩
  have p : Profile M (Fintype.card (ZMod d)) f := by
    rw [ZMod.card]
    exact ⟨h,b,e⟩
  rcases orient p cn ps sg with t|t
  · exact through p cn ps sg t
  exact through p.reverse cn ps sg t

theorem affine_covers [Finite I] (sz : 3 ≤ Nat.card I) (cn : Connected M)
    (ps : ∀ (J : Finset I) (t : ↥J → ℝ),
       0 ≤ ∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j)
    (sg : ∃ (J : Finset I) (t : ↥J → ℝ), t ≠ 0 ∧
       ∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j = 0) : Singles M := by
  let _ := Fintype.ofFinite I
  exact affine_single cn (form_ps M ps) (form_sing M sg) sz

end Gallery229

end
end

/-! ### Refine -/

section
namespace Refinement229

structure Exact {A B : Type} [Lattice A] (p : A → B) : Prop where
  join : ∀ {w x y z : A}, p w = p x → p y = p z → p (w ⊔ y) = p (x ⊔ z)
  meet : ∀ {w x y z : A}, p w = p x → p y = p z → p (w ⊓ y) = p (x ⊓ z)
  interval : ∀ x, ∃ l u : A, ∀ y, p y = p x ↔ l ≤ y ∧ y ≤ u
  joinSD : ∀ x y z, p (x ⊔ y) = p (x ⊔ z) → p (x ⊔ (y ⊓ z)) = p (x ⊔ y)
  meetSD : ∀ x y z, p (x ⊓ y) = p (x ⊓ z) → p (x ⊓ (y ⊔ z)) = p (x ⊓ y)

variable {A B C : Type} [CompleteLattice A] {p : A → B}

theorem Exact.recode (h : Exact p) (q : A → C)
    (same : ∀ a b, q a = q b ↔ p a = p b) : Exact q := by
  constructor
  · intro w x y z wx yz
    exact (same _ _).mpr (h.join ((same _ _).mp wx) ((same _ _).mp yz))
  · intro w x y z wx yz
    exact (same _ _).mpr (h.meet ((same _ _).mp wx) ((same _ _).mp yz))
  · intro x
    obtain ⟨l,u,b⟩ := h.interval x
    exact ⟨l,u,fun y => (same _ _).trans (b y)⟩
  · intro x y z e
    exact (same _ _).mpr (h.joinSD _ _ _ ((same _ _).mp e))
  · intro x y z e
    exact (same _ _).mpr (h.meetSD _ _ _ ((same _ _).mp e))

theorem Exact.realize (h : Exact p) (sur : Function.Surjective p) :
    ∃ (L : CompleteLattice B) (f : @CompleteLatticeHom A B _ L),
      (∀ a, f a = p a) ∧ Function.Surjective f := by
  choose v hv using sur
  choose bot top bounds using fun b => h.interval (v b)
  have cut (b : B) (x : A) : p x = b ↔ bot b ≤ x ∧ x ≤ top b := by
    simpa only [hv] using bounds b x
  have lu (b : B) : bot b ≤ top b := (le_trans ((cut b _).mp (hv b)).1 ((cut b _).mp (hv b)).2)
  have pl (b : B) : p (bot b) = b := (cut _ _).mpr ⟨le_rfl,lu b⟩
  have pu (b : B) : p (top b) = b := (cut _ _).mpr ⟨lu b,le_rfl⟩
  let : PartialOrder B := PartialOrder.lift top (Function.LeftInverse.injective pu)
  have m : Monotone p := by
    intro x y le
    have e : p (top (p x) ⊔ y) = p y :=
      (h.join (pu _) (rfl : p y = p y)).trans (congrArg p (sup_eq_right.mpr le))
    exact le_sup_left.trans ((cut _ _).mp e).2
  have gc : GaloisConnection p top := by
    intro x b
    exact ⟨fun le => ((cut (p x) x).mp rfl).2.trans le,
      fun le => (m le).trans (pu b).le⟩
  have gc' : GaloisConnection bot p := by
    intro b x
    refine ⟨fun le => (pl b).ge.trans (m le), fun le => ?_⟩
    have e : p (top b ⊓ x) = b := by
      have eq := h.meet (rfl : p (top b) = p (top b)) (pu (p x)).symm
      exact eq.trans ((congrArg p (inf_eq_left.mpr (show top b ≤ top (p x) from le))).trans (pu b))
    exact ((cut _ _).mp e).1.trans inf_le_right
  let : CompleteLattice B := (gc.toGaloisInsertion fun b => (pu b).ge).liftCompleteLattice
  exact ⟨inferInstance,
    { toFun := p
      map_sInf' := fun s => by rw [gc'.u_sInf,sInf_image]
      map_sSup' := fun s => by rw [gc.l_sSup,sSup_image] }, fun _ => rfl,fun b => ⟨_,hv b⟩⟩

theorem Exact.with_laws (h : Exact p) (sur : Function.Surjective p) :
    ∃ (L : CompleteLattice B), let _ := L
    ∃ f : CompleteLatticeHom A B, (∀ a, f a = p a) ∧ Function.Surjective f ∧
      (∀ x y z : B, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
      (∀ x y z : B, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y) := by
  obtain ⟨L,f,e,hf⟩ := h.realize sur
  let _ := L
  refine ⟨L,f,e,hf,?_,?_⟩
  · intro x y z
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    obtain ⟨c,rfl⟩ := hf z
    simp only [← map_sup,← map_inf]
    simpa only [e] using h.joinSD a b c
  · intro x y z
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    obtain ⟨c,rfl⟩ := hf z
    simp only [← map_inf,← map_sup]
    simpa only [e] using h.meetSD a b c

end Refinement229

namespace Refinement229

structure Wall {A : Type} [Lattice A] (P : A → Prop) (s : A → A) (a b : A) : Prop where
  up : ∀ x, P x ↔ a ≤ x
  down : ∀ x, ¬ P x ↔ x ≤ b
  inv : ∀ x, s (s x) = x
  flip : ∀ x, P (s x) ↔ ¬ P x
  mono : ∀ {x y}, (P x ↔ P y) → x ≤ y → s x ≤ s y
  cross : ∀ {x y}, ¬ P x → P y → x ≤ y → x ≤ s y
  jump : ∀ {x y}, ¬ P x → P y → x ⋖ y → s x = y

variable {A : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A}

namespace Wall

theorem cross' (w : Wall P s a b) {x y} (hx : ¬ P x) (hy : P y) (le : x ≤ y) :
    s x ≤ y := by
  have t := w.mono (show P x ↔ P (s y) by rw [w.flip]; simp [hx,hy]) (w.cross hx hy le)
  rwa [w.inv] at t

theorem dual (w : Wall P s a b) : Wall (A := Aᵒᵈ) (fun x => ¬P x) s b a := by
  constructor
  · exact w.down
  · intro x
    exact not_not.trans (w.up _)
  · exact w.inv
  · intro x
    exact not_congr (w.flip _)
  · intro x y he le
    exact w.mono (not_iff_not.mp he.symm) le
  · intro x y hx hy le
    exact w.cross' hy (not_not.mp hx) le
  · intro x y hx hy cov
    have e := w.jump hy (not_not.mp hx) (show @CovBy A _ y x from
      ⟨cov.1,fun {_} h g => cov.2 g h⟩)
    exact (congrArg s e).symm.trans (w.inv _)

theorem join_bit (w : Wall P s a b) (x y : A) : P (x ⊔ y) ↔ P x ∨ P y := by
  apply not_iff_not.mp
  rw [not_or,w.down,w.down,w.down,sup_le_iff]

theorem meet_bit (w : Wall P s a b) (x y : A) : P (x ⊓ y) ↔ P x ∧ P y := by
  rw [w.up,w.up,w.up,le_inf_iff]

theorem same_join (w : Wall P s a b) {x y} (h : P x ↔ P y) :
    s (x ⊔ y) = s x ⊔ s y := by
  have ex : P (x ⊔ y) ↔ P x := by rw [w.join_bit,← h,or_self]
  have ey := ex.trans h
  have dualbit : P (s (s x ⊔ s y)) ↔ P x := by
    rw [w.flip,w.join_bit,w.flip,w.flip,← h,or_self,not_not]
  refine le_antisymm ?_ (sup_le (w.mono ex.symm le_sup_left) (w.mono ey.symm le_sup_right))
  have sub : x ⊔ y ≤ s (s x ⊔ s y) := by
    have p : P (s x) ↔ P (s x ⊔ s y) := by rw [w.join_bit,w.flip,w.flip,← h,or_self]
    have q : P (s y) ↔ P (s x ⊔ s y) := by rw [w.join_bit,w.flip,w.flip,← h,or_self]
    exact sup_le (by simpa only [w.inv] using w.mono p le_sup_left)
      (by simpa only [w.inv] using w.mono q le_sup_right)
  simpa only [w.inv] using w.mono (ex.trans dualbit.symm) sub

theorem same_meet (w : Wall P s a b) {x y} (h : P x ↔ P y) :
    s (x ⊓ y) = s x ⊓ s y :=
  w.dual.same_join (x:=x) (y:=y) (not_congr h)

theorem jump_join (w : Wall P s a b) {y} (hy : ¬ P y) :
    s (a ⊔ y) = b ⊓ (a ⊔ y) := by
  let v := a ⊔ y
  have hv : P v := (w.up _).mpr le_sup_left
  have hn : ¬ P (b ⊓ v) := (w.down _).mpr inf_le_left
  have c : b ⊓ v ⋖ v := by
    refine ⟨lt_of_le_of_ne inf_le_right (fun e => hn (e.symm ▸ hv)),?_⟩
    intro z l g
    by_cases hz : P z
    · have yz : y ≤ z := (le_inf ((w.down _).mp hy) (show y ≤ v from le_sup_right)).trans l.le
      exact g.not_ge (sup_le ((w.up _).mp hz) yz)
    · exact l.not_ge (le_inf ((w.down _).mp hz) g.le)
  exact (congrArg s (w.jump hn hv c)).symm.trans (w.inv _)

theorem mixed_join (w : Wall P s a b) {x y} (hx : P x) (hy : ¬ P y) :
    s (x ⊔ y) = s x ⊔ (b ⊓ (a ⊔ y)) := by
  have p := w.same_join (x:=x) (y:=a ⊔ y)
    (iff_of_true hx ((w.up _).mpr le_sup_left))
  rwa [w.jump_join hy,← sup_assoc,sup_eq_left.mpr ((w.up _).mp hx)] at p

theorem mixed_join' (w : Wall P s a b) {x y} (hx : P x) (hy : ¬ P y) :
    s (x ⊔ y) = s x ⊔ (b ⊓ (x ⊔ y)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [w.mixed_join hx hy]
    exact sup_le_sup_left (inf_le_inf_left b
      (sup_le_sup_right ((w.up _).mp hx) y)) (s x)
  · exact w.mono (by rw [w.join_bit]; simp [hx]) le_sup_left
  · exact w.cross ((w.down _).mpr inf_le_left)
      ((w.join_bit _ _).mpr (Or.inl hx)) inf_le_right

end Wall
end Refinement229

namespace Refinement229

variable {A B : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A} {f : A → B}

theorem Exact.dual (h : Exact f) : Exact (A := Aᵒᵈ) (B := B) f := by
  refine ⟨h.meet,h.join,?_,h.meetSD,h.joinSD⟩
  intro x
  obtain ⟨l,u,bds⟩ := h.interval x
  exact ⟨u,l,fun y => (bds _).trans and_comm⟩

namespace Wall

theorem reflected_join (w : Wall P s a b) (h : Exact f)
    {x y x' y' : A} (xx : P x ↔ P x') (yy : P y ↔ P y')
    (fx : f x = f x') (fy : f y = f y')
    (sx : f (s x) = f (s x')) (sy : f (s y) = f (s y')) :
    f (s (x ⊔ y)) = f (s (x' ⊔ y')) := by
  by_cases hx : P x <;> by_cases hy : P y
  · rw [w.same_join (iff_of_true hx hy),
        w.same_join (iff_of_true (xx.mp hx) (yy.mp hy))]
    exact h.join sx sy
  · rw [w.mixed_join hx hy,w.mixed_join (xx.mp hx) (mt yy.mpr hy)]
    exact h.join sx (h.meet rfl (h.join rfl fy))
  · rw [sup_comm x y,sup_comm x' y',w.mixed_join hy hx,
        w.mixed_join (yy.mp hy) (mt xx.mpr hx)]
    exact h.join sy (h.meet rfl (h.join rfl fx))
  · rw [w.same_join (iff_of_false hx hy),
        w.same_join (iff_of_false (mt xx.mpr hx) (mt yy.mpr hy))]
    exact h.join sx sy

theorem reflected_joinSD (w : Wall P s a b) (h : Exact f) (x y z : A)
    (side : P (x ⊔ y) ↔ P (x ⊔ z)) (eq : f (x ⊔ y) = f (x ⊔ z))
    (se : f (s (x ⊔ y)) = f (s (x ⊔ z))) :
    f (s (x ⊔ (y ⊓ z))) = f (s (x ⊔ y)) := by
  have same (t : P y ↔ P z) (u : P x ↔ P y) :
      f (s (x ⊔ (y ⊓ z))) = f (s (x ⊔ y)) := by
    have e : P x ↔ P (y ⊓ z) := by rw [w.meet_bit,← t,and_self]; exact u
    rw [w.same_join e,w.same_meet t,w.same_join u]
    rw [w.same_join u,w.same_join (u.trans t)] at se
    exact h.joinSD _ _ _ se
  have base := h.joinSD x y z eq
  by_cases hx : P x
  · by_cases hy : P y
    · by_cases hz : P z
      · exact same (iff_of_true hy hz) (iff_of_true hx hy)
      · have ht : ¬P (y ⊓ z) := fun c => hz ((w.meet_bit _ _).mp c).2
        apply Eq.trans _ se.symm
        rw [w.mixed_join' hx ht,w.mixed_join' hx hz]
        exact h.join rfl (h.meet rfl (base.trans eq))
    · have ht : ¬P (y ⊓ z) := fun c => hy ((w.meet_bit _ _).mp c).1
      rw [w.mixed_join' hx ht,w.mixed_join' hx hy]
      exact h.join rfl (h.meet rfl base)
  · have t : P y ↔ P z := by simpa only [w.join_bit,hx,false_or] using side
    by_cases hy : P y
    · have hz := t.mp hy
      have ht := (w.meet_bit _ _).mpr ⟨hy,hz⟩
      rw [sup_comm x y,sup_comm x z,w.mixed_join hy hx,w.mixed_join hz hx] at se
      rw [sup_comm x _,sup_comm x y,w.mixed_join ht hx,w.mixed_join hy hx,w.same_meet t]
      rw [sup_comm (s y),sup_comm (s z)] at se
      rw [sup_comm (s y ⊓ s z),sup_comm (s y)]
      exact h.joinSD _ _ _ se
    · exact same t (iff_of_false hx hy)

end Wall
end Refinement229

namespace Refinement229

variable {A B : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A} {f : A → B}

namespace Wall

theorem clip (w : Wall P s a b) (h : Exact f) (x : A) :
    ∃ l u : A, (P l ↔ P x) ∧ (P u ↔ P x) ∧
      ∀ y : A, ((P y ↔ P x) ∧ f y = f x) ↔ l ≤ y ∧ y ≤ u := by
  obtain ⟨l,u,bds⟩ := h.interval x
  obtain ⟨lx,xu⟩ := (bds x).mp rfl
  by_cases hx : P x
  · refine ⟨a ⊔ l,u,iff_of_true ((w.up _).mpr le_sup_left) hx,
      iff_of_true ((w.up _).mpr (((w.up _).mp hx).trans xu)) hx,?_⟩
    intro y
    rw [bds,sup_le_iff,← w.up]
    tauto
  · refine ⟨l,b ⊓ u,iff_of_false ((w.down _).mpr (lx.trans ((w.down _).mp hx))) hx,
      iff_of_false ((w.down _).mpr inf_le_left) hx,?_⟩
    intro y
    rw [bds,le_inf_iff,← w.down]
    tauto

theorem refine_interval (w : Wall P s a b) (h : Exact f) (x : A) :
    ∃ l u : A, ∀ y : A, ((P y ↔ P x) ∧ f y = f x ∧ f (s y) = f (s x)) ↔ l ≤ y ∧ y ≤ u := by
  obtain ⟨l,u,_,_,one⟩ := w.clip h x
  obtain ⟨r,t,hr,ht,two⟩ := w.clip h (s x)
  refine ⟨l ⊔ s r,u ⊓ s t,?_⟩
  intro y
  rw [sup_le_iff,le_inf_iff]
  constructor
  · rintro ⟨side,e,g⟩
    have d : P (s y) ↔ P (s x) := by rw [w.flip,w.flip]; exact not_congr side
    obtain ⟨ly,yu⟩ := (one y).mp ⟨side,e⟩
    obtain ⟨ry,yt⟩ := (two (s y)).mp ⟨d,g⟩
    exact ⟨⟨ly,by simpa only [w.inv] using w.mono (hr.trans d.symm) ry⟩,
      yu,by simpa only [w.inv] using w.mono (d.trans ht.symm) yt⟩
  · rintro ⟨⟨ly,ry⟩,yu,yt⟩
    obtain ⟨side,e⟩ := (one y).mpr ⟨ly,yu⟩
    have a1 : P (s r) ↔ P x := by rw [w.flip,hr,w.flip,not_not]
    have a2 : P (s t) ↔ P x := by rw [w.flip,ht,w.flip,not_not]
    have g := (two (s y)).mpr ⟨by simpa only [w.inv] using w.mono (a1.trans side.symm) ry,
      by simpa only [w.inv] using w.mono (side.trans a2.symm) yt⟩
    exact ⟨side,e,g.2⟩

def observe (P : A → Prop) (s : A → A) (f : A → B) (x : A) : Prop × B × B :=
  (P x,f x,f (s x))

omit [Lattice A] in
theorem same_observe {x y : A} : observe P s f x = observe P s f y ↔
    (P x ↔ P y) ∧ f x = f y ∧ f (s x) = f (s y) := by simp [observe]

theorem refine_exact (w : Wall P s a b) (h : Exact f) : Exact (observe P s f) := by
  constructor
  · intro x x' y y' e t
    obtain ⟨xx,fx,sx⟩ := same_observe.mp e
    obtain ⟨yy,fy,sy⟩ := same_observe.mp t
    exact same_observe.mpr ⟨by rw [w.join_bit,w.join_bit,xx,yy], h.join fx fy,
      w.reflected_join h xx yy fx fy sx sy⟩
  · intro x x' y y' e t
    obtain ⟨xx,fx,sx⟩ := same_observe.mp e
    obtain ⟨yy,fy,sy⟩ := same_observe.mp t
    exact same_observe.mpr ⟨by rw [w.meet_bit,w.meet_bit,xx,yy],h.meet fx fy,
      w.dual.reflected_join h.dual (not_congr xx) (not_congr yy) fx fy sx sy⟩
  · intro x
    obtain ⟨l,u,g⟩ := w.refine_interval h x
    exact ⟨l,u,fun y => same_observe.trans (g y)⟩
  · intro x y z e
    obtain ⟨side,eq,se⟩ := same_observe.mp e
    refine same_observe.mpr ⟨?_,h.joinSD x y z eq,w.reflected_joinSD h x y z side eq se⟩
    rw [w.join_bit,w.join_bit] at side
    rw [w.join_bit,w.join_bit,w.meet_bit]
    tauto
  · intro x y z e
    obtain ⟨side,eq,se⟩ := same_observe.mp e
    refine same_observe.mpr ⟨?_,h.meetSD x y z eq,
      w.dual.reflected_joinSD h.dual x y z (not_congr side) eq se⟩
    rw [w.meet_bit,w.meet_bit] at side
    rw [w.meet_bit,w.meet_bit,w.join_bit]
    tauto

end Wall
end Refinement229

namespace Projection229

variable {A : Type*} [CompleteLattice A]

theorem semidistributive_of_strict (T : ℕ → Type)
    (sep : ∀ a b : A, a < b → ∃ (k : ℕ) (F : CompleteLattice (T k)),
      let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f a ≠ f b ∧
        (∀ x y z : T k, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
        (∀ x y z : T k, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) :
    ((∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
     (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) ∧
    (∀ x y : A, x ≠ y →
      ∃ (k : ℕ) (F : CompleteLattice (T k)), let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f x ≠ f y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y z eq
    by_contra bad
    have lt : x ⊔ (y ⊓ z) < x ⊔ y := lt_of_le_of_ne (sup_le_sup_left inf_le_left x) bad
    obtain ⟨k,F,f,_,ne,sd,_⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_sup,map_inf,map_sup]
    exact sd _ _ _ (by simpa only [map_sup] using congrArg f eq)
  · intro x y z eq
    by_contra bad
    have lt : x ⊓ y < x ⊓ (y ⊔ z) :=
      lt_of_le_of_ne (inf_le_inf_left x le_sup_left) (Ne.symm bad)
    obtain ⟨k,F,f,_,ne,_,sd⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_inf,map_inf,map_sup]
    exact (sd _ _ _ (by simpa only [map_inf] using congrArg f eq)).symm
  · intro x y ne
    by_cases h : x ≤ y
    · obtain ⟨k,F,f,hf,d,_⟩ := sep x y (lt_of_le_of_ne h ne)
      exact ⟨k,F,f,hf,d⟩
    · have lt : x ⊓ y < x := lt_of_le_of_ne inf_le_left fun e =>
        h (e ▸ (inf_le_right : x ⊓ y ≤ y))
      obtain ⟨k,F,f,hf,d,_⟩ := sep _ _ lt
      let _ := F
      refine ⟨k,F,f,hf,fun e => d ?_⟩
      rw [map_inf,e,inf_idem]

end Projection229

namespace Refinement229

variable {A B I : Type} [CompleteLattice A] {f : A → B}

theorem Exact.separate [Finite B] (h : Exact f) {x y : A} (ne : f x ≠ f y) :
    ∃ (k : ℕ) (F : CompleteLattice (Fin k)), let _ := F
      ∃ q : CompleteLatticeHom A (Fin k), Function.Surjective q ∧ q x ≠ q y ∧
        (∀ x y z : Fin k, F.sup x y = F.sup x z → F.sup x (F.inf y z) = F.sup x y) ∧
        (∀ x y z : Fin k, F.inf x y = F.inf x z → F.inf x (F.sup y z) = F.inf x y) := by
  let e := Finite.equivFin (Set.range f)
  let p : A → Fin (Nat.card (Set.range f)) := e ∘ Set.rangeFactorization f
  have s : Function.Surjective p := e.surjective.comp Set.rangeFactorization_surjective
  have same (a b : A) : p a = p b ↔ f a = f b :=
    e.injective.eq_iff.trans Subtype.ext_iff
  obtain ⟨L,q,g,sq,sd⟩ := (h.recode p same).with_laws s
  exact ⟨_,L,q,sq,fun t => ne ((same _ _).mp ((g x).symm.trans (t.trans (g y)))),sd⟩

theorem unit_exact : Exact (fun _ : A => ()) := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => ⟨⊥,⊤,fun y =>
    ⟨fun _ => ⟨bot_le,le_top⟩,fun _ => rfl⟩⟩,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem word_observation (P : I → A → Prop) (s : I → A → A)
    (a b : I → A) (walls : ∀ i, Wall (P i) (s i) (a i) (b i))
    (i : I) (w : List I) :
    ∃ (D : Type) (_ : Finite D) (p : A → D), Exact p ∧
      ∀ x y, p x = p y →
        (P i (w.foldl (fun u j => s j u) x) ↔ P i (w.foldl (fun u j => s j u) y)) := by
  induction w with
  | nil =>
    refine ⟨_,inferInstance,_,(walls i).refine_exact unit_exact,?_⟩
    exact fun _ _ e => (Wall.same_observe.mp e).1
  | cons j w ih =>
    obtain ⟨D,fin,p,h,r⟩ := ih
    refine ⟨_,inferInstance,_,(walls j).refine_exact h,?_⟩
    exact fun _ _ e => r _ _ (Wall.same_observe.mp e).2.2

theorem wall_criterion (P : I → A → Prop) (s : I → A → A)
    (a b : I → A) (walls : ∀ i, Wall (P i) (s i) (a i) (b i))
    (reach : ∀ x y : A, x < y → ∃ (i : I) (w : List I),
      ¬ (P i (w.foldl (fun u j => s j u) x) ↔ P i (w.foldl (fun u j => s j u) y))) :
    ((∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
     (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) ∧
    (∀ x y : A, x ≠ y →
      ∃ (k : ℕ) (F : CompleteLattice (Fin k)), let _ := F
      ∃ f : CompleteLatticeHom A (Fin k), Function.Surjective f ∧ f x ≠ f y) := by
  apply Projection229.semidistributive_of_strict Fin
  intro x y le
  obtain ⟨i,w,no⟩ := reach x y le
  obtain ⟨D,fin,p,h,r⟩ := word_observation P s a b walls i w
  exact h.separate (fun e => no (r x y e))

end Refinement229
noncomputable section

namespace Gallery229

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

private lemma reflect_involutive {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    reflect M (reflect M v i) i = v := by
  classical
  set s : ℝ := v.sum fun j z => z * cartan M j i
  have hsingle : s • simpleRoot i = Finsupp.single i s := by
    rw [simpleRoot_eq_single, Finsupp.smul_single', mul_one]
  have hsum : ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) = -s := by
    have hadd : (v - s • simpleRoot i).sum (fun j z => z * cartan M j i) =
        v.sum (fun j z => z * cartan M j i) +
        (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) := by
      rw [sub_eq_add_neg]
      exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hneg : (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) = -2 * s := by
      rw [hsingle, ← Finsupp.single_neg, Finsupp.sum_single_index (zero_mul _), cartan_diag]
      ring
    rw [hadd, hneg]
    change s + -2 * s = -s
    ring
  unfold reflect
  change (v - s • simpleRoot i) -
    ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) • simpleRoot i = v
  rw [hsum]
  simp [neg_smul, sub_eq_add_neg, add_assoc]

private lemma reflect_zero {I : Type*} (M : CoxeterMatrix I) (i : I) :
    reflect M 0 i = 0 := by
  simp [reflect]

private lemma foldl_reflect_ne_zero {I : Type*} (M : CoxeterMatrix I) :
    ∀ (w : List I) (v : RootSpace I), v ≠ 0 → w.foldl (reflect M) v ≠ 0
  | [], v, hv => hv
  | i :: w, v, hv => by
      refine foldl_reflect_ne_zero M w _ ?_
      intro h0
      apply hv
      have := congrArg (fun u => reflect M u i) h0
      simpa [reflect_involutive, reflect_zero] using this

private lemma ne_zero_of_mem_positiveRoots {I : Type*} {M : CoxeterMatrix I}
    {v : RootSpace I} (hv : v ∈ positiveRoots M) : v ≠ 0 := by
  classical
  rcases hv.2 with ⟨i, w, rfl⟩
  refine foldl_reflect_ne_zero M w _ ?_
  intro h0
  have h1 := congrArg (fun u : RootSpace I => u i) h0
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  norm_num at h1

private def botBiclosed {I : Type} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨∅, Set.empty_subset _, fun _ _ hu => hu.elim, by
    rw [Set.sdiff_empty]
    intro _ _ _ _ _ _ _ _ hr
    exact hr⟩

private def opp {I : Type} {M : CoxeterMatrix I} (x : Biclosed M) : Biclosed M :=
  ⟨positiveRoots M \ x.val, Set.sdiff_subset, x.property.2.2, by
    rw [Set.sdiff_sdiff_cancel_left x.property.1]
    exact x.property.2.1⟩

private lemma untouched {I : Type} (M : CoxeterMatrix I) (u : RootSpace I) {i j : I}
    (e : i ≠ j) : reflect M u j i = u i := by
  classical
  simp [reflect, Finsupp.sub_apply, simpleRoot_eq_single, e]

section Walls

open scoped Classical

variable {I : Type} {M : CoxeterMatrix I} {i : I} {v u : RootSpace I}
  {a b : ℝ} {X : Set (RootSpace I)} {x y : Biclosed M}

private def Away {I : Type} (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (v : RootSpace I), v ∈ positiveRoots M → v ≠ simpleRoot i →
    reflect M v i ∈ positiveRoots M

private lemma flip_simple (M : CoxeterMatrix I) (i : I) :
    reflect M (simpleRoot i) i = -simpleRoot i := by
  rw [reflect, simpleRoot_eq_single, Finsupp.sum_single_index (zero_mul _),
    cartan_diag, one_mul]
  module

private lemma neg_simple_out (M : CoxeterMatrix I) (i : I) :
    -simpleRoot i ∉ positiveRoots M := by
  intro h
  have g := h.1 i
  rw [Finsupp.neg_apply, simpleRoot_eq_single, Finsupp.single_eq_same] at g
  norm_num at g

private lemma never_simple (hv : v ∈ positiveRoots M) (i : I) :
    reflect M v i ≠ simpleRoot i := by
  intro eq
  have t := congrArg (fun u => reflect M u i) eq
  change reflect M (reflect M v i) i = reflect M (simpleRoot i) i at t
  rw [reflect_involutive, flip_simple] at t
  exact neg_simple_out M i (t ▸ hv)

private lemma reflect_pair (M : CoxeterMatrix I) (i : I)
    (u v : RootSpace I) (a b : ℝ) :
    reflect M (a • u + b • v) i = a • reflect M u i + b • reflect M v i := by
  have sm (v : RootSpace I) (a : ℝ) :
      (a • v).sum (fun j z => z * cartan M j i) =
        a • v.sum (fun j z => z * cartan M j i) := by
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.smul_sum]
    simp only [smul_eq_mul, mul_assoc]
  unfold reflect
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), sm, sm]
  simp only [smul_eq_mul]
  module

private lemma neg_ray_out {a : ℝ} (ha : 0 ≤ a) (M : CoxeterMatrix I) (i : I) :
    a • (-simpleRoot i) ∉ positiveRoots M := by
  intro h
  have g := h.1 i
  rw [Finsupp.smul_apply, Finsupp.neg_apply, simpleRoot_eq_single,
    Finsupp.single_eq_same, smul_eq_mul] at g
  have z : a = 0 := by linarith
  exact ne_zero_of_mem_positiveRoots h (by rw [z, zero_smul])

private def toggle (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) : Set (RootSpace I) :=
  {v | v ∈ positiveRoots M ∧ (v = simpleRoot i → simpleRoot i ∉ X) ∧
    (v ≠ simpleRoot i → reflect M v i ∈ X)}

private lemma toggle_on (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) :
    simpleRoot i ∈ toggle M i X ↔ simpleRoot i ∉ X :=
  ⟨fun h => h.2.1 rfl, fun h => ⟨simpleRoot_mem_positiveRoots M i,
    fun _ => h, fun g => (g rfl).elim⟩⟩

private lemma toggle_off (X : Set (RootSpace I)) (hv : v ∈ positiveRoots M)
    (ne : v ≠ simpleRoot i) : v ∈ toggle M i X ↔ reflect M v i ∈ X :=
  ⟨fun h => h.2.2 ne, fun h => ⟨hv, fun e => (ne e).elim, fun _ => h⟩⟩

private lemma toggle_compl (a : Away M) (i : I) (X : Set (RootSpace I)) :
    positiveRoots M \ toggle M i X = toggle M i (positiveRoots M \ X) := by
  ext v
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      simp only [Set.mem_sdiff, toggle_on, hv, true_and]
    · simp only [Set.mem_sdiff, toggle_off _ hv ne, hv, a i v hv ne, true_and]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv h.1)

private lemma toggle_mixed (p : Away M)
    (hc : ClosedInRoots (positiveRoots M) (positiveRoots M \ X))
    (hi : simpleRoot i ∉ X) (hv : v ∈ toggle M i X)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : a • simpleRoot i + b • v ∈ positiveRoots M) :
    a • simpleRoot i + b • v ∈ toggle M i X := by
  by_cases ne : a • simpleRoot i + b • v = simpleRoot i
  · rw [ne, toggle_on]
    exact hi
  rw [toggle_off _ hz ne]
  have hr := p i _ hz ne
  rw [reflect_pair, flip_simple] at hr ⊢
  have nb : b ≠ 0 := by
    intro e
    rw [e, zero_smul, add_zero] at hr
    exact neg_ray_out ha M i hr
  have nv : v ≠ simpleRoot i := by
    intro e
    rw [e, flip_simple, ← add_smul] at hr
    exact neg_ray_out (add_nonneg ha hb) M i hr
  by_contra no
  have e : b⁻¹ • (a • (-simpleRoot i) + b • reflect M v i) +
      (b⁻¹ * a) • simpleRoot i = reflect M v i := by
    rw [smul_add, inv_smul_smul₀ nb]
    module
  have z := hc _ _ ⟨hr, no⟩ ⟨simpleRoot_mem_positiveRoots M i, hi⟩ b⁻¹ (b⁻¹ * a)
    (inv_nonneg.mpr hb) (mul_nonneg (inv_nonneg.mpr hb) ha)
    (by rw [e]; exact p i v hv.1 nv)
  rw [e] at z
  exact z.2 (hv.2.2 nv)

private lemma toggle_closed (p : Away M)
    (sub : X ⊆ positiveRoots M) (h : ClosedInRoots (positiveRoots M) X)
    (hc : ClosedInRoots (positiveRoots M) (positiveRoots M \ X)) (i : I) :
    ClosedInRoots (positiveRoots M) (toggle M i X) := by
  intro u v hu hv a b ha hb hz
  by_cases eu : u = simpleRoot i
  · subst u
    exact toggle_mixed p hc (hu.2.1 rfl) hv ha hb hz
  by_cases ev : v = simpleRoot i
  · subst v
    rw [add_comm] at hz ⊢
    exact toggle_mixed p hc (hv.2.1 rfl) hu hb ha hz
  have ru := hu.2.2 eu
  have rv := hv.2.2 ev
  have ne : a • u + b • v ≠ simpleRoot i := by
    intro e
    have g := reflect_pair M i u v a b
    rw [e, flip_simple] at g
    apply neg_simple_out M i
    refine ⟨?_, ?_⟩
    · intro j
      rw [g, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg ha ((sub ru).1 j)) (mul_nonneg hb ((sub rv).1 j))
    · exact ⟨i, [i], flip_simple M i⟩
  rw [toggle_off _ hz ne, reflect_pair]
  exact h _ _ ru rv a b ha hb (by rw [← reflect_pair]; exact p i _ hz ne)

private def turn (p : Away M) (i : I) (x : Biclosed M) : Biclosed M := by
  refine ⟨toggle M i x.val, fun _ h => h.1, toggle_closed p x.2.1 x.2.2.1 x.2.2.2 i, ?_⟩
  rw [toggle_compl p]
  apply toggle_closed p Set.sdiff_subset x.2.2.2
  rw [Set.sdiff_sdiff_cancel_left x.2.1]
  exact x.2.2.1

private lemma turn_turn (p : Away M) (i : I) (x : Biclosed M) :
    turn p i (turn p i x) = x := by
  apply Subtype.ext
  ext v
  change v ∈ toggle M i (toggle M i x.val) ↔ _
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      rw [toggle_on, toggle_on, not_not]
    · rw [toggle_off _ hv ne, toggle_off _ (p i v hv ne) (never_simple hv i),
        reflect_involutive]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv (x.2.1 h))

private lemma turn_mono (p : Away M) (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : (turn p i x).val ⊆ (turn p i y).val :=
  fun _ h => ⟨h.1, fun e a => h.2.1 e (side.mpr a), fun e => sub (h.2.2 e)⟩

private lemma turn_cross (p : Away M) (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : x.val ⊆ (turn p i y).val := by
  intro v hv
  have ne : v ≠ simpleRoot i := fun e => hx (e ▸ hv)
  have hr := x.2.1 hv
  have hp := p i v hr ne
  apply (toggle_off _ hr ne).mpr
  let c := v.sum fun j z => z * cartan M j i
  rcases le_total c 0 with hc | hc
  · have eq : (1 : ℝ) • v + (-c) • simpleRoot i = reflect M v i := by
      rw [one_smul, neg_smul, ← sub_eq_add_neg]
      rfl
    rw [← eq]
    exact y.2.2.1 _ _ (sub hv) hy _ _ zero_le_one (neg_nonneg.mpr hc) (eq.symm ▸ hp)
  · apply sub
    by_contra no
    have eq : (1 : ℝ) • reflect M v i + c • simpleRoot i = v := by
      rw [one_smul, reflect, sub_add_cancel]
    have h := x.2.2.2 _ _ ⟨hp, no⟩ ⟨simpleRoot_mem_positiveRoots M i, hx⟩ _ _
      zero_le_one hc (by rw [eq]; exact hr)
    rw [eq] at h
    exact h.2 hv

private lemma turn_up (p : Away M) (i : I) (x : Biclosed M) :
    simpleRoot i ∈ x.val ↔ (turn p i (botBiclosed M)).val ⊆ x.val := by
  constructor
  · intro hx v hv
    by_cases ne : v = simpleRoot i
    · exact ne.symm ▸ hx
    · exact False.elim (hv.2.2 ne)
  · intro sub
    exact sub ((toggle_on M i _).mpr (show simpleRoot i ∉ (botBiclosed M).val by simp [botBiclosed]))

private theorem wall_away {J : Type} (D : CoxeterMatrix J) : Away D := by
  classical
  intro i v h ne
  obtain ⟨j,w,e⟩ := h.2
  have t : (w ++ [i]).foldl (reflect D) (simpleRoot j) ∈ positiveRoots D ∨
      -((w ++ [i]).foldl (reflect D) (simpleRoot j)) ∈ positiveRoots D :=
    Ind226.foldl_reflect_mem_roots D (w ++ [i]) j
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil,e] at t
  rcases t with p|n
  · exact p
  have z (k) (l : k ≠ i) : v k = 0 := by
    have d := n.1 k
    rw [Finsupp.neg_apply,untouched _ _ l] at d
    exact le_antisymm (by linarith) (h.1 k)
  have f : v = v i • simpleRoot i := by
    ext k
    rw [Finsupp.smul_apply,simpleRoot_eq_single,Finsupp.single_apply,smul_eq_mul]
    by_cases q : i = k
    · simp [q]
    simp [q,z k (Ne.symm q)]
  have nz : 0 < v i := (h.1 _).lt_of_ne (by
    intro g
    apply ne_zero_of_mem_positiveRoots h
    simpa [← g] using f)
  exact (ne ((Mosaic228.rooted_red D).2 _ h _ (simpleRoot_mem_positiveRoots D i) _ nz f)).elim

end Walls

private def topBiclosed {I : Type*} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨positiveRoots M, Set.Subset.rfl, by
    intro _ _ _ _ _ _ _ _ hr; exact hr,
    by
      intro u _ hu; exact False.elim (hu.2 hu.1)⟩

section
open Refinement229
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {i : I}

def SimpleSteps (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (x y : Biclosed M), simpleRoot i ∉ x.val → simpleRoot i ∈ y.val →
    x ⋖ y → ∀ v ∈ y.val, v ≠ simpleRoot i → v ∈ x.val

theorem turn_step (p : Away M) (c : SimpleSteps M)
    (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (h : x ⋖ y) : turn p i x = y := by
  have cr := turn_cross p hx hy (show x.val ⊆ y.val from h.1.le)
  have flip : simpleRoot i ∈ (turn p i y).val ↔ simpleRoot i ∉ y.val := toggle_on M i _
  have g : (turn p i x).val ⊆ y.val := by
    have h' := turn_mono p (show simpleRoot i ∈ x.val ↔ simpleRoot i ∈ (turn p i y).val
      by rw [flip]; simp [hx,hy]) cr
    rwa [turn_turn] at h'
  apply Subtype.ext
  apply Set.Subset.antisymm g
  intro v hv
  by_cases ne : v = simpleRoot i
  · subst v
    exact (toggle_on M i _).mpr hx
  have t := c i x y hx hy h
  have rv := (cr (t v hv ne)).2.2 ne
  exact (toggle_off _ (y.2.1 hv) ne).mpr (t _ rv (never_simple (y.2.1 hv) i))

theorem turn_down (p : Away M) (i : I) (x : Biclosed M) :
    simpleRoot i ∉ x.val ↔ x.val ⊆ (turn p i (topBiclosed M)).val := by
  constructor
  · intro hx v hv
    have ne : v ≠ simpleRoot i := fun e => hx (e ▸ hv)
    exact (toggle_off _ (x.2.1 hv) ne).mpr (p i v (x.2.1 hv) ne)
  · intro sub hx
    exact ((toggle_on M i _).mp (sub hx)) (simpleRoot_mem_positiveRoots M i)

theorem root_wall (p : Away M) (c : SimpleSteps M) (L : Lattice (Biclosed M))
    (ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val) (i : I) :
    @Wall (Biclosed M) L (fun x => simpleRoot i ∈ x.val) (turn p i)
      (turn p i (botBiclosed M)) (turn p i (topBiclosed M)) := by
  refine ⟨fun x => (turn_up p i x).trans (ord _ _).symm,
    fun x => (turn_down p i x).trans (ord _ _).symm,
    turn_turn p i,fun x => toggle_on M i _,
    fun {_ _} side sub => (ord _ _).mpr (turn_mono p side ((ord _ _).mp sub)),
    fun {_ _} hx hy sub => (ord _ _).mpr (turn_cross p hx hy ((ord _ _).mp sub)),?_⟩
  intro x y hx hy h
  have lt (x y : Biclosed M) : L.lt x y ↔ x < y := by
    rw [L.lt_iff_le_not_ge,ord,ord,lt_iff_le_not_ge]
    rfl
  exact turn_step p c hx hy
    ⟨(lt _ _).mp h.1, fun {_} t g => h.2 ((lt _ _).mpr t) ((lt _ _).mpr g)⟩

theorem follow (p : Away M) (i : I) (w : List I) (x y : Biclosed M)
    (test : ∀ (j : I) (t : List I),
      simpleRoot j ∈ (t.foldl (fun u k => turn p k u) x).val ↔
      simpleRoot j ∈ (t.foldl (fun u k => turn p k u) y).val)
    (pos : w.foldl (reflect M) (simpleRoot i) ∈ positiveRoots M) :
    w.foldl (reflect M) (simpleRoot i) ∈ x.val ↔
      w.foldl (reflect M) (simpleRoot i) ∈ y.val := by
  induction w using List.reverseRecOn generalizing x y with
  | nil => exact test i []
  | append_singleton w k ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at pos ⊢
    let u := w.foldl (reflect M) (simpleRoot i)
    by_cases ne : reflect M u k = simpleRoot k
    · change reflect M u k ∈ x.val ↔ reflect M u k ∈ y.val
      rw [ne]
      exact test k []
    have hu := p k _ pos ne
    rw [reflect_involutive] at hu
    have nu := never_simple pos k
    rw [reflect_involutive] at nu
    have t := ih (turn p k x) (turn p k y) (fun j t => test j (k :: t)) hu
    exact (toggle_off x.val hu nu).symm.trans (t.trans (toggle_off y.val hu nu))

theorem reach (p : Away M) (h : x.val ⊂ y.val) :
    ∃ (j : I) (t : List I),
      ¬ (simpleRoot j ∈ (t.foldl (fun u k => turn p k u) x).val ↔
         simpleRoot j ∈ (t.foldl (fun u k => turn p k u) y).val) := by
  obtain ⟨_,v,hy,hx⟩ := Set.ssubset_iff_exists.mp h
  have pos := y.2.1 hy
  obtain ⟨i,w,e⟩ := pos.2
  by_contra! no
  subst v
  exact hx ((follow p i w x y no pos).mpr hy)

theorem consequences (p : Away M) (c : SimpleSteps M) (L : CompleteLattice (Biclosed M))
    (ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val) :
    @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  apply @wall_criterion (Biclosed M) I L (fun i x => simpleRoot i ∈ x.val)
    (turn p) (fun i => turn p i (botBiclosed M)) (fun i => turn p i (topBiclosed M))
    (root_wall p c L.toLattice ord)
  intro x y le
  apply reach p
  rwa [L.lt_iff_le_not_ge,ord,ord] at le

theorem profinite (h : Singles M) (j : Windows227.ExactJoins (positiveRoots M)) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  have lub (S : Set (Biclosed M)) : ∃ v, IsLUB S v := by
    obtain ⟨v,l,_⟩ := j S
    exact ⟨v,l⟩
  choose top good using lub
  let : SupSet (Biclosed M) := ⟨top⟩
  let L := completeLatticeOfSup (Biclosed M) good
  have one : SimpleSteps M := by
    intro k a b n m p w q e
    by_contra g
    exact e (h a b p _ q g _ m n)
  have ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val := fun _ _ => Iff.rfl
  exact ⟨L,ord,consequences (wall_away M) one L ord⟩

end
end Gallery229
end
end

/-! ### Affine -/

section
open OMA.S_arxiv_2502_05875 Windows227 Mosaic228 Folding228 Relation Filter
open scoped Classical
noncomputable section
namespace Gallery229

open Ind226 Ind227 Ind228
variable {I : Type} {M : CoxeterMatrix I}
open Folding228.Nodes Refinement229

theorem affine_complete [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sg : ∃ v, v ≠ 0 ∧ v ∈ radical M) (sz : 3 ≤ Nat.card I) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L :=
  profinite (affine_single cn ps sg sz) (weighted cn ps sg sz)

theorem simply_laced_complete [Fintype I] (cn : Connected M) (ps : IsPosSemidef M)
    (sl : IsSimplyLaced M) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L :=
  profinite (simply_laced cn ps sl) (exact_join cn ps sl)

end Gallery229

end
end

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H3_R1.H1 := by
  intro T _ sz D cn ps sg
  let _ := Fintype.ofFinite T
  exact Gallery229.affine_complete (M := D) cn
    (Folding228.Nodes.form_ps D ps) (Folding228.Nodes.form_sing D sg) sz
