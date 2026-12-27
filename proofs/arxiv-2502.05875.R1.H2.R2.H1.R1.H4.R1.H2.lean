import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1

/-!
# Rank-Three Signed Quadrangle Descent Leaf (H2)

Proves `OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1.H2`: in any rank-3 Coxeter system,
failure of finite strict linear separation for biclosed sets produces a normalized,
full-spanning, reflection-descended pure `2 + 2` diagonal X-crossing quadrangle.

Joint work of the independent researcher (signed-quadrangle equivalence, `1+3 -> 2+2`
reflection elimination, bounded-height finiteness via `large_pair`, and `2+2`
reflection-descent minimization) and the theoretical researcher (finite-rank Tits
representation, wall toggle, and height descent).
-/

noncomputable section

namespace H2Quad230

open CoxeterSystem Finset OMA.S_arxiv_2502_05875

/-! ### Part 1. Basic Root Properties in `OMA.S_arxiv_2502_05875` -/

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

/-! ### Part 2. Finite-Rank Tits Geometric Representation -/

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

/-! ### Part 3. Simple wall involutions -/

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

private lemma mem_turn (p : Away M) (i : I) (a : Biclosed M)
    (hu : u ∈ positiveRoots M) (ne : u ≠ simpleRoot i) :
    reflect M u i ∈ (turn p i a).val ↔ u ∈ a.val := by
  change _ ∈ toggle M i a.val ↔ _
  rw [toggle_off _ (p i u hu ne) (never_simple hu i), reflect_involutive]

private lemma shift_diff (p : Away M) (i : I) {u : Biclosed M}
    (hu : v ∈ u.val) (hx : v ∉ x.val) (ne : v ≠ simpleRoot i) :
    reflect M v i ∈ (turn p i u).val ∧ reflect M v i ∉ (turn p i x).val := by
  have hv := u.2.1 hu
  exact ⟨(mem_turn p i u hv ne).mpr hu, fun h => hx ((mem_turn p i x hv ne).mp h)⟩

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

private theorem finite_away [Fintype I] (M : CoxeterMatrix I) : Away M := by
  intro i v hv ne
  let cs := M.toCoxeterSystem
  obtain ⟨j, w, eq⟩ := hv.2
  have rep : titsRep cs (cs.wordProd w.reverse) (Pi.single j (1 : ℝ)) = (v : I → ℝ) := by
    rw [← eq, coe_word, coe_simple]
  have sign := titsRep_root_pos_or_neg cs (cs.simple i * cs.wordProd w.reverse) j
  rw [map_mul, Module.End.mul_apply, rep, titsRep_simple] at sign
  rcases sign with pos | neg
  · refine ⟨?_, ?_⟩
    · rw [coe_reflect]
      exact pos.1
    · exact ⟨j, w ++ [i], by rw [List.foldl_append, eq]; rfl⟩
  · have vp : IsPosVec (v : I → ℝ) :=
      ⟨hv.1, fun e => ne_zero_of_mem_positiveRoots hv (Finsupp.ext (fun k => congrFun e k))⟩
    have norm := bilinForm_root cs (cs.wordProd w.reverse) j
    rw [rep] at norm
    obtain ⟨c, hc, he⟩ := eq_smul_single_of_pos_of_sRefl_neg M vp neg
    rw [he] at norm
    simp [bilinForm, Pi.single_apply, bilin_smul, bilin_single, cEntry_self] at norm
    have one : c = 1 := by nlinarith
    rw [one, one_smul, ← coe_simple] at he
    exact (ne (Finsupp.ext (fun k => congrFun he k))).elim

end Walls

/-! ### Part 4. Height Descent and Simple Root in Every Nonempty Biclosed Set -/

section HeightDescent

open scoped Classical

variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {v : RootSpace I}

private def ht (v : RootSpace I) : ℝ := ∑ i : I, v i

private lemma norm_one (hv : v ∈ positiveRoots M) :
    ∑ i : I, v i * bilin M i v = 1 := by
  obtain ⟨i, w, rfl⟩ := hv.2
  change bilinForm M _ _ = _
  rw [coe_word, coe_simple]
  exact bilinForm_root M.toCoxeterSystem _ _

private lemma ht_reflect (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    ht (reflect M v i) = ht v - 2 * bilin M i v := by
  unfold ht
  rw [coe_reflect, sRefl_apply]
  simp [Pi.single_apply, Finset.sum_sub_distrib]

private lemma ht_pos (hv : v ∈ positiveRoots M) : 0 < ht v := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hv)
  exact Finset.sum_pos' (fun i _ => hv.1 i)
    ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hv.1 j) (Ne.symm (Finsupp.mem_support_iff.mp hj))⟩

private lemma ht_simple (i : I) : ht (simpleRoot i) = 1 := by
  simp [ht, simpleRoot_eq_single, Finsupp.single_apply]

private lemma pairing_le (M : CoxeterMatrix I) (hv : ∀ i, 0 ≤ v i) (i : I) :
    bilin M i v ≤ v i := by
  have g : ∀ j ∈ Finset.univ, cEntry M i j * v j ≤ if j = i then v i else 0 := by
    intro j _
    by_cases h : j = i
    · simp [h, cEntry_self]
    · rw [if_neg h]
      exact mul_nonpos_of_nonpos_of_nonneg (cEntry_nonpos_of_ne M (Ne.symm h)) (hv _)
  simpa only [bilin, Finset.sum_ite_eq', Finset.mem_univ, if_true] using Finset.sum_le_sum g

private lemma ht_lower (hv : v ∈ positiveRoots M) : 1 ≤ ht v := by
  have g : 1 ≤ ht v * ht v := by
    calc 1 = ∑ i, v i * bilin M i v := (norm_one hv).symm
      _ ≤ ∑ i, v i * ht v := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv.1 i)
        exact (pairing_le M hv.1 i).trans (Finset.single_le_sum (fun j _ => hv.1 j) hi)
      _ = ht v * ht v := by rw [← Finset.sum_mul]; rfl
  nlinarith [ht_pos hv]

private lemma large_pair (hv : v ∈ positiveRoots M) :
    ∃ i, 1 ≤ ht v * bilin M i v := by
  by_contra! h
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hv)
  have kp := lt_of_le_of_ne (hv.1 k) (Ne.symm (Finsupp.mem_support_iff.mp hk))
  have g : ∑ i, (ht v * bilin M i v) * v i < ht v := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_of_le_one_left (hv.1 _) (h _).le
    · exact ⟨k, Finset.mem_univ _, mul_lt_of_lt_one_left kp (h _)⟩
  have eq : ∑ i, (ht v * bilin M i v) * v i = ht v := by
    conv_lhs => arg 2; ext i; rw [mul_assoc, mul_comm (bilin M i v)]
    rw [← Finset.mul_sum, norm_one hv, mul_one]
  exact g.ne eq


end HeightDescent

/-! ### Part 5. Finite Gordan Separation, 4-Term Zero-Sum Minimum, and Circuit Dimension -/

section Circuits

open scoped Classical

variable {I : Type} {M : CoxeterMatrix I}

private def Signed (x : Biclosed M) : Set (RootSpace I) :=
  x.val ∪ (fun z => -z) '' (positiveRoots M \ x.val)

private def complBiclosed (x : Biclosed M) : Biclosed M :=
  ⟨positiveRoots M \ x.val, Set.sdiff_subset, x.property.2.2, by
    rw [Set.sdiff_sdiff_cancel_left x.property.1]
    exact x.property.2.1⟩

private lemma sdiff_complBiclosed_val (x : Biclosed M) :
    positiveRoots M \ (complBiclosed x).val = x.val :=
  Set.sdiff_sdiff_cancel_left x.property.1

private lemma positiveRoots_smul_eq [Fintype I] {u v : RootSpace I}
    (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M)
    {c : ℝ} (hc : 0 < c) (h : c • u = v) : c = 1 ∧ u = v := by
  have hnorm_u : bilinForm M (u : I → ℝ) (u : I → ℝ) = 1 := by
    obtain ⟨i, w, rfl⟩ := hu.2
    rw [coe_word, coe_simple]
    exact bilinForm_root M.toCoxeterSystem _ _
  have hnorm_v : bilinForm M (v : I → ℝ) (v : I → ℝ) = 1 := by
    obtain ⟨i, w, rfl⟩ := hv.2
    rw [coe_word, coe_simple]
    exact bilinForm_root M.toCoxeterSystem _ _
  have hscale : bilinForm M (c • (u : I → ℝ)) (c • (u : I → ℝ)) =
      c * c * bilinForm M (u : I → ℝ) (u : I → ℝ) := by
    unfold bilinForm
    simp only [Pi.smul_apply, smul_eq_mul, bilin_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hce : (c • (u : I → ℝ)) = (v : I → ℝ) := by
    ext i
    simpa [Pi.smul_apply, Finsupp.smul_apply] using congrArg (fun z : RootSpace I => z i) h
  rw [hce, hnorm_v, hnorm_u, mul_one] at hscale
  have hc1 : c = 1 := by nlinarith
  refine ⟨hc1, ?_⟩
  rw [hc1, one_smul] at h
  exact h

private lemma exists_pos_zero_sum_of_no_strict_finite {U : Set (RootSpace I)} (hfin : U.Finite)
    (hno : ¬ ∃ g₀ : RootSpace I →ₗ[ℝ] ℝ, ∀ u ∈ U, 0 < g₀ u) :
    ∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
      s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
      ∑ u ∈ s, w u • u = 0 := by
  let s₀ : Finset (RootSpace I) := hfin.toFinset
  let J : Finset I := s₀.biUnion (fun u => u.support)
  let restrict : RootSpace I →ₗ[ℝ] (↥J → ℝ) :=
    { toFun := fun v j => v j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmem0 : (0 : ↥J → ℝ) ∈ convexHull ℝ (restrict '' U) := by
    by_contra hnot
    have hcomp : IsCompact (convexHull ℝ (restrict '' U)) :=
      (hfin.image restrict).isCompact_convexHull ℝ
    obtain ⟨f, c, hc0, hcb⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (restrict '' U)) hcomp.isClosed hnot
    rw [map_zero] at hc0
    refine hno ⟨f.toLinearMap.comp restrict, fun u hu => ?_⟩
    have hru : restrict u ∈ convexHull ℝ (restrict '' U) :=
      subset_convexHull ℝ (restrict '' U) ⟨u, hu, rfl⟩
    exact hc0.trans (hcb _ hru)
  rw [← LinearMap.image_convexHull] at hmem0
  obtain ⟨v, hv, hrv0⟩ := hmem0
  have hs₀_eq : (↑s₀ : Set (RootSpace I)) = U := hfin.coe_toFinset
  rw [← hs₀_eq, Finset.mem_convexHull'] at hv
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hv
  have hv0 : v = 0 := by
    ext i
    by_cases hi : i ∈ J
    · exact congrFun hrv0 ⟨i, hi⟩
    · rw [← hw_eq, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hnot_supp : i ∉ u.support := fun hm =>
        hi (Finset.mem_biUnion.mpr ⟨u, hu, hm⟩)
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.notMem_support_iff.mp hnot_supp, mul_zero]
  rw [hv0] at hw_eq
  let s : Finset (RootSpace I) := s₀.filter (fun u => 0 < w u)
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ u ∈ s₀, w u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hnot_pos : ¬ 0 < w u := by
        intro hp
        have hm : u ∈ s := Finset.mem_filter.mpr ⟨hu, hp⟩
        rw [hemp] at hm
        exact Finset.notMem_empty u hm
      exact le_antisymm (not_lt.mp hnot_pos) (hw_nn u hu)
    linarith
  have hs_sub : (↑s : Set (RootSpace I)) ⊆ U := fun u hu =>
    hfin.mem_toFinset.mp (Finset.mem_filter.mp hu).1
  have hs_pos : ∀ u ∈ s, 0 < w u := fun u hu => (Finset.mem_filter.mp hu).2
  have hs_sum : ∑ u ∈ s, w u • u = 0 := by
    rw [← hw_eq]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
    have hnot_pos : ¬ 0 < w u := fun hp => hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
    have hwu : w u = 0 := le_antisymm (not_lt.mp hnot_pos) (hw_nn u hu)
    rw [hwu, zero_smul]
  exact ⟨s, w, hs_ne, hs_sub, hs_pos, hs_sum⟩

private lemma no_pos_sum_finset {s : Finset (RootSpace I)} {w : RootSpace I → ℝ}
    (hne : s.Nonempty) (hpos : ∀ u ∈ s, u ∈ positiveRoots M)
    (hw : ∀ u ∈ s, 0 < w u) (hsum : ∑ u ∈ s, w u • u = 0) : False := by
  obtain ⟨u₀, hu₀⟩ := hne
  apply ne_zero_of_mem_positiveRoots (hpos u₀ hu₀)
  ext i
  have h1 := congrArg (fun v : RootSpace I => v i) hsum
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply] at h1 ⊢
  have hterm0 : w u₀ * u₀ i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u hu =>
      mul_nonneg (hw u hu).le ((hpos u hu).1 i)).mp h1 u₀ hu₀
  exact (mul_eq_zero.mp hterm0).resolve_left (hw u₀ hu₀).ne'

private lemma no_pos_sum2 {p q : RootSpace I}
    (hp : p ∈ positiveRoots M) (hq : q ∈ positiveRoots M)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : s • p + t • q ≠ 0 := by
  intro h0
  apply ne_zero_of_mem_positiveRoots hp
  ext i
  have h1 := congrArg (fun v : RootSpace I => v i) h0
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply] at h1 ⊢
  nlinarith [mul_nonneg hs.le (hp.1 i), mul_nonneg ht.le (hq.1 i)]

private lemma no_pos_sum3 {p q r : RootSpace I}
    (hp : p ∈ positiveRoots M) (hq : q ∈ positiveRoots M) (hr : r ∈ positiveRoots M)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a • p + b • q + c • r ≠ 0 := by
  intro h0
  apply ne_zero_of_mem_positiveRoots hp
  ext i
  have h1 := congrArg (fun v : RootSpace I => v i) h0
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply] at h1 ⊢
  nlinarith [mul_nonneg ha.le (hp.1 i), mul_nonneg hb.le (hq.1 i), mul_nonneg hc.le (hr.1 i)]

private lemma no_two_zero [Fintype I] {x : Biclosed M}
    {u₁ u₂ : RootSpace I} (hu₁ : u₁ ∈ Signed x) (hu₂ : u₂ ∈ Signed x)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    c₁ • u₁ + c₂ • u₂ ≠ 0 := by
  have hmix : ∀ {p q : RootSpace I}, p ∈ x.val → q ∈ positiveRoots M \ x.val →
      ∀ s t : ℝ, 0 < s → 0 < t → s • p + t • (-q) ≠ 0 := by
    intro p q hp hq s t hs ht h0
    have heq : (s / t) • p = q := by
      have h1 : s • p = t • q := by
        have : s • p - t • q = 0 := by simpa [smul_neg, sub_eq_add_neg] using h0
        exact sub_eq_zero.mp this
      rw [div_eq_mul_inv, mul_comm, mul_smul, h1, inv_smul_smul₀ ht.ne']
    have hpeq := (positiveRoots_smul_eq (x.2.1 hp) hq.1 (div_pos hs ht) heq).2
    exact hq.2 (hpeq ▸ hp)
  rcases hu₁ with h1x | ⟨r₁, hr₁, rfl⟩
  · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
    · exact no_pos_sum2 (x.2.1 h1x) (x.2.1 h2x) hc₁ hc₂
    · exact hmix h1x hr₂ c₁ c₂ hc₁ hc₂
  · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
    · intro h0; exact hmix h2x hr₁ c₂ c₁ hc₂ hc₁ (by rw [add_comm]; exact h0)
    · intro h0
      apply no_pos_sum2 hr₁.1 hr₂.1 hc₁ hc₂
      have : -(c₁ • r₁ + c₂ • r₂) = 0 := by rw [← h0, smul_neg, smul_neg]; abel
      exact neg_eq_zero.mp this

private lemma no_two_pos_one_neg {x : Biclosed M}
    {p₁ p₂ q : RootSpace I} (hp₁ : p₁ ∈ x.val) (hp₂ : p₂ ∈ x.val)
    (hq : q ∈ positiveRoots M \ x.val)
    {c₁ c₂ d : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hd : 0 < d) :
    c₁ • p₁ + c₂ • p₂ + d • (-q) ≠ 0 := by
  intro h0
  have h1 : c₁ • p₁ + c₂ • p₂ = d • q := by
    have : c₁ • p₁ + c₂ • p₂ - d • q = 0 := by simpa [smul_neg, sub_eq_add_neg] using h0
    exact sub_eq_zero.mp this
  have hcomb : (d⁻¹ * c₁) • p₁ + (d⁻¹ * c₂) • p₂ = q := by
    calc (d⁻¹ * c₁) • p₁ + (d⁻¹ * c₂) • p₂ = d⁻¹ • (c₁ • p₁ + c₂ • p₂) := by
            rw [smul_add, mul_smul, mul_smul]
      _ = d⁻¹ • (d • q) := by rw [h1]
      _ = q := inv_smul_smul₀ hd.ne' q
  have hmem := x.2.2.1 p₁ p₂ hp₁ hp₂ (d⁻¹ * c₁) (d⁻¹ * c₂)
    (mul_nonneg (inv_nonneg.mpr hd.le) hc₁.le) (mul_nonneg (inv_nonneg.mpr hd.le) hc₂.le)
    (hcomb.symm ▸ hq.1)
  rw [hcomb] at hmem
  exact hq.2 hmem

private lemma no_one_pos_two_neg {x : Biclosed M}
    {p q₁ q₂ : RootSpace I} (hp : p ∈ x.val)
    (hq₁ : q₁ ∈ positiveRoots M \ x.val) (hq₂ : q₂ ∈ positiveRoots M \ x.val)
    {c d₁ d₂ : ℝ} (hc : 0 < c) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    c • p + d₁ • (-q₁) + d₂ • (-q₂) ≠ 0 := by
  intro h0
  have h1 : d₁ • q₁ + d₂ • q₂ = c • p := by
    have : c • p - (d₁ • q₁ + d₂ • q₂) = 0 := by
      rw [← h0, smul_neg, smul_neg]; abel
    exact (sub_eq_zero.mp this).symm
  have hcomb : (c⁻¹ * d₁) • q₁ + (c⁻¹ * d₂) • q₂ = p := by
    calc (c⁻¹ * d₁) • q₁ + (c⁻¹ * d₂) • q₂ = c⁻¹ • (d₁ • q₁ + d₂ • q₂) := by
            rw [smul_add, mul_smul, mul_smul]
      _ = c⁻¹ • (c • p) := by rw [h1]
      _ = p := inv_smul_smul₀ hc.ne' p
  have hmem := x.2.2.2 q₁ q₂ hq₁ hq₂ (c⁻¹ * d₁) (c⁻¹ * d₂)
    (mul_nonneg (inv_nonneg.mpr hc.le) hd₁.le) (mul_nonneg (inv_nonneg.mpr hc.le) hd₂.le)
    (hcomb.symm ▸ x.2.1 hp)
  rw [hcomb] at hmem
  exact hmem.2 hp

private lemma no_three_zero {x : Biclosed M}
    {u₁ u₂ u₃ : RootSpace I}
    (hu₁ : u₁ ∈ Signed x) (hu₂ : u₂ ∈ Signed x) (hu₃ : u₃ ∈ Signed x)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    c₁ • u₁ + c₂ • u₂ + c₃ • u₃ ≠ 0 := by
  rcases hu₁ with h1x | ⟨r₁, hr₁, rfl⟩
  · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
    · rcases hu₃ with h3x | ⟨r₃, hr₃, rfl⟩
      · exact no_pos_sum3 (x.2.1 h1x) (x.2.1 h2x) (x.2.1 h3x) hc₁ hc₂ hc₃
      · exact no_two_pos_one_neg h1x h2x hr₃ hc₁ hc₂ hc₃
    · rcases hu₃ with h3x | ⟨r₃, hr₃, rfl⟩
      · intro h0
        exact no_two_pos_one_neg h1x h3x hr₂ hc₁ hc₃ hc₂
          (by rw [← h0]; abel)
      · exact no_one_pos_two_neg h1x hr₂ hr₃ hc₁ hc₂ hc₃
  · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
    · rcases hu₃ with h3x | ⟨r₃, hr₃, rfl⟩
      · intro h0
        exact no_two_pos_one_neg h2x h3x hr₁ hc₂ hc₃ hc₁
          (by rw [← h0]; abel)
      · intro h0
        exact no_one_pos_two_neg h2x hr₁ hr₃ hc₂ hc₁ hc₃
          (by rw [← h0]; abel)
    · rcases hu₃ with h3x | ⟨r₃, hr₃, rfl⟩
      · intro h0
        exact no_one_pos_two_neg h3x hr₁ hr₂ hc₃ hc₁ hc₂
          (by rw [← h0]; abel)
      · intro h0
        apply no_pos_sum3 hr₁.1 hr₂.1 hr₃.1 hc₁ hc₂ hc₃
        have : -(c₁ • r₁ + c₂ • r₂ + c₃ • r₃) = 0 := by
          rw [← h0, smul_neg, smul_neg, smul_neg]; abel
        exact neg_eq_zero.mp this

private lemma four_term_zero_min [Fintype I] {x : Biclosed M}
    {s : Finset (RootSpace I)} {w : RootSpace I → ℝ}
    (n : s.Nonempty) (sm : (↑s : Set (RootSpace I)) ⊆ Signed x)
    (pw : ∀ r ∈ s, 0 < w r) (eq : ∑ r ∈ s, w r • r = 0) :
    4 ≤ s.card := by
  by_contra hlt
  have hpos : 0 < s.card := n.card_pos
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with hc1 | hc2 | hc3
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton] at eq
    have hu : u ∈ Signed x := sm (Finset.mem_coe.mpr (Finset.mem_singleton_self u))
    have hwu : 0 < w u := pw u (Finset.mem_singleton_self u)
    have hu0 : u = 0 := (smul_eq_zero.mp eq).resolve_left hwu.ne'
    rcases hu with hux | ⟨r, hr, hru⟩
    · exact ne_zero_of_mem_positiveRoots (x.2.1 hux) hu0
    · exact ne_zero_of_mem_positiveRoots hr.1 (neg_eq_zero.mp (hru.trans hu0))
  · obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
    rw [Finset.sum_pair hne] at eq
    exact no_two_zero
      (sm (Finset.mem_coe.mpr (Finset.mem_insert_self u₁ {u₂})))
      (sm (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))))
      (pw u₁ (Finset.mem_insert_self u₁ {u₂}))
      (pw u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))) eq
  · obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hc3
    have h1not : u₁ ∉ ({u₂, u₃} : Finset (RootSpace I)) := by simp [h12, h13]
    rw [Finset.sum_insert h1not, Finset.sum_pair h23, ← add_assoc] at eq
    exact no_three_zero
      (sm (Finset.mem_coe.mpr (by simp)))
      (sm (Finset.mem_coe.mpr (by simp)))
      (sm (Finset.mem_coe.mpr (by simp)))
      (pw u₁ (by simp)) (pw u₂ (by simp)) (pw u₃ (by simp)) eq

private lemma circuit_dimension [Fintype I] {x : Biclosed M}
    {s : Finset (RootSpace I)} {w : RootSpace I → ℝ}
    (n : s.Nonempty) (sub : (↑s : Set (RootSpace I)) ⊆ Signed x)
    (p : ∀ u ∈ s, 0 < w u) (e : ∑ u ∈ s, w u • u = 0)
    {P : Submodule ℝ (RootSpace I)} [FiniteDimensional ℝ P]
    (m : (↑s : Set (RootSpace I)) ⊆ P) :
    3 ≤ Module.finrank ℝ P := by
  have pos : 0 < ∑ u ∈ s, w u := Finset.sum_pos p n
  have z : (0 : RootSpace I) ∈ convexHull ℝ (↑s : Set (RootSpace I)) := by
    refine Finset.mem_convexHull'.mpr ⟨fun u => (∑ v ∈ s, w v)⁻¹ * w u,
      fun u k => mul_nonneg (inv_nonneg.mpr pos.le) (p u k).le, ?_, ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ pos.ne']
    · simp only [mul_smul, ← Finset.smul_sum, e, smul_zero]
  rw [convexHull_eq_union] at z
  obtain ⟨t, z⟩ := Set.mem_iUnion.mp z
  obtain ⟨ts, z⟩ := Set.mem_iUnion.mp z
  obtain ⟨ai, z⟩ := Set.mem_iUnion.mp z
  obtain ⟨d, k, s1, s0⟩ := Finset.mem_convexHull'.mp z
  let F := t.filter (fun u => d u ≠ 0)
  have f : F ⊆ t := Finset.filter_subset _ _
  have g : ∀ u ∈ t, u ∉ F → d u = 0 := fun u i j =>
    by_contra fun e' => j (Finset.mem_filter.mpr ⟨i, e'⟩)
  have a1 : ∑ u ∈ F, d u = 1 := (Finset.sum_subset f g).trans s1
  have a0 : ∑ u ∈ F, d u • u = 0 :=
    (Finset.sum_subset f (fun u i j => by rw [g u i j, zero_smul])).trans s0
  have nf : F.Nonempty := by
    by_contra v
    rw [Finset.not_nonempty_iff_eq_empty.mp v, Finset.sum_empty] at a1
    norm_num at a1
  have bd : 4 ≤ F.card := four_term_zero_min nf
    (fun u i => sub (ts (f i))) (fun u i => (k u (f i)).lt_of_ne
      (Ne.symm (Finset.mem_filter.mp i).2)) a0
  have : Nonempty (↥t) := by
    obtain ⟨u, i⟩ := nf
    exact ⟨u, f i⟩
  have sz := ai.finrank_vectorSpan_add_one
  rw [Fintype.card_coe] at sz
  have inc : vectorSpan ℝ (Set.range ((↑) : ↥t → RootSpace I)) ≤ P := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    exact P.sub_mem (m (ts u.property)) (m (ts v.property))
  have rank := Submodule.finrank_mono inc
  have cmp := Finset.card_le_card f
  omega

end Circuits

/-! ### Part 6. Shape Split, `1+3 → 2+2` Elimination, and Reflection-Descent Minimization -/

section QuadrangleDescent

open scoped Classical

variable {I : Type} {M : CoxeterMatrix I}

private def QuadCross (x : Biclosed M) : Prop :=
  ∃ (a b c d : RootSpace I) (ca cb cc cd : ℝ),
    a ∈ x.val ∧ b ∈ x.val ∧ a ≠ b ∧
    c ∈ positiveRoots M \ x.val ∧ d ∈ positiveRoots M \ x.val ∧ c ≠ d ∧
    0 < ca ∧ 0 < cb ∧ 0 < cc ∧ 0 < cd ∧
    ca • a + cb • b = cc • c + cd • d

private def TriInterior (x : Biclosed M) : Prop :=
  ∃ (a c₁ c₂ c₃ : RootSpace I) (l₁ l₂ l₃ : ℝ),
    a ∈ x.val ∧
    c₁ ∈ positiveRoots M \ x.val ∧ c₂ ∈ positiveRoots M \ x.val ∧ c₃ ∈ positiveRoots M \ x.val ∧
    c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
    0 < l₁ ∧ 0 < l₂ ∧ 0 < l₃ ∧
    a = l₁ • c₁ + l₂ • c₂ + l₃ • c₃

private lemma four_circuit_shape (x : Biclosed M)
    {s : Finset (RootSpace I)} {w : RootSpace I → ℝ}
    (hcard : s.card = 4) (hs_sub : (↑s : Set (RootSpace I)) ⊆ Signed x)
    (hw_pos : ∀ u ∈ s, 0 < w u) (hsum : ∑ u ∈ s, w u • u = 0) :
    QuadCross x ∨ TriInterior x ∨ TriInterior (complBiclosed x) := by
  let sp : Finset (RootSpace I) := s.filter (fun u => u ∈ x.val)
  let sn : Finset (RootSpace I) := s.filter (fun u => u ∉ x.val)
  have hsp_mem : ∀ u ∈ sp, u ∈ x.val := fun u hu => (Finset.mem_filter.mp hu).2
  have hsn_mem : ∀ u ∈ sn, ∃ r ∈ positiveRoots M \ x.val, u = -r := by
    intro u hu
    have hms : u ∈ s := (Finset.mem_filter.mp hu).1
    have hnx : u ∉ x.val := (Finset.mem_filter.mp hu).2
    rcases hs_sub hms with hx | ⟨r, hr, rfl⟩
    · exact False.elim (hnx hx)
    · exact ⟨r, hr, rfl⟩
  have hdisj : Disjoint sp sn := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : sp ∪ sn = s := Finset.filter_union_filter_not_eq _ _
  have hcard_sum : sp.card + sn.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
  have hsplit_sum : ∑ u ∈ sp, w u • u + ∑ u ∈ sn, w u • u = 0 := by
    rw [← Finset.sum_union hdisj, hunion, hsum]
  have hsp_ne : sp.Nonempty := by
    by_contra hemp
    have hsp0 : sp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsn_eq : sn = s := by rw [← hunion, hsp0, Finset.empty_union]
    have hsn_ne : sn.Nonempty := Finset.card_pos.mp (by rw [hsn_eq]; omega)
    let snPos : Finset (RootSpace I) := sn.image (fun u => -u)
    have hsum_pos : ∑ r ∈ snPos, w (-r) • r = 0 := by
      rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
      have hneg0 : -(∑ u ∈ sn, w u • u) = 0 := by
        rw [hsp0, Finset.sum_empty, zero_add] at hsplit_sum
        rw [hsplit_sum, neg_zero]
      rw [← hneg0, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ => by rw [neg_neg, smul_neg]
    refine no_pos_sum_finset (M := M) (s := snPos) (w := fun r => w (-r)) (hsn_ne.image _) ?_ ?_ hsum_pos
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
      obtain ⟨r', hr', rfl⟩ := hsn_mem u hu
      simpa using hr'.1
    · intro r hr
      rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
      rw [neg_neg]
      exact hw_pos u (Finset.mem_filter.mp hu).1
  have hsn_ne : sn.Nonempty := by
    by_contra hemp
    have hsn0 : sn = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hsp_sum : ∑ u ∈ sp, w u • u = 0 := by simpa [hsn0] using hsplit_sum
    exact no_pos_sum_finset hsp_ne (fun u hu => x.2.1 (hsp_mem u hu))
      (fun u hu => hw_pos u (Finset.mem_filter.mp hu).1) hsp_sum
  have hsp_pos : 0 < sp.card := hsp_ne.card_pos
  have hsn_pos : 0 < sn.card := hsn_ne.card_pos
  have hcases : (sp.card = 2 ∧ sn.card = 2) ∨ (sp.card = 1 ∧ sn.card = 3) ∨
      (sp.card = 3 ∧ sn.card = 1) := by omega
  rcases hcases with ⟨hp2, hn2⟩ | ⟨hp1, hn3⟩ | ⟨hp3, hn1⟩
  · left
    obtain ⟨a, b, hab, hsp_eq⟩ := Finset.card_eq_two.mp hp2
    obtain ⟨u₁, u₂, hu12, hsn_eq⟩ := Finset.card_eq_two.mp hn2
    have ha : a ∈ x.val := hsp_mem a (by rw [hsp_eq]; simp)
    have hb : b ∈ x.val := hsp_mem b (by rw [hsp_eq]; simp)
    obtain ⟨c, hc, rfl⟩ := hsn_mem u₁ (by rw [hsn_eq]; simp)
    obtain ⟨d, hd, rfl⟩ := hsn_mem u₂ (by rw [hsn_eq]; simp)
    have hcd : c ≠ d := fun h => hu12 (by rw [h])
    have hwa : 0 < w a := hw_pos a (Finset.mem_filter.mp (by rw [hsp_eq]; simp : a ∈ sp)).1
    have hwb : 0 < w b := hw_pos b (Finset.mem_filter.mp (by rw [hsp_eq]; simp : b ∈ sp)).1
    have hwc : 0 < w (-c) := hw_pos (-c) (Finset.mem_filter.mp (by rw [hsn_eq]; simp : -c ∈ sn)).1
    have hwd : 0 < w (-d) := hw_pos (-d) (Finset.mem_filter.mp (by rw [hsn_eq]; simp : -d ∈ sn)).1
    rw [hsp_eq, hsn_eq, Finset.sum_pair hab, Finset.sum_pair hu12] at hsplit_sum
    have heq : w a • a + w b • b = w (-c) • c + w (-d) • d := by
      apply eq_of_sub_eq_zero
      simpa only [smul_neg, sub_eq_add_neg, neg_add, add_assoc] using hsplit_sum
    exact ⟨a, b, c, d, w a, w b, w (-c), w (-d), ha, hb, hab, hc, hd, hcd, hwa, hwb, hwc, hwd, heq⟩
  · right; left
    obtain ⟨a, hsp_eq⟩ := Finset.card_eq_one.mp hp1
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hsn_eq⟩ := Finset.card_eq_three.mp hn3
    have ha : a ∈ x.val := hsp_mem a (by rw [hsp_eq]; simp)
    obtain ⟨c₁, hc₁, rfl⟩ := hsn_mem u₁ (by rw [hsn_eq]; simp)
    obtain ⟨c₂, hc₂, rfl⟩ := hsn_mem u₂ (by rw [hsn_eq]; simp)
    obtain ⟨c₃, hc₃, rfl⟩ := hsn_mem u₃ (by rw [hsn_eq]; simp)
    have hc12 : c₁ ≠ c₂ := fun h => h12 (by rw [h])
    have hc13 : c₁ ≠ c₃ := fun h => h13 (by rw [h])
    have hc23 : c₂ ≠ c₃ := fun h => h23 (by rw [h])
    have hwa : 0 < w a := hw_pos a (Finset.mem_filter.mp (by rw [hsp_eq]; simp : a ∈ sp)).1
    have hw1 : 0 < w (-c₁) := hw_pos (-c₁) (Finset.mem_filter.mp (by rw [hsn_eq]; simp : -c₁ ∈ sn)).1
    have hw2 : 0 < w (-c₂) := hw_pos (-c₂) (Finset.mem_filter.mp (by rw [hsn_eq]; simp : -c₂ ∈ sn)).1
    have hw3 : 0 < w (-c₃) := hw_pos (-c₃) (Finset.mem_filter.mp (by rw [hsn_eq]; simp : -c₃ ∈ sn)).1
    have hsum_sn : ∑ u ∈ sn, w u • u =
        w (-c₁) • (-c₁) + (w (-c₂) • (-c₂) + w (-c₃) • (-c₃)) := by
      rw [hsn_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    rw [hsp_eq, Finset.sum_singleton, hsum_sn] at hsplit_sum
    have hwa_eq : w a • a = w (-c₁) • c₁ + w (-c₂) • c₂ + w (-c₃) • c₃ := by
      apply eq_of_sub_eq_zero
      simpa only [smul_neg, sub_eq_add_neg, neg_add, add_assoc] using hsplit_sum
    have ha_eq : a = ((w a)⁻¹ * w (-c₁)) • c₁ + ((w a)⁻¹ * w (-c₂)) • c₂ +
        ((w a)⁻¹ * w (-c₃)) • c₃ := by
      calc a = (w a)⁻¹ • (w a • a) := (inv_smul_smul₀ hwa.ne' a).symm
        _ = (w a)⁻¹ • (w (-c₁) • c₁ + w (-c₂) • c₂ + w (-c₃) • c₃) := by rw [hwa_eq]
        _ = ((w a)⁻¹ * w (-c₁)) • c₁ + ((w a)⁻¹ * w (-c₂)) • c₂ +
              ((w a)⁻¹ * w (-c₃)) • c₃ := by simp only [smul_add, mul_smul]
    exact ⟨a, c₁, c₂, c₃, (w a)⁻¹ * w (-c₁), (w a)⁻¹ * w (-c₂), (w a)⁻¹ * w (-c₃),
      ha, hc₁, hc₂, hc₃, hc12, hc13, hc23,
      mul_pos (inv_pos.mpr hwa) hw1, mul_pos (inv_pos.mpr hwa) hw2,
      mul_pos (inv_pos.mpr hwa) hw3, ha_eq⟩
  · right; right
    obtain ⟨a₁, a₂, a₃, h12, h13, h23, hsp_eq⟩ := Finset.card_eq_three.mp hp3
    obtain ⟨u, hsn_eq⟩ := Finset.card_eq_one.mp hn1
    have ha₁ : a₁ ∈ x.val := hsp_mem a₁ (by rw [hsp_eq]; simp)
    have ha₂ : a₂ ∈ x.val := hsp_mem a₂ (by rw [hsp_eq]; simp)
    have ha₃ : a₃ ∈ x.val := hsp_mem a₃ (by rw [hsp_eq]; simp)
    obtain ⟨c, hc, rfl⟩ := hsn_mem u (by rw [hsn_eq]; simp)
    have hw1 : 0 < w a₁ := hw_pos a₁ (Finset.mem_filter.mp (by rw [hsp_eq]; simp : a₁ ∈ sp)).1
    have hw2 : 0 < w a₂ := hw_pos a₂ (Finset.mem_filter.mp (by rw [hsp_eq]; simp : a₂ ∈ sp)).1
    have hw3 : 0 < w a₃ := hw_pos a₃ (Finset.mem_filter.mp (by rw [hsp_eq]; simp : a₃ ∈ sp)).1
    have hwc : 0 < w (-c) := hw_pos (-c) (Finset.mem_filter.mp (by rw [hsn_eq]; simp : -c ∈ sn)).1
    have hsum_sp : ∑ v ∈ sp, w v • v = w a₁ • a₁ + (w a₂ • a₂ + w a₃ • a₃) := by
      rw [hsp_eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
    rw [hsum_sp, hsn_eq, Finset.sum_singleton] at hsplit_sum
    have hwc_eq : w (-c) • c = w a₁ • a₁ + w a₂ • a₂ + w a₃ • a₃ := by
      apply eq_of_sub_eq_zero
      have h1 : w a₁ • a₁ + w a₂ • a₂ + w a₃ • a₃ - w (-c) • c = 0 := by
        simpa only [smul_neg, sub_eq_add_neg, add_assoc] using hsplit_sum
      have h2 := congrArg Neg.neg h1
      simpa only [neg_sub, neg_zero] using h2
    have hc_eq : c = ((w (-c))⁻¹ * w a₁) • a₁ + ((w (-c))⁻¹ * w a₂) • a₂ +
        ((w (-c))⁻¹ * w a₃) • a₃ := by
      calc c = (w (-c))⁻¹ • (w (-c) • c) := (inv_smul_smul₀ hwc.ne' c).symm
        _ = (w (-c))⁻¹ • (w a₁ • a₁ + w a₂ • a₂ + w a₃ • a₃) := by rw [hwc_eq]
        _ = ((w (-c))⁻¹ * w a₁) • a₁ + ((w (-c))⁻¹ * w a₂) • a₂ +
              ((w (-c))⁻¹ * w a₃) • a₃ := by simp only [smul_add, mul_smul]
    refine ⟨c, a₁, a₂, a₃, (w (-c))⁻¹ * w a₁, (w (-c))⁻¹ * w a₂, (w (-c))⁻¹ * w a₃,
      hc, ?_, ?_, ?_, h12, h13, h23,
      mul_pos (inv_pos.mpr hwc) hw1, mul_pos (inv_pos.mpr hwc) hw2,
      mul_pos (inv_pos.mpr hwc) hw3, hc_eq⟩
    · rw [sdiff_complBiclosed_val]; exact ha₁
    · rw [sdiff_complBiclosed_val]; exact ha₂
    · rw [sdiff_complBiclosed_val]; exact ha₃

private lemma pair_sum_eq_two_bilin [Fintype I] (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    (v.sum fun j z => z * cartan M j i) = 2 * bilin M i v := by
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  unfold bilin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry]
  ring

private lemma ht_eq_finsupp_sum [Fintype I] (v : RootSpace I) :
    ht v = v.sum (fun _ z => z) := by
  unfold ht
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]

private lemma ht_add [Fintype I] (u v : RootSpace I) :
    ht (u + v) = ht u + ht v := by
  unfold ht
  simp [Finset.sum_add_distrib]

private lemma ht_smul [Fintype I] (c : ℝ) (v : RootSpace I) :
    ht (c • v) = c * ht v := by
  unfold ht
  simp [Finset.mul_sum]

private lemma reflect_smul' (M : CoxeterMatrix I) (i : I) (c : ℝ) (v : RootSpace I) :
    reflect M (c • v) i = c • reflect M v i := by
  have h := reflect_pair M i v 0 c 0
  simpa [reflect_zero] using h

private lemma reflect_add' (M : CoxeterMatrix I) (i : I) (u v : RootSpace I) :
    reflect M (u + v) i = reflect M u i + reflect M v i := by
  have h := reflect_pair M i u v 1 1
  simpa using h

private lemma reflect_inj (M : CoxeterMatrix I) (i : I) :
    Function.Injective (fun v : RootSpace I => reflect M v i) := by
  intro u v h
  have h1 := congrArg (fun z => reflect M z i) h
  simpa [reflect_involutive] using h1

private lemma turn_mem_of_mem [Fintype I] (x : Biclosed M) (i : I) {r : RootSpace I}
    (hr : r ∈ x.val) (hne : r ≠ simpleRoot i) :
    reflect M r i ∈ (turn (finite_away M) i x).val := by
  have hrpos : r ∈ positiveRoots M := x.2.1 hr
  have href_pos : reflect M r i ∈ positiveRoots M := finite_away M i r hrpos hne
  have href_ne : reflect M r i ≠ simpleRoot i := never_simple hrpos i
  exact (toggle_off x.val href_pos href_ne).mpr (by rwa [reflect_involutive])

private lemma turn_not_mem_of_not_mem [Fintype I] (x : Biclosed M) (i : I) {r : RootSpace I}
    (hr : r ∈ positiveRoots M \ x.val) (hne : r ≠ simpleRoot i) :
    reflect M r i ∈ positiveRoots M \ (turn (finite_away M) i x).val := by
  have href_pos : reflect M r i ∈ positiveRoots M := finite_away M i r hr.1 hne
  have href_ne : reflect M r i ≠ simpleRoot i := never_simple hr.1 i
  refine ⟨href_pos, fun hmem => hr.2 ?_⟩
  have hback := (toggle_off x.val href_pos href_ne).mp hmem
  rwa [reflect_involutive] at hback

private lemma tri_apex_ne_simple [Fintype I] {x : Biclosed M}
    {a c₁ c₂ c₃ : RootSpace I} {l₁ l₂ l₃ : ℝ}
    (hc₁ : c₁ ∈ positiveRoots M \ x.val) (hc₂ : c₂ ∈ positiveRoots M \ x.val)
    (hc₃ : c₃ ∈ positiveRoots M \ x.val) (h12 : c₁ ≠ c₂)
    (hl1 : 0 < l₁) (hl2 : 0 < l₂) (hl3 : 0 < l₃)
    (heq : a = l₁ • c₁ + l₂ • c₂ + l₃ • c₃) (i : I) :
    a ≠ simpleRoot i := by
  intro ha_eq
  have hcoord0 : ∀ j : I, j ≠ i → c₁ j = 0 ∧ c₂ j = 0 := by
    intro j hji
    have hj := congrArg (fun v : RootSpace I => v j) (ha_eq.symm.trans heq)
    simp only [simpleRoot_eq_single, Finsupp.single_apply, if_neg hji.symm,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hj
    have h1 : 0 ≤ l₁ * c₁ j := mul_nonneg hl1.le (hc₁.1.1 j)
    have h2 : 0 ≤ l₂ * c₂ j := mul_nonneg hl2.le (hc₂.1.1 j)
    have h3 : 0 ≤ l₃ * c₃ j := mul_nonneg hl3.le (hc₃.1.1 j)
    have hz1 : l₁ * c₁ j = 0 := by linarith
    have hz2 : l₂ * c₂ j = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hz1).resolve_left hl1.ne', (mul_eq_zero.mp hz2).resolve_left hl2.ne'⟩
  have hsmul1 : c₁ i • simpleRoot i = c₁ := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [simpleRoot_eq_single]
    · simp [simpleRoot_eq_single, Ne.symm hji, (hcoord0 j hji).1]
  have hsmul2 : c₂ i • simpleRoot i = c₂ := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [simpleRoot_eq_single]
    · simp [simpleRoot_eq_single, Ne.symm hji, (hcoord0 j hji).2]
  have hc1i_pos : 0 < c₁ i := by
    rcases (hc₁.1.1 i).eq_or_lt with h0 | hpos
    · exfalso
      apply ne_zero_of_mem_positiveRoots hc₁.1
      rw [← hsmul1, ← h0, zero_smul]
    · exact hpos
  have hc2i_pos : 0 < c₂ i := by
    rcases (hc₂.1.1 i).eq_or_lt with h0 | hpos
    · exfalso
      apply ne_zero_of_mem_positiveRoots hc₂.1
      rw [← hsmul2, ← h0, zero_smul]
    · exact hpos
  have h1s := (positiveRoots_smul_eq (simpleRoot_mem_positiveRoots M i) hc₁.1 hc1i_pos hsmul1).2
  have h2s := (positiveRoots_smul_eq (simpleRoot_mem_positiveRoots M i) hc₂.1 hc2i_pos hsmul2).2
  exact h12 (h1s.symm.trans h2s)

private lemma tri_hit_simple_quad [Fintype I] {x : Biclosed M}
    {a c₁ c₂ c₃ : RootSpace I} {l₁ l₂ l₃ : ℝ}
    (ha : a ∈ x.val) (hc₁ : c₁ ∈ positiveRoots M \ x.val)
    (hc₂ : c₂ ∈ positiveRoots M \ x.val) (hc₃ : c₃ ∈ positiveRoots M \ x.val)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃)
    (hl1 : 0 < l₁) (hl2 : 0 < l₂) (hl3 : 0 < l₃)
    (heq : a = l₁ • c₁ + l₂ • c₂ + l₃ • c₃) {i : I} (hsi : c₁ = simpleRoot i) :
    QuadCross (turn (finite_away M) i x) := by
  have ha_ne : a ≠ simpleRoot i := tri_apex_ne_simple hc₁ hc₂ hc₃ h12 hl1 hl2 hl3 heq i
  have ha' : reflect M a i ∈ (turn (finite_away M) i x).val := turn_mem_of_mem x i ha ha_ne
  have hsi_mem : simpleRoot i ∈ (turn (finite_away M) i x).val :=
    (toggle_on M i x.val).mpr (by rw [← hsi]; exact hc₁.2)
  have hne_ab : reflect M a i ≠ simpleRoot i := never_simple (x.2.1 ha) i
  have hc2_ne : c₂ ≠ simpleRoot i := by rw [← hsi]; exact h12.symm
  have hc3_ne : c₃ ≠ simpleRoot i := by rw [← hsi]; exact h13.symm
  have hc2' : reflect M c₂ i ∈ positiveRoots M \ (turn (finite_away M) i x).val :=
    turn_not_mem_of_not_mem x i hc₂ hc2_ne
  have hc3' : reflect M c₃ i ∈ positiveRoots M \ (turn (finite_away M) i x).val :=
    turn_not_mem_of_not_mem x i hc₃ hc3_ne
  have hne_cd : reflect M c₂ i ≠ reflect M c₃ i := fun h => h23 (reflect_inj M i h)
  have href_eq : reflect M a i =
      l₁ • (-simpleRoot i) + l₂ • reflect M c₂ i + l₃ • reflect M c₃ i := by
    have h1 := congrArg (fun v => reflect M v i) heq
    rw [reflect_add', reflect_add', reflect_smul', reflect_smul', reflect_smul',
      hsi, flip_simple] at h1
    exact h1
  have hquad_eq : (1 : ℝ) • reflect M a i + l₁ • simpleRoot i =
      l₂ • reflect M c₂ i + l₃ • reflect M c₃ i := by
    rw [one_smul, href_eq, smul_neg]
    abel
  exact ⟨reflect M a i, simpleRoot i, reflect M c₂ i, reflect M c₃ i,
    1, l₁, l₂, l₃, ha', hsi_mem, hne_ab, hc2', hc3', hne_cd,
    zero_lt_one, hl1, hl2, hl3, hquad_eq⟩

private lemma tri_implies_quad [Fintype I] {x : Biclosed M} (htri : TriInterior x) :
    ∃ y : Biclosed M, QuadCross y := by
  obtain ⟨a₀, c₁₀, c₂₀, c₃₀, l₁₀, l₂₀, l₃₀, ha₀, hc₁₀, hc₂₀, hc₃₀, h12₀, h13₀, h23₀,
    hl1₀, hl2₀, hl3₀, heq₀⟩ := htri
  let H : ℝ := ht a₀
  have hH_pos : 0 < H := ht_pos (x.2.1 ha₀)
  suffices hgen : ∀ n : ℕ, ∀ (y : Biclosed M) (a c₁ c₂ c₃ : RootSpace I) (l₁ l₂ l₃ : ℝ),
      ht a ≤ H → Nat.floor (H * ht a) = n →
      a ∈ y.val → c₁ ∈ positiveRoots M \ y.val → c₂ ∈ positiveRoots M \ y.val →
      c₃ ∈ positiveRoots M \ y.val → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      0 < l₁ → 0 < l₂ → 0 < l₃ → a = l₁ • c₁ + l₂ • c₂ + l₃ • c₃ →
      ∃ z : Biclosed M, QuadCross z from
    hgen (Nat.floor (H * ht a₀)) x a₀ c₁₀ c₂₀ c₃₀ l₁₀ l₂₀ l₃₀
      le_rfl rfl ha₀ hc₁₀ hc₂₀ hc₃₀ h12₀ h13₀ h23₀ hl1₀ hl2₀ hl3₀ heq₀
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y a c₁ c₂ c₃ l₁ l₂ l₃ hle hfl ha hc₁ hc₂ hc₃ h12 h13 h23 hl1 hl2 hl3 heq
    obtain ⟨i, hbi⟩ := large_pair (y.2.1 ha)
    have ha_ne : a ≠ simpleRoot i := tri_apex_ne_simple hc₁ hc₂ hc₃ h12 hl1 hl2 hl3 heq i
    by_cases h1 : c₁ = simpleRoot i
    · exact ⟨turn (finite_away M) i y,
        tri_hit_simple_quad ha hc₁ hc₂ hc₃ h12 h13 h23 hl1 hl2 hl3 heq h1⟩
    by_cases h2 : c₂ = simpleRoot i
    · have heq' : a = l₂ • c₂ + l₁ • c₁ + l₃ • c₃ := by rw [heq]; abel
      exact ⟨turn (finite_away M) i y,
        tri_hit_simple_quad ha hc₂ hc₁ hc₃ h12.symm h23 h13 hl2 hl1 hl3 heq' h2⟩
    by_cases h3 : c₃ = simpleRoot i
    · have heq' : a = l₃ • c₃ + l₁ • c₁ + l₂ • c₂ := by rw [heq]; abel
      exact ⟨turn (finite_away M) i y,
        tri_hit_simple_quad ha hc₃ hc₁ hc₂ h13.symm h23.symm h12 hl3 hl1 hl2 heq' h3⟩
    have ha_pos : 0 < ht a := ht_pos (y.2.1 ha)
    have hbilin_pos : 0 < bilin M i a := by nlinarith
    have hHbi : 1 ≤ H * bilin M i a := hbi.trans (mul_le_mul_of_nonneg_right hle hbilin_pos.le)
    have ha'_ht : ht (reflect M a i) = ht a - 2 * bilin M i a := ht_reflect M a i
    have hHdrop : H * ht (reflect M a i) + 2 ≤ H * ht a := by rw [ha'_ht]; nlinarith
    have ha'_pos_root : reflect M a i ∈ positiveRoots M := finite_away M i a (y.2.1 ha) ha_ne
    have ha'_ht_pos : 0 < ht (reflect M a i) := ht_pos ha'_pos_root
    have ha'_le : ht (reflect M a i) ≤ H := by
      have : ht (reflect M a i) < ht a := by linarith
      exact this.le.trans hle
    have hfl_lt : Nat.floor (H * ht (reflect M a i)) < n := by
      rw [← hfl]
      have h1' : (Nat.floor (H * ht (reflect M a i)) : ℝ) ≤ H * ht (reflect M a i) :=
        Nat.floor_le (mul_nonneg hH_pos.le ha'_ht_pos.le)
      have h2' : (Nat.floor (H * ht (reflect M a i)) + 1 : ℕ) ≤ Nat.floor (H * ht a) := by
        apply Nat.le_floor
        push_cast
        linarith
      omega
    have href_eq : reflect M a i =
        l₁ • reflect M c₁ i + l₂ • reflect M c₂ i + l₃ • reflect M c₃ i := by
      have h' := congrArg (fun v => reflect M v i) heq
      rw [reflect_add', reflect_add', reflect_smul', reflect_smul', reflect_smul'] at h'
      exact h'
    exact ih (Nat.floor (H * ht (reflect M a i))) hfl_lt
      (turn (finite_away M) i y)
      (reflect M a i) (reflect M c₁ i) (reflect M c₂ i) (reflect M c₃ i) l₁ l₂ l₃
      ha'_le rfl
      (turn_mem_of_mem y i ha ha_ne)
      (turn_not_mem_of_not_mem y i hc₁ h1)
      (turn_not_mem_of_not_mem y i hc₂ h2)
      (turn_not_mem_of_not_mem y i hc₃ h3)
      (fun h => h12 (reflect_inj M i h))
      (fun h => h13 (reflect_inj M i h))
      (fun h => h23 (reflect_inj M i h))
      hl1 hl2 hl3 href_eq

private lemma finite_lists_length_le [Finite I] :
    ∀ N : ℕ, {w : List I | w.length ≤ N}.Finite
  | 0 => by
      have heq : {w : List I | w.length ≤ 0} = {[]} := by ext w; simp
      rw [heq]; exact Set.finite_singleton []
  | N + 1 => by
      have hsub : {w : List I | w.length ≤ N + 1} ⊆
          {[]} ∪ ⋃ i : I, (fun w : List I => i :: w) '' {w : List I | w.length ≤ N} := by
        intro w hw
        cases w with
        | nil => exact Or.inl rfl
        | cons i tl =>
          right
          refine Set.mem_iUnion.mpr ⟨i, ⟨tl, ?_, rfl⟩⟩
          simp only [Set.mem_ofPred_eq, List.length_cons] at hw ⊢
          omega
      exact ((Set.finite_singleton []).union
        (Set.finite_iUnion fun _ => (finite_lists_length_le N).image _)).subset hsub

private lemma finite_roots_ht_le [Fintype I] (M : CoxeterMatrix I) (H : ℝ) :
    {v : RootSpace I | v ∈ positiveRoots M ∧ ht v ≤ H}.Finite := by
  let H' : ℝ := max 1 H
  have hH'_pos : 0 < H' := lt_of_lt_of_le zero_lt_one (le_max_left 1 H)
  have hword : ∀ n : ℕ, ∀ v : RootSpace I, v ∈ positiveRoots M → ht v ≤ H' →
      Nat.floor (H' * ht v) = n →
      ∃ (k : I) (w : List I), w.length ≤ n ∧ w.foldl (reflect M) (simpleRoot k) = v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv hle hfl
      by_cases hsimp : ∃ k : I, v = simpleRoot k
      · obtain ⟨k, rfl⟩ := hsimp
        exact ⟨k, [], Nat.zero_le n, rfl⟩
      · obtain ⟨i, hbi⟩ := large_pair hv
        have hv_ne : v ≠ simpleRoot i := fun h => hsimp ⟨i, h⟩
        have hv_ht_pos : 0 < ht v := ht_pos hv
        have hbi_pos : 0 < bilin M i v := by nlinarith
        have hHbi : 1 ≤ H' * bilin M i v :=
          hbi.trans (mul_le_mul_of_nonneg_right hle hbi_pos.le)
        have hv'_pos : reflect M v i ∈ positiveRoots M := finite_away M i v hv hv_ne
        have hv'_ht : ht (reflect M v i) = ht v - 2 * bilin M i v := ht_reflect M v i
        have hv'_ht_pos : 0 < ht (reflect M v i) := ht_pos hv'_pos
        have hdrop : H' * ht (reflect M v i) + 2 ≤ H' * ht v := by rw [hv'_ht]; nlinarith
        have hv'_le : ht (reflect M v i) ≤ H' := by
          have : ht (reflect M v i) < ht v := by linarith
          exact this.le.trans hle
        have hfl_lt : Nat.floor (H' * ht (reflect M v i)) + 1 ≤ n := by
          rw [← hfl]
          have h1 : (Nat.floor (H' * ht (reflect M v i)) : ℝ) ≤ H' * ht (reflect M v i) :=
            Nat.floor_le (mul_nonneg hH'_pos.le hv'_ht_pos.le)
          apply Nat.le_floor
          push_cast
          linarith
        obtain ⟨k, w', hw'_len, hw'_eq⟩ := ih (Nat.floor (H' * ht (reflect M v i)))
          (by omega) (reflect M v i) hv'_pos hv'_le rfl
        refine ⟨k, w' ++ [i], by simp; omega, ?_⟩
        rw [List.foldl_append, hw'_eq, List.foldl_cons, List.foldl_nil, reflect_involutive]
  let N : ℕ := Nat.floor (H' * H')
  have hsub : {v : RootSpace I | v ∈ positiveRoots M ∧ ht v ≤ H} ⊆
      (fun p : I × List I => p.2.foldl (reflect M) (simpleRoot p.1)) ''
        ((Set.univ : Set I) ×ˢ {w : List I | w.length ≤ N}) := by
    intro v ⟨hv, hvH⟩
    have hvH' : ht v ≤ H' := hvH.trans (le_max_right 1 H)
    obtain ⟨k, w, hw_len, hw_eq⟩ := hword (Nat.floor (H' * ht v)) v hv hvH' rfl
    have hfl_le : Nat.floor (H' * ht v) ≤ N :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left hvH' hH'_pos.le)
    exact ⟨⟨k, w⟩, ⟨trivial, hw_len.trans hfl_le⟩, hw_eq⟩
  exact ((Set.finite_univ.prod (finite_lists_length_le N)).image _).subset hsub

private lemma quad_reflection_descent [Fintype I] {x : Biclosed M} (hq : QuadCross x) :
    ∃ (y : Biclosed M) (a b c d : RootSpace I) (ca cb cc cd : ℝ),
      a ∈ y.val ∧ b ∈ y.val ∧ a ≠ b ∧
      c ∈ positiveRoots M \ y.val ∧ d ∈ positiveRoots M \ y.val ∧ c ≠ d ∧
      0 < ca ∧ 0 < cb ∧ 0 < cc ∧ 0 < cd ∧
      ca • a + cb • b = cc • c + cd • d ∧
      (ca • a + cb • b).sum (fun _ z => z) = 1 ∧
      ∀ i : I,
        simpleRoot i = a ∨ simpleRoot i = b ∨ simpleRoot i = c ∨ simpleRoot i = d ∨
        ((ca • a + cb • b).sum fun j z => z * cartan M j i) ≤ 0 := by
  obtain ⟨a₀, b₀, c₀, d₀, ca₀, cb₀, cc₀, cd₀, ha₀, hb₀, hab₀, hc₀, hd₀, hcd₀,
    hca₀, hcb₀, hcc₀, hcd₀', heq₀⟩ := hq
  let p₀ : RootSpace I := ca₀ • a₀ + cb₀ • b₀
  let wmin : ℝ := min (min ca₀ cb₀) (min cc₀ cd₀)
  have hwmin_pos : 0 < wmin := lt_min (lt_min hca₀ hcb₀) (lt_min hcc₀ hcd₀')
  let H : ℝ := ht p₀ / wmin
  let B : Set (RootSpace I) := {r : RootSpace I | r ∈ positiveRoots M ∧ ht r ≤ H}
  have hBfin : B.Finite := finite_roots_ht_le M H
  let Quad4 := RootSpace I × RootSpace I × RootSpace I × RootSpace I
  let Valid : Set Quad4 :=
    {q | ∃ y : Biclosed M,
      q.1 ∈ y.val ∧ q.2.1 ∈ y.val ∧ q.1 ≠ q.2.1 ∧
      q.2.2.1 ∈ positiveRoots M \ y.val ∧ q.2.2.2 ∈ positiveRoots M \ y.val ∧
      q.2.2.1 ≠ q.2.2.2 ∧
      ca₀ • q.1 + cb₀ • q.2.1 = cc₀ • q.2.2.1 + cd₀ • q.2.2.2 ∧
      ht (ca₀ • q.1 + cb₀ • q.2.1) ≤ ht p₀}
  have hValid_sub : Valid ⊆ B ×ˢ (B ×ˢ (B ×ˢ B)) := by
    rintro ⟨a, b, c, d⟩ ⟨y, ha, hb, _, hc, hd, _, heq, hle⟩
    have ha_pos : 0 < ht a := ht_pos (y.2.1 ha)
    have hb_pos : 0 < ht b := ht_pos (y.2.1 hb)
    have hc_pos : 0 < ht c := ht_pos hc.1
    have hd_pos : 0 < ht d := ht_pos hd.1
    have hp_ab : ht (ca₀ • a + cb₀ • b) = ca₀ * ht a + cb₀ * ht b := by
      rw [ht_add, ht_smul, ht_smul]
    have hp_cd : ht (ca₀ • a + cb₀ • b) = cc₀ * ht c + cd₀ * ht d := by
      rw [heq, ht_add, ht_smul, ht_smul]
    have hca_ge : wmin ≤ ca₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hcb_ge : wmin ≤ cb₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hcc_ge : wmin ≤ cc₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hcd_ge : wmin ≤ cd₀ := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨⟨y.2.1 ha, (le_div_iff₀ hwmin_pos).mpr ?_⟩,
      ⟨y.2.1 hb, (le_div_iff₀ hwmin_pos).mpr ?_⟩,
      ⟨hc.1, (le_div_iff₀ hwmin_pos).mpr ?_⟩,
      ⟨hd.1, (le_div_iff₀ hwmin_pos).mpr ?_⟩⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  have hValid_fin : Valid.Finite :=
    (hBfin.prod (hBfin.prod (hBfin.prod hBfin))).subset hValid_sub
  let Vfin : Finset Quad4 := hValid_fin.toFinset
  have hVne : Vfin.Nonempty := by
    refine ⟨(a₀, b₀, c₀, d₀), hValid_fin.mem_toFinset.mpr ?_⟩
    exact ⟨x, ha₀, hb₀, hab₀, hc₀, hd₀, hcd₀, heq₀, le_rfl⟩
  let obj : Quad4 → ℝ := fun q => ht (ca₀ • q.1 + cb₀ • q.2.1)
  obtain ⟨⟨a, b, c, d⟩, hmin_mem, hmin_le⟩ := Vfin.exists_min_image obj hVne
  obtain ⟨y, ha, hb, hab, hc, hd, hcd, heq, hle_p₀⟩ := hValid_fin.mem_toFinset.mp hmin_mem
  dsimp only at ha hb hab hc hd hcd heq hle_p₀
  let p : RootSpace I := ca₀ • a + cb₀ • b
  have hmin_desc : ∀ i : I,
      simpleRoot i = a ∨ simpleRoot i = b ∨ simpleRoot i = c ∨ simpleRoot i = d ∨
      (p.sum fun j z => z * cartan M j i) ≤ 0 := by
    intro i
    by_cases h1 : simpleRoot i = a
    · exact Or.inl h1
    by_cases h2 : simpleRoot i = b
    · exact Or.inr (Or.inl h2)
    by_cases h3 : simpleRoot i = c
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4 : simpleRoot i = d
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    right; right; right; right
    by_contra hgt
    push Not at hgt
    have ha_ne : a ≠ simpleRoot i := Ne.symm h1
    have hb_ne : b ≠ simpleRoot i := Ne.symm h2
    have hc_ne : c ≠ simpleRoot i := Ne.symm h3
    have hd_ne : d ≠ simpleRoot i := Ne.symm h4
    let q' : Quad4 := (reflect M a i, reflect M b i, reflect M c i, reflect M d i)
    have hp'_eq : ca₀ • reflect M a i + cb₀ • reflect M b i = reflect M p i := by
      simp only [p, reflect_add', reflect_smul']
    have hcd'_eq : ca₀ • reflect M a i + cb₀ • reflect M b i =
        cc₀ • reflect M c i + cd₀ • reflect M d i := by
      rw [hp'_eq]
      have h1' := congrArg (fun v => reflect M v i) heq
      simpa only [p, reflect_add', reflect_smul'] using h1'
    have hht_lt : ht (ca₀ • reflect M a i + cb₀ • reflect M b i) < ht p := by
      rw [hp'_eq, ht_reflect, ← pair_sum_eq_two_bilin]
      linarith
    have hq'_mem : q' ∈ Vfin := by
      refine hValid_fin.mem_toFinset.mpr ⟨turn (finite_away M) i y,
        turn_mem_of_mem y i ha ha_ne, turn_mem_of_mem y i hb hb_ne,
        fun h => hab (reflect_inj M i h),
        turn_not_mem_of_not_mem y i hc hc_ne, turn_not_mem_of_not_mem y i hd hd_ne,
        fun h => hcd (reflect_inj M i h), hcd'_eq, hht_lt.le.trans hle_p₀⟩
    have hge := hmin_le q' hq'_mem
    change ht p ≤ ht (ca₀ • reflect M a i + cb₀ • reflect M b i) at hge
    linarith
  have hp_ht_pos : 0 < ht p := by
    rw [show ht p = ca₀ * ht a + cb₀ * ht b by simp only [p, ht_add, ht_smul]]
    exact add_pos (mul_pos hca₀ (ht_pos (y.2.1 ha))) (mul_pos hcb₀ (ht_pos (y.2.1 hb)))
  let invH : ℝ := (ht p)⁻¹
  have hinvH_pos : 0 < invH := inv_pos.mpr hp_ht_pos
  have hscaled_p : (invH * ca₀) • a + (invH * cb₀) • b = invH • p := by
    simp only [p, smul_add, mul_smul]
  have hscaled_eq : (invH * ca₀) • a + (invH * cb₀) • b =
      (invH * cc₀) • c + (invH * cd₀) • d := by
    calc (invH * ca₀) • a + (invH * cb₀) • b = invH • p := hscaled_p
      _ = invH • (cc₀ • c + cd₀ • d) := by dsimp only [p]; rw [heq]
      _ = (invH * cc₀) • c + (invH * cd₀) • d := by simp only [smul_add, mul_smul]
  have hnorm1 : ((invH * ca₀) • a + (invH * cb₀) • b).sum (fun _ z => z) = 1 := by
    rw [hscaled_p, ← ht_eq_finsupp_sum, ht_smul]
    exact inv_mul_cancel₀ hp_ht_pos.ne'
  refine ⟨y, a, b, c, d, invH * ca₀, invH * cb₀, invH * cc₀, invH * cd₀,
    ha, hb, hab, hc, hd, hcd,
    mul_pos hinvH_pos hca₀, mul_pos hinvH_pos hcb₀,
    mul_pos hinvH_pos hcc₀, mul_pos hinvH_pos hcd₀',
    hscaled_eq, hnorm1, fun i => ?_⟩
  rcases hmin_desc i with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · right; right; right; right
    rw [hscaled_p, Finsupp.sum_smul_index (fun _ => zero_mul _)]
    have hfac : (p.sum fun j z => (invH * z) * cartan M j i) =
        invH * (p.sum fun j z => z * cartan M j i) := by
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ => by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hinvH_pos.le h5

private lemma quad_full_span_rank3 [Fintype I] (rk : Nat.card I = 3) {y : Biclosed M}
    {a b c d : RootSpace I} {ca cb cc cd : ℝ}
    (ha : a ∈ y.val) (hb : b ∈ y.val) (hab : a ≠ b)
    (hc : c ∈ positiveRoots M \ y.val) (hd : d ∈ positiveRoots M \ y.val) (hcd : c ≠ d)
    (hca : 0 < ca) (hcb : 0 < cb) (hcc : 0 < cc) (hcd' : 0 < cd)
    (heq : ca • a + cb • b = cc • c + cd • d) :
    ∀ g : RootSpace I →ₗ[ℝ] ℝ, g a = 0 → g b = 0 → g c = 0 → g d = 0 → g = 0 := by
  have hfr : Module.finrank ℝ (RootSpace I) = 3 := by
    simp [RootSpace, Module.finrank_finsupp, ← Nat.card_eq_fintype_card, rk]
  have hne_an : ∀ u ∈ y.val, ∀ r ∈ positiveRoots M \ y.val, u ≠ -r := by
    intro u hu r hr h
    apply ne_zero_of_mem_positiveRoots hr.1
    ext i
    have h1 := (y.2.1 hu).1 i
    have h2 := hr.1.1 i
    rw [h, Finsupp.neg_apply] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith
  have hnc : -c ≠ -d := fun h => hcd (neg_injective h)
  let s : Finset (RootSpace I) := {a, b, -c, -d}
  have h1 : a ∉ ({b, -c, -d} : Finset (RootSpace I)) := by
    simp [hab, hne_an a ha c hc, hne_an a ha d hd]
  have h2 : b ∉ ({-c, -d} : Finset (RootSpace I)) := by
    simp [hne_an b hb c hc, hne_an b hb d hd]
  have h3 : (-c) ∉ ({-d} : Finset (RootSpace I)) := by simp [hnc]
  let w : RootSpace I → ℝ := fun u =>
    if u = a then ca else if u = b then cb else if u = -c then cc else cd
  have hs_sub : (↑s : Set (RootSpace I)) ⊆ Signed y := by
    intro u hu
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact .inl ha
    · exact .inl hb
    · exact .inr ⟨c, hc, rfl⟩
    · exact .inr ⟨d, hd, rfl⟩
  have hw_pos : ∀ u ∈ s, 0 < w u := by
    intro u hu
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · simp [w, hca]
    · simp [w, hab.symm, hcb]
    · simp [w, (hne_an a ha c hc).symm, (hne_an b hb c hc).symm, hcc]
    · simp [w, (hne_an a ha d hd).symm, (hne_an b hb d hd).symm, hnc.symm, hcd']
  have hsum : ∑ u ∈ s, w u • u = 0 := by
    simp only [s, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_singleton, w, ↓reduceIte, hab.symm, (hne_an a ha c hc).symm,
      (hne_an b hb c hc).symm, (hne_an a ha d hd).symm, (hne_an b hb d hd).symm, hnc.symm]
    have hsub : ca • a + cb • b - (cc • c + cd • d) = 0 := sub_eq_zero.mpr heq
    simpa only [smul_neg, sub_eq_add_neg, neg_add, add_assoc] using hsub
  have hs_ne : s.Nonempty := ⟨a, by simp [s]⟩
  intro g hga hgb hgc hgd
  have hker : (↑s : Set (RootSpace I)) ⊆ LinearMap.ker g := by
    intro u hu
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact LinearMap.mem_ker.mpr hga
    · exact LinearMap.mem_ker.mpr hgb
    · exact LinearMap.mem_ker.mpr (by rw [map_neg, hgc, neg_zero])
    · exact LinearMap.mem_ker.mpr (by rw [map_neg, hgd, neg_zero])
  have hdim : 3 ≤ Module.finrank ℝ (LinearMap.ker g) :=
    circuit_dimension hs_ne hs_sub hw_pos hsum hker
  have htop : LinearMap.ker g = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  apply LinearMap.ext; intro v
  have hv : v ∈ LinearMap.ker g := by rw [htop]; trivial
  exact LinearMap.mem_ker.mp hv

/-- **Standalone H2 Theorem**: exact match to `OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1.H2`. -/
private theorem h2_solution :
    ∀ (T : Type) [Finite T], Nat.card T = 3 → ∀ D : CoxeterMatrix T,
      ¬ (∀ X : Biclosed D, ∀ G : Set (RootSpace T), G.Finite → G ⊆ positiveRoots D →
        ∃ f : RootSpace T →ₗ[ℝ] ℝ,
          (∀ a ∈ G, a ∈ X.val → 0 < f a) ∧ ∀ a ∈ G, a ∉ X.val → f a < 0) →
      ∃ (Y : Biclosed D) (a b c d : RootSpace T) (ca cb cc cd : ℝ),
        a ∈ Y.val ∧ b ∈ Y.val ∧ a ≠ b ∧
        c ∈ positiveRoots D \ Y.val ∧ d ∈ positiveRoots D \ Y.val ∧ c ≠ d ∧
        0 < ca ∧ 0 < cb ∧ 0 < cc ∧ 0 < cd ∧
        ca • a + cb • b = cc • c + cd • d ∧
        (ca • a + cb • b).sum (fun _ z => z) = 1 ∧
        (∀ g : RootSpace T →ₗ[ℝ] ℝ, g a = 0 → g b = 0 → g c = 0 → g d = 0 → g = 0) ∧
        ∀ i : T,
          simpleRoot i = a ∨ simpleRoot i = b ∨ simpleRoot i = c ∨ simpleRoot i = d ∨
          ((ca • a + cb • b).sum fun j z => z * cartan D j i) ≤ 0 := by
  intro T _ rk D hfail
  let _ : Fintype T := Fintype.ofFinite T
  push Not at hfail
  obtain ⟨X, G, hGfin, hGsub, hGno⟩ := hfail
  let U : Set (RootSpace T) := (G ∩ X.val) ∪ (fun z => -z) '' (G \ X.val)
  have hUfin : U.Finite := (hGfin.inter_of_left _).union (hGfin.sdiff.image _)
  have hUsub : U ⊆ Signed X := Set.union_subset_union Set.inter_subset_right
    (Set.image_mono (Set.sdiff_subset_sdiff_left hGsub))
  have hno : ¬ ∃ f : RootSpace T →ₗ[ℝ] ℝ, ∀ u ∈ U, 0 < f u := by
    rintro ⟨f, hf⟩
    obtain ⟨a, ha, hx, hge⟩ := hGno f (fun a ha hx => hf a (.inl ⟨ha, hx⟩))
    have hneg := hf (-a) (.inr ⟨a, ⟨ha, hx⟩, rfl⟩)
    rw [map_neg, neg_pos] at hneg
    linarith
  obtain ⟨s, w, hs_ne, hs_sub, hw_pos, hsum⟩ :=
    exists_pos_zero_sum_of_no_strict_finite hUfin hno
  have hWpos : 0 < ∑ u ∈ s, w u := Finset.sum_pos hw_pos hs_ne
  have hz : (0 : RootSpace T) ∈ convexHull ℝ (↑s : Set (RootSpace T)) := by
    refine Finset.mem_convexHull'.mpr ⟨fun u => (∑ v ∈ s, w v)⁻¹ * w u,
      fun u hu => mul_nonneg (inv_nonneg.mpr hWpos.le) (hw_pos u hu).le, ?_, ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hWpos.ne']
    · simp only [mul_smul, ← Finset.smul_sum, hsum, smul_zero]
  rw [convexHull_eq_union] at hz
  obtain ⟨t, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨ht_sub, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨hai, hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨d, hd_nn, hd_sum1, hd_sum0⟩ := Finset.mem_convexHull'.mp hz
  let F₀ : Finset (RootSpace T) := t.filter (fun u => d u ≠ 0)
  have hF₀_sub : F₀ ⊆ t := Finset.filter_subset _ _
  have hd_zero : ∀ u ∈ t, u ∉ F₀ → d u = 0 := fun u hu hnot =>
    by_contra fun hne => hnot (Finset.mem_filter.mpr ⟨hu, hne⟩)
  have hF₀_sum1 : ∑ u ∈ F₀, d u = 1 := (Finset.sum_subset hF₀_sub hd_zero).trans hd_sum1
  have hF₀_sum0 : ∑ u ∈ F₀, d u • u = 0 :=
    (Finset.sum_subset hF₀_sub fun u hu hnot => by rw [hd_zero u hu hnot, zero_smul]).trans hd_sum0
  have hF₀_ne : F₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hF₀_sum1
    norm_num at hF₀_sum1
  have hF₀_signed : (↑F₀ : Set (RootSpace T)) ⊆ Signed X := fun u hu =>
    hUsub (hs_sub (ht_sub (hF₀_sub hu)))
  have hF₀_pos : ∀ u ∈ F₀, 0 < d u := fun u hu =>
    (hd_nn u (hF₀_sub hu)).lt_of_ne (Ne.symm (Finset.mem_filter.mp hu).2)
  have hge4 : 4 ≤ F₀.card := four_term_zero_min hF₀_ne hF₀_signed hF₀_pos hF₀_sum0
  have : Nonempty (↥t) := by
    obtain ⟨u, hu⟩ := hF₀_ne
    exact ⟨u, hF₀_sub hu⟩
  have hsz := hai.finrank_vectorSpan_add_one
  rw [Fintype.card_coe] at hsz
  have hfr : Module.finrank ℝ (RootSpace T) = 3 := by
    simp [RootSpace, Module.finrank_finsupp, ← Nat.card_eq_fintype_card, rk]
  have hle3 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : ↥t → RootSpace T))) ≤ 3 := by
    have h1 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : ↥t → RootSpace T)))
    omega
  have hle_t : F₀.card ≤ t.card := Finset.card_le_card hF₀_sub
  have hcard4 : F₀.card = 4 := by omega
  have hquad0 : ∃ Y₀ : Biclosed D, QuadCross Y₀ := by
    rcases four_circuit_shape X hcard4 hF₀_signed hF₀_pos hF₀_sum0 with hq | ht | htc
    · exact ⟨X, hq⟩
    · exact tri_implies_quad ht
    · exact tri_implies_quad htc
  obtain ⟨Y₀, hq₀⟩ := hquad0
  obtain ⟨Y, a, b, c, d', ca, cb, cc, cd, ha, hb, hab, hc, hd, hcd, hca, hcb, hcc, hcd',
    heq, hnorm1, hdesc⟩ := quad_reflection_descent hq₀
  exact ⟨Y, a, b, c, d', ca, cb, cc, cd, ha, hb, hab, hc, hd, hcd, hca, hcb, hcc, hcd',
    heq, hnorm1, quad_full_span_rank3 rk ha hb hab hc hd hcd hca hcb hcc hcd' heq, hdesc⟩

end QuadrangleDescent

end H2Quad230

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1.H2 :=
  H2Quad230.h2_solution
