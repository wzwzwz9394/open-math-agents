import OMAReductions.R_arxiv_2502_05875_R1_H2_R3

/-!
# Every finite-rank extended weak order occurs as a closed interval

For a fixed spacing we construct a single countable Coxeter system.
Its diagram is bipartite, connected, has maximum degree three, and
has only finite pair orders. The spacing gives a lower bound for
the girth. Rows of a decoded finite matrix select the rays to use.

First replace each infinite bond by two bonds of order three using
three-node blocks. Then expand each vertex into a long initial part
of its ray, with at most one external bond at each position. The
block sums of simple roots are real roots, have the prescribed Gram
matrix and give a section containing exactly the original positive
roots. This last assertion follows by a descent in squared height.

Choose signs off the section by a lexicographic cut. Every label
extends in this way, and these extensions form a closed interval.
Parabolic restriction identifies the required intervals in arbitrary
rank and supplies left and right adjoints.

The theoretical researcher constructed the sections and countable
diagram and proved the interval and projection statements. The
independent researcher supplied the geometric representation, the
parabolic support proof and the lexicographic lift. This reuses our
R1.H2.R2 reduction and its proof of H2, and the marked embedding in
R1.H2.R2.H1.R1.H4.R1.H4.R1 and its H1 proof. The parabolic maps
build on the R1 reduction by @bigdegenenergy and the original statement.
-/

noncomputable section

namespace ParabolicSupportH2Proof221

open CoxeterSystem Finset OMA.S_arxiv_2502_05875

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

private theorem exists_parabolic_word_of_support {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {i : B} (J : Finset B)
    (hpos : IsPosVec (titsRep cs w (Pi.single i 1)))
    (hsupp : ∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) :
    ∃ (l : List B) (k : B), (∀ j ∈ l, j ∈ J) ∧ k ∈ J ∧
      titsRep cs w (Pi.single i 1) = titsRep cs (cs.wordProd l) (Pi.single k 1) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (w : W) (i : B),
      IsPosVec (titsRep cs w (Pi.single i 1)) →
      (∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) →
      (∃ v : W, cs.length v = n ∧ IsNegVec (titsRep cs v (titsRep cs w (Pi.single i 1)))) →
      ∃ (l : List B) (k : B), (∀ j ∈ l, j ∈ J) ∧ k ∈ J ∧
        titsRep cs w (Pi.single i 1) = titsRep cs (cs.wordProd l) (Pi.single k 1) by
    refine hgen (cs.length (cs.simple i * w⁻¹)) w i hpos hsupp
      ⟨cs.simple i * w⁻¹, rfl, ?_⟩
    have heq : titsRep cs (cs.simple i * w⁻¹) (titsRep cs w (Pi.single i 1)) =
        -(Pi.single i (1 : ℝ)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
        titsRep_simple, sRefl_single_self]
    rw [heq]
    unfold IsNegVec
    simpa using isPosVec_single i
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i hpos hsupp ⟨v, hvlen, hvneg⟩
    set q := titsRep cs w (Pi.single i 1)
    have hv1 : v ≠ 1 := by
      intro h1
      subst h1
      simp only [map_one, Module.End.one_apply] at hvneg
      apply hpos.2
      ext r
      have h1 : 0 ≤ q r := hpos.1 r
      have h2 : 0 ≤ -(q r) := hvneg.1 r
      change q r = 0
      linarith
    obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hv1
    set z := v * cs.simple t
    have hzl : cs.length z + 1 = cs.length v := cs.isRightDescent_iff.mp ht
    have hzt : ¬ cs.IsRightDescent z t :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp ht
    have hvz : v = z * cs.simple t := by simp [z, mul_assoc]
    have hzv : titsRep cs z (sRefl M t q) = titsRep cs v q := by
      rw [← titsRep_simple cs t, ← Module.End.mul_apply, ← map_mul, ← hvz]
    by_cases htJ : t ∈ J
    · have hq'eq : sRefl M t q = titsRep cs (cs.simple t * w) (Pi.single i 1) := by
        rw [map_mul, Module.End.mul_apply, titsRep_simple]
      rcases titsRep_root_pos_or_neg cs (cs.simple t * w) i with hq'_pos | hq'_neg
      · have hq'_supp : ∀ j ∉ J, titsRep cs (cs.simple t * w) (Pi.single i 1) j = 0 := by
          intro j hjJ
          have hjt : j ≠ t := fun h => hjJ (h ▸ htJ)
          rw [← hq'eq, sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hjt, mul_zero, sub_zero]
          exact hsupp j hjJ
        have hvneg' : IsNegVec (titsRep cs z (titsRep cs (cs.simple t * w) (Pi.single i 1))) := by
          rwa [← hq'eq, hzv]
        obtain ⟨l', k, hl'J, hkJ, hrep'⟩ :=
          ih (cs.length z) (by omega) (cs.simple t * w) i hq'_pos hq'_supp ⟨z, rfl, hvneg'⟩
        refine ⟨t :: l', k, ?_, hkJ, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact htJ
          · exact hl'J j hj'
        · calc q = sRefl M t (sRefl M t q) := by
                rw [← Module.End.mul_apply, sRefl_mul_self, Module.End.one_apply]
            _ = titsRep cs (cs.simple t) (titsRep cs (cs.wordProd l') (Pi.single k 1)) := by
                rw [titsRep_simple, hq'eq, hrep']
            _ = titsRep cs (cs.wordProd (t :: l')) (Pi.single k 1) := by
                rw [wordProd_cons, map_mul, Module.End.mul_apply]
      · rw [← hq'eq] at hq'_neg
        obtain ⟨c, hcpos, hqc⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos hq'_neg
        have hnorm : bilinForm M q q = 1 := bilinForm_root cs w i
        have hc2 : c * c = 1 := by
          rw [hqc] at hnorm
          unfold bilinForm at hnorm
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bilin_smul,
            bilin_single, cEntry_self] at hnorm
          linarith
        have hc1 : c = 1 := by nlinarith
        refine ⟨[], t, by simp, htJ, ?_⟩
        rw [hqc, hc1, one_smul, wordProd_nil, map_one, Module.End.one_apply]
    · have hbilin_le : bilin M t q ≤ 0 := by
        unfold bilin
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases hjt : j = t
        · subst hjt
          rw [hsupp j htJ, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (cEntry_nonpos_of_ne M (Ne.symm hjt)) (hpos.1 j)
      have hc : 0 ≤ -2 * bilin M t q := by linarith
      have hzq_neg : IsNegVec (titsRep cs z q) := by
        have hdecomp : -(titsRep cs z q) =
            (1 : ℝ) • (-(titsRep cs v q)) +
            (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
          have hs : sRefl M t q = q + (-2 * bilin M t q) • Pi.single t 1 := by
            rw [sRefl_apply]
            ext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have h1 : titsRep cs v q =
              titsRep cs z q + (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
            rw [← hzv, hs, map_add, map_smul]
          ext r
          have h1r := congrFun h1 r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1r
          simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        unfold IsNegVec
        rw [hdecomp]
        exact isPosVec_add_smul hvneg (titsRep_pos_of_not_isRightDescent cs z t hzt)
          zero_le_one hc (Or.inl zero_lt_one)
      exact ih (cs.length z) (by omega) w i hpos hsupp ⟨z, rfl, hzq_neg⟩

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

theorem parabolic_support_h2 :
    ∀ (I : Type) (M : CoxeterMatrix I) (J : Finset I) (x : RootSpace I),
    x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧
        w.foldl (reflect M) (simpleRoot i)=x := by
  intro I M J x hx hsupp
  classical
  rcases hx with ⟨hx_nn, i0, w0, hw0⟩
  let K : Finset I := J ∪ {i0} ∪ w0.toFinset
  have hi0K : i0 ∈ K := by simp [K]
  have hw0K : ∀ j ∈ w0, j ∈ K := by
    intro j hj
    simp [K, hj]
  let s0 : ↥K := ⟨i0, hi0K⟩
  obtain ⟨L0, hL0⟩ := lift_list_mem K w0 hw0K
  let MK := restrictMatrix M K
  let cs := MK.toCoxeterSystem
  let q : ↥K → ℝ := titsRep cs (cs.wordProd L0.reverse) (Pi.single s0 1)
  have hemb_q : emb K q = x := by
    calc emb K q
      _ = (L0.map Subtype.val).foldl (reflect M) (emb K (Pi.single s0 1)) := by
            rw [foldl_reflect_emb M K L0 (Pi.single s0 1)]
      _ = w0.foldl (reflect M) (simpleRoot i0) := by
            rw [hL0, emb_single K s0]
      _ = x := hw0
  have hq_val : ∀ s : ↥K, q s = x s.1 := by
    intro s
    rw [← emb_apply_mem K q s.2, hemb_q]
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 : bilinForm MK q q = 1 := bilinForm_root cs (cs.wordProd L0.reverse) s0
    rw [h0, bilinForm_zero_left] at h1
    norm_num at h1
  have hq_pos : IsPosVec q := ⟨fun s => by rw [hq_val s]; exact hx_nn s.1, hq_ne⟩
  let J' : Finset ↥K := Finset.univ.filter fun s : ↥K => s.1 ∈ J
  have hq_supp : ∀ s ∉ J', q s = 0 := by
    intro s hs
    have hsJ : s.1 ∉ J := by simpa [J'] using hs
    rw [hq_val s]
    exact hsupp s.1 hsJ
  obtain ⟨l, k, hlJ', hkJ', hq_eq⟩ := exists_parabolic_word_of_support cs J' hq_pos hq_supp
  refine ⟨k.1, l.reverse.map Subtype.val, (Finset.mem_filter.mp hkJ').2, ?_, ?_⟩
  · intro j hj
    rcases List.mem_map.mp hj with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp (hlJ' s (List.mem_reverse.mp hs))).2
  · rw [← emb_single K k, foldl_reflect_emb M K l.reverse (Pi.single k 1),
      List.reverse_reverse, ← hq_eq, hemb_q]

private lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr

private lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]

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
end ParabolicSupportH2Proof221
end

namespace Ind234
open OMA.S_arxiv_2502_05875

private theorem ind_lex_trichotomy {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    (w : RootSpace U) :
    (∀ k : Fin n, q k w = 0) ∨
      (∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ 0 < q k w) ∨
      (∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ q k w < 0) := by
  classical
  by_cases h0 : ∀ k : Fin n, q k w = 0
  · exact Or.inl h0
  · push Not at h0
    let S : Finset (Fin n) := Finset.univ.filter (fun k => q k w ≠ 0)
    have hS : S.Nonempty := by
      obtain ⟨k, hk⟩ := h0
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    let k := S.min' hS
    have hk_mem : k ∈ S := Finset.min'_mem S hS
    have hk_ne : q k w ≠ 0 := (Finset.mem_filter.mp hk_mem).2
    have hlt : ∀ m : Fin n, m < k → q m w = 0 := by
      intro m hm
      by_contra hne
      have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩
      exact not_le_of_gt hm (Finset.min'_le S m hmS)
    rcases lt_or_gt_of_ne hk_ne with hneg | hpos
    · exact Or.inr (Or.inr ⟨k, hlt, hneg⟩)
    · exact Or.inr (Or.inl ⟨k, hlt, hpos⟩)

theorem ind_lex_pos_not_zero {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {w : RootSpace U}
    (hp : ∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ 0 < q k w) :
    ¬ (∀ k : Fin n, q k w = 0) := by
  obtain ⟨k, _, hk⟩ := hp
  intro hz
  linarith [hz k]

private theorem ind_lex_pos_not_neg {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {w : RootSpace U}
    (hp : ∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ 0 < q k w)
    (hn : ∃ k : Fin n, (∀ m : Fin n, m < k → q m w = 0) ∧ q k w < 0) : False := by
  obtain ⟨k1, h1, hp1⟩ := hp
  obtain ⟨k2, h2, hn2⟩ := hn
  rcases lt_trichotomy k1 k2 with hlt | rfl | hgt
  · linarith [h2 k1 hlt]
  · linarith
  · linarith [h1 k2 hgt]

private theorem ind_lex_pos_add {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {u v : RootSpace U} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hu : ∃ k : Fin n, (∀ m : Fin n, m < k → q m u = 0) ∧ 0 < q k u)
    (hv : ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m v = 0) ∧ q k v < 0)) :
    ∃ k : Fin n, (∀ m : Fin n, m < k → q m (s • u + t • v) = 0) ∧ 0 < q k (s • u + t • v) := by
  obtain ⟨ku, hku, hpu⟩ := hu
  rcases ind_lex_trichotomy q v with hv0 | ⟨kv, hkv, hpv⟩ | hvn
  · refine ⟨ku, fun m hm => ?_, ?_⟩
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m hm, hv0 m]
      ring
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv0 ku, mul_zero, add_zero]
      exact mul_pos hs hpu
  · rcases eq_or_lt_of_le ht with rfl | htpos
    · refine ⟨ku, fun m hm => ?_, ?_⟩
      · rw [zero_smul, add_zero, map_smul, smul_eq_mul, hku m hm, mul_zero]
      · rw [zero_smul, add_zero, map_smul, smul_eq_mul]
        exact mul_pos hs hpu
    · rcases lt_trichotomy ku kv with hlt | rfl | hgt
      · refine ⟨ku, fun m hm => ?_, ?_⟩
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m hm, hkv m (hm.trans hlt)]
          ring
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hkv ku hlt, mul_zero, add_zero]
          exact mul_pos hs hpu
      · refine ⟨ku, fun m hm => ?_, ?_⟩
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m hm, hkv m hm]
          ring
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          exact add_pos (mul_pos hs hpu) (mul_pos htpos hpv)
      · refine ⟨kv, fun m hm => ?_, ?_⟩
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku m (hm.trans hgt), hkv m hm]
          ring
        · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hku kv hgt, mul_zero, zero_add]
          exact mul_pos htpos hpv
  · exact (hv hvn).elim

private theorem ind_lex_neg_add {U : Type} {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    {u v : RootSpace U} {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hu : ∃ k : Fin n, (∀ m : Fin n, m < k → q m u = 0) ∧ q k u < 0)
    (hv : ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m v = 0) ∧ 0 < q k v)) :
    ∃ k : Fin n, (∀ m : Fin n, m < k → q m (s • u + t • v) = 0) ∧ q k (s • u + t • v) < 0 := by
  have hu' : ∃ k : Fin n, (∀ m : Fin n, m < k → q m (-u) = 0) ∧ 0 < q k (-u) := by
    obtain ⟨k, hk, hkn⟩ := hu
    exact ⟨k, fun m hm => by rw [map_neg, hk m hm, neg_zero], by rw [map_neg]; linarith⟩
  have hv' : ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m (-v) = 0) ∧ q k (-v) < 0) := by
    rintro ⟨k, hk, hkn⟩
    apply hv
    refine ⟨k, fun m hm => ?_, ?_⟩
    · have := hk m hm; rw [map_neg] at this; linarith
    · rw [map_neg] at hkn; linarith
  obtain ⟨k, hk, hkp⟩ := ind_lex_pos_add q hs ht hu' hv'
  refine ⟨k, fun m hm => ?_, ?_⟩
  · have := hk m hm
    rw [smul_neg, smul_neg, ← neg_add, map_neg] at this
    linarith
  · rw [smul_neg, smul_neg, ← neg_add, map_neg] at hkp
    linarith

theorem ind_lift_exists {T U : Type} {D : CoxeterMatrix T} {M : CoxeterMatrix U}
    (f : RootSpace T →ₗ[ℝ] RootSpace U) (inj : Function.Injective f)
    (flat : ∀ a : RootSpace T, f a ∈ positiveRoots M ↔ a ∈ positiveRoots D)
    {n : ℕ} (q : Fin n → RootSpace U →ₗ[ℝ] ℝ)
    (ker : ∀ w : RootSpace U, (∀ k : Fin n, q k w = 0) ↔ ∃ a : RootSpace T, f a = w)
    (h0M : (0 : RootSpace U) ∉ positiveRoots M)
    (X : Biclosed D) :
    ∃ L : Biclosed M, ∀ r : RootSpace U, r ∈ L.val ↔
      r ∈ positiveRoots M ∧
        ((∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) ∨
          ∃ a ∈ X.val, f a = r) := by
  let W : Set (RootSpace U) :=
    {r | r ∈ positiveRoots M ∧
      ((∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) ∨
        ∃ a ∈ X.val, f a = r)}
  have not_neg_of_mem : ∀ {r : RootSpace U}, r ∈ W →
      ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ q k r < 0) := by
    rintro r ⟨_, hrp | ⟨a, _, rfl⟩⟩ hrn
    · exact ind_lex_pos_not_neg q hrp hrn
    · obtain ⟨k, _, hkn⟩ := hrn
      have hz := (ker (f a)).mpr ⟨a, rfl⟩ k
      linarith
  have not_pos_of_nmem : ∀ {r : RootSpace U}, r ∈ positiveRoots M \ W →
      ¬ (∃ k : Fin n, (∀ m : Fin n, m < k → q m r = 0) ∧ 0 < q k r) := by
    rintro r ⟨hr, hnr⟩ hrp
    exact hnr ⟨hr, Or.inl hrp⟩
  have closed : ClosedInRoots (positiveRoots M) W := by
    intro r1 r2 h1 h2 s t hs ht hst
    refine ⟨hst, ?_⟩
    rcases eq_or_lt_of_le hs with rfl | hspos
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · exfalso; apply h0M; simpa using hst
      · rcases h2.2 with h2p | ⟨a2, ha2, rfl⟩
        · left
          simpa [zero_smul, zero_add] using
            ind_lex_pos_add q htpos le_rfl h2p (not_neg_of_mem h1)
        · right
          rw [zero_smul, zero_add] at hst ⊢
          refine ⟨(0 : ℝ) • a2 + t • a2, ?_, by rw [map_add, map_smul, map_smul, zero_smul, zero_add]⟩
          have hmem : (0 : ℝ) • a2 + t • a2 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, zero_add]
            exact hst
          exact X.2.2.1 a2 a2 ha2 ha2 0 t le_rfl ht hmem
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · rcases h1.2 with h1p | ⟨a1, ha1, rfl⟩
        · left
          exact ind_lex_pos_add q hspos le_rfl h1p (not_neg_of_mem h2)
        · right
          rw [zero_smul, add_zero] at hst ⊢
          refine ⟨s • a1 + (0 : ℝ) • a1, ?_, by rw [map_add, map_smul, map_smul, zero_smul, add_zero]⟩
          have hmem : s • a1 + (0 : ℝ) • a1 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, add_zero]
            exact hst
          exact X.2.2.1 a1 a1 ha1 ha1 s 0 hs le_rfl hmem
      · rcases h1.2 with h1p | ⟨a1, ha1, rfl⟩
        · left
          exact ind_lex_pos_add q hspos ht h1p (not_neg_of_mem h2)
        · rcases h2.2 with h2p | ⟨a2, ha2, rfl⟩
          · left
            rw [add_comm]
            exact ind_lex_pos_add q htpos hs h2p (not_neg_of_mem h1)
          · right
            refine ⟨s • a1 + t • a2, ?_, by rw [map_add, map_smul, map_smul]⟩
            have hmem : s • a1 + t • a2 ∈ positiveRoots D := by
              rw [← flat, map_add, map_smul, map_smul]
              exact hst
            exact X.2.2.1 a1 a2 ha1 ha2 s t hs ht hmem
  have coclosed : ClosedInRoots (positiveRoots M) (positiveRoots M \ W) := by
    intro r1 r2 h1 h2 s t hs ht hst
    refine ⟨hst, ?_⟩
    rcases eq_or_lt_of_le hs with rfl | hspos
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · exfalso; apply h0M; simpa using hst
      · rcases ind_lex_trichotomy q r2 with h2z | h2p | h2n
        · obtain ⟨a2, rfl⟩ := (ker r2).mp h2z
          have ha2_pos : a2 ∈ positiveRoots D := (flat a2).mp h2.1
          have ha2_not : a2 ∉ X.val := fun ha => h2.2 ⟨h2.1, Or.inr ⟨a2, ha, rfl⟩⟩
          rw [zero_smul, zero_add] at hst ⊢
          have hmem : (0 : ℝ) • a2 + t • a2 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, zero_add]
            exact hst
          have hnot : (0 : ℝ) • a2 + t • a2 ∉ X.val :=
            (X.2.2.2 a2 a2 ⟨ha2_pos, ha2_not⟩ ⟨ha2_pos, ha2_not⟩ 0 t le_rfl ht hmem).2
          rintro ⟨_, hpos | ⟨a, ha, heq⟩⟩
          · exact ind_lex_pos_not_zero q hpos ((ker _).mpr ⟨t • a2, map_smul f t a2⟩)
          · rw [← map_smul] at heq
            have : a = t • a2 := inj heq
            apply hnot
            simpa [this] using ha
        · exact (not_pos_of_nmem h2 h2p).elim
        · intro hmem
          have hneg := ind_lex_neg_add q htpos le_rfl h2n (not_pos_of_nmem h1)
          rw [zero_smul, zero_add] at hmem
          rw [zero_smul, add_zero] at hneg
          exact not_neg_of_mem hmem hneg
    · rcases eq_or_lt_of_le ht with rfl | htpos
      · rcases ind_lex_trichotomy q r1 with h1z | h1p | h1n
        · obtain ⟨a1, rfl⟩ := (ker r1).mp h1z
          have ha1_pos : a1 ∈ positiveRoots D := (flat a1).mp h1.1
          have ha1_not : a1 ∉ X.val := fun ha => h1.2 ⟨h1.1, Or.inr ⟨a1, ha, rfl⟩⟩
          rw [zero_smul, add_zero] at hst ⊢
          have hmem : s • a1 + (0 : ℝ) • a1 ∈ positiveRoots D := by
            rw [← flat, map_add, map_smul, map_smul, zero_smul, add_zero]
            exact hst
          have hnot : s • a1 + (0 : ℝ) • a1 ∉ X.val :=
            (X.2.2.2 a1 a1 ⟨ha1_pos, ha1_not⟩ ⟨ha1_pos, ha1_not⟩ s 0 hs le_rfl hmem).2
          rintro ⟨_, hpos | ⟨a, ha, heq⟩⟩
          · exact ind_lex_pos_not_zero q hpos ((ker _).mpr ⟨s • a1, map_smul f s a1⟩)
          · rw [← map_smul] at heq
            have : a = s • a1 := inj heq
            apply hnot
            simpa [this] using ha
        · exact (not_pos_of_nmem h1 h1p).elim
        · intro hmem
          exact not_neg_of_mem hmem (ind_lex_neg_add q hspos le_rfl h1n (not_pos_of_nmem h2))
      · rcases ind_lex_trichotomy q r1 with h1z | h1p | h1n
        · rcases ind_lex_trichotomy q r2 with h2z | h2p | h2n
          · obtain ⟨a1, rfl⟩ := (ker r1).mp h1z
            obtain ⟨a2, rfl⟩ := (ker r2).mp h2z
            have ha1_pos : a1 ∈ positiveRoots D := (flat a1).mp h1.1
            have ha1_not : a1 ∉ X.val := fun ha => h1.2 ⟨h1.1, Or.inr ⟨a1, ha, rfl⟩⟩
            have ha2_pos : a2 ∈ positiveRoots D := (flat a2).mp h2.1
            have ha2_not : a2 ∉ X.val := fun ha => h2.2 ⟨h2.1, Or.inr ⟨a2, ha, rfl⟩⟩
            have hmem : s • a1 + t • a2 ∈ positiveRoots D := by
              rw [← flat, map_add, map_smul, map_smul]
              exact hst
            have hnot : s • a1 + t • a2 ∉ X.val :=
              (X.2.2.2 a1 a2 ⟨ha1_pos, ha1_not⟩ ⟨ha2_pos, ha2_not⟩ s t hs ht hmem).2
            rintro ⟨_, hpos | ⟨a, ha, heq⟩⟩
            · exact ind_lex_pos_not_zero q hpos
                ((ker _).mpr ⟨s • a1 + t • a2, by rw [map_add, map_smul, map_smul]⟩)
            · rw [← map_smul, ← map_smul, ← map_add] at heq
              exact hnot (inj heq ▸ ha)
          · exact (not_pos_of_nmem h2 h2p).elim
          · intro hmem
            rw [add_comm] at hmem
            exact not_neg_of_mem hmem (ind_lex_neg_add q htpos hs h2n (not_pos_of_nmem h1))
        · exact (not_pos_of_nmem h1 h1p).elim
        · intro hmem
          exact not_neg_of_mem hmem (ind_lex_neg_add q hspos ht h1n (not_pos_of_nmem h2))
  exact ⟨⟨W, fun _ h => h.1, closed, coclosed⟩, fun _ => Iff.rfl⟩

end Ind234
noncomputable section
namespace Split234
open OMA.S_arxiv_2502_05875

section

open OMA.S_arxiv_2502_05875

section

open OMA.R_arxiv_2502_05875_R1

variable {I : Type} {M : CoxeterMatrix I} {J : Finset I}
    {N : CoxeterMatrix (↥J)}

private theorem supported_list (w : List I) (hw : ∀ i ∈ w, i ∈ J) :
    ∃ ys : List (↥J), ys.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    obtain ⟨ys,hy⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact ⟨⟨i,hw i (List.mem_cons_self ..)⟩ :: ys,by simp [hy]⟩

private theorem root_face (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (support : ∀ x : RootSpace I, x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧ w.foldl (reflect M) (simpleRoot i)=x)
    (x : RootSpace I) (hx : x ∈ positiveRoots M) :
    (∀ i ∉ J, x i=0) ↔ ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x := by
  constructor
  · intro hm
    obtain ⟨i,w,hi,hw,he⟩ := support x hx hm
    obtain ⟨ys,rfl⟩ := supported_list w hw
    let j : ↥J := ⟨i,hi⟩
    let u := ys.foldl (reflect N) (simpleRoot j)
    have hu : Finsupp.mapDomain Subtype.val u=x := by
      dsimp only [u]
      rw [← foldl_reflect_map_val M N hMN,mapDomain_simpleRoot]
      exact he
    refine ⟨u,⟨(mapDomain_nonneg_iff u).mp ?_,j,ys,rfl⟩,hu⟩
    rw [hu]
    exact hx.1
  · rintro ⟨y,_,rfl⟩ i hi
    rw [Finsupp.mapDomain_of_notMem_range]
    exact fun ⟨j,hj⟩ => hi (hj ▸ j.property)

private theorem face_nonneg {u v : RootSpace I} {a b : ℝ} (hu : u ∈ positiveRoots M)
    (hv : v ∈ positiveRoots M) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ i ∉ J, (a • u + b • v) i=0) : ∀ i ∉ J, u i=0 := by
  intro i hi
  have he := h i hi
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
  exact le_antisymm (le_of_mul_le_mul_left (by
    linarith only [he,mul_nonneg hb (hv.1 i)] : a*u i ≤ a*0) ha) (hu.1 i)

private theorem low_extension (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (face : ∀ x ∈ positiveRoots M, (∀ i ∉ J, x i=0) ↔
      ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x)
    (B : Biclosed N) :
    ∃ C : Biclosed M, C.val = Finsupp.mapDomain Subtype.val '' B.val := by
  let F : RootSpace (↥J) → RootSpace I := Finsupp.mapDomain Subtype.val
  have inj : Function.Injective F := Finsupp.mapDomain_injective Subtype.val_injective
  have maps : ∀ {y}, y ∈ positiveRoots N → F y ∈ positiveRoots M :=
    fun hy => mapDomain_mem_positiveRoots_of_mem M N hMN hy
  have full : ∀ {y}, F y ∈ positiveRoots M → y ∈ positiveRoots N := by
    intro y hy
    obtain ⟨z,hz,eq⟩ := (face _ hy).mp (by
      intro i hi
      dsimp only [F]
      rw [Finsupp.mapDomain_of_notMem_range]
      exact fun ⟨j,hj⟩ => hi (hj ▸ j.property))
    rwa [← inj eq]
  have sub : F '' B.val ⊆ positiveRoots M := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (B.property.1 hy)
  have cl : ClosedInRoots (positiveRoots M) (F '' B.val) := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ a b ha hb hr
    have eq : F (a • u + b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
    exact ⟨_,B.property.2.1 u v hu hv a b ha hb (full (eq.symm ▸ hr)),eq⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ F '' B.val) := by
    rintro u v ⟨ux,hu⟩ ⟨vx,hv⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨y,hy,eq⟩
    have supp := (face _ hr).mpr ⟨y,B.property.1 hy,eq⟩
    have hx : ∃ t, t ∈ positiveRoots N \ B.val ∧ a • F t=a • u ∨ a=0 := by
      by_cases h : a=0
      · exact ⟨0,Or.inr h⟩
      obtain ⟨x,xt,ex⟩ := (face _ ux).mp (face_nonneg ux vx (lt_of_le_of_ne ha (Ne.symm h)) hb supp)
      exact ⟨x,Or.inl ⟨⟨xt,fun hx => hu ⟨x,hx,ex⟩⟩,congrArg (a • ·) ex⟩⟩
    have hv' : ∃ t, t ∈ positiveRoots N \ B.val ∧ b • F t=b • v ∨ b=0 := by
      by_cases h : b=0
      · exact ⟨0,Or.inr h⟩
      have sv : ∀ i ∉ J, (b • v+a • u) i=0 := by rw [add_comm];exact supp
      obtain ⟨x,xt,ex⟩ := (face _ vx).mp (face_nonneg vx ux (lt_of_le_of_ne hb (Ne.symm h)) ha sv)
      exact ⟨x,Or.inl ⟨⟨xt,fun hx => hv ⟨x,hx,ex⟩⟩,congrArg (b • ·) ex⟩⟩
    have both (X Y : RootSpace (↥J)) (hX : X ∈ positiveRoots N \ B.val)
        (hY : Y ∈ positiveRoots N \ B.val) (eqX : a • F X=a • u)
        (eqY : b • F Y=b • v) : False := by
      have he : a • X + b • Y=y := by
        apply inj
        rw [show F (a • X + b • Y)=a • F X + b • F Y from mapDomain_linear_comb _ _ _ _,
          eqX,eqY,eq]
      have h := B.property.2.2 X Y hX hY a b ha hb (he.symm ▸ B.property.1 hy)
      exact h.2 (he.symm ▸ hy)
    rcases hx with ⟨X,⟨hX,eX⟩|rfl⟩ <;> rcases hv' with ⟨Y,⟨hY,eY⟩|rfl⟩
    · exact both X Y hX hY eX eY
    · exact both X X hX hX eX (by simp)
    · exact both Y Y hY hY (by simp) eY
    · exact OMA.R_arxiv_2502_05875_R1.ne_zero_of_mem_positiveRoots hr (by simp)
  exact ⟨⟨_,sub,cl,co⟩,rfl⟩

private theorem complement (x : Biclosed M) :
    ∃ y : Biclosed M, y.val=positiveRoots M \ x.val := by
  have inv : positiveRoots M \ (positiveRoots M \ x.val)=x.val :=
    Set.sdiff_sdiff_cancel_left x.property.1
  exact ⟨⟨_,Set.sdiff_subset,x.property.2.2,by rw [inv];exact x.property.2.1⟩,rfl⟩

private theorem face_maps (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (face : ∀ x ∈ positiveRoots M, (∀ i ∉ J, x i=0) ↔
      ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x) :
    ∃ (r : Biclosed M → Biclosed N) (e g : Biclosed N → Biclosed M),
      (∀ B C, (e B).val ⊆ C.val ↔ B.val ⊆ (r C).val) ∧
      (∀ C B, (r C).val ⊆ B.val ↔ C.val ⊆ (g B).val) ∧
      Function.Surjective r ∧
      (∀ C x, x ∈ (r C).val ↔ x ∈ positiveRoots N ∧ Finsupp.mapDomain Subtype.val x ∈ C.val) ∧
      ∀ C x, x ∈ (e (r C)).val ↔ x ∈ C.val ∧ ∀ i ∉ J, x i=0 := by
  let F : RootSpace (↥J) → RootSpace I := Finsupp.mapDomain Subtype.val
  have inj : Function.Injective F := Finsupp.mapDomain_injective Subtype.val_injective
  have maps : ∀ {y}, y ∈ positiveRoots N → F y ∈ positiveRoots M :=
    fun hy => mapDomain_mem_positiveRoots_of_mem M N hMN hy
  let r : Biclosed M → Biclosed N := fun C =>
    ⟨{x | x ∈ positiveRoots N ∧ F x ∈ C.val}, fun _ hx => hx.1, by
      intro u v hu hv a b ha hb hr
      have eq : F (a • u+b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
      exact ⟨hr,eq.symm ▸ C.property.2.1 _ _ hu.2 hv.2 a b ha hb (eq ▸ maps hr)⟩, by
      intro u v hu hv a b ha hb hr
      refine ⟨hr,?_⟩
      have eq : F (a • u+b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
      have h := C.property.2.2 (F u) (F v)
        ⟨maps hu.1,fun t => hu.2 ⟨hu.1,t⟩⟩
        ⟨maps hv.1,fun t => hv.2 ⟨hv.1,t⟩⟩ a b ha hb (eq ▸ maps hr)
      exact fun t => h.2 (eq ▸ t.2)⟩
  have rr (x) (C : Biclosed M) : x ∈ (r C).val ↔ x ∈ positiveRoots N ∧ F x ∈ C.val := Iff.rfl
  choose e he using low_extension hMN face
  choose cm hm using (complement (M:=M))
  choose cn hn using (complement (M:=N))
  refine ⟨r,e,fun B => cm (e (cn B)),?_,?_,?_,fun C x => rr x C,?_⟩
  · intro B C
    rw [he]
    constructor
    · exact fun sub x hx => (rr x C).mpr ⟨B.property.1 hx,sub ⟨x,hx,rfl⟩⟩
    · rintro sub _ ⟨x,hx,rfl⟩
      exact ((rr x C).mp (sub hx)).2
  · intro C B
    rw [hm,he,hn]
    constructor
    · intro sub x hx
      refine ⟨C.property.1 hx,?_⟩
      rintro ⟨z,⟨hz,hno⟩,rfl⟩
      exact hno (sub ((rr _ _).mpr ⟨hz,hx⟩))
    · intro sub x hx
      obtain ⟨xt,fx⟩ := (rr _ _).mp hx
      by_contra h
      exact (sub fx).2 ⟨x,⟨xt,h⟩,rfl⟩
  · intro B
    refine ⟨e B,Subtype.ext ?_⟩
    ext x
    rw [rr,he]
    constructor
    · rintro ⟨_,y,hy,eq⟩
      rwa [← inj eq]
    · exact fun hx => ⟨B.property.1 hx,x,hx,rfl⟩
  · intro C x
    rw [he]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨ht,hc⟩ := (rr _ _).mp hy
      exact ⟨hc,(face _ (maps ht)).mpr ⟨y,ht,rfl⟩⟩
    · rintro ⟨hx,hs⟩
      obtain ⟨y,ht,rfl⟩ := (face _ (C.property.1 hx)).mp hs
      exact ⟨y,(rr _ _).mpr ⟨ht,hx⟩,rfl⟩

end

end

/-! ### Splitting infinite bonds -/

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
    | inl b => simp [doubled,edge];split <;> decide
    | inr b => exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (good_cross D i a b))
  | inr a =>
    cases v with
    | inl b => exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (good_cross D i b a))
    | inr b => simp [doubled,edge];split <;> decide
end

/-! ### Real reflections for the geometric form -/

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

/-! ### The height descent for a root in the section -/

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
      have sg := ParabolicSupportH2Proof221.word_sign M w k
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

/-! ### Three-node blocks -/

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

/-! ### Pairings and their extension by linearity -/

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

/-! ### The interval determined by a section -/

section
open scoped Classical
open Ind234

variable {T U : Type} {D : CoxeterMatrix T} {M : CoxeterMatrix U}

def nilB (D : CoxeterMatrix T) : Biclosed D :=
  ⟨∅, Set.empty_subset _, fun _ _ h => h.elim,
    by rw [Set.sdiff_empty]; exact fun _ _ _ _ _ _ _ _ h => h⟩

def allB (D : CoxeterMatrix T) : Biclosed D :=
  ⟨positiveRoots D, Set.Subset.rfl, fun _ _ _ _ _ _ _ _ h => h, by
    rw [Set.sdiff_self]
    exact fun _ _ h => h.elim⟩

def recover (D : CoxeterMatrix T) (M : CoxeterMatrix U)
    (f : RootSpace T →ₗ[ℝ] RootSpace U)
    (sec : ∀ a, f a ∈ positiveRoots M ↔ a ∈ positiveRoots D)
    (W : Biclosed M) : Biclosed D :=
  ⟨{a | f a ∈ W.val}, fun a m => (sec a).mp (W.2.1 m), by
    intro x y u v s t hs ht r
    have e := (sec _).mpr r
    rw [map_add,map_smul,map_smul] at e
    change f _ ∈ W.val
    rw [map_add,map_smul,map_smul]
    exact W.2.2.1 _ _ u v s t hs ht e, by
    intro x y u v s t hs ht r
    have e := (sec _).mpr r
    rw [map_add,map_smul,map_smul] at e
    refine ⟨r,?_⟩
    change ¬ f _ ∈ W.val
    rw [map_add,map_smul,map_smul]
    exact (W.2.2.2 (f x) (f y) ⟨(sec x).mpr u.1,u.2⟩ ⟨(sec y).mpr v.1,v.2⟩ s t hs ht e).2⟩

theorem interval_of_section (f : RootSpace T →ₗ[ℝ] RootSpace U)
    (inj : Function.Injective f)
    (sec : ∀ a, f a ∈ positiveRoots M ↔ a ∈ positiveRoots D)
    (nzero : (0 : RootSpace U) ∉ positiveRoots M)
    (J : Type) [Finite J] (p : J → RootSpace U →ₗ[ℝ] ℝ)
    (ker : ∀ w, (∀ l, p l w = 0) ↔ ∃ a : RootSpace T, f a = w) :
    ∃ L H : Biclosed M, L ≤ H ∧
      ∃ e : Biclosed D ≃o Set.Icc L H,
      (∀ a x, f a ∈ (e x).val.val ↔ a ∈ x.val) ∧
      (∀ x y, (e y).val.val \ (e x).val.val = f '' (y.val \ x.val)) := by
  classical
  obtain ⟨n,⟨d⟩⟩ := Finite.exists_equiv_fin J
  let q : Fin n → RootSpace U →ₗ[ℝ] ℝ := fun k => p (d.symm k)
  have k (w : RootSpace U) : (∀ m, q m w = 0) ↔ ∃ a, f a = w := by
    rw [← ker]
    exact ⟨fun h l => by simpa [q] using h (d l),fun h m => h (d.symm m)⟩
  choose F EF using ind_lift_exists (D:=D) (M:=M) f inj sec q k nzero
  have E (a : RootSpace T) (x : Biclosed D) : f a ∈ (F x).val ↔ a ∈ x.val := by
    rw [EF]
    constructor
    · rintro ⟨_,u | ⟨b,h,e⟩⟩
      · exact (ind_lex_pos_not_zero q u ((k _).mpr ⟨a,rfl⟩)).elim
      exact inj e ▸ h
    exact fun h => ⟨(sec _).mpr (x.2.1 h),.inr ⟨a,h,rfl⟩⟩
  have leF (x y : Biclosed D) : F x ≤ F y ↔ x ≤ y := by
    constructor
    · intro u a h
      exact (E a y).mp (u ((E a x).mpr h))
    intro u a h
    rw [EF] at h ⊢
    exact ⟨h.1,h.2.imp_right fun ⟨b,v,w⟩ => ⟨b,u v,w⟩⟩
  have dF (x y : Biclosed D) : (F y).val \ (F x).val = f '' (y.val \ x.val) := by
    ext b
    constructor
    · rintro ⟨h,k⟩
      obtain ⟨h,p | ⟨a,l,rfl⟩⟩ := (EF y b).mp h
      · exact (k ((EF x b).mpr ⟨h,.inl p⟩)).elim
      exact ⟨a,⟨l,fun m => k ((E _ _).mpr m)⟩,rfl⟩
    rintro ⟨a,⟨l,t⟩,rfl⟩
    exact ⟨(E _ _).mpr l,fun m => t ((E _ _).mp m)⟩
  let L := F (nilB D)
  let H := F (allB D)
  let G : Biclosed D → Set.Icc L H := fun x => ⟨F x,
    (leF _ _).mpr (Set.empty_subset _),(leF _ _).mpr x.2.1⟩
  have inverse (W : Set.Icc L H) : G (recover D M f sec W.val) = W := by
    apply Subtype.ext
    apply Subtype.ext
    ext b
    change b ∈ (F _).val ↔ b ∈ W.val.val
    rw [EF]
    constructor
    · rintro ⟨m,r | ⟨a,u,rfl⟩⟩
      · exact W.2.1 ((EF (nilB D) b).mpr ⟨m,.inl r⟩)
      exact u
    intro m
    obtain ⟨w,r | ⟨a,_,rfl⟩⟩ := (EF (allB D) b).mp (W.2.2 m)
    · exact ⟨w,.inl r⟩
    exact ⟨w,.inr ⟨a,m,rfl⟩⟩
  have bij : Function.Bijective G := by
    refine ⟨fun x y h => ?_,fun W => ⟨_,inverse W⟩⟩
    have e : F x = F y := congrArg Subtype.val h
    exact le_antisymm ((leF x y).mp e.le) ((leF y x).mp e.ge)
  exact ⟨L,H,(leF _ _).mpr (Set.empty_subset _),
    ⟨Equiv.ofBijective G bij, fun {x y} => leF x y⟩,E,dF⟩
end

/-! ### Composition and induced subdiagrams -/

section
open scoped Classical
section Below

variable {T U V : Type} {D : CoxeterMatrix T} {M : CoxeterMatrix U} {N : CoxeterMatrix V}

def Below (D : CoxeterMatrix T) (M : CoxeterMatrix U) : Prop :=
  ∃ L H : Biclosed M, L ≤ H ∧ Nonempty (Biclosed D ≃o Set.Icc L H)

theorem Below.trans (h : Below D M) (k : Below M N) : Below D N := by
  obtain ⟨a,b,ab,⟨e⟩⟩ := h
  obtain ⟨c,d,_,⟨f⟩⟩ := k
  let A := (f a).val
  let B := (f b).val
  have cmp (x y : Biclosed M) : (f x).val ≤ (f y).val ↔ x ≤ y := f.map_rel_iff
  let F : Set.Icc a b → Set.Icc A B := fun x => ⟨(f x.val).val,
    (cmp _ _).mpr x.2.1,(cmp _ _).mpr x.2.2⟩
  have ord (x y : Set.Icc a b) : F x ≤ F y ↔ x ≤ y := cmp _ _
  have inj : Function.Injective F :=
    fun x y g => le_antisymm ((ord _ _).mp g.le) ((ord _ _).mp g.ge)
  have sur : Function.Surjective F := by
    rintro ⟨z,az,zb⟩
    let W : Set.Icc c d := ⟨z,le_trans (f a).property.1 az,le_trans zb (f b).property.2⟩
    obtain ⟨w,eq⟩ := f.surjective W
    have val : (f w).val = z := congrArg Subtype.val eq
    refine ⟨⟨w,(cmp _ _).mp ?_,(cmp _ _).mp ?_⟩,Subtype.ext val⟩
    · rwa [val]
    rwa [val]
  let g : Set.Icc a b ≃o Set.Icc A B :=
    ⟨Equiv.ofBijective F ⟨inj,sur⟩,fun {x y} => ord x y⟩
  exact ⟨A,B,(cmp _ _).mpr ab,⟨e.trans g⟩⟩

theorem below_of_flat [Fintype U]
    (f : RootSpace T →ₗ[ℝ] RootSpace U) (inj : Function.Injective f)
    (sec : ∀ a, f a ∈ positiveRoots M ↔ a ∈ positiveRoots D)
    (J : Type) [Finite J] (p : J → RootSpace U →ₗ[ℝ] ℝ)
    (ker : ∀ w, (∀ l, p l w = 0) ↔ ∃ a : RootSpace T, f a = w) :
    Below D M := by
  have nz : (0 : RootSpace U) ∉ positiveRoots M := by
    intro v
    have g := real_norm M (a:=0) v.2
    norm_num [form] at g
  obtain ⟨a,b,ab,e,_⟩ := interval_of_section f inj sec nz J p ker
  exact ⟨a,b,ab,⟨e⟩⟩

theorem below_doubled [Fintype T] [LinearOrder T] (D : CoxeterMatrix T) (i : T) :
    Below D (doubled D i) :=
  below_of_flat (diagMap i) (diag_inj i)
    (exact_section D (doubled D i) (diagMap i)
      (extend_gram D _ _ (gram D i)) (diag_word i D) (diag_nonneg i))
    (Leaf i) (diff i) (diag_kernel i)

def rename (e : T ≃ U) [Finite U] : RootSpace T →ₗ[ℝ] RootSpace U where
  toFun x := Finsupp.equivFunOnFinite.symm (fun b => x (e.symm b))
  map_add' x y := by ext; rfl
  map_smul' t x := by ext; rfl

theorem rename_unit (e : T ≃ U) [Finite U] (i : T) :
    rename e (simpleRoot i) = simpleRoot (e i) := by
  ext j
  change simpleRoot i (e.symm j) = simpleRoot (e i) j
  rw [e_apply,e_apply,e.eq_symm_apply]

theorem below_rename [Fintype T] [Fintype U] (D : CoxeterMatrix T) (M : CoxeterMatrix U)
    (e : T ≃ U) (entries : ∀ i j, M (e i) (e j) = D i j) : Below D M := by
  have gram' (i j : T) : form M (rename e (simpleRoot i)) (rename e (simpleRoot j)) =
      cartan D i j := by rw [rename_unit,rename_unit,form_ee]; simp [cartan,entries]
  have at_e (x : RootSpace T) (i : T) : rename e x (e i) = x i := by
    change x (e.symm (e i)) = x i
    rw [e.symm_apply_apply]
  have inj : Function.Injective (rename e) := by
    intro x y he
    ext j
    rw [← at_e x j,← at_e y j,he]
  have real (i : T) : IsReal M (rename e (simpleRoot i)) :=
    by rw [rename_unit]; exact isReal_e _ _
  have pos (x : RootSpace T) : (∀ j, 0 ≤ rename e x j) ↔ ∀ i, 0 ≤ x i :=
    ⟨fun h i => by rw [← at_e x i]; exact h _,fun h j => h (e.symm j)⟩
  apply below_of_flat _ inj (exact_section D M _ (extend_gram D M _ gram') real pos)
    Empty (fun a => a.elim)
  intro w
  refine ⟨fun _ => ⟨rename e.symm w,?_⟩,fun _ l => l.elim⟩
  ext j
  change w (e (e.symm j)) = w j
  rw [e.apply_symm_apply]

theorem finite_face {I : Type} {J : Finset I} (M : CoxeterMatrix I)
    (N : CoxeterMatrix (↥J)) (hn : ∀ a b, N a b = M a.val b.val) :
    ∃ L H : Biclosed M, L ≤ H ∧ Nonempty (Biclosed N ≃o Set.Icc L H) := by
  obtain ⟨r,e,g,lo,_,sur,_,he⟩ :=
    face_maps hn (root_face hn (ParabolicSupportH2Proof221.parabolic_support_h2 I M J))
  have a : GaloisConnection e r := lo
  have inv (x : Biclosed N) : r (e x) = x := by
    obtain ⟨z,rfl⟩ := sur x
    exact le_antisymm (a.monotone_u (a.l_u_le z)) (a.le_u_l _)
  let L := e (nilB N)
  let H := e (allB N)
  let F : Biclosed N → Set.Icc L H := fun x => ⟨e x,
    a.monotone_l (show nilB N ≤ x from Set.empty_subset _),
    a.monotone_l (show x ≤ allB N from x.2.1)⟩
  have leF (x y : Biclosed N) : F x ≤ F y ↔ x ≤ y := by
    change e x ≤ e y ↔ x ≤ y
    rw [a x (e y), inv]
  have onto : Function.Surjective F := by
    intro W
    refine ⟨r W.val,Subtype.ext (le_antisymm (a.l_u_le _) ?_)⟩
    intro x h
    have m : x ∈ (e (r H)).val := by
      have hh : e (r H) = H := by unfold H; rw [inv]
      rw [hh]
      exact W.2.2 h
    exact (he _ x).mpr ⟨h,((he H x).mp m).2⟩
  have inj : Function.Injective F :=
    fun x y h => le_antisymm ((leF x y).mp h.le) ((leF y x).mp h.ge)
  exact ⟨L,H,a.monotone_l (show nilB N ≤ allB N from Set.empty_subset _),
    ⟨⟨Equiv.ofBijective F ⟨inj,onto⟩,fun {x y} => leF x y⟩⟩⟩

theorem below_induced [Fintype T] (D : CoxeterMatrix T) (M : CoxeterMatrix U)
    (b : T → U) (hb : Function.Injective b) (entries : ∀ i j, M (b i) (b j) = D i j) :
    Below D M := by
  let J := Finset.univ.image b
  let N : CoxeterMatrix ↥J :=
    { M := Matrix.of fun x y => M x.val y.val
      isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.val x.val
      diagonal := fun x => M.diagonal x.val
      off_diagonal := fun x y h => M.off_diagonal _ _ (Subtype.coe_ne_coe.mpr h) }
  let g : T → ↥J := fun x => ⟨b x,Finset.mem_image_of_mem b (Finset.mem_univ _)⟩
  have h : Function.Bijective g := by
    refine ⟨fun _ _ h => hb (congrArg Subtype.val h),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp hy
    exact ⟨x,Subtype.ext e⟩
  exact (below_rename D N (Equiv.ofBijective g h) entries).trans
    (finite_face M N (fun _ _ => rfl))

end Below
end

/-! ### The countable diagram -/

section
open scoped Classical
namespace Grid
abbrev Point := Option ℕ × ℕ

def tag (u v : ℕ) : ℕ :=
  let p := Nat.unpair u
  let q := Nat.unpair v
  let rows : List (List ℕ) := (Encodable.decode p.1).getD []
  (rows.getD p.2 []).getD q.2 2

theorem contains {T : Type} [Fintype T] (D : CoxeterMatrix T) :
    ∃ r : T → ℕ, Function.Injective r ∧ ∀ i j, tag (r i) (r j) = D i j := by
  let e := Fintype.equivFin T
  let rows := List.ofFn (fun x => List.ofFn (fun y => D (e.symm x) (e.symm y)))
  refine ⟨fun i => Nat.pair (Encodable.encode rows) (e i).val,?_,?_⟩
  · intro i j h
    exact e.injective (Fin.ext (Nat.pair_eq_pair.mp h).2)
  intro i j
  simp [tag,Nat.unpair_pair,rows,List.getD_eq_getElem?_getD,
    (e i).isLt,(e j).isLt]

def port (d i : ℕ) := 2 * ((d+1)*(i+1))

theorem port_pos (d i : ℕ) : 0 < port d i := by unfold port; positivity

theorem port_even (d i : ℕ) : port d i % 2 = 0 := by simp [port]

theorem port_inj (d : ℕ) : Function.Injective (port d) := by
  intro i j h
  unfold port at h
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d)
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h))

def along (x y : ℕ) := if x = y then 1 else if x+1=y ∨ y+1=x then 3 else 2
def spoke (d i x y : ℕ) := if x=port d i ∧ y=0 then 3 else 2
def link (d i j x y : ℕ) :=
  if x=port d j ∧ y=port d i+1 then max 2 (tag i j) else 2

def label (d : ℕ) : Point → Point → ℕ
  | (none,x),(none,y) => along x y
  | (none,x),(some j,y) => spoke d j x y
  | (some i,x),(none,y) => spoke d i y x
  | (some i,x),(some j,y) =>
    if i=j then along x y else if i<j then link d i j x y else link d j i y x

lemma label_symm (d : ℕ) (u v : Point) : label d u v = label d v u := by
  rcases u with ⟨_|i,x⟩ <;> rcases v with ⟨_|j,y⟩ <;> simp only [label,along]
  · split_ifs <;> omega
  by_cases e : i=j
  · subst j; simp [eq_comm,or_comm]
  rcases lt_or_gt_of_ne e with lt|gt
  · rw [if_neg e, if_neg (Ne.symm e),if_pos lt,if_neg (not_lt_of_ge lt.le)]
  rw [if_neg e,if_neg (Ne.symm e),if_neg (not_lt_of_ge gt.le),if_pos gt]

def board (d : ℕ) : CoxeterMatrix Point where
  M := Matrix.of (label d)
  isSymm := Matrix.IsSymm.ext (fun x y => label_symm d y x)
  diagonal := by rintro ⟨_|i,x⟩ <;> simp [label,along]
  off_diagonal := by
    rintro ⟨_|i,x⟩ ⟨_|j,y⟩ h <;> simp only [Matrix.of_apply,label,along,spoke,link] <;>
      split_ifs <;> first | omega | exact (h (by congr)).elim

theorem finiteBonds (d : ℕ) (u v : Point) : board d u v ≠ 0 := by
  rcases u with ⟨_|i,x⟩ <;> rcases v with ⟨_|j,y⟩ <;>
    simp only [board,Matrix.of_apply,label,along,spoke,link] <;> split_ifs <;> omega

theorem column (d : ℕ) (a : Option ℕ) (x y : ℕ) :
    board d (a,x) (a,y) = along x y := by
  cases a <;> simp [board,label]

theorem ordered (d i j x y : ℕ) (h : i < j) :
    board d (some i,x) (some j,y) = link d i j x y := by
  simp [board,label,h,h.ne]

def color : Point → Bool
  | (none,x) => decide (x % 2 = 0)
  | (some _,x) => decide (x % 2 = 1)

theorem bipartite (d : ℕ) (u v : Point) (ne : u ≠ v) (eq : color u = color v) :
    board d u v = 2 := by
  rcases u with ⟨_|i,x⟩ <;> rcases v with ⟨_|j,y⟩ <;>
    simp only [color,decide_eq_decide,ne_eq,Prod.mk.injEq,Option.some.injEq,
      board,Matrix.of_apply,label,along,spoke,link] at eq ne ⊢
  · have n : x ≠ y := fun e => ne ⟨trivial,e⟩
    split_ifs <;> omega
  · have := port_even d j
    split_ifs <;> omega
  · have := port_even d i
    split_ifs <;> omega
  have := port_even d i
  have := port_even d j
  split_ifs <;> omega

def Connected (d : ℕ) (u v : Point) :=
  Relation.ReflTransGen (fun a b => board d a b ≠ 2) u v

lemma back (d : ℕ) (u v : Point) (h : Connected d u v) : Connected d v u := by
  induction h with
  | refl => exact .refl
  | @tail x y _ eq ih => exact .head (by rw [(board d).symmetric y x]; exact eq) ih

theorem connected (d : ℕ) (u v : Point) : Connected d u v := by
  have line (a : Option ℕ) (t : ℕ) : Connected d (a,0) (a,t) := by
    induction t with
    | zero => exact .refl
    | succ t ih => exact .tail ih (by rw [column];simp [along])
  have reach (w : Point) : Connected d (none,0) w := by
    rcases w with ⟨_|r,t⟩
    · exact line none t
    have h : Connected d (none,0) (some r,0) :=
      .tail (line none (port d r)) (by simp [board,label,spoke])
    exact Relation.ReflTransGen.trans h (line (some r) t)
  exact Relation.ReflTransGen.trans (back _ _ _ (reach u)) (reach v)

end Grid
end

/-! ### At most one transverse bond at each vertex -/

section
open scoped Classical
namespace Grid
variable {d : ℕ}

lemma foreign_spine {x : ℕ} {v : Point} (u : v.1 ≠ none)
    (e : board d (none,x) v ≠ 2) :
    ∃ r : ℕ, v = (some r,0) ∧ x = port d r := by
  rcases v with ⟨_|r,y⟩
  · exact (u rfl).elim
  change spoke d r x y ≠ 2 at e
  unfold spoke at e
  split_ifs at e with h
  · exact ⟨r,by rw [h.2],h.1⟩
  exact (e rfl).elim

lemma foreign_row {i x : ℕ} {v : Point} (u : v.1 ≠ some i)
    (e : board d (some i,x) v ≠ 2) :
    (x=0 ∧ v=(none,port d i)) ∨
    (∃ j, v=(some j,port d i+1) ∧ x=port d j) ∨
    (∃ j, v=(some j,port d i) ∧ x=port d j+1) := by
  rcases v with ⟨_|j,y⟩
  · change spoke d i y x ≠ 2 at e
    unfold spoke at e
    split_ifs at e with h
    · exact .inl ⟨h.2,by rw [h.1]⟩
    exact (e rfl).elim
  have ne : i ≠ j := fun eq => u (congrArg some eq.symm)
  rcases lt_or_gt_of_ne ne with a|a
  · rw [ordered _ _ _ _ _ a,link] at e
    split_ifs at e with h
    · exact .inr (.inl ⟨j,by rw [h.2],h.1⟩)
    exact (e rfl).elim
  rw [(board d).symmetric,ordered _ _ _ _ _ a,link] at e
  split_ifs at e with h
  · exact .inr (.inr ⟨j,by rw [h.1],h.2⟩)
  exact (e rfl).elim

lemma match_foreign {u v w : Point} (a : v.1 ≠ u.1) (b : w.1 ≠ u.1)
    (p : board d u v ≠ 2) (q : board d u w ≠ 2) : v=w := by
  rcases u with ⟨_|i,x⟩
  · obtain ⟨r,vr,xr⟩ := foreign_spine a p
    obtain ⟨s,ws,xs⟩ := foreign_spine b q
    rw [vr,ws,port_inj d (xr.symm.trans xs)]
  rcases foreign_row a p with ⟨hv,ev⟩ | ⟨r,ev,hv⟩ | ⟨r,ev,hv⟩ <;>
    rcases foreign_row b q with ⟨hw,ew⟩ | ⟨s,ew,hw⟩ | ⟨s,ew,hw⟩
  · rw [ev,ew]
  · have := port_pos d s; omega
  · omega
  · have := port_pos d r; omega
  · rw [ev,ew,port_inj d (hv.symm.trans hw)]
  · have hr := port_even d r; have hs := port_even d s; omega
  · omega
  · have hr := port_even d r; have hs := port_even d s; omega
  rw [ev,ew,port_inj d (Nat.add_right_cancel (hv.symm.trans hw))]

theorem low_degree (d : ℕ) (u : Point) :
    ∃ b c w : Point, ∀ v : Point, u ≠ v → board d u v ≠ 2 → v=b ∨ v=c ∨ v=w := by
  rcases u with ⟨i,x⟩
  have h : ∃ w : Point, ∀ v : Point, v.1 ≠ i → board d (i,x) v ≠ 2 → v=w := by
    by_cases h : ∃ v : Point, v.1 ≠ i ∧ board d (i,x) v ≠ 2
    · obtain ⟨w,a,b⟩ := h
      exact ⟨w,fun _ e p => match_foreign (u:=(i,x)) e a p b⟩
    exact ⟨(i,x), fun v e p => (h ⟨v,e,p⟩).elim⟩
  obtain ⟨w,hw⟩ := h
  refine ⟨(i,x-1),(i,x+1),w,?_⟩
  rintro ⟨j,y⟩ ne adj
  by_cases a : j=i
  · subst j
    rw [column,along] at adj
    simp only [ne_eq,Prod.mk.injEq,true_and] at ne
    rw [if_neg ne] at adj
    simp only [Prod.mk.injEq,true_and]
    split_ifs at adj <;> omega
  exact .inr (.inr (hw _ a adj))

end Grid
end

/-! ### Separation of attachment sites -/

section
open scoped Classical
namespace Grid
variable {d : ℕ}

def key : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

def site (d : ℕ) (u v : Option ℕ) :=
  2 * ((d+1) * key v) + if key v ≠ 0 ∧ key v < key u then 1 else 0

lemma crossing {i : Option ℕ} {x : ℕ} {v : Point}
    (h : v.1 ≠ i) (e : board d (i,x) v ≠ 2) : x = site d i v.1 := by
  rcases i with _|i
  · obtain ⟨r,rfl,eq⟩ := foreign_spine h e
    simpa [site,key,port] using eq
  rcases v with ⟨_|j,y⟩
  · change spoke d i y x ≠ 2 at e
    unfold spoke at e
    split_ifs at e with w
    · simp [w.2,site,key]
    exact (e rfl).elim
  have ne : i ≠ j := fun z => h (congrArg some z.symm)
  rcases lt_or_gt_of_ne ne with a|a
  · rw [ordered _ _ _ _ _ a,link] at e
    split_ifs at e with w
    · simp [site,key,w.1,port,not_lt_of_ge a.le]
    exact (e rfl).elim
  rw [(board d).symmetric,ordered _ _ _ _ _ a,link] at e
  split_ifs at e with w
  · simp [site,key,w.2,port,a]
  exact (e rfl).elim

lemma spacing {i j k : Option ℕ} (h : site d i j < site d i k) :
    site d i j + 2*d + 1 ≤ site d i k := by
  have ne : key j ≠ key k := by
    intro e
    unfold site at h
    rw [e] at h
    exact (lt_irrefl _ h)
  rcases lt_or_gt_of_ne ne with l|l
  · have hh := Nat.mul_le_mul_left (d+1) (show key j+1 ≤ key k from l)
    rw [Nat.mul_add,Nat.mul_one] at hh
    unfold site
    split_ifs <;> omega
  have hh := Nat.mul_le_mul_left (d+1) (show key k+1 ≤ key j from l)
  rw [Nat.mul_add,Nat.mul_one] at hh
  unfold site at h
  split_ifs at h <;> omega

def Adj (d : ℕ) (u v : Point) := u ≠ v ∧ board d u v ≠ 2

def Robust (d : ℕ) (s : Finset Point) : Prop :=
  ∀ u ∈ s, ∃ v ∈ s, ∃ w ∈ s, v ≠ w ∧ Adj d u v ∧ Adj d u w

lemma beside {i : Option ℕ} {x : ℕ} {v : Point} (same : v.1 = i) (a : Adj d (i,x) v) :
    v.2+1=x ∨ x+1=v.2 := by
  rcases v with ⟨j,y⟩
  change j = i at same
  subst j
  obtain ⟨ne,link⟩ := a
  rw [column,along] at link
  have nx : x ≠ y := fun e => ne (by rw [e])
  change y+1=x ∨ x+1=y
  split_ifs at link <;> omega

lemma end_link {s : Finset Point} (rob : Robust d s)
    {i : Option ℕ} {x y : ℕ} (mem : (i,x) ∈ s)
    (only : ∀ z ∈ s, Adj d (i,x) z → z.1=i → z.2=y) :
    (i,y) ∈ s ∧ ∃ j, x = site d i j := by
  obtain ⟨v,hv,w,hw,ne,a,b⟩ := rob _ mem
  by_cases u : v.1 = i
  · have ev : v = (i,y) := Prod.ext u (only v hv a u)
    have h : w.1 ≠ i := fun z => ne (ev.trans (Prod.ext z (only w hw b z)).symm)
    exact ⟨ev ▸ hv,w.1,crossing h b.2⟩
  have t : w.1 = i := by
    by_contra h
    exact ne (match_foreign (u:=(i,x)) u h a.2 b.2)
  have ew : w = (i,y) := Prod.ext t (only w hw b t)
  exact ⟨ew ▸ hw,v.1,crossing u a.2⟩

end Grid
end

/-! ### Short finite subgraphs have a vertex of degree at most one -/

section
open scoped Classical
namespace Grid

/-- Every nonempty finite subgraph of minimum degree two needs a long
    uninterrupted segment of at least one row. -/
theorem long_segment {d : ℕ} {s : Finset Point} (hs : s.Nonempty) (two : Robust d s) :
    ∃ (i : Option ℕ) (x : ℕ), ∀ k ≤ 2*d+1, (i,x+k) ∈ s := by
  obtain ⟨⟨i,u⟩,hu⟩ := hs
  have st : ∃ t, (i,t) ∈ s := ⟨u,hu⟩
  let x := Nat.find st
  have mx : (i,x) ∈ s := Nat.find_spec st
  have l : ∀ z ∈ s, Adj d (i,x) z → z.1=i → z.2=x+1 := by
    rintro ⟨j,y⟩ m a eq
    change j=i at eq
    subst j
    have low : x ≤ y := Nat.find_min' st m
    have b : y+1=x ∨ x+1=y := beside (v:=(i,y)) rfl a
    change y=x+1
    omega
  obtain ⟨mx1,j,eq⟩ := end_link two mx l
  have stop : ∃ k, (i,x+k+1) ∉ s := by
    refine ⟨s.sup Prod.snd, fun h => ?_⟩
    have q : x + s.sup Prod.snd + 1 ≤ s.sup Prod.snd :=
      Finset.le_sup (f:=Prod.snd) h
    omega
  let n := Nat.find stop
  have exit : (i,x+n+1) ∉ s := Nat.find_spec stop
  have seen (k : ℕ) (h : k ≤ n) : (i,x+k) ∈ s := by
    cases k with
    | zero => exact mx
    | succ k =>
      by_contra z
      have t : n ≤ k := Nat.find_min' stop z
      omega
  have npos : 0 < n := by
    by_contra! h
    have : n=0 := by omega
    rw [this,Nat.add_zero] at exit
    exact exit mx1
  have r : ∀ z ∈ s, Adj d (i,x+n) z → z.1=i → z.2=x+n-1 := by
    rintro ⟨v,y⟩ m a eq
    change v=i at eq
    subst v
    have b : y+1=x+n ∨ x+n+1=y := beside (v:=(i,y)) rfl a
    have ne : x+n+1 ≠ y := by rintro rfl; exact exit m
    change y=x+n-1
    omega
  obtain ⟨_,k,f⟩ := end_link two (seen n le_rfl) r
  have cmp : site d i j < site d i k := by omega
  have := spacing cmp
  exact ⟨i,x,fun p a => seen p (by omega)⟩

theorem high_girth {d : ℕ} {s : Finset Point} (hs : s.Nonempty) (two : Robust d s) :
    2*d+2 ≤ s.card := by
  obtain ⟨i,x,seen⟩ := long_segment hs two
  let b : ℕ → Point := fun k => (i,x+k)
  have inh : Function.Injective b := by
    intro k j eq
    exact Nat.add_left_cancel (congrArg Prod.snd eq)
  have sub : (Finset.range (2*d+2)).image b ⊆ s := by
    intro v h
    obtain ⟨k,m,rfl⟩ := Finset.mem_image.mp h
    have := Finset.mem_range.mp m
    exact seen k (by omega)
  simpa only [Finset.card_image_of_injective _ inh,Finset.card_range] using
    Finset.card_le_card sub

end Grid
end

/-! ### Contiguous segments give real roots -/

section
open scoped Classical
namespace Stretch

variable {T : Type} [Fintype T] {n : ℕ}

def repeatRow (n : ℕ) : RootSpace T →ₗ[ℝ] RootSpace (T × Fin n) where
  toFun x := Finsupp.equivFunOnFinite.symm (fun b => x b.1)
  map_add' x y := by ext; rfl
  map_smul' t x := by ext; rfl

theorem at_row (x : RootSpace T) (b : T × Fin n) : repeatRow n x b = x b.1 := rfl

def arc (n : ℕ) (x : T) (k : ℕ) : RootSpace (T × Fin n) :=
  Finsupp.equivFunOnFinite.symm (fun b => if x = b.1 ∧ b.2.val < k then 1 else 0)

lemma arc_val (x : T) (k : ℕ) (b : T × Fin n) :
    arc n x k b = if x = b.1 ∧ b.2.val < k then 1 else 0 := rfl

variable (M : CoxeterMatrix (T × Fin n))
    (chain : ∀ (i : T) (a b : Fin n), b.val < a.val →
      M (i,a) (i,b) = if b.val+1=a.val then 3 else 2)

include chain in
lemma pair_arc (i : T) (k : ℕ) (hk : k+1<n) :
    form M (arc n i (k+1)) (simpleRoot (i,⟨k+1,hk⟩)) = -1 := by
  rw [form_symm,form_e]
  let b : Fin n := ⟨k,by omega⟩
  rw [Finset.sum_eq_single (i,b)]
  · have e := chain i ⟨k+1,hk⟩ b (by change k < k+1;omega)
    simp only [b,ite_true] at e ⊢
    norm_num [arc_val,cartan,e,Real.cos_pi_div_three]
  · rintro ⟨j,t⟩ _ nt
    by_cases h : i = j ∧ t.val < k+1
    · obtain ⟨rfl,lt⟩ := h
      have ne : t.val ≠ k := fun eq => nt (Prod.ext rfl (Fin.ext eq))
      have e : M (i,⟨k+1,hk⟩) (i,t) = 2 := by rw [chain i _ t lt, if_neg (by simp;omega)]
      simp [cartan,e,Real.cos_pi_div_two]
    rw [arc_val,if_neg h,mul_zero]
  simp

include chain in
theorem real_arc (i : T) (k : ℕ) (hk : k<n) : IsReal M (arc n i (k+1)) := by
  induction k with
  | zero =>
    have eq : arc n i 1 = simpleRoot (i,⟨0,hk⟩) := by
      ext ⟨a,b⟩
      rw [arc_val,e_apply]
      simp only [Prod.mk.injEq,Fin.ext_iff]
      split_ifs <;> first | rfl | omega | simp_all
    rw [eq]; exact isReal_e M _
  | succ k ih =>
    have t := isReal_s M (ih (by omega)) (i,⟨k+1,hk⟩)
    rw [← turn_e,turn,pair_arc M chain i k hk,neg_one_smul,sub_neg_eq_add] at t
    have e : arc n i (k+1+1) = arc n i (k+1) + simpleRoot (i,⟨k+1,hk⟩) := by
      ext ⟨j,b⟩
      rw [Finsupp.add_apply,arc_val,arc_val,e_apply]
      by_cases eq : i = j
      · subst j
        simp only [Prod.mk.injEq,Fin.ext_iff,true_and]
        split_ifs <;> first | norm_num1; done | omega
      simp [eq]
    rwa [e]

include chain in
theorem real_rows (hn : 0 < n) (i : T) : IsReal M (repeatRow n (simpleRoot i)) := by
  have eq : repeatRow n (simpleRoot i) = arc n i n := by
    ext ⟨j,b⟩
    rw [at_row,arc_val,e_apply]
    simp [b.isLt]
  rw [eq]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst n
  exact real_arc M chain i k (by omega)

theorem row_pairing (i j : T) :
    form M (repeatRow n (simpleRoot i)) (repeatRow n (simpleRoot j)) =
      ∑ a : Fin n, ∑ b : Fin n, cartan M (i,a) (j,b) := by
  unfold form
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [at_row,e_apply,if_pos rfl,one_mul,Fintype.sum_prod_type,Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [at_row,e_apply,if_pos rfl,mul_one]
    · intro k _ h
      simp [at_row,e_apply,Ne.symm h]
    simp
  · intro k _ h
    simp [at_row,e_apply,Ne.symm h]
  simp

end Stretch
end

/-! ### Sections supported on rows -/

section
open scoped Classical
namespace Stretch
variable {T : Type} [Fintype T] {n : ℕ}

def test (p : Fin n) (b : T × Fin n) : RootSpace (T × Fin n) →ₗ[ℝ] ℝ where
  toFun x := x b - x (b.1,p)
  map_add' x y := by simp; ring
  map_smul' t x := by simp [mul_sub]

lemma ker (p : Fin n) (x : RootSpace (T × Fin n)) :
    (∀ b, test p b x = 0) ↔ ∃ a : RootSpace T, repeatRow n a = x := by
  constructor
  · intro h
    refine ⟨Finsupp.equivFunOnFinite.symm (fun i => x (i,p)),?_⟩
    ext b
    exact (sub_eq_zero.mp (h b)).symm
  rintro ⟨a,rfl⟩ b
  exact sub_self _

theorem embedded (D : CoxeterMatrix T) (M : CoxeterMatrix (T × Fin n))
    (hn : 0 < n)
    (chain : ∀ (i : T) (a b : Fin n), b.val < a.val →
      M (i,a) (i,b) = if b.val+1=a.val then 3 else 2)
    (wire : ∀ i j : T, i ≠ j →
      ∑ a : Fin n, ∑ b : Fin n, cartan M (i,a) (j,b) = cartan D i j) :
    Below D M := by
  let p : Fin n := ⟨0,hn⟩
  have inj : Function.Injective (repeatRow n (T:=T)) :=
    fun _ _ h => Finsupp.ext fun i => congrArg (fun x : RootSpace (T × Fin n) => x (i,p)) h
  have pos (x : RootSpace T) : (∀ b, 0 ≤ repeatRow n x b) ↔ ∀ i, 0 ≤ x i :=
    ⟨fun h i => h (i,p),fun h b => h b.1⟩
  have g (i j : T) :
      form M (repeatRow n (simpleRoot i)) (repeatRow n (simpleRoot j)) = cartan D i j := by
    by_cases h : i=j
    · subst j; rw [real_norm _ (real_rows M chain hn i),cartan_self]
    rw [row_pairing,wire i j h]
  exact below_of_flat _ inj
    (exact_section D M _ (extend_gram D M _ g) (real_rows M chain hn) pos)
    (T × Fin n) (test p) (ker p)

end Stretch
end

/-! ### Realization of the finite diagrams -/

section
open scoped Classical
namespace Grid
variable {T : Type} [Fintype T]

omit [Fintype T] in
lemma one_link {n : ℕ} (d : ℕ) (D : CoxeterMatrix T)
    (r : T → ℕ) (eq : ∀ i j, tag (r i) (r j) = D i j)
    (len : ∀ i, port d (r i)+1 < n) (nz : ∀ i j, D i j ≠ 0) (i j : T) (lt : r i < r j) :
    ∑ a : Fin n, ∑ b : Fin n, cartan (board d) (some (r i),a.val) (some (r j),b.val) =
      cartan D i j := by
  let u : Fin n := ⟨port d (r j),lt_trans (Nat.lt_succ_self _) (len j)⟩
  let v : Fin n := ⟨port d (r i)+1,len i⟩
  have ne : i ≠ j := fun z => lt.ne (congrArg r z)
  have ge : 2 ≤ D i j := by
    have := D.off_diagonal i j ne
    have := nz i j
    omega
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · have h : board d (some (r i),u.val) (some (r j),v.val) = D i j := by
        rw [ordered d _ _ _ _ lt]
        simp [link,u,v,eq,max_eq_right ge]
      unfold cartan
      rw [h]
    · intro b _ nb
      have bb : b.val ≠ port d (r i)+1 := fun e => nb (Fin.ext e)
      have h : board d (some (r i),u.val) (some (r j),b.val) = 2 := by
        rw [ordered d _ _ _ _ lt]
        simp [link,bb]
      simp [cartan,h,Real.cos_pi_div_two]
    simp
  · intro a _ na
    have aa : a.val ≠ port d (r j) := fun e => na (Fin.ext e)
    refine Finset.sum_eq_zero fun b _ => ?_
    have h : board d (some (r i),a.val) (some (r j),b.val) = 2 := by
      rw [ordered d _ _ _ _ lt]
      simp [link,aa]
    simp [cartan,h,Real.cos_pi_div_two]
  simp

theorem finite_matrix (d : ℕ) (D : CoxeterMatrix T) (nz : ∀ i j, D i j ≠ 0) :
    Below D (board d) := by
  obtain ⟨r,inj,eq⟩ := contains D
  let n := (∑ i, port d (r i)) + 2
  have len (i : T) : port d (r i)+1 < n := by
    have h := Finset.single_le_sum (f:=fun i => port d (r i))
      (s:=Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    unfold n
    omega
  let f : T × Fin n → Point := fun p => (some (r p.1),p.2.val)
  have hf : Function.Injective f := by
    intro x y he
    exact Prod.ext (inj (Option.some.inj (congrArg Prod.fst he))) (Fin.ext (congrArg Prod.snd he))
  let M : CoxeterMatrix (T × Fin n) :=
    { M := Matrix.of (fun x y => board d (f x) (f y))
      isSymm := Matrix.IsSymm.ext (fun x y => (board d).symmetric (f y) (f x))
      diagonal := fun x => (board d).diagonal (f x)
      off_diagonal := fun x y h => (board d).off_diagonal _ _ (hf.ne h) }
  have inc : Below M (board d) := below_induced M (board d) f hf (fun _ _ => rfl)
  apply Below.trans _ inc
  apply Stretch.embedded D M (by unfold n;omega)
  · intro i a b hab
    change board d (some (r i),a.val) (some (r i),b.val) = _
    rw [column,along]
    split_ifs <;> omega
  intro i j ne
  rcases lt_or_gt_of_ne (inj.ne ne) with h|h
  · exact one_link d D r eq len nz i j h
  rw [Finset.sum_comm,cartan_symm D i j]
  have z (a b : Fin n) : cartan M (i,a) (j,b) = cartan M (j,b) (i,a) := cartan_symm _ _ _
  simp_rw [z]
  exact one_link d D r eq len nz j i h

theorem universal (d : ℕ) (D : CoxeterMatrix T) : Below D (board d) := by
  cases isEmpty_or_nonempty T with
  | inl e =>
    let f : T → Point := fun x => (e.false x).elim
    exact below_induced D (board d) f (fun {x} _ _ => (e.false x).elim)
      (fun x => (e.false x).elim)
  | inr e =>
    obtain ⟨i⟩ := e
    let _ : LinearOrder T := LinearOrder.lift' (Fintype.equivFin T) (Fintype.equivFin T).injective
    exact (below_doubled D i).trans (finite_matrix d (doubled D i) (Split234.finiteBonds D i))

end Grid
end

/-! ### Projections for finite parts of arbitrary systems -/

section
open scoped Classical
namespace Grid

theorem all_projections (d : ℕ) (I : Type) (D : CoxeterMatrix I) (J : Finset I) :
    ∃ a b : Biclosed (board d), a ≤ b ∧
    ∃ (r : Biclosed D → Set.Icc a b) (e g : Set.Icc a b → Biclosed D),
      GaloisConnection e r ∧ GaloisConnection r g ∧ Function.Surjective r ∧
      ∀ C x, x ∈ (e (r C)).val ↔ x ∈ C.val ∧ ∀ i ∉ J, x i=0 := by
  let N : CoxeterMatrix (↥J) :=
    { M := Matrix.of fun x y => D x.val y.val
      isSymm := Matrix.IsSymm.ext fun x y => D.symmetric y.val x.val
      diagonal := fun x => D.diagonal x.val
      off_diagonal := fun x y hxy =>
        D.off_diagonal x.val y.val (Subtype.coe_ne_coe.mpr hxy) }
  have hn : ∀ x y : ↥J, N x y = D x.val y.val := fun _ _ => rfl
  obtain ⟨r,e,g,he,hg,hs,_,eq⟩ :=
    face_maps hn (root_face hn (ParabolicSupportH2Proof221.parabolic_support_h2 I D J))
  obtain ⟨a,b,ab,⟨f⟩⟩ := universal d N
  refine ⟨a,b,ab,(fun C => f (r C)),(fun x => e (f.symm x)),(fun x => g (f.symm x)),
    ?_,?_,f.surjective.comp hs,?_⟩
  · intro x y
    change e (f.symm x) ≤ y ↔ x ≤ f (r y)
    exact (he _ _).trans f.symm_apply_le
  · intro x y
    change f (r x) ≤ y ↔ x ≤ g (f.symm y)
    exact f.symm.symm_apply_le.trans (hg _ _)
  intro C x
  simp only [f.symm_apply_apply]
  exact eq C x

theorem build : OMA.R_arxiv_2502_05875_R1_H2_R3.H1 := by
  intro d
  refine ⟨board d,?_,finiteBonds d,connected d,⟨color,bipartite d⟩,low_degree d,
    fun _ h q => high_girth h q,?_,all_projections d⟩
  · rintro ⟨_|i,x⟩ ⟨_|j,y⟩ <;> rfl
  intro T _ D
  let _ := Fintype.ofFinite T
  exact universal d D

end Grid
end

end Split234
end

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R3.H1 := Split234.Grid.build
