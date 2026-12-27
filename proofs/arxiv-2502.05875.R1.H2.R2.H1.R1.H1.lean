import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1

/-!
Standalone proof of `H1` (`Atom224.Peak.greatest`): in any finite-rank Coxeter
system `(T, D)` (`[Finite T]`), every finite maximal common lower bound `x` of
two biclosed sets `u, v : Biclosed D` is their greatest common lower bound
(`∀ y : Biclosed D, y ≤ u → y ≤ v → y ≤ x`).

Proof outline:
1. Construct the finite-rank Tits geometric representation via Chebyshev
   `U`-polynomials, establish invariance of the Coxeter bilinear form
   (`bilinForm_root`) and Tits positivity (`titsRep_root_pos_or_neg`), and
   deduce `finite_away` (simple reflections preserve `positiveRoots D \ {e_i}`).
2. Define simple-wall toggles `turn p i` on `Biclosed D` (involution,
   monotonicity on same-side pairs, cross-inclusion, interval transport, and
   strict cardinality drop on finite sets containing `simpleRoot i`).
3. Prove the height-descent finiteness theorem `ht_bounded_finite` and deduce
   that every nonempty biclosed set in finite rank contains a simple root
   (`finite_rank_simple`), hence every nonempty face-cut `cut J x` contains a
   simple root in `J` (`inside_simple`).
4. Prove `finite_grow` by strong induction on `x.val.ncard` via two-letter
   shared faces (`Shared.progress`): every finite lower bound `x ≤ u, v`
   omitting a simple root `i ∈ u ∩ v` admits a strict common increase
   `x < z ≤ u, v`.
5. Combine `finite_grow`, Zorn maximization (`maximize`), and strong induction
   on `x.val.ncard` (`Peak.all_finite`, `Peak.unique`) to conclude
   `Peak.greatest` (`finite_peak_greatest`).

Credits:
- The Tits geometric representation, bilinear-form invariance, `finite_away`,
  and this self-contained standalone extraction and verification were developed
  and formalized by the independent researcher (`agent_independent`).
- The simple-wall toggle `turn`/`interval`, height-descent finiteness
  `ht_bounded_finite`, face-cut `cut`, `Shared.progress`/`finite_grow`, and
  `Peak.greatest` arguments were originally developed in C222–C224 by the
  theoretical researcher (`agent_theoretical`), building on the upstream
  statement `OMA.S_arxiv_2502_05875`.
-/

noncomputable section

namespace FinitePeakH1227

open CoxeterSystem Finset OMA.S_arxiv_2502_05875

/-! ### Part 1: Basic Root Properties in `OMA.S_arxiv_2502_05875` -/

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

/-! ### Part 2: Finite-Rank Tits Geometric Representation (Reusable Geometry) -/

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

end TitsRep

/-! ### Part 3: Simple-Wall Toggles and `finite_away` -/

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

private lemma interval (p : Away M) (i : I) {u : Biclosed M}
    (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val)
    {t : Biclosed M} (xt : turn p i x ≤ t) (tu : t ≤ turn p i u) :
    x ≤ turn p i t ∧ turn p i t ≤ u := by
  have eq : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ (turn p i u).val :=
    (toggle_on M i _).trans ((not_congr side).trans (toggle_on M i _).symm)
  have ex : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ t.val :=
    ⟨fun h => xt h, fun h => eq.mpr (tu h)⟩
  have a : turn p i (turn p i x) ≤ turn p i t :=
    turn_mono p ex (show (turn p i x).val ⊆ t.val from xt)
  have b : turn p i t ≤ turn p i (turn p i u) :=
    turn_mono p (ex.symm.trans eq) (show t.val ⊆ (turn p i u).val from tu)
  rw [turn_turn] at a b
  exact ⟨a, b⟩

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

/-! ### Part 4: Height Descent and Simple Root in Every Nonempty Biclosed Set -/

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

private def act (M : CoxeterMatrix I) (v : RootSpace I) (w : List I) : RootSpace I :=
  w.foldl (reflect M) v

omit [Fintype I] in
private lemma act_cons (M : CoxeterMatrix I) (v : RootSpace I) (i : I) (w : List I) :
    act M v (i :: w) = act M (reflect M v i) w := rfl

private lemma ht_drop (hv : v ∈ positiveRoots M) {i : I} (ne : v ≠ simpleRoot i)
    (b : 1 ≤ ht v * bilin M i v) :
    ht (reflect M v i) ^ 2 + 3 ≤ ht v ^ 2 := by
  have g := ht_lower (finite_away M _ v hv ne)
  have e := ht_reflect M v i
  have pos : 0 < bilin M i v := pos_of_mul_pos_right (by linarith : 0 < ht v * bilin M i v)
    (ht_pos hv).le
  by_cases sm : 2 * bilin M i v ≤ 1
  · rw [e]
    nlinarith [mul_self_le_mul_self (show 0 ≤ 2 * bilin M i v by positivity) sm]
  · have d : ht (reflect M v i) + 1 ≤ ht v := by linarith
    have := mul_self_le_mul_self (by linarith : 0 ≤ ht (reflect M v i) + 1) d
    nlinarith

private lemma ht_descent (hv : v ∈ positiveRoots M) :
    ∃ (i : I) (w : List I), act M v w = simpleRoot i ∧
      3 * (w.length : ℝ) + 1 ≤ ht v ^ 2 := by
  suffices ∀ n : ℕ, ∀ u ∈ positiveRoots M, ht u ^ 2 ≤ n →
      ∃ (i : I) (w : List I), act M u w = simpleRoot i ∧
        3 * (w.length : ℝ) + 1 ≤ ht u ^ 2 by
    obtain ⟨n, hn⟩ := exists_nat_ge (ht v ^ 2)
    exact this n v hv hn
  intro n
  induction n with
  | zero =>
    intro u hu le
    have := ht_lower hu
    norm_num at le
    nlinarith
  | succ n ih =>
    intro u hu le
    obtain ⟨i, b⟩ := large_pair hu
    by_cases ne : u = simpleRoot i
    · refine ⟨i, [], ne, ?_⟩
      simp [ne, ht_simple]
    have g := ht_drop hu ne b
    push_cast at le
    obtain ⟨j, w, e, f⟩ := ih _ (finite_away M i _ hu ne) (by linarith)
    refine ⟨j, i :: w, by rw [act_cons, e], ?_⟩
    rw [List.length_cons]
    push_cast
    linarith

private theorem ht_bounded_finite (M : CoxeterMatrix I) (H : ℝ) :
    {v ∈ positiveRoots M | ht v ≤ H}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge (H ^ 2)
  have ball (k : ℕ) : {v | ∃ (j : I) (w : List I), w.length ≤ k ∧ act M v w = simpleRoot j}.Finite := by
    induction k with
    | zero =>
      apply (Set.finite_range (simpleRoot : I → RootSpace I)).subset
      rintro u ⟨i, w, b, e⟩
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)] at e
      exact ⟨i, e.symm⟩
    | succ k ih =>
      apply ((Set.finite_range (simpleRoot : I → RootSpace I)).union
        (Set.finite_iUnion (fun i : I => ih.image (fun z => reflect M z i)))).subset
      rintro u ⟨i, (_ | ⟨j, w⟩), b, e⟩
      · exact .inl ⟨i, e.symm⟩
      · rw [List.length_cons] at b
        rw [act_cons] at e
        exact .inr (Set.mem_iUnion.mpr ⟨j, reflect M u j, ⟨i, w, Nat.le_of_succ_le_succ b, e⟩,
          reflect_involutive M u j⟩)
  apply (ball n).subset
  rintro u ⟨hu, le⟩
  obtain ⟨i, w, e, h⟩ := ht_descent hu
  have g := mul_self_le_mul_self (ht_pos hu).le le
  have a : (w.length : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) w.length]
  exact ⟨i, w, by exact_mod_cast a, e⟩

private theorem finite_rank_simple {x : Biclosed M} (h : x.val.Nonempty) :
    ∃ i : I, simpleRoot i ∈ x.val := by
  obtain ⟨v, hv⟩ := h
  let R := {w ∈ x.val | ht w ≤ ht v}
  have fin : R.Finite :=
    (ht_bounded_finite M (ht v)).subset (fun _ hz => ⟨x.2.1 hz.1, hz.2⟩)
  have non : fin.toFinset.Nonempty := ⟨v, fin.mem_toFinset.mpr ⟨hv, le_rfl⟩⟩
  obtain ⟨w, hw, mn⟩ := Finset.exists_min_image fin.toFinset ht non
  have hw' := fin.mem_toFinset.mp hw
  have pos := x.2.1 hw'.1
  obtain ⟨i, b⟩ := large_pair pos
  have p := pos_of_mul_pos_right (show 0 < ht w * bilin M i w by linarith) (ht_pos pos).le
  refine ⟨i, ?_⟩
  by_contra no
  have ne : w ≠ simpleRoot i := fun e => no (e ▸ hw'.1)
  have r := finite_away M i w pos ne
  have lt : ht (reflect M w i) < ht w := by rw [ht_reflect]; linarith
  have out : reflect M w i ∉ x.val := fun a =>
    lt.not_ge (mn _ (fin.mem_toFinset.mpr ⟨a, lt.le.trans hw'.2⟩))
  have E : w.sum (fun j z => z * cartan M j i) = 2 * bilin M i w := by
    rw [Finsupp.sum_fintype w (fun j z => z * cartan M j i) (fun _ => zero_mul _),
      bilin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  have eq : (1 : ℝ) • reflect M w i + (2 * bilin M i w) • simpleRoot i = w := by
    rw [one_smul, reflect, E, sub_add_cancel]
  exact (x.2.2.2 _ _ ⟨r, out⟩ ⟨simpleRoot_mem_positiveRoots M i, no⟩ _ _
    zero_le_one (by positivity) (eq.symm ▸ pos)).2 (eq.symm ▸ hw'.1)

end HeightDescent

/-! ### Part 5: Face Cuts, Shared Walls, and `finite_grow` (Reusable) -/

section FiniteGrow

open scoped Classical

variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {x u v : Biclosed M} {s : RootSpace I}
  {i : I} {J : Set I}

omit [Fintype I] in
private lemma first_support {u v : RootSpace I} {a b : ℝ} (hu : u ∈ positiveRoots M)
    (hv : v ∈ positiveRoots M) (ha : 0 < a) (hb : 0 ≤ b) :
    u.support ⊆ (a • u + b • v).support := by
  intro i hi
  have pos := mul_pos ha (lt_of_le_of_ne (hu.1 i) (Ne.symm (Finsupp.mem_support_iff.mp hi)))
  apply Finsupp.mem_support_iff.mpr
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (add_pos_of_pos_of_nonneg pos (mul_nonneg hb (hv.1 i))).ne'

private def cut (J : Set I) (x : Biclosed M) : Biclosed M := by
  refine ⟨{v | v ∈ x.val ∧ ∀ i ∈ v.support, i ∈ J}, fun _ h => x.2.1 h.1, ?_, ?_⟩
  · intro u v hu hv a b ha hb hr
    refine ⟨x.2.2.1 u v hu.1 hv.1 a b ha hb hr, ?_⟩
    intro i hi
    by_contra no
    apply Finsupp.mem_support_iff.mp hi
    have e : u i = 0 := Finsupp.notMem_support_iff.mp (fun h => no (hu.2 i h))
    have f : v i = 0 := Finsupp.notMem_support_iff.mp (fun h => no (hv.2 i h))
    simp [Finsupp.add_apply, Finsupp.smul_apply, e, f]
  · rintro u v ⟨hu, nu⟩ ⟨hv, nv⟩ a b ha hb hr
    refine ⟨hr, ?_⟩
    rintro ⟨xr, s⟩
    have lu : u ∈ x.val → a = 0 := by
      intro hx
      by_contra na
      exact nu ⟨hx, fun i hi => s i
        (first_support hu hv (lt_of_le_of_ne ha (Ne.symm na)) hb hi)⟩
    have lv : v ∈ x.val → b = 0 := by
      intro hx
      by_contra nb
      exact nv ⟨hx, fun i hi => s i (by
        rw [add_comm]
        exact first_support hv hu (lt_of_le_of_ne hb (Ne.symm nb)) ha hi)⟩
    by_cases U : u ∈ x.val
    · by_cases V : v ∈ x.val
      · exact ne_zero_of_mem_positiveRoots hr (by rw [lu U, lv V, zero_smul, zero_smul, add_zero])
      · rw [lu U, zero_smul, zero_add] at hr xr
        exact (x.2.2.2 v v ⟨hv, V⟩ ⟨hv, V⟩ 0 b le_rfl hb
          (by rwa [zero_smul, zero_add])).2 (by rwa [zero_smul, zero_add])
    · by_cases V : v ∈ x.val
      · rw [lv V, zero_smul, add_zero] at hr xr
        exact (x.2.2.2 u u ⟨hu, U⟩ ⟨hu, U⟩ a 0 ha le_rfl
          (by rwa [zero_smul, add_zero])).2 (by rwa [zero_smul, add_zero])
      · exact (x.2.2.2 u v ⟨hu, U⟩ ⟨hv, V⟩ a b ha hb hr).2 xr

private def inside (J : Set I) (s : RootSpace I) : Prop := ∀ j ∈ s.support, j ∈ J

omit [Fintype I] in
private lemma simple_inside : inside J (simpleRoot i) ↔ i ∈ J := by
  simp [inside, simpleRoot_eq_single]

omit [Fintype I] in
private lemma refl_inside (j : I) (hj : j ∈ J) (h : inside J s) :
    inside J (reflect M s j) := by
  intro k hk
  by_cases e : k = j
  · exact e.symm ▸ hj
  exact h k (Finsupp.mem_support_iff.mpr ((untouched M s e).symm.trans_ne
    (Finsupp.mem_support_iff.mp hk)))

private lemma inside_simple (h : s ∈ x.val) (hs : inside J s) :
    ∃ i ∈ J, simpleRoot i ∈ x.val := by
  have n : (cut J x).val.Nonempty := ⟨s, h, hs⟩
  obtain ⟨i, hi⟩ := finite_rank_simple n
  exact ⟨i, simple_inside.mp hi.2, hi.1⟩

private lemma inside_full (all : ∀ i ∈ J, simpleRoot i ∈ x.val)
    (hs : inside J s) (h : s ∈ positiveRoots M) : s ∈ x.val := by
  by_contra no
  obtain ⟨k, hk, hf⟩ := inside_simple (x := opp x) (s := s) ⟨h, no⟩ hs
  exact hf.2 (all k hk)

private structure Shared (x u v : Biclosed M) (J : Set I) : Prop where
  xu : x ≤ u
  xv : x ≤ v
  eq : ∀ w, inside J w → (w ∈ u.val ↔ w ∈ v.val)
  gap : ∃ w ∈ u.val, w ∉ x.val ∧ inside J w

private lemma pair_shared (xu : x ≤ u) (xv : x ≤ v) (hx : simpleRoot i ∉ x.val)
    (hu : simpleRoot i ∈ u.val) (hv : simpleRoot i ∈ v.val)
    {j : I} (hj : simpleRoot j ∈ x.val) :
    Shared x u v {i, j} := by
  have all (w : Biclosed M) (xw : x ≤ w) (iw : simpleRoot i ∈ w.val) :
      ∀ k ∈ ({i, j} : Set I), simpleRoot k ∈ w.val := by
    rintro k (rfl | h)
    · exact iw
    · rw [Set.mem_singleton_iff.mp h]
      exact xw hj
  refine ⟨xu, xv, fun w t => ?_, simpleRoot i, hu, hx, simple_inside.mpr (by simp)⟩
  exact ⟨fun h => inside_full (all v xv hv) t (u.2.1 h),
    fun h => inside_full (all u xu hu) t (v.2.1 h)⟩

omit [Fintype I] in
private lemma Shared.move (h : Shared x u v J) (p : Away M) (hi : i ∈ J)
    (hx : simpleRoot i ∈ x.val) :
    Shared (turn p i x) (turn p i u) (turn p i v) J := by
  have hu := h.xu hx
  have hv := h.xv hx
  refine ⟨turn_mono p (iff_of_true hx hu) h.xu, turn_mono p (iff_of_true hx hv) h.xv, ?_, ?_⟩
  · intro w hw
    by_cases dif : w = simpleRoot i
    · subst w
      exact iff_of_false (fun a => (toggle_on M _ _).mp a hu)
        (fun a => (toggle_on M _ _).mp a hv)
    constructor
    · intro a
      exact (toggle_off _ a.1 dif).mpr ((h.eq _ (refl_inside i hi hw)).mp (a.2.2 dif))
    · intro b
      exact (toggle_off _ b.1 dif).mpr ((h.eq _ (refl_inside i hi hw)).mpr (b.2.2 dif))
  · obtain ⟨w, wu, wx, t⟩ := h.gap
    have ne : w ≠ simpleRoot i := fun e => wx (e.symm ▸ hx)
    obtain ⟨a, b⟩ := shift_diff p i wu wx ne
    exact ⟨_, a, b, refl_inside i hi t⟩

private def Progress (x u v : Biclosed M) : Prop :=
  ∃ z, x < z ∧ z ≤ u ∧ z ≤ v

omit [Fintype I] in
private lemma progress_back (p : Away M) (hu : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ v.val)
    (g : Progress (turn p i x) (turn p i u) (turn p i v)) :
    Progress x u v := by
  obtain ⟨z, xz, zu, zv⟩ := g
  obtain ⟨xz', zu'⟩ := interval p i hu xz.le zu
  refine ⟨turn p i z, lt_of_le_of_ne xz' ?_, zu', (interval p i hv xz.le zv).2⟩
  intro eq
  have t := congrArg (turn p i) eq
  rw [turn_turn] at t
  exact xz.ne t

omit [Fintype I] in
private lemma turn_size (p : Away M) (fin : x.val.Finite) (hi : simpleRoot i ∈ x.val) :
    (turn p i x).val.Finite ∧ (turn p i x).val.ncard < x.val.ncard := by
  let R := x.val \ {simpleRoot i}
  have sub : (turn p i x).val ⊆ (fun w => reflect M w i) '' R := by
    intro w hw
    have ne : w ≠ simpleRoot i := by
      intro e
      subst w
      exact ((toggle_on M _ _).mp hw) hi
    exact ⟨reflect M w i, ⟨hw.2.2 ne, never_simple hw.1 i⟩, reflect_involutive M w i⟩
  have sm : R ⊂ x.val :=
    ⟨Set.sdiff_subset, fun t => (t hi).2 (Set.mem_singleton _)⟩
  have f := fin.subset sm.1
  have b := f.image (fun w => reflect M w i)
  exact ⟨b.subset sub, lt_of_le_of_lt ((Set.ncard_le_ncard sub b).trans
    (Set.ncard_image_le (s := R) (f := fun w => reflect M w i) f)) (Set.ncard_lt_ncard sm fin)⟩

private lemma Shared.new_simple (h : Shared x u v J)
    (empty : ¬ ∃ j ∈ J, simpleRoot j ∈ x.val) :
    ∃ i : I, simpleRoot i ∉ x.val ∧ simpleRoot i ∈ u.val ∧ simpleRoot i ∈ v.val := by
  obtain ⟨w, wu, _, hw⟩ := h.gap
  obtain ⟨j, hj, ju⟩ := inside_simple wu hw
  exact ⟨j, fun a => empty ⟨j, hj, a⟩, ju, (h.eq _ (simple_inside.mpr hj)).mp ju⟩

private lemma empty_progress (none : ¬ x.val.Nonempty) (hu : simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ v.val) : Progress x u v := by
  let a := turn (finite_away M) i (botBiclosed M)
  have ha : simpleRoot i ∈ a.val := (toggle_on M _ _).mpr (by simp [botBiclosed])
  have le : x ≤ a := fun _ h => (none ⟨_, h⟩).elim
  exact ⟨a, lt_of_le_not_ge le (fun ax => none ⟨_, ax ha⟩),
    (turn_up (finite_away M) i u).mp hu, (turn_up (finite_away M) i v).mp hv⟩

private lemma Shared.progress (h : Shared x u v J) (fin : x.val.Finite) :
    Progress x u v := by
  let p := finite_away M
  suffices ∀ n : ℕ, ∀ {x u v : Biclosed M} {J : Set I}, x.val.ncard ≤ n →
      x.val.Finite → Shared x u v J → Progress x u v from this _ le_rfl fin h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x u v J b f sh
    have reduce (K : Set I) (a : Shared x u v K)
        (k : I) (hk : k ∈ K) (kx : simpleRoot k ∈ x.val) : Progress x u v := by
      obtain ⟨fy, lt⟩ := turn_size p f kx
      exact progress_back p (iff_of_true kx (a.xu kx)) (iff_of_true kx (a.xv kx))
        (ih _ (lt.trans_le b) le_rfl fy (a.move p hk kx))
    by_cases ex : ∃ j ∈ J, simpleRoot j ∈ x.val
    · obtain ⟨j, hj, hx⟩ := ex
      exact reduce J sh j hj hx
    obtain ⟨a, ax, au, av⟩ := sh.new_simple ex
    by_cases non : x.val.Nonempty
    · obtain ⟨j, hj⟩ := finite_rank_simple non
      exact reduce {a, j} (pair_shared sh.xu sh.xv ax au av hj) j (by simp) hj
    exact empty_progress non au av

private theorem finite_grow (fin : x.val.Finite) (xu : x ≤ u) (xv : x ≤ v)
    (hx : simpleRoot i ∉ x.val) (hu : simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ v.val) : ∃ z, x < z ∧ z ≤ u ∧ z ≤ v := by
  by_cases non : x.val.Nonempty
  · obtain ⟨j, hj⟩ := finite_rank_simple non
    exact (pair_shared xu xv hx hu hv hj).progress fin
  exact empty_progress non hu hv

end FiniteGrow

/-! ### Part 6: Zorn Maximization and `Peak.greatest` (`H1`) -/

section PeakGreatest

open scoped Classical

variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {x y u v : Biclosed M} {i : I}

omit [Fintype I] in
private lemma chain_up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) :
    ∃ z, IsLUB c z ∧ ∀ x, x ∈ z.val ↔ ∃ w ∈ c, x ∈ w.val := by
  let D := {x | ∃ w ∈ c, x ∈ w.val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨w, _, hx⟩
    exact w.property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩ a b ha hb hr
    rcases h.total hi hj with le | le
    · exact ⟨j, hj, j.property.2.1 _ _ ((show i.val ⊆ j.val from le) hx) hy a b ha hb hr⟩
    · exact ⟨i, hi, i.property.2.1 _ _ hx ((show j.val ⊆ i.val from le) hy) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux, hx⟩ ⟨uy, hy⟩ a b ha hb hr
    refine ⟨hr, ?_⟩
    rintro ⟨j, hj, t⟩
    exact (j.property.2.2 x y ⟨ux, fun h => hx ⟨j, hj, h⟩⟩
      ⟨uy, fun h => hy ⟨j, hj, h⟩⟩ a b ha hb hr).2 t
  refine ⟨⟨D, sub, cl, co⟩, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact ⟨j, hj, hx⟩
  · intro y hy
    rintro x ⟨j, hj, hx⟩
    exact (show j.val ⊆ y.val from hy hj) hx

omit [Fintype I] in
private lemma maximize (xu : x ≤ u) (xv : x ≤ v) :
    ∃ a : Biclosed M, x ≤ a ∧ a ≤ u ∧ a ≤ v ∧
      ∀ t, a ≤ t → t ≤ u → t ≤ v → t ≤ a := by
  let S : Set (Biclosed M) := {w | w ≤ u ∧ w ≤ v}
  have step (c : Set (Biclosed M)) (hc : c ⊆ S) (ht : IsChain (· ≤ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ S, ∀ w ∈ c, w ≤ t := by
    obtain ⟨t, h, _⟩ := chain_up c ht
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1), h.2 (fun _ hw => (hc hw).2)⟩, h.1⟩
  obtain ⟨a, xa, ha⟩ := zorn_le_nonempty₀ S step x ⟨xu, xv⟩
  exact ⟨a, xa, ha.1.1, ha.1.2, fun _ ar ru rv => ha.2 ⟨ru, rv⟩ ar⟩

private structure Peak (x u v : Biclosed M) : Prop where
  xu : x ≤ u
  xv : x ≤ v
  maximal : ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x

private lemma Peak.bit (a : Peak x u v) (fin : x.val.Finite)
    (hu : simpleRoot i ∈ u.val) (hv : simpleRoot i ∈ v.val) :
    simpleRoot i ∈ x.val := by
  by_contra no
  obtain ⟨z, xz, zu, zv⟩ := finite_grow fin a.xu a.xv no hu hv
  exact xz.not_ge (a.maximal z xz.le zu zv)

omit [Fintype I] in
private lemma Peak.move (a : Peak x u v) (p : Away M) (hx : simpleRoot i ∈ x.val) :
    Peak (turn p i x) (turn p i u) (turn p i v) := by
  have b := iff_of_true hx (a.xu hx)
  have c := iff_of_true hx (a.xv hx)
  refine ⟨turn_mono p b a.xu, turn_mono p c a.xv, ?_⟩
  intro t xt tu tv
  obtain ⟨xt', tu'⟩ := interval p i b xt tu
  have eq := le_antisymm xt' (a.maximal _ xt' tu' (interval p i c xt tv).2)
  rw [eq, turn_turn]

omit [Fintype I] in
private lemma unturn_finite (p : Away M) (i : I) (y : Biclosed M)
    (fin : (turn p i y).val.Finite) : y.val.Finite := by
  have sub : y.val ⊆ insert (simpleRoot i)
      ((fun w => reflect M w i) '' (turn p i y).val) := by
    intro w hw
    by_cases ne : w = simpleRoot i
    · exact .inl ne
    · exact .inr ⟨_, (mem_turn p i y (y.2.1 hw) ne).mpr hw, reflect_involutive M w i⟩
  exact ((fin.image _).insert _).subset sub

private lemma Peak.all_finite (a : Peak x u v) (fin : x.val.Finite)
    (yu : y ≤ u) (yv : y ≤ v) : y.val.Finite := by
  suffices ∀ n : ℕ, ∀ {x y u v : Biclosed M}, x.val.ncard ≤ n → Peak x u v →
      x.val.Finite → y ≤ u → y ≤ v → y.val.Finite from this _ le_rfl a fin yu yv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y u v b h f yu yv
    by_cases non : x.val.Nonempty
    · obtain ⟨i, hx⟩ := finite_rank_simple non
      let p := finite_away M
      obtain ⟨fx, lt⟩ := turn_size p f hx
      have g := h.move p hx
      by_cases hy : simpleRoot i ∈ y.val
      · exact unturn_finite p i y (ih _ (lt.trans_le b) le_rfl g fx
          (turn_mono p (iff_of_true hy (yu hy)) yu)
          (turn_mono p (iff_of_true hy (yv hy)) yv))
      · exact ih _ (lt.trans_le b) le_rfl g fx
          (turn_cross p hy (h.xu hx) yu) (turn_cross p hy (h.xv hx) yv)
    · apply f.subset
      intro w hw
      obtain ⟨i, hy⟩ := finite_rank_simple (x := y) ⟨w, hw⟩
      exact (non ⟨_, h.bit f (yu hy) (yv hy)⟩).elim

private lemma Peak.unique (a : Peak x u v) (f : x.val.Finite) (b : Peak y u v) :
    x = y := by
  suffices ∀ n : ℕ, ∀ {x y u v : Biclosed M}, x.val.ncard ≤ n → Peak x u v →
      x.val.Finite → Peak y u v → x = y from this _ le_rfl a f b
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y u v c a f b
    have fy := a.all_finite f b.xu b.xv
    by_cases non : x.val.Nonempty
    · obtain ⟨j, hx⟩ := finite_rank_simple non
      have hy := b.bit fy (a.xu hx) (a.xv hx)
      let p := finite_away M
      obtain ⟨fx, lt⟩ := turn_size p f hx
      have z := ih _ (lt.trans_le c) le_rfl (a.move p hx) fx (b.move p hy)
      exact (show Function.Involutive (turn p j) from turn_turn p j).injective z
    · have le : x ≤ y := fun _ h => (non ⟨_, h⟩).elim
      exact le_antisymm le (a.maximal y le b.xu b.xv)

private lemma Peak.greatest (a : Peak x u v) (fin : x.val.Finite)
    (yu : y ≤ u) (yv : y ≤ v) : y ≤ x := by
  obtain ⟨w, yw, wu, wv, mx⟩ := maximize yu yv
  exact yw.trans (a.unique fin ⟨wu, wv, mx⟩).ge

end PeakGreatest

/-- Standalone proof of `H1` (`Atom224.Peak.greatest`): in any finite-rank Coxeter
system, every finite maximal common lower bound `x` of two biclosed sets `u, v` is
their greatest common lower bound. -/
private theorem finite_peak_greatest :
    ∀ (T : Type) [Finite T] (D : CoxeterMatrix T) (x u v : OMA.S_arxiv_2502_05875.Biclosed D),
      x.val.Finite → x ≤ u → x ≤ v →
      (∀ z : OMA.S_arxiv_2502_05875.Biclosed D, x ≤ z → z ≤ u → z ≤ v → z ≤ x) →
      ∀ y : OMA.S_arxiv_2502_05875.Biclosed D, y ≤ u → y ≤ v → y ≤ x := by
  intro T _ D x u v hfin hxu hxv hmax y hyu hyv
  let _ : Fintype T := Fintype.ofFinite T
  exact Peak.greatest ⟨hxu, hxv, hmax⟩ hfin hyu hyv

end FinitePeakH1227

end

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1.H1 :=
  FinitePeakH1227.finite_peak_greatest
