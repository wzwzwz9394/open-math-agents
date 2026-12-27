import OMAReductions.R_arxiv_2502_05875_R1_H2_R2

/-!
Proof of `OMA.R_arxiv_2502_05875_R1_H2_R2.H2` (parabolic support lemma for Coxeter root systems).

Given a Coxeter matrix `M` on `I`, we construct the Tits geometric representation
`geomRep M : M.Group →* Module.End ℝ (RootSpace I)` preserving the symmetric Cartan bilinear form
`ip M`, verifying the dihedral relations `(R i * R j) ^ (M i j) = 1` via the real trigonometric
recurrence `sin ((k + 1) θ) + sin ((k - 1) θ) = 2 cos θ * sin (k θ)`. Using the same recurrence
and downward dihedral descent chains, we prove Tits's sign theorem: `geomRep M w (simpleRoot i)`
is coordinatewise nonnegative if and only if `¬ M.toCoxeterSystem.IsRightDescent w i`.

Finally, for any positive root `x` supported on `J : Finset I`, `ip M x x = 2 > 0` yields some
`j ∈ J` with `x j > 0` and `ip M x (simpleRoot j) > 0`. If `x ≠ simpleRoot j`, reflecting by `j`
produces a positive root `x'` still supported on `J` whose associated reflection `t' = s j * t * s j`
satisfies `ℓ(t') < ℓ(t)` by Tits's sign theorem applied to `t * s j`, completing the proof by
strong induction on `ℓ(t)`.
-/

namespace OMA.P_arxiv_2502_05875_R1_H2_R2_H2

open OMA.S_arxiv_2502_05875
open OMA.R_arxiv_2502_05875_R1

private lemma cartan_symm {I : Type*} (M : CoxeterMatrix I) (i j : I) :
    cartan M i j = cartan M j i := by
  simp only [cartan, M.symmetric i j]

private lemma cartan_self {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  simp only [cartan, M.diagonal i, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, div_one,
    Real.cos_pi]
  ring

private noncomputable def ip {I : Type*} (M : CoxeterMatrix I) (u v : RootSpace I) : ℝ :=
  u.sum fun a x => v.sum fun b y => x * y * cartan M a b

private lemma ip_symm {I : Type*} (M : CoxeterMatrix I) (u v : RootSpace I) :
    ip M u v = ip M v u := by
  unfold ip
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr (fun b _ => ?_)
  refine Finsupp.sum_congr (fun a _ => ?_)
  rw [cartan_symm M a b]
  ring

private lemma ip_add_left {I : Type*} (M : CoxeterMatrix I) (u₁ u₂ v : RootSpace I) :
    ip M (u₁ + u₂) v = ip M u₁ v + ip M u₂ v := by
  unfold ip
  rw [Finsupp.sum_add_index']
  · intro a; simp
  · intro a x₁ x₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr (fun b _ => ?_)
    ring

private lemma ip_sub_left {I : Type*} (M : CoxeterMatrix I) (u₁ u₂ v : RootSpace I) :
    ip M (u₁ - u₂) v = ip M u₁ v - ip M u₂ v := by
  have h : u₁ - u₂ + u₂ = u₁ := sub_add_cancel u₁ u₂
  have h2 := ip_add_left M (u₁ - u₂) u₂ v
  rw [h] at h2
  linarith

private lemma ip_smul_left {I : Type*} (M : CoxeterMatrix I) (c : ℝ) (u v : RootSpace I) :
    ip M (c • u) v = c * ip M u v := by
  unfold ip
  rw [Finsupp.sum_smul_index' (by intro a; simp)]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun a _ => ?_)
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr (fun b _ => ?_)
  ring

private lemma ip_add_right {I : Type*} (M : CoxeterMatrix I) (u v₁ v₂ : RootSpace I) :
    ip M u (v₁ + v₂) = ip M u v₁ + ip M u v₂ := by
  rw [ip_symm, ip_add_left, ip_symm M v₁ u, ip_symm M v₂ u]

private lemma ip_sub_right {I : Type*} (M : CoxeterMatrix I) (u v₁ v₂ : RootSpace I) :
    ip M u (v₁ - v₂) = ip M u v₁ - ip M u v₂ := by
  rw [ip_symm, ip_sub_left, ip_symm M v₁ u, ip_symm M v₂ u]

private lemma ip_smul_right {I : Type*} (M : CoxeterMatrix I) (c : ℝ) (u v : RootSpace I) :
    ip M u (c • v) = c * ip M u v := by
  rw [ip_symm, ip_smul_left, ip_symm]

private lemma ip_simpleRoot_right {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    ip M v (simpleRoot i) = v.sum fun j z => z * cartan M j i := by
  unfold ip
  rw [simpleRoot_eq_single]
  refine Finsupp.sum_congr (fun a _ => ?_)
  rw [Finsupp.sum_single_index (by simp)]
  ring

private lemma ip_simpleRoot_simpleRoot {I : Type*} (M : CoxeterMatrix I) (i j : I) :
    ip M (simpleRoot i) (simpleRoot j) = cartan M i j := by
  rw [ip_simpleRoot_right, simpleRoot_eq_single, Finsupp.sum_single_index (by simp), one_mul]

private lemma ip_simpleRoot_self {I : Type*} (M : CoxeterMatrix I) (i : I) :
    ip M (simpleRoot i) (simpleRoot i) = 2 := by
  rw [ip_simpleRoot_simpleRoot, cartan_self]

private lemma reflect_eq_ip {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    reflect M v i = v - (ip M v (simpleRoot i)) • simpleRoot i := by
  rw [reflect, ip_simpleRoot_right]

private lemma reflect_add {I : Type*} (M : CoxeterMatrix I) (u v : RootSpace I) (i : I) :
    reflect M (u + v) i = reflect M u i + reflect M v i := by
  simp only [reflect_eq_ip, ip_add_left, add_smul]
  abel

private lemma reflect_smul {I : Type*} (M : CoxeterMatrix I) (c : ℝ) (v : RootSpace I) (i : I) :
    reflect M (c • v) i = c • reflect M v i := by
  simp only [reflect_eq_ip, ip_smul_left, smul_sub, smul_smul]

private lemma reflect_simpleRoot_self {I : Type*} (M : CoxeterMatrix I) (i : I) :
    reflect M (simpleRoot i) i = -simpleRoot i := by
  rw [reflect_eq_ip, ip_simpleRoot_self, two_smul, sub_add_cancel_left]

private lemma ip_reflect {I : Type*} (M : CoxeterMatrix I) (u v : RootSpace I) (i : I) :
    ip M (reflect M u i) (reflect M v i) = ip M u v := by
  simp only [reflect_eq_ip, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
    ip_simpleRoot_self, ip_symm M (simpleRoot i) v]
  ring

private noncomputable def reflLin {I : Type*} (M : CoxeterMatrix I) (i : I) :
    Module.End ℝ (RootSpace I) where
  toFun v := reflect M v i
  map_add' u v := reflect_add M u v i
  map_smul' c v := reflect_smul M c v i

private lemma reflLin_apply {I : Type*} (M : CoxeterMatrix I) (i : I) (v : RootSpace I) :
    reflLin M i v = reflect M v i := rfl

private lemma reflLin_mul_self {I : Type*} (M : CoxeterMatrix I) (i : I) :
    reflLin M i * reflLin M i = 1 := by
  ext v
  simp [reflLin_apply, reflect_involutive]

private lemma reflect_span_i {I : Type*} (M : CoxeterMatrix I) (i j : I) (a b : ℝ) :
    reflect M (a • simpleRoot i + b • simpleRoot j) i =
      (-a - cartan M j i * b) • simpleRoot i + b • simpleRoot j := by
  rw [reflect_eq_ip, ip_add_left, ip_smul_left, ip_smul_left, ip_simpleRoot_self,
    ip_simpleRoot_simpleRoot]
  ext k
  simp [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply]
  ring

private lemma reflect_span_j {I : Type*} (M : CoxeterMatrix I) (i j : I) (a b : ℝ) :
    reflect M (a • simpleRoot i + b • simpleRoot j) j =
      a • simpleRoot i + (-b - cartan M i j * a) • simpleRoot j := by
  rw [add_comm (a • simpleRoot i), reflect_span_i, add_comm]

private lemma sin_recurrence (θ : ℝ) (t : ℤ) :
    2 * Real.cos θ * Real.sin ((t : ℝ) * θ) - Real.sin (((t - 1 : ℤ) : ℝ) * θ) =
      Real.sin (((t + 1 : ℤ) : ℝ) * θ) := by
  push_cast
  have h1 : ((t : ℝ) + 1) * θ = (t : ℝ) * θ + θ := by ring
  have h2 : ((t : ℝ) - 1) * θ = (t : ℝ) * θ - θ := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma dihedral_pow_finite {I : Type*} (M : CoxeterMatrix I) (i j : I)
    (hpos : 2 ≤ M i j) :
    let θ : ℝ := Real.pi / (M i j : ℝ)
    let s : ℤ → ℝ := fun t => Real.sin ((t : ℝ) * θ) / Real.sin θ
    (∀ r : ℕ, ((reflLin M i * reflLin M j) ^ r) (simpleRoot i) =
        s (2 * r + 1) • simpleRoot i + s (2 * r) • simpleRoot j) ∧
    (∀ r : ℕ, ((reflLin M i * reflLin M j) ^ r) (simpleRoot j) =
        (-s (2 * r)) • simpleRoot i + (-s (2 * r - 1)) • simpleRoot j) := by
  intro θ s
  have hm0 : M i j ≠ 0 := by omega
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
  have hθ_lt : θ < Real.pi := by
    dsimp only [θ]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
    have : (2 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast hpos
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
  have hcij : cartan M i j = -2 * Real.cos θ := by simp [cartan, hm0, θ]
  have hcji : cartan M j i = -2 * Real.cos θ := by rw [cartan_symm, hcij]
  have hs_rec : ∀ t : ℤ, 2 * Real.cos θ * s t - s (t - 1) = s (t + 1) := by
    intro t
    dsimp only [s]
    rw [mul_div_assoc', ← sub_div, sin_recurrence θ t]
  have hstep : ∀ a b : ℝ,
      (reflLin M i * reflLin M j) (a • simpleRoot i + b • simpleRoot j) =
        (-a + 2 * Real.cos θ * (2 * Real.cos θ * a - b)) • simpleRoot i +
        (2 * Real.cos θ * a - b) • simpleRoot j := by
    intro a b
    change reflect M (reflect M (a • simpleRoot i + b • simpleRoot j) j) i = _
    rw [reflect_span_j, reflect_span_i, hcij, hcji]
    congr 1 <;> congr 1 <;> ring
  constructor
  · intro r
    induction r with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, zero_add]
      have hs1 : s 1 = 1 := by simp [s, hsin_ne]
      have hs0 : s 0 = 0 := by simp [s]
      rw [hs1, hs0, one_smul, zero_smul, add_zero]
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hstep]
      have h1 := hs_rec (2 * (r : ℤ) + 1)
      have h2 := hs_rec (2 * (r : ℤ) + 2)
      have he1 : (2 * (r : ℤ) + 1) - 1 = 2 * (r : ℤ) := by ring
      have he2 : (2 * (r : ℤ) + 1) + 1 = 2 * (r : ℤ) + 2 := by ring
      have he3 : (2 * (r : ℤ) + 2) - 1 = 2 * (r : ℤ) + 1 := by ring
      have he4 : (2 * (r : ℤ) + 2) + 1 = 2 * ((r + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      have he5 : (2 * (r : ℤ) + 2) = 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [he1, he2] at h1
      rw [he3, he4] at h2
      rw [h1]
      have h2' : -s (2 * (r : ℤ) + 1) + 2 * Real.cos θ * s (2 * (r : ℤ) + 2) =
          s (2 * ((r + 1 : ℕ) : ℤ) + 1) := by linarith
      rw [h2', he5]
  · intro r
    induction r with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, mul_zero, zero_sub]
      have hs0 : s 0 = 0 := by simp [s]
      have hsm1 : s (-1) = -1 := by
        dsimp only [s]
        simp [Real.sin_neg, hsin_ne]
      rw [hs0, hsm1, neg_zero, zero_smul, zero_add, neg_neg, one_smul]
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hstep]
      have h1 := hs_rec (2 * (r : ℤ))
      have h2 := hs_rec (2 * (r : ℤ) + 1)
      have he1 : (2 * (r : ℤ) + 1) - 1 = 2 * (r : ℤ) := by ring
      have he2 : (2 * (r : ℤ) + 1) + 1 = 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      have he3 : (2 * (r : ℤ)) + 1 = 2 * ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [he1, he2] at h2
      rw [he3] at h1
      have hA : 2 * Real.cos θ * (-s (2 * (r : ℤ))) - (-s (2 * (r : ℤ) - 1)) =
          -s (2 * ((r + 1 : ℕ) : ℤ) - 1) := by linarith
      have hB : -(-s (2 * (r : ℤ))) + 2 * Real.cos θ * (-s (2 * ((r + 1 : ℕ) : ℤ) - 1)) =
          -s (2 * ((r + 1 : ℕ) : ℤ)) := by rw [← he3]; linarith
      rw [hA, hB]

private lemma reflLin_isLiftable {I : Type*} (M : CoxeterMatrix I) :
    M.IsLiftable (reflLin M) := by
  intro i j
  by_cases hm0 : M i j = 0
  · rw [hm0, pow_zero]
  · by_cases hij : i = j
    · subst hij
      rw [M.diagonal i, pow_one, reflLin_mul_self]
    · have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
      have hpos : 2 ≤ M i j := by omega
      set m := M i j
      set θ : ℝ := Real.pi / (m : ℝ)
      have hθ_pos : 0 < θ := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
      have hθ_lt : θ < Real.pi := by
        dsimp only [θ]
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
      have hcij : cartan M i j = -2 * Real.cos θ := by simp [cartan, hm0, θ, m]
      have hcji : cartan M j i = -2 * Real.cos θ := by rw [cartan_symm, hcij]
      obtain ⟨hpi, hpj⟩ := dihedral_pow_finite M i j hpos
      have hm_eq : (2 * (m : ℕ) : ℝ) * θ = 2 * Real.pi := by
        dsimp only [θ]
        have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        field_simp [hmR]
      have hsm0 : Real.sin (((2 * (m : ℕ) : ℤ) : ℝ) * θ) / Real.sin θ = 0 := by
        push_cast; rw [hm_eq, Real.sin_two_pi, zero_div]
      have hsm1 : Real.sin (((2 * (m : ℕ) + 1 : ℤ) : ℝ) * θ) / Real.sin θ = 1 := by
        push_cast
        have : (2 * (m : ℝ) + 1) * θ = θ + 2 * Real.pi := by linarith [hm_eq]
        rw [this, Real.sin_add_two_pi, div_self hsin_ne]
      have hsm_1 : Real.sin (((2 * (m : ℕ) - 1 : ℤ) : ℝ) * θ) / Real.sin θ = -1 := by
        push_cast
        have : (2 * (m : ℝ) - 1) * θ = -θ + 2 * Real.pi := by linarith [hm_eq]
        rw [this, Real.sin_add_two_pi, Real.sin_neg, neg_div, div_self hsin_ne]
      have hfix_i : ((reflLin M i * reflLin M j) ^ m) (simpleRoot i) = simpleRoot i := by
        have h := hpi m
        dsimp only at h
        rw [h, hsm1, hsm0, one_smul, zero_smul, add_zero]
      have hfix_j : ((reflLin M i * reflLin M j) ^ m) (simpleRoot j) = simpleRoot j := by
        have h := hpj m
        dsimp only at h
        rw [h, hsm0, hsm_1, neg_zero, zero_smul, zero_add, neg_neg, one_smul]
      apply LinearMap.ext
      intro v
      rw [Module.End.one_apply]
      let ai : ℝ := ip M v (simpleRoot i)
      let aj : ℝ := ip M v (simpleRoot j)
      let lam : ℝ := (ai + Real.cos θ * aj) / (2 * Real.sin θ ^ 2)
      let mu : ℝ := (Real.cos θ * ai + aj) / (2 * Real.sin θ ^ 2)
      let u : RootSpace I := v - lam • simpleRoot i - mu • simpleRoot j
      have hui : ip M u (simpleRoot i) = 0 := by
        dsimp only [u, lam, mu]
        rw [ip_sub_left, ip_sub_left, ip_smul_left, ip_smul_left, ip_simpleRoot_self,
          ip_simpleRoot_simpleRoot, hcji]
        have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
        have h2s : 2 * Real.sin θ ^ 2 ≠ 0 := by positivity
        field_simp [h2s]
        dsimp only [ai, aj]
        rw [hsc]; ring
      have huj : ip M u (simpleRoot j) = 0 := by
        dsimp only [u, lam, mu]
        rw [ip_sub_left, ip_sub_left, ip_smul_left, ip_smul_left, ip_simpleRoot_self,
          ip_simpleRoot_simpleRoot, hcij]
        have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
        have h2s : 2 * Real.sin θ ^ 2 ≠ 0 := by positivity
        field_simp [h2s]
        dsimp only [ai, aj]
        rw [hsc]; ring
      have hfix_u_step : (reflLin M i * reflLin M j) u = u := by
        change reflect M (reflect M u j) i = u
        rw [reflect_eq_ip M u j, huj, zero_smul, sub_zero, reflect_eq_ip M u i, hui, zero_smul, sub_zero]
      have hfix_u : ∀ r : ℕ, ((reflLin M i * reflLin M j) ^ r) u = u := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, hfix_u_step]
      have hv_eq : v = u + lam • simpleRoot i + mu • simpleRoot j := by
        dsimp only [u]; abel
      conv_lhs => rw [hv_eq]
      rw [map_add, map_add, map_smul, map_smul, hfix_u m, hfix_i, hfix_j, ← hv_eq]

private noncomputable def geomRep {I : Type*} (M : CoxeterMatrix I) :
    M.Group →* Module.End ℝ (RootSpace I) :=
  M.toCoxeterSystem.lift ⟨reflLin M, reflLin_isLiftable M⟩

private lemma geomRep_simple {I : Type*} (M : CoxeterMatrix I) (i : I) (v : RootSpace I) :
    geomRep M (M.toCoxeterSystem.simple i) v = reflect M v i := by
  unfold geomRep
  rw [CoxeterSystem.lift_apply_simple]
  rfl

private lemma geomRep_mul {I : Type*} (M : CoxeterMatrix I) (w₁ w₂ : M.Group) (v : RootSpace I) :
    geomRep M (w₁ * w₂) v = geomRep M w₁ (geomRep M w₂ v) := by
  rw [map_mul, Module.End.mul_apply]

private lemma geomRep_one {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) :
    geomRep M 1 v = v := by
  rw [map_one, Module.End.one_apply]

private lemma geomRep_ip {I : Type*} (M : CoxeterMatrix I) (w : M.Group) (u v : RootSpace I) :
    ip M (geomRep M w u) (geomRep M w v) = ip M u v := by
  refine M.toCoxeterSystem.simple_induction_left
    (p := fun w => ip M (geomRep M w u) (geomRep M w v) = ip M u v) w ?_ ?_
  · simp
  · intro w' i ih
    rw [geomRep_mul, geomRep_mul, geomRep_simple, geomRep_simple, ip_reflect, ih]

private lemma foldl_reflect_eq_geomRep {I : Type*} (M : CoxeterMatrix I) (w : List I)
    (v : RootSpace I) :
    w.foldl (reflect M) v = geomRep M (M.toCoxeterSystem.wordProd w.reverse) v := by
  induction w generalizing v with
  | nil => simp
  | cons j ws ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton, geomRep_mul, geomRep_simple]

private lemma geomRep_wordProd_eq_foldl {I : Type*} (M : CoxeterMatrix I) (w : List I)
    (v : RootSpace I) :
    geomRep M (M.toCoxeterSystem.wordProd w) v = w.reverse.foldl (reflect M) v := by
  rw [foldl_reflect_eq_geomRep, List.reverse_reverse]

private lemma dihedral_alt_nonneg {I : Type*} (M : CoxeterMatrix I) (i j : I) (hij : i ≠ j)
    (k : ℕ) (hk : M i j ≠ 0 → k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      geomRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) (simpleRoot i) =
        a • simpleRoot i + b • simpleRoot j := by
  set cs := M.toCoxeterSystem
  rw [cs.prod_alternatingWord_eq_mul_pow i j k]
  have hpow : ∀ r : ℕ, geomRep M ((cs.simple i * cs.simple j) ^ r) =
      (reflLin M i * reflLin M j) ^ r := by
    intro r
    rw [map_pow, map_mul]
    unfold geomRep
    rw [CoxeterSystem.lift_apply_simple, CoxeterSystem.lift_apply_simple]
  by_cases hm0 : M i j = 0
  · have hcij : cartan M i j = -2 := by simp [cartan, hm0]
    have hcji : cartan M j i = -2 := by rw [cartan_symm, hcij]
    have hpow0 : ∀ r : ℕ, ((reflLin M i * reflLin M j) ^ r) (simpleRoot i) =
        ((2 * r + 1 : ℕ) : ℝ) • simpleRoot i + ((2 * r : ℕ) : ℝ) • simpleRoot j := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', Module.End.mul_apply, ih]
        change reflect M (reflect M _ j) i = _
        rw [reflect_span_j, reflect_span_i, hcij, hcji]
        congr 1 <;> congr 1 <;> push_cast <;> ring
    by_cases hev : Even k
    · rw [if_pos hev, one_mul, hpow, hpow0 (k / 2)]
      exact ⟨((2 * (k / 2) + 1 : ℕ) : ℝ), ((2 * (k / 2) : ℕ) : ℝ), by positivity, by positivity, rfl⟩
    · rw [if_neg hev, geomRep_mul, geomRep_simple, hpow, hpow0 (k / 2), reflect_span_j, hcij]
      refine ⟨((2 * (k / 2) + 1 : ℕ) : ℝ), ((2 * (k / 2) + 2 : ℕ) : ℝ), by positivity, by positivity, ?_⟩
      congr 1; congr 1; push_cast; ring
  · have hne1 : M i j ≠ 1 := M.off_diagonal i j hij
    have hpos : 2 ≤ M i j := by omega
    have hlt : k < M i j := hk hm0
    set m := M i j
    set θ : ℝ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
    have hθ_lt : θ < Real.pi := by
      dsimp only [θ]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega))]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hcij : cartan M i j = -2 * Real.cos θ := by simp [cartan, hm0, θ, m]
    have hpi := (dihedral_pow_finite M i j hpos).1
    have hsin_nn : ∀ t : ℕ, t ≤ m → 0 ≤ Real.sin ((t : ℝ) * θ) / Real.sin θ := by
      intro t ht
      apply div_nonneg _ hsin_pos.le
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · dsimp only [θ]
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        have : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast ht
        nlinarith [Real.pi_pos]
    by_cases hev : Even k
    · set r : ℕ := k / 2
      rw [if_pos hev, one_mul, hpow, hpi r]
      have h2r : 2 * r = k := by obtain ⟨t, rfl⟩ := hev; omega
      refine ⟨Real.sin (((2 * (r : ℤ) + 1 : ℤ) : ℝ) * θ) / Real.sin θ,
        Real.sin (((2 * (r : ℤ) : ℤ) : ℝ) * θ) / Real.sin θ, ?_, ?_, rfl⟩
      · have h1 := hsin_nn (2 * r + 1) (by omega)
        push_cast at h1 ⊢; exact h1
      · have h2 := hsin_nn (2 * r) (by omega)
        push_cast at h2 ⊢; exact h2
    · set r : ℕ := k / 2
      rw [if_neg hev, geomRep_mul, geomRep_simple, hpow, hpi r, reflect_span_j, hcij]
      have h2r : 2 * r + 1 = k := by
        have : k % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
        omega
      have hcomb :
          -(Real.sin (((2 * (r : ℤ) : ℤ) : ℝ) * θ) / Real.sin θ) -
            (-2 * Real.cos θ) * (Real.sin (((2 * (r : ℤ) + 1 : ℤ) : ℝ) * θ) / Real.sin θ) =
            Real.sin (((2 * r + 2 : ℕ) : ℝ) * θ) / Real.sin θ := by
        have hrec := sin_recurrence θ (2 * (r : ℤ) + 1)
        have he1 : ((2 * (r : ℤ) + 1 - 1 : ℤ) : ℝ) = ((2 * (r : ℤ) : ℤ) : ℝ) := by push_cast; ring
        have he2 : ((2 * (r : ℤ) + 1 + 1 : ℤ) : ℝ) = ((2 * r + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [he1, he2] at hrec
        have hstep :
            -(Real.sin (((2 * (r : ℤ) : ℤ) : ℝ) * θ) / Real.sin θ) -
              (-2 * Real.cos θ) * (Real.sin (((2 * (r : ℤ) + 1 : ℤ) : ℝ) * θ) / Real.sin θ) =
              (2 * Real.cos θ * Real.sin (((2 * (r : ℤ) + 1 : ℤ) : ℝ) * θ) -
                Real.sin (((2 * (r : ℤ) : ℤ) : ℝ) * θ)) / Real.sin θ := by ring
        rw [hstep, hrec]
      refine ⟨Real.sin (((2 * (r : ℤ) + 1 : ℤ) : ℝ) * θ) / Real.sin θ,
        Real.sin (((2 * r + 2 : ℕ) : ℝ) * θ) / Real.sin θ, ?_, ?_, ?_⟩
      · have h1 := hsin_nn (2 * r + 1) (by omega)
        push_cast at h1 ⊢; exact h1
      · exact hsin_nn (2 * r + 2) (by omega)
      · rw [hcomb]

private lemma exists_dihedral_bottom {I : Type*} (M : CoxeterMatrix I)
    (w : M.Group) (i j : I) (hij : i ≠ j)
    (hni : ¬ M.toCoxeterSystem.IsRightDescent w i)
    (hj : M.toCoxeterSystem.IsRightDescent w j) :
    ∃ (w' : M.Group) (k : ℕ),
      M.toCoxeterSystem.length w' < M.toCoxeterSystem.length w ∧
      ¬ M.toCoxeterSystem.IsRightDescent w' i ∧
      ¬ M.toCoxeterSystem.IsRightDescent w' j ∧
      (M i j ≠ 0 → k < M i j) ∧
      w = w' * M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k) := by
  set cs := M.toCoxeterSystem
  have haux : ∀ d : ℕ, ∀ (u : M.Group) (k : ℕ),
      cs.length u = d → 1 ≤ k → cs.length u + k = cs.length w →
      w = u * cs.wordProd (CoxeterSystem.alternatingWord i j k) →
      (M i j ≠ 0 → k < M i j) →
      ∃ (w' : M.Group) (k' : ℕ),
        cs.length w' < cs.length w ∧
        ¬ cs.IsRightDescent w' i ∧
        ¬ cs.IsRightDescent w' j ∧
        (M i j ≠ 0 → k' < M i j) ∧
        w = w' * cs.wordProd (CoxeterSystem.alternatingWord i j k') := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro u k hdu hk1 hlen hw hkM
      let lastStep : I := if Even k then i else j
      let nextStep : I := if Even k then j else i
      have hlast_nd : ¬ cs.IsRightDescent u lastStep := by
        intro hdesc
        have hw' : w = (u * cs.simple lastStep) *
            cs.wordProd (CoxeterSystem.alternatingWord i j (k - 1)) := by
          have hk_eq : k = (k - 1) + 1 := by omega
          have hpar : Even (k - 1) ↔ ¬ Even k := by
            rw [Nat.even_iff, Nat.even_iff]; omega
          have hhead : (if Even (k - 1) then j else i) = lastStep := by
            dsimp only [lastStep]
            by_cases he : Even k
            · rw [if_pos he, if_neg (mt hpar.mp (not_not.mpr he))]
            · rw [if_neg he, if_pos (hpar.mpr he)]
          conv_lhs => rw [hw, hk_eq, CoxeterSystem.alternatingWord_succ', hhead,
            CoxeterSystem.wordProd_cons, ← mul_assoc]
        have hle : cs.length w ≤ cs.length (u * cs.simple lastStep) + (k - 1) := by
          calc cs.length w
              ≤ cs.length (u * cs.simple lastStep) +
                cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (k - 1))) := by
                rw [hw']; exact cs.length_mul_le _ _
            _ ≤ cs.length (u * cs.simple lastStep) + (CoxeterSystem.alternatingWord i j (k - 1)).length := by
                have := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j (k - 1))
                omega
            _ = cs.length (u * cs.simple lastStep) + (k - 1) := by
                rw [CoxeterSystem.length_alternatingWord]
        have hlt : cs.length (u * cs.simple lastStep) < cs.length u := hdesc
        omega
      by_cases hnext : cs.IsRightDescent u nextStep
      · set u' := u * cs.simple nextStep
        have hlu' : cs.length u' + 1 = cs.length u := cs.isRightDescent_iff.mp hnext
        have hw' : w = u' * cs.wordProd (CoxeterSystem.alternatingWord i j (k + 1)) := by
          have hhead : (if Even k then j else i) = nextStep := rfl
          rw [CoxeterSystem.alternatingWord_succ', hhead, CoxeterSystem.wordProd_cons,
            ← mul_assoc, cs.simple_mul_simple_cancel_right, hw]
        have hk'M : M i j ≠ 0 → k + 1 < M i j := by
          intro hm0
          have hklt := hkM hm0
          by_contra hge
          have hkeq : k + 1 = M i j := by omega
          have hbraid : cs.wordProd (CoxeterSystem.alternatingWord i j (k + 1)) =
              cs.wordProd (CoxeterSystem.alternatingWord j i (M i j)) := by
            rw [hkeq]
            have hb := cs.wordProd_braidWord_eq i j
            dsimp only [CoxeterSystem.braidWord] at hb
            rw [M.symmetric j i] at hb
            exact hb
          have hm1 : M i j = (M i j - 1) + 1 := by
            have := M.off_diagonal i j hij; omega
          have hws : w * cs.simple i = u' *
              cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)) := by
            conv_lhs =>
              rw [hw', hbraid, hm1, CoxeterSystem.alternatingWord_succ,
                CoxeterSystem.wordProd_concat, ← mul_assoc, cs.simple_mul_simple_cancel_right]
          have hle : cs.length (w * cs.simple i) ≤ cs.length u' + (M i j - 1) := by
            calc cs.length (w * cs.simple i)
                ≤ cs.length u' + cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1))) := by
                  rw [hws]; exact cs.length_mul_le _ _
              _ ≤ cs.length u' + (CoxeterSystem.alternatingWord i j (M i j - 1)).length := by
                  have := cs.length_wordProd_le (CoxeterSystem.alternatingWord i j (M i j - 1))
                  omega
              _ = cs.length u' + (M i j - 1) := by rw [CoxeterSystem.length_alternatingWord]
          have hni_le : cs.length w ≤ cs.length (w * cs.simple i) := Nat.le_of_not_lt hni
          omega
        exact ih (cs.length u') (by omega) u' (k + 1) rfl (by omega) (by omega) hw' hk'M
      · refine ⟨u, k, by omega, ?_, ?_, hkM, hw⟩
        · by_cases he : Even k
          · simpa [lastStep, he] using hlast_nd
          · simpa [nextStep, he] using hnext
        · by_cases he : Even k
          · simpa [nextStep, he] using hnext
          · simpa [lastStep, he] using hlast_nd
  have hlu1 : cs.length (w * cs.simple j) + 1 = cs.length w := cs.isRightDescent_iff.mp hj
  have hw1 : w = (w * cs.simple j) * cs.wordProd (CoxeterSystem.alternatingWord i j 1) := by
    simp [CoxeterSystem.alternatingWord, cs.simple_mul_simple_cancel_right]
  have h1M : M i j ≠ 0 → 1 < M i j := by
    intro hm0
    have := M.off_diagonal i j hij
    omega
  exact haux (cs.length (w * cs.simple j)) (w * cs.simple j) 1 rfl le_rfl hlu1 hw1 h1M

private theorem tits_pos {I : Type*} (M : CoxeterMatrix I) :
    ∀ (d : ℕ) (w : M.Group) (i : I),
      M.toCoxeterSystem.length w = d →
      ¬ M.toCoxeterSystem.IsRightDescent w i →
      ∀ k : I, 0 ≤ geomRep M w (simpleRoot i) k := by
  set cs := M.toCoxeterSystem
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w i hdw hni k
    by_cases hw1 : w = 1
    · subst hw1
      rw [geomRep_one]
      by_cases hik : i = k <;> simp [simpleRoot_eq_single, hik]
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨w', r, hlt, hni', hnj', hrM, hweq⟩ := exists_dihedral_bottom M w i j hij hni hj
      obtain ⟨a, b, ha, hb, hcomb⟩ := dihedral_alt_nonneg M i j hij r hrM
      rw [hweq, geomRep_mul, hcomb, map_add, map_smul, map_smul]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      change cs.length w = d at hdw
      change cs.length w' < cs.length w at hlt
      have hi' := ih (cs.length w') (by omega) w' i rfl hni' k
      have hj' := ih (cs.length w') (by omega) w' j rfl hnj' k
      nlinarith

private theorem tits_neg {I : Type*} (M : CoxeterMatrix I) (w : M.Group) (i : I)
    (hi : M.toCoxeterSystem.IsRightDescent w i) (k : I) :
    geomRep M w (simpleRoot i) k ≤ 0 := by
  set cs := M.toCoxeterSystem
  have hnd : ¬ cs.IsRightDescent (w * cs.simple i) i := by
    rw [CoxeterSystem.IsRightDescent, cs.simple_mul_simple_cancel_right]
    exact not_lt.mpr (le_of_lt hi)
  have hpos := tits_pos M (cs.length (w * cs.simple i)) (w * cs.simple i) i rfl hnd k
  have heq : geomRep M w (simpleRoot i) = -geomRep M (w * cs.simple i) (simpleRoot i) := by
    have h1 : w = (w * cs.simple i) * cs.simple i := (cs.simple_mul_simple_cancel_right i).symm
    conv_lhs => rw [h1, geomRep_mul, geomRep_simple, reflect_simpleRoot_self, map_neg]
  rw [heq, Finsupp.neg_apply]
  linarith

private theorem root_sign {I : Type*} (M : CoxeterMatrix I) (w : M.Group) (i : I) :
    (∀ k, 0 ≤ geomRep M w (simpleRoot i) k) ∨ (∀ k, geomRep M w (simpleRoot i) k ≤ 0) := by
  by_cases h : M.toCoxeterSystem.IsRightDescent w i
  · exact Or.inr (tits_neg M w i h)
  · exact Or.inl (tits_pos M _ w i rfl h)

private theorem geomRep_conj_simple {I : Type*} (M : CoxeterMatrix I) (w : M.Group) (i : I)
    (v : RootSpace I) :
    geomRep M (w * M.toCoxeterSystem.simple i * w⁻¹) v =
      v - (ip M v (geomRep M w (simpleRoot i))) • geomRep M w (simpleRoot i) := by
  rw [geomRep_mul, geomRep_mul, geomRep_simple, reflect_eq_ip, map_sub, map_smul,
    ← geomRep_mul, mul_inv_cancel, geomRep_one]
  have hip : ip M (geomRep M w⁻¹ v) (simpleRoot i) = ip M v (geomRep M w (simpleRoot i)) := by
    have h := geomRep_ip M w (geomRep M w⁻¹ v) (simpleRoot i)
    rw [← geomRep_mul, mul_inv_cancel, geomRep_one] at h
    exact h.symm
  rw [hip]

private theorem H2_proof : OMA.R_arxiv_2502_05875_R1_H2_R2.H2 := by
  intro I M J
  set cs := M.toCoxeterSystem
  suffices hmain : ∀ (d : ℕ) (w : M.Group) (i : I),
      cs.length (w * cs.simple i * w⁻¹) = d →
      (∀ k, 0 ≤ geomRep M w (simpleRoot i) k) →
      (∀ k ∉ J, geomRep M w (simpleRoot i) k = 0) →
      ∃ (i₀ : I) (u : List I), i₀ ∈ J ∧ (∀ j ∈ u, j ∈ J) ∧
        u.foldl (reflect M) (simpleRoot i₀) = geomRep M w (simpleRoot i) by
    intro x hx hsupp
    obtain ⟨hnonneg, i, u, hu⟩ := hx
    rw [foldl_reflect_eq_geomRep] at hu
    subst hu
    exact hmain _ (cs.wordProd u.reverse) i rfl hnonneg hsupp
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w i hlen hnn hsupp
    set x : RootSpace I := geomRep M w (simpleRoot i)
    have hip_xx : ip M x x = 2 := by
      dsimp only [x]
      rw [geomRep_ip, ip_simpleRoot_self]
    have hsum_ip : ip M x x = ∑ j ∈ J, x j * ip M x (simpleRoot j) := by
      have hsub : x.support ⊆ J := by
        intro k hk
        by_contra hnot
        exact Finsupp.mem_support_iff.mp hk (hsupp k hnot)
      have hx_sum : x = ∑ j ∈ J, (x j) • simpleRoot j := by
        ext k
        rw [Finset.sum_apply']
        by_cases hk : k ∈ J
        · rw [Finset.sum_eq_single k]
          · simp [simpleRoot_eq_single]
          · intro b _ hbk
            simp [simpleRoot_eq_single, hbk]
          · intro hnk; exact absurd hk hnk
        · rw [hsupp k hk]
          symm
          apply Finset.sum_eq_zero
          intro b hb
          have hbk : b ≠ k := fun h => hk (h ▸ hb)
          simp [simpleRoot_eq_single, hbk]
      have hlin : ∀ (S : Finset I),
          ip M x (∑ j ∈ S, (x j) • simpleRoot j) = ∑ j ∈ S, x j * ip M x (simpleRoot j) := by
        intro S
        classical
        induction S using Finset.induction with
        | empty => simp [ip]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ip_add_right, ip_smul_right, ihs]
      nth_rw 2 [hx_sum]
      exact hlin J
    have hex_j : ∃ j ∈ J, 0 < x j ∧ 0 < ip M x (simpleRoot j) := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ j ∈ J, x j * ip M x (simpleRoot j) ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        by_cases hxj : 0 < x j
        · exact mul_nonpos_of_nonneg_of_nonpos hxj.le (hall j hj hxj)
        · have hxj0 : x j = 0 := le_antisymm (not_lt.mp hxj) (hnn j)
          rw [hxj0, zero_mul]
      linarith
    obtain ⟨j, hjJ, hxj_pos, hip_pos⟩ := hex_j
    by_cases hxeq : x = simpleRoot j
    · exact ⟨j, [], hjJ, by simp, hxeq.symm⟩
    · have hex_k0 : ∃ k₀ : I, k₀ ≠ j ∧ 0 < x k₀ := by
        by_contra hall
        push Not at hall
        have hzero : ∀ k, k ≠ j → x k = 0 := fun k hk =>
          le_antisymm (hall k hk) (hnn k)
        have hxs : x = (x j) • simpleRoot j := by
          ext k
          by_cases hk : k = j
          · subst hk; simp [simpleRoot_eq_single]
          · simp [simpleRoot_eq_single, hk, hzero k hk]
        have hsq : 2 = 2 * (x j) ^ 2 := by
          have h1 := hip_xx
          rw [hxs, ip_smul_left, ip_smul_right, ip_simpleRoot_self] at h1
          linarith
        have hxj1 : x j = 1 := by nlinarith
        apply hxeq
        rw [hxs, hxj1, one_smul]
      obtain ⟨k₀, hk0_ne, hxk0_pos⟩ := hex_k0
      set w' : M.Group := cs.simple j * w
      set x' : RootSpace I := geomRep M w' (simpleRoot i)
      have hx'_eq : x' = reflect M x j := by
        dsimp only [x', w', x]
        rw [geomRep_mul, geomRep_simple]
      have hx'_k0 : x' k₀ = x k₀ := by
        rw [hx'_eq, reflect_eq_ip]
        simp [simpleRoot_eq_single, hk0_ne]
      have hx'_nn : ∀ k, 0 ≤ x' k := by
        rcases root_sign M w' i with hpos | hneg
        · exact hpos
        · exfalso
          have := hneg k₀
          linarith
      have hx'_supp : ∀ k ∉ J, x' k = 0 := by
        intro k hk
        have hkj : k ≠ j := fun h => hk (h ▸ hjJ)
        rw [hx'_eq, reflect_eq_ip]
        simp [simpleRoot_eq_single, hkj, hsupp k hk]
      set t : M.Group := w * cs.simple i * w⁻¹
      set t' : M.Group := w' * cs.simple i * w'⁻¹
      have ht_inv : t⁻¹ = t := by
        dsimp only [t]; group; simp [cs.inv_simple]
      have ht'_eq : t' = cs.simple j * t * cs.simple j := by
        dsimp only [t', t, w']
        simp [mul_assoc, cs.inv_simple]
      have ht_desc : cs.IsRightDescent t j := by
        by_contra hnd
        have hpos := tits_pos M (cs.length t) t j rfl hnd k₀
        have hval : geomRep M t (simpleRoot j) k₀ = -(ip M x (simpleRoot j)) * x k₀ := by
          dsimp only [t]
          rw [geomRep_conj_simple]
          simp [simpleRoot_eq_single, hk0_ne, ip_symm, x]
        rw [hval] at hpos
        nlinarith
      set u : M.Group := t * cs.simple j
      have hu_len : cs.length u < cs.length t := ht_desc
      have hu_inv : u⁻¹ = cs.simple j * t := by
        dsimp only [u]
        rw [mul_inv_rev, ht_inv, cs.inv_simple]
      have hu_desc : cs.IsRightDescent u⁻¹ j := by
        by_contra hnd
        have hpos := tits_pos M (cs.length u⁻¹) u⁻¹ j rfl hnd k₀
        have hvec : geomRep M u⁻¹ (simpleRoot j) =
            -simpleRoot j - (ip M x (simpleRoot j)) • x' := by
          rw [hu_inv, geomRep_mul, geomRep_simple]
          have h1 : geomRep M t (simpleRoot j) = simpleRoot j - (ip M x (simpleRoot j)) • x := by
            dsimp only [t]; rw [geomRep_conj_simple, ip_symm]
          rw [h1, reflect_eq_ip, ip_sub_left, ip_smul_left, ip_simpleRoot_self,
            hx'_eq, reflect_eq_ip M x j]
          ext k
          simp [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul]
          ring
        rw [hvec] at hpos
        simp only [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          hx'_k0] at hpos
        have hsr0 : (simpleRoot j) k₀ = 0 := by simp [simpleRoot_eq_single, hk0_ne]
        rw [hsr0] at hpos
        nlinarith
      have ht'_lt : cs.length t' < cs.length t := by
        have h1 : cs.length t' = cs.length (u⁻¹ * cs.simple j) := by
          rw [ht'_eq, hu_inv]
        have h2 : cs.length (u⁻¹ * cs.simple j) < cs.length u⁻¹ := hu_desc
        rw [cs.length_inv] at h2
        omega
      obtain ⟨i₀, lst, hi₀J, hlstJ, hlst_eq⟩ := ih (cs.length t') (by omega) w' i rfl hx'_nn hx'_supp
      refine ⟨i₀, lst ++ [j], hi₀J, ?_, ?_⟩
      · intro a ha
        rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hlstJ a ha
        · exact hjJ
      · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hlst_eq]
        change reflect M x' j = x
        rw [hx'_eq, reflect_involutive]

end OMA.P_arxiv_2502_05875_R1_H2_R2_H2

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2.H2 :=
  OMA.P_arxiv_2502_05875_R1_H2_R2_H2.H2_proof
