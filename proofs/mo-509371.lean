import OMAStatements.S_mo_509371
open OMA.S_mo_509371
namespace OMA.Mo509371

open Polynomial Polynomial.Chebyshev

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

abbrev V (B : Type) := (B → ℝ) × (B → ℝ)

section
variable [Fintype B] [DecidableEq B]

noncomputable def root (i : B) : V B := (Pi.single i 1, 0)

noncomputable def coeff (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if M i j = 0 then 2 else 2 * Real.cos (Real.pi / (M i j : ℝ))

lemma coeff_symm (M : CoxeterMatrix B) (i j : B) :
    coeff M i j = coeff M j i := by
  unfold coeff
  rw [show M i j = M j i from M.symmetric i j]

noncomputable def form (M : CoxeterMatrix B) (i : B) : Module.Dual ℝ (V B) where
  toFun v := v.2 i - ∑ j, coeff M i j * v.1 j
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' a v := by
    change a * v.2 i - (∑ j, coeff M i j * (a * v.1 j)) =
      a * (v.2 i - ∑ j, coeff M i j * v.1 j)
    rw [mul_sub, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

@[simp] lemma form_root (M : CoxeterMatrix B) (i j : B) :
    form M i (root j) = -coeff M i j := by
  change 0 - (∑ k, coeff M i k * (Pi.single j (1 : ℝ) : B → ℝ) k) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [Pi.single_eq_of_ne h]
  · simp

lemma form_self (M : CoxeterMatrix B) (i : B) : form M i (root i) = 2 := by
  rw [form_root]
  simp [coeff, show M i i = 1 from M.diagonal i]

noncomputable def gen (M : CoxeterMatrix B) (i : B) : V B ≃ₗ[ℝ] V B :=
  Module.reflection (form_self M i)

lemma gen_apply (M : CoxeterMatrix B) (i : B) (v : V B) :
    gen M i v = v - form M i v • root i := by
  rw [gen, Module.reflection_apply]

lemma gen_sq (M : CoxeterMatrix B) (i : B) : gen M i * gen M i = 1 := by
  apply LinearEquiv.ext
  intro v
  change (gen M i * gen M i) v = v
  simp only [LinearEquiv.mul_apply, gen_apply, map_sub,
    map_smul, form_self]
  module

lemma gen_relation (M : CoxeterMatrix B) (i j : B) :
    (gen M i * gen M j) ^ M i j = 1 := by
  by_cases hij : i = j
  · subst j
    rw [gen_sq, show M i i = 1 from M.diagonal i, one_pow]
  by_cases hz : M i j = 0
  · rw [hz, pow_zero]
  let m := M i j
  let θ := Real.pi / (m : ℝ)
  let q := coeff M i j
  have hm : 2 ≤ m := by have := M.off_diagonal i j hij; change m ≠ 1 at this
                        change m ≠ 0 at hz
                        omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have ht0 : 0 < θ := div_pos Real.pi_pos hm0
  have hmt : (m : ℝ) * θ = Real.pi := by dsimp [θ]; field_simp
  have hq : q = 2 * Real.cos θ := if_neg hz
  have fi : form M i (root j) = -q := form_root M i j
  have fj : form M j (root i) = -q := by rw [form_root, ← coeff_symm M i j]
  by_cases h2 : m = 2
  · have hq0 : q = 0 := by simp [hq, θ, h2, Real.cos_pi_div_two]
    have hc : gen M i * gen M j = gen M j * gen M i := by
      apply LinearEquiv.ext
      intro v
      simp only [LinearEquiv.mul_apply, gen_apply, map_sub, map_smul, fi, fj, hq0,
        neg_zero, zero_smul, sub_zero]
      abel
    change (gen M i * gen M j) ^ m = 1
    rw [h2, pow_two, mul_assoc, ← mul_assoc (gen M j), ← hc, mul_assoc (gen M i),
      gen_sq, mul_one, gen_sq]
  have hm2 : (2 : ℝ) < m := by exact_mod_cast (show 2 < m by omega)
  have htπ : 2 * θ < Real.pi := by nlinarith
  have hs : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) htπ
  have hdet : 4 - q * q ≠ 0 := by
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith))
    rw [hq]
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hsin]
  have htrace : 2 * Real.cos (2 * θ) = q * q - 2 := by
    rw [hq, Real.cos_two_mul]
    ring
  have hs0 : (S ℝ ((m : ℤ) - 1)).eval (2 * Real.cos (2 * θ)) = 0 := by
    have h := S_two_mul_real_cos (2 * θ) ((m : ℤ) - 1)
    push_cast at h
    rw [sub_add_cancel, show (m : ℝ) * (2 * θ) = 2 * Real.pi by nlinarith,
      Real.sin_two_pi] at h
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt hs)
  have hs1 : (S ℝ (m : ℤ)).eval (2 * Real.cos (2 * θ)) = 1 := by
    have h := S_two_mul_real_cos (2 * θ) (m : ℤ)
    push_cast at h
    rw [show ((m : ℝ) + 1) * (2 * θ) = 2 * θ + 2 * Real.pi by nlinarith,
      Real.sin_add_two_pi] at h
    exact (mul_left_inj' (ne_of_gt hs)).mp (h.trans (one_mul _).symm)
  let g := gen M i * gen M j
  have hi : (g ^ m) (root i) = root i := by
    have ht : 2 * Real.cos (2 * θ) = form M i (root j) * form M j (root i) - 2 := by
      rw [fi, fj, htrace]; ring
    change ((Module.reflection (form_self M i) * Module.reflection (form_self M j)) ^ m)
      (root i) = root i
    rw [Module.reflection_mul_reflection_pow_apply_self (form_self M i) (form_self M j)
      m _ ht, hs0, hs1]
    simp
  have hj : (g ^ m) (root j) = root j := by
    have ht : 2 * Real.cos (2 * θ) = form M j (root i) * form M i (root j) - 2 := by
      rw [fi, fj, htrace]; ring
    have h : ((gen M j * gen M i) ^ m) (root j) = root j := by
      change ((Module.reflection (form_self M j) * Module.reflection (form_self M i)) ^ m)
        (root j) = root j
      rw [Module.reflection_mul_reflection_pow_apply_self (form_self M j) (form_self M i)
        m _ ht, hs0, hs1]
      simp
    have hinv (k : B) : (gen M k)⁻¹ = gen M k := by
      calc
        (gen M k)⁻¹ = (gen M k)⁻¹ * (gen M k * gen M k) := by rw [gen_sq, mul_one]
        _ = gen M k := by group
    have h' : g⁻¹ ^ m = (g ^ m)⁻¹ := inv_pow g m
    rw [show g⁻¹ = gen M j * gen M i by simp [g, mul_inv_rev, hinv]] at h'
    rw [h'] at h
    have hh := congrArg (g ^ m) h
    simpa [← LinearEquiv.mul_apply] using hh.symm
  apply LinearEquiv.ext
  intro v
  let a := (2 * form M i v + q * form M j v) / (4 - q * q)
  let b := (q * form M i v + 2 * form M j v) / (4 - q * q)
  let u := v - (a • root i + b • root j)
  have hui : form M i u = 0 := by
    simp only [u, map_sub, map_add, map_smul, form_self, fi, smul_eq_mul]
    rw [sub_eq_zero]
    dsimp only [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    symm
    apply (div_eq_iff hdet).mpr
    ring
  have huj : form M j u = 0 := by
    simp only [u, map_sub, map_add, map_smul, form_self, fj, smul_eq_mul]
    rw [sub_eq_zero]
    dsimp only [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    symm
    apply (div_eq_iff hdet).mpr
    ring
  have hg : g u = u := by simp [g, LinearEquiv.mul_apply, gen_apply, huj, hui]
  have hfix (n : ℕ) : (g ^ n) u = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', LinearEquiv.mul_apply, ih, hg]
  have hv : u + (a • root i + b • root j) = v := by simp [u]
  change (g ^ m) v = v
  rw [← hv, map_add, map_add, map_smul, map_smul, hi, hj, hfix]

noncomputable def rep (cs : CoxeterSystem M W) : W →* V B ≃ₗ[ℝ] V B :=
  cs.lift ⟨gen M, gen_relation M⟩

@[simp] lemma rep_simple (cs : CoxeterSystem M W) (i : B) :
    rep cs (cs.simple i) = gen M i :=
  cs.lift_apply_simple _ _

end
end OMA.Mo509371

namespace OMA.Mo509371

open Polynomial Polynomial.Chebyshev CoxeterSystem

variable {B W : Type} [Group W] {M : CoxeterMatrix B}
  [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)

lemma alt_image (i j : B) (hij : i ≠ j) (n : ℕ) :
    rep cs (cs.wordProd (alternatingWord i j n)) (root i) =
      let a := (S ℝ (n : ℤ)).eval (coeff M i j)
      let b := (S ℝ ((n : ℤ) - 1)).eval (coeff M i j)
      if Even n then a • root i + b • root j else a • root j + b • root i := by
  induction n with
  | zero => simp [alternatingWord]
  | succ n ih =>
    let q := coeff M i j
    have hh : (S ℝ (↑(n + 1) : ℤ)).eval q =
        q * (S ℝ (n : ℤ)).eval q - (S ℝ ((n : ℤ) - 1)).eval q := by
      rw [Nat.cast_add, Nat.cast_one, S_add_one]
      simp
    rw [alternatingWord_succ', cs.wordProd_cons, map_mul, LinearEquiv.mul_apply,
      rep_simple, ih]
    by_cases hn : Even n
    · have hnn : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp only [hn, hnn, if_true, if_false, map_add, map_smul]
      rw [hh]
      rw [show (↑(n + 1) : ℤ) - 1 = n by omega]
      simp only [gen_apply, form_self, form_root, ← coeff_symm M i j]
      module
    · have hnn : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp only [hn, hnn, if_true, if_false, map_add, map_smul]
      rw [hh]
      rw [show (↑(n + 1) : ℤ) - 1 = n by omega]
      simp only [gen_apply, form_self, form_root]
      module

lemma coeff_nonneg (i j : B) (hij : i ≠ j) (n : ℤ)
    (hn : -1 ≤ n) (hm : M i j = 0 ∨ n + 1 ≤ (M i j : ℤ)) :
    0 ≤ (S ℝ n).eval (coeff M i j) := by
  by_cases hz : M i j = 0
  · rw [coeff, if_pos hz, S_eval_two]
    have hn' : (-1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm' : (n : ℝ) + 1 ≤ (M i j : ℝ) := by
    exact_mod_cast hm.resolve_left hz
  have h2 : (2 : ℝ) ≤ M i j := by
    have := M.off_diagonal i j hij
    change M i j ≠ 1 at this
    exact_mod_cast (show 2 ≤ M i j by omega)
  let θ := Real.pi / (M i j : ℝ)
  have ht0 : 0 < θ := by dsimp [θ]; positivity
  have ht : (M i j : ℝ) * θ = Real.pi := by dsimp [θ]; field_simp
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi ht0 (by nlinarith)
  rw [coeff, if_neg hz]
  change 0 ≤ (S ℝ n).eval (2 * Real.cos θ)
  have he := S_two_mul_real_cos θ n
  have hn' : (-1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ Real.sin (((n : ℝ) + 1) * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) ht0.le)
      (by rw [← ht]; exact mul_le_mul_of_nonneg_right hm' ht0.le)
  exact nonneg_of_mul_nonneg_left (he ▸ hu) hs

lemma alt_positive (i j : B) (hij : i ≠ j) (n : ℕ)
    (hn : M i j = 0 ∨ n < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      rep cs (cs.wordProd (alternatingWord i j n)) (root i) =
        a • root i + b • root j := by
  have ha := coeff_nonneg (M := M) i j hij (n : ℤ) (by omega)
    (hn.imp_right (by intro h; omega))
  have hb := coeff_nonneg (M := M) i j hij ((n : ℤ) - 1) (by omega)
    (hn.imp_right (by intro h; omega))
  rw [alt_image cs i j hij n]
  split
  · exact ⟨_, _, ha, hb, rfl⟩
  · exact ⟨_, _, hb, ha, add_comm _ _⟩

lemma asc_positive (w : W) (i : B) (hi : ¬ cs.IsRightDescent w i) :
    ∀ k, 0 ≤ (rep cs w (root i)).1 k := by
  classical
  suffices hh : ∀ l : ℕ, ∀ w : W, cs.length w = l → ∀ i,
      ¬ cs.IsRightDescent w i → ∀ k, 0 ≤ (rep cs w (root i)).1 k by
    exact hh _ w rfl i hi
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro w hw i hi
    by_cases h1 : w = 1
    · subst w
      intro k
      simp only [map_one]
      change 0 ≤ (Pi.single i (1 : ℝ) : B → ℝ) k
      by_cases hik : k = i
      · subst k; simp
      · simp [Pi.single_eq_of_ne hik]
    obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one h1
    have hij : i ≠ j := by rintro rfl; exact hi hj
    let A := fun n => cs.wordProd (alternatingWord i j n)
    have haux : ∀ d : ℕ, ∀ u : W, cs.length u = d → ∀ n : ℕ,
        0 < n → u * A n = w → d + n = l →
        ∀ k, 0 ≤ (rep cs w (root i)).1 k := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d jd =>
        intro u hu n hnp huw hdn k
        have hred : cs.IsReduced (alternatingWord j i (n + 1)) := by
          have hlen := cs.length_mul_le u (A n * cs.simple i)
          rw [← mul_assoc, huw, cs.not_isRightDescent_iff.mp hi, hu] at hlen
          have hp : cs.wordProd (alternatingWord j i (n + 1)) =
              A n * cs.simple i := by
            rw [alternatingWord_succ, cs.wordProd_concat]
          have hb := cs.length_wordProd_le (alternatingWord j i (n + 1))
          rw [hp, length_alternatingWord] at hb
          change _ = _
          rw [hp, length_alternatingWord]
          omega
        have hn : M i j = 0 ∨ n < M i j := by
          by_cases hz : M i j = 0
          · exact Or.inl hz
          · right
            have he : M j i = M i j := M.symmetric j i
            by_contra! h
            exact cs.not_isReduced_alternatingWord j i (he ▸ hz) (by omega) hred
        have strip (s : B) (hs : cs.IsRightDescent u s) (he : A (n+1) = cs.simple s * A n) :
            0 ≤ (rep cs w (root i)).1 k := by
          let v := u * cs.simple s
          have hv : cs.length v + 1 = d := by
            rw [← hu]
            exact cs.isRightDescent_iff.mp hs
          apply jd (cs.length v) (by omega) v rfl (n+1) (by omega)
          · rw [he, ← mul_assoc, cs.simple_mul_simple_cancel_right, huw]
          · omega
        have block (s : B) (he : A n = cs.simple s * A (n-1)) :
            ¬ cs.IsRightDescent u s := by
          intro hs
          have hv := cs.isRightDescent_iff.mp hs
          have hh := cs.length_mul_le (u * cs.simple s) (A (n-1))
          have hb := cs.length_wordProd_le (alternatingWord i j (n-1))
          rw [length_alternatingWord] at hb
          change cs.length (A (n-1)) ≤ n-1 at hb
          rw [mul_assoc, ← he, huw, hw] at hh
          omega
        have hds : ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∨
            0 ≤ (rep cs w (root i)).1 k := by
          have hnext : A (n+1) = cs.simple (if Even n then j else i) * A n := by
            simp only [A, alternatingWord_succ', cs.wordProd_cons]
          have hprev : A n = cs.simple (if Even (n-1) then j else i) * A (n-1) := by
            conv_lhs => rw [show n = n-1+1 by omega]
            simp only [A, alternatingWord_succ', cs.wordProd_cons]
          have hep : Even (n - 1) ↔ ¬ Even n := by
            rw [show n = n-1+1 by omega] at *
            simp [Nat.even_add_one]
          by_cases h : Even n
          · have hh : ¬ Even (n-1) := by simp [hep, h]
            have hbi := block i (by simpa [hh] using hprev)
            by_cases hd : cs.IsRightDescent u j
            · exact Or.inr (strip j hd (by simpa [h] using hnext))
            · exact Or.inl ⟨hbi, hd⟩
          · have hh : Even (n-1) := hep.mpr h
            have hbj := block j (by simpa [hh] using hprev)
            by_cases hd : cs.IsRightDescent u i
            · exact Or.inr (strip i hd (by simpa [h] using hnext))
            · exact Or.inl ⟨hd, hbj⟩
        rcases hds with ⟨hdi, hdj⟩ | hdone
        · obtain ⟨a, b, ha, hb, he⟩ := alt_positive cs i j hij n hn
          have hap := ih d (by omega) u hu i hdi k
          have hbp := ih d (by omega) u hu j hdj k
          rw [← huw, map_mul, LinearEquiv.mul_apply, he, map_add, map_smul, map_smul]
          exact add_nonneg (mul_nonneg ha hap) (mul_nonneg hb hbp)
        · exact hdone
    have hj' := cs.isRightDescent_iff.mp hj
    apply haux (cs.length (w * cs.simple j)) (w * cs.simple j) rfl 1 (by omega)
    · have hA : A 1 = cs.simple j := by simp [A, alternatingWord]
      rw [hA, cs.simple_mul_simple_cancel_right]
    · omega

lemma rep_injective : Function.Injective (rep cs) := by
  apply (injective_iff_map_eq_one (rep cs)).mpr
  intro w hw
  by_contra h
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one h
  have hn := (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hp := asc_positive cs (w * cs.simple i) i hn i
  rw [map_mul, hw, one_mul, rep_simple, gen_apply, form_self] at hp
  have hr : (root i : V B).1 i = 1 := by simp [root]
  change 0 ≤ (root i : V B).1 i - 2 * (root i : V B).1 i at hp
  linarith

end OMA.Mo509371

namespace OMA.Mo509371

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma fac (w : W) : ∃ l : List W, l.length = reflLength cs w ∧
    (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w := by
  unfold reflLength
  let S : Set ℕ := {k | ∃ l : List W, l.length = k ∧
    (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}
  change sInf S ∈ S
  apply Nat.sInf_mem
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  refine ⟨(l.map cs.simple).length, l.map cs.simple, rfl, ?_, rfl⟩
  intro t ht
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
  exact cs.isReflection_simple i

lemma len_le (l : List W) (hl : ∀ t ∈ l, cs.IsReflection t) :
    reflLength cs l.prod ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, hl, rfl⟩

lemma len_mul (u v : W) : reflLength cs (u * v) ≤ reflLength cs u + reflLength cs v := by
  obtain ⟨l, hln, hl, hp⟩ := fac cs u
  obtain ⟨m, hmn, hm, hq⟩ := fac cs v
  have h := len_le cs (l ++ m) (by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hl t ht
    · exact hm t ht)
  simpa only [List.prod_append, List.length_append, hp, hq, hln, hmn] using h

lemma factor_mem (l : List W) (hl : ∀ t ∈ l, cs.IsReflection t)
    (hmin : l.length = reflLength cs l.prod) (t : W) (ht : t ∈ l) :
    t ∈ P cs l.prod := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem ht
  apply Subgroup.subset_closure
  have ht' := hl t (by simp)
  have he : t⁻¹ * (a ++ t :: b).prod =
      ((a.map (fun v => t⁻¹ * v * t)) ++ b).prod := by
    have hm (r : List W) :
        (r.map (fun v => t⁻¹ * v * t)).prod = t⁻¹ * r.prod * t := by
      induction r with
      | nil => simp
      | cons u r ih => simp only [List.map_cons, List.prod_cons, ih]; group
    simp only [List.prod_append, List.prod_cons, hm]
    group
  have ha := len_le cs ((a.map (fun v => t⁻¹ * v * t)) ++ b) (by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hh := (hl u (List.mem_append_left _ hu)).conj t⁻¹
      simpa only [inv_inv] using hh
    · exact hl v (by simp [hv]))
  have hb := len_le cs [t] (by simpa using ht')
  have hc := len_mul cs t (t⁻¹ * (a ++ t :: b).prod)
  simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons,
    List.length_nil] at hb
  simp only [mul_inv_cancel_left] at hc
  rw [← he, List.length_append, List.length_map] at ha
  refine ⟨ht', ?_⟩
  unfold absLE
  simp only [List.length_append, List.length_cons] at hmin
  omega

lemma self_mem (w : W) : w ∈ P cs w := by
  obtain ⟨l, hln, hl, rfl⟩ := fac cs w
  exact Subgroup.list_prod_mem _ (factor_mem cs l hl hln)

end OMA.Mo509371

namespace OMA.Mo509371

variable {B W K E : Type} [Group W] {M : CoxeterMatrix B}
  [Field K] [AddCommGroup E] [Module K E]

def delta (ρ : W →* E ≃ₗ[K] E) (w : W) : E →ₗ[K] E :=
  (ρ w).toLinearMap - LinearMap.id

@[simp] lemma delta_apply (ρ : W →* E ≃ₗ[K] E) (w : W) (v : E) :
    delta ρ w v = ρ w v - v := rfl

variable (ρ : W →* E ≃ₗ[K] E)

lemma delta_mul (u w : W) (v : E) :
    delta ρ (u * w) v = delta ρ u (ρ w v) + delta ρ w v := by
  simp only [delta_apply, map_mul, LinearEquiv.mul_apply]
  abel

lemma range_mul (u w : W) :
    LinearMap.range (delta ρ (u * w)) ≤
      LinearMap.range (delta ρ u) ⊔ LinearMap.range (delta ρ w) := by
  rintro _ ⟨v, rfl⟩
  rw [delta_mul]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

lemma range_conj (u t : W) :
    LinearMap.range (delta ρ (u * t * u⁻¹)) ≤
      (LinearMap.range (delta ρ t)).map (ρ u).toLinearMap := by
  rintro _ ⟨v, rfl⟩
  refine ⟨delta ρ t (ρ u⁻¹ v), ⟨_, rfl⟩, ?_⟩
  change ρ u (ρ t (ρ u⁻¹ v) - ρ u⁻¹ v) = ρ (u * t * u⁻¹) v - v
  simp only [map_sub, map_mul, LinearEquiv.mul_apply]
  have h : ρ u (ρ u⁻¹ v) = v := by
    simp
  rw [h]

variable [FiniteDimensional K E]

lemma rank_mul (u w : W) :
    Module.finrank K (LinearMap.range (delta ρ (u * w))) ≤
      Module.finrank K (LinearMap.range (delta ρ u)) +
      Module.finrank K (LinearMap.range (delta ρ w)) := by
  have h := Submodule.finrank_mono (range_mul ρ u w)
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (delta ρ u)) (LinearMap.range (delta ρ w))
  omega

variable (cs : CoxeterSystem M W)

lemma rank_bound
    (hR : ∀ t, cs.IsReflection t → Module.finrank K (LinearMap.range (delta ρ t)) ≤ 1) (w : W) :
    Module.finrank K (LinearMap.range (delta ρ w)) ≤ reflLength cs w := by
  obtain ⟨l, hln, hl, rfl⟩ := fac cs w
  rw [← hln]
  clear hln
  induction l with
  | nil =>
    rw [List.prod_nil, List.length_nil, show delta ρ 1 = 0 by ext v; simp]
    simp
  | cons a l ih =>
    have h := rank_mul ρ a l.prod
    have ha := hR a (hl a (by simp))
    have hb := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    change Module.finrank K (LinearMap.range (delta ρ (a * l.prod))) ≤ l.length + 1
    omega

lemma tight_split
    (hR : ∀ t, cs.IsReflection t → Module.finrank K (LinearMap.range (delta ρ t)) ≤ 1) (u w : W)
    (h : reflLength cs u + reflLength cs w =
      Module.finrank K (LinearMap.range (delta ρ (u * w)))) :
    Disjoint (LinearMap.range (delta ρ u)) (LinearMap.range (delta ρ w)) ∧
    LinearMap.range (delta ρ (u * w)) =
      LinearMap.range (delta ρ u) ⊔ LinearMap.range (delta ρ w) ∧
    Module.finrank K (LinearMap.range (delta ρ u)) = reflLength cs u ∧
    Module.finrank K (LinearMap.range (delta ρ w)) = reflLength cs w := by
  have hu := rank_bound ρ cs hR u
  have hw := rank_bound ρ cs hR w
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (delta ρ u)) (LinearMap.range (delta ρ w))
  have hs := Submodule.finrank_mono (range_mul ρ u w)
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [disjoint_iff_inf_le]
    have hz : Module.finrank K ↥(LinearMap.range (delta ρ u) ⊓
        LinearMap.range (delta ρ w)) = 0 := by omega
    exact le_of_eq (Submodule.finrank_eq_zero.mp hz)
  · exact Submodule.eq_of_le_of_finrank_le (range_mul ρ u w) (by omega)

lemma split_fixed (u z : W)
    (hd : Disjoint (LinearMap.range (delta ρ u)) (LinearMap.range (delta ρ z)))
    (v : E) (hv : delta ρ (u * z) v ∈ LinearMap.range (delta ρ u)) :
    ρ z v = v := by
  have hh := delta_mul ρ u z v
  have hm : delta ρ z v ∈ LinearMap.range (delta ρ u) := by
    rw [hh] at hv
    have hu : delta ρ u (ρ z v) ∈ LinearMap.range (delta ρ u) := ⟨_, rfl⟩
    convert Submodule.sub_mem _ hv hu using 1 <;> abel
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hd) _ hm ⟨_, rfl⟩)

lemma subgroup_bounds
    (hR : ∀ t, cs.IsReflection t → Module.finrank K (LinearMap.range (delta ρ t)) ≤ 1) (x : W)
    (hx : Module.finrank K (LinearMap.range (delta ρ x)) = reflLength cs x)
    {w : W} (hw : w ∈ P cs x) :
    LinearMap.range (delta ρ w) ≤ LinearMap.range (delta ρ x) ∧
    (∀ v, ρ x v = v → ρ w v = v) := by
  apply Subgroup.closure_induction (p := fun g _ =>
    LinearMap.range (delta ρ g) ≤ LinearMap.range (delta ρ x) ∧
    (∀ v, ρ x v = v → ρ g v = v)) _ _ _ _ hw
  · intro t ht
    obtain ⟨_, hab⟩ := ht
    change reflLength cs t + reflLength cs (t⁻¹ * x) = reflLength cs x at hab
    let z := t⁻¹ * x
    have hp : t * z = x := by simp [z]
    have hs := tight_split ρ cs hR t z (by rwa [hp, hx])
    refine ⟨?_, ?_⟩
    · rw [← hp, hs.2.1]
      exact le_sup_left
    · intro v hv
      have hz := split_fixed ρ t z hs.1 v (by rw [hp, delta_apply, hv, sub_self]; exact zero_mem _)
      rwa [← hp, map_mul, LinearEquiv.mul_apply, hz] at hv
  · rw [show delta ρ 1 = 0 by ext v; simp]
    simp
  · intro a b _ _ ha hb
    refine ⟨(range_mul ρ a b).trans (sup_le ha.1 hb.1), ?_⟩
    intro v hv
    rw [map_mul, LinearEquiv.mul_apply, hb.2 v hv, ha.2 v hv]
  · intro g _ hg
    constructor
    · rintro _ ⟨v, rfl⟩
      have hh := delta_mul ρ g g⁻¹ v
      rw [mul_inv_cancel] at hh
      have he : delta ρ g⁻¹ v = -(delta ρ g (ρ g⁻¹ v)) :=
        eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hh.symm)
      rw [he]
      exact Submodule.neg_mem _ (hg.1 ⟨_, rfl⟩)
    · intro v hv
      have hh := congrArg (ρ g⁻¹) (hg.2 v hv)
      simpa [← LinearEquiv.mul_apply, ← map_mul] using hh.symm

lemma injOn_of_rep
    (hR : ∀ t, cs.IsReflection t → Module.finrank K (LinearMap.range (delta ρ t)) ≤ 1) (c : W)
    (hc : Module.finrank K (LinearMap.range (delta ρ c)) = reflLength cs c)
    (faithful : Function.Injective ρ) :
    Set.InjOn (P cs) (prefixes cs c) := by
  intro x hx y hy hp
  let z := x⁻¹ * c
  let w := y⁻¹ * c
  have hxz : x * z = c := by simp [z]
  have hyw : y * w = c := by simp [w]
  have hsx := tight_split ρ cs hR x z (by
    rw [hxz, hc]
    exact hx.2)
  have hsy := tight_split ρ cs hR y w (by
    rw [hyw, hc]
    exact hy.2)
  have hx' : x ∈ P cs y := hp ▸ self_mem cs x
  have hy' : y ∈ P cs x := hp.symm ▸ self_mem cs y
  have hxy := subgroup_bounds ρ cs hR y hsy.2.2.1 hx'
  have hyx := subgroup_bounds ρ cs hR x hsx.2.2.1 hy'
  apply faithful
  apply LinearEquiv.ext
  intro v
  have hr : delta ρ x v ∈ LinearMap.range (delta ρ c) := by
    rw [← hxz, hsx.2.1]
    exact Submodule.mem_sup_left ⟨v, rfl⟩
  obtain ⟨b, hb⟩ := hr
  have hbz := split_fixed ρ x z hsx.1 b (by rw [hxz, hb]; exact ⟨v, rfl⟩)
  have hbw := split_fixed ρ y w hsy.1 b (by rw [hyw, hb]; exact hxy.1 ⟨v, rfl⟩)
  have hbx : ρ x b = ρ c b := by rw [← hxz, map_mul, LinearEquiv.mul_apply, hbz]
  have hby : ρ y b = ρ c b := by rw [← hyw, map_mul, LinearEquiv.mul_apply, hbw]
  have he : delta ρ x b = delta ρ x v := by rw [delta_apply, hbx, ← delta_apply, hb]
  have hax : ρ x (v - b) = v - b := by
    apply sub_eq_zero.mp
    rw [← delta_apply, map_sub, he, sub_self]
  have hay := hyx.2 (v - b) hax
  have hv : v - b + b = v := sub_add_cancel v b
  conv_lhs => rw [← hv, map_add, hax, hbx]
  conv_rhs => rw [← hv, map_add, hay, hby]

end OMA.Mo509371
namespace OMA.Mo509371

variable {B W : Type} [Group W] {M : CoxeterMatrix B}
  [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)

lemma simple_rank (i : B) :
    Module.finrank ℝ (LinearMap.range (delta (rep cs) (cs.simple i))) ≤ 1 := by
  have hh : LinearMap.range (delta (rep cs) (cs.simple i)) ≤
      ℝ ∙ root i := by
    rintro _ ⟨v, rfl⟩
    rw [delta_apply, rep_simple, gen_apply, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h : (root i : V B) ≠ 0 := by
    intro hz
    have hh := congrArg (fun v : V B => v.1 i) hz
    simpa [root] using hh
  exact (Submodule.finrank_mono hh).trans (by rw [finrank_span_singleton h])

lemma reflection_rank (t : W) (ht : cs.IsReflection t) :
    Module.finrank ℝ (LinearMap.range (delta (rep cs) t)) ≤ 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  exact (Submodule.finrank_mono (range_conj (rep cs) u (cs.simple i))).trans
    ((Submodule.finrank_map_le _ _).trans (simple_rank cs i))

lemma root_off (i k : B) (h : k ≠ i) : (root i : V B).1 k = 0 :=
  Pi.single_eq_of_ne h _

lemma coord_fixed (l : List B) (k : B) (hk : k ∉ l) (v : V B) :
    (rep cs (cs.wordProd l) v).1 k = v.1 k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hki : k ≠ i := fun h => hk (by simp [h])
    have hkl : k ∉ l := fun h => hk (List.mem_cons_of_mem _ h)
    rw [cs.wordProd_cons, map_mul, LinearEquiv.mul_apply, rep_simple, gen_apply]
    change (rep cs (cs.wordProd l) v).1 k -
      form M i (rep cs (cs.wordProd l) v) * (root i : V B).1 k = v.1 k
    rw [root_off i k hki, mul_zero, sub_zero, ih hkl]

lemma word_fixed (l : List B) (hl : l.Nodup) (v : V B)
    (hv : rep cs (cs.wordProd l) v = v) :
    ∀ i ∈ l, form M i v = 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hn := List.nodup_cons.mp hl
    let u := rep cs (cs.wordProd l) v
    rw [cs.wordProd_cons, map_mul, LinearEquiv.mul_apply, rep_simple, gen_apply] at hv
    change u - form M j u • root j = v at hv
    have hh := congrArg (fun z : V B => z.1 j) hv
    change u.1 j - form M j u * (root j : V B).1 j = v.1 j at hh
    have hj : (root j : V B).1 j = 1 := by simp [root]
    have hcoord : u.1 j = v.1 j := coord_fixed cs l j hn.1 v
    rw [hcoord, hj, mul_one] at hh
    have hz : form M j u = 0 := by linarith
    have he : u = v := by simpa [hz] using hv
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · rwa [he] at hz
    · exact ih hn.2 he i hi

lemma coxeter_rank (l : List B) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    Module.finrank ℝ (LinearMap.range (delta (rep cs) (cs.wordProd l))) =
      reflLength cs (cs.wordProd l) := by
  let d := delta (rep cs) (cs.wordProd l)
  let f : (B → ℝ) →ₗ[ℝ] LinearMap.range d :=
    d.rangeRestrict.comp (LinearMap.inr ℝ (B → ℝ) (B → ℝ))
  have hf : Function.Injective f := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro a ha
    have hh := congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    change delta (rep cs) (cs.wordProd l) (0, a) = 0 at hh
    have hv : rep cs (cs.wordProd l) (0, a) = (0, a) := sub_eq_zero.mp hh
    ext i
    simpa [form] using word_fixed cs l hl (0, a) hv i (hall i)
  have hlo : Fintype.card B ≤ Module.finrank ℝ (LinearMap.range d) := by
    simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hf
  have hlen : l.length = Fintype.card B := by
    have hset : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simp [hall])
    rw [← List.toFinset_card_of_nodup hl, hset, Finset.card_univ]
  rw [← hlen] at hlo
  have hupper : reflLength cs (cs.wordProd l) ≤ l.length := by
    have hh := len_le cs (l.map cs.simple) (by
      intro t ht
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      exact cs.isReflection_simple i)
    change reflLength cs (l.map cs.simple).prod ≤ l.length
    simpa only [List.length_map] using hh
  exact le_antisymm (rank_bound (rep cs) cs (reflection_rank cs) _) (hupper.trans hlo)

end OMA.Mo509371

open OMA.Mo509371

theorem OMA.solution : type_of% @OMA.S_mo_509371.main := by
  classical
  intro B _ M W _ cs c hc
  obtain ⟨l, hl, hall, rfl⟩ := hc
  exact injOn_of_rep (rep cs) cs (reflection_rank cs) _ (coxeter_rank cs l hl hall)
    (rep_injective cs)
