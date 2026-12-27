import OMAReductions.R_wpc_entropy_influence_conjecture_R34

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R34.H1`

We prove all three pure finite-sum probabilistic and Fourier-entropy theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R34.H1` (with zero `MeasureTheory` and zero integrals):

1. **4-Line Finite Conditional Symmetric Lovász Local Lemma (`thm4a_cond_lll`)**:
   on `Fin n → Bool`, for local events `E : Fin N → (Fin n → Bool) → Bool` depending on `S e`
   and any test event `T` depending on `W`, `0 < Z G` and `(1 - x) ^ r W * Z (T ⊓ G) ≤ Z T * Z G`.
2. **Non-Monotone Disjoint-OR Fourier Entropy Inequality (`thm4b_disjoint_or`, `B1.1`)**:
   when `S a` are pairwise disjoint,
   `Y (⨆ a, E a) ≤ (2 + log 16) * U (⨆ a, E a) + ∑ a, (Y (E a) - L (c (E a) ∅ ^ 2)) * ∏ b ≠ a, Z ((E b)ᶜ)`.
3. **Non-Monotone Linear-Overlap Exponential-Read $k$-DNF Master FEI Inequality (`thm4c_kdnf_master`, `1B`)**:
   via finite-sum random-restriction Russo–Margulis, component decomposition + Disjoint-OR `B1.1`,
   single-clause `AND_r` spectral bound, component FEI bound, and Conditional Symmetric LLL on the
   winning-clause partition.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR34H1

open OMA.S_wpc_entropy_influence_conjecture Finset Real
open scoped Nat symmDiff

/-! ### Part 0: Core Discrete Fourier, 2-Point Gross LSI, & Han's Inequality Toolkit -/


private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ := ∏ i ∈ S, sgn (x i)
private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ := avg (fun x => g x * chi S x)
private noncomputable def di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  (g (Function.update x i false) - g (Function.update x i true)) / 2
private noncomputable def dirE {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := ∑ i, avg (fun x => di g i x ^ 2)
private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!(x i))

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
private lemma fl_invol {n : ℕ} (i : Fin n) : Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]
private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x := fl_invol i x
private lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) : avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg, Finset.sum_add_distrib, mul_add]
private lemma avg_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) : avg (fun x => g x - h x) = avg g - avg h := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]
private lemma avg_neg_fn {n : ℕ} (g : (Fin n → Bool) → ℝ) : avg (fun x => -g x) = -avg g := by
  unfold avg; rw [Finset.sum_neg_distrib]; ring
private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) : avg (fun x => c * g x) = c * avg g := by
  simp only [avg, ← Finset.mul_sum]; ring
private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp
private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)
private lemma avg_mono {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hgh : ∀ x, g x ≤ h x) : avg g ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x) (by positivity)
private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  simp only [avg, Finset.mul_sum]; rw [Finset.sum_comm]
private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) : avg (fun x => g (fl x i)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (fl_invol i).toPerm g
private lemma sum_fl_eq {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, g (fl x i) = ∑ x : Fin n → Bool, g x :=
  Equiv.sum_comp (fl_invol i).toPerm g
private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring
private lemma di_update_self {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) (b : Bool) :
    di g i (Function.update x i b) = di g i x := by simp [di]
private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ)
    (hv : ∀ x b, v (Function.update x i b) = v x) :
    avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool,
      h x * (sgn (x i) * v x) + h (fl x i) * (sgn (fl x i i) * v (fl x i)) = 2 * (di h i x * v x) := by
    intro x; unfold fl di; rw [Function.update_self, hv x (!(x i))]
    cases hxi : x i
    · have hf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hf]; ring
    · have ht : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, ht]; ring
  have h1 := avg_flip i (fun x => h x * (sgn (x i) * v x))
  have h2 : avg (fun x => h x * (sgn (x i) * v x)) + avg (fun x => h (fl x i) * (sgn (fl x i i) * v (fl x i))) =
      avg (fun x => 2 * (di h i x * v x)) := by rw [← avg_add]; exact congrArg avg (funext hpair)
  rw [h1, avg_const_mul] at h2; linarith

private lemma sum_powerset_prod_ite {ι : Type*} [DecidableEq ι] (A : Finset ι) (a b : ι → ℝ) :
    ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) = ∏ i ∈ A, (a i + b i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hj, Finset.sum_image]
    · have h1 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ S then a i else b i) =
          b j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
      have h2 : ∑ S ∈ A.powerset, ∏ i ∈ insert j A, (if i ∈ insert j S then a i else b i) =
          a j * ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then a i else b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
        congr 1; refine Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
      rw [h1, h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun T => T.erase j) heq
    · rw [Finset.disjoint_left]; intro S hS him
      rcases Finset.mem_image.mp him with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))

private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (S ∆ T) x := by
  unfold chi
  have h1 : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i) := by
    rw [Finset.inter_comm S T, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
  have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by simpa [sq] using sgn_sq (x i)
  have hsd : S ∆ T = (S \ T) ∪ (T \ S) := by ext i; simp [Finset.mem_symmDiff]
  have hdisj : Disjoint (S \ T) (T \ S) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hsd, Finset.prod_union hdisj, h1, h2]
  calc ((∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i)) * ((∏ i ∈ T \ S, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i))
      = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
          ((∏ i ∈ S ∩ T, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i)) := by ring
    _ = (∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ T \ S, sgn (x i) := by rw [hsq, mul_one]

private lemma chi_flip {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    chi S (fl x i) = if i ∈ S then -chi S x else chi S x := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]; unfold chi fl
    rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
    have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ S.erase i, sgn (x j) :=
      Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hrest]; cases x i <;> simp [sgn]
  · rw [if_neg hi]; unfold chi fl
    exact Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]

private lemma sum_fset_chi {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n), chi S x * chi S y = ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [h]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by ext S; simp,
    sum_powerset_prod_ite]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]
    simp [show ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 from fun i => by cases x i <;> norm_num [sgn]]
  · rw [if_neg hxy]
    have hex : ∃ j : Fin n, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) : avg (fun x => chi S x) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [chi, avg_const]
  · rw [if_neg hS]; obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have h1 := avg_flip i (fun x => chi S x)
    have h2 : avg (fun x => chi S (fl x i)) = -avg (fun x => chi S x) := by
      rw [show (fun x => chi S (fl x i)) = fun x => -chi S x from funext fun x => by rw [chi_flip, if_pos hi],
        avg_neg_fn]
    linarith

private lemma avg_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi]; rw [avg_chi]
  have hiff : S ∆ T = ∅ ↔ S = T := symmDiff_eq_bot
  by_cases h : S = T
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), fh g S ^ 2
      = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ S : Finset (Fin n), ∑ x, ∑ y, g x * g y * (chi S x * chi S y) := by
        simp only [fh, avg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, ∑ y, g x * g y * ∑ S : Finset (Fin n), chi S x * chi S y := by
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => g x ^ 2) := by
        unfold avg
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h, inv_pow]; field_simp

private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∀ x, di g i (fl x i) * chi S (fl x i) = -(di g i x * chi S x) := fun x => by
      rw [chi_flip, if_pos hi]; unfold fl; rw [di_update_self]; ring
    have h1 : fh (di g i) S = -fh (di g i) S := by
      calc fh (di g i) S = avg (fun x => di g i (fl x i) * chi S (fl x i)) := (avg_flip i _).symm
        _ = avg (fun x => -(di g i x * chi S x)) := congrArg avg (funext hneg)
        _ = -fh (di g i) S := avg_neg_fn _
    linarith
  · rw [if_neg hi]; unfold fh
    rw [avg_di_mul_indep i g (chi S) fun x b => Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]]
    refine congrArg avg (funext fun x => ?_); unfold chi; rw [Finset.prod_insert hi]

private lemma sum_filter_insert {n : ℕ} (i : Fin n) (F : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n) with i ∈ S, F S = ∑ T : Finset (Fin n) with i ∉ T, F (insert i T) := by
  refine Finset.sum_bij (fun S _ => S.erase i) (fun _ _ => by simp) ?_ ?_ ?_
  · intro S₁ h1 S₂ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simpa [Finset.insert_erase h1, Finset.insert_erase h2] using congrArg (insert i) heq
  · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.insert_erase hS]

private lemma avg_di_sq_eq_sum {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) :
    avg (fun x => di g i x ^ 2) = ∑ S : Finset (Fin n), if i ∈ S then fh g S ^ 2 else 0 := by
  rw [← parseval]; simp_rw [fh_di]
  have hsq : ∀ T : Finset (Fin n), (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 =
      if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hsq, ← Finset.sum_filter]; exact (sum_filter_insert i (fun S => fh g S ^ 2)).symm

private lemma dirE_eq_sum_card {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    dirE g = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
  unfold dirE; simp_rw [avg_di_sq_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp


private lemma two_pt_gross_lsi_1d {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + t) ^ 2 * log (1 + t) + (1 - t) ^ 2 * log (1 - t) - (1 + t ^ 2) * log (1 + t ^ 2) ≤ 2 * t ^ 2 := by
  let f : ℝ → ℝ := fun u => (1 + u) ^ 2 * log (1 + u) + (1 - u) ^ 2 * log (1 - u) - (1 + u ^ 2) * log (1 + u ^ 2)
  let g : ℝ → ℝ := fun u => 2 * (1 + u) * log (1 + u) - 2 * (1 - u) * log (1 - u) - 2 * u * log (1 + u ^ 2)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have heq : f = fun u => (1 + u) * ((1 + u) * log (1 + u)) + (1 - u) * ((1 - u) * log (1 - u)) -
        (1 + u ^ 2) * log (1 + u ^ 2) := funext fun u => by dsimp [f]; ring
    rw [heq]; exact ((((continuous_const.add continuous_id).mul (continuous_mul_log.comp (continuous_const.add continuous_id))).add
      ((continuous_const.sub continuous_id).mul (continuous_mul_log.comp (continuous_const.sub continuous_id)))).sub
      (continuous_mul_log.comp (continuous_const.add (continuous_pow 2)))).continuousOn
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have heq : g = fun u => 2 * ((1 + u) * log (1 + u)) - 2 * ((1 - u) * log (1 - u)) - 2 * u * log (1 + u ^ 2) :=
      funext fun u => by dsimp [g]; ring
    rw [heq]; exact (((continuous_const.mul (continuous_mul_log.comp (continuous_const.add continuous_id))).sub
      (continuous_const.mul (continuous_mul_log.comp (continuous_const.sub continuous_id)))).sub
      ((continuous_const.mul continuous_id).mul ((continuous_const.add (continuous_pow 2)).log fun u : ℝ => ne_of_gt (by positivity : (0 : ℝ) < 1 + u ^ 2)))).continuousOn
  have hdf : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (g u) u := fun u hu => by
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have h1q : 0 < 1 + u ^ 2 := by positivity
    have ha1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    have ha2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have ha3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)
    exact (((ha1.fun_pow 2).fun_mul (ha1.log h1p.ne')).fun_add ((ha2.fun_pow 2).fun_mul (ha2.log h1m.ne'))).fun_sub
      (ha3.fun_mul (ha3.log h1q.ne')) |>.congr_deriv (by dsimp [g]; field_simp [h1p.ne', h1m.ne', h1q.ne']; ring)
  have hdg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (4 + 2 * log ((1 - u ^ 2) / (1 + u ^ 2)) - 4 * u ^ 2 / (1 + u ^ 2)) u := fun u hu => by
    have h1p : 0 < 1 + u := by linarith [hu.1]
    have h1m : 0 < 1 - u := by linarith [hu.2]
    have h1q : 0 < 1 + u ^ 2 := by positivity
    have ha1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    have ha2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have ha3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)
    refine ((((ha1.const_mul 2).fun_mul (ha1.log h1p.ne')).fun_sub ((ha2.const_mul 2).fun_mul (ha2.log h1m.ne'))).fun_sub
      (((hasDerivAt_id' u).const_mul 2).fun_mul (ha3.log h1q.ne'))).congr_deriv ?_
    rw [log_div (by nlinarith : 1 - u ^ 2 ≠ 0) h1q.ne', show 1 - u ^ 2 = (1 + u) * (1 - u) by ring, log_mul h1p.ne' h1m.ne']
    field_simp [h1p.ne', h1m.ne', h1q.ne']; ring
  have hg_le : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u ≤ 4 * u := by
    have hanti : AntitoneOn (fun u => g u - 4 * u) (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (hg_cont.sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
      · intro u hu; rw [interior_Icc] at hu
        exact ((hdg u hu).fun_sub (by simpa using (hasDerivAt_id' u).const_mul (4 : ℝ))).differentiableAt.differentiableWithinAt
      · intro u hu; rw [interior_Icc] at hu
        rw [((hdg u hu).fun_sub (by simpa using (hasDerivAt_id' u).const_mul (4 : ℝ))).deriv]
        have h1m : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have h1q : 0 < 1 + u ^ 2 := by positivity
        have hlog := log_nonpos (div_nonneg h1m.le h1q.le) ((div_le_one h1q).mpr (by nlinarith))
        have hfr : 0 ≤ 4 * u ^ 2 / (1 + u ^ 2) := by positivity
        linarith
    intro u hu; have h0 : g 0 - 4 * 0 = 0 := by simp [g]
    linarith [hanti ⟨le_rfl, zero_le_one⟩ hu hu.1]
  have hanti_f : AntitoneOn (fun u => f u - 2 * u ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (hf_cont.sub (continuousOn_const.mul (continuousOn_pow 2))) ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact ((hdf u hu).fun_sub ((hasDerivAt_pow 2 u).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [((hdf u hu).fun_sub ((hasDerivAt_pow 2 u).const_mul 2)).deriv]
      have hgu := hg_le u (Set.Ioo_subset_Icc_self hu)
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linarith
  have hf0 : f 0 - 2 * 0 ^ 2 = 0 := by simp [f]
  have hle := hanti_f ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0; dsimp only [f] at hle hf0; linarith

private lemma two_pt_gross_lsi (a b : ℝ) :
    negMulLog (a ^ 2 + b ^ 2) - 2 * b ^ 2 ≤ (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 := by
  set x := |a + b|; set y := |a - b|
  by_cases hxy0 : x + y = 0
  · have hx0 : a + b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (a + b), abs_nonneg (a - b)])
    have hy0 : a - b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (a + b), abs_nonneg (a - b)])
    have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    simp [ha, hb]
  have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith [abs_nonneg (a + b), abs_nonneg (a - b)]) (Ne.symm hxy0)
  set r := (x + y) / 2; have hr_pos : 0 < r := by dsimp [r]; linarith
  set t := |x - y| / (x + y)
  have ht0 : 0 ≤ t := div_nonneg (abs_nonneg _) hxy_pos.le
  have ht1 : t ≤ 1 := (div_le_one hxy_pos).mpr (abs_sub_le_iff.mpr ⟨by linarith [abs_nonneg (a - b)], by linarith [abs_nonneg (a + b)]⟩)
  have hpair : (x ^ 2 = r ^ 2 * (1 + t) ^ 2 ∧ y ^ 2 = r ^ 2 * (1 - t) ^ 2) ∨
      (x ^ 2 = r ^ 2 * (1 - t) ^ 2 ∧ y ^ 2 = r ^ 2 * (1 + t) ^ 2) := by
    rcases le_total y x with hyx | hxy
    · left; have h1 : r * (1 + t) = x ∧ r * (1 - t) = y := by
        dsimp [r, t]; rw [abs_of_nonneg (by linarith)]; constructor <;> field_simp [hxy_pos.ne'] <;> ring
      exact ⟨by rw [← h1.1]; ring, by rw [← h1.2]; ring⟩
    · right; have h1 : r * (1 + t) = y ∧ r * (1 - t) = x := by
        dsimp [r, t]; rw [abs_of_nonpos (by linarith)]; constructor <;> field_simp [hxy_pos.ne'] <;> ring
      exact ⟨by rw [← h1.2]; ring, by rw [← h1.1]; ring⟩
  have hab_eq : a ^ 2 + b ^ 2 = r ^ 2 * (1 + t ^ 2) := by
    have : 2 * (a ^ 2 + b ^ 2) = x ^ 2 + y ^ 2 := by rw [sq_abs, sq_abs]; ring
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hnml_pair : negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2) =
      negMulLog (r ^ 2 * (1 + t) ^ 2) + negMulLog (r ^ 2 * (1 - t) ^ 2) := by
    rw [← sq_abs (a + b), ← sq_abs (a - b)]
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]
  have hnml_scale : ∀ u : ℝ, 0 ≤ u → negMulLog (r ^ 2 * u ^ 2) =
      -(2 * r ^ 2 * u ^ 2 * log r) - 2 * r ^ 2 * (u ^ 2 * log u) := fun u hu => by
    unfold negMulLog; rcases hu.eq_or_lt with rfl | hupos
    · simp
    · rw [log_mul (sq_pos_of_pos hr_pos).ne' (sq_pos_of_pos hupos).ne', log_pow, log_pow]; push_cast; ring
  have hnml_sum : negMulLog (r ^ 2 * (1 + t ^ 2)) =
      -(2 * r ^ 2 * (1 + t ^ 2) * log r) - r ^ 2 * ((1 + t ^ 2) * log (1 + t ^ 2)) := by
    unfold negMulLog; rw [log_mul (sq_pos_of_pos hr_pos).ne' (by positivity), log_pow]; push_cast; ring
  have hdiff_le : r ^ 2 * (2 * t ^ 2) ≤ 2 * b ^ 2 := by
    have hrt : r * t = |x - y| / 2 := by dsimp [r, t]; field_simp [hxy_pos.ne']
    have habs : |x - y| ≤ 2 * |b| := by
      have h1 := abs_abs_sub_abs_le_abs_sub (a + b) (a - b)
      rw [show (a + b) - (a - b) = 2 * b by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; exact h1
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    have h4b : (2 * |b|) ^ 2 = 4 * b ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    rw [show r ^ 2 * (2 * t ^ 2) = 2 * (r * t) ^ 2 by ring, hrt]; linarith
  have hmul_1d := mul_le_mul_of_nonneg_left (two_pt_gross_lsi_1d ht0 ht1) (sq_nonneg r)
  rw [hab_eq, hnml_pair, hnml_sum, hnml_scale (1 + t) (by linarith), hnml_scale (1 - t) (by linarith)]; linarith

private noncomputable def marg {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool with ∀ j ∈ S, y j = x j, p y

private noncomputable def Hmarg {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  -∑ x : Fin n → Bool, p x * log (marg p S x)

private lemma han_ineq {n : ℕ} (p : (Fin n → Bool) → ℝ) (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    ∑ i : Fin n, ((∑ x, negMulLog (p x)) - ∑ x, negMulLog (p x + p (fl x i)) / 2) ≤ ∑ x, negMulLog (p x) := by
  have hmarg_nn : ∀ A x, 0 ≤ marg p A x := fun A x => Finset.sum_nonneg fun _ _ => hp0 _
  have hmarg_ge_p : ∀ A x, p x ≤ marg p A x := fun A x =>
    Finset.single_le_sum (f := p) (fun _ _ => hp0 _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun _ _ => rfl⟩)
  have hmarg_univ : ∀ x, marg p Finset.univ x = p x := fun x => by
    unfold marg; rw [show Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ Finset.univ, y j = x j) = {x} by
      ext y; simp [funext_iff], Finset.sum_singleton]
  have hmarg_erase : ∀ i x, marg p (Finset.univ.erase i) x = p x + p (fl x i) := fun i x => by
    unfold marg
    have hset : Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ Finset.univ.erase i, y j = x j) = {x, fl x i} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h; by_cases hyi : y i = x i
        · left; ext j; by_cases hji : j = i <;> [exact hji ▸ hyi; exact h j ⟨hji, trivial⟩]
        · right; ext j; by_cases hji : j = i
          · subst hji; simp only [fl, Function.update_self]; cases h1 : y j <;> cases h2 : x j <;> simp_all
          · simp only [fl, Function.update_of_ne hji]; exact h j ⟨hji, trivial⟩
      · rintro (rfl | rfl) j ⟨hji, _⟩ <;> [rfl; simp only [fl, Function.update_of_ne hji]]
    have hne : x ≠ fl x i := fun h => by
      have h0 := congrFun h i; simp only [fl, Function.update_self] at h0; cases hx : x i <;> rw [hx] at h0 <;> cases h0
    rw [hset, Finset.sum_pair hne]
  have hH_univ : Hmarg p Finset.univ = ∑ x, negMulLog (p x) := by
    unfold Hmarg; simp_rw [hmarg_univ]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold negMulLog; ring
  have hH_empty : Hmarg p ∅ = 0 := by
    unfold Hmarg; simp_rw [show ∀ x, marg p ∅ x = 1 from fun x => by unfold marg; simpa using hp1, log_one, mul_zero,
      Finset.sum_const_zero, neg_zero]
  have hH_erase : ∀ i : Fin n, Hmarg p (Finset.univ.erase i) = ∑ x, negMulLog (p x + p (fl x i)) / 2 := fun i => by
    unfold Hmarg; simp_rw [hmarg_erase i]
    have hfl_sum := sum_fl_eq i (fun x => p x * log (p x + p (fl x i)))
    simp_rw [fl_fl, add_comm (p (fl _ i))] at hfl_sum
    have h2 : -(∑ x, p x * log (p x + p (fl x i))) + -(∑ x, p (fl x i) * log (p x + p (fl x i))) =
        ∑ x, negMulLog (p x + p (fl x i)) := by
      rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by unfold negMulLog; ring
    rw [← Finset.sum_div]; linarith
  have hsubmod : ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S →
      Hmarg p Finset.univ - Hmarg p (Finset.univ.erase i) ≤ Hmarg p (insert i S) - Hmarg p S := fun S i hiS => by
    unfold Hmarg; simp_rw [hmarg_univ, hmarg_erase i]
    have hpt : ∀ x, p x * log (marg p (insert i S) x) - p x * log (marg p S x) -
        (p x * log (p x) - p x * log (p x + p (fl x i))) ≤
        (if marg p S x = 0 then 0 else marg p (insert i S) x / marg p S x * (p x + p (fl x i))) - p x := fun x => by
      by_cases hpx : p x = 0
      · rw [hpx]; simp only [zero_mul, sub_self, zero_add, sub_zero]
        split_ifs <;> [exact le_rfl; exact mul_nonneg (div_nonneg (hmarg_nn _ _) (hmarg_nn _ _)) (hp0 _)]
      have hpx_pos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hpx)
      have h1 : 0 < marg p (insert i S) x := lt_of_lt_of_le hpx_pos (hmarg_ge_p _ x)
      have h2 : 0 < marg p S x := lt_of_lt_of_le hpx_pos (hmarg_ge_p _ x)
      have h3 : 0 < p x + p (fl x i) := by linarith [hp0 (fl x i)]
      rw [if_neg h2.ne']
      have hlog := log_le_sub_one_of_pos (div_pos (mul_pos h1 h3) (mul_pos h2 hpx_pos))
      rw [log_div (mul_pos h1 h3).ne' (mul_pos h2 hpx_pos).ne', log_mul h1.ne' h3.ne', log_mul h2.ne' hpx_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
      have hsimp : p x * (marg p (insert i S) x * (p x + p (fl x i)) / (marg p S x * p x) - 1) =
          marg p (insert i S) x / marg p S x * (p x + p (fl x i)) - p x := by field_simp [h2.ne', hpx_pos.ne']
      linarith
    have hfl_S : ∀ x, marg p S (fl x i) = marg p S x := fun x => Finset.sum_congr (by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall₂_congr fun j hj => by simp [fl, show j ≠ i from fun h => hiS (h ▸ hj)]) fun _ _ => rfl
    have hsplit_S : ∀ x, marg p (insert i S) x + marg p (insert i S) (fl x i) = marg p S x := fun x => by
      unfold marg; symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun y : Fin n → Bool => ∀ j ∈ S, y j = x j) (fun y => y i = x i)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp]; tauto
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp]
        constructor
        · rintro ⟨hyS, hyi⟩; exact ⟨by simp only [fl, Function.update_self]; cases h1 : y i <;> cases h2 : x i <;> simp_all,
            fun j hj => by simpa [fl, show j ≠ i from fun h => hiS (h ▸ hj)] using hyS j hj⟩
        · rintro ⟨hyi, hyS⟩; exact ⟨fun j hj => by simpa [fl, show j ≠ i from fun h => hiS (h ▸ hj)] using hyS j hj, by rw [hyi]; simp [fl]⟩
    have hsum_rhs : ∑ x, (if marg p S x = 0 then 0 else marg p (insert i S) x / marg p S x * (p x + p (fl x i))) ≤ ∑ x, p x := by
      set T := ∑ x, if marg p S x = 0 then 0 else marg p (insert i S) x / marg p S x * (p x + p (fl x i))
      have hfl_T : ∑ x, (if marg p S (fl x i) = 0 then 0 else marg p (insert i S) (fl x i) / marg p S (fl x i) * (p (fl x i) + p x)) = T := by
        simpa [fl_fl] using sum_fl_eq i (fun x => if marg p S x = 0 then 0 else marg p (insert i S) x / marg p S x * (p x + p (fl x i)))
      have h2T : 2 * T ≤ ∑ x, (p x + p (fl x i)) := by
        rw [show 2 * T = ∑ x, ((if marg p S x = 0 then 0 else marg p (insert i S) x / marg p S x * (p x + p (fl x i))) +
            (if marg p S (fl x i) = 0 then 0 else marg p (insert i S) (fl x i) / marg p S (fl x i) * (p (fl x i) + p x))) by
          rw [Finset.sum_add_distrib, hfl_T]; ring]
        refine Finset.sum_le_sum fun x _ => ?_; rw [hfl_S x]
        by_cases h0 : marg p S x = 0
        · simp [h0]; linarith [hp0 x, hp0 (fl x i)]
        · simp only [h0, ite_false]; have hsp := hsplit_S x
          have heq : marg p (insert i S) x / marg p S x * (p x + p (fl x i)) +
              marg p (insert i S) (fl x i) / marg p S x * (p (fl x i) + p x) = p x + p (fl x i) := by
            rw [add_comm (p (fl x i)), ← add_mul, ← add_div, hsp, div_self h0, one_mul]
          linarith
      rw [Finset.sum_add_distrib, sum_fl_eq i p] at h2T; linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    simp_rw [Finset.sum_sub_distrib] at hsum; linarith
  let pref : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun j : Fin n => j.val < k)
  have htel := Finset.sum_range_sub (fun k => Hmarg p (pref k)) n
  rw [← Fin.sum_univ_eq_sum_range (fun k => Hmarg p (pref (k + 1)) - Hmarg p (pref k)) n,
    show pref n = Finset.univ by ext j; simp [pref], show pref 0 = ∅ by ext j; simp [pref],
    hH_univ, hH_empty, sub_zero] at htel
  conv_rhs => rw [← htel]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hH_univ, ← hH_erase i, show pref (i.val + 1) = insert i (pref i.val) by
    ext j; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega]
  exact hsubmod (pref i.val) i (by simp [pref])


-- ============================================================================
-- Part 4: Conditional Symmetric LLL, Non-Monotone Disjoint-OR, & k-DNF Master
-- ============================================================================

private lemma bool_inf_eq_true (a b : Bool) : (a ⊓ b) = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide
private lemma bool_not_true_le_false (h : (true : Bool) ≤ false) : False := Bool.noConfusion (h rfl)
private lemma bool_compl_eq_true (b : Bool) : bᶜ = true ↔ b = false := by cases b <;> decide
private lemma bool_compl_bne (a b : Bool) : (aᶜ != bᶜ) = (a != b) := by cases a <;> cases b <;> decide

private lemma iSup_bool_eq_true {ι : Type*} [Fintype ι] (g : ι → Bool) :
    (⨆ a, g a) = true ↔ ∃ a, g a = true := by
  constructor
  · intro h; by_contra hall; push Not at hall
    have hbot : (⨆ a, g a) = false := le_antisymm (iSup_le fun a => by cases ha : g a <;> simp_all) bot_le
    rw [h] at hbot; cases hbot
  · rintro ⟨a, ha⟩; have hle := le_iSup g a; rw [ha] at hle
    cases hs : (⨆ b, g b) <;> [exact (bool_not_true_le_false (hs ▸ hle)).elim; rfl]

private lemma iSup_bool_eq_false {ι : Type*} [Fintype ι] (g : ι → Bool) :
    (⨆ a, g a) = false ↔ ∀ a, g a = false := by
  constructor
  · intro h a; have hle := le_iSup g a; rw [h] at hle
    cases ha : g a <;> [rfl; exact (bool_not_true_le_false (ha ▸ hle)).elim]
  · intro h; exact le_antisymm (iSup_le fun a => by rw [h a]) bot_le

private noncomputable def Zprob {n : ℕ} (g : (Fin n → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter (fun x : Fin n → Bool => g x = true)).card : ℝ) / (2 : ℝ) ^ n
private lemma Zprob_eq_avg {n : ℕ} (g : (Fin n → Bool) → Bool) :
    Zprob g = avg (fun x => if g x then (1 : ℝ) else 0) := by
  unfold Zprob avg; rw [← Finset.sum_boole, inv_pow, div_eq_inv_mul]
private lemma Zprob_nonneg {n : ℕ} (g : (Fin n → Bool) → Bool) : 0 ≤ Zprob g := by
  rw [Zprob_eq_avg]; exact avg_nonneg fun x => by split_ifs <;> norm_num
private lemma Zprob_mono {n : ℕ} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = true → g x = true) :
    Zprob f ≤ Zprob g := by
  rw [Zprob_eq_avg, Zprob_eq_avg]; refine avg_mono fun x => ?_
  by_cases hfx : f x = true <;> [rw [if_pos hfx, if_pos (h x hfx)]; (rw [if_neg hfx]; split_ifs <;> norm_num)]
private lemma Zprob_const_true (n : ℕ) : Zprob (fun _ : Fin n → Bool => true) = 1 := by
  rw [Zprob_eq_avg]; simpa using avg_const (n := n) (1 : ℝ)

private lemma fourier_eq_fh_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    S_wpc_entropy_influence_conjecture.fourier f S = fh (fun x => sgn (f x)) S := by
  unfold S_wpc_entropy_influence_conjecture.fourier fh avg chi; simp only [one_div, inv_pow]
private lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_fh_bool]; rw [parseval]; simp [sgn_sq, avg_const]
private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
private lemma fourier_zero_of_dep {n : ℕ} {W : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (hf : ∀ a b, (∀ i ∈ W, a i = b i) → f a = f b) {T : Finset (Fin n)} (hT : ¬T ⊆ W) : S_wpc_entropy_influence_conjecture.fourier f T = 0 := by
  rw [fourier_eq_fh_bool]; obtain ⟨j, hjT, hjW⟩ := Finset.not_subset.mp hT
  have hneg : fh (fun x => sgn (f x)) T = -fh (fun x => sgn (f x)) T := by
    unfold fh; conv_lhs => rw [← avg_flip j]
    rw [← avg_neg_fn]; refine congrArg avg (funext fun x => ?_)
    have hfx : f (fl x j) = f x := hf _ _ fun i hi => by simp [fl, show i ≠ j from fun h => hjW (h ▸ hi)]
    dsimp only; rw [hfx, chi_flip T x j, if_pos hjT]; ring
  linarith
private lemma dirE_bool_eq_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dirE (fun x => sgn (f x)) = totalInfluence f := by
  rw [dirE_eq_sum_card]; unfold totalInfluence
  exact Finset.sum_congr rfl fun S _ => by rw [fourier_eq_fh_bool]
private lemma totalInfluence_eq_sum_piv {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence f = ∑ i : Fin n, avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0) := by
  rw [← dirE_bool_eq_totalInfluence]; unfold dirE
  refine Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => ?_)
  unfold di fl; cases hxi : x i
  · have hf0 : Function.update x i false = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
    rw [hf0]; cases h1 : f x <;> cases h2 : f (Function.update x i true) <;> (simp [h1, h2, sgn]; try norm_num)
  · have hf1 : Function.update x i true = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
    rw [hf1]; cases h1 : f x <;> cases h2 : f (Function.update x i false) <;> (simp [h1, h2, sgn]; try norm_num)
private lemma totalInfluence_compl {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence (fᶜ) = totalInfluence f := by
  rw [totalInfluence_eq_sum_piv, totalInfluence_eq_sum_piv]
  exact Finset.sum_congr rfl fun i _ => congrArg avg (funext fun x => by simp only [Pi.compl_apply, bool_compl_bne])
private lemma piv_zero_of_notMem {n : ℕ} {W : Finset (Fin n)} {g : (Fin n → Bool) → Bool}
    (hg : ∀ a b, (∀ j ∈ W, a j = b j) → g a = g b) {i : Fin n} (hi : i ∉ W) :
    avg (fun x => if g x != g (fl x i) then (1 : ℝ) else 0) = 0 := by
  have hpt : ∀ x, g x = g (fl x i) := fun x => hg x (fl x i) fun j hj => by simp [fl, show j ≠ i from fun h => hi (h ▸ hj)]
  simp_rw [show ∀ x, (if g x != g (fl x i) then (1 : ℝ) else 0) = 0 from fun x => by rw [← hpt x]; simp]
  unfold avg; simp
private lemma var_le_totalInfluence {n : ℕ} (g : (Fin n → Bool) → Bool) :
    1 - S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2 ≤ totalInfluence g := by
  have hsp := Finset.add_sum_erase Finset.univ (fun T : Finset (Fin n) => S_wpc_entropy_influence_conjecture.fourier g T ^ 2) (Finset.mem_univ ∅)
  rw [parseval_bool g] at hsp
  have hsub : 1 - S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2 = ∑ T ∈ Finset.univ.erase ∅, S_wpc_entropy_influence_conjecture.fourier g T ^ 2 := by linarith
  rw [hsub]; unfold totalInfluence
  calc ∑ T ∈ Finset.univ.erase ∅, S_wpc_entropy_influence_conjecture.fourier g T ^ 2
      ≤ ∑ T ∈ Finset.univ.erase ∅, (T.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier g T ^ 2 := Finset.sum_le_sum fun T hT => by
        have h1 : (1 : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1)
        nlinarith [sq_nonneg (S_wpc_entropy_influence_conjecture.fourier g T)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
private lemma negMulLog_empty_le_var {n : ℕ} (g : (Fin n → Bool) → Bool) :
    negMulLog (S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2) ≤ 1 - S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2 := by
  rcases eq_or_lt_of_le (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier g ∅)) with h0 | hpos
  · rw [← h0]; simp
  · have hmul := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hpos) hpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne'] at hmul; unfold negMulLog; linarith
private noncomputable def entB {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f S ^ 2)
private lemma entB_const {n : ℕ} (c : Bool) : entB (fun _ : Fin n → Bool => c) = 0 := by
  unfold entB; refine Finset.sum_eq_zero fun T _ => ?_
  rw [fourier_eq_fh_bool]; unfold fh; rw [avg_const_mul, avg_chi]; split_ifs <;> cases c <;> simp [sgn]

private lemma avg_mul_disjoint {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {u v : (Fin n → Bool) → ℝ}
    (hu : ∀ a b, (∀ i ∈ A, a i = b i) → u a = u b)
    (hv : ∀ a b, (∀ i ∈ B, a i = b i) → v a = v b) :
    avg (fun x => u x * v x) = avg u * avg v := by
  let mix : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) :=
    fun x y i => if i ∈ A then x i else y i
  have hu_mix : ∀ x y, u (mix x y) = u x := fun x y =>
    hu _ _ fun i hi => by simp [mix, hi]
  have hv_mix : ∀ x y, v (mix x y) = v y := fun x y =>
    hv _ _ fun i hi => by
      have hiA : i ∉ A := Finset.disjoint_right.mp hdisj hi
      simp [mix, hiA]
  have hsum : ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.2 =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.1 := by
    refine Finset.sum_bij (fun p _ => (mix p.1 p.2, mix p.2 p.1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p _ q _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      apply Prod.ext <;> ext i
      · by_cases hi : i ∈ A
        · have := congrFun h1 i; simpa [mix, hi] using this
        · have := congrFun h2 i; simpa [mix, hi] using this
      · by_cases hi : i ∈ A
        · have := congrFun h2 i; simpa [mix, hi] using this
        · have := congrFun h1 i; simpa [mix, hi] using this
    · intro q _
      refine ⟨(mix q.1 q.2, mix q.2 q.1), Finset.mem_univ _, ?_⟩
      apply Prod.ext <;> ext i <;> by_cases hi : i ∈ A <;> simp [mix, hi]
    · intro p _
      rw [hu_mix, hv_mix]
  have hlhs : avg u * avg v = ((2 : ℝ)⁻¹ ^ n) ^ 2 *
      ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.2 := by
    unfold avg
    calc ((2 : ℝ)⁻¹ ^ n * ∑ x, u x) * ((2 : ℝ)⁻¹ ^ n * ∑ y, v y)
        = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ((∑ x, u x) * ∑ y, v y) := by ring
      _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, ∑ y, u x * v y := by rw [Finset.sum_mul_sum]
      _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.2 := by
          rw [Fintype.sum_prod_type]
  have hrhs : avg (fun x => u x * v x) = ((2 : ℝ)⁻¹ ^ n) ^ 2 *
      ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.1 := by
    unfold avg
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [inv_pow]; field_simp [h2.ne']
  rw [hlhs, hrhs, hsum]

private lemma Zprob_inf_disjoint {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {f g : (Fin n → Bool) → Bool}
    (hf : ∀ a b, (∀ i ∈ A, a i = b i) → f a = f b)
    (hg : ∀ a b, (∀ i ∈ B, a i = b i) → g a = g b) :
    Zprob (f ⊓ g) = Zprob f * Zprob g := by
  rw [Zprob_eq_avg, Zprob_eq_avg, Zprob_eq_avg]
  have hpt : (fun x => if (f ⊓ g) x then (1 : ℝ) else 0) =
      fun x => (if f x then (1 : ℝ) else 0) * (if g x then 1 else 0) := by
    ext x; simp only [Pi.inf_apply, bool_inf_eq_true]
    cases hf1 : f x <;> cases hg1 : g x <;> norm_num
  rw [hpt]
  exact avg_mul_disjoint hdisj
    (fun a b hab => by rw [hf a b hab])
    (fun a b hab => by rw [hg a b hab])

private lemma avg_prod_disjoint {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (S : ι → Finset (Fin n)) (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (S a) (S b))
    (u : ι → (Fin n → Bool) → ℝ)
    (hu : ∀ a ∈ s, ∀ x y, (∀ i ∈ S a, x i = y i) → u a x = u a y) :
    avg (fun x => ∏ a ∈ s, u a x) = ∏ a ∈ s, avg (u a) := by
  induction s using Finset.induction_on with
  | empty => simp [avg_const]
  | insert a t hat ih =>
    have hdisj_t : ∀ b ∈ t, ∀ c ∈ t, b ≠ c → Disjoint (S b) (S c) :=
      fun b hb c hc hbc => hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
    have hu_t : ∀ b ∈ t, ∀ x y, (∀ i ∈ S b, x i = y i) → u b x = u b y :=
      fun b hb => hu b (Finset.mem_insert_of_mem hb)
    have hdisj_a : Disjoint (S a) (t.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj a (Finset.mem_insert_self a t) b (Finset.mem_insert_of_mem hb) (fun h => hat (h ▸ hb))
    have hprod_dep : ∀ x y, (∀ i ∈ t.biUnion S, x i = y i) →
        (∏ b ∈ t, u b x) = ∏ b ∈ t, u b y := fun x y hxy => by
      refine Finset.prod_congr rfl fun b hb => hu_t b hb x y fun i hi =>
        hxy i (Finset.mem_biUnion.mpr ⟨b, hb, hi⟩)
    simp_rw [Finset.prod_insert hat]
    rw [avg_mul_disjoint hdisj_a (hu a (Finset.mem_insert_self a t)) hprod_dep, ih hdisj_t hu_t]

private lemma harper_two_pt {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) ≤
      log 2 * (a - b) := by
  by_cases ha0 : a = 0
  · have hb : b = 0 := le_antisymm (ha0 ▸ hba) hb0; simp [ha0, hb]
  · have hapos : 0 < a := lt_of_le_of_ne (le_trans hb0 hba) (Ne.symm ha0)
    let h : ℝ → ℝ := fun x =>
      2 * x * log 2 - (a + x) * log (a + x) + a * log a + x * log x
    suffices hh : h b ≤ 0 by
      have heq : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) -
          log 2 * (a - b) = h b := by
        dsimp [h]; have habpos : 0 < a + b := by linarith
        rw [log_div (by norm_num) habpos.ne', one_div, one_div, log_inv, log_inv]; ring
      linarith
    have hh0 : h 0 = 0 := by simp [h]
    have hha : h a = 0 := by
      dsimp [h]; rw [show a + a = 2 * a by ring, log_mul (by norm_num) hapos.ne']; ring
    have hcont : ContinuousOn h (Set.Icc 0 a) :=
      (((continuousOn_const.mul continuousOn_id).mul continuousOn_const).sub
        (Real.continuous_mul_log.continuousOn.comp (continuousOn_const.add continuousOn_id)
          (fun _ _ => Set.mem_univ _))).add continuousOn_const |>.add Real.continuous_mul_log.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo 0 a, HasDerivAt h (log (4 * x / (a + x))) x := by
      intro x hx; have hxpos : 0 < x := hx.1; have haxpos : 0 < a + x := by linarith
      have hd1 : HasDerivAt (fun t => 2 * t * log 2) (2 * log 2) x := by
        have h := ((hasDerivAt_id' x).const_mul 2).mul_const (log 2)
        rwa [mul_one] at h
      have hd2 : HasDerivAt (fun t => (a + t) * log (a + t)) (log (a + x) + 1) x := by
        have ha_add : HasDerivAt (fun t => a + t) 1 x := by
          have h := (hasDerivAt_const x a).fun_add (hasDerivAt_id' x)
          rwa [zero_add] at h
        have h' := ha_add.fun_mul (ha_add.log haxpos.ne')
        rwa [show 1 * log (a + x) + (a + x) * (1 / (a + x)) = log (a + x) + 1 by
          field_simp [haxpos.ne']] at h'
      have hd3 : HasDerivAt (fun t => t * log t) (log x + 1) x := by
        have h' := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hxpos.ne')
        rwa [show 1 * log x + x * x⁻¹ = log x + 1 by field_simp [hxpos.ne']] at h'
      have htot := ((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (a * log a))).fun_add hd3
      have hval : 2 * log 2 - (log (a + x) + 1) + 0 + (log x + 1) =
          log (4 * x / (a + x)) := by
        rw [log_div (by positivity) haxpos.ne', log_mul (by norm_num) hxpos.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
      rwa [hval] at htot
    have hanti : AntitoneOn h (Set.Icc 0 (a / 3)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (a / 3))
        (hcont.mono (Set.Icc_subset_Icc_right (by linarith))) ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x ⟨hx.1, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx; rw [(hderiv x ⟨hx.1, by linarith [hx.2]⟩).deriv]
        exact log_nonpos (div_nonneg (by linarith [hx.1]) (by linarith [hx.1]))
          ((div_le_one (by linarith [hx.1])).mpr (by linarith [hx.2]))
    have hmono : MonotoneOn h (Set.Icc (a / 3) a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (a / 3) a)
        (hcont.mono (Set.Icc_subset_Icc_left (by linarith))) ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x ⟨by linarith [hx.1], hx.2⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx; rw [(hderiv x ⟨by linarith [hx.1], hx.2⟩).deriv]
        exact log_nonneg ((one_le_div (by linarith [hx.1])).mpr (by linarith [hx.1]))
    rcases le_total b (a / 3) with hle | hge
    · rw [← hh0]; exact hanti ⟨le_rfl, by linarith⟩ ⟨hb0, hle⟩ hb0
    · rw [← hha]; exact hmono ⟨hge, hba⟩ ⟨by linarith, le_rfl⟩ hba


private lemma dirE_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    dirE g = (dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
  intro g0 g1
  unfold dirE
  rw [Fin.sum_univ_succ]
  have h0 : avg (fun x => di g 0 x ^ 2) = avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
    rw [avg_cons]
    have hl : ∀ y, di g 0 (Fin.cons false y) ^ 2 = ((g0 y - g1 y) / 2) ^ 2 := fun y => by
      unfold di; simp [g0, g1]
    have hr : ∀ y, di g 0 (Fin.cons true y) ^ 2 = ((g0 y - g1 y) / 2) ^ 2 := fun y => by
      unfold di; simp [g0, g1]
    simp_rw [hl, hr]; ring
  have htail : ∀ i : Fin m,
      avg (fun x => di g i.succ x ^ 2) =
        (avg (fun y => di g0 i y ^ 2) + avg (fun y => di g1 i y ^ 2)) / 2 := fun i => by
    rw [avg_cons]
    have hl : ∀ y, di g i.succ (Fin.cons false y) = di g0 i y := fun y => by
      unfold di; simp [g0, Fin.cons_update]
    have hr : ∀ y, di g i.succ (Fin.cons true y) = di g1 i y := fun y => by
      unfold di; simp [g1, Fin.cons_update]
    simp_rw [hl, hr]
  simp_rw [htail]
  rw [← Finset.sum_div, Finset.sum_add_distrib, h0]; ring

private lemma harper_cube : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    2 * negMulLog (Zprob f) ≤
      log 2 * totalInfluence f := by
  intro n; induction n with
  | zero =>
    intro f
    rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg]
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avg dirE; rw [hfun]
    simp only [Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero]
    cases f Fin.elim0 <;> simp [negMulLog]
  | succ n ih =>
    intro f
    rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg]
    let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    set p0 := avg (fun y => if f0 y then (1 : ℝ) else 0)
    set p1 := avg (fun y => if f1 y then (1 : ℝ) else 0)
    have hp0_nn : 0 ≤ p0 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp1_nn : 0 ≤ p1 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp_eq : avg (fun x => if f x then (1 : ℝ) else 0) = (p0 + p1) / 2 := avg_cons _
    have hdiff_le : |p0 - p1| ≤ avg (fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2) := by
      have hsub : p0 - p1 = avg (fun y => (if f0 y then (1 : ℝ) else 0) - (if f1 y then 1 else 0)) := by
        dsimp [p0, p1]; rw [← avg_sub]
      rw [hsub]; unfold avg; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => le_of_eq ?_)) (by positivity)
      cases f0 y <;> cases f1 y <;> norm_num [sgn]
    have h2pt : 2 * negMulLog ((p0 + p1) / 2) - (negMulLog p0 + negMulLog p1) ≤
        log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, negMulLog x = x * log (1 / x) := fun x => by
        unfold negMulLog; rw [one_div, log_inv]; ring
      have hhalf : 2 * ((p0 + p1) / 2 * log (1 / ((p0 + p1) / 2))) =
          (p0 + p1) * log (2 / (p0 + p1)) := by rw [one_div_div]; ring
      rw [hrew, hrew, hrew, hhalf]
      rcases le_total p1 p0 with h10 | h01
      · rw [abs_of_nonneg (by linarith)]; linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]; linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le
    have ih0 := ih f0; rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg] at ih0
    have ih1 := ih f1; rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg] at ih1
    rw [hp_eq, dirE_cons (fun x => sgn (f x))]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hlog2
    linarith


theorem thm4a_cond_lll {n N : ℕ} (S : Fin N → Finset (Fin n))
    (E : Fin N → (Fin n → Bool) → Bool)
    (hE : ∀ e a b, (∀ i ∈ S e, a i = b i) → E e a = E e b)
    (W : Finset (Fin n)) (T : (Fin n → Bool) → Bool) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hT : ∀ a b, (∀ i ∈ W, a i = b i) → T a = T b)
    (hlll : ∀ e, Zprob (E e) ≤
      x * (1 - x) ^ ((Finset.univ.filter (fun b : Fin N => S e ∩ S b ≠ ∅)).card - 1)) :
    let G := (⨆ e, E e)ᶜ
    0 < Zprob G ∧
      (1 - x) ^ (Finset.univ.filter (fun b : Fin N => W ∩ S b ≠ ∅)).card * Zprob (T ⊓ G) ≤
        Zprob T * Zprob G := by
  intro G
  let avoid : Finset (Fin N) → (Fin n → Bool) → Bool :=
    fun A y => decide (∀ e ∈ A, E e y = false)
  have havoid_dep : ∀ A a b, (∀ i ∈ A.biUnion S, a i = b i) → avoid A a = avoid A b := by
    intro A a b hab; simp only [avoid]
    congr 1; exact propext ⟨fun h e he => by rw [← hE e a b (fun i hi => hab i (Finset.mem_biUnion.mpr ⟨e, he, hi⟩))]; exact h e he,
      fun h e he => by rw [hE e a b (fun i hi => hab i (Finset.mem_biUnion.mpr ⟨e, he, hi⟩))]; exact h e he⟩
  have havoid_empty : avoid ∅ = fun _ => true := by ext y; simp [avoid]
  have havoid_univ : avoid Finset.univ = G := by
    ext y; simp only [avoid, G, Pi.compl_apply, iSup_apply]
    cases h : (⨆ e, E e y)
    · have hall : ∀ e ∈ (Finset.univ : Finset (Fin N)), E e y = false := fun e _ => by
        have hle : E e y ≤ (⨆ e', E e' y) := le_iSup (fun e' => E e' y) e
        rw [h] at hle; cases he : E e y
        · rfl
        · rw [he] at hle; exact (bool_not_true_le_false hle).elim
      rw [decide_eq_true hall]; rfl
    · have hnot : ¬∀ e ∈ (Finset.univ : Finset (Fin N)), E e y = false := fun hall => by
        have hbot : (⨆ e, E e y) = false := by
          apply le_antisymm _ bot_le
          exact iSup_le fun e => by rw [hall e (Finset.mem_univ e)]; exact le_rfl
        rw [h] at hbot; cases hbot
      rw [decide_eq_false hnot]; rfl
  have havoid_split : ∀ (A : Finset (Fin N)) (e : Fin N),
      Zprob (avoid A) = Zprob (E e ⊓ avoid A) + Zprob (avoid (insert e A)) := fun A e => by
    rw [Zprob_eq_avg, Zprob_eq_avg, Zprob_eq_avg, ← avg_add]
    refine congrArg avg (funext fun y => ?_)
    simp only [Pi.inf_apply, bool_inf_eq_true, avoid]
    by_cases hA : ∀ b ∈ A, E b y = false
    · rw [if_pos (decide_eq_true hA)]
      cases he : E e y
      · have hins : ∀ b ∈ insert e A, E b y = false := fun b hb => by
          rcases Finset.mem_insert.mp hb with rfl | hbA
          · exact he
          · exact hA b hbA
        rw [if_neg (by simp), if_pos (decide_eq_true hins)]; ring
      · have hins : ¬∀ b ∈ insert e A, E b y = false := fun h => by
          have := h e (Finset.mem_insert_self e A); rw [he] at this; cases this
        rw [if_pos ⟨rfl, decide_eq_true hA⟩, if_neg (by rw [decide_eq_false hins]; decide)]; ring
    · have hins : ¬∀ b ∈ insert e A, E b y = false := fun h =>
        hA fun b hb => h b (Finset.mem_insert_of_mem hb)
      have hdA : decide (∀ b ∈ A, E b y = false) = false := decide_eq_false hA
      have hdI : decide (∀ b ∈ insert e A, E b y = false) = false := decide_eq_false hins
      rw [if_neg (by rw [hdA]; decide), if_neg (by rw [hdA]; simp), if_neg (by rw [hdI]; decide)]; ring
  have havoid_mono : ∀ {A B : Finset (Fin N)}, A ⊆ B → ∀ y, avoid B y = true → avoid A y = true :=
    fun hAB y hy => by
      simp only [avoid, decide_eq_true_eq] at hy ⊢
      exact fun e he => hy e (hAB he)
  have hpeel : ∀ (A₀ D : Finset (Fin N)), Disjoint A₀ D →
      (∀ B, A₀ ⊆ B → B ⊂ A₀ ∪ D → ∀ b ∉ B, Zprob (E b ⊓ avoid B) ≤ x * Zprob (avoid B)) →
      (1 - x) ^ D.card * Zprob (avoid A₀) ≤ Zprob (avoid (A₀ ∪ D)) := by
    intro A₀ D
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | insert d D' hd ih =>
      intro hdisj hstep
      have hdisj' : Disjoint A₀ D' := Disjoint.mono_right (Finset.subset_insert d D') hdisj
      have hdA₀ : d ∉ A₀ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self d D')
      have hdB : d ∉ A₀ ∪ D' := by simp [hdA₀, hd]
      have hss : A₀ ∪ D' ⊂ A₀ ∪ insert d D' := by
        rw [Finset.union_insert]
        exact Finset.ssubset_insert hdB
      have hsub : ∀ B, A₀ ⊆ B → B ⊂ A₀ ∪ D' → ∀ b ∉ B, Zprob (E b ⊓ avoid B) ≤ x * Zprob (avoid B) :=
        fun B h1 h2 => hstep B h1 (h2.trans hss)
      have hih := ih hdisj' hsub
      have hd_bd := hstep (A₀ ∪ D') Finset.subset_union_left hss d hdB
      have hsp := havoid_split (A₀ ∪ D') d
      have h1mx : (1 - x) * Zprob (avoid (A₀ ∪ D')) ≤ Zprob (avoid (insert d (A₀ ∪ D'))) := by linarith
      rw [Finset.card_insert_of_notMem hd, pow_succ, Finset.union_insert]
      calc (1 - x) ^ D'.card * (1 - x) * Zprob (avoid A₀)
          = (1 - x) * ((1 - x) ^ D'.card * Zprob (avoid A₀)) := by ring
        _ ≤ (1 - x) * Zprob (avoid (A₀ ∪ D')) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
        _ ≤ Zprob (avoid (insert d (A₀ ∪ D'))) := h1mx
  have hind : ∀ (m : ℕ) (A : Finset (Fin N)), A.card = m →
      0 < Zprob (avoid A) ∧ ∀ e ∉ A, Zprob (E e ⊓ avoid A) ≤ x * Zprob (avoid A) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hAcard
      have hpos : 0 < Zprob (avoid A) := by
        rcases A.eq_empty_or_nonempty with rfl | ⟨e, he⟩
        · rw [havoid_empty, Zprob_const_true]; norm_num
        · set A' := A.erase e
          have hc' : A'.card < m := by
            rw [← hAcard]; exact Finset.card_erase_lt_of_mem he
          have ⟨hpos', hbd'⟩ := ih A'.card hc' A' rfl
          have hsp := havoid_split A' e
          rw [Finset.insert_erase he] at hsp
          have hle := hbd' e (Finset.notMem_erase e A)
          have h1 : (1 - x) * Zprob (avoid A') ≤ Zprob (avoid A) := by linarith
          exact lt_of_lt_of_le (mul_pos (by linarith) hpos') h1
      refine ⟨hpos, fun e heA => ?_⟩
      let A₁ := A.filter (fun b => S e ∩ S b ≠ ∅)
      let A₀ := A.filter (fun b => S e ∩ S b = ∅)
      have hU : A₀ ∪ A₁ = A := by
        ext b; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
        by_cases h : S e ∩ S b = ∅ <;> simp [h]
      have hdisj01 : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]; intro b hb0 hb1
        simp only [A₀, A₁, Finset.mem_filter] at hb0 hb1; exact hb1.2 hb0.2
      have hpeel_A : (1 - x) ^ A₁.card * Zprob (avoid A₀) ≤ Zprob (avoid A) := by
        rw [← hU]
        refine hpeel A₀ A₁ hdisj01 fun B _ hBss b hbB => ?_
        have hBcard : B.card < m := by
          rw [← hAcard, ← hU]; exact Finset.card_lt_card hBss
        exact (ih B.card hBcard B rfl).2 b hbB
      have hcard_le : A₁.card ≤ (Finset.univ.filter (fun b : Fin N => S e ∩ S b ≠ ∅)).card - 1 := by
        by_cases hSe : S e = ∅
        · have hA1e : A₁ = ∅ := by
            ext b; simp [A₁, hSe]
          simp [hA1e]
        · have he_in : e ∈ Finset.univ.filter (fun b : Fin N => S e ∩ S b ≠ ∅) := by
            simp [hSe]
          have hsub : A₁ ⊆ (Finset.univ.filter (fun b : Fin N => S e ∩ S b ≠ ∅)).erase e := by
            intro b hb
            simp only [A₁, Finset.mem_filter] at hb
            exact Finset.mem_erase.mpr ⟨fun h => heA (h ▸ hb.1), Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb.2⟩⟩
          exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_erase_of_mem he_in))
      have hdisj_e : Disjoint (S e) (A₀.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]
        intro b hb
        simp only [A₀, Finset.mem_filter] at hb
        exact Finset.disjoint_iff_inter_eq_empty.mpr hb.2
      have hmono_e : Zprob (E e ⊓ avoid A) ≤ Zprob (E e ⊓ avoid A₀) :=
        Zprob_mono fun y hy => by
          simp only [Pi.inf_apply, bool_inf_eq_true] at hy ⊢
          exact ⟨hy.1, havoid_mono (Finset.filter_subset _ _) y hy.2⟩
      have hprod : Zprob (E e ⊓ avoid A₀) = Zprob (E e) * Zprob (avoid A₀) :=
        Zprob_inf_disjoint hdisj_e (hE e) (havoid_dep A₀)
      have hpow_le : (1 - x) ^ ((Finset.univ.filter (fun b : Fin N => S e ∩ S b ≠ ∅)).card - 1) ≤
          (1 - x) ^ A₁.card :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hcard_le
      have hZe : Zprob (E e) ≤ x * (1 - x) ^ A₁.card :=
        (hlll e).trans (mul_le_mul_of_nonneg_left hpow_le hx0)
      calc Zprob (E e ⊓ avoid A)
          ≤ Zprob (E e) * Zprob (avoid A₀) := hmono_e.trans_eq hprod
        _ ≤ (x * (1 - x) ^ A₁.card) * Zprob (avoid A₀) :=
            mul_le_mul_of_nonneg_right hZe (Zprob_nonneg _)
        _ = x * ((1 - x) ^ A₁.card * Zprob (avoid A₀)) := by ring
        _ ≤ x * Zprob (avoid A) := mul_le_mul_of_nonneg_left hpeel_A hx0
  have hG_pos : 0 < Zprob G := by
    rw [← havoid_univ]; exact (hind N Finset.univ (by simp)).1
  refine ⟨hG_pos, ?_⟩
  let U₁ := Finset.univ.filter (fun b : Fin N => W ∩ S b ≠ ∅)
  let U₀ := Finset.univ.filter (fun b : Fin N => W ∩ S b = ∅)
  have hU : U₀ ∪ U₁ = Finset.univ := by
    ext b; simp only [U₀, U₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : W ∩ S b = ∅ <;> simp [h]
  have hdisj01 : Disjoint U₀ U₁ := by
    rw [Finset.disjoint_left]; intro b hb0 hb1
    simp only [U₀, U₁, Finset.mem_filter] at hb0 hb1; exact hb1.2 hb0.2
  have hpeel_U : (1 - x) ^ U₁.card * Zprob (avoid U₀) ≤ Zprob G := by
    rw [← havoid_univ, ← hU]
    refine hpeel U₀ U₁ hdisj01 fun B _ _ b hbB => (hind B.card B rfl).2 b hbB
  have hdisj_W : Disjoint W (U₀.biUnion S) := by
    rw [Finset.disjoint_biUnion_right]
    intro b hb; simp only [U₀, Finset.mem_filter] at hb
    exact Finset.disjoint_iff_inter_eq_empty.mpr hb.2
  have hmono_T : Zprob (T ⊓ G) ≤ Zprob (T ⊓ avoid U₀) := by
    rw [← havoid_univ]
    exact Zprob_mono fun y hy => by
      simp only [Pi.inf_apply, bool_inf_eq_true] at hy ⊢
      exact ⟨hy.1, havoid_mono (Finset.subset_univ _) y hy.2⟩
  have hprod_T : Zprob (T ⊓ avoid U₀) = Zprob T * Zprob (avoid U₀) :=
    Zprob_inf_disjoint hdisj_W hT (havoid_dep U₀)
  calc (1 - x) ^ U₁.card * Zprob (T ⊓ G)
      ≤ (1 - x) ^ U₁.card * (Zprob T * Zprob (avoid U₀)) :=
        mul_le_mul_of_nonneg_left (hmono_T.trans_eq hprod_T) (pow_nonneg (by linarith) _)
    _ = Zprob T * ((1 - x) ^ U₁.card * Zprob (avoid U₀)) := by ring
    _ ≤ Zprob T * Zprob G := mul_le_mul_of_nonneg_left hpeel_U (Zprob_nonneg _)


private lemma prod_ent_add_fin {α : Type*} [Fintype α] : ∀ (N : ℕ) (P : Fin N → α → ℝ),
    (∀ a, ∑ x : α, P a x = 1) →
    ∑ u : Fin N → α, negMulLog (∏ a : Fin N, P a (u a)) =
      ∑ a : Fin N, ∑ x : α, negMulLog (P a x) := by
  intro N; induction N with
  | zero =>
    intro P _
    have h1 : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim u Fin.elim0
    rw [h1]; simp [negMulLog]
  | succ N ih =>
    intro P hP1
    let e : (Fin (N + 1) → α) ≃ α × (Fin N → α) :=
      { toFun := fun u => (u 0, fun i => u i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun u => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
    rw [Fintype.sum_equiv e _ (fun p => negMulLog (P 0 p.1 * ∏ i : Fin N, P i.succ (p.2 i)))
      (fun u => by simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ])]
    rw [Fintype.sum_prod_type]
    have hprod_sum : ∑ v : Fin N → α, ∏ i : Fin N, P i.succ (v i) = 1 := by
      rw [← Fintype.prod_sum (fun (i : Fin N) (x : α) => P i.succ x)]
      exact Finset.prod_eq_one fun i _ => hP1 i.succ
    have hmul : ∀ (x : α) (v : Fin N → α), negMulLog (P 0 x * ∏ i : Fin N, P i.succ (v i)) =
        (∏ i : Fin N, P i.succ (v i)) * negMulLog (P 0 x) +
        P 0 x * negMulLog (∏ i : Fin N, P i.succ (v i)) := fun x v => by
      simp only [negMulLog]
      by_cases h1 : P 0 x = 0
      · rw [h1]; ring
      · by_cases h2 : ∏ i : Fin N, P i.succ (v i) = 0
        · rw [h2]; ring
        · rw [log_mul h1 h2]; ring
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hprod_sum, one_mul]
    rw [← Finset.sum_mul, hP1 0, one_mul, Fin.sum_univ_succ, ih (fun i => P i.succ) (fun i => hP1 i.succ)]


private lemma disjoint_or_inf_comp {n N : ℕ} (S : Fin N → Finset (Fin n))
    (E : Fin N → (Fin n → Bool) → Bool) (hE : ∀ e a b, (∀ i ∈ S e, a i = b i) → E e a = E e b)
    (hdisj : ∀ a : Fin N, ∀ b ≠ a, S a ∩ S b = ∅) (a : Fin N) :
    let f := ⨆ b, E b
    totalInfluence (E a) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ) =
      ∑ i ∈ S a, avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0) := by
  intro f; rw [totalInfluence_eq_sum_piv]
  have hper_a : ∀ i ∈ S a, avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0) =
      avg (fun x => if E a x != E a (fl x i) then (1 : ℝ) else 0) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ) := fun i hi => by
    have hpt : ∀ x, (if f x != f (fl x i) then (1 : ℝ) else 0) =
        (if E a x != E a (fl x i) then (1 : ℝ) else 0) * ∏ b ∈ Finset.univ.erase a, if (E b)ᶜ x then (1 : ℝ) else 0 := fun x => by
      have hother : ∀ b ≠ a, E b (fl x i) = E b x := fun b hba => hE b _ _ fun j hj => by
        simp [fl, show j ≠ i from fun h => Finset.notMem_empty i (hdisj a b hba ▸ Finset.mem_inter.mpr ⟨hi, h ▸ hj⟩)]
      by_cases hall_f : ∀ b ∈ Finset.univ.erase a, E b x = false
      · have hprod1 : (∏ b ∈ Finset.univ.erase a, if (E b)ᶜ x then (1 : ℝ) else 0) = 1 :=
          Finset.prod_eq_one fun b hb => by simp [hall_f b hb]
        have hfx : f x = E a x := by
          dsimp [f]; rw [iSup_apply]; refine le_antisymm (iSup_le fun b => ?_) (le_iSup (fun b => E b x) a)
          by_cases hba : b = a <;> [exact hba ▸ le_rfl; (rw [hall_f b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]; exact bot_le)]
        have hffl : f (fl x i) = E a (fl x i) := by
          dsimp [f]; rw [iSup_apply]; refine le_antisymm (iSup_le fun b => ?_) (le_iSup (fun b => E b (fl x i)) a)
          by_cases hba : b = a <;> [exact hba ▸ le_rfl; (rw [hother b hba, hall_f b (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)]; exact bot_le)]
        rw [hfx, hffl, hprod1, mul_one]
      · push Not at hall_f; obtain ⟨b₀, hb₀, hb₀t⟩ := hall_f
        have hb₀_true : E b₀ x = true := by cases h : E b₀ x <;> simp_all
        have hfx : f x = true := by dsimp [f]; rw [iSup_apply]; exact (iSup_bool_eq_true _).mpr ⟨b₀, hb₀_true⟩
        have hffl : f (fl x i) = true := by
          dsimp [f]; rw [iSup_apply]; exact (iSup_bool_eq_true _).mpr ⟨b₀, by rw [hother b₀ (Finset.mem_erase.mp hb₀).1, hb₀_true]⟩
        rw [hfx, hffl, Finset.prod_eq_zero hb₀ (by simp [hb₀_true]), mul_zero]; simp
    simp_rw [hpt]
    have hdisj_a : Disjoint (S a) ((Finset.univ.erase a).biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb => Finset.disjoint_iff_inter_eq_empty.mpr (hdisj a b (Finset.mem_erase.mp hb).1)
    have hdep_a : ∀ x y, (∀ j ∈ S a, x j = y j) →
        (if E a x != E a (fl x i) then (1 : ℝ) else 0) = if E a y != E a (fl y i) then (1 : ℝ) else 0 := fun x y hxy => by
      have h2 : E a (fl x i) = E a (fl y i) := hE a _ _ fun j hj => by
        by_cases hji : j = i
        · subst hji; simp [fl, hxy j hj]
        · simp [fl, hji, hxy j hj]
      rw [hE a x y hxy, h2]
    have hdep_rest : ∀ x y, (∀ j ∈ (Finset.univ.erase a).biUnion S, x j = y j) →
        (∏ b ∈ Finset.univ.erase a, if (E b)ᶜ x then (1 : ℝ) else 0) = ∏ b ∈ Finset.univ.erase a, if (E b)ᶜ y then (1 : ℝ) else 0 := fun x y hxy =>
      Finset.prod_congr rfl fun b hb => by simp only [Pi.compl_apply, hE b x y fun j hj => hxy j (Finset.mem_biUnion.mpr ⟨b, hb, hj⟩)]
    rw [avg_mul_disjoint hdisj_a hdep_a hdep_rest]; congr 1
    rw [avg_prod_disjoint (Finset.univ.erase a) S (fun b _ c _ hbc => Finset.disjoint_iff_inter_eq_empty.mpr (hdisj b c hbc.symm))
      (fun b x => if (E b)ᶜ x then 1 else 0) (fun b _ x y hxy => by simp only [Pi.compl_apply, hE b x y hxy])]
    exact Finset.prod_congr rfl fun b _ => (Zprob_eq_avg _).symm
  rw [← Finset.sum_subset (Finset.subset_univ (S a)) (fun i _ hi => piv_zero_of_notMem (hE a) hi), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => (hper_a i hi).symm

private lemma disjoint_or_inf_sum {n N : ℕ} (S : Fin N → Finset (Fin n))
    (E : Fin N → (Fin n → Bool) → Bool) (hE : ∀ e a b, (∀ i ∈ S e, a i = b i) → E e a = E e b)
    (hdisj : ∀ a : Fin N, ∀ b ≠ a, S a ∩ S b = ∅) :
    let f := ⨆ a, E a
    ∑ a : Fin N, totalInfluence (E a) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ) = totalInfluence f := by
  intro f; simp_rw [disjoint_or_inf_comp S E hE hdisj]; rw [totalInfluence_eq_sum_piv f]
  rw [← Finset.sum_biUnion fun a _ b _ hab => Finset.disjoint_iff_inter_eq_empty.mpr (hdisj a b hab.symm)]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => piv_zero_of_notMem (W := Finset.univ.biUnion S) ?_ hi
  intro x y hxy; simp only [iSup_apply]; congr 1; ext a
  exact hE a x y fun j hj => hxy j (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hj⟩)


theorem thm4b_disjoint_or {n N : ℕ} (S : Fin N → Finset (Fin n))
    (E : Fin N → (Fin n → Bool) → Bool) (hE : ∀ e a b, (∀ i ∈ S e, a i = b i) → E e a = E e b)
    (hdisj : ∀ a : Fin N, ∀ b ≠ a, S a ∩ S b = ∅) :
    let f := ⨆ a, E a
    entB f ≤ (2 + log 16) * totalInfluence f +
      ∑ a : Fin N, (entB (E a) - negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2)) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ) := by
  intro f
  have hdisj' : ∀ a ∈ (Finset.univ : Finset (Fin N)), ∀ b ∈ (Finset.univ : Finset (Fin N)),
      a ≠ b → Disjoint (S a) (S b) := fun a _ b _ hab => Finset.disjoint_iff_inter_eq_empty.mpr (hdisj a b hab.symm)
  let q : Fin N → ℝ := fun a => Zprob ((E a)ᶜ)
  have hq0 : ∀ a, 0 ≤ q a := fun a => Zprob_nonneg _
  have hq1 : ∀ a, q a ≤ 1 := fun a => by
    dsimp [q]; rw [Zprob_eq_avg]; exact (avg_mono fun x => by split_ifs <;> norm_num).trans_eq (avg_const 1)
  have hspec_nn : ∀ g : (Fin n → Bool) → Bool, 0 ≤ entB g - negMulLog (S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2) := fun g => by
    have hsp := Finset.add_sum_erase Finset.univ (fun T : Finset (Fin n) => negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2)) (Finset.mem_univ ∅)
    rw [show entB g - negMulLog (S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2) = ∑ T ∈ Finset.univ.erase ∅, negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2) by unfold entB; linarith]
    refine Finset.sum_nonneg fun T _ => negMulLog_nonneg (sq_nonneg _) ?_
    rw [← parseval_bool g]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ T)
  by_cases hq_zero : ∃ a : Fin N, q a = 0
  · obtain ⟨a₀, ha₀⟩ := hq_zero
    have hEa_true : ∀ x, E a₀ x = true := fun x => by
      by_contra h
      have hff : (E a₀)ᶜ x = true := by simp only [Pi.compl_apply]; cases h0 : E a₀ x <;> simp_all
      have hpos : 0 < q a₀ := by
        dsimp [q]; rw [Zprob_eq_avg]; unfold avg; refine mul_pos (by positivity) ?_
        calc (0 : ℝ) < 1 := by norm_num
          _ = (if (E a₀)ᶜ x then (1 : ℝ) else 0) := by simp [hff]
          _ ≤ _ := Finset.single_le_sum (f := fun y => if (E a₀)ᶜ y then (1 : ℝ) else 0) (fun y _ => by split_ifs <;> norm_num) (Finset.mem_univ x)
      linarith
    have hf_true : f = fun _ => true := funext fun x => by
      dsimp [f]; rw [iSup_apply]; exact (iSup_bool_eq_true _).mpr ⟨a₀, hEa_true x⟩
    rw [hf_true, entB_const]
    exact add_nonneg (mul_nonneg (by linarith [log_pos (by norm_num : (1 : ℝ) < 16)]) (totalInfluence_nonneg _))
      (Finset.sum_nonneg fun a _ => mul_nonneg (hspec_nn _) (Finset.prod_nonneg fun b _ => hq0 b))
  push Not at hq_zero
  have hq_pos : ∀ a, 0 < q a := fun a => lt_of_le_of_ne (hq0 a) (Ne.symm (hq_zero a))
  have hnot_f : ∀ x, (if f x then (0 : ℝ) else 1) = ∏ a : Fin N, if E a x then (0 : ℝ) else 1 := fun x => by
    cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]; symm
      have hfx' : (⨆ a, E a x) = false := by dsimp [f] at hfx; rwa [iSup_apply] at hfx
      exact Finset.prod_eq_one fun a _ => by simp [(iSup_bool_eq_false _).mp hfx' a]
    · simp only [↓reduceIte]
      have hfx' : (⨆ a, E a x) = true := by dsimp [f] at hfx; rwa [iSup_apply] at hfx
      obtain ⟨a, ha⟩ := (iSup_bool_eq_true _).mp hfx'
      symm; exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
  set Q : ℝ := ∏ a : Fin N, q a
  have hQ_pos : 0 < Q := Finset.prod_pos fun a _ => hq_pos a
  have hQ_le1 : Q ≤ 1 := Finset.prod_le_one (fun a _ => hq0 a) (fun a _ => hq1 a)
  have hZfc : Zprob (fᶜ) = Q := by
    rw [Zprob_eq_avg]
    have hfc : (fun x => if (fᶜ) x then (1 : ℝ) else 0) = fun x => ∏ a : Fin N, if (E a)ᶜ x then (1 : ℝ) else 0 := funext fun x => by
      have h1 : (if (fᶜ) x then (1 : ℝ) else 0) = if f x then 0 else 1 := by simp only [Pi.compl_apply, bool_compl_eq_true]; cases f x <;> simp
      have h2 : ∀ a, (if (E a)ᶜ x then (1 : ℝ) else 0) = if E a x then 0 else 1 := fun a => by simp only [Pi.compl_apply, bool_compl_eq_true]; cases E a x <;> simp
      rw [h1]; simp_rw [h2]; exact hnot_f x
    rw [hfc, avg_prod_disjoint Finset.univ S hdisj' (fun a x => if (E a)ᶜ x then 1 else 0)
      (fun a _ x y hxy => by simp only [Pi.compl_apply, hE a x y hxy])]
    exact Finset.prod_congr rfl fun a _ => (Zprob_eq_avg _).symm
  have hchi0 : ∀ x : Fin n → Bool, chi ∅ x = 1 := fun x => by unfold chi; simp
  have hEa_empty : ∀ a, S_wpc_entropy_influence_conjecture.fourier (E a) ∅ = 2 * q a - 1 := fun a => by
    rw [fourier_eq_fh_bool]; unfold fh
    have hpt : (fun x => sgn (E a x) * chi ∅ x) = fun x => 2 * (if (E a)ᶜ x then (1 : ℝ) else 0) - 1 := funext fun x => by
      rw [hchi0 x, mul_one]; simp only [Pi.compl_apply, bool_compl_eq_true]; cases E a x <;> norm_num [sgn]
    rw [hpt, avg_sub, avg_const_mul, avg_const, ← Zprob_eq_avg]
  have hVar_Ea : ∀ a, ∑ U ∈ (S a).powerset.erase ∅, S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 = 4 * q a * (1 - q a) := fun a => by
    have hpow : ∑ U ∈ (S a).powerset, S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 = 1 := by
      rw [← parseval_bool (E a)]
      exact Finset.sum_subset (Finset.subset_univ _) fun U _ hU => by
        rw [fourier_zero_of_dep (hE a) (by rwa [Finset.mem_powerset] at hU), zero_pow two_ne_zero]
    have hsp := Finset.add_sum_erase (S a).powerset (fun U => S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2) (Finset.empty_mem_powerset (S a))
    rw [hEa_empty a] at hsp; linarith
  let Pa : Fin N → Finset (Fin n) → ℝ := fun a U =>
    if U ⊆ S a then if U = ∅ then q a else S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 / (4 * q a) else 0
  have hPa1 : ∀ a, ∑ U : Finset (Fin n), Pa a U = 1 := fun a => by
    rw [← Finset.sum_subset (Finset.subset_univ (S a).powerset) (fun U _ hU => by dsimp [Pa]; rw [Finset.mem_powerset] at hU; simp [hU]),
      ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (S a))]
    have hrest : ∑ U ∈ (S a).powerset.erase ∅, Pa a U = 1 - q a := by
      rw [Finset.sum_congr rfl fun U hU => show Pa a U = S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 / (4 * q a) by
        simp [Pa, Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU), (Finset.mem_erase.mp hU).1],
        ← Finset.sum_div, hVar_Ea a]; field_simp [(hq_pos a).ne']
    simp only [Pa, Finset.empty_subset, ↓reduceIte]; rw [hrest]; ring
  let W_all := Finset.univ.biUnion S
  have hf_dep : ∀ x y, (∀ i ∈ W_all, x i = y i) → f x = f y := fun x y hxy => by
    dsimp [f]; simp only [iSup_apply]; congr 1; ext a
    exact hE a x y fun i hi => hxy i (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hi⟩)
  have hf_sq : ∀ T : Finset (Fin n), T ≠ ∅ → T ⊆ W_all → S_wpc_entropy_influence_conjecture.fourier f T ^ 2 = 4 * Q * ∏ a : Fin N, Pa a (T ∩ S a) := fun T hTne hTW => by
    rw [fourier_eq_fh_bool]
    have hfh : fh (fun x => sgn (f x)) T = 2 * avg (fun x => (if f x then (0 : ℝ) else 1) * chi T x) := by
      unfold fh; rw [show (fun x => sgn (f x) * chi T x) = fun x => 2 * ((if f x then (0 : ℝ) else 1) * chi T x) - chi T x from
        funext fun x => by
          cases f x
          · simp only [sgn, Bool.false_eq_true, ↓reduceIte]; ring
          · simp only [sgn, ↓reduceIte]; ring,
        avg_sub, avg_const_mul, avg_chi, if_neg hTne, sub_zero]
    have hchi_T : ∀ x, chi T x = ∏ a : Fin N, chi (T ∩ S a) x := fun x => by
      unfold chi
      have hbiU : Finset.univ.biUnion (fun a : Fin N => T ∩ S a) = T := by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (hTW h); ⟨a, h, ha⟩⟩
      conv_lhs => rw [← hbiU]
      exact Finset.prod_biUnion fun a _ b _ hab =>
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hdisj' a (Finset.mem_univ a) b (Finset.mem_univ b) hab)
    have havg_f : avg (fun x => (if f x then (0 : ℝ) else 1) * chi T x) =
        ∏ a : Fin N, avg (fun x => (if E a x then (0 : ℝ) else 1) * chi (T ∩ S a) x) := by
      rw [show (fun x => (if f x then (0 : ℝ) else 1) * chi T x) = fun x => ∏ a : Fin N, ((if E a x then (0 : ℝ) else 1) * chi (T ∩ S a) x) from
        funext fun x => by rw [hnot_f x, hchi_T x, Finset.prod_mul_distrib]]
      exact avg_prod_disjoint Finset.univ S hdisj' (fun a x => (if E a x then (0 : ℝ) else 1) * chi (T ∩ S a) x)
        (fun a _ x y hxy => by rw [hE a x y hxy]; congr 1; exact Finset.prod_congr rfl fun i hi => by rw [hxy i (Finset.mem_inter.mp hi).2])
    have hfac : ∀ a : Fin N, avg (fun x => (if E a x then (0 : ℝ) else 1) * chi (T ∩ S a) x) ^ 2 = q a * Pa a (T ∩ S a) := fun a => by
      dsimp [Pa]; rw [if_pos Finset.inter_subset_right]
      by_cases hU : T ∩ S a = ∅
      · rw [if_pos hU, hU, show avg (fun x => (if E a x then (0 : ℝ) else 1) * chi ∅ x) = q a by
          dsimp [q]; rw [Zprob_eq_avg]; refine congrArg avg (funext fun x => ?_)
          rw [hchi0 x, mul_one]; simp only [Pi.compl_apply, bool_compl_eq_true]; cases E a x <;> norm_num]; ring
      · rw [if_neg hU]
        have h1 : avg (fun x => (if E a x then (0 : ℝ) else 1) * chi (T ∩ S a) x) = S_wpc_entropy_influence_conjecture.fourier (E a) (T ∩ S a) / 2 := by
          rw [fourier_eq_fh_bool]; unfold fh
          rw [show (fun x => (if E a x then (0 : ℝ) else 1) * chi (T ∩ S a) x) =
            fun x => (1 / 2 : ℝ) * chi (T ∩ S a) x + (1 / 2 : ℝ) * (sgn (E a x) * chi (T ∩ S a) x) from
            funext fun x => by
              cases E a x
              · simp only [sgn, Bool.false_eq_true, ↓reduceIte]; ring
              · simp only [sgn, ↓reduceIte]; ring,
            avg_add, avg_const_mul, avg_const_mul, avg_chi, if_neg hU]; ring
        rw [h1]; field_simp [(hq_pos a).ne']; ring
    rw [hfh, havg_f, mul_pow, ← Finset.prod_pow]; simp_rw [hfac, Finset.prod_mul_distrib]; dsimp [Q]; ring
  let R : Finset (Fin n) → ℝ := fun T => ∏ a : Fin N, Pa a (T ∩ S a)
  have hR_empty : R ∅ = Q := Finset.prod_congr rfl fun a _ => by simp [Pa]
  let eR : {T : Finset (Fin n) // T ∈ W_all.powerset} ≃ ((a : Fin N) → {U : Finset (Fin n) // U ∈ (S a).powerset}) :=
    { toFun := fun T a => ⟨T.1 ∩ S a, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      invFun := fun u => ⟨Finset.univ.biUnion (fun a => (u a).1), Finset.mem_powerset.mpr fun i hi => by
        obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hi
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_powerset.mp (u a).2 ha⟩⟩
      left_inv := fun T => Subtype.ext <| by
        ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        exact ⟨fun ⟨_, h, _⟩ => h, fun h => let ⟨a, _, ha⟩ := Finset.mem_biUnion.mp (Finset.mem_powerset.mp T.2 h); ⟨a, h, ha⟩⟩
      right_inv := fun u => by
        ext a i; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨b, hbu⟩, hiSa⟩ => by
          by_cases hba : b = a
          · exact hba ▸ hbu
          · exact (Finset.notMem_empty i (hdisj a b hba ▸ Finset.mem_inter.mpr ⟨hiSa, Finset.mem_powerset.mp (u b).2 hbu⟩)).elim,
          fun hau => ⟨⟨a, hau⟩, Finset.mem_powerset.mp (u a).2 hau⟩⟩ }
  have hR_sum : ∑ T ∈ W_all.powerset, R T = 1 := by
    rw [← Finset.sum_attach W_all.powerset]
    change ∑ T : {T : Finset (Fin n) // T ∈ W_all.powerset}, R T.1 = 1
    rw [Fintype.sum_equiv eR (fun T => R T.1) (fun u => ∏ a : Fin N, Pa a (u a).1) (fun _ => rfl),
      ← Fintype.prod_sum (fun a (U : {U : Finset (Fin n) // U ∈ (S a).powerset}) => Pa a U.1)]
    refine Finset.prod_eq_one fun a _ => ?_
    have hsum_a : ∑ U : {U : Finset (Fin n) // U ∈ (S a).powerset}, Pa a U.1 = ∑ U ∈ (S a).powerset, Pa a U :=
      Finset.sum_attach (S a).powerset (Pa a)
    rw [hsum_a, ← hPa1 a]
    exact Finset.sum_subset (Finset.subset_univ _) fun U _ hU => by dsimp [Pa]; rw [Finset.mem_powerset] at hU; simp [hU]
  have hHR : ∑ T ∈ W_all.powerset, negMulLog (R T) = ∑ a : Fin N, ∑ U : Finset (Fin n), negMulLog (Pa a U) := by
    have h1 : ∑ T ∈ W_all.powerset, negMulLog (R T) = ∑ u : (Fin N → Finset (Fin n)), negMulLog (∏ a : Fin N, Pa a (u a)) := by
      rw [← Finset.sum_attach W_all.powerset]
      change ∑ T : {T : Finset (Fin n) // T ∈ W_all.powerset}, negMulLog (R T.1) = _
      rw [Fintype.sum_equiv eR (fun T => negMulLog (R T.1)) (fun u => negMulLog (∏ a : Fin N, Pa a (u a).1)) (fun _ => rfl)]
      symm
      refine Finset.sum_bij_ne_zero (fun u _ hu0 a => ⟨u a, by
        by_contra hnot; apply hu0
        rw [Finset.prod_eq_zero (Finset.mem_univ a) (by dsimp [Pa]; rw [Finset.mem_powerset] at hnot; simp [hnot]), negMulLog_zero]⟩)
        (fun _ _ _ => Finset.mem_univ _) (fun _ _ _ _ _ _ h => funext fun a => congrArg (fun f => (f a).1) h)
        (fun v _ hv0 => ⟨fun a => (v a).1, Finset.mem_univ _, hv0, funext fun _ => rfl⟩) (fun _ _ _ => rfl)
    rw [h1, prod_ent_add_fin N Pa hPa1]
  have hHspec_f : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), negMulLog (S_wpc_entropy_influence_conjecture.fourier f T ^ 2) ≤
      4 * negMulLog Q + 4 * Q * ∑ a : Fin N, ∑ U : Finset (Fin n), negMulLog (Pa a U) := by
    have hsub : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), negMulLog (S_wpc_entropy_influence_conjecture.fourier f T ^ 2) =
        ∑ T ∈ W_all.powerset.erase ∅, negMulLog (4 * Q * R T) := by
      rw [show ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), negMulLog (S_wpc_entropy_influence_conjecture.fourier f T ^ 2) =
          ∑ T ∈ W_all.powerset.erase ∅, negMulLog (S_wpc_entropy_influence_conjecture.fourier f T ^ 2) from (Finset.sum_subset
        (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun T hT hTnot => by
          rw [fourier_zero_of_dep hf_dep fun hsub => hTnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hT).1, Finset.mem_powerset.mpr hsub⟩),
            zero_pow two_ne_zero, negMulLog_zero]).symm]
      exact Finset.sum_congr rfl fun T hT => by rw [hf_sq T (Finset.mem_erase.mp hT).1 (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT))]
    rw [hsub, Finset.sum_congr rfl fun T _ => show negMulLog (4 * Q * R T) = 4 * Q * negMulLog (R T) + R T * negMulLog (4 * Q) by
      unfold negMulLog; by_cases hRT : R T = 0 <;> [rw [hRT]; rw [log_mul (by linarith) hRT]] <;> ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hR_ne : ∑ T ∈ W_all.powerset.erase ∅, R T = 1 - Q := by
      have h := Finset.add_sum_erase W_all.powerset R (Finset.empty_mem_powerset W_all); rw [hR_empty] at h; linarith
    have hHR_ne : ∑ T ∈ W_all.powerset.erase ∅, negMulLog (R T) =
        (∑ a : Fin N, ∑ U : Finset (Fin n), negMulLog (Pa a U)) - negMulLog Q := by
      have h := Finset.add_sum_erase W_all.powerset (fun T => negMulLog (R T)) (Finset.empty_mem_powerset W_all)
      rw [hR_empty, hHR] at h; linarith
    rw [hR_ne, hHR_ne]
    have hrem : (1 - Q) * negMulLog (4 * Q) - 4 * Q * negMulLog Q ≤ 4 * negMulLog Q := by
      simp only [negMulLog]; rw [log_mul (by norm_num) hQ_pos.ne']
      have h1 : 0 ≤ 4 * Q * (1 - Q) * log 4 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hQ_pos.le) (by linarith)) (log_nonneg (by norm_num))
      have h2 : 8 * Q ^ 2 * log Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg Q)) (log_nonpos hQ_pos.le hQ_le1)
      linarith
    linarith
  have hPa_bd : ∀ a : Fin N, 4 * q a * (∑ U : Finset (Fin n), negMulLog (Pa a U)) ≤
      (entB (E a) - negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2)) + (1 + 2 * log 2) * totalInfluence (E a) := fun a => by
    have hsum_pow : ∑ U : Finset (Fin n), negMulLog (Pa a U) =
        negMulLog (q a) + ∑ U ∈ (S a).powerset.erase ∅, negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 / (4 * q a)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (S a).powerset) (fun U _ hU => by dsimp [Pa]; rw [Finset.mem_powerset] at hU; simp [hU]),
        ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset (S a))]
      simp only [Pa, Finset.empty_subset, ↓reduceIte]; congr 1
      exact Finset.sum_congr rfl fun U hU => by simp [Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU), (Finset.mem_erase.mp hU).1]
    rw [hsum_pow, mul_add, Finset.mul_sum]
    have h4q : (4 * q a : ℝ) ≠ 0 := by linarith [hq_pos a]
    rw [Finset.sum_congr rfl fun U _ => show 4 * q a * negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 / (4 * q a)) =
      negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2) + S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 * log (4 * q a) by
        unfold negMulLog; by_cases hp : S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2 = 0
        · rw [hp]; ring
        · rw [log_div hp h4q]; field_simp [(hq_pos a).ne']; ring,
      Finset.sum_add_distrib, ← Finset.sum_mul, hVar_Ea a]
    have hHspec_a : ∑ U ∈ (S a).powerset.erase ∅, negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) U ^ 2) =
        entB (E a) - negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2) := by
      rw [Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun T hT hTnot => by
        rw [fourier_zero_of_dep (hE a) fun hsub => hTnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hT).1, Finset.mem_powerset.mpr hsub⟩),
          zero_pow two_ne_zero, negMulLog_zero]]
      have hsp := Finset.add_sum_erase Finset.univ (fun T : Finset (Fin n) => negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) T ^ 2)) (Finset.mem_univ ∅)
      unfold entB; linarith
    rw [hHspec_a]
    have h12q : (1 - 2 * q a) * log (q a) ≤ 1 - q a := by
      by_cases hhalf : q a ≤ 1 / 2
      · linarith [hq1 a, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - 2 * q a) (log_nonpos (hq_pos a).le (hq1 a))]
      · have hinv : -log (q a) ≤ (1 - q a) / q a := by
          have h := log_le_sub_one_of_pos (inv_pos.mpr (hq_pos a)); rw [log_inv] at h
          rw [show (q a)⁻¹ - 1 = (1 - q a) / q a by field_simp [(hq_pos a).ne']] at h; linarith
        have hmul := mul_le_mul_of_nonneg_left hinv (by linarith : 0 ≤ 2 * q a - 1)
        have hsub : (1 - q a) - (2 * q a - 1) * ((1 - q a) / q a) = (1 - q a) ^ 2 / q a := by field_simp [(hq_pos a).ne']; ring
        have hnn : 0 ≤ (1 - q a) ^ 2 / q a := div_nonneg (sq_nonneg _) (hq_pos a).le
        linarith
    have hlog4 : log (4 * q a) = 2 * log 2 + log (q a) := by
      rw [log_mul (by norm_num) (hq_pos a).ne', show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
    have hvar_bd : 4 * q a * (1 - q a) ≤ totalInfluence (E a) := by have h := var_le_totalInfluence (E a); rw [hEa_empty a] at h; linarith
    have h4q_eq : 4 * q a * negMulLog (q a) + 4 * q a * (1 - q a) * log (4 * q a) =
        2 * log 2 * (4 * q a * (1 - q a)) + 4 * q a * ((1 - 2 * q a) * log (q a)) := by rw [hlog4]; unfold negMulLog; ring
    have h4q_le : 4 * q a * negMulLog (q a) + 4 * q a * (1 - q a) * log (4 * q a) ≤ (1 + 2 * log 2) * (4 * q a * (1 - q a)) := by
      rw [h4q_eq]; linarith [mul_le_mul_of_nonneg_left h12q (by linarith [hq_pos a] : 0 ≤ 4 * q a)]
    linarith [h4q_le.trans (mul_le_mul_of_nonneg_left hvar_bd (by linarith [log_pos one_lt_two]))]
  have h4Q_sum : 4 * Q * ∑ a : Fin N, ∑ U : Finset (Fin n), negMulLog (Pa a U) ≤
      (1 + 2 * log 2) * totalInfluence f +
        ∑ a : Fin N, (entB (E a) - negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2)) * ∏ b ∈ Finset.univ.erase a, q b := by
    rw [Finset.mul_sum]
    calc ∑ a : Fin N, 4 * Q * ∑ U : Finset (Fin n), negMulLog (Pa a U)
        ≤ ∑ a : Fin N, ((entB (E a) - negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2)) * (∏ b ∈ Finset.univ.erase a, q b) +
            (1 + 2 * log 2) * (totalInfluence (E a) * ∏ b ∈ Finset.univ.erase a, q b)) := Finset.sum_le_sum fun a _ => by
          have hQ_fac := (Finset.mul_prod_erase Finset.univ q (Finset.mem_univ a)).symm
          have hmul := mul_le_mul_of_nonneg_right (hPa_bd a) (Finset.prod_nonneg (s := Finset.univ.erase a) fun b _ => hq0 b)
          calc 4 * Q * ∑ U : Finset (Fin n), negMulLog (Pa a U)
              = 4 * q a * (∑ U : Finset (Fin n), negMulLog (Pa a U)) * ∏ b ∈ Finset.univ.erase a, q b := by dsimp only [Q]; rw [hQ_fac]; ring
            _ ≤ _ := hmul.trans_eq (by ring)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, disjoint_or_inf_sum S E hE hdisj]; ring
  have hharper : 4 * negMulLog Q ≤ (2 * log 2) * totalInfluence f := by
    have h := harper_cube n (fᶜ); rw [hZfc, totalInfluence_compl] at h; linarith
  have hY_split := (Finset.add_sum_erase Finset.univ (fun T : Finset (Fin n) => negMulLog (S_wpc_entropy_influence_conjecture.fourier f T ^ 2)) (Finset.mem_univ ∅)).symm
  have hlog16 : log 16 = 4 * log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; ring
  have hzero := (negMulLog_empty_le_var f).trans (var_le_totalInfluence f)
  dsimp only [q] at h4Q_sum
  have hent_f : entB f = ∑ T : Finset (Fin n), negMulLog (S_wpc_entropy_influence_conjecture.fourier f T ^ 2) := rfl
  rw [hent_f, hY_split, hlog16]; linarith

private def restr {n : ℕ} (f : (Fin n → Bool) → Bool) (B : Finset (Fin n))
    (z x : Fin n → Bool) : Bool :=
  f (fun i => if i ∈ B then x i else z i)

private lemma restr_update_mem {n : ℕ} (f : (Fin n → Bool) → Bool) (B : Finset (Fin n))
    (z x : Fin n → Bool) {i : Fin n} (hi : i ∈ B) (b : Bool) :
    restr f B z (Function.update x i b) = restr f (B.erase i) (Function.update z i b) x := by
  unfold restr; congr 1; ext j
  by_cases hji : j = i
  · subst hji; simp [hi]
  · simp [hji]

private lemma avg_restr_pair {n : ℕ} (B : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) :
    avg (fun z => avg (fun x => g (fun i => if i ∈ B then x i else z i))) = avg g := by
  let mix : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) :=
    fun z x i => if i ∈ B then x i else z i
  have hsum : ∑ p : (Fin n → Bool) × (Fin n → Bool), g (mix p.1 p.2) =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), g p.1 := by
    refine Finset.sum_bij (fun p _ => (mix p.1 p.2, mix p.2 p.1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p _ q _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      apply Prod.ext <;> ext i
      · by_cases hi : i ∈ B
        · have := congrFun h2 i; simpa [mix, hi] using this
        · have := congrFun h1 i; simpa [mix, hi] using this
      · by_cases hi : i ∈ B
        · have := congrFun h1 i; simpa [mix, hi] using this
        · have := congrFun h2 i; simpa [mix, hi] using this
    · intro q _
      refine ⟨(mix q.1 q.2, mix q.2 q.1), Finset.mem_univ _, ?_⟩
      apply Prod.ext <;> ext i <;> by_cases hi : i ∈ B <;> simp [mix, hi]
    · intro _ _; rfl
  have hlhs : avg (fun z => avg (fun x => g (mix z x))) =
      ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ p : (Fin n → Bool) × (Fin n → Bool), g (mix p.1 p.2) := by
    unfold avg; rw [Fintype.sum_prod_type, ← Finset.mul_sum]; ring
  have hrhs : avg g = ((2 : ℝ)⁻¹ ^ n) ^ 2 *
      ∑ p : (Fin n → Bool) × (Fin n → Bool), g p.1 := by
    unfold avg; rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [inv_pow]; field_simp [h2.ne']
  rw [hlhs, hrhs, hsum]

private lemma avg_restr_piv_coord {n : ℕ} (f : (Fin n → Bool) → Bool) (B : Finset (Fin n)) (i : Fin n) :
    avg (fun z => avg (fun x => if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0)) =
      if i ∈ B then avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0) else 0 := by
  by_cases hi : i ∈ B
  · rw [if_pos hi]
    have hpt : ∀ z x, (if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0) =
        (if f (fun j => if j ∈ B then x j else z j) != f (fl (fun j => if j ∈ B then x j else z j) i) then (1 : ℝ) else 0) := fun z x => by
      have hfl : (fun j => if j ∈ B then fl x i j else z j) =
          fl (fun j => if j ∈ B then x j else z j) i := by
        ext j; by_cases hji : j = i
        · subst hji; simp [fl, hi]
        · simp [fl, hji]
      unfold restr; rw [hfl]
    simp_rw [hpt]
    exact avg_restr_pair B (fun y => if f y != f (fl y i) then (1 : ℝ) else 0)
  · rw [if_neg hi]
    have hpt : ∀ z x, restr f B z (fl x i) = restr f B z x := fun z x => by
      unfold restr; congr 1; ext j
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [fl, hji]
    have h0 : ∀ z x, (if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0) = 0 := fun z x => by
      rw [hpt z x]; simp
    simp_rw [h0]; unfold avg; simp

private lemma single_coord_peel_bool {n : ℕ} (g : (Fin n → Bool) → Bool) (i : Fin n) :
    entB g - (entB (fun x => g (Function.update x i false)) +
      entB (fun x => g (Function.update x i true))) / 2 ≤
      (entB g - ∑ T : Finset (Fin n) with i ∉ T,
        negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2 +
          S_wpc_entropy_influence_conjecture.fourier g (insert i T) ^ 2)) +
      2 * ∑ T : Finset (Fin n) with i ∈ T, S_wpc_entropy_influence_conjecture.fourier g T ^ 2 := by
  let g0 : (Fin n → Bool) → Bool := fun x => g (Function.update x i false)
  let g1 : (Fin n → Bool) → Bool := fun x => g (Function.update x i true)
  have hdep0 : ∀ a b, (∀ j ∈ Finset.univ.erase i, a j = b j) → g0 a = g0 b := fun a b hab => by
    dsimp [g0]; congr 1; ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hab j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
  have hdep1 : ∀ a b, (∀ j ∈ Finset.univ.erase i, a j = b j) → g1 a = g1 b := fun a b hab => by
    dsimp [g1]; congr 1; ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hab j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
  have hfg0 : ∀ T : Finset (Fin n), i ∉ T →
      S_wpc_entropy_influence_conjecture.fourier g0 T =
        S_wpc_entropy_influence_conjecture.fourier g T +
          S_wpc_entropy_influence_conjecture.fourier g (insert i T) := fun T hiT => by
    simp_rw [fourier_eq_fh_bool]; unfold fh
    rw [← avg_add]
    have hpt : ∀ x, sgn (g x) * chi T x + sgn (g x) * chi (insert i T) x =
        if x i = false then 2 * (sgn (g x) * chi T x) else 0 := fun x => by
      have hchi : chi (insert i T) x = sgn (x i) * chi T x := by
        unfold chi; rw [Finset.prod_insert hiT]
      rw [hchi]; cases hx : x i
      · rw [show sgn false = 1 by rfl, if_pos rfl]; ring
      · rw [show sgn true = -1 by rfl, if_neg (by decide)]; ring
    simp_rw [hpt]
    have hpair : ∀ x, sgn (g0 x) * chi T x =
        ((if x i = false then 2 * (sgn (g x) * chi T x) else 0) +
         (if fl x i i = false then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) / 2 := fun x => by
      have hchi_fl : chi T (fl x i) = chi T x := by rw [chi_flip T x i, if_neg hiT]
      rw [hchi_fl]
      cases hx : x i
      · have hu0 : Function.update x i false = x := by ext k; by_cases hk : k = i <;> simp [hk, hx]
        have hfl_t : fl x i i = true := by simp [fl, hx]
        dsimp [g0]; rw [hu0, hfl_t]; simp
      · have hu0 : Function.update x i false = fl x i := by ext k; by_cases hk : k = i <;> simp [fl, hk, hx]
        have hfl_f : fl x i i = false := by simp [fl, hx]
        dsimp [g0]; rw [hu0, hfl_f]; simp
    simp_rw [hpair]
    have hsp : avg (fun x => ((if x i = false then 2 * (sgn (g x) * chi T x) else 0) +
          (if fl x i i = false then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) / 2) =
        (1 / 2 : ℝ) * (avg (fun x => if x i = false then 2 * (sgn (g x) * chi T x) else 0) +
          avg (fun x => if fl x i i = false then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) := by
      rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
    rw [hsp, avg_flip i (fun x => if x i = false then 2 * (sgn (g x) * chi T x) else 0)]; ring
  have hfg1 : ∀ T : Finset (Fin n), i ∉ T →
      S_wpc_entropy_influence_conjecture.fourier g1 T =
        S_wpc_entropy_influence_conjecture.fourier g T -
          S_wpc_entropy_influence_conjecture.fourier g (insert i T) := fun T hiT => by
    simp_rw [fourier_eq_fh_bool]; unfold fh
    rw [← avg_sub]
    have hpt : ∀ x, sgn (g x) * chi T x - sgn (g x) * chi (insert i T) x =
        if x i = true then 2 * (sgn (g x) * chi T x) else 0 := fun x => by
      have hchi : chi (insert i T) x = sgn (x i) * chi T x := by
        unfold chi; rw [Finset.prod_insert hiT]
      rw [hchi]; cases hx : x i
      · simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_mul]; ring
      · simp only [sgn, ↓reduceIte, neg_mul, one_mul]; ring
    simp_rw [hpt]
    have hpair : ∀ x, sgn (g1 x) * chi T x =
        ((if x i = true then 2 * (sgn (g x) * chi T x) else 0) +
         (if fl x i i = true then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) / 2 := fun x => by
      have hchi_fl : chi T (fl x i) = chi T x := by rw [chi_flip T x i, if_neg hiT]
      rw [hchi_fl]
      cases hx : x i
      · have hu1 : Function.update x i true = fl x i := by ext k; by_cases hk : k = i <;> simp [fl, hk, hx]
        have hfl_t : fl x i i = true := by simp [fl, hx]
        dsimp [g1]; rw [hu1, hfl_t]; simp
      · have hu1 : Function.update x i true = x := by ext k; by_cases hk : k = i <;> simp [hk, hx]
        have hfl_f : fl x i i = false := by simp [fl, hx]
        dsimp [g1]; rw [hu1, hfl_f]; simp
    simp_rw [hpair]
    have hsp : avg (fun x => ((if x i = true then 2 * (sgn (g x) * chi T x) else 0) +
          (if fl x i i = true then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) / 2) =
        (1 / 2 : ℝ) * (avg (fun x => if x i = true then 2 * (sgn (g x) * chi T x) else 0) +
          avg (fun x => if fl x i i = true then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) := by
      rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
    rw [hsp, avg_flip i (fun x => if x i = true then 2 * (sgn (g x) * chi T x) else 0)]; ring
  have hent0 : entB g0 = ∑ T : Finset (Fin n) with i ∉ T,
      negMulLog ((S_wpc_entropy_influence_conjecture.fourier g T +
        S_wpc_entropy_influence_conjecture.fourier g (insert i T)) ^ 2) := by
    unfold entB
    rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin n) => i ∉ T) Finset.univ)]
    · refine Finset.sum_congr rfl fun T hT => by rw [hfg0 T (Finset.mem_filter.mp hT).2]
    · intro T _ hT
      have hiT : i ∈ T := by by_contra h; exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, h⟩)
      have hnot : ¬T ⊆ Finset.univ.erase i := fun h => (Finset.mem_erase.mp (h hiT)).1 rfl
      rw [fourier_zero_of_dep hdep0 hnot, zero_pow two_ne_zero, negMulLog_zero]
  have hent1 : entB g1 = ∑ T : Finset (Fin n) with i ∉ T,
      negMulLog ((S_wpc_entropy_influence_conjecture.fourier g T -
        S_wpc_entropy_influence_conjecture.fourier g (insert i T)) ^ 2) := by
    unfold entB
    rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin n) => i ∉ T) Finset.univ)]
    · refine Finset.sum_congr rfl fun T hT => by rw [hfg1 T (Finset.mem_filter.mp hT).2]
    · intro T _ hT
      have hiT : i ∈ T := by by_contra h; exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, h⟩)
      have hnot : ¬T ⊆ Finset.univ.erase i := fun h => (Finset.mem_erase.mp (h hiT)).1 rfl
      rw [fourier_zero_of_dep hdep1 hnot, zero_pow two_ne_zero, negMulLog_zero]
  have hcomb : (∑ T : Finset (Fin n) with i ∉ T, negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2 + S_wpc_entropy_influence_conjecture.fourier g (insert i T) ^ 2)) -
      2 * ∑ T : Finset (Fin n) with i ∈ T, S_wpc_entropy_influence_conjecture.fourier g T ^ 2 ≤ (entB g0 + entB g1) / 2 := by
    rw [sum_filter_insert i (fun T => S_wpc_entropy_influence_conjecture.fourier g T ^ 2), hent0, hent1, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_le_sum fun T _ => two_pt_gross_lsi _ _
  change entB g - (entB g0 + entB g1) / 2 ≤ _; linarith

private lemma han_bool_ent {n : ℕ} (g : (Fin n → Bool) → Bool) :
    ∑ i : Fin n, (entB g - ∑ T : Finset (Fin n) with i ∉ T,
      negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2 +
        S_wpc_entropy_influence_conjecture.fourier g (insert i T) ^ 2)) ≤ entB g := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter (fun i => x i = true)
      invFun := fun S i => decide (i ∈ S)
      left_inv := fun x => by ext i; simp
      right_inv := fun S => by ext i; simp }
  let p : (Fin n → Bool) → ℝ := fun x => S_wpc_entropy_influence_conjecture.fourier g (e x) ^ 2
  have hp0 : ∀ x, 0 ≤ p x := fun _ => sq_nonneg _
  have hp1 : ∑ x : Fin n → Bool, p x = 1 := by
    rw [Fintype.sum_equiv e p (fun S => S_wpc_entropy_influence_conjecture.fourier g S ^ 2) (fun _ => rfl)]
    simp_rw [fourier_eq_fh_bool]; rw [parseval]; simp [sgn_sq, avg_const]
  have hhan := han_ineq p hp0 hp1
  have he_eq : ∑ x : Fin n → Bool, negMulLog (p x) = entB g :=
    Fintype.sum_equiv e (fun x => negMulLog (p x))
      (fun S => negMulLog (S_wpc_entropy_influence_conjecture.fourier g S ^ 2)) (fun _ => rfl)
  have hper_i : ∀ i : Fin n,
      ∑ x : Fin n → Bool, negMulLog (p x + p (fl x i)) / 2 =
        ∑ T : Finset (Fin n) with i ∉ T,
          negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2 +
            S_wpc_entropy_influence_conjecture.fourier g (insert i T) ^ 2) := fun i => by
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = false)
      (fun x => negMulLog (p x + p (fl x i)) / 2)).symm
    have hfl_eq : ∀ x : Fin n → Bool, x i = false → e (fl x i) = insert i (e x) := fun x hx => by
      ext j; simp only [e, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [fl, hx]
      · simp [fl, hji]
    have hbij_f : ∑ x : Fin n → Bool with x i = false, negMulLog (p x + p (fl x i)) / 2 =
        (∑ T : Finset (Fin n) with i ∉ T,
          negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2 +
            S_wpc_entropy_influence_conjecture.fourier g (insert i T) ^ 2)) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp [e, hx]
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨e.symm T, ?_, e.apply_symm_apply T⟩
        simp [e, hT]
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        dsimp [p]; rw [hfl_eq x hx]
    have hbij_t : ∑ x : Fin n → Bool with ¬x i = false, negMulLog (p x + p (fl x i)) / 2 =
        ∑ x : Fin n → Bool with x i = false, negMulLog (p x + p (fl x i)) / 2 := by
      refine Finset.sum_bij (fun x _ => fl x i) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        cases hxi : x i <;> simp [fl, hxi] at hx ⊢
      · intro x₁ _ x₂ _ h; have := congrArg (fun z => fl z i) h; simpa [fl_fl] using this
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨fl x i, ?_, fl_fl x i⟩
        simp [fl, hx]
      · intro x _; rw [fl_fl, add_comm]
    rw [hsp, hbij_t, hbij_f]; ring
  rw [he_eq] at hhan
  simp_rw [hper_i] at hhan
  exact hhan

private noncomputable def bernA {n : ℕ} (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) (p : ℝ) : ℝ :=
  ∑ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) * F S

private noncomputable def restrF {n : ℕ} (f : (Fin n → Bool) → Bool) (B : Finset (Fin n)) : ℝ :=
  avg (fun z => entB (restr f B z))

private noncomputable def restrHp {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) : ℝ :=
  bernA Finset.univ (restrF f) p

private lemma hasDerivAt_bernA {n : ℕ} (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) (p : ℝ) :
    HasDerivAt (bernA A F)
      (∑ j ∈ A, bernA (A.erase j) (fun S => F (insert j S) - F S) p) p := by
  have hterm : ∀ S ∈ A.powerset,
      HasDerivAt (fun t : ℝ => t ^ S.card * (1 - t) ^ (A.card - S.card) * F S)
        (((S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) -
          ((A.card - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (A.card - S.card - 1)) * F S) p := fun S _ => by
    have hd1 : HasDerivAt (fun t : ℝ => t ^ S.card) ((S.card : ℝ) * p ^ (S.card - 1)) p :=
      hasDerivAt_pow S.card p
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (A.card - S.card))
        (((A.card - S.card : ℕ) : ℝ) * (1 - p) ^ (A.card - S.card - 1) * (-1)) p := by
      have h1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) p := by
        simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
      exact h1mt.fun_pow (A.card - S.card)
    exact ((hd1.fun_mul hd2).mul_const (F S)).congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have hpos_part : ∑ S ∈ A.powerset, (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) * F S =
      ∑ j ∈ A, ∑ T ∈ (A.erase j).powerset,
        p ^ T.card * (1 - p) ^ ((A.erase j).card - T.card) * F (insert j T) := by
    have h1 : ∀ S ∈ A.powerset,
        (S.card : ℝ) * p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) * F S =
        ∑ j ∈ A, if j ∈ S then p ^ (S.card - 1) * (1 - p) ^ (A.card - S.card) * F S else 0 := fun S hS => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : S ⊆ A := Finset.mem_powerset.mp hS
      have hc : (A.filter (fun j => j ∈ S)).card = S.card := by
        congr 1; ext j; simp; exact fun hj => hsub hj
      rw [hc]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_powerset]; intro k hk
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, hS.1 (Finset.mem_of_mem_erase hk)⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have := congrArg (insert j) heq
      simpa [Finset.insert_erase hS₁.2, Finset.insert_erase hS₂.2] using this
    · intro T hT
      have hsub : T ⊆ A.erase j := Finset.mem_powerset.mp hT
      have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      refine ⟨insert j T, ?_, Finset.erase_insert hjT⟩
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert_self, and_true]
      exact Finset.insert_subset hj (hsub.trans (Finset.erase_subset j A))
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      have hSc : (S.erase j).card = S.card - 1 := Finset.card_erase_of_mem hS.2
      have hAc : (A.erase j).card = A.card - 1 := Finset.card_erase_of_mem hj
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hS.2⟩
      have hle : S.card ≤ A.card := Finset.card_le_card hS.1
      have hsub : (A.erase j).card - (S.erase j).card = A.card - S.card := by rw [hAc, hSc]; omega
      rw [hsub, hSc, Finset.insert_erase hS.2]
  have hneg_part : ∑ S ∈ A.powerset,
        ((A.card - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (A.card - S.card - 1) * F S =
      ∑ j ∈ A, ∑ T ∈ (A.erase j).powerset,
        p ^ T.card * (1 - p) ^ ((A.erase j).card - T.card) * F T := by
    have h1 : ∀ S ∈ A.powerset,
        ((A.card - S.card : ℕ) : ℝ) * p ^ S.card * (1 - p) ^ (A.card - S.card - 1) * F S =
        ∑ j ∈ A, if j ∉ S then p ^ S.card * (1 - p) ^ (A.card - S.card - 1) * F S else 0 := fun S hS => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : S ⊆ A := Finset.mem_powerset.mp hS
      have hc : (A.filter (fun j => j ∉ S)).card = A.card - S.card := by
        rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff_of_subset hsub]
      rw [hc]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_filter]
    have hfeq : A.powerset.filter (fun S => j ∉ S) = (A.erase j).powerset := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro ⟨hSA, hjS⟩ k hk; exact Finset.mem_erase.mpr ⟨fun h => hjS (h ▸ hk), hSA hk⟩
      · intro hS
        exact ⟨hS.trans (Finset.erase_subset j A), fun hjS => (Finset.mem_erase.mp (hS hjS)).1 rfl⟩
    rw [hfeq]; refine Finset.sum_congr rfl fun T _ => ?_
    have hAc : (A.erase j).card = A.card - 1 := Finset.card_erase_of_mem hj
    have hsub : A.card - T.card - 1 = (A.erase j).card - T.card := by rw [hAc]; omega
    rw [hsub]
  simp_rw [sub_mul, Finset.sum_sub_distrib, bernA, mul_sub, Finset.sum_sub_distrib]
  rw [hpos_part, hneg_part]

private lemma bernA_sum_prod {n : ℕ} (A : Finset (Fin n)) (a b : Fin n → ℝ) :
    ∑ S ∈ A.powerset, (∏ i ∈ S, a i) * (∏ i ∈ A \ S, b i) = ∏ i ∈ A, (a i + b i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ S ∈ t.powerset, (∏ i ∈ S, a i) * (∏ i ∈ insert x t \ S, b i) =
          b x * ∑ S ∈ t.powerset, (∏ i ∈ S, a i) * (∏ i ∈ t \ S, b i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
        have hxS : x ∉ S := fun h => hxt (Finset.mem_powerset.mp hS h)
        have hsd : insert x t \ S = insert x (t \ S) := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp [hxS]
          · simp [hyx]
        rw [hsd, Finset.prod_insert (by simp [hxt])]; ring
      have h2 : ∑ S ∈ t.powerset.image (insert x), (∏ i ∈ S, a i) * (∏ i ∈ insert x t \ S, b i) =
          a x * ∑ S ∈ t.powerset, (∏ i ∈ S, a i) * (∏ i ∈ t \ S, b i) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun S hS => ?_
          have hxS : x ∉ S := fun h => hxt (Finset.mem_powerset.mp hS h)
          have hsd : insert x t \ insert x S = t \ S := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hyx : y = x
            · subst hyx; simp [hxt]
            · simp [hyx]
          rw [Finset.prod_insert hxS, hsd]; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have hx1 : x ∉ S₁ := fun h => hxt (Finset.mem_powerset.mp hS₁ h)
          have hx2 : x ∉ S₂ := fun h => hxt (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun C => C.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
      rw [h1, h2, ih, Finset.prod_insert hxt]; ring
    · rw [Finset.disjoint_left]; intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact hxt (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x T))

private lemma bernA_const {n : ℕ} (A : Finset (Fin n)) (p : ℝ) :
    bernA A (fun _ => (1 : ℝ)) p = 1 := by
  unfold bernA
  have h1 : ∀ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) * 1 =
      (∏ _i ∈ S, p) * (∏ _i ∈ A \ S, (1 - p)) := fun S hS => by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), mul_one]
  rw [Finset.sum_congr rfl h1, bernA_sum_prod]
  simp

private lemma bernA_ind_mem {n : ℕ} (A : Finset (Fin n)) {i : Fin n} (hi : i ∈ A) (p : ℝ) :
    bernA A (fun S => if i ∈ S then (1 : ℝ) else 0) p = p := by
  unfold bernA
  have h1 : ∀ S ∈ A.powerset,
      p ^ S.card * (1 - p) ^ (A.card - S.card) * (if i ∈ S then (1 : ℝ) else 0) =
      (∏ j ∈ S, if j = i then p else p) * (∏ j ∈ A \ S, if j = i then (0 : ℝ) else 1 - p) := fun S hS => by
    by_cases hiS : i ∈ S
    · rw [if_pos hiS, mul_one]
      have hA : i ∉ A \ S := by simp [hiS]
      have hL : (∏ j ∈ S, if j = i then p else p) = p ^ S.card := by simp
      have hR : (∏ j ∈ A \ S, if j = i then (0 : ℝ) else 1 - p) = (1 - p) ^ (A.card - S.card) := by
        rw [Finset.prod_congr rfl (fun j hj => if_neg (fun h : j = i => hA (h ▸ hj))), Finset.prod_const,
          Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
      rw [hL, hR]
    · rw [if_neg hiS, mul_zero]
      have hmem : i ∈ A \ S := Finset.mem_sdiff.mpr ⟨hi, hiS⟩
      rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
  rw [Finset.sum_congr rfl h1, bernA_sum_prod, ← Finset.mul_prod_erase _ _ hi]
  have hrest : ∏ j ∈ A.erase i, ((if j = i then p else p) + if j = i then (0 : ℝ) else 1 - p) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hrest, mul_one, if_pos rfl, if_pos rfl, add_zero]


private lemma bernA_sum_mem {n : ℕ} (G : Fin n → Finset (Fin n) → ℝ) (p : ℝ) :
    bernA Finset.univ (fun B => ∑ i ∈ B, G i B) p =
      p * ∑ i : Fin n, bernA (Finset.univ.erase i) (fun B' => G i (insert i B')) p := by
  symm; rw [Finset.mul_sum]; unfold bernA
  have h1 : ∀ i : Fin n, p * ∑ S ∈ (Finset.univ.erase i).powerset,
        p ^ S.card * (1 - p) ^ ((Finset.univ.erase i).card - S.card) * G i (insert i S) =
      ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
        if i ∈ B then p ^ B.card * (1 - p) ^ ((Finset.univ : Finset (Fin n)).card - B.card) * G i B else 0 := fun i => by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ => insert i S) (fun _ _ => by simp) ?_ ?_ ?_
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi1 : i ∉ S₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS₁ h)).1 rfl
      have hi2 : i ∉ S₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS₂ h)).1 rfl
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using congrArg (fun C => C.erase i) heq
    · intro B hB; simp only [Finset.mem_filter, Finset.mem_powerset] at hB
      exact ⟨B.erase i, Finset.mem_powerset.mpr fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩,
        Finset.insert_erase hB.2⟩
    · intro S hS
      have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
      have hc1 : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hiS
      have hc2 : (Finset.univ.erase i).card = (Finset.univ : Finset (Fin n)).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ i)
      have hle : S.card ≤ (Finset.univ.erase i).card := Finset.card_le_card (Finset.mem_powerset.mp hS)
      rw [hc1, pow_succ, show (Finset.univ.erase i).card - S.card = (Finset.univ : Finset (Fin n)).card - (S.card + 1) by rw [hc2]; omega]
      ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1; congr 1; ext i; simp


private lemma restr_russo_margulis {n : ℕ} (f : (Fin n → Bool) → Bool) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    entB f ≤ restrHp f p / p + 2 * log (1 / p) * totalInfluence f := by
  set t := totalInfluence f
  have hF_diff : ∀ (i : Fin n) (B : Finset (Fin n)), i ∉ B →
      restrF f (insert i B) - restrF f B = avg (fun z => entB (restr f (insert i B) z) -
        (entB (fun x => restr f (insert i B) z (Function.update x i false)) +
         entB (fun x => restr f (insert i B) z (Function.update x i true))) / 2) := fun i B hi => by
    have h01 : avg (fun z => (entB (fun x => restr f (insert i B) z (Function.update x i false)) +
        entB (fun x => restr f (insert i B) z (Function.update x i true))) / 2) = avg (fun z => entB (restr f B z)) := by
      have hrew : ∀ (b : Bool) z, entB (fun x => restr f (insert i B) z (Function.update x i b)) = entB (restr f B (Function.update z i b)) :=
        fun b z => congrArg entB (funext fun x => by rw [restr_update_mem f (insert i B) z x (Finset.mem_insert_self i B) b, Finset.erase_insert hi])
      simp_rw [hrew]
      have hpair : ∀ z, (entB (restr f B (Function.update z i false)) + entB (restr f B (Function.update z i true))) / 2 =
          (entB (restr f B z) + entB (restr f B (fl z i))) / 2 := fun z => by
        unfold fl; cases hzi : z i
        · simp [show Function.update z i false = z by ext k; by_cases hk : k = i <;> simp [hk, hzi]]
        · simp [show Function.update z i true = z by ext k; by_cases hk : k = i <;> simp [hk, hzi]]; ring
      simp_rw [hpair]
      rw [show avg (fun z => (entB (restr f B z) + entB (restr f B (fl z i))) / 2) =
        (1 / 2 : ℝ) * (avg (fun z => entB (restr f B z)) + avg (fun z => entB (restr f B (fl z i)))) by
          rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring),
        avg_flip i (fun z => entB (restr f B z))]; ring
    unfold restrF; rw [← h01, ← avg_sub]
  have hB_han : ∀ B : Finset (Fin n),
      (∑ i ∈ B, (restrF f B - restrF f (B.erase i))) - restrF f B ≤
        2 * ∑ i ∈ B, avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0) := fun B => by
    have hpeel : ∀ z, (∑ i ∈ B, (entB (restr f B z) -
        (entB (fun x => restr f B z (Function.update x i false)) + entB (fun x => restr f B z (Function.update x i true))) / 2)) -
        entB (restr f B z) ≤ 2 * ∑ i ∈ B, avg (fun x => if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0) := fun z => by
      let h := restr f B z
      have hsum1 := Finset.sum_le_sum fun i (_ : i ∈ B) => single_coord_peel_bool h i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum1
      have hsub_le : (∑ i ∈ B, (entB h - ∑ T : Finset (Fin n) with i ∉ T, negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2 + S_wpc_entropy_influence_conjecture.fourier h (insert i T) ^ 2))) ≤
          ∑ i : Fin n, (entB h - ∑ T : Finset (Fin n) with i ∉ T, negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2 + S_wpc_entropy_influence_conjecture.fourier h (insert i T) ^ 2)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun i _ _ => ?_
        have hdrop : ∑ T : Finset (Fin n) with i ∉ T, negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2 + S_wpc_entropy_influence_conjecture.fourier h (insert i T) ^ 2) ≤ entB h := by
          have hent_sp : entB h = ∑ T : Finset (Fin n) with i ∉ T, (negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2) + negMulLog (S_wpc_entropy_influence_conjecture.fourier h (insert i T) ^ 2)) := by
            unfold entB; rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => i ∉ T), Finset.sum_add_distrib]
            congr 1; simp only [not_not]; exact sum_filter_insert i (fun T => negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2))
          rw [hent_sp]; refine Finset.sum_le_sum fun T _ => ?_
          rcases (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier h T)).eq_or_lt with h0 | hapos
          · rw [← h0]; simp
          · rcases (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier h (insert i T))).eq_or_lt with h1 | hbpos
            · rw [← h1]; simp
            · unfold negMulLog; nlinarith [log_le_log hapos (by linarith : S_wpc_entropy_influence_conjecture.fourier h T ^ 2 ≤ S_wpc_entropy_influence_conjecture.fourier h T ^ 2 + S_wpc_entropy_influence_conjecture.fourier h (insert i T) ^ 2),
                log_le_log hbpos (by linarith : S_wpc_entropy_influence_conjecture.fourier h (insert i T) ^ 2 ≤ S_wpc_entropy_influence_conjecture.fourier h T ^ 2 + S_wpc_entropy_influence_conjecture.fourier h (insert i T) ^ 2)]
        linarith
      have hinf_eq : ∀ i, (∑ T : Finset (Fin n) with i ∈ T, S_wpc_entropy_influence_conjecture.fourier h T ^ 2) = avg (fun x => if h x != h (fl x i) then (1 : ℝ) else 0) := fun i => by
        simp_rw [fourier_eq_fh_bool]; rw [Finset.sum_filter, ← avg_di_sq_eq_sum (fun x => sgn (h x)) i]
        refine congrArg avg (funext fun x => ?_); unfold di fl; cases hxi : x i
        · rw [show Function.update x i false = x by ext k; by_cases hk : k = i <;> simp [hk, hxi]]
          cases h1 : h x <;> cases h2 : h (Function.update x i true) <;> (simp [h1, h2, sgn]; try norm_num)
        · rw [show Function.update x i true = x by ext k; by_cases hk : k = i <;> simp [hk, hxi]]
          cases h1 : h x <;> cases h2 : h (Function.update x i false) <;> (simp [h1, h2, sgn]; try norm_num)
      simp_rw [hinf_eq] at hsum1; linarith [han_bool_ent h]
    have hlhs : (∑ i ∈ B, (restrF f B - restrF f (B.erase i))) - restrF f B =
        avg (fun z => (∑ i ∈ B, (entB (restr f B z) -
          (entB (fun x => restr f B z (Function.update x i false)) + entB (fun x => restr f B z (Function.update x i true))) / 2)) - entB (restr f B z)) := by
      rw [avg_sub, avg_sum]; congr 1
      refine Finset.sum_congr rfl fun i hi => by have h1 := hF_diff i (B.erase i) (Finset.notMem_erase i B); rwa [Finset.insert_erase hi] at h1
    rw [hlhs]; refine (avg_mono hpeel).trans_eq ?_
    rw [avg_const_mul, avg_sum]; congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [avg_restr_piv_coord f B i, if_pos hi]
  have hode : ∀ u ∈ Set.Icc p 1, u * (∑ i : Fin n, bernA (Finset.univ.erase i) (fun B => restrF f (insert i B) - restrF f B) u) -
      restrHp f u ≤ 2 * u * t := fun u hu => by
    have hreidx := (bernA_sum_mem (fun i B => restrF f B - restrF f (B.erase i)) u).symm
    have hrew : ∀ i : Fin n, bernA (Finset.univ.erase i) (fun B' => restrF f (insert i B') - restrF f ((insert i B').erase i)) u =
        bernA (Finset.univ.erase i) (fun B' => restrF f (insert i B') - restrF f B') u := fun i => by
      unfold bernA
      exact Finset.sum_congr rfl fun B' hB' => by
        dsimp only; rw [Finset.erase_insert fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hB' h)).1 rfl]
    simp_rw [hrew] at hreidx; rw [hreidx]; unfold restrHp bernA; rw [← Finset.sum_sub_distrib]
    have hstep : ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
          (u ^ B.card * (1 - u) ^ ((Finset.univ : Finset (Fin n)).card - B.card) * ∑ i ∈ B, (restrF f B - restrF f (B.erase i)) -
           u ^ B.card * (1 - u) ^ ((Finset.univ : Finset (Fin n)).card - B.card) * restrF f B) ≤
        2 * u * t := by
      calc _ = ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
              u ^ B.card * (1 - u) ^ ((Finset.univ : Finset (Fin n)).card - B.card) *
                ((∑ i ∈ B, (restrF f B - restrF f (B.erase i))) - restrF f B) := Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
              u ^ B.card * (1 - u) ^ ((Finset.univ : Finset (Fin n)).card - B.card) *
                (2 * ∑ i ∈ B, avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hB_han B)
              (mul_nonneg (pow_nonneg (le_trans hp0.le hu.1) _) (pow_nonneg (by linarith [hu.2]) _))
        _ = 2 * bernA Finset.univ (fun B => ∑ i ∈ B, avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0)) u := by
            unfold bernA; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 2 * u * t := by
            rw [bernA_sum_mem]; dsimp [t]; rw [totalInfluence_eq_sum_piv]
            have hconst : ∀ i : Fin n, bernA (Finset.univ.erase i) (fun _ => avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0)) u =
                avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0) := fun i => by
              unfold bernA; rw [← Finset.sum_mul]
              have h1 := bernA_const (Finset.univ.erase i) u; unfold bernA at h1; simp only [mul_one] at h1; rw [h1, one_mul]
            simp_rw [hconst]; ring
    linarith
  let psi : ℝ → ℝ := fun u => restrHp f u / u - 2 * t * log u
  have hdpsi : ∀ u ∈ Set.Icc p 1, HasDerivAt psi (((u * (∑ i : Fin n, bernA (Finset.univ.erase i)
      (fun B => restrF f (insert i B) - restrF f B) u) - restrHp f u) - 2 * u * t) / u ^ 2) u := fun u hu => by
    have hu_pos : 0 < u := lt_of_lt_of_le hp0 hu.1
    exact (((hasDerivAt_bernA Finset.univ (restrF f) u).fun_div (hasDerivAt_id' u) hu_pos.ne').fun_sub
      ((hasDerivAt_log hu_pos.ne').const_mul (2 * t))).congr_deriv (by unfold restrHp; field_simp [hu_pos.ne'])
  have hanti : AntitoneOn psi (Set.Icc p 1) := antitoneOn_of_deriv_nonpos (convex_Icc p 1)
    (fun u hu => (hdpsi u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hdpsi u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by rw [(hdpsi u (interior_subset hu)).deriv]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hode u (interior_subset hu)]) (sq_nonneg u)
  have hle := hanti ⟨le_rfl, hp1⟩ ⟨hp1, le_rfl⟩ hp1
  have hHp1 : restrHp f 1 = entB f := by
    unfold restrHp bernA; rw [Finset.sum_eq_single Finset.univ]
    · simp only [one_pow, one_mul, Nat.sub_self, pow_zero]; unfold restrF
      simp_rw [show ∀ z, entB (restr f Finset.univ z) = entB f from fun z => congrArg entB (funext fun x => by simp [restr])]
      exact avg_const _
    · intro B _ hne
      have hpos : 0 < (Finset.univ : Finset (Fin n)).card - B.card :=
        Nat.sub_pos_of_lt (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B, hne⟩))
      rw [sub_self, zero_pow hpos.ne', mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_powerset.mpr (Finset.subset_univ _))).elim
  dsimp [psi] at hle; rw [hHp1, div_one, log_one, mul_zero, sub_zero] at hle; rw [one_div, log_inv]; linarith


private lemma comp_fei_bound {n : ℕ} (g : (Fin n → Bool) → Bool) (W : Finset (Fin n))
    (hg : ∀ a b, (∀ i ∈ W, a i = b i) → g a = g b) (u : ℕ) (hWu : W.card ≤ u) (hu1 : 1 ≤ u) :
    entB g ≤ (2 * log (u : ℝ) + 5) * totalInfluence g := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  set p₀ : ℝ := 1 / (u : ℝ)
  have hp₀_pos : 0 < p₀ := div_pos one_pos hu_pos
  have hp₀_le1 : p₀ ≤ 1 := (div_le_one hu_pos).mpr (by exact_mod_cast hu1)
  have hrm := restr_russo_margulis g hp₀_pos hp₀_le1
  rw [show 1 / p₀ = (u : ℝ) by dsimp [p₀]; rw [one_div_one_div]] at hrm
  have hpt_ent : ∀ (B : Finset (Fin n)) (z : Fin n → Bool),
      entB (restr g B z) ≤ (1 + 2 * log 2 + ((B ∩ W).card : ℝ) * log 2) * totalInfluence (restr g B z) := fun B z => by
    let h := restr g B z
    have hh_dep : ∀ a b, (∀ i ∈ B ∩ W, a i = b i) → h a = h b := fun a b hab => by
      dsimp [h, restr]; apply hg; intro i hiW
      by_cases hiB : i ∈ B <;> [simp [hiB, hab i (Finset.mem_inter.mpr ⟨hiB, hiW⟩)]; simp [hiB]]
    set q := Zprob h
    have hq0 : 0 ≤ q := Zprob_nonneg h
    have hq1 : q ≤ 1 := by dsimp [q]; rw [Zprob_eq_avg]; exact (avg_mono fun x => by split_ifs <;> norm_num).trans_eq (avg_const 1)
    have h1mq : Zprob (hᶜ) = 1 - q := by
      dsimp [q]; rw [Zprob_eq_avg, Zprob_eq_avg]
      rw [show (fun x => if (hᶜ) x then (1 : ℝ) else 0) = fun x => 1 - if h x then 1 else 0 from
        funext fun x => by simp only [Pi.compl_apply, bool_compl_eq_true]; cases h x <;> norm_num, avg_sub, avg_const]
    have hf0 : S_wpc_entropy_influence_conjecture.fourier h ∅ = 1 - 2 * q := by
      rw [fourier_eq_fh_bool]; unfold fh
      rw [show (fun x => sgn (h x) * chi ∅ x) = fun x => 1 - 2 * (if h x then (1 : ℝ) else 0) from
        funext fun x => by rw [show chi ∅ x = 1 by unfold chi; simp, mul_one]; cases h x <;> norm_num [sgn],
        avg_sub, avg_const, avg_const_mul, ← Zprob_eq_avg]
    set V := 1 - S_wpc_entropy_influence_conjecture.fourier h ∅ ^ 2
    have hV_eq : V = 4 * q * (1 - q) := by dsimp [V]; rw [hf0]; ring
    have hV_nn : 0 ≤ V := by rw [hV_eq]; nlinarith
    have hV_sum : ∑ T ∈ (B ∩ W).powerset.erase ∅, S_wpc_entropy_influence_conjecture.fourier h T ^ 2 = V := by
      have hpow : ∑ T ∈ (B ∩ W).powerset, S_wpc_entropy_influence_conjecture.fourier h T ^ 2 = 1 := by
        rw [← parseval_bool h]
        exact Finset.sum_subset (Finset.subset_univ _) fun T _ hT => by
          rw [fourier_zero_of_dep hh_dep (by rwa [Finset.mem_powerset] at hT), zero_pow two_ne_zero]
      have hsp := Finset.add_sum_erase (B ∩ W).powerset (fun T => S_wpc_entropy_influence_conjecture.fourier h T ^ 2) (Finset.empty_mem_powerset (B ∩ W))
      dsimp [V]; linarith
    have hspec : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2) ≤
        negMulLog V + V * (((B ∩ W).card : ℝ) * log 2) := by
      rw [show ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2) =
          ∑ T ∈ (B ∩ W).powerset.erase ∅, negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2) from (Finset.sum_subset
        (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun T hT hTnot => by
          rw [fourier_zero_of_dep hh_dep fun hsub => hTnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hT).1, Finset.mem_powerset.mpr hsub⟩),
            zero_pow two_ne_zero, negMulLog_zero]).symm]
      rcases hV_nn.eq_or_lt with hV0 | hVpos
      · rw [Finset.sum_eq_zero fun T hT => by
          have hle : S_wpc_entropy_influence_conjecture.fourier h T ^ 2 ≤ V := hV_sum ▸ Finset.single_le_sum (fun _ _ => sq_nonneg _) hT
          rw [show S_wpc_entropy_influence_conjecture.fourier h T ^ 2 = 0 by linarith [sq_nonneg (S_wpc_entropy_influence_conjecture.fourier h T)], negMulLog_zero], ← hV0]; simp
      · set M : ℝ := (2 : ℝ) ^ (B ∩ W).card; have hM_pos : 0 < M := by positivity
        have hcard_le : (((B ∩ W).powerset.erase ∅).card : ℝ) ≤ M := by
          have h1 : ((B ∩ W).powerset.erase ∅).card ≤ 2 ^ (B ∩ W).card :=
            Finset.card_erase_le.trans_eq (Finset.card_powerset _)
          dsimp [M]; exact_mod_cast h1
        have hsum_bd := Finset.sum_le_sum fun T (_ : T ∈ (B ∩ W).powerset.erase ∅) => show
            negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2) ≤ S_wpc_entropy_influence_conjecture.fourier h T ^ 2 * log (M / V) + (V / M - S_wpc_entropy_influence_conjecture.fourier h T ^ 2) by
          set x := S_wpc_entropy_influence_conjecture.fourier h T ^ 2
          rcases (sq_nonneg (S_wpc_entropy_influence_conjecture.fourier h T)).eq_or_lt with hx0 | hxpos
          · have hx0' : x = 0 := hx0.symm
            change negMulLog x ≤ _; rw [hx0']; simp only [negMulLog_zero, zero_mul, zero_add, sub_zero]; positivity
          · have hxp : 0 < x := hxpos
            have hmul := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (div_pos hVpos hM_pos) hxp)) hxp.le
            rw [log_div (div_pos hVpos hM_pos).ne' hxp.ne', log_div hVpos.ne' hM_pos.ne',
              show x * (V / M / x - 1) = V / M - x by field_simp [hxp.ne']] at hmul
            change negMulLog x ≤ x * log (M / V) + (V / M - x)
            rw [log_div hM_pos.ne' hVpos.ne']; unfold negMulLog; linarith
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, hV_sum] at hsum_bd
        have hcard_mul : (((B ∩ W).powerset.erase ∅).card : ℝ) * (V / M) ≤ V :=
          (mul_le_mul_of_nonneg_right hcard_le (div_nonneg hVpos.le hM_pos.le)).trans_eq (mul_div_cancel₀ V hM_pos.ne')
        rw [log_div hM_pos.ne' hVpos.ne', show log M = ((B ∩ W).card : ℝ) * log 2 by dsimp [M]; rw [log_pow], mul_sub] at hsum_bd
        have hV_def : negMulLog V = -(V * log V) := by unfold negMulLog; ring
        linarith [hsum_bd, hcard_mul, hV_def]
    have hV_nml : negMulLog V ≤ (2 * log 2) * totalInfluence h := by
      have hhar1 := harper_cube n h
      have hhar2 := harper_cube n (hᶜ); rw [h1mq, totalInfluence_compl] at hhar2
      have hdecomp : negMulLog V ≤ 4 * (1 - q) * negMulLog q + 4 * q * negMulLog (1 - q) := by
        rw [hV_eq]; rcases hq0.eq_or_lt with hq0' | hqpos
        · rw [← hq0']; simp
        · rcases (sub_nonneg.mpr hq1).eq_or_lt with h1q0 | h1qpos
          · rw [show q = 1 by linarith]; simp
          · unfold negMulLog; rw [log_mul (mul_pos (by norm_num) hqpos).ne' h1qpos.ne', log_mul (by norm_num) hqpos.ne']
            have h4 : 0 ≤ 4 * q * (1 - q) * log 4 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hqpos.le) h1qpos.le) (log_nonneg (by norm_num))
            linarith
      linarith [mul_le_mul_of_nonneg_left hhar1 (by linarith : 0 ≤ 2 * (1 - q)),
        mul_le_mul_of_nonneg_left hhar2 (by linarith : 0 ≤ 2 * q)]
    have hent_sp := (Finset.add_sum_erase Finset.univ (fun T : Finset (Fin n) => negMulLog (S_wpc_entropy_influence_conjecture.fourier h T ^ 2)) (Finset.mem_univ ∅)).symm
    have hmul_V : V * (((B ∩ W).card : ℝ) * log 2) ≤ totalInfluence h * (((B ∩ W).card : ℝ) * log 2) :=
      mul_le_mul_of_nonneg_right (var_le_totalInfluence h) (mul_nonneg (Nat.cast_nonneg (B ∩ W).card) (log_pos one_lt_two).le)
    change entB h ≤ (1 + 2 * log 2 + ((B ∩ W).card : ℝ) * log 2) * totalInfluence h
    unfold entB; rw [hent_sp]
    linarith [negMulLog_empty_le_var h, var_le_totalInfluence h, hspec, hV_nml, hmul_V]
  have hF_bd : ∀ B : Finset (Fin n),
      restrF g B ≤ (1 + 2 * log 2 + ((B ∩ W).card : ℝ) * log 2) *
        ∑ i ∈ B ∩ W, avg (fun x => if g x != g (fl x i) then (1 : ℝ) else 0) := fun B => by
    unfold restrF
    calc avg (fun z => entB (restr g B z))
        ≤ (1 + 2 * log 2 + ((B ∩ W).card : ℝ) * log 2) * avg (fun z => totalInfluence (restr g B z)) :=
          (avg_mono fun z => hpt_ent B z).trans_eq (avg_const_mul _ _)
      _ = _ := by
          congr 1; simp_rw [totalInfluence_eq_sum_piv]; rw [avg_sum]; simp_rw [avg_restr_piv_coord g B]
          rw [← Finset.sum_subset (Finset.subset_univ (B ∩ W))]
          · exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_inter.mp hi).1
          · intro i _ hi; by_cases hiB : i ∈ B
            · rw [if_pos hiB]; exact piv_zero_of_notMem hg fun h => hi (Finset.mem_inter.mpr ⟨hiB, h⟩)
            · rw [if_neg hiB]
  have hE_pair : ∀ i ∈ W, bernA Finset.univ (fun B => if i ∈ B then ((B ∩ W).card : ℝ) else 0) p₀ ≤ 2 * p₀ := fun i hiW => by
    have hsplit : ∀ B : Finset (Fin n), (if i ∈ B then ((B ∩ W).card : ℝ) else 0) =
        (if i ∈ B then (1 : ℝ) else 0) + ∑ j ∈ W.erase i, if i ∈ B ∧ j ∈ B then (1 : ℝ) else 0 := fun B => by
      by_cases hiB : i ∈ B
      · simp only [if_pos hiB]
        have hcard : ((B ∩ W).card : ℝ) = 1 + (((B ∩ W).erase i).card : ℝ) := by
          have h1 := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hiB, hiW⟩)
          have h2 : (B ∩ W).card = 1 + ((B ∩ W).erase i).card := by omega
          exact_mod_cast h2
        rw [hcard]; congr 1; rw [Finset.sum_boole]
        congr 1; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]; tauto
      · simp only [if_neg hiB, zero_add]; symm; exact Finset.sum_eq_zero fun j _ => by simp [hiB]
    have hbern_sum : bernA Finset.univ (fun B => if i ∈ B then ((B ∩ W).card : ℝ) else 0) p₀ =
        bernA Finset.univ (fun B => if i ∈ B then (1 : ℝ) else 0) p₀ +
        ∑ j ∈ W.erase i, bernA Finset.univ (fun B => if i ∈ B ∧ j ∈ B then (1 : ℝ) else 0) p₀ := by
      unfold bernA; simp_rw [hsplit, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    have hbern_ij : ∀ j ∈ W.erase i, bernA Finset.univ (fun B => if i ∈ B ∧ j ∈ B then (1 : ℝ) else 0) p₀ = p₀ ^ 2 := fun j hj => by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1; unfold bernA
      have h1 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          p₀ ^ S.card * (1 - p₀) ^ ((Finset.univ : Finset (Fin n)).card - S.card) * (if i ∈ S ∧ j ∈ S then (1 : ℝ) else 0) =
          (∏ _k ∈ S, p₀) * (∏ k ∈ Finset.univ \ S, if k = i ∨ k = j then (0 : ℝ) else 1 - p₀) := fun S _ => by
        by_cases hij : i ∈ S ∧ j ∈ S
        · rw [if_pos hij, mul_one, Finset.prod_const, Finset.prod_congr rfl (fun k hk => if_neg (by
            have hkS := (Finset.mem_sdiff.mp hk).2; rintro (rfl | rfl) <;> [exact hkS hij.1; exact hkS hij.2])),
            Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        · rw [if_neg hij, mul_zero]; by_cases hiS : i ∈ S
          · rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun h => hij ⟨hiS, h⟩⟩) (by simp), mul_zero]
          · rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) (by simp), mul_zero]
      rw [Finset.sum_congr rfl h1, bernA_sum_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
        Finset.prod_eq_one fun k hk => by simp [(Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1, (Finset.mem_erase.mp hk).1]]
      simp [sq]
    rw [hbern_sum, bernA_ind_mem Finset.univ (Finset.mem_univ i) p₀, Finset.sum_congr rfl hbern_ij, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((W.erase i).card : ℝ) ≤ (u : ℝ) := by exact_mod_cast (Finset.card_erase_le.trans hWu)
    have : (u : ℝ) * p₀ ^ 2 = p₀ := by dsimp [p₀]; field_simp [hu_pos.ne']
    linarith [mul_le_mul_of_nonneg_right hcard_le (sq_nonneg p₀)]
  have hHp_bd : restrHp g p₀ ≤ (1 + 4 * log 2) * p₀ * totalInfluence g := by
    unfold restrHp bernA
    calc _ ≤ ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
            p₀ ^ B.card * (1 - p₀) ^ ((Finset.univ : Finset (Fin n)).card - B.card) *
              ((1 + 2 * log 2 + ((B ∩ W).card : ℝ) * log 2) * ∑ i ∈ B ∩ W, avg (fun x => if g x != g (fl x i) then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hF_bd B) (mul_nonneg (pow_nonneg hp₀_pos.le _) (pow_nonneg (by linarith) _))
      _ = ∑ i ∈ W, avg (fun x => if g x != g (fl x i) then (1 : ℝ) else 0) *
            ((1 + 2 * log 2) * bernA Finset.univ (fun B => if i ∈ B then (1 : ℝ) else 0) p₀ +
             log 2 * bernA Finset.univ (fun B => if i ∈ B then ((B ∩ W).card : ℝ) else 0) p₀) := by
          symm; unfold bernA
          have h1 : ∀ i ∈ W, avg (fun x => if g x != g (fl x i) then (1 : ℝ) else 0) *
              ((1 + 2 * log 2) * ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
                p₀ ^ B.card * (1 - p₀) ^ ((Finset.univ : Finset (Fin n)).card - B.card) * (if i ∈ B then (1 : ℝ) else 0) +
               log 2 * ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
                p₀ ^ B.card * (1 - p₀) ^ ((Finset.univ : Finset (Fin n)).card - B.card) * (if i ∈ B then ((B ∩ W).card : ℝ) else 0)) =
              ∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
                if i ∈ B then p₀ ^ B.card * (1 - p₀) ^ ((Finset.univ : Finset (Fin n)).card - B.card) *
                  ((1 + 2 * log 2 + ((B ∩ W).card : ℝ) * log 2) * avg (fun x => if g x != g (fl x i) then (1 : ℝ) else 0)) else 0 := fun i _ => by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.sum_filter, show W.filter (fun i => i ∈ B) = B ∩ W by ext i; simp [and_comm], ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ i ∈ W, avg (fun x => if g x != g (fl x i) then (1 : ℝ) else 0) * ((1 + 4 * log 2) * p₀) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by
            rw [bernA_ind_mem Finset.univ (Finset.mem_univ i) p₀]
            linarith [mul_le_mul_of_nonneg_left (hE_pair i hi) (log_pos one_lt_two).le])
            (avg_nonneg fun x => by split_ifs <;> norm_num)
      _ = (1 + 4 * log 2) * p₀ * totalInfluence g := by
          rw [← Finset.sum_mul, totalInfluence_eq_sum_piv,
            Finset.sum_subset (Finset.subset_univ W) fun i _ hiW => piv_zero_of_notMem hg hiW]; ring
  have hdiv : restrHp g p₀ / p₀ ≤ (1 + 4 * log 2) * totalInfluence g := (div_le_iff₀ hp₀_pos).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_right (by linarith [log_two_lt_d9] : 1 + 4 * log 2 ≤ 5) (totalInfluence_nonneg g)]

private noncomputable def clauseOn {n : ℕ} (K : Finset (Fin n)) (t : Fin n → Bool) (x : Fin n → Bool) : Bool :=
  ⨅ v ∈ K, (x v == t v)

private lemma clauseOn_eq_true {n : ℕ} (K : Finset (Fin n)) (t x : Fin n → Bool) :
    clauseOn K t x = true ↔ ∀ v ∈ K, x v = t v := by
  unfold clauseOn; constructor
  · intro h v hv
    have hle : (⨅ w ∈ K, (x w == t w)) ≤ (x v == t v) := biInf_le (fun w => (x w == t w)) hv
    rw [h] at hle; cases hxv : (x v == t v)
    · rw [hxv] at hle; exact (bool_not_true_le_false hle).elim
    · exact beq_iff_eq.mp hxv
  · intro h; exact le_antisymm le_top (le_iInf fun v => le_iInf fun hv => by rw [beq_iff_eq.mpr (h v hv)])

private lemma clauseOn_dep {n : ℕ} (K : Finset (Fin n)) (t : Fin n → Bool) :
    ∀ a b, (∀ i ∈ K, a i = b i) → clauseOn K t a = clauseOn K t b := fun a b hab => by
  unfold clauseOn; congr 1; ext v; congr 1; ext hv; rw [hab v hv]

private lemma single_clause_spec_bound {n : ℕ} (K : Finset (Fin n)) (t : Fin n → Bool) :
    let g := clauseOn K t
    entB g - negMulLog (S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2) ≤ (4 * log 2) * totalInfluence g := by
  intro g
  by_cases hK : K = ∅
  · subst hK
    have hg : g = fun _ => true := funext fun x =>
      le_antisymm le_top (le_iInf fun _ => le_iInf fun h => (Finset.notMem_empty _ h).elim)
    have hf0 : S_wpc_entropy_influence_conjecture.fourier g ∅ = -1 := by
      rw [fourier_eq_fh_bool, hg]; unfold fh
      simp_rw [show ∀ x : Fin n → Bool, chi ∅ x = 1 from fun _ => by unfold chi; simp, mul_one]
      rw [avg_const]; norm_num [sgn]
    rw [hf0, hg, entB_const]; simp only [even_two, Even.neg_pow, one_pow, negMulLog_one, sub_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (log_pos one_lt_two).le) (totalInfluence_nonneg _)
  set r := K.card; have hr_pos : 1 ≤ r := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hK)
  have hsgn_g : ∀ x, sgn (g x) = 1 - (2 / (2 : ℝ) ^ r) * ∑ T ∈ K.powerset, (∏ v ∈ T, sgn (t v)) * chi T x := fun x => by
    rw [show ∑ T ∈ K.powerset, (∏ v ∈ T, sgn (t v)) * chi T x = ∏ v ∈ K, (1 + sgn (t v) * sgn (x v)) by
      rw [Finset.prod_one_add]; exact Finset.sum_congr rfl fun T _ => by unfold chi; rw [Finset.prod_mul_distrib]]
    by_cases hall : ∀ v ∈ K, x v = t v
    · have hgt : g x = true := (clauseOn_eq_true K t x).mpr hall
      rw [hgt, Finset.prod_congr rfl fun v hv => show 1 + sgn (t v) * sgn (x v) = 2 by
        rw [hall v hv]; cases t v <;> norm_num [sgn], Finset.prod_const]
      norm_num [sgn]; field_simp [show (2 : ℝ) ^ r ≠ 0 by positivity]; ring
    · have hgf : g x = false := by cases hgx : g x <;> [rfl; exact (hall ((clauseOn_eq_true K t x).mp hgx)).elim]
      push Not at hall; obtain ⟨v₀, hv₀, hne⟩ := hall
      rw [hgf, Finset.prod_eq_zero hv₀ (by cases hx : x v₀ <;> cases ht : t v₀ <;> simp_all [sgn])]; norm_num [sgn]
  have hcoeff : ∀ T : Finset (Fin n), T ≠ ∅ → S_wpc_entropy_influence_conjecture.fourier g T ^ 2 = if T ⊆ K then 4 / (4 : ℝ) ^ r else 0 := fun T hTne => by
    rw [fourier_eq_fh_bool]; unfold fh
    rw [show (fun x => sgn (g x) * chi T x) = fun x => chi T x - (2 / (2 : ℝ) ^ r) * ∑ U ∈ K.powerset,
      (∏ v ∈ U, sgn (t v)) * (chi U x * chi T x) from funext fun x => by
        rw [hsgn_g x, sub_mul, one_mul, mul_assoc, Finset.sum_mul]; congr 2; exact Finset.sum_congr rfl fun _ _ => by ring,
      avg_sub, avg_chi, if_neg hTne, zero_sub, avg_const_mul, avg_sum,
      Finset.sum_congr rfl fun U _ => show avg (fun x => (∏ v ∈ U, sgn (t v)) * (chi U x * chi T x)) =
        if U = T then ∏ v ∈ T, sgn (t v) else 0 by rw [avg_const_mul, avg_chi_mul_chi]; split_ifs with h <;> simp [h],
      Finset.sum_ite_eq']
    by_cases hTK : T ⊆ K
    · rw [if_pos (Finset.mem_powerset.mpr hTK), if_pos hTK, neg_sq, mul_pow,
        show (∏ v ∈ T, sgn (t v)) ^ 2 = 1 by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun v _ => sgn_sq (t v),
        mul_one, div_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
    · rw [if_neg (by rwa [Finset.mem_powerset]), if_neg hTK]; ring
  have hI_eq : totalInfluence g = (2 * (r : ℝ)) / (2 : ℝ) ^ r := by
    unfold totalInfluence; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    have h1 : ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), (T.card : ℝ) * S_wpc_entropy_influence_conjecture.fourier g T ^ 2 =
        ∑ T ∈ K.powerset, (T.card : ℝ) * (4 / (4 : ℝ) ^ r) := by
      rw [← Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))]
      · rw [Finset.sum_congr rfl fun T hT => by rw [hcoeff T (Finset.mem_erase.mp hT).1, if_pos (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT))],
          ← Finset.add_sum_erase K.powerset (fun T => (T.card : ℝ) * (4 / (4 : ℝ) ^ r)) (Finset.empty_mem_powerset K)]; simp
      · intro T hT hnot; rw [hcoeff T (Finset.mem_erase.mp hT).1,
          if_neg fun hsub => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hT).1, Finset.mem_powerset.mpr hsub⟩), mul_zero]
    rw [h1, ← Finset.sum_mul]
    have hsum_card : ∑ T ∈ K.powerset, (T.card : ℝ) = (r : ℝ) * (2 : ℝ) ^ (r - 1) := by
      rw [Finset.sum_congr rfl fun T hT => show (T.card : ℝ) = ∑ v ∈ K, if v ∈ T then (1 : ℝ) else 0 by
        rw [Finset.sum_boole]; congr 1; congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_powerset.mp hT h, h⟩, fun h => h.2⟩,
        Finset.sum_comm]
      rw [Finset.sum_congr rfl fun v hv => show ∑ T ∈ K.powerset, (if v ∈ T then (1 : ℝ) else 0) = (2 : ℝ) ^ (r - 1) by
        rw [Finset.sum_boole]
        have hbij : (K.powerset.filter (fun T => v ∈ T)).card = (K.erase v).powerset.card :=
          Finset.card_bij (fun T _ => T.erase v)
            (fun T hT => Finset.mem_powerset.mpr fun w hw => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Finset.mem_of_mem_erase hw)⟩)
            (fun T₁ h1 T₂ h2 heq => by simpa [Finset.insert_erase (Finset.mem_filter.mp h1).2, Finset.insert_erase (Finset.mem_filter.mp h2).2] using congrArg (insert v) heq)
            (fun T hT => ⟨insert v T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset v K))), Finset.mem_insert_self v T⟩,
              Finset.erase_insert fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl⟩)
        rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hv]; norm_cast, Finset.sum_const, nsmul_eq_mul]
    have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hsum_card, show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r by rw [← mul_pow]; norm_num, h2r]
    field_simp [show (2 : ℝ) ^ (r - 1) ≠ 0 by positivity]; ring
  have hspec_eq : entB g - negMulLog (S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2) = (((2 : ℝ) ^ r - 1) * (4 / (4 : ℝ) ^ r)) * ((2 * (r : ℝ) - 2) * log 2) := by
    have hsp := Finset.add_sum_erase Finset.univ (fun T : Finset (Fin n) => negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2)) (Finset.mem_univ ∅)
    rw [show entB g - negMulLog (S_wpc_entropy_influence_conjecture.fourier g ∅ ^ 2) = ∑ T ∈ Finset.univ.erase (∅ : Finset (Fin n)), negMulLog (S_wpc_entropy_influence_conjecture.fourier g T ^ 2) by unfold entB; linarith,
      ← Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _)) fun T hT hnot => by
        rw [hcoeff T (Finset.mem_erase.mp hT).1, if_neg fun hsub => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hT).1, Finset.mem_powerset.mpr hsub⟩), negMulLog_zero],
      Finset.sum_congr rfl fun T hT => by rw [hcoeff T (Finset.mem_erase.mp hT).1, if_pos (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT))],
      Finset.sum_const, nsmul_eq_mul,
      show ((K.powerset.erase ∅).card : ℝ) = (2 : ℝ) ^ r - 1 by
        rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset K), Finset.card_powerset, Nat.cast_sub (Nat.one_le_pow r 2 (by norm_num))]; push_cast; rfl,
      show negMulLog (4 / (4 : ℝ) ^ r) = (4 / (4 : ℝ) ^ r) * ((2 * (r : ℝ) - 2) * log 2) by
        unfold negMulLog; rw [log_div (by norm_num) (by positivity), log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring]
    ring
  rw [hspec_eq, hI_eq]
  have hlog2 := (log_pos one_lt_two).le
  have h2rm2 : (0 : ℝ) ≤ 2 * (r : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    linarith
  have hbound : (((2 : ℝ) ^ r - 1) * (4 / (4 : ℝ) ^ r)) * ((2 * (r : ℝ) - 2) * log 2) ≤
      ((2 : ℝ) ^ r * (4 / (4 : ℝ) ^ r)) * ((2 * (r : ℝ)) * log 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) hlog2) (mul_nonneg h2rm2 hlog2) (by positivity)
  refine hbound.trans_eq ?_
  rw [show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r by rw [← mul_pow]; norm_num]
  field_simp [show (2 : ℝ) ^ r ≠ 0 by positivity]


-- ============================================================================
-- Part 4d: Non-Monotone Linear-Overlap Exponential-Read k-DNF Master (1B)
-- ============================================================================

private lemma bernA_half_sdiff {n : ℕ} (A D : Finset (Fin n)) (hDA : D ⊆ A) (p : ℝ) :
    bernA A (fun B' => (2 : ℝ)⁻¹ ^ (D \ B').card) p = ((1 + p) / 2) ^ D.card := by
  unfold bernA
  have hterm : ∀ S ∈ A.powerset, p ^ S.card * (1 - p) ^ (A.card - S.card) * (2 : ℝ)⁻¹ ^ (D \ S).card =
      (∏ _i ∈ S, p) * (∏ i ∈ A \ S, if i ∈ D then (1 - p) * (2 : ℝ)⁻¹ else 1 - p) := fun S hS => by
    rw [Finset.prod_const, show (∏ i ∈ A \ S, if i ∈ D then (1 - p) * (2 : ℝ)⁻¹ else 1 - p) =
      (∏ _i ∈ A \ S, (1 - p)) * ∏ i ∈ A \ S, if i ∈ D then (2 : ℝ)⁻¹ else 1 by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by split_ifs <;> ring,
      Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS), Finset.prod_ite, Finset.prod_const_one,
      mul_one, Finset.prod_const, show (A \ S).filter (fun i => i ∈ D) = D \ S by
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff]; exact ⟨fun ⟨⟨_, h⟩, hd⟩ => ⟨hd, h⟩, fun ⟨hd, h⟩ => ⟨⟨hDA hd, h⟩, hd⟩⟩]
    ring
  rw [Finset.sum_congr rfl hterm, bernA_sum_prod,
    Finset.prod_congr rfl fun i _ => show (p + if i ∈ D then (1 - p) * (2 : ℝ)⁻¹ else 1 - p) = if i ∈ D then (1 + p) / 2 else 1 by split_ifs <;> ring,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    show A.filter (fun i => i ∈ D) = D by ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hDA h, h⟩⟩]

private lemma eqvGen_has_neighbor {α : Type*} {r : α → α → Prop}
    (hsym : ∀ a b, r a b → r b a) {a b : α} (h : Relation.EqvGen r a b) (hne : a ≠ b) : ∃ c, c ≠ a ∧ r a c := by
  suffices hboth : ∀ {x y : α}, Relation.EqvGen r x y → x ≠ y → (∃ c, c ≠ x ∧ r x c) ∧ (∃ c, c ≠ y ∧ r y c) from (hboth h hne).1
  intro x y hxy; induction hxy with
  | rel u v huv => intro hne; exact ⟨⟨v, hne.symm, huv⟩, ⟨u, hne, hsym u v huv⟩⟩
  | refl _ => intro hne; exact (hne rfl).elim
  | symm _ _ _ ih => intro hne; exact ⟨(ih hne.symm).2, (ih hne.symm).1⟩
  | trans u v w _ _ ih1 ih2 =>
    intro hne; by_cases huv : u = v
    · exact huv ▸ ih2 (huv ▸ hne)
    · by_cases hvw : v = w
      · exact hvw ▸ ih1 (hvw ▸ hne)
      · exact ⟨(ih1 huv).1, (ih2 hvw).2⟩

private lemma bernoulli_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ m : ℕ, 1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  intro m; induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]; push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have h2 : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg x)
    nlinarith

private lemma Zprob_clauseOn {n : ℕ} (K : Finset (Fin n)) (t : Fin n → Bool) :
    Zprob (clauseOn K t) = (2 : ℝ)⁻¹ ^ K.card := by
  rw [Zprob_eq_avg, show (fun x => if clauseOn K t x then (1 : ℝ) else 0) = fun x => ∏ v ∈ K, if x v = t v then (1 : ℝ) else 0 from
    funext fun x => by
      by_cases h : ∀ v ∈ K, x v = t v
      · rw [if_pos ((clauseOn_eq_true K t x).mpr h)]; symm; exact Finset.prod_eq_one fun v hv => if_pos (h v hv)
      · rw [show clauseOn K t x = false by cases hc : clauseOn K t x <;> [rfl; exact (h ((clauseOn_eq_true K t x).mp hc)).elim]]
        simp only [Bool.false_eq_true, ↓reduceIte]; push Not at h; obtain ⟨v, hv, hne⟩ := h
        symm; exact Finset.prod_eq_zero hv (if_neg hne),
    avg_prod_disjoint K (fun v => {v}) (fun _ _ _ _ hab => Finset.disjoint_singleton.mpr hab)
      (fun v x => if x v = t v then 1 else 0) (fun v _ _ _ hxy => by rw [hxy v (Finset.mem_singleton_self v)])]
  rw [Finset.prod_congr rfl fun v _ => show avg (fun x => if x v = t v then (1 : ℝ) else 0) = (2 : ℝ)⁻¹ by
    have hfl := avg_flip v (fun x => if x v = t v then (1 : ℝ) else 0)
    have hadd : avg (fun x => (if x v = t v then (1 : ℝ) else 0) + (if fl x v v = t v then (1 : ℝ) else 0)) = 1 := by
      rw [show (fun x : Fin n → Bool => (if x v = t v then (1 : ℝ) else 0) + (if fl x v v = t v then (1 : ℝ) else 0)) =
        fun _ => 1 from funext fun x => by simp only [fl, Function.update_self]; cases x v <;> cases t v <;> norm_num, avg_const]
    rw [avg_add, hfl] at hadd; linarith, Finset.prod_const]

private noncomputable def Ewin {n N : ℕ} (S : Fin N → Finset (Fin n)) (t : Fin N → Fin n → Bool)
    (i : Fin n) (e₁ : Fin N) (y : Fin n → Bool) : Bool :=
  decide ((∀ v ∈ (S e₁).erase i, y v = t e₁ v) ∧
    (∀ e : Fin N, e < e₁ → clauseOn (S e) (t e) (Function.update y i (t e₁ i)) = false) ∧
    (∀ e : Fin N, clauseOn (S e) (t e) (Function.update y i (!(t e₁ i))) = false))

private lemma kdnf_piv_partition {n N : ℕ} (S : Fin N → Finset (Fin n)) (t : Fin N → Fin n → Bool) (i : Fin n) (y : Fin n → Bool) :
    let f : (Fin n → Bool) → Bool := fun x => ⨆ e, clauseOn (S e) (t e) x
    (if f y != f (fl y i) then (1 : ℝ) else 0) =
      ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e), if Ewin S t i e₁ y then (1 : ℝ) else 0 := by
  intro f
  have hwin_eq : ∀ e₁, i ∈ S e₁ → Ewin S t i e₁ y = true →
      f (Function.update y i (t e₁ i)) = true ∧ f (Function.update y i (!(t e₁ i))) = false := fun e₁ hi hew => by
    simp only [Ewin, decide_eq_true_eq] at hew
    refine ⟨(iSup_bool_eq_true _).mpr ⟨e₁, (clauseOn_eq_true _ _ _).mpr fun v hv => ?_⟩,
      (iSup_bool_eq_false _).mpr hew.2.2⟩
    by_cases hvi : v = i
    · subst hvi; simp
    · simp [hvi, hew.1 v (Finset.mem_erase.mpr ⟨hvi, hv⟩)]
  have huniq : ∀ e₁ e₂, i ∈ S e₁ → i ∈ S e₂ → Ewin S t i e₁ y = true → Ewin S t i e₂ y = true → e₁ = e₂ := fun e₁ e₂ hi1 hi2 h1 h2 => by
    have hw1 := hwin_eq e₁ hi1 h1; have hw2 := hwin_eq e₂ hi2 h2
    have ht_eq : t e₁ i = t e₂ i := by
      by_contra hne
      have hne' : (!t e₁ i) = t e₂ i := by cases h1' : t e₁ i <;> cases h2' : t e₂ i <;> simp_all
      rw [hne', hw2.1] at hw1; cases hw1.2
    simp only [Ewin, decide_eq_true_eq] at h1 h2
    have hc1 : clauseOn (S e₁) (t e₁) (Function.update y i (t e₁ i)) = true := (clauseOn_eq_true _ _ _).mpr fun v hv => by
      by_cases hvi : v = i
      · subst hvi; simp
      · simp [hvi, h1.1 v (Finset.mem_erase.mpr ⟨hvi, hv⟩)]
    have hc2 : clauseOn (S e₂) (t e₂) (Function.update y i (t e₁ i)) = true := by
      rw [ht_eq]; exact (clauseOn_eq_true _ _ _).mpr fun v hv => by
        by_cases hvi : v = i
        · subst hvi; simp
        · simp [hvi, h2.1 v (Finset.mem_erase.mpr ⟨hvi, hv⟩)]
    rcases lt_trichotomy e₁ e₂ with hlt | rfl | hgt
    · have := h2.2.1 e₁ hlt; rw [← ht_eq, hc1] at this; cases this
    · rfl
    · have := h1.2.1 e₂ hgt; rw [hc2] at this; cases this
  by_cases hpiv : f y != f (fl y i)
  · rw [if_pos hpiv]
    have hu_self : Function.update y i (y i) = y := by ext j; by_cases hj : j = i <;> simp [hj]
    have hfl_u : fl y i = Function.update y i (!(y i)) := rfl
    have hpair : ∃ b : Bool, f (Function.update y i b) = true ∧ f (Function.update y i (!b)) = false := by
      cases hfy : f y <;> cases hfl : f (fl y i) <;> simp [hfy, hfl] at hpiv
      · rw [hfl_u] at hfl
        have h1 : f (Function.update y i (!(!y i))) = f y := by simp
        exact ⟨!(y i), hfl, h1.trans hfy⟩
      · rw [hfl_u] at hfl
        have h1 : f (Function.update y i (y i)) = f y := congrArg f hu_self
        exact ⟨y i, h1.trans hfy, hfl⟩
    obtain ⟨b, hbt, hbf⟩ := hpair
    let Wset := Finset.univ.filter (fun e : Fin N => clauseOn (S e) (t e) (Function.update y i b) = true)
    have hWne : Wset.Nonempty := let ⟨e, he⟩ := (iSup_bool_eq_true _).mp hbt; ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
    let e₁ := Wset.min' hWne
    have he₁_cl : clauseOn (S e₁) (t e₁) (Function.update y i b) = true := (Finset.mem_filter.mp (Finset.min'_mem Wset hWne)).2
    have hbf_all : ∀ e, clauseOn (S e) (t e) (Function.update y i (!b)) = false := (iSup_bool_eq_false _).mp hbf
    have hi_e₁ : i ∈ S e₁ := by
      by_contra hni
      have := clauseOn_dep (S e₁) (t e₁) (Function.update y i (!b)) (Function.update y i b)
        fun j hj => by simp [show j ≠ i from fun h => hni (h ▸ hj)]
      rw [he₁_cl, hbf_all e₁] at this; cases this
    have hb_eq : b = t e₁ i := by simpa using (clauseOn_eq_true _ _ _).mp he₁_cl i hi_e₁
    have he₁_win : Ewin S t i e₁ y = true := by
      simp only [Ewin, decide_eq_true_eq]
      refine ⟨fun v hv => by simpa [(Finset.mem_erase.mp hv).1] using (clauseOn_eq_true _ _ _).mp he₁_cl v (Finset.mem_of_mem_erase hv),
        fun e hlt => ?_, fun e => by rw [← hb_eq]; exact hbf_all e⟩
      rw [← hb_eq]
      cases hc : clauseOn (S e) (t e) (Function.update y i b)
      · rfl
      · exact absurd hlt (not_lt.mpr (Finset.min'_le Wset e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hc⟩)))
    rw [Finset.sum_eq_single e₁ (fun e he hne => if_neg fun hwin => hne (huniq e e₁ (Finset.mem_filter.mp he).2 hi_e₁ hwin he₁_win))
      (fun h => (h (Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, hi_e₁⟩)).elim), if_pos he₁_win]
  · rw [if_neg hpiv]; symm; refine Finset.sum_eq_zero fun e₁ he₁ => if_neg fun hwin => ?_
    have ⟨ht, hf⟩ := hwin_eq e₁ (Finset.mem_filter.mp he₁).2 hwin
    have hu_self : Function.update y i (y i) = y := by ext j; by_cases hj : j = i <;> simp [hj]
    apply hpiv; cases hyi : y i <;> cases hti : t e₁ i <;> (rw [hyi] at hu_self; simp [fl, hyi, hti] at ht hf ⊢) <;>
      first | (rw [hu_self] at ht; simp [ht, hf]) | (rw [hu_self] at hf; simp [ht, hf])

private lemma kdnf_lll_cond {n N k j d : ℕ} (S : Fin N → Finset (Fin n)) (t : Fin N → Fin n → Bool)
    (hSk : ∀ e, (S e).card = k) (hSj : ∀ e, ∀ b ≠ e, (S e ∩ S b).card ≤ j)
    (hd : ∀ v : Fin n, (Finset.univ.filter (fun b : Fin N => {v} ∩ S b ≠ ∅)).card ≤ d)
    (hlll : 8 * k * d ≤ 2 ^ (k - j)) (i : Fin n) (e₁ : Fin N) (hi : i ∈ S e₁)
    (W : Finset (Fin n)) (hWdisj : Disjoint W (S e₁)) (hWk : W.card ≤ k) (t₀ : Fin n → Bool) :
    Zprob (clauseOn W t₀ ⊓ Ewin S t i e₁) ≤ (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ W.card * Zprob (Ewin S t i e₁) := by
  have hk1 : 1 ≤ k := by rw [← hSk e₁]; exact Finset.one_le_card.mpr ⟨i, hi⟩
  have hd1 : 1 ≤ d := le_trans (Finset.one_le_card.mpr ⟨e₁, by simp [hi]⟩) (hd i)
  let S' : Fin N → Finset (Fin n) := fun e => S e \ S e₁
  let yWin : (Fin n → Bool) → (Fin n → Bool) := fun y v => if v ∈ S e₁ then t e₁ v else y v
  let yLose : (Fin n → Bool) → (Fin n → Bool) := fun y v => if v ∈ S e₁ then (if v = i then !(t e₁ i) else t e₁ v) else y v
  let Be : Fin N → (Fin n → Bool) → Bool := fun e y =>
    if e = e₁ then false else if e < e₁ then clauseOn (S e) (t e) (yWin y) || clauseOn (S e) (t e) (yLose y) else clauseOn (S e) (t e) (yLose y)
  have hBe_dep : ∀ e a b, (∀ v ∈ S' e, a v = b v) → Be e a = Be e b := fun e a b hab => by
    dsimp [Be]
    rw [clauseOn_dep (S e) (t e) (yWin a) (yWin b) fun v hv => by dsimp [yWin]; by_cases h : v ∈ S e₁ <;> [simp [h]; simp [h, hab v (Finset.mem_sdiff.mpr ⟨hv, h⟩)]],
      clauseOn_dep (S e) (t e) (yLose a) (yLose b) fun v hv => by dsimp [yLose]; by_cases h : v ∈ S e₁ <;> [simp [h]; simp [h, hab v (Finset.mem_sdiff.mpr ⟨hv, h⟩)]]]
  have hBe_le : ∀ e : Fin N, Zprob (Be e) ≤ (2 : ℝ)⁻¹ ^ (k - j) := fun e => by
    by_cases hee : e = e₁
    · rw [show Be e = fun _ => false from funext fun _ => by simp [Be, hee], Zprob_eq_avg]; simp [avg]
    · have hmono : ∀ y, Be e y = true → clauseOn (S' e) (t e) y = true := fun y hy => (clauseOn_eq_true _ _ _).mpr fun v hv => by
        have hv1 := (Finset.mem_sdiff.mp hv).1; have hv2 := (Finset.mem_sdiff.mp hv).2
        dsimp [Be] at hy; rw [if_neg hee] at hy
        have hor : clauseOn (S e) (t e) (yWin y) = true ∨ clauseOn (S e) (t e) (yLose y) = true := by
          split_ifs at hy <;> [exact Bool.or_eq_true_iff.mp hy; exact Or.inr hy]
        rcases hor with h | h <;> [simpa [yWin, hv2] using (clauseOn_eq_true _ _ _).mp h v hv1; simpa [yLose, hv2] using (clauseOn_eq_true _ _ _).mp h v hv1]
      have hcard_ge : k - j ≤ (S' e).card := by
        have hsum := Finset.card_sdiff_add_card_inter (S e) (S e₁)
        have hinter : (S e ∩ S e₁).card ≤ j := by rw [Finset.inter_comm]; exact hSj e₁ e hee
        have hke := hSk e; dsimp [S']; omega
      exact (Zprob_mono hmono).trans ((Zprob_clauseOn (S' e) (t e)).trans_le (pow_le_pow_of_le_one (by positivity) (by norm_num) hcard_ge))
  have hdeg : ∀ A : Finset (Fin n), A.card ≤ k → (Finset.univ.filter (fun b : Fin N => A ∩ S' b ≠ ∅)).card ≤ k * d := fun A hAk => by
    have hsub : Finset.univ.filter (fun b : Fin N => A ∩ S' b ≠ ∅) ⊆
        A.biUnion (fun v => Finset.univ.filter (fun b : Fin N => {v} ∩ S b ≠ ∅)) := fun b hb => by
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hb).2
      exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).1, Finset.mem_filter.mpr ⟨Finset.mem_univ b,
        Finset.nonempty_iff_ne_empty.mp ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).2).1⟩⟩⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ A, (Finset.univ.filter (fun b : Fin N => {v} ∩ S b ≠ ∅)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ A, d := Finset.sum_le_sum fun v _ => hd v
      _ = A.card * d := by simp
      _ ≤ k * d := Nat.mul_le_mul_right d hAk
  set x : ℝ := 2 * (2 : ℝ)⁻¹ ^ (k - j)
  have hx0 : 0 ≤ x := by positivity
  have hlll_r : 8 * (k : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ (k - j) := by exact_mod_cast hlll
  have hxkd : ((k * d : ℕ) : ℝ) * x ≤ 1 / 4 := by
    dsimp [x]; rw [inv_pow, Nat.cast_mul, show (k : ℝ) * (d : ℝ) * (2 * ((2 : ℝ) ^ (k - j))⁻¹) =
      2 * ((k : ℝ) * (d : ℝ)) / (2 : ℝ) ^ (k - j) by ring, div_le_iff₀ (by positivity)]; linarith
  have hx1 : x < 1 := by
    have hkd1 : (1 : ℝ) ≤ ((k * d : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hk1 hd1)
    nlinarith
  have hpow_ge : ∀ m : ℕ, m ≤ k * d → (3 / 4 : ℝ) ≤ (1 - x) ^ m := fun m hm => by
    have hm_r : (m : ℝ) ≤ ((k * d : ℕ) : ℝ) := by exact_mod_cast hm
    linarith [bernoulli_sub_le hx0 hx1.le m, mul_le_mul_of_nonneg_right hm_r hx0]
  have hlll_hyp : ∀ e, Zprob (Be e) ≤ x * (1 - x) ^ ((Finset.univ.filter (fun b : Fin N => S' e ∩ S' b ≠ ∅)).card - 1) := fun e => by
    have hge := hpow_ge _ ((Nat.sub_le _ 1).trans (hdeg (S' e) ((Finset.card_le_card Finset.sdiff_subset).trans (le_of_eq (hSk e)))))
    calc Zprob (Be e) ≤ (2 : ℝ)⁻¹ ^ (k - j) := hBe_le e
      _ = x * (1 / 2 : ℝ) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hx0
  have hcond := (thm4a_cond_lll S' Be hBe_dep W (clauseOn W t₀) x hx0 hx1 (clauseOn_dep W t₀) hlll_hyp).2
  set G := (⨆ e, Be e)ᶜ
  have hG_bd : Zprob (clauseOn W t₀ ⊓ G) ≤ (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ W.card * Zprob G := by
    have h1 := (mul_le_mul_of_nonneg_right (hpow_ge _ (hdeg W hWk)) (Zprob_nonneg _)).trans hcond
    rw [Zprob_clauseOn] at h1; linarith
  let Fix : (Fin n → Bool) → Bool := clauseOn ((S e₁).erase i) (t e₁)
  have hEwin_eq : Ewin S t i e₁ = Fix ⊓ G := by
    ext y; simp only [Pi.inf_apply]
    suffices hiff : Ewin S t i e₁ y = true ↔ (Fix y = true ∧ G y = true) by
      cases h1 : Ewin S t i e₁ y <;> cases h2 : Fix y <;> cases h3 : G y <;> simp_all
    simp only [Ewin, Fix, G, Pi.compl_apply, iSup_apply, decide_eq_true_eq, bool_compl_eq_true, clauseOn_eq_true, iSup_bool_eq_false]
    have hfix_y : (∀ v ∈ (S e₁).erase i, y v = t e₁ v) →
        yWin y = Function.update y i (t e₁ i) ∧ yLose y = Function.update y i (!(t e₁ i)) := fun hfix => by
      constructor <;> (ext v; dsimp [yWin, yLose]; by_cases hvi : v = i)
      · subst hvi; simp [hi]
      · by_cases hve : v ∈ S e₁
        · simp [hve, hvi, hfix v (Finset.mem_erase.mpr ⟨hvi, hve⟩)]
        · simp [hve, hvi]
      · subst hvi; simp [hi]
      · by_cases hve : v ∈ S e₁
        · simp [hve, hvi, hfix v (Finset.mem_erase.mpr ⟨hvi, hve⟩)]
        · simp [hve, hvi]
    constructor
    · rintro ⟨hfix, hlt, hlose⟩; obtain ⟨hyW, hyL⟩ := hfix_y hfix
      refine ⟨hfix, fun e => ?_⟩; dsimp [Be]; split_ifs with hee hlt'
      · rfl
      · rw [hyW, hyL, hlt e hlt', hlose e]; rfl
      · rw [hyL, hlose e]
    · rintro ⟨hfix, hBe0⟩; obtain ⟨hyW, hyL⟩ := hfix_y hfix
      refine ⟨hfix, fun e he => ?_, fun e => ?_⟩
      · have hb := hBe0 e; dsimp [Be] at hb; rw [if_neg (ne_of_lt he), if_pos he, hyW, hyL] at hb
        cases h1 : clauseOn (S e) (t e) (Function.update y i (t e₁ i)) <;> simp_all
      · by_cases hee : e = e₁
        · subst hee; cases hc : clauseOn (S e) (t e) (Function.update y i (!(t e i)))
          · rfl
          · have := (clauseOn_eq_true _ _ _).mp hc i hi; simp at this
        · have hb := hBe0 e; dsimp [Be] at hb; rw [if_neg hee, hyW, hyL] at hb
          split_ifs at hb <;> [cases h2 : clauseOn (S e) (t e) (Function.update y i (!(t e₁ i))) <;> simp_all; exact hb]
  have hG_dep : ∀ a b, (∀ v ∈ (S e₁)ᶜ, a v = b v) → G a = G b := fun a b hab => by
    dsimp [G]; simp only [iSup_apply]; congr 2; ext e
    exact hBe_dep e a b fun v hv => hab v (Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2)
  have hdisj_fix : Disjoint ((S e₁).erase i) (S e₁)ᶜ := Disjoint.mono_left (Finset.erase_subset i (S e₁)) disjoint_compl_right
  have hZ1 : Zprob (Ewin S t i e₁) = Zprob Fix * Zprob G := hEwin_eq ▸ Zprob_inf_disjoint hdisj_fix (clauseOn_dep _ _) hG_dep
  have hZ2 : Zprob (clauseOn W t₀ ⊓ Ewin S t i e₁) = Zprob Fix * Zprob (clauseOn W t₀ ⊓ G) := by
    rw [show clauseOn W t₀ ⊓ Ewin S t i e₁ = Fix ⊓ (clauseOn W t₀ ⊓ G) by
      rw [hEwin_eq]; ext y; simp only [Pi.inf_apply]; cases clauseOn W t₀ y <;> cases Fix y <;> cases G y <;> decide]
    exact Zprob_inf_disjoint hdisj_fix (clauseOn_dep _ _) fun a b hab => by
      simp only [Pi.inf_apply]
      rw [clauseOn_dep W t₀ a b (fun v hv => hab v (Finset.mem_compl.mpr (Finset.disjoint_left.mp hWdisj hv))), hG_dep a b hab]
  rw [hZ1, hZ2]; linarith [mul_le_mul_of_nonneg_left hG_bd (Zprob_nonneg Fix)]

private lemma kdnf_restr_ptwise {n N k u : ℕ} (S : Fin N → Finset (Fin n)) (t : Fin N → Fin n → Bool) (q : Fin n → Fin n)
    (hk1 : 1 ≤ k) (hu1 : 1 ≤ u) (hSk : ∀ e, (S e).card = k) (hSq : ∀ e, ((S e).image q).card ≤ 1)
    (hqu : ∀ v, (Finset.univ.filter (fun a : Fin n => q a = v)).card ≤ u) (B : Finset (Fin n)) (z : Fin n → Bool) :
    let f : (Fin n → Bool) → Bool := fun x => ⨆ e, clauseOn (S e) (t e) x
    entB (restr f B z) ≤ (2 + 2 * log 16) * totalInfluence (restr f B z) +
      (2 * log (u : ℝ) + 5) * ∑ i ∈ B, avg (fun x =>
        let y := fun j => if j ∈ B then x j else z j
        ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
          ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
            if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then (1 : ℝ) else 0) := by
  intro f; classical
  have h2lu5_nn : 0 ≤ 2 * log (u : ℝ) + 5 := by linarith [log_nonneg (by exact_mod_cast hu1 : (1 : ℝ) ≤ (u : ℝ))]
  let surv : Finset (Fin N) := Finset.univ.filter (fun e => ∀ v ∈ S e \ B, z v = t e v)
  by_cases hempty : ∃ e ∈ surv, S e ∩ B = ∅
  · obtain ⟨e₀, he₀, hdisj₀⟩ := hempty
    have hr_true : restr f B z = fun _ => true := funext fun x => (iSup_bool_eq_true _).mpr ⟨e₀, (clauseOn_eq_true _ _ _).mpr fun v hv => by
      have hvB : v ∉ B := fun h => Finset.notMem_empty v (hdisj₀ ▸ Finset.mem_inter.mpr ⟨hv, h⟩)
      simp [hvB, (Finset.mem_filter.mp he₀).2 v (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)]⟩
    rw [hr_true, entB_const]
    exact add_nonneg (mul_nonneg (by linarith [log_pos (by norm_num : (1 : ℝ) < 16)]) (totalInfluence_nonneg _))
      (mul_nonneg h2lu5_nn (Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
  push Not at hempty
  let adj : Fin N → Fin N → Prop := fun e₁ e₂ => e₁ ∈ surv ∧ e₂ ∈ surv ∧ (S e₁ ∩ B) ∩ (S e₂ ∩ B) ≠ ∅
  have hadj_sym : ∀ a b, adj a b → adj b a := fun a b ⟨h1, h2, h3⟩ => ⟨h2, h1, by rwa [Finset.inter_comm]⟩
  let conn : Fin N → Fin N → Prop := Relation.EqvGen adj
  let comp : Fin N → Finset (Fin N) := fun e => surv.filter (fun e' => conn e e')
  let Cset : Finset (Finset (Fin N)) := surv.image comp
  let M := Cset.card; let eC : Fin M ≃ {C : Finset (Fin N) // C ∈ Cset} := Cset.equivFin.symm
  let C : Fin M → Finset (Fin N) := fun a => (eC a).1
  let W : Fin M → Finset (Fin n) := fun a => (C a).biUnion (fun e => S e ∩ B)
  let E : Fin M → (Fin n → Bool) → Bool := fun a x => decide (∃ e ∈ C a, clauseOn (S e ∩ B) (t e) x = true)
  have hC_sub : ∀ a, C a ⊆ surv := fun a e he => by
    obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp (eC a).2
    change e ∈ (eC a).1 at he; rw [← he₀] at he; exact (Finset.mem_filter.mp he).1
  have hC_comp : ∀ a e, e ∈ C a → C a = comp e := fun a e he => by
    obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp (eC a).2
    have hce : conn e₀ e := (Finset.mem_filter.mp (by change e ∈ (eC a).1 at he; rwa [← he₀] at he : e ∈ comp e₀)).2
    change (eC a).1 = comp e; rw [← he₀]; ext e'; simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hs, h⟩ => ⟨hs, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hce) h⟩,
      fun ⟨hs, h⟩ => ⟨hs, Relation.EqvGen.trans _ _ _ hce h⟩⟩
  have hW_disj : ∀ a : Fin M, ∀ b ≠ a, W a ∩ W b = ∅ := fun a b hba => by
    rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
    obtain ⟨e₁, he₁, hv₁⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).1
    obtain ⟨e₂, he₂, hv₂⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hv).2
    have hadj12 : adj e₁ e₂ := ⟨hC_sub a he₁, hC_sub b he₂, Finset.nonempty_iff_ne_empty.mp ⟨v, Finset.mem_inter.mpr ⟨hv₁, hv₂⟩⟩⟩
    have hCeq : C a = C b := by
      rw [hC_comp a e₁ he₁, hC_comp b e₂ he₂]; ext e'; simp only [comp, Finset.mem_filter]
      exact ⟨fun ⟨hs, h⟩ => ⟨hs, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hadj12)) h⟩,
        fun ⟨hs, h⟩ => ⟨hs, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hadj12) h⟩⟩
    exact hba (eC.injective (Subtype.ext hCeq)).symm
  have hE_dep : ∀ a x y, (∀ i ∈ W a, x i = y i) → E a x = E a y := fun a x y hxy => by
    dsimp [E]; congr 1; exact propext (exists_congr fun e => and_congr_right fun he => by
      rw [clauseOn_dep (S e ∩ B) (t e) x y fun v hv => hxy v (Finset.mem_biUnion.mpr ⟨e, he, hv⟩)])
  have hrestr_eq : restr f B z = ⨆ a : Fin M, E a := by
    ext x; suffices h : restr f B z x = true ↔ (⨆ a : Fin M, E a) x = true by
      cases h1 : restr f B z x <;> cases h2 : (⨆ a : Fin M, E a) x <;> simp_all
    dsimp [restr, f]; rw [iSup_apply, iSup_bool_eq_true, iSup_bool_eq_true]; constructor
    · rintro ⟨e, he⟩; rw [clauseOn_eq_true] at he
      have hes : e ∈ surv := Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun v hv => by
        simpa [(Finset.mem_sdiff.mp hv).2] using he v (Finset.mem_sdiff.mp hv).1⟩
      let a := eC.symm ⟨comp e, Finset.mem_image.mpr ⟨e, hes, rfl⟩⟩
      refine ⟨a, decide_eq_true ⟨e, ?_, (clauseOn_eq_true _ _ _).mpr fun v hv => by
        simpa [(Finset.mem_inter.mp hv).2] using he v (Finset.mem_inter.mp hv).1⟩⟩
      change e ∈ (eC a).1; rw [Equiv.apply_symm_apply]; exact Finset.mem_filter.mpr ⟨hes, Relation.EqvGen.refl e⟩
    · rintro ⟨a, ha⟩; obtain ⟨e, he, hcl⟩ := of_decide_eq_true ha
      refine ⟨e, (clauseOn_eq_true _ _ _).mpr fun v hv => ?_⟩
      by_cases hvB : v ∈ B
      · simp [hvB, (clauseOn_eq_true _ _ _).mp hcl v (Finset.mem_inter.mpr ⟨hv, hvB⟩)]
      · simp [hvB, (Finset.mem_filter.mp (hC_sub a he)).2 v (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)]
  have hq_same : ∀ e₁ e₂, conn e₁ e₂ → ∀ v₁ ∈ S e₁, ∀ v₂ ∈ S e₂, q v₁ = q v₂ := by
    have hq_cl : ∀ e, ∀ v₁ ∈ S e, ∀ v₂ ∈ S e, q v₁ = q v₂ := fun e v₁ h1 v₂ h2 =>
      Finset.card_le_one.mp (hSq e) (q v₁) (Finset.mem_image_of_mem q h1) (q v₂) (Finset.mem_image_of_mem q h2)
    intro e₁ e₂ hc; induction hc with
    | rel a b hab =>
      intro v₁ hv₁ v₂ hv₂; obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hab.2.2
      exact (hq_cl a v₁ hv₁ w (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1).trans
        (hq_cl b w (Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1 v₂ hv₂)
    | refl a => exact hq_cl a
    | symm _ _ _ ih => intro v₁ hv₁ v₂ hv₂; exact (ih v₂ hv₂ v₁ hv₁).symm
    | trans _ b _ _ _ ih1 ih2 =>
      intro v₁ hv₁ v₂ hv₂; obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [hSk b]; omega : 0 < (S b).card)
      exact (ih1 v₁ hv₁ w hw).trans (ih2 w hw v₂ hv₂)
  have hW_card : ∀ a, (W a).card ≤ u := fun a => by
    obtain ⟨e₀, _, he₀⟩ := Finset.mem_image.mp (eC a).2
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hSk e₀]; omega : 0 < (S e₀).card)
    refine (Finset.card_le_card fun v hv => ?_).trans (hqu (q v₀))
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    have hce : conn e₀ e := (Finset.mem_filter.mp (by change e ∈ (eC a).1 at he; rwa [← he₀] at he : e ∈ comp e₀)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (hq_same e₀ e hce v₀ hv₀ v (Finset.mem_inter.mp hve).1).symm⟩
  have hcomp_bd : ∀ a, entB (E a) - negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2) ≤ (4 * log 2) * totalInfluence (E a) +
      if 2 ≤ (C a).card then (2 * log (u : ℝ) + 5) * totalInfluence (E a) else 0 := fun a => by
    by_cases h2 : 2 ≤ (C a).card
    · rw [if_pos h2]
      have h0_nn : 0 ≤ negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2) := negMulLog_nonneg (sq_nonneg _)
        (parseval_bool (E a) ▸ Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ ∅))
      have h4_nn : 0 ≤ (4 * log 2) * totalInfluence (E a) :=
        mul_nonneg (mul_nonneg (by norm_num) (log_pos one_lt_two).le) (totalInfluence_nonneg (E a))
      linarith [comp_fei_bound (E a) (W a) (hE_dep a) u (hW_card a) hu1]
    · rw [if_neg h2, add_zero]; obtain ⟨e₀, he₀s, he₀⟩ := Finset.mem_image.mp (eC a).2
      have hpos : 1 ≤ (C a).card := Finset.one_le_card.mpr ⟨e₀, by
        change e₀ ∈ (eC a).1; rw [← he₀]; exact Finset.mem_filter.mpr ⟨he₀s, Relation.EqvGen.refl e₀⟩⟩
      obtain ⟨e, hCa_eq⟩ := Finset.card_eq_one.mp (by omega : (C a).card = 1)
      rw [show E a = clauseOn (S e ∩ B) (t e) from funext fun x => by
        simp only [E, hCa_eq, Finset.mem_singleton, exists_eq_left]; cases clauseOn (S e ∩ B) (t e) x <;> decide]
      exact single_clause_spec_bound (S e ∩ B) (t e)
  have hdisj_or := thm4b_disjoint_or W E hE_dep hW_disj; rw [← hrestr_eq] at hdisj_or
  have hinf_sum := disjoint_or_inf_sum W E hE_dep hW_disj; rw [← hrestr_eq] at hinf_sum
  have hsum_step : ∑ a : Fin M, (entB (E a) - negMulLog (S_wpc_entropy_influence_conjecture.fourier (E a) ∅ ^ 2)) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ) ≤
      (4 * log 2) * totalInfluence (restr f B z) + (2 * log (u : ℝ) + 5) * ∑ a : Fin M,
        if 2 ≤ (C a).card then ∑ i ∈ W a, avg (fun x => if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0) else 0 := by
    calc _ ≤ ∑ a : Fin M, ((4 * log 2) * totalInfluence (E a) +
            if 2 ≤ (C a).card then (2 * log (u : ℝ) + 5) * totalInfluence (E a) else 0) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hcomp_bd a) (Finset.prod_nonneg fun _ _ => Zprob_nonneg _)
      _ = (4 * log 2) * (∑ a : Fin M, totalInfluence (E a) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ)) +
          (2 * log (u : ℝ) + 5) * ∑ a : Fin M, if 2 ≤ (C a).card then totalInfluence (E a) * ∏ b ∈ Finset.univ.erase a, Zprob ((E b)ᶜ) else 0 := by
          rw [Finset.sum_congr rfl fun a _ => add_mul _ _ _, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun _ _ => by ring
          · exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
      _ = _ := by
          rw [hinf_sum]; congr 2; refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs
          · have hc := disjoint_or_inf_comp W E hE_dep hW_disj a; rwa [← hrestr_eq] at hc
          · rfl
  have hge2_le : ∑ a : Fin M, (if 2 ≤ (C a).card then ∑ i ∈ W a, avg (fun x => if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0) else 0) ≤
      ∑ i ∈ B, avg (fun x =>
        let y := fun j => if j ∈ B then x j else z j
        ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
          ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
            if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then (1 : ℝ) else 0) := by
    have hper_a : ∀ a : Fin M,
        (if 2 ≤ (C a).card then ∑ i ∈ W a, avg (fun x => if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0) else 0) ≤
        ∑ i ∈ W a, avg (fun x => let y := fun j => if j ∈ B then x j else z j
          ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
            ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
              if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then (1 : ℝ) else 0) := fun a => by
      by_cases h2 : 2 ≤ (C a).card
      · rw [if_pos h2]; refine Finset.sum_le_sum fun i hiW => avg_mono fun x => ?_
        let y : Fin n → Bool := fun j => if j ∈ B then x j else z j
        obtain ⟨e₀, he₀, hie₀⟩ := Finset.mem_biUnion.mp hiW; have hiB : i ∈ B := (Finset.mem_inter.mp hie₀).2
        have hfl_y : (fun j => if j ∈ B then fl x i j else z j) = fl y i := funext fun j => by
          by_cases hji : j = i
          · subst hji; simp [fl, hiB, y]
          · simp [fl, hji, y]
        have hrew : (if restr f B z x != restr f B z (fl x i) then (1 : ℝ) else 0) =
            if f y != f (fl y i) then (1 : ℝ) else 0 := by unfold restr; rw [hfl_y]
        rw [hrew, kdnf_piv_partition S t i y]
        refine Finset.sum_le_sum fun e₁ he₁ => ?_
        by_cases hwin : Ewin S t i e₁ y = true
        · rw [if_pos hwin]; have hi_e₁ := (Finset.mem_filter.mp he₁).2
          have hwin_p := of_decide_eq_true (by unfold Ewin at hwin; exact hwin)
          have he₁_surv : e₁ ∈ surv := Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, fun v hv => by
            have hvB := (Finset.mem_sdiff.mp hv).2
            simpa [y, hvB] using hwin_p.1 v (Finset.mem_erase.mpr ⟨fun h => hvB (h ▸ hiB), (Finset.mem_sdiff.mp hv).1⟩)⟩
          have he₁_in_Ca : e₁ ∈ C a := by
            rw [hC_comp a e₀ he₀]; exact Finset.mem_filter.mpr ⟨he₁_surv, Relation.EqvGen.rel _ _ ⟨hC_sub a he₀, he₁_surv,
              Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_inter.mpr ⟨hie₀, Finset.mem_inter.mpr ⟨hi_e₁, hiB⟩⟩⟩⟩⟩
          obtain ⟨u₁, hu₁, v₁, hv₁, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (C a).card)
          obtain ⟨e', he', hne'⟩ : ∃ e' ∈ C a, e' ≠ e₁ := by
            by_cases h : u₁ = e₁ <;> [exact ⟨v₁, hv₁, fun h' => huv (h.trans h'.symm)⟩; exact ⟨u₁, hu₁, h⟩]
          have hconn' : conn e₁ e' := (Finset.mem_filter.mp (by rwa [hC_comp a e₁ he₁_in_Ca] at he' : e' ∈ comp e₁)).2
          obtain ⟨e₂, hne₂, hadj₂⟩ := eqvGen_has_neighbor hadj_sym hconn' hne'.symm
          obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hadj₂.2.2
          have hinter₂ : S e₂ ∩ S e₁ ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨w, Finset.mem_inter.mpr
            ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1⟩⟩
          have hcl₂ : clauseOn ((S e₂ \ S e₁) \ B) (t e₂) y = true := (clauseOn_eq_true _ _ _).mpr fun v hv => by
            have hvB := (Finset.mem_sdiff.mp hv).2; simp only [y, hvB, ↓reduceIte]
            exact (Finset.mem_filter.mp hadj₂.2.1).2 v (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1, hvB⟩)
          calc (1 : ℝ) = if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then 1 else 0 := by
                simp only [Pi.inf_apply, bool_inf_eq_true, hwin, hcl₂, and_self, ↓reduceIte]
            _ ≤ _ := Finset.single_le_sum
                (f := fun e₂ : Fin N => if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_filter.mpr ⟨Finset.mem_univ e₂, hne₂, hinter₂⟩)
        · rw [if_neg hwin]; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      · rw [if_neg h2]; exact Finset.sum_nonneg fun _ _ => avg_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hW_sub : (Finset.univ : Finset (Fin M)).biUnion W ⊆ B := fun i hi => by
      obtain ⟨a, _, hia⟩ := Finset.mem_biUnion.mp hi; obtain ⟨e, _, hie⟩ := Finset.mem_biUnion.mp hia
      exact (Finset.mem_inter.mp hie).2
    calc _ ≤ ∑ a : Fin M, ∑ i ∈ W a, _ := Finset.sum_le_sum fun a _ => hper_a a
      _ = ∑ i ∈ (Finset.univ : Finset (Fin M)).biUnion W, _ :=
            (Finset.sum_biUnion fun a _ b _ hab => Finset.disjoint_iff_inter_eq_empty.mpr (hW_disj a b hab.symm)).symm
      _ ≤ ∑ i ∈ B, _ := Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun _ _ _ => avg_nonneg fun _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hlog16 : log 16 = 4 * log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; push_cast; ring
  dsimp only at hdisj_or; rw [hlog16] at hdisj_or ⊢
  linarith [mul_le_mul_of_nonneg_left hge2_le h2lu5_nn]

theorem thm4c_kdnf_master {n N k j d u : ℕ} (S : Fin N → Finset (Fin n)) (t : Fin N → Fin n → Bool)
    (q : Fin n → Fin n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hS : ∀ e, (S e).card = k ∧ ((S e).image q).card ≤ 1 ∧ ∀ b ≠ e, (S e ∩ S b).card ≤ j)
    (hv : ∀ v, (Finset.univ.filter (fun b : Fin N => {v} ∩ S b ≠ ∅)).card ≤ d ∧
      (Finset.univ.filter (fun a : Fin n => q a = v)).card ≤ u)
    (hlll : 8 * k * d ≤ 2 ^ (k - j)) :
    let f : (Fin n → Bool) → Bool := fun x => ⨆ e, ⨅ v ∈ S e, (x v == t e v)
    entB f ≤ (2 + 2 * log (16 / p) + 4 / 3 * (2 * log (u : ℝ) + 5) * (k : ℝ) * (d : ℝ) * ((1 + p) / 2) ^ (k - j)) *
      totalInfluence f := by
  intro f
  have hconst_case : ∀ c : Bool, f = (fun _ => c) → entB f ≤
      (2 + 2 * log (16 / p) + 4 / 3 * (2 * log (u : ℝ) + 5) * (k : ℝ) * (d : ℝ) * ((1 + p) / 2) ^ (k - j)) *
        totalInfluence f := fun c hc => by
    rw [hc, entB_const, totalInfluence_eq_sum_piv, Finset.sum_eq_zero fun _ _ => by simp [avg], mul_zero]
  by_cases hN0 : N = 0
  · exact hconst_case false (funext fun x => (iSup_bool_eq_false _).mpr fun e => by exfalso; have := e.isLt; omega)
  by_cases hk0 : k = 0
  · refine hconst_case true (funext fun x => (iSup_bool_eq_true _).mpr ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, ?_⟩)
    rw [Finset.card_eq_zero.mp ((hS ⟨0, Nat.pos_of_ne_zero hN0⟩).1.trans hk0)]
    exact le_antisymm le_top (le_iInf fun _ => le_iInf fun h => (Finset.notMem_empty _ h).elim)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [(hS ⟨0, Nat.pos_of_ne_zero hN0⟩).1]; omega : 0 < (S ⟨0, Nat.pos_of_ne_zero hN0⟩).card)
  have hu1 : 1 ≤ u := le_trans (Finset.one_le_card.mpr ⟨v₀, by simp⟩) (hv (q v₀)).2
  have h2lu5_nn : 0 ≤ 2 * log (u : ℝ) + 5 := by linarith [log_nonneg (by exact_mod_cast hu1 : (1 : ℝ) ≤ (u : ℝ))]
  have hrm := restr_russo_margulis f hp0 hp1.le
  have hF_bd : ∀ B : Finset (Fin n), restrF f B ≤
      (2 + 2 * log 16) * ∑ i ∈ B, avg (fun y => if f y != f (fl y i) then (1 : ℝ) else 0) +
      (2 * log (u : ℝ) + 5) * ∑ i ∈ B, ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
        ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
          (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ ((S e₂ \ S e₁) \ B).card * Zprob (Ewin S t i e₁) := fun B => by
    unfold restrF
    have havg1 : avg (fun z => totalInfluence (restr f B z)) = ∑ i ∈ B, avg (fun y => if f y != f (fl y i) then (1 : ℝ) else 0) := by
      simp_rw [totalInfluence_eq_sum_piv]; rw [avg_sum]; simp_rw [avg_restr_piv_coord f B]
      rw [← Finset.sum_subset (Finset.subset_univ B) (fun i _ hi => if_neg hi)]
      exact Finset.sum_congr rfl fun i hi => if_pos hi
    have havg2 : ∀ i ∈ B, avg (fun z => avg (fun x => let y := fun j => if j ∈ B then x j else z j
        ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e), ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
          if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then (1 : ℝ) else 0)) ≤
        ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e), ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
          (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ ((S e₂ \ S e₁) \ B).card * Zprob (Ewin S t i e₁) := fun i _ => by
      rw [avg_restr_pair B (fun y => ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
        ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
          if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then (1 : ℝ) else 0), avg_sum]
      refine Finset.sum_le_sum fun e₁ he₁ => ?_; rw [avg_sum]; refine Finset.sum_le_sum fun e₂ _ => ?_
      rw [show (fun y => if (Ewin S t i e₁ ⊓ clauseOn ((S e₂ \ S e₁) \ B) (t e₂)) y then (1 : ℝ) else 0) =
        fun y => if (clauseOn ((S e₂ \ S e₁) \ B) (t e₂) ⊓ Ewin S t i e₁) y then (1 : ℝ) else 0 from
          funext fun y => by simp only [Pi.inf_apply, bool_inf_eq_true, and_comm], ← Zprob_eq_avg]
      exact kdnf_lll_cond S t (fun e => (hS e).1) (fun e => (hS e).2.2) (fun v => (hv v).1) hlll i e₁
        (Finset.mem_filter.mp he₁).2 _ (Disjoint.mono_left Finset.sdiff_subset Finset.sdiff_disjoint)
        ((Finset.card_le_card (Finset.sdiff_subset.trans Finset.sdiff_subset)).trans (le_of_eq (hS e₂).1)) (t e₂)
    refine (avg_mono fun z => kdnf_restr_ptwise S t q hk1 hu1 (fun e => (hS e).1) (fun e => (hS e).2.1) (fun v => (hv v).2) B z).trans ?_
    have hf_eq : (fun x => ⨆ e, clauseOn (S e) (t e) x) = f := rfl
    rw [avg_add, avg_const_mul, avg_const_mul, avg_sum, hf_eq, havg1]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum havg2) h2lu5_nn)
  have hHp_bd : restrHp f p ≤ p * ((2 + 2 * log 16) + 4 / 3 * (2 * log (u : ℝ) + 5) * (k : ℝ) * (d : ℝ) * ((1 + p) / 2) ^ (k - j)) *
      totalInfluence f := by
    have hbern_le : restrHp f p ≤ (2 + 2 * log 16) * bernA Finset.univ (fun B => ∑ i ∈ B, avg (fun y => if f y != f (fl y i) then (1 : ℝ) else 0)) p +
        (2 * log (u : ℝ) + 5) * bernA Finset.univ (fun B => ∑ i ∈ B, ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
          ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
            (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ ((S e₂ \ S e₁) \ B).card * Zprob (Ewin S t i e₁)) p := by
      unfold restrHp bernA
      refine (Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hF_bd B)
        (mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _))).trans_eq ?_
      rw [Finset.sum_congr rfl fun B _ => mul_add _ _ _, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    have hterm1 : bernA Finset.univ (fun B => ∑ i ∈ B, avg (fun y => if f y != f (fl y i) then (1 : ℝ) else 0)) p = p * totalInfluence f := by
      rw [bernA_sum_mem, totalInfluence_eq_sum_piv]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      unfold bernA; rw [← Finset.sum_mul]; have h1 := bernA_const (Finset.univ.erase i) p; unfold bernA at h1; simp only [mul_one] at h1; rw [h1, one_mul]
    have hterm2 : bernA Finset.univ (fun B => ∑ i ∈ B, ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
          ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
            (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ ((S e₂ \ S e₁) \ B).card * Zprob (Ewin S t i e₁)) p ≤
        p * ((4 / 3 : ℝ) * (k : ℝ) * (d : ℝ) * ((1 + p) / 2) ^ (k - j)) * totalInfluence f := by
      rw [bernA_sum_mem, totalInfluence_eq_sum_piv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hp0.le
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hswap : bernA (Finset.univ.erase i) (fun B' => ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
            ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
              (4 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ ((S e₂ \ S e₁) \ insert i B').card * Zprob (Ewin S t i e₁)) p =
          ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e), ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
            (4 / 3 : ℝ) * bernA (Finset.univ.erase i) (fun B' => (2 : ℝ)⁻¹ ^ ((S e₂ \ S e₁) \ B').card) p * Zprob (Ewin S t i e₁) := by
        unfold bernA; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₁ he₁ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e₂ _ => ?_
        have hi_e₁ := (Finset.mem_filter.mp he₁).2
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun B' _ => ?_
        rw [show (S e₂ \ S e₁) \ insert i B' = (S e₂ \ S e₁) \ B' by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hv => h2 (Or.inr hv)⟩, fun ⟨⟨h2, h1⟩, hB⟩ => ⟨⟨h2, h1⟩, by rintro (rfl | hv); exact h1 hi_e₁; exact hB hv⟩⟩]
        ring
      rw [hswap]
      have hper_e₁ : ∀ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e),
          ∑ e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
            (4 / 3 : ℝ) * bernA (Finset.univ.erase i) (fun B' => (2 : ℝ)⁻¹ ^ ((S e₂ \ S e₁) \ B').card) p * Zprob (Ewin S t i e₁) ≤
          ((4 / 3 : ℝ) * (k : ℝ) * (d : ℝ) * ((1 + p) / 2) ^ (k - j)) * Zprob (Ewin S t i e₁) := fun e₁ he₁ => by
        have hi_e₁ := (Finset.mem_filter.mp he₁).2
        have hne_deg : (Finset.univ.filter (fun e₂ : Fin N => e₂ ≠ e₁ ∧ S e₂ ∩ S e₁ ≠ ∅)).card ≤ k * d := by
          have hsub : Finset.univ.filter (fun e₂ : Fin N => e₂ ≠ e₁ ∧ S e₂ ∩ S e₁ ≠ ∅) ⊆
              (S e₁).biUnion (fun v => Finset.univ.filter (fun b : Fin N => {v} ∩ S b ≠ ∅)) := fun e₂ he₂ => by
            obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp he₂).2.2
            exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).2, Finset.mem_filter.mpr ⟨Finset.mem_univ e₂,
              Finset.nonempty_iff_ne_empty.mp ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self v, (Finset.mem_inter.mp hv).1⟩⟩⟩⟩
          calc _ ≤ _ := Finset.card_le_card hsub
            _ ≤ ∑ v ∈ S e₁, (Finset.univ.filter (fun b : Fin N => {v} ∩ S b ≠ ∅)).card := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ S e₁, d := Finset.sum_le_sum fun v _ => (hv v).1
            _ = k * d := by simp [(hS e₁).1]
        calc _ ≤ ∑ _e₂ ∈ Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅),
                ((4 / 3 : ℝ) * ((1 + p) / 2) ^ (k - j) * Zprob (Ewin S t i e₁)) := Finset.sum_le_sum fun e₂ he₂ => by
              rw [bernA_half_sdiff (Finset.univ.erase i) (S e₂ \ S e₁)
                (fun v hv => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hi_e₁), Finset.mem_univ v⟩) p]
              have hcard_ge : k - j ≤ (S e₂ \ S e₁).card := by
                have hsum := Finset.card_sdiff_add_card_inter (S e₂) (S e₁)
                have hinter : (S e₂ ∩ S e₁).card ≤ j := by rw [Finset.inter_comm]; exact (hS e₁).2.2 e₂ (Finset.mem_filter.mp he₂).2.1
                have hk2 := (hS e₂).1; omega
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by linarith) (by linarith) hcard_ge) (by norm_num)) (Zprob_nonneg _)
          _ = ((Finset.univ.filter (fun e : Fin N => e ≠ e₁ ∧ S e ∩ S e₁ ≠ ∅)).card : ℝ) *
                ((4 / 3 : ℝ) * ((1 + p) / 2) ^ (k - j) * Zprob (Ewin S t i e₁)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((k * d : ℕ) : ℝ) * ((4 / 3 : ℝ) * ((1 + p) / 2) ^ (k - j) * Zprob (Ewin S t i e₁)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hne_deg)
                (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) (Zprob_nonneg _))
          _ = _ := by push_cast; ring
      have hpart : ∑ e₁ ∈ Finset.univ.filter (fun e : Fin N => i ∈ S e), Zprob (Ewin S t i e₁) =
          avg (fun y => if f y != f (fl y i) then (1 : ℝ) else 0) := by
        simp_rw [Zprob_eq_avg, ← avg_sum]; exact congrArg avg (funext fun y => (kdnf_piv_partition S t i y).symm)
      exact (Finset.sum_le_sum hper_e₁).trans_eq (by rw [← Finset.mul_sum, hpart])
    rw [hterm1] at hbern_le; linarith [mul_le_mul_of_nonneg_left hterm2 h2lu5_nn]
  have hdiv : restrHp f p / p ≤ ((2 + 2 * log 16) + 4 / 3 * (2 * log (u : ℝ) + 5) * (k : ℝ) * (d : ℝ) * ((1 + p) / 2) ^ (k - j)) *
      totalInfluence f := (div_le_iff₀ hp0).mpr (by linarith)
  rw [show log (16 / p) = log 16 + log (1 / p) by rw [log_div (by norm_num) hp0.ne', one_div, log_inv]; ring]; linarith

end OMA.FEIR34H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R34.H1 := by
  dsimp only [OMA.R_wpc_entropy_influence_conjecture_R34.H1]
  intro n N S
  exact ⟨fun E hE => ⟨fun W T x hx0 hx1 hT hlll => OMA.FEIR34H1.thm4a_cond_lll S E hE W T x hx0 hx1 hT hlll,
    fun hdisj => OMA.FEIR34H1.thm4b_disjoint_or S E hE hdisj⟩,
    fun k j d u t q p hp0 hp1 hS hv hlll => OMA.FEIR34H1.thm4c_kdnf_master S t q p hp0 hp1 hS hv hlll⟩
