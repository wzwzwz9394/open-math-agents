import OMAReductions.R_wpc_entropy_influence_conjecture_R35

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R35.H1`

We prove all five Phase-65 theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R35.H1` using purely finite sums and elementary real
analysis (zero `MeasureTheory` and zero integrals):

1. **$\mathbb{Z}_4$ Boolean-Product Lift**: unit modulus, exact squaring `f^2 = sgn (g₁ ∆ g₂)`,
   exact convex-mixture spectrum `P f S = (fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2`, exact
   influence average, and two-sided entropy sandwich `(Hb g₁ + Hb g₂)/2 ≤ H f ≤ (Hb g₁ + Hb g₂)/2 + log 2`.
2. **All-Product Fourier-Entropy Metric Theorem**: exact product spectrum, product entropy
   additivity, universal `u_c` subadditivity at `c = 1`, and Cauchy–Schwarz tensor-product closure.
3. **Universal 2-Valued All-Powers & Shared-Support Metric (`P65-1B`)**: exact 2-valued entropy
   decomposition `H(twoVal E θ) = u_c(θ)^2 + c H_E sin^2(θ/2)`, analytic subadditivity of `u_c`
   for all `c ∈ [0, 1]`, 2D Minkowski closure, and inductive all-powers bound `H(f^m) ≤ m^2 H(f)`.
4. **Exact Boolean Derivative Shift-Invariance**: exact pivotal indicator formula, coordinate
   shift invariance `I_j(f · f_z) = I_j(f · f_{z⊕j})`, and upper bound `≤ min 1 (2 I_j f)`.
5. **Triangle-Shift Peeling Quadratic Concentration (`T3-Peel`)**: exact 2D Fourier expansion of
   `h_tri c`, Jensen nonnegativity, discrete entropy tensorization, concave-perspective `Fpersp`
   4-bucket Jensen bound, and elementary degree-6 polynomial bound `B_tri(q) ≤ 6 q^2` on `[0, 1/2]`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR35H1

open OMA.S_wpc_entropy_influence_conjecture Finset
open scoped symmDiff

/-! ### Part 0: Core Discrete Fourier, Complex Fourier, & Binary Entropy Toolkit -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x, g x

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

private noncomputable def fhc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℂ :=
  (2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)

private noncomputable def Pc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℝ :=
  ‖fhc g S‖ ^ 2

private noncomputable def Hc {n : ℕ} (g : (Fin n → Bool) → ℂ) : ℝ :=
  ∑ S : Finset (Fin n), Real.negMulLog (Pc g S)

private noncomputable def h2 (q : ℝ) : ℝ :=
  Real.negMulLog q + Real.negMulLog (1 - q)

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

private lemma bool_symmDiff_eq_xor (a b : Bool) : a ∆ b = xor a b := by
  cases a <;> cases b <;> rfl

private lemma sgn_symmDiff (a b : Bool) : sgn (a ∆ b) = sgn a * sgn b := by
  rw [bool_symmDiff_eq_xor, sgn_xor]

private lemma fl_invol {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]

private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x :=
  fl_invol i x

private lemma symmDiff_invol {n : ℕ} (z : Fin n → Bool) :
    Function.Involutive (fun x : Fin n → Bool => x ∆ z) := by
  intro x; ext j
  change (x j ∆ z j) ∆ z j = x j
  cases x j <;> cases z j <;> decide

private lemma fl_symmDiff_left {n : ℕ} (x z : Fin n → Bool) (i : Fin n) :
    fl (x ∆ z) i = fl x i ∆ z := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [fl, Function.update_self, Pi.symmDiff_apply]
    cases x j <;> cases z j <;> decide
  · simp only [fl, Pi.symmDiff_apply, Function.update_of_ne hj]

private lemma fl_symmDiff_right {n : ℕ} (x z : Fin n → Bool) (i : Fin n) :
    x ∆ fl z i = fl (x ∆ z) i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [fl, Function.update_self, Pi.symmDiff_apply]
    cases x j <;> cases z j <;> decide
  · simp only [fl, Pi.symmDiff_apply, Function.update_of_ne hj]

private lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

private lemma avg_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg, ← Finset.mul_sum]; ring

private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

private lemma avg_mono {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hgh : ∀ x, g x ≤ h x) :
    avg g ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x) (by positivity)

private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  simp only [avg, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (fl x i)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (fl_invol i).toPerm g

private lemma avg_symmDiff {n : ℕ} (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (x ∆ z)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (symmDiff_invol z).toPerm g

private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring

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
      have := congrArg (fun T => T.erase j) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]; intro S hS him
      rw [Finset.mem_image] at him; rcases him with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))

private lemma chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x * chi T x = chi (S ∆ T) x := by
  unfold chi
  have h1 : ∏ i ∈ S, sgn (x i) = (∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have h2 : ∏ i ∈ T, sgn (x i) = (∏ i ∈ T \ S, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i) := by
    rw [Finset.inter_comm S T, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hsq : (∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simpa [sq] using sgn_sq (x i)
  have hsd : S ∆ T = (S \ T) ∪ (T \ S) := by ext i; simp [Finset.mem_symmDiff]
  have hdisj : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    exact (Finset.mem_sdiff.mp hi1).2 (Finset.mem_sdiff.mp hi2).1
  rw [hsd, Finset.prod_union hdisj, h1, h2]
  calc ((∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i)) *
        ((∏ i ∈ T \ S, sgn (x i)) * ∏ i ∈ S ∩ T, sgn (x i))
      = (∏ i ∈ S \ T, sgn (x i)) * (∏ i ∈ T \ S, sgn (x i)) *
          ((∏ i ∈ S ∩ T, sgn (x i)) * (∏ i ∈ S ∩ T, sgn (x i))) := by ring
    _ = (∏ i ∈ S \ T, sgn (x i)) * ∏ i ∈ T \ S, sgn (x i) := by rw [hsq, mul_one]

private lemma chi_symmDiff_arg {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (x ∆ y) = chi S x * chi S y := by
  unfold chi; simp_rw [Pi.symmDiff_apply, sgn_symmDiff, Finset.prod_mul_distrib]

private lemma sum_fset_chi {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), chi S x * chi S y = if x = y then (2 : ℝ) ^ n else 0 := by
  have h : ∀ S : Finset (Fin n),
      chi S x * chi S y = ∏ i : Fin n, (if i ∈ S then sgn (x i) * sgn (y i) else 1) := by
    intro S; unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
      mul_one]
    exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  simp_rw [h]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
    ext S; simp, sum_powerset_prod_ite]
  by_cases hxy : x = y
  · subst hxy; rw [if_pos rfl]
    have h2 : ∀ i : Fin n, sgn (x i) * sgn (x i) + 1 = 2 := fun i => by cases x i <;> norm_num [sgn]
    simp [h2]
  · rw [if_neg hxy]
    have hex : ∃ j : Fin n, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨j, hj⟩ := hex; refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    cases hxj : x j <;> cases hyj : y j <;> simp_all [sgn]

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) :
    avg (fun x => chi S x) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS; simp [chi, avg_const]
  · rw [if_neg hS]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hneg : ∀ x : Fin n → Bool, chi S (fl x i) = -chi S x := by
      intro x; unfold chi fl
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 := avg_flip i (fun x => chi S x)
    have h2 : avg (fun x => chi S (fl x i)) = -avg (fun x => chi S x) := by
      rw [congrArg avg (funext hneg)]
      simpa using avg_const_mul (-1) (fun x => chi S x)
    linarith

private lemma avg_chi_mul_chi {n : ℕ} (S T : Finset (Fin n)) :
    avg (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi]; rw [avg_chi]
  have hiff : S ∆ T = ∅ ↔ S = T := symmDiff_eq_bot
  by_cases h : S = T
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private lemma fourier_inversion {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    g x = ∑ S : Finset (Fin n), fh g S * chi S x := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  symm
  calc ∑ S : Finset (Fin n), fh g S * chi S x
      = (2 : ℝ)⁻¹ ^ n * ∑ S : Finset (Fin n), ∑ y, g y * (chi S y * chi S x) := by
        simp only [fh, avg]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_assoc, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = (2 : ℝ)⁻¹ ^ n * ∑ y, g y * ∑ S : Finset (Fin n), chi S y * chi S x := by
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = (2 : ℝ)⁻¹ ^ n * (g x * (2 : ℝ) ^ n) := by
        congr 1; simp [sum_fset_chi]
    _ = g x := by rw [inv_pow]; field_simp

private lemma parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n), fh g S ^ 2 = avg (fun x => g x ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc ∑ S : Finset (Fin n), fh g S ^ 2
      = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ S : Finset (Fin n),
          ∑ x, ∑ y, g x * g y * (chi S x * chi S y) := by
        simp only [fh, avg]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_
        rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, ∑ y, g x * g y *
          ∑ S : Finset (Fin n), chi S x * chi S y := by
        congr 1; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by
        congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
    _ = avg (fun x => g x ^ 2) := by
        unfold avg
        have h : ∑ x : Fin n → Bool, g x * g x * (2 : ℝ) ^ n = (2 : ℝ) ^ n * ∑ x, g x ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [h, inv_pow]; field_simp

private lemma fh_eq_fourier {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fh (fun x => sgn (f x)) S = fourier f S := by
  unfold fh avg chi S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]

private lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [← fh_eq_fourier, parseval]
  have h1 : (fun x : Fin n → Bool => sgn (f x) ^ 2) = fun _ => 1 := funext fun x => sgn_sq (f x)
  rw [h1, avg_const]

private lemma fh_fl {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (fun x => g (fl x i)) S = if i ∈ S then -fh g S else fh g S := by
  have hchi_fl : ∀ x : Fin n → Bool, chi S (fl x i) = if i ∈ S then -chi S x else chi S x := by
    intro x; by_cases hi : i ∈ S
    · rw [if_pos hi]; unfold chi fl
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    · rw [if_neg hi]; unfold chi fl
      exact Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
  unfold fh
  rw [← avg_flip i (fun x => g (fl x i) * chi S x)]
  simp_rw [fl_fl, hchi_fl]
  by_cases hi : i ∈ S
  · rw [if_pos hi]; simp only [if_pos hi, mul_neg]
    simpa [fh] using avg_const_mul (-1) (fun x => g x * chi S x)
  · rw [if_neg hi]; simp only [if_neg hi]

private lemma fh_lap_coord {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (fun x => (g x - g (fl x i)) / 2) S = if i ∈ S then fh g S else 0 := by
  have hlin : fh (fun x => (g x - g (fl x i)) / 2) S =
      (fh g S - fh (fun x => g (fl x i)) S) / 2 := by
    unfold fh
    rw [show avg (fun x => (g x - g (fl x i)) / 2 * chi S x) =
      (1 / 2 : ℝ) * avg (fun x => g x * chi S x - g (fl x i) * chi S x) by
      rw [← avg_const_mul]; exact congrArg avg (funext fun x => by ring)]
    rw [avg_sub]; ring
  rw [hlin, fh_fl]; by_cases hi : i ∈ S <;> simp [hi]

private lemma fh_avg_coord {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (fun x => (g x + g (fl x i)) / 2) S = if i ∉ S then fh g S else 0 := by
  have hlin : fh (fun x => (g x + g (fl x i)) / 2) S =
      (fh g S + fh (fun x => g (fl x i)) S) / 2 := by
    unfold fh
    rw [show avg (fun x => (g x + g (fl x i)) / 2 * chi S x) =
      (1 / 2 : ℝ) * avg (fun x => g x * chi S x + g (fl x i) * chi S x) by
      rw [← avg_const_mul]; exact congrArg avg (funext fun x => by ring)]
    rw [avg_add]; ring
  rw [hlin, fh_fl]; by_cases hi : i ∈ S <;> simp [hi]

private lemma fhc_re {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    (fhc g S).re = fh (fun x => (g x).re) S := by
  unfold fhc fh avg chi
  have hpow : (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  have hprod : (∏ i ∈ S, (sgn (x i) : ℂ)) = ((∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma fhc_im {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    (fhc g S).im = fh (fun x => (g x).im) S := by
  unfold fhc fh avg chi
  have hpow : (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  have hprod : (∏ i ∈ S, (sgn (x i) : ℂ)) = ((∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by push_cast; rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma Pc_eq_re_im {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    Pc g S = fh (fun x => (g x).re) S ^ 2 + fh (fun x => (g x).im) S ^ 2 := by
  unfold Pc
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, fhc_re, fhc_im]; ring

private lemma parseval_complex {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    ∑ S : Finset (Fin n), Pc g S = avg (fun x => ‖g x‖ ^ 2) := by
  simp_rw [Pc_eq_re_im, Finset.sum_add_distrib, parseval, ← avg_add]
  refine congrArg avg (funext fun x => ?_)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma fhc_add {n : ℕ} (g h : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    fhc (fun x => g x + h x) S = fhc g S + fhc h S := by
  unfold fhc; simp_rw [add_mul, Finset.sum_add_distrib, mul_add]

private lemma fhc_const_mul {n : ℕ} (c : ℂ) (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    fhc (fun x => c * g x) S = c * fhc g S := by
  unfold fhc
  calc (2⁻¹ ^ n : ℂ) * ∑ x, c * g x * ∏ i ∈ S, (sgn (x i) : ℂ)
      = (2⁻¹ ^ n : ℂ) * (c * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)) := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    _ = c * ((2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)) := by ring

private lemma fhc_ofReal {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fhc (fun x => (g x : ℂ)) S = (fh g S : ℂ) := by
  apply Complex.ext
  · rw [fhc_re]; simp
  · rw [fhc_im, Complex.ofReal_im]; simp [fh, avg]

private lemma negMulLog_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + b * Real.negMulLog a := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp
  · rcases hb.eq_or_lt with rfl | hb'
    · simp
    · unfold Real.negMulLog; rw [Real.log_mul ha'.ne' hb'.ne']; ring

private lemma negMulLog_nonneg_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.negMulLog x := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · unfold Real.negMulLog
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
    nlinarith

private lemma h2_symm (q : ℝ) : h2 (1 - q) = h2 q := by
  unfold h2; rw [sub_sub_cancel, add_comm]

private lemma h2_zero : h2 0 = 0 := by simp [h2]

private lemma h2_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ h2 q :=
  add_nonneg (negMulLog_nonneg_of_Icc hq0 hq1) (negMulLog_nonneg_of_Icc (by linarith) (by linarith))

private lemma h2_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) h2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, h2]
  have h1 := Real.concaveOn_negMulLog.2 hx.1 hy.1 ha hb hab
  have h2' := Real.concaveOn_negMulLog.2 (show 0 ≤ 1 - x by linarith [hx.2])
    (show 0 ≤ 1 - y by linarith [hy.2]) ha hb hab
  simp only [smul_eq_mul] at h1 h2'
  have heq : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by nlinarith
  rw [heq] at h2'
  linarith

private lemma h2_monotoneOn_half : MonotoneOn h2 (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  by_cases hx12 : x = 1 / 2
  · have hy12 : y = 1 / 2 := by linarith [hy.2]
    rw [hx12, hy12]
  · have hxlt : x < 1 / 2 := lt_of_le_of_ne hx.2 hx12
    have hden : 0 < 1 - 2 * x := by linarith
    set lam : ℝ := (1 - x - y) / (1 - 2 * x)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith [hx.2, hy.2]) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hcomb : lam * x + (1 - lam) * (1 - x) = y := by
      have hmul : lam * (1 - 2 * x) = 1 - x - y := div_mul_cancel₀ _ hden.ne'
      linarith
    have hconc := h2_concaveOn.2 (x := x) (y := 1 - x) ⟨hx.1, by linarith [hx.2]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ hlam0 (show 0 ≤ 1 - lam by linarith) (by ring)
    simp only [smul_eq_mul] at hconc
    rw [hcomb, h2_symm] at hconc
    linarith

private lemma h2_div_antitone {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    h2 y / y ≤ h2 x / x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hconc := h2_concaveOn.2 ⟨le_rfl, zero_le_one⟩ ⟨hy0.le, hy1⟩
    (show 0 ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy0]; exact hxy)
    (div_nonneg hx0.le hy0.le) (by ring)
  simp only [smul_eq_mul, h2_zero, mul_zero, zero_add] at hconc
  have heq : x / y * y = x := div_mul_cancel₀ x hy0.ne'
  rw [heq] at hconc
  rw [div_le_div_iff₀ hy0 hx0]
  have hmul := mul_le_mul_of_nonneg_left hconc hy0.le
  have : y * (x / y * h2 y) = h2 y * x := by field_simp [hy0.ne']
  linarith

private lemma h2_subadd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    h2 (a + b) ≤ h2 a + h2 b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp [h2_zero]
  · rcases hb.eq_or_lt with rfl | hb'
    · simp [h2_zero]
    · have h1 := h2_div_antitone ha' (by linarith) hab
      have h2' := h2_div_antitone hb' (by linarith) hab
      have hab_pos : 0 < a + b := by linarith
      rw [div_le_div_iff₀ hab_pos ha'] at h1
      rw [div_le_div_iff₀ hab_pos hb'] at h2'
      nlinarith

private lemma abs_h2_sub_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |h2 x - h2 y| ≤ h2 |x - y| := by
  have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → |h2 u - h2 v| ≤ h2 (v - u) :=
    fun u v hu0 huv hv1 => by
      have h1 : h2 v - h2 u ≤ h2 (v - u) := by
        have := h2_subadd hu0 (sub_nonneg.mpr huv) (by linarith)
        rw [add_sub_cancel] at this; linarith
      have h2' : h2 u - h2 v ≤ h2 (v - u) := by
        have := h2_subadd (show 0 ≤ 1 - v by linarith) (sub_nonneg.mpr huv) (by linarith)
        rw [show (1 - v) + (v - u) = 1 - u by ring, h2_symm, h2_symm] at this
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hle x y hx0 hxy hy1
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_sub_comm]; exact hle y x hy0 hyx hx1

private lemma sqrt_h2_concaveOn_half : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) (fun t => Real.sqrt (h2 t)) := by
  refine ⟨convex_Icc 0 (1 / 2), fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hux : 0 ≤ h2 x := h2_nonneg hx.1 (by linarith [hx.2])
  have huy : 0 ≤ h2 y := h2_nonneg hy.1 (by linarith [hy.2])
  have hstep1 : a * Real.sqrt (h2 x) + b * Real.sqrt (h2 y) ≤ Real.sqrt (a * h2 x + b * h2 y) := by
    rw [← Real.sqrt_sq (add_nonneg (mul_nonneg ha (Real.sqrt_nonneg _))
      (mul_nonneg hb (Real.sqrt_nonneg _)))]
    refine Real.sqrt_le_sqrt ?_
    have hsq : (a * Real.sqrt (h2 x) + b * Real.sqrt (h2 y)) ^ 2 =
        a ^ 2 * h2 x + 2 * a * b * (Real.sqrt (h2 x) * Real.sqrt (h2 y)) + b ^ 2 * h2 y := by
      rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hux, Real.sq_sqrt huy]; ring
    have ham : 2 * (Real.sqrt (h2 x) * Real.sqrt (h2 y)) ≤ h2 x + h2 y := by
      have := sq_nonneg (Real.sqrt (h2 x) - Real.sqrt (h2 y))
      nlinarith [Real.sq_sqrt hux, Real.sq_sqrt huy]
    have h1 : a * b * (2 * (Real.sqrt (h2 x) * Real.sqrt (h2 y))) ≤ a * b * (h2 x + h2 y) :=
      mul_le_mul_of_nonneg_left ham (mul_nonneg ha hb)
    nlinarith [hab]
  have hconc := h2_concaveOn.2 ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ ha hb hab
  simp only [smul_eq_mul] at hconc
  exact hstep1.trans (Real.sqrt_le_sqrt hconc)

private lemma sqrt_h2_shift_sub_le {d a b : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hab : a ≤ b)
    (hdb : d + b ≤ 1 / 2) :
    Real.sqrt (h2 (d + b)) - Real.sqrt (h2 (d + a)) ≤ Real.sqrt (h2 b) - Real.sqrt (h2 a) := by
  rcases hd.eq_or_lt with rfl | hd'
  · simp
  · rcases hab.eq_or_lt with rfl | hab'
    · simp
    · have hden : 0 < d + b - a := by linarith
      set t : ℝ := d / (d + b - a)
      have ht0 : 0 ≤ t := div_nonneg hd'.le hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      have ha_mem : a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha, by linarith⟩
      have hdb_mem : d + b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, hdb⟩
      have h1 := sqrt_h2_concaveOn_half.2 ha_mem hdb_mem ht0 (show 0 ≤ 1 - t by linarith) (by ring)
      have h2' := sqrt_h2_concaveOn_half.2 ha_mem hdb_mem (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      simp only [smul_eq_mul] at h1 h2'
      have heq1 : t * a + (1 - t) * (d + b) = b := by dsimp [t]; field_simp [hden.ne']; ring
      have heq2 : (1 - t) * a + t * (d + b) = d + a := by dsimp [t]; field_simp [hden.ne']; ring
      rw [heq1] at h1; rw [heq2] at h2'
      linarith

/-! ### Part 1: Theorem 1 — $\mathbb{Z}_4$ Boolean-Product Lift -/

private lemma negMulLog_mid_le_log2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog ((a + b) / 2) - (Real.negMulLog a + Real.negMulLog b) / 2 ≤
      ((a + b) / 2) * Real.log 2 := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    simp only [Real.negMulLog]
    rw [Real.log_div hab_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    have ha_log : a * Real.log a ≤ a * Real.log (a + b) := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log ha_pos (by linarith)) ha_pos.le
    have hb_log : b * Real.log b ≤ b * Real.log (a + b) := by
      rcases hb.eq_or_lt with rfl | hb_pos
      · simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hb_pos (by linarith)) hb_pos.le
    linarith

private theorem thm1_z4_lift {n : ℕ} (g₁ g₂ : (Fin n → Bool) → Bool) :
    let f : (Fin n → Bool) → ℂ := fun x =>
      ((1 + Complex.I) / 2) * (sgn (g₁ x) : ℂ) + ((1 - Complex.I) / 2) * (sgn (g₂ x) : ℂ)
    (∀ x, ‖f x‖ = 1) ∧
    (∀ x, f x ^ 2 = (sgn ((g₁ ∆ g₂) x) : ℂ)) ∧
    (∀ S, Pc f S = (fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2) ∧
    (∑ S : Finset (Fin n), (#S : ℝ) * Pc f S) = (totalInfluence g₁ + totalInfluence g₂) / 2 ∧
    ((∑ S, Real.negMulLog (fourier g₁ S ^ 2)) + ∑ S, Real.negMulLog (fourier g₂ S ^ 2)) / 2 ≤ Hc f ∧
    Hc f ≤ ((∑ S, Real.negMulLog (fourier g₁ S ^ 2)) + ∑ S, Real.negMulLog (fourier g₂ S ^ 2)) / 2 +
      Real.log 2 := by
  intro f
  have hnorm : ∀ x : Fin n → Bool, ‖f x‖ = 1 := fun x => by
    dsimp [f]
    cases g₁ x <;> cases g₂ x
    · have : ((1 + Complex.I) / 2) * (sgn false : ℂ) + ((1 - Complex.I) / 2) * (sgn false : ℂ) = 1 := by
        simp [sgn]; ring
      rw [this, norm_one]
    · have : ((1 + Complex.I) / 2) * (sgn false : ℂ) + ((1 - Complex.I) / 2) * (sgn true : ℂ) = Complex.I := by
        simp [sgn]; ring
      rw [this, Complex.norm_I]
    · have : ((1 + Complex.I) / 2) * (sgn true : ℂ) + ((1 - Complex.I) / 2) * (sgn false : ℂ) = -Complex.I := by
        simp [sgn]; ring
      rw [this, norm_neg, Complex.norm_I]
    · have : ((1 + Complex.I) / 2) * (sgn true : ℂ) + ((1 - Complex.I) / 2) * (sgn true : ℂ) = -1 := by
        simp [sgn]; ring
      rw [this, norm_neg, norm_one]
  have hsq : ∀ x : Fin n → Bool, f x ^ 2 = (sgn ((g₁ ∆ g₂) x) : ℂ) := fun x => by
    dsimp [f]
    change _ = (sgn (g₁ x ∆ g₂ x) : ℂ)
    rw [bool_symmDiff_eq_xor]
    cases g₁ x <;> cases g₂ x <;> simp [sgn] <;> ring_nf <;> simp [Complex.I_sq]
  have hPc : ∀ S : Finset (Fin n), Pc f S = (fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2 := fun S => by
    have hfhc : fhc f S = ((1 + Complex.I) / 2) * (fourier g₁ S : ℂ) +
        ((1 - Complex.I) / 2) * (fourier g₂ S : ℂ) := by
      dsimp [f]
      rw [fhc_add, fhc_const_mul, fhc_const_mul, fhc_ofReal, fhc_ofReal,
        fh_eq_fourier, fh_eq_fourier]
    unfold Pc
    rw [hfhc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hInf : (∑ S : Finset (Fin n), (#S : ℝ) * Pc f S) =
      (totalInfluence g₁ + totalInfluence g₂) / 2 := by
    simp_rw [hPc]; unfold totalInfluence
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hHlb : ((∑ S, Real.negMulLog (fourier g₁ S ^ 2)) +
      ∑ S, Real.negMulLog (fourier g₂ S ^ 2)) / 2 ≤ Hc f := by
    unfold Hc; simp_rw [hPc]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun S _ => ?_
    have hc := Real.concaveOn_negMulLog.2 (sq_nonneg (fourier g₁ S)) (sq_nonneg (fourier g₂ S))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc
    have heq : 1 / 2 * fourier g₁ S ^ 2 + 1 / 2 * fourier g₂ S ^ 2 =
        (fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2 := by ring
    rw [heq] at hc; linarith
  have hHub : Hc f ≤ ((∑ S, Real.negMulLog (fourier g₁ S ^ 2)) +
      ∑ S, Real.negMulLog (fourier g₂ S ^ 2)) / 2 + Real.log 2 := by
    unfold Hc; simp_rw [hPc]
    have hsum_le : ∑ S : Finset (Fin n),
        (Real.negMulLog ((fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2) -
          (Real.negMulLog (fourier g₁ S ^ 2) + Real.negMulLog (fourier g₂ S ^ 2)) / 2) ≤
        ∑ S : Finset (Fin n), ((fourier g₁ S ^ 2 + fourier g₂ S ^ 2) / 2) * Real.log 2 :=
      Finset.sum_le_sum fun S _ => negMulLog_mid_le_log2 (sq_nonneg _) (sq_nonneg _)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib,
      parseval_bool g₁, parseval_bool g₂] at hsum_le
    linarith
  exact ⟨hnorm, hsq, hPc, hInf, hHlb, hHub⟩

/-! ### Part 2: Universal `u_c` Subadditivity Engine (`P65-1B` / `Theorem 2(b)`) -/

private lemma sin_div_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    Real.sin b / b ≤ Real.sin a / a := by
  have haux : ∀ u : ℝ, 0 ≤ u → u ≤ Real.pi / 2 → u * Real.cos u ≤ Real.sin u := fun u hu0 hu1 => by
    let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t => by
      have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
      have h2 : HasDerivAt (fun x => x * Real.cos x) (1 * Real.cos t + t * -Real.sin t) t :=
        (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
      have h3 := h1.sub h2
      rwa [show Real.cos t - (1 * Real.cos t + t * -Real.sin t) = t * Real.sin t by ring] at h3
    have hmono : MonotoneOn g (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
        (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos]))
    have hle := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hu0, hu1⟩ hu0
    dsimp [g] at hle; simp at hle; linarith
  have hanti : AntitoneOn (fun t => Real.sin t / t) (Set.Ioc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 (Real.pi / 2)) ?_ ?_ ?_
    · exact ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id
        fun t ht => ne_of_gt ht.1
    · intro t ht; rw [interior_Ioc] at ht
      exact ((Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.1.ne').differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ioc] at ht
      have hd : HasDerivAt (fun x => Real.sin x / x) ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.1.ne'
      rw [hd.deriv]
      have hle := haux t ht.1.le ht.2.le
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
  exact hanti ⟨ha, le_trans hab hb⟩ ⟨lt_of_lt_of_le ha hab, hb⟩ hab

private noncomputable def uc (c θ : ℝ) : ℝ :=
  Real.sqrt (h2 (c * Real.sin (θ / 2) ^ 2))

private lemma uc_nonneg (c θ : ℝ) : 0 ≤ uc c θ := Real.sqrt_nonneg _

private lemma uc_zero (c : ℝ) : uc c 0 = 0 := by simp [uc, h2_zero]

private lemma uc_neg (c θ : ℝ) : uc c (-θ) = uc c θ := by
  unfold uc; rw [neg_div, Real.sin_neg, neg_sq]

private lemma sin_sq_add_int_mul_pi (x : ℝ) (k : ℤ) :
    Real.sin (x + (k : ℝ) * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) * Real.pi = (x + (n : ℝ) * Real.pi) + Real.pi by ring,
      Real.sin_add_pi, neg_sq, ih]
  | pred n ih =>
    push_cast at ih ⊢
    rw [show x + (-(n : ℝ) - 1) * Real.pi = (x + (-(n : ℝ)) * Real.pi) - Real.pi by ring,
      Real.sin_sub_pi, neg_sq, ih]

private lemma uc_add_int_two_pi (c θ : ℝ) (k : ℤ) :
    uc c (θ + (k : ℝ) * (2 * Real.pi)) = uc c θ := by
  unfold uc
  rw [show (θ + (k : ℝ) * (2 * Real.pi)) / 2 = θ / 2 + (k : ℝ) * Real.pi by ring,
    sin_sq_add_int_mul_pi]

private lemma uc_two_pi_sub (c θ : ℝ) : uc c (2 * Real.pi - θ) = uc c θ := by
  have h := uc_add_int_two_pi c (-θ) 1
  rw [uc_neg] at h
  convert h using 2; push_cast; ring

private lemma sin_sq_half_le_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    Real.sin (t / 2) ^ 2 ≤ 1 / 2 := by
  have hsin : Real.sin (t / 2) ≤ Real.sin (Real.pi / 4) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith)
  have hsin0 : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_pi_div_four] at hsin
  have hsq := sq_le_sq.mpr (show |Real.sin (t / 2)| ≤ |Real.sqrt 2 / 2| by
    rw [abs_of_nonneg hsin0, abs_of_nonneg (by positivity)]; exact hsin)
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq; linarith

private lemma uc_le_uc_pi_sub {c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) :
    uc c t ≤ uc c (Real.pi - t) := by
  unfold uc; refine Real.sqrt_le_sqrt ?_
  have hs_le := sin_sq_half_le_half ht0 ht1
  have hcos : Real.sin ((Real.pi - t) / 2) ^ 2 = 1 - Real.sin (t / 2) ^ 2 := by
    rw [show (Real.pi - t) / 2 = Real.pi / 2 - t / 2 by ring, Real.sin_pi_div_two_sub]
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  rw [hcos]
  set p := c * Real.sin (t / 2) ^ 2; set q := c * (1 - Real.sin (t / 2) ^ 2)
  have hp0 : 0 ≤ p := mul_nonneg hc0 (sq_nonneg _)
  have hpq : p ≤ q := mul_le_mul_of_nonneg_left (by linarith) hc0
  have hq1mp : q ≤ 1 - p := by dsimp [p, q]; linarith
  by_cases hq12 : q ≤ 1 / 2
  · exact h2_monotoneOn_half ⟨hp0, le_trans hpq hq12⟩ ⟨le_trans hp0 hpq, hq12⟩ hpq
  · push Not at hq12; rw [← h2_symm q]
    exact h2_monotoneOn_half ⟨hp0, by linarith⟩
      ⟨by linarith [mul_le_mul_of_nonneg_right hc1 (show 0 ≤ 1 - Real.sin (t / 2) ^ 2 by linarith)],
       by linarith⟩ (by linarith)

private lemma uc_div_antitone {c a b : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ Real.pi) :
    uc c b / b ≤ uc c a / a := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have hsa : 0 < Real.sin (a / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hsb : 0 < Real.sin (b / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hpa : 0 < c * Real.sin (a / 2) ^ 2 := mul_pos hc0 (sq_pos_of_pos hsa)
  have hpb_le : c * Real.sin (b / 2) ^ 2 ≤ 1 := by
    have := Real.sin_sq_le_one (b / 2); nlinarith
  have hsin_mono : Real.sin (a / 2) ≤ Real.sin (b / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hp_le : c * Real.sin (a / 2) ^ 2 ≤ c * Real.sin (b / 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rw [abs_of_pos hsa, abs_of_pos hsb]; exact hsin_mono)) hc0.le
  have hh2_anti := h2_div_antitone hpa hp_le hpb_le
  have hsd := sin_div_antitone (a := a / 2) (b := b / 2) (by linarith) (by linarith) (by linarith)
  have hsd_sq : (Real.sin (b / 2) / (b / 2)) ^ 2 ≤ (Real.sin (a / 2) / (a / 2)) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (div_nonneg hsb.le (by linarith)), abs_of_nonneg (div_nonneg hsa.le (by linarith))]
    exact hsd
  have hsq_le : (uc c b / b) ^ 2 ≤ (uc c a / a) ^ 2 := by
    rw [div_pow, div_pow, uc, uc,
      Real.sq_sqrt (h2_nonneg (by positivity) hpb_le),
      Real.sq_sqrt (h2_nonneg hpa.le (le_trans hp_le hpb_le))]
    have hpb0 : 0 < c * Real.sin (b / 2) ^ 2 := lt_of_lt_of_le hpa hp_le
    have hfac_b : h2 (c * Real.sin (b / 2) ^ 2) / b ^ 2 =
        (h2 (c * Real.sin (b / 2) ^ 2) / (c * Real.sin (b / 2) ^ 2)) *
          ((c / 4) * (Real.sin (b / 2) / (b / 2)) ^ 2) := by
      field_simp [hb0.ne', hpb0.ne']; ring
    have hfac_a : h2 (c * Real.sin (a / 2) ^ 2) / a ^ 2 =
        (h2 (c * Real.sin (a / 2) ^ 2) / (c * Real.sin (a / 2) ^ 2)) *
          ((c / 4) * (Real.sin (a / 2) / (a / 2)) ^ 2) := by
      field_simp [ha.ne', hpa.ne']; ring
    rw [hfac_b, hfac_a]
    exact mul_le_mul hh2_anti (mul_le_mul_of_nonneg_left hsd_sq (by positivity))
      (by positivity) (div_nonneg (h2_nonneg hpa.le (le_trans hp_le hpb_le)) hpa.le)
  have h1 := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (div_nonneg (uc_nonneg _ _) hb0.le),
    Real.sqrt_sq (div_nonneg (uc_nonneg _ _) ha.le)] at h1

private lemma uc_add_le_of_le_pi {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ Real.pi) :
    uc c (x + y) ≤ uc c x + uc c y := by
  rcases hc0.eq_or_lt with rfl | hc_pos
  · simp [uc, h2_zero]
  · rcases hx.eq_or_lt with rfl | hx_pos
    · simp [uc_zero]
    · rcases hy.eq_or_lt with rfl | hy_pos
      · simp [uc_zero]
      · have hxy_pos : 0 < x + y := by linarith
        have h1 := uc_div_antitone hc_pos hc1 hx_pos (by linarith) hxy
        have h2' := uc_div_antitone hc_pos hc1 hy_pos (by linarith) hxy
        rw [div_le_div_iff₀ hxy_pos hx_pos] at h1
        rw [div_le_div_iff₀ hxy_pos hy_pos] at h2'
        nlinarith

private lemma uc_add_le_Icc {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi) (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi) :
    uc c (x + y) ≤ uc c x + uc c y := by
  by_cases hsum : x + y ≤ Real.pi
  · exact uc_add_le_of_le_pi hc0 hc1 hx0 hy0 hsum
  · push Not at hsum
    have hcase : ∀ u v : ℝ, 0 ≤ u → u ≤ Real.pi → 0 ≤ v → v ≤ Real.pi →
        Real.pi < u + v → u ≤ v → uc c (u + v) ≤ uc c u + uc c v := fun u v hu0 hu1 hv0 hv1 huv hle => by
      set α := Real.pi - u
      set β := Real.pi - v
      have hα0 : 0 ≤ α := by linarith
      have hβ0 : 0 ≤ β := by linarith
      have hαβ_lt : α + β < Real.pi := by dsimp [α, β]; linarith
      have hrew : uc c (u + v) = uc c (α + β) := by
        rw [← uc_two_pi_sub c (u + v)]; congr 1; dsimp [α, β]; ring
      rw [hrew]
      by_cases hα12 : α ≤ Real.pi / 2
      · have hβ12 : β ≤ Real.pi / 2 := by dsimp [α, β]; linarith
        calc uc c (α + β) ≤ uc c α + uc c β := uc_add_le_of_le_pi hc0 hc1 hα0 hβ0 hαβ_lt.le
          _ ≤ uc c (Real.pi - α) + uc c (Real.pi - β) :=
              add_le_add (uc_le_uc_pi_sub hc0 hc1 hα0 hα12) (uc_le_uc_pi_sub hc0 hc1 hβ0 hβ12)
          _ = uc c u + uc c v := by dsimp [α, β]; simp
      · push Not at hα12
        have hu12 : u < Real.pi / 2 := by dsimp [α] at hα12; linarith
        have hβu : β < u := by dsimp [α, β] at hαβ_lt; linarith
        set pφ := c * Real.sin ((α + β) / 2) ^ 2
        set pv := c * Real.sin (v / 2) ^ 2
        set pu := c * Real.sin (u / 2) ^ 2
        have hdiff : |pφ - pv| ≤ pu := by
          have hcos1 : Real.sin ((α + β) / 2) ^ 2 = Real.cos ((u - β) / 2) ^ 2 := by
            rw [show (α + β) / 2 = Real.pi / 2 - (u - β) / 2 by dsimp [α, β]; ring,
              Real.sin_pi_div_two_sub]
          have hcos2 : Real.sin (v / 2) ^ 2 = Real.cos (β / 2) ^ 2 := by
            rw [show v / 2 = Real.pi / 2 - β / 2 by dsimp [β]; ring, Real.sin_pi_div_two_sub]
          have htrig : Real.cos ((u - β) / 2) ^ 2 - Real.cos (β / 2) ^ 2 =
              Real.sin (u / 2) * Real.sin ((2 * β - u) / 2) := by
            have h1 := Real.cos_add (u / 2) ((2 * β - u) / 2)
            have h2 := Real.cos_sub (u / 2) ((2 * β - u) / 2)
            have h3 : Real.cos (u - β) = 2 * Real.cos ((u - β) / 2) ^ 2 - 1 := by
              conv_lhs => rw [show u - β = 2 * ((u - β) / 2) by ring, Real.cos_two_mul]
            have h4 : Real.cos β = 2 * Real.cos (β / 2) ^ 2 - 1 := by
              conv_lhs => rw [show β = 2 * (β / 2) by ring, Real.cos_two_mul]
            rw [show u / 2 + (2 * β - u) / 2 = β by ring] at h1
            rw [show u / 2 - (2 * β - u) / 2 = u - β by ring] at h2
            linarith
          have hsub_eq : pφ - pv = c * (Real.sin (u / 2) * Real.sin ((2 * β - u) / 2)) := by
            dsimp [pφ, pv]; rw [hcos1, hcos2, ← mul_sub, htrig]
          rw [hsub_eq, abs_mul, abs_mul, abs_of_nonneg hc0]
          have hsu0 : 0 ≤ Real.sin (u / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          rw [abs_of_nonneg hsu0]
          have habs_sin : |Real.sin ((2 * β - u) / 2)| ≤ Real.sin (u / 2) := by
            have hle_abs : |(2 * β - u) / 2| ≤ u / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
            rcases le_or_gt 0 ((2 * β - u) / 2) with hnn | hneg
            · rw [abs_of_nonneg hnn] at hle_abs
              rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos]))]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hle_abs
            · rw [abs_of_neg hneg] at hle_abs
              rw [← abs_neg, ← Real.sin_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]))]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) hle_abs
          have hmul := mul_le_mul_of_nonneg_left habs_sin hsu0
          have := mul_le_mul_of_nonneg_left hmul hc0
          dsimp [pu]; nlinarith
        have hpu_half : pu ≤ 1 / 2 := by
          have := sin_sq_half_le_half hu0 hu12.le; dsimp [pu]; nlinarith
        have hpφ_mem : 0 ≤ pφ ∧ pφ ≤ 1 := ⟨mul_nonneg hc0 (sq_nonneg _), by nlinarith [Real.sin_sq_le_one ((α + β) / 2)]⟩
        have hpv_mem : 0 ≤ pv ∧ pv ≤ 1 := ⟨mul_nonneg hc0 (sq_nonneg _), by nlinarith [Real.sin_sq_le_one (v / 2)]⟩
        have hh2_le : h2 pφ ≤ h2 pv + h2 pu := by
          have h1 := (abs_le.mp (abs_h2_sub_le hpφ_mem.1 hpφ_mem.2 hpv_mem.1 hpv_mem.2)).2
          have h2' := h2_monotoneOn_half ⟨abs_nonneg _, le_trans hdiff hpu_half⟩
            ⟨mul_nonneg hc0 (sq_nonneg _), hpu_half⟩ hdiff
          linarith
        have hsq_le : uc c (α + β) ^ 2 ≤ (uc c u + uc c v) ^ 2 := by
          unfold uc
          rw [Real.sq_sqrt (h2_nonneg hpφ_mem.1 hpφ_mem.2)]
          have hu_nn : 0 ≤ h2 pu := h2_nonneg (mul_nonneg hc0 (sq_nonneg _)) (by linarith)
          have hv_nn : 0 ≤ h2 pv := h2_nonneg hpv_mem.1 hpv_mem.2
          have hprod_nn : 0 ≤ Real.sqrt (h2 pu) * Real.sqrt (h2 pv) :=
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          nlinarith [Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn]
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (uc_nonneg _ _),
          Real.sqrt_sq (add_nonneg (uc_nonneg _ _) (uc_nonneg _ _))] at hsqrt
    rcases le_total x y with hxy | hyx
    · exact hcase x y hx0 hx1 hy0 hy1 hsum hxy
    · rw [add_comm x y, add_comm (uc c x)]
      exact hcase y x hy0 hy1 hx0 hx1 (by linarith) hyx

private lemma uc_sub_le_Icc {c x y : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ Real.pi) :
    uc c (x - y) ≤ uc c x + uc c y := by
  set px := c * Real.sin (x / 2) ^ 2
  set pβ := c * Real.sin ((x - y) / 2) ^ 2
  have hsin_le : Real.sin ((x - y) / 2) ≤ Real.sin (x / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hsinβ0 : 0 ≤ Real.sin ((x - y) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsinx0 : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hpβ_le : pβ ≤ px :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rw [abs_of_nonneg hsinβ0, abs_of_nonneg hsinx0]; exact hsin_le)) hc0
  by_cases hpx12 : px ≤ 1 / 2
  · have hle : uc c (x - y) ≤ uc c x :=
      Real.sqrt_le_sqrt (h2_monotoneOn_half ⟨mul_nonneg hc0 (sq_nonneg _), le_trans hpβ_le hpx12⟩
        ⟨mul_nonneg hc0 (sq_nonneg _), hpx12⟩ hpβ_le)
    linarith [uc_nonneg c y]
  · push Not at hpx12
    have hc_pos : 0 < c := by
      have : px ≤ c := by dsimp [px]; nlinarith [Real.sin_sq_le_one (x / 2)]
      linarith
    have hx_gt : Real.pi / 2 < x := by
      by_contra hle; push Not at hle
      have := sin_sq_half_le_half (by linarith) hle; dsimp [px] at hpx12; nlinarith
    set α := Real.pi - x
    have hα0 : 0 ≤ α := by linarith
    have hα12 : α ≤ Real.pi / 2 := by linarith
    by_cases hβ12 : x - y ≤ Real.pi / 2
    · have hαy : α + y = Real.pi - (x - y) := by dsimp [α]; ring
      calc uc c (x - y) ≤ uc c (Real.pi - (x - y)) := uc_le_uc_pi_sub hc0 hc1 (by linarith) hβ12
        _ = uc c (α + y) := by rw [← hαy]
        _ ≤ uc c α + uc c y := uc_add_le_of_le_pi hc0 hc1 hα0 hy0 (by dsimp [α]; linarith)
        _ ≤ uc c (Real.pi - α) + uc c y := add_le_add (uc_le_uc_pi_sub hc0 hc1 hα0 hα12) le_rfl
        _ = uc c x + uc c y := by dsimp [α]; simp
    · push Not at hβ12
      set d := 1 - c
      have hd0 : 0 ≤ d := by linarith
      have h1mpx : 1 - px = d + c * Real.sin (α / 2) ^ 2 := by
        have hcos : Real.sin (α / 2) ^ 2 = 1 - Real.sin (x / 2) ^ 2 := by
          rw [show α / 2 = Real.pi / 2 - x / 2 by dsimp [α]; ring, Real.sin_pi_div_two_sub]
          linarith [Real.sin_sq_add_cos_sq (x / 2)]
        dsimp [d, px]; rw [hcos]; ring
      have h1mpβ : 1 - pβ = d + c * Real.sin ((α + y) / 2) ^ 2 := by
        have hcos : Real.sin ((α + y) / 2) ^ 2 = 1 - Real.sin ((x - y) / 2) ^ 2 := by
          rw [show (α + y) / 2 = Real.pi / 2 - (x - y) / 2 by dsimp [α]; ring, Real.sin_pi_div_two_sub]
          linarith [Real.sin_sq_add_cos_sq ((x - y) / 2)]
        dsimp [d, pβ]; rw [hcos]; ring
      set q := min pβ (1 - pβ)
      have hq0 : 0 ≤ q := le_min (mul_nonneg hc0 (sq_nonneg _))
        (by dsimp [pβ]; nlinarith [Real.sin_sq_le_one ((x - y) / 2)])
      have hq12 : q ≤ 1 / 2 := by
        by_cases h : pβ ≤ 1 / 2
        · exact le_trans (min_le_left _ _) h
        · exact le_trans (min_le_right _ _) (by linarith)
      have hucβ_eq : uc c (x - y) = Real.sqrt (h2 q) := by
        unfold uc; congr 1; dsimp [q]
        by_cases h : pβ ≤ 1 - pβ
        · rw [min_eq_left h]
        · rw [min_eq_right (le_of_not_ge h), h2_symm]
      rw [hucβ_eq]
      by_cases hq_le : q ≤ 1 - px
      · have hle : Real.sqrt (h2 q) ≤ Real.sqrt (h2 (1 - px)) :=
          Real.sqrt_le_sqrt (h2_monotoneOn_half ⟨hq0, hq12⟩ ⟨by linarith, by linarith⟩ hq_le)
        rw [h2_symm] at hle
        change Real.sqrt (h2 q) ≤ uc c x at hle
        linarith [uc_nonneg c y]
      · push Not at hq_le
        have hq_le_1mpβ : q ≤ 1 - pβ := min_le_right _ _
        set s₁ := Real.sin (α / 2)
        set s₂ := Real.sin (y / 2)
        have hs₁0 : 0 ≤ s₁ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        have hs₂0 : 0 ≤ s₂ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        have hαy_lt : α + y < Real.pi / 2 := by dsimp [α]; linarith
        have hy_lt : y < Real.pi / 2 := by linarith
        have hs_sum : Real.sin ((α + y) / 2) ≤ s₁ + s₂ := by
          rw [add_div, Real.sin_add]
          have hc1' := Real.cos_le_one (y / 2)
          have hc2' := Real.cos_le_one (α / 2)
          dsimp [s₁, s₂]; nlinarith
        have hqd_pos : 0 ≤ (q - d) / c := div_nonneg (by nlinarith [sq_nonneg s₁]) hc_pos.le
        set sstar := Real.sqrt ((q - d) / c)
        have hsstar_sq : sstar ^ 2 = (q - d) / c := Real.sq_sqrt hqd_pos
        have hs₁_lt : s₁ < sstar := by
          have hsq_lt : s₁ ^ 2 < sstar ^ 2 := by
            rw [hsstar_sq, lt_div_iff₀ hc_pos]; nlinarith
          nlinarith [Real.sqrt_nonneg ((q - d) / c)]
        have hsstar_le : sstar ≤ s₁ + s₂ := by
          have hsq_le : sstar ^ 2 ≤ Real.sin ((α + y) / 2) ^ 2 := by
            rw [hsstar_sq, div_le_iff₀ hc_pos]; nlinarith
          have hs_nn : 0 ≤ Real.sin ((α + y) / 2) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          have h1 := Real.sqrt_le_sqrt hsq_le
          rw [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq hs_nn] at h1
          exact le_trans h1 hs_sum
        set s₂' := sstar - s₁
        have hs₂'0 : 0 ≤ s₂' := by linarith
        have hs₂'_le : s₂' ≤ s₂ := by linarith
        have hq_eq : q = d + c * (s₁ + s₂') ^ 2 := by
          have : s₁ + s₂' = sstar := by dsimp [s₂']; ring
          rw [this, hsstar_sq]; field_simp [hc_pos.ne']; ring
        have hshift := sqrt_h2_shift_sub_le (d := d) (a := c * s₁ ^ 2) (b := c * (s₁ + s₂') ^ 2)
          hd0 (mul_nonneg hc0 (sq_nonneg s₁))
          (mul_le_mul_of_nonneg_left (by nlinarith only [hs₁0, hs₂'0]) hc0)
          (by rw [← hq_eq]; exact hq12)
        have h0_sub : Real.sqrt (h2 (c * (s₁ + s₂') ^ 2)) ≤
            Real.sqrt (h2 (c * s₁ ^ 2)) + Real.sqrt (h2 (c * s₂' ^ 2)) := by
          have hr_div : ∀ u v : ℝ, 0 < u → u ≤ v → c * v ^ 2 ≤ 1 →
              Real.sqrt (h2 (c * v ^ 2)) / v ≤ Real.sqrt (h2 (c * u ^ 2)) / u := fun u v hu huv hcv => by
            have hv : 0 < v := lt_of_lt_of_le hu huv
            have hcu : 0 < c * u ^ 2 := mul_pos hc_pos (sq_pos_of_pos hu)
            have hle := h2_div_antitone hcu (mul_le_mul_of_nonneg_left (by nlinarith only [hu, huv]) hc0) hcv
            have hsq : (Real.sqrt (h2 (c * v ^ 2)) / v) ^ 2 ≤ (Real.sqrt (h2 (c * u ^ 2)) / u) ^ 2 := by
              rw [div_pow, div_pow, Real.sq_sqrt (h2_nonneg (by positivity) hcv),
                Real.sq_sqrt (h2_nonneg hcu.le (le_trans (mul_le_mul_of_nonneg_left (by nlinarith only [hu, huv]) hc0) hcv))]
              have h1 : h2 (c * v ^ 2) / v ^ 2 = c * (h2 (c * v ^ 2) / (c * v ^ 2)) := by
                field_simp [hv.ne', hc_pos.ne']
              have h2' : h2 (c * u ^ 2) / u ^ 2 = c * (h2 (c * u ^ 2) / (c * u ^ 2)) := by
                field_simp [hu.ne', hc_pos.ne']
              rw [h1, h2']; exact mul_le_mul_of_nonneg_left hle hc0
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hv.le),
              Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hu.le)] at hrt
          rcases hs₁0.eq_or_lt with hs1z | hs1p
          · rw [← hs1z, zero_add]; linarith [Real.sqrt_nonneg (h2 (c * (0 : ℝ) ^ 2))]
          · have hs2p : 0 < s₂' := by linarith
            have hcs_le : c * (s₁ + s₂') ^ 2 ≤ 1 := by linarith [hq_eq, hq12, hd0]
            have h1 := hr_div s₁ (s₁ + s₂') hs1p (by linarith) hcs_le
            have h2' := hr_div s₂' (s₁ + s₂') hs2p (by linarith) hcs_le
            rw [div_le_div_iff₀ (by linarith) hs1p] at h1
            rw [div_le_div_iff₀ (by linarith) hs2p] at h2'
            nlinarith only [h1, h2', hs1p, hs2p]
        have hcs2_half : c * s₂ ^ 2 ≤ 1 / 2 := by
          have := sin_sq_half_le_half hy0 hy_lt.le; dsimp [s₂]; nlinarith only [this, hc0, hc1]
        have hs2'_le_sq : c * s₂' ^ 2 ≤ c * s₂ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hs₂'0, hs₂'_le]) hc0
        have hs2'_mono : Real.sqrt (h2 (c * s₂' ^ 2)) ≤ uc c y :=
          Real.sqrt_le_sqrt (h2_monotoneOn_half
            ⟨mul_nonneg hc0 (sq_nonneg _), le_trans hs2'_le_sq hcs2_half⟩
            ⟨mul_nonneg hc0 (sq_nonneg _), hcs2_half⟩ hs2'_le_sq)
        have hucx_eq : Real.sqrt (h2 (d + c * s₁ ^ 2)) = uc c x := by
          rw [← h1mpx, h2_symm]; rfl
        rw [hq_eq]; linarith

private theorem uc_add_le {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (a b : ℝ) :
    uc c (a + b) ≤ uc c a + uc c b := by
  have hred : ∀ t : ℝ, ∃ t' : ℝ, -Real.pi ≤ t' ∧ t' ≤ Real.pi ∧
      ∃ k : ℤ, t = t' + (k : ℝ) * (2 * Real.pi) := fun t => by
    set k : ℤ := ⌊(t + Real.pi) / (2 * Real.pi)⌋
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hlo : (k : ℝ) ≤ (t + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hhi : (t + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ h2pi] at hlo
    rw [div_lt_iff₀ h2pi] at hhi
    refine ⟨t - (k : ℝ) * (2 * Real.pi), by linarith, by linarith, k, by ring⟩
  obtain ⟨a', ha1, ha2, ka, rfl⟩ := hred a
  obtain ⟨b', hb1, hb2, kb, rfl⟩ := hred b
  have h1 : uc c (a' + (ka : ℝ) * (2 * Real.pi) + (b' + (kb : ℝ) * (2 * Real.pi))) = uc c (a' + b') := by
    have := uc_add_int_two_pi c (a' + b') (ka + kb)
    convert this using 2; push_cast; ring
  rw [h1, uc_add_int_two_pi, uc_add_int_two_pi]
  rcases le_or_gt 0 a' with ha0 | ha0 <;> rcases le_or_gt 0 b' with hb0 | hb0
  · exact uc_add_le_Icc hc0 hc1 ha0 ha2 hb0 hb2
  · rcases le_total (-b') a' with hle | hle
    · have := uc_sub_le_Icc hc0 hc1 (by linarith) hle ha2
      rwa [sub_neg_eq_add, uc_neg] at this
    · have := uc_sub_le_Icc hc0 hc1 ha0 hle (by linarith)
      rw [show -b' - a' = -(a' + b') by ring, uc_neg, uc_neg, add_comm (uc c b')] at this
      exact this
  · rcases le_total (-a') b' with hle | hle
    · have := uc_sub_le_Icc hc0 hc1 (by linarith) hle hb2
      rw [show b' - -a' = a' + b' by ring, uc_neg, add_comm (uc c b')] at this
      exact this
    · have := uc_sub_le_Icc hc0 hc1 hb0 hle (by linarith)
      rw [show -a' - b' = -(a' + b') by ring, uc_neg, uc_neg] at this
      exact this
  · have := uc_add_le_Icc hc0 hc1 (by linarith : 0 ≤ -a') (by linarith) (by linarith : 0 ≤ -b') (by linarith)
    rw [show -a' + -b' = -(a' + b') by ring, uc_neg, uc_neg, uc_neg] at this
    exact this

/-! ### Part 3: Theorem 2 (All-Product Metric) & Theorem 3 (Universal 2-Valued `P65-1B`) -/

private noncomputable def prodPhase {n : ℕ} (α : Fin n → ℝ) (x : Fin n → Bool) : ℂ :=
  ∏ j : Fin n, ((Real.cos (α j) : ℂ) + Complex.I * (Real.sin (α j) : ℂ) * (sgn (x j) : ℂ))

private lemma prodPhase_mul {n : ℕ} (θ φ : Fin n → ℝ) :
    prodPhase θ * prodPhase φ = prodPhase (fun j => θ j + φ j) := by
  ext x
  simp only [Pi.mul_apply, prodPhase, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hs : (sgn (x j) : ℂ) ^ 2 = 1 := by exact_mod_cast sgn_sq (x j)
  rw [Real.cos_add, Real.sin_add]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  calc ((Real.cos (θ j) : ℂ) + Complex.I * (Real.sin (θ j) : ℂ) * (sgn (x j) : ℂ)) *
        ((Real.cos (φ j) : ℂ) + Complex.I * (Real.sin (φ j) : ℂ) * (sgn (x j) : ℂ))
      = (Real.cos (θ j) : ℂ) * Real.cos (φ j) +
          Complex.I ^ 2 * (Real.sin (θ j) : ℂ) * Real.sin (φ j) * (sgn (x j) : ℂ) ^ 2 +
          Complex.I * ((Real.sin (θ j) : ℂ) * Real.cos (φ j) +
            (Real.cos (θ j) : ℂ) * Real.sin (φ j)) * (sgn (x j) : ℂ) := by ring
    _ = (Real.cos (θ j) : ℂ) * Real.cos (φ j) - (Real.sin (θ j) : ℂ) * Real.sin (φ j) +
          Complex.I * ((Real.sin (θ j) : ℂ) * Real.cos (φ j) +
            (Real.cos (θ j) : ℂ) * Real.sin (φ j)) * (sgn (x j) : ℂ) := by
        rw [Complex.I_sq, hs]; ring

private lemma Pc_prodPhase {n : ℕ} (α : Fin n → ℝ) (S : Finset (Fin n)) :
    Pc (prodPhase α) S = ∏ j : Fin n, (if j ∈ S then Real.sin (α j) ^ 2 else Real.cos (α j) ^ 2) := by
  have hfhc : fhc (prodPhase α) S =
      ∏ j : Fin n, (if j ∈ S then Complex.I * (Real.sin (α j) : ℂ) else (Real.cos (α j) : ℂ)) := by
    unfold fhc prodPhase
    let G : Fin n → Bool → ℂ := fun j b =>
      if j ∈ S then ((Real.cos (α j) : ℂ) + Complex.I * (Real.sin (α j) : ℂ) * (sgn b : ℂ)) * (sgn b : ℂ)
      else ((Real.cos (α j) : ℂ) + Complex.I * (Real.sin (α j) : ℂ) * (sgn b : ℂ))
    have hterm : ∀ x : Fin n → Bool,
        (∏ j : Fin n, ((Real.cos (α j) : ℂ) + Complex.I * (Real.sin (α j) : ℂ) * (sgn (x j) : ℂ))) *
          ∏ j ∈ S, (sgn (x j) : ℂ) = ∏ j : Fin n, G j (x j) := fun x => by
      have hS : ∏ j ∈ S, (sgn (x j) : ℂ) = ∏ j : Fin n, (if j ∈ S then (sgn (x j) : ℂ) else 1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        exact Finset.prod_congr (by ext j; simp) fun _ _ => rfl
      rw [hS, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by dsimp [G]; split_ifs <;> simp
    simp_rw [hterm]
    rw [← Fintype.prod_sum G]
    have hpow : (2⁻¹ ^ n : ℂ) = ∏ _j : Fin n, (2⁻¹ : ℂ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_bool]
    dsimp [G]; by_cases hj : j ∈ S <;> simp [hj, sgn] <;> ring
  unfold Pc
  rw [hfhc, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp only [hj, ite_true, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · simp only [hj, ite_false, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sum_powerset_negMulLog_prod {ι : Type*} [DecidableEq ι] (A : Finset ι) (q : ι → ℝ)
    (hq : ∀ i ∈ A, 0 ≤ q i ∧ q i ≤ 1) :
    ∑ S ∈ A.powerset, Real.negMulLog (∏ i ∈ A, if i ∈ S then q i else 1 - q i) =
      ∑ i ∈ A, h2 (q i) := by
  induction A using Finset.induction with
  | empty => simp
  | @insert j A hj ih =>
    have hqA : ∀ i ∈ A, 0 ≤ q i ∧ q i ≤ 1 := fun i hi => hq i (Finset.mem_insert_of_mem hi)
    have hqj := hq j (Finset.mem_insert_self j A)
    have hsum1 : ∑ S ∈ A.powerset, ∏ i ∈ A, (if i ∈ S then q i else 1 - q i) = 1 := by
      rw [sum_powerset_prod_ite]
      exact Finset.prod_eq_one fun i _ => by ring
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_insert hj, Finset.sum_image]
    · have h1 : ∑ S ∈ A.powerset, Real.negMulLog (∏ i ∈ insert j A, if i ∈ S then q i else 1 - q i) =
          (1 - q j) * (∑ i ∈ A, h2 (q i)) + Real.negMulLog (1 - q j) := by
        have hpt : ∀ S ∈ A.powerset,
            Real.negMulLog (∏ i ∈ insert j A, if i ∈ S then q i else 1 - q i) =
            (1 - q j) * Real.negMulLog (∏ i ∈ A, if i ∈ S then q i else 1 - q i) +
              (∏ i ∈ A, if i ∈ S then q i else 1 - q i) * Real.negMulLog (1 - q j) := fun S hS => by
          rw [Finset.prod_insert hj, if_neg (fun h => hj (Finset.mem_powerset.mp hS h))]
          exact negMulLog_mul_nonneg (by linarith [hqj.2])
            (Finset.prod_nonneg fun i hi => by split_ifs <;> linarith [(hqA i hi).1, (hqA i hi).2])
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ih hqA, hsum1, one_mul]
      have h2' : ∑ S ∈ A.powerset, Real.negMulLog (∏ i ∈ insert j A, if i ∈ insert j S then q i else 1 - q i) =
          q j * (∑ i ∈ A, h2 (q i)) + Real.negMulLog (q j) := by
        have hpt : ∀ S ∈ A.powerset,
            Real.negMulLog (∏ i ∈ insert j A, if i ∈ insert j S then q i else 1 - q i) =
            q j * Real.negMulLog (∏ i ∈ A, if i ∈ S then q i else 1 - q i) +
              (∏ i ∈ A, if i ∈ S then q i else 1 - q i) * Real.negMulLog (q j) := fun S _ => by
          rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
          have hrest : ∏ i ∈ A, (if i ∈ insert j S then q i else 1 - q i) =
              ∏ i ∈ A, (if i ∈ S then q i else 1 - q i) :=
            Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
          rw [hrest]
          exact negMulLog_mul_nonneg hqj.1
            (Finset.prod_nonneg fun i hi => by split_ifs <;> linarith [(hqA i hi).1, (hqA i hi).2])
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          ih hqA, hsum1, one_mul]
      rw [h1, h2']; unfold h2; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h)
      have h2' : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun T => T.erase j) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2'] using this
    · rw [Finset.disjoint_left]; intro S hS him
      rw [Finset.mem_image] at him; rcases him with ⟨T, _, rfl⟩
      exact hj (Finset.mem_powerset.mp hS (Finset.mem_insert_self j T))

private lemma Hc_prodPhase {n : ℕ} (α : Fin n → ℝ) :
    Hc (prodPhase α) = ∑ j : Fin n, h2 (Real.sin (α j) ^ 2) := by
  unfold Hc
  simp_rw [Pc_prodPhase]
  have hcos : ∀ j : Fin n, Real.cos (α j) ^ 2 = 1 - Real.sin (α j) ^ 2 := fun j => by
    linarith [Real.sin_sq_add_cos_sq (α j)]
  simp_rw [hcos]
  rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
    ext S; simp]
  exact sum_powerset_negMulLog_prod Finset.univ (fun j => Real.sin (α j) ^ 2)
    (fun j _ => ⟨sq_nonneg _, Real.sin_sq_le_one _⟩)

private theorem thm2_prod_metric {n : ℕ} (θ φ : Fin n → ℝ) :
    Real.sqrt (Hc (prodPhase θ * prodPhase φ)) ≤
      Real.sqrt (Hc (prodPhase θ)) + Real.sqrt (Hc (prodPhase φ)) := by
  rw [prodPhase_mul, Hc_prodPhase, Hc_prodPhase, Hc_prodPhase]
  have hH_nn : ∀ α : Fin n → ℝ, 0 ≤ ∑ j : Fin n, h2 (Real.sin (α j) ^ 2) := fun α =>
    Finset.sum_nonneg fun j _ => h2_nonneg (sq_nonneg _) (Real.sin_sq_le_one _)
  have hsq : ∑ j : Fin n, h2 (Real.sin (θ j + φ j) ^ 2) ≤
      (Real.sqrt (∑ j : Fin n, h2 (Real.sin (θ j) ^ 2)) +
        Real.sqrt (∑ j : Fin n, h2 (Real.sin (φ j) ^ 2))) ^ 2 := by
    have hpt : ∀ j : Fin n, h2 (Real.sin (θ j + φ j) ^ 2) ≤
        (uc 1 (2 * θ j) + uc 1 (2 * φ j)) ^ 2 := fun j => by
      have h1 : uc 1 (2 * (θ j + φ j)) ≤ uc 1 (2 * θ j) + uc 1 (2 * φ j) := by
        rw [mul_add]; exact uc_add_le zero_le_one le_rfl (2 * θ j) (2 * φ j)
      have hsq1 : uc 1 (2 * (θ j + φ j)) ^ 2 ≤ (uc 1 (2 * θ j) + uc 1 (2 * φ j)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (uc_nonneg _ _),
          abs_of_nonneg (add_nonneg (uc_nonneg _ _) (uc_nonneg _ _))]; exact h1)
      have hlhs : uc 1 (2 * (θ j + φ j)) ^ 2 = h2 (Real.sin (θ j + φ j) ^ 2) := by
        unfold uc
        rw [show 2 * (θ j + φ j) / 2 = θ j + φ j by ring, one_mul,
          Real.sq_sqrt (h2_nonneg (sq_nonneg _) (Real.sin_sq_le_one _))]
      rwa [hlhs] at hsq1
    have huc_sq : ∀ (α : Fin n → ℝ) (j : Fin n), uc 1 (2 * α j) ^ 2 = h2 (Real.sin (α j) ^ 2) :=
      fun α j => by
        unfold uc
        rw [show 2 * α j / 2 = α j by ring, one_mul,
          Real.sq_sqrt (h2_nonneg (sq_nonneg _) (Real.sin_sq_le_one _))]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => uc 1 (2 * θ j)) (fun j => uc 1 (2 * φ j))
    simp_rw [huc_sq] at hcs
    have hcross : ∑ j : Fin n, uc 1 (2 * θ j) * uc 1 (2 * φ j) ≤
        Real.sqrt (∑ j : Fin n, h2 (Real.sin (θ j) ^ 2)) *
          Real.sqrt (∑ j : Fin n, h2 (Real.sin (φ j) ^ 2)) := by
      have hrt := Real.sqrt_le_sqrt hcs
      rw [Real.sqrt_sq (Finset.sum_nonneg fun j _ => mul_nonneg (uc_nonneg _ _) (uc_nonneg _ _)),
        Real.sqrt_mul (hH_nn θ)] at hrt
      exact hrt
    calc ∑ j : Fin n, h2 (Real.sin (θ j + φ j) ^ 2)
        ≤ ∑ j : Fin n, (uc 1 (2 * θ j) + uc 1 (2 * φ j)) ^ 2 := Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ j : Fin n, uc 1 (2 * θ j) ^ 2) + (∑ j : Fin n, uc 1 (2 * φ j) ^ 2) +
            2 * ∑ j : Fin n, uc 1 (2 * θ j) * uc 1 (2 * φ j) := by
          simp_rw [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ (∑ j : Fin n, h2 (Real.sin (θ j) ^ 2)) + (∑ j : Fin n, h2 (Real.sin (φ j) ^ 2)) +
            2 * (Real.sqrt (∑ j : Fin n, h2 (Real.sin (θ j) ^ 2)) *
              Real.sqrt (∑ j : Fin n, h2 (Real.sin (φ j) ^ 2))) := by
          simp_rw [huc_sq]; linarith
      _ = (Real.sqrt (∑ j : Fin n, h2 (Real.sin (θ j) ^ 2)) +
            Real.sqrt (∑ j : Fin n, h2 (Real.sin (φ j) ^ 2))) ^ 2 := by
          ring_nf; rw [Real.sq_sqrt (hH_nn θ), Real.sq_sqrt (hH_nn φ)]; ring
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt

private noncomputable def twoVal {n : ℕ} (E : (Fin n → Bool) → Bool) (θ : ℝ) (x : Fin n → Bool) : ℂ :=
  if E x then Complex.exp (Complex.I * ↑θ) else 1

private lemma twoVal_mul {n : ℕ} (E : (Fin n → Bool) → Bool) (θ₁ θ₂ : ℝ) :
    twoVal E θ₁ * twoVal E θ₂ = twoVal E (θ₁ + θ₂) := by
  ext x; simp only [Pi.mul_apply, twoVal]
  cases E x
  · simp
  · simp only [ite_true, ← Complex.exp_add]; congr 1; push_cast; ring

private lemma twoVal_pow {n : ℕ} (E : (Fin n → Bool) → Bool) (θ : ℝ) (m : ℕ) :
    twoVal E θ ^ m = twoVal E ((m : ℝ) * θ) := by
  ext x; simp only [Pi.pow_apply, twoVal]
  cases E x
  · simp
  · simp only [ite_true, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma norm_exp_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * ↑θ) - 1‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hmul : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin2 := Real.sin_sq_add_cos_sq θ
  nlinarith

private lemma Hc_twoVal_decomp {n : ℕ} (E : (Fin n → Bool) → Bool) :
    let ind : (Fin n → Bool) → ℝ := fun x => if E x then 1 else 0
    let p : ℝ := avg ind
    let c : ℝ := 4 * p * (1 - p)
    0 ≤ c ∧ c ≤ 1 ∧ ∃ H_E : ℝ, 0 ≤ H_E ∧
      ∀ θ : ℝ, Hc (twoVal E θ) = uc c θ ^ 2 + (Real.sqrt (c * H_E) * |Real.sin (θ / 2)|) ^ 2 := by
  intro ind p c
  have hp0 : 0 ≤ p := mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => by dsimp [ind]; split_ifs <;> norm_num)
  have hp1 : p ≤ 1 := by
    have := avg_mono (g := ind) (h := fun _ => (1 : ℝ)) fun x => by dsimp [ind]; split_ifs <;> norm_num
    rwa [avg_const] at this
  have hc0 : 0 ≤ c := by dsimp [c]; nlinarith
  have hc1 : c ≤ 1 := by dsimp [c]; nlinarith [sq_nonneg (2 * p - 1)]
  have hsum_ne : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, fh ind S ^ 2 = p * (1 - p) := by
    have hpar := parseval ind
    have hind_sq : (fun x : Fin n → Bool => ind x ^ 2) = ind := funext fun x => by dsimp [ind]; split_ifs <;> norm_num
    rw [hind_sq] at hpar
    have h0 : fh ind ∅ = p := by unfold fh chi; simp [p]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n))) (fun S => fh ind S ^ 2) (Finset.mem_univ ∅)
    rw [h0] at hsplit; linarith
  have hPc_ne : ∀ (θ : ℝ) (S : Finset (Fin n)), S ≠ ∅ →
      Pc (twoVal E θ) S = 4 * Real.sin (θ / 2) ^ 2 * fh ind S ^ 2 := fun θ S hS => by
    have hpt : twoVal E θ = fun x => (1 : ℂ) + (Complex.exp (Complex.I * ↑θ) - 1) * (ind x : ℂ) := by
      ext x; dsimp [twoVal, ind]; cases E x <;> simp
    have hfhc1 : fhc (fun _ : Fin n → Bool => (1 : ℂ)) S = 0 := by
      rw [show (fun _ : Fin n → Bool => (1 : ℂ)) = fun _ => ((1 : ℝ) : ℂ) by rfl, fhc_ofReal]
      unfold fh; simp [avg_chi, hS]
    unfold Pc
    rw [hpt, fhc_add, hfhc1, zero_add, fhc_const_mul, fhc_ofReal, norm_mul, mul_pow,
      norm_exp_I_sub_one_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hPc_sum : ∀ θ : ℝ, ∑ S : Finset (Fin n), Pc (twoVal E θ) S = 1 := fun θ => by
    rw [parseval_complex]
    have h1 : (fun x : Fin n → Bool => ‖twoVal E θ x‖ ^ 2) = fun _ => 1 := funext fun x => by
      dsimp [twoVal]; cases E x
      · simp
      · simp only [ite_true]
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
    rw [h1, avg_const]
  have hPc_empty : ∀ θ : ℝ, Pc (twoVal E θ) ∅ = 1 - c * Real.sin (θ / 2) ^ 2 := fun θ => by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin n))) (Pc (twoVal E θ)) (Finset.mem_univ ∅)
    rw [hPc_sum θ] at hsplit
    have hsum_other : ∑ S ∈ Finset.univ.erase ∅, Pc (twoVal E θ) S = c * Real.sin (θ / 2) ^ 2 := by
      rw [Finset.sum_congr rfl fun S hS => hPc_ne θ S (Finset.ne_of_mem_erase hS),
        ← Finset.mul_sum, hsum_ne]
      dsimp [c]; ring
    linarith
  refine ⟨hc0, hc1, ?_⟩
  by_cases hv : p * (1 - p) = 0
  · refine ⟨0, le_rfl, fun θ => ?_⟩
    have hc_zero : c = 0 := by dsimp [c]; linarith
    have hall0 : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, fh ind S ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp (by rw [hsum_ne, hv])
    unfold Hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hPc_empty, hc_zero, zero_mul, sub_zero,
      Real.negMulLog_one, zero_add]
    have htail : ∑ S ∈ Finset.univ.erase ∅, Real.negMulLog (Pc (twoVal E θ) S) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [hPc_ne θ S (Finset.ne_of_mem_erase hS), hall0 S hS, mul_zero, Real.negMulLog_zero]
    rw [htail, uc, zero_mul, h2_zero]; simp
  · have hv_pos : 0 < p * (1 - p) := lt_of_le_of_ne (mul_nonneg hp0 (by linarith)) (Ne.symm hv)
    let r : Finset (Fin n) → ℝ := fun S => fh ind S ^ 2 / (p * (1 - p))
    have hr0 : ∀ S, 0 ≤ r S := fun S => div_nonneg (sq_nonneg _) hv_pos.le
    have hr_sum : ∑ S ∈ Finset.univ.erase ∅, r S = 1 := by
      dsimp [r]; rw [← Finset.sum_div, hsum_ne, div_self hv_pos.ne']
    have hr1 : ∀ S ∈ Finset.univ.erase ∅, r S ≤ 1 := fun S hS => by
      rw [← hr_sum]; exact Finset.single_le_sum (fun T _ => hr0 T) hS
    let H_E : ℝ := ∑ S ∈ Finset.univ.erase ∅, Real.negMulLog (r S)
    have hHE0 : 0 ≤ H_E := Finset.sum_nonneg fun S hS => negMulLog_nonneg_of_Icc (hr0 S) (hr1 S hS)
    refine ⟨H_E, hHE0, fun θ => ?_⟩
    unfold Hc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hPc_empty]
    set a := c * Real.sin (θ / 2) ^ 2
    have ha0 : 0 ≤ a := mul_nonneg hc0 (sq_nonneg _)
    have ha1 : a ≤ 1 := by dsimp [a]; nlinarith [Real.sin_sq_le_one (θ / 2)]
    have htail : ∑ S ∈ Finset.univ.erase ∅, Real.negMulLog (Pc (twoVal E θ) S) =
        a * H_E + Real.negMulLog a := by
      have hpt : ∀ S ∈ Finset.univ.erase ∅,
          Real.negMulLog (Pc (twoVal E θ) S) = a * Real.negMulLog (r S) + r S * Real.negMulLog a := fun S hS => by
        rw [hPc_ne θ S (Finset.ne_of_mem_erase hS)]
        have heq : 4 * Real.sin (θ / 2) ^ 2 * fh ind S ^ 2 = a * r S := by
          dsimp [a, c, r]
          rw [mul_div_assoc',
            show 4 * p * (1 - p) * Real.sin (θ / 2) ^ 2 * fh ind S ^ 2 =
              (4 * Real.sin (θ / 2) ^ 2 * fh ind S ^ 2) * (p * (1 - p)) by ring,
            mul_div_cancel_right₀ _ hv_pos.ne']
        rw [heq]; exact negMulLog_mul_nonneg ha0 (hr0 S)
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hr_sum, one_mul]
    rw [htail]
    have huc_sq : uc c θ ^ 2 = h2 a := Real.sq_sqrt (h2_nonneg ha0 ha1)
    have hv_sq : (Real.sqrt (c * H_E) * |Real.sin (θ / 2)|) ^ 2 = a * H_E := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hc0 hHE0), sq_abs]; dsimp [a]; ring
    rw [huc_sq, hv_sq]; unfold h2; ring

private lemma minkowski_2d {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  have hsq : (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 ≤
      (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
    have hcross : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
      have h1 : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
        nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
      have hrt := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hrt
    have h1 := Real.sq_sqrt (show 0 ≤ a₁ ^ 2 + b₁ ^ 2 by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ a₂ ^ 2 + b₂ ^ 2 by positivity)
    nlinarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hrt

private lemma Hc_twoVal_tri {n : ℕ} (E : (Fin n → Bool) → Bool) (θ₁ θ₂ : ℝ) :
    Real.sqrt (Hc (twoVal E θ₁ * twoVal E θ₂)) ≤
      Real.sqrt (Hc (twoVal E θ₁)) + Real.sqrt (Hc (twoVal E θ₂)) := by
  obtain ⟨hc0, hc1, H_E, hHE0, hform⟩ := Hc_twoVal_decomp E
  set c := 4 * avg (fun x => if E x then (1 : ℝ) else 0) *
    (1 - avg (fun x => if E x then (1 : ℝ) else 0))
  rw [twoVal_mul, hform (θ₁ + θ₂), hform θ₁, hform θ₂]
  have hu := uc_add_le hc0 hc1 θ₁ θ₂
  have hsin : |Real.sin ((θ₁ + θ₂) / 2)| ≤ |Real.sin (θ₁ / 2)| + |Real.sin (θ₂ / 2)| := by
    rw [add_div, Real.sin_add]
    calc |Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2) + Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2)|
        ≤ |Real.sin (θ₁ / 2) * Real.cos (θ₂ / 2)| + |Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2)| := abs_add_le _ _
      _ = |Real.sin (θ₁ / 2)| * |Real.cos (θ₂ / 2)| + |Real.cos (θ₁ / 2)| * |Real.sin (θ₂ / 2)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (θ₁ / 2)| * 1 + 1 * |Real.sin (θ₂ / 2)| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = |Real.sin (θ₁ / 2)| + |Real.sin (θ₂ / 2)| := by ring
  have hv : Real.sqrt (c * H_E) * |Real.sin ((θ₁ + θ₂) / 2)| ≤
      Real.sqrt (c * H_E) * |Real.sin (θ₁ / 2)| + Real.sqrt (c * H_E) * |Real.sin (θ₂ / 2)| := by
    have := mul_le_mul_of_nonneg_left hsin (Real.sqrt_nonneg (c * H_E))
    linarith
  have hmono : Real.sqrt (uc c (θ₁ + θ₂) ^ 2 + (Real.sqrt (c * H_E) * |Real.sin ((θ₁ + θ₂) / 2)|) ^ 2) ≤
      Real.sqrt ((uc c θ₁ + uc c θ₂) ^ 2 +
        (Real.sqrt (c * H_E) * |Real.sin (θ₁ / 2)| + Real.sqrt (c * H_E) * |Real.sin (θ₂ / 2)|) ^ 2) := by
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact sq_le_sq.mpr (by rw [abs_of_nonneg (uc_nonneg _ _),
        abs_of_nonneg (add_nonneg (uc_nonneg _ _) (uc_nonneg _ _))]; exact hu)
    · have h1 : 0 ≤ Real.sqrt (c * H_E) * |Real.sin ((θ₁ + θ₂) / 2)| := by positivity
      have h2 : 0 ≤ Real.sqrt (c * H_E) * |Real.sin (θ₁ / 2)| +
          Real.sqrt (c * H_E) * |Real.sin (θ₂ / 2)| := by positivity
      nlinarith [hv]
  exact hmono.trans (minkowski_2d (uc_nonneg _ _) (by positivity) (uc_nonneg _ _) (by positivity))

private theorem thm3_twoVal {n : ℕ} (E : (Fin n → Bool) → Bool) (θ₁ θ₂ : ℝ) (m : ℕ) :
    Hc (twoVal E θ₁ ^ m) ≤ (m : ℝ) ^ 2 * Hc (twoVal E θ₁) ∧
    Real.sqrt (Hc (twoVal E θ₁ * twoVal E θ₂)) ≤
      Real.sqrt (Hc (twoVal E θ₁)) + Real.sqrt (Hc (twoVal E θ₂)) := by
  refine ⟨?_, Hc_twoVal_tri E θ₁ θ₂⟩
  have hsqrt_ind : ∀ k : ℕ, Real.sqrt (Hc (twoVal E ((k : ℝ) * θ₁))) ≤
      (k : ℝ) * Real.sqrt (Hc (twoVal E θ₁)) := fun k => by
    induction k with
    | zero =>
      obtain ⟨_, _, _, _, hform⟩ := Hc_twoVal_decomp E
      rw [Nat.cast_zero, zero_mul, hform 0]
      simp [uc_zero]
    | succ k ih =>
      have heq : twoVal E (((k + 1 : ℕ) : ℝ) * θ₁) = twoVal E ((k : ℝ) * θ₁) * twoVal E θ₁ := by
        rw [twoVal_mul]; congr 1; push_cast; ring
      rw [heq]
      calc Real.sqrt (Hc (twoVal E ((k : ℝ) * θ₁) * twoVal E θ₁))
          ≤ Real.sqrt (Hc (twoVal E ((k : ℝ) * θ₁))) + Real.sqrt (Hc (twoVal E θ₁)) :=
            Hc_twoVal_tri E _ _
        _ ≤ (k : ℝ) * Real.sqrt (Hc (twoVal E θ₁)) + Real.sqrt (Hc (twoVal E θ₁)) := by linarith
        _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt (Hc (twoVal E θ₁)) := by push_cast; ring
  have hH_nn : ∀ θ : ℝ, 0 ≤ Hc (twoVal E θ) := fun θ => by
    obtain ⟨_, _, _, _, hform⟩ := Hc_twoVal_decomp E
    rw [hform θ]; positivity
  rw [twoVal_pow]
  have hsq := sq_le_sq.mpr (show |Real.sqrt (Hc (twoVal E ((m : ℝ) * θ₁)))| ≤
      |(m : ℝ) * Real.sqrt (Hc (twoVal E θ₁))| by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
    exact hsqrt_ind m)
  rw [Real.sq_sqrt (hH_nn _), mul_pow, Real.sq_sqrt (hH_nn _)] at hsq
  exact hsq

/-! ### Part 4: Theorem 4 — Exact Boolean Derivative Shift-Invariance -/

private lemma inf_eq_avg_piv {n : ℕ} (g : (Fin n → Bool) → Bool) (j : Fin n) :
    ∑ S : Finset (Fin n) with j ∈ S, fourier g S ^ 2 =
      avg (fun x => if xor (g x) (g (fl x j)) then (1 : ℝ) else 0) := by
  have h1 : ∑ S : Finset (Fin n) with j ∈ S, fourier g S ^ 2 =
      ∑ S : Finset (Fin n), fh (fun x => (sgn (g x) - sgn (g (fl x j))) / 2) S ^ 2 := by
    simp_rw [fh_lap_coord, fh_eq_fourier]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [h1, parseval]
  refine congrArg avg (funext fun x => ?_)
  cases g x <;> cases g (fl x j) <;> norm_num [sgn]

private theorem thm4_shift_invariance {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n)
    (z : Fin n → Bool) :
    let s (w : Fin n → Bool) := f ∆ (f ∘ (· ∆ w))
    (∑ S : Finset (Fin n) with j ∈ S, fourier (s z) S ^ 2) =
      (∑ S : Finset (Fin n) with j ∈ S, fourier (s (fl z j)) S ^ 2) ∧
    (∑ S : Finset (Fin n) with j ∈ S, fourier (s z) S ^ 2) ≤
      min 1 (2 * ∑ S : Finset (Fin n) with j ∈ S, fourier f S ^ 2) := by
  intro s
  have hpiv : ∀ (w x : Fin n → Bool),
      xor (s w x) (s w (fl x j)) =
        xor (xor (f x) (f (fl x j))) (xor (f (x ∆ w)) (f (fl (x ∆ w) j))) := fun w x => by
    dsimp [s]
    simp only [bool_symmDiff_eq_xor]
    rw [← fl_symmDiff_left x w j]
    cases f x <;> cases f (x ∆ w) <;> cases f (fl x j) <;> cases f (fl (x ∆ w) j) <;> decide
  have hpiv_fl : ∀ x : Fin n → Bool,
      xor (f (fl x j)) (f (fl (fl x j) j)) = xor (f x) (f (fl x j)) := fun x => by
    rw [fl_fl]; cases f x <;> cases f (fl x j) <;> decide
  constructor
  · rw [inf_eq_avg_piv, inf_eq_avg_piv]
    refine congrArg avg (funext fun x => ?_)
    rw [hpiv z x, hpiv (fl z j) x, fl_symmDiff_right x z j, hpiv_fl (x ∆ z)]
  · rw [inf_eq_avg_piv, inf_eq_avg_piv, le_min_iff]
    constructor
    · calc avg (fun x => if xor (s z x) (s z (fl x j)) then (1 : ℝ) else 0)
          ≤ avg (fun _ => (1 : ℝ)) := avg_mono fun x => by split_ifs <;> norm_num
        _ = 1 := avg_const 1
    · have hpt : ∀ x : Fin n → Bool,
          (if xor (s z x) (s z (fl x j)) then (1 : ℝ) else 0) ≤
            (if xor (f x) (f (fl x j)) then (1 : ℝ) else 0) +
              (if xor (f (x ∆ z)) (f (fl (x ∆ z) j)) then (1 : ℝ) else 0) := fun x => by
        rw [hpiv z x]
        cases xor (f x) (f (fl x j)) <;> cases xor (f (x ∆ z)) (f (fl (x ∆ z) j)) <;> norm_num
      have hle := avg_mono hpt
      rw [avg_add, avg_symmDiff z (fun y => if xor (f y) (f (fl y j)) then (1 : ℝ) else 0)] at hle
      linarith

/-! ### Part 5: Theorem 5 — Triangle-Shift Peeling Quadratic Concentration (`T3-Peel`) -/

private noncomputable def gphi (q : ℝ) : ℝ :=
  -(Real.negMulLog (1 + 2 * Real.sqrt (q - q ^ 2)) +
    Real.negMulLog (1 - 2 * Real.sqrt (q - q ^ 2))) / 2

private noncomputable def dgphi (q : ℝ) : ℝ :=
  ((1 - 2 * q) / Real.sqrt (q - q ^ 2)) *
    ((Real.log (1 + 2 * Real.sqrt (q - q ^ 2)) - Real.log (1 - 2 * Real.sqrt (q - q ^ 2))) / 2)

private lemma artanh_ge_cubic {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    s + s ^ 3 / 3 ≤ (Real.log (1 + s) - Real.log (1 - s)) / 2 := by
  let f : ℝ → ℝ := fun u => (Real.log (1 + u) - Real.log (1 - u)) / 2 - (u + u ^ 3 / 3)
  have hderiv : ∀ u : ℝ, 0 < u → u < 1 → HasDerivAt f (u ^ 4 / (1 - u ^ 2)) u := fun u hu0 hu1 => by
    have h1p : 0 < 1 + u := by linarith
    have h1m : 0 < 1 - u := by linarith
    have h1 : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + u)) u := by
      simpa [one_div] using ((hasDerivAt_id' u).const_add 1).log h1p.ne'
    have h2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - u)) u :=
      ((hasDerivAt_id' u).const_sub 1).log h1m.ne'
    have h3 : HasDerivAt (fun t => t + t ^ 3 / 3) (1 + u ^ 2) u := by
      have ha : HasDerivAt (fun t => t ^ 3 / 3) (u ^ 2) u := by
        have := (hasDerivAt_pow 3 u).div_const 3
        rwa [show ((3 : ℕ) : ℝ) * u ^ (3 - 1) / 3 = u ^ 2 by push_cast; ring] at this
      exact (hasDerivAt_id' u).add ha
    have hsub := ((h1.sub h2).div_const 2).sub h3
    rwa [show (1 / (1 + u) - -1 / (1 - u)) / 2 - (1 + u ^ 2) = u ^ 4 / (1 - u ^ 2) by
      have hsq : 1 - u ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p.ne', h1m.ne', hsq]; ring] at hsub
  have hmono : MonotoneOn f (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2
      · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun u hu => by linarith [hu.1]
      · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu => by linarith [hu.2]
    · intro u hu; rw [interior_Ico] at hu
      exact (hderiv u hu.1 hu.2).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Ico] at hu
      rw [(hderiv u hu.1 hu.2).deriv]
      exact div_nonneg (by positivity) (by nlinarith [hu.1, hu.2])
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hs0, hs1⟩ hs0
  dsimp [f] at hle; simp at hle; linarith

private lemma gphi_symm (q : ℝ) : gphi (1 - q) = gphi q := by
  unfold gphi; rw [show (1 - q) - (1 - q) ^ 2 = q - q ^ 2 by ring]

private lemma gphi_continuousOn : ContinuousOn gphi (Set.Icc 0 1) := by
  unfold gphi
  refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.add ?_ ?_)) 2
  · exact Real.continuous_negMulLog.continuousOn.comp
      (continuousOn_const.add (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))))
      (fun _ _ => Set.mem_univ _)
  · exact Real.continuous_negMulLog.continuousOn.comp
      (continuousOn_const.sub (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))))
      (fun _ _ => Set.mem_univ _)

private lemma hasDerivAt_psi {s : ℝ} (h1p : 0 < 1 + s) (h1m : 0 < 1 - s) :
    HasDerivAt (fun u => -(Real.negMulLog (1 + u) + Real.negMulLog (1 - u)) / 2)
      ((Real.log (1 + s) - Real.log (1 - s)) / 2) s := by
  have h1 : HasDerivAt (fun u => (1 + u) * Real.log (1 + u)) (Real.log (1 + s) + 1) s := by
    have ha : HasDerivAt (fun u => 1 + u) 1 s := (hasDerivAt_id' s).const_add 1
    have hb : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa [one_div] using ha.log h1p.ne'
    have hm := ha.mul hb
    rwa [show 1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s)) = Real.log (1 + s) + 1 by
      field_simp [h1p.ne']] at hm
  have h2 : HasDerivAt (fun u => (1 - u) * Real.log (1 - u)) (-(Real.log (1 - s) + 1)) s := by
    have ha : HasDerivAt (fun u => 1 - u) (-1) s := (hasDerivAt_id' s).const_sub 1
    have hb : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - s)) s := ha.log h1m.ne'
    have hm := ha.mul hb
    rwa [show -1 * Real.log (1 - s) + (1 - s) * (-1 / (1 - s)) = -(Real.log (1 - s) + 1) by
      field_simp [h1m.ne']; ring] at hm
  have heq : (fun u => -(Real.negMulLog (1 + u) + Real.negMulLog (1 - u)) / 2) =
      (fun u => ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u)) / 2) := by
    ext u; simp [Real.negMulLog]; ring
  rw [heq]
  have hd := (h1.add h2).div_const 2
  rwa [show (Real.log (1 + s) + 1 + -(Real.log (1 - s) + 1)) / 2 =
      (Real.log (1 + s) - Real.log (1 - s)) / 2 by ring] at hd

private lemma hasDerivAt_gphi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    HasDerivAt gphi (dgphi q) q := by
  set r : ℝ := Real.sqrt (q - q ^ 2)
  have hqq : 0 < q - q ^ 2 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr hqq
  have hr2 : r ^ 2 = q - q ^ 2 := Real.sq_sqrt hqq.le
  have h2r_lt : 2 * r < 1 := by
    have : (2 * r) ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith
  have hq_d : HasDerivAt (fun t => t - t ^ 2) (1 - 2 * q) q := by
    have h2 : HasDerivAt (fun t => t ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
    exact (hasDerivAt_id' q).sub h2
  have hs_d : HasDerivAt (fun t => 2 * Real.sqrt (t - t ^ 2)) ((1 - 2 * q) / r) q := by
    have h := (hq_d.sqrt hqq.ne').const_mul 2
    rwa [show 2 * ((1 - 2 * q) / (2 * r)) = (1 - 2 * q) / r by field_simp [hr.ne']] at h
  have hcomp := (hasDerivAt_psi (by linarith : 0 < 1 + 2 * r) (by linarith : 0 < 1 - 2 * r)).comp q hs_d
  change HasDerivAt gphi _ q at hcomp
  rwa [show ((Real.log (1 + 2 * r) - Real.log (1 - 2 * r)) / 2) * ((1 - 2 * q) / r) = dgphi q by
    unfold dgphi; dsimp [r]; ring] at hcomp

private lemma hasDerivAt_dgphi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    HasDerivAt dgphi
      ((1 - ((Real.log (1 + 2 * Real.sqrt (q - q ^ 2)) -
        Real.log (1 - 2 * Real.sqrt (q - q ^ 2))) / 2) / (2 * Real.sqrt (q - q ^ 2))) /
        (q - q ^ 2)) q := by
  set r : ℝ := Real.sqrt (q - q ^ 2)
  have hqq : 0 < q - q ^ 2 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr hqq
  have hr2 : r ^ 2 = q - q ^ 2 := Real.sq_sqrt hqq.le
  have h1m2q : 0 < 1 - 2 * q := by linarith
  have h2r_lt : 2 * r < 1 := by
    have : (2 * r) ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith
  have h1p : 0 < 1 + 2 * r := by linarith
  have h1m : 0 < 1 - 2 * r := by linarith
  have hq_d : HasDerivAt (fun t => t - t ^ 2) (1 - 2 * q) q := by
    have h2 : HasDerivAt (fun t => t ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
    exact (hasDerivAt_id' q).sub h2
  have hr_d : HasDerivAt (fun t => Real.sqrt (t - t ^ 2)) ((1 - 2 * q) / (2 * r)) q :=
    hq_d.sqrt hqq.ne'
  have hs_d : HasDerivAt (fun t => 2 * Real.sqrt (t - t ^ 2)) ((1 - 2 * q) / r) q := by
    have h := hr_d.const_mul 2
    rwa [show 2 * ((1 - 2 * q) / (2 * r)) = (1 - 2 * q) / r by field_simp [hr.ne']] at h
  have hA : HasDerivAt (fun t => (1 - 2 * t) / Real.sqrt (t - t ^ 2)) (-(1 / (2 * r ^ 3))) q := by
    have hnum : HasDerivAt (fun t => 1 - 2 * t) (-2) q := by
      have h := ((hasDerivAt_id' q).const_mul 2).const_sub 1
      rwa [show -(2 * (1 : ℝ)) = -2 by norm_num] at h
    have hd := hnum.div hr_d hr.ne'
    rwa [show (-2 * r - (1 - 2 * q) * ((1 - 2 * q) / (2 * r))) / r ^ 2 = -(1 / (2 * r ^ 3)) by
      field_simp [hr.ne']; nlinarith [hr2]] at hd
  have hB : HasDerivAt (fun t => (Real.log (1 + 2 * Real.sqrt (t - t ^ 2)) -
      Real.log (1 - 2 * Real.sqrt (t - t ^ 2))) / 2) (1 / ((1 - 2 * q) * r)) q := by
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + 2 * r)) (2 * r) := by
      simpa [one_div] using ((hasDerivAt_id' (2 * r)).const_add 1).log h1p.ne'
    have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - 2 * r)) (2 * r) :=
      ((hasDerivAt_id' (2 * r)).const_sub 1).log h1m.ne'
    have h3 : HasDerivAt (fun u => (Real.log (1 + u) - Real.log (1 - u)) / 2)
        (1 / (1 - (2 * r) ^ 2)) (2 * r) := by
      have hd := (h1.sub h2).div_const 2
      rwa [show (1 / (1 + 2 * r) - -1 / (1 - 2 * r)) / 2 = 1 / (1 - (2 * r) ^ 2) by
        have hfac : 1 - (2 * r) ^ 2 = (1 + 2 * r) * (1 - 2 * r) := by ring
        rw [hfac]; field_simp [h1p.ne', h1m.ne']; ring] at hd
    have hcomp := h3.comp q hs_d
    have hsq : 1 - (2 * r) ^ 2 = (1 - 2 * q) ^ 2 := by nlinarith [hr2]
    rwa [show 1 / (1 - (2 * r) ^ 2) * ((1 - 2 * q) / r) = 1 / ((1 - 2 * q) * r) by
      rw [hsq]; field_simp [h1m2q.ne', hr.ne']] at hcomp
  have hmul := hA.mul hB
  change HasDerivAt dgphi _ q at hmul
  rwa [show -(1 / (2 * r ^ 3)) * ((Real.log (1 + 2 * r) - Real.log (1 - 2 * r)) / 2) +
      (1 - 2 * q) / r * (1 / ((1 - 2 * q) * r)) =
      (1 - ((Real.log (1 + 2 * r) - Real.log (1 - 2 * r)) / 2) / (2 * r)) / (q - q ^ 2) by
    rw [← hr2]; field_simp [hr.ne', h1m2q.ne']; ring] at hmul

private lemma dgphi_antitoneOn : AntitoneOn dgphi (Set.Ioo 0 (1 / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 / 2)) ?_ ?_ ?_
  · exact fun q hq => (hasDerivAt_dgphi hq.1 hq.2).continuousAt.continuousWithinAt
  · intro q hq; rw [interior_Ioo] at hq
    exact (hasDerivAt_dgphi hq.1 hq.2).differentiableAt.differentiableWithinAt
  · intro q hq; rw [interior_Ioo] at hq
    rw [(hasDerivAt_dgphi hq.1 hq.2).deriv]
    set r : ℝ := Real.sqrt (q - q ^ 2)
    have hqq : 0 < q - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hr : 0 < r := Real.sqrt_pos.mpr hqq
    have hr2 : r ^ 2 = q - q ^ 2 := Real.sq_sqrt hqq.le
    have h2r_lt : 2 * r < 1 := by
      have : (2 * r) ^ 2 < 1 ^ 2 := by nlinarith [hq.1, hq.2]
      nlinarith
    have hart := artanh_ge_cubic (by positivity : 0 ≤ 2 * r) h2r_lt
    have hdiv : 1 + (2 * r) ^ 2 / 3 ≤
        ((Real.log (1 + 2 * r) - Real.log (1 - 2 * r)) / 2) / (2 * r) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * r)]; nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hqq.le

private lemma gphi_monotoneOn_half : MonotoneOn gphi (Set.Icc 0 (1 / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    (gphi_continuousOn.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)) ?_ ?_
  · intro q hq; rw [interior_Icc] at hq
    exact (hasDerivAt_gphi hq.1 hq.2).differentiableAt.differentiableWithinAt
  · intro q hq; rw [interior_Icc] at hq
    rw [(hasDerivAt_gphi hq.1 hq.2).deriv]
    unfold dgphi
    have hqq : 0 < q - q ^ 2 := by nlinarith [hq.1, hq.2]
    have hr : 0 < Real.sqrt (q - q ^ 2) := Real.sqrt_pos.mpr hqq
    have h2r_lt : 2 * Real.sqrt (q - q ^ 2) < 1 := by
      have : (2 * Real.sqrt (q - q ^ 2)) ^ 2 < 1 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hqq.le]; nlinarith [hq.1, hq.2]
      nlinarith
    have hlog : Real.log (1 - 2 * Real.sqrt (q - q ^ 2)) ≤ Real.log (1 + 2 * Real.sqrt (q - q ^ 2)) :=
      Real.log_le_log (by linarith) (by linarith)
    exact mul_nonneg (div_nonneg (by linarith [hq.2]) hr.le) (by linarith)

private lemma gphi_concaveOn_half : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) gphi := by
  refine ⟨convex_Icc 0 (1 / 2), fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [show a = 1 by linarith]; simp
  have hsym : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) (1 / 2) → v ∈ Set.Icc (0 : ℝ) (1 / 2) →
      u < v → ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 →
      p * gphi u + q * gphi v ≤ gphi (p * u + q * v) := fun u v hu hv huv p q hp hq hpq => by
    set m : ℝ := p * u + q * v
    have hum : u < m := by
      have : u = p * u + q * u := by rw [← add_mul, hpq, one_mul]
      dsimp [m]; nlinarith only [this, hq, huv]
    have hmv : m < v := by
      have : v = p * v + q * v := by rw [← add_mul, hpq, one_mul]
      dsimp [m]; nlinarith only [this, hp, huv]
    have hm_pos : 0 < m := lt_of_le_of_lt hu.1 hum
    have hm_lt : m < 1 / 2 := lt_of_lt_of_le hmv hv.2
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope gphi dgphi hum
      (gphi_continuousOn.mono fun t ht => ⟨le_trans hu.1 ht.1, by linarith [ht.2, hv.2]⟩)
      (fun t ht => hasDerivAt_gphi (lt_of_le_of_lt hu.1 ht.1) (lt_trans ht.2 hm_lt))
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope gphi dgphi hmv
      (gphi_continuousOn.mono fun t ht => ⟨by linarith [hu.1, ht.1], by linarith [ht.2, hv.2]⟩)
      (fun t ht => hasDerivAt_gphi (lt_trans hm_pos ht.1) (lt_of_lt_of_le ht.2 hv.2))
    have hanti := dgphi_antitoneOn ⟨lt_of_le_of_lt hu.1 hc1.1, lt_trans hc1.2 hm_lt⟩
      ⟨lt_trans hm_pos hc2.1, lt_of_lt_of_le hc2.2 hv.2⟩ (le_of_lt (lt_trans hc1.2 hc2.1))
    rw [hslope1, hslope2, div_le_div_iff₀ (sub_pos.mpr hmv) (sub_pos.mpr hum)] at hanti
    rw [show m - u = q * (v - u) by dsimp [m]; nlinarith, show v - m = p * (v - u) by dsimp [m]; nlinarith] at hanti
    have hvu : 0 < v - u := sub_pos.mpr huv
    have h2 : (p * gphi u + q * gphi v) * (v - u) ≤ ((p + q) * gphi m) * (v - u) := by linarith
    rw [hpq, one_mul] at h2; nlinarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hsym x y hx hy hxy a b ha_pos hb_pos hab
  · rw [← add_mul, ← add_mul, hab, one_mul, one_mul]
  · rw [add_comm (a * x), add_comm (a * gphi x)]; exact hsym y x hy hx hyx b a hb_pos ha_pos (by linarith)

private lemma gphi_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) gphi := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hmain : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u ≤ v →
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      p * gphi u + q * gphi v ≤ gphi (p * u + q * v) := fun u v hu hv huv p q hp hq hpq => by
    by_cases hv12 : v ≤ 1 / 2
    · exact gphi_concaveOn_half.2 ⟨hu.1, le_trans huv hv12⟩ ⟨hv.1, hv12⟩ hp hq hpq
    · by_cases hu12 : 1 / 2 ≤ u
      · have h1 := gphi_concaveOn_half.2 (x := 1 - v) (y := 1 - u)
          ⟨by linarith [hv.2], by linarith⟩ ⟨by linarith [hu.2], by linarith⟩ hq hp (by linarith)
        simp only [smul_eq_mul, gphi_symm] at h1
        rw [show q * (1 - v) + p * (1 - u) = 1 - (p * u + q * v) by nlinarith, gphi_symm] at h1; linarith
      · push Not at hv12 hu12
        set m : ℝ := p * u + q * v; set m' : ℝ := p * u + q * (1 - v)
        have h1 := gphi_concaveOn_half.2 (x := u) (y := 1 - v)
          ⟨hu.1, hu12.le⟩ ⟨by linarith [hv.2], by linarith⟩ hp hq hpq
        simp only [smul_eq_mul, gphi_symm] at h1
        have hm'_nn : 0 ≤ m' := by dsimp [m']; nlinarith [hu.1, hv.2]
        have hm'_le_m : m' ≤ m := by dsimp [m, m']; nlinarith
        have hm'_le_1mm : m' ≤ 1 - m := by dsimp [m, m']; nlinarith
        by_cases hm12 : m ≤ 1 / 2
        · exact h1.trans (gphi_monotoneOn_half ⟨hm'_nn, le_trans hm'_le_m hm12⟩ ⟨by linarith, hm12⟩ hm'_le_m)
        · have hmono := gphi_monotoneOn_half ⟨hm'_nn, le_trans hm'_le_1mm (by linarith)⟩
            ⟨by dsimp [m]; nlinarith [hu.2, hv.2], by linarith⟩ hm'_le_1mm
          rw [gphi_symm] at hmono; exact h1.trans hmono
  rcases le_total x y with hxy | hyx
  · exact hmain x y hx hy hxy a b ha hb hab
  · rw [add_comm (a * x), add_comm (a * gphi x)]; exact hmain y x hy hx hyx b a hb ha (by linarith)

private noncomputable def Fpersp (x y : ℝ) : ℝ :=
  if x + y = 0 then 0 else (x + y) * gphi (y / (x + y))

private lemma Fpersp_comm (x y : ℝ) : Fpersp x y = Fpersp y x := by
  unfold Fpersp
  by_cases h : x + y = 0
  · rw [if_pos h, if_pos (by linarith)]
  · have h' : y + x ≠ 0 := by intro h0; exact h (by linarith)
    rw [if_neg h, if_neg h', add_comm y x]
    congr 1
    rw [← gphi_symm (y / (x + y))]
    congr 1; field_simp [h]; ring

private lemma Fpersp_concave_sum {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) :
    ∑ k ∈ s, w k * Fpersp (a k) (b k) ≤ Fpersp (∑ k ∈ s, w k * a k) (∑ k ∈ s, w k * b k) := by
  set A := ∑ k ∈ s, w k * a k; set B := ∑ k ∈ s, w k * b k
  have hA : 0 ≤ A := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (ha k hk)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (hb k hk)
  by_cases hAB : A + B = 0
  · have hzero : ∀ k ∈ s, w k * Fpersp (a k) (b k) = 0 := fun k hk => by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
        mul_nonneg (hw j hj) (add_nonneg (ha j hj) (hb j hj))).mp
        (by simp_rw [mul_add, Finset.sum_add_distrib]; exact hAB) k hk
      rcases mul_eq_zero.mp hterm0 with hwk | habk
      · rw [hwk, zero_mul]
      · unfold Fpersp; rw [if_pos habk, mul_zero]
    rw [Finset.sum_eq_zero hzero]; unfold Fpersp; rw [if_pos hAB]
  · have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB)
    unfold Fpersp; rw [if_neg hAB]
    let p : ι → ℝ := fun k => w k * (a k + b k) / (A + B)
    let t : ι → ℝ := fun k => if a k + b k = 0 then 0 else b k / (a k + b k)
    have hp_sum : ∑ k ∈ s, p k = 1 := by
      dsimp [p]; rw [← Finset.sum_div]; simp_rw [mul_add, Finset.sum_add_distrib]; exact div_self hAB
    have hjens := gphi_concaveOn.le_map_sum (t := s) (w := p) (p := t)
      (fun k hk => div_nonneg (mul_nonneg (hw k hk) (add_nonneg (ha k hk) (hb k hk))) hAB_pos.le)
      hp_sum (fun k hk => by
        dsimp [t]; split_ifs with h0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hpos : 0 < a k + b k := lt_of_le_of_ne (add_nonneg (ha k hk) (hb k hk)) (Ne.symm h0)
          exact ⟨div_nonneg (hb k hk) hpos.le, (div_le_one hpos).mpr (by linarith [ha k hk])⟩)
    simp only [smul_eq_mul] at hjens
    have hpt_sum : ∑ k ∈ s, p k * t k = B / (A + B) := by
      calc ∑ k ∈ s, p k * t k
          = ∑ k ∈ s, w k * b k / (A + B) := Finset.sum_congr rfl fun k hk => by
              dsimp [p, t]; split_ifs with h0
              · have hb0 : b k = 0 := by linarith [ha k hk, hb k hk]
                simp [hb0]
              · field_simp [h0, hAB_pos.ne']
        _ = B / (A + B) := (Finset.sum_div _ _ _).symm
    rw [hpt_sum] at hjens
    have hmul := mul_le_mul_of_nonneg_left hjens hAB_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hmul
    dsimp [p, t]; split_ifs with h0
    · simp [h0]
    · have : (A + B) * (w k * (a k + b k) / (A + B) * gphi (b k / (a k + b k))) =
          w k * ((a k + b k) * gphi (b k / (a k + b k))) := by field_simp [hAB_pos.ne']
      linarith

private lemma ent_bit_eq_Fpersp_real (a b : ℝ) :
    Real.negMulLog (((a + b) ^ 2 + (a - b) ^ 2) / 2) -
      (Real.negMulLog ((a + b) ^ 2) + Real.negMulLog ((a - b) ^ 2)) / 2 =
      Fpersp (a ^ 2) (b ^ 2) := by
  set r : ℝ := a ^ 2 + b ^ 2
  by_cases hr0 : r = 0
  · have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha0, hb0, Fpersp]
  have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
  set s : ℝ := 2 * |a| * |b| / r
  have hs1 : s ≤ 1 := by dsimp [s, r]; rw [div_le_one hr_pos]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have hmid : ((a + b) ^ 2 + (a - b) ^ 2) / 2 = r := by dsimp [r]; ring
  have hpair : Real.negMulLog ((a + b) ^ 2) + Real.negMulLog ((a - b) ^ 2) =
      Real.negMulLog (r * (1 + s)) + Real.negMulLog (r * (1 - s)) := by
    have hrs : r * s = 2 * |a * b| := by
      dsimp [s]; rw [mul_div_cancel₀ _ hr_pos.ne', abs_mul]; ring
    rcases le_or_gt 0 (a * b) with hab | hab
    · rw [abs_of_nonneg hab] at hrs
      congr 1 <;> congr 1 <;> dsimp [r] at hrs ⊢ <;> linarith
    · rw [abs_of_neg hab] at hrs
      rw [add_comm]
      congr 1 <;> congr 1 <;> dsimp [r] at hrs ⊢ <;> linarith
  have hs_eq : 2 * Real.sqrt (b ^ 2 / r - (b ^ 2 / r) ^ 2) = s := by
    have h1 : b ^ 2 / r - (b ^ 2 / r) ^ 2 = (|a| * |b| / r) ^ 2 := by
      dsimp [r]; field_simp [hr_pos.ne']; rw [sq_abs, sq_abs]; ring
    rw [h1, Real.sqrt_sq (by positivity)]; dsimp [s]; ring
  rw [hmid, hpair, negMulLog_mul_nonneg hr_pos.le (by positivity),
    negMulLog_mul_nonneg hr_pos.le (by linarith)]
  unfold Fpersp gphi; rw [if_neg hr0, hs_eq]
  simp only [Real.negMulLog]; ring

private lemma ent_pair_convex {ι : Type*} [Fintype ι] (w a b : ι → ℝ)
    (hw : ∀ y, 0 ≤ w y) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    let A := ∑ y, w y * a y
    let B := ∑ y, w y * b y
    Real.negMulLog ((A + B) / 2) - (Real.negMulLog A + Real.negMulLog B) / 2 ≤
      ∑ y, w y * (Real.negMulLog ((a y + b y) / 2) - (Real.negMulLog (a y) + Real.negMulLog (b y)) / 2) := by
  intro A B
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (ha y)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hb y)
  by_cases hAB0 : A + B = 0
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rw [hA0, hB0]; simp only [add_zero, zero_div, Real.negMulLog_zero, sub_self]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (hw y) ?_
    have hc := Real.concaveOn_negMulLog.2 (ha y) (hb y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hc; rw [show 1 / 2 * a y + 1 / 2 * b y = (a y + b y) / 2 by ring] at hc; linarith
  have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB0)
  have hphi_eq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Real.negMulLog ((x + y) / 2) - (Real.negMulLog x + Real.negMulLog y) / 2 =
        (x + y) / 2 * Real.log 2 + (Real.negMulLog (x + y) - Real.negMulLog x - Real.negMulLog y) / 2 := fun x y hx hy => by
    by_cases hxy : x + y = 0
    · simp [show x = 0 by linarith, show y = 0 by linarith]
    · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
      simp only [Real.negMulLog]; rw [Real.log_div hxy_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have h1 : ∀ (c : ι → ℝ), (∀ y, 0 ≤ c y) → (∀ y, c y ≤ a y + b y) → ∀ y : ι,
      w y * c y * Real.log ((∑ z, w z * c z) / (A + B)) ≤
      w y * c y * Real.log (c y / (a y + b y)) +
        w y * ((∑ z, w z * c z) / (A + B) * (a y + b y) - c y) := fun c hc hcle y => by
    set C : ℝ := ∑ z, w z * c z
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hc z)
    by_cases hwy : w y * c y = 0
    · rw [hwy, zero_mul, zero_mul, zero_add]
      rcases mul_eq_zero.mp hwy with hw0 | hc0
      · rw [hw0, zero_mul]
      · rw [hc0, sub_zero]; exact mul_nonneg (hw y) (mul_nonneg (div_nonneg hC_nn hAB_pos.le) (add_nonneg (ha y) (hb y)))
    · have hw_pos : 0 < w y := lt_of_le_of_ne (hw y) (fun h => hwy (by rw [← h, zero_mul]))
      have hc_pos : 0 < c y := lt_of_le_of_ne (hc y) (fun h => hwy (by rw [← h, mul_zero]))
      have hab_pos : 0 < a y + b y := lt_of_lt_of_le hc_pos (hcle y)
      have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hw_pos hc_pos)
        (Finset.single_le_sum (f := fun z => w z * c z) (fun z _ => mul_nonneg (hw z) (hc z)) (Finset.mem_univ y))
      have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hC_pos hAB_pos) (div_pos hc_pos hab_pos))
      rw [Real.log_div (div_pos hC_pos hAB_pos).ne' (div_pos hc_pos hab_pos).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hw_pos hc_pos).le
      have hsimp : w y * c y * ((C / (A + B)) / (c y / (a y + b y)) - 1) =
          w y * (C / (A + B) * (a y + b y) - c y) := by field_simp [hc_pos.ne', hAB_pos.ne', hab_pos.ne']
      linarith
  have hsum_a := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 a ha (fun z => by linarith [hb z]) y
  have hsum_b := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 b hb (fun z => by linarith [ha z]) y
  simp_rw [Finset.sum_add_distrib] at hsum_a hsum_b
  have hcancel : (∑ y, w y * (A / (A + B) * (a y + b y) - a y)) +
      (∑ y, w y * (B / (A + B) * (a y + b y) - b y)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun y _ => ?_
    have h1' : A / (A + B) + B / (A + B) = 1 := by field_simp [hAB_pos.ne']
    calc w y * (A / (A + B) * (a y + b y) - a y) + w y * (B / (A + B) * (a y + b y) - b y)
        = w y * ((A / (A + B) + B / (A + B) - 1) * (a y + b y)) := by ring
      _ = 0 := by rw [h1']; ring
  have hpair_log : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x * Real.log (x / (x + y)) + y * Real.log (y / (x + y)) =
        Real.negMulLog (x + y) - Real.negMulLog x - Real.negMulLog y := fun x y hx hy => by
    simp only [Real.negMulLog]
    by_cases hxy : x + y = 0
    · rw [show x = 0 by linarith, show y = 0 by linarith]; ring
    · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
      by_cases hx0 : x = 0
      · by_cases hy0 : y = 0
        · rw [hx0, hy0]; ring
        · rw [hx0, zero_add, Real.log_div hy0 hy0]; ring
      · by_cases hy0 : y = 0
        · rw [hy0, add_zero, Real.log_div hx0 hx0]; ring
        · rw [Real.log_div hx0 hxy_pos.ne', Real.log_div hy0 hxy_pos.ne']; ring
  have hL_eq : (∑ y, w y * a y * Real.log (A / (A + B))) + (∑ y, w y * b y * Real.log (B / (A + B))) =
      Real.negMulLog (A + B) - Real.negMulLog A - Real.negMulLog B := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; exact hpair_log A B hA_nn hB_nn
  have hR_eq : (∑ y, w y * a y * Real.log (a y / (a y + b y))) +
      (∑ y, w y * b y * Real.log (b y / (a y + b y))) =
      ∑ y, w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hpair_log (a y) (b y) (ha y) (hb y)]; ring
  have hls : Real.negMulLog (A + B) - Real.negMulLog A - Real.negMulLog B ≤
      ∑ y, w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y)) := by
    change (∑ y, w y * a y * Real.log (A / (A + B))) ≤ _ at hsum_a
    change (∑ y, w y * b y * Real.log (B / (A + B))) ≤ _ at hsum_b
    linarith
  rw [hphi_eq A B hA_nn hB_nn]
  have hrhs_eq : ∑ y, w y * (Real.negMulLog ((a y + b y) / 2) - (Real.negMulLog (a y) + Real.negMulLog (b y)) / 2) =
      (A + B) / 2 * Real.log 2 +
        (∑ y, w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y))) / 2 := by
    have h1' : ∑ y, w y * (Real.negMulLog ((a y + b y) / 2) - (Real.negMulLog (a y) + Real.negMulLog (b y)) / 2) =
        ∑ y, (w y * ((a y + b y) / 2 * Real.log 2) +
          w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y)) / 2) :=
      Finset.sum_congr rfl fun y _ => by rw [hphi_eq (a y) (b y) (ha y) (hb y)]; ring
    rw [h1', Finset.sum_add_distrib, ← Finset.sum_div]; congr 1
    dsimp [A, B]; rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hrhs_eq]; linarith

private lemma ent_tensorize : ∀ (n : ℕ) (u : (Fin n → Bool) → ℝ), (∀ z, 0 ≤ u z) →
    Real.negMulLog (avg u) - avg (fun z => Real.negMulLog (u z)) ≤
      ∑ i : Fin n, avg (fun z =>
        Real.negMulLog ((u z + u (fl z i)) / 2) -
          (Real.negMulLog (u z) + Real.negMulLog (u (fl z i))) / 2) := by
  intro n
  induction n with
  | zero =>
    intro u _; simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : avg u = u default := by
      unfold avg; rw [pow_zero, one_mul, Fintype.sum_unique]; congr 1; exact Subsingleton.elim _ _
    have h2 : avg (fun z => Real.negMulLog (u z)) = Real.negMulLog (u default) := by
      unfold avg; rw [pow_zero, one_mul, Fintype.sum_unique]; congr 2; exact Subsingleton.elim _ _
    rw [h1, h2]; linarith
  | succ n ih =>
    intro u hu
    let u0 : (Fin n → Bool) → ℝ := fun y => u (Fin.cons false y)
    let u1 : (Fin n → Bool) → ℝ := fun y => u (Fin.cons true y)
    have hu0 : ∀ y, 0 ≤ u0 y := fun y => hu _
    have hu1 : ∀ y, 0 ≤ u1 y := fun y => hu _
    have h0 := ih u0 hu0
    have h1 := ih u1 hu1
    have hpair := ent_pair_convex (fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n) u0 u1
      (fun _ => by positivity) hu0 hu1
    have hA_eq : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * u0 y = avg u0 := by unfold avg; rw [Finset.mul_sum]
    have hB_eq : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * u1 y = avg u1 := by unfold avg; rw [Finset.mul_sum]
    dsimp only at hpair; rw [hA_eq, hB_eq] at hpair
    have hhead : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n *
        (Real.negMulLog ((u0 y + u1 y) / 2) - (Real.negMulLog (u0 y) + Real.negMulLog (u1 y)) / 2) =
        avg (fun z => Real.negMulLog ((u z + u (fl z 0)) / 2) -
          (Real.negMulLog (u z) + Real.negMulLog (u (fl z 0))) / 2) := by
      rw [avg_cons]
      have hfl0 : ∀ y : Fin n → Bool, fl (Fin.cons false y) 0 = Fin.cons true y := fun y => by
        ext k; refine Fin.cases ?_ ?_ k <;> simp [fl]
      have hfl1 : ∀ y : Fin n → Bool, fl (Fin.cons true y) 0 = Fin.cons false y := fun y => by
        ext k; refine Fin.cases ?_ ?_ k <;> simp [fl]
      simp_rw [hfl0, hfl1]
      have hcomm : avg (fun y => Real.negMulLog ((u1 y + u0 y) / 2) - (Real.negMulLog (u1 y) + Real.negMulLog (u0 y)) / 2) =
          avg (fun y => Real.negMulLog ((u0 y + u1 y) / 2) - (Real.negMulLog (u0 y) + Real.negMulLog (u1 y)) / 2) :=
        congrArg avg (funext fun y => by rw [add_comm (u1 y), add_comm (Real.negMulLog (u1 y))])
      change ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n *
          (Real.negMulLog ((u0 y + u1 y) / 2) - (Real.negMulLog (u0 y) + Real.negMulLog (u1 y)) / 2) =
        (avg (fun y => Real.negMulLog ((u0 y + u1 y) / 2) - (Real.negMulLog (u0 y) + Real.negMulLog (u1 y)) / 2) +
          avg (fun y => Real.negMulLog ((u1 y + u0 y) / 2) - (Real.negMulLog (u1 y) + Real.negMulLog (u0 y)) / 2)) / 2
      rw [hcomm]; unfold avg; rw [Finset.mul_sum]; ring
    have htail : ∀ i : Fin n,
        (avg (fun y => Real.negMulLog ((u0 y + u0 (fl y i)) / 2) -
            (Real.negMulLog (u0 y) + Real.negMulLog (u0 (fl y i))) / 2) +
          avg (fun y => Real.negMulLog ((u1 y + u1 (fl y i)) / 2) -
            (Real.negMulLog (u1 y) + Real.negMulLog (u1 (fl y i))) / 2)) / 2 =
        avg (fun z => Real.negMulLog ((u z + u (fl z i.succ)) / 2) -
          (Real.negMulLog (u z) + Real.negMulLog (u (fl z i.succ))) / 2) := fun i => by
      rw [avg_cons]
      have hfl_s : ∀ (b : Bool) (y : Fin n → Bool), fl (Fin.cons b y) i.succ = Fin.cons b (fl y i) := fun b y => by
        ext k; refine Fin.cases ?_ (fun j => ?_) k
        · simp only [fl, Fin.cons_zero]; exact Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
        · by_cases hji : j = i
          · subst hji; simp [fl]
          · simp [fl, hji]
      simp_rw [hfl_s]; rfl
    rw [Fin.sum_univ_succ, avg_cons u, avg_cons (fun z => Real.negMulLog (u z))]
    have hsum_tail : ∑ i : Fin n, avg (fun z => Real.negMulLog ((u z + u (fl z i.succ)) / 2) -
          (Real.negMulLog (u z) + Real.negMulLog (u (fl z i.succ))) / 2) =
        ((∑ i : Fin n, avg (fun y => Real.negMulLog ((u0 y + u0 (fl y i)) / 2) -
            (Real.negMulLog (u0 y) + Real.negMulLog (u0 (fl y i))) / 2)) +
          (∑ i : Fin n, avg (fun y => Real.negMulLog ((u1 y + u1 (fl y i)) / 2) -
            (Real.negMulLog (u1 y) + Real.negMulLog (u1 (fl y i))) / 2))) / 2 := by
      symm; rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => htail i
    linarith

private lemma psi_le_poly6 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    -(Real.negMulLog (1 + s) + Real.negMulLog (1 - s)) / 2 ≤
      s ^ 2 / 2 + s ^ 4 / 12 + s ^ 6 / 9 := by
  let f : ℝ → ℝ := fun t => t ^ 2 / 2 + t ^ 4 / 12 + t ^ 6 / 9 +
    (Real.negMulLog (1 + t) + Real.negMulLog (1 - t)) / 2
  let g : ℝ → ℝ := fun t => t + t ^ 3 / 3 + 2 / 3 * t ^ 5 - (Real.log (1 + t) - Real.log (1 - t)) / 2
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.div_const (ContinuousOn.add ?_ ?_) 2)
    · exact Real.continuous_negMulLog.continuousOn.comp (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _)
    · exact Real.continuous_negMulLog.continuousOn.comp (continuousOn_const.sub continuousOn_id) (fun _ _ => Set.mem_univ _)
  have hf_deriv : ∀ t : ℝ, 0 < t → t < 1 → HasDerivAt f (g t) t := fun t ht0 ht1 => by
    have h2 : HasDerivAt (fun u => u ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2; rwa [show ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t by push_cast; ring] at this
    have h4 : HasDerivAt (fun u => u ^ 4 / 12) (t ^ 3 / 3) t := by
      have := (hasDerivAt_pow 4 t).div_const 12; rwa [show ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 12 = t ^ 3 / 3 by push_cast; ring] at this
    have h6 : HasDerivAt (fun u => u ^ 6 / 9) (2 / 3 * t ^ 5) t := by
      have := (hasDerivAt_pow 6 t).div_const 9; rwa [show ((6 : ℕ) : ℝ) * t ^ (6 - 1) / 9 = 2 / 3 * t ^ 5 by push_cast; ring] at this
    have hsub := ((h2.add h4).add h6).add (hasDerivAt_psi (by linarith : 0 < 1 + t) (by linarith : 0 < 1 - t)).neg
    have heq : f = fun u => (u ^ 2 / 2 + u ^ 4 / 12 + u ^ 6 / 9) +
        -(-(Real.negMulLog (1 + u) + Real.negMulLog (1 - u)) / 2) := by ext u; dsimp [f]; ring
    rw [heq]
    rwa [show t + t ^ 3 / 3 + 2 / 3 * t ^ 5 + -((Real.log (1 + t) - Real.log (1 - t)) / 2) = g t by
      dsimp [g]; ring] at hsub
  have hg_deriv : ∀ t : ℝ, 0 < t → t < 1 →
      HasDerivAt g (t ^ 4 * (7 - 10 * t ^ 2) / (3 * (1 - t ^ 2))) t := fun t ht0 ht1 => by
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have h3 : HasDerivAt (fun u => u ^ 3 / 3) (t ^ 2) t := by
      have := (hasDerivAt_pow 3 t).div_const 3; rwa [show ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 3 = t ^ 2 by push_cast; ring] at this
    have h5 : HasDerivAt (fun u => 2 / 3 * u ^ 5) (10 / 3 * t ^ 4) t := by
      have := (hasDerivAt_pow 5 t).const_mul (2 / 3 : ℝ); rwa [show 2 / 3 * (((5 : ℕ) : ℝ) * t ^ (5 - 1)) = 10 / 3 * t ^ 4 by push_cast; ring] at this
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id' t).const_add 1).log h1p.ne'
    have h2 : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - t)) t := ((hasDerivAt_id' t).const_sub 1).log h1m.ne'
    have hsub := (((hasDerivAt_id' t).add h3).add h5).sub ((h1.sub h2).div_const 2)
    rwa [show (1 + t ^ 2 + 10 / 3 * t ^ 4) - (1 / (1 + t) - -1 / (1 - t)) / 2 =
        t ^ 4 * (7 - 10 * t ^ 2) / (3 * (1 - t ^ 2)) by
      have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp [h1p.ne', h1m.ne', hsq]; ring] at hsub
  set s0 := Real.sqrt (7 / 10)
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by norm_num)
  have hs0_sq : s0 ^ 2 = 7 / 10 := Real.sq_sqrt (by norm_num)
  have hs0_lt1 : s0 < 1 := by nlinarith [hs0_sq]
  have hg_cont : ContinuousOn g (Set.Ico 0 1) := by
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) 2)
    · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => by linarith [ht.1]
    · exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht => by linarith [ht.2]
  have hg_mono : MonotoneOn g (Set.Icc 0 s0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s0)
      (hg_cont.mono fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hs0_lt1⟩)
      (fun t ht => by rw [interior_Icc] at ht; exact (hg_deriv t ht.1 (lt_trans ht.2 hs0_lt1)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht; rw [(hg_deriv t ht.1 (lt_trans ht.2 hs0_lt1)).deriv]
        have ht2 : t ^ 2 ≤ 7 / 10 := by nlinarith [ht.1, ht.2, hs0_sq]
        exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by nlinarith))
  have hg_anti : AntitoneOn g (Set.Ico s0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico s0 1)
      (hg_cont.mono fun t ht => ⟨le_trans hs0_pos.le ht.1, ht.2⟩)
      (fun t ht => by rw [interior_Ico] at ht; exact (hg_deriv t (lt_trans hs0_pos ht.1) ht.2).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Ico] at ht; rw [(hg_deriv t (lt_trans hs0_pos ht.1) ht.2).deriv]
        have ht2 : 7 / 10 ≤ t ^ 2 := by nlinarith [ht.1, hs0_pos, hs0_sq]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
          (by nlinarith [ht.2, hs0_pos, ht.1]))
  have hg0 : g 0 = 0 := by simp [g]
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : 0 ≤ f 1 := by
    dsimp [f]; simp only [one_pow, one_add_one_eq_two, sub_self, Real.negMulLog]
    linarith [Real.log_two_lt_d9]
  suffices h : 0 ≤ f s by dsimp [f] at h; linarith
  rcases hs0.eq_or_lt with rfl | hs_pos
  · linarith
  · rcases hs1.eq_or_lt with rfl | hs_lt1
    · exact hf1
    · by_cases hgs : 0 ≤ g s
      · have hmono_f : MonotoneOn f (Set.Icc 0 s) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            (hf_cont.mono fun t ht => ⟨ht.1, le_trans ht.2 hs_lt1.le⟩)
            (fun t ht => by rw [interior_Icc] at ht; exact (hf_deriv t ht.1 (lt_trans ht.2 hs_lt1)).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht; rw [(hf_deriv t ht.1 (lt_trans ht.2 hs_lt1)).deriv]
              by_cases hts0 : t ≤ s0
              · linarith [hg_mono ⟨le_rfl, hs0_pos.le⟩ ⟨ht.1.le, hts0⟩ ht.1.le]
              · push Not at hts0
                exact le_trans hgs (hg_anti ⟨hts0.le, lt_trans ht.2 hs_lt1⟩
                  ⟨le_trans hts0.le ht.2.le, hs_lt1⟩ ht.2.le))
        linarith [hmono_f ⟨le_rfl, hs_pos.le⟩ ⟨hs_pos.le, le_rfl⟩ hs_pos.le]
      · push Not at hgs
        have hs_gt : s0 < s := by
          by_contra hle; push Not at hle
          linarith [hg_mono ⟨le_rfl, hs0_pos.le⟩ ⟨hs_pos.le, hle⟩ hs_pos.le]
        have hanti_f : AntitoneOn f (Set.Icc s 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc s 1)
            (hf_cont.mono fun t ht => ⟨le_trans hs_pos.le ht.1, ht.2⟩)
            (fun t ht => by rw [interior_Icc] at ht; exact (hf_deriv t (lt_trans hs_pos ht.1) ht.2).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht; rw [(hf_deriv t (lt_trans hs_pos ht.1) ht.2).deriv]
              exact le_trans (hg_anti ⟨hs_gt.le, hs_lt1⟩ ⟨le_trans hs_gt.le ht.1.le, ht.2⟩ ht.1.le) hgs.le)
        linarith [hanti_f ⟨le_rfl, hs_lt1.le⟩ ⟨hs_lt1.le, le_rfl⟩ hs_lt1.le]

private lemma B_tri_le_six_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    Fpersp ((1 - q) ^ 3) (q ^ 3) + 3 * Fpersp (q * (1 - q) ^ 2) (q ^ 2 * (1 - q)) ≤ 6 * q ^ 2 := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp [Fpersp, gphi]
  have h1mq : 0 < 1 - q := by linarith
  have hden1 : 0 < (1 - q) ^ 3 + q ^ 3 := by positivity
  have hden2 : 0 < q * (1 - q) ^ 2 + q ^ 2 * (1 - q) := by positivity
  have hterm1 : Fpersp ((1 - q) ^ 3) (q ^ 3) ≤ 25 / 9 * q ^ 3 := by
    unfold Fpersp; rw [if_neg hden1.ne']
    set t1 := q ^ 3 / ((1 - q) ^ 3 + q ^ 3)
    set s1 := 2 * Real.sqrt (t1 - t1 ^ 2)
    have ht1_nn : 0 ≤ t1 := div_nonneg (by positivity) hden1.le
    have ht1_le1 : t1 ≤ 1 := (div_le_one hden1).mpr (by linarith [pow_pos h1mq 3])
    have hs1_sq : s1 ^ 2 = 4 * (1 - q) ^ 3 * q ^ 3 / ((1 - q) ^ 3 + q ^ 3) ^ 2 := by
      dsimp [s1, t1]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; field_simp [hden1.ne']; ring
    have hs1_le1 : s1 ≤ 1 := by
      have : s1 ^ 2 ≤ 1 := by
        rw [hs1_sq, div_le_one (sq_pos_of_pos hden1)]; nlinarith [sq_nonneg ((1 - q) ^ 3 - q ^ 3)]
      nlinarith [Real.sqrt_nonneg (t1 - t1 ^ 2)]
    have hpsi := psi_le_poly6 (show 0 ≤ s1 by dsimp [s1]; positivity) hs1_le1
    have hpsi2 : gphi t1 ≤ 25 / 36 * s1 ^ 2 := by
      change -(Real.negMulLog (1 + s1) + Real.negMulLog (1 - s1)) / 2 ≤ _
      have hs12 : s1 ^ 2 ≤ 1 := by nlinarith [hs1_le1, show 0 ≤ s1 by dsimp [s1]; positivity]
      have hs14 : s1 ^ 4 ≤ s1 ^ 2 := by nlinarith [sq_nonneg s1]
      have hs16 : s1 ^ 6 ≤ s1 ^ 2 := by nlinarith [sq_nonneg (s1 ^ 2), sq_nonneg s1]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpsi2 hden1.le
    have hsimp : ((1 - q) ^ 3 + q ^ 3) * (25 / 36 * s1 ^ 2) =
        25 / 9 * q ^ 3 * ((1 - q) ^ 3 / ((1 - q) ^ 3 + q ^ 3)) := by
      rw [hs1_sq]; field_simp [hden1.ne']; ring
    have hfrac : (1 - q) ^ 3 / ((1 - q) ^ 3 + q ^ 3) ≤ 1 :=
      (div_le_one hden1).mpr (by linarith [pow_pos hq_pos 3])
    rw [hsimp] at hmul; nlinarith [pow_pos hq_pos 3]
  have hterm2 : 3 * Fpersp (q * (1 - q) ^ 2) (q ^ 2 * (1 - q)) ≤
      6 * q ^ 2 * (1 - q) ^ 2 + 4 * q ^ 3 * (1 - q) ^ 3 + 64 / 3 * q ^ 4 * (1 - q) ^ 4 := by
    unfold Fpersp; rw [if_neg hden2.ne', show q * (1 - q) ^ 2 + q ^ 2 * (1 - q) = q * (1 - q) by ring]
    rw [show q ^ 2 * (1 - q) / (q * (1 - q)) = q by field_simp [hq_pos.ne', h1mq.ne']]
    set s2 := 2 * Real.sqrt (q - q ^ 2)
    have hs2_sq : s2 ^ 2 = 4 * q * (1 - q) := by
      dsimp [s2]; rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
    have hs2_le1 : s2 ≤ 1 := by
      have : s2 ^ 2 ≤ 1 := by rw [hs2_sq]; nlinarith [sq_nonneg (2 * q - 1)]
      nlinarith [Real.sqrt_nonneg (q - q ^ 2)]
    have hpsi := psi_le_poly6 (show 0 ≤ s2 by dsimp [s2]; positivity) hs2_le1
    have hpsi_q : gphi q ≤ 2 * q * (1 - q) + 4 / 3 * (q * (1 - q)) ^ 2 + 64 / 9 * (q * (1 - q)) ^ 3 := by
      change -(Real.negMulLog (1 + s2) + Real.negMulLog (1 - s2)) / 2 ≤ _
      rw [show s2 ^ 4 = (s2 ^ 2) ^ 2 by ring, show s2 ^ 6 = (s2 ^ 2) ^ 3 by ring, hs2_sq] at hpsi; linarith
    have := mul_le_mul_of_nonneg_left hpsi_q (show 0 ≤ 3 * (q * (1 - q)) by positivity); linarith
  have hq4 : q * (1 - q) ^ 4 ≤ 256 / 3125 := by
    set t := 5 * q - 1
    have hpoly : 256 - 3125 * (q * (1 - q) ^ 4) = t ^ 2 * (160 - 80 * t + t ^ 2 * (15 - t)) := by dsimp [t]; ring
    have hfac : 0 ≤ 160 - 80 * t + t ^ 2 * (15 - t) := by dsimp [t] at *; nlinarith [sq_nonneg t]
    linarith [mul_nonneg (sq_nonneg t) hfac]
  have h1mq3 : (1 - q) ^ 3 ≤ 1 := by nlinarith [sq_nonneg (1 - q)]
  have := mul_le_mul_of_nonneg_left
    (show 4 * (1 - q) ^ 3 + 64 / 3 * (q * (1 - q) ^ 4) + 25 / 9 ≤ 6 * (2 - q) by linarith)
    (show 0 ≤ q ^ 3 by positivity)
  linarith

private lemma fh2_h_tri {n : ℕ} (f : (Fin n → Bool) → Bool) (c : Fin n → Bool)
    (U V : Finset (Fin n)) :
    avg (fun a => avg (fun b => sgn (f (a ∆ c)) * sgn (f (a ∆ b)) * sgn (f b) * chi U a * chi V b)) =
      ∑ S : Finset (Fin n), fourier f S * fourier f (S ∆ U) * fourier f (S ∆ U ∆ V) * chi S c := by
  have hexp : ∀ a b : Fin n → Bool,
      sgn (f (a ∆ c)) * sgn (f (a ∆ b)) * sgn (f b) * chi U a * chi V b =
        ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n), ∑ S₃ : Finset (Fin n),
          (fourier f S₁ * fourier f S₂ * fourier f S₃ * chi S₁ c) *
            ((chi (S₁ ∆ S₂) a * chi U a) * (chi (S₂ ∆ S₃) b * chi V b)) := fun a b => by
    conv_lhs =>
      rw [fourier_inversion (fun x => sgn (f x)) (a ∆ c),
        fourier_inversion (fun x => sgn (f x)) (a ∆ b),
        fourier_inversion (fun x => sgn (f x)) b]
    simp_rw [fh_eq_fourier, chi_symmDiff_arg]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    conv_lhs => arg 1; arg 1; arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₃ _ => ?_
    rw [← chi_mul_chi S₁ S₂ a, ← chi_mul_chi S₂ S₃ b]; ring
  simp_rw [hexp, avg_sum]
  refine Finset.sum_congr rfl fun S₁ _ => ?_
  have hS23 : ∀ S₂ S₃ : Finset (Fin n),
      avg (fun a => avg (fun b =>
        (fourier f S₁ * fourier f S₂ * fourier f S₃ * chi S₁ c) *
          ((chi (S₁ ∆ S₂) a * chi U a) * (chi (S₂ ∆ S₃) b * chi V b)))) =
      if S₃ = S₂ ∆ V then
        (fourier f S₁ * fourier f S₂ * fourier f (S₂ ∆ V) * chi S₁ c) *
          (if S₁ ∆ S₂ = U then 1 else 0)
      else 0 := fun S₂ S₃ => by
    have hb : ∀ a : Fin n → Bool,
        avg (fun b => (fourier f S₁ * fourier f S₂ * fourier f S₃ * chi S₁ c) *
          ((chi (S₁ ∆ S₂) a * chi U a) * (chi (S₂ ∆ S₃) b * chi V b))) =
        ((fourier f S₁ * fourier f S₂ * fourier f S₃ * chi S₁ c) *
          (chi (S₁ ∆ S₂) a * chi U a)) * (if S₂ ∆ S₃ = V then 1 else 0) := fun a => by
      rw [← avg_chi_mul_chi (S₂ ∆ S₃) V, ← avg_const_mul]; exact congrArg avg (funext fun b => by ring)
    simp_rw [hb]
    have ha : avg (fun a => ((fourier f S₁ * fourier f S₂ * fourier f S₃ * chi S₁ c) *
          (chi (S₁ ∆ S₂) a * chi U a)) * (if S₂ ∆ S₃ = V then 1 else 0)) =
        ((fourier f S₁ * fourier f S₂ * fourier f S₃ * chi S₁ c) * (if S₂ ∆ S₃ = V then 1 else 0)) *
          (if S₁ ∆ S₂ = U then 1 else 0) := by
      rw [← avg_chi_mul_chi (S₁ ∆ S₂) U, ← avg_const_mul]; exact congrArg avg (funext fun a => by ring)
    rw [ha]
    have hiff : S₂ ∆ S₃ = V ↔ S₃ = S₂ ∆ V := ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
    by_cases h : S₃ = S₂ ∆ V
    · rw [if_pos (hiff.mpr h), if_pos h, h]; ring
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; ring
  simp_rw [hS23, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hS2 : ∀ S₂ : Finset (Fin n),
      (fourier f S₁ * fourier f S₂ * fourier f (S₂ ∆ V) * chi S₁ c) * (if S₁ ∆ S₂ = U then 1 else 0) =
      if S₂ = S₁ ∆ U then fourier f S₁ * fourier f (S₁ ∆ U) * fourier f (S₁ ∆ U ∆ V) * chi S₁ c else 0 := fun S₂ => by
    have hiff : S₁ ∆ S₂ = U ↔ S₂ = S₁ ∆ U := ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
    by_cases h : S₂ = S₁ ∆ U
    · rw [if_pos (hiff.mpr h), if_pos h, h, mul_one]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
  simp_rw [hS2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma fh_h_tri_coeff {n : ℕ} (f : (Fin n → Bool) → Bool) (U V S : Finset (Fin n)) :
    fh (fun c => avg (fun a => avg (fun b =>
      sgn (f (a ∆ c)) * sgn (f (a ∆ b)) * sgn (f b) * chi U a * chi V b))) S =
    fourier f S * fourier f (S ∆ U) * fourier f (S ∆ U ∆ V) := by
  unfold fh
  simp_rw [fh2_h_tri, Finset.sum_mul, avg_sum]
  have hterm : ∀ T : Finset (Fin n),
      avg (fun c => fourier f T * fourier f (T ∆ U) * fourier f (T ∆ U ∆ V) * chi T c * chi S c) =
      if T = S then fourier f S * fourier f (S ∆ U) * fourier f (S ∆ U ∆ V) else 0 := fun T => by
    have h1 : avg (fun c => fourier f T * fourier f (T ∆ U) * fourier f (T ∆ U ∆ V) * chi T c * chi S c) =
        (fourier f T * fourier f (T ∆ U) * fourier f (T ∆ U ∆ V)) * avg (fun c => chi T c * chi S c) := by
      rw [← avg_const_mul]; exact congrArg avg (funext fun c => by ring)
    rw [h1, avg_chi_mul_chi]
    split_ifs with h <;> simp [h]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_bucket_tri {n : ℕ} (p : Finset (Fin n) → ℝ) (i : Fin n) (bS bU bV : Bool) :
    let q (b : Bool) := ∑ S : Finset (Fin n) with decide (i ∈ S) = b, p S
    ∑ U with decide (i ∈ U) = bU, ∑ V with decide (i ∈ V) = bV,
      ∑ S with decide (i ∈ S) = bS, p S * p (S ∆ U) * p (S ∆ U ∆ V) =
    q bS * q (xor bS bU) * q (xor (xor bS bU) bV) := by
  intro q
  have hdec : ∀ (A B : Finset (Fin n)),
      decide (i ∈ A ∆ B) = xor (decide (i ∈ A)) (decide (i ∈ B)) := fun A B => by
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [Finset.mem_symmDiff, hA, hB]
  rw [Finset.sum_comm]
  have hstep1 : ∀ U ∈ Finset.univ.filter (fun U : Finset (Fin n) => decide (i ∈ U) = bU),
      ∑ V with decide (i ∈ V) = bV, ∑ S with decide (i ∈ S) = bS, p S * p (S ∆ U) * p (S ∆ U ∆ V) =
      (∑ S with decide (i ∈ S) = bS, p S * p (S ∆ U)) * q (xor (xor bS bU) bV) := fun U hU => by
    have hbU : decide (i ∈ U) = bU := (Finset.mem_filter.mp hU).2
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hbS : decide (i ∈ S) = bS := (Finset.mem_filter.mp hS).2
    rw [← Finset.mul_sum]; congr 1; dsimp [q]
    refine Finset.sum_bij (fun V _ => S ∆ U ∆ V)
      (fun V hV => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hdec, hdec, hbS, hbU, (Finset.mem_filter.mp hV).2]⟩)
      (fun V₁ _ V₂ _ h => by have := congrArg ((S ∆ U) ∆ ·) h; simpa using this)
      (fun W hW => ⟨(S ∆ U) ∆ W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hdec, hdec, hbS, hbU, (Finset.mem_filter.mp hW).2]
        cases bS <;> cases bU <;> cases bV <;> decide⟩, by simp⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_comm, Finset.sum_congr rfl hstep1, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  have hstep2 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => decide (i ∈ S) = bS),
      ∑ U with decide (i ∈ U) = bU, p S * p (S ∆ U) = p S * q (xor bS bU) := fun S hS => by
    have hbS : decide (i ∈ S) = bS := (Finset.mem_filter.mp hS).2
    rw [← Finset.mul_sum]; congr 1; dsimp [q]
    refine Finset.sum_bij (fun U _ => S ∆ U)
      (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hdec, hbS, (Finset.mem_filter.mp hU).2]⟩)
      (fun U₁ _ U₂ _ h => by have := congrArg (S ∆ ·) h; simpa using this)
      (fun T hT => ⟨S ∆ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hdec, hbS, (Finset.mem_filter.mp hT).2]
        cases bS <;> cases bU <;> decide⟩, by simp⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_congr rfl hstep2, ← Finset.sum_mul]

private theorem thm5_t3_peel {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hinf : ∀ i : Fin n, ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2 ≤ 1 / 2) :
    let Pt U V := ∑ S : Finset (Fin n), (fourier f S * fourier f (S ∆ U) * fourier f (S ∆ U ∆ V)) ^ 2
    let D := (∑ U : Finset (Fin n), ∑ V : Finset (Fin n), Real.negMulLog (Pt U V)) -
      avg fun c => ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
        Real.negMulLog ((avg fun a => avg fun b =>
          sgn (f (a ∆ c)) * sgn (f (a ∆ b)) * sgn (f b) * chi U a * chi V b) ^ 2)
    0 ≤ D ∧ D ≤ 6 * ∑ i : Fin n, (∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2) ^ 2 := by
  intro Pt D
  let g : Finset (Fin n) → Finset (Fin n) → (Fin n → Bool) → ℝ := fun U V c =>
    avg fun a => avg fun b => sgn (f (a ∆ c)) * sgn (f (a ∆ b)) * sgn (f b) * chi U a * chi V b
  have havg_sq : ∀ U V : Finset (Fin n), avg (fun c => g U V c ^ 2) = Pt U V := fun U V => by
    rw [← parseval (g U V)]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [g, Pt]; rw [fh_h_tri_coeff]
  have hD_eq : D = ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
      (Real.negMulLog (avg fun c => g U V c ^ 2) - avg fun c => Real.negMulLog (g U V c ^ 2)) := by
    dsimp [D]
    simp_rw [avg_sum, ← Finset.sum_sub_distrib, havg_sq]
    rfl
  constructor
  · rw [hD_eq]
    refine Finset.sum_nonneg fun U _ => Finset.sum_nonneg fun V _ => ?_
    have hwsum : ∑ _ : Fin n → Bool, (2 : ℝ)⁻¹ ^ n = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
      have : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp
    have hjens := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (w := fun _ => (2 : ℝ)⁻¹ ^ n) (p := fun c => g U V c ^ 2)
      (fun _ _ => by positivity) hwsum (fun _ _ => Set.mem_Ici.mpr (sq_nonneg _))
    simp only [smul_eq_mul] at hjens
    have h1 : ∑ c : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * Real.negMulLog (g U V c ^ 2) =
        avg (fun c => Real.negMulLog (g U V c ^ 2)) := by unfold avg; rw [Finset.mul_sum]
    have h2 : ∑ c : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * g U V c ^ 2 = avg (fun c => g U V c ^ 2) := by
      unfold avg; rw [Finset.mul_sum]
    rw [h1, h2] at hjens; linarith
  · rw [hD_eq]
    have htens : ∑ U : Finset (Fin n), ∑ V : Finset (Fin n),
        (Real.negMulLog (avg fun c => g U V c ^ 2) - avg fun c => Real.negMulLog (g U V c ^ 2)) ≤
        ∑ i : Fin n, ∑ U : Finset (Fin n), ∑ V : Finset (Fin n), avg (fun c =>
          Real.negMulLog ((g U V c ^ 2 + g U V (fl c i) ^ 2) / 2) -
            (Real.negMulLog (g U V c ^ 2) + Real.negMulLog (g U V (fl c i) ^ 2)) / 2) := by
      refine (Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun V _ =>
        ent_tensorize n (fun c => g U V c ^ 2) (fun _ => sq_nonneg _)).trans_eq ?_
      exact (Finset.sum_congr rfl fun U _ => Finset.sum_comm).trans Finset.sum_comm
    refine htens.trans ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
    set qi : ℝ := ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2
    have hqi0 : 0 ≤ qi := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let p : Finset (Fin n) → ℝ := fun S => fourier f S ^ 2
    let qb : Bool → ℝ := fun b => ∑ S : Finset (Fin n) with decide (i ∈ S) = b, p S
    have hqt : qb true = qi := by dsimp [qb, qi, p]; congr 1; ext S; simp
    have hqf : qb false = 1 - qi := by
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S) p
      rw [parseval_bool f] at hsp
      have hfilt : Finset.univ.filter (fun S : Finset (Fin n) => decide (i ∈ S) = false) =
          Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S) := by ext S; simp
      dsimp [qb]; rw [hfilt]; dsimp [qi, p] at *; linarith
    let α : Finset (Fin n) → Finset (Fin n) → (Fin n → Bool) → ℝ := fun U V c => (g U V c + g U V (fl c i)) / 2
    let β : Finset (Fin n) → Finset (Fin n) → (Fin n → Bool) → ℝ := fun U V c => (g U V c - g U V (fl c i)) / 2
    have hbucket : ∀ bU bV : Bool,
        ∑ U with decide (i ∈ U) = bU, ∑ V with decide (i ∈ V) = bV, avg (fun c =>
          Real.negMulLog ((g U V c ^ 2 + g U V (fl c i) ^ 2) / 2) -
            (Real.negMulLog (g U V c ^ 2) + Real.negMulLog (g U V (fl c i) ^ 2)) / 2) ≤
        Fpersp (qb false * qb (xor false bU) * qb (xor (xor false bU) bV))
               (qb true * qb (xor true bU) * qb (xor (xor true bU) bV)) := fun bU bV => by
      have hpt : ∀ U V c, Real.negMulLog ((g U V c ^ 2 + g U V (fl c i) ^ 2) / 2) -
          (Real.negMulLog (g U V c ^ 2) + Real.negMulLog (g U V (fl c i) ^ 2)) / 2 =
          Fpersp (α U V c ^ 2) (β U V c ^ 2) := fun U V c => by
        rw [← show α U V c + β U V c = g U V c by dsimp [α, β]; ring,
          ← show α U V c - β U V c = g U V (fl c i) by dsimp [α, β]; ring]
        exact ent_bit_eq_Fpersp_real (α U V c) (β U V c)
      simp_rw [hpt]
      set sU := Finset.univ.filter (fun U : Finset (Fin n) => decide (i ∈ U) = bU)
      set sV := Finset.univ.filter (fun V : Finset (Fin n) => decide (i ∈ V) = bV)
      have hlhs : ∑ U ∈ sU, ∑ V ∈ sV, avg (fun c => Fpersp (α U V c ^ 2) (β U V c ^ 2)) =
          ∑ x ∈ (sU ×ˢ sV) ×ˢ (Finset.univ : Finset (Fin n → Bool)),
            (2 : ℝ)⁻¹ ^ n * Fpersp (α x.1.1 x.1.2 x.2 ^ 2) (β x.1.1 x.1.2 x.2 ^ 2) := by
        rw [Finset.sum_product, Finset.sum_product]
        exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun V _ => by unfold avg; rw [Finset.mul_sum]
      rw [hlhs]
      have hjens := Fpersp_concave_sum ((sU ×ˢ sV) ×ˢ (Finset.univ : Finset (Fin n → Bool)))
        (fun _ => (2 : ℝ)⁻¹ ^ n) (fun x => α x.1.1 x.1.2 x.2 ^ 2) (fun x => β x.1.1 x.1.2 x.2 ^ 2)
        (fun _ _ => by positivity) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      have hsum_half : ∀ (bS : Bool) (hfn : Finset (Fin n) → Finset (Fin n) → (Fin n → Bool) → ℝ),
          (∀ U V S, fh (hfn U V) S ^ 2 = if decide (i ∈ S) = bS then p S * p (S ∆ U) * p (S ∆ U ∆ V) else 0) →
          ∑ x ∈ (sU ×ˢ sV) ×ˢ (Finset.univ : Finset (Fin n → Bool)), (2 : ℝ)⁻¹ ^ n * hfn x.1.1 x.1.2 x.2 ^ 2 =
            qb bS * qb (xor bS bU) * qb (xor (xor bS bU) bV) := fun bS hfn hfh => by
        rw [Finset.sum_product, Finset.sum_product]
        have hUV : ∀ U V, ∑ c : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * hfn U V c ^ 2 =
            ∑ S with decide (i ∈ S) = bS, p S * p (S ∆ U) * p (S ∆ U ∆ V) := fun U V => by
          rw [← Finset.mul_sum]; change avg (fun c => hfn U V c ^ 2) = _
          rw [← parseval (hfn U V)]; simp_rw [hfh U V, ← Finset.sum_filter]
        simp_rw [hUV]; exact sum_bucket_tri p i bS bU bV
      rw [hsum_half false α (fun U V S => by
            dsimp [α]; rw [fh_avg_coord]; by_cases hiS : i ∈ S
            · simp [hiS]
            · simp only [hiS, decide_false, ite_true, not_false_eq_true]; dsimp [g, p]; rw [fh_h_tri_coeff]; ring),
          hsum_half true β (fun U V S => by
            dsimp [β]; rw [fh_lap_coord]; by_cases hiS : i ∈ S
            · simp only [hiS, decide_true, ite_true]; dsimp [g, p]; rw [fh_h_tri_coeff]; ring
            · simp [hiS])] at hjens
      exact hjens
    have hsplit1 : ∀ F : Finset (Fin n) → ℝ,
        ∑ U : Finset (Fin n), F U =
        (∑ U with decide (i ∈ U) = false, F U) + (∑ U with decide (i ∈ U) = true, F U) := fun F => by
      have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun U : Finset (Fin n) => decide (i ∈ U) = false) F).symm
      rwa [show Finset.univ.filter (fun U : Finset (Fin n) => ¬(decide (i ∈ U) = false)) =
        Finset.univ.filter (fun U : Finset (Fin n) => decide (i ∈ U) = true) by ext U; simp] at h
    rw [hsplit1]; simp_rw [hsplit1, Finset.sum_add_distrib]
    have hb00 := hbucket false false; have hb01 := hbucket false true
    have hb10 := hbucket true false; have hb11 := hbucket true true
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, hqt, hqf] at hb00 hb01 hb10 hb11
    rw [show Fpersp ((1 - qi) * (1 - qi) * (1 - qi)) (qi * qi * qi) = Fpersp ((1 - qi) ^ 3) (qi ^ 3) by congr 1 <;> ring] at hb00
    rw [show Fpersp ((1 - qi) * (1 - qi) * qi) (qi * qi * (1 - qi)) = Fpersp (qi * (1 - qi) ^ 2) (qi ^ 2 * (1 - qi)) by congr 1 <;> ring] at hb01
    rw [show Fpersp ((1 - qi) * qi * qi) (qi * (1 - qi) * (1 - qi)) = Fpersp (qi * (1 - qi) ^ 2) (qi ^ 2 * (1 - qi)) by rw [Fpersp_comm]; congr 1 <;> ring] at hb10
    rw [show Fpersp ((1 - qi) * qi * (1 - qi)) (qi * (1 - qi) * qi) = Fpersp (qi * (1 - qi) ^ 2) (qi ^ 2 * (1 - qi)) by congr 1 <;> ring] at hb11
    linarith [B_tri_le_six_sq hqi0 (hinf i)]

end OMA.FEIR35H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R35.H1 := by
  intro n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g₁ g₂
    exact OMA.FEIR35H1.thm1_z4_lift g₁ g₂
  · intro θ φ
    exact OMA.FEIR35H1.thm2_prod_metric θ φ
  · intro E θ₁ θ₂ m
    exact OMA.FEIR35H1.thm3_twoVal E θ₁ θ₂ m
  · intro f j z
    exact OMA.FEIR35H1.thm4_shift_invariance f j z
  · intro f hinf
    exact OMA.FEIR35H1.thm5_t3_peel f hinf
