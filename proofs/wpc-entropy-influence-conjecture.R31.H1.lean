import OMAReductions.R_wpc_entropy_influence_conjecture_R31

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R31.H1`

We prove the sharp complex Shift-Peeling ceiling `MDE-1` and quantitative Gross-LSI corollary
bundled in `OMA.R_wpc_entropy_influence_conjecture_R31.H1` using purely finite sums (zero
`MeasureTheory` and zero integrals):

1. **Quantitative Gross-LSI (`g''(q) ≤ -4/3`) & Sharp 1D Ceilings**:
   - `4/3 q^2 - 4 q ≤ negMulLog(1 + s) + negMulLog(1 - s)` for `s = 2 √(q - q^2)` on `[0, 1]`,
   - `E_1(q) := h_2(2 q - 2 q^2) - (1/2) h_2(4 q - 4 q^2) ≤ 1.54 q` on `[0, 1]`,
   - `M_1(q) := 2 h_2(q) - (1/2) h_2(4 q - 4 q^2) ≤ 3.38 q` on `[0, 1]`.
2. **Sharp Complex Shift-Peeling Ceiling (`MDE-1`)**:
   - For every `L^2`-unit `f : (Fin n → Bool) → ℂ`,
     `H(E_z[p_{s_z}]) ≤ E_z[H(s_z)] + ∑_i E_1(I_i(f))` and
     `2 H(f) ≤ E_z[H(s_z)] + ∑_i M_1(I_i(f))` via discrete entropy tensorization, complex
     orthogonality, and perspective Jensen concavity of `Fpersp`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR31H1

open OMA.S_wpc_entropy_influence_conjecture Finset
open scoped symmDiff

/-! ### Part 0: Core Discrete Fourier & Complex Fourier Toolkit -/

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

private noncomputable def lc {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n)
    (x : Fin n → Bool) : ℂ :=
  (g x - g (fl x i)) / 2

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

private lemma fl_invol {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]

private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x :=
  fl_invol i x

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

private lemma chi_xor {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    chi S (fun i => xor (x i) (y i)) = chi S x * chi S y := by
  unfold chi; simp_rw [sgn_xor, Finset.prod_mul_distrib]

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

private lemma fhc_fl {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n) (S : Finset (Fin n)) :
    fhc (fun x => g (fl x i)) S = if i ∈ S then -fhc g S else fhc g S := by
  apply Complex.ext
  · rw [fhc_re, show fh (fun x => (g (fl x i)).re) S = fh (fun x => (fun y => (g y).re) (fl x i)) S from rfl,
      fh_fl (fun y => (g y).re) i S]
    by_cases hi : i ∈ S <;> simp [hi, fhc_re]
  · rw [fhc_im, show fh (fun x => (g (fl x i)).im) S = fh (fun x => (fun y => (g y).im) (fl x i)) S from rfl,
      fh_fl (fun y => (g y).im) i S]
    by_cases hi : i ∈ S <;> simp [hi, fhc_im]

private lemma fhc_lc {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n) (S : Finset (Fin n)) :
    fhc (lc g i) S = if i ∈ S then fhc g S else 0 := by
  apply Complex.ext
  · rw [fhc_re]
    have hre : (fun x => (lc g i x).re) = fun x => ((g x).re - (g (fl x i)).re) / 2 := by
      ext x; simp [lc]
    rw [hre, fh_lap_coord]; by_cases hi : i ∈ S <;> simp [hi, fhc_re]
  · rw [fhc_im]
    have him : (fun x => (lc g i x).im) = fun x => ((g x).im - (g (fl x i)).im) / 2 := by
      ext x; simp [lc]
    rw [him, fh_lap_coord]; by_cases hi : i ∈ S <;> simp [hi, fhc_im]

private lemma negMulLog_mul_pos {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) :
    Real.negMulLog (c * q) = c * Real.negMulLog q + q * Real.negMulLog c := by
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  · unfold Real.negMulLog; rw [Real.log_mul hc.ne' hq'.ne']; ring

/-! ### Part 2: Sharp Complex Shift-Peeling Ceiling `MDE-1` & Quantitative Gross-LSI -/

private noncomputable def h2 (q : ℝ) : ℝ :=
  Real.negMulLog q + Real.negMulLog (1 - q)

private noncomputable def gphi (q : ℝ) : ℝ :=
  -(Real.negMulLog (1 + 2 * Real.sqrt (q - q ^ 2)) +
    Real.negMulLog (1 - 2 * Real.sqrt (q - q ^ 2))) / 2

private lemma log_one_add_ge_pade22 {x : ℝ} (hx : 0 ≤ x) :
    3 * x * (2 + x) / (6 + 6 * x + x ^ 2) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - 3 * t * (2 + t) / (6 + 6 * t + t ^ 2)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (t ^ 4 / ((1 + t) * (6 + 6 * t + t ^ 2) ^ 2)) t := fun t ht => by
    have h1t : 0 < 1 + t := by linarith
    have hd_pos : 0 < 6 + 6 * t + t ^ 2 := by nlinarith
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun u => 1 + u) 1 t := (hasDerivAt_id' t).const_add 1
      simpa [one_div] using ha.log h1t.ne'
    have hnum : HasDerivAt (fun u => 3 * u * (2 + u)) (6 + 6 * t) t := by
      have ha : HasDerivAt (fun u => 3 * u) 3 t := by simpa using (hasDerivAt_id' t).const_mul 3
      have hb : HasDerivAt (fun u => 2 + u) 1 t := (hasDerivAt_id' t).const_add 2
      have := ha.mul hb
      rwa [show 3 * (2 + t) + 3 * t * 1 = 6 + 6 * t by ring] at this
    have hden : HasDerivAt (fun u => 6 + 6 * u + u ^ 2) (6 + 2 * t) t := by
      have ha : HasDerivAt (fun u => 6 + 6 * u) 6 t := by
        simpa using ((hasDerivAt_id' t).const_mul 6).const_add 6
      have hb : HasDerivAt (fun u => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ha.add hb
    have h2 : HasDerivAt (fun u => 3 * u * (2 + u) / (6 + 6 * u + u ^ 2))
        (((6 + 6 * t) * (6 + 6 * t + t ^ 2) - 3 * t * (2 + t) * (6 + 2 * t)) / (6 + 6 * t + t ^ 2) ^ 2) t :=
      hnum.div hden hd_pos.ne'
    have hsub : HasDerivAt f
        (1 / (1 + t) - ((6 + 6 * t) * (6 + 6 * t + t ^ 2) - 3 * t * (2 + t) * (6 + 2 * t)) / (6 + 6 * t + t ^ 2) ^ 2) t :=
      h1.sub h2
    rwa [show 1 / (1 + t) - ((6 + 6 * t) * (6 + 6 * t + t ^ 2) - 3 * t * (2 + t) * (6 + 2 * t)) /
        (6 + 6 * t + t ^ 2) ^ 2 = t ^ 4 / ((1 + t) * (6 + 6 * t + t ^ 2) ^ 2) by
      field_simp [h1t.ne', hd_pos.ne']; ring] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => by
          have : (0 : ℝ) ≤ t := ht; linarith
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
          have : (0 : ℝ) ≤ t := ht; nlinarith
    · intro t ht; rw [interior_Ici] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hderiv t ht0).deriv]; positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at hle; simp only [add_zero, Real.log_one, mul_zero, zero_mul, zero_div, sub_zero] at hle
  linarith

private lemma log_one_add_le_pade21 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x * (6 + x) / (6 + 4 * x) := by
  let f : ℝ → ℝ := fun t => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t)
  have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f (4 * t ^ 3 / ((1 + t) * (6 + 4 * t) ^ 2)) t := fun t ht => by
    have h1t : 0 < 1 + t := by linarith
    have hd_pos : 0 < 6 + 4 * t := by linarith
    have h1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun u => 1 + u) 1 t := (hasDerivAt_id' t).const_add 1
      simpa [one_div] using ha.log h1t.ne'
    have hnum : HasDerivAt (fun u => u * (6 + u)) (6 + 2 * t) t := by
      have hb : HasDerivAt (fun u => 6 + u) 1 t := (hasDerivAt_id' t).const_add 6
      have := (hasDerivAt_id' t).mul hb
      rwa [show 1 * (6 + t) + t * 1 = 6 + 2 * t by ring] at this
    have hden : HasDerivAt (fun u => 6 + 4 * u) 4 t := by
      simpa using ((hasDerivAt_id' t).const_mul 4).const_add 6
    have h2 : HasDerivAt (fun u => u * (6 + u) / (6 + 4 * u))
        (((6 + 2 * t) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2) t :=
      hnum.div hden hd_pos.ne'
    have hsub := h2.sub h1
    rwa [show ((6 + 2 * t) * (6 + 4 * t) - t * (6 + t) * 4) / (6 + 4 * t) ^ 2 - 1 / (1 + t) =
        4 * t ^ 3 / ((1 + t) * (6 + 4 * t) ^ 2) by
      field_simp [h1t.ne', hd_pos.ne']; ring] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => by
          have : (0 : ℝ) ≤ t := ht; linarith
      · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht => by
          have : (0 : ℝ) ≤ t := ht; linarith
    · intro t ht; rw [interior_Ici] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hderiv t ht0).deriv]; positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [f] at hle; simp only [add_zero, Real.log_one, zero_mul, zero_div, sub_zero] at hle
  linarith

private lemma log_le_pade22_unit {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Real.log x ≤ 3 * (x ^ 2 - 1) / (x ^ 2 + 4 * x + 1) := by
  set y : ℝ := 1 / x - 1
  have hy0 : 0 ≤ y := by dsimp [y]; rw [sub_nonneg, le_div_iff₀ hx0]; linarith
  have h1y : 1 + y = 1 / x := by dsimp [y]; ring
  have hlb := log_one_add_ge_pade22 hy0
  rw [h1y, one_div, Real.log_inv] at hlb
  have hd1 : 0 < x ^ 2 + 4 * x + 1 := by nlinarith
  have hd2 : 0 < 6 + 6 * y + y ^ 2 := by nlinarith
  have heq : 3 * y * (2 + y) / (6 + 6 * y + y ^ 2) = -(3 * (x ^ 2 - 1) / (x ^ 2 + 4 * x + 1)) := by
    have hden : 6 + 6 * (1 / x - 1) + (1 / x - 1) ^ 2 = (x ^ 2 + 4 * x + 1) / x ^ 2 := by
      field_simp [hx0.ne']; ring
    dsimp [y]; rw [hden, ← neg_div]; field_simp [hx0.ne', hd1.ne']; ring
  linarith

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
  unfold gphi
  have h : (1 - q) - (1 - q) ^ 2 = q - q ^ 2 := by ring
  rw [h]

private lemma gphi_continuousOn : ContinuousOn gphi (Set.Icc 0 1) := by
  unfold gphi
  refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.add ?_ ?_)) 2
  · exact Real.continuous_negMulLog.continuousOn.comp
      (continuousOn_const.add (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))))
      (fun _ _ => Set.mem_univ _)
  · exact Real.continuous_negMulLog.continuousOn.comp
      (continuousOn_const.sub (continuousOn_const.mul (Continuous.continuousOn (by fun_prop))))
      (fun _ _ => Set.mem_univ _)

private noncomputable def dgphi (q : ℝ) : ℝ :=
  ((1 - 2 * q) / Real.sqrt (q - q ^ 2)) *
    ((Real.log (1 + 2 * Real.sqrt (q - q ^ 2)) - Real.log (1 - 2 * Real.sqrt (q - q ^ 2))) / 2)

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
  have hr_d : HasDerivAt (fun t => Real.sqrt (t - t ^ 2)) ((1 - 2 * q) / (2 * r)) q :=
    hq_d.sqrt hqq.ne'
  have hs_d : HasDerivAt (fun t => 2 * Real.sqrt (t - t ^ 2)) ((1 - 2 * q) / r) q := by
    have h := hr_d.const_mul 2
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
      have hsq : 1 - (2 * r) ^ 2 ≠ 0 := by nlinarith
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

private lemma deriv_dgphi_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    deriv dgphi q ≤ -(4 / 3 : ℝ) := by
  rw [(hasDerivAt_dgphi hq0 hq1).deriv]
  set r : ℝ := Real.sqrt (q - q ^ 2)
  have hqq : 0 < q - q ^ 2 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr hqq
  have hr2 : r ^ 2 = q - q ^ 2 := Real.sq_sqrt hqq.le
  have h2r_lt : 2 * r < 1 := by
    have : (2 * r) ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith
  have hart := artanh_ge_cubic (by positivity : 0 ≤ 2 * r) h2r_lt
  have hdiv : 1 + (2 * r) ^ 2 / 3 ≤
      ((Real.log (1 + 2 * r) - Real.log (1 - 2 * r)) / 2) / (2 * r) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * r)]; nlinarith
  rw [div_le_iff₀ hqq]; nlinarith [hr2]

private lemma dgphi_antitoneOn : AntitoneOn dgphi (Set.Ioo 0 (1 / 2)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 / 2)) ?_ ?_ ?_
  · exact fun q hq => (hasDerivAt_dgphi hq.1 hq.2).continuousAt.continuousWithinAt
  · intro q hq; rw [interior_Ioo] at hq
    exact (hasDerivAt_dgphi hq.1 hq.2).differentiableAt.differentiableWithinAt
  · intro q hq; rw [interior_Ioo] at hq; linarith [deriv_dgphi_le hq.1 hq.2]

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
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hsym : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) (1 / 2) → v ∈ Set.Icc (0 : ℝ) (1 / 2) →
      u < v → ∀ p q : ℝ, 0 < p → 0 < q → p + q = 1 →
      p * gphi u + q * gphi v ≤ gphi (p * u + q * v) := fun u v hu hv huv p q hp hq hpq => by
    set m : ℝ := p * u + q * v
    have hum : u < m := by
      have : u = p * u + q * u := by rw [← add_mul, hpq, one_mul]
      dsimp [m]; nlinarith
    have hmv : m < v := by
      have : v = p * v + q * v := by rw [← add_mul, hpq, one_mul]
      dsimp [m]; nlinarith
    have hm_pos : 0 < m := lt_of_le_of_lt hu.1 hum
    have hm_lt : m < 1 / 2 := lt_of_lt_of_le hmv hv.2
    have hcont1 : ContinuousOn gphi (Set.Icc u m) :=
      gphi_continuousOn.mono (fun t ht => ⟨le_trans hu.1 ht.1, by linarith [ht.2, hv.2]⟩)
    have hcont2 : ContinuousOn gphi (Set.Icc m v) :=
      gphi_continuousOn.mono (fun t ht => ⟨by linarith [hu.1, ht.1], by linarith [ht.2, hv.2]⟩)
    have hdif1 : ∀ t ∈ Set.Ioo u m, HasDerivAt gphi (dgphi t) t := fun t ht =>
      hasDerivAt_gphi (lt_of_le_of_lt hu.1 ht.1) (lt_trans ht.2 hm_lt)
    have hdif2 : ∀ t ∈ Set.Ioo m v, HasDerivAt gphi (dgphi t) t := fun t ht =>
      hasDerivAt_gphi (lt_trans hm_pos ht.1) (lt_of_lt_of_le ht.2 hv.2)
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope gphi dgphi hum hcont1 hdif1
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope gphi dgphi hmv hcont2 hdif2
    have hc1_mem : c1 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨lt_of_le_of_lt hu.1 hc1.1, lt_trans hc1.2 hm_lt⟩
    have hc2_mem : c2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨lt_trans hm_pos hc2.1, lt_of_lt_of_le hc2.2 hv.2⟩
    have hanti : dgphi c2 ≤ dgphi c1 := dgphi_antitoneOn hc1_mem hc2_mem (le_of_lt (lt_trans hc1.2 hc2.1))
    rw [hslope1, hslope2] at hanti
    have hmx : m - u = q * (v - u) := by dsimp [m]; nlinarith
    have hvm : v - m = p * (v - u) := by dsimp [m]; nlinarith
    have h1 : (gphi v - gphi m) * (m - u) ≤ (gphi m - gphi u) * (v - m) := by
      rwa [div_le_div_iff₀ (sub_pos.mpr hmv) (sub_pos.mpr hum)] at hanti
    rw [hmx, hvm] at h1
    have hvu : 0 < v - u := sub_pos.mpr huv
    have h2 : (p * gphi u + q * gphi v) * (v - u) ≤ ((p + q) * gphi m) * (v - u) := by linarith
    rw [hpq, one_mul] at h2
    nlinarith
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hsym x y hx hy hxy a b ha_pos hb_pos hab
  · rw [← add_mul, ← add_mul, hab, one_mul, one_mul]
  · rw [add_comm (a * x), add_comm (a * gphi x)]
    exact hsym y x hy hx hyx b a hb_pos ha_pos (by linarith)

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
        have heq : q * (1 - v) + p * (1 - u) = 1 - (p * u + q * v) := by nlinarith
        rw [heq, gphi_symm] at h1; linarith
      · push Not at hv12 hu12
        set m : ℝ := p * u + q * v
        set m' : ℝ := p * u + q * (1 - v)
        have h1 := gphi_concaveOn_half.2 (x := u) (y := 1 - v)
          ⟨hu.1, hu12.le⟩ ⟨by linarith [hv.2], by linarith⟩ hp hq hpq
        simp only [smul_eq_mul, gphi_symm] at h1
        have hm'_nn : 0 ≤ m' := by dsimp [m']; nlinarith [hu.1, hv.2]
        have hm'_le_m : m' ≤ m := by dsimp [m, m']; nlinarith
        have hm'_le_1mm : m' ≤ 1 - m := by dsimp [m, m']; nlinarith
        by_cases hm12 : m ≤ 1 / 2
        · exact h1.trans (gphi_monotoneOn_half ⟨hm'_nn, le_trans hm'_le_m hm12⟩ ⟨by linarith, hm12⟩ hm'_le_m)
        · have h1mm : 1 - m ≤ 1 / 2 := by linarith
          have h1mm_nn : 0 ≤ 1 - m := by dsimp [m]; nlinarith [hu.2, hv.2]
          have hmono := gphi_monotoneOn_half ⟨hm'_nn, le_trans hm'_le_1mm h1mm⟩ ⟨h1mm_nn, h1mm⟩ hm'_le_1mm
          rw [gphi_symm] at hmono
          exact h1.trans hmono
  rcases le_total x y with hxy | hyx
  · exact hmain x y hx hy hxy a b ha hb hab
  · rw [add_comm (a * x), add_comm (a * gphi x)]
    exact hmain y x hy hx hyx b a hb ha (by linarith)

private lemma gphi_le_quad {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    4 / 3 * q ^ 2 - 4 * q ≤
      Real.negMulLog (1 + 2 * Real.sqrt (q - q ^ 2)) +
        Real.negMulLog (1 - 2 * Real.sqrt (q - q ^ 2)) := by
  suffices h : gphi q ≤ 2 * q - 2 / 3 * q ^ 2 by unfold gphi at h; linarith
  have hhalf : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → gphi t ≤ 2 * t - 2 / 3 * t ^ 2 := fun t ht0 ht1 => by
    have hdg_ub : ∀ u : ℝ, 0 < u → u < 1 / 2 → dgphi u ≤ 2 - 4 / 3 * u := fun u hu0 hu1 => by
      have hderiv_f : ∀ x : ℝ, 0 < x → x < 1 / 2 →
          HasDerivAt (fun y => dgphi y + 4 / 3 * y) (deriv dgphi x + 4 / 3) x := fun x hx0 hx1 => by
        have hd1 := hasDerivAt_dgphi hx0 hx1
        have hd2 : HasDerivAt (fun y => 4 / 3 * y) (4 / 3) x := by
          simpa using (hasDerivAt_id' x).const_mul (4 / 3 : ℝ)
        rw [hd1.deriv]
        exact hd1.add hd2
      have hanti_f : AntitoneOn (fun x => dgphi x + 4 / 3 * x) (Set.Ioo 0 (1 / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 (1 / 2)) ?_ ?_ ?_
        · exact fun x hx => (hderiv_f x hx.1 hx.2).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Ioo] at hx
          exact (hderiv_f x hx.1 hx.2).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Ioo] at hx
          rw [(hderiv_f x hx.1 hx.2).deriv]; linarith [deriv_dgphi_le hx.1 hx.2]
      by_contra hgt
      push Not at hgt
      set δ : ℝ := dgphi u + 4 / 3 * u - 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      set η : ℝ := min (u / 2) (min (1 / 16) (δ / 16))
      have hη_pos : 0 < η := by positivity
      set ε : ℝ := η ^ 2
      have hε_pos : 0 < ε := sq_pos_of_pos hη_pos
      have hη_le16 : η ≤ 1 / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hη_le_u : η ≤ u / 2 := min_le_left _ _
      have hη_le_δ : η ≤ δ / 16 := le_trans (min_le_right _ _) (min_le_right _ _)
      have hε_le_η : ε ≤ η := by dsimp [ε]; nlinarith
      have hε_lt_u : ε < u := by linarith
      have hε_lt_half : ε < 1 / 2 := lt_trans hε_lt_u hu1
      have hmono_ε := hanti_f ⟨hε_pos, hε_lt_half⟩ ⟨hu0, hu1⟩ hε_lt_u.le
      set r : ℝ := Real.sqrt (ε - ε ^ 2)
      have hqq : 0 < ε - ε ^ 2 := by nlinarith
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hqq
      have hr_le : r ≤ η := by
        calc r ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt (by dsimp [ε]; nlinarith)
          _ = η := Real.sqrt_sq hη_pos.le
      have h2r_lt1 : 2 * r < 1 := by linarith
      have hart_ub : (Real.log (1 + 2 * r) - Real.log (1 - 2 * r)) / 2 ≤ 2 * r / (1 - 2 * r) := by
        have h1p : 0 < 1 + 2 * r := by linarith
        have h1m : 0 < 1 - 2 * r := by linarith
        rw [← Real.log_div h1p.ne' h1m.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos h1p h1m)
        have hsub : (1 + 2 * r) / (1 - 2 * r) - 1 = 4 * r / (1 - 2 * r) := by
          field_simp [h1m.ne']; ring
        have hhalf_r : (4 * r / (1 - 2 * r)) / 2 = 2 * r / (1 - 2 * r) := by ring
        linarith
      have hdg_ε : dgphi ε ≤ 2 / (1 - 2 * η) := by
        unfold dgphi
        have h1 : ((1 - 2 * ε) / r) * ((Real.log (1 + 2 * r) - Real.log (1 - 2 * r)) / 2) ≤
            ((1 - 2 * ε) / r) * (2 * r / (1 - 2 * r)) :=
          mul_le_mul_of_nonneg_left hart_ub (div_nonneg (by linarith) hr_pos.le)
        have h2 : ((1 - 2 * ε) / r) * (2 * r / (1 - 2 * r)) = 2 * (1 - 2 * ε) / (1 - 2 * r) := by
          field_simp [hr_pos.ne', show 1 - 2 * r ≠ 0 by linarith]
        have h3 : 2 * (1 - 2 * ε) / (1 - 2 * r) ≤ 2 / (1 - 2 * η) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [hε_pos, hr_le]
        exact (h1.trans_eq h2).trans h3
      have h2div : 2 / (1 - 2 * η) ≤ 2 + 8 * η := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [hη_pos, hη_le16]
      dsimp only at hmono_ε; dsimp [δ] at hη_le_δ; linarith
    let f : ℝ → ℝ := fun x => 2 * x - 2 / 3 * x ^ 2 - gphi x
    have hderiv_f : ∀ x : ℝ, 0 < x → x < 1 / 2 → HasDerivAt f (2 - 4 / 3 * x - dgphi x) x := fun x hx0 hx1 => by
      have ha : HasDerivAt (fun y => 2 * y) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
      have hb : HasDerivAt (fun y => 2 / 3 * y ^ 2) (4 / 3 * x) x := by
        have h := (hasDerivAt_pow 2 x).const_mul (2 / 3 : ℝ)
        rwa [show (2 / 3 : ℝ) * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) = 4 / 3 * x by push_cast; ring] at h
      exact (ha.sub hb).sub (hasDerivAt_gphi hx0 hx1)
    have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · exact (Continuous.continuousOn (by fun_prop)).sub
          (gphi_continuousOn.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩))
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv_f x hx.1 hx.2).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hderiv_f x hx.1 hx.2).deriv]; linarith [hdg_ub x hx.1 hx.2]
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
    have hf0 : f 0 = 0 := by dsimp [f, gphi]; simp [Real.negMulLog]
    rw [hf0] at hle; dsimp [f] at hle; linarith
  by_cases h12 : q ≤ 1 / 2
  · exact hhalf q hq0 h12
  · have h := hhalf (1 - q) (by linarith) (by linarith)
    rw [gphi_symm] at h; nlinarith

-- Modular Bernstein polynomial lemmas for E(q) ≤ 1.54 q and C(q) ≤ 3.38 q
private lemma bern_E1 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    2 * (69315 / 100000 : ℝ) * (1 - v ^ 2) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) -
      3 * (1 + v ^ 2) * (v ^ 2 * (2 + v ^ 2)) * ((2 * v) ^ 2 + 4 * (2 * v) + 1) +
      6 * v ^ 2 * ((2 * v) ^ 2 - 1) * (6 + 6 * v ^ 2 + v ^ 4) -
      (77 / 50 : ℝ) * (1 - v) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) ≤ 0 := by
  by_cases hv14 : v ≤ 1 / 4
  · have h1 : 0 ≤ 1 / 4 - v := by linarith
    have hid : 2 * (69315 / 100000 : ℝ) * (1 - v ^ 2) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) -
        3 * (1 + v ^ 2) * (v ^ 2 * (2 + v ^ 2)) * ((2 * v) ^ 2 + 4 * (2 * v) + 1) +
        6 * v ^ 2 * ((2 * v) ^ 2 - 1) * (6 + 6 * v ^ 2 + v ^ 4) -
        (77 / 50 : ℝ) * (1 - v) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) =
        -((37773312 / 625 : ℝ) * (1 / 4 - v) ^ 8 + (56623104 / 125 : ℝ) * v * (1 / 4 - v) ^ 7 +
          (875538432 / 625 : ℝ) * v ^ 2 * (1 / 4 - v) ^ 6 + (1471570944 / 625 : ℝ) * v ^ 3 * (1 / 4 - v) ^ 5 +
          (294626288 / 125 : ℝ) * v ^ 4 * (1 / 4 - v) ^ 4 + (897898112 / 625 : ℝ) * v ^ 5 * (1 / 4 - v) ^ 3 +
          (324551363 / 625 : ℝ) * v ^ 6 * (1 / 4 - v) ^ 2 + (63760204 / 625 : ℝ) * v ^ 7 * (1 / 4 - v) +
          (4276959 / 500 : ℝ) * v ^ 8) := by ring
    rw [hid]; exact neg_nonpos.mpr (by positivity)
  · have ha : 0 ≤ v - 1 / 4 := by linarith
    have hb : 0 ≤ 1 / 2 - v := by linarith
    have hid : 2 * (69315 / 100000 : ℝ) * (1 - v ^ 2) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) -
        3 * (1 + v ^ 2) * (v ^ 2 * (2 + v ^ 2)) * ((2 * v) ^ 2 + 4 * (2 * v) + 1) +
        6 * v ^ 2 * ((2 * v) ^ 2 - 1) * (6 + 6 * v ^ 2 + v ^ 4) -
        (77 / 50 : ℝ) * (1 - v) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) =
        -((4276959 / 500 : ℝ) * (1 / 2 - v) ^ 8 + (21778976 / 625 : ℝ) * (v - 1 / 4) * (1 / 2 - v) ^ 7 +
          (30682767 / 625 : ℝ) * (v - 1 / 4) ^ 2 * (1 / 2 - v) ^ 6 + (35958148 / 625 : ℝ) * (v - 1 / 4) ^ 3 * (1 / 2 - v) ^ 5 +
          (20423516 / 125 : ℝ) * (v - 1 / 4) ^ 4 * (1 / 2 - v) ^ 4 + (200448096 / 625 : ℝ) * (v - 1 / 4) ^ 5 * (1 / 2 - v) ^ 3 +
          (39055312 / 125 : ℝ) * (v - 1 / 4) ^ 6 * (1 / 2 - v) ^ 2 + (92341824 / 625 : ℝ) * (v - 1 / 4) ^ 7 * (1 / 2 - v) +
          (17099904 / 625 : ℝ) * (v - 1 / 4) ^ 8) := by ring
    rw [hid]; exact neg_nonpos.mpr (by positivity)

private lemma bern_E2 {v : ℝ} (hv0 : 1 / 2 ≤ v) (hv1 : v ≤ 1) :
    2 * (69315 / 100000 : ℝ) * (1 + v) * ((5 + v ^ 2) * (v ^ 2 + 4 * v + 1)) +
      (1 + v) * (7 + 5 * v ^ 2) * (v ^ 2 + 4 * v + 1) -
      12 * (1 + v) * v ^ 2 * (5 + v ^ 2) -
      (308 / 100 : ℝ) * ((5 + v ^ 2) * (v ^ 2 + 4 * v + 1)) ≤ 0 := by
  have ha : 0 ≤ v - 1 / 2 := by linarith
  have hb : 0 ≤ 1 - v := by linarith
  have hid : 2 * (69315 / 100000 : ℝ) * (1 + v) * ((5 + v ^ 2) * (v ^ 2 + 4 * v + 1)) +
      (1 + v) * (7 + 5 * v ^ 2) * (v ^ 2 + 4 * v + 1) -
      12 * (1 + v) * v ^ 2 * (5 + v ^ 2) -
      (308 / 100 : ℝ) * ((5 + v ^ 2) * (v ^ 2 + 4 * v + 1)) =
      -((153003 / 10000 : ℝ) * (1 - v) ^ 5 + (493253 / 2500 : ℝ) * (v - 1 / 2) * (1 - v) ^ 4 +
        (516934 / 625 : ℝ) * (v - 1 / 2) ^ 2 * (1 - v) ^ 3 + (184704 / 125 : ℝ) * (v - 1 / 2) ^ 3 * (1 - v) ^ 2 +
        (738156 / 625 : ℝ) * (v - 1 / 2) ^ 4 * (1 - v) + (221328 / 625 : ℝ) * (v - 1 / 2) ^ 5) := by ring
  rw [hid]; exact neg_nonpos.mpr (by positivity)

private lemma bern_C1 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 8) :
    ((4 * (69315 / 100000 : ℝ) - 338 / 100) + 2 * s - 4 * s ^ 2) *
      ((3 - s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4)) +
      (1 - s ^ 2) * (6 - 5 * s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4) +
      6 * (1 - 2 * s ^ 2) ^ 2 * (s ^ 2 - 1) * (3 - s ^ 2) ≤ 0 := by
  by_cases hs14 : s ≤ 1 / 4
  · have hb : 0 ≤ 1 / 4 - s := by linarith
    have hid : ((4 * (69315 / 100000 : ℝ) - 338 / 100) + 2 * s - 4 * s ^ 2) *
        ((3 - s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4)) +
        (1 - s ^ 2) * (6 - 5 * s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4) +
        6 * (1 - 2 * s ^ 2) ^ 2 * (s ^ 2 - 1) * (3 - s ^ 2) =
        -((223911936 / 625 : ℝ) * (1 / 4 - s) ^ 8 + (1606975488 / 625 : ℝ) * s * (1 / 4 - s) ^ 7 +
          (4969680384 / 625 : ℝ) * s ^ 2 * (1 / 4 - s) ^ 6 + (8637545472 / 625 : ℝ) * s ^ 3 * (1 / 4 - s) ^ 5 +
          (9213514368 / 625 : ℝ) * s ^ 4 * (1 / 4 - s) ^ 4 + (6166176768 / 625 : ℝ) * s ^ 5 * (1 / 4 - s) ^ 3 +
          (2524431948 / 625 : ℝ) * s ^ 6 * (1 / 4 - s) ^ 2 + (115444616 / 125 : ℝ) * s ^ 7 * (1 / 4 - s) +
          (56385922 / 625 : ℝ) * s ^ 8) := by ring
    rw [hid]; exact neg_nonpos.mpr (by positivity)
  · have ha : 0 ≤ s - 1 / 4 := by linarith
    have hb : 0 ≤ 3 / 8 - s := by linarith
    have hid : ((4 * (69315 / 100000 : ℝ) - 338 / 100) + 2 * s - 4 * s ^ 2) *
        ((3 - s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4)) +
        (1 - s ^ 2) * (6 - 5 * s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4) +
        6 * (1 - 2 * s ^ 2) ^ 2 * (s ^ 2 - 1) * (3 - s ^ 2) =
        -((14434796032 / 625 : ℝ) * (3 / 8 - s) ^ 8 + (99332998144 / 625 : ℝ) * (s - 1 / 4) * (3 / 8 - s) ^ 7 +
          (295167975168 / 625 : ℝ) * (s - 1 / 4) ^ 2 * (3 / 8 - s) ^ 6 + (98777281536 / 125 : ℝ) * (s - 1 / 4) ^ 3 * (3 / 8 - s) ^ 5 +
          (508024687488 / 625 : ℝ) * (s - 1 / 4) ^ 4 * (3 / 8 - s) ^ 4 + (65654663232 / 125 : ℝ) * (s - 1 / 4) ^ 5 * (3 / 8 - s) ^ 3 +
          (129834796368 / 625 : ℝ) * (s - 1 / 4) ^ 6 * (3 / 8 - s) ^ 2 + (28671668064 / 625 : ℝ) * (s - 1 / 4) ^ 7 * (3 / 8 - s) +
          (2702138742 / 625 : ℝ) * (s - 1 / 4) ^ 8) := by ring
    rw [hid]; exact neg_nonpos.mpr (by positivity)

private lemma bern_Cmid1 {t : ℝ} (ht0 : 1 / 8 ≤ t) (ht1 : t ≤ 3 / 16) :
    ((4 * (69315 / 100000 : ℝ) - 338 / 100) + 2 * (69315 / 100000) * t) *
      ((3 - t) * (3 - 6 * t + 2 * t ^ 2) * (1 + 32 * t + 64 * t ^ 2)) +
      6 * t * (1 - 64 * t ^ 2) * ((3 - t) * (3 - 6 * t + 2 * t ^ 2)) +
      (1 - t) * (6 - 5 * t) * ((3 - 6 * t + 2 * t ^ 2) * (1 + 32 * t + 64 * t ^ 2)) +
      6 * (1 - 2 * t) ^ 2 * (t - 1) * ((3 - t) * (1 + 32 * t + 64 * t ^ 2)) ≤ 0 := by
  have ha : 0 ≤ t - 1 / 8 := by linarith
  have hb : 0 ≤ 3 / 16 - t := by linarith
  have hid : ((4 * (69315 / 100000 : ℝ) - 338 / 100) + 2 * (69315 / 100000) * t) *
      ((3 - t) * (3 - 6 * t + 2 * t ^ 2) * (1 + 32 * t + 64 * t ^ 2)) +
      6 * t * (1 - 64 * t ^ 2) * ((3 - t) * (3 - 6 * t + 2 * t ^ 2)) +
      (1 - t) * (6 - 5 * t) * ((3 - 6 * t + 2 * t ^ 2) * (1 + 32 * t + 64 * t ^ 2)) +
      6 * (1 - 2 * t) ^ 2 * (t - 1) * ((3 - t) * (1 + 32 * t + 64 * t ^ 2)) =
      -((38277092352 / 625 : ℝ) * (3 / 16 - t) ^ 6 + (39019258368 / 125 : ℝ) * (t - 1 / 8) * (3 / 16 - t) ^ 5 +
        (80279158144 / 125 : ℝ) * (t - 1 / 8) ^ 2 * (3 / 16 - t) ^ 4 + (85074356736 / 125 : ℝ) * (t - 1 / 8) ^ 3 * (3 / 16 - t) ^ 3 +
        (244000620672 / 625 : ℝ) * (t - 1 / 8) ^ 4 * (3 / 16 - t) ^ 2 + (14329788384 / 125 : ℝ) * (t - 1 / 8) ^ 5 * (3 / 16 - t) +
        (337748184 / 25 : ℝ) * (t - 1 / 8) ^ 6) := by ring
  rw [hid]; exact neg_nonpos.mpr (by positivity)

private lemma bern_Cmid2 {t : ℝ} (ht0 : 3 / 16 ≤ t) (ht1 : t ≤ 1 / 4) :
    (4 * (6931472 / 10000000 : ℝ) - 338 / 100) *
      ((3 - t) * (3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t))) +
      (1 - 4 * t) * (1 + 20 * t) * ((3 - t) * (3 - 6 * t + 2 * t ^ 2)) +
      (1 - t) * (6 - 5 * t) * ((3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t))) +
      6 * (1 - 2 * t) ^ 2 * (t - 1) * ((3 - t) * (8 * (1 + 2 * t))) ≤ 0 := by
  by_cases ht732 : t ≤ 7 / 32
  · have ha : 0 ≤ t - 3 / 16 := by linarith
    have hb : 0 ≤ 7 / 32 - t := by linarith
    have hid : (4 * (6931472 / 10000000 : ℝ) - 338 / 100) *
        ((3 - t) * (3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t))) +
        (1 - 4 * t) * (1 + 20 * t) * ((3 - t) * (3 - 6 * t + 2 * t ^ 2)) +
        (1 - t) * (6 - 5 * t) * ((3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t))) +
        6 * (1 - 2 * t) ^ 2 * (t - 1) * ((3 - t) * (8 * (1 + 2 * t))) =
        -((500823668736 / 15625 : ℝ) * (7 / 32 - t) ^ 5 + (9073480915968 / 78125 : ℝ) * (t - 3 / 16) * (7 / 32 - t) ^ 4 +
          (12658113014784 / 78125 : ℝ) * (t - 3 / 16) ^ 2 * (7 / 32 - t) ^ 3 + (8495343105536 / 78125 : ℝ) * (t - 3 / 16) ^ 3 * (7 / 32 - t) ^ 2 +
          (2789820519296 / 78125 : ℝ) * (t - 3 / 16) ^ 4 * (7 / 32 - t) + (383232856256 / 78125 : ℝ) * (t - 3 / 16) ^ 5) := by ring
    rw [hid]; exact neg_nonpos.mpr (by positivity)
  · have ha : 0 ≤ t - 7 / 32 := by linarith
    have hb : 0 ≤ 1 / 4 - t := by linarith
    have hid : (4 * (6931472 / 10000000 : ℝ) - 338 / 100) *
        ((3 - t) * (3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t))) +
        (1 - 4 * t) * (1 + 20 * t) * ((3 - t) * (3 - 6 * t + 2 * t ^ 2)) +
        (1 - t) * (6 - 5 * t) * ((3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t))) +
        6 * (1 - 2 * t) ^ 2 * (t - 1) * ((3 - t) * (8 * (1 + 2 * t))) =
        -((383232856256 / 78125 : ℝ) * (1 / 4 - t) ^ 5 + (1042508043264 / 78125 : ℝ) * (t - 7 / 32) * (1 / 4 - t) ^ 4 +
          (1506093201408 / 78125 : ℝ) * (t - 7 / 32) ^ 2 * (1 / 4 - t) ^ 3 + (2016881655808 / 78125 : ℝ) * (t - 7 / 32) ^ 3 * (1 / 4 - t) ^ 2 +
          (1769518006272 / 78125 : ℝ) * (t - 7 / 32) ^ 4 * (1 / 4 - t) + (599459364864 / 78125 : ℝ) * (t - 7 / 32) ^ 5) := by ring
    rw [hid]; exact neg_nonpos.mpr (by positivity)

private lemma bern_C2 {t : ℝ} (ht0 : 1 / 4 ≤ t) (ht1 : t ≤ 1 / 2) :
    ((4 * (69315 / 100000 : ℝ) - 338 / 100) * t +
      (1 - 2 * t) ^ 2 * (1 - 69314 / 100000 - 4 * t)) *
      ((3 - t) * (1 + 16 * t + 16 * t ^ 2)) -
      6 * t ^ 2 * (16 * t ^ 2 - 1) * (3 - t) +
      t * (1 - t) * (6 - 5 * t) * (1 + 16 * t + 16 * t ^ 2) ≤ 0 := by
  have ha : 0 ≤ t - 1 / 4 := by linarith
  have hb : 0 ≤ 1 / 2 - t := by linarith
  have hid : ((4 * (69315 / 100000 : ℝ) - 338 / 100) * t +
      (1 - 2 * t) ^ 2 * (1 - 69314 / 100000 - 4 * t)) *
      ((3 - t) * (1 + 16 * t + 16 * t ^ 2)) -
      6 * t ^ 2 * (16 * t ^ 2 - 1) * (3 - t) +
      t * (1 - t) * (6 - 5 * t) * (1 + 16 * t + 16 * t ^ 2) =
      -((268512 / 3125 : ℝ) * (1 / 2 - t) ^ 6 + (6112128 / 3125 : ℝ) * (t - 1 / 4) * (1 / 2 - t) ^ 5 +
        (32746672 / 3125 : ℝ) * (t - 1 / 4) ^ 2 * (1 / 2 - t) ^ 4 + (136150416 / 3125 : ℝ) * (t - 1 / 4) ^ 3 * (1 / 2 - t) ^ 3 +
        (63972096 / 625 : ℝ) * (t - 1 / 4) ^ 4 * (1 / 2 - t) ^ 2 + (67230464 / 625 : ℝ) * (t - 1 / 4) ^ 5 * (1 / 2 - t) +
        (4989568 / 125 : ℝ) * (t - 1 / 4) ^ 6) := by ring
  rw [hid]; exact neg_nonpos.mpr (by positivity)

private lemma E1_le_154 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    h2 (2 * q - 2 * q ^ 2) - h2 (4 * q - 4 * q ^ 2) / 2 ≤ 1.54 * q := by
  have hsym : ∀ t : ℝ, h2 (2 * (1 - t) - 2 * (1 - t) ^ 2) - h2 (4 * (1 - t) - 4 * (1 - t) ^ 2) / 2 =
      h2 (2 * t - 2 * t ^ 2) - h2 (4 * t - 4 * t ^ 2) / 2 := fun t => by
    have h1 : 2 * (1 - t) - 2 * (1 - t) ^ 2 = 2 * t - 2 * t ^ 2 := by ring
    have h2' : 4 * (1 - t) - 4 * (1 - t) ^ 2 = 4 * t - 4 * t ^ 2 := by ring
    rw [h1, h2']
  have hhalf : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      h2 (2 * t - 2 * t ^ 2) - h2 (4 * t - 4 * t ^ 2) / 2 ≤ 1.54 * t := fun t ht0 ht1 => by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · unfold h2; simp [Real.negMulLog]
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · unfold h2; simp only [Real.negMulLog]
      have h1 : 2 * (1 / 2 : ℝ) - 2 * (1 / 2) ^ 2 = 1 / 2 := by norm_num
      have h2' : 4 * (1 / 2 : ℝ) - 4 * (1 / 2) ^ 2 = 1 := by norm_num
      rw [h1, h2']; simp only [sub_self, mul_zero, Real.log_one]
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_div, Real.log_inv]; linarith
    set v : ℝ := 1 - 2 * t
    have hv0 : 0 < v := by dsimp [v]; linarith
    have hv1 : v < 1 := by dsimp [v]; linarith
    have ht_v : t = (1 - v) / 2 := by dsimp [v]; ring
    have hE_eq : h2 (2 * t - 2 * t ^ 2) - h2 (4 * t - 4 * t ^ 2) / 2 =
        Real.log 2 - ((1 + v ^ 2) / 2) * Real.log (1 + v ^ 2) + v ^ 2 * Real.log v := by
      have ha : 2 * t - 2 * t ^ 2 = (1 - v ^ 2) / 2 := by dsimp [v]; ring
      have hb : 1 - (1 - v ^ 2) / 2 = (1 + v ^ 2) / 2 := by ring
      have hc : 4 * t - 4 * t ^ 2 = 1 - v ^ 2 := by dsimp [v]; ring
      have hd : 1 - (1 - v ^ 2) = v ^ 2 := by ring
      unfold h2; rw [ha, hb, hc, hd]; simp only [Real.negMulLog]
      have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith
      have h1pv2 : 0 < 1 + v ^ 2 := by nlinarith
      rw [Real.log_div h1mv2.ne' (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div h1pv2.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_pow]
      push_cast; ring
    rw [hE_eq, ht_v]
    have hL2 : Real.log 2 ≤ 69315 / 100000 := by linarith [Real.log_two_lt_d9]
    by_cases hv12 : v ≤ 1 / 2
    · have hlb := log_one_add_ge_pade22 (sq_nonneg v)
      have hub := log_le_pade22_unit (by linarith : 0 < 2 * v) (by linarith : 2 * v ≤ 1)
      have hlogv : Real.log v = Real.log (2 * v) - Real.log 2 := by
        rw [Real.log_mul (by norm_num) hv0.ne']; ring
      rw [hlogv]
      have hstep : Real.log 2 - (1 + v ^ 2) / 2 * Real.log (1 + v ^ 2) + v ^ 2 * (Real.log (2 * v) - Real.log 2) ≤
          (1 - v ^ 2) * (69315 / 100000) - (1 + v ^ 2) / 2 * (3 * v ^ 2 * (2 + v ^ 2) / (6 + 6 * v ^ 2 + v ^ 4)) +
            v ^ 2 * (3 * ((2 * v) ^ 2 - 1) / ((2 * v) ^ 2 + 4 * (2 * v) + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hL2 (by nlinarith : 0 ≤ 1 - v ^ 2)
        have h2' := mul_le_mul_of_nonneg_left hlb (by positivity : 0 ≤ (1 + v ^ 2) / 2)
        have h3 := mul_le_mul_of_nonneg_left hub (sq_nonneg v)
        have hrewL : Real.log 2 + v ^ 2 * (Real.log (2 * v) - Real.log 2) =
            (1 - v ^ 2) * Real.log 2 + v ^ 2 * Real.log (2 * v) := by ring
        have hv4 : (v ^ 2) ^ 2 = v ^ 4 := by ring
        rw [hv4] at h2'
        linarith [h1, h2', h3, hrewL]
      refine hstep.trans ?_
      have hd1 : 0 < 6 + 6 * v ^ 2 + v ^ 4 := by positivity
      have hd2 : 0 < (2 * v) ^ 2 + 4 * (2 * v) + 1 := by positivity
      have hden : 0 < 2 * (6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1) := by positivity
      have hnum := bern_E1 hv0.le hv12
      have hmul : ((1 - v ^ 2) * (69315 / 100000 : ℝ) -
          (1 + v ^ 2) / 2 * (3 * v ^ 2 * (2 + v ^ 2) / (6 + 6 * v ^ 2 + v ^ 4)) +
          v ^ 2 * (3 * ((2 * v) ^ 2 - 1) / ((2 * v) ^ 2 + 4 * (2 * v) + 1)) - 1.54 * ((1 - v) / 2)) *
          (2 * (6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) ≤ 0 := by
        rw [show ((1 - v ^ 2) * (69315 / 100000 : ℝ) -
          (1 + v ^ 2) / 2 * (3 * v ^ 2 * (2 + v ^ 2) / (6 + 6 * v ^ 2 + v ^ 4)) +
          v ^ 2 * (3 * ((2 * v) ^ 2 - 1) / ((2 * v) ^ 2 + 4 * (2 * v) + 1)) - 1.54 * ((1 - v) / 2)) *
          (2 * (6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) =
          2 * (69315 / 100000 : ℝ) * (1 - v ^ 2) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) -
          3 * (1 + v ^ 2) * (v ^ 2 * (2 + v ^ 2)) * ((2 * v) ^ 2 + 4 * (2 * v) + 1) +
          6 * v ^ 2 * ((2 * v) ^ 2 - 1) * (6 + 6 * v ^ 2 + v ^ 4) -
          (77 / 50 : ℝ) * (1 - v) * ((6 + 6 * v ^ 2 + v ^ 4) * ((2 * v) ^ 2 + 4 * (2 * v) + 1)) by
            field_simp [hd1.ne', hd2.ne']; ring]; exact hnum
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul hden)
    · have hv_ge : 1 / 2 ≤ v := by linarith
      set u : ℝ := (1 - v ^ 2) / (1 + v ^ 2)
      have hu0 : 0 ≤ u := div_nonneg (by nlinarith) (by positivity)
      have h1pu : 1 + u = 2 / (1 + v ^ 2) := by
        dsimp [u]; field_simp [show (1 + v ^ 2 : ℝ) ≠ 0 by positivity]; ring
      have hlog1v : -Real.log (1 + v ^ 2) = Real.log (1 + u) - Real.log 2 := by
        rw [h1pu, Real.log_div (by norm_num) (by positivity)]; ring
      have hub1 := log_one_add_le_pade21 hu0
      have hub2 := log_le_pade22_unit hv0 hv1.le
      have hrew : Real.log 2 - (1 + v ^ 2) / 2 * Real.log (1 + v ^ 2) + v ^ 2 * Real.log v =
          (1 - v ^ 2) / 2 * Real.log 2 + (1 + v ^ 2) / 2 * Real.log (1 + u) + v ^ 2 * Real.log v := by
        have : -(1 + v ^ 2) / 2 * Real.log (1 + v ^ 2) =
            (1 + v ^ 2) / 2 * (Real.log (1 + u) - Real.log 2) := by
          rw [← hlog1v]; ring
        linarith
      rw [hrew]
      have hu_simp : (1 + v ^ 2) / 2 * (u * (6 + u) / (6 + 4 * u)) =
          (1 - v ^ 2) * (7 + 5 * v ^ 2) / (4 * (5 + v ^ 2)) := by
        dsimp [u]
        have h1 : (1 + v ^ 2 : ℝ) ≠ 0 := by positivity
        have h2' : (5 + v ^ 2 : ℝ) ≠ 0 := by positivity
        have h3 : 6 + 4 * ((1 - v ^ 2) / (1 + v ^ 2)) = (10 + 2 * v ^ 2) / (1 + v ^ 2) := by
          field_simp [h1]; ring
        have h4 : (10 + 2 * v ^ 2 : ℝ) ≠ 0 := by positivity
        rw [h3]; field_simp [h1, h2', h4]; ring
      have hstep : (1 - v ^ 2) / 2 * Real.log 2 + (1 + v ^ 2) / 2 * Real.log (1 + u) + v ^ 2 * Real.log v ≤
          (1 - v ^ 2) / 2 * (69315 / 100000) + (1 - v ^ 2) * (7 + 5 * v ^ 2) / (4 * (5 + v ^ 2)) +
            v ^ 2 * (3 * (v ^ 2 - 1) / (v ^ 2 + 4 * v + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hL2 (by nlinarith : 0 ≤ (1 - v ^ 2) / 2)
        have h2' := mul_le_mul_of_nonneg_left hub1 (by positivity : 0 ≤ (1 + v ^ 2) / 2)
        have h3 := mul_le_mul_of_nonneg_left hub2 (sq_nonneg v)
        linarith [hu_simp]
      refine hstep.trans ?_
      have hd1 : 0 < 5 + v ^ 2 := by positivity
      have hd2 : 0 < v ^ 2 + 4 * v + 1 := by positivity
      have hden : 0 < 4 * (5 + v ^ 2) * (v ^ 2 + 4 * v + 1) := by positivity
      have hnum := bern_E2 hv_ge hv1.le
      have hmul : ((1 - v ^ 2) / 2 * (69315 / 100000 : ℝ) +
          (1 - v ^ 2) * (7 + 5 * v ^ 2) / (4 * (5 + v ^ 2)) +
          v ^ 2 * (3 * (v ^ 2 - 1) / (v ^ 2 + 4 * v + 1)) - 1.54 * ((1 - v) / 2)) *
          (4 * (5 + v ^ 2) * (v ^ 2 + 4 * v + 1)) =
          (1 - v) * (2 * (69315 / 100000 : ℝ) * (1 + v) * ((5 + v ^ 2) * (v ^ 2 + 4 * v + 1)) +
            (1 + v) * (7 + 5 * v ^ 2) * (v ^ 2 + 4 * v + 1) -
            12 * (1 + v) * v ^ 2 * (5 + v ^ 2) -
            (308 / 100 : ℝ) * ((5 + v ^ 2) * (v ^ 2 + 4 * v + 1))) := by
        field_simp [hd1.ne', hd2.ne']; ring
      have hprod : ((1 - v ^ 2) / 2 * (69315 / 100000 : ℝ) +
          (1 - v ^ 2) * (7 + 5 * v ^ 2) / (4 * (5 + v ^ 2)) +
          v ^ 2 * (3 * (v ^ 2 - 1) / (v ^ 2 + 4 * v + 1)) - 1.54 * ((1 - v) / 2)) *
          (4 * (5 + v ^ 2) * (v ^ 2 + 4 * v + 1)) ≤ 0 := by
        rw [hmul]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hnum
      nlinarith
  by_cases h12 : q ≤ 1 / 2
  · exact hhalf q hq0 h12
  · have h := hhalf (1 - q) (by linarith) (by linarith)
    rw [hsym] at h; linarith

private lemma C1_case1 {t : ℝ} (ht_pos : 0 < t) (ht18 : t ≤ 1 / 8)
    (h1mt_term : -2 * (1 - t) ^ 2 * Real.log (1 - t) ≤ t * ((1 - t) * (6 - 5 * t) / (3 - t)))
    (hlog1m2t : Real.log (1 - 2 * t) ≤ 6 * t * (t - 1) / (3 - 6 * t + 2 * t ^ 2)) :
    4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
      2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤ 3.38 * t := by
  have hL2 : Real.log 2 ≤ 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  set s : ℝ := Real.sqrt t
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht_pos
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hs_le : s ≤ 3 / 8 := by
    have : s ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by rw [hs2]; linarith
    nlinarith
  have hmlogt : -Real.log t ≤ 2 * (69315 / 100000) + 1 / s - 2 := by
    have h1 : Real.log t = 2 * Real.log s := by rw [← hs2, Real.log_pow]; push_cast; ring
    have h2' : Real.log (2 * s) = Real.log 2 + Real.log s := Real.log_mul (by norm_num) hs0.ne'
    have h3 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 2 * s)
    have hinv : (2 * s)⁻¹ = (1 / s) / 2 := by rw [one_div]; ring
    rw [h1]; linarith
  have hstep : 4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
        2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤
      t * ((4 * (69315 / 100000) + 2 * s - 4 * s ^ 2) +
        (1 - s ^ 2) * (6 - 5 * s ^ 2) / (3 - s ^ 2) +
        6 * (1 - 2 * s ^ 2) ^ 2 * (s ^ 2 - 1) / (3 - 6 * s ^ 2 + 2 * s ^ 4)) := by
    have h1 := mul_le_mul_of_nonneg_left hL2 (by nlinarith : 0 ≤ 4 * t * (1 - t))
    have h2' := mul_le_mul_of_nonneg_left hmlogt (by positivity : 0 ≤ 2 * t ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hlog1m2t (sq_nonneg (1 - 2 * t))
    have h4 : 2 * t ^ 2 * (1 / s) = 2 * t * s := by rw [← hs2]; field_simp [hs0.ne']
    have h5 : 4 * t * (1 - t) * (69315 / 100000 : ℝ) +
        2 * t ^ 2 * (2 * (69315 / 100000) + 1 / s - 2) =
        t * (4 * (69315 / 100000) + 2 * s - 4 * s ^ 2) := by
      have : 2 * t ^ 2 * (2 * (69315 / 100000 : ℝ) + 1 / s - 2) =
          2 * t ^ 2 * (2 * (69315 / 100000) - 2) + 2 * t * s := by linarith [h4]
      rw [this, ← hs2]; ring
    have h6 : (1 - t) * (6 - 5 * t) / (3 - t) = (1 - s ^ 2) * (6 - 5 * s ^ 2) / (3 - s ^ 2) := by
      rw [hs2]
    have h7 : (1 - 2 * t) ^ 2 * (6 * t * (t - 1) / (3 - 6 * t + 2 * t ^ 2)) =
        t * (6 * (1 - 2 * s ^ 2) ^ 2 * (s ^ 2 - 1) / (3 - 6 * s ^ 2 + 2 * s ^ 4)) := by
      rw [← hs2]; ring
    rw [h6] at h1mt_term; linarith
  have hbd : (4 * (69315 / 100000 : ℝ) + 2 * s - 4 * s ^ 2) +
      (1 - s ^ 2) * (6 - 5 * s ^ 2) / (3 - s ^ 2) +
      6 * (1 - 2 * s ^ 2) ^ 2 * (s ^ 2 - 1) / (3 - 6 * s ^ 2 + 2 * s ^ 4) ≤ 338 / 100 := by
    have hd1 : 0 < 3 - s ^ 2 := by rw [hs2]; linarith
    have hd2 : 0 < 3 - 6 * s ^ 2 + 2 * s ^ 4 := by
      have : 3 - 6 * s ^ 2 + 2 * s ^ 4 = 3 - 6 * t + 2 * t ^ 2 := by rw [← hs2]; ring
      rw [this]; have ht2 : 0 ≤ 2 * t ^ 2 := by positivity
      linarith
    have hden : 0 < (3 - s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4) := mul_pos hd1 hd2
    have hnum := bern_C1 hs0.le hs_le
    have hclr : ∀ (a b c d1 d2 : ℝ), d1 ≠ 0 → d2 ≠ 0 →
        (a + b / d1 + c / d2 - 338 / 100) * (d1 * d2) =
        (a - 338 / 100) * (d1 * d2) + b * d2 + c * d1 := fun a b c d1 d2 h1 h2 => by
      field_simp [h1, h2]; ring
    have hprod : ((4 * (69315 / 100000 : ℝ) + 2 * s - 4 * s ^ 2) +
        (1 - s ^ 2) * (6 - 5 * s ^ 2) / (3 - s ^ 2) +
        6 * (1 - 2 * s ^ 2) ^ 2 * (s ^ 2 - 1) / (3 - 6 * s ^ 2 + 2 * s ^ 4) - 338 / 100) *
        ((3 - s ^ 2) * (3 - 6 * s ^ 2 + 2 * s ^ 4)) ≤ 0 := by
      rw [hclr _ _ _ _ _ hd1.ne' hd2.ne']
      have hlin : (4 * (69315 / 100000 : ℝ) + 2 * s - 4 * s ^ 2 - 338 / 100) =
          (4 * (69315 / 100000 : ℝ) - 338 / 100) + 2 * s - 4 * s ^ 2 := by ring
      rw [hlin]; exact hnum
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hprod hden)
  exact hstep.trans ((mul_le_mul_of_nonneg_left hbd ht_pos.le).trans_eq (by ring))

private lemma C1_case2 {t : ℝ} (ht18 : 1 / 8 ≤ t) (ht316 : t ≤ 3 / 16)
    (h1mt_term : -2 * (1 - t) ^ 2 * Real.log (1 - t) ≤ t * ((1 - t) * (6 - 5 * t) / (3 - t)))
    (hlog1m2t : Real.log (1 - 2 * t) ≤ 6 * t * (t - 1) / (3 - 6 * t + 2 * t ^ 2)) :
    4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
      2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤ 3.38 * t := by
  have ht_pos : 0 < t := by linarith
  have hL2 : Real.log 2 ≤ 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have hlb8 := log_one_add_ge_pade22 (by linarith : 0 ≤ 8 * t - 1)
  have hlog8t : Real.log t = Real.log (1 + (8 * t - 1)) - 3 * Real.log 2 := by
    have : 1 + (8 * t - 1) = 2 ^ 3 * t := by ring
    rw [this, Real.log_mul (by norm_num) ht_pos.ne', Real.log_pow]; push_cast; ring
  have h8eq : 3 * (8 * t - 1) * (2 + (8 * t - 1)) / (6 + 6 * (8 * t - 1) + (8 * t - 1) ^ 2) =
      3 * (64 * t ^ 2 - 1) / (1 + 32 * t + 64 * t ^ 2) := by
    congr 1 <;> ring
  have hmlogt : -Real.log t ≤ 3 * (69315 / 100000) - 3 * (64 * t ^ 2 - 1) / (1 + 32 * t + 64 * t ^ 2) := by
    rw [hlog8t]; linarith [hL2, hlb8, h8eq]
  have hstep : 4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
        2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤
      t * ((4 * (69315 / 100000) + 2 * (69315 / 100000) * t) +
        6 * t * (1 - 64 * t ^ 2) / (1 + 32 * t + 64 * t ^ 2) +
        (1 - t) * (6 - 5 * t) / (3 - t) +
        6 * (1 - 2 * t) ^ 2 * (t - 1) / (3 - 6 * t + 2 * t ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hL2 (by nlinarith : 0 ≤ 4 * t * (1 - t))
    have h2' := mul_le_mul_of_nonneg_left hmlogt (by positivity : 0 ≤ 2 * t ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hlog1m2t (sq_nonneg (1 - 2 * t))
    have hadd := add_le_add (add_le_add (add_le_add h1 h2') h1mt_term) h3
    refine le_trans (le_of_eq (by ring)) (hadd.trans (le_of_eq (by ring)))
  have hbd : (4 * (69315 / 100000 : ℝ) + 2 * (69315 / 100000) * t) +
      6 * t * (1 - 64 * t ^ 2) / (1 + 32 * t + 64 * t ^ 2) +
      (1 - t) * (6 - 5 * t) / (3 - t) +
      6 * (1 - 2 * t) ^ 2 * (t - 1) / (3 - 6 * t + 2 * t ^ 2) ≤ 338 / 100 := by
    have hd1 : 0 < 3 - t := by linarith
    have hd2 : 0 < 3 - 6 * t + 2 * t ^ 2 := by
      have ht2 : 0 ≤ 2 * t ^ 2 := by positivity
      linarith
    have hd3 : 0 < 1 + 32 * t + 64 * t ^ 2 := by positivity
    have hden : 0 < (3 - t) * (3 - 6 * t + 2 * t ^ 2) * (1 + 32 * t + 64 * t ^ 2) := by positivity
    have hnum := bern_Cmid1 ht18 ht316
    have hclr3 : ∀ (a b c e d1 d2 d3 : ℝ), d1 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
        (a + b / d3 + c / d1 + e / d2 - 338 / 100) * (d1 * d2 * d3) =
        (a - 338 / 100) * (d1 * d2 * d3) + b * (d1 * d2) + c * (d2 * d3) + e * (d1 * d3) :=
      fun a b c e d1 d2 d3 h1 h2 h3 => by field_simp [h1, h2, h3]; ring
    have hmul : ((4 * (69315 / 100000 : ℝ) + 2 * (69315 / 100000) * t) +
        6 * t * (1 - 64 * t ^ 2) / (1 + 32 * t + 64 * t ^ 2) +
        (1 - t) * (6 - 5 * t) / (3 - t) +
        6 * (1 - 2 * t) ^ 2 * (t - 1) / (3 - 6 * t + 2 * t ^ 2) - 338 / 100) *
        ((3 - t) * (3 - 6 * t + 2 * t ^ 2) * (1 + 32 * t + 64 * t ^ 2)) ≤ 0 := by
      rw [hclr3 _ _ _ _ _ _ _ hd1.ne' hd2.ne' hd3.ne']
      have hlin : (4 * (69315 / 100000 : ℝ) + 2 * (69315 / 100000) * t - 338 / 100) =
          (4 * (69315 / 100000 : ℝ) - 338 / 100) + 2 * (69315 / 100000) * t := by ring
      rw [hlin]; exact hnum
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul hden)
  exact hstep.trans ((mul_le_mul_of_nonneg_left hbd ht_pos.le).trans_eq (by ring))

private lemma C1_case3 {t : ℝ} (ht316 : 3 / 16 ≤ t) (ht14 : t ≤ 1 / 4)
    (h1mt_term : -2 * (1 - t) ^ 2 * Real.log (1 - t) ≤ t * ((1 - t) * (6 - 5 * t) / (3 - t)))
    (hlog1m2t : Real.log (1 - 2 * t) ≤ 6 * t * (t - 1) / (3 - 6 * t + 2 * t ^ 2)) :
    4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
      2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤ 3.38 * t := by
  have ht_pos : 0 < t := by linarith
  have hL2t : Real.log 2 ≤ 6931472 / 10000000 := by linarith [Real.log_two_lt_d9]
  have hx0 : 0 ≤ (1 - 4 * t) / (4 * t) := div_nonneg (by linarith) (by positivity)
  have hub4 := log_one_add_le_pade21 hx0
  have h1x : 1 + (1 - 4 * t) / (4 * t) = (4 * t)⁻¹ := by field_simp [ht_pos.ne']; ring
  rw [h1x, Real.log_inv] at hub4
  have hlog4t : -Real.log t = 2 * Real.log 2 + (-Real.log (4 * t)) := by
    rw [Real.log_mul (by norm_num) ht_pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hx_eq : (1 - 4 * t) / (4 * t) * (6 + (1 - 4 * t) / (4 * t)) / (6 + 4 * ((1 - 4 * t) / (4 * t))) =
      (1 - 4 * t) * (1 + 20 * t) / (16 * t * (1 + 2 * t)) := by
    have h12 : (1 + 2 * t : ℝ) ≠ 0 := by positivity
    have hd : 6 + 4 * ((1 - 4 * t) / (4 * t)) = (1 + 2 * t) / t := by field_simp [ht_pos.ne']; ring
    rw [hd]; field_simp [ht_pos.ne', h12]; ring
  have hmlogt : -Real.log t ≤ 2 * (6931472 / 10000000) +
      (1 - 4 * t) * (1 + 20 * t) / (16 * t * (1 + 2 * t)) := by
    rw [hlog4t]; linarith [hL2t, hub4, hx_eq]
  have hstep : 4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
        2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤
      t * (4 * (6931472 / 10000000) +
        (1 - 4 * t) * (1 + 20 * t) / (8 * (1 + 2 * t)) +
        (1 - t) * (6 - 5 * t) / (3 - t) +
        6 * (1 - 2 * t) ^ 2 * (t - 1) / (3 - 6 * t + 2 * t ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hL2t (by nlinarith : 0 ≤ 4 * t * (1 - t))
    have h2' := mul_le_mul_of_nonneg_left hmlogt (by positivity : 0 ≤ 2 * t ^ 2)
    have h3 := mul_le_mul_of_nonneg_left hlog1m2t (sq_nonneg (1 - 2 * t))
    have h4 : 2 * t ^ 2 * ((1 - 4 * t) * (1 + 20 * t) / (16 * t * (1 + 2 * t))) =
        t * ((1 - 4 * t) * (1 + 20 * t) / (8 * (1 + 2 * t))) := by
      field_simp [ht_pos.ne', show (1 + 2 * t : ℝ) ≠ 0 by positivity]; ring
    have hadd := add_le_add (add_le_add (add_le_add h1 h2') h1mt_term) h3
    refine le_trans (le_of_eq (by ring)) (hadd.trans (le_of_eq ?_))
    rw [mul_add, h4]; ring
  have hbd : 4 * (6931472 / 10000000 : ℝ) +
      (1 - 4 * t) * (1 + 20 * t) / (8 * (1 + 2 * t)) +
      (1 - t) * (6 - 5 * t) / (3 - t) +
      6 * (1 - 2 * t) ^ 2 * (t - 1) / (3 - 6 * t + 2 * t ^ 2) ≤ 338 / 100 := by
    have hd1 : 0 < 3 - t := by linarith
    have hd2 : 0 < 3 - 6 * t + 2 * t ^ 2 := by
      have ht2 : 0 ≤ 2 * t ^ 2 := by positivity
      linarith
    have hd3 : 0 < 8 * (1 + 2 * t) := by positivity
    have hden : 0 < (3 - t) * (3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t)) := by positivity
    have hnum := bern_Cmid2 ht316 ht14
    have hclr3 : ∀ (a b c e d1 d2 d3 : ℝ), d1 ≠ 0 → d2 ≠ 0 → d3 ≠ 0 →
        (a + b / d3 + c / d1 + e / d2 - 338 / 100) * (d1 * d2 * d3) =
        (a - 338 / 100) * (d1 * d2 * d3) + b * (d1 * d2) + c * (d2 * d3) + e * (d1 * d3) :=
      fun a b c e d1 d2 d3 h1 h2 h3 => by field_simp [h1, h2, h3]; ring
    have hmul : (4 * (6931472 / 10000000 : ℝ) +
        (1 - 4 * t) * (1 + 20 * t) / (8 * (1 + 2 * t)) +
        (1 - t) * (6 - 5 * t) / (3 - t) +
        6 * (1 - 2 * t) ^ 2 * (t - 1) / (3 - 6 * t + 2 * t ^ 2) - 338 / 100) *
        ((3 - t) * (3 - 6 * t + 2 * t ^ 2) * (8 * (1 + 2 * t))) ≤ 0 := by
      rw [hclr3 _ _ _ _ _ _ _ hd1.ne' hd2.ne' hd3.ne']; exact hnum
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul hden)
  exact hstep.trans ((mul_le_mul_of_nonneg_left hbd ht_pos.le).trans_eq (by ring))

private lemma C1_case4 {t : ℝ} (ht14 : 1 / 4 ≤ t) (ht_lt : t < 1 / 2)
    (h1mt_term : -2 * (1 - t) ^ 2 * Real.log (1 - t) ≤ t * ((1 - t) * (6 - 5 * t) / (3 - t))) :
    4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
      2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤ 3.38 * t := by
  have ht_pos : 0 < t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have h1m2t : 0 < 1 - 2 * t := by linarith
  have hL2 : Real.log 2 ≤ 69315 / 100000 := by linarith [Real.log_two_lt_d9]
  have hL2_lo : 69314 / 100000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlb4 := log_one_add_ge_pade22 (by linarith : 0 ≤ 4 * t - 1)
  have hlog4t : Real.log t = Real.log (1 + (4 * t - 1)) - 2 * Real.log 2 := by
    have : 1 + (4 * t - 1) = 2 ^ 2 * t := by ring
    rw [this, Real.log_mul (by norm_num) ht_pos.ne', Real.log_pow]; push_cast; ring
  have h4eq : 3 * (4 * t - 1) * (2 + (4 * t - 1)) / (6 + 6 * (4 * t - 1) + (4 * t - 1) ^ 2) =
      3 * (16 * t ^ 2 - 1) / (1 + 16 * t + 16 * t ^ 2) := by
    congr 1 <;> ring
  have hmlogt : -Real.log t ≤ 2 * (69315 / 100000) - 3 * (16 * t ^ 2 - 1) / (1 + 16 * t + 16 * t ^ 2) := by
    rw [hlog4t]; linarith [hL2, hlb4, h4eq]
  have hlog2m4 : Real.log (1 - 2 * t) ≤ -(69314 / 100000) + (1 - 4 * t) := by
    have h1 : Real.log (2 - 4 * t) = Real.log 2 + Real.log (1 - 2 * t) := by
      rw [show (2 - 4 * t : ℝ) = 2 * (1 - 2 * t) by ring, Real.log_mul (by norm_num) h1m2t.ne']
    have h2' := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 - 4 * t)
    linarith
  have hstep : 4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
        2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) ≤
      4 * (69315 / 100000) * t +
        (1 - 2 * t) ^ 2 * (1 - 69314 / 100000 - 4 * t) -
        6 * t ^ 2 * (16 * t ^ 2 - 1) / (1 + 16 * t + 16 * t ^ 2) +
        t * (1 - t) * (6 - 5 * t) / (3 - t) := by
    have h1 := mul_le_mul_of_nonneg_left hL2 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht_pos.le) h1mt.le)
    have h2' := mul_le_mul_of_nonneg_left hmlogt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg t))
    have h3 := mul_le_mul_of_nonneg_left hlog2m4 (sq_nonneg (1 - 2 * t))
    have hadd := add_le_add (add_le_add (add_le_add h1 h2') h1mt_term) h3
    refine le_trans (le_of_eq (by ring)) (hadd.trans (le_of_eq (by ring)))
  refine hstep.trans ?_
  have hd1 : 0 < 3 - t := by linarith
  have hd2 : 0 < 1 + 16 * t + 16 * t ^ 2 := by positivity
  have hden : 0 < (3 - t) * (1 + 16 * t + 16 * t ^ 2) := by positivity
  have hnum := bern_C2 ht14 ht_lt.le
  have hclr2 : ∀ (a b c e d1 d2 : ℝ), d1 ≠ 0 → d2 ≠ 0 →
      (a + b - c / d2 + e / d1 - 3.38 * t) * (d1 * d2) =
      (a - 338 / 100 * t + b) * (d1 * d2) - c * d1 + e * d2 :=
    fun a b c e d1 d2 h1 h2 => by field_simp [h1, h2]; ring
  have hmul : (4 * (69315 / 100000 : ℝ) * t +
      (1 - 2 * t) ^ 2 * (1 - 69314 / 100000 - 4 * t) -
      6 * t ^ 2 * (16 * t ^ 2 - 1) / (1 + 16 * t + 16 * t ^ 2) +
      t * (1 - t) * (6 - 5 * t) / (3 - t) - 3.38 * t) *
      ((3 - t) * (1 + 16 * t + 16 * t ^ 2)) ≤ 0 := by
    rw [hclr2 _ _ _ _ _ _ hd1.ne' hd2.ne']
    have hlin : (4 * (69315 / 100000 : ℝ) * t - 338 / 100 * t) =
        (4 * (69315 / 100000 : ℝ) - 338 / 100) * t := by ring
    rw [hlin]; exact hnum
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul hden)

private lemma C1_le_338 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * h2 q - h2 (4 * q - 4 * q ^ 2) / 2 ≤ 3.38 * q := by
  have hsym : ∀ t : ℝ, 2 * h2 (1 - t) - h2 (4 * (1 - t) - 4 * (1 - t) ^ 2) / 2 =
      2 * h2 t - h2 (4 * t - 4 * t ^ 2) / 2 := fun t => by
    have h1 : h2 (1 - t) = h2 t := by unfold h2; rw [sub_sub_cancel, add_comm]
    have h2' : 4 * (1 - t) - 4 * (1 - t) ^ 2 = 4 * t - 4 * t ^ 2 := by ring
    rw [h1, h2']
  have hhalf : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      2 * h2 t - h2 (4 * t - 4 * t ^ 2) / 2 ≤ 3.38 * t := fun t ht0 ht1 => by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · unfold h2; simp [Real.negMulLog]
    rcases eq_or_lt_of_le ht1 with rfl | ht_lt
    · unfold h2; simp only [Real.negMulLog]
      have h1 : 4 * (1 / 2 : ℝ) - 4 * (1 / 2) ^ 2 = 1 := by norm_num
      rw [h1]; simp only [sub_self, mul_zero, Real.log_one]
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, one_div, Real.log_inv]; linarith
    have h1mt : 0 < 1 - t := by linarith
    have h1m2t : 0 < 1 - 2 * t := by linarith
    have hC_eq : 2 * h2 t - h2 (4 * t - 4 * t ^ 2) / 2 =
        4 * t * (1 - t) * Real.log 2 - 2 * t ^ 2 * Real.log t -
          2 * (1 - t) ^ 2 * Real.log (1 - t) + (1 - 2 * t) ^ 2 * Real.log (1 - 2 * t) := by
      unfold h2; simp only [Real.negMulLog]
      have h4 : 4 * t - 4 * t ^ 2 = 4 * t * (1 - t) := by ring
      have hsq : 1 - (4 * t - 4 * t ^ 2) = (1 - 2 * t) ^ 2 := by ring
      rw [hsq, h4, Real.log_mul (by positivity) h1mt.ne', Real.log_mul (by norm_num) ht_pos.ne',
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hC_eq]
    have hmlog1mt : -Real.log (1 - t) ≤ t * (6 - 5 * t) / ((1 - t) * (6 - 2 * t)) := by
      have h1 : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp [h1mt.ne']; ring
      have hub := log_one_add_le_pade21 (div_nonneg ht_pos.le h1mt.le)
      rw [h1, Real.log_inv] at hub
      have heq : t / (1 - t) * (6 + t / (1 - t)) / (6 + 4 * (t / (1 - t))) =
          t * (6 - 5 * t) / ((1 - t) * (6 - 2 * t)) := by
        have h6 : (6 - 2 * t : ℝ) ≠ 0 := by linarith
        have h64 : 6 + 4 * (t / (1 - t)) = (6 - 2 * t) / (1 - t) := by field_simp [h1mt.ne']; ring
        rw [h64]; field_simp [h1mt.ne', h6]; ring
      linarith
    have h1mt_term : -2 * (1 - t) ^ 2 * Real.log (1 - t) ≤ t * ((1 - t) * (6 - 5 * t) / (3 - t)) := by
      have h := mul_le_mul_of_nonneg_left hmlog1mt (by positivity : 0 ≤ 2 * (1 - t) ^ 2)
      have heq : 2 * (1 - t) ^ 2 * (t * (6 - 5 * t) / ((1 - t) * (6 - 2 * t))) =
          t * ((1 - t) * (6 - 5 * t) / (3 - t)) := by
        have h3 : (3 - t : ℝ) ≠ 0 := by linarith
        have h6 : (6 - 2 * t : ℝ) ≠ 0 := by linarith
        field_simp [h1mt.ne', h3, h6]; ring
      linarith
    have hlog1m2t : Real.log (1 - 2 * t) ≤ 6 * t * (t - 1) / (3 - 6 * t + 2 * t ^ 2) := by
      have hub := log_le_pade22_unit h1m2t (by linarith)
      have heq : 3 * ((1 - 2 * t) ^ 2 - 1) / ((1 - 2 * t) ^ 2 + 4 * (1 - 2 * t) + 1) =
          6 * t * (t - 1) / (3 - 6 * t + 2 * t ^ 2) := by
        have hd1 : (3 - 6 * t + 2 * t ^ 2 : ℝ) ≠ 0 := by nlinarith
        have h2d : (1 - 2 * t) ^ 2 + 4 * (1 - 2 * t) + 1 = 2 * (3 - 6 * t + 2 * t ^ 2) := by ring
        rw [h2d]; field_simp [hd1]; ring
      linarith
    by_cases ht18 : t ≤ 1 / 8
    · exact C1_case1 ht_pos ht18 h1mt_term hlog1m2t
    · by_cases ht316 : t ≤ 3 / 16
      · exact C1_case2 (by linarith) ht316 h1mt_term hlog1m2t
      · by_cases ht14 : t ≤ 1 / 4
        · exact C1_case3 (by linarith) ht14 h1mt_term hlog1m2t
        · exact C1_case4 (by linarith) ht_lt h1mt_term
  by_cases h12 : q ≤ 1 / 2
  · exact hhalf q hq0 h12
  · have h := hhalf (1 - q) (by linarith) (by linarith)
    rw [hsym] at h; linarith

private lemma ent_pair_convex {ι : Type*} [Fintype ι] (w a b : ι → ℝ)
    (hw : ∀ y, 0 ≤ w y) (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    let A := ∑ y, w y * a y
    let B := ∑ y, w y * b y
    Real.negMulLog ((A + B) / 2) - (Real.negMulLog A + Real.negMulLog B) / 2 ≤
      ∑ y, w y * (Real.negMulLog ((a y + b y) / 2) - (Real.negMulLog (a y) + Real.negMulLog (b y)) / 2) := by
  intro A B
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (ha y)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hb y)
  have hterm_nn : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      0 ≤ Real.negMulLog ((x + y) / 2) - (Real.negMulLog x + Real.negMulLog y) / 2 := fun x y hx hy => by
    have hconc := Real.concaveOn_negMulLog.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    have : 1 / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
    rw [this] at hconc; linarith
  by_cases hAB0 : A + B = 0
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    rw [hA0, hB0]; simp only [add_zero, zero_div, Real.negMulLog_zero, sub_self]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hterm_nn _ _ (ha y) (hb y))
  have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB0)
  have hphi_eq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      Real.negMulLog ((x + y) / 2) - (Real.negMulLog x + Real.negMulLog y) / 2 =
        (x + y) / 2 * Real.log 2 + (Real.negMulLog (x + y) - Real.negMulLog x - Real.negMulLog y) / 2 := fun x y hx hy => by
    by_cases hxy : x + y = 0
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      simp [hx0, hy0, Real.negMulLog]
    · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
      simp only [Real.negMulLog]
      rw [Real.log_div hxy_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have h1 : ∀ (c : ι → ℝ), (∀ y, 0 ≤ c y) → (∀ y, c y ≤ a y + b y) →
      ∀ y : ι,
        w y * c y * Real.log ((∑ z, w z * c z) / (A + B)) ≤
        w y * c y * Real.log (c y / (a y + b y)) +
          w y * ((∑ z, w z * c z) / (A + B) * (a y + b y) - c y) := fun c hc hcle y => by
    set C : ℝ := ∑ z, w z * c z
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun z _ => mul_nonneg (hw z) (hc z)
    by_cases hwy : w y * c y = 0
    · rw [hwy, zero_mul, zero_mul, zero_add]
      rcases mul_eq_zero.mp hwy with hw0 | hc0
      · rw [hw0, zero_mul]
      · rw [hc0, sub_zero]
        exact mul_nonneg (hw y) (mul_nonneg (div_nonneg hC_nn hAB_pos.le) (add_nonneg (ha y) (hb y)))
    · have hw_pos : 0 < w y := lt_of_le_of_ne (hw y) (fun h => hwy (by rw [← h, zero_mul]))
      have hc_pos : 0 < c y := lt_of_le_of_ne (hc y) (fun h => hwy (by rw [← h, mul_zero]))
      have hab_pos : 0 < a y + b y := lt_of_lt_of_le hc_pos (hcle y)
      have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hw_pos hc_pos)
        (Finset.single_le_sum (f := fun z => w z * c z) (fun z _ => mul_nonneg (hw z) (hc z)) (Finset.mem_univ y))
      have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos hC_pos hAB_pos) (div_pos hc_pos hab_pos))
      rw [Real.log_div (div_pos hC_pos hAB_pos).ne' (div_pos hc_pos hab_pos).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hw_pos hc_pos).le
      have hsimp : w y * c y * ((C / (A + B)) / (c y / (a y + b y)) - 1) =
          w y * (C / (A + B) * (a y + b y) - c y) := by
        field_simp [hc_pos.ne', hAB_pos.ne', hab_pos.ne']
      linarith
  have hsum_a := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 a ha (fun z => by linarith [hb z]) y
  have hsum_b := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 b hb (fun z => by linarith [ha z]) y
  simp_rw [Finset.sum_add_distrib] at hsum_a hsum_b
  have hcancel : (∑ y, w y * (A / (A + B) * (a y + b y) - a y)) +
      (∑ y, w y * (B / (A + B) * (a y + b y) - b y)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h1' : A / (A + B) + B / (A + B) = 1 := by field_simp [hAB_pos.ne']
    have h2' : w y * (A / (A + B) * (a y + b y) - a y) + w y * (B / (A + B) * (a y + b y) - b y) =
        w y * ((A / (A + B) + B / (A + B) - 1) * (a y + b y)) := by ring
    rw [h2', h1']; ring
  have hL_eq : (∑ y, w y * a y * Real.log (A / (A + B))) +
      (∑ y, w y * b y * Real.log (B / (A + B))) =
      Real.negMulLog (A + B) - Real.negMulLog A - Real.negMulLog B := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    change A * Real.log (A / (A + B)) + B * Real.log (B / (A + B)) = _
    simp only [Real.negMulLog]
    by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := by linarith
      rw [hA0, zero_add, Real.log_div hB0 hB0]; ring
    · by_cases hB0 : B = 0
      · rw [hB0, add_zero, Real.log_div hA0 hA0]; ring
      · rw [Real.log_div hA0 hAB_pos.ne', Real.log_div hB0 hAB_pos.ne']; ring
  have hR_eq : (∑ y, w y * a y * Real.log (a y / (a y + b y))) +
      (∑ y, w y * b y * Real.log (b y / (a y + b y))) =
      ∑ y, w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Real.negMulLog]
    by_cases hab0 : a y + b y = 0
    · have ha0 : a y = 0 := by linarith [ha y, hb y]
      have hb0 : b y = 0 := by linarith [ha y, hb y]
      rw [ha0, hb0]; ring
    · have hab_pos : 0 < a y + b y := lt_of_le_of_ne (add_nonneg (ha y) (hb y)) (Ne.symm hab0)
      by_cases ha0 : a y = 0
      · by_cases hb0 : b y = 0
        · rw [ha0, hb0]; ring
        · rw [ha0, zero_add, Real.log_div hb0 hb0]; ring
      · by_cases hb0 : b y = 0
        · rw [hb0, add_zero, Real.log_div ha0 ha0]; ring
        · rw [Real.log_div ha0 hab_pos.ne', Real.log_div hb0 hab_pos.ne']; ring
  have hls : Real.negMulLog (A + B) - Real.negMulLog A - Real.negMulLog B ≤
      ∑ y, w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y)) := by
    change (∑ y, w y * a y * Real.log (A / (A + B))) ≤
        (∑ x, w x * a x * Real.log (a x / (a x + b x))) +
        (∑ x, w x * (A / (A + B) * (a x + b x) - a x)) at hsum_a
    change (∑ y, w y * b y * Real.log (B / (A + B))) ≤
        (∑ x, w x * b x * Real.log (b x / (a x + b x))) +
        (∑ x, w x * (B / (A + B) * (a x + b x) - b x)) at hsum_b
    linarith
  rw [hphi_eq A B hA_nn hB_nn]
  have hrhs_eq : ∑ y, w y * (Real.negMulLog ((a y + b y) / 2) - (Real.negMulLog (a y) + Real.negMulLog (b y)) / 2) =
      (A + B) / 2 * Real.log 2 +
        (∑ y, w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y))) / 2 := by
    have h1' : ∑ y, w y * (Real.negMulLog ((a y + b y) / 2) - (Real.negMulLog (a y) + Real.negMulLog (b y)) / 2) =
        ∑ y, (w y * ((a y + b y) / 2 * Real.log 2) +
          w y * (Real.negMulLog (a y + b y) - Real.negMulLog (a y) - Real.negMulLog (b y)) / 2) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hphi_eq (a y) (b y) (ha y) (hb y)]; ring
    rw [h1', Finset.sum_add_distrib, ← Finset.sum_div]
    congr 1
    dsimp [A, B]; rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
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
    have havg_u : avg u = (avg u0 + avg u1) / 2 := avg_cons u
    have havg_L : avg (fun z => Real.negMulLog (u z)) =
        (avg (fun y => Real.negMulLog (u0 y)) + avg (fun y => Real.negMulLog (u1 y))) / 2 := avg_cons _
    have h0 := ih u0 hu0
    have h1 := ih u1 hu1
    have hpair := ent_pair_convex (fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n) u0 u1
      (fun _ => by positivity) hu0 hu1
    have hA_eq : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * u0 y = avg u0 := by
      unfold avg; rw [Finset.mul_sum]
    have hB_eq : ∑ y : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * u1 y = avg u1 := by
      unfold avg; rw [Finset.mul_sum]
    dsimp only at hpair
    rw [hA_eq, hB_eq] at hpair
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
    rw [Fin.sum_univ_succ, havg_u, havg_L]
    have hsum_tail : ∑ i : Fin n, avg (fun z => Real.negMulLog ((u z + u (fl z i.succ)) / 2) -
          (Real.negMulLog (u z) + Real.negMulLog (u (fl z i.succ))) / 2) =
        ((∑ i : Fin n, avg (fun y => Real.negMulLog ((u0 y + u0 (fl y i)) / 2) -
            (Real.negMulLog (u0 y) + Real.negMulLog (u0 (fl y i))) / 2)) +
          (∑ i : Fin n, avg (fun y => Real.negMulLog ((u1 y + u1 (fl y i)) / 2) -
            (Real.negMulLog (u1 y) + Real.negMulLog (u1 (fl y i))) / 2))) / 2 := by
      symm; rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => htail i
    linarith

private lemma fourier_inversion_complex {n : ℕ} (f : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    f x = ∑ S : Finset (Fin n), fhc f S * (chi S x : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_sum]
    have h := fourier_inversion (fun y => (f y).re) x
    rw [h]; refine Finset.sum_congr rfl fun S _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, fhc_re]
  · rw [Complex.im_sum]
    have h := fourier_inversion (fun y => (f y).im) x
    rw [h]; refine Finset.sum_congr rfl fun S _ => ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, fhc_im]

private lemma bool_symmDiff_eq_xor (a b : Bool) : a ∆ b = xor a b := by
  cases a <;> cases b <;> rfl

private lemma fhc_shift_expand {n : ℕ} (f : (Fin n → Bool) → ℂ) (U : Finset (Fin n))
    (z : Fin n → Bool) :
    fhc (fun x => f x * starRingEnd ℂ (f (x ∆ z))) U =
      ∑ T : Finset (Fin n), fhc f T * starRingEnd ℂ (fhc f (T ∆ U)) * (chi (T ∆ U) z : ℂ) := by
  conv_lhs => unfold fhc
  have hchiU : ∀ x : Fin n → Bool, (∏ i ∈ U, (sgn (x i) : ℂ)) = (chi U x : ℂ) := fun x => by
    unfold chi; push_cast; rfl
  simp_rw [hchiU]
  have hpt : ∀ x : Fin n → Bool,
      f x * starRingEnd ℂ (f (x ∆ z)) * (chi U x : ℂ) =
        ∑ T : Finset (Fin n), ∑ R : Finset (Fin n),
          fhc f T * starRingEnd ℂ (fhc f R) * (chi R z : ℂ) *
            ((chi (T ∆ U) x * chi R x : ℝ) : ℂ) := fun x => by
    conv_lhs => rw [fourier_inversion_complex f x, fourier_inversion_complex f (x ∆ z)]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    have hxz : x ∆ z = fun i => xor (x i) (z i) := funext fun i => bool_symmDiff_eq_xor (x i) (z i)
    have hchi_xz : chi R (x ∆ z) = chi R x * chi R z := by rw [hxz, chi_xor]
    rw [hchi_xz, ← chi_mul_chi T U x]; push_cast; ring
  simp_rw [hpt]
  rw [Finset.sum_comm]
  have hswap : ∑ T : Finset (Fin n), ∑ x : Fin n → Bool, ∑ R : Finset (Fin n),
        fhc f T * starRingEnd ℂ (fhc f R) * (chi R z : ℂ) *
          ((chi (T ∆ U) x * chi R x : ℝ) : ℂ) =
      ∑ T : Finset (Fin n), ∑ R : Finset (Fin n),
        fhc f T * starRingEnd ℂ (fhc f R) * (chi R z : ℂ) *
          ((∑ x : Fin n → Bool, chi (T ∆ U) x * chi R x : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun R _ => ?_
    rw [← Finset.mul_sum]; push_cast; rfl
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.mul_sum]
  have horth : ∀ R : Finset (Fin n),
      (2⁻¹ ^ n : ℂ) * (fhc f T * starRingEnd ℂ (fhc f R) * (chi R z : ℂ) *
        ((∑ x : Fin n → Bool, chi (T ∆ U) x * chi R x : ℝ) : ℂ)) =
      if R = T ∆ U then fhc f T * starRingEnd ℂ (fhc f (T ∆ U)) * (chi (T ∆ U) z : ℂ) else 0 := fun R => by
    have ha := avg_chi_mul_chi (T ∆ U) R
    unfold avg at ha
    have hc : (((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, chi (T ∆ U) x * chi R x : ℝ) : ℂ) =
        if R = T ∆ U then 1 else 0 := by
      rw [ha]; by_cases h : R = T ∆ U
      · rw [if_pos h.symm, if_pos h]; norm_num
      · rw [if_neg (Ne.symm h), if_neg h]; norm_num
    calc (2⁻¹ ^ n : ℂ) * (fhc f T * starRingEnd ℂ (fhc f R) * (chi R z : ℂ) *
          ((∑ x : Fin n → Bool, chi (T ∆ U) x * chi R x : ℝ) : ℂ))
        = (fhc f T * starRingEnd ℂ (fhc f R) * (chi R z : ℂ)) *
          (((2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, chi (T ∆ U) x * chi R x : ℝ) : ℂ) := by push_cast; ring
      _ = (fhc f T * starRingEnd ℂ (fhc f R) * (chi R z : ℂ)) * (if R = T ∆ U then 1 else 0) := by rw [hc]
      _ = if R = T ∆ U then fhc f T * starRingEnd ℂ (fhc f (T ∆ U)) * (chi (T ∆ U) z : ℂ) else 0 := by
          split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl fun _ _ => horth _, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]

private lemma fhc_hU_coeff {n : ℕ} (f : (Fin n → Bool) → ℂ) (U R : Finset (Fin n)) :
    fhc (fun z => fhc (fun x => f x * starRingEnd ℂ (f (x ∆ z))) U) R =
      fhc f (R ∆ U) * starRingEnd ℂ (fhc f R) := by
  have hfun : ∀ z : Fin n → Bool, fhc (fun x => f x * starRingEnd ℂ (f (x ∆ z))) U =
      ∑ Q : Finset (Fin n), (fhc f (Q ∆ U) * starRingEnd ℂ (fhc f Q)) * (chi Q z : ℂ) := fun z => by
    rw [fhc_shift_expand]
    exact Finset.sum_bij (fun T _ => T ∆ U) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by have := congrArg (· ∆ U) h; simpa using this)
      (fun Q _ => ⟨Q ∆ U, Finset.mem_univ _, by simp⟩)
      (fun T _ => by simp)
  change (2⁻¹ ^ n : ℂ) * ∑ z : Fin n → Bool,
      fhc (fun x => f x * starRingEnd ℂ (f (x ∆ z))) U * ∏ i ∈ R, (sgn (z i) : ℂ) = _
  simp_rw [hfun]
  have hchiR : ∀ z : Fin n → Bool, (∏ i ∈ R, (sgn (z i) : ℂ)) = (chi R z : ℂ) := fun z => by
    unfold chi; push_cast; rfl
  simp_rw [hchiR, Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
  have horth : ∀ Q : Finset (Fin n),
      (2⁻¹ ^ n : ℂ) * ∑ z : Fin n → Bool,
        fhc f (Q ∆ U) * starRingEnd ℂ (fhc f Q) * (chi Q z : ℂ) * (chi R z : ℂ) =
      if Q = R then fhc f (R ∆ U) * starRingEnd ℂ (fhc f R) else 0 := fun Q => by
    have hmul : ∑ z : Fin n → Bool,
        fhc f (Q ∆ U) * starRingEnd ℂ (fhc f Q) * (chi Q z : ℂ) * (chi R z : ℂ) =
        fhc f (Q ∆ U) * starRingEnd ℂ (fhc f Q) * ((∑ z : Fin n → Bool, chi Q z * chi R z : ℝ) : ℂ) := by
      push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [hmul]
    have ha := avg_chi_mul_chi Q R; unfold avg at ha
    have hc : (((2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, chi Q z * chi R z : ℝ) : ℂ) =
        if Q = R then 1 else 0 := by
      rw [ha]; split_ifs <;> simp
    calc (2⁻¹ ^ n : ℂ) * (fhc f (Q ∆ U) * starRingEnd ℂ (fhc f Q) *
          ((∑ z : Fin n → Bool, chi Q z * chi R z : ℝ) : ℂ))
        = (fhc f (Q ∆ U) * starRingEnd ℂ (fhc f Q)) *
          (((2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, chi Q z * chi R z : ℝ) : ℂ) := by push_cast; ring
      _ = (fhc f (Q ∆ U) * starRingEnd ℂ (fhc f Q)) * (if Q = R then 1 else 0) := by rw [hc]
      _ = if Q = R then fhc f (R ∆ U) * starRingEnd ℂ (fhc f R) else 0 := by split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl fun _ _ => horth _, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ite_true]

private noncomputable def Fpersp (x y : ℝ) : ℝ :=
  if x + y = 0 then 0 else (x + y) * gphi (y / (x + y))

private lemma Fpersp_concave_sum {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k) :
    ∑ k ∈ s, w k * Fpersp (a k) (b k) ≤ Fpersp (∑ k ∈ s, w k * a k) (∑ k ∈ s, w k * b k) := by
  set A := ∑ k ∈ s, w k * a k
  set B := ∑ k ∈ s, w k * b k
  have hA : 0 ≤ A := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (ha k hk)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (hb k hk)
  by_cases hAB : A + B = 0
  · have hzero : ∀ k ∈ s, w k * Fpersp (a k) (b k) = 0 := fun k hk => by
      have hsum0 : ∑ j ∈ s, w j * (a j + b j) = 0 := by
        simp_rw [mul_add, Finset.sum_add_distrib]; exact hAB
      have hterm0 : w k * (a k + b k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          mul_nonneg (hw j hj) (add_nonneg (ha j hj) (hb j hj))).mp hsum0 k hk
      rcases mul_eq_zero.mp hterm0 with hwk | habk
      · rw [hwk, zero_mul]
      · unfold Fpersp; rw [if_pos habk, mul_zero]
    rw [Finset.sum_eq_zero hzero]; unfold Fpersp; rw [if_pos hAB]
  · have hAB_pos : 0 < A + B := lt_of_le_of_ne (by linarith) (Ne.symm hAB)
    unfold Fpersp; rw [if_neg hAB]
    let p : ι → ℝ := fun k => w k * (a k + b k) / (A + B)
    let t : ι → ℝ := fun k => if a k + b k = 0 then 0 else b k / (a k + b k)
    have hp_nn : ∀ k ∈ s, 0 ≤ p k := fun k hk =>
      div_nonneg (mul_nonneg (hw k hk) (add_nonneg (ha k hk) (hb k hk))) hAB_pos.le
    have hp_sum : ∑ k ∈ s, p k = 1 := by
      dsimp [p]; rw [← Finset.sum_div]
      simp_rw [mul_add, Finset.sum_add_distrib]
      exact div_self hAB
    have ht_mem : ∀ k ∈ s, t k ∈ Set.Icc (0 : ℝ) 1 := fun k hk => by
      dsimp [t]; split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hpos : 0 < a k + b k := lt_of_le_of_ne (add_nonneg (ha k hk) (hb k hk)) (Ne.symm h0)
        exact ⟨div_nonneg (hb k hk) hpos.le, (div_le_one hpos).mpr (by linarith [ha k hk])⟩
    have hjens := gphi_concaveOn.le_map_sum hp_nn hp_sum ht_mem
    simp only [smul_eq_mul] at hjens
    have hpt_sum : ∑ k ∈ s, p k * t k = B / (A + B) := by
      have hpt : ∀ k ∈ s, p k * t k = w k * b k / (A + B) := fun k hk => by
        dsimp [p, t]; split_ifs with h0
        · have hb0 : b k = 0 := by linarith [ha k hk, hb k hk]
          simp [hb0]
        · field_simp [h0, hAB_pos.ne']
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_div]
    rw [hpt_sum] at hjens
    have hmul := mul_le_mul_of_nonneg_left hjens hAB_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    refine Finset.sum_le_sum fun k hk => ?_
    dsimp [p, t]; split_ifs with h0
    · simp [h0]
    · have : (A + B) * (w k * (a k + b k) / (A + B) * gphi (b k / (a k + b k))) =
          w k * ((a k + b k) * gphi (b k / (a k + b k))) := by
        field_simp [hAB_pos.ne']
      linarith

private lemma ent_bit_le_Fpersp (α β : ℂ) :
    Real.negMulLog ((‖α + β‖ ^ 2 + ‖α - β‖ ^ 2) / 2) -
      (Real.negMulLog (‖α + β‖ ^ 2) + Real.negMulLog (‖α - β‖ ^ 2)) / 2 ≤
      Fpersp (‖α‖ ^ 2) (‖β‖ ^ 2) := by
  have hpar : (‖α + β‖ ^ 2 + ‖α - β‖ ^ 2) / 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  set r : ℝ := ‖α‖ ^ 2 + ‖β‖ ^ 2
  by_cases hr0 : r = 0
  · have hα0 : ‖α‖ = 0 := by nlinarith [norm_nonneg α, norm_nonneg β]
    have hβ0 : ‖β‖ = 0 := by nlinarith [norm_nonneg α, norm_nonneg β]
    have hα : α = 0 := norm_eq_zero.mp hα0
    have hβ : β = 0 := norm_eq_zero.mp hβ0
    simp [hα, hβ, Fpersp, Real.negMulLog]
  have hr_pos : 0 < r := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
  set c : ℝ := 2 * (starRingEnd ℂ α * β).re
  have hplus : ‖α + β‖ ^ 2 = r + c := by
    dsimp [r, c]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  have hminus : ‖α - β‖ ^ 2 = r - c := by
    dsimp [r, c]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  set u : ℝ := |c| / r
  set s : ℝ := 2 * ‖α‖ * ‖β‖ / r
  have hu0 : 0 ≤ u := by positivity
  have hus : u ≤ s := by
    dsimp [u, s, c]
    refine div_le_div_of_nonneg_right ?_ hr_pos.le
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |(starRingEnd ℂ α * β).re|
        ≤ 2 * ‖starRingEnd ℂ α * β‖ := by linarith [Complex.abs_re_le_norm (starRingEnd ℂ α * β)]
      _ = 2 * ‖α‖ * ‖β‖ := by rw [norm_mul, Complex.norm_conj]; ring
  have hs1 : s ≤ 1 := by
    dsimp [s, r]; rw [div_le_one hr_pos]; nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
  have hψ_mono : MonotoneOn (fun t => -(Real.negMulLog (1 + t) + Real.negMulLog (1 - t)) / 2) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · refine ContinuousOn.div_const (ContinuousOn.neg (ContinuousOn.add ?_ ?_)) 2
      · exact Real.continuous_negMulLog.continuousOn.comp (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _)
      · exact Real.continuous_negMulLog.continuousOn.comp (continuousOn_const.sub continuousOn_id) (fun _ _ => Set.mem_univ _)
    · intro t ht; rw [interior_Icc] at ht
      exact (hasDerivAt_psi (by linarith [ht.1]) (by linarith [ht.2])).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hasDerivAt_psi (by linarith [ht.1]) (by linarith [ht.2])).deriv]
      have hlog : Real.log (1 - t) ≤ Real.log (1 + t) := Real.log_le_log (by linarith [ht.2]) (by linarith [ht.1])
      linarith
  have hlhs_eq : Real.negMulLog ((‖α + β‖ ^ 2 + ‖α - β‖ ^ 2) / 2) -
      (Real.negMulLog (‖α + β‖ ^ 2) + Real.negMulLog (‖α - β‖ ^ 2)) / 2 =
      r * (-(Real.negMulLog (1 + u) + Real.negMulLog (1 - u)) / 2) := by
    rw [hpar, hplus, hminus]
    have habs_cases : Real.negMulLog (r + c) + Real.negMulLog (r - c) =
        Real.negMulLog (r * (1 + u)) + Real.negMulLog (r * (1 - u)) := by
      have hru : r * u = |c| := mul_div_cancel₀ _ hr_pos.ne'
      rcases le_or_gt 0 c with hc | hc
      · rw [abs_of_nonneg hc] at hru; congr 1 <;> congr 1 <;> linarith
      · rw [abs_of_neg hc] at hru; rw [add_comm]; congr 1 <;> congr 1 <;> linarith
    rw [habs_cases, negMulLog_mul_pos hr_pos (by linarith),
      negMulLog_mul_pos hr_pos (by linarith : 0 ≤ 1 - u)]
    simp only [Real.negMulLog]; ring
  have hrhs_eq : Fpersp (‖α‖ ^ 2) (‖β‖ ^ 2) =
      r * (-(Real.negMulLog (1 + s) + Real.negMulLog (1 - s)) / 2) := by
    unfold Fpersp gphi; rw [if_neg hr0]
    congr 1
    have hs_eq : 2 * Real.sqrt (‖β‖ ^ 2 / r - (‖β‖ ^ 2 / r) ^ 2) = s := by
      have h1 : ‖β‖ ^ 2 / r - (‖β‖ ^ 2 / r) ^ 2 = (‖α‖ * ‖β‖ / r) ^ 2 := by
        dsimp [r]; field_simp [hr_pos.ne']; ring
      rw [h1, Real.sqrt_sq (by positivity)]; dsimp [s]; ring
    rw [hs_eq]
  rw [hlhs_eq, hrhs_eq]
  exact mul_le_mul_of_nonneg_left (hψ_mono ⟨hu0, le_trans hus hs1⟩ ⟨le_trans hu0 hus, hs1⟩ hus) hr_pos.le

private lemma pocket_lemma2 {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp0 : ∀ S, 0 ≤ p S) (hp1 : ∑ S, p S = 1) :
    let r U := ∑ T : Finset (Fin n), p T * p (T ∆ U)
    let q i := ∑ S : Finset (Fin n) with i ∈ S, p S
    2 * ∑ S, Real.negMulLog (p S) - ∑ U, Real.negMulLog (r U) ≤
      ∑ i : Fin n, (2 * h2 (q i) - h2 (2 * q i - 2 * q i ^ 2)) := by
  intro r q
  have hq0 : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun _ _ => hp0 _
  have hq1 : ∀ i, q i ≤ 1 := fun i => by
    rw [← hp1]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hp0 _
  have hr0 : ∀ U, 0 ≤ r U := fun U => Finset.sum_nonneg fun T _ => mul_nonneg (hp0 T) (hp0 _)
  let w : Fin n → Bool → Bool → ℝ := fun i a b =>
    if a != b then 1 / 2
    else if a then q i ^ 2 / (q i ^ 2 + (1 - q i) ^ 2)
    else (1 - q i) ^ 2 / (q i ^ 2 + (1 - q i) ^ 2)
  have hden_pos : ∀ i, 0 < q i ^ 2 + (1 - q i) ^ 2 := fun i => by nlinarith [sq_nonneg (2 * q i - 1)]
  have hw_nn : ∀ i a b, 0 ≤ w i a b := fun i a b => by
    dsimp [w]; split_ifs <;> positivity
  have hQ_sum : ∀ U : Finset (Fin n),
      ∑ S : Finset (Fin n), ∏ i : Fin n, w i (decide (i ∈ S)) (decide (i ∈ S ∆ U)) = 1 := fun U => by
    have hbij : ∑ S : Finset (Fin n), ∏ i : Fin n, w i (decide (i ∈ S)) (decide (i ∈ S ∆ U)) =
        ∑ x : Fin n → Bool, ∏ i : Fin n, w i (x i) (xor (x i) (decide (i ∈ U))) := by
      refine Finset.sum_bij (fun S _ i => decide (i ∈ S)) (fun _ _ => Finset.mem_univ _)
        (fun S1 _ S2 _ h => by
          ext i; have hi := congrFun h i; simpa [decide_eq_decide] using hi)
        (fun x _ => ⟨Finset.univ.filter (fun i => x i = true), Finset.mem_univ _, by
          ext i; simp⟩)
        (fun S _ => Finset.prod_congr rfl fun i _ => ?_)
      congr 1; by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ U <;> simp [Finset.mem_symmDiff, h1, h2]
    rw [hbij]
    have hprod_sum : (∑ x : Fin n → Bool, ∏ i : Fin n, w i (x i) (xor (x i) (decide (i ∈ U)))) =
        ∏ i : Fin n, ∑ b : Bool, w i b (xor b (decide (i ∈ U))) :=
      (Fintype.prod_sum (fun i b => w i b (xor b (decide (i ∈ U))))).symm
    rw [hprod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    dsimp [w]; by_cases hi : i ∈ U <;> simp [hi]
    · norm_num
    · field_simp [(hden_pos i).ne']
  let P : Finset (Fin n) × Finset (Fin n) → ℝ := fun ST => p ST.1 * p ST.2
  let Q : Finset (Fin n) × Finset (Fin n) → ℝ := fun ST =>
    r (ST.1 ∆ ST.2) * ∏ i : Fin n, w i (decide (i ∈ ST.1)) (decide (i ∈ ST.2))
  have hP_sum : ∑ ST : Finset (Fin n) × Finset (Fin n), P ST = 1 := by
    dsimp [P]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hp1, mul_one]; exact hp1
  have hQ_tot : ∑ ST : Finset (Fin n) × Finset (Fin n), Q ST = 1 := by
    dsimp [Q]; rw [Fintype.sum_prod_type]
    have hre : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        r (S ∆ T) * ∏ i : Fin n, w i (decide (i ∈ S)) (decide (i ∈ T)) =
        ∑ S : Finset (Fin n), ∑ U : Finset (Fin n),
          r U * ∏ i : Fin n, w i (decide (i ∈ S)) (decide (i ∈ S ∆ U)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      exact Finset.sum_bij (fun T _ => S ∆ T) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congrArg (S ∆ ·) h; simpa using this)
        (fun U _ => ⟨S ∆ U, Finset.mem_univ _, by simp⟩)
        (fun T _ => by simp)
    rw [hre, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ_sum, mul_one]
    dsimp [r]; rw [Finset.sum_comm]
    have h1 : ∀ T : Finset (Fin n), ∑ U : Finset (Fin n), p T * p (T ∆ U) = p T := fun T => by
      rw [← Finset.mul_sum]
      have hbi : ∑ U : Finset (Fin n), p (T ∆ U) = ∑ S : Finset (Fin n), p S :=
        Finset.sum_bij (fun U _ => T ∆ U) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congrArg (T ∆ ·) h; simpa using this)
          (fun S _ => ⟨T ∆ S, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [hbi, hp1, mul_one]
    simp_rw [h1]; exact hp1
  have hr_pos_of : ∀ ST : Finset (Fin n) × Finset (Fin n), 0 < P ST → 0 < r (ST.1 ∆ ST.2) := fun ST hP => by
    dsimp [r]
    have hmem : p ST.1 * p (ST.1 ∆ (ST.1 ∆ ST.2)) ≤ ∑ T : Finset (Fin n), p T * p (T ∆ (ST.1 ∆ ST.2)) :=
      Finset.single_le_sum (f := fun T => p T * p (T ∆ (ST.1 ∆ ST.2)))
        (fun T _ => mul_nonneg (hp0 T) (hp0 _)) (Finset.mem_univ ST.1)
    have hsimp : ST.1 ∆ (ST.1 ∆ ST.2) = ST.2 := by simp
    rw [hsimp] at hmem; exact lt_of_lt_of_le hP hmem
  have hw_pos_of : ∀ ST : Finset (Fin n) × Finset (Fin n), 0 < p ST.1 →
      ∀ i : Fin n, 0 < w i (decide (i ∈ ST.1)) (decide (i ∈ ST.2)) := fun ST hp1_pos i => by
    dsimp [w]; by_cases h1 : i ∈ ST.1 <;> by_cases h2 : i ∈ ST.2 <;> simp [h1, h2]
    · have hqi : 0 < q i := lt_of_lt_of_le hp1_pos
        (Finset.single_le_sum (f := p) (fun _ _ => hp0 _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ST.1, h1⟩))
      exact div_pos (sq_pos_of_pos hqi) (hden_pos i)
    · have h1mqi : 0 < 1 - q i := by
        have hcomp : 1 - q i = ∑ S : Finset (Fin n) with i ∉ S, p S := by
          have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n))) (fun S => i ∈ S) p
          dsimp [q]; linarith
        rw [hcomp]
        exact lt_of_lt_of_le hp1_pos
          (Finset.single_le_sum (f := p) (fun _ _ => hp0 _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ ST.1, h1⟩))
      exact div_pos (sq_pos_of_pos h1mqi) (hden_pos i)
  have hgibbs : ∑ ST : Finset (Fin n) × Finset (Fin n),
      (P ST * Real.log (Q ST) - P ST * Real.log (P ST)) ≤ 0 := by
    have hpt : ∀ ST : Finset (Fin n) × Finset (Fin n),
        P ST * Real.log (Q ST) - P ST * Real.log (P ST) ≤ Q ST - P ST := fun ST => by
      by_cases hP0 : P ST = 0
      · rw [hP0]; simp only [zero_mul, sub_self, sub_zero]
        exact mul_nonneg (hr0 _) (Finset.prod_nonneg fun i _ => hw_nn i _ _)
      have hP_pos : 0 < P ST := lt_of_le_of_ne (mul_nonneg (hp0 _) (hp0 _)) (Ne.symm hP0)
      have hp1_pos : 0 < p ST.1 := by
        rcases eq_or_lt_of_le (hp0 ST.1) with h | h
        · exact absurd (by dsimp [P]; rw [← h, zero_mul]) hP0
        · exact h
      have hQ_pos : 0 < Q ST := mul_pos (hr_pos_of ST hP_pos) (Finset.prod_pos fun i _ => hw_pos_of ST hp1_pos i)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hQ_pos hP_pos)
      rw [Real.log_div hQ_pos.ne' hP_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hP_pos.le
      have : P ST * (Q ST / P ST - 1) = Q ST - P ST := by field_simp [hP_pos.ne']
      linarith
    calc ∑ ST : Finset (Fin n) × Finset (Fin n), (P ST * Real.log (Q ST) - P ST * Real.log (P ST))
        ≤ ∑ ST : Finset (Fin n) × Finset (Fin n), (Q ST - P ST) := Finset.sum_le_sum fun ST _ => hpt ST
      _ = (∑ ST, Q ST) - (∑ ST, P ST) := Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hQ_tot, hP_sum, sub_self]
  have hsumP : -(∑ ST : Finset (Fin n) × Finset (Fin n), P ST * Real.log (P ST)) =
      2 * ∑ S, Real.negMulLog (p S) := by
    dsimp [P]; rw [Fintype.sum_prod_type]
    have hpt : ∀ S T : Finset (Fin n),
        -(p S * p T * Real.log (p S * p T)) =
          p T * Real.negMulLog (p S) + p S * Real.negMulLog (p T) := fun S T => by
      simp only [Real.negMulLog]
      by_cases hS : p S = 0
      · rw [hS]; ring
      · by_cases hT : p T = 0
        · rw [hT]; ring
        · rw [Real.log_mul hS hT]; ring
    rw [← Finset.sum_neg_distrib]
    have hinner : ∀ S : Finset (Fin n),
        -(∑ T : Finset (Fin n), p S * p T * Real.log (p S * p T)) =
        Real.negMulLog (p S) + p S * ∑ T : Finset (Fin n), Real.negMulLog (p T) := fun S => by
      rw [← Finset.sum_neg_distrib]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp1, one_mul]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]; ring
  have hsumQ : -(∑ ST : Finset (Fin n) × Finset (Fin n), P ST * Real.log (Q ST)) =
      (∑ U, Real.negMulLog (r U)) +
        ∑ i : Fin n, (2 * h2 (q i) - h2 (2 * q i - 2 * q i ^ 2)) := by
    have hsplit : ∑ ST : Finset (Fin n) × Finset (Fin n), P ST * Real.log (Q ST) =
        (∑ ST : Finset (Fin n) × Finset (Fin n), P ST * Real.log (r (ST.1 ∆ ST.2))) +
        ∑ i : Fin n, ∑ ST : Finset (Fin n) × Finset (Fin n),
          P ST * Real.log (w i (decide (i ∈ ST.1)) (decide (i ∈ ST.2))) := by
      rw [Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ST _ => ?_
      by_cases hP0 : P ST = 0
      · simp only [hP0, zero_mul, Finset.sum_const_zero, add_zero]
      have hP_pos : 0 < P ST := lt_of_le_of_ne (mul_nonneg (hp0 _) (hp0 _)) (Ne.symm hP0)
      have hp1_pos : 0 < p ST.1 := by
        rcases eq_or_lt_of_le (hp0 ST.1) with h | h
        · exact absurd (by dsimp [P]; rw [← h, zero_mul]) hP0
        · exact h
      have hr_pos := hr_pos_of ST hP_pos
      have hw_ne : ∀ i ∈ (Finset.univ : Finset (Fin n)), w i (decide (i ∈ ST.1)) (decide (i ∈ ST.2)) ≠ 0 :=
        fun i _ => (hw_pos_of ST hp1_pos i).ne'
      dsimp [Q]
      rw [Real.log_mul hr_pos.ne' (Finset.prod_ne_zero_iff.mpr hw_ne),
        Real.log_prod hw_ne, mul_add, Finset.mul_sum]
    have hr_part : -(∑ ST : Finset (Fin n) × Finset (Fin n), P ST * Real.log (r (ST.1 ∆ ST.2))) =
        ∑ U, Real.negMulLog (r U) := by
      dsimp [P]; rw [Fintype.sum_prod_type]
      have hre : ∑ S : Finset (Fin n), ∑ T : Finset (Fin n), p S * p T * Real.log (r (S ∆ T)) =
          ∑ S : Finset (Fin n), ∑ U : Finset (Fin n), p S * p (S ∆ U) * Real.log (r U) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        exact Finset.sum_bij (fun T _ => S ∆ T) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congrArg (S ∆ ·) h; simpa using this)
          (fun U _ => ⟨S ∆ U, Finset.mem_univ _, by simp⟩) (fun T _ => by simp)
      rw [hre, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_mul]; simp only [Real.negMulLog]; dsimp [r]; ring
    have hw_part : ∀ i : Fin n,
        -(∑ ST : Finset (Fin n) × Finset (Fin n),
          P ST * Real.log (w i (decide (i ∈ ST.1)) (decide (i ∈ ST.2)))) =
        2 * h2 (q i) - h2 (2 * q i - 2 * q i ^ 2) := fun i => by
      have hcomp : ∑ S : Finset (Fin n) with i ∉ S, p S = 1 - q i := by
        have hsp := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin n))) (fun S => i ∈ S) p
        dsimp [q]; linarith
      have h4split : ∑ ST : Finset (Fin n) × Finset (Fin n),
            P ST * Real.log (w i (decide (i ∈ ST.1)) (decide (i ∈ ST.2))) =
          q i ^ 2 * Real.log (w i true true) +
          q i * (1 - q i) * Real.log (w i true false) +
          (1 - q i) * q i * Real.log (w i false true) +
          (1 - q i) ^ 2 * Real.log (w i false false) := by
        dsimp [P]; rw [Fintype.sum_prod_type]
        have hS := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S)
          (fun S => ∑ T : Finset (Fin n), p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))))).symm
        rw [hS]
        have hT1 : ∑ S with i ∈ S, ∑ T : Finset (Fin n),
              p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
            q i ^ 2 * Real.log (w i true true) + q i * (1 - q i) * Real.log (w i true false) := by
          have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
              ∑ T : Finset (Fin n), p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
              p S * (q i * Real.log (w i true true) + (1 - q i) * Real.log (w i true false)) := fun S hS => by
            have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => i ∈ T)]
            have ha : ∑ T with i ∈ T, p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                p S * (q i * Real.log (w i true true)) := by
              have hc : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T),
                  p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                  p S * Real.log (w i true true) * p T := fun T hT => by
                simp [hiS, (Finset.mem_filter.mp hT).2]; ring
              rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]; dsimp [q]; ring
            have hb : ∑ T with i ∉ T, p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                p S * ((1 - q i) * Real.log (w i true false)) := by
              have hc : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
                  p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                  p S * Real.log (w i true false) * p T := fun T hT => by
                simp [hiS, (Finset.mem_filter.mp hT).2]; ring
              rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hcomp]; ring
            rw [ha, hb]; ring
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]; dsimp [q]; ring
        have hT2 : ∑ S with i ∉ S, ∑ T : Finset (Fin n),
              p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
            (1 - q i) * q i * Real.log (w i false true) + (1 - q i) ^ 2 * Real.log (w i false false) := by
          have h1 : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
              ∑ T : Finset (Fin n), p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
              p S * (q i * Real.log (w i false true) + (1 - q i) * Real.log (w i false false)) := fun S hS => by
            have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => i ∈ T)]
            have ha : ∑ T with i ∈ T, p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                p S * (q i * Real.log (w i false true)) := by
              have hc : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T),
                  p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                  p S * Real.log (w i false true) * p T := fun T hT => by
                simp [hiS, (Finset.mem_filter.mp hT).2]; ring
              rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]; dsimp [q]; ring
            have hb : ∑ T with i ∉ T, p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                p S * ((1 - q i) * Real.log (w i false false)) := by
              have hc : ∀ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
                  p S * p T * Real.log (w i (decide (i ∈ S)) (decide (i ∈ T))) =
                  p S * Real.log (w i false false) * p T := fun T hT => by
                simp [hiS, (Finset.mem_filter.mp hT).2]; ring
              rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hcomp]; ring
            rw [ha, hb]; ring
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hcomp]; ring
        rw [hT1, hT2]; ring
      rw [h4split]; dsimp [w, h2]; simp only [Real.negMulLog]
      set qi := q i
      have hd_eq : 1 - (2 * qi - 2 * qi ^ 2) = qi ^ 2 + (1 - qi) ^ 2 := by ring
      have hd_ne : qi ^ 2 + (1 - qi) ^ 2 ≠ 0 := (hden_pos i).ne'
      rw [hd_eq, one_div, Real.log_inv]
      by_cases hq_0 : qi = 0
      · simp [hq_0]
      · by_cases hq_1 : qi = 1
        · simp [hq_1]
        · have h1m_ne : 1 - qi ≠ 0 := sub_ne_zero.mpr (Ne.symm hq_1)
          have h2q : 2 * qi - 2 * qi ^ 2 = 2 * qi * (1 - qi) := by ring
          rw [h2q, Real.log_mul (mul_ne_zero (by norm_num) hq_0) h1m_ne,
            Real.log_mul (by norm_num) hq_0,
            Real.log_div (pow_ne_zero 2 hq_0) hd_ne,
            Real.log_div (pow_ne_zero 2 h1m_ne) hd_ne,
            Real.log_pow, Real.log_pow]
          push_cast; ring
    rw [hsplit, neg_add, hr_part, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ => hw_part i
  rw [Finset.sum_sub_distrib] at hgibbs
  linarith [hgibbs, hsumP, hsumQ]

/-- **Theorem 2 (`MDE-1` / Cold-Reader Thm A)**: Sharp complex Shift-Peeling ceiling. -/
private theorem thm2_mde1 {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : avg (fun x => ‖f x‖ ^ 2) = 1) :
    let s (z : Fin n → Bool) := f * star ∘ f ∘ (· ∆ z)
    let j (i : Fin n) := ∑ S : Finset (Fin n) with i ∈ S, Pc f S
    ∑ U : Finset (Fin n), Real.negMulLog (avg fun z => Pc (s z) U) ≤
      avg (fun z => ∑ U : Finset (Fin n), Real.negMulLog (Pc (s z) U)) +
        ∑ i : Fin n, (h2 (2 * j i - 2 * j i ^ 2) - h2 (4 * j i - 4 * j i ^ 2) / 2) ∧
    2 * ∑ U : Finset (Fin n), Real.negMulLog (Pc f U) ≤
      avg (fun z => ∑ U : Finset (Fin n), Real.negMulLog (Pc (s z) U)) +
        ∑ i : Fin n, (2 * h2 (j i) - h2 (4 * j i - 4 * j i ^ 2) / 2) := by
  intro s j
  have hs_eq : ∀ z : Fin n → Bool, s z = fun x => f x * starRingEnd ℂ (f (x ∆ z)) := fun z => rfl
  let hU : Finset (Fin n) → (Fin n → Bool) → ℂ := fun U z => fhc (s z) U
  have hPc_sum : ∑ S : Finset (Fin n), Pc f S = 1 := by
    rw [parseval_complex f, hf]
  have havg_Pc : ∀ U : Finset (Fin n), avg (fun z => Pc (s z) U) =
      ∑ T : Finset (Fin n), Pc f T * Pc f (T ∆ U) := fun U => by
    have hpar := parseval_complex (hU U)
    have hlhs : avg (fun z => ‖hU U z‖ ^ 2) = avg (fun z => Pc (s z) U) := rfl
    rw [← hlhs, ← hpar]
    have hR : ∀ R : Finset (Fin n), Pc (hU U) R = Pc f (R ∆ U) * Pc f R := fun R => by
      unfold Pc; dsimp [hU]; simp_rw [hs_eq]
      rw [fhc_hU_coeff, norm_mul, mul_pow, Complex.norm_conj]
    simp_rw [hR]
    exact Finset.sum_bij (fun R _ => R ∆ U) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by have := congrArg (· ∆ U) h; simpa using this)
      (fun T _ => ⟨T ∆ U, Finset.mem_univ _, by simp⟩)
      (fun R _ => by simp)
  have htens : ∑ U : Finset (Fin n), Real.negMulLog (avg fun z => Pc (s z) U) -
      avg (fun z => ∑ U : Finset (Fin n), Real.negMulLog (Pc (s z) U)) ≤
      ∑ i : Fin n, ∑ U : Finset (Fin n), avg (fun z =>
        Real.negMulLog ((Pc (s z) U + Pc (s (fl z i)) U) / 2) -
          (Real.negMulLog (Pc (s z) U) + Real.negMulLog (Pc (s (fl z i)) U)) / 2) := by
    rw [avg_sum, ← Finset.sum_sub_distrib, Finset.sum_comm]
    exact Finset.sum_le_sum fun U _ => ent_tensorize n (fun z => Pc (s z) U) (fun z => sq_nonneg _)
  have hcoord : ∀ i : Fin n,
      ∑ U : Finset (Fin n), avg (fun z =>
        Real.negMulLog ((Pc (s z) U + Pc (s (fl z i)) U) / 2) -
          (Real.negMulLog (Pc (s z) U) + Real.negMulLog (Pc (s (fl z i)) U)) / 2) ≤
      h2 (2 * j i - 2 * j i ^ 2) - h2 (4 * j i - 4 * j i ^ 2) / 2 := fun i => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Fin n) => i ∈ U)]
    have hA : ∑ U with i ∈ U, avg (fun z =>
          Real.negMulLog ((Pc (s z) U + Pc (s (fl z i)) U) / 2) -
            (Real.negMulLog (Pc (s z) U) + Real.negMulLog (Pc (s (fl z i)) U)) / 2) ≤
        2 * Real.log 2 * (j i * (1 - j i)) := by
      have hpt_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          Real.negMulLog ((a + b) / 2) - (Real.negMulLog a + Real.negMulLog b) / 2 ≤
            ((a + b) / 2) * Real.log 2 := fun a b ha hb => by
        by_cases hab : a + b = 0
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          simp [ha0, hb0, Real.negMulLog]
        · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
          simp only [Real.negMulLog]
          rw [Real.log_div hab_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
          have ha_log : a * Real.log a ≤ a * Real.log (a + b) := by
            rcases eq_or_lt_of_le ha with rfl | ha_pos
            · simp
            · exact mul_le_mul_of_nonneg_left (Real.log_le_log ha_pos (by linarith)) ha_pos.le
          have hb_log : b * Real.log b ≤ b * Real.log (a + b) := by
            rcases eq_or_lt_of_le hb with rfl | hb_pos
            · simp
            · exact mul_le_mul_of_nonneg_left (Real.log_le_log hb_pos (by linarith)) hb_pos.le
          linarith
      have hle1 : ∑ U with i ∈ U, avg (fun z =>
            Real.negMulLog ((Pc (s z) U + Pc (s (fl z i)) U) / 2) -
              (Real.negMulLog (Pc (s z) U) + Real.negMulLog (Pc (s (fl z i)) U)) / 2) ≤
          Real.log 2 * ∑ U with i ∈ U, avg (fun z => Pc (s z) U) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun U _ => ?_
        have hfl : avg (fun z => Pc (s (fl z i)) U) = avg (fun z => Pc (s z) U) :=
          avg_flip i (fun z => Pc (s z) U)
        have havg_mid : avg (fun z => ((Pc (s z) U + Pc (s (fl z i)) U) / 2) * Real.log 2) =
            Real.log 2 * avg (fun z => Pc (s z) U) := by
          have h1 : avg (fun z => ((Pc (s z) U + Pc (s (fl z i)) U) / 2) * Real.log 2) =
              (Real.log 2 / 2) * (avg (fun z => Pc (s z) U) + avg (fun z => Pc (s (fl z i)) U)) := by
            rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun z => by ring)
          rw [hfl] at h1; linarith
        rw [← havg_mid]
        exact avg_mono fun z => hpt_le _ _ (sq_nonneg _) (sq_nonneg _)
      have hsum_in : ∑ U with i ∈ U, avg (fun z => Pc (s z) U) = 2 * (j i * (1 - j i)) := by
        simp_rw [havg_Pc]
        rw [Finset.sum_comm]
        have hcomp : ∑ S : Finset (Fin n) with i ∉ S, Pc f S = 1 - j i := by
          have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S) (Pc f)
          dsimp [j]; linarith
        have hT : ∀ T : Finset (Fin n),
            ∑ U with i ∈ U, Pc f T * Pc f (T ∆ U) =
              if i ∈ T then Pc f T * (1 - j i) else Pc f T * j i := fun T => by
          rw [← Finset.mul_sum]
          by_cases hiT : i ∈ T
          · rw [if_pos hiT]; congr 1
            rw [← hcomp]
            exact Finset.sum_bij (fun U _ => T ∆ U)
              (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hU).2; simp [Finset.mem_symmDiff, hiT, this]⟩)
              (fun a _ b _ h => by have := congrArg (T ∆ ·) h; simpa using this)
              (fun S hS => ⟨T ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hS).2; simp [Finset.mem_symmDiff, hiT, this]⟩, by simp⟩)
              (fun _ _ => rfl)
          · rw [if_neg hiT]; congr 1
            dsimp [j]
            exact Finset.sum_bij (fun U _ => T ∆ U)
              (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hU).2; simp [Finset.mem_symmDiff, hiT, this]⟩)
              (fun a _ b _ h => by have := congrArg (T ∆ ·) h; simpa using this)
              (fun S hS => ⟨T ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := (Finset.mem_filter.mp hS).2; simp [Finset.mem_symmDiff, hiT, this]⟩, by simp⟩)
              (fun _ _ => rfl)
        simp_rw [hT, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin n) => i ∈ T)]
        have h1 : ∑ T with i ∈ T, (if i ∈ T then Pc f T * (1 - j i) else Pc f T * j i) = j i * (1 - j i) := by
          rw [Finset.sum_congr rfl fun T hT => if_pos (Finset.mem_filter.mp hT).2, ← Finset.sum_mul]
        have h2' : ∑ T with i ∉ T, (if i ∈ T then Pc f T * (1 - j i) else Pc f T * j i) = (1 - j i) * j i := by
          rw [Finset.sum_congr rfl fun T hT => if_neg (Finset.mem_filter.mp hT).2, ← Finset.sum_mul, hcomp]
        rw [h1, h2']; ring
      rw [hsum_in] at hle1; linarith
    have hB : ∑ U with i ∉ U, avg (fun z =>
          Real.negMulLog ((Pc (s z) U + Pc (s (fl z i)) U) / 2) -
            (Real.negMulLog (Pc (s z) U) + Real.negMulLog (Pc (s (fl z i)) U)) / 2) ≤
        Fpersp ((1 - j i) ^ 2) (j i ^ 2) := by
      let α : Finset (Fin n) → (Fin n → Bool) → ℂ := fun U z => (hU U z + hU U (fl z i)) / 2
      let β : Finset (Fin n) → (Fin n → Bool) → ℂ := fun U z => (hU U z - hU U (fl z i)) / 2
      have hpt : ∀ U z,
          Real.negMulLog ((Pc (s z) U + Pc (s (fl z i)) U) / 2) -
            (Real.negMulLog (Pc (s z) U) + Real.negMulLog (Pc (s (fl z i)) U)) / 2 ≤
          Fpersp (‖α U z‖ ^ 2) (‖β U z‖ ^ 2) := fun U z => by
        have h1 : α U z + β U z = hU U z := by dsimp [α, β]; ring
        have h2' : α U z - β U z = hU U (fl z i) := by dsimp [α, β]; ring
        have h := ent_bit_le_Fpersp (α U z) (β U z)
        rw [h1, h2'] at h; exact h
      have hle1 : ∑ U with i ∉ U, avg (fun z =>
            Real.negMulLog ((Pc (s z) U + Pc (s (fl z i)) U) / 2) -
              (Real.negMulLog (Pc (s z) U) + Real.negMulLog (Pc (s (fl z i)) U)) / 2) ≤
          ∑ p ∈ (Finset.univ.filter (fun U : Finset (Fin n) => i ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)),
            ((2 : ℝ)⁻¹ ^ n) * Fpersp (‖α p.1 p.2‖ ^ 2) (‖β p.1 p.2‖ ^ 2) := by
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun U _ => ?_
        unfold avg; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt U z) (by positivity)
      have hjens := Fpersp_concave_sum
        ((Finset.univ.filter (fun U : Finset (Fin n) => i ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)))
        (fun _ => (2 : ℝ)⁻¹ ^ n) (fun p => ‖α p.1 p.2‖ ^ 2) (fun p => ‖β p.1 p.2‖ ^ 2)
        (fun _ _ => by positivity) (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
      have hcomp : ∑ S : Finset (Fin n) with i ∉ S, Pc f S = 1 - j i := by
        have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S) (Pc f)
        dsimp [j]; linarith
      have hsum_α : ∑ p ∈ (Finset.univ.filter (fun U : Finset (Fin n) => i ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)),
            (2 : ℝ)⁻¹ ^ n * ‖α p.1 p.2‖ ^ 2 = (1 - j i) ^ 2 := by
        rw [Finset.sum_product]
        have hU_α : ∀ U : Finset (Fin n), ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * ‖α U z‖ ^ 2 =
            ∑ R : Finset (Fin n) with i ∉ R, Pc f (R ∆ U) * Pc f R := fun U => by
          rw [← Finset.mul_sum]
          change avg (fun z => ‖α U z‖ ^ 2) = _
          rw [← parseval_complex (α U)]
          have hfhc_α : ∀ R : Finset (Fin n), fhc (α U) R =
              if i ∈ R then 0 else fhc (hU U) R := fun R => by
            have h1 : α U = fun z => ((1 / 2 : ℝ) : ℂ) * (hU U z + hU U (fl z i)) := by
              ext z; dsimp [α]; push_cast; ring
            rw [h1, fhc_const_mul, fhc_add, fhc_fl]
            by_cases hiR : i ∈ R <;> simp [hiR]; ring
          have hPc_α : ∀ R : Finset (Fin n), Pc (α U) R =
              if i ∉ R then Pc f (R ∆ U) * Pc f R else 0 := fun R => by
            unfold Pc; rw [hfhc_α R]
            by_cases hiR : i ∈ R
            · simp [hiR]
            · simp only [hiR, ite_false, not_false_eq_true, ite_true]
              dsimp [hU]; simp_rw [hs_eq]; rw [fhc_hU_coeff, norm_mul, mul_pow, Complex.norm_conj]
          simp_rw [hPc_α, ← Finset.sum_filter]
        simp_rw [hU_α]; rw [Finset.sum_comm]
        have hR : ∀ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => i ∉ R),
            ∑ U with i ∉ U, Pc f (R ∆ U) * Pc f R = (1 - j i) * Pc f R := fun R hR => by
          have hiR : i ∉ R := (Finset.mem_filter.mp hR).2
          rw [← Finset.sum_mul, ← hcomp]; congr 1
          exact Finset.sum_bij (fun U _ => R ∆ U)
            (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hU).2; simp [Finset.mem_symmDiff, hiR, this]⟩)
            (fun a _ b _ h => by have := congrArg (R ∆ ·) h; simpa using this)
            (fun S hS => ⟨R ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hS).2; simp [Finset.mem_symmDiff, hiR, this]⟩, by simp⟩)
            (fun _ _ => rfl)
        rw [Finset.sum_congr rfl hR, ← Finset.mul_sum, hcomp, sq]
      have hsum_β : ∑ p ∈ (Finset.univ.filter (fun U : Finset (Fin n) => i ∉ U)) ×ˢ (Finset.univ : Finset (Fin n → Bool)),
            (2 : ℝ)⁻¹ ^ n * ‖β p.1 p.2‖ ^ 2 = j i ^ 2 := by
        rw [Finset.sum_product]
        have hU_β : ∀ U : Finset (Fin n), ∑ z : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * ‖β U z‖ ^ 2 =
            ∑ R : Finset (Fin n) with i ∈ R, Pc f (R ∆ U) * Pc f R := fun U => by
          rw [← Finset.mul_sum]
          change avg (fun z => ‖β U z‖ ^ 2) = _
          rw [← parseval_complex (β U)]
          have hβ_eq : β U = lc (hU U) i := rfl
          have hPc_β : ∀ R : Finset (Fin n), Pc (β U) R =
              if i ∈ R then Pc f (R ∆ U) * Pc f R else 0 := fun R => by
            unfold Pc; rw [hβ_eq, fhc_lc]
            by_cases hiR : i ∈ R
            · simp only [hiR, ite_true]
              dsimp [hU]; simp_rw [hs_eq]; rw [fhc_hU_coeff, norm_mul, mul_pow, Complex.norm_conj]
            · simp [hiR]
          simp_rw [hPc_β, ← Finset.sum_filter]
        simp_rw [hU_β]; rw [Finset.sum_comm]
        have hR : ∀ R ∈ Finset.univ.filter (fun R : Finset (Fin n) => i ∈ R),
            ∑ U with i ∉ U, Pc f (R ∆ U) * Pc f R = j i * Pc f R := fun R hR => by
          have hiR : i ∈ R := (Finset.mem_filter.mp hR).2
          rw [← Finset.sum_mul]; congr 1; dsimp [j]
          exact Finset.sum_bij (fun U _ => R ∆ U)
            (fun U hU => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hU).2; simp [Finset.mem_symmDiff, hiR, this]⟩)
            (fun a _ b _ h => by have := congrArg (R ∆ ·) h; simpa using this)
            (fun S hS => ⟨R ∆ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hS).2; simp [Finset.mem_symmDiff, hiR, this]⟩, by simp⟩)
            (fun _ _ => rfl)
        rw [Finset.sum_congr rfl hR, ← Finset.mul_sum, sq]
      rw [hsum_α, hsum_β] at hjens
      exact hle1.trans hjens
    have hAB_id : 2 * Real.log 2 * (j i * (1 - j i)) + Fpersp ((1 - j i) ^ 2) (j i ^ 2) =
        h2 (2 * j i - 2 * j i ^ 2) - h2 (4 * j i - 4 * j i ^ 2) / 2 := by
      set q := j i
      have hq0 : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hq1 : q ≤ 1 := by
        rw [← hPc_sum]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      set A := (1 - q) ^ 2 + q ^ 2
      have hA_pos : 0 < A := by dsimp [A]; nlinarith [sq_nonneg (2 * q - 1)]
      have hA_eq : A = 1 - (2 * q - 2 * q ^ 2) := by dsimp [A]; ring
      unfold Fpersp gphi; rw [if_neg hA_pos.ne']
      have hrad : 2 * Real.sqrt (q ^ 2 / A - (q ^ 2 / A) ^ 2) = 2 * q * (1 - q) / A := by
        have h1 : q ^ 2 / A - (q ^ 2 / A) ^ 2 = (q * (1 - q) / A) ^ 2 := by
          dsimp [A]; field_simp [hA_pos.ne']; ring
        rw [h1, Real.sqrt_sq (div_nonneg (mul_nonneg hq0 (by linarith)) hA_pos.le)]; ring
      rw [hrad]
      have h1p : 1 + 2 * q * (1 - q) / A = 1 / A := by
        field_simp [hA_pos.ne']; dsimp [A]; ring
      have h1m : 1 - 2 * q * (1 - q) / A = (1 - (4 * q - 4 * q ^ 2)) / A := by
        field_simp [hA_pos.ne']; dsimp [A]; ring
      rw [h1p, h1m]; unfold h2; simp only [Real.negMulLog]
      rw [one_div, Real.log_inv]
      by_cases hq_half : q = 1 / 2
      · rw [hq_half]; dsimp [A]; rw [hq_half]; norm_num; simp only [one_div, Real.log_inv]; ring
      · have h1m4_pos : 0 < 1 - (4 * q - 4 * q ^ 2) := by
          have : 2 * q - 1 ≠ 0 := by intro h; apply hq_half; linarith
          nlinarith [sq_pos_of_ne_zero this]
        rw [Real.log_div h1m4_pos.ne' hA_pos.ne']
        by_cases hq_0 : q = 0
        · rw [hq_0]; dsimp [A]; rw [hq_0]; simp
        · by_cases hq_1 : q = 1
          · rw [hq_1]; dsimp [A]; rw [hq_1]; simp
          · have h2q_pos : 0 < 2 * q - 2 * q ^ 2 := by
              nlinarith [lt_of_le_of_ne hq0 (Ne.symm hq_0), lt_of_le_of_ne hq1 hq_1]
            have h4q : 4 * q - 4 * q ^ 2 = 2 * (2 * q - 2 * q ^ 2) := by ring
            have h4q_eq : 1 - 2 * (2 * q - 2 * q ^ 2) = 1 - (4 * q - 4 * q ^ 2) := by ring
            rw [h4q, Real.log_mul (by norm_num) h2q_pos.ne', h4q_eq, ← hA_eq]
            field_simp [hA_pos.ne']; dsimp [A]; ring
    linarith
  have hE_bound : ∑ U : Finset (Fin n), Real.negMulLog (avg fun z => Pc (s z) U) ≤
      avg (fun z => ∑ U : Finset (Fin n), Real.negMulLog (Pc (s z) U)) +
        ∑ i : Fin n, (h2 (2 * j i - 2 * j i ^ 2) - h2 (4 * j i - 4 * j i ^ 2) / 2) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    linarith
  have hpock := pocket_lemma2 (Pc f) (fun _ => sq_nonneg _) hPc_sum
  dsimp only at hpock
  have hr_eq : ∑ U : Finset (Fin n), Real.negMulLog (avg fun z => Pc (s z) U) =
      ∑ U : Finset (Fin n), Real.negMulLog (∑ T : Finset (Fin n), Pc f T * Pc f (T ∆ U)) :=
    Finset.sum_congr rfl fun U _ => by rw [havg_Pc U]
  have hC_sum : (∑ i : Fin n, (2 * h2 (j i) - h2 (2 * j i - 2 * j i ^ 2))) +
      (∑ i : Fin n, (h2 (2 * j i - 2 * j i ^ 2) - h2 (4 * j i - 4 * j i ^ 2) / 2)) =
      ∑ i : Fin n, (2 * h2 (j i) - h2 (4 * j i - 4 * j i ^ 2) / 2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  exact ⟨hE_bound, by linarith⟩

end OMA.FEIR31H1

/-- **Complete unconditional proof of `OMA.R_wpc_entropy_influence_conjecture_R31.H1`**. -/
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R31.H1 := by
  refine ⟨fun q hq0 hq1 => ⟨OMA.FEIR31H1.gphi_le_quad hq0 hq1,
      OMA.FEIR31H1.E1_le_154 hq0 hq1, OMA.FEIR31H1.C1_le_338 hq0 hq1⟩,
    fun n f hf => OMA.FEIR31H1.thm2_mde1 f hf⟩
