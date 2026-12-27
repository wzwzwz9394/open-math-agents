import OMAReductions.R_wpc_entropy_influence_conjecture_R32

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R32.H1`

We prove the Phase-63 pure finite-sum Polar–Mehler & `{0} ∪ S^1` Disk Bridge theorem package
bundled in `OMA.R_wpc_entropy_influence_conjecture_R32.H1` (with zero `MeasureTheory` and zero
integrals):

1. **Real disk `20 M^2` energy squaring (`2B.1`)**:
   for real-valued `f : (Fin n → Bool) → ℂ`,
   `∑ S, |S|^2 P(f^2, S) ≤ 20 ‖f‖^2 ∑ S, |S|^2 P(f, S)`.
2. **Sharpened discrete-only `S^1` Polar–Mehler (`3A`)**:
   for `S^1`-valued `f`, `M(f) ≤ 21 I(f)` and factorial gap `≤ 22 I(f)` via Markov variance
   domination.
3. **6-line universal `{0} ∪ S^1` discrete lazy-walk disk bridge (`2A`)**:
   exact `L^1` boundary identity `∑ |n w - ∑ w_j| = 2 ∑ w D f` and
   `∑_{r=1}^{2n} A(‖Q^r w‖ D(Q^r f) - w D f) / r ≤ 8 √2 I(f)`.
4. **Pure `O(I)` lazy-walk Polar–Mehler (`2B.3`)**:
   `M(f) ≤ 35 I(f)` on `{0} ∪ S^1` and `M(f) ≤ 29 I(f)` on real `{-1, 0, +1}`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR32H1

open OMA.S_wpc_entropy_influence_conjecture Finset
open scoped Nat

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

private noncomputable def mc {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n)
    (x : Fin n → Bool) : ℂ :=
  (g x + g (fl x i)) / 2

private lemma fl_invol {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]

private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x :=
  fl_invol i x

private lemma fl_comm {n : ℕ} (x : Fin n → Bool) (i j : Fin n) :
    fl (fl x i) j = fl (fl x j) i := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext k
    by_cases hki : k = i
    · subst hki; simp [fl, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [fl, Ne.symm hij]
      · simp [fl, hki, hkj]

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

private lemma avg_nonneg {n : ℕ} {g : (Fin n → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hg x)

private lemma avg_mono {n : ℕ} {g h : (Fin n → Bool) → ℝ} (hgh : ∀ x, g x ≤ h x) :
    avg g ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x) (by positivity)

private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  simp only [avg, Finset.mul_sum]; rw [Finset.sum_comm]

private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (fl x i)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (fl_invol i).toPerm g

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

private lemma fhc_sub {n : ℕ} (g h : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    fhc (fun x => g x - h x) S = fhc g S - fhc h S := by
  unfold fhc; simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]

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

private lemma fhc_sum_lc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    fhc (fun x => ∑ j, lc g j x) S = (S.card : ℂ) * fhc g S := by
  have hlin : fhc (fun x => ∑ j, lc g j x) S = ∑ j : Fin n, fhc (lc g j) S := by
    unfold fhc
    rw [← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hlin]; simp_rw [fhc_lc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private lemma avg_norm_lc_sq {n : ℕ} (g : (Fin n → Bool) → ℂ) (i : Fin n) :
    avg (fun x => ‖lc g i x‖ ^ 2) = ∑ S : Finset (Fin n) with i ∈ S, Pc g S := by
  rw [← parseval_complex (lc g i)]
  have hterm : ∀ S : Finset (Fin n), Pc (lc g i) S = if i ∈ S then Pc g S else 0 := fun S => by
    unfold Pc; rw [fhc_lc]; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [hterm, Finset.sum_filter]

private lemma sum_avg_norm_lc_sq {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    ∑ i : Fin n, avg (fun x => ‖lc g i x‖ ^ 2) = ∑ S : Finset (Fin n), (S.card : ℝ) * Pc g S := by
  simp_rw [avg_norm_lc_sq, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

private lemma avg_norm_lap_sq {n : ℕ} (g : (Fin n → Bool) → ℂ) :
    avg (fun x => ‖∑ j, lc g j x‖ ^ 2) = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc g S := by
  rw [← parseval_complex (fun x => ∑ j, lc g j x)]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold Pc; rw [fhc_sum_lc, norm_mul, Complex.norm_natCast, mul_pow]

private lemma avg_mul_le_sqrt_mul_sqrt {m : ℕ} (u v : (Fin m → Bool) → ℝ) :
    avg (fun y => u y * v y) ≤
      Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2)) := by
  have hu : 0 ≤ avg (fun y => u y ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hv : 0 ≤ avg (fun y => v y ^ 2) := avg_nonneg fun _ => sq_nonneg _
  have hcs : avg (fun y => u y * v y) ^ 2 ≤ avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
    unfold avg
    have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m → Bool)) u v
    rw [mul_pow, show ((2 : ℝ)⁻¹ ^ m * ∑ x, u x ^ 2) * ((2 : ℝ)⁻¹ ^ m * ∑ x, v x ^ 2) =
      ((2 : ℝ)⁻¹ ^ m) ^ 2 * ((∑ x, u x ^ 2) * ∑ x, v x ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hsq : (Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2))) ^ 2 =
      avg (fun y => u y ^ 2) * avg (fun y => v y ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  have hp : 0 ≤ Real.sqrt (avg (fun y => u y ^ 2)) * Real.sqrt (avg (fun y => v y ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-! ### Part 1: Sharpened Disk `52 M^2` Energy Squaring & Pure Finite-Sum `O(I)` Polar–Mehler (`C1` Step 2 & `C2`) -/

private lemma avg_real_lap_symm {n : ℕ} (p q : (Fin n → Bool) → ℝ) (j : Fin n) :
    avg (fun x => p x * ((q x - q (fl x j)) / 2)) =
      avg (fun x => ((p x - p (fl x j)) / 2) * ((q x - q (fl x j)) / 2)) := by
  have h1 := avg_flip j (fun x => p x * ((q x - q (fl x j)) / 2))
  simp_rw [fl_fl] at h1
  have hadd : avg (fun x => p x * ((q x - q (fl x j)) / 2)) +
      avg (fun x => p (fl x j) * ((q (fl x j) - q x) / 2)) =
      2 * avg (fun x => ((p x - p (fl x j)) / 2) * ((q x - q (fl x j)) / 2)) := by
    rw [← avg_add, ← avg_const_mul]
    exact congrArg avg (funext fun x => by ring)
  linarith

private lemma avg_complex_lc_symm {n : ℕ} (u v : (Fin n → Bool) → ℂ) (j : Fin n) :
    avg (fun x => (u x * lc v j x).re) = avg (fun x => (lc u j x * lc v j x).re) := by
  have h1 := avg_flip j (fun x => (u x * lc v j x).re)
  have hfl : ∀ x, lc v j (fl x j) = -lc v j x := fun x => by
    unfold lc; rw [fl_fl]; ring
  simp_rw [hfl] at h1
  have hadd : avg (fun x => (u x * lc v j x).re) + avg (fun x => (u (fl x j) * -lc v j x).re) =
      2 * avg (fun x => (lc u j x * lc v j x).re) := by
    rw [← avg_add, ← avg_const_mul]
    refine congrArg avg (funext fun x => ?_)
    have hc : u x * lc v j x + u (fl x j) * -lc v j x = 2 * (lc u j x * lc v j x) := by
      unfold lc; ring
    have hre := congrArg Complex.re hc
    simpa [Complex.add_re, Complex.mul_re] using hre
  linarith

private lemma grad_mixed_cs {n : ℕ} (v : (Fin n → Bool) → ℂ) :
    ∑ j : Fin n, avg (fun x => ∑ k ∈ Finset.univ.erase j,
        (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖) ≤
      Real.sqrt (avg (fun x => (∑ j : Fin n, ‖lc v j x‖ ^ 2) ^ 2)) *
        Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
  let g : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin n, ‖lc v j x‖ ^ 2
  let S_idx : Finset ((Fin n → Bool) × Fin n × Fin n) :=
    Finset.univ.filter fun p => p.2.2 ≠ p.2.1
  let aF : (Fin n → Bool) × Fin n × Fin n → ℝ :=
    fun p => ‖lc v p.2.1 p.1‖ * ‖mc (lc v p.2.2) p.2.1 p.1‖
  let bF : (Fin n → Bool) × Fin n × Fin n → ℝ :=
    fun p => ‖lc (lc v p.2.2) p.2.1 p.1‖
  have hrewrite : ∑ j : Fin n, avg (fun x => ∑ k ∈ Finset.univ.erase j,
        (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖) =
      (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p := by
    unfold avg; rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    have hprod : ∑ p ∈ S_idx, aF p * bF p =
        ∑ x : Fin n → Bool, ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖ := by
      dsimp [S_idx, aF, bF]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    rw [hprod]
  rw [hrewrite]
  have hcs : ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p) ^ 2 ≤
      ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2) * ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S_idx aF bF
    rw [mul_pow, show ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2) * ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2) =
      ((2 : ℝ)⁻¹ ^ n) ^ 2 * ((∑ p ∈ S_idx, aF p ^ 2) * ∑ p ∈ S_idx, bF p ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hfac1 : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2 ≤ avg (fun x => g x ^ 2) := by
    have hre : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p ^ 2 =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j,
          avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2) := by
      dsimp [S_idx, aF]; unfold avg; simp_rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have hif : ∀ k : Fin n,
          (∑ x : Fin n → Bool, if k ≠ j then (‖lc v j x‖ * ‖mc (lc v k) j x‖) ^ 2 else 0) =
          if k ≠ j then ∑ x : Fin n → Bool, ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2 else 0 := fun k => by
        by_cases hkj : k ≠ j
        · rw [if_pos hkj]; simp only [if_pos hkj, mul_pow]
        · rw [if_neg hkj]; simp [hkj]
      simp_rw [hif, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    rw [hre]
    have hjk : ∀ j k : Fin n,
        avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2) ≤
        avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) := fun j k => by
      have hpara : ∀ x, ‖mc (lc v k) j x‖ ^ 2 ≤ (‖lc v k x‖ ^ 2 + ‖lc v k (fl x j)‖ ^ 2) / 2 := fun x => by
        unfold mc; rw [norm_div, Complex.norm_ofNat, div_pow]
        have h := norm_add_le (lc v k x) (lc v k (fl x j))
        have h1 : (‖lc v k x‖ + ‖lc v k (fl x j)‖) ^ 2 ≤ 2 * (‖lc v k x‖ ^ 2 + ‖lc v k (fl x j)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖lc v k x‖ - ‖lc v k (fl x j)‖)]
        have h2 : ‖lc v k x + lc v k (fl x j)‖ ^ 2 ≤ (‖lc v k x‖ + ‖lc v k (fl x j)‖) ^ 2 := by
          nlinarith [norm_nonneg (lc v k x + lc v k (fl x j))]
        linarith
      have hsym : avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) =
          avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) := by
        rw [← avg_flip j (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2)]
        refine congrArg avg (funext fun x => ?_)
        rw [fl_fl]
        have hself : ‖lc v j (fl x j)‖ = ‖lc v j x‖ := by
          unfold lc; rw [fl_fl, show (v (fl x j) - v x) / 2 = -((v x - v (fl x j)) / 2) by ring, norm_neg]
        rw [hself]
      calc avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2)
          ≤ avg (fun x => (‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2 + ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) / 2) := by
            refine avg_mono fun x => ?_
            have := mul_le_mul_of_nonneg_left (hpara x) (sq_nonneg ‖lc v j x‖); linarith
        _ = (avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) +
             avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2)) / 2 := by
            rw [show avg (fun x => (‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2 + ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) / 2) =
              (1 / 2 : ℝ) * avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2 + ‖lc v j x‖ ^ 2 * ‖lc v k (fl x j)‖ ^ 2) by
              rw [← avg_const_mul]; exact congrArg avg (funext fun x => by ring), avg_add]; ring
        _ = avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) := by rw [hsym]; ring
    calc ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, avg (fun x => ‖lc v j x‖ ^ 2 * ‖mc (lc v k) j x‖ ^ 2)
        ≤ ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hjk j k
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, avg (fun x => ‖lc v j x‖ ^ 2 * ‖lc v k x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun k _ _ => avg_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = avg (fun x => g x ^ 2) := by
          simp_rw [← avg_sum]; refine congrArg avg (funext fun x => ?_)
          dsimp [g]; rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hfac2 : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2 ≤ avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) := by
    have hre : (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2 =
        ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, avg (fun x => ‖lc (lc v k) j x‖ ^ 2) := by
      dsimp [S_idx, bF]; unfold avg; simp_rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      have hif : ∀ k : Fin n,
          (∑ x : Fin n → Bool, if k ≠ j then ‖lc (lc v k) j x‖ ^ 2 else 0) =
          if k ≠ j then ∑ x : Fin n → Bool, ‖lc (lc v k) j x‖ ^ 2 else 0 := fun k => by
        by_cases hkj : k ≠ j <;> simp [hkj]
      simp_rw [hif, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    rw [hre, avg_norm_lap_sq]
    have hjk : ∀ j k : Fin n, avg (fun x => ‖lc (lc v k) j x‖ ^ 2) =
        ∑ S : Finset (Fin n), if j ∈ S ∧ k ∈ S then Pc v S else 0 := fun j k => by
      rw [avg_norm_lc_sq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      unfold Pc; rw [fhc_lc]
      by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp [hj, hk]
    simp_rw [hjk]
    calc ∑ j : Fin n, ∑ k ∈ Finset.univ.erase j, ∑ S : Finset (Fin n), (if j ∈ S ∧ k ∈ S then Pc v S else 0)
        ≤ ∑ j : Fin n, ∑ k : Fin n, ∑ S : Finset (Fin n), (if j ∈ S ∧ k ∈ S then Pc v S else 0) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun k _ _ => Finset.sum_nonneg fun S _ => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
      _ = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc v S := by
          have hsw : ∀ j : Fin n,
              ∑ k : Fin n, ∑ S : Finset (Fin n), (if j ∈ S ∧ k ∈ S then Pc v S else 0) =
              ∑ S : Finset (Fin n), ∑ k : Fin n, (if j ∈ S ∧ k ∈ S then Pc v S else 0) :=
            fun j => Finset.sum_comm
          simp_rw [hsw]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hinner : ∀ j : Fin n,
              ∑ k : Fin n, (if j ∈ S ∧ k ∈ S then Pc v S else 0) =
              if j ∈ S then (S.card : ℝ) * Pc v S else 0 := fun j => by
            by_cases hj : j ∈ S
            · rw [if_pos hj]; simp only [hj, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1; simp
            · rw [if_neg hj]; simp [hj]
          simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [show (Finset.univ.filter fun j : Fin n => j ∈ S).card = S.card by simp]; ring
  have hB_nn : 0 ≤ (2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, bF p ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => sq_nonneg _)
  have hprod_le : ((2 : ℝ)⁻¹ ^ n * ∑ p ∈ S_idx, aF p * bF p) ^ 2 ≤
      avg (fun x => g x ^ 2) * avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) :=
    le_trans hcs (mul_le_mul hfac1 hfac2 hB_nn (avg_nonneg fun _ => sq_nonneg _))
  have hsq : (Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2))) ^ 2 =
      avg (fun x => g x ^ 2) * avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)]
  have hrhs_nn : 0 ≤ Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private lemma thm2_grad_l4 {n : ℕ} (v : (Fin n → Bool) → ℂ) (M : ℝ) (hv : ∀ x, ‖v x‖ ≤ M) :
    avg (fun x => (∑ j : Fin n, ‖lc v j x‖ ^ 2) ^ 2) ≤
      9 * M ^ 2 * avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (v (fun _ => false))) (hv (fun _ => false))
  let g : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin n, ‖lc v j x‖ ^ 2
  have hg_nn : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun j _ => sq_nonneg _
  let nv : (Fin n → Bool) → ℝ := fun x => ‖v x‖ ^ 2
  have hpt_j : ∀ x j, ‖lc v j x‖ ^ 2 =
      ((starRingEnd ℂ (v x)) * lc v j x).re - (1 / 2 : ℝ) * ((nv x - nv (fl x j)) / 2) := by
    intro x j; unfold lc; dsimp [nv]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    norm_num; ring
  have hg_id : ∀ x, g x =
      ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re -
        (1 / 2 : ℝ) * ∑ j : Fin n, ((nv x - nv (fl x j)) / 2) := by
    intro x; dsimp [g]; simp_rw [hpt_j x, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.mul_sum, Complex.re_sum]
  have havg_g2 : avg (fun x => g x ^ 2) =
      avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) -
        (1 / 2 : ℝ) * ∑ j : Fin n,
          avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) := by
    have h1 : avg (fun x => g x ^ 2) =
        avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) -
          (1 / 2 : ℝ) * avg (fun x => ∑ j : Fin n, g x * ((nv x - nv (fl x j)) / 2)) := by
      rw [← avg_const_mul, ← avg_sub]
      refine congrArg avg (funext fun x => ?_)
      calc g x ^ 2 = g x * (((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re -
              (1 / 2 : ℝ) * ∑ j : Fin n, ((nv x - nv (fl x j)) / 2)) := by rw [sq, ← hg_id x]
        _ = g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re -
              (1 / 2 : ℝ) * ∑ j : Fin n, g x * ((nv x - nv (fl x j)) / 2) := by
            rw [mul_sub, mul_left_comm]; congr 2; exact Finset.mul_sum _ _ _
    rw [h1, avg_sum]
    congr 2; refine Finset.sum_congr rfl fun j _ => avg_real_lap_symm g nv j
  have hterm1 : avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) ≤
      M * Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
    have hle : avg (fun x => g x * ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re) ≤
        M * avg (fun x => g x * ‖∑ j : Fin n, lc v j x‖) := by
      rw [← avg_const_mul]; refine avg_mono fun x => ?_
      have hre : ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re ≤ M * ‖∑ j : Fin n, lc v j x‖ := by
        calc ((starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x).re
            ≤ ‖(starRingEnd ℂ (v x)) * ∑ j : Fin n, lc v j x‖ := Complex.re_le_norm _
          _ = ‖v x‖ * ‖∑ j : Fin n, lc v j x‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ M * ‖∑ j : Fin n, lc v j x‖ := mul_le_mul_of_nonneg_right (hv x) (norm_nonneg _)
      have := mul_le_mul_of_nonneg_left hre (hg_nn x); linarith
    have hcs := avg_mul_le_sqrt_mul_sqrt g (fun x => ‖∑ j : Fin n, lc v j x‖)
    have hmul := mul_le_mul_of_nonneg_left hcs hM
    linarith
  have hdiff_norm_sq : ∀ (w : (Fin n → Bool) → ℂ) (j : Fin n) (x : Fin n → Bool),
      |(‖w x‖ ^ 2 - ‖w (fl x j)‖ ^ 2) / 2| ≤ 2 * ‖mc w j x‖ * ‖lc w j x‖ := by
    intro w j x
    have hid : (‖w x‖ ^ 2 - ‖w (fl x j)‖ ^ 2) / 2 =
        2 * ((starRingEnd ℂ (mc w j x)) * lc w j x).re := by
      unfold mc lc
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      norm_num; ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs : |((starRingEnd ℂ (mc w j x)) * lc w j x).re| ≤ ‖mc w j x‖ * ‖lc w j x‖ := by
      calc |((starRingEnd ℂ (mc w j x)) * lc w j x).re|
          ≤ ‖(starRingEnd ℂ (mc w j x)) * lc w j x‖ := Complex.abs_re_le_norm _
        _ = ‖mc w j x‖ * ‖lc w j x‖ := by rw [norm_mul, Complex.norm_conj]
    linarith
  have hnv_bd : ∀ j x, |(nv x - nv (fl x j)) / 2| ≤ 2 * M * ‖lc v j x‖ := fun j x => by
    have h1 := hdiff_norm_sq v j x
    have hm : ‖mc v j x‖ ≤ M := by
      unfold mc; rw [norm_div, Complex.norm_ofNat]
      have := norm_add_le (v x) (v (fl x j))
      linarith [hv x, hv (fl x j)]
    have h2 : 2 * ‖mc v j x‖ * ‖lc v j x‖ ≤ 2 * M * ‖lc v j x‖ := by
      nlinarith [norm_nonneg (lc v j x)]
    exact le_trans h1 h2
  have hg_diff_bd : ∀ j x, |(g x - g (fl x j)) / 2| ≤
      ∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc v k) j x‖ * ‖lc (lc v k) j x‖ := by
    intro j x
    have hsub : (g x - g (fl x j)) / 2 =
        ∑ k ∈ Finset.univ.erase j, (‖lc v k x‖ ^ 2 - ‖lc v k (fl x j)‖ ^ 2) / 2 := by
      dsimp [g]; rw [← Finset.sum_sub_distrib, Finset.sum_div]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hself : ‖lc v j (fl x j)‖ = ‖lc v j x‖ := by
        unfold lc; rw [fl_fl, show (v (fl x j) - v x) / 2 = -((v x - v (fl x j)) / 2) by ring, norm_neg]
      rw [hself]; simp
    rw [hsub]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hdiff_norm_sq (lc v k) j x)
  have hterm2 : -(1 / 2 : ℝ) * ∑ j : Fin n,
        avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) ≤
      2 * M * Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
    have hle_j : ∀ j : Fin n,
        -avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) ≤
        4 * M * avg (fun x => ∑ k ∈ Finset.univ.erase j,
          (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖) := by
      intro j
      rw [show -avg (fun x => ((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) =
        avg (fun x => -(((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2))) by
        simpa using (avg_const_mul (-1) _).symm, ← avg_const_mul]
      refine avg_mono fun x => ?_
      have h1 : -(((g x - g (fl x j)) / 2) * ((nv x - nv (fl x j)) / 2)) ≤
          |(g x - g (fl x j)) / 2| * |(nv x - nv (fl x j)) / 2| := by
        rw [← abs_mul]; exact neg_le_abs _
      have h2 : |(g x - g (fl x j)) / 2| * |(nv x - nv (fl x j)) / 2| ≤
          (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc v k) j x‖ * ‖lc (lc v k) j x‖) *
            (2 * M * ‖lc v j x‖) :=
        mul_le_mul (hg_diff_bd j x) (hnv_bd j x) (abs_nonneg _)
          (Finset.sum_nonneg fun k _ => by positivity)
      have h3 : (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc v k) j x‖ * ‖lc (lc v k) j x‖) *
            (2 * M * ‖lc v j x‖) =
          4 * M * ∑ k ∈ Finset.univ.erase j,
            (‖lc v j x‖ * ‖mc (lc v k) j x‖) * ‖lc (lc v k) j x‖ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle_j j
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum_j
    have hmul := mul_le_mul_of_nonneg_left (grad_mixed_cs v) (by linarith : 0 ≤ 2 * M)
    linarith
  have hcomb : avg (fun x => g x ^ 2) ≤
      3 * M * Real.sqrt (avg (fun x => g x ^ 2)) * Real.sqrt (avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)) := by
    linarith
  set X := avg (fun x => g x ^ 2)
  set Y := avg (fun x => ‖∑ j : Fin n, lc v j x‖ ^ 2)
  have hX : 0 ≤ X := avg_nonneg fun _ => sq_nonneg _
  have hY : 0 ≤ Y := avg_nonneg fun _ => sq_nonneg _
  rcases hX.eq_or_lt with hX0 | hXpos
  · rw [← hX0]; positivity
  · have hsqX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
    have hdiv : Real.sqrt X ≤ 3 * M * Real.sqrt Y := by nlinarith [Real.mul_self_sqrt hX]
    have hsq : X ≤ (3 * M * Real.sqrt Y) ^ 2 := by
      rw [← Real.sq_sqrt hX]; nlinarith [Real.sqrt_nonneg X, Real.sqrt_nonneg Y]
    rw [mul_pow, mul_pow, Real.sq_sqrt hY] at hsq; linarith

/-- **Theorem 1a (`C1` Step 2)**: Sharpened disk energy squaring `E(h^2) ≤ 52 M^2 E(h)`. -/
theorem thm1_disk_52 {n : ℕ} (h : (Fin n → Bool) → ℂ) (M : ℝ) (hh : ∀ x, ‖h x‖ ≤ M) :
    ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (h ^ 2) S ≤
      52 * M ^ 2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc h S := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (h (fun _ => false))) (hh (fun _ => false))
  rw [← avg_norm_lap_sq (h ^ 2), ← avg_norm_lap_sq h]
  let Γ : (Fin n → Bool) → ℂ := fun x => ∑ j : Fin n, lc h j x ^ 2
  let Γc : (Fin n → Bool) → ℂ := fun x => starRingEnd ℂ (Γ x)
  let Lh : (Fin n → Bool) → ℂ := fun x => ∑ j : Fin n, lc h j x
  -- Pointwise discrete chain rule: L(h^2) = 2 h Lh - 2 Γ
  have hcdc : ∀ x, ∑ j : Fin n, lc (h ^ 2) j x = 2 * h x * Lh x - 2 * Γ x := fun x => by
    have hj : ∀ j : Fin n, lc (h ^ 2) j x = 2 * h x * lc h j x - 2 * lc h j x ^ 2 := fun j => by
      simp only [lc, Pi.pow_apply]; ring
    simp_rw [hj, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp [Lh, Γ]
  -- Norm-squared expansion
  have hexp : ∀ x, ‖∑ j : Fin n, lc (h ^ 2) j x‖ ^ 2 =
      4 * ‖h x * Lh x‖ ^ 2 + 4 * ‖Γ x‖ ^ 2 - 8 * (Γc x * (h x * Lh x)).re := fun x => by
    rw [hcdc x]
    dsimp [Γc]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have havg_exp : avg (fun x => ‖∑ j : Fin n, lc (h ^ 2) j x‖ ^ 2) =
      4 * avg (fun x => ‖h x * Lh x‖ ^ 2) + 4 * avg (fun x => ‖Γ x‖ ^ 2) -
        8 * avg (fun x => (Γc x * (h x * Lh x)).re) := by
    rw [congrArg avg (funext hexp), avg_sub, avg_add, avg_const_mul, avg_const_mul, avg_const_mul]
  -- Exact cross-term identity: avg Re(Γc * h * Lh) = avg ‖Γ‖^2 + ∑ j, avg Re(lc Γc j * mc h j * lc h j)
  have hcross : avg (fun x => (Γc x * (h x * Lh x)).re) =
      avg (fun x => ‖Γ x‖ ^ 2) +
        ∑ j : Fin n, avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) := by
    have hsplit : avg (fun x => (Γc x * (h x * Lh x)).re) =
        ∑ j : Fin n, avg (fun x => ((Γc x * h x) * lc h j x).re) := by
      rw [← avg_sum]; refine congrArg avg (funext fun x => ?_)
      dsimp [Lh]; rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [hsplit]
    have hterm_j : ∀ j : Fin n, avg (fun x => ((Γc x * h x) * lc h j x).re) =
        avg (fun x => (Γc x * lc h j x ^ 2).re) +
          avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) := fun j => by
      rw [avg_complex_lc_symm (fun x => Γc x * h x) h j]
      have hprod : ∀ x, lc (fun y => Γc y * h y) j x * lc h j x =
          mc Γc j x * lc h j x ^ 2 + lc Γc j x * mc h j x * lc h j x := fun x => by
        unfold lc mc; ring
      have hre : ∀ x, (lc (fun y => Γc y * h y) j x * lc h j x).re =
          (mc Γc j x * lc h j x ^ 2).re + (lc Γc j x * mc h j x * lc h j x).re := fun x => by
        rw [hprod x, Complex.add_re]
      rw [congrArg avg (funext hre), avg_add]
      congr 1
      -- Edge-evenness: avg Re(mc Γc j * (lc h j)^2) = avg Re(Γc * (lc h j)^2)
      have hflip := avg_flip j (fun x => (Γc (fl x j) * lc h j x ^ 2).re)
      have hsq_fl : ∀ x, lc h j (fl x j) ^ 2 = lc h j x ^ 2 := fun x => by
        unfold lc; rw [fl_fl]; ring
      simp_rw [fl_fl, hsq_fl] at hflip
      have hmc : avg (fun x => (mc Γc j x * lc h j x ^ 2).re) =
          (avg (fun x => (Γc x * lc h j x ^ 2).re) +
           avg (fun x => (Γc (fl x j) * lc h j x ^ 2).re)) / 2 := by
        rw [← avg_add, show (avg (fun x => (Γc x * lc h j x ^ 2).re + (Γc (fl x j) * lc h j x ^ 2).re)) / 2 =
          (1 / 2 : ℝ) * avg (fun x => (Γc x * lc h j x ^ 2).re + (Γc (fl x j) * lc h j x ^ 2).re) by ring,
          ← avg_const_mul]
        refine congrArg avg (funext fun x => ?_)
        have hc : mc Γc j x * lc h j x ^ 2 =
            ((1 / 2 : ℝ) : ℂ) * (Γc x * lc h j x ^ 2 + Γc (fl x j) * lc h j x ^ 2) := by
          unfold mc; push_cast; ring
        have := congrArg Complex.re hc
        simpa [Complex.mul_re, Complex.add_re] using this
      linarith
    simp_rw [hterm_j, Finset.sum_add_distrib]
    congr 1
    rw [← avg_sum]; refine congrArg avg (funext fun x => ?_)
    rw [← Complex.re_sum, ← Finset.mul_sum]
    change (starRingEnd ℂ (Γ x) * Γ x).re = ‖Γ x‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring
  -- Bound the error term: -∑ j, avg Re(lc Γc j * mc h j * lc h j) ≤ 6 M^2 avg ‖Lh‖^2
  have herr : -(∑ j : Fin n, avg (fun x => (lc Γc j x * mc h j x * lc h j x).re)) ≤
      6 * M ^ 2 * avg (fun x => ‖Lh x‖ ^ 2) := by
    have hlc_Γc : ∀ j x, ‖lc Γc j x‖ ≤
        ∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc h k) j x‖ * ‖lc (lc h k) j x‖ := fun j x => by
      have hsub : lc Γc j x =
          ∑ k ∈ Finset.univ.erase j, lc (fun y => starRingEnd ℂ (lc h k y ^ 2)) j x := by
        have h1 : lc Γc j x = ∑ k : Fin n, lc (fun y => starRingEnd ℂ (lc h k y ^ 2)) j x := by
          change (Γc x - Γc (fl x j)) / 2 =
            ∑ k : Fin n, (starRingEnd ℂ (lc h k x ^ 2) - starRingEnd ℂ (lc h k (fl x j) ^ 2)) / 2
          dsimp [Γc, Γ]; simp_rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hself : lc (fun y => starRingEnd ℂ (lc h j y ^ 2)) j x = 0 := by
          have hfl : lc h j (fl x j) ^ 2 = lc h j x ^ 2 := by unfold lc; rw [fl_fl]; ring
          change (starRingEnd ℂ (lc h j x ^ 2) - starRingEnd ℂ (lc h j (fl x j) ^ 2)) / 2 = 0
          rw [hfl, sub_self, zero_div]
        rw [hself, zero_add]
      rw [hsub]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have hsq_lc : lc (fun y => starRingEnd ℂ (lc h k y ^ 2)) j x =
          2 * starRingEnd ℂ (mc (lc h k) j x) * starRingEnd ℂ (lc (lc h k) j x) := by
        unfold lc mc; simp only [map_pow, map_div₀, map_add, map_sub, map_ofNat]; ring
      rw [hsq_lc, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_conj, Complex.norm_conj]
    have hmc_h : ∀ j x, ‖mc h j x‖ ≤ M := fun j x => by
      unfold mc; rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (h x) (h (fl x j)), hh x, hh (fl x j)]
    have hle_j : ∀ j : Fin n, -avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) ≤
        2 * M * avg (fun x => ∑ k ∈ Finset.univ.erase j,
          (‖lc h j x‖ * ‖mc (lc h k) j x‖) * ‖lc (lc h k) j x‖) := fun j => by
      have hneg_avg : -avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) =
          avg (fun x => -(lc Γc j x * mc h j x * lc h j x).re) := by
        have h0 := avg_const_mul (-1) (fun x => (lc Γc j x * mc h j x * lc h j x).re)
        simp only [neg_one_mul] at h0; exact h0.symm
      rw [hneg_avg, ← avg_const_mul]
      refine avg_mono fun x => ?_
      have h1 : -(lc Γc j x * mc h j x * lc h j x).re ≤ ‖lc Γc j x‖ * ‖mc h j x‖ * ‖lc h j x‖ := by
        calc -(lc Γc j x * mc h j x * lc h j x).re
            ≤ |(lc Γc j x * mc h j x * lc h j x).re| := neg_le_abs _
          _ ≤ ‖lc Γc j x * mc h j x * lc h j x‖ := Complex.abs_re_le_norm _
          _ = ‖lc Γc j x‖ * ‖mc h j x‖ * ‖lc h j x‖ := by rw [norm_mul, norm_mul]
      have h2 : ‖lc Γc j x‖ * ‖mc h j x‖ * ‖lc h j x‖ ≤
          (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc h k) j x‖ * ‖lc (lc h k) j x‖) * M * ‖lc h j x‖ := by
        have hstep : ‖lc Γc j x‖ * ‖mc h j x‖ ≤
            (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc h k) j x‖ * ‖lc (lc h k) j x‖) * M :=
          mul_le_mul (hlc_Γc j x) (hmc_h j x) (norm_nonneg _)
            (Finset.sum_nonneg fun k _ => by positivity)
        exact mul_le_mul_of_nonneg_right hstep (norm_nonneg _)
      have h3 : (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc h k) j x‖ * ‖lc (lc h k) j x‖) * M * ‖lc h j x‖ =
          2 * M * ∑ k ∈ Finset.univ.erase j, (‖lc h j x‖ * ‖mc (lc h k) j x‖) * ‖lc (lc h k) j x‖ := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle_j j
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
    have hcs := mul_le_mul_of_nonneg_left (grad_mixed_cs h) (by linarith : 0 ≤ 2 * M)
    have hgl4 := thm2_grad_l4 h M hh
    have hsqrt_gl4 : Real.sqrt (avg (fun x => (∑ j : Fin n, ‖lc h j x‖ ^ 2) ^ 2)) ≤
        3 * M * Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2)) := by
      have hr : Real.sqrt (9 * M ^ 2 * avg (fun x => ‖Lh x‖ ^ 2)) =
          3 * M * Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), show 9 * M ^ 2 = (3 * M) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      rw [← hr]; exact Real.sqrt_le_sqrt hgl4
    have hprod : 2 * M * (Real.sqrt (avg (fun x => (∑ j : Fin n, ‖lc h j x‖ ^ 2) ^ 2)) *
          Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2))) ≤ 6 * M ^ 2 * avg (fun x => ‖Lh x‖ ^ 2) := by
      have h1 : Real.sqrt (avg (fun x => (∑ j : Fin n, ‖lc h j x‖ ^ 2) ^ 2)) *
            Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2)) ≤
          (3 * M * Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2))) *
            Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right hsqrt_gl4 (Real.sqrt_nonneg _)
      have h2 : (3 * M * Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2))) *
            Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2)) = 3 * M * avg (fun x => ‖Lh x‖ ^ 2) := by
        rw [mul_assoc, Real.mul_self_sqrt (avg_nonneg fun _ => sq_nonneg _)]
      nlinarith
    linarith
  have h1st : avg (fun x => ‖h x * Lh x‖ ^ 2) ≤ M ^ 2 * avg (fun x => ‖Lh x‖ ^ 2) := by
    rw [← avg_const_mul]; refine avg_mono fun x => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hh x, norm_nonneg (h x)]) (sq_nonneg _)
  have hΓ_nn : 0 ≤ avg (fun x => ‖Γ x‖ ^ 2) := avg_nonneg fun _ => sq_nonneg _
  rw [havg_exp, hcross]; linarith

-- Pure finite-sum lazy walk operator `Qop` for `C2`
private noncomputable def Qop {n : ℕ} (h : (Fin n → Bool) → ℂ) (x : Fin n → Bool) : ℂ :=
  ((3 / 4 : ℝ) : ℂ) * h x + ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, h (fl x j)

private lemma fhc_Qop {n : ℕ} (hn : 1 ≤ n) (h : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    fhc (Qop h) S = (((1 - (S.card : ℝ) / (2 * (n : ℝ))) : ℝ) : ℂ) * fhc h S := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum : fhc (fun x => ∑ j : Fin n, h (fl x j)) S =
      (((n : ℝ) - 2 * (S.card : ℝ) : ℝ) : ℂ) * fhc h S := by
    have hlin : fhc (fun x => ∑ j : Fin n, h (fl x j)) S =
        ∑ j : Fin n, fhc (fun x => h (fl x j)) S := by
      unfold fhc; rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    rw [hlin]; simp_rw [fhc_fl]
    have hsplit : ∑ j : Fin n, (if j ∈ S then -fhc h S else fhc h S) =
        (∑ j : Fin n, (if j ∈ S then (-1 : ℂ) else (1 : ℂ))) * fhc h S := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit]; congr 1
    have hite : ∀ j : Fin n, (if j ∈ S then (-1 : ℂ) else (1 : ℂ)) =
        1 - (if j ∈ S then (2 : ℂ) else 0) := fun j => by split_ifs <;> ring
    simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun j : Fin n => j ∈ S).card = S.card by simp]
    push_cast; ring
  have hq : fhc (Qop h) S =
      ((3 / 4 : ℝ) : ℂ) * fhc h S + ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * fhc (fun x => ∑ j, h (fl x j)) S := by
    unfold Qop; rw [fhc_add, fhc_const_mul, fhc_const_mul]
  rw [hq, hsum]
  have hreal : (3 / 4 : ℝ) + (1 / (4 * (n : ℝ))) * ((n : ℝ) - 2 * (S.card : ℝ)) =
      1 - (S.card : ℝ) / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  calc ((3 / 4 : ℝ) : ℂ) * fhc h S +
        ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ((((n : ℝ) - 2 * (S.card : ℝ) : ℝ) : ℂ) * fhc h S)
      = ((((3 / 4 : ℝ) + (1 / (4 * (n : ℝ))) * ((n : ℝ) - 2 * (S.card : ℝ)) : ℝ) : ℂ)) * fhc h S := by
        push_cast; ring
    _ = (((1 - (S.card : ℝ) / (2 * (n : ℝ))) : ℝ) : ℂ) * fhc h S := by rw [hreal]

private lemma fhc_Qop_iter {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (h : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) :
    fhc (Qop^[r] h) S = (((1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ r : ℝ) : ℂ) * fhc h S := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', fhc_Qop hn, ih, ← mul_assoc]
    congr 1; push_cast; ring

private lemma norm_Qop_le {n : ℕ} (hn : 1 ≤ n) (h : (Fin n → Bool) → ℂ) (M : ℝ)
    (hh : ∀ x, ‖h x‖ ≤ M) (x : Fin n → Bool) : ‖Qop h x‖ ≤ M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  unfold Qop
  calc ‖((3 / 4 : ℝ) : ℂ) * h x + ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, h (fl x j)‖
      ≤ ‖((3 / 4 : ℝ) : ℂ) * h x‖ + ‖((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, h (fl x j)‖ :=
        norm_add_le _ _
    _ = (3 / 4 : ℝ) * ‖h x‖ + (1 / (4 * (n : ℝ))) * ‖∑ j : Fin n, h (fl x j)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    _ ≤ (3 / 4 : ℝ) * M + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, M := by
        have h1 : (3 / 4 : ℝ) * ‖h x‖ ≤ (3 / 4 : ℝ) * M := mul_le_mul_of_nonneg_left (hh x) (by positivity)
        have h2 : ‖∑ j : Fin n, h (fl x j)‖ ≤ ∑ j : Fin n, M :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hh (fl x j))
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (4 * (n : ℝ)))
        linarith
    _ = M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']; ring

private lemma norm_Qop_iter_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (h : (Fin n → Bool) → ℂ)
    (hh : ∀ x, ‖h x‖ ≤ 1) (x : Fin n → Bool) : ‖Qop^[r] h x‖ ≤ 1 := by
  induction r generalizing x with
  | zero => exact hh x
  | succ r ih => rw [Function.iterate_succ_apply']; exact norm_Qop_le hn _ 1 ih x

private lemma lc_Qop {n : ℕ} (h : (Fin n → Bool) → ℂ) (i : Fin n) :
    lc (Qop h) i = Qop (lc h i) := by
  ext x; unfold lc Qop
  have hsum : (∑ j : Fin n, h (fl x j)) - (∑ j : Fin n, h (fl (fl x i) j)) =
      ∑ j : Fin n, (h (fl x j) - h (fl (fl x j) i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [fl_comm x i j]
  calc (((3 / 4 : ℝ) : ℂ) * h x + ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, h (fl x j) -
        (((3 / 4 : ℝ) : ℂ) * h (fl x i) + ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, h (fl (fl x i) j))) / 2
      = ((3 / 4 : ℝ) : ℂ) * ((h x - h (fl x i)) / 2) +
        ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * (((∑ j : Fin n, h (fl x j)) - ∑ j : Fin n, h (fl (fl x i) j)) / 2) := by ring
    _ = ((3 / 4 : ℝ) : ℂ) * ((h x - h (fl x i)) / 2) +
        ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, (h (fl x j) - h (fl (fl x j) i)) / 2 := by
        rw [hsum, Finset.sum_div]

private lemma avg_norm_Qop_pow4_le {n : ℕ} (hn : 1 ≤ n) (u : (Fin n → Bool) → ℂ) :
    avg (fun x => ‖Qop u x‖ ^ 4) ≤ avg (fun x => ‖u x‖ ^ 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Weighted Jensen for t ↦ t^2 applied twice with weights 3/4 and 1/(4n) (n times)
  have hsq_jensen : ∀ (a : ℝ) (b : Fin n → ℝ),
      ((3 / 4 : ℝ) * a + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, b j) ^ 2 ≤
        (3 / 4 : ℝ) * a ^ 2 + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, b j ^ 2 := fun a b => by
    have hcs_b : (∑ j : Fin n, b j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, b j ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) b
      simpa using h
    have hmean : ((1 / (n : ℝ)) * ∑ j : Fin n, b j) ^ 2 ≤ (1 / (n : ℝ)) * ∑ j : Fin n, b j ^ 2 := by
      rw [mul_pow, one_div, inv_pow]
      have := mul_le_mul_of_nonneg_left hcs_b (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)
      have hr : ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ∑ j : Fin n, b j ^ 2) = (n : ℝ)⁻¹ * ∑ j : Fin n, b j ^ 2 := by
        field_simp [hn_pos.ne']
      linarith
    set B := (1 / (n : ℝ)) * ∑ j : Fin n, b j
    have h2pt : ((3 / 4 : ℝ) * a + (1 / 4 : ℝ) * B) ^ 2 ≤ (3 / 4 : ℝ) * a ^ 2 + (1 / 4 : ℝ) * B ^ 2 := by
      nlinarith [sq_nonneg (a - B)]
    have hlhs : (3 / 4 : ℝ) * a + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, b j = (3 / 4 : ℝ) * a + (1 / 4 : ℝ) * B := by
      dsimp [B]; field_simp [hn_pos.ne']
    have hrhs : (3 / 4 : ℝ) * a ^ 2 + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, b j ^ 2 =
        (3 / 4 : ℝ) * a ^ 2 + (1 / 4 : ℝ) * ((1 / (n : ℝ)) * ∑ j : Fin n, b j ^ 2) := by
      field_simp [hn_pos.ne']
    rw [hlhs, hrhs]; linarith
  have hpt : ∀ x, ‖Qop u x‖ ^ 4 ≤ (3 / 4 : ℝ) * ‖u x‖ ^ 4 + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ‖u (fl x j)‖ ^ 4 := fun x => by
    have htri : ‖Qop u x‖ ≤ (3 / 4 : ℝ) * ‖u x‖ + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ‖u (fl x j)‖ := by
      unfold Qop
      calc ‖((3 / 4 : ℝ) : ℂ) * u x + ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, u (fl x j)‖
          ≤ ‖((3 / 4 : ℝ) : ℂ) * u x‖ + ‖((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, u (fl x j)‖ :=
            norm_add_le _ _
        _ = (3 / 4 : ℝ) * ‖u x‖ + (1 / (4 * (n : ℝ))) * ‖∑ j : Fin n, u (fl x j)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        _ ≤ (3 / 4 : ℝ) * ‖u x‖ + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ‖u (fl x j)‖ := by
            have := mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ (fun j : Fin n => u (fl x j)))
              (by positivity : 0 ≤ 1 / (4 * (n : ℝ)))
            linarith
    have h1 := hsq_jensen ‖u x‖ (fun j => ‖u (fl x j)‖)
    have h2 : ‖Qop u x‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖u x‖ ^ 2 + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ‖u (fl x j)‖ ^ 2 := by
      have hsq : ‖Qop u x‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖u x‖ + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ‖u (fl x j)‖) ^ 2 := by
        nlinarith [norm_nonneg (Qop u x)]
      linarith
    have h3 := hsq_jensen (‖u x‖ ^ 2) (fun j => ‖u (fl x j)‖ ^ 2)
    have h4 : ‖Qop u x‖ ^ 4 ≤ ((3 / 4 : ℝ) * ‖u x‖ ^ 2 + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ‖u (fl x j)‖ ^ 2) ^ 2 := by
      have hnn : 0 ≤ ‖Qop u x‖ ^ 2 := sq_nonneg _
      have hsq4 : ‖Qop u x‖ ^ 4 = (‖Qop u x‖ ^ 2) ^ 2 := by ring
      rw [hsq4]; nlinarith
    have hpow4 : ∀ c : ℝ, (c ^ 2) ^ 2 = c ^ 4 := fun c => by ring
    simp_rw [hpow4] at h3; linarith
  calc avg (fun x => ‖Qop u x‖ ^ 4)
      ≤ avg (fun x => (3 / 4 : ℝ) * ‖u x‖ ^ 4 + (1 / (4 * (n : ℝ))) * ∑ j : Fin n, ‖u (fl x j)‖ ^ 4) :=
        avg_mono hpt
    _ = (3 / 4 : ℝ) * avg (fun x => ‖u x‖ ^ 4) +
        (1 / (4 * (n : ℝ))) * ∑ j : Fin n, avg (fun x => ‖u (fl x j)‖ ^ 4) := by
        rw [avg_add, avg_const_mul, avg_const_mul, avg_sum]
    _ = (3 / 4 : ℝ) * avg (fun x => ‖u x‖ ^ 4) +
        (1 / (4 * (n : ℝ))) * ((n : ℝ) * avg (fun x => ‖u x‖ ^ 4)) := by
        congr 2
        have hfl : ∀ j : Fin n, avg (fun x => ‖u (fl x j)‖ ^ 4) = avg (fun x => ‖u x‖ ^ 4) :=
          fun j => avg_flip j (fun y => ‖u y‖ ^ 4)
        simp_rw [hfl]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = avg (fun x => ‖u x‖ ^ 4) := by field_simp [hn_pos.ne']; ring

private lemma I4_Qop_iter_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (h : (Fin n → Bool) → ℂ) :
    ∑ i : Fin n, avg (fun x => ‖lc (Qop^[r] h) i x‖ ^ 4) ≤
      ∑ i : Fin n, avg (fun x => ‖lc h i x‖ ^ 4) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    refine le_trans ?_ ih
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Function.iterate_succ_apply', lc_Qop]
    exact avg_norm_Qop_pow4_le hn (lc (Qop^[r] h) i)

private lemma inf_sub_sq_quarter {n : ℕ} (h : (Fin n → Bool) → ℂ) :
    (∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S) -
      (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (h ^ 2) S) / 4 =
      avg (fun x => (1 - ‖h x‖ ^ 2) * ∑ j : Fin n, ‖lc h j x‖ ^ 2) +
        ∑ j : Fin n, avg (fun x => ‖lc h j x‖ ^ 4) := by
  rw [← sum_avg_norm_lc_sq h, ← sum_avg_norm_lc_sq (h ^ 2), Finset.sum_div, ← Finset.sum_sub_distrib]
  have hrhs : avg (fun x => (1 - ‖h x‖ ^ 2) * ∑ j : Fin n, ‖lc h j x‖ ^ 2) =
      ∑ j : Fin n, avg (fun x => (1 - ‖h x‖ ^ 2) * ‖lc h j x‖ ^ 2) := by
    rw [← avg_sum]; refine congrArg avg (funext fun x => Finset.mul_sum _ _ _)
  rw [hrhs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlc2 : ∀ x, ‖lc (h ^ 2) j x‖ ^ 2 / 4 = ‖mc h j x‖ ^ 2 * ‖lc h j x‖ ^ 2 := fun x => by
    have heq : lc (h ^ 2) j x = 2 * mc h j x * lc h j x := by simp only [lc, mc, Pi.pow_apply]; ring
    rw [heq, norm_mul, norm_mul, Complex.norm_ofNat, mul_pow, mul_pow]; ring
  have hpara : ∀ x, ‖mc h j x‖ ^ 2 + ‖lc h j x‖ ^ 2 = (‖h x‖ ^ 2 + ‖h (fl x j)‖ ^ 2) / 2 := fun x => by
    unfold mc lc
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]
    norm_num; ring
  have hsym : avg (fun x => ‖h (fl x j)‖ ^ 2 * ‖lc h j x‖ ^ 2) =
      avg (fun x => ‖h x‖ ^ 2 * ‖lc h j x‖ ^ 2) := by
    rw [← avg_flip j (fun x => ‖h (fl x j)‖ ^ 2 * ‖lc h j x‖ ^ 2)]
    refine congrArg avg (funext fun x => ?_)
    rw [fl_fl]
    have hself : ‖lc h j (fl x j)‖ = ‖lc h j x‖ := by
      unfold lc; rw [fl_fl, show (h (fl x j) - h x) / 2 = -((h x - h (fl x j)) / 2) by ring, norm_neg]
    rw [hself]
  have hsub : avg (fun x => ‖lc h j x‖ ^ 2) - avg (fun x => ‖lc (h ^ 2) j x‖ ^ 2) / 4 =
      avg (fun x => (1 - (‖h x‖ ^ 2 + ‖h (fl x j)‖ ^ 2) / 2) * ‖lc h j x‖ ^ 2 + ‖lc h j x‖ ^ 4) := by
    rw [show avg (fun x => ‖lc (h ^ 2) j x‖ ^ 2) / 4 = avg (fun x => ‖lc (h ^ 2) j x‖ ^ 2 / 4) by
      rw [show avg (fun x => ‖lc (h ^ 2) j x‖ ^ 2) / 4 = (1 / 4 : ℝ) * avg (fun x => ‖lc (h ^ 2) j x‖ ^ 2) by ring,
        ← avg_const_mul]; exact congrArg avg (funext fun x => by ring)]
    rw [← avg_sub]; refine congrArg avg (funext fun x => ?_)
    rw [hlc2 x]; nlinarith [hpara x]
  rw [hsub, avg_add]
  congr 1
  have hexp : avg (fun x => (1 - (‖h x‖ ^ 2 + ‖h (fl x j)‖ ^ 2) / 2) * ‖lc h j x‖ ^ 2) =
      avg (fun x => ‖lc h j x‖ ^ 2) -
        (avg (fun x => ‖h x‖ ^ 2 * ‖lc h j x‖ ^ 2) + avg (fun x => ‖h (fl x j)‖ ^ 2 * ‖lc h j x‖ ^ 2)) / 2 := by
    rw [← avg_add, show (avg (fun x => ‖h x‖ ^ 2 * ‖lc h j x‖ ^ 2 + ‖h (fl x j)‖ ^ 2 * ‖lc h j x‖ ^ 2)) / 2 =
      (1 / 2 : ℝ) * avg (fun x => ‖h x‖ ^ 2 * ‖lc h j x‖ ^ 2 + ‖h (fl x j)‖ ^ 2 * ‖lc h j x‖ ^ 2) by ring,
      ← avg_const_mul, ← avg_sub]
    exact congrArg avg (funext fun x => by ring)
  rw [hexp, hsym, show (avg (fun x => ‖h x‖ ^ 2 * ‖lc h j x‖ ^ 2) +
      avg (fun x => ‖h x‖ ^ 2 * ‖lc h j x‖ ^ 2)) / 2 = avg (fun x => ‖h x‖ ^ 2 * ‖lc h j x‖ ^ 2) by ring,
    ← avg_sub]
  refine congrArg avg (funext fun x => by ring)

private lemma inf_pert_le {n : ℕ} (a w : (Fin n → Bool) → ℂ) :
    (∑ S : Finset (Fin n), (S.card : ℝ) * Pc a S) -
      (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun x => a x + w x) S) ≤
      2 * Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc a S) *
        Real.sqrt (avg (fun x => ‖w x‖ ^ 2)) := by
  rw [← Finset.sum_sub_distrib, ← parseval_complex w]
  have hterm : ∀ S : Finset (Fin n),
      (S.card : ℝ) * Pc a S - (S.card : ℝ) * Pc (fun x => a x + w x) S ≤
        2 * ((S.card : ℝ) * ‖fhc a S‖) * ‖fhc w S‖ := fun S => by
    unfold Pc; rw [fhc_add]
    have hexp : ‖fhc a S + fhc w S‖ ^ 2 =
        ‖fhc a S‖ ^ 2 + ‖fhc w S‖ ^ 2 + 2 * ((starRingEnd ℂ (fhc a S)) * fhc w S).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; ring
    have hre : -((starRingEnd ℂ (fhc a S)) * fhc w S).re ≤ ‖fhc a S‖ * ‖fhc w S‖ := by
      calc -((starRingEnd ℂ (fhc a S)) * fhc w S).re
          ≤ |((starRingEnd ℂ (fhc a S)) * fhc w S).re| := neg_le_abs _
        _ ≤ ‖(starRingEnd ℂ (fhc a S)) * fhc w S‖ := Complex.abs_re_le_norm _
        _ = ‖fhc a S‖ * ‖fhc w S‖ := by rw [norm_mul, Complex.norm_conj]
    have hc_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    rw [hexp]; nlinarith [sq_nonneg ‖fhc w S‖]
  have hsum : ∑ S : Finset (Fin n), ((S.card : ℝ) * Pc a S - (S.card : ℝ) * Pc (fun x => a x + w x) S) ≤
      2 * ∑ S : Finset (Fin n), ((S.card : ℝ) * ‖fhc a S‖) * ‖fhc w S‖ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun S _ => by linarith [hterm S]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin n)))
    (fun S => (S.card : ℝ) * ‖fhc a S‖) (fun S => ‖fhc w S‖)
  have hsq1 : ∑ S : Finset (Fin n), ((S.card : ℝ) * ‖fhc a S‖) ^ 2 =
      ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc a S :=
    Finset.sum_congr rfl fun S _ => by unfold Pc; ring
  have hsq2 : ∑ S : Finset (Fin n), ‖fhc w S‖ ^ 2 = ∑ S : Finset (Fin n), Pc w S := rfl
  rw [hsq1, hsq2] at hcs
  have hsqrt : ∑ S : Finset (Fin n), ((S.card : ℝ) * ‖fhc a S‖) * ‖fhc w S‖ ≤
      Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc a S) *
        Real.sqrt (∑ S : Finset (Fin n), Pc w S) := by
    have hnn1 : 0 ≤ ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc a S :=
      Finset.sum_nonneg fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ ∑ S : Finset (Fin n), Pc w S := Finset.sum_nonneg fun S _ => sq_nonneg _
    have hsq : (Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc a S) *
          Real.sqrt (∑ S : Finset (Fin n), Pc w S)) ^ 2 =
        (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc a S) * ∑ S : Finset (Fin n), Pc w S := by
      rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc a S))
      (Real.sqrt_nonneg (∑ S : Finset (Fin n), Pc w S))]
  linarith

-- Pure finite-sum scalar bounds for `C2`
private lemma bernoulli_sub_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ r : ℕ, 1 - (1 - a) ^ r ≤ (r : ℝ) * a := by
  intro r; induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ (1 - a) ^ r := pow_nonneg (by linarith) r
    have h2 : (1 - a) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

private lemma one_sub_pow_mul_le {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ r : ℕ, (1 - a) ^ r * (1 + (r : ℝ) * a) ≤ 1 := by
  intro r; induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ (1 - a) ^ r := pow_nonneg (by linarith) r
    have h2 : (1 - a) * (1 + ((r : ℝ) + 1) * a) ≤ 1 + (r : ℝ) * a := by nlinarith [sq_nonneg a]
    nlinarith

private lemma sum_Icc_inv_sq_le {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    ∑ r ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  have hle : ∑ r ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (r : ℝ) ^ 2 ≤
      ∑ r ∈ Finset.Icc (M + 1) N, ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
      have : 1 ≤ r - 1 := by omega
      positivity
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    rw [hcast, div_sub_div _ _ (by linarith) hr_pos.ne']
    have hnum : 1 * (r : ℝ) - ((r : ℝ) - 1) * 1 = 1 := by ring
    rw [hnum]
    exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
  have htel : ∀ k : ℕ, ∑ r ∈ Finset.Icc (M + 1) (M + k),
      ((1 : ℝ) / ((r - 1 : ℕ) : ℝ) - (1 : ℝ) / (r : ℝ)) = 1 / (M : ℝ) - 1 / ((M + k : ℕ) : ℝ) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc (M + 1) (M + (k + 1)) =
          insert (M + k + 1) (Finset.Icc (M + 1) (M + k)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + k + 1 ∉ Finset.Icc (M + 1) (M + k) := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]
      have hsub : M + k + 1 - 1 = M + k := by omega
      rw [hsub]; push_cast; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [htel k] at hle
  have hnn : (0 : ℝ) ≤ 1 / ((M + k : ℕ) : ℝ) := by positivity
  linarith

private lemma sum_diff_over_r_sq_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ∑ r ∈ Finset.Icc 1 (2 * n), (1 - (1 - (k : ℝ) / (2 * (n : ℝ))) ^ r) ^ 2 / (r : ℝ) ^ 2 ≤
      (5 / 2 : ℝ) * ((k : ℝ) / (2 * (n : ℝ))) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set α : ℝ := (k : ℝ) / (2 * (n : ℝ))
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_le : α ≤ 1 / 2 := by
      dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk
      linarith
    set M := (2 * n) / k
    have hM_ge2 : 2 ≤ M := by
      dsimp [M]; rw [Nat.le_div_iff_mul_le hk1]; omega
    have hM_le : M ≤ 2 * n := Nat.div_le_self (2 * n) k
    have hM_mul_le : M * k ≤ 2 * n := Nat.div_mul_le_self (2 * n) k
    have hlt_M1 : 2 * n < (M + 1) * k := by
      have hrem := Nat.div_add_mod (2 * n) k
      have hmod := Nat.mod_lt (2 * n) hk1
      dsimp [M]; nlinarith
    have hMα : (M : ℝ) * α ≤ 1 := by
      dsimp [α]; rw [mul_div_assoc', div_le_one (by positivity)]
      exact_mod_cast hM_mul_le
    have h1_div_M : 1 / (M : ℝ) ≤ (3 / 2 : ℝ) * α := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hlt' : (2 * (n : ℝ)) < ((M : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hlt_M1
      have hM1_le : (M : ℝ) + 1 ≤ (3 / 2 : ℝ) * (M : ℝ) := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
        linarith
      have h1 : 1 < ((M : ℝ) + 1) * α := by
        dsimp [α]; rw [mul_div_assoc', one_lt_div (by positivity)]; exact hlt'
      have h2 : 1 ≤ (3 / 2 : ℝ) * (M : ℝ) * α := by nlinarith
      rw [div_le_iff₀ hM_pos]; linarith
    have hsplit : Finset.Icc 1 (2 * n) = Finset.Icc 1 M ∪ Finset.Icc (M + 1) (2 * n) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) (2 * n)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_Icc] at hr1 hr2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ∑ r ∈ Finset.Icc 1 M, (1 - (1 - α) ^ r) ^ 2 / (r : ℝ) ^ 2 ≤ α := by
      have hle : ∑ r ∈ Finset.Icc 1 M, (1 - (1 - α) ^ r) ^ 2 / (r : ℝ) ^ 2 ≤
          ∑ _r ∈ Finset.Icc 1 M, α ^ 2 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
        have hnn : 0 ≤ 1 - (1 - α) ^ r := by
          have : (1 - α) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          linarith
        have hber := bernoulli_sub_le hα_pos.le (by linarith) r
        rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
        have : (1 - (1 - α) ^ r) ^ 2 ≤ ((r : ℝ) * α) ^ 2 := by nlinarith
        linarith [show ((r : ℝ) * α) ^ 2 = α ^ 2 * (r : ℝ) ^ 2 by ring]
      calc ∑ r ∈ Finset.Icc 1 M, (1 - (1 - α) ^ r) ^ 2 / (r : ℝ) ^ 2
          ≤ ∑ _r ∈ Finset.Icc 1 M, α ^ 2 := hle
        _ = (M : ℝ) * α ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
        _ ≤ α := by nlinarith
    have hpart2 : ∑ r ∈ Finset.Icc (M + 1) (2 * n), (1 - (1 - α) ^ r) ^ 2 / (r : ℝ) ^ 2 ≤
        (3 / 2 : ℝ) * α := by
      have hle : ∑ r ∈ Finset.Icc (M + 1) (2 * n), (1 - (1 - α) ^ r) ^ 2 / (r : ℝ) ^ 2 ≤
          ∑ r ∈ Finset.Icc (M + 1) (2 * n), (1 : ℝ) / (r : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 : 0 ≤ (1 - α) ^ r := pow_nonneg (by linarith) r
        have h2 : (1 - α) ^ r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
      exact (hle.trans (sum_Icc_inv_sq_le (by omega) hM_le)).trans h1_div_M
    linarith

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, q ^ r ≤ 1 / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  have hmul : (1 - q) * ∑ r ∈ Finset.Icc 1 N, q ^ r ≤ 1 := by
    have htel : ∀ m : ℕ, (1 - q) * ∑ r ∈ Finset.Icc 1 m, q ^ r = q - q ^ (m + 1) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
        rw [hsplit, Finset.sum_insert hnot, mul_add, ih, pow_succ]; ring
    rw [htel N]
    have : 0 ≤ q ^ (N + 1) := pow_nonneg hq0 _
    linarith
  rw [le_div_iff₀ h1mq]; linarith

private lemma phi_lower_bound {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Real.log ((k : ℝ) + 1) - Real.log 2 ≤
      ∑ r ∈ Finset.Icc 1 (2 * n), (1 - (1 - (k : ℝ) / (2 * (n : ℝ))) ^ (2 * r)) / (r : ℝ) := by
  set α : ℝ := (k : ℝ) / (2 * (n : ℝ))
  set a : ℝ := 1 - (1 - α) ^ 2
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have ha_eq : a = α * (2 - α) := by dsimp [a]; ring
  have ha_pos : 0 < a := by rw [ha_eq]; nlinarith
  have ha_le : a ≤ 3 / 4 := by rw [ha_eq]; nlinarith
  have hpow : ∀ r : ℕ, (1 - α) ^ (2 * r) = (1 - a) ^ r := fun r => by
    rw [pow_mul]; congr 1; dsimp [a]; ring
  simp_rw [hpow]
  have hterm : ∀ r ∈ Finset.Icc 1 (2 * n),
      Real.log (1 + ((r + 1 : ℕ) : ℝ) * a) - Real.log (1 + (r : ℝ) * a) ≤
        (1 - (1 - a) ^ r) / (r : ℝ) := fun r hr => by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hden_pos : 0 < 1 + (r : ℝ) * a := by positivity
    have hnum_pos : 0 < 1 + ((r + 1 : ℕ) : ℝ) * a := by positivity
    have hlog : Real.log (1 + ((r + 1 : ℕ) : ℝ) * a) - Real.log (1 + (r : ℝ) * a) ≤
        a / (1 + (r : ℝ) * a) := by
      rw [← Real.log_div hnum_pos.ne' hden_pos.ne']
      have h := Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)
      have hdiff : (1 + ((r + 1 : ℕ) : ℝ) * a) / (1 + (r : ℝ) * a) - 1 = a / (1 + (r : ℝ) * a) := by
        push_cast; field_simp [hden_pos.ne']; ring
      linarith
    have h1 := one_sub_pow_mul_le ha_pos.le (by linarith) r
    have halg : a / (1 + (r : ℝ) * a) ≤ (1 - (1 - a) ^ r) / (r : ℝ) := by
      rw [div_le_div_iff₀ hden_pos hr_pos]; nlinarith
    linarith
  have htel : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m,
      (Real.log (1 + ((r + 1 : ℕ) : ℝ) * a) - Real.log (1 + (r : ℝ) * a)) =
      Real.log (1 + ((m + 1 : ℕ) : ℝ) * a) - Real.log (1 + a) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]; ring
  have hsum := Finset.sum_le_sum hterm
  rw [htel (2 * n)] at hsum
  have hnum_ge : (k : ℝ) + 1 ≤ 1 + ((2 * n + 1 : ℕ) : ℝ) * a := by
    have h2na : (2 * (n : ℝ)) * a = (k : ℝ) * (2 - α) := by
      rw [ha_eq]; dsimp [α]; field_simp [show (n : ℝ) ≠ 0 by positivity]
    have h2na_ge : (k : ℝ) ≤ (2 * (n : ℝ)) * a := by rw [h2na]; nlinarith
    push_cast; nlinarith
  have hden_le : 1 + a ≤ 2 := by linarith
  have hlog_ge : Real.log ((k : ℝ) + 1) - Real.log 2 ≤
      Real.log (1 + ((2 * n + 1 : ℕ) : ℝ) * a) - Real.log (1 + a) := by
    have h1 : Real.log ((k : ℝ) + 1) ≤ Real.log (1 + ((2 * n + 1 : ℕ) : ℝ) * a) :=
      Real.log_le_log (by positivity) hnum_ge
    have h2 : Real.log (1 + a) ≤ Real.log 2 := Real.log_le_log (by positivity) hden_le
    linarith
  linarith

private lemma phi_upper_bound {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∑ r ∈ Finset.Icc 1 (2 * n), (1 - (1 - (k : ℝ) / (2 * (n : ℝ))) ^ (2 * r)) / (r : ℝ) ≤
      Real.log ((k : ℝ) + 1) + 3 / 2 + Real.log 2 := by
  set α : ℝ := (k : ℝ) / (2 * (n : ℝ))
  set a : ℝ := 1 - (1 - α) ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / 2 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    linarith
  have ha_eq : a = α * (2 - α) := by dsimp [a]; ring
  have ha_pos : 0 < a := by rw [ha_eq]; nlinarith
  have ha_le : a ≤ 3 / 4 := by rw [ha_eq]; nlinarith
  have h2na_le : 2 * (n : ℝ) * a ≤ 2 * (k : ℝ) := by
    rw [ha_eq]; dsimp [α]
    have h1 : 2 * (n : ℝ) * ((k : ℝ) / (2 * (n : ℝ)) * (2 - (k : ℝ) / (2 * (n : ℝ)))) =
        (k : ℝ) * (2 - α) := by dsimp [α]; field_simp [hn_pos.ne']
    rw [h1]; nlinarith
  have ha_ge : 3 / (4 * (n : ℝ)) ≤ a := by
    rw [ha_eq]; dsimp [α]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have h1 : 1 / (2 * (n : ℝ)) ≤ (k : ℝ) / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hk_ge1 (by positivity)
    have h2 : (3 / 2 : ℝ) ≤ 2 - (k : ℝ) / (2 * (n : ℝ)) := by linarith
    have h34 : 3 / (4 * (n : ℝ)) = (1 / (2 * (n : ℝ))) * (3 / 2) := by ring
    rw [h34]; nlinarith [show (0 : ℝ) < 1 / (2 * (n : ℝ)) by positivity]
  have hpow : ∀ r : ℕ, (1 - α) ^ (2 * r) = (1 - a) ^ r := fun r => by
    rw [pow_mul]; congr 1; dsimp [a]; ring
  simp_rw [hpow]
  set M := Nat.floor (1 / a)
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]; rw [Nat.one_le_floor_iff]; rw [le_div_iff₀ ha_pos]; linarith
  have hM_le_inv : (M : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hinv_lt_M1 : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  have hM_le_2n1 : M + 1 ≤ 2 * n := by
    have hinv_le : 1 / a ≤ 4 * (n : ℝ) / 3 := by
      rw [div_le_div_iff₀ ha_pos (by positivity)]
      have hmul : 3 ≤ 4 * (n : ℝ) * a := by
        have := mul_le_mul_of_nonneg_left ha_ge (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
        have hr : 4 * (n : ℝ) * (3 / (4 * (n : ℝ))) = 3 := by field_simp [hn_pos.ne']
        linarith
      linarith
    have hM_real : (M : ℝ) ≤ 4 * (n : ℝ) / 3 := hM_le_inv.trans hinv_le
    have hM_nat : 3 * M ≤ 4 * n := by
      have : (3 * M : ℝ) ≤ (4 * n : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hsplit : Finset.Icc 1 (2 * n) =
      Finset.Icc 1 M ∪ ({M + 1} ∪ Finset.Icc (M + 2) (2 * n)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj1 : Disjoint (Finset.Icc 1 M) ({M + 1} ∪ Finset.Icc (M + 2) (2 * n)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hr1 hr2; omega
  have hdisj2 : Disjoint ({M + 1} : Finset ℕ) (Finset.Icc (M + 2) (2 * n)) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_Icc, Finset.mem_singleton] at hr1 hr2; omega
  rw [hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
  have hpart1 : ∑ r ∈ Finset.Icc 1 M, (1 - (1 - a) ^ r) / (r : ℝ) ≤ 1 := by
    have hle : ∑ r ∈ Finset.Icc 1 M, (1 - (1 - a) ^ r) / (r : ℝ) ≤ ∑ _r ∈ Finset.Icc 1 M, a := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_pos : (0 : ℝ) < (r : ℝ) := by have := (Finset.mem_Icc.mp hr).1; positivity
      rw [div_le_iff₀ hr_pos]; linarith [bernoulli_sub_le ha_pos.le (by linarith) r]
    calc ∑ r ∈ Finset.Icc 1 M, (1 - (1 - a) ^ r) / (r : ℝ)
        ≤ ∑ _r ∈ Finset.Icc 1 M, a := hle
      _ = (M : ℝ) * a := by
          rw [Finset.sum_const, Nat.card_Icc, show M + 1 - 1 = M by omega, nsmul_eq_mul]
      _ ≤ 1 := by rw [← le_div_iff₀ ha_pos]; exact hM_le_inv
  have hpart2 : (1 - (1 - a) ^ (M + 1)) / ((M + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    have h1 : 0 ≤ (1 - a) ^ (M + 1) := pow_nonneg (by linarith) _
    have hM2 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ M + 1 by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpart3 : ∑ r ∈ Finset.Icc (M + 2) (2 * n), (1 - (1 - a) ^ r) / (r : ℝ) ≤
      Real.log ((k : ℝ) + 1) + Real.log 2 := by
    have hle : ∑ r ∈ Finset.Icc (M + 2) (2 * n), (1 - (1 - a) ^ r) / (r : ℝ) ≤
        ∑ r ∈ Finset.Icc (M + 2) (2 * n), (Real.log (r : ℝ) - Real.log ((r - 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have hr2 : 2 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hrm1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
        have : 1 ≤ r - 1 := by omega
        positivity
      have h1 : 0 ≤ (1 - a) ^ r := pow_nonneg (by linarith) _
      have hstep1 : (1 - (1 - a) ^ r) / (r : ℝ) ≤ 1 / (r : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hr_pos.le
      have hlog := Real.log_le_sub_one_of_pos (div_pos hrm1_pos hr_pos)
      rw [Real.log_div hrm1_pos.ne' hr_pos.ne'] at hlog
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
      have hdiff : ((r - 1 : ℕ) : ℝ) / (r : ℝ) - 1 = -(1 / (r : ℝ)) := by
        rw [hcast]; field_simp [hr_pos.ne']; ring
      linarith
    have htel : ∀ d : ℕ, ∑ r ∈ Finset.Icc (M + 2) (M + 1 + d),
        (Real.log (r : ℝ) - Real.log ((r - 1 : ℕ) : ℝ)) =
        Real.log ((M + 1 + d : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
      intro d; induction d with
      | zero =>
        have hempty : Finset.Icc (M + 2) (M + 1 + 0) = ∅ := by ext r; simp
        rw [hempty, Finset.sum_empty]; simp
      | succ d ih =>
        have hsplit' : Finset.Icc (M + 2) (M + 1 + (d + 1)) =
            insert (M + 1 + (d + 1)) (Finset.Icc (M + 2) (M + 1 + d)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : M + 1 + (d + 1) ∉ Finset.Icc (M + 2) (M + 1 + d) := by simp
        rw [hsplit', Finset.sum_insert hnot, ih]
        have hsub : M + 1 + (d + 1) - 1 = M + 1 + d := by omega
        rw [hsub]; ring
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hM_le_2n1
    rw [hd, htel d, ← hd] at hle
    have hratio : ((2 * n : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < ((M + 1 : ℕ) : ℝ) * a := by
        push_cast; rw [← div_lt_iff₀ ha_pos]; exact hinv_lt_M1
      have h2 : 2 * (n : ℝ) ≤ 2 * (n : ℝ) * (((M + 1 : ℕ) : ℝ) * a) := by nlinarith
      have h3 : 2 * (n : ℝ) * (((M + 1 : ℕ) : ℝ) * a) = ((M + 1 : ℕ) : ℝ) * (2 * (n : ℝ) * a) := by ring
      have h4 : ((M + 1 : ℕ) : ℝ) * (2 * (n : ℝ) * a) ≤ ((M + 1 : ℕ) : ℝ) * (2 * ((k : ℝ) + 1)) := by
        nlinarith [show (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) by positivity]
      have hfin : 2 * (n : ℝ) ≤ 2 * ((k : ℝ) + 1) * ((M + 1 : ℕ) : ℝ) := by linarith
      simpa [Nat.cast_mul, Nat.cast_add] using hfin
    have hlog_le : Real.log ((2 * n : ℕ) : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤
        Real.log ((k : ℝ) + 1) + Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      calc Real.log (((2 * n : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))
          ≤ Real.log (2 * ((k : ℝ) + 1)) := Real.log_le_log (by positivity) hratio
        _ = Real.log ((k : ℝ) + 1) + Real.log 2 := by
            rw [Real.log_mul (by norm_num) (by positivity)]; ring
    linarith
  linarith

private lemma factorial_gap_bounds : ∀ k : ℕ,
    0 ≤ (k : ℝ) * Real.log ((k : ℝ) + 1) - Real.log ((k !) : ℝ) ∧
      (k : ℝ) * Real.log ((k : ℝ) + 1) - Real.log ((k !) : ℝ) ≤ (k : ℝ) := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
    have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog_ub : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [hpos1.ne']; ring
      linarith
    have hlog_lb : 0 ≤ Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) :=
      Real.log_nonneg ((one_le_div hpos1).mpr (by linarith))
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog_ub hlog_lb
    have hmul_ub : ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_ub hpos1.le
      rwa [mul_one_div_cancel hpos1.ne'] at this
    have hmul_lb : 0 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) :=
      mul_nonneg hpos1.le hlog_lb
    push_cast
    have hdiff : ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1 + 1) - (Real.log ((k : ℝ) + 1) + Real.log ((k !) : ℝ)) =
        ((k : ℝ) * Real.log ((k : ℝ) + 1) - Real.log ((k !) : ℝ)) +
          ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; ring
    rw [hdiff]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- **Theorem 1a (`2B.1`)**: Real-valued disk `20 M^2` energy squaring. -/
private theorem thm1a_real_disk_20 {n : ℕ} (h : (Fin n → Bool) → ℂ) (M : ℝ)
    (hh : ∀ x, ‖h x‖ ≤ M) (hreal : ∀ x, (h x).im = 0) :
    ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (h ^ 2) S ≤
      20 * M ^ 2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc h S := by
  have hM : 0 ≤ M := le_trans (norm_nonneg (h (fun _ => false))) (hh (fun _ => false))
  rw [← avg_norm_lap_sq (h ^ 2), ← avg_norm_lap_sq h]
  let Γ : (Fin n → Bool) → ℂ := fun x => ∑ j : Fin n, lc h j x ^ 2
  let Γc : (Fin n → Bool) → ℂ := fun x => starRingEnd ℂ (Γ x)
  let Lh : (Fin n → Bool) → ℂ := fun x => ∑ j : Fin n, lc h j x
  have hcdc : ∀ x, ∑ j : Fin n, lc (h ^ 2) j x = 2 * h x * Lh x - 2 * Γ x := fun x => by
    have hj : ∀ j : Fin n, lc (h ^ 2) j x = 2 * h x * lc h j x - 2 * lc h j x ^ 2 := fun j => by
      simp only [lc, Pi.pow_apply]; ring
    simp_rw [hj, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp [Lh, Γ]
  have hexp : ∀ x, ‖∑ j : Fin n, lc (h ^ 2) j x‖ ^ 2 =
      4 * ‖h x * Lh x‖ ^ 2 + 4 * ‖Γ x‖ ^ 2 - 8 * (Γc x * (h x * Lh x)).re := fun x => by
    rw [hcdc x]; dsimp [Γc]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have havg_exp : avg (fun x => ‖∑ j : Fin n, lc (h ^ 2) j x‖ ^ 2) =
      4 * avg (fun x => ‖h x * Lh x‖ ^ 2) + 4 * avg (fun x => ‖Γ x‖ ^ 2) -
        8 * avg (fun x => (Γc x * (h x * Lh x)).re) := by
    rw [congrArg avg (funext hexp), avg_sub, avg_add, avg_const_mul, avg_const_mul, avg_const_mul]
  have hcross : avg (fun x => (Γc x * (h x * Lh x)).re) =
      avg (fun x => ‖Γ x‖ ^ 2) +
        ∑ j : Fin n, avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) := by
    have hsplit : avg (fun x => (Γc x * (h x * Lh x)).re) =
        ∑ j : Fin n, avg (fun x => ((Γc x * h x) * lc h j x).re) := by
      rw [← avg_sum]; refine congrArg avg (funext fun x => ?_)
      dsimp [Lh]; rw [Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by congr 1; ring
    rw [hsplit]
    have hterm_j : ∀ j : Fin n, avg (fun x => ((Γc x * h x) * lc h j x).re) =
        avg (fun x => (Γc x * lc h j x ^ 2).re) +
          avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) := fun j => by
      rw [avg_complex_lc_symm (fun x => Γc x * h x) h j]
      have hprod : ∀ x, lc (fun y => Γc y * h y) j x * lc h j x =
          mc Γc j x * lc h j x ^ 2 + lc Γc j x * mc h j x * lc h j x := fun x => by
        unfold lc mc; ring
      have hre : ∀ x, (lc (fun y => Γc y * h y) j x * lc h j x).re =
          (mc Γc j x * lc h j x ^ 2).re + (lc Γc j x * mc h j x * lc h j x).re := fun x => by
        rw [hprod x, Complex.add_re]
      rw [congrArg avg (funext hre), avg_add]
      congr 1
      have hflip := avg_flip j (fun x => (Γc (fl x j) * lc h j x ^ 2).re)
      have hsq_fl : ∀ x, lc h j (fl x j) ^ 2 = lc h j x ^ 2 := fun x => by
        unfold lc; rw [fl_fl]; ring
      simp_rw [fl_fl, hsq_fl] at hflip
      have hmc : avg (fun x => (mc Γc j x * lc h j x ^ 2).re) =
          (avg (fun x => (Γc x * lc h j x ^ 2).re) +
           avg (fun x => (Γc (fl x j) * lc h j x ^ 2).re)) / 2 := by
        rw [← avg_add, show (avg (fun x => (Γc x * lc h j x ^ 2).re + (Γc (fl x j) * lc h j x ^ 2).re)) / 2 =
          (1 / 2 : ℝ) * avg (fun x => (Γc x * lc h j x ^ 2).re + (Γc (fl x j) * lc h j x ^ 2).re) by ring,
          ← avg_const_mul]
        refine congrArg avg (funext fun x => ?_)
        have hc : mc Γc j x * lc h j x ^ 2 =
            ((1 / 2 : ℝ) : ℂ) * (Γc x * lc h j x ^ 2 + Γc (fl x j) * lc h j x ^ 2) := by
          unfold mc; push_cast; ring
        have := congrArg Complex.re hc
        simpa [Complex.mul_re, Complex.add_re] using this
      linarith
    simp_rw [hterm_j, Finset.sum_add_distrib]
    congr 1
    rw [← avg_sum]; refine congrArg avg (funext fun x => ?_)
    rw [← Complex.re_sum, ← Finset.mul_sum]
    change (starRingEnd ℂ (Γ x) * Γ x).re = ‖Γ x‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring
  have hΓ_norm : ∀ x, ‖Γ x‖ = ∑ j : Fin n, ‖lc h j x‖ ^ 2 := fun x => by
    have hlc_sq : ∀ j : Fin n, lc h j x ^ 2 = ((‖lc h j x‖ ^ 2 : ℝ) : ℂ) := fun j => by
      have him : (lc h j x).im = 0 := by
        unfold lc; simp [Complex.div_ofNat_im, Complex.sub_im, hreal]
      have hre : lc h j x = ((lc h j x).re : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      push_cast; rfl
    have hΓ_eq : Γ x = (((∑ j : Fin n, ‖lc h j x‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp [Γ]; simp_rw [hlc_sq]; push_cast; rfl
    rw [hΓ_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
  have herr_cs : -(∑ j : Fin n, avg (fun x => (lc Γc j x * mc h j x * lc h j x).re)) ≤
      2 * M * Real.sqrt (avg (fun x => ‖Γ x‖ ^ 2)) * Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2)) := by
    have hlc_Γc : ∀ j x, ‖lc Γc j x‖ ≤
        ∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc h k) j x‖ * ‖lc (lc h k) j x‖ := fun j x => by
      have hsub : lc Γc j x =
          ∑ k ∈ Finset.univ.erase j, lc (fun y => starRingEnd ℂ (lc h k y ^ 2)) j x := by
        have h1 : lc Γc j x = ∑ k : Fin n, lc (fun y => starRingEnd ℂ (lc h k y ^ 2)) j x := by
          change (Γc x - Γc (fl x j)) / 2 =
            ∑ k : Fin n, (starRingEnd ℂ (lc h k x ^ 2) - starRingEnd ℂ (lc h k (fl x j) ^ 2)) / 2
          dsimp [Γc, Γ]; simp_rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hself : lc (fun y => starRingEnd ℂ (lc h j y ^ 2)) j x = 0 := by
          have hfl : lc h j (fl x j) ^ 2 = lc h j x ^ 2 := by unfold lc; rw [fl_fl]; ring
          change (starRingEnd ℂ (lc h j x ^ 2) - starRingEnd ℂ (lc h j (fl x j) ^ 2)) / 2 = 0
          rw [hfl, sub_self, zero_div]
        rw [hself, zero_add]
      rw [hsub]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have hsq_lc : lc (fun y => starRingEnd ℂ (lc h k y ^ 2)) j x =
          2 * starRingEnd ℂ (mc (lc h k) j x) * starRingEnd ℂ (lc (lc h k) j x) := by
        unfold lc mc; simp only [map_pow, map_div₀, map_add, map_sub, map_ofNat]; ring
      rw [hsq_lc, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_conj, Complex.norm_conj]
    have hmc_h : ∀ j x, ‖mc h j x‖ ≤ M := fun j x => by
      unfold mc; rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (h x) (h (fl x j)), hh x, hh (fl x j)]
    have hle_j : ∀ j : Fin n, -avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) ≤
        2 * M * avg (fun x => ∑ k ∈ Finset.univ.erase j,
          (‖lc h j x‖ * ‖mc (lc h k) j x‖) * ‖lc (lc h k) j x‖) := fun j => by
      have hneg_avg : -avg (fun x => (lc Γc j x * mc h j x * lc h j x).re) =
          avg (fun x => -(lc Γc j x * mc h j x * lc h j x).re) := by
        have h0 := avg_const_mul (-1) (fun x => (lc Γc j x * mc h j x * lc h j x).re)
        simp only [neg_one_mul] at h0; exact h0.symm
      rw [hneg_avg, ← avg_const_mul]
      refine avg_mono fun x => ?_
      have h1 : -(lc Γc j x * mc h j x * lc h j x).re ≤ ‖lc Γc j x‖ * ‖mc h j x‖ * ‖lc h j x‖ := by
        calc -(lc Γc j x * mc h j x * lc h j x).re
            ≤ |(lc Γc j x * mc h j x * lc h j x).re| := neg_le_abs _
          _ ≤ ‖lc Γc j x * mc h j x * lc h j x‖ := Complex.abs_re_le_norm _
          _ = ‖lc Γc j x‖ * ‖mc h j x‖ * ‖lc h j x‖ := by rw [norm_mul, norm_mul]
      have h2 : ‖lc Γc j x‖ * ‖mc h j x‖ * ‖lc h j x‖ ≤
          (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc h k) j x‖ * ‖lc (lc h k) j x‖) * M * ‖lc h j x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hlc_Γc j x) (hmc_h j x) (norm_nonneg _)
          (Finset.sum_nonneg fun k _ => by positivity)) (norm_nonneg _)
      have h3 : (∑ k ∈ Finset.univ.erase j, 2 * ‖mc (lc h k) j x‖ * ‖lc (lc h k) j x‖) * M * ‖lc h j x‖ =
          2 * M * ∑ k ∈ Finset.univ.erase j, (‖lc h j x‖ * ‖mc (lc h k) j x‖) * ‖lc (lc h k) j x‖ := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hle_j j
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
    have hcs := mul_le_mul_of_nonneg_left (grad_mixed_cs h) (by linarith : 0 ≤ 2 * M)
    have hΓ_avg : avg (fun x => (∑ j : Fin n, ‖lc h j x‖ ^ 2) ^ 2) = avg (fun x => ‖Γ x‖ ^ 2) :=
      congrArg avg (funext fun x => by rw [hΓ_norm x])
    rw [hΓ_avg] at hcs
    linarith
  have h1st : avg (fun x => ‖h x * Lh x‖ ^ 2) ≤ M ^ 2 * avg (fun x => ‖Lh x‖ ^ 2) := by
    rw [← avg_const_mul]; refine avg_mono fun x => ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hh x, norm_nonneg (h x)]) (sq_nonneg _)
  set G := Real.sqrt (avg (fun x => ‖Γ x‖ ^ 2))
  set L2 := Real.sqrt (avg (fun x => ‖Lh x‖ ^ 2))
  have hG_sq : G ^ 2 = avg (fun x => ‖Γ x‖ ^ 2) := Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)
  have hL_sq : L2 ^ 2 = avg (fun x => ‖Lh x‖ ^ 2) := Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)
  have hcomp : 4 * M ^ 2 * L2 ^ 2 - 4 * G ^ 2 + 16 * M * G * L2 ≤ 20 * M ^ 2 * L2 ^ 2 := by
    nlinarith [sq_nonneg (G - 2 * M * L2)]
  rw [hG_sq, hL_sq] at hcomp
  rw [havg_exp, hcross]
  change (4 * avg (fun x => ‖h x * Lh x‖ ^ 2) + 4 * avg (fun x => ‖Γ x‖ ^ 2)) -
      8 * (avg (fun x => ‖Γ x‖ ^ 2) + ∑ j : Fin n, avg (fun x => (lc Γc j x * mc h j x * lc h j x).re)) ≤
    20 * M ^ 2 * avg (fun x => ‖Lh x‖ ^ 2)
  linarith

-- Markov kernel `Mker` and real lazy walk `QopR`
private noncomputable def QopR {n : ℕ} (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (3 * u x + (∑ j : Fin n, u (fl x j)) / (n : ℝ)) / 4

private noncomputable def Mker {n : ℕ} : ℕ → (Fin n → Bool) → (Fin n → Bool) → ℝ
  | 0, x, y => if y = x then 1 else 0
  | r + 1, x, y => (3 * Mker r x y + (∑ j : Fin n, Mker r (fl x j) y) / (n : ℝ)) / 4

private lemma Mker_nonneg {n : ℕ} (r : ℕ) (x y : Fin n → Bool) : 0 ≤ Mker r x y := by
  induction r generalizing x with
  | zero => dsimp [Mker]; split_ifs <;> norm_num
  | succ r ih =>
    dsimp [Mker]
    have h1 : 0 ≤ Mker r x y := ih x
    have h2 : 0 ≤ ∑ j : Fin n, Mker r (fl x j) y := Finset.sum_nonneg fun j _ => ih (fl x j)
    have h3 : 0 ≤ (∑ j : Fin n, Mker r (fl x j) y) / (n : ℝ) := div_nonneg h2 (Nat.cast_nonneg _)
    linarith

private lemma Mker_sum_right {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, Mker r x y = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  induction r generalizing x with
  | zero => simp [Mker]
  | succ r ih =>
    simp only [Mker, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [Finset.sum_comm]
    simp_rw [ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn_ne]; ring

private lemma Mker_sum_left {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (y : Fin n → Bool) :
    ∑ x : Fin n → Bool, Mker r x y = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  induction r with
  | zero => simp [Mker]
  | succ r ih =>
    simp only [Mker, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    rw [Finset.sum_comm]
    have hfl : ∀ j : Fin n, ∑ x : Fin n → Bool, Mker r (fl x j) y = 1 := fun j => by
      rw [← ih]
      exact Finset.sum_bij (fun x _ => fl x j) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congrArg (fun z => fl z j) h; simpa [fl_fl] using this)
        (fun b _ => ⟨fl b j, Finset.mem_univ _, fl_fl b j⟩) (fun _ _ => rfl)
    simp_rw [hfl, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn_ne]; ring

private lemma Qop_iter_eq_Mker {n : ℕ} (r : ℕ) (g : (Fin n → Bool) → ℂ) (x : Fin n → Bool) :
    Qop^[r] g x = ∑ y : Fin n → Bool, (Mker r x y : ℂ) * g y := by
  induction r generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Mker]
    have hite : ∀ y : Fin n → Bool, ((if y = x then (1 : ℝ) else 0 : ℝ) : ℂ) * g y =
        if y = x then g x else 0 := fun y => by split_ifs with h <;> simp [h]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | succ r ih =>
    have hstep : Qop^[r + 1] g x = ((3 / 4 : ℝ) : ℂ) * Qop^[r] g x +
        ((1 / (4 * (n : ℝ)) : ℝ) : ℂ) * ∑ j : Fin n, Qop^[r] g (fl x j) := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hstep, ih]
    simp_rw [ih]
    rw [Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp [Mker]; rw [← Finset.sum_mul]; push_cast; ring

private lemma QopR_iter_eq_Mker {n : ℕ} (r : ℕ) (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    QopR^[r] u x = ∑ y : Fin n → Bool, Mker r x y * u y := by
  induction r generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Mker]
    have hite : ∀ y : Fin n → Bool, (if y = x then (1 : ℝ) else 0) * u y =
        if y = x then u x else 0 := fun y => by split_ifs with h <;> simp [h]
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  | succ r ih =>
    have hstep : QopR^[r + 1] u x =
        (3 * QopR^[r] u x + (∑ j : Fin n, QopR^[r] u (fl x j)) / (n : ℝ)) / 4 := by
      rw [Function.iterate_succ_apply']; rfl
    rw [hstep, ih]
    simp_rw [ih]
    rw [Finset.mul_sum, Finset.sum_comm, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    dsimp [Mker]; rw [← Finset.sum_mul]; ring

private lemma Qop_ofReal_iter {n : ℕ} (r : ℕ) (u : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    Qop^[r] (fun y => (u y : ℂ)) x = ((QopR^[r] u x : ℝ) : ℂ) := by
  rw [Qop_iter_eq_Mker, QopR_iter_eq_Mker]; push_cast; rfl

private lemma Qop_im_zero_iter {n : ℕ} (r : ℕ) (g : (Fin n → Bool) → ℂ)
    (hg : ∀ x, (g x).im = 0) (x : Fin n → Bool) : (Qop^[r] g x).im = 0 := by
  rw [Qop_iter_eq_Mker, Complex.im_sum]
  refine Finset.sum_eq_zero fun y _ => ?_
  simp [Complex.mul_im, hg y]

private lemma Qop_var_dom {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (f : (Fin n → Bool) → ℂ)
    (x : Fin n → Bool) :
    ‖Qop^[r] (f ^ 2) x - (Qop^[r] f x) ^ 2‖ ≤
      QopR^[r] (fun y => ‖f y‖ ^ 2) x - ‖Qop^[r] f x‖ ^ 2 := by
  set μ : ℂ := Qop^[r] f x
  have hsum1 : (∑ y : Fin n → Bool, (Mker r x y : ℂ)) = 1 := by
    have := Mker_sum_right hn r x
    exact_mod_cast this
  have hμ : ∑ y : Fin n → Bool, (Mker r x y : ℂ) * f y = μ := (Qop_iter_eq_Mker r f x).symm
  have hid : Qop^[r] (f ^ 2) x - μ ^ 2 = ∑ y : Fin n → Bool, (Mker r x y : ℂ) * (f y - μ) ^ 2 := by
    have hexp : ∀ y : Fin n → Bool,
        (Mker r x y : ℂ) * (f y - μ) ^ 2 =
          (Mker r x y : ℂ) * (f ^ 2) y - 2 * μ * ((Mker r x y : ℂ) * f y) +
            μ ^ 2 * (Mker r x y : ℂ) := fun y => by simp only [Pi.pow_apply]; ring
    have hf2 : ∑ y : Fin n → Bool, (Mker r x y : ℂ) * (f ^ 2) y = Qop^[r] (f ^ 2) x :=
      (Qop_iter_eq_Mker r (f ^ 2) x).symm
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hf2, hμ, hsum1]; ring
  have hnorm_id : ∑ y : Fin n → Bool, Mker r x y * ‖f y - μ‖ ^ 2 =
      QopR^[r] (fun y => ‖f y‖ ^ 2) x - ‖μ‖ ^ 2 := by
    have hpt : ∀ y : Fin n → Bool, ‖f y - μ‖ ^ 2 =
        ‖f y‖ ^ 2 - 2 * (starRingEnd ℂ μ * f y).re + ‖μ‖ ^ 2 := fun y => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    have hmul : ∀ y : Fin n → Bool, Mker r x y * ‖f y - μ‖ ^ 2 =
        Mker r x y * ‖f y‖ ^ 2 - 2 * (starRingEnd ℂ μ * ((Mker r x y : ℂ) * f y)).re +
          Mker r x y * ‖μ‖ ^ 2 := fun y => by
      rw [hpt y]
      have hre : (starRingEnd ℂ μ * ((Mker r x y : ℂ) * f y)).re =
          Mker r x y * (starRingEnd ℂ μ * f y).re := by
        rw [show starRingEnd ℂ μ * ((Mker r x y : ℂ) * f y) =
            (Mker r x y : ℂ) * (starRingEnd ℂ μ * f y) by ring, Complex.re_ofReal_mul]
      rw [hre]; ring
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Complex.re_sum, ← Finset.mul_sum, hμ, Mker_sum_right hn r x,
      ← QopR_iter_eq_Mker]
    have hμsq : (starRingEnd ℂ μ * μ).re = ‖μ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]; ring
    rw [hμsq]; ring
  rw [hid, ← hnorm_id]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Mker_nonneg r x y), norm_pow]

private lemma QopR_l1_contraction {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (u : (Fin n → Bool) → ℝ) :
    avg (fun x => |QopR^[r] u x|) ≤ avg (fun x => |u x|) := by
  unfold avg
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ x : Fin n → Bool, |QopR^[r] u x|
      = ∑ x : Fin n → Bool, |∑ y : Fin n → Bool, Mker r x y * u y| := by
        simp_rw [QopR_iter_eq_Mker]
    _ ≤ ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, Mker r x y * |u y| := by
        refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (Mker_nonneg r x y)]
    _ = ∑ y : Fin n → Bool, (∑ x : Fin n → Bool, Mker r x y) * |u y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ y : Fin n → Bool, |u y| := by simp_rw [Mker_sum_left hn r, one_mul]

private lemma QopR_nonneg {n : ℕ} (r : ℕ) (u : (Fin n → Bool) → ℝ) (hu : ∀ x, 0 ≤ u x)
    (x : Fin n → Bool) : 0 ≤ QopR^[r] u x := by
  rw [QopR_iter_eq_Mker]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (Mker_nonneg r x y) (hu y)

private lemma QopR_comm_lap {n : ℕ} (r : ℕ) (u : (Fin n → Bool) → ℝ) :
    (fun x => ∑ j : Fin n, (QopR^[r] u x - QopR^[r] u (fl x j)) / 2) =
      QopR^[r] (fun x => ∑ j : Fin n, (u x - u (fl x j)) / 2) := by
  have h1 : ∀ v : (Fin n → Bool) → ℝ,
      (fun x => ∑ j : Fin n, (QopR v x - QopR v (fl x j)) / 2) =
        QopR (fun x => ∑ j : Fin n, (v x - v (fl x j)) / 2) := fun v => by
    ext x
    have hfl : ∀ j : Fin n, QopR v (fl x j) = QopR (fun y => v (fl y j)) x := fun j => by
      unfold QopR; congr 2; congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [fl_comm]
    have hsub : ∀ j : Fin n, (QopR v x - QopR v (fl x j)) / 2 =
        QopR (fun y => (v y - v (fl y j)) / 2) x := fun j => by
      rw [hfl j]; unfold QopR
      have h1 : ∑ k : Fin n, (v (fl x k) - v (fl (fl x k) j)) / 2 =
          (∑ k : Fin n, v (fl x k) - ∑ k : Fin n, v (fl (fl x k) j)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
      rw [h1]; ring
    simp_rw [hsub]
    unfold QopR
    dsimp only
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ j : Fin n, (∑ k : Fin n, (v (fl x k) - v (fl (fl x k) j)) / 2) / (n : ℝ) =
        (∑ k : Fin n, ∑ j : Fin n, (v (fl x k) - v (fl (fl x k) j)) / 2) / (n : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_comm]
    rw [h2]
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih]

-- Shared CS bound over r ∈ Icc 1 (2*n) with tightened constant √(5/3)
private lemma polar_mehler_cs_pair {n : ℕ} (hn : 1 ≤ n) (h f : (Fin n → Bool) → ℂ) :
    ∑ r ∈ Finset.Icc 1 (2 * n),
      (Real.sqrt (avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2)) / (r : ℝ)) *
        Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) ≤
    Real.sqrt ((5 / 3 : ℝ) * (∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S) *
      (∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S)) := by
  set I_h := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S
  set I_f := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
  have hIh_nn : 0 ≤ I_h := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hIf_nn : 0 ≤ I_f := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hsum_diff : ∑ r ∈ Finset.Icc 1 (2 * n), avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2) / (r : ℝ) ^ 2 ≤
      ((5 / 2 : ℝ) / (2 * (n : ℝ))) * I_h := by
    have hpar : ∀ r : ℕ, avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2) =
        ∑ S : Finset (Fin n), (1 - (1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ r) ^ 2 * Pc h S := fun r => by
      rw [← parseval_complex (fun x => h x - Qop^[r] h x)]
      refine Finset.sum_congr rfl fun S _ => ?_
      unfold Pc; rw [fhc_sub, fhc_Qop_iter hn]
      have hfac : fhc h S - (((1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ r : ℝ) : ℂ) * fhc h S =
          (((1 - (1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ r : ℝ) : ℂ)) * fhc h S := by push_cast; ring
      rw [hfac, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hpar, Finset.sum_div]; rw [Finset.sum_comm]
    calc ∑ S : Finset (Fin n), ∑ r ∈ Finset.Icc 1 (2 * n),
            (1 - (1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ r) ^ 2 * Pc h S / (r : ℝ) ^ 2
        = ∑ S : Finset (Fin n), Pc h S *
            ∑ r ∈ Finset.Icc 1 (2 * n), (1 - (1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ r) ^ 2 / (r : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ S : Finset (Fin n), Pc h S * ((5 / 2 : ℝ) * ((S.card : ℝ) / (2 * (n : ℝ)))) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
            (sum_diff_over_r_sq_le hn ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))) (sq_nonneg _)
      _ = ((5 / 2 : ℝ) / (2 * (n : ℝ))) * I_h := by
          dsimp [I_h]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
  have hsum_E : ∑ r ∈ Finset.Icc 1 (2 * n), (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) ≤
      ((4 * (n : ℝ)) / 3) * I_f := by
    have hPc_iter : ∀ r S, Pc (Qop^[r] f) S = (1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ (2 * r) * Pc f S := fun r S => by
      unfold Pc; rw [fhc_Qop_iter hn, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, ← pow_mul, mul_comm r 2]
    simp_rw [hPc_iter]; rw [Finset.sum_comm]
    calc ∑ S : Finset (Fin n), ∑ r ∈ Finset.Icc 1 (2 * n),
            (S.card : ℝ) ^ 2 * ((1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ (2 * r) * Pc f S)
        = ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc f S *
            ∑ r ∈ Finset.Icc 1 (2 * n), ((1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ 2) ^ r := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [← pow_mul]; ring
      _ ≤ ∑ S : Finset (Fin n), ((4 * (n : ℝ)) / 3) * ((S.card : ℝ) * Pc f S) := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hS0 : S.card = 0
          · simp [hS0]
          · have hk1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
            have hkn : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
            set α := (S.card : ℝ) / (2 * (n : ℝ))
            have hα_pos : 0 < α := by dsimp [α]; positivity
            have hα_le : α ≤ 1 / 2 := by
              dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have : (S.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn; linarith
            have hq_lt1 : (1 - α) ^ 2 < 1 := by nlinarith
            have hgeom := sum_geom_Icc_le (sq_nonneg (1 - α)) hq_lt1 (2 * n)
            have hden : (3 / 2 : ℝ) * α ≤ 1 - (1 - α) ^ 2 := by nlinarith
            have hinv : 1 / (1 - (1 - α) ^ 2) ≤ 2 / (3 * α) := by
              rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
            have hle := hgeom.trans hinv
            have hmul := mul_le_mul_of_nonneg_left hle
              (show 0 ≤ (S.card : ℝ) ^ 2 * Pc f S from mul_nonneg (sq_nonneg _) (sq_nonneg _))
            have hrhs : (S.card : ℝ) ^ 2 * Pc f S * (2 / (3 * α)) = ((4 * (n : ℝ)) / 3) * ((S.card : ℝ) * Pc f S) := by
              dsimp [α]; field_simp [show (S.card : ℝ) ≠ 0 by positivity, show (n : ℝ) ≠ 0 by positivity]; ring
            linarith
      _ = ((4 * (n : ℝ)) / 3) * I_f := by rw [← Finset.mul_sum]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (2 * n))
    (fun r => Real.sqrt (avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2)) / (r : ℝ))
    (fun r => Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S))
  have hsq1 : ∑ r ∈ Finset.Icc 1 (2 * n), (Real.sqrt (avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2)) / (r : ℝ)) ^ 2 =
      ∑ r ∈ Finset.Icc 1 (2 * n), avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2) / (r : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun r _ => by rw [div_pow, Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)]
  have hsq2 : ∑ r ∈ Finset.Icc 1 (2 * n),
        (Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) ^ 2 =
      ∑ r ∈ Finset.Icc 1 (2 * n), ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S :=
    Finset.sum_congr rfl fun r _ =>
      Real.sq_sqrt (Finset.sum_nonneg fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hsq1, hsq2] at hcs
  have hB_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (2 * n), ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S :=
    Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hprod := le_trans hcs (mul_le_mul hsum_diff hsum_E hB_nn (mul_nonneg (by positivity) hIh_nn))
  have hsimp : (((5 / 2 : ℝ) / (2 * (n : ℝ))) * I_h) * (((4 * (n : ℝ)) / 3) * I_f) =
      (5 / 3 : ℝ) * I_h * I_f := by
    field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
  rw [hsimp] at hprod
  have hsq_r := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 3) hIh_nn) hIf_nn)
  nlinarith [Real.sqrt_nonneg ((5 / 3 : ℝ) * I_h * I_f)]

-- Shared Φ-to-log(#S + 1) transfer
private lemma polar_mehler_phi_transfer {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → ℂ)
    (hIf2 : (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 ≤
      ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S)
    (K : ℝ)
    (hPhi : ∑ r ∈ Finset.Icc 1 (2 * n),
        (((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 -
            ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S) -
          ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
            ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S)) / (r : ℝ) ≤
        K * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S) :
    ∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * (Pc (f ^ 2) S / 4 - Pc f S) ≤
      (K + 3 / 2 + 2 * Real.log 2) * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S := by
  set I_f := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
  set Φ : ℕ → ℝ := fun k =>
    ∑ r ∈ Finset.Icc 1 (2 * n), (1 - (1 - (k : ℝ) / (2 * (n : ℝ))) ^ (2 * r)) / (r : ℝ)
  have hLHS_eq : ∑ r ∈ Finset.Icc 1 (2 * n),
      (((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 - I_f) -
        ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
          ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S)) / (r : ℝ) =
      ∑ S : Finset (Fin n), (S.card : ℝ) * Φ S.card * (Pc (f ^ 2) S / 4 - Pc f S) := by
    have hPc_iter : ∀ (r : ℕ) (h : (Fin n → Bool) → ℂ) (S : Finset (Fin n)),
        Pc (Qop^[r] h) S = (1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ (2 * r) * Pc h S := fun r h S => by
      unfold Pc; rw [fhc_Qop_iter hn, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, ← pow_mul, mul_comm r 2]
    have hinner : ∀ r : ℕ,
        (((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 - I_f) -
          ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
            ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S)) / (r : ℝ) =
        ∑ S : Finset (Fin n), (S.card : ℝ) *
          ((1 - (1 - (S.card : ℝ) / (2 * (n : ℝ))) ^ (2 * r)) / (r : ℝ)) *
          (Pc (f ^ 2) S / 4 - Pc f S) := fun r => by
      dsimp [I_f]
      simp_rw [hPc_iter r (f ^ 2), hPc_iter r f]
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun S _ => by ring
    simp_rw [hinner]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [Φ]; rw [Finset.mul_sum, Finset.sum_mul]
  rw [hLHS_eq] at hPhi
  have hdecomp : ∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) *
        (Pc (f ^ 2) S / 4 - Pc f S) =
      (∑ S : Finset (Fin n), (S.card : ℝ) * Φ S.card * (Pc (f ^ 2) S / 4 - Pc f S)) +
      (∑ S : Finset (Fin n), (S.card : ℝ) * (Real.log ((S.card : ℝ) + 1) - Φ S.card) * (Pc (f ^ 2) S / 4)) +
      (∑ S : Finset (Fin n), (S.card : ℝ) * (Φ S.card - Real.log ((S.card : ℝ) + 1)) * Pc f S) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ => by ring
  have herr1 : ∑ S : Finset (Fin n), (S.card : ℝ) * (Real.log ((S.card : ℝ) + 1) - Φ S.card) * (Pc (f ^ 2) S / 4) ≤
      Real.log 2 * ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hlb := phi_lower_bound hn (Nat.pos_of_ne_zero hS0) ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
      have hdiff : Real.log ((S.card : ℝ) + 1) - Φ S.card ≤ Real.log 2 := by dsimp [Φ]; linarith
      have hnn : 0 ≤ (S.card : ℝ) * (Pc (f ^ 2) S / 4) :=
        mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sq_nonneg _) (by norm_num))
      nlinarith
  have herr2 : ∑ S : Finset (Fin n), (S.card : ℝ) * (Φ S.card - Real.log ((S.card : ℝ) + 1)) * Pc f S ≤
      (3 / 2 + Real.log 2) * I_f := by
    dsimp [I_f]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · have hub := phi_upper_bound hn (Nat.pos_of_ne_zero hS0) ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
      have hdiff : Φ S.card - Real.log ((S.card : ℝ) + 1) ≤ 3 / 2 + Real.log 2 := by dsimp [Φ]; linarith
      have hnn : 0 ≤ (S.card : ℝ) * Pc f S := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      nlinarith
  have hlog2_I : Real.log 2 * ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4) ≤ Real.log 2 * I_f :=
    mul_le_mul_of_nonneg_left hIf2 (Real.log_pos one_lt_two).le
  rw [hdecomp]; linarith

/-- **Theorem 1b (`3A`)**: Sharpened discrete-only `S^1` Polar–Mehler (`≤ 21 I`, factorial `≤ 22 I`). -/
private theorem thm1b_polar_mehler_21 {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * (Pc (f ^ 2) S / 4 - Pc f S)) ≤
      21 * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S ∧
    (∑ S : Finset (Fin n), Real.log ((S.card !) : ℝ) * (Pc (f ^ 2) S / 4 - Pc f S)) ≤
      22 * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S := by
  by_cases hn0 : n = 0
  · subst hn0
    have hcard0 : ∀ S : Finset (Fin 0), S.card = 0 := fun S => by
      have : S = ∅ := Subsingleton.elim S ∅; simp [this]
    simp [hcard0]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  set I_f : ℝ := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
  have hI_nn : 0 ≤ I_f := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hf_le1 : ∀ x, ‖f x‖ ≤ 1 := fun x => (hf x).le
  have hI_f_id : I_f - (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 =
      ∑ j : Fin n, avg (fun x => ‖lc f j x‖ ^ 4) := by
    have h := inf_sub_sq_quarter f
    have h0 : avg (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) = 0 := by
      have : (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) = fun _ => 0 := by
        ext x; rw [hf x]; ring
      rw [this, avg_const]
    linarith
  have hI_f2_le : (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 ≤ I_f := by
    have h4_nn : 0 ≤ ∑ j : Fin n, avg (fun x => ‖lc f j x‖ ^ 4) :=
      Finset.sum_nonneg fun j _ => avg_nonneg fun x => by positivity
    linarith
  have hstep : ∀ r : ℕ,
      ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 - I_f) -
        ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
          ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S) ≤
        (6 + 2 * Real.sqrt 13) * Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) *
          Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) := by
    intro r
    let fr := Qop^[r] f
    have hfr_le : ∀ x, ‖fr x‖ ≤ 1 := norm_Qop_iter_le hn r f hf_le1
    set E_fr := ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc fr S
    have h1mfr : ∀ x, 1 - ‖fr x‖ ^ 2 ≤ 2 * ‖f x - fr x‖ := fun x => by
      have h1 : 1 - ‖fr x‖ ^ 2 = (1 + ‖fr x‖) * (‖f x‖ - ‖fr x‖) := by rw [hf x]; ring
      have h2 : ‖f x‖ - ‖fr x‖ ≤ ‖f x - fr x‖ := by
        linarith [le_abs_self (‖f x‖ - ‖fr x‖), abs_norm_sub_norm_le (f x) (fr x)]
      rw [h1]; nlinarith [hfr_le x, norm_nonneg (fr x), norm_nonneg (f x - fr x)]
    have hA : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc fr S) -
          (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) / 4) -
        (I_f - (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4) ≤
        6 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2)) * Real.sqrt E_fr := by
      rw [inf_sub_sq_quarter fr, hI_f_id]
      have hI4 := I4_Qop_iter_le hn r f
      have havg_le : avg (fun x => (1 - ‖fr x‖ ^ 2) * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) ≤
          2 * avg (fun x => ‖f x - fr x‖ * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) := by
        rw [← avg_const_mul]
        refine avg_mono fun x => by
          have hg : 0 ≤ ∑ j : Fin n, ‖lc fr j x‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
          nlinarith [h1mfr x]
      have hcs := avg_mul_le_sqrt_mul_sqrt (fun x => ‖f x - fr x‖) (fun x => ∑ j : Fin n, ‖lc fr j x‖ ^ 2)
      have hgl4 := thm2_grad_l4 fr 1 hfr_le
      rw [one_pow, mul_one, avg_norm_lap_sq] at hgl4
      have hsqrt_gl4 : Real.sqrt (avg (fun x => (∑ j : Fin n, ‖lc fr j x‖ ^ 2) ^ 2)) ≤ 3 * Real.sqrt E_fr := by
        have hr : Real.sqrt (9 * E_fr) = 3 * Real.sqrt E_fr := by
          rw [Real.sqrt_mul (by positivity), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← hr]; exact Real.sqrt_le_sqrt hgl4
      nlinarith [Real.sqrt_nonneg (avg (fun x => ‖f x - fr x‖ ^ 2))]
    have hB : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) -
          (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S)) / 4 ≤
        2 * Real.sqrt 13 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2)) * Real.sqrt E_fr := by
      let W : (Fin n → Bool) → ℂ := fun x => Qop^[r] (f ^ 2) x - (fr ^ 2) x
      have hadd : (fun x => (fr ^ 2) x + W x) = Qop^[r] (f ^ 2) := by ext x; dsimp [W]; ring
      have hpert := inf_pert_le (fr ^ 2) W
      rw [hadd] at hpert
      have h52 := thm1_disk_52 fr 1 hfr_le
      rw [one_pow, mul_one] at h52
      have hsqrt52 : Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (fr ^ 2) S) ≤
          2 * Real.sqrt 13 * Real.sqrt E_fr := by
        have hr : Real.sqrt (52 * E_fr) = 2 * Real.sqrt 13 * Real.sqrt E_fr := by
          rw [Real.sqrt_mul (by positivity), show (52 : ℝ) = 2 ^ 2 * 13 by norm_num,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        rw [← hr]; exact Real.sqrt_le_sqrt h52
      have hW_pt : ∀ x, ‖W x‖ ≤ 2 * ‖f x - fr x‖ := fun x => by
        have hdom := Qop_var_dom hn r f x
        have h1 : QopR^[r] (fun y => ‖f y‖ ^ 2) x = 1 := by
          rw [QopR_iter_eq_Mker]
          simp_rw [hf, one_pow, mul_one, Mker_sum_right hn r x]
        rw [h1] at hdom
        exact hdom.trans (h1mfr x)
      have hW_l2 : Real.sqrt (avg (fun x => ‖W x‖ ^ 2)) ≤
          2 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2)) := by
        have hsq : avg (fun x => ‖W x‖ ^ 2) ≤ 4 * avg (fun x => ‖f x - fr x‖ ^ 2) := by
          rw [← avg_const_mul]
          exact avg_mono fun x => by nlinarith [hW_pt x, norm_nonneg (W x)]
        have hr : Real.sqrt (4 * avg (fun x => ‖f x - fr x‖ ^ 2)) =
            2 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2)) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← hr]; exact Real.sqrt_le_sqrt hsq
      have h1 : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) -
            (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S)) / 4 ≤
          Real.sqrt 13 * Real.sqrt E_fr * Real.sqrt (avg (fun x => ‖W x‖ ^ 2)) := by
        have := mul_le_mul_of_nonneg_right hsqrt52 (Real.sqrt_nonneg (avg (fun x => ‖W x‖ ^ 2)))
        linarith
      have h2 := mul_le_mul_of_nonneg_left hW_l2 (mul_nonneg (Real.sqrt_nonneg 13) (Real.sqrt_nonneg E_fr))
      linarith
    linarith
  have hPhi : ∑ r ∈ Finset.Icc 1 (2 * n),
      (((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 - I_f) -
        ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
          ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S)) / (r : ℝ) ≤
      ((6 + 2 * Real.sqrt 13) * Real.sqrt (5 / 3)) * I_f := by
    have hsum := Finset.sum_le_sum fun r (hr : r ∈ Finset.Icc 1 (2 * n)) =>
      div_le_div_of_nonneg_right (hstep r) (by positivity : (0 : ℝ) ≤ (r : ℝ))
    have hrhs_rw : ∑ r ∈ Finset.Icc 1 (2 * n),
        ((6 + 2 * Real.sqrt 13) * Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) *
          Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) / (r : ℝ) =
        (6 + 2 * Real.sqrt 13) * ∑ r ∈ Finset.Icc 1 (2 * n),
          (Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) / (r : ℝ)) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
    rw [hrhs_rw] at hsum
    have hcs := polar_mehler_cs_pair hn f f
    have hsq : Real.sqrt ((5 / 3 : ℝ) * I_f * I_f) = Real.sqrt (5 / 3) * I_f := by
      rw [mul_assoc, ← sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hI_nn]
    rw [hsq] at hcs
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 6 + 2 * Real.sqrt 13)
    linarith
  have htr := polar_mehler_phi_transfer hn f hI_f2_le _ hPhi
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hsq13 : Real.sqrt 13 ≤ 3.61 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq53 : Real.sqrt (5 / 3) ≤ 1.3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hconst : (6 + 2 * Real.sqrt 13) * Real.sqrt (5 / 3) + 3 / 2 + 2 * Real.log 2 ≤ 21 := by
    nlinarith [Real.sqrt_nonneg 13, Real.sqrt_nonneg (5 / 3)]
  have hlog_bound : ∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) *
      (Pc (f ^ 2) S / 4 - Pc f S) ≤ 21 * I_f :=
    htr.trans (mul_le_mul_of_nonneg_right hconst hI_nn)
  have hfact_bound : ∑ S : Finset (Fin n), Real.log ((S.card !) : ℝ) * (Pc (f ^ 2) S / 4 - Pc f S) ≤ 22 * I_f := by
    have hdecomp : ∑ S : Finset (Fin n), Real.log ((S.card !) : ℝ) * (Pc (f ^ 2) S / 4 - Pc f S) =
        (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * (Pc (f ^ 2) S / 4 - Pc f S)) -
        (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1) - Real.log ((S.card !) : ℝ)) * (Pc (f ^ 2) S / 4)) +
        (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1) - Real.log ((S.card !) : ℝ)) * Pc f S) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    have h1 : 0 ≤ ∑ S : Finset (Fin n),
        ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1) - Real.log ((S.card !) : ℝ)) * (Pc (f ^ 2) S / 4) :=
      Finset.sum_nonneg fun S _ => mul_nonneg (factorial_gap_bounds S.card).1 (div_nonneg (sq_nonneg _) (by norm_num))
    have h2 : ∑ S : Finset (Fin n),
        ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1) - Real.log ((S.card !) : ℝ)) * Pc f S ≤ I_f :=
      Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_right (factorial_gap_bounds S.card).2 (sq_nonneg _)
    rw [hdecomp]; linarith
  exact ⟨hlog_bound, hfact_bound⟩

-- Shared pointwise bound for `{0} ∪ S^1` disk bridge: R_walk(r) ≤ (‖wr - w‖_2 + ‖fr - f‖_2) * √(E(fr))
private lemma disk_bridge_l1_id {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, f x = 0 ∨ ‖f x‖ = 1) :
    let w : (Fin n → Bool) → ℝ := fun x => 1 - ‖f x‖
    ∑ x : Fin n → Bool, |(n : ℝ) * w x - ∑ j : Fin n, w (fl x j)| =
      2 * ∑ x : Fin n → Bool, w x * ∑ j : Fin n, ‖f x - f (fl x j)‖ ^ 2 := by
  intro w
  have hw01 : ∀ x, w x = 0 ∨ w x = 1 := fun x => by
    rcases hf x with h0 | h1
    · right; dsimp [w]; rw [h0, norm_zero]; ring
    · left; dsimp [w]; rw [h1]; ring
  have hw_edge : ∀ x j, w x * ‖f x - f (fl x j)‖ ^ 2 = w x * (1 - w (fl x j)) := fun x j => by
    rcases hf x with h0 | h1
    · have hwx : w x = 1 := by dsimp [w]; rw [h0, norm_zero]; ring
      rw [hwx, one_mul, one_mul, h0, zero_sub, norm_neg]
      rcases hf (fl x j) with h0' | h1'
      · dsimp [w]; rw [h0', norm_zero]; ring
      · dsimp [w]; rw [h1']; ring
    · have hwx : w x = 0 := by dsimp [w]; rw [h1]; ring
      rw [hwx, zero_mul, zero_mul]
  have hpt_abs : ∀ x, |(n : ℝ) * w x - ∑ j : Fin n, w (fl x j)| =
      ∑ j : Fin n, (w x * (1 - w (fl x j)) + (1 - w x) * w (fl x j)) := fun x => by
    have hrew : (n : ℝ) * w x - ∑ j : Fin n, w (fl x j) = ∑ j : Fin n, (w x - w (fl x j)) := by
      symm; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrew]
    rcases hw01 x with hwx | hwx
    · have hneg : ∑ j : Fin n, (w x - w (fl x j)) = -∑ j : Fin n, w (fl x j) := by
        simp [hwx]
      rw [hneg, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun j _ => by rcases hw01 (fl x j) with h | h <;> linarith)]
      refine Finset.sum_congr rfl fun j _ => by rw [hwx]; ring
    · have hnn : 0 ≤ ∑ j : Fin n, (w x - w (fl x j)) :=
        Finset.sum_nonneg fun j _ => by rcases hw01 (fl x j) with h | h <;> linarith
      rw [abs_of_nonneg hnn]
      refine Finset.sum_congr rfl fun j _ => by rw [hwx]; ring
  simp_rw [hpt_abs, Finset.sum_add_distrib]
  have hrhs_eq : ∑ x : Fin n → Bool, w x * ∑ j : Fin n, ‖f x - f (fl x j)‖ ^ 2 =
      ∑ x : Fin n → Bool, ∑ j : Fin n, w x * (1 - w (fl x j)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => hw_edge x j
  rw [hrhs_eq]
  have hsym : ∑ x : Fin n → Bool, ∑ j : Fin n, (1 - w x) * w (fl x j) =
      ∑ x : Fin n → Bool, ∑ j : Fin n, w x * (1 - w (fl x j)) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x j => w x * (1 - w (fl x j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact Finset.sum_bij (fun x _ => fl x j) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by have := congrArg (fun z => fl z j) h; simpa [fl_fl] using this)
      (fun b _ => ⟨fl b j, Finset.mem_univ _, fl_fl b j⟩)
      (fun x _ => by rw [fl_fl]; ring)
  linarith

private lemma disk_bridge_step {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, f x = 0 ∨ ‖f x‖ = 1) (r : ℕ) :
    let w : (Fin n → Bool) → ℝ := fun x => 1 - ‖f x‖
    let wr := QopR^[r] w
    let fr := Qop^[r] f
    avg (fun x => wr x * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) -
      avg (fun x => w x * ∑ j : Fin n, ‖lc f j x‖ ^ 2) ≤
      (Real.sqrt (avg (fun x => (wr x - w x) ^ 2)) +
        Real.sqrt (avg (fun x => ‖fr x - f x‖ ^ 2))) *
      Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc fr S) := by
  intro w wr fr
  have hf_le1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by rcases hf x with h | h <;> simp [h]
  have hfr_le1 : ∀ x, ‖fr x‖ ≤ 1 := norm_Qop_iter_le hn r f hf_le1
  have hw0 : ∀ x, 0 ≤ w x := fun x => by dsimp [w]; linarith [hf_le1 x]
  have hw1 : ∀ x, w x ≤ 1 := fun x => by dsimp [w]; linarith [norm_nonneg (f x)]
  -- Carré du champ identity
  have hcdc : ∀ x, ∑ j : Fin n, ‖lc fr j x‖ ^ 2 =
      (starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re +
        (1 / 2 : ℝ) * ∑ j : Fin n, ((1 - ‖fr x‖ ^ 2) - (1 - ‖fr (fl x j)‖ ^ 2)) / 2 := fun x => by
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold lc
    rw [norm_div, Complex.norm_ofNat, div_pow, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.conj_re, Complex.conj_im]
    ring
  have hG_split : avg (fun x => wr x * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) =
      avg (fun x => wr x * (starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re) +
      (1 / 2 : ℝ) * avg (fun x => (∑ j : Fin n, (wr x - wr (fl x j)) / 2) * (1 - ‖fr x‖ ^ 2)) := by
    have h1 : avg (fun x => wr x * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) =
        avg (fun x => wr x * (starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re) +
        (1 / 2 : ℝ) * ∑ j : Fin n, avg (fun x => wr x * (((1 - ‖fr x‖ ^ 2) - (1 - ‖fr (fl x j)‖ ^ 2)) / 2)) := by
      rw [← avg_sum, ← avg_const_mul, ← avg_add]
      refine congrArg avg (funext fun x => ?_)
      rw [hcdc x, mul_add, ← mul_assoc, mul_comm (wr x) (1 / 2 : ℝ), mul_assoc]
      congr 2; rw [Finset.mul_sum]
    rw [h1]; congr 2
    have hsym : ∀ j : Fin n,
        avg (fun x => wr x * (((1 - ‖fr x‖ ^ 2) - (1 - ‖fr (fl x j)‖ ^ 2)) / 2)) =
        avg (fun x => ((wr x - wr (fl x j)) / 2) * (1 - ‖fr x‖ ^ 2)) := fun j => by
      have hfl := avg_flip j (fun x => wr x * (1 - ‖fr (fl x j)‖ ^ 2))
      simp_rw [fl_fl] at hfl
      have hsub1 : avg (fun x => wr x * (((1 - ‖fr x‖ ^ 2) - (1 - ‖fr (fl x j)‖ ^ 2)) / 2)) =
          (avg (fun x => wr x * (1 - ‖fr x‖ ^ 2)) - avg (fun x => wr x * (1 - ‖fr (fl x j)‖ ^ 2))) / 2 := by
        rw [← avg_sub, show (avg (fun x => wr x * (1 - ‖fr x‖ ^ 2) - wr x * (1 - ‖fr (fl x j)‖ ^ 2))) / 2 =
          (1 / 2 : ℝ) * avg (fun x => wr x * (1 - ‖fr x‖ ^ 2) - wr x * (1 - ‖fr (fl x j)‖ ^ 2)) by ring,
          ← avg_const_mul]
        exact congrArg avg (funext fun x => by ring)
      have hsub2 : avg (fun x => ((wr x - wr (fl x j)) / 2) * (1 - ‖fr x‖ ^ 2)) =
          (avg (fun x => wr x * (1 - ‖fr x‖ ^ 2)) - avg (fun x => wr (fl x j) * (1 - ‖fr x‖ ^ 2))) / 2 := by
        rw [← avg_sub, show (avg (fun x => wr x * (1 - ‖fr x‖ ^ 2) - wr (fl x j) * (1 - ‖fr x‖ ^ 2))) / 2 =
          (1 / 2 : ℝ) * avg (fun x => wr x * (1 - ‖fr x‖ ^ 2) - wr (fl x j) * (1 - ‖fr x‖ ^ 2)) by ring,
          ← avg_const_mul]
        exact congrArg avg (funext fun x => by ring)
      linarith
    simp_rw [hsym]; rw [← avg_sum]
    exact congrArg avg (funext fun x => (Finset.sum_mul _ _ _).symm)
  -- Bound Term 1 by G(0) via L^1 contraction
  let Lwr : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin n, (wr x - wr (fl x j)) / 2
  let Lw : (Fin n → Bool) → ℝ := fun x => ∑ j : Fin n, (w x - w (fl x j)) / 2
  have hterm1 : (1 / 2 : ℝ) * avg (fun x => Lwr x * (1 - ‖fr x‖ ^ 2)) ≤
      avg (fun x => w x * ∑ j : Fin n, ‖lc f j x‖ ^ 2) := by
    have hmean0 : avg Lwr = 0 := by
      dsimp [Lwr]; rw [avg_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfl := avg_flip j wr
      have hsub : avg (fun x => (wr x - wr (fl x j)) / 2) = (avg wr - avg (fun x => wr (fl x j))) / 2 := by
        rw [← avg_sub, show (avg (fun x => wr x - wr (fl x j))) / 2 =
          (1 / 2 : ℝ) * avg (fun x => wr x - wr (fl x j)) by ring, ← avg_const_mul]
        exact congrArg avg (funext fun x => by ring)
      linarith
    have hpt : ∀ x, Lwr x * (1 - ‖fr x‖ ^ 2) ≤ (Lwr x + |Lwr x|) / 2 := fun x => by
      have hb0 : 0 ≤ 1 - ‖fr x‖ ^ 2 := by nlinarith [hfr_le1 x, norm_nonneg (fr x)]
      have hb1 : 1 - ‖fr x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (fr x)]
      rcases le_or_gt 0 (Lwr x) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    have hle1 : (1 / 2 : ℝ) * avg (fun x => Lwr x * (1 - ‖fr x‖ ^ 2)) ≤
        (1 / 4 : ℝ) * avg (fun x => |Lwr x|) := by
      have h1 := avg_mono hpt
      have h2 : avg (fun x => (Lwr x + |Lwr x|) / 2) = (avg Lwr + avg (fun x => |Lwr x|)) / 2 := by
        rw [← avg_add, show (avg (fun x => Lwr x + |Lwr x|)) / 2 =
          (1 / 2 : ℝ) * avg (fun x => Lwr x + |Lwr x|) by ring, ← avg_const_mul]
        exact congrArg avg (funext fun x => by ring)
      linarith
    have hLwr_eq : Lwr = QopR^[r] Lw := QopR_comm_lap r w
    have hcontr : avg (fun x => |Lwr x|) ≤ avg (fun x => |Lw x|) := by
      rw [hLwr_eq]; exact QopR_l1_contraction hn r Lw
    have hLw_id : (1 / 4 : ℝ) * avg (fun x => |Lw x|) =
        avg (fun x => w x * ∑ j : Fin n, ‖lc f j x‖ ^ 2) := by
      have hLw_pt : ∀ x, |Lw x| = |(n : ℝ) * w x - ∑ j : Fin n, w (fl x j)| / 2 := fun x => by
        dsimp [Lw]
        have hrew : ∑ j : Fin n, (w x - w (fl x j)) / 2 = ((n : ℝ) * w x - ∑ j : Fin n, w (fl x j)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hlc_pt : ∀ x, ∑ j : Fin n, ‖lc f j x‖ ^ 2 = (∑ j : Fin n, ‖f x - f (fl x j)‖ ^ 2) / 4 := fun x => by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
        unfold lc; rw [norm_div, Complex.norm_ofNat, div_pow]; norm_num
      have hid := disk_bridge_l1_id f hf
      dsimp only at hid
      unfold avg
      simp_rw [hLw_pt, ← Finset.sum_div]
      rw [hid]
      have hlc_sum : ∑ x : Fin n → Bool, w x * ∑ j : Fin n, ‖lc f j x‖ ^ 2 =
          (∑ x : Fin n → Bool, w x * ∑ j : Fin n, ‖f x - f (fl x j)‖ ^ 2) / 4 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by rw [hlc_pt x]; ring
      rw [hlc_sum]; ring
    linarith
  -- Bound Term 2 by (‖wr - w‖_2 + ‖fr - f‖_2) * √(E(fr))
  have hterm2 : avg (fun x => wr x * (starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re) ≤
      (Real.sqrt (avg (fun x => (wr x - w x) ^ 2)) +
        Real.sqrt (avg (fun x => ‖fr x - f x‖ ^ 2))) *
      Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc fr S) := by
    rw [← avg_norm_lap_sq fr]
    have hpt : ∀ x, wr x * (starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re ≤
        (|wr x - w x| + ‖fr x - f x‖) * ‖∑ j : Fin n, lc fr j x‖ := fun x => by
      have hw_f : (w x : ℂ) * starRingEnd ℂ (f x) = 0 := by
        rcases hf x with h0 | h1
        · simp [h0]
        · have : w x = 0 := by dsimp [w]; rw [h1]; ring
          simp [this]
      have hdecomp : (wr x : ℂ) * starRingEnd ℂ (fr x) =
          ((wr x - w x : ℝ) : ℂ) * starRingEnd ℂ (fr x) +
            (w x : ℂ) * starRingEnd ℂ (fr x - f x) := by
        have h1 : (wr x : ℂ) * starRingEnd ℂ (fr x) =
            (wr x : ℂ) * starRingEnd ℂ (fr x) - (w x : ℂ) * starRingEnd ℂ (f x) := by
          rw [hw_f, sub_zero]
        rw [h1, map_sub]; push_cast; ring
      have hnorm_prod : ‖(wr x : ℂ) * starRingEnd ℂ (fr x)‖ ≤ |wr x - w x| + ‖fr x - f x‖ := by
        rw [hdecomp]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
          nlinarith [hfr_le1 x, abs_nonneg (wr x - w x)]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 x), Complex.norm_conj]
          nlinarith [hw1 x, norm_nonneg (fr x - f x)]
      have hre : wr x * (starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re =
          ((wr x : ℂ) * starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      rw [hre]
      calc ((wr x : ℂ) * starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re
          ≤ ‖(wr x : ℂ) * starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x‖ :=
            (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ = ‖(wr x : ℂ) * starRingEnd ℂ (fr x)‖ * ‖∑ j : Fin n, lc fr j x‖ := norm_mul _ _
        _ ≤ (|wr x - w x| + ‖fr x - f x‖) * ‖∑ j : Fin n, lc fr j x‖ :=
            mul_le_mul_of_nonneg_right hnorm_prod (norm_nonneg _)
    have havg1 : avg (fun x => wr x * (starRingEnd ℂ (fr x) * ∑ j : Fin n, lc fr j x).re) ≤
        avg (fun x => |wr x - w x| * ‖∑ j : Fin n, lc fr j x‖) +
          avg (fun x => ‖fr x - f x‖ * ‖∑ j : Fin n, lc fr j x‖) := by
      rw [← avg_add]; exact avg_mono fun x => by linarith [hpt x]
    have hcs1 := avg_mul_le_sqrt_mul_sqrt (fun x => |wr x - w x|) (fun x => ‖∑ j : Fin n, lc fr j x‖)
    have hcs2 := avg_mul_le_sqrt_mul_sqrt (fun x => ‖fr x - f x‖) (fun x => ‖∑ j : Fin n, lc fr j x‖)
    simp_rw [sq_abs] at hcs1
    linarith
  linarith

-- Helper: I(w) ≤ I(f) for w = 1 - ‖f‖
private lemma inf_one_sub_norm_le {n : ℕ} (f : (Fin n → Bool) → ℂ) :
    ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun x => ((1 - ‖f x‖ : ℝ) : ℂ)) S ≤
      ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S := by
  rw [← sum_avg_norm_lc_sq, ← sum_avg_norm_lc_sq]
  refine Finset.sum_le_sum fun j _ => avg_mono fun x => ?_
  unfold lc
  have h1 : (((1 - ‖f x‖ : ℝ) : ℂ) - ((1 - ‖f (fl x j)‖ : ℝ) : ℂ)) / 2 =
      (((‖f (fl x j)‖ - ‖f x‖) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_ofNat, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs : |‖f (fl x j)‖ - ‖f x‖| ≤ ‖f x - f (fl x j)‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le (f x) (f (fl x j))
  have hdiv : |‖f (fl x j)‖ - ‖f x‖| / 2 ≤ ‖f x - f (fl x j)‖ / 2 := by linarith
  nlinarith [abs_nonneg (‖f (fl x j)‖ - ‖f x‖)]

/-- **Theorem 1c (`2A`)**: 6-line universal `{0} ∪ S^1` lazy-walk disk bridge. -/
private theorem thm1c_disk_bridge {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, f x = 0 ∨ ‖f x‖ = 1) :
    let Q (g : (Fin n → Bool) → ℂ) x := (3 * g x + ∑ j : Fin n, g (fl x j) / (n : ℂ)) / 4
    let D (g : (Fin n → Bool) → ℂ) x := ∑ j : Fin n, ‖g x - g (fl x j)‖ ^ 2
    let w x := 1 - ‖f x‖
    ∑ x : Fin n → Bool, |(n : ℝ) * w x - ∑ j : Fin n, w (fl x j)| =
      2 * ∑ x : Fin n → Bool, w x * D f x ∧
    ∑ r ∈ Finset.Icc 1 (2 * n),
      avg (fun x => ‖Q^[r] (fun y => (w y : ℂ)) x‖ * D (Q^[r] f) x - w x * D f x) / (r : ℝ) ≤
      8 * Real.sqrt 2 * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S := by
  intro Q D w
  refine ⟨disk_bridge_l1_id f hf, ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hcard0 : ∀ S : Finset (Fin 0), S.card = 0 := fun S => by
      have : S = ∅ := Subsingleton.elim S ∅; simp [this]
    simp [hcard0]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hQeq : Q = Qop := by
    ext g x; dsimp [Q, Qop]; rw [← Finset.sum_div]; push_cast; ring
  rw [hQeq]
  set I_f := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
  have hI_nn : 0 ≤ I_f := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hw0 : ∀ x, 0 ≤ w x := fun x => by
    dsimp [w]; rcases hf x with h | h <;> simp [h]
  have hterm : ∀ r ∈ Finset.Icc 1 (2 * n),
      avg (fun x => ‖Qop^[r] (fun y => (w y : ℂ)) x‖ * D (Qop^[r] f) x - w x * D f x) / (r : ℝ) ≤
      4 * ((Real.sqrt (avg (fun x => ‖((w x : ℂ)) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2)) / (r : ℝ)) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) +
          (Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) / (r : ℝ)) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) := fun r hr => by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by have := (Finset.mem_Icc.mp hr).1; positivity
    have hD_eq : ∀ g : (Fin n → Bool) → ℂ, ∀ x, D g x = 4 * ∑ j : Fin n, ‖lc g j x‖ ^ 2 := fun g x => by
      dsimp [D]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      unfold lc; rw [norm_div, Complex.norm_ofNat, div_pow]; ring
    have hnorm_wr : ∀ x, ‖Qop^[r] (fun y => (w y : ℂ)) x‖ = QopR^[r] w x := fun x => by
      rw [Qop_ofReal_iter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (QopR_nonneg r w hw0 x)]
    have hlhs : avg (fun x => ‖Qop^[r] (fun y => (w y : ℂ)) x‖ * D (Qop^[r] f) x - w x * D f x) =
        4 * (avg (fun x => QopR^[r] w x * ∑ j : Fin n, ‖lc (Qop^[r] f) j x‖ ^ 2) -
          avg (fun x => w x * ∑ j : Fin n, ‖lc f j x‖ ^ 2)) := by
      rw [← avg_sub, ← avg_const_mul]
      refine congrArg avg (funext fun x => ?_)
      rw [hnorm_wr, hD_eq, hD_eq]; ring
    have hwr_diff : avg (fun x => (QopR^[r] w x - w x) ^ 2) =
        avg (fun x => ‖(w x : ℂ) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2) := by
      refine congrArg avg (funext fun x => ?_)
      rw [Qop_ofReal_iter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    have hst := disk_bridge_step hn f hf r
    dsimp only at hst
    rw [hwr_diff] at hst
    have hfr_diff : avg (fun x => ‖Qop^[r] f x - f x‖ ^ 2) = avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2) :=
      congrArg avg (funext fun x => by rw [norm_sub_rev])
    rw [hfr_diff] at hst
    rw [hlhs]
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 4)) hr_pos.le
    linarith [show 4 * ((Real.sqrt (avg (fun x => ‖(w x : ℂ) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2)) +
        Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2))) *
        Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) / (r : ℝ) =
      4 * ((Real.sqrt (avg (fun x => ‖(w x : ℂ) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2)) / (r : ℝ)) *
          Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) +
        (Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) / (r : ℝ)) *
          Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) by ring]
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hcs_w := polar_mehler_cs_pair hn (fun y => (w y : ℂ)) f
  have hcs_f := polar_mehler_cs_pair hn f f
  have hIw := inf_one_sub_norm_le f
  have hcs_w2 : Real.sqrt ((5 / 3 : ℝ) * (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun y => (w y : ℂ)) S) * I_f) ≤
      Real.sqrt 2 * I_f := by
    have h1 : (5 / 3 : ℝ) * (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun y => (w y : ℂ)) S) * I_f ≤ 2 * I_f ^ 2 := by
      have : ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun y => (w y : ℂ)) S ≤ I_f := hIw
      nlinarith
    calc Real.sqrt ((5 / 3 : ℝ) * (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun y => (w y : ℂ)) S) * I_f)
        ≤ Real.sqrt (2 * I_f ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * I_f := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hI_nn]
  have hcs_f2 : Real.sqrt ((5 / 3 : ℝ) * I_f * I_f) ≤ Real.sqrt 2 * I_f := by
    calc Real.sqrt ((5 / 3 : ℝ) * I_f * I_f)
        ≤ Real.sqrt (2 * I_f ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt 2 * I_f := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hI_nn]
  linarith

/-- **Theorem 1d (`2B.3`)**: Pure `O(I)` lazy-walk Polar–Mehler on `{0} ∪ S^1` (`≤ 35 I`) and
real `{-1, 0, +1}` (`≤ 29 I`). -/
private theorem thm1d_zero_s1_polar_mehler {n : ℕ} (f : (Fin n → Bool) → ℂ)
    (hf : ∀ x, f x = 0 ∨ ‖f x‖ = 1) :
    (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * (Pc (f ^ 2) S / 4 - Pc f S)) ≤
      35 * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S ∧
    ((∀ x, (f x).im = 0) →
      (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * (Pc (f ^ 2) S / 4 - Pc f S)) ≤
        29 * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S) := by
  have hcore : ∀ (Csq : ℝ), 0 ≤ Csq →
      (∀ r : ℕ, ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc ((Qop^[r] f) ^ 2) S ≤
        4 * Csq ^ 2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) →
      (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * (Pc (f ^ 2) S / 4 - Pc f S)) ≤
        ((11 + 3 * Csq) * Real.sqrt (5 / 3) + 3 / 2 + 2 * Real.log 2) *
          ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S := by
    intro Csq hCsq_nn hsq_bound
    by_cases hn0 : n = 0
    · subst hn0
      have hcard0 : ∀ S : Finset (Fin 0), S.card = 0 := fun S => by
        have : S = ∅ := Subsingleton.elim S ∅; simp [this]
      simp [hcard0]
    have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    set I_f := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
    have hI_nn : 0 ≤ I_f := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    let w : (Fin n → Bool) → ℝ := fun x => 1 - ‖f x‖
    have hf_le1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by rcases hf x with h | h <;> simp [h]
    have hnorm_sq_eq : ∀ x, ‖f x‖ ^ 2 = 1 - w x := fun x => by
      dsimp [w]; rcases hf x with h | h <;> simp [h]
    have hI_f2_le : (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 ≤ I_f := by
      have h := inf_sub_sq_quarter f
      have h1 : 0 ≤ avg (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) :=
        avg_nonneg fun x => mul_nonneg (by nlinarith [hf_le1 x, norm_nonneg (f x)])
          (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have h2 : 0 ≤ ∑ j : Fin n, avg (fun x => ‖lc f j x‖ ^ 4) :=
        Finset.sum_nonneg fun j _ => avg_nonneg fun x => by positivity
      linarith
    have hstep : ∀ r : ℕ,
        ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 - I_f) -
          ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
            ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S) ≤
          ((4 + Csq) * Real.sqrt (avg (fun x => ‖(w x : ℂ) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2)) +
            (7 + 2 * Csq) * Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2))) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) := by
      intro r
      let fr := Qop^[r] f
      let wr := QopR^[r] w
      have hfr_le : ∀ x, ‖fr x‖ ≤ 1 := norm_Qop_iter_le hn r f hf_le1
      set E_fr := ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc fr S
      have hwr_diff : avg (fun x => (wr x - w x) ^ 2) =
          avg (fun x => ‖(w x : ℂ) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2) := by
        refine congrArg avg (funext fun x => ?_)
        dsimp [wr]; rw [Qop_ofReal_iter, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      have hQfsq : ∀ x, QopR^[r] (fun y => ‖f y‖ ^ 2) x = 1 - wr x := fun x => by
        dsimp [wr]; rw [QopR_iter_eq_Mker, QopR_iter_eq_Mker]
        simp_rw [hnorm_sq_eq, mul_sub, mul_one, Finset.sum_sub_distrib, Mker_sum_right hn r x]
      have hgap_pt : ∀ x, 1 - wr x - ‖fr x‖ ^ 2 ≤ |wr x - w x| + 2 * ‖f x - fr x‖ := fun x => by
        have h1 : 1 - wr x - ‖fr x‖ ^ 2 = (w x - wr x) + (‖f x‖ ^ 2 - ‖fr x‖ ^ 2) := by
          linarith [hnorm_sq_eq x]
        have h2 : w x - wr x ≤ |wr x - w x| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have h3 : ‖f x‖ ^ 2 - ‖fr x‖ ^ 2 ≤ 2 * ‖f x - fr x‖ := by
          have ha : ‖f x‖ ^ 2 - ‖fr x‖ ^ 2 = (‖f x‖ + ‖fr x‖) * (‖f x‖ - ‖fr x‖) := by ring
          have hb : ‖f x‖ - ‖fr x‖ ≤ ‖f x - fr x‖ :=
            (le_abs_self _).trans (abs_norm_sub_norm_le (f x) (fr x))
          rw [ha]; nlinarith [hf_le1 x, hfr_le x, norm_nonneg (f x), norm_nonneg (fr x), norm_nonneg (f x - fr x)]
        linarith
      -- Part A: (I(fr) - I(fr^2)/4) - (I(f) - I(f^2)/4)
      have hA : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc fr S) -
            (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) / 4) -
          (I_f - (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4) ≤
          (4 * Real.sqrt (avg (fun x => (wr x - w x) ^ 2)) +
            7 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2))) * Real.sqrt E_fr := by
        rw [inf_sub_sq_quarter fr, inf_sub_sq_quarter f]
        have hI4 := I4_Qop_iter_le hn r f
        have hf_w : avg (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) =
            avg (fun x => w x * ∑ j : Fin n, ‖lc f j x‖ ^ 2) :=
          congrArg avg (funext fun x => by rw [hnorm_sq_eq x]; ring)
        rw [hf_w]
        have hsplit : avg (fun x => (1 - ‖fr x‖ ^ 2) * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) =
            avg (fun x => (1 - wr x - ‖fr x‖ ^ 2) * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) +
            avg (fun x => wr x * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) := by
          rw [← avg_add]; exact congrArg avg (funext fun x => by ring)
        rw [hsplit]
        have hbridge := disk_bridge_step hn f hf r
        dsimp only at hbridge
        have hfr_rev : avg (fun x => ‖fr x - f x‖ ^ 2) = avg (fun x => ‖f x - fr x‖ ^ 2) :=
          congrArg avg (funext fun x => by rw [norm_sub_rev])
        rw [hfr_rev] at hbridge
        have hbulk : avg (fun x => (1 - wr x - ‖fr x‖ ^ 2) * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) ≤
            (3 * Real.sqrt (avg (fun x => (wr x - w x) ^ 2)) +
              6 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2))) * Real.sqrt E_fr := by
          have h1 : avg (fun x => (1 - wr x - ‖fr x‖ ^ 2) * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) ≤
              avg (fun x => |wr x - w x| * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) +
                2 * avg (fun x => ‖f x - fr x‖ * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) := by
            rw [← avg_const_mul, ← avg_add]
            refine avg_mono fun x => ?_
            have hg : 0 ≤ ∑ j : Fin n, ‖lc fr j x‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
            nlinarith [hgap_pt x]
          have hcs1 := avg_mul_le_sqrt_mul_sqrt (fun x => |wr x - w x|) (fun x => ∑ j : Fin n, ‖lc fr j x‖ ^ 2)
          have hcs2 := avg_mul_le_sqrt_mul_sqrt (fun x => ‖f x - fr x‖) (fun x => ∑ j : Fin n, ‖lc fr j x‖ ^ 2)
          simp_rw [sq_abs] at hcs1
          have hgl4 := thm2_grad_l4 fr 1 hfr_le
          rw [one_pow, mul_one, avg_norm_lap_sq] at hgl4
          have hsqrt_gl4 : Real.sqrt (avg (fun x => (∑ j : Fin n, ‖lc fr j x‖ ^ 2) ^ 2)) ≤ 3 * Real.sqrt E_fr := by
            have hr : Real.sqrt (9 * E_fr) = 3 * Real.sqrt E_fr := by
              rw [Real.sqrt_mul (by positivity), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [← hr]; exact Real.sqrt_le_sqrt hgl4
          nlinarith [Real.sqrt_nonneg (avg (fun x => (wr x - w x) ^ 2)),
            Real.sqrt_nonneg (avg (fun x => ‖f x - fr x‖ ^ 2))]
        linarith
      -- Part B: (I(fr^2) - I(Q^r(f^2))) / 4 ≤ Csq * (‖wr - w‖_2 + 2‖f - fr‖_2) * √(E_fr)
      have hB : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) -
            (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S)) / 4 ≤
          Csq * (Real.sqrt (avg (fun x => (wr x - w x) ^ 2)) +
            2 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2))) * Real.sqrt E_fr := by
        let W : (Fin n → Bool) → ℂ := fun x => Qop^[r] (f ^ 2) x - (fr ^ 2) x
        have hadd : (fun x => (fr ^ 2) x + W x) = Qop^[r] (f ^ 2) := by ext x; dsimp [W]; ring
        have hpert := inf_pert_le (fr ^ 2) W
        rw [hadd] at hpert
        have hsqrtC : Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (fr ^ 2) S) ≤
            2 * Csq * Real.sqrt E_fr := by
          have hr : Real.sqrt (4 * Csq ^ 2 * E_fr) = 2 * Csq * Real.sqrt E_fr := by
            rw [Real.sqrt_mul (by positivity), show 4 * Csq ^ 2 = (2 * Csq) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
          rw [← hr]; exact Real.sqrt_le_sqrt (hsq_bound r)
        have hW_pt : ∀ x, ‖W x‖ ≤ |wr x - w x| + 2 * ‖f x - fr x‖ := fun x => by
          have hdom := Qop_var_dom hn r f x
          rw [hQfsq x] at hdom
          exact hdom.trans (hgap_pt x)
        have hW_l2 : Real.sqrt (avg (fun x => ‖W x‖ ^ 2)) ≤
            Real.sqrt (avg (fun x => (wr x - w x) ^ 2)) +
              2 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2)) := by
          set U1 := avg (fun x => (wr x - w x) ^ 2)
          set U2 := avg (fun x => ‖f x - fr x‖ ^ 2)
          have hU1 : 0 ≤ U1 := avg_nonneg fun _ => sq_nonneg _
          have hU2 : 0 ≤ U2 := avg_nonneg fun _ => sq_nonneg _
          have hsq_le : avg (fun x => ‖W x‖ ^ 2) ≤ (Real.sqrt U1 + 2 * Real.sqrt U2) ^ 2 := by
            have h1 : avg (fun x => ‖W x‖ ^ 2) ≤
                avg (fun x => (|wr x - w x| + 2 * ‖f x - fr x‖) ^ 2) :=
              avg_mono fun x => by nlinarith [hW_pt x, norm_nonneg (W x)]
            have h2 : avg (fun x => (|wr x - w x| + 2 * ‖f x - fr x‖) ^ 2) =
                U1 + 4 * avg (fun x => |wr x - w x| * ‖f x - fr x‖) + 4 * U2 := by
              dsimp [U1, U2]
              rw [← avg_const_mul, ← avg_const_mul, ← avg_add, ← avg_add]
              exact congrArg avg (funext fun x => by rw [add_sq, sq_abs]; ring)
            have hcs := avg_mul_le_sqrt_mul_sqrt (fun x => |wr x - w x|) (fun x => ‖f x - fr x‖)
            simp_rw [sq_abs] at hcs
            have hrhs : (Real.sqrt U1 + 2 * Real.sqrt U2) ^ 2 = U1 + 4 * (Real.sqrt U1 * Real.sqrt U2) + 4 * U2 := by
              rw [add_sq, mul_pow, Real.sq_sqrt hU1, Real.sq_sqrt hU2]; ring
            rw [hrhs]; linarith
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt U1 + 2 * Real.sqrt U2)]
          exact Real.sqrt_le_sqrt hsq_le
        have h1 : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) -
              (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S)) / 4 ≤
            Csq * Real.sqrt E_fr * Real.sqrt (avg (fun x => ‖W x‖ ^ 2)) := by
          have := mul_le_mul_of_nonneg_right hsqrtC (Real.sqrt_nonneg (avg (fun x => ‖W x‖ ^ 2)))
          linarith
        have h2 := mul_le_mul_of_nonneg_left hW_l2 (mul_nonneg hCsq_nn (Real.sqrt_nonneg E_fr))
        linarith
      rw [hwr_diff] at hA hB
      linarith
    have hPhi : ∑ r ∈ Finset.Icc 1 (2 * n),
        (((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 - I_f) -
          ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
            ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S)) / (r : ℝ) ≤
        ((11 + 3 * Csq) * Real.sqrt (5 / 3)) * I_f := by
      have hsum := Finset.sum_le_sum fun r (hr : r ∈ Finset.Icc 1 (2 * n)) =>
        div_le_div_of_nonneg_right (hstep r) (by positivity : (0 : ℝ) ≤ (r : ℝ))
      have hrhs_rw : ∑ r ∈ Finset.Icc 1 (2 * n),
          (((4 + Csq) * Real.sqrt (avg (fun x => ‖(w x : ℂ) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2)) +
            (7 + 2 * Csq) * Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2))) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) / (r : ℝ) =
          (4 + Csq) * ∑ r ∈ Finset.Icc 1 (2 * n),
            (Real.sqrt (avg (fun x => ‖(w x : ℂ) - Qop^[r] (fun y => (w y : ℂ)) x‖ ^ 2)) / (r : ℝ)) *
              Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) +
          (7 + 2 * Csq) * ∑ r ∈ Finset.Icc 1 (2 * n),
            (Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) / (r : ℝ)) *
              Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hrhs_rw] at hsum
      have hcs_w := polar_mehler_cs_pair hn (fun y => (w y : ℂ)) f
      have hcs_f := polar_mehler_cs_pair hn f f
      have hIw := inf_one_sub_norm_le f
      have hcs_w2 : Real.sqrt ((5 / 3 : ℝ) * (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun y => (w y : ℂ)) S) * I_f) ≤
          Real.sqrt (5 / 3) * I_f := by
        have h1 : (5 / 3 : ℝ) * (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fun y => (w y : ℂ)) S) * I_f ≤
            (5 / 3 : ℝ) * I_f ^ 2 := by nlinarith
        exact (Real.sqrt_le_sqrt h1).trans_eq (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hI_nn])
      have hcs_f2 : Real.sqrt ((5 / 3 : ℝ) * I_f * I_f) = Real.sqrt (5 / 3) * I_f := by
        rw [mul_assoc, ← sq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hI_nn]
      rw [hcs_f2] at hcs_f
      have h1 := mul_le_mul_of_nonneg_left (hcs_w.trans hcs_w2) (by linarith : 0 ≤ 4 + Csq)
      have h2 := mul_le_mul_of_nonneg_left hcs_f (by linarith : 0 ≤ 7 + 2 * Csq)
      linarith
    exact polar_mehler_phi_transfer hn f hI_f2_le _ hPhi
  set I_f := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
  have hI_nn : 0 ≤ I_f := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hf_le1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by rcases hf x with h | h <;> simp [h]
  have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hsq53 : Real.sqrt (5 / 3) ≤ 1.3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨?_, fun hreal => ?_⟩
  · have h52 : ∀ r : ℕ, ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc ((Qop^[r] f) ^ 2) S ≤
        4 * (Real.sqrt 13) ^ 2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S := fun r => by
      by_cases hn0 : n = 0
      · subst hn0; have h0 : ∀ S : Finset (Fin 0), S.card = 0 := fun S => by
          have : S = ∅ := Subsingleton.elim S ∅; simp [this]
        simp [h0]
      have h := thm1_disk_52 (Qop^[r] f) 1 (norm_Qop_iter_le (Nat.pos_of_ne_zero hn0) r f hf_le1)
      rw [one_pow, mul_one] at h
      have h413 : 4 * (Real.sqrt 13) ^ 2 = 52 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [h413]; exact h
    have hbound := hcore (Real.sqrt 13) (Real.sqrt_nonneg 13) h52
    have hsq13 : Real.sqrt 13 ≤ 3.61 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hc : (11 + 3 * Real.sqrt 13) * Real.sqrt (5 / 3) + 3 / 2 + 2 * Real.log 2 ≤ 35 := by
      nlinarith [Real.sqrt_nonneg 13, Real.sqrt_nonneg (5 / 3)]
    exact hbound.trans (mul_le_mul_of_nonneg_right hc hI_nn)
  · have h20 : ∀ r : ℕ, ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc ((Qop^[r] f) ^ 2) S ≤
        4 * (Real.sqrt 5) ^ 2 * ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S := fun r => by
      by_cases hn0 : n = 0
      · subst hn0; have h0 : ∀ S : Finset (Fin 0), S.card = 0 := fun S => by
          have : S = ∅ := Subsingleton.elim S ∅; simp [this]
        simp [h0]
      have h := thm1a_real_disk_20 (Qop^[r] f) 1 (norm_Qop_iter_le (Nat.pos_of_ne_zero hn0) r f hf_le1)
        (Qop_im_zero_iter r f hreal)
      rw [one_pow, mul_one] at h
      have h45 : 4 * (Real.sqrt 5) ^ 2 = 20 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      rw [h45]; exact h
    have hbound := hcore (Real.sqrt 5) (Real.sqrt_nonneg 5) h20
    have hsq5 : Real.sqrt 5 ≤ 2.24 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hc : (11 + 3 * Real.sqrt 5) * Real.sqrt (5 / 3) + 3 / 2 + 2 * Real.log 2 ≤ 29 := by
      nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg (5 / 3)]
    exact hbound.trans (mul_le_mul_of_nonneg_right hc hI_nn)

theorem h1_proof : OMA.R_wpc_entropy_influence_conjecture_R32.H1 := by
  unfold OMA.R_wpc_entropy_influence_conjecture_R32.H1
  intro n
  dsimp only
  intro f
  refine ⟨fun him => ?_, fun hf1 => ?_, fun hf01 => ?_⟩
  · exact thm1a_real_disk_20 f ‖f‖ (fun x => norm_le_pi_norm f x) (fun x => congrFun him x)
  · exact thm1b_polar_mehler_21 f hf1
  · rcases thm1c_disk_bridge f hf01 with ⟨h1c1, h1c2⟩
    rcases thm1d_zero_s1_polar_mehler f hf01 with ⟨h1d1, h1d2⟩
    exact ⟨h1c1, h1c2, h1d1, fun him => h1d2 (fun x => congrFun him x)⟩

end OMA.FEIR32H1

/-- **Complete unconditional proof of `OMA.R_wpc_entropy_influence_conjecture_R32.H1`**. -/
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R32.H1 :=
  OMA.FEIR32H1.h1_proof
