import OMAReductions.R_wpc_entropy_influence_conjecture_R33

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R33.H1`

We prove all four pure finite-sum spectral, coboundary, and information-theoretic theorem
families bundled in `OMA.R_wpc_entropy_influence_conjecture_R33.H1` (with zero `MeasureTheory`
and zero integrals):

1. **Exact 3-Point Coboundary Identity (`H2-1`, `thm3a_coboundary`)**:
   for every Boolean `f : (Fin n → Bool) → Bool`,
   `T_3[h](a, b) = ∑ S, (c f S * c f (S ∆ a) * c f (S ∆ a ∆ b)) ^ 2` and `∑ a, ∑ b, t a b = 1`.
2. **Phase-64C 8-Line Exact Spectral Rank-1 Collapse (`T3-1`, `thm_T3_1`)**:
   for every strictly positive probability distribution `p` on `Finset (Fin n)` and every
   orthogonal matrix `O` obeying `Z`-symmetry, `K S₁ S₂ := √(p S₁) * O S₁ (S₁ ∆ S₂)` is real
   symmetric (`Kᵀ = K`), has Frobenius norm `‖K‖_F^2 = 1`, obeys `Tr(K^3) ≤ 1`, and equality
   `Tr(K^3) = 1` forces rank-1 collapse `K = v vᵀ` and an exact Boolean function `f` with
   `fourier f S ^ 2 = p S` for every `S`.
3. **4-Line Dyadic `Bin(n, q)` Impossibility & Full-Interval Spectral Refutation (`thm3b_dyadic_bin_impossible` & `thm_T3_1A`)**:
   for every `n ≥ 1` and `q ∈ (0, 1) \ {1 / 2}`, no Boolean function has Fourier spectrum
   `Bin(n, q)`, and therefore every `O ∈ O(2^n) ∩ Z(Bin(n, q))` obeys `Tr(K^3) < 1` strictly.
4. **Exact `∑_i I(W_i; W_{-i}) = TC(W) + Δ_Han(W)` Identity & Han Nonnegativity (`1A`, `thm3c_tc_han`)**:
   for every probability distribution `p : (Fin n → Bool) → ℝ`, `v ≤ e` and
   `∑ i, ∑ x, p x * log (p x / m i (x i) / (p x + p (F x i))) = ∑ i, h (m i ⊤) - v`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR33H1

open OMA.S_wpc_entropy_influence_conjecture Finset
open scoped Nat symmDiff Matrix

/-! ### Part 0: Core Discrete Fourier Toolkit -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x, g x

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

private noncomputable def h2 (q : ℝ) : ℝ :=
  Real.negMulLog q + Real.negMulLog (1 - q)

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

private lemma bool_symmDiff_eq_xor (a b : Bool) : a ∆ b = xor a b := by
  cases a <;> cases b <;> decide

private lemma sgn_symmDiff (a b : Bool) : sgn (a ∆ b) = sgn a * sgn b := by
  rw [bool_symmDiff_eq_xor, sgn_xor]

private lemma fl_invol {n : ℕ} (i : Fin n) :
    Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]

private lemma fl_fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : fl (fl x i) i = x :=
  fl_invol i x

private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg, ← Finset.mul_sum]; ring

private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp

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

private lemma fourier_eq_fh {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    S_wpc_entropy_influence_conjecture.fourier f S = fh (fun x => sgn (f x)) S := by
  unfold S_wpc_entropy_influence_conjecture.fourier fh avg chi
  simp only [one_div, inv_pow]

/-! ### Part 1: Exact 3-Point Coboundary Identity (`H2-1`) -/

/-- **Theorem 1 (`H2-1`)**: Exact 3-point coboundary identity and unit total sum. -/
private theorem thm3a_coboundary {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let c := S_wpc_entropy_influence_conjecture.fourier
    let u z := c (f ∆ (f ∘ (· ∆ z)))
    let t a b := ∑ S : Finset (Fin n), (c f S * c f (S ∆ a) * c f (S ∆ a ∆ b)) ^ 2
    (∀ a b, (∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        u y a * u z b * u (y ∆ z) (a ∆ b) * ∏ i ∈ a, sgn (z i)) / (4 : ℝ) ^ n = t a b) ∧
    ∑ a : Finset (Fin n), ∑ b : Finset (Fin n), t a b = 1 := by
  intro c u t
  have hu_exp : ∀ (z : Fin n → Bool) (a : Finset (Fin n)),
      u z a = ∑ S : Finset (Fin n), c f S * c f (S ∆ a) * chi S z := fun z a => by
    have hpt : ∀ x : Fin n → Bool,
        sgn ((f ∆ (f ∘ (· ∆ z))) x) * chi a x =
          ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
            (c f S * c f T * chi T z) * (chi (S ∆ T) x * chi a x) := fun x => by
      simp only [Pi.symmDiff_apply, Function.comp_apply, sgn_symmDiff]
      rw [fourier_inversion (fun y => sgn (f y)) x,
        fourier_inversion (fun y => sgn (f y)) (x ∆ z)]
      simp_rw [← fourier_eq_fh f]
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hxz : x ∆ z = fun i => xor (x i) (z i) := funext fun i => bool_symmDiff_eq_xor (x i) (z i)
      rw [hxz, chi_xor, ← chi_mul_chi S T x]; ring
    have h1 : u z a = ∑ S : Finset (Fin n), c f S * c f (S ∆ a) * chi (S ∆ a) z := by
      dsimp [u, c]; rw [fourier_eq_fh]; unfold fh
      simp_rw [hpt, avg_sum, avg_const_mul, avg_chi_mul_chi]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hite : ∀ T : Finset (Fin n),
          c f S * c f T * chi T z * (if S ∆ T = a then 1 else 0) =
            if T = S ∆ a then c f S * c f (S ∆ a) * chi (S ∆ a) z else 0 := fun T => by
        by_cases hT : T = S ∆ a
        · subst hT; simp
        · have hne : S ∆ T ≠ a := fun h => hT (by have := congrArg (S ∆ ·) h; simpa using this)
          simp [hT, hne]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [h1]
    exact Finset.sum_bij (fun T _ => T ∆ a) (fun _ _ => Finset.mem_univ _)
      (fun x _ y _ h => by have := congrArg (· ∆ a) h; simpa using this)
      (fun S _ => ⟨S ∆ a, Finset.mem_univ _, by simp⟩)
      (fun T _ => by rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]; ring)
  have hparseval_f : ∑ S : Finset (Fin n), c f S ^ 2 = 1 := by
    simp_rw [show ∀ S, c f S = fh (fun x => sgn (f x)) S from fourier_eq_fh f]
    rw [parseval]; have h1 : ∀ x, sgn (f x) ^ 2 = 1 := fun x => sgn_sq (f x)
    simp_rw [h1, avg_const]
  refine ⟨fun a b => ?_, ?_⟩
  · have hdiv4 : (∑ y : Fin n → Bool, ∑ z : Fin n → Bool,
        u y a * u z b * u (y ∆ z) (a ∆ b) * ∏ i ∈ a, sgn (z i)) / (4 : ℝ) ^ n =
        avg (fun y => avg (fun z => u y a * u z b * u (y ∆ z) (a ∆ b) * chi a z)) := by
      unfold avg chi; rw [← Finset.mul_sum, ← mul_assoc, ← mul_pow]
      have h4 : (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
      rw [h4, inv_pow, div_eq_inv_mul]
    rw [hdiv4]
    have hpt : ∀ y z : Fin n → Bool,
        u y a * u z b * u (y ∆ z) (a ∆ b) * chi a z =
          ∑ S1 : Finset (Fin n), ∑ S2 : Finset (Fin n), ∑ S3 : Finset (Fin n),
            (c f S1 * c f (S1 ∆ a) * (c f S2 * c f (S2 ∆ b)) * (c f S3 * c f (S3 ∆ (a ∆ b)))) *
              (chi S1 y * chi S3 y) * (chi S2 z * chi (S3 ∆ a) z) := fun y z => by
      rw [hu_exp y a, hu_exp z b, hu_exp (y ∆ z) (a ∆ b)]
      have hmul3 : ∀ (f1 f2 f3 : Finset (Fin n) → ℝ) (k : ℝ),
          (∑ S1, f1 S1) * (∑ S2, f2 S2) * (∑ S3, f3 S3) * k =
          ∑ S1, ∑ S2, ∑ S3, f1 S1 * f2 S2 * f3 S3 * k := fun f1 f2 f3 k => by
        calc (∑ S1, f1 S1) * (∑ S2, f2 S2) * (∑ S3, f3 S3) * k
            = (∑ S1, ∑ S2, f1 S1 * f2 S2) * (∑ S3, f3 S3) * k := by rw [Finset.sum_mul_sum]
          _ = (∑ S1, ∑ S2, ∑ S3, f1 S1 * f2 S2 * f3 S3) * k := by
                congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S1 _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S2 _ => by rw [Finset.mul_sum]
          _ = ∑ S1, ∑ S2, ∑ S3, f1 S1 * f2 S2 * f3 S3 * k := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S1 _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S2 _ => by rw [Finset.sum_mul]
      rw [hmul3]
      refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ =>
        Finset.sum_congr rfl fun S3 _ => ?_
      have hyz : y ∆ z = fun i => xor (y i) (z i) := funext fun i => bool_symmDiff_eq_xor (y i) (z i)
      rw [hyz, chi_xor, ← chi_mul_chi S3 a z]; ring
    simp_rw [hpt, avg_sum, avg_const_mul, avg_chi_mul_chi]
    dsimp [t]
    refine Finset.sum_congr rfl fun S1 _ => ?_
    have hS3 : ∀ S2 : Finset (Fin n), ∑ S3 : Finset (Fin n),
        avg (fun y => c f S1 * c f (S1 ∆ a) * (c f S2 * c f (S2 ∆ b)) * (c f S3 * c f (S3 ∆ (a ∆ b))) *
          (chi S1 y * chi S3 y) * (if S2 = S3 ∆ a then 1 else 0)) =
        if S2 = S1 ∆ a then (c f S1 * c f (S1 ∆ a) * c f (S1 ∆ a ∆ b)) ^ 2 else 0 := fun S2 => by
      have h1 : ∀ S3 : Finset (Fin n),
          avg (fun y => c f S1 * c f (S1 ∆ a) * (c f S2 * c f (S2 ∆ b)) * (c f S3 * c f (S3 ∆ (a ∆ b))) *
            (chi S1 y * chi S3 y) * (if S2 = S3 ∆ a then 1 else 0)) =
          if S3 = S1 then
            (if S2 = S1 ∆ a then (c f S1 * c f (S1 ∆ a) * c f (S1 ∆ a ∆ b)) ^ 2 else 0)
          else 0 := fun S3 => by
        rw [show (fun y => c f S1 * c f (S1 ∆ a) * (c f S2 * c f (S2 ∆ b)) * (c f S3 * c f (S3 ∆ (a ∆ b))) *
            (chi S1 y * chi S3 y) * (if S2 = S3 ∆ a then 1 else 0)) =
            (fun y => (c f S1 * c f (S1 ∆ a) * (c f S2 * c f (S2 ∆ b)) * (c f S3 * c f (S3 ∆ (a ∆ b))) *
              (if S2 = S3 ∆ a then 1 else 0)) * (chi S1 y * chi S3 y)) by ext y; ring,
          avg_const_mul, avg_chi_mul_chi]
        by_cases h13 : S3 = S1
        · subst h13; simp only [ite_true, mul_one]
          by_cases h2 : S2 = S3 ∆ a
          · subst h2; simp only [ite_true, mul_one, ← symmDiff_assoc]; ring
          · simp [h2]
        · simp [h13, Ne.symm h13]
      simp_rw [h1]; simp
    simp_rw [hS3]; simp
  · dsimp [t]
    have hsq : ∀ a b S : Finset (Fin n),
        (c f S * c f (S ∆ a) * c f (S ∆ a ∆ b)) ^ 2 =
          c f S ^ 2 * c f (S ∆ a) ^ 2 * c f (S ∆ a ∆ b) ^ 2 := fun _ _ _ => by ring
    simp_rw [hsq]
    have hb_sum : ∀ a : Finset (Fin n),
        ∑ b : Finset (Fin n), ∑ S : Finset (Fin n), c f S ^ 2 * c f (S ∆ a) ^ 2 * c f (S ∆ a ∆ b) ^ 2 =
        ∑ S : Finset (Fin n), c f S ^ 2 * c f (S ∆ a) ^ 2 := fun a => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]
      have hbi : ∑ b : Finset (Fin n), c f (S ∆ a ∆ b) ^ 2 = ∑ R : Finset (Fin n), c f R ^ 2 :=
        Finset.sum_bij (fun b _ => S ∆ a ∆ b) (fun _ _ => Finset.mem_univ _)
          (fun x _ y _ h => by have := congrArg ((S ∆ a) ∆ ·) h; simpa using this)
          (fun R _ => ⟨S ∆ a ∆ R, Finset.mem_univ _, by rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]⟩) (fun _ _ => rfl)
      rw [hbi, hparseval_f, mul_one]
    simp_rw [hb_sum]; rw [Finset.sum_comm]
    have ha_sum : ∀ S : Finset (Fin n), ∑ a : Finset (Fin n), c f S ^ 2 * c f (S ∆ a) ^ 2 = c f S ^ 2 := fun S => by
      rw [← Finset.mul_sum]
      have hbi : ∑ a : Finset (Fin n), c f (S ∆ a) ^ 2 = ∑ R : Finset (Fin n), c f R ^ 2 :=
        Finset.sum_bij (fun a _ => S ∆ a) (fun _ _ => Finset.mem_univ _)
          (fun x _ y _ h => by have := congrArg (S ∆ ·) h; simpa using this)
          (fun R _ => ⟨S ∆ R, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [hbi, hparseval_f, mul_one]
    simp_rw [ha_sum]; exact hparseval_f

/-! ### Part 2: Phase-64C 8-Line Exact Spectral Rank-1 Collapse (`T3-1`) -/

/-- **Theorem 2 (`T3-1`)**: Exact spectral rank-1 collapse of `O(2^n) ∩ Z(p)` under `Tr(K^3) = 1`. -/
private theorem thm_T3_1 {n : ℕ}
    (p : Finset (Fin n) → ℝ)
    (O : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hp_pos : ∀ S, 0 < p S)
    (hp_sum : ∑ S, p S = 1)
    (hO_row : O * Oᵀ = 1)
    (hO_col : Oᵀ * O = 1)
    (hZ : ∀ S U, √(p S) * O S U = √(p (S ∆ U)) * O (S ∆ U) U) :
    let K : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := fun S₁ S₂ => √(p S₁) * O S₁ (S₁ ∆ S₂)
    Kᵀ = K ∧ ∑ S₁, ∑ S₂, K S₁ S₂ ^ 2 = 1 ∧
    ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ ≤ 1 ∧
    (∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ = 1 →
      ∃ f : (Fin n → Bool) → Bool, ∀ S, S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = p S) := by
  intro K
  -- Step 1: K is real symmetric (Kᵀ = K)
  have hK_symm : Kᵀ = K := by
    ext S₁ S₂
    change √(p S₂) * O S₂ (S₂ ∆ S₁) = √(p S₁) * O S₁ (S₁ ∆ S₂)
    have h := hZ S₁ (S₁ ∆ S₂)
    rw [symmDiff_symmDiff_cancel_left] at h
    rw [symmDiff_comm S₂ S₁]
    exact h.symm
  -- Step 2: Row Frobenius norms equal p S₁, total Frobenius norm squared equals 1
  have hK_row_sq : ∀ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n), K S₁ S₂ ^ 2 = p S₁ := fun S₁ => by
    have hbij : ∑ S₂ : Finset (Fin n), K S₁ S₂ ^ 2 =
        ∑ U : Finset (Fin n), (√(p S₁) * O S₁ U) ^ 2 :=
      Finset.sum_bij (fun S₂ _ => S₁ ∆ S₂) (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => by have := congrArg (S₁ ∆ ·) h; simpa using this)
        (fun U _ => ⟨S₁ ∆ U, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hsq : ∀ U, (√(p S₁) * O S₁ U) ^ 2 = p S₁ * (O S₁ U * O S₁ U) := fun U => by
      rw [mul_pow, Real.sq_sqrt (hp_pos S₁).le, sq]
    simp_rw [hsq, ← Finset.mul_sum]
    have hrow1 : ∑ U : Finset (Fin n), O S₁ U * O S₁ U = 1 := by
      have h := congrFun (congrFun hO_row S₁) S₁
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    rw [hrow1, mul_one]
  have hK_frob : ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n), K S₁ S₂ ^ 2 = 1 := by
    simp_rw [hK_row_sq]; exact hp_sum
  -- Step 3: Spectral decomposition of real symmetric K
  have hK_herm : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hK_symm
  let U : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ := hK_herm.eigenvectorUnitary
  let ev : Finset (Fin n) → ℝ := hK_herm.eigenvalues
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hK_herm.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : K = U * Matrix.diagonal ev * Uᵀ := by
    have h := hK_herm.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have htr_diag : ∀ d : Finset (Fin n) → ℝ, Matrix.trace (U * Matrix.diagonal d * Uᵀ) = ∑ i, d i :=
    fun d => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have hK2 : K * K = U * Matrix.diagonal (fun i => ev i ^ 2) * Uᵀ := by
    calc K * K
        = (U * Matrix.diagonal ev * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ) := by rw [hspec]
      _ = U * Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal ev * Matrix.diagonal ev) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ev i ^ 2) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun i => ev i * ev i) = (fun i => ev i ^ 2) from funext fun i => by ring]
  have hK3 : K * K * K = U * Matrix.diagonal (fun i => ev i ^ 3) * Uᵀ := by
    calc K * K * K
        = (U * Matrix.diagonal (fun i => ev i ^ 2) * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ) := by
            rw [hK2, hspec]
      _ = U * Matrix.diagonal (fun i => ev i ^ 2) * (Uᵀ * U) * Matrix.diagonal ev * Uᵀ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ev i ^ 2) * Matrix.diagonal ev) * Uᵀ := by
            rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ev i ^ 3) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal,
              show (fun i => ev i ^ 2 * ev i) = (fun i => ev i ^ 3) from funext fun i => by ring]
  have htr2_eq : Matrix.trace (K * K) = ∑ S₁, ∑ S₂, K S₁ S₂ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
    have hsym : K S₂ S₁ = K S₁ S₂ := congrFun (congrFun hK_symm S₁) S₂
    rw [hsym, sq]
  have htr3_eq : Matrix.trace (K * K * K) = ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hev_sq : ∑ i, ev i ^ 2 = 1 := by
    rw [← htr_diag (fun i => ev i ^ 2), ← hK2, htr2_eq, hK_frob]
  have hev_cube : ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ = ∑ i, ev i ^ 3 := by
    rw [← htr3_eq, hK3, htr_diag]
  have hev_le_one : ∀ i, ev i ≤ 1 := fun i => by
    have hsq : ev i ^ 2 ≤ 1 := by
      rw [← hev_sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (ev j)) (Finset.mem_univ i)
    nlinarith
  have hterm_nn : ∀ i, 0 ≤ ev i ^ 2 * (1 - ev i) := fun i =>
    mul_nonneg (sq_nonneg (ev i)) (by linarith [hev_le_one i])
  have hgap : 1 - ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ =
      ∑ i, ev i ^ 2 * (1 - ev i) := by
    calc 1 - ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁
        = ∑ i, ev i ^ 2 - ∑ i, ev i ^ 3 := by rw [hev_sq, hev_cube]
      _ = ∑ i, ev i ^ 2 * (1 - ev i) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
  have htr3_le : ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ ≤ 1 := by
    have hsum_nn : 0 ≤ ∑ i, ev i ^ 2 * (1 - ev i) := Finset.sum_nonneg fun i _ => hterm_nn i
    linarith
  refine ⟨hK_symm, hK_frob, htr3_le, fun htr3_eq1 => ?_⟩
  -- Step 4: Equality forces unique eigenvalue 1 and rank-1 collapse K = v vᵀ
  have hzero_sum : ∑ i, ev i ^ 2 * (1 - ev i) = 0 := by linarith
  have hev_zero_or_one : ∀ i, ev i = 0 ∨ ev i = 1 := fun i => by
    have h0 : ev i ^ 2 * (1 - ev i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nn j).mp hzero_sum i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with hsq | h1
    · left; exact sq_eq_zero_iff.mp hsq
    · right; linarith
  have hex_one : ∃ i₀, ev i₀ = 1 := by
    by_contra hall
    push Not at hall
    have h0 : ∀ i, ev i = 0 := fun i => (hev_zero_or_one i).resolve_right (hall i)
    have hsum0 : ∑ i, ev i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [h0 i]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_one
  have hev_other : ∀ i, i ≠ i₀ → ev i = 0 := fun i hi => by
    have hsum_er : ∑ j ∈ Finset.univ.erase i₀, ev j ^ 2 = 0 := by
      have hadd := Finset.add_sum_erase Finset.univ (fun j => ev j ^ 2) (Finset.mem_univ i₀)
      rw [hi₀, one_pow] at hadd; linarith
    have hi_sq : ev i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (ev j)).mp hsum_er i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    exact sq_eq_zero_iff.mp hi_sq
  let v : Finset (Fin n) → ℝ := fun S => U S i₀
  have hK_rank1 : ∀ S₁ S₂, K S₁ S₂ = v S₁ * v S₂ := fun S₁ S₂ => by
    have h1 : K S₁ S₂ = (U * Matrix.diagonal ev * Uᵀ) S₁ S₂ := by rw [hspec]
    rw [h1, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    have hterm : ∀ j : Finset (Fin n),
        U S₁ j * ev j * U S₂ j = if j = i₀ then v S₁ * v S₂ else 0 := fun j => by
      by_cases hj : j = i₀
      · subst hj; simp [v, hi₀]
      · simp [hj, hev_other j hj]
    simp_rw [hterm]; simp
  have hv_unit : ∑ S, v S ^ 2 = 1 := by
    have h := congrFun (congrFun hUtU i₀) i₀
    simpa [v, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, sq] using h
  -- Step 5: v(S)^2 = p(S), O S U = σ S * v (S ∆ U), and column orthogonality gives f(x)^2 = 1
  have hv_sq : ∀ S, v S ^ 2 = p S := fun S => by
    have h := hK_row_sq S
    simp_rw [hK_rank1, mul_pow, ← Finset.mul_sum, hv_unit, mul_one] at h
    exact h
  let σ : Finset (Fin n) → ℝ := fun S => v S / √(p S)
  have hσ_sq : ∀ S, σ S ^ 2 = 1 := fun S => by
    have hpos : 0 < √(p S) := Real.sqrt_pos.mpr (hp_pos S)
    dsimp [σ]; rw [div_pow, Real.sq_sqrt (hp_pos S).le, hv_sq S, div_self (hp_pos S).ne']
  have hO_eq : ∀ S W, O S W = σ S * v (S ∆ W) := fun S W => by
    have hpos : 0 < √(p S) := Real.sqrt_pos.mpr (hp_pos S)
    have h1 : √(p S) * O S W = K S (S ∆ W) := by simp [K]
    rw [hK_rank1] at h1
    dsimp [σ]
    have h2 : √(p S) * O S W = √(p S) * (v S / √(p S) * v (S ∆ W)) := by
      rw [h1]; field_simp [hpos.ne']
    exact mul_left_cancel₀ hpos.ne' h2
  have hv_conv : ∀ W : Finset (Fin n), ∑ S : Finset (Fin n), v S * v (S ∆ W) =
      if W = ∅ then 1 else 0 := fun W => by
    have hcol := congrFun (congrFun hO_col W) ∅
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hcol
    rw [← hcol]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [hO_eq S W, hO_eq S ∅, show S ∆ (∅ : Finset (Fin n)) = S by simp]
    calc v S * v (S ∆ W)
        = (σ S ^ 2) * (v (S ∆ W) * v S) := by rw [hσ_sq S]; ring
      _ = (σ S * v (S ∆ W)) * (σ S * v S) := by ring
  -- Inverse Fourier transform g = F⁻¹(v) satisfies g(x)^2 = 1 for all x
  let g : (Fin n → Bool) → ℝ := fun x => ∑ S : Finset (Fin n), v S * chi S x
  have hfh_g : ∀ S, fh g S = v S := fun S => by
    unfold fh
    have hpt : ∀ x, g x * chi S x = ∑ T, v T * (chi T x * chi S x) := fun x => by
      dsimp [g]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ => by ring
    simp_rw [hpt, avg_sum, avg_const_mul, avg_chi_mul_chi]; simp
  have hfh_gsq : ∀ W, fh (fun x => g x ^ 2) W = if W = ∅ then 1 else 0 := fun W => by
    unfold fh
    have hpt : ∀ x, g x ^ 2 * chi W x =
        ∑ S, ∑ T, (v S * v T) * (chi (S ∆ T) x * chi W x) := fun x => by
      dsimp [g]; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => by rw [← chi_mul_chi S T x]; ring
    simp_rw [hpt, avg_sum, avg_const_mul, avg_chi_mul_chi]
    have hinner : ∀ S : Finset (Fin n),
        ∑ T : Finset (Fin n), v S * v T * (if S ∆ T = W then 1 else 0) = v S * v (S ∆ W) := fun S => by
      have hite : ∀ T : Finset (Fin n),
          v S * v T * (if S ∆ T = W then 1 else 0) = if T = S ∆ W then v S * v (S ∆ W) else 0 := fun T => by
        by_cases hT : T = S ∆ W
        · subst hT; simp
        · have hne : S ∆ T ≠ W := fun h => hT (by have := congrArg (S ∆ ·) h; simpa using this)
          simp [hT, hne]
      simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner]; exact hv_conv W
  have hg_sq_one : ∀ x : Fin n → Bool, g x ^ 2 = 1 := fun x => by
    rw [fourier_inversion (fun y => g y ^ 2) x]
    simp_rw [hfh_gsq]
    simp [chi]
  classical
  let f : (Fin n → Bool) → Bool := fun x => if g x = -1 then true else false
  have hf_sgn : ∀ x, sgn (f x) = g x := fun x => by
    have h1 : (g x - 1) * (g x + 1) = 0 := by linarith [hg_sq_one x]
    dsimp [f]
    rcases mul_eq_zero.mp h1 with hpos | hneg
    · have hgx : g x = 1 := by linarith
      rw [if_neg (by linarith)]; simp [sgn, hgx]
    · have hgx : g x = -1 := by linarith
      rw [if_pos hgx]; simp [sgn, hgx]
  refine ⟨f, fun S => ?_⟩
  rw [fourier_eq_fh, show (fun x => sgn (f x)) = g from funext hf_sgn, hfh_g S, hv_sq S]

/-! ### Part 3: 4-Line Dyadic `Bin(n, q)` Impossibility & Full-Interval Spectral Refutation (`T3-1A`) -/

/-- **Theorem 3a (Cold-Reader Thm C(1))**: 4-line dyadic `Bin(n, q)` impossibility. -/
private theorem thm3b_dyadic_bin_impossible {n : ℕ} (hn : 1 ≤ n) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq_ne : q ≠ 1 / 2) :
    ¬ ∃ f : (Fin n → Bool) → Bool, ∀ S : Finset (Fin n),
      S_wpc_entropy_influence_conjecture.fourier f S ^ 2 = q ^ S.card * (1 - q) ^ (n - S.card) := by
  rintro ⟨f, hf⟩
  have hint : ∀ S : Finset (Fin n), ∃ z : ℤ,
      (2 : ℝ) ^ n * S_wpc_entropy_influence_conjecture.fourier f S = (z : ℝ) := fun S => by
    let z : ℤ := ∑ x : Fin n → Bool, (if f x then -1 else 1) * ∏ i ∈ S, (if x i then -1 else 1)
    refine ⟨z, ?_⟩
    unfold S_wpc_entropy_influence_conjecture.fourier
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    dsimp [z]; push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    exact congrArg₂ (· * ·) (by cases f x <;> simp [sgn]) (Finset.prod_congr rfl fun i _ => by cases x i <;> simp [sgn])
  obtain ⟨z0, hz0⟩ := hint ∅
  obtain ⟨z1, hz1⟩ := hint {⟨0, hn⟩}
  set N0 : ℕ := z0.natAbs
  set N1 : ℕ := z1.natAbs
  have hN0_sq : (N0 : ℝ) ^ 2 = (2 : ℝ) ^ (2 * n) * (1 - q) ^ n := by
    have h1 : ((N0 : ℝ)) ^ 2 = (z0 : ℝ) ^ 2 := by
      dsimp [N0]; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [h1, ← hz0, mul_pow, hf ∅]; simp [← pow_mul, mul_comm 2 n]
  have hN1_sq : (N1 : ℝ) ^ 2 = (2 : ℝ) ^ (2 * n) * (q * (1 - q) ^ (n - 1)) := by
    have h1 : ((N1 : ℝ)) ^ 2 = (z1 : ℝ) ^ 2 := by
      dsimp [N1]; rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    rw [h1, ← hz1, mul_pow, hf {⟨0, hn⟩}]; simp [← pow_mul, mul_comm 2 n]
  have hN0_pos : 0 < N0 := by
    by_contra h0; have : N0 = 0 := by omega
    rw [this] at hN0_sq; simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)] at hN0_sq
    have : 0 < (2 : ℝ) ^ (2 * n) * (1 - q) ^ n := mul_pos (by positivity) (pow_pos (by linarith) n)
    linarith
  have hN1_pos : 0 < N1 := by
    by_contra h0; have : N1 = 0 := by omega
    rw [this] at hN1_sq; simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0)] at hN1_sq
    have : 0 < (2 : ℝ) ^ (2 * n) * (q * (1 - q) ^ (n - 1)) :=
      mul_pos (by positivity) (mul_pos hq0 (pow_pos (by linarith) _))
    linarith
  set g : ℕ := Nat.gcd N0 N1
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left N1 hN0_pos
  set a : ℕ := N0 / g
  set b : ℕ := N1 / g
  have ha_mul : g * a = N0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left N0 N1)
  have hb_mul : g * b = N1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right N0 N1)
  have ha_pos : 0 < a := by nlinarith
  have hb_pos : 0 < b := by nlinarith
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hratio : (N1 : ℝ) ^ 2 * (1 - q) = (N0 : ℝ) ^ 2 * q := by
    rw [hN0_sq, hN1_sq]
    have hpow : (1 - q) ^ (n - 1) * (1 - q) = (1 - q) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    linarith [show (2 : ℝ) ^ (2 * n) * (q * (1 - q) ^ (n - 1)) * (1 - q) =
      (2 : ℝ) ^ (2 * n) * (1 - q) ^ n * q by rw [← hpow]; ring]
  have h1mq_eq : 1 - q = (a : ℝ) ^ 2 / ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
    have hN0_cast : (N0 : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha_mul.symm
    have hN1_cast : (N1 : ℝ) = (g : ℝ) * (b : ℝ) := by exact_mod_cast hb_mul.symm
    rw [hN0_cast, hN1_cast] at hratio
    have hg_ne : (g : ℝ) ^ 2 ≠ 0 := by positivity
    have hab_eq : (b : ℝ) ^ 2 * (1 - q) = (a : ℝ) ^ 2 * q := by
      have : (g : ℝ) ^ 2 * ((b : ℝ) ^ 2 * (1 - q) - (a : ℝ) ^ 2 * q) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hg_ne
      · linarith
    rw [eq_div_iff (by positivity : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≠ 0)]; linarith
  have hab_ne : a ≠ b := by
    intro heq
    have : 1 - q = 1 / 2 := by
      rw [h1mq_eq, heq]; field_simp [show (b : ℝ) ≠ 0 by positivity]; ring
    apply hq_ne; linarith
  have hnat_eq : N0 ^ 2 * (a ^ 2 + b ^ 2) ^ n = 2 ^ (2 * n) * a ^ (2 * n) := by
    have hreal : ((N0 ^ 2 * (a ^ 2 + b ^ 2) ^ n : ℕ) : ℝ) = ((2 ^ (2 * n) * a ^ (2 * n) : ℕ) : ℝ) := by
      push_cast; rw [hN0_sq, h1mq_eq, div_pow, ← pow_mul, mul_comm 2 n]
      field_simp [show ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ^ n ≠ 0 by positivity]
    exact_mod_cast hreal
  have hcop_sq : Nat.Coprime (a ^ 2 + b ^ 2) (a ^ (2 * n)) := by
    refine Nat.Coprime.pow_right (2 * n) ?_
    have h1 : Nat.Coprime (b ^ 2) a := (hcop.symm).pow_left 2
    have h2 : Nat.Coprime (a ^ 2 + b ^ 2) a := by
      rw [add_comm, show a ^ 2 = a * a by ring]
      exact (Nat.coprime_add_mul_right_left _ _ _).mpr h1
    exact h2
  have hdvd : a ^ 2 + b ^ 2 ∣ 2 ^ (2 * n) := by
    have hd1 : a ^ 2 + b ^ 2 ∣ (a ^ 2 + b ^ 2) ^ n := dvd_pow_self _ (by omega)
    have hd2 : a ^ 2 + b ^ 2 ∣ 2 ^ (2 * n) * a ^ (2 * n) := by
      rw [← hnat_eq]; exact dvd_mul_of_dvd_right hd1 _
    exact hcop_sq.dvd_of_dvd_mul_right hd2
  obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases m with _ | _ | m
  · rw [pow_zero] at hm; nlinarith
  · rw [pow_one] at hm
    have ha1 : a = 1 := by nlinarith
    have hb1 : b = 1 := by nlinarith
    exact hab_ne (ha1.trans hb1.symm)
  · have h4 : 4 ∣ a ^ 2 + b ^ 2 := by
      rw [hm, pow_add]; exact ⟨2 ^ m, by ring⟩
    have hmod : (a ^ 2 + b ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have hnot_both_even : ¬ (a % 2 = 0 ∧ b % 2 = 0) := by
      rintro ⟨ha2, hb2⟩
      have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha2) (Nat.dvd_of_mod_eq_zero hb2)
      rw [hcop.gcd_eq_one] at h2g; omega
    have hsq_mod : ∀ k : ℕ, (k ^ 2) % 4 = if k % 2 = 0 then 0 else 1 := fun k => by
      have hk := Nat.div_add_mod k 2
      have hlt := Nat.mod_lt k (by norm_num : 0 < 2)
      rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;> rw [h]
      · simp only [ite_true]; have : k = 2 * (k / 2) := by omega
        rw [this, show (2 * (k / 2)) ^ 2 = 4 * (k / 2) ^ 2 by ring]; omega
      · simp only [one_ne_zero, ite_false]; have : k = 2 * (k / 2) + 1 := by omega
        rw [this, show (2 * (k / 2) + 1) ^ 2 = 4 * ((k / 2) ^ 2 + k / 2) + 1 by ring]; omega
    have ha_m := hsq_mod a
    have hb_m := hsq_mod b
    have hadd_m : (a ^ 2 + b ^ 2) % 4 = ((a ^ 2) % 4 + (b ^ 2) % 4) % 4 := Nat.add_mod _ _ _
    rw [ha_m, hb_m] at hadd_m
    by_cases ha2 : a % 2 = 0 <;> by_cases hb2 : b % 2 = 0 <;> simp_all

/-- **Corollary 3b (`T3-1A`)**: Full-interval spectral refutation of `Bin(n, q)` for all `n ≥ 1`
and `q ∈ (0, 1) \ {1 / 2}`. -/
private theorem thm_T3_1A {n : ℕ} (hn : 1 ≤ n) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq_ne : q ≠ 1 / 2)
    (O : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (hO_row : O * Oᵀ = 1) (hO_col : Oᵀ * O = 1)
    (hZ : ∀ S U, √(q ^ #S * (1 - q) ^ (n - #S)) * O S U =
      √(q ^ #(S ∆ U) * (1 - q) ^ (n - #(S ∆ U))) * O (S ∆ U) U) :
    let K S₁ S₂ := √(q ^ #S₁ * (1 - q) ^ (n - #S₁)) * O S₁ (S₁ ∆ S₂)
    ∑ S₁, ∑ S₂, ∑ S₃, K S₁ S₂ * K S₂ S₃ * K S₃ S₁ < 1 := by
  let p : Finset (Fin n) → ℝ := fun S => q ^ #S * (1 - q) ^ (n - #S)
  have hp_pos : ∀ S, 0 < p S := fun S =>
    mul_pos (pow_pos hq0 _) (pow_pos (by linarith) _)
  have hp_sum : ∑ S : Finset (Fin n), p S = 1 := by
    have hterm : ∀ S : Finset (Fin n),
        p S = ∏ i ∈ (Finset.univ : Finset (Fin n)), (if i ∈ S then q else 1 - q) := fun S => by
      dsimp [p]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      have h2 : Finset.univ.filter (fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
      rw [h1, h2, Finset.card_compl, Fintype.card_fin]
    simp_rw [hterm]
    rw [show (Finset.univ : Finset (Finset (Fin n))) = (Finset.univ : Finset (Fin n)).powerset by
      ext S; simp, sum_powerset_prod_ite]
    simp [add_sub_cancel]
  have ht := thm_T3_1 p O hp_pos hp_sum hO_row hO_col hZ
  refine lt_of_le_of_ne ht.2.2.1 ?_
  intro heq
  exact thm3b_dyadic_bin_impossible hn q hq0 hq1 hq_ne (ht.2.2.2 heq)

/-! ### Part 4: Exact `∑_i I(W_i; W_{-i}) = TC(W) + Δ_Han(W)` Identity & Han Nonnegativity (`1A`) -/

private noncomputable def marg {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n))
    (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool with ∀ j ∈ S, y j = x j, p y

private noncomputable def Hmarg {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x : Fin n → Bool, Real.negMulLog (marg p S x) / (2 : ℝ) ^ (n - S.card)

private lemma Hmarg_eq_sum_p {n : ℕ} (p : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    Hmarg p S = -(∑ x : Fin n → Bool, p x * Real.log (marg p S x)) := by
  have hfiber_card : ∀ x : Fin n → Bool,
      ((Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ S, y j = x j)).card : ℝ) =
        (2 : ℝ) ^ (n - S.card) := fun x => by
    have hbij : (Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ S, y j = x j)).card =
        Fintype.card ({j : Fin n // j ∉ S} → Bool) := by
      refine Finset.card_bij (fun y _ j => y j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb h; ext j
        by_cases hj : j ∈ S
        · rw [(Finset.mem_filter.mp ha).2 j hj, (Finset.mem_filter.mp hb).2 j hj]
        · exact congrFun h ⟨j, hj⟩
      · intro g _
        refine ⟨fun j => if hj : j ∈ S then x j else g ⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [hj]⟩, ?_⟩
        ext ⟨j, hj⟩; simp [hj]
    rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin]; push_cast; rfl
  have hconst : ∀ x y : Fin n → Bool, (∀ j ∈ S, y j = x j) → marg p S y = marg p S x := fun x y hxy => by
    unfold marg; refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h j hj => (h j hj).trans (hxy j hj), fun h j hj => (h j hj).trans (hxy j hj).symm⟩
  unfold Hmarg
  have h1 : ∑ x : Fin n → Bool, Real.negMulLog (marg p S x) / (2 : ℝ) ^ (n - S.card) =
      -(∑ x : Fin n → Bool, ∑ y : Fin n → Bool with ∀ j ∈ S, y j = x j,
        p y * Real.log (marg p S x) / (2 : ℝ) ^ (n - S.card)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [← Finset.sum_div, ← Finset.sum_mul, Real.negMulLog]; unfold marg; ring
  rw [h1]; congr 1
  have h2 : ∑ x : Fin n → Bool, ∑ y : Fin n → Bool with ∀ j ∈ S, y j = x j,
        p y * Real.log (marg p S x) / (2 : ℝ) ^ (n - S.card) =
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        if (∀ j ∈ S, y j = x j) then p y * Real.log (marg p S y) / (2 : ℝ) ^ (n - S.card) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => by split_ifs with h <;> [rw [hconst x y h]; rfl]
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hsym : ∀ x : Fin n → Bool, (∀ j ∈ S, y j = x j) ↔ (∀ j ∈ S, x j = y j) := fun x =>
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp_rw [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfiber_card]
  have h2pos : (2 : ℝ) ^ (n - S.card) ≠ 0 := by positivity
  field_simp [h2pos]

private lemma Hmarg_submod {n : ℕ} (p : (Fin n → Bool) → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (S T : Finset (Fin n)) (hST : S ⊆ T) (i : Fin n) (hiT : i ∉ T) :
    Hmarg p (insert i T) - Hmarg p T ≤ Hmarg p (insert i S) - Hmarg p S := by
  have hiS : i ∉ S := fun h => hiT (hST h)
  rw [Hmarg_eq_sum_p, Hmarg_eq_sum_p, Hmarg_eq_sum_p, Hmarg_eq_sum_p]
  have hmarg_nn : ∀ A x, 0 ≤ marg p A x := fun A x => Finset.sum_nonneg fun _ _ => hp0 _
  have hmarg_ge_p : ∀ A x, p x ≤ marg p A x := fun A x =>
    Finset.single_le_sum (f := p) (fun _ _ => hp0 _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun _ _ => rfl⟩)
  have hpt : ∀ x : Fin n → Bool,
      p x * Real.log (marg p (insert i S) x) - p x * Real.log (marg p S x) -
        (p x * Real.log (marg p (insert i T) x) - p x * Real.log (marg p T x)) ≤
      (if marg p (insert i T) x = 0 then 0
        else p x / marg p (insert i T) x *
          (marg p (insert i S) x * marg p T x / marg p S x)) - p x := fun x => by
    by_cases hpx : p x = 0
    · rw [hpx]; simp only [zero_mul, sub_self, zero_div, sub_zero]
      split_ifs <;> positivity
    have hpx_pos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hpx)
    have h1 : 0 < marg p (insert i S) x := lt_of_lt_of_le hpx_pos (hmarg_ge_p _ x)
    have h2 : 0 < marg p S x := lt_of_lt_of_le hpx_pos (hmarg_ge_p _ x)
    have h3 : 0 < marg p (insert i T) x := lt_of_lt_of_le hpx_pos (hmarg_ge_p _ x)
    have h4 : 0 < marg p T x := lt_of_lt_of_le hpx_pos (hmarg_ge_p _ x)
    rw [if_neg h3.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos h1 h4) (mul_pos h2 h3))
    rw [Real.log_div (mul_pos h1 h4).ne' (mul_pos h2 h3).ne',
      Real.log_mul h1.ne' h4.ne', Real.log_mul h2.ne' h3.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
    have hsimp : p x * (marg p (insert i S) x * marg p T x / (marg p S x * marg p (insert i T) x) - 1) =
        p x / marg p (insert i T) x * (marg p (insert i S) x * marg p T x / marg p S x) - p x := by
      field_simp [h2.ne', h3.ne']
    linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  have hrhs_le : ∑ x : Fin n → Bool,
      (if marg p (insert i T) x = 0 then 0
        else p x / marg p (insert i T) x *
          (marg p (insert i S) x * marg p T x / marg p S x)) ≤ ∑ x : Fin n → Bool, p x := by
    have hconst_iT : ∀ x y : Fin n → Bool, (∀ j ∈ insert i T, y j = x j) →
        marg p (insert i S) y = marg p (insert i S) x ∧
        marg p T y = marg p T x ∧
        marg p S y = marg p S x ∧
        marg p (insert i T) y = marg p (insert i T) x := fun x y hxy => by
      have hA : ∀ A : Finset (Fin n), A ⊆ insert i T → marg p A y = marg p A x := fun A hA => by
        unfold marg; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h j hj => (h j hj).trans (hxy j (hA hj)),
          fun h j hj => (h j hj).trans (hxy j (hA hj)).symm⟩
      exact ⟨hA _ (Finset.insert_subset_insert i hST), hA _ (Finset.subset_insert i T),
        hA _ (hST.trans (Finset.subset_insert i T)), hA _ subset_rfl⟩
    have hfc : ∀ x : Fin n → Bool,
        ((Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ insert i T, y j = x j)).card : ℝ) =
          (2 : ℝ) ^ (n - (insert i T).card) := fun x => by
      have hbij : (Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ insert i T, y j = x j)).card =
          Fintype.card ({j : Fin n // j ∉ insert i T} → Bool) := by
        refine Finset.card_bij (fun y _ j => y j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb h; ext j
          by_cases hj : j ∈ insert i T
          · rw [(Finset.mem_filter.mp ha).2 j hj, (Finset.mem_filter.mp hb).2 j hj]
          · exact congrFun h ⟨j, hj⟩
        · intro g _
          refine ⟨fun j => if hj : j ∈ insert i T then x j else g ⟨j, hj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [hj]⟩, ?_⟩
          ext ⟨j, hj⟩; simp [hj]
      rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_fin]; push_cast; rfl
    set d : ℝ := (2 : ℝ) ^ (n - (insert i T).card)
    have hd_pos : 0 < d := by positivity
    have hcollapse : ∑ x : Fin n → Bool,
          (if marg p (insert i T) x = 0 then 0
            else p x / marg p (insert i T) x * (marg p (insert i S) x * marg p T x / marg p S x)) ≤
        ∑ x : Fin n → Bool, (if marg p S x = 0 then 0 else marg p (insert i S) x * marg p T x / marg p S x) / d := by
      have h1 : ∀ y : Fin n → Bool,
          (if marg p (insert i T) y = 0 then 0
            else p y / marg p (insert i T) y * (marg p (insert i S) y * marg p T y / marg p S y)) =
          ∑ x : Fin n → Bool with ∀ j ∈ insert i T, x j = y j,
            (if marg p (insert i T) x = 0 then 0
              else p y / marg p (insert i T) x * (marg p (insert i S) x * marg p T x / marg p S x)) / d := fun y => by
        have hc : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ∀ j ∈ insert i T, x j = y j),
            (if marg p (insert i T) x = 0 then 0
              else p y / marg p (insert i T) x * (marg p (insert i S) x * marg p T x / marg p S x)) / d =
            (if marg p (insert i T) y = 0 then 0
              else p y / marg p (insert i T) y * (marg p (insert i S) y * marg p T y / marg p S y)) / d := fun x hx => by
          obtain ⟨h1, h2, h3, h4⟩ := hconst_iT y x (Finset.mem_filter.mp hx).2
          rw [h1, h2, h3, h4]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hfc y]
        dsimp [d]; field_simp [hd_pos.ne']
      simp_rw [h1]
      have hsw : ∑ y : Fin n → Bool, ∑ x : Fin n → Bool with ∀ j ∈ insert i T, x j = y j,
            (if marg p (insert i T) x = 0 then 0
              else p y / marg p (insert i T) x * (marg p (insert i S) x * marg p T x / marg p S x)) / d =
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool with ∀ j ∈ insert i T, y j = x j,
            (if marg p (insert i T) x = 0 then 0
              else p y / marg p (insert i T) x * (marg p (insert i S) x * marg p T x / marg p S x)) / d := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        exact if_congr ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩ rfl rfl
      rw [hsw]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases h0 : marg p (insert i T) x = 0
      · simp only [h0, ite_true, zero_div, Finset.sum_const_zero]
        split_ifs
        · simp
        · exact div_nonneg (div_nonneg (mul_nonneg (hmarg_nn _ _) (hmarg_nn _ _)) (hmarg_nn _ _)) hd_pos.le
      · simp only [h0, ite_false]
        have hS_ne : marg p S x ≠ 0 := by
          have hle : marg p (insert i T) x ≤ marg p S x :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun j hj => (Finset.mem_filter.mp hz).2 j (Finset.mem_insert_of_mem (hST hj))⟩)
              (fun _ _ _ => hp0 _)
          have hpos : 0 < marg p (insert i T) x := lt_of_le_of_ne (hmarg_nn _ x) (Ne.symm h0)
          linarith
        rw [if_neg hS_ne]
        have hsum_y : ∑ y : Fin n → Bool with ∀ j ∈ insert i T, y j = x j,
            p y / marg p (insert i T) x * (marg p (insert i S) x * marg p T x / marg p S x) / d =
            (∑ y : Fin n → Bool with ∀ j ∈ insert i T, y j = x j, p y) / marg p (insert i T) x *
              (marg p (insert i S) x * marg p T x / marg p S x) / d := by
          rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div]
        rw [hsum_y]; change marg p (insert i T) x / marg p (insert i T) x * _ / d ≤ _
        rw [div_self h0, one_mul]
    have hpair : ∑ x : Fin n → Bool,
          (if marg p S x = 0 then 0 else marg p (insert i S) x * marg p T x / marg p S x) / d =
        ∑ x : Fin n → Bool, marg p T x / (2 * d) := by
      have hfl_T : ∀ x, marg p T (fl x i) = marg p T x := fun x => by
        unfold marg; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall₂_congr fun j hj => ?_
        have hji : j ≠ i := fun h => hiT (h ▸ hj)
        simp [fl, hji]
      have hfl_S : ∀ x, marg p S (fl x i) = marg p S x := fun x => by
        unfold marg; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall₂_congr fun j hj => ?_
        have hji : j ≠ i := fun h => hiS (h ▸ hj)
        simp [fl, hji]
      have hsplit_S : ∀ x, marg p (insert i S) x + marg p (insert i S) (fl x i) = marg p S x := fun x => by
        unfold marg
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun y : Fin n → Bool => ∀ j ∈ S, y j = x j)
          (fun y => y i = x i)]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            forall_eq_or_imp]; tauto
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            forall_eq_or_imp]
          constructor
          · rintro ⟨hyi, hyS⟩
            refine ⟨fun j hj => ?_, ?_⟩
            · have hji : j ≠ i := fun h => hiS (h ▸ hj)
              simpa [fl, hji] using hyS j hj
            · rw [hyi]; simp [fl]
          · rintro ⟨hyS, hyi⟩
            refine ⟨?_, fun j hj => ?_⟩
            · simp only [fl, Function.update_self]; cases h1 : y i <;> cases h2 : x i <;> simp_all
            · have hji : j ≠ i := fun h => hiS (h ▸ hj)
              simpa [fl, hji] using hyS j hj
      have hfl_sum : ∑ x : Fin n → Bool,
            (if marg p S (fl x i) = 0 then 0 else marg p (insert i S) (fl x i) * marg p T (fl x i) / marg p S (fl x i)) / d =
          ∑ x : Fin n → Bool,
            (if marg p S x = 0 then 0 else marg p (insert i S) x * marg p T x / marg p S x) / d :=
        Finset.sum_bij (fun x _ => fl x i) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by have := congrArg (fun z => fl z i) h; simpa [fl_fl] using this)
          (fun b _ => ⟨fl b i, Finset.mem_univ _, fl_fl b i⟩) (fun _ _ => rfl)
      have havg_sum : 2 * ∑ x : Fin n → Bool,
            (if marg p S x = 0 then 0 else marg p (insert i S) x * marg p T x / marg p S x) / d =
          ∑ x : Fin n → Bool, marg p T x / d := by
        have hadd : 2 * ∑ x : Fin n → Bool,
              (if marg p S x = 0 then 0 else marg p (insert i S) x * marg p T x / marg p S x) / d =
            ∑ x : Fin n → Bool,
              ((if marg p S x = 0 then 0 else marg p (insert i S) x * marg p T x / marg p S x) / d +
               (if marg p S (fl x i) = 0 then 0 else marg p (insert i S) (fl x i) * marg p T (fl x i) / marg p S (fl x i)) / d) := by
          rw [Finset.sum_add_distrib, hfl_sum]; ring
        rw [hadd]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hfl_S, hfl_T]
        by_cases hS0 : marg p S x = 0
        · have hT0 : marg p T x = 0 := by
            have hle : marg p T x ≤ marg p S x :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun j hj => (Finset.mem_filter.mp hz).2 j (hST hj)⟩) (fun _ _ _ => hp0 _)
            linarith [hmarg_nn T x]
          simp [hS0, hT0]
        · simp only [hS0, ite_false]
          have hsp := hsplit_S x
          field_simp [hS0, hd_pos.ne']; rw [hsp]
      have : ∑ x : Fin n → Bool, marg p T x / (2 * d) = (∑ x : Fin n → Bool, marg p T x / d) / 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
      linarith
    have hT_tot : ∑ x : Fin n → Bool, marg p T x / (2 * d) = ∑ x : Fin n → Bool, p x := by
      have hcard_T : n - T.card = n - (insert i T).card + 1 := by
        have h1 : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
        have h2 : (insert i T).card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        omega
      have hfc_T : ∀ y : Fin n → Bool,
          ((Finset.univ.filter (fun x : Fin n → Bool => ∀ j ∈ T, x j = y j)).card : ℝ) = 2 * d := fun y => by
        have hbij : (Finset.univ.filter (fun x : Fin n → Bool => ∀ j ∈ T, x j = y j)).card =
            Fintype.card ({j : Fin n // j ∉ T} → Bool) := by
          refine Finset.card_bij (fun x _ j => x j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a ha b hb h; ext j
            by_cases hj : j ∈ T
            · rw [(Finset.mem_filter.mp ha).2 j hj, (Finset.mem_filter.mp hb).2 j hj]
            · exact congrFun h ⟨j, hj⟩
          · intro g _
            refine ⟨fun j => if hj : j ∈ T then y j else g ⟨j, hj⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [hj]⟩, ?_⟩
            ext ⟨j, hj⟩; simp [hj]
        rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
          Fintype.card_coe, Fintype.card_fin, hcard_T, pow_succ']; push_cast; rfl
      unfold marg; simp_rw [Finset.sum_div, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hsym : ∀ x : Fin n → Bool, (∀ j ∈ T, y j = x j) ↔ (∀ j ∈ T, x j = y j) := fun x =>
        ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
      simp_rw [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfc_T]
      field_simp [hd_pos.ne']
    linarith
  simp_rw [Finset.sum_sub_distrib] at hsum
  linarith

/-- **Theorem 4 (`1A`)**: Exact `∑_i I(W_i; W_{-i}) = TC(W) + Δ_Han(W)` identity & Han's inequality. -/
private theorem thm3c_tc_han {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x : Fin n → Bool, p x = 1) :
    let m (i : Fin n) (b : Bool) := ∑ y : Fin n → Bool with y i = b, p y
    let e := ∑ x : Fin n → Bool, Real.negMulLog (p x)
    let v := ∑ i : Fin n, (e - ∑ x : Fin n → Bool, Real.negMulLog (p x + p (fl x i)) / 2)
    v ≤ e ∧
    ∑ i : Fin n, ∑ x : Fin n → Bool, p x * Real.log (p x / m i (x i) / (p x + p (fl x i))) =
      ∑ i : Fin n, h2 (m i true) - v := by
  intro m e v
  have hH_univ : Hmarg p Finset.univ = e := by
    unfold Hmarg
    have h1 : ∀ x : Fin n → Bool, marg p Finset.univ x = p x := fun x => by
      unfold marg
      have : Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ Finset.univ, y j = x j) = {x} := by
        ext y; simp [funext_iff]
      rw [this, Finset.sum_singleton]
    simp_rw [h1, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, div_one]; rfl
  have hH_empty : Hmarg p ∅ = 0 := by
    unfold Hmarg
    have h1 : ∀ x : Fin n → Bool, marg p ∅ x = 1 := fun x => by
      unfold marg; simpa using hp1
    simp_rw [h1, Real.negMulLog_one, zero_div, Finset.sum_const_zero]
  have hH_erase : ∀ i : Fin n, Hmarg p (Finset.univ.erase i) =
      ∑ x : Fin n → Bool, Real.negMulLog (p x + p (fl x i)) / 2 := fun i => by
    unfold Hmarg
    have hcard : n - (Finset.univ.erase i).card = 1 := by
      have : (Finset.univ.erase i).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hn : 1 ≤ n := Fin.pos i
      omega
    rw [hcard, pow_one]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; unfold marg
    have hset : Finset.univ.filter (fun y : Fin n → Bool => ∀ j ∈ Finset.univ.erase i, y j = x j) =
        {x, fl x i} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        by_cases hyi : y i = x i
        · left; ext j; by_cases hji : j = i
          · subst hji; exact hyi
          · exact h j ⟨hji, trivial⟩
        · right; ext j; by_cases hji : j = i
          · subst hji; simp only [fl, Function.update_self]
            cases h1 : y j <;> cases h2 : x j <;> simp_all
          · simp only [fl, Function.update_of_ne hji]; exact h j ⟨hji, trivial⟩
      · rintro (rfl | rfl) j ⟨hji, _⟩
        · rfl
        · simp only [fl, Function.update_of_ne hji]
    have hne : x ≠ fl x i := fun h => by
      have h0 := congrFun h i; simp only [fl, Function.update_self] at h0
      cases hx : x i <;> rw [hx] at h0 <;> cases h0
    rw [hset, Finset.sum_pair hne]
  refine ⟨?_, ?_⟩
  · let pref : ℕ → Finset (Fin n) := fun k => Finset.univ.filter (fun j : Fin n => j.val < k)
    have hpref0 : pref 0 = ∅ := by ext j; simp [pref]
    have hprefn : pref n = Finset.univ := by ext j; simp [pref]
    have hstep : ∀ i : Fin n, pref (i.val + 1) = insert i (pref i.val) := fun i => by
      ext j; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have htel : ∑ k ∈ Finset.range n, (Hmarg p (pref (k + 1)) - Hmarg p (pref k)) =
        Hmarg p (pref n) - Hmarg p (pref 0) :=
      Finset.sum_range_sub (fun k => Hmarg p (pref k)) n
    have hfin_eq : ∑ i : Fin n, (Hmarg p (pref (i.val + 1)) - Hmarg p (pref i.val)) = e := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => Hmarg p (pref (k + 1)) - Hmarg p (pref k)) n] at htel
      rw [htel, hprefn, hpref0, hH_univ, hH_empty, sub_zero]
    rw [← hfin_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hH_univ, ← hH_erase i, hstep i]
    have hsub : pref i.val ⊆ Finset.univ.erase i := fun j hj => by
      simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ j⟩
    have hins : insert i (Finset.univ.erase i) = Finset.univ :=
      Finset.insert_erase (Finset.mem_univ i)
    have hsm := Hmarg_submod p hp0 (pref i.val) (Finset.univ.erase i) hsub i (Finset.notMem_erase i _)
    rwa [hins] at hsm
  · have hper_i : ∀ i : Fin n,
        ∑ x : Fin n → Bool, p x * Real.log (p x / m i (x i) / (p x + p (fl x i))) =
          h2 (m i true) - (e - ∑ x : Fin n → Bool, Real.negMulLog (p x + p (fl x i)) / 2) := fun i => by
      have hsplit : ∑ x : Fin n → Bool, p x * Real.log (p x / m i (x i) / (p x + p (fl x i))) =
          (∑ x : Fin n → Bool, p x * Real.log (p x)) -
          (∑ x : Fin n → Bool, p x * Real.log (m i (x i))) -
          (∑ x : Fin n → Bool, p x * Real.log (p x + p (fl x i))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hpx : p x = 0
        · simp [hpx]
        have hpx_pos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hpx)
        have hm_pos : 0 < m i (x i) := lt_of_lt_of_le hpx_pos
          (Finset.single_le_sum (f := p) (fun _ _ => hp0 _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩))
        have hpair_pos : 0 < p x + p (fl x i) := by linarith [hp0 (fl x i)]
        rw [Real.log_div (div_pos hpx_pos hm_pos).ne' hpair_pos.ne',
          Real.log_div hpx_pos.ne' hm_pos.ne']; ring
      have h1 : ∑ x : Fin n → Bool, p x * Real.log (p x) = -e := by
        dsimp [e]; rw [← Finset.sum_neg_distrib]; simp [Real.negMulLog]
      have h2' : -(∑ x : Fin n → Bool, p x * Real.log (m i (x i))) = h2 (m i true) := by
        have hcomp : m i false = 1 - m i true := by
          have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → Bool => y i = true) p
          have hmf : m i false = ∑ y : Fin n → Bool with ¬(y i = true), p y := by
            dsimp [m]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext y; simp
          dsimp [m] at *; linarith
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = true)]
        have ht : ∑ x with x i = true, p x * Real.log (m i (x i)) = m i true * Real.log (m i true) := by
          rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], ← Finset.sum_mul]
        have hf : ∑ x with ¬(x i = true), p x * Real.log (m i (x i)) = m i false * Real.log (m i false) := by
          have hc : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool => ¬(x i = true)),
              p x * Real.log (m i (x i)) = p x * Real.log (m i false) := fun x hx => by
            have hxf : x i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
            rw [hxf]
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
          congr 1; dsimp [m]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext y; simp
        rw [ht, hf, hcomp]; unfold h2; simp [Real.negMulLog]; ring
      have h3 : -(∑ x : Fin n → Bool, p x * Real.log (p x + p (fl x i))) =
          ∑ x : Fin n → Bool, Real.negMulLog (p x + p (fl x i)) / 2 := by
        have hfl_sum : ∑ x : Fin n → Bool, p (fl x i) * Real.log (p x + p (fl x i)) =
            ∑ x : Fin n → Bool, p x * Real.log (p x + p (fl x i)) :=
          Finset.sum_bij (fun x _ => fl x i) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => by have := congrArg (fun z => fl z i) h; simpa [fl_fl] using this)
            (fun b _ => ⟨fl b i, Finset.mem_univ _, fl_fl b i⟩)
            (fun x _ => by rw [fl_fl, add_comm])
        have h2x : 2 * -(∑ x : Fin n → Bool, p x * Real.log (p x + p (fl x i))) =
            ∑ x : Fin n → Bool, Real.negMulLog (p x + p (fl x i)) := by
          have hadd : -(∑ x : Fin n → Bool, p x * Real.log (p x + p (fl x i))) +
              -(∑ x : Fin n → Bool, p (fl x i) * Real.log (p x + p (fl x i))) =
              ∑ x : Fin n → Bool, Real.negMulLog (p x + p (fl x i)) := by
            rw [← neg_add, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ => by simp only [Real.negMulLog]; ring
          linarith
        rw [← Finset.sum_div]; linarith
      linarith
    simp_rw [hper_i]; rw [Finset.sum_sub_distrib]

/-! ### Final Assembly: `OMA.solution` -/

end OMA.FEIR33H1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R33.H1 := by
  intro n
  refine ⟨fun f => OMA.FEIR33H1.thm3a_coboundary f,
    fun p O hp_pos hp_sum hO_row hO_col hZ =>
      OMA.FEIR33H1.thm_T3_1 p O hp_pos hp_sum hO_row hO_col hZ,
    fun hn q hq0 hq1 hq_ne =>
      ⟨OMA.FEIR33H1.thm3b_dyadic_bin_impossible hn q hq0 hq1 hq_ne,
        fun O hO_row hO_col hZ =>
          OMA.FEIR33H1.thm_T3_1A hn q hq0 hq1 hq_ne O hO_row hO_col hZ⟩,
    fun p hp0 hp1 => OMA.FEIR33H1.thm3c_tc_han p hp0 hp1⟩
