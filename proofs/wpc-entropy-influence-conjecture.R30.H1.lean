import OMAReductions.R_wpc_entropy_influence_conjecture_R30

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R30.H1`

We prove all four Phase-61/62 pure finite-sum theorem packages bundled in
`OMA.R_wpc_entropy_influence_conjecture_R30.H1`:

1. **Sharpened Disk `52 M^2` Energy Squaring & Pure `O(I)` Discrete Hypercube Polar–Mehler
   (`C1` Step 2 & `C2`)**:
   - `E(h^2) ≤ 52 M^2 E(h)` for all `h : (Fin n → Bool) → ℂ` with `∀ x, ‖h x‖ ≤ M`,
   - `(1/4) E_{f^2}[|S| log(|S| + 1)] - E_f[|S| log(|S| + 1)] ≤ 32 I(f)` and
     `(1/4) E_{f^2}[log(|S|!)] - E_f[log(|S|!)] ≤ 33 I(f)` for all `S^1`-valued `f` (proved
     purely via the finite-sum lazy walk `Q := I - (1/(2n)) L`, with zero integrals).
2. **Exact Block-Peeling Poisson-KL Identity, Steiner Wall-Breaking Lower Bound, & Exact Gate-5
   Pythagorean Identity (`P4`)**:
   - Exact Block-Peeling Poisson-KL identity and `E_Z(f) ≤ 2 I_Z(f)` for all `f : B → ℂ`,
   - Exact Gate-5 Pythagorean identity for all positive coordinate weights `v`.
3. **Lens-8 Unit-Trace SDP Master Dual, Universal `2n` Commutator Floor, Fano-Plane `n = 3`
   Impossibility over `ℂ`, & Kronecker Tensor-Product Closure (`L8-7, L8-8, L8-10(1)-(2)`)**.
4. **Exact 4-Point Negative Sum Rule & Signed `MDE` Support Lower Bound + Lagrangian-Hyperplane
   Gross LSI (`L8-9, L8-14`)**.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR30H1

open OMA.S_wpc_entropy_influence_conjecture Matrix Finset Equiv
open scoped Nat Kronecker symmDiff

/-! ### Part 0: Core Discrete Fourier, Complex Fourier, Jensen, & Gross LSI Toolkit -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x, g x

private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sgn (x i)

private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

private noncomputable def di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) : ℝ :=
  (g (Function.update x i false) - g (Function.update x i true)) / 2

private noncomputable def dirE {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ i, avg (fun x => di g i x ^ 2)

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

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]

private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]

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

private lemma avg_xor_shift {n : ℕ} (y : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (fun i => xor (x i) (y i))) = avg g := by
  have hinv : Function.Involutive (fun x : Fin n → Bool => fun i => xor (x i) (y i)) := by
    intro x; ext i; dsimp only; cases x i <;> cases y i <;> rfl
  unfold avg; congr 1; exact Equiv.sum_comp hinv.toPerm g

private lemma avg_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) g,
    Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  field_simp; ring

private lemma di_update_self {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n)
    (x : Fin n → Bool) (b : Bool) : di g i (Function.update x i b) = di g i x := by
  simp [di]

private lemma di_sq_eq_fl {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) :
    di g i x ^ 2 = ((g x - g (fl x i)) / 2) ^ 2 := by
  unfold di fl
  cases hxi : x i
  · have hf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [hf]
  · have ht : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
    simp [ht]; ring

private lemma avg_di_mul_indep {n : ℕ} (i : Fin n) (h v : (Fin n → Bool) → ℝ)
    (hv : ∀ x b, v (Function.update x i b) = v x) :
    avg (fun x => di h i x * v x) = avg (fun x => h x * (sgn (x i) * v x)) := by
  have hpair : ∀ x : Fin n → Bool,
      h x * (sgn (x i) * v x) +
      h (fl x i) * (sgn (fl x i i) * v (fl x i)) = 2 * (di h i x * v x) := by
    intro x; unfold fl di; rw [Function.update_self, hv x (!(x i))]
    cases hxi : x i
    · have hf : Function.update x i false = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, hf]; ring
    · have ht : Function.update x i true = x := by ext j; by_cases hj : j = i <;> simp [hj, hxi]
      simp [sgn, ht]; ring
  have h1 := avg_flip i (fun x => h x * (sgn (x i) * v x))
  have h2 : avg (fun x => h x * (sgn (x i) * v x)) +
      avg (fun x => h (fl x i) * (sgn (fl x i i) * v (fl x i))) =
      avg (fun x => 2 * (di h i x * v x)) := by
    rw [← avg_add]; exact congrArg avg (funext hpair)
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

private lemma chi_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x ^ 2 = 1 := by
  rw [sq, chi_mul_chi, symmDiff_self]; simp [chi]

private lemma chi_eq_one_or_neg_one {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi S x = 1 ∨ chi S x = -1 := by
  have h := chi_sq S x
  have : (chi S x - 1) * (chi S x + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h2
  · left; linarith
  · right; linarith

private lemma chi_false {n : ℕ} (S : Finset (Fin n)) :
    chi S (fun _ => false) = 1 := by
  unfold chi; simp [sgn]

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

private lemma fh_di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fh (di g i) S = if i ∈ S then 0 else fh g (insert i S) := by
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hneg : ∀ x : Fin n → Bool, di g i (fl x i) * chi S (fl x i) = -(di g i x * chi S x) := by
      intro x; unfold fl; rw [di_update_self]; unfold chi
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi, Function.update_self]
      have hrest : ∏ j ∈ S.erase i, sgn (Function.update x i (!(x i)) j) =
          ∏ j ∈ S.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 : fh (di g i) S = -fh (di g i) S := by
      calc fh (di g i) S
          = avg (fun x => di g i (fl x i) * chi S (fl x i)) := (avg_flip i _).symm
        _ = avg (fun x => -(di g i x * chi S x)) := congrArg avg (funext hneg)
        _ = -fh (di g i) S := by simpa [fh] using avg_const_mul (-1) (fun x => di g i x * chi S x)
    linarith
  · rw [if_neg hi]; unfold fh
    have hind : ∀ x b, chi S (Function.update x i b) = chi S x := fun x b =>
      Finset.prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    rw [avg_di_mul_indep i g (chi S) hind]
    refine congrArg avg (funext fun x => ?_); unfold chi; rw [Finset.prod_insert hi]

private lemma avg_di_sq_eq_sum {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) :
    avg (fun x => di g i x ^ 2) = ∑ S : Finset (Fin n), if i ∈ S then fh g S ^ 2 else 0 := by
  rw [← parseval]; simp_rw [fh_di]
  have hsq : ∀ T : Finset (Fin n),
      (if i ∈ T then (0 : ℝ) else fh g (insert i T)) ^ 2 =
      if i ∉ T then fh g (insert i T) ^ 2 else 0 := fun T => by by_cases hi : i ∈ T <;> simp [hi]
  simp_rw [hsq]
  rw [← Finset.sum_filter (p := fun T : Finset (Fin n) => i ∉ T) (s := Finset.univ)]
  rw [← Finset.sum_filter (p := fun S : Finset (Fin n) => i ∈ S) (s := Finset.univ)]
  refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have := congrArg (fun S => S.erase i) heq
    simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S.erase i, by simp, Finset.insert_erase hS⟩
  · intro _ _; rfl

private lemma dirE_eq_sum_card {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    dirE g = ∑ S : Finset (Fin n), (S.card : ℝ) * fh g S ^ 2 := by
  unfold dirE; simp_rw [avg_di_sq_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp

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

private lemma negMulLog_mul_pos {c q : ℝ} (hc : 0 < c) (hq : 0 ≤ q) :
    Real.negMulLog (c * q) = c * Real.negMulLog q + q * Real.negMulLog c := by
  rcases hq.eq_or_lt with rfl | hq'
  · simp
  · unfold Real.negMulLog; rw [Real.log_mul hc.ne' hq'.ne']; ring

private lemma jensen_negMulLog {ι : Type*} [Fintype ι] (w u : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hu : ∀ i, 0 ≤ u i) :
    ∑ i, w i * Real.negMulLog (u i) ≤ Real.negMulLog (∑ i, w i * u i) := by
  set M := ∑ i, w i * u i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hu i)
  rcases hM.eq_or_lt with hM0 | hMpos
  · have hzero : ∀ i, w i * Real.negMulLog (u i) = 0 := fun i => by
      have hwi_ui : w i * u i = 0 :=
        le_antisymm (by rw [hM0]; exact Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (hu j)) (Finset.mem_univ i))
          (mul_nonneg (hw i) (hu i))
      rcases mul_eq_zero.mp hwi_ui with h1 | h2
      · simp [h1]
      · simp [h2]
    rw [← hM0]; simp [hzero]
  · have hpt : ∀ i, w i * Real.negMulLog (u i) + (w i * u i) * Real.log M ≤ w i * M - w i * u i := by
      intro i
      rcases (hu i).eq_or_lt with hu0 | hupos
      · rw [← hu0]; simp; exact mul_nonneg (hw i) hMpos.le
      · have hlog := Real.log_le_sub_one_of_pos (div_pos hMpos hupos)
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg (hw i) hupos.le)
        rw [Real.log_div hMpos.ne' hupos.ne'] at hmul
        have hrhs : w i * u i * (M / u i - 1) = w i * M - w i * u i := by field_simp [hupos.ne']
        unfold Real.negMulLog; linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hw1,
      one_mul] at hsum
    change (∑ x, w x * Real.negMulLog (u x)) + M * Real.log M ≤ M - M at hsum
    unfold Real.negMulLog at hsum ⊢; linarith

private lemma gross_phi_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 2 * x ^ 2 + (1 + x ^ 2) * Real.log (1 + x ^ 2) -
      (1 + x) ^ 2 * Real.log (1 + x) - (1 - x) ^ 2 * Real.log (1 - x) := by
  by_cases hx_eq1 : x = 1
  · subst hx_eq1
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have h1 : (1 + (1 : ℝ)) = 2 := by norm_num
    have h2 : (1 + (1 : ℝ) ^ 2) = 2 := by norm_num
    have h3 : (1 - (1 : ℝ)) = 0 := by norm_num
    rw [h1, h2, h3]
    simp only [one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero]; linarith
  · have hx_lt1 : x < 1 := lt_of_le_of_ne hx1 hx_eq1
    let psi : ℝ → ℝ := fun t =>
      2 * t ^ 2 + (1 + t ^ 2) * Real.log (1 + t ^ 2) -
        (1 + t) ^ 2 * Real.log (1 + t) - (1 - t) ^ 2 * Real.log (1 - t)
    let psi' : ℝ → ℝ := fun t =>
      4 * t + 2 * t * Real.log (1 + t ^ 2) -
        2 * (1 + t) * Real.log (1 + t) + 2 * (1 - t) * Real.log (1 - t)
    have hderiv_psi : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt psi (psi' t) t := by
      intro t ht
      have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      have h1pt2 : 1 + t ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * t) t := by
        have h := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
        rwa [show (2 : ℝ) * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = 4 * t by norm_num; ring] at h
      have hd_1pt2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
        rwa [show (0 : ℝ) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by norm_num] at h
      have hd2 := hd_1pt2.fun_mul (hd_1pt2.log h1pt2)
      have hd_1pt : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
        rwa [zero_add] at h
      have hd3 := (by
          have h := hd_1pt.fun_pow 2
          rwa [show ((2 : ℕ) : ℝ) * (1 + t) ^ (2 - 1) * 1 = 2 * (1 + t) by norm_num] at h :
          HasDerivAt (fun t : ℝ => (1 + t) ^ 2) (2 * (1 + t)) t).fun_mul (hd_1pt.log h1pt)
      have hd_1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        rwa [zero_sub] at h
      have hd4 := (by
          have h := hd_1mt.fun_pow 2
          rwa [show ((2 : ℕ) : ℝ) * (1 - t) ^ (2 - 1) * (-1) = -2 * (1 - t) by norm_num] at h :
          HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - t)) t).fun_mul (hd_1mt.log h1mt)
      have hdeq : 4 * t + (2 * t * Real.log (1 + t ^ 2) + (1 + t ^ 2) * (2 * t / (1 + t ^ 2))) -
          (2 * (1 + t) * Real.log (1 + t) + (1 + t) ^ 2 * (1 / (1 + t))) -
          (-2 * (1 - t) * Real.log (1 - t) + (1 - t) ^ 2 * (-1 / (1 - t))) = psi' t := by
        dsimp only [psi']; field_simp [h1pt, h1mt, h1pt2]; ring
      rw [← hdeq]; exact ((hd1.fun_add hd2).fun_sub hd3).fun_sub hd4
    have hderiv_psi' : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt psi' (2 * Real.log ((1 + t ^ 2) / (1 - t ^ 2)) + 4 * t ^ 2 / (1 + t ^ 2)) t := by
      intro t ht
      have h1pt_pos : 0 < 1 + t := by linarith [ht.1]
      have h1mt_pos : 0 < 1 - t := by linarith [ht.2]
      have h1pt2_pos : 0 < 1 + t ^ 2 := by positivity
      have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have h1pt := h1pt_pos.ne'; have h1mt := h1mt_pos.ne'; have h1pt2 := h1pt2_pos.ne'
      have hd1 : HasDerivAt (fun t : ℝ => 4 * t) 4 t := by
        have h := (hasDerivAt_id' t).const_mul (4 : ℝ)
        rwa [mul_one] at h
      have hd_1pt2 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)
        rwa [show (0 : ℝ) + ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by norm_num] at h
      have hd2 := (by
          have h := (hasDerivAt_id' t).const_mul (2 : ℝ)
          rwa [mul_one] at h :
        HasDerivAt (fun t : ℝ => 2 * t) 2 t).fun_mul (hd_1pt2.log h1pt2)
      have hd_1pt : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)
        rwa [zero_add] at h
      have hd3 := (by
          have h := hd_1pt.const_mul (2 : ℝ)
          rwa [mul_one] at h :
        HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 t).fun_mul (hd_1pt.log h1pt)
      have hd_1mt : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
        rwa [zero_sub] at h
      have hd4 := (by
          have h := hd_1mt.const_mul (2 : ℝ)
          rwa [show (2 : ℝ) * (-1) = -2 by norm_num] at h :
        HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) t).fun_mul (hd_1mt.log h1mt)
      have hlog_comb : Real.log ((1 + t ^ 2) / (1 - t ^ 2)) =
          Real.log (1 + t ^ 2) - Real.log (1 + t) - Real.log (1 - t) := by
        rw [Real.log_div h1pt2 h1mt2_pos.ne', show 1 - t ^ 2 = (1 + t) * (1 - t) by ring,
          Real.log_mul h1pt h1mt]; ring
      have hdeq : (4 : ℝ) + (2 * Real.log (1 + t ^ 2) + 2 * t * (2 * t / (1 + t ^ 2))) -
          (2 * Real.log (1 + t) + 2 * (1 + t) * (1 / (1 + t))) +
          (-2 * Real.log (1 - t) + 2 * (1 - t) * (-1 / (1 - t))) =
          2 * Real.log ((1 + t ^ 2) / (1 - t ^ 2)) + 4 * t ^ 2 / (1 + t ^ 2) := by
        rw [hlog_comb]; field_simp [h1pt, h1mt, h1pt2]; ring
      rw [← hdeq]; exact ((hd1.fun_add hd2).fun_sub hd3).fun_add hd4
    have hpsi'_mono : MonotoneOn psi' (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun t ht => (hderiv_psi' t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv_psi' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht; have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv_psi' t ht').deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hlog_nn : 0 ≤ Real.log ((1 + t ^ 2) / (1 - t ^ 2)) :=
        Real.log_nonneg ((one_le_div h1mt2).mpr (by nlinarith [sq_nonneg t]))
      have hfrac_nn : 0 ≤ 4 * t ^ 2 / (1 + t ^ 2) := by positivity
      linarith
    have hpsi_mono : MonotoneOn psi (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun t ht => (hderiv_psi t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv_psi t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht; have ht' : t ∈ Set.Ico (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv_psi t ht').deriv]
      have h0 : psi' 0 = 0 := by simp [psi']
      rw [← h0]; exact hpsi'_mono ⟨le_rfl, by norm_num⟩ ht' ht'.1
    have h0 : psi 0 = 0 := by simp [psi]
    change 0 ≤ psi x; rw [← h0]; exact hpsi_mono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx_lt1⟩ hx0

private lemma two_point_gross_lsi (a b : ℝ) :
    (a ^ 2 * Real.log (a ^ 2) + b ^ 2 * Real.log (b ^ 2)) / 2 -
      ((a ^ 2 + b ^ 2) / 2) * Real.log ((a ^ 2 + b ^ 2) / 2) ≤ (a - b) ^ 2 / 2 := by
  have habs_le : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := by
    have h1 : a * b ≤ |a| * |b| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |a| ^ 2 = a ^ 2 := sq_abs a; have h3 : |b| ^ 2 = b ^ 2 := sq_abs b; nlinarith
  suffices hnonneg : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → v ≤ u →
      (u ^ 2 * Real.log (u ^ 2) + v ^ 2 * Real.log (v ^ 2)) / 2 -
        ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) ≤ (u - v) ^ 2 / 2 by
    have hsym : (|a| ^ 2 * Real.log (|a| ^ 2) + |b| ^ 2 * Real.log (|b| ^ 2)) / 2 -
        ((|a| ^ 2 + |b| ^ 2) / 2) * Real.log ((|a| ^ 2 + |b| ^ 2) / 2) ≤ (|a| - |b|) ^ 2 / 2 := by
      rcases le_total |b| |a| with hba | hab
      · exact hnonneg |a| |b| (abs_nonneg a) (abs_nonneg b) hba
      · have := hnonneg |b| |a| (abs_nonneg b) (abs_nonneg a) hab
        rw [add_comm (|b| ^ 2), show (|b| - |a|) ^ 2 = (|a| - |b|) ^ 2 by ring] at this; linarith
    rw [sq_abs, sq_abs] at hsym; linarith
  intro u v hu0 hv0 hvu
  by_cases hu : u = 0
  · have hv : v = 0 := le_antisymm (hu ▸ hvu) hv0; simp [hu, hv]
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
    set s := (u + v) / 2; set x := (u - v) / (u + v)
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
    have hx1 : x ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hu_eq : u = s * (1 + x) := by dsimp [s, x]; field_simp [show u + v ≠ 0 by linarith]; ring
    have hv_eq : v = s * (1 - x) := by dsimp [s, x]; field_simp [show u + v ≠ 0 by linarith]; ring
    have huv_eq : (u ^ 2 + v ^ 2) / 2 = s ^ 2 * (1 + x ^ 2) := by rw [hu_eq, hv_eq]; ring
    have hdiff_eq : (u - v) ^ 2 / 2 = 2 * s ^ 2 * x ^ 2 := by rw [hu_eq, hv_eq]; ring
    have hlog_u : u ^ 2 * Real.log (u ^ 2) =
        2 * s ^ 2 * (1 + x) ^ 2 * Real.log s + 2 * s ^ 2 * (1 + x) ^ 2 * Real.log (1 + x) := by
      rw [hu_eq, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog_v : v ^ 2 * Real.log (v ^ 2) =
        2 * s ^ 2 * (1 - x) ^ 2 * Real.log s + 2 * s ^ 2 * (1 - x) ^ 2 * Real.log (1 - x) := by
      by_cases hx_eq1 : x = 1
      · rw [hv_eq, hx_eq1]; simp
      · have h1mx_pos : 0 < 1 - x := by linarith [lt_of_le_of_ne hx1 hx_eq1]
        rw [hv_eq, mul_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
    have hlog_avg : ((u ^ 2 + v ^ 2) / 2) * Real.log ((u ^ 2 + v ^ 2) / 2) =
        2 * s ^ 2 * (1 + x ^ 2) * Real.log s + s ^ 2 * (1 + x ^ 2) * Real.log (1 + x ^ 2) := by
      rw [huv_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    have hmul := mul_nonneg (sq_nonneg s) (gross_phi_nonneg hx0 hx1)
    rw [hlog_u, hlog_v, hlog_avg, hdiff_eq]; linarith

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

private lemma dirE_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    dirE g = (dirE (fun y => g (Fin.cons false y)) + dirE (fun y => g (Fin.cons true y))) / 2 +
      avg (fun y => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
  unfold dirE; rw [Fin.sum_univ_succ]
  have h0 : avg (fun x => di g 0 x ^ 2) =
      avg (fun y => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
    rw [avg_cons]
    have hpt : ∀ (b : Bool) (y : Fin m → Bool),
        di g 0 (Fin.cons b y) = (g (Fin.cons false y) - g (Fin.cons true y)) / 2 := by
      intro b y; unfold di
      have hupd : ∀ c : Bool,
          Function.update (Fin.cons (α := fun _ => Bool) b y) (0 : Fin (m + 1)) c =
            Fin.cons (α := fun _ => Bool) c y := by
        intro c; ext k; refine Fin.cases ?_ ?_ k
        · simp
        · intro j; simp [Fin.succ_ne_zero]
      rw [hupd false, hupd true]
    simp_rw [hpt]; ring
  have hsucc : ∀ j : Fin m, avg (fun x => di g j.succ x ^ 2) =
      (avg (fun y => di (fun z => g (Fin.cons false z)) j y ^ 2) +
       avg (fun y => di (fun z => g (Fin.cons true z)) j y ^ 2)) / 2 := by
    intro j; rw [avg_cons]
    have hpt : ∀ (b : Bool) (y : Fin m → Bool),
        di g j.succ (Fin.cons b y) = di (fun z => g (Fin.cons b z)) j y := by
      intro b y; unfold di
      have hupd : ∀ c : Bool,
          Function.update (Fin.cons (α := fun _ => Bool) b y) j.succ c =
            Fin.cons (α := fun _ => Bool) b (Function.update y j c) := by
        intro c; ext k; refine Fin.cases ?_ ?_ k
        · rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; rfl
        · intro l; by_cases hl : l = j <;> simp [hl]
      rw [hupd false, hupd true]
    simp_rw [hpt]
  rw [h0]; simp_rw [hsucc, ← Finset.sum_div, Finset.sum_add_distrib]; ring

private lemma gross_lsi_negMulLog : ∀ (m : ℕ) (g : (Fin m → Bool) → ℝ),
    Real.negMulLog (avg (fun x => g x ^ 2)) ≤ avg (fun x => Real.negMulLog (g x ^ 2)) + 2 * dirE g := by
  intro m; induction m with
  | zero =>
    intro g
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    unfold avg dirE; rw [hfun]; simp
  | succ m ih =>
    intro g
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    set P0 := avg (fun y => g0 y ^ 2); set P1 := avg (fun y => g1 y ^ 2)
    have hP0 : 0 ≤ P0 := avg_nonneg fun _ => sq_nonneg _
    have hP1 : 0 ≤ P1 := avg_nonneg fun _ => sq_nonneg _
    have h2pt : (P0 * Real.log P0 + P1 * Real.log P1) / 2 -
        ((P0 + P1) / 2) * Real.log ((P0 + P1) / 2) ≤ (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 := by
      have := two_point_gross_lsi (Real.sqrt P0) (Real.sqrt P1)
      rwa [Real.sq_sqrt hP0, Real.sq_sqrt hP1] at this
    have hmink : (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 ≤
        2 * avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
      have hcs := avg_mul_le_sqrt_mul_sqrt g0 g1
      have hsq_eq : 2 * avg (fun y => ((g0 y - g1 y) / 2) ^ 2) =
          (P0 + P1 - 2 * avg (fun y => g0 y * g1 y)) / 2 := by
        dsimp [P0, P1]; unfold avg
        have hsum : ∑ y : Fin m → Bool, ((g0 y - g1 y) / 2) ^ 2 =
            ((∑ y, g0 y ^ 2) + (∑ y, g1 y ^ 2) - 2 * ∑ y, g0 y * g1 y) / 4 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [hsum]; ring
      have hlhs : (Real.sqrt P0 - Real.sqrt P1) ^ 2 / 2 =
          (P0 + P1 - 2 * (Real.sqrt P0 * Real.sqrt P1)) / 2 := by
        rw [sub_sq, Real.sq_sqrt hP0, Real.sq_sqrt hP1]; ring
      rw [hsq_eq, hlhs]; linarith
    have ih0 := ih g0; have ih1 := ih g1
    rw [avg_cons (fun x => g x ^ 2), avg_cons (fun x => Real.negMulLog (g x ^ 2)), dirE_cons g]
    change Real.negMulLog ((P0 + P1) / 2) ≤
      (avg (fun y => Real.negMulLog (g0 y ^ 2)) + avg (fun y => Real.negMulLog (g1 y ^ 2))) / 2 +
        2 * ((dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2))
    unfold Real.negMulLog at ih0 ih1 ⊢; linarith

private lemma gross_lsi_complex {m : ℕ} (u : (Fin m → Bool) → ℂ) :
    Real.negMulLog (avg (fun z => ‖u z‖ ^ 2)) ≤
      avg (fun z => Real.negMulLog (‖u z‖ ^ 2)) + 2 * ∑ i : Fin m, avg (fun z => ‖lc u i z‖ ^ 2) := by
  have hreal := gross_lsi_negMulLog m (fun z => ‖u z‖)
  have hdir : dirE (fun z => ‖u z‖) ≤ ∑ i : Fin m, avg (fun z => ‖lc u i z‖ ^ 2) := by
    unfold dirE
    refine Finset.sum_le_sum fun i _ => avg_mono fun z => ?_
    rw [di_sq_eq_fl]
    have htri : |‖u z‖ - ‖u (fl z i)‖| ≤ ‖u z - u (fl z i)‖ := abs_norm_sub_norm_le _ _
    have hsq : ((‖u z‖ - ‖u (fl z i)‖) / 2) ^ 2 ≤ (‖u z - u (fl z i)‖ / 2) ^ 2 := by
      have : (‖u z‖ - ‖u (fl z i)‖) ^ 2 ≤ ‖u z - u (fl z i)‖ ^ 2 := by
        rw [← sq_abs (‖u z‖ - ‖u (fl z i)‖)]
        nlinarith [abs_nonneg (‖u z‖ - ‖u (fl z i)‖), norm_nonneg (u z - u (fl z i))]
      linarith
    have hlc : ‖lc u i z‖ = ‖u z - u (fl z i)‖ / 2 := by
      unfold lc; rw [norm_div, Complex.norm_ofNat]
    rw [hlc]; exact hsq
  linarith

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
      3 * ((k : ℝ) / (2 * (n : ℝ))) := by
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
    have h1_div_M : 1 / (M : ℝ) ≤ 2 * α := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hlt' : (2 * (n : ℝ)) < ((M : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hlt_M1
      have hM1_le : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
        have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
        linarith
      have h1 : 1 < ((M : ℝ) + 1) * α := by
        dsimp [α]; rw [mul_div_assoc', one_lt_div (by positivity)]; exact hlt'
      have h2 : 1 ≤ 2 * (M : ℝ) * α := by nlinarith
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
    have hpart2 : ∑ r ∈ Finset.Icc (M + 1) (2 * n), (1 - (1 - α) ^ r) ^ 2 / (r : ℝ) ^ 2 ≤ 2 * α := by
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
          ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by ring
    rw [hdiff]
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- **Theorem 1b (`C2`)**: Pure finite-sum `O(I)` hypercube Polar–Mehler (`≤ 32 I`) & factorial gap (`≤ 33 I`). -/
theorem thm1_polar_mehler {n : ℕ} (f : (Fin n → Bool) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    (∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) * (Pc (f ^ 2) S / 4 - Pc f S)) ≤
      32 * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S ∧
    (∑ S : Finset (Fin n), Real.log ((S.card !) : ℝ) * (Pc (f ^ 2) S / 4 - Pc f S)) ≤
      33 * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S := by
  by_cases hn0 : n = 0
  · subst hn0
    have hcard0 : ∀ S : Finset (Fin 0), S.card = 0 := fun S => by
      have : S = ∅ := Subsingleton.elim S ∅; simp [this]
    simp [hcard0]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
  set I_f : ℝ := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc f S
  have hI_nn : 0 ≤ I_f := Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hf_le1 : ∀ x, ‖f x‖ ≤ 1 := fun x => (hf x).le
  have hI_f2_le : (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 ≤ I_f := by
    have h := inf_sub_sq_quarter f
    have h0 : avg (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) = 0 := by
      have : (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) = fun _ => 0 := by
        ext x; rw [hf x]; ring
      rw [this, avg_const]
    have h4_nn : 0 ≤ ∑ j : Fin n, avg (fun x => ‖lc f j x‖ ^ 4) :=
      Finset.sum_nonneg fun j _ => avg_nonneg fun x => by positivity
    linarith
  have hI_f_id : I_f - (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 =
      ∑ j : Fin n, avg (fun x => ‖lc f j x‖ ^ 4) := by
    have h := inf_sub_sq_quarter f
    have h0 : avg (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) = 0 := by
      have : (fun x => (1 - ‖f x‖ ^ 2) * ∑ j : Fin n, ‖lc f j x‖ ^ 2) = fun _ => 0 := by
        ext x; rw [hf x]; ring
      rw [this, avg_const]
    linarith
  -- Main Polar-Mehler bound for Φ_n
  set Φ : ℕ → ℝ := fun k =>
    ∑ r ∈ Finset.Icc 1 (2 * n), (1 - (1 - (k : ℝ) / (2 * (n : ℝ))) ^ (2 * r)) / (r : ℝ)
  -- Per-step bound at r ∈ Icc 1 (2*n)
  have hstep : ∀ r : ℕ,
      ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4 - I_f) -
        ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S) / 4 -
          ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] f) S) ≤
        (6 + 2 * Real.sqrt 13) * Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) *
          Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) +
        Real.sqrt 13 * Real.sqrt (avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ ^ 2)) *
          Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) := by
    intro r
    let fr := Qop^[r] f
    have hfr_le : ∀ x, ‖fr x‖ ≤ 1 := norm_Qop_iter_le hn r f hf_le1
    set E_fr := ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc fr S
    -- Part A: (I(fr) - I(fr^2)/4) - (I(f) - I(f^2)/4) ≤ 6 ‖f - fr‖_2 √(E_fr)
    have hA : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc fr S) -
          (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) / 4) -
        (I_f - (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4) ≤
        6 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2)) * Real.sqrt E_fr := by
      rw [inf_sub_sq_quarter fr, hI_f_id]
      have hI4 := I4_Qop_iter_le hn r f
      have hpt : ∀ x, (1 - ‖fr x‖ ^ 2) * ∑ j : Fin n, ‖lc fr j x‖ ^ 2 ≤
          2 * (‖f x - fr x‖ * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) := fun x => by
        have h1 : 1 - ‖fr x‖ ^ 2 = (1 + ‖fr x‖) * (‖f x‖ - ‖fr x‖) := by rw [hf x]; ring
        have h2 : ‖f x‖ - ‖fr x‖ ≤ ‖f x - fr x‖ := by
          linarith [le_abs_self (‖f x‖ - ‖fr x‖), abs_norm_sub_norm_le (f x) (fr x)]
        have h3 : 1 - ‖fr x‖ ^ 2 ≤ 2 * ‖f x - fr x‖ := by
          rw [h1]; nlinarith [hfr_le x, norm_nonneg (fr x), norm_nonneg (f x - fr x)]
        have hg : 0 ≤ ∑ j : Fin n, ‖lc fr j x‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
        nlinarith
      have havg_le : avg (fun x => (1 - ‖fr x‖ ^ 2) * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) ≤
          2 * avg (fun x => ‖f x - fr x‖ * ∑ j : Fin n, ‖lc fr j x‖ ^ 2) := by
        rw [← avg_const_mul]; exact avg_mono hpt
      have hcs := avg_mul_le_sqrt_mul_sqrt (fun x => ‖f x - fr x‖) (fun x => ∑ j : Fin n, ‖lc fr j x‖ ^ 2)
      have hgl4 := thm2_grad_l4 fr 1 hfr_le
      rw [one_pow, mul_one, avg_norm_lap_sq] at hgl4
      have hsqrt_gl4 : Real.sqrt (avg (fun x => (∑ j : Fin n, ‖lc fr j x‖ ^ 2) ^ 2)) ≤ 3 * Real.sqrt E_fr := by
        have hr : Real.sqrt (9 * E_fr) = 3 * Real.sqrt E_fr := by
          rw [Real.sqrt_mul (by positivity), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← hr]; exact Real.sqrt_le_sqrt hgl4
      nlinarith [Real.sqrt_nonneg (avg (fun x => ‖f x - fr x‖ ^ 2))]
    -- Part B: (1/4) (I(fr^2) - I(Q^r(f^2))) ≤ √13 √(E_fr) (‖f^2 - Q^r(f^2)‖_2 + 2 ‖f - fr‖_2)
    have hB : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) -
          (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S)) / 4 ≤
        Real.sqrt 13 * Real.sqrt E_fr *
          (Real.sqrt (avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ ^ 2)) +
           2 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2))) := by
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
      -- Triangle inequality on L^2 norm of W
      have hW_tri : Real.sqrt (avg (fun x => ‖W x‖ ^ 2)) ≤
          Real.sqrt (avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ ^ 2)) +
            2 * Real.sqrt (avg (fun x => ‖f x - fr x‖ ^ 2)) := by
        have hpt : ∀ x, ‖W x‖ ≤ ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ + 2 * ‖f x - fr x‖ := fun x => by
          have hw : W x = -( (f ^ 2) x - Qop^[r] (f ^ 2) x ) + ((f ^ 2) x - (fr ^ 2) x) := by
            dsimp [W]; ring
          have hfac : (f ^ 2) x - (fr ^ 2) x = (f x + fr x) * (f x - fr x) := by
            simp only [Pi.pow_apply]; ring
          have h2 : ‖(f ^ 2) x - (fr ^ 2) x‖ ≤ 2 * ‖f x - fr x‖ := by
            rw [hfac, norm_mul]
            have hsum : ‖f x + fr x‖ ≤ 2 := by
              calc ‖f x + fr x‖ ≤ ‖f x‖ + ‖fr x‖ := norm_add_le _ _
                _ ≤ 2 := by linarith [hf x, hfr_le x]
            exact mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
          calc ‖W x‖ ≤ ‖-((f ^ 2) x - Qop^[r] (f ^ 2) x)‖ + ‖(f ^ 2) x - (fr ^ 2) x‖ := by
                rw [hw]; exact norm_add_le _ _
            _ = ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ + ‖(f ^ 2) x - (fr ^ 2) x‖ := by rw [norm_neg]
            _ ≤ ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ + 2 * ‖f x - fr x‖ := by linarith
        set U1 := avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ ^ 2)
        set U2 := avg (fun x => ‖f x - fr x‖ ^ 2)
        have hU1 : 0 ≤ U1 := avg_nonneg fun _ => sq_nonneg _
        have hU2 : 0 ≤ U2 := avg_nonneg fun _ => sq_nonneg _
        have hsq_le : avg (fun x => ‖W x‖ ^ 2) ≤ (Real.sqrt U1 + 2 * Real.sqrt U2) ^ 2 := by
          have h1 : avg (fun x => ‖W x‖ ^ 2) ≤
              avg (fun x => (‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ + 2 * ‖f x - fr x‖) ^ 2) :=
            avg_mono fun x => by nlinarith [hpt x, norm_nonneg (W x)]
          have h2 : avg (fun x => (‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ + 2 * ‖f x - fr x‖) ^ 2) =
              U1 + 4 * avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ * ‖f x - fr x‖) + 4 * U2 := by
            dsimp [U1, U2]
            rw [← avg_const_mul, ← avg_const_mul, ← avg_add, ← avg_add]
            exact congrArg avg (funext fun x => by ring)
          have hcs := avg_mul_le_sqrt_mul_sqrt (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖) (fun x => ‖f x - fr x‖)
          have hrhs : (Real.sqrt U1 + 2 * Real.sqrt U2) ^ 2 = U1 + 4 * (Real.sqrt U1 * Real.sqrt U2) + 4 * U2 := by
            rw [add_sq, mul_pow, Real.sq_sqrt hU1, Real.sq_sqrt hU2]; ring
          rw [hrhs]; linarith
        have hrhs_nn : 0 ≤ Real.sqrt U1 + 2 * Real.sqrt U2 := by positivity
        rw [← Real.sqrt_sq hrhs_nn]; exact Real.sqrt_le_sqrt hsq_le
      have h1 : ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (fr ^ 2) S) -
            (∑ S : Finset (Fin n), (S.card : ℝ) * Pc (Qop^[r] (f ^ 2)) S)) / 4 ≤
          Real.sqrt 13 * Real.sqrt E_fr * Real.sqrt (avg (fun x => ‖W x‖ ^ 2)) := by
        have := mul_le_mul_of_nonneg_right hsqrt52 (Real.sqrt_nonneg (avg (fun x => ‖W x‖ ^ 2)))
        linarith
      have h2 := mul_le_mul_of_nonneg_left hW_tri (mul_nonneg (Real.sqrt_nonneg 13) (Real.sqrt_nonneg E_fr))
      linarith
    linarith
  -- Sum hstep / r over r ∈ Icc 1 (2*n)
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
  -- Helper sum bounds for CS over r ∈ Icc 1 (2*n)
  have hsum_diff : ∀ h : (Fin n → Bool) → ℂ,
      ∑ r ∈ Finset.Icc 1 (2 * n), avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2) / (r : ℝ) ^ 2 ≤
        (3 / (2 * (n : ℝ))) * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S := fun h => by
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
      _ ≤ ∑ S : Finset (Fin n), Pc h S * (3 * ((S.card : ℝ) / (2 * (n : ℝ)))) :=
          Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
            (sum_diff_over_r_sq_le hn ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))) (sq_nonneg _)
      _ = (3 / (2 * (n : ℝ))) * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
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
  -- Cauchy-Schwarz over r ∈ Icc 1 (2*n)
  have hCS_pair : ∀ h : (Fin n → Bool) → ℂ,
      ∑ r ∈ Finset.Icc 1 (2 * n),
        (Real.sqrt (avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2)) / (r : ℝ)) *
          Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) ≤
      Real.sqrt (((3 / (2 * (n : ℝ))) * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S) *
        (((4 * (n : ℝ)) / 3) * I_f)) := fun h => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (2 * n))
      (fun r => Real.sqrt (avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2)) / (r : ℝ))
      (fun r => Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S))
    have hsq1 : ∑ r ∈ Finset.Icc 1 (2 * n), (Real.sqrt (avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2)) / (r : ℝ)) ^ 2 =
        ∑ r ∈ Finset.Icc 1 (2 * n), avg (fun x => ‖h x - Qop^[r] h x‖ ^ 2) / (r : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun r _ => by rw [div_pow, Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)]
    have hsq2 : ∑ r ∈ Finset.Icc 1 (2 * n),
          (Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) ^ 2 =
        ∑ r ∈ Finset.Icc 1 (2 * n), ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S := by
      refine Finset.sum_congr rfl fun r _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hsq1, hsq2] at hcs
    have hB_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (2 * n), ∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S :=
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun S _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hprod := le_trans hcs (mul_le_mul (hsum_diff h) hsum_E hB_nn
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))))
    have hrhs_nn : 0 ≤ ((3 / (2 * (n : ℝ))) * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S) *
        (((4 * (n : ℝ)) / 3) * I_f) :=
      mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        (mul_nonneg (by positivity) hI_nn)
    have hsq_r := Real.sq_sqrt hrhs_nn
    nlinarith [Real.sqrt_nonneg (((3 / (2 * (n : ℝ))) * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc h S) *
      (((4 * (n : ℝ)) / 3) * I_f))]
  have hCS_f : ∑ r ∈ Finset.Icc 1 (2 * n),
      (Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) / (r : ℝ)) *
        Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) ≤ Real.sqrt 2 * I_f := by
    have h := hCS_pair f
    have hsimp : ((3 / (2 * (n : ℝ))) * I_f) * (((4 * (n : ℝ)) / 3) * I_f) = 2 * I_f ^ 2 := by
      field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
    change _ ≤ Real.sqrt (((3 / (2 * (n : ℝ))) * I_f) * (((4 * (n : ℝ)) / 3) * I_f)) at h
    rw [hsimp, Real.sqrt_mul (by norm_num), Real.sqrt_sq hI_nn] at h; exact h
  have hCS_f2 : ∑ r ∈ Finset.Icc 1 (2 * n),
      (Real.sqrt (avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ ^ 2)) / (r : ℝ)) *
        Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) ≤ 2 * Real.sqrt 2 * I_f := by
    have h := hCS_pair (f ^ 2)
    have hbound : ((3 / (2 * (n : ℝ))) * ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) *
        (((4 * (n : ℝ)) / 3) * I_f) ≤ 8 * I_f ^ 2 := by
      have h1 : ∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S ≤ 4 * I_f := by linarith
      have h2 : ((3 / (2 * (n : ℝ))) * (4 * I_f)) * (((4 * (n : ℝ)) / 3) * I_f) = 8 * I_f ^ 2 := by
        field_simp [show (n : ℝ) ≠ 0 by positivity]; ring
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 3 / (2 * (n : ℝ))))
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (4 * (n : ℝ)) / 3) hI_nn)
      linarith
    have hsqrt8 : Real.sqrt (8 * I_f ^ 2) = 2 * Real.sqrt 2 * I_f := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hI_nn, show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    exact h.trans ((Real.sqrt_le_sqrt hbound).trans_eq hsqrt8)
  -- Combine into the Φ_n bound
  have hPhi_bound : ∑ S : Finset (Fin n), (S.card : ℝ) * Φ S.card * (Pc (f ^ 2) S / 4 - Pc f S) ≤
      (6 + 4 * Real.sqrt 13) * Real.sqrt 2 * I_f := by
    rw [← hLHS_eq]
    have hsum := Finset.sum_le_sum fun r (hr : r ∈ Finset.Icc 1 (2 * n)) =>
      div_le_div_of_nonneg_right (hstep r) (by positivity : (0 : ℝ) ≤ (r : ℝ))
    have hrhs_rw : ∑ r ∈ Finset.Icc 1 (2 * n),
        ((6 + 2 * Real.sqrt 13) * Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) +
          Real.sqrt 13 * Real.sqrt (avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ ^ 2)) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S)) / (r : ℝ) =
        (6 + 2 * Real.sqrt 13) * ∑ r ∈ Finset.Icc 1 (2 * n),
          (Real.sqrt (avg (fun x => ‖f x - Qop^[r] f x‖ ^ 2)) / (r : ℝ)) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) +
        Real.sqrt 13 * ∑ r ∈ Finset.Icc 1 (2 * n),
          (Real.sqrt (avg (fun x => ‖(f ^ 2) x - Qop^[r] (f ^ 2) x‖ ^ 2)) / (r : ℝ)) *
            Real.sqrt (∑ S : Finset (Fin n), (S.card : ℝ) ^ 2 * Pc (Qop^[r] f) S) := by
      simp_rw [add_div, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun r _ => by ring
    rw [hrhs_rw] at hsum
    have h1 := mul_le_mul_of_nonneg_left hCS_f (by positivity : 0 ≤ 6 + 2 * Real.sqrt 13)
    have h2 := mul_le_mul_of_nonneg_left hCS_f2 (Real.sqrt_nonneg 13)
    linarith
  -- Transfer from Φ_n(#S) to log(#S + 1)
  have hlog_bound : ∑ S : Finset (Fin n), ((S.card : ℝ) * Real.log ((S.card : ℝ) + 1)) *
        (Pc (f ^ 2) S / 4 - Pc f S) ≤ 32 * I_f := by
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
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have hsq13 : Real.sqrt 13 ≤ 3.61 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq2 : Real.sqrt 2 ≤ 1.415 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hconst : (6 + 4 * Real.sqrt 13) * Real.sqrt 2 + 3 / 2 + 2 * Real.log 2 ≤ 32 := by
      nlinarith [Real.sqrt_nonneg 13, Real.sqrt_nonneg 2]
    have hmul_I : ((6 + 4 * Real.sqrt 13) * Real.sqrt 2 + 3 / 2 + 2 * Real.log 2) * I_f ≤ 32 * I_f :=
      mul_le_mul_of_nonneg_right hconst hI_nn
    have hlog2_I : Real.log 2 * ((∑ S : Finset (Fin n), (S.card : ℝ) * Pc (f ^ 2) S) / 4) ≤ Real.log 2 * I_f :=
      mul_le_mul_of_nonneg_left hI_f2_le hlog2_pos.le
    rw [hdecomp]; linarith
  -- Factorial gap bound (≤ 33 * I_f)
  have hfact_bound : ∑ S : Finset (Fin n), Real.log ((S.card !) : ℝ) * (Pc (f ^ 2) S / 4 - Pc f S) ≤ 33 * I_f := by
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

/-! ### Part 2: Exact Block-Peeling Poisson-KL Identity, `E_Z ≤ 2 I_Z`, & Gate-5 Pythagorean Identity (`P4`) -/

private lemma sum_restr_eq {n : ℕ} (Z : Finset (Fin n)) (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, g (fun i => if i ∈ Z then z i else x i) =
      ∑ y : Fin n → Bool, (if ∀ i ∈ Z, y i = z i then (2 : ℝ) ^ Z.card else 0) * g y := by
  induction Z using Finset.induction generalizing g with
  | empty => simp
  | @insert j A hj ih =>
    have hupd_eq : ∀ x : Fin n → Bool,
        (fun i => if i ∈ insert j A then z i else x i) =
        Function.update (fun i => if i ∈ A then z i else x i) j (z j) := fun x => by
      ext i; by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [hupd_eq]
    rw [ih (fun y => g (Function.update y j (z j)))]
    have hsplit : ∑ y : Fin n → Bool,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j)) =
        ∑ y : Fin n → Bool with y j = z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g y +
        ∑ y : Fin n → Bool with y j ≠ z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin n → Bool => y j = z j)]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have hyj : y j = z j := (Finset.mem_filter.mp hy).2
      rw [show Function.update y j (z j) = y by ext i; by_cases hij : i = j <;> simp [hij, hyj]]
    have hbij : ∑ y : Fin n → Bool with y j ≠ z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g (Function.update y j (z j)) =
        ∑ y : Fin n → Bool with y j = z j,
          (if ∀ i ∈ A, y i = z i then (2 : ℝ) ^ A.card else 0) * g y := by
      refine Finset.sum_bij (fun y _ => fl y j) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        unfold fl; rw [Function.update_self]; cases hyj : y j <;> cases hzj : z j <;> simp_all
      · intro y₁ _ y₂ _ heq; have := congrArg (fun x => fl x j) heq; simpa [fl_fl] using this
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨fl y j, ?_, fl_fl y j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold fl; rw [Function.update_self]; cases hyj : y j <;> cases hzj : z j <;> simp_all
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hA : (∀ i ∈ A, fl y j i = z i) ↔ (∀ i ∈ A, y i = z i) :=
          forall₂_congr fun i hi => by simp [fl, ne_of_mem_of_not_mem hi hj]
        have hfu : Function.update y j (z j) = fl y j := by
          ext i; by_cases hij : i = j
          · subst hij; unfold fl; rw [Function.update_self, Function.update_self]
            cases hyj : y i <;> cases hzj : z i <;> simp_all
          · simp [fl, hij]
        simp only [hA, hfu]
    rw [hsplit, hbij, ← two_mul, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_insert_of_notMem hj, pow_succ']
    by_cases hyj : y j = z j
    · by_cases hA : ∀ i ∈ A, y i = z i
      · have hins : ∀ i ∈ insert j A, y i = z i := fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hiA
          · exact hyj
          · exact hA i hiA
        rw [if_pos hyj, if_pos hA, if_pos hins]; ring
      · have hins : ¬(∀ i ∈ insert j A, y i = z i) := fun h => hA fun i hi => h i (Finset.mem_insert_of_mem hi)
        rw [if_pos hyj, if_neg hA, if_neg hins]; ring
    · have hins : ¬(∀ i ∈ insert j A, y i = z i) := fun h => hyj (h j (Finset.mem_insert_self j A))
      rw [if_neg hyj, if_neg hins]; ring

private lemma fh_restr_eq {n : ℕ} (h : (Fin n → Bool) → ℝ) (Z : Finset (Fin n)) (z : Fin n → Bool)
    (T : Finset (Fin n)) :
    fh (fun x => h fun i => if i ∈ Z then z i else x i) T =
      if Disjoint T Z then ∑ R ∈ Z.powerset, fh h (R ∪ T) * chi R z else 0 := by
  by_cases hTZ : Disjoint T Z
  · rw [if_pos hTZ]
    have hchi_eq : ∀ x : Fin n → Bool, chi T x = chi T (fun i => if i ∈ Z then z i else x i) := fun x => by
      unfold chi; refine Finset.prod_congr rfl fun i hi => ?_
      have hiZ : i ∉ Z := Finset.disjoint_left.mp hTZ hi
      simp [hiZ]
    have hsum_pow : ∀ y : Fin n → Bool,
        ∑ R ∈ Z.powerset, chi R y * chi R z = if ∀ i ∈ Z, y i = z i then (2 : ℝ) ^ Z.card else 0 := by
      intro y
      have hterm : ∀ R ∈ Z.powerset, chi R y * chi R z =
          ∏ i ∈ Z, (if i ∈ R then sgn (y i) * sgn (z i) else 1) := fun R hR => by
        unfold chi; rw [← Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
        exact Finset.prod_congr (by ext i; simp [Finset.mem_powerset.mp hR]) fun _ _ => rfl
      rw [Finset.sum_congr rfl hterm, sum_powerset_prod_ite]
      by_cases hall : ∀ i ∈ Z, y i = z i
      · rw [if_pos hall]
        have h2 : ∀ i ∈ Z, sgn (y i) * sgn (z i) + 1 = 2 := fun i hi => by
          rw [hall i hi]; cases z i <;> norm_num [sgn]
        rw [Finset.prod_congr rfl h2, Finset.prod_const]
      · rw [if_neg hall]; push Not at hall
        obtain ⟨i, hiZ, hne⟩ := hall
        refine Finset.prod_eq_zero hiZ ?_
        cases hyi : y i <;> cases hzi : z i <;> simp_all [sgn]
    calc fh (fun x => h fun i => if i ∈ Z then z i else x i) T
        = (2 : ℝ)⁻¹ ^ n * ∑ x : Fin n → Bool, h (fun i => if i ∈ Z then z i else x i) *
            chi T (fun i => if i ∈ Z then z i else x i) := by
          unfold fh avg; congr 1; exact Finset.sum_congr rfl fun x _ => by rw [← hchi_eq x]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, (if ∀ i ∈ Z, y i = z i then (2 : ℝ) ^ Z.card else 0) * (h y * chi T y) := by
          congr 1; exact sum_restr_eq Z z (fun y => h y * chi T y)
      _ = (2 : ℝ)⁻¹ ^ n * ∑ y : Fin n → Bool, (∑ R ∈ Z.powerset, chi R y * chi R z) * (h y * chi T y) := by
          congr 1; refine Finset.sum_congr rfl fun y _ => by rw [hsum_pow y]
      _ = ∑ R ∈ Z.powerset, fh h (R ∪ T) * chi R z := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun R hR => ?_
          have hdisj : Disjoint R T := Disjoint.mono_left (Finset.mem_powerset.mp hR) hTZ.symm
          have hchi_u : ∀ y, chi (R ∪ T) y = chi R y * chi T y := fun y => by
            unfold chi; exact Finset.prod_union hdisj
          unfold fh avg; dsimp only
          rw [mul_right_comm, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by rw [hchi_u y]; ring
  · rw [if_neg hTZ]
    rw [Finset.not_disjoint_iff] at hTZ
    obtain ⟨i, hiT, hiZ⟩ := hTZ
    let r : (Fin n → Bool) → ℝ := fun x => h fun j => if j ∈ Z then z j else x j
    have hind : ∀ x, r (fl x i) = r x := fun x => by
      dsimp [r]; congr 1; ext j
      by_cases hj : j ∈ Z
      · simp [hj]
      · have hji : j ≠ i := (ne_of_mem_of_not_mem hiZ hj).symm
        simp [fl, hj, hji]
    have hneg : ∀ x, r (fl x i) * chi T (fl x i) = -(r x * chi T x) := fun x => by
      rw [hind x]; unfold chi fl
      rw [← Finset.mul_prod_erase T _ hiT, ← Finset.mul_prod_erase T _ hiT, Function.update_self]
      have hrest : ∏ j ∈ T.erase i, sgn (Function.update x i (!(x i)) j) = ∏ j ∈ T.erase i, sgn (x j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; cases x i <;> simp [sgn]
    have h1 : fh r T = -fh r T := by
      calc fh r T = avg (fun x => r (fl x i) * chi T (fl x i)) := (avg_flip i _).symm
        _ = avg (fun x => -(r x * chi T x)) := congrArg avg (funext hneg)
        _ = -fh r T := by simpa [fh] using avg_const_mul (-1) (fun x => r x * chi T x)
    linarith

private lemma fhc_restr_eq {n : ℕ} (f : (Fin n → Bool) → ℂ) (Z : Finset (Fin n)) (z : Fin n → Bool)
    (T : Finset (Fin n)) :
    fhc (fun x => f fun i => if i ∈ Z then z i else x i) T =
      if Disjoint T Z then ∑ R ∈ Z.powerset, fhc f (R ∪ T) * (chi R z : ℂ) else 0 := by
  apply Complex.ext
  · rw [fhc_re, fh_restr_eq (fun x => (f x).re) Z z T]
    by_cases hTZ : Disjoint T Z
    · rw [if_pos hTZ, if_pos hTZ, Complex.re_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, fhc_re]
    · rw [if_neg hTZ, if_neg hTZ]; simp
  · rw [fhc_im, fh_restr_eq (fun x => (f x).im) Z z T]
    by_cases hTZ : Disjoint T Z
    · rw [if_pos hTZ, if_pos hTZ, Complex.im_sum]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, fhc_im]
    · rw [if_neg hTZ, if_neg hTZ]; simp

/-- **Theorem 2a (`P4` Block-Peeling Poisson-KL Identity & `E_Z ≤ 2 I_Z`)**. -/
theorem thm2_block_peeling_p4 {n : ℕ} (f : (Fin n → Bool) → ℂ) (Z : Finset (Fin n)) :
    let I (g : (Fin n → Bool) → ℂ) := ∑ S : Finset (Fin n), (S.card : ℝ) * Pc g S
    let J (g : (Fin n → Bool) → ℂ) (i : Fin n) := ∑ S : Finset (Fin n) with i ∈ S, Pc g S
    let H (g : (Fin n → Bool) → ℂ) := ∑ S : Finset (Fin n), Real.negMulLog (Pc g S)
    let D (g : (Fin n → Bool) → ℂ) := I g - H g + ∑ i : Fin n, Real.negMulLog (J g i)
    let r (z x : Fin n → Bool) : ℂ := f fun i => if i ∈ Z then z i else x i
    D f = avg (D ∘ r) +
      (∑ i ∈ Zᶜ, (Real.negMulLog (avg (fun z => J (r z) i)) - avg (Real.negMulLog ∘ fun z => J (r z) i))) +
      avg (H ∘ r) - H f + ∑ i ∈ Z, (J f i + Real.negMulLog (J f i)) ∧
    ∑ T : Finset (Fin n), Real.negMulLog (∑ S : Finset (Fin n) with S \ Z = T, Pc f S) ≤
      avg (H ∘ r) + 2 * ∑ i ∈ Z, J f i := by
  intro I J H D r
  -- For fixed T with Disjoint T Z, Fourier coefficients of u_T(z) := fhc (r z) T
  have hu_fhc : ∀ T : Finset (Fin n), Disjoint T Z → ∀ R : Finset (Fin n),
      fhc (fun z => fhc (r z) T) R = if R ∈ Z.powerset then fhc f (R ∪ T) else 0 := by
    intro T hTZ R
    have hfun : (fun z => fhc (r z) T) = fun z => ∑ R' ∈ Z.powerset, fhc f (R' ∪ T) * (chi R' z : ℂ) := by
      ext z; dsimp [r]; rw [fhc_restr_eq, if_pos hTZ]
    rw [hfun]
    have hlin : fhc (fun z => ∑ R' ∈ Z.powerset, fhc f (R' ∪ T) * (chi R' z : ℂ)) R =
        ∑ R' ∈ Z.powerset, fhc f (R' ∪ T) * (((avg (fun z => chi R' z * chi R z) : ℝ) : ℂ)) := by
      change (2⁻¹ ^ n : ℂ) * ∑ z, (∑ R' ∈ Z.powerset, fhc f (R' ∪ T) * (chi R' z : ℂ)) *
          ∏ i ∈ R, (sgn (z i) : ℂ) =
        ∑ R' ∈ Z.powerset, fhc f (R' ∪ T) * (((avg (fun z => chi R' z * chi R z) : ℝ) : ℂ))
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R' _ => ?_
      unfold avg chi; rw [Complex.ofReal_mul, Complex.ofReal_sum]
      have hpow : (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hprod : (∏ i ∈ R, (sgn (z i) : ℂ)) = ((∏ i ∈ R, sgn (z i) : ℝ) : ℂ) := by push_cast; rfl
      rw [hprod]; push_cast; ring
    rw [hlin]
    simp_rw [avg_chi_mul_chi]
    by_cases hR : R ∈ Z.powerset
    · rw [if_pos hR]
      rw [Finset.sum_eq_single R]
      · simp
      · intro R' _ hne; simp [hne]
      · intro hnot; exact absurd hR hnot
    · rw [if_neg hR]
      refine Finset.sum_eq_zero fun R' hR' => ?_
      have hne : R' ≠ R := fun h => hR (h ▸ hR')
      simp [hne]
  have havg_Pc : ∀ T : Finset (Fin n),
      avg (fun z => Pc (r z) T) = ∑ S : Finset (Fin n) with S \ Z = T, Pc f S := by
    intro T
    by_cases hTZ : Disjoint T Z
    · have hpar := parseval_complex (fun z => fhc (r z) T)
      have hsum_pow : ∑ R : Finset (Fin n), Pc (fun z => fhc (r z) T) R =
          ∑ R ∈ Z.powerset, Pc f (R ∪ T) := by
        have hterm : ∀ R, Pc (fun z => fhc (r z) T) R = if R ∈ Z.powerset then Pc f (R ∪ T) else 0 := fun R => by
          unfold Pc; rw [hu_fhc T hTZ R]; split_ifs <;> simp
        simp_rw [hterm, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext R; simp) fun _ _ => rfl
      have hbij : ∑ R ∈ Z.powerset, Pc f (R ∪ T) = ∑ S : Finset (Fin n) with S \ Z = T, Pc f S := by
        refine Finset.sum_bij (fun R _ => R ∪ T) ?_ ?_ ?_ ?_
        · intro R hR
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hRZ : R ⊆ Z := Finset.mem_powerset.mp hR
          ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hiR | hiT, hiZ⟩
            · exact absurd (hRZ hiR) hiZ
            · exact hiT
          · intro hiT; exact ⟨Or.inr hiT, Finset.disjoint_left.mp hTZ hiT⟩
        · intro R₁ hR₁ R₂ hR₂ heq
          have h1 : R₁ ⊆ Z := Finset.mem_powerset.mp hR₁
          have h2 : R₂ ⊆ Z := Finset.mem_powerset.mp hR₂
          ext i; constructor <;> intro hi
          · have hiU : i ∈ R₂ ∪ T := heq ▸ Finset.mem_union_left T hi
            rcases Finset.mem_union.mp hiU with hi2 | hiT
            · exact hi2
            · exact absurd (h1 hi) (Finset.disjoint_left.mp hTZ hiT)
          · have hiU : i ∈ R₁ ∪ T := heq.symm ▸ Finset.mem_union_left T hi
            rcases Finset.mem_union.mp hiU with hi1 | hiT
            · exact hi1
            · exact absurd (h2 hi) (Finset.disjoint_left.mp hTZ hiT)
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          refine ⟨S ∩ Z, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
          rw [← hS]; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hiZ : i ∈ Z <;> simp [hiZ]
        · intro _ _; rfl
      change avg (fun z => ‖fhc (r z) T‖ ^ 2) = _
      rw [← hpar, hsum_pow, hbij]
    · have h0 : ∀ z, Pc (r z) T = 0 := fun z => by
        unfold Pc; dsimp [r]; rw [fhc_restr_eq, if_neg hTZ]; simp
      have hempty : (Finset.univ.filter fun S : Finset (Fin n) => S \ Z = T) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; apply hTZ; rw [← h]; exact Finset.sdiff_disjoint
      simp_rw [h0]; rw [avg_const, hempty, Finset.sum_empty]
  -- Check J (r z) i for i ∈ Z and avg (J (r ·) i) for i ∉ Z
  have hJ_memZ : ∀ z, ∀ i ∈ Z, J (r z) i = 0 := fun z i hiZ => by
    dsimp [J]; refine Finset.sum_eq_zero fun T hT => ?_
    have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
    have hnd : ¬Disjoint T Z := Finset.not_disjoint_iff.mpr ⟨i, hiT, hiZ⟩
    unfold Pc; dsimp [r]; rw [fhc_restr_eq, if_neg hnd]; simp
  have havg_J_notZ : ∀ i ∈ Zᶜ, avg (fun z => J (r z) i) = J f i := fun i hiZc => by
    have hiZ : i ∉ Z := Finset.mem_compl.mp hiZc
    dsimp [J]; rw [avg_sum]; simp_rw [havg_Pc]
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨T, hiT, hST⟩; rw [← hST] at hiT; exact (Finset.mem_sdiff.mp hiT).1
      · intro hiS; exact ⟨S \ Z, Finset.mem_sdiff.mpr ⟨hiS, hiZ⟩, rfl⟩
    · intro T₁ _ T₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S hS1 hS2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
      exact hne (hS1.symm.trans hS2)
  -- Helper: I g = ∑ i, J g i
  have hI_eq_sum_J : ∀ g : (Fin n → Bool) → ℂ, I g = ∑ i : Fin n, J g i := fun g => by
    dsimp [I, J]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 1; simp
  -- Part 1: Exact Block-Peeling Poisson-KL identity
  have hid : D f = avg (D ∘ r) +
      (∑ i ∈ Zᶜ, (Real.negMulLog (avg (fun z => J (r z) i)) - avg (Real.negMulLog ∘ fun z => J (r z) i))) +
      avg (H ∘ r) - H f + ∑ i ∈ Z, (J f i + Real.negMulLog (J f i)) := by
    have hD_avg : avg (D ∘ r) = avg (I ∘ r) - avg (H ∘ r) + ∑ i : Fin n, avg (fun z => Real.negMulLog (J (r z) i)) := by
      calc avg (D ∘ r)
          = avg (fun z => (I (r z) - H (r z)) + ∑ i : Fin n, Real.negMulLog (J (r z) i)) := rfl
        _ = avg (fun z => I (r z) - H (r z)) + avg (fun z => ∑ i : Fin n, Real.negMulLog (J (r z) i)) := avg_add _ _
        _ = avg (I ∘ r) - avg (H ∘ r) + ∑ i : Fin n, avg (fun z => Real.negMulLog (J (r z) i)) := by
            rw [avg_sub (fun z => I (r z)) (fun z => H (r z)),
              avg_sum Finset.univ (fun i z => Real.negMulLog (J (r z) i))]; rfl
    have hI_avg : avg (I ∘ r) = ∑ i ∈ Zᶜ, J f i := by
      have hfun : (I ∘ r) = fun z => ∑ i : Fin n, J (r z) i := funext fun z => hI_eq_sum_J (r z)
      rw [hfun, avg_sum, ← Finset.sum_compl_add_sum Z]
      have hZ0 : ∑ i ∈ Z, avg (fun z => J (r z) i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : (fun z => J (r z) i) = fun _ => 0 := funext fun z => hJ_memZ z i hi
          rw [this, avg_const]
      rw [hZ0, add_zero]
      exact Finset.sum_congr rfl fun i hi => havg_J_notZ i hi
    have hL_avg : ∑ i : Fin n, avg (fun z => Real.negMulLog (J (r z) i)) =
        ∑ i ∈ Zᶜ, avg (Real.negMulLog ∘ fun z => J (r z) i) := by
      rw [← Finset.sum_compl_add_sum Z]
      have hZ0 : ∑ i ∈ Z, avg (fun z => Real.negMulLog (J (r z) i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : (fun z => Real.negMulLog (J (r z) i)) = fun _ => 0 := funext fun z => by
            rw [hJ_memZ z i hi]; simp
          rw [this, avg_const]
      rw [hZ0, add_zero]; rfl
    have hQ_sum : ∑ i ∈ Zᶜ, (Real.negMulLog (avg (fun z => J (r z) i)) - avg (Real.negMulLog ∘ fun z => J (r z) i)) =
        (∑ i ∈ Zᶜ, Real.negMulLog (J f i)) - ∑ i ∈ Zᶜ, avg (Real.negMulLog ∘ fun z => J (r z) i) := by
      rw [Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i hi => by rw [havg_J_notZ i hi]
    have hI_split : I f = (∑ i ∈ Zᶜ, J f i) + ∑ i ∈ Z, J f i := by
      rw [hI_eq_sum_J f, Finset.sum_compl_add_sum]
    have hL_split : ∑ i : Fin n, Real.negMulLog (J f i) =
        (∑ i ∈ Zᶜ, Real.negMulLog (J f i)) + ∑ i ∈ Z, Real.negMulLog (J f i) :=
      (Finset.sum_compl_add_sum Z _).symm
    rw [hD_avg, hI_avg, hL_avg, hQ_sum, Finset.sum_add_distrib]
    dsimp [D]; rw [hI_split, hL_split]; ring
  -- Part 2: E_Z ≤ 2 I_Z via complex Gross LSI
  have hineq : ∑ T : Finset (Fin n), Real.negMulLog (∑ S : Finset (Fin n) with S \ Z = T, Pc f S) ≤
      avg (H ∘ r) + 2 * ∑ i ∈ Z, J f i := by
    have hT_le : ∀ T : Finset (Fin n),
        Real.negMulLog (∑ S : Finset (Fin n) with S \ Z = T, Pc f S) ≤
          avg (fun z => Real.negMulLog (Pc (r z) T)) +
            2 * ∑ S : Finset (Fin n) with S \ Z = T, ((S ∩ Z).card : ℝ) * Pc f S := by
      intro T
      by_cases hTZ : Disjoint T Z
      · have hlsi := gross_lsi_complex (fun z => fhc (r z) T)
        have hdir : ∑ i : Fin n, avg (fun z => ‖lc (fun w => fhc (r w) T) i z‖ ^ 2) =
            ∑ S : Finset (Fin n) with S \ Z = T, ((S ∩ Z).card : ℝ) * Pc f S := by
          rw [sum_avg_norm_lc_sq]
          have hterm : ∀ R : Finset (Fin n),
              (R.card : ℝ) * Pc (fun z => fhc (r z) T) R =
                if R ∈ Z.powerset then (R.card : ℝ) * Pc f (R ∪ T) else 0 := fun R => by
            unfold Pc; rw [hu_fhc T hTZ R]; split_ifs <;> simp
          simp_rw [hterm, ← Finset.sum_filter]
          rw [show (Finset.univ.filter fun R : Finset (Fin n) => R ∈ Z.powerset) = Z.powerset by ext R; simp]
          refine Finset.sum_bij (fun R _ => R ∪ T) ?_ ?_ ?_ ?_
          · intro R hR
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hRZ : R ⊆ Z := Finset.mem_powerset.mp hR
            ext i; simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hiR | hiT, hiZ⟩
              · exact absurd (hRZ hiR) hiZ
              · exact hiT
            · intro hiT; exact ⟨Or.inr hiT, Finset.disjoint_left.mp hTZ hiT⟩
          · intro R₁ hR₁ R₂ hR₂ heq
            have h1 : R₁ ⊆ Z := Finset.mem_powerset.mp hR₁
            have h2 : R₂ ⊆ Z := Finset.mem_powerset.mp hR₂
            ext i; constructor <;> intro hi
            · have hiU : i ∈ R₂ ∪ T := heq ▸ Finset.mem_union_left T hi
              rcases Finset.mem_union.mp hiU with hi2 | hiT
              · exact hi2
              · exact absurd (h1 hi) (Finset.disjoint_left.mp hTZ hiT)
            · have hiU : i ∈ R₁ ∪ T := heq.symm ▸ Finset.mem_union_left T hi
              rcases Finset.mem_union.mp hiU with hi1 | hiT
              · exact hi1
              · exact absurd (h2 hi) (Finset.disjoint_left.mp hTZ hiT)
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
            refine ⟨S ∩ Z, Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
            rw [← hS]; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases hiZ : i ∈ Z <;> simp [hiZ]
          · intro R hR
            have hRZ : R ⊆ Z := Finset.mem_powerset.mp hR
            have hinter : (R ∪ T) ∩ Z = R := by
              ext i; simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hiR | hiT, hiZ⟩
                · exact hiR
                · exact absurd hiZ (Finset.disjoint_left.mp hTZ hiT)
              · intro hiR; exact ⟨Or.inl hiR, hRZ hiR⟩
            rw [hinter]
        change Real.negMulLog (avg (fun z => Pc (r z) T)) ≤
          avg (fun z => Real.negMulLog (Pc (r z) T)) +
            2 * ∑ i : Fin n, avg (fun z => ‖lc (fun w => fhc (r w) T) i z‖ ^ 2) at hlsi
        rw [havg_Pc T, hdir] at hlsi; exact hlsi
      · have hempty : (Finset.univ.filter fun S : Finset (Fin n) => S \ Z = T) = ∅ := by
          ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro h; apply hTZ; rw [← h]; exact Finset.sdiff_disjoint
        have h0 : ∀ z, Pc (r z) T = 0 := fun z => by
          unfold Pc; dsimp [r]; rw [fhc_restr_eq, if_neg hTZ]; simp
        rw [hempty, Finset.sum_empty, Finset.sum_empty]; simp [h0, avg_const]
    have hsum := Finset.sum_le_sum fun T (_ : T ∈ Finset.univ) => hT_le T
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← avg_sum] at hsum
    have hZ_sum : ∑ T : Finset (Fin n), ∑ S : Finset (Fin n) with S \ Z = T, ((S ∩ Z).card : ℝ) * Pc f S =
        ∑ i ∈ Z, J f i := by
      have hpart : ∑ T : Finset (Fin n), ∑ S : Finset (Fin n) with S \ Z = T, ((S ∩ Z).card : ℝ) * Pc f S =
          ∑ S : Finset (Fin n), ((S ∩ Z).card : ℝ) * Pc f S := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext S; simp
        · intro T₁ _ T₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro S hS1 hS2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS1 hS2
          exact hne (hS1.symm.trans hS2)
      rw [hpart]; dsimp [J]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Z.filter fun i => i ∈ S) = S ∩ Z := by ext i; simp [and_comm]
      rw [hfilt]
    rw [hZ_sum] at hsum; exact hsum
  exact ⟨hid, hineq⟩

/-- **Theorem 2b (`P4` Exact Gate-5 Pythagorean Identity)**. -/
theorem thm2_gate5_pythag {n : ℕ} (f : (Fin n → Bool) → ℂ) (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    let p := Pc f
    let I := ∑ S : Finset (Fin n), (S.card : ℝ) * p S
    let j (i : Fin n) := ∑ S : Finset (Fin n) with i ∈ S, p S
    let q (k : ℕ) (S : Finset (Fin n)) := (∑ R : Finset (Fin n) with R.card = k, p R) * (k !) * ∏ t ∈ S, v t
    let e (T : Finset (Fin n)) := ∑ i ∈ Tᶜ, p (insert i T)
    (∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log (p S / q S.card S)) =
      (∑ i : Fin n, j i * Real.log (j i / I / v i)) +
      (∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (p S / j i / (e (S.erase i) / I))) +
      ∑ T : Finset (Fin n), e T * Real.log (e T / q (T.card + 1) T) := by
  intro p I j q e
  -- Rewrite LHS as ∑ S, ∑ i ∈ S, ...
  have hLHS : ∑ S : Finset (Fin n), (S.card : ℝ) * p S * Real.log (p S / q S.card S) =
      ∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (p S / q S.card S) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Rewrite Term 1 as ∑ S, ∑ i ∈ S, p S * log (j i / I / v i)
  have hT1 : ∑ i : Fin n, j i * Real.log (j i / I / v i) =
      ∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (j i / I / v i) := by
    have h1 : ∑ i : Fin n, j i * Real.log (j i / I / v i) =
        ∑ i : Fin n, ∑ S : Finset (Fin n), if i ∈ S then p S * Real.log (j i / I / v i) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [j]; rw [Finset.sum_mul, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  -- Rewrite Term 3 as ∑ S, ∑ i ∈ S, p S * log (e (S.erase i) / q S.card (S.erase i))
  have hT3 : ∑ T : Finset (Fin n), e T * Real.log (e T / q (T.card + 1) T) =
      ∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (e (S.erase i) / q S.card (S.erase i)) := by
    have h1 : ∑ T : Finset (Fin n), e T * Real.log (e T / q (T.card + 1) T) =
        ∑ p' ∈ (Finset.univ.sigma fun T : Finset (Fin n) => Tᶜ),
          p (insert p'.2 p'.1) * Real.log (e p'.1 / q (p'.1.card + 1) p'.1) := by
      rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun T _ => ?_
      dsimp [e]; rw [Finset.sum_mul]
    have h2 : ∑ S : Finset (Fin n), ∑ i ∈ S, p S * Real.log (e (S.erase i) / q S.card (S.erase i)) =
        ∑ p' ∈ (Finset.univ.sigma fun S : Finset (Fin n) => S),
          p p'.1 * Real.log (e (p'.1.erase p'.2) / q p'.1.card (p'.1.erase p'.2)) := by
      rw [Finset.sum_sigma]
    rw [h1, h2]
    refine Finset.sum_bij (fun (p' : Σ _ : Finset (Fin n), Fin n) _ => ⟨insert p'.2 p'.1, p'.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨T, i⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at h ⊢
      exact Finset.mem_insert_self i T
    · intro ⟨T₁, i₁⟩ h₁ ⟨T₂, i₂⟩ h₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at h₁ h₂
      injection heq with hS hi; subst hi
      have hT : T₁ = T₂ := by
        have := congrArg (fun S => S.erase i₁) hS
        simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using this
      subst hT; rfl
    · intro ⟨S, i⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at h
      refine ⟨⟨S.erase i, i⟩, by simp, ?_⟩
      simp [Finset.insert_erase h]
    · intro ⟨T, i⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_compl, true_and] at h
      rw [Finset.erase_insert h, Finset.card_insert_of_notMem h]
  rw [hLHS, hT1, hT3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hp_nn : 0 ≤ p S := sq_nonneg _
  rcases hp_nn.eq_or_lt with hp0 | hp_pos
  · rw [← hp0]; simp
  · have hj_pos : 0 < j i := lt_of_lt_of_le hp_pos
      (Finset.single_le_sum (f := p) (fun R _ => sq_nonneg _) (by simp [hi]))
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hi⟩
    have hI_pos : 0 < I := lt_of_lt_of_le (mul_pos (by positivity : (0 : ℝ) < (S.card : ℝ)) hp_pos)
      (Finset.single_le_sum (f := fun R : Finset (Fin n) => (R.card : ℝ) * p R)
        (fun R _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (Finset.mem_univ S))
    have he_pos : 0 < e (S.erase i) := by
      have hmem : i ∈ (S.erase i)ᶜ := by simp
      have hle := Finset.single_le_sum (f := fun k => p (insert k (S.erase i)))
        (fun k _ => sq_nonneg _) hmem
      rw [Finset.insert_erase hi] at hle; exact lt_of_lt_of_le hp_pos hle
    have hdeg_pos : 0 < ∑ R : Finset (Fin n) with R.card = S.card, p R :=
      lt_of_lt_of_le hp_pos (Finset.single_le_sum (f := p) (fun R _ => sq_nonneg _) (by simp))
    have hfac_pos : (0 : ℝ) < ((S.card !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hprod_e_pos : 0 < ∏ t ∈ S.erase i, v t := Finset.prod_pos fun t _ => hv t
    have hq_e_pos : 0 < q S.card (S.erase i) := mul_pos (mul_pos hdeg_pos hfac_pos) hprod_e_pos
    have hq_rel : q S.card S = v i * q S.card (S.erase i) := by
      dsimp [q]; rw [← Finset.mul_prod_erase S v hi]; ring
    have hv_pos : 0 < v i := hv i
    have hA_pos : 0 < j i / I / v i := div_pos (div_pos hj_pos hI_pos) hv_pos
    have hB_pos : 0 < p S / j i / (e (S.erase i) / I) := div_pos (div_pos hp_pos hj_pos) (div_pos he_pos hI_pos)
    have hC_pos : 0 < e (S.erase i) / q S.card (S.erase i) := div_pos he_pos hq_e_pos
    have hprod_arg : (j i / I / v i) * (p S / j i / (e (S.erase i) / I)) * (e (S.erase i) / q S.card (S.erase i)) =
        p S / q S.card S := by
      rw [hq_rel]; field_simp [hj_pos.ne', hI_pos.ne', hv_pos.ne', he_pos.ne', hq_e_pos.ne']
    have hlog_eq : Real.log (p S / q S.card S) =
        Real.log (j i / I / v i) + Real.log (p S / j i / (e (S.erase i) / I)) +
          Real.log (e (S.erase i) / q S.card (S.erase i)) := by
      rw [← hprod_arg, Real.log_mul (mul_pos hA_pos hB_pos).ne' hC_pos.ne',
        Real.log_mul hA_pos.ne' hB_pos.ne']
    rw [hlog_eq]; ring

/-! ### Part 3: Lens-8 Unit-Trace SDP Master Dual, `2n` Commutator Floor, Fano Impossibility, & Kronecker Closure -/

/-- **Theorem 3a (`L8-7`)**: Unit-Trace Subspace-SDP master dual. -/
theorem thm3_l8_7 {n : ℕ} (Z : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (s : Finset (Fin n) → ℝ) (X : Finset (Fin n) → Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ)
    (m : Finset (Fin n) → ℝ)
    (hΦ : X ⊥ = vecMulVec s s ∧
      (∀ U, let Y := X U; Y.PosSemidef ∧ trace Y = 1 ∧ (U ≠ ⊥ → Y *ᵥ s = 0) ∧
        ∀ S T, s S * Y S T = s (S ∆ U) * Y (S ∆ U) T) ∧
      1 = ∑ U, X U)
    (hm : ∀ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), ∀ v : Finset (Fin n) → ℝ,
      s ⬝ᵥ v = 0 → (∀ S, s S * v S = s (S ∆ U) * v (S ∆ U)) → v ⬝ᵥ v = 1 →
      ∑ S, ∑ T, v S * Z S T * v T ≤ m U) :
    trace (Z * (1 - X ⊥)) ≤ ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), m U := by
  have h1m : 1 - X ⊥ = ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), X U := by
    have hsum : (1 : Matrix (Finset (Fin n)) (Finset (Fin n)) ℝ) =
        X ∅ + ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)), X U := by
      rw [hΦ.2.2, Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    change 1 - X ∅ = _; rw [hsum]; abel
  rw [h1m, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  have hUne : U ≠ ⊥ := (Finset.mem_erase.mp hU).1
  obtain ⟨hYpsd, hYtr, hYs, hYsym⟩ := hΦ.2.1 U
  set Y := X U
  have hYherm : Y.IsHermitian := hYpsd.1
  -- Spectral decomposition of real symmetric PSD matrix Y
  let v : Finset (Fin n) → Finset (Fin n) → ℝ := fun k => ⇑(hYherm.eigenvectorBasis k)
  let lam : Finset (Fin n) → ℝ := hYherm.eigenvalues
  have hY_entry : ∀ S T, Y S T = ∑ k, lam k * v k S * v k T := by
    intro S T
    have hspec := hYherm.spectral_theorem
    have hST := congrFun (congrFun hspec S) T
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Matrix.star_apply, star_trivial,
      Matrix.IsHermitian.eigenvectorUnitary_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hST
    rw [hST]; refine Finset.sum_congr rfl fun k _ => by dsimp [v, lam]; ring
  have htr_ZY : trace (Z * Y) = ∑ k, lam k * ∑ S, ∑ T, v k S * Z S T * v k T := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hY_entry]
    calc ∑ S, ∑ T, Z S T * ∑ k, lam k * v k T * v k S
        = ∑ S, ∑ T, ∑ k, lam k * (v k S * Z S T * v k T) := by
          refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ S, ∑ k, ∑ T, lam k * (v k S * Z S T * v k T) :=
          Finset.sum_congr rfl fun S _ => Finset.sum_comm
      _ = ∑ k, ∑ S, ∑ T, lam k * (v k S * Z S T * v k T) := Finset.sum_comm
      _ = ∑ k, lam k * ∑ S, ∑ T, v k S * Z S T * v k T := by
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
  have hlam_sum : ∑ k, lam k = 1 := by
    have htr := hYherm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    dsimp [lam]; linarith
  rw [htr_ZY]
  calc ∑ k, lam k * ∑ S, ∑ T, v k S * Z S T * v k T
      ≤ ∑ k, lam k * m U := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hlam_nn : 0 ≤ lam k := hYpsd.eigenvalues_nonneg k
        rcases hlam_nn.eq_or_lt with hlam0 | hlam_pos
        · rw [← hlam0]; simp
        · refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le
          have heig : Y *ᵥ v k = lam k • v k := hYherm.mulVec_eigenvectorBasis k
          have hnorm : v k ⬝ᵥ v k = 1 := by
            have h1 := hYherm.eigenvectorBasis.orthonormal.1 k
            have h2 := EuclideanSpace.inner_eq_star_dotProduct (hYherm.eigenvectorBasis k) (hYherm.eigenvectorBasis k)
            rw [real_inner_self_eq_norm_sq, h1, one_pow] at h2
            simpa [v, star_trivial] using h2.symm
          have horth : s ⬝ᵥ v k = 0 := by
            have hmul : lam k * (s ⬝ᵥ v k) = 0 := by
              calc lam k * (s ⬝ᵥ v k)
                  = s ⬝ᵥ (lam k • v k) := by rw [dotProduct_smul, smul_eq_mul]
                _ = s ⬝ᵥ (Y *ᵥ v k) := by rw [← heig]
                _ = (Yᵀ *ᵥ s) ⬝ᵥ v k := by rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
                _ = (Y *ᵥ s) ⬝ᵥ v k := by
                    have hT : Yᵀ = Y := by
                      ext S T; simpa [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun hYherm S) T
                    rw [hT]
                _ = 0 := by rw [hYs hUne, zero_dotProduct]
            exact (mul_eq_zero.mp hmul).resolve_left hlam_pos.ne'
          have hsym_v : ∀ S, s S * v k S = s (S ∆ U) * v k (S ∆ U) := fun S => by
            have hmul : lam k * (s S * v k S) = lam k * (s (S ∆ U) * v k (S ∆ U)) := by
              have hS := congrFun heig S
              have hSU := congrFun heig (S ∆ U)
              simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hS hSU
              calc lam k * (s S * v k S)
                  = s S * (lam k * v k S) := by ring
                _ = s S * ∑ T, Y S T * v k T := by rw [← hS]
                _ = ∑ T, s S * Y S T * v k T := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
                _ = ∑ T, s (S ∆ U) * Y (S ∆ U) T * v k T := Finset.sum_congr rfl fun T _ => by rw [hYsym S T]
                _ = s (S ∆ U) * ∑ T, Y (S ∆ U) T * v k T := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
                _ = s (S ∆ U) * (lam k * v k (S ∆ U)) := by rw [hSU]
                _ = lam k * (s (S ∆ U) * v k (S ∆ U)) := by ring
            exact mul_left_cancel₀ hlam_pos.ne' hmul
          exact hm U hU (v k) horth hsym_v hnorm
    _ = (∑ k, lam k) * m U := (Finset.sum_mul _ _ _).symm
    _ = m U := by rw [hlam_sum, one_mul]

/-- **Theorem 3b (`L8-10(2)`)**: Universal `2n` signed-permutation Pigeonhole commutator floor. -/
theorem thm3_l8_10_comm {n : ℕ} (_hn : 2 ≤ n) (ρ : Perm (Finset (Fin n)))
    (σ : Finset (Fin n) → ℝ) (G : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hρ0 : ρ ∅ = ∅) (hρeven : ∀ x, ¬(#(x ∩ ρ x) % 2 = 1))
    (hG : ∀ x U, #(x ∩ U) % 2 = 1 → G x U = 0) :
    (2 * n : ℝ) ≤ ∑ x ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      ∑ y ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        (G x (ρ y) * σ y + G y (ρ x) * σ x - if #(x ∆ y) = 1 then 1 else 0) ^ 2 := by
  let N : Finset (Finset (Fin n)) := Finset.univ.erase ∅
  -- For each i : Fin n, pigeonhole finds x_i ≠ y_i in N with i ∈ ρ x_i, i ∈ ρ y_i, and x_i ∆ y_i = {i}
  have hex : ∀ i : Fin n, ∃ x ∈ N, ∃ y ∈ N, x ∆ y = {i} ∧ i ∈ ρ x ∧ i ∈ ρ y := by
    intro i
    let A : Finset (Finset (Fin n)) := N.filter fun x => i ∈ ρ x
    let B : Finset (Finset (Fin n)) := N.filter fun T => i ∉ T
    -- Card of {U | i ∈ U} is 2^(n-1), and since ρ ∅ = ∅, #A = #{U | i ∈ U}
    have hcard_mem : (Finset.univ.filter fun U : Finset (Fin n) => i ∈ U).card =
        (Finset.univ.filter fun U : Finset (Fin n) => i ∉ U).card := by
      refine Finset.card_bij (fun U _ => U.erase i) ?_ ?_ ?_
      · intro U _; simp
      · intro U₁ h₁ U₂ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have := congrArg (insert i) heq
        simpa [Finset.insert_erase h₁, Finset.insert_erase h₂] using this
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact ⟨insert i T, by simp, Finset.erase_insert hT⟩
    have hcard_A : A.card = (Finset.univ.filter fun U : Finset (Fin n) => i ∈ U).card := by
      refine Finset.card_bij (fun x _ => ρ x) ?_ ?_ ?_
      · intro x hx; simp only [A, Finset.mem_filter] at hx; simp [hx.2]
      · intro x₁ _ x₂ _ heq; exact ρ.injective heq
      · intro U hU
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
        refine ⟨ρ.symm U, ?_, ρ.apply_symm_apply U⟩
        simp only [A, N, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          ρ.apply_symm_apply]
        refine ⟨?_, hU⟩
        intro h0; have : U = ∅ := by rw [← ρ.apply_symm_apply U, h0, hρ0]
        subst this; simp at hU
    have hcard_B_lt : B.card < A.card := by
      rw [hcard_A, hcard_mem]
      have hB_eq : B = (Finset.univ.filter fun T : Finset (Fin n) => i ∉ T).erase ∅ := by
        ext T; simp only [B, N, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
      rw [hB_eq]; exact Finset.card_erase_lt_of_mem (by simp)
    -- Map x ↦ x.erase i sends A into B (since {i} ∉ A!)
    have hmaps : ∀ x ∈ A, x.erase i ∈ B := fun x hx => by
      simp only [A, N, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      simp only [B, N, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨?_, fun h => h.1 rfl⟩
      intro he0
      have hx_eq : x = {i} := by
        ext j; constructor
        · intro hj
          by_cases hji : j = i
          · simp [hji]
          · have : j ∈ x.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
            rw [he0] at this; simp at this
        · intro hj; rw [Finset.mem_singleton.mp hj]
          by_contra hi_not
          have : x.erase i = x := Finset.erase_eq_of_notMem hi_not
          rw [this] at he0; exact hx.1 he0
      have hinter : x ∩ ρ x = {i} := by
        rw [hx_eq]; ext j; simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, hx_eq ▸ hx.2⟩
      exact hρeven x (by rw [hinter]; simp)
    obtain ⟨x, hxA, y, hyA, hxy_ne, herase_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_B_lt hmaps
    have hsd : x ∆ y = {i} := by
      have hmem_iff : ∀ j, j ≠ i → (j ∈ x ↔ j ∈ y) := fun j hji => by
        have := Finset.ext_iff.mp herase_eq j
        simpa [Finset.mem_erase, hji] using this
      have hi_xor : (i ∈ x ∧ i ∉ y) ∨ (i ∉ x ∧ i ∈ y) := by
        by_contra hnot
        have hiff : i ∈ x ↔ i ∈ y := by tauto
        apply hxy_ne; ext j
        by_cases hji : j = i
        · subst hji; exact hiff
        · exact hmem_iff j hji
      ext j; simp only [Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji; simp only [iff_true]; tauto
      · simp [hji, hmem_iff j hji]
    simp only [A, Finset.mem_filter] at hxA hyA
    exact ⟨x, hxA.1, y, hyA.1, hsd, hxA.2, hyA.2⟩
  choose xw hxN yw hyN hsd hρx hρy using hex
  -- On each pair (xw i, yw i) and (yw i, xw i), the commutator vanishes and the target is 1!
  have hodd_xy : ∀ i : Fin n, #(xw i ∩ ρ (yw i)) % 2 = 1 ∧ #(yw i ∩ ρ (xw i)) % 2 = 1 := fun i => by
    have hparity : ∀ (U : Finset (Fin n)), i ∈ U → (#(xw i ∩ U) + #(yw i ∩ U)) % 2 = 1 := fun U hiU => by
      have hsd_inter : (xw i ∩ U) ∆ (yw i ∩ U) = {i} := by
        ext j; simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_singleton]
        have hj := Finset.ext_iff.mp (hsd i) j
        simp only [Finset.mem_symmDiff, Finset.mem_singleton] at hj
        by_cases hji : j = i
        · subst hji; simp only [hiU, and_true, iff_true]; exact hj.mpr rfl
        · simp only [hji, iff_false]; intro h; apply hji
          have : (j ∈ xw i ∧ j ∉ yw i) ∨ (j ∈ yw i ∧ j ∉ xw i) := by tauto
          exact hj.mp this
      have hcard_sd : ((xw i ∩ U) ∆ (yw i ∩ U)).card = 1 := by rw [hsd_inter]; simp
      have hsum_card : (xw i ∩ U).card + (yw i ∩ U).card =
          ((xw i ∩ U) ∆ (yw i ∩ U)).card + 2 * ((xw i ∩ U) ∩ (yw i ∩ U)).card := by
        have h1 := Finset.card_sdiff_add_card_inter (xw i ∩ U) (yw i ∩ U)
        have h2 := Finset.card_sdiff_add_card_inter (yw i ∩ U) (xw i ∩ U)
        have h3 : ((xw i ∩ U) ∆ (yw i ∩ U)).card =
            ((xw i ∩ U) \ (yw i ∩ U)).card + ((yw i ∩ U) \ (xw i ∩ U)).card := by
          rw [show (xw i ∩ U) ∆ (yw i ∩ U) = ((xw i ∩ U) \ (yw i ∩ U)) ∪ ((yw i ∩ U) \ (xw i ∩ U)) by
            ext j; simp [Finset.mem_symmDiff]]
          exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j h1 h2 =>
            (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
        rw [Finset.inter_comm (yw i ∩ U) (xw i ∩ U)] at h2
        omega
      omega
    have h1 := hparity (ρ (yw i)) (hρy i)
    have h2 := hparity (ρ (xw i)) (hρx i)
    have he1 := hρeven (yw i); have he2 := hρeven (xw i)
    omega
  -- Collect the 2n distinct pairs {(xw i, yw i), (yw i, xw i)} inside N ×ˢ N
  let P1 : Finset (Finset (Fin n) × Finset (Fin n)) := Finset.univ.image fun i => (xw i, yw i)
  let P2 : Finset (Finset (Fin n) × Finset (Fin n)) := Finset.univ.image fun i => (yw i, xw i)
  have hsub1 : P1 ⊆ N ×ˢ N := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_product.mpr ⟨hxN i, hyN i⟩
  have hsub2 : P2 ⊆ N ×ˢ N := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Finset.mem_product.mpr ⟨hyN i, hxN i⟩
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, _, heq⟩
    have hx_eq : yw j = xw i := congrArg Prod.fst heq
    have hy_eq : xw j = yw i := congrArg Prod.snd heq
    have hsd_eq : ({i} : Finset (Fin n)) = {j} := by
      rw [← hsd i, ← hsd j, hx_eq, hy_eq, symmDiff_comm]
    have hij : i = j := Finset.singleton_injective hsd_eq
    subst hij
    have hself : xw i = yw i := hx_eq.symm
    have h0 : xw i ∆ yw i = ∅ := by rw [hself, symmDiff_self]; rfl
    rw [hsd i] at h0; exact Finset.singleton_ne_empty i h0
  have hinj1 : Function.Injective (fun i : Fin n => (xw i, yw i)) := fun i j heq => by
    have h1 : xw i = xw j := congrArg Prod.fst heq
    have h2 : yw i = yw j := congrArg Prod.snd heq
    have hsd_eq : ({i} : Finset (Fin n)) = {j} := by rw [← hsd i, ← hsd j, h1, h2]
    exact Finset.singleton_injective hsd_eq
  have hinj2 : Function.Injective (fun i : Fin n => (yw i, xw i)) := fun i j heq => by
    have h1 : yw i = yw j := congrArg Prod.fst heq
    have h2 : xw i = xw j := congrArg Prod.snd heq
    have hsd_eq : ({i} : Finset (Fin n)) = {j} := by rw [← hsd i, ← hsd j, h1, h2]
    exact Finset.singleton_injective hsd_eq
  let F : Finset (Fin n) × Finset (Fin n) → ℝ := fun p =>
    (G p.1 (ρ p.2) * σ p.2 + G p.2 (ρ p.1) * σ p.1 - if #(p.1 ∆ p.2) = 1 then 1 else 0) ^ 2
  have hF1 : ∀ p ∈ P1, F p = 1 := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    dsimp [F]; rw [hG _ _ (hodd_xy i).1, hG _ _ (hodd_xy i).2, hsd i]; norm_num
  have hF2 : ∀ p ∈ P2, F p = 1 := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    dsimp [F]; rw [hG _ _ (hodd_xy i).2, hG _ _ (hodd_xy i).1, symmDiff_comm, hsd i]; norm_num
  have hcard1 : P1.card = n := by
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_univ, Fintype.card_fin]
  have hcard2 : P2.card = n := by
    rw [Finset.card_image_of_injective _ hinj2, Finset.card_univ, Fintype.card_fin]
  calc (2 * n : ℝ)
      = (P1.card : ℝ) + (P2.card : ℝ) := by rw [hcard1, hcard2]; ring
    _ = ∑ p ∈ P1, F p + ∑ p ∈ P2, F p := by
        rw [Finset.sum_congr rfl hF1, Finset.sum_congr rfl hF2]; simp
    _ = ∑ p ∈ P1 ∪ P2, F p := (Finset.sum_union hdisj).symm
    _ ≤ ∑ p ∈ N ×ˢ N, F p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2) fun p _ _ => sq_nonneg _
    _ = ∑ x ∈ N, ∑ y ∈ N, F (x, y) := Finset.sum_product N N F

/-- **Theorem 3c (`L8-10(1)`)**: Fano-plane `n = 3` impossibility over `ℂ` for all `r^3 ≠ r`. -/
theorem thm3_l8_10_fano (r : ℂ) (hr : r ^ 3 ≠ r) :
    ¬∃ W : Finset (Fin 3) → Finset (Fin 3) → ℂ,
      (∀ x U, #(x ∩ U) % 2 = 1 → W x U = 0) ∧
      ∀ x ∈ Finset.univ.erase (∅ : Finset (Fin 3)),
        ∀ y ∈ Finset.univ.erase (∅ : Finset (Fin 3)),
          r ^ #(x ∆ y) - r ^ (#x + #y) =
            ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin 3)), W x U * W y U := by
  rintro ⟨W, hW, hgram⟩
  let e0 : Finset (Fin 3) := {0}
  let e1 : Finset (Fin 3) := {1}
  let e01 : Finset (Fin 3) := {0, 1}
  let e2 : Finset (Fin 3) := {2}
  have he0 : e0 ∈ Finset.univ.erase (∅ : Finset (Fin 3)) := by decide
  have he1 : e1 ∈ Finset.univ.erase (∅ : Finset (Fin 3)) := by decide
  have he01 : e01 ∈ Finset.univ.erase (∅ : Finset (Fin 3)) := by decide
  have he2 : e2 ∈ Finset.univ.erase (∅ : Finset (Fin 3)) := by decide
  -- For any U ∈ N with U ≠ {2}, at least one of e0, e1, e01 has odd intersection with U,
  -- and specifically for each pair (x, y) among {e0, e1, e01}, W x U * W y U = 0 for U ≠ {2}
  have hvanish : ∀ (x y : Finset (Fin 3)),
      (x = e0 ∧ y = e1) ∨ (x = e0 ∧ y = e01) ∨ (x = e1 ∧ y = e01) →
      ∀ U ∈ Finset.univ.erase (∅ : Finset (Fin 3)), U ≠ e2 → W x U * W y U = 0 := by
    intro x y hpair U hU hUe2
    have hodd : #(x ∩ U) % 2 = 1 ∨ #(y ∩ U) % 2 = 1 := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        revert U hU hUe2 <;> decide
    rcases hodd with h1 | h2
    · rw [hW x U h1, zero_mul]
    · rw [hW y U h2, mul_zero]
  have h01 : W e0 e2 * W e1 e2 = 0 := by
    have h := hgram e0 he0 e1 he1
    have hlhs : r ^ #(e0 ∆ e1) - r ^ (#e0 + #e1) = 0 := by
      rw [show #(e0 ∆ e1) = 2 by decide, show #e0 + #e1 = 2 by decide]; ring
    rw [hlhs, Finset.sum_eq_single e2] at h
    · exact h.symm
    · intro U hU hne; exact hvanish e0 e1 (Or.inl ⟨rfl, rfl⟩) U hU hne
    · intro hnot; exact absurd he2 hnot
  have h001 : W e0 e2 * W e01 e2 = r - r ^ 3 := by
    have h := hgram e0 he0 e01 he01
    have hlhs : r ^ #(e0 ∆ e01) - r ^ (#e0 + #e01) = r - r ^ 3 := by
      rw [show #(e0 ∆ e01) = 1 by decide, show #e0 + #e01 = 3 by decide]; ring
    rw [hlhs, Finset.sum_eq_single e2] at h
    · exact h.symm
    · intro U hU hne; exact hvanish e0 e01 (Or.inr (Or.inl ⟨rfl, rfl⟩)) U hU hne
    · intro hnot; exact absurd he2 hnot
  have h101 : W e1 e2 * W e01 e2 = r - r ^ 3 := by
    have h := hgram e1 he1 e01 he01
    have hlhs : r ^ #(e1 ∆ e01) - r ^ (#e1 + #e01) = r - r ^ 3 := by
      rw [show #(e1 ∆ e01) = 1 by decide, show #e1 + #e01 = 3 by decide]; ring
    rw [hlhs, Finset.sum_eq_single e2] at h
    · exact h.symm
    · intro U hU hne; exact hvanish e1 e01 (Or.inr (Or.inr ⟨rfl, rfl⟩)) U hU hne
    · intro hnot; exact absurd he2 hnot
  have hprod : (r - r ^ 3) ^ 2 = 0 := by
    calc (r - r ^ 3) ^ 2
        = (W e0 e2 * W e01 e2) * (W e1 e2 * W e01 e2) := by rw [h001, h101]; ring
      _ = (W e0 e2 * W e1 e2) * W e01 e2 ^ 2 := by ring
      _ = 0 := by rw [h01, zero_mul]
  have hsub0 : r - r ^ 3 = 0 := sq_eq_zero_iff.mp hprod
  exact hr (sub_eq_zero.mp hsub0).symm

private lemma posSemidef_eq_conjTranspose_mul_self {γ : Type*} [Fintype γ] [DecidableEq γ]
    {M : Matrix γ γ ℝ} (hM : M.PosSemidef) : ∃ R : Matrix γ γ ℝ, Rᴴ * R = M := by
  let U : Matrix γ γ ℝ := (hM.1.eigenvectorUnitary : Matrix γ γ ℝ)
  let D : Matrix γ γ ℝ := Matrix.diagonal fun i => Real.sqrt (hM.1.eigenvalues i)
  refine ⟨D * Uᴴ, ?_⟩
  have hD_herm : Dᴴ = D := by
    ext i j; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hDD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) := by
    ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq]
    split_ifs with hij
    · exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
    · rfl
  calc (D * Uᴴ)ᴴ * (D * Uᴴ)
      = (U * Dᴴ) * (D * Uᴴ) := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = U * (D * D) * Uᴴ := by rw [hD_herm]; simp only [Matrix.mul_assoc]
    _ = Unitary.conjStarAlgAut ℝ _ hM.1.eigenvectorUnitary (Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues)) := by
        rw [hDD]; rfl
    _ = M := hM.1.spectral_theorem.symm

private lemma posSemidef_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  obtain ⟨RA, hRA⟩ := posSemidef_eq_conjTranspose_mul_self hA
  obtain ⟨RB, hRB⟩ := posSemidef_eq_conjTranspose_mul_self hB
  rw [← hRA, ← hRB, Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  exact Matrix.posSemidef_conjTranspose_mul_self (RA ⊗ₖ RB)

/-- **Theorem 3d (`L8-8`)**: Kronecker tensor-product closure of Unit-Trace Subspace-SDP witnesses. -/
theorem thm3_l8_8 (a b : ℕ) (s : Finset (Fin a) → ℝ)
    (X : Finset (Fin a) → Matrix (Finset (Fin a)) (Finset (Fin a)) ℝ)
    (t : Finset (Fin b) → ℝ)
    (Z : Finset (Fin b) → Matrix (Finset (Fin b)) (Finset (Fin b)) ℝ)
    (hX : X ⊥ = vecMulVec s s ∧
      (∀ U, let Y := X U; Y.PosSemidef ∧ trace Y = 1 ∧ (U ≠ ⊥ → Y *ᵥ s = 0) ∧
        ∀ S T, s S * Y S T = s (S ∆ U) * Y (S ∆ U) T) ∧ 1 = ∑ U, X U)
    (hZ : Z ⊥ = vecMulVec t t ∧
      (∀ U, let Y := Z U; Y.PosSemidef ∧ trace Y = 1 ∧ (U ≠ ⊥ → Y *ᵥ t = 0) ∧
        ∀ S T, t S * Y S T = t (S ∆ U) * Y (S ∆ U) T) ∧ 1 = ∑ U, Z U) :
    let st : Finset (Fin a) × Finset (Fin b) → ℝ := fun p => s p.1 * t p.2
    let W : Finset (Fin a) × Finset (Fin b) → Matrix (Finset (Fin a) × Finset (Fin b))
        (Finset (Fin a) × Finset (Fin b)) ℝ := fun U => X U.1 ⊗ₖ Z U.2
    W ⊥ = vecMulVec st st ∧
      (∀ U, let Y := W U; Y.PosSemidef ∧ trace Y = 1 ∧ (U ≠ ⊥ → Y *ᵥ st = 0) ∧
        ∀ S T, st S * Y S T = st (S ∆ U) * Y (S ∆ U) T) ∧ 1 = ∑ U, W U := by
  intro st W
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
    simp only [W, st, Prod.fst_bot, Prod.snd_bot, Matrix.kronecker_apply, hX.1, hZ.1,
      Matrix.vecMulVec_apply]; ring
  · intro ⟨U₁, U₂⟩
    obtain ⟨hXpsd, hXtr, hXs, hXsym⟩ := hX.2.1 U₁
    obtain ⟨hZpsd, hZtr, hZt, hZsym⟩ := hZ.2.1 U₂
    refine ⟨posSemidef_kronecker hXpsd hZpsd, ?_, ?_, ?_⟩
    · simp only [W, Matrix.trace_kronecker, hXtr, hZtr, mul_one]
    · intro hne
      ext ⟨S₁, S₂⟩
      simp only [W, st, Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [Fintype.sum_prod_type]
      have hentry : ∀ T₁ T₂, (X U₁ ⊗ₖ Z U₂) (S₁, S₂) (T₁, T₂) * (s T₁ * t T₂) =
          X U₁ S₁ T₁ * Z U₂ S₂ T₂ * (s T₁ * t T₂) := fun T₁ T₂ => by
        rw [Matrix.kronecker_apply]
      simp_rw [hentry]
      have hfac : ∑ T₁, ∑ T₂, X U₁ S₁ T₁ * Z U₂ S₂ T₂ * (s T₁ * t T₂) =
          (∑ T₁, X U₁ S₁ T₁ * s T₁) * (∑ T₂, Z U₂ S₂ T₂ * t T₂) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun T₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T₂ _ => by ring
      rw [hfac]
      have hne_or : U₁ ≠ ⊥ ∨ U₂ ≠ ⊥ := by
        by_contra hall; push Not at hall
        exact hne (Prod.ext hall.1 hall.2)
      rcases hne_or with h1 | h2
      · have h0 := congrFun (hXs h1) S₁
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0; rw [h0, zero_mul]
      · have h0 := congrFun (hZt h2) S₂
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0; rw [h0, mul_zero]
    · intro ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
      simp only [W, st, Matrix.kronecker_apply]
      have hsd1 : ((S₁, S₂) ∆ (U₁, U₂)).1 = S₁ ∆ U₁ := rfl
      have hsd2 : ((S₁, S₂) ∆ (U₁, U₂)).2 = S₂ ∆ U₂ := rfl
      rw [hsd1, hsd2]
      calc s S₁ * t S₂ * (X U₁ S₁ T₁ * Z U₂ S₂ T₂)
          = (s S₁ * X U₁ S₁ T₁) * (t S₂ * Z U₂ S₂ T₂) := by ring
        _ = (s (S₁ ∆ U₁) * X U₁ (S₁ ∆ U₁) T₁) * (t (S₂ ∆ U₂) * Z U₂ (S₂ ∆ U₂) T₂) := by
            rw [hXsym S₁ T₁, hZsym S₂ T₂]
        _ = s (S₁ ∆ U₁) * t (S₂ ∆ U₂) * (X U₁ (S₁ ∆ U₁) T₁ * Z U₂ (S₂ ∆ U₂) T₂) := by ring
  · rw [Fintype.sum_prod_type]
    have hsum : ∑ U₁, ∑ U₂, (X U₁ ⊗ₖ Z U₂) = (∑ U₁, X U₁) ⊗ₖ (∑ U₂, Z U₂) := by
      ext ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
      simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum, ← hX.2.2, ← hZ.2.2, Matrix.one_kronecker_one]

/-! ### Part 4: Exact 4-Point Sum Rule & Signed `MDE` Support Lower Bound + Lagrangian-Hyperplane Gross LSI (`L8-9, L8-14`) -/

private lemma l8_14_hyperplane_lsi {m : ℕ} (U : Finset (Fin (m + 1))) (hUne : U ≠ ∅)
    (dU : Finset (Fin (m + 1)) → ℝ)
    (hd_sym : ∀ T, dU (T ∆ U) = dU T)
    (hzero : ∀ y : Fin (m + 1) → Bool, chi U y = -1 → ∑ T, dU T * chi T y = 0) :
    let hU : (Fin (m + 1) → Bool) → ℝ := fun y => ∑ T, dU T * chi T y
    let qU : ℝ := ∑ T, dU T ^ 2
    Real.negMulLog (avg fun y => hU y ^ 2) - avg (Real.negMulLog ∘ fun y => hU y ^ 2) ≤
      Real.log 2 * qU -
        ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 / (U.card : ℝ) * dU T ^ 2 +
        ∑ T, 2 * (T.card : ℝ) * dU T ^ 2 := by
  intro hU qU
  have hfh_hU : ∀ T, fh hU T = dU T := fun T => by
    unfold fh; dsimp [hU]
    have hlin : avg (fun y => (∑ T', dU T' * chi T' y) * chi T y) =
        ∑ T', dU T' * avg (fun y => chi T' y * chi T y) := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [avg_sum]
      exact Finset.sum_congr rfl fun T' _ => avg_const_mul _ _
    rw [hlin]; simp_rw [avg_chi_mul_chi]; simp
  have havg_hU2 : avg (fun y => hU y ^ 2) = qU := by
    rw [← parseval hU]; simp_rw [hfh_hU]; rfl
  -- For each pivot i₀ ∈ U, apply Gross LSI on Fin m → Bool parameterized by {y | chi U y = 1}
  have hpivot : ∀ i₀ ∈ U,
      Real.negMulLog (avg fun y => hU y ^ 2) - avg (Real.negMulLog ∘ fun y => hU y ^ 2) ≤
        Real.log 2 * qU + 4 * ∑ T : Finset (Fin (m + 1)) with i₀ ∉ T, (T.card : ℝ) * dU T ^ 2 := by
    intro i₀ hi₀
    let ψ : (Fin m → Bool) → (Fin (m + 1) → Bool) := fun y' =>
      Fin.insertNth i₀ (decide (chi (U.erase i₀) (Fin.insertNth i₀ false y') = -1)) y'
    have hψ_succAbove : ∀ y' (k : Fin m), ψ y' (i₀.succAbove k) = y' k := fun y' k =>
      Fin.insertNth_apply_succAbove (α := fun _ => Bool) i₀ _ y' k
    have hψ_erase : ∀ y', chi (U.erase i₀) (ψ y') = chi (U.erase i₀) (Fin.insertNth i₀ false y') := fun y' => by
      unfold chi; refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      rw [hψ_succAbove, Fin.insertNth_apply_succAbove]
    have hψ_chi1 : ∀ y', chi U (ψ y') = 1 := fun y' => by
      unfold chi; rw [← Finset.mul_prod_erase U _ hi₀]
      change sgn (ψ y' i₀) * chi (U.erase i₀) (ψ y') = 1
      rw [hψ_erase]
      dsimp [ψ]; rw [Fin.insertNth_apply_same]
      rcases chi_eq_one_or_neg_one (U.erase i₀) (Fin.insertNth i₀ false y') with h1 | hm1
      · rw [h1]; norm_num [sgn]
      · rw [hm1]; norm_num [sgn]
    have hψ_inj : Function.Injective ψ := fun y₁ y₂ heq => by
      ext k; have := congrFun heq (i₀.succAbove k); simpa [hψ_succAbove] using this
    have hψ_surj : ∀ y : Fin (m + 1) → Bool, chi U y = 1 → ∃ y', ψ y' = y := fun y hy => by
      refine ⟨fun k => y (i₀.succAbove k), ?_⟩
      have h_rest : ∀ j : Fin (m + 1), j ≠ i₀ → ψ (fun k => y (i₀.succAbove k)) j = y j := fun j hj => by
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact hψ_succAbove _ k
      have h_er_eq : chi (U.erase i₀) (Fin.insertNth i₀ false (fun k => y (i₀.succAbove k))) =
          chi (U.erase i₀) y := by
        unfold chi; refine Finset.prod_congr rfl fun j hj => ?_
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
        rw [Fin.insertNth_apply_succAbove]
      have hsgn_eq : sgn (y i₀) = chi (U.erase i₀) y := by
        have hmul : sgn (y i₀) * chi (U.erase i₀) y = 1 := by
          unfold chi at hy ⊢; rwa [← Finset.mul_prod_erase U _ hi₀] at hy
        rcases chi_eq_one_or_neg_one (U.erase i₀) y with h1 | hm1 <;> nlinarith
      ext j; by_cases hji : j = i₀
      · subst hji; dsimp [ψ]; rw [Fin.insertNth_apply_same, h_er_eq, ← hsgn_eq]
        cases y j <;> norm_num [sgn]
      · exact h_rest j hji
    have havg_ψ : ∀ F : (Fin (m + 1) → Bool) → ℝ, (∀ y, chi U y = -1 → F y = 0) →
        avg (fun y' => F (ψ y')) = 2 * avg F := fun F hF0 => by
      have hsum_eq : ∑ y' : Fin m → Bool, F (ψ y') = ∑ y : Fin (m + 1) → Bool, F y := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin (m + 1) → Bool => chi U y = 1)]
        have h0 : ∑ y : Fin (m + 1) → Bool with ¬chi U y = 1, F y = 0 :=
          Finset.sum_eq_zero fun y hy => hF0 y ((chi_eq_one_or_neg_one U y).resolve_left (Finset.mem_filter.mp hy).2)
        rw [h0, add_zero]
        refine Finset.sum_bij (fun y' _ => ψ y') ?_ ?_ ?_ ?_
        · intro y' _; simp [hψ_chi1]
        · intro y₁ _ y₂ _ heq; exact hψ_inj heq
        · intro y hy; obtain ⟨y', hy'⟩ := hψ_surj y (Finset.mem_filter.mp hy).2
          exact ⟨y', Finset.mem_univ _, hy'⟩
        · intro _ _; rfl
      unfold avg; rw [hsum_eq, pow_succ']; ring
    let g : (Fin m → Bool) → ℝ := fun y' => hU (ψ y')
    have havg_g2 : avg (fun y' => g y' ^ 2) = 2 * qU := by
      rw [← havg_hU2]
      exact havg_ψ (fun y => hU y ^ 2) fun y hy => by dsimp [hU]; rw [hzero y hy]; ring
    have havg_Lg2 : avg (fun y' => Real.negMulLog (g y' ^ 2)) =
        2 * avg (Real.negMulLog ∘ fun y => hU y ^ 2) := by
      exact havg_ψ (fun y => Real.negMulLog (hU y ^ 2)) fun y hy => by dsimp [hU]; rw [hzero y hy]; simp
    have hfh_g : ∀ S' : Finset (Fin m), fh g S' = 2 * dU (S'.map (Fin.succAboveEmb i₀)) := fun S' => by
      let T := S'.map (Fin.succAboveEmb i₀)
      have hchi_eq : ∀ y', chi S' y' = chi T (ψ y') := fun y' => by
        dsimp [T]; unfold chi; rw [Finset.prod_map]
        exact Finset.prod_congr rfl fun k _ => by simp [Fin.succAboveEmb, hψ_succAbove]
      have h1 : fh g S' = avg (fun y' => hU (ψ y') * chi T (ψ y')) := by
        unfold fh; exact congrArg avg (funext fun y' => by rw [hchi_eq y'])
      rw [h1, havg_ψ (fun y => hU y * chi T y) (fun y hy => by dsimp [hU]; rw [hzero y hy, zero_mul])]
      change 2 * fh hU T = 2 * dU T; rw [hfh_hU]
    have hdirE_g : dirE g = 4 * ∑ T : Finset (Fin (m + 1)) with i₀ ∉ T, (T.card : ℝ) * dU T ^ 2 := by
      rw [dirE_eq_sum_card g]; simp_rw [hfh_g]
      have h4 : ∑ S' : Finset (Fin m), (S'.card : ℝ) * (2 * dU (S'.map (Fin.succAboveEmb i₀))) ^ 2 =
          4 * ∑ S' : Finset (Fin m), ((S'.map (Fin.succAboveEmb i₀)).card : ℝ) *
            dU (S'.map (Fin.succAboveEmb i₀)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S' _ => by rw [Finset.card_map]; ring
      rw [h4]; congr 1
      refine Finset.sum_bij (fun S' _ => S'.map (Fin.succAboveEmb i₀)) ?_ ?_ ?_ ?_
      · intro S' _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, not_exists, not_and]
        intro k _ hk; exact Fin.succAbove_ne i₀ k hk
      · intro S₁ _ S₂ _ heq
        ext k; have := Finset.ext_iff.mp heq (i₀.succAbove k)
        simpa [Finset.mem_map, Fin.succAboveEmb] using this
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        refine ⟨Finset.univ.filter fun k : Fin m => i₀.succAbove k ∈ T, Finset.mem_univ _, ?_⟩
        ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAboveEmb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨k, hkT, rfl⟩; exact hkT
        · intro hjT
          have hji : j ≠ i₀ := fun h => hT (h ▸ hjT)
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          exact ⟨k, hjT, rfl⟩
      · intro _ _; rfl
    have hlsi := gross_lsi_negMulLog m g
    rw [havg_g2, havg_Lg2, hdirE_g] at hlsi
    have hq_nn : 0 ≤ qU := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [negMulLog_mul_pos (by norm_num : (0 : ℝ) < 2) hq_nn] at hlsi
    have hL2 : Real.negMulLog 2 = -2 * Real.log 2 := by unfold Real.negMulLog; ring
    rw [hL2] at hlsi
    rw [havg_hU2]; linarith
  -- Average hpivot over i₀ ∈ U
  have hsum_piv := Finset.sum_le_sum hpivot
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_piv
  have hcardU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hUne))
  have hdouble : ∑ i₀ ∈ U, ∑ T : Finset (Fin (m + 1)) with i₀ ∉ T, (T.card : ℝ) * dU T ^ 2 =
      ∑ T : Finset (Fin (m + 1)), ((U \ T).card : ℝ) * (T.card : ℝ) * dU T ^ 2 := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show (U.filter fun i₀ => i₀ ∉ T) = U \ T by ext i; simp [Finset.mem_sdiff]]; ring
  have hsym_sum : 4 * ∑ T : Finset (Fin (m + 1)), ((U \ T).card : ℝ) * (T.card : ℝ) * dU T ^ 2 =
      (U.card : ℝ) * ∑ T : Finset (Fin (m + 1)), 2 * (T.card : ℝ) * dU T ^ 2 -
        ∑ T : Finset (Fin (m + 1)), ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 * dU T ^ 2 := by
    have hbij : ∑ T : Finset (Fin (m + 1)), ((U \ T).card : ℝ) * (T.card : ℝ) * dU T ^ 2 =
        ∑ T : Finset (Fin (m + 1)), ((U ∩ T).card : ℝ) * ((T ∆ U).card : ℝ) * dU T ^ 2 := by
      refine Finset.sum_bij (fun T _ => T ∆ U) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro T₁ _ T₂ _ heq
        have := congrArg (fun S => S ∆ U) heq
        simpa [symmDiff_symmDiff_cancel_right] using this
      · intro S _; exact ⟨S ∆ U, Finset.mem_univ _, symmDiff_symmDiff_cancel_right U S⟩
      · intro T _
        have hinter : U ∩ (T ∆ U) = U \ T := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_inter]; tauto
        rw [hinter, symmDiff_symmDiff_cancel_right U T, hd_sym]
    have hsum_twin : ∑ T : Finset (Fin (m + 1)), ((T ∆ U).card : ℝ) * dU T ^ 2 =
        ∑ T : Finset (Fin (m + 1)), (T.card : ℝ) * dU T ^ 2 := by
      refine Finset.sum_bij (fun T _ => T ∆ U) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro T₁ _ T₂ _ heq
        have := congrArg (fun S => S ∆ U) heq
        simpa [symmDiff_symmDiff_cancel_right] using this
      · intro S _; exact ⟨S ∆ U, Finset.mem_univ _, symmDiff_symmDiff_cancel_right U S⟩
      · intro T _; rw [hd_sym]
    have hpt : ∀ T : Finset (Fin (m + 1)),
        2 * (((U \ T).card : ℝ) * (T.card : ℝ) + ((U ∩ T).card : ℝ) * ((T ∆ U).card : ℝ)) =
          (U.card : ℝ) * ((T.card : ℝ) + ((T ∆ U).card : ℝ)) -
            ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 := fun T => by
      have hU_split : (U \ T).card + (U ∩ T).card = U.card := Finset.card_sdiff_add_card_inter U T
      have hT_split : (T \ U).card + (U ∩ T).card = T.card := by
        rw [Finset.inter_comm U T]; exact Finset.card_sdiff_add_card_inter T U
      have hTU_split : (T \ U).card + (U \ T).card = (T ∆ U).card := by
        rw [show T ∆ U = (T \ U) ∪ (U \ T) by ext i; simp [Finset.mem_symmDiff]]
        exact (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 =>
          (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)).symm
      have h1 : ((U \ T).card : ℝ) + ((U ∩ T).card : ℝ) = (U.card : ℝ) := by exact_mod_cast hU_split
      have h2 : ((T \ U).card : ℝ) + ((U ∩ T).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hT_split
      have h3 : ((T \ U).card : ℝ) + ((U \ T).card : ℝ) = ((T ∆ U).card : ℝ) := by exact_mod_cast hTU_split
      nlinarith
    have hcomb : 4 * ∑ T, ((U \ T).card : ℝ) * (T.card : ℝ) * dU T ^ 2 =
        ∑ T, (2 * (((U \ T).card : ℝ) * (T.card : ℝ) + ((U ∩ T).card : ℝ) * ((T ∆ U).card : ℝ))) * dU T ^ 2 := by
      have h2eq : 4 * ∑ T, ((U \ T).card : ℝ) * (T.card : ℝ) * dU T ^ 2 =
          2 * ∑ T, ((U \ T).card : ℝ) * (T.card : ℝ) * dU T ^ 2 +
          2 * ∑ T, ((U ∩ T).card : ℝ) * ((T ∆ U).card : ℝ) * dU T ^ 2 := by rw [← hbij]; ring
      rw [h2eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [hcomb]; simp_rw [hpt, sub_mul, Finset.sum_sub_distrib]
    congr 1
    have hstep : ∑ T, (U.card : ℝ) * ((T.card : ℝ) + ((T ∆ U).card : ℝ)) * dU T ^ 2 =
        (U.card : ℝ) * (∑ T, (T.card : ℝ) * dU T ^ 2 + ∑ T, ((T ∆ U).card : ℝ) * dU T ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [hstep, hsum_twin]
    rw [show (U.card : ℝ) * ((∑ T, (T.card : ℝ) * dU T ^ 2) + ∑ T, (T.card : ℝ) * dU T ^ 2) =
      (U.card : ℝ) * (2 * ∑ T, (T.card : ℝ) * dU T ^ 2) by ring]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
  rw [hdouble, hsym_sum] at hsum_piv
  have hdiv := div_le_div_of_nonneg_right hsum_piv hcardU_pos.le
  have hL : (U.card : ℝ) * (Real.negMulLog (avg fun y => hU y ^ 2) - avg (Real.negMulLog ∘ fun y => hU y ^ 2)) /
      (U.card : ℝ) = Real.negMulLog (avg fun y => hU y ^ 2) - avg (Real.negMulLog ∘ fun y => hU y ^ 2) :=
    mul_div_cancel_left₀ _ hcardU_pos.ne'
  have hR : ((U.card : ℝ) * (Real.log 2 * qU) +
        ((U.card : ℝ) * ∑ T, 2 * (T.card : ℝ) * dU T ^ 2 -
          ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 * dU T ^ 2)) / (U.card : ℝ) =
      Real.log 2 * qU -
        ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 / (U.card : ℝ) * dU T ^ 2 +
        ∑ T, 2 * (T.card : ℝ) * dU T ^ 2 := by
    have hsum_div : (∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 * dU T ^ 2) / (U.card : ℝ) =
        ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 / (U.card : ℝ) * dU T ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun T _ => by ring
    rw [add_div, sub_div, mul_div_cancel_left₀ _ hcardU_pos.ne',
      mul_div_cancel_left₀ _ hcardU_pos.ne', hsum_div]; ring
  rw [hL, hR] at hdiv; exact hdiv

/-- **Theorem 4 (`L8-9` & `L8-14`)**: Exact 4-point negative sum rule, signed `MDE` exact support
lower bound, and Lagrangian-Hyperplane Gross LSI upper bound. -/
theorem thm4_l8_9_14 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let N : Finset (Finset (Fin n)) := Finset.univ.erase ∅
    let c := S_wpc_entropy_influence_conjecture.fourier f
    let d (U T : Finset (Fin n)) := c T * c (T ∆ U)
    let q (U : Finset (Fin n)) := ∑ T, d U T ^ 2
    let e (U : Finset (Fin n)) :=
      Real.negMulLog (avg fun y => (∑ T, d U T * chi T y) ^ 2) -
        avg (Real.negMulLog ∘ fun y => (∑ T, d U T * chi T y) ^ 2)
    let u := e ∅ + ∑ U ∈ N, (min 0 (Real.log 2 * q U -
        ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 / (U.card : ℝ) * d U T ^ 2) +
        ∑ T, 2 * (T.card : ℝ) * d U T ^ 2)
    (∀ U ∈ N, -2 * q U = ∑ W ∈ N.erase U, ∑ T, d U T * d U (T ∆ W)) ∧
    (2 ≤ n → (1 - q ∅) * Real.log ((2 : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) - 1)) ≤ ∑ U ∈ N, e U) ∧
    (∑ U, e U ≤ u) ∧
    (u ≤ 2 * ∑ S, (S.card : ℝ) * c S ^ 2) := by
  intro N c d q e u
  let s : (Fin n → Bool) → ℝ := fun x => sgn (f x)
  let hU : Finset (Fin n) → (Fin n → Bool) → ℝ := fun U y => ∑ T, d U T * chi T y
  -- c T = fh s T
  have hc_eq : ∀ T, c T = fh s T := fun T => by
    dsimp [c, fh, avg, chi, s]; unfold S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]
  have hsum_c2 : ∑ T, c T ^ 2 = 1 := by
    simp_rw [hc_eq, parseval]
    have h1 : (fun x => s x ^ 2) = fun _ => 1 := funext fun x => sgn_sq (f x)
    rw [h1, avg_const]
  -- Symmetry d U (T ∆ U) = d U T
  have hd_sym : ∀ U T, d U (T ∆ U) = d U T := fun U T => by
    dsimp [d]; rw [symmDiff_symmDiff_cancel_right]; ring
  -- Fourier coefficients of hU U are d U
  have hfh_hU : ∀ U T, fh (hU U) T = d U T := fun U T => by
    unfold fh; dsimp [hU]
    have hlin : avg (fun y => (∑ T', d U T' * chi T' y) * chi T y) =
        ∑ T', d U T' * avg (fun y => chi T' y * chi T y) := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [avg_sum]
      exact Finset.sum_congr rfl fun T' _ => avg_const_mul _ _
    rw [hlin]; simp_rw [avg_chi_mul_chi]; simp
  -- avg (hU U^2) = q U
  have havg_hU2 : ∀ U, avg (fun y => hU U y ^ 2) = q U := fun U => by
    rw [← parseval (hU U)]; simp_rw [hfh_hU]; rfl
  -- Exact convolution identity: hU U y = chi U y * fh (fun x => s x * s (x ^^ y)) U
  have hU_conv : ∀ U y, hU U y = chi U y * fh (fun x => s x * s (fun i => xor (x i) (y i))) U := by
    intro U y
    have hinv : ∀ x, s x * s (fun i => xor (x i) (y i)) =
        ∑ T, ∑ T', c T * c T' * chi T' y * (chi T x * chi T' x) := fun x => by
      have h1 : s x = ∑ T, c T * chi T x := by simp_rw [hc_eq]; exact fourier_inversion s x
      have h2 : s (fun i => xor (x i) (y i)) = ∑ T', c T' * chi T' x * chi T' y := by
        simp_rw [hc_eq]
        have := fourier_inversion s (fun i => xor (x i) (y i))
        rw [this]; refine Finset.sum_congr rfl fun T' _ => by rw [chi_xor]; ring
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T' _ => by ring
    have hfh_conv : fh (fun x => s x * s (fun i => xor (x i) (y i))) U =
        ∑ T, d U T * chi (T ∆ U) y := by
      unfold fh; simp_rw [hinv, Finset.sum_mul]
      rw [avg_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [avg_sum]
      have hterm : ∀ T', avg (fun x => c T * c T' * chi T' y * (chi T x * chi T' x) * chi U x) =
          if T' = T ∆ U then d U T * chi (T ∆ U) y else 0 := fun T' => by
        have hlin : avg (fun x => c T * c T' * chi T' y * (chi T x * chi T' x) * chi U x) =
            (c T * c T' * chi T' y) * avg (fun x => chi (T ∆ T') x * chi U x) := by
          rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_)
          rw [chi_mul_chi]; ring
        rw [hlin, avg_chi_mul_chi]
        have hiff : T ∆ T' = U ↔ T' = T ∆ U := by
          constructor <;> intro h
          · rw [← h, symmDiff_symmDiff_cancel_left]
          · rw [h, symmDiff_symmDiff_cancel_left]
        by_cases h : T' = T ∆ U
        · rw [if_pos (hiff.mpr h), if_pos h, h]; dsimp [d]; ring
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
      simp_rw [hterm]; simp
    rw [hfh_conv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← chi_mul_chi, show chi U y * (d U T * (chi T y * chi U y)) = d U T * chi T y * chi U y ^ 2 by ring,
      chi_sq, mul_one]
  -- Support vanishing of hU U: zero at y = 0 (for U ≠ ∅) and zero whenever chi U y = -1
  have hU_zero_at_false : ∀ U ∈ N, hU U (fun _ => false) = 0 := fun U hU_mem => by
    have hUne : U ≠ ∅ := (Finset.mem_erase.mp hU_mem).1
    rw [hU_conv U (fun _ => false), chi_false, one_mul]
    have h1 : (fun x => s x * s (fun i => xor (x i) false)) = fun _ => 1 := funext fun x => by
      have : (fun i => xor (x i) false) = x := funext fun i => Bool.xor_false (x i)
      rw [this]; simpa [sq] using sgn_sq (f x)
    unfold fh; rw [h1]; simp_rw [one_mul]; rw [avg_chi, if_neg hUne]
  have hU_zero_at_neg : ∀ U y, chi U y = -1 → hU U y = 0 := fun U y hneg => by
    have hshift : fh (fun x => s x * s (fun i => xor (x i) (y i))) U =
        chi U y * fh (fun x => s x * s (fun i => xor (x i) (y i))) U := by
      unfold fh
      conv_lhs => rw [← avg_xor_shift y (fun x => s x * s (fun i => xor (x i) (y i)) * chi U x)]
      rw [← avg_const_mul]; refine congrArg avg (funext fun x => ?_)
      have hxx : (fun i => xor (xor (x i) (y i)) (y i)) = x := funext fun i => by
        cases x i <;> cases y i <;> rfl
      rw [hxx, chi_xor]; ring
    rw [hneg] at hshift
    have h0 : fh (fun x => s x * s (fun i => xor (x i) (y i))) U = 0 := by linarith
    rw [hU_conv, h0, mul_zero]
  -- Conjunct 1 (L8-9): -2 q U = ∑_{W ∈ N.erase U} ∑_T d U T * d U (T ∆ W)
  have hL89 : ∀ U ∈ N, -2 * q U = ∑ W ∈ N.erase U, ∑ T, d U T * d U (T ∆ W) := by
    intro U hU_mem
    have hsum0 : ∑ T, d U T = 0 := by
      have h := hU_zero_at_false U hU_mem
      dsimp [hU] at h; simp_rw [chi_false, mul_one] at h; exact h
    have hsq0 : (0 : ℝ) = ∑ W : Finset (Fin n), ∑ T, d U T * d U (T ∆ W) := by
      have h1 : (∑ T, d U T) ^ 2 = ∑ T, ∑ T', d U T * d U T' := by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ => Finset.mul_sum _ _ _
      rw [hsum0, zero_pow (by norm_num : 2 ≠ 0)] at h1
      have h2 : ∑ T, ∑ T', d U T * d U T' = ∑ T, ∑ W, d U T * d U (T ∆ W) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        refine Finset.sum_bij (fun T' _ => T ∆ T') ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro T₁ _ T₂ _ heq
          have := congrArg (symmDiff T) heq
          simpa [symmDiff_symmDiff_cancel_left] using this
        · intro W _; exact ⟨T ∆ W, Finset.mem_univ _, symmDiff_symmDiff_cancel_left T W⟩
        · intro T' _; rw [symmDiff_symmDiff_cancel_left]
      rw [h1, h2, Finset.sum_comm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))] at hsq0
    change 0 = (∑ T, d U T * d U (T ∆ ∅)) + ∑ W ∈ N, ∑ T, d U T * d U (T ∆ W) at hsq0
    rw [← Finset.add_sum_erase _ _ hU_mem] at hsq0
    have hW0 : ∑ T, d U T * d U (T ∆ ∅) = q U :=
      Finset.sum_congr rfl fun T _ => by rw [show T ∆ ∅ = T by simp, sq]
    have hWU : ∑ T, d U T * d U (T ∆ U) = q U :=
      Finset.sum_congr rfl fun T _ => by rw [hd_sym, sq]
    rw [hW0, hWU] at hsq0; linarith
  -- Conjunct 2 (L8-14 Support Lower Bound)
  have hsupp : 2 ≤ n → (1 - q ∅) * Real.log ((2 : ℝ) ^ n / ((2 : ℝ) ^ (n - 1) - 1)) ≤ ∑ U ∈ N, e U := by
    intro hn2
    have hsum_q : ∑ U : Finset (Fin n), q U = 1 := by
      dsimp [q]; rw [Finset.sum_comm]
      calc ∑ T, ∑ U, d U T ^ 2
          = ∑ T, c T ^ 2 * ∑ U, c (T ∆ U) ^ 2 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => by dsimp [d]; ring
        _ = ∑ T, c T ^ 2 * 1 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            congr 1
            have hbij : ∑ U, c (T ∆ U) ^ 2 = ∑ S, c S ^ 2 := by
              refine Finset.sum_bij (fun U _ => T ∆ U) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro U₁ _ U₂ _ heq
                have := congrArg (symmDiff T) heq
                simpa [symmDiff_symmDiff_cancel_left] using this
              · intro S _; exact ⟨T ∆ S, Finset.mem_univ _, symmDiff_symmDiff_cancel_left T S⟩
              · intro _ _; rfl
            rw [hbij, hsum_c2]
        _ = 1 := by simp [hsum_c2]
    have hsum_qN : ∑ U ∈ N, q U = 1 - q ∅ := by
      have := Finset.add_sum_erase Finset.univ q (Finset.mem_univ (∅ : Finset (Fin n)))
      change q ∅ + ∑ U ∈ N, q U = ∑ U, q U at this; linarith
    rw [← hsum_qN, Finset.sum_mul]
    refine Finset.sum_le_sum fun U hU_mem => ?_
    have hUne : U ≠ ∅ := (Finset.mem_erase.mp hU_mem).1
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hUne
    let zero_pt : Fin n → Bool := fun _ => false
    let Hpos : Finset (Fin n → Bool) := Finset.univ.filter fun y => chi U y = 1
    let S_U : Finset (Fin n → Bool) := Hpos.erase zero_pt
    have hHpos_card : 2 * Hpos.card = 2 ^ n := by
      let Hneg : Finset (Fin n → Bool) := Finset.univ.filter fun y => chi U y = -1
      have hfl_neg : ∀ y, chi U (fl y i₀) = -chi U y := fun y => by
        unfold chi fl
        rw [← Finset.mul_prod_erase U _ hi₀, ← Finset.mul_prod_erase U _ hi₀, Function.update_self]
        have hrest : ∏ j ∈ U.erase i₀, sgn (Function.update y i₀ (!(y i₀)) j) =
            ∏ j ∈ U.erase i₀, sgn (y j) :=
          Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        rw [hrest]; cases y i₀ <;> simp [sgn]
      have hcard_eq : Hpos.card = Hneg.card := by
        refine Finset.card_bij (fun y _ => fl y i₀) ?_ ?_ ?_
        · intro y hy; simp only [Hpos, Hneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [hfl_neg, hy]
        · intro y₁ _ y₂ _ heq; have := congrArg (fun z => fl z i₀) heq; simpa [fl_fl] using this
        · intro y hy; simp only [Hneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨fl y i₀, by simp [Hpos, hfl_neg, hy], fl_fl y i₀⟩
      have hunion : Hpos ∪ Hneg = Finset.univ := by
        ext y; simp only [Hpos, Hneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact chi_eq_one_or_neg_one U y
      have hdisj : Disjoint Hpos Hneg := by
        rw [Finset.disjoint_left]; intro y h1 h2
        simp only [Hpos, Hneg, Finset.mem_filter] at h1 h2; linarith
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at htot
      omega
    have hSU_card : (S_U.card : ℝ) = (2 : ℝ) ^ (n - 1) - 1 := by
      have h0mem : zero_pt ∈ Hpos := by simp [Hpos, zero_pt, chi_false]
      have hHpos_eq : Hpos.card = 2 ^ (n - 1) := by
        have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        omega
      have hge1 : 1 ≤ Hpos.card := Finset.card_pos.mpr ⟨zero_pt, h0mem⟩
      rw [Finset.card_erase_of_mem h0mem, Nat.cast_sub hge1, hHpos_eq]; push_cast; rfl
    have hSU_pos : 0 < (S_U.card : ℝ) := by
      rw [hSU_card]
      have h2_ge : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
        have : 2 ≤ 2 ^ (n - 1) := Nat.le_self_pow (by omega) 2
        exact_mod_cast this
      linarith
    have hzero_out : ∀ y, y ∉ S_U → hU U y = 0 := fun y hy => by
      by_cases hy0 : y = zero_pt
      · rw [hy0]; exact hU_zero_at_false U hU_mem
      · have hnotpos : y ∉ Hpos := fun hp => hy (Finset.mem_erase.mpr ⟨hy0, hp⟩)
        simp only [Hpos, Finset.mem_filter, Finset.mem_univ, true_and] at hnotpos
        have hneg : chi U y = -1 := (chi_eq_one_or_neg_one U y).resolve_left hnotpos
        exact hU_zero_at_neg U y hneg
    let w : (Fin n → Bool) → ℝ := fun y => if y ∈ S_U then (S_U.card : ℝ)⁻¹ else 0
    have hw_nn : ∀ y, 0 ≤ w y := fun y => by dsimp [w]; split_ifs <;> positivity
    have hw1 : ∑ y, w y = 1 := by
      dsimp [w]; rw [← Finset.sum_filter, show (Finset.univ.filter fun y => y ∈ S_U) = S_U by ext y; simp,
        Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hSU_pos.ne']
    have hjen := jensen_negMulLog w (fun y => hU U y ^ 2) hw_nn hw1 (fun _ => sq_nonneg _)
    have hsum_w_val : ∑ y, w y * hU U y ^ 2 = ((2 : ℝ) ^ n / (S_U.card : ℝ)) * q U := by
      have h1 : ∑ y, w y * hU U y ^ 2 = (S_U.card : ℝ)⁻¹ * ∑ y, hU U y ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [w]; by_cases hy : y ∈ S_U
        · rw [if_pos hy]
        · rw [if_neg hy, hzero_out y hy]; ring
      rw [h1]
      have hq := havg_hU2 U; unfold avg at hq
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hsum_eq : ∑ y, hU U y ^ 2 = (2 : ℝ) ^ n * q U := by
        rw [← hq, inv_pow]; field_simp [h2n.ne']
      rw [hsum_eq]; field_simp [hSU_pos.ne']
    have hsum_w_L : ∑ y, w y * Real.negMulLog (hU U y ^ 2) =
        ((2 : ℝ) ^ n / (S_U.card : ℝ)) * avg (Real.negMulLog ∘ fun y => hU U y ^ 2) := by
      have h1 : ∑ y, w y * Real.negMulLog (hU U y ^ 2) =
          (S_U.card : ℝ)⁻¹ * ∑ y, Real.negMulLog (hU U y ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [w]; by_cases hy : y ∈ S_U
        · rw [if_pos hy]
        · rw [if_neg hy, hzero_out y hy]; simp
      rw [h1]; unfold avg; simp only [Function.comp_apply, inv_pow]
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      field_simp [hSU_pos.ne', h2n.ne']
    rw [hsum_w_val, hsum_w_L] at hjen
    have hc_pos : 0 < (2 : ℝ) ^ n / (S_U.card : ℝ) := div_pos (by positivity) hSU_pos
    have hq_nn : 0 ≤ q U := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [negMulLog_mul_pos hc_pos hq_nn] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen (inv_nonneg.mpr hc_pos.le)
    have hsimp1 : ((2 : ℝ) ^ n / (S_U.card : ℝ))⁻¹ *
        (((2 : ℝ) ^ n / (S_U.card : ℝ)) * avg (Real.negMulLog ∘ fun y => hU U y ^ 2)) =
        avg (Real.negMulLog ∘ fun y => hU U y ^ 2) := by field_simp [hc_pos.ne']
    have hsimp2 : ((2 : ℝ) ^ n / (S_U.card : ℝ))⁻¹ *
        (((2 : ℝ) ^ n / (S_U.card : ℝ)) * Real.negMulLog (q U) +
          q U * Real.negMulLog ((2 : ℝ) ^ n / (S_U.card : ℝ))) =
        Real.negMulLog (q U) - q U * Real.log ((2 : ℝ) ^ n / (S_U.card : ℝ)) := by
      unfold Real.negMulLog; field_simp [hc_pos.ne']; ring
    rw [hsimp1, hsimp2, hSU_card] at hmul
    dsimp [e]; rw [show avg (fun y => (∑ T, d U T * chi T y) ^ 2) = q U from havg_hU2 U]
    linarith
  -- Ordinary Gross LSI for every U: e U ≤ ∑ T, 2 * #T * d U T ^ 2
  have hord_lsi : ∀ U : Finset (Fin n), e U ≤ ∑ T, 2 * (T.card : ℝ) * d U T ^ 2 := fun U => by
    have hlsi := gross_lsi_negMulLog n (hU U)
    rw [dirE_eq_sum_card (hU U)] at hlsi
    simp_rw [hfh_hU] at hlsi
    have hrhs : 2 * ∑ T, (T.card : ℝ) * d U T ^ 2 = ∑ T, 2 * (T.card : ℝ) * d U T ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by ring
    change Real.negMulLog (avg fun y => hU U y ^ 2) - avg (fun y => Real.negMulLog (hU U y ^ 2)) ≤ _
    linarith
  -- Conjunct 4: u ≤ 2 * ∑ S, #S * c S ^ 2
  have hu_le : u ≤ 2 * ∑ S, (S.card : ℝ) * c S ^ 2 := by
    have hle1 : u ≤ ∑ U, ∑ T, 2 * (T.card : ℝ) * d U T ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
      dsimp [u]
      refine add_le_add (hord_lsi ∅) (Finset.sum_le_sum fun U _ => ?_)
      linarith [min_le_left (0 : ℝ) (Real.log 2 * q U -
        ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 / (U.card : ℝ) * d U T ^ 2)]
    have hsum_eq : ∑ U, ∑ T, 2 * (T.card : ℝ) * d U T ^ 2 = 2 * ∑ S, (S.card : ℝ) * c S ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hfac : ∑ U, 2 * (T.card : ℝ) * d U T ^ 2 = (2 * (T.card : ℝ) * c T ^ 2) * ∑ U, c (T ∆ U) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => by dsimp [d]; ring
      have hbij : ∑ U, c (T ∆ U) ^ 2 = ∑ S, c S ^ 2 := by
        refine Finset.sum_bij (fun U _ => T ∆ U) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro U₁ _ U₂ _ heq
          have := congrArg (symmDiff T) heq; simpa [symmDiff_symmDiff_cancel_left] using this
        · intro S _; exact ⟨T ∆ S, Finset.mem_univ _, symmDiff_symmDiff_cancel_left T S⟩
        · intro _ _; rfl
      rw [hfac, hbij, hsum_c2, mul_one]; ring
    linarith
  -- Conjunct 3: ∑ U, e U ≤ u (Lagrangian-Hyperplane Gross LSI)
  have he_le_u : ∑ U, e U ≤ u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    dsimp [u]
    refine add_le_add le_rfl (Finset.sum_le_sum fun U hU_mem => ?_)
    have hmin_eq : min 0 (Real.log 2 * q U -
          ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 / (U.card : ℝ) * d U T ^ 2) +
          ∑ T, 2 * (T.card : ℝ) * d U T ^ 2 =
        min (∑ T, 2 * (T.card : ℝ) * d U T ^ 2)
          (Real.log 2 * q U -
            ∑ T, ((T.card : ℝ) - ((T ∆ U).card : ℝ)) ^ 2 / (U.card : ℝ) * d U T ^ 2 +
            ∑ T, 2 * (T.card : ℝ) * d U T ^ 2) := by
      rw [← min_add_add_right, zero_add]
    rw [hmin_eq]
    refine le_min (hord_lsi U) ?_
    have hUne : U ≠ ∅ := (Finset.mem_erase.mp hU_mem).1
    cases n with
    | zero => exfalso; exact hUne (Subsingleton.elim U ∅)
    | succ m => exact l8_14_hyperplane_lsi U hUne (d U) (hd_sym U) (hU_zero_at_neg U)
  exact ⟨hL89, hsupp, he_le_u, hu_le⟩

end OMA.FEIR30H1

/-- **Complete unconditional proof of `OMA.R_wpc_entropy_influence_conjecture_R30.H1`**. -/
theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R30.H1 := by
  refine ⟨fun n => ?_, fun a b s X t Z hX hZ => OMA.FEIR30H1.thm3_l8_8 a b s X t Z hX hZ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1a: Sharpened disk 52 M^2 energy squaring
    intro h M hh
    exact OMA.FEIR30H1.thm1_disk_52 h M hh
  · -- Part 1b: Pure finite-sum O(I) Polar–Mehler (≤ 32 I) & factorial gap (≤ 33 I)
    intro f hf
    exact OMA.FEIR30H1.thm1_polar_mehler f hf
  · -- Part 2: Exact Block-Peeling Poisson-KL + E_Z ≤ 2 I_Z + Gate-5 Pythagorean identity
    intro f _
    exact ⟨fun Z => OMA.FEIR30H1.thm2_block_peeling_p4 f Z,
      fun v hv => OMA.FEIR30H1.thm2_gate5_pythag f v hv⟩
  · -- Part 3a: Lens-8 Unit-Trace SDP Master Dual
    intro Z s X m hΦ hm
    exact OMA.FEIR30H1.thm3_l8_7 Z s X m hΦ hm
  · -- Part 3b: Lens-8 universal 2n signed-permutation commutator floor
    intro hn ρ σ G hρ0 hρeven hG
    exact OMA.FEIR30H1.thm3_l8_10_comm hn ρ σ G hρ0 hρeven hG
  · -- Part 3c: Lens-8 Fano-plane n = 3 impossibility over ℂ
    intro hn3 r hr
    subst hn3
    exact OMA.FEIR30H1.thm3_l8_10_fano r hr
  · -- Part 4: Exact 4-point sum rule + Signed MDE support lower bound & Lagrangian-Hyperplane Gross LSI
    intro f
    exact OMA.FEIR30H1.thm4_l8_9_14 f
