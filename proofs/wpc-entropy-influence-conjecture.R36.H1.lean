import OMAReductions.R_wpc_entropy_influence_conjecture_R36

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R36.H1`

We prove all three pure finite-sum Phase-65 theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R36.H1` (with zero `MeasureTheory` and zero integrals):

1. **Universal Arbitrary-Bias, Arbitrary-Depth Read-Once $B_2$ Composition (`Comp-B2`)**:
   for every `n : ℕ`, `K ≥ 0`, and every Boolean function `F : (Fin n → Bool) → Bool` built by
   an arbitrary-depth read-once `{NOT, AND, OR, XOR}` tree on pairwise disjoint supports from
   arbitrary leaves obeying `H_spec g ≤ K * totalInfluence g`,
   `H_full F ≤ (K + 37.1 * log 2) * totalInfluence F` (grid-free elementary proof with zero depth
   loss and zero `+ 1` leaf loss).
2. **Hypercube Edge-Isoperimetric Inequality (Harper)**:
   for every `n` and `f : (Fin n → Bool) → Bool`, letting `q := min (Z f) (1 - Z f)`,
   `2 * q * log (1 / q) ≤ log 2 * totalInfluence f`.
3. **Finite Conditional Asymmetric Lovász Local Lemma (`1B-Asym` core LLL)**:
   on `Fin n → Bool`, for local events `E : Fin N → (Fin n → Bool) → Bool` depending on `S e`,
   asymmetric weights `w : Fin N → ℝ` in `[0, 1)` obeying
   `Z (E e) ≤ w e * ∏ b ∈ univ.filter (fun b => b ≠ e ∧ S b ∩ S e ≠ ∅), (1 - w b)`,
   and any test event `T` depending on `W`, with `G := (⨆ e, E e)ᶜ`,
   `0 < Z G ∧ (∏ e ∈ univ.filter (fun e => W ∩ S e ≠ ∅), (1 - w e)) * Z (T ⊓ G) ≤ Z T * Z G`.
-/

-- Credit: @asystemoffields

namespace OMA.FEIR36H1

open OMA.S_wpc_entropy_influence_conjecture Finset Real
open scoped symmDiff

/-! ### Part 1: Core Discrete Fourier, Disjoint Factorization, & `Zprob` Toolkit -/

private noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := (2 : ℝ)⁻¹ ^ n * ∑ x, g x
private noncomputable def chi {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ := ∏ i ∈ S, sgn (x i)
private noncomputable def fh {n : ℕ} (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ := avg (fun x => g x * chi S x)
private noncomputable def di {n : ℕ} (g : (Fin n → Bool) → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  (g (Function.update x i false) - g (Function.update x i true)) / 2
private noncomputable def dirE {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := ∑ i, avg (fun x => di g i x ^ 2)
private def fl {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!(x i))
private noncomputable def Zprob {n : ℕ} (g : (Fin n → Bool) → Bool) : ℝ :=
  ((Finset.univ.filter (fun x : Fin n → Bool => g x = true)).card : ℝ) / (2 : ℝ) ^ n
private noncomputable def entB {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ S : Finset (Fin n), negMulLog (fourier f S ^ 2)
private noncomputable def h2 (q : ℝ) : ℝ := negMulLog q + negMulLog (1 - q)

private lemma bool_inf_eq_true (a b : Bool) : (a ⊓ b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide
private lemma bool_not_true_le_false (h : (true : Bool) ≤ false) : False := Bool.noConfusion (h rfl)
private lemma bool_compl_bne (a b : Bool) : (aᶜ != bᶜ) = (a != b) := by cases a <;> cases b <;> decide
private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]
private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> norm_num [sgn]
private lemma sgn_or (a b : Bool) : sgn (a || b) = (-1 + sgn a + sgn b + sgn a * sgn b) / 2 := by
  cases a <;> cases b <;> norm_num [sgn]

private lemma fl_invol {n : ℕ} (i : Fin n) : Function.Involutive (fun x : Fin n → Bool => fl x i) := by
  intro x; ext j; by_cases hj : j = i <;> simp [fl, hj]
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
private lemma avg_flip {n : ℕ} (i : Fin n) (g : (Fin n → Bool) → ℝ) : avg (fun x => g (fl x i)) = avg g := by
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

private lemma dirE_cons {m : ℕ} (g : (Fin (m + 1) → Bool) → ℝ) :
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    dirE g = (dirE g0 + dirE g1) / 2 + avg (fun y => ((g0 y - g1 y) / 2) ^ 2) := by
  intro g0 g1; unfold dirE; rw [Fin.sum_univ_succ]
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
  simp_rw [htail]; rw [← Finset.sum_div, Finset.sum_add_distrib, h0]; ring

private lemma Zprob_eq_avg {n : ℕ} (g : (Fin n → Bool) → Bool) :
    Zprob g = avg (fun x => if g x then (1 : ℝ) else 0) := by
  unfold Zprob avg; rw [← Finset.sum_boole, inv_pow, div_eq_inv_mul]
private lemma Zprob_nonneg {n : ℕ} (g : (Fin n → Bool) → Bool) : 0 ≤ Zprob g := by
  rw [Zprob_eq_avg]; exact avg_nonneg fun x => by split_ifs <;> norm_num
private lemma Zprob_le_one {n : ℕ} (g : (Fin n → Bool) → Bool) : Zprob g ≤ 1 := by
  calc Zprob g = avg (fun x => if g x then (1 : ℝ) else 0) := Zprob_eq_avg g
    _ ≤ avg (fun _ => 1) := avg_mono fun x => by split_ifs <;> norm_num
    _ = 1 := avg_const 1
private lemma Zprob_compl {n : ℕ} (g : (Fin n → Bool) → Bool) : Zprob (gᶜ) = 1 - Zprob g := by
  calc Zprob (gᶜ) = avg (fun x => if (gᶜ) x then (1 : ℝ) else 0) := Zprob_eq_avg (gᶜ)
    _ = avg (fun x => 1 - if g x then (1 : ℝ) else 0) := congrArg avg (funext fun x => by
        simp only [Pi.compl_apply]
        by_cases hgx : g x = true
        · simp [hgx]
        · have hgf : g x = false := Bool.eq_false_iff.mpr hgx
          simp [hgf])
    _ = avg (fun _ => 1) - avg (fun x => if g x then (1 : ℝ) else 0) := avg_sub _ _
    _ = 1 - Zprob g := by rw [avg_const, ← Zprob_eq_avg]
private lemma Zprob_not {n : ℕ} (g : (Fin n → Bool) → Bool) : Zprob (fun x => !g x) = 1 - Zprob g :=
  Zprob_compl g
private lemma Zprob_mono {n : ℕ} {f g : (Fin n → Bool) → Bool} (h : ∀ x, f x = true → g x = true) :
    Zprob f ≤ Zprob g := by
  rw [Zprob_eq_avg, Zprob_eq_avg]; refine avg_mono fun x => ?_
  by_cases hfx : f x = true <;> [rw [if_pos hfx, if_pos (h x hfx)]; (rw [if_neg hfx]; split_ifs <;> norm_num)]
private lemma Zprob_const_true (n : ℕ) : Zprob (fun _ : Fin n → Bool => true) = 1 := by
  rw [Zprob_eq_avg]; simpa using avg_const (n := n) (1 : ℝ)
private lemma Zprob_eq_zero_iff {n : ℕ} (g : (Fin n → Bool) → Bool) :
    Zprob g = 0 ↔ ∀ x, g x = false := by
  unfold Zprob
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_eq_zero_iff, or_iff_left h2.ne', Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x; cases hx : g x
    · rfl
    · exact (h (Finset.mem_univ x) hx).elim
  · intro h x _ hx; rw [h x] at hx; cases hx
private lemma Zprob_eq_one_iff {n : ℕ} (g : (Fin n → Bool) → Bool) :
    Zprob g = 1 ↔ ∀ x, g x = true := by
  have h := Zprob_eq_zero_iff (fun x => !g x)
  rw [Zprob_not, sub_eq_zero, eq_comm] at h
  rw [h]; constructor <;> intro hx x <;> cases hgx : g x <;> simp_all

private lemma fourier_eq_fh_bool {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = fh (fun x => sgn (f x)) S := by
  unfold S_wpc_entropy_influence_conjecture.fourier fh avg chi; simp only [one_div, inv_pow]
private lemma fourier_empty_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ = 1 - 2 * Zprob f := by
  calc fourier f ∅ = avg (fun x => sgn (f x)) := by
        rw [fourier_eq_fh_bool]; unfold fh; simp only [chi, Finset.prod_empty, mul_one]
    _ = avg (fun x => 1 - 2 * if f x then (1 : ℝ) else 0) := congrArg avg (funext fun x => by
        cases f x <;> norm_num [sgn])
    _ = avg (fun _ => 1) - 2 * avg (fun x => if f x then (1 : ℝ) else 0) := by
        rw [avg_sub, avg_const_mul]
    _ = 1 - 2 * Zprob f := by rw [avg_const, ← Zprob_eq_avg]
private lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  simp_rw [fourier_eq_fh_bool]; rw [parseval]; simp [sgn_sq, avg_const]
private lemma totalInfluence_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) : 0 ≤ totalInfluence f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
private lemma fourier_zero_of_dep {n : ℕ} {W : Finset (Fin n)} {f : (Fin n → Bool) → Bool}
    (hf : ∀ a b, (∀ i ∈ W, a i = b i) → f a = f b) {T : Finset (Fin n)} (hT : ¬T ⊆ W) : fourier f T = 0 := by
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
private lemma entB_const {n : ℕ} (c : Bool) : entB (fun _ : Fin n → Bool => c) = 0 := by
  unfold entB; refine Finset.sum_eq_zero fun T _ => ?_
  rw [fourier_eq_fh_bool]; unfold fh; rw [avg_const_mul, avg_chi]; split_ifs <;> cases c <;> simp [sgn]
private lemma totalInfluence_const {n : ℕ} (c : Bool) : totalInfluence (fun _ : Fin n → Bool => c) = 0 := by
  rw [totalInfluence_eq_sum_piv]; refine Finset.sum_eq_zero fun i _ => ?_; simp [avg]

private lemma avg_mul_disjoint {n : ℕ} {A B : Finset (Fin n)} (hdisj : Disjoint A B)
    {u v : (Fin n → Bool) → ℝ}
    (hu : ∀ a b, (∀ i ∈ A, a i = b i) → u a = u b)
    (hv : ∀ a b, (∀ i ∈ B, a i = b i) → v a = v b) :
    avg (fun x => u x * v x) = avg u * avg v := by
  let mix : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) :=
    fun x y i => if i ∈ A then x i else y i
  have hu_mix : ∀ x y, u (mix x y) = u x := fun x y => hu _ _ fun i hi => by simp [mix, hi]
  have hv_mix : ∀ x y, v (mix x y) = v y := fun x y =>
    hv _ _ fun i hi => by simp [mix, Finset.disjoint_right.mp hdisj hi]
  have hsum : ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.2 =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.1 := by
    refine Finset.sum_bij (fun p _ => (mix p.1 p.2, mix p.2 p.1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p _ q _ heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      apply Prod.ext <;> ext i
      · by_cases hi : i ∈ A
        · simpa [mix, hi] using congrFun h1 i
        · simpa [mix, hi] using congrFun h2 i
      · by_cases hi : i ∈ A
        · simpa [mix, hi] using congrFun h2 i
        · simpa [mix, hi] using congrFun h1 i
    · intro q _
      refine ⟨(mix q.1 q.2, mix q.2 q.1), Finset.mem_univ _, ?_⟩
      apply Prod.ext <;> ext i <;> by_cases hi : i ∈ A <;> simp [mix, hi]
    · intro p _; rw [hu_mix, hv_mix]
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
    unfold avg; rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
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
    ext x; simp only [Pi.inf_apply, bool_inf_eq_true]; cases f x <;> cases g x <;> norm_num
  rw [hpt]
  exact avg_mul_disjoint hdisj (fun a b hab => by rw [hf a b hab]) (fun a b hab => by rw [hg a b hab])

private lemma negMulLog_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a * b) = a * negMulLog b + b * negMulLog a := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [negMulLog]
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp [negMulLog]
    · unfold negMulLog; rw [log_mul ha'.ne' hb'.ne']; ring

private lemma negMulLog_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a + b) ≤ negMulLog a + negMulLog b := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [negMulLog]
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp [negMulLog]
    · unfold negMulLog
      have h1 : log a ≤ log (a + b) := log_le_log ha' (by linarith)
      have h2 : log b ≤ log (a + b) := log_le_log hb' (by linarith)
      nlinarith

private lemma negMulLog_nonneg_of_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ negMulLog u := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp [negMulLog]
  · unfold negMulLog; have := log_nonpos hu0 hu1; nlinarith

private lemma negMulLog_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : negMulLog u ≤ 1 - u := by
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · simp [negMulLog]
  · have h := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hpos) hpos.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hpos.ne'] at h; unfold negMulLog; linarith

private lemma h2_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ h2 q :=
  add_nonneg (negMulLog_nonneg_of_Icc hq0 hq1) (negMulLog_nonneg_of_Icc (by linarith) (by linarith))

private lemma h2_symm (q : ℝ) : h2 (1 - q) = h2 q := by
  unfold h2; rw [sub_sub_cancel]; ring

private lemma h2_zero : h2 0 = 0 := by simp [h2, negMulLog]

private lemma h2_xor_le {q₁ q₂ : ℝ} (h10 : 0 ≤ q₁) (h11 : q₁ ≤ 1) (h20 : 0 ≤ q₂) (h21 : q₂ ≤ 1) :
    h2 (q₁ * q₂ + (1 - q₁) * (1 - q₂)) ≤ h2 q₁ + h2 q₂ := by
  unfold h2
  have hcomp : 1 - (q₁ * q₂ + (1 - q₁) * (1 - q₂)) = q₁ * (1 - q₂) + (1 - q₁) * q₂ := by ring
  rw [hcomp]
  have h1m : 0 ≤ 1 - q₁ := sub_nonneg.mpr h11
  have h2m : 0 ≤ 1 - q₂ := sub_nonneg.mpr h21
  have hle1 := negMulLog_add_le (mul_nonneg h10 h20) (mul_nonneg h1m h2m)
  have hle2 := negMulLog_add_le (mul_nonneg h10 h2m) (mul_nonneg h1m h20)
  rw [negMulLog_mul_nonneg h10 h20, negMulLog_mul_nonneg h1m h2m] at hle1
  rw [negMulLog_mul_nonneg h10 h2m, negMulLog_mul_nonneg h1m h20] at hle2
  linarith

/-! ### Part 2: Hypercube Edge-Isoperimetric Inequality (Harper) -/

private lemma harper_two_pt {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) ≤ log 2 * (a - b) := by
  by_cases ha0 : a = 0
  · have hb : b = 0 := le_antisymm (ha0 ▸ hba) hb0; simp [ha0, hb]
  · have hapos : 0 < a := lt_of_le_of_ne (le_trans hb0 hba) (Ne.symm ha0)
    let h : ℝ → ℝ := fun x => 2 * x * log 2 - (a + x) * log (a + x) + a * log a + x * log x
    suffices hh : h b ≤ 0 by
      have heq : (a + b) * log (2 / (a + b)) - a * log (1 / a) - b * log (1 / b) - log 2 * (a - b) = h b := by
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
        have h' := ((hasDerivAt_id' x).const_mul 2).mul_const (log 2); rwa [mul_one] at h'
      have hd2 : HasDerivAt (fun t => (a + t) * log (a + t)) (log (a + x) + 1) x := by
        have ha_add : HasDerivAt (fun t => a + t) 1 x := by
          have h' := (hasDerivAt_const x a).fun_add (hasDerivAt_id' x); rwa [zero_add] at h'
        have h' := ha_add.fun_mul (ha_add.log haxpos.ne')
        rwa [show 1 * log (a + x) + (a + x) * (1 / (a + x)) = log (a + x) + 1 by field_simp [haxpos.ne']] at h'
      have hd3 : HasDerivAt (fun t => t * log t) (log x + 1) x := by
        have h' := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hxpos.ne')
        rwa [show 1 * log x + x * x⁻¹ = log x + 1 by field_simp [hxpos.ne']] at h'
      have htot := ((hd1.fun_sub hd2).fun_add (hasDerivAt_const x (a * log a))).fun_add hd3
      have hval : 2 * log 2 - (log (a + x) + 1) + 0 + (log x + 1) = log (4 * x / (a + x)) := by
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

private lemma harper_cube : ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    2 * negMulLog (Zprob f) ≤ log 2 * totalInfluence f := by
  intro n; induction n with
  | zero =>
    intro f; rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg]
    have hfun : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    unfold avg dirE; rw [hfun]
    simp only [Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    cases f Fin.elim0 <;> simp [negMulLog]
  | succ n ih =>
    intro f; rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg]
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
    have h2pt : 2 * negMulLog ((p0 + p1) / 2) - (negMulLog p0 + negMulLog p1) ≤ log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, negMulLog x = x * log (1 / x) := fun x => by
        unfold negMulLog; rw [one_div, log_inv]; ring
      have hhalf : 2 * ((p0 + p1) / 2 * log (1 / ((p0 + p1) / 2))) = (p0 + p1) * log (2 / (p0 + p1)) := by
        rw [one_div_div]; ring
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

theorem thm_harper (n : ℕ) (f : (Fin n → Bool) → Bool) :
    let q := min (Zprob f) (1 - Zprob f)
    2 * q * log (1 / q) ≤ log 2 * totalInfluence f := by
  intro q
  have hrew : 2 * q * log (1 / q) = 2 * negMulLog q := by
    unfold negMulLog; rw [one_div, log_inv]; ring
  rw [hrew]
  rcases le_total (Zprob f) (1 - Zprob f) with hle | hge
  · have hq : q = Zprob f := min_eq_left hle
    rw [hq]; exact harper_cube n f
  · have hq : q = 1 - Zprob f := min_eq_right hge
    rw [hq, ← Zprob_compl f, ← totalInfluence_compl f]; exact harper_cube n (fᶜ)

/-! ### Part 3: Finite Conditional Asymmetric Lovász Local Lemma (`1B-Asym`) -/

theorem thm_cond_asym_lll {n N : ℕ} (S : Fin N → Finset (Fin n))
    (E : Fin N → (Fin n → Bool) → Bool) (w : Fin N → ℝ)
    (hE : ∀ e a b, (∀ i ∈ S e, a i = b i) → E e a = E e b)
    (hw : ∀ e, 0 ≤ w e ∧ w e < 1)
    (hlll : ∀ e, Zprob (E e) ≤
      w e * ∏ b ∈ Finset.univ.filter (fun b : Fin N => b ≠ e ∧ S b ∩ S e ≠ ∅), (1 - w b))
    (W : Finset (Fin n)) (T : (Fin n → Bool) → Bool)
    (hT : ∀ a b, (∀ i ∈ W, a i = b i) → T a = T b) :
    let G := (⨆ e, E e)ᶜ
    0 < Zprob G ∧
      (∏ e ∈ Finset.univ.filter (fun e : Fin N => W ∩ S e ≠ ∅), (1 - w e)) * Zprob (T ⊓ G) ≤
        Zprob T * Zprob G := by
  intro G
  let avoid : Finset (Fin N) → (Fin n → Bool) → Bool :=
    fun A y => decide (∀ e ∈ A, E e y = false)
  have havoid_dep : ∀ A a b, (∀ i ∈ A.biUnion S, a i = b i) → avoid A a = avoid A b := by
    intro A a b hab; simp only [avoid]; congr 1
    exact propext ⟨fun h e he => by rw [← hE e a b (fun i hi => hab i (Finset.mem_biUnion.mpr ⟨e, he, hi⟩))]; exact h e he,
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
        have hbot : (⨆ e, E e y) = false := le_antisymm
          (iSup_le fun e => by rw [hall e (Finset.mem_univ e)]) bot_le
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
      simp only [avoid, decide_eq_true_eq] at hy ⊢; exact fun e he => hy e (hAB he)
  have hpeel : ∀ (A₀ D : Finset (Fin N)), Disjoint A₀ D →
      (∀ B, A₀ ⊆ B → B ⊂ A₀ ∪ D → ∀ b ∉ B, Zprob (E b ⊓ avoid B) ≤ w b * Zprob (avoid B)) →
      (∏ b ∈ D, (1 - w b)) * Zprob (avoid A₀) ≤ Zprob (avoid (A₀ ∪ D)) := by
    intro A₀ D
    induction D using Finset.induction_on with
    | empty => intro _ _; simp
    | insert d D' hd ih =>
      intro hdisj hstep
      have hdisj' : Disjoint A₀ D' := Disjoint.mono_right (Finset.subset_insert d D') hdisj
      have hdA₀ : d ∉ A₀ := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self d D')
      have hdB : d ∉ A₀ ∪ D' := by simp [hdA₀, hd]
      have hss : A₀ ∪ D' ⊂ A₀ ∪ insert d D' := by
        rw [Finset.union_insert]; exact Finset.ssubset_insert hdB
      have hsub : ∀ B, A₀ ⊆ B → B ⊂ A₀ ∪ D' → ∀ b ∉ B, Zprob (E b ⊓ avoid B) ≤ w b * Zprob (avoid B) :=
        fun B h1 h2 => hstep B h1 (h2.trans hss)
      have hih := ih hdisj' hsub
      have hd_bd := hstep (A₀ ∪ D') Finset.subset_union_left hss d hdB
      have hsp := havoid_split (A₀ ∪ D') d
      have h1mw : (1 - w d) * Zprob (avoid (A₀ ∪ D')) ≤ Zprob (avoid (insert d (A₀ ∪ D'))) := by linarith
      rw [Finset.prod_insert hd, Finset.union_insert]
      calc (1 - w d) * (∏ b ∈ D', (1 - w b)) * Zprob (avoid A₀)
          = (1 - w d) * ((∏ b ∈ D', (1 - w b)) * Zprob (avoid A₀)) := by ring
        _ ≤ (1 - w d) * Zprob (avoid (A₀ ∪ D')) :=
            mul_le_mul_of_nonneg_left hih (by linarith [(hw d).2])
        _ ≤ Zprob (avoid (insert d (A₀ ∪ D'))) := h1mw
  have hind : ∀ (m : ℕ) (A : Finset (Fin N)), A.card = m →
      0 < Zprob (avoid A) ∧ ∀ e ∉ A, Zprob (E e ⊓ avoid A) ≤ w e * Zprob (avoid A) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hAcard
      have hpos : 0 < Zprob (avoid A) := by
        rcases A.eq_empty_or_nonempty with rfl | ⟨e, he⟩
        · rw [havoid_empty, Zprob_const_true]; norm_num
        · set A' := A.erase e
          have hc' : A'.card < m := by rw [← hAcard]; exact Finset.card_erase_lt_of_mem he
          have ⟨hpos', hbd'⟩ := ih A'.card hc' A' rfl
          have hsp := havoid_split A' e
          rw [Finset.insert_erase he] at hsp
          have hle := hbd' e (Finset.notMem_erase e A)
          have h1 : (1 - w e) * Zprob (avoid A') ≤ Zprob (avoid A) := by linarith
          exact lt_of_lt_of_le (mul_pos (by linarith [(hw e).2]) hpos') h1
      refine ⟨hpos, fun e heA => ?_⟩
      let A₁ := A.filter (fun b => S b ∩ S e ≠ ∅)
      let A₀ := A.filter (fun b => S b ∩ S e = ∅)
      have hU : A₀ ∪ A₁ = A := by
        ext b; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
        by_cases h : S b ∩ S e = ∅ <;> simp [h]
      have hdisj01 : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]; intro b hb0 hb1
        simp only [A₀, A₁, Finset.mem_filter] at hb0 hb1; exact hb1.2 hb0.2
      have hpeel_A : (∏ b ∈ A₁, (1 - w b)) * Zprob (avoid A₀) ≤ Zprob (avoid A) := by
        rw [← hU]
        refine hpeel A₀ A₁ hdisj01 fun B _ hBss b hbB => ?_
        have hBcard : B.card < m := by rw [← hAcard, ← hU]; exact Finset.card_lt_card hBss
        exact (ih B.card hBcard B rfl).2 b hbB
      have hsub : A₁ ⊆ Finset.univ.filter (fun b : Fin N => b ≠ e ∧ S b ∩ S e ≠ ∅) := by
        intro b hb; simp only [A₁, Finset.mem_filter] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, fun h => heA (h ▸ hb.1), hb.2⟩
      have hprod_le :
          (∏ b ∈ Finset.univ.filter (fun b : Fin N => b ≠ e ∧ S b ∩ S e ≠ ∅), (1 - w b)) ≤
            ∏ b ∈ A₁, (1 - w b) := by
        rw [← Finset.prod_sdiff hsub]
        have hle1 : ∏ b ∈ (Finset.univ.filter (fun b : Fin N => b ≠ e ∧ S b ∩ S e ≠ ∅)) \ A₁, (1 - w b) ≤ 1 :=
          Finset.prod_le_one (fun b _ => by linarith [(hw b).2]) (fun b _ => by linarith [(hw b).1])
        have hnn : 0 ≤ ∏ b ∈ A₁, (1 - w b) := Finset.prod_nonneg fun b _ => by linarith [(hw b).2]
        nlinarith
      have hdisj_e : Disjoint (S e) (A₀.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]; intro b hb
        simp only [A₀, Finset.mem_filter] at hb
        rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]; exact hb.2
      have hmono_e : Zprob (E e ⊓ avoid A) ≤ Zprob (E e ⊓ avoid A₀) :=
        Zprob_mono fun y hy => by
          simp only [Pi.inf_apply, bool_inf_eq_true] at hy ⊢
          exact ⟨hy.1, havoid_mono (Finset.filter_subset _ _) y hy.2⟩
      have hprod : Zprob (E e ⊓ avoid A₀) = Zprob (E e) * Zprob (avoid A₀) :=
        Zprob_inf_disjoint hdisj_e (hE e) (havoid_dep A₀)
      have hZe : Zprob (E e) ≤ w e * ∏ b ∈ A₁, (1 - w b) :=
        (hlll e).trans (mul_le_mul_of_nonneg_left hprod_le (hw e).1)
      calc Zprob (E e ⊓ avoid A)
          ≤ Zprob (E e) * Zprob (avoid A₀) := hmono_e.trans_eq hprod
        _ ≤ (w e * ∏ b ∈ A₁, (1 - w b)) * Zprob (avoid A₀) :=
            mul_le_mul_of_nonneg_right hZe (Zprob_nonneg _)
        _ = w e * ((∏ b ∈ A₁, (1 - w b)) * Zprob (avoid A₀)) := by ring
        _ ≤ w e * Zprob (avoid A) := mul_le_mul_of_nonneg_left hpeel_A (hw e).1
  have hG_pos : 0 < Zprob G := by rw [← havoid_univ]; exact (hind N Finset.univ (by simp)).1
  refine ⟨hG_pos, ?_⟩
  let U₁ := Finset.univ.filter (fun e : Fin N => W ∩ S e ≠ ∅)
  let U₀ := Finset.univ.filter (fun e : Fin N => W ∩ S e = ∅)
  have hU : U₀ ∪ U₁ = Finset.univ := by
    ext b; simp only [U₀, U₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : W ∩ S b = ∅ <;> simp [h]
  have hdisj01 : Disjoint U₀ U₁ := by
    rw [Finset.disjoint_left]; intro b hb0 hb1
    simp only [U₀, U₁, Finset.mem_filter] at hb0 hb1; exact hb1.2 hb0.2
  have hpeel_U : (∏ e ∈ U₁, (1 - w e)) * Zprob (avoid U₀) ≤ Zprob G := by
    rw [← havoid_univ, ← hU]
    refine hpeel U₀ U₁ hdisj01 fun B _ _ b hbB => (hind B.card B rfl).2 b hbB
  have hdisj_W : Disjoint W (U₀.biUnion S) := by
    rw [Finset.disjoint_biUnion_right]; intro b hb; simp only [U₀, Finset.mem_filter] at hb
    exact Finset.disjoint_iff_inter_eq_empty.mpr hb.2
  have hmono_T : Zprob (T ⊓ G) ≤ Zprob (T ⊓ avoid U₀) := by
    rw [← havoid_univ]
    exact Zprob_mono fun y hy => by
      simp only [Pi.inf_apply, bool_inf_eq_true] at hy ⊢
      exact ⟨hy.1, havoid_mono (Finset.subset_univ _) y hy.2⟩
  have hprod_T : Zprob (T ⊓ avoid U₀) = Zprob T * Zprob (avoid U₀) :=
    Zprob_inf_disjoint hdisj_W hT (havoid_dep U₀)
  have hprod_nn : 0 ≤ ∏ e ∈ U₁, (1 - w e) :=
    Finset.prod_nonneg fun e _ => by linarith [(hw e).2]
  calc (∏ e ∈ U₁, (1 - w e)) * Zprob (T ⊓ G)
      ≤ (∏ e ∈ U₁, (1 - w e)) * (Zprob T * Zprob (avoid U₀)) :=
        mul_le_mul_of_nonneg_left (hmono_T.trans_eq hprod_T) hprod_nn
    _ = Zprob T * ((∏ e ∈ U₁, (1 - w e)) * Zprob (avoid U₀)) := by ring
    _ ≤ Zprob T * Zprob G := mul_le_mul_of_nonneg_left hpeel_U (Zprob_nonneg _)

/-! ### Part 4: Elementary Grid-Free Analytic Inequalities for `Comp-B2` -/

private lemma log_one_add_ge_div {t : ℝ} (ht : 0 ≤ t) : 2 * t / (2 + t) ≤ log (1 + t) := by
  let g : ℝ → ℝ := fun u => log (1 + u) - 2 * u / (2 + u)
  have hg0 : g 0 = 0 := by simp [g]
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    have h1 : ContinuousOn (fun u : ℝ => log (1 + u)) (Set.Icc 0 t) :=
      (continuousOn_const.add continuousOn_id).log fun u hu => by change 1 + u ≠ 0; linarith [hu.1]
    have h2 : ContinuousOn (fun u : ℝ => 2 * u / (2 + u)) (Set.Icc 0 t) :=
      (continuousOn_const.mul continuousOn_id).div (continuousOn_const.add continuousOn_id)
        fun u hu => by change 2 + u ≠ 0; linarith [hu.1]
    exact h1.sub h2
  have hderiv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt g (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hu2 : 0 < 2 + u := by linarith [hu.1]
    have hd1 : HasDerivAt (fun s => log (1 + s)) (1 / (1 + u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).log hu1.ne'
      rwa [zero_add] at h
    have hd2 : HasDerivAt (fun s => 2 * s / (2 + s)) (4 / (2 + u) ^ 2) u := by
      have ha : HasDerivAt (fun s => 2 * s) 2 u := by
        have h := (hasDerivAt_id' u).const_mul (2 : ℝ); rwa [mul_one] at h
      have hb : HasDerivAt (fun s => 2 + s) 1 u := by
        have h := (hasDerivAt_const u (2 : ℝ)).fun_add (hasDerivAt_id' u); rwa [zero_add] at h
      have h := ha.div hb hu2.ne'
      rwa [show (2 * (2 + u) - 2 * u * 1) / (2 + u) ^ 2 = 4 / (2 + u) ^ 2 by ring] at h
    have htot := hd1.fun_sub hd2
    have hval : 1 / (1 + u) - 4 / (2 + u) ^ 2 = u ^ 2 / ((1 + u) * (2 + u) ^ 2) := by
      field_simp [hu1.ne', hu2.ne']; ring
    rwa [hval] at htot
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]
      exact div_nonneg (sq_nonneg u) (mul_nonneg (by linarith [hu.1]) (sq_nonneg _))
  have hge := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  rw [hg0] at hge; dsimp [g] at hge; linarith

private noncomputable def Gxy (x y : ℝ) : ℝ :=
  (1 + x + y) * log (1 + x + y) - (1 + x) * log (1 + x) - (1 + y) * log (1 + y)

private lemma Gxy_hasDerivAt_x {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (fun u => Gxy u y) (log (1 + y / (1 + x))) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hxy : 0 < 1 + x + y := by linarith
  have ha1 : HasDerivAt (fun u => 1 + u + y) 1 x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).fun_add (hasDerivAt_const x y)
    rwa [zero_add, add_zero] at h
  have hd1 : HasDerivAt (fun u => (1 + u + y) * log (1 + u + y)) (log (1 + x + y) + 1) x := by
    have h := ha1.fun_mul (ha1.log hxy.ne')
    rwa [show 1 * log (1 + x + y) + (1 + x + y) * (1 / (1 + x + y)) = log (1 + x + y) + 1 by
      field_simp [hxy.ne']] at h
  have ha2 : HasDerivAt (fun u => 1 + u) 1 x := by
    have h := (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x); rwa [zero_add] at h
  have hd2 : HasDerivAt (fun u => (1 + u) * log (1 + u)) (log (1 + x) + 1) x := by
    have h := ha2.fun_mul (ha2.log hx1.ne')
    rwa [show 1 * log (1 + x) + (1 + x) * (1 / (1 + x)) = log (1 + x) + 1 by field_simp [hx1.ne']] at h
  have htot := (hd1.fun_sub hd2).fun_sub (hasDerivAt_const x ((1 + y) * log (1 + y)))
  have hval : log (1 + x + y) + 1 - (log (1 + x) + 1) - 0 = log (1 + y / (1 + x)) := by
    rw [show 1 + y / (1 + x) = (1 + x + y) / (1 + x) by field_simp [hx1.ne'],
      log_div hxy.ne' hx1.ne']; ring
  rwa [hval] at htot

private lemma Gxy_ge_frac {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * x * y / (2 + x + y) ≤ Gxy x y := by
  let h : ℝ → ℝ := fun u => Gxy u y - 2 * u * y / (2 + u + y)
  have hh0 : h 0 = 0 := by simp [h, Gxy]
  have hcont : ContinuousOn h (Set.Icc 0 x) := by
    have hG : ContinuousOn (fun u => Gxy u y) (Set.Icc 0 x) :=
      ((Real.continuous_mul_log.continuousOn.comp
        ((continuousOn_const.add continuousOn_id).add continuousOn_const) (fun _ _ => Set.mem_univ _)).sub
        (Real.continuous_mul_log.continuousOn.comp
          (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _))).sub continuousOn_const
    have hf : ContinuousOn (fun u => 2 * u * y / (2 + u + y)) (Set.Icc 0 x) :=
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).div
        ((continuousOn_const.add continuousOn_id).add continuousOn_const) fun u hu => by linarith [hu.1]
    exact hG.sub hf
  have hderiv : ∀ u ∈ Set.Ioo 0 x,
      HasDerivAt h (log (1 + y / (1 + u)) - 2 * y * (2 + y) / (2 + u + y) ^ 2) u := by
    intro u hu; have hdu : 0 < 2 + u + y := by linarith [hu.1]
    have hd1 := Gxy_hasDerivAt_x hu.1.le hy
    have hd2 : HasDerivAt (fun s => 2 * s * y / (2 + s + y)) (2 * y * (2 + y) / (2 + u + y) ^ 2) u := by
      have ha : HasDerivAt (fun s => 2 * s * y) (2 * y) u := by
        have h' := ((hasDerivAt_id' u).const_mul (2 : ℝ)).mul_const y; rwa [mul_one] at h'
      have hb : HasDerivAt (fun s => 2 + s + y) 1 u := by
        have h' := ((hasDerivAt_const u (2 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add (hasDerivAt_const u y)
        rwa [zero_add, add_zero] at h'
      have h' := ha.div hb hdu.ne'
      rwa [show (2 * y * (2 + u + y) - 2 * u * y * 1) / (2 + u + y) ^ 2 =
        2 * y * (2 + y) / (2 + u + y) ^ 2 by ring] at h'
    exact hd1.fun_sub hd2
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]
      have hu1 : 0 < 1 + u := by linarith [hu.1]
      have hlog := log_one_add_ge_div (div_nonneg hy hu1.le)
      have heq : 2 * (y / (1 + u)) / (2 + y / (1 + u)) = 2 * y / (2 + 2 * u + y) := by
        have hden : 2 + 2 * u + y ≠ 0 := by linarith [hu.1]
        field_simp [hu1.ne', hden]
      rw [heq] at hlog
      have hcmp : 2 * y * (2 + y) / (2 + u + y) ^ 2 ≤ 2 * y / (2 + 2 * u + y) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith [hu.1])) (by linarith [hu.1])]
        nlinarith [sq_nonneg u]
      linarith
  have hge := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rw [hh0] at hge; dsimp [h] at hge; linarith

private lemma Gxy_ge_xlog {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * log (1 + y / (1 + x)) ≤ Gxy x y := by
  let h : ℝ → ℝ := fun u => Gxy u y - u * log (1 + y / (1 + u))
  have hh0 : h 0 = 0 := by simp [h, Gxy]
  have hcont : ContinuousOn h (Set.Icc 0 x) := by
    have hG : ContinuousOn (fun u => Gxy u y) (Set.Icc 0 x) :=
      ((Real.continuous_mul_log.continuousOn.comp
        ((continuousOn_const.add continuousOn_id).add continuousOn_const) (fun _ _ => Set.mem_univ _)).sub
        (Real.continuous_mul_log.continuousOn.comp
          (continuousOn_const.add continuousOn_id) (fun _ _ => Set.mem_univ _))).sub continuousOn_const
    have hlog : ContinuousOn (fun u => log (1 + y / (1 + u))) (Set.Icc 0 x) :=
      (continuousOn_const.add (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => by change 1 + u ≠ 0; linarith [hu.1])).log fun u hu => by
          change 1 + y / (1 + u) ≠ 0
          have : 0 ≤ y / (1 + u) := div_nonneg hy (by linarith [hu.1]); linarith
    exact hG.sub (continuousOn_id.mul hlog)
  have hderiv : ∀ u ∈ Set.Ioo 0 x, HasDerivAt h (u * y / ((1 + u) * (1 + u + y))) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith [hu.1]
    have huy : 0 < 1 + u + y := by linarith [hu.1]
    have hd1 := Gxy_hasDerivAt_x hu.1.le hy
    have harg : HasDerivAt (fun s => 1 + y / (1 + s)) (-y / (1 + u) ^ 2) u := by
      have ha : HasDerivAt (fun s => 1 + s) 1 u := by
        have h' := (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u); rwa [zero_add] at h'
      have hdiv := (hasDerivAt_const u y).div ha hu1.ne'
      have hadd := (hasDerivAt_const u (1 : ℝ)).fun_add hdiv
      rwa [show 0 + (0 * (1 + u) - y * 1) / (1 + u) ^ 2 = -y / (1 + u) ^ 2 by ring] at hadd
    have hpos_arg : 1 + y / (1 + u) ≠ 0 := by
      have : 0 ≤ y / (1 + u) := div_nonneg hy hu1.le; linarith
    have hd2 : HasDerivAt (fun s => s * log (1 + y / (1 + s)))
        (log (1 + y / (1 + u)) - u * y / ((1 + u) * (1 + u + y))) u := by
      have h' := (hasDerivAt_id' u).fun_mul (harg.log hpos_arg)
      have heq : 1 * log (1 + y / (1 + u)) + u * (-y / (1 + u) ^ 2 / (1 + y / (1 + u))) =
          log (1 + y / (1 + u)) - u * y / ((1 + u) * (1 + u + y)) := by
        have hrew : 1 + y / (1 + u) = (1 + u + y) / (1 + u) := by field_simp [hu1.ne']
        rw [hrew]; field_simp [hu1.ne', huy.ne']; ring
      rwa [heq] at h'
    have htot := hd1.fun_sub hd2
    rwa [show log (1 + y / (1 + u)) - (log (1 + y / (1 + u)) - u * y / ((1 + u) * (1 + u + y))) =
      u * y / ((1 + u) * (1 + u + y)) by ring] at htot
  have hmono : MonotoneOn h (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]
      exact div_nonneg (mul_nonneg hu.1.le hy) (mul_nonneg (by linarith [hu.1]) (by linarith [hu.1]))
  have hge := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rw [hh0] at hge; dsimp [h] at hge; linarith

private lemma Phi_eq_Gxy {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h11 : q₁ < 1) (h20 : 0 < q₂) (h21 : q₂ < 1) :
    let x := q₁ / (1 - q₁)
    let y := q₂ / (1 - q₂)
    (1 + x) * (1 + y) * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) = Gxy x y := by
  intro x y
  have h1m : 0 < 1 - q₁ := by linarith
  have h2m : 0 < 1 - q₂ := by linarith
  have hx : 0 < x := div_pos h10 h1m
  have hy : 0 < y := div_pos h20 h2m
  have hx1 : 1 + x = 1 / (1 - q₁) := by dsimp [x]; field_simp [h1m.ne']; ring
  have hy1 : 1 + y = 1 / (1 - q₂) := by dsimp [y]; field_simp [h2m.ne']; ring
  have hq1 : q₁ = x / (1 + x) := by rw [hx1]; dsimp [x]; field_simp [h1m.ne']
  have hq2 : q₂ = y / (1 + y) := by rw [hy1]; dsimp [y]; field_simp [h2m.ne']
  have h1q1 : 1 - q₁ = 1 / (1 + x) := by rw [hx1]; field_simp [h1m.ne']
  have h1q2 : 1 - q₂ = 1 / (1 + y) := by rw [hy1]; field_simp [h2m.ne']
  have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + y := by linarith
  have h1xy : 0 < 1 + x + y := by linarith
  have hq12 : q₁ * q₂ = x * y / ((1 + x) * (1 + y)) := by rw [hq1, hq2, div_mul_div_comm]
  have h1q12 : 1 - q₁ * q₂ = (1 + x + y) / ((1 + x) * (1 + y)) := by
    rw [hq12]; field_simp [h1x.ne', h1y.ne']; ring
  unfold h2 negMulLog Gxy
  rw [h1q12, hq12, h1q1, h1q2, hq1, hq2]
  rw [log_div hx.ne' h1x.ne', log_div (by norm_num) h1x.ne', log_one, zero_sub,
    log_div hy.ne' h1y.ne', log_div (by norm_num) h1y.ne', log_one, zero_sub,
    log_div (mul_pos hx hy).ne' (mul_pos h1x h1y).ne', log_mul hx.ne' hy.ne', log_mul h1x.ne' h1y.ne',
    log_div h1xy.ne' (mul_pos h1x h1y).ne', log_mul h1x.ne' h1y.ne']
  field_simp [h1x.ne', h1y.ne']; ring

private lemma delta_spec_le {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h11 : q₁ < 1) (h20 : 0 < q₂) (h21 : q₂ < 1) :
    4 * q₁ * (1 - q₁) * negMulLog (q₂ ^ 2) + 4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) +
      16 * q₁ * (1 - q₁) * q₂ * (1 - q₂) * negMulLog (1 / 4) ≤
      (16 + 16 * log 2) * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) := by
  set x := q₁ / (1 - q₁); set y := q₂ / (1 - q₂)
  have h1m : 0 < 1 - q₁ := by linarith
  have h2m : 0 < 1 - q₂ := by linarith
  have hx : 0 < x := div_pos h10 h1m
  have hy : 0 < y := div_pos h20 h2m
  have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + y := by linarith
  have hPhi := Phi_eq_Gxy h10 h11 h20 h21
  have hxy_pos : 0 < (1 + x) * (1 + y) := mul_pos h1x h1y
  suffices hmul :
      (1 + x) * (1 + y) *
        (4 * q₁ * (1 - q₁) * negMulLog (q₂ ^ 2) + 4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) +
          16 * q₁ * (1 - q₁) * q₂ * (1 - q₂) * negMulLog (1 / 4)) ≤
      (16 + 16 * log 2) * Gxy x y by
    rw [← hPhi] at hmul; nlinarith
  have hq1 : q₁ = x / (1 + x) := by dsimp [x]; field_simp [h1m.ne']; ring
  have hq2 : q₂ = y / (1 + y) := by dsimp [y]; field_simp [h2m.ne']; ring
  have h1q1 : 1 - q₁ = 1 / (1 + x) := by dsimp [x]; field_simp [h1m.ne']; ring
  have h1q2 : 1 - q₂ = 1 / (1 + y) := by dsimp [y]; field_simp [h2m.ne']; ring
  have hnml_q1 : negMulLog (q₁ ^ 2) = 2 * q₁ ^ 2 * log (1 + 1 / x) := by
    unfold negMulLog; rw [log_pow, hq1, log_div hx.ne' h1x.ne',
      show 1 + 1 / x = (1 + x) / x by field_simp [hx.ne']; ring, log_div h1x.ne' hx.ne']; push_cast; ring
  have hnml_q2 : negMulLog (q₂ ^ 2) = 2 * q₂ ^ 2 * log (1 + 1 / y) := by
    unfold negMulLog; rw [log_pow, hq2, log_div hy.ne' h1y.ne',
      show 1 + 1 / y = (1 + y) / y by field_simp [hy.ne']; ring, log_div h1y.ne' hy.ne']; push_cast; ring
  have hnml_4 : negMulLog (1 / 4) = log 2 / 2 := by
    unfold negMulLog; rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have hlhs_eq :
      (1 + x) * (1 + y) *
        (4 * q₁ * (1 - q₁) * negMulLog (q₂ ^ 2) + 4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) +
          16 * q₁ * (1 - q₁) * q₂ * (1 - q₂) * negMulLog (1 / 4)) =
      8 * x * y / ((1 + x) * (1 + y)) * (y * log (1 + 1 / y) + x * log (1 + 1 / x) + log 2) := by
    rw [hnml_q1, hnml_q2, hnml_4, h1q1, h1q2, hq1, hq2]
    field_simp [h1x.ne', h1y.ne']; ring
  rw [hlhs_eq]
  have hlogx : x * log (1 + 1 / x) ≤ 1 := by
    have h := log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
    have hmul := mul_le_mul_of_nonneg_left h hx.le
    rw [show x * (1 + 1 / x - 1) = 1 by field_simp [hx.ne']; ring] at hmul; exact hmul
  have hlogy : y * log (1 + 1 / y) ≤ 1 := by
    have h := log_le_sub_one_of_pos (show 0 < 1 + 1 / y by positivity)
    have hmul := mul_le_mul_of_nonneg_left h hy.le
    rw [show y * (1 + 1 / y - 1) = 1 by field_simp [hy.ne']; ring] at hmul; exact hmul
  have hstep1 : 8 * x * y / ((1 + x) * (1 + y)) * (y * log (1 + 1 / y) + x * log (1 + 1 / x) + log 2) ≤
      (16 + 16 * log 2) * (x * y / ((1 + x) * (1 + y))) := by
    have hnn : 0 ≤ 8 * x * y / ((1 + x) * (1 + y)) := by positivity
    have hle : y * log (1 + 1 / y) + x * log (1 + 1 / x) + log 2 ≤ 2 + 2 * log 2 := by
      linarith [log_pos one_lt_two]
    calc 8 * x * y / ((1 + x) * (1 + y)) * (y * log (1 + 1 / y) + x * log (1 + 1 / x) + log 2)
        ≤ 8 * x * y / ((1 + x) * (1 + y)) * (2 + 2 * log 2) := mul_le_mul_of_nonneg_left hle hnn
      _ = (16 + 16 * log 2) * (x * y / ((1 + x) * (1 + y))) := by ring
  have hstep2 : x * y / ((1 + x) * (1 + y)) ≤ 2 * x * y / (2 + x + y) := by
    rw [div_le_div_iff₀ hxy_pos (by linarith)]
    nlinarith [mul_pos hx hy]
  have hG := Gxy_ge_frac hx.le hy.le
  have hC : 0 ≤ 16 + 16 * log 2 := by linarith [log_pos one_lt_two]
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hG) hC)

private noncomputable def fAux (v : ℝ) : ℝ := v - negMulLog (1 - v)

private lemma fAux_eq (v : ℝ) : fAux v = v + (1 - v) * log (1 - v) := by
  unfold fAux negMulLog; ring

private lemma fAux_continuous : Continuous fAux := by
  have heq : fAux = fun v => v + (1 - v) * log (1 - v) := funext fAux_eq
  rw [heq]; exact continuous_id.add (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

private lemma fAux_hasDerivAt {v : ℝ} (hv : v < 1) : HasDerivAt fAux (-log (1 - v)) v := by
  have h1v : 0 < 1 - v := by linarith
  have ha : HasDerivAt (fun s => 1 - s) (-1) v := by
    have h := (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id' v); rwa [zero_sub] at h
  have hd : HasDerivAt (fun s => (1 - s) * log (1 - s)) (-log (1 - v) - 1) v := by
    have h := ha.fun_mul (ha.log h1v.ne')
    rwa [show (-1) * log (1 - v) + (1 - v) * ((-1) / (1 - v)) = -log (1 - v) - 1 by
      field_simp [h1v.ne']; ring] at h
  have heq : fAux = fun s => s + (1 - s) * log (1 - s) := funext fAux_eq
  rw [heq]; have h := (hasDerivAt_id' v).fun_add hd
  rwa [show 1 + (-log (1 - v) - 1) = -log (1 - v) by ring] at h

private lemma fAux_mono : MonotoneOn fAux (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) fAux_continuous.continuousOn ?_ ?_
  · intro v hv; rw [interior_Icc] at hv; exact (fAux_hasDerivAt hv.2).differentiableAt.differentiableWithinAt
  · intro v hv; rw [interior_Icc] at hv; rw [(fAux_hasDerivAt hv.2).deriv]
    linarith [log_nonpos (show 0 ≤ 1 - v by linarith [hv.2]) (show 1 - v ≤ 1 by linarith [hv.1])]

private lemma fAux_le_sq {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : fAux v ≤ v ^ 2 := by
  rcases eq_or_lt_of_le hv1 with rfl | hv1'
  · simp [fAux, negMulLog]
  · have h1v : 0 < 1 - v := by linarith
    have hlog := log_le_sub_one_of_pos h1v
    have hmul := mul_le_mul_of_nonneg_left hlog h1v.le
    unfold fAux negMulLog; nlinarith

private lemma fAux_sub_le {q v : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    q * fAux v - fAux (q * v) ≤ v ^ 2 * negMulLog (1 - q) := by
  rcases eq_or_lt_of_le hv0 with rfl | hvpos
  · simp [fAux, negMulLog]
  · rcases eq_or_lt_of_le hv1 with rfl | hvlt1
    · simp [fAux, negMulLog]
    · let ψ : ℝ → ℝ := fun t =>
        t * q * (-log (1 - t) + log (1 - q * t)) - 2 * (q * fAux t - fAux (q * t))
      let ψ' : ℝ → ℝ := fun t =>
        t * q * (1 / (1 - t) - q / (1 - q * t)) - q * (-log (1 - t) + log (1 - q * t))
      have hψ_nonneg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ ψ t := by
        intro t ht
        have hψ'_t : ∀ s ∈ Set.Icc (0 : ℝ) t, 0 ≤ ψ' s := by
          intro s hs
          have hcont : ContinuousOn ψ' (Set.Icc 0 s) := by
            have hc1 : ContinuousOn (fun u => 1 / (1 - u)) (Set.Icc 0 s) :=
              continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun u hu => by
                change 1 - u ≠ 0; linarith [hu.2, hs.2, ht.2]
            have hc2 : ContinuousOn (fun u => q / (1 - q * u)) (Set.Icc 0 s) :=
              continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
                fun u hu => by change 1 - q * u ≠ 0; nlinarith [hu.1, hu.2, hs.2, ht.2]
            have hl1 : ContinuousOn (fun u => -log (1 - u)) (Set.Icc 0 s) :=
              ((continuousOn_const.sub continuousOn_id).log fun u hu => by
                change 1 - u ≠ 0; linarith [hu.2, hs.2, ht.2]).neg
            have hl2 : ContinuousOn (fun u => log (1 - q * u)) (Set.Icc 0 s) :=
              (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
                fun u hu => by change 1 - q * u ≠ 0; nlinarith [hu.1, hu.2, hs.2, ht.2]
            exact ((continuousOn_id.mul continuousOn_const).mul (hc1.sub hc2)).sub
              (continuousOn_const.mul (hl1.add hl2))
          have hder : ∀ u ∈ Set.Ioo 0 s,
              HasDerivAt ψ' (u * q * (1 / (1 - u) ^ 2 - q ^ 2 / (1 - q * u) ^ 2)) u := by
            intro u hu
            have h1u : 0 < 1 - u := by linarith [hu.2, hs.2, ht.2]
            have h1qu : 0 < 1 - q * u := by nlinarith [hu.1, hu.2, hs.2, ht.2]
            have ha1 : HasDerivAt (fun r => 1 - r) (-1) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u); rwa [zero_sub] at h
            have ha2 : HasDerivAt (fun r => 1 - q * r) (-q) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul q)
              rwa [mul_one, zero_sub] at h
            have hd1 : HasDerivAt (fun r => 1 / (1 - r)) (1 / (1 - u) ^ 2) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).div ha1 h1u.ne'
              rwa [show (0 * (1 - u) - 1 * (-1)) / (1 - u) ^ 2 = 1 / (1 - u) ^ 2 by ring] at h
            have hd2 : HasDerivAt (fun r => q / (1 - q * r)) (q ^ 2 / (1 - q * u) ^ 2) u := by
              have h := (hasDerivAt_const u q).div ha2 h1qu.ne'
              rwa [show (0 * (1 - q * u) - q * (-q)) / (1 - q * u) ^ 2 = q ^ 2 / (1 - q * u) ^ 2 by ring] at h
            have hdl1 : HasDerivAt (fun r => -log (1 - r)) (1 / (1 - u)) u := by
              have h := (ha1.log h1u.ne').neg
              rwa [show -((-1) / (1 - u)) = 1 / (1 - u) by ring] at h
            have hdl2 : HasDerivAt (fun r => log (1 - q * r)) (-q / (1 - q * u)) u := ha2.log h1qu.ne'
            have huq : HasDerivAt (fun r => r * q) q u := by
              have h := (hasDerivAt_id' u).mul_const q; rwa [one_mul] at h
            have htot := (huq.fun_mul (hd1.fun_sub hd2)).fun_sub ((hdl1.fun_add hdl2).const_mul q)
            have hval : q * (1 / (1 - u) - q / (1 - q * u)) +
                u * q * (1 / (1 - u) ^ 2 - q ^ 2 / (1 - q * u) ^ 2) -
                q * (1 / (1 - u) + -q / (1 - q * u)) =
                u * q * (1 / (1 - u) ^ 2 - q ^ 2 / (1 - q * u) ^ 2) := by ring
            rwa [hval] at htot
          have hmono : MonotoneOn ψ' (Set.Icc 0 s) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hcont ?_ ?_
            · intro u hu; rw [interior_Icc] at hu; exact (hder u hu).differentiableAt.differentiableWithinAt
            · intro u hu; rw [interior_Icc] at hu; rw [(hder u hu).deriv]
              have h1u : 0 < 1 - u := by linarith [hu.2, hs.2, ht.2]
              have h1qu : 0 < 1 - q * u := by nlinarith [hu.1, hu.2, hs.2, ht.2]
              have hdiff : 0 ≤ 1 / (1 - u) ^ 2 - q ^ 2 / (1 - q * u) ^ 2 := by
                rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos h1qu) (sq_pos_of_pos h1u)]
                have hfac : (1 - q * u) ^ 2 - q ^ 2 * (1 - u) ^ 2 =
                    (1 - q) * ((1 - q * u) + q * (1 - u)) := by ring
                have hpos_fac : 0 ≤ (1 - q) * ((1 - q * u) + q * (1 - u)) :=
                  mul_nonneg (by linarith) (by nlinarith)
                linarith
              exact mul_nonneg (mul_nonneg hu.1.le hq0.le) hdiff
          have h0 : ψ' 0 = 0 := by simp [ψ']
          rw [← h0]; exact hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
        have hcont : ContinuousOn ψ (Set.Icc 0 t) := by
          have hl1 : ContinuousOn (fun s => -log (1 - s)) (Set.Icc 0 t) :=
            ((continuousOn_const.sub continuousOn_id).log fun s hs => by
              change 1 - s ≠ 0; linarith [hs.2, ht.2]).neg
          have hl2 : ContinuousOn (fun s => log (1 - q * s)) (Set.Icc 0 t) :=
            (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
              fun s hs => by change 1 - q * s ≠ 0; nlinarith [hs.1, hs.2, ht.2]
          have hf1 : ContinuousOn fAux (Set.Icc 0 t) := fAux_continuous.continuousOn
          have hf2 : ContinuousOn (fun s => fAux (q * s)) (Set.Icc 0 t) :=
            fAux_continuous.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun _ _ => Set.mem_univ _
          exact ((continuousOn_id.mul continuousOn_const).mul (hl1.add hl2)).sub
            (continuousOn_const.mul ((continuousOn_const.mul hf1).sub hf2))
        have hder : ∀ s ∈ Set.Ioo 0 t, HasDerivAt ψ (ψ' s) s := by
          intro s hs
          have h1s : 0 < 1 - s := by linarith [hs.2, ht.2]
          have h1qs : 0 < 1 - q * s := by nlinarith [hs.1, hs.2, ht.2]
          have ha1 : HasDerivAt (fun u => 1 - u) (-1) s := by
            have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s); rwa [zero_sub] at h
          have ha2 : HasDerivAt (fun u => 1 - q * u) (-q) s := by
            have h := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul q)
            rwa [mul_one, zero_sub] at h
          have hdl1 : HasDerivAt (fun u => -log (1 - u)) (1 / (1 - s)) s := by
            have h := (ha1.log h1s.ne').neg
            rwa [show -((-1) / (1 - s)) = 1 / (1 - s) by ring] at h
          have hdl2 : HasDerivAt (fun u => log (1 - q * u)) (-q / (1 - q * s)) s := ha2.log h1qs.ne'
          have hsq : HasDerivAt (fun u => u * q) q s := by
            have h := (hasDerivAt_id' s).mul_const q; rwa [one_mul] at h
          have hdf1 : HasDerivAt fAux (-log (1 - s)) s := fAux_hasDerivAt (by linarith [hs.2, ht.2])
          have hdf2 : HasDerivAt (fun u => fAux (q * u)) (-q * log (1 - q * s)) s := by
            have hmul : HasDerivAt (fun u => q * u) q s := by
              have h := (hasDerivAt_id' s).const_mul q; rwa [mul_one] at h
            have h := (fAux_hasDerivAt (show q * s < 1 by linarith)).comp s hmul
            rwa [show -log (1 - q * s) * q = -q * log (1 - q * s) by ring] at h
          have htot := (hsq.fun_mul (hdl1.fun_add hdl2)).fun_sub
            (((hdf1.const_mul q).fun_sub hdf2).const_mul 2)
          have hval : q * (-log (1 - s) + log (1 - q * s)) +
              s * q * (1 / (1 - s) + -q / (1 - q * s)) -
              2 * (q * -log (1 - s) - -q * log (1 - q * s)) = ψ' s := by dsimp [ψ']; ring
          rwa [hval] at htot
        have hmono : MonotoneOn ψ (Set.Icc 0 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
          · intro s hs; rw [interior_Icc] at hs; exact (hder s hs).differentiableAt.differentiableWithinAt
          · intro s hs; rw [interior_Icc] at hs; rw [(hder s hs).deriv]
            exact hψ'_t s ⟨hs.1.le, hs.2.le⟩
        have h0 : ψ 0 = 0 := by simp [ψ, fAux, negMulLog]
        rw [← h0]; exact hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
      let H : ℝ → ℝ := fun t => (q * fAux t - fAux (q * t)) / t ^ 2
      have hcontH : ContinuousOn H (Set.Icc v 1) :=
        ((continuousOn_const.mul fAux_continuous.continuousOn).sub
          (fAux_continuous.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun _ _ => Set.mem_univ _)).div
          (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1])
      have hderH : ∀ t ∈ Set.Ioo v 1, HasDerivAt H (ψ t / t ^ 3) t := by
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h1qt : 0 < 1 - q * t := by nlinarith [ht.1, ht.2]
        have hdf1 : HasDerivAt fAux (-log (1 - t)) t := fAux_hasDerivAt ht.2
        have hdf2 : HasDerivAt (fun u => fAux (q * u)) (-q * log (1 - q * t)) t := by
          have hmul : HasDerivAt (fun u => q * u) q t := by
            have h := (hasDerivAt_id' t).const_mul q; rwa [mul_one] at h
          have h := (fAux_hasDerivAt (show q * t < 1 by linarith)).comp t hmul
          rwa [show -log (1 - q * t) * q = -q * log (1 - q * t) by ring] at h
        have hnum := (hdf1.const_mul q).fun_sub hdf2
        have hden : HasDerivAt (fun u => u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        have hq' := hnum.div hden (pow_ne_zero 2 ht0.ne')
        have hval : ((q * -log (1 - t) - -q * log (1 - q * t)) * t ^ 2 -
            (q * fAux t - fAux (q * t)) * (2 * t)) / (t ^ 2) ^ 2 = ψ t / t ^ 3 := by
          dsimp [ψ]; field_simp [ht0.ne']; ring
        rwa [hval] at hq'
      have hmonoH : MonotoneOn H (Set.Icc v 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc v 1) hcontH ?_ ?_
        · intro t ht; rw [interior_Icc] at ht; exact (hderH t ht).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht; rw [(hderH t ht).deriv]
          exact div_nonneg (hψ_nonneg t ⟨by linarith [ht.1], ht.2⟩) (pow_nonneg (by linarith [ht.1]) 3)
      have hle := hmonoH ⟨le_rfl, hvlt1.le⟩ ⟨hvlt1.le, le_rfl⟩ hvlt1.le
      have hH1 : H 1 = negMulLog (1 - q) := by simp [H, fAux, negMulLog]
      rw [hH1] at hle; dsimp [H] at hle
      linarith [(div_le_iff₀ (sq_pos_of_pos hvpos)).mp hle]

private lemma delta_zero_le_of_le {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h12 : q₁ ≤ q₂) (h21 : q₂ < 1) :
    negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
      q₁ * negMulLog ((2 * q₂ - 1) ^ 2) ≤ 10 * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) := by
  have h11 : q₁ < 1 := lt_of_le_of_lt h12 h21
  have h20 : 0 < q₂ := lt_of_lt_of_le h10 h12
  set V₁ := 4 * q₁ * (1 - q₁)
  set V₂ := 4 * q₂ * (1 - q₂)
  set V := 4 * (q₁ * q₂) * (1 - q₁ * q₂)
  have hV1_0 : 0 ≤ V₁ := by nlinarith
  have hV1_1 : V₁ ≤ 1 := by nlinarith [sq_nonneg (2 * q₁ - 1)]
  have hV2_0 : 0 ≤ V₂ := by nlinarith
  have hV2_1 : V₂ ≤ 1 := by nlinarith [sq_nonneg (2 * q₂ - 1)]
  have hV_0 : 0 ≤ V := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10.le h20.le))
    (by nlinarith only [h10, h11, h20, h21])
  have hV_1 : V ≤ 1 := by
    have : 1 - V = (2 * (q₁ * q₂) - 1) ^ 2 := by dsimp [V]; ring
    nlinarith only [this, sq_nonneg (2 * (q₁ * q₂) - 1)]
  have h1V1 : (2 * q₁ - 1) ^ 2 = 1 - V₁ := by dsimp [V₁]; ring
  have h1V2 : (2 * q₂ - 1) ^ 2 = 1 - V₂ := by dsimp [V₂]; ring
  have h1V : (2 * (q₁ * q₂) - 1) ^ 2 = 1 - V := by dsimp [V]; ring
  have hrew : negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
      q₁ * negMulLog ((2 * q₂ - 1) ^ 2) =
      (V - q₂ * V₁ - q₁ * V₂) + q₂ * fAux V₁ + q₁ * fAux V₂ - fAux V := by
    rw [h1V, h1V1, h1V2]; unfold fAux; ring
  have hVsub : V - q₂ * V₁ - q₁ * V₂ ≤ 0 := by
    have heq : V - q₂ * V₁ - q₁ * V₂ = -4 * q₁ * q₂ * (1 - q₁) * (1 - q₂) := by dsimp [V, V₁, V₂]; ring
    rw [heq]
    have hnn : 0 ≤ 4 * q₁ * q₂ * (1 - q₁) * (1 - q₂) := by positivity
    linarith only [hnn]
  have hq2V1_le : q₂ * V₁ ≤ V := by
    have heq : V - q₂ * V₁ = 4 * q₁ ^ 2 * q₂ * (1 - q₂) := by dsimp [V, V₁]; ring
    have hnn : 0 ≤ 4 * q₁ ^ 2 * q₂ * (1 - q₂) := by positivity
    linarith only [heq, hnn]
  have hf_mono : fAux (q₂ * V₁) ≤ fAux V :=
    fAux_mono ⟨mul_nonneg h20.le hV1_0, by nlinarith only [h20, h21, hV1_0, hV1_1]⟩ ⟨hV_0, hV_1⟩ hq2V1_le
  have hstep : negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
      q₁ * negMulLog ((2 * q₂ - 1) ^ 2) ≤ V₁ ^ 2 * negMulLog (1 - q₂) + q₁ * V₂ ^ 2 := by
    have h1 := fAux_sub_le h20 h21 hV1_0 hV1_1
    have h2 := fAux_le_sq hV2_0 hV2_1
    have hq1_f : q₁ * fAux V₂ ≤ q₁ * V₂ ^ 2 := mul_le_mul_of_nonneg_left h2 h10.le
    linarith only [hrew, hVsub, hf_mono, h1, hq1_f]
  set x := q₁ / (1 - q₁); set y := q₂ / (1 - q₂)
  have h1m : 0 < 1 - q₁ := by linarith only [h11]
  have h2m : 0 < 1 - q₂ := by linarith only [h21]
  have hx : 0 < x := div_pos h10 h1m
  have hy : 0 < y := div_pos h20 h2m
  have hxy : x ≤ y := by
    dsimp [x, y]; rw [div_le_div_iff₀ h1m h2m]; nlinarith only [h12]
  have h1x : 0 < 1 + x := by linarith only [hx]
  have h1y : 0 < 1 + y := by linarith only [hy]
  have hxy_pos : 0 < (1 + x) * (1 + y) := mul_pos h1x h1y
  have hPhi := Phi_eq_Gxy h10 h11 h20 h21
  suffices hmul : (1 + x) * (1 + y) * (V₁ ^ 2 * negMulLog (1 - q₂) + q₁ * V₂ ^ 2) ≤ 10 * Gxy x y by
    have hle1 : (1 + x) * (1 + y) *
        (negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
          q₁ * negMulLog ((2 * q₂ - 1) ^ 2)) ≤
        (1 + x) * (1 + y) * (10 * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂))) := by
      have h1 := mul_le_mul_of_nonneg_left hstep hxy_pos.le
      dsimp only at hPhi
      linarith only [h1, hmul, hPhi]
    exact le_of_mul_le_mul_left hle1 hxy_pos
  have hq1 : q₁ = x / (1 + x) := by dsimp [x]; field_simp [h1m.ne']; ring
  have hq2 : q₂ = y / (1 + y) := by dsimp [y]; field_simp [h2m.ne']; ring
  have h1q1 : 1 - q₁ = 1 / (1 + x) := by dsimp [x]; field_simp [h1m.ne']; ring
  have h1q2 : 1 - q₂ = 1 / (1 + y) := by dsimp [y]; field_simp [h2m.ne']; ring
  have hV1_eq : V₁ = 4 * x / (1 + x) ^ 2 := by dsimp [V₁]; rw [h1q1, hq1]; field_simp [h1x.ne']
  have hV2_eq : V₂ = 4 * y / (1 + y) ^ 2 := by dsimp [V₂]; rw [h1q2, hq2]; field_simp [h1y.ne']
  have hnml2 : negMulLog (1 - q₂) = log (1 + y) / (1 + y) := by
    unfold negMulLog; rw [h1q2, one_div, log_inv]; ring
  have hterm2_eq : (1 + x) * (1 + y) * (q₁ * V₂ ^ 2) = 16 * x * y ^ 2 / (1 + y) ^ 3 := by
    rw [hq1, hV2_eq]; field_simp [h1x.ne', h1y.ne']; ring
  have hterm2 : (1 + x) * (1 + y) * (q₁ * V₂ ^ 2) ≤ 4 * Gxy x y := by
    rw [hterm2_eq]
    have hfrac : 16 * x * y ^ 2 / (1 + y) ^ 3 ≤ 4 * (2 * x * y / (2 + x + y)) := by
      rw [show 4 * (2 * x * y / (2 + x + y)) = 8 * x * y / (2 + x + y) by ring,
        div_le_div_iff₀ (pow_pos h1y 3) (by linarith only [hx, hy])]
      have hpoly : 2 * y * (2 + x + y) ≤ (1 + y) ^ 3 := by
        have h1 : (1 + y) ^ 3 - 4 * y * (1 + y) = (1 + y) * (1 - y) ^ 2 := by ring
        have h2 : 0 ≤ (1 + y) * (1 - y) ^ 2 := mul_nonneg h1y.le (sq_nonneg _)
        have h3 : 2 * y * (2 + x + y) ≤ 4 * y * (1 + y) := by
          nlinarith only [hy, hxy]
        linarith only [h1, h2, h3]
      have hmulxy := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 8 * x * y by positivity)
      linarith only [hmulxy]
    exact hfrac.trans (mul_le_mul_of_nonneg_left (Gxy_ge_frac hx.le hy.le) (by norm_num))
  have hterm1_eq : (1 + x) * (1 + y) * (V₁ ^ 2 * negMulLog (1 - q₂)) =
      16 * x ^ 2 / (1 + x) ^ 3 * log (1 + y) := by
    rw [hV1_eq, hnml2]; field_simp [h1x.ne', h1y.ne']; ring
  have hterm1 : (1 + x) * (1 + y) * (V₁ ^ 2 * negMulLog (1 - q₂)) ≤ 6 * Gxy x y := by
    rw [hterm1_eq]
    rcases le_or_gt y (1 + x) with hyle | hygt
    · have hlogy : log (1 + y) ≤ y := by linarith only [log_le_sub_one_of_pos h1y]
      have h1 : 16 * x ^ 2 / (1 + x) ^ 3 * log (1 + y) ≤ 16 * x ^ 2 * y / (1 + x) ^ 3 := by
        have hnn : 0 ≤ 16 * x ^ 2 / (1 + x) ^ 3 := by positivity
        calc 16 * x ^ 2 / (1 + x) ^ 3 * log (1 + y)
            ≤ 16 * x ^ 2 / (1 + x) ^ 3 * y := mul_le_mul_of_nonneg_left hlogy hnn
          _ = 16 * x ^ 2 * y / (1 + x) ^ 3 := by ring
      have h2 : 16 * x ^ 2 * y / (1 + x) ^ 3 ≤ 6 * (2 * x * y / (2 + x + y)) := by
        rw [show 6 * (2 * x * y / (2 + x + y)) = 12 * x * y / (2 + x + y) by ring,
          div_le_div_iff₀ (pow_pos h1x 3) (by linarith only [hx, hy])]
        have hpoly : 4 * x * (2 + x + y) ≤ 3 * (1 + x) ^ 3 := by
          have h3 : 2 + x + y ≤ 3 * (1 + x) := by linarith only [hyle, hx]
          have h4 : 4 * x * (2 + x + y) ≤ 12 * x * (1 + x) := by nlinarith only [hx, h3]
          have h5 : 3 * (1 + x) ^ 3 - 12 * x * (1 + x) = 3 * (1 + x) * (1 - x) ^ 2 := by ring
          have h6 : 0 ≤ 3 * (1 + x) * (1 - x) ^ 2 := mul_nonneg (by linarith only [h1x]) (sq_nonneg _)
          linarith only [h4, h5, h6]
        have hmulxy := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 4 * x * y by positivity)
        linarith only [hmulxy]
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (Gxy_ge_frac hx.le hy.le) (by norm_num))
    · have ht_gt1 : 1 < y / (1 + x) := (one_lt_div h1x).mpr hygt
      have hlogt_gt : log 2 < log (1 + y / (1 + x)) :=
        log_lt_log (by norm_num) (by linarith only [ht_gt1])
      have hlog2 : 0 < log 2 := log_pos one_lt_two
      have hlog_split : log (1 + y) ≤ (log (1 + x) / log 2 + 1) * log (1 + y / (1 + x)) := by
        have hlt : 1 + y ≤ (1 + x) * (1 + y / (1 + x)) := by
          have heq : (1 + x) * (1 + y / (1 + x)) = 1 + x + y := by field_simp [h1x.ne']
          linarith only [heq, hx]
        have hl1 : log (1 + y) ≤ log (1 + x) + log (1 + y / (1 + x)) := by
          calc log (1 + y) ≤ log ((1 + x) * (1 + y / (1 + x))) := log_le_log h1y hlt
            _ = log (1 + x) + log (1 + y / (1 + x)) := log_mul h1x.ne' (by linarith only [ht_gt1])
        have hlogx_nn : 0 ≤ log (1 + x) := log_nonneg (by linarith only [hx])
        have hdiv : log (1 + x) ≤ (log (1 + x) / log 2) * log (1 + y / (1 + x)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          exact mul_le_mul_of_nonneg_left hlogt_gt.le hlogx_nn
        linarith only [hl1, hdiv]
      have hpoly1 : x / (1 + x) ^ 3 ≤ 4 / 27 := by
        rw [div_le_div_iff₀ (pow_pos h1x 3) (by norm_num)]
        have heq : 4 * (1 + x) ^ 3 - 27 * x = (2 * x - 1) ^ 2 * (x + 4) := by ring
        have hnn : 0 ≤ (2 * x - 1) ^ 2 * (x + 4) := mul_nonneg (sq_nonneg _) (by linarith only [hx])
        linarith only [heq, hnn]
      have hpoly2 : x * log (1 + x) / (1 + x) ^ 3 ≤ 4 / 27 := by
        have hlogx : log (1 + x) ≤ x := by linarith only [log_le_sub_one_of_pos h1x]
        have hle1 : x * log (1 + x) / (1 + x) ^ 3 ≤ x ^ 2 / (1 + x) ^ 3 :=
          div_le_div_of_nonneg_right (by nlinarith only [hx, hlogx]) (pow_nonneg h1x.le 3)
        have hle2 : x ^ 2 / (1 + x) ^ 3 ≤ 4 / 27 := by
          rw [div_le_div_iff₀ (pow_pos h1x 3) (by norm_num)]
          have heq : 4 * (1 + x) ^ 3 - 27 * x ^ 2 = (x - 2) ^ 2 * (4 * x + 1) := by ring
          have hnn : 0 ≤ (x - 2) ^ 2 * (4 * x + 1) := mul_nonneg (sq_nonneg _) (by linarith only [hx])
          linarith only [heq, hnn]
        exact hle1.trans hle2
      have hcoeff : 16 * (x / (1 + x) ^ 3) * (log (1 + x) / log 2 + 1) ≤ 6 := by
        have hsplit : 16 * (x / (1 + x) ^ 3) * (log (1 + x) / log 2 + 1) =
            16 * (x * log (1 + x) / (1 + x) ^ 3) / log 2 + 16 * (x / (1 + x) ^ 3) := by ring
        rw [hsplit]
        have h1 : 16 * (x * log (1 + x) / (1 + x) ^ 3) / log 2 ≤ 16 * (4 / 27) / log 2 :=
          div_le_div_of_nonneg_right (by linarith only [hpoly2]) hlog2.le
        have hgt := Real.log_two_gt_d9
        have hdiv : 16 * (4 / 27) / log 2 ≤ 98 / 27 := by
          rw [div_le_iff₀ hlog2]; linarith only [hgt]
        linarith only [h1, hdiv, hpoly1]
      have hlogt_nn : 0 ≤ log (1 + y / (1 + x)) := by linarith only [hlog2, hlogt_gt]
      calc 16 * x ^ 2 / (1 + x) ^ 3 * log (1 + y)
          ≤ 16 * x ^ 2 / (1 + x) ^ 3 * ((log (1 + x) / log 2 + 1) * log (1 + y / (1 + x))) :=
            mul_le_mul_of_nonneg_left hlog_split (by positivity)
        _ = (16 * (x / (1 + x) ^ 3) * (log (1 + x) / log 2 + 1)) * (x * log (1 + y / (1 + x))) := by ring
        _ ≤ 6 * (x * log (1 + y / (1 + x))) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hx.le hlogt_nn)
        _ ≤ 6 * Gxy x y := mul_le_mul_of_nonneg_left (Gxy_ge_xlog hx.le hy.le) (by norm_num)
  linarith only [hterm1, hterm2]

private lemma delta_zero_le {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h11 : q₁ < 1) (h20 : 0 < q₂) (h21 : q₂ < 1) :
    negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
      q₁ * negMulLog ((2 * q₂ - 1) ^ 2) ≤ 10 * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) := by
  rcases le_total q₁ q₂ with hle | hge
  · exact delta_zero_le_of_le h10 hle h21
  · have h := delta_zero_le_of_le h20 hge h11
    rw [mul_comm q₂ q₁] at h; linarith

private lemma delta_or_full_le {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h11 : q₁ < 1) (h20 : 0 < q₂) (h21 : q₂ < 1) :
    4 * q₁ * (1 - q₁) * negMulLog (q₂ ^ 2) + 4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) +
      16 * q₁ * (1 - q₁) * q₂ * (1 - q₂) * negMulLog (1 / 4) +
      (negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
        q₁ * negMulLog ((2 * q₂ - 1) ^ 2)) ≤
      37.1 * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) := by
  have hd1 := delta_spec_le h10 h11 h20 h21
  have hd2 := delta_zero_le h10 h11 h20 h21
  have hPhi_nn : 0 ≤ q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂) := by
    have hx : 0 < q₁ / (1 - q₁) := div_pos h10 (by linarith)
    have hy : 0 < q₂ / (1 - q₂) := div_pos h20 (by linarith)
    have hPhi := Phi_eq_Gxy h10 h11 h20 h21
    have hG := Gxy_ge_frac hx.le hy.le
    have hfrac_nn : 0 ≤ 2 * (q₁ / (1 - q₁)) * (q₂ / (1 - q₂)) / (2 + q₁ / (1 - q₁) + q₂ / (1 - q₂)) := by
      positivity
    have hG_nn : 0 ≤ Gxy (q₁ / (1 - q₁)) (q₂ / (1 - q₂)) := hfrac_nn.trans hG
    dsimp only at hPhi; rw [← hPhi] at hG_nn
    exact nonneg_of_mul_nonneg_right hG_nn (by positivity)
  have hC : 16 + 16 * log 2 + 10 ≤ 37.1 := by linarith [Real.log_two_lt_d9]
  nlinarith only [hd1, hd2, hPhi_nn, hC]

private lemma concave_secant_of_deriv_antitone {r r' : ℝ → ℝ} {a b s : ℝ}
    (ha : a ≤ s) (hb : s ≤ b) (hcont : ContinuousOn r (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt r (r' t) t)
    (hanti : AntitoneOn r' (Set.Ioo a b)) :
    (b - s) * r a + (s - a) * r b ≤ (b - a) * r s := by
  rcases eq_or_lt_of_le ha with rfl | has
  · ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le hb with rfl | hsb
    · ring_nf; exact le_rfl
    · obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope r r' has
        (hcont.mono (Set.Icc_subset_Icc_right hsb.le))
        (fun t ht => hderiv t ⟨ht.1, ht.2.trans hsb⟩)
      obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope r r' hsb
        (hcont.mono (Set.Icc_subset_Icc_left has.le))
        (fun t ht => hderiv t ⟨has.trans ht.1, ht.2⟩)
      have hrc : r' c₂ ≤ r' c₁ :=
        hanti ⟨hc₁.1, hc₁.2.trans hsb⟩ ⟨has.trans hc₂.1, hc₂.2⟩ (hc₁.2.trans hc₂.1).le
      rw [hslope1, hslope2] at hrc
      rw [div_le_div_iff₀ (sub_pos.mpr hsb) (sub_pos.mpr has)] at hrc
      linarith

private lemma leaf_harper_cancel {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    negMulLog (s ^ 2) ≤ 37.1 * (negMulLog ((1 - s) / 2) - negMulLog ((1 + s) / 2)) := by
  let r : ℝ → ℝ := fun t => negMulLog ((1 - t) / 2) - negMulLog ((1 + t) / 2)
  let r' : ℝ → ℝ := fun t => 1 + (log ((1 - t) / 2) + log ((1 + t) / 2)) / 2
  have hcont : ContinuousOn r (Set.Icc 0 1) := by
    have hc1 : ContinuousOn (fun t => negMulLog ((1 - t) / 2)) (Set.Icc 0 1) :=
      Real.continuous_negMulLog.continuousOn.comp
        ((continuousOn_const.sub continuousOn_id).div_const 2) fun _ _ => Set.mem_univ _
    have hc2 : ContinuousOn (fun t => negMulLog ((1 + t) / 2)) (Set.Icc 0 1) :=
      Real.continuous_negMulLog.continuousOn.comp
        ((continuousOn_const.add continuousOn_id).div_const 2) fun _ _ => Set.mem_univ _
    exact hc1.sub hc2
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt r (r' t) t := by
    intro t ht
    have hm : 0 < (1 - t) / 2 := by linarith [ht.2]
    have hp : 0 < (1 + t) / 2 := by linarith [ht.1]
    have hm1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hp1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ha1 : HasDerivAt (fun u => (1 - u) / 2) (-1 / 2) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).div_const 2
      rwa [zero_sub] at h
    have ha2 : HasDerivAt (fun u => (1 + u) / 2) (1 / 2) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).div_const 2
      rwa [zero_add] at h
    have hd1 : HasDerivAt (fun u => negMulLog ((1 - u) / 2)) ((log ((1 - t) / 2) + 1) / 2) t := by
      have heq : (fun u => negMulLog ((1 - u) / 2)) = fun u => -(((1 - u) / 2) * log ((1 - u) / 2)) :=
        funext fun u => by simp [negMulLog]
      rw [heq]; have h := (ha1.fun_mul (ha1.log hm.ne')).neg
      rwa [show -((-1 / 2) * log ((1 - t) / 2) + (1 - t) / 2 * ((-1 / 2) / ((1 - t) / 2))) =
        (log ((1 - t) / 2) + 1) / 2 by field_simp [hm1]; ring] at h
    have hd2 : HasDerivAt (fun u => negMulLog ((1 + u) / 2)) (-(log ((1 + t) / 2) + 1) / 2) t := by
      have heq : (fun u => negMulLog ((1 + u) / 2)) = fun u => -(((1 + u) / 2) * log ((1 + u) / 2)) :=
        funext fun u => by simp [negMulLog]
      rw [heq]; have h := (ha2.fun_mul (ha2.log hp.ne')).neg
      rwa [show -((1 / 2) * log ((1 + t) / 2) + (1 + t) / 2 * ((1 / 2) / ((1 + t) / 2))) =
        -(log ((1 + t) / 2) + 1) / 2 by field_simp [hp1]] at h
    have htot := hd1.fun_sub hd2
    rwa [show (log ((1 - t) / 2) + 1) / 2 - -(log ((1 + t) / 2) + 1) / 2 = r' t by dsimp [r']; ring] at htot
  have hanti : AntitoneOn r' (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hxm : 0 < (1 - x) / 2 := by linarith [hx.2]
    have hxp : 0 < (1 + x) / 2 := by linarith [hx.1]
    have hym : 0 < (1 - y) / 2 := by linarith [hy.2]
    have hyp : 0 < (1 + y) / 2 := by linarith [hy.1]
    have hprod_le : ((1 - y) / 2) * ((1 + y) / 2) ≤ ((1 - x) / 2) * ((1 + x) / 2) := by
      nlinarith [hx.1, hy.1]
    have hlog := log_le_log (mul_pos hym hyp) hprod_le
    rw [log_mul hym.ne' hyp.ne', log_mul hxm.ne' hxp.ne'] at hlog
    dsimp [r']; linarith
  have hr0 : r 0 = 0 := by simp [r]
  have hr1 : r 1 = 0 := by norm_num [r, negMulLog]
  have hr_half : 1 / 20 ≤ r (1 / 2) := by
    have heq : r (1 / 2) = (3 * log 3 - 4 * log 2) / 4 := by
      unfold r negMulLog
      rw [show (1 - (1 : ℝ) / 2) / 2 = (4 : ℝ)⁻¹ by norm_num,
        show (1 + (1 : ℝ) / 2) / 2 = 3 / 4 by norm_num,
        log_inv, log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast; ring
    have hlog3 : 1 < log 3 := by
      have hexp : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      simpa [log_exp] using log_lt_log (exp_pos 1) hexp
    have hlog2 := Real.log_two_lt_d9
    linarith
  have hr_lb : 1 / 10 * min s (1 - s) ≤ r s := by
    rcases le_total s (1 / 2) with hle | hge
    · have hsec := concave_secant_of_deriv_antitone hs0 hle
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
        (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
        (hanti.mono (Set.Ioo_subset_Ioo_right (by norm_num)))
      rw [hr0] at hsec
      have hmin : min s (1 - s) = s := min_eq_left (by linarith)
      rw [hmin]; nlinarith
    · have hsec := concave_secant_of_deriv_antitone hge hs1
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
        (fun t ht => hderiv t ⟨by linarith [ht.1], ht.2⟩)
        (hanti.mono (Set.Ioo_subset_Ioo_left (by norm_num)))
      rw [hr1] at hsec
      have hmin : min s (1 - s) = 1 - s := min_eq_right (by linarith)
      rw [hmin]; nlinarith
  have hnml_ub : negMulLog (s ^ 2) ≤ 2 * min s (1 - s) := by
    have hsq : negMulLog (s ^ 2) = 2 * s * negMulLog s := by
      rw [sq, negMulLog_mul_nonneg hs0 hs0]; ring
    rw [hsq]
    have h1 := negMulLog_le_one_sub hs0 hs1
    have h2 : 2 * s * negMulLog s ≤ 2 * s * (1 - s) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : s * (1 - s) ≤ min s (1 - s) := le_min (by nlinarith) (by nlinarith)
    linarith
  have hmin_nn : 0 ≤ min s (1 - s) := le_min hs0 (by linarith)
  linarith

/-! ### Part 5: Disjoint `B₂` Gate Identities & Universal Composition Theorem `Comp-B2` -/

private lemma sum_powerset_disjoint_union {n : ℕ} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    (F : Finset (Fin n) → ℝ) (hF : ∀ S : Finset (Fin n), ¬S ⊆ A₁ ∪ A₂ → F S = 0) :
    ∑ S : Finset (Fin n), F S = ∑ S₁ ∈ A₁.powerset, ∑ S₂ ∈ A₂.powerset, F (S₁ ∪ S₂) := by
  have h1 : ∑ S : Finset (Fin n), F S = ∑ S ∈ (A₁ ∪ A₂).powerset, F S := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => hF S (fun h => hS (Finset.mem_powerset.mpr h))
  rw [h1, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro p hp q hq heq
    simp only [Finset.mem_product, Finset.mem_powerset] at hp hq
    ext i
    · constructor <;> intro hi
      · have hiu : i ∈ q.1 ∪ q.2 := heq ▸ Finset.mem_union_left p.2 hi
        rcases Finset.mem_union.mp hiu with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hdisj (hp.1 hi) (hq.2 h)).elim
      · have hiu : i ∈ p.1 ∪ p.2 := heq.symm ▸ Finset.mem_union_left q.2 hi
        rcases Finset.mem_union.mp hiu with h | h
        · exact h
        · exact (Finset.disjoint_left.mp hdisj (hq.1 hi) (hp.2 h)).elim
    · constructor <;> intro hi
      · have hiu : i ∈ q.1 ∪ q.2 := heq ▸ Finset.mem_union_right p.1 hi
        rcases Finset.mem_union.mp hiu with h | h
        · exact (Finset.disjoint_right.mp hdisj (hp.2 hi) (hq.1 h)).elim
        · exact h
      · have hiu : i ∈ p.1 ∪ p.2 := heq.symm ▸ Finset.mem_union_right q.1 hi
        rcases Finset.mem_union.mp hiu with h | h
        · exact (Finset.disjoint_right.mp hdisj (hq.2 hi) (hp.1 h)).elim
        · exact h
  · intro S hS
    simp only [Finset.mem_powerset] at hS
    refine ⟨(S ∩ A₁, S ∩ A₂), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    ext i; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · intro hi; rcases Finset.mem_union.mp (hS hi) with h | h
      · exact Or.inl ⟨hi, h⟩
      · exact Or.inr ⟨hi, h⟩

private lemma fh_mul_disjoint {n : ℕ} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    {g₁ g₂ : (Fin n → Bool) → Bool}
    (hg₁ : ∀ a b, (∀ i ∈ A₁, a i = b i) → g₁ a = g₁ b)
    (hg₂ : ∀ a b, (∀ i ∈ A₂, a i = b i) → g₂ a = g₂ b)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁ ⊆ A₁) (hS₂ : S₂ ⊆ A₂) :
    fh (fun x => sgn (g₁ x) * sgn (g₂ x)) (S₁ ∪ S₂) = fourier g₁ S₁ * fourier g₂ S₂ := by
  have hSdisj : Disjoint S₁ S₂ := Disjoint.mono hS₁ hS₂ hdisj
  rw [fourier_eq_fh_bool, fourier_eq_fh_bool]
  unfold fh
  have hchi : ∀ x, chi (S₁ ∪ S₂) x = chi S₁ x * chi S₂ x := fun x => by
    unfold chi; exact Finset.prod_union hSdisj
  have hpt : (fun x => sgn (g₁ x) * sgn (g₂ x) * chi (S₁ ∪ S₂) x) =
      fun x => (sgn (g₁ x) * chi S₁ x) * (sgn (g₂ x) * chi S₂ x) :=
    funext fun x => by rw [hchi]; ring
  rw [hpt]
  refine avg_mul_disjoint hdisj ?_ ?_
  · intro a b hab
    rw [hg₁ a b hab]; congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hab i (hS₁ hi)]
  · intro a b hab
    rw [hg₂ a b hab]; congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hab i (hS₂ hi)]

private lemma sum_powerset_fourier_sq {n : ℕ} {A : Finset (Fin n)} {g : (Fin n → Bool) → Bool}
    (hg : ∀ a b, (∀ i ∈ A, a i = b i) → g a = g b) :
    ∑ S ∈ A.powerset, fourier g S ^ 2 = 1 := by
  rw [← parseval_bool g]
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  rw [fourier_zero_of_dep hg (by simpa using hS)]; norm_num

private lemma sum_powerset_entB {n : ℕ} {A : Finset (Fin n)} {g : (Fin n → Bool) → Bool}
    (hg : ∀ a b, (∀ i ∈ A, a i = b i) → g a = g b) :
    ∑ S ∈ A.powerset, negMulLog (fourier g S ^ 2) = entB g := by
  unfold entB; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  rw [fourier_zero_of_dep hg (by simpa using hS)]; simp [negMulLog]

private lemma sum_powerset_totalInfluence {n : ℕ} {A : Finset (Fin n)} {g : (Fin n → Bool) → Bool}
    (hg : ∀ a b, (∀ i ∈ A, a i = b i) → g a = g b) :
    ∑ S ∈ A.powerset, (S.card : ℝ) * fourier g S ^ 2 = totalInfluence g := by
  unfold totalInfluence; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
  rw [fourier_zero_of_dep hg (by simpa using hS)]; ring

private lemma step_not {n : ℕ} (g : (Fin n → Bool) → Bool) (K : ℝ)
    (hinv : entB g + 37.1 * h2 (1 - Zprob g) ≤ (K + 37.1 * log 2) * totalInfluence g) :
    entB (fun x => !g x) + 37.1 * h2 (1 - Zprob (fun x => !g x)) ≤
      (K + 37.1 * log 2) * totalInfluence (fun x => !g x) := by
  have hfc : ∀ S : Finset (Fin n), fourier (fun x => !g x) S ^ 2 = fourier g S ^ 2 := fun S => by
    rw [fourier_eq_fh_bool, fourier_eq_fh_bool]; unfold fh
    have hpt : (fun x => sgn (!g x) * chi S x) = fun x => -(sgn (g x) * chi S x) :=
      funext fun x => by rw [sgn_not]; ring
    rw [hpt, avg_neg_fn, neg_sq]
  have hent : entB (fun x => !g x) = entB g :=
    Finset.sum_congr rfl fun S _ => by rw [hfc S]
  have hinf : totalInfluence (fun x => !g x) = totalInfluence g :=
    Finset.sum_congr rfl fun S _ => by rw [hfc S]
  rw [hent, hinf, Zprob_not, sub_sub_cancel, ← h2_symm (Zprob g)]; exact hinv

private lemma step_xor {n : ℕ} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    {g₁ g₂ : (Fin n → Bool) → Bool}
    (hg₁ : ∀ a b, (∀ i ∈ A₁, a i = b i) → g₁ a = g₁ b)
    (hg₂ : ∀ a b, (∀ i ∈ A₂, a i = b i) → g₂ a = g₂ b) (K : ℝ)
    (hinv1 : entB g₁ + 37.1 * h2 (1 - Zprob g₁) ≤ (K + 37.1 * log 2) * totalInfluence g₁)
    (hinv2 : entB g₂ + 37.1 * h2 (1 - Zprob g₂) ≤ (K + 37.1 * log 2) * totalInfluence g₂) :
    entB (fun x => xor (g₁ x) (g₂ x)) + 37.1 * h2 (1 - Zprob (fun x => xor (g₁ x) (g₂ x))) ≤
      (K + 37.1 * log 2) * totalInfluence (fun x => xor (g₁ x) (g₂ x)) := by
  let F : (Fin n → Bool) → Bool := fun x => xor (g₁ x) (g₂ x)
  have hF_dep : ∀ a b, (∀ i ∈ A₁ ∪ A₂, a i = b i) → F a = F b := fun a b hab => by
    dsimp [F]
    rw [hg₁ a b fun i hi => hab i (Finset.mem_union_left A₂ hi),
      hg₂ a b fun i hi => hab i (Finset.mem_union_right A₁ hi)]
  have hF_fourier : ∀ S₁ ∈ A₁.powerset, ∀ S₂ ∈ A₂.powerset,
      fourier F (S₁ ∪ S₂) = fourier g₁ S₁ * fourier g₂ S₂ := fun S₁ hS₁ S₂ hS₂ => by
    rw [fourier_eq_fh_bool]; dsimp [F]; simp_rw [sgn_xor]
    exact fh_mul_disjoint hdisj hg₁ hg₂ (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂)
  have hF_ent : entB F = entB g₁ + entB g₂ := by
    conv_lhs => unfold entB
    rw [sum_powerset_disjoint_union hdisj _ fun S hS => by
      rw [fourier_zero_of_dep hF_dep hS]; simp [negMulLog]]
    have hinner : ∀ S₁ ∈ A₁.powerset,
        ∑ S₂ ∈ A₂.powerset, negMulLog (fourier F (S₁ ∪ S₂) ^ 2) =
          fourier g₁ S₁ ^ 2 * entB g₂ + negMulLog (fourier g₁ S₁ ^ 2) := fun S₁ hS₁ => by
      calc ∑ S₂ ∈ A₂.powerset, negMulLog (fourier F (S₁ ∪ S₂) ^ 2)
          = ∑ S₂ ∈ A₂.powerset, (fourier g₁ S₁ ^ 2 * negMulLog (fourier g₂ S₂ ^ 2) +
              fourier g₂ S₂ ^ 2 * negMulLog (fourier g₁ S₁ ^ 2)) :=
            Finset.sum_congr rfl fun S₂ hS₂ => by
              rw [hF_fourier S₁ hS₁ S₂ hS₂, mul_pow,
                negMulLog_mul_nonneg (sq_nonneg _) (sq_nonneg _)]
        _ = fourier g₁ S₁ ^ 2 * (∑ S₂ ∈ A₂.powerset, negMulLog (fourier g₂ S₂ ^ 2)) +
              (∑ S₂ ∈ A₂.powerset, fourier g₂ S₂ ^ 2) * negMulLog (fourier g₁ S₁ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = fourier g₁ S₁ ^ 2 * entB g₂ + negMulLog (fourier g₁ S₁ ^ 2) := by
            rw [sum_powerset_entB hg₂, sum_powerset_fourier_sq hg₂, one_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_powerset_fourier_sq hg₁, one_mul, sum_powerset_entB hg₁]; ring
  have hF_inf : totalInfluence F = totalInfluence g₁ + totalInfluence g₂ := by
    conv_lhs => unfold totalInfluence
    rw [sum_powerset_disjoint_union hdisj _ fun S hS => by
      rw [fourier_zero_of_dep hF_dep hS]; ring]
    have hinner : ∀ S₁ ∈ A₁.powerset,
        ∑ S₂ ∈ A₂.powerset, ((S₁ ∪ S₂).card : ℝ) * fourier F (S₁ ∪ S₂) ^ 2 =
          (S₁.card : ℝ) * fourier g₁ S₁ ^ 2 + fourier g₁ S₁ ^ 2 * totalInfluence g₂ := fun S₁ hS₁ => by
      calc ∑ S₂ ∈ A₂.powerset, ((S₁ ∪ S₂).card : ℝ) * fourier F (S₁ ∪ S₂) ^ 2
          = ∑ S₂ ∈ A₂.powerset, (((S₁.card : ℝ) * fourier g₁ S₁ ^ 2) * fourier g₂ S₂ ^ 2 +
              fourier g₁ S₁ ^ 2 * ((S₂.card : ℝ) * fourier g₂ S₂ ^ 2)) :=
            Finset.sum_congr rfl fun S₂ hS₂ => by
              have hd : Disjoint S₁ S₂ := Disjoint.mono (Finset.mem_powerset.mp hS₁)
                (Finset.mem_powerset.mp hS₂) hdisj
              rw [hF_fourier S₁ hS₁ S₂ hS₂, Finset.card_union_of_disjoint hd, Nat.cast_add]; ring
        _ = ((S₁.card : ℝ) * fourier g₁ S₁ ^ 2) * (∑ S₂ ∈ A₂.powerset, fourier g₂ S₂ ^ 2) +
              fourier g₁ S₁ ^ 2 * (∑ S₂ ∈ A₂.powerset, (S₂.card : ℝ) * fourier g₂ S₂ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (S₁.card : ℝ) * fourier g₁ S₁ ^ 2 + fourier g₁ S₁ ^ 2 * totalInfluence g₂ := by
            rw [sum_powerset_fourier_sq hg₂, sum_powerset_totalInfluence hg₂, mul_one]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_powerset_fourier_sq hg₁, one_mul, sum_powerset_totalInfluence hg₁]
  have hqF : 1 - Zprob F = (1 - Zprob g₁) * (1 - Zprob g₂) + Zprob g₁ * Zprob g₂ := by
    have h0 := hF_fourier ∅ (Finset.empty_mem_powerset A₁) ∅ (Finset.empty_mem_powerset A₂)
    rw [Finset.union_empty, fourier_empty_eq, fourier_empty_eq, fourier_empty_eq] at h0
    linarith
  have hh2 := h2_xor_le (sub_nonneg.mpr (Zprob_le_one g₁)) (by linarith [Zprob_nonneg g₁])
    (sub_nonneg.mpr (Zprob_le_one g₂)) (by linarith [Zprob_nonneg g₂])
  rw [show 1 - (1 - Zprob g₁) = Zprob g₁ by ring, show 1 - (1 - Zprob g₂) = Zprob g₂ by ring] at hh2
  rw [show (fun x => xor (g₁ x) (g₂ x)) = F from rfl, hF_ent, hF_inf, hqF]
  nlinarith

private lemma step_or {n : ℕ} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    {g₁ g₂ : (Fin n → Bool) → Bool}
    (hg₁ : ∀ a b, (∀ i ∈ A₁, a i = b i) → g₁ a = g₁ b)
    (hg₂ : ∀ a b, (∀ i ∈ A₂, a i = b i) → g₂ a = g₂ b) (K : ℝ)
    (hinv1 : entB g₁ + 37.1 * h2 (1 - Zprob g₁) ≤ (K + 37.1 * log 2) * totalInfluence g₁)
    (hinv2 : entB g₂ + 37.1 * h2 (1 - Zprob g₂) ≤ (K + 37.1 * log 2) * totalInfluence g₂) :
    entB (fun x => g₁ x || g₂ x) + 37.1 * h2 (1 - Zprob (fun x => g₁ x || g₂ x)) ≤
      (K + 37.1 * log 2) * totalInfluence (fun x => g₁ x || g₂ x) := by
  let F : (Fin n → Bool) → Bool := fun x => g₁ x || g₂ x
  set q₁ := 1 - Zprob g₁
  set q₂ := 1 - Zprob g₂
  have hq10 : 0 ≤ q₁ := sub_nonneg.mpr (Zprob_le_one g₁)
  have hq11 : q₁ ≤ 1 := by linarith [Zprob_nonneg g₁]
  have hq20 : 0 ≤ q₂ := sub_nonneg.mpr (Zprob_le_one g₂)
  have hq21 : q₂ ≤ 1 := by linarith [Zprob_nonneg g₂]
  rcases eq_or_lt_of_le hq10 with hq1z | hq1pos
  · have hZ1 : Zprob g₁ = 1 := by linarith
    have hg1t := (Zprob_eq_one_iff g₁).mp hZ1
    have hFt : F = fun _ => true := funext fun x => by simp [F, hg1t x]
    rw [show (fun x => g₁ x || g₂ x) = F from rfl, hFt, entB_const, Zprob_const_true,
      sub_self, h2_zero, totalInfluence_const]; norm_num
  rcases eq_or_lt_of_le hq11 with hq1o | hq1lt
  · have hZ1 : Zprob g₁ = 0 := by linarith
    have hg1f := (Zprob_eq_zero_iff g₁).mp hZ1
    have hFeq : F = g₂ := funext fun x => by simp [F, hg1f x]
    rw [show (fun x => g₁ x || g₂ x) = F from rfl, hFeq]; exact hinv2
  rcases eq_or_lt_of_le hq20 with hq2z | hq2pos
  · have hZ2 : Zprob g₂ = 1 := by linarith
    have hg2t := (Zprob_eq_one_iff g₂).mp hZ2
    have hFt : F = fun _ => true := funext fun x => by simp [F, hg2t x]
    rw [show (fun x => g₁ x || g₂ x) = F from rfl, hFt, entB_const, Zprob_const_true,
      sub_self, h2_zero, totalInfluence_const]; norm_num
  rcases eq_or_lt_of_le hq21 with hq2o | hq2lt
  · have hZ2 : Zprob g₂ = 0 := by linarith
    have hg2f := (Zprob_eq_zero_iff g₂).mp hZ2
    have hFeq : F = g₁ := funext fun x => by simp [F, hg2f x]
    rw [show (fun x => g₁ x || g₂ x) = F from rfl, hFeq]; exact hinv1
  have hF_dep : ∀ a b, (∀ i ∈ A₁ ∪ A₂, a i = b i) → F a = F b := fun a b hab => by
    dsimp [F]
    rw [hg₁ a b fun i hi => hab i (Finset.mem_union_left A₂ hi),
      hg₂ a b fun i hi => hab i (Finset.mem_union_right A₁ hi)]
  have hF_fourier : ∀ S₁ ∈ A₁.powerset, ∀ S₂ ∈ A₂.powerset,
      fourier F (S₁ ∪ S₂) =
        (if S₁ = ∅ ∧ S₂ = ∅ then -1 else 0) / 2 +
        (if S₂ = ∅ then fourier g₁ S₁ else 0) / 2 +
        (if S₁ = ∅ then fourier g₂ S₂ else 0) / 2 +
        (fourier g₁ S₁ * fourier g₂ S₂) / 2 := by
    intro S₁ hS₁ S₂ hS₂
    have hS1sub := Finset.mem_powerset.mp hS₁
    have hS2sub := Finset.mem_powerset.mp hS₂
    rw [fourier_eq_fh_bool]; dsimp [F]; simp_rw [sgn_or]
    unfold fh
    have hsplit : (fun x => (-1 + sgn (g₁ x) + sgn (g₂ x) + sgn (g₁ x) * sgn (g₂ x)) / 2 * chi (S₁ ∪ S₂) x) =
        fun x => ((-1) * chi (S₁ ∪ S₂) x + sgn (g₁ x) * chi (S₁ ∪ S₂) x +
          sgn (g₂ x) * chi (S₁ ∪ S₂) x + sgn (g₁ x) * sgn (g₂ x) * chi (S₁ ∪ S₂) x) * (1 / 2) :=
      funext fun x => by ring
    rw [hsplit]
    have hmul_half : ∀ u : (Fin n → Bool) → ℝ, avg (fun x => u x * (1 / 2)) = avg u / 2 := fun u => by
      rw [show (fun x => u x * (1 / 2)) = fun x => (1 / 2) * u x from funext fun x => by ring,
        avg_const_mul]; ring
    rw [hmul_half, avg_add, avg_add, avg_add]
    have ht1 : avg (fun x => (-1) * chi (S₁ ∪ S₂) x) = if S₁ = ∅ ∧ S₂ = ∅ then -1 else 0 := by
      rw [avg_const_mul, avg_chi]
      by_cases h : S₁ = ∅ ∧ S₂ = ∅ <;> simp [Finset.union_eq_empty, h]
    have ht2 : avg (fun x => sgn (g₁ x) * chi (S₁ ∪ S₂) x) = if S₂ = ∅ then fourier g₁ S₁ else 0 := by
      by_cases h2e : S₂ = ∅
      · subst h2e; rw [if_pos rfl, Finset.union_empty, fourier_eq_fh_bool]; rfl
      · rw [if_neg h2e]
        have hnot : ¬(S₁ ∪ S₂ ⊆ A₁) := fun hsub => by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h2e
          exact Finset.disjoint_left.mp hdisj (hsub (Finset.mem_union_right S₁ hi)) (hS2sub hi)
        have := fourier_zero_of_dep hg₁ hnot; rw [fourier_eq_fh_bool] at this; exact this
    have ht3 : avg (fun x => sgn (g₂ x) * chi (S₁ ∪ S₂) x) = if S₁ = ∅ then fourier g₂ S₂ else 0 := by
      by_cases h1e : S₁ = ∅
      · subst h1e; rw [if_pos rfl, Finset.empty_union, fourier_eq_fh_bool]; rfl
      · rw [if_neg h1e]
        have hnot : ¬(S₁ ∪ S₂ ⊆ A₂) := fun hsub => by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h1e
          exact Finset.disjoint_right.mp hdisj (hsub (Finset.mem_union_left S₂ hi)) (hS1sub hi)
        have := fourier_zero_of_dep hg₂ hnot; rw [fourier_eq_fh_bool] at this; exact this
    have ht4 : avg (fun x => sgn (g₁ x) * sgn (g₂ x) * chi (S₁ ∪ S₂) x) = fourier g₁ S₁ * fourier g₂ S₂ :=
      fh_mul_disjoint hdisj hg₁ hg₂ hS1sub hS2sub
    rw [ht1, ht2, ht3, ht4]; ring
  have hμ1 : fourier g₁ ∅ = 2 * q₁ - 1 := by rw [fourier_empty_eq]; dsimp [q₁]; ring
  have hμ2 : fourier g₂ ∅ = 2 * q₂ - 1 := by rw [fourier_empty_eq]; dsimp [q₂]; ring
  have hF00 : fourier F ∅ = 2 * (q₁ * q₂) - 1 := by
    have h := hF_fourier ∅ (Finset.empty_mem_powerset A₁) ∅ (Finset.empty_mem_powerset A₂)
    simp only [Finset.union_empty, and_self, ↓reduceIte] at h
    rw [h, hμ1, hμ2]; ring
  have hqF : 1 - Zprob F = q₁ * q₂ := by
    have h := fourier_empty_eq F; linarith
  have hF10 : ∀ S₁ ∈ A₁.powerset.erase ∅, fourier F S₁ = q₂ * fourier g₁ S₁ := fun S₁ hS₁ => by
    have hne := (Finset.mem_erase.mp hS₁).1
    have h := hF_fourier S₁ (Finset.mem_erase.mp hS₁).2 ∅ (Finset.empty_mem_powerset A₂)
    simp only [Finset.union_empty, hne, false_and, ↓reduceIte, hμ2] at h; linarith
  have hF02 : ∀ S₂ ∈ A₂.powerset.erase ∅, fourier F S₂ = q₁ * fourier g₂ S₂ := fun S₂ hS₂ => by
    have hne := (Finset.mem_erase.mp hS₂).1
    have h := hF_fourier ∅ (Finset.empty_mem_powerset A₁) S₂ (Finset.mem_erase.mp hS₂).2
    simp only [Finset.empty_union, hne, and_false, ↓reduceIte, hμ1] at h; linarith
  have hF12 : ∀ S₁ ∈ A₁.powerset.erase ∅, ∀ S₂ ∈ A₂.powerset.erase ∅,
      fourier F (S₁ ∪ S₂) = fourier g₁ S₁ * fourier g₂ S₂ / 2 := fun S₁ hS₁ S₂ hS₂ => by
    have hne1 := (Finset.mem_erase.mp hS₁).1
    have hne2 := (Finset.mem_erase.mp hS₂).1
    have h := hF_fourier S₁ (Finset.mem_erase.mp hS₁).2 S₂ (Finset.mem_erase.mp hS₂).2
    simp only [hne1, hne2, and_self, ↓reduceIte] at h; linarith
  have hV1 : ∑ S₁ ∈ A₁.powerset.erase ∅, fourier g₁ S₁ ^ 2 = 4 * q₁ * (1 - q₁) := by
    have h := Finset.add_sum_erase A₁.powerset (fun S => fourier g₁ S ^ 2) (Finset.empty_mem_powerset A₁)
    rw [sum_powerset_fourier_sq hg₁, hμ1] at h; linarith
  have hV2 : ∑ S₂ ∈ A₂.powerset.erase ∅, fourier g₂ S₂ ^ 2 = 4 * q₂ * (1 - q₂) := by
    have h := Finset.add_sum_erase A₂.powerset (fun S => fourier g₂ S ^ 2) (Finset.empty_mem_powerset A₂)
    rw [sum_powerset_fourier_sq hg₂, hμ2] at h; linarith
  have hHs1 : ∑ S₁ ∈ A₁.powerset.erase ∅, negMulLog (fourier g₁ S₁ ^ 2) =
      entB g₁ - negMulLog ((2 * q₁ - 1) ^ 2) := by
    have h := Finset.add_sum_erase A₁.powerset (fun S => negMulLog (fourier g₁ S ^ 2))
      (Finset.empty_mem_powerset A₁)
    rw [sum_powerset_entB hg₁, hμ1] at h; linarith
  have hHs2 : ∑ S₂ ∈ A₂.powerset.erase ∅, negMulLog (fourier g₂ S₂ ^ 2) =
      entB g₂ - negMulLog ((2 * q₂ - 1) ^ 2) := by
    have h := Finset.add_sum_erase A₂.powerset (fun S => negMulLog (fourier g₂ S ^ 2))
      (Finset.empty_mem_powerset A₂)
    rw [sum_powerset_entB hg₂, hμ2] at h; linarith
  have hI1 : ∑ S₁ ∈ A₁.powerset.erase ∅, (S₁.card : ℝ) * fourier g₁ S₁ ^ 2 = totalInfluence g₁ := by
    have h := Finset.add_sum_erase A₁.powerset (fun S => (S.card : ℝ) * fourier g₁ S ^ 2)
      (Finset.empty_mem_powerset A₁)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at h
    rw [h, sum_powerset_totalInfluence hg₁]
  have hI2 : ∑ S₂ ∈ A₂.powerset.erase ∅, (S₂.card : ℝ) * fourier g₂ S₂ ^ 2 = totalInfluence g₂ := by
    have h := Finset.add_sum_erase A₂.powerset (fun S => (S.card : ℝ) * fourier g₂ S ^ 2)
      (Finset.empty_mem_powerset A₂)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at h
    rw [h, sum_powerset_totalInfluence hg₂]
  have hF_inf : totalInfluence F = q₂ * totalInfluence g₁ + q₁ * totalInfluence g₂ := by
    conv_lhs => unfold totalInfluence
    rw [sum_powerset_disjoint_union hdisj _ fun S hS => by rw [fourier_zero_of_dep hF_dep hS]; ring]
    rw [← Finset.add_sum_erase A₁.powerset _ (Finset.empty_mem_powerset A₁)]
    have hrow0 : ∑ S₂ ∈ A₂.powerset, ((∅ ∪ S₂).card : ℝ) * fourier F (∅ ∪ S₂) ^ 2 =
        q₁ ^ 2 * totalInfluence g₂ := by
      rw [← Finset.add_sum_erase A₂.powerset _ (Finset.empty_mem_powerset A₂)]
      simp only [Finset.empty_union, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
      calc ∑ S₂ ∈ A₂.powerset.erase ∅, (S₂.card : ℝ) * fourier F S₂ ^ 2
          = ∑ S₂ ∈ A₂.powerset.erase ∅, q₁ ^ 2 * ((S₂.card : ℝ) * fourier g₂ S₂ ^ 2) :=
            Finset.sum_congr rfl fun S₂ hS₂ => by rw [hF02 S₂ hS₂]; ring
        _ = q₁ ^ 2 * totalInfluence g₂ := by rw [← Finset.mul_sum, hI2]
    have hrow1 : ∀ S₁ ∈ A₁.powerset.erase ∅,
        ∑ S₂ ∈ A₂.powerset, ((S₁ ∪ S₂).card : ℝ) * fourier F (S₁ ∪ S₂) ^ 2 =
          q₂ * ((S₁.card : ℝ) * fourier g₁ S₁ ^ 2) +
            (1 / 4) * fourier g₁ S₁ ^ 2 * totalInfluence g₂ := fun S₁ hS₁ => by
      rw [← Finset.add_sum_erase A₂.powerset _ (Finset.empty_mem_powerset A₂)]
      simp only [Finset.union_empty]
      rw [hF10 S₁ hS₁]
      have hrest : ∑ S₂ ∈ A₂.powerset.erase ∅, ((S₁ ∪ S₂).card : ℝ) * fourier F (S₁ ∪ S₂) ^ 2 =
          (1 / 4) * ((S₁.card : ℝ) * fourier g₁ S₁ ^ 2) * (4 * q₂ * (1 - q₂)) +
            (1 / 4) * fourier g₁ S₁ ^ 2 * totalInfluence g₂ := by
        calc ∑ S₂ ∈ A₂.powerset.erase ∅, ((S₁ ∪ S₂).card : ℝ) * fourier F (S₁ ∪ S₂) ^ 2
            = ∑ S₂ ∈ A₂.powerset.erase ∅,
                ((1 / 4) * ((S₁.card : ℝ) * fourier g₁ S₁ ^ 2) * fourier g₂ S₂ ^ 2 +
                  (1 / 4) * fourier g₁ S₁ ^ 2 * ((S₂.card : ℝ) * fourier g₂ S₂ ^ 2)) :=
              Finset.sum_congr rfl fun S₂ hS₂ => by
                have hd : Disjoint S₁ S₂ := Disjoint.mono
                  (Finset.mem_powerset.mp (Finset.mem_erase.mp hS₁).2)
                  (Finset.mem_powerset.mp (Finset.mem_erase.mp hS₂).2) hdisj
                rw [hF12 S₁ hS₁ S₂ hS₂, Finset.card_union_of_disjoint hd, Nat.cast_add]; ring
          _ = (1 / 4) * ((S₁.card : ℝ) * fourier g₁ S₁ ^ 2) * (∑ S₂ ∈ A₂.powerset.erase ∅, fourier g₂ S₂ ^ 2) +
                (1 / 4) * fourier g₁ S₁ ^ 2 * (∑ S₂ ∈ A₂.powerset.erase ∅, (S₂.card : ℝ) * fourier g₂ S₂ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = _ := by rw [hV2, hI2]
      rw [hrest]; ring
    rw [hrow0, Finset.sum_congr rfl hrow1, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, hI1, hV1]; ring
  have hF_ent : entB F = q₂ * entB g₁ + q₁ * entB g₂ +
      (4 * q₁ * (1 - q₁) * negMulLog (q₂ ^ 2) + 4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) +
        16 * q₁ * (1 - q₁) * q₂ * (1 - q₂) * negMulLog (1 / 4) +
        (negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
          q₁ * negMulLog ((2 * q₂ - 1) ^ 2))) := by
    conv_lhs => unfold entB
    rw [sum_powerset_disjoint_union hdisj _ fun S hS => by
      rw [fourier_zero_of_dep hF_dep hS]; simp [negMulLog]]
    rw [← Finset.add_sum_erase A₁.powerset _ (Finset.empty_mem_powerset A₁)]
    have hrow0 : ∑ S₂ ∈ A₂.powerset, negMulLog (fourier F (∅ ∪ S₂) ^ 2) =
        negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) + q₁ ^ 2 * (entB g₂ - negMulLog ((2 * q₂ - 1) ^ 2)) +
          4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) := by
      rw [← Finset.add_sum_erase A₂.powerset _ (Finset.empty_mem_powerset A₂)]
      simp only [Finset.empty_union]; rw [hF00]
      have hrest : ∑ S₂ ∈ A₂.powerset.erase ∅, negMulLog (fourier F S₂ ^ 2) =
          q₁ ^ 2 * (entB g₂ - negMulLog ((2 * q₂ - 1) ^ 2)) + 4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) := by
        calc ∑ S₂ ∈ A₂.powerset.erase ∅, negMulLog (fourier F S₂ ^ 2)
            = ∑ S₂ ∈ A₂.powerset.erase ∅, (q₁ ^ 2 * negMulLog (fourier g₂ S₂ ^ 2) +
                fourier g₂ S₂ ^ 2 * negMulLog (q₁ ^ 2)) :=
              Finset.sum_congr rfl fun S₂ hS₂ => by
                rw [hF02 S₂ hS₂, mul_pow, negMulLog_mul_nonneg (sq_nonneg _) (sq_nonneg _)]
          _ = q₁ ^ 2 * (∑ S₂ ∈ A₂.powerset.erase ∅, negMulLog (fourier g₂ S₂ ^ 2)) +
                (∑ S₂ ∈ A₂.powerset.erase ∅, fourier g₂ S₂ ^ 2) * negMulLog (q₁ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = _ := by rw [hHs2, hV2]
      rw [hrest]; ring
    have hrow1 : ∀ S₁ ∈ A₁.powerset.erase ∅,
        ∑ S₂ ∈ A₂.powerset, negMulLog (fourier F (S₁ ∪ S₂) ^ 2) =
          q₂ * negMulLog (fourier g₁ S₁ ^ 2) + fourier g₁ S₁ ^ 2 * negMulLog (q₂ ^ 2) +
            (1 / 4) * fourier g₁ S₁ ^ 2 * (entB g₂ - negMulLog ((2 * q₂ - 1) ^ 2)) +
            fourier g₁ S₁ ^ 2 * (4 * q₂ * (1 - q₂)) * negMulLog (1 / 4) := fun S₁ hS₁ => by
      rw [← Finset.add_sum_erase A₂.powerset _ (Finset.empty_mem_powerset A₂)]
      simp only [Finset.union_empty]
      rw [hF10 S₁ hS₁, mul_pow, negMulLog_mul_nonneg (sq_nonneg _) (sq_nonneg _)]
      have hrest : ∑ S₂ ∈ A₂.powerset.erase ∅, negMulLog (fourier F (S₁ ∪ S₂) ^ 2) =
          (1 / 4) * (4 * q₂ * (1 - q₂)) * negMulLog (fourier g₁ S₁ ^ 2) +
            (1 / 4) * fourier g₁ S₁ ^ 2 * (entB g₂ - negMulLog ((2 * q₂ - 1) ^ 2)) +
            fourier g₁ S₁ ^ 2 * (4 * q₂ * (1 - q₂)) * negMulLog (1 / 4) := by
        calc ∑ S₂ ∈ A₂.powerset.erase ∅, negMulLog (fourier F (S₁ ∪ S₂) ^ 2)
            = ∑ S₂ ∈ A₂.powerset.erase ∅,
                (((1 / 4) * negMulLog (fourier g₁ S₁ ^ 2) +
                    fourier g₁ S₁ ^ 2 * negMulLog (1 / 4)) * fourier g₂ S₂ ^ 2 +
                  ((1 / 4) * fourier g₁ S₁ ^ 2) * negMulLog (fourier g₂ S₂ ^ 2)) :=
              Finset.sum_congr rfl fun S₂ hS₂ => by
                rw [hF12 S₁ hS₁ S₂ hS₂,
                  show (fourier g₁ S₁ * fourier g₂ S₂ / 2) ^ 2 =
                    ((1 / 4 : ℝ) * fourier g₁ S₁ ^ 2) * fourier g₂ S₂ ^ 2 by ring,
                  negMulLog_mul_nonneg (by positivity) (sq_nonneg _),
                  negMulLog_mul_nonneg (by norm_num) (sq_nonneg _)]; ring
          _ = ((1 / 4) * negMulLog (fourier g₁ S₁ ^ 2) + fourier g₁ S₁ ^ 2 * negMulLog (1 / 4)) *
                (∑ S₂ ∈ A₂.powerset.erase ∅, fourier g₂ S₂ ^ 2) +
              ((1 / 4) * fourier g₁ S₁ ^ 2) * (∑ S₂ ∈ A₂.powerset.erase ∅, negMulLog (fourier g₂ S₂ ^ 2)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = _ := by rw [hV2, hHs2]; ring
      rw [hrest]; ring
    rw [hrow0, Finset.sum_congr rfl hrow1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, hHs1, hV1]; ring
  have hdel := delta_or_full_le hq1pos hq1lt hq2pos hq2lt
  rw [show (fun x => g₁ x || g₂ x) = F from rfl, hF_ent, hF_inf, hqF]
  nlinarith only [hinv1, hinv2, hdel, hq1pos, hq2pos]

theorem thm_comp_b2 (n : ℕ) (K : ℝ) (F : (Fin n → Bool) → Bool) (_hK : 0 ≤ K)
    (htree : ∃ S : Finset (Fin n), ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
      (∀ g A, (∀ a b, (∀ i ∈ A, a i = b i) → g a = g b) →
        entB g - negMulLog (fourier g ∅ ^ 2) ≤ K * totalInfluence g → P g A) →
      (∀ g A, P g A → P (fun x => !g x) A) →
      (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ → P (fun x => g₁ x && g₂ x) (A₁ ∪ A₂)) →
      (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ → P (fun x => g₁ x || g₂ x) (A₁ ∪ A₂)) →
      (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ → P (fun x => xor (g₁ x) (g₂ x)) (A₁ ∪ A₂)) →
      P F S) :
    entB F ≤ (K + 37.1 * log 2) * totalInfluence F := by
  obtain ⟨S, hP⟩ := htree
  let Q : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop := fun f A =>
    (∀ a b, (∀ i ∈ A, a i = b i) → f a = f b) ∧
      entB f + 37.1 * h2 (1 - Zprob f) ≤ (K + 37.1 * log 2) * totalInfluence f
  have hQ : Q F S := by
    refine hP Q ?_ ?_ ?_ ?_ ?_
    · intro g A hdep hleaf
      refine ⟨hdep, ?_⟩
      set q := min (Zprob g) (1 - Zprob g)
      have hq0 : 0 ≤ q := le_min (Zprob_nonneg g) (sub_nonneg.mpr (Zprob_le_one g))
      have hqhalf : q ≤ 1 / 2 := by
        rcases le_total (Zprob g) (1 - Zprob g) with h | h
        · rw [show q = Zprob g from min_eq_left h]; linarith
        · rw [show q = 1 - Zprob g from min_eq_right h]; linarith
      set s := 1 - 2 * q
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 1 := by linarith
      have hsq_eq : fourier g ∅ ^ 2 = s ^ 2 := by
        rw [fourier_empty_eq]
        rcases le_total (Zprob g) (1 - Zprob g) with h | h
        · have hq : q = Zprob g := min_eq_left h; dsimp [s]; rw [hq]
        · have hq : q = 1 - Zprob g := min_eq_right h; dsimp [s]; rw [hq]; ring
      have hh2_eq : h2 (1 - Zprob g) = negMulLog ((1 - s) / 2) + negMulLog ((1 + s) / 2) := by
        have h1s : (1 - s) / 2 = q := by dsimp [s]; ring
        have h2s : (1 + s) / 2 = 1 - q := by dsimp [s]; ring
        rw [h1s, h2s]
        rcases le_total (Zprob g) (1 - Zprob g) with h | h
        · rw [show q = Zprob g from min_eq_left h, h2_symm]; rfl
        · rw [show q = 1 - Zprob g from min_eq_right h]; rfl
      have hcancel := leaf_harper_cancel hs0 hs1
      have hharp : 2 * q * log (1 / q) ≤ log 2 * totalInfluence g := thm_harper n g
      have hq_rew : 2 * q * log (1 / q) = 2 * negMulLog ((1 - s) / 2) := by
        rw [show (1 - s) / 2 = q by dsimp [s]; ring]
        unfold negMulLog; rw [one_div, log_inv]; ring
      rw [hq_rew] at hharp
      rw [hsq_eq] at hleaf
      rw [hh2_eq]
      nlinarith
    · intro g A ⟨hdep, hinv⟩
      refine ⟨fun a b hab => by dsimp only; rw [hdep a b hab], step_not g K hinv⟩
    · intro g₁ g₂ A₁ A₂ hdisj ⟨hdep1, hinv1⟩ ⟨hdep2, hinv2⟩
      have hdep : ∀ a b, (∀ i ∈ A₁ ∪ A₂, a i = b i) → (g₁ a && g₂ a) = (g₁ b && g₂ b) := fun a b hab => by
        rw [hdep1 a b fun i hi => hab i (Finset.mem_union_left A₂ hi),
          hdep2 a b fun i hi => hab i (Finset.mem_union_right A₁ hi)]
      have hdm : (fun x => g₁ x && g₂ x) = fun x => !((!g₁ x) || (!g₂ x)) :=
        funext fun x => by cases g₁ x <;> cases g₂ x <;> rfl
      refine ⟨hdep, ?_⟩
      rw [hdm]
      exact step_not _ K (step_or hdisj
        (fun a b hab => by rw [hdep1 a b hab])
        (fun a b hab => by rw [hdep2 a b hab]) K
        (step_not g₁ K hinv1) (step_not g₂ K hinv2))
    · intro g₁ g₂ A₁ A₂ hdisj ⟨hdep1, hinv1⟩ ⟨hdep2, hinv2⟩
      refine ⟨fun a b hab => by
        dsimp only
        rw [hdep1 a b fun i hi => hab i (Finset.mem_union_left A₂ hi),
          hdep2 a b fun i hi => hab i (Finset.mem_union_right A₁ hi)],
        step_or hdisj hdep1 hdep2 K hinv1 hinv2⟩
    · intro g₁ g₂ A₁ A₂ hdisj ⟨hdep1, hinv1⟩ ⟨hdep2, hinv2⟩
      refine ⟨fun a b hab => by
        dsimp only
        rw [hdep1 a b fun i hi => hab i (Finset.mem_union_left A₂ hi),
          hdep2 a b fun i hi => hab i (Finset.mem_union_right A₁ hi)],
        step_xor hdisj hdep1 hdep2 K hinv1 hinv2⟩
  have hh2_nn : 0 ≤ h2 (1 - Zprob F) :=
    h2_nonneg (sub_nonneg.mpr (Zprob_le_one F)) (by linarith [Zprob_nonneg F])
  linarith [hQ.2]

end OMA.FEIR36H1

/-! ### Part 6: Final Assembly -/

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R36.H1 := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro K F hK htree
    exact OMA.FEIR36H1.thm_comp_b2 n K F hK htree
  · intro f
    exact OMA.FEIR36H1.thm_harper n f
  · intro N S E w hE hw hlll W T hT
    exact OMA.FEIR36H1.thm_cond_asym_lll S E w hE hw hlll W T hT
