-- Credit: @asystemoffields
import OMAReductions.R_wpc_entropy_influence_conjecture_R37

/-!
# Unconditional proof of `wpc-entropy-influence-conjecture.R37.H1`

We prove all five pure finite-sum Phase-66 theorems bundled in
`OMA.R_wpc_entropy_influence_conjecture_R37.H1` (with zero `MeasureTheory` and zero integrals):

1. **`Harper-Coord` (`P66` Lemma 3.1)**: universal constant-1 coordinate-entropy inequality
   `h_2(I_j(f)) ≤ totalInfluence f`.
2. **`Peel-Overlap-B2` (`P66` Thm 3.1)**: arbitrary-depth overlapping $B_2$ composition closure
   `H_full F ≤ (K + 37.1 * log 2 + #W) * totalInfluence F` via single-coordinate Gross-LSI
   block-peeling, `Harper-Coord`, and `Comp-B2`.
3. **`OP6-2A` (Exact 3-Line Pointwise Conservation Law)**: exact subset-wise cancellation of
   `E_z[q_i log(1/q_i)]`, with nonnegativity of both total correlation `TC(W_R(r z))` and
   coordinate influence entropy `Ent_z(q z i)`.
4. **`P66-1A/1B` (Exact Two-Sided `{1, i}` Equivalence & Unconditional `{1, i}` Marginal +
   Bipartite MI Squaring)**: exact lift identity `H(W_R(f)) = H(W_R(f^2))/2 + B(V_R, 1/2)` with
   `0 ≤ B(V, 1/2) ≤ log 2 * V`, two-sided `{1, i}` sandwich, constant-zero marginal squaring
   `H(W_R(f^2)) ≤ 4 * H(W_R(f))`, and bipartite MI squaring `≤ 2 log 2 * I(f)`.
5. **`OP1-1B` (Quadratic Marginal-MI Suppression for Boolean Shifts)**: exact shift marginal
   `E_z[I_j(f ∆ (f ∘ (· ∆ z)))] = 2 I_j(1 - I_j)`, concavity lower bound via `R35`'s
   `I_j(f · f_z) ≤ min 1 (2 I_j)`, and universal upper bound `≤ 2 log 2 * totalInfluence f`.
-/

namespace OMA.FEIR37H1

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
private lemma bool_compl_bne (a b : Bool) : (aᶜ != bᶜ) = (a != b) := by cases a <;> cases b <;> decide
private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by cases b <;> norm_num [sgn]
private lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]
private lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by cases a <;> cases b <;> norm_num [sgn]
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
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, inv_pow]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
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
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => ?_; rw [Finset.prod_insert hj, if_pos (Finset.mem_insert_self j S)]
        congr 1; refine Finset.prod_congr rfl fun i hi => by simp [ne_of_mem_of_not_mem hi hj]
      rw [h1, h2, ih]; ring
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∉ S₁ := fun h => hj (Finset.mem_powerset.mp hS₁ h); have h2 : j ∉ S₂ := fun h => hj (Finset.mem_powerset.mp hS₂ h)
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
    _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ x, g x * g x * (2 : ℝ) ^ n := by congr 1; refine Finset.sum_congr rfl fun x _ => by simp [sum_fset_chi]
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
private lemma Zprob_const_true (n : ℕ) : Zprob (fun _ : Fin n → Bool => true) = 1 := by
  rw [Zprob_eq_avg]; simpa using avg_const (n := n) (1 : ℝ)
private lemma Zprob_eq_zero_iff {n : ℕ} (g : (Fin n → Bool) → Bool) :
    Zprob g = 0 ↔ ∀ x, g x = false := by
  unfold Zprob; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_eq_zero_iff, or_iff_left h2.ne', Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h x; cases hx : g x
    · rfl
    · exact (h (Finset.mem_univ x) hx).elim
  · intro h x _ hx; rw [h x] at hx; cases hx
private lemma Zprob_eq_one_iff {n : ℕ} (g : (Fin n → Bool) → Bool) :
    Zprob g = 1 ↔ ∀ x, g x = true := by
  have h := Zprob_eq_zero_iff (fun x => !g x); rw [Zprob_not, sub_eq_zero, eq_comm] at h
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
    _ = avg (fun _ => 1) - 2 * avg (fun x => if f x then (1 : ℝ) else 0) := by rw [avg_sub, avg_const_mul]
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
  rw [dirE_eq_sum_card]; unfold totalInfluence; exact Finset.sum_congr rfl fun S _ => by rw [fourier_eq_fh_bool]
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
      _ = ((2 : ℝ)⁻¹ ^ n) ^ 2 * ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.2 := by rw [Fintype.sum_prod_type]
  have hrhs : avg (fun x => u x * v x) = ((2 : ℝ)⁻¹ ^ n) ^ 2 *
      ∑ p : (Fin n → Bool) × (Fin n → Bool), u p.1 * v p.1 := by
    unfold avg; rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := (by positivity); rw [inv_pow]; field_simp [h2.ne']
  rw [hlhs, hrhs, hsum]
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
      have h1 : log a ≤ log (a + b) := log_le_log ha' (by linarith); have h2 : log b ≤ log (a + b) := log_le_log hb' (by linarith)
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
private lemma h2_symm (q : ℝ) : h2 (1 - q) = h2 q := by unfold h2; rw [sub_sub_cancel]; ring
private lemma h2_zero : h2 0 = 0 := by simp [h2, negMulLog]
private lemma h2_xor_le {q₁ q₂ : ℝ} (h10 : 0 ≤ q₁) (h11 : q₁ ≤ 1) (h20 : 0 ≤ q₂) (h21 : q₂ ≤ 1) :
    h2 (q₁ * q₂ + (1 - q₁) * (1 - q₂)) ≤ h2 q₁ + h2 q₂ := by
  unfold h2; have hcomp : 1 - (q₁ * q₂ + (1 - q₁) * (1 - q₂)) = q₁ * (1 - q₂) + (1 - q₁) * q₂ := by ring
  rw [hcomp]; have h1m : 0 ≤ 1 - q₁ := sub_nonneg.mpr h11
  have h2m : 0 ≤ 1 - q₂ := sub_nonneg.mpr h21; have hle1 := negMulLog_add_le (mul_nonneg h10 h20) (mul_nonneg h1m h2m)
  have hle2 := negMulLog_add_le (mul_nonneg h10 h2m) (mul_nonneg h1m h20)
  rw [negMulLog_mul_nonneg h10 h20, negMulLog_mul_nonneg h1m h2m] at hle1
  rw [negMulLog_mul_nonneg h10 h2m, negMulLog_mul_nonneg h1m h20] at hle2; linarith


/-! ### Part 1b: Additional Entropy, Influence, Complex Fourier, & Restriction Helpers -/

private noncomputable def inf {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n) with i ∈ S, fourier f S ^ 2
private noncomputable def fhc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℂ :=
  (2⁻¹ ^ n : ℂ) * ∑ x, g x * ∏ i ∈ S, (sgn (x i) : ℂ)
private noncomputable def Pc {n : ℕ} (g : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℝ :=
  ‖fhc g S‖ ^ 2
private noncomputable def Hc {n : ℕ} (g : (Fin n → Bool) → ℂ) : ℝ :=
  ∑ S : Finset (Fin n), negMulLog (Pc g S)
private noncomputable def Ic {n : ℕ} (g : (Fin n → Bool) → ℂ) : ℝ :=
  ∑ S : Finset (Fin n), (#S : ℝ) * Pc g S
private noncomputable def Hm {n : ℕ} (g : (Fin n → Bool) → ℂ) (R : Finset (Fin n)) : ℝ :=
  ∑ S ∈ R.powerset, negMulLog (∑ T ∈ Rᶜ.powerset, Pc g (S ∪ T))
private lemma avg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin n → Bool) → ℝ) :
    avg (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, avg (g i) := by
  unfold avg; rw [Finset.sum_comm, Finset.mul_sum]
private lemma symmDiff_invol {n : ℕ} (z : Fin n → Bool) :
    Function.Involutive (fun x : Fin n → Bool => x ∆ z) := by
  intro x; ext j; change (x j ∆ z j) ∆ z j = x j; cases x j <;> cases z j <;> decide
private lemma avg_symmDiff {n : ℕ} (z : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => g (x ∆ z)) = avg g := by
  unfold avg; congr 1; exact Equiv.sum_comp (symmDiff_invol z).toPerm g
private lemma avg_update_pair {n : ℕ} (i : Fin n) (H : (Fin n → Bool) → ℝ) :
    (avg (fun z => H (Function.update z i false)) + avg (fun z => H (Function.update z i true))) / 2 =
      avg H := by
  have hpair : ∀ z : Fin n → Bool,
      H (Function.update z i false) + H (Function.update z i true) = H z + H (fl z i) := fun z => by
    unfold fl; cases hzi : z i
    · have h0 : Function.update z i false = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
      simp [h0]
    · have h1 : Function.update z i true = z := by ext k; by_cases hk : k = i <;> simp [hk, hzi]
      simp [h1, add_comm]
  have hsum : avg (fun z => H (Function.update z i false)) + avg (fun z => H (Function.update z i true)) =
      avg (fun z => H z + H (fl z i)) := by rw [← avg_add]; exact congrArg avg (funext hpair)
  rw [hsum, avg_add, avg_flip i H]; ring
private lemma inf_eq_avg_piv {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    inf f i = avg (fun x => if f x != f (fl x i) then (1 : ℝ) else 0) := by
  have h1 : inf f i = avg (fun x => di (fun y => sgn (f y)) i x ^ 2) := by
    rw [avg_di_sq_eq_sum]; unfold inf; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun S _ => by rw [fourier_eq_fh_bool]
  rw [h1]; refine congrArg avg (funext fun x => ?_); unfold di fl; cases hxi : x i
  · have hf0 : Function.update x i false = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
    rw [hf0]; cases h1 : f x <;> cases h2 : f (Function.update x i true) <;> (simp [h1, h2, sgn]; try norm_num)
  · have hf1 : Function.update x i true = x := by ext k; by_cases hk : k = i <;> simp [hk, hxi]
    rw [hf1]; cases h1 : f x <;> cases h2 : f (Function.update x i false) <;> (simp [h1, h2, sgn]; try norm_num)
private lemma inf_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : 0 ≤ inf f i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma inf_le_one {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : inf f i ≤ 1 := by
  calc inf f i ≤ ∑ S : Finset (Fin n), fourier f S ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = 1 := parseval_bool f
private lemma sum_inf_eq_totalInfluence {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ i : Fin n, inf f i = totalInfluence f := by
  rw [totalInfluence_eq_sum_piv]; exact Finset.sum_congr rfl fun i _ => inf_eq_avg_piv f i
private lemma log_two_lt_one : log 2 < 1 := by
  calc log 2 < log (exp 1) := log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
    _ = 1 := Real.log_exp 1
private lemma h2_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) h2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := Real.concaveOn_negMulLog.2 hx.1 hy.1 ha hb hab
  have h2' := Real.concaveOn_negMulLog.2 (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2) ha hb hab
  have hsub : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := (by simp only [smul_eq_mul]; linear_combination hab); rw [hsub] at h2'
  simp only [h2, smul_eq_mul] at h1 h2' ⊢; linarith
private lemma h2_le_log2 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : h2 q ≤ log 2 := by
  have h := Real.concaveOn_negMulLog.2 hq0 (sub_nonneg.mpr hq1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h; have hmid : (1 / 2 : ℝ) * q + (1 / 2) * (1 - q) = 1 / 2 := by ring
  rw [hmid] at h; have hnml : negMulLog (1 / 2 : ℝ) = log 2 / 2 := by unfold negMulLog; rw [one_div, log_inv]; ring
  rw [hnml] at h; unfold h2; linarith
private lemma negMulLog_le_half_log2 {t : ℝ} (ht : 1 / 2 ≤ t) : negMulLog t ≤ log 2 / 2 := by
  have ht0 : 0 < t := (by linarith); have h2t : 0 < 2 * t := by linarith
  have h1 := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h2t) ht0.le
  rw [log_mul (by norm_num) ht0.ne', mul_sub, mul_one,
    show t * (2 * t)⁻¹ = 1 / 2 by field_simp [ht0.ne']] at h1
  have hlt : log 2 < 1 := log_two_lt_one; unfold negMulLog; nlinarith
private lemma kl_subadd {ι κ : Type*} (s : Finset ι) (t : Finset κ) (p : ι → κ → ℝ)
    (hp0 : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ p i j) (hp1 : ∑ i ∈ s, ∑ j ∈ t, p i j = 1) :
    ∑ i ∈ s, ∑ j ∈ t, negMulLog (p i j) ≤
      (∑ i ∈ s, negMulLog (∑ j ∈ t, p i j)) + ∑ j ∈ t, negMulLog (∑ i ∈ s, p i j) := by
  let P : ι → ℝ := fun i => ∑ j ∈ t, p i j
  let Q : κ → ℝ := fun j => ∑ i ∈ s, p i j
  have hP0 : ∀ i ∈ s, 0 ≤ P i := fun i hi => Finset.sum_nonneg fun j hj => hp0 i hi j hj
  have hQ0 : ∀ j ∈ t, 0 ≤ Q j := fun j hj => Finset.sum_nonneg fun i hi => hp0 i hi j hj; have hsumP : ∑ i ∈ s, P i = 1 := hp1
  have hsumQ : ∑ j ∈ t, Q j = 1 := by rw [← hp1]; exact Finset.sum_comm
  have hpt : ∀ i ∈ s, ∀ j ∈ t,
      negMulLog (p i j) - (p i j * (-log (P i)) + p i j * (-log (Q j))) ≤ P i * Q j - p i j := by
    intro i hi j hj
    rcases eq_or_lt_of_le (hp0 i hi j hj) with hpij0 | hpij_pos
    · rw [← hpij0]; simp only [negMulLog_zero, zero_mul, add_zero, sub_zero]
      exact mul_nonneg (hP0 i hi) (hQ0 j hj)
    · have hPi_pos : 0 < P i := lt_of_lt_of_le hpij_pos
        (Finset.single_le_sum (fun k hk => hp0 i hi k hk) hj)
      have hQj_pos : 0 < Q j := lt_of_lt_of_le hpij_pos
        (Finset.single_le_sum (fun k hk => hp0 k hk j hj) hi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hPi_pos hQj_pos) hpij_pos)
      rw [log_div (mul_pos hPi_pos hQj_pos).ne' hpij_pos.ne', log_mul hPi_pos.ne' hQj_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpij_pos.le
      rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hpij_pos.ne'] at hmul
      unfold negMulLog; linarith
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
  have hrhs : ∑ i ∈ s, ∑ j ∈ t, (P i * Q j - p i j) = 0 := by
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumQ, mul_one, hsumP, hp1, sub_self]
  have hlhs1 : ∑ i ∈ s, ∑ j ∈ t, p i j * (-log (P i)) = ∑ i ∈ s, negMulLog (P i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]; unfold negMulLog; ring
  have hlhs2 : ∑ i ∈ s, ∑ j ∈ t, p i j * (-log (Q j)) = ∑ j ∈ t, negMulLog (Q j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [← Finset.sum_mul]; unfold negMulLog; ring
  rw [hrhs] at hsum; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum; rw [hlhs1, hlhs2] at hsum; linarith
private lemma ent_one_bit_subadd {n : ℕ} (p : Finset (Fin n) → ℝ) (i : Fin n)
    (hp0 : ∀ S, 0 ≤ p S) (hp1 : ∑ S, p S = 1) :
    (∑ S, negMulLog (p S)) - ∑ T with i ∉ T, negMulLog (p T + p (insert i T)) ≤
      h2 (∑ S with i ∈ S, p S) := by
  let t := Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T)
  let M : Bool → Finset (Fin n) → ℝ := fun b T => if b then p (insert i T) else p T
  have hsplit : ∀ F : Finset (Fin n) → ℝ,
      ∑ S : Finset (Fin n), F S = (∑ T ∈ t, F (insert i T)) + ∑ T ∈ t, F T := fun F => by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => i ∈ S) F]
    congr 1; exact sum_filter_insert i F
  have hM0 : ∀ b ∈ (Finset.univ : Finset Bool), ∀ T ∈ t, 0 ≤ M b T := by intro b _ T _; cases b <;> exact hp0 _
  have hM1 : ∑ b : Bool, ∑ T ∈ t, M b T = 1 := by rw [Fintype.sum_bool]; dsimp [M]; rw [← hsplit p]; exact hp1
  have hkl := kl_subadd Finset.univ t M hM0 hM1
  have hlhs : ∑ b : Bool, ∑ T ∈ t, negMulLog (M b T) = ∑ S, negMulLog (p S) := by
    rw [Fintype.sum_bool]; dsimp [M]; rw [← hsplit (fun S => negMulLog (p S))]
  have hrhs1 : ∑ b : Bool, negMulLog (∑ T ∈ t, M b T) = h2 (∑ S with i ∈ S, p S) := by
    rw [Fintype.sum_bool]; dsimp [M]; have h1 : ∑ T ∈ t, p (insert i T) = ∑ S with i ∈ S, p S := (sum_filter_insert i p).symm
    have h2' : ∑ T ∈ t, p T = 1 - ∑ S with i ∈ S, p S := (by have := hsplit p; rw [hp1, h1] at this; linarith); rw [h1, h2']; rfl
  have hrhs2 : ∑ T ∈ t, negMulLog (∑ b : Bool, M b T) = ∑ T ∈ t, negMulLog (p T + p (insert i T)) :=
    Finset.sum_congr rfl fun T _ => by rw [Fintype.sum_bool]; dsimp [M]; rw [add_comm]
  rw [hlhs, hrhs1, hrhs2] at hkl; linarith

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
    have hha : h a = 0 := by dsimp [h]; rw [show a + a = 2 * a by ring, log_mul (by norm_num) hapos.ne']; ring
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
    unfold avg dirE; rw [hfun]; simp only [Finset.sum_singleton, pow_zero, one_mul, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    cases f Fin.elim0 <;> simp [negMulLog]
  | succ n ih =>
    intro f; rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg]
    let f0 : (Fin n → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin n → Bool) → Bool := fun y => f (Fin.cons true y)
    set p0 := avg (fun y => if f0 y then (1 : ℝ) else 0); set p1 := avg (fun y => if f1 y then (1 : ℝ) else 0)
    have hp0_nn : 0 ≤ p0 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp1_nn : 0 ≤ p1 := avg_nonneg fun y => by split_ifs <;> norm_num
    have hp_eq : avg (fun x => if f x then (1 : ℝ) else 0) = (p0 + p1) / 2 := avg_cons _
    have hdiff_le : |p0 - p1| ≤ avg (fun y => ((sgn (f0 y) - sgn (f1 y)) / 2) ^ 2) := by
      have hsub : p0 - p1 = avg (fun y => (if f0 y then (1 : ℝ) else 0) - (if f1 y then 1 else 0)) := by dsimp [p0, p1]; rw [← avg_sub]
      rw [hsub]; unfold avg; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun y _ => le_of_eq ?_)) (by positivity)
      cases f0 y <;> cases f1 y <;> norm_num [sgn]
    have h2pt : 2 * negMulLog ((p0 + p1) / 2) - (negMulLog p0 + negMulLog p1) ≤ log 2 * |p0 - p1| := by
      have hrew : ∀ x : ℝ, negMulLog x = x * log (1 / x) := fun x => by
        unfold negMulLog; rw [one_div, log_inv]; ring
      have hhalf : 2 * ((p0 + p1) / 2 * log (1 / ((p0 + p1) / 2))) = (p0 + p1) * log (2 / (p0 + p1)) := by rw [one_div_div]; ring
      rw [hrew, hrew, hrew, hhalf]
      rcases le_total p1 p0 with h10 | h01
      · rw [abs_of_nonneg (by linarith)]; linarith [harper_two_pt hp1_nn h10]
      · rw [abs_of_nonpos (by linarith), neg_sub, add_comm p0 p1]; linarith [harper_two_pt hp0_nn h01]
    have hlog2 : 0 ≤ log 2 := (log_pos one_lt_two).le; have ih0 := ih f0; rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg] at ih0
    have ih1 := ih f1; rw [← dirE_bool_eq_totalInfluence, Zprob_eq_avg] at ih1; rw [hp_eq, dirE_cons (fun x => sgn (f x))]
    have hmul := mul_le_mul_of_nonneg_left hdiff_le hlog2; linarith

theorem thm_harper (n : ℕ) (f : (Fin n → Bool) → Bool) :
    let q := min (Zprob f) (1 - Zprob f)
    2 * q * log (1 / q) ≤ log 2 * totalInfluence f := by
  intro q; have hrew : 2 * q * log (1 / q) = 2 * negMulLog q := by unfold negMulLog; rw [one_div, log_inv]; ring
  rw [hrew]
  rcases le_total (Zprob f) (1 - Zprob f) with hle | hge
  · have hq : q = Zprob f := min_eq_left hle
    rw [hq]; exact harper_cube n f
  · have hq : q = 1 - Zprob f := min_eq_right hge
    rw [hq, ← Zprob_compl f, ← totalInfluence_compl f]; exact harper_cube n (fᶜ)

/-! ### Part 2b: Theorem 1 — Universal Constant-1 Coordinate-Entropy Inequality (`Harper-Coord`) -/

private theorem thm1_harper_coord {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    h2 (inf f j) ≤ totalInfluence f := by
  set q := inf f j; have hq0 : 0 ≤ q := inf_nonneg f j
  have hq1 : q ≤ 1 := inf_le_one f j
  have hq_le_2Z : q ≤ 2 * Zprob f := by
    rw [show q = inf f j from rfl, inf_eq_avg_piv, Zprob_eq_avg]
    have hpt : ∀ x : Fin n → Bool, (if f x != f (fl x j) then (1 : ℝ) else 0) ≤
        (if f x then (1 : ℝ) else 0) + (if f (fl x j) then (1 : ℝ) else 0) := fun x => by
      cases f x <;> cases f (fl x j) <;> norm_num
    have h := avg_mono hpt; rw [avg_add, avg_flip j (fun x => if f x then (1 : ℝ) else 0)] at h; linarith
  have hq_le_2Zc : q ≤ 2 * (1 - Zprob f) := by
    rw [show q = inf f j from rfl, inf_eq_avg_piv, ← Zprob_not, Zprob_eq_avg]
    have hpt : ∀ x : Fin n → Bool, (if f x != f (fl x j) then (1 : ℝ) else 0) ≤
        (if !f x then (1 : ℝ) else 0) + (if !f (fl x j) then (1 : ℝ) else 0) := fun x => by
      cases f x <;> cases f (fl x j) <;> norm_num
    have h := avg_mono hpt; rw [avg_add, avg_flip j (fun x => if !f x then (1 : ℝ) else 0)] at h; linarith
  set pH := min (Zprob f) (1 - Zprob f); have hpH_lb : q / 2 ≤ pH := le_min (by linarith) (by linarith)
  have hpH_ub : pH ≤ 1 / 2 := by
    rcases le_total (Zprob f) (1 - Zprob f) with h | h
    · rw [show pH = Zprob f from min_eq_left h]; linarith
    · rw [show pH = 1 - Zprob f from min_eq_right h]; linarith
  have hmin_le : min (negMulLog (q / 2)) (negMulLog (1 / 2)) ≤ negMulLog pH := by
    rcases eq_or_lt_of_le (show q / 2 ≤ 1 / 2 by linarith) with heq | hlt
    · have hp : pH = 1 / 2 := le_antisymm hpH_ub (heq ▸ hpH_lb)
      rw [hp]; exact min_le_right _ _
    · set t := (1 / 2 - pH) / (1 / 2 - q / 2)
      have hden : 0 < 1 / 2 - q / 2 := (by linarith); have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
      have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg]; exact (div_le_one hden).mpr (by linarith)
      have hcomb : t * (q / 2) + (1 - t) * (1 / 2) = pH := by
        have h1 : t * (1 / 2 - q / 2) = 1 / 2 - pH := div_mul_cancel₀ _ hden.ne'
        linarith
      have hc := Real.concaveOn_negMulLog.2 (by linarith : (0 : ℝ) ≤ q / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        ht0 ht1 (by ring)
      simp only [smul_eq_mul] at hc; rw [hcomb] at hc
      set m := min (negMulLog (q / 2)) (negMulLog (1 / 2))
      have hm1 : t * m ≤ t * negMulLog (q / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) ht0
      have hm2 : (1 - t) * m ≤ (1 - t) * negMulLog (1 / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) ht1; linarith
  have hharp : 2 * negMulLog pH ≤ log 2 * totalInfluence f := by
    have h : 2 * pH * log (1 / pH) ≤ log 2 * totalInfluence f := thm_harper n f
    have hrew : 2 * pH * log (1 / pH) = 2 * negMulLog pH := by unfold negMulLog; rw [one_div, log_inv]; ring
    rw [← hrew]; exact h
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have hnml_half : negMulLog (1 / 2 : ℝ) = log 2 / 2 := by unfold negMulLog; rw [one_div, log_inv]; ring
  rcases le_total (negMulLog (1 / 2)) (negMulLog (q / 2)) with hbig | hsmall
  · have hmin : min (negMulLog (q / 2)) (negMulLog (1 / 2)) = log 2 / 2 := by
      rw [min_eq_right hbig, hnml_half]
    rw [hmin] at hmin_le; have hU1 : 1 ≤ totalInfluence f := by nlinarith
    have hh2_lt : h2 q ≤ 1 := (h2_le_log2 hq0 hq1).trans log_two_lt_one.le; linarith
  · have hmin : min (negMulLog (q / 2)) (negMulLog (1 / 2)) = negMulLog (q / 2) := min_eq_left hsmall
    rw [hmin] at hmin_le
    have h2q : 2 * negMulLog (q / 2) = negMulLog q + q * log 2 := by
      rw [show q / 2 = (1 / 2) * q by ring, negMulLog_mul_nonneg (by norm_num) hq0, hnml_half]; ring
    have hnml_q_nn : 0 ≤ negMulLog q := negMulLog_nonneg_of_Icc hq0 hq1
    have hnml_1q : negMulLog (1 - q) ≤ q := by have := negMulLog_le_one_sub (sub_nonneg.mpr hq1) (by linarith); linarith
    have hlog2_lt : log 2 < 1 := log_two_lt_one
    have hbound : log 2 * h2 q ≤ 2 * negMulLog (q / 2) := by
      unfold h2; rw [h2q]; nlinarith [mul_le_mul_of_nonneg_left hnml_1q hlog2_pos.le]
    nlinarith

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
    intro u hu; have hu1 : 0 < 1 + u := by linarith [hu.1]
    have hu2 : 0 < 2 + u := by linarith [hu.1]
    have hd1 : HasDerivAt (fun s => log (1 + s)) (1 / (1 + u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).log hu1.ne'; rwa [zero_add] at h
    have hd2 : HasDerivAt (fun s => 2 * s / (2 + s)) (4 / (2 + u) ^ 2) u := by
      have ha : HasDerivAt (fun s => 2 * s) 2 u := by have h := (hasDerivAt_id' u).const_mul (2 : ℝ); rwa [mul_one] at h
      have hb : HasDerivAt (fun s => 2 + s) 1 u := by
        have h := (hasDerivAt_const u (2 : ℝ)).fun_add (hasDerivAt_id' u); rwa [zero_add] at h
      have h := ha.div hb hu2.ne'; rwa [show (2 * (2 + u) - 2 * u * 1) / (2 + u) ^ 2 = 4 / (2 + u) ^ 2 by ring] at h
    have htot := hd1.fun_sub hd2
    have hval : 1 / (1 + u) - 4 / (2 + u) ^ 2 = u ^ 2 / ((1 + u) * (2 + u) ^ 2) := by field_simp [hu1.ne', hu2.ne']; ring
    rwa [hval] at htot
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; rw [(hderiv u hu).deriv]
      exact div_nonneg (sq_nonneg u) (mul_nonneg (by linarith [hu.1]) (sq_nonneg _))
  have hge := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht; rw [hg0] at hge; dsimp [g] at hge; linarith
private noncomputable def Gxy (x y : ℝ) : ℝ :=
  (1 + x + y) * log (1 + x + y) - (1 + x) * log (1 + x) - (1 + y) * log (1 + y)
private lemma Gxy_hasDerivAt_x {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    HasDerivAt (fun u => Gxy u y) (log (1 + y / (1 + x))) x := by
  have hx1 : 0 < 1 + x := (by linarith); have hxy : 0 < 1 + x + y := by linarith
  have ha1 : HasDerivAt (fun u => 1 + u + y) 1 x := by
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).fun_add (hasDerivAt_const x y); rwa [zero_add, add_zero] at h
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
    intro u hu; have hdu : 0 < 2 + u + y := (by linarith [hu.1]); have hd1 := Gxy_hasDerivAt_x hu.1.le hy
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
      have hu1 : 0 < 1 + u := (by linarith [hu.1]); have hlog := log_one_add_ge_div (div_nonneg hy hu1.le)
      have heq : 2 * (y / (1 + u)) / (2 + y / (1 + u)) = 2 * y / (2 + 2 * u + y) := by
        have hden : 2 + 2 * u + y ≠ 0 := by linarith [hu.1]
        field_simp [hu1.ne', hden]
      rw [heq] at hlog
      have hcmp : 2 * y * (2 + y) / (2 + u + y) ^ 2 ≤ 2 * y / (2 + 2 * u + y) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith [hu.1])) (by linarith [hu.1])]; nlinarith [sq_nonneg u]
      linarith
  have hge := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx; rw [hh0] at hge; dsimp [h] at hge; linarith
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
          change 1 + y / (1 + u) ≠ 0; have : 0 ≤ y / (1 + u) := div_nonneg hy (by linarith [hu.1]); linarith
    exact hG.sub (continuousOn_id.mul hlog)
  have hderiv : ∀ u ∈ Set.Ioo 0 x, HasDerivAt h (u * y / ((1 + u) * (1 + u + y))) u := by
    intro u hu; have hu1 : 0 < 1 + u := by linarith [hu.1]
    have huy : 0 < 1 + u + y := (by linarith [hu.1]); have hd1 := Gxy_hasDerivAt_x hu.1.le hy
    have harg : HasDerivAt (fun s => 1 + y / (1 + s)) (-y / (1 + u) ^ 2) u := by
      have ha : HasDerivAt (fun s => 1 + s) 1 u := by
        have h' := (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u); rwa [zero_add] at h'
      have hdiv := (hasDerivAt_const u y).div ha hu1.ne'; have hadd := (hasDerivAt_const u (1 : ℝ)).fun_add hdiv
      rwa [show 0 + (0 * (1 + u) - y * 1) / (1 + u) ^ 2 = -y / (1 + u) ^ 2 by ring] at hadd
    have hpos_arg : 1 + y / (1 + u) ≠ 0 := by have : 0 ≤ y / (1 + u) := div_nonneg hy hu1.le; linarith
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
  have hge := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx; rw [hh0] at hge; dsimp [h] at hge; linarith
private lemma Phi_eq_Gxy {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h11 : q₁ < 1) (h20 : 0 < q₂) (h21 : q₂ < 1) :
    let x := q₁ / (1 - q₁)
    let y := q₂ / (1 - q₂)
    (1 + x) * (1 + y) * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) = Gxy x y := by
  intro x y; have h1m : 0 < 1 - q₁ := by linarith
  have h2m : 0 < 1 - q₂ := (by linarith); have hx : 0 < x := div_pos h10 h1m
  have hy : 0 < y := div_pos h20 h2m; have hx1 : 1 + x = 1 / (1 - q₁) := by dsimp [x]; field_simp [h1m.ne']; ring
  have hy1 : 1 + y = 1 / (1 - q₂) := by dsimp [y]; field_simp [h2m.ne']; ring
  have hq1 : q₁ = x / (1 + x) := by rw [hx1]; dsimp [x]; field_simp [h1m.ne']
  have hq2 : q₂ = y / (1 + y) := by rw [hy1]; dsimp [y]; field_simp [h2m.ne']
  have h1q1 : 1 - q₁ = 1 / (1 + x) := by rw [hx1]; field_simp [h1m.ne']
  have h1q2 : 1 - q₂ = 1 / (1 + y) := (by rw [hy1]; field_simp [h2m.ne']); have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + y := (by linarith); have h1xy : 0 < 1 + x + y := by linarith
  have hq12 : q₁ * q₂ = x * y / ((1 + x) * (1 + y)) := by rw [hq1, hq2, div_mul_div_comm]
  have h1q12 : 1 - q₁ * q₂ = (1 + x + y) / ((1 + x) * (1 + y)) := by rw [hq12]; field_simp [h1x.ne', h1y.ne']; ring
  unfold h2 negMulLog Gxy; rw [h1q12, hq12, h1q1, h1q2, hq1, hq2]
  rw [log_div hx.ne' h1x.ne', log_div (by norm_num) h1x.ne', log_one, zero_sub,
    log_div hy.ne' h1y.ne', log_div (by norm_num) h1y.ne', log_one, zero_sub,
    log_div (mul_pos hx hy).ne' (mul_pos h1x h1y).ne', log_mul hx.ne' hy.ne', log_mul h1x.ne' h1y.ne',
    log_div h1xy.ne' (mul_pos h1x h1y).ne', log_mul h1x.ne' h1y.ne']
  field_simp [h1x.ne', h1y.ne']; ring
private lemma delta_spec_le {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h11 : q₁ < 1) (h20 : 0 < q₂) (h21 : q₂ < 1) :
    4 * q₁ * (1 - q₁) * negMulLog (q₂ ^ 2) + 4 * q₂ * (1 - q₂) * negMulLog (q₁ ^ 2) +
      16 * q₁ * (1 - q₁) * q₂ * (1 - q₂) * negMulLog (1 / 4) ≤
      (16 + 16 * log 2) * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) := by
  set x := q₁ / (1 - q₁); set y := q₂ / (1 - q₂); have h1m : 0 < 1 - q₁ := by linarith
  have h2m : 0 < 1 - q₂ := (by linarith); have hx : 0 < x := div_pos h10 h1m
  have hy : 0 < y := div_pos h20 h2m; have h1x : 0 < 1 + x := by linarith
  have h1y : 0 < 1 + y := (by linarith); have hPhi := Phi_eq_Gxy h10 h11 h20 h21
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
    have hmul := mul_le_mul_of_nonneg_left h hx.le; rw [show x * (1 + 1 / x - 1) = 1 by field_simp [hx.ne']; ring] at hmul; exact hmul
  have hlogy : y * log (1 + 1 / y) ≤ 1 := by
    have h := log_le_sub_one_of_pos (show 0 < 1 + 1 / y by positivity)
    have hmul := mul_le_mul_of_nonneg_left h hy.le; rw [show y * (1 + 1 / y - 1) = 1 by field_simp [hy.ne']; ring] at hmul; exact hmul
  have hstep1 : 8 * x * y / ((1 + x) * (1 + y)) * (y * log (1 + 1 / y) + x * log (1 + 1 / x) + log 2) ≤
      (16 + 16 * log 2) * (x * y / ((1 + x) * (1 + y))) := by
    have hnn : 0 ≤ 8 * x * y / ((1 + x) * (1 + y)) := by positivity
    have hle : y * log (1 + 1 / y) + x * log (1 + 1 / x) + log 2 ≤ 2 + 2 * log 2 := by linarith [log_pos one_lt_two]
    calc 8 * x * y / ((1 + x) * (1 + y)) * (y * log (1 + 1 / y) + x * log (1 + 1 / x) + log 2)
        ≤ 8 * x * y / ((1 + x) * (1 + y)) * (2 + 2 * log 2) := mul_le_mul_of_nonneg_left hle hnn
      _ = (16 + 16 * log 2) * (x * y / ((1 + x) * (1 + y))) := by ring
  have hstep2 : x * y / ((1 + x) * (1 + y)) ≤ 2 * x * y / (2 + x + y) := by
    rw [div_le_div_iff₀ hxy_pos (by linarith)]; nlinarith [mul_pos hx hy]
  have hG := Gxy_ge_frac hx.le hy.le; have hC : 0 ≤ 16 + 16 * log 2 := by linarith [log_pos one_lt_two]
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hG) hC)
private noncomputable def fAux (v : ℝ) : ℝ := v - negMulLog (1 - v)
private lemma fAux_eq (v : ℝ) : fAux v = v + (1 - v) * log (1 - v) := by unfold fAux negMulLog; ring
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
  have heq : fAux = fun s => s + (1 - s) * log (1 - s) := funext fAux_eq; rw [heq]; have h := (hasDerivAt_id' v).fun_add hd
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
    have hlog := log_le_sub_one_of_pos h1v; have hmul := mul_le_mul_of_nonneg_left hlog h1v.le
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
            intro u hu; have h1u : 0 < 1 - u := by linarith [hu.2, hs.2, ht.2]
            have h1qu : 0 < 1 - q * u := by nlinarith [hu.1, hu.2, hs.2, ht.2]
            have ha1 : HasDerivAt (fun r => 1 - r) (-1) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u); rwa [zero_sub] at h
            have ha2 : HasDerivAt (fun r => 1 - q * r) (-q) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).const_mul q); rwa [mul_one, zero_sub] at h
            have hd1 : HasDerivAt (fun r => 1 / (1 - r)) (1 / (1 - u) ^ 2) u := by
              have h := (hasDerivAt_const u (1 : ℝ)).div ha1 h1u.ne'
              rwa [show (0 * (1 - u) - 1 * (-1)) / (1 - u) ^ 2 = 1 / (1 - u) ^ 2 by ring] at h
            have hd2 : HasDerivAt (fun r => q / (1 - q * r)) (q ^ 2 / (1 - q * u) ^ 2) u := by
              have h := (hasDerivAt_const u q).div ha2 h1qu.ne'
              rwa [show (0 * (1 - q * u) - q * (-q)) / (1 - q * u) ^ 2 = q ^ 2 / (1 - q * u) ^ 2 by ring] at h
            have hdl1 : HasDerivAt (fun r => -log (1 - r)) (1 / (1 - u)) u := by
              have h := (ha1.log h1u.ne').neg; rwa [show -((-1) / (1 - u)) = 1 / (1 - u) by ring] at h
            have hdl2 : HasDerivAt (fun r => log (1 - q * r)) (-q / (1 - q * u)) u := ha2.log h1qu.ne'
            have huq : HasDerivAt (fun r => r * q) q u := by have h := (hasDerivAt_id' u).mul_const q; rwa [one_mul] at h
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
          have h0 : ψ' 0 = 0 := (by simp [ψ']); rw [← h0]; exact hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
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
          intro s hs; have h1s : 0 < 1 - s := by linarith [hs.2, ht.2]
          have h1qs : 0 < 1 - q * s := by nlinarith [hs.1, hs.2, ht.2]
          have ha1 : HasDerivAt (fun u => 1 - u) (-1) s := by
            have h := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s); rwa [zero_sub] at h
          have ha2 : HasDerivAt (fun u => 1 - q * u) (-q) s := by
            have h := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul q); rwa [mul_one, zero_sub] at h
          have hdl1 : HasDerivAt (fun u => -log (1 - u)) (1 / (1 - s)) s := by
            have h := (ha1.log h1s.ne').neg; rwa [show -((-1) / (1 - s)) = 1 / (1 - s) by ring] at h
          have hdl2 : HasDerivAt (fun u => log (1 - q * u)) (-q / (1 - q * s)) s := ha2.log h1qs.ne'
          have hsq : HasDerivAt (fun u => u * q) q s := by have h := (hasDerivAt_id' s).mul_const q; rwa [one_mul] at h
          have hdf1 : HasDerivAt fAux (-log (1 - s)) s := fAux_hasDerivAt (by linarith [hs.2, ht.2])
          have hdf2 : HasDerivAt (fun u => fAux (q * u)) (-q * log (1 - q * s)) s := by
            have hmul : HasDerivAt (fun u => q * u) q s := by have h := (hasDerivAt_id' s).const_mul q; rwa [mul_one] at h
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
        have h0 : ψ 0 = 0 := (by simp [ψ, fAux, negMulLog]); rw [← h0]; exact hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
      let H : ℝ → ℝ := fun t => (q * fAux t - fAux (q * t)) / t ^ 2
      have hcontH : ContinuousOn H (Set.Icc v 1) :=
        ((continuousOn_const.mul fAux_continuous.continuousOn).sub
          (fAux_continuous.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun _ _ => Set.mem_univ _)).div
          (continuousOn_id.pow 2) fun t ht => pow_ne_zero 2 (by linarith [ht.1])
      have hderH : ∀ t ∈ Set.Ioo v 1, HasDerivAt H (ψ t / t ^ 3) t := by
        intro t ht; have ht0 : 0 < t := by linarith [ht.1]
        have h1qt : 0 < 1 - q * t := (by nlinarith [ht.1, ht.2]); have hdf1 : HasDerivAt fAux (-log (1 - t)) t := fAux_hasDerivAt ht.2
        have hdf2 : HasDerivAt (fun u => fAux (q * u)) (-q * log (1 - q * t)) t := by
          have hmul : HasDerivAt (fun u => q * u) q t := by have h := (hasDerivAt_id' t).const_mul q; rwa [mul_one] at h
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
      have hH1 : H 1 = negMulLog (1 - q) := (by simp [H, fAux, negMulLog]); rw [hH1] at hle; dsimp [H] at hle
      linarith [(div_le_iff₀ (sq_pos_of_pos hvpos)).mp hle]
private lemma delta_zero_le_of_le {q₁ q₂ : ℝ} (h10 : 0 < q₁) (h12 : q₁ ≤ q₂) (h21 : q₂ < 1) :
    negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
      q₁ * negMulLog ((2 * q₂ - 1) ^ 2) ≤ 10 * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂)) := by
  have h11 : q₁ < 1 := lt_of_le_of_lt h12 h21; have h20 : 0 < q₂ := lt_of_lt_of_le h10 h12
  set V₁ := 4 * q₁ * (1 - q₁); set V₂ := 4 * q₂ * (1 - q₂)
  set V := 4 * (q₁ * q₂) * (1 - q₁ * q₂); have hV1_0 : 0 ≤ V₁ := by nlinarith
  have hV1_1 : V₁ ≤ 1 := (by nlinarith [sq_nonneg (2 * q₁ - 1)]); have hV2_0 : 0 ≤ V₂ := by nlinarith
  have hV2_1 : V₂ ≤ 1 := by nlinarith [sq_nonneg (2 * q₂ - 1)]
  have hV_0 : 0 ≤ V := mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10.le h20.le))
    (by nlinarith only [h10, h11, h20, h21])
  have hV_1 : V ≤ 1 := by
    have : 1 - V = (2 * (q₁ * q₂) - 1) ^ 2 := (by dsimp [V]; ring); nlinarith only [this, sq_nonneg (2 * (q₁ * q₂) - 1)]
  have h1V1 : (2 * q₁ - 1) ^ 2 = 1 - V₁ := (by dsimp [V₁]; ring); have h1V2 : (2 * q₂ - 1) ^ 2 = 1 - V₂ := by dsimp [V₂]; ring
  have h1V : (2 * (q₁ * q₂) - 1) ^ 2 = 1 - V := by dsimp [V]; ring
  have hrew : negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
      q₁ * negMulLog ((2 * q₂ - 1) ^ 2) =
      (V - q₂ * V₁ - q₁ * V₂) + q₂ * fAux V₁ + q₁ * fAux V₂ - fAux V := by
    rw [h1V, h1V1, h1V2]; unfold fAux; ring
  have hVsub : V - q₂ * V₁ - q₁ * V₂ ≤ 0 := by
    have heq : V - q₂ * V₁ - q₁ * V₂ = -4 * q₁ * q₂ * (1 - q₁) * (1 - q₂) := (by dsimp [V, V₁, V₂]; ring); rw [heq]
    have hnn : 0 ≤ 4 * q₁ * q₂ * (1 - q₁) * (1 - q₂) := (by positivity); linarith only [hnn]
  have hq2V1_le : q₂ * V₁ ≤ V := by
    have heq : V - q₂ * V₁ = 4 * q₁ ^ 2 * q₂ * (1 - q₂) := by dsimp [V, V₁]; ring
    have hnn : 0 ≤ 4 * q₁ ^ 2 * q₂ * (1 - q₂) := (by positivity); linarith only [heq, hnn]
  have hf_mono : fAux (q₂ * V₁) ≤ fAux V :=
    fAux_mono ⟨mul_nonneg h20.le hV1_0, by nlinarith only [h20, h21, hV1_0, hV1_1]⟩ ⟨hV_0, hV_1⟩ hq2V1_le
  have hstep : negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
      q₁ * negMulLog ((2 * q₂ - 1) ^ 2) ≤ V₁ ^ 2 * negMulLog (1 - q₂) + q₁ * V₂ ^ 2 := by
    have h1 := fAux_sub_le h20 h21 hV1_0 hV1_1; have h2 := fAux_le_sq hV2_0 hV2_1
    have hq1_f : q₁ * fAux V₂ ≤ q₁ * V₂ ^ 2 := mul_le_mul_of_nonneg_left h2 h10.le; linarith only [hrew, hVsub, hf_mono, h1, hq1_f]
  set x := q₁ / (1 - q₁); set y := q₂ / (1 - q₂); have h1m : 0 < 1 - q₁ := by linarith only [h11]
  have h2m : 0 < 1 - q₂ := (by linarith only [h21]); have hx : 0 < x := div_pos h10 h1m
  have hy : 0 < y := div_pos h20 h2m; have hxy : x ≤ y := by dsimp [x, y]; rw [div_le_div_iff₀ h1m h2m]; nlinarith only [h12]
  have h1x : 0 < 1 + x := (by linarith only [hx]); have h1y : 0 < 1 + y := by linarith only [hy]
  have hxy_pos : 0 < (1 + x) * (1 + y) := mul_pos h1x h1y; have hPhi := Phi_eq_Gxy h10 h11 h20 h21
  suffices hmul : (1 + x) * (1 + y) * (V₁ ^ 2 * negMulLog (1 - q₂) + q₁ * V₂ ^ 2) ≤ 10 * Gxy x y by
    have hle1 : (1 + x) * (1 + y) *
        (negMulLog ((2 * (q₁ * q₂) - 1) ^ 2) - q₂ * negMulLog ((2 * q₁ - 1) ^ 2) -
          q₁ * negMulLog ((2 * q₂ - 1) ^ 2)) ≤
        (1 + x) * (1 + y) * (10 * (q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂))) := by
      have h1 := mul_le_mul_of_nonneg_left hstep hxy_pos.le; dsimp only at hPhi
      linarith only [h1, hmul, hPhi]
    exact le_of_mul_le_mul_left hle1 hxy_pos
  have hq1 : q₁ = x / (1 + x) := by dsimp [x]; field_simp [h1m.ne']; ring
  have hq2 : q₂ = y / (1 + y) := by dsimp [y]; field_simp [h2m.ne']; ring
  have h1q1 : 1 - q₁ = 1 / (1 + x) := by dsimp [x]; field_simp [h1m.ne']; ring
  have h1q2 : 1 - q₂ = 1 / (1 + y) := by dsimp [y]; field_simp [h2m.ne']; ring
  have hV1_eq : V₁ = 4 * x / (1 + x) ^ 2 := by dsimp [V₁]; rw [h1q1, hq1]; field_simp [h1x.ne']
  have hV2_eq : V₂ = 4 * y / (1 + y) ^ 2 := by dsimp [V₂]; rw [h1q2, hq2]; field_simp [h1y.ne']
  have hnml2 : negMulLog (1 - q₂) = log (1 + y) / (1 + y) := by unfold negMulLog; rw [h1q2, one_div, log_inv]; ring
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
        have h3 : 2 * y * (2 + x + y) ≤ 4 * y * (1 + y) := (by nlinarith only [hy, hxy]); linarith only [h1, h2, h3]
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
          have h6 : 0 ≤ 3 * (1 + x) * (1 - x) ^ 2 := mul_nonneg (by linarith only [h1x]) (sq_nonneg _); linarith only [h4, h5, h6]
        have hmulxy := mul_le_mul_of_nonneg_left hpoly (show 0 ≤ 4 * x * y by positivity)
        linarith only [hmulxy]
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (Gxy_ge_frac hx.le hy.le) (by norm_num))
    · have ht_gt1 : 1 < y / (1 + x) := (one_lt_div h1x).mpr hygt
      have hlogt_gt : log 2 < log (1 + y / (1 + x)) :=
        log_lt_log (by norm_num) (by linarith only [ht_gt1])
      have hlog2 : 0 < log 2 := log_pos one_lt_two
      have hlog_split : log (1 + y) ≤ (log (1 + x) / log 2 + 1) * log (1 + y / (1 + x)) := by
        have hlt : 1 + y ≤ (1 + x) * (1 + y / (1 + x)) := by
          have heq : (1 + x) * (1 + y / (1 + x)) = 1 + x + y := (by field_simp [h1x.ne']); linarith only [heq, hx]
        have hl1 : log (1 + y) ≤ log (1 + x) + log (1 + y / (1 + x)) := by
          calc log (1 + y) ≤ log ((1 + x) * (1 + y / (1 + x))) := log_le_log h1y hlt
            _ = log (1 + x) + log (1 + y / (1 + x)) := log_mul h1x.ne' (by linarith only [ht_gt1])
        have hlogx_nn : 0 ≤ log (1 + x) := log_nonneg (by linarith only [hx])
        have hdiv : log (1 + x) ≤ (log (1 + x) / log 2) * log (1 + y / (1 + x)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; exact mul_le_mul_of_nonneg_left hlogt_gt.le hlogx_nn
        linarith only [hl1, hdiv]
      have hpoly1 : x / (1 + x) ^ 3 ≤ 4 / 27 := by
        rw [div_le_div_iff₀ (pow_pos h1x 3) (by norm_num)]; have heq : 4 * (1 + x) ^ 3 - 27 * x = (2 * x - 1) ^ 2 * (x + 4) := by ring
        have hnn : 0 ≤ (2 * x - 1) ^ 2 * (x + 4) := mul_nonneg (sq_nonneg _) (by linarith only [hx]); linarith only [heq, hnn]
      have hpoly2 : x * log (1 + x) / (1 + x) ^ 3 ≤ 4 / 27 := by
        have hlogx : log (1 + x) ≤ x := by linarith only [log_le_sub_one_of_pos h1x]
        have hle1 : x * log (1 + x) / (1 + x) ^ 3 ≤ x ^ 2 / (1 + x) ^ 3 :=
          div_le_div_of_nonneg_right (by nlinarith only [hx, hlogx]) (pow_nonneg h1x.le 3)
        have hle2 : x ^ 2 / (1 + x) ^ 3 ≤ 4 / 27 := by
          rw [div_le_div_iff₀ (pow_pos h1x 3) (by norm_num)]
          have heq : 4 * (1 + x) ^ 3 - 27 * x ^ 2 = (x - 2) ^ 2 * (4 * x + 1) := by ring
          have hnn : 0 ≤ (x - 2) ^ 2 * (4 * x + 1) := mul_nonneg (sq_nonneg _) (by linarith only [hx]); linarith only [heq, hnn]
        exact hle1.trans hle2
      have hcoeff : 16 * (x / (1 + x) ^ 3) * (log (1 + x) / log 2 + 1) ≤ 6 := by
        have hsplit : 16 * (x / (1 + x) ^ 3) * (log (1 + x) / log 2 + 1) =
            16 * (x * log (1 + x) / (1 + x) ^ 3) / log 2 + 16 * (x / (1 + x) ^ 3) := by ring
        rw [hsplit]
        have h1 : 16 * (x * log (1 + x) / (1 + x) ^ 3) / log 2 ≤ 16 * (4 / 27) / log 2 :=
          div_le_div_of_nonneg_right (by linarith only [hpoly2]) hlog2.le
        have hgt := Real.log_two_gt_d9; have hdiv : 16 * (4 / 27) / log 2 ≤ 98 / 27 := by rw [div_le_iff₀ hlog2]; linarith only [hgt]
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
  have hd1 := delta_spec_le h10 h11 h20 h21; have hd2 := delta_zero_le h10 h11 h20 h21
  have hPhi_nn : 0 ≤ q₂ * h2 q₁ + q₁ * h2 q₂ - h2 (q₁ * q₂) := by
    have hx : 0 < q₁ / (1 - q₁) := div_pos h10 (by linarith); have hy : 0 < q₂ / (1 - q₂) := div_pos h20 (by linarith)
    have hPhi := Phi_eq_Gxy h10 h11 h20 h21; have hG := Gxy_ge_frac hx.le hy.le
    have hfrac_nn : 0 ≤ 2 * (q₁ / (1 - q₁)) * (q₂ / (1 - q₂)) / (2 + q₁ / (1 - q₁) + q₂ / (1 - q₂)) := by positivity
    have hG_nn : 0 ≤ Gxy (q₁ / (1 - q₁)) (q₂ / (1 - q₂)) := hfrac_nn.trans hG; dsimp only at hPhi; rw [← hPhi] at hG_nn
    exact nonneg_of_mul_nonneg_right hG_nn (by positivity)
  have hC : 16 + 16 * log 2 + 10 ≤ 37.1 := (by linarith [Real.log_two_lt_d9]); nlinarith only [hd1, hd2, hPhi_nn, hC]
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
      rw [hslope1, hslope2] at hrc; rw [div_le_div_iff₀ (sub_pos.mpr hsb) (sub_pos.mpr has)] at hrc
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
    intro t ht; have hm : 0 < (1 - t) / 2 := by linarith [ht.2]
    have hp : 0 < (1 + t) / 2 := (by linarith [ht.1]); have hm1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hp1 : 1 + t ≠ 0 := by linarith [ht.1]
    have ha1 : HasDerivAt (fun u => (1 - u) / 2) (-1 / 2) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).div_const 2; rwa [zero_sub] at h
    have ha2 : HasDerivAt (fun u => (1 + u) / 2) (1 / 2) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).div_const 2; rwa [zero_add] at h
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
    intro x hx y hy hxy; have hxm : 0 < (1 - x) / 2 := by linarith [hx.2]
    have hxp : 0 < (1 + x) / 2 := (by linarith [hx.1]); have hym : 0 < (1 - y) / 2 := by linarith [hy.2]
    have hyp : 0 < (1 + y) / 2 := by linarith [hy.1]
    have hprod_le : ((1 - y) / 2) * ((1 + y) / 2) ≤ ((1 - x) / 2) * ((1 + x) / 2) := by nlinarith [hx.1, hy.1]
    have hlog := log_le_log (mul_pos hym hyp) hprod_le; rw [log_mul hym.ne' hyp.ne', log_mul hxm.ne' hxp.ne'] at hlog
    dsimp [r']; linarith
  have hr0 : r 0 = 0 := (by simp [r]); have hr1 : r 1 = 0 := by norm_num [r, negMulLog]
  have hr_half : 1 / 20 ≤ r (1 / 2) := by
    have heq : r (1 / 2) = (3 * log 3 - 4 * log 2) / 4 := by
      unfold r negMulLog
      rw [show (1 - (1 : ℝ) / 2) / 2 = (4 : ℝ)⁻¹ by norm_num,
        show (1 + (1 : ℝ) / 2) / 2 = 3 / 4 by norm_num,
        log_inv, log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast; ring
    have hlog3 : 1 < log 3 := by
      have hexp : exp 1 < 3 := (by linarith [Real.exp_one_lt_d9]); simpa [log_exp] using log_lt_log (exp_pos 1) hexp
    have hlog2 := Real.log_two_lt_d9; linarith
  have hr_lb : 1 / 10 * min s (1 - s) ≤ r s := by
    rcases le_total s (1 / 2) with hle | hge
    · have hsec := concave_secant_of_deriv_antitone hs0 hle
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num)))
        (fun t ht => hderiv t ⟨ht.1, by linarith [ht.2]⟩)
        (hanti.mono (Set.Ioo_subset_Ioo_right (by norm_num)))
      rw [hr0] at hsec; have hmin : min s (1 - s) = s := min_eq_left (by linarith)
      rw [hmin]; nlinarith
    · have hsec := concave_secant_of_deriv_antitone hge hs1
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num)))
        (fun t ht => hderiv t ⟨by linarith [ht.1], ht.2⟩)
        (hanti.mono (Set.Ioo_subset_Ioo_left (by norm_num)))
      rw [hr1] at hsec; have hmin : min s (1 - s) = 1 - s := min_eq_right (by linarith)
      rw [hmin]; nlinarith
  have hnml_ub : negMulLog (s ^ 2) ≤ 2 * min s (1 - s) := by
    have hsq : negMulLog (s ^ 2) = 2 * s * negMulLog s := (by rw [sq, negMulLog_mul_nonneg hs0 hs0]; ring); rw [hsq]
    have h1 := negMulLog_le_one_sub hs0 hs1
    have h2 : 2 * s * negMulLog s ≤ 2 * s * (1 - s) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : s * (1 - s) ≤ min s (1 - s) := le_min (by nlinarith) (by nlinarith); linarith
  have hmin_nn : 0 ≤ min s (1 - s) := le_min hs0 (by linarith); linarith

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
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢; exact Finset.union_subset_union hp.1 hp.2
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
  have hSdisj : Disjoint S₁ S₂ := Disjoint.mono hS₁ hS₂ hdisj; rw [fourier_eq_fh_bool, fourier_eq_fh_bool]
  unfold fh
  have hchi : ∀ x, chi (S₁ ∪ S₂) x = chi S₁ x * chi S₂ x := fun x => by
    unfold chi; exact Finset.prod_union hSdisj
  have hpt : (fun x => sgn (g₁ x) * sgn (g₂ x) * chi (S₁ ∪ S₂) x) =
      fun x => (sgn (g₁ x) * chi S₁ x) * (sgn (g₂ x) * chi S₂ x) :=
    funext fun x => by rw [hchi]; ring
  rw [hpt]
  refine avg_mul_disjoint hdisj ?_ ?_
  · intro a b hab
    rw [hg₁ a b hab]; congr 1; exact Finset.prod_congr rfl fun i hi => by rw [hab i (hS₁ hi)]
  · intro a b hab
    rw [hg₂ a b hab]; congr 1; exact Finset.prod_congr rfl fun i hi => by rw [hab i (hS₂ hi)]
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
    rw [Finset.union_empty, fourier_empty_eq, fourier_empty_eq, fourier_empty_eq] at h0; linarith
  have hh2 := h2_xor_le (sub_nonneg.mpr (Zprob_le_one g₁)) (by linarith [Zprob_nonneg g₁])
    (sub_nonneg.mpr (Zprob_le_one g₂)) (by linarith [Zprob_nonneg g₂])
  rw [show 1 - (1 - Zprob g₁) = Zprob g₁ by ring, show 1 - (1 - Zprob g₂) = Zprob g₂ by ring] at hh2
  rw [show (fun x => xor (g₁ x) (g₂ x)) = F from rfl, hF_ent, hF_inf, hqF]; nlinarith
private lemma step_or {n : ℕ} {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    {g₁ g₂ : (Fin n → Bool) → Bool}
    (hg₁ : ∀ a b, (∀ i ∈ A₁, a i = b i) → g₁ a = g₁ b)
    (hg₂ : ∀ a b, (∀ i ∈ A₂, a i = b i) → g₂ a = g₂ b) (K : ℝ)
    (hinv1 : entB g₁ + 37.1 * h2 (1 - Zprob g₁) ≤ (K + 37.1 * log 2) * totalInfluence g₁)
    (hinv2 : entB g₂ + 37.1 * h2 (1 - Zprob g₂) ≤ (K + 37.1 * log 2) * totalInfluence g₂) :
    entB (fun x => g₁ x || g₂ x) + 37.1 * h2 (1 - Zprob (fun x => g₁ x || g₂ x)) ≤
      (K + 37.1 * log 2) * totalInfluence (fun x => g₁ x || g₂ x) := by
  let F : (Fin n → Bool) → Bool := fun x => g₁ x || g₂ x
  set q₁ := 1 - Zprob g₁; set q₂ := 1 - Zprob g₂
  have hq10 : 0 ≤ q₁ := sub_nonneg.mpr (Zprob_le_one g₁); have hq11 : q₁ ≤ 1 := by linarith [Zprob_nonneg g₁]
  have hq20 : 0 ≤ q₂ := sub_nonneg.mpr (Zprob_le_one g₂); have hq21 : q₂ ≤ 1 := by linarith [Zprob_nonneg g₂]
  rcases eq_or_lt_of_le hq10 with hq1z | hq1pos
  · have hZ1 : Zprob g₁ = 1 := by linarith
    have hg1t := (Zprob_eq_one_iff g₁).mp hZ1; have hFt : F = fun _ => true := funext fun x => by simp [F, hg1t x]
    rw [show (fun x => g₁ x || g₂ x) = F from rfl, hFt, entB_const, Zprob_const_true,
      sub_self, h2_zero, totalInfluence_const]; norm_num
  rcases eq_or_lt_of_le hq11 with hq1o | hq1lt
  · have hZ1 : Zprob g₁ = 0 := by linarith
    have hg1f := (Zprob_eq_zero_iff g₁).mp hZ1; have hFeq : F = g₂ := funext fun x => by simp [F, hg1f x]
    rw [show (fun x => g₁ x || g₂ x) = F from rfl, hFeq]; exact hinv2
  rcases eq_or_lt_of_le hq20 with hq2z | hq2pos
  · have hZ2 : Zprob g₂ = 1 := by linarith
    have hg2t := (Zprob_eq_one_iff g₂).mp hZ2; have hFt : F = fun _ => true := funext fun x => by simp [F, hg2t x]
    rw [show (fun x => g₁ x || g₂ x) = F from rfl, hFt, entB_const, Zprob_const_true,
      sub_self, h2_zero, totalInfluence_const]; norm_num
  rcases eq_or_lt_of_le hq21 with hq2o | hq2lt
  · have hZ2 : Zprob g₂ = 0 := by linarith
    have hg2f := (Zprob_eq_zero_iff g₂).mp hZ2; have hFeq : F = g₁ := funext fun x => by simp [F, hg2f x]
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
    intro S₁ hS₁ S₂ hS₂; have hS1sub := Finset.mem_powerset.mp hS₁
    have hS2sub := Finset.mem_powerset.mp hS₂; rw [fourier_eq_fh_bool]; dsimp [F]; simp_rw [sgn_or]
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
    simp only [Finset.union_empty, and_self, ↓reduceIte] at h; rw [h, hμ1, hμ2]; ring
  have hqF : 1 - Zprob F = q₁ * q₂ := by have h := fourier_empty_eq F; linarith
  have hF10 : ∀ S₁ ∈ A₁.powerset.erase ∅, fourier F S₁ = q₂ * fourier g₁ S₁ := fun S₁ hS₁ => by
    have hne := (Finset.mem_erase.mp hS₁).1; have h := hF_fourier S₁ (Finset.mem_erase.mp hS₁).2 ∅ (Finset.empty_mem_powerset A₂)
    simp only [Finset.union_empty, hne, false_and, ↓reduceIte, hμ2] at h; linarith
  have hF02 : ∀ S₂ ∈ A₂.powerset.erase ∅, fourier F S₂ = q₁ * fourier g₂ S₂ := fun S₂ hS₂ => by
    have hne := (Finset.mem_erase.mp hS₂).1; have h := hF_fourier ∅ (Finset.empty_mem_powerset A₁) S₂ (Finset.mem_erase.mp hS₂).2
    simp only [Finset.empty_union, hne, and_false, ↓reduceIte, hμ1] at h; linarith
  have hF12 : ∀ S₁ ∈ A₁.powerset.erase ∅, ∀ S₂ ∈ A₂.powerset.erase ∅,
      fourier F (S₁ ∪ S₂) = fourier g₁ S₁ * fourier g₂ S₂ / 2 := fun S₁ hS₁ S₂ hS₂ => by
    have hne1 := (Finset.mem_erase.mp hS₁).1; have hne2 := (Finset.mem_erase.mp hS₂).1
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
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at h; rw [h, sum_powerset_totalInfluence hg₁]
  have hI2 : ∑ S₂ ∈ A₂.powerset.erase ∅, (S₂.card : ℝ) * fourier g₂ S₂ ^ 2 = totalInfluence g₂ := by
    have h := Finset.add_sum_erase A₂.powerset (fun S => (S.card : ℝ) * fourier g₂ S ^ 2)
      (Finset.empty_mem_powerset A₂)
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add] at h; rw [h, sum_powerset_totalInfluence hg₂]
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
      rw [← Finset.add_sum_erase A₂.powerset _ (Finset.empty_mem_powerset A₂)]; simp only [Finset.union_empty]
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
      rw [← Finset.add_sum_erase A₂.powerset _ (Finset.empty_mem_powerset A₂)]; simp only [Finset.empty_union]; rw [hF00]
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
      rw [← Finset.add_sum_erase A₂.powerset _ (Finset.empty_mem_powerset A₂)]; simp only [Finset.union_empty]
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
  have hdel := delta_or_full_le hq1pos hq1lt hq2pos hq2lt; rw [show (fun x => g₁ x || g₂ x) = F from rfl, hF_ent, hF_inf, hqF]
  nlinarith only [hinv1, hinv2, hdel, hq1pos, hq2pos]

private theorem thm_comp_b2 (n : ℕ) (K : ℝ) (F : (Fin n → Bool) → Bool) (_hK : 0 ≤ K)
    (htree : ∃ S : Finset (Fin n), ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
      (∀ g A, (∀ a b, (∀ i ∈ A, a i = b i) → g a = g b) →
        entB g - negMulLog (fourier g ∅ ^ 2) ≤ K * totalInfluence g → P g A) →
      (∀ g A, P g A → P (!g ·) A) →
      (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ →
        P (fun x => g₁ x && g₂ x) (A₁ ∪ A₂) ∧ P (fun x => g₁ x || g₂ x) (A₁ ∪ A₂) ∧
        P (fun x => xor (g₁ x) (g₂ x)) (A₁ ∪ A₂)) →
      P F S) :
    entB F ≤ (K + 37.1 * log 2) * totalInfluence F := by
  obtain ⟨S, hP⟩ := htree
  let Q : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop := fun f A =>
    (∀ a b, (∀ i ∈ A, a i = b i) → f a = f b) ∧
      entB f + 37.1 * h2 (1 - Zprob f) ≤ (K + 37.1 * log 2) * totalInfluence f
  have hQ : Q F S := by
    refine hP Q ?_ ?_ ?_
    · intro g A hdep hleaf
      refine ⟨hdep, ?_⟩
      set q := min (Zprob g) (1 - Zprob g)
      have hqhalf : q ≤ 1 / 2 := by
        rcases le_total (Zprob g) (1 - Zprob g) with h | h
        · rw [show q = Zprob g from min_eq_left h]; linarith
        · rw [show q = 1 - Zprob g from min_eq_right h]; linarith
      set s := 1 - 2 * q; have hs0 : 0 ≤ s := by linarith
      have hs1 : s ≤ 1 := by
        have hq0 : 0 ≤ q := le_min (Zprob_nonneg g) (sub_nonneg.mpr (Zprob_le_one g)); linarith
      have hsq_eq : fourier g ∅ ^ 2 = s ^ 2 := by
        rw [fourier_empty_eq]
        rcases le_total (Zprob g) (1 - Zprob g) with h | h
        · have hq : q = Zprob g := min_eq_left h; dsimp [s]; rw [hq]
        · have hq : q = 1 - Zprob g := min_eq_right h; dsimp [s]; rw [hq]; ring
      have hh2_eq : h2 (1 - Zprob g) = negMulLog ((1 - s) / 2) + negMulLog ((1 + s) / 2) := by
        rw [show (1 - s) / 2 = q by dsimp [s]; ring, show (1 + s) / 2 = 1 - q by dsimp [s]; ring]
        rcases le_total (Zprob g) (1 - Zprob g) with h | h
        · rw [show q = Zprob g from min_eq_left h, h2_symm]; rfl
        · rw [show q = 1 - Zprob g from min_eq_right h]; rfl
      have hcancel := leaf_harper_cancel hs0 hs1; have hharp : 2 * q * log (1 / q) ≤ log 2 * totalInfluence g := thm_harper n g
      have hq_rew : 2 * q * log (1 / q) = 2 * negMulLog ((1 - s) / 2) := by
        rw [show (1 - s) / 2 = q by dsimp [s]; ring]; unfold negMulLog; rw [one_div, log_inv]; ring
      rw [hq_rew] at hharp; rw [hsq_eq] at hleaf; rw [hh2_eq]; nlinarith
    · intro g A ⟨hdep, hinv⟩
      refine ⟨fun a b hab => by dsimp only; rw [hdep a b hab], step_not g K hinv⟩
    · intro g₁ g₂ A₁ A₂ hdisj ⟨hdep1, hinv1⟩ ⟨hdep2, hinv2⟩
      have hdep_bin : ∀ op : Bool → Bool → Bool,
          ∀ a b, (∀ i ∈ A₁ ∪ A₂, a i = b i) → op (g₁ a) (g₂ a) = op (g₁ b) (g₂ b) := fun op a b hab => by
        rw [hdep1 a b fun i hi => hab i (Finset.mem_union_left A₂ hi),
          hdep2 a b fun i hi => hab i (Finset.mem_union_right A₁ hi)]
      refine ⟨⟨hdep_bin and, ?_⟩, ⟨hdep_bin or, step_or hdisj hdep1 hdep2 K hinv1 hinv2⟩,
        ⟨hdep_bin xor, step_xor hdisj hdep1 hdep2 K hinv1 hinv2⟩⟩
      have hdm : (fun x => g₁ x && g₂ x) = fun x => !((!g₁ x) || (!g₂ x)) :=
        funext fun x => by cases g₁ x <;> cases g₂ x <;> rfl
      rw [hdm]
      exact step_not _ K (step_or hdisj (fun a b hab => by rw [hdep1 a b hab])
        (fun a b hab => by rw [hdep2 a b hab]) K (step_not g₁ K hinv1) (step_not g₂ K hinv2))
  have hh2_nn : 0 ≤ h2 (1 - Zprob F) :=
    h2_nonneg (sub_nonneg.mpr (Zprob_le_one F)) (by linarith [Zprob_nonneg F])
  linarith [hQ.2]

/-! ### Part 5b: Block-Peeling & Theorem 2 — Overlapping $B_2$ Composition Closure (`Peel-Overlap-B2`) -/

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
    have h1p : 0 < 1 + u := (by linarith [hu.1]); have h1m : 0 < 1 - u := by linarith [hu.2]
    have h1q : 0 < 1 + u ^ 2 := by positivity
    have ha1 : HasDerivAt (fun x : ℝ => 1 + x) 1 u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
    have ha2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have ha3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)
    exact (((ha1.fun_pow 2).fun_mul (ha1.log h1p.ne')).fun_add ((ha2.fun_pow 2).fun_mul (ha2.log h1m.ne'))).fun_sub
      (ha3.fun_mul (ha3.log h1q.ne')) |>.congr_deriv (by dsimp [g]; field_simp [h1p.ne', h1m.ne', h1q.ne']; ring)
  have hdg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (4 + 2 * log ((1 - u ^ 2) / (1 + u ^ 2)) - 4 * u ^ 2 / (1 + u ^ 2)) u := fun u hu => by
    have h1p : 0 < 1 + u := (by linarith [hu.1]); have h1m : 0 < 1 - u := by linarith [hu.2]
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
        have h1m : 0 < 1 - u ^ 2 := (by nlinarith [hu.1, hu.2]); have h1q : 0 < 1 + u ^ 2 := by positivity
        have hlog := log_nonpos (div_nonneg h1m.le h1q.le) ((div_le_one h1q).mpr (by nlinarith))
        have hfr : 0 ≤ 4 * u ^ 2 / (1 + u ^ 2) := (by positivity); linarith
    intro u hu; have h0 : g 0 - 4 * 0 = 0 := (by simp [g]); linarith [hanti ⟨le_rfl, zero_le_one⟩ hu hu.1]
  have hanti_f : AntitoneOn (fun u => f u - 2 * u ^ 2) (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (hf_cont.sub (continuousOn_const.mul (continuousOn_pow 2))) ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact ((hdf u hu).fun_sub ((hasDerivAt_pow 2 u).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      rw [((hdf u hu).fun_sub ((hasDerivAt_pow 2 u).const_mul 2)).deriv]; have hgu := hg_le u (Set.Ioo_subset_Icc_self hu)
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; linarith
  have hf0 : f 0 - 2 * 0 ^ 2 = 0 := by simp [f]
  have hle := hanti_f ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0; dsimp only [f] at hle hf0; linarith
private lemma two_pt_gross_lsi (a b : ℝ) :
    negMulLog (a ^ 2 + b ^ 2) - 2 * b ^ 2 ≤ (negMulLog ((a + b) ^ 2) + negMulLog ((a - b) ^ 2)) / 2 := by
  set x := |a + b|; set y := |a - b|
  by_cases hxy0 : x + y = 0
  · have hx0 : a + b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (a + b), abs_nonneg (a - b)])
    have hy0 : a - b = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (a + b), abs_nonneg (a - b)]); have ha : a = 0 := by linarith
    have hb : b = 0 := (by linarith); simp [ha, hb]
  have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith [abs_nonneg (a + b), abs_nonneg (a - b)]) (Ne.symm hxy0)
  set r := (x + y) / 2; have hr_pos : 0 < r := (by dsimp [r]; linarith); set t := |x - y| / (x + y)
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
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; have h4b : (2 * |b|) ^ 2 = 4 * b ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    rw [show r ^ 2 * (2 * t ^ 2) = 2 * (r * t) ^ 2 by ring, hrt]; linarith
  have hmul_1d := mul_le_mul_of_nonneg_left (two_pt_gross_lsi_1d ht0 ht1) (sq_nonneg r)
  rw [hab_eq, hnml_pair, hnml_sum, hnml_scale (1 + t) (by linarith), hnml_scale (1 - t) (by linarith)]; linarith
private def restr {n : ℕ} (f : (Fin n → Bool) → Bool) (B : Finset (Fin n))
    (z x : Fin n → Bool) : Bool :=
  f (fun i => if i ∈ B then x i else z i)

private lemma avg_restr_pair {n : ℕ} (B : Finset (Fin n)) (g : (Fin n → Bool) → ℝ) :
    avg (fun z => avg (fun x => g (fun i => if i ∈ B then x i else z i))) = avg g := by
  let mix : (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) :=
    fun z x i => if i ∈ B then x i else z i
  have hsum : ∑ p : (Fin n → Bool) × (Fin n → Bool), g (mix p.1 p.2) =
      ∑ p : (Fin n → Bool) × (Fin n → Bool), g p.1 := by
    refine Finset.sum_bij (fun p _ => (mix p.1 p.2, mix p.2 p.1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p _ q _ heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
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
    rw [← Finset.mul_sum]; have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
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
    simp_rw [hpt]; exact avg_restr_pair B (fun y => if f y != f (fl y i) then (1 : ℝ) else 0)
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
        negMulLog (fourier g T ^ 2 + fourier g (insert i T) ^ 2)) +
      2 * ∑ T : Finset (Fin n) with i ∈ T, fourier g T ^ 2 := by
  have hfg : ∀ (b : Bool) (T : Finset (Fin n)), i ∉ T →
      fourier (fun x => g (Function.update x i b)) T =
        fourier g T + sgn b * fourier g (insert i T) := fun b T hiT => by
    simp_rw [fourier_eq_fh_bool]; unfold fh; rw [← avg_const_mul, ← avg_add]
    have hpt : ∀ x, sgn (g x) * chi T x + sgn b * (sgn (g x) * chi (insert i T) x) =
        if x i = b then 2 * (sgn (g x) * chi T x) else 0 := fun x => by
      have hchi : chi (insert i T) x = sgn (x i) * chi T x := by unfold chi; rw [Finset.prod_insert hiT]
      rw [hchi]; cases b <;> cases hx : x i <;> cases g x <;> simp [sgn] <;> ring
    simp_rw [hpt]
    have hpair : ∀ x, sgn (g (Function.update x i b)) * chi T x =
        ((if x i = b then 2 * (sgn (g x) * chi T x) else 0) +
         (if fl x i i = b then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) / 2 := fun x => by
      rw [chi_flip T x i, if_neg hiT]
      by_cases hxb : x i = b
      · have hu : Function.update x i b = x := by ext k; by_cases hk : k = i <;> simp [hk, hxb]
        have hflb : fl x i i ≠ b := (by simp [fl, hxb]); rw [hu, if_pos hxb, if_neg hflb]; ring
      · have hu : Function.update x i b = fl x i := by
          ext k; by_cases hk : k = i
          · subst hk; simp [fl]; cases hxi : x k <;> cases b <;> simp_all
          · simp [fl, hk]
        have hflb : fl x i i = b := (by simp [fl]; cases hxi : x i <;> cases b <;> simp_all); rw [hu, if_neg hxb, if_pos hflb]; ring
    simp_rw [hpair]
    have hsp : avg (fun x => ((if x i = b then 2 * (sgn (g x) * chi T x) else 0) +
          (if fl x i i = b then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) / 2) =
        (1 / 2 : ℝ) * (avg (fun x => if x i = b then 2 * (sgn (g x) * chi T x) else 0) +
          avg (fun x => if fl x i i = b then 2 * (sgn (g (fl x i)) * chi T (fl x i)) else 0)) := by
      rw [← avg_add, ← avg_const_mul]; exact congrArg avg (funext fun _ => by ring)
    rw [hsp, avg_flip i (fun x => if x i = b then 2 * (sgn (g x) * chi T x) else 0)]; ring
  have hent_b : ∀ b : Bool, entB (fun x => g (Function.update x i b)) = ∑ T with i ∉ T,
      negMulLog ((fourier g T + sgn b * fourier g (insert i T)) ^ 2) := fun b => by
    have hdep : ∀ x y, (∀ j ∈ Finset.univ.erase i, x j = y j) →
        g (Function.update x i b) = g (Function.update y i b) := fun x y hxy => by
      congr 1; ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [hji, hxy j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
    unfold entB; rw [← Finset.sum_subset (Finset.filter_subset (fun T : Finset (Fin n) => i ∉ T) Finset.univ)]
    · exact Finset.sum_congr rfl fun T hT => by rw [hfg b T (Finset.mem_filter.mp hT).2]
    · intro T _ hT
      have hiT : i ∈ T := by by_contra h; exact hT (Finset.mem_filter.mpr ⟨Finset.mem_univ T, h⟩)
      rw [fourier_zero_of_dep hdep (fun h => (Finset.mem_erase.mp (h hiT)).1 rfl), zero_pow two_ne_zero, negMulLog_zero]
  have hcomb : (∑ T with i ∉ T, negMulLog (fourier g T ^ 2 + fourier g (insert i T) ^ 2)) -
      2 * ∑ T with i ∈ T, fourier g T ^ 2 ≤
      (entB (fun x => g (Function.update x i false)) + entB (fun x => g (Function.update x i true))) / 2 := by
    rw [sum_filter_insert i (fun T => fourier g T ^ 2), hent_b false, hent_b true, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun T _ => ?_
    simpa [sgn, sub_eq_add_neg] using two_pt_gross_lsi (fourier g T) (fourier g (insert i T))
  linarith
private lemma single_coord_peel_h2 {n : ℕ} (g : (Fin n → Bool) → Bool) (i : Fin n) :
    entB g ≤ (entB (fun x => g (Function.update x i false)) +
      entB (fun x => g (Function.update x i true))) / 2 + h2 (inf g i) + 2 * inf g i := by
  have h1 := single_coord_peel_bool g i
  have h2' := ent_one_bit_subadd (fun S => fourier g S ^ 2) i (fun _ => sq_nonneg _) (parseval_bool g)
  change entB g - _ ≤ h2 (inf g i) at h2'; change entB g - _ ≤ (entB g - _) + 2 * inf g i at h1
  linarith
private lemma block_peel_bool {n : ℕ} (W : Finset (Fin n)) :
    ∀ F : (Fin n → Bool) → Bool,
      entB F ≤ avg (fun z => entB (restr F Wᶜ z)) + (∑ j ∈ W, h2 (inf F j)) + 2 * ∑ j ∈ W, inf F j := by
  induction W using Finset.induction with
  | empty =>
    intro F
    have hr : ∀ z, restr F (∅ : Finset (Fin n))ᶜ z = F := fun z => funext fun x => by
      unfold restr; congr 1; ext i; simp
    simp_rw [hr, avg_const, Finset.sum_empty]; linarith
  | @insert i W hi ih =>
    intro F
    let F0 : (Fin n → Bool) → Bool := fun x => F (Function.update x i false)
    let F1 : (Fin n → Bool) → Bool := fun x => F (Function.update x i true)
    have hstep := single_coord_peel_h2 F i; have ih0 := ih F0
    have ih1 := ih F1
    have hrestr_eq : (avg (fun z => entB (restr F0 Wᶜ z)) + avg (fun z => entB (restr F1 Wᶜ z))) / 2 =
        avg (fun z => entB (restr F (insert i W)ᶜ z)) := by
      have h0 : ∀ z, restr F0 Wᶜ z = restr F (insert i W)ᶜ (Function.update z i false) := fun z => funext fun x => by
        dsimp [F0, restr]; congr 1; ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      have h1 : ∀ z, restr F1 Wᶜ z = restr F (insert i W)ᶜ (Function.update z i true) := fun z => funext fun x => by
        dsimp [F1, restr]; congr 1; ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      simp_rw [h0, h1]; exact avg_update_pair i (fun z => entB (restr F (insert i W)ᶜ z))
    have hinf_avg : ∀ j ∈ W, (inf F0 j + inf F1 j) / 2 = inf F j := fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj); rw [inf_eq_avg_piv, inf_eq_avg_piv, inf_eq_avg_piv]
      have hfl_u : ∀ (x : Fin n → Bool) (b : Bool),
          Function.update (fl x j) i b = fl (Function.update x i b) j := fun x b => by
        ext k; by_cases hki : k = i
        · subst hki; simp [fl, hji.symm]
        · by_cases hkj : k = j
          · subst hkj; simp [fl, hji]
          · simp [fl, hki, hkj]
      have h0 : ∀ x, (if F0 x != F0 (fl x j) then (1 : ℝ) else 0) =
          (if F (Function.update x i false) != F (fl (Function.update x i false) j) then (1 : ℝ) else 0) :=
        fun x => by simp only [F0, hfl_u]
      have h1 : ∀ x, (if F1 x != F1 (fl x j) then (1 : ℝ) else 0) =
          (if F (Function.update x i true) != F (fl (Function.update x i true) j) then (1 : ℝ) else 0) :=
        fun x => by simp only [F1, hfl_u]
      simp_rw [h0, h1]; exact avg_update_pair i (fun y => if F y != F (fl y j) then (1 : ℝ) else 0)
    have hh2_sum : (∑ j ∈ W, h2 (inf F0 j) + ∑ j ∈ W, h2 (inf F1 j)) / 2 ≤ ∑ j ∈ W, h2 (inf F j) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have hc := h2_concaveOn.2 ⟨inf_nonneg F0 j, inf_le_one F0 j⟩ ⟨inf_nonneg F1 j, inf_le_one F1 j⟩
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hc; have hmid : (1 / 2 : ℝ) * inf F0 j + 1 / 2 * inf F1 j = inf F j := by linarith [hinf_avg j hj]
      rw [hmid] at hc; linarith
    have hinf_sum : (∑ j ∈ W, inf F0 j + ∑ j ∈ W, inf F1 j) / 2 = ∑ j ∈ W, inf F j := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun j hj => hinf_avg j hj
    rw [Finset.sum_insert hi, Finset.sum_insert hi]; linarith

private theorem thm2_peel_overlap_b2 (n : ℕ) (K : ℝ) (F : (Fin n → Bool) → Bool) (W : Finset (Fin n))
    (hK : 0 ≤ K)
    (htree : ∀ z : Fin n → Bool, ∃ S : Finset (Fin n), ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
      (∀ g A, (∀ a b, (∀ i ∈ A, a i = b i) → g a = g b) →
        entB g - negMulLog (fourier g ∅ ^ 2) ≤ K * totalInfluence g → P g A) →
      (∀ g A, P g A → P (!g ·) A) →
      (∀ g₁ g₂ A₁ A₂, Disjoint A₁ A₂ → P g₁ A₁ → P g₂ A₂ →
        P (fun x => g₁ x && g₂ x) (A₁ ∪ A₂) ∧ P (fun x => g₁ x || g₂ x) (A₁ ∪ A₂) ∧
        P (fun x => xor (g₁ x) (g₂ x)) (A₁ ∪ A₂)) →
      P (restr F Wᶜ z) S) :
    entB F ≤ (K + 37.1 * log 2 + (#W : ℝ)) * totalInfluence F := by
  have hpeel := block_peel_bool W F
  have hslice : avg (fun z => entB (restr F Wᶜ z)) ≤
      (K + 37.1 * log 2) * avg (fun z => totalInfluence (restr F Wᶜ z)) := by
    rw [← avg_const_mul]; exact avg_mono fun z => thm_comp_b2 n K (restr F Wᶜ z) hK (htree z)
  have hinf_restr : avg (fun z => totalInfluence (restr F Wᶜ z)) = ∑ j ∈ Wᶜ, inf F j := by
    simp_rw [totalInfluence_eq_sum_piv]; rw [avg_sum]
    have hpt : ∀ j : Fin n, avg (fun z => avg (fun x => if restr F Wᶜ z x != restr F Wᶜ z (fl x j) then (1 : ℝ) else 0)) =
        if j ∈ Wᶜ then inf F j else 0 := fun j => by
      rw [avg_restr_piv_coord, inf_eq_avg_piv]
    simp_rw [hpt, ← Finset.sum_filter]; refine Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  have hcoord : ∑ j ∈ W, h2 (inf F j) ≤ (#W : ℝ) * totalInfluence F := by
    calc ∑ j ∈ W, h2 (inf F j) ≤ ∑ _j ∈ W, totalInfluence F := Finset.sum_le_sum fun j _ => thm1_harper_coord F j
      _ = (#W : ℝ) * totalInfluence F := by simp
  have hC0_ge2 : 2 ≤ K + 37.1 * log 2 := by linarith [Real.log_two_gt_d9]
  have hIW_nn : 0 ≤ ∑ j ∈ W, inf F j := Finset.sum_nonneg fun j _ => inf_nonneg F j
  have h2IW : 2 * ∑ j ∈ W, inf F j ≤ (K + 37.1 * log 2) * ∑ j ∈ W, inf F j :=
    mul_le_mul_of_nonneg_right hC0_ge2 hIW_nn
  have hsplit : (∑ j ∈ Wᶜ, inf F j) + ∑ j ∈ W, inf F j = totalInfluence F := by
    rw [Finset.sum_compl_add_sum, sum_inf_eq_totalInfluence]
  have hcomb : (K + 37.1 * log 2) * (∑ j ∈ Wᶜ, inf F j) + (K + 37.1 * log 2) * (∑ j ∈ W, inf F j) =
      (K + 37.1 * log 2) * totalInfluence F := by rw [← mul_add, hsplit]
  rw [hinf_restr] at hslice; linarith

/-! ### Part 6: Theorem 3 — Exact 3-Line Pointwise Conservation Law (`OP6-2A`) -/

private lemma avg_restr_inf {n : ℕ} (f : (Fin n → Bool) → Bool) (R : Finset (Fin n)) {i : Fin n} (hi : i ∈ R) :
    avg (fun z => inf (restr f R z) i) = inf f i := by
  simp_rw [inf_eq_avg_piv]; rw [avg_restr_piv_coord, if_pos hi]
private lemma ent_le_sum_h2_of_dep {n : ℕ} (W : Finset (Fin n)) :
    ∀ p : Finset (Fin n) → ℝ, (∀ S, 0 ≤ p S) → (∑ S, p S = 1) →
      (∀ S, ¬S ⊆ W → p S = 0) → ∑ S, negMulLog (p S) ≤ ∑ i ∈ W, h2 (∑ S with i ∈ S, p S) := by
  induction W using Finset.induction with
  | empty =>
    intro p _ hp1 hsupp
    have h0 : ∀ S : Finset (Fin n), S ≠ ∅ → p S = 0 := fun S hS =>
      hsupp S fun h => hS (Finset.subset_empty.mp h)
    have hp_empty : p ∅ = 1 := by
      rw [← hp1]; symm; exact Finset.sum_eq_single ∅ (fun S _ hS => h0 S hS) (fun h => (h (Finset.mem_univ ∅)).elim)
    have hsum0 : ∑ S : Finset (Fin n), negMulLog (p S) = 0 := by
      rw [Finset.sum_eq_single ∅ (fun S _ hS => by rw [h0 S hS, negMulLog_zero])
        (fun h => (h (Finset.mem_univ ∅)).elim), hp_empty, negMulLog_one]
    simp [hsum0]
  | @insert i W hi ih =>
    intro p hp0 hp1 hsupp
    let q : Finset (Fin n) → ℝ := fun T => if i ∈ T then 0 else p T + p (insert i T)
    have hq0 : ∀ T, 0 ≤ q T := fun T => by
      dsimp [q]; by_cases h : i ∈ T <;> [simp [h]; (rw [if_neg h]; exact add_nonneg (hp0 _) (hp0 _))]
    have hq1 : ∑ T, q T = 1 := by
      have h1 : ∑ T : Finset (Fin n), q T = ∑ T with i ∉ T, (p T + p (insert i T)) := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun T _ => by dsimp [q]; by_cases h : i ∈ T <;> simp [h]
      rw [h1, Finset.sum_add_distrib, ← sum_filter_insert i p, add_comm,
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => i ∈ S) p, hp1]
    have hq_supp : ∀ T, ¬T ⊆ W → q T = 0 := fun T hTW => by
      dsimp [q]; by_cases hiT : i ∈ T
      · simp [hiT]
      · rw [if_neg hiT]
        have h1 : ¬T ⊆ insert i W := fun h => hTW fun x hx => by
          rcases Finset.mem_insert.mp (h hx) with rfl | hxW
          · exact (hiT hx).elim
          · exact hxW
        have h2 : ¬insert i T ⊆ insert i W := fun h => hTW fun x hx => by
          rcases Finset.mem_insert.mp (h (Finset.mem_insert_of_mem hx)) with rfl | hxW
          · exact (hiT hx).elim
          · exact hxW
        rw [hsupp T h1, hsupp (insert i T) h2, add_zero]
    have hq_ent : ∑ T, negMulLog (q T) = ∑ T with i ∉ T, negMulLog (p T + p (insert i T)) := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun T _ => by
        dsimp [q]; by_cases h : i ∈ T <;> simp [h]
    have hq_inf : ∀ j ∈ W, (∑ T with j ∈ T, q T) = ∑ S with j ∈ S, p S := fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      have h1 : ∑ T with j ∈ T, q T = ∑ T with i ∉ T, (if j ∈ T then p T + p (insert i T) else 0) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        dsimp [q]; by_cases hiT : i ∈ T <;> by_cases hjT : j ∈ T <;> simp [hiT, hjT]
      rw [h1]; have h2 : ∑ S with j ∈ S, p S = ∑ S, (if j ∈ S then p S else 0) := Finset.sum_filter _ _
      rw [h2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S => i ∈ S),
        sum_filter_insert i (fun S => if j ∈ S then p S else 0), add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hjT : j ∈ T
      · rw [if_pos hjT, if_pos hjT, if_pos (Finset.mem_insert_of_mem hjT)]
      · rw [if_neg hjT, if_neg hjT, if_neg (by simp [hji, hjT]), add_zero]
    have hstep := ent_one_bit_subadd p i hp0 hp1; have hih := ih q hq0 hq1 hq_supp
    rw [hq_ent] at hih; rw [Finset.sum_insert hi]
    have hsum_eq : ∑ j ∈ W, h2 (∑ T with j ∈ T, q T) = ∑ j ∈ W, h2 (∑ S with j ∈ S, p S) :=
      Finset.sum_congr rfl fun j hj => by rw [hq_inf j hj]
    linarith

private theorem thm3_op6_2a {n : ℕ} (f : (Fin n → Bool) → Bool) (R : Finset (Fin n)) :
    let q z := inf (restr f R z)
    let e i := negMulLog (inf f i) - avg (negMulLog ∘ (q · i))
    let tc z := (∑ i ∈ R, h2 (q z i)) - entB (restr f R z)
    (∑ i ∈ R, e i) + avg tc + avg (entB ∘ restr f R) +
      avg (fun z => ∑ i ∈ R, (q z i - negMulLog (1 - q z i))) =
      (∑ i ∈ R, negMulLog (inf f i)) + ∑ i ∈ R, inf f i ∧
    (∀ z, 0 ≤ tc z) ∧ (∀ i ∈ R, 0 ≤ e i) := by
  intro q e tc
  refine ⟨?_, ?_, ?_⟩
  · have htc_add : avg tc + avg (entB ∘ restr f R) = ∑ i ∈ R, avg (fun z => h2 (q z i)) := by
      rw [← avg_add, show (fun z => tc z + (entB ∘ restr f R) z) = fun z => ∑ i ∈ R, h2 (q z i) from
        funext fun z => by dsimp [tc]; ring, avg_sum]
    have hbeta : avg (fun z => ∑ i ∈ R, (q z i - negMulLog (1 - q z i))) =
        ∑ i ∈ R, (inf f i - avg (fun z => negMulLog (1 - q z i))) := by
      rw [avg_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [avg_sub, show avg (fun z => q z i) = inf f i from avg_restr_inf f R hi]
    have hh2_split : ∀ i ∈ R, avg (fun z => h2 (q z i)) =
        avg (negMulLog ∘ (q · i)) + avg (fun z => negMulLog (1 - q z i)) := fun i _ => by
      dsimp [h2]; rw [← avg_add]; rfl
    rw [add_assoc (∑ i ∈ R, e i), htc_add, hbeta]
    calc (∑ i ∈ R, e i) + (∑ i ∈ R, avg (fun z => h2 (q z i))) +
          ∑ i ∈ R, (inf f i - avg (fun z => negMulLog (1 - q z i)))
        = ∑ i ∈ R, (e i + avg (fun z => h2 (q z i)) + (inf f i - avg (fun z => negMulLog (1 - q z i)))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = ∑ i ∈ R, (negMulLog (inf f i) + inf f i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hh2_split i hi]; dsimp [e]; ring
      _ = (∑ i ∈ R, negMulLog (inf f i)) + ∑ i ∈ R, inf f i := Finset.sum_add_distrib
  · intro z
    have hdep : ∀ a b, (∀ i ∈ R, a i = b i) → restr f R z a = restr f R z b := fun a b hab => by
      unfold restr; congr 1; ext i; by_cases hi : i ∈ R <;> simp [hi, hab]
    have hle := ent_le_sum_h2_of_dep R (fun S => fourier (restr f R z) S ^ 2)
      (fun _ => sq_nonneg _) (parseval_bool _)
      (fun S hS => by rw [fourier_zero_of_dep hdep hS, zero_pow two_ne_zero])
    dsimp [tc, q, inf, entB]; linarith
  · intro i hi
    have hcomb := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := fun _ : Fin n → Bool => (2 : ℝ)⁻¹ ^ n)
      (p := fun z => q z i)
      (fun _ _ => by positivity)
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
          have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          field_simp)
      (fun z _ => inf_nonneg (restr f R z) i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hcomb
    have havg_q : (2 : ℝ)⁻¹ ^ n * ∑ z : Fin n → Bool, q z i = inf f i := avg_restr_inf f R hi; rw [havg_q] at hcomb
    dsimp [e]; unfold avg; simp only [Function.comp_apply]; linarith

/-! ### Part 7: Theorem 4 — Exact `{1, i}` Anatomy & Marginal/Bipartite-MI Squaring (`P66-1A/1B`) -/

private lemma B_half_nonneg {V : ℝ} (hV0 : 0 ≤ V) (hV1 : V ≤ 1) : 0 ≤ h2 (V / 2) - h2 V / 2 := by
  have hc := h2_concaveOn.2 ⟨le_rfl, zero_le_one⟩ ⟨hV0, hV1⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, h2_zero, mul_zero, zero_add] at hc; rw [show (1 / 2 : ℝ) * V = V / 2 by ring] at hc; linarith
private lemma B_half_le_log2 {V : ℝ} (hV0 : 0 ≤ V) (hV1 : V ≤ 1) :
    h2 (V / 2) - h2 V / 2 ≤ log 2 * V := by
  have hB_eq : h2 (V / 2) - h2 V / 2 =
      (log 2 / 2) * V + negMulLog (1 - V / 2) - negMulLog (1 - V) / 2 := by
    unfold h2
    have hn : negMulLog (V / 2) = negMulLog V / 2 + (log 2 / 2) * V := by
      rw [show V / 2 = (1 / 2) * V by ring, negMulLog_mul_nonneg (by norm_num) hV0]
      have h12 : negMulLog (1 / 2 : ℝ) = log 2 / 2 := (by unfold negMulLog; rw [one_div, log_inv]; ring); rw [h12]; ring
    linarith
  rw [hB_eq]
  let g : ℝ → ℝ := fun u => (log 2 / 2) * u + (1 - u / 2) * log (1 - u / 2) - (1 / 2) * ((1 - u) * log (1 - u))
  suffices hg : 0 ≤ g V by dsimp [g, negMulLog] at hg ⊢; linarith
  have hg0 : g 0 = 0 := (by simp [g]); have hg1 : g 1 = 0 := by dsimp [g]; norm_num; rw [one_div, log_inv]; ring
  have hcont : ContinuousOn g (Set.Icc 0 1) := by
    refine (((continuousOn_const.mul continuousOn_id).add
      (Real.continuous_mul_log.continuousOn.comp
        (continuousOn_const.sub (continuousOn_id.div_const 2)) (fun _ _ => Set.mem_univ _))).sub
      (continuousOn_const.mul (Real.continuous_mul_log.continuousOn.comp
        (continuousOn_const.sub continuousOn_id) (fun _ _ => Set.mem_univ _))))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g ((1 / 2) * log (4 * (1 - u) / (2 - u))) u := by
    intro u hu; have h1m : 0 < 1 - u := by linarith [hu.2]
    have h2m : 0 < 2 - u := (by linarith [hu.2]); have h1h : 0 < 1 - u / 2 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun x => (log 2 / 2) * x) (log 2 / 2) u := by simpa using (hasDerivAt_id' u).const_mul (log 2 / 2)
    have ha1 : HasDerivAt (fun x => 1 - x / 2) (-1 / 2) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).fun_sub ((hasDerivAt_id' u).div_const 2); rwa [show (0 : ℝ) - 1 / 2 = -1 / 2 by ring] at h
    have hd2 : HasDerivAt (fun x => (1 - x / 2) * log (1 - x / 2)) (-(1 / 2) * (log (1 - u / 2) + 1)) u := by
      have h := ha1.fun_mul (ha1.log h1h.ne'); exact h.congr_deriv (by field_simp [h1h.ne']; ring)
    have ha2 : HasDerivAt (fun x => 1 - x) (-1) u := by simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
    have hd3 : HasDerivAt (fun x => (1 / 2) * ((1 - x) * log (1 - x))) (-(1 / 2) * (log (1 - u) + 1)) u := by
      have h := (ha2.fun_mul (ha2.log h1m.ne')).const_mul (1 / 2); exact h.congr_deriv (by field_simp [h1m.ne']; ring)
    refine ((hd1.fun_add hd2).fun_sub hd3).congr_deriv ?_
    have hlog_eq : log (4 * (1 - u) / (2 - u)) = log 2 + log (1 - u) - log (1 - u / 2) := by
      rw [show 4 * (1 - u) / (2 - u) = 2 * (1 - u) / (1 - u / 2) by field_simp [h2m.ne', h1h.ne']; ring,
        log_div (by positivity) h1h.ne', log_mul (by norm_num) h1m.ne']
    rw [hlog_eq]; ring
  have hmono : MonotoneOn g (Set.Icc 0 (2 / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
      (hcont.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u ⟨hu.1, by linarith [hu.2]⟩).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; rw [(hderiv u ⟨hu.1, by linarith [hu.2]⟩).deriv]
      exact mul_nonneg (by norm_num) (log_nonneg ((one_le_div (by linarith [hu.2])).mpr (by linarith [hu.2])))
  have hanti : AntitoneOn g (Set.Icc (2 / 3) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (2 / 3) 1)
      (hcont.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_ ?_
    · intro u hu; rw [interior_Icc] at hu
      exact (hderiv u ⟨by linarith [hu.1], hu.2⟩).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu; rw [(hderiv u ⟨by linarith [hu.1], hu.2⟩).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (log_nonpos (div_nonneg (by linarith [hu.2]) (by linarith [hu.2]))
          ((div_le_one (by linarith [hu.2])).mpr (by linarith [hu.1])))
  rcases le_total V (2 / 3) with hle | hge
  · rw [← hg0]; exact hmono ⟨le_rfl, by norm_num⟩ ⟨hV0, hle⟩ hV0
  · rw [← hg1]; exact hanti ⟨hge, hV1⟩ ⟨by norm_num, le_rfl⟩ hV1
private lemma Pc_of_sgn {n : ℕ} (g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    Pc (fun x => (sgn (g x) : ℂ)) S = fourier g S ^ 2 := by
  unfold Pc fhc
  have hsum : (∑ x : Fin n → Bool, (sgn (g x) : ℂ) * ∏ i ∈ S, (sgn (x i) : ℂ)) =
      ((∑ x : Fin n → Bool, sgn (g x) * ∏ i ∈ S, sgn (x i) : ℝ) : ℂ) := by push_cast; rfl
  have hpow : (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum, hpow, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold S_wpc_entropy_influence_conjecture.fourier; simp only [one_div, inv_pow]
private lemma Pc_lift {n : ℕ} (g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    let f : (Fin n → Bool) → ℂ := fun x => ((1 - Complex.I) / 2) * (sgn (g x) : ℂ) + (1 + Complex.I) / 2
    Pc f S = if S = ∅ then (1 + fourier g ∅ ^ 2) / 2 else fourier g S ^ 2 / 2 := by
  intro f
  have hfhc : fhc f S = ((1 - Complex.I) / 2) * (fourier g S : ℂ) +
      ((1 + Complex.I) / 2) * (if S = ∅ then (1 : ℂ) else 0) := by
    unfold fhc
    have hpt : ∀ x : Fin n → Bool, f x * ∏ i ∈ S, (sgn (x i) : ℂ) =
        ((1 - Complex.I) / 2) * ((sgn (g x) * chi S x : ℝ) : ℂ) +
        ((1 + Complex.I) / 2) * ((chi S x : ℝ) : ℂ) := fun x => by
      dsimp [f, chi]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    have h1 : (2⁻¹ ^ n : ℂ) * (((1 - Complex.I) / 2) * ∑ x : Fin n → Bool, ((sgn (g x) * chi S x : ℝ) : ℂ)) =
        ((1 - Complex.I) / 2) * (fourier g S : ℂ) := by
      rw [← Complex.ofReal_sum, fourier_eq_fh_bool]; unfold fh avg
      push_cast; ring
    have h2 : (2⁻¹ ^ n : ℂ) * (((1 + Complex.I) / 2) * ∑ x : Fin n → Bool, ((chi S x : ℝ) : ℂ)) =
        ((1 + Complex.I) / 2) * (if S = ∅ then (1 : ℂ) else 0) := by
      rw [← Complex.ofReal_sum]; have ha := avg_chi S; unfold avg at ha
      have hcast : ((2⁻¹ ^ n : ℂ) * ((∑ x : Fin n → Bool, chi S x : ℝ) : ℂ)) =
          (if S = ∅ then (1 : ℂ) else 0) := by
        rw [show (2⁻¹ ^ n : ℂ) = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_mul, ha]; split_ifs <;> simp
      calc (2⁻¹ ^ n : ℂ) * (((1 + Complex.I) / 2) * ((∑ x : Fin n → Bool, chi S x : ℝ) : ℂ))
          = ((1 + Complex.I) / 2) * ((2⁻¹ ^ n : ℂ) * ((∑ x : Fin n → Bool, chi S x : ℝ) : ℂ)) := by ring
        _ = ((1 + Complex.I) / 2) * (if S = ∅ then (1 : ℂ) else 0) := by rw [hcast]
    rw [h1, h2]
  unfold Pc; rw [hfhc, ← Complex.normSq_eq_norm_sq]
  by_cases hS : S = ∅
  · subst hS; rw [if_pos rfl, if_pos rfl, mul_one]
    have hrew : (1 - Complex.I) / 2 * (fourier g ∅ : ℂ) + (1 + Complex.I) / 2 =
        (((1 + fourier g ∅) / 2 : ℝ) : ℂ) + (((1 - fourier g ∅) / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hrew, Complex.normSq_apply]; simp; ring
  · rw [if_neg hS, if_neg hS, mul_zero, add_zero, Complex.normSq_mul, Complex.normSq_ofReal]
    have hni : Complex.normSq ((1 - Complex.I) / 2) = 1 / 2 := (by rw [Complex.normSq_apply]; simp; norm_num); rw [hni]; ring
private lemma lift_sq_eq {n : ℕ} (g : (Fin n → Bool) → Bool) :
    (fun x : Fin n → Bool => ((1 - Complex.I) / 2) * (sgn (g x) : ℂ) + (1 + Complex.I) / 2) ^ 2 =
      fun x => (sgn (g x) : ℂ) := funext fun x => by
  change (((1 - Complex.I) / 2) * (sgn (g x) : ℂ) + (1 + Complex.I) / 2) ^ 2 = (sgn (g x) : ℂ)
  cases g x
  · simp only [sgn, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, mul_one]; ring
  · simp only [sgn, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one]
    rw [show (1 - Complex.I) / 2 * -1 + (1 + Complex.I) / 2 = Complex.I by ring, Complex.I_sq]
private lemma Hm_lift_eq {n : ℕ} (g : (Fin n → Bool) → Bool) (R : Finset (Fin n)) :
    let f : (Fin n → Bool) → ℂ := fun x => ((1 - Complex.I) / 2) * (sgn (g x) : ℂ) + (1 + Complex.I) / 2
    let VR := 1 - ∑ T ∈ Rᶜ.powerset, fourier g T ^ 2
    0 ≤ VR ∧ VR ≤ 1 ∧ Hm f R = Hm (f ^ 2) R / 2 + (h2 (VR / 2) - h2 VR / 2) := by
  intro f VR
  have hf2 : f ^ 2 = fun x => (sgn (g x) : ℂ) := lift_sq_eq g
  have hP2 : ∀ S, Pc (f ^ 2) S = fourier g S ^ 2 := fun S => by rw [hf2, Pc_of_sgn]
  have hsum_all : ∑ S ∈ R.powerset, ∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2 = 1 := by
    have h := sum_powerset_disjoint_union (disjoint_compl_right : Disjoint R Rᶜ)
      (fun S => fourier g S ^ 2) (fun S hS => by simp [Finset.union_compl] at hS)
    rw [← h, parseval_bool g]
  have hsum_ne : ∑ S ∈ R.powerset.erase ∅, ∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2 = VR := by
    have hadd := Finset.add_sum_erase R.powerset
      (fun S => ∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2) (Finset.empty_mem_powerset R)
    simp only [Finset.empty_union] at hadd; dsimp [VR]; linarith
  have hVR0 : 0 ≤ VR := by rw [← hsum_ne]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVR1 : VR ≤ 1 := by dsimp [VR]; linarith [Finset.sum_nonneg fun T (_ : T ∈ Rᶜ.powerset) => sq_nonneg (fourier g T)]
  have hm_ne : ∀ S ∈ R.powerset.erase ∅,
      ∑ T ∈ Rᶜ.powerset, Pc f (S ∪ T) = (1 / 2) * ∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2 := by
    intro S hS; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => ?_
    have hne : S ∪ T ≠ ∅ := fun h => (Finset.mem_erase.mp hS).1 (Finset.union_eq_empty.mp h).1; rw [Pc_lift, if_neg hne]; ring
  have hm_empty : ∑ T ∈ Rᶜ.powerset, Pc f (∅ ∪ T) = 1 - VR / 2 := by
    simp only [Finset.empty_union]; rw [← Finset.add_sum_erase Rᶜ.powerset (fun T => Pc f T) (Finset.empty_mem_powerset Rᶜ)]
    have h0 : Pc f ∅ = (1 + fourier g ∅ ^ 2) / 2 := by rw [Pc_lift, if_pos rfl]
    have hrest : ∑ T ∈ Rᶜ.powerset.erase ∅, Pc f T =
        (1 / 2) * ∑ T ∈ Rᶜ.powerset.erase ∅, fourier g T ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT => ?_; rw [Pc_lift, if_neg (Finset.mem_erase.mp hT).1]; ring
    have hsplit_Rc := Finset.add_sum_erase Rᶜ.powerset
      (fun T => fourier g T ^ 2) (Finset.empty_mem_powerset Rᶜ)
    rw [h0, hrest]; dsimp [VR]; linarith
  have hHm_f : Hm f R = negMulLog (1 - VR / 2) +
      (1 / 2) * (∑ S ∈ R.powerset.erase ∅, negMulLog (∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2)) +
      (log 2 / 2) * VR := by
    unfold Hm; rw [← Finset.add_sum_erase R.powerset _ (Finset.empty_mem_powerset R), hm_empty]
    have h12 : negMulLog (1 / 2 : ℝ) = log 2 / 2 := by unfold negMulLog; rw [one_div, log_inv]; ring
    have hsum_er : ∑ S ∈ R.powerset.erase ∅, negMulLog (∑ T ∈ Rᶜ.powerset, Pc f (S ∪ T)) =
        (1 / 2) * (∑ S ∈ R.powerset.erase ∅, negMulLog (∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2)) +
        (log 2 / 2) * VR := by
      calc ∑ S ∈ R.powerset.erase ∅, negMulLog (∑ T ∈ Rᶜ.powerset, Pc f (S ∪ T))
          = ∑ S ∈ R.powerset.erase ∅, ((1 / 2) * negMulLog (∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2) +
              (∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2) * (log 2 / 2)) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hm_ne S hS, negMulLog_mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _), h12]
        _ = (1 / 2) * (∑ S ∈ R.powerset.erase ∅, negMulLog (∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2)) +
              (∑ S ∈ R.powerset.erase ∅, ∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2) * (log 2 / 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = _ := by rw [hsum_ne]; ring
    rw [hsum_er]; ring
  have hHm_f2 : Hm (f ^ 2) R = negMulLog (1 - VR) +
      ∑ S ∈ R.powerset.erase ∅, negMulLog (∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2) := by
    unfold Hm; simp_rw [hP2]; rw [← Finset.add_sum_erase R.powerset _ (Finset.empty_mem_powerset R)]
    simp only [Finset.empty_union, show ∑ T ∈ Rᶜ.powerset, fourier g T ^ 2 = 1 - VR by dsimp [VR]; ring]
  have hnml_half : negMulLog (VR / 2) = negMulLog VR / 2 + (log 2 / 2) * VR := by
    rw [show VR / 2 = (1 / 2) * VR by ring, negMulLog_mul_nonneg (by norm_num) hVR0]
    have h12 : negMulLog (1 / 2 : ℝ) = log 2 / 2 := (by unfold negMulLog; rw [one_div, log_inv]; ring); rw [h12]; ring
  refine ⟨hVR0, hVR1, ?_⟩
  rw [hHm_f, hHm_f2]; unfold h2; linarith

private theorem thm4_p66_1ab {n : ℕ} (g : (Fin n → Bool) → Bool) (R : Finset (Fin n)) :
    let f : (Fin n → Bool) → ℂ := fun x => ((1 - Complex.I) / 2) * (sgn (g x) : ℂ) + (1 + Complex.I) / 2
    let d := Hc f - Hc (f ^ 2) / 4
    let mi k := Hm k R + Hm k Rᶜ - Hc k
    Ic f = totalInfluence g / 2 ∧ entB g / 4 ≤ d ∧ d ≤ entB g / 4 + log 2 * totalInfluence g ∧
    Hm (f ^ 2) R ≤ 4 * Hm f R ∧ mi (f ^ 2) / 4 - mi f ≤ 2 * log 2 * Ic f := by
  intro f d mi
  have hf2 : f ^ 2 = fun x => (sgn (g x) : ℂ) := lift_sq_eq g
  have hP2 : ∀ S, Pc (f ^ 2) S = fourier g S ^ 2 := fun S => by rw [hf2, Pc_of_sgn]
  have hHc2 : Hc (f ^ 2) = entB g := Finset.sum_congr rfl fun S _ => by rw [hP2]
  have hIc : Ic f = totalInfluence g / 2 := by
    unfold Ic totalInfluence; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : S = ∅
    · subst hS; simp
    · rw [Pc_lift, if_neg hS]; ring
  have hHm_univ : ∀ k : (Fin n → Bool) → ℂ, Hm k Finset.univ = Hc k := fun k => by
    unfold Hm Hc; simp only [compl_univ, Finset.powerset_empty, Finset.sum_singleton,
      Finset.union_empty, Finset.powerset_univ]
  have hfull := Hm_lift_eq g Finset.univ; dsimp only at hfull
  rw [hHm_univ f, hHm_univ (f ^ 2), hHc2] at hfull
  have hV_eq : 1 - ∑ T ∈ (Finset.univ : Finset (Fin n))ᶜ.powerset, fourier g T ^ 2 = 1 - fourier g ∅ ^ 2 := by simp
  rw [hV_eq] at hfull; obtain ⟨hV0, hV1, hHc_f⟩ := hfull
  set V := 1 - fourier g ∅ ^ 2
  have hV_le_I : V ≤ totalInfluence g := by
    have h1 : V = ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), fourier g S ^ 2 := by
      have ha := Finset.add_sum_erase Finset.univ (fun S : Finset (Fin n) => fourier g S ^ 2) (Finset.mem_univ ∅)
      rw [parseval_bool g] at ha; dsimp [V]; linarith
    rw [h1]; unfold totalInfluence; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun S hS => ?_
    have hcard : (1 : ℝ) ≤ (#S : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
    nlinarith [sq_nonneg (fourier g S)]
  have hB_nn := B_half_nonneg hV0 hV1; have hB_ub := B_half_le_log2 hV0 hV1
  have hR := Hm_lift_eq g R; have hRc := Hm_lift_eq g Rᶜ
  dsimp only at hR hRc; obtain ⟨hVR0, hVR1, hHm_R⟩ := hR
  obtain ⟨hVRc0, hVRc1, hHm_Rc⟩ := hRc
  have hHm2_nn : 0 ≤ Hm (f ^ 2) R := by
    unfold Hm; refine Finset.sum_nonneg fun S hS => negMulLog_nonneg_of_Icc
      (Finset.sum_nonneg fun T _ => by rw [hP2]; exact sq_nonneg _) ?_
    calc ∑ T ∈ Rᶜ.powerset, Pc (f ^ 2) (S ∪ T)
        ≤ ∑ S' ∈ R.powerset, ∑ T ∈ Rᶜ.powerset, fourier g (S' ∪ T) ^ 2 := by
          simp_rw [hP2]
          exact Finset.single_le_sum (f := fun S' => ∑ T ∈ Rᶜ.powerset, fourier g (S' ∪ T) ^ 2)
            (fun S' _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hS
      _ = 1 := by
          rw [← sum_powerset_disjoint_union (disjoint_compl_right : Disjoint R Rᶜ)
            (fun S => fourier g S ^ 2) (fun S hS => by simp [Finset.union_compl] at hS), parseval_bool g]
  have hMI_nn : 0 ≤ mi (f ^ 2) := by
    dsimp [mi]; rw [hHc2]; have hkl := kl_subadd R.powerset Rᶜ.powerset (fun S T => fourier g (S ∪ T) ^ 2)
      (fun _ _ _ _ => sq_nonneg _)
      (by rw [← sum_powerset_disjoint_union (disjoint_compl_right : Disjoint R Rᶜ)
            (fun S => fourier g S ^ 2) (fun S hS => by simp [Finset.union_compl] at hS), parseval_bool g])
    have hlhs : ∑ S ∈ R.powerset, ∑ T ∈ Rᶜ.powerset, negMulLog (fourier g (S ∪ T) ^ 2) = entB g :=
      (sum_powerset_disjoint_union (disjoint_compl_right : Disjoint R Rᶜ)
        (fun S => negMulLog (fourier g S ^ 2)) (fun S hS => by simp [Finset.union_compl] at hS)).symm
    have hmr : ∑ S ∈ R.powerset, negMulLog (∑ T ∈ Rᶜ.powerset, fourier g (S ∪ T) ^ 2) = Hm (f ^ 2) R :=
      Finset.sum_congr rfl fun S _ => congrArg negMulLog (Finset.sum_congr rfl fun T _ => (hP2 _).symm)
    have hmrc : ∑ T ∈ Rᶜ.powerset, negMulLog (∑ S ∈ R.powerset, fourier g (S ∪ T) ^ 2) = Hm (f ^ 2) Rᶜ := by
      unfold Hm; rw [compl_compl]
      refine Finset.sum_congr rfl fun T _ => congrArg negMulLog (Finset.sum_congr rfl fun S _ => ?_)
      rw [hP2, Finset.union_comm]
    rw [hlhs, hmr, hmrc] at hkl; linarith
  have hBR_nn := B_half_nonneg hVR0 hVR1; have hBRc_nn := B_half_nonneg hVRc0 hVRc1
  have hlog2_nn : 0 ≤ log 2 := (log_pos one_lt_two).le
  refine ⟨hIc, ?_, ?_, ?_, ?_⟩
  · dsimp [d]; rw [hHc_f, hHc2]; linarith
  · dsimp [d]; rw [hHc_f, hHc2]
    nlinarith [mul_le_mul_of_nonneg_left hV_le_I hlog2_nn]
  · linarith
  · dsimp [mi]; rw [hHm_R, hHm_Rc, hHc_f, hHc2, hIc]
    have hMI_rew : Hm (f ^ 2) R + Hm (f ^ 2) Rᶜ - entB g = mi (f ^ 2) := by dsimp [mi]; rw [hHc2]
    nlinarith [mul_le_mul_of_nonneg_left hV_le_I hlog2_nn]

/-! ### Part 8: Theorem 5 — Quadratic Marginal-MI Suppression for Boolean Shifts (`OP1-1B`) -/

private lemma shift_piv_xor {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) (w x : Fin n → Bool) :
    let s := f ∆ (f ∘ (· ∆ w))
    (s x != s (fl x j)) = xor (f x != f (fl x j)) (f (x ∆ w) != f (fl (x ∆ w) j)) := by
  intro s
  have hfl : fl (x ∆ w) j = fl x j ∆ w := by
    ext k; by_cases hk : k = j
    · subst hk; simp only [fl, Function.update_self, Pi.symmDiff_apply]
      cases x k <;> cases w k <;> decide
    · simp only [fl, Pi.symmDiff_apply, Function.update_of_ne hk]
  dsimp [s]; rw [hfl]; change ((f x ∆ f (x ∆ w)) != (f (fl x j) ∆ f (fl x j ∆ w))) = _
  cases f x <;> cases f (x ∆ w) <;> cases f (fl x j) <;> cases f (fl x j ∆ w) <;> decide
private lemma shift_inf_le {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) (z : Fin n → Bool) :
    inf (f ∆ (f ∘ (· ∆ z))) j ≤ min 1 (2 * inf f j) := by
  refine le_min (inf_le_one _ j) ?_
  rw [inf_eq_avg_piv, inf_eq_avg_piv]
  have hpt : ∀ x : Fin n → Bool,
      (if (f ∆ (f ∘ (· ∆ z))) x != (f ∆ (f ∘ (· ∆ z))) (fl x j) then (1 : ℝ) else 0) ≤
        (if f x != f (fl x j) then (1 : ℝ) else 0) +
          (if f (x ∆ z) != f (fl (x ∆ z) j) then (1 : ℝ) else 0) := fun x => by
    rw [shift_piv_xor f j z x]
    cases (f x != f (fl x j)) <;> cases (f (x ∆ z) != f (fl (x ∆ z) j)) <;> norm_num
  have h := avg_mono hpt; rw [avg_add, avg_symmDiff z (fun y => if f y != f (fl y j) then (1 : ℝ) else 0)] at h
  linarith
private lemma avg_shift_inf_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (j : Fin n) :
    avg (fun z => inf (f ∆ (f ∘ (· ∆ z))) j) = 2 * inf f j * (1 - inf f j) := by
  let p : (Fin n → Bool) → Bool := fun x => f x != f (fl x j)
  have hq : avg (fun x => if p x then (1 : ℝ) else 0) = inf f j := (inf_eq_avg_piv f j).symm
  have hstep : ∀ z, inf (f ∆ (f ∘ (· ∆ z))) j =
      avg (fun x => if xor (p x) (p (x ∆ z)) then (1 : ℝ) else 0) := fun z => by
    rw [inf_eq_avg_piv]; refine congrArg avg (funext fun x => ?_); rw [shift_piv_xor f j z x]
  simp_rw [hstep]
  have hswap : avg (fun z => avg (fun x => if xor (p x) (p (x ∆ z)) then (1 : ℝ) else 0)) =
      avg (fun x => avg (fun z => if xor (p x) (p (x ∆ z)) then (1 : ℝ) else 0)) := by
    unfold avg; rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ x : Fin n → Bool,
      avg (fun z => if xor (p x) (p (x ∆ z)) then (1 : ℝ) else 0) =
        (if p x then (1 : ℝ) else 0) * (1 - inf f j) + (1 - if p x then (1 : ℝ) else 0) * inf f j := by
    intro x
    have hcomm : (fun z => if xor (p x) (p (x ∆ z)) then (1 : ℝ) else 0) =
        fun z => if xor (p x) (p (z ∆ x)) then (1 : ℝ) else 0 := funext fun z => by
      rw [symmDiff_comm]
    rw [hcomm, avg_symmDiff x (fun y => if xor (p x) (p y) then (1 : ℝ) else 0)]
    have hpt : (fun y => if xor (p x) (p y) then (1 : ℝ) else 0) =
        fun y => (if p x then (1 : ℝ) else 0) * (1 - if p y then 1 else 0) +
          (1 - if p x then 1 else 0) * (if p y then 1 else 0) := funext fun y => by
      cases p x <;> cases p y <;> norm_num
    rw [hpt, avg_add, avg_const_mul, avg_const_mul, avg_sub, avg_const, hq]
  simp_rw [hinner]
  rw [avg_add,
    show avg (fun x => (if p x then (1 : ℝ) else 0) * (1 - inf f j)) =
      (1 - inf f j) * avg (fun x => if p x then (1 : ℝ) else 0) by
      rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _),
    show avg (fun x => (1 - if p x then (1 : ℝ) else 0) * inf f j) =
      inf f j * avg (fun x => 1 - if p x then (1 : ℝ) else 0) by
      rw [← avg_const_mul]; exact congrArg avg (funext fun _ => mul_comm _ _),
    avg_sub, avg_const, hq]; ring
private lemma op1_1b_1d {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    h2 (2 * q * (1 - q)) - (1 - q) * h2 (min 1 (2 * q)) ≤ 2 * log 2 * q := by
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  rcases le_total (1 / 2 : ℝ) q with hge | hle
  · have hm : min 1 (2 * q) = 1 := min_eq_left (by linarith)
    rw [hm, show h2 1 = 0 by simp [h2, negMulLog], mul_zero, sub_zero]
    have hle_l2 := h2_le_log2 (by nlinarith : (0 : ℝ) ≤ 2 * q * (1 - q))
      (by nlinarith : 2 * q * (1 - q) ≤ 1)
    nlinarith
  · have hm : min 1 (2 * q) = 2 * q := min_eq_right (by linarith)
    rw [hm]; set v := 1 - 2 * q
    have hv0 : 0 ≤ v := (by linarith); have hv1 : v ≤ 1 := by linarith
    have hid : h2 (2 * q * (1 - q)) - (1 - q) * h2 (2 * q) =
        (1 - v) * negMulLog ((1 + v) / 2) + negMulLog ((1 + v ^ 2) / 2) - ((1 + v) / 2) * negMulLog v := by
      have h1 : 2 * q * (1 - q) = (1 - v) * ((1 + v) / 2) := by dsimp [v]; ring
      have h2' : 1 - 2 * q * (1 - q) = (1 + v ^ 2) / 2 := (by dsimp [v]; ring); have h3 : 1 - 2 * q = v := rfl
      have h4 : 2 * q = 1 - v := (by dsimp [v]; ring); have h5 : 1 - q = (1 + v) / 2 := by dsimp [v]; ring
      unfold h2; rw [h2', h1, h3, h4, h5, negMulLog_mul_nonneg (by linarith) (by linarith)]; ring
    rw [hid, show 2 * log 2 * q = log 2 * (1 - v) by dsimp [v]; ring]
    rcases le_total v (1 / 2) with hv_lo | hv_hi
    · have hA : negMulLog ((1 + v) / 2) ≤ log 2 / 2 := negMulLog_le_half_log2 (by linarith)
      have hB : negMulLog ((1 + v ^ 2) / 2) ≤ log 2 / 2 := negMulLog_le_half_log2 (by nlinarith)
      have hC : log 2 * v ≤ negMulLog v := by
        rcases eq_or_lt_of_le hv0 with hvz | hvpos
        · rw [← hvz]; simp [negMulLog]
        · have hlog : log v ≤ -log 2 := by
            rw [← log_inv]; exact log_le_log hvpos (by linarith)
          unfold negMulLog; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hv1),
        mul_le_mul_of_nonneg_left hC (by linarith : (0 : ℝ) ≤ (1 + v) / 2), sq_nonneg v]
    · have hA : negMulLog ((1 + v) / 2) ≤ (1 - v) / 2 := by
        have := negMulLog_le_one_sub (by linarith : (0 : ℝ) ≤ (1 + v) / 2) (by linarith); linarith
      have hB : negMulLog ((1 + v ^ 2) / 2) ≤ (1 - v ^ 2) / 2 := by
        have := negMulLog_le_one_sub (by nlinarith : (0 : ℝ) ≤ (1 + v ^ 2) / 2) (by nlinarith); linarith
      have hC : v * (1 - v) ≤ negMulLog v := by
        have hvpos : 0 < v := (by linarith); have hlog := Real.log_le_sub_one_of_pos hvpos
        unfold negMulLog; nlinarith
      have h1 : (1 - v) * negMulLog ((1 + v) / 2) + negMulLog ((1 + v ^ 2) / 2) - ((1 + v) / 2) * negMulLog v ≤
          (1 - v) * (1 - v * (1 + v) / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hv1),
          mul_le_mul_of_nonneg_left hC (by linarith : (0 : ℝ) ≤ (1 + v) / 2)]
      have h2' : 1 - v * (1 + v) / 2 ≤ log 2 := by nlinarith [Real.log_two_gt_d9]
      nlinarith [mul_le_mul_of_nonneg_left h2' (sub_nonneg.mpr hv1)]

private theorem thm5_op1_1b {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let t z := inf (f ∆ (f ∘ (· ∆ z)))
    let u j := h2 (2 * inf f j * (1 - inf f j))
    let v j := u j - (1 - inf f j) * h2 (min 1 (2 * inf f j))
    (∀ j, avg (t · j) = 2 * inf f j * (1 - inf f j)) ∧
    (∑ j, (u j - avg (h2 ∘ (t · j)))) ≤ ∑ j, v j ∧ ∑ j, v j ≤ 2 * log 2 * totalInfluence f := by
  intro t u v
  refine ⟨fun j => avg_shift_inf_eq f j, ?_, ?_⟩
  · refine Finset.sum_le_sum fun j _ => ?_
    dsimp [u, v]; set q := inf f j
    have hq0 : 0 ≤ q := inf_nonneg f j; have hq1 : q ≤ 1 := inf_le_one f j
    suffices hlow : (1 - q) * h2 (min 1 (2 * q)) ≤ avg (h2 ∘ (t · j)) by linarith
    rcases le_total (1 / 2 : ℝ) q with hge | hle
    · rw [min_eq_left (by linarith), show h2 1 = 0 by simp [h2, negMulLog], mul_zero]
      exact avg_nonneg fun z => h2_nonneg (inf_nonneg _ j) (inf_le_one _ j)
    · rw [min_eq_right (by linarith)]
      rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
      · rw [← hq_zero, mul_zero, h2_zero, mul_zero]
        exact avg_nonneg fun z => h2_nonneg (inf_nonneg _ j) (inf_le_one _ j)
      · have hpt : ∀ z : Fin n → Bool, (t z j / (2 * q)) * h2 (2 * q) ≤ h2 (t z j) := fun z => by
          have ht0 : 0 ≤ t z j := inf_nonneg _ j; have htM : t z j ≤ 2 * q := (shift_inf_le f j z).trans (min_le_right _ _)
          have h2q_pos : 0 < 2 * q := (by linarith); set α := t z j / (2 * q)
          have hα0 : 0 ≤ α := div_nonneg ht0 h2q_pos.le; have hα1 : 0 ≤ 1 - α := sub_nonneg.mpr ((div_le_one h2q_pos).mpr htM)
          have hc := @h2_concaveOn.2 0 ⟨le_rfl, zero_le_one⟩ (2 * q) ⟨by linarith, by linarith⟩ (1 - α) α hα1 hα0 (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, h2_zero] at hc; have hval : α * (2 * q) = t z j := div_mul_cancel₀ _ h2q_pos.ne'
          rw [hval] at hc; exact hc
        have havg_le := avg_mono hpt
        have hrew : avg (fun z => (t z j / (2 * q)) * h2 (2 * q)) = (1 - q) * h2 (2 * q) := by
          have h1 : (fun z => (t z j / (2 * q)) * h2 (2 * q)) =
              fun z => (h2 (2 * q) / (2 * q)) * t z j := funext fun z => by ring
          rw [h1, avg_const_mul, avg_shift_inf_eq f j]; change h2 (2 * q) / (2 * q) * (2 * q * (1 - q)) = (1 - q) * h2 (2 * q)
          have h2q_ne : 2 * q ≠ 0 := by linarith
          field_simp [h2q_ne]
        rw [hrew] at havg_le; exact havg_le
  · rw [← sum_inf_eq_totalInfluence f, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => op1_1b_1d (inf_nonneg f j) (inf_le_one f j)

end OMA.FEIR37H1

/-! ### Part 9: Final Assembly -/

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R37.H1 := fun n =>
  ⟨fun f j => OMA.FEIR37H1.thm1_harper_coord f j,
   fun K G W hK htree => OMA.FEIR37H1.thm2_peel_overlap_b2 n K G W hK htree,
   fun f R => OMA.FEIR37H1.thm3_op6_2a f R,
   fun g R => OMA.FEIR37H1.thm4_p66_1ab g R,
   fun f => OMA.FEIR37H1.thm5_op1_1b f⟩
