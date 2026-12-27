import OMAReductions.R_oeis_a166251_R2
import Mathlib

-- Reduction oeis-a166251.R2.H2.R1 of step oeis-a166251.R2.H2
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376568

/-!
# A two-scale generating function from local binomial moments

Write x for twice the normalized gap and K for the count of primes
strictly between the doubled endpoints. Ask for signed discrepancies
only on x ≤ C, one fixed cutoff and one moment at a time. These are
conjectural inputs. No law for the distribution of x is assumed.

On this restricted sample the binomial remainder is bounded by a
single moment, and the exponential series has a uniform tail bound.
Outside the cutoff both functions are bounded by one. Chebyshev's
inequality for prime counting and telescoping control the proportion
of exceptional indices without using the prime number theorem.
-/

namespace OMA.R_oeis_a166251_R2_H2_R1

open Filter Finset
open scoped Topology

/-- Discrepancy of the first count on bounded normalized gaps. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let x := fun i : ℕ => 2 * (((p (i+1):ℝ) - p i) / Real.log (p i))
  let K := fun i : ℕ => ((Ioo (2*p i) (2*p (i+1))).filter Nat.Prime).card
  ∀ C : ℝ, 0 < C → Tendsto (fun N : ℕ =>
    (∑ i ∈ range N with x i ≤ C, ((K i:ℝ) - x i)) / N) atTop (𝓝 0)

/-- Discrepancies of counts of unordered sets of at least two primes. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let x := fun i : ℕ => 2 * (((p (i+1):ℝ) - p i) / Real.log (p i))
  let K := fun i : ℕ => ((Ioo (2*p i) (2*p (i+1))).filter Nat.Prime).card
  ∀ C : ℝ, 0 < C → ∀ r : ℕ, 2 ≤ r → Tendsto (fun N : ℕ =>
    (∑ i ∈ range N with x i ≤ C, (((K i).choose r : ℝ) - (x i)^r / r.factorial)) / N)
    atTop (𝓝 0)

lemma trunc_bin (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (m j : ℕ) :
    |z^m - ∑ r ∈ range j, (z-1)^r*(m.choose r:ℝ)| ≤ (m.choose j:ℝ) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [sum_range_succ']
  | succ m ih =>
    cases j with
    | zero =>
      simp only [range_zero,sum_empty,sub_zero,Nat.choose_zero_right,Nat.cast_one,
        abs_of_nonneg (pow_nonneg hz _)]
      exact pow_le_one₀ hz hu
    | succ j =>
      let S := fun n k : ℕ => ∑ r ∈ range k, (z-1)^r*(n.choose r:ℝ)
      have he : S (m+1) (j+1) = S m (j+1) + (z-1)*S m j := by
        unfold S
        rw [sum_range_succ',sum_range_succ' (n := j),mul_sum]
        simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
        rw [add_right_comm,← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun r _ => ?_
        rw [Nat.choose_succ_succ',Nat.cast_add,pow_succ]
        ring
      change |z^(m+1) - S (m+1) (j+1)| ≤ _
      rw [he,show z^(m+1) - (S m (j+1) + (z-1)*S m j) =
          (z-1)*(z^m-S m j) + (z^m-S m (j+1)) by rw [pow_succ]; ring,
        Nat.choose_succ_succ',Nat.cast_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))).trans (ih _)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379301
lemma trunc_exp (z x C : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (hx : 0 ≤ x) (hc : x ≤ C) (j : ℕ) :
    |Real.exp ((z-1)*x) - ∑ r ∈ range j, (z-1)^r*(x^r / r.factorial)| ≤
      ∑' i : ℕ, C^(i+j) / (i+j).factorial := by
  let y := (z-1)*x
  have h := (Real.summable_pow_div_factorial y).sum_add_tsum_nat_add j
  rw [← show Real.exp y = ∑' r : ℕ, y^r / r.factorial by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]] at h
  have he : (∑ r ∈ range j, (z-1)^r*(x^r / r.factorial)) =
      ∑ r ∈ range j, y^r / r.factorial := by
    simp only [y,mul_pow,mul_div_assoc]
  rw [he,← h,add_sub_cancel_left,← Real.norm_eq_abs]
  have hs := (summable_nat_add_iff j).2 (Real.summable_pow_div_factorial C)
  refine tsum_of_norm_bounded hs.hasSum ?_
  intro i
  rw [Real.norm_eq_abs,abs_div,abs_pow,Nat.abs_cast]
  have hy : |y| ≤ C := by
    unfold y
    rw [abs_mul,abs_of_nonneg hx]
    exact (mul_le_of_le_one_left hx (abs_le.mpr (by constructor <;> linarith))).trans hc
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy _) (by positivity)

lemma pointwise (z x C : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) (hx : 0 ≤ x) (hc : x ≤ C)
    (m j : ℕ) :
    let D := fun r : ℕ => (m.choose r:ℝ) - x^r / r.factorial
    |(z^m - Real.exp ((z-1)*x)) - ∑ r ∈ range j, (z-1)^r*D r| ≤
      D j + (C^j / j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial) := by
  intro D
  have he : (m.choose j:ℝ) ≤ D j + C^j / j.factorial := by
    unfold D
    linarith [div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hc j)
      (Nat.cast_nonneg (α := ℝ) j.factorial)]
  simp only [D,mul_sub,sum_sub_distrib]
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  apply (add_le_add (trunc_bin z hz hu m j) (trunc_exp z x C hz hu hx hc j)).trans
  unfold D at he
  linarith

lemma avg_error (K : ℕ → ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (C z : ℝ) (hc : 0 < C) (hz : 0 ≤ z) (hu : z ≤ 1) (j N : ℕ) :
    let S := (range N).filter fun i => x i ≤ C
    let D := fun r i : ℕ => ((K i).choose r:ℝ) - (x i)^r / r.factorial
    let M := fun r : ℕ => (∑ i ∈ S, D r i) / N
    |(∑ i ∈ S, (z^(K i) - Real.exp ((z-1)*x i))) / N -
      ∑ r ∈ range j, (z-1)^r*M r| ≤
      M j + (C^j / j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial) := by
  intro S D M
  let b := C^j / j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial
  have hb : 0 ≤ b := by
    unfold b
    exact add_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  have hS : (∑ _i ∈ S, b) / (N:ℝ) ≤ b := by
    rw [sum_const,nsmul_eq_mul]
    by_cases hn : N = 0
    · simpa [hn] using hb
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N),mul_comm b]
    have h : S.card ≤ N := (card_le_card (filter_subset _ _)).trans_eq (card_range N)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb
  apply le_trans _ (add_le_add_right hS (M j))
  simp only [M,← mul_div_assoc,← sum_div,← sub_div,← add_div,abs_div,Nat.abs_cast,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_comm (s := range j),← sum_sub_distrib,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
    pointwise z (x i) C hz hu (hx i) (mem_filter.mp hi).2 (K i) j)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379565
lemma approximate (D : ℕ → ℝ) (A B : ℕ → ℕ → ℝ) (a b : ℕ → ℝ) (L : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 0))
    (hA : ∀ j, Tendsto (A j) atTop (𝓝 (a j)))
    (hB : ∀ j, Tendsto (B j) atTop (𝓝 (b j)))
    (he : ∀ j x, |D x - A j x| ≤ B j x) : Tendsto D atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    have h := ha.sub hb
    rw [sub_zero] at h
    obtain ⟨j,hj⟩ := (h.eventually (lt_mem_nhds hz)).exists
    filter_upwards [((hA j).sub (hB j)).eventually (lt_mem_nhds hj)] with x hx
    exact lt_of_lt_of_le hx (by linarith [(abs_le.mp (he j x)).1])
  · intro z hz
    have h := ha.add hb
    rw [add_zero] at h
    obtain ⟨j,hj⟩ := (h.eventually (gt_mem_nhds hz)).exists
    filter_upwards [((hA j).add (hB j)).eventually (gt_mem_nhds hj)] with x hx
    exact lt_of_le_of_lt (by linarith [(abs_le.mp (he j x)).2]) hx

lemma clipped (K : ℕ → ℕ) (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (C z : ℝ) (hc : 0 < C) (hz : 0 ≤ z) (hu : z ≤ 1)
    (hm : ∀ r : ℕ, Tendsto (fun N : ℕ => (∑ i ∈ range N with x i ≤ C,
      (((K i).choose r:ℝ) - (x i)^r / r.factorial)) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N with x i ≤ C,
      (z^(K i) - Real.exp ((z-1)*x i))) / N) atTop (𝓝 0) := by
  let M := fun r N : ℕ => (∑ i ∈ range N with x i ≤ C,
    (((K i).choose r:ℝ) - (x i)^r / r.factorial)) / N
  let b := fun j : ℕ => C^j / j.factorial + ∑' i : ℕ, C^(i+j) / (i+j).factorial
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (Real.summable_pow_div_factorial C).tendsto_atTop_zero.add
      (tendsto_sum_nat_add fun r => C^r / r.factorial)
    rwa [zero_add] at h
  refine approximate _ (fun j N => ∑ r ∈ range j, (z-1)^r * M r N)
    (fun j N => M j N + b j) (fun _ => 0) b _ tendsto_const_nhds hb ?_ ?_
    (avg_error K x hx C z hc hz hu)
  · intro j
    simpa only [mul_zero,sum_const_zero] using
      (tendsto_finsetSum (range j) fun r _ => (hm r).const_mul ((z-1)^r))
  · intro j
    simpa only [zero_add] using (hm j).add_const (b j)

/-- Chebyshev suffices for the total length. -/
lemma total_length (N : ℕ) (hN : 1 ≤ N) :
    let X := (Nat.nth Nat.Prime N : ℝ)
    X ≤ 4 / Real.log 2 * N * Real.log X := by
  intro X
  let p := Nat.nth Nat.Prime
  have hX : 2 ≤ X := by unfold X; exact_mod_cast (Nat.prime_nth_prime N).two_le
  have hlog := Real.log_pos (show 1 < X by linarith)
  have htwo := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hp : Nat.primeCounting (p N) = N+1 := by
    change Nat.count Nat.Prime (p N + 1) = _
    rw [Nat.count_succ,if_pos (Nat.prime_nth_prime N),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have h := Chebyshev.pi_ge (p N)
  rw [hp,Nat.cast_add,Nat.cast_one] at h
  have h' : X * Real.log 2 - Real.log (X+1) ≤ ((N:ℝ)+1)*Real.log X :=
    (div_le_iff₀ hlog).mp h
  have hL := Real.log_le_log (show 0 < X+1 by linarith)
    (show X+1 ≤ X^2 by nlinarith)
  rw [Real.log_pow,Nat.cast_ofNat] at hL
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ htwo]
  nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hN]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379395
lemma log_power (k : ℕ) (c s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℕ => (c * Real.log x)^k / (x:ℝ)^s) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c^k)
  simpa only [Function.comp_def,Pi.div_apply,Real.rpow_natCast,mul_zero,mul_pow,
    mul_div_assoc] using h

lemma early (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.sqrt (Nat.nth Nat.Prime N) ≤ ε * N := by
  let B := 4 / Real.log 2
  have hb : 0 < B := by unfold B; positivity
  have h := log_power 1 1 (1/2) (by norm_num)
  simp only [one_mul,pow_one,← Real.sqrt_eq_rpow] at h
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  filter_upwards [eventually_ge_atTop 1,
    (h.comp hm.tendsto_atTop).eventually (gt_mem_nhds (div_pos he hb))] with N hN hs
  let X := (Nat.nth Nat.Prime N:ℝ)
  have hX : 1 < X := by unfold X; exact_mod_cast (Nat.prime_nth_prime N).one_lt
  have hl := Real.log_pos hX
  have hr : 0 < Real.sqrt X := by positivity
  have hh : Real.log X / Real.sqrt X ≤ ε / B := le_of_lt hs
  have ht : X ≤ B * N * Real.log X := total_length N hN
  calc
    _ = Real.log X / Real.sqrt X * (X / Real.log X) := by
      change Real.sqrt X = _
      field_simp
      exact (Real.sq_sqrt (by linarith : 0 ≤ X))
    _ ≤ ε / B * (B * N) := mul_le_mul hh ((div_le_iff₀ hl).mpr ht)
      (by positivity) (by positivity)
    _ = _ := by field_simp

lemma large_count (C : ℝ) (hc : 0 < C) (N : ℕ) :
    let p := Nat.nth Nat.Prime
    let X := (p N:ℝ)
    let x := fun i : ℕ => 2 * (((p (i+1):ℝ)-p i)/Real.log (p i))
    (∑ i ∈ range N, if C < x i then (1:ℝ) else 0) ≤
      Real.sqrt X + 4 * X / (C * Real.log X) := by
  intro p X x
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hX : 1 < X := by unfold X; exact_mod_cast (Nat.prime_nth_prime N).one_lt
  have hl := Real.log_pos hX
  let g := fun i : ℕ => (p (i+1):ℝ)-p i
  have hg (i : ℕ) : 0 < g i := sub_pos.mpr (by exact_mod_cast hp (Nat.lt_succ_self i))
  calc
    _ ≤ ∑ i ∈ range N, ((if (p i:ℝ) ≤ Real.sqrt X then (1:ℝ) else 0) +
        4 * g i / (C * Real.log X)) := by
      refine sum_le_sum fun i _ => ?_
      have hg' := hg i
      split
      · rename_i hi
        split
        · exact le_add_of_nonneg_right (by positivity)
        · rename_i hpi
          have hs := Real.log_le_log (by positivity : 0 < Real.sqrt X) (le_of_not_ge hpi)
          rw [Real.log_sqrt (by linarith : 0 ≤ X)] at hs
          have hi' : C < 2 * (g i / Real.log (p i)) := hi
          rw [← mul_div_assoc,lt_div_iff₀ (by linarith : 0 < Real.log (p i))] at hi'
          rw [zero_add,le_div_iff₀ (by positivity)]
          nlinarith
      · split <;> positivity
    _ ≤ _ := by
      rw [sum_add_distrib,sum_boole,← sum_div,← mul_sum]
      apply add_le_add
      · let S := (range N).filter fun i => (p i:ℝ) ≤ Real.sqrt X
        have sub : S.image p ⊆ Icc 1 ⌊Real.sqrt X⌋₊ := by
          intro j hj
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
          exact mem_Icc.mpr ⟨(Nat.prime_nth_prime i).one_le,Nat.le_floor (mem_filter.mp hi).2⟩
        have hh := card_le_card sub
        rw [card_image_of_injective _ hp.injective,Nat.card_Icc,Nat.add_sub_cancel] at hh
        exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (Real.sqrt_nonneg X))
      · apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        unfold g
        rw [sum_range_sub (fun i => (p i:ℝ))]
        exact sub_le_self _ (by positivity)

lemma tight (ε : ℝ) (he : 0 < ε) :
    let p := Nat.nth Nat.Prime
    let x := fun i : ℕ => 2 * (((p (i+1):ℝ)-p i)/Real.log (p i))
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ range N, if C < x i then (1:ℝ) else 0) / N ≤ ε := by
  intro p x
  let B := 4 / Real.log 2
  have hb : 0 < B := by unfold B; positivity
  let C := 8*B/ε
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [early (ε/2) (by positivity),eventually_ge_atTop 1] with N hs hN
  let X := (p N:ℝ)
  have hX : 1 < X := by unfold X; exact_mod_cast (Nat.prime_nth_prime N).one_lt
  have hl := Real.log_pos hX
  have ht : X ≤ B * N * Real.log X := total_length N hN
  apply (div_le_iff₀ (by positivity : (0:ℝ) < N)).mpr
  apply (large_count C hc N).trans
  have hh : 4 * X / (C * Real.log X) ≤ ε/2 * N := by
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)) (by positivity))
    unfold C
    exact le_of_eq (by field_simp; ring)
  exact (add_le_add hs hh).trans (by linarith)

lemma unclip (f x : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ range N, if C < x i then (1:ℝ) else 0) / N ≤ ε)
    (hs : ∀ C : ℝ, 0 < C → Tendsto (fun N : ℕ =>
      (∑ i ∈ range N with x i ≤ C, f i) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ i ∈ range N, f i) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨C,hc,hb⟩ := ht (ε/2) (by positivity)
  filter_upwards [hb,(Metric.tendsto_nhds.mp (hs C hc)) (ε/2) (by positivity)] with N hN h
  rw [Real.dist_eq,sub_zero] at h ⊢
  have ht' : |(∑ i ∈ range N with ¬ x i ≤ C, f i) / N| ≤ ε/2 := by
    rw [abs_div,Nat.abs_cast]
    apply le_trans _ hN
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sum_filter]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => ?_
    by_cases hle : x i ≤ C
    · simp [hle,not_lt.mpr hle]
    · simpa [hle,lt_of_not_ge hle] using hf i
  rw [← sum_filter_add_sum_filter_not (range N) (fun i => x i ≤ C) f,add_div]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The comparison holds on the entire closed unit interval. -/
lemma compare_generating_functions (h₁ : H1) (h₂ : H2) (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 1) :
    let p := Nat.nth Nat.Prime
    let x := fun i : ℕ => 2 * (((p (i+1):ℝ) - p i) / Real.log (p i))
    let K := fun i : ℕ => ((Ioo (2*p i) (2*p (i+1))).filter Nat.Prime).card
    Tendsto (fun N : ℕ => (∑ i ∈ range N,
      (z^(K i) - Real.exp ((z-1)*x i))) / N) atTop (𝓝 0) := by
  intro p x K
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hx (i : ℕ) : 0 ≤ x i := by
    have hd : 0 ≤ (p (i+1):ℝ) - p i :=
      sub_nonneg.mpr (by exact_mod_cast hp.monotone (Nat.le_succ i))
    exact mul_nonneg (by norm_num) (div_nonneg hd (Real.log_natCast_nonneg _))
  refine unclip _ x ?_ tight ?_
  · intro i
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hu) (hx i))
    have hpow : z^(K i) ≤ 1 := pow_le_one₀ hz hu
    rw [abs_le]
    constructor <;> linarith [pow_nonneg hz (K i),Real.exp_pos ((z-1)*x i)]
  · intro C hc
    refine clipped K x hx C z hc hz hu ?_
    intro r
    match r with
    | 0 => simp
    | 1 =>
      simpa only [Nat.choose_one_right,pow_one,Nat.factorial_one,Nat.cast_one,div_one]
        using h₁ C hc
    | r+2 => exact h₂ C hc (r+2) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a166251_R2.H2 := by
  intro h₁ h₂
  dsimp only [OMA.R_oeis_a166251_R2.H2]
  intro z hz hu
  refine (compare_generating_functions h₁ h₂ z hz (by linarith)).congr fun N => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show ∀ d : ℝ, (z-1)*(2*d) = -(2*(1-z))*d by intro d; ring]
end OMA.R_oeis_a166251_R2_H2_R1
