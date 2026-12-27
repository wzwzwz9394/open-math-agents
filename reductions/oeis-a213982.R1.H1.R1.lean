import OMAReductions.R_oeis_a213982_R1
import Mathlib

-- Reduction oeis-a213982.R1.H1.R1 of step oeis-a213982.R1.H1
-- Credit: @kumagi
-- Source: https://oeis.org/A213982
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/276883

/-!
# Clipped distances from finite families of prime patterns

Index each possible hit by its positive distance, counting a simultaneous
hit on both sides only once. For exponents below K, the predicted intensity
is twice the sum of 2^(-m) for m from 0 to K-1. H1 is a conjectural
binomial moment law for this finite family. H2 controls only the frequency
of anchors with an exceptional hit, with no moment condition on that tail.

First pass to the limit for each finite family by inclusion-exclusion.
Then remove the exponent cutoff. The final integration takes place on
a bounded interval and needs no uniformity in the distance parameter.
-/

namespace OMA.R_oeis_a213982_R1_H1_R1

open Filter Finset OMA.S_oeis_a213982
open scoped Topology Classical

/-- Fixed exponent cutoff, fixed radius and fixed moment order. -/
def H1 : Prop :=
  let P := fun n k m : ℕ =>
    let p := (Nat.nth Nat.Prime (n-1) : ℤ)
    ∃ q : ℕ, q.Prime ∧ (p + k = 2^m * (q:ℤ) ∨ p - k = 2^m * (q:ℤ))
  ∀ K : ℕ, 0 < K → ∀ t : ℝ, 0 < t → ∀ r : ℕ, 1 ≤ r →
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,
      (((Icc 1 ⌊t * Real.log N⌋₊).filter fun k =>
        ∃ m < K, P n k m).card.choose r : ℝ)) / N)
      atTop (𝓝 ((4*t*(1-(1/2:ℝ)^K))^r / r.factorial))

/-- Hits with large exponents affect a vanishing fraction of the anchors. -/
def H2 : Prop :=
  let P := fun n k m : ℕ =>
    let p := (Nat.nth Nat.Prime (n-1) : ℤ)
    ∃ q : ℕ, q.Prime ∧ (p + k = 2^m * (q:ℤ) ∨ p - k = 2^m * (q:ℤ))
  ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ Icc 1 N, if ∃ k ∈ Icc 1 ⌊t * Real.log N⌋₊, ∃ m ≥ K, P n k m
      then (1:ℝ) else 0) / N ≤ ε

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379565
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379301
-- Credit: @wesleyfei1, following the moment method of Will Sawin (https://mathoverflow.net/a/413344).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8c6b0976522f5b6fd4af8a813bf97f8af18adf66/reductions/Erdos912.erdos_912.R2.H2.R1.H2.R2.lean#L18-L35
lemma alternatingError (m k : ℕ) :
    (1 : ℝ) - ∑ r ∈ range k, (-1 : ℝ)^r * ((m+1).choose (r+1) : ℝ) =
      (-1 : ℝ)^k * (m.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ, ← sub_sub, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

lemma binomialError (m k : ℕ) :
    |(if 0 < m then (1 : ℝ) else 0) -
      ∑ r ∈ range k, (-1 : ℝ)^r * (m.choose (r+1) : ℝ)| ≤ (m.choose (k+1) : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [if_pos (Nat.succ_pos _), alternatingError, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity), Nat.choose_succ_succ, Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

lemma truncated (c : ℝ) :
    Tendsto (fun j : ℕ => ∑ r ∈ range j, (-1:ℝ)^r * (c^(r+1) / (r+1).factorial))
      atTop (𝓝 (1 - Real.exp (-c))) := by
  have h := (Real.summable_pow_div_factorial (-c)).hasSum.tendsto_sum_nat
  rw [← show Real.exp (-c) = ∑' r : ℕ, (-c)^r / r.factorial by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]] at h
  refine ((tendsto_const_nhds (x := (1:ℝ))).sub (h.comp (tendsto_add_atTop_nat 1))).congr
    fun j => ?_
  simp only [Function.comp_apply,sum_range_succ',pow_zero,Nat.factorial_zero,
    Nat.cast_one,div_one]
  rw [show ∀ y : ℝ, 1 - (y + 1) = -y by intros;ring,← sum_neg_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [neg_pow c, pow_succ (-1:ℝ)]
  ring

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

lemma occupancy (m : ℕ → ℕ → ℕ) (c : ℝ)
    (hm : ∀ r : ℕ, 1 ≤ r → Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, ((m N n).choose r : ℝ)) / N)
      atTop (𝓝 (c^r / r.factorial))) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,
      if 0 < m N n then (1:ℝ) else 0) / N)
      atTop (𝓝 (1 - Real.exp (-c))) := by
  let B := fun r N : ℕ => (∑ n ∈ Icc 1 N,
    ((m N n).choose (r+1) : ℝ)) / N
  let b := fun r : ℕ => c^(r+1) / (r+1).factorial
  have hB : ∀ j, Tendsto (B j) atTop (𝓝 (b j)) := fun j => hm (j+1) (by omega)
  refine approximate _ (fun j x => ∑ r ∈ range j, (-1:ℝ)^r * B r x) B
    _ b _ (truncated c)
    ((Real.summable_pow_div_factorial c).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
    (fun j => tendsto_finsetSum _ fun r _ => (hB r).const_mul _) hB ?_
  intro j x
  simp only [B,← mul_div_assoc,← sum_div,← sub_div,abs_div,Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mul_sum]
  rw [sum_comm (s := range j),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => binomialError (m x t) j)

lemma hit_iff (n L : ℕ) :
  let P := fun n k m : ℕ =>
    let p := (Nat.nth Nat.Prime (n-1) : ℤ)
    ∃ q : ℕ, q.Prime ∧ (p + k = 2^m * (q:ℤ) ∨ p - k = 2^m * (q:ℤ))
  a n ≤ L ↔ ∃ k ∈ Icc 1 L, ∃ m, P n k m := by
  intro P
  let p := Nat.nth Nat.Prime (n-1)
  let S := {k : ℕ | 1 ≤ k ∧
    (IsPowTwoTimesPrime ((p : ℤ) + k) ∨ IsPowTwoTimesPrime ((p : ℤ) - k))}
  have hp : p.Prime := Nat.prime_nth_prime _
  have hs : S.Nonempty := by
    refine ⟨p,hp.one_le,Or.inl ⟨1,p,hp,?_⟩⟩
    ring
  change sInf S ≤ L ↔ _
  constructor
  · intro h
    obtain ⟨hk,hq⟩ := Nat.sInf_mem hs
    refine ⟨sInf S, mem_Icc.mpr ⟨hk,h⟩,?_⟩
    rcases hq with ⟨m,q,hq,he⟩ | ⟨m,q,hq,he⟩
    · exact ⟨m,q,hq,Or.inl he⟩
    · exact ⟨m,q,hq,Or.inr he⟩
  · rintro ⟨k,hk,m,q,hq,he⟩
    obtain ⟨hk,hl⟩ := mem_Icc.mp hk
    refine le_trans (Nat.sInf_le (s := S) (m := k) ⟨hk,?_⟩) hl
    rcases he with he | he
    · exact Or.inl ⟨m,q,hq,he⟩
    · exact Or.inr ⟨m,q,hq,he⟩

lemma cutoff (A : ℕ → ℝ) (F E : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (L : ℝ)
    (hb : Tendsto b atTop (𝓝 L))
    (hf : ∀ K, 0 < K → Tendsto (F K) atTop (𝓝 (b K)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ᶠ N in atTop, E K N ≤ ε)
    (hs : ∀ K N, F K N ≤ A N ∧ A N ≤ F K N + E K N) :
    Tendsto A atTop (𝓝 L) := by
  rw [tendsto_order]
  constructor
  · intro z hz
    obtain ⟨K,hK,hz'⟩ := ((eventually_gt_atTop 0).and
      (hb.eventually (lt_mem_nhds hz))).exists
    filter_upwards [(hf K hK).eventually (lt_mem_nhds hz')] with N hN
    exact lt_of_lt_of_le hN (hs K N).1
  · intro z hz
    let ε := (z-L)/2
    have hε : 0 < ε := by unfold ε; linarith
    have hz' : L < z-ε := by unfold ε; linarith
    obtain ⟨K,hK,hb',he'⟩ := ((eventually_gt_atTop 0).and
      ((hb.eventually (gt_mem_nhds hz')).and (he ε hε))).exists
    filter_upwards [(hf K hK).eventually (gt_mem_nhds hb'),he'] with N hN hE
    exact lt_of_le_of_lt (hs K N).2 (by linarith)

lemma split_hits (P : ℕ → ℕ → ℕ → Prop) (L K N : ℕ)
    (hp : ∀ n, a n ≤ L ↔ ∃ k ∈ Icc 1 L, ∃ m, P n k m) :
    let f := fun n => if 0 < ((Icc 1 L).filter fun k => ∃ m < K, P n k m).card
      then (1:ℝ) else 0
    let e := fun n => if ∃ k ∈ Icc 1 L, ∃ m ≥ K, P n k m then (1:ℝ) else 0
    let g := fun n => if a n ≤ L then (1:ℝ) else 0
    (∑ n ∈ Icc 1 N, f n) / N ≤ (∑ n ∈ Icc 1 N, g n) / N ∧
      (∑ n ∈ Icc 1 N, g n) / N ≤ (∑ n ∈ Icc 1 N, f n) / N + (∑ n ∈ Icc 1 N, e n) / N := by
  intro f e g
  have h (n : ℕ) : f n ≤ g n ∧ g n ≤ f n + e n := by
    have hi : a n ≤ L ↔
        (0 < ((Icc 1 L).filter fun k => ∃ m < K, P n k m).card) ∨
        (∃ k ∈ Icc 1 L, ∃ m ≥ K, P n k m) := by
      rw [hp,card_pos]
      constructor
      · rintro ⟨k,hk,m,hm⟩
        rcases lt_or_ge m K with h|h
        · exact Or.inl ⟨k,mem_filter.mpr ⟨hk,m,h,hm⟩⟩
        · exact Or.inr ⟨k,hk,m,h,hm⟩
      · rintro (⟨k,hk⟩|⟨k,hk,m,_,hm⟩)
        · obtain ⟨hk,m,_,hm⟩ := mem_filter.mp hk
          exact ⟨k,hk,m,hm⟩
        · exact ⟨k,hk,m,hm⟩
    unfold f e g
    split_ifs <;> grind
  rw [← add_div,← sum_add_distrib]
  exact ⟨div_le_div_of_nonneg_right (sum_le_sum fun n _ => (h n).1) (by positivity),
    div_le_div_of_nonneg_right (sum_le_sum fun n _ => (h n).2) (by positivity)⟩

lemma full_hits (h₁ : H1) (h₂ : H2) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,
      if a n ≤ ⌊t * Real.log N⌋₊ then (1:ℝ) else 0) / N)
      atTop (𝓝 (1-Real.exp (-(4*t)))) := by
  let P := fun n k m : ℕ =>
    let p := (Nat.nth Nat.Prime (n-1) : ℤ)
    ∃ q : ℕ, q.Prime ∧ (p + k = 2^m * (q:ℤ) ∨ p - k = 2^m * (q:ℤ))
  let L := fun N : ℕ => ⌊t * Real.log N⌋₊
  let C := fun K N n : ℕ => ((Icc 1 (L N)).filter fun k => ∃ m < K, P n k m).card
  let F := fun K N : ℕ => (∑ n ∈ Icc 1 N, if 0 < C K N n then (1:ℝ) else 0) / N
  let E := fun K N : ℕ => (∑ n ∈ Icc 1 N, if ∃ k ∈ Icc 1 (L N), ∃ m ≥ K, P n k m
    then (1:ℝ) else 0) / N
  let b := fun K : ℕ => 1 - Real.exp (-(4*t*(1-(1/2:ℝ)^K)))
  refine cutoff _ F E b _ ?_ (fun K hK => occupancy (C K) _ (h₁ K hK t ht))
    (by
      intro ε hε
      filter_upwards [h₂ t ht ε hε] with K hK
      filter_upwards [hK] with N hN
      unfold E L P
      convert hN using 1
      congr 1
      apply sum_congr rfl
      intro n _
      split_ifs <;> grind) (fun K N => split_hits P (L N) K N (fun n => hit_iff n (L N)))
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
    (((((tendsto_const_nhds (x := (1:ℝ))).sub hz).const_mul (4*t)).neg).rexp)
  simpa only [sub_zero,mul_one] using hh

lemma tail (h₁ : H1) (h₂ : H2) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N,
      if t < (a n:ℝ)/Real.log N then (1:ℝ) else 0) / N)
      atTop (𝓝 (Real.exp (-(4*t)))) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (full_hits h₁ h₂ t ht)
  rw [sub_sub_cancel] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have h1 : (1:ℝ) = (∑ _n ∈ Icc 1 N, (1:ℝ)) / N := by
    simp [Nat.card_Icc,div_self (by positivity : (N:ℝ) ≠ 0)]
  conv_lhs => lhs; rw [h1]
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [lt_div_iff₀ hl,Nat.le_floor_iff (by positivity : 0 ≤ t*Real.log N)]
  split_ifs <;> grind

open MeasureTheory

lemma one_window (M y : ℝ) (hM : 0 ≤ M) (hy : 0 ≤ y) :
    (∫ t in Set.Ioo 0 M, if t < y then (1:ℝ) else 0) = min y M := by
  have he : (fun t : ℝ => if t < y then (1:ℝ) else 0) =
      (Set.Iio y).indicator (fun _ => (1:ℝ)) := by
    ext t
    simp [Set.indicator]
  rw [he,setIntegral_indicator measurableSet_Iio,Set.Ioo_inter_Iio,setIntegral_const,
    Real.volume_real_Ioo,sub_zero,max_eq_left (le_min hM hy),smul_eq_mul,mul_one,min_comm]

lemma integrable_window (M y : ℝ) :
    IntegrableOn (fun t : ℝ => if t < y then (1:ℝ) else 0) (Set.Ioo 0 M) := by
  have h : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioo 0 M) := (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  have he : (fun t : ℝ => if t < y then (1:ℝ) else 0) =
      (Set.Iio y).indicator (fun _ => (1:ℝ)) := by
    ext t
    simp [Set.indicator]
  rw [he]
  exact Integrable.indicator h measurableSet_Iio

lemma layer (M : ℝ) (hM : 0 ≤ M) (N : ℕ) (hN : 1 < N) :
    (∫ t in Set.Ioo 0 M, (∑ n ∈ Icc 1 N,
      if t < (a n:ℝ)/Real.log N then (1:ℝ) else 0) / N) =
    (∑ n ∈ Icc 1 N, min (a n : ℝ) (M * Real.log N)) / ((N:ℝ) * Real.log N) := by
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  rw [integral_div,integral_finsetSum _ (fun i _ => integrable_window M ((a i:ℝ)/Real.log N)),
    mul_comm (N:ℝ),← div_div]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [one_window _ _ hM (by positivity),← min_div_div_right hl.le,mul_div_cancel_right₀ _ hl.ne']

lemma tail_bound (t : ℝ) (N : ℕ) :
    ‖(∑ n ∈ Icc 1 N, if t < (a n:ℝ)/Real.log N then (1:ℝ) else 0) / N‖ ≤ 1 := by
  have h : (∑ n ∈ Icc 1 N, if t < (a n:ℝ)/Real.log N then (1:ℝ) else 0) ≤
      ∑ _n ∈ Icc 1 N, (1:ℝ) := by
    exact sum_le_sum fun _ _ => by split <;> norm_num
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one] at h
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg
    (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity))]
  by_cases hn : N = 0
  · simp [hn]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < N)).2 (by simpa using h)

lemma limit_pos (M : ℝ) (hM : 0 < M) :
    0 < ∫ t in Set.Ioo 0 M, Real.exp (-(4*t)) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-(4*t))) := by fun_prop
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(4*t))) (Set.Ioo 0 M) :=
    hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h := setIntegral_mono_on (f := fun _ => Real.exp (-(4*M)))
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hi measurableSet_Ioo
    (fun t ht => Real.exp_le_exp.mpr (by linarith [ht.2]))
  apply lt_of_lt_of_le _ h
  rw [setIntegral_const,Real.volume_real_Ioo,sub_zero,max_eq_left hM.le,smul_eq_mul]
  positivity

lemma evaluate (M : ℝ) (hM : 0 < M) :
    (∫ t in Set.Ioo 0 M, Real.exp (-(4*t))) = (1-Real.exp (-(4*M)))/4 := by
  have hd (t : ℝ) (_ : t ∈ Set.uIcc 0 M) :
      HasDerivAt (fun x : ℝ => -Real.exp (-(4*x))/4) (Real.exp (-(4*t))) t := by
    have h := (((((hasDerivAt_id' t).const_mul (4:ℝ)).neg).exp).neg).div_const (4:ℝ)
    simp only [Pi.neg_apply] at h
    rw [show -(Real.exp (-(4*t)) * -(4*1))/4 = Real.exp (-(4*t)) by ring] at h
    exact h
  have hc : Continuous (fun t : ℝ => Real.exp (-(4*t))) := by fun_prop
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hM.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  rw [mul_zero,neg_zero,Real.exp_zero]
  ring

lemma clipped (h₁ : H1) (h₂ : H2) (M : ℕ) (hm : 0 < M) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, min (a n : ℝ) (M * Real.log N)) /
      ((N:ℝ) * Real.log N)) atTop (𝓝 ((1-Real.exp (-(4*M)))/4)) := by
  rw [← evaluate M (by positivity)]
  let F := fun (N : ℕ) (t : ℝ) => (∑ n ∈ Icc 1 N,
    if t < (a n:ℝ)/Real.log N then (1:ℝ) else 0) / N
  let μ := volume.restrict (Set.Ioo (0:ℝ) M)
  have hi (N : ℕ) : Integrable (F N) μ := by
    exact (integrable_finsetSum (Icc 1 N) (fun n _ =>
      integrable_window M ((a n:ℝ)/Real.log N))).div_const _
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
    (f := fun t => Real.exp (-(4*t))) (fun _ => (1:ℝ))
    (fun N => (hi N).aestronglyMeasurable) (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    (fun N => Eventually.of_forall fun t => tail_bound t N)
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => tail h₁ h₂ t ht.1)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact layer M (by positivity) N hN

theorem main : H1 → H2 → OMA.R_oeis_a213982_R1.H1 := by
  intro h₁ h₂ M hm
  refine ⟨_, ?_, clipped h₁ h₂ M hm⟩
  rw [← evaluate M (by positivity)]
  exact limit_pos M (by positivity)
end OMA.R_oeis_a213982_R1_H1_R1
