import OMAReductions.R_oeis_a006487_R2

-- Reduction oeis-a006487.R2.H1.R1 of step oeis-a006487.R2.H1
-- Credit: @MonMothma1ABY

/-!
# A sparse integer criterion for the greedy expansion of √2

The numerator error and Pell viewpoint are inspired by @Takagi-Keen,
desk note 1028342 on oeis-a006487. Here the depth uses direct comparisons
against powers of 3 - 2√2, without any digit expansion.

State i represents the partial sum through i, starting at 1/1. Integer
squares certify the next greedy term. Write e = q√2 - p, with 0 < e ≤ 1.
If A + B√2 = (3 + 2√2)^k, the test e ≤ (3 - 2√2)^k is exactly
2(q+B)² ≤ (p+A)². The largest passing k gives the depth m.

H1 is proved by certificate. H2 is the remaining arithmetic question.
The theorem necessary proves the converse even if the original cofinal
bound uses smaller denominators after cancellation. The geometric weights
allow all increases with 2m' ≤ 3m to be discarded at once.
-/

namespace OMA.R_oeis_a006487_R2_H1_R1

open OMA.S_oeis_a006487 OMA.R_oeis_a006487_R2

/-- Exact arithmetic certificates for the greedy expansion and Pell depth. -/
def H1 : Prop :=
  ∃ p q a A B m : ℕ → ℕ,
    p 0 = 1 ∧
    q 0 = 1 ∧
    (∀ i, 0 < a i) ∧
    (∀ i, p (i+1) = p i * a i + q i) ∧
    (∀ i, q (i+1) = q i * a i) ∧
    (∀ i, (p i * a i + q i)^2 < 2*(q i*a i)^2) ∧
    (∀ i, 2*(q i*(a i-1))^2 ≤ (p i*(a i-1)+q i)^2) ∧
    A 0 = 1 ∧
    B 0 = 0 ∧
    (∀ i, A (i+1) = 3*A i + 4*B i) ∧
    (∀ i, B (i+1) = 2*A i + 3*B i) ∧
    (∀ i, 2*(q i+B (m i))^2 ≤ (p i+A (m i))^2) ∧
    (∀ i, (p i+A (m i+1))^2 < 2*(q i+B (m i+1))^2)

/-- Only depth increases exceeding a factor of 3/2 contribute to this test.
All quantification and all finite sums here are over natural numbers. -/
def H2 : Prop :=
  ∀ p q a A B m : ℕ → ℕ,
    p 0 = 1 →
    q 0 = 1 →
    (∀ i, 0 < a i) →
    (∀ i, p (i+1) = p i * a i + q i) →
    (∀ i, q (i+1) = q i * a i) →
    (∀ i, (p i * a i + q i)^2 < 2*(q i*a i)^2) →
    (∀ i, 2*(q i*(a i-1))^2 ≤ (p i*(a i-1)+q i)^2) →
    A 0 = 1 →
    B 0 = 0 →
    (∀ i, A (i+1) = 3*A i + 4*B i) →
    (∀ i, B (i+1) = 2*A i + 3*B i) →
    (∀ i, 2*(q i+B (m i))^2 ≤ (p i+A (m i))^2) →
    (∀ i, (p i+A (m i+1))^2 < 2*(q i+B (m i+1))^2) →
    ∃ C : ℕ, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (if 3*m i < 2*m (i+1) then m (i+1) else 0)*2^(n-1-i)) ≤ C*2^n

theorem height_step (a q m : ℕ) (e : ℝ) (hq : 0 < q)
    (he : (1/8:ℝ)^(m+1) < e) (he' : e ≤ (1/4:ℝ)^m)
    (hl : (q:ℝ)/e < a) (hu : (a:ℝ) < (q:ℝ)/e+1) :
    2*Real.logb 2 (q:ℝ) + m ≤ Real.logb 2 ((q*a:ℕ):ℝ) ∧
    Real.logb 2 ((q*a:ℕ):ℝ) ≤ 2*Real.logb 2 (q:ℝ) + 3*m + 4 := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have he0 : 0 < e := lt_trans (by positivity) he
  have ha : 0 < (a:ℝ) := lt_trans (by positivity) hl
  have lb : (q:ℝ)*2^m ≤ a := by
    apply le_trans _ hl.le
    rw [div_pow,one_pow] at he'
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity) he0 he')
    rw [div_div_eq_mul_div,div_one]
    gcongr
    norm_num
  have ub : (a:ℝ) ≤ (q:ℝ)*2^(3*m+4) := by
    rw [div_pow,one_pow] at he
    have b := div_le_div_of_nonneg_left (show (0:ℝ) ≤ q by positivity)
      (show (0:ℝ) < 1/8^(m+1) by positivity) he.le
    rw [div_div_eq_mul_div,div_one] at b
    have b1 := one_le_mul_of_one_le_of_one_le hq1
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=m+1))
    rw [show 3*m+4=3*(m+1)+1 by omega, pow_succ, pow_mul, show (2:ℝ)^3=8 by norm_num]
    linarith
  have lo := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) (by positivity) lb
  have hi := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) ha ub
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at lo hi
  rw [Nat.cast_mul, Real.logb_mul (by positivity) ha.ne']
  push_cast at hi
  constructor <;> linarith

theorem greedy_bounds (i q : ℕ) (hq : 0 < q) (e : ℝ)
    (he : e = (q:ℝ)*remainder (i+1)) :
    (q:ℝ)/e < greedyDenom (i+1) ∧ (greedyDenom (i+1):ℝ) < (q:ℝ)/e + 1 := by
  have h := remainder_good (i+1)
  have hi : Irrational (1/remainder (i+1)) := by simpa [one_div] using h.2.inv
  rw [he, show (q:ℝ) / ((q:ℝ) * remainder (i+1)) = 1 / remainder (i+1) by field_simp]
  exact ⟨lt_of_le_of_ne (Nat.le_ceil _) (hi.ne_nat _),
    Nat.ceil_lt_add_one (one_div_pos.mpr h.1).le⟩

private lemma ratio_bounds :
    (1/8 : ℝ) < 3 - 2*Real.sqrt 2 ∧ 3 - 2*Real.sqrt 2 < (1/4 : ℝ) := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma pell_error (A B : ℕ → ℕ) (hA : A 0 = 1) (hB : B 0 = 0)
    (ha : ∀ i, A (i+1) = 3*A i + 4*B i) (hb : ∀ i, B (i+1) = 2*A i + 3*B i)
    (m : ℕ) : (A m : ℝ) - (B m : ℝ)*Real.sqrt 2 = (3 - 2*Real.sqrt 2)^m := by
  induction m with
  | zero => simp [hA, hB]
  | succ m ih =>
    rw [ha, hb, pow_succ, ← ih]
    push_cast
    linear_combination -2*(B m : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private lemma cross_iff (a b p q : ℕ) :
    2*(q+b)^2 ≤ (p+a)^2 ↔ (q : ℝ)*Real.sqrt 2 - p ≤ (a : ℝ) - (b : ℝ)*Real.sqrt 2 := by
  have hc : 2*(q+b)^2 ≤ (p+a)^2 ↔ (2 : ℝ)*(q+b : ℝ)^2 ≤ (p+a : ℝ)^2 := by norm_cast
  have he : (2 : ℝ)*(q+b : ℝ)^2 = ((q+b : ℝ)*Real.sqrt 2)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hc, he, sq_le_sq₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem pell_depth (A B : ℕ → ℕ) (hA : A 0 = 1) (hB : B 0 = 0)
    (ha : ∀ i, A (i+1) = 3*A i + 4*B i) (hb : ∀ i, B (i+1) = 2*A i + 3*B i)
    (p q : ℕ) (hpos : 0 < (q:ℝ)*Real.sqrt 2 - p) (hle : (q:ℝ)*Real.sqrt 2 - p ≤ 1) :
    ∃ m : ℕ, 2*(q+B m)^2 ≤ (p+A m)^2 ∧ (p+A (m+1))^2 < 2*(q+B (m+1))^2 := by
  have hex := exists_pow_lt_of_lt_one hpos
    (show 3 - 2*Real.sqrt 2 < 1 from ratio_bounds.2.trans (by norm_num))
  have hfirst := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro he
    rw [he, pow_zero] at hfirst
    exact (not_lt.mpr hle) hfirst
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hm] at hfirst
  refine ⟨m, ?_, ?_⟩
  · rw [cross_iff, pell_error A B hA hB ha hb]
    exact le_of_not_gt (Nat.find_min hex (show m < Nat.find hex by omega))
  · rw [← not_le, cross_iff, pell_error A B hA hB ha hb]
    exact not_le.mpr hfirst

theorem depth_bounds (A B : ℕ → ℕ) (hA : A 0 = 1) (hB : B 0 = 0)
    (ha : ∀ i, A (i+1) = 3*A i + 4*B i) (hb : ∀ i, B (i+1) = 2*A i + 3*B i)
    (p q : ℕ) (m : ℕ) (h1 : 2*(q+B m)^2 ≤ (p+A m)^2)
    (h2 : (p+A (m+1))^2 < 2*(q+B (m+1))^2) :
    (1/8:ℝ)^(m+1) < (q:ℝ)*Real.sqrt 2 - p ∧ (q:ℝ)*Real.sqrt 2 - p ≤ (1/4:ℝ)^m := by
  rw [cross_iff, pell_error A B hA hB ha hb] at h1
  rw [← not_le, cross_iff, pell_error A B hA hB ha hb] at h2
  have h0 : (0:ℝ) ≤ 1/8 := by norm_num
  exact ⟨lt_of_le_of_lt (pow_le_pow_left₀ h0 ratio_bounds.1.le (m+1)) (lt_of_not_ge h2),
    h1.trans (pow_le_pow_left₀ (h0.trans ratio_bounds.1.le) ratio_bounds.2.le m)⟩

theorem track (p q a : ℕ → ℕ) (hp : p 0 = 1) (hq : q 0 = 1) (ha : ∀ i, 0 < a i)
    (P : ∀ i, p (i+1) = p i * a i + q i) (Q : ∀ i, q (i+1) = q i * a i)
    (lo : ∀ i, (p i * a i + q i)^2 < 2*(q i*a i)^2)
    (hi : ∀ i, 2*(q i*(a i-1))^2 ≤ (p i*(a i-1)+q i)^2) (i : ℕ) :
    0 < q i ∧ (q i:ℝ)*Real.sqrt 2 - p i = (q i:ℝ)*remainder (i+1) ∧
      a i = greedyDenom (i+1) := by
  have select (k : ℕ) (hqk : 0 < q k)
      (h : (q k:ℝ)*Real.sqrt 2 - p k = (q k:ℝ)*remainder (k+1)) :
      a k = greedyDenom (k+1) := by
    have qs : (0:ℝ) < q k := by exact_mod_cast hqk
    have hl : (p k:ℝ)*a k + q k < (q k:ℝ)*a k*Real.sqrt 2 := by
      apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow ((q k:ℝ)*a k), Real.sq_sqrt (by norm_num), mul_comm _ (2:ℝ)]
      exact_mod_cast lo k
    have hu : (q k:ℝ)*(a k-1 : ℕ)*Real.sqrt 2 ≤ (p k:ℝ)*(a k-1 : ℕ) + q k := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      rw [mul_pow ((q k:ℝ)*(a k-1 : ℕ)), Real.sq_sqrt (by norm_num), mul_comm _ (2:ℝ)]
      exact_mod_cast hi k
    obtain ⟨hr, hir⟩ := remainder_good (k+1)
    have hri : Irrational (1/remainder (k+1)) := by simpa [one_div] using hir.inv
    symm
    apply (Nat.ceil_eq_iff (ha k).ne').mpr
    constructor
    · refine lt_of_le_of_ne ?_ (hri.ne_nat _).symm
      apply (le_div_iff₀ hr).mpr
      apply (mul_le_mul_iff_right₀ qs).mp
      rw [mul_one, mul_left_comm, ← h]
      linarith only [hu]
    · apply (div_le_iff₀ hr).mpr
      apply (mul_le_mul_iff_right₀ qs).mp
      rw [mul_one, mul_left_comm, ← h]
      linarith only [hl]
  have state : 0 < q i ∧ (q i:ℝ)*Real.sqrt 2 - p i = (q i:ℝ)*remainder (i+1) := by
    induction i with
    | zero =>
      have a0 : greedyDenom 0 = 1 := by
        apply (Nat.ceil_eq_iff (by decide)).mpr
        simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_one, remainder]
        refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      rw [hq,hp,remainder_step 0,a0]
      simp [remainder]
    | succ k ih =>
      have hsel := select k ih.1 ih.2
      have hak : (0:ℝ) < a k := by exact_mod_cast ha k
      rw [P,Q]
      refine ⟨Nat.mul_pos ih.1 (ha k), ?_⟩
      push_cast
      rw [remainder_step (k+1), ← hsel]
      calc
        _ = ((q k:ℝ)*Real.sqrt 2-p k)*a k-q k := by ring
        _ = _ := by rw [ih.2]; field_simp
  exact ⟨state.1,state.2,select i state.1 state.2⟩

theorem certify (p q a : ℕ) (hq : 0 < q) (hr : 0 < (q:ℝ)*Real.sqrt 2 - p)
    (lt : (q:ℝ) / ((q:ℝ)*Real.sqrt 2 - p) < a)
    (gt : (a:ℝ) < (q:ℝ) / ((q:ℝ)*Real.sqrt 2 - p) + 1) :
    (p*a+q)^2 < 2*(q*a)^2 ∧ 2*(q*(a-1))^2 ≤ (p*(a-1)+q)^2 := by
  have ha : 0 < (a:ℝ) := lt_trans (div_pos (by positivity) hr) lt
  have ha1 : 1 ≤ a := Nat.succ_le_of_lt (by exact_mod_cast ha)
  have hl : (p:ℝ)*a + q < (q:ℝ)*a*Real.sqrt 2 := by
    linarith only [(div_lt_iff₀ hr).mp lt]
  have hu : (q:ℝ)*(a-1 : ℕ)*Real.sqrt 2 ≤ (p:ℝ)*(a-1 : ℕ) + q := by
    have h : (a:ℝ)-1 < (q:ℝ) / ((q:ℝ)*Real.sqrt 2 - p) := by linarith only [gt]
    rw [Nat.cast_sub ha1, Nat.cast_one]
    linarith only [(lt_div_iff₀ hr).mp h]
  have hls := (sq_lt_sq₀ (by positivity) (by positivity)).mpr hl
  have hus := (sq_le_sq₀ (by positivity) (by positivity)).mpr hu
  rw [mul_pow ((q:ℝ)*a), Real.sq_sqrt (by norm_num), mul_comm _ (2:ℝ)] at hls
  rw [mul_pow ((q:ℝ)*(a-1 : ℕ)), Real.sq_sqrt (by norm_num), mul_comm _ (2:ℝ)] at hus
  exact ⟨by exact_mod_cast hls, by exact_mod_cast hus⟩

theorem weight_succ (m : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), m i * 2^((n+1)-1-i)) =
      2*(∑ i ∈ Finset.range n, m i * 2^(n-1-i)) + m n := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [show n-i = n-1-i+1 by omega, pow_succ]
  ring

/-- Bounds for the weighted sums are equivalent to bounds for just
the next values at jumps above a factor of three halves. -/
theorem jumps (m : ℕ → ℕ) :
    (∃ C : ℕ, ∀ n : ℕ, (∑ i ∈ Finset.range n, m i*2^(n-1-i)) ≤ C*2^n) ↔
    (∃ C : ℕ, ∀ n : ℕ, (∑ i ∈ Finset.range n,
      (if 3*m i < 2*m (i+1) then m (i+1) else 0)*2^(n-1-i)) ≤ C*2^n) := by
  let charge := fun i => if 3*m i < 2*m (i+1) then m (i+1) else 0
  let W := fun (f : ℕ → ℕ) (n : ℕ) => ∑ i ∈ Finset.range n, f i * 2^(n-1-i)
  let tail := fun i => m (i+1)
  have shift (n : ℕ) : W tail n + m 0 * 2^n = W m (n+1) := by
    unfold W tail
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n-(i+1) = n-1-i by omega]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨2*C, fun n => ?_⟩
    change W charge n ≤ _
    calc
      W charge n ≤ W tail n := by
        refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
        unfold charge tail
        split <;> omega
      _ ≤ W tail n + m 0 * 2^n := Nat.le_add_right _ _
      _ = W m (n+1) := shift n
      _ ≤ C*2^(n+1) := hC (n+1)
      _ = _ := by ring
  · rintro ⟨C, hC⟩
    refine ⟨2*(m 0 + C), fun n => ?_⟩
    have step : 2*W tail n ≤ 3*W m n + 2*W charge n := by
      unfold W
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul]
      apply Nat.mul_le_mul_right
      unfold charge tail
      split <;> omega
    have hs : W tail n + m 0 * 2^n = 2*W m n + m n :=
      (shift n).trans (weight_succ m n)
    have hc : W charge n ≤ C * 2^n := hC n
    change W m n ≤ _
    rw [mul_assoc, add_mul]
    omega

-- Separation by @jgsuresh.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2e0813a0e96b41520f949767802ba764a1de428/proofs/oeis-a006487.R2.H2.lean (via LTS Wiki)
/-! Rational numbers below the square root of two are separated from it by
an inverse-square bound, using the positive integer 2*q^2-p^2. -/

theorem separation : OMA.R_oeis_a006487_R2.H2 := by
  intro p q hq hl
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpR : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hst : Real.sqrt 2 < 2 := by nlinarith
  have hquot : 0 ≤ (p : ℝ) / q := div_nonneg hpR hqR.le
  have hmul : (p : ℝ) < Real.sqrt 2 * q := (div_lt_iff₀ hqR).mp hl
  have hsmall : (p : ℝ)^2 < 2 * (q : ℝ)^2 := by
    calc
      (p : ℝ)^2 < (Real.sqrt 2 * q)^2 := by nlinarith [mul_pos (sub_pos.mpr hmul) (show 0 < Real.sqrt 2 * q + p by positivity)]
      _ = 2 * (q : ℝ)^2 := by rw [mul_pow, hs]
  have hnat : p^2 < 2*q^2 := by exact_mod_cast hsmall
  have hone : (p : ℝ)^2 + 1 ≤ 2 * (q : ℝ)^2 := by exact_mod_cast (show p^2+1 ≤ 2*q^2 by omega)
  have hq2 : (0 : ℝ) < (q : ℝ)^2 := by positivity
  have hd : 0 < Real.sqrt 2 - (p : ℝ) / q := sub_pos.mpr hl
  have hprod : 1 ≤ ((Real.sqrt 2 - (p : ℝ)/q) * (Real.sqrt 2 + (p : ℝ)/q)) * (q : ℝ)^2 := by
    rw [show (Real.sqrt 2 - (p : ℝ)/q) * (Real.sqrt 2 + (p : ℝ)/q) = 2 - ((p : ℝ)/q)^2 by nlinarith]
    field_simp
    nlinarith
  have hupper : Real.sqrt 2 + (p : ℝ)/q ≤ 4 := by linarith
  apply (div_le_iff₀ hd).mpr
  calc
    (1 : ℝ) ≤ (Real.sqrt 2 - (p : ℝ)/q) * (Real.sqrt 2 + (p : ℝ)/q) * (q : ℝ)^2 := hprod
    _ ≤ (Real.sqrt 2 - (p : ℝ)/q) * 4 * (q : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupper hd.le) hq2.le
    _ = 4 * (q : ℝ)^2 * (Real.sqrt 2 - (p : ℝ)/q) := by ring

/-- The product of the greedy denominators after the initial 1 is bounded
by the square of the next denominator. -/
theorem product_bound (q : ℕ → ℕ) (hq : q 0 = 1)
    (hstep : ∀ i, q (i+1) = q i * greedyDenom (i+1)) (i : ℕ) :
    (q i : ℝ) ≤ (greedyDenom (i+1) : ℝ)^2 := by
  induction i with
  | zero =>
    rw [hq, Nat.cast_one]
    have h3 : (3 : ℝ) ≤ greedyDenom (0+1) := by exact_mod_cast tail_three 0
    nlinarith
  | succ i ih =>
    let a : ℝ := greedyDenom (i+1)
    let b : ℝ := greedyDenom (i+1+1)
    have ha : 3 ≤ a := by dsimp [a]; exact_mod_cast tail_three i
    have grow : a*(a-1) < b := greedy_growth (i+1)
    have aux : a ≤ (a-1)^2 := by nlinarith [sq_nonneg (a-3)]
    rw [hstep, Nat.cast_mul]
    calc
      _ ≤ a^2 * a := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ a)
      _ ≤ a^2 * (a-1)^2 := mul_le_mul_of_nonneg_left aux (sq_nonneg _)
      _ = (a*(a-1))^2 := (mul_pow _ _ _).symm
      _ ≤ b^2 := pow_le_pow_left₀ (by nlinarith) grow.le 2

-- The cofinal estimate follows @simondev-yt-bot's use of the monotonicity
-- argument adapted from @OriRune in the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c1f5e7d0636b2f07b8b6b2226fe1d029eb5d89f/reductions/oeis-a006487.R2.lean#L108-L133 (via LTS Wiki)
theorem cofinal_bound (q : ℕ → ℕ) (hq : q 0 = 1) (hqpos : ∀ i, 0 < q i)
    (hstep : ∀ i, q (i+1) = q i * greedyDenom (i+1)) (h : OMA.R_oeis_a006487_R2.H1) :
    ∃ C : ℕ, ∀ i : ℕ, Real.logb 2 (q i : ℝ) ≤ (C:ℝ)*2^i := by
  obtain ⟨C, sparse⟩ := h
  let u := fun n : ℕ => Real.logb 2 ((greedyDenom (n+1):ℝ)/2) / 2^(n+1)
  have bound (j : ℕ) : u j ≤ 1 + 2*C := by
    obtain ⟨n, hn, p, q, hq, he, hlog⟩ := sparse j
    apply (show u j ≤ u n from normalized_mono hn).trans
    have hr := (remainder_good (n + 1)).1
    have hv := separation p q hq (by linarith)
    rw [show Real.sqrt 2 - (p : ℝ) / q = remainder (n+1) by linarith] at hv
    have hd : greedyDenom (n+1) ≤ 4 * q ^ 2 := Nat.ceil_le.mpr (by push_cast; exact hv)
    have hd' : (greedyDenom (n+1) : ℝ) ≤ 4 * (q : ℝ)^2 := by exact_mod_cast hd
    have h3 : (3:ℝ) ≤ greedyDenom (n+1) := by exact_mod_cast tail_three n
    have hlog' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by linarith : (0:ℝ) < (greedyDenom (n+1):ℝ)/2)
      (by linarith : (greedyDenom (n+1):ℝ)/2 ≤ 2 * (q:ℝ)^2)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_pow] at hlog'
    dsimp [u]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^(n+1))).mpr
    push_cast at hlog'
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n+1)]
  obtain ⟨N, hN⟩ := exists_nat_gt (6 + 8*C)
  refine ⟨N, fun i => ?_⟩
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr (hqpos i)) (product_bound q hq hstep i)
  rw [Real.logb_pow] at hlog
  push_cast at hlog
  have ha : (3 : ℝ) ≤ greedyDenom (i+1) := by exact_mod_cast tail_three i
  have hu := bound i
  unfold u at hu
  rw [Real.logb_div (by linarith) (by norm_num), Real.logb_self_eq_one (by norm_num),
    div_le_iff₀ (by positivity : (0:ℝ) < 2^(i+1)), pow_succ] at hu
  have hlarge := mul_le_mul_of_nonneg_right hN.le (by positivity : (0:ℝ) ≤ 2^i)
  have hone := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)
  linarith only [hlarge, hone, hu, hlog]

theorem build_certificate (p q a : ℕ → ℕ) (hp : p 0 = 1) (hq : q 0 = 1)
    (ha : ∀ i, 0 < a i) (P : ∀ i, p (i+1) = p i * a i + q i)
    (Q : ∀ i, q (i+1) = q i * a i) (haeq : ∀ i, a i = greedyDenom (i+1)) : H1 := by
  let e : ℕ → ℝ := fun i => (q i:ℝ)*Real.sqrt 2 - p i
  have qpos (i) : 0 < q i := by
    induction i with
    | zero => rw [hq]; decide
    | succ i ih => rw [Q]; exact Nat.mul_pos ih (ha i)
  have step (i) : e (i+1) = e i * a i - q i := by
    unfold e
    rw [P,Q]
    push_cast
    ring
  have he (i) : e i = (q i:ℝ)*remainder (i+1) := by
    induction i with
    | zero =>
      have h0 : greedyDenom 0 = 1 := by
        have ht := Real.sqrt_nonneg 2
        have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
        change Nat.ceil (1/Real.sqrt 2) = 1
        have hpos : 0 < Real.sqrt 2 := by positivity
        apply le_antisymm
        · apply Nat.ceil_le.mpr
          rw [Nat.cast_one, div_le_iff₀ hpos]
          nlinarith
        · exact Nat.ceil_pos.mpr (one_div_pos.mpr hpos)
      unfold e
      rw [hp,hq,remainder_step,h0]
      simp [remainder]
    | succ i ih =>
      rw [step,ih,Q,remainder_step (i+1),Nat.cast_mul, ← haeq i]
      change (q i:ℝ)*remainder (i+1)*a i-q i =
        (q i:ℝ)*a i*(remainder (i+1)-1/(a i:ℝ))
      have hi := ha i
      field_simp
  have epos (i) : 0 < e i := by
    rw [he]
    exact mul_pos (by exact_mod_cast qpos i) (remainder_good _).1
  have hround (i) : (q i:ℝ)/e i < a i ∧ (a i:ℝ) < (q i:ℝ)/e i+1 :=
    by rw [haeq i]; exact greedy_bounds i _ (qpos i) _ (he i)
  have le (i) : e i ≤ 1 := by
    induction i with
    | zero =>
      unfold e
      rw [hp,hq,Nat.cast_one]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    | succ i ih =>
      have hl := (lt_div_iff₀ (epos i)).mp
        (show (a i:ℝ)-1 < (q i:ℝ)/e i by linarith [(hround i).2])
      rw [step]
      linarith
  let T : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) (1,0)
    (fun _ z => (3*z.1+4*z.2,2*z.1+3*z.2))
  let A := fun i => (T i).1
  let B := fun i => (T i).2
  have PA (i) : A (i+1) = 3*A i + 4*B i := rfl
  have PB (i) : B (i+1) = 2*A i + 3*B i := rfl
  choose m h1 h2 using fun i =>
    pell_depth A B rfl rfl PA PB (p i) (q i) (epos i) (le i)
  have hs (i) := certify (p i) (q i) (a i) (qpos i) (epos i) (hround i).1 (hround i).2
  exact ⟨p,q,a,A,B,m,hp,hq,ha,P,Q,fun i => (hs i).1,fun i => (hs i).2,
    rfl,rfl,PA,PB,h1,h2⟩

/-- Build an infinite certificate, starting just after the unit term. -/
theorem certificate : H1 := by
  let a := fun i : ℕ => greedyDenom (i+1)
  let q : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun i z => z * a i)
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 1 (fun i z => z * a i + q i)
  exact build_certificate p q a rfl rfl
    (fun i => lt_of_lt_of_le (by decide : 0 < 3) (tail_three i))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem height_sum (q m : ℕ → ℕ) (hq : q 0 = 1)
    (step : ∀ i, 2*Real.logb 2 (q i:ℝ) + m i ≤ Real.logb 2 (q (i+1):ℝ) ∧
      Real.logb 2 (q (i+1):ℝ) ≤ 2*Real.logb 2 (q i:ℝ) + 3*m i + 4) (n : ℕ) :
    ((∑ i ∈ Finset.range n, m i * 2^(n-1-i) : ℕ):ℝ) ≤ Real.logb 2 (q n:ℝ) ∧
    Real.logb 2 (q n:ℝ) ≤
      3*((∑ i ∈ Finset.range n, m i * 2^(n-1-i) : ℕ):ℝ) + 4*(2:ℝ)^n - 4 := by
  induction n with
  | zero => simp [hq]
  | succ n ih =>
    rw [weight_succ m n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ (2:ℝ)]
    constructor <;> linarith [(step n).1,(step n).2]

theorem bounded_iff (q m : ℕ → ℕ) (hq : q 0 = 1)
    (step : ∀ i, 2*Real.logb 2 (q i:ℝ) + m i ≤ Real.logb 2 (q (i+1):ℝ) ∧
      Real.logb 2 (q (i+1):ℝ) ≤ 2*Real.logb 2 (q i:ℝ) + 3*m i + 4) :
    (∃ C : ℕ, ∀ i : ℕ, Real.logb 2 (q i:ℝ) ≤ (C:ℝ)*2^i) ↔
    (∃ C : ℕ, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (if 3*m i < 2*m (i+1) then m (i+1) else 0)*2^(n-1-i)) ≤ C*2^n) := by
  rw [← jumps m]
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,fun i => ?_⟩
    exact_mod_cast (height_sum q m hq step i).1.trans (h i)
  · rintro ⟨C,h⟩
    refine ⟨3*C+4,fun i => ?_⟩
    have h1 : ((∑ j ∈ Finset.range i, m j * 2^(i-1-j) : ℕ):ℝ) ≤ (C:ℝ)*2^i := by
      exact_mod_cast h i
    push_cast
    linarith [(height_sum q m hq step i).2]

/-- For any certified integer trajectory, the jump bound is equivalent to
a uniform height bound for the unreduced product denominators. -/
theorem comparison (p q a A B m : ℕ → ℕ)
    (hp : p 0 = 1)
    (hq : q 0 = 1)
    (ha : ∀ i, 0 < a i)
    (P : ∀ i, p (i+1) = p i * a i + q i)
    (Q : ∀ i, q (i+1) = q i * a i)
    (lo : ∀ i, (p i * a i + q i)^2 < 2*(q i*a i)^2)
    (hi : ∀ i, 2*(q i*(a i-1))^2 ≤ (p i*(a i-1)+q i)^2)
    (hA : A 0 = 1)
    (hB : B 0 = 0)
    (PA : ∀ i, A (i+1) = 3*A i + 4*B i)
    (PB : ∀ i, B (i+1) = 2*A i + 3*B i)
    (h1 : ∀ i, 2*(q i+B (m i))^2 ≤ (p i+A (m i))^2)
    (h2 : ∀ i, (p i+A (m i+1))^2 < 2*(q i+B (m i+1))^2) :
    (∃ C : ℕ, ∀ i : ℕ, Real.logb 2 (q i:ℝ) ≤ (C:ℝ)*2^i) ↔
    (∃ C : ℕ, ∀ n : ℕ,
      (∑ i ∈ Finset.range n, (if 3*m i < 2*m (i+1) then m (i+1) else 0)*2^(n-1-i)) ≤ C*2^n) := by
  apply bounded_iff q m hq
  intro i
  obtain ⟨hq', he, heq⟩ := track p q a hp hq ha P Q lo hi i
  have hd := depth_bounds A B hA hB PA PB (p i) (q i) (m i) (h1 i) (h2 i)
  have hg := greedy_bounds i (q i) hq' _ he
  rw [Q, heq]
  exact height_step _ _ _ _ hq' hd.1 hd.2 hg.1 hg.2

/-- Arbitrarily late presentations with cancellation already imply the
purely integer jump condition on every trajectory. -/
theorem necessary (h : OMA.R_oeis_a006487_R2.H1) : H2 := by
  intro p q a A B m hp hq ha P Q lo hi hA hB PA PB h1 h2
  apply (comparison p q a A B m hp hq ha P Q lo hi hA hB PA PB h1 h2).mp
  have ht := track p q a hp hq ha P Q lo hi
  exact cofinal_bound q hq (fun i => (ht i).1)
    (fun i => by rw [Q, (ht i).2.2]) h

theorem main : H1 → H2 → OMA.R_oeis_a006487_R2.H1 := by
  rintro ⟨p,q,a,A,B,m,hp,hq,ha,P,Q,lo,hi,hA,hB,PA,PB,h1,h2⟩ bound
  obtain ⟨C,hC⟩ := (comparison p q a A B m hp hq ha P Q lo hi hA hB PA PB h1 h2).mpr
    (bound p q a A B m hp hq ha P Q lo hi hA hB PA PB h1 h2)
  refine ⟨C,fun j => ?_⟩
  obtain ⟨hq',he,_⟩ := track p q a hp hq ha P Q lo hi j
  refine ⟨j,le_rfl,p j,q j,hq',?_,?_⟩
  · apply (eq_div_iff (by positivity : (q j:ℝ) ≠ 0)).mpr
    linarith
  · rw [pow_succ]
    nlinarith [hC j, show (0:ℝ) ≤ (C:ℝ)*2^j by positivity]

end OMA.R_oeis_a006487_R2_H1_R1
